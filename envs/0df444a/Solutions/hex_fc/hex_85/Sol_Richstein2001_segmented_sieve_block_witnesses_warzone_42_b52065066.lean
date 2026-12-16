-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065066
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:19:20.36606+00:00
-- url     : https://prove2.me/submissions/d496d215-3320-41a7-a641-a6ce6651d649

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065066. Every even n in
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
  0x80d957003d488016080127d0291e4801e080078b0a6b30802007c9d0002a3872cc0006118550002a080f377000404801e08072fd009ca080127ad71c000a080607900a0c88014080028d075f80803c16a00800b207f98c01220801421075e2080fa0801d5d00cb1c80f21bc99801680801d87000e38803008002570fb1e8801618e5d4002c04609c002e08003710047b8806834a248006a0801c0907e32480e0080383504fdcc81a4050734023a44fd08004608018eb0adc04802c0800d8702475480160800c5b23a8e8802006c128000c080199705db50800408002bd0076388054a7f7c00026080085303382480a80814a0100075480280806bdb009e94802a5a5a00000c14c7a8007a080156b17ad64c0580812db700011480307bc3840012080010f080021d03aa410024080082706a3088090080003d080020910d3e9000e08006650025cc8010081fb3d000bdc80542016b40014080dbc7001154962a,
  0xaf33dc0022026f880038080013d87ad3881b010254800523b079c063203c4c0002402ca680042080febd003e6c80282ecb9c001e05b068002a3cd56c008408011c3106df4801208012af006198802013ac9800120806557012f64807e080269b05cbd88004080001308000c145078100021a88dc002e026ca0001808078dd002c70805454e32800660805273032334804e05382001ee080031d0d1e54801c043d64000e04ddd0000a080158f01578c805088c54c003c082a8c9000914800a080026b00d8f0800802926000280b03d00044080128f07bcc8800a4d91e4001e08005d5c3985884ec1906e0032408221d1000648802c47a1400004b5e1f80002a908c400460801b83002358803661637400320804165008a8880060808f8300103c803001bfec004e0808c2700f410802aa086a4003c07fe140006,
  0x806be1002838803615bb8c008c05f23c0040080118100fb34873a04f8b0004c1a9e0800360803653003144801e054d500032080058f08ea8c800c08046d3001804802808045ef0049a4800608001330522d88020081a91b0008c880060800f59031c3c808e0800ffb039d508002085f2a500005c8010abcb3400b00829f690002ec8054314abc0006769c2800a80c7dc800060688dc0004025434001249ad90001808000470ba0c0810a04fcf4016c363e94000608001cf054c1880500801f9106c72880d624c144030c0804e4f024b64800819007c005acbb2a000820254c401f20840897000348800296e80c000cc69c64004208026dd013f8880340803209004b308078080163301fd4080142bb368004c10560000060802fb301a9f480141d35840012045158001e0801dd7003f14817e0801cc916c2f0801408004490049d88036,
  0x808eaf001dc480260808ac10013a08082065364044427342c0048a2e0c400840808f6900336c800e092df21000020801e0b7de87000004800a0875d0001808003ad37b120802a4e270c00080800cf1053c0c802a08024d7069298805a0802b310011cc8006691568002a0800095075ac48006045b3800043ecb8000020c5415d00000480c67c00f0007e36e684005a08082450002c082082c697001b2028db4033c5703dc0072655d90007863dd8001a4467e78004c0800eef004920800c0800a6341e788801a080035b004c0c8010154a7c002c0ee04c001004e6fc0018080024b00b4cc800c080089b604e9c8072080353b0131d0800e08003a1004c3c805a080089f001ac080c40952cc90000188014028f9000060848ca90000dc81ce78c2780016436344001208007370025c8800c0cf6000056083569f00042480947ac4e40042,
  0x4941000fe080109d00bddc80e804d664014438a024006e41dee001c208009a319c8bc813c0800d877e5cc48024081ab8d0001a4806ea9a9c000900254200072084583900004c8016080006d033db0802003db500064667f0800d408008cb00bc60805e08000831ae7c4801a0800e5d0027d080ea080a55b0002a4818a080f3190001088030080199700bce8806c056b50000c080089f3403c880541a715001e8375c4001ea080055d052b24812e788f90001e0b8fdc001c08003b3107f6480120ea3a8008608003710524848108c26b9c002a091376d000028807002ae5800120800713011904803c08029ab0420cc8014123acc004e1028080022080201d000dbc805026376401b60478d80028831be80030080062302737880548e5720003c025ab800a80808281016a58806c08012230f1380802aa65dec015e082cd110005f08082,
  0x23fae000d208010a5045244803c080eac70001348052043da00140159fa0010204a42c000a438f48003293c274001614b3380020028f480094089ee3d0000f080540896580024149e20000c01bd380030080025f076278802a08003553b675480303a3464004804b69c000c0882d9f00008480960800ce301b2a080900803095000600800c0800409009a3881f408095ad000a0082a00805d4f01b7c08174081ebed00014880fa1852bc008c08bebc006c081eb2300029c80100805e8b012d8c80060812adb004188807e080374f00378c802631f78000641b9d08005cabef00007816229001080ce0000028080281f01bff0801208026dd01d3ac801208018d9003228801e080551b019b54801208009fd002208802a06aaf4001e08005f301858880682029d800460802479000cb480cc08000a716ee1c80c2080016139a6008118043ef00060,
  0x803bff021d1080ee084339d00012c802a08496c7000060806208010af00292c82285ddb8c01de055b9001b89179e0005a2c798c01c6197be0002608007ed0035b48034080010d00f09c8014080016f02b48c80180801db700a28c804008ca5c7000024801a8fd6e0001e85a144002201bea00066099b7c00329f1a9000b808004490282c080060889fab000024800608001af00a2a88012794acc015e026fa80052080006b7660ec820c6be12c0420b5502c0048080183500bf8c802e080019908004bd00c66101e0026220000605097c000608013450052f8806e05c7ec00367b9d4000060801d950009c4800ab7b6a000da084a90f000034807e0ac310005e708aec001838cd3c00780800eb7073e54804e2889a80014080041b2999b0800ac5b1c4006242492800901a68d8021c117ca003c008e946d0000208060,
  0x8023030bf7a88236082692700005c80eec4e6f0024c28d3b800080c57e80006ad99fc006a080009d080020b055b190062080a4930011cc801e085d18b0001a880240800527014900800a45de9c001e028b300038081cf4b001040805a080135d02bf848028082dfe500030c8012296628003e030f5c0054080146b373d24803c0801d41113f6c80100800e210014648032047c98015408056330103b0816850d48000140800b2903b858805e6bc904047476e75c014a08004690310e08062498d3c003c219bbc004c080a65d000b94803e08006d989fad080180975c49000020800409c7a0b00001880385a738800600412580046083f7c001203a2180050080431f01a19880ba2d5b1c004e08029e9002f48800c080011902885080100800cb36436b080300827f310006f0800208022090255448012aad78800060804b1f00da14805406067400280e72f4013a,
  0x801b2f001dd4801e38129800460800f17002ba4807e19b63000724033d4000e08007db0fd270804282339c002803416400140803f5903adfc800a26b14000929a298c000a080018d080026505935900e00ae2a80022075444000c08019cf001a04807a0800c0b00d62881860800fad0023bc8064080026b01f31480d208002e300a80080380801993000a10800c080007f55afc880400841a0b00004881e608008bd3ebd7c837ad726e801fcc0d5c00020b51800001e10b4cc004608001eb5494088090080075100bcb88024107250000e080118100d0c480960804eb5001df88030080032b08004ff004a0900766ff93c003008018c100d43480380814227000c0480180420ac00667200100126bd3b5400281dc7e4003c10209c00e0c43e1c0226080700f002d9080eab65854001a08068d1002998801608006d302010c8012081c80b0006a8802c11e46000c4,
  0x2ac0000380db110000c23a7a8005a02c2540022080121d0f3a80804a080083f02747c80180814219000b8c80160661b0008c048a180004080003d0b9790803804d00000180808a5b0001f0802e0813451002cf4810eda0b98002ccee700000c080024b2bea58806c0a5130006007b5b0001e60b78c00420801951017110805a272e64012404cecc035c02efdc00a0d199040002039538002801c3c800621bbf2c00762371980054236d30002cb063f8000c04858001ea082cbc003208028810189988016080049d1e234c802a0800f07046c68803c08472a3000090802405c5f8002c0802db5000a9080b40811b13001598806436b88000785f9a3000ae083cd2b00015c802a51a4a00026cf7bbc00a20b243000a20801aff003ac483ac8bd3f4009208c470007e,
  0x803afd00475480162348b800780865ed50000a881fa10c15400f0081b01f00038c80ea080010f080043f00d3c100d00800a4900c12080360807243019314804a0800097047ce0802a0804d83001acc8090080115f00a094801c640674013204d8b0003c023ef802ae08017a50820ac80240834be500008c800a080290500d3e0803c01c188000e57fc5c00a8080038b14fd7c805a343ad8003408005096124e0802421559801882d32d800701f6a88017c08231470001f0804026b4d0003c1aa4f8000e47883400d20800f7f0066c881920fee040012a01e9000f60202f40022083a1ff0004808030b79c60001808027c5011550800e0246040066080152b08e73881ba08031f70197f48030081605b00030c804a08000e9080022d01bc210004083d4530003a882520bd2ac01200438b4032414cc64001a0800cfb003c2880d008020ed00e2c8800e08006a10e735c80be,
  0x8e7244003208000a33ab4f0802808000ad854d6080680938b17000010804c93d338001e01dae4008011e994006a1cdcb8000c080b893001b30800c13e82800080800a5711bb88804008036b9019968806207a14c000c03211c001208231bf0008f8802e2be654006e61a95000183800002a2994ac078688910000a0d995c001208000710de378803c08003a90691e0811c08004eb0064d880d20802ce900127c80a00c4a4c038c0800ad90029b480d0080236b0038048020cd3864002a08001a3445348800421d0b0002a01e8ac00200801af307174c801e72992000160216fc001230ab90003c080109d01d208800681f8c4007408003cb00ec24800a0396f0004e08037f703360c81ac0810e2b003afc81120803bc3036c4881a0080b5ed007be8807208097c30001b4806a0801a1100654080c608008a501380c803801c6ac003608030790018f8802a,
  0x8000ef9a6c98804808001af080044f00b41900860806ccb00af2480720843ea100003880103d8b880104590050005a05ecc4000a01c338003808020e70029f8801c24f660001e08078ad00231c801208000c101338080500801da501f7208036115dcc003a08001c101ce0082724e7f4c008e08001159ccc00804a080d58b0003ec802803a77c001e0805da300036080263b650401500976b401747ae70c023808007bb002e44803e0800b0300226080a20802e03014804811a01c0b800780803379002168802e46bedc008a080048b1494a88024080007f08001911dbe01001a08002f901dccc804e03fdd0005a080241703f1fc801e080ab11008bc0800a08199d500045c803c08026ef01c014801801b5f400503bfa94002e0810f5b0002b8802408000950d0bc0803c0fc1f800540224a00072080079f02beb4807e080016f009b4080cc0368e8078808052e5000488800c0800be90cc2808016,
  0x1dd310003c5e3fb800240802d070204d08148080619d002c408210080031308003e5011b2100b60800a99005a9480243a69dc001e08007610b5750803c08038c50019d8804c087913b0001208054b25468005c080025900b540800c526078007808009c717be0880308adc4800280800d3d00df9880d40803ff10006a0807008003d70460808036426e3402e4081694005e0800e5d002f10809e0825c7b00008c80840808f9f00eaac800682a740007002d5a00048176cd000420ccfb4004a08023bf117bd880a608005152bab44802c0801f0f0022e4802e043d5800180800527013278800602da5c003c0801aff01fe54800e08028f7001648804e08009ef0028dc8018080164f00683c80300807d77003cc4814a08397690004288066080e6d5005c8c80f60806539020cb08154080089b01f15880083f4078004c0352e000180802b3300a3508048092d600276100000d5a0fb48210817a4c00ae,
  0x29143800784ad858002a08001e7078d2c80540bd75c003c0800737009d5c800c12dfa4001e4407f0001e08001df016b84803608030cb000558815805bef8001e0832c630000a48090100003d18d78c803408189dd0000e4800608005a70047b8809633c9e4013e0800209014d008014374a6801bc2899a00060080089b0243208016089fc6700003c80320800949022e7080460801d210cdb548030080281f0cc8ac801e0800151080025f00be99007e0994c8300000c800608002f5047d60803eb6d1b401180802ecd00456c812808011470046e4805e048f48009c02103000cc0800c9505de8880ba080357b02d51c8174213c0c0066385710001e08001b7059ff480320aad5000120801bef00094c8030081eeb100007c81f608002e3132ea08294c0d758000e081a0830011cc80240800d85001acc80360d34f8001201eed400100800137080023b077335003808039b301352c806c24e7ec0006,
  0x82425f0005448006080083f001f18800c06f9b00042a1ea54000608088ed001060802425e1a8001e14a8d4001e1541e00048081495f0004f080763c58d40048080353b01b12c8056262e68004233ec840078035f44003008ca6c1000074802a0802bbd0a4f80803a09762c00f603a86000cc977fb800b40804ee90008a0803c0abaf8001a345ab400fa51ac800002080064902db2c80280804f1903d73480024876a8002a2547f4001e081023d0005d8801e312d940028054cb400da08b8680058080003d0a51688044080028d2fb5a0801608036050008ac8014081a9ed00017c801e080020900ee7084260dd3e4021c0807a93003c34804e080119b002990815c08352510001d8802808070c30024a8802438fee00056034274015409de540012080045d0068588014080023b006f80803c0801145001328803426b920000c,
  0x2c9bec00a415dc9c002810cefc00f008005ad01a6f4800e080028101006081ce03a124035aaafab000240804819010dc88004080366101e240800e0800a1f00cc14800a080155f001170800c3c013800cc08013d931a520801408004eb01e62880460801a6b0027cc804208137110025c8801825c2d8000c08000c70148208030065e800038091c18f0000108096239af400dc08002dd019644808c0804ed1000ac480220926f9b0000308068daec00001c08043f900205880ae080217d01488c81980a875db00000c8140020944006a69e05800ae180594021008256c1000bf4809886977c0268081bf2300054c8014d23a7c00480800509007c9c80300417d4004c2f8eb40026538f30004e09526d7000014801220e1900018723c80001c0241f8003c44d2700020080096b0337d0806c0a8958003c0814f8f0008c0801e08001a308002f500878d0018,
  0x520d00058080637f0007e0805606f43400365e5478001078376800420ec16c002ccc4b14006c0800469010684800a080033b0064e0806c8ef0f800328ae24c0018146674008a6407e00030080006d04a240800408001159ba19880180985041000018801449dd20000c0800a13b9a02880b808004cd01c2a881688dfa9803d802ecf8036c19c38000740801d5d0b6ff8801807ef280042200e7c00229e4de0002c0809031000ab880281c3ff8000e0800035058724801208003ad026db8800c080159b00ac60803006a540001604bdbc0084080311900087c800e08001a30112308034cc1398002c080421f0004308024080338300a20880160802f290006fc80120800b510115f8803e080032970c3dc806008324a700032c804c1913dc00088cb4cc00b408099bf00046480a6080025902100080f203b074003a044538011a,
  0x8387670003f8801c0806c590002d0804a08039bf0046cc806c10ac2c004c01d724002405f2ec00ec08026ef02653480b80824d070000e4811c4d68240192080042d08004c700b0e1046808ef8b5000010821c9180f8000408005298eccb08044247d18000a0800e2f001a0480300818dc000e08003771808d8804c0548a0003e0801b4f002864801601a3b800a208001990c075c80240801ad501287c800208014cb002f78801e08003131997bc801008011ef185c4c805c201fac001c08000fb08002ef0340d50020080b9990001f480284adc24001811b2cc00060865b000024fa38c008e0800251010710806c08caa800a80801d891a7d68c03c191a90002a94fb3c001a1de118000a08001fd0555fc808c080157f00c8ec803c0744ec0084bdc3c40016080392f00acb083e0284c30008a082504f00021482bc08043bd000d7480e6080a0db00311880c408003f11f0e308020,
  0x8004690bdbec800a37459800243ac5f0000e052fc400287f008c004e081526500031882dc080161301e99084b808018df2086008030080023b0d192081260809f73000854801e523658000406de3000424934c4001411f3ec00e2027ba00008080349d006190802e080521f004a1c80440801d1b0025fc80460800a3100876080201957a0001808001c95f45f0802e09e11a700000c806eb51398003a08000498b1b8c801a0815af30001f080060804c0700fa04801c086e53900006c804801e62401dc02a79c017208009234ca9a082d8080279b043c30800a080036d00bc04807e08087a900a5608038080004952549080587aa48000140800b5d1dde48800a0814bf3000864808408002a50227f4805a0f8d180080368338000a08010a30b82b4801a080d51300674080300804df90004a0802e0805cc90005f480aa09196050000108016473a24000c0660540014080614b00aacc801e,
  0x9e39eb000010801c0880c51000138800c081ebcb000180804e080464300054c804208008c36553e080ba3d8f54004201ee8800440803bf505e460805e08a38cd00005480a8070b0c00187c6ecc00080801105002a14800c080067900979c80d2082aa430000e8803a08016b50b229c804408008530035d4800c04942c000c08defb9000044802408046250258dc801c0801499006b3481b0080028d0139d480a451be6400600de5bc05c20801b2f14c0408008080214f08227080940800f170249788002080925700059c80300819c81001fcc8004048e4c004409de7400e416600c004e080083f0058f080540803605001448801c08499000080c4b40000c038d88004e0e8c6c004808000534d49648052080157f00b3e8800c0800827052a4080301c37a00048084ef550001b0801e7bf09c00500c9b39b000004801e0801591001aa88028020fe80044080422300b6e080108f61c0001a,
  0x759500108080368f003b0081561064e40046180000b08000611c08a9003c0804ac5004d70805651ab1c007808000f1033dc4801c080427d012a748042221538003809259c300002880a00b7408000c080758b01b0f0805008001cd08e9708012080d5c7003f5c83f6080b22d00088080100803c6b0565e08018080c385000150800608067e5004434804e0803cb5016998803602affc000808023f9022844801c080518f0025a4806001c62c00fe072dd80202093bdc009c7d20d4003e0e8120008208002d7006aa4801871af54007e3000003080002ba2fb71005c085d32b0000b8801605ad2c0054080c4b700450c8048080017b068484800e37a0d8000608031c30270748022306b88000e3cceec006a08085e1000be8800eb8a974005ac7baa802c80810601000168845808118ed000c98804e0800b990019648030a35fc40096079e80007247e07c003408005810032948032,
  0x66472000e808002e300975081e008449c9000150800c08006fb0020b8801408001af080042d013731003a3c312c00ce0844c2f000040800c080005308001b705a93903d8794c98021c0800853012640806008057c5000a00803a0872a2700018c8006080013d00eb80801803e6d0003e0801511003304800a0b694000120aac04003208003b3009958801808003f5031cd8800a0780240012080d96f0004b080ae09404401b208028d500c73080c00800b1b002d508052344a6c00300803121030084809602d960008402c5c800321be4040016019908001a0d951c00b2449d3000b4080d343002c2880480800101131c588030080138101ac28809210c6fc0030080864100027480960800679011e5880d008007b57b586883a222fe8400ae0800e2f0d8be88008080a49b00068880100800cf71696c8801a061844001e18b728006c63e590007808018ad25ce80813c080fed7000108817c,
  0x4bd5bc0178097275900000c801a31acf000049e5008006684024c002a0801c130068b880060804c21006ce4801e080ca7f001ec0802408020ef01fb788038080004304de18801808002c5569df880a80277e800c4048480003808071fb0020f0813e14900c000c455764002e080002b080042507896100ea0802d1d011334803c080e43b00024c800602fd78006c0527d000200800377022330830008023d50e0890827c081f2710006f8807237219c00460802e79022968801402366000105b350000543ad8f801404fab4800fa08033c1004554800208179fb0008208022023a84001e0803749013f20804a01b22c00286fcabc012208026c9056678801008007dbb98398805408caed7000030800e22631c0010079d640066086d45300016880480800185013248805c01b4a00088b37450004e08022b70029348060035394009669e4180074,
  0x33e60009c08436f100006880240804adb000fa08012080d1e30048f4802208001bb09925880260800ab504723480720f95080010080040f0074b8800c18cff0003e0800f590a4924818408094a50015e4800c096ceb300000c80300225b4001204899003fe2c742404a49928ac004e026fb0000408003a905ab58801e08000470c98f4807e0549f0004a713d44002a08d17800180305a8001608002230800233082d350026080799300cb8080340802351006f1880083f6338005e08bd4c00de081710d0003f0801808e97c1000060802008020b901a860802202082c0096080c6410002108032085c58d00009480041643dc007a0802327001130809a08002a50091ec80c64150b00078080042d00e5e08008080094f002530825858c0a003f0080075148050081240e3f58003c080c365001a40800c0800ddb0367c88006081a6e700132c801e0804fdb00fa2080140800427059de88072,
  0x76aac000808019a9082d4483040800871040fec818601ba800032383f74001c080617900192c800e080678100068880100801d23001848804a01c6fc0042051ad000660801b2300139c80cc0ee3ac00360802b8d000a40841a0804205000a1c80040800b2d006d4480621dc540005a7e0d9c0054081591100068c800a6ee2f000360802c410062c48036092f559000018800608035bf00c66c809212b158001008016cf0f2238806208027c10034fc80f64bdfb80120080071f089638801c0800b9902df00801808000290ea75080300800a93053670801a03496c007c0800c8900354c802a080ebd5000ed0807808002f9082800804208003130072248020080e5570003ec801c0802a7303ee2c803208000c112796080b2080011908004c701fb5503980805c770038b48004086e0590001d4802a0801ab9001f50803c22afb8006e08020fb001604819e08003a1005ce0810e0809467000764824408002dd010134800c08627650001a48062,
  0xf3fdc00220800059034770801808009d900dc80802a080024103e7cc80509c372400462b8300001e0800347198bf4803016b30c00060821005000f48812e080060707f60c801856fb54002808033a10035c4801e626ac001bcda06e800920800e75056dac80288ee99c0090337eb40006080a3f10001c880060816ec100102c801223d588002408000b5024ab08042080010f0aac9480620a5f2bb000008808408003c7548da080345d424800120802db303087c801e5b8858008408032d10017d0802a01d52c018e08a65c100002080fc669e18013602c49c00b02c5394003608002690669d080ee080065b177a2c80ba08002f5445ce0802a0804c6700ea9c8002023b880052080085f0ce93480c232a260016008003590cde6081a60800fef0a07ec8024080f08f0001c480660800bfb004600806c08006bb0569a880400800a496071e880960802333000d748048883e6c0024,
  0x8023590d9e70802a54c41c001c0f89dc0012028c80002608056830135dc80100804e7900069c802c08009250747bc802204eeb8001e2bf92c0030080224b06a6bc810208015052fa618802c2c8180002a108dac00c61ae8e00076080d88f0006cc82d2080002b086570811a080922f00758c814a080d9d3000f688010082e87f0000788036080229d001c14804a066718020a032744005a0e4b600004927978003c02aae0002c01be480066080268f022894800a0834cfd0000788032080122b20885c805208001670eeda0800804a150002a1d2bac016608001f30d40d0801e4354a4000c08005a700b4248042339a68004208082fd000abc804a02b78000460d79dc0078061b9c00c008038a70563c4819408000fb0a313c826219aec800060800293048594804a080de610004a8814417f2100252064b7401e654e9000006,
  0x802e570055c4801e080013922f778803c08005819ea080802a3daa8c006a100003590a12880780800287078bb8801486aec000cc0802ccb002cc880602b1c6800d20a58fc001c6ce5740018080031d098064808453d09c003856c8540090116c5c004608001f709b238802408021b5008bb080540805b1900229881b89d854801840800e2f002130803e4e0f1c00c669176801aa080062b10a714808427421401cc86c2d40014a0038400160808153000300803c4613e800120a986c001801d97c007e080049d0aba68801e24b79c01d02b0f3c00100803637003da4800c08051790046bc80240804c0f004a1c80360800e1d1615b0805001db700012acd884003a059058001403ee1000843cc328055201aca4008e080508008c080089f00809080465b914c01b60810a6f002358806604d694009e,
  0xaf3c0800bc08000610e2bd080407e3cf00068080073704be208070080015b0765c0804e473124000c085c140048512b1400080803c8903988c804e94d4b000160859bc006212eea000040801e8f1562e88056083ddf900005c807008013570069b4800872a21400360814b87000130800602863400160800761283098800254740c00060807e73001aa8804208000fb27a7fc807ea7366800160800d03004014801208000c104ef48800e080b30900075480540800c31002d2c80062972a8004e07946c00305bcfac0090080095993202c819610f0e000840573a800e40800c07251f7082520800aa9022494802c0800d4f00124480460803379017e98800e23a7040066080e275002ce08030102e0000160800ceb00123c81c208000350623708042080100f005c9480260802e5b0add808004080555b0063a88062029edc000c038bb4006c085385500017c8048,
  0x37930400960b8c100016080036d059b8c802cb0f7a400605d451c007008003fd00a3bc81a0087d1c0010080017f0619d4870808000610d506cc0540801f91117774803e032fc8004e082c75b000a7c802e0833dbb000060800608009230093e48032080034700b950801604e4140008080006b0349548016031d2800240bda8000b608d20c000c08001e7054f64801e08007cf0326c080120805ddd0002e4801e08005ad0074e08054863498001c08000c7037380803208007610037e4801c082258b0004ec804a2d427000180800e75001420800c080085d001c488022033f3c00240801d950ced9c801e080001d0800167115441009ea647dc000a17163000062560a405b80ec79c002c080042505a8a4801207db180028305fe800540369000068080565d0007108070080154904c1d0805c020ee8005a086148d00013c8006859228003605081c0082,
  0x89905f000018805a1631dc001e08f759700001880143e12b00024080b11f0048588016080263505d84c809e1174c00016164544006c080018514141480200801ca504677480842111d4000a02d06000382f5fd000180a7cc0000408000fb303cd8800c5ba9a0004e090b74f000024806e080715d000278800a0829db900009c8024080735b00878480ae0ae39000ae08006d35775e480a8080254b00245487e202db8000060ad4f40018085b4e30000348040080079f016f5c8026080a2d70008988018083c7b1000148802808001c101dfb880b45af210009c080001708007370af579002a080038b2da0ec8002080013906a7008064080150b0029e88018479478000e080f79d00605c800c080293f00065c8006080bfdd000a28801e08f69c009ad83af80030019e480008080010d06ba58805208003df0d7f04802a080011504947080f608021e50017348012080003b04c020801a16ee0c0018,
  0x27f1880006081b84006c050b9c005a58634000e40806d5d01da388012080082700763c80060a976d900000880221c41cc001a120850001c092c88007a0b83ac00f40803df30441fc8078080368b001674801a3d5fc8001e5ddba4001c0807877003144851c080061100378c800e068990003073b1f0001e0801d7b026f6c802408002ab00f7848036080eec10009808010080028d05efe080981a92d000a207b04c00240807e2f0063dc803c0f0bbc005e0800871002b50800213a26c002801e7ec005a08030710017b8801a0861ceb000064804e0801edd006f9880040b1e7000e40800161174648809019edc800060e26bc005408000b301b7bc802608011151a59a8803a0642e4002c08004cf66877480360800b2d004130805208016391c256480540801a030008948422020ae003fc08003fbc5e70880300802e3f0255f880220800b11489f0c801e,
  0x5107c003a22c9f8003c03d74000064713fc00080802813001d5c804e7550f8003c3a6c90010e22980401687d1d4c001c6a94340098087386d00008c806c2dece4002208001250469e0809c07e8280024082bc79000c60804a02a4c400160800239012660804a949034000a1402680012080020b0fb13c801a080094f006fa08028127530005a0809a7f00017480184ad9b4007498c624000401b8f4004e1a9be0001408016690232a880be080084106813c80de080098f0096c085ee080061f14e52482640808e79006bf4803e6830e000420801f8502a0bc801c08077a7007374801a08006113d6c308010080131909939080a401e6380022080090709cccc801a08004c705c5f080040573480014106520000c037438004e06754400100801bef03b4cc800814959400700804e9b01356c8056080ac8b0086b0806c,
  0x8006f700823c804008689b9000084801e0800fd10463508008083532d0002e080600800e35047da08010080a7650075c0801a8b5cf400540afe04018a080262701aeb0841a081c58b00069c8042080063d0085f8804a1300cc000608002ab0091a8801e080090700e78c80ae08000652c55e080a05f75a00150080008908000f1199c81008c763738002408002f509ae20801208024f5004604802e080006d08000e91499a100140805b790003888036604bac001608076550001e0808008021730009a080c0080aef50051e08004081ac1d0000a8802c9dca00000c08001371975a88064080ece70014a0801208182710002c4800c080009508e83c8032080006b08003d70b9c81000ca2fa1800160c52bc004410114c00a203d870001e080076101946c8190c7a8a4000608002090156a880080800eb90042f8800c0800cc7053de0868a0237ac00640f20dc00300f78fc004499a0fc0016080033b407f10803c0477a80026,
  0x4eda0003a080c473008c1c8042520db8001e0d85dc0072080130700703880e606521c011e080074b003e40801428275802d0694898000a0859c23000114800608d870900001880721f9c8c000608012d10936a88032227614003608304930000b882f48f0c300100080021d84d4108126083ddf3000354801a08003b3004c90801c0800283080033b009cd9000608057a90003cc800608222a30001e080ae81ef4c0006080316d001608803e0954a89000034800a048588007808020c302dee8800808001c1042ec880480807219002cf8800a0800c9d06ca4480661d0688002c13a02001da080460100de2c810e09ce755000010812c0804903000308804e0854acf00017c8120080485b024394804c0801e4900bafc80bab15490022401eda801600800c893d7c28806c08007db2874308090cfa0500006080431f02640c80b00f25ac002e654d98002a080161b0cf2f4801e025c980026,
  0x1d36400440805cd700208c816e0800e9b159d308036080115f11c66c802a2245f0001c531798006008006fb37d71880740801f0f01a930806a02e374000808002b3080059f0057f5004c08042050172d480241dfed400180804d41003a448042494b98003c083d6e70003c0801e080577d01b06c801e0805c0f02b18880901f9e4800aa0822d090001b48040095f74900000c80180801139004314801e0800107080019111752903360297cc02600800db7320b4c80120816bcb002a08801c080d387001020803808093a7002e30800a310f4400300800409013b248002081a9ab000a4880280ad028003608009a30032ac8014080468100fb8c806a04df400012172f740050351a6c003c0801ddb0265b4816808065a1002b7c810c0331bc0036145dd0004a08000f10800167043c05006608002a105bf9081864abab402580801bf702d26c803a0d1be0000208cf7430000148034080c7cf0092ac801e0800a99005fb8814c,
  0x2f328802e6080099b00279c804e08001991a38e0800202f404004e08003fb006580805208000e535910c800209bd88007608038dd00477c804a155dc80076a645d40032061988001e24fc8c00460cfcc000020801e3d056a8c80463a6170001e0800c9129f034804e080b48b0001c88020129ad8007e08018d702ce0c8340031a04000c08d5dc00440801a0500247480d2044168028c117fc0016207baec002a065838001e08060e900d32c802a08b0e2100004880a2158ff400e4080994100039c8006080017f01170080422beb9400261172b00016080118105466c804a080771d00407080060344e40042080b2b7007c608012083b6c90002b4800a0800f250b389880e0081016b0004a8803a08007eb008b748020080029302a80c800626129802f4c9214002b8083c69b00005080160ae174003838baec00c467cbe4003c,
  0x8007d300fddc8028081f7cb0009fc800208043e1006350801808008331ac2408048080010d01f13080121187140060080a7b1000754803c0800a3d111d1c8078080098f00edd48076080545f01555880240802ed3003ab080a226e74c00f8080e681000e2c80a20630380034081d58100063080782f81a0006008567df000120800e0e03cc001c03701400b4082e8eb00030c802c080044927668c807808009fd00736c802208029f3001b7882000686c803cc9f58400148080134900357080720382a400246c49a4000e09d138001e0b75240042080142f29f248802a086444001c253794001e164d6000120de564001479ed6400220800cc7001170803808005271155a0803403b268017c080002f080003b11b4810004080f95f00154880306fb0b8001e081794d00042c8038080239500100c807808007bb102a24822c080015d02baf48032080059f00cac080cc0c494802d0,
  0x806a6900b31080020801e49026ce4805208116b90001088056080448f00058c805a08024cd07bdb880120801a4d002f24803632d178000c08003f1080320800a26892c001401b8cc003608022310010e8801e0273dc004008007556f8b5c808a085cc8037408396e900004081f008330a70005a08068081d1fd001190803608334df00031c80cc55e34c01f20801a23001d3880300801003004dc8804c080007f27255080126b0b14003c08037ab001224800603d84800240a86c0001208000535831f4801a08001f30800283021d89007208023f3066d548030241ae4007c08013450387b4804e08000b504f110805a1c48a40062502558007c0801df910c6e080560c385c003083b5dc0070080010d08002410263050278080363b008414803a0a54b000122d3b1c00560801369036700801c02257801500801f3907b79880d801b97800c237a33c0322080004f080038f02f2b1000c03c9a800aa,
  0x42fe9000120acb34005e4500900060383790009e0807b2b0090348016080045d4170a8802c6dfdf0004c080c3110049988188b19988002e08005930d065c802c153fbc000c083d0c1000254833a08062d5001248803c0800067655590802a0c4e540002ac6aa800040800265116790805008b3b6f0000b0804671490c0306080005308001d30a771901e608132cd003684800c9dfb0c0020080385701259c80b4360eb4001029217c00500800fd3001bac80104ca4fc004e0198900008083cf3b0000a0801e080019101b1fc80180821f7300142c805494cffc001e0801079007550802a0800b510a948480f0080003d064f648030532f0c004c08001150800377011875011408098150004ec820a09ae18009604686c011405cd9c0146628378017a0800f95016b0481540849e59000114819208000b3167aa88012080025f40bf0c8006039708007408082b50008508010,
  0x8001b10097d4802c08227dd0000bc800a080032b262f808002081de81000094800a08016a914e758806e08004eb18429480ee080abd7000330802a5c8b6c00269a4690004c0be248000c080004795aba0800ec23974013e0804205013c58828cd4d5d004500800853001bf0800c080028708004070161e9002602200400360809bf9000740806008002090348808072080064100ac3c80521b89280042080023902001c803c03ba9c00a8080144d01434c802408009f5001c448026242d88001c08020a100bd608030c15d8000202f65c0003c08016c30012e880360838a4700059c803064d0cc004608029e90792f08078080026b01d280824e0806b75000f2c804208022ed003460802a4a75cc001208087a90017f8842608000c102d3ac810208032b3011038816c148140005617f53c002e08003cb19df588026076ea4001c4df36400480801d71027ce48042019920000608000c508000fb0236950062,
  0x8001150547d8804c0db81000360806689019d1c80540872ac002a22ba3800440805567015260806607313c00400804c2d001a64803c0801c33035ab4800c08005ab0069b4805a080074b032370805c08032090134688016080384700066c80900806571018ad48006080676f01f140801a08004b11f052c801e0800053064190803425b79800aa081b03b001394815a08100150004e0802c172a980052081429f00062481c204f32000aa0477bc021a51502800320802d8901ca2c80580801fe7006b1c80962a2e98001e080033b2576dc804e7665c0003e21f8cc0012080cbc30008e0802a029144000a0800925005c588020019eb80058080001d0a4cb8805a0801db3037f148264086924700006c80568d3be0002e08178190001bc800e081d5630015588054080245f002c8080480555100112080018500fef48060084c00700023480140276a4003007e1ac002a0802e0d0005308022,
  0x806fa3000360826c080f47f0001e880041ebdc0000c0800347007698800808012cd065d58805208043af02e8248030081eaf700033c810408008e134e38c80062ade80004c1046b800da080121f0053ec80b808344350004bc801e11c1d80012080006108001eb227ff501340a6c3c01b00801ff301228c817402ae4400b208611170000f0803e1331ec001c0831b2b00029480200393a4000c080023314887480ea080580f0038f0807208046df00046c8214081416700018c8012080006d080025102d241000c0802b99028a58800601aacc004a08009898dc83880e4068e4000100804c790008a0800e0801ef7000d7c802a0729d0002e0805219035afc80c007908c0042080844101479080729bed6400aa0455080034072bd0003815d9c0008205e4ac00c008028750005f4800c302094008c1f580c01c202921803f60815cc00402733e400120824613000d988008,
  0x800aa90015cc806c0944c400c02b1ed4017427681c00423ee1100516c19fbc00020800bc39da9c0810608149db0008dc80300800985197ab4808a08cdc0000201bc0400b4178244000c1188040054037f4c00be08059210004f880900a8dc80012080041b2dda34806e98f648001e080082317350481020801855007a188010c0fb58002c08002655a52c080720800259013e7c829e073020008c12d34800d2052dbc00ac0811f750026048096080001d4b3ba0801a02498c00e808167390001d480b0081a07b0000c48144080cb170019348048081562500225480243a9e2c008208002652c2608802a0805117000a5c80320afde00034080388f0004c8802408006fd006270804a29c7c4016cd69a7c000c0802b4b0057e4800c10497c006c0800329346d0480127b76f800140c3e9000540c70e8004e47651c01c6,
  0x80366b01576c800c072ea4000a0809b77006a988024080026b102660801808ae42b00003080540cf67800b6083c421000154805a05d598011208008dd00588c835673ed48009a082c635000504805c02701c001c084108d00006c801401f17400485481440112096ebbd00001881400800d4f0019d8806408001c102e6b080060805ddd00060c80080817c15001a9c802a02a32000420801b730099d4809a1e145800620803d1b004774801092bf74007e1c4a4800181317180074080065332eff081960800c5b0fb61c829c08cad4028601c500007e0800ad901e12c800e0824cd70000888018080457d00a0a8802811edb8002436d4a0008006bc20010e0800fb505479c80342ceefc00304d0b2c0048082800100044480380637f4004608009499017d08020080e4d3000b30804808116170044608078058c90010225fd44001208002930df138800a,
  0x800acf0061588034080064915c8108006080107906fbdc80780800061080009d19f5cd007a0801181022e20802a080efb30001c48058024144003e08046e50013a0800c080416b002798803045141800063a6c1c003608036f70010d080241bab88008808000a308002230553090038080023b01a518801808004fd01fda88042080035501a504805804d8ec00900865579000054802603c57800120800b1b008b04804207603000460d7394009208012b5000dc082020879b402120806c67008c6880400802f8305596880de08008832bcadc800e052dc000426e549c005a117e98003601bb2c0054081cdc500014c82aa0800d3d001fe0808a08000710553ec800208010870015b8804008002ef9f9168800e0802b27000cac801608001e704d1c080185a76b0006804cfc00066080160900251c80be080145900bb0880300804be300841880ce0800985c4711482b00728dc00ce9dbb8000280819dab000090800e,
  0xfd758007a080223109559c800c0801ecb00433480100b68bc00180d7cf40020b8eb1400760363f00074080060d02538880e808086800c063e5c8000c0800337200fa0806c08104bf000b288062a492b400ea0806e030003d085580800305040040804e081a73b0010f48064080963500e04c801203787800380805bb100116880280217f80224069bb0002408034970194088004081468d00012080080800aed030e3080c613f504000a1ed590000e0803b890034f4804cad658c00960805ed9001230801e080022d0a728c80181328f400320800a5703f100806a080044536c6b4800c0fdee4004e01b16800240801b4f002910806003ac50006608016d9015f6c80480865de3000024824c08163330001bc80800801e8f01c4bc801e086a1810001408108080080f00ee1081b408006410026e8801808024d9007cc88074083d7a10000508076098e8c019e8f34d80008,
  0x1d1dac010808bebbb000094805a0806f0d005d3881686c87f8000402d990000c10e7f8001e080042500aa64804808018eb05928c8056087880b000040802283d0cc00600241a4002a082a6d1000bb880c80800cb909d91880a8080026b007e388052c3819c00680800ad9034f648010080148d02691c805a0201c0006604f44c013e3aca28021202e16c005e2ee28800920802a9d022bdc80722565d00028080538f001d408024c22d88001815ad28001808c47ef000018811c08257f5000160807808fce350000108006085f94007e0800ef900104880281fc398009008abd8100001880860bfb8b10000048006080c173008f60800a96b0ac008c080006b08001f703ea3500280800955007be48084080562f00c95480860810bbb00011080040801ac90162a880c808c54d9000088824a080a6f700b7b483b60800a61a13b1880121dda0c00060801aab065198800c0802c690009b0801c,
  0x111e0000d008016d3086e2080140809203006ba8805203114c0066080120d0030a8806208100c1001754804208008a5444b8080cc0aae5a300000880d208018df004f548082522cc000800801aad058ac080165ca2f4010409c4fc01ce0801cb70547d0831609f29a900000c80420800071be5b40800c080032b006b28806e080028307be5480580e3c4c001801df04005608133bb0033408018080025708002f904279100d6020c7c000c0801a17004704808c0801bc500bcd480b408004d50cb0fc802237a718020c02d430002808001bb2c9e20802a1ef12c006c12d764008c279f44002208067c10121f8805c545de0004c080a79500115880143d1260018605b41400a24b209002f808b9e000b639bf74002e08081c70017e8800218dfc4001c08f994001208001e700aa5880b6085910100026c80a00809e6f00d5fc8012053c58000e0b77e40030,
  0x2ef7c000a0800b9b0e20e08044080080f0b79288034503d9000200802f510212b08060080064900de108010081ee35000150800608008ef04806c8030c41e8c00061972080024080006508000b30834f10098080069d00512080d808027b30466708132081ff0100016c828608000d30800137025801000c080003b1da97880b408052db000d80804e08003970097a481562ae41800f00801127000f18810a080023b02d34c800a1d28f000240814ac100094880561e4e34000c04f99c00160802f810066d880361cf7ac01681eba3c0020080033d005e4c80180803635007ab4804e0295f0002a08002ab168f1c808808005cba8e97c805408007c90032ac80802b7b1c000cb94adc001202e1d800f0295148014208003a9008ab483b64ebd980006be7774001c08195790009e4807a7214600064362658000808298e50004e880701286580072080102b0064bc801e0197b80044,
  0x800b6f4678b880160801091000f3c800c0800013212de480420800b0300bbb08084180000b167628802006d048017a080112702e4b48030081556b00028c8004080091d06ce4c859c0800eb900683c809c338714003a0c16c8006c0817387000690801e0800305094aac806c0b0b8c00200808eeb0019648064080d7cb00012c800c08985c002a08002930f00a88018080058f003198800208001e71b59a48022028a7000740a520800ca080ca69000684807a0801609001c60809a099dbc003c08004190ad3dc807e080013308002ab0537190012082136b00006c802608002b3094958801805a808002408131150009b08022a821fc001e0800067080019909a4d1020c473108026420a53004c608091ed00705c8032c99080003a01e47400c208011a11bbf08800a08039fb0027fc804e0800eb100193880300806c650070f8802c88efe00022083553100015c801a84cce8007c08000efdb50d0800c08000831ad9488032,
  0x80344500419c819c019764015e0800b4700b5d881c6188d240156080003b08000653b01010012080043f103d7c80600800aab02cebc806208000ad1805a8804e02321c001c0812b3500027c801e080002b0ae9a88014021460005e0808ff9002c1c80200800ed1020444804208229810000a080480747b000060806ae701558c80067fc07800280825e53000c78801a02c90c012404c9bc008c0800f530038ec82e60a786801820eb0b4039a080159b000ab080240814347001128801808001190800815013459006c0803a2b006cc080184e5df000321de454003c0cbeb40004080060700342c802a080006103c7f880120e83ec001a08bf0000180c133000f0080c719003410802808005ab05c46080380d74d000120805f110026a4802e335bb0006e0c380a90000048186b98ac80042080044510e6748004080094f2bb24c801a080264b0bacc8805e0814ffb0000cc80868059400024,
  0x8022b70c656880040b052000720a0d7ed00000c802a08003a104b76880a815feb800140807169000430803a080128f07e05480181f67ac00720812aff0001c8800e0831b8f000124803a08001df0602e8803c7162e000500817a01002300808e080172727cabc80b4080095f161154801e230940005c09b87800040b3280005a0801ff30024b48024115e6c003c90e2a40050095088700001c80a00800fd10d75ec81344ec85400ac46463400380e5984055c081c0490012cc8032020ea001de0800fa1004f7480b408011c3069b04801812c4140018080031d00f0fc803c08002336b8224800e080019908001fd01a909002aa0d45c001c080047f23bc74807e0357c00014870358005a05ebf400161975f8003608001d3040e3c80500800bc30023fc803c0800b650049dc80360c68d8000a080327500095480e0080150b012e9c802a0804681021620804c08064090043f8812e,
  0x36f19002f451e588015a24faec00a808016bd001c4480ba080023b0c4e30812e0ee37c011203cb1000120adcf4002003adbc0058081fc4f000bac801e080024b1090808002080045549783c809a083dafb0000a8800e08001b708002f501e58500600803feb000b6c800c51ccdc004e4775a80010cf1a88006c0805beb000e40800c08000c5112848804a0813df9002a7c801e0276b800240800e71003a3081140801843001dd8830c08057010023f082260800061080064105d625006c1a907c005428f1ac00f21cd0600082080e08f000d74806e0801b41025b408094730b4800e408031390004b0802608018c7247fe48070080149f00558c80a4d7665c001802c08c0064080120d002afc803608113ef000a08800808001f30f7378802208002b3ae95048068080015b011b0480720519d0007608012b3010464826c08061ff00152c8288687c04025e08005fb008920801208001151c8f64802a,
  0x8689f3000090806c01bb88000239dc7c0088080020902259c802c4d2a2c001e08001070800151019f11006c08024430a4c98803a08162b30000b4804a0815d690003b0806011a170000a08050930053ac802a0a5d380080081285d0002a8800a0800e71362d248030126edc011a080038f2a15c08086129b9c00820801ec501b1b085580803071085e0080f008007cf010260808a08005ad0404ac80260800ef91e4cc0806608007c303307c800c33bdac004cd8d26c0038080030501067c805a087355b000160801e0800a9734b604807e08ef14900002880660a44ec003c0800f43152abc804c08043cf029a3c80020804bdd000c08808e080009d2f214c80260672a0003008013f30012408018084d9bf00007080c6021494000a080174102d0f080bc0d56c8000608004cf0093f480040857c8900024c80020804d6b0006e080042932f800180801697015378811a08036cd013e0c80aa9c112000b408004d5b9dc288084,
  0x5cf1c8006a22773c000834717c042086482402c2080b6830004e0806c0801d4b000b28800c9fbf7000720801669014874801a0810327000f0880040804d9500711080480800871902400808a0801b550015e480b608001eb02558080180dff1000309b5e5000a60800b6f0977f480500800b514a9c5c802208990490000c0803e0f95bc00100801511001af480020800359080037300d2e1002e01e1bc00560801d691bddf880be01bb4c006208000c5017a3881c21b220c047a080076d3fd660811a08000e502e9b480280814435002f9480ae01de800006667434001208004ff005130803c02fb080018080069d02371880789270a8002008050b702fc18801e0802cad0079e4801c32d8ac00420800083024a80802403f6a80024080003b08000ad105451004a08c7cdf00004c802804ee64003608052430007e080380b62300012080e869002f7480160813205000720802c2484b8004c,
  0x800de501377c84e60800bc300b7d8800e672ee4000608cc6fd000040805e080d9790004a48174a7637c0198080142100fe7c80f018399c000208000b5080030502b409001c2f3610001403a9b8000c037730001c0800d79007908800608029c300c66c801e080049d0635d080260828bfd000d04808e17a1c800125eccbc0008081fcdb000a64802208005d12312108008279e2000120800f2500319c80a00800d1f00fa8c800e0888c5d0000208030080279b04594080c001d0c00024180001f12d38881200803df300042883ba080e2ff00506c8304c55464000608061f10022b0802c080096b0063e8801c080532300b6a0801a03a004002e0457b0001408228d900030880760809cbf002484803c08007570154d4801202ce2000da080010d071bac806608001af03b920801608439d90000cc80d8082a353000114805c080195b156ddc805803d4ac000c0800049bd75cc8018080013d1d1c5480420807591000a508044,
  0xd8f258001e080012532bf74803808020290ac7a4803a08000fb0160c8801a0806d5d00243483660fbd58000c080010d00fb908058a19ac000560810e8b004a2c80044af9c400240800107090144801e0801645003828803607eb4c0024080417b000a7480120813e6d003a50801a08024b50020ec813207c3d80058080377f008a18802a080028d88d43c801a24856000222ae06400440801ca3001894813e080038f00ed5881c6082b9c01b8080ac1b00c07c82f208009490701b8823408001a50e0af0809808023270057a0801cbe1238001a0800e17003d8480820558f0001e0802149040ee48042080128f0018308024086e9f3000168804a02be640012080378d0011f08076163974006208001cd00b6c0800c080280300af788022080095f1bba24801e840b8800bc096a24f0000108052088a8c5000084801a08001f700b248808a04f4e40016328458001412be70006607340c0238,
  0x33ca002522e4a9400ae08ef6000a60866c6700009c801e239298010a08010f3018b848064156d44019401bcdc0004af926c0002023d38002208004b10a9e2480020822ed7000dc08040081aa110017408068081d5a9000110834e0800ae5111d2480b808294970001148006080062f1dd708801a080dcb5001cac8018080a7bf0036d4802e0800e35001158801208002dd080031300d8e50090080edd7002e148030781c5c00185519040024581664002a0800305099c48802603631c00700802ba90099b4801e08000f13ee8c0801e08436a900005480f20d9be0022201ba1c008e0801ab10072c080c810a2f0019008018d7001f5080420812b570000fc802a080172700a0c8801e08055fd002ae480086eb3f4000402355c00060dce78021e08013bb00222482d404afdc004a080a001000260800c0800f43001298806c256bd00004080007f080009d01e3a900480800bfb07c8488018,
  0x66ac000052458f9400720802ed3004b18806c0800065065e20808a08011d7009c54802c08005fb134ccc8036028a38000608011d1023c1480187ed1740010084303900008480b43bd534006c08002dd033c54840808006a3002ff48018080cf79002f4c800208f73df000028800c08012470cf7708052d7bd0400aa25c43801963875340020bd52e4004e08000e9050870810c97ab3800f0713e68015e02e564000a08000290bae88807219407c003810483c0036080107b00d8c8800ab2d13c003008013ff143fac805c0800a7f00221c809c08004a90109c4804608067bd000be880c2080283d00953c8078081a53300098c807ea4c528004808011ef002918800c3f0dc0015697753c013c3a2474023a344ec8002a08103c00624db75000a008896990000f0805c08000b3185398801c1c25a0000c0810651000978803e083506f0001648096,
  0x802383030f00802a120e1c02d2b48be8018c0800595d2ddb08010084d4a1000030802408001076324788072030bac00620800c830018a0802e70fa04000c0803c650237e4800c0806ff500612c815208aa0cb000050800c08c6d800120800bb90037dc8016080064903697880060800b99002a9c808608027c50012d0813202515402d6336b60006c788c68004c0801af3038370800639b604006c909e040006c7d7c000380d26d0004c0820c09000168807236e88c006c08237ef0007d4802a1112b8001402f180002e0802ba50083f480300958963000024805c081d72f0014b4801c0800c9101b3fc808608005991b5678804c0d9c50003608b63bd00009c82400261b4015e2023b80036120724003a080009d0c0be8803e080178d10370c80580d51ec000e0800755032c2080b80800329080044300819100ea089959f00005480e608001c10800509017871019608343bd0002c48212,
  0x8007e12bf500817013042000f00800a7b025940827008097b10011e0812695b2dc007c081d86d0004a48030206fac00020802be70aa99880580800115080044904b7090002180494032a0631900028080038f0056a0806cc4de98002a080022301187480420800dff0266d0800c0a20a8005a08116dd00099c8072082bd29000900801a55eb3c00580800e2102972480420800e5d030648800608a6fcf00003c800c08069010002f480aa01ed60001c08000530800301035b390026455b94001608017b30d22d0803608030d70104c480062f2d58002a08000654bb4cc80ba0ec2b0000604082400420800f4d135f60802c045aa8010808057b501c83880e20800f5303ba6c80c29fc0b00066070f940054675d64008204ba6800180803037007de8802a0803833021e1c80622c06900022081564f000114808408023f3000a5c801808143690012b4800c0b6b5c000c7aacfc0042,
  0x27cc8005208000b51f6b0c800e01a84800780803aeb014cd8804203148401ba082327f0000c0812809677000b44cd878041e0800a930ae75c80aa080051700bdb8800a0802add0cd0bc800c055e3c004e0dd9d0006c022a880054c44130004abd9f7c006a080119b0013c8803203916c000a1a8c50001ab284b4001e080009708000e501c8e1003a080050b03aaf4807215bf2800440800071186a0080709e3b200056080c29300179c800a0800851001f20807408007570602f88060080384b03f59880541eca900364ab7878012e05255c00360800059080037102d881004c080d9f1004fc8804a0803d7500b74483481986a401ba080eaad006f90800c080739f0002b880143ad5f0001c08005e7030138803209635cb000014805a0808b0d000dc080286b0fd0000e8732540010a9dc4c006c07be340042037428005a0800b930070d48012,
  0x9ae2ef00000c80069136380036dbb00400080801c4502a19482c408093e5008b2480d61a7198009005215800c20dfea40010080b07d003204802008121cd0001cc80540802e2d00145c84f208007c32151388004231c60000621ff0c0036036bb800300808a230002b8800208029210289dc8018080786d00d41480280801093029b8c805c080092f2d373c8142100021d0205388092080022d00df4c82c808002958a89dc802003457c00122217d0001c08009c7271c3880380226d80088080076d0024188096080147532795480480840f3f0001448084080061101959c803808196ed0001f48018080577d025afc80221179f000ae01a7e4045e08001b77dd9f8803c08001df023000803c08002810b92a8800c0801127004570803405c0b8002406edc0001208035770144cc802459bd64000e029e4800160840e5b00003c804e080f2330025b080060800cf100252c8056080033b08676880a8,
  0x80030107dd8480323b36c002280977b170000108096080a283001394800608008690aaf68800480c250001e100002fc39e0480f002ad740006080d2fb001128800e4cee44002e01bb1000a2080c39d00380480b4085723f00012c8008176054002e08002cf080031d036d69007e08016bd00155481b2080094d1991a8812a0800293019644838c0806295025b5c8016080024101d58080060815ba50007748054080f0010001ec80780a9854001e0800371004260804e07c34400305aaf5c00320804e1701e7408060080041974738080288e047000f625c344002043a1bc006412fbac0026080faab003c5082ca08084ef0078bc80cc080e4310004dc801608c7a8003008c8db9000018802a64d6c4002a080061731905080200a2950004e2244f4002809dc9dd00000c803ca7f2140006660720000c4ecbb800200801ae3003838803008005db00381880786947180022,
  0x1bbef8001408008e12433d0800405cd18000e2f711c00520801a4d067818805c528bf0002a1adbbc00d00800c8380d09c807a01ba1800a00800eb900f048818e0acb8c0412080610f0179e880ae084cb4006822c22c003c0800397004624800a1cd2b00026691a2c0036030d48000a11e35c0012283500003801ebb0007216f0f4019008004b1016d7c806e22f250000c397e68006a080aefd00029480f20802a970117208042082fc9b00023c803c080817f0007c4801e3b26d800241487e0001c080017f08001910104e90002168754003c1acfbc000408004430114e4806e0801ff3032a38800a0801c9917d384801a0806d7b006280809008030d701246082f23f5f7c003e02f20000460813cdf0001148024080026b277554803e918770017a12aa840172ce6b98000208004c70033bc800a080001d0d86c0804e,
  0x80074500ef14800a0dfa8800e4080001f08000a72b3591004808004c700ed60800808032ed000af0807c0801e2b04f248806808002f904752881c20805d950125b481f60800b3f009678814a3317c4001408011810013c4805e087ae000122ebd440044094994001208003052c8e5080520b47bc002a288a080032086d6a90000ac80c608010af004718801c0800ac1001e3080540800f0702d918805a08056e700036c80300800b6536423c8068080164f1674048078698a6400ee08020ab011d1880c808088fd012808803a204c0c000e080481d004fb8805401b55000a6088582f0000848042080008b0a794080c201b3c4005e0801c4500768082900369a00042080020900eccc802225b198004284635402163ed5b800440808cad0063e081503690400004033e580042080095f002034802408004bd06012c800808002871af104802a5a1b98009a8a7c2c01040a825c00ca,
  0x7cc1e8001408013070015d086cc07dff80016080003536018c803e0804207000430800c095518000a0818ead00024c802c080a38700019480781c0e04003408003d122185c80186e360400240818f050000b4804a081391500050880880801e89000d98802608147bf0017a480660800e7d00f460803a08052090307a4801e080074f029c10800e0800b3f00ec24804c09152401740800151080048b0136150036080016f080049d010309002c080040f09c610805208004250065f4803e2678f0001e080bafd0039d480160824623000498807208015b500efac804a07d6b001540800407009ac880bc08079ff0005f0801237ab6400d82433340358080006b1a89d4800c0802c4108dffc8002d5f5b000900803659003470800a08002e70302c480740559cc002408002dd00e11480d05b497c00480851df300021c80320801efd00188880a008002810061f8815208100c300047c81a80800e95012b1c801e0809e51009bb8804404eca0002a,
  0x148bfc0012080098f005280809836797000165bcb6c001a081f0d50005f08082377ae4005408008a50193448006777d38000ccbe320000c0d9488004e57717c001e0802069007c508024026568004a3f414400645da26c00c61000007080004f976801400e01a87c00a608001f306e98880c2033c7c007e0800eb12d75f880481ff9a8004c01f7d002d206223c02a605380000520801d9f038784800803731c000408013d9003d5c806208007bb1ca480800a2d909c00bc0800ad900176c802808004bd069d74803c11381400aa088c5c1000128802e08140f30000cc803808089b90012d4805a0801c190043a8800a08094c3000c6c8030033d8c001802dc0c004235ca900156ab28a4002a0806cf50008d080ce033ae4008408023090ddc5c80840801cc910b154805808002d70156e4802a036780001e5bebdc00f6,
  0x54648c007210615800440801a7d000be081fc2e8d98000c0800dd5018ab080140806ff50005c88066636ebc00344dbb6c01aa0801c2d02a1208200a4cc6000e40197f8012428000039e9430c0b008287570000b0817e020364003e0800283016e0880580801a870025088066081ec59000144804e0800c770023a08008081ed19001010808208005090069e4808603178000581a6df00090381cf0000e080f8ef00011c8034080002b08001bb1d96c5000c09312c002a080055d023040801a135de40016080673f00e5e0800816c010006608011ab13a56c804e07ca38003074bf8806be0800d1f11648480500801ad70097948018035594007210bd8800ba041054000c0802353001fcc801c08020650db7bc809c5a8de400142387fc002e04fc6800843ef8b0002608db1d900001480160817ee100103880060800b4701a9c4800e0a58f00046,
  0x53da140014082e99700040480640801d5d001bfc800c080c8d50016bc802c08290c005e08bdd930000a8802c119080003c0801a0300152880280d76e80044080581500aaf0800408001f30847688014160400002408003df0219f8801608000c109b6dc801432f194000608011c302e228802a047c8400ae0800e1d01dcc8804c08010a503b010806208370e50002a481506f8b3401b605bc40040e9cdcf4022e0800107080048b01fc2900100801ec70007c8801e080397905ac3c802408007573e37e480fc2eb21c00060800f17002fa0800c08005cb034788800e7381f40004080046300795c803208022750042808010086afed000060808a0803607008e1480061d3ac0002020b700002208008f935133c801a080195100b8d88030065008000a082ef750001448036083edc10005e88012080002f20196c806e0f818800040adee0003008001af00e7c080746fea08000a4de50c003c,
  0x14716c003608003d100a3d8802a59432c003a14664000740a98dfb000008802408298610002308004171bb800080801979003298802832b5d8005008002bd286708800c292d50000a348f6c009c7bc29400120804505001800802008001074971408012109d440096021af005400800101087d30812008de533000050807cced708004e0effac009e05c2600004084f70300037880540805411005130802cda8ac80052081b4a5000234801a080014b03d900803483cda8003808005990d45e8802a05021c015c080b17900367c8004020f4c006227cb30000a080079d01719c805a22f4e800440800bb7130f008010080015d00daa0800e862214000a080262900243080b408004eb01486880ea094ae3b00000c85ee08043390017e8831e06026400200e00ec001608054a90005d080080a2da0004001fce0001a0b8aec001c,
  0xe23a8003c054280006c08007ed3758a88046081814300078c8060095715300000c802a3000003a9bc08c02008069b300bcf8801c75f3f0007808001b7116ca080500802c9303700080f40802719040bd880c80801e3d00b8a882400802417012d1880e859a018015208165bf0003d482260800cf1290ec881ca080273500ed748006505e280006081406500017c80480904fef00001c800c07285400220800e7d005070801808000bf08000e524f48100d2080279b0ad8ec80ba0807589006b888056019fc4002808496af00009c8018083d7050000548014080073700d0e4801808395fb00022480160803cdf029ef880ba080017f37f1048126328c9800ba110d3c0258080eab900012c842602a1f8001a080230b00308c805a08004638c8ba080060800de70016c480580814c6500024c802a7a60100014080615b0019e8803c0818b1d000430805e080094300c8048042145a7000d23efb74001a0346e80066061ce4000c,
  0x8002e303c7d08004081f8ad0000a8805008000950800175207369007208235c700019c80100b727c003c0dd4fc007245d728001a96658c011224d05003020801b9d0021f480b405d59c016803a51c00160800a1f018d0880301bd728000c248b500002080335f0757e48016063ea000120801b5900a5cc80080853f170000dc803c080e68d000104800467ccec0042021408008aa979ac00ea01a3400074027788000c08003376331c0801c05c17800a2082a1e50000b4812008005fb00eb4481a048674c013003312c011c046804023808006d3003714800e0876f87000020803015adc0001608002f5080061f00c39d00265d786800120502e4005e04d3b800120eea7c011408004ffc3da7c816208003fd00487880080800133045f388012085f4f700004480480813297000a3c806cd753cc012c0801b41018dac80c40800a9309b0048032,
  0x839db50002ec800a04b5e8000c080091d007380805a2516640006080089b008ac0800c8c0da800d20800139031c1480240802a1d02efec80a2083b00f000168800c080a561007fe0801e08000832a543c804e0cf7380008243ba8007008007cd0072d880bc08001330800139103a210042080174100fa4c80460800b6f001e908080aadd10008a48862c00e8065dfc00ce080e14f0040708066067dcc0348bc960c005401b434001e079c9000100800371012750804a6e3b6400280812f8f0008c480cc083a9010000cc8368082084300008c812a0810631004e908050080a135007af080060800fb5001624800a0800a8b00ba3080320c8254002e080149900f2d0801232bc140006080076d007020802430cac800360805e57000684803208006df00b9d8807847f228001c0802a6b001da081160802ecd00dcdc80700803b210005f480aa2a61c002da879234002408010850023c4807a,
  0x8ad7ad00008480200786dc005802ab1c001a084be0001603294c00540800e7d00405c801e12b9d000b4080127d032358807408027730a1e00810810c010003679c27c00480800515428b6480460520f800020801bd70c4de48076933e88026002750800160892d230000b4800e0a0fe01000010801c08098150001c880320e90440010448d040342090fd93000030807e162bf40218173ccc0178080003508000c51ebcad0008a1e8c401120801b550330608026025ae4001e08010852494888028080881f0019c88078080136d001158800855e63800060800ddb29293c802208000f10213d8800e080042d16b314801e080136900f1608030080084100280080300800f671037208054127558003a191964008a087788d000030804a056044003c534b2c003a08000df02ab70802a08026c900129c802054e6d402c4252e44012c167ef40168,
  0x511bd00028080b45b002ca0801e0ab76f500000c80080800191080020b0aaf8d00dc0eb3d40008080114502102c800408004b14d436c80486316d4008a085839d000060806c0801db30d234880f8084b86f00012881e608009070247dc82ca2935480150208c480042d2d82c003403162c001ed6d5b0000c0868a5f0001088036195b94001e0cfbd0001e153e04009007bbac0006080062f002838805408005db006de0809207e9ec00666143b000160800de7398dcc80560a1a08004033298800fc08001330127e080140701080064080521500bc108018541a40003c23c568001869a368004401f31001560c3be40094080043f02385c84880804fd90002e48048207db40010080076d0086dc803802825c005e0800b11003030804208019310036b480740805db90003348004a561a40030c42dbc00240800bb9004a7c8018,
  0x8001f32f5ebc8028d7a7ec003c0811509000f0c800c0801003002f94802608024dd000c50802e3c720c00907b864c00780800503004554806014f8bc009208055e7018a6081080800971005c5080c408050710009d881bc080015d07b45083ec1cb66800f604a3b4002208411a7000048802a081bd6f00012c801808004bd1c5d4480420806a2b000f00806808003fd003af080ccc7d6a8007203f86c00120801b7300235080460800949815e5c800c0801e17000a7480960800a633dbcc08024080095f003f188054022a70009e0801a89015a04801c0894df5000114805c08002ef08003370227a5002a08001610552108034035088006e6e86cc0112029f28013808000ef0a354882e808000e5d8a12881e808042910053d8801201f9dc003008ad55d00007c800c0805e7300553c807c06dee400a40342ac004802d8fc010e080abc1003bb0801c06dcf801286e7478001208042c5002d34805a,
  0x52c938000e0805d5b0064ac80521cbd0803500801e4d000e6880de266d44047e080abf5001680800e0294040004082f07d0005c4800e080005308007c902b541002e0806f7d003564800c08000c77376ac805a08026b3007788802005186800300331a8004008012b50015a8801a023f14005208005cb0029a08012080444b003ffc80301992fc00180800dbd0496148002388ac8004008000bf08002590753d9003c05b170000c021048003e08001b70290d480960710f00048278a200054029038003408000e501ec30816a3bd7cc036683a9700010080059f0054308002080078d010b94801c0801b2f171a44801a094d60004608005bfaca16c808a08001bb290940805a08015430cf7bc803208018d701c1188034303840002408003730162d8807802488801c40806b0f00250080120819dab000154800a13d5f8007a0a1b640046563d18000c080024b00a2f0804a,
  0x8acbad000060801a0b5e1400c002d74c001c08000a311db7c813a0769c001a2080040f3cfe048048080095f005cf4802c1762ac00222e36b00032080580d028234805808001751d23748008039f7400180804283021f4480840863c43000044801c08002f904e1a480da074f68004808017e1000dd880960a698400300809d2d0046b484c2081af9b000088805208014cb005eec800c49713c004203df0800a208de38500003c808008020630042ec828c0805f95005064804404d644002e4705f800185ffcb8004a0bb3cc0058080f17b00030c80120802a97002a90800e0465a4000a082af5900006080a2083b12b0000548018033684002034759c00ca08006650ce2388008710098001203a9f4003432afb4003e1ddd4000340800649004548801a100001f3a3e8c8048020c5400e436e714000a1876f8004e081260d0005ac8042,
  0x11c644000c08026c300070c800638a680004606dc2c006e080035b004fd880280802db30171d880720800083080011509ae55000608021410083b8800c08028610129c080c0080009d4869c08116081aee7000afc8006034fd80018080e6bd006778803a08001fd01abbc802ca217d4007c080f9a3000114809c080042d0933248198171e7c01d608114bb000700802e03cdbc007a022510000c08018ad0aae58801c08017770538e08044383c480040080177b043f98812817ddb8007c520e3004b20810b830000f4800a080e34d0034c8804a0806ac1002a2c801e27a5b8000c0809aeb00127080460827ded0000b4803608005cf00af388044158350008aa61f6c004808044db002fec80a02baacc000c0198cc001e0801c450433f88006081c7390003848020080091db96bfc80060800f4300c92080360800f6b01298c80940750e401ec080136d004b248062051e5000760803d1f03bf948132,
  0x81eaf700043080c40800a2100caf882c60808d850030348018081e6e30005448024827d8c00820800a67034da080ae2fe83c009e080121f001e08805801b55800507f2d580030080e2430003f880640815f79001110801e08011e70f8454801a080085d2b1fe0807e1acc8c00480800b472747e480e20e3af000d80804be3002a6080680814b5b0001f0808e0800bb7003d2c809608004ff8dcc78805060ee88001804cc18035a080018d06b91481560800871056c1880100800c11415578800c080247d03d920813808002832ce1d0801a08f5ac018404a6c40018094b189000024800608007c300a81880180814507002e3880140518e00024044768000c08020290015408016080d3eb003dd4801a08001d301756080240800869004ca8811802353801340800059080010d9e650100100800da300eca0806895cc9002e208004250850fc82920800955811188800c08053fb01b030807208000c108000df039085001803e4fc002c,
  0xa983800425b41a4005e080023b009a98801e08012b9010d948042082bde7000348803e038fec000c05091400601753cc0012080033d713410802202546401d409edcc000808037f7000e448078082e6ff0007cc80660802cff0908a8805e05bc8c008c0f164c00246b03b4000a0804369005118804e081916b00075c800e026f90006a080b79500726c805611f9300036a19a34006408000470e889c81bc1418f4009e08098b10026488066824a8c0282024058018c08000b347ab80809a080166f00354c813e130710006c0800ac1014988800ccb5ce000380800ae5048bb080240800b290052d8800a08001a5021e6480260800b6502324880fc0801efd004a508010080073704083080780802e030030c080620947cc00340319d400e0516f7c01969c2d180036031a64001808177b500009c803208005cf02c938806a0800355047de48032,
  0x88662f0000388042080112d336cac803405fe740018037ddc007418ffc401f808019db00a6dc81f0620afc003c02ff1c00c8080a72d00017c806c25f574009c081846f00253c809c080da0f00141482bc050d84000c5c136c002a080141b001d70802608006c51e63f4801c08001d3023fdc80540800eb901a304803608095050007c8801e0855691000054806e08ba02900004080a6080037157b4fc81fe080003d10663881be0801d6301a02c802a081e17b000d58800c080815f0001f0803c0e165800548241b0000a0801c8d00179480b60886d0001621e67c013e0c9d3800f010000d3020d7880a40800ef900c3208012096efc004c033cb4000e08005a700a688801c0a9830002008010850f9ad0803c17b0a8016026e7580204080a061007ad08212080043f0119548072ab9ef8014e088beb3000024811c0343240016080535d034c98801a080062f6a8a9c8036,
  0x804e050002e48370085003b00003c800e08f584b0000208078097e34f000010804e8d1244001c08001a33f546c80140804787033f048036080ac93000458805e0864567000024802a089fde500007880363756840014165464002e08012cd083388800c11985000300ff2d000f23531f4002e08007e16168f080a2080284907eedc819801d97c00020800f5300705880040b4e7000327d0a74001c84c234007408219790002b48022092058000808001fd015248802a749fcc0006080149f009f28809a08012bf081f84815292450000780800af1014870808419aa580190534b2802f42e3e00024808024b50056508060080179f051bb0801003e010001a1caffc000a140988007808003a1011238802c083ebab000100804207268c001e0427c00072b9407c006a08277f70009d880620236e4005e0822f5d000e2880660ec1b40062,
  0x27202c00580800407008f4c8140470cec002a084227d000050803a080079d04e03c80500837a6f00013c805e093cc00116b136f4004008036d100072c801a0801d2302ada0808a2acdf402c8bd0f2400f208b37c500005880280807b170108788050055c18008204146c00962e4a48004e08000fb0accec806e13ccc0007c082574d0000a8830808129d90003e8800c08069b50030e0800c082b583000178801c080246708c1f080c67c1f6400020343c00088ba1770000e09c9d400820be8900006190f440006221418003609620400f68c12a0000e080061701198c8018080c49d00022c80be08151630000a8804297f41c002c0805449001aec80102df39c000c3aeef400020843fcf0001c0800c0800b9b01d7888004080276d0d2ba08020100025100da208016080406d02d96c80020862ecf0000b080420800e7d002f4480ca028a88027e,
  0x4fd1ac00280808369001554801401dac400cc0800239541a2481f808000e5080023b039acd007e9175600132080b9e700026c82ac182c3c02ec08011ef0024e480022246f8003a21786c00240800a9700cfb480600839769000114804a2be278001e1756b400160815f29002850808603156400581946340092047830002e080008963f0cc8030080021d015474800608001a506c768800e03885400100802a0101d6ac8054080129708ddbc80c009384c00f8438284007e172f1801ea0ec1cc01c80198540014a9e5ec00c408012af003174800e0809a13002f48801e08016a900ddec802298f6b800200804bdf025738802a080127d00608c804e5d6088008401c9100348080130d01cbe080ba08000a368b31c80520800119325fc8800e173314004c7f5abc000c080152919ccbc800c08e23c01027894e0001204c3ec0014,
  0x8031ff00c74c81ba08007b500259881140801fe105ba1081bcc404b800aa0802d9d000734808e0811fc9002028801a02b44400128c7bb0003cc86ee8009a0d18ec005c05b834000608002e30b64e080360869d150000bc806c0801ebb0e0e54802e080009d02f88080845dd51800681095e800ba08015d7017174800a187fe001405af820007204c71400a608023c50020d0810e2a81540018080050312e0f480360800f67162dc88282080661d01e564853437575c00200803103010654801c080c3a7007e3c8002087040f0000b0802804de80000e084ac470000ac800c14538400180800ed10d10a48024080040700cb5c800a0800097050640801401a3d8009a0805ffb01a604804e6bb5a800740800bcf089fe080a00839293000060801408122c9000b3880be1b557400480c27cc0032038c48000408000674c980080620800f0d0010fc8012028ac8001e,
  0x22dd001b605b0bc004208002b303dda08108080328d01aa3080060810ca30050f4803608001c9026118801a0800be912fac4803ad93d10001a06095c00100c15240050080033b011adc80300885ecd00002c8028026664005c1499a4005e0808c8f00196881220800cf700bd6483ba080219700eaa081500804a45014080802408003cb009548801e05b214001c081f33f00024c8056080009708001154aa1a900100805aef026dd88032b15e8400281790f4002408021dd060b94801808031b100510c80120803275002898800c080024107e1b08018080008b080048b02976100540890d7900004880c60800053080016774aedd000e0801471004bb0809c08006830567e8801e0816513002ecc805214c77800ba0800f17004cec8006080010d9a4628807e080028156c0ac80200803a87001c94806a08e043b000048805c466a90000a04392c00540800d4f038bec80060ade080078080207d14da9880fc022200018608018d700141c8044,
  0x80863f0079d480120800b2300645080800f9eb0005e080019108004ff012a4500560def68000a08001af3dd7e4804a69c0e0001608011a7005c7c800e08000830bc4b880180800a390040e88006082dafd00085480a202d668007801d30800040800527040e608018269c700380c997f0023e08000df080013706e4fd00200800d8b002ef48208080048b04b0b4802a08006ad0825308186357594004e0800a8b324fd88030133f9800140ccfe0001624cd2c00260800c0b0e54a8801e0804e4f001544800c0ae13c0052080068300e2b0801404038800603c5df80130069558016ab5bf4c002e08016090093a880d4080065b0d94b0801208003d1030b9c80a82cac340250a7bdf4007a4f598801a2080152505b89c80c20800d81001300800401cf38003c086c2f3000180803808000f108001150216d100721155c4000607a0e00030089a373000040802e08001f3030414802a,
  0x80031d02ae1c80aad86a78002e080a2830026ac806810739c015004444401860801bd9003f2082f80d6830004a0ca0b7f0000048010080037791e8948066800730003e08003f106459481e40404dc00320298e80028723fd8005408002090077d0800c080079f016ae8804a1acabc003408010a50132cc80480827e2300011481340996f0700001480407013640030081a0ad0002ac802a2a9510001e7644b4003208032e9000650803c0800cb50019b880540801625010d90805208013df011544802056920401140800a49789e6c802a055ff000ae04d294002e080aee500afc88008648d880010cdef180146080017b7455a4828008002dd005244820c08000672119b4804e080079d044d28806a0800dfd0171cc80140800cf100f52c804c075834007208005d1016e3080e0080006708001396ae8b1004203474401a4082b40f00005c807008017b3015fcc801208006fd0039c08036,
  0x81a93f0000f0803c1fa83800020b792c00fc2c90ec00400826f51000eac80780800bcf886a04801a0800bb90014f8808a0808ad10002cc803413b42c00b04aeda400ee0800af30031e0800c31d9b800020604fc002e080b3f90003788056080052900922480240d2a64002a1b40600028073fb000245998c802120e7e24018ad245f00138045960000e080078b17c9fc80820800551002a0080d401b878007c08004b1003c6080541e667802303cddc800ba175364004c04bd5c002c94cb4c004e0829d070001d8801c08000e5037320800e10c7e4008208005ad0f8a00803808000bf03c9b080e81bc840004208006c51980b4812c07c47c002001e6f40066bdf9280102080c2d50001f480283fd19400020808edb000880801c0800239087438805aa1cf3400123c9ff0004a5ef96400e8,
  0x922fd000421cc27c00f01d582c008ebf9910000c1b2208008009a76805fa096ad1100001480780813f190003ac812c441b14001603cb10005a1aa20400080475cc0046080560b0005a080787c899000780eed40003008001b7031260801e080064900efdc805a3b6a300014757688004008512810002e8803c01c470004e08009070026ac800286fd5000d80808f650008008010bbdca000960801e070b36ac801208005090fc690801a080b65700019480100800641007284800e2a9ca000a00869ca700006080320801f850f3e9c8054c761ec02147da51c00ec0800a391ad704803a081f2350002a0808c01b4d80028080061f0247c8803c081097f002880808c08025f700eac880820829ff500080480b6275f3802d0171038026e0804087024bdc800c1e48fc00360569580038080003b0457e8800a1394040042,
  0x4e73c400181c96cc00660248f0003c080057700b8b881cc6432c0004e0809cfd0057cc81500535a400c00a8f8404be081c0c90006088046082da4f0000e4801208016eb000be880146f2f30002e25257c008605d5c8007808002830108f8800a08004190bd0548098d134c400103432e4002c3761fc0036080269b000cb08048080648d00bae08096236c0c001e0803dab021278805807ab38000e0f6b14003a425838009808007e1a9e2688046927dec01b0c329dc004401cf6c002a08000f105080080880801709109050828a42fe14004008002330505bc82060800745006bb0815608073df007d9c806006802400640806c83007314802a08413b9000048804208012d101c1f4800608237430000d8802c065960002208072a301b7d4808a08003ad046668804e080026b62bcd4802c09052c00300800283063d94805808845f5000084804a,
  0xef2a000241d48f8002808003b900e9b8804a01aa74017e080048b00322880a8021648005c08012472e79308052084b59f000114818c0800ce306d1f4801a01ef8000060f7c240072081aef10004f0805a080a83b003794809073e854001097c2840024081164100056480540a937400562b5700000cad049800660809e53000904800a0800907151398801a080024b04a524800a0800bcf006cc080624aa8cc00540800209d9b254802803c714002608001df012ef88030080028d01eab880163ca884005a414ee8005c7270c000760617c402108a2c64032008046c9002464828e08008c3b686888138029fd800180807a690093388034080071f009330804a056a1c002e080099b018420803e080134917c644805a09d15000520202d4006c01ec9c001e080335f008cb8803c0800493154e008008099d90000a08695fb0000b48008,
  0x37188028408dee0026278f774011008ca4e300005c80900802f4109946480220800d130af06880020810b130014ec80069a1528000a1b9dec005067708c007c08001d3085a64800608002cf08002e7015811003c08005a7035b388020689c08012408b7a4f000090801236aa94011608004c1035980805a30956c00160800049060a208026080380502919480640806b2d001c5c801e166110000c08fcd5d00001885a00800ed1003af8806c0800a7b009420806c08029d70009788002080080500341c8030036b2c002a01e73000127e0214000408ec95900006c80060818ed5000858809c080df01000360806ea30d14012034a12c01b001a1f40144080cfef002b94804c07c73400680800293013124800a7eada000486fd83000142064f8009608022390245a48046b8c770003617933400546f8874016a080138b02d20881c61a181c000e,
  0x80059500e09c808e02ca78010a0800d3d009454832e33f82800062e42ec0042080022300a9688024080164f01a9a0803c08068ef0065b8802608026cb0effbc801808004191030cc804295fdc80004080283f042960807a080159101aa64807c338454000e080472f001bc8802a03bf8c00f008006cd0bcfbc80dc2918c40312080004308000490730c90068088fb670000b8801c41088000744f11e80018dc0c2800600866a8004008023270065888212086d4210000ac819c08020ed0006fc817c3983b4000a08000e5055a40803637812c002c8e654400126225c8001c08000650b2620801e081902500171c805a080051100d9508002080074f0261c4803a08001eb08002dd00a1290090085aa790000488026021e6c0028081be1b00120c804435a67c00160800493021c78800808152e100042880b418b3900024037f8802620803aa502b1648062080060d0aec8080067b5b6c0046,
  0x820821000834802a0dbc30001e0802d49000c54801a080017f0111e080460800d8b1401b480060eec98001408004d5035960806403e628008a080038b0176dc801420c42c01f0080141b000c9c80f23571b8010e08ed6b90000148048af62bc00d008116f50005648008a06c9c00406897cc00da03afe8003a29ef5c000c3fab9c0090254b140054080159b02cfdc811a0802cdb04fec0819e08091f100e214813408223af000524800c43cd8c0028080ce4d00432c8068080050921eadc8168080708d00039482281459c40034080049d019494808c0800b5d082574802a0802ed30051d0811808000b3171cc08014080016f08002e3011669000605a8fc0004080a1c3003654804e085dacd0002b88002080064d0497bc80220800d1f0ad3a080720847c0b0002ac802408003f503263480960214c801d622dadc0214216c5400aa08010a50451a08018c237d000d670ee940020,
  0x800209012d3880060710ac005a1669f8000e0805ed900056c809a1b34f8000e0888e0d00004c8058a16bd40144098bbc0030081392d000da4807e080006508001c1049fc9000e08142db00023c802abc312800220bfae402ea08134810002208252080024175985c8006080514702b6708036518c9c00042d768c00a20801181035c58803c084eec90000c0802608005ad1bcbd4802808003a151ea9c825a08012530e5ff080ee08034af02af248024457f8c005c084cc2700008c802a1cc94000b208f1c0300003c809067697400720800161297c4880720950d1300000c801a0275c00010382da0005608008db007cc4802808097490003fc80260800dd503906880880bcdd8005608006a10c4e1481fc083735100015c8218b7e27c001808114c10008bc801e080ceb7004e28800c080055700b4508040080057700c6f0816e0800bb9094a3480980802ff50004ac81200800a57004c54825c0392640024,
  0x6159000061dfd540092080080f00c2608016080094f001aac80080529540012087f56d000080801008048ef0176a080b0080364f027100801c080008b0a44788014192fa000cc080355100d17880340801369005ee080c808031d5017ab080228b8bc40020b6f9a4006c0226840070019e9c000e0cce08009c5633800004bb07e8000601c4940066080028d35d7e080565193dc004221dab0004c08000a70174a8804e7be7fc0072080240500073880b630940c01f80809f5300e9bc80420803feb0003f8819e080013901ef2c82d608002e701f7f0817a080b6a50002b480520800a8b0022c880060bf16c001818c894003c0e2f8c00080803469024c8c801c32715c000e0803ed7001420803617fb640064080115f015c24801e038df000244ea2d8003c02163000300800a49004cb0803c08014800baad742c007e,
  0x8286510000bc802a080cf000304ea090000606c1ac004e0c2f4800a80b5e28003c080006b08001078ccda1001c4b481800e608046010029b4805208000c10cf918801e0803e2900297c80960861f4f0000f080120925ec0054080018d16431c80080257ec024c058ea40084085c1f10001cc866c081f55b0001648030080268f03313c803a0801a05059178801208005adb6a69c803c0800b5100b22c8042080025f0134288008080040f010bb8801c0806731000780804e08007090e39c4805c0806e9500260c800a080a4cb004f38813808001d3a27d2880141bc580006408f2f8000202774c005e08029e9014448802a0802cff0479dc8062093bce500002080042c7048001e02966400bc08002f502c074802a35b67000783600a002ec08001070800265014e3900540800859001aa080060801d9511bb2480120806d7b0058b0803c08f628001444bff0009c0802a6500111883527def440252,
  0x801d63000bdc80080800f6b0140b480220800097080013302e6c90122403e64001812acf40006101398000a2fe16400e608029a1023318808a080080f006bd4802407758400a2098be801120836fd9000264806e080478701b9888010080855d0055c8804e080049d31a3c480381d5694002e080001108000175fb6810080080b47700148080e20800a4900bd54805001a1a40006054dd0007208016af016dd4804e0805675002b108082034fa4011a236aa80266080247d010714803408593b10000b4803c0a5a8c00080c5021b00000480040804dcf006174803e0afc3a7000008801215512c001004b69c0024083dd890000848042080142f000f78801e080059500a17c80680801c8d00718c81a80802f0502577c83c6048ae000180e5ad0002c61dc480024080152b00be70800a087ab8d00006c80a4080c56b00374c800c4e407c001c08006472b3b2480200a664c005a08056d5003eb08036,
  0x84ae2700004881be55f6c4038808000a7028044802c1785d4004e083df0700011880285b9ed8003c10518000125c6c34004a0811cff0004e8804e33575c004e9224b00078272d20022008072cd0044a0819808003730b559080302f63d000140800841121078804c2aba9000080814347000200800a080d3b10017f4807a83dae8002405fe10004e08163330021dc80c406e40c00540800a751bcfe480860816ceb0001e884260811d3500019c801e080176300eb30805e26934c003208009c70261d080040801091006ee8804408760450000a0805208005d10a59cc801208002cf080045d00e269001e35f0340108080156701914c800e0800665003a3080ea080150b024bec803c71524c01a2080042506126080c608002b320e404828208002c5009e7080081055c00024080015101c50880a00dce48003c03864000cc3d2948006808013c301aaf8805808001253390788066,
  0x8002cf040cfc80120f2818000c0fafc001500803347010720809a08340c0008026dec002408049df000d9c802285b3900014082358b0004188016235a1c002401ec6c001807dfac003808b1c7f00008c801208009258d6e50801e08000c10a7b94806a799f20004a08046d30066f4806002cb24007808791c001810bdac001629874001ec20b15801680800d6957c61884749f8f7000d8082cc15000180800207c22c001c0dde740038080008908001750de31d0046048b28001208000d3022dc4807e8abc2800964d0514000604c2f00008081f2b50001a0802408005db0800709003809007808059db00305880600dda580006a7c8e400847c2524006a97ce00002c080a9b1000638800c0cb990005e08000f1080038f043345000214f9b0001208002810227b4812608004eb9ae860801646827c000e08003fb0073b88028,
  0x224118003e0522bc001010e474006208013910108c8807e18f14c001e0800653022a5080280ba3c000541d5788000c080002fbcf7008078ccb730001e0801fbb06363c804e0800139017e9880060801c4b00d35c801846da9c00d41b4b94042408000173b59d4800e0893d6f000070837e19181c001e080045500398880420814a2900121c801c0809e810033b480020800d8d0018e88028084a9d50001088006080e177002814803c080010f01b3b4803c09f1140026087a5e1000020802aa450c400d6081bd45001320804208025cf000c6c80440839197000124804003cc24006004a67c000e0800239080057700a80900305a6338001e115a6c003a215ad8000c0801c810593d08030080068500f150801e077b5c00360800509019728809c0b87100492029424023608028db08bc00811e080061103a764801409ba273000014807006ff24001ebc80800002,
  0x80015b0102e084fe264ddc00400809bdd005a9c804202f3a00008300550003cd87c580028abe17800ba03d1ac00240b322c003606b2e0006e1f97d400100803e7705382c806830ff4c001c08c3e890000248032170bb8001c02c88000480802777001650801e1fa6ac007e0811a2300100880780800c911651c8800208038d50008fc80120801afb00106080520800c2f02ea7c814408001f30d01ac803206ac100006092fa40016081009700046880c00801de10a681880d8081e2e300007880320b2cdc00162c047800e40800dab00fa50800c2669b8017408003d7009b7081ee089843700001c82e819259c009c3badc4003618e60000160800aa900d5e4803808032cb015e3c810c0805cbd01e23480c80801cb5001dd4806646843000160802b4b0008dc8002080030100784080182af430001605cb5c0018c51c5400c6,
  0x800b1500aff08048080f2a70001c0800a1851fc00080803c85001fcc804608002870c6cf0803216867c0064080042708004a9007e55008c05837c02d0acd12c006c927b84023e061e48001208016cf04d79c80c20800b7b008c30801008297df0004b08066050c4c03f80800e091083d4802847640c000e08004bd0b373880d00809c2b000348800c082f935000090801409cf229000008800c051cd00028025e60001e0993f8700000c803608555590000a8800202786c0018080046304f5a4807e080189b00c8c8809a511efc02d608008511c2ca8802c0429d000045c1ac80042083ac130000cc801408022a301763c80960800139567d70804c08001a300c648803e11671c0052343a58007208061910002dc801a02d7600006038e64007008037df000864804408006c5014e2480b4080011508004d500e95d00305120a40060080700f0001fc814e0803001001ed8818808001eb1c2028800c,
  0x80010f505e4081bc08010b1001c58800c03515004920801025052d5c804c08258a300012c801e54d4b80002080024b1208d4801c080020b019f1480f008002ef00cf6c8012059ce8000c01ed20000e6cc22400186e91ec00040800119259fd48014ada3ec002a54daf000763ac74c000c0800067256c44803008000e5b2ba8c808c217c2400460802c87000c188006047f34001e0800065090b4080422ea48400143b1c2c00a608036ad0009d8802a0807fb500a7ac8048080091dd11ad48312082ad85000b40801808011c300777080680821bcf00034080060808c0b00955480060800133080017f02fcd90096080ac150002bc803a43f9f800f608030fb000fe4824e0808ec70008808258080095902fd7080180812e87001ca0801608001856d464c802a54cf600006023cdc00de0833fb500007880300800af1006ca880240a53f0001409a5c8002e0fa17c000208007cd3ad618806c,
  0x8000c507918880242573d000180802d4907de8081e00802cef000fc0801a08176d7000ab4801e0b5270000a31149c01380803229001e84801208002c501c36880440800a1300f6a080600800b29005a2080060d04e40078080035b592c34800c71a24400820fe3b8000808001cf4da2d8800a1bf7ec005009c8f5f000014801247756000d81da610001008323870006908048080922f000300800808006f77b45d0837808003b99fe600808208649a90000cc804a2b5b1800821d700c00aa08003a901d6b0848002d83000a8024ac0003008e8a00052028f5c006c080332501494c803c07371c000e1d815000102890b0004873cc20003c23659800240800a61011a6080900624c0004e084328b00003c8048080060d00a3748044080028102e52c8064065d9c0152875060002a17a8a40052d4a618000c08008216cc7b08068,
  0x211d4002a08010bb0e251880540800241428bb080385f3c00003c04562800960805071000e748082080017f0b722880361ca8bc00241382c4003208026810f6a40804808008bf0331f080b2043a9401701626d40550072ffc00860809f050002c080162f453400260e243800880800b47002748805a08001e70b745c80240a5f1db00000c803016c194002ab0fef8000e178ea4000a0800167016848800e2a8da4002808000e31789a4801a08537bf00029880240801147009ad0809c175c28007c0800a97004140801a43b674003c098c24001cca27bc000608213c5000b10800e080043f007c84801025b324001aa4c72000ae4fc55c01660ff2b80048037d2800421d685c003e08024cd00173883f4c063c000da08013f90df41480427c563800040802dc700a800802608005d100521c805856c5bc0006,
  0x80e01700198c800e19db4000ee0801db700b064804208015c5001da0801a019cac00100900e7f00003c804a505228001c0809a13001740807808064db000bd0800208269c002e080032b3023708030100001108000ad9fb2b1002c080434f0141c880100801b2f00acc8802a08002dd34fecc80c283c6c0006443c5180074ca0a3001b008039b301fff081023b0a74012a08004c700814880f208039af0314d4802808025bd01cc1480629fb560001638e53c000e11432800180f48b8006a7e02f40204cee3d40036080abfd0008a08024186f78004408002593d6e10806a08009f70984b4801e01a4c0008c18cb3800a009ef2802e8080011908001df09b32900924cf5ac021608017270172588084118b40000a0800abd0027248032106eb8001207a074000a1e567000389f9ee0001208022bd011074805202cf58000e01c5bc0028,
  0x87054000655687800783c95b8001a0849987000064803a0802e2d0a3950801825458000600800a817ee1c0807a01983400760804f7501e720802a08001b786a4d4800208003ad0086a8801c080561700a05081220800aed119f2c831e080024b0db8b0823e261d7400300800b152b9314805a080042d165e408098080df2b000a9081560834f2d0000bc80120c3f40001c132798003c0801ae3001b30807a0a156c004c9e9b8c00cc2c21dc003c08001c9080067f007e2500d4080184d032bdc805408002e708a3c4804c08000830569c480440801e4900bc54800a0654900002080292300eb7c80220804453014328800c08181b10004b0806808af9f900004080940801529001218800c4ccb00006046a64000440a4c9bb00000883f608003d115cd1c8060080fa21000164842a0800a932950988086c48d3c008e331710001408000bf0379d8800c031c70001008d58e9000030801a0a18640010,
  0xf46a8002403fd30001015fff000063f7d3400080787f4003405e164001e6643b00020039d70001c080016f015018802c0802d1d0099a081f0042cc0005a73dbec007a0f9d1803300814d5500038880960f922400fc01c5ac02700801ca310622c80040800ae50165b480185403fc00660e2bf0001808027950e688080c00ea60000440268a8002208006d91be82c8020080568d00c04c80940800209453804804e02cf100012080033d0072fc801a089a92d000038809c08ad46d0000a080460d23fc008a300000353900080fc08029a7051d3881860801db30040ec821c42408c00209bbbdc00460270480048dac9e8004a0fbf440018080bd8b002ccc80242cb57c00f60801a21001490809608047dd0082548040193e9c014008016bd00a454825e0e13b8006c0228b00012da1524001c,
  0x8004a323a91080046e4b580012080029304c83c8026483758000a12cdd40044025b74003408020fb008ebc80180831bc10000cc80c60781f80012080009d569f64801e1eb0b8001e5a774c003c0801b37006fcc804e860d78007e0808ad10009cc80ec0804adb025d8c812015f4c400ca08000bf12eee0829408000350e5c6880a403a6f00108080085d1ba060800c081a82b000898807609309c000c0800089080010d1179fd00680cfa3c026808002a50115bc8012081d297000240802c1d1a880016080089f513abc800e08032090066208006080a021000454813c03cd5c01200800d690e33f4801e08001a30728a0800c080975d00106880020800dc77f82cc813e080130d344d88857a080078d00b0dc8066080b747001368801e32499c00440802527000694801c080052905d6248096080002b08000c5aafbe1003c0800d0351dc68804427c32000cc08005fb04e83880120817851000dac8004099990f0000248062,
  0x1be8c800b601985c00d6081ea1f0002a0810a0801bc50ebdfc802808000890715d4805c309944010008070ed01dd3c80140265c40100080d9f700026482e208001b7071388806c080009505ab4080128cb6ec0032085909b0001788018025948001259e91c002a080139d0057508012080013307be6c80181daee4005e0ca380002408341d50005e8801a085cb4001c1d1b9400c20800ec30012b8804609f8fb300000c805c15321402e24097c0003008013910080208004080058f44f8c8803201fab400640800bcf01ab5c80320a49f8015c7268b0040c0bb2180074080149f09967080127788bc002808019a3062fc4802a05c028000699d11c0020298c9c000608194c3000a30802e08096cb0053c4802426262c001e0800b7b02af30803080ac90000e0801d4b000bfc80ee082c89f000438801e080090701881c80b4080096b015b1c8032,
  0x86de230001988054082748b000180803e3bedcc004e05b53800042624a0000c082326d0005e880260ccc440042081413d000db8801608002d71e030c80480395dc001a0841683000188803608070910005ec804c83148c002c5d88cc00c0032abc007808002b308004270086b5003a080005909e358831208005290060248132080065bd95b4084920897cab00009c8012080062314a1f8801418aa900028080003b08001332ddb01005608000ad04c624802408013d500908c80180800e2f03231480044b7fa4007e030888007e049bfc00240fe7cc006ed47a8800520805c890276548038080264b0009bc800608056e701c9e8805a380fbc0006032938000c08008c304aa408028072450001a021d3400660800287bce490800c080006508001d30977190042080051700cc0480400b90c4007a080007f0252208096110494003a0a9d40017c08000a730e908803c0803c29000830804c,
  0x4605c4037608013d50a1d60809008096d1009cc0804208213af0007bc801249d68800060800137014ebc80380802b6f01eadc800a080eb63006f18804808002c502c6b8806e068a2c000613e13000180800e210183a0801e11f68c006a080098955c59082180c1360003c080010f093308806023f668000c01bdd0004608dbac003028053c0102766aa000d4080144d00192880f4049f50036e08021fb03f9c480a608003770ccb58802a89d4ec0014403544008202c5380008140dc8001e0833d40004080091d00753c801e096e0e90000188032b5d08c008803863400381602a4003c080013d0a4a34806a08003e50800853005899033c0800607005f1080a2082e7a10000b4805c1f1474001e0802cef00ec988028166e48003e080bbf900638c80ba0b0d8801420365dc016a076be0008ab402b40070130dc401c2,
  0x8f2e75000060803837b2b0004e60dd2400280800d3f00ebd4803c86f61c001a5ef5c8000c08008f52dab40800c0f503800060846a5100011c81125d35e80212022f1c0012c5d050000a25eb1c009808cbd8500007c81488e9fa400c20731a8005e4669ec021e08013d90046a0800c0800469813ec8802a0801843000fd4816808091510007c4812c0389cc00ae02da70002e08020b10985d4801e4efbe8001e080094900bd3c800608037030110d0800c0803f37017118803e08cf4eb00007c801c02c9c400781d43e400aa02ae8000460830d690003b4806090258c004a0802e5b0828a0803401a5080074080038f0711108036092c24025208000a306c440820808004a900f63080060800f17018e94813a08014b1008e10800c1815c8003a0513cc001a1e9610001201c58c00522b9068002608001a5121c4c8048,
  0x2321c000c6f6dc4002e08000670fd350801e08005b3002dcc801a0800d790012808046082cd3b0005ac803208001af080051101a6510076b91bf400d28e410000060800e590f53048024123bc400188c9eec00ae08113590022e082f0080006108000650419c100640803d7900058880060803445000e4c800208006f711f6388006080386500d0b480886ef57400ba30829800aa0d87fc00cc0972ed100001c8252081541f00158880ea083923b0005e4800a0616e000741606a8005202153400200e355401c80800d2b0010c4804c081517f00216c802c0d49d4003420e11c0032471d2800163a6f440060021654002a0801dd7113a78801808000ef080021d07eee90006080015b01262480843ed774001208001b101cb6080360800ffd00654c80aa0216a0002e02826c013e080152b003bb88128080eae50012c88184309810034e0800fbb009b7c80420806d0d0003f08018,
  0xaab7ac015e08219eb0006e080dc0803feb01df888044158c6000fa12c87c000e5a2b300010080007f08001af122d3100021ff43c000a0801f850ae768805408031ed0317108032ab6f0400305efba400481e5594009a0db22800183639a8018e08010c918743c82021c8f7800aa081ed8100010c815c0802aeb002914810c080177b000a148084080991f004be4802a5aa248004e077cc4003e1e7840003c082a155000428812c08017cb0014b081960802ce100c954801408003fb0085ac8066080567100101080345427780014081d387000740806008003fd727400803c087e457000028802203213c00360898f8000608004b1624fcc804e033f300066080b54b0012b483744af3b401746a474400161b69780024080159100b76080380801f510010f0804008003fb0048f080ce08000a3064414823808d668d00008481a0aba6840090080004909c40c8030,
  0x4b4e6c00060800d79042cd8802c02da30003c080006108001f705a29900163a74b4004e091890002408005ad008a78804806736801ce080a5a7000324800c21674400140800f9501f724801839e4ac001608000df0169e08068080e1d1000110802408011f5075ff8803008000ad801338805e725244001e0800eed230d9080d4080187f0089788100080006b09ea48803602dc3c00920800655002af8801208013ed01b2fc80eacbae0002fa08002a501004c8222094410900002880e80800e7100d8a880d8b4ad5800b00801f490025b8803a091af4001e3cae1800260800fbb034cc48040028af4000608064ab001860804e080d811002c7c8018080f3fb0014ac80063c7248000e5daed4000a4f0db800de0800251005f7c82660801d530a1cf08016644e5c006e08005db09ef98800a0819b0d0004ec825a0800061080050b026801005a0801229079a1480160848c2f0002a0801a0802d4d011a948028,
  0x8002330fcb28804a0802395000874804c0805e2700e3c480ae09ff9000aa0801e2f08135c80360900de9000010802808cc40045e08004a902af9485520804645009f2080640d3cf800509270b8000a0800821ab4f44801208016af001a40802c0809b350010e880122cdcdc001c02c754000c080023300ab6c8038024ca4000a03123000061780140018023274002a894ae0002a080003b0a56b4802483e43400020800313007940801e0801f750a576c80a0081387f00030c802608064030030b880040800287030c308038080094f038c808040080872b012600802a0968c400ba08114df000618834a0800607024d1c81740801b83004c3c84b4080016701487480062227c800240802f4b013b0080141f4cf800180805585000458801001e438001e0802e6f08208c803e911fb000160ab0840024086354b0001a4802008043eb0007048006029230000608154d900052c8058,
  0xb95c20002611bb94002a03a40000408a85800084080235903d9c8801408010bb38d1f0814e52ff140258080071f0391ec81d01af88401a833c834003e089368004608011ab001b54802608001e708b1c080d00398a0022a02a3ac00241097e40012080b8af0066a0805a0802ea5003d3c804608004d51fe420800c0451c8000e080247f0013cc80902281cc0048080040901e71c80281a4bf4001808067c1000ad480969cd5f0000646503c000ecaf358004031f158012809bcd80262080005305c16c83b402f07c003c0800e21001b8482b2095670002608124b100017c800408006d99c3f3c8026080821500a7f08030939ef0000c1ce0b800d207fd5c002abf7c80001e080033d0156d4803a01f1700002055a44003652d9200052029b44001208019b100dc38805604c76c000a,
  0x8000f105602080b80803c4f006ab0816e33bbec0018a7211c00020586a000283270900038146ae0000a0805f5d000f3c805a03b358000e1b049c001c1491e40044cbd34c0012230e5800341f61700078080006b08001cd2490010012080006d0286bc801a08002690e6b48803c08da10000a63c51c0060080037708003ad004075003008661f10000cc800c0800a3100b61c80b40813aed00281480aea9ff2000141929c8001c08000e50383408024068ef80054a748d0029031ad10000c0804de100bf68801e0803d7900530c8016081a737000090804e2a7614000e78c3880022341f7c007808009a9154d64812c0802f57037d9480ce789b3000e4080ae13000b7880f60acb4400f608f1427000010804e03fd3400880803e650207cc800c080006b087dd4802616af2000344ede78004e080944b00858c805a3fad280024,
  0x20d110001e08089f5000224801008042cb0309fc80c8081460f0009d480281c491c009001a8a40204081c23b0003e4826a8cabe802040804e3d000390803e08002b30f373c8012080021d08d1f0800c0800f95001ec88028080002b080003d1566490014080023900ed80805410f3280004080015d0432308042bfcdfc0050080052708fc5c801e0800eb9003bf0809a01ae2c0230095e7c00340dafac0008083dd7b00014c800a0800fd10091b0801a08023bf029d1c833017bed4004e1a5660019e08012c102b63c803a080085900e1f0803c022218006608001eb023a9c80803e6bc40094283464003c0778a4006679a04000080cc7f000460809a5500d08c800c7e42e4006c05f34c000e084ac4d000058808408000611944b0801c08133bd00013881040800dff053d7081860853f6900003480880802011023de4802a0815fa3000d20802a081b1b500078c8048081b47300048c800e,
  0x41e20c005608002230151a0800402f658002018ff38000408006792b4910800e080016f6d6e6480167e691800980802e85000e18806025a4280048080075700fa28803a0800cc70036e48042080463d00f810801e0801835005ebc8086083d5170001e88018299af8000c0d40c0004e10c874003c081e967000484803a08026dd02e7e880aa08c74403a601e0d8051e080004f0800139038d65000416a06400560810c3d0003288010080015d08001bb062e0900980a3768000a473c64001a1d9dd0000a1347cc002a658998006c329490002008004ff059fb0804e029a34000403306c00060801fe7003060803c08000ad06ac38800e0800971b019dc800c0801aff04b4ac801008001af0ae9fc808a04c500005c08ae52d0000c8801608000d3080011b01cefd006608008ad18a410801408003fd00eaf8802408000e3081920804e75541c00060809517000bc8814e166ecc01d6,
  0x8018710ba3b8800a594a1400501af44c001c5a7d34000c080009d04e51c800e080215f001e68805a3bee1400060e399800d2080671900068c875c0804b2500b5fc828eba51a000100d7d0000060800a49004314803209c7f0000a02a4ec002608159ad002d70801c0800233080033502a4690018080c9cb002a48802689ad9c000a04a7a800120804783024414806608000977599a8803e0807f6300184480120a2c08002e02382c0014d233440010080148d069594800608000ef04fe48800cbcc01000080801459009b0080041826e80042083029f0000b4800e083e5610000588036080025744fe4c80040800371d7e9a48006080dbeb0001c8807e0e0e44000e01db40000408006850a357880a808040f7000bb8809e62ead4007008044ab003cb483f0073af403980801e07078584800408008f902730c80926d2970002202c52c001e080055d87b7308042,
  0x80072700280081380801511003650802a080055700787480221e31c8000c08000c50dc6e080e6125c3c03ea0800175664c4080340804a570367c880540805f99000ab0800608012b900d22480300b5074001e77e308002404884000180800167389a908006043b54001e080c7f9000678800c08003a1087a5080088890600022080591b01a18480200801e6d06cbfc80820801915002a7880cc080a37300018080a4080116f480638801c1000007080002534bc01015e54644c0264084cc550000948006172bb00004081e58f0000d88012080bafd0087b480300a8efcd00000c8020080058f05f4748040080ae6700ae3c807223c640001a08018770221e481aa08855cd0000c881b008045530049a8818408005510a89308030080c25d0024f0800c347268002c08007090ddc80800a836f04013208007f705791880800689f8001008008e10696d8802c080307902089080fa0801ebb000eac80061fbc300050036670003c,
  0xdd90c002a0819e000040815a550000a880c00800925d04328805c0800551077f20825608000ad21e88c83aa1db660000608c8245000044802808442a300045c800802901400be0802ccb07e678808c0cea20000c35a848007e080773500afdc80960800185022ba080b40800397009628800c251d2000766b448c000c6b2e2400480983f4001e080ea350005708134b8d22800c00801c2d0be4c8804c236c70000c08016d90196f8802408013430427b080060300540030080f1c0014c4085c00b4080acbd001b04821a08020b9012fc08066029844001e14c9e80038080024b02880880be0807cd50004a480142ad54c005419163c000c37b95c03305bdf74001c0352d400360898443000060800c0800107036af8807208003b902d39c80569c44c80030091df80016080b1790090b4801a0802a13035188801e0802a5501d164801e,
  0x27ae48003e0473b4000a0800c89002ce8800808008e10cba9880180802fd100e248809c080000d11df50809a081b0b300183c80ae081d8b5000600816408023dd00389883820800acf005e148084034e9c009c080033d4991348012047f70004a0c9115900000480302be72401fc0907bc00320807e01005180800a0830cad00011480060804e1d0026a080060346d40008080121f0d3454803c0899ca90000ac81000dddcc00a40802d1f0160c48010080492b009f0c80440804ed1026824800c11a7b40004080bbf70053948014080061106bb1c802e08005c900a8a8813a2280c40070080151f0220ec807a161f3000280800b5d0c55e08074cdb6e8012c0812a4f00026080340800151080022d01858902300800d0f5e19388124080013908002a1012a51005c025bc800a0a539180054080062b006c9081c244b2fc001a75a7680030db09580024078a10001008052a5000510802401e258007a,
  0xecd840026080004908000830842c9000a1d313c00fc080008304a10c80440809ef50014ec801c08012af10539c808a080010701657881320833cad0002f485540803df300dea4826802b5b400140800c2500ac34801e08092d5000ce880a808b0573000038801e534b140016082fb01000240800e0800d0101f94c8016080021d06fe288048080051b02173880060820741000cb480240804787002484801a08001cf6c03e08018313b10004607cd4c007ed4d5280014020a8000700814e8b0004e0801208327e50005dc80320801fe70368a8801c4ae6200068093c0eb000010809630fd34008a08b9d7700005080a80800233ac798082c8054ab0020a08680d5000084803c08050a1029a0c803208002e7369d00800a080026b0800515009e7d00260371e000467f899c003c0801933010b6c8050080528101241c81540822913000b7c81bc0800167923814816e080003d2bd40080082b73b000240230a80030065c080058,
  0x5afd68002c082e93f0004f080ac0800427079068805c0800ac10017e08042049d2405e0081e45500009c80d8083cda5000354808414184c00320800ddb00de8080120715b4001634305000180800167025b008050080094d00182080280803605001650801a02874400221a995800060800b110017ac803c080008901c32c804a0802ba305d380800634c09c003c28bc5c002a08001b12fa778801e08050c900088c80161fdac00092156224000a080038f015a6881a608052bb00124483360b9e70056408000d3080035506ce79005e15752400180800e3b084c0c8006080121d00561080200dc73000120b74fd7000004809608002f9016f0080040865f8000208001670284b4802e0800e6b0088688012471edc001804638c0012081fac900096080120fe91c007e021f00003c080150b001458800608007090176c48032080049d0177288012080094344435c801e052688006a,
  0x137b48005e0a7154005a0800377008d48802a08003472cbf14802c083078100010c80308be7ac00760800277051540804a3324d4005e08005cf1dacf0805c0800bb71eea88809a094d64f00000c80e60ac7a5d00000882700c6b9800221a8374004e080003d0a95d8805008c4639000028814808024fb00c3a8800626b6d40108c712d4000e8bbc7001b4366828003803bf6801c0081193f0017288002039f5c0090073304001e0803bb9000638805a08e721d00004c803408000fb27234c800c32ced40056080002b081ec8805a74a2b40060082c8d9000494815a37f5f0037e089bcf900006c810407216c001c10000712aa8848062080020901e910800408004cd00436880060de51c0012382d28005c080ba7f0004608028066990005c0826047000158808401bbb000f0080077986c4d08036080665b00f4dc8082080030101938080860478940016,
  0x802bbd003b2880560801319000fac804098c82c000608b24e300003080a877b4a00020068da000240800cfb0993b880645219d0010808005b31d670083200801df90bef4081aa1e9e0c01c008009ef062514801a08017950090f8804c0538e0005008000e38e5580809a116fc4000e07aab0001e091a74005e11218800020800e7d001d44801c0811ff900075c80441f598c00be05ea88002602b394003c0800b8d01ee148048081c2c019008000d3080015d012f85000c1e71c4004e08020ef00d1108012080044f77f94c80180dc164006c080160f013a4c803c0800655074f7c8026080867d0035e0802e0801f99000bac8186247fc805300800943002ca881140775d00036133c1c00a208000b302fb40800a0800287025cbc80120804789001788801408001fd00efe080480333d000a60f641400f80fedac007e020cf8005808011c30050588020,
  0x4cc458008408015b5002d3080c002d99000060802629000b04801208000a747ac00819e0801d1b00cb4c80140813dc5000224804e08003371ae0008004057bb800141f43f00096080ab1100782c83d808011a70099f480c408014e30058748006084b6bb0001e0802a036e1c005606f2e0001008058d500d2c08096393aec000e58d12800647c89f00048080007f0800089032fa100028a0a0400840803e2f001d0c814408001510d147c804608005ad00eb80815e08017ff004054802a080062f021f708082080187f24eb2c805c63b5f4003403cc0c0044080812f00022c804c080013308006a100c32503ea08003cb02695881e80344f8001e0800c610062a480880800137ce90f4803c5e5c0c001a08a2f7f000050800c08033d3051a2880301632f8000a1375a40098080007f11af5c801e6f19280024080586d004af0809a080f5db00341480c8080c72d00016c810c08000e90d032c801808009f701365c80ae,
  0x2c7f0001a08021350016cc8010080085175795c80c6185a3000140b24b51000008806408003cb008b20805405a85800120801b3105d96c80ea6c4d4002ca08020e300285c8084a68bdc0104080189b0083cc804808010c9001124804207056800fc080031d005b9082980800c890021608006081e7610003fc80260801c8b0115888060611c68000a082508d00078c803cbc5884002408008f5001e3c80c2723dd000580377400048080247900b550804a0806f61000ff4800c0800061080006b09ff4d00d0080082300543c807803291c0018089944f000024803e874048004e0800241080031301eb5d000c0827e6900007480960d782804860808fb70001fc81aa6ffd18008e08000650497648014080103d083af480165583a800600823d0d000858814407533000920804ffd000ed480b8069f2400120819f33000ac8805030b7b8001ed440f4005a080008903446880123853640016,
  0x4d8960000a080006d04c6bc801293bda8003c08010c9003f30802a08024f7012174823a08006bb003e58802005b088011410b880000608024af0014848018049fb4004208004e1042dc080120806c550033ec80600807d3b00437c800662b690004c080a81d0006188002080dfb500013480061cc44800c408058df015ba083b60800ef9108f8c829e0800923022c08805603262c000a965c5800440800101011f90800401b7c8002408002233c0120803c0a52b8001a0806a2b006c1c801050d87c004801f08c0032080f50b000860826a09382990000148084080bdcd00640480069efa580046371304007a042fb802a011a088004e57fe54000409597c0024088146f00003c805a38c0e80050080001d080006d3798f901a206000c022abcdb20002e73f044002a0835cad0000f0805408003011338188050080029500599880240807b71016b208058,
  0x83a0c3000498809088fb4800020851bfb000074804008013810fe70c805054cddc001e08008e1004228801616c95c003008131ed00360c801425780c005a08006bb016640804c08013930030d88044080253d014f2080580802d4d004a1080bc139658000449a0d000443238b8036a95796c016408000df080023903eddd00480834ce100016480d20802807000ae8825818e5a80150080cc9b000688802e0326dc00180808bbb00171c803c15290400204cd09c00160395b8000208000bf08001cf01fead003c0802753000904801807e55c002808074e700d8fc80060c0510003808002a52a09e080280809cbb001d1080de3b346c00d20840bcb000150808c995de8000c080475d00ec00801008000df01b120806608004ff16ded4807ea6d208012e08dd7bf000014813608000ef086f1081bc2ca4f802167a62d401100523b4001c2de454000c03f8f4006e,
  0x9b37040004051b6400d2080341b001e488006080075101353c803c080116301080c800e08032c90014f8803c083a7e30001f080420805c29002bc4800639a1c00004235458009614bb54009e3714100028080006788b48082fa6a52dc006e0802a9d003e5080e208000590438b482dc0bda5c0056080696b000e688156114d4c0192450ba8005817fe0800080927b80046080029520ee0c801a0800ce30040a8801e080bdbb0001e4801c0e59bc00600800047134d6c803819d0b4004205587000220805b0f00e6f4800803e4d400120edc88009a07faf4009693c8e80212080444500070480180878f1100016c82f41d87e40004195774001e0801537038d78801408033670110b08052a8df2c006c0814cd10000cc84580802a6b003d5480a008013670014648050029aa40034081c71b0007148014080390100383c806408006fd3fbe8c8042,
  0x8000833997a48096080017b3522608012194a3c0002110ba800ba08be07b000014813e10c91801d234eccc0086080d9a50010d880721f0904000a083b08f0000608032080580301a24c800c0810e2b0020a480947e837c000608003df5af57080540801069015258801e13c2e4000c0582cc00240dce24004421ddbc00163fd6f8017603d87c014e8372d001e0247b9003540800469013e48803c08001fd198b1080800d03d0001808ed6000789bae90002e1750ec00021018f00028080003b080010d29d601004a08000c50c5c6c8006080032903fca08070081102d00018080240815113002ad880920807a9b0007b480ae0801a11036c58801608000c1080018503350501c444fd8c01b608002c508002e70084f9014208000b308008ad01bb1d006c063f9c00c6084d8b10000908024079578003008259bb0002b881ca0800f534a545c81da0310c0003a02a624005c,
  0x2604b000a0c7ee100176080d5c10084a480a008013c300419480028c3f00001e3595240024080112d0116fc802208011451158a880720d3224004208008230e3250813e19e78c000608776c5000048801a0800095080015b0a1b0d00609f92b40208080065b00290482be081e5cb0004f88168b05a280048080503f000c78801a028e74002abef2a0002a0fea14001e9f389000180968f170000208090080038f448600815a08014a1034014801e266c10001ad731d40042080079d0199d8803c08011d1126a6080121ee654004869e6b4009608039a7001400800c08104090020c880100800515169f38801413c2a0002a04022c0084c03bec002e08008f9025728800e080d46900016c805804b474000e0818955000100804c064cf8000203379401420802f29009a2081640401c802b608025cf0164dc80144904ec0018082418d000d0480c4,
  0x7d7d0001c0cc558006008255130000d8801a0b271400c00802921002dec809c195d7c0052916248000c0966f000140802f750130a88010c77d18003609246e7000024803c180e4c004e303b58002a08010510a4f1c80120483f0000e0802bf30017448046a971d8003883673800940800f1700a830802c215d8802320803ab7002a3c8074084e7210000dc803009695c0214375a8c019808007eb05459480560894663000088801808054d101e308800403c090008a5ecdc400140803661004a9c805208023950835b0800808006f7031880801e02de74007024df2c00960808ce90011e88012080020b0256d480aa081bcb30001408160082b925000600810406a7f800780800b8d02f6f88262080d157005844808a0803bb7017bb0803690d62c0168085a54d0001d48008257bcc0046080314b00a218802007b3f800360bf12c001e,
  0x255e40008080085d0b520480c4145a04000e1489600034080198116780880440800a39c8d79080465a5e8c002a08000e30f13b0802c0900ded00003880ba5b4f8c006408000c103c294800c809c0400aa0c5db0007076d430000808305150000e0800a13b084001e4881f00008080c3670001408082080002f1ae4c4804e081806700132082a8080035b6d469080ae0318ac00340354cc00300801a030009fc80b008147d1003694844e02571000f00485d0002c0800a99a60d0880060806c9b0017d48090080dd89000d54802208004b1a3b70880320789f400100800b65001f74803c05c0c4003c01c3ec0042080085d94a250800ea1ceac001c08006c59b7a2c80080822b1100033480180806c29014bc4807c975a44013a08004cf0a675086f610427c000a0813c7b0001b0809c791f580044080393d018b90807819ef20004608023b10817448002,
  0x80008308000e902e749001219505c0010081a7fd0000e4803608471e30000a8800209ed2c0046080010702c5388050080006d70bfe881c20806ddb00071c800c083555d00005c854c0823a0b000194808e080085901c6388054328c800008080022306247080160800329010c1480184b01d40002080a64b000b90805a3ecdbc00181613bc009a1e8c88000e0804d9b00e78c80760af410002a13f6a400920b6a380010148d2800420801b91068a24802a025980003008006f105a5a0801e080013702385c8030aad93c003e0800a318874f8800468850000142310e800040956979000030803c08198bf001f08803808035c3000dd880580800209007b1880ba0800bc3011a8480fe0800e7d0058d881000818697000768852412628001120ed21c0038063944000408015f7151e0c808449931400180800c9500f4a48026080024101be20801c080008906925880da69e9440070,
  0x80019100e788801c1e519000c808005a701e0a0802809f8d0000e080017500e13480040804a57000abc802c080a10f00095c8046080c205009e5880a2050c7c003007328400b62715580022b2c284001e0282780048080103f035688801808010b10431b88012080a3e10011c48002cb0ab00028080076d0800883002ac1004e0dcd640066480d3801320800f0b3f053480305eb5c4009618000138ff8f881460800e4b4612c4803003fd84001c082fb0d0005dc808c08005add61fb4803a0800ffd00fc78800c0800ed1003de0801890c99000ae45503400f0081bc55001ddc85520800517050af080300800f2509da70800608332d700006c802608021f5000cb8804808006fb1324a8803c181fd000100800259036330800e21e0240006085fe8003c0800fd10c19d0802a080013d338f5c80700804903005e44802c02323c004029954400ec080472300034480060d32e00024,
  0x100038000862d5d8000c14a08000900921397000020801808059db009ad080660801025004f94804008008bd02ed1c826655e838002a08004250f487c80cc0804ab10215548006080107b437ae0806a0801cc9000924801430055c005891856400420542d000803173f00088080004f0800611057ea102fcd48a38001c08037010357f080f80587c0005217b254008a4b2ef8000e046d540016080044308004ff0066c1003802c5100078080157d0163a0806408008cb0165a8802608243a30011cc8070051c84001215a9f8005008024af02ff78804c0800c9d5e23f082420803d190004ac83ae0a2a941000010801e08054190010348064089c665000054801208124b10001088008046168002808003f5021a98802a0c50c4000804237400760800e870b85188048080013701060880840801bef008640800608006a30b7edc80664a4d680098081cc310009c880e40b5db00264,
  0x8032c90047708006a506540072080051b45be2081140800dbd00859880a80803533003d388194080078b2c450080ba08006070114dc841468d7f40102080023b006860800a0801e4f002c4c8026032300002e0810ba900231c80060800ce3037488806808001af015728807208024850017bc8018080016700acac806a080067f2ae3a08050031fc000a61709f4001e18b448002c26f7200064080d0a3001b78802a080c0d3009ccc80325947a000040ba738001208004cd02240480260801b31003fe88046080025100891c80440800fa100158c802206c6900084080186702abb880306375a8006c14541000d20528b400844e903c02543acd2c00343bd774006c100002b0eddd481ce053ca0001207b2ac00181ac22c015c08000354604c482c41646f4000c03be5c009083ecec000e08006df3e1628805a039d9c002a0800c415908308004,
  0xdd190000803ec8001860824e7b00009480d80805ffb01fa5c816008013af003da480b4376a0401e22a6f68000a080947b00f36c80662953f80080021ed8013608018f50fa764803e08010871f88b082520c70f4004c0b358c0044080273700815c804e01ef5000780801511366dc0800a08080d70004ec800c093368700000c800808000a704f13c80841337fc00162b3bf000600800c5b00b6d0800c0800449019d888008344068003a10000290578f4810408005950760dc80fc0800bc3a4c054823a08001cf084f8080960882c6f0000dc80166dfc38002a02d4bc0042037050001801a0a0002c1bbcd8000a0452ac002a01cf20005008000c705dac0800a0800119080024b0633e5003c01bbac000c0801381003dec80840801a3f00273c80780809a130001bc803208069bb002fc0801e081c93d001b04805a219af00040520410000208007b50029a4805e,
  0xea96800b20eed0401ca082810031202bed4002408b6c590000648004080115f002d5480125c6fb800020c621e5000004804212e5d0003c08000c1022d088064080003d080017f0d629100aa0800b110177dc81180800e09016ecc8050187784002a08019490105f8800a081075100017480021c70e0008213b69c000ecc598000160800283026e44804e080013703136881d6038b7c01f052020c017615d0c000240ab7f3f000008804008dc76900001880180806727000f1880060ef004005005c5b400101872e40060502134014008001fd2aaf1c81300801d9900087c80f608361b70002d0806c1b95e8001a08016330058948058082bba70002c480240a5ea0300000c802c0d72f4000c2161c4007820ca44004004cbb4003209881802025cffac00ec0803577000d048010080220301586480ea0800239010ed8801a0801d23005644800a,
  0x803853016324801e0800e090461b0804235a2b4002a313f28002e0812b3b000edc80320834057000098800a1e67bc000e08008dd3b6e18802e08000e908001af03c9b500320800a57003008800a080671300078c80421e2370003801b1c00046121ca4011a080d085008b8082ae0c9155700000482d00340340052080009d0695a08036080037300efdc803608015bb00aa58801e08008150030e4800c0800cf139df8c801e08005a700fca8802008041f3034bf88064db4b300096083951d0000cc822e1a5068002a023754001208321910000f0807a090d41f00001c802a0274780018080510b00a9a880a208001eb016774800c080019901f27480168b03b0001808000a3ca9ec0800e0806179018274801ca2a9a4002a0800c0703b028800c54f7800038081ba07000190805e08015250286bc813e0800f1752b588802a0801ee304362c801402ca0400c6202c7000e808000e34e2700806808002e70212908054,
  0x86dd0500002480060816c000127cd12400422a9d6800142cd8b0005e2000c40078080043f07cb9c80320800449077620805808002ab70c830801e08043390106bc8018814a64005008220610011ec81a2322aa0011a1ed95c01d013192c033a08001a5508d58832408025b1000c90801a08039a102ede48030080594d01467480060241900004080094d00e9b8805c080006570769080228e53840024080008b02eb2480300bd6cc000c0240e40006223da000200395e0003a0c1584002c08309c500089c8054096e8c001837ccb4003c03eb04001c080007f080010701c8550014079e64003409c27c00923368f8005a0dd89400521c3a40005c080181d00cce8802e08002ab0365dc81260803e77046b60831e03f0fc009608000ad2430d881c208001f3688314802c0827a4022e09fd4000f00b07a0002a,
  0x9545a900000c802a0b5c20008a15906c001803518400c6080011500ef108018089d06f00006080683c0d100204281a88015c0801eef0495d0805808000d31bed6080080803745008b30812601d67400100800607095f94800608232e7000558803808005290706e8807c08009eb0141308014aebaf800100802eb1000f78800809b33800340800b51003750822ad61ad4013e09b5b7b0000208102080350900841c8016077610005a081a1f10006248006c540f0008403a4580066080566b0005948026260e300022080f7bd00011480120800257052ae88014557600006008013910025c0800420f5680030081ab5500016880cc083fe510005408056a6930c04c201dd70003408004c7019488801e2f925c0002035ac8009408004fd041dc080120d2c2400c00ede7c003e1a81600312080109102bf7c80f0080578900f0c4800c08011c3012fd4801c,
  0x8afc8700008c808e4b522000a8080782500b4f0808c082fd4900093881f8029138009c02549000ae081b1c30004848042034f30000408032b301393880240807aa10014a0805a0800335006f54800e08f848b000010801c15fb88002012e4580076176f940066080157f01182082480800fb526a730802e1c5e4c00180811ce90045fc800c254e8c000c08014bd0158048020082ad9f0006dc802e16fd28011c73fa80019608149a50001a4803c0800f4d09ccfc8068475aec001808079f3000ed4800a6cdf380032080076dce533c80041553ac01b808146b9000afc828801ad74009009c32eb00001c800a050328001808131dd0005b8800e083835900048480460f2370004408160b1000208807c0924900036080bbb10055a4803608008bd011e08806208baec001cbcfcc400d46d1a8c00360834d510000688036080005928e1e4822873f56401fc,
  0x8004078bc25c800a10000134a26088026094f04002a40314801200800f95002ca88088d3852800420be17c000e080074b035bb880180c4ca802a441dbd00018081124f000180801887f090001ea0b1a4008049c604001208070bb0008f0802a0802b330009c482627e11e800de0801ddb027f6c830e925100001e0804f1900403c800408044c902a0248078080f3590000fc80de2c90700014080021d5d450880be68e7dc001403c7e4001c226644000e08003135e6f7080700b3df0000ea56c7c00b4b4e87c01000806ee90004d48122c16dd801e40808d23001380807a08019811113a4801c082ada300077480667ad61800320800419004b648160081b65f000534828a12fdd0002a120e8c0012054908003c0902e1b000020807e02db8c007008031f700efc4801208004eb005220804808058c1002a30804802e4400062,
  0x187f5400c0080085d041134824c182b6c01560808189000b3880b408001756cfa00803a0812ab700146480ae0800049080007116f5f1004e08000c102190c813408004a9d1719482160801145054d0080ea3a8184007c0800641941a8480060803f590012d8804206ff8400b40800dcd03e87480060224700018080020b00e400800e09614c003408068bd00945c805c8fa524000a0801b9d00e7f0807e0800e6b0044f4802c080042d00b314806a3025380014082dd030002e0806a08009a335328c803603bb20000608007d300f2f4801e03c58800248ae6700002080006b08000950330ed00660803661032840801c0b28d804e00807721000258803c080188f069ff0804a083975500032c800635e2b0003c680b2800040800469004ad0803608016a90009fc802c028e64004c4b12b400fc0849fab00030c802008009f702383c8024aa739400540812763001f94824a8b741800c207c5dc00e4,
  0x7e7e48001a078934005239378000021032d4001608000a70181b0800e080295d03cb3c8084,
]

theorem S0 : RSFrame.seg 52065066000000 52065066997552 0x410400104110500154140155100555554410555554155544155145114555554415515155555104145155555115545555114555145545145555455515545554555155155055155555555555505555545555155555154555155555555555554545555555555154505105555105555545555555555154155555155555145155555555155555555155514155555555555455555555115555155555155555155445555145545555555155555155415545545554545555555155155555145545555544155545155555555155505555155555555155555555555555555155155555555555545555555555555545555555555545155554555555555555555555555555555555554145555555555155555555555555554515555555555555555555555555555555555555555555555555555555555555545555555555555555555555555545545555555555555555555554555555555555555555555545555555555555555555555555555555555555555155555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065065991808 0x0 D0 7651 = true := by decide +kernel

theorem F : RSFrame.finOK 52065066000000 52065067000000 52065066997552 0x410400104110500154140155100555554410555554155544155145114555554415515155555104145155555115545555114555145545145555455515545554555155155055155555555555505555545555155555154555155555555555554545555555555154505105555105555545555555555154155555155555145155555555155555555155514155555555555455555555115555155555155555155445555145545555555155555155415545545554545555555155155555145545555544155545155555555155505555155555555155555555555555555155155555555555545555555555555545555555555545155554555555555555555555555555555555554145555555555155555555555555554515555555555555555555555555555555555555555555555555555555555555545555555555555555555555555545545555555555555555555554555555555555555555555545555555555555555555555555555555555555555155555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065066 * 1000000 ≤ n → n < 52065067 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065066000000 52065065991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065066 <= b) (hhi : b < 52065067) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065066 52065067 RSData.cov b hb hlo hhi
