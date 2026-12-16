-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065083
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:25:09.01839+00:00
-- url     : https://prove2.me/submissions/57202756-032f-4d8b-81c2-8dde4c24dcb9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065083. Every even n in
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
  0xb1b9dc003c3ec61c00240a9917f00000c800801e59c000663723800220803af3005f1c8050879784004608020c50fe778800c0395a000140aab480010051978000e0813643000a4c80cc08062d5000c04800ca275ec004608000bf216600806c08016970091688068081e26500030880a608009236f200480380b030c00cc080109100247480ca492a5000ea0e376c0356080022d0777b083f6285ca4006a0808e6300d8f0801a5c606c00243ba1b4006408000f103503480480ee884001a081430b0030588066227eb4000c033f440096080442900126880105bef180018a66e78000892f8d80016c19824000208142bb000ab8802208003a1054f0c800c082257700021c806e09a0100018080356502d9e08054536e2800220695ac002408c8740036080397d029e80802031ec400046043e6c161e,
  0x800949103e9c819a08002d70050d881548d0330003c08006552dda58805a704ebc01b808a7ad100002c80400817a3b00011480e00806a870007ac800c0808c27003b8c800a08000fb102ee8800e023524004608000f100fc0080424ffbe40042287148000c556f2000080801d63001270804e10724c001634690800120804bcb00084c8092482fc0012a07032c00c808063b300ca7c806c128c84000c082ab45000b3c856e291e7001a0755b1001125ee7ec006002a654000202e0b8005221890400066ab5e8003e01db64001c01c644001a08004930101b0800a0805c050024e4800808003f506302c80100653340020080160f0011e4800408030b908619c80ce0800241009cb8801c01fd7000500800751002bd0801608001eb74043c805003604c00780800d3f74efb4807008004cf030294800208039e501f210813e08027170b65c48718,
  0x8074dd00027c801e080050b0dd97080140803a87008c0880725b3d2400100836061000174806008000c508000e50596f500561597a8003c8300e000300800d1f00f200801008043eb00612082040800409063ee881f811f62800d808028610dea0882000800e1d2d71f881f0089877d0000d8808604208c0006089562f00004080b89a0b30005c080922f0040188046674754001869a3ec0002080d4a5007a088012ce5714001e0800af3070108802a1de3f400a81670e4003623d5c8005851d3f800540480f0008c0800859002c78801c0801159137ac08006080b82b00045c8048080492b0084e48012080008b059b8080148a0c38001e9ca184001e9a77e0002e080f42b0001d4806205e54000300809fe50083e0800a08000df0645b4806ed25b9000460805c2f0088a480ae0804a5d0005b8804a2a61e4000a082355b0001208042082abe70000e481580801a7b006e5c8010,
  0x1d70d400ee080cd25001398810208061b5000564800e127c18005e1372bc00028cfed801540ee6b0006808002bd0085408064023bc802d6081e649000564800e10b310000401cff8005a08011e731854c803263fcd0000c42263800169c4764009808011690015bc80600806fa3001f5481cc7259ac02c008caac00641249440032593e78005e04f56c0084087036f00003c800e022348001808009ad00767880060801bd10015ec801e0801d89016ac08040080019924bac08006080a8c70009cc801808088cf00027c807a080089f08c050801203a064004608017c900b8e080320e82ac004203a65800540800bfb022d50816813118001e6c6376401a2080181300b730843a0801345048194807627e6d000080800b29008c008004080009708000e318b239005a496c5c005a08b41000600ba9f000020a67cc0010,
  0x8023ef0357f480ae0805579002a9882e6359c1c00560800d8d00997080faa6cb24001e08000132619c0803205fce401ec080d9390017ec80480801849000b24802206fe70002a384294005402c4e4000e2738a800700801af302dca8806608000bf0b2e3c808408128890004a482585d9c6c00b004a89401a2081580f00027081768c92b4000a5fb110005607ba9c000611c198001208000c5022bf4809c080644f000ac4800a01bc18003c080025f0164d08050080112d0067108004080102b023478800c080c8db001e308012080050901ed44808a03e058011c083fccb00004083520800053803934801808037a307656c80140b695c001e1aec480078084b03b0000388082080076d0296ac80aa08044fb0211c080d6165a1400300802b55000b04800e0d97c8004208006a14a96748076080d75700544880fc0800da30080708140c3f410019838f2000006,
  0x802e6f036804802608008232f79d080760806697000f3c815602290801b00f6678002c0809bcb00bb0080060d2cd400221a8e300066080e07b00102c8020094cac0012039f80009a080006d085a6480748d5644000a080034702be3081ca07375c01126f3a980182180b24005402bf940274021b4c005a0801df5008430802a0b19b4006e01aa20009671711c002a0803b210006a080220800059317b14825a02af5800040801c8b000de080140819db3000448803a08006c5201a8c802a54ddd0008013ff7000480fe4a0001098b2000180080177b0027008012080150b01d0948024118ee4004230c57000868e61fc000c08d65d90000148004080047f03b58c80c25b2e6000ac0800f31433578803208001f323493480121c0580007c080106900478882f00d7ae80004081ed3f0002a0803808010bb01a9b08036,
  0x80037108004c70089550120086dab300007c8546038fb0011e080016f4d91fc80b00bf6d25000004801ec5ff980046080040f01ce8480080b4bfc002a0837b8004608020fb00ec9480543ba5f40036080014b00d4288006080069d01baec802a0206e8005401ec6000320801e0700091c801208052c3000b78800a08067c1001074801208004a901de2080a2080833f002f64806c080187f000d5c80de08006fd0058c88084cc0a80003281304c000a080aa5d004cc88038061af8003006ea08001608075fb00227480d22235a8002606c22c0070045bdc0456075b700066705c3c01aaaec030010a080210d0123c4804c023d0c000c080170f00270c80e60801d3f001060802a6f6b140018385a6c003608132f7001030807e06ce3c00460201d800680209c800420caaa7300000480d20800191008e70801e08115ff001e2c803626c2880016,
  0x8190f300051c801208000ad2aa9f88020101c78005e08009050b82e480062aff900042100002b080008307335d0012095f4f30000188066b97d14000e2df5c000cc0802333013528803408005770155408020a96d80001008003370919e0801808003a1444ff0801e3e9ae400ec748acc000c0800679004c04811809b8d4006608010bb00b058874c083eb1f000410801209b71400dc03c6840006080066562ee78803c029910001808004e1006d20801a2092dc003a08000bf064158801a0802cb3033974802a081f85f000230803aa2549c00560511900072386b0400420803ed700b278807e0821e2f0001cc8016437a0000742cd448002a080006717983c8028274674000c21a77c00020612f80006c1a3a4001e08318b500005080128f028400ac0800935007134803c1f179c000e0803085010600800a0801c2b1604dc805408005b30cf99c8074,
  0x13af1000540800ab50088f8800e08040450321ec804c1902cc003001b93c000c080035500be74800e08e37a7000040804654bf7c0018043fd400060803eef000a38808620d9340226359a6002240888f9700002880700807baf007d888026080002922e64c8076080019109f0c083722489ac003e08001f305a8e08024080f3410008a880060271c400280808f71009d5c80240800c250060548014468f3400540800fad0022fc801c0803ec50097d48012080015d3eb098808a0801087006ef4800208000652be0d0802251dc14004a8b55a800180802bf90010888024080123700b8a0801808040df000d1080240802a6500080880a208000f1015a5480780ff2bc007c0803bc3000c9c80420800c2f35a408802601b3440016029f4001f84a013003f88ab420021608031f700235480040808f830004d4801408005cb037dbc803ca41bec001007677c004a08482a7000418802e,
  0x80011500e4a880b4081140b001dd080320800359914404810c08001190800161141925020608b1479000028800c056bf000303a93f000be0800e9b04859480120800ef9037890801e01bccc000c0800a6700747c8030080420504461c806e0c13c00022080139f08c97c806c5617ec001403a30402da0800a6f02a738800c86c790003c89b5d80026080214f00125c80581b9c3c0032080c197003328804805309800041b57c0002c081007300164880ae0807415001bd481b608029bf00302080480808293005950800c080238f002b88804636b0c4004a0802dc70015c8802808004b1006948800e080b0b10002b48028080092313e77480600802d7103146480487421c401f402d2bc0474080259302e8ec802808003730be6a4801ec06ed0001e1139c400ae08008f90179b8801448de700004080db1d000eb88032c15e5c0034041424002a0e7be8005c02a8b00010,
  0x8024af042dec81a4879b64013a080071f432f40819e02449c00de086419900002880181f3a08023408001f7007c70801808005570350008028080812f0088b0803203250c002e1e0ed0003630b46c0030080082304725c8018080297501c74c8036080127101d148800e557fcc0034044484000608000d30253c8802c080132701066080640801a4d203bf8811608013d51f8374835809bd9c0386080052f0162b080460800e1d1e0a8c80f20b3180003405e548004a080059309ac848052080015108dea0801e1d0b8c005401be64000e0800f4d0014608040080dd5f000a20800630747c0056616b28002874cd4800269a4104001203fd1800180803599058628801e0230fc00221d2368006eb31374039c019c9c01ec213214000608003371471c0803a080036d08004cd004495002a0f43f8006e2619d40004080092b004dac801e,
  0x8052a501c7d0800208001eb02ecac8028b02c140062080078d896ed8802490e09000060802fdd0019648058081880900015c800c0800071080009d023605001e0801f0108f340803603759c00360823f6f0002288002171614005808002b30226a480b608f927d000028805e1aae94006c072684003e54e75800045204d000200807f5b0077b0805a0b1b5c00460b57700246139b84008c0803daf01dd1483cc080142f0f9a3c80180805df100c254801008001c1aa133c800608000ef064758803e16ee6c0064070674002a0801ff305fd0080920800f31006c5c800a19ab680020b8b8680046080ee2100204c80120243d80078ae87d8002a1ded940030082258b00012c802c080689900fe44811e0592e000445b2a280016bb0c74004a0800dcd002e288012080100f0135d48028080310303d5b4800c0803e2901173c807e080033dc3843081d0354e50015a,
  0x83328d00049c806c0827c1700047c8090080041b24f05c80100857b9f0002dc800e0808ad7000fd08094080006b210138804a080085306d03c813c1e0f3c0014053494001808006fd0027448004522fe400ce08045130009a080420803565000e9c807608394b100027080ba0819fd5001bfc80f6080042500483080e622b44c000402403c009e02488000c4ad9f280020022768006c212f6000d81818d0028e0b1aac00b808018b901035c80ce08003970f9ef880acab8f1000f0080201b003570809e08071c9000bfc807e080648500d4c8800a0c8f7c001a0815a0f0009b0800a080024b08004190111fd000c4c4364008a0803c8903c870802008000430455f0822c032ce800068d6264001a0800755038888805e8d76a4002608002f901aa108258b05e8002ee0dbb2c01660809023001e7880140241300058080386500ba0080ea22e50400305a15cc004e,
  0x800ddb002e6880c00800647361158833e21eefc0198080017b288fd4803a04ac880036d506e4004e0801727002a30800c09f16800203e5e58002808084ef00103880f6080397d00e39480120c36d8012e0800dab037b04812091327400a60440d000740802e79025cd88018023df800ae01f7cc01089d5c040084084153d0002b4806002137c000a3444f000ae034e9c0006080b58d009d08806608000e9013884802a06dba80072609c240048642bac002a3d60200012080187d00191480961bae90006606141c003e9e0a880012080121f001d4481140809bc50054d4800a0b28d804742199c0004208b2add000054803c089b03b00006c806c08001610147cc82040800c41163a4c800e84e5d8004e0801183316244801c08002d70081e4800e040f18001632066400260806bbd0012a080161322dc0038,
  0x800655002b40801c0807aa50064c880aa183454002a078e2000240800b1b19e32880480800c31022cb880d0080753b0002b88110084292b0000c8805408d6d2d000020800a08004c700636c80560802b6f03bce0806c060ae802da037254002a08000a32553008018080febd0001b08038077ce000180800095089f90801c08038d7001f38806e084b64d000184808e080008b0fe400804299537c005008079cd00b8248070080fc400ec7d3f6c044e9ba7f800a41be3c000423181fc0016080010108002e7010411000c54f7c8007802bc9800082c1b78002405d0d0002e080045501c07480180808e15007fa4806008004bd8ae46c80720800067095a00800e092b95d00001c81320f0f800052b269d400500236a4001c08bca3500009c803e1991780016522774008c080166f06394c8082025d400026047a7c0036082245d00015880a008008cb074e9880d8,
  0x800b2d00f61880fc080262900dc8080ce023704001608038ff028ed8811607f3ac02b2089f38002e088d74f000024807408001391d9c3c800a0847c5f0002d080bc022748002e13f98c006e08059750076a0810c3848b8008c0802fc3071e9080528142cc008608248cf00034081c608008db00c354817c08035e70004cc8066080050b017350802e08008bd08e38c80980807dbd00177480de01a4b8004c0800eed0022b0804a0701ec00040836ed10000cc804a03c1a000760800443706f5c80bc0425740052083ca51000078804802d768005a0808a4100faa4837805382c0012080013707ab808014081238003608aea40034080107b000d74800e020cc8005e01a424003e12deb0000a7bb16c04680805c39016cbc8138080ee4f0001148032158c78007c45e280004a033b2c002e08000d307e1b080200e0e70002a08038350710bc801e,
  0x5417f801f22b102c020a06ce3000d28e69e4012003fc340070080f53500380480ae1e7dd0001232040c001208002870fdea880081f2e4800420f604c00180710ec00169df5a800300815d310004f8805c0800259023500801853659000100801b55000c30803c020418004e0800d87405c24801e08928e5000120803c091da6f000018807e083bf0900015c806e17779000b434ac180094080ac61000180820004378001260542d4025c27deb4005008017c9051ca480de08028810048a08060080543b00bae0822601d9ac009e03f9c800ba080183b01e3148040080a3db00b79c800c08018ad0e3c4c80120800e090062b880688da168000c08008c30272c0800476dc58000c080022d0401a0804e2430b4002003c08c001608151db00265880d4080a3c7007250801c0800af31545d88098388418005e8d5fdc002a,
  0x8003730725e8804404ce500090080235900ba1080180800b93009b20808e0802f4102ddd48030019d040066080464500ef888030080007f08000c503517900200800655009da8809a0819ec50002c480ae0800a61005a188144027ae001744636f80180d5f07803de08001a506ff3c800e0811695000b60803015928000340802737029178802403951000323c358c001608000e9033cc0803281464c0012080136d012e4880060537ac00108edd8400bc0808f6500b86c80460709f8007a0809e1700017c8084080022d82ee74802a42027800780802a6b006bc880120ce684000a08081af0007b080121a9e7400868eaba0007208019a9001de480a608002091b417080e0035f9000226f897c001e0fcf9000320f147400420af0951000008800c080052706e9b080e4028fe800220813af300015c803008001071fd04c800822dca400220288f00224,
  0x9362c700003c800c080832d006e34808a2a5fd0001208001190305048032ab6d580016080da2300021c8032aec838002a08001f7313694800648fae8005a0c889c003c08d8d9300002c8082110b08001802f3e8004408000530800239261a11003408028c10253f8800808046c701e118800c080103f0a7480806008016970158c08082080a9eb0005f4807e080004f080014b041c41000888ae1000ba08002f9005e1c8282080c9e3002f0885d60804031006f14801208003d700623880120f3a8400180c1edc002e0800727015b588002080222b000a6c800a2182e000240840c79000228803c0c8520000643d81400127f7e5000300800101053d9080180882801000060803209883400223c5b980054644c10004808000fb080046902124100140800305024de8802e65895c0002080d09f00036880106b8f98000c4201800012266a5400486897b4001e08008690b4c30800c,
  0x801a51001e1c809a0803263006ca8806208283c90000648346080326f0014588068080403f000878805840576800260803f6700155c80240568cc01960801b7f139f9881b204d91400f0080132d1699e4802408001c106034c800a080029500cfa88078a1d1c8000e2c2174006c0808233004454806608026050006c880b208123650000e4802a37a0d000540c034800180806d7b000af8802008511f10000888018080e4eb001d48803c0851300078084fe0b000220807c02b42800de325fa4000608005d11726e080080806f61001d50807208011a500199c801e0802bcd0a71d082461d039c003a0800419330750800644310c008601db58001e0801d53000cec81780800dfd087894857e50557000180804ce70358008028080bd8b001e308072d2d3bc002421a914001808004bd08d60c805a10c0e0001e39dddc002608004557f7a888072195ca4003a080365302eec08012,
  0x8000a3cdb2dc807e080cb99003b58800c08021730c369082c0080028d0506b08226080bee50009e480622a22a000a0083f75d000060808c08009fd3c7ce880240802011001a00800c0b6468005408042530367c081440af67bf000008815651de340154034314002a080268f00999080660ee80c0054080e7dd0001bc800e2ade80002aa5b434006a080222503d068800c0800053080026905e5c100301b5ee000440800f4f008848804c019a40006808014450055d080ac080c029001ab8824c080110500420080b0080b9830032e08072080045d06df0c8070080428301cc8c800232ffa8000a0b7c24006630e2080072080e0d7003144804808004c1253f8c81760d727800ee08001cf00d10481380fdc44014408021b300b46c803c0628bc008c0462a400180809f6d002a348028080563300d0748026080016705ead8802a081fff30000c4800a6d2c000008036790005e32b44c002c,
  0xda970008020dfb0002a046cb40036083e88500011080540a60441000008801c080458f000870802c08011590068f8800a041bbc00620800f2904fee0802408006a165fb78805a4796ec000c2ac2cc000414cc040080080909b0014bc801208012bf002620803c0a18880054080006708001256b3a810006080127d00152c800c0803a5b00400480240805d0b0010fc800c08017b90d2b54801e0a4740001e0743ec000a08004e125b1b0803e08008a568f404801e0801ca5000db8803a08003a90151bc805c190d6c000c0801183002a0483c60ccad8018608016e5001bbc800a08018670028c880364044fc000e080703900ff40802208001d303c41480140df8bc002a0800b4700a880801008003f10ccf6080f80801e4900b2f0800a080175d000a5c80e0100b040154a21cec00c0a2525c000605c418006c05e8f0002c0801c550053c8802a7b09ec00ae0800fb30016b88022,
  0x74334001e08521630001c8806c08000ad080018d06ca510024106b18000208d9f25000014801e0802e3300057880180802b4b0034888006025c9c001c080adf900405c806008021a108c36480c60bd8b80026080275500ee34801c080006708005e702499d40a208091270001e0806c08004a900c4f8802c0813685000fd0802a0806a670035bc80060198700096081f4cb0000dc8054071ac4048601f6700046080430f03368480120804de1005a00804e10164c001a080acab00859080361ceb240006080ca4b0096f8801801e458001008008690d4568805a0248f400380805afb00062c801c0cef940092083808300006881080355b800c40800fef00d9508092080e4170011bc80700323f4001215b41803cc082f16d000510839024d8f00012080073700384c806e08054370006b08012170b9c0030080062b0f0d6c80540a6ec40010080137b006b4c80720444c0001208186e5000a148036,
  0x19a04001a08002d710b5f8805e0800f4d007e248012081341d0008b8800c080df5b0002a0801e08055b102231480c6080144504a2f88050080232f01dae880840801633007cd0800408064270002b8802ccf00b00030080038f015b308018080106907888080420800dfd3c364c80ae04aae0023a0806c5b003cd48036051340002e08dafef00005480720247800278080065328285082940800067819a4880be080092f017afc80de080380b050df0800633303c002456aef4000e05a2c0000651f83c0088080004f076d7c800c14d8940066064a40000e5e8e24000408010a50022a4807e78e0a0003207ae3c003408007f701f91480f80fe96c0006100808008a0805c09000b5c80101590cc005a08149e90001b0802a08000df10721480360802e8501abb081ac02a028010e080085fbfeedc81a2088e48900007881e20cd8ec00243a96dc0262a214880132,
  0x3c9a40108220784003608002bd695240802e08116a500042c802a1ccb900018080061fabf2a080f0028980002608005cb3c3fc480060708980006080065b199f94801008fc1e700003c803e082c3bf00008080340800eb905fef8804a1c949c012408003c700443481a608006490043f080f608032d1008024833a49c3b0000693b19c008a08021c1121170811c080095f002d6880a608708d1000024803e048170001e1b12dc0030080f425000194800a10000070800013561cc1004a074bc400100800511099bdc80ba0807f3100436880064e8b44002608f407500004080780985ed30000108052187e3c001403c794006608c1f7b000038801c080006108000c70c1981000e0801d2101671481f008000590800337057ef500de080077913b6d883a21e5d54031e080293f076458801401c16000280800481026f708020094a30000c061c2800420801e2500544c80ae4ee1b8003a39ec04000c,
  0x800d6976764c801a37c2b0009415b268012e0878e0500008c809a080022d2cb9988092c2e8a402020802cff00cb1080c8080af430021a0819e48d42c01501b69d4003609b90c500000880280800139035a18802c08001fd02f77080120801b050008fc8052172008001e0800f0702204480480cf78c0072129b8800380b7b78009aab75540104417b24001008011fb008a3c803808fad5d0000148016760050001e96ecdc001e08000df0369788056080004908004cd08e2dd0034100002b4d01fc80ae08002f53446b88044085ec0d000220803a29f16c015608004c7130080853c0827e27000d88806a080b92f00024c80204a194c005e08005092bb5b8809c3bf10000660a87bc0032080020b135b90807e42c3ec001e0800e71036a28800a0302f4002c0804859000efc8010094b85f000024800210a7e8003608000fb78acf480be3de2a0002608104e7003f04800c,
  0x8107a5001668801a08041b70117348010069dd4000e08010f3000e98800647782c000408133bb00270c80e42073b4004807626c00148c7964003a0514b000bc4912b8060c080051143d62081f80800bfb066bb0801c0800bb7046578800208a47c002a08031270552e0804201fd74001e080058f0380e0800a68e8cc00300807b5f002b8c8018c7e99c00780453540006082418d000180803c08005ad07411880380801b25003b68809408025d9002790809c479cb800145261900040d19b5000a80f8340000e3c5c740010035a0c001208046d3036ae0801e080529d0207848038030c5c0042080042500efb08016080cad900032480240f825c002a08313e500007880960eab64002a08001a5010728801208042d30029f480140aa4740070081165f000e048014080f6dd000944800a058800000c08007cf8c9b3881d4082572300024080de,
  0x2169400b803240c0008080012581edf480a070cf7401560802b7b00cd988128456d2802080806283007ab8800e4c3b740006ad93b0000404b858001e080026b00866480245820fc000609e5f5100001881040806673000290823808002a5037f2080aa03417400b2080b5fd0004388012080080f003e4c810a1b45d0006008000e347e370825008006f123bf50805c0810967003878804e0800ec312775481ea0800fd1009bb8800601af4c001a080373f00c3e88012bf213c003408001a50c4f5c8024085748500003c801e1f45c800180f0828002408025130100e080080eafd0000c227a68008e080be75008bd480a20891a801d003ae28020a080036d080077300669501ea08277250000f080800802cef003650803c1fd7e800c408040eb00141080620802a130016fc80ac08008ef21467480800d1bc4015a0261c00048080001f08002b314feb1001e08001010159b480c6,
  0x7c6d8002884c4c8037408258d90000e0807e0806731007054800a08e73c1000030802a080004908001c94072d50032080010124051880400802947018d38800808026650c3568803c08005e78b5590801e050bc4003a01b1200002080045d08005c9003a65001008004c708005170033e50006035850009c4478e800b4080398b0051908014166a48027a08028c100090c812008006cd06bafc8048081cf8d0005f480e4081b97f0017c4801a08000dfa1d5c88054067b40000603697c001079739400120bf550002629005400540a897c008a0af05800661587bc000408099cd0004d483e024d81c0036080138b001ca8801e080dabd005734808808002a571f82c800e080276d03128080940800b117fba68803209c7b402fa08000df080b00803618cb7400fa0851a0000c061008005437caa000b4080a2af001de8801a08004c7003b24800a08001f315a59080085e1b60001e,
  0x7185f0002a7decd4006008001bb01539c80fc084a7050000fc801210000058cf580c0020f45940034b43b3400800806cb300037c804c0819f9d00066c80aa0804a6b0028d8800c080075502d55080a803664000040851ce50001f8808a08009250198fc803c45faec031a080c2770039e883d2080500302018c81aa1a2300004808001a508001c90093d100cc083d19b0000f88064081e3ad0003f0801808003f530b9a0801408043cf031688806a446964004208008156415e080900800427036b40804e0806b5900dc7480060331c8001e080127309693c800208065390007a88034b8a610009cceb458005a0bd654002a0800151013a1080480d9fe00014083281f000248800c089866500002080902267c0002808f3700048080003d08001af3e7f610162080076d02994c80a45c7afc003408002f9021e1c80bc177ddc016c05a66c00f2ad2288007e0819b0b00157c819c08032e90005c48056,
  0x80c4c9000f54800209829e7000028801207460c002404bfa400120801aa7009bf8802801a7a800d4083e939000310804678e5bc001a08012cd00109080220810d3f0032048024381774008605dc08006c08b0a83000040803408005510d9a88800608008410b195480aa08027c10008988034074fd003aa08001259e1d6c80400c73d4001808002ab076b0c80c2080067fc71788801e080c8a10040b4800a093588008c08623cf00016080162ba934007e6a7778002a5924ac008408106bd0024b4801a080002f091438805e080074501b20480e40800a39018624816a092f15d000010801e080282100bbcc806cbbf54c0030bc9a94008a08006df00c128808820bc6800180a19b8003208000b508001b101d08500c008002a50087dc853a1099f0008e0f8c64005449a4cc0026c187a0001008000b5a69a40803608002c5691e9c8038083c731000194807e080011900d618801c,
  0x364454009a2338c8006c0203a0005c08003ad006d28809c08008150487f0801006783000140800edb00117880040800b237ebfa0802a0404ac001e0835d9d0000f08008b21b4000160800599008afc80b40800cf7825654801e080009508000b30197d100c60801b8312c86483c026f7fc001e1a58a800360a5aec013e0198c00078116d9001d40800577215da8805c083df5b000050800c150688007e23351c004808005cf00283c80340a0644004408005810184fc800473c2e4006008031c70363e48036393b88000808006a3024ff8802a243a0c00581b1a040032080013d0a40508028080121d00306080b6081208300013c801e04746800300812eb10015e880e4c97f7001980804717014de083ee0276540042022380003c0272b80048084e2803140803e2f00a4b0800408017a50474a880c89e5a18001e08e78e100005c8040,
  0x80049d04f4c080c61888ac000c19495c003008097490016f4803c0800679214ed480900819501001e4c808a080009d08002bd10ecd1001e0801b2506c3f4802208071f50018908036080018d1f93ec803e080050b0038688018080ba29001cd8801c1e5040004e20ebe400540804d050006e4801a0815cd70001b88052081637500041480060a25b8001e08005930036b480320390e800160800af1026b748084041ebc003caf3ecc00500800eb101e6ec803a08006110b7228804a0800f29034324804230b060003a080321702613c82f06d7d740078b30bdc06600801f3900075480123e74e8000a0800ab500b61c801e08016750958f8801e59d9cc0036081631b0006008062080032b00f0948016750510005a59e0ec004208001b109f0d8806608024d700c3cc8002081d08f0011d8800a1d9ab400064869a8000836ca78001e0711bc0036080229d000cb0800c08040670275f88036,
  0x7770d8009608023ef0012e480f20801f51002c38804003382800183f646800361110cc0006082dd3f000270800c08002f5080036d019c0900440806e81000310804217d32c000608000d303502080580821a8b000ed08014031fe8002a0800e35006a5480b83f23c40054080079f5a5bd480680715e4004c081467b00033c8488080172301a90c8360080273700130c805a7f177000be08000a701812c80660800dcd01342880300411a8001a0945c4002e088342500013880240609f000300801163007d7080c2b8eddc001c7ea3ec004408010bb004ce480280970d0d00000c805608d16ef0000708004027c48010a080083fa3f234801053d4140050093cf9900001480340792240002080033502f2e880d0080035f005f58808a088262100003c80a80811d8300096c801e08001d300da58814608007cd5536cc802808002510580a4807208e70f100001880cc08045410009f084a684742c0012,
  0x22ef980004080028108002e3030a81003608020890020c4807a080069d002c60800c5d6cc80010122238001a68245c004e08004b1080071f005d09000a0800ef9078da48044080006b08003050256350022043c680008067d48004e080006d2dbb6c806c10d48c012408004a904950c822808028bd010e24801408002e3014cec80600876dc003c080222b0d33cc80c00800c410f9844835a0800115010aa881ae080011bd70e8c8014066b8c000a08001cf010710c06608002ab76ac64808a08008bf001b9080ba319b84008c0800ec30e650c801e3c7d080054080363500bce08016041ba4006608461a1000138800c19c7d0000e08208d90003748048137b6c00400800427015c3c802408090c5001284800e04a800001808014b70046d080600802911000770812cb89bc801a2af78bc01ac080191505d7dc81801d6a3402a6c74f90000a01e23400320768c8003a080009d08000b53f528d004e,
  0x80051501847080701407900008080307d0093808094343458002c0a9400002408045550024f88022080406100036c803e76b23800580801a4d0213d8805005c6a8000c08004c70047f0802e27d7c400aa3d6c60001c080010d044058807208001a500e87480bc1dda1c014a080a72d001bf880d2080166f24a8c481cc0802195028794827801d38401e60808d5b0001c080280cbd300038080758b007c00801e0807f1500021480120811abb00176080c40894ccf0000d8800605363400325e7618000a080079d4344fc80b40800bf502184c80060800241bf6760801e0804789000f3c802608003d10580b88064080020b5b7fd08018080015b0167a0812c0800a4900238880bc080d603001450802a3e81140082043998017008198d300048880f40807825012d5080440800f4f5765a88172d0e4ec01fa080059900a6d080ca08001e70bdf9c80ea02a4f8002606aec40042080094f0078088048,
  0x88d18002408004b1597e50801c97f1b800ae080017b9b93dc80fc01b66c00860886639000148800c08003e5006e008004080010108001a501b709001208043070004a480240eca0c00e6148c4002aa0387fc04d008004fd01743480a003a5e40014019e1c001008002a101a64c801482b7c4004015f90c000277811800640800d032c3eb0801e08005950050948074d7107c00120800dd3000ff8800c080064103d9f0810c403128007e056eec0036808bf0000208001390134fc8018353074006ad4a4680030c80ad80006080fbe300117c802604bc1000120809f7d00256c80580823597001254801a044158002408001a300b0e080480803eff0005b081860801ad504936c83a208027e301eb008136a5be44002abef440007e080214f02612481b26a6e200210640fc00010045d200054080082701012880300c9c480014,
  0x7845c006ea2d180001c0801da709ce28800e0800d850224bc801814a2a4001808474bb0003f48006123640002e0a2a2c0038080006b3779a48096b7b588001c01ecf000201146d000640804b4901f42880020809cd7001954801c08080db0003fc80140801e89000c44803608001850356f8800608013ed06e44c807c0800a4901f074804a034820003608317c500012480120a39d00066a04a5c0042da9cc000420a993c029a08029d5005c08800a29697c002608058f90026a88024087738900016080309e2d800142081e2630003cc801a0800a85005438805208000e9018564800c50f66400ba080155f00bb08815e1492f404f6080079d04bc30801e04bb040002133270001e08fd46300005c800c057c7c00100800071041f6480120804e3500bb9880ba0ab18c300000c81aa08041f30105908002927b14000a081d98d001ae8800232a944001e,
  0x17add8004e08004270107fc800c46361c005a0800cb50713608024a85218000a081553f0011dc806002abc4003808009f700628480360f1168013208001cd3533ec84862047d8019e0800923d9cbec80d80800d87223f84804604f440000227298c0028080095518c2ac803c8244fc0012021f30005c08017a500b6f880280a732800782df43800300800fa30a24388024a00530005a0800ad900806480120802f81001998800c08008050066c08006080a9a3004164813e080d321002bf880380801fe1067978803a0802c570187ec804e0805ae5006018800808079f7018ef880245e85e00004080016708002bd071e390074097070009408068bd000738801260adc405b20874df70000c0818c080076d0baf7881264e6d2c000e0806f9b000740804808df031000010801208095e9000734800c080c59b000e8c8006b36d9800369eb6540006080766f00f9b080c0023990000a,
  0xa6c6c0042080327500092080641980d8004808000677908d88072080058f2e82c4804e08001510800493028cc9038608016f9005cfc8210165514011a08015250ceb48818008008e1034d38801608033730077c4802a0800d870873a880140800f4d0f254080f603ee94002a080007f669b8080820800137032e748014813634005e3d7da8003c02c160005608001f7042824807608061e1000be88002027e0c000a1709d0008a080188f0544ec809608901bd0000908002080202700233c804001d004007405675c0016081b98300013880e608006a30266a48172080095f002658807803eec8033208013d500224c80640800a2100279c800c0803c71000534806244b97000128abb9c00964a5ee0003608005f31485648034690b340038044674004608001a306a7708012d0161c0126080040f2c53e0811a15c23400fe0800935004a5080400802983003510801208007570d06748002,
  0x8025cf029198801e0198dc002232fce8000c04e660001e0fb9dc003205d9800058080ffd9000570800219120c00160834fed0004e0800c1e89b80042080038b033fcc80140854c49000064803404bb34002008008dd0053148054080048100446c8004320c6400a803d7ac000209f9d0000c0a403e3000008800637f4ec00488f428c00b208056330009d88014080116f1ad5b080a804c520019ec302240060440a44002804c044001e0802303020a18809008012971555c882c63ca0c404e00803cf7000a64800a0ac878005408010f30839108012080dbaf00078c803008e2cd300003c806808043e70085b4801e7588a0002e42bdb4001e08003e53b76a8807803b44800140800551ad6470801647865c00200801a7b06140c801c085d34005a080d50b000f48803e2a508c011408083ff005e2480220809a4f0001b08026,
  0x16ff7800100801dc5001a28800e26bbec00060803bc3000c708018081ae67000ee080c40800d8d013278800c0806c7d000b40801208072c70003cc800208004811199788048080f59900311882d0080074f015ae880a60801d63010a4c814a674cb800180800a21022d28801e081fef70001bc8066031e90000e042b24011408042830048748058081bc8500051c800608190d30007b0825e03aefc00560459e8007808d764700002880660871599000074801008001a508004eb01209d0086080094901be008030086c9c50000a0805e081534d00101480060800047a78ed880320800af1bba60c80227b64b0000e2e8b24000a08280000600805dd7000540803883f9f000c617f31400ba0a0c51b0000108108080008906b740826808032e90005d081080ff3600416d70444002e0698e800c602dc84002a039fa80002029bcc007606d998000808019ed003878802205ed04003e,
  0x80033b06482480360d038000981f56d0001608003297abe84806e0805053000548804e080889300da5c809403ba3c002a080041b20445080680801e07002860800408099290005e880f005d19800d408057d1023410808aa5c49401a80801e890150b4812e080009508001016573510022ab2ff4003c04bf540018080026546bc9c80b010192400d21432600042080325d000bfc83600803c1700d6e4805408011ab22c8f4800c1394240064080205f0d0404802408647870001a4801e05bd10005c080033514351880a2037a0c00284824cc010e0801d3900a6f880620302bc00160800c3100c9788026471374001c083a25b0000b4802a080097702112080840800aed2fa528826a27312c00600800dd303222c80d40800515061364803402f6f4007e08156250015a8803e085e5a70001f48148080ab9d0020f48048592d4c01e207ad9800121b673c01ba2cf7000014,
  0x810d630009008036025fa40002081842b000790803a0800959001ddc801208002a500a668808a08000890800313024e7d01d61e6398037c081cabd0012c0803c339348005a08004eb015504800801b124002e177a9800060801367032334800c03d0ec00b69e1ef8005408003b90abad0806408017412b1208817408002393ac14081b008017630013208102d3fa040002502808004208558df0001ac8024033bfc004e3dfcd000105b00b0003e3e7e5c001e0df0e800a8080916700d4d88048080fb8f0011a880483c34b800703b18b801400800151080024b05b35902b6a213ec0002080033bb46298803a733974001e0803ea101642880420da4b4002c2726cc000c08095ad00751c80120800d2d00611080780802875005ce081601ed7a0028a080026508003fb01903d005e76509000128a33e4002a426f78000e07531c007208096d10001788016,
  0x930985000014801c01df1c000e0800049080043f038601006a09d037d00000c80a40800427015704811404876400e20996a8003007f158008c0be580001008052eb000360805a080016f00d554800c082fb4f00029480080802d1d000d9c807848ddbc006008196b1000254800aceb8c0003c0986b8006095b848007a02bdbc02da08001610d49a08150080028d6ecc4081b20cd4fc0066080078d10e3508058080010d128ee080600839025000060807a0800043080005909fca50052294c1800247473c000660daa84013a0dbb80001e26fd44001e0800a3902f8b880ea061f7c00360801091064cd880464e81fc00020814c81000ad8807c080002f0cdbc0802079ea000016080044f29c66480303681fc006e0805507001dd882766fe2e40126099abed0000208004ac543800cc029ac000300500a000080801efd012670800641e0940022,
  0x3644800280b9118003c8246a00168080016111f67080d2083c0d9000564802a084d5eb0000488012323cdc000c096509b00000c802a0800fe9005a48802c08037f702fe10802a35094401020800971004a4880341628d00012080363b003504843a08095170003988048081be1b000178801c093b7000900d34d0001a1cf714000a080f781000258801208015171b9984802c0e86e4004208bb880178a6fb480030080a3f10074e880204d0368002808003c73054d8802608eab7500001c80100800397b9730c806008001011112f481b20804fd90023a881a808180ef00010880443f12e0001e08084af00e6b4800a080011b04f2908012081779500009c80140b731c004c08036e30243e481d60801d9f00218084cc08006d908b9f88062080016f05c4f4800a08005abcf6ed0807aaeaba4001e1baea0003a080115f006234802c0c9dac000a080df730015008018047d30003e,
  0x800b23036e748004ca45440042087f781000060801208d7f63000084806c08046c700300c80b408004c700747c80500804a23004eac805e0802ab90a9620807803495002420801777003be48118020d24002602acb00028165120002c021898002e080242900c3b4809608000670800419049d4102240800e8713632882500207d8008404449000020802c17008e848004405bc4008408001bb0137f480120457080002048db4001808031730041d4801e0800f47003058807e145a14002805d3cc003e081ad0700052080fc0b1118004011d9480098082227d0001b8811a08001a508001df00a1ed003a08038470013b080500800065035cf080ee6210fc01e60800b8909a3c8813e6fb6940008080464502eb4480a84056a40022080020b0100c8806e0801a2101051480c608007cd245cc08288080092f10d7b0800611e064002e080252702c088800e05d6a4000a0815dd90001988038,
  0x8001d3b856f0816a08058df02e5948006023890002a08000e90664548084129aac006a100002b611c4080ae0856bbd00015c803c4278e400480801a2f000bac8026094fd0001c09be380062442a2c00823cb910002c080139d2b2a888076080010d1b52ec804e080220300bd30807e0801381006f2480062350c8002a09a88400080801d9500eb64802801a96400a20800dab04fb3080a808005c927b820802c08bd78003c0803941006bb0803c0800b8d1474e8803603bef400100805803000aec8050d8bedc00720801f49022138804631a5d4051e2624c00028080044f00cc308020ae277000120f1724024608000430410008022080425301d1e4806008010fd068ed48116ad76b001da292184000668963000280465c0002002c380002202c16c004e0810bbb001920802a080375d014b7480320c8fd8001202f674000c,
  0x8025f906de0c801827b70c000e080003507640080040b51b800260801247156364804801aa74001c080045d039ef4803002a264005c061094001e081198d0007308094604548005c31b190017458850800e40814b7b00050080ee080031d006a7481080a10c400120800a9302dc3080a21ada5c00020434080022081c79f000084829a08001a300ddd080509ecef0000a080096b03e07c804a08037c9002f38809c44f15000040800089033c18801a080501d0135dc801202087000940a912800484da138003e43dfec00a6304e90005a03483c00b608001a5286f70821410000bf0dc51880c608014cb37155c800208001671bbcd880060801a2300292c8040d03c2c00061e14a0006e07141c000c080933d0014cc80940822ced000bf4800808026c300073c80160802fab007b48804e08001af3200ac808c08186a300065c849201eb500070,
  0x80cbe90004dc801603b62800c801af18025c08016a90194a0809c08001c1077f888018097799d00001880060801c4500b694802608002951440a0800c08009eb006ec880120237c4005a08064f10040d08052085973d00021c8002200338004c08015bb00243080480800b6522cfe082ba1a3294000c080353300049c80180803a5b050fe4800a86e1d0004402e1d800126c019c005218c480004408013df058868806408006a30033908018080144d006000800e081593b00046c808408018c70109dc801c15d8fc00723b97c0055a0800d4f001384800a01e79802a008220db0000a8805608002bd02579c808e0801e71000b708024080484700097880561b56cc00606ec5940078058b740028080051b992ab4805408034ff02a17480180d84bc00b62ec9a8002a08001d3286894803c086f14f000034802a3e5ce8001eb6bb0400186cb1ec0066082afb30000a0800a,
  0x17500001a2080d96d002c0480960877633000150809e08025bd003494804e082e64f0000988004a8f5d00042391404000208011f501a978800c01ea300120081ce4700041081387bdca0008808015cd058230800c08000ad03298880d4080549d0036d08256705864002a089e68900009080203cda90001c147a68009225255c00100800397024864816e0882c39000078808c0809947000320821c0eacb8008e080aef500048c80da3d277800ca08016eb13f26c806e24e76800120802ab909ceb4800c365c3c00100197dc001e2a135000560bd68e50000048102083867700016080100801f7500120081be0420dc0010080048b04ade4808408f07e100002480065b107000c803d94000040b03b800ce0800b9b3b599c804c080118d02322c845e083f1eb00008881ae08e80e100005480200b153c00282700b4004a080511101c17880240800d794c3c008036,
  0x81f9f9000084805a08005bf00b850801a0828c6f00007c8352460878000c035700006808009d90017f0803c0804c1500210880060800db704b5148046080c4f10001e0806608001d308003370108850096080c9b5000138800c080022d00747081a408042610004088014039820001008007f700618080d20800293a8924c8066080119b0237f0808cc9e588002808824890000a8803c038eb00032b5fe74001e080035b008650802a0801093004ce4807c6e450400ba0801b83001dd0811c033448025e0890739000074833008000ef1f9f64802a08a6f2d000038802e08186590024e480c0080114505328c80142602b4002a0803037028c10820acc77cc00d819837c0046080a6df0007808012080b7c1000504800602907000362c59ec00180801a11002484801234a49000300826a9b000090800e0b7cbad000004808e0800293051ac88044039910003a080aa3b00030c80980809037003ba4801c08da5a300003c804a,
  0x80cd2500012c803e082a6ef000cb8804c08021730081c080b607ef04001c25152c00cc07814400b408013af0038dc807e08033fd0092a0802c0801b410195e88030a8ced80034080000dc216008074af3798011810561800e608d04403120821c2b0005188064080001f080004f2a91b100300800a7f0215d0805a08002e7942ffc801408036bb05f6ec801608006f708230880aa022fac0042085158d0000508018271340029a08034e1002b34804865a13c00dc200b14001217aa20008c08000f10132b8800a1af87400660843f3900004880120800c5f02ad8c8138cde51c003008002dd037dac800c3d2d1400260801537005870801e5d7604040e0b4e4800700800407774a988044025c70016e08e7cbf00001c801c0800943001a948012082e625000168802a08009c757ef34800609369df000018801408ee6df00001080424395bc003a0a5d3800065128ec0054,
  0x8000e503aaf08190081244b000150802a858f9c001408071210010fc8042723170002804d1c000480800185131610801202dc6c00366d71600030204b4000300800e4b27a9208356080094d18c3ac836002f9840036b9bc7800666977fc0046178470001208005b302ab4c80060809017002e80800e0802acd00a684801e0d9ca8005801e078008c080065300ad20808a4e914c00d60801e130424e0806c3c2d78000c865890007e0807e730001ec80540802e0702f604804e05d750001808001bb9adf4080265d24dc00de0a04c8018a01eef401b80801c0900c91480a00a0a2f300000c801804d484001408005f300dedc80100804a870051b4820c0a383403307755ac001004125c00620800337167de080480233f0002209b8a0100000c801a081ea57000d7880460878d37000024801408006c50ee7cc804c0800da300ab54803c,
  0x1e4fc4002208026590007c8807408061e1001a9080463540e400620800373080052f004cc1000408016d3003b2880783fc58801dc3f59b00216109ccc0066080136d065a8880960801877005fd480280802527009dd4806c080abfd0017dc8048120684001a080ef71000c80800acb7a8c00301c9c8c00144a0eb4001e2c9348004603b2d4003629283000b60554b4002201a700005c0800269028bb880280740b80138080007f059e3881380804f2d00031880c608020ff01af9481520830cfb000118801e080b92f001144814a09b52804b408277cf00027080260ea4f40024081245b0004b4801808002c500ba34800608305dd0001a0801608005f300cd8c800208003a101d45080520f5574000e08007f70d80d0801e690694000425e35400120803ae1000f7880361f2e04000608010033cd2f08002080009722069c802e0807f4b010d7080ce42e00c01f2,
  0x7200a0000a080038b00644480122b9d580012b5bbac0072080050b3e2e60808008052b1002ae080280db5d00006080363500e9dc80180804e3500039c801408070c3006e54803c08028df000f7c80dc03027c00061b6630001e08084e300342c802c0800833009f1c80280818307001ddc80a801ac340014084ad4f0002e480a80d55bc044e080801d008a48801e04f164002a10d418004e080c5ef00038480200c3af41000004801014a1ec002408003cb8c163c8008080393d005ee4802481beac001e5b6280003408649e50000788030158fe80086084a1010002ec838e0800bf5007bf0801208002e700911480120310c800860fd1d4002e08252e9000ae0800c08004459ddb68802c020bf0001c0848cfd0003188096133d7c003819c8ac002206a578003c0d93e000380fd310009c080cca30020d880b895c02801f40320200192,
  0x80085d0692a4802a3ea670001c08000170a7598800c08036bb0009608018080dd890002108024080064d0124088072041934008a0819e67000150800c080387100097880ba119694007a0800527056e1080100218d00050080d939004570809c04d4c8005a080229d024bec8432802ba0029852641000320801697001cc480520260b80038080006103225880040801525015cf0809667c704007e080066505b51880120f0eac000c080035f02f79c8012080074b0097f8807208001010f8484801a1baf70004c080bcb700121880080602180046180000bd838f4805c0a96ac000408001bb1c19c48056085d5db0002b080760800445042834801e08086210017b8806e08003d1008c6c80160817b310008408026080478300cfec805202e8f000da0800a1f0caab4800a080645d004b18802a08059ed0009e48050354284032466091c00a208017cb0345f881f2083a66100041c821c080003b08000ad05c35d0006,
  0x80373f03d10480061bf000001e0800665700aac80840800907004ac480840806e1500d70481b60800df321f7c880ae078bc4040a0822b67000088824408013af006330800c0fdae8006c0800c954841a0801808883cd0000308032080089ba6af3c80120802ecd001888800a0809faf00675c802608005f316b47880240807d6300b200804e38506c003c07a71c000a081ada30005b880324a944c008a08b6a0002224fc3c0008080df3d000124801e0800c916a3d50804e034abc002a0800dcd009e608066087784f0000948030174914001e0a8a88004c080268f063d20812e04d65c00cc0592e4000a08014b7001b18802ccce78000d201be9c016e08077f3000d0080fa0800ddb2e173c83a8080bb430016448036080422900093080140929f8006c3026500028080013d17a000802a080a6ab003384801a08007ed015608802a0806fa301e02c811e0bb54800140802501060ec0801e,
  0x80005924afa4803e080f3d10004a8804629b794001a08041ef007e2880407db398001e08398390001d4800c09367a500000c80d80c2c7c001213041000063707ac001a080380b009bf0820208002092bbb4c849a080296502da888046067ddc006208429790000c88040080410b04e82880380801459005ca88064080006108001cf0c29710078080101f0f4ce0801808002d706363080122431a400060b8e00001a08000bf08001cd12958d0018927e5400180800a6127114480460904e000380805efd00fb3080646d3bd8002a0803059097e3c8072080041b027cf080740229480082080006b0b598c819a080013942a81082640810580066045eb405dc0805a13001ae48024080015101142c800c01eebc003a080009d0861f0801e080aae9001af4802608f2b800160801cb5001cd4805c13145c00281d820c00740812445000d24800c080015d05a9c480040dd5bc00240b8fec000c,
  0x8029e3000d288030519398003408057ef017370800608017f306a0ec80360800101080012520eb1900c605768404c20801de100aae881dab46684002a0800cf70283e0802c080325901fa788054081a5af000d60808a02addc0022ae2148003008008c30041e88012039c240020080110539bac48006080065b0087b8800c08040db0125208018446170008208009a905439c801402a35c00d81cbefc004e089521b0000888004024210007808053b9031980815e01f3fc012c080220f0275a480ba0801fd300cb38812ccbe6a00360073ee00070021900001208008e903cad4800c08021fb03a73480060800d3f09d788808c1f05e000d608017a502802c80a84cc7ac0006080052f034db8803c08a26b30000608048cc64b0003208053ff003ebc807808009f5005c6c807208009eb0021f8804e08019ab003a54800a0ad17800062d975c001a0246280088775b7800d2,
  0x3ba0680016081c427000a8c805a080021d08f868801e33084c001e2ee4b00398083558d0000a0801648131400060800a975c2ae880320800e9b1592848034b9823c004e080f241001200827c024528026c0800161080044300b8f100040800971005da8805c1800011240ef080480423e0003408006b905e8d88008080058f3c60f880ac035670001a346084005802bca4000e1566b000120800bc30124e4806c0221d4001008003770c2cac803280ea900030080189b154e7080640818cdf00136881d401a04000e608315cb00006481600dc14c013eae0498002044c7c8015a080877101365c81d608a0e350000e8819c0800577005fa0807a040f1c004e08084a90025d0801852dea0001c5356c80038080095f401c1880181925680024084ca89000200800a081170d003dbc803c045a8c0092032770011e0803d7b020e2c80eab5f7400044,
  0x82fccf0009d8806c08008a5009f30805604a01400b40800c8903b24c806408004ff010b24801a080684b00e600805a02cccc0064080127943c7f48062081436300094085c803fbd001080da3a00030583a40005a08043e70006cc807a0806d0d000b78806c0804111011440804ecb1b54000418966c00060c62d0000608251d100093c804e080065b1bbe388014704740001001bba00002298dbc004e033100002a023f3c000a07f008000808008410e4718802a0800a8100238c80700829d400840801e01020e74808c0c848c003608186530003f880cc6fbcf000520800bfb0048fc81d6249f2001c2080386500532c82a6081ee5300035080649d0938000601df7c005c08001f34f6e74801e084067b0003e8809608dd591000064800c080c1e7003604801c08497ef0000b4805001f054003c0800989001a54801c0805633002244800602d03000a4,
  0x1ed6cc008808e5fc003e08003014860e880120801139007a5c807e08001a5014be880060800241015f2c80280cc36c00260813c690002f08028d5b460002c1e63c800521277c40042080001f08000472dae6100680800cc705405080fa080240503de5486480800f9500126c804405ae2400365a4988010c080017f00c240803e0803853000e6c800608059030020a88012083a9f10005ec80484d9cfc009464928401a60b2f70002a08007cf3cb534801e080010708002410f5481003c080e3110007e88006448b64002e0800a7f025b608008080059f5f36308034080bc3b000fd880060c4644001e08090df000d20806208123bf000b4480ca0800b47017c2880140801a35002620825c08090370001f883aa0800c832a652c8142080013306efd080300805cc300a110801a98417c009aa66f9800084c0ec8005a080c4c9000424813e080077956a2d88010231f78005012cec80004a4d600000c,
  0x828e130001e8803608069e50100b480040817afd0013d480380804b0d001e7c800a0801bef08f640802a67a5d400140825cd9000ab48040090f840068085959f00005c80240805d13000e8c80100800fef0035ac806c0802a9d00432c800e080051b1c90e8804e08373c10001048220080285102b794802c77b57c01f62e04280014080036d08004c10072b10184080023908002c5017479006e0838bab00004c83a82238f400880800fa7034d64801e0801bd9017610803008026c303f5d0807807d580003c080062b517fc8801806b6b8000c080051513d3408008080a0db001fd08006473c44009a080008933231080021b1d4400d618a2c0004808090850002d08014dc1c4800520800aab3a23b4800604dda800540811e5d0043b0800808020890046a08004081bfa10000a880560802e250006a4803a13b3d8000e044adc013c080013700c2648002399c20005e08068bd00215480bc080da9f000274809411c6dc0020,
  0x5ac18c005077678c00063e76e0000c0803f6705610880e40455c000b80818f9b000cf080d80808105000c6080060801acf08a36c8044192d0400a6080005907bb408072080055104b9fc80260803f3b002f30808208002770bca8480da76a19801ae080013917849482ae36bf20025e08e2e17000064809065c504009601cdf8009c0800089080010112cfa100163ea6b40008080139100373c8072080402100e84080040800abd00e4a8807e080016108003cb02553d001808009eb015bdcc0182fc30400060800469019b3080420800a39110e5c804a08035d5001d98800aa1f58c00de127758000208001754f9c9c801008011c300438c805608000e908003d1025d190036080f2ed00019c801608027c501608080140841480190080024b020148817a0800bb970941c820a21741004d00802add0596308012082695f0008fc802229eea8003208030230004fc801011583c00ae080ed55000138804402e3400084,
  0x3bdfc000420e369400ce08026b300e0208244081656b0004c880fe63271c005208037c9001c9880780820ce300007880d20800c9d85f854840e08001b1024408807206630c007e1800007c7c3f8801808058f90079f8803eb8d5ac00240a57e40018a81fb4000a0806fa3000270802c083b32300035880220800049080007f03cabd0056063548001e089e6c001e0800907003230804203eeac003608270000b807df7000240800335006cd8803c0800097059bb0821e0804e5f00035c8172080115f2b35908270082b271000210800e08008f9002644803606af780010099dc03000018800e44179c001679fda0006e0ba035d0000048012aade60002a080962f00263c803608238870000e0815a08021dd00327c8068080073711c7bc809c085084b00011c811803236401d40d1a54006208004d501835880d20800b2d03a19c80160800de5377838802408002e300d590801a080015b08005bf00b9cd0058,
  0x2e5d00024080014b7ed078801042a068006c08015c521fe708002088d24004808005ab00988c801eb2ff4000520801ebb016b6c801a08008e9093ff88018080b1730017088012045fac004605545800262f70ec0136100b3000e00800ae7013a308036080079d007f548034080141b2f097c805c087581b000134810e080242900b22880c6048314030c08017a500268482ca08003471d54b08028080006d09d02080300800269390000803c080236b000a68803c08000354819b0800c48bf88003008182710025c880480806dc300fa3880360800dc9001764805a11aa680018083383f00028880d2c25764001a46e760004608015c10043a4800223221000360800d2b00284c8010080006b080031d098cc500120802da1046f208014040d480064080086900f7b08050becaf00010082d56b0000908024080017b08001a30433c900140800a9f112d8080e80806745024510803008003376274b0802c071f08001c,
  0x800df3001a1c801a08014a1063a4080101a1420001a08002d701769c80540db38c012a080cee7007890801a0801105002bcc80240e59dc007e62441800900801319001bc882740cd830007857a3800008029f90000408024670674e8801a080102b00364c8004066eac00189921e4000e080035b089ce0807808020a1000b5080120278bc0036da6b60003c5d128800283ad6e8001e080045d00750c806c081330f000234809e080748d0006b8808a02d934002a0501e0002a0803b5f025204806c080922100440c80541fc6cc006482278c001a0bf09003fa2bdf94004abbb998001208266d100008c807008001a57d195480142d6f74001608004fd0057f0802635b24c0030080044508af34803691bb980010080051b00a39880621cb10c0024bf597c003004652c003c0889040192a425100090,
  0x91fff900002880184ac6680046081b1210001d4809c08004b104275c803011f43c003208004fd046300802208012df063534801e069d80001a01c10c002e0210f0002c0817c6300030882ac2fe6400106084504001881885c003601e9180024432c30003e08002bd02326c81440800c2508df5c853a080399b0025d880a629562c002005eed40028080082900b61c801208105bb000288802c02608000120805a17000514800405e65c000601c638002a080008b08000c510bc85001a71bcc000060826dd90000bc8006080552700278880584d6fb8003c0805c2f001c808006026c4c00b4080060719ebac81ca080335f000cb880ee16e57c00182d94ec00c20800b1b0446c8802a0fe72c00460800683006978808001a31800660814855000244804e019ae0025c08001b703d5a880de080d469000f9c813e01ca1000064eda4c0018,
  0x8018e5004cd0806c04f80800481e13a8014a0804c15013cc480a2080b0cf003590804e0801fe70241348030080388f00553c805e065c2800c20825e430000ac8204080033d00493c8004080115f00429c802a080026b0a13108020081097f0025708010757ef0005a70f4c4002a080247d001518800c0c57f000a80800067080009732cd0100300805147003420803c0800e87056d18812e08000e503c76c8148080064700c0cc809203d64800f602ddac015608150fd000580812c07661800282a69d8002008002e702f8a88096080008b0262cc80820804df90003a8803c08026cb05a6f0801e0e6cf400784f9ddc00060f8d18000c080cc41002d60808c29dc9800640800a85001d40801e080d0690071dc809808003a90385ac8162d0ad7001c815df000118080110547d45080060b5464001e080050300a8488078058ea801da04137c034408001d30f916480cc08007370099748006,
  0x8004bd131574806e176500001c0801b6b004d2880060800a570a2654802a0802beb000618803204bd0c00a208024b500304080a008088000080800b2306f3b08046346d0400180800907002604801808001eb0364a48090080260f08f604815215d9c0008e080db55001e2480bc0800b1b057a6c82b20803067000cf881080804f6d000ab88030080092b0039b88034027b700024082bc2b000ac8802c0851d2d0000d080782343e000ae0811c230024948004081b2710001bc80420825a4700013880361bc9b40006043e000002080ac63000794802a08000bf049e98803a7e345c00cc9b2d1c007e08000c108001fd030661003608085a5007944803caac754004223c058005475b67002c4034a8800081148380070080035b00bda88048094a86300001880bada9cc4004e08001751866d8800e0801169000de480dc0800665222a74802432e5540188080004f095b3c808414b334014a,
  0x80184d00399c8026080036dcdcf5880360802f7504b22480061152b00016141c9c01561df4a8020c0800089080010d01c30100d802efd00024080056503266880b808002650bcb688038080003b5caa58801e0be6f4003403120c00140802285011e8482402cb45401f608017c9026070801408014710085e8806418c900001208046f900570c8002080007f16dc0880160d155c00020800293475a488022080092f043b54800609cf6c300001880120802a01002dcc807e08015d702a6d8802005ab1805220ebb74004c08003a112be5c80540803209003b94804a346be000040586c8006c080001f12de00803c08001b7235c08800cd4e1700050080149f002dd0801e080024b008f2c80102d5b1400d44de234024c08406c900004480cc01c34c00286ad4cc002a0805cf9001638800e0495dc000a0ba828002a0800e4b02277c8050080f697001b4480166626880066,
  0x8009c70b86c880206d6c48004e5c3adc002208007550022f8804408002510310708150020d70022808056170303e0813e371bdc0330413c6c008a08029f300bff0813e05a794003a07470000360800b1500b424803003d734002a080013333d7a0800808009890153108058580aa0000c080060700859880fe08c183500005c800a08016690a612880183df0980014049be00060080091d0033a0801c0800ce500ea48803c0800c2f008130802a0800199ad5c5c80061000167022fb0801e044bec004428790c005e0847881000210802608003d713b9c4825c1796f400f608322004ec08012230047b88020134218003c0529d0000a0802719057ce4808c0ccac51000004802e08073bd001ea8807a0808da700832c80040fa134005408009712058cc80d808004c700a824802c0802ae3003a4c809a080028100b088801e0800d8122593c801e0800bcb036f30800205b064001c,
  0x8002ab009778800c0afeb0001c080011500eb08800c0809c2b00c4e0805a0800aa91b5d3c82000800c5f1da3ac838e08039bf001b90826001d83000b4080099b04d0088052366dbc00120299a0002008057af004160801002cdc0002a08008ef080dcc80780805d4000802291c0064080013902aeac801e080035906ade8800233b2c4002a435f100084019bc800247bebc0004608766c300003c804a0802ce106fa6080821f9b3c004208000e525b13880200801549232b88802806a698002004adc800040804f190036c080f608092bf0008dc81fe07a86803c63d06bc018e08009fd00be70804801f720005a1ca76400900341ec0046a7124001440800fb5005268801e08016e100e214801a01b658002408000d3080050303a70100160d5a1400c60802b33000528801e08009493f4e54806e0800ed100bbd0802a029ac400880bb254002a,
  0x80006d05acf0800c088e3f90000788728059108000602ca7c003c0808d85001a0c803c080ab71006b548016080145901fe00800e057c8c002819e1bc0026080203307c8688006080088309f19c8046134b50002a08000590c6ffc801e080025f067020804a08aac33000034803c09125c001e629e4800040804adb032670800608004c102efd48008080037105068480160800fa70ff6788044086200001c11dd9800620811e1b001814802208000c7042840805605762c00c429193c0176080007f0f09a0811a087dec10000648118080545f0344f480c20859f570000f881540800a6f00b2b0800e063674000c1a47e4006c0813bb30007c480c4080028300804c80c2082f1d30000e880a60800f3100e78481fa8bdb48001c08001fd35f880805a081ba25000abc801e037ef0001ab5e1fc001e080961f004c6080220808b57003d7481aa7697580042086abe30001a4802003f5ec007e,
  0x8eae000280857c11000030801408b9ec7000068800c10000290800047068fb1403a0817aef000bdc806053d72c0018c656dc0056080061701df808006080425b002684800a053520005c080226700d508806408006f70988e08024080005908000fb467e0900660800017813a44803c223a94001e080040f034968800c70f5000038080042d04d2308010080083f0a6ad0801a0801c19025e7c802810101c002a0f1668003c081003f0007208044042608007203cb8400a60802195017958841c06e75001b60801c270008d482880c5d4cb0000048022080161304a3108002081dbf3000b148024080146f000adc803008023d50b038c80f602f10800100a4ad800a84fa6580068080540d0021f880160800d0f307bfc80360c720000200bbe400034080021d010fc8800c080099b66f0c0804ec454bc00080454fc001e080d46300011880720f886c001c0e55fc01382a1efc019e,
  0x5a8e74000c0800d1f004d1c80140e108c000408fd8fd000024801257b790002a080003b10c38c806c02e35c005a08028f70060f0807e06a674000c05f0dc00a408009f700205c800a0803b1102ab40804e02d18c0114080127104dc7c807e080004908000e908c401006c0801bd90030d8802603b86c000c0800fd907b0a4800c080006708002cf1411fd004e0803079097e70803c229ee805f2645ffc014001f79c00180a028c0006080a4930009c880760fba3c00084f5d1c0046080008b080052f01bb710014499828001c01f890003e3e222c008e083b84b0006d880500a1df25000008800c080169304ff40801c08011e706c288801e080055d00465c802404da84011ab6f2b0002008037ab001ed0809608010390ac66c808a08000972a6070802242734400a80807af900213c81a0086395500005c80160801edd001b30860e0801565317f548028804bac001e08036ad0005288044,
  0x529c7c000a08001af063b88808410e1e000140812aaf000f28805e08ae2bf0000cc80c80dc39c00c608003fb5c426080d0080092f015900817c1c4648007c080010727d41080241b889800ea4be1540114081963700030c814406e124007409a7e1d00001480480800ceb002e3480be0800665187fb0818808008e1047240809014b520005401ed18001e0893121000034804c080052f029b8c805a0800f59041c70801a130624002e01f4a0014a060c8400c6a16ac00066640f8c01260a5b28000808008bf25c5f88060080b9dd0002188174080016f0c5cb0800c935b88002808015c513075880842cee000012080005908000b56387b5006c0b6ae4000c08066010048cc80ec087eed100016480160802b970b00b8804a12cecc0666213698003c08009ef0024708024081a77d0008d880040809e9500a5c0800806c43000dc4b7a58000c08001a5a342e08132,
  0x80098f002e9480060b1dd8001e081154f000184801808202370000748094a2312c00683c9b0c0090081a8a30001248004031854005a1df77800120802cdb0934a48030080da0f004ee480021000061c94690803c78f57800342b02900050021bf0003a0bb6d4034a08051170005088258080303b0033e8801c08000711e16808068080047f2e89b08096882f640018b33764000a1eeac0002a080050b27d6d4808c090e72700001480c032446402be04ff28004c08000b50d32c0804e08009550053f48024068ab4005a0801ef7003498801e080068500294c80600800943009f9c8050080042701f694801c5bc80c00540801ca51b4cbc8012378b8800300800a63008268808c25f8b0005e77d48c00260807aed0034a880c62a607c04e410098c0048080022d15216c80020203600010025f80000e219e84003a0a73d0001a,
  0x8063c10003a8801897e9a8000c080038f543030800207c2ac00240800e2f00845c802e080f773000c4881d4080020b01494080aa0802a8b051c94806a0802a25077b08804808000590a7f588054080003d10506080142674a800d808002650248d883c408004ff00be80800e6bb1b40016087f19f000078802a0813a5900260480020802b330021e0802e081d31100012c8066080002908001e705d64900302171b8006c023e80001a22b8cc002804aa3c003802759c03c40800281023c7c80140800e3b00106c802e0801f4b127c80800808002bd09307080060807c93016b6480e4080e3d10001fc80121dfd08008e271b3c008a0d64e8002a08004630055a48096080062f005e9880020804e9b008a4c800401d3ac0054080993d001d0480ce08015f7000c98807c08000470772808114083525100004886442afc700046080020901578c803008a96c00080800191019cac807e080009d0181a8806408001df1bad708026,
  0xae1bf00018b0976000061be2a4000e080cd1f0038488084028ff000541e677800460815e51000114807808009ad0293f4803608005f3007aa080180800e1d021ab080e613429c0016080f0a9000eb88014080068501c9f0806408004b10fc4388042080b173002a6c806c08013ff025be4801a0560c800d608023f9106e3c834a08084130004d881ea0a02e40152080103f00c8c0807c6013f800aa080727f0037c480a20801d0900673081960802051079cd480140801ecb004f24802215cbe8001e093b1c001e592da0001e083feff0001bc804478c91400a608000b505b35080140ad14dd00000880160803c170006548044080099b22f69c8024080b07b0020248006080298700082080ac080142f0babe881e80800b4701452881e009f448011a7cb28c00101339bc004a080075700ac90801c08d86c7000078801e0293c40008053224004686250000360803d1900bfc480de,
  0x80266f003840821cd032480158863c18005e0848cad00009c810474ca940034026a84001420f33c0016080d6850005e880060802303012564801a0800089080017501f4f9001c06bbe000e67be32c00841e0e84041a130b08000401c0500020080b165000cd080160dd28c000808e3b2b000014801c0800a1f1d8ca48002080243d003c288052080244301b90c800661bb28003e64ba540022080019900c6a88050080063d12b0a8811e0800a4901424480cc04a10c03c00a509eb00000c803808011c5112a9c8022080029302c580808c9d7a5800241635a000520800af38fc34c801e440c40003c0ee6f80008b1de88000a0801ebb10737c804a0800f074f793080065f32b400ea030d7000047efe5800f2080037700e98480120596200708080289f01e95080400884db10000308008080161b00c080801c08169f10000a8801a080040fa203d48082,
  0x80c7fd0005dc800c0579b4000c080008370a034805408013d5010b24803608a847f0000a8803808093f7002258800c559f10007007809000245ed7a8001844b908002a080273700252c801a0800049080067f068dd100720803ebf00a44480c6082b69f000680811e0c602400f2080016108004ff00bc2100048d8a18012808064390002a8823e0800d4f04cb3c80060805189008e80802c81efc8000426e7a0000c0801475000bb8814008001bb1120d881981ddfc800a208009f500193c80180803d9700190480b2088080001a080045d05fb94809a080055d163128816a08de0c02042c798c0004535f8c001805ec8c00240804f07005d9c8062075a88005a02201c00101e348c0054080014b067914803e0800853032200804cbdfa38005a50ff64002c03705400100800061080009527fdbd0026068b90001622a5ec0066639be800d8080864100aa888084,
  0x800095080029307fbad000c2f6fec001c0801ac9003b4c81040812497003b24807c053c4c01dc0800d3d002e0480a04290b4019820670c009c0815b8900039c820c12ac7c00889a1f1c00ea8d4e9002160803f3d00285c800c166bfc002c022a6c0004089607f00009c8038693a64000c0346ac001e3f1ad8001825c958008a082b1d700098c801001a6f4001a0819be900043080542ece6800244fcac000b20e1624003c885a5c00060dab68003801e7b8010e0801159002b4c804008084410002ac803e0801a7d070fd0805801c92000420800a972b572c801a0800c6101aba8801c08001fd1232108002039a1c001c0abf6ed00000c80fe205b380516080032b01516482100802975001474802808065530002dc8044080ab89007684800a060540003208025d9002b34801c18147c00020cdd2000041840f8007e,
  0x8016e507d2f8801e31284c000c082c69f00069c801e080368b01a5c88006080077300a0bc802c68125c003401c7f4001e0800ceb02838080060802b6d056c348026b1d1c8006622be9c0058080006b0526148002a9832800d0856e78002a0800cbb5b1cc4803e049a180016083a7b70000548006080001723dc00800c1c5b28008c081df750000d080b20800ef907605c820c262aec01a44d7eb4046015d4dc00540802011049ca4800c2f9a5400028a4d18001c081d9450002d080320d22bc000408021590685a4804e2b0668000c08977e70000908038080d4000a028b180001e08fbdd100003c802a04eb7000260800a7b003ee48004080a5df000aa4801808018c100ff9c800208013f9000c58803c28ef10002808c82000080800161019f70800676e914004208020b10f7300800c1ce448002a080357700169c8010080a2430001a4808c,
  0x8014b108b0f88012c4758c001208001c901c4d080b6026c0c002a6410f000580800d4f16d940808c04647800fc12d9d0018a080165500ad64808c080e35100014c80520493e0028205ac840174022a04025208061ff00897081880800c777c63c0801c0805d79000318805601fec4001c080166f000f84802608001070aa488802808001a508003970362b900020800a1308f3bc803408071ef000234800e05788000240833ba50004a8806c1492a0000617d6340066154d48002a74d184009c81a96c0016083e50005ace8c2c0104025e2c009601af6803d208179f500047c837e129d48001c080132d2fa5d080120352ec0036080cf9b005e808048080002908000951615b1001e08007091ec78c801e08223910012188026a6e2840150080146f076f6480cc651fac00460cd51800080800bcb001a688022080503f02927480300802149002f34804e,
  0x80bfe300147880900800935296cf8802e0814a6d002454822e080004908000611805a104741acec8002c835f600006190c3c022c08547c0036884bb000243e2bd80030546eb8001408026530f02c0804c08012fd012258804a33a4ec00063f2948007c080d04b003f908038080187f0274a0801e080937300ad6c80423811a0006c12a3d800786858e8006c08023830baa4080160810e7f00095480502c0684000c08003050340b480781085b400a60847dc10001e080cc08999fb000018805a3b45f4057208004bd04ae9082322173d400860582800030031120004c0800aab7bb568800e08156a90004dc803c133124001e9d3ef800240276b00016309e7c00320804bbb0015e0803008010c9002480800c0ab7e8000a080403f0056f48014098954000a166278001281942c0038582ff400360801bef008e488010,
  0x80016f009cd8802c109ca0008e34803c000e08389ef00047881d40800dff13354080820fd89c008010f66c00120f686800d80800b11228428801c08002f9080031d00b1f1001401e8680076080300d03bed4814a20aeb80084080009d8a1c80805601de040072142e7000300806193018830801c080aabf0006d880200fad980004237690001e0801777007eb480320801655010490801008034190200d0802c716378003adc1c7c00200ba2440006080049d037e88821c02f800050e0802c41060c548230177ae4000410fa1c005c043e04000a0801f0d0da43080360817b670000e4804e9f87480056081d8390001dc801e08000e5080068501dbc1002808000b5021e10801a7f17c400120f7978001c080149902472080964ead7c001e398988000e7249b40054080006b03b03c8004080003b0800223071005006e025270004e08019a3005104801e,
  0x84f13f00006c800c26f67c001a0809a4f0006e080168f535c007e4356d8018219138400360800c890e3ee8800408de4000062856fc0054631d64006008006113ccb7c802408002ef08007e100669d005a08001c1093a50801e08015110019bc801e0800737001ed8801e9e7024003c08001fd012c0c81e8680cb40172080154100e2508026080804001c08e138f000024807e0255f0008a42492c000601cdd000ba0805b2b000444805a08002a10150488008080029300765880a80d6da80058080d48900067880360809151003aec80500800bf50072ac811a117238010c34d04001160801db70334dc8028080082300f744802008076b500e05c807040f73401200802983000714800208004690736a0808a080c3ad0055ac802e08054fd02f01080fc08001f300ceb881ca2abc240010080487900f6e482c0269e340036080015b5e1968801e7dd6f4002e7fc5c00024,
  0x800bfb0023ac83020349d0010008117710000f080722dda64032001b05c009008038cf00065c8036470f80001c0822069000168800c087d59300015080b40809ce9004428806201a0540028082a1fd00012c802603255801320804813008f14805e0801d7b06c3d880180e68080008064078001ca119f0003607ceb4006636121800260800cf700e57c805209040800060805713003444800e08075a7003680801202cec4006408009f789e41c80aa36764003fc080006d0f8c08802408000a354d400800a107514001e080333500c9308060ae4410003c08001cd0709f880b40525f0004447b768039608001a305585c800455fd94003c071dfc000608002412fe590800e92c29c00066afd3800400816b9b0009188012080895700024c80120802629042ea0801e0c420c0066080a0ab007338803c100002b08e3e0801401fcb80046,
  0x80ded10022a0802a080760f0003c4804025200c000208024670021e88070080006d4b22088006abf2040024267c9c0042080055702643080a208021e50011ac804806d98c000605db100002025bdc0006080037705daa0802e080022d03bea4806208103a3001780800a08008590103bc804e08012cd002df0801e08013ff04617c8072da88f0006c24ae48000608018d70045b480500eaebc009a106e780002c21cdc042003569c01d402571400340800b6500f384800cac4db4003c080109102c70c801a08002dd013760802808219e3000630801e0832d550000e480320802231008870800406b38800c6080d0bd00030c802004a41c002e08001af01f140804a0f20cc002a08003cb26c768802e0801e010798248048080445100dd34801e7bea9000780801c4b007a4080020b5db4005a080015d0f5128815c086929f0001f080280800313027f00801e080380b00162c8048,
  0x801ba70111a880200803eb901a8d8805e071244002c0508f4002808002952b6f2c80143720a400660803ad50106d08034268c68001a08038d700b01480102cf3f40012080058f066cf080120eed04000c08013ed002b1480560800c771b0358854a0803c43057e4c80a808003a90ca29c80020801afb02b600803a6760ec0068277bdc00420800f175ecb588036080001f082f84810c08042c5002ab4804803953401520802e6f001280804608002bd99b34c80440847f6500015480280800c73081aec8012080074b030eb8805c080006d080013755b041005a08f271d000014800c0b0fe4004210f2b0000a163dc4003c682674001a206c9000280800745055da0803c0227e8009e021d0c0186251fe002dc080d39700038882040801127008de080fa04a3940072081064300037880180800653d57d28803e080034700cb5c8022864b2800600ee908004e50d9fc000e,
  0x277f0001608322ed0000fc801e0da748001207323c003c3c80dc002408a9cc300006c806020acfc001a0807861000230808a080163d004a3c80b8089a07f0000548060080a44d004aac80200f70e4004608001b1080051500cc6100e40daec800de08004c7333c54822e080048b005b8082ca12540c0188080de3b0003bc816603e310000201accc005408004eb00dce480060805880024126fb0002a0802c8100320c80300801f4b001004801810267c00100800af367023c806e08012290ee93080180800821011e00803c08000a3080059f018d7900044b9480001a0801da7000a5480400362c4002005efc40046080006508000b504ec01002603461c002441400400062c31200070080090508208080420800fd300a3a481dccc73e401b6080b435000d18808208009a900270c8330080652100356480140805f77001f0c8018080246b0200148030213694000408003cb0134f48036,
  0x800a975e45d4805a0804c57005a78800c0802abb00e46080480cc5d000181b47a0001e1d92d4005a0800f17009f30802408000711fc4e8805037841800b8080103f001d28810a080020b00cfd480f608003d106cae8807c08000e508005ab017fa10374080d50d00044883ee147c0c00061d079000483c39c000b658c45c002e118fc80002080690100b0bc801e0800641004378804204425400161812a8000e01c1b400760818251000d80802a886a4c0042055b180014723f80002a08000fb08c7f4803408007eb021d14800e240728005a38c68c00420802275001870806008000ad014a508064080470f0005288044080009501e3e0809a6d05fc00980800115c0ca6c86de0e48c00186080c03100031480060829bcd000bd88006087c6090000a48028080c22f009b34801208000590e0d188044080024101c8e0801c08e5db1000048809c080122b001530806e831ba40012,
  0x84ff8500003c8026080926b000968802208008bf2d1f748020081cac001003ba24003208017a51b1ed080b208121db00108c80204afbb4036a0829a710004c8800608534d300003c802c7c3b2c007e080070979ce0884680801bd9002338809a085f5150000fc80b40800cb500423c8080080563f00166c80040800c9103b4b4800e058b580028175cf800240912a05000030804e026e5c004269a170002a080452b015a2c80020801e2b011618802a0805c8900028c809c0801ec1001aa4801801a92400100c59f4006e08021fb01784080840808d9b0012c8801608237c500059480ba049ea801ce08007c3003c248026080172302297080840834ea700005880fc080134f0a7830813008000b501f650821208019cf00182c818603892000106f9a800128942b90015408023ef008958805c080044f011b10803408021af0022f880140439c0001208121d50002ec802ad6aae8002208021f5004fd4800c,
  0x8001670d7d48801e08011c5066f6c8086a365800018080065301fcf08052080277f0e1474801e9172b000020c22c750000048034080062f25fca4804408087590005d480642d912c001e05f38800e407fad005360d91ec002e0800b030f78788044025960006007b9a00010080183711b98080449d1fa80018081b077000088817207ba74001a0803f670388d0804208ea5c00f4081a2c900017480020800dab6bd640800c03885800060802beb00106c80222922a800320800ac100fcd480fa08000f13f1080806008000490a1c408050193760001e9726dc001008006a3019d1c802c080007f4fbd0480820819aef001278803204d32c007c0f195c069c08003c701137c802408b86c0008081604002e02f52000780801af302faf0800808004cf004ca0801e030d34001604aef800147f17d000180800bdd001ee08064080010f0229c8802a,
  0x44318009008080cb0037b8801205a094003a0806a7b0098d08002124214000a0809f91000b288060098ed9d00001880920effe400d80804c99000884830c080006b0800293064f65023403d46c000a080044f00acb0801808000b32b87808042083490100006c8092080089b006b0881441270d0001208852fd00002c808215de780038a0b958000a0869949000024802a0803ba701473080da33e4a4001601fb3000080360a000460817b0f001adc801a08d9ef1000020803a080011902fa24805a08016751ab8a88006645a5c002a0808477000618801e0dcd34000822d734008808c63dd0000248038080024b009fc48306080007102c840818a54e964012893149c005e10c92003e008000c7611b60800408006ad0027a8804e2e6b24004e08004a912c5a080320800623008b24803608003290952f0804c01f9c80002080a4ed000ae4803038e0dc00160803fcd005aa88030,
  0x120918002c0802b6f052180801008140170017a0800e085cc09000134800480ecd400247acf64000c0801c27068a9c804e0807219002640802c080163300135880124dfd8c00c6110c0800ba04660c02a40801a2f01ca3480080800e8f02228c80ea041788003c08001df10a2a0800a080acbd009a14803c0eb14c002a0621c001bc086478012e080118d00768480a80801529003c74804008056ff0017dc805608016690878b08084080074f002eb8800c08004ff002f90803408009251a88d88072152a3c00480808bbb005604807891010402120fece0032e0800329bd69e480cc11913c007a85dd880070080269f00d1b88038080214f0097a880280891d800a423f510007e71798c00b808005a7075f9c801e359598014606b84c0006099731b000010800402d13800420801c4b02099480320cdd60003008025ab000880801c08000b30fd6388050,
  0x5fbf800c608053db03371483660470a0006e10765c004c0800d3d56ef5c81b806094c002e08064430002a081ee0800f670c2d74809609133d50000388022110a840014059a3400120800eed0ef2188040082b375000288801408009d9004ae0804e039dcc0034080151f000c9c803c080045d0a5684824202ede00012b8fbdc0028080059900dee4801e12c2d0000208014e3001334801208011470020f8804003fdf80018080007f080044f01dfb9004a39b39c007608018c720de88842208018eb0040ac800a066b400038080230b005ef0803c080078d0724d8803abcfeec00300801a0505795480320815ec5002c60804e404aa4004608689090001f880601839a8000e0801b41003e9c80900803cf701127c80820800f25040c08817422de50030209a72cf00001c803a0808aa30004c8806c0807e2b0119408020080022d080078b0087810012023e9c00e80800d85002d9c804408010693749848496,
  0x19d80058008002a14594808018080c739003ff0800808004bd0124408010036120008609cc4400060804a23000fb880401451e8002a2f6f4c00542cc88c001e08000c1012e108036057834007a2d7610000a87746400800a24c4019854efd40022080011970b0a88012da955c004e05a52801d01e0ea80030043ec80016080015b00f174801e1800013733140c00e080055100300480460813967000498803e080a58b0001cc819e0801f4b00142083ba04777400d2d72a48004059c4a80056080c51d0002ec80048c0574004e338bc8001448f1700028080fef300348080205894c0000a27552c001454135400160803497009e28810208004c7005d548006081b4b7000af88060083f5450003d880420800b6f0ba8c480124f04a000ce2ded3401fc2398740002081b9470003c88010081d1bb0010688018,
  0x27253c00100809df1008ebc803e0825211000bc0800a08001510a8d4483f81485c4019c28152c000e0d9b680028a860780116082c93b00088c803a08003053d2d68806c08045130019e0800e081093300014c804e1e156800540a1e4000100800e5d0014a0808c01c0e800d004ba3800ea0805387028ca4812836f544002a0a64f0000408002c51ef9488008025028002e080068328737c8014227a64008e080035f0052f88072080006503a6d4815e0800bdd0365f882ac0800137019f40800681ab2c00240800f0b00328c809a044f8800080c4c180012080296900a67c80d225f3a001685207b0002808002e72d7bc08048083d88500009080240809fc70005e8800e080644f00ce9c804c0800685007cbc800c035cdc00360801e2f04fb908032d72504013008008cb1c0b8480420803277087678802c0801f75143d1080a01024500020028e100048,
  0x85ac000120801eef004cc480040812af90030b4800c08038e300fbdc807e080009d08000b3068101003e410cd4000a06f210006208a1240022080094d3d48c8804e080008308002ab0347dd00202bf964004c080319103e4cc806c6027e4002a01b558000208003d108003fb00659d00344ebe2c00069de9f000480800281015e40804e5fcea400720801127006e408060287580006e0800101010964803408017bf00e814874408075b900042c80920567500024019d7800221b915c00ae08004ff0800829003829001208000f1a80bc48036080388f0152b8804408007796be1b080700804c67002430801808018350a4e80800c0802345087ac880200800a3d6b5a38801c08005db045510801408035bd049a9880784ad968007c080123707ce60801408086630085288054081285d0003b080e808019a90efc40808c0800f293ad068803a080028107bd8c800e0219e80010568188004a8a6a34003c080a60d0008bc8048,
  0x801b650069e480020800e17008f2081da095adc003a5388a8002a080015d0af9d48012080014b034500803c746538001a90091400101f797c0006080181d000ca880aa508e1c00580800c950024e4801e0b99b800140359c0001e080030508af7c801007e3e4003227f5000054080188508354880040805d67006cf080560803d0d00cc14800a1055d0003e03956c005a08ab4030000a0807008005fb00c4808014562b280016080586d00d3d480380804fd9007954866c076ab402b2087580002208045770007d4807208777ad0000a8800c0800823019a4080080801a89000d108034080074f0a34e880440843bf50001c0804c0800b11194bf88018080027700661880120808f45002544807a080009508001af02f56100100d3440002a08095210092f48050080016708001a50c3d0d005408066b90156ac801008002659016a4802a080521f000450802a01c95c0008080132d1abbf480b223c6e80014,
  0x8064a301be78808408026d50009b08028080210d003660808cd131e8002a280f0c00340805921000d748036080406705d7e0808613f94c004e13aee8005808002ef05e788800c0811aaf0002d0801208004a300a344803c080478900726c80020800059080023905de31001608a014d00008480060800709003b58806608bea8300003c801e0805c09004fb081d60272a404ae08004cf03ccd8806608004552d37148008080842300478c8042c4d6980184080076105d42080f20801df90149fc80101a3ed400da2a15f800e8ccb0280030082b1230002b8800608001fd1495d4800808011271ea5bc801c61f56c00120c04800002083f7ab00006480b87875cc001e0803631003630800608008210079a48044346f9c0018659504000c080028d005c54801808114dd000364807201f2e002140803e6300e9b8840a080291100e08c816e0802c8109f0e8806408003a90b0d00801e08650a70000248008080177700bce48088,
  0x802fcf01d8d480140b1dfc000408003350aea5c80020ac438003621cfec00d20800f470ca3a8801008368630001388060084831700016880bc080082700cd1080480800ed501db0080460800b11012444805a0800851008ac0805403eb38002407ca100044d7c318000a0a1d8e500000c80380800e090027a480284535ac013a08004c13a4f008268045bd000ba19f44c00d208001d30e5c6880ae07854c0030080065300903c801a080023b00f8f8804608a722500002480242fb0a400f80803571009d7c803c081b0b300077c804e08009430208f0832808003df17b500801e08011ab01887c80020805363003340803008001610174a080401f98600026094714003a23aea00060026e200068067a300090080d7d1003470808e082112500062480c80f61c4034803b4bc00a608000b5552558800c1bafb0005603775c00d6080990d003e28808c4a3aa00114,
  0x12e5fc004c08025190243b4800c08055c9014a3c8036c766c8006c22d6400024089475900001880380801b6b1067a88030046d380024080a5fb0061a080161b6c3c001812efac011402e464029c10159c00180800419126ff48082080353b00ab3080246274f8001e080032b015b04807408027c50011fc80360800d8500cdd884d40800e5d005950808814c3a0004808004e1005bb0808c79bce8004e080026b0418ac803a10e108001a039964002e063df80044692150002a096ad25000014805208ab58007809da65b000018802604db0c001c08001c10217d48042080277f04d6a0805008001af03b2008004080556f0021a880a40835ecf0004f080960802c870026cc816811da340028080245f008db4805a209910002a02bf14020606a2b0049c08001c120062880200286580010083b0d500052880301a2d88005408000d302aed08042,
  0x8001cf49b930801e0c896400144ac68c005402aadc00240a1e1c0010080074b0bd5c48012080033b45889880060847f5f00009c804a0249b8007c08000890f83a081f4080017f065638813e08010792925ac80040f93fc000604684800d4080496d0177408132ae1b64053e08007eb00aaa0801808000e5080011b026131005008597830000d0807808821750000e080060f64b4004008035650533dc801e0239b8001212803400924f7ed000160806ee900021c802a1613100014123688000c081a9c9000430810c08026150012d8804e08e0b9300003c8032080089f017b88801c0800d55002a00802001d74000e808030d1000570808408040450460088096080207d08769c80720802327001038802c08003a100b78080060b7efcd000004800a080023b00cd208068080ee21000b30802a03c10c001e080028d02c30080880710700152151f5403f612a3a0003008083530037008066,
  0x871c80024080002bc29fd0804401ca78026810c8d800b004c2c800403681d8003c0716a001a01df02000d001d940003208006c508b034800a08001eb0731e880200807dad0018f880820804d8100d6bc80ea0c609001b824c2c0006a0800cb902625c80623074f801200800c417d17e8806408007c90050a080fcba8b380044053f2002e208030bf000fec801649cf500008202d2000364a182c000a1b8760012c080090702c1a880084c46180058080013303cb88803e086c0f100017c803425c5e4007e020ce8002c0801ec7006eb0801c304878000e0803b8100827c80100806bbd01a1e48036080047fc8e8f080060800119046f1480c2bfc4a001d402940800ca05e97400120800943208380806e0810f730026a487c633c1c8003c08000b508003d701dd61000210e50c00060a15900018099d600028,
  0x8000bf1971ac800c04853c0010098f4c0006027c480056978394002804d72400080800bdd035bac806a08017cb001a888030080010f4e169880020841db500011c807808012792aad2480dc04ee3400a865d1a40102080ba79000f78831e9bc154007a080467900fd48800c705a10002a080df8700281c80181ad14c001608001d36414008020c0284000be080003b057a2c802a0421b000140802fab000c8880180800943002b18805e080120d001ecc80bc0c25c400120a2c4001740681c80054019c90001cbcd7f800200801ddb004138832e080093504533c8024083c1ab000054800e092c1d500003880040800eb10207f0804e08cd94f00003c808a080017f0117c0821e03783400a8080174100514c80ac080010f074874805c44887c0028039e6401980810d63000474803e08050e30087b88006c10c0c00360800ac1c243108034080928d0117488018,
  0x1ed68000e342bbc003a34bb880032080746b0011e48064080e7910004ec80180c66b4003c08976c00d22a4ec00012ac59b400261ca6b0001e08171430005b48018080733d001d5c803c080048b344e9c803c42094c01a8080021d84f2dc82c008412f10001348250685dac00260801021001df8800a049cbc003202a5c00136080d559001c14828a08003130091c080ba080284900392c800a08020ff09c28880368b88c4000608000a308002590426c100500800cb30059e0802aaa53ac002208a8e8002c08091db00025080040826d2f0000d880300800737023d4880440800ab50fbe4080480801a7b000d70801e0805a2f0002e4801c02829c0014082ef0f000a7c849c0b231400748a87740022080341b0396308020147fd0003c080b46b000fc8802808000df0133f880620811e4b00458c8060080204d002cbc80641215fc03662c007000380800dd30042e080d2,
  0x821475000f9c801405e24c00062744f80034080273703b16081f208004fd02b05c8282080cf61000408815e12989c0010022a7c000e10c00000300810d23000be081600a3e6000d408016070019d882689fb98800360800257017eec801ea8d14000440a6ac8005208bf2c004a034c00003c08025cd004eb880d80dae2800060822a530005b480460c60c0008c080402500f898800c466670001620b68c00380abcac02440209f400480811cb90002dc8008038cd40058080ab89000774801a08026ad07c43880ba0805e45005f3c801c0ac2cc000612e310003c02c2c801e8080b1a9004568806a047c7c00540805e730043d4802a42a4e8004e6b34b400c808012b93f02fc801e0ed79004c0c6c390000604629c0012080009708002230fa081003808b141b000070800c724c78002807d1180030,
  0x58f1bc011e080061f230bb081520803ebd003e54800c1305ac004c0802275010d4c8368c965b4000610f06001aa13009400be0828d2d0005108036020244006608001b7080028303dba900a808002f92a034880020ec0cc00120801ac90026e08028080015d0769b0800650a6e40050081f145000a7c806a08022310013b0805a40d5440018080011503f32480420314e8001e08207df0001a480de08001850800191057931009234aad4002a08003cb0926a8806c08000830563e081aa0418b4005a08016b5000fe882764b375400280803259085074804a080006b0800185022af9022008010af000e28803c7b2c10004408012d10070a880040800de5001440802c08bbb800a018d81800cc0802cff001350806008000e5093450824e08001f301cc0480ac080036d079e3c803254b70800dc08002f535a0c0800e08005a702f17c80280800b510024e48044080018501fda480d80800e09004784800408001c909c51c800c,
  0x2a0484000a080015d3d4700802a08249fb00078c806235ff08011808189bf0000a88014080823100cfb081320798d400960800e9b00c4008018080e3ff0001f0810e080017505677c815608017c90009f88018080c6dd003a288060080010710b998801e32e67c006a080136700bce88030080757700aea8802a08093190085d4801e05cb98000c080602f000c008012080095f899c3480120828133000408805c080244d004100803a04f644000c100004fd969bc80ea0812d870002a08212080a70f00b41c83940800359c163bc80962e21380014024400000c08043c70023188064080170900a1a080060803ee1000c8480b60800335014488801c089b4a9000030803c0822c5b000558800e06cefc00820801ca50029e880ce0834ac00660802911019af0800c249b48001c121ce0001ecd3764005a0bd510000c080268f0311e880e6074da400461ebac0006c0800dff02410880e615331c00a8,
  0x88b18003617fae4006e0801d2100148080820800859053a9c80201c703c0084080002f080010f66002d01ec02714c0004080028d01329c8054079884006e05fef0002e26e5cc005a7947c00056112e4c021a443ee0006215edd4027a0802abb03f3d8812643a55c005a47eb480024080181d0077a0806c4591c8005c080008b02695080183d7c20002e0801bd10369cc80260802051065db880166c5c1c001a0266d8000a080017b080021d0627b5003e0803a6d055aa8811a22d6e4029e08007272ceb1880aa0805cc30051d48030080102b0d664c80120801741002e40804608ccce900003c825a080a34900d100813e08006fb009d6c80be080be250071e88044080046900518080ca05b1940084093827700000c806606e688003c05292000c8083d0010000708006080009708002331bc57500160800905539a48806c080002f5514008138899f7002f00800b23001610804e,
  0x4e7b40002245e7840036080037301209080180800751009720800c08b7193000048801e0800655034974801276c9c80012c788dc00020801ce103b0c0802e080079d1c505481ee0801f7500392881ae083be0d00027c802a08003594291c8806c08001b1014d00801e11ed64001eb54bc800240803e2901404080189af23000200803fe90005b0808a01dadc004e205ee000d2080109d1c370c80cc0800d3f00112c81e006e95400940800de50a5204800c0800c31005e14800815f65c00100803517002064803c02f484002406f5ac007808016d3010c44815805e33c00d802093c002e080097104af8880720800047270f848006aaa61800541fa2b0001e081a593000144806208df59b00001080520804b1f0124a4804a082eb31000268802a280d5c00460801e2f004b788012080137b080ab48078477f54003602b5d80030080002508001cf2e4e3901ec0801c8b0034e0800c,
  0x1bd24004008612c700011480ba0809e870001c88042147a440048171bc4005a8b8cc00026080011908001cd017d7d007008021c7005274800850b5a4003a01bc90004a1b2c9c0012080018500b4c880ac269a00009c0805380006080229f03657c807e0802395026ac0800808005cf02317080160302640032080166f007ee0809a359934009c08019310020948066080dd150055088044080135d003f20802a08000f142f8e480d20800f5b1f16f882220802f050475ac834e0bcb48002ec21654006c0502ec0066080251300ade8807adaeda4007e0805d3d00041880f080baf800cc08001250420a0800c20ff68000a084151f00005480a80800b99447624802a08016ed0052b0806c0d2768000808031f7005078805205f70c0012080032b482e20800c08030ef000df8806e0804b4300106481240820a3b0010bc80368598d80036080197900261c801e116eb00008,
  0x5a5e4000c0815ddf000a248010080009d091c4480500800d79630cf480580802bfd0404c480ea0e68c800d80800ae70069d8800e024dac002417b4e4000c0806557000a3c80360816997002600801802a130002a0af67c006c080027701ef2c82ee08007bb002a9883ca1ded6400ba39ad40002408006d900d818801e08001cf0821f480180803aeb0012cc80141c48fc008a08001851c20d0800c0805b3d00275880220803e11000ef48014080085d0b698c801801fb8c005a082f76d000098801c0800359839cd0803207810401c01a3f1c001404bb7400280804d6b00a644803c0a025400fc08009ebd4edc4800208087470011e0803a0e066400b40802443003444836e0801e01184ca88052080a98700477c804a080078d0056308006092b4a90000148012080066501e04080400395400050080888500142081b00800c070064c0833c4b6f080030080ec7b004a38802201ee340014,
  0x540114001208008c300d96880380800fbb0010a8828e080033541518c803c08104cb00417481420800c11001d108168022ec000140452680016085d709000144801a47fcf8002a08b764d0000148016080c6130075d880380801e89000ad8805203b22c00020bb0a0001e1bb6440016080e1ad004398806c0705600084083111d00004880121488fc001a08b9e3f00008081322343a4002e6edfc00180643a4003841a6ad800b02ebb980066098b0d100001c800656f98000180800b7b00abd0802a3f1b340060080c0f100664480180c0b863000004806c1189e4006652c13800061b61c4001204d0680016082bb1d0001a4801e01b5d0009e0c63e0100000480ca4a7900018608657470000b4802c08002873310cc8090ab7894001e0810321005840804008007270351c0803c0294a8006008000c5a0639880020dfbec0048,
  0x804969005cf880ac08c1f000960aa3c402281763dc001a08001df08003a900f6e100a20876c4003015214c0018190a24003c08003c7005194804e08002cf08002dd005a690010ac0458008c780bc000220800287080061700686501ce085a58900012080b4080025f615798842008027e300cfa88086022ebc0018080081502da4c800a080613901bf78800e872a7c0006501ec0005402dd88004216ca14002a161fc0005802db70002a0800e2f0055148012080016700ffa88096080631d000324805c08002a500ee84804e45bdc8011e082b8830004bc801408017cb1555b480120803fad00aab0805a0807d530062b480160800a1300fb70800e080b8a500014c80280ae1a4008c0bf4ec000a08003a9076e7880500bd898008808007db0f574880b408007d336918080140800eb9081c5880ae080202916559c80520801a5106a0688488d1cf68002a08129af000ea480120854b3f000050800a,
  0x3a428000c080022d009d80802621aa9c0004080134f024864806613746000f6087bb3f00003c803c0825b0500021c837a08000c708001190275d9019c080275f06db3082780800b577851a0803a08002f9332c4c805a09f61b3000018800c08008a5002d608018086e44f000030804a0213940012080068300e03880720220f4009a08001370163e0803c080003b04306880d208054df00d7c4800c0813b8f00012c800201cdf8000c08039830054d0808a18306400787a95ac004208003f100ed6881aa080026909333481b6080635f0053688010029c88000c08004bd025e908036080051b93969c80301b147c0008769f6c001c08057d101b6b480420802f050a621880cc022260001e08000a3080048b05976d008c08021b500364482c80800aab1212cc806c080fb930029ac804a08088ed002330802a080062300dff48024bb1e94002830942c02a0082f29f00008480021d1ca0001c0800bcf012798806608000a30ce79c801a,
  0x8000350f14b880601b8028001e1cdbbc000e080732b00e3f08022ad18ac0140080c97900020c827c080234501fc2480d201c490001c01a9880024242010000c080071f3ca8488012080215b00885c807e185b38007408007d3073190803a080b281000dbc804a78e6f8002e082b840084080103f0051cc8078081449100119480180d0bcc001808012710182ac805c08003c70c7dbc80400800d1f66e634804adba70800400802f4b016f98802a080024b181d648006080006b0431e880a408005278c62008036a7219c05562a4de8005408712a30000c0800609c29400140800edb008c84811204372800364e9cb400c60c5670002a08001f70800293017065003008016d9023d0c802608e1b00084081c2250006b8806c027a90003608000c104cbf48060080a2910043dc80720802875004d0080de080107b1a2d44805a081642f000530801001ac70005c5989480010,
  0x80346301f68c801412a51c00100ee10400b03145940030080490d01c15480460812ccb000ab08104080020900e4f880240801f4900a9c08018080438b000bf0804e6cde14016c0800bcf4d08bc802c08000ad05270c841a2e285000220807f430024fc80126ae438000e4d854400041968e4005a08009a90053d0801a0512e400b80800529002b4480b66ee4c002ac080239502fc98812c0ac55000640800a9718c31880145d1c60000a7ef9fc004e0802a01002370802a0801db7009d2c801208001c108001cf021919003211813c0058a1958c001e08008ad1ca0e880e603ae1c02340c1504002e03211800300804b430151c880182c2668008408107b700018080680801f8500c77080540811b670021b881e60800871015674809a08002f500d3f8800c2d73b000123f00cc001e074550006c4ff128009e08032b301cea4815608004fd00d7f08004,
  0x828fb50003c08044080cc1d003c58801825b8f800160801bd9156ec48014099574007e5354f800ee5a09840056036550000a089167b00011480d2031cf80024080009709777080025c48fc0030031894000c094b2c004852928c00cc13c36403700add24037e08010693db0908258080003b08001f70fdf81001208735cb0000b4801e063f60002008240d90008e0802a08059750025b480644ec51c0038080377f079144801e080009708bee8801e0805347001004801e67e760004008004810412e0802c0629d80072080150b1b7724806008058970005cc801e6f7538004208bb34001c0801b2f030114801201f8d8009e01dd8c034008003fda72344806808110d7001bd4809a0465a8000208013ff00114480224fe300001a0ce20c00460b9dc00104080e36300020880e808000351b847880ba08180730009e482dc066b34000c,
  0x8002090661808030081e1cd0010208030080011b87c6c0800c01a6b800320609a4009408003d7381954806c03bbd4013808001df0bda7481b20406d006040800089080015b1178b9001a156b0c0094080091d14c6f480181be3f400a208022a3061938804a080294701f74480480811d83001bbc805e0801ad5154c38802c071860003601b214000a080062f0161a080080800e3b018970800a08007c3afdcdc804a0a24d8002e66c7a4003208006790033b88022080181300afd4802408022f70093e4804e3f9b40001a1046fc002208020e301a718806e0800f1700997480365e708000248997b800780809e810038a8803408003e500f1e08050229840002208893b70000848062083668f00008880240825e490009508088080195b000ba0819e0fae84003c080080f0175bc800e520cd0060a080503f004584801a0abcbfd0000088030083634d0000f88034080084183880080120992a1300000c804e,
  0x80245f002618803c06071000180803f3b003260801052c20000480b4e10000e07388c005406952400064883e000f408045e300058881740807e55009ab080963cf8340518080263b00acdc802408008ad04aac48046d8ca200002080095f0080bc803c0724f400100800277009804801a2cf7b000461000043a7abdc80ae08001190357d8810a082a6c00469e7648002c0802af1002470806612d52c001e0800d2d00278880520805fe30009fc80380226340186080dee300026880280804339006a08802a0800ce500d32c80080800b6fa6fa24802808026b300138c80180800ed52271b48110277f6c051c08006537f2cc480066396500028080e0b7000ae080180806f7d0006308008085ced50000a0802808035d50004b0802a08043bd01704c80320805a6700a688802a47832400048d6ccc004a04b0e800a808013bb00935880a86454280052080183702ced48072,
  0x8000532b67a0803c0804207000a088042080010d22d964802c080a1ab00061c806608001c100d480806c01e4a8006408001cd029520801a798b2c0096080057712bc8080ba0e9b9c008e085eab3000030804801d8e001ee45c494002a0800d2b005870810e0801a1719cc9c82140800eb1001a9480140800de50ac4ec800608369c1000718801e0938bdb00001c800408016bd068f64807e08020c501ea08801e087315d00006c810e0d2ba00006120c9c00120800655133410802a0800d2d003fcc801408011630200248076081ae27000138800c01a790004ed53fb4003c3114e400bc081437d0037dc82c808462401ec0803c7100327c8284903bbc000a08004c70076e0804a080293f000c04807808065ff000d04809c02692c000c085738f00008c80120800b2924e308804c080006d0659d081208ddf50004e9c1fbc00125f23b0004a08038210127cc802a16d8a8001203727c007e,
  0x8001bb4245848020069d04001e0808d91000d3080f608050770008fc8016115e4800263885c400120814719002c08805203fffc008a2a6510011c21f66800de534ed40132080004f070508830669b524000a0800139080015d09484900140a4cc8f000010805e252a2c00181d648401e2520340009c0801ba711ad7880760e05d400202c176c001c080307900215480240675e40050080647500124c804c0b2d7c002a080139f09a710802a08016eb00a674801e64d6400030080bd67002a60804e01c9bc00140800557062c14801208009f7004aa880100769980014080118d0e3b908010144ab0003608029690185ac813e1226e8036e03a71400e8080008b082a3481e208acb800300805323004ce8817a025fe400be080042714a9d8801208230bf00024c801a0258d0001e08000e901b10480280800f53017454803608629b1000228803c,
  0x1f9028016885365800160802c2f0077348012080148d00241880ea0564fc001e080065b00b68880720801da50019ec8014655c94004008011fb26f4b4801a080260f01a9a880520800ae50030848020080036d0cc9ec801c080011bb9c4cc81ec08000df080051701e63d02c6084402300008881c0086a87700016880c20cfb2c000a7aa0c000260801cb702f71c8016080010108005cf010129005008091850001d880229b81ac000203aca0004608000fb080012504c98d0018188f64009008028ed0015fc8068080a0010045bc804eab65f800480800be12034f880463d6f2c01beac75000060087e82300004080ae0800bb7004e8c814298d1e00260d19c60008208001a501770c8056080a3a90002f08024084654d000488800408004ff00b520826a08000fb14ebcc806208063c50041c8817e139c2c0014080059300fbb4802a01baf00064080044f76f698801a01d204003a080a793001ce0804208041f900152480a8,
  0x80035f00a3688060080da77002778800e1553fc008a08013af1d7e788070037f380012102b4c00543fc684036613f2600018bc98b0000208000e501becc806408006ad00648c80440801253021454800c0bb9f4001c0802b4b0027cc804a01f41800a80805c510002a8826298d384041446a30400080c5e783000004801008000530800139134fdd001831e09c005608028f7008bd0803633637400120800259083860801e1d2d9c004e08022b700bb18809c080bb4b000fb0802249178400726c8718000615a7dc004a0673d8010c0808159001ef08036080009501afdc801a080019102f71080e4019cd80034080004f0b8920808008007ed03e0e086540800acf07b128802812f2e8001822f3c8004409156ab000050801629907c000608474bb000048806847f9a8001e11890c004809fb540022080ebed00010880f2080030506d9fc8096,
  0x802c1700198480e8080061701fc5c800c080bd5f000234801a04081000180715a000122d079400f41e52ec01221ba870017808005d102ec2081c4b24e7800a00806fd3007ed880f80f3958019c1b8fd00062033f2c0154080052700783c807808018eb00639c80660807ef7007ab8801e080358f00cc0c80201cd7040022076c3800920800923b9a764802421972400161b2fd000240800565010db8800eb6311c0030080011b5fb5f48004080069d036e4c8026580738000a1d84dc0060089f4c00c2080038b014380801e03878c036408002ab00b96483c20281f800120800a9f1f8efc807608436f1000378802008062d70011a88016083d87d00009c806202555800a8080041b012038802a021b74002208000a7063b70803c080316d000498801408000b57f4ad08004080034703172880060be3ec0012080029302f088803e0807f8d0008e4803a,
  0x800269009910806603c134042c0805d19001cf483c60802507028ae08016278f94000e158d88007c08005152ff6a0800c6387d80030053028006e08001a3080020900fe850048080236b01c99480a83c2bcc000ad4ae28000c0800481048a808008080050b002dd080220831bc10002c4801208006b900fca88002444c7c004608033d30006488042083ceef0001bc80780802a970203f4803220122000824053540018080fa5b00039c80124da198003611ed1c003c21e25c00780814395001fd480260d16a801540cd680003c080008b020e98812e0b2dfc054067a18c000401f53c000c080254f003a14807e02b110002c0801511000fe880422695e40012080033d4aac708150080d0130003b0813623664c004e0fa4e8002008d758003a0802ea3001e248026ba1cd80022690e9400ae0801bef00fd688060282678000e,
  0x8001df01ce58805a1f7cb400a80801e8f003a3c8024080074b0062ec802e080005906b0d080b40801741002328822a080079d6ba69482f234c710000c0810979000e888008031388005e08195a1000c848012627f780090080933b002d48806008062ad0213188072023d3c006e0a94a800360805921005cd480341ceef400320806745000f50809a680064003c0800053080008b143e8d0096860bf8000e080df13001cc480520802ecd0047b8805408017e9003bd0803c08103a3003b58803824f0b8004e080b609000404800408018670027b4801a1c585000f436d278001e0206940012086d6c1000078803202c4ac005a080127d1ad1f08030029b900048080006d080015106f401002208031430307bc802c10a7dc00480800b3f010fcc801e517408001c0800409014b20802a0b007c00cc080743f00153c802c082e253000704800406aadc001e39967800845cd6f00080,
  0x81acc8003203b08c00460411480032080049301733c805e94ee2800922cf234007e3f2ff80054b008d0000c0805419021ae880f0468cc8003008417ef000148804c0739e0003208002ab00598c8120037f0c00d20878e390000888058568d5800082a719800885834e800560835021000064803a46cb18001e0801dd7000bc4813812a50c02e8081991300072c807e080094d006810814a02709c01da08010b100e298802c0800e5d02d0d0807e080b32700133c801804bb5c009c0ee93c00a8811b94004c4a5ddc0092081c3ed000160802808013af05e4108018080041914586080064eed8400420fba900048417b4000560804d9b00211c800c0dac8c005408098c90028cc802e0cefb800860ead64000602b52001fe5571d4021a0800bb708e110802c080026b03312880240800ad90196d0800c,
  0x3ceb000cc11094800b8080013d091728800608005cb140fac801a0802b13039f08803c080156b00181080760801a170009fc800c08529a300003c80cc0969d41000024838c0801163408a7c829201d178004a0e0f6c00583c73ec002405e1f400142152240070080353300099c803201afe00070080030500954080321df53c0016143f10004a0800043080004f588675001e080b6ed000ca0802e68a7ec00f801f9cc00c40809da90006b4806827eb6c00160500100032080876b0033bc8036ac21c0001e08005810189dc8070080015d078e4c8036080c3d300187881d4080004738aa5081ce0804ed1000324817a08009c704a70080080800fef005d70808a8dbb94001e5c302001ba080261503b8bc81e03566640008081d413000a0c802a08000ad053e58802a04c79c002a4e9b600018080c5510005b080040800a493fb3e88014394700003c08078fb004be88010,
  0x8018e501001c802805f2d4003c5f5a4c007808003d70053f4801e841dd0001208001cd080022d008275000604f8600024080079d0043c88030080169f012498801e08023630c3f5480240aa513b00000c80c84b25ac000408031ff001014801e08000a7032520810e0408cc0164c0a0c401360800e2706d59080380819b250000e0801c261738000208003b9008054802e09da58000c0801edd01b0f0800808000ad080025f099521001c0800463004158806e08e99c02fe080a5530001b0803643512c00f0036f3c002008174fb00017c8012082b0730000e080360819c81000cec803a024180004a082c1dd00011c80e2080099b491e98806608006d90d8b348042080127d00dab8800e0803e2f002a7c814a0d640802040801ee300ade080e801d5b000120803bcb046254808c08d91f9000034809a080064900996080300800047252d80808c080618b01da8880e408002570111a080180800dab0f0e5080a84786a00078,
  0x80077902eb8480023d22c80004204ed0003c08045490101e8801e081bb3b000ef480120800a67009c48806608011a1495d148012bf3b98005a072144007a080cbd5003820809a080015109249c800c080023923ff6484aa07650000260804c0d00499c800a080244d000ba0807817bef00486080036d03080480020368e0001e03f0740028080387d00051c802022a6bc00060f0848001e027f4c001c080037329d5ac8020a209f4004608084610043f880867b8cec006a08011a509733880200803b1b0169d88042178f1c0088080cd570007ec801acfba20002a0801051004ab4803c080440900741482aad66380018e08005d501a894800a03e07000560801cb50b1bcc800c080169300e3e4800c08019790f0c14801c0804e3700675c800c0d3f440044b9071c01200802ce90015ac845007118c0024ba3454007e080206302d5f8801e08001af2110b4803c,
  0x80002f0ece8081865815a40258147e3400329dd4200010081a9f900024080b608015f700e434800c0800b3f006bb480520800a3d4627f8800e080571f013c2480242f52d4001c0800f9502ef4480660e1570004a2e6cfc00420800509ba91a880300baf380024080908b00aa3080540687e80012080159707105c800c086536b00002c8078308534008403eac4003c0826f210000bc8012a99d7800100803d1f015af88032021a7c00a0065e44000c25a1fc002a0a5eb800780804ab1000e28805c7735a0004c08000b308001b10defa9012c08003050060908536080416b00c0d48012284da0009c0d0558000a09537cd00002480fe05f3d800c60800c9500157c8138080011908002f501f79d001008001b1029d54809c08000e90800301014fad00722ac1e00054080011b0547f88026024d4c005a768fb8001e0808cc5000334800c076d8c002a0800841022af0809a,
  0x89985c001808006f10034d4803c08016af005afc801407c93c01a8211fbc002a0281d000180800f6b216900801408002511a22888016027d44005409a554001407fa9c007e438320003411c4d8001e0800ac15f598c81b0080017f012774801a7217a80046080c895001374801408000890800269038b6d007236dc70007e08042b50003ac81c20800371030f7084b4202f68004a0491d4002a1282c0001808001393242f08006081b121001054803c0803e630147bc8058237804009031af640012080002944a31880660800371018744800206dc8800301fb9c8003a52ef54000e08016f703b7588022080159b009e04802a1df4c00008080058f00a09080280362a0002a52a814011608000951a972080e8d1ac9000720806943002004805a08ba205000018803008791bf000048814a080d12f002a24801a096a42b000010803c0800d2d006698816c,
  0x982aa00012080f599001a3480320aad88004c0800a9301d700801a08002f5006724805801f7940044082efaf000064801c080014b167c1c800e08f8f63000040803a01dcf4002a080004f08004b103aab900f6322eb401d00804b2500cdf4808808002a549b0cc820caedb44001008056ad000cb4801e08042c5008b68801a080700f00641c8028080027701d8ec8038430e2c0046080055d004d58801e0802c230096b4803208021f100912880166315e40062c74b8800ea08000ef080024b010f4d01da08180af000770832408017b3001588806a080028d08002ab009c8500180800b93024fb48066080275f00607880060802267045f2481fe0528f0003e081f00d0000a48010481f14000c16a094003e06d180004e08002a10f46dc8064080013331b1a480ea0801afb00634880a8080b8670034c880561ca61400065437c0003c08002f900e9688186077474001e0800049080004f0e2d8104c208010c908b4bc806031acd4004c,
  0x60448c00060807ebb0160408040080074f00264080600a338000249e542800a8d35258001e4a334c00120ca4b80054081aba9000c608042022a4c018e74ddc0058e0800115080020911f5e5001c1d8cbc003e08018eb0061d08036081e521000164801043af94003e081196b000338800a07992c003c0805419002394800606b730000c080e161001d88800e048c1400ee08009855439c080120800fef001fa4801e080177b009ba0806815a8d000246c73e800a0323d18012008022e1000df8810407bec000602a020000100800035073aa080a876bc30012803014000c40842e57000258802a0d74e4004208006d9068ee081587dc830020a6a7bb4002e28b5400098080b8b70042d0809c08077c5018d78818036e39800160800125061c2c8012080732b01abc880b40801f4b04c6e08008080689f00163080540800871002c988064,
  0x80042500dcc8806c080038f3f4e30804a48e86c00100809d27006e1c805a0b0ad8001e1b738c00060800d3f08c580801e0803d0d019f2c804e0338e800600803f7d0020b8806608003970a7d3c80488dab0c03480c1c4400f0044484001a08309ef000098800c08000e50c0df080480800f59001640803446edc8007e0800059035d5480120826941000e58800e17900c001608231bf000090800e0802ee700201480060800529d263e8802208039bb03a2cc8390077a2400de0e53380014080009538140080661092740018134ecc002e0801d35001de8804208008bd00407480321d074001bc0800a750be3d882c40800fbb002140807e2d8fa4001002be2400cc0832e4f0001148020080011b079fcc8022080028d00abd8804e080bf9300044480482448cc0080086e9590001e4808a5cfc3801e0080016708002b307c8590058081e67d000198804a08001a504051c802a08001b1cc1f708012,
  0x8d963c00500817f9f0000ac8034787e54001214dff0001a080066510df548006765610002a08012bf04e77c80420ec6180052081ff8d0001a48212080e1b500019084363d62fc013a0a99300006c3e354000408006cd8f11a48014272dac0006080028105c8588016080003d076494809007e54c004a0800295090398802e059c1c005a081292f000228800e0800b510016fc8004100002f7e915c801a07bfe000400802fa50040e0803008000b3023dc0801401fc4800300800fe9001078802e038f3400ae0800a6155d5808074080051b02d32880040801615017b5080366df32c0030080026b099a5c804802a6b4000c08009d900423c800e08332ab00040081da3b64bc02f40803419000904809c37705400420800e750781b88004080061f0202e080921ee254000a3978a800780804b0d03a7288122080cedd00085c82e802d134001e0252580010,
  0x20c200004080102b0042a88048080406100205880121cee4c00a411c954001208006f7479258801c4462800086207b5c00ca070c20010a0801237016f94807062d27c00ce0a63d001d8080138b006ae0802c08038ff0176c882c43c6d40020e08007c90167048020075a6c001633ffd8000608087c500035480020800aed027bc8809408008bd102f00800c0801bd700115880800807d1d0025e8802208299e900042c80d2360000002038ce400042d394ec00368ae2d0001071e1700144088e1410000a88014080109d40fc0080420800419076e1c82b208006170068d8800a04a664037408002a5037e3480be080018d1361a08030080050b017dc0806e08000d3025ff480880801c090074dc80661132080008080028327ef18800408100c3000150801a080692f0017e4803c03ff64008216b240000c08012af07f008800c0805615008df0807808322e10000608042,
  0x1c8ef400129bfa78001e0800af3005424805a241ff8003c1763d0000808002411b296080460800f0d09e6dc80140805dc700289c80540813df900029c808a08002f5008e30800c0810957000b08801008004ff467e38801e080078b00bdb4802408024cb002b748224083b43b000044805a15e78800d008001f32d967880184d56f8001e083d10b0000fc813e08014331c4a9080f208028db00ab648012143ee80034d4808000aa10409c00584432ec00060804a41038970802c026f38000a0354b4003c08005ad00d98c80a808007570025bc8030087618700018c80ae08018d7001380801a03715c00040f59f400e6080066500b66881aa080823300713c82f8c5cbd4002004f18c010e0802593002828806408010bb0015908054b02ab80068080a561002308801608000df080015d24a73501e208001f3044b788034215dc000e420242800f0085ff7b000108801a17306c0042,
  0x800095080011506678d001414461c002e080139f0a19a080d2690b7c00300b8d7c00200dd3240136055f50000e080307106554c80f608003df0473388238080002f0800779068389054c94dca0000e02477c0022080767300048080789ed990000c058e78000805090800060805a9d00079c802a0800515018a88808408000c5080028d0f0201006008006df0bd8c0800642f6a4003c084f7ff00004c809408009eb0018e480062ec9c8002c9eee7000160c444c0036143988003e08001af00bfa480be3a34a00168080010f00d890816808052ab002d0080200801da5006ac080300be5a00258080148d003610818068cf3000cc0800cbb00b5d8806a082e6b10002dc801208001254b43208020080aceb000fe080820813c7b001b54811c8f4fc4016208012b305bb2080c4080727f002658804208d1d400e408aec4300006c8042083f96d0004988066025cec0018080c1cd00039c80a8,
  0x29ecf8004404d2c000c409208b7000048804a08000c508000e906b30d00ba081548d000170808808001fd020b20801808005d5c9d3b0805607f634000a41e65000bc676348001e3e011400603954140012080155f10ac38800a1f1c1c006c08000e38f1eac802c0801eef0008a4801201cc70007008000496f8cd080a80804f3f00030080f050c220009807e250023808003e502208084d0080115910aaa08012080373f00097c80123fd6580004041f7000060be974000c96f2f4001a080089b0e0d28801e058edc00540866e4d000134803a08002ab33b760801e07713c005a1c6a1000300f5130005c06858800581fc0f800140800419220d0080600801ec1003040803008001191924a08096188974002a95d4a000cc08021c7005d6880180835ff30003c8801c04f1a00090080001f09e7c080bc082890d000068804e080b80700071c8004,
  0x3cca5400220803ed700abd8806c080003d08000f10f726100aa2b44f400d608083d5004aa0803008013df0d1d0080120801c73000ec4804802ec8c0048080021dc23b2c81040800115011cfc8060081961f00017c809a14dcc000e6115a9c037e03f7a8000408005d10174f0802a0406bc0036022b90009008008f504f89080f80542e0003608005b305f344809a0802267028080803609510ff00000c8038080025f010024805acb6d1001da08008f9019fe4802e082af5b000720800c080003d080013907e01900020681d40058081c9750006cc80180808441004a94801208005cb006b408006062d9c00aa2cf36000847cab78003a8eab8c001a1282d00058080002908002bd28710100c6319b9c00660520980096080094f005d6c82820807357003528838c916f600006082ef3f0002ec801053def4005049ff040012080033b306430801c0800ddb45b2f8804e0800529073b9c802a,
  0x800f9502e590801e1818fc00a2080001f2ee1b0c00808638c30000a080224a0fac0054a9767c00060804a8f001188804201be04007808003f121233480260821d4b0000988070080036d0e3c88800c02f010009c24a9380048512d180018080052f00742880540a76d000140800dff001918803408005fba93800800272070c002408d0eb500004c816c080e3230014f48080020fbc0234083c08b00064481f206fc50033c08005cb00566880280af4880068488308007608027c10635648002580988001cb2e930000831e5c0003c1676c8000408005ab00c240809c080045d08662880366572c40096080010d06b6d0803c08009c793bb088006864f84003e08051230035b08028080d1030074a0802a01dff400781e10ec00600853edb0000b480020847533000098801608032f300204c82d80802e1907c66c804e080152b0c27e0800a03249c0008,
  0x800a6101527c809608579bf0000a8800c08005f314baa0800e08006f1055f2480a617e45800ea02f6640110231a7c005886d0540060080009d080033506ac8d000e0809a750002688028afb5e8009c08263330003f080300b0010004e0435e4001e0803ab702a378802608011810028e480240800fa300b51c806006746c009a01c8f0002c08403a50001e8819c08003fb00546080d40800f17267cb88010022368009c08043070011a080360806227008f1c80d20804801018930800208007d314d46c80c60823327000580800a3d515c01fa115ad8000ac3588c002c08000c141f86c802e112b30001a082b441000cbc808a0800935001e38807e0c8eae900000480f6080127103778080f00e1820003a0800dab19cd7c8018080074bc9d014802005a05c000a080be15000c48804e0880c210000e4806e0eacb003480d846002f40f2b5800460477e400c206f238001c,
  0x4334fc004203dbf80022027bac01da080017b00b8e081e0080013300ca20811a07d76c00960803dab005dc08008080588d01873080420a42c4001c0800a2100de0c80d2080075164a49080c808008c313c84081ba08000c7015e1c8300080018508002bd01be350008080035b09cc5c8030022ad4002212d0f800980801d090bca38802839a2780074080017b20e2708018080064105cc0080062a5e7c0012095f89f000010802a08029e30079cc803008039a1003974804287d4c800ba0418fc004608011d1038748815c0532e001da081e9f50004bc8002548df800280ebe4800cc2c45400042081d47300042c80900804c8d0028bc801808082f10028a480080800833019f64801e08b882f0000a080cc080159b000f0881020a71f4000608022ed030b18800603dcf4002408003a9086a7480f00805e57004a2481a8080170f000e6480500800e950093f48042086ecf50000508372080059500911c8064,
  0x105c50036c0802f27000508800c0805ed9000a00801608006f10d8a448014080686900382480640808b090113f48038080737f00040c80520801afb04641080780800b99005fa0800c0801543001ff8813e2f888400483980f401c806e13c005028fd74005a084b0d10002788064770af002720c83a4000a080d86700112880300a8d38000c082ae3900006080744ccc280034080918500c810808008002e70118f0803608591790000ac80400bd7d400b601a3d800b80801da718bd188062290dac028011c07c000c03ff6c001408cbbc1000034805408042cb00d34c80360800dc902cf90800c177fe800cc3b51c0005e080099b00188480b42c196c016a08017e1001598822c0b739000b6080078d006584813c1050fc00840800da3001dc4801e3c19c800180800c410026588086060c2c000cd67b9400120800e870105b080b4081563d000bc88006,
  0x2cdde000a8060450000c080366b00bb688012091794004e08013ff00bc58805005fb5802e6080004908000a78b18d500180803ae101722c80260800f5b089330807804906000e224486c00f208265fd000208803a080010d3e577c8014080629500211c801810c16c00d8080b46b0003048010080013301ae2c8072080049d0053b8802a08016a908541c80264b7d98002208292b70000e4809c01da3c028a0230d800f41239600026080098902d26c803c08000fb0db75480ae0622c0000a0aadcc005a052ed800867fd05c00541565cc00fa080085d050bb080c0021e100108227ac0002a0800dd50b528480140201d400180815ddb000214803608017f5004e588016019e240054b191a4011c2b2dcc00fca3035401680ce82400360846aad00014881da30ac0400040812eb100018c8006080410b000660806608001af02d92480f2,
  0x837d270004e080560e20dc004e03e188014a02716c01d4080113902bbc480400f2664001a08005d10031d880280800e710911b8800808c0f8004812a9a80058958e7800540810b5b00012080121faff40014080019901cbc480520fb0100078652c80007e08008f50ccffc811403cedc0128080139f05fd34819002bdf4000808001f3016c6c824a0805fd500b59880120839a6f00027c80440eceb400167e0390000208005030366bc806c9c8c9c003c0803a670679cc81ce0802d650623808004180798005c845440001c7a75280068325958007608000f10a08fc808c0974653000014809a08003350148808056080067f01edac810209269ad000010806455bc1800060800a99310df4804a080094300506880ac08004fd08005b300375100da20dfa400908ab0cc008a703e38029407760000540abae8000a0809f3b0047348012,
  0x45738000e080a8b5004834800c0800059d38c7c800408e284003276eab8002e08009e305bb6c80182feb84003c080ae130014c485183c964400a0080181d00683480201d0204004852748c003c2cc614006a080015d03ab18801a67bf0400220800737045090805c080438b0188f880ee08012bf007c8c802408078bf0007148006080002f063678801408002ab051a40811a325ed400a0080222b00a5e4801a08184490001588016362964000c08001251a2c5c808a080006708006530468c102d80800853aa80f0802a0801f9d00071c850a70d848000a0800b6f01de5c800c08017f50ce0dc8030087a1490000b480a41fdffc0010080132d00dd7c804a08001370833e0801008006df035700801208005c900330c800603d290001e0810a75003f248018080ba2b00708c801e0801d39001908803875e7f8000a10455c001a080044500b77080821d865c000e080aee9007930802e0800e0900eed4808a,
  0x802b31000f38822e08006470394f480340a7fca100000c802408002d719e03c8098080115f000e74803606cf40001008395ed0001e080320800bcb01f8ec803c08000e308001510f0a3d000424ebd40036088d36700009080420807e5500078c80060800043080004f12da410036080468b002fac80060800e2701f6f880024bf314004c4d4954007a0800ae700638881b60981bc0034788a84008ac70ef0000c127398004e081d9f50002dc80140532e4001008011c537e99c80300872811000024800c081dc8d0010ec801e8cbce0001808000a30c1d70809004b6f003d4419908016608942250000b4801208004438522b880a40801163008510810e027b44003c0804efb000f74800609fe500066080560b00512c8028080103d001be48116080411100ef0881e4080bc5d000240801208002dd08002ef013a4d008c080303700076c8022080118d0152408074050e880054080f6890004f0801cc504a8002a080015b080015d05bca50096,
]

theorem S0 : RSFrame.seg 52065083000000 52065083997752 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014510410004515455504505545410454555550550405555544451555550551450514554414554551554555511554515515555415515551455555555555554555555455555555555555555555555555555455555555555555555555551551555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555455555551555555555555555555555555555551555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555551555555555555555555455555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065082991808 0x0 D0 7595 = true := by decide +kernel

theorem F : RSFrame.finOK 52065083000000 52065084000000 52065083997752 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014510410004515455504505545410454555550550405555544451555550551450514554414554551554555511554515515555415515551455555555555554555555455555555555555555555555555555455555555555555555555551551555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555455555551555555555555555555555555555551555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555551555555555555555555455555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065083 * 1000000 ≤ n → n < 52065084 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065083000000 52065082991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065083 <= b) (hhi : b < 52065084) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065083 52065084 RSData.cov b hb hlo hhi
