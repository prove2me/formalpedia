-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065418
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:06:07.387324+00:00
-- url     : https://prove2.me/submissions/ff53b62f-899b-4e52-afab-98aa5d572160

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065418. Every even n in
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
  0x41f8ac00120801f750168d08024658108000a080028300c324800608003ad03f7c88072080359b01206c800e08004e101692880040801ab908e5008032080399100166480460812d00012080ef6b000564802a333708003806f84800e20801c99000ef4805a3e475000904660b0005051b77000ae08013c300247480e80804d050031bc8072080006d03d3e0830e22df6c01300d5aa4038008012c102be1c801c080e91700032480365ce5c0002a0801f0100a2b4803608002bd01320080480451500032090bf3d000014803c080022d02bd548034080416501cecc802063c5440064087657700017480261a6108003a08011c33f4b0c80440802c0f00c25c800a026b98007e080048b0163a4800608003470576c0806e07024c0036080143b2662288006080213508ef1c802a029cd8002403ca70001e080641500a81c800c08001c90109b4804e02122000603e4ee01614,
  0x802ec1002bb0817a0801b6500be148008066ebc00040801c2b001404803804639c001808017630048ac800608000a708005d103a859006408000c508001fd0a0291003208054d100031c80a208011d1193b3880ee3e364c00860803b2d0010a0806c4b4948016835103800820800d21002e2c80180ad9040026080044f008f08802e0800e6b0e256c80b408275750009e48098080026512f7dc803608b0d23000038801c9457e000ec080081508009430021f901da0a9e74024402589c026a3f6948000c0bc5e0003c0c499800120800cf12b41fc800801dffc004c0800a9900165c8090064194003c1f8e4c001a08029f301bd3081960800653049c14802608030a3009898808e08006fb296b5c8036326790005608032ad058a0c803c080473900134c8018283724003c080074b0080ec801e60db980076080c509005184809e5947a001e0080413b025b20821008425bf0001008040081cc3100018082f6,
  0x80057747ce3480ea5077b800100803c0d001f08809c01a9a0000e0803b5900d6cc806c08002d7021b848048026b7c00d0080092b014cac81b6080029300a5f080e6080671300206c8012088064500002080100804d6b00e640800e084d20300013c81bc022fe402dc237e9c01aa0393a0004808034d3001790804c01ae68002408002f917763080080800e09041360800a0d0ac4000c08018fd03ff6c80ce080b4dd00048881621508a4000a034e0000500801085021fe08018409bd0003408000170b3cb8802a080f8630017c4802aaf6b6000363c9924005a080305b003900801808000c708000f180e9b1001408013bb00beb8801006028800f6083df43000054801e080050309d9208012080019908002b30236dd003c08011a5000ffc800808010870851ec8070711264002a12d980006008001cf4a13c08008080181d0013d080ac0fc738013a08000530515d4811839b9ac019e08184270020288144,
  0x8015b50220e0801a0800115012484822c045d44002601abb800044a4cc0007a36a774002208110c9000b8881a0b3741800460803c7100dd3480aed7a7e000060406ec000e08015d7000e08814208009591b86f4841c0cbedc001008000d3021294803e08004bd0080208078086676d000230800a1496dc00020814ea5001dc8804c08320ad00024080380568f000300800a21017ad08016080259d020c6480a808007e101350c804e0419880044029690016808000a7040580825873e770000c080810d008638803408026350024f080240800c410ad238803c9a9bf00032da929400420804369005588803a083493900009c806c080008b02108480e6080004f080010f299ff10148080030516980083680803dab00181080660803feb019544804601efa8000c3f57c0003608005810088d48018026acc0012590100000e0b01d400c410bef4001e2437e0004a,
  0x8000b5057930800e08af65700004c8034027b6400b408013270043bc802c04b89c00a61e9f6003a4087c1cb0000688078080385700533882d022bce800d8808868000a080017b05e6a48006080249b004668801a085990b0000648034080b1110048b480120801bbf03b26880660800aa947badc801e424290004e0821fb300030c80a80801cb71b2f648006084e30b0001c88042080042508be0c80362e99c800244e6600000c080518f023bf8801a080045d00484c80040801ec516ea14801a690008000408002390e27108024080205111e9388036080013706a95c80080c178c0004466c7400ce080574d007238800a0800cb502628c827808000a302751484180807b370006548048dab56c004801dae4000837da4400520800ddb13f800805608000c5080017b023b7d008e2ac9a8005608002dd05182c800637048000420804021004dbc801c0fc924003808029030017ec80220802a830075908078,
  0x175bc00002081fdc00960802113000a30801c05ffb800da6c569c0012083a7c500040083420832b0d0000748508080070910c50c80080893f5500010c806a69e0e800360910bb700002480320353d8000c08013870515e08076080033d022b9c80480201fc006c058884001e058770001a0805e3100119c80961aefd000180bdf80000408002770063488042269214000c08c42400260c30b0002207d19c003208001c10252588046203a0c030003c7440110039c440010500b8c03980373f400286b3364001e08003d700606080320801a3500218c804616abb0001815d440006c0804bb5010068809e128f140034085a1af00012c806c256c2c00020806629001298801863c6b8000a53769c001a08002ef0090b0802a1931a400602da52c0138032b7c00360800e570024808028,
  0x4977c004a080221b000f88802208349eb00018c80500288a4007ea3d34800160800313722ff4801807e21c00420875929000078802a0800a9300a2b480320a315000a2255f140040058ca4002021a264000c4041040010080109d0ec124800e185488000c18a300002e0e298c001493bc8c0054081304b000b8c8198a0dc84057a06a8f00236c8aa64002208002871d61008054310d88003602fe8c001e0916b00078080222b0294c080260804c93002f448082080013300c5d080320c551c00043e1c6c0026085e7d7000188800608030fd01f94c800c274ffc00464b0ca80044033880002a098b83300001480340f4f2c001e0ffa68000c08019a9001cb080082e88e0001c9b98080030080722f0092e88086026b340016080baa1008c7080421942a4003c08034ff022f74802a,
  0x805da90008148042080007108000fb03e1c90018035758001e080099b006e54800cd2316c0072086200002801e8d000180800bcf03a080800c08001a318ff48806008028db03487880260c3da85000004801001b75c00300810da7000d1480bc080263b0a4efc8046d095a8000e0800fa300275c80041da03c05c0020f6c02bc080386f05643c804e08001eb080044901d8e10066084f76f0000b4800c08ef6fb000054800208023f9000bd8801008093b300025880bc080095f0abca0804c0cadb8002c01c8b000401047f0000201b8e4007c0d02e4001408605f300023c80461f1b80000208001e70088cc80360a34f0008a44f6d400780817387000bbc801608101590001208014087a1c70000b8804e080319f05128c80b2180000750de5882ba04879404d819b99c0092054d700064c05b08000eb31194000409b754000803abec004808006d30f41e48034,
  0x914c540052080116f003ea080621140a400300800eed000f7480ac5b3704000c0800c110283a4800646cd40005408023ad07e828802a0809d610002c48018080139106423c800c0801253001914800201d8b800100801ab100c678807a03c94c0216080018d01fbb881d4080614b001a5081b608008290074cc821c0e3a1c001e725a100040057870000e0800e5712fa548006ad9078001c08018fd00df50800cd582080036080300d00402c8078080010f01769480cc08057b500042c801e0491e8013e083724f00021c803608000716628e080500800277013b8080120802eb700269c802e080025909bd00807e08000c1192f848030081828300243c800208002411a2220801e089b93b00001c8004082140f0000e480560c9f100178082f5130003c0826408000c12647c883440800a1f1a983081385fb400001e02f74c00940814f1500014480020ffc080078080351700b15880ae0805d4700356c8030,
  0x2bdf9c00060f36f8003c3f8de0007e0954f401260a69a801b429ea10039e08650a700008c801c44ef8c001e4eb280000e066bec00b40eacec008e080410b036de0800e0a8074008e0886f8000c080079d967f50800c0802ec30ae07880380800b7b13f948803002be880024262ea0001c334d88000608001a501323c801404c0ac0028ba1c8c001e080115900d4b880cc08392690003908120080013714a2d0800e080d69d0001dc803008007cd0e55f4807608000bf1180c8803c14181000c00800b890019b0803008005930031b080080802011005540807e08086090009a4802eba2d18000c5cbb3000e4080170f0462a8807a3fc10c015608190fd00045884b00801a87000f68802862f14800f01cf5d800600800c618650388048052bd8005677271400a00818a750014c4808601f7f0007806aba0004e,
  0x401fc80070024af8007e22391400b41edbe4001a0afbd00064080013d055f98800e0800de50586f480787ebbb4016008002ab117f9c802c0816cbb000e8c80e20fc6c0000e238f7c003c08003e500ba64804c998f7c01ec1db59c003808339e30005cc8046080013908001c9093fc102ac08005db052608830008033c10019c880540825b8500024080740809355002648805a12307c007801e5140030502624000c7cefac000c08019810eb1e4800c0800709002eb4807601c8600038080be9f0015b080220800a4900195c8056080099b009f40802a068024005a08056e70006b880167ef474000cd96a04001417e0f4003610dae000460b6acc002c08004fd053c24804e5ddea000ca08011ab120954803008002b301820480020809ba70019e8801e0800eb90136f4805208021490ecfe88054082bd4700012080b00801e3d0a4e0080042e2708004a,
  0x800b1b12b664804e0801867000a388078087e09d000048802008061130005c880480803c5b0133d8801e1df194002aac7f68004007eb28001e0801bf70067ec80424b72a802420800737005dc4800a08019931a6ac080b008105430001a080700800377c5f58082b40803c010048288136338f7c0026080035b043ee080c68a65a400049f141c002053a40c00360805dc100916081960899cd900009c80e00800971795b54808822485c000e080d96d001768802803124800021177cc003608004b100a408801008ad6800840820af100012080260804f4900670c801c3ffc84006008100b1000ccc804a080c013000e7880060873ec01e408bddc00aa01f7e0000608133d300068c802e080025f080033d00e4490032080049300521c81800e7b1401a24fc7d0003e0802beb04d76480cc32a994011808001cd0550bc802004ba64004618c900001e0814ca7000294806e,
  0x32c3401e207e55000900830f7d0004708084080009597f4c8805a02858c001c97c0a400060807f4b000450804e03e6f4001e0800e8f0122e880a2721bfc000e081ec800ac08002d7092220805a4b95c400544b4a94025407216401daacf1680018022b3800100fe568001a08003e5080048b00d64d005267fe0000140800eed001048805208001e7117f3c8014080023b00fed4808801caac007a1a45d801f208003b312be0c81020804511005c20802e080e375000a74804e080009d0800443048ca900481c9f6800440800a618cf0b080100800c0792faf080241f1538001208001f7027cfc8020080d98100040c80b80829e270006b4801e07cab8007e5b614c008608004c7893bd08388bc088000e40801d410008e880c8296e1800b40806371022240805208020ef02e44c801e0800cb90245a0801482e60800c47554f000a20800061080007113608d00b4,
  0x80346d01d16c801880183400669e98c80044080001112c2008010080011b045c60801a08002d79bfd5c80ca080078d00be68803008000e9039af88002080238300163480120bbdf00022021e3400540b21f4002008009ef28a21c8108034754017a080f2330004a08028601a1002f00ff8f000220813a41000cb483900805107000b7c80d2768c48000c08001fd0800241011eb1005c034178000417aab0000e21c9f40024147e4400100a2033100000c80441cbadc001e080d980024080115f00284080100802ed3001560800e302c3c001604a9e8000208012d1006ebc8084082da4f00009480362f97a00078035350000a022fa40098662e340220080271901d4cc82300db97c0054049e5c00160800119261ee880501de6880004973b30008608003972233c4805a080d6850023b08006978acc0058741b1c01e0,
  0x800985051bfc810c08000b302894480a208003b9018ff0803202d00400900802b4b08d72481c606726003ae29aef4004208009233267c0801202577c00e66787100040310f50007a0da8b4001008099d7000654802c083131b00091480642a35c4018202f468002a0800139097c9c80420800f5900b5c08060a783000042c0f134002a36791800600800ec302ce18806008031db006db8803a18a6bc000608003d700a24880a20800fad0068c480325bb080000a08003f5099a5c80267c05e0002e087505f00006c803c0800e9b0c357c80ce0800acf1bc01082b22a9f2c036408003051968b483080816bdf0001ac804e0800abd7de5c8805244847c002443cd94000e0807e6b0004f08004081f435000a088042080305b00612c802c0813b1d00223c80220807bc700022880060e1054000208005cf005438800a14579400a408037610502c48054a09fb40088,
  0x9fbf30004e09d8c40042d8ab7000be0800eb10a6ee481f49dd5340036080004f080011903f281007e086751700005c84140bb8a4028c56c85c0012080035b0539a080fc080022da4806880320a8fc40006080006b051c988016032304002402034c002a0802c870525308032080028308004cf00c225001810e0d4002ec7bf00004a09bfa400100af9ec00660800449592380801e166c5c00fc080b417000174813202b36800321c037c001e0805f5d007418806c08f530000401f93800f806bfa800709f3e28011a0814369002a9c807e08040b1006f18807a08007130042d482683d90d4028a0b44300022080004f08005e703387d006208006fb0115a88030d2f3f800060800373066c1c804c0801f010a3d04802608003fb0185a8802e0800dab0011ac802408019b5104c9480bc25942c00360801e1300539080e4085986d0000c88022085a709000114808c,
  0x1d29c8002008009c705ea68804204ae1c009a08089d1013d4080121820f404a4084cde300033c84d4081fd3b00009c804408015cd002f5c800601efb80006063f0400221860180032080037314b8dc80223817e0000218031400120800f5305e7388046cf49740014080464500560c804e0800cc70140c880180a7779500000880363ce0e4000a080008b08002dd09d9f90020b4395800481cdbb8007675399c0008920564001608002090f6180800e1e3c5c011408013d905dd54806c080a5a9000184819c0eeee400cc07635c001a080b7ef002da080162c544c0164080395b00c0f4837e080095f00745081d88a84c000367d24dc0020086a6b500008c800a080006504bf00802a0800e75009084801e080feb300063080300804613018e7080300212d0005008004a30084b080a0515a300078080003d0800151096361000c080166f00610880080817beb0000988024,
  0x8006b9002da880f0080dbeb000378820408001850f73b080e02633900214080018d022218834a122be400100800481a1b9d4801a2f89c0002496e3a8001c1289400020080f8050002808018120e90007eabcfd40012045cb00022080135d1c8294800c08005b310eaec8056117358002a754e7c01ae12fdc801520800425b49fec80587c24bc000c080010d080062301a3c5001808014a1023a6c8060080102b00111c803c08019930071348012081907b000480814c04a94803fc0800bcb0014f0838e08002dd06ed0c8032082c300016023a9c003c080821500165c800c08023ad00162c803c08008050036fc809004c62c002a4396f8003e080a1530001e480c0082f28b00054480040d098c002c0858fa3000074801c0813e0d002364807a08128890001c0804604dc94000208004bd01d590803a085344001e0a9200005c07bb7800822e8a140006,
  0x2013e000ca16c11c0008080004f08002ab1a5cfd400a0806d3900043880180698b8000608003550bac0c8062041a98004c080068500aad080540399a8001808002514549c8809e08322d900044c826a08004d502bee8800608036b903c6ec802208000e902d64880060800fbb01044c8032166ac8001e2b9f04000411f1b4003e0800fa3412aa880040800347004e6080120800fb507e00c800602b41000960806845005e14802a0801d4b00159080480800d2d1c6f20802a0801afb039f9c804209ee0800a408661ff00004080220c3a5c00ec456d9401de0800da30033788260080570501eed8801608072950002ac80b608f650021c04a2e8013204dc9c000a08006d9012de0801208032b3004fa4800e030aa0000608020b1008954807209269000ca03720c001e080052f0d1760811408003ad087348804e4014fc006608000bf080081501b7b1000e082e2730001dc80060279980058,
  0x1c51b8000c080224f0127a0801c08018f5011658807802e3c8002a6f480c02f60813e9700065880040800329434850829408008f505dee8804408011ab06a40080180800c071ccfd08004080008908002bd01abc9003ea7e4b40022080046301d74880082d46b80048085dbdb00008880ccc4db700040086dab1000150801e078c3c0020083f9bf000094800a0800bb994c440803c08005650029e8803801ede80102150b24011a080009508000a73c12210018080293f0097f080101d6af000a808008e9bae700800e19109c001e0801a7b07a0c8804c031e9000841ed72800780800c73003048809e632434001008008ef1be04c85a805306c0042080010d09bf4880dc037d10001810000714deb0080142c333800280703380012080017504fac4803c080022d73a06480a401d9440180208c04002e083a60f0005b880240805a0d00a500802a209cdc0008080585d0002e4801e,
  0x80003d054aa48096b82e8800749f0d0001d808010c9031bf080f821d820000c0241580022d29714001e0aa508003005770801d6bcb8a401c80bac8cd000004806a08000ad01d8c88024080619d0013b0808c08001af04f3a880289e21b8007808000b508b1288098aaed4802280800d0302a668800a080206506a26c804e0828b0b0000a88080037e8801540358e0002a08010f302124c80500801fe70011ec8012080a3730003988004084d8d30000c0804a37be0c00ca08001670422e8800c08898000601b9b40001a0838191000284800a08005a700f6a88024080007f08000952f409101ec082cd1300058881100803551006d58824a52650c004a0845f130000708058080a397000ea0804e08007ed0039e48012037da0005601b82c00300801e0b000afc8042081ff39000e50801805e820000a3b9814008c72c1fc0166080c277000168815608001511cba8c8182,
  0x257f8004c02fbb000c8080a53b004e8083b8080058f3ddf10804e0238a40002056ef0001608000a708001b110251d0002080359b0298408054080aea70003f8802e01d1fc0026080bb9100439080a00800fef001fb0807a2bff1c000a743b980024080049d07a760802a05af0c004208001f30b2218803e0800269089cec80840801cf311360c808a082b33700037083966bd2b4000603d988002e0d7a3c000e080041b068e40800a2174ac0006080010f00d3e0802a0800eef232ee480124bb928009805fa5801ba0802abb00057c8332080074f003a608028081e8bf000270801a0801c81119714801008002a105b38c80d208461d7000408803208087a100020c80882ca6b4000e04fa18004608030ef00054c80140a0634009c085b8c50002bc822860914c017e02031000240800a21298d5880080802d610006f8803c030440000c6663b800340800167178ec08096,
  0x270140192080020925f8a0806420ccb80036080fa510002ac804e32a57000a20800dbd4a77148030080abd30013d480a80cd1f40008080009d47dcc4801e0223700024057e38002208002650808bc802c69398c002808001c1080044500c54d00440ee214007608bced9000018801a0802ce10007f482fe0804307001068801208002a104449c801402266c00040807e55006804800608152d7000c1880060803ba700810c801233d338001a0800d3f0e3624834e101f4800ae0f029c00840f1f7c008a080a6030005e0807001e78000500800377004ba08046a3a0ac000e0800577008e4880280801169006228801e0800ab5018b7c8024080317f01f89c80125a48c0003cc9cdf800540805f57001ce08042081f8590008c480f2080299b08f9f8805e08008ad2507f4804e0406e000422a27b4003e08002775cc560805403daa8022608008bf08c4fc8006081aa9b0005a0805c,
  0x801ab900fd84805e03f51000123f68c4002608051a7000320802a040264004e080828100aeb080040808e1f001fc8800e080089b00868c802e135030011c08004e10114c880160801b2f02978480020800cb30015388052080025f08006490089f50056080dabd00011880700800ddb08a2e880020806b750031ac801c0807c4900054c80120803d7b046cf8889a5ddc740014080025101867c8016080285b0029d0802c027bd8000c080233303e6c080160801aab08c22c80d40780ec0012055648001c08019790046508012315e64003e080017b02ac1080280804997002b20800205890c007808068e1003b2c802a08002ab095b888004080087101f0b0808c091f480034080328d000690803e080380b03ddd4802a080017f0b8e8080940801ef703f0a8805a16779c000814828c001c08013eb3650f4802c0b5a4401ba08018670090f080321f21b4009c0801253005e2482263601c8028427b1a000ae,
  0x291e800060f7534001e0801615001ac0801c08012cd018dc880840800eef00d500804e085254008008b6f7500006480e80809fb30014ac840e08322ab00061880c2080004915b504805808002330cc0b483d2083bbdf0001e080446062c800520803f5901485c804a0801ea10041608018080743f003b50802414b448000608511bb00017c800403858c00e0219f4c001008034af06447c805a14f7c0000e054014000608064db017d288040080b14d000558805c07a8a0005e080467b03c06c810a31ff1001600802d9d0019b080500801d3f001010801208346e700015480180220dc002e115080005c0801e4900b9d88058977688003e08005f310ef7c814a091c64500003883cc0de0b0027a08000a308001f302ea4d00060815901000810804208008dd053cdc800e08f588d0000108028080035f9a3680803c08000c50800115026ec900060800293008c64809e8593c000d2080185500482c804008001cfc711fc81e8,
  0x6fc1000580eda800018d4997000ec0807e05000a28809a08022f70018e4800e234f08024a08078250007ec801e136608004408000f1014470804c0800a570032e8803258b01c004641e968004a0804d8d00587c80285903dc00dac5aa3003f00800a8b024c1081380b5720001808026ad0407b08022080016f466ee48024099badf00000c8006080008b5250a88048080008908005d1023509001405b5200034080477d043b188050026348003c034460004e3b7e540070080134500132c805408002ab0989ac800e080094d051320809408000839916c8800c08021490011a08024080017502e458807808030a9017328818836ebd80292080377f000ef48122080007f25d090846e08094b500127c800c04af5400280801c09000e0480060800d8b00f1e0800e083a56500070c805eb907d8000c08006f700b310804e080a6f7001df4803e081740100066880484b2c78004c080099b0063308014,
  0x24e2040036080eae500010080fa122e8c008408031f70025a4800e03389800240800fe9004660803a0b2f1400020800043041b888054081d413000380805e8041bc012003d5cc00b4263784037208180cb000588816822000800f60256a400422b4ad8000e0806f1100b33c8010080094f07806c802408000c79fb154800e0200680006031dbc009a14b938001e0800641005bbc806e080015b0a6d0080ae2ba86c002a0808dd90046f080909e527000900ffef00064080dd230004f8802005af28003c0800065036010800409674b500001880260802239003d948042080060d0296c880709a6ed8002612f3d4014e0806a870008d0834ab3bbec02560903063000030802410b0180002080ebb1000974801e0831355000578803601d504005808ee2ef0000248008da5f84000a28fc08001208030c7000f54803e0807dcb018718800c,
  0x5dedc003806142c001e0800ab5007e688022153654002c0802abb000db4803cd747e4009a0e86b00104062ee8006008002332cd1b880522785bc00b63840f80052c1f40400aa08199930000e0809017bb40008808001e708d030807408036e3023e8880700802ce900a45880d2080501d00282c801ac487700250bf9910012008055e700093081b002391000d2081d5a900030c802c08021d7000e8c803634fb3800240801f4b000760c0420800295547414801e0804679001720802a07d1d4005a085898003c08004fd02dfe08034314bc8013408048a1000c50806a03996c0014088549b00014c80f408078dd0005ac80ba077c88015e0800eb10aec4c807e080ab71000e80808202b79401fe08145df000180815e03a84c006c0804c7f00fc7c80840802fb300e6d48006497ac800169bdf54001e831810007802e980010a,
  0x26f82c00081ed43c007810449400040802fed05e7dc80f6080a141002fa080e6080635f010e1c831c080434f01ff8c803c0807e730004a4803208004a30d4fc0801e08005bf5f720c80100800aed0169a480080ed3bc000444b7c40020043294001e0805b0f00035080f40813d2f0035b881d0036908021408299f30002a0806c4081680030bfce08000c08000e3010a7080b6271b3400b208013430d0e008038080276d00d6308048080486d000500800c080016700b48880160800107014fc480080801df502269c80d209ecdbd000008804c1b7d70002a08430f700012c8026902e90007e04361c007c080007f0689f4803803112c004c089d3c009608001b700e2688002080015d0231ac80e208004690be86080920801e1701943c81c6ca19100072183a5c02409ae45c03a4080069d0b89ac802a0211d00082080db170001148032080283102f8a8802e108e940024,
  0x25c94007e0802b69014c988108081106b00059880f603e67400a8080fbb700109c825e080048108004d500b60103ae0222a4003408007db1181348030034ddc008a0816d710007c8801808183770005e88012080012508001cf045205001e0b6f58002a3c9174002408008e90088d48060080402b00a8b4807205ec9800060814ea500053480080803bd70009bc807608004550057308026025a74006a0810489000630810e080006d080025902cf95001a3536800016080010f0127ec8020080036d016edc8040080007108000ad0266ad001808002cf2f5164800c08017bf000c848006c786c0000e08021590381d4802208025cf0019e080320805f57001abc80180802d0700200c80d208658810000388198080013d0186c8825c0807e7d00264080081223500010080002f080032b15ed910020087afa5000050807679f6ec0230081a0f30002cc81d805a0b4011008356b90001e4803a029040003634cb84001e0800fef0eaa68801408308a1000130802e,
  0x58fd4005a08009a30117d8802a08015f7007ca4830845b89c014208046a900294080780800d2d4cf590801401c6880034080019114c4c0810e08018c700aecc8048080184d019254800899a18c001208001bb0d85e0800408a3a5f0000188008080017b012328800612ee9c002208015c100d30880020800ac100430c805a08001af030a4081080450d0001608000c1080021d01854d00320b7b60013ec4c77400de08157c70007a883fa32970c03a20816e9b001a10811408000a36925c880060816405001e3c800e07e2e00028080023308002f903c5d1000e083ef4001608003b900f8e8802008001b1080022d06d019004c080076100b4908014355dc8004608253f3000414800c0806065002724801408033c1000cbc80460800755003ed080260804e8b0022cc8052122a00000e0e1464001e03119800a00803e2f007c68800621d464001801e324008c207604002e0821d01000078800e08006a102bfcc80cc,
  0x801949000a28804008018d11caf58807408005d116cc40800408012b500175881320800e1d0012fc80c628cba8012820051800180800281bf47b8800a0817bd900123c80ba0801a3512bdc0801808000970800293039c31004a3df60c00120519c8005e03faa40018638e4400020c005800e408001df023120803421bf8802a20ebf6c031207c330001608913150000cc8006087cf0d0000488048d2b38800a893abd8000608345e300027c803281ad680036b223a40034145f8c008c08004bd219224801e080554f000aa080b4042c980030081826f0000e880341290300050080748d001e508208aaeec00072086e14d0000248008080aced0001c4802e0800fd9020bb0802008050b7022e708016057e6400120804627001c20804e44cb440042080153d060e408018080015b0eed70809c0800f31074e08802c02ea00000a0800a992153dc802a0424c8001e,
  0x8004c700a710807405c1c8002408000a708000df16c781005e2966f4000c1c479c005a08d3df500007880024ec14c008a0800e2f0e6e6080c6080774b00b62480ae0801a210a8988844a0809e17000e9c800405f4cc0050072b0c003a09cd8e1000018801208090af0008ac801e2468280018080074b01e4f880140800dcd0d60d080041090f800a41935400114d48bf800f059d98801da0fd49c000a026850002a080013d080036d02af3d000608234170000f080480c16800026cd6b44001c080016f07449c801a065e58001208002dd004dd4800a830790005a08dd0f500002480060f9b1000064df7cc00720804f75001560804208008dd12d014804a080092b11120880040800b1106dd40800698160c00d2080a07900a4d084f801e5a0004a080669b01c384802808026f501b57c8018074cdc0002080207d000c088054080a03f000b60802202e074007a,
  0x36c58000a02c7b4000e0800305004e8880880800641c37ab8804e0deedc010a0802fdb0018988108129cc80046080c0b3001dac804208004d57f9188801408ce7a1000020801608040b703483c801408019b101d36c805a0801241002b488018083247100024880402dd7b800de02e20c00c20864d7d0000b8800a0801f0f0f6d8c80140803fbf002dec86c0080d5c1000ae480d20832d8006a0a200c0048080061f02a594805031045c0022080098502118080240801d3504b078801208001c1009354800c0803d6f0006cc800e06fda0003a03ad640006bd4860003c08000e51aaf4880680831e290000f8801208028490e257c80840800665029df480163327c0004e1e6a14006222d8a00064059268014c25b400017407e398015062f9a80166080028d01f854825208019b50baca88024080af090039c080060d93a4003c056ea400741e8aac0052,
  0x800065080025704e96d00124c813800600802f0b035178820c0803f8b00383083d808000958bebe08034080042501345881dc79e640004808015d7006b50808240056c001a08000490bb898805208002513d7e4480620567b0003605147c0030080110b04ee44800a080008b08002330e2b31000804b3e00046088841d000024805a08308c3000360805a0801169001104802c095f96b00002c81000832abf0007a48002035a7000480800ad9385240801ccf3e88005a900984003201a1d000647d935800120809f5300417c801a14f110005a080611300545c802e2466c0005a1b98c4003c117b64003e13145800880800517198eb881b00820c1100016880200801c5500941884b00800a9f007168805876e198000e09bd36f00001c80dc17f61c003c01b6b4005a354f4800540812d5100123080504c4570002a95662c000a14f028003e17705c002a,
  0x642b400140804d2f002b0480d82a896c05a60800241168cd0803a0802065027ad4802a080015b080033501c3690018080009d485b08800e08023a700095c803c0a149400040804bd901b9e4802408004250058ec800c080024b07a454803c08006850067d48018080011b080026900fc2500080ea9c4005a080370701ffd0806a02373c003c0800a1f16c10480540800d5500723c801e497e800062080020b17116480480801ff30feb6c805208000c76da6b8804408087c70044008046085217700015c80080803bcb00116c8052290640002608004c754be248072080145901fb1083a802cec004423718ec000e093860014a08024df004244803608d5323000020800408008711169888014080e43b001a3080164452fc003808014b1000ba4804008e4dc003c081f98b00035480620801d95000908803a08001c92cbbcc803c0ab0cc00e6080064900a460801c1b5298001a7e094c0010048d14001808004630539f4818c,
  0x1a9368000624b2ac000a01f818008a080cbe900069c82cc9d0a5c026e0831f7b0003c0815c080b80f001398802a106d640008080262900079c800a0800029080039706c871000e574cb400d20d80b000120810c8d0024048018300f7c005a08006ad02f8588004080023308002dd00f541009c0802eeb0004f880c8ab0e380060080017f0346e88004641070000602513400a20803ea1000f60801a08030ef00299c8036293a40002a0801b31061874803c157924006c08721ab0000c4804c0800a939d7d5482fa6e9790025808003fd1249e080b608dafb900005c804e03c488006c0803e1d02450080040420d8003208dfbc00300801247001a5480223203d0002c08008c309ea5880ca060dec007a205970000a080009708000bf0856a500060be83000600806f4d004590800e097c04005a0638200004052218029c2fe220002a080715900d774804c,
  0x8014451289648002080139f2f46c88012080067f5187a4805426f93c0028080028d01e4bc809008032a70032c4800e08012730012b080340800f17003468803608001670c0cb4804a146c1800de06cc4c01e40801675005afc803e18ea9801de05c61c000c0802861016d64802a136a40000205ddb40010080263b00f83480120827c650000d8801408173a7002b30801e0802831001684817208047890005d0802c384d88000c084ab81000040814a24a90c0280083429100059481160800133021a0080280800a97013050818e0832333000974814a200000576400080341f84f800987f2ba8003079fe58000a0802669002fac800c11e0bc005608013f300d750800a78a794004872e544004807a2d4007e08000ef494d0080b4ba8da80140082aa43000208807c08013af00afe080aa215d94000414925c000c08003fb00c8648054092ca6d00000c8006080243d000f788008,
  0x2c2b0000c080004908001d3171b89003c01ef60000805ff30003408001993c8e68806c0800bb702efb080120800065c6ae6c80189b630400620802a890699988016127f2c000604b3c0001206c4ec004a024998000c0801c7301b2f0806404cd2800f008009f58d61688258080091d4a9ec880ae628f440540080346d0025ec805012de34002409e80c0004080002f0b2d94800c08002bd051b3480d808000ef0bfc348050080004708006ad03370d001e081bb81000cf8808e2ce314003801c33c000608d25000424e98b4000c080021d080065b0073550016029508001405576000ae0802b27038fb4802a022c9000400800c257463d080a80800d8d03d6e0814c0800f9502a3b8801e0800fa1002bcc8004041ed400740800e5d024074802404397c0078082969b00017c8072080042503c44080720800683013b9480a2080555b0269088012098a44500001c80fc183c4c0028,
  0x26ac6c00440803701000a3c804ec9bb0000280ca050004202ed640008020cb4003c2fa0ec0010d49c0400740801e6d051064841808002bd01896c80fc169bcc000e9cc6b8007c080055702d7e0806008003736ef5e0800e14b19c000a080101f0fc0f0803208015c101e044800c74f68401a8080202d004d04811c0361c4012008050c900b84c80640b40b400360434e800621f1ad4003c082ec03000224803408019c70abeac80123bd1b0001a0bbc3c00040800f2500b3f48014080138100845c80280d5ec400da08005033178d880300a532eb0000088034080006708002d716440100620831c7900005c8052080134514e5d8874608064010017e4805a0246c8002e080127d011fc4806e0801319007e20805a418f24006a05e2d80056080a21300060480540800e09002f5c809a08008230cb5b080020abeb40040caeb040030080cdbb003204801e,
  0x8044bf000d448234083d5bb000084814c08104ad000154801e04cd3800dc023af0002a080047f0548dc8026080634f0005f080180f610000060805639000514804801e5bc00880800cb3301734802a08001b700e100805008004071668e0803408000fb03a1b8806c03dc20004a080080f001ffc81c0157e2400266269c0015c08143690009f88016080016f02cf4c80aa09eea8001637cd94002004f1a400c6080ea850004f081ba11331c03aaab4fa8000a080df3d000114809c080083f00375c803808061870156348094024a740026080017500ed08804007975800422914a400544d760c0050080388f00a79c824a19fb18001408001c979bdf080520800ddb0032ac803209bef65000008802e25fe24002c410ca4002a0837ceb00008080225bbcfc003808338ff0000d4809a080164f0016c88038adbb680154080003b41958081b221a024007c,
  0x6422e8003e0811c5d0006f480b808019b10e46fc809c0800bc300a014823c080018d098a748028080020908005b300fb1d00020800257051718800424c7b0000c081244b0026e880b408004450dd130816a0808a230131748046084e49100003080b008fd69f000010800c0d89c801300800b650e2098801408038330059908154080096b001f38801e08018711b01a480f0080017b7e3c0c800608001077f2ba0801419db88003a20dad401220e4bc000240814791001a4880a803a08801cc081ad710002708074080335b0548c880be04c44c005608098c9004f00800408076f10019f8801ab5051c014e0663180090095092b00001880a88c6bf80086019b5c009a08003f50048d8801a384f0400041692e4002c246ee4003a08348d10004b0805c0806901002a38803aaea8e4007208016af1b1c20801a0801df9002fe4809a1d12b800c80800e3b00242880ae082b67b000124818602ef00011e,
  0x2bd03c000a080001d080003508dc01005a03e064003224cd580072080019108001cf0109250066092eca70000288078064258014e29c7cc024208001fd31a728818c09017000042af9d8004208001e7103d4c80500801e1713a594802ac354b0005218d17c003008001cf01755c80c20804a0300c598829a0801b41000e24808e03ac680060069fa8002a01c494003c062fac0012b8fcc800de080006515d0ec80180860c59000054809008079b700bbec80fe0800293c8350080840803f5f0004588036786904002a021638003408003cb0f9ff08014109fd8001c734f10001e1e68c400ea080006d080007f138ea1000647ed3400360874bbb0000a8807e08004070587dc81401007fc00e40803cf10004cc800a080033b007050803c435a98023c0657200058080215f01269080fe0801c8d06a1cc814a02b960000ad43b140006515c40003c,
  0x800985001ac8802eab9cb4006808008e900272c8004054dec0032080026900d00080961ae27400d802c41c006608012b5009448802a91e82c00167e223800783d5d980062080d65d00019c800c04b2fc00d2108f0800120803a4b012844802e0801ba7000a388006d1d414007e2de6a0007a080202900c8fc81f00811c17000114803e081cbc7000cd080a2085053100009480b4029d340028365e140012080076d005730805a08008a54fc9148048024c3c029a08005930145f8807409cb035000010806c080946d0093688100372bb8020003d5680028080001f080013d2ff6e9002c1b99b0000a08006a34cacc4801a08014e300d1d8802208000e31907ac80060805cc900043880863bacac007e08092150032f080b201de140212353c1800ba01e19c000a086be0002c1510d800520801f97004254802c080025102328480309c49cc000c,
  0xf1bbc003a0800f171ba110803cc4e2e80098080006b0298d8805e08021410008c4800829878c00b2080066502983880260286b40016080011508002c5031ec1003e0801bc51d9b84805a01bd1003940805a5b000df8801408030cb015ac080a208000e536d79c803c0800cb300b734803a08001f3077eb0824e08000ad2b8a3c820e03cfa8003c0842c5f000060800e08000bf158b5480280815e1b00212480360805c29005958800206edbc005a080087141e0d080220800167080064900fbc500d4080023902ecac80de273568001663d41c0024a5cc9c001e019de8002c9443e0001c0558a8000c080420700063080aa41b28c004e177e2000a8080010d0dd77080ca03d314001a08020b9002cc880100801c8d07c75880f608012df012e9480d2080382100acf8821208002f5024b6c8034080a43b00093c847a9930a8009c0ec46000240802b69002418800e0800a390018d480100493a40062,
  0x549cb400360e9028006c0237c000300385e0002008039790012a0803435b338001a08015050620fc803601f2080010080028d080038b02a0a900545bb750000e0802a25003544800c080269b01679c8022081da7d000108805612fbec00160807e9b000a80800608001eb0494dc80b6c810b8006c0800c91013c1080162b4e2c0126091c3800900aa56800b408023030009f0809001d43000020804531000724804608009efc85380814434a98800e6adcd7c002a08000c1027038802a058bd4005208005cbc2b260831a08003290064ac80167d4d800014361118004029a768001a08006790aaa1480ae080002507482880dc0801583024ff080600800209220650803207621400342ba61c00da3cb09000d608162a300059480c808254930000ac804208094630002308004080042d01e8b8802608024dd0018648096acf9f000ba081adc1000214800c,
  0x6f3600036080089f0081fc802408019510c9f5480146abf94003049d6240024157b04004e954b80001608000c508003fd0571bd00b008016b5001e14812c3ff124017e08018b3080a60802a080c9d900818480180876f8700008481040800c8900691c80dc080013d016af480480c6da4006608d6000002083aa450000948060080047f003d548028080bc6f00120c801e08030e502e3b080441ed44800e20d4d0c0032080013708008f500f201004228d804001ca49b5c0050380d1400340804819000a148014080564d000f14805208003370050d0800c08007570325388050080850d005308801c0805dd300048080480b6010006022c3b000da080018d2bc23481865fa8f002200d53300042098bec0020134444000a49711800aa0807f87005884808a34ecd0002208187c004408002c502cf2480280aa2bc00840800755006f0c832c082c87300011c8178,
  0x8067ab0056bc803a08323ff000708800c61e780012c02f868003e080636d00385c80220d0c38003e1723fc002a0801777015f28802408f5c290000108370153630048010905000620800833389254802a01db28003c0285a00004080006d080009d02572900b408b3cd7000030801205390400320a5ae800100804be300a8188024081370f002b808096025e240026082298100092880460802a0104e5dc800271a748002203f9540042080a279000210801a080015d01ecbc80540800acf430f64805408002b345045480186cff8c006a080158f000e2880021f048c00a8080307d0066d482e01000097dbd4648308181f640288080a5c5002144803408000c708004b1018f9d005a08001670df098805c08001191142e0800a08003c701308c80560f0860000a0801459001164800e08280150000708010358a10001e099b23300002480780800ae5007df48072080090500bd008012201f0c001e,
  0x784130028003eb50002408010f30213a88026081ac95000b24802a08015b50018f8804e1dd214002ea59b10001807d880002410f2a8007a0802c2f00094c800a0801fa50339f0802c08068d1001ef8806a2937cc006ca52c64000e096710700001080661a55bc001808011690485548018080629b006c4c80a80c89240028262bcc000805a814002a442fa000a203056c0006081f0bb0015d080602ddf3000420801c810c4504802a19d768003c080080004e080398b00256c8004583e6c0050081297d0011b481d2081d003000348801805a3d803bc031150001878364000300800bdd007220800a01f134006e08028d9000610802401f71800220801ec700507c80a2081656b002d60802c851f08000444094000480805dfd027c30804a43c93c000a3ec208003808004250cc608805a08001371fcc6c806c,
  0x112454010008001bb01cdac8014b3a2b4001608000610bfbf880260800d8500248c8022083058007e13935c00780800409080048100bc95002008018431b709c801c08004ff07baec80720805e1b004080807409de08007e08d880f00004c812c26bf6c01901c17fc00ea08004690390f0803608045050188c480c0080091d0ab27c83e614b808009c4c6ba000e20c44c4002403447c003206a1300120080170f00697080900516b0004608031610281ac806e080286700672880282dfc7800380885f310000388084521b60007c08575930001c88006080049d0e1a8c804a01dca800d6b4a584005c1286e4001e08000830ebe8880640801003018ba0800208145bd0002ec800a0809a750001f8804818f6d800ce06e53c0070d8e97c00f0080469d0112a4805a026cb80032080363707f24480ac14dbdc043808005c90c017481020801a03061d588074,
  0x803e410029f480c2085118001c0800cc73727e0801408004d5891208804615143400240255840056080041b00c2f8803a040734000c08006c5004eb4804423919400341530fc0068080116300280c81f836d36c00ba08019a903bd2880220800125010c44808408083ff0034ec8044347834001c08168430009248152080028355067880460ddcdc016a50c73800be0800277013d9481e01000011080007f7cc20d013e3ef7c000240801d63135f1880800b4dfb300000880600c07a8001e13cd8c003652e1f000282b52400044080009d0546c8803416c8f002ea080006dbc24b480421744280058080b6ef000738805a0800a97002ab4803c08004c70bb32c80200800de519322c80ea08334fd000098800603a1e40036025370004c01f548004408012af0343d0800a6bed1c008c0803a31017d64803008032770009ec80942fcc1c002c08132f1000b5c821c,
  0x30774000e86a9f800540803ae5005060801c0803dab005988801208000df05c96480360801bef01ba98808c0640c00042080066519e35c800c3070b4003c36de04000c08005818f3c14817216335001460ff29c009608094670018f8820e03d95c007e08000351c7460801408015670038188070080c41f0009a88008b4a0780018080061179868880040792900060ca96b0002c0690380082080568f001e9c847002ef940076080066533520880020803a1f00182c801c080015108004a900d4f5001e080107b0336908026023104000c0804261009fd480ca803028006e0801231443254800408008e9007c44802c0806ffd005b9c804c080118121ad64802408025bd08694c803008d6c5b0000248060417fcc003802b81c002414e45c00f008021af0008fc82ec4236e400060800d8b4b8a00801e065ab4002408001610de33c806208048ef0173388036080098500b35c8058,
  0x5cf3c001604bbb8005a08006a300666c81620524d001a032537001ea2000005324c84805008019cf020ecc837201b5d800160d632c01461ffcc0005808001079621f0801ec4731c002a080004f08000ad421801002a169134001208033b9001ba8800c080020b08003d7029df1004e01e21c00080c8d1400361e81f8016e0586cc015608002a10244f081c20800d1349dd4c801e08002dd008750802873f8c000200801a3f0f2180805203f36c00362c72100042080043f02ebb480bc063db400a2096bacd0000108198458f000016651da4000674f658005408930190000608030102540004208032290068ac807208069490097088024391f5000240800af19cd548807e08007c90bf34c801808004e13114e4801266e898010a08023dd004aa480284d7da400184c5b7c001401d87c001c082c71f00030c80c6034128038a,
  0x802ec3000e8882240f91c002b8135770000a080080f041bbc80360854dbb0001b0801e023bd4000208000ef012bb0804608005f300396c80149ed824008a02b8080064166e00007e080116322a79c800608001f73a07288062025174000403ffe40008080390100044c803a08010f100b028803e01d54c003a0ffb88001a0800a9739ab74803625bdd800162d524401220800025072218809a08020470006fc8540084f9af00008483260803701005eb8803a0815d9d00087c802a0802a1301c920800e5b7a14001e080a0b70001e880060697dc0012ae4568003c080c4b7000160800a080029500e9f4805094b5440010019d64000628890000080800ae500e11080f606874c003403f534006e08027d1006040802a080038f00502c800a02f44800200800133011218802e080214f13688480027a5b88002408037c901817080041b3288001a,
  0x2d667800601222f800840277b0000608001eb15c98485880388a4015e0800209007f1881480804c1b00d3988074028b80000608008ef03dc648024080af330001cc800a080004f080018d03fb8900200802ce1000d888046080115907c92c802004303400b8085b64b0000e4805c080366b00085c8046372eb800c6080ad3f00066c8020080d261003bec801208028ed001528804c0fd3500008080cf6d0089c0800650581c00ba134bc000a80f23b0006608012af0047ec805e0d7fb80390033a68003e01ba7c00e808000f10d30448114080043f00fe4c802a08021f1022c80805031982000d208002f5007f7c803c0801c270013cc804608003370054a8802008046030019d8804208014450019b4803a08058d5000c00801a080157f176e3c80060f80c0003008527cf00026080701d628000b602bed400460948c570000188080080023b006a1880e4053bc0031c0e35380240,
  0xb0b8780066027b9400a808001f7080052700ac450162d4ae2801500800049080022328ba69000862eee8008e082e5b50001a4800e089d78700007080ae02cda4002a081380001c1d41f80042080115f004ddc803608340250000a8801ace521c001e080015b04cd98803c03c530001008008dd1eed3080263e7fdc005e1bc228003805fe28005208001b106f50483c203d910017a080175d0136b4805e15a50000900805213004f20800c083f6bb000528801e0800abd00fc6c8044080008b0837a4806a08df717000030804409e48802a608064390028dc805405e7fc00420800a636b4d1080ca08000610800277025aad0078083ec1d00036c8012080055da54c68801e11e20c0008080b50f00039480040210cc003c0802ccf02c214800c081e5cb0001ec800e2e4fa8000a080107b0d5abc80060840b0100010880300863a4900004880bc208af000180801bd907612080280801a7d00a3b0803c,
  0x94e0c3000030805a08001d300e88c8030b4de6c00020802c230141e88012056d74000c08325630000c4801cbd1014001218462000140514b8007017ab88000e080013711619480240f0adc0052080c293001c50803c66922800a80801147030c78800e0800ac1004384803c08000470800097591e8d012608079b1004a6886240800949010ae081c2242764008a081b257001a788042168f2c000a080d49500783080360350c4005a08127fd00021080240374280018080005308004450415690048080a8b5000f78801e080c46f00030c8018085844d0000fc800e22d980002e02f94c009c0800b11016a1c803608aa80006204ca74000a36abd8003c6f1ef0004408002c5407f18800a407e8c0020351fd4001c080083f0023dc803c06f9b4003609b2c801ac0800455003a60802898d330006c08055fd0019c881bc080088303aa40801206ee440012,
  0x267e14000608009eb00425080240803d6f03c758805a080089f00c9a4800a0823cb10001e08066114dbc002011dc34004c08009070470048078080005308004cd0b0e1500c601df40002a080f5fb0006cc8050080ac9d000cbc81ba080077329f05882588787180002123434004e5b9e980012080b9dd002bac801eb314d8001c080474d00e49081e208013af06438482be080026b005ef0823a7a44fc001008045bb00123c801e264720000c30000034bb568802008101ff000248806608003cb0180f480040813b790009cc80201994d4000a0801aa7005fa0807208a18c00140ad954015a08001b70800259052da1004a653fd40010082119d00099c80981fce5c00760836cad0004b08014080018d01b2d88004080856d004b6080180fd590007e369a14000e0ce318006420e4700096080008b2c8a0482e40462ec040008010c9002e44801422f1cc00a6a8c10800cc,
  0x8008154b851080360322fc004208000c502b4208010242f40002408005ab2a154880080c612800160fda34002a544c08005a023724001a22550000be51e1fc013a01f7300046180003518177c801a0449b000ca0800ffd0a2774800e08001858463a080280387f000181c8960005401e648043408051c1014c90831808051f7003ca080dc107c28001e0800c410174e480680221ec005a08017c90027b8801c032bb0006241cb0c00d60801e2f0009c0808a0800d8502f0c4807a080047f686e18800a05c67c004a02633000060803bd7012af48004080afcf000534807e080016701710080263619340012123950005e08345d3000084802404257c01080845b5d00006c82e8db864c043a0800dff0926088124080009506dc50812027d7100080020ff0000c08013270147588012087904002e1a1528000e,
  0x80018d01a7b8804c69b6d00012080130d0037ec807226827800e40800557080079d002ee10026bf3da4002e03787800360807ed30002f4801a0801a1700357880300893f010000f8803a0800ddb002ea483de081432900223883b402142000320808c990013dc800c33e62c001c080009d12bd24801a1348e8002eaa1d74006208009fd004138800614a77c00300806997005954800c08020271268548040080305b01281c8072080174103c810801408003df0167a880ee08017e90033cc8036080138101410081a00800d85013c4080824795140008080047f201134802e0800fa700d350800e08002390214fc802a0343a00012080c623008abc800a06e35800680804b59000518800c08a011b000040805e02fcdc007a080134f01ad108462080074503a81c80d201aa3801d408043a900050080220a0b1d500000c80120803497004398806008efb9f00004880140802363000830805a0803a2b001b5c802e0335a00068,
  0x80b27b000c4c806c33d564035a08001fd0183d0802a0e2f340034446a6c004a080044f012b808016117204006e08004e108007ed003ef9000c2cdfe0000a08006cd00314480a808013430a260c80660809497000e7081ca05062c03340802519004bb4802602b618000a0806cf500225c80ba08016cf04c9e08018086119b0001b0805608699310000bc801e0800f4738d00880460800da30062c480180809a6100a284800201f4c8000407f6800026600584002e0893e8002a0800c071fc23c80785f4f9c0008029a44004c0820f830002dc82060802e1f0afba081d42398a800b408000e30424f0801c0801b65000f18800c1e4380004e136b24001466d5d4002e780f60009654fa14011c08006a3065e54804808037a903616480c008001f701e46c829e020f700006b2c28400140217fc006408000e508000f118960d00023d60d0004601b2c4000e,
  0x80006d4502dc801a08002590d197880180271580030795518001e73f6040096080026b00f7d081bc7662e801e4378a50011c080132d0b981880dc1502a0003c0e7768000808196610011a8804801bfc8000c15eef0007ebbdd5c005a0baa40000a04223400480840f6d00006c804803839400080b8ad40012081c861000668801c0d3b6000362d8fdc00baa167c002f061f1200154076638005c080877100f080801674b3bc00303b8ac4001e0808edb006af8805a09410cb00000c82b403445c00f40800f6b004014803208135e50001708028020400003808005770b70b0800a080052f160f74805a0800a4951e448805608000b50ccb3c806c149d5c00ca0800bb78cded0803c08004a9890238807a08045c702eef4801608dac8003c08005e70056a080143e2be8000608000f1080015b01192d001c03200400ec,
  0x125514001a080b087000cb0804660a3a4009c08005d17306bc8072080014b00b3e8819e3418d400e408011590b74bc80322d08c00078074ef0000a58d7fc0332023fd8000ccd03c0002aadd884001c2ab64c004e0ea2e800320801d4b0e5fac80d8345fdc01660800a3d06c4c8801a08095b10002248060094454007e39fe68000c08002f907777080c60800577807e2480a205bbe0002e112944008c08016db0107ec805e6038700020071810014e02346c000c080010d08001a3020d3d003e081742f0023c0803a3fa0d401b0197484004e080006d0537f0803008000831fe570802c080179f0043b884de08001af050124800264b0b8003612542c005a1cad38000a08c9127000024804e0808c6f008e68803008081df00b838802a09f929500000c804e224fe8006e03500c0048080103d096074800a081df89000a98801e,
  0x1cfc9c025630bcb8006c6cb9d00002208ce4006c3507bc004207cd5000185ca0a0005201cee4001e0800025080002951b1c1008417da08003c1242c0006e19492405320812efb001500801a0572b4001608d720006e08003055965b4801603d698000807a82800041f1280006c080b76d001278801402c1800016042dd40026048ed800103a3cf80050ce310800186e69a800e4275dd0001e0801147023b54805408008c3004c6c80040801c3300312c800c03ae6c00ea0800dd5017aa8800e5975440034080346d057d8c811008028bd001d2c8124080132d05b71c80541f9c8c000e0804b43015b98800c02f7500028080193101956080720800df3488cc481be080232702960080ae035ddc00ea08002dd3aef50815409281cd000018802047eef8001c0462f0003c08000ad01d0e8805a,
  0x80096b003e14801607c9b0000607199400320800071080013323348100460810cd3001f2c80542ca444003608004c700486082c00807d3f00086080640800ef916ea98803e0807a5900040480220801025589a28800c0675c00014080145900b9c8800c4e5c8000d0080033d22c4a0801256d5f400960800115080013707b871003608013ed09b43c8062080018506e3208072081ff1b0014fc806008509a500008c80544132f4001e086d8dd0001e884064a5ee4014608004a3006040807c3d2888004a03b1d4006008006f700476c802835958c001a022b50019c080046908008410049c900da06f734003c6cc76c000a080246b001338802608191710007cc80540abab401200b1f940046065838003c0990c0002a0e45c40008080009d04874c80fa08005fb01b558803e09a45400a6080071f078420803c038958002a3708fc0048315a14007a0c6490004e,
  0x8000ad08000df04fc010054b564c801bc02bea002b0054d8001c4147de8011e08007d32c385c8006080092b003690801ea74bac00320800a8b02a770802216bb1c00200805fbd0009c4801e08076c300041080ee02982c00360804b3101a598809c6f1950015e080250101055c800658d3a800880800e87041d48806205842400180b97dff000004802e080037770669880060800709036564801a08001fd05e1c880520837e0500009c802001f6fc004e0802983000f88810008004a94e3168845c97c350009c08000e933ad8880080800c5f00317880340802b13015180803224e74401ce05278001d408000c50ac468805205ae7c004808032ad00bd6c804e279678002606f5a40072080abc1000178801c08012d12b88a0800c2741e8009211dc440058080ac45001bfc803e08037f3003458800c080356f0237a08006063b0c007e082262700038884ea3408e40014,
  0x197f40018081a00500054c800808002230df804803c08000c708004250128cd001c097a94002a080001136d80080140800a6f019e38803416851000240800fa1085ff880ae195d8c000c080018559fdb4801a080399b002f8080b2080164f164e448200080303b00d7b4806c10d6ec000a314310003c02e75800487bc438001880b8480068051bc8000a08035d501320c804208056f3001d708044080c98f003e98801c3f5d9000140801ead005de8801c01aa30003605a174001e08001c101d328806e080001f10b2b480460803dc9006660801208005bf015c0c8096080023b022dd08018080163906426080780304b000180802af1000540809605679c002a0810dff0003c080f2099865300001c801208342130001b880340b5890001ec1998c006c085369b00003c80302556b4012808003b90459a48088993aa4001e080004713c2c08072100003d2972048036921ff00038,
  0x802b3f02b2c482820fea38012a0a5714019408062830022cc80240846469000224801608006a1004a8880b6291c14000a0801807002fe8807a10062400e210b300004e07b27c003e08991c300002880040800397023a6080240804d290028c8803c080850d000d208002080136900361c800a0805615000e5880203f7af80040080556702fa48804a080038b007c948244026cf4043a08f72bb00005880120802fed00f7f4804c080060d01bb1c800c67a3f4000e0807f39017dc8807c041f7000020d6dbc004e1d14d0001e09c378100001c806033646c003a08006bb016a4082640803cdd001c6880d8080002b08001c91f34e9008a08002d7005304801408065a50004dc801614c3a00026080083300313480220819787000090802408423890000d880a2080032901ded4805c080109d0019e480160800d1f0047a08014297aa800f00e853800720802e85003ca484aa0800b03001520800c0387280022,
  0x1d19e00024632a680016019a94006e08004a3059090802808007f7048d808080080017f0d4f80801803bbd00012069ddc007e4c7bf0004008012b300105080080806949004060803408000470c5298802a4ac67c0006042e2800660801c2b024ffc8008080102b0015a48094082cad70001ec80200857b4000cc6130400460801511010530800615cd44003c0800071080022d02cdfd00fe082150007e0bcefc01c8023d14020208000e92166608248080062f0046d0802808001a51ee7008020035ec0004c08021dd003f4880c808006bb038e2881540805dc7003b108138033a8000500815f430000e080460cd38c00120b08b0001e033edc0012be8e1000141251b800780804c07001348802203822c00380806e810047e4800c0804337001cfc800c080303700715480fac8e6e000b6080085da6493c80cc0800b6593566c8088080151703450c81d0,
  0x800137018d088096080485b0031ec801807f524001a0800f6b00a0788034080127d1ddc00800c0800371b7fa3880060eb0140014080539f000f648048ac17f40052084e87d00018080300800d795fb7a081820803e2300748c803c3d9994002e3355080030745b7800d20822bd900015c8302088971d00004082dc08011d1009fe8800a0800e3b04962c80748b423c000c05fda400706b55fc000e05e2c8002a080096b05f35c801610b43800b60830cd1000484804e0b61500184052ff8005c080281b001df080160804339050c64803841bb94005401c8bc0076245a0000080800511027dd0801e0801fff00373c800c087fd15000074803a080001d0de198806c080004f080008911f7910002080050306b4048082d22058026408016f700a080803c08339130001c8818604094403c24f7f7800760801a11000c548066080cb3500024080081f4b1000101ce7500038,
  0x80050900ac50802404fb48004e08c272b0000248020083ad8d0001fc80100813b0b00012c80680cc850f00000480b208007ed3ffbe8803c1815c001f4a1b8f800600813cbb00054881140800d87002ed0800a22b8f400120805e39019638806008005770b98088098094147f00002881b62d3ba402285a7c24028e080259f0010d0809ac576cc000c09e6c4004a0800eb7009c10801c5a0018005c386720006a0965dc002a080001708000711c684900060557c400061eaf20004e02352c00aa08005036376f0801c09e1d800307fea08004210fa1c00b00822895000154808e2e5be8000208063eb00a73c82341980dc0022081473d00076880742db9c000660800ffb007954848c080d5f500065c81aa0800e21003d188052104a540012080013dc597c080de0802185000bdc8012055aa000320235dc0016036930001e080166d023cf4804e,
  0x809b51007f8c805661c13800040800be11cd640801a4bb18c00ba355c28000c02c200000623108c000603c90800cc0d8d70001ed7b1d400282c940c001416a62400160800239adddb080480802479041d6080b44783380012080004f08000610dfd7d000e0d8a88001008082f90095888078080a0d9003c78808c369bb00264b14258012008001a5009e98812a0801597000aec8194080101f00163c80fc08051cb026d7480120808d01000470808896e16000c20b7784002a077c080058080184d0b3568801e08004cd071a6c80060805d550008d08084080c46100025880d202d474001e07c8a80044022c60007e08012c10017a480880804717001be4813ea46b9801b802e348010e367b5c00e809cfcc00f2404a08008e169a64004e08009c701e060824e134e7c000c0a03dc003030d684002e,
  0x800293470f0880ca044b2c004e080438d0094f880560801d9f00e2c48048a56d240124080649f00068481a0080501b0033ac805a080048116b220800c0805c47020648800a08016d31cb024800845c91c0070a5bd9c000e035828002e02b1c4005c056494003a080664100726080de6c728400805f9e3404b020220400c0081c7d100122c80241d63e40040080283d0ae60c80120800469008c2880360198b4002c080254f001604800a0800ec300c24080200808d23002a80801c080028d09a878801e1992fc0006a1790000f608030c70006cc801208081bb0002708188025b20001c1ab068010408001c908003df0329e100c45c0e08009c0c53a0005a0800925001cd4803c080210d00182481c4070d84006a080048b1cb6a880687ae44800120411a4000a080139f020c1080bc082abbf0001d880520800c6d037bcc802a1b5d6002f40810d1b00082881c2,
  0x800bcb00e0dc800809ca5401ae05af00003c08000a32d8a48802c0801f3901bcd0800408011a1132228800c09597000080800125255200800608024af01b8fc804e0d2d1800060805bfd007ba4801608013930299a0802017d32000fa14fe5c001e01ed500272085ea8f00005c806a080011b0af9c8804408010af001430821406d3680212080277306bb6481b408cbef100003c81100801645000b8c8064080004708001e709bbd5001a08003a9023660800a0804b490023ac8006549780001a0860ec0016080130d004320808008000e50ba860802877e2f0014008000174440d0801c080089f015258802479389000c85a28c0003a08003010e4e6480660522000044082554d0005a880d00e2ba8015808057a101d91881841234e0002a08043e10005ac812203f4e8009a089a7a700006c8002082f8fd0009b0809a0804723000f2480a4093fdc00045f4c9c01040802e93000be4801e,
  0x80006708000e90b74e100021cee6c0046046350005aa3353c00a80809715001e6c8050085a21d0001dc80dc08af4e1000024820683c0480174080020b25528080d8084cdb7000110808e02bd7c014010b134028ea09e88003c1e3aa0004e74a524000a431df000125c55e40044080ff2b00088c8010cd7b8c008c24b39c001008063b3005c1c806c080177b16fac48024081072900072c80180800c77005e44801803a46400242ad164005404e18c00260800059080016704d8f101a20290640092211d78000a0805a1f00702c8054080033d1365e480363bd72000d80808c8f0026d084c8080017b0800233066721001208000970800139107cdd00500802029000d0c801204a188002e08005171fecb480060802a550b1f30801e6b691c00f827c72400607b84ac0012080006b30c200802a0807d750020fc806c08224ef0000a480de0803bf500c778823e0808bf700075c8018,
  0x385d8004808008bd004538805408002d70c6ef080f683a00401ae0804223000528801e080112d163bcc807ad10a5800420aba94015a041c4001be1fce1c00347735ec007e46452000b4693b28000682b71400264ecb60005808007370b0310803002ca30003c0349f800021faa2c000c04b4fc001008006fd002c64800e0847d3700034080240800617106ca8800608015050010ac808a0889b87000038802e090fb400a40801e71003a4c81380807e430025fc807e088b9670000c881f204b044001019f6d400063dba0800360802cdb0710dc8024081eac70012fc80304ed0d400845f38a4000e0800b4705d40080ba0803209003b9c81c008000fb0206c4800e258d3001c2080080501e13481d208006cd01b6d881920804be90063248008080011502215c804008037d5015fb4800608009770079f880320801253001724801608023530083b8800c,
  0x802159000a9c800a0808a85003af880aa083f8dd000044810c08000e94c6c7480f0080011508001cf01854d008c080015b0163b4801808001d30099f4803008012cd002554804608015bb0649988188080062f034f488076085fe6700008480260800eef0124d0805a5a440c00fc88b8440052985e00000e081f85f000f7c80183b230400840800067042a1c80be08004bd005f1083021d829400280ca7dc003008016cf042894803c08001f30531e4800c037aac013a08048f7002068802a0a69b4004806f6ac0012088bd0009a46908c027c03f1ec011a080189b074af08030197850002c080e1c1000158809c1a9320005808001bb43f3b0805c0800463004d088028080009708000ad112d59002008002ab080035b006e090012154064007009648c00ce1c5748022c2f62b00018143d000014080f773000d2880220407dc019808002874b0ec4802609c397b000008803610cba40042,
  0x40f308005c0d3be0002402c9a800240800cb3096ad0801c23db2800140801bc5001930800c0c2fc800cc0800335009ac080045501e80006033e3401400831c5d0003dc816cb65a6404bc0909c63000024800e0800679019f40805a080ac4f00174480462ac1800002d2c5bc000a6db348008a08077210012b4800e2489f8000c08ddb61000020805408006414c0e388004080006d080021d1623f102a008124b1000f9080427d373c000c080ba07000774807e3fbb98005008097eb000ad88006080003508000df09b6850010445fd40020681d9400300800b7b129a1c803c080008b0480448030081c9d3000c7c800c80b7a4001e080adf50019008054080017b3db7188028084b043000378801a08012732071dc809665b7d8000c0801cb50016908006080b7910001b4811a0805a7f010810806c08004fd18c5c8801e03fd2400242ee70c0024080227f01552c808a0800151032b288036,
  0x8420f70004b080da50739401cc0806ac1000dec809c0830ef50001ec808c09c06405fe18d068007e0804fa9002fc48054d16c7c0020080281b0767b4800408073810106ec801208c83a50000188042b2b12c003e0800b57009218808225c59c00020800a670485c08006081c2a300011c80240800f471316bc801e080006b080007151c671004c076908005c0d1ea0004251376400460839f3d00039080500802fed000a9080480800f171900a080a8073f70002e1c0eb400fe6cde6800340608100036386bbc003c08269ed000174801e08018370312f080420b3a240072073038037a1b3e3c03e85e7214004208003552745c0800e06fe24004608bd76f0000a8801a08001615f0f3c803a01a550000208002b300913c804608004fd7b282080660da52c00740803b9b001114802e080013d00ce10801ad67eb4005a8a9788000a0c2844001e,
  0xd419e40054023f4c0012084c04b000090805c08013c30036288166080c811002dfc811457354c016e3a6ba802b20dd94c004a0800abd001c308042686be4002e08004190285f0800808004c70c0740800c9b48f800120a2ca400166f7f9800b64c3324011e0805cc3005c7080e00d6ff00082080091d00375c818e01bdf0000a080063d6f471c8014021f340016235638001220b3a4002c08036050128fc804e03aff000160551c40042080005308003fb096d2100a401f8e8010808002a50112e881a802422800c608003130066e4812e11a31001060802531003c248104092d7c022008004fd01119c81280800305080038b01d74d00c6100000d73c9a0800a08022bd000bc4800c0800f0b0074948006080085d00a398806e080a4ed000a6480220359280006c5e284000c0801f49000bdc8008091424001e0f21e80126ca2c64002e,
  0x466944033609b0a0003c080001108000c5257179000808017c90026f8806612bf9c0106a581c00282080405d0007ec8026daaeb000244e2a98000c0840c2100037080120977e4000c3aeb5c000cc08354002e0f7c20003c0802c81007d8880203cf398001c56ee30000e0d77dc00242eb934000c080d4e100017c804008c5cff00002480260f5df8003c029f300012080b1d300204480c0080075707d71485588e3ce4004e0806e9f01a5c0808e08000ad08001f303bde50012220500000608035810266dc8054080010700da7c801e01d490000e0abdcc005808175130003fc80861c6598002428dc50006c08c15a300006880181b2228002e0e2ecc006e0800a3d0019d0805a10ddc400de08003010229c080a240141400ca0d0a88001a02c18c0028046dac003e034898004c08003b3a0d1f0802a,
  0x2a8a0001208004a905afe4800e92f12000460800883004b24808c080169f005ca4810006b7cc01fad6e7b8007c0624f000d8080491901ab20810a30e5e400ac080dbf7000ad4802a475b60002608547f10001b48012100004321d450803608011f5055a6c80c64cadf8001c08002e714eb008054080153d00a608809c095e200170cb2cc0009a080607901596c807803d17c017008298610000dc83900807993000784814a080254f015578800a0808995002d24803c07977c00025d2098000a08030e5000894806202392000100800c8940500080201dccc00022080006d08000b30ab60d00180800c7324bf7c8054080e095000fe480240800049080013903df45009608003552ad590804216a46c00060804eaf01da60806211d61c006008118c90001c4810c08008db3cf66c805a34683000921de2a400d6080114746428080300800397021de0804408ae38000c6e3480003a,
  0x8344cb000234803c0800d3f0011ac804e0eb5f0012620460c01fe0802e5b0045a8805603d2ac001814d68c0022080116f006138800e03353c0172081a70d000558844a0800821006cfc80d4429f04000c08000590286c4801e07e4d80006081d42b0005b48022081cf4b0011e8800e08fbd3b00004c806465427c0018086fdff00002480b6081045d00069880360c1c04005408018df15b7a4800a080011b080044301980100240800f0b0352f8807a1133fc02160813b11000d1880c40800083062250808608011e7001e5c801c053754007408083d50007c4804625819800480800277012b88803635be9c005ad7a4980092c9c6c40186084739f0000c8831608001df8c80d4806e2a82d0004808000c51f0760805208001cf01317c80180801ae3005bec80020801d69006ec8803c0800fad1aca708004080ada5001548823a08007513c7824808a08006fb224a0080e657f20c01140f26b40016,
  0xd6a1e800108cf178001a44cdd4003408004e10bee8480d807e4a4000e08061cd009ee081e0080cb53005b6082e60370a40038080551b0018ec8034085a1c90000cc80264ef4d0003a1c8eac00020904b7f00002880ca0800cbb72e7e4808c08759910000ac82260800b1503e400802a080008955afac80b408008ad04e324806808005cf00417480160231180012ab0b64007e08013af028d5880f608009a9014a3c80bc05045c0016080161300877880200660c8001c08007f705802080026e5a44004ebd2180006408018eb043e188216080069d002e74804a0802ee705a41880526eb64400bc0804ea10018f4802202557802b27db17c03aad3ebe000184d4cb0004213a1640012080042501bcc8800c4adcb000660ca5ac009c39cb84002408013df001244800a3e1c9000560800c730107d4803a12c270001a0800b8d030f7c801c,
  0x80001d5b0134805a0800de70032108014303b38001017437803860800bb90ef6ec818608010c107c030828c082d0fb000678804e080521f00645c803808043eb0064248016080005904dee0806608018d100195c800631cae800060800527002d6c8050081816d000e84801e0816c0f000620804208000c708000fb08bb650064080b5e7008c648032080065b00edd08022080015b080022d06b0650006080142100f5a08008019f700006080105101d42c8088080a3ff0001a480aa0819517000320800a08005d100461481b877540c01420801795006a98821c27dce00410cd930000240ced9800160814d790000b4802c0f250c002e08001a50569288030080028d29cda8803c08003df0e190080c209035c001007752c00140800c77044254805a08065a1001580801808000e50800137023cb10046147fb4003e080267b002578807808016b5044a5880e404c0d0007608012410094d4802a080c4990006f0802a22a124013a04aae800f0,
  0x802ce30010e080a89cc21000240ab9180012021a14000601b768002008134510007a88028080008308002a50de0a900140204e0006c0800c73008ca88060d08308000408000c1080018d08e3810036080016f066e34809c0822b2b000c84801e08005cf00e520800c08007d30b4078801209ba41100000c803213b700002208000950800257045ef5000c0800ddb013f2c80800cc489900000480580ff21c00ea3a2ea001bc285e58011a2603f400985cafac0064082c1400ec0871cfb00004482860800e5900349880c608001cd53f2bc81b60805e850050a080f002b5c000080801ad7211db0801824f380000a08011fb02105480083ac4ec00660c455000060809bb1003db4803c080e6f3001a6c800608002ef19b20080ae0801bbf000fec80185024e4003008014990012d4804e66f728009a08002231cf6a4802a0e98b000688ca860002a08214c90005b4815c0feb4c0088,
  0x888c6900004480284a1234003e080092f0c8e10804808632a1000200806008046030007c080460802a8b07761c802a11436000a208187b70000cc805a08002770e0e68801401e7c0017808108050001508164080b5790044c8844a02b49c001e0bb35800340801d6906219080060802113013e848044ccf7ac010808002c5017efc811a02f438000407ac70003e4991fc001603f708004421a340000a081f46f00012c802a3e2db800660802359041e2c804e0e9a30004e080018508001df0ad5d50096080026b00d5488014080cd81000280801c15e478000608266f5000abc80d208f228b000048802c04cac000220bc34c0006025c50002a0800acf001b6c805a08099fb000f788068081d61d00090880a001f638002c08001510800175135b810216351d0c017a0800e57000fa0833608489df000374801c08002ab1dc9648012213558004245ee74008c1624e4002e,
  0x105eac03bc0a7944000a01b390001e068b440002085fc57000050801c0804b85001548805a5067cc00324f2a60000c093328006408000d30800293053e810084080b9630099d8801408000a708000fb04d091003a0852f8100003c819a0db3f8001631353c002a080008b087c4880146e0e00005e080c6a9000144803208001a501696082044a06380022080032983351480480803a1f04d88c81c499becc0058080062b01da24802c080899b003adc8040022ee400140267d4004809b55f1000014801e0802221003200801c08037010022f880740828ec500022082621485e4002c08049190007848004437274009c08182c9001e9c802a02fc1000e032423002f80f918000380801ca315d79080540800da304d1c8803a0803d1b01d994806008073bd0027e4800e082719f0009b88024a0d15000ac080007f080013915574900ae5b488c004e08000b512948080740f2f78001e,
  0xf3574002a0834c8028e37295c01ae40b0900242080090700226c80160800a99002460801808005d10027308018080013902ef8080421daa140002080011953559880900803e77000ae8804208019310a418c8034080058f227e5c802a0869a99000108801208002c504e27c802008005cb073b4c806008005bf86de2c801e080254b001d38809602e1bc00122870180160097518000ea7fc14004c29223c004810000530b84dc839e082641f000068818a08207610000848050080cff100032c8084083e71700025c82a4080110b006b94808c6b86cc0018d2e29c003607c9f0000c08000fb0800653024dd9003a080115f00e0948006134bf800aa082d6a30001fc804c0800199080094f008d55001e08000a708001a50d395100302b9290001e0800f43215394801e01aa4800b4082218d000150803c0801cc9000e588002080406d00355c801c08401450001bc800c08003fd0104648014080112714ed6c80c00800f2900113c8280,
  0x17fdb0000a0808047007b9c8036080366102061080965d084c000602c838001a080137b0c8e9c800c7ced0c0024b2c6240024089924001e08048550022c083c0086555d0001c08088d70af0001201b0cc000e0802303004670800a08555400500852291000044801cd8525c002008009a30c942480480b030c002203c330012e0879b5900017c83720a647f3000010811a04f5f400280d21ec0062080682d01c058801c080003508000f108f9d1004808000d33e3b20803c080024b0372188030082ebf1000168801835ede80008080004908003371112d9003a0716c4000c08154ab00039c801e080206500bc408026080112d13d47c8046080039701f9c8802002268800107b1278000c08001b1153ab080360805855003abc806808559610000bc8006080b413005318818a053484014608063d9015f28816c08d5d0001e03c6e4000e0e0e280052030fb4002c,
  0x64110000c0800191540498810e08011830187a4834acbedf800520610740068080092586602c808e08024d70082c880ae04b324015e08006854d7800819e94f0f401560800cf716dcf8801e08003b90800449005655000a0bd588004e19c944000608003c7080044300efa100380ec3b0001224b84c00168efda000300990000042084534700042c80505384d4001e08116950019608088080042d0091508030080024b47f430802a0af974007208004cd01519880240818b350000f0801408012bf024658803008009eb0017f8802a021b740034ae918c004e734790037e080038f0a89b4804e080091d023e08802a045c3c004a08006bb1015f08066080176300ebb4807c06f11400e40806f7d00ad0484ec02e70400120807ebb003a988044478e4000221291bc003808002e724350c8006aa5e800024281f18001808026c900299880066de05c0036,
  0x80179b05f5ac80222e15980032085c9400124c9a5001a20d134c000c10110c0108080035f024ffc8030034764000604e49800240804ed10111908036022284001a080386f0004d0816803cd60001e0801b2500d48c803a081e51700165080140833a2d000298804e01976c005e081a8630017d080120801f850009848012080213508d1f880500802e9d0042b8803a0801381062e74802c092902f00002c806a4b0b880024b99760014a080422302a4ec834e0801f6703e490810202ae6401a4024d2c00b605a57801080800b1b002fc880062a862c000c1adeb40006319fd8002a02047c00341775c4000808062d700c5bc805810c2e4000e08608f50000e080a008006b963282080200800f31001c60800401e79800920801367027d348036080020902f8d88010080087100b3e8802608ec10700004c8016aeba90006c08001c17df0888114,
  0xc8280005428b0a800540800071080047f029eb1010e7b63cc0002089c81b000050802a49d7740042080645d00090881240812dbb0013b080b640869400641d5f8c000c080026901f854800608016cf12fe58805008000bf74925880543b1670013008f2aa9000030804a08004cf00721c8274c385d4019a0801b3b020bc0809a08002410b229c816e4762b0000808173110000e0801e0234dc00c401c35c00d2080174103f558801e151c44002c0837f070001e48016119fb800260800c11577e74802a02a328010e080059f0800685003ee5010e08024d9000820805e07886400500818739000874805a080b76d0020b08018198be0001008004e10039c0801e08a45c001e08005179268388008080f5170023f88024076d3000040901df7000018801e080159b001ca4809c08006fd0c58d48018053d84008c079fe400f60bffc00052080385f05c094849a082b89d0000888096,
  0x801993000bfc80a20ed6e800ca0801777000b94807a020ea0008a080249b01aa5c80c0080023906a3ac804208096fd0001b880280802d890016f8801801d89800060879240096080a0570033908078080001d0848a08062c608d401508fd77c005a1c911800405d934801560800ac1001af480bc9d31b400224a9460004818da700024646068005a089f1c01c4080095f0018a4810e08084910008b082e0036630009c08012df265428802603d6dc000608002391758a08024080fc6d000338804c080020908004a300c30100f0081073f0023a080fccb6958007408002f90056c080060785cc00240916cc00820800095080010d022a8900363869ac00060800abd0834f0802c0801c4f008f6880222844e400f20800c772293908142ba491401dc080251300353c813252a0b000a601dde400a208544000da0801615001e14803608054910016a08010,
  0x807de900e74880380b7638004e08002a15cfbb4806a0801025000e58812808000c708001c92188d900fc080052f004f3083cc364a1801a4080b01b0021d08078080017b014120800608012cd00ee8480a04c05540012080944500bc108066163dac0086080963d000ce88118080420500088880120801a87000b4c800808008411ed46c80160800347060fa880440800649048440808a0467d4001601d100003c08093430009d8800c089578500003080600800eb92b60508024a19ef80006080011900fb7c8018081b5ef000204803004a16c0078097541b00002480241ad5f4009c0802cad01cf4480263b1950010e02d86c008a08001670380e0802208000ef04adcc8270081248b0000fc819a0bc7b8019e9b7b8c001c09aac4007207a790001407e2f8001c0801ebb0ed630808c08867b90000f8801602e494008a538578003c0800067080010715ab01006647f01c00740800b47001bbc8030,
  0x256fb400ee3d72c800121dca240006080199300208880240b3b50000e080a3b700065c8268080763f00218482880800f9500d7f48090080141b277ddc80440800653017d7c81f8080172302058480a003845400560419b0006c1b9a5800162574fc009e080023300b050800c0805b6700692880040800eef290430800ed3163c006a0800c2502d4e0804e080085992295c802608005bf0395a880340808f3f0080d080120800edb0084e4805a08002ab0560b8802a04b84c003808035170064cc8024116f44001c11cab4001406ab34004c080035b0487148110080013d01fbbc83acc087e4003e0800287ad7200811e080067f0113348362d26b0000121b059c00243ebbdc002a205e40007008002f90800359008b21001e209ae40132080011b0aee40803c0b086800360a89240020081675d001aec8024080006503f8a480300800cf11a11c480220800a49002910800c,
  0x800293006aa4803c08017f50373d480260800713002b1880224239540042734fd0000c08001eb0ddb08801208001b102c034809c08553f900006c8036085b1ed0001b0803608000e389534480260848eb70001b880580846e37000318817c080e1bf0035b080de1cc67c000a08000fb19e24081200a3b00047a08002b308002bd0138fd0006080002b080079f05fa0100140803481000488804808000e308001e704a9790006080147500145c84f60800dfd43f590801a0805281037664804e13dc80002e059f640018048b4c00201ad3d4001c1e4eb400020209980018080359900c898803456c1600012080e189000444802c0bcaa930000048024080325900113c80cc08112ed0001ac801e080215b0008a8810204af740004a488cc008a0800ac13ed2b880480466f8005062df98004e082ead50003a4800a08001cd0f3f18802a080d643002604801a08048a10094c080fc080011908852880c003a3780100082b9090009d88002,
  0x5fc1c00120504300054047cb800321c1d3400061390a800be08031f7000f6c807e080002b08000350a6081036008003c71cca40808c6263d8000a080e851000d8c801a5bb9a000400800493091020803e0800053197134801e73e99801c608005773d3764815806e5fc0190023f34001a08a46a70000588010080042508005cb0072d90098b8955800280800cb5002bc88006d4a6cc0042081f90d00013880246b30a0003e1095bc0006171c380054038390000a08079f300078c8042021a08001e06b8bc0032080a6cd00038880840d3130004e080cf370006dc802222791002a8249e800276080916100023c81b008e78b100004c805a686d80002403dce8000a080cd150001a4802a08064f100fab0802a1fe36c000608053830022b0804e0779f400840a233c00080803e0900119c8034537d5c001801dfdc0024,
  0x802ce9012d4880104294f80024080fd8500081080082f02c0000a080b2f90003e4801207ad78001208000bf073b2480020800133080025f00fe61000408087bb0062b8802408007db0197d0802a01cfbc00260398f0001e08000ef03aad4800c08021af01f2dc80ee080425b004ec0800e080078d0c309480d2032f80009c09c8d8000a08001e7007d64800c3536640006080392503429080360cfaec006c0801ca3000c6c85a80800bf500316480280805cbf00063c80720803ec90021d8809c080178d008a30801e080cf7d001d1c800e0dbc380024082536d0000708018084c8410000408010394aa00024080d0850046988042089634008a0817d230005408014080012508001df00c809004c0804393019f80802c1678e8015a080da0b001c1480fe083ea0500005880041dd9f0001208021590534e48032080485b002f08802a0800269d5d5dc80b4080071f070f54808a2ecc28001e083429b00044c8112082667b0002b88042,
  0x53143000100221d0009008009e3016470801831d340004e0f93e4000e08004b10079588072080023b0126448052071e8000260aba3c00225ed4f000c60800265080044300fb05002a87f630001e080169f0d9f14801208060370002d0806801c72000460bb3d40102054f90046a080036d8e38a480e4080f409000104824608042190201f88010081787900088880063bb77c0006a5cf300044080138101d2e880105c2a5800bc080226300a210800c0802803007dd8803c01c040002e03fda4001208003471a4540806e0f702400100e8be4005a081f3cf00009080604283d0000808099d70018408004083f9bb000048800c08113590002a0807e080071f89d834800c095be0f00000c800808a5840046080017f08fbb080261558e4007e026f68000442cd2000ced3c7bc039c08011ab3d2b5c865a0800241012ff8800a08658c0026,
  0x817e3900012c8014080029555d8cc801e080007f080009d1d6501401816561000100800cf7001d1080320a132401066b0340004e023e7402fc0ee1fc0018080309100a624807c08003770a761c809203532004de1f37dc00240803bc30120fc80020594380034080040708004490060310008080125f017560804244f7a400ac04bec4007251372000087aa8b0000a0800b93166d4c800208029f30779a88010029388001808011a708560880140801a2d000f8080b803861000380807b77003c2080300808e5100ee408030080017b1f4960803a045d2c001e0803a31001290800e0b20cc013c052ca4003602ff70009e080c3e900193c8426085cecf000038833608010850ae404802e08009f50d7be0801e0c9c0c004e26a0d8001e093805f000024800e640c7000ca0d3e0c006e080003d080052f0495410012638b7c007608008e188b7b0805c47fd680024,
  0x876c6d000070800c080220902e38880040adc10000e088274500003480240b5f1c0040b878a4001a0a812800360806661000e8c8072080227f00126880ba08012230016c4802211637000020801741021b8c80220a0ba8003cd08ff00048081016b001680801202d2ac001e080a98b0016e0802408f400d000018804402773000122c6f8c005a08417ef0000c8835208311e900012c8072080006702caf0856c9d92080006210cbc00163d5ae0004e0822b970002f4800e080013d1cd318803441a24000240803367004038805c0a1440001c08d40e700007880480801e2f10f7b8803008006df02f05880200800cc74ed1788012080061f00701c800c3c2f140064080001d080011508b1ad0006028ab800ec0806fcb00b3308064080e417006588801839d338002a178c5c004e038d4800785b207800720f711c00920a175000060800a310b98048010,
  0xd3c7800161f8984002a0801a05038118800208175f3001a0c8018080fe41000a7c80060807aa5017eb8804e1b46340048080013901a61480d2080028303ce188042080024b080040700616d000a01b8a0004a0cd70e9000004803a1bf6a800300800337004f3885cc08f5dad00002081aa080023950d37c81e0080467b018fc481ce0800647007310800a080013301b354800809a394000c01bd9c000a0800a8b008e2080240802e07000a38801402f510002208018df0378cc800608079cd001aa0801416dd08005208003970bb8b4803609d4b1d0000188012080036d006ccc801a1faed000280a7100005481ac9800240800b9915f0f0803e080085f01cf8480aca5096c025e09078000241f02a8026608003050df1bc8022085519b00019880440809d31008a2081ba0b5efc03c2080035b005c38800408045610038a08014095d8800360801feb02180c800a0806d0f000c1880480e06b8002c,
  0x800647029c0c808a08052eb014a1080fa6819fc048e0369a001c20a03b4004608001fd1cffb080060813c9700065480307ab17c000608002770667688032080353300094480d20b51b0001c0800e3500541880bc0811147000320800a118adc000c68befc00140804ce10067dc8016080091d8128e08006d38a74004808009850d421480443dfd9c0012084c7db0002d8800c08004d500eb0080781e8a70000408001b730007880060804df900c6fc803c097824001829894400440800c5f00388c807007f5fc00560e20400004b6a9a80036080044f004c8c8006077f40005a080771d011b14801a080004f13c298800408004eb095c10805a080026b00686480f608019a9003930840408015830022a8813c080c8e700909081e6080028130159c80481a637c001e042828005001b3f800300800ffd07f198802806d128000c08017bf02c850802008081590025708054,
  0x80013d00f714803e080664d0011d88018207bf800100806781000228800608003f12961fc8018080139f00e5d4801a08014e701e2f8808a04acd4002a085f1470000a0811808016e52526f0802608000e904ccdc801e065d080046080042504926c8020231e8c001602e2900078080041b01f440800c48ffd801280991d8005a080036d00510482882b49d404840800ffd1c272c80f6080008b3e9d60800c3e443800600800c950155e8800eabc61c00060583a0005e080015100e28c80080807d63006a54801c08013d90025d4802a080a32b000528802c0800f0705d490802e080095f0eccac80d41e14bc001608006b90159c080360800e6b2c9d3c800e080d811000788802e02765400ba0c83b800b008001e7a29ec8801c0b5530000c08000fb080069d01e52900e6934f040048080008308001cf087b0d0034080092f034c4480aa0801c2d003b208012881c54008802021400560806b39000340807e,
  0x6a8aec0014539224017430579400120e9b88001c180000b080006b174ab10006368c94004a0801c130229908010052d100012206844003c080c0d70016148006083141d00013880b6083387b0001048052684be80014080191b004070800c0800cb500d38880880ba5b80012082f85700078c86004ebe44031e0801b6b0291d880b005b468000608007d30058dc800408043f9001164800c08031ed000654806e155a4000660800e3b003074801e853438003a6a2a5c008c043c24001e01e5f00030084d875000350800c11efb8003a0800bdd00144c80380802653002444803c0c4771f000004800408297290001bc806e0801df9002bb8801e24147400162a6cf000960bf874014a359fd000bc080906d00036880dc0800a13014b2085ba08002650122cc805493b4f4003404c4dc000e027ac00136713d84009e2df478000a,
  0x2a087c00c80800ab500b7448022080051700a5a8802a0801951018dbc8002081f111000220804e0a9dbc0166080009d0263e8800e0800a8101a96c86be0800fd90c86a08018080035500729080080a79e00064080f5630026e8800c0338400044080003d4f0808803616f82c001e085d70700017080a6023d0c000e08084f7002398805a0801613055e7c800a0867bcd00006080380f66d0003a0801ff302ab7c80020802821038068800a0483b4010e081f5010008e88048040cc800b40806d930075f080080f76c00078366f50002a08035bd001ad480280808a6d00069c841c082071700010c839c1fbe0c004608000b3015990802ccb093800123df66c003408008e9006d8c800808088190126c480340823c2d0001148014080955700d2ac80120801525012f9880160803b59004f14802602cc90000a0801003029d2480ae080184900156080240f3b88005a03ff0c005abb3230005a,
  0x8017270251b080ee0803eb90111fc800208000c508001514493b100960809feb00d5a4823801aff400440809e1700025c80840800dff0d316c801e08648b900002880520800277008ab4808c0853ff50000348006056a80007818be7000100803a5b0007b080120804a23000cb4804e2e3bf0003c080020b080030501a74900960801f7500b43c805c08011ab28da64800a08002a5008dc0803c0801433061068802a0801edd02bdc4800667d658001e0805f7701a70c802015bb5401200e83dc041428903c0240080184306110c80ae01dd28001008018e52507888036080038b02886c80d8080010d075fe4808c0b0504001c2f5a6400540cd0a4008a0349e00098083a2a7000070800a08082bd0007ec801208020631671788054036b700036080074b008094801452b9d400640b742c006ed37d980054ad2df0002408006f1503348801e095c84002808cfd4300008480ba5532a8010e,
  0xb02b38002808000c1080017b0353b900020898723000034801e01bbf8000655ed34003c0d8e740024930b3c00100800755004ac480b408002e30c7434801408008690efbdc80280800fef0f2b5c80fc08008bd0ca3a4800608ebddd0000188054085cc4b00009080b408218990003a8814c45eb70053208bba8300005481d420274c00380805d55002024802a08004a30105e080120c872c0072080069d131968800611c69c00708b45d40030083df510000cc80484d79fc001e08000470800059249b41006c0358f8003e081eaf70006a4800a37a118000246ef340010080b48b0013d4804208003d10c77d0801408005990da218802404b6400030080933d000da0802409848800300dd8a8001e080142f0053b4802408011a50067cc80060dc62800580fb508010e08003716cd2cc83b40a8a5c003c0800097bcdb9480020903c8002a0800f4f2a7324804208030550059608048,
  0xce5f48008408001fd00d5d0802e081c41d001cd4804409893a300001c804c08bd3b900002480260800c73001e0880240800347080059f005121007e08105250011a48094b97bc4007a0860dbd000268804c03ac5000fc0299e800302113080002080101f00890c803ac1aca0005c08014cb04eff8816808039bb03f8d880780842787000038849827d118000a087bda5000024805a0801ba704ad90800c5d5fe800180800035080010d22cb790038080077302811880960800265093b5c822e48bf9000400819033000cf080480800a7b40d0a080420deb340032062a98003408001cd011250807e28b4ec00207f93c4003a7c86600018080a3b700279080b6d8161c00124d8ae0000a081412b000114806c69e2a40062080065b022c7080fa080262702bd6480ea407e68003808010c1006a788154084e6a90000308360080010f00fbd08368080012508bc0080061698740004080fd51004bfc801a,
  0x14e500003808079ff006590807c0800761008dd88086073054001608090250032a080c015f960017a058b24001e080094d01cc508018080422904c98080a80bf5b0007e05408401c2080179f0203d081bc080026905f448807a08236c300009480120af72000ba0806e7700127c80180cbe9b3000004807e01cb80001e8e03e400660800f7f0148e8801e086c86b00010480d218bed8021c0800239049de0804e04a39c00363b2f88001e080107300131c80307d50b40004080a1ab001d7c804407f04c00460800c6d009ae0802008002f900572080b8b6e350001808006790267c0800c080022300ac98804210e7bc00e40802327000f6c80480802d3b0021fc81ec0800283009804806c04b5dc00fe927260003a220cbc01d6080f667002900829e8e824c01feb0cdd8001a596044001e857d88005208000837c8d8c8020305744001e,
  0x8011830028508048082384f0002a0802a02a6e4002cd244bc000c080032b00808480580fd56c000e0818f370001d080dc042e58000c080010d0800347015c01002c0c40a8004c0807ba10011708038080115f0055a0808408006cd01973880480415d8002858f8a8002c080a26b001960800c9df238003a08005571d3844834a080e9a10058c080640604c80108080038f012dc880c26cd924005a08000a7033cd0802e0b021400620803d1b000ad0801c084bea50000788020080004f080006d187319000c08011d1005180803008028bd001c6080d20803095005e34804c3bd324014a08012bf0c3750815618c5f4001203fa80000cc90c48004a0818b5700022c809a080a231001e6080020272cc00460802beb011c1080e6080b52d0004c4810e08008db00abb882e208043a5007d8481c608cdcbb00004880aa0c2a3400480801d230d32f4806008006530141a48036082a875000068804e08062650125ec8016,
  0x6bea8800e663caac014208019a301696880185ddf380006080747b001af4800808019fd0008a4800c0800e5d019a1480ee026178000e2c07c40060080013705d254809a080006108000df071a1900c813e448015608037a901cb0480600804b5903b3e481660800355015d508014059db800ca2c27ac000e91fee8002e0f387c00ae080033b0e910080180ac7d001920824dcf000384833c0800053168b648020214f1c00d0026de4002a152700009e475f84004208000c708000e51ac24100120ab614002803cccc00480ee9a4004408006fb16136c8028080f8ef00090c806e2e5628006c06d6f0001e1d9e1c001eafe038003013d5780124080004f09141080a20800f29003bdc80560800853046ee080220e4b04012245fc28002e080555b001a4c80f2080085f06137880a202cc3c036408007f70022ec802c080c2b300146c82c2,
  0x8028d5004108819008005ad4d227882b207c82400120946b0003e0802a8b085ea4802a0800ed1003440804c0804c99002c8883560801df501dc3c806008029bf020ef48004080d70900011480ba08003ad0783c0801e1875cc0002282400000c08016bd01db1880400ab3a80032080dd23001a2480360a6c42f000008801601f044003c080565d02211c80260417e80034351b40010801ccb0004a8ce69c02585690ec004e0806e750005508262080035558a7b4800808000bf0a565c80a090b6ac014083369c00fc0ffcbc0028081fa5f0004ec820a0770a0003208097eb00034c8016079bf00018041d6000780806caf01cdd080500806d0d0003d0802209be61500000c801e080100f01e45080300e70900036080189d0c458480e006b534002808008a503b7b4801a0800617045c80802e11376c008a092370001e104304016402338c018a,
  0x800f5b06b280801208046a9012c3c80120e962800540c49b000320361840024459bfc00223550e0006630c174001e0b1888001e0800f0b002c1c80120802c2f002928801209e37c0066080006181a8488014080170f003c208034081963d0003a8806808055b100c84880040806443004260806659c06400060803c8902992880120809e330001d480021eb720002808003054461f08036270b04009c0800b65648e1c8018a3476c004e0805399020ca0800608012370020c4800c1304ac002c080077353bf3c800408091c900798c8056096290b00001080400804ea1002d30800e63e594009433bc4c00b61187c000c4080071f002a1881c808018f501f21880c20807169015bcc8006173fa8001c076860002416eee8003e08004a9005564801c0801a230132e4800e08005ab01f94880c02eed180058027918013e8c78dc0080081073f00491c8072,
  0x80986b003330809e0800329016124808813dba4005008028d90047d48016318af8040e0823b8d00087c807e08001b70901e080080803f7900bc90803c0838bf1000458800c0800137080028d080ec1000a080006d080064103dced0092081088001c080013d010e3080500800065ceb790805209ee44000c08250c0020080340f034c0c809cdb5bb40012154448000a5617bc002c149dec00a208001c90151488072086b0ff0001dc8096034e2801d20a338c004208008a50b5590800808176890001a0801808006df0034108006269ec400366aaf38004e088036f0000dc83f60b19b002e2080062b05ea148006080049d005ea08004053dd800060b0de40020080010102be9480540c71bff000004806ad46f70001e39678c000e2694980010082f29f000438802a08001190363b4801e0801f750e60b880140802665012560801c70285800320fcae4031801ac6c000a,
  0x800a6f679524839203cb8003ae080c8b7000374803c3bd88400781f5bd40028206874002c08009c76c7ea48022081393f0016b0802a08006bb0170f4804e70c2600060085ad0d000060802008016a9009a6080300801445002c808004080026b0800653007159003c39ae00004e080357d001f2c800c080906d0076bc80da0800371005bb8803ca8bce000160817b93000534801ecfe5f80006080b6db00699c805625ae00002208005fb202c748066063150002a069dbc004808c37c001e91017000120803e11011424802610efa000460801c27000834810e8fd8880270457458029a08017e9031ca480080800d0315874c800c0800d8b0065cc80163b085000623aa804005e0829e6d0000908026d7815400640493bc000208000a307a0d8805808001b10082f882b819f21801820d40cc002e1800011a1f298802608f134000608001670423e08028,
  0xe7d4400500801db705b62480d808002b302547480d81b085c009c08002a1a4144c8102080191b00fe18800a6aec84004819da84006602c29800240800305057480803e0805bfd0003ac80c044585c001c080121d00387c800c5cd5c40012b1a8f000a20c930c007808071c901dbd480840801c730060e483240873d0b00008482360801079004a208226a3dbd4000e080032b01c508800c0800607d5f3e0801608175d5000234800676cc380002080092b0ecd4c8052080006708000a3362c410020080575f0326808088ae7d1000020890a400f00800c951c07a4800a01bd68000c01c4a0001e080011902bcbc802c080fb2d00013480de08559f700005080a008190070004b081d008f835700001080280810645002a60800e1e04e4001041e56c0006080259702c9e8800204e6dc001c080153d03f44480140809d3d003df4807808023f303307c800c08016d90b9fa4802e0800af30062d08096,
  0x5044b0011a07f56c0002411358005a080521b02698c805249cbc00008080017b7390d080240811c77000638801608076630004ec803056658c03980c526ef000004803408075bb00047481560962e800840204f000f6284c040174080392f00051c816a9b9e7800040800f0b2671208038080202d000d9080f008001cd0652d080720d585c00601d882c00280dccec001a0800053282508805228632c001208013d9007620800208001eb04ab0c802e681540003e0800e9519aec4804e080220f004b688052080026b00e5ec805c57965c00d23b92e8026a080491f014adc81de821238000e08086410070f4803a2800005428f58801e3aa124003c0800823002cc4804808047dd0009e480020800047067240803c0a496ad000008837e87630400360a9b200070080017f05e8008042080c39500012c801e080024101a7c08020400d000028091470001e,
  0x6b8f90014a08ad3e90000bc804e08670fd0000a0800c179278006a10ff5c002a378de000f00801b590111c0814a080a0210012fc8252080375d00460880140802e5b0841a0812c239558027a08379c002012299c0030081d57500050c801808014e700165480341fa9940018020244001e0800bb9008f1080200d5110009493e32801b80806d7300077880220801475000f548012080001f08001190a61d100268856d400b802103c00320801df90183b0801c080010f080015b00dea90018080137b001bd880080438b80012084f78d0002bc804636625800c20800b2d0458548274290184047c08000e52c6ec48076184ba8000e08036ad00118c801e0839a2d0000408010ace1200024080285b001458803808001d30140788232080037301ccd4806e48cbf80034026f4000322a4c2400946cfd44001a085a1af000080807289cdd4002a08063ef01df78807c,
  0x6660c0000208088d300047c800608043e7047a70800a08a89400ec08422530004b4816202c000030c02eef800c40e046000560800dab006af4800c083778700032c80420801549031318800a07f104003c080048b2bbedc802a1f5a6800120b86d4000c06381c00620800c9d0109e88022098fd0900000c805a08ab8870000c08002a206bc00241f8704005a0382c0005208068870054b48026080157d0198708096750a9400400805597006da48056080001f080020b602cc902261284b4000e2c98d000fa08018d106b85c802c08023a70363f4801008004b1101334803606025800780c0c4802180800ac10084c8834804ae18002808a005d00004880121c1e2c000c08010a5001b3c805ab904a8007e0810a750008ac805c080b45b009cbc801e44d1880012080017f08004eb01c2dd0016c3d39800e60806cc7004d148034dbf5f40012082a5a10002708050,
  0xcef7000c204523c018cbbc1ec025e0802add0138588148080188f01b2b880024dc614007c080158300e7b480360800ffb020f40802a1d7d74000e0812ea7002c9080420800f530e72fc81260802ecd0010008094070188019208010f1007dc48210028464002a0800175018540800808001b710e67080340800dd30157c88032021cd400060fe308001e045434050e0801f6700240080386d2c70000a52be1c002c08010390a563480120d37000030080444b000820803a080535d01d7848006023520003208014451407d4804c080001f0d16dc805008053990055b48040093d15b00000c800814d2a4001c08c7b0d00003c80320842f0b0002f880cc288940011e0815bdb00030c80621a884000de025544008408001cf02b52c802e080014b6346e0800608026c301bbdc800653b218007808002ab012228805408003010162f0808c5f135801de08000fb080022300f1d5022e,
  0xa905400220800d1f35db88801e0801327198a1480565b13e0001608093c7010eb4803008002f90702fc80320800a31068270803c08021af09596880a0280ff8000e042a3400880969a7b000024800c1fc32c000e0df888003015e6480016081f72d00015c80080829b3100091c808414b7e400cc080204d001d8c80782d6e5c00060800b5d00c4a0805801e090017c05ca68030a092a0a900003c80680814705000874803a6c9660000608000f11135a480240802287042dbc801a086017900002881de01a49c00fc02079c003e0809d0100626882140867000012087bb9f00006c804e0809a750003c08012a030bc006e113440003c10fdf800360807e670009bc804608005d19056d0806639c0b4001e080006d85bf18800e250c8400400801edd0069fc807408030fd0028fc8024149e24000456d864000ecc9218006008002e31f27d880c4,
  0x805c470004a4800e080069d07f0708064080a3ff001d28805001d1b8000a0800fe900552c800208067270124f0805a05274400a80853f7d0000ac806a2c88a8000c0800013249f008248064d900012081225300011c801e3a9930001c080df85000ca8806601f92c00243a36d400200845ff70003d480041e798c0018080010f136e0c80140440cc0028080112705e914810a02b4c0014a080eb5b0052c4812a08029e30011288206170a5c017e08054fd027c30800808000719d42c080480802e6f00053081243bc5c8003c0db7b000060803a2b0032648002080da3f0003e0801c0807d4d00c91880142c56000034764958008c065480000608061b5006bb48034039c9c00185e182c013a0f0158000624215c0064080cc401c80a887c0584080999100b2b4805a04c2f8004e080006b05a49c80160800ceb38448080084fe6100012,
  0x8038c900043080a20800eb1002d8c80ca08005bf013ed8800c2b19a00072252b7c00aa25c10800480b3a38001608017ff006984806c0800cb50e4b4c800c321f0c009281a77802160825dbd0000a48214086a97f00011480ba2c4cf0006e51b8b400342fcf1c00ba08000bf080015b2bd3e902de072e9c003c080e84f0024648076080083f5ca9188090a7e1e8000603c6cc0014080dcb70068248018086d34000608012312d6388808208426b50000b4800e0800449007078802e0809cc10001a4801e1158f000200a1ae05000010803408c38e7000018802408001f30800347016bc10008098870000cc53de800040805c8900453080182d7b6000a47cf73800240facf0002e4c90bc017c080119b168734802402e75c00dc08505a30002948276a375500320080004309bc3080b4d8bb48008a08056b10022ac8004080170f00333c8042283158001e,
  0x100003b693f0080120800bc3002d3c801e2119200014daf22800940800cf70df3b08024080fdc9002e9880060e0844003c080049d2d35ac801295b260000c0801c4b0017e880300802aeb000e28806008011d10478688120080191b001b48801e0802027001e0c804808027c1002eec80440c8954000cbc4704002402a3dc000a5d2820003c276f78004802590800846b38b0002c0802e03002488804c082a9f700036080120801e4d00fc24809e08009ad047a40817a052294002838a7a4000e080051b7d99e0808248134400660937fc9000030804e08008711fb03c8030080c0b3000744803c74412c020657b71000ea0369a4007008095e900080480500813c15003a54808864dcdc004832c2bc02967301b001260802441000694803408002b300a26c801e08010510f0f0080500800029080002b3aade100160d457400120e3df0007208003b900fd2c800e,
  0xa98d7c00c4133d1c02700800a7b01134c844408010390032dc8030080020bc11a0c80c227bcb0009408006b95e1a78806e0805123023c6c803c08002653e9c5c802808f655f00003c800208077b900ee0080520807057005d54806e080c9110005808030080fe7b0001a0802405c708002a02f4a4002205bbc000c8070610001c0801af30030188084406ef0003c19efa8000802f2480088cb00b8003808006550074c880c406a0e000c8023d70003c08001a515dcb88004080260b005d90806e60df3c00581ba05c014c28226c0270c1e6bc021c0800757795fd481080802359128c2c821c080116f000d64804c0802911033ec48024081d5b7000084801e0826a790000908012086f86900006c80120f4998002a0803d7b01aa24804208003f50deed08048074b8000320808bd50001cc8016081165f0001b08014081c513000098802808006790031688006d6fe240036,
  0xd170c0008080002908006a105a105003a080075501fd70804a7477cc011808000d303b82c828208004810347e881280802ec3059fd880be1e1374009808038a705082480be14c6d001700830a270001908198765bc0003c0815001000da88028889458001408024d907043080060803c1101159c80a6152d18001408def000660801b6500081480120800a7f0042e08040592620001e019be4001a080027743d4b08064932ad8008a991bcc00020820b69000190803c0308680082080915100f474805a07eae0015c08b0bed000018823c045a100310080d2a70001b0806c153c48004e0800a1f68f40c804eb35200000e1b676c0006023f980004080158300183080501fec7000dc082169b0006488132080132d0fce1c80062c875800140800fad010b20803c0824acf000448803c0801a3f001d308030084832f00049080600971b000183764e0007e,
  0x80067f1af9c080540c173800a6c61764005408050c900207c81dc0d42e4049e08020ed0e119080226f5184002c080017f080029304e24501da08387950004a0803a4ce29400729be2a8001e6f45fc000e7180300060102bf000120303bc003c0801e1700089c801c08006652a0d8c806c08052730067148036081f2ef00055880980850d1300009880400801ec5017f58814c08011c52705b0809a0268ec00260d0b5000780800b1b120560800a08004c1062244812c01e42c00e403404400d408004bd01e2cc800a080076d0442b0810e080bbed00033c824611ad380102080671f00f4a480140800ceb0084648012080023b045628815c080038f11380080361fa38400102d45e40006080035f29e878802c03a2b0008808001a308003ad03420100260855789000044802a08a38fb00002080041e8d48001a71f26c003c080017f016b448096080538f0096808028300bd0004e,
  0x80136d002fc4802a619fe0000c0801f51002118801a081f49f00052480220399f0001206cad4001e080094951ced080902217f0001e0927540008082bd170008ec801c160f44002c08f739900001c809a1ebdc0000608009a319f2cc802408c2bc000e0805e57000310800a038664000e0801499005420801023178000da08030ef000554806a080395b01c57880ba08007c920e79482ae0dad68064c088d1510000308042b3ee0c000c08077ad002c4c800e09e018004608005ad00ff9c800608004ff21f840800c022758000608007ed004c5c8072080b58d0084d880d40800b4704615080060804f19000884800c08085eb00f3c480063ff620001808247970000d08012102b9c001c02571c0002a075d00076080c6cb000b64806e081d5e50001788004080055101bc0080a20846fcf00044480121298e8008c08042b50090808010080044f0101a0801a192e240036,
  0x17811000480800f6b08700083c08c7a8001ca08049b5006ea481540840a87000054800c82a334001208005bf007d88800c080042d4636b0800e3bdb8c00040396b400381d9b3c0036bce9f0000a07cadc00240805c0900deb4815008741f700012c81800801c1304f284800e08b1703000088804c080062b002dc080380838749000050802a0800e750ef734804e080069d8067e0801e080529d030d7c801c08001cd0b097c80360228000014036658000c08001cf06ed40800a0804ded00b8a48060441eac001408015110ab7fc810e080011b16bdb8803c080050b1c43f0830c05acf800460824d6900119480080809f2300086c802e4150e0007e057ef4018e383d2803a25caaf4002e763c08002408001b100aaa0808a01995c003c04385400360822e7d0000a8800206b87c00400874bcd00006c80180a2b61900000c801a085007500004080347499880012,
  0x800287015bf0801208000b508004070231a5000c0801d1b000904804810c85c00600805e1b009164803c0800191008e94804e08001eb4b409080420d4e6c006a6593e80020035f08024408155c30017d085821f5984016808003a930cd7480426a2b5800140979417000010801e085c31100002c8006874648002204809c00060801f49002538804e0800be100a73480080800ce337d0d480a0338664005a38fec8004a0811f7d001ebc801e0800a99019eb8807e0800d3d17357c804e0803ba7006a3080060807883016e1c80120807c73009aa0801208077d500224c801e0801ab10341c0804e08053ef00063480280800b650240fc80020293b00028080045d0609008080241600004208154ed001eec801008008290d587c809688ea50004404fc2800360cb9055000004806a080dcd50003a88038080a91b007d0880b40802ab9012e9080e40aae68d00000881740806d2b00206080360800b2900166480600802a1d003fec8112,
  0x1abf4000a60804ecd008b2c80f81d2f6c054408001fd07e2ac800e35b520000408462650001f8805a0800cbb0018e4805c08094e10003d480300802cdb001bd48022080e3d10001c8800c08007e10031508006080c14900030c803c0832f3b0000b4825a01be48005a02c89c0006080031d08178880340800ac1178ef0803c080003b07744880300801a4d0d7f8880ae41829c002a081222f000648802c5ebe30002a080f1d50060a481301d085c001a066ff8003c7b3d100034080124134246880b65df5b400720800841001d18809c4e866000420802c410053fc80700801fbb047454816e0801655004c2083540800c070342d8824608006850035dc800c03732c0014080749b0026e4807e067b100046080064d080074f003b4d00261ad9b800360800d87054854804c0916137000024802c08002a504ee5c802e08009ad551be0809c080014b01ad1880440800c5b9993208034083b7610003d8801e08000e901f8fc8026,
  0x8a4279000078803e080010d0362bc80060c685000a070bff0008c080006d024e3880f03934e801720804a0f02bd4c800c906a8c000c080b6d700063c808004e7b400340ffa74003c080019101b90c804eac4b0800a40af880001c08003355b8918800808002778aca78800a0804ce7002094802a0819397000ab0805c080112747a3f8805e08007c9002cf480540815391000ad4803c08001b700fffc800614a21005901696f0002a06c6dc00120807211004cd8801c08000a303fde08020041060003c0aef08700000880340800611b226c080440402e800100801b59010728809008978230000188008073438005a087bec500017c812c08000df011d14823408007c3009a5480101a951400080c811c300000480660800b9b059588805206687c000687c678001e11586c00541ebf34001a1e06100016080316d000c6c8020037444002e08004b10749888014,
  0x8005bf003714801213c74000360415bc000c09423bd0000248068081be870000bc800a0800959004e1881fe0b2f2c01f8082c6dd000084818c226554030608011a707b7f8802608002bd02c2cc80780801979011e7c801c0276240042080009508001194421d10038022ba000120800ae7007354805451ec740034080009d1ccf4480560ad200000c08005bf5acad88058080013302c7188086027e540024080084106c214800c162374005a0fb218007e080014b04459480100800a2100306c8132080139104d7d880a804eb28003e082c0090001cc80780803a1f0132a4801826963c001c0801a050105b4803e080aee30092d88054080f0670001f0805a0819a0b00034c80160805035008d90803e17986c007ed3365800104aad98008cb38340007e08aee4001846688c007208007db006670803408088a50009d8853c9ec690002208e14c00081a7c7400b2,
  0x806341001a60825e08000710370dc819e08031c700ae68800a080b79100024c8060080229d0d9a1c8030080284905375480364ed5d8000c487d7000d208003fb1139ac80aa07c02803c608145f30000dc8138080013d010d0c8024080008b080011b03457d0022080045d1eca5080120cd17c0012052908002a08004c1026dcc800c18cf9c0012080044f0968e88008100f7800460ac764004a540118004c08012c10234f081ce0802f5700279c80084b910c00420972a00042080374f032384804608001d3013290812202ba84052008006472dbf648006123c000060036840008c080699700c028807808004430089788004081cde700015080ce19b124006c315c5c003493918c00500c8d91b0000048022081f5890001b0803e1f88bc00220800a67005130801836a980005408001f34ceee88008086eaf7000028808a080762d0002b4800a020fa0002008433bd0000a080be,
  0x820309000f9c806e040b80006450a948007e033024001a08039290048f88034080006bc74e208006080268f000abc8042370590002639d8ec00067d3f6800520ffb7c00cc081459d00048c8038081b27100148c807608003e50b06a0825e033654001812eeec01f806407400fc081f1270003cc803201b45801900805a2f007b7881ac0801cf9008410811e0805ad300093c804205f130002c08bfb80042220a5c000401f1dc005008000491373fc808405666c00761dc238000e0b12a40006080285d06dfd080460807f630007748060080943f000e1c8056053908004807df38007e080281b00095c808808166af000444803015fe1c00240807e05016be48068bafa3c008436422c011808033ad04ed8c80920809e3b0005c8801e7c748c0070082563f0002ac80120800db7002e6880184aeff8001a138a1c0072,
  0x8212650011108066a7c57401b80e27d40184321864015002723401e80800b9360655c80702d924c004e080215f048720809856fd500030058c10011808029bf0185a082000737600024049ef8001e08004690128cc8030a00054006008008e90062ec80880801f0f00102c803208005093129c8808208005a7690c6c80300800a93002b4480181f7844000cb761740018707bec004205605800ce7c586c0052080755f00262880e634dedc051633a3d0001e0805d95001d0c801008241730001a4802a08001990800371011641003017e9e00036081ae6700036c801e01ad7800080800fb5010fe8800a08002dd0097bc80240824e7500006c804808a6a6f0000b480440800b6f1512f4804c080275509033c80180802ccb00a68c80ba0802fd10100f880a408030010059f0809a02d3540020395a34004c080028344477480200804b3b00f4b4807023a45c0054,
  0xa5bb0008208c0c53000024801a0801f9d06df28806c08000250b5d80808a080089b699d94801208006ad68ec88802e932ff400260800455012c20801c0801ebb003e58800c01d6d00006d38b9400060f15a8001808016af186fd880060802e5b0122048024080027701656c8030080040f1b8f94803c22ad24003c082ece50005048018080a76f003c548012397dd0005cdafa68008810b5b80090080ce2100088880500cb4680384138280048a080006508002830aefe5000e209e900034080009501d628800808024d7070d98804819f43800161174140006093db000ae0874de9000024800608001511a79788032080102b06c3348072080249b021da08058070710000c314ec800740c6050000c08001c904adf8805208000c1076cbc801e0f3a08005a08025d902ace480060542880038080006708000d3080069000a084aec0030469bcc002608e418001c,
  0x831f4c005e090f7800500803067051b48804607820400322f4268000410b870003804cf600010080011908002810252c10030080082301d520800c08000ad015f7880b008124870000c8805e71d5c40072080281f02e488805c08005a7004970805a11d9c4005208001cd0cf01880380ba39800fa08006f71217dc803c0801b2501ade4801e08acf7f00006080180d6d70005aa37b8c0092066d480006080018d021c4c877e080202d173fd080140dd368003a080199300099c802c0802ec300e134801217a988000608a2c1900002c8042080058f00d4c8805e03c63c0018080a55b005814805a0ef328000c25329000c6082b9ab00018c806c0802cef012c3c806c67656c0050026a64002a0800869030e80800c3c9818003482c20000620804e1d004ea4801c08008831c68e4808a03e8b003f8906800007e094a20f00001484560800935011a0880e4,
  0x9e4cac006ad2a458001a0805d47006e1480220624000036080319f08f544801a08252af000ce0802e0800443003da480480804c0100458480062912b8005a06339c002402103c00720807b9b01525880380647c80082195eac00129c77700218042c4000840800fef00101885a4385bf00054122268002c1c0450005a08001f302215c802808967d90000248048080006108000c53a2ffd0074080125f041384803c08017230015f480040244a400502e901c006a0800359055500801e0a9d94000e080078b0d4858801c0515700008083da2900032080780800d693d60308034b199a80048067428001206591c00923df9300006080138700c0c4808a08007ed012190801208006b9003bec810698c46000800801183005960803008014d502078080dc080002b080017b05d2e9001a9c7aa40076d3a9580074080008b07bec0869608010850023bc8078,
  0x6d47600078080cedd00015080ba01e27c002608953b9000070808a17884c004e188f00004218fd9c001808022e50395cc80900800529069034816e0801147001af0843ca93098002008008dd1d0f7880180801f0d0a1848802408038a70025608010080078b287d00802008002a535dbc080c00809bf90013c080fa080229100dfbc8030080061f0140f4801e0820e2b000390806e600bb4012c02e4fc004e0804445005d2080340800b9909f798802a02c0040024080cd5b0001a480024059f8001c08011d701b4e080540a86a80024080010d1bb7f0800e083a24f0000ac801e10a8580030d20e48000a6efb5c00ba0800d8b070d10802a08065a1003f8480440801df90016b481380308cc062a09f4f0000a8c3ea4004a2d9778002804edf8004208025e1083574803c080004f1f57a4804808203db001464800e059bd000180800d3d63f20080523d2e940008,
  0x8001c10a3b24804a05e3d8000a2724fc00380800ab5003b2480160800841003b58800603c59400240a03ec001a13a4700058080003d08000655f8da1003c0800241085398802c7b89b0013cbaf6d800782578680450080047f00b0588024058bc001040834c930006c8804c41b6e00032b57e640006080023908005ad00c49100361888e40006080d0cd002008804608000c50805d4820a0828e2f0005e881e00220f8003008008e9004038802c0813caf0002208024084e8f30000c8801c2caea000320a8c94001e0800175022f0080482cd8f0000c1e8e1800ac08036d1020100805a080715d00555c819a08000b5015088818c0800029c7600081f665ad5c01ac0800c9d01642c80be033540002008012b5018700801c515dd8003e034964004e081fef700037080043295c800c60800a7f0051e48074313424006a080681100afe0809c0304f800e4,
  0x2ad56c00442e9ab4006608008150054e0800c1b14980004080f6ad00090080180c6c900060080fa13001fb080503bb6f0002479086800820a683c005408cf25300002480fe549280002408002dd0351688004080139101b450802608299c0004080475d01ff5c801e72db6000240800e570072d8803008024df0020e8801a12066400303c755c0016266e380054080051714e4d0805601d33c01b608089cf001088806408003590078908002080062f99bc14802e08000b515f450805c9ee408000c350c80015a08000ad02a1d484d60801567340960800c048058003a0866d3d000024800c01979400fe05d280002e7884e4002a0800061033f30803c08001a3233268804208016e51b15e4800c081ae8d000834803e08009070019c0817a3f45bc00760800977003d20815608007c302072480a4ce81a400125509a8004c0863661000030802a,
  0x76a7c001206c4f80084080316d01a8208078080031314d03081fe63ac8c00c80be9e4000a0805b0f013230801aa30c04000a037c380006080133710f074804e08007f72ec86081740800d1300163884be1618c400fc0800ef90b0f2c80340816d2f0000cc803e058420003c0ff6c8000408b26a5000060803c07fed8001a0b0cb400041441a4001e91af7000023dc87c00223a8708001a514c1c004605ee480134080398b000680802405d6f800240802807025fd08076080222b0933e4801806a6a4012c080141b2666ac80a20800095041958805008029bf0ac048803a0aa2d40012080094fa17c008050080024b0800251048621002204c0d400080800f7f00520c80a014d83401c808000ad0410ac800208353e300057886542302d0002a08041930025dc80060a16479000010800c08129e30001188012080019905f14480103d8e4c0030,
  0x156fcc02300801cf3014164823a08027ef000a4882101580a800480dbea8002242aa9400842d60cc000e080021d068a80801c08004a900a90880260ca2ec00160801fd308a630801401ecc8000a08000df1463048012080006508000710a45b1006c0800c83011118803208036ad001294803c080136d0158a480220810c3d0000d880420ef3c400900801c19021ce4805a06d4a000120af01400449563bc001e08022f70581a8801602853c000ebc05f0004cac4bf800da06630403c0bd61fc04f808032c902e3c4800a034620002c11fc78000a03d9a400240800577039e04800c295e84000c0800b93055ddc805420a264003c0d50cc001e100031d004fe0804208004e101a9c480360800805a1cfd080740efa280024081961b00064080666a85140066084908b000058801808071ad000c98806a08008410084b48006082334b0004388066,
  0x80435703e9608054030668009408002e310e69080200800edb00227080dc0801619110ad881b80285b800940800185090d80819209ae07f00000c816e080060d00eb8080503b4fe0000c0802beb002fa880463d0eb4003e47c14000480ab2300004073518005c39daf000723fb2e400a6080002506b94080140802b6d055348801e3eb6c4001c08000e3080073701500d00200801d4b016bd480182e4704004e080b893005a088262080038b00680482f007b34c011e71d1080012082ec850004bc801a0805a9d007d6080400b26e000e008444190001a080f60e70d4000408228070001bc80120805cdd0065b8801e080017b00acbc8026047c800024081227b001a38802408007c30108b0810c75430800180806e3301a4d8805a0947f6500000c807e08007cd0d8258802c03dfa000de0f548c00a8080043f0050fc800a080005308000fb2c0281003c047fe800a216eb64012c,
  0x8003c726beb484d40e4f54001a080021d0082f0809a08006c50074ac80240e892c000c83148c007801a4e40008dbb1a4001e08d5e0005804aa30002c08bb2ad000058802e037e84004a069658000620230400240b6a2c0036632378005a02432c001e0801813001258811404abd0004e0832a0700010c80760800223093558801e08000ef08004ff02268d00140b485c00161f0ff8005c1436800208085c8450001508506080136734547c8076206d780084080018d03c0f08020082780f000070808222d7cc003e080222b006cb08046081c6130004a4800e0530c8000408008212c0d008014081124f001eb8802a05f5c4001cbbf854005c14c2dc002254cc90006e08004270c3ebc8010083fa730001d480440b6894000a08003f5073b48803808000c1032c38800408162350000c0801e1b17ac002a01c1d00068,
  0x800b9300157c803a08001eb8ff268803636a7ac0002051a280022080227f0045b4806010094400cc02be3c0092c42a18000a0e3d24001273e750004e080c42d00012c80780801bd700756c800e0801f390640a8800408196b700036080380390100030080035b0120b08034791e08001408021d7012580806408008bd121c98801208178f10001bc80060811ed9003b288038069bf800d0332f58003008009fd01ace8820a081debd0012248048080023325ed2c83142f656402d67bb320012c060a48019e080e91700047c800a089b380008080107b003548800a080046301818c800c08054eb0089ac801208021c700205880620803eb90077bc80040800a3d0035f480200800493025834800a08732430000488008084571f0000388046519ffc003011745c005033070c001c0809b17006dd4805c0804d3300607c80820800a8b7323788014080017524cac08130080158300b8e082ca,
  0x8023bf001e64809a08011590c93c0801a08000b308006ad02ff45000c080dee300756480f0058ff4003c074e7c00700b94cc06de306f00001208000f1080019102dce5005408048ef00168c803868dae40012082b0ab0004a08018129a90001c081def100052880021bd954004208010c104765080282b66200074084a8e10001488004080194503a9b0800e08316400120800e090154f080b8039840001411f93800467891a4004408001e74f43fc800a080247f0033f080120e0fc4001e080028d3642f08018080075500ba60802c0800a63091d7880c4084000002443d3e8003008006ad003a08819409101000b46afd68007608af09700003c8002048c08000a20b77c003ca46afc00060801115001740805a13ee64001804d94c001208037a30007088054080cb53003b70820c0a2dd4f0000088462b25dcc015c08011fb04da8c801e0812365003040802a,
  0x8001e7008514802636af1000180800b030026e080300218c0010c01dad8004e08184490000fc81560802d4d00d020807a97157c03fa7abcc80068080e90b000ef880961602ac00580abb4c0056a914e0000c1e2be8000a0a251c00900c67d4003008001cd2d33e4803c036684005038f68c0082080090761ad18808a08002e30093e48260068b1c000c08259d9000064801c023b8c001e993438002a080061f004c2c807a080051b1d84f0804808003a10b672083841604a801fe0e1814002244092800360d09ec003c081a8e1000f9c805008254e900010c803c08016ed000a4c803c080ab710004dc801eb03be8004c0416d000b40800859039018801e897c3c001404b1e4000a0802a73058cb0800c0cfaf8006208190510001ac807202401000460800cb305190c80a8082bd750000b48032080015d020f30801e,
  0x10000b30519f08026080983b005494802e08001cd080033b00fdf9013e08007cd067974803208005930070788010080091d03a1b8800c081295b0002d0802603760c0052080002b08000a30738c1007208002cf1ed9a4801e08020ab000720801a08030a30303a4803c346ad400a008055c00082de32c004016a3f4002a0814fab0005d084ca08013af00305c8030080022304d5ac80520800f25003f48804e01a0c4000e080010f041800807608b27b100003c811a029ca002400800aab01faa0811c5a248800b278cc240026a49888003458e3f000140539f8000432d120001a08003a1058c3c8054080159b000bb4803601e9b80070083298008008058df000ea8817e08006b919fadc8002086a5890000e880a23ab5540010080c827004b3c800c06795c0084626fdc0054080743900e5bc802a080015d08006790115090096cc4c1400980b3d8c004808021410807048036080023b0156208022,
  0x800bfb00171480b2073a700002080031d0a340c801008013432dc06c800e0800581015850802209aef1300000c801805bca400c608001f30ba090837210214401f4080033d00946c8394080028704cfec801a080be8b00030880364300fc002a080052f008cc880460804357031b3c804a415eb8002e083bf5300003c800808007372a1b1c800c0db6dc007039cf3c002a0800fad619830809e7647bc00420802fb301e1f0800a026484009008032cf001b5480623dea28000a0bf004001ec824b8004408005150423208100100003b047ee0810408019c700ada881900bfe0802d608167690007bc808a08df4801b21dcd04000608049df0092d8802a02aecc000c01fdb400343013a4002c355604005233a4280018021498009e0bf15c0030081a9c000a08bf3e1000078805c8726e0001c080028710de988014199c400028,
  0x1ec0b4003c080015ddb2ab4801a080c577000140800a08015b507c0ec80fc08002d701586484fe08000c7da293880ea08002874b1e0c80c80802485001fb480120fad90009408001c10137b8803608012b300108c803608000a708002590623710002080067908fc1480cc1053640004081022900033c802a08008515a52088080053e48004808458410001188030080044f010f58800c08005570046f080640800b93495e5880324c4744005e03f1c8004a055a24002e08006410068e882c670ff64028e080fe930017b081180800301018000801803cf90003008171610004b080145c3c08002808058550007f8805c01b64000304514600028080151f0096f080c808001af6af400804e1263c4005a16241000de081059d00024481180800053227ff4802602bdc8000638419c00c606fb2000160808c53000a2c801804d28c00240714cc00802ccb0400b20800755028b1880c2,
  0x80021d08002dd00843d001a080013703941880660483740042064df800fc0800119011ad081da08007e1009af481bc08005575558b4829a080111503797080760805c2900032480a2080545f0070e0803808006d38685d0805a086bb210001cc80900227e4004c4de98c00720800061190560804ecad6940024084d7eb0000e4800c0802ff902ed4c8036080823f001218807208004251b1bcc803e0800089671c1880481a0b7801a408486dd00020083dc444828006e971ef4001c080016100fbdc809608096a7003bb8809802c038009005d508009008001c100b8b8803608007cf016a2c815a080009d02c6b880020801b6505cb84803c0bdb3c005a75177800700f9f78004808000471365d880260820e150007dc80067586800028031230007208005090036e48024080141b134e14801e0802b3f0009a88066354abc00269e7a100054080010f16907880160802d3b004c5c805a080474b016b18801e,
  0x39ae5400c6253d88000208f854000cd72bdc003a075828003e0cbf2d70000048052080010d09199880500804ed1000b988046,
]

theorem S0 : RSFrame.seg 52065418000000 52065418997614 0x410400000110500114000114100000414410014410104104014514114005515105555555545145414554554554545545151550415551544554555545555545555540155555555554555545555555155555555555545555554555515515555555555555155555545555555555555555545555555555545555555555555555555555555555555155555145555555555555545555555555515555555555555545555555555545555515555551555555554555555555545155555555155555555555555545555555555555555555155555555555555545155555545555545555555555555555555555555545555555555555555555555555155555555555555555555555555555155555545555555555555155555555555555555555555555555555555555555555545555555555555545545555555555555555555555555555155155555555555555555155555555555555545555555555555555555555155555155555555555555555555555555555155555555555555555555555555555555555555555555555555545155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065417991808 0x0 D0 7604 = true := by decide +kernel

theorem F : RSFrame.finOK 52065418000000 52065419000000 52065418997614 0x410400000110500114000114100000414410014410104104014514114005515105555555545145414554554554545545151550415551544554555545555545555540155555555554555545555555155555555555545555554555515515555555555555155555545555555555555555545555555555545555555555555555555555555555555155555145555555555555545555555555515555555555555545555555555545555515555551555555554555555555545155555555155555555555555545555555555555555555155555555555555545155555545555545555555555555555555555555545555555555555555555555555155555555555555555555555555555155555545555555555555155555555555555555555555555555555555555555555545555555555555545545555555555555555555555555555155155555555555555555155555555555555545555555555555555555555155555155555555555555555555555555555155555555555555555555555555555555555555555555555555545155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065418 * 1000000 ≤ n → n < 52065419 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065418000000 52065417991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065418 <= b) (hhi : b < 52065419) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065418 52065419 RSData.cov b hb hlo hhi
