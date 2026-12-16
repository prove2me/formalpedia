-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999709
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:40:23.533564+00:00
-- url     : https://prove2.me/submissions/7058d5bb-ce98-4851-98ef-8670c052a14b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999709. Every even n in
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
  0x80138100c4c8800608006ad022eb4804e0800e27008970806e0800985ba7bbc801c08000a30408e4809806d454008e0800d8d07905080681fa6e000ac080041915853880480800da3004c08845c08007130081c08092201b44033a08008f9047388802c114290000a0bbdc400380804cfd0032b48004b33eec005a080011b0616b0801408421cf000238807208c04f1000034806a08009f72613f0801208003b300827480024c3868005a080021d1cc61c801208051710008f0803c0803aa90005f880460800e2f016e3c803e08013f3227930801004ffb000680802969003740800631606400400453cc000e080013d01a30880060803bad00475c8024080134f001f5480b41af644004025b50400540805c09012dec80fe044588000c08001e79011608006080452b0012d4805406c194003002882c000608000c705900080240800c73003518802e080244304c644803006ec04009612abf015ac,
  0x805413030b98801c0802d4d00609081d4080108500805882220e0d54016e8e294800a8775c0801380818841002058807a828a94000a08000f10283e0802002e760000606861400900809e9500fb0c801208011a5005f908204080007f04e8f8806a1ed134000e2e97980004082ccb1000750800803ca000012031ad4009c112624001c02d75c00480800f4700171c8042037938005a081bd51000ce4801408c3953000014805a080059300e128802857efb8002a9a58f4010a08132f7000e3080241f590800d608007cf0029ac80025ff528001e1bdf3c000c080bfe1001a3c84e006f02c018601a5b8010e231464004608003fb211a1080320858d3500008c801887d814005e08018eb001800805a019f740056080f359000ee0802ea0c4f4001e5649d8005a07b3cc001e0f6b58000e3809840022,
  0x82c8ab000400801608021b5002a248014aebbfc00240a0dd400660800119012448800cabf380000a08030850007148054664b9c000616e6d8002c080120d019ae08046083bfed00009c83980800e2f37f094809c1829d4000a14d1f800b4022c50005608001510549d48070285b4c0080080055728c97c803a5e6950000c08003fd085818801e2b848c0062044e78002e08237890002dc8068088f9c000608003d70076608018096bf000fc100025902127882f80801bef00133880840844800020080004f080011903a4c10046080e6ef00059480148a8bf4002e0845e5d0002d08096080698300030c803e7d5868017808085d50039d8801822060800b603681401500824a5b0002e480e808090c1003d5c812803e2b4000444c994001208015b500eb50802008020e30f59308076a11fe4000edaed380004080010f08001a5041c4100025d3784002a,
  0xc21c0001408002ef0109e8800aa9fa9401040852bc0082034ba80018080052f0040f8801a080df33003164867c4447a4003e6df7e0000408dcec7000018801a08001f77c0fc480040800fbb03c9e4801803990c000202b408008e0bb46400020801c73002cc88024080006d0800089024a41000a0808023003d2c8014082ac7d0001048036093469f0000388004d9e390005008002a505821082529ee894007608086ef003660803e5690ec003a08018f5005730800808042190033a0800c080eb8100098880160800557012c0c805a0809749007a88800256e61c0082034e6000320871f3b00004c8058043e2400f208172d50004488076080a8c700105c804e0807f3100672080cc2826d8008c890ab0009c7014f801540804e2b003ed0831808019cf006ba082ea021c7c0016021660006e01cebc0046081326700016880180478c800389a6c58000c,
  0x2537100120080085f023f70800808001c101fea0805401c92800282191680078080065b13978880d8080009d11fd7880080342b80078aaa5980024080052f0043c081085a8830008e77a45c0020117fdc00941dea340086058d60006408000e509b868802408004b14d157080120c9c3c006e087388b0001d08610080006b043ad0802608297cd00041c80900619c400100800fa10cd404809c2f499c000808055e700202c802a0803067000cc8806008000a308000ef28be79004e08085eb00e9cc802a080018502ffa8811801ace8004408000830300a0801e08078dd002c4480160800bb90073c880020752cc008208004fd011310803e0804c8d00290c804009316c300002480380802c870463dc80180805f27002c148070080961f001be4802a0800b8d1b19e0800608078590195cc800661e858006029b2d80020cb13e8016008b05eb00001880ce0a12d4100001480280bafcc004e,
  0xbff20000160b00ac003c08002c574568c807e08004d5018f6080722ac5040014538634001e0800427011638800a080229d08322c802608034f1000a588048723d5800fa08225310004bc80aa08005510493a081140804465010ce8800a08000ad01d22c8062021b20006a101a3c00a80800d0119218c808008010e7011c9c804008059f30023348080080050961cf0c8052c0a188013a13e3c401c2a907200178a4c370007e0838a910003fc802012287c001208004c119d89080160d707c00240811359000114803e71d8600030170f00015415ea48002c0814db30004008070b9cbe00036d47f84026624ad18001608027ef0023ac80320800175023f188018111d480010065e08005a0967b3d00000c805469975c001e802ef0005c07d70803487fa82800d60800c9100129c80cc0262d40032bd86800088,
  0x80077901bdbc813e080010d0fab00801404ea58001602f1b400060c48600032080341b0010f4826a2ac9f8025e0805fc50114dc804c08003a95445fc824608000e302995880500a613800be080098f149e7480081f4e4c003a142b7800a20284c400f80803ae1037d248142c8d57000202e447000ca08190970000e4801208039ef04d838801e081392d000c548014080040f00884c8052080038f018930801aa3e5e4000c20023c00065d0428000c457f40000c499618007008005652d2a78807e080008b158d6c805a0800db709d3c880de0804751000624834a0a0d00b00000881660801fff017904806e2a47e000e86864f001760581540190080055701b894803c852e7c00020800f59004e98808a03d06400462d12d8000e06f10400a01d0214004408021a1015554801856e8bc002806f81c001a614bd00048,
  0x82f8d300020c80301a2c6401260817ffb0008f080544fbaa8000c080008b08004ff0552d1000c0e40b800640802b3d001110802a08005ab013df4807e1bd6e00066292014002608005cb0300e880040802383003a8082f408003552f1228801808002590190f8815008075250109c880909dc33800b00800c95016828802808015290c65e8802a080074b1300bc80262f59b8005408004b12c62f08018080386500068080ba080134310df4480402cefbc000608019990b7d8080320800b5100a88c809c06737c00e8080680900c27c81380830c0700039c801208057a100198080326d738c00600803a5b0082348006653230009008cb1001088a2720030001c66000705f07c00050137f60017408020fb013468805a31049c00100802eb700ede480260343880018213a480082098ac7b000024802401ce8400ae1f0140004e13743c001e080650b0089588036,
  0x80bd9b000c988022081f95100033c806012fa8c046e081a6802b408002a10055a08004080001d08002f90b90b9002408014b702d2d0807a14e25c003a08002bd30b268815c080e9b9000150807a1e5834002a08007c31000a88006080428300052c802e080039714ca008024080c39d001068804a76f40c009408009853d13048002081c4a100018880420c952c001e082d4930005c88012080028d0355c480342263d4000c080109104878c80b608001cf327778801803f23800062327e400460802333003ea0801a4ac3ec0106080032b05ca6087380cdd70001208003370b742c803208053230009c8804c08002d765dcf080a408a2d8d0000e88042080313908a9148094b25b1c00020800b29001fd8804e080032908008ad0055e5000a080a1b7003eb88002080598901b764802297b6600042080061100f60c80260807ef100053080d211a4b400161e6c0000080806db700c07080060b968c0010b1e04c0044,
  0x80095f0cc414800608000b508001a50aa671009808003d708944080280800e75083310801ed0e77400801c630403880801b0500c0fc812e08008531144e8806a9731dc00c60780d8006008056170045a88008080062317ffd88028704238004204a814003e085fa3b00002883fc343870001640251c002a0803b7b003c908032253da4002808009f5001f74801ab8058800640bb9e00032601e7c00120ada54900000880040801d89001ad0800686f4540014b57134000c7c658c00160ce3580048072a98001e080215b00525c806c0800b15066a7480141c09fc002e05e050005a080c3e900686480e6800810027c11c0a8003c313b8000120a82d4002a08028d9005698806c023770001e0824ea100031480ac09761bf00000c80440215cc00160805e270009788006080085d05ab04804809fc3c006c0800ab50750e48086,
  0x8199e5000220806a694134002c08f36b300001c803401b8dc0030098572500000c802068f16400960883fc5000140800a08013ff0013ec8002262228002801a538001a081a81b0002ec8040080b4c1004404810a5098900016080006d04d81480320800f07001400805298eddc00080801ff301c28c803a08044a5004f68802a08004430afa64801224dfe0003201c27c00660800e7d006950801c2c473800720800a9f0ae5f4808008009ef018bb484b0088745d000064800c080007f08000b34027dd00ac080404300b1fc8132080a7290050a0800208295910004e4800a0800d55005c8880140804b3100242080280801c4f004c5081340801f1b03f0e880cc03e770000408038e30016c8800e1d354c001c2beabc00440a6fb4018608000c1279da0801608002330d1d6c80ea52e2a00032080089b00bcec803c08006d90c1ea48022084540005a027c0c00cc02a534000c0808acb0073748030,
  0x8040eb02f32880661e5fc40002637da800220804ce703453c806e080010d021568825008a5d3d000078806699e7cc003c24cec400e6062068006c4ab640001608000e517b56c8062080033b048fd0803a0ac929700000c805a08000c5080094f0134b9005008ad6e30000388028080011b30bc88805c08002410b2e808028080817f016170813a080468104390c801e080240b001480845a080a5f700027c8122080a4b900087880f612e6e40088082cf750003fc800c62eadc0024084ec4001e080013d0336f0803e70cc7c0058080b1b3007fec80384e9b9c00e4157984000a020fb8003204e77c001c080006705ad5c802c0801c4510a0b48094080163305c4e4808a025a5800140802f450029e0810c08002f5300468800c080062f1df01081880800d1369f3a08016023b14015808026050680548502080051b0f9600806e383e0c00163d9d8800920c1fc95000004802a0800a972cd0808030,
  0x69c048008a080280300f7448032080005908000c10429a101f823d5300040083a3210003f080600802e5700135081020fa854000c0806e450003248096054c480044032de0002a72b0d40072080353b00eba88004b36b2000320801039000dcc801208003f1900308803426fb5000240808c5d0023b8850008006a157c148815a5d9204000812a4cc00480d321c004e08002dd1109788024127a9000640581b8001808012fd00d0f8806e080560b00119c80300816e2b001b94800498b82400ce0800ddb50aa28803405c4f00012080057704e264800e11d3d000d208000b304070c80040803dbb00447c807a01b0d00034220ab800965b0d9401be080b5ab000a4082bc16cf6801d00800f25002b5880280800f4f00bfe8800867b6280096080188f00ad5c801833f5e4001c08010210394ec80a208082cf00d0508026087dabf0000c4805808007e1262794801e,
  0x800f6b0019f4803008003590058ac81de0800d8d001e60803209dcb400ca0bfdd8000ea519f4001c0800b03164bec8026215c78009608000c1028a14801c0804c21030b9481100803b53000adc806c080909b009c4c809c0802bf3003d1c82bc0803aeb004a1c804e083cbfb000060806c0818afd000e88800808198410017d8800408004b140b99080380800e710f788080a00768c000681b5630016099b19000320251e4001c46f0a4010a080024b02a400802a080052f00c36480160802209000d8080320dd4940064048114002a0800eed008a0080080775900076221fdc0044085a2c015a08069e300103881f23e0fc4018885b69400b8083c9eb00023482d6080033d0800827004ab9000e0e1824004008003f1022e6c80240807673008f04803208026cb0c5ab08018080fd6f0002c0801003582000200800815bc0de0803c0a971800400d75f800560801337000d348052,
  0x80009d4c2cf080980802141017d8081181c173001100df4f000180803ffd0169008004081d13b0005b88030083ce17000438806808026f5013988808a08077d5000ae4835a08024d7000a008028082277b0000f080d40821ca1000248814a04120401ec0802eb7003a6c8042080259f02eb588004084bb2100003080125009ac00300800161011a6c807203a1e800060802d89028794804e08000a3026100800c4afcb8004408174fb0024208010026040001e086340300005480a408004a302ca948034095b14005a08000e50f36608066651cb4007a392ea0007e08201a10000dc808e33d4b8000c080079fbe461080060802cff012ffc804e081012d001c688038027878001c06582000324aacbc00d0080085301f554804e08000d3078540812e0804a7d01b47c805408058c100a304833408000ad0800427041d9d010e080008b08001511f2289013e413fdc0020080708700466c804c020364008008008e900a90c8054,
  0x808f2d000dd4803208073ab018bf0801c4afd48002a08006554d484c801208c6bc3000060802a03d3ec000c0803aa5004b5480740802485002fec803c0600ec00040866c6700024c80300817d0d0023dc80860802851001b20802e087780f0000b480aa0806d4f0016d08046369e94000c0801f97001c44804806e5d4003c080283f001494827e08006832c2e58800a0867361000054800608d43ab0000188042026a6c0038081b9dd0005148036041c68002203fb3400b618aee8000a080010f0cfe7c803208004930091a0800408032c90011b8801812e9e800200801a03000e388130080018575b5f884b808002ef0056d880ee08001a3872a6c80727af3e8000801f8f8001c08000df1c57508012080139f0015fc800208002dd0f3098804e0806817004c1c80244515f4001847ab8c007e0800a3100c9e8801008997f1000078808c060fe0001e7bfb24001608001af03c198809e080067900a7bc8046,
  0x8030ef055dbc80a815fdcc003a0815e590000f0801e08008e91f746c801408031c7002e04800408028490078e4805004f61c003027ec6c0006071c18001823fb78002a360adc009008003b90059fc808e3710b8002008041150016b8815c08002651fec80802808020c30910508048080038f01a160806e080bdeb00052c83fc463754039401aa2400182bff1400480800b5d137bd4801803decc002a0806b050094208030710100002c0ab4d8002a04f454000a080085300e1c0800e08000a333451c80220800a99020820800c30fca8001801b858003608071cb003b94801a210f08000485f3b0001a081c739000c8c8010081048900024c80140800e2f004e648094081399f00231c8044066c4c00848d0dfc002809b22c0056257a400096080059302c23c85a6593908001e08001bb03db0483c00b8124000a6957180042,
  0x8010c90049a4803c08095cf004d7c802a0801795003b8880140a89d0012608e52c00101d68d4002c630094003608008f5040dc0802a0802f7d00094c80f4668d6c002408014453177fc800c08182e10005f4803e08077a700117880102094780026948a9c02a0080060d2397048288080ce510019248070080068500b0f4800c0800be10b5524802a0804e79001aa0804e4071b4002a071eb000cc9c0a080018080112702e998801e08002950070d4813e100000d08000677ec391005a081f9c00bc08012bf0c2ddc80ca080015d010590804802ee60002016a5600012080009d01738c80060a5530004c01cf68001a080269f00bc5c8012080055d0b0500801812a81000a23fbe1c00d0080317f00144c8114026784017c06f05c02800800d4f017934829a080da71001ff8810a0a58d400340801db30015fc803008003fd02d7bc803608000c7014fd08006080003b080013d068ed50068,
  0x86749b00006c80680848d2b000194803c062d74004209ab4a50000208024431bd8004e06df6c003c08b496d00004480100a01fe500000c8062032660001e0845535000034803cbbb704000a4f80d801d6035734007e0821fa1000070809c52a6d8038e080571f00addc805617e490000a08003cb04e714801e08006ad0023a0806c080010d080019907e649003e0836f7700051480307f5cdc008208007c359f47880429bef44010e080048100d3f8802c0800089028a3080161a232c00a808006bb0055bc803e08017ff0520a88012130aa4003608034970004a8800c0805873001b5080360800529008d3480ca080013d07bed0804a262144004c08001df16cac4803c083e15300003c8044080480b0371b4805208021f5000b4081d603569c0046080001f248e9881e21614a400dc270e9401e80800f5b073c9480040803f410234b48036080298f000cd8818242e90c00ba08008e1010c708076,
  0xec8b0002a0ee43400601094dc00c026e224002c08099410016dc80dc0800d850050f480c608002ab04e60083e60abdc4004e312788001e13828c0052030a98002008026ef000ce8801c6048c0002a6a322400f80800af101f70c8058080060d0045e4807a04ac680046874074001211d6d80048082a5ed000078804e08028ed016af4807e08000e96c168080540803cdf000468808c08006656529408022080808f000204807e6c2b8000d20803bad005e5c80020252380054425170005a29434400060807e2f0005f08078080080f0804808018478b7001120e0d3c01ce14d750005408007bb033648841a080003d1fed4480ae03dc6800140808b93004f708054420ae8000c08001eb0099508012020b240012080006718d508805208031b1003b1c806c0886fb700003c8020ae085c0060080193100dfe4802205f8f800de,
  0x81a5eb00209480320817e450000a0803008009d9003a40801e080434f000a8480060800f590a2448803c0803f67000700801e10280c001c080035f00defc801e080e6b7000510809208399c00180b7d1c00303a2ab4053a0802db500204880285720e800020f887c00760801c2d11e21880480800d8d00106880140891b35000050800a08008ddbd888cc00e080970d002000800a08058df008e5c810a04f4480174080603701609080d20804bd90026e4800a080102b00a7e8802a129324003c3227f4008a0804a7d00f138802a08000c19cd104801e08d9c19000018804a080377f0005e480060807e7d003e3880b408006110091408004080621d00592880360805a5b00504c800c08019510a6fec8036214cc8000214db240004553f2c0014080035f0055c4800402856c006608005ab0092408030401d600006020c1c003c0802a5f005c4c802608000bf08004fd0288b1026a0800d213e4784804001b7140006,
  0x8003df03a7a4819e01b6e001ce060a9c01fc0a6f0ab00000c8012081825d00034880180ac0c800329a314400100853cc500003c80180270fc001a080008908001010fbf9100660bf17400300805a3b006f7c800a0b211000d2c234cc005008fa5c0034080393d00057c801e067a5800120800ce501197c809608033730009d880d40800ac1004f9080fa08031c30029ac81aa08a5fbb000018802028aa28003c0816f1f000230808e080a3af000504810a03c200000a08000d3015a4480720804ec10015a8802008355150000688030080160f0e8a9880a80800c770b637882140a31d001f40808acb002768804c2e87b0001a08063430048a48058080008b0690fc8042095d78001e084c7410001d48020080c1e100661c80040998dc004a02b69000102237d0003c08004454b9ca88096080efe90039fc800e080016f0278508394081681100091880ea21881400020ccb500046,
  0xd21ac0016080007faf0758800208104cb0001b4800a0800eef0053a0808a05d69c006c081c00300162c8050287a040016029388000e08008412f9224804c0894a330000b4800e043988001c0427e0003270f90c002a080149f00933880a6066954000208008db212f9880280800a970ce7d88024ae30c0000cc77298000e0811fcf00097c801016e84c00ae08c3d000f60800a9300326482b2080039704b3c080fe0cc5f79000004805a1f0d300018080023901c460807c4823e80368311588003c0806ebf009b6080880d9ad000328819cc0160081d47300014480300285b400260800cfb8777c08036080013d093c2c8012080050b043d50801c0800815226038801a088436b00001c80580801b6b00132c801a14f720003608000b3045b84800a081a7af000720802054e620007c080094915dcf88068080c57500380880280803e87005a1880a20d188c0374,
  0x6521ac000259a2e0000a4b864c00900800223008e1480540808e1500285c8042080006d0800239024a81004e08001f7133b6c8014080023b00a4a4803408f2ec0036080629b003e2880a408001150f03e0804c0239e800062a483c002408002e302e7ac805cbcb46c03b8080174108c7fc84c8080025f00b1b48018080526d0017c4803208006850226a8804609d344000808003fd3c51a4800a0800599005f2880c00fdf0800320c28fc0042036a9000480b02c0000a0d68e4000808071210006c480ba02b628007208510c003c5b234400040800551d200cc8008080ca09002044801c08008ef008cc480360cabf00056c2e5ec002a0800595bb2d3080300800b9b001430807c08120e9002ec8802a39722400547637dc0032a641e8003c0346a0002a08032990030d4803c17843c002a08024c5003040801233a144021c08018eb000a3c86c0,
  0x51eac0024251634002011894c00304c6174006a080004f0800097463759026c080602301ca50849608d2f4003608016190076c880480ca098003c080753d00cff0801a154b2c003402129400260805cbf00741880a0078d98002c080006d031490800a081ddbb0000fc809e4ab4c000342b7418000e060e9c002802a8ac002a08000c108004c1044d19002008006bb08006f1002c1900163d85dc009c17f4e4002a084e44f0001208030331440005c1dbc18000c04d450003006e59004800813700028080064904194085000800923006140802e100003d0c8424c01e0d9788006c076d100006a2c624000808001f301d0cc80600801e6d015c44801008001b700a3ec803c5c2cbc00080299cc00300971bf9000014803a0805e8500097880540818fad000cf0801e0523ec002a070a400092087935d0000dc8012082b81f000068800a,
  0xbaff8001e1c045c001608010f10034208032070844022e7f15a0005a01cf9c02da025ae800022a10f4005e08007cd010e48806808135fd000878812084c26800405eff0800302154d800a205d6b4018608c6301000018803c080018d1c5600800608015831168a4800e0464a800100800685250788804a0b23dc0036222628007e080097175c094809a03ead800500800c0700170881720800b8907820480a2080028105c940800c1459c800320800359048c1c808a080229d0097908190163f50003c080dcdf002aa8802cc823c00358d93d700002080b855000454803c41bc4c000a08016c3005700806e024ab4004e080060d4b8188804008000c5080021d016ab940600803979032208802c0801df90988908040189ab0002c0807f4300267880e4262370001c132d08000c080570700e100803e5bde5400126adce0008e,
  0x800ffd001c8c8020666a340648438e2c001608005e7085f98800e08ae2fb00002c80580678b4004208724e700010881a624133c00400800bcf00cb048012080010108001910125b90020388298001208115930006bc801c08002d709f63c80a29f33a80006080c919004d4c801e08010f30020a08036080067f07c49480320804e5f007510802e027bf4000c08032ed00189c821e08007d30031a0801c542dd8002c080fe410002f0801e0913a1300001c8006080036d01ae788052080ddfb001a34818e0800151059f38864c08015370024f08014113888001c2357d0008a5d66fc00320d4618004c0408000008042bb0002e9216b400060801237003258800e08166c10015d4807c08013eb0efe2c805a08020630195c0805602c504006a08285e50000c08032d3624400060821a31000370800413bcd80050262e0800ee080019901cddc8078a0128c007e080036dd84920802c,
  0x8f339d00005c824a01a7a802d20802ae30027c48040090e6400540800ce54def74801a4c3028001008002690aeb2880860808c3900b51c801c0a1eec0012080241909d440803ca068d8002601e20c0016081c8fd0002d0801e25641c004a08002e3078800803a08446b3000264806611fac00042080024b05517c804a08001c10e087880124529d4015c08bbecb0000148028158934015e235dc0005e081dd5f001a1c828a1cb35001c205149c01da08001bb478108803618cc2c000c080013715f164803a080010d0800115035041009c0800565ce167880b40801b59003120805c08001190143988004d3abe000ae02901c000c0f5c1c002a747498003e01f12c0046081a7710001b0807820bfe0006008000f10bcca0800c119148008c0815ba5000cb0809610b95c0012021160000494e7c80030080122b02fa48804230651c0078,
  0x38d2e0012a05e5fc01be0800313006e9081c00800f31001fb0825408013f90026f880160c72cc005008006f706523480820819b8f000d98800204ed6400120800ceb00b1d080ca080047f10f404806608d576f00003080600c0b70003e084901500014c8016040db800060ab1bc0026080049300335080180810061005ce08096500a5c001c0dfd0400120801b6b0013f8800208fbc400cc0b81fc00a60e8710004808001c901146081dc0c477800ac02391001580882a001000802ba500762080d4081ea5700036881f20800067080006b11f83d021004eb54000a08020c5009d2080240b0e080014080642b002050800a08005090800617004af5003208077c5003478809a080425b0004bc8018081b5bd00015c800c083aeb9000054812c08093b30102548012082d55100024080145ea408002a080582b0024d48010059fc4002a0800d0301edb080bc081c6a300048880960227a40228,
  0x804955001d348026080526d004880800a10c05c0018a3e12c001e3c6f00001a3b59340016069de0007e08043af007f5c804808025e1000fb480bc096874006a0d39f8003008000fb08005170263e9000c03d29000263c24ec01380806c7700244c802e080265908e2d880260ef4ec002a080003d06f658800a0800623008a0c804e73c728005c08053990194b0806c08715450000b881ec045880015c0affa4100000880be08003cb01a4e480602b23cc001208030590009188060080127d153ac880a21a4bf400fe080510b000508818c080007108000b5b77af1003408003fd08006b90059e9000213a39c0018082a1fd00020c80f4133374001aa34c68008801d6e80062080045d01867c82040426dc00d8080049d027b54802808190210006e48012487548003008000610800445059719001e080051b0a2b34803e0870a0b000080803408009853e1468803607c08c00b44ef48c00f2,
  0x80083fd53ea08020b00e60001e0c8a2c008208005ab00462080420e9bd4006008002b3aa1f0c80420809b6f000618817408014a115c03082f443321803ea08012234a8bfc8032080042dd86cb080400800be9007a10801e0801d89002c6480260804fa5009688808e082bcf1000054801a0800b038f54f880300803805002c08800a5b4cac001a09ba26100001080040804f9100082881048ca700001808009e3001970806602be8c00100313bc00200800119023d7c806008006a31ae81c80360808b5d000c2880a80800ab502cb28800c1f6bb0003008003a17e8e70804608016c3000d5c806e03612800220801051022494805aaf08300104382e6801800800dd50731d88046080169f1a354480de1a3100001408020b10057f8809a0842f1700020480aa080065b013e5081aa2ec0fc048a08005ad002d18804e0801387004c2c801e02a99000080801ea1061900803cb903680016080022317a0848048,
  0x5f0380010080098f00aa28802002bac8001604038c002c08003470065fc80840803d030023b4803a0281880054080024115cb408008080015b010450802a080560f00a77480ba0802b9703020880a608001190638dc814408130c00e60801231183f98802a5b007c007207bfd0004c0af48800021bf8d40066081b3ef000c68801016b7c800200801a9301a738830c0825a290004308378088f400016091a4e7000024801e08000d302bc3880660800eed00168c801e08010e7019e90803c2d52c80056080283d00062c80cca60d14002808019ed000e648014080394d003efc802e0800065029040805a050f6400660812ca30002408020197c00005809187cf000030805c3931d80064080085d798390805042395000f6080193100b234803a0803eff0005d0803808773270001a080367819e40052043e90001e08190d30000b4802a08000df028d4080061e240c002a,
  0x800df3463614809c080042d003aa4818608006fb006750804408a77e3000058806c080629f00145080e89e4fc000cec9a98402e808006f1086abc81aa0800955464c0080c00804c5700ed80801c3ea2e800503186680016080179f00ae2480300a63440054080009d080010101bb1d001e080fd9900010880140800fbb3c07108076080048120d99c800c04242c002008024b5001744805a08019b101feb8828608000e3037d3480d2081bded0007f8800e59c10400f6080758b00f82080ac08017e90b23f8801264ee34006654f79800060f4cec005c89f29c003a12bb20000e1beec4002a060350000a08018fd0041c480500bd65ef000004810e03b2a004c00811555000d20800c0800c61006198801a08017f5027ee4802e08004430738a880723af974007a080ac61000e6080641629480030080151f008b0880d21c353c00d25ce6b0001a08024c50658cc800a080a40f000b288050,
  0x88a19d000028803c08006d3bbae40802a080041b7bfa54802e0800f4f00141080500399d0004608006df00b81480aa0e5d500052c28c740030166044003c080477d042e4c801408097b100025480360a6780000c0819fab00198880f40d668000a2050244004801ee7c018c2a845400961a488801940c7fc0035e0804e1d000b648050092d5c00720801f5102ab0080406bda80003c3aed080032599cbc001208007516ecf80800a0803437006cfc801e0800755058a70801408039a703c4d880300800859028138809c2ef430009c08000653a9af8829e08005cb080062f00605500aa043558003a08014cb2de81480180a373403f22af0a00042080285d014374802e080071f0140408014080017508002d701bcc90130307968004a0802f4d005a94801c089cad30000b4803c0807835011904801808280fd0001bc800e080041b309a88807808017950015388064063db0001e,
  0x7318800018080035b08005fb007f510038081012f0025a080300800239196e808084154838001c85fec00044080bc8f00089880d608004bd297684800e08002832fdfb080540800925072d48800646fc640052081bfef00025880861e830c002e08013bb000c30802c0800f95125a5880420800a85002b34826a0800f29007b80838a0800c9d006c04817a0800a31001d7881aa1ad3040070080bd1900297c80087219f400060800a811ab858802210509c002008000fb02371c80280800b8d00326480680803445007dcc801c08051a700cf2480420852d8001817e21800da04031c005ebc2ab800062284a4001290a1e800cc4186e000980474b0003c083c9e30003c8819608031610495fc8054043c1400e6084f1ab000088855e080044f00fe14800c90aa9c00823f2640002c08003add3e9f880100800e3b1ffe78803c02b4d0006808020ff001a80801c080069d0357d88008,
  0x80550d00d1c48008080bf0b000cc480040373440024080478900165c8006080055d08006d3004cb10038080011b6ba580801201f2a400542f1814009cc41884005e029340008a058674006608004b1368fa0800c0805d17002a78808c06e81002a408000bf01303883681ba3b800fc47f260004e081eff10000c4802e0800d553d9e18802408035c3010da0800634dd0c0080080038f01165480ac022bb40086035fb0008a071984002408423ad00004c800491bccc001e038d3000240e15b800060804b650008048036080157f025a7080aa8d0aac002e100002936ac20806008314510001e0800208005e7006044808210e1c801d403147001c2080e37700056481940800be928dbfc802408001070125848046082cad70002d08066058bcc0258080024b01e984825808012fd03fce480129fb460002608002d7028b94803c750004000a08007d3004d288024,
  0x75da001c02fe02002ae0626e4003c26353400420318f8008a083ecc000408001dfc64a0480480800e5d0264cc80ae080038f0d218080b6080844f0002e482e2060530008208205b10000cc803e95cf9000160844abf000144809608021c110d658803008003df748128802c080f79d002840804c0855d3f000078806c0801d1b004950800c080031d09fc18801e0806b3901566c807a7bf2980244cd038000980800d8b6724d0806a02e374011008020e700432480c4085309900027c805008172750001fc80060804d0f0003c88088080009708000c701add9004808003f17012f880740eb66000060800b3f00f12482c404249400a0080036d010c8c8038080d60300719c80162179b00084080020b506ef8805a5cb6a40002090ef5b000010802e080130709dfbc801208005ab693090801e082bffd00009c80d4080d10300116c80b408002f50326cc814e080005904d65880ce0801675053b2480180816619000b9c81f0,
  0x80041902db5485980dcfd40032456b20004c02c8c8004808014cb05bc9880124ba58400480803afd000474800c822d2c009809ccf4500001c823e08012530c924080e002488000060804d8d01a0bc803608005030d8c38800624a00c001e08005770345408010025e6000360804a7d020afc800c08007eb0a8624803c0802c9f052224802006df34008408010e71f6b64800408004eb033d2c8090080042729de7c80620807d33000b90845a0800137080028107398d40e408005ab02f91c802a08003590386a0835008003d100400080ca0801a5100dd3480080c08d40012753fc8002a083032b0000c480420398e00042a8f47c00060842dd9000050805202793c0032365b48000c0fd67000040859063000228803c0a1f700048081fba10005a0805a081645d00210c803607ae8000ea1150ec006808002f90106cc8076080e1ad0011d080200801a2100d270800c027848009c,
  0x7bf8b4000a09f19800140801c99001580808819da9000f20800821449b0c803093f11c00546d8d0400060e9398000a0801b471f6e9c804808009e375894c80b6100001d08000b5229c59402a03d76c000408121af00077480320804a5d00dcb88042080038f329b5480460809fc10023588024080259303c870800808025010def4080400821b170000c08074080282102c9f8813808001070439b88030080399b00851880821ce47400200814329002e7c826e0801549003ee881ce0800b6503198c8362080080f03c1b8801e0815a69000244800c7abf0400241f397c0070371e140002abafe800840800b11645b00803008119e90001a0803a080427302f10c80180801d870405b480300846cc0024080191b05d504803e080024105f75880160800f6b0cc42c8024021a140084080385f00ce0480aa080040f0322a88028080a2890048a880020810391003eb48010080f3fb005c348038080071312337c80307e5eac00a8,
  0x63c9000260fb2e4001608021af0b1cd8801e1f94c400080801517093e3c80ba0800617002488801e030224003a40fa28001408007bb00df40800a080037301d07c800c1f8744000e0800337005df880cc1053200070ac3f80006e0808e7f001274804e0800ef90054f8816e080018d04ef14873208001b1093ff8800c0804c4b0230b080280811509003060800603df74004808079af000294805008003cb2fce8480280800f0b220434800813e48400280b277c00420803c97009450800e080bfe30007c480040814c650002dc800c080e3e1006abc80a4080228501fdbc801007fc8c0006080062b0c0e4080541bb208001a4197f4000a08002c502b11080960800c5b0021fc802c5d035c0006755bc0003412f8e800602e0cc8006004f69801520807591007f0c81dec64c38045e0802fdb000e4480d608017b91df7f0806043abb0003c080ca09000198800e,
  0x801505012630805a08005650047948078080013708001af1534ed003e08003d101663080060b34ac00be080166d0255a8808c080d4f9001bd08174091ee8000abf082c001a080080514c0208498030eb001fe0802cef0006d481aa95db2000281b6930001808005fbbfd66080360801a4d000abc801805589c004208075fb001ec0800e080357b0041448016080028109dab8801a8c64dc001602fd48004e08464bd00003c801e080002b49f5c08050080ece7001360800c08004eb007e388006720c5c009a3d9e78000c0574500018080119b001f808006323f040006080004f049458801e080035b2e089c80840803217041f7c8030084e9d90003fc805401f08c0012031e78003808002cf014558802a027d6c017e0800e5d0d2a98854c0d85a00024082d7630000d8807402dd70000434ebe80012082d4c30001748012080002f08000b351c661403cc17c5800bc080cf9b0007108070,
  0x802b97003cc4804c51255c006c0801ead083ed480e00eef6c00b405ce34010008003e51d61e4806608047ed000e88813e0806b0501797c80722dfd080002080061103248c801808049e700bb9c806608d1c3500002880580e11c80002080c0b500049c802832feec00c8393e9c00de0813e0d000a188030080009517d748802808005a7008fe880f091c4b803b60800191012afc81f6026b80001e852d8c009e9f51c8000c080095505153080340800e8700e508810a077bb400046307d40134aa1604001008209290004d480200651940012117c80003c08017ff002a2880280800335d11d38800220e75c00180803bcb0015c4800a4b53d00008080092316a0e0808a08048970006a4801e294af0000a1e96b40002080416b00062880960806a690120ec80100813195000a2c80061d2e600018080060d069c90800e08008e1006614803a08046a9006ae08048,
  0x643ec0036036270000c080b5ff001758807e08057a90265d4805c02326400e4080015b499ef4807028046400d82eacc4006010ab5c0018595f2c00ce0801fd3100ba0804e55cbc400de6085a8011214fa9c0048080110510638c8002080183700395080823f9f840014440164003cc593440060c7d6240048080122b003b9c847e08002236d7220816a08374cf00055c800c08004ff01e2a4803604cd78002a0805dc1001054801e20cb7800ac08b0bc9000060802424fdc80038080161b0032a880420802ec100332c8016694788000c08005cf004b6080b0080079d07b34080700800dc92812e08042087e64001e0800095080038b03ac2100240800b6f001ff88086020fa40046080005908000fb066541019421a7a800523bb1340038082667b0008fc80fc080121d13f8348106080c95300018082360800281018394806c049fc400461e43b0001a,
  0x24480c000c6dde4400420914bbd00001880320802a2f001084801e0804c2100d3a880660853ddd000064806c08003a9004b1c802e18f4f80150283f9804080b0b3800380800b110026c8800c08001f35c37808018066a1000040cd098003cb32e3000060334bc0012080175d145020827cbfe7280146250d5c001254f148000608009ef07ba64807e0a8650001808535c7000040806a097a64001828c0a4001a0800905003b0880220800287189054800e03e90800a008005fb002fb8813e0801337006d74803208003f5004e9880660800a63142fc4800608040bd006e308040150a50005a08094e70020f4804408006850357dc81560d9528038a080033b005434829408035bd000934802a0beac8001c0801bc5002700807e03d53c003008082cf0005348002030ee00010080329906c480803609a6a4000e1054b8005408016b5016510806a,
  0x33540002c08013910b3a588028096af80036080187d09cd5c807e087790f00003081340802fed0099b883660b823ab000004800cc1160c000a08052bb0003308080045c10001008002c508003b900a2f100780827e5300024080cc10a598029c08016bd070850803c066f0800300805ea50014488046080083f003b94802402b4c40038044354000a084e40006c0802b3300d3c880500306f800221bff9c001a08001eb024c10800615d55c00c40807b5f00092480782493fc000e080592102237080220804459000d448072081aac5000cd8801a0b5ea4000a089fcad0000c081a4081b65f0000d882c03e7578006c08008bd019be0803c080029501763880480807bc70010e8800c08014752ada8080360800425005df48048080005308001cf14a44d00400805bb1009c6c807e048378007ad2d5c4018408023a702619c82060800191017f0080529061a400260ebed00072313ccc001c,
  0x2c6940001808006fb022ad0804208300a10004a4806e08000ad01efb0807e3cef9c005a0801d1b19370081080fbad0000a7255bc004a0800b6f001778804681daf401dc4db6dc01bcafa624003610f960004e08006b914cb34804608000a30be578800c0849163000060800608006070031d4800608000bf080017f11b3c90056139a0c00be61c92000626209d4000c080090500b11c80b8080be2500066c80ba5c59e000f0080001f087f0083b6045d94001e864cc800160357240074034c6c006a080121f001d70807801cf8000e00806fcd0003408168080088300bd7081fe2bc2a40004080025927c3b480021a4958003c03f1f0000a080f2b90001448008222944006608d59a7000080803016f6a0002808001a321645080140800bb90020c88058506a18006c080165500ff608038048a1000a60838f9b00012c8018022d7c00ba,
  0x800f4d014358803c080371b028710800c08036e300058880140807a69000650804008021e5054f90803601c6a400140800d01012254801e0801c0909eba08046080cc9100552c810408000b308004bd04b4ad010c0800f7f00189c81e2bf2c7000300800c837690d080520800aa9674eec81faa8d82801c806d208002e080064100b8ec805cc0773c001608203b300010880601c54f8003c080094306d83080180800047080022304a581005acdbb34000e0c2090004808001c9a5212081920803bd70028cc803408006497bef4c80060800925024c488086024a640042081b7c10000c88052a2e8a4000c0806ddb000fe4804e080e2cd005ee080302fc4c000128ff334001a0819a470000b8824a0220ec00de0806719006708803c056160003208065ff0061fc80101dc0c400b67be0300048318e6003769832a4003e080085f041168802a066254001008001d303d4c4803c05a39c0006,
  0x8000651323fc8006080ca750005a0802a1324440032d7a148003431578000a8bf18d0003e01a5c4006c61575400b4081c67f00112c8076080020b042f1882340800665005e208422083b1d10000ac8034080010102003480a8aa5584009201bb00000c0800b93004bc880161bb964003003e8140032080cc0d0022d8801615f74400380808cdd00358c806609169000761a2404004a0948b00076088a71b00003c806808032b3000e0c807c05f16c00b00d1f44000408085ff0002f48014080112d15989c80060803e410058408024080092f0111e88018081b18004067ac580050600178002a037a1401ba08050b7015d20814626009c00845e56dc00484ab9340240080701f001a248070294dd4000c08027c1000f9c802008018e50156ec81ea08021d70b0bb080ec08029bf01fec881bc080122b249e208010b0ff40000c,
  0x811c770022e8802408013431ab7b0805a2832dc00840b6b1c001608027770d73288006089081d00003c80ae0811aa1000300803808006170046f080360800a130089b48012bb220000240de98800280800c830ec5c88006071e5c004208009a9011418800e036b0c00220b0598001e0800577011d9c80065632b000140281f80006527fec00483f6cec004e0806109012430805e0225cc001808114710007148174080005904070482e218f10804be89574400660835ecf00017080281b5e20002608008f908009ef001aed0024a75bbc006008ab8ed000044802444ed3c0084080507700031c806408090c5006bdc802609f35800180800a990533c88010080f265001e7880320800dff5b6f6c80160a6128004208067850018548018080d28b00557480e41b876c000801c3840060a79b84001e0800fe9001480809c0543f8006c4b4d5000e2,
  0x8001af081dbc802013dfcc0060088266100002c8078352504009a0802cb305b50080240805dc1000b28800c0b18a0003008008bd0537c0801458bb9800040801307090f30802608024b50150f4802208001a30a99808026080463900c8d4804e08e468002208003d700606c800808023a7008a7480ee6acae800620d885c00e810ae8c020a080039765484080da0814f210015a482a003d6dc00e40807b010056a481cc08060bb0004ec8068080526d0015ac800a0802a13000858802c026e100040896a90001a12095c004665ead0002c43ecf800240813cdf0002f080240802615005c188010ba1ff80044080357d0006208046080267b03aeb4806e08044db001e08806a0bb53c000e0805c0f00ddf8804015dd2800300801ead1523b8821c7f53f0005008043cf00041085e8080156704958080300807a000040c97f80078053388003c0800101087090808c,
  0x51610000120800c0709f29c802a307d180058041fe800740c55f00010080a2af0006f0801808033a303c66080900b05800066080023b066ad4814a0800293785a60822a080101f002cb4805a247918000608003fb35d62c80641a7ce4009e0800ab50039c880b40800de75097a08424964f680014ace290006c080046908004cd00d95900221f96d400240801b4100f30c802a080019902a2e8801208000e908001150a57bd0032080041b00ff50801219154c005a0801cc9004c888028080f2b10001088002219cc400049713f4006c041ed400300801ec1001a7c800c08091ed00027c8048080191b00243c81020800959025668801408001a300d15080300800cc75c7a10800a08002ef00891c8084b1b4240014080998500954480ac0bfc4c0014080d3a500166484a217815803e015d9a80030241dc800040800053042ba0806808006cd02ab5080040878e2f0000488006080c325000354800c,
  0x8007270970f880142789b0002408036cd02c5d8807c080356f05265080e6081396f002b54801808006f702110c801003006c0012080177b011b50804e70c95c007208004bd12a3b0804e08009eb00eba4805c08cc3c00c6080195b0a8b308094d57fc8005a08020e3000ce480de037518000c0864c43000060803c08028210b6b0880363460bc00020cafa800041734300012bee4a4006214e58800120802f29001b8c8088080064744c82c81f408004d504600c8118ca0e0c006201c85803de0800cf7031624802408002e705e234800a080062b00c7e0809c2d4518007409de40026a0802d3b01231c80c40803df30009b4800641b8d80018080018d06ea18801807ad18000c7efea0000c08c3cc500001880300800209014a78803608000ad01afdc80e078019c016c02f76c0096080026b0559688012080067902295c801eae4f9800020801ae3209b04802a,
  0x40741c02e0082457500006c80420551b8002cb024e0002e080106900111c81e20800bfb01f780811a080065b0397f4828e09d13000840f3548001c0538b0000c080bc1d0009d8800c08002f90054c08014081e6490007b88010098ec51000018801a093631f00002c803a045f30008a08032ad03a3a48018080025f04218c80ba11b908000c080006b6e5800802a0802f8100051c80560a0f0000540800257075188800a56d38400420802cdb007440800e525d24002e0878e8009608182c50000b481a6080a9b1000250800608013f90749fc8016080279d000ca880b4080025102409080080807735000260800a086e7910000fc803e0d9f3000a0080599f0031b080120db1bc00c003726c003c8ee75c019a02f80001b04c2920003a162eac003601d040000e080b32d000e2c80240d75cc0010080014b08001d302187d006c16512c013a53d710046c,
  0x16eb3800be023b5c015e0802149002110801604fcd4001a12971000b408007ed0b871880183d5b98027602ef1c01b65ee1400016082bdcb0001d48018080010f04569c809008006c5bd3264801e08079a3000828805a03fbac000208279f10001308022080316d000e7c80ba1143a8000e08756c700009480100764ac005603d4f0008a080046905baec808e080008b0bd60080e0080015b09adc080602a9b80002a0801ec702807c8088738594008c0800f5900277c800a08298d50009f0807804c800017606714402da0802335001920817008001af13ad8082ce03ae3c002a224f7000122e257c001408012310e524c8022080025f00ea00803008000c708b5608018cf2a30005002e7b0001808006bb0a45a0800608503b90000348004080a7fb005f94805608098f50039a0803008000ad2ee68080a053f7c000da043094005a08040670025a8804e,
  0x80def1003288806e080011903dfe48006da33c001121910dc00060209d000080844e1f00008080246a62f8002408341870005b0801208a13400060801d870486408004caec18001e0805d0b014d2480da1ee0d800401ce3a800560800175080036d01500500ca0987e4f00001880de0823dfd000144810263e3e8004296b18404f8081b8db00012c80900800fe9004e6c80265eebc8004e25808c001802f5dc000608000e99c4910807803b5600036083810500005c8040485fc4000e0817e330004a8800a0703bc007a36f61000600802a97003e308012080024b00be3480600800dc90017e4822001e81c00020800377a775d8803a080036d94d6dc80140804291007c3c8006080edf70052008010308d6000aa08019451926ac800c080015d4024cc803408040b70009cc808c08792cd00013c815a07d64000080804e5300bf308072086244f00004c8058086ee6700003c816a,
  0x8521230000e4822227709803cc051ea000020889ef300004c801008008c32376e48054080a1ed00039c80120801e2b0039308014b63078003c051e50001208154ed000184800c948644001208072fd011e1080361bbcec008802aad4001a337c40003608009d913a914811408005c9004e9480820817959000198801e080033500690c806804e074001e0942d290000208034080632f00b38881f40412d0024c114628014405cab000960c4335f00000480e2080030506918080d80800239080025f00ff910078490920001e1d9ea4001208007cf11ce8080260804459002b34805e0800133036f4880380b8268006408000bfaf79408068abd93000063af00c00180806f3d0139dc80180800607013d0c803c0801ec10035a4801608000351c3fe0810206450c021c064eb4027c05b26c02520789a8000e080032b7478ec8046af6e600020661e20007c,
  0x8000490ddd0080f2080a7c9000d2480180800eef011384804808000df08001cd0584bd0004502764000e08006b90034e880820305f4001e0800209007e48801e5a183c001a0800fb30010a8803c09c110004209d4191000014802808020fb0074f480260807fc300713080067ad91400d281c14000045192b8001a47a41c007c0f1cbc0066080022d0cc2408066315fe400d80344c40002290cc0006408001fd057468816a09c59bb00001c824a08070c700123080c20833ffb00018483126cfa78007c08000538612108092444a3400243db0f4009608044bd03f0f880040fb85000240796c8006e081d6bf00011c807824a40c00b2080d68500019880300801bc5137bf8800e0863d5b0000f48012024de80042059d040004b03f0400200350540022081e2410007c88066080007f03cf3c812062103c0066039030001e08039a701098c81ec,
  0xb203c002a02a2d8012c02a0d000cc04bdd8004608010af00bab4808a40000035bbee880600821f65000108801e0800c31057b4c804808000bf080015b05c97d00481cded4002608024c506559080300815e3b000a3081c602f61c0242080033b00fdc080b203b0940086080c8b700029080060811bc70025b4800a12a6500060080541100a2f0803008005fb862fb0804e136f8c01803a0adc0294ae021c00860916d1700004080160232bc003c4b099c0018080045d034b9c800ebdef50005205948400080318ec00240805a2f00158c80100a7454001233e070003e085d42500015480460801391162d08800208000610302fc80c6090470500002880820807633000294800e2748580036080074b061004804613ffe000840aab6803c80803b39004288819c08085db0116708068080357104f1c083300501e0001c01ff380018031338003c,
  0x8007d300432c80a8061884001e0800b8d1c1850800c139c680062080010d10b91480660801567009988803c157730001c1180f8003889bf78001608000c50800269101725006c44de7c0006080064709df98803025fc6800060802363002b2c805405d12c0042080031300eee082b8c0ed3004e84cd56000520800dc9007c8c8038364a2400340801ad50707c4800208072250006a0802e0289440006084d5f70003d8803c095940000808430e50001f080ba08010a30017bc80280801d7d005e448020080395b00175c808e08050710224d0810a33d61c006008001b10eed14801c084025500006c800813dbac001e20d6b8003a0815349000e1c8050c19e64006a8158500126080044502151c80fe08002c5027418805a02cb240028080432500611481f452724c03fa0802ea500b92880667d29ec0024da5a6400023d3150001e028eec006c,
  0x8013690175c080cc0801f49033098814406fa6001740aead8000404b63000120a907fb00000c80260cae400138976f7000162e3e3c002408492bf000384801208001e70fedd8801408006a10231108028080003b080008b0a1c41000609ddce900000c804e08048790015a8805a556efc001a08005db03d870800a2d1dac001e01fe6000243adf280024020fd0002a779fc40030087a23f00003c802008002570093c4804c08017270ea87c80420802231031bc08258080160f010290809e08003970071bc803008279cb0000dc8046dabb78002005d87802a03cf41802b80802ddf02906882440a9fb0000c084a77f0000a8801a8744cc003c0800d4f64f16c801e3ef0f00024626368002e0809a1300425480180801bd9034494801e08005b30031e080180803a4b004f50805a9768e4002a0832255000078800e0800e7500214c80dcafa37c002c0c1ff40010,
  0x19d9b0006c080c2d50006c880a6080239500087c82460479a005460802033000c6c80aa0801931099ac08028080040f687f90800204c724000a183d380042083776900009c80180845f1700014480021565e000728b25b40024080074b003b2c800417adbc0018080281b000ad48002080010d060e98806c0800ed500f8e080b40801ad5002b78802a08004a3181cfc805e116bf8007a0839d7500017c81cc080008b02d38480ae473700007802d5d001322c9d5400b62ed3c0004ed5bf2401fedc5b680052080049d005a0c81a608009eb9a220880126a6c7c002e089ef0b000018804a027c64003c082ace5000134803408068630062dc801208004cd08005650066610012d65b6400de145a4000121f9a6400080804783013d84808e0f3570007229b41c001408d40c015409960c01b808c7ae100005c81ae05de10006e09d8a9500001c81aa,
  0xc09fb0007008017c9001770805408a1edf000018801408005111ccfc0801e2951a400240806e8100215c806604f6d0001c0800a4901e9d8806e0f152c0066080ce930001f0807e08054130083ec80be08032a7051a9880e002b3e800580cea1801d408000290bb980846e01ac7c00621234a000120800aab010e7c807c8946fc0006080bc5d000228801407537000407547d0001470563800f008041b70051e88016080233502199c8008080009708000b501aaad005267f8a8002c333af000426abe1400422541f8006c080022d037150808208967db00006c81640807361004954813608001a308001f7070579010a08001cf1b59a480ae080094d002fc880d808004cf27d9b880b4080a60d000370800a39420c006608007130085b0801408013450026d8802e0800503012684805408008ef002bbc803022d634000208000c501c540808408007f70289b88088c2c47800180802e9d002cb88014,
  0x80008908003590754e100120c485400062ed190005a4e28a40012b6a1c800140e5cf0002808302570001208026081aba9000244819201fcf0004e02222c000a08001d30800277014281013a08002f50800745009ced003c08071f50066c4805808002ef0ac854804e08018f5043e18801208007d301959c805c081545d000ab48004080142100b51480ba6143100012080181d03123c803c0800251054834800603a998005a98361c0006080015b080017f061ff900140800871059ce08102089d2c017e08004a91e01e0804a886b040012080009508000b3071ca9005a4c75e400962520f8001c080004708001190d2e11006cbfbea8000c25b2a00020025ae0003a08009ad028c44811a0466f8016808004272c3a488354080018508001df06084101b2080351d0009648036080071f425ff0803408006f72eb7f88032082de71000524802e084bddb00007880ea0800cb500429c8054080019936f264804a0e7a58001e1ec7f40006,
  0x8003a9027ef880665b7c540010080690100099c822a01da08059a1c378c0078080094d5f499480220c91e000d80810f57001ad0801a0803c9700098c8004dc338c001836a8fc002418771c0032080154100119880284618680002080ddcf001d748052082a8b3000420802a08042dd00117c80181ad294003ea113a0001c0389e8000e05aa9c002e0f35d0000e217e1c000a080098f07bf0080800800133080013d245e01005808007511fc2308014081715f000308805e778a64002a080d4b10011e8806008008ef0d1088800c0802275061d4080240474a8000608001a308beb4803208026d5002588808297c98c000608000b50155b8808604774c0028081b2db000084801201a95800780800e7d05b5d88030080002b080004974ddf9003c08001370af05080180bee0003022c880401f20d2778001008000f1080017b0c3cd900480804a8701312880b40800371005a0080f0,
  0xba394800021d1fec00880800107222c9c803c45f234000e06a280002822c6b0003e08068170003f4802804a28c000803dad4002a08001eb1d770080284202d0004a0a9c1c007222a0180016080307d00501c804e082110003ea06094004c39f59400aa0801367061378803008018a70430e88006348d6c000a01bbb80060065928001208008ad007bb480140800fd1017ec4805e08000f183ab4080620801f0d003cdc805e0806f1700ffc082221fe12c04fa08002dd050ab88082633c0c015c080227301973480420800f6b11b4e880380ec22800301c93d800c60281cc001c74574c000c08000530800071049f5d0018080acd90002048038081ed81000f1480121f152800040800305061d10801a8e453c00060519b000040802d1f00d7e8801e0273fc001e019e90001a082922100005c80720691e80018,
  0x800ae70028cc809a0811f750004988006080204d0009cc801208005e700de188050637d9800a8084dfa70002f8805e0a3050d00000c804a055888002208002dd02e7f480442bf17400180859177000094806c06d0e40028080032909d11c8042081fcdb00057080180812cd9001560808c01c588002e14ac84005008018c1006fec8018044b3c0016080f67f000330801e08003b30e0f0480d85b917c01980809d9f0080c48182634190009a98a80400fe081171d0004a0845c080089b87c908808e08069c101a8ec80308ea6640090080b6ef0002c48012080008b0386588020080a331006e38806a0812739000144803815f1dc001c083c040056164200000a08052a5000e7c80320b3b69900000880840800935059d80803c01ca480096092bf95000014800a08002570075a88026650c3c005e08400070000c080c608001670256d48294080c7630010a48020080856f00061c85ee0801b311b99508064,
  0x18e810009001d11001063abaec03ec06bbc4019001bbf4005a080510d01186880080468f8003404134000140802273002cf8807e9c5e640012864568000a8881bc002019a38400520800067040800803808170350002f0800c08005170035488004126570002408002ab355bd8800c08013d9006030808a1e31ec001e080004935fac0809802da7001d8080025f9c7e60856038ad60022801d590001608004cf482634800608007f72190a880666eb2cc000808016a90055dc805427d40c001008801c700003c804ece8d2800421378140012080564b0113d080120800083080019107af1d009e0801951004f708028309900003208033730555d4806608004451035b0802a08009a30039dc807608001cd00e7908050080022300767080160801dd7015cb4808ca9e86c0118080380b00fc3c80bcb725dc01a801d5a4027e3fe9d801ce,
  0x8003d118ee5c801a0808963000920803c08000b31b4be8801c0387f0006e020264001c32051400964d66100066024b040014080069d0072a4802e08013070dc7a0805a0be0440002051158001e0800241038edc804e0835833000770802e089a53b000024801eda8398009608404770001d48036bd85e0004a08016af0c02e48024022c9400160800ae501321881caa47604001671e3c805c6047e1c000a08000c708001f3071a7900660800b5700db24806c080258100063c8294081961f00033c800c08003f1080044f0043450012050b50001e0834e4d0004bc801a0808077006ec080060802753009524805a080006b080008b039d01002a06d3840048089581900010c801c08003c706ab0c804e08069b50046c8803230c2440076080a59700b8f8800c0800133080059500ea61002a08018ad008eec808c56c594000a08003470176a0817a0800355040bb480ae090654d00003080da2547a4000c053b7c005a,
  0x8002ddd380008008091604500005080120800b2901a72c805e08694730000308012030804001440b5b40016dadca8002a7010f4001e0e449800720802a6500822c802a08000c101f3b0801409a358002a080013d0ea964801c129954002a2700a800080801d09118078803025f658001e1620bc009a1575d8025808fbf80200081ae3100008882ee01f75401f208003df0709e880fc080115904d4808040042f00002a0811c9b00083480ea0803703027ca8801804876800200800463011648800a120f0c00143460ac000c08009c704bfc4801618d1b800c603d7f40044082e6c300017c8018080092bd063c4800609f218000a0805ed9004b3c813e08097eb00019880b6080015100b57c807c05c16c0006080011b03e7d88018024d6800ae0801645051bac807e0fd710013a08056e7002734843e080345500fe208220080071316a9a08186,
  0x800e2f2c24a480640a3617700000c801a2e55c8002408011ab18cb30809008219bb00007080180801ecb00092080406685200078236010003806b8c0002802ecb0009222862c001008019930138e480360800b8d00e3408054080010f01507881d06c5df8026e08081310004a480863566b002442dfd3800d2082a2110000848066080003b08000fb0d4419011a082694d00009c802a0801079004530800e08008a5162d3480100a09440056726a78003caefb5000780995c0001808000b30f5e708004081f9210000d8803e0803bcb01b364803001d3fc0018080066598a3ec8012321e780012987bec00c408013490032f4803008016eb11463c80440807c7301363c800a08026d50ce6d0808c080026955782881c608000a3272064828a08040a900068884060d21d4008c045f1c00220809bc500045080360944b8d00000c8026081c40f000398804e082abdd0000bc800c088f6170000dc8052,
  0x345f8025008005ab83a6d881561017fc001a0800985360ad8800c2eada0002408003b300a8088052080622700030c804e0e7a38001e080707500063c84520aee7800a00e0f580038027bc800700887eed000048800c08006790768f080261269bc00f00ce1f9900000480a82059f402940801a5100562c8048080450504b7c4802e080031d707340801e0809c9d001ca4801a863b100006080628300ef748016080388002a08067190233dc8050081e761000a1c80c4080a40f0030848012080a24d00c1c8803e07a15c000ad84848004e080023900a47c8032080094f00948880f403c900006c0875a1500007880c8080020b3465e8844e159594001a08001151daa5880360801d3900730c802e08000e30fed00803c08001eb080042700820900ba1c3b0c0038080188f010f54804008000e95aed9c800e0802867008e8880340d61a000c2080ba530008ec802e08002d70b3c4081ee080ca69001bd48018,
  0x82101d000520800a2e7c9400020803e1100bcc880ae0801e95037a44802a043cd80030080030500a64880ac091e60002c0666b8004e0802ce1001154802a02c2780078047f980012044ccc00640822573000354801e44f7c000b6080335f0014e480100801345002f1c80b404dd3c00360800829cfbe208030080e6e9000180807808022db09789080600b151000a20d6e8400a4080681100028480b83567b4025e070cf800cc08005bf029580812c08027ef08deb8814a0768e40090094b84001a08000711f8340800c61b958003c01ecd000160801b4f00dd94804e080069d009c18800e0631040024090344001808066eb00065c8058080f9a300207c80b40805419000f5481408c1a6c00240c8f740022081a16500153080800804ad5021610802a0808e63000af4803c080097739f344811804902c00022652d000420800337705bfc805a,
  0x8056ad00769880302e7ec800389e27d800725c4044005a01fab00040775b90005a5099c40012020f5800b40800119080092300d89100a40becb8018a070f2c008404149c00a21d104800200803c430055488028080dc0d003288810e08004c13c0edc8026285c7000de080044f01d93c801008060bf00083483d2080008b01cb90809c2b18380014080016f0843d0802408012b5006e7880464db7dc003c080009d080017b0399cd00020800bcb009be0804e0812e050002bc809a080003d0800595079531003808011d70150e0803008003731c3700803c0c1418003c08009ad0019d0800ca8f4a8000c098e855000020801e19d54c005208002b3303300801e08020fb0043d4844a080079f217a708014224e78001c021cf0002633a5d40052080106906a86080085d47f000e202c3c400fe080121d0028d080340506b801080592f800920b0284002a,
  0x80404501917c801808ac741000054801e9deb28001e080169700314480080801a2d0bb5f480460a1a600008080d979000cd080220801aff00c6e4801a382d68018a08000f101445480c8080146f118b94805475883c00420e3d58001c4d0a9001ac11cee8009609e7c61000014819808037a900577c825208020c30056f880100913779000018800c08ca00011a0e7e4c000c1a0e5c0012080015b226ad0803094da90004e5acf54010a08008bf21c88080189768b0003c08007130147e8801007cea800120627cc0096080033b08007eb005ad900a8082f92d000078800e04834400580587ac0228086ed790001748044080022d012d34823a08001fd01190082a6080316100b234802208c698300003080a808000950269a0808c385178003a7743cc00080821a91000214811808000f1020ab480020418700040182a30000632a4ec0062048b000034,
  0x1786c8002a37530c00320b2700000408002c508003130098290042093954004e1518480056945ecc008a06536800820f05940006035bc8003e08000d3039bd480781090b4000409ae54001208051cb022530807a08191710001348006122a5000220848dbb0003b480fe6eff30055201f43c00c639160001c80672b0000408426830002b880180800eb7002178800c0800dd3001f20805a21575400422d2148001e02d7bc004a08593c300008880300851485000178802402a9b00034080003d116688800c904470003c08be1c900001880a20800ae701ab2c806008005cb00e1b4800e080013908001cd0143d9000a0800283080042500867d0008080c775004504803a082b3c3000b4080780803cdd0004b0801e080e369000b04806e50d188016c08007bb0067e081f2080183500123c804e2f77e000cc02ad68004a080337f0019cc802a04f7e000be,
  0x8001a5150acc800408006df04f2b48012080032b00a4b88044080001f3b1500808215075c003c0806fa300909c805c0800fa1002f5c800a080467b03b508813813060804b8adc138003a92ec44000805948c0028080152b083b14803208026b30124608040080024b06bca08002085e5c500005c805e08001c9013b60801a0558f4004008a56400ae080346d002c7080245fdd080024029c40010408010c1077fc8806c21c860004e3b8684004e0800bdd7a756881740804e9b006f408070073860001a0802d65000d94804608010390055e08150080017501b480823436ba48001a6e630c003621092800be081123900015c806e08009590058a0804004b72000026f9f74001e080011903c1a0804604a184000608001a300eda88096080352d0113dc82c0363a840132080a4c30079b880ae08f66c021c080314500073c81b437a2bc009e0804ee900d2808064,
  0x804b6502834882eed29de4002208022f7002e388036080e1c100044480600802597017fc48032056218000a0801253003024807e080010f206e08802608517df0000448028d19a54001e33fa5000c81484e0000a77ae1c0002044d680070083a8eb0000a8801e08002c500c084830e09cdf00076ca304400da0800a9300181080580dd3400068080035900b390801003fc90000c08000ef080023b03a549002c0d8a60007e85c564003c0adc3c003408122d5003b34805a0810c81000f3080f615107400140dd41c0072080281b001b38803c08017b901142081e608001c9161bac829a09d72000043cdb78002a2409b4004e2f7168001a0800d2b02f21c804208024850e55108016031fa4000209f50000d0080d1570012608074308cd80048080035599df1880580800c77002f2880060855af300006c809e08013f309d1f080060f424c0318,
  0x8060850088a0800608019b51ae604802208001253569d08006080c3490003fc80320800fe9001ae08084080292100105881780800565070ab88278080013d1a97f880be0d9bfc02ee080b5e700096080320800fb50334b4805a0802f4b015068802a0855e6b0002ec802408024a102cabc800408856af000024801201b6c0009e8fc37400540815f910000ec806a0849dfb000468821cb915d0003211d97c002211b8d8004e0800b1500272480080ff544006020845401de0800071035d0080de0807a9f0119ac80360922edb000048803208040a300097c805a054f40003c3469e8009a08d08400380859ccf000134804808828d30001548004098941b00002480140ba75400761021f8003208001756be2c480fc08000c5019cf480f0080008b084b14841a1f19d8002e29df9c0054d996740054c2913c00020329d8001c0563a0002a08015cd02b494801455a8ac010e,
  0x76a2dc00120be60000048aae48002a0800049596f4c806c0800c7701176c802001a08c0040b55d5c00d4109ab40300344774008208006fb00522081f80800a758aabf081a602616400c4066bac006255c5c800ac0800029080010d14f281001e0811d67002814804a080235100931080100800359022fb0800c0ad928000805af280040081014b0040c8808c0801ff30026b080d00805a290036908002d14ea4009c08020ed002abc80364c7dc8004619794c001a0802f810004d880701adf480062080160f0120d4804885e644067c082a6cd00060c80083c69dc00580a50fc003c02deac002004e23c0034080033700d1048002080134f005b788028277ae800720800029080008b07a99501b00800823017afc802008004a311bbdc802a0a14b000100801073005190803008005812286f08002080383300071c8018176924000a08029f3000a988014,
  0x72730006c080047f0426e88064086c8dd000030800cc567d80044081d587001150801004e2d00048080040f011580801e0578640078080fb3f00021c802a0801565202500803008243b30005a0800c08018a7099eb8804808c358000e080007f0800107082755002a080042d2b7438800a01f7ac000c08007b5a8a4dc8012080020907cb7880780895c5d0000788014088131f0000a0803616a09c004c08001cf028bcc80ae08002dd11b8c082bac1c9ac0034610d94001804e42c0078080281b0701c4802a277b30006202183c0004080bdbb00024c80c6087a18b000078811c089c91300002080e408000a70af3d880c60b0e64009a0800a318c9b9881d0080243d02e168800404bdb000080a29e000ae085167900029c807206236000160a66bc0036090fbb300004880300853315000108805c021730012a9b178c000c158f6400c206c04000d2080625f0002cc80fc,
  0x1f59ac0024081447300097480de0ef08000125b2b24001c08cf0d7000024810a12a01000300800a9710af30800c675758003a09a649700000c803e0289a8004006f2b8002c12f370002a080006505a7cc801008027ef0007bc802c0800419b49c4483dc083eb2100015c83540862b19000234815808107a100149c80163374580020088f34b000068801e0801ead000d64801c0800eed03d4dc802a08000c508000e5071641001a08037750796ac800c06ca84002a0800a6f005a2080b20d3e3c005001bb0c01120ad0b8007408004931224b08016055704000208069a3000ee080042a3a38001a2741fc002e08097a500412880680cd1a800100c0918000e080d171000134808208026cb002b088006cdbaa4003c78f6cc00a441a18400100800a8b0022ec803229f1f800ae08042730007ac822e0907c8f00001083a214aa1c007808009f703f7848246,
  0x8f25000300eacf0003c0801bef00a72880500802cff00117880041b7b3000d808002a10176a08090080006708001b702f88100781c731000ba07d9ac00aa052178019608176f50019bc8134085061b0000a4806a252120002008002f501c160800ab1d5b4000e020590007c0815b15000288802008006a1a265988016041a0c00aa0801b2301e26880780800bc30b85c880304a661803ac080001d08000490aff5101100babf0001208003731cbc7c8048034b7400280d3d940012080068301a0b8801431a7e000181774d0001c08ba61100001880803dad880040080019101b168801ac5a92c00160808f2300a0f8806c0800713069000802a0802665047cc480960804d27002e8082240802d49000668801c043200000c0811e57000168801e080090503f00c803c4fc644002a08000895570a0800c02c2c8009c085099b0000f080201668d00042777a0c0024,
  0xcedbf800360842ead00028c80fa01e648003c0801b9d0be020815e1723f402748238540020080067faf0574806c0800a1f96d214800a01b3f0003c1c8a6800020801bd700e80480064a67c8000a080fe5700483c809204f030004e080038f09619c823a08005cf00ae4082820800f43019c048018326c440040301044000c0805fc500b7e4802408002a1c2b5b48012080036d007188801804fff8006602ceec00920791a802b60800bcf002eec80360800df333c810804a0807a65015544800c023d74002804488c00243c4ac4002a1c8918000808000e9064d488034080b5790009008078020f70011002269001e608041090484cc81740801d9f000bec80c6080ef450007d08118b4ca80012e0820ac70016fc802402854c001e37bb2000520801619039b34802a08014e700f2e8804e08012372376848002639b08000a09c906d00000c8012,
  0x800745302730806c0806d5d001a28800642996c00060800977059100803208005a718748c803a1720f8005c0631f000dc064fc800b613118c01680802e6f0007cc83a80806c7d005aec80ca03be98000e0b059c004e08001192a34a0805247ec2c001208052e500efe8802008003fb048688802208013ed0714548002080d4ab000370803a037a94000c04095c0014080009d08000a302fbad00161009b000240800ffd022668801a526eac010c08001e700ed54800c0800dc77cda3c80300800af10093248012080059f05c58080180a86f00056398b54008a0800c6d990370801e0623e40772080004308000c780ea7100120b8bcc00300800047068ed4802044fd44002a09aa08013c080042508aa20800c080634100067880560232f4004208012b91960d8801e1baf24001008001b799a2b4802a08009ad002028800c08095e3001a70813a05c03c000cb6132c00c6,
  0x3130780072080023902e42480281eb304000cbe101c00720cf4f8003e9de11c00e860954c013411fa940046080094d062fe8803057277802ca081d279001614821c066b7c008c03a574002e179fe8004a4da32c000a08004c708005ab00558100200825505000bc0800a0805f7701251c80561ce080000a046dac0072080b11d0008288104ce858000220805d05005f1c80021d5628000c080a6ff0004a0803408002e3028a88815e0804807036d24802208a9c49000018800e17f8fc002a3e5b0800060387340048143dd402a005d74c025eab0590009a90168c008032c374003a0ab888004a1b9064003a080006b5c13008030080026b26c0a080180802c39001b9080a80800e09099ba080300801645000b40804a09f314006c08038dd004d14801c084246f0003fc8032080194500bd3880041f43100060,
  0x4088a8013030fb2800420800d010015b481100805a2902d9748046080091d1259588072080092f232f5c80c20f1be001120800ae506c594803e080011904354080f4080288101aad880503000b80052475cd4003008231d90006fc80b61e1568000c030bf00010080276b0027f0808c0a08d9f000008803669967c0118084ce4005696d49003580804bbf020700801408001b7080040900dfd900060803c4f0209a4802808009c7006144800208013f900146880b43646f000520800853bd227480064cc3e0000ea5a8c40082080035f2501408206715e5c03040820d6b000894802407fbfc000808006f1009824803608302530000b880100829f230000a8802c0803fd30010d080a60809ca300771c806e031fe8001008001c90083e8806e08024f500301c803a19ca8800600801ec7001a8880c83a299800162309c40032080055718161880300802d9d0bbfd880d81187680018,
  0x5ce94001c3687240062096e67d00001080b42a944800100d9668001e1106f4000608000c1114180804e04812c0092050fc0005a1937d40088b99394008a08002e70c4e48800ec06d9c001008002930bfcf4806608003ad367c20800c046d28008c0802bf300db70800c34428800c6c830140034080485501569c8072080032b023c4081fa4f034c00a8080001f3116fc801e080169707dcc0824c033ce8034608001fd009bac8050088dcb300004c802a080bd80022080008373b8dc80240803263000dd4800c283f4400383b2294003c0801871042f8c805e08011a70aaee0801e12a254002aae98d0001208277c1000414802401c2fc00aa0803eef02737080c41c852800da0bca355000004800c084c3db0000ec801e08005bf0c0a008042080204d0094fc81900808ce30075e481927a6da80044081196b0016d0800a08009fd0191f48062,
  0x4c7578002e2ee324001a90c7a8005a2302ac005a08007b500df6080240818e7d001c48800c23d440002405ef48000a40bd740024cfb79c002c146a140028082a6d10000fc801a026740014442881804de47292c01640a06540168629f4400640212dc004808019ab01659c80080801549020d8c800c088a5e700002c801608003b300ac3880180800a3d41ab888018080b8c7000828805a27878400300800ffd001d4c802c0804df900af6c8022080ff49000318800e0808d91002a34804c0f3a8c0002089925d00005080360858c25000044804696b508001808014bd003b2880a4080c0b500538080c42318e8005c080a10b0017c080a2043214016608053e900b8b0803092a4b000b02de8f000400800f7f03909081320982bc0276677b20003203621402b0080008901a10c80920800e2f002fd88018313c48001e,
  0x8037f3000bf4804840b9fc00120a299000543e45e8001e0806bbf000a5c80a487860c0136080c0b3008718805009897800600800923060ea880100272b804dc0804bcb00086080e41790d801140ee9900022082991b0000cc8026080006d080055d06c0210004629388001e08d6b29000084807e327c60004a60457c0046aa7cc0000e20e87c005e1e0318006c083df690000f0801204d76c00184d60c400246303b40068083580700038c801c550f14000803d06c00100803bcb000c54801a0914c17000028802202676c007e080056500a2a880180800e2705dac8804e627cb400240755dc0150078c54001a1a3f60001c0800aed1f9f3880982ab54800dc08000490a4c4084f808026b3003ab080480800e5d0015c0812c031338008c080015106e3f080061c5a8400520800be11355a080a8080016f4852b0805c,
  0x8020290b0528802a54cadc00f41a496c037e1000017adee00835a081c4950000b4800808000c10eb22c8072080125f0b9048806a04029c003e08008830260988028080664d01c188809ec31714000a1825380020a3b808001621d52400140801d53000d2480300800c6100849480040800397110484801a3925d80004224a30002601daac00100c71c4002c0803ad502c174801603b34000560800af3001c3480480800755011384808403c30400400d0e9c008c0800de5053104808858aa6c0006080080f087528802c0801a8700917085b2cce7bc028c08969cd0000fc804a0803f3d0011e0800a080033d0062c4806e0811f0b000f10804008089ef0008d080140805a9d0005f8803006b788000a643674008c08014bd30136c80ae0809bcf0055608004344e38003c1324e0009007af400006091badb000024802a0800043225f608018ce20500006,
  0x809b7700081c8060084ea5b00012c803608039dd0313988044045d600204027ec8007801a398059aaa2f2400a80effec007008003fd0052d480028f26c0002208006f10137c48018cff264007abc8448000408367fd0005d0800c08032d1001d8880260800281214a3c80820233b8000c698610002a3bf88c001e080041b00ccc0807a5e85b40018082f545000094802201ad7800e60a27dc0064082fdf10003e4805a08027ef000b1080020800e21011f8c80c4080046900747c81ce0800241093498809608018e50058a4833ca750bc01f2100006513aca08032a90dd400280806e1700fa2c808c042d1c007208032cf00bd70803408007610365588018080554f034638800e080b05300992c80420808280078080d55900227880046cdb00002603893c009008001c90b7acc8006934dd800960826f650002e480fa08000ef014b68809602eaf40002,
  0x81b5d700018c80ec0814e5d0006bc80a2080123101e19080a80801d4b0007a083600920200070184e00001808001191a2bf0802a31ffec004e080097126fb2080240800abdb197f8801437d29000a008c7d81000030807e08104a10005dc801808133d300026480140816a810002b4805ed05ea000920201c4015a103a88013808000b50800137425bc9006e080357706181c803a1a7f4800301f88b8001e062c94001a08009a943ec58800608016b511adb4801c0806ae700072c80540802807039f3c80a808000e907128c803e0802291004a008094080016f0421f88014026a70004e080aeb90006c4801008018fd02fbbc807414323c02fa9b0d2800120373840004020f7c000803f2d400780809c6500649c806a49f2180050433e08006422adf0009c08038470006d88030080167505d6a880240217b000241912c800140801d390014e0800a0810823003474803c,
  0x80445303162c80c60808cc5010b3080bc0800bc30013a8813c3d43a00026d55c74007e0801d3f001e688018034bc80010080007f3dcc6880023a730c007c08131c50000cc803203e7f8007e4bb84c03d2083693d0004e8801013fb48003007e948000c08005a71b17d080780800a8104b0c08006086a7cb00003c801e0800727019fc880c604d7fc02a008003733835ec815c080103f32a18c810808014cb0cdfa480320800665002f00808ad373cc000c09427c00280800f590634a48014080041b01a69c801608be55900003080120800b03001e0c804408026dd07763c801208dca000425e5c74003604b0d000160800071080029507ef55015808030950092e4801003861c00f80da68c00e801d75400a418e054010e2163b0001c128f88001a080cb3b00059c801e15a9d80046080277f03f42c800608236410006f080621a8234004e6bcc900052,
  0x8c882400720800cb90a461080600204f00012047ebc0006343b6000861dfabc006022471c00520800119200fd0828e080c7f900089481fe08016d901d748829a03b394013e3b8278001a1ae2dc00a60804c730281b8800e080093505fbb480300800edb12ac24800ada1528000208079c90130ac802408003596cc5b4803c0436fc001cb25d8c00680818c710012c480060800abd5dda80802808000fb04c53080500800fe9059a5080222d6c9c00740801e17000a34801e08000bf03f0b880340800b9306aa40809808056750007f080660802ce101b40c8196080016700b298814402df3000e010d2d0015015071000f408035e7000588807408041e70009a0803a23cbbc0042080021d017148800608079ab017c7c80360ad730003c098b30f00001880d2088134003810425400cc3e629c002208008f500ae4880063fcd2c0068602d440028,
  0x949344004202cad80018080599f015a38800608013c300263480a2025158004e03bc7c009602382000144a639803d80742880078094df8015408034a5039630800616fb84001e08052ff0038b8801e080006d029874801e3dec30003c08000ef044778800e54cc04006c0800ae50036d480160800745012c188056871edc0250080e1bb0003548062083ab800b20800821671154802c179e94000a11662800500abc709000008800c039ec0009408d9fa9000018803208002d7006e2c806a08354650007e080140800ae703dee88052c6915c003e4b830800243ea79004e60808e2500050c80e4080032b07c394800c080411503052c80460800133c6b6888006080b68300027c8050080103d0db98c800a080fb800543d8b10001201a96400081f9984005e080016700eac0803c6404b800020254840024226e740004,
  0x804ec10021a8802c0803f7d0273a080a0331ce0008c080145900b648801e08005ab003a4c800a0846967000048803e3c1f6c003a0439080038b403b800100c8358004eaff20c025a080020b007888807206ea4401180800e95044424833808033f1001634810c080565d000654815c021b1c008c080046900ef6c802e08005ab1007a0801a080071300c29c802a081790f0000e881360b40e400380805a0100799480480b82f400041136c4000e080bd95001aa8809008234b3000188801c54b91000487f3f2000020a0a54001c0800a7f00548480c06c8d3c030204dd20007c0802e85001968804808006231622b880629058040022084d5bb00021080f808006cd0042e0811a14d74c006c0da71400300801e0b00392c821c080015d080065b00aabd011804797c0036d192e0001a08085d300344c800438a6cc0030085cf5100003c80bc0801183004c248010,
  0x80001f357900808c0800409011a38802a08620400ee5061d800f008002efa8d308807a08c6c0100001481380800fef003454821c44b8a400280801583000d14802a0826b7f0001388054034b30000c0800347011b9881044b07300198100001d080006b258621034e080d9810081ac80900803491000694802e08094630003788030a89d68004401bb20000a406adc0078892d94001e0800061080028105e1a1007808000ad08000e301bd5100087e51a00022080b1bf00032480243b4f9c00180805383002a548006096bed70000188086188ad400101647b40066080040908006650050a1003e0288a4001e08020ab02189882048d3ee002440bdbe8014c44aac000ee08038c90537cc80361794780024080227508bd10800606eea4004498751400460390f00012185c04024e04a8d00078080100300c260800aa64eec001408004a3035da4801201be000064,
  0x82320900008480085ce90400280803c6501f2e48044afbaf40012080134500e7388004082ebd700030080800802383000a008040080000b08001df364381008c080036d0302a880dc0801dc5089b508230080c031004030808808000590792c08096080c92f000924807a5278a0005ad7bebc0064080a5df0071f48008031ccc008a08a807d000080800c080aef5000b688022080021d01c77c8008080804b001114813607372800c808044a5000fb883a008000610405d88012080652100e19c80427191f0001208004090040d4806c08026b3005514801408005cb00c904802a0801fe10158788012268f7c001e080f5db0001b8809408003ad04293080200da3900004212388004208000f102333480500802dc5000b2c8036484fe8001e08081a7000afc829e08032f906096080120832699000594803e08069e3000ac08058080b23f000450803e3acb14003a080553901cda0804e080f3670008ac808c08c1aef000014804e080017b01aa508028,
  0x9021b4025e09426000e00e6ba0003a06ca5c0008080293f00496c800a3baac800200807993019028801c08137c50001b0800e040b94005a0802cb7018500811a0809ba7002b3c811e080003d049110805a7679c4002c342d04006a081980b0000f080480805363007b60801e0928d7300000c8032080009708001012f33810012044764000c17116c02d00820755000c14803a08000b501ca7080440802405006e98806a080a939006744804a08027a70695c080b808845ab000090800808032750010408064080076d633eb88108080063d00394880920800b2d004d4480dc080010f1c5bc4804a209b1801f80e1ce8018a0800f290f024c80420817e57000270803c3e67480098080064d137c48801c0800e2f001290801a07b8740018080006708a47c8108080696502064480ca08eb8af000018801a2534ec002208015293260708044cfb0c800fa08032a70032ac829402ab1c01ac09511030000148040,
  0x2f56d4002a171900002a5d905406a207270800240800f0d00afe0800e08f15bf00001c801c05e70400140aa6a4000c6c589c0070037464001a058a480028080016704c15880960320dc001e08006bb9ff2408080080009d0e78c081780806c5b006e10807403e1e800180e47e800100812aff00034880bc08001fd185e608070080098f53e440802601c934001809103400e2080108702f400816e01ccbc0024324e3401ee080039702a70082ac0bd788009c0800c074cec50807e0801b4718a2048022273b100038080029504e5c080280802c09003cf0802a02b5b4008a0241080032084406f0002e480cc080094f0026748112080089f0df39880b0020528004c08125d70035708054080028d02dbe880562c7964002203f978009209a0f7b000014825208002c50eb5d080100f0690005c98943801960259740018,
  0x8009a32e1a3c83b60800e8701b538800a08bddab00009c802008053f300ed44809066de7c001889117c00102fd0e40050cf1fcc001c0f52140026137630004e03b354006a08e4a0001a08009c76c0a84804608015051d556080c80805381000af08058080ca9300012082be0814f950000b480180432fc001a0802443008c0080120cd143300000480240802c23006a4c801c080020926520c804e40f74000540f05e8004e028d4c00063024f000980f6f40009621ac64003c057bfc048c080098550a22c80cc970e4c00040802f7d072384806e0358a8000c0808c17000770805e1c853400c8080467900cb54816206ede0022802d31000220802267007df4800c080038b0491c4800c2b81ec00489a461c001e08000e505fd30801e1489740006080032b0054d8800842e4280042080040700430c800608015f7015568800a,
  0x8008cb0943fc8004080044f267984803c282e64002a2294d000120810a83000174809801c174001c081aa9100009c8036080135d089da880600913f8009296958402e2084b1ab000070816e047a6400900802fed008684818c080051707f0dc807808006f101362480340b17ec001408000950284ec800c0808a1900e2fc810c3f3b94002a0226f8000808020b90014c880280801ca505a8e8801e087dd40090117b040056080480702189080581354e0001e042da40006080015118cee88054080084195e29080360800e2f082a9480087c84f40094099cbf100000c807a0800089109b68800c08001c105f800802e08012c105cd84801e04b138000c0807ce5007710803c123b58005c0800b1107d9e08058080146f03651080a20394bc01b00800a7500423c824207c43800820807969004ddc80020800e9b002240801c08004e100dd588060824238005632c8ac007c,
  0x2cb6800144e11c00150c0c620003c1020b8003c08085fd00ed5080be056f9400b606d948012cb6df50001c08005030116b8803e080011b0256ac80401bef34007e1c6ec00008080022d00cd308034d6c8d80054080092502412080080801fbb11b0308034087cd800c612bacc000808003ad006374805edd9e50003043989000a80802abb00f1e081560760bc014a490260015005874001580b6570000c0803f59000448804c08004550848a080140800b93097fb8803a08f16c00e00800c9140cc7c83de7da688005208022090045fc80060801459105c488018204ac80068080013701e308800408004d502223080020ba57f9000004802e0809b2f000c30806e08022b70688e4806c43319c00226b35f800d409f2f0019e080c659000b8c80700801343000c6c805409523c300000c804e01eb70004e08003fd07533c8068,
  0x17cf60006a08021dd044cc48002080006b0c7d0880122b8c04002a0e0650000c02f3d80066aec2b4006a01a748002608001af08003130104e5005e080001d528f9080121f52ac009e080045508004630039510046080013d080037300f715007a08012791a4eb080160800eb910847480380556e400e201e93001ac6887080042080445300253c803c0800b2d00220481da08356d7000148810c08127b70006908084080733d00b4d88008224728003a5638d40050080d91b000be48078032aac01540276e4021c0807705000954800c080010f096bf4807a1bb4b8003c0800c9d14fa1080960ad29c003a041370001e0800fa70a3fd480a81347840020080224f021dcc8030095229d000034803c2f55340016481d40000e0229b4003c080006b10006c808a78a0580454080044f00e5b080141e9128000408017f3000cc0801808161d70006308032080146f2617c48022,
  0x800e27005a84802431932c00d20801669012b10800226791c003c031e7400300a6e14001e19e21800a20802197040d84817e0abf4800ce89b35400ea0ab5c800100800f4d177ca88030080444b0036a8804208001cd2be924829c17620c0012080160f00bc988030080062b01bc28800608045410005bc809abd3948004836bc5800b605c23c006c080207711d97480120801619006f508022033dbc02be080030101ba5082e808006111a2c80805408004550668b8801e024f24005a0800047080023303ae4900300800fbb011aa8804a175e74002408221b70003d4803a08284590005b8801877b7e8002006c32800ea447efc003601d70800303b4b38001609a35c00320804e790005388042082ea470000c4811808000f12d204c813a080152b002c508132083934f000074811e9b55900024dcf1b80032080101f00526c85862d67c800bc,
  0x1bdf6400660801ec10885a08060080ed410001608070080187f0099c080e00c7a80012c080826f000368800408000c7441de08056135afc00280802e850154448018080050b085c2c801802bbb400660894e5f000048801e080058f00d2e48054080042d015714802c0824d6300104c8486a8d45000407b1ad000b04501f0009a16bd74002c082ea7b0001dc800ad7a9f0005c0805b87017bd8807c0808c6f0079808032082c0530000d480780800fa107a08480360800251080033d009041005e080392907530c802a08005150bc5508062b406c400646537b4002a0d77f0001e154d4c004e0801475071448802a9d962c00420815f91002b2081b20f7624004008006d3727bcc823a080121f24d428802a0800a8ba8f354800208005d50879708070085536f00003084ac0806521012fe880ae08037f1006b54800a080550700835880e41e1200000808a2961000050804e057cdc00280acbaf300000c8024,
  0x800c9d037c8081bc2ac4c80144049f80002c0800287b4bea8803c08092410018d0801c0807393001c98804408002690accf0800a084ab79000174802c09e0a4001207a4e0001c0810edd00400880b0081c7630007788216080f0bb00040c8264079edc004010c61400060801625022e488030082abe70004f8801e0800515062d24800e4239b000340a28b8002608007550a3a74804e0800035080006b1381c101e40c92b8006e080443b0020cc80040803373002ba4801808003ad3500c48122048ce0002e0800e8700e25c804a682af0003a0263040002080045d007d4880760a035c012208011c3001ce8801c0488d0006006aa7000180800b15036a20805a0801a890072e48024080094f011a8480c20805179004720811a25b19c0108d2a3dc024a08001a3025a5882d8086728000a08003130223d48018080bc5d007d4c8002080155f0cfbf0806c6e26d80028775698009e,
  0x80648d00026c801c08002cf02d2f4800c081967b000ce48018080191510b99c80320810975000368801c08066b9007320805c08001df050a688028080012501b4f880241f725001ce0dbd8c00087e0914004806c70c008a16e6800486080048100f79c8004706254001a7102d8007c1401c00002085b981000034801cba987c000242bf000004080e2fd0003d8800c0809c9d003de0806608005d5144bc48020681b0c004003765c0036369558002a080017f080026500ae0d024e24b8b8025808032b3000628800a080015d642e3480145af7ac004619548000440ae29eb000008804684368400c60800295080064900a6e1000808017330b86d08028048180005608006d926342c80280a1cf6d00000c802c38e78400102aefdc004a29541800160812497000654800c3c9fb40024cb08bc00d2080065b0faea880ea0a3ac400e40452040096,
  0x75a398009e4570ac00520801ee305974883d2080090702f7e48020082bbaf0002548346056d4800140800c31001cf0805808206ff000f008002377f54001e3e44c0000a463d4c008ccedb5c0016080134f011478809c0800df318f6f0802002335000069a0e64009c0801319000c3480280ee7f4004440b484002808013af0010d48074043ec400160f6db0002c08030bf043f48805808002e709caf8801a0a289c005a026380007e0813b110001e48082080a55b0040808042026cdc00200810f75000ebc8006081dbf30001108042112c84013c183864001813e32400080801b6b0a487c8064139dac001a5f67080064637710013a1015f4019208012b302c1e8820202d45c002428ae8c01ac02338c0396093705300002880665d35740012029c4800820809ce30033cc802a03cc000062,
  0x8002e303558485bc08a468300002480020800463631a7880280807eb9005988800e0ae6f4003c0ccdc40006033ba8000403d350007202499c0054080042d00563480440943f400180246ec001c08008db224a24807e2ee67800b02064b80022080122919b354802a0821e2f0001e0809e08130eb00196c80900804fd90069048016081e77f00073880500b66ac10000088058081138003c08a579300003080f008001a503d2f0812e0800083025124808a01fc00002a16ba9c00220abd6801b00800053080007f1c0bd901ec0800581106f5080e6080254b0a208c81d80809e2700866480f6080026524ed48801e1bcf240062080222b004fa8801e270bbc005a01b5d8002e08003b304d0c4802c085b5170001fc803c08013f30211f480b4088dfaf00007c800c1c49a4003402b9a400320800cb500e8a0801208067c1004a248034080029500968480780802a250dcb9c806223f960007c,
  0x1b275400120874b57000060807808004a90ebe908140082a1550007f081380801795050f00800408003c7019d88800e080fb2d000304800a0728e8000c32f370003c1c2438001e6807cc000208050b7023c1880160800c613189b48030081a30f00162c8032980d08010008099490002e880aa080c49100057481ce080060d0d5db88046021c3c006e080026b00ff50806c0806d0d00c9e881aa08002813c6c04831c044bec007808007db0041dc80200802c81000934801611007000384cdd8000400ff600001a01a82400be08038d7033db080540a5f18003c08000c514cf70806e08001b13a35bc80120474d000606124d0003c080766f0003688010080483100178880600800047336be880ae080179b0073ec801208467470000a8800c0800be1001c80801201ead4000c0376ec000e086785b000188808e10d8bc00cc3565bc0068080134f003ea48226079548016a,
  0x766b34007c97b03c0018025dc4004e08000352781c08078080006d047c70804438ab980066388b140004080011b09e544808a6e21a000b408044d703052883c00865cf90001c8806c33cde00018081390d000450800e08a3bc004804bc94006c080a4d100040c802808019ab004464802a080014b012318804a080086902cef480100833a730003848044081c1bd0016f4802e3d4c70006877ad600010833ac001981000013b10ab08032132e24009c4d309c001008008510190a48056089078d0000c880284e53b800c8543008000c9c2fb0001c0801b7f0029b8802c0c84e000300801b3b1294c080b20820b4f00012c801405adac0126047708009a58824c018216e5b003be0800a9f004d3480240800841001fec803608000d32c988080500803a670009a0804804ab10001008005f32058f0800808092c50001a080480202100046,
  0x8aef4d00005880120800dc900e05c80784336e4003075173c0012101f500018385a600012207f4c0004c72ce40042a16850000c0580c8003e12863c0100082cccb0001a483988ba024005e0827feb000090806008002cf080037302cf110018080009708005c90251410014045568004008b548004a08c16a5000034808a326d10001e9935a4000c0804b43000fc4801606d9b000a40800f6b0f0b4880a00800c4126bd88800e03719c0084080010108001c1073115004208002f900a640800a08004ff006a2c80682d2d5c0004080009d087a4480b40801025002c948072081f2fb0008588012086dc0d00003c8224db553c00481e076c001e83621001660801aff00183c82366f5ea800100800d1300b3888072055a1c0062080038f05ef90817a04018c0184080095f004554809c080012500e154800e08005a7040d0080420804f910085c480120b5a727000008802a,
  0xd86c0002404ee8800020800bcf748a7480280c27cc002a08056ad005f7080c614670c00200800acf0017a4808a08009a38a859080040802db30006d8806e0cb2831000004800a01ac58007e07a4cc0002080009d08003ad04aa29011e081a981000804802a0801faf02eba881ac0800d2d05b69082bc08001e701fde880142c5f70004c0f7c0800060e7b1c00300803833000d2c802c2e6e74008429e0ac0150082e237000334832e0803a5b03f63080080cc500004201f27c0004080008942ea6c80625310b00018ba68800022859af4002a080c3bf000e88802c0802807003050801008006ad00f0f0800e0812f91000c7c803c0801b65000e44815408004bd9ef274828a08043cf0038608024080131900192880122e5ab400dc0800c89001a94807206199800320947e400340800cfb00122480500fbd1400b208006cd743aa8832a080d4c50001ec819816335c000e,
  0x1ca9000065b6694009a08006f1adcd3080680639a0008a1a584c009a08800e700004882c00802327005fd880c0080026928133880040801ca5001710806e08047890005e4801008026c9006cfc805a942960000e08004550ceac4805a77da10007e0891ac00ca14ff4002f608044170003ac81de5951b800020801003003cdc8018080b5ff002914801e08001f308005a7012da900180edb38001608015bb04bd5c800e0800ed1004610805e08113ef003eac80680800b99046e2c8028095093500000c811a08a96001e601b4a401160809e9500096880b8336588008003bee8000a42426c003e0d2998002829d258001a07a39c002e084516100031880360faddc00ec8b808c01e416fd4c00744052140012080560b0065b080700800fa7017fd080e6080201b0015ec81660f0c78004e080a8050033cc804a08016090e2e5882ca115b44009a,
  0x80010f0800119014ce9008a0800c2f0039cc802608000ad0ed2d8808208007cd3b147480080cde349000004807008914710000b4800c0803b0300726c806008123230000fc800608008bd0042c0801a050884001c080011504d49c80360d00f800600801843000c7880b4080490301c740800208005c9116df4800c08001c10d0004803a5eb870004408015c5009cf88052080047f21cbf4802008056ff015bec805a08007e1008770800a080169f0c95c480e408002bd9328bc813808008330208448020081056700016c802201d640019a08008690866cc84660800dff16f5c08198080062b00a290804476f5e8004803d52800600810b2500053880a21fd2f400726690100028021b4000420374c4003e08001eb034dc080100811563001ce0805608d2eb10000448004080012505027480180801a2d0011dc800c0812319002afc800e01acf800540800dd50fffe080960db37400120ef65000040c2958001a08260170001f48012,
  0xef4fc00440801efd0012dc8070738714000e0866a80028080413b031ae8801a080009d08008bf01d16500040801583000b948032060778001e213c2c000608001a502071080460800115080085900e485000c1765d4000c23d5c4000e0805f270049788004085d65900003080b6080d34013c08024dd01674c8066080404303f3c0818e572a4c0138d557a400ee0819c2d0003488098c1db1801c252096c012a08280d90000f080500800b57064c308004c1480800d20813265000114801a080044f04015080280e5b00006208001d32e5d7c802a08059e301b8c8806c2451100010080a309003450804e43c46400f20802065005810812c02e8f8000a08097a50001d480060804483010d8880360d2414001a0800e590082288004054d50002c08051710008a880a2080032b0965b480640a6824012005820c00d401afcc01da236530034e04a164005e,
  0x6d01400060801a0301ba808062080017508662480d20978b800ae0887cc003439d734001208053ab0013508012a89a44008a0818ce3001098808608317a5000554801e09d790003a2966ac0018a61bec007e08011d10d7910805405554800e6a2e68401bc080103f01671480100305f405cc3d0ebc00523827280020671318004c6275700032084df77000124801069ad640014cd096c00100802c8102edc480f0080017f018984801eb67678006c080144d1ff4d08056080f8a100598480b2080020901d9a0801a4423dc00100800de701a9c4802c0d549c0004080227f001d6480060805beb000de08086502c94000c025fb4009a7a69b801a00800241bd70e8810c080009d02e050808c1aba4806540f539000160814c2d00018c801e3eaa680012035b44003808030fb0265e480220764700012,
  0x554c4c005c082e09300008c8012396d10000a08005bf013e9c802a08010e7045ee88030080e4c7000a98801a42543401861b8218003cb0a3d00012080234500172c80462f69400024dae0c8006eabb35c007c03470400a83a463401f80800209d73e5c82d6031e4803a455e190001608005950a2324801a0921d00040080c9df002bb0801a39ef54002a1d3e58000602b954006403c9e40048080003d05184c80200803e57002554800a08128890018f0806208004bda8c3ac800402526c000e080bcd50039b88036417bbc001201e1b8001807f178004e080416b001d84800674e10000880800b2d007d1080900e07f000aa0b8cfc00d227fd180136080015d0509048174080011900d05c8018080208900932480081d983c003008016070c461c805a08003b3007210830c6dfcb80112080ac1500458480b4,
  0x801e130015e480a808392e300018c80060800dd3141288802c0822d770001c0800c042668001e5f3c7400d60cf240013a59aa84003c080089b6183dc801c080033b025a1c808a0801a7b004e78803e08332bd00026c843008029870c04bc82d601ff8000025de6d4001c080100300165c800e05b1d80006297c74000a0396180006845f640024080766f0004ec808a061020001eb5fadc003e080037702cb78805408018431ce640801c080240b0d708880b0456da80088080005304e3a8801e5205240008080d8290008b481c0088ac8500003c80200533fc00122b3dd8005a0800f4f00763480b20805633003210812674d0cc00d2072d2006240804c150005b8801801a32800203c3278000c63a07000341533d8000e03a3c40006080926b005600801808032b7000e30802ab4422c003408555df00008480025b18100022,
  0x801da702314080940803e2f005f58808c080009529080087f203bb7c001e06e420001610000293bb8cc80120815e0b000570804204209c001e08000bf3ce490800c1c8d38009ed200ac000c08006a10083cc8072268480006473234800300801147115488803808033ad0053f8805a06d6e4007008018a700be8c801e084dc0900007880303a5498002008006174869f880820801cc9018f9c80500800c830079f4801e080144d0049e88034080031d063f9080ba08221bd000eac8078268a4c0018080467f00087c807a0b4ef801c805e538005e020f340060488c94002a080006504f60880bc08044c90032f080220819f330001448038080139f1d338c816009d0c3500000c82240811167002e04801820822c003698204800420839ca9000044803a080016701c080803201ff9400520801aad0022f880189d42f8008408013f300294080120800617019ee480e60723b0002e,
  0x8a7cb900009c81c272f810019801d400051208012c10022c4801e0824be10006e0803008015910361c080180800c07005170800c139708001c08019511eedc0802408006bb22840880de8a6eac003eb0fbc00010080ba7f006060808408004cf131f28802a080157f000a5c80e64a1d58001689b26c009c0457a4002c091a27700001c805e08007b51cb780800208036ad021214807208005d11d43f8802e0ba23400e60806b75006e50812001d590006008013eb12ae1080be4cf5840104080146b29878c829808078fb001e6c802c0254ec006008000df02a824810e083ac800b4080035f08536080be987bac000c080031d64e63c802608017b90047c080729053d4002e0800ffd02d60081040941480088080020b08bed88006c0123c000e080043f024640800a08001e7290a9c806008001f308898c80b64a1980003408021f1026f28800608201670012fc80200a691c00c6,
  0x8004ff0089408018a4661000600800eb735eb9080300fdbf000bc0802f4500ae88800408000e3023c10801e0800e9507edbc800e080005908001fd0b1939000c080011902a800803c01dd0801ae0804b31000a1480b40848d570001a48026156ab8006a08187490002c480180830d5100024c802a0800167080048100c4e100180b21d000140807f150052888058080086913eaf8803008002a1005e3881524bb674002e08025070154f8805008055f30013e884f0027258001423687000180801ab90018e0805aaa77ac008e084f0db00015081f47c90180064085d3dd000060804e08f56e700002480260813edd0003e880dc0803b3900dd4080140232a8001695f19c0062080033d008188802a0800ae7020c14802e0803eb90003a88020080048b078cf8800a0801da508ff34802a08001b70154b0801a08022870013cc802e08112250009c0805608a7b400300ca22c0004080037101ed4480320800f590015f8802a080b5990011a480a0,
  0x8021fb017370802010000e3039530802808121c1002b20800208013af002a4c801e08000ef01fee0804e080260f0033f4803608085a3014ba88040080229f013c38802a0800e71004ac480da084d2a900007083f408006230d2ac8816a080343701ca74806402f6dc00020b2af8009a0873fe5000084814608024670098d880f008000e3131f1880780803173004118805e0800e574aa39c805c2cb7e40058084fbd3000054803c08000e308002a5041db50036080908b001a70802a019f2c00360848ce5000150802a080075702af6c80260800713083cf080660802665001784807c0aa1e1f00000c81c8080028708004fd0122dd000805cfd400220845b1d0000d8800608003f5d25634803e0805827000320807608059e301517482aecdd8d800125ee794002e0825ad1000ee88024085f7bf0001b0801a01a39c00ae0802c590199c082b8081095d000190811a05467400a80801a8903212c801e08000e908004b10390d1000a0803121001a04808a036b580092080010701361c8082,
  0x808cdd000558803808010212575d880520800425551064800232c39000224fa64c006002882400260338e0004608051a301e78c803e0bab180484c087300068080d96f0002c080040898be500001880020801cf30008fc80220bf9d000b00801c7300bef080ee0bdc9c032604c9e8001e0800cb9006ecc804c0800517131b2c801425234400120bbc780036080038f0800595005b1d0030081b1b5000b54802207c548002408001cf5d7b9080b408044090104288036080f277002f64805608722b1000050801c080049d003828803608030fb00743480803d60e40036b6216001a2cfa3ec039004c41c046a1cbd4800100806ddb017fe8801460d6a0003c5cd6b8002a01ee2c0024080b07b00128c800a02b848000c0802231143160803e082b2710001fc80300800e1d0058fc8016097cf8003e01e56c000a0800bcf00b2f880ae0803a5100096c801e,
  0x801181074958800c080253d0039c080120801cf90148448006080156b0aa010810a0869b530000f48252a8fd78005208136b10004ec801e08002f50129a88012083383f000204800c0805ad301638c801808010f12369c4803c08088a500327c8030086cb4d00011480320c523000280800679003780800202515401a20800fe91428a88044704590001c0800cf712d0388006d0dc6400260808c890009e08010081774f0003008068082fe97000290806457b3e8017a8838e403e6080086900c17880040337e00014080160f308578803a0a3f5c0030080080fbeb624804a14b97000c608082cf000e9c804004c0740012064260009c080007f08000b501cfc90086b35d84013e33fd6001661d8674002008590c300008c801e08098f5000208803a0a1b0db00000c80420986a0000e080a10b001b74804602e638005a08004e14e3b648006080065b004878803609c52e300000c80240802c2f013a34801e,
  0x40250002e05bc5c015c0800ae503819c801e08063170063c08050582f200016080033508007c3006c85002a0800e8f01e36080560f1ae40016080046903adb8811c08026c300a450807e0800fef05648c822e24e9780052080151f050e7480540a266c00060800dd30010e0804e08042c5053094805408018fd0ec10c80567b9050005408082fd00dc588048080501d00164881c8080119b0c9d88814408f1e0001e08002e3d8a294803a0800737091ad080de080260b064a04801e080cb99002e08803008007f7030df880420801d530021e4805a01d52000b408062170004c880060801e17038d54801803b3340066291030000c08001a303c2b881140802f0901cfb08002085215d0000648030080dc61001c04801008a620500002480361dc94000360806ae10009fc803c04dc7c007a10404800d2080ae05000374828803869c00600800d2b0cff04802a0815fd9000320806c08065e3001df880ac08008a5002490800c,
  0x8005091132d481940800971004a6c803c0803d1f006c64801e1633d0000c469bf800ee7e7e540026344bd000040259c800120801f0d0068f4805c0c3ebc0078082e1ff000934802e0806d0d00384081c40ba328019cbbed8000500802dc7000ce0800a032a6c00303f903c002a0800a8b01c12880f00800355080038b005e690054080009d08005cb029cd1002414107800366cef7c001a6d10a8003c08064c7012e50833ab7869400c2080037101941880f608006f705cf6c80221691280044338c80011408018ad037328805e118f7400568fc3f00048ccfa60000a0802e0100164480c6d59840005a04920c0014aca9bc003408002690229d480f2090ea801861f9b740136333360001a080033b094c1c802e0255f0006e0803c5300d064804e08011a50263a882b008000710afa288108084a8d300010880324bab1c005a,
  0x33a680084034a100012080227302b05c80da080030507f298802a6582f4001c108bc4002a080006508001851036c9009608001df009984810408000bf080016701aa7d03a60823d83000dc88018651ac80038080334100c098803a0803f5f00c6e4805a0801df50024308050bc69f0001e08183d90000d4821408001f71c23e481f4080018d05c8fc80100800d850b21c480300272ac000e0207980078087098002a0277dc001e4931d800607c96d800b272ffcc0054080074b007f8c809640005000ce19181c0214056bbc020a0802f270379f8800811c2b8002208021350b9f9480180800b9b03702c800e0802db30034d8809478b4f0005005de300054d7445800040800f5b01a8e0800e08071d100613480be080d44b000a38802603140c003c01b454003a08024cd06b910805a0a203c0038d94134007c391e84005008185f9001dfc8244,
  0x80015d04fc2483e40806901000344842a08019ab0075a8800c0800db75c1450802a0800a7f0079d480140818ba10003dc800a032b800018069b10007a3c0f8c001c26ff1c0048080002f094944c03e02b738001208032a7012df480220802ec3001bf080380265c0004608fb55b00003c802a1f76a0000c027e8800560801885003c8c8078084a52d000154803008067850044e4800c0b15bc0018080139f000f4c80be024b88005a080065507619482c6080477d002d08801808000650b985880701a78b8004e0f3d74002008217d900008c803c08008233e08dc80400806faf002b74807408098b900db7480d209dc88025c0911a000fe08052e500153481ce08025ab0292e880de0b647400340803dbb00078c803c08025f710758c800608005930079e080300800851175380800c0849ab90003488072080011571b6a4802c0800bfb0015d48060076684001c2ffebc0032132490001c,
  0x5cfa0002c21267800720e6cd4001e47cd9801140803c6500cec0806a02a99c0234080067f03a9a48308080501b0280c482380809841000264803202f6e000c6052abc00284ec38400364ecee8004208000970221dc803e0a36abf000008803408040b70003f0801e08002dd00a374801a31f8800022080002f0ec39480081c2d9c00f00800b2303448480600811fa5000efc800639f9800012082591f00014c803c081546d000b44803a0829f650008708002080dabd000c2c800a08015651869788050080aae9006358804c5a02a0023c080e869002cd880300bd908009008040a901cb68809408000590800107032a010002080259f0012648028080c30100071480420801021094c38813201f044008a082e37b0002108032689b6400d2080089b1316d8803408007f7014ac0801808009050038108024080386f0013c8803207bb4400102b299c001408008ef00436c80124746f8005a,
  0x800a1300b050808a085e1dd00007480101a964c005608061cd01e13080461ce8c400a40834ed300031c83e886dd4403800251ec01080801c45016424800a076b48009008458800500adc3800ee0800f4f2b8a2c802a07a02800800802ea5000e38800a08001070800151349735001436dae40012080055d128fa8802a81b834000c0586f40016081e413001440802408163c7000168800c682ce00008095bf000280801bd906360080322cd22401ea08012b500ca088194396560042a6863ac00840a2064900000c8030080083301566c800202bee00052537da400c20800c1102d44880460800407003f54802008099cd0001f480220849b530000d8802408005fb0c486080140bf608002203f894001a0806593002bc0802208accc0012080f50b000228804244207400240d58c40014246c34000a1f1a900044024e680034,
  0xdb0dd4019402633c001c08c9b2700003c80c20800a1f099f28800a080bce100509480560851e75000118802808003e55c2e48804e01b9840042181548008602799400f42dba9c00c60804bdf01f8d8823c0800337015e8080b2080049301cb9c81400cdfb400ac080059f2ae2bc80026f2ec001080abf7000520811a9500030c804e084a88100027080240809d150022c8802c080c4d30002f08036080183b000a9c803005f474000a0800841024db0824802cde0001e0859f4500016c802e080096b2afbe8805408001cd7a772082c405a3a8015008013d91f9d5880320273d4002a0803eb9003340801208085cd00027480d208273e300008881f8180001d23e7d8c02e080063d005f7c8036bbcbc000147eebd800160800eef05306480860913b25000020800c1e00c8000a2cb35c009601b6480018080119b02e8a880ae08011a708afe480020732f80004b144700050,
  0x4347f400280800b2302f3ac80129baee8005a01e9fc00f8080239509793c80fa08036e903534081d4027738005c082162f00032080b83186f0001808331cf000240801a08017f501b2fc804c085f27500003c800c07af040014877f3c00060800e21271948807008005d5073ed8800e0800eb90047b48012080922f000358803c08028bd000dd0801e0bda0c004808000c508002690c106d001c01d0f40366084b400020057b0000f60800f67000fdc826e446e08029a0934ec0042080e8eb0010808024c60c78005c082e399000080801209a0b1900001480540802bfd02316480121b2810000a080011927d59c8032038918001e080680300e504801c0804adb0126248036052b78001808000d3047e08800e085543900004c806a74a948007a080f7e700017c80ea08031450011b080580806d2b00e52082c602dbe4002a080059f0081408046d50dd4001a0800065307a00803a,
  0x87e1450000d480220819919000b70810e080073700240c801208007ed615210803c080001708001375387e9002608008dd054d9c8066080003d0ffaa0801e080067f061f1c80d20800a75109b4080e4080337f07cb988036080c6a9001664800a04f9c8000c1181a0003208084230011b4803602443000225072940042224f28001a08015670b8edc801c5635d4014a080eb630010f883da08b43c011e080016f010308800e2ca2740034036114009608001bbd92ee8805008756bf0000c8802a0c66ac02260803b23048f48808c080ce21000d108010022c50000e08000e3041e6c8024080568d00070c807e08077f3003770800650eeac01421d1e4000080bdb5000040800e71004c9881347dbac0003a19d7b400080800f5b001bc48028088fff3000084804808000e90439a480200afa6c0046080065b024ed0804804ae8000d808013eb0086108428628e80002ea85304002c,
  0x80588d002be88048082004d0001288010104d180014080138b1b55c0802e080004729fdfc800647ede800544a4030004206767400305b9cec000608a3c0000e0800c9d01c6f48046afde9800d40afa5000ac08063f5009ca880fc08322f10003608012130a7c003208007eb057c28800a03b304002608fe3b1000028801c053d00007402fd9800c4084b83f0000f0805c08013371c4de8838e0800b65a67604806e0324a000b20803e11001194800c080024130567c80200807b770009148004083d3bd0000e4801808842350000fc8042097cf59000018802a08015650015cc805008083ff00035c803c0b19f401440804229036a9481aa8278a00034b0a58800600801f010300d881ec08019ed0162608062080026b126d3c801e2afc2000040800b51051fa8806699ecac00240801ca5005ab481401b12dc023a0801ec1001270817e26bc5c006608334ed0001c8804a,
  0x800287095930801208013ff00b3ec8028084bdf300012c806e105a40000414af48001446b4100004087239b0000488048080120d04f038805408012471f9b30801e080cdf1001d34800e0844365000268800408024bb003810800ca30c08001a3afcdc00ee080051502c56881861c2ffc01c80800313009c6c80425f5cf800440884f730000e08060a868e0003a2ba454006208002b331b5c8800a0676ec00142bd6e4000c447af400a0a44cfc0006085dbcf000138803e080069d01681480460800b9b002d00805c080ae8f0002c8800c08039dd0050b0805801c38000560d49b4002a083b43b0002808034098b0ab000018803208014a10048dc804e09ab280018122518003008087f7000f6880825907840038de06c4007808292090001dc80721bbcc000d07c88a000fe082aca300078482c40ac124040208b79730000388046080008b0a863c807a,
  0x8001911ef9f884f00abcd8000e0801b470b38b480120800b11057d78803c08f785b000050800a0311dc008c080113916f77480040525b403d4080085103de5c808808604c00120819f6d0000c0800e06a7b400160808f65002478804e5aed0c00385d8a1400161ac3400020080480b00670080be0bd23400060801fbb08bcf88018050598002608006790041b4805a032938003626d6f40090ad200404ec0801d21051bb480400800f4d006894800c03e46c001808018e525194c800e080043f00b20080120800815001d24802206eec80032080555b001aec802e064b18000e082c6830001348076080003d4aecb0800608010b1028464814608000b5034ca8812a08411190004a481100274f401de080013933d60880140471200016100001d080003b25c58500f00800eed06d5b4801a080049d0053208022bbac94001a0801f511040c880a24426e40028080014b0535ec8302,
  0x8004270082808024080074f007038808a12db24007856019c006e07457800340800cc7014c1080440807507002c9880e20800cb900bab4800c0802a13025b84804401c9b4002a2dc2b0019e080f91d0009ac8024080013908001af0ec89d002820216400660806493000930800c080026529d6488006080026903b7cc803e128510000a080009752feb480061a99700020178c7000d60207fc0054080065508f13c82120800f4d002c48840ca9ff80012008248d100024080127f829400020ba5d800062afd0c007e01b77000108b8210000e08266c00220801d71004d10802a080214106147c803024a85401a40725dc01ec0805cc300ae9c800201bfc8001e0800eb70d8b8c80120367180018080040f0732c8803c09d61000420801c2d029c5c800c0b4b8c0046746658000c08054b300585080244ac748007810000bf0865388068,
  0x8020fb0c705480700808db500c2c480320800133036308801c081db1f0000c0801e080033b00d704802c080d82b0046fc804608187570002a08030080009d08000bfb81641011c0800cb99272388306080af9900182c815a0862c09000048802489e6800048083c71b000090800c080ae590033a88008800578006008016b50ed24880960819c8d001204800a080148d055e48810413fac0001008019a30982208036080cbb90053948074080a1fb004a0c800a08387fb0006d880a808099d7000948833e3850640030506464000a08030bf005118800c0833e630007e08026080246b00256c8018080641500025c804c08000f101fcd48048086f36b0000548006463d70003c08005d58f0d78807e08061c701be6481b8040d54015c0803701017d6480e40800e950068ec80ae01b59000540800bcf2970c882a00800a3d1692e880c608009a3002084801007d7cc00121952e800060827b9500066c803808000ef6a4b6c8010080238f0697bc8048030f3c0006,
  0x495b38021607b4fc00d2080017b018a48807c080006d2aef70806060fe70004aa9786400400254dc002a0804e05008fb880065e30bc003e076f60009408007eb0a3638801408004cf003110835a08018d90009dc825c03a01400e6080fa13000a588066082484b00104c808851fdec00125305f800360800b150f2eec800208000e308001991588b90010080008302fd78800c08006b9065a3080840803c650625688008080051b055e688070080123106973881ee0803533000b9c807005f49c005408008a5002f7c80260800337009aa8800c24e81000280801c2d000de0801408d418002829cd78000608044a1002814803608021c7004f50810409c18a500000882c4080f8ab000c20824608000613a24f48010377a6c001e080247d05c508802c2a57e00004234318000e080b8d500189480161fd9100030082bbdf0001b08038167800009a21dee4009e095290026a,
  0x80094d90cf60800635c604012e08030670041a8800608016550010dc80180804285026284802e08023330205e0801e08358af0000cc801a436fd0000a0502d4000e081b7cd0002008072081a4fd000de4810208000890de78882521c3f4c00460b7168002c0559d000848274b800280800611035d1880140800eb740fc90802a0817b910010248024080161b000ebc80520801b3700267080cc0449b80012081d479001c8c800c53241c005a5eb8b8001a061e2c000408017bf0081e480e60813c9900224082ca1109bc00400802f83003a8c802a0801ca30036a8808a08006830b8b54805a080010d026df08024054a08003e73c4a4019e6a993002560800ec30c081c802a08012c10ba750801e1b084c00c80801619037c84806c58b62c015a0801cc9002ec88002080469d000fdc80180801c4b069d7c8018080132d095fb480220a2870000c1a3b380086422ec4002a,
  0x985ab80042082a47f0004d48032b8e0d0007e080006b7f9bbc801c1971b40006704970001201ad0c002a0803e65003f18803c085adcd0000c0807e08037f7001d4c803e1f2478000c08005270030b08042750814005a8514e800e809c1b670000188030080005908000d304c609003e080189b0128b4803a436cc800680930c801b40800d0f009060802c0abda8008899b08800de08017f300134480a2080022303f79880bc50ecc0010c08d4f4d000078806611b2cc02180f9764001608000111baf808048081edf900009080020806c5b0025b48042959548004612c21c002c08002ef2135fc80180253e4001e0802fa5000968800a0a9230d00000c800219eb00005808079b100033080025992b400f408131b30004bc82cc08150df0003ac8340023cac000602b440004a0c2224000608040f700ffe080de080044f00508c801e08005950067488004,
  0x81122500128c804c0802359002b2c80d202d588011a0291e4020cbf75540042080486d045308800a4f7c3400300802beb0985d48132080006b0800101044b51004408001fda2e5d88012082642300006480fa0803103000e10847601e28c003a0800407560a9080620805d4f0003c480040800e1708925c801e08893d10000d88078023c28001a09035c001e08095b70041988060d273880012080010d9f122c807e0850e4500003880de19dd2c005a080043f004cb881360704f4008a0803a3100b358802a0800d1f55a24481200cff3c00200804e35002954800a038c70003e9700940034080008b01c71c803c354ffc00084b84640082080363b0008a08020080015b0a976080420804273000424807208900350000588018080232f00168880660aed6c001c0800161080048101d6c50050080529d002584801e080025702f338834c08045ef038610807a082db030008cc82d6080020b00857080e4019e980028,
  0x19b0e0000a0f783c00bc01cd0c000c080247f0006f48018080081580d9f4838421b4bc05280802a8900952c80041e37bc0042727f98001208007512fdda480141f8314002e080b3930093c080140f19580082082ebf100096c80320804d6b000e50801e0800acf0589dc801001f85400ce080008308001612e3449001c081321f00018080480802fdd003ed0800c080e819000ee880421c9f2c001a040ae00006053714002245627000cc637ea80054107df0006608004070188c4804a080028d006250801008006531076d0803808019a900122082aa08146e9001f1482120891bcd00003883e40809a13000520800c01f8380064080001d212280803608001df08eeb480427ea770004e0597fc002a08001f70212a0808c0801327138b4880400820d250016988012080202d02ccdc80020800c2500862080720800b7b010d5480041a5ca4003c08005b3005454800610000b30776d0800e,
  0x8030d1019d4c804228599000540800c73007bd8804e08010a500120c8026961e40002e08022bd0e06ac804430d3cc001208018370d3478808e280194002684d910000a085dd4b00003c802003b384001c0800623013fec80c20a8940001e09665c000a01f890003208004550b4284808a4ebf6800940802029000a50807208038650025d480320a296d500000880040800685009000803cbb2eb800189bbea8001408000612916b0871e08006b905e1ac82ac080033768ebcc800c3584dc000208003f123cd80804202550400060d7f30001010923000120800e27008ae48006080abaf002520800e1b5374005e0801855014178801ad3718c003408004450d9a1c810408004d5018d94800a04fbf0004a08054fd002c148022bee04800320800377080059f004cad0018c5c2fc0006080009701e608809c0804c070017e0800608010a3003aac803a0800355009ea08020,
  0x802cef001d2c801002c664001e08000bf0800139378de1007203c69c00140a60dc0054303364008408004cd0e20cc80a841d29c00340250bc000c0801dc500225c82d0080ab5b00129c82ee080035500c0d880d8020568002c01e010003008006650244f0800a01c2b4000e080946d00164080900814545000220803c181c78000c08016a9001db0804810000477d7b00801c08008a503031881f412f52001f220dfec003438f0f4002601b06800481b22b8003a08107630008dc805408833f300005480a80800f0b18efac805a080f7d3000168803c081556f002b2080021213b400280800da3016344803025af1c009805248c0006109b1000406059d0023a08020ed0316a48024080d4890002348014d0180c0066080768b00460080180209b0003c0807f790006c881548627d000440802a6b0095f885640804d0f0300e0803c0ec198000a,
  0x374400192080011b1af2d48068238bf4007c08000ef0397d4800e0801d3f006ea8801c080025700618080780800b931731308002441ab4005808461510000b480d4d6bcd400d208000c1777bb082e20800fbb1776f481ce98ee70001e09e054000c080287500101c801008b57d100003c804e69156000020801fff017d2c805e0802f51000c608012052df4009258fd7801a808029c30065288138080033719180880f008a893d000018807408b6beb00005080700800011080009538d09100140801d990021f8801208053410026fc800a081a2450004b080f008000c10d4df081d0080092f02551080124da46c0028080759d0029c480a20815ce500028880542301f0002c0800463af31a881ce8bf954013e080103915550080a0080377f0171c0800c0802bcd00fdf8800ed6e244002e0c291001bc77806800a4080064708006c5002b9100422a77bc006a3942a800420800f0700d32c8020080085f3486ac800c,
  0x84247b00033c803208132cd002e108102a79a8c06280e886c025e0800133015a20806008031450041a0801817aab000561cea6c00520801f4b00a9208092d88c6c0036083a1ad00007080280804483012cc0804420dd480058080062f0b06888014081d4050012a080460801867009a5c80060864a800322e255400124375c0000a6ae534004e0800065045510802c0804b25000838804e050e64001c54f63c00e008012c100395c80e408013272e495c81722301a800f8080002b08002d707bc2902100f4cd8018c07be90038a080ba2b0003ac8016062790000609e93a700000c800208000b3025300800a0800d690012fc80302710a4003c08007c915300c802a08005770e4fc080260800b2901f3ac8004198ccc00a8082b5c10000b480440e98840018080c8dd0004b480520801bc5000cc08006080568d019f8c807a080240b0086c0801e472b04003408259910001bc80ae,
  0x848c6400180806be1003cfc806208565790000c8821c08000430af5a080a20808e7500727c801602d99000380800bf50aa3c0800c0e0cf80046080009718c354802a0807621002dd881320803119002f1c8012080103f174cc080360800a6300498c804e7862e8001e16b4bc00120320b8004808003553a46e881e0080095f3a7d48802c087590020e0802ddf09798c806c05d024000e08009770070608016714714000e1beff800101ff93800b08f3e7800520800185019b3c80088c5e74003a080008b08002c501b5110138080024b2682c084f803ff30001eb7f90c001408005ab02aacc80120802851052828801808031a900c658800a08000e302468480080800b15339bbc803a072600002c2da1c80006080048b008ffc8078c36af4006c0800049080004f0e4fbd005e0834be50003a88006526dac000e0a9bd00034081e26b0004c880080800de70077f8801610983c003c,
  0x38f9500514c407e8017408135610018c0803c3536b800502d7958008401b1a0008a06401c00120800c5f006ab880cc65425000040a9ea800060d81a40018080329901c38c80240800de5028aac80960801b730021188030080002908de8880b004c618000401bcf00014080c3d1003338800a067e24001e424ab8007a0cdbdc007605cf280014080089b0023908058a0eba00158126e90028e0801981094724842608004090a23c8800a0801a6b0acc7480d4080078b0192f4801c080dc2700102c803229d29000480800dcd001c608010080095500f180801e080009d08005ab01ce9d00720805e070037e0807ad085740118085a3530000fc802c2279a40040060ef40008b34dcc000a88e3c000300589e0003e07727c00040800493104ed48024080064100765c800291cdb0003a080274d050154806e080122b000dc0803a,
  0x50f380004208a28c00cc304ff401200800c3103077c8444086d4c00640800f4d0012b4801a08226270000a0801608023ad08f67c80120800d8709e7f08030080832d002e508074043b8800ba0354bc00ac08239a500039c816e0801945005b20801a08001510480ec803608019ed000a40803608289cd00005c804208004a300589080220fd3d40198080035b5d64d480302af6cc00b4081f5cd00147c800208072cd00ec90805408001f3038ee880540466c00016035d540080082dbe70008b480ba080052900e320816603b73c002008004e114540c82f208001611b2250801808017b90454808056069e540070020184003c0800503dcbdec809808022bd00127480e4080c1db00314c801806b1a400421e91f000160803a0300057c81700801aa70166fc800408009a3013d4c8018222b4c000e0800a13012170803c08017e118d048803a0808243005424809608043bd046fc8808071c2d80084,
  0x80bd35006f30809808001070451a0809408ecafb000048814a3afe0c00745cf1ec00821b86280060166bd8000808494c50000588028a7dc78008c083ab7d00034080160807a5f010d4c800c6717e400500800ec304312480d8073e4400ca04f6c8019e080076d02877c803659f610005c0801aff00cd2880181270d8001c0809c6500111080f2089640d00005c807ec1895002580cc4c0048613507c000611f588000602204c001c03a1dc0018080878f01260c8030893c94002c26cb94001008005fb006fcc8012049518001a072e6c001c76863c009846fbc4000442582c00ce08000953498e88018317258019625e354003c86c424000808000fb0d47dc8082081dcb10003f080300d98f000540802f80032096c1cf00001c802854e61c00120406b000420801ec1004af48056,
  0x80089f0089f48012372000000215e74c0012158be8000c01b8c000a608086f500021c800c080078d0db4a48084080214100a1dc805036e41400822b35f000ea08023d500d77c802a08204a1000168836e080b1d3000fac82a00406b4003a08009494b3ee882160d2c9c00560d876000180ff7900030080006503845080b20811b670002dc800c080002508000c12f054500140808dcb00e074804eb03ef000040fbbc8007eb56f2c00502642a40034840774011c08001f7256e0480040406d4000e0803ba501599880a80807b8b0011a8808a0800b3f010e04805e050cb8000227074c0042080043f019dc081360835aaf0005dc80680800ddb00394c8010082c8070000b48044080047f02824c8124055a6401f4094304023e70ad3001580803847000400804608000df0159e48018080934300018c805008146b9000224801e080022dab00e8804808206710013588004,
  0x6311f0035e08004cd02c22c802c1de6f400100803e6300189c801e08010250ba180805408018d90414a8808c08000671f1740802402b1380030080141b0a6ef8801005ebd8000603375c00900d1db400ba08002a5053fe8813a3209d4005408205b50001848276080010f0945b0807e080113923131c80f67a1638000a080002f08002c5056a550018,
]

theorem S0 : RSFrame.seg 52999709000000 52999709998076 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414001141100104451415555004455455511555554451550551555550455555511555115410555455555511455551515515154551554555551514555555415555515455555555455455555554511555555555555555545555555555555555555551555555555555455555555551555555555515555555555555555555555555545551545554551455455555555455555551455555555555555555555555554555555514555551415555555555555555555555555555555555555555555555555555555555515555555555555555555555555555515555554555455515555555555555555555511555554551555555555554555555554555555555555555555555555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999708991808 0x0 D0 7566 = true := by decide +kernel

theorem F : RSFrame.finOK 52999709000000 52999710000000 52999709998076 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414001141100104451415555004455455511555554451550551555550455555511555115410555455555511455551515515154551554555551514555555415555515455555555455455555554511555555555555555545555555555555555555551555555555555455555555551555555555515555555555555555555555555545551545554551455455555555455555551455555555555555555555555554555555514555551415555555555555555555555555555555555555555555555555555555555515555555555555555555555555555515555554555455515555555555555555555511555554551555555555554555555554555555555555555555555555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999709 * 1000000 ≤ n → n < 52999710 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999709000000 52999708991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999709 <= b) (hhi : b < 52999710) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999709 52999710 RSData.cov b hb hlo hhi
