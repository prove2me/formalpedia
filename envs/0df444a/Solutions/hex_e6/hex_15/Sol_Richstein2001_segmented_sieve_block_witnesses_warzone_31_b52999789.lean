-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999789
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:56:02.873306+00:00
-- url     : https://prove2.me/submissions/d4563497-23c7-4baf-96c0-b1f44fda9010

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999789. Every even n in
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
  0x8036610019ac80060812547002ca8802408007eb006a4080a0080004910a40080020bd25c00960800d0f14da10801603c7ec000e07cbb8003408000a708000c717fca100080e7f500070080254b0a479080a40809b51006908805808002a100c58880140556d000a0023a900048080a87d00054084c4080052969407881a40800dff2d97d08004080125f2c5bd880920a699c01ea081cbcd00009080901524f0003608000d30180e4800c08003d7200c64800e2e6db000be43d484000c08026590048e480263a79f0002a08009a3011774800a0837943000078803208010af36473c801c5e2e04000213b2f8003601f894002208002e708c0b880860c573c3000004801c0805c1d001194806e0968b65000028803a08554e10000cc800e0800e59100e38802401a560008e0800e1d002c4c8014117fec00660801ec7003730801c0800c89028c088012080025727dc5c80060f0dc800f64fdbd41622,
  0x120b600058100003d317d90800c080186700115880542669100068080139f2d556080400ad46000060848b1d000084800e08337150002c8804610598401160807187000a00808208247d30000b4800e0801f7b0691a0805a6de814001e082214d000070801c04b2e8007a1c20c400040803079001c8c807e03e040009c12a4580108086628f0000a883b419a07001e60800133ab4b3c819e08001a3009f78803808447b30000388072081e240060080cd150001dc804208009ad0a3eb0800a519024000e0812ab70018408004021f18007431093000ae0801db70030c4800c1b33f4002808092a100423c800e067ff00004089dd800246ac6200002044a34001e1a126000a208013f3021f048024080c7fd00022c802408059b1001714801003e97c0210087ed0300006c82364c76e000c434c7b801da09b09402160b2c380032,
  0x45a84001c08096d100876c8012080175d0017e880da08008e100308c802e204c18001e080db6b00714c807408000c702e7fc80120802987000fb0816cd80948003e080191b0cfd848078080254f0022dc80040800905ceb1c48096080023917ca1880ae0803571018f6c806082b684006601ac7005580800335021240806e01d5cc002e0802c390013f8805408000bf152be0802ad4bb240008cbb93c00240846e0d0004948088080f421000ec4806e08004cf00c41880700800b89002988803e080021d028114803602d880000c1824c8002a0802ae3018464801e080052f0c27f881060b469c00680807bd300100c809c080dbcb00273480a6020aa80072b32ca4002608005d1030e98804608205ab0002ac80240801bd70f956482182c102c04a40f838c00e465979400460800679024018804eabf60c001e0824b0f000390801e0800bcf0a19f4802c024134002e06d7a00020,
  0xbaf4f4000a043320005a080605f02a62480080fd64c003c73ca6c00720803cd10013c0808a60013c02aa09235800e00801f9d184358823407e7f000100888300084080017b483f78802a2fe08c0008080470f000d0c8016a22ce80008081358000a2d40ec004e080185508b09880480821c2b001338802c08a848b000070801003a2f0006209c64c02825720d8035a01e47c00100802d0700438c80321011d000580800251062a0080440d96e80034606e70000c0801021205ae8801834bf18005a06465c000e056078002a448984007c08003a9051774804808186790023dc803e08c32890000208034080885100145880f008004eb01b228806e08ea54030008017e11622bc801cc4406400360b9148003ca061a0000e080178d0600648006087eddf000088800a080051703f9fc80360803e570005e8801a,
  0x8004d500ac9880560800c0b042c5c8036080089f17ff60800a42213c007e0800067028d7080500884e03000050803c02c7680034087127b0000308078aed1a0001a070324000408830a7000084801e0805ebb003e88804406202000040800a1322bf48803008001990b203880660817d7100042c8008082ba8f00084480f6080135d012dd080340800137011058803c080017f386a30805a070fbc0032081bd5d0002f8821465f670008008010a31309708028083e5750003c0805accd29c001e560c70000e0e2c3c00540383bc00407a71ec04ac08c164006408005f30261fc803e4721b000280801169020b2080a40852a9500003880180a757af000008804c25623000540814435000a3881400800c89505fd880104e424800f6080b3cb00245480e403ee5c006601afb8005a04428c00140806343000c44800c10000832989c480305cb2dc00903a7f2c0030,
  0x8008cb1872fc805008013c301eadc800a01b5d000680800d8102af40801c080d96d0017588078046bd800ba02b13400fe080038f657898812cb7733007500801bf70068908022097dac100000c800c0800313947c1c8014935d8c000a3a7118000c01a100000208004fd021f648022516258002a0807f19008a848036080268302590880181fb2b8000c08000530629d080080c3c20002408002ab18924880180375980018080737f00204880520809b2f00c324803206abb000100807381005910813808014450740a08002080045d1ecc2c802817cd24006c0800ffd05de4c800608a44b90000188024080206500576080324d1a24004662b2f00062080043f03a514801c08001156cea6c80120803ba7007d70807241c6c4005a080555b019098800608005b3007464805a094f24300001880c04a92c8047c0803c85000d0083f6080707500ad44800612c59800180206a80070,
  0xc314000a20cc9ec01fc08017e1066b348110082e6e500007481ce083e7e900021880041bbf40000e54e134015a08018df022d70827008001bb28ee108002028fe400120800be9085648801208009d9d483ac802208003b902c580801a080817d00026c807c080cfcd000d14801a03322000180371f000883ee4a0005a0fa794001e08006470775b08048080195b01e2a0813490f218000a08002cf19ad0c8014080044904991c80180800115013684801e0801183041a10801e2d17e400dc0ab0e402ea080095f0368f883f0081d405000158813208001c10092fc80402752d40024d2ac2c001812af14001402d70c002e0801951005088801404a3e0002eb124fc00660802803069a98809c080229f04f5c080f004b4e000141e33f800180810cd5000148802808189dd0000a880620871cc000c08058bd00154480649a847400609908340048,
  0x13e954000c0802a970a152c800e839c98000a560b8c0006080028d011c8880322823dc00700830fd10009cc809c086d9ab000054804801f73400c2184bb800281aadf8004a086734004808040f705542480b2080085d001e30806e536c44061e080016101a7c8800a08187210001448050080046937f12480820801163000de0803809d2b000780800223007a80801e08014e300696480520800de7013da080a83d7250000c05608800480803f8b034218806090fdf8003620f9dc002401f554000808026530714f480520800059080010d02e681004a5c888c00060fffa000046e1828001e080538f00eff48086080f7a50003b081aa136694000608708d1000050800a6481ec0050080275f00157c800408008a55fa06c803c080283101551c801e0803491079ec0806c0804633027eb8809c033e70003813c94000760464ac00660800b1530a8488164,
  0x3d3c280064086bce1000060806808008bf13909080ae08001cf019754838e07324800025c2c24002e5876b800182e3158004a031fe4006608008e90d7cf88034080018516680080060806b2300c6cc80360800623031c08804208006d90023ac80140801997015164812408008e1715d0481e209ebf15000010813e0801bbf0141f4804e0812659001b388226080006107572c800c1b1aac004e080364d019e4880b0092d057000038804c0800a9f1e03c0802a5efb24003e080aba7009910801e08048a10025f48028080166f035f7c80541843ec000c2e604400f2080008308002830cb541007008000a7047b20806c3ae5e800622f3dac00ee03610802d20801d09010edc832408018d105083c8024b63adc00161bdb480098120e98006a100002bb9364c80620800529016240802267e36c001e080047f007140801e080470502355c80e60815c8b0003588006080753d00061c804008a6e2f0000248060,
  0x801633313fa481140977ac006e079f4002ec0800f590329e8800e08267bb00043480c067e4b4016608058d300048080da3876c40016560be0001a080214f003cac8118560bd40252a07028002404a0d0005008012df033170800665ca04007808028130005a4806c28187c003a0800755461ec880540827b6f0000c0801a1a0c8400529f0288000608c1b9500002480180dd3dc007a01d1880036266a3401360634e000b002678000400812fb30015008066080496d00f4ec80443e7e240082080007f0b8c9880860650e4000ca5b8ac000409c940f00000c8054287f7c003804f78c004202c02000a083ce2000800801f49000a6081ae0801c33002dfc82d8080707901e33480361935c8002e080138b03dbe480a408067df01cb7c8028af9e54002c2c55f4004608400cd00015080560c877c001e,
  0x13b96400401674e40018634b6c00120800061131d4880ae080064704aa5481020957781000018803e3c1aec013c1146e40030080299b017e1480c8095571f00001c824a069f3003ba4fb9b40018080238300d47c802608001cd1ad380803408004c1014ef88008080088386c9c8802201be1c000e080029301d0488004023d6000120802d43007d6480080307c4002a0800259080055d007aa9005409cada7000010817821318000500800097080010f017de100660469dc010c0808c5d0022ec836e01d2600006b44a3c007e0804d2902af58808208000e9080050b0212dd0008080072705027c80d8085245100004c80424b93d0000c080d5650033e88258165e4800a608d7bc0006080fb2d000b7080743301a8001e20d2440004080014b09227480b00aa30c00120800a63001c00800a02d6fc003c0810b8300135c801e0811cb3001668800c08000530cc420809802dd300016,
  0x803c71001bb080240802287000d28800c3220300028080478700474080980800017112d50816805dc40029422a798016e0804be900032c800a080686300dcf88072080f17b000144801246afa0004e0801a170021b48024080089b01671c80500800a8578eb34810e08002ab104d808040080124103f300803c0804ee9003198805408004d500a4a0800c020da800800b522b5000008810c08015052f1ed0806884ede00024080062f824ee8809a0aa2d8b00000c8008c1ed94003c0805cbf004a5c801c08000ef0113dc800e080111521689880be0801b4f017fc481fa080f9cd000b6882500804613001b4880241d7b100002082f86f00015480161cb30003b604672c004807ea8400a63397f8003e2aef14006605407000281f54e000120800665120a748008080030101d254801e076b10008a08000fb05839c802404370c003008d7ed900003480961ca198003c1e6230011a,
  0x801aa700111080d40a65b800f0080017b229408826a08200270000ec811460a24400780802d1d0006c4802268bcc8002408000ad03c09080cc08006d30cb6e8821e08006ad40badc80de05bdc00010144ae000548d1c98001201cdf400861f57d8001008000ef080016f01033900686183280040052ba800060800175028e5480266fb000006c0804c150023c880461bba0c0048234b9400660866ce50000c0804404b2480058030228000c084390003e020104001c0754ec05160806731000b708018080215f01956080503c5440007e29f96c0046080025f9b12b8806e06673400d0b3f0dc00fc8b7a0c003807669c003602e2f8000ac07764004208003d71c5b1080020800bcb31ef44802408093e50007ac802a325a50000408020290d23d880080a4ee1b000008812c08002dd0064c0800a76185c015e,
  0x80050b07afa0801e082f1a3000054800c0805035002a848006080010f014dc0801452f288000409e3d0004a0804fcf00ff44801e11dd400018080fd31004370800c0801eef000b9880120823e8b000074807e08609800180800c911b8548804208045110019e4808e0800097039468803c0801369055f50801e20117400ae080620900c948813a08006f1009adc804601d778001808005cf0131b880560800293023fa4807c13973403720801541002dc082b20803ae5000f5481c808003470088a4800808038470006ec802ad02e38004e0801c4f0028ac809a08002950098b8802486f8b000380817abf000160800a17fff4002c01f6f400420800175a3f2b080580802e5703cfc0806e597ecc000c08001a307dcd4800438baf4003208033670156e08048027830001e4736b4000c98e93400060801bd1002f5080a63ba51c0062080723b001060801e49391c00129b78000058,
  0x85365d00008c8004080025103cf0c83f009557cb00000c805c089268d00002c8448dadd74009e57f3f800700801ebb04f7b880260829459000074804205823800120821523000494803a080029570f710802608001fd1eaccc8010b686ec001a0803ee1029f90803c0800281115648804e451a5c0016080badd0004b0802a5062ec002408013930378e48066069f78000201c924000c05492c00180800f0b00dbf4801e075740000a3fb5d400200801087008d2c80342159f400200804e9500f4dc8018085305f00010c80ae0acac8005a171194000a08002510063908032082cc17000134801208017f501d4e8807608abac005441f73c043a080059500f7a0800408001b70129788524025eb000180800985042560801008005cb619d40802c449df80034080001108000433b1001001e0a35fc0062233500002e09843c001a03e210008a054b6c005e,
  0x1264f40052069db000120800f0d0026648102080033725a5f880ae10000895cc2ec802c080017500efa48064080266f0072e4807a0f548802bc08012df00b5e08108196c5003aa1ab9dc001e01cf0000520800cb304638c80240800d3f0776dc80081378e4002e080f9310002288012042e1c005a554fd0000205c27c0018080232f000a3480221158a8001a028e64001808002f9006f34801e032548002a08386c001e671408001c08005c90042f0807a39c54400d2080095fae879880ee0802e3301074c823006e41400e40800cf101c0fc800a080403f025440806801bb5000184e13c0002a080004f15ef3c80160802f8300d2c0802a0800dfd002b748024080172304b5dc804809795c00260800a63cfd168808a02a97400100806c97007e84800e22a518001008014450f60d8801e08012290039848054080033702e0148042038cd00056,
  0x857740010087889900012c8030080426100060c8324083c2050002dc809e166c00004608004a9338844804804bfcc0038116c240034150f54034a0800c5b1a8d388012080357b00314c80224d859000380258a000d208092b900062c800a08022310008e8806c086c6f7000030811a05aa8c00f008028bd0069b480260dea10007808018d900b9c0800a8f9334000e0802a8b016c30800c76a248004e4f02bc00ba08092ab00033880b808002570453d8800618b75400660803bff007620806c080082304ad48807803ea780164081ecb30007108090080084101841080060826eed000c4c801208005d100c040845408078790007f880860813381000ca481320800265040ad880220df16400241eecf4000c5ec3bc01280660d4000c125df4003c35cb04005a08025ab0007d080940803d970008b8801a06686c00c4080059f01098c802a0563280032,
  0x80022d0bd33c801a08000ef06b530802225fd04015008000b50558fc840a0801e6d038398801c08000e30f4c20801a095c9c001eaa0cb0003606e0e400126090a0000408afb6100001880300fbe980024090870007e080011508002690bab4d0164080007102d2bc804808122d10008b4800ab91348005a0822c5b00117c8230080044500394c80462627e80024c52c20001e0801a2d00a2b4803807d9bc001e08002f90056a8800a6f3e4c002c080040702ed5c802a080006b0332988034027c3000020445dc007222a91800e2b201f402d80808ebd0003bc800608009711f65e8838e050c4c002c08078bf008b1c808a080015b019960803408163f9000108800601cdc400249e264400d24ba98000e697df3c00643e8a34002c3b8004003c0803979001d5c803c0800cb914452c80a20801b550040608028c774f0006c08001df02abb8801a,
  0x80085f033edc808608114890018c8807e08006478612bc802a08002dd006ef8809c4eb36001560801f7501cbc483e804ddb40176080109d0027f8800a3656c4001a0806b410073f08052148f2c001e081a43d0018f080020736fc00360800685008ce0801e08012472943dc80d63cb538001403ec3000700832ea900081080080807c190021a0806a080154100e3648126080007f08002ab040501000c804d3800c80345b8002e0800a390062ac81161447f0009a08009350d4c9480080803cd100e704811a08000fb08003df015b990150080005321aaf883606e432800e8085519300010880321ee04400780811ed9000bd480be080232f0266e8801808000e30a1418802a0eca540008087b9eb00004c80220f6d80003826b310003408000fb1687f8802a080099b025f8c802a08001d317970080240800259017fe8800c0801ca5000f60805a56bcbc005c080061f2e191482680519b4004a080109100cbf08046,
  0x6856b4002a080084106b40880060814a010030dc802201ed0800920e312c001808017f50ad204840601a5c80122460d2c000a080004715168080a810000a340f830802a08031ed000b1c806202163800220800dd5079014801808000e9015444808c0436c401540800e870064a480020835a230000a0819c080277f004548800c509910003008003cb004ef08060080003b080025749ef910002ce3c5400c6080142f00a2e0802a07eeb400ca080079d00310880120277a4004a08017bf000f40805e083fa6d0000fc8020c638ec00540800269080045501b8bd006c18f6ac00a81d1c4403fa08001a3afc6808200100002f0bb580800a0800985972624800e03f8500096036a3400460806b75008b6880063f01740026a3a740008236a14c001e08000950fd800802a16568400d401aefc017e084a7cd000288805a0800281010c7480900801ff3000e7c80380a93640088,
  0x500460009e1e79fc013c02945404220807bc70134f8800c06e510014e0801bf7077364805a067e000032651604007008019b5000b7c80180800c2f00354c81460800e8703020080a00801b3b01a040815605160c00323eb810002a0293d4005e08005c901a520800e0800be901de64800c080481d00075480ba0543080048081ac9500131880940396c00084024a98002619e95c000a08115f9004128801e235b540026070f90006a0940440032080138110584881d2080015d05904c840a0839f610000e0809a08000f12f41a48054080068301c284801a080401b0003b0808208074ab0067ec802004b2e4008a0e583800342c1e1000620806fe300354480180210dc0148cbd05400808a037400640804801009bf4810a0809bbd006a108058139c8000665469540030312a5c004203cbd00038369ee00042,
  0x800455080048b00f8ad02ca126318002c0801a1714d1308156019fdc002801ded4002c0832aa30000a480220dc788000e7e869c005208041f90004688006084e3250000b4804a080011b01b6b880420800e0919ba54810c661a04028a0ba48800ac05ded001bc08000c1132e5880680391a8000408174d1002400801401bcf8005208013f91254b4804a0894b130000e0801e19a96c00360c656801ae08043e703ff3c80140879dc00de0357f8000608000d302ff6c801208019fd00140880a0270d98011c0800175393890802e080ace7001ac480180800bcb536fdc80780800e17002cf48096263448004e08009f546f80c824e08012d102981080ea10ff9400d2312bc8008809e4a800020805873000e8c800c084638d0000a4802292e308008c2c78f0001e080a82b005c2480040800617006b64804e413bb0003e08003b3091594800a08006fd0686408030,
  0x8003f53310cc808834023c00fc076c8c000201a3c8001c47cd90002008373a900017080300803143000d70800402ecc800d802bea80044083438d0000d08052139c8c000808036bb00088c809008005d10067cc8058087a8670000b4802a01b7f80272171bfc00540805e1300254c801e080184d0013d08016228fcc00802e834c007809976c000c081e76900009480e20800d871a416880e4080024108003010439510162659e14018e08021b500113081bc080008302d418806ab926d4001e08000470542b8801e39a8b4002c0803eb9044bcc805e0800277012e28802408045f70003308008080010f08001512857a1003a080006508001330285b50002080700f00789880a8076c78004008df7801dc0850a6b0000a080fc0809d55000cc880d008008ad0084a880200800cb500bb78815a871254005c08030bf04ac2c804013d58c00249506dc000808014d50055348082082f8000a2,
  0x1de02001b60800853001b9c80f630688800ba027e340080080187d00595480406fb8d4003c023754002008891c007e0e75e00028097d1000480804ed10114008002329584003001fec40066080c4eb000e5080420801ec5094b4c8198093294300001c8180024b5c02bc0802af100144c804e080018d292ea8802a04800c00020e0d50003c0b35e8005e97ccbc018808051a7033a0481e4045edc002608000e508001072cd579001208f3013000064803a039cc00038080038b03ce30803a08037f302412c80300c015c00c8b278fc00040803e6301a994803c08026050410948072080006b080009dab03a9004a01ee54000608110c9000f5880240902c5b000020817a0c9e5a500000480841e197c005e08006b9015d088132080009510e4a4800e0881625000098802a1b2ac400acc7676401dc080c92f000364828208012c100e600800c033718005a,
  0x238518015c29b2f0015008006df13f53080020800f29006d2480540800a5700562480360800e71001f58809c04e400009c0808143001ec880280280c800849aa49000da08ea31f0000148166b720d0006e083cbf50000ac801e030538000c09704000220f252c003c0cb84400e4080003b080052f056ea500aa08007611be948812040c2e8011204368c03020800257047f8080100800b110014a080081f3930002a03febc0034046b9c004e080017b012a988012905424001e080c55f00028880c00426a8002a08039cd00bb2c8078a89fb40042083672b0002708020083460300005080546aabe800c608011272e56d480a60bffd0025e080051b0d0e9c8056081096700255880160802c9f001794802608005f3043d50802a11019401780561fc00960800727ce3f40804a080220900359c804e8bb9b00052d7406c0002086163700005880c4,
  0x802fb300672081ee2de24c004e08007c3136d0883f0063038003a24773400b46170f400540801f67001a1c80120802e33028320802a080f26900135c8044080013900eca48078080560b0022c480828d49b0001e080092f00ff3c802c01cccc005e2bf1400018080015d0e7b7080060801d5d11627480203c24f40058883fa4001a1d04a0010899a2b000a208134ff00283c80a002aabc00187dec5c000e074a8000224cdafc002a028b48014a6d34dc010a57e2c000e8242df000c0130d70015c080121d21f94882be31940400966615f0003208003731d0aa48004080433300692480140315f40036080d387000770808a0800fd300107c8136080179508a390806208015c501d20c801e0523300018441ee0008a0800aab00161c8040080ff49000f848030080064d03e4e4802008001b7080035501f5ed003c2289340046,
  0x800a3100171c805408004431d8e6c808c0889f3900002c8016172cc800865e3eec006008dec55000044818a08407800060804d5900a1348006080010d17ebc080080800653003c108016081a9150001a4801401a98c001208005ad0cbd28800608b19010000bc802813d46c00187331f4010e025d10000e83a6ec015c0803215000f14801c791154001a08009fd00175080a842cb80001c0c8f2800a439920007981346f000f402fa78003c037b30003c07c9f800300801d4b0056b8801408002c5090fb080043b0c880036080016f0d775480a201e348004408061cd00da3080660d86440064080355100d5fc8086081370b000dd08004080139d020b08801e0800cf72094e48032080363b00588880060f33d40028080004f55f65c80140830c6700022c800608005cf36c9c8803c5bbee0005808024d906b43080180ef400006c8bef4801a4,
  0x801e2b0013f080300802287001090808a15001c01140d6f64005e089c797000018804a02d32c00963d7d9800ee08047fb001b6c80c87de90c001c0804ce1000d8c800608001b108001f301def9007e04ba140140c87cc40052080215f0097c88098c2a598052c0801fd3159fc080b607b50c0072075d1000062c5ccc0022080010f08001cf0ca0210018080154307a790800204da1c000408007f700866480120800527005f4080c00597c0000e06f6c400223d4a60012e08155dd0000d480e40ad93c00c401a3dc00140803703007ffc800a025cf8006608004eb05760c803232e67800040802b7b02cf40803608003cb0545f4800e0800a57008468809408005152618d080080800161010d80804608003fb003c0c80ba080137b00f48081820924dc011808009433209c4843a080e40b0047c8802808006471a1a98802009e53c3000008801c0800d2d11b650804215969c00b4,
  0x80144517aa74803c0816c45000354803002d564002a0812ddf0004208032080112d076654810c08025cf0a48bc805c0ff46c001c0803daf02c13c816208005930079b080aa4c0fdc001008001b708001cf027115000c08088ed0005ac8006080280d01b16880540800025080011b0c82b1006e055ff40100080017f080052702175d014c08007eb87ba2c80580836aff0000cc800e163090000c683e58003a81669c023c081329700185c80546e7f7c0028080059933834c8024080074b171b3480142e982c001e0448d800644161c002a80ba8300006080007f08000c7036d1d001603c408008c08006410795a08058064b9000540800da3004a5880240802dc5001e00802c080074513ae788022a2a89c020a0801367001ef081700426b001780800edb01b18080067022f4007a2fcf80001c08003f5241b48803e0801a690a04b48016081881b0002a080500800761338f008010080044917b56080140802d430012e88084,
  0x1211dc000c02dc9c007a0808da7000e48806405e41000428e1e44002008039910028cc800a1dc2c800ce08006f1004ba480160813e0100069080500b41900078080150b05b7c0803408037ab00e3b8800608026d500e094803801f184001c08025310007d4807808004eb0503f4c0bc0805da30012ac81020e6a08000c08212cf00032080640800655adec3880d414b6f000e40802903031bc880f4084967b0003008158a5b230000a021a740482b68e08005808006c5003c7881200802629001a28801a08013d90702dc800a0678000012080010106b7fc80260800bdd0258508052c7c08c00960800427008040800613074c00240893c4009008003d7080044901437d000608028510015c0801a080159b000c94806c080089b0a8a6c8084054fc4004ed6f810008e60e244001208003d1005f70800c433a28006602ccc4005608dbdbb000040804c0800493016188804e,
  0x80645d000a5481d20817267001068802a08018d70023c48002085770d0000d080b20800a1f046ee480ba1061b8006008000f108003ad0449e90042179e2c011037004c001030d83c01bc1f4a84008a875208003e0804cf300052c802a09fa867000008822c08001f30189c080661d5a340080062d7c004e08002392bedb8801e0804d2700a6dc800a094c5e7000018800e022d2c00060800b930d3d20805e0800d4f015ad4806c08002bd00b9dc8066080008323d90082b2080018d023a5480080c1dcc010208003a90135e8823a08038dd006ecc80baaba6a0004018b160006072ada0003c08010af000f188042039c24000208003d141a5208016080beb700240c800808004810289cc800601ebd8004c08006a10091808068080016f5cf1d08036db16e400160831541000198803281c3ac01f23f211000e2080049300453c814401b09c001a03ac3003ee18c96c00d8,
  0x512fac001e13b078009e0800a97005b9c80724c53080030637018000a6a9bcc00540800ac14487dc80aa080220900ae08814a0803f8b01fbf48042080009d08004c101a9010040061c800080081e4610006808046032d54019ac58c4002d008001390800745010fa103760396cc001807df94001a0805d17003310803c080010168bb888010086ace10001c8802c0800d4f013ca0800c3f9e680016080016714295c80069bd0f0002c080e5a5001318806acece8c002c060aac0052125118008c020a50007602816400f0080188513c17c818c2918f400c808042850153d4808e080008908000a7337d41031a08000b508000f1163e35001e1b95b0003a08002f504803c802a0846ccf000138804408016db007000803c08010b1012ab8803a06cf0c02480802f7d07f3f480541cf15c006a023fb8003803f688004e080368f0079648022700458003233beac0084,
  0x1ad540050080075162b99c801eb0e37800360800b2305956c803c042dfc0042031af00132083be1500007c85da4894f8005cc84700007e080081502509480400801d1b00cfb4800e0801e0b006d28800a01e774001408016e12c0954801608082f9011d00802008006530587c0801c76789800121464fc00ae8b7f58000808bfb87000028801c1fcbc0000eb9b9e400100804c4b0012cc80ec08054110079ac80220800871058de8800e030f9400248385dc003408abc400180800dd32867dc805408198590002ac80a2080044f55de8080680575b004b4080235304ca588278baf0680012d41efc000c0c39c400c608006a1c9cd30817429f978000a08008ad086ed4804e539e38002c032fe000460812475001e9c804e08b1aa5000078807a06678400060800dcd00ee78806408008154500f08048080097700582080080e6d100016,
  0x110c9400144ebf44001c080061105a93c80126f0d38002a08010fd0071c480780800d0300bcf4801208000f108005e7021a210102080039728aed480ae042d80001e080efe10015fc803e67587801a208667f3000024807a08003d12a475080060800dc746d87c80160800407475188808019dbd800b205811c000e080085f0026c88048080630d00c0b8803a08050ef02b4348066080810d0013f880120a43040002080ea0007c0800853800ec8801e09f774002c6dc2c4006c08219fb000ab48154080092b02d384801208015c50228f0816e0808015000234854e19b008008a080adff0001f480300824cfb000094803447d63c005441d75c003668aac800480800493823818800c08021130047a080309c66c0001e94ad5400a20804c73010d4080300500a0000208026f501c75480120b9ed8008a080007108000830244c5006a5a7590016e083e0d100003c802c4907240004,
  0x3df06c001e08051df00c1408010131820006c08000651186c8803e080120d22a894800a3033d80002659fec00460801ead093f48800c0800c2f011a90801e01c8b40062048cd0024008004ff525610829832bb60003008020ff00bb80804401c5b8003422e750018008009ef017670807e0931d40030080298f0014f480ae08000e51029d8802a07c9ec000831fd5c002408005ab9ea16c802401d00c0036bbe77802dc062fc0004802ea30003c8c2d6800160740340050095edc004693cd20009c08003ad09a308803c0a839000c6080881900141c8002080122b3074608082080432700acbc80680801bc50090948306090034500004081c809d330001c08082b10001f880300801247000d9880667fed4400020800fa301dba8800408001b70372c080720803cdd000e7c802408005030d2b348006082d72d000378801a0536740004,
  0x8011a700d12080540807a4b003608804c0811677000720809008004430108c080383cd210009619054c011408000ad080033b0b28f505b2080205f0ddc68826405da70005a041a14000aa5bce8001202be54004208beaad000060802c1afd98007c0815451002070801a080b89300223c80dc118f74001419772c0016225150001808001c100c96080120803d6f004c5c80020800de7004e28801c0426c0002a034e24001208004ebdbde4880420803635023cac8036061ea800081f7f48001804d34800180707080004080005308000971349a1002a080183b00804c80260f274004740a1ae800be1dde64003c1d0ba4007a8951300040080260b001170803e049b7400760800edb541188803222a354001608092d70028c880d2080102501d754807208000e906eb50814008029050084b08046081df1d0000e4816e080020952861880320358f40054,
  0xcb7c8003004e418021c0809c9d003d608270afa980003a031efc000208031f7000748800a02804400143c1ea40024134654004c359514009c08001eb069dd48050080094d24052c80d00800cb9006b4c800c086e81900003c80a235c838001a0def14004c2692a4001e24e850000603717c00181d700c001438005c000a08028490117a8803608207610015fc803c0801c4b149b2c800c0ba9b4006e0820e2b0008c082aab28654054e0800f252327b0800a0ac74c007808068630004ec803e3eb910003022871000762dbafc00727b186000500800f5907c280800c0800cf1002108800608f608f000014801c0805149003dbc803801b9ec000a08002b30062a08044073e58000a100020b05ee5480123872a0000202d9bc003a375618000e62edd4004e08004a3128690803a08000df1d09ac800e,
  0x81b8cb001558800a0804f3f014f0480aa080f44b0002c0801e0800e7d2deaf4809a02b47000620e171c0172080013301b28880263a9934007c0800269b3a93c8050080175d005d14807e0800eb10013e8803625db6c0100527c9401c40803067015dc48082447ff0014a08013430ffbf482d00f3624003202460800b806fdf8003c080013d0d4d3080060800137d7f334802a080050b0f4590800c169a28002c20ba80001e080026b00808c8006098b780024080017f0800223071391004008043e702877080740858ad10000c880d614fd9c00680800be901d4448036080048b004c60801c0800f4325f2d880a40802345086e60808224582c001402078c006001ab1c00040819f2700009c814a5019a8002c66dfc000f050eee0002e0dc914004208002dd13998083fe08085a3008e3c802e0800755044a18800608019ed035664800e080006137d000801e082c8c30001348066,
  0x8759e90000308056070dd40024080022300ac7c80300814107000124805208205b5000378801808016090819188054080006b08001c107f50100500803901025a20806c08001910800257009089007c0f4170023a080e9a1004f1480500211e4004c09c84c008a100001f1d8bf0854c1e5538000e429cec00ae08008e1006dc080060804bad000934803c1c06ac004208001cd7b91d88030025088001008016eb0093d8800e08002950ed9d4801605ed70000608004a90176c4c0bc427e040016080021d47a5408068080003d070b50801808ecc00004080119b18be9880560806493000e1480040802905005dcc803808025bd000e3c801803c46400601f6784007008005d1235e2480722500e000780fddd00050080260500fd90806008002a1126a1080300b791000400800a9f02919082f603302c013008014e70f968481d602c978000aae5d84001a6dc6d0007c0252480068,
  0xa28124002008bbac0040d59e1c001e0948d8d00001880060800043128b5c8060ce3394009008644b100024c801a589b9800400d3db800300800527008e9883f2028304003c0800f3101d53c800c3c817c00b208000c70c8d90801a0e11dc001608004c101b210803e0c4c4c001c0801aff05a6cc802008006a32240b481cc08028c100180c803209a420b000020800a035484003808002510468148196080f91100117082400800a99009ab080323274cc00222101c80032c67b64001208410000580d7730004a065b3c002449f6c4001c066fb400480827c0d0003848014080021d00c404801208009710c4f60802a04eb2400460803a5101e7808168116d90035c26dfb800ae06989c00300815ccd000d24800a6802c8001e5443440062082a743000118806c080269f038ad080240c4768000a287b2c0012,
  0xb8422c032608016bd00278881180800dc9024c4881520801039154b748234080f42100037c800a0867a800fcb55120001802db7000f608007370022448026080608500041880241acd500022080403100333c805c0cb1a40006296cd8006608041e70008e4801201b238001c2aa2c0007205300400d2080006d070cc8803808013870049a880be0805cbf01010480383bdd6c00120800ffb019fd8802e08038c500090c8006080341b0005d080240800107031e48808003fb6800ca0800bc308e29c83140813e1f001624804608162c70000c081a032080000f00812839001960826a3eb4d4000c08021d710531c800608001cd02fcd8802a08000ad08000bf023345001c080139d331fbc8078226f14003e0aac9000282c2320000c0800133b78028801a080016f0338248058080037116d07c80180d0a04000c33765c00541bb16c001ebd6468017c3ad6c0041e,
  0xb7ef300012080013700be2480780800eb71b06bc803608033eb000df080a00800d0f006c908084081436f0002b88222069fb4000e083faff00024880180801aff009298800c0800449363f8080303da06000049211c8005601ea4c00240f30dc0010081fc270000b4805a080469d00357080080800665403ac0804809f010004808013bb002d20800a78078c007408030230080b4800a085af1f0000908032028cfc002a0800581123dd8807c04302005f0080389901a480809c0381f80018085b93d000098804225ba34002a06ea400028084d35300003080080800737054a6080300801d35009580800c080018500d868808e0567cc005606272000e8080007f080015d1c8811006e08030370044d4808e08409270001f880260800de51c933c8030088c92f00002c80340801639011364801e0803a1f0651a8802c080016fd2e0f080049b04a80038a97ca8000a080019908002f501431d00083823b40070,
  0xc106fc004e042580001e08016c30052cc81a202a30001520801525002fcc8132345998001e080013d02887c80580856a9b000084808408adbe500008480861067a800e208000e9080047f03e22d0018080011b080074f010495003608194c30001f8806cbf34c0004a0cee0401a208001eb0459d882a8080059f0084b8800c08721750000808028109530007217f9ac007a08002770baf6882160405a4008808033cb003f848036080495500e250800e32cda4000a086eb970001808006080fe7b00069c8090080023b0f291c802a325500004408032a704abe88234085910000c08058030059488028080889100a608802c08a4d290000b0801e0281d4002485cedc0078882c74002208002ab05b758803208a33c9000034801608026c9023118803608003df06e3dc804e0ace000026080025f1a5414803a080022308bd40807208000830800095c0429d00a20af96800ea08d20404c8293c4c0062,
  0x80990d002164801008002ef010044800e137bb8003408058f10014a0802c080229f0883b881721ccfd400440c109c003c0cddf9d00000482aa113c70040a23e55c00180800241059f8c802e080009508001f307c7110036080460900054c80140226f4003008007510038cc801e0a000000b80801b4f078ab0806c08004ff5b5dc8804805c8680056081e2870003d4807008002690275ac8012080013308001e70108d9002c08013f3016fa0806c30c298003408509450000608092131e24001c08001c100b2a4803808020ef0059bc804008000c7021834804808005270800959003625002a129db0005a1f9dc40050093f9c7000034812a028fc8021e1eaebc021402759401dc08069650003348058088e9d90000e48090080a3db0054b480060800ffb5c2e30800c08001b77a8578801237476c005a07e4200014a74e68001e0ba0140042076c48002e080010d2ea1e480143604fc00cc,
  0x80102118c9b4803e287d80003c0ced68010e08359c300011c8012292fe8008221aa340392080013301c36082e8080b6b300a970801608009f5006414800c0800623007ac4800608025d9049380801a3b831c009c07ecac0174071254005815093c002a69a878007e0a031a100000c80960802417071d00801a0800bb9001574800a070938003c080001f25cd40801e081f8b90001bc8116080159b0dccb88034067f50003222c42c0006077b00003c08002a108005bf010c49000a0805419001464871a0802f09016ec080185975d0000c557fb80006083bbc000202b268002e19cefc0050284f84000c08280fd0000dc808a0800481013b408034080055d004f38801208015c110b6b480364262e8006c2aa530009002d5d001860dcac4004a09c070002a0802e33002774801e10f9a000220800e6b02eddc800e080050300fbc0801e,
  0x1c5b64009c083fe8d00003c805a527a60000808882a3000130802e05606400c608008a50073f8809206607c00220f3600008408006d9071a18801e0803d21014d54802409036c000e08102df001b68800408002095d6030804a080bf5d0001ac801608001bbc1cdd08018080013d06c360800e03f874006a01a190001e0819283000d2c805402e224000c2c232c0008080015d0136ac80300837a210000dc80ee0800ddb0186a8807a080de3b003ee4803a08001c10110408138023370018008006b900ae30807e08017770f7bfc810208009235222d0830e0fe18c009a8ef200001210f65c0084caee4c001e08000532afb5880d8083fa4500043880080805beb001a78801009126f7000018808c09ffe0004208373eb000514803c27adbc001c09cdcef00000c800e08ecd3b000010803a08001b707f9a48014080038f0f4894803c100012503ec9c80182598f40006d291000082,
  0x81b6af0017d4802208006f1080082900265900328c956c0006080741b000b18807802339800229eb4dc00360801d09005238802a184c14002c47e45c0028081647100149480080800fbb10e9dc804208004ff18ee78805ed0803c002401cb3c007ace3060001208059990033dc806a08051f5017fb88320080b2c300a7c880040db4e0000c0804e85000528803608000d30800455033f250042217cf8002636926c000a080071300406882f0080011532ca0881ce0652940282021e18007e0ab4b4004804a21c0006093233b000020802a0806c2900341c800a08075d10016f88018080b9e70010388018080028d009af88018070e480096080006d080020904c8cd00061dcd30002a0344f4000c08b1aff00006c80740be52c00040525240012069690004a18ced40294046b5c00be08006a197435883bc043a80003a116d3c00362d3d20002a,
  0x800287026800801c08000c10c3d98805088a888001604a3c4007a033728003a5dd4c4032003ece4014208049190121508014083e681000058801002c9e8002c3586f0000a08018df0639e4800e08253790004008048080035b5aee7081260c2a349000004813202abc0001608496690001d4804e08024dd000618804e0800115468d44800c0a19dc005402a1bc0096080090500309082decc4dbc00ba0804ac5000a40803c080da5d004408800617866c005e41a9000074a7f288004608036e3029c3480c258ee3800b20953c40048019e54007408006df0f7a6c805e082538b000090801808003d1034140807421b668004e429b6c002429086c002208059f300759080060801d4b009e948096080631d004758803c172f80001e09c63c000e09d47b1000008811e0a63ecf00000c80d80501e402f4080061749a5d4824e0974739000028801e,
  0x149cb8003c080048b0a42e0801e08002e704ff74805008368950002bc803a080041b578b5080206152b00016484e84003008000e9ab381c805c0fb80400961e75e000e408023f301f838805e0800aab0d04dc802408026150ce874802c105ebc000a08008bf0a9ea8801a710d2c001e06e708001808186cb000538824c08001f3080023908e311035e08040f702ce8c80da080c6b9009f40807008fe20001808004a900ce7080322c4a9c015a081816d0001f881e8081fbaf000d88800c082dc1f000110802e0511bc000e08080e10002d8800a151bb400500327a4007c0ad934000608014b12ad80080860812947000d9480160800b2d002e688012d3a73c001a08008db005b70801802e34000460803ee700093c802a08001cf00816080540826a5f000108802408000597a7e7080300a56f000f00801a2d234870820a080377f0035ac81f4589f6c00a80eb994006a76bdb00008,
  0x4080a4006a0809d2d00bec8801e08009073fbf4c802a0359b8003c731f10006003bfd0000c080043f16a5f88018052b1800060800d4f0122dc8020328a24002e080cd510002408006081fca30000e4802c228e6c00160800209957270809e17ef64000c0826b5700008c80ac08058f9000b6480600a200c0024080065b0046d4805408463c00320387d00106cc0f24002c0807b190001fc80580fdc7400b4825a5c01aa3b8e60002408003c7009e88802c23f3800060080128f0037c080dc1e9468025853f088025817ba280008080a3d50004b88006080ef1b00578c80180800e2f11bd3c800c08005b303605c801808028db040cfc8034081c8bb0000b480080819c930000ac806a081780d002b6880620808a49000904807608021b50173b8806802b3d800180800ae718560880340800dd5081c90802601bcf402b2356800002401a9a80010,
  0x8071cb000888803803cef8000408003a9005e20800c0c7e480090418f3800420803c1f048774802a74e8900008080008308000a3024f41002a08018d716ca14802a08005150037a880880806aa30125e88026080349704238c801e0808f65000200803408003a1012408803e0801f6715130c861009300c03ba03c768002a03e6340044177904000c08034bb000c1c806c050e9400043c849c00082ea464000a4541100018080611b000720802406a60800260802159053e648024080011908005d50236e500420800c310bae00801608008c30080c48078b9dd8c002a2b7a900012080993b00143480560800f29013040801808000df037cf0801e081c3df0000f4801e53bce80024c6a7b0002204fddc010a6e141800162c4cb4006e08525003cc03b2a802640800cf704e31080f00840abd00007081f80277c0007008011fb0268e0801e08005650044ac802c,
  0x800e57226c9880122343e4002a70e960000621642c00cc0848aa90003b4800608010030051f0800c08001f700fca88072075f840018080098900590480360243a8008c4bd58000a2460994004208008690481e8800a0eec14001e8cf7a80044080071f0158e0812c0c017803309ddd58015a048c240012080006d0b7e1080060eea1c00440392e4003c11d41c02ec08d770700003c800c073f5c00242891f4000c08049e701415480960802485000618800c041d90005649c8dc00060803af3000478800608016eb000eec800c08001a505753c803a080121d00b5e0801e683ae4000e129718000408024410009008090a02d200116082d81d00010484620271300028080045d0125a080f61ff4c4007a081ed2100014080ea0338d400e405bffc0028080156b0e889c806608000bf0c4548800608004eb036d448012,
  0x8000ef025e60805a0ebbb40008bdddb400720d21580078081205b000368802e80244c0242444c5800f60295b40028080036d09bc4c80506911a400220578b8003c04cfb0001808000590800065330421007408005c9009248800c080ca39001ea0800a0800be90013ec805c08027550048dc808a0edf80008e04050c006e031f78026a49fc3c000a080397d00aaa0803c084ef3100007880a4081b66d0000e080220800565050d6c8036081002d00027080b6080366104d744802208007b546cc8080329daeac00165329b000a20816343001794800808008710b368c805e0840f8500006080920676c400cc22d00c04aa0211d000a008038d70030f0803208238fd000284801008038a70014c48012b3cef8007e080032b04d22c802a080153d00b29880a28e3b0c001a08016bd1026e08136cdce0c003e080005910cc28800c01b7a0004208001cd00d3dc8022,
  0x8001df026a9482bc1ff50c022a0846dc300026881600801db3002e68806e1ae7e4003008016d91125a481bc08007c3052d5c800c62135c00582564c4001e1fed80002496c2b8000201bfbc0066081bfe50001d880060b85cc1000004802818df5c001e080101f018f908006bffb74015c99f2ac008a080618b0044e880681325d8001c22b21000500fb6f00010bc7d50003e09da53900001480d2cc2bd0050e08020e3003204815c080074f05a804800608007ed00da1082ae01e634002e08000890499088050a10ba8004608040eb000fb4803e08003130dfff080101015500002044b4c003607c94000c6540aac000c080cfef00548c80060800ceb004ab08016080268f0010bc808a06bfd0000c03f97800140800409026fb08064087a609000048809208004491a798c811e0800e7d0a6de880800806b75000c2884060804f8500c0fc801e,
  0x8096fb00211881b20455e40402d95af000ea3d82ec00c0080582d00404c80280806727001dc4803ea7da10002e023f1c005a080db6b00606080b401b61800960805441007e6c802a0800d81018768805008007f7228788801e06a5040084080061712d3f480340b442c00140a200400a608027c10028c880660800355080040f0066b500440863fb900006480ae0de9f800a685221c05643c6aa4008408032e902910c818870f6b4003c304e4c00460dad78012605b83c002a089058000c0801a03000f6080060801697040d6480740800b5105ea14804202c67800300808b91000218803c14a6100040373650004408005290099e880480802c810087688006083a14005e08006fd1512f0801e3ecf640092080035b53887080ac08056ad008d18806e188a44001e0800c73053f20800420ffb8001a0809b9f0011bc802a08006b90842f08066,
  0x30a5480008023018004c08952f100006080a8096cf0011645400c0004022b2400560800a1f1a26108030639e90000408329ef0000d88012052d64003e08074dd006a58807e0802bcd0005bc80360c6280000aa1853c00320800aed113108802e08019ab01479c8042080096b45f9a880d808051a7000438805c04a440002801fb9000120fb2d40026080227f022300802414c548012a0800841003ce481140800b0300588c835407d0dc02284d7354014c1a6b640012212df8004c081d15b0000908018a3ddc0000c0814363003ac8805666fa94001c08105bb0000e4807e057f78001a5aef740084084570d0000348016080006705b6e0800803f130003433190800c608118ed00117c807a04f8b8006005412800180801d3512f508801c0975c0002a08000fb1efdec813418e2e40096109f880070,
  0x1bfe4001805e17c00260800c41038e4080346a0668000e090f03d00002c800a06f8e8001a04ccf4000408002dd00e6ac803e01e9b0001c0801ba7066b28803294793c003620ee08004e4c697c000a89f058005c0800d8107ae00802408023e3000b08801008c0eb900004880c20923fe300002c81600800821067494805411dbdc0168024024028e080033702d0c0803201e1340340100002fac290c80c6080085f62c010806e0479e4001e2fa4d8000a3753cc0006530418002c0506c0000c021ea8001c0804d330019b0802008008ad00f9b080180800fd10806008012080296f02ad4c805202afd800144e17b00006051eb40018767914003a08001eb2db8e0803e020f3c001808007ed014594802e8d667800420801cc901449c80c0317b14009e4723b8077a0801a0510607c8028a863240006,
  0x7508bc00f608002651cb0808040080c0ef002a00801e08315400aa025b10001c0800bcb003d68804e635724002a080017f08001c90c9b590032080037105fd34801c0803701002c34800e080904f00b150803c038e880006033104000c08001857c7464803a083175f00018080020801319017a5c801608163810007508024236598003609f3240078479de40006080164f00a7a0805a95f094000e080139f2524f0802a458f2c00060809a0f0041f0803a0803bb900075c8006080017b042e70801e16c05c003208111290001f0803c07d338009a84165c00063a3008001290666c00960801a2100112880120800dcd002f1c806c0800f4d177684806008017c901c52480ba08a1e7f0000788084085c91b000090809c0803b590006a8844c08020b9000a4083f4081f5cd000168802c080098900200080120809f7d002e1c802e0800e2f2f3b80803201b05c000408eaa87000024802a0819a930000c08042,
  0x2b538c002a081d7410001b8808a080203306a114800a08ab7000c8080420004632205c006e0802fe70047d880280800eef01ecd8800e08372c00660808159001240806a0878c190000b481f808019a9109cec80141161d4001e09baf800060800fc00780800b5d02227c80300ac3ac005408002a5020aa4808e08004cfb6359883300803b1100ee98803603ec94043805a1bc0014081654300013c802477630c002a08040eb01758880100804a45000408802a080134535fd5480300813c3900345c80c208002e377eba0806622a51c0018080083f3cb79480840800e8f14c6fc8018b8174c00046febbc002c0806779006c1c800a080187f061a8880380800b6f8ca4b8808e26aa5c005408a5f35000024801e11aee800260fb05c001c109e24000e08004d52f075880580801a0501b9488044080a6e70028f0801c0804091000fd8805008001df071f688066080015d00e8948750,
  0x77b2c007407772c01de0e1fc0004208000a308000fb41210500ec08005e702033c80160803a15000828803808001f701cbf8800c03c7d000220a50e4004a080150b12792880b40842787000430800608477c00b8080e5a300336c80b6080316d000d48816c069330002637e7dc00667e30b8001c1859a0006e08004fd0103f4804208005fb021400802812f030000201e97400340833b6900014480300805c890013ec84a401c71c0056c254f000d007d430016818a08000c60e559c0072080166d0c6c30800e080016f6249d4801808058b502e6ac8042029140000608281150002a4804608005a718aa28811608008335b65ac803c026b6400060802fdd00744881060800049bceb0c805402a41400e4080b52d00ac7481169657d0001c08030790023e880321b2fe4001e08104210003b88036caf45c03ca0287e80138dcc848000e,
  0x800d8728ac88807e06705c00a4080457d001fc483280a236c026c1bc5e40046080010f6a80f0802408000df193398804202b7340330080006526b3bc80540806c3501b0cc80ae765b40000c14e99800149c4f0000549e55f8000a080131900426c80060800a850029b8800e08004195160d4801208828650000b8800c080b6330010a0800608051a3009b8c80760802a2506adb8801408044bd0038c0800c080f7bd002c38800c0801639032ab08066082ecb50002ec805e0815797001848812207e24400100ab621100000c82fc0801d7501fb748084080093504692480e8080061f080067f00278500608cef14016808027350029ac801a06529000400820b6f000330813807eae00008209210002a0801dd711e57c80520800a5746636880081c950800c604925c00160800d01622230805c080083f03a8088010bcc2c801f82f6bc800d40808321005b60800a2c56d4009e0800295298b108016,
  0xdc74c0036080118d00fdf8803e0651dc001c21ca44010a0800ed5235a80828c080009d5bc908800e833ecc001e08029750701b080d008002dd033ed0807e080015d64458c809c01bfb4001a3b0858000a0807bf100cfe4800208343f900079080063733ac002813d064000e08011ab010bb8800a08005cf01cf2c8030081181f0005dc804e0803307071508803e080026b01787c803004235c00186005bc002e0800a9700180080380816f9d001870867c01ca2801820806be100b5cc80120814e2d0017b080780800e59031780801e0825277000b5c808208000c10b2bc0800c080464500034880180800c9d38b8a880500800a9900b0088036080055100af4c80160802c810012c080445eb24800720800d010689a4800c0800cbb05e0cc8004083efc9000054802a08004a30aeba0806e08001df08009c7007bd500120d52e000640800eb10018a880420497ac00120800e2110bbd080060800c2f002574801408010f316af14806a,
  0x856e450002548016081978700069080140800dc90e4bd880840ea200001243d80c01e0080118100346c812473faac01221a477000102bf7d000a40d3cd8001c089dc190000f080200cf6b00114080049d00c0888004080021d01b18080f8125c50004808026dd00a100801c156af800180800d690d0c3880240803347000ff080540801eef00f73880620802753000d2480dc421bb400de08141410012908132080040f21573c80cc080163900264c807812e2d4007e0802ce1032e38800eb95e2c00605989f40048080669b003d34804803924402ca0804969000818800601c1e4031c10ee4c006c081d107001b3c800eaf55c0000608084e30005fc8006086caff000158809a080183715d9bc800208002ef076cf080040800a7f06f198801408006df004640801008000fb0e2fe0808a09cabc100000c80140801d87047674803c059b8400700e327400660801a2f057b408006,
  0x801f7b14d7d480c607b5a00038712cf00034080003d0ff8e8800804d0c80174080fc6d0021708046780bf4002c118fc4000a17971800080d08380024084449d0000408010080e78900012080a808019990a2450807a0805eb7004f1c806409b01c001e037218004e080af8b0071dc807e027b40001a5e83c400c60c3580006c405f3800300800241051c68802e1384bc009633654000c227cfac0010080109100807c801e163b6000560807d4d00044c807603e9e800c808008c34955a8810835d2d801d4080048bc0620080dc080107b060e28801e44988c011a0820aa90004f880b0080277301ebf882d44e2d9000960330e400240801b6b030c9c804a0586e80048b220f80006080d4f900058c8054080143b00b294804c0521340048068a540042c825d800ec032c00012a081169f00162c8128,
  0x865327000130802a3d9154001e02bde00034282048030810185800d808001af066a78846008259ff00031880125bfaac00120800223d43910803239e2ac001c01e69c002c085a80500004c801208009f5002788802a029bc4001608007ed0026b8805601dd44005808002bd00caec80360800aed14c8b08038080867d0005608064080218503541880cc081dee5000fc08002080b2bd000bfc80723700d8005a08012af000d948070080016700b6948012080007f08002f5035fa1002008ab8ed0000a0805207f1dc000c24329400c2080c30100296080660800ddb007814803c71ee2c00700800655016e24806e084589300026080c02966e0007e080012503e2c4808e0800463085d88804e038c3401c2080002f08000df066fa9026a74640c034a01cc0000120808c3b00a7ec80400800d2102298c80c808009f747e0c480240800269005cb4801008025930a3e0c801834ac04001e3cfaf80006,
  0x10467c00984b4b0400f615cbc00046c042b401f401bf0401c20556780114080042564a12080101df1000012080d369000354809204acd8002e0284c400126885d8005a080007108003b905dfb5002404dc64006e080210d035ea08010080e2c9000b40804808001eb18a8f0803c47f3b8025ab5c574005a080f4ed000110805e072954002a080024b3d82408110080008b08001370b506100b49f82180288038068005a0802c57001694802208001b7015b708042080006708000df0bfa55006c053ae4002408031a900122480182658840018080101f010a4c80380805aa3004e8c80166f8b5000b408002ab0147a880180800abd006b88800e080139d0085b4809c082e177000134801c0800d030075cc807e8d0c3000b40807091000a9880860802e6f021ab4806a080033b652998801e0804b0b00117c807a080db430020a88012081e0530004ac802a12c280008e08015c10018cc801a,
  0xaf7e7c00169d76d0050c080539f000328804c0826d610003c080200803865003100800c081c7cf0001288040080378d00ce88801408001250452c080460542dc0078080080500edcc805462454c00080801ecb08276c80122c2828007c0800a490021308066415ca4004e483c7800b63a4014000408006a12c337c809608019811f4058807a20095402340ac114010201f048002a08006ad06d904801c259404000608312c5000270800c0803e87004a888078080010f37e9488014a23640053208231bf000f3c803008066610132e4803602e2f0001e080013303930c8008027434003a08db875000030807808015cd080820800e080095f60230c80c0021c44007e080025923bec881240800257046e00803e080077929729c800a080019105a0908038080c40100050082501504e000120800c11033b94800e08023f3020f60804e08f80f5000044803a05e290000c245ad8004e,
  0x80463301a48c8028080035901ae8c8002080002508002f90aacd900120800a1f0045ec800a0e33a000ae28857c00a80800d5559076c837a0811881000380844208067810003e48002372578001001b198004408cc923000070800432b458001a063334004801c9e4001e099db8000408002e75c64c0802c0801bbf01d3d8803c093190009c827e28001ebad634002e080010708001911a9461003c0800f1700b478802c52e67000e416440800760804bd9002364802c0800e4b00595c800a08774b90000308018026580016a08015f700184c81900800e7101cdf48054080048b05ca3c80aa86611000120ec68c006007037c0286dd382000541f291800140c4cf000220a650c00660360c000060c8b2c000e08006a116a758801e04bca4005a08024d9002858803c94ea90005a083358f00061c803a1c7f5800c01b73c80236,
  0x80529d0009fc8002080003b08000c105fb410034033588006c08003370f1e0080900920a00024081bad3000438814a08033ad0016bc81800800ddb029d5480b00514b40016715a280030048378002a9c4e3c00200800f1703e8cc801e0802db505a908806a08005a7a802dc810e084417f000168808612718c00240804f6700044c80400808dd300072c80300831f870001bc801a059b3000340803b800680800e8f208a08801043ee280030071838006808001a302f49880ca217fa400fe0805149001e8883100802975016578800608072a30002c4805c03596c003008009070569d4805a0803413000da084b6080ba61004fb4810245f110001c4d3a780030080b87500058880060242f4002c08003f503784c80280800cf10022a4800217eb20002208050d500075c803811b28c0070080ff65000e348024095c64008c08000e30290b4802a080229d0bce58804008001250231788056,
  0x800b996018b4807208001e708002650364810062082d30b0009d480840837c750000ac80b20800f3102db108014cc85d800580806b11000d988018067b18017621f16400182742a400940800515004fec801408064030008d480cc16e86c003c04a1ac0058080011b0206c4815e081825d0000e08012080011905ad84801c0800683002b2c8014080077907508c804604539000f001aa3003382c9000020a04a1f40010080026b00f6cc800c086ff0500005480420808c81000270801e080b2b70044c480d4ac583c00dc08005e75545ec806808068e101433c80f6171268002a07d86c00060a353800be0d1244002a080051b00c918804a02e99c000a0d560000300800251262c208024136d8800180800377008e3880140802add07d3008064080357d009108801a08000fb0288948052080018508003d1012661002c0867a47000238817a890dac021a08013f3087d20804406ef18000a,
  0xdc50b4002a08000e50e8fb0800808975850000a080460293c4000e08c5cd1000058801887596800640804807005100804208000490c3aa4809008000a308001c917f07d003e0800a395536608238089873b00003080cc0865980006080396b00f77480248784cc001a087bcc500019080541b5458000606c994001e082d20007208bd5400580d6df402289efa9c024c0801a7b03309c807a0800101012fb08022081244b0010d48006cc86a00050067900001c08005f30157f880ec16d390009608020270137d482442ac1bc00140858bc006421e6940014a7b684001808002a1080060700af6d00240decbc0046554ee0003e34907c00b4080280d0010f4803a08042230005b8802c0a5fa09000010812c6497a8040c0800f250a4400802408067e5000ee88024040dd0003201f874006c0f26a40052081d633000690808c08000b508b1c8800a,
  0x1b2c8001c08016cf266a008024091695f00001880a220b32c001e2d81d8003208002e706a324822e04478800160803ebd008dcc800e066e3000580806bef00048080300800f9501f0e08230084a8b1000140821c08001a32263e88280094ea80014080008b0b7160801206d8a4005e3910800002080050302753c800408000f1080017f022f8d00369cfb8800480800a670646c8809c3ff840003c0804e2b005e388048723d38005c080038f0e0f80800a0662dc001803a47c006808039fb00061c802a09cade3000008801e08003a9006614802e030480010e0801bef001554818808006d9008e4c807e04dea8009008042550007788160084d5bb00013880d808285f700052880324b2954000a62ee90006e08184450027ec80ea06e7a001e088a060031646398c001205c190004e08002770080ac800c080351d0008c48020080710500122c80286d5d140024,
  0x80139105ba78801c0805455003fc0800e050f9c001e202fb8009c8941d00004080036d04309880720f009c001a0806b890156b0801e79fdcc004c074e14000c5d5574006608011ab04b82883f20802fd1000df481de08051d300103881ca0802669076b4c800c2461b400121165e800341d7000000608032cf0067bc800c0801ec505cb5c801e067b60000e080368b0261948088d6ea5c001e080686b014d488008922f780046080f2b1002d848048099f84006e14f7d00136084905b00012c81ac02594c006a080360701534881b60a5553b00000c80bc05ef4c01540800223013fec819208064670003d880e601af14002e1af34000320475c400340800bfb04275c805074386c003c0801faf000a3c80822935380020080f6ad0003f880420803a67006d0c802a77efc0008402b3480028094b105000018805008036cd0006c88048,
  0x800251006144801226fad80036080562f00059480200801aa70023a480180800aed34091c802e0800a39012870822e08069b500045c8588080138b3a7364814a0801d870e5d10814a08001cf095c94800e08000e9080060d010dc1002408001b75f60a8803c085d00002a0801241003d048018080016f0173fc805a080022d00c1188018080014b0124b88052080080f2bc71c801e0800607023a78808a0e3004000e084c23b000188803059f128000408026f5010f2080260605bc000a0800fd905b5c0801a08009359e399c801e182e900042031034002805262c00140a004c006408084a9000f24801a0800679031588800a794e7400bc080010ddd14ac82fa089a0805b2089171d00007c800408a97030000cc805c45535c001201a9b0000c0800b2d002c08801c0812a010000c080140800397018568802802ddc800480802089004608800608097510030fc80180802231000fcc8054d886ac0006080082708c29881e8,
  0x800a9322ce148082080d7cb0030c0801e0804b3101f914800c5ea1e40026c56020001275d7140046080038b02b230802401ccf8008604574c00240b152c004c0801ca30008ac819eb44680029c3d3798001c01c2f0009608048470003fc815208022db0365c0808205693400680c8d045000004804e268630001e34d99c00ae08294110000b8818a080035f0102e4801833486c001208004cf68c4f080681dd1000046db96fc00e405baac004805505c008c08001c902d1b48004047ed4001a06b10800065336e4005a01ea2804ec019ff000ca08001af0800223098ab50002080e6ad000328804608003370fc714808a09d6c80050402e18000c73a74001860800295080079d00796d000a28cc2000380800ae502e270800c4c2008002a08032170008448030080b23f0093f4801e08268b5000598809408002f904f380805a,
  0xd5d788000c13fa700054080040742145880420802fc300e214801a080031d126470800408021c100712880260bfac33000004802a0dea880004028920004808041930078f081fe1da45c006808e7cc005e0391f8022247c10c045608114a700064881201649580056080037102fc3c80060f2720001e080531d00073c80360800cfb16ac78801804b7b8000c120710004008009f51fc2908036080220300fe94801406244c003c080043fb6a3f48046196ea8000603f684002408002cf01077c801a064870003a1b366c009808d03210000148142080080f08977880bc0800209032c3081740808af1007b5880fc0415d00234081961f0006388010c56ad800542f44e0008c03bc3801da0801a2d00473c8066080078b0107a88004084da370001808042499d04005408be43f000084803608003590084d8800c0809c97005490810e23fbbc0038,
  0x8000c501c1348048061554001a04b66800ac081ba87000660800608005d1005b1482a805bdd4012c05ee9402be25d7d0017e082b0c10006fc800208009e301b610800608dc315000014803470a754001a0239c8001e3a944400340801bd10062ac804e0800a1f00bf88801e0804ffd006864802401d01c000608010850074b880b608016150775e48010080035b08005a700a85500a40802bcd014c84806a44b17000486a0a4000325431fc005e081213f000a2082061a3f44034e1d339804ce0569e400226e992800064ed50c001e0803e09001b908006080841300975c80620800e3b001700806c080028d13d00880340ac74000140814c81000128800a08002f903668480300b2d04000c242fc40006030f00004202c8a4001a0800eed23dea88028080ec51000e88804447b510000a50906400aa1f82c8001008194db0001f88030,
  0x2858b0009401f9c800a8080050b02ac4884bc07cb000012082048500008480d408001910615bc800a080336700bd60802a072f3c015028babc000c0801a6b002f9480500825fe5000064800a0802d0700726082060814db300185c8084080050b4f56dc80540801645001c3c8024080041b07f5448034082fb6300006c80080820ec9000eec80183190f4000a0800f6b003f60802608048590060ec801e09390f100003881542a6210000c0800095080011b0ab499006201bd8401c8080058f8fdbec83b80800b51023ab4807a0800b5d00b2a0801206ccdc001e1c3cc0001c0835335000768807808067030032e8803608022db02be24807803a014002408027190f6384805c0361b400760800cc701df708254081f7ad000ce8810018076800022dd43c001c0800fd9015fcc8018acc08c005608005c905ff50802a0800a67002c3c801608002c5313e30805412d878000e69235c01b603eda00052,
  0x1856500022189894000e0801c730494b080ac08020a1000ca880c2092302b00002c801e085b64f0002788022080ee630009e480d20f0030000c08004490038b8803203c244000c0801247000ee480246a901c004808019c709552484ae1ed69800060802ed305837480121656a8004e08007cf03a49480200802c230041bc800a081449500274880201df9f800040805dc70151e0800c0800a39036fd8802c6100700018033bc0003608006231d756c8138678fac0024044ee400c6080a10005a365a1400420805f110002d8815a44460c0002b81c2001ea104a9c00480800c83172d7c81d0083501d00004482e00801bc500275480b008002bd0411a4807c0800e6b17e86c800808007d30021ec80640802b33000bac800c080155f024354800e1efaa80024080f679000df08030080be7f003af0804c08245ff00013880861643b40006083e5150004a0801608018d718612c8002,
  0x8055c902196c80320826b93000e608082080c3110001a4807a080017502c248801c176010008c081c2250008988030080074b00f08880480820d25000208801e080151f0715ac80161000007080001dafd7c10056087dae90000bc802a0805b25001f40801e08098c3000e9c801c20d9e4010402542400d2a0c820006ad9bf6c002608015cd0744808028065f70003e080224b004e2c80b4392314000a080132701f758804a08004a92b62c4821608058d300167882e20801de1004d6c809a080161b002880808c426fb80024aa9420000404ab08007208000ef080011b4b6fb5001a182c0000a02255400014081314d0003f8809408000bf256530807a08007c3004b4c807c08a995b00005480660805b4b000618800808583370000e8807e08b6c400100803037019bcc800e080008306aab080c408001b1080020b00868900a8080120d11a3a881b803dee8006a084df510000fc81d4080033522c95c80300801091399e64805a080178d01e4388014,
  0xb5128004808007090521288038080008308000c7818739005e8f5074001e146d900080047570003a081770d00279c804a081170d0004b881f00800301020f5880020800823147d4c804c0803ffd001674806e0f43f000e8080006d140dc0804e080043f01be1c80ce085a3fd000068803a093ac2d00000c82f40800305009f3c8192080226301ef78802a0800f25009e7c80420800e3b014f708024042f780014185e40001208041bd0007c480b40800ceb002cfc80700801723081744801208001c1266490800812b1a000160802029001cbc8014260074004e080c577001e5080b8080037708003cb009cc1028e03d674008c15847c00100a0bfc0032219c9800f008000250b1e98801803ab6800668539dc0048093d84006a080df2b0023e881880803277000c5883520800727003f84802602fd88003c0805c1d0004f0802e638cac0014080833301294c803ad84908007a08108ad0001dc8010,
  0x31722402a41138d4004e08014450932a0802008015c5003b6082bc080bfcf000bb88084080083300fae0801ebcf10c001a57277000849fb758001808335d7000638803c08001e706c7c0800a0802e010009e480563f3b8000b2557004000e0801583101e0080060803307002ce4800c09dabc00e403e3cc00284054bc001e98bd8800602ffcb80026029aec00582563a400180386c4027c3e2e840008080181d00181c80f0080007102f14480601831dc00e20f5af0001e08017ff01755c803608002090c4c088018550c38003e01f504008208044ab02afa8813a07f9e4008a026630000608005bf00e924809a20f4f0004417e9b8036608017bf00a5648120080014b171fac80165af0f0001e0801b470c518480080801ead06d3b48004c01a7c00568b35b000880800971493d40804e080006b1a5e0c801e,
  0x801fe1021958801e08001c10ab1e4805214dac80104810f50017408004a902e528818c08000e91f7930804004aaf00096080e4c700270c8072080091d01fec080fc08029e304a1788044084d63f0001c080e208003a905ae64802410e474003008002590800869009415003608007cd885fd88014080421f002d4081020800a390228bc8058081876f0008f48036083ad830002a081320825ec500009c806e0805e570075a0802e080020b03596480505bc00400109e5f5c000e0800d010035c880240fafa0002205025c00aa080064708c81881aa080047f004bdc8052081e8dd00027081ce0636cc03ec1a8d8c00d808173170002fc802e11cb5000aa08000a761ca2480666b761000b20800655011274800c080276b0014c48006068298000e0800c2f00a72c803409e8d4000608013bb085368800208001e707193c803091bcac00161855080012080004308000b3054ead002c080eec100065c804012f45c0344,
  0x346a4014c10375c0060100005336bdac802864862400087c14d4002204759800320c68703000004804608d2eef00001880f60800d3f4dc5a4800c080619101e30c80129ae7b000320a28ec00b809297c010a08039af0086a8837e0801ca300d76c803c1817fc00582dd494001e28ea38003c1bf3f0002008015370116b0803403b7d8003208067810003ec816c0a880b300000c80065e9da00026081c26d0011ec810023be9c0054269c940114080dae90013d4805a08000bf0cb190801a063e5400b2076a580062027e0c00780800f5b5701ac800c080404301f94c816008000975a7614825e0800281068010825209df52d00000c80321e74f8000602716400a03b39f4004a7cb748001c1b0750009202c654005a18c6b80040080122b3973c8801233ba6c00541a5bcc004a02c37801b0,
  0x80051500459080e40801c2b061f08802c0800ae7006fb080180929800036080af090007c4802a080187f139cc080040dcae8003e081cc75000d34802208006654b6dc8802614832400068322e0002404acf80036080239500568c805e091e237000030801244bb3c00c00802eb700ad0480b6080317300aca0807631259404ca01b3e000a2080079d0aa62c80b208013af03ff78814a16df0400842e9974006208006df5776e8802e05bd0400729ac008002008017b300c7d8800c054400000a07143c005a08005b3744a08801ac06d1c005487023c007004cb2400141e9a04008808015f705724c805c0800191011ee4800c080416b04228c801210a8f0003a08060bb0003848450a264ec00800800e9501396c8006080179f000c5080840812c8f00066880fc09de10012a15e6f4003e080089b0020e0800601feec0084cf01340034,
  0x8000890f0a5480420bf32000220800be90c1614801acb2568002e03ce7c000e021b500048431020012008005f3b5e160802a0b3aec005a085dd2b0000c880400800a1f006af8800608003771166c4800e0800c9569841080dc645468026a176d8405240800eb92045fc816e1a968000302c0c60001c01eca8001205bfbc000c2fd3fc000e080091d02a31080540800e1d2dc4e880c40b9e2000180803341000cf0800e080132d000dcc80480801085002e94800408006a327fa448032310bf800223ef2d400420803fbf017550803608140350000cc800808248d5000244801608000e908001512f92690002080f4a3000364807e059c180022bd587400240298740072aab54800cc0800a133315608086080026b031b04822c08626750000fc80720626e80032934c9c02c2380fd001e00800fbb54dc5080ea08227fb000144809608dec1300003080f0,
  0x3765c007808024d90015e481ac08adf4005e0bae1007e206e3b4002a036b68000432d870002a0bf25c002a5a57780020197ee800229b6f9400144108cc001e53e2a00052a375140014080163300413c803c05f53c001e076de0002802cb5000a808000e56bbf80805614a0ec000a0800125143940804e080193300dfa48012071700000870b650002206b3ac003c5ab85c0042080013d13f7d08018230880007804c35000420805077000bc480e0080e027006dcc8120080013300f9748034020574009e0287f8001827ea08007c0801807033fc0800c08001fd080038b025a59002a08001b72457cc80127475700030a53d50002408964450000a881140800fad00366084460a44f4002208035ef0720f080720800f4d001aac802a089843d00004880060800cc705ab7c8008b0038400cc,
  0x801ce1000e98801280aaf4002a080016701fa00811808049b500567085ee13e45c011608009d90883d880520805e8b00a914803004ee94000808f4f99000044805227fc90000808123eb000400800602181400123e43700048082f76d0004c08064080064900c2b88006080015b08001bb03ad7d004a0603c80004082761d0002708024081bcf50004088006080092500201c803e07f90000060344b400101544f40054aa32d401760801f670388c0809c064a4800100807f790019f887101d1a180024124e800052080cb710071ac800c27726c00a2030180006e1f12b40004081a2c90000e480382c929c00060838e1b0003208064080004308000fb2ed8f9001808029a102959880560806d7f0055b480040807dcb00249c8026154598001608004ff08ec2c803c080059f18e69480320800a3d2f1320803a08022ed0021b480740800b47001f3c800a0802b55000db0801803c4800096,
  0x823a830008d08086084032d00023c802a186af00070875c10005a0800a97031cd480920802a890055b88018081c4bf001208806c080307d000550801e1da34400a20801efd000ad08030a8c7d000160297b400f208072070007c0800a0805aa902712c815e3e1e9001a209de0c00620893257000028802ac2ce24004ca41d8c03020806bef000568806408017270171f08078080009d0273c080600803ba5001980804e06da1c005610c37800be080f48b0016a4814001b9ec002a080098900c508801607e47400f2412438001e19543c00100dfd7c007a7333d8000a0418bc002414358c0036872c400008080018d294d7080280800bcf0023a0805c0801d390013588064594d20005a08001a306ffb4803c0dad0c0066080457d037bd88068082aa6f00005880ac080068580ebc0801e098184001208003d70ea5a0805c4491e80018,
  0x86b9930000608014080bfd500167880d208122400420800e57015a30812a4797fc015e080019100b08083ea080136d000cc480ae080245f0429b0802e08017772b4f4c805a4e24c0012608050fb0006fc80361637e800060800d814b1c8c800e1464e00060036160001008035dd02f280801e080108705a7ec8026080038f008d88805808002690af1b880022feb4c0082643a4000d20801ae300d95c80aa081a53d00036880e29218ac000e2272780102080075741be8c8126ba3ea800a60800115139b9c803ed50e50000a080503501b3cc802a080013700f018802608020e303dbec800c330dfc008808026c30d1754841408032ed03addc815c080080502067c8020087a92f0000d4800602c8a800760804643009e4c807208000fb8a2778809808030fb005df8806a08003d70039e480020800edb0306d0805208b77a900002480aa01b54800220806377007c44810e663288000e0f70340016,
  0x1625f00024804c9800789cba3800060a0384005a093387700002880ac03798000060801f9d004554801a0803b45038d40802408042230012e8801608002ab0059348014049f3c004608000e31928b8802a080092301c53c80080804c9900057480fc0803fad00380c8072c694d800ae05ab7401e001e7fc07140800d2b231a0c8064b4858c001e0800abd3154b0801208a21a500006c803e0830e69000130801e10fc9c003a08408830000c080264af95c00163af7580012bbe8c4000c08162d90017048006080002f1e7c808018080928d006a50800608004bd00e304802a1afc7000080e5be00010026f4000360804f850006e4801448be3c000408005c90027e4806c08001250745a480188480ac001a080089f00494880229e292c002607d608002e080103d030fcc803c0811c3f0003cc802a0800083080037705a0f1004808066f5000ba0800c0800b3f156f788054,
  0xbd45000261843cc000a0810321002fd080021c95d40048080684b0014a4800409fa44007408008dd005bfc80548231bc009c16ff3c0012124e080046080394101f08c801a0f7ac80024080033b020ba0812c08026ad017468867608744bb0000248024082993b0008dc80380802897004f4c803a080187d0355b0802a086c1cd00012c80180800c310287dc800619faa0006c471a6800660800301755d3c807a1a7de8010e02135c000604b9a000420804a0f0093f480dc5210f400180804193020ed4800e024c68004e2695e400a00800241027eac802c083ff550000c4800609fb78003070ea58005a080625f012e2c801e0800df3044c388004080269b021000800603030c01745d7d3402e8081400b0004a48006080027722f4708180322c5002f492fec800081ffd98004c09d320002c080010f98afb8800416c5c00038,
  0xeaccc001208000ad172008803e080271701e1f4808408004a9009c1c800c88fa74005a080045d414f9880ee08114bb00015c83f2080006b08002510a0019017a080e76b001aa480160833e93000318803e058954001e082e0430000d0800a3d5dbc004a080288102ae78802408002091b22a080c60c769c00125af9b0004074fb500012080dcd500051c8024080685d003144803e043a08015c0802d430322708004d7035800660945e4002408008e10dd004807a080015d03b480800c0416080054067c4000820a89cc00240805c4b02a38480f0aaecec071a67e960002608053f3002684800416caac00061a4f00002c080070906c3c880101a8e4800205a4b38013808000432133f8801ea7752c00040809bc500e88c801405776c001e080024b007af080184aa70000120801b23038d748018084981100005c80400800f2902403c803e080082110b0d08070,
  0x3ce410002808001d301e6c0804808017330446708018080154109e10080480800ceb007e9080260800dd50069c480360804c73006ed8800c08000bfd2e8a080220800f530344ac81144c6f8c001a0c8f000076082922100018c800e08006cd080218808a2f209c000c0801de1035bac8016d4106000ce0805d9500501480b20802d710028208186097c25700000c80241f6dac05a00827a6d0005f480081f1254001e08067bd000f40801c3e8758002008288af0000b8800c08593ff000070805e08001613583a4803e0abbf80018080128f010bb8807e1a69cc000c067f4c001208015f7088db08018132520003008030ef050b0080fc08001330149c8802e0800ce301773c80320802ff500c5f8805a08027a705bacc803c91d80400160805e4900117080080d67e0002808001e720a030800e0831f0d00007c801e080015d080024b03d3b90012b29ad4001016ac94010a080052f370520815a02ac240168,
  0x80cf9b0015a080040801021002fe8802a080001f553aac803e08109750000f8802e08002391b512480180491f400de0809ea1000300800e0800c0740d84c8118203544000c080036d2de9ac807201c24800440860f0007e1dd17c025004707c003c080015d01cc8c806802b2ac0064080bcb700048c81220223c000d81a25700016127e840056b264f8009a0c88ec00080fc72400225b1eb000180801da5019b008086071b94004208001e71f4e70808e04b564001808003f137dc048012b41200006c15439800180806f17009d988024080585d005370814044e670001c0805ebb000fa880981adc6800ca43836c00060cdea8005c080028d0077b080ae0816f0f0009d4861608056d5000318801e08019990041348006082a02f00012080544c4868009608025f70876e48116080094f22bbe0800c0825f6d00059880100800b8d0369d8802c,
  0x3d4dc004e080067f0063c0807a080074501048c803c08017b9001cfc802808058a302f88c802c080268f0f72ac80040802c2f00093c801875bb440012080042577aab080ae3352a40012080e92d000150800605e6a4000c6ecd3c004808068690003b4804e0800269010680801453d83800521f830c0026080003b0bb198837808007c900ef78820a080386f008c3c800a3da310000c080016f080019900a129000c7e84600060080014b0800281016261000c090a26900001880d401d7a0005e080023b01ef9c806608000291d28d8806c31c8c000542fd288008c080531d003c808010081f4ef001020817c08003df6163288006c68e8400400800119188c9480360802db3063b1080446987c801446368e0006404fdb8001867606800720800853003d8c802a080328d016770802c13e98800b40800511335bf082860800f311a8bcc8006080052903b9e880128c5a94008411c1b40086,
  0x814033000484802408007570c346c804e0822f870000e880fa0548c4005c544a1400a608008f92477a080260802a2f0008e4801e04554800066e30b4003066e764016008407930000fc81340eac44001c08566770001a4804a07f6280568c96768002a3019d4000208007f70e2250801c0805e2b0006188008084e82100014880245097800090026ba0002e080122b004884805a08b59000085321c0004c0803277001938800641c55c00068ef170002609ccf400520800755009f608044b9fe5803de081276d000f5c805e23fd60004208000f102721c80020821d91000118800a08001f70323ac801808004a900d71c8008080009d03ce6c80580812d5500012c81a6374e1802460801afb00625480900801ecb0044a48036046b10000a238adc007e080024b2a3360801ec6aefc002a6d47f0000225f61c0010117ec40048,
  0x8001f7012afc8046336210001e08002c50170ac805a08002870100e08012080014b10eaec805623bd500004873c180068080a6f7005ab8802424085000187b5500003474a8b80014080009515cb30804c196518005c080102104d7208210080163d00af0081ae134afc00020200e0001208073e700ff14809a0591a80008aaf5b800060800fa300167c802808001b701f704800290eb880064080038f0e9250806c08013f3000b2880742c011000600800a3d0075d08016b24a54002a08003053947d0804a0801223015b0c80c02c617c01e420d36c01d608021950009088022080175d005214804864b05400120583b000064e932400ccd3dd0c00f02cc40c00de08019450e23b0813e0802479001ee480540945c8100000c80140810c9f00056c804e531178001ca701900098263900000c09087800dc39baf0001a,
  0x21860002a97402c002e100006528c530806806eb6000247302f8002a01fed4037cafa0ac002c08193bd00074c800a080b6390004e0801e0803b9b003b648042080005307fc20806c08004bd003258803806fa48003c5649e0019c082827700007881d611c4ac00cc0805e1b00340480ea080050b0359f08004080051b09fc48804e1e648c000c08002e34fdba48024080025f080082700705d00726eb1b800260801655017e94804e08018eb00ddc080660dffac0030147574002208044ad03e9d0807e080229d02136c800208061e10036b0803c08034810056188054158230002841ade0006287e80400880800071032ff4803c08000590800133045145026608004eb2150d8802808011630013f880301966f8010808002a101c84880540269a0001a081fdf90005cc8042080397d000758803a0e7c5401c80846e5900009c829008002a101183c801e085c27f000028806608069490004548030,
  0x806d930037e0802a08013df001ca480080b2d8c000a0820cbd00049880382aed58000604c814011208004fd00d3f8803c080e09f0009f0801e08003cb01c2cc801a080006507d360807c1571e80042080051700c80480a8023e14007808069c500186c81740239f4013e080625f0009c08050292ba000600804a6b0024a080fa4ffe24017613aa800076024234007a01a4e0012a080092b6f34d481e2b4a3d8002e080a17d00b8bc80c0080238f00567c800e080071f01d1d0805a08004e101574c80360801ac901d8f0802a0df17400186231a4003a08137a1000138803e01dedc026a04e8a801547fa88000020802d3b0098fc802e0800025080003b0c53a1001808037a9013590804e08001bb00b01c80440801bd10365ec801e2ee5f000469cc2dc0066080085d00586880d20801c190054e48032532750000c080103f012518806404b3f0001e08003fd067e0c80da,
  0x9f00380250374148003022b9d8002a0800463004224802a01dbe000f00823fbf0000c0802c0813ed3000e9880a00809b9300442882e4080045501592080660800053167204801e0800035080006b40b02900040801025252b108042a8b2a400d47046b400ee080dc99000438804408527570000408016838254000e85e358006c570e60005a0800823001d5480be31c830044c288088000a0217ec00120800b03315f6080020804e670015dc801e08175eb0001a0801008000df07af4080381cc270002808000e9010980804208001e701818c801427847c003008018c1008464805a08070ab0002c0811e080149f000ffc8216081ad590000d88020c10958003456efb0004e05fd84009e08062ff0019b882f409640a700001082b808006ad00ed80809604a704003408181f70005ac80320d4d6800a808002871d076880287286e8002a080098f005a84804e08008cb008778800c,
  0x8090df00116c8030080095f00c77c837208012230db1a080e41df938006a08005c918c06c8006038fb800320816f130002bc8018024314000a71c13000144711b800061cd504003407a154005a08007cd01f980801211117400020805395009c28806a0308dc000e080544100a2e8802e2b1c4c005408248cf00009c80800817207001004804699c168015c21f4200360345060000c08034370028f8803603aefc004a08003b93a46d881f00800a6719486881b2080332f000d4c8016080148004408051250006d0802808013c30b7000802608ed14002a08b5235000020808a34547c0004080050b4cc5b480740802f5700ddcc808a025528000c1ba030009a0800805069444803803c884005808052430004a48014082f9930000d48048080522700049c808a08028c100b0f0802208002691006d4801e1176900032080198101b08c80a00800059080010104fa350152,
  0x8369650000888046028e6c00ce0800a93077a508024743cd800ae18160c00540309ec006a0f7e3000240283c800300800139016c68801a080069d00fc7c80180800c610028cc8058080003d0486fc800e08045530258b880a80802b9901caf881982079e800040531f0000808004e158198080288d9810024008329e3000510800c1830a8001e0800c8300ddf4802a0803feb02f11880a20ccfb4032a080179b0023d0818c1cd388006c086b483000180802c10b8680010080002b0d14d880aa08008bf0195a4802402a2d400300806187002dac80521d6bc800060800713004434802608002b300abb080660f24a400180816ba10020cc80600800b3f0017848012099518d0000108040171f30001a080061f098f148084080003b0991248066794eb8002408087f7008ce0805e082a96b00015c811002b75c0382080b59900018080ce0c5c54008208007c906bd60803e,
  0x8003f56eb3f48006080340f009a10800a0800ac10be6a4804a3113d8004e0c2cec00e4084b7070000dc80cc0e3fa4000a1d6ef8007e277b6c004e1a9e80006008019970051c0808a080094f00d0bc81a6785ce006186d94500022080c3650001ec8020087a46700008c80183e27e4001c2cd63c001e09b92f5000018800c0842f6b000210800e08639b900022480220800755007b308012080871700551480360800455017100800e09087400160801ac9000ca8805a0800d3d0b4d5c81160804705008f1880280807c7300088880060800ceb0056c4800608013d9002850803c3c64c80018083ef450003188086167b4c001608069f7002df080120800c6d0368c480143e7fdc00961245c80016080576d003cb4803c0801a35006d7480087b3f940072080006d0cba8080460801df500900c80c0082d563000534825e0f8c28003c08000bf08002b301a0410294080015d08002090e82d902122a4f0400de,
  0x800a39004aa8801e0801df900092c8070803dfc002c022bbc000a58b3c0001e08005d132868c80060a8d3800501f75b8005e08115090040448042080187f000be88044043ed0008e06378c0018188694063208298d500016080360d47ac000608050ef01ed18800608002bd591f8c803aa114f8006842659801ea8624f400e4080003d0800455066a45003c0809715009a7480620be7c000100aa5e00026081b211000ca4803aafc9e000080a1bf0004c08012b900c888800808003130057c880240801ec50026608066082d0fb00049c80ae0802fed01d9388018080041b003c08804c0815c95001230813e080041900f324821881531402526f9860013608abffb00006c80c80808dad0001c480b2063240002011cc000016080277302a2948032087936d0000b08028082b87d000120800e0800757c1d3fc800a080010d080020900e8b100682623a0006a01a2ec0038,
  0x8012af1b0774804a0807825004de080a60d005c005c02c714005208178df0000d880c2080067900f0948018061da4005a031cf002800801cf3000e7081320800a39001e0c811a27d2d8028e03c60c00c6080007f8b7cd080b608020e3017e3c80720802e97000e0080363df42c004e94a40800540cedd0000a08011c533f96c8074080ec1b0049fc800a0e4fc0004457afe800180378280082080004f0341c4808037b6bc006c03f6bc000408082850008f4808c7df42c002e03819000500803167001d9080360800281007d74808a08006b90136f0804e080501d00491c80040d449c02c4084096f0003fc844c06ef8c001c5efdc40048080046301467c80140806a69000334800c0d90b400060566c800c408017cb002d3080065b6d6400320a2440003403853800320800fa31255648012080247d00b090800a0830e9f0001a4807a,
  0x80074500d99880260800cc7001ff4811208027ef000978812c0807beb0154808128bbb61000960657ac006408004ff047a548066489150003808006234fbe008004024cd80030200000557efb88036086ba97000054800601ed200062c7076c00fa526ba800140b41c0001004d8e00008d6b77000e4ae4e58001801a318010e0805b6700054480240800fb30d32ac807603f438002a0827877000474805ad983c00144080867500037880ea2e87440264084e7c0054080fbc5002154800e08009052af8d8805408ef1130000108042080b8190008b481120800c6d010488814c111b500030080392f0553308264080016fbb8ff88064080002f08001b7056a01003c0806343019b488008b07d88001e30733c003c93a4ec009603acd8002e080cd57006ce4801408003550064e480460803cc70139f88006080c34f00060c800808069bb00449c8012080023b6e8ef8800a,
  0x856384002a093762d000028802a08017e90bff0c801e07e508001c214cb0003e0805fb3028d3c803c01b2bc0088081546f00015c80321188f80004080009d08000f102c341004e080028d00e6dc808609d16a70000088030173128008e08000c79e039481e6080028100a9b0817c0800e711a6e1880403915180008080078d01aeb880300807f3900c4b8803c2a8050001602eecc002a25ffb0001a0bf0cc00c0080e0f300010c82d6a76710027c080139d0014188004b7b0d000240800e4b00ac98805005f82800546c718000101b41a000120a82ac002608002770106d08070080397d0764708024c92838002010f3880034080110b0d7760803cd6db68003808019810519e882b2080006146ced480182c57bc00a80d825c000408073f300579c80185858640096080024b08003d700fcf1001808009eb63f540801e02e6d40008080954b00233c8016,
  0x6107400420826437000258802a2ef6ec0020086aec7000034801822a924000408003df0497c480303816fc001208b4b8000208002cf010004c07c9a793400080749bc00469d662000149a7a58014208010f100849c803608001512b462880060800a81005bbc804e0b15a000e6080051b3505f4810223933000d008002574a4d5080540321d800ce82ca740016024180041a080010d00fb04806c080402b007ac4804808001a50e9a8480800807b190018d4800c1aaacc001218417800240828e000180281b0000c08001bb1ffec8805208006a300426c801a2f02c0000c68c4c800ac555b70003c03e83800bc1203e0001208035ef0450dc800a08077e1007248806822dde80136118eb400ec0adce40022081be1500027080560cca39900000481b018b4c402d439d2240006100004908000710c0b710062,
  0x800b292af19881860800edb00b4b481921f8d6800f6c186540014080030108003130184f50046080002f5924e8801a7ec93400789644cc01f047d9fc0110080153700502480640718ec0008080545f0189d4805801ac64027209faabb00000880128a2b34002a25cd50002408005cf02faf88078030188003082e9c800a208000972b2154808a184d600046455ebc000c29d7a4001e080024b0cd500804808003d102757080061136940032042a000010080314b02b860809006684000140800265b6a2c88018080059900399880ca0800ac118093c80560800761103da882521549fc0342023300005e03dc2c00c608008db0e41388018080008b0800133035da90030080078b01ff08801a0db0ac00180a4384001c0f2814001e01db500066080022d008ab480120801fe10009608030100000bae1e0080240386b8009008021c70133c88006,
  0x2d8fc000cd0213400243002fc004008015bb0019ec8080080142f26f05c801e90448000a20525640058080041ba28eec819801b9b400180802f7501e00c8006cd9aa000141e5008002a0800d8d01facc803a12f99000fe080064108d97480be0673380008095b2800360cb3031000004804e08062270004a081fc080074b03937880c809098c7000028804008212330001c88206050e54019c0800d1304b8dc805a080048100f7e0800830deb000480801b59041e00829a08088a50038548004bbf89c003803b2040016080b4e5000198804e2002740012080052901f038804242306c00b47201a4001e08008dd68f7c080080411b0004608000d30eb0a4805608347cb000338800a2d159c000e080058100e4b880ee4ac9dc00bc08008698929c480c0080040900cae48064080166900657c801208040210003d880360814e6700087c80560758300124,
  0x800be1006f3c80360afda000c843c5d0007c08002590287b880e41003b000144a783800ee080253d001104816408029ed000cec807c080109304a6c481680800641075d44803c0372fc008c05a91c005a1199d800240806ebd0004d080dc448ed801500800dfd00322880da080669b004f048018080028701dcfc80300807b350009ec800a0803ae500780080aa081bbb700026c810808600c500004c801c08047830008948048ca3ca400440804879000724800a0806a870003d882006a27d8006a080d27900290480544c2ec40006082c41d0000f08032932ac4003a091dceb000018800202dd34002808002c51a0bbc806202d040008808001a3085fb080d808000b502490081562a593400088c9524000c080112d075e5c81e0080373f000d1c838e08031db000d5080120b37540030219b4c000c080c29f0001a4800e080298f06c6e8801e02c89c00580219540008,
  0x23de4000225b368003c080071f003e3081302b0b3002880cb4c0005a0800c6100264c80b608011c5054b2080ccc2fdc800a21863ac0022686b800044037eb8000a0809c9700e16c8042080881f00e3a08078129c30007a08008a5049ffc80a80218b40004080aee30009cc803e058c18004c0802d4d00e01080360801dd7005e2c80445ca07400fc0803ca700d4d4824c08013190c91ac828c080832100498c80180801625004b9c805c22603c0004080024138277c804243e900002a062d6c00060c38a0002406a5480090819b5800540814917000930823008015d7002d10806604c55c00960800e0954e34880a61901f400bc080139d2d815c8034080f1a50060cc808c0bd1dc001e0800b472c1fc88082139a3400120801039017a9082221b63e4014608027190008c0801812e050002e3df0a400147d954c0040,
  0x8a03010000a48070c2b80c00121266a8003652956c000c0c4f74007234f4d000200803a67039ad0807808000b301d1a0808208140db00047480b40f945c0348174bac03b001a2c4001225be6000100806a6901b6008038080653f00d550804c08018711910b8803608c2b8b00006c80180800d0f009c9c815e0692e000720803745000efc80fa08006df09c7f880320800577045fa4808a0804d510045b08028080004308002ef222901002a0283ec0002080023900a2988006d57474003c0800745083374805e089282500004880540405c0003c0800871006078805a080027702d53481460801381036f58826208014e300192c82a608031270057188038059468001e84942400ca15d6c800d45ff51000340804b13006fd88008085e3730000b880780bcac8015608000e308001c91cd1c50006050230001808065930088c080580f2af0009c0214980078094a9c5000018801e,
  0x3b4930006c080015112b38880180800c1100127880660ffa440018080035f20e7c4803608000615b5f6080b6082e54700052480101d71bc007a0800049080078b04d6e1017a08006490512fc814808652fd0000e4807a94dd88005e326dfc003c0800b5d9b4414802c08343c10000f4808e87ce40000c01b5e8003229d35c001202fda0003c08006853c3db8801c080125300f3f080060809241000dec80aed2f2e8005c0801c190032f0827015ddf002ec17b48800120801d3902673c802608031d5000aa880160802c8100792c80803a2f5c00245199a4004c0536c4008c2a1c3c035408004c7055e7c8016080042d1a9c7080240b9028006808001fd080045d0114990022026e2c0096025488000c08018c10091508066080db11003fe4801a033df000420f62bc01984f382c008a8ed2a8002aa7115400120800ddb008e3080520800e750061d48038,
  0x630c80024080fa9d002bc0805e08036af000e04803808008bd1eefec8046080059f2b73e8804e095121100000c80060bd5a000501dd5c0002219e5ac002008591c000a0838f3f000078805c0803055000790805840efc000c808005510050f080f0081222f00037082dc080bb61000e0884da01f27c004e0801693000d18800a3ef154001a081d5eb0001008016080098900209480140800265050e9c808edd235000444085a8003408001910b59e08020080eae50004a0803a080055162f184800c0804fbb002ab4801808022e110569c803c081ba51000eac800608000e30d5060806812a4f00070080033508005ab00d6b1009008001e701bb108006080667d002ae480b40223bc00da0805aef001468800a080861700063c810a08001f708d50080a628aa3c002a104ca0005c0ea518042c04ba10001e08000fb0b620c802803ba0c0122033280001208020fb02146c8012080350902fe488034,
  0x801021329a8c803408029d5002d548170045ba40082077eb00002095e70b00002c801c5029bc00b49d3bb40020080040724f65c82b20800f590e72a8824008e251f00002880820827dab0000b4802a8ecad0006c01cf98004e100009502e68c800208000c508c2588034080206300d2908048bc190000720813d2d00014480fe080595d000860805a1b3ca4015a080008908000ef049ed9003c01e240002c04af78006008119390015c880420347cc00a00f8f7c004e080d8f5000138806052e0d800247014c0003c0801949001c68804e0801ba7035eec80501dfa9400a2080075514616886042ba94000560803aeb00265c8004080022d22bb1c801a4f305800220ec40c0012080035b28f830806601dfdc003808003f1006d24803489cdb4001e08032cb0027f0808c08004c108006f70061e9003a08011830015cc8048080044f03387c808c53cd04002408000a308002ef0cf76d0006,
  0x8011c306f874801208001a3080023b01c1e10010080103d0105008060080074f0030c0800208317170001c4804e08015290087a080280805a130002d0800e08214ed00011c80540806a2b007c6c8070ca847400200803c1f003f6480884ec72c005602e3d0003c08003a100887881a208013d90013148008ae1b04001208005cf0f19c08054081484f0002688012dcdf5c000c9f29d4004e088a4b5000140820a0803be305fdc4800c0b62e4001001b60c00720800b3f0024f080120800fa3007af480086ef53c00b8457a1c00740a188f3000014800408002f9246edc803c080019900ed3c806001cfd40170095b94044e2e588801043bdbc000ea080156721db8c800409fa7af00000c805476ef5400080800d010fc134802a093655900003880580800115012318804e08034ff00105c801e08003df0a9110808c769c78002a0817bbd00143c802808016ed00738c802a08000b309684080060ace3c002c,
  0x80004fa787d08048080079f034ce0807e0800cf7010fd4804808277e10006548008746524008808003d721372c808669df7800840371e001021a0a1c014e08004690039c0801208003c702e82481740800a671e804c838004507c00a208001b100c490803608015c508f45c802214e8c0000608001250800329033b7d007e08005cf00601880200399f8001608136c90017f4806e080172714e3f0803610516400d60882bfb0000a882360781ac00160800071149c40800e19d71c0004080002508000830eb075007e049320007e04d4cc000c02b794002008917f500009480365ddca0002808295ff0002708074385fa8005866af98008c42aa6000660395fc003008023b1006424820a08003f5008620800a04a55c01e608001a5b0f040800c080002b08000590817c9006c087c84f0000f080da38f6cc00461cd9d0002a0850d4044a0ca12800a44208e0004e,
  0x63c18004e59589c00062a15300030080139f0095d0803c07d6e800f6089a09d0000cc802c0860fc00580c34ec00320b59a0003a1354ec000218459803107b4f98022e193a0400ba0821e930006d881263c62c4004e4f40700008071f000042da54ec0060b98c64003609ae74b000010801e080027700703480b42057b400a87bb06c003004b35c00120dfdc80054032530005808025e1004380807238d234000808032b700c6c4808a0493b80040080106908b968809c0bcac000f00800af302ca6080e008012b90479e080d022938000bc023e88027608010af2dad0c83180fd7840012080042508126880164fa37c007e0800c070035a080140836c80034080050300f2d08020056c90003a081436f001374800e080002f1618c0805802d8100006acd0f4002a,
  0x8019930159008090080009702fa60804256052c001205c17800020326cc00a00803a130227f480844400c402f604b50000ee0855aa1000114818008009f541e26c82cc080619d00764c8006085eb4900008080126a2cd4000a111c18000c080026b9601b080060a30d400aa0800ce58d53b0805e08001f70c7f8c801e080134f081018801a08000bf11713c80a008a057100003c8096023d48002c0805045001d208036080443f0003ec807e0800053068ba880b80ff73800a4035ec00070581760020c0be10800ba9e9a04041a07ace000460800257055fec804e02ea88000808091f9000c5880160801d630041348014811bbc001c080006d02b1c480360216f0004e3cbd3c005c34787c00c6d8277000c63398fc00c0553b34004808009073c99dc80221721700054052ae8004e0800065080013979872d000e08000f1abe0b0804c,
  0x5b20800120803ebd007bac8034080e08f00597c80d808010a3059154802a027498007808000e5092fb88134081c98d00139080222118b4002a08050030003a8802408000b308003d704fa11002aa837ec002408003e51938fc8014a53664000602b9a000d208011ef01904c804008003f516617c800c080472f0008ac8242080108505756082860801efd00534c803896f8d4001e0800b1b025eb88036cc56bc006a089148001808008711466288006041c9400440e4e9c004638da98002a08000df6f94748014080e29d007904801c547cec004208007ed6a8ea08054080a70f00a128805c08000fb080011b024f41003c0868c9b0000c8803c08000430ba590803c08023bf01f6a880960802d1f002a1c803c19909c00460802c0f000bb88014026c00003a051bac005c080b04b000f64800a08007730a35c0803c0c95b8004403f040005462c368002408047bf005d1080de0377e4000a,
  0x8047e100fb0c8078080207d0b815480ca080085d2f07d881748764e004760800b8d00158c8006080c3710004d88016bffb8c00120888d8002a2309040002080015b01640080600e9fc000220801ac9000f54809e080001f1306408034080e81900253881ac192a00004208467c000c08020e701c00c801e28e448003002c368000c0800853002ad0801c048a98002a0802dd30029f4803e3be508003020d5c8007808015d70020f88160085f4f700004881160a0e8f5000014804e1e31700034080006702a0a8805408000d3d89540805008016eb0205a0818408009890b8ed882b8081d4790000d880c0080075704f218803e1b2cbc001c0ddbbc00020800c0b0040d08058080012513c2c080fc0812dbb002e3880c80415d8009c0a2b00007208000710a631c80fa08c51f1000018827203501400220801b4f04b90080080cf17000780800de7012200800a430d64007a,
  0x8009496b608480e8080020b04d55c83de0836c6b00004881fa0831e1700046c80060838ad90002988024080c8ed00145080163e46540014062dec007e08ab80003c0ae5a8002808508490000a8800c070260003c602fe8004a01af1400220460b000326109dc00180805a3b00929c81b608006a34fbcd080d2086be1f0001048040124ca400540808e6300078c801a03b5900028095400006807a1b0002e9a685401e007ab1403485d21fc008c080c59500749c8010080371b000744801e0804a6b000690800e3faf5400100801e4f009f9c803207201001840818ffd0001c880cc93405000500800a9313db90801c0800b890046c8801e0800be1465ce4800e02cb6000ba08b7a4000c06b5f4007608005b301ab0880500800503002dc8800438988000080800f25003790801e0acf24004801d464009409f266700000c8038,
  0x8007570eb85c800408222a70000fc80548c9514006831cab400fa080179b25ae80820008002bd008c808268080052f278fd081b60804ac50003e481220802b4b001a00806408003472d6d68804a11fd7c01a20831a4b0001e0800e0640ac009c0806c190003ac806411e3ec000c03b79c00020802b8d042c5880580800a61002cb88056028c24005a028e580028081395100028880429fe0dc002c09cbbe900001c801e080ef95005dd081260800b513971fc835e08000d307f0988018080178d276f4881140800e1d004230800e0808951000c4c808e1f3038017a080745d0004d481560801619008ef880300800d030e8f6880740859b430001d08012126874001601bf6000aa085cd8b00014c80223286f8006e09b524000a1bab78005c023d2000660815e35001a3c803a0466e000120806b57000e64802006e4c4001808123650028fc807e0804555019ff080180800737009d60807e,
  0x80538100413c80ee0808a49003000802a0800d8b169a04802c081be1100028480ae0801145001448801691026c006608017e11fad008026080215f0e10148012080016f033050807e08001fd0119848030080063d12c5bc81fe08004cf0297b882620802ccb00110481e60808687008aa8813a0810751001cdc812a0718e000c808000b541cf3080520802635097a1c803008051a3000f3c8008081e2bf00013c80340821b090001a4802608056170034788084c38480005e0cbe740012080824300216080b0081dc000160805deb003444802c0803c6b0054448004080010108002330240250020080094d05279c803c080580f021bec800c08073f3014fbc84da080483d008bf08028080014b00c2a0809e04abcc00ee2a69a802066f6a0c0022081082f0027788044080a175000410803408003b900c4388012080042d004ac4808c08013df064e748022080009501e138802c0bee700048080005308000899728e1403a080390101788c800217261800480801bf70076d88012,
  0x7612400300c16e4007e0802d4d085b2080b20800c3108571c800c080010d1b7d7c80fe0e6af8003c068ad00042c805fc005408009590159bc80101ed77c001a083753d000230802a1210b400105e0194007804beac00140829f7100019c8018080011908003b300cc2d000c08054e9007174800404a61c005adbeee0000c37fed8000e026ecc00227f80a8002a0801a8904bb04802608070ed00027880cc0800095033b50805257651c0072080059f0050b881280802f09000538800a08004430160d4803608031ed029a4880320802867000854803408007c30b69f4802c18ab7c00fa0800e9b051b40809c02d25805e80586c800f0079f980044142df0001e01d68c007c080a45700062480260804c07000c708012080178d079dec80780ef1dc002a08010f10144c8806a08042c5002f0480140803bd70007ac80220803e8703a0c8800206efcc0024,
  0x619e900044249cf80016080220f0021b4800c080004308000e58444ad000608637bb00007880480802f83001ff880427663ec002c080ceed0002ec801e09c134d00001080700821a79000b708054081d8a9001368802c08000fb080019104a3f100340d2b88003801a42800be1fcd7c008c08032f9000eec80be0806b9f003a98826408003a903bb8085580802969002850813808003d167a82080060800d8500158480245dbc1c001a0824eef000cf8801eaad50c002a034138001e33832c000c2d29b4002208079d5003150800e081157f0005448006a84768008e08001af02a594800e08014451067908004269e980006de0d44013e08014b12468408038080034701c870802401f2f8003c081a22d000c50801805cce00048080032b00cad08016080045500351c8092080af0900358080100b052000ce08003b93ad7ac80dc338664057205b16800640801ca50a3aa0808c08306f70003c88006,
  0x82f90b000074822e080cabb0019d081180806ac90002a08188026bf0001c0800313105b88809e096849f000014803403dca4001a080a29500040080468f985c005c0803b8101b56c8040083ae400e4019f2c0008080ca090012d480285bfc5c00680824bfb00007c80640800f1700105c80d208001eb00a5a880248a10b000bc01dfc802820809053004dbc80ac0cb8ec01be08434dd000040801008030790049e080380800133090290801208001671379fc80180800bc3093c1480060823af10005308022c85e3c00308192dc002a03a848005a035f940044062e1c008a085610b00023883f416fda0006c03b7a8005c0804b0d000b908016026154006208004cf01ee608022080e25b00015c842207fdf8003a0800dfd002d3c804422be44000cafd87c001c02c0dc003c3f0b04005c04f5ec00c008039830021048030080127901b6348016,
  0x800e8700567c814443f4dc0206080751f01c3f0804808fa4002b0c266a00014281b88003a104154004801ca6400de7b5e380182080585d022114808a089e60001008019ed04d64080120800dc9008cf480ba08000c78a8328800208006490056cc809607c858000c2b0d60001c8cf988002001d378003c0d1e90002a08003e509dec4807601ebd000240800e35114828802c08180af0000d080069cca7c03b2080002b0c3ae0815c08002f9210dc8813e08000610800071030e95001888470c0056077fb0003c0801085023fc8802a47446c002a080003d08003130c563100ba275614005408004cf006eec809a08001c103252080386c5350007e09cb839000014801214f8300066178e640004080f0d9000ef4800e0800a8506dd6081180807e350014d08032080dbaf00025c80280feb2c004808000e5094aac817c0800ed52a2e0c807c0802f290a4dfc80c8,
  0x8001c1057a5080380800443005fe0802208016f701f94480246f584400023dbdf0002a08dea2d00002c8024080078d0d40148006961fa80072080233302dd94804808001bb02df148012d0a810000c2b89c8005e08004a300b8148050088285900003481e45520b400de110c880018718d280014b124400042077ccc000a08002f5259ba880540800035dab080818e0808cab0001fc85c808049ab022af48014028a9c00103375b4006e08203d10000b0802a6c8644001e08001cd00a8208054080014b08002f903c8a900407ce3d80042080d2a70009cc8018080391d0009e4800c082477b00128480680800125080043f0176fd005401c064003c080118d018d2480100810645000414800809c9c400a00805a11000cb480445eb49c002a08036e3027910804208009ef6116cc80b80808ebd001c14800830ebac002a0800f3100567880300802363000b188094133b90005a0b1b9400fc,
  0x815c8f00052c801e4fc69000421b7dbc001e0800e35003610800a0808dcb00021c8078080ebed001644811008020ff0b7ed4834e1bfd10003641140c001c08000df6999fc800805a47c005a058ce800100811ed9001cc8802c4e3190001608004190043448048942dec0044080010d012d54802a080288106c1a8801c08007c9c0b8e080360803761007a7c800602d8e800c608061c900ecdc83029cdf18000a4ee99400021bd780001c080142f015198801ad51774000a652b00007211289c00060804eb5005f1080600800755008bb080261ad12401060830dd9000168814a080183723d354804e080098900400880b4b71860001808016390026d0802611ab5c001e080003d337778800c080c179003730806608178bb0000a4800a08040df0005708038a6e8c0003c08004a302e298802ad0754c0628080472304cd7c80846b727c000e6598000058,
  0x8005ab007524800215dde0001808003b31c1ed0807808024050aeb80806613b42400480806d4f00fbb4807008637c00360806e7b000ee8802c080467900068080300828379000aa08040092b2000600801807004920807a13adf4000608f4aa70000208016080009d0cd53c803e453ab801e01fac3802500567a8004e08040bd001d34801210dcb800180802f4501b318805a083863900006c801208004bdc7d2508074047848007076ad180048086eafb0001988026081853b001cac808e3232b002181e7e20016c080a7590097f880604f8d0801226966040006080028d005b58801808001b1a087e88006b6a19c007e083b46500050080a0180000b7290c0801e0e9e44000e08043250092c880467453a4006c08002c5009c9c802a08004e103645080741e6c9800721012f4000a36f930044c0805cc90298a8804608007eb1babb48006081239d001fe0804a,
  0x807ced00074880960803e050008e48312b22fb80118993618002603119c002a080d68700047880100800d2d003048800e1eee3c00100821ab50001a480666798c000240800c2f20d9188006082313d0002dc800850e19c003c13459c002e963f180212b6ad0c046c080963b00a3d4800c8fa204003e080392f050f08802e080032b080079d0051550078085061b00003c80d208003b3019938808c03449000400a5810000e0800251016114802a01a900004eae328c00060800b470034d880e408013370046108024aea118001e11ba8c001608005651f3ce0800e08005f304a23c801c2e241400da0801e6d003598809a6d3e6c0068080110500815c80f4847dc40174080091d00345c808602d36800ca08085fd004bb4805c13837c0124243bf4001a2479d0003425279802461ead0401dc080204701421c80340228fc003c,
  0x3d9f58002a08be9870000648028080094f00cc2480180800ddb039234800608002e300aed880863b7a9c00180f5b2400340c33fc00126d2d80003608000e9080011551a14d001408006550bca4c80064c8be000160800481342984805470743c00380260d4023e04ffe001683b499000120287ac01b6080010f017ac080b60805d79002a648334056ed40002090cf80078023b28001803936800060813129000cf4805834c584001a081458d001e5880280800cf7003468800c0800017a992f08030080273706a9b0805a08001f300d68c80320807d1b000368802a0808b0d0001cc80f408055b70047c480560816d33001c70831608158c3000a8c80680553dc00460800427a0ca88800e0800af306199480240800b230046e4802ea20288002c23e810003c19c9e800be084ba130000e4801e08005d10a5cc0802c8ade9800700551b8002a021e640056,
  0x80217d10d35880a8080334700085880242dde0000e41abd58012c0d1ee001340800af10079b88016080094d00636c809c34965c00ba080146f011820820676856c022c0a60d0d00000c80380800f673337b4807c10b0840002080006b080031d02b75100a2081cde70001248006083fc31000580807808016d90111b08024095888007606123c00802fd8fc00041333ec00ba08019ab151da08078080002b05aa50800c04096800440800653039cb0802a0aadec002e08000a30c8520802008028d5017f20800a5016e401340804c1b03599c803c080051b0207d4801808032e9006c2c837208018ad001148802e24974400140800269014744805a08338690000a08004d06578007e080a29b000384801408076c30006f48016274c68001408445cd0002608010080025f036780802c0860fcb00015881980805dad0030e8838e022ac400180804919001164806037cb0c004a0810d230001488018,
  0x805f09029c6486680806571000374805208018df00a8a8801e0800c2f275ab4801a09b1b8002208013af0a758c803c6ed8dc003004b1bc000caad03c00600800a57080dcc80080866f970000d48006cfe2d8009415da4000fc3de49800380800277025f58801c08009c70043e080181401300026485e5400041f080c004201b198001e08166990001a48030080c5a7002bbc8050c339d400a21e2fa800be0801f9d000d5c8002080d43b00536880060802b97035f248048784b1400d60800841075db081640800511059858812a01c47c000208001a5033950821c080136700138884da694b1c0016019f68000e459d3c000a0800df3001548802a067854004e0854eef00028880320beb6400220b83b00030c8d390000208051970078ac8028038724000208041150021b8803a2d54cc00380b87440042080134f073490804c,
  0xcd984c0006080a3c7000aa0801e080065502f684800c07a984007e2cf090001e05b8dc001e1980f800360807f4b00667c801e26aa9000120806ebd00026c8012061228041e0803a6d0023c4820601d4200426096b3c00060800e3b2586e8800a0934440018038244001208002d7012de08012081bf23000174801e089a00008436d2d800020800397024c1c802a0800ef94c4ae08018085510001611a33c0032080194508f2a0809a1a6e74006808140930003a480a2080036d0800755006ab9005814f6e8000c080269f0006908048b47ec000264787a400363c03280040cc3ca8002a1da54c01400815cf1000ab4821608001af00b58880ae05f0d4000436bf34003c0291b40006080c22f005ee0803c0803ec500049880200802f27044f48800a080049386cb448012080411101b090805c0abba800540801c8d1af510803a,
  0x17b80000241d8788004408009890025f080b8942fc0018808215f5000890834608011050023948170108ed4003c2f4eb401f21d439800b40823d0d00008080a22340c4003408000ef01077c8042097fb0003c1a2a5800740801d7d0029f0804c08026290255a8803c2c0a600050080103d001040800408160f70015a880423945cc00120802ba5010a70801408002834746e880820815e0b00096c802c1a19bc002826e764001208002bdb65a588002d8053c003c089a2c0016080b893008f1080120800581025f8c806c0802b3f04608c83ae0800ddb006138811408000890b65b080847d5a280020535a3801000801f0f002e9883a808008f500316880080804a8900033880a8097ed6b0000288004081bcb3000210802405a7f8003e08062d50035bc804802a67c0004085fd790002ac801e04d44800240800bfb001350802c08000430635a880040252f00002,
  0x1bfe3c00721a425001ce69af9c007208149cf001730801e080c3c700088c81a808068d101a9ac80420801aa70e9e2080743a24b800240802ce9036d30801c01f4b8005a031464009608006112783b881d607e70401ba0800101080010d039559006c080229d0b4f6080720801c27115fd480084f61cc0120080460300ef0c809a0e9f28007808ede8002008006cd005d5880c4080005908000ad4cd88100c6080071faec15c8002387bb0000c50673800160801993072474801a053db8000408000e908004c1036e11000e081f21300055c80de08001250800199168849004808003d7140828811808005b3022008806623b9a4006ecb54b00496100016f13fb2481500409ec00129939c0000c080031d05b128800808032a700d508803a08002691668548044049a540006903c50004e12cb0c001e0874b800248283100034080062f0068888036080387100098480ec8a13940022,
  0x80128f236a18805a084dfc90000b4802028e96400120800ffd03115080d20800e3b083e6481560644e002926744cc00140800de54759b48048179174000a3b53500020080824f01037080100b6670001e0f25bc0032080002537c7b080a00800cf700393081f43ac8e80198c715180004088a1000260800bcf2f470c801e0808df70002f880480a65cdb00000880940d8f90008404a2c8002a6ee4f4001808035c3000f24802c0ea494016647fd60002a08013ff01b89480020815bb1000508800a08002e701fc8c8038b298dc002201cc80001e414624001e081e34700031880740806f7d0111208094081c8370001088230080191b002f3880360861cd500003480105c04b40036194460001e09f9e8f00000c808a8cd570002a08002f90659ac803c0802e2d0808748042c88500016208006cd0062048026086463d00005080462bac640008,
  0x4bbb00004212bc8000e03c72400060800301063280801608d8a6700003c803c0a14b400180bb014002413a574005c080565d017d4c8078080020b00743c80340803cbf0104c482840800e7d01b884801808001bb080022d02a575001208003cb031808800a08002bd0e2d4c802a0624f0004435f638001608056890221948026080fb3f00023080a0080373f018ab082a80800d694da800826408004b14558188042080a26b0005bc801608001af032a7880f0080102105f1188072094f17f000024813408055070002d480300806fd30005b4800a0800151061c38804408035990005208018080d7110004d0801c06baa800722407a4003808002e701c69c809a080078b035c10811608069e5000f3480460801867004398809e0800f3102743480460eaab000c00802eb70057f080de08002a501ac7c800e080a0df002498825c0800f0d055ce080b60298ac011801e54c003c080a65100027c8018080046908dc5480140803bd103341c8016,
  0x9e0e9300001880441e4100013608025cd03366c82ca08002d70855008038080038f00f4108054080082100323880123acabc0034080010733621c807e0800a8b898aa080660811f2d0034a48008080122b033f7c8016bb72080014080006704e410805a60fca4001608030e50006f080300800d03024cf0804808079b100b760803208237f7000434805e08001f7072540812e0897489000064801c08053830197c483920b43c8002a08053f5000a9c801c08009eb0ad8ec801aceb34800048ee3c0004e08246130000b480860a727800220223140302082951b0000b0808208008bd0e6b1480ba0800d1f1bee9880b008255790000c880480804a8f02e1d8800a09672c9000024801e0802335000a3880200806dc300d748803c08098830001a0804c123e28008c080144d0570d080468bbd5c0002457f6000c0086ff2500002080c6afda1c02f808ade8b000084836e080b40d008b88804e0802a5f0a037c803608866d10000408048,
  0x3dd6000040fd998000601b684004e0800779011cd0800c08020651599d8803249285c00be345be800b40800e6b031dd0823c0826dc1000928812c0801a87003d0082920844d010004748018080049323583c808008008290152bc802a0800f47122138800a0490bc00080801a891fa65c800a0803229027de08038080158300c55080420806e93000c34801c08000e901722c81340809af7000adc8004080003d0a0ecc80740804efb0016e48046c7d490003208004630208dc80a8265b2c00b838c8ec00380b560c0048023654002808001b7089ea4801420b00c0036080071301d0c8804602312400424288f80084a77f3000da08006411842dc811808000353ef3dc8116026ea001620800acf001f8481de0800167032fa0803609516c00720488d000060803bb90011ac8008153fa4002408001a501404480607a7e2c00180e7724007008000f120574c802a,
  0x48bfc4003e0801e2f0a16988006080262700f5b4803c08dbe400a808000c70545cc8114257d1400eebc08b00002080061700310c829a08874801c0080028103bfb8806015532800440804369000710800a080028301f59c8024080346d014e44803608001af081d98800c08014750ca590802601f13c001203d3600018080107b087e508028041d60004a0260e4000c1ba0e400767d46d800240800551022a4080120802fc300395481dc04be44014a080127d00283080220811e150014c480480c42cc05120800d2b173348800c0801319001c40803c1366a800280800265022bd880740808f53001db0800a080019110a7fc80269bb7f00006080062b02e7248060081363f002e7c801c04a81400ce098ec2900001080a008001df0800427015c910012080af57001f44804402301400de0808fab006da88010080467900040882360d51ac0004081281500342c8048080008b05be3c8032,
  0x8002410800427006af902a227c2b400e20803ba5007290810a0804e5f00366480c408002e740bb7c8120092b0b700000c8002080064706d3d080522d720c001a380cf8006a08067ab001f74802647699800d278317c00ba01af80007008024cb0f32a0800c468ee80012080044941eb3c800e2f144800060a06cc003c01cda40036080021d0291c8803a08661e7000024814a08003d104557084c40c9b480012080078b1b0b84800408405130003b4803808004cf38d664800c080062f03d42480c00800f4368e294802e0808461000258806e0827cb500026c80120823f090001a88040978258007e05478c00200afc1c00540b8954004008001370d2edc829a174ba0005a742434000e08370d50006b080b808004b108466080c6100001d6ae9248012080235100321081381cfd40003c178ba8002c080186700197081b4055cf8005c084d68f0000b0803c299b58000a,
  0x8016b50035448046080008b08000e50c4b61002c080076d00f72880160f76740008382cac001608ec2c10000608036111a7400140800e5900a28c800c02a47c003a0816baf001ec0800238665c001c037b3c00d408013c31080c481721b0be805960806943000a64806608011c5360f808016a8bbec002c0e962c00522c44f8003008562b70002e8801e0a5710b00000c804a3407f80084080187d0171e0803619b76401f603e418000e08027c10d1d34802e1d1ff0003650721c003c080060d014ebc80324d7a7800280428280018ce2398007e0800841013eb4803010d364000834619c003668eab000463f1ee40014081d84300016480220800be9016c68801a0800abd01c2bc803c084510900004c8028080177701103481260655b0012208086a70045f48016080092f0c3f00811c064a18005e0dd10c00de081f8fd0000f0806c,
  0x29bd80012080277f02b9e4801c080096b0654e4801e020c70000e08055b700383c8052096ab0006c08092150081488006875d3c000e0a382c1000010805a081553f00317c812017e2c4029e080298702ca60821c08003cb1c3518804e069fe400321107e8007c0800239010d7080440800a610b9848805808145c700073880544bd290001408025b10015c8827c08007bb006530801623625c0032080015d0803e0800a08000f101aff48026080094f09508080843a4dc80076020154004809095c700003c80364ca3d0005008004eb016570818a080401b00081c8020d34bcc00283673ec027093b4b400062ceb6000481963500014095ba800124cd9fc004e09ecf8b000008809608005e7098be480c0089148100006481da080122b017878815ac9a5cc01ca236840004c080d0ff0006488012082c3bf00048c80121eaaa0003e0800dd5768ca4809c,
  0x53055c028a08003a105fb188034051480007e0800eb1001104803c210b1c01080800da30045e4800208090fd002df8806a08002231ae01480120800e3b02f400800e0afa9c007e0571a8004c08026cb000f30830008075eb000c9081e60801f7501d2ec80020caa800012083f1550000ac801608001a328d61080980800a49010d00801c033c4800020801ab100e8dc80300998739000014800a08009ef00825080084f7e40001e080b06900865c80069843f8003a0208740042b5e900005608000bf15eedc850808034e1040f14800c6e6bec001a04d968002a08009fd00219480280800d810789548060080025104c47c801408014710056e480280800239080026500660d002002ecfc001c42675c002a38b8f000020802089003f7c802a02bbf80006a878d4001208012cd349948800408071d1002ac0805c080003d066b0880d80800bc303446880b20305dc025a5b8740000c,
  0x80238f000ccc805615d3d800240380b0001c0800503013428809c04b180033805d35001f2080603700959c816c01bb7c002c0802b4f0062748040082196500024c8030956dfc009e05da60004c0801afb003858801a8f017400c64d66f80118080028700feb880180813267003708803c131790006c24f10800b40ef3d0000808000973daf60800c08247550000c880b808069e5016c988182080029308002ef032b7d006602e0d800660806c290002ec80040800de501ab2c8054080001d08003a90b5dad009c0805c750176ac823c080d2590001548102547f48003408405590004b0800c0839367000408804e020ae402d20873691000088817e0806bef00033c800e080026508004bd017801002808026dd00d0b0802a080efc30001a4800e0804b85018640801c02e398000220278c014a0802719015f108090a3d330010e0ad18c008408030c701c2dc801608000e9027000801e08044650490ec80e4,
  0x800373448f90825203a4d400409a35cc000608000a708006a30216c1001a08861d300015480040807dd500504c80608ff12400180800277025cbc8054080061f005cdc801e066330005c080794b001c4880969dcb8c01bc0800b5d064f5480ba08007db02b8e082461e6b9c0082305c100008088aa81000140801608003010ccd5c800c0a4ba4f00000c8086081509b0001708142083ed790005648302030c280004242ee00042080035b02dc6c800e348bc0009a03051c00ae4eadd00050081ff9900085080580900600030080095f286380801e082464100006c801469e8f40022080024109b328806c080001108002770d2f01023a0804eb5000b04811c0267d4001c0eaad40044080021d379934800a672780000e7a450c0082045960003202634400060879105000050800a08001b1a40e5c803e20e7e00028080010d08002330f3c310044045998000c0a67f00046,
  0x808c17001b90807e080c005005d84801e120d68004408004cd0d27708006060f140060080061f014e4c8258067da40054136fc40018080940900025480160800e2f027ab08012080918500df44805cb8c61c0028080b43d0007bc800e0d2c680046080007140b35480180cd05c001a0800fd900c9288010088a743000078800c08010bb009fc08110dc5920004e0815349001094802e625a5801ce2354c401440800c95001e9c808c0806785006e9c801e0801f7b0022d080460800119080015d155605000e083761b000158814e03a4f400fc083a3030001ec8044080ba0d0013cc80663a2ca00018067630005208072d90003fc8458080127308f9d4800a08005db14c9888014080139f00a3608016278cf40006080427d000528804a0805135000fd4809608003b9028138800a080017b0155348024819ad4003c080004318be74801408004c1667e3480281520ac0068082021b00088c808219e37800ec,
  0x803121099c5c807808009fd0177a480060802d3b00593080a00605d0000808001cf09f8008048485330000451a96800500941f801da2a8534053a08009770f19a080b80805d05000ab08008080009d27122080640802309000a68804e080d283001a7c800e0806a910002208042080e76100076c807809f844000c3428a4005808006a30161ac804e08007d3001d28804808001e708e968808a0801079185e8c80720827f1d0000c0805c08211930000e880220806a8d0008f480060802a0101edc88026976984002e7c5ed000360bd474007a088930b0000b080e2083018b0001a4811a0496f801be092890900001c802a03126800d20806c59002b3482e209d60001a8080033502d3308030352b90004408600b90000e8805a1448840016592ab800785fbd88002a09ecf0500000c802007aeb40072080049300e180802808025cd000ed08038080226303f7c0801008036350247208018,
  0x8018550119d0800e08000610962fc804657bf88002c08011a7009370800611921c052c08019ab00b424821e09deb410000108010bf4e10001402a698006c08008ef9103308072ac172c00d08bb744006e080410b0408d08048080340f0616608010080136d02dd80801a0801bbf000de4801e21cd90004679a7cc00a42284b400be023ac000182088f000020259fc000a080060dc1d508803c048900008c0811e1b0009f8801c1018b0002608009eb24a25c801c08022e5026b2c8060080205101b48c814608018c1039620810804933004b00801ff307bb5081aa4048cc001e080551b00122080341ef828009604f50c001e08003fd0092d0805a0831b6b000534801e0801e8f024f60804221e124004208d4f80068080013d08001d301c2e900dc020bb0003c080102b00181880500f0338004c08001df080028107fe61001808000ad08000d305d3f1000c0812e0b0031388026,
  0x8008236bae5c802a276488003c163870000a08010031e012c808c05927c002808069170083f4805408006fb29a87c80d2070e78006c080134501bbd0805a75dd7c001e06ee80001208001e7827bd480080a964c00160f10e000a208008c34293cc8006084b55d00003080c2082d139000094804608943cd0000c080960801b6b07c6bc816a147340000424577800b0080083f0f207880d6372e1c045008030e501686c801a08299c9000098802a201994004e920a380084081627d000aa0800a08008dd2a948c806808129fb000124802414887c000c3b5db4000a03bec80014080094d00986081180806109005f7080d2080476f013e548006080163d0259808020041b400112dcfdf4019e7e6720001aa92404001c08025730089dc8008082fc6b000104800408005810a71e4803c0800fe9006114802608009d9005f9880a602c0ac004a080da770035f88034,
  0x1f46cc00ea021c40001e01bd540054,
]

theorem S0 : RSFrame.seg 52999789000000 52999789997774 0x410400000110500114000114100000414410014410104104000000110014410004514414504514504514510514510404514514114514514114551554514515554515504515514114555455515555514555554514415554515514555554554555555515555515554554455455515555514515555555555544515555514555555555555555451555555455555555551555555555555555555555555555555455555555551555555555555555555551555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555554555555555455555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555455555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999788991808 0x0 D0 7599 = true := by decide +kernel

theorem F : RSFrame.finOK 52999789000000 52999790000000 52999789997774 0x410400000110500114000114100000414410014410104104000000110014410004514414504514504514510514510404514514114514514114551554514515554515504515514114555455515555514555554514415554515514555554554555555515555515554554455455515555514515555555555544515555514555555555555555451555555455555555551555555555555555555555555555555455555555551555555555555555555551555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555554555555555455555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555455555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999789 * 1000000 ≤ n → n < 52999790 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999789000000 52999788991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999789 <= b) (hhi : b < 52999790) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999789 52999790 RSData.cov b hb hlo hhi
