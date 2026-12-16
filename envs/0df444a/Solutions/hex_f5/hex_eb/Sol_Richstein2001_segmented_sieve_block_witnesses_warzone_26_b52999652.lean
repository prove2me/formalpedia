-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999652
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:32:58.462739+00:00
-- url     : https://prove2.me/submissions/13e38d4f-6f96-4dab-8e58-9922c970009e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999652. Every even n in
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
  0x80296f01cc6880da080266500071c82800800ceb3f0d2c806275a250004c01ea98001e449964001e080067f8e6bc080121d02140024547b9c00602789c4003c3605ac0054387864001a08008e9266e40802408c668020a223e64002e08d20dd0000488014071fe0004c08081bb011cb88030080010705533880080815659000208806c4bda00005a082f3b700007c800c0800907005f3c8054082595500022c802808068ed007b54808681a0f001e608021f10d697c836a080009516ce30802a08005511fb33c80620800ae70025b880a605f5ec003205e1f8004c080ed37005190803c8891b800200382b80028080540d0114a8800c0aa8b0001e080a9eb00324c802c08001eb193bbc801008a7f830000248030080047f035e1480806f6fbc0048080e91700317c8028045954002a0800acf063618808ca2df10003c081bb2d0003388096080004908005d50563fd160a,
  0x803979000ef0804e080002b080020b46945d00363596380028080b1f50002e880ce81f5ec005a0800e594d1b3883b80800935001bd88132080e7050001d480a43dc54400780804ab1002ad48066081e05b000e30803c0800a9901b7e88036100003b080006707af5d401e08335410004d08150080074f182ab082340800529029768800c08016db007fd0801608099d7000504802a035cd0001264fbfc004205d198000623a7a4002408040f700c4a4803c19521c001808000ad080023b02007d00960802fa5025aa080bc32abf803dc08008f511913080b463a998000803582800483a0a980012080e0e3001cf4802a0801c8d07f21080520802e6f01e2dc8074080019108005c900ae2d002e08403ab0001c8806c0803e7700435080240809d5b001ed8800c240bd0002a080078d005034801a0801993094a6880c00803383005bb88004080004f03b94080080c25f000dc9b35f8023008006f100f2988148206958020c080015b06fa108094,
  0x801a3f0f4d70804408001c90369e8800c03a870000c080010701a9a8801219988c007eb7c81800520dc0140002231490006403670800240803feb03222080b0080079da547c080d2086146900002c804613fa700006cfcb64001e0811527000bb88020025f280010080018501ba68801e0801675002e7480360800c2f05b140837a084c46b00034c803a0800b3f00e8f8802a080fbc50060248066081d4b90005b8824c0c67e003cc0806f1f003be8802c043a90004c0820a3b000918801a0b8b64002a08176710004f0806c082425d000a78801208008dd136cc480240249f40012080ce0b000188801208077b30036c4808a76eaf0006a08008538a6d5c80560803df30094708064080011b01fc98800e4ce6140030081933f00064c803408023330044dc801a0800f5311e270800c080b3a50092f8806401f6b0001e08004eb0311ac802008000e9bcae0c808808003d12dae24806e3294e8000c,
  0x800665263c4080360800edb037af480f809d3640012080395b022cc08018032710004c01bd38002c0808cf3000b208012294f64001c083c62b00006c800601be28000808014e3038cf88010112c98009c9cf0f000aa081e7e10001fc81ea08a64800181cc428000e0837c1f000074803a0800ae780fb38801408186b300014081120801b2500fc54826a080059903712880020441ac012673c318018608038b70063948042042cc800b8100001773df288020080c91f00377880c00803b9f06aca88076080159b1f77b480180559a4000842f5fc002e53c250000e081a3bd00086c808a0800409151300807008010850f1ce0800805555000760801db7000b1c801e08b01470000a8806008003057ffba880601dba280198080011b050fb880324780dc0402024790032404860800700801093001e788002415dcc00700802ee703ceac807208002a5119a608018,
  0x3b11c0004208001cd1761bc80ca0f65b8009814d248005808160b10002588018019e180050080bbb10041a880120801ee3050f5480600862a8300022c802a096140003c04431800c62226f400de08018f502620080400802ce9004c8080e004b1c0003c82bf98046206cd7c005201c62000380800281087a7080460877c03000054802c0800c9d00211c80640800fef04a9048042080b65900054080720800923546c0c801a085229100003880a607485c003c080279b0cd4ac8032084289b00040080b27ef804001a1bb6980052080159100288c80a2080115901ff808026080082907225480221f9ad000bc080370100893880f6baaf64031ca3a42400e00c32d4002a27b3c003e260d404002c08041150585bc8010080015d0343bc805408001990348fc80020800175010748802a66883c0016080d01f00871880125b81d4001e08000a70179b8809c,
  0x801639002650803614e264000a44df300032080443f00ea2c804c15fce400865599b8003408006d900de0081701959e004620804339004e44801008008e9014d848008080116f247ff4803c0805a3b001eec80160803ed7000e88801e2228c40036021ae000621c90ac0046080241700147080082e6580004608001670348b48036080326b054228800808073df000328802a080138b02b42c801c4c2aec004e083c6e90000f08084a30338004e0800059077664802a0a7568009c0803c01000c608110080082338a40081420813e8b00018c81ec08003b3009744816e08002e700bec8806e080011b02fbfc803a615708001e0800a97007614800208180a3000848801208002330097fc80c408178cd0001ec81d4672eac000208001fd1134a080640374e80026025c6c00241f8d64000445033c003c080006d08000a30fc0b5004208003d7007380804a038c2c008a080f941000b68800c,
  0x8016eb000ab483640e978400501103bc003413b21c00120800ad900337881bc2cbef0001a0847cc002a04ab78000a08395c30000b4801e08070e50007f880200a78a1d000008808a02a6ac004635419801b6af7394020c080a511000184802a0800871001f00802e08005d504a574807214ea40002cc65438005e08d96490000548014083e5e100014c801208001bb1cd0e080e42adc480006a76f24004c0801dd7049e6c802a0800cc70025208008a378700036080038b4248f4806a0836d0000235c2c40048080201b07c364822c08053470014dc822a5b60700028101f4000140800fbb0ccb488004080093500459081140804289004578820c5597f0017e08001df1b4644810202d15000c808024bb053440808808001bb04bbd08006bdb1cc00500800da3004e3480040802263009f8480447e3674000c08011f5008bac803030ac6c0006,
  0x5f9c4001e0aaaf0005a0df8cc05ee03d800010a01de54003c080214f087d54808a08000b5018d608010dde5c0001808005fb574d708078080060d007ce0802a02d87c000e0806c7d0057b080160800ec330bb14801e08008ef0071e880da080a9870017bc80960651c80084da43a00004080157d002ef880300801813003948801a2c4c44001e03e678011a0378ac00b2087081d00003081ee080107b00104c8006080018508004a901bec9004c0802047004b9080d8022ec00426080059501f8cc801e08001fd05a5e88084080298f00f210803204ca9c0018080341900334c802a0803bcb013c1880760801085000ffc803e080010705faa08004080030157061880081a2fa80082771a5c00c00a9284005a0886c6f000030817c08024fb00521880240800151045650805803d9e000321c8fc400163fd590001401d9480018080364d00fe788120059668013e,
  0x2758800680804789002278804208005cb002e7c8058087bab700015c80382c7b84005e1b95e800060ed87c0078080038f00b22c800e7a1e00002a080b1dd000c94816c08003370126fc80a408085d300022c801008173ed00168c808613e4a0051603613c020a01c120001c08001331cd9288068069c380078054ba800046aeae0001e0800cb900462c80020e9a20002a0800f3107d714801c039f6c001e0816595001c98805a01f20c00620800119080036d02be210004080059f019338801a30bcbc002e08122e70002e8807e0800067035fac8036086fe450000608042084d6530000b4803608097870047708054334ba8002a114324024e0800c0b006248800c066700003c111038004808070750004788046080dd7d001ee48018257994005a085f831000288802a2e2bc4000818bedc00220f222000240967c870000188060019ff80006,
  0x801ec700eb688024084800b0003f080380814c9b0000e0844808001017a607080186c1b60009c0802da100124880781f46b800a808e00f9000048802c036590003c0f4298001224197c0004194ebc009e0d931000122043ec00be05799000200b21500052057ffc003c01c2fc00260811401000188804c0db8100024080023b03dcf8801e081d587000fe48008080067f00d4fc801c08000bf08000d3012da5012e0423b8004805448800820230f400060aa5c800720377dc01d6080229d00a5f8840c10001eb036060805a8b392c00020a8a180042073c4c005e08011831ae3f880560802f2700289480b4022ea4005a167ea0002808000e32022f0800e4feed4003c04a29400125c6bd801020861ddb0001c48004083f131000144800c0800425098484809c08087a1004ac4801208024dd00b238800e319e4c003a,
  0x800bcb06e4d880322777840066082533d0000e8800609b78c005408001af02bfdc80e20272a003a81dd630004a080013303ffdc801e080aaab000400800c15d1c80048080425b01d008803a080033b02178c800c08003e503b5d480265fc08000222ee144000681b370003c425478002026e9d8002a08011a50157948028036594002408028f70d686c80140800751211b8c800c095759500001c80120800b9b016828807c08000350a21b08060080069d035bb08050080007f1360f080ccacb1b80018055bc8036a42af74006e062cd800a60801fd30af9a482fc053a8c003008028510a049c8028081036d0001a4801e08000c10138a881440800a99001b60800e3aa09c000a080011908001b1044fd10018a2b64000b0080065b0040a080069d5e3c002e6893b80054032c70013a0800eb91a07648084080d141001c0c804e039ba8027c080033d00cf408094,
  0x8181f1001a7080320b0da40010080015b773ea48012080137b0055088038080dfd5001f88803c082a11900008080300801afb09706080240d4e78002a20adb40078052bd400c0072ba4000c08005cb01a084802802e59c02f408095e90013ec807208004cf026820808c07d0d800040b28c000326b351c00040800f4d00231c801a14e1e000600330a0005a080296900103c8072040d38005408004630800509006a6101500800757002480817408001c90cb278801e0508fc004685c9b0005423f7d8000e069efc0052029dd80048034758007a0c9d3400220a88a000381adc1000fa08001f3013df48558c228e400260800115198340803c08012790e52b880041452c0001e0e5cd40042729c000020081e515000440800a07f71c000c0800f2903d6d4809c08000950317f4809e085da2d000160801e6f9a6c008e,
  0xd41a8001022879f4012e080396b00e4e0806408020ff001038827e099b107000014805e0e0160001a080006108005270394050018082cab90003bc80060805c87000cd0801c08033d30444488096021b94007262f5380050080c2530027c8802e08072ef004734802c4ff744000c09cf9400580800175d314e4804208004d52003e88006119f3400242e1c4c00802c2124002408003d10d1b1c80be04c530016807b8a003e41820b800321a479400120800acf009370806628f564002a06d190001008005270249908032080d099000134800a18679800200801867028208801803d4080012084c50500032c8034080e6e30047c480320800cf10050d8800691d1c400180800ae5001b5c800608004c1023ff0809008fe7c100001080184fb76001320c96241000004804208006a31006588046080120d0469ec801809b65d100000c801a081221100011881f6080aefd009aa48246,
  0x219bc00940803a1502f4fc8038088756b000134805808002ef1bab24829c304b34022e08194c3000590801608021af07ec0c8008080118d00311c804208016cf2c86f0806a0adafc00321c932801c208000df08000f1726e75007c080023901133480c608003a9076dd0802a08005b30040a4806223e5e8000a04ef2400300801a1100b4b4802008004ff0044a4801c080448f0030fc805c1348dc002e0800bb700f2b880420800905003f5480a82553540044080033b0f7724801c080273501a3948090080007f01ef9c8060080070900621c81f8080015d080045502172d02ba18b5a000160800b2307593c80200de7e4001208070c70005b080460a8b7c000c085471900006c800e08007dbaf3010806008538e1000110802208065b9000264804808000b502592c8072080ac630001c8822a0800b57031b44802a0cedb000700ed510001408008cb003e98804e03695c0004083047f0007ec800604f6c8005c115c4000a0,
  0xb21dc02300317b40006080161b0ceb58800c40ac00001608000df18150c809244f6b0000a4c22dc000829e9cc004803a0fc006c11c20c000c9e8dec0012080103951f958802a07cdbc000a0808d710007808096080037721e634804e0a67b800b406ec70004808009592e734080300f07e0005a18618c00740801dc500115c802403e864001201acf80004080055d0af3b0802408021e9060528803e08228c7000cbc821c885e3c001208009435bc6908010086715f000030805408001c101be88800e322cb4021a0800eed0066a8805c23db2001ae0803be10402b480489e7444008608045530019a88010086b35d0001c880ec120070000408031ed093b288108080f2bf000588800c0d50c00228105e70002608046cf00b91480120800cb50ecd80800a08010792eb90c800e09200fd0000108046080217300273c81100801091018a64809c,
  0x8051a100be5c80e60269f001c2b2666c03f40a3ddc0042424140007808005290d755080182557e00008082e48f0003d0800a552b9400020800061043df880420995d4900001480720808c390051d0805e08180bb0004d4803808191dd00056c80760804c0f00346880b00ce588004c025e00004208005e700945c800c0b3ae4001208009fd0120c080502c4f200090224d8000720809bb7001174820a08001b101281884920800509023ec480ac080024102b44c800208003f500a2b8806a080015b0800313032c1d000e080e1f70005088028080003d04b76880143daa20003608070190033dc8004031eb40060043d4c0018080263f031e54804265fb68003c0800ce303e04080aa080a44d00046480ac082c0f90000b48030080094f052944813a081eebd0019c080060800ed100c3d480d60800347080038f011ec900300800641062e08808a02c3640024092cdf900000c801e0800251547230801e0809c65007a348528,
  0x804c6102fa50801e0800665164654805a683000009a2cef8c000801e44c000408002b3c1e924800e0b41b9d0000088034410370004e08007612ac444805c0a3d2c000c1a3e4c009408031910006cc804a01b0b80072080050b0298fc801e0450e8005e2d2a9c0078378654005608023c500a9d0800a397bfc00544901f40008080009d029464809a0800aa90c249080cc11d22800aa0260bc0178080064100458482300c4a9d3000004803a02ece000da6151fc000a3d53d80014100065b0234b080e4bff5a800280816f3900037882360805b670017e48012ae2ea8001c5514f0000c0800ed10037f8806250353401620800b89064510815c298468009c0802b270618808046080014b05e98c806608016f90029b8800810c8e8003408001fd080020b02b6b100120803067001a94803609a32000060ac1c400360330d80096,
  0x32ff800460801ddb00087c803002df3c003c08058f901b2c4801e084b93700007880da589b04005e05260800385ba648000c080024b00e9c0801e080395b053da481020800595022700800c01c95804680809025000a188016080c4f7004434804e0800b570115b080540811f59000d3880209281a800220b4e9400a2080f7e7000960805a232404002c0806ef30052dc8064037d4c02a60805789008f4080060818df70000e4808c0639a4002409778c0024084588d0000dc808a080d0e7002e8880840800083080016f28ae11003c027da8003a215ed4001802cc1c000c080392f06e034800e030aa0000408000f11627f8801e0840f610000e4802a08040f701a6b8800e1e578c001808019a300092c807e1dd04000461f1394000208008cb05a1908058081180002a9f3594019208006df00b9b8819a58904c04ae0228a8002cac43200018,
  0x349128003267ccf4000c08fb34000a9ed168005408017cb017d60802003dea00094501528005609d0b400ba08000c10411b882ca080413300174480b2b28c60003c0803e23001bd8803c0800e5d06b2508032080019101f0e4801c08007c3001f2c805a5ce86000a43c44f801d20258b400da1f9180005e096a740048080166d028f2c80061cf9080014a35700008e0e3f3400800801afb011cec8022026220006e11082400420802f09019b4081480815ffb000390800e0800a8b003cac801c080205f0019148020289d0c001c0800edb52a184805008116410001cc80d2080083f01d920838808006550aa610808c1cfb5800b25008ec002a0800ce5002dc08038082644d0009108016080fdc90003e480aa0809a9100e45080161aa9fc00f008006c5cd41fc827e6e87080006354efc0052080009d080013d137ec9000c80c4000014,
  0x80018d0b44e0808a08903f10000b480d408005b302fc6c811a01ecb000042a5088000c05127000720802b3f029fdc803208094970002d8802214972400140894d0500007c80b4028214000a0837b9b000120802a0233ac0086a6588000421cd4dc001c02ba7c005c8f82d4001c0806b9f0003b48104080c5770002d481360800d2d001ce08018046a7000140edae8001c08006d3103650820ab0388c013205c2680002020d14003c08039af008ad4806c02101c00b4126aac014e08024f7016b00819208143cb00042c80f61a9af000ea08119750000e4803203cc98001e0cd73c00780800607009694806c08050ed000bfc80d20679f0001601b12c00085cb2f401a2200670005c06785800100218e8008608885c002e0ce6700200081912d000190810205490400483fad540052,
  0x801c270197f4807e08002a118ec2880549dc3b00044080f7550025e880780812d19000178800a08019cf0334a48006080047f00dba8801a0823d770000748088080c27d0004ec8066081068d001398809c08017f302f9d0800c080092b0028c8802c08007db2d7d20800608175730004c48004b6cf9400180804ea100150c800608095b70009f0802408049b50053e8801e7e3b64004a08f64800e20800a85001b6c800c08003f51419cc803e08107ab0002e0800a839364008c06ee540028080109d070c8c80184fccbc048c080828100b6dc809c030f9c008402e5540032081276d002468803a2c028c005c08002cf0183bc8090460ff40006047360001601f22400420800d0100d0b0800e0634e4002a1ac6c0001e080308500ed5c801002a8640044269edc0024080083f125c6c802408003a90ad0fc809a080006d0a0a5882404f34b800860800cbb007fdc8180aab4bc02b6,
  0xccea7800c808072ef0058b8804208011c500df1c809a084ad3b000030803208071d100a81c803c02912c002805007c007a0800e3b24fa10803c08ea78000476d490000e49da34003439d14c0018080164f0563648024080150b008b1480260d4408001e8f027c00422ae5780054080061f08c0e080d04cef00000202c00c00fc17156c01b6398b88037c08012af0012608128182450011808002930058208032080044908ec24804861f8a400169a1100003c08001eb49d4d880324b4e7400c4a27f74000c201504004e08007e100e7188102d1364c005c0800a610999448016c23700007e0800599011c94801a3d99d0003c60d4d800040800511024e70803223ea5c002408002b3052394801208030fd02a680817a0bd59c058e083b8910006708048080fc290001608028083264b00027080180801f510232e08006,
  0x800de50d65b0800c0801607006418800a059ab4010208003fb01950080aa6c32d40096080048112b3808300022580004602efbc00680800a93dac86480ba0800161080024100fbf1000a38bd94003c64680c001808021e900ffe4801a0809743000bc0801e02461403061c81d80138038968000ab709fc005461c02c0006085bbd10000c0801a188c24009a07bd38003603711c001407279c001e081598f0000b8801608000291031dc8048080121d00150c800c081c48d0014048014172f9c002e08000b3050af0802a03065400240221f40024082ea8f00023480240800ffb0046148050063bb400280800b6f2b50fc806808100070024648076080d96f000648802a08009d90769ec807e0d261800623f7f4c007017b68c0036080055d21bdd88438080612d00f67880304de458036c080011b171d50806e05154400420803c0d036f50801c,
  0x801223027d0080600802803003440804008454000180ebc50001aa883cc005e080067910f560817c04a258001e081640f000524802e08003d7012a50803e087161d0000dc80120800ffb0204b0807c03b748001e3cdc5c000c0804417012fe4809008020e30028ec811a0800aab1dbb908044080025101679880908c02b800c42ef1a0007e0801b9d003a448168080184d00f414815c029fac01560800dd3074d9080ce085a84009008111790004dc80ea03b960001008002ab09c3c08062198b1400281b93e40020080f971000d1c807e0896685000050800c0801af301437880a2056b4c01c6080017b0b10d8807e0ede3400240dac64006e0800869003688802a083e56100025c801e0800f07084f68803c567320001201d4d4005833f834003e6f7d900036080013308001cf12bf0d004c094041900003c8014440e94001208a7c030000408018049c900030,
  0x800d133fba388022bfc49c001a0800fad3f0160800404093800088b56e800a02db208000c02f4f0002408b1bbd000078802c33f9b0001e08031ff015fd4802e0291a8000c6d6da00062081bd2b000eec804008018b900c4748054083cfa3000174800208057a10066d0811808006490034808054080955d007038801a08d763f000014803a7990b00038550840014808004c101a6708206080023300b57c8078082455100008c80480808425002a74815a2b5c300014080102538172880280800b3f15a7b8803c021600005c766da800280801c8d0405d8804e080652100c744800c080024b403a1c801808022090100ec8068d2d89400ea1377d000dc080a63d003648801401eef0001c080002905c238833808007b504f348833c0802ff5002050800a08000c50800161103b0d00b6080819d00769080300806cb300d030805208002bd009e64803803dcfc000a01f608008a08000e908003cb05f3dd00aa,
  0x80074b0aa2a48032c283e8000408006470152a0805a0825a2900006c8060082cba30003e48018072b3400020bea18000a0800371012dbc80600801bef0008ac80180800fd901d10c80360a1e08011a08079b100387c80260814779000ae883d8080e90f000cc88204096f100070ba4d7000e606b594000a1a3b50001801f9200012ce9c4c007408011634208a4818c08a2d0900001c80c6019ed0002e08002a50710dc8096080cf370052c8800c080004304b0f08018080017b21ac20801ec5a8ac00143d619c005a836078000a1352dc0074080041b06fb6c8004080061f0c654c80540842e710000fc80c2025da805640803f37034a9081d4c3471800220800d870014c4800e08003fd3ff65880160800b4700b25c80120bd6a8000c0475e000900801fe7024480803008011f501902080420883f5d00008480a209d4b800200800cfb05a478806a073d0400b6,
  0xec74c00167810800026acf07c008e107b68000e0b0d1c0016081bcad000ff0808408016c300358880ba0803aa500057c8084080136d003804802a0806947015af8805c18f6400036057c040016080121d00dcc8850a0805e49000b7c803e0ce5a800120800eb70013c4804803e88400300ac7ec00e808001bb0800443008bbd02ea1b66a000e2203de4003808006fd008df480520dae38001a9be5bc000408008530087fc800c08037f30034ec8044090038100001c804c03992400063085f8001408010030c04a08030080871d000f80806a08000b3252fb4805008017f500406c808802ac0c01760a02b0013c0819bad00199881ee095283d0000348048cfe7ac00162163000020027dc0000ab33ab400ba080139f00331881d6064334003c092fcc0234080018d080021d0800bd00d885b3bc001c03624c00200800815004d6c801c,
  0x8067370008c8803a064bb40002080049d080074500466100d65e26b4029a07c500003202b4ec001c080002f0aa82c804404036c000408b54cf000054804a0d3840007001a220003204874c01240d2bdc008c05d42401fc080002bdb879c80c0083c7310005f480085af26c007624a698008602f44c00340810337002ba4816e08471d700016880629633d40018080035508003ad0094b500a2080a10b0002e0812019336000d809883000400802c4109c1b0805a055b9c015e080217300f4c080700811c9b00012080420800df3010f2c8026080963100025080160800305080051b0057e5000c03ae3c002408001f307c5cc809203b86000789e4d7001d408006f706258883f0080226707bc2880541720c000280806839000d50801805274000489ae93000020821d33000a34802e0800335140f708176080041900520c8058084217f0000b4819a0800013244f00802a,
  0x3058800440803c6b05447080227fc4dc0032080006d1a3878803c080008308000971b0c510028080afb700342082ac0fb268005a3743f400b603b0d80046080c59f000a1480961153500002080ff490012448030080007108000e30b0a7d0036095b1a300002083ba08689f300018480dc0976813000024815e1dc3f8003c080043f005e4080240800bfb061b68801203f88c007008112a50004a4801a01d240001608011a1005bec8006080013d04d5c8800e01fc04002e0b3a30000e1c1044002a0a71a0004e080259700262c801e0ae4cdb000008818408031db00924080da08035ef01e3dc816218d5680034ce8f200060080002f0800607060ae1000227017c004605ed10000808005adb59000808e0807ef100020481f20c2100002a0800a3d0098f4802008516c022002c82c0230083714b0002548052401c5800140800d2d007d00800a0800cc712a6748036080bc770001808014,
  0xbe35e4014c1e1fac0040032784009c02a1bc002c2b2bb4025209db0800120801091094084802201b570000e080023b0183dc8046066d08005415a740004e242034007a0801cb5002e30803a0800067080008356ccdd004a084321d0001788414188d8001ce08001e701453c808208000a325aee0800e122624005e185838001e220dac00e008003470086e480280800883007b3c801e08000fb0e0b8080061c84a40006023ad8003c8471d0001869e04001220801a35005c3c800c0dbde400340bc334000c0803e0900c96c80740800b5700292c800a08000490c979880720806e89001e84804a37af3000881763a0001a7bb164003a083b9d10000a8808c080016108001b10828a10066080011b0a436c800a08000b5c4c5c080c2323504004c032e74002a080a855000c90809603147c001a080d3970001d080c408006bb005e6880a8,
  0x225d9400520800511025a1080200a27e15000010807808002b3031480812627f28c00340800e5900792c801208a7dc700001880380815a1f001588803c2b5c400076080008b08000e915a0ed003c08008bf029d548014289fdc00160b04a80018072d98002a0803cbf001824803208002f9059f608252084766b0003bc814a084f16f000038803a08008cb0429cc80023e12b000100806bef0002d0806652e0fc002a080041908006490053d100120800c0b62d174800c1043040036cae52800786c0ac8005c080022d013ba080ca0800161080020903755500260f730000585101500048080005308001510a794104760e57d400ca0862df70000c0801808006a301341080cc0dfed80008065f68003a080002f11af0c800c01dcf4001409509c00a20800d2b00233080420ca874000ac7b97800cc080008b080010102ff41001e080b9d100117c80f208007e1003a6080a8080050b158bd0803008001af1de9d08016,
  0x8343490000bc808a080b0cb000410801c2effc8000603ee8c008008007e147ecdc800c0d3d14001c0800683112b84803807b0c4002408009ad00ac24804c089999100003c8002387aa8008e0800c5f002b8c8038080040721c4c48250080134300d73482060a5b900174080384100195880060cdfe400340801d2113473c804e080229d006af880140801229214390802208001850187bc80663124e0012289078c00d8aec0f400c00814ef70009f4803006ce6c002808010390196a4800c08018ad00e30480420800dcd099360801aa4f62c004e08004ff004f70820408002e7006508804033dcf800a80800acf0888d8811c08002d721ef00805e465b340032080015100f4a0808e0d0f5c00180374340024140f64006608001d3070380804409300800ca080030123f25c804208002c508004a3013da100aa080159b05b484803c080489b001c9483d811ec54026e0800dd503e658801a,
  0x80d04b000504800c186ce4000c080b4c7008244801e0802cff001a58800c08012b50a5de080360804d0500077482963202a80064080059f01eb408216080b201000b1c8006021e5800682801f8000608022e511524c8066031ee00006080c9af0072dc8024080035b0396dc80060801e2b00208080040827101000a688056330694008e0801aab024570801418b0480046c4ec9c0020a86734001e0213800004bd3d38011a080599f02be6c81b2721760003a08016e1071ba48074080ae71009b5481180800083022944837208010f306c570825a0802a8300c8e4801232e808003a0987fc00180800cb32cc0ac80020803cb503dfd080969c740c00180800f4700a21480421c573000100f771000180800f0b008dc080360807f6100258c803e32c918003008002f9100fa88010080013d0100c882a8917fc800300655e800521db7f4003803f64c0048,
  0x265c8001a02308c001e080ecdd0051b88004080042506a6b0805481c3780078080003b03e4d8800c080003504f1a0804808000d302c8b0805a08005ab02c60480ba0c24d802a802e6b8000a080011b0800265017ba500020813b3d0024408004a2e5380026582b5c003408000c541b05c8024485094006e08016b509af6081303b2f8000ce1b9e14000a024090000e080985100031c8018080043f02a37480be080062f0acc9880840800a9318c90083000800af1009300819a0c1bb7300000480e815a4dc00cc0bcf64001a08022db047630800c078e78001208098a70001cc808a0810da5001fa0802a08bb5a7000014808a200ee800460806da50023ac801e080c3490014d0802a0800e1d0c7ca4801e08001e700b9a081b2233e5400e4080010f07ce448012080011b080017b0f983100580805f770013e080180800a9f002b5080020cc82b70000048018474f44026e02652002f6140a940028,
  0x6f88cc00040808b090001d48024080574d0002f48020073ec4000c02e63c00940800b03001c5c800e2750f0002223ff34000201f478002a080b087000274804c080ac1b00053480381d62c4002208019db00514880ec0805633019c9080042c4ac8000e080121f003b5c800a1787b800300800bdd28327880120804f0903510c80c0080c01300021c84560807f630007f8827853b5c8024607715c00181b53e400160e1c300012080086901896c800208005ab039d28802a080ea85003db4801003bb44002c0801bc508494c806c04121c001c1c883400029a4048004008a742500001880561dcfa40022080d15d000fd880180801bd1007518802012b948002808e5a8000caf66e0006008001f30259208050170240019e195afc01240827b750000e480085602c403660800bb7022520802ed1fa3c000208014e307b700807c,
  0x1cde80044037630006a1adc24001e080046944e98080200815f43002e40800a13fe0c010e080078dc0ee508086080321d001624807c08413870000e48072080614b0142688026080003b7ac7a48012080728f000298800c0244a0007808003730052d0802a17af7c002408005cf1fd1f480060e8178005e082554300006c80200855a7b00035c802a082a0b500035880120800ce505c51c802a0800bcb001340802809ac50003808039e5070480801e0803b53018b2c805e08002dd005598803e08425e900011c808808050ef004fec80b60482300436081a7050003fc841c0802b970065d48010080147103bc1c80202307bc0076077d60004a01e7f4001e0800827004e10800c081002b000e08801808486dd000058805208035e700e9ac801824bd240012167c1000029cd444009a0800841026118803c08007573edf6080d408058ab01ecf8803a080553d000b64801a0801d7b00a15080726e9f140168,
  0x8007b501a834800c080ce4d0048bc807608006fd19eaf88006080dd3900507c8008080cd670003bc802408001f711dca4804641c178001e036ce400ce080286703a7808040c3180000901b64e000f0080025f77df008006080366d004cec815e080c1010017a88034080065b026f708366080178d009dbc8036080006d03a488803cba88e000143fcc38000608002952b9f6c8120b2bf2c00f4081670500033c816ebbef4800360801de10339fc80aa080061f002d3880425002c4001806adbc00160801b25023748801408148af0005e0807e080617900033480220800269b407e0801e080916700027c8044040afc002408009e309fc4c809c080279b000944806a67c57801e2080004304f8d4811a126850002877b380001e5fbca4002c37a02c00640812ac00020303e00012083d3750000ec80343645fc000e081a1cd0009e8807c080236b00af80804823c850066c,
  0x51f18000e03328c0060080800f017f84801e080103901bdf08166080ac45004d0480c00800097036894800c080100f26c22c80140be9dc500000480340a157e300000c804a080735b0034d8801820700801181f918806208faf98000c083920900007080580800281300c00806e0800fb3225754800a08025000660800c890233f4802608059db0183588016a55de4002408030230180e4800e28ec9800581334b800140627500004a05e5800141aeee0004e08002ab15bbcc801208265af0000a080460210fc0008047a1c0024024d54007e0800095053fc0807c080b9e7002118806004af8800c0288a38008a080016f080025f00f745012230e5d00066081b4d900154c807e0803335001b38801608043a501d1b4823a080003d1acd18808008000950800679021239048c0800293022bb08030080312d0055f0805a21e404002a1094f8001608005950cb514805a027378000e,
  0x80122900294c818c08000e503629480060803995000b408008080052904ccf0807008013bb0a4790801408a2e4b000028800a032fdc000e1c33a8001e14d74c005e080157d0f22808056087291300004c801c0a926c0026088a9000542ed878007205e96c00ba0a7a1000fa0805761000354817647b81001ba29cfac0012053e6800840878ee90000f0802a0800ffd0072fc802425e0b4000208008dd01a3b0800c080139f000e0880660b923400760802d7103d92081ac0d3298001e021b7400340565ec01ac08002410800283027ca5012a0202080114080059f008a3080360df38c002409308b900000c800e0802e5b003ec0800c0800949010fb8808441de60000c0805e8b0052e88018612c98003c08a79750000e0812602102c005808003df0fcd14801815e75400129610b001409a9c70005260b0c4009025a7e400a2,
  0x801d09000e348042080441700037880a2533e140014a4b21c0030545ee4003c0804e8501ef348046d609c80002086eac50001cc8028080010712e094802a080a29b001bc08020080219700d2808004041e080038082041100014880903ecfa80162080033b0b3adc812c1db5040010da2e3c00380803d1b00505c803a125b68006c1a2e30028a0800de500ed44827008003e50cdf1c8130084e431000234801a3536d8001cbb4bb0002601aa04001c08005ab18ee5c809c0ee2cc00240800061080019909cd750084c022bc00240800eed1edf74801e1ba32000329feb04000408000952bf7c4803c080008909e9648218081a7f500025480ae020ff000100802911010e308002080001fb540b480220803e41001b18808c08000e5043970804c024888003e08002230313cc8352299f8802dc08000952c96408026056a1c000608001af03ffb8800a073fd40078,
  0x85b85f0000308024080016703f9a8805408017b90011408014243b18010e092e59700001c802805538c0062080007f07a498803a080f50b002f9480480816abf0000e480080a6e1400b808a30c002c083d249000524802a080448f001298802831bd98000208038e1007604801c081db3d0001a48392080092fac7798845036a16800360807c310001dc800c0803c8900d3ac800405d90c00780802209104ed48066124da000500800aa9002080806413fd58007208715c0006a00c0800120800c310b90c4801e0800abd20da68801e02a05400720651180042ad345400b6084a66300039880b402f3f0004e0801357003fbc8024026e9c00580804c210081e481340804fbb01e35c8106080644902455880320800745014cfc804c0aa52c0048080035b007134800e080002908000352f4c410010d7802000720228cc0102080043f1b4cf88368adcf48022608020690d3d948030,
  0x75bbd4003c084a02f0001bc8044080bd4100940c80ca08001990cf06080120800b8d0201848012080049d00568880020983e7d000014807601a1d8001408000590554008046979134000608003770625f88024c9a0e002780801609030cd08460080027707cd708014a51828000cb0a37000a008017cb001bf0803c08184130000d8804e08090400500c65ec00a0966fe40038032c2c008203cfa8001403ed2000280800d2100afb0804a022804009c0333940046080015b151f98803c0800bb7003b40803e08000e5080040701363d00700802ba508b0d481341cb0ec002a04a458007008467890002b880383d83f80028080050935dc488054083e0e30000608024080009d243858807a08638a500021482640808eeb000aac84c8035e540028080746b0047348048081d4ad0002948012a0f42800360204e4001e08002930082e0805c0801e710160d880a8080e25b0006c88034,
  0x801f8500237080180804807003360802c0bea980012ade10c000a080109309e2508012027d14002a080264b00598880cc08010c11ff0808008a304500030023050009a1a32bc00a80802da1083514803010000133342e4801e0474f0004e5d07ec006008001390e2df4805a080a2bb00036081b64e231c00504ad14c002e0837db900013884dc03a04000960821c31000efc80122c0e700016080011b0177e4801208006a1015720803608008c301cdac803608004a35922a8805a45bacc000669406800121e527400260800971009718810c7056000014dd20d80016d8b4cc002c2566cc0010080008b76c6a48032185bf0001682d3ac000c080183b002c3480600800035080010f483b7d00300800209018edc8042055b7800120810c330015e480081a638c00dc0dafac002a0800e2700cf78803008048f7005e3880120801b4700d5e48018,
  0x945ec0010080dabd00207c801413b52c002212d7b8002abb9014001208009715ffee0802a08084af00027c8026094d0000122c725c000cb530f4009602ea48008842eb080354080010108002a508796102ee08014d501be04816208136c700024080240817d19000708803008043390079f880a2080011b080014b04bd5d00029d5e30000608273f10003c4800c091b049000014810c9a8f5400786240cc00360801b9d161f2880080830685000208801808021af0213588018472fb8002408000530d4b00806448a4880014080474b003d70801e9b4a340030080cb530007b4804e0801bd1000c08801e08007cd066c4c803c1cab4c0016080089f504bb8812c06df2001d60b012c04f20800e7d041b10802808000e5096840809208071510018ac805a50d2f8003a08422c3000234805a01ac40002608023c9031c7c8016080013d01bee8809e0800b471cfa848036080034704cfa08028,
  0x8006bb43d26c80d608011ef0b3ef88014080877f005ad0807e14954c004608001c106cc788096080015114535c8026080dd570002f08024082cf350004b8800a08228070007d4801208367550005d0809e574bbc0034081836d000b64800c26de4c0018080107b0347ac807a573190000a289c2c006e080050b0352008054080015184f5d8804e0207440178082c1a700048c820c1183dc002e080c7390012d880142f2570004c07f7b8001a09a3a4d000014800a50b3b0000c080015d08001d309cbe9007a42d41402e0025a1c032a1b9db00008a49ba00084080010d0b123880041acaf0001a0312f40012080022d009248804040f008003c08002570f87c080b02d03a0004008000c10238e080bc0800265005ed8807008010a315d78881e20818c970001b4801e08387a300008880300a4a5800240fd3a00028082956700045080560213bc00e20800fb3003a20803e,
  0x1bb0a40142191fd0009e0804903049d0c825e0800161080020b0cd3b9001e08030d7092f8c801608001a30b60d080180800955047a60801e089ff4d0000e48006973038004a08001cd080020905375d001235f1e000522a5484004e080008b7cf0e08012399504006e0a1ae00040080006b04f9e080600800067080051b02a8a100a208029a700060c80f208000e5059528806a04b21c0020080c881004f84878c080395b0052248010020544005c0b4de400100800851375c3c80144360dc0006080f7090001a080880800059ac7d308012651b64011a08001b1015e2880080805bfd002e88801608001cf00a8fc806e080061f25cf60808e01a304003c0865cef000024804e539fd0003e03ceb4001608007cf00cf4880740804c9900032080280800083080040f086f11001e0813a2d0024cc804837b68400380801ab90187dc81e402f31c009208011c3067cb8800a0800841114abc80360814f45000798801a0800655032edc85e8,
  0x80764010c03777c00b008089ef000b4483f611897001f8020b00002408000f108001b717d989000a699654002a0801421002490806808031c7000680800a5c3c4c0024080580f00eed4806c40cb3c002408070ab00020480240804c670166d4800c080008308000b50611c500027507a0000a226fbc001408001b105db3c80e40800e57001fdc804e08002f504f100803408059e9026988819a0f982400ca2f3130001208017c9069594843a0f378800060801f97026aac80043e5074000e4d3fa8000a08001bbd006a4804803ff84000e0b29977000008800408286070000c0801a300454000a08004cf04c4b88006054c540044080006d08002a507b9d5002a080001f08000672b5d9100a841e0c000280801aff000f90807208011f500266481680807ce500045c818208014e7003da8819028072801be12a03c00ba08003f10800665007dc90048481888001c08000718edbe080182972d0009e,
  0x80829300333c80800c1db404f8080504500695c802408011e72d7c24800a0808893003b10800c065508001e031dac005009be04004e15bc6001f2bd7eac034e0802d6100382080284dead0001e1a0d84001a080321d0109a080460331bc001208095e90001b08006080f8770021b48030194a8400020800f6700ed40801c0309d8003c08007e17fc0508020729c10002e1b17dc0008051cc40072033a0001000eac00004808048b900609082582b14c0020c10da58005408019b1004a008004080073700d3f8800c3b08e0001208039eb002d8480a8080075700e844802c08036230150ac828021ab8401760883e800c00800095080015b15e439002208020ab006d8c800e0804e4f015ae880101480080006080848b003d2c800e02ba0000281024b0002608032b30218ec806442173400b62e1330003a086ccc10001448134,
  0x80dbad001a708008044f600006a78214005e0858dab000318806c691e000002080363b07aa4c8010137e5c00240800a75009534802c0808df700b36c80220806e8100be08803008001332b28e88012080bd610006e48006080c1db001668800604ddb400b408005571dc43c8026031378007e080031d2fcb4c806008008cb152e6c806408003476d8a44800e3b2c58002e080b7910065f4804e267090014464be8800e401a04002e80806917021ab0807414a6680028080050b9a7658804a0b954c0072080092b20e64080a20850e0d00008c80dc082087900012c80261f6868000cd92ce00030083e21b000080836a08006f1009a5c80020ae488005e899dcc002c076d240070080451104e30c806210727000280800cb90070e08014027cf8002e080161b00609c80320808d5b0075988040380238000c08008290020a080422f844c00202809cc0070,
  0x81c08b000b7c805a080006b08000970a9d590026080fef50002748018080017b103b74800c1ba7a4004c0211740020047f7400460806809001fb0819a1c4b64000608020ab0017908016a7790c001408075d9000424801e080232f000c80801c08001c90a9488801e23f844006e01c450000a080008b2569a4835408000a708001370caa1d00aa080035b006d60803a08314510009e480f6080b311008c40800e09080c011a080007103697080121a58ac0040080091d0dc2548012147198000209faf40016076788007e080139f0b35ec80021a24680010080bf8d0026b8801801f57800620800191080038f035625003008ece4020438a9a401141f07d4024c080b54b0021c482ee1647e0004008005cf00efa0801e08003f5080048101115500060802a9d0008b880060809635000bdc80620a32b53000008805829650800e0215bb800c60800b030018bc801638502000680800be90043f08010,
  0x8e096900001c801e02419000122ec62400040800a85159aec804e0805f630020b8805c08207530000d0802208001fd01209c80601831140038080ba290008fc80d23225f8001203b55400901ee314004c080a7c900195c8054080340f054a8c80f608003c700c528824615165c019e261de000080800cb500b3508028080010f01a700801ab64224006005fd1c004c0854d930000b4808c46ac6c00360b39b000a01220d0006218e45c004650e860000808004a3021e30803008051a7015b9080d80a79c000600802ac5021e80808405532800280232c800060800a8b04d96480380b86f950000048004080059f08006d900525d00d2201300001a0cfeec006a531c1801744e585001be08024bb000a5483ca08000439da4008048080008301d0108120080075120c370807265625c003c2a2cac00141de03c002a080139d004598802e,
  0x57ba30001e08001e74777d4808c04a5dc0064080f2db002f4c80de080065b0025f880cc084d5f7000060802c23f72800462d0dbc000c081cde90003fc800e12e048003c08024170c60d080040800883adb69880e60eb2a40072b93578020a08c86dd00005c813c080058160327c800e0347f0004c0418980044163fd0011a08000671056448234080006b47dcd4804e3a5488001008026ad0451f8803c423900001805b830006201f7840064080191b01efb480c0080035f0605dc805a0800a7500cab08024080017b6ff4688060080009d039e28806e08000a705095481f00800cb924039c81040800b8d17677c81a80800ad900e214801e08043b5001cc8800808075b5001ad8804894c08800360766dc00c0080468100337c801817170c001c0508ec008a40fbf0004808000f101986084bc082667b000408804a08178af0007fc8004080042501adcc80443fbe0c000c,
  0x80328d02ca9080d20a7064000c22e5c4004204a3d0002a02967c003e080352d007b4089281ce0900020087209d000050802a080c8b7003284801e080014b5bbb60801cb73f180008080a9d9005e5880040802501060cf0801a29ce3c0006080042700817080360b906cb000004805208000b3054600803c080015102c718801866757800243455d000181b56a0001a0800d012f6ee4800c08007ed002074801c29c91c000c04e7bc00980828b0b00013c800608020e3037168800c020c500048026f600060086418f0000a0800c0932ff5000038800608008ad003374801608012d100e5b0804a080013d080024b0275d50018885814002a08008590021e880e4125e7001e402dc4802600801e2f0022d8804e08077c500bc54801608011811069e080080b78f0009c080475101cb6880d008016a90c4578821813fca800523006240032421d00003a080078d08c2d4801e,
  0x8015050729fc8018080040725ac94801e0497d000600aa370000208000f108001a301439d00280816069000ad4806c0833ddf000384801208002a50a1ee0802a195564000c0800b5d003ce48020080348b0005a4805e080154301db088054080c7a5000ed080306b0df0000241a82c004c080076d007bcc80ae169968007808005c93c3f7880de080e3d100104480380803bf5004d6c8072080c51d00938880541a4830000c08008530068d88034ae651000601f4e5000060807835002acc800ea03d98005a080394d00230c802408002b306afe48270080696b0048a484300e291402300ceeb40028080310300d23c8020081012d0007548012080546d0049e880760a94a1300000c801e080049d16c2f08006080503500351c800e08013d911b298806a080442300cb7c801a08002d70246808066080004f05dd64800a082f02300006080aa029704004c38c22c0002080069d0131f0801214356400040afbb4005a,
  0x80cdc10005fc809a039720000c08101bd000a088042081eff10001a480c00800dbd391b8480f0140de400aa087ea6700007082d089f1d003180821adb000e00802e0893e9900003c8032b94ec0001609da7c003001a7fc001401e53c00f03cb054010208001150e9e88800408030a300132080d2080c937007344802a8456880024080014b02f760801817cf700008080153d1ee360801040020000cc07a928001206faa400a44c5c1c010c08000fb08001af072835005c0803599008abc80d80800ae57cb06480be080044313a100805a080137b06165c82060801a2d1dd8c080100800a93534060803c12601800240d21e00048100001f080015b0acd71003041ebf0000808056f302ea60804608131e700039c804801caac00181c82040014a7e1a4010c080007f080033d02b0a5001a088f8d3000020806a080675100b214806e4b6830003a05edac000608000670cced0802a,
  0x159e7400c00dd90c0034102b1c007e08000fb0f0b4080e00800251079e8083f00d286001ec0bef48021059d68800a2080595d01d96c800609834210000288022080179508afe4803c0801d230f879c80380a9484003c08000df18f8e4801e08003e50f309880400805c750032b88038027a88000a080159b03a5fc802a039ae000962291ac00128c9790000c048108002a99b46c001e080629f00a458808a08302ad00005480600800a49009f3c802a0803bcb019500801233a83c00329e96c8001808015b505e028803408001e7018660806048daa001e00fcc60039808018c1002990800c23fbd80016407fc4002401bfe401761157480268afc96800140256c000342e0278003c08018490859e08042214c4400140b12d4000c3c11bc001e08000b30db1a0c016a925dc001a08000890515808096,
  0x81f7d500007884640263b0015c250b080058080009580e2d881200800a7502e878801a04fa2c00122ca070006c04fd080016462ffc0008080134300184c801608e32c300003080382d9400000401e5e8004e0800445055794800234c778001608011810058ec801a08000df048058801c08004bd75d2c0805a0807a0f006654c00c0acd6400320804603001bd0800408000bf01684880380800fb3002f088046080047f6c11dc803e68e33000300800b4702f7b080160800f6700669c8134080265300157c82140a9f44016ab7a36001e408000a30430688302146aac000404197c005c081c35b00023c800a08004fd03af80807e78821400840801b2500165c80120800047080008b70546900320806ff7000f1480042a453c000e083dce100031080700800b930013b0803e080004908001370b3415001c080060d87f12c8026147610000a0801391004854800e033ec00046654fcc0008,
  0x1470480014182b00000a650dcc001e08004eb0032d0802c0844f470001e88052080128f008f348014039cec03e808002ef1548fc802014248400461799d00008019fa0007608028bb009f0c801a08011d10592c0804e08389150004ac80be080059903c6488014031b8000300c3aa000160816b83001a64806619a6e8001a06d1140018080433300065c80c608011a5015ad88402081fe5b0010e480523079b000182ec260001e08001a300fc0c80326f8140004004494002ca091aac00aa05513800100801529063978804208008db075dbc802633e1f8000608001cd62f92c8088076fbc00aa08335e70003b8802808005651883888006c1d34c0018080158f0fa2cc800e08017cb2195508006080004f1926ec80060800b034a0128805403a7b0005a08aaf4003010012c001608000c5153450807202a1bc016402ee4c0196,
  0x6a7f0003881ed230001827324000ce08004690077bc806a080135d2f7cf0800608422b30000b480c80ef114009a19968000420bb65c00080b87a67000004802411a824007e080915100d31880840243a000b2082e8710000b4802001b96400840805f63008284802e08001a5da2cf88044080003b228b3081b0111a70018a100003b080007106053500ae0a92c0003c08034af0006d881e00801777145f38802c7d7730003a080091d0052bc805a080055d495d6880b6527fb400943027e40176080001f16470880900819c3d000fb880a205c47c011849a994010e89dac800a29a2fb400240821b09000174800e080dbf70025108024cafa680028081063900037880320807b1700c4dc801e0805999014818800c064460006c0800935013898801e300ddc013601b2a003f20803ba500095c800a19c4280032080491900113c802495b534000a,
  0x80f233000a9c805401ef5c0006083fdd3000400801c1bdff8007e0802f0902322c800ebe207000280800ceb001aa0800608085fd00129c805a04fda00078083a2f100027080842d061800980800df300176880340800989021a50804208002f50326f4802a0800dfd009558808c08003371af1e08028779970001a080076d0863a480046def3c007e080f65b001c08809608010af13326c8126080056500e3a083e00801f91067be08028080136d105a50801a032cbc0154080f7b10004ec80b60800e1d38d158812a0800329004bb480260c1018008408055390307a081da087010500002c801808005030b5e94803408008c300830480322d2530001c080017508f478805a9b970c0014040ea4000408024a10020f4809e046d48001219a92c00520cd05000440802a89002ba8801e041bac003c08016d327b594809008004631f0244802897407c003818231400be081e97f0002b881dc,
  0x8005170047f88010031698004edcc05c003c3b8bb4001464e4dc001208029870ce97880a2080a111001454821008001c10259048606080038f8d07d880940a64a0001208370d50000fc800c0800e8700236480324883c00046395274005418a494008601d18000840611480022a4cf3400ba08047dd00384080200800be9007780803c082e0ed00017880340802629001320800e0995b4001608001cf023118801208002e70800359007a7d000c088dc400663857d00030080dc3f0002d0800e02fb04007e3235e8005207005c00300805e85002ae480026fd370001056b95000c0081b8110000f0806e1399940004080038f0294cc805003c9d4008811c31c01e0037e24001e080289f0230a080da164ac40780081941b000124800c082731d000884801c0802f7500255c805408006bb0db42c80020f313000060809f610082dc8018,
  0x80417700636080481027b0000c09a6bdf000018803c08009f546f80080080ae11000342057b80036080a97f002fac822830555c01c404d98400c02882a4000408032f90014048056371470006c08001cf030268801603ae840012323ec8000208001a50fa5d48072400300004c1ca808006008002b33570788068038308000a0de3fc0018a9b0fc002a083f2f90003c08036021dbc01be0c8fc8001208012df00271485ec080bd400b030064c000a0801d690898c88002080157d0013f48066177278000a044dfc008a08018ad061590802008029d709b11080880800ec30776a0801208013d905fd5480180f8dfc00629c6148001c0800dff0023d0802004f6f0001808059e900d960800436cf4800c0205b4800080822d8d0007188048080132d005b18800a08004a90074f48066bfac1800660297e4004a,
  0x6c34c0004037df4001408112a900082c8022070a4000500d0b2000e8158850046e064e5401927ea1d001c208000ef5e950c80140800e750251d480128dae80001e30b20c002849d64c0042080ecad000210802c855ce8000608872401020800ad90054e8801008058f10004f8802444fe200038080835d00127080a008001a500b310803e0dd41c001e0632080042081e29b00028c802a08002ab017de0800c0860ac3000038800c083c3f500017081cc080018d0203588152080269f0043ac806ac850e000140800371080eb8802e04e984017c060ddc001808064c7025354805e08003479d0668802608007e15f1cd48040650e5c008a080024b023e6880da08016eb1271a480b408bc01500006480480803be1002b0480a608006a30298e08374b1332800de0801231335e9c801c0883ce900006c801e0a14a8001a080ebd5000c8c807890fbcc0142,
  0x810ba9000ea880d80801145001ad8800a08043ed00138c81ec64242c00c01ee1840168374ff400b6080050b012c4084200800d3f13060081b6080181314a8e480160809025000348800c089c70002a019f2c0008080ac3900a5f4801201b9b800720802eb70016cc802e01f6f800080f4508000408003771ee13080a8080002f080005905e56100120802c170bb26c800e08fea0033a08000e3080018d045145000e091f89700001080700800949064a108026020f14000a082183900051080481162800054070b780054065190004e080202d0f210c804e080055d0105d8806e0800c77004994812c08018e51af1dc81180805b0101749c83c21a90f0000408003b3005bf8802c3442d00070080018d318b70809e3aa4f4005a0801609103ca0803c0801d39001fe8808802101800262c9a14000c080723b0005bc803a0818e87000180808c0800a63008f688010080002f74593880de6cef94002c,
  0x2c2f1400240801d9f19bd14803c0b0a6c000c0800b2d0e3094806c0800c4104a88c800c080072700477c80480850b49000234802a663f9000328371ac00040a947c000608c52270000488008302d28004e14c134007608035c30004e080060800bcb00f06c801e0801aad04789880246e64f0014008085d5008a7080ae080134f003d4c80541215d4006408001f3080036d0148a5005a0308d00024080b6630004c8836246c5bc02ca0f6a7001080802501001420814445d988001c08001c9c4c3e0800203c75400100802443065a0c801a02b82800a8067b580010080d1810004088018423f18005008002ef032288802ed66734004808095810115bc804e08008bd09e880800c0800b1b11faa8801e0801ec503924c803e0802be70865d08042080003d18ddbc804c0fe10c003c0800b8d002214806c06e9f400b4034bb4000c080002f253df480a89df464006e,
  0x800269d00888801e02002c000c08021e900349480641b97d400320800b89001c4881200808119000d18821ccc05300658080181300afe080122120dc002c081cc7b0001ac8042080136d107a2080165d1cbc0048c3186c0024bc666400140800e17004f2480220802267066ed0803801f400002a080735b001a148034041274002c081f6ab0005fc802a1fdee80034080336b0006f080081a69e00070088ab570000c08020265300000a0804045000e048026080079f11fe6081b008661f10001c080040860173000048800c13b1e0004413377800460803821004884800608002b3027c008024080025702adc880ae21993c0062050ba8069a098a83100000c81a00809c65004f54800409b54400129fa5d8003c578280002a07cc4400140d08d400240800bb701a104800a0c4368002a0802ea50033cc808c08013370018ec8012080d523001168805e,
  0x801525001098805608002dd008624801e080060707e0e0801c0800c8350d58880aa062d340028080004909267c800e0808cb10002d8800c3d6e70005a1889d4008808003130111fc815208015f71f7eb88054088fb81000040837608015910014948018022d64002608000f1080013704503900660d9fac007055b654001a080aeb90070a88018080017fbc4038802401a1800040028800001e0809575000444842c1dd84c003e041b30002e081081700189c807a080020b35d0a0804e0acbac001c10bc840038079b2c001e43b9e00036080675b000eb4800a0800239859920839e0800f6700121c801208012b9003c408058094a7000a403d07800d81c40a8001625b75c0012080032b126a38803e08c3fa10000348012080090509d64880700800cf102c68880080800aa90eaf3880340801e9505b0b080e408249d3000348801e0800035080077306d77d000e080f4df003eb080100815a990000f08044,
  0x8016af00dcf4806008096a10015048012080017b047c38803408000610294f0809008001d30281d0805408019b1003288805a3a20e400740c05bef00000480c49e2f1400903c16d40018081e8bf000714803e01cfe800cc9b2d20009a080153730fd8c81580830c310000a481ec098d44033408003b3005e2c806c1ed5540026082ca950004d88018080031d08005d100c8690082141da4003045735c001208086d70005a08044037318005456b9d000120807685001874800c08e28c001052bb1c003e080042d23d4a880340807d63000f90801a08ac2fd00007c8016020850002a038e2c00d4084b1400fa08001917c242082d60801a0300515480a812df5c04f2080158300a680801e0a311b500000c800e02c168000a0800aab00285c80020800e270014f08018157d60003a0800b5100decc80920804e2b0029d8801805dce800a87f9568003a0800b99005d9c8006,
  0x9daffc004e0803b710026f080488169a0000a04fc74000e082c8b50000b08054096868014831e9a80248d44848005a0bf6355000004800608030df011eb8804608c4cf100003c80cc08004630605c4801401c38400300800c41001eec800c09fb0c00b2c40ec000080801df90016d0809a080134307035c83d20257b8000208087850026cc800a080006508000c16b5741007e03cb04007a08022a300d130804c08001a300f58880360802653009d5c80201952b40006b7020000120803ee700526480180a60ac002e080021d008310806e08001bb008164801e0c87c8002a3ba22c00d20f8fc004601204800036080004f0800061138b95006008004cf00a2e4800e0b5b2800541c1c300160080010708001750854d103720d39ec00140a2524000602c158000607391c00180817ed90000c4800ac466380006063e94003c08a122d00009c8014,
  0xdc5a840010035d24003c08033ad06782480080528bc004c0804025011874803830e05c00b416dbe4003a338e3800740801e4f0345e08262a40334015e1000185047960800ac4857c002c080630d017a94802a082ad010001a0809c039c380082080631d01890c802623280800640813d15002550800e0cfd0c001e05a508001607e3fc007e27f330005a08002770779ac80b445888c02009698fc003415e1b400303ad64c015601b54000060800049080006d05b98d004e08077b30003a880140802f570020f08010081d49b000090803c0809c9d00226880620590bc001014e5540018080025737a2ec801408000ad0279948024024ebc0096080d23b000128804008038e305aa68818601b984014008022030756148006083c38500017080420800c950085b480464d1a8000780231f000cc080434f0028f8804808001cf16e2e8800e,
  0x241c0800300804973029658806c08002e70db96080200f4060003608001af00938c8054080374900442480640800fb502742c800c08000b5080044f02e3ed001e06699000083a80a0004c080ccd1001e18807e0581c4009804d674022230d7f8002e09606c004e253260004e13446c00bc1610b4017e04fbf0007808038c5002b2080fc0811557000fd8803e023eac001c08000b519ad6c801a02fcc0000662306c0024b0ad4c001e080022327e7508028080001d0f3a2080e00454a0003008001cd0492408034080099b02adf883d44630d0010c08042890020888014080152b0f9490804e0801efd17c29480340800161032ebc80440850fbf000334803c0800b030146cc805806a2cc000e05f02000520800293014ae48032080009701f23880040f5b50002c080078b002d88802a39d0e40132080163901a900834608027b3000c24800c080032b4ead048044,
  0x6e6814008a357648000608e126300006c819a08074150045c88036b62d240012cf7b280066199334003cba1dec001e080321d0007e880480802e370038a8803a0e304c001a080016700f5e0802e0692ac0068165944004003a1f400027a0c9000040802db300be08800e08005d10027a4804608002873901808042d361f40188080815f00dd2c808408017bf154a5c84669e5c0800682a96980030080007f02e748802808000bf3341b8800c077e8000840800773068e38802c080163304fb2080fc0800611493c4880a248f41c001c080004379fd4c80184ec1bc000e080059502d760801636db0c001e08200c3000168804e21a8e4006008011691033ec80a80815da900072c81c87189bc011002047c00a0053afc000c08005bf0040d4801a2167d00036a3c874025e021ec8017405d20001ce1872bc0046,
  0x8006ad018db8801c8126d000661a9afc006c081c6bb00012c801456be0401de0800d21002b08866e02830400540a1dac0018080b1730032cc8010081056700159c8072080011b00e310803c080042d004e7880240801fa507bff080e03bb7b00024020068000cc74c5000a22c63b400646df4dc001a0800607007f90801008016130072308006080652f00099c805408000971463048032104068002e0800e27024054807a08018a700bfd8801209e3cbf00001480540b6cfc029e31b4e003bc08bd0800284a76a8004405e1b0005406d2e800ac08084650009f0801806b6a000b008018eb012740800a03ef4c00620800d79350e18801c0b3d30004404aae80042080081500c5a4802e080052f15b6e8806e0753dc0012080bafd004eb8807c0c447000483cbdc001140232f800c00848d630000d8821c080033b06af208372,
  0xbb7c800be09b0940006a1dd80009809d815d00001080109c10b001b23b89ac004208018d1028c8883f408045f500ae6080d402a478015a6d9d4c00d2080064748f060806e158a5c000c080101f00a2bc805a081a1470011a88018627ce800ba0752ec000a0807dfb00690080360800a570078e4801e0800095080044501c42900bc0f40a0000a0a6b24001a08001a3c0c9b8805202682c000e080017f01e268808a03b504002e080006d13a778803c05ffd000024e7b2c00367664800022080468104bfcc80020b35d8001e0802063070f6c80ac08000c53964a4808a1cfa700390080006508000d302d57103aa09dd34300001480d008012b504448480540800e6b0019d4801a210aa000227617b4007a086ab01000058803c1f1330008a08001510800265024f15006a8186b800740891387000020802803123000260804b1300045480100c0c6c000e,
  0x80123705f4c0804e9e046c007a08008ad061cf0806010cc70006a08001df5ba3dc80f8089ad4011808008050129b480c608003d708004d500735102de30afb400c402178c02b208092990044e8800e08052930059cc805e1701f00090080f5db000bd0806eb46ea4001008309790000fc8042080019198f370802c080aba7000238807e0807d030006bc80100c491400140801565001dec8012080247d1226f0803c02dc28011a800b4c00e80f24e4000204127000461138740078083cc400620800377022b1082bc03c198028a260e7c0138415fac003677dbd8001008002d7404988803c081dca5000270806008055070002d080260800dc90d6504803c085fba300007480520800371080688800232e3ac004608002bd1274b880240800d3d009cf080680800d011519008010080d873001620800c5aca08006809c36800540802a01090eb0800a08002e3008874801a,
  0x80139f001a78807e021ed40064bb5ffc0044080108500104c802a0807a4b0002d880100822ef5000528803638108400aa08015b5068f4880282ec7e8001208007e10364a480084e1de400120dc6300034204798002008003ad0c5c1880340816249000d808092236734001e01b760001608339290000fc803c080b345002604809c08046130011048050af088c00a21dd62000167998cc0042080011502fd30801a0844b090000f48028082800d0004a480ba080332b012a988288230fe803980801855002c6880425e48dc000402c85c000608007bb002160802671482c00529ac9b000ec08008711db6b8819c1af8e0015e08088030002ec803a0801b250186f0802601cb1c000a0875d67000030800c082053300115880080801253076bf8801814c8a8001204fd6c002208000ad08002f90157b1006808000590d2a40800c05ddb8000a08089270115bc802a,
  0x5bdf4c003e08175810004c0803c080215f0025b8806c08000291024d0805208181d5000d74802608007ed0e5100805402b348013608000fb160ca480740815f2b00017c800c04e04c003c0802f270024ac8034080401b000ad4803608034f10223e0801a088947300014c804c087313900003c80540802029009954800820ef94001008200290005ac803c080f305000f0c819a081b09d001190816c0a72f805a6033c3c0002560518008408001f303d06080c008688bd0000e0800408019a3001668801a081240700027480a8080010708001eb038fb5002a080cf610005c08058080384100657080201e8cb0002e08011e70084e48072711a5000240e422800d29b8944000208002bd02e76080120d0ad400640804bb300099c802c039074003c13b644001008070bb0014dc800293bb4000660ace94000a080061f3c5d60802c0841077000088800c735050000a24066c02d20ae2780600,
  0x8007eb4609a0802208277690009fc80d8096c48100002480200800cb500786480040810d35000c3c80060805d6d002d7880447a3c50001634380c001e02f058002a0327fc003e0871663000088801e02a284008237e1f8002408007e1003cf0805a14058c000c082c9590002dc804e08081310170e8801808008e1240ca880d86033a8000c08009c700a77080b6029b3c005e1c6188002a074f7c002a080022d01bde08038080946d0016f0804609bde400eacd76100060656010019208002b300927c81740cdc2c00260800fd90904e880d6080028d028434824e2915b000180802c0f012bc080040c51d8001a08600eb0001fc8024158d04003c08004272bf8d480240800bfb008f5c808e65436000200809b1d00a420803c027ae80046136e540030085f8e700015c81c8574344007a08003a902cee8803c080220300244080787c14b0000a,
  0x1a61000148b48d800120800e170017248030171e84006601cdd8000a080038f014124803008000df08009490123cd001e091de80086080a41d0006748042cb25c8000a04ab1400900802e5b005b5c80141b25dc001008006070857dc802a0801a8900415880600804219006738801e0805cbf01c74c805a6f80b8000e3a4a34004c08096a7001d7c800c61bd2c002a08004eb012be8852e0800419115c14c46e022140002a5d92ac00b008003d100d354800a7f6458003008055850335e880060802fe70040448014083621500005c800a0801633023850804a01d14400545f5d8c001e0801f390220a8800c0800a61032bc08006080009d20f2c4802a08008050067a0805a08012bf0c4d44804603d26000260801ae300710c80361f5898006c08112ed00121080660f22ac0018080044f02835480ba09ba65b00002080300991c003c047654001200800053080020b2d46010210,
  0x80871d0047ac802a204b1000f80804ed700038080100548a0007a08000d30ea40c809408223250002c4813808024410668648102084805f00045080aa024efc005a1c1c9800880518e800320224bc0028021d74006208005cb00b6c080e43145e80004026af000cc0800b6f0820f8800e02956401e00f0bbc01200828885000b2c80460800b7b033bd0802a0568a40044069eec009a080a9d9001e60806c08000b32df978836c0800065080027705f13100480f4ce0001204d1e4003601bc9000245dda28001408001010321a080060804e3d0048a4802e08001152f4888809812c6f800122fd94c001e0801163015b08801c08314450007b080020800a8500256c80780865c40018ad31dc00dc08005d5002b1481d6080132d0018b88402284e0c02a01091fc001007449c001a040870000610000c50e79dc8094080aaab0002648006,
  0x7f4ac001e0801105084d80801a0801bd90e1fd4800a0800b9b01daa88096080015108002e701b38501220802c17075ae8832a080496d000364800608039b3002318801209b8f400160803533000be8804205af3c00267833e8004208c26b300005c80240bfb6c000c08068d100395c82c208000830a8f6080860805ca700151481fc1182e4000c080134503ca4480060800c11004cf880141547b0000408b1f0b000048808a01e3fc01020808cc50001b0800c0800af16020e8807a32314400821c60e000d40800119011ed8800a080739f005d3c809e080fef30053f880e408213af0000a0813e08004ff00590c81141f6414000a03f16800680a3948000a1a945400c80813a59000cc480cc08003fb0251bc80fc0800a63014b9c81e00e1b6c01320800709003d408034024cd8001e080064905c1e4803c08014bd041694808a1860f0000c080040901aad8803c0800b1b7cbc00800c08009a9001ed88012,
  0x8001751af31080480a52a0003ecc8b4c00460804ad50006d88254081cd830005f0807008c010000c17aeb8000647de34003c080001308001910f5155005a080012576b240801e08010e701f7ac80480801f4b00ff6c80440800d791f5a7c801808043eb010d5c80461db2f000500801d5d0896508018066d6000781a5bb00016080007f08001850236f50084024f3c0002024938004e29c204005a747d5801b008038e100d01882160811b130006dc802208344800060aac340014082d4bd0003ec801603f9a8003c025bc0010e08004c71fbef482480c61cc01320e2f9002ecc12738000c2f6340000828a3f0000408004bd04c6988014080202d001480802808000b308001a503aef1001a08003cb023164802e083ed79000060803802b430000407add80026113c0c00062b6ed0001e0800029236fe4805408ba9a700001c804212e57800d6,
  0x80e61d00018080560800ddb001474804c0800dfd020c4c802008002a500a0cc80101bd2cc00244890fc0068080006d026a94801608000c55b0f6880080800a3d874ca880103a13e800240801139019320800210bcd40048080038b1848c4801e0801655040fd080600800151ba5270804807600000f0080bc23000160801008000df70f2008018071cd0006c6771180224080252700085083a2832244000c080002b08001753439250022a3edb000780bd4e0004e02e5fc011603b768018008044a1002ab8803a1c263c0014092783b00004481420b0d48001208119a5000594806608001b108002f90202c9002408001c10096008014036b78000a0800641689214802c08382d5000184801c08001cf080038b009c3d409c040af4001422cbc40018104f0c002a080003d08001cd27bfb1003008f7f13000010806a0801229030a148024080443f0012b4808c08019db00ed0480badad608050808016f901d1188084,
  0x81387f000eac801a820da80006080404300053c805a08039a703dfb880124dddcc0028080114734196480d2083cb3f000570801406752800a208002f91052fc800abd1b90009608038d5006d74813e08296a7000d3885520800373106ddc814408064390003e4816e08007c340e840801408001070328e8805a0cfb0c001208013c3006dc08010080001f5aed6080560847da900049c8012198cb00040080297500afb0808c08c3a80042080040f08b094803408005090ae4d4802c085954f0002a480ba08009ef0d7c8080120801c4504490c8004ce4a44001436861400580801bbf05d264806e0515e0004e881c540028cd020c00020803ee702ef90801c080041900514880200802ea500a9d8800c080184d00b1a0806602c50400061b1e58008e09e010100000c8002aedd38031205008c015c037e9405860800115251940801a45eddc001084f564001208065390010f88024,
  0x3b2a4c03d4080d427000ee480ea08008c323da30801e085643d0000c4805408000e30c6974801ea894f0002425ee98001013cb780006080556700cbac80e608000b308001cf0517710090081a30012c01cbc8007602f67c004808082070162b4801a08ff480004083998f00030080360f4a3400180ef214004e08419800182f5068000e080146f000b44803408000bf0800119047c35003e02426800e207d2a400a299d1d0046203d8b402820800c252744288008117cc800125415dc000426dfb400560825165000320801c08000fb05b75880321bdad4002a2837f000be08007450a2b348108080230b001cbc804a0800e95001010800c080786d004448805a027f74001608006a30031f88008080240504bc588012080024b029c14802a3bb0f00012020fa4002a08002cf019708800a2860a4005c01d4c400840302ec0004,
  0x80095905034080240205080086a6756400400800e27021c9c80e01cc1bc032a080dc9f00419880880801069001c3884fa080130d00104c80120b171000b2152d9c0018080141b00b12480381245d4001608000950c7b00802c08079c90032488028083f6bb0002e880300867163000138804e08001e78bbd5c802c08061b500077c801c418f8c0030080058f0aa58c8002080015d080031303785900100801e2b01b13880423bf79c004e07ebb800200353480054022340019c080017517d4c881164bc19c009a03769800de08004a9d4ef748128100001385ddec803602b55000220873f1b0001bc8056080c0b3003bc080d20814719001b2c81ae6f7a4000360293dc002a309a80000208000f106a00c8010022404001808006650099e481e65279a00050cb0cc0000a0563dc002431b0fc00860800347009b98806408031990340508020bf79d00022,
  0x801e6d001a808010080154907abe0800e02c5fc000c081c26d0005bc80ae08005d10e0ef0812408057af0024188122393a64004848e17c00301dba3c0030b2930c00401000740032120b5000287d97c0008402e3f8002408000b528e1508072080010f020c7c80123900d800607b69d80038195628006c08012cd00f6a0808e0a2dd4001408da42f00004480360a343d300001080b80800065080021d02d6c1000c080824300e5f887d6080028700a924801602b3b000069837b4002a08008ad00c21080a8080337900a920801808002331b51308038080018d03f800806408021af03343880500800c73074e888022130c140006081178b000a6880602832d80026057a040088086636b0001d480027abc7800180800257d13458800659ae0c00183b368c00420c99280004080384b033930804a6129ec00040731ac002408053ef00ec4c8006,
  0x8021fb02ba78803c064600002a082a2c500033481020ab7a8005a080275500292480182b6fac003004b5b40034080da1d00270c80c6c765f0018608001b700ac44820c01a1640040081cc4f00024c800e08000ad6ceb30800c1901a800123e654c00601117fc00481cc154004e08001b702bfa8800a08006f7005034801a09fd4000a8670c900070083fdcd0005d0824801e68000c4080011905920880bc8f1e80012a08009ef01980c80720209280092080205106728c80480800c1100ce1480240803c5300158c80360801a0500a220802808005030054308014021758000a080b9890022bc803c051c2401880bb911900000480be027a5000f6081f8610017ac8104080091d002a94803a0846beb0001f8800205021c00123883c000040802195004c0880e60800b9905061480fa04d268007e11997c00e608000e50800107221fb1039c02c348003c,
  0x30e00006a08007c34d9ebc808a2bb1f800625f215c001e10218800f408231b5001350809e0bf0b4001e475a9801f62e281c00ba08003d1327fa881764e4bf4037e01c7b000b8080007f08000bf6f510101f43e94b800100b08f800020801ec500b50480580800d21006d5c801a02287000460834fed000234800801e2cc002e080042d973248803c080128f003ba080600802441027ea080240859f8000e080055100394c80720b6fc8006401bcf0002008010e7008390808a01a08c004008e630b0000248006080089f6c135080b00801069001750802e04f77c02fa08000492e7c40814c4799980094080bbcf005b8080802f558000820800061080011b02d0b5000c0800e210040a4808008008a50d044480a20802225000ce0801012cc0003a20802f57005a9c802a0801381009fd8802c080f0470066708088080963b000f00800c080191500a4b880260800eb100337c8012,
  0x1a19000140803cdd0007b8807818aef800ba30535c02140800043124e5481f8080043f8641bc801e0f59d0004a080025f01982c800c080c8ef0010f4800a05055000cc120ac800360d217400020800883001bf88054092a0a9000040800630fcdc001c08071f500bc4c8020132a0400a80801bd1003004801e08000fb036c10814e08000ef3a68fc826a0800065080017f069b41002608004cf01ac5480060800481436b5880546e81c0038e4fbe0400f0566ff4005010d92c001e0800e210035c880160804d290065f4801408385750000dc805e080142f001848801e0987b400360800017080030112693100560800aed005464807e08004630230c8800437518000780b5350000e080db3b00013480060800397034bc8807e08129af0000dc80180800e6b5089b4801e4c670000220800053080041b02cb2d00240379d400428511f0002676b02c00c00800053035a34800c478e940006,
  0x8cbef100005480c03933fc00da137d9800b418ffd0043808005cb3354e080840801fe7002af8807808000d31d76088052080245f005964802a969db000320430f400421265d8007c0803e11001ad0812608000670e0db481743829bc005a08023b1055c08804e039534001e022890001408039fb004648800c08009e30054b080460800335621114801408000b3084ea4801803adbc000a0801b6b05dfd8801e08048a1007e848056085940100005080041f4ef800e408001bb33ea60802a0807ba1016014818608030c700588082f40800a8101c548819803b2f800200801b73028258800c08143fb000170800c0802cff000a488018d76d98000699c8cc0024499a44005a080098502c74080340800c2f01a2f8819808011c30451c881ee4d9f8c003a0802e070103088032080071f446c14807e0852eaf000188802a0800f590492dc800a080a7290004b080080801b91006500809a943254001e,
  0x80b00500b8bc80187290b4000ec32470006c1b14080004081dae30009f080123ccb4c00380801e710349dc802826b29c00060a31a00042080006511e644800c080c739009bc480b00aa68c002a08005fb06c9d08016021a7400381f8c5c002e1c0f380026080c59f0037e4807e183a7000700800133080023b0aff510054088c4b30000a88018080307d000d38811abc8374020002cb8400be01c42801f40800683bc4a40811808005bf3df4d0828a0801fb501f51c800c08002bd072a5480180808ec7003e2c800a03f96000e00801f6701442080d2099e84002abbd8b8000601b88c002803e904003c04499400260ec5e8001622617c00c6601a7000360a0c52100000c82ba7b82700072080463903c73c80280a46a3100000c8018080377f00069c800e08013570884b0805811c880001e8c7b340018042d5c0054,
  0x3a5e400424a57d00026080a9d9004c9c801e080214900a2b8801e087d11f0000d48034063d1400080844bdb00009480a00800829a2f78c806607594801b8cbe68802f808002a508004eb00f28900da15e25400100800aed3d152c800208000d3040ab080183eeca0001e6a60ac001008009590025bc8020261aac018418b49c0014029edc00ac080028715c45c81700838baf00008c814e0808c5d002b808032065c9c004e0802ce100188080340802bbd014868800e080033708003ad00db65003c7629bc000a0801c7304adf080900802b130011108006046734000e03e6c8009401a4000068080766f0002b0802408001a50edd2880c00808c6f00083880dc03beb00044080416b0006b8802208a9c5d000024822408056150003ec8418185cf40012081cf150000a8805a0800b2905ad74810a042e8002040800c5f023a28800c01ca60000a0807187011cac802a08018eb007a88801e,
  0xc16d80190495a98010e082c3fb00030c81749550d40056080824f000d5880360fdf2400240801af30189c48004081ca69001614802a49cff80014077320006a0800a9901557c8032485fa8004608263150000b48050044bc400ca549ee8001a082a4190001fc8196080364d0097f88092080625300521c801202b18002aa7f5954003e08022750f7f9080287d946000120800dd506587480480807b9b000c0c80200b8e8c00e4080e8e50004b481aa0b71d000180b6ea0000a085c2930000e4803e052c900006082320700010481fe0d02c801ba08011272b2324809cb1663c00cc08003f1080050300a41d002a0ea690006c298ba8005c04c0a0000ab64ad4000e08001f308f5f08040081cafb0018f080264c64a40040080044f1ef18c80183780cc001a0801ad514be80804ccba0480062d7c894013625963802b2,
  0x31fc74000c0800ae75e8594801804394400c6080349d002208801e02a39c0026080018d03d22080460804f91000c6c801451967c001c0803cb50090cc80c2145b10001008000c51d38b080603c24f0000e0800eb10046fc80280807b710018cc80720ca200009e082ce8d00006480ca0807be9013f5082a808008ef0d892081060800089276ad4847007de9c000c052ed400061db630001602af6c00480807d0300ed248032a05d90004c0411480036080013d5ea1cc800c24918c002408009e30288fc801208007db1b49f880180803a6303e80880060f7c2c007421833c001e6dfa680024080033b0390808040813600004a080026b080033d00c525000608537cb0002e0802e080023b009c548012085c2190000608038080073700e5f0804008000e90800241051ab1015008045a3000b7083b60849e110000ac8060c53e9c0054035a4401721e2a480012080b0e10001448026,
  0x800449087788801c08086c5006b10834408152630024f8808e06dd9400d4af6384006a080016f08e9b0805608001c102a08c805e604a5801620676bc01520443e000364e7b340012080014b080058f016e71008808008f50024c0801808082bd0128d0803875eb60004c22e798001802ef980002082342b00008c800409b8a0100000c80261a470000ee080006d08000e517be850072080fd7b000e40809c600978011608004eb00520c804208039410018f8835a0e229402940203bc009c08008c30f17a480040801ce1094b54801e0d770000d2093f09900000c800208018df004558805801a9b800260226b40012080032b87adf8806a6d1ea400140beeac002808003350a8ef480604524b40012dac6e8000628634400120261a8000602a7140036080045d061ce080240800d2b02dc188072068d0c006c080021db85aec802c840fd40004,
  0x83166700005880302c8fa800120800b1b011d7c8024080109305114c80360800107013c7080e20340740042080003508001f763f3a900a8080f3d100010880328e666c0024283e64004008002650ffbc4803207ef880042021be4001ed022180006090b1401c008002d76a57a48060173d5402a80800f9500901c80120c4738004c54def0000e081dfed000e148060080131900391480460808b57004818800204955c003c33ac0c00cc07e79c0040080040f04e75c800e08005d5006578803c08002d70072808046080153d0011dc80da080012508001a50aab41005808009c70ecfd080565ed1a402680805ad300567c80fe170f0800300801db3002bb8801c021480006608afb4001a0f7280002808007610085b0801407f8f8005e100002b3b0d9c80aa084382f000038801e080493d00a01c805241d52800420801c2b0021fc800e57c2f8001c0800209074c40805c,
  0xbddf0400ae0802c4100068081508ac3e000960812c130001c4812608000e96a9d18803c1ad4d0003403ed48004e0974c4003011e3ec003c056d24002a08061550006c0802408001999047b8803c08131ed000c00805408015832d51488006080149f19b27c803e0800c3105f2d08078080c56f005aa0840e083e4c006a0633f00024080028d7e646880306c9d6800b4080004308001d30eb92100360801ac900dc748008114acc001e03b858006408001150148208050080047f007940801602573400f61d3178009c080110501c230817a08010bb27c9fc8038080163d1ed9dc800c0801da7004cf4801e0800dc9013358813808007cd0ffdd8801e3f01b40016060f6000440805219001fe880240800853002050802a031f2400fa0dc578021c08458570002d0846e0e403c004a378320003c037e6800460625440018334e54001e441b700014,
  0x89385900008c8030d0bbfc00180e4a6400120d57a0003c08002510851d8801c15ad70002c125168007001ad78005a82cc5c001444bedc0030223ba4001c0800a6f017034800208002e301ea40802808004fd00ff90801a09c2eb700001c8018927644001008001cf0c3ccc88d008004251368cc80060800025b9ab4080080348700022264a5c0006080015d34d220801e0800089162d8c802008001b10090c4802a497ad0004808000df08005090252810060080c6cd0097408048054f70000acc4f2c000c080cac30008dc80260895779000058802e0802c9f00a704801e0e4c6000a4080276d00ea58801e080017f11224480280b5a6400b008012b30017248082080899b001ff8802a0827dab0008ac80080801db705b03480dc7453a4001a28df1802340a5970005e086669100015c801208003d156e5f0802008001d300fc1080fa0868b0900018c80243e32d4017c,
  0x29983000dc046ab8003e13cdcc004c6e2e540068048e74000a0325e0001a0393dc004e2135b0000ca8aa980030080c96b0011c8802a08000c708001a3031aed00160833eab000108800208006a10072448018083f3d900004c80280800335014fac80420800b5d08b59081c870044005e4080e43b0003b8820a08055970024f480300822573000074804008014a10039cc8024a19d6c009c0c6dd4009294cfa000360800805021f04800624f748002a0806f830032fc802a08100c10002c0801218a69c000a815bf8003c08003e5080051b00bbb10030095010006808003d108ace08004080013302fe9880540b985000120802a5f0754a4808a080064d0099a880180800fa1002d4881021ee04c04da168570024c17059800080f15f8000a4c161c007459b954000608001f3007c60801808005adbf7eb0804c080085103d338812007c3380002,
  0x80136d001a1c8024080161b00cdec804805c63400260421d8005e080539900366c806c08001611cf674800808251090011b480540964f400c608016cf144010810c200fb8002c080602f0072208010080044900eb8080500825fb10000e0800a1aa294000608018e50027c0801e06b04c016e094818002a0800b658c7b4c808c08009fd0025b48408453eec028058178400080c5bf6b00000480a204a018015008006f70039f8806474847000080803b81000fe08010080480b0008408068146e30000a2c451c00180e8584001e080024b01cb9080780570000014081e07f0003c880100804789001ae880660800617193c14801e0a0d7000080801393001420805e080050b0030b480020800481006da080103ea6c000fc080058159b038802002a98804d20800cb5006c2481b008004b101e4748014082bf40082080063d263bf8801208020a100389481800a3002700000c8032,
  0xc961e8001e0800503080064900600500d0080b01500078c800202505800580801a9301783883380801d890703e8813608c7cc0026508f7000c00809199000290807008000e5074250801a0a0f98700001480ea2a8e4800a0026088033c020e5000ba0812e39002304806e01ace000360fb21c004608012cd0054a88048144168000808c3f8008208fd675000054800208e4cbf000040803609b51c0006099d88005e03e5a4001ac51ec8000408031c306753080363213cc004e083b4eb0002588014bd2360019201f97c01b014722c003c87fdf400066e85e8024c01cb8000d8484b10000408000c10266b880560806965003d4c828e08000e31fe20080700d2d20006e080018500c274806408016bd000b7c801802b92c004e0807bb3001dd0800c11bfc800243c82500030131490000c046c080066,
  0x801d7b0011ac805419c68c0168050f0401040265240084036b6c007e01a88800123d187c00f6311d58001c72a08000e4062a480110080262901d5e88336080e89300453481f815f124001008017a5001524801e30dce0000608061f10006cc802c0800b650018d480421c7848005a0511e4003a0803259029790802408015c1006e58805a0207fc001e0800ffb0c3d388030c0acc8001e0806b9300194480262f2ab0008e10ebdc000c40a8a4000608002a100861080120d559400e01624f400d00801655005ba4801408009e304d2c482fa400d90011a08cd5e90000748006199ab00090154e500064080075501fff88072080046301095c8018080150b00135c808a0805e1b004380804e080303b004104802a081aa910000f08018a421a00024080273700070880a4080004708000b3065291000608052bb0323fc8004c15edc001a,
  0x555200016080022d006aa482060800337080085d00600900de08114d30000dc8016051fc0002a08016af000aa481320800f47005118804808002dd08004c101681900323af6840010080005330fb1c802c0a8934004608059ff0003908098080023b0090e084784edbf000ae0800e57137634804264dcd0000e08007f70bc4f480301bf2ec0070100006b2402dc805008001b700e954805203e6d0000e08010730940f4802e08e2aab00001880060800a7b014dfc80260800ed11f4ae08042080bcd10001fc803c0806d7f016dfc804e9646e8003408022310082e080b00805cc301f7c0808e08010a32c054481220814d79002b60805201a3ac006e6902600132080025f05b93c81ea0800281af372880da080135d007d54817402ce3401ceb71b700012080045d3445cc80288a968400300997a4004a0802519002c48804c080065303b370801a32fe04001c080293f09c7ec800607b468007e555d8c0018,
  0x349b64015408023c5000c24803613a130002008040f90091f080360800c5b0c685c801803d9ac00547773bc001208000292a4018803c0de0d0003aa357d4003c10559400027a698000f40837b07000048807ec8661c0356080010f080015b018af1002808553150000608096091ecc00728f7f9000fc0809cf1000348801e080184d0e09ac805413602c003c080098500aecc8132dc4808019e080045d003ce4803602e710000208413b90001548072082c4d3000188801e0800b158a24a480120804ffd00033880067b1d8c00100803e3300135c800e0803c17003e20800c541e88004608029ab03cbf48152772e98000652e30400dc8fb28403e4080016101460480020801709000ec880b408024c5008060805a0e8d54002a0801183007d0880d8080391d000898803a080538302ffac800c2be9540020986a2c000c07846c00400fe4e40032,
  0x815cb5002f48802e080048b269e148074374bac00ee1de2180006080a05700504c846a08008830a3388802a0801fe1011864802809630c001e080002f080007f37a119003e3b0b9c004608000590356a08246081723900011481800689dc002005a08c00180bf9440028db5db400680396640028a7676c00540813c87002a54809208064430256a880240801169014f20809c05156800460801ec701665c80181b4bcc000808004bd0467d480520814813001ea8805008000b5080016f0a9e6900a008024bb02b7e880b003ab8800de01fb4c015008003550483f480aea8740001aa633694006408010690026f480980c6bec0046081fd4100025881022602a402ac08005150224f4817a08097d9000348800c08055f3003b408002080004904b454800623e3d00004041b080096082f59f0005f4806808069c10020d480a008394bb00006c809808009770191a4809adc4f580032,
  0x89118000e08055630020248036083330004e080fcfb00044c803401e804003c09814b900000c801e080bdbb001a88803e024f5c00460800bcb6b15d080a80800e17001200801e36fa14002006fa3c000608006df737918800447d4b0013a0e6ad4004c0800151b6ff4c800808099cb00505c800622c348001e080403f00068c802adb06c8004008000ef080015d01d2990224043cd002c8265c20026621b11c0016701b38003c0ab9f000f05b59f0006202614400040800b11004644801208002f90857a0802008c5b1500002080841600b80042080015108001b110d1dd0012038570005e08011a500597c804e0800685019c08800e0d846c0040085033f000054803eca7ec0009008021a1001520802e080033d080046900468d003608211c7000648808a2908d400060800d8d00faf8800c2000007aed6208020087482500002080d08055c0002c04b8a80030,
  0x153e2800061989cc001e0801583002ca08002d37b9c00160801945011310805a030fb4002608f4d00012d4cf6c00160800c730023a0806c080017b0d7ef88020098be800f00801fa5000ed880cc0a81d00082d9149c009e45fc1000b40552c802dc095875f0000108010080006106261080d40800251017978802449a5a0002e081f60900162c801a0805399000550803a0809e8700027c800c0800d1f00486c8018b630c4008a08b140001408014a100816880942075100096080016101557c80120846cc30004208020080065ba7d6e0808ecbd834000c080035b0080f4805409a91400187ef44400141995f400100800557016e9c8056080013302416080b4082cf870000688040048618050a20559c03ae08003130800371009d0900500800a8103333880540810b890001c080300800053150f20802401b7e800660d3cac00160820b910001208084,
  0x895f9300002480323ab2c800b81dd8b800060806023000d8c804a0800e710ba368801208000590800095041dd5000408001010265a48038028bf400a208044bf00795880100800287135ca8800c0800043080008b13e0c100080908601000010800608996fd000034801c9437c4000608000b505e4a08462057b3403240801319002cdc80120800167016770801a0800409009d9c8054098e64006c080027702b0ac803c070c240022279b4000122b5e04009c08000891835c4802c080a98b00040c80127c72e80030721a9800180260180070184158004404e83000780aba000070080014b01d16081be01e3d40054081402100151480400b463c001e2dfe40002a080ade70002948044080116303dafc80a66343980186080017b06cb6482249c9aac00700802cff037f44800ebe2fb8007008545801c4b18660022e549c8c006c0727b40022,
  0x8001a52bad848036084237f0001208006059c4c0026080059306a618803a042cfc002a08027550006c08012080041900648c8020064ffc0010917bbc006e080161b1d27e0802a10c9940084080274d0fb1dc80b21e10e000141158280054080a87d0038f0800616b304000401b75c00ce080009508001c90ed621004008018c7000de080080804c8d0134b0806603190400e29de18000fe3289fc0006080174100b888826a08002810174dc800a07773000e605b544001804752404f808004d59b162c81200803941002aa4802a080027708003ad02bb71002808056f3008940804e08053ff0005ac802a080157f27e2b0803001fc50001e0826c470001d4804e0800dd3047388803c6932a000023e6b84000a0392280084597300005a083f92f00011480240f1dc400120a002000780fb85000723c02ac004e0800067354b70800208012cd008bcc8010,
  0x30bad8002a081736b0008f4804408e831500001480460bcf70007808004a902b0208096081381f003ffc82060800139058fd880040326a006f0084f0000025ef9fc004e057be00048093cb0000c08066eb00116880122000005619b948064491e5c00300801f850342e48006080004f080007f2d7321400e0805d190002fc802a584e90000a080013752e39c805ad7458800140a4b000076080360502ac3c80b0080283d0183ec800a08195ef0003608008302a100070183c300030086e5f7000030804403f278002808000ef5bd358c03c33180000620802e79011bdc807c0801eef02eadc800c02c0940038b41e14000407974c001a080004704b28080360bc27e90000048090080079d00405482d0100004f41ba0c80164752480014080326b00fa00804808084f10031708070ba279000ea080051508e7ac84da082dc4f0001688192733fa400020800757004960800a,
  0x94b598002487e62000840803d3304fad8809007ac680004080094d01e090801e02f60400480801615082f14800e29f2a8007213af0c04421349a000360c84fc003e9edde8004c29586000025d851c001608016d3011d30804e0801567027b94802a0808ad700d7408092080006d08004d5023015000a4efb8800260803b11003e14802a0c9a1800584325e800020800b5d00993480343c09b400380800d8b05532484aa08006790167a8808412eb0001f81fd1b00010b8c8f0001e39ce1c0026080207d0026d8817a07d35c017408903c0046080062b72cc00803e080201100834480040800c0b9cbebc802a0803a1500ef88800c0decf0000208059ff0028cc801c080065b0065648038155bfc0010080cc1900057c80543a63d4005408045a3000ef4802a080962f00066080b008016db01d9c0803c1d6ca8001e08425ab0000dc800a,
  0x803509044960802808bad000c0082f1b5000150842865d0800006080594d00773c804c080055700e394800808010af00103c800c281554000c045f8c002808000fb0115ec805a6cf288002a08235f700008480080ea26c0064080094303fc0c80b408000a701c71c804402a224004808002e700dfe48196080017f010bc0803e165454002aad9890010e08023290192f481ea29e80000140800eb9008ee880285dc64800800931ac500002880940800359285a2080eab9fb140014081dca50001e480129e05c0001e15db8c000a080015100fff08030a94f10001848bbe000800537a0001e08024cd0041b480ee0800101080028d02d799010e0e1a4401442bafc4006e1160f8002e0804ee900039c80540802a6b00078c80420804831001440802014c800003c09b70800760800a930095dc80aa671c080004080038b02a3c08066380eec0026,
  0x8001c101181480300822b2b00060c804a01fcf00006027b2c00221a0940016a1a68e40268898f8c001e07dbe0007a0225d4013e080031d06a6308012153dcc003603c220002406aee8003c0c48e00010080005308000a3042a81008c01ab88003abac21c014c08028210015ac80f03e863c001232e9d80010080079d008268801e080060700264c804a8ecfa800100919d41000018800213432c001c08002230439d48018080328d0007a4803e080100f003620801008010f32097c0803e081490f0004f4802e24883801fa08004e101966c8024cbbbdc002a0800821565e6880be08008ad0238ec8006834330023a080e02d0002348050084964f0000f4801021fdbc00080800125080033d01afe5004608133f70010808012054024001e0821eb90005a084ce0814dc7002a6c802c19240c006011470c003c08cf4a50000148012063fd00018,
  0xb8fb0000e081d1070000c48010080055101a784801e08001eb00d18881f41d1cd00306080033d00ecec831210b620002a744a9c002a0984f8000a1a72c400180832a6d00006c8056084628003a0800dab004794801219f05000b40801d75050c5880440800fb5017a808052027e34004826a6fc001261708800362fb164000e08b5e000160801237016224805c5414fc00be0801d9f000fc0803e088583500003480d0080dd7d0001d480060a78f8000208009c7005bcc809a04152000c808032f9002a10806028b770005210ac6400d208064850002b880380a7db800660801dc5008c3c80721465d8012c0800c95024470804c08009d913b25882a814eb2800580800841001c38803e23440c00580800e8f054324816e0802b3d001830804e12353400080801b5901becc805a06a270001815b7e000ba080aac0154,
  0x814b000b408005e727d908820409aec000320c38d4017208015f7000ac8808c02eae00004021af8004409aeb0007ea44f0400180800347009274802a054310003c0d0ec8001c594ae0003e1d220400887349ac000c12e034005008018d101498c805a080089b0108b8800a1ef6240066083228d0005b880e40805a8500048081d608024af000eb481f00807a9b003bac833e24f6e8000c0801271319a2080580ee590001a080d34b001f9c800412ac44002a0800b5700726080020814e67001d5c80160801e170018f080120371c4006c080b8c10001a480d408040db008c84802e0809445000cf0820c081011100030880123ab0ec006414db4c001e08078fb005370806e029374007c172e54005008f8bbd00003480304e3e0c004808001af00d2ac80d84a9e1c00167f15b000d8083febf0000c0801a02bf1c002e,
  0x800e9563e700805c01b938003008664ed00002880580466080006080486b01806c8062080148d31cda880700800b930014b880240801bbf00a1408018083eb000b00800089a73ff0800408049e10009188024080d2a30001e08002080040708c284804c071a6c00241d8af4001802073c003c0818c9d00024c84b008006230838d4843a080021d11c6008034080007105848880060805f330013bc800c440dcc000c01b6e40032afd488001603633c0026089b1fb0000808078080eec1006a70800612d294004208072a30139008022c7b87c00540282b4000c08143fb000534801208015d70b110880300800c9505539880080800a9f902368800c3a1fb0003c02b3b80034080025f033ff08002074fbc00129f43e8001612fe34005692509000f40804c550006d8805008003b901e4e8801208002e30318c4803c0801885008ac48094bb42d401b809a96750000148202,
  0x80afab00294c803e1fcbf8002201c38c003c08000ef17b35c800e829db0003a07f6d40044040a5c000c08013ed0e045c80842edb4c00760b7a9800200801079191db881848613c0006c3704b803242450a003260812c490010dc803406fc8401d60800fa30fa640801808022ed019090803008185d100139080240b580800181fade8003c026240001616e354006c4d973c003008011fb026304800e08006530074c0802406119801120801d7b00084c804e08165b3000198802008009f51b8db8800a0800cb3004c4480560801ca504a2b8801c195900016201fecc002a08000c108001392e672905960805c7d00614c8108080630d00f134800c0805f7700b6bc806c0805dad004b44802201ec48006c131fa0006c080a18003e08016eb0ee354810e4ac81000340803059001ea8801a080bed900628c802a080023b0b3ec0805e08001b108001c904d3f50042,
  0x807e0100cf0080320800529081c14800612839000720819acf0007cc8078080aa3b00073c8010080b9d10002f4805a080017f04a3b880500800d810037a88078081b395001348800a5082e400302a4e54009e080ef270014788058819e2800182225580254080a4d10012e080dc08057b50005b881763154e402582c722c023a080049d071ac8801c0800f0b00816080087e5150007008000838236b0802c0fda38001c08001d308001f70555610012080ac39003444800e08010fd103d60809408116c30004f880265047040028080321500af14803c0a6b6c004804b69c00bc08008efb03bb48034054fe4003e24bab8002208568f700018c805a113c4001c408d92802b00946a7f000018845c13c3e0003008003e5009b408030100000b449b2080a40800313007bb880060803a5b00cddc80365af260006a08000f1012da480260805f27000e00800c08000ef0196b880fc1129f00046,
  0x8078770064808020040240007c0482b80050080067f00590880180ccb0800f001f9a8019e081e67d00083c817a01b2d80414053740018c08034190584a88052b2fa94002a080009501cd7080120600b400260801d7b001f4080727286ec000a08005fb86bbd88054080335b0037208060043860003608000e93ecbec804a0800053052f60801e08003e5009bcc80460800b9900b7a8801e526d9400241bd3bc003e7cfe98000a1014540012060060001a02647400283399fc001a892808000c555d10001c96ef88001802a9a80006c99834003608008ad40f23080ba0805deb00675c830001d7fc032a080018504ad18808408002510410a08002129974008a6fbdc8001608002ef01b84c823004b91c00460288900012080ecad0004ec800208019b500e608801e08065f300542c807e080010f080020b0181910028,
  0x2f2710001e0800e8f008e74801a0802047017840803004a320037c0801ead00a66881a6bf783c003008015050294dc805403d1d4000a080064900ee8080600774c0002c08530990000888006081834d00058c801605b7d0005a0a17cc0006081f0a3000f90800c45b208000c080004708002e7188c4100620800209559c048004080025702294480540778d400d408001afc413b480be0e1618020608006fb003e74838e080001d274080c0025b5a7c001e04cf40003610f0fc004e04f438022c096f60001a0c889c00d80803cf1014654801c0835e0f00018c801810b84c00084e299c002808000b3080059f02f97d001e080156b0237a88018080026b3455e8801e1d226c001e0808d370018f0804a08003df4e1a44805a080127d00351880340f14a000180802be70006f080c208030a3022fac800a080cce9001cf8803c4fd8e000603a3aa00078288a500018,
  0x29aa14004e0800a990021f080300800c7748b6108048080153d0051c080200801f1b079c0080220801a2f06ca8c8002080004f08001df2178990070da983800b053c7e8004c08006470b7f608036043c44002c080078d006f94800a087181f0000a881a00804045003248819204126c01f60c88f801527e5eb400225fa27000900813c750025508018035580006008000d308005930114c1001401cac8001e263594002a080191b0026988022252da40008022f7c002a0808d850003e081e420083801c4088170100005080040cdae800140800a935aede0801e080010f040ef4807e08008bd0705088054080042d08960080761c593c00b4080380500690c803e080136d002b3080460801a9300171c801809daf3b00000c800c0800aa92b2b7c801e080116f08cfa08054308c880054080e3630004508122b5dd4c021608003372a19a080d22fd3440042080035f00eab880ac08124130005a08018,
  0x80026b010eb0804e080004906980c8022080155f1e44d0808608004cd508bdc80486abf1c002208023dd03243080120804b0700036c806608028db05c2808024080b71d0024188050080147504c88880760800097041f7c80780800bdd06f03c8090100000708000b5d4cc4d001208195d100016880140800bb905b6d080760803e23047f1c806069f08400a4055e8c028e10000173a05408028080329f01a910800c54cee8001854bdd8003e048a9400e808060f50266f48198020b5c002a0801319018bb880020811a79000764800a9c8dc000600800011080013910e00100660adf7c003008441f500003c8020367e3400422dd5100084029a68005805dac800384189b801181c3578003808001fd071a98801c86a990019a6ffe84028212897801ce021554007808005998ff2ac80a6489300015e0bf174004c4b5724006c0800a9700570c806e0800f25241f788016,
  0x8003a108b95c80021b8f60004c35cd1800240800ae713f8008006080d973001374800c08016551b10bc80561f78f000e803a7a0012e0578fc00060802a8b028af8800c03c0a00022dc2cb40054097404000610f0f8002608539ff000044802e08342f7000240818cb5c7e800140828fc700020086dc08013d5062688805a08128a100029480a20806b570005d0803e7eeb64003a08038d7001aa080380800aed550090803608041090026ec800630ea88001e38e814001e0800b29031400804008000c106af80800606948c001a11c8c00046b46ad40086082b9f9000788800408007790106208020081d351000fe0801c52fc68001408003f119d900803c0863089000058802a08006490088dc80725175b0007244036c0042a2fdb80414030140005a74cf240028080202700174c801208005f30034f8806e08004195826f4802a55a498021c,
  0x80002fbfbf8080aa08000e505341c801c49d334003c0801f9912b3f4804a0308d8001245084400120805efd0024a080160990fc009827d57c000a08006cd010c5081201b9bd001400bd010007608007c9002d0c801e040cf8003205623c00900800aab0016b4803404de8c003011c52c00bc0698fc00be0811d11000528800803a028005201a07c03fc080083301647c81ee08000670527808018cac45000340820437000078800804a0f80018080d2c7002ea88030080006d08002f51052490066b32c6400946dd6ac0026080bbdb00b19880066d8e6c00942d5cdc0008179e54008a756cb00048080089f00abe081f608215cb0001ec80560800617007cb8800a0800097080015b0206c5003608003df0058088078080582b0012788006080025108002870340150024080247d01ac7c80540800bcf0062f4814c0804dd7011ddc840e6d0f1800f6080c289000dcc804c,
  0x538348000605239c004e080c635001a308184080003d080018d06ac9901160882dc0006132f100018496300001008001c108001f701b361005a081a9c900069c80960800f470ab300835a05277c0014080ac6100697c8042080bb090008e0801e08018eb0aad648052080033d52a9408054898998000801d88800880910f800200802a1d000668805e0c5c0400b0b9da8400ea0800755022a6880b208003c7037efc828813601400e08f03bc0036093478000c0e6c30002a08011390013b4802e0fcde000fc7096f800260311ec0060080bce100086c80040800ac12f994c803e084a7970001b8801808066d100e018801c143a30005a2c229c000cab39cc008008008f9002e8481ba03c7b000bc034ca800120804c210009ec804601fba800b60777ac046002e40400620805fa10073788162028b5c005e081dec10002b8800c,
  0x913ac1000014807002406c007a080b7ef00056083d801b9d0004008000c10a395080080801813008020800a08012b5012c3c802a08008592031d8802a463c44001a0801807002ad0802a08001e700834480466ee77000140811ecd0007888016080419302ad2c80920800fbb0a14c880280741a8000c0aa61000c8080103d23132080460800e9b03e034802acdd4c0001a080083f57097c8142124ed8009e08041e70086ec802a08013af0070e880a00800581007c68806e24ee3400ee080003d080011b10c201013e09a400100000c80320802615001b208006080297501d824805e08000c1016c68806e03713c0036055bb000a0080136707eb7080621508ec02980800e4b04edd483300800761002f94802c03077c003a080026918a2308042080024b0665ac802c08095b100c3a480780800e0900183480ba082b17d00007080100800ce30b6250802c0b85b80016049a3400860967c0002e08d272d00003c8026,
  0x800de51012ec803c0800097572a24806c0805029020e748014080195b0055fc801008000ef02af24810a13dd500076798c8401921429e000980809517000290800c0816ba100119880420800337045cf48036080c90500035880d60d93d400560800871020a50815a0800b99003084801e7dc3a00098029ab0019c07c81801941a447000b808949e100006080560495dc00fa0802e3f02c340800601ce0c001827fec40086cb7188001208000b5015a04800c15cd340052080041b8713c8801408001bb00b5308094905388003801e41801d8080001f08003ad15664900fcb7981001047c67c80060080021d008c4881380801085028c5882fa08000c10cf1b480100840ab900039c801e021e2800b60ed7c40064080534b024dec802c45c4fc002e080883d0021c0802608928b700002c800a080004f6b4120805c08bda19000028802201a73c001a08001cd080061700e151001e,
  0x696800076080032b17c73c80060ba5e800060881f40008082004700121c80069082a0000c080e453004948801c085ad1f000150801808004a90193e0803008046a9011580801227c534002a08001e70425b880540854a000360800e2100789c802a080006b83e6e080020801f4900f8e480880800805801504803c0813b6d0001d48036080f277001128804e1000043a93cec80144048f4003404d8a4022ec1476000fc08027d10058f881328f51ac003208025f7001460800c0804c2d0002f8801c22b090000e046a44006c7485c40108ac37d4036a058ab80150022ff8000e080015d08001f30d70cd0046151a1000747dbbc800040e82000018047fd000080800dcd061e408090099b20003008164ed0004c0803003c32000120807187003d3c803c03ab440040b67144006e8738d8003c051430010008036bb004770802a,
  0x2ba50c0028080139301d1b480aa0a0910009008006df0256d0802422a3a8001602cf7c006008009050271748002080052f08005d5003ef9002a0801f9900b18c806005bdfc00be01ccf8012e0b6f44008e42f0f006ea080a17500045c80b4080c0b50024b4803e888b0800720c653490000048024080328d0134ec80220849480032baa6f400600810229000704800a98b470007e14328c00980809c0100d48c8006084e929000058800a080358d001f44800c29aedc00020800e2f00cc58800637523c0084094e0df0000148018080671f00851c800609673c3000028805250ae3400300800cb3002f1c800e080021d2e151880100804e1903298880443fbb90008418d14800184b9488004c3bfa60006e0ecc8401bc087140100005c8324132634016e18e2b80046080019104ec2480120d6d2800da16dcbc017a03dff001c8,
  0xdbe6e800deb0a1d400420800347ba7ea8802a0800fd3010884808408079b7001e6c800808035b7000b6c800c080005903bfcc804208009ef0b153080300800053080013704fa31004217356c002801e7ec00bc0429d400a80802bbd024b448262141f9000120773f4002c08002ef0680fc800c3234ac0144d32e3c0202a89150033c08000250874388032227504000c08029690029d480162edbb000140804b1f0007d8800a08213830000e4800e9a2b380004050d90007e028e3c000e01fac8009c080307d053ce08010080050900c240802c07e4480004080aef5004860807e0df4c40068080dbaf0003dc819c024774002608000bf080021d171ef1016008000df090f9082480800577004f408324a63ec800c6053d0400901c3f64002e08011a700cb70801208575bf0000cc800608000b308005bf015241001207b5040006040710001808eb94b0000608026,
  0x2b11cc00080800649d64a3480963c93d002c407e2d803580800029060d088012083a11b000204807803d56c00260802d3b000de881e008001e70139e880e40e18500016219bac0008059a7c0034c0042c0054bcd0b40026080092b00347880d80800239014a98808e08005db06b1fc803c080017b00a3d48054080370101e2f48012080028d015348806c0804cf3000c308002b33d4c001010848c003c080024b37c3d48068081833d001fe4803008006070036ec806c08230750004ac856a0800b1b003268802808642bb00022880140800517065c00807808587000400800e8f11a570800e0868c5100002c800a080020b01d5e0802008064930153e081f803f01001da0808d0d0008e4800a02ef38005a080e25b0028ec8060084032d00009c802a080035f03d0e0800e82b584006a1922100012b65d4c000c0cb82c002a0800241043f208032080b26900106c80d008008bf00ddf480a2,
  0x80076100816c800e4843d002d0080de6d0001d08540086cf0000a1c70f40012082200300007880080ec0d800c4080015b9a8ae08056070bac0028080abfb003e948014616afc0028352c4400900809dc0014081c17b0000ac800a0800265025dd080120800d55109aac802a111d380018168d68005ccba6b0012a080163d0503948006140a30000e12e72c001605b068003e09f3f400ac01d0f400540802363001d34800208136f1000398805208008511242cc80140800d03807d9c83160800f950e823081e202c1a4000608000bf084f80801c0244f800c008a3180084089efad0000c0803e0801f0d002f1482860800101080013700fe8900f21ac0cc00420800fa33a7710800c0800dd5003d18800c965620001206cb24005408007090061cc802e080149f000bb8802a9e35d400480334d4009c08000a71ee8bc801209ee680036,
  0x8001cd062598809608046450003fc80b608179050002c08016100002b45e2a4808a01c500002601f34c035a0808cb100580080b82cf0700024be2408001a08000a790ab448082080e22b001170804e08008ad02b53c80021a39500082021f9c003208000b30f353880400807dfb0004c880c2080032b03f49c80160800a1302281880121fd3ac003c080d0e7006d14806e084c2000ba1778e400160800011080071f136141009e3679cc008e08006d994504884b8080fc9b00021882e808003e5004258801e2848dc00100800af3003a74800c5a2d3c0066080002f080011bd4f6590002cec02c00be081479d0007388018d03758003818000170cda488010081da6d00043880c8080298f0113788012081b2db000224809a73c5c0003008010bb04a6a0804808000c509219080625d55840012080006d09401880340800281124080802a04cf74003cb829240026105338000477c2e0005a,
  0x8016a9118cd0803408012410019088024080001308003a1374d01001808161a50023d0804208026f5001584800c093f4a100003c800808867f700002c80100800e09006294806e083cf4d000178801e4d4fc4004e850690000a08023bf02193c801e0800209015c00803e0810213003604803008084cd0003dc807e337118007208199d50001ac805a080889300913080b41b57280492163084038e01a0e800300862905000168800c085aa510001508006080329f00705c80380807e9d001444802e027588003262e88c009a08002938d0c00804e08001eb080021d01116d008c0712040012080008b26db08800a080048b3d3164800e08007b5001d08803608009074144dc80220800dff00e68880080f3c28000ad701cc0026080103d006b1880fc01c66000de08046a9003af4801001af34000c18df4400200e57e400840800ffb00847c82b6083f1190000d8809c0800133017d0080080838d07000070807e08010f1021a3c808e,
  0x1cce000720284ac00060802aeb000ab0806608031ff04df94801e081e8dd000618805008000fb080062f0274e90034029760002a0800f4d020f7c80b029e424007808005150d807c807202d4b8018c080072700c1c0851c150f58002e080eee10016a4803c08021b3003a74803208229eb0000d080a808008e1003b0080780802851000830802e022c8c0054082899f00048c80200800409023284800a0800b890096d88072080251902ca3c8036269778000215c4340028096f20700000c804e0e8218007e05fdb4002cc83134002e4fa2c8008408002cfaaa3c0804a03944c0082081b4f10017288008206c98018408005bf1846b0800e261674000604dd28000a2e7dcc0036092cb80006080035900cabc80363bc2b0002c080b8a500af588016a07ae4010808011d10015e482ee080da0b00018081b8369bf000f4080033b1c276881a608023350851ec8096,
  0x2aea800481f1ee8004247098c002835981400680800be9076a9c804008470150000cc80685bdbac002a478dc00018080521f0251f0802208052e5000d8c80a88587d405d229006801020800977329ec480be1e8418006608005a703744c80480812b990044dc8024080946d00066c804a549220002e65d6e400025779c0007c188028001a0800edb3cc88c80722dd4b0001c22336800260800bb91bcfc4800a0801afb0117d880024d46a400ee072ee800480800bf517b4588026080692f0058fc800a30eaa800440826b75000ec0809c08102710009c8824c0e75f005e2092f5ff00001c8004080059f00543c802a036210006e92af4c003a08001a5c94800800c11e218006c080610900c090801217dc8400260800ec3258c20801608006cd1ca5d480141e7c4c002208e75cb00001880240dc8c0000e080042d004dcc8022,
  0x13b75c003c1fe2c4002c0801d87000aac8046080011b0bea7080540802fd1001b78811408004ff08005a7004fe1039258149404541c1e5c00185429ac0036080cb3b0057d880022d9d6c003c023e9c000a1415b80098100006d09aaa8803a08007db00882c806608007c901efd880442f43b0003a08023ad02094c80142977e4000602477800122bde240016080016f2057e8805008003df018e08804e08606d300004c8048033e24001c0806dcf00153c80081e8bc40028338c04003c080793901269c80120807f8700fc48800c04c0e00032106b5c0012080079d06e968803c01e160002a166b4c00040a7589f00000c835a080152b018db084e80805b2500fd0080662942e4000c32c30c003a0802a8b003e5880500804d05011eb8803408086c3003ae0803008000bf0a79408008080bdbb000650802e0803ee1059ab480780808563007cbc801808084f700dc2c800e,
  0x1df8800660805c1d005b148012080521302a0a88014029450002a1a0e0c000c44bba400ee0800337b37e5880500868d250000388028192ac80008064ac800040806fbb00228080a80803f5f0012308020080028101f330800408084af003468809808004430039088048030418001e082d27d0000a4800c03f5e4007c08670d300009c80f6087c217000090806208932d700004c80101ddf3c00201b853c003c081159300024480d61fcff80086080004708001bb0411bd016808003df1ce5cc80fc1c927400c6082ba7700008880b80800067030ac8810a08006ad07021c834236ea40004608017cb1492d4806028c344001804fa04000c98f9dc00564d8000007c12b298000808006830023f880120800d2d001d2480966d9a4800160803afd00e1fc803208030fd01160880480fd028000408001b704458080780e1d500006080024b6b139c801208003d101aee0802a,
  0x801b25092388802c0803091002b10809c083444b0002088078d77d28001c08002b301e7b080c808e46d700004080b8080788501abb08024080a5d30006d88036080154300287480d80800e4b0305f4812e0800e950091f0801808062e90003e0801c08023dd004068805c0802b2700c4708028083899f0000608054080025f02e6c8815e080567500041c82586ebc4c02262f3ac000e00819c55000e00806c0805209004768801206b00c000a080a5d9001bf0805c08002e700ae3880160803cf100087c807e02f0700006080184d0045548044213a1c0064043d0400c602e9c80066084906300006c8002040798006a04eb4c0012077be00066080048100ede4806e2f6f98003c2c3440000a081df7700198c816a085dd57000098805808005650037c8832c080048b5757508454343fc8006ecfdc94001222d488002808016d90e9e38802c0803571052c00806a08002bd0062948092082f8150003688010,
  0x9cd80001e19c4dc002a080033d027150803c0831e29000258803e080dda10005fc808a020c38000a4bb25c008a085ae3500024080aa080013701f024803408d665700003c803208005171299e0814230f18c00b64a5c3000cc080144d009d8882e60bf43c006e080033b00f410801808004bd0391408024566eb8000a08008dd006144800c08002a10710f480140823dc00962d3ad8015a0810da5000fe48048080bb4f007b0c804a0932e000468cdb3400261070f8008e0801fa502112c80b408037750008dc813208011e7056d60800808174d300025080780804087000ee080ae03b284010e01e308004c0801345001a708036048c84015008e86c900005480ce080015b01dc988054080082100d28080064849c4006a0800295008ca080a2119c4c01a00813ae3000134815a09bbfa1000018802c080094906b510802a0801949018c04801c08006b925b6fc80c2080120d04a00081fc,
  0x801fb50016d4802620d64000040800fb517c59880140805b3d00bcf08012cb20c4002e3d4010009608050710009cc800e50de780058143c28001e08015f7012da48072071e6800261a52bc001e02f95000101478d000420800ab5003834805608031c700c3a0800c2ffc180030228878000c1b8dd0000a1902cc009c3fa8240056080042700ae58801ecca66c0028a60f8c001a0800823321b08801c1000025796320800e30694c00ee1ad768011c08018771b7ff0832a0a5d1c03e808008bd028ecc813a5d53f8000408035dd04d9d0802a0231b4008009056c001e074fc00006080007f0257fc807201b890002e02262c000e08032f3024988804c080146b079d40803e05b3c4001c08040f9003c6c803257269800103dc968001a0ae2a4000a0800251022ec08090080a543001b608090,
  0x8017c900dc68806c08029ed0ce10080480955e2100003080500816b9500079080120803eb90018ac8024bf5f9c0004082438f000ccc80d817d6fc0050080388f001b64806416ab74001ebaf348000e080ea35000df48042a0e458000c0804dfb000af0800c0b75abb00000880a208777df00007c8076026b98000c080006713647080060804c0f00b8ec80fe2eafa8007809d78ff000008802e8786c4002c080bf330008e482a613c8e8019808002ef012bd8829804f4b8001a0800ed10135c480a80803eff003ecc8066086bf1b0000288148780fa8002a0801df500783c8002989a20001005b440005001bca0000641c57c007608003014af6e880384567b800166ae8ac0030c4b8940024c9c3e40006030d68002c08002870bff0080725dfa04002e642b4000d808004bd5c7330805a086071f0000b4802c676d0c015a158f100822,
  0x8074a7003b8c80341f6fbc002a080005908001e73f92710002080063d0430c48024080ddcb00805c800cbc8b7400585b0c5c006201b2a8000c08196b70006408012dbaf9400cc0800b5d40a8cc801058a01c015608000c72cdaf881040804fd903011080040800aa92d14b8802629f834002e0823b3f0009008036080346300285c808c0804c67041fcc800a111cd8017008191cb00057885f821cfa800204bf6b8004e8f73dc0054097654002e0256380024080009d5f51d080080803599000b20800c0801e4900164880400803edb000408804825d2f8000c027c600140d4cc20007e04e1f400400f0aec000247912000a80800e710299908078080222b008420801c26635800140800025dcf780800a0800b1101020c804e0801e2f00d05080ae0808c470009fc80de0803c11004f68819a0805945004a84800a0800e4b008f1080260607cc002e08088eb0014588678,
  0x8b8a5f000020802e08000f1039ccc805c07a42c002a055d18003c4423000024083e38900014880cc01e560002401cf8800b42d881004020bd6f4040e08003fd00bbf080343b4d08001a31ca2c001204fe1000462f6d3c0036283fc8009208027af0303d4802201fb900048083d47b0002a0801a082fe3f0001cc803a080370100d69880186733980030080808d00f8e8805408001b707b3c0801a0800a63666bec80180804ab1004a5c8022166ab8000c080003d3c4b00802a01b75c000c03fb1c001208086b3012510800208004a99d1ddc8006080299b00abe08070021d80005c539fd8007e0800dcd0032b481e408003a10b8a04808ca9a5b4001e08008f92d8690800a02a72c0006080010f06ddd0804808013913ce40080d2210aa4010a0523d803b213e54c006e080830b00b8e8802e08002dd08002f5008b75009608004d508006ad00708101ca,
  0x54738c0464080435700098c816e077a50001c0802029145c3880060801e4906fc24803c080a44d0002f480503532c400220818247001f508020b32c300076080b49d00240c80ba43ab50001a080052f4072048018662ef4003404acf4003208001fd02a1c0805a080c5db001c3480300802e3f00194c803c080061734019c801608018070019c88012052e9c002a080044901761080200a20100084ae44d8001c0800aab00297080f02ed7f0004410ff1800e4080017f20bbe086460d1ba4026a08000b502d900801e080179b055c8c801a080079f2cfd50808e08009c70249b4806c08031ed0087fc800256f88800461395fc00140801c091c31e4802acc70300042048584000c01e9ec003a080006503d0808050088fbeb00002080100800883518ac0804e0806f850049bc800802092c0034080010f0198cc809c275e440032081e053001670800690722c0012,
  0x808ac10004d8803c0801d99008200803ca68a88002208003c70a7a9c80560800281023348805a080063d00a1cc804e080e66f001ca8807263b56c006c93cd6c00ee0655b00128080019100b1a0807606ef1c02d0080962f00080484b20803d6f03c8b0800608001a3046744802a215710000ca9f59800900800e7d050dc8800a2e203c000608017e904b378809608120f5000324800e023450008e0c9d740014359224001806e7a400040801fe10f74ac8018080058f59ea7c801a080327700059080280800871002340800c08003470216d880bc0800dd306259080180806079012680804204162400248f141c0030083bedf00063480e8080da29001764807836aadc0036080430f046b78804a023f44001208037a300145080ca1b3abc015e080e6530002208006080b3090002d4800a08000f123d900800e3a7b94004608821800e608008f504382c80b4080022308002950207d500e8,
  0x80a98500a16880ac7b73b0009e23bfcc001c080135700402c802a08001990252d880bc1964b0004c08005fb0042d880ce08005810146cc841803f6b4002c081374000608254290000688018080051104f56880707c5228004a0800c6d02f1a480223add0000140800b47124168804893d13801da2d6bcc00340801f9d0420cc8030080001308000e96df26d00180802c170145d480022d34d800100406c800301c07b800325ec364004008003b9004a1c80308d228c01ce5e6608000c080006508002c5036ea10026609ea40006030308002808004cd0800581006499001a08002f50f72ac853208015672150a0805008056d50019c081ea0800df3008bd4804208016e100bbf8805008000e51f0d38c01c8bcc50000e08f054d000044800a08017b302c0a0802461183800200f2828006608004eb0792748010085b71d0001d48038082e1c003641b030000a033ccc0002,
  0x1150c8002c080037100b5f0806a0f2754011a0800ffd02ce9880b60806ee3000b44810e375a60035e080007fce8e3c80360811ccb000288800e080045d1377ec80487b71ec00120800fa1002fc8808e080013d5ee2ac800e53e51000420c1dfc00b208d4555000048802a08f61c00da080006dd81f408052055f740026080a59d009670801008008ef03cc90803e25f18400582d4df40056a5234801a80802ee70077b8805408041350004208008080406700163080b296bed400b60f5f0000a808023ef00973080363961f40042080063d06fac0809a02c514028203b5c8014a05078400ce08020b1000de880c008015431acfd8806408000c108001bb129091008a28e984001e0800ed5443040802008298b7000680802a0826527000164801e12ac30007e03014c003c0802f5700355c80cc135eb4004e0e25e800de100001d97c7d480ee02f4300134,
  0x2ec6400e87da66c006208008bd240610827c0863f61000158822008341e9000288808421fe1000120868a5f00005480e408000b3018a7481800811ca7000114801208091850002a0801a08049370010b4802a080035905c9688016a90f440084152db4003203ca40004e08008590caaa480106acdc4002a0800623006db0808c0800c250617d8801203001c01c8027ea4025e080159b00282882ac10ea1000a8080023902c000802e0245dc00060904ffb0000488024080003b0800053133711005008000f107d050800c080c623002c68808a09f31c029e75a87800120805a3b019a7c804218f8a000300807321001ec0804203db0c00480802f0904b5dc806c08000a328ec24805a17112001a01d752000580801aff08d5d080ec0800985004c58800c08002c506784080220801e130aca64803608008270aa2b080242e9a88002cda567000362942d4003008166c100010480ee,
  0x1accbc0012080184900dcb8801c08003e5080040900b13100260cd52c700000480460803a4b00094880f0d425780006096b79300000c801a9d1db8004e166114006a1006680060080028373d95882a208020ab0251bc836a090a1ef000030804298bb6c007418ddb4001e01a1f8000408001b108001fd0171c1006208004bd00641c80240801c450023e4801e01c6780004aedfb0001a758d1c005e080015b07d8808050968920004601ba8c00f26c149000ba080061100eccc803a08001671a39b880b43ddca0001a08037f1068194806a080094f0440e880120801f010dbfe4813808006075d7bcc8170080032902216c804c070fd4006802a19c013c115c4400921a0ea0000a01dde4000c0800239022404800804036c001c0c807c017c0800b8d1042648016031038000e026c0c005e026190003e15e924003a080014b08001a30d4c4100fe,
  0x5aac8004835a1f8007808009857fe768804208074e7011eec800c08006cdcbaffc840e3dca10040a080349700349c8082685278000206e50c0006493ce8000c080810d002570802ac3719c00100800ab5002db4804a0789b8001c0802383001a10801e07a1e40002055db0009a080142f01c074802a0800503176088803e76f9640052c2a648003808137d500039880486846c800a00801d990009a88026084902d0002bc802a0801af30081b88028be7ad800140800f4d002bf0801e08326930000d4800c0804a030010e4800a080149f00781880380800773008228800c1b52400084179678036c08000610307a080720801fe10168d4835a08013ff110a9880460a82f4100000c80061b89d001807ac550019808000bf028c8080260800de704a53c802a0805e07009920800a080035902ba34805c08009891c699480341a367c00140814bd30001c48028080007f08003050ca9ed0014,
  0x135a9000360810dc50003dc80520807bef00054080681e671000a0087ab002ea080025fad0404813c76508402d8084c2130000a48022080077300dcb0807e083c84700020480cc14ceec00844fb1bc001e08abb4d00001880261a6c14003c087bb9f00004480166f1c680006080020914625c800c0a0266700000c800208c828d000080803a0805ebb01869c8006080041b275700803808013430010d08006080096b661fac8016460518005c1df120002208009890050c480680b8894900000480c6080085300910084ce0802ba50021ac8270041174004c0800c6100a0148026080037100452080600814275002360801e080055712525480220857a5100006080320c16fc002a033bf80004080655f000c6080247257180008080112d4b0658804604e74400240800fb3501ec4805a080017b0b2a40801208069470063cc808c08010032f94bc80340311f4003601bbd0001402f6180070,
  0x60b1e4000c678b1c002a2fd18000200800463224ec08012024ca400120801d4b001fb8806408000b50690f0802a01cd1c00121324c8006ea0a8340034146034008402bc5c0024041ba4001812a4340006029ec8001e0875af700003c80b602be4000a229943401b408001370821f4806c080d5310009b4803e080164506cac0801201fb740004b64bdc0038080085d00bf248022080044f184da08032d61ee400b20809d010011588012540bac064a0801c551d086080180350f000460870be90000248008082603b00008c800401e1d4001808000970c8ff480ec08b014d0000ac809c028c6c008e080026b165b10809e08043b500295480160800277b4cdf880c6080119b00b5a4801e20b980002c1228d800460800aab1277c48032080e279000508802e0df5fc000808005c900d0c480520812faf00043880d4169d8000d8,
  0x80aa15000388803408006c50184b0801a0e450c000a080002b2b7d488036080103900c93c81d48d593400082dfc44001c087ee210000248086d4f900015608008230131248208a7a71400ae0803703031698801408ce3ad00004080040a5738002a6271ec00a40286dc001608001a305a87080320805b0f004f4c800a08010a3002508804a299bb4007e081a3cb000118807c080045500363081400801fff00209080546191d805560802f4500537c80440340fc006408007bb01049480065f07c0009c6f0f48002408173d7000b40804a08007370458b4806408034c9000b34808c04c274005a08224e9000e7880240d0f70004608023030834b4808a0801e6d000750801408021f100b0c880660816fc90006f4801c080059309aaf4807a01f6d0004608001a500ecf4804811517c007e1fcc3800860805fb300e9ec815c080089b0020bc815608004a30036b8859403b1a0003a,
  0xdb8b8800be03dddc000c06ab84002c1a885c00162294d000980801ec10090e081420614c401702f262400103315b4006e088a0b30000408334821b38000201e17c005808032090006fc800e0800c7700dbc88078,
]

theorem S0 : RSFrame.seg 52999652000000 52999652997752 0x410400000110500114000114100000414410014410104105041041110445451454555454554415551055555051450514451551445555550450514511515410515111555555555515554544555410544555545555415515550555445551055555545551515555551455555451555555555555414555155511455455550551454555451555514515554555555555455555455545541555555455415551455555555554554555555555555554555515555155554554555511555551515515455554154555555555555555455515555555551555555455555555545555555554555555555550555550554555515555515555455554555555555555515515551555555555555555455555555555555555554455555551555555555555551555555551555555555554554555555555555555555555555555555555551555555555555555555555555555555551555555555554555555555555551555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999651991808 0x0 D0 7610 = true := by decide +kernel

theorem F : RSFrame.finOK 52999652000000 52999653000000 52999652997752 0x410400000110500114000114100000414410014410104105041041110445451454555454554415551055555051450514451551445555550450514511515410515111555555555515554544555410544555545555415515550555445551055555545551515555551455555451555555555555414555155511455455550551454555451555514515554555555555455555455545541555555455415551455555555554554555555555555554555515555155554554555511555551515515455554154555555555555555455515555555551555555455555555545555555554555555555550555550554555515555515555455554555555555555515515551555555555555555455555555555555555554455555551555555555555551555555551555555555554554555555555555555555555555555555555551555555555555555555555555555555551555555555554555555555555551555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999652 * 1000000 ≤ n → n < 52999653 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999652000000 52999651991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999652 <= b) (hhi : b < 52999653) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999652 52999653 RSData.cov b hb hlo hhi
