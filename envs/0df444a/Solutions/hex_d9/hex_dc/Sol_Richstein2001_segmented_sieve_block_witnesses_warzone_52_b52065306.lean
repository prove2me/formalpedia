-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065306
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:52:50.942215+00:00
-- url     : https://prove2.me/submissions/03544beb-9237-434d-9652-364bcc8672b7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065306. Every even n in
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
  0x46b768001a08021dd0011bc803a043b90003201e3040016080b5d5005be08198080d951001170815808033a100a040808e08026ef00089480069d0788008a0800e3501cc44802c18b684002a08018fd1a1d8880220800923002004800251d3d0001e207b3c00542ca16c000619262000340800649486f788060081fc330000a8802a080002f0d52dc8050032adc00840803607039ee48060080dbcb000134823e08040a3006e40809e0a2055f000014861008001bb1dd0fc802001c92400ea08046b100a7b08018082e62500016080282d45f00024080007f0de7f880066a6794001e08001a300a74080b40c3678001209c7ec0050082d3b30007248030083c51b000064800c080011508002650b65cd001082e00c001a01dae8001c080146f044a908012bdfeac003e08006170f6d30805a08003d110f94c801c080096b00fdd480020800a93002e00800608001cd0083d4808e0e350815f0,
  0x53e828002273a91c0006080c491005e38802a080028d00d17c8044405164001208044f90073488046081bae50000fc800608029a1007020809e0800acf003194800a1d8ef000420800bcf0166ec80a40fc0ac005208009fd10dee0802608257b300007480304161bc006408106c70001a4800c080028112dee48006068568007e0800bc3002de4809c053e440044082b06300088c80360f20e0007e0803fbf02594c800a820770003e080cec900402482bc0818041000a14823c059a640204080a2910013cc805208dda8900007880aa4704dc0018080144d003ea4804c0800dc9017a8480a23472f80066081994500024c8012b477b8008a30bb8c00022dcd30001606621c005a083794f0006f080680954c61000020804cd0a028000e0cd2a4007e0805aa102b4f0800a17a9cc006e16f24000a0084cd1b000180842c0b9d18012209e8c40106,
  0x80a85f001f44800608008a5039fa88048080689901ba38807808005932443f88044081d41300037080c6080007f01c5948010081911100069c817c094754b00002c80101191e4000c096a1f100000c804e080011b0225d88014080003b052210802a0807faf00073480060800641258c7080040804c0d00c6d8806c0800167764fd0802608023ef0007f48022080010d2cbb6080141112980016c9bacc003c4ee94c00ec080b98d00071c821408004c100a1c4806c0801169001374803c0801777000b7c809602fb980158080010102f6088060080068300246880460803445002634802c095834004c080008b0d94f480900800527012e348038080788500d28c80ea0814a80024029a40003008b0a5f0000208022080008301e63c801208007610049988020080042d080043f00779900e808024b500a96880500b5468007e81194c01ce08bfc33000070805208000251010048030080220300ea0c804416759c0078080048b00553c813008001153a80fc8326,
  0x8049030250a480060800bf53e24a0803208b50df00002c807e080033708003fd00a6c1004e0504640034080127d01068c807e0800511003840806801dd10001e08054550027ac80960802f11002728813e3d98dc0042102a58066c08175f90002b0803a9b01cc00541d7894000608df04f000078803c08225490002d080720804393054dd4803848aa6c005201fcc800080800ab50052a88016080c17b003144802408005953c432c802a0809efb0021c0806e09c9225000014801e1d972800340f0cc0009e02103400a011bb24003012cf24000e081500b000418800a0800c7700357c8092080074b011e10800c072bc80076080073700d6a48042495a68001214cf7c007a11c5d0007c45d128002408447e300009080089d74e00084c7f7d800f0088302100003883f0ad08a801d20801d3f0fb18480d403703c005e0840faf000090808a0882865000054800c,
  0x2fdf00048080903b003c60806e080015d15448480162442780074080030101c9d0801c0804417005868801418dff0005e08008a50183fc841c089526900001c806c3c806c00120800061080009d06e3210012080026938623c809a0801c4500220880f007ecd8002a081235b0002c48054080a4ef000e64800c03375c0014080076d00265c803c0813865001324825c11328c01040bdaf75000004804045f744000208007ed04beb0804e2fbfdc004806b8dc002a080016708003cb00f7110028035a600012059c7c000c080179b07125c80602c3754000248a76002e8812510041408059b300189880042fa960002ad5ef6400800803347000904800a895938003c02a0c0029a140b44003c7f64dc004a08005174e7700801608000d3032394803806de34003408011a1344a6c804e080002f13c0e0803608030b9005afc8044080281b00476c800c080065b4ae8ac8094,
  0x237fc0006087df80066026304000e08001910800209009d0100cc08017331c580880160800de500b874801e0fff00000c042558005a080062b081dec80080ec28400640ffd5c0012238f08001e080035f080052f0072fd005a2d93d8008c0806d93000530807208024bb01218480ba08018a701b09884bc08292210000a080de06c92c00f00836cd90000a4808226664000e40808ba3003b888032080026b011cec80340800dff00282c80480800cb5005de4801e05e020006232d2ec002e0800779008940805c04d19800a288e43400240801855287ee4800c0dbbb40028080006b0308f480302e0aac001810f3d40060022af4002a2418f0006608000710800713020425006c045dbc001e0802197002a30809e08b9ebd00007c80340816dc5002cc4811a080017b00b08881be0803cc70009448022080ede3001878800c08038e30145e080aa08e78401dac96d880034,
  0x837121000060801a0800ac1004504804208008e106b828801273c57400e2080bc8f003e408024080008b08003f5073cf9003e18f85c00a6a828b000d201b4bc002a08000610800259026c290144080004308003fb0c705103120a008c01022b63680032920594001e08053ef006a2880340800d7903b88082ee080bd6b000d5c803008011ef000dbc800e062768001e03e68c00520804e8b0015d8801808000c5089a78801a0805dc70255ac8006c48cb8001e080009508000a301d45d001808014b700c6f480540800bcb126284804808e7965000014801208813f10000b0804c0807ef1001db880bc89f900001008006bb0029a0803605040c00d20801e8f010170800c081075d0009a8804408405b9000310829402d5d802e20fd62400360809e51008d38803c0803e1d000b60801c08002d7038e3880ba12018c014c08018b9034e04816c08001610350dc80063211f8002a3df674005a36ec70000c08009d9004de88012,
  0x33d5801f0076ba8002408072f50082208120188a60016e080144d00dadc83fe1547f8004678666c000c080009508001b703ad35005ace3bb0003e031ef4000408001a327da64802c02ae6c00960814b330005688006afbf34001808297370007c4802a08009ef097be8808208006fb0f5e1480320907a01000010802217dbac001a0805d95001d48806a080727f0003fc8084080031d174ffc80a23ba4380056080622100853480400b415c015c080026900ca2c80c608017cb0162d88014042a4004d2080011b00e4b4806e08043e100d6c0803c0811f4b00437880908813f80004043020003c0802c0f018528801e080023343f95c801a1115780084080011b08002f90668f1010e0800a8114030c802a676ac0000a02ba04002a09766800360c3abc000e0416b000480800df35c1a408042080440902a4f4803a081b82f000d68805a08137470000e4803e08005cb4708d8801c,
  0x800e3b00111c8090035eec00ea0257b8003ed1987c00ae01d39000464a8494008c0808df700082c8100080296900120c8014021fd4001808010a3142414858808016d300d78c800a080027701347080ae081c9c00260b1ce8001001f728000e0801357041b0c8034080052f034a4c803c20ef74006e1cc210000413fae8000606adac003c0ad9340008080100f0576ec801e080d4590003888070080035f0188b880082949280058084e43100007880780801a23006d388036023b74002425b2dc00207a3fcc006c04ab3c00220c4278003c48a4a0000e2fadac006a8e12b0001e08aa84500009c806008000c5080010f079825000208095ad002e708034162918002490c180003c0803d330027d8802a4b4df400123a1d300054080031306f70880262224e400700804b0d0026dc80860c7eb00054,
  0x29e44002608008a588022080280806475000e10802c08153fd0001788082080230310ba8c80c208055670007708372080153702b3cc800a083f6a700043880a201a724002a01caa0005a0800959003b94803008005930464948122a18798020a2cd68c01ea08f3ca1000060801208002c508002e7005725000608013490090f0801a026a04001c080360500539480620803c5300050080040800773003678800e080336b0080bc8070039bac00180828df5000b94801808001250584dc802009040c0066339970002808754000921ec644001678e790008608014bd0106b4821a080187102a1b084440807121000948802c080005305653080360801b650008cc800c2f76040006042f4000180800d2d0044908060080051705cad0801c08075a1001398801808010f30e6928801422264000580381300062292bd40040ba5394004e0806a7b013a1080f008026b3015db080141d21f80046,
  0x57805801da0807f3100ecac825a524c20040003132000440800f53037058801208028d90026d4800c01998400060807e9d0035b08010070e3000080805395026c60805ace6a34004c081ae310001bc800e16d648001c08001d300b400802c0ca7080010080cde7000258802008139970000e8801c080051b93b250806e031204008436ced40016080006191a100803208004bd23a4fc8040774fcc002a08015170b0bf88014080074b01fd6080b808017091c077081089ff4e0000211ce3400fa08004450271c8801e08087cb003cb480d2c31e780134080121f00206082520801ddb00103c81a209940800d40b6510001208006dfd94be480300ee564002a08002ab1ea5288048c85c18000a080002b0d6494800c08006792286cc800608116db002fd0806e06179c00040949e8d00000c8042080172723da9881580a66d9d000008803a08014b700375c80380d9d240004,
  0x8001d324a07480060d1a6000020216f40358066744004a08006b9096a5880240800313008030800aa7cea4002008002934be3bc8030080a09d000c74806608017c919a410801822eee0000ab002440008a6f24400820800653009258803008005db006f18805a0810c6700021c8078a3e51c003008019a3004d048006d347180014080f9a9000160806c0800295020728804615aac4004e080007fd2906080ea0801ab9018f3c824c035b8c009c08116f300068482aeb81de002b63e9c4c002a080005908000970e1d21002003e1a0001224ea8c003c080b3ed0020e4801c0800859006dd480148220ec00700803e11046bcc81a4080026900639c800e8f26a0001808001cd013bd0800c08001df00f2f8801608014e30034ec8008103cf4000c0902240052080f7810004208008080ba550001708034080b4170002b880260708ac00fa0802a9700088880d4080307d01ffc080dc,
  0x80285b06f4b080300803229039b70800e08001390bd46c809435b5b400440800f6b002bac827a09927000440809cd7001cd8808e0800061080028121948d003808023c000c08041ef0045bc801608009775b3e18813e08001fd90ff0c8576080f227000690800e0800ce5007bec807608001c9080044f01cde900061b992400b09af61c003c499d74002220f8e0001a0809bc500a2dc801e072910005e2745cc0002081d401000f50804802f7a0000c0800c6100861880040803653029280803e0801e4f002404801e135448002a0210bc008236df50006c03d1580084941a9000d40817879000388813e18c1ac00606afdcc002a1259a800ca0800f4757803480b425055400260800511014a5084da080232f002e6c803a08005ab0061088030171528002c01d0500016068fac0072080011b080021d012ba1001e02daa4001a08152d7003190802e08003d12407d48054,
  0x30a20006609fe31700000c800cd42cd4000608017d5007710801808026ad0a1e8080620800971064ae4801041d8940054272424002a0800d3f713520814008005950094a0808a08001e70df3348106517e00036608005c9453f84824c0804e190009fc8008080035f09d15c807808070ff00e984800a045948003208009ad005e2480960b4cf8000c075ce0004c42e688001a1763fc000408206d100048c805c04c75c000a08062a5000b40802608130e10001e4802808002c501a15480560800f0d00e698802228938c011a63768001b20732a40046080238f01bf90800e0a2d3400ea303da0058c08ac55b0000188078080259f001008802617ca64000a080507700e9e88008080099b0043888046082eb1100018c8020080289f00238c800c0850ff90001e48076770ad800360ef4cc000e09a57f5000010802408006fd003d588004080004f08fb80801a08014450085b480ee,
  0x4b2bf000460545f4003e8066a8001e080bf5d000734860042584c005808003e5a1ae4c804808036f7000d5c802008029ed003d6480700801a2300161480060b16c0001212d494003e080031307a620803a85572c00360b85c0000207dcd4003a08027550009a880de0841c77000054807e0800b114a50b0804808000ef080014b082b0100424e7224002403dcec002608018f504a288801208ba9c0004035f7c005a0deb5800f00807fc3002298801408001eb6b4b0080180800f43537d90800c080130d32bd3880d204c504002208584fb0000308018080006d1715a0828a080108500124c81440804f190037ac82a60441380228087b29f00005880f07798e8006008060bb0004a88004080689f0009c08008080161300e6f08066d8079c003a0800043080009706ecd10018027cc000120800419053d2480600806df7000e1c807a080f1070024b8803408002939de300802608175f30000dc800a,
  0x81d86d0000c881d80800043059e388110081dc89000c68809408584b3000030838c0803f590156f8808210c584004ac509c000c40805aa1003a9880140808e8d005d708012080701f0004b480700714e400480812cf10001748104080d7ad0001fc804e080008b556ec8800c08004090a15c0800c080d6030001888010083114d000258801e0807e2900bc34801401a32400761b6348001e1ab6a400c008093a700d05c802a631c9800d408024a1096d00808208011d703240c80c81741e400ae080138702ab308126363eec0028080009d5d18b481e808099cb005384816c027bac021807761401de080ca8d0089a0813a09a1d4001230f7780028080207d012d688008ba2968002e0819ec5000cfc8014a0c63c002e080014b14ec6880265be79c000a0a7118003c0800425009870801e02f16c000c08005ad06749480c2080872b00137881da08028df0082ac819c08f88eb00003c803e,
  0xce410c010e081e91100080881660802dc501b0fc806004f8b4015e419570005418aa0800640800af100f540801402c8d80016096f9c0018237984001808000df3737c480200800347005614805e05abd000202c19b0001c0886e3f0000a8802c080107b0046c086521adccc008003772c0016080103d19acd08020080bd9d0022f0806434d77800780198a8006248c4fc000a0806217014be0804840d7f0000808007090a5c80800402554800501845c800060803143062da4803628bda0001809a9900064769ab80068080258d0159b8806a08000970a473c801e0c382800fe08000bf08001250303ad00108a2a9c000c09f27c003008007e185734c80240800c89005e5c80620800fe9000dd880ca0800a7b00156c80300801b4f0017648020beaad40060075c74001e081228d0001b8803008069b300a9488036080147108f0cc8102,
  0x74d77c00a8080c49100a09c8052cd6c9800120800db71278e4803838effc000a0800e950052b0801408270bb000368804e01b3a4000a0800a61018d68802410d9d00002ab2b4c000410392c001e0800f0700dba8802408000171b6c00800cc2077800426b30c4000c0801b2300d674801e080a5d900be50802c088ef800282ff5c8006809ce367000008810e1ee044008e4839600036080fa5b000e7c801808228d9000204801808025d9001f74801208001913941d080183cd440002c09686801f8080307900056881cc080f931000ea0809c587808008408001cd0097e0802c0198580030081546d003338846808001af1d1898803605d1040010080023b04d274801209c500d000018805c073ff0003a6b379c005a2da2d80042080092f236c64805a27e850000e08020a100631c8070080cb99000ce480320800095a834f080ac0203880002,
  0x19b1f0004c191778009c0800bcb00210080265feacc004c0800c251f026c8092080d177000148802214b05c000e2fad88002437ebb0005a299c54007e08012bf000da0811e08009fd015b94805c0cfd3400c00803109008cfc82d4080368f001d94803c0ca59c004a171728001608013df000c5480740800d2d13180c80360810e7f000188801e0809b45003e54801208327eb0001488012082b14b00035c81060db138007401c28001a408037d5006c68800a2718e4000c0805387015aa4806c1b98dc005445eb8c00740c7b3f9000004816e080108500501880460c2ff40006080283101365080663b718c00120800f4d021fc080186e2890001801b7e00024581b68000825d288001e0800515083a4480120815f2b000398811808064f700052880308d0af8000208033ad0758b4803016940c00360a39d2900000888761569c40048,
  0x67430000a12447c00140800cb50089e4803c17861c000a08fe08000e08086c5000c8c801e1020b002d008012411528f0813c08000c11be0b880fe0807af50001e4800acbc2c80008080a57700306880420b55ec002a0806cfd0058c0801c107ad800240801777003e408074080003d080004f0439b9003c0800301009a60801c08020771698788002081980b00044c802a0800c5b0050b0804e061db40022435450001208161fb0001bc80327cf3d8004e081903d00125c80ca1dfef8044a0805461001194800251596000300e3bc0007606a9d4001e0800359007398801e02bf2c004805f6f40026080b17f00020082a40a0368022e08018ad0117e4802a08000f10ab918800e0802b6f0008a4803612c88000100421e0001e44180400560b09ad3000008805a7c501c0004080022311b7048038080adff00556c803602a020000c1f254800fc,
  0x81e30009429cdd8007869cdf8000c01e360001a0801b59005a1480c0080013705ec948148080ff650013ec80446a4374002a08000c710f5408034080092318c49880480809d3d0026b880123b71d400020803c65000a608018080955d00065080180d6540003a08002d7014d0c80720800a1f002448804e0986c40042b72ad800843c474002061cbd3c0334083c8510001148330d48c2c0030cd4bbc001a08cd580052080015b013ac480a808004cd011b14800e07b5d80066369d3c004e080006708000710f2661001205995c00460296d000a43cd3a80012080008908000c7d8a82d00602246e4000c3324940004081212b0000fc80060801b9d003228804a24a0ac00300813e7d000b8480120800bfb3131c0804008035c3009840802cac45a8003404218000cc38fb380168081d741000468804e08002bd2ac47481e208024f7011ab88024,
  0x862533000024800808176d50001fc80106b15f400c0331134003615f2d00044080c8e700126880100f74880036d85fdc0006080017b01a0d08018080c0470039c0805a0800fd300248480a208607b70000a8803c0803d85005c70800e2e2b1400180827e69000b0c8042080fe9500020081b409d73a300001881a408425ed0001b081ac08112e500125882040800d2b0a1d50800c0b53d801980802e5b0288f8800c08005e736d2b08040080010f094f50801208091990002f480140802a6b02488c8084785bdc00940800b9b027f54803c040734006c08017c9010644804e0800859027e88801441228000240801471046ce88058116e68001a75940c0028080006b0aa5bc803c501bdc01444e25440584080e40b0005ec801c080058f9ca05c80021c4fc0006005ff00000a0a878c001e08000ef1f1a30808004a450006008003470ac55080c4586a88001e29b65c000e,
  0x8037d501dbec80c60802051048300809808004cd00373080a059ac3000620544fc000c1e694c00ac7b4af404040801b47002804802a080b0cf000200806a0e310c0066036de000140801df506e738802e080e7490061ec80380738f4004206b69800580bd828024649cbcc0002078f0800700800aab0b50f8802c3e557000e80934e0011a44d9e40060082d51500018c80140801a17002e4c80f0080026908978c802843eaec0060a65e1c000e52a4e800363b5b940012080e125002e188018080014b080015b0afce9001ec121b400280803c170043ec807e81bcd0000208007bb0077cc80660800d130ba56080542eac780060108f5802942c85b004ce7c4e4c00060800025084aa8808e080136900b10c8024081b0250009b4804207f1400018083c671000090807808168d10013e0800e06e4ac005805f1540054,
  0x80009d08bd1080060800515304164807406ab1c01128667d8008c0801c2d0040c082ac13a848029a0235ac00220800565061f50807e08148ff00032481020805227000510809808a04000e208039a7004e0c80780800209b961e4804ec0d8f000500800167080037700ab7100100806fbb0023d08054080667d002448805608006cd01330c8006080023b03809080280801835000f00801408002ef008bd8800a04e2dc00141b03dc001e0802a6500082080120803509000544802a08000e31791e8805808004d5075438802a033c8400de08005c902aa38800608038e10005c484320b1b8804260801ad504d22c80680800af1004004801e1080e0000a0411fc0056068a2000181a5f1000460819733000d74808409791400a40809d27000b9c803a080028708003df01d2210026080416b00094c8018130a0c00060bb37800581166b80014080031d02f9c08060080009737c700802221f9fc0018,
  0x8028df00179881b609526a500001c804c080db8f000954806c0800ae7029574802605a7d000220836adb00051c802408003730302dc8012080038f006fc080600ac9800012043b54009c2ab3640042ac66e0004a09f5cc00221dc3e8008008003cb03b21880367afd340186a36f30015401bc48002603967c0010080420500513c80360810edd001fb080d801a52000ba080df6700450c808c75679c006c26dc7400603a5824018667d8f002c808019b500942080f008000bf080033b03d68100800f1480006602b804003404931400060336c000a40813df90000e8802808196ab000dc880500860d03000218806449cd40001408010b1006b4880a00803bd100e1d8809e53ed140022096b58001a0b88bc004e084988009008002690d638880acc68af00024177e88002009eee8001e081357f00340c802e,
  0x811923000d5c8050080062300cea480280800a8b001be4802c676cdc009a0800185035928803c423ff0003202482c0036057c40004c08065e3001878808404f560007a835b5c00820e9dd80008080bd4f0020a88076135dd4004808001c91209e4801e01b12000027e3dac002e0435000054080a5fb002a48807e024c9c030c05291400b6080013979ae2881a20800af307437c84202ab004007e0808a8500ccd880da42a54c00340800c61001dc480080438d40006080a6cf00ab20801e1a62b4006008010af01edac805e0802f6f00a69880121450ec0006171558002a100001dbc325c80020801e01000920804608017770023f4800208005270099d080cc65ee08004625a754003e08001d30800359019a51008a81c0bc01b032925400e401c27c00a0034b6c0024033c3c00ba0b911800680810b801c8,
  0x803a510119888092080615b0018748046080d033000168800808005cf00a3d882a4080a3e70001b0805421fa08004808000e503e32880980d3aa800649ee56000ceb5f79c0694038a2400207d73f4002e080000d0800139298741000208014b71a848c802a027c3800180aea580006b3cefc001e08049e5004030800a0842a1f0000cc80540800a93102204800c4daabc002a080003d0924d88012a269e40026080ed410006c88034080323500a5f0800e080006d029e0c803c32149c009c080052701d4d48066026e18001c01d2e001100b8f00002e021d74003c0b9c6400240b2d94003c120c0c03c6ab95a004be0800b2d159b6c800a01d91000080800649132bc08006d365ec004c08b63ed000024804e08043c700810080140a942b1000008801208005090e09fc803c0838c4b0006a4801608007370b5b908006065604002ca980340094,
  0x2f46c0012080006d08005cf0294f100326baa1c002a19f7c8001008054350003a880060801615075564801e550710000e2bfd6c00160800233006c4880ae0a77cc100000c8044cc89e4004c08013eb098004824e6d90d0000c08007bb00e67880960800dfd0dfcdc800a08011d10017e8808c0823f63000320800cad50d8003408008210d9f20804a08001374b8aec82140801e010870b480ae0629e800420800101080011907bd2d006e22a998001808129e500017880b8086103d0000d8803c08008e900231080180892edf000060831ec8ccc4001408012710065cc802a0800f07246158804c0bf3d00002083240d0000648048064afc00cad7e93800ae081162900042c84280c3a9c001208e05800b4080012511e270802208001df0084848078084268b000054804aa72e68000c08030ef012110801623cc7c0038023dc400063545c80010080007f4f09988002080475d000a248016,
  0x14b594002208013f90354d8809608002414dd4bc805a080118d003768805c08000a308000a710e28101380802c09013250803a080ca090006cc80140802e6f002fbc803a08003e5003f008060037bc0001a080107b01778c80dc08000bf0b25fc803c046104007a080061101328880f608008a5007834816c166014003c0bf4540044080cf5f00076c800414595c000608008dd016e90804e080224f02337c800608022a3002538804a254f6c00100802ee7017d248026aaa3b801360801fa50e810480242705640020082dac10002bc803c2f6674001c080bfdd00086480f015f2c4006008007452044bc80a89fa80c001e080016f35c9b8803e08063c5000e8481d20800a81a17d6881ee082887d0000f480360800151b1121080840801645019348800a02e20c00360801d1b09a93881be08bfc401b608002bd070040807c17bb18000808010a51e0578801c5c6b8000020ce57c002203afc80102,
  0x89250d00004c80a002c604000208005cf9b3e0080120800a99001fe480120a48a8002a626b4c001e0803127004ca880343d2540003202bde400280802a55001adc80320e826800400393d8000e089ac4004c0c6eac001aa462c0000408000294af568807a7e8614001e0800565d1139880f4080fc590019e08032080bcd1003f7481de080020b067b0081e264a90c01020e024802c408002cf0086b081b60803c7102243c80060801003306338804008000b304b9a8800201b224000460197400360800d8d004440800c080002f085548800c0804e9100039080500801fd300e45080be19f6d4000c04881c003808020630335cc802808593c3000294800e080025106e80080060800281241904803475f474000c08064390002c4810a0800f431905a0801c3be03801140802ba5001b0080bc0800a670108b880d003cbb800480804bcb0003188014080072740a89083ea,
  0x3325dc000608838800540236300102052894004c08094e1000fcc853c1e0b4400160ea330009005fd30000601a61c003e0317080046080c2d5000b6480120c1188024c26d3c0000c029fb800680833a7f0000e8800601f1bc00480477c4003408336bb00024c802c080d217005f9c800c080096b1888dc80a808001df009d9c80ca178e000018b354d0001a08000ad02b71480226ed0a800a4b34950000a08034ff00090c80201207dc0048282c5c00648b830c003008b034500003c8002651e00006470a4d8084008035b7032fb880120b298c005008003fd03cb248046133548001e5f5f5c00440800371c59a7c8004080049d0f0774800e0800443011d80801e0802033008c848022080004712ba00803e08012df0dcfcc807c9795540060193dc4001a080265300458880120809257007c7c8018,
  0x8009890108d084260be07c00dc08000b50286bc80540800cf70093548002080001f146900802808001074efb10801834c6800062396ff4009c08004c1023bc480101d961c001208000e508001331e954100321b4ea4006a0808351000af8800c0801591007ad0800c13528800c808253670000b8802e0800191080019900df2d002c3fcd6c003c08046130054a480280e7e1c00060803ebf05f0408032512af400fa0805705001488805c159410005822080000680800cc726f1d0800a04cf8c001a3c9f2800100800c2f9ebff880301ede18008c04fa500078080061f004ea084802ad22003a008003550eb920816420520800160edd8c004e0808843014430800601edbc0026080c115000e68801c01e000001e0824701000294801e3ad6580044778f00001068dae0008a080e8310020ac80260800af100578080180456b0000408036110005e88092,
  0x8572b700004880b008014d5111328805415f56000960805aa9000d04800487e874007e0800d4f001dd0801e08000ef073fbc80240800a1f17cd9c80060800a6104812080082ac7f000848e0af8007008071f5016e7880380cdd38001806801800583701b8003c0800287009ba0800203cf4400c4080004f0940a4800629e60801e6080025f0eab6482580800cc703708c80a20c0df80020080019106ebd883a092fe0800020db64400a8d995d400242a3e140126080733d0002e0802a080032b00690480460e64c00074080127d105bf8802808014cb26ec38800c415cb0001e103c44001a08020b901bb0080100804be900b2e0801a07603400120403e800341429e0009008001f7370b0080442bdfc80006080033d012a6480180800059080013302d70500d80800d810442ac800404fb0c008c080fd2b0000ec808e020af000fe08005d10de41c8252,
  0xde078001a14155c0010a1f8a40140b236b4006a08001b70b3d3080021e77a400a6877d40000c082483b00016880720376d400aa08109e7000310800608447c00160808329000c78822e085c8c014408021f5003f54825808048070019d4803208004d50987408004080a7950006a880060a4a0c001e0b74b0001408000e5075a28803014c9a800100800c250457f8800e0801a7d000c648268080010d43cc8c80920800d032d6ef880820801183054e1c802c08014e701ad3480ba080d27f0012b88040080653f02254880e008059f300b0f880600e946800361a204c0064058074000208007130049108004199db800720804717003744802a82e7b000300a8270006e0e212c004e0969cab000028855e270bfc005823b6a400125859a8002a082761d000ad480120801c2d00fa50801808007370205208060066120004a0a3c340112,
  0x1881840158078d3c001c080057715746480320802ec1035fd880060800bcb24efa4805a02dab8006408001bb08002d700a6b1010e057d2c001808110410008dc8060053cac001a080204d008a508022022f2c00fe080041b25045080ee0808a4004408024c500155c8202080023903dc3881889a6e5800a00802aeb0007988042130074002a080010103c8a0804287017400d40776b400540b9aa4010c0803067005994810a0806703000ee0800a08007c9003fcc801e1ae590007eb807c400620b887000300800d2d1108f0805e08017bf0172748050080036d12bc84803a5cb6200156bab6040044087a43700004c8292082d251000bb881340e88200226080158f00b46c800c080217d005ba480140e4cdc0046080115f0018d8802a08010c905013c80b60803341006098809c08025f900f050800408023090008b8806e08020ff060b54803c02f30c01aa0df2a00034,
  0x800bcf8e2bc4800808f0d400be0800871014cd080140802a1d07325880300803e41001a48803408000490675c0805a0800e590cdb5480d20801e4d0848288410080017501ede881ec080b7ef000a70802803e5e000060c4fec001808009897d7174807e08452800141a624000e22dc564001408009350043ac80300805d41000494805203ae90001a0803e050003d480040801997100a4c80ce1a529800180a3b337000008800a0800a399c9a44802613964800480a69ea5000008801e08004ff01c36c8006080465d000cd08016c8e584005c080266f00e8dc809a08001f30098e8802a02bfd4012601b9a801145a64500008080229f015aa0801805503000a808000710e79a0827a0800b930d0fa483500879b91000124800606fb0000420805c09001c1c801c0800869055be4800c0800df300257480721ba458000e03e6b400308c56040036062e6000ee0806d3900264c8120,
  0x80c2a700306880940800445003e4080840c0108023a4d490c03da080179b018fb0803408071fb0021788002820f3400360cbb280064080020908002a1042751000208073e700229c801c0804bbb000324801e08034f1002838805a3f9f5400540802f4100149480080832d85000104800c3fb2e4000a0470a0001e0800823004e9c8026080ea4d0015b880a226e234019208003df0b33908108170c200070080003508001673b448100027d76dc0028080015100dc2c8048080023b0106a48038373f34004e6405100018023ba0000a0850e1300006c803c090bc4006e0242180078050a58006a630ec400a4d2a0f4032a0b1958011ebed93400d20792780024082a4790009308014080dcdf00015880ae0378bc00040805c1d0168e4807408010b100730c806a080003d0c403880ae314e2c000e080048b00cd908082080077910dafc806c08016b5003ad4800c,
  0x55dc4800a008242b7000288802a08005e70e34cc8152084e26b0002c08132080236b01d7c48042081c861000a2880165dd40400140804a3900188c80120800be9001ae08018d33c70003a1ae8540066080718300273080260800293148fe480700802ba306216c8018036d5c000208025730025d0802808002d700b040806608017330016a4801208000e501a310801808000b5016ce0805a31af3400b064355c0022057348006c0f6c30037a02120c01481240bc01160800a3d0851c080c008000ef0800223017d41005a1000029262ba4c01608005c901b36080020eaea4009c08907f700008c802a140710000a082109700015c8062951118003408000d306501080325e5e6c003408016090099cc806c0a1a240044039e2c004001e59400069a71a8008a080015107aeec80b40343bc006e16ef8000ac0318a8000e0801a8900308c809c0801145001f7c8036,
  0x78cf6c02c6080097100b90080160824a3d0001d4801a243020005e01d64c00120d494000020ca4649000004805a080274d059528802e09267c001e0802fdb000ab080744ab0e8002e080021d00d23c80021397d800288aa758007e0800065080040f03b37d00380801cf9080a14803c08009896ab104803a08001b70082808062080038f019514800c0800305080044501333d025e08001f300a49881ec192df0000402cd180018081aa73000588805005ad58009c080015b046100847423a428002418000110800017d1de9101c008001616082b0800608000f1080035b0280a5000e08002ab00af1880160801a0500c7ec803608001bb011bb080180848c4f000060804a0801d87015afc803a080028d02d438800c080018d01e6c080240801d3f005478803e1b7bdc02aa080041b400d2880740bd7c001ec025be8003a08004cf023c34801a08000e9023240804c0800e1d002d788054080107b003d8080923688b40054080166f02465c819e,
  0x4cf5cc001408045f70008d48030088a19d00003480240807f87003ba48364080064700a0a480c60803ba5001e0080080802861003f108024098668005e0801b9d17dd14802411c7b400d23000003852700c03655938c002c080321d0013dc804c080c311004d4c801408289810001fc80720235180120197e1801a8094566f0000188008198068001c08004cd004740803e080041b08197c80fa0805e6900a9508012096834005a023c5800180801475062b688014084e461000160809c08165e5000118816c080078b001e3082720507940292080060763a8188050080a4ad0018f880a0080187d21a0c8808c08000d30278508022080047f022284803e0806779000c108012c26434001e095c36500001080820b109c006c0803ee10123cc807808021c10216248002093920001075f600003e080ea2f00607c80040800b238025e480a404ee540066258988003005ab98005e7d45ac04e0,
  0x800013080002f16da01001e7097ac00c814c5e4002208aedf7000030806e08000e31137ec809c837c64001209d888006608002ef07e0048016c063c0005c09b965b00000880c4080039700528080120fd2cc00980807e9d0055dc80a808019511da25c80823f4ae800185d2e0800560aee8c016e01f42003880800a67219ed08002080121f3cb7d4809a083b380018082425f0000d880900e7b28024c053430013808001071cb480803e01dd640022080050b4f0d40801a01b6ec0010083c69b000564802008019c7000b148006080e25b0021a080660809ce3001b44803608e182700003880360e4e5400720800043080015b1653b900665d9a4c000605adc000e80806df7000330800694980c000e02198800300800061029018803c4877900280297b100072c5fb7400ce08002332d77b080f4cb1e2800380807ead00f4d88040083f2800ba,
  0x8034370012308024080061fc31bd8803c03e61000240803ca7048198803e080089f001ccc807608001a5080052f015ae1003206fbe4004086d2940012080217d009558805c0814801000260810008001b7040ce0802c0818415000868834208006d915ff8c82ee80051801aa426dfc00d8080d70b000514800a1558b0003208001eb0800599015acd0076080077300f60080788580f0002a035c64003c317d24003e0fc568000c0802f7d0123d0801c0803c1f00049880481a11080018360c780024867a50000808000832a79a0800a0801cb700b484804e0e99d000480800bcb2db0a08006019b8400842e47e40044085fe8500004c800a06b310004a79b6c4002e0803983009a80801808016b5004530801e02d5ac0030080047f0194c481f814d0540540a74f6c0024080011501775480060800c7322fbf0802008009ef001ab0801e08041e7007f3c801e0d4908001c,
  0x80100f002798814e0804fb700393c80b60801c09000a4086840d0eb80012080365300556480480be6deb0000048028196ecc009208093550035508064357cd8006608009fd00e664800208bccfb000098801001fcf8004a0800805007564801eb7f998004c08cf09100003080387c1900001cc8c3e8000c4c5690000e08132b5001e4480660806fe3001ce8800a08022730571d4805c9491ec01481237d4003c247ee4002a0801ebb05fe208006080375d01c07480540416dc000c2672f4001263e8b0006c05188800a44416b0043c080a9eb0036188158080546d0004e8807e084c96300034c80460baba00036053e74002608002570177288012080310900847c808e08011a107cf38800c080038b0269708042080009511b11c802a08002810065b88026080247f0db98c809c52190c0076080121f02491880480853bcd0001388044157030000615e81c000a,
  0x800d1301cfac802a10000bf0f08c8806c0625700004080057700dd8880a4022720000c08007c3268ce881680800101080065301e98902a6080e20300028c8342080023bd65508808208005f354fa5c801e080132d339d388002080055108007db003f7d00ae08010f1002888802e081d37d00024c801e0800d03115b90804e4ce4a40012080093517d09080121c316400480800a49003e1c80e0082d11f0001fc803604fc10000a080036d009fcc801808009f713fe54805049aec4005808041150321cc80e608002dd008ed0808a08000c708005930255150258c8134400540824f6500034c802808002510075b4800808006a300a5dc833c08008f9075e7481963a3ec000080812619003a30800a1d607c000632937000742db8e800580807ce50006d8801e080109300930c803039cbdc00780834da1000474806608001911bfa20801e1e0aa4003208006fd002b0080063d625c00462fce080018072e28001408002875589108024,
  0x76f5d8047ac5691c0564080158f0046148008085d18b000044800c05bf7c001e08051a300066880123fe264002a0802a0000408005b302caa88018080066506f738800203979c008486ce7c003ac608b80050c611c800281215d8000e5ba8540006080345701a770807869f0a0001e0806b57016d3c800408055d90018fc8026080644f016d908016080cc0d0035c4803c08e2e400129270a800141570600006080014b2efe4c80180cd410100000480100809caf00078c80c2082277b000080800c08000950b67f8800608504310001048018caa64400240515cc000c0f470c004208009850079d8800a128c0400024e9fd0002a0801645000fac8082043818000c0800cb31c1dc0801a0800f59130894801e0804955001c70800425e0d80008081001b000b48801e0805cf9000284800608dc1000187789c0000c080214f0024888006,
  0x5ea5e8000608001c90778e48012080444500459880960802bf3027c44800602293000a6080025103d194809e08007db005068832abfb2bc01860806155000308802401a3c00022080f7e7001b84804a08008718a2138801c0811aef0031b0802a0810189003b048074084e6a900004c80a00802c9f000774800e17859800520800137012edc803821424c043c080016f029d54804e0816471000bd0803c02f028000c31a0a00026080571f0055ac80ac5cfba4007208009fd81a578816e08021e90bbee482ee039960009e03bc8c00be0813d0500010880023358cc00040800035066384800c09987c00081bb5e4007005508c000808817d50000348018081a705001f64806c09314af000014801e2d550000124e824c0040080079f004d7c8048080576d0029c480440d2ea4003009c7df500001480549e5b64001cd638e400121e01e000204b3aa00034,
  0xca1fe000041b6a6800180801139004188802608067bd00049c805e081387f000660801e095124009c24abe400a408062ad0035248112080006b08000a331530100ea080137b0083c482a05292b40206080914500a12080160801f7b00836480800811fc9002f548046083ffa30003d8801a08048970011b4802a080016f014e608058c71310014c08259ab0001b880a808000c701f4f88016081202b002f1c800c0802c090018b4807416cba40174080007f08000df9eeef500485141740058129f6c000e06a5f8009008437ed0000f88006b19854007e08998cb000050803408018d1013548803218bca4004c0800107027b0480060800191013200804202c31c00503e5684027a448a2802d0080041b0a687881322a4d4c0180080055709a17c807208000490af800803208012c10a36dc802408088210070fc8058081d64d000114800c0cf54c00e408003590046bc80605b43640014080028d0606ec8042,
  0x79b00008c08010e712da78801e6c1c94000a087cc55000138802a08001a300a35c80680803cb50037f481c0339f6c000c0801da510c0ec803602d990000e080cc23003d9c820804c25403b60606c8007608003c701f6bc80020801d3f0010588042080029300568c801608001fd0679f880da0ddcb400de0311c800cc02ccb000b201f1340012022f380030081f78004819eb2800260808c470002148028080035909a7ac802c1486b400464abe48000608006d901412480e60c91a003a2025e1401f0b3c93400920736180070050b08009e0808231003944805ecad9400078080454900bdf080180801b370589e0800610b83400088e8a54004208030fd01288080166044c4003e08008dd9854d8808a080317300fc1c817a08264f10005b0800408028bd070548804208006f111abdc80200856dc1000334803a0800bfb001c508038,
  0x8006fd0037688038905ac800780800e7162d2c88010080010d00da28802c1438f000840802051031fd88156865e2c01981642fc00040844f4700020480380801ab100139c801c0801337001074804802eb6c003608010912773208038080635f0075d0805405bca800c408013ed02f58080b40988c8001e0809c7f00f1a4803013101c00422552280032081962b0005cc803a9e45a004c40803d03000e68800a080011b06009c80060800139b55198805ac9cc0c002a08002813f5d90800808026530a2e60802e02cd840030049a1c002608036110037788022c47b5c009c1949ac00260802c17013bb0804608000590800089090c850018218064007e08072cb009018800e03dec4012a6321a8000c0800409044d3081c20ab13c500000c80260800623004880803c0b9d9800341f27e0003208026ad06457c8042080026b0b6408803c2da1c0007010000430d4ee08030,
  0x1bb98c00400464f4001808000c569cdbc8066080179f007848801e08045af04c08c800809c022500001c800c9ae81400b41652cc006408951df0000cc80b0080748d014a8c80180371bc005e0c4ae8000c058a7001d6080024b0418fc801642fee8004408037df01de70806c0be46800d201dc0c00ac08007bb00e04c82de43d300029e0288b40018081cba700009c80720801d21011c7080127b8d24006c0aa9e5100000c80de080fc37003c7880080814e4300030880100801d99001de880080801d8906ad18805aa2382400420800bcb006e80806a0802f29001aac801e1052d00030080a8550005708008022100002208004090053f480080a2424004e08006110034d0816808001371967c082560a068c003c0800d3f020c34800243ca38003008018fd000c688024080f2b1000430809c76c168002a08005c90a7c54802e080120d0022f8801e0800b6501ab2c8162,
  0x1a3e00196081ca690019a4802624530800160779dc02c422a9dc001ed830780008080f78100566881720804423000f3c805a1d457000324d443c0012361768009008030cb000ce8800a2ade3c00200803cf1060bfc80420800b5d146ef0803c0d7cf8005408033a1050db080720db05c009c08051e3000b6c801e0800463033218809a08006fd0aeef4819216e54001160800b5701a0d483ca0804d2900228080721ccdc4001208002f51a2ea880140866c37000050803a0805a170011048018081a639000a2c80987dbc94001c12e13c000208002575a3a40800607d9240094081d6b70008dc801e081c6690007b0801e0cdfbc000e1293f8001e08c95c002a0800ae7006f08803c0800dd3005db080780f388001de1445dc057e0827cd300062880480d7668002201ec2400060800dd5016698803c081656b0022b08032433f640054,
  0x4839e800280a74a800020b666c004208317ab00005080700848ca9000090803c08001d32f2f08806208004551de3f4803408138b3000234802407c65c001406050c0060080035b005dbc80100800059080023304833d00125b2438000c080ebed004b00802a080103d016f748038592244006003ae0401c0917a0c00501530a400ca2d0288037e08009770018cc8318093abc001e080626500a6e080080801cb500dfd08040080001d11b170800c028608009218b53c003a2b48e0003e0800065ab67c48022540c600056c19d8c001249f510004808055d9003200804e39b3d4001811d8a40012080112d0174d080460713f400a2026640009e1a839400720802a1300b32081c00800259080042500eb2100440800d210089f8802a080234505bb4c80c4080139f2c625c80f0021a440084080014b00ae9c80983f4c6c003a02ed100008,
  0x2d3a880132080b5fd0089e481c208001c107c060800a0802a1d000bf4802a080560b01eee8806005ac48006e080024b0b72e480ae09950000ca74ca9c00900801e070cae248018c87aa400149d6c4c001c0802ecd091d3480200900fc100003480300373ac0048080360502065480580800175264fe4800808036070004848022a22ec801140431a0006608057c502a60c85cc2dfbd400dc2d11dc00140c219e100000480a60951f0002a0273cc001a081753d0009f8807808063c5000b488004080101f14b7d0801277e854008a0805e21000a3880502e55f80066080099b8169c481300819def0000e48008ab130c002e2b8d2000140808d9b000db8800a08007c3016b24800e0ab5d8002a080159701b034802e080050915bf588044034b10000c08016a916e748834808031c700516882e6081f2670012e48074080028d080adc810e25e2d8006a08005951984a4818e,
  0x8043330006d8800e0a2f14004608382000aa08428ed0000a480221bb6e8005c04ea100010089cd990000f080181000011551880802408001372cc92880020278d4004608025cf01363880300827bb300007881ec080156b017cd0803812970003702a9f60000208003c700599c839c082adb7000724800608000bf019bb8801c0802737002a60800e080510b003db4801e2223b8008209a38c000c080501b0003e4803808007c30da69c8112032808000608005bf08005d1002b5d00020800cb500a74880940808a5f0079e0802a4bf3cc0062080e0b90069c8800c2a1330000aa062e40044080c01100463c80160202c8012008024df000e88810e0803b450006cc804e080116f000cf0800206098c000c068edc00280ed234007408021e5040a2c802a26522800300802ce903d67880fa07cd6403740802f7d003ed480060d3a80000a0a266c005a080cb050015d88038,
  0x2b3a10008c080010f027cf880180857d9d0001d8801008007bb05785880561071ac00a61f4190000c080d7110003d8860208020290dda7c8036150c38001c08019a3001e908048cb4b400272a6cb4c003c9fab1400526b43c000320362ec006a10012cd0011b88060020bc8001a203a640022080150b006570801a080448f0434cc80121e53c80018080137b1bbf08801c080098f24d650800c08018f5007848801a38a6040018080c68500081480340bc4b4000e191330001608002e30137f48026080065b8c4b48814208000b5080013901ffa500a20812805000150816a080355101a95483a8080057701f07c83720800fd90d7108801608001df400dac801e2b0560004e08012df0498fc8030080fb9300030c804408055630199948034080021d12dc5c800c0821fe9000204803008004490964ec808408493c00146313c4006c08001f7014c6c801c200c04001408031990004dc80a6,
  0x800a4900f5288008080132d000bd8800c082065d00109084d2488f0400320538d800180803653005d38800408bb92d000030800c435d68029c09ce60004211ccb4004c080b61b000144801a0fe6f000460801a1700120c804a74cff0000a2288ac00fe080008908001074d80610028080015d011cd0801808036af005a608024080f0d9003f18800c080ea85003fc0805008002e3080059300eba1005a08466330001548046452d6001520809ce900e20c8006085367d0000b0801c28a59800440800047102a70835204f704000e0845b4d00017084b40800133078d0880142294e00070a0f14000142812e800160800a6f02ed04800207af3800ea08aafe900002c805e12445800260801d530ed224803a01dfe80042847e9c001e1d52780062080463d003c5c80160817e3300013880300805903001f3880ec0804969022a50807c028cc80002080106900907c801e0807db7005a888004,
  0x800233479d0c8084cde6cc000279ea88007cafc56000381297d0004c03c8e80062c4d6bc01da082c61b000b608058080016123bef0800c020f2800661002ce9000b1c804458db24010c043ecc00bc0c816400600801e3d00361c80a80807fc900106480be0abdf8015209d901d000014807604fde80056080263b0033bc805802e704003e031900004c8590f8001201f2cc007e08008ef005808806e57e87c001e09ef5000580801ab903348080480800ed501137080380800ae500898080be0a6914013e08004c10037f8802a0800581064b5480b408780710001a4807a08037f3043a68802405cb10004209500c005a081c8d90000f8827008010b1026528805e0d2eac005c0800527915d24807c45803400320801da700281880065a1dfc00540810c19000f7c800a3619e0003c08ce6db000018800c0cb070003c,
  0x8c178003c0802e850004e08066080112d010c5c8002076790000c01c978004e0809c4d00028c804e2740c000fa080594d013ac481740801e170088ec8002047da0079e08016a9008b34802e080006d071688809e08046d501b3bc800c1da66400041bb61c00240800049080010713e625002608001010e0af880880f75480032b0472400040819240038080040700438480425c22b8000a08002ef015edc80080800a85019e5c804808012b5090ed480040222b4000e080800b0001d0807234c414006a0800cb5043cf8803c03d1a0010a08024d9052eec8046833940002c080bcb7000ad88022086a3c00504bd9ac017e3845b8006208010af02659c80ca08005771316d0803808001b1b57d40804608006d900387c802608031c3054b3880843a976005020803b2d05799c806e07db000048b3ee500042080033d04bfdc801c08018d908fc4c800e08072a3001d48803a,
  0x80018500aecc800e4763c000240800841065078804e0857af10000348088163bfc002a02e248001e0e8e5401040802f4b00544c80b2088d8030000908566080004308000f10d4f6d002a7d8cd000600802a970b35908010181d10002608027af000b6c804c06644400840e138401880800137021d94800a0b5ec0001a089777100007c8028335b2c00320801d990021688018028c48000a08001bb08005fb0095ad002a01dac00018080201b0ede1080b0175af0006a17be8400540805387000d7480c661105800260375dc000c080a72d00253c80a006d23c000c08008bf2fab4c8054080008908000e9035dfd00149a9f3c058e0802c810011808232859bcc001a080057712a718807c080f56300135080061c6d0400140800185080035900d43d00064ef47000286566a00030069c00002408013ed03ab18805a0800061188c64803c14a624000e0636b0004c,
  0x809f730002a8808ecf35ac003c69129c00320810d810002b08240084364f000070800408016692e4e68801a03fe5c000c08035b7003a84805808f52c0024080ee4f00018c816e08000490fe808816208006bb07f5cc82120801fd3002200802404da58001c419e80004a08003290067cc801c4b5f64001204f710005003d8d0000c0804025000668801e08000c10303a4812608004cd05ef7080221724dc00860802441047c00812a080028d1e189c812e0844e6d0000b081b4080077301b1c8814c080ed37000d70801c0801867060e58802c0220c000c408000610917e8804801e258000c0849cc70000308030082b1cf0000f08002733b5c00280803749000bdc80621653c8031e081dcf30000a4804008baac00bc02e25c00360802dc7000608819008045a30047588042080010f2eb6fc80c20801f7b037db08078080166d0013a0802855bc3000129cc204001e354870002a,
  0x29c3f400440841fdb00012480160800f2501600880ae08691c008621091000a03a671000f0071c70003e0804e3d000e74800a0800d0f0056408020080741b000800800a08008216826a48032100005938dfb8801c368df0000208007c30141648030080a0790060048016080575f0009c0800208003c7200e8480060d9b7000d20806d7b012cdc80280bc82c008c083b9a100044c801c081d581000da4806808002ef03fbbc808e08026c902118080a80806631004f50813208004090089ac8180d42f44006208aeef300002884542706600068081b9000a80830c6100014080040803ec902eb78801a08028510018ec804074b8cc001a0cc830005204a9dc0038634d74008ea78320002a08007571c9914802a080394104885880081e2218002a0807bf1000394801e029fc8001808127330001d88066063a24006c7d83e402680cdddc003008050530292148026,
  0x8020fb004b6080260801fff0148848004080b269008154804e0816a51000150811a080011510542c80363aa850003e08500c002820a33c00021a738000069c3424003c2189cc00040800c6d019b9c808c080050b02f4dc804634b45000f80823f5d000320801204d23c0766085491d000030800208118c900167c80100800af10628a480c20210280036080288108c8f48024296b3c000a0800c890c8d00802616a05c001c080038f00aa648026080036d00a45080360858bc70000f480166ee638004e0800ceb238e5480300800043080009766950500621371b8000c0323c000c6a5025400240801ab100208c8042080181303f1d88028080016f0be1b8801208023590e5c5c803639e358002a081386b000354807203c33000488ea940000e08011830013dc8022271560003e080163914c38c8076081c175000c48828a38e5c403ee0801ce1023268801408005ad364720806a,
  0xd81eb4002c33d9e4001e0801a93089c2080ac080cbb90010f8801a0800d3d0086ec800a0a2300004808025d902775080300800d550040b08020030a90005808000e9036f6081ca03d834022c08027370279cc862008258850000f48030080232f01e1f48046174fa800140800859017a20802a1c6acc000a0800647004638800208000bf080043f06c755003a080036dc1f500800c0bfb68003813931800160803c0101851c804e083669d0000f08008167ea0000430e08800a80803d6f02d34880de0800bdd001944801a0801387000d78804808014992f29e88012085c06300027480100801ca50152c480500806ceb008384802e1613b80018080012512a6f88012081ec4f0004d48092080269f00af1081e09a1510064e1859b400120800f5301be90805a27dbac003c0800de73a94cc802808004b1ac047c80304454c4004a08017090183a08010068a0000020935095000014801601d2b00078,
  0xb132000100aa280008008052ff00ff80801e08010f12c27e4802a2831b0007c02b6f800ae08011a5000cfc8192145fc801d002c1b8011839fb2801bc080586f007a1080fe080389902912c80ee080010740dd788026080217300296c800608218c5000100801e0baac400900805261001cf4808214aea000020767b4001208005933f0488802a080026b080044300bc0d00300617bc00041d3acc001e08005ab037080800c08e205700001880500936f8007608abf400bc7284f4018a363db0004e080038b00e5a4803003995400c20800f29001330804208037ab0208dc85980800517012c0c805a08007b5003f18800c0801307004d70801e080010f15ecc480b40206c400500801237002b9c8030028954000c088813900001c80460802cff0089288026238de4000a0214c80006bd85a4000eafa080002a08003970608fc8012080058f58d638806a,
  0x800dd5590c80802a081918900031c8012080ac370011d8801608008bd0042fc8042080030179975880a24ba1ac035a02c2e004ce020bd400184219ec003808008c30530d480161445280032080c25300269c80840805da90061f4809a08a83c50000188006085e0c0044080b43500356c8012080036d63a6a0803c89d0c8005a0810a0f000424803c083262f00008c80120801e070e958880060318040012080545502ace88006080074b39e5fc805a0822f870001d880e208008cb0c28ec806e27d208000679fc0c0016084cf79000090803008002c500b8b0805c081908b0003c8808a091187100001483100804ce7002d24800608013432c6d4880480800a3100db48801a567bd400a6080635f0011b8826a080102b002c34811408004b113e84c801a08ae48500005880ba089be3f00008c81c2080224f004d8080ac083cb6b0000d8805c0800b1100c7f0800a0ab09c000e0800083400340801e0807faf000af480be01a5c80074,
  0x8024170052e0800c0dce48002c01e49000040874eb50000d8800802da78001c0328e00050080020b08004b100b98101240800419371b0880720801a7b003c0c80c6081b7bb0003a881820801afb08ba5c83a6080010d040c088186084bf8500006c801e08000678c7510801a9b4a64007e0801079066e00800a02ca54004407e22c003008006a12d8f5c806c25c0b400060f6160000a080116f00776480560806d5d01afe0804806a2500030055550000c195088001e0839df30003f4803002b0ac002234522800720801f9d03f99c80900801ab100252c80a2080072759ef5083600232b0050408008154d5458803808080ad000478801608009710030fc80324076f8000a02fe2c001408010af0026fc800a16ba98000808048cd01d2d8802ab16afc00120455f000720e6e7c001e1b0890004e13449400040a311c000808081bb00380c801e,
  0x65bd8006c080abdd004e8080ee084985500012c825208640000f00800dcd00a920801a07d014002a0800b8d0017f880a208b714007208005f3014890806008aef2f0000b0803008052db004eb080526554c4001a08155b10007a88082080a9850007bc84080761ac004808006f134caf4801808018df011d6c805a08023f3046290802c807db8000a0800eb901308c80502b1714000c080007108001cd03ceb5009a3b1768003e08001e71d554c80480800f31014614803008009d90799648040bb673400e0080050b5c99cc801e080ba0d0011b080d60803581008a3c803202e2e0004e080040f04f2a484e616b4b80300080089b11cfc8800a080055702967c809c0802f09000b34801a080006b08001338a989900466531cc005a08008277437788018a69a880036080c90500804c80423dbd6800661500540044080463900d934801608005b3012c7880140fbdb000540801c4f0059688082066ccc0012,
  0x25a200006008003050218c0806c080cbdd008ed883940800b99735cc0830202da6c01f008012cd00888c801a0862b80082080356504016480146d5b8c000a027ee800a408003470229a0800408099bf0004f8805c01b760002a0d2f1c00340803dc000e0497480006080399500335c801095f1b4001e2e2de0000816ff90003c35e298000c074e00003a080307900900c800c082403d00038480660802af1024a9880120800eb7008afc80b408004251d9a84807208002dd0878b883020800c9d01ce2c800408000ad0b622c800e081f3630000d0803a08001a5080026502e02d04e001e9e4003e08050ed0006e080460800af30114cc80a8087cc3f000024811402abc4002409f5c4000e03e498001c08004090123c080200800595003b80809c1a9a28005250403c00262c418800120abd94000c0b633c00d25831a800305cc6080060,
  0x80181d002db48012080016708b698800608018b900939c80180669fc0218107fa400905664dc02ca0800313688168827c080029316a830807211ff2c004e0a7210007c3f1878002c0800a2101dbc0801608345b9000294801288b6f0003eb19b4400346ad64c00080801b9101a57c803608079250003d0800a080215b007d0480120800aa90608e88048085903f0000488050080077300819880460803259001bcc801a493108000a02475c0050317fcc00460820a4f000078805a0309e400b40801039074e8c80ae01a3d0057c08001a30481c8805a047d8400e0081289b000ed480ee04558800680813ae30001288102080012509b4648082089bb000c6080467b002364806c65559c001e0800ed14a2e908002311ec40028816fb400260800089182290804c080275f0b7cd8804a0809b7700a0f48006bc6fa8004e08016a9031dec802808004e10093b48056,
  0x8010510066f8801c08002e3061fe0804202408400d208005770040f8813e080f79f00156c8012027948000e081b6eb000674803008046a9011aa4807e0803191014a20800a0800223330ad4822a048248002a080011b0af22c801208007c305c50080820f438c004808002a1081f6c800e080035900499080160805437003624802608350710003388048080afd500165880461656840014080086900a8ac802201e7b0002c0392f8016008001eb08003fb007ff9004409ec3004200801ec70299308114082bb590007a88250abcaf80044080010f080043f0416e10066080701f0123c4802a085c6e9000100800408011e7277938800e03086c008e0809ff5005f40800e082f94b00029c80100802fed01341c803808039a700060480720af5d0007285c84c000608085cd00f740802e08000478062a4803c080055d00af14802a082cc150004f8800c0802a89006c008018080013361a7908014282a8800100803bff005b98808a080bf7b0001d481d4,
  0x8172030000a48024087932b000184800a080132d01a010806808077e900c700802408786dd000038801008009ef002448804a1c64e401262d1ac8000a080b713000144804ebc3dd800260802501001604802e080023b05a7e08074080010d01010880220265bc001816bd8c0042964c80009004fb6003fe30210402f208009f515c78080c80805cc9001b5080280244e0002402bf980018080e68d00019880300587e80014080c2890002208046bc04cc005a03db60002008004c7008960800408010f1000df8801e0800f5b014cdc801a0824de1000218803a08004cd2169b480440800df313bf8c80cc082146f00014c80a823814400161fe888001a1d7cac000c0327ec002a08008ef005a98804e08009c7009bcc801019200c000c09b76c0084080357b003edc804ebf1a80003c268ab800e001cdc8010c082914700009085420800455080064100377d002a,
  0x8011a52ccb14801480e834004e054890002402ba68000c423bf00046080046900b874801e08016d3000f7880480484c800e62d188c003a081fcd30009d880fc08000130c4620829c02cfd8002208009050f27fc80360800233009f788054080009d024ff0801a082ed0500022c83120d1c4801449280d000ea043fac0046b61e7000240801697053d78800634e33c001403b7ec001e08006fb02e50880368563540034080031da0c3148072190fe0009008000ef3b730080069cf4d4004e0802dc50895988026080531d024f7c80e8c238bc003e1369c0006a083f2090000b480da2a62f8000acaba8c00682fcf0c000aa56240008a0800527004d1c83aa080846100c9e882c80800515020b9880e66092bc00460800d790829b0807a0aff6c00ac08017f30009e4801e08006179109c88014424fc000363edbe40054,
  0x811f8900221c8094080025179a4b4813e080166d081c008660137f4000182d90300038098da0003c1594d8000c08026c9002c908012080080f0253dc80a808039af0014d4800a09ea3ff000018804a0828b0b0009448006110cf8004c0849a7100003080420800fb51c0d04801e0819ce5000c308020081a56100071080060800b2300cc04802e0f361800501e18680060080b76d000a2880180800185022e2880040800e2701071080021264ac0012080ce47004f588036080010d080011502f14500300371a4004e080024100674080069d6274005808b785f00006c8026080036d004f888078081f9a3000118803c082ef87000050800a08000c5011f1c802c022b94001c081666900081c806c0846c3700003c843a02806002be0824dcd00056c826808042cb01a3c4803608008c30118f880080841a2b0002c8806c0800493009c4080220805bd5017de4802c01f18c004c51e5ec0024058494000e5b2028000a,
  0xa74c00012220a4c00780806f7900416480801a099c0006717160002808024a10171f080120581f400020345c8001008004cd085728800c080360506195080f01d9a300008854300003c05cb48005ea967dc0024080a7b100a2e48020082e4d500014c802408bf57500002c800a080037104d65880aa081219f0007b4807e1d4c98008a082a3ad0007fc819808034bb01c1ec80be02b18801d605080c026a083af6d0002c882b85ca86800a61809fc0012046008005409b85000aa080d03d0041fc80120800d556e65b880220afe84000e1979a800100807baf01843880080218f8001027538800020804b5900c29c800408002831670ac8006030ed0004808002ef07380080dec3114c015e21b3c8002804066800ae037d1c0038081295b00013c802e5d0cf0003ec9682c001c0800665003e1c805c,
  0x43004002acabbf000428b4d04000408ae6f100002480080cd7815000004800608a8d800c403f9c0004408005db977d88801027295802fc2474e002a4082efcd0000a882a202a80c0012048ad0001608003550055a4803e080020b85bc3880583e2d8800560be91c0010080d8250082ec802c0801b47005524801e08b4a8002204d0dc005c021d640024082a0b90000648046277518008c01f45000820802479041dfc8066080fed7000c00800608024170a527c800c01ffa400480891bbf000084802a1ac658003c0801541003d80809ebc362c002a096010900001080600800295daaa708028080040f00db60800c08001f308006a1008a7900060816ac30011dc8006045bd0003208010bb0021f4813e05cf5000480802ce90485c0801c711be8007a08013d50039a480a8080007108002bd0471d5003a08006f7004dd08050080016762183087620803509000a3c8016,
  0x8000c1020eb080c008000f103f750808c07aaf802460811f4b00277c8006085543900004080220800095034f2c803ebcc900001e087f51f000044802208032630448808024081bc55000138800608ea77500003c801e08002391918b08018080019100bc4080c80800ae714a3b082e248c44c019608005e700e04081b80801f850020b0800c080a855002f088022aacebc002608001cf037108801006bb080050269068002e08010af002d0c801a01d3f8003617164c002804de1400ba217c08011a0803ffd0063fc817a0800be9004380801e08005fb01f73480503e443c009a0802203001d70815c089718002a0889a4000e080001708003290c19b9001008017e1027528801e28ba8c006e0802d1d005510820e071c640144080044f31524c8126080062317da20809c080042702fdd8801a0808f3f00062c801e0fbc48003c511d000052080092300a1948002201698001e03c4b4006c,
  0x360eac008c08004a30fbaa480120bea90002a0e9534000a081596b0009d880fc0816bdf0003f083080801087060140819e020ce4019808024a100341c828e080a41d00021881d4080359b002c50800c0356f800100803c6b0559388044080a3c700227080043259080008080032b0b6738802201dbbc000608026f5079d888048305058004208ac54003c08032ad04ba74802a0800fef0bb3c8805a2e59b4003008000a7854784807276af10003c472c38000c080c5a1000180801808008151eb3d080780ae1e0012e3ec3bc041a08003770831d080180801ad50063a080220802b31000774804a0801a3502a928808a08023f9002d8c801e25f64800162a98940156059b2000368e21a4004808118130003fc801814376c003608001a300fa0880180803ebd02fe9881206b28a8000e080078d005eb480c6190150002a59fb0400400801e0b0012b48096,
  0x4aaf540078025aac00080802fab05ca94800a5b644000b6521e5400a805a2e400b808002a504a97c8108c9a07400a2080665b0003c081929e92a4047408005bf027c2480147bb2dc00240305bc004208005db008740805e037284003883387c0006072da8006403b4c00020080283d001480803c3a8208000cac2a70009008000c7077ff0813c0216780012080204700660c80260801a03000cf88004080025909dfe0800e8967c4000602a178002823fcb8005a08019490176f48050080110b000e3c80a6080034700886885480ac645f000008817e0855bf100017480f608010e726769080021d2c9400060800e2f003040802a08025bd0332d480220a78680038080dc270016a88004080044900b910807e080051527db0c806601bb28001402aa400094103b780026095196f00001c801805f74c00101c626c0048,
  0x260188007008009f7c15fa8801a08012310038ec80240a532c004e0809199000fe0806c0807ed300039880360a1ccc01c60800b0304a25081f80a69200044050cf8005a094a0c00460800ec30ae0d8802c0806217002b008072093399700001c8084736694003010cdfc00460803419010968800c080047f3e4db0804e0808d41006bac805c080421f008e9480480800d8b076024800c08273af000afc804c08550c005cc9fb2c004e096123900002880ac080004708000a3cacc51018e08093b30029cc807208026d501c510801808034f10261e080520800d555d0da480085b0dd400520801271001ba880840805abb005340808c2ef238012ac24ad401d0019c240360b47f34002e01eb28003c080009dcc9f6080ae084360d00009c801e2ad698003c04f050001410c0580054129a4000060800ddb005a94802e08b39800680803941002168802a099b240070,
  0x80020b00d3e08026080d3c9000c7c80220800a75003c9080260aacbc008208001af3413408018354e10007e05391c000e0801297007a48800408009f584e1908068108520003a080187d000c6c804a080026b080065300cdb901080824a25000428800c0806731000d70805a0807aa1006d4c808e0f03600060080c2530019e080fc080a52b0017e880d408018b3003bc0816808039230052f0813c080031d08a85881b206461c01920850beb00025080a60800cb91111ec81224adee0000408031f7000e28806c080017b159300803ca094b8001e080065300a8b4807a111aa800420800e71021d54801e0d11c80012d8a6c4001e194318000c809c6000520803c17000abc804e10626000126d5fe4001a0802c9302b20880100800d69006c4881ee048ebc015a37aa78028e08167ef0005c48006c76050002a08001c101a97c8038ace1540064080010107f6bc81921e5a000014,
  0x80141b0150b4803204b5f8002a08085a5000bec8004080bb3d000d1480380800f290a4b6c8042080090545a0d880640801fa500186080200819007000a60811423ff3800161ae35c00b6703ae000240acbf3d000008804c080010d160d40802c02ffd8008208003d10dc91480323a2880004288a7f400e4175d8c005a0802dd3042880803408c59802c03f71980322966b94000c0801f9900180c800c081331f002f04803262d940005e080970f00810c8078082e9a900024c8006309228003c0826aeb000ab0802c1fb71800241607900012080456100056c813e080033b05dd9081a407aa58003c05d6b0004e0808acd002b1c804601d3b80024041e20004e023ff400063067c8005408003b3004350802408002ab009a0880740802225003b2081b6142444009c080366b00136c83e2080074f002dd881f405cd700046095058300000c8012,
  0x8021130271c4800a080166f00db90805423b848001408067c100184084500710e0003408114c10011e8842e080341300fed4802808ba9a100002480548cceec001e02aa68007e0280ec000612e3a00002083a1ff00004c802808004cd08139c802408010c901ce3c80480800ae70084e4804ac456e00006082079500017c801e08309370000c88046082966f0000b48012080245f0006788032080d4b10001848082080019102958080360808b9300717c806e0798b800e4080183b01dab0803c08009890230c880340a8150006c0c901800020800305005e1c80d008007618da11c802c2b15e4001c0839d61000504806205ec40008a0809311000434802e0808f65000930808a07356c00b60804d5900463080820802f4102d1bc803608027b902f6a080b605efc40532080010101833082281157400012080b07b003e94800801dbc4005a080b2a900849880182c3138003408002a500dbc08012,
  0x805f1100366880280800d3f00202880de0800fe939b31c80080808ba30028548012080c4eb000398803c7649900228083fbed00016084c2bd2af40052080020b00b7d8803222b37c006003968c003417a87c00126a3638001453d2e000340803533009b2880300802fa501f2d880d208001190369b4805c21e38c001e08000e904718081d80807603000f3080020803dab01169c801008001fd080023303537d00480818c5b001d648012b8c8d800f80800779a15f58800408009a903a80080080624d0001c0c0d08000c01fc200090064080060c0800c73007f38808408004cf15e1608044055bc80012092546d0000148034080305b00063c80440802b33013d448144257ce4004c0a689c001808043cf0004a4801e441888008c08000b507412080420d7b54001e080022d029fe080280800013080038f5afa510026080063d0fcbbc801e02d658003603c90400a00800313017814805c,
  0x1de14002a080033500723080ae080007104d91c805a05868003200800d2b03d94080220800503003c548066ae25500038080c7bb006a408030080467f010c60801e08007611eed7480e208003b303d9e084d439b3b800180801f7b01504880140b88a0002e08002398c634c8002080007f057200800602225c00160801ec50160f8807a0801e1300112c80300802a73003a0c80760800185a0600880e608135e50016b4800680b93000940820b970009a8804e08011ef0024cc811c08013672f82dc80a83d08340082152460005a087a06b00006c80380213bc005a0e4ce800060841b5500014c802e0802d490027608044299d0800060811069000c2c801c07bb34003808002f50154c48078080050900803c8048081f54700008c806c080022308003df015b3d0006204980006052d140008a080326b01b934800608f739d00002080303a9b40006c181d980016080213502c7b4806c08000a711934c803e,
  0x71de64000c0801f6700e2ec802a08057d3000f6080aa081827b00014c81f80810c0300050c812601afb0008a080276b05369c80be6cd680003c157ea800180805cdd0006d8803008008330029e8801e02d684001e74b50000c8080051506e1b080fc08133330000f8834e080271901e67c804e27c640000a50e5e400360816abf0000c08006c1179c00427924b00074299d9800580817d0d001308800e0802af108686481d408008bf1c20dc82460840e80066040e7c004c79f89c002ac88650002a08208e70003b480181918a4005a08018c124b1d880060809167005a24804e0800a930175b080740752480016080f8a10009248030022554007e27dec0000803781000480800cb301d8a08010080009745858080540802ee707a44880060800061080007f0afbcd003035871c002008018d906a5a480164a9d0000f8381ad0000a2b7154000c,
  0x68cd7801020302dc0030099b2c900000c800e6ebc5800d004d32800fc0800e570036c080500800649740020807e0887c25000034802e1397e8000e0800fb30432148004028d4c008c18c034001c080026909d3148072080069d002790804ebe344c00e6019f4800d008024d70c92e8821e080050b00aa6c80f6080004f08002571b46c102d008100f1000260802a0fd034007639e6a0003c1572480020095559100002880040800acf006660801a1e4e5c000c08323870003bc804c0748a4000226298800a02b3e78006c262020003e05cf6c003c03f8540034080283107c88480786c360c005c1000013d3b7cc80100718a400de08003fd01e840800c08062db008bf8801e080031368ab04800e08001a300d7b08054080ea8900398880700800067080047f05bea9004439b2c000e4082db1b0006b8800408006fd016b30808ad7859c008a082bdb1000168801e,
  0x848e9b0000f880a6080105104e7bc801e08e534f000030800c080035b26e00880803e2138001601a34c050c080251907656482b804abc4005a0803aa5001430801007b2d0006008001b1009ab0801208002570f0abc80360c58200050080068310990080828af86400b40f4a1c00320800b8917d7d080240800fb50010888010080183700b6e8802405208000540803821011598800608b58f700003c800c38d0b4000201df3000180800347234f80803408002930800655005989001208047fb00324c8038331acc000a0e66100072080022d044844802a0800cb33e2038800e0801f51007bec80042c970c001a080298f0031a0802408010bb03dc48800a023dfc00120802f11046c20801e092a8400660843d9f0001688086049f9c04c80800cbb0bdff4813c0d7acc001205a12000bc05b838000c080074f18bb70801008000df0af2f0808c1ad51800244b06b0001c,
  0x69fa54004c1905b401da08000e3010bc08018080483d000db0807e20a09c02c008007cf08082480040895ec003e1596d0000a080007f3b9db48090a32e640074082ca6d0001dc80040eef8c002c0800d13037c0c80960811cdb002ae8802e1564d40098080103d00e54c81da08000b50913b880240800c2f1018a0805808019c710ad90800603e5a4003c080420501fa64802408002c502592c803219d48000cc0809f0500023881203c6818001008234e30008288042080120d09371480ae0800ce530ebf8801e0604d40060080191b08781c81f408568130000c482b80833a250001cc80040374f40096080926b00e0a08024247f98003008d66cf00004880180801e4f14c568801456cc6000280800b57084570800823c440006406bf5800fc0805da3000600807e027924001408074e1000d4c801608016f7036510805c0b8418001008001cd080020b063319003236760c00ae,
  0x81bd930000fc80de04d8200054080033503c19880ec080047f0d4f20805e08012bf06ab8482360707680012033d3c00120800dab0992f0800a080848b00b16c804e0800d2d505f80808c0803cd1002548807008003fb080051100c4690084080538f003a80812e0f31ac001208064a3009a0080480801b050b4d9080120c6982300000480b2080ef1b0062e880a8bb7d4800a237c92c00260bc678004602b83c01580803dc1011eac803a0803cdf00ac08800c03e040001408006d3bdea68804e062d04005e08005170066c082480791f001f0030e10008a0803b9b0554dc8012080004f319728801808051a100ca9880ce31c41400341660ec0026080091d001c4880fa080550d003084808c02af4400120802263077ea8809603af54007e08002d7095a40820208059990009e4800c0801a030040ec806e0800e3500b2e880489e57d8005a0800ab500943c80300801efd003cdc80040aa5f2300000c80c8,
  0x1822d4004e08004c1b86e9080140825507000878802e0d7c04000e0801b370de37080e808000c50f258080e604eb24003c07f51c066a193998001408064c100074080341002d800180800bf5002c288024105c600006310f74000202cbd0011809252000306633c0002a02850c00028edd58009c080043f005e108046920c34002a0801337000bd080562e903400280815233000ad4803e0558e8005441f3f00220082a815000270806e086571300011c83b80d6164001808027a7005a0c804e5a10980026098b340262080014b08007090174a900140801d3f03f020803a6089f400420803bc3008bc8802608010910034c4803c0801af300b494804c0800a130083ac801a10536800226bb08c002a16d280005c14a9f800a208002e3080038b0089a5006026483c00825abf400110cc15e00024080924700e428823e,
  0x3703cc003a8099a0005008004a909fdc08016019944004e049e78003208005f35ab22480c64e7d48000c2fa230001c0800577003b88800205fe3400a00802263001d7c803065ad7401d66582b800be1c3464008008e16c00ba03200800901519e8000601a674000434e384002a0d1790000808001fd080035b0079a100c4d0fe18003c4c85a0002617092c00062789080052081f3b1000924801e08023f900caf8802abca6fc002a0867e2f00018080d808007610d22d082840800295080061700c449036c0801bef00b770810612c714004e0828261000078802a0802a5500165c805a0eea40007a08000ad0800191014dbd00f00800b3f005d14801c08001a5033a8c803008001af080033d00846d002064bfc4002e1648c8002a51624c00260800f6b0841a880160829b6900074480480800d3d01ffec805c0803a630368b4802e2bda18001e,
  0x801eef15043c80160800529009300806608ba1c0036157d8800a40859daf000080806408007cf032e68805a34ca040050080808d00083c807ebf40e8003408001f7035700808c08005090f7be8800c0d301001661121dc038c157f94023a084e4c900024880840801a3f00d610805202df8400320810d1b0000e8804e080300100224c80d21e69c80016267cb40066330030008a0751ec001201c45800a2034104008022a4ac004608023ef005f2880444191e000ac0802c0f0190c88020080033b08003a1005e2900120800bfb01e71c801c0806b5f003f9c809206d258003c09564850000108004080eb6f001e18814a0d3854012c0804723002a9c81500802b2700264c84560800e8f005fd081dc08004e10188a8800a080001f0adf3480080753bc00100800151025e24801201c350007a07210c0006aaed300078525bc000128d544c0024,
  0x9c9070024a080073700285c801a08237190000c8805a0801079001d248018d1b2ac002816701c00440800c912127ac8184084f72d00003c803c0800b89010f2c804a08a3b4d000038800601cd5400160557a0000c267eb8000e08001b1054c1c804c08006170e7cb4804e510198001e080246b00732c811608020290ceb3081f808004b10330a0804c5262780002bebb24006a081b4d3001650802c25cf180010248fb8003e2b7e9c003a02f1a80032080151702dcac80f40800a7501bad480980803c650055f4809c0c722c01560801511000bd88028675dc800f204dac4040c085c20900003c80300802239018cfc801418703c004c43a7b4001e080ac3700024080900807415005b2080ba0801b370d1d84801a08006112b77f88022681e6400ba25d640013e0800b032ba2bc800e119f78006c08030bf002170807808007d3027a60801808f37630000108042,
  0x1a0a00110088130500004082e00803bad003c00800e0801c7300389c801c0801087006d1480320849f4900005880580808f4b009fd88008063638007008002cf0052f880140858f9f000280812c08088670001b880ac0801d95028b30805c1721c8005a80a9d4004008000892e0fd4802c061e4c001008007cf03dc1480500801cf900104c800a0223c800928fae540088080027733d1dc80d40801e9500282480ca0abaf80062047a44002e0b3a18016808142870000d88234a7ecb0013e08027530e33dc80cc32abc4011c08366670003bc805a08029750136d08042698d64005a0ad42fb000008811e0800d1f31ff74800267d8a80006144a04000c0800b5701fc34801608001bb0320b88024081095d000120806e0801843052e8c801008036f701f4c4810232d1e000fc48c6180038112da8003a081e1490000e480c20800ffb02d680802a08175d5000124808a08356b90001d882f4,
  0x80ecb90001dc805a0cbb90007808000e95c482080461f0e24004208004fd004f50800e080399500329c804c081461500045c801a080485b00ccf8805a08004932236b4803612434801baaca9f400680800ffd1d96148036d7676800640802831025770814c080021d00c5f8802a080154900334c80c4081068d0059948128085a5a100007c8042080229d0065188004039fc0001a9ba6f400d608010a32d8be0803802b070000c0800f4f04a468800c44dbc0005e080b3930018fc80681ea684003a08005cb00e4c08198080013d080018515ba9101740800b2909eef8811a02282403360800c0700a90880442b028000c0080276b001f0080040a1ef8004208000b3075fcc800608012b50045d8800208d085f00001c8006535888002455649000600800be903a25081cc03f048002cbd5c20001c0800a63002688803224cb3c000c0d18640018372d04005a331b2800f4,
  0x8047b100051c800e0800c6d00de10800a24cce4001a0801357005048800a08001f719746c80720912f00012080bdef00012c802a1234380008086858048a0801a6900087c80a8080c17b000d5c801e04c248000c08b9dcb00003080240807bd3003618808c0a6f30000608001a5068dac80783ca984001008151130000b480a41e84f400b808000d302f57480023c07a80004034890006213ba4c001608008cb2a65a08018080026bc1be10806608e71af00003c801e080051b200508805a0800f43021444810408008ad002abc80c0026dbc017408f8b57000034801208152630000e081ce0800445005e64808803dbe404040a6bec00249429040006081e7b50001b88078080041b11d7a8809a080202910298480300803bd1009b4c80241f2a2c0072080121d000fd8801a08067510019cc800a08006cd002a60804208031c70027fc8042080467f010158803c08007bb05da2082ee0805c05005ab48020,
  0x6fe58004a08045bb0004b480c4d1382c003601fdd00006089850700002480140805d6d00353c8004080065b01317c800608685fd00019880309c6768000c50e11000bc083633b00005880fa081ca47000444834a08052c70022d081781baf80000e0827cb5000674802208004270037e0801408020c50f29c8801e06614c00101adb7c00c8525ab400540801d53000cec80be080f805002bf880480cd1b80050080071f05ca58807c971c400240080443b000b408012023acc003c05ffac006e082a63d0009c880420800287157d3c8004064cec005c0800133025184801e0e7428001c081b14b00015081aa11c784015010000175f724c800c082839f000aa481cab97c10008a0374fc01b016f814003008001af080024b008c75002a073348001c080074b0105f08050097d427000010803c080cc230001d88018080046300cae881d4080467b000320803008005cf2a5ec0800a,
  0x23f0040048080121f1f20fc803e085ff000120800b11125f0c803c08028310009ec80160800239006318800c08013bb001710800808004a3007600800c080084100e788800a52248c001a088b29d0000a08028080334703cc308014093788014a09d814012c0803f5f00116c80a208286490009e88058080ced7000348802c08019a9009cb080540801867005c7881080800b5102b76880d00b4d9801b65b3ecc025a08000f10800119357209005e08000ad02262c804a0cc238001608050e30031ec800e4f8a60005e08005510183fc8038a5a69400580801e6d000f0c80840cbf4c000e023fe000401d48a0007e03a0bc0014098a2c000a080013d08001a501f789002c080146b134150804c080021d049cf88296b0f0cc0192046d78002e66647400969f5be00018080015b09be50807a212464002e08000c52941e08098246b90009c0801d63002ed8811408012df0ac51081cc,
  0x81d4d10000cc806813df140004056f64000885ee54002804752c00142dabf40054173c6c003a0800101067338800c08002510db6308006081f83b0015cc8080080052900505c8010183c840042080058f030fc0815e0803a67007814808208d18002284c23300032c746cc003c0e098c004c0f63b400020800503325b688022c71d24001e0818efb0002888036084b71b00006c807208000950887288044098260005a08007450675ac82a6a2d8a000484cbcb0000ccb31e80070779f88007e080c509001374800e092bc0007c0801999029e0880740802cff001d2081989a285000de063af4001c80eaac002408015c103507c806808a83eb0000ac806a05ceb0002008002bd57b1b0807c3324d8000608009350373d480300a51e4b00000c802a0802795000708808a0807d330005ac80cc07b294026408002dd08002e3015b7d0234,
  0x8023510b7b388004080177b00eca08018080087114ee308132080034700f7d4826a080a53b007ae8801a80f05400060802c2300125880040be95000743bbd3800040800ae715ad40802008005db027100809a157d640008080b15b00056c801c0824a510000b480e617ab38002a081a8cf00079c801e0800d0f005f4882561a4f3c017a0806fd700d578814603925c00184b848c00340d27bc004e0809ded000198803e08322f100024480480801d1b01fffc80a008069a301422c803e080013706bf0082b00253e000980269b0001c1657f8001a0830c4900007c80064eebd8008a3713a4000a080298f0121508012080ec6f0001a4802c08007bb02d64480eab0ac8000a008000710a7340807e080917b00c23480a806b5ec001ed8eda800320800fd118d4fc805208001b1054270804a1483c400a6100000b08000437e873101f4080baf100aa9880e4084d6950000e0842c030f980022,
  0x80024b01e14080b243418400562abc300030a45070004c028d5800789a91b8001808002d7d93b4880500806ff100038880309ee918001e039cec002a080f8b3000ae8800a0803e6300b4cc806208008e90059b0801295512c00165fa1e0002a0b7e6400740a7344005e0594d800320806631000454802e08000e508002b3033829000e0815c8b0003bc801c080015100ea2480300802c390022a4806e08002a500600880d80c926801120476dc001abcfc9000a008e0f2300003080300800b5d02caf080e4118c0800de08000e5036f5483f80d31ec0202290988009c08001c100edc0800237a0b400166c7350003e7bd4a40030b2333c001c08000a70374c4801408026c9002c9c800c08656f500005c80168051d000fe1c10fc005402783c00ca080258100a30880420801a87000b7c804a3773c000a6080016f2afabc82c6,
  0x835bdb00004880240fbc10001a08163f70022c4801c08001b110862480560801849000d58846008005a7012948800e08c1a5d00001c800cbffa2c000cbedb6c0010ceb164000c080020b011814804ec2db5800840815aa50000f080a20c33e4009c08d518b00002480c208075910026b0801010cdd000380864f5d000220801c0801ecb000d0883f80f795800a611c16c004406dacc003a0a72b0012c020d78001820d49800ae0a8e9e900000c801a08004cf27ef68805a089398f00002c8004081ffa5000444803e080006d15f0e080124f65d401382abe6c0030026504004239a98800c4080003d193b60804404c7080010080230b08083880264b5e1c0172080554f003b2883440d1c80015a2fdf84005608215f30000a0801205005400180809f7d00091c801c080006b3c7b848012da637000380800503083600804208019db044fd4801e,
  0x80285d03203880060473b4003671afa0001008002cf1936808030b5a2e0004e080602f02135485f008006b901219c8072066ec0012c0802a890039e88234089b0000ae0803aa900043c803a48b610000808382eb0003e0807c08017b90cdcc8805008029210260f8802e655fd40024083190300051c8018080017f295cec800e08020ed0909b8805808000a708000c51e0439001808068990011b8800608000e903bb1480320802dd3000578804808026530056488016080428300228c80120800c2504b1988042064fec001e0d2fa80024a41ba000540908e801220826b1900073c84f802f224000c08051a70008e480a00803923001c74803e080f4db000530800a0802507002694801a08125f50002f880280806f1f000bb8803649271400440b73c2100000481fe081d011000bc8815c0809da500091080dc0801357001518800808010bb01f2588004da646000120800cbb1813d4803016be7c00660805d650002d0806c,
  0x9391c300000c800808025f7000adc809a080038f00eb38813a0899a5d0000a4804c08004a3028ddc805601ac20001c0f8568000203091c00ee08089fb0001f8801a0800cbb0222dc82d0c7d8cc036608090e9000598806a080050bc17c1c805a0802f8100a6e0802a0a832400260829339000140802a08045f5032cb480165232c0001e080007118b4b480f6080006d045df8801408054e900ec90803abf8bfc000658f4700018080286102a9c080a403df78016609c234005c08da1df00001c800a0802b690541208002080574700052c80363dc6f00004080026b033cd88062080049d00f01480ee0688c8050a080077900a2cc830246ec50001608028bb00111c80500800d4f016ea4801608000a701ab388098080b23f0058a8801c089d321000090805a032cac0006080949f000330802a0808c990008ac80200377cc0084393d9c00220807eeb00123080066fc75c00260800fd30157a88060,
  0x8ed7c015e08047e1004cd0800402ba2800140800a61029480802e321c3c001808008ef09d6448024080f769000b348032b54a08001008016390f79688018043ed8002c2663e0001808127850003108058080010d43b840800208135fd0030a4805808022bd02cf4c8008080236b00095c80341d379c00e0080dc0d007e8c802e0fd9f800ae12450c002c077a8c0022080010f00fa808006080083f207b1c80480800239080033b0258b5001408068e1000ab4800a765e5800120508a4000204c180004e08004fd00835c80340803ec900e22c807804b99c07ee08003f5182d10801e0807a1100d7148078872b84009a080079f4133108042079a0400080800a8b1648f480161e4dd0003008007610358b0802c0835dad000068806c047e000036073c0c003605f49800041583a0003c4803a8009808011630059988036080033b04ecd4803408018b900198c8084,
  0x801ae30035b081d808005ab2ac6008140081ab4b000280819c0801afb000af8829c08154d3001130804004e0f000060805deb00a9748012080006b12b520801a0811d3b00112c80b401dffc00242b47ec0018080b8a500082c808208000fb363fd8801a08ceaf100001480a008003f500c8dc801208c31000020a24cc00fcbcf774001e0de8a8002a080044901ce5c8076078be8008017c708007c08000530b2740811c3a28c80142019bcc01220800259007e4080340802eeb00ea1880f208003351e6de4826208005ad61fa7081d405c3b800560809a7f00e944804030c2ac0008080022d5022ec8012029668011208000b308003010be345003208001f7115ca0801c17c988003c0671100090080026500db30802c10c9b8001808037750292d8801608379cd000204810ab69518000a08802c0044080003508000b361343d00969c37c000a0080232700ab0081b202d0bc0598,
  0xb1764c02641fc1b4012c0afbbc00280808f9f00d404800e080838f004250800408000e90800209013459003e0cbaf400a6100006103e94080200800047049f00800a08009ad05793c804208018b30024d8801808012730136088048111f78007e080e8bd004e84804e170f10004a0b857bd000004806c08001e708140c803c08024fb0a6edc800c0800269038bb48118082543f000444803c080e2d90004d481340828b2500058c82c403df1c036c08000f10b2aec8088573c6c0002019f90006408004555d076880f8080032b6c98c8805453869000120800ed54727bc8024a41bb40034083c22f00003c801801a51400ba082655500070880fc0807759000240805a080051b0800859002dfd002408f1aff000024801e5d14b80006080008b08001eb02b9a5001e663cc0004e42b7e4005a09357000060807f130029dc803c0801acf0008c4801a08005cb07d7e8802e0806c31000f3c800c30de0c001e330df800ec,
  0x8b3a85000014806603da98000c1770e0003ab22aa4001a0800755002858802808002e767d898801a08002572b4024803c620ac40040080025101d76c80062a579000264654540058433104000e412f18000608004e100dbc4800a08097b100e178802a3c7494004e080041b56f0b8809608f7e4300003c803e09a360003c080044f0831e880be01a6f4074a094b8d100001881da1c50240012082162f0003c0804e082a1870008dc802a080051b00e5b0801801a46000782033100062080611300614c802408011a132e6548022080871f0110a0802658d054001c08002e304020c800e05b1c0000c019a480012818554001e0fd4980016752bec000e03a5800028080644f00297080681934e0001222ab64007806859c03547d52040286572a78001494e5f0002e06fd2c001e0839289000198809e,
  0x80368f03b2b08062044834000a0800a9301db0880422436cc0038026cbc01120802e79003a808032080077900fbb4801629bcb000f005aa50005a4bbd9c006e08000891c6d8080847508f800ba099a77f00001c8004080150b00108c8272086341f0000388018541fd800060804a450022f4800c0801fe70385cc805a080518f0081b08154080153d002148834a08019b10097c480460802ec1001368806207b50c001c0800599783f3c801e0805e2d003db080420803d4301f6d4803c080166f0c818480302318dc0014080599f00ee3c807e08000431fc85080b8080d8bf0002a0802009d52000240800199050168800c326a80001e03000400940805077028794809601dd300020080836f002dd0801208007cd04e5d480121001680088099fa8001808011270cca9882a82a837803c45192700174080357b00067880ce0800c77001b44803a0805cbd001968805a13b1ec0110,
  0x47ae64001e3b48b8001823c3e8002c0800c2f2df70080825615f4005603a9700006080183b0829c4803a4e975000500801a6900f8b080340820b4b00016880a2020cac0156080065502dd38836c0808e79006900802002f8c0003001cde0003c0808df7004fd8801c0812bbd0042f08038080010101bac0804208008db30ebac8018145144008a049358003408003b9068430800608006490026ac80c0080a3ff00b724806e11b83800308015d801f61e032400ec0800949082cc48016d69ea800b60fed34001608001cd3cabc08038027fb00054081fde300072880ae08eb7db00002c8004080017500ec94806c19eaec009e986c3004da074e3c001876badc007c023e14001e08d48b100001880140a2290000408016c32e318880c0ac1e6802420805d6500050c815a080063d1d0a30803c08003df0800727004ba9000c08007551282208018,
  0x80fc29003764802886bf8c000208000710cd5e8804c08002575272b080ae0842a570005048008080624100fdfc8022080074f13d2e080240805ffb001ab88030224c88002a080004707e2ac814c0800dab00187c804e08001c901e7d08004069fa800180800101080067f0222a9001e0806f1100069c80f6080071f010bf0827e0482cc001e28f5b8003008027a70020a88004080078b10f530802408001b71a5248805c0800dff0462b0803a08001fd85dacc80540806887000354804a080229d00a30080ea02d05c03cc0805c7d001ce4802408031c7000514800a082a6cd000078815808005a705a9288022021e7c005608001df012d28800abc5cec001208017f3006060800c0802011004008800e0829af50008e481380802c810049848106080060d00aef0804202d39c00980818ceb000e248046096ff000b60452bc01f20321e00016bbf2b4006e0800a6302dbf880702ad038003c8e23c0005a63e4b40024,
  0x196a5800240835b73000060800e080049d0041fc8024080254f005cec806606a4f00012080232f00b68c8006096ac000780478f00004081bfe30016c8800c0ca710018658a034018e08042dd0003888114035060009a1e843c000e0a78d0005808003130346208140770ba000e80800251121f508006080022d061be48338082d77f0009348052080457d001650800608ae1c700003c80f8080063dc3f7f4800c0801529001324801e08000470a92e0800a080a9fd0003fc8072080b25b0043988038534f08002a0800d8d007754801e03b1580012080050b045754802208001c908004eb012e410024b75d18001218a2b4003c0800043080016105afe50002080007108001751eac5902341b097002e008006fd3b169080541d6e6800123e01e4004e083daad000528800e08033a100eb9c82ee02a29000406c95700002080015b0800653013d6d00cc08000d30800871013e7d0030523184003c08188b90006d48030,
  0x80020960c3b480120801f9103c36080123f645c006201dc9800100fcee80032080059500d7248012385ab0004608001cf03291c80440565040036080f223000770804c080d45f000e888032035b24000a08009ef91adc08080080653f01aec080b4080b46700023881621ffb7c07440807075000bfc80120806c670006b8801807a228002208967c006e0802203003f588004080906d000810804e080006b03e724800c8a630c003e11702000640800d8d00235880540803c3500ced0801408027b9007088802e082b0e1000a448078020bec00060397b00086aac4ec00060835707000208801e099dcc00a808139eb00097c80a608000e9080016113a701026a080a3c00ec162b44009a0827e2300036081a60c7b5c025646042800480804c0f00e958801a0804643033a548064080288105823c801e080042703eb20800808012c10025908006d19b3400780803c4300898c8076,
  0xb0901800460800ffb00342c800e3c0f1000a6080075104772480b4080ba55000144805c20803c001802363c00040800bcf001b0c8018080020b013df4801a9faa98002a0813d47000154803a080003d090b4080060304a400180801bef03a3d480660431e80062080076d06f9ac805e0801813002cb8806208006fd0f9a4c82100ccc8a3000004828c08001a508001df02565d02b4284974006608293c500044880402c6bf8005a080ce7d00027c80740f041c0022080acf1000af880200a7be800940814a1300024080021d1dac0082080020b136668801ec1857c00180802b690275ac801e0266d000720806a75011e5c807a08001154efc288030032eb80016080acf700bff4803e263050000603cdb400280805a9500330c80427ff29000604c90500036080747b008184835008330250008cc823a080043f013db08262289e9c02280c9e1c001811adec0024,
  0x801fb50e1360802a0479040380080098902496480f0080644f00035c80f402da440042226500009e0802291001c94805a0806f65000250804808005b300d480800a080032908005c9007135003e02e250004608006d9004b9c8098040ab40024085511500017c81420800b2d004098809c080033d0077708014180ea800540803761038920800a0800955003b04802a08001fd0195d88050048a2800780cecd800a8080129700b3c880ca08002f5021fe48056080864d001928819c080175d00a1a0820608000e301afa480ee080013d15abd8803203904c0064080009d59f97c80ec0809bcf003a4c800a080089f013f20802408060cd0026e8800e083cbcf0000bc80a608000470800853036c91000808010a5066460801608c0dc0032080403f04619080460272f4004a08036f7001010803c05501800880207d8037e08048b9001b3c82129ba718005812c58802245d70f000182147e0003608004eb04151c801e,
  0x21da8c00c408004430094a481c27e1fc8009608019fd00ed0c800802ff84000a080970f00f918800808008c300534880040800119080050901d0a1001ad98d8400360f3e0000540316d8000408003d710c2908012080095908f28c80140804a4100116c8030080ecdd0007f4800a080316101749080020807dbd00132480aca7ed9401d69bc31800be0805d67001f5c82a07c713c01b6080062b007e60807a080015d0185848006414920002a2d709c001c0cba84002c124dbc0042be01680064080038f00f87080a208003a92e175480920a62f80048080007103e6988028cff28800304ad9a80002080aa390002448016080068507e0a880920a03040004082084300069c808005f6a4003c0b07ac002a038560006c071138001228b5b400905dc97c013c052ca4014c08006791db0b48012080021d1874308052080279d00099c8066,
  0x953a55000024807a05f2000040385380003c0800c6d0161b8802a080048b05abf480440803091000c34801655140000da0a0024002e08004d50079b0806c5f9c2801b808102bf000128803c0802335013c3080665f926c00287a931c005a0799e0002608015430118fc824c080044f006f0482f20222780012080023300ec6480a2082c20f000090800619a6f4002c0bdd693000004800a6b0868000602ac9c0096080003d08000491c63810032080e683000adc80a80dcc4c008e0800593135e7080120809efb0001d480ce0814b5b000490803a02802c01b00833e6b000354802c080235907e08c805e0808d2300451880021ea0f400124476a0001e0800241013424800a08006530600f0802a080021d0af284806803b6d4070c0801b9100096c80260805f57011b48800408000350a5c0080381254d00016080622100a3ec8012709a40008608003a903cf7c80220fc2d0006e,
  0x1e27c000c84549c00122adfe000aa08002b308008c30073c5000a080660100e2c88438080011508001990964c9001402a1a0003a080273704806c800808080db0033ac80a01c0f14000e0e714000160280bc001202ff10003c08006b9024f4880f00840145000048807e36c8ac005042ff740060034c64003c08007db004f8480ea09b0eab000010802a15e44c003008097a500022c805e0800599041580801a08019330c65cc830c080121f0d78f4800a08001e700c5a0803c0800119080022308aa3900320872ecb00016c801e081ad770012c88034080430f006720801402e298001c0800025080006b1c38c1000c0804f07009df8801e1349940104d823a40078022cf405aa080001708000897df821001210950c00180801b651be454800c3e3ea4000e3f79a8000c052d00002208017b3000c0c800808006fd022384802e081a80d000150803803b720000a08004c7784e6c801e080042541ff70804e,
  0xba800000608000a76cb5248016080050b5363e88008080045d1b0788804004c4880012080a81d0004d4801208024f701aa9080800847bab0001f080d208013df002f548052b76df8001e19b414000e139330000a0a46c6d00000c8054080483101965c801e0be9980002080bcd100053c806626910800121ddb84003c021304001e91db10000c0801bbf0d42588060080100f153938822608025cd002e148072080036d5e8b5880de0806c2b00057c804a320368004c0324c002f4080008902b368812c2fe68001b2c3890c000608023f9001f908078201020005a02793400180804229001e0480760324f00038118360000602a88400420ee070001c080024b008298805a080472f0242c4804a081dc8d000170806c08001a500c698801c034140004a08026c90018048042080107b020d6880420683ec001e080440b00167882d408004fd1452c08072,
  0x80013905fdf080cc08098cf002ec880140868a71000110801e02c1740030080501d00116c80700800a81001614800808146b7001a2c8108612cdc000a01fb00006c089437300001880120800cb500fbf4803227e7a0010e08034d3000e9c8106080aae90087d880060b1f0c000e0800cb34aa6d080d0b9b7700086080373f002f74808208000a305fca080621d647c006c0800295138cc48054088b50d00005c815c02fb3c03a008000c708009350125ad000c044eec00241463dc000c08122d50013ec80480ff48c01460813bc10000d080ba670b2c00b80801471000b4c804a08a26170000e8819602163c00060801c191aa7e08014937ec80040080041b00538880660802077000744801208007550025388084080083305e3808014b929180040209fe8000e461f6c001008d476d0000548054080b6e10047dc803e5dc578004e35cb84004204c7f800dc08043bd005a6087d0,
  0x818f550024e4800e25dd680048aa27d8003a9adc6400540ae41400300800745d4045480a208003f10438d8800c080014b6fd5f0806e080097701a26c80ba0800e35035de084a40803b0300158880660811509003b24803608000ad07afe08012084784001c085dd2100003c800e081ff8005e08010e703c06c8036080009d11fa0080780382500120080006797941080120803ee702a4d48054080276d021ce48042545e80003608052270005f4804e69c37800121acf040038080033b080049d005c15003a34b6f0000208023b1011d94801c080028107fd34807a0e2fc00076080830b0116dc8026081d4730001b88118080254306b9b8810808fd4a700001881220b356c004c5b494c00bc0d80ac0114080222502209480720806da5000308800a081196f00336c8060082ebdd00051c803c08000f111f40c811c08002591fddec843e2a453800585eebb8000c08008e900ca208012080033700696c8006,
  0x81916b0000b8802408004eb0163f0803002cef00028089ea73000060803608010f101b0cc80263d3178009a080092300f8f4813e9375a8070e0974ee300000c820a020d78003e02ad9c002a080a0df0031e880042bf9b000060802777000f24802c080243d00e4ec80540800449630274800c086a18300007c802e02de100020647230000a61dc64002a08022db004cf880260819a930005ec803a080004709ba7880300ae8b800324155bc006098ac040036080417b002518804c0807d4d000480801a080143b003b9c80181a7ca4006c20172400420b62c00114080034700888884f0024dc8004808295d3000708801426390000041ff188004a24e76400600525c4001831f6e4006601b508000401eba0006c08000b501ec7880600802f0902f0b8805004b1a8013c2b7c1001505f0af0006202bedc004c,
  0x6e640002a70c5fc0026080022d08005bf00e7e1000a2ba12402f61b0560015640432c002802fea400261e26a8005208085a5007ddc804e0e35c800429d08e400180801e3d0019d480843448740020080049d01fd3c80522287f80006080110b0178a480cc080136900348c80e00800d7900f7c4800603f7580078050db8001808018a701113880643e052000180801d7d0027908006080326b005c7c8006352f0800cc080269f057cc080480800805002670803c0820cc300007880689fa92800e2080221b025ecc81ec1f800c02d0080085d2c357482000802d490035a480fa043ae80006088ceff0000b48002a3f6480006043c94000c0808ad70008d4801208025070006a080be10ba5c001a02eed00010a6f590000208091130014bc805208002a10d5678804a89f39c00225bf5f0000808001f3028000800a0a3c14004a,
  0x8058a3029e9c800c0809cd700a6e480fa080b5003fc06340801da02a36c010a0a5949500001080100800ed1001b30803e9dadc40006081fbeb000b08804c051a500026080a5a700038c801c0804d5900b7fc800805cee40078080096b06056c800608055fd007480803c080112d0f55588072111bfc002e080035912d4e8817a080cd09000c8480121347f0010e0558fc0002082df25000130807663fccc006808008e90044748012794570002a98590c001208d674b000068800a082623900078c82360804b07008788805a415c340054082da25000a1c81b43795cc00485a66e401ac4cf624002a080420501ecf8802a5bbd9c00a008042190360fc81281f071402d01f6f2400480cc93400700449c4001208004ff00a6e080129202bc00360803263001a10802a08071050004a4801a097b58f0000288028100000708000d36f484900140807ba90005f08028,
  0x8092b9000a98802a080c881001af480de6f90a8001a080f9a300199c807801b3ec002803a53c000c0800f7f0023dc805408021e90019d481042438a404b00c8864030c6b8774005e09d95db000018803c080187f028f80804206c3b4004e10000e51139a0801408f978002a0820b97000274803a0800049089e50802608002e734880c8094080021d03bebc8006c81930004e5ffae4000c080a1e3003fb48026080024b007010804616ba14004e2b94b8002a09ff68700000c800810c12400044069bc002c0800c2f003814809a05d1500012718c5c0018080026b9473dc8042106788006c0808bff0098a0803c1b63a8003c08ca90007ad5adcc01d808bf52d00002480324b23d8004c08029bf00ecd08084081e3cd000078800c45c1b00026080bb6900116c802a0800b3f3dcf30802808000e30c10808006080ca090043a4800c5582dc0020,
  0x819e8900008c8154a274ac01ca080220f000f88800a080060d02331c814a6e61f000244cb1f8009e126f0402c4080003d04eee4820a08ab091000070803a089ae4000c0c5f640092080e6f3002e00802a080022d033a04805ac6f958001608001b70800985008095009639ebe0000c080059988df2880680804f63000cb880a008046df00268880900800eed014b98800c875f4000060800a8b146e8c800ed35e98011e0cba0c003c0804a6b00ff3c80120cb7c0000e02cabc004201ace000a20800bdd14ddcc80a2080b0bf006e38801c15c66003de08005950304bc82782260040048080c3950006bc804008001f30142ec80921a410000d027492000ba0ab9e40078081e3ad001014800e02ab60003c0698a80046080013901484480387a55140006bc0ce0009008011c3002140800c01fc48002a0e483c001602f1780018,
  0x8096d10004dc80c60804e0500b79880160807c810005c48084259a94005a0800269a8a260802408696fb000078802c08003a1015d0081cc098011300001880c2144ee400fa9c7830001e01dd9c004a0946189000020807803c3d000120800eed080cb4801c03d9ec0024209574011608000672d03e0826e0805125000a4480240800d690a1c3480180885ac9000084804a2c24f8004008001a50164e88002131944002408024d900060480d00800a6700312c83843855e402e89a5e4c0030080383500056480029473f0001e894ca400062b1408000408007450a2480800208000b502ce248024080009d0c5ecc805a162880001e4ce17c000a080193102e1d0808007e4700118080067f12bd0080140803dab046018802808039bf000f48801a32f77400ba7459a00018080049d05b9308006ce903c001c08002bd401d3c800c08001190199ec8008080b9390013348048,
  0x84949b000244800a69ec40003e38b294001c0813c97000474804e08061c7000e70805a0827deb00081c800c082dc7300099c8084360fb400302e2174001808443f500009c800652f80000a80809c01000db0800c029bf80012080045508008c3003b7d001813236c0024080044f01158c8002080554f001d38807611bd3400360800107080042700d921002008006656894e0805808003fb005250809608022ed12c78c801a080080f04c3d080460468540048083e13100003c80c802c7a402e8081292f0003dc809410472400443b2d9c00349c1a04021202e59801c0a4e90800e608185f500042480b406ce6c00d2253b400004078dc80026080acf100173c8010080066500bd848060080881b000c84800808005bf00f664801e085a45700004080c408050030140588006514a940026080c9bf000620801c081a2c9001d8880680801c73011498813008003010c60a880a201c3a40110,
  0x807de90015c080240800c6d00a0f8807211289c001424a1d4005a08002ef024128803608058a9004954800a097de80078271728006e0800b9902e364801208014b1043a0880280778f8003008000e3080013909109900f208000e9080041b019a3d03cc0807a650096ec80c608007570b6210823208012732bac7c802015b084002e3b23b0006c08006fb33aae8805024e06801380807d1b0006b88012cce4a40046080036d04a9b8803c08002e73aa880801808000e3026cd0802a082bccf000054801e080085d0066c08038aefd300004084efb50001088018054f48004208003a1bcccdc808a0803059002e808014085da7b0002488060082c9b7000188802209ed2401020805c4b003570803c08000bf04cf6881ac080004908000597b14810318080616f0032f08270445210001e0c44ec010008000ef08000f105652d000c02e0d4006615c5d000740a5488002208007510054b48050179504004e1f4bd8008a,
  0x82f815000050807825a8a00070340b0004ac08000b5080035b01d649002a0a399403e80800cf701be7c808406a8e400080800fa75e2a7c803001f1a400220836829000408800c03a530000e0800ae700be6c802a08024cb0071c0808208334c0096378cf0002005c5f00016048ffc0030035c4c003e0806be1000d88801208003a10046c4803c090163b00002c80160d4700003c0938e800440ae2000066080325d0008ec80780801ec501657c8006089b13d000028800ab38a1c00361dc7180006080084107b87c801eb853300044157988002205dc6c003c0800355697bb4804802417400c2a530f8004208004a309b5948216022b5803943cb3400206027b9c001c080201d06e2bc80480213fc00c81c59a4002e41fe8001080a46700008080036d08003fb00d2a100583a1f7000741a7f380004,
  0x1500b801c0803688024e499aa402d09b32e4006408000f104e18c804808085b7007e5480300987e40042080177700b490803c1389a8002605b904000c070a9c0006080201106d6788022080049304593c803608097d9000918805c08000f1051400800c5b87280010024048007e096eb0900002480360800259015060807e9697ec0062080017b08003cb014da1000c0801369006a8880465e47e400c808002510800397025b650760080061f00a61480600803c6502316c80542f89d4000c990834001e528210002c07364800240800f4300c430800a0801307005544800e26e8e0002a0801f97000dfc800a2c3c8800080810127001c18800ad7c48400382b14c4000a608a30001e46a6dc00680800e09003364801e0800aab122a38802e09828eb00000c802608023c9004460800693f694002816dc64002008012b306584c800a080686901c6b08050,
  0x800c1101e114804273d388002a24e0dc00266d50b800721901ec01920a55200030080041b005480802434c1d8002e08003b905b8e480543c098400181e84fc005a080074f1a2d10800604c0ec0054080035b087f5480480800295045954803c08000471da0cc80424fe750006c0800097d25ce8805a19c91400c8ca171c01d801b51c049a082d61100011080ae08427f100025c8066089887b00003880460805b870006e4803608098b1008af080060801c8b000e94803002a324001406e83c00420cc4a8000c080002b0800071331e41002a58fe2c003a0801a87121f388078080032bd8fd38806c3d5ed000564b275c00060809aeb0032c8809a3994a4001292d8a0003e080061f00a31c809408001d30208bc806c306b64004e080055d0560e880960e652c002c865964002e08f8c8003c0802a25001a708066083aa870001a4824e,
  0x6086a8005203bc04002c08005cf0095bc800a03b8c8001e6f8184008c25ee9c00220800241080032b00d41100960806db701acdc807401a4ec001004ba8c002008022210291dc80103c849c002a0806a0701fd8880620805bfd01270c80bac58cf0013208056d5008714814208149d5001ae8803e15623c01a408000b34c2464800ac42e7000180801c13001200809c0222a800187351f8002a08f8a4000822c85c005e080085d01606883b6082425d000074802e080091d02727080020800b3f3da84c80340804609003b64801a031190007c084456f000108808ca0f100006a2c2c8c0036547bc00074046718000c080017f080051101b441006caef0e8012c080006d03ce30837ea7638c00102d46ec002a08009ad0929a080864e4f3c004c0800943013ac480080ac22c005208002330f44e880680804327002d588046b2c0440030,
  0x1e50e0002435b448008e08058f90023ac801a0819397001b68820208023d50469bc811ad00a10003217dab400d809b3e03000014801e044980003a44c21400365809e000980a00f83000010803a8790840030028bcc00140801b91005bf480160800409023838803c080044900945080441965b8000c080089f0038f082860800c7700327c831208006cd002a00826c07f8e8000a3b1f6c001408001b7210554802415b3b4002808009c7008214803009457bd00000c805408002e71a75dc806013f26c00a408377290000a48030081e475000154803a0800049080060d078cf1003208235bd0012ec802201cba800143fe06000f6958d5400ac0dabec00180808b910001d4804451aed4001c2721e4002608039ef0009a080709b2440001403dfb800de086b0390001ac862e080013d04a4008024080003512ec88804409ad677000010802408285ad0000688018,
  0x6cef080136080038b012f8483cc100007f3b187c836c1000013b6ce2c8290bb3cdc001c1fcd34001a080550d0002b08010049fb0001e23bfbc0012087be27000090802608037a3012e6c803647a2180022080467b01fc14800e08086cf000628801ca689c0000e029e04001e42a1c8009004b18800341942e0002056cba00012a8ef6c00540803455000674801020001c00f808018c700661481c25fc74000c0080013d3776c083220800af302bbe4801208008532ac678802a0800cfb55091480240800bb905e56c8074074fe40276169ee800360784ac00280e1dec001a6be3e800b84cebe8000c08169b1000a50800e0800c910025548024080061f0049ac802817ae94000c08468a10000fc80fc08002a50090b48056a47680001e0800823007274800a08028130013b08014075f58000a11b58401980801297004df48092,
  0xb0286c0032080094d006b7880760cebbc008c086a3f7000104802a1c4d40001e4cf12c001c080432501e30c805c0800b5700796480300e25a4018008035b7002f5480a0080a729002cdc8006038928000208763cf00009480280d712400245b22c4009c0802e0d097e548036080095f3f12788020080003b1fbd7880dc6d8d500180088bb170000308026080038b007fb480240813379000544801804765c00827086d8006215541401ae08001bb9482e880e00805afb00cc68802e3f15240488925964003608037f3004cf080123e7c8c00121b6b380030890588000c080065b022510803009c8deb00001080780800463b80fa0802e0805219014fc4807808c8dfd000024800699c9d8005a7bd20c005022e0ac001608008271aec98805a0979a400b008053ab00200c802e08bf83f0000188018078a0800060996cff00002480680ba8b4002a,
  0x801d7d004bd8801408000656c4400801008001377b2be0804a04a2b4000a0801183012378803c178d40000813ffd0001602640c001a080029303d8b080281b1200003c0b9c5800ae080018d23721c80ea080d0cd0004c8837a0a354c0018080078d002e1c801e28374800060de28400ae08b930000a08039830021e48024455d24007e080014b00c6d88026079b64002e080003506d2f0809c088b78000808045ef000ad880c60801faf02707480401cee64004a31aed80040080296905fc8880780ca098003208006f100638c8028080c4f10017648048080020b009a5c804213173000080800241067c60804802ea9000040859e91000048802c0c2b90001808004eb0890c08052080279b044f94819a08009fdb370388522c708740114081ea450001e480820888a80006080064d027c548036083bfed00048080ea02109c000208013f9015dd88016,
  0x92b09b000020801c10bd38000608000e9d42b6c803e080158f084da0800a0800b5700189c80540800c1100aee4803803a7b4002208dbff700003080184fc7400054080353b005b98803808013f3007fb8802808077ad0001f88038082de030002688004080b477001020807a08047cb000a64807608033d3044d0081c80802f6f001b9080920803b39001f7c800a0800f0b0025088012095a0f700000c80065aac68001202fdfc00f00812adf0027fc8002081113500020080184bb0b00040081627d000390804208013c301ad548066080bd59007800808408003a9087af8812e08009a300434c81de2a1da0000608077e100027c800c0803857044a84800e0899ef900002080244aa358004801cd98007e06785c004808014bd014bf480660831511000130802ad8e70400240ced4c001608000a3035178806c08549050000f081ac2da498034c08001990d90e081e808010fd0db0b080a8019f40002a0800dab01958c8022,
  0x80179f00238880562d334c0006080ed410010d087b023f470001e082e41b00013c800a08000ef2721c080c00a2b4000360489fc001e08005c9002e08802c080044f04dfc0806008020b1019d80804008001a5021300803208002a1409424801c08003e552deec800e31de78002e0800a8513a5ec803208008cb0023c8808201dc7c000c0803a8705e7ac806c0814e73000564802c0800593281f8c806408005030071dc805a082e4210000c0803c038868000e0800f290076b4809c1ff4a4001002187c00120800d5534629080fc073ed800724c722c00060800a8bb3f9e8802a3f3fb4001408007090dd62c801c0802e190005dc80687bad9c00720805ced0006a0801632d4bc00d210000f101a13080b608001af08005b30138a50094100005302b5fc800c0800abd00299480620456a0008a0818ead0010ac807208018b3005f18833c08005d1851ab08058080018d075000803255d4f4014408025e100075482fa,
  0x800b6f001458805601bddc003a0801b3100c0d8820c08052b1001a6082081a3e50000808001df011a8081bc6c5c4802b002d82800ec0803e5700079080280800f0d3e4d8080140800b030032688046c05fac000c080116f1b8fdc801e0802c2f015a6880320800191037d0c8052025050000808030fd06392080be0800a9f0be6a480980801e8f0036648076080013904369880500800107616a98801c080078b2050b0801a0806ac100096480360801b050011908010258ab000323c673c00be028c500116362e9402a031b2fc00fa1780b002c03d4770009a04ecfc008002e5f4000c0b4764005201b1800072081097900231c8068080134501620480160801f3901bba0801e02d39c00180a768fb00000c804a0586a0000c9fd808000a6353f400120807e730042f0809803eae00040a51b6000202b4260003a08002e754390c8162,
  0x83d62c01ae080180709ed60801e198c6c00240801d87135e34801811eefc001a08001c90d90a8c01258ea64001808013c312cdb4806c4ad314001605ce2000320d7d2c004c01cfec00b4080060d1a2434800c0800ceb02ccf4803c08004430693fc800e080038f185230801c468c48003002f32800aa01ed0c001e0948b80030080247900855880240800119245000805808e339f0000308048080028108003f501ca4100180934500036080009508000c70cf265003c0805f630013bc82060843b310000a08094098ea9100001880c2110fa4021c08004a90032bc81b00859ccb0000a48094080489b0014c48062080d29d00401080049895f8002c080690d005ab0807c060eb8003c0803b1b002a608006032e5c004222ee700030081f2d7001470800648bde40032019940002e0c2bd4008c08002c59a297c809a0801fbb002d18800c080036d009d8080200809581000bc08034,
  0x8003350046208002ad02dc000408011f529ee6c806c08020630995648038377bc4000408001e7080040701c65d004808001cd9c054c80140f269c0094030c6c001a082b26b0000b0801608067810007bc80b60c3da8019c080013705d96086022c15ec006408016250025d48014083ce9900025c80060800e8f019a2080040808d9b00dc68800808083e700057880523c435c000c58052400e067b1cc00040a80540006227bc8007a08501050001f480960802d07000d48800c080d4050070c0801208006530acd8c801e0663a0008e02e9a40060024d5c00182f142c00060209e8000c028d70000c0800511123fd8800c080470f017b80801a189034000403840c003608022750006a8802c029c80008e11168400262dfa58008a05a94c003c05f1f4002839588c004a080073709ea08848c0800ef9073c7080600808d5f001210832a,
  0x40c8c003883da5400dc1527cc006208031f700195880160808b57001b248014470f44030608003fd13f328801003b6580012080085f001fec80d2085179100003080300717f0000208006d975d9e4801e081e7010008b0802408012af092a988090b3e61800700800e7501b5b8804408087f7000ce080100814e7b002f40800c08031b102e428802c082746d00007080040800709b7268880a408002bd3d9400848608171e50000dc80ea0800511002f6080040820555000af88002723cc40022081985f00105080420802b4f0092048026090800001601bd1400780d974c00360800d2131066880186590b80006085b8a9000114802408b629100003c8030080059f00b58c80140804937007aec8088088f8c007e080329f076f20802a080006b61692c8006080004f038100800c26239800540800dff085ec080080386b0002a0800191080025f01030d01260804423000b50804c0803dc100f3d8809c555b400030,
  0x19c36400780800a57dafee4808e08f850002acb5e5400b06be87400a2082bd930000e8802a081e7430000d48010b0e794000e021a88002408000ef08002510a3841002a0803be100484c808e021270023a0800bf502d6fc81aa080018d0435a8814a080008b08002411d6fdd00080824bc009a0716d0002608075d900c904804e08002ef057b088004b1354000140801eef000ad880240ed970004810acc0001e10041400362e1398001207f39c000a127c200062080238300e02480120c27f800fc0800d0f21890081ea080033b00b694821e080006d0c4790802408016970285388046080b9a100027c80500802eb1000c0480065bd1b000241b2fd8000c051350002808004b1110f40806c300000365d0d8803003502800020810453001c8480340c8e5c005c05f1dc00060992c800e408013df145570839a16b354002a4c03980042,
  0x3cf07800620800a13007534840208006cd037fd083067a38cc0048022f9c005208001b708004cd00eaf10026080283d000c1c800a0803a7905db10808c082f5450000c882a010b3580028962838002a08044a100de3c80060801dd700c648801408ee400072853444001c096954001e080004306562880240801a870e142080020eade400400804c9300048c806803dd8c0036080023b00d82080d00de6c000140800815d7c788802808021d70503e880960805eb7000474802a2b9548001e080463300098480c06a5f9c0042135678001806c9d800120803d9102f7cc8030080348b03519c81867ed6c801442daec002d81628b000821f8a440132080a3550001f8802a080025955a3ac80140ffdac0028094494001408098b1005bcc801808063e900f5d4801236afa00046021b94007403cf4c0130ca6fec00f65867a00002,
  0x802ec100061080f60800f0d001444808225ea8000c008014bd037500843804a3d0000c6b386800e6599ecc000c080555b0003bc8024080115900f4c480120801795001df88066031cf400fc07e61400460800259950dd880a8971e6800260e120c006457488400fc08001a508001f701c3a5000e08005bf043220804025e7e000180804bdd0378308014404168006a0800119080056501392d00420448b000c803aa600042080163317bc7c810c080217d009d8c81220406c0017208a618700006c80200816c7b001e8c80e82541fc037a080028700c62880e40c8ff0003c0800eed011f088016080004f0783cc8084080433900c99c80060800c3100232880140ca2100096080062b14bfcc80d6080049d0419288038080021da8c848800c7d2ff000349b9898002c17ced0000a12c3e400845d6204001e025b480002080455300f034802a080002f08000352e066100c4,
  0x8001df0b8dbc81300217ec004a0806bef004d7880164debe40012080421f000498801808008830ca1b8804808000e5014e988068299f98000a08066d100c1ec8006080022d00b80880da026464019608007f70519488014023b1000ba15c4cc006a0800cb3018c1881f41207a000a001e9600036080361100114c800e74f0f8004041e278001e08021f500207c80420a3e7800180800b7b009438805c08004a30248f080040800a9908ad3880680e05b800824644cc03fc080003d08001df0801550074081f5d30000d48060080396b00055c801c0804f8702bd3482060800b3f0480d0801808089db0002c08012080247f063acc80422030d80048080025f018a8880840804bb501a80080460807dcb0059f480980801877008254807c08000bf080023907ca05006644e0800030301020004208012fd004cbc8006080004f8f8950802008004939326b08060080043f0049108036080065500aad4803a0534300020,
  0x108a68000e16a30c0006485e1000b40800a676040488054086aa001603451e000f001d4000006153f9c002004b4dc00127e4e1000340ccbb8001a08056b100147480420db71000242be698000a08000430800119084c9d007a0805ad3003320801208000df49a8cc805e08006bb0048c080900bdd200002324574003608017c9040ff0800604397c0018b2c2f4009008003d12f9ce480240800d21007de4813e0800e1d025250833c080568d002a588108054e78003a0b229c00024a9870005408007c3704b78802e09aa96b00000c8018080138708850c800c0806d7b0017ac802001abf4001621f8e80006233fac003c081b3dd0003848212d74b50022008177a7000210805408038d7002928800e020534000a5b4ad8002a22290c003608003c700dc3880142b6310002a08370f90001cc814403d7240204,
  0x800c9506d690801c1541b8003c318e40003208052130055b4809a08005170209288026092f46900001c80283ce2d4000235d6c80018081338006608113e30019b4805e4db1d0003c0800a8b054c78816208008530020ac807e7fc45800420b949c000239709000460804e9b0030b480420821401000d80801a080042d03e9d4803c0802f4b001ef480280806fd300084c804a02c21001bc0802db3002e7883d265480c00340dc23c006c34dba4004408006d3d3a924804802e4b400c604e1d0007263cf8c000608001e7057400809a041d240014085d673000254806a01dfd0004808003359bf640817c080a4930001b880dc0805b1f00ed308012044544003608059210054008056a2175c0010b7e91c001e0c6be8006e0800f17012dac80ee08026270033c0816408000710eee6880ea4dd044000a080010d1aff10840808001151a4d808054,
  0x567d18000408f220001e0225e400120d0e000044080100f0267c8800c79516000649a19280006288fb4005c08601c300008c803a1720e000020811b3700044c802a081fccd000808804c08f9adb000030801e30f27c000e02720800160800c5b0da88c80326813880012081eeff000494811408003a9080049d00e835006602a67003cc080b0b100014881b608002f51e74cc81180806b2d003ffc8116080062b5110f080d83140600088080006d0375f0808408061e1000408800c080391d003690804208000c515cf0c80180e8b9c004e5c2e6000984e7f70003c1e059800b4a20470007608026ef001434803e4773e8000a08011ab03dadc801aaff460005e3cc78c001a08004450868d0804003ebb0005a14f3f401160847be50000b08262435264019a12c7e801de14e77c026c0809c2b009d94802208003c70060008008,
  0x80245f003048802608017bf000f748078029f3c000c0800ae76f9adc802208003e5017f10804e3c1fec0020080062b00267485941a1e2401f208004a903978880f40803d1b002a6080500800ce500dd80807c15c8580002080015d08001fd05cbfd003c58bc7c004608037610115808018080005908000ef10e571003602354400188fdd8c00a8080020b0078b4805408002f50249fc800e08324d70006a08082083f53300018c80241a2cec0006082528b000078801e080bd95000a8c80141cf214001616be88004e080727700828c802a080119b0031c8801a087bdeb00004c8006080737f0007888022085113100015c802c0803e6302f5b4808a8163e8002808008e915b9b88068222e6800900801855001868813808016e5003368800a08002e35913fc80a802d45c001808010f300420c8078080b4c7004dc4822e080be07000ca8827e099ea402e633a68000300801ddb0008a080020802c3501df9c8012080444b0004788048,
  0x93d70d00001080102b4310056005aaf0001c080033b5f38c8805a083cba10002ac801a08000a31129d080100f22b0003c078e8800301db128006e07b434000a8bb378002a08003b36c2ba480a8080848b0002dc8042c3ed60000808fe700010381870002008000ad07f7b0803c0812143001018801c080049d0844808020080004915cd40807008a5a2500006080b0080127909350081b008006f7006fe0801208bf735000094800c080022305792c802208048e50006608072ad7d74028a087c837000058842a1981bc007404ecdc001601df4000060847bc009c080d15d0013d4803882a26c001e0801bd900785080660227840028029e74000c080007107c4c480420800ae50333d880f802bc480004080127313d520805618ee0c003c08657ad0000748004261384004e27ed1800c6d3b3fc001e72a3b0001a0801c8d00647c806a,
  0x210f1800020f116c00520800469085c20800c0801d69041aa880742e50e000340522780012840fe40036080228500178880420802a1d01575c801408017e9007ae481f2080427d002c78801608193ff00030c803008028ed05dfb4809008694630000248048080116305091c8026080095f039b9080104e2d30001e90a1c4000e080184d166808833c02bde0035a0802d0700154480340800aa904e174803c08063d9001af480128c85a8006e0800a8142af3c8066839f00000a08018550014dc80028ede5800ac0a4af0001e0800ac14a8ee4805a080005308001610ac321005a199044005408004cf0dab8c807e081b593000588804e193be4005a0827280060105858003c086f0670000c080061db13400240801549000a8c80e60820a950000a080544479e80072080065500b45c807c0801ebb064be4804817ea7c0014080580d00f11c801208ac40004c39b5c8017c,
  0x809a2500f318800608cbeb5000024807e0824e09000360801a10264c003a066678000608011c5351b7c802644bee0001e0800d210438d4806c085bb110000dc80041b8acc004ea827180038082ec4b00012883940801a210024f08078080de4f0029a0800820d8f0013c08001c906b8f8800c9f0d80006608002a100bab4801e084155d000048831402e63000120801c4f0081ac801808008ad01642480280be6bc008408526c009008030fb0616ec803c08047c3033444802c080c39d000664802408c5940042083f7cf0000f8802407b3e000345a0c18002608003a90044fc8064024c0c025a1f4cb0005a0800f0d09d36c800664ab7000160800329009aec800c08080030005f48050080d6ed006bcc8246051d4004d408078bf0002f88022042954000e0863ef90000688034080e43b000c30806808031d5006800801c0b0c58001a12a6b40010057f840036,
  0x8016b5001f14801e1e024000680a41d0001ead246c00103275f40056080a649004498800a080165500c3b4801e080001110f518803c0800c25052620821c0246a8003608002870ae9b480560800425003d90800c0802239006448804e080d8e9001504801e039da0001808006830073d08054028da8012403624000b6080188f00262c802e0265080114080d481001b908036ca6efc0228915384000808002a505cb7c805a080232f0033b0801e0800de7009b5c800c33046400d008003cb00555c804a02d7780016049d9400fe866920033008ddbff000040804004b240002a080061f00b9648002065b1800e806508800263a5344003c3f16ac00f0080085301d0a4815c08008e9003494803028363c0010080026508c73c8056080050b05e1f0801c080f3fb000b58802408001df0124b0801e0809dc010808007eb00cdbc806808043070005d48046,
  0x882c9d0000588174080663b016730800408007131e7ea8800c08087a900ad708048080156b0027c0801e08176cb00032480260806cc700eee8800431c050005043d5700004084331b000108804227ec34007408024df0027c4808208001010de9188066081dfed00044480d893b8ec005a08eff7d000018800208000bf08001751681550048099c04006008a9c4b00001c8022080062f0536708012082d91d000b0480660800fe909f4e08122747c4c022834e17c003a150858000674049c02520800bfb3d765880080800b6f020fa8800408005ab004d7080b4038898003208008bd0070348024a82cbc0022080046909b328801a080010108002e301d98501f21826e001d2,
]

theorem S0 : RSFrame.seg 52065306000000 52065306998192 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400455451150115551155411555551515455451555551555554511551555515555555555555555555455515555451455555455555515555451555555555555555555555555455555555551455555555555555555551555555555555555555555555555555555551555414555555555551555455555555555455455555555455555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065305991808 0x0 D0 7631 = true := by decide +kernel

theorem F : RSFrame.finOK 52065306000000 52065307000000 52065306998192 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400455451150115551155411555551515455451555551555554511551555515555555555555555555455515555451455555455555515555451555555555555555555555555455555555551455555555555555555551555555555555555555555555555555555551555414555555555551555455555555555455455555555455555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065306 * 1000000 ≤ n → n < 52065307 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065306000000 52065305991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065306 <= b) (hhi : b < 52065307) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065306 52065307 RSData.cov b hb hlo hhi
