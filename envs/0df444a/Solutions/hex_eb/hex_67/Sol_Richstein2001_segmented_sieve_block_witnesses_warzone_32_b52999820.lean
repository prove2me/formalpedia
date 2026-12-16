-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999820
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:03:41.881564+00:00
-- url     : https://prove2.me/submissions/fed2a011-afaf-4404-904f-e48e9dec424e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999820. Every even n in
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
  0x80006b08003ad06bf29001a0803c1700e5cc8028061f140294080089b03060c81da0896a0100001882dc080008307eae0804402819800100801db302ebd8809e080e6e900056c801208054710086d8801e080066516dbf480220529f800ec08000599380008054081ca030000b8802e08002f901287c8026092290500001080160839ce50000b4802a080184d0306f0801e08047230004a4808c08007b500ac04803a08002f56f3df8800e3fff2c00905b8374005a133ca805fe0f546c01dc2dd0c40018080058f8273cc803a08033eb072f60800c9bddf8001219a604001e08001a36199c8803c081a7e50011d0803207fb34000c0801d690373b4803a6bdb40002c080221b0006f880120495c4003c081be1b001084802a0602080076119db40008080094348bfd4804608004b10a2d50804a081c19b0011b4803a0800061080014b0ef1a90008080098502c5d880961e94ac0018037b1c004c0d587c1636,
  0x873bf500009c803005de3400ec03e89c00d208009f712aec880a608002830093548006290220005063da80001c0810e1d0004f8801808000bf0d6d2882f608012af0083cc800a0800c73001ba884380800125031f38803e080082940b04c80280baf9c001e08013c3000c60800208077ad000ddc802e0808ef70003c0802c0801c55001c58802808007c903be088006080043f00560480904eaf14001a080030116ce98801c7ce600000e9826e40046081438000815b9680004080e2af000240809008002a14cf3e080840800b51008fe8800202339c001008044d700249c802c0609ac004c322e8400240801ee30c88ec803838ded4005a0f516800720439ac000608e508002a0bac7c00b20801fb508d81080440800dab081ef88084121a60002808013eb0200d080500e2c70006407c7b8005445660000d8080004908000a70c297100680806157025e808004,
  0x8001f77f5570806608028bd0096cc80ce08532a30002f8805203b8d4001208033a1000d20801403f638001c205d400036088d04d00009c8024080d4e7002cac803204b818008208050b70061148078080006bce0034821e098eb800340e64f00228274440005023e3a0002408086c50064288022bde8bc000608000d30205f88002444f8c00660801c7301e718800442bf700054080f2230015a8800677e884007a0857c8006c2bc450002a080151f0cc8bc846e0802e3302380082da4e0fcc00060803cdf039e408030080c371001e608020081e9a90000a080900803c0d03b08080220ac05c00980800b2d04eee480762a3060002c0801ead059e8880060d66e4000a18520800140800655265580802815f7b00014237da8000a82dcf4005415eafc001e848430003c0820177000a088002080b3ed000dc4801c0604a40084,
  0x800dd30052f8808c1cb92000180742f0001e080095502ef0c80244c520c001806a8dc00302760a400fa189798012e080048b0281bc808808059170049d48036035af0017c08072a3000268803608017ff0d432482dc2b933c02dc080055700903480280800b930b1ce480601f5ef40048080044316bbc4801e0884a0003208101ff003a84802204c7580018685158000203eabc000c0865aeb00007480701a3e2c0032080135d0081588126086a9f700019c80ca080c4f700043880262b7024006a080052908007cd00406900540800095054c0080200cbd4000940896b3500001880060943acd000024804a056f78011e081578700033c8272081c1d10006b88480b268880042a090340034080f6cb001374804a0a93b800780804627001418801e0801a7d004f54801c4864a4000c08002f508004e1005875000e08001b108003350412c100160816b49000654803608021e9020538806c,
  0x628b18007a39f544002201adc0000e1b47740084080438d002d8c827a034fc800f6080023330305484d60804e5302f590802e10bfb4000808001b70510dc802a08002590892f08004650a78002401e480004e0800737012c9c80a8085a21d0000b480fc0d115400922eb3e800066503cc00400800bcf0e5a648006080529d005e20801416ef5800060a9b8c0028080026500f12c80b608002a505629081545e15f80038274ce801aa081c5a3000224801201bd60004202203400706a9adc054012eba40024080836f0003fc803e0b180bf00000880105f04180036080006d0a230c80662f81a0009c0dd928006e081d389000c9480720801337002e58802e08043f1000384803e08006f70c0230805807dfa000860803ebf000d24808208001390281d080ae475adc006e058658001008077f9000228801a08003b30dc76c8046,
  0x3e215800246481b00062484ad40006100002907d3e080820e12c4028e5c664001100800251008f2080220801b0500423c817608000b5099b5081e40801a51030708806208005657c516481080802d9d0051c480047981d400e0466b640012023258001640efcc00380b83fc003412f0fc00541b063c003208004070ad3f880d002188800262e41a40082080001116a8c880721659fc022a391150004c083648b000138801869a9f8005a0803bad002acc801a080007108001cf073d010096080013dbf1aac81b6343a1803b408000c70181008192066e14003a08002a1016968802001ee0800282252880020573b78003a080038b004794801208000170bf400804808006fb002010801e080021d8e7b5c8044038324002a1c1e8800941bce70003e08038470004648094080005907fc7480180feb74001a08000530a42188058,
  0x800a850073748068084077b00038c80222757c0003c08023ef000dc880560800b9305a754804006eb5c0014089df510000bc802e08f5bf7000048802408095e300999080bc174ab8038e0a42bc019a08002a10bca088058081165d00106880120803c0d00b5bc802a0805dd30005a080a80b1ab0003208078fb00103c80240342f40040085ddfd000054807a08047cb00e8d08012d022cc003403a32c000202a6a0003a5fdad4002c08046d5000d6480a8096b5c002a16e430001c663f48006e08028d50879ac8082290028006c080024118330080c60806cfd00186c810e08037f70121c880ec08000df080013702b581012004c94002441fa32801d4080040786db70805c0f66b80016080425300dfec80c2041b280010b6ac4801da080146f020694809208006ad0f7ab08012849044001c0882fc00120802fe700df508002d24024008a041a080010,
  0x5d53b801f208382c00a40de2cc001e0c7b7000120215d4007c29d2dc006808000530387ec802208001b7064ce0804208052c300fc2482be080015d08004250113a1021208080210009748046085dd3d0000f0803618143400080800fd10055c4805a080065b018440806a0800101080010716cfd5001a080368b070ef8809006b2e8000c08003df2be58080f40bbab800080804a6b0005f88096080540d001f9c819c08008ef010c74803c080383501941c80140803a1500073c801c0804c9300060c801a081bacd000818800c03d900007c0807dfb004f0881020625a400420818707000480802c526d4800d8056bb800340800e6b0393f08020048410002808035e7005b80801a0e73ac00180819bdd000614801608000ef02673082180add4002da08af8400a22f8518002008007d300fc6880040823da1000a808038053510000608001b1080020904ef350022698c40024ed6adc40028,
  0x80353b000618804e08001d3066084819a08040b10007e8808206519c003e0566080108062e18009a0a1bd4000ebb5cf800820805c3300e8a481aa0456c0000e1f90e4005a01def000120803d730008d4807c080076d0208bc8044144e54001e0c7db0002808001a308003b9032ac1006008010a5039f00802a0b84ac00c8b79fbc0046080032b2359b0805a071a840066080003508004c70774910020080028303c2f083de026dbc01f21749b002220804b3100073c801e08006a33123d080040f9438009e08014d5002a1c800408027ef02d48c804e0804b65028e7880a2080690100069c80ce084694b0002f88004049da0000801ac50003008bc26700005080ac080b85500262880061f53cc003c08005fb004284803c0803e33014cac80060800de70016b0803c080006b02f68880e008001f307c7a880041091100006492dec009653ce6800c22c719c00ee,
  0x6776b40462080bdd10007d880060b5fcc001208258650010d880467d53140006080335f0011a0800817a3100006b5be9c014a333d90005401af980028080048b0496f8801a4c2c4c001013f62c004e0c23e80030080eaad00016880c65969ac000c080bf5d0037148090031d4c0024085d7c004e061e0000a208000c5985c74803c0800419073adc80081ace3c00220800c310076508020639190007c080afb7000228802a5e167c0048dd2524004e0801ef70de19880200803e0f0029f880160801d1b0099b480e02c251400100800679a04eec80180802897002fdc80200800f9552321c808a08003df035d58802e080017b00c21c822a08016750035c882aa08002810c83348018080476f00561c8054054d5c0126080110b0bcf408044080044502e018802a09bd23d00001c80482a5c140010aa931c003e080010137d8e88030080011b08c4888208,
  0xa23460000cc3db680030392f38001e01a9b4000c0802d3b00121c8042085030003c710758005206183c005a1399800044080036d82bc08800618000110f22b4c0b8640ca400029fc928000403c450000e0856591000044800608002f900867880be01dd0c00560e2ea0016c0400c805be0874a490000248086080565f0158c0800a1f065c00720287e8009e34f814002808017b300747c800ec64960000a0803e41025b5480561383a0000c16cfb800100803f590003a8802c080124100ab10800c0346580036081217500063480180800305170414804c085344001e08003d7044208802c080026b076a3080de02eaec0030035e7c004e08047a5035cc880e4080059f01661080a008057e5000570807809c6c0001401e8a800a202022400281639ec00a80800133aa5494804a4dfba0023a,
  0x801733113f1c802ccbb01c0034080040f0b043c804809a584006608016f7002970804e3a6f8c00b409e634040401abe4007c08014450014f480120804919006df8804e08001f7009204800e08267e5000a1080040800133bfeff8808408139d50014a08050080019162db80800a082908700012c800202198800162a1eb40086b96d5000540801bd706c03880a2080a6df00311c8004080358f008544803e085e42d0001408064080d11700052880440822b83000130803433d128003e0dd56c002e0988b0004a9f2bac001c08010850e400c800e06f668001204ac9c00943c7b0c005402c3f400ea6c528000fc080269b0699d881a6024b8c040c080220905e3d4801e9f60a8001a6d0b4c000a5aa560002408036af002e68805ad2198c019e081df770003a8801a0800823056c5c804007aafc001401a77c00cc019fe4002a,
  0x82df2500009880180801183080ee8806a07db1400d20800ed5010e60804a89b7ec001c0806c8f01368c801e080132d0317b8800e07666400f6919d30001e083f71b0000dc8052082d59300015080060800d0308583c802a04f65001386fd9e0000608000a308002bd02b7ad003c080059f22c6a4800c36f63c0002092c30d000040807609356d300003c802a03ac80001237aa3c001e080016708502080d20805989006c84802a0800edb48b6b880bc081a7050018b081ba08000e501e684834e0802a6d013fe0815808000ef080028d02b0f1003a08002b30199ec803e1c4000001e080011b17593c800608022250082b8800c029ae000525f961c0024080352d025efc80200802d6108d89c80461d77980018089703f000018802c08073e50003e08090a870c001000801d0901d940805cced3580004507780005408098f5002268807a01ab1c0084088385700002c81ce08017f500c8c080060800059064f648004,
  0x801ff30062d08044d262a8008e05e6ec002c085dd1f0000348010080f25f00090c8008084ff0900013480480802d4d0b247480a6080539f00796880980800751201ce8805a08069710006c48048080010d03658c805a08018f500e08080ae59887c004008930400de0917b8d00001880180800281080033b011fe9014c0800043080005304eb6104c608000b55557ec800608005d502911880543fcba0003c08006410cf138800802d0280030032d3800f605f64400120803e33054ff880b2080115900945c81a4080296f00bd9c804a0206380004080285d099f60800608017a500126c8018070614000e080f7d300239880067dc3ec00a031b48c002c407d9400160800ab5006078803808000c50c744880584c4ad80024678cf0006208098090082f4801046cca4001a080063d003a18803c01f580001e6cfe3c06720800b150034a0807c01f368002008016c30cc08880285953f80008,
  0x807b710021c48010080033501da84800608001c1068e208048086987b00003080060877d1f000144802a09e430003e08fd64005808002dd08005d500a8fd0014080c0bb0001cc800a0800eb9025a58801e0ce3c4004e081624900027080b02f7430000a40b90c006008029c300362480e00800d2d007e1c80420814bf1002eb8820808002bd3c57a8832c28ead00064080010715bb08803c08007cd06d710805608012d1005c2c803c0800a3d00531480240328e400b802258400b0037c64011e080008b080009d039919009608000ad08001330233ad000c08018e5000ad4800608116a5000468805a0801b4100144c8038080092300472480460800265006528806884086800366bb16c003468bbb4000e2535b8001e08000b37d52a4804c23b97401140800f3105a92481d608001b72e3b5082b008002a108008690075f100140b6895f000008809c26f8d000040c838800c0080050b018b28803208021c701fc0c809a2b85d000f0,
  0x814c64005819adcc0042080033d0327488008080aae9000448802e080008b035cac8248082656d000be48006080269f00a49080700800c116d3e908048080002b0800425184c810102080004706bb5c801e0800151023640803c19f7580062080006706cf44806008011a50c2a0480062a339800160822481000a2c801e080a42700cb10805021a4900012023a8c004015c75c008cd4125402bc080153d0033b48284080103d1e58f480840800e950853f4842408001d30ac6d4800c080048b03dbb4801e08028310549f08014540fe8000c080045d0047308046082d40f00027c801ed2f6a8002401fe0000b608005ab00523c803c0803ca7000b5c801c0800683002454803cd06fec006e0813997003bb0803401b9a800120800493301bb4802603069800180801d390cea28807008003e5126378800802c22802464dacdc036408008e1003564808a11913001521e943c00fa1471f800e6,
  0x8000f1080017b11c2e1000c08299170000a880ba08030fd000aa480020800f43533ef0800405e458000ed1a10c0048180001338b2ec810c0800d4f1745c4804a296410000a87618c001e080009708000c5022aa10044080065b008228801827023800542b1980006408007450088988072080208901428c804808002ef00ecdc8182085e147000140812c0864f5d0000288360080169701a7588040080051500d998806008ebb430000188026080a6cd0001dc81dedc37a0000e0800af300569c801208001010ffee0800c6f47d8006008045310013888012088b95d00002c806608055b700174880043e27700042042054002a097818010e0d93d401b008011f50f3b6480c60804e370003f080d45342680010beae380014080170f035c0080760971dc04c40d318c0006023680001808000fb044dd08054104fd800061c97cc000c043a6c008401c9fc004617e2900062,
  0x2108400364b7020001a06674c00220805a0d006b8881bc080009d0800161045cf1009008018b9015e1080b665a65c002808867b9000084804208074e100c3f081867c4ebc00260462980036080cfb5007ce4808808001d30800241067615019a083bb57000568815a080056517b9ec80120800599081030801a07e92c000a080ef4d0010c880ec080260f00089080d84ec6e000a20d897c0048080243d004874805401ac3c00ac08017d500524481ee08001150accf08154073098003208f95f5000034801c1359e4003208031a900054880101f0938009608006070b46fc8002035548005a10309c00700800be9023ebc8060082026700036c800e09dfa5500000880be08064db000a74801201e8e8000e03e4bc00220831b950005b8803c020d9000920801d5300845c81de20f5b001e80800f17001d6080700800281016200806e08c787d00001c8058080f37300111c82ba02e1000070,
  0x1f7580008a08008bfc2c42480480800611016164801a0815ae1002e1880c608459a30000c480520241f8000e069c4c004e098740000a6da79c000c0701dc001a2f5c60004606552c000ecd21a8001e0805e39003c44800a03cb5800503816b8000a034d7c0042c7b69000540800f47010548800e71323c0084041834005208301250009c0835006c7a000ac04a4780638b2b7280004038d9000060b82240026035a5800b2081c69d0005dc80840800de70026dc8006080dccf000480802c242438001e0b0d34000c080095f014abc80121f5e900016021abc0014087258700002c80b80827fa90002dc801e20d9f0003208016c3000d3c800608034f104f7c080c465c2c800120800097094fbc802a08e4400012080254f06b70c801e03fea0000c08000bf08000d337345900124d6dfc000c,
  0x1b364001e081411100020880700275e8001a16414c002808008e9008c1c80560808777001c788004080904100e400800c081235b00205880b602270c0030b3101400160d95f0003208004e10e79c4808a08003ad3c48588034176670001a099a9c0006036af0000a08007273ebbe4801a08000a3227e7880cc3c30d0036c1e791800d0128208003608220c0032080d4e700012880480801307001088818c080009713ab0082da08021b5001464800e04f3f00018080006b08005ad02c301004608142c005415b034001e21beb0002a37980c0050080bde300028c804c0800a8b003f0c802c7cc454000a082bc7f000198803c0cac2000b0054c40000a081097900021c80089766c4001627ed90002008064150022f0800c0800acf00e1f880b401e71000b808010390024c0c30208017e1042fc4814208022e10009d883860800fb3019e5c8016,
  0x80031d4c0b5480021542f8000402a27000061c2a14000808000950cb84c80042890bc00560802ff9001060808e080025f2ab6c48108080eb6f00090c80ae0b4d380276080037301b894856a080fa250004c88030080013708001a302b339000214d7840004302ea40024080065501b9b4808608081c7002e5880180c82b800100801b65002f28800e037d8c00240801e3d005cfc80184a82f400120800dff1ba0d0805a080824f006b6c801e0272e00064081f963000ca8803e08b994004e08026ad002e40806602ba7400460803d9700181880f2080389902e0dc805e080006d03ddb8808c4c95d0018a0e06f4062408006fb11841c803c5dfaec001819df1c003c14d9b4001a0f2c00004c08043c700e9e88014080038b04dbc080cc0813e310014d880d80411b8000c0e4c200006510b8400181a04ec002e08437170000488020081ac15000b68805a,
  0xcc0e8002a095b4c003a04fe00001a21afb401ea080098f89380881580804c73001238801609f6cc000e08147d100130080722d0fac0006080d7fb000170800c08392cb0000c880be080028d07c59c8036585c90003c08000e904a328805008033fd050f48805e1abb9c00de0801b910232808084080a75700b0288012080ef6b000834805008003710044d4802a09558570000208042257cbc00fa080560b003a0886f80806745003f2880c0082fa05000058803008007c9002ed88046080061f015e94805a0811ce9002dd8800c0800025110c40802c089c23b0000588088926c58001a2b64d4007808052c3014bcc800408064c10004a480780800a9917d5ac801a080ddcf000208800c5e1150004201dd8c0064080b1f100072c80020608600028384c30000e0800fe9000ed4802e08025b10007f8804422e47000640804115017c8880b63308ec002808001cd02394c802a080222106cbb8807e,
  0x65565c00320800223364190802e080375d04e6fc80b05d6b1400e808000e3012dec805c2156e4004096a98c00500806493000d6c802e08edecb000030803896cb2002500806731007a40802a01cd64001801aea400420804205020bf88042110ea4001e080df87000348802a080019113a9c4802008348670000a480c6024e1802e2080b80f00574481cca3a21401101cb644002a3abec800280800dfd0d9ed88014083d459000130802212ca74006e0c565000d22a977c00280800e87191d5480740802777043bdc81980b0f8c001608039af016218804e0802c87004ecc80240805b0100039c80480d51ec002c0800a9f7111e4804026bb840014080dd0f0003dc80220f9f000002081b2270000f48058080580d0025ec8150080017f1a0664801e08000e9c0c1b08054080be8b00694880060802a25000c0c8038080010f02ea74810e98cd5003821256f40032,
  0x8000c71df7c0808c04d708001008002e703bfb88030080025163268880023433240018080079f042ab4805e080374505122880128d570c0032080085d9df210800a0800859a2bb7480200829759000314801c080ece900111c8066060198008a0eb4c4000c02c16c0006080184d017ee08056080007102cef482980801b6b00a4dc81740801efd0031ec8210084f829000054840a080047f004058800c08026cb00d8108024031678003a080065b0c17c4800c08004eb01d5ec8014a6f78400340801dc5001aac801402f23c00461e0798003e3bbf84008a080aa590027e8801c0801aff027330802033b27000060801c81000ee480160809a4f00a668805c080094f001880803408004a30057d8802c08057770013c0806408001010161b8805025ddf800d208018371643b4808e080307107d7a880c808211800720802c39077534826a080009d072af0836c0809ef9005c18801e080f9a300013c8004080b2c30001bc8060,
  0x2143a400785557a4001e03f03000060800107147114802a428f10000c5642e8001a0346cc0034080c173000294808c03baec001e0e8be800522b2d14009e34046800340803ec50018c08032080264b0a0a5480420801367022af88052080000b10000132aea55008c0bcd2c00a802165c0246080d37b001040802208164e70005ac80ba0800b65143778800e0800b8931894c806a080226305da9880320810ca300503c804e19fec8014208000e9080059301683d009002102401ee03294800160800bc30ff03c803e22b3d00006153d3c000c0802593070184802a2de6f8000636a8ec0040880c44007ab4e09801200800301004e88802e080033722d8448036080358f01f2f0800c08001751db00880180801fa504dd188078080320901a418841c52468001da08058df00b08c801008a643b00003c80ea7375c80032084b9e300003480241ee9fc0076,
  0xbfeb48005a2ec61400140808c81006a94806a080013d011358801a04498400460872035000198802408000f1080011b014a0100da08241a90006d48072114cc8004e08007790f9f4c8072080060d011308803a09944ef00000c807a4ba580003a0782f40042959d480020982b2801300a1c58007204e1d4001a0270d000406a83f0018c080f8ab000378812c08001070211e081da0801885001d3482b2080008308000a3044a190014080099bad69e08010023880004e02256c001a080b0cf00685080400485100002414cc4007208006530187a880240804f8500ca00800604ad440064080170f1288ec802607bfa0009008180490002c08024080052f08007db00338900480800a672fd02880ae6086e40306080008b08000c50fb48100ca60e604000c081bbb70002f48020c9d214004035cf1c0084080990d005ba4801419765c0016043de8012e080149f00112483a0,
  0x800dc93beb64802e08010870394c8805065061800648fea40003c083da8021208007f7d8caf4851a081947d0002d0802cc1a6f8000a080169f027f6c81080800a31003f54808c3c965c00041548e400a808000490ffb7c803010422c00069c6c18001e810f0c006210ce88001003a968004208019b502daa480a8020dcc000c08045af012ce4805a19ed68000e080114701b9bc800629f2f00006080c3d300493480160db3d8000c08001f300eb208026d323bc000c2656e4003005d004005802259c00800708c4028e080dbcd001c308526080066534641c80023c07000060078a40004808480a1000050805e0acc14003cbbd88c0012213b8800120800c6d01a52c801e0875dc1000078800808006f124395881328a338c006a083afeb0002d0802005cfb000166bfacc0072080006b02d2a08054,
  0x80146b020e0c81549f5e2c01440c9a4402d070062c022827c48c00021e7768009408021a1004ce0802002ae6000240589280072086c30b000164808a0a9e20002241727c00da08001b100d89880464a4a8c001e080021d2cd5a080261bdd0c007801e26c016cd8fe0400380a2184002a0438980066021e9c0012c45188003a08985090000b4806c08007b5002e8c807a08080cb005938803c0807dfb0123e0808a101e6400a6070c8000f00470a00428080253109e21081540806511000e28800c0c8eb0007a05564c0058080018500d1c4800c036bc4000201b0100046021b64008c083d597000124806c38d674017201e3f00006118c8c00561239f800604fa85800040846ee300015080120c2d2400c6d35cc0002006aa00004208014b7004b04803c,
  0x29ac8001602607c004e0800dfd6d63b08030074310003001d0d0008c08071050044d8807e0834cc30000f48012084338b000038808a080346300062c8064080004708000c715140500a40807bef00532c8126405f58007208123bf00454482a6023848003408131990003f08062087a49700008c801c080700f01149c80060fa7e8000e539bcc009008002d7082c9c80840c2f61d00000480104494cc000e0821d67000088801027aa88009808018c700e2e880160802c6901a97c8116345340011803597000b008559a50000d081d80801f67003480820631bd1c000a0c0ba0000608170db00015c80084ba894004c1b8694001ebe6a1000500796f000de11202400ee0802fa502b218803c037d4000de093c2400620800295046c40800656f90c004608005c941ebd88014026c80003008007b554b260803008029ed00064080be080033b01dc04802c,
  0x634f400369883d80012084720900008c80040825cb7000e948038225f4c008a08018d10332a880d201ddec0186080020900b948802808011ab05c448801408106390005608022d5bebc019a0800ffb0091e8865a1b5e9c001e2f5f7800220800851069504801e0b4b58003c0800805003000800c0801b37036ac8806c48ac50000208033ad065b0c801e08001f30082d0801c0800d01028278804208005c9d5588c801e0805c47001008800c0807591012840801835d3900006080329f001a7c800e080142f128a8880120e7b9c003a09baf0001e0800d4f10d13c80d21ca7f0000e080281f001a4480d809b1f4001c080010f0867b480b408886bd00006c80fe0fd6b800ba080089f002bf4833408ff9d700002480062fd660001e080319f002b748056158128000a0367a4001222ab80007e0800151022c5c806e080049d0043b882ec880d70007e3848dc000e,
  0x80064901b35080040800257080085f007ed9001a08003a114602c803c03814400760809c4900b9d080e02409700622628e84001e08d5b9b000030807a0802fab0006d480069a8350001c29caa800a40c389001180800a210017a0801a1101640006092bbc1000020800a74337c0036c01c200032080015100fdc4801608027b30368d0800215fac4001c080008311d834801e03685800301c58e800240804e1d012270800e4477dc0018080010d080011513dc1500340cedfc00060809b590033908098080082904fa0080302c9de0001c0c00d800249e3fa000d81c9170028a43772c00367f957006dc080062b00f8e880120801bbf003474801a08005ad870b20802408052c90149d88004111090000e080006505c41c80643033b400240370bc0012080011b091d4080420803fcd0197c480060800ed10712b0801831ab80000c08002654c6ff88062,
  0x8df9800403a6d28002608000130d159c80348590d4009c082868700027c800e01f3d0002e03b94c00183ef70c02462b3758031a080534700064c8202080079f0e3c40800208c713900001c810206d838001212997c00160806641006bb8800c08252e9000b7080080847be5000040802e08001511279448006080011b00fa98803c084891f000060801401e3c8003608317c00ac080008b12eea48026080e67500081880342916c000aa080011b0feeac803a0c7c9800420330fc005401e1ec00d41695f4015c0802d7100145c83880801c45005a5481143ba93c004a03d8e0007008028ed0006c0800e080cca7002c0c80e80808b5700639c80f00801327000ec4801e081f5cd00007880980bd2d8001208080a5000334800c021b0c000a0802923000768801e0800d030578c4803c16422c005a5fd81000020800c7700180480ee08021950092708080,
  0x8006c50161c08004491a180008080483d00b648807808af8800640886ea300015080440800083039c8882c80800bc300e9b883500800b47ab46b8801c082f07d000300800208000a3080038b0449e5004e0801b47000b608046080024b21d5848014b38a0c000625b1a0008a08001c9080025f027bfd000a0324480044080556f0004108036c165f400420800b112a0d00800c085ca8002408a88a5000020801e0803bcb008dc48084bff0cc002a7f4968008e0814aa90002f480360801591000d8080140810c33000518801008010b1027c788006093f65700003c801208008a53f922880420800e5d00bb2c80780296f4008a34d58003080800ec32b0510801ebd8d0400220b1270005c0534980010080015b03bad8801e14da5c007a06cb680030080026b08005510165f9000a080137b3a5d2c802047ba3c003a08128cf0003c080623c2dec00c01471fc00281a4834019a0fd1380030,
  0x5655c0020093cec00b80802db50a812c802408032cf01f28480780806d39001554801208093b500a278802c08009a305a590803027db7000b406c86801740f6620060a0a479c01a67bc280000417c3280018080c1bd0007c88006080026b06cd448006080008b08000e308bbf100725ad4ac002c16d20c0022080023b0dc8f0802a244fbc0176080013310657080160b0f7c004a0f6110001801c580003c08019a90041688006080089f1d5ea4800a080092f009468800e08006b90898cc80824c3d28004a0254fc002a0800d0f020860802e080083f0025bc802a08028db0765f0864a080017508001b70476a5002e080078d015840802a083260f00012c80c203b7f800d04ecf1800d805410800d20800133016ac48032021710001e08029a70ca214802a77c680001c0803865001b1880d2080009507d6ac80660800acf001ab880088ce0a80066082cb7f000c1c801e,
  0x80af7f00183c8078102a2c0062082b9801961ba3d403e40904abb00005480b401d0ac001a0800779005b188034080236b0050408078080037302ae70801a0800a3117a3348024059ecc001208017f508b4b0801208004a300e2f4801202fc6800241f13600046097d26900000c803208044bd000c5080580800dc92a2d00807a08000c1029e0c800683ea00006608190210000ac801e01a938006c059f60003608008e1069a34802e0802a5f000d98804a25d37400b21ff320004ec4872c02460bd438015e082fd2f00014c81b0080019102f1a481f8080f87b004c9c8060080011500f04c800a08004810046688014317ff0004008631000200803857000af0806c08012fd003878804c01dd000096507e4c003808005993cd624808208271a30001e0802a10abd4001a626af8006408007453bcd90802a08031f700b69480360fedf00006081d3410003fc80a8,
  0x80f5170014a0803c08001cf0dac2880a426cda0016604613402b208272390008d080240803029000978803c08002b308004b10104d100a44f6b28003c436270000c3ced880004080016f03555080920437d4002208001070800115068d1900960801bd700087c80de08fac000e6080067f01e334800a080002f08000df372c61019e08006bb004044813e080055d05abe8801e0800be100168c8014080918500029c801e3a332800249a07c0005a01e92c008408f00c002a067cd0001ec25774008408010790093a480060801c0900172081de080984100e46c829643be08017408006d900365080be02147400240801cc901bc6c803c0809a8b00ecac80140830fdf00005c801604e480001808000e35392508026bbe68c00482fd644006a080217d0023a0c0b40800b9b0019c880a49d5b30004208695c010809149d100001c803ac1a3e80066080314500a2b480083f31fc0250,
  0x5ab240006081d60b000488802a0806e3b004d148012080021d0157c0805225566c002a1bbad8001e0801d350133d48026aab0c0002a080051b021cc480a601cb6001b608239e900006c808c08003590095d4806a54c4080144080006509b34083e0bc9300000c951ef8004e09988b1000014802808000ad031ca480020805b97000928802816c278007a04672c00b80862a2b000054816e080876b000a98801a9fff4c000c3f9f7c00240822d77000184806008001c12601a4804608000498a55088024199ec00078197df0000e08014bd0411d481e008010f101d584807e080032bc3a8e88046706fd4004e0f1290006822c28001380800335070af080d808029d5005e60805ed560e40018080010d013b24807408003df01766c81980800851015b8c8010cf52d400842b9ddc00020801f51000d90801e08de2c0058023d0c000802f76400ca,
  0x8115010003c080440919f83000038800608073c9012094800608007510399e0800c0806983005a0880120593e4000a0f13b00068077c80007c08018fd131868801408000e9a37060802209ebd4000208262450010d880040f3c90002c0800a85278818800a080340f001e0c803c08015490a425c80080f229c00a00802f6f00efc48026161c9000646fa368032c08000710241d080700f741000b003f0b001380800bb904b140800452327800082ac208001208001af0aa5b480545ec3ac010c7f6a7c0030138c240008283dfc002e0803b03005ad88072080016f080049d0114fd00f2081309f0007d081080800469786b2083fa08033eb00f05482d874712400460784b0000e0807fb5001f34806c080427d0003ec80c4084147d000264800c1da9840018080098506eed48012173e68000c080796900147081084a3fa000681ee8f0002402ec580042,
  0x8008337260f8801e1c4e0c001e08477670000d080180802a6d01b2c0806014ee8000ac08000c708001a51180c9005a080748d007a9481220c6250001880e400008acacdcc01ec0c240404b410d58c000202fa08002a08000bf030c348034080298f000ccc8054080385f0064bc807e03e388000603fda4006cdc725c00188447dc009c080061f02d57c800608023dd000ed0801a0f143c001c6390cc001e08021730712f8800c08017b3001d108018080009505e800804a032914001008002cf0d359c80082d6aac010e04d1a0004c0800d21004ed8804808000830800101049f99003e0802983008d74802407a16400b4339b8c00060805c6f00034080240801f7b032fc8803c08086b70023008052083f04100051c805c532bd40028080975d0086f4803802ddfc0064080595702e82481ce080006508001bb0d2181017408004c700a218809c7bdfe0021c080035f00e6288474,
  0x82e127000528802a08000df0ad5448008085f4890001cc807603d54801c20807fed0010bc807e08019330019988050889c88002448000028dd862c0401000011080007f781381002408034c90028c8812c042ea0019408024af07d4f8821c49418001ae082a0bf0006e4801a0800aa96bb390803c0806a2b003ef8800c083543b0006208006083a27f00010c800a065dc0000208529f70000dc80525362980008100bf800120cfff40004910734010a0800d0f40ef2880880d870800ba08290ad000e4c81ec246ad403720890b8001209df14300000c80066bcb68001e38b2b4000647c2b000920814cff002774801e667790005a01b27400cc08034190004e4807cc7fcec001a0ad2e80006538b94001c04debc00324d9ed0005a0809589003e5480460495f000c808b1c0004218578c005e0800b9300510080320c63ad7000004805a,
  0xaf5da4001a080307d013940801808307d50000b0804642a6140020080026b020a4480120802e030021a0805e08001cf0097ec8092080dd69000340805208011a70099fc818e01f700005e0801c73003e7c80067723c80086080871f00022480584ac3c4019a0800d3f05354881240803fe901170083300829cab000060813808001cf0584d08026143024005e084c519000318803e268e4c004e0e2730006605ea0c0060080035b007f6c8082080033739eb80807a082341d00016c804808000830358dc80642dc21c006e89ce28006a1451f40030303c6c0018a9c10400020300b0006c9862e8006c08004a30049c08028081b4d50000f080080dd5600024080539f0086c8807e0801b0504f844800c03fc2c0016080535d002688802c08002d701f100801e0536cc0042d0c040007202e264000c0800397050fb4801e080474b035408800c081b415000110801c,
  0x205d80018080c4cf000238808e08000ef161d248006080001d0943e080081d94b0006408029830014b8800c080013d059d3080800804223002ab08088080010f0d9aa08090080bbf700084080cc0800859009d38825a28433c03245acb14000a0801ae3013068804806b418002a3b36640050129b2400ca046f80003c08001b7008748803614592c00020800dd5001888800c086f1ff000080801e08003a100efbc800c0801a930015ec800a081960f0000a880060804d810195b4808a080ac450050e8802a120534001823628c00120804fcf0232b0800c98e81800260817ee10002cc804e080147500d1b08372080d1400880800ae50110f4800e11204001de133e5402b4092ef1b000034801094dc94004808482930001a4800e35fc30000a0816897000c3c806c0801f7b01848c8012080003d08000672f8141005a17d66c009808020ab0085c4810208008e1266a88809a049ca40018,
  0x293f8004204ce04002a08002d70cc0b0809405fce803f20c2d339000004828c020184007a3fc54800102a8718003ccff2a0001e5ed334000e041af8004608249b3000f5480da847538007205ebd400180818ead0006bc80c00b76c400041d5014005a081b0dd0005888018aafce8007e081892900045c80321527f80022145eb4000208006110b1760808e080e87900123c8042095dc000200800d8500140080d00800dfd174ea08338081fcaf001150817409dd6800c408006ad00438080cc08046cf00463880960a48d4001ed5f780002c0475a80052080a0db00a4c4801e080004f08001151f7e0900020800b3f001fdc8046080016f12d4e88012080019100eb8c80a4080b34500031c80940a233c700000c80f808570d3000104805808003f100705c801419ad74000c0857a5100008c8046080002b2cab28803c16e54000300c61e00014,
  0x8000ef0f81c4800a08000ad08001c10ac5a9007a05a03400600ddf0c003608002e300a238808e16a85c016e080017f00c03082ee07fa94002c236e1c001807d52400248d340400220803217003120803e08001a512be0c803a17ded0007a0801f51000c44800404689c004a08629b10002608342080555b018134809c08018b92032c481061d80f8009e0803ae102304480224de8a8000c08004e1022800809667577400260802fa5005a38804ece55f400460802b4f001c2080540817d110006d8801e080127336291c80120801aa7005ef8809e0802b7b05f35c80300471a4001008002dd23efa48014083a2850003dc805a2ac1c003640be518016e0807db700024c818c080d03d00458480060806d93000258802603b1bc001808004e100799c806c080155f00508c80040800a7b569a5480aa1a1a480036080d4ab000494805208000bf08000c104c1590096080138b01719c80680815e1b000314808a,
  0x800d8b003390843a0803ff100088c81660803565011a30822401adf80018085088004c084a36f0000c080060b4b4c000e08000ef08001750173d9000a0975e4d000024804208055fd000c0080d207971c0056080049d02f210803408072070001f8803808000b5080023b05d1e9004808068ff001018802a320b9400340253bc000e07ceb000220565ec00601aee5400980802a01064a8c80700802fdd01ed2c8140080fe7b0000f484428a328800ba05a17401fa08003c71b4030806008002770073f08048074f20002e2c03f400780802b4b005cdc804a08e340004e08000890fdfac801e080016108003a100d9a9008e0801fe714da74804420cf74000a08002ef28d9d0800808007db001c60801835a3d000103162f0001e4578fc001e08032290013c880181e87a800260805dd300616c800408096d3002c1c80420808785008f70802c0b73e8000402fe50001a054d4c0060,
  0x2a283800560812fc10001c480d8048224001e01eaa0032208000ad08008db015a450044080078b117e5c8036080b53f003ce8801e642bbc004c1535c4002004e28400061112f8000a1dcf4c00380a3cfc0028081f54100147c8006083596f000528808c06ae5000160801da70105e4803206a2800030080136904f6a08030053b400060206e00005e01f05c018c08000df50a9e480260801c3d06d0a080e4080004f056e2880660813e01003044829208019db0b5338814a08a534700003c82340275dc013e080024b42ea90803208005b30aa9cc808408097370069ac8028080cd6700014480244e71f400020801fe108e58880300875c80090069d180004080085330852080062fc5d400364cbb280050cafa38003c080fd190027508064588fa800a2056ff4000e0800fb300320880ae02f50400fc0807e05001d24800c080628d00061c8076,
  0x800a49004038801e080015b08004eb00bd2500200802ac506ec0c801008068bd00987c806835de44002a1b4b68001e0cc8cb50000048010029f04004a06fb780024083a4c5000050802a0806c65000e4480780aff9c00160806ae1006ba0800ea9762c001e0a05f800280800dcd6eede8803c0801e6d009cc0801eb67a44001808055e700db54807a0800fd30048e0807e08032f30022c480300a61cc04ce28b86800de080059f5948a4801e080cff1001e5081b008006a30576b08052be1fdc001a077d0800820800b2d2cd42c80f0029cac001208030710038d0802a080006105ae4c800c0c81e400028a1cc0004c9629b8004a080da1d00052c80240814bb100076c803421570c00d208009d9067ec0801248a65c004808000a3093a5c8006551280000e0b87d15000004807603f9a8002c08011c500b26080101000007080001f794a0141b00800f4f249c608258081cc51000270827c,
  0x47c1c002608001b101a80080e4080181d008228803c0803a51001040807008034690043e0807e0800a6323bcbc80840801567115f44803e14f020005808004bd08ceb0802008000fb080016f1ec011001608002330334ec809c0807859000654802a0805213016ab880269b55dc001c0803749002a9c800208196390018b0801c02d19800061ce54c0012080006b0387a8802a080074f099aa480bc0a57240666080008b28e3d0800c288158002408009050e86d0804008617f9000090806c02b27800aa021fd4004090a7c4001e0803bb7045708800e01a0d4000404f98c000808004430195dc8040080a1350001ec8074080084104270c8094080b7d3001e5480249589bc0006080e161000c308008080033d00a240802e02c43c001805e08c002c0800329004a44805808002c500936c80c008001b1033bdc8012d05c7800aa378d0401a202d03006d8080015d06b94080080808ef7003a308034,
  0x212140000408007f700217880180b23c8002c241ab0006608000df080062301618d00e208006b99bad20810208002ef04acc4839c463d6402c602d338003cb4d9a0003a105a2c0044080042701208c806631d468000c080028d08003710062810076081224d003ad481208ab7b4001e081dee50001f88002080244100193c800c1cdf3c002a080ffa90049b8804c083395b0000f0804e053a6c000c08069890183e480ae08072cb00090080140838ba50004e88024080045d011530803008f23b700001080ba02099c005820a7bc025a08004430091d8806c080d80002a3bbc7c008a048758001c08001bb8ab6a08054b3a9d8008a17fc04005a08009590182d08012a7d6cc000c0800f0d01faac80a80483b4005008009e38d49c4801e1f2098002a17392405ac09f2bc009c0808da700215c801208032ad0011008016080e68f00030c8078080159117fdcc80cc,
  0x163778000a1644e4001a08002dd03944080160801093010e6c80380800ec32188e4802a6574d0001ed6996c006403ae6c017c080144d0088cc822e08151a900045880de05c74c00c6080189b1be21080360800f2900127c805a080c065002db0802808024a108b8c080140a2aebd000008800a080028d03b6348012151da0004808002ef08e4708104163498002a080a7b10023d4802810cb0c02060802fdb00569880100802f81000b58804a08022e103039480c4080035b0289bc802a353658005007aaf800666eddc400468cbcb00030080044f0b73908066a7e524005001cb1c01a2080064d36c180802606a18c0022080044500345080fc2f683803ec082f3b70001a0804c08011ef004ba8801408004a300bd20801e2cecfc000408000fb04fa3480020549e8008a080013d0321dc803408080bd0006cc8030037d04001a083740300036880120c98140012,
  0x5d494016c59e08c01d49b1ad402ae0804c550007b8804608075070178d4801e0800cb304d4c0801a080469d0333048040080009d0729cc802cd667d4001e0461f800120800745015694803a0800f43008460802408009a30076c880440811ba50003508016081da670003e4800e143798004008060f5000dc880500803925060ea882500806f17000c7880ae09341bb000024836208006df08009e3002249002208033fd00d6bc80200801ebb0d2dac80120802e390023c08046080071304226480f0080046902b2e4813a0800137436b208012ca259c001872f37c002e03bd3001160c8b2400d80203d4000a08144730000c0800ea65a34002e0803001004518804208000652e93d4803639fbb800380801813000c08802a0888c7300001c81fe6361e800121acc1400401b3804007807a60401d6024c6802b608176890010bc80ea70cc3801201000013d10ad8802a0800a9728a214803e,
  0x61e290005208002a100ff3c8020474e5c0052170ad8000e1dbe8c001608152d70003c080300985e000600475200026081aa2f000254806a080033b202800800201e064001e0801f910251c080a808005958014f08040168630012057db900026319a44001608a4f8005c080308500068080d008000bf02922082241a0f48029808000c501732882d00866e4d0001c88056083c67d0004e4800c0805db900ac1c807808008e10020e4805a080510700ad20802a020144002802fcdc0042083e46b0001c880380fa058003024c8d8000c0801a23002450800a1adc3c0018088584005016744c00a208e6e99000028800408006f1101be0801a08081c7006b44803a080008908008510276a90066c3fb7c00960800049080019142a681003e08054df0021dc802e08002cf00613880d21c392c00060824e83000a98815e07eeec01e00801aff0029fc815a08026ad000bb88032,
  0x80048b2b570880620cb714005805b67400140796840040044f7c005606235000349cf6a8003c0942f00020549910000641d6a4002a03a7f000161aebfc040408002e3005d5c839608311000a23e44dc00480802a2f068d34802a3237580042080033d016544804ed920c800182b2a88002a050aa40028080041901559480060800829011b98805402d3600050080007f030080802808029d7092430801e0802da1019434801848d0bc0066073a280036029b14008a02ac48001a08024a100292480340801e2b000a14803613c0b000689e6ea00024a33d680022080bfad003f6c801e0803b7b00f5e8801e0d1f04001a0833f290000b8817223befc0450081cf5d0001bc821806f674002e08001d3031a88810402891000708c31f000260283ac000a08001b70bf3108080,
  0x470f000220318cc00240802b2701673480021d81200018080b92f00059080125ab71c004203119800602b764804660800b1b00201c80ae080082100d86080300825fc90006c080b69acb640006286dd8005847d8b8004a03a324001ec75fb80006080011b010024801e084b4d500038080b808002ab0cbe50801205445c00080801849002ac480520264a8000e0bc4393000004801e08008ef3f896080f00800ed107c7008094080069d38446880140b7fd001a20211ec01620802221001788806c045f90048e08001cd039304802805bac400960800e3b00169880200800f430752d880b4814b1000960d05d4001c08013c3036c0c803c0cb4b400020800239023d70806c4ef5f8002e080eb6100027c801a0802113000c08801813d4e80006080203302ce34801c02aeac00cc0d199400260800aed01c1b080a815dd200004,
  0xe8978001c08092d70006c080322e5c04001c068c0400180825feb00048c815c0800595186e9480de18bd0001160806d5d00b884814201a2b0010a6fc73c00040804dc9009fb480500812323000bb4801008aa5c00a80804531000d2c822a45b470001c080022d00ab18804e08032f309675c82ae0800337b0d860801e080023b098f9c805e080276b03e8f88002192bfc000a17b650001e05823c0062a1a73000900809037005a1080161d3a3c00740804bbf00530c801608011050252f080b403a42800380800d2b003a18827a3aae8c017a0800047354b70800e080aee50001dc800a080164f001ec0800e0803a270093ec80640817dc10004d4804a0805a010067b880d0080161900106884c203cf84002c0801d5d003e54800c100a44006008001cf03b09c801e1d9638000a0800239080044301c1c50084396d5c002404f71c000201ff90002a03da5c0006,
  0x8004090877d485cc09e1a400281d7d8c005608008a5008870805a08128cf0000d480220801f0100c7688042094cfdd00000c80140803d2d0449d4803a081428b002208801412bcf00016080334700149480440807357000a7c800a178908002608408130001cc803a08010af0ff018800208039dd00071c800c4035040012080024b0478d8801608001f301b894803c1170cc002a083d3000600813c5d00087080142834a8001c080a4570024f080a20800c6d14706c800c36f66c004e080088302c718804e080020b00d35c8078b612c4006e8f1c700178080003d159fc080e0080032900c380801608007792048c480120d97700068089c61300002084c208019450f18ec802208030790021d88072080022d182ebc805647f4e8002e021d2c00440c4b740064059d3c00246714cc001ec31de8002c080074f00b080803656466400c608056750033b8806408045e30003c080a4,
  0x8003fd487f8c80320801327026230801601c2b400f008003d74a7b94816a080326f0019308192081a2db0000c480903160ac0022080ea190006a8806c372b70002a318ad400300801633001374811a080051101b85880800832a830000c8800c23b7500028080001f3c93c0c0141ac48800c408000970ac9b0814a08040a3038d0c80540d6adc000c08089fb0142748006080d2e90004b080020806f9b007afc804208008c30030c8800608008ddbea6248006080b7f5005690804008173ff0007b0800602afe404ec080bf5f008afc80e60800a2101c660803a0bcdfc00960339c000a226f19c001823a9b4000e080013302015080a20800935002d64807c10f26c000e08000c508002410541a9002808011a503358880202b5ea80084080042d067540800606b3cc001e08005cf07dee8803c0b4d0000481d9a70006c80ce780018081e6fd0010e880ca0800239026ae483087c2eb40040,
  0x801d1b011ef8801e080464500695480020849a0b000178802e080028d01386c80967a1a20007808054f701671080261e3ff400ae08004c70150c88082080059f35d02482ee08001a508005ab00acc9002608004b1049034806c080a5df0044b4803c09448c0028080446f00f8c48038085f7f70001ac8042080003d17b76883e202cd9c003608002a10056e880489c9d98002a8bbbdc007a088ad4300008080b209220c5000024802022c36c004e0800f6703e240801e051634000a1000125041a90806c0834780068dc04c80096133fac00900800cbb002e24835e096b40001408001a503f688806403a8900014083a861000208803c0252b000041052b80012145d7c004208000df080037102d6010066080012522842c810e080031d017fe8806e081451f000ba4821608005ad01f5d0810240136c0192083dc4b00060880042764e00042034e84001809a36dd00000c800608bda00036,
  0x124028007208019b50038d4824a1db5600018080035f3bd690807e080161b0317dc801402ba540010080077917f1b48030080188f03bba48044d2957400c60809025000688815a09d433500000c803c08527d1000144801a097120b000028804603611400da080f41300252882340801127001cf0808202d14400309c453c003204d69800661600f4012aab68280048039ee80026175cdc001608687dd000240801208113810015cc80bc0406cc0090193b1c01323312a0021c0800935233068804c0812dbb002bb08062083adb700013c80be0808131000f90800608026ef09273c8048d1c964002a5230200008078730003a0800c9d83b6a48020080811900283c81a80803c1100e88c83aa0861c210001a880126b892400528445f0002a081d003000624802cdbee34003c081e6a100014c80b80419f400060837a95000330802403ba180030,
  0x81e61f00078882040de3a000702004c00006080535d0018cc800601d898000802b8580076080f223002d3c800808079a3002ce4808855d76c00ccbcfb1400ae5ed3e8003e0800c73572f84807c0c1b84013a080f827000a90801e045f8c006c080017b04d24c801283a2d8003422fdd0003c01a298005a08003710071ac80c0080032945c92480b4080326300c084818608a3e1d000030804808001b10241e08026069de400580803d1b00099c80440f343c007008002a5c7e00c82ca080092b00a5d88114080009d08000c702bd4100681e1370000603631c001808036b9003d3c8006023de800486fe90800522bcbe402d608092bf0027d88002080c509007dbc80120888d930000a0802a6aaefc003c08009ad01664c802e05a6d800329dbadc002812576c004a06c2300096080100f01256c8066051758003c080a10b0038c08054,
  0x8025d9001b3c807202d3f000480369000026022d0c001202e6d0003408000fb5f91a88030082853d000078806c08724b700003080b40ecf28005408094630002a0801208016ed29205c803208015cd00282880222632a4001e0e3778001205595c002a080040917d4e0803c02269800180800f25002478800e1847fc0196508170005608009712d73ac81660800611008da8811002490802ec08009a94c980080320801d231216fc8046d420500012020a6c002a08059e30003d8803c0679e000241687c800ea081c17b0002dc80f608007ed009b58c0020801d1b14ce7c800402d324001413a74c00360f4f58002808013af001128806e08210b500052c8046080da5d00024080d415d948001c07722000020c6584001e08006df5c9720806c0618e80022408cfc026002fbac0156b8a708007e68704400ba,
  0x8001675301c480400801b37000b4c801e080010105a330801208144350011f4804208fb90b000048804808001cf1a6aa88054080020b018090802608031430006c4806a0240f000a4080955f003608808203a2840044080ac63000e24800a0800f0724baa8800c087c14d000090839808000fb060560808207d784007803de24005a080f3d1000678805c0b80000096080015d033c14809008082310030a480160fbb08003c0800137013dd080360cf26400a80801e2500078c802a080042d161100800e12414400fa08030910010b080200e4f7000040e5938003c360c30000877b7e0008e08003ad07098c80260800b5d00a318805208777c1000054803608095e9000198813811b45800c8080025f1c2938828e180734036616d24001da080dda1003f0480340985bc000e219c0800644a76c000c210e6dc003c0569240018080023b00acdc8006a1eee8000a,
  0x92eb6c003e0432e80010552738000c02400000f002c46000020919fc002e080002908001b111cc41001e07056c005c080ea71002fd480060807dad0037c080102d3060001a080014b0e9c8c800c06f31c004208da10003608183070022f480a28a06e00414a19c980004080263f07965080300804b13014af0800cd09128006603b82c00da8b28c8006466a590003c0801cf9018a08810a21bb0400cc08044ad0003f482c40805e5700053c801803716c00240f2ecc005e0800e6b016f5080420801bd7002b5c800c08014e3000e1c80060b1d38009808c605b000028800a080082905e0748096080ddbf0004388014073eb0003408007e13b67788008080080fd73638800a498cfc003c080b821000294805a143ef801881f607800ac080102522149083621cb8bc005211bc08001a080063d0e193480784ea184000c,
  0x33418000620ef040022083e7850000d880301f7448001a02f64400e2062a90002c0800aab00314880466efd6c0086080006b080007f776201001217285c053aa74e3802d08e54a800460800059080023907b77500540872e0300009c805a08002ef5ef6e0801e01d6f4004408000d301acfc801e08000b30a0d2080300801dc5001580800a0334a4003612f60000480800679014c10805a0800199080039700ea3d00420801d870a01b8803c080e35f0003c080661000043110964804e08044a5000528800e2e108c007e12aac0001808000e3012d7082441bacf801260e8e9c000c4261d40084061f14001408213c5000904804808008cb006d84808a08199bb001e10801c02dac800120aa5ec0054080079d562ac480140804e8b001afc801c0804c5700a80c80140800067ac9b1c800a080116f045510800c844ae80020080981500e438836c0800cc7004d8082da24903c000c,
  0x801f4b000df8806008000b508002ef0151f9005a02fa6c003c0805d05001734801e0800049080005319bea1005a03e814000e084910002202b65c034e0801367004b3080f00800607006d5080424e2dfc002c08003fb97276c803a02e20000f87064300018080018d07d360806a0fb0f40018080052700de24801808007611b8a24800e2b9270001e081a7590003448024083f31f00012480542dbdf400061d1388009c08034450180208036076c0400ae0808dcb0005488484080006708005ad032c110006b421e40036084ebe90000d8812e080b5ab00431c800a5c70d800080800d79073a688042051ee4042a080008368088080120f33b4001e0800eed03b5e08032088146f0000ac8010080496d002664800608024f70112b08020080843b0034908016080017f010c44800e0805dfd0024c8801806d6a8006408024d9015c30807420ff9800220bb11c0048081dff3000d7480ba080a9430001e080a4,
  0x80bed90019e4802e08003df0083b880c8080013319fd48811a1cb9a40048033d7c008808006ad8d723c805408bf31b00005481a002dd0c026208006df015798802603f71c011e0342f0000ed1c71400342693dc004e0800d5516df708018082c20d000120803c0804ec101ea988014058400006c08000c10cd5288190083fb80162080058f015d5c803c08019c70075cc80540800d0f00900c80d8125cc400c246f6d00034080bfb9001d88806c034a1000320884f2500004c809c3c012400222a26d0000c080429101d17880c80804a0f00bd38811ab094dc022e776708015c0983e9900002081560837f85000514801e0804159000488800408000fb027d50801404dc180096080090703967c810208033a30074f8800a0802c9300231c809c08056d5003f6c800e3ca97000be082481100009c804e080040f04bca88078080023302c538803004b648002401e180003c,
  0x354880024042d70000408571d3000108806e13fce4003408030790210fc803c080010d4efcb4803c0801a0501377c806e537ed8003a79a094001a0754f00004080011504d1d8806608019ab07b0fc80720800fad029fe880087982f8006c67093000041c0a28003c0579300008080078d0094608088080ae670003f080e608060e90010dc854a08110870014d0810a02aa04000c0800125d9dadc80040ba72c008a0801a890028f8801237413c000c084d75f0001448002081d773000d888022080c4a500089480a208000a7468de0806608026b302c6f480244d463c002408000fb080013d0294fd000808014450db35c804e0802a65000e38800c083a42f000200801601c7f4006c38d8340008dabf4c004e080d823003910800a080041915708c80901494240014602cd4008808000830800095075d75000c90f90c00fc08006fd00543c80aa84458000700802f5100b6a0815e,
  0x92ee000b476b528002a715d7c005408001df1e8a6c8018271a1c0084080408700e9ac805a0800b3f02c97080d2080005908001eb03be5d01020804fa5000f48802c0413b00060177cb0016808054eb01c54081080800ed102743080100cb310009008008e101e2708026080281f0061e48022080017b0102608218080795d002ad0804e080060d003ddc806405039400240863fb300005480060807993002c8880963f2154008608000b3080029510e5c102ca080737f003cf4811208002cf1546988008080277300e3a8808204f3bc000e7c9b980042437e3400126532d0010008002930308708060064050000c08008ad00274880122734a400303232d40002080021d020ad0803c0800935172118801e0ea844003c2bbca4005808094e700b57480660801a870008e8821e089f90b00001c80765f89800386055de40300634afc000a08032f30175208018c655b0002c,
  0x1335b4005a069af802960f54ec026e11196003c00aa2200026c9142c003c17c62c00820800d0f1270c88026c5818c00360808a6d000fe0801c08008e90073c8803e0800241131d74807e0801e2f0009d0802a08006f700f064800a08003a9b54d4880300825c810006d8800e972fec005a04a7c8002a08004e14f9b8c8022080016700a5c080382c365000760800de50057b4801e021c480038040ec80016b3a90c005c3d52b4003a026ca000f00800089b7b100807206b7cc010a098b4800160821c8300135c80f20803a03000c68853a7bc574007e08068d101643880d202751401320801343098c8080042fd3a800060802e850031bc800e32daf0000a0800b7b15fc6c801e469e00000208f0d3100001480700e553c0024020424001e02167800200301880016080170900251480026e10c80004,
  0x8095170087e0808208020b9008a3c802a080444b0005288054081e4a30003608018021f90002c08002b3024598801c080477d000960803203325c003c163a8c005208049690095a080c6080566b005ab48018080042700eba4802c080017b177c04804c0848b7d0002ac80cc03095400ce081bf370019c0802206b934004808070bb0005dc8062092e8800160800be15dfcb48668080125f2fa3dc812601cd20003c0b90080040100001f4c53788054618240002a0801b59001884801a151fa8001c080a4c5000600800208001755954fc808418ec5c0052449970001e0834d6500081c8068080259f0034c480042e9464000ca70334005a080b867003f90802c0818b35001408801605b284005a171b28000c0800ab5017a60800c9353e800602bd298001208188c30018b48002080074f0107208028080032b011490803008003b9080078d004711005639193c003c03703400b8,
  0x80037300ff0080c61cb48c000208000653b6ff08040d4f7f0001408dcc5b000068801c261db00044080109d01bb488034538f20003801efb00004080004909622880801b3cf8001c08001911c191082c008014e3004430815601a20400fa0801f0103981081a00e88500090080028d683e30812ca54b580028053ce80014025360002e9b60f4002a08028670457b0800602a48c002a43f71000de08015f729dd1481881bba740024080085f08aebc801608009051461f0800808006b900fdc0803c08004455cf5588040080011905d0a8800620e194002a08011a710e858804408001bb1a4aa080280800233026f70800e08f486100001c80042560140072b8e46800a80801fff0153d88054082b8af000090806208013f908052480be08001c9015e708224093b973000028830652541c01d429176c00240a31e4000c0804f91002f6c802208006410087908068,
  0x825b130005b4801208036af000e20805208030df003f0c801e08000257e57c080e01fa200001c081825100079880a208001bb71d27c808a02a510001e080033703c114805a10bd80006008008330123c0800c08042890054d880440801fb50079a080c002f8a002e2080f04f000c34800407959c00a83b04fc007808000c7053e4480da0801051002f60825e2f03a4001008033f100b9dc806c04f1940066198a2000543ae108002408003137406d0801202fd24001803ce94004408001cf039b0c80160804d8d0368e8804e080013301287c8002178c18003a08360190000b48098beb44c008a055a500048080035907a480805203bfdc00ae0e4d8001be46f6e4005808318e50005348140088454500004480d0025c74000c48fe64000c0980d5500000c801402977400300560140046086fe5d00003080d408002cf03378881de087b91300005480c6,
  0x8027190011c0806a08f31990000548020a71494001e08003c72aa21080300a56b0007008000610991b080140800bcf001e28809401a460004a08021590061dc804e080010103809080e408009c7001d1881080802b9900111884e40800329178b90801407b628004676e57c003208036e9000598806c0800ac100bde0806408029d70012d8807a94504c024a0807219000c30803c28219800aec940d40018099787500000c80360800053057720802608928db0000dc80821d7450001e11a51c00021314d0001008002570271b080140893c31000058802a08001bb017a5c807208006fd002ed080e402b4d8000a4d35ec003808101f9000524802208010a5091ec0805c0fba88019808004cd1a69088396080049d080089b0042f502162ddd800078453d70003004cb5000646281b8004808000ef014178802442e550007208028510005ac802408000470657fc804e9932280002,
  0x80004308003b3057bb9015208031190033ac807013218c003603c2b8008401eb40000808026ef000a1086ba1ade0c001208006bb033f58804808016750012e8802a45b854005260b13000540803eff035a1880060802755000d8c80060800e3b14bef08012080d3b10010d4802a082de8006c080024b53d48080b4080035f29e3c8801a080051b0432bc806a094a70006c0801c2704d4d8804a34534c001678dc38000611691c002a6a9e4800bc08000ad1e80208016050acc0008080052f3db47c806c1e82340018c9cd2403a0080092503d554853c08030670008fc803402919c0042080ef95000138801e08006530cd0ec801e1fcbc00024080017f02cec8800e04c96c009c080174102b03c80040a984f500000c80f6085d0f10001b080080800943003920801e08001af08002cf02cbad000ac42690001e081961f0002dc80260827feb000578803616c46c002e3f48000020,
  0xb55180044385240000a7b327c004208008bf026f88810809370800f002281800240800a630081f0845e75c6c4004e08006a30a1e78801215899c001015ab54003201f57000d208418e50000448262080024b0800427013a59000e038c2400e208003ad008aa880c608018710e6afc8008080012503b45c804808000fb01594c803a515ce80018099828000e5897540006080366b066ef08030080f91d000590803a06075c006609c750012008d63003a22e9dac009845994c000c04b23c004c054a7400080801d1b001dfc81740807c0701578481ce08000b50148b8803008021dd034328807c0800557cb0dc080aa0803821000ae480ee080008908002cf0dd55100240805c2f000408801a2e9de4006403006c000808007b55708e4800a2df0d800260800c0b002c2480360800e9b001210806008007c3003070801c11a5e8002a080c02900378c8036,
  0x2fc6f4000e0839ddb00059080880804c07018900801a080050b00580c806ca75dd4003404b8ac001402b73c008208006410088e0806e084942900008c801c080122b007d048038080006b08004b102848d000605c99000043fbaa8002408003b3029b8080022fc8c40094080091d030e94803e08035c300ca18801c66102000da215bac01e608084230002208082081f3cf0017f4800e08077a7000e00800404930800e60806c6700025480c608000bf075b2083060e0d4c0270abf8fc0004080004308001250c58d500060803ffd02dba080140802b69077de8802e01b84c00c80645d400044537a4005a0803161004350801e0803c2901aba4800c0cc2f4007a0f8768001c1d1ff000300804e79000330805c080f5fb001bf8807675b5740042084e2350001f880ba080462702547c802a0a1d00008c1775480034a95a800044c511e800280802af10027488030,
  0x81ef7700009480a2080067900372880be080010f10a7fc802636bf300004b2777800980805567000628809c08007ed003020819227826c000a0800509163f68803c08002814ca7f0804808023bf0071a0826c0800a1340ea78835a08148df000854808a080358100fc808048041a10002408002690c044880180807211005498800a06c93c008a12def00032368ddc00160801bbf09ef40806c080b3c5006798804801fe1800240800c6d448dd0801e08005a702c5bc80c00b5be4001e054858003e122c9c0028080050310232480f60800dc7001aa08090082f1d30005408012080bbb1001dc480480800b57100f44800608005770cc78080aac7f4ec002a055ca8000a0800095080014b0cddad00d231f1a00012080156506e10c8038080972b001d6c8004af7994005008016e1001bac80040800f5301d1e480380800e174a6044801608009f73096c080fe0cbf6c00a6b7ef58002a08009a300498c84bc,
  0x33038002a085a34f0000d4808a08006a3030c2081e608c5a2300004480e80800119106ddc805a3d635003780b1660001a080b5bb00375482ee083e41f0000b08058080102533c5a0801e0800ae501a94c802401bcfc000e963740002403be1800280833115000378803c2cd150003608ff04001a0fe1700004118b78003e17c1bc00060817789000a00800a9bc9f4001806582c005a0800e7d00bb38808610701400540809aeb0012148012080020902cfb0808211c664002a0488b802360801f3900073c82800803b3900876c83fe080004f080017f052031001808000ef01a3c0813608152ef00243c808c08021410023cc803a0806ddb0033a8802a36c894004401c334000a0f400800140984e230000108058080001708007610f07810032049bec001ca4efbc000c080006704877480360801d3f034aa0800e05b7540048047fcc0028080002b1634c48044,
  0x805419003ae8802a08f9aed000044801c080137b20f6ac800802882c00220815ccd001a58804e08008cb00594c802a0b4a0800620e554c00541b55f4001c02c724002a0290a0002608006f719ae64802e084070500004881dc081058f000e80802e0b49240002638ce0006c08155f30010b880224d72dc006008578d500003c8008043dec009a080013d042c00800808036bb002b70805e0d629c00740800c310024f4801e325ff000220301140108080298f000b3484d4080215901914c800608040430183a8801873c5d8002c059180000c03ea08001e080cedd000cbc807c3f8754003c0802807000e7c8014080008308000e50b76d500604a665400540868f4b0000ac802e46e150007a1518c400a8037c6c001808290bf00078480040811cbd000114802a08131cb000f00801e08010a3023c1c80020bd1c000060f92fc000a08417ef000060802c,
  0xb5c29000020800db70234ec8076194ac0000c08000e96866b880da18b194008e080166f2cecc8812c08002b3263b80804a08648c00060801d7d001720801804f31000300805a850107b080b4cf3c2800480800653080074f0029f900060e692402460800f6b0038c084d82789100006316df40024080169700f4a4801a080006508eb988054080d06f0061608004084ff130000a880b4080a4ef0002108006d2966c005a19053001d408002871a79d8801a02d704002208002650273f0800c08006c50109388026159eb4000c08123eb0000ec8010080569b01e0b480720800259010d708024080254b023f2880020809ac300285480120804d950321e0801e2d31c400cc0b0aac00a8080913300534480e84858d4000e3f7b10016808006fd01594085740807741019998804e080862f00a1dc808a1b1f98003608086cf004e3c8032439dc8000a08092b900096c801a01c9d000b4,
  0x4e9f8400380802f45000604800a080074f13e1b0800e080118d4770bc80820800133080037302a6910054386628004a0a0cc4004c08002570e96f481d60800259aa5cf081080811381000160803a08005bf089d3c804e080e8a5006390824e080003b080024120907500dc08004c7080077900330d011cdcf6e400100821517000b94802008de3c7000014805a080227f0027108048032ce000280246900038080215f081320802a0474dc004e08054a90009d0805a02f0cc00e851dfec009e0820a4d000a70802408006f7047668801c08004ff004c50801a080089bbea65c800a08021f1027318804807c7b8005a08002c54900d480cc55e9e4013e080122b34395086180dc7a00050080069d003580801008001b723fb20803e0800347c3b23480220a88a0002c03723800d8080580f01368880185f7ab800105f6d4800145eebe0002e0501540014095b827000014801c0803b03000534800eb1a108004c,
  0x800a3d0a90f88008026318001e08000df01b0bc801c8535e400060377280054022710000208018c715bc9c8040080180704d55c800608089db000780805404fa58002408002410089d080120806c31006f848018a203fc003083403c00440233ec0028080094f001c4482b208008db59c160830608013070144e48042749fd0000e2be3a400580806803000294803c0802c57003ffc802c080191501d0cc8010af5a14002623979800282416f8008c0800e950023608090031e800034080107908e21880e01403d800a60800eb900960c802c62216c004805961400360de26800b40801b4101639080060800eef00107c8028039864004a08023ef0107e0828608000e308c67c812c08023f908cb2c8090042f0c0572080c4990054c8808408de7fd00005080180352c00022c7cb54000208021590020a880d023ca78001408002d72838d0802e,
  0x100025f020de080964f787c006a053ca0000206491c003c080031301c3ac80480800ffd0315a4806408008530b9d24810e0aa01000fe0266a4013204d890003a045e6400200bb5c4004c08000c702a51c80180800f0b29abc4815e2e91f8008208001995693c480a8083be4900023483c0086b4a700020481143d11240020080092f00323c80187cd55400363ce480000601fc640006080020901713880b408005e708006f1004601000c046778003c0801fd3016cf08010039090000608014e30113c480180ff9fc00145c3efc001e19bc50005ab1970400a00800b9b003474801424f634003408049df000ec4801e10f5900062082ab5f000434857a1135c800682631380072080ac1b005ecc808461351401684fa5240030083b8b1000484802e56aff000243c787800c608069c100129c80d208018d7000fd88018,
  0x2c96400da08002ab02e478853e080042701305c800c630bc4015208049630011c0800608004eb0cdd74801e080014b1d7ea880460511d4005008001331e796c800c080064901df9c8096080016125370880a0080d9f1001608802a08016e117c364800c08777430000548006080006d52f17080445182280018748bf8001c030660004808145430010b08024080a351006d08800e0801ec50052ac8030080061f01561c802a0817d470000b8801008007eb0f8418808c2c5c00008e11fdb4003e080d3970018f88066080361107e38c801c0800c2f5bc434802a080d9a5004110806c0814bb7000a98804803a488007202df0c006608001250412f884ce0800599050064821e27cf2000123b0164003408016f71af184806208000c708003d70831d1001c08004e100c6d880062bdab4008c19b8fc000a0804a8f0040e0801808001bb01677080320800a9f11bef480700800dcd0c885c803c08002dd06f57c800e0800c5b36eb78803c,
  0x11b5d400ee01aa3000c80801a7b0061c08024080306704fcd8802e08016eb0026ac801e0800ce515f720800ca564f80014030460001c08003b309df08801e91b66c00081b7b2c000606ecf0001c08074410003a880200800a8100df8880287a8ff8000608020770046148014080033b01d36c80be1b37f80066080062b00dbfc8008080163d01057c801e08006650f668080be08027ef001f2c800e67b96807200833ffb000058818a080bacb0056dc806017d7bc002c0c163400ee08015d703f66080f2078f34005a0686d8002e0333cc001a06a048001c0296400002163bac0024060f7c0064345bac001202a07800064c01f4004e0802cef0337e08044082cc0b00098880f401be1000620800c0700c26c804c04283400ce72ff68001008059ed00bb08800c0803cdd01b0c0803e3aaa4c006a08000bf080011b1ed11100a2,
  0x23d7ec0042166518008c0800e87091c0080040805c1d0006d8809827fc38028e0805003000efc807c2883fc000809971a1000014859a0800a218bc390803608005a703676c80640808ad700141c804808000f130c6cc8030036cfc002008001390ac88c80720da4e8001c3b22f000120d20b4002a3d1988002acec16c001808002598780c48006083d409000588803601c9ec001e080cef50015c080721fd8d4000c20526c0008d2d70c002808052190024b48012080000d080009513fec10054c8ffe8001408002090c30d08060afb3b00076a2d464015e08013ff0e4f888054c55a20022c9038b8005a08043a9000b34802a841980000c0820123000198805a1553f400a80805f5d00632480de092f58049a04892c002808001d311c8bc8044083dafb00059c806608e4f3d000050801207bb3c0006053e60002e08000a301e21c808c,
  0x86334300002c81780a2952300000c80a205caa8012619c3d402541036b4022603f9a8004414d440000a18399c00b67c7a400094a6f278000e08005e70ce9ec80b2080011b0165a8802c1462400004812988003208e5c7b00001c805208019a9003cf082420802c390167e4800a0804eb5000c48801e04bbc4000e0800fa70ce9c0803c12ef1800d014f02800fc03963000260805a7701601c80580800641a175f4803608023b10812888014085781b0001a081aa16d6ec00360800acf46f72081020800647030d5480d61211d00266097818100002c80ae056cc80064080174108e2c0802a0805abb00d7f4809c67749c002a08001f31b0f6080f2bce73c007c0803f590186548018b6a99c0024027aa400140d1924000c084b04900017c80ee080067f00b370803c3c6738002008004ff009cb8804010a958001208006b9012f24803c,
  0xf8724005026da6c006035051c00120817cdd000a708010030e700018026a60003808051250044f080d609a23c005c080bfdd0038fc8180040d24002208004e1006648800604cee4002c3661e4000c08100e1000f4c800aa021f8002c0e36e0005e08277f700009c804808024cd016c8c81b802abe40418784e6c01b871ff14001603166800080800dd34ec8d880105b00380042080124100513c80b008006ad04f484800c2b14c40046081a45900012080260806e7700f3ac80127cb6d00028255ae0002a08000b308001150b250d000c0805a1f0043d4801ec33ca800800801ebb066b4880040802d4300e250820c0801e8f0011d8826e080085d00be8c802608077ad014dd0800408097490002288030080002f1398188020087f60f00003880280c66780014269c30004806c44000240873f2b000118801213c8f400880800d8b008d6c8044,
  0x8042cb00041c80185002540114d56a64001e0800b2376375080040437e8000c0803b2d00d890800247adac003a0801c4b094ea8800201c724001c084b70700021c80e4080fa5b000cfc8032080270000a99ef7c00020801e17004ee8804e080130d0032e48072080332b00d2b8801c081c0790003c0800c0bcce801fa38344c01da39cc800546090a1c000c3a5ac4002e10248000360801ec500948c801e08091f90007c880500871c5900003880183ac148002e08006ad005304801e07cad0002401f42800540800c6d0cd080801430e9f800e40357b000a628818c00180cbde400384183ac0070080f0a900468c8048080037302fc6480ec080020b080025101348d004c1213d4006e08012b30027b880be09a3f6b00000c8126082df8b00012082a803e750023e0800745005c04808a1fa7c000aa023924001608006410303c08006,
  0x8101ed000e1c800e080018d080023309bd51000408053830006d8801e2c6a0c0026080047f0035c0802a0822dcf00011c80b40865ab900021480309af3e400780800bc30eaa4c800c0257540012163258000a08013ed0ae7a480360dcb780056043f9400040a5d140074023e9c0018080051700b1ac820e080044300c030819a080011b044aac84d201dbf800e0083fa8004001ca58002008000fb042f3880120c19c4000a080002f6e5f80805a08001c900f09c8044080258d00a3ac801c3ee53c00060816b4900060080120800971dc584c8042080025f475de88038075fe8005808044c9017aa8800608019810352448032519ad8000a08014bd0b4da4800e265738005a0acb4400f00533d40034080033d3b7b4c84a401e1ec03a801a91c000224b8000028080018d08001f705a0f10014196a1800121d161c000c46c6ac000c384fac0048,
  0x1a7cc00060adfa0006c147978002a0f6a5c00360426d8000e08094e700dfdc802a080014b2f30a880ba2109bc00d60525480062080071f002c3c835e019e1803ec0840e130003e0801608009590472d4805c4e95a4003c1cbcd4000c074c3c004cc56a8400a80e9a6c000e08049ab002018801237783c003c080003b0800043382e45001c24459c001a0801c8d0067a08004080169301843880a208003a95e91c4801206e2b0000c0803db503a6388014080472f0230f0800a080023b080035f0084e5007208009f7002bc8804a02e53401da021dd000f60435ec00e8c5d74400da3d7f00004c0801cf91bff488018082963300079880a46edfd00010045a5000c2080031305515c806008150c1001e348226d5e04002be1bf15c000e361ad800280662b8009203d9640022024b10008a08043bd029c4c8138,
  0x11d12c0002080025112d930800a150ef4006c025cec001233b9a0005008007ed0046c080180800fd3066af0802a0361cc002e6e352000121e92ac004a08029e3044828800a3d00d4008c722014006608016ed00cc50808a0f3b6c031c019fec003808061c900fc148006bc180800543ba8c0028829add0020e020a0c000e080033b00726880124953f40016080232901d77880145d4b800042180000d43177c802213de3800120800e2f0170ac802a12f6c0005a080c5fb000ef4802a1df7a800380fcaa8003a08847c007a080033700bc20801e01fd9c006c08007f700290c808409379c001608017d5117c7885642cded000b0080ace1000d9081423807fc0026bf29a000540281a800840da35000460803be100f3e48024080edf70007448002031d380030a41c580166,
  0x8010c1007044803608000b5070110801a08001bb4b07e4801cd0788c00020733c00066082a84059808008ef00348c81980800335052af48038080bee70002b4801008005510062c480060809373000618801408040a30028f08082080040900ff3c8050080076d00f42480540456c4004e2f12d800302d77380064080608501f2c080020800d0f0017448070142cbc00ce08007cf122b408036061b4400884d90f4001208000830593a080200800f3100e7e080280804729001ef08014028028000a080043f00954c806c03e46c0014516b240066052a080058ace67801e601e80401762abf600034080011900f3488014a573f0000a0825b9b0008348068ab9a34007e19249001cc025b48023a081dc0b0001a480d20800c2f2aa800801408033f1005168801c080a2310013208006158bec0006080275f0b074880ae02535c005008002f5c49db4804c,
  0x94d8c500000c81500807019008c34801a0800049074ea0c5f8326c10000c0854a61000168800e9e78440024081ce190016e480040266f4004408002f9074aec8006080100f5827d88018a10078003c0414d000460800f31001fbc800c1a712c008608003e5ae0280801e244e5c003608003f5630188804608079670070d480020bb4a8000a080023b069b94802c157bdc006664d2f0000a080a0f100191480c2028228000a0805d5502ce7480740d5c1400aca7d6fc00024724e00184c3bb6801c20800c110158dc8116080164f00cb98808a0c5539500000484fc080122b001c2c800608064c10002d080260809c49001c54801805fc0c00ac08004491bf75c80180227dc000e0871bed0000b0801c01a29800aa080032b004c7c8016086ef8d00010880a202ba9400180801073049a6480200800611d640d4800c08227a7000f5c802880d3fc00ce086ec270000408052,
  0x8002390521a0800210dc3c002e066a8000620ddbf4002e0801a2f0274e08030bc490000069248040042302310008c080007102747880f4080018d08001a500b011016202d48c01700800151019ce481720c3ca8007808007610800805002aa9008a0800cc70052d48032080cb5300328083d08a5a60002c080ece7000158804c080007f2f51d0802608004a31f1f9c80240803b21000f34800a057fd80024080005908001cd046b0100264158940012b9b310009608000e51d9e6c8052086d4990000c08008090cfcd000050802808002a52d32a080022a4924006a71d37800aa080a9d90050ec815a086e80007e05c18400860665d8000608daa410000148076075480000e08146150013fc80341519ec000e052be000040800097212ad880aa51f3340028080061fcb4e1c80240800d2d30851480845d5c64007802475c002c0801bf7002bdc801202930800e2,
  0x8029a7049fc88402080011b04ac04800e0818d8b0008f88030081541f0004a8804e0801ef702f33c800c07792c0060080aef500ce0c801008012290fd79480380598e400480800b3f0014e4801051d20c005615c5c800460ef10c00300d826400801f192c001208020ff00b09882801e93d801620ab786700000c8008132e8c004608006110038b88032080098f202cf48030081d71f0006948022080082900e4f08042ad0dfc002c69835c003002e3c40084080033b02c1d4808408e0c4001801b5d4000a08020e3021a80800e080276b0ba17c83ca0800617006a5080920800871010c04819c080025108008f5008215010e0805afb02122881040707b0010e182be4004808008db002294801c0ff1a4006c05013c000e0c4228001e119c5400ac06b5740042ac5120002a72d074002010685c001c11406c0050090757300001c800a,
  0x8009c700c3548078088be4f00009c801a54ff280046087046b000144802c080422f0005a481380811659000f2c842c35e664004e444ee000340800ae703fbb88024080c59b000570804890c36000300cb7c0003e08175f300062c803608420f70000b8809a0805107000bac80181137fc00123cb4f00054080024b08003d100eb69001e080019100d17c806808008f5002674801e08714c50001a083240808ad70036f880882b828800020800a750022c4824c0801afb0048dc8016080fe8f0003c080120801bbf042abc805437c8540020303344001c08016a901e51c801408059e301db24809c0801df510805c809c93350c016208005fb080067f003321006408000ad080033d034f69025208004eb7cb0e4802a08017230c9d20803008000fb23f70080aa08001f30863a4801c814764003208000d3037190803c0801997002af880340806e77001b90801208000c105768480300801505025b9c8038730dbc0082080025938e2d8804a080616f0073cc811e,
  0x800751023f348044038824006407847400308d3c24003e08001b1083f90803a3a05e4003c02ee24034424f50c00100807087008a84800808008e900958c80100826c29000bdc802c0802fdd00086c80540802821022db4801c080442300989480c60db408000e0801855007cb4801001c0ec007eb7465000a408021fb00b2b880e208059b3009e6484c4080240b045b44809a080089b02b7b88042080152920115c800e150b98005e11a4d400306a59b4000e86c5f00114042338008408002f900a34080e83eead0007e08004d5521dcc8044b8276c00047fdebc003808003df059764800a04f860002c08014a10044f8803c0b3690004e08026dd0e0a4c80300b82b7f00000480b4320ac4000408025d9001d6480e602be980034080c4f7000570802408001b705a078807a7c713400e414ba5401305b44fc003208003b914dfb880ee,
  0x1de3f00174b38558025608000536a356c8018433bb401dc080080f4211248006085407d000058813c080277306b85080087e7c60008e080045d01da9c8050080683900049c803408034570006fc80060ec3d0021e0addf400180800347005e84803a0800f17003510803008000d308003970116710018147240001a080170f21db44807c1c3c1400ae0802335002e088018263a78001ac6d85c00240802a5f0042748040080c1490032f4813a0800469c9b1288094081e5750000f0800cbe0818006c080098500438080c208a642100005c83b408218b7000134801c080090505a21c807a063f68000a01afac000c08d3bc700002480060800e7d00d6b0801201dcc400c0080fa51001a048048080243d0135848002080033ddd88e8806063eea8002861f0f800f80800551004e58827c0800b9308c600829e0a1724001402c474000408001fd00870c80600881cf5000114805408063e90088148018,
  0x127508004e0a18dc004c0830c110001148050075b9c000c080014b08001b111713d00360800595004ae08004084e607000108801a0252ac00040806f3d00588c80420802db3021588818e08001cf0511b481b0100004308000970824d5001847aa3c002e08000b50800199044cd1006e4bfafc0054080073700c2d4805208008bd4fd058801808183f500019881a008125b9001748801c08034d30009c0828e08010af006a8c823c08178ed00040c80060800b230362e08066081ea430000ec8010096898900000c80060748980042080002b72d314808c04c1e40058080011925e03c801e080008b01d3a080500800f53004a8081ce0a4e8400c621e9a800849781f00004020478003608000a702910c8014a0660c0034420dec001808054d10155ac803807a38c00180800a93001ad48022064b48002ca593a001840eb1b8001208001cd00e55c8020153484000a08006f7005be0806e29b9f4008a,
  0x80312100f37880ba08070a50063cc81be080083f05d1a881fc04adf00026080074b0051f480c6076dc80178080611b00262883c80801ca51a32e8807605eb3c001e08087dd001590805a02169c00146910cc001e080458f0165588048080074fcc5188800c0800a8b2347308030023270000c079f480004080712100147080060d595400120800db703ba00808c06d4380010524b68005c08000bf016a308046080221b00a17c80da24e330000a0804b1f001cec804201d5f8003c01efc003660801bc500879c802469eb140020080016108001f701bdcd004e08000b30800137027791009008001cf0d5950803004823000820803d190035f480243b9e8c04f82731d400020a3a5170000108060080e54b00509080181f11e0001008000a7642900801e4de05c00502391c4001608000f1080018d091579006e080050b1b8974803408001b7d3bb4c800210000290c0a90801e8faf1c001e,
  0x8003b9004134804e1e6bd0000c88cff80008080023b0800593012c29052c08000d3014610803808003f1280b4080280801d21000e108002021c5c00dc08016190c06e48032080062b0045708030081fe590007308258557bc000a84f3af0001e2a43fc000c8d03c400300c354f3000004800615fd7000400803fe9009210807e0804159003dd480061cb1c8001e08450910001a4808408331e5000354806c08371f500012c800e09cf30d000010800a1f5e1c000613605000180801a7b18be20803c021858059c0801393108bf0801e08015c1001784802208002390aeed080320800a7f19f9e48036080250104a020819008015c5019b00800c080062307f87880cc0800e27010410800e0be7949000004806029aae4004e31674800340805fe3009c308030679110003e0803fcd01f3cc8036224f1800400809ba7006a388014152780004e1caaac005e08016eb024ca8803608000e5080029502d06d0072,
  0x90444003e04d4a000c608015c5000fbc854c08025970052c4811405b81c00100808663001554803608002e30fc2e8807216e3fc004a08001f7047f30812008017f30023f0801608307d500015c804208009d9b95fe080240fa8180012080003d06144c80ba025c80003216996c002208000590749888006b4d3d40066462300005408006a10566b88038080c3d1001fb880040800b894f2f60806e08037c9004fb4805e247f38000c104af0005a080042d016fbc800c7c1b5c00023cd960001c089538008075398801660bec5c01880212b4029e0801f91001d10800808163d9000b00801671820c00080803c0d005f2c807c5b28ac006e0802a730067d080a8084ce2f00032080160807e35004044803c029fac0020080917b0005bc805e0804e0b015000803c0547c8000208033a306782c802208002ab0800397018b4100ba080065537f08c800c0800bcb0113f480b4,
  0xd2350c00220804639001d28806804e028003c817670004808001b708001c101a36101260956b8d00003480a0080148d00114c808008458c0094080177b0052bc82dc5fee5400080208b40034096f54000621fa50000e088b1ad000034807e08bd391000098801808004c70036b883b4297700015c0acf1800040207c000128ba9340048121a040024080321700aa4c800c13ac04003c080002f080017b30116501d6080028301bff880a2bfe55c031608018e5003be880080806f8300089880280804dcf0029b880500277b800160808a190009e4803e4ad730004e080036d00ac04802e080f3670047e88072080033d0236dc8098080042d03b6fc803a145b30001e05d2ac0002912590003c083807b0006e8804608038a70028bc804208000b3080035b0a9d5900c608194bd0005ac801a458e28009c0807b710082f0802203be2c000e0865453000250803408010bb00c0a88066,
  0xb5128000c06fbd000080807ba90032e080340800de501e258801808238a90006a8812c6cf6f000ea2a6edc02fc08079cf001024801c08279f10000b4805003271c000c080124701bbbc803011065c00820802443020df0809e08005cf2bd27c80420800a390557f080120800481058f4c80d8083b7c004008015b500636c80bc088f79d000104809608ca2cd000028833c169be0000a13830c0072080118d101838800c137f700018080119b3f25e08056080c17b000cdc80100810b250001a4803c11d74400fe0801bd70015a080880379b00018492f600086082c7c00460a6c3800cc13b15000e414d318002c081e0d3000710803c0802f83008e1881d4271bb001a208053ab0004ec819808007f703246c80c208000950811a88118144798008008002f501b9b8807c080ac4f004ad0801ac09964001e080003b042fe080580bd990004808390050005a08032,
  0x6aab60003408d3780050023ee8003c08003b9078260802e0827d2d00012c80b4080425b00936c80b40801e490032dc8126080cb170001f880264d55740030038644000c41e6540042080279b0007a080160822acf000dd4808a080112d007860807a080020b25123c80fc0801511232c0c83481a1d940312080064d069c4080040801b23000b58804201a64c0018158b5c004808012790edb64803c08003ad080055100759d001209febf5000018800c1275c00038080181d00b630803021997000f61c12ac00240bbd3c00664c32100034080856d00451880120803b9f0003e4801eb14e1800247cbae0002a0801093001644800c08005ab007764801ea5f5b8000837c238009408222a3000a80800608447f100008480364eb5c80024080017f0b214080ec08017a50101a8808430932000ac3bc8f8010a0800c6d01cd5480220800d7900cff080241717680030,
  0x8027ef02502880360803ae5000bbc8064c2ab4c0002050bd000184aa2c0004608032cf05abac8014b077ac001008e37c500002480620801ba7024d48807804c078004c02a960006008020a10082e0803208016f92583f48004080152b36e58c80500cfebc00f408003d1017604803e044810018008000530800167050f3100ac0800529007d28800c0800047080006b0fa201001a084881b00010c8010080888500084c808c05577400a8024e2400a8085565b0000dc80be080109104ea98800e71c9cc00be15b2e000180205b0007403125800b205a1440048b2f92c000e08000952147088028080680300715880560804c79001cb4809408002e701e81c80920bb73000848eb2c8020208214a90005c483ce271798007e40aaac007202def80016355b24003c0808c7b0004ec803008000d37910dc80361e0738005a562c5c00140847d4f0002b4801e,
  0x809805001980802c080188f1e7888806608003b3006164803c0811b0d00010c800608002e701f2e8800c0800175370ac0800a5abbd40008080337301e62c80de2f6320000c080013907d8a8804c02b6b000660805f7701602c803c0800d690881dc804208000a705af4881402129f804b4080007102a48080060811a3d001e5480200800a6f019dfc80a00804a5d00218482120343f0010208002410303ec801e149ff00016083b68f0000b48026028fa800460802b3d000da4804ac67c48004c084d4dd000060801a8c25d40010081cbdf000564806607a04000501a12e0000601cd8400e8947fdc004e087b815000138800c0800065080069d038131002a221de40032080292105af98801001fde8009832b2980078080016701e848827a08cb74005a04e5100024080244d066dc88086037f1c0010c5655c028a2f9e28033408001eb094980818646521c0026,
  0x2c19c000e3b0bc0002a14bd3c002e08007c9002a308252080014b08001b71920550024080187d0225248020082f28100004c80ee173568009e01e3c400ba70ab1800f4ada0f0027c1e9e280044d98f10001c080715101b4688066080063d3a6e6c80020800f5b0041a88028080e447005e98800e080281305c2cc807eaac980005a0f181400040800e7d00c48c81c40800b8d00490c8216470c5000240bc318001e080836f002cec806608dce59000040800608326cf00014c80060804cf100de9880400800c73001668802a085d8f50000b480363e47c8009208005090068ec808e111be80030d92fd8011a08007db068b7480c6081edf900034882589a2b58015c01c32000060800f4f4929cc806e08055b10003b880283492d8000e0a9c840048080e4c700143c802a08881dd000038810608001c901178480fe02a3e001a4b21b4801b40c0b100018,
  0x2391cc005008490cd0000a48004080013d011e74812804cb34013608005115a9be8809208021f10021ac80c00800239080028300805502fe03d8180056b34dfc00060800aab01f9a0804008002bd0059a0801a082e41700006480ac8b4ff4004e648d6800440800e8f007870802e94aacc0050080ce7d00187c80c633d598024c06c6b00070086ed23000150801e080215f0564e4802408006fd111c6c807e08058bd008a90800604dcc4008c05099c01c2082625d000fc880b81aef0800060800815005ab480360800481237a2080683c37900052a8fda40020098174007608001b7100e0082dc0810b830004988006a094640018939dbc000c080a35500135c801a0800edb018ec0800408003d705cce880a42bee500090084af7b00011080240801247017d88800408002f500e700801408000c5100e08804e08000470b31148004229e8400e049e76400cc1046bc0100,
  0xad08c0088086a9ab00003c802c080010708001c91af7dd005808007c9c339cc8032080187d0024588148080cf7d004308807208055670030cc80360a8198000e080050900a7fc802463d984002e080dcbd000b58804a080735700ae7c80780805c2f00eb7c809609e50d1000008803432d6600020080a1ab001060806a08003e5263b5c805601f960008a15a8d400848993d40024081394f0005b4803008004bd004534808404450c000408035b70008048032090e263000038803a080026501905c802014ed74000603b5d80090029eb8001c08140d1001f508008080049d0049c08198081047b004b1082ee0803e6301e634804c08007732a4cbc803608ab011000030805a0c97740036080e159001e3080aa080003d42e81c8046127350007a0804d29000ee4812a019ea801c23b360400d8bd741c009235aa300024a4b9d8004e0800be9001dfc803408004c704778480140ef7040040,
  0x8002f50800517007ef1001a0808f40040080025700c45c80ea04d2c8008608005db27cfac80668533d0001808015d7000ee080b808000b501e9f080980800925d33940878012f8c0001003a020006c2c51e8002c08001a50190108012080234504739c801c06a0ec002408001910092ac803067cd4c005a080eb31001578809c080013704f6808036080011501a934801a7fc3a000460844fdd0003b4807a0805215000320802a212edc000a08426610002288048080028101fc68801a348424006426ea1c00020800c7704b8c8800cb7bd100042081772b000a6480fa9aff38005c080051b0066208016080033bac44fc8026080018dbce34880dc02ef5002f408044bd0017b88264080018d9da940816808005150800649005eb10020072a900012080794b0004c480302c760400360f11c0002a08002390571648042080077300e128803c08018eb135790803408003130ce2c8804e04392c002c,
  0x15fae4002a08002dd007810803c036c98004008000bf5043d880f00801073055e488036039da4003c72d68c004808098bf007b2480080e786c002a0809cc1000b6080580813b29000390801a4a40ec006a0805fd500c7c88014d56f40000408000c503dae880200813c0d0000c8806c7e53e000160e667c007a6ee3000048080022d056a108006080051b026f84800a080025700f2d080e00889545000070824a624bac01e256549805340800755279df0802201e41400721612f800482dcee8000e01a51c000a0800985052098803e13b26c000c31787c000a08012470b454080840824580014240af00018080042d028520800405d4c8001208003d101af7c800208004ff037b1080121e1324001c0a52ac00502d3acc00040806283000c3c8066080058f01a52080060809023001734802a0801bd9013c80802a080562f000a74801e,
  0x18bd2000784c13f0001608324a900006c8042080035f04a94082960801e0b0095ec8004885f3c007228ea98000e6dce7400a0080148d02daa481680803ebf02a0fc84800800ddb001ee480360800f47028e9080aa2a709400104c5564006015cda4001e08000ef0f50a0802008015b5011e60802a080f97100019c8010080539f01d4fc802c08081c70009bc80540800611003004801e0800b650367708034080076d0061f880f0080004908000c7a475b9001e055c4400441ac6a4000a1b321000209247d00018078da000183194f000420822555000afc8126080010f012760801808099f1006a70801604fc740008080018d08001af09fb55003a080033d08005ad007441009e0e85ac002408000bf050ffc8006173090000a08b07400aa08021b5001a68800c032b10009c08036ad0125d88034268770013e0829a290002dc80480802531019974865c080c4f7001dcc801e0539500036,
  0x8008532e3b84802003ed64002208007bb06f76880600802d7100e8f8800c0804bb30254d0801a3a6c1c000608ee35500001080820d2aa400300802c390032ac803c0800eef0016ec80320aa7b0004c080013d1a9298800c080032b09f240806c09a8d6f000018807a08096ef001d2480de03cc88002a023abc00b2025680001eb0451c00020fc5c00010c568e0003c0622c8001e080005915668480a208006bb0193c880240800e4b3f80a08054080224f00130880ba0b05d40038080094f054644807c333d8c003608001b7018b1080c663c75c0120080bb6100228c8504080087100de0c8116080005308000c552ea91006c0cff68002e077034000608154d30022b080542e3758002408000b5095c4080320800977041b048036092d11d000010804c6f4c080044317f50001e082946b0009a480420800d8b10e9d0801c0806b3900ae78804408021fb013f10806c3596f8000c,
  0x801bc500fb80811a21523c001c165a8c064a0ea6800244080116919ec48805c080ae71009c40800a08711b30000b480aa0800b89006478800c0804c0d02264080280802e3f001650803c08aea9f000018807e0808c81000cb4803221069800220800fa30907ec8050052ed4000c081d52700019c80042093dc001ebb7928000c0800013080030549f5c1008c080092f10538880160801b6b000b64806206231800460800ed5001c5c8026966460002a0802bf3004b6480161a7c60001e0805e4902bbb48026081b29f000a7880b840baf800060800edb14265c80260804459010850800c9b1ec80048032a68000a094fec00843ddfdc007e08005274344f081ca08002ab0c81bc800408306a900015c80260802e97002cd880a020cbc8001808d21b700004880260784fc00e205ac48024e08223cd0002ec80ba240ae804c202d394008808001eb076a04801a1260700022,
  0xbfebc00620801cf3006310822e789b7400ac2b578c00f0020bd4001e01fe00005c0801ebb0c1438801e098893300001c800c080468d02b63c80281b947400240317f4000e125a400184080007fdbaea880260307b40004080348b02577c808a7d7c90001408e172d000058802a302aa4004e020c68010c0800dab0268e0813e080007115042c803e08021e5000cf881380800eb1004928835208000533bf1fc800202b970004011aab00024081159d0001388050080ad81004048803a3551dc02120802d4300bb9081606122d000300809a61006ed0804807b420001408026cb0101c88006153a24001863e1d400125d7748000a0801a2300195c802008009d9003ea480229df2c000b606f20c00360801231209bb8807c0800503037950800c06cf48003c01ffe0007a1d438c007008007b50155dc801408021730006dc8072,
  0x280000308000a3cd33390024135600002c324c880072081a23d000c5c80361f91c8001208092bf0096dc805226727002645af8b8040e05f5ec00fc080201d000f0c804a080040900722080180a0630002e081912d000b1c80186a35cc0044080478700f80c802a080fc43000538807804388800781da6b80010080183b011838801ecee734001a0865c4100003880b808000970800241024c19002008005cf0800757003e0900120811da100011c801e08030c7003e68817e0800119080061101e655004a10b208017208001df03f42c800862818c002408006f1005f0c80060800971129b908024022cb8004803e90801f61a853c002c21f7540096080c00500203880162e87a400a2c444780156187d34017608006f700cb6080c408000adb72688806e317b0c00e2659988007a08087770068cc80300802c5700100480520800ddb001ec0808a202a4c00020801c8b00cc58800a,
  0x8001cd03d1a0806015696000262ab6440028059124003c08057a900f51c8060080199700162c8014789fd4004208008ad0025a0801008063c1000b408080ab2bc0000a080a76b001d34800201af68003a1474740096080683b0061c8803c3e0cd0000608002f9004e9c80120800c2501a1608002494bcc000a0ea0a8001e08013ed0e889c803008c10d3000024802a0800515303048803008006df5094d880060326940018080f60700525c802a4be59800300809e81005b08820a6c0ce402e841d33c03fc080276d010fec80208cab2c005a2c1938000c080037752f8e08060085be610001a08060acd0e0002e1d2e3c00080d679c002407e4fc00cc0800455006d7c802e431388008a080078d1b46a48056081db6f00008880360821019000fc4803a0800e75065ce88068080047f014ab8801899f9e8004208eb6ed00004480180804705006704802e,
  0x80009d019180803c080345703ff2880880800455075798805c0850c0007c085b021000048802660a5d4002a465748001829dbf800a20801a030204f481ba081d7650009c0810e080184900257484400800223a18484829e08003e502ed88802608096e50036dc8016082f623000690802c08b1343000068800a080529700143480ec3e9a7c0040080049d012f54801a088df1100002880540800907004630801e08038cf0019c4800a500580001a0800185080034702905500040960c6d000024801a080009d0194b0800408000a708000fb01cb790026294434002a48b5a80022081fbaf00114c80b008223f900032c801c4cf59c0006495d8000c00810817001e00802091ad400016330ce40050080035f24c56c836c08caf81000014808a080048105508884ec0800e2103547080340804a8f0252d8801e08000a708004cf04e3cd004411cee400360801b55004c88801e0801b73020f24808e516540002c08122b3000158802408000e30508a08040,
  0x8027550a6c088050081d53900168885740639c000ae080107b00243c80120f0fc000241f6f98002a07ed7400a808004a90629f4801a271420012c2db31800547845e0000a0884a0900005480020902f8b000028804e0d9a5c005e0b3f7000380800dc703c4c0805a0ec21c00640e9a54000c08002333ca80c802a08022670014e880140632f00042086b6b70000c48034035f34000e08e118009c08008f5003e308004668ef800da080811900401c80060815d45001088810625623c0144543eac003009ee65d00000c836c080032b557eec832008df5ad00004c801e08002c500dc60800c346fe8001c080006b0283508048154c8000360a19ca900000c80440fd324000a1a4a98000208020a1097c9c80ae08256310000b8804c080078d003a808012080ac8b00207c80209cbf5c00220800757001ff880061b1bfc000e0832a310000d08018,
  0x807633011b00854408016150019c8800e080da230004cc80040e055c00540802ccf000e1c801a0a0b7fb00000880403ee638000c081a95d0001208054084594f0002b88038080114704f65880b40b7620002852cb9000ba08000c10390e4800c4d964c00620803f5900154080043dc7b80012184b0c0056080305501610880240800b5d069f20805e0801813000a5c806008030c7004fbc8038080013d080032905026d009007e1ac034208001a50cdc908394080124741425880380800f591b4dd8800a08006d90584948048297b9400020287b0005408003591e82488016084748b0000b480d4080340f03a85c800a5412c0005a490614005613dc20005e08046390036cc8012025800003008000353bffa08020a20760001e0805455003df480e8c254dc001e0801763158b9880aa01e07c000a03f8700002034e34003c158dec00360851079000038808e09ab3c0072,
  0x2014f00060083157d00097081c2041efc007e22f7f000c40800b47001c98800c08000adb58030805c1ed20800e408006d3002890801c08001f302bcc8805003441800160800c07aa0ed4803e0802add000e9080580634e0002402a4380024080138b1385708042080000d080008327f89500180800a990018cc80420801565001ab8800c29c280008406dea8012808002a10084f8852c08025310371708030152670007804ea8000060805747000b948036080153d1f9a88803208007e101355c8030080247d0f2c9c8022080100f001b0080360801b0505a414808405f85c000c1d100c0026080327b0007a881a2284034003c092e64500000c800c18b7e4003e08813af00008880a01856b8001e08019490179ac8030080009d18cb1c80440898843000044801873f0fc0012096460000c03ac58000a19617c001215e370005c03659800ba07c79c0252,
  0x85bf51000258809e0754ac00780611e400d6024a200272080153700ce9c803c08004d50108dc83600800d810015c4800c0801849001d3c80043bbdf400180298d400060808b910044b880180804eaf0050b8807e080001f08000950e724d030c080cee7000e0480060d03380026080055d022f94801c08bb5d300003c808c40fbdc0028086b08900003c80082bee6c0052027588000e0818c070001fc805ec87ae0009875887000820800a1f01d39480120800b5d002b0883120800b1564c7f480502ded34006a1ef2d0005a08005f3030d2c801839755400fe6c67f000ca01fd4c0032082451b0007a8803c27cc2000300800655548d40800408000bf0414188002080049d00448c801808009050028ac803607d4b8005ad2722c000c0d6ff4011408001850143fc83600801459000e1480dc1f6464001a16343800520ac3bb700000c80247429ec000e,
  0xf5dbc002a0805f650014f080780801231034a80801e081ce0500035c802808087a1003f0c802c05ab7400cc0803853016f648046080028d14b1e8805608011d7001174809a080050b008208802c08524000d80d5b3001ae0ceb8c04322e40d000ce62ed6c000c08001b1080024b0322e5001808023c9000f4c800ad9768800080805623008cd8801e5b1794001608044fb00552080120801c3d030b1c805a080015b0102a88242798c04004008001190113f480180819b97000f24801881abcc00a208008e902cca080c8080cdc1000830801e081df81000094807c080017b026f94835608019810150d080240800f671ff1d8805a2b6d140048049e1c00360262a801da17047c00902e2cc4008808245ff00060c8054759a5c000c081c5dd000a2c801a08005d5009e20803a08011050539c4801e080032b0164d08024041508001e13b66c008608001b705a220802e080260f002f048006,
  0x6799780010083243b000048802c0806217004730801e01cdbc000c0802737009fc4801e08a8e0005a080d5c700033480220800bcf005b0880c2174eec007207fcc0056220f63400c8cbdcd4002a13bab8007608000d3011cc4800e0804e79004af0808a02e79c0088080326f006954801408006f70cc83c802e080018d13bfd8807402f080000c0815749001eb8803a08057c5000ec480445b9cdc004008006410043748042393228003c4a16300060bdb9d0001a0aae9c005e0801ec51860c08008088b5e3000110805a07cce400522318580006081228d00300c8026171680000c0801bbf0863a880d608002230bc9c480d21cc51802a6081801100011482280cc1a403300d12a40032025c8800043fbbb000302159700032080202d016394801e08012bf11a9d08010080046331ff50801a01cc7c003c080155f00110c8090,
  0x2e66b0002a080b9ad004ee4800ed431a000160319d4003008da440018087a9c900006c801a0415d0002247d6e400020533d8003613b3ec002e080069d008a60807801ca100042074004002c07e2740022089f3d3000030800c080067f0c67c880122eb03c0054085c50f00006c802a0d04b80012753d8c00300807d53013e8480180801a2f007794801a080ddab002030800408013370370088060a16c88003c08001e768ac90801808000710960c08044094588005a32890400820807897000480800608bb9c005a08119a5000e408054080b3e10013688740461ff800160805047002cc4803c0fdee40018095c439000024804e08000473ef778812c0800e5900987080300801e0b0087f08002080077901aaac80341b0ce40024041604001835c28c00361e462000b0084ea2d000040803c099f68004c2110b00044,
  0x39e904005a0801df501e3608086086078b00028480043b9c94002a02df48005008001f304c628800467f9b0005008000b5080067f01e0d100220806f8f000ef480300805cd7000dd4808a080a53b003d98802a0402cc002605c7c8000c085800d000140808e0800f4d0013448042ae13e0007e9b7d4402720801d4b0643c083d6080013308002f900d59d002a080657d009840800e0800e3b0040dc802a209950000a08037490031ec800251b1080010080211302605880ce160f4c001041feec00023fba28002e0800665002304803608020e30145b080620661340004080033b0789fc804203b4c0000202c2b400607bdd5c001608000ef08001cf04245100200805c6f001030803408009230019f88026080040f028b94804648b9700044080078b12216881da080005932d184815c03b1c4049e08004ff01166081f2344ffc008e0800a31019920803c38ca7800540b79000018,
  0x80044502561c8010082ed270001a4802017b25c00ca01d430004a08006a1025a8c80540c37cc003006d09c00f401b78c000e08011ab003ef0816e02e26401d408005bf01526c802e03dd700024080380505a1f880180952c8001408007bb003f1080460392040042080141b1854008054027dc8000c125ac0008c01a97802e2072fd402ee050c68009a1dfb5c00141c8494002e080582d020bb0800c080c289003b8880489d28b8003008003b95b8c18806605b974007408003a900499c80460800655009648801e0c4b540086088f443000040805801aa90001e08032f3001cd4800e029638000a11c33400620812c010015a0802e4ff32c001ea3f608002c0e2850024c17a27802dc02c120042c0800167036128801e0811a1f0001548046922200000c085f3710000a8801e019f44000c,
  0x805abb002f94807a0b7b00000a0c2bd40066080067f10ff20801e0800c7306f1d4801408ed6c001c0800655009ad4806c0800107279ffc80120826de90003188024080b5fd0006c0808008021b5017bc0804c024858002a083f49300003c800c0803347020f648026080022d1dad3080547684d80102082996f000bfc819206e020021008000b3080065b01580100ac08009fd007cf8804208004eb051d74801e883c68002c080f04f000250806a01ad2400081ce9d4006a08028ed0354188024298650002a080580f00938480121f5f18001e88575c000e04ae4000600442000184aa34d80150080db3b0023b88038080017b07be088004084e19d000060807208005cb06f24c804a2275a800dc080052900b370805a1625940044144f4c004015051c0050878c9c00060807fb5017bd88058080031ddc83a880aa080fc6500014c81900805bb1000684835408000c1312edc802c,
  0x800907008b50803008001cd0cdf5082f6075efc0156081ef3d000a28802208001b1ba2eec803254fe500012080153d0aaa4c804608037f100c3c0802403d7880018080103d210558803001b288000208002d719bcdc803ccec1d4006a731e0800725909dc00740801b47001c2480ae087850043005133000380800be90037a0806408007e10136c8804ea79364000604b27000603f66f0006209214c003408000b5080010f03465d005a08080cb009150802608c3b2100002c817e127a2801b2b6f6cc00ea086ec4d0000d0811408019cf092b48801e08002b352c714803a01abc800240800d1f070410807e0800c83001d1c807208083690006f08036080a6f7000abc8096080056537e168801a4bf02c0040028b24001437ebbc00100a970f500000c8024080b04100915c8218094622d00001482e208000df08001010151c1008407ee7801f60800313012c548002080139305bf28806a,
  0x643340034080055d14c34c815e080040f2ca46081720808eff00131480200817e250000a48058599c34006e0921b0d00001080c4478ff8003e3c1d74029209a0fa500001880500800067080009519fa390214080036d46dac082240802d61000788800c0f28a000180818f00046080fe93002d0c800e0a5038100000880340800751001fe08018080217d000db080320321740046080480b00060080560809319000e24804608018c707af58803008005810068b88050286648001008017e101a59880600800d0f003e5881ca080486d00cc5c80fc08065ff003764818a1138f80024080001308001bb10c20100360343ec001401f984001e0267100078024ec0002207df4c001a0805957001198807e81ffec02100805579000b6c83543a762c000c3e107c000a03af68000c0482400030bbb4e0001a100002fcec6fc8022021cd80012080006b0800511022d95004a08010a500c55080d0,
  0x801c4501ec6081aa08d2b6900002481e60803c43020c40829408006d9029e0880120ed4ec00a808059db029e148002080a64b000a60801c080026b1ccb18804a24f3dc001208d1893000070801201b7c40046884280001881f3f0002602da7c0024080089f01df6c8048081873900044c80160800035073800801a084dc5d00005c803c035d14011a0698200442835cd400a20932dd5000018803c08020ab005160802602950400040a27bc000e080020901c5b080542018080058080004f080015102d079005c0800b8900e1e080522ea8d400a8095d92100000c80380800f59206824801e1c54c0003608024f700773c802e20afd8007a08001cf18f934805a080045d03ad90804815c740000c080ce15000178803c0a40a55000010804e08780470000c480fc24fbd4001808470c00a008005150070a4802c0829a2b00096480347e935400360fb100003808048a10078d08006,
  0x430b0000c080004308000610e5e4900aa025bac02320a22a0037808002330f4fb0816808259ff0009608008115c900084082258000cc21bf0001e0efa04007e84f658000a1dc634009c080df5b0013d480508fd17c002202bba8005c0cd370000c240a8800ee080023b00fa1480a20757680006080001f20967c8002082736b000578803c0201700028080016f5ae4c0800c81e628001a080276b002c2c8036080ed0700029880d82b9ee801ce053f0c02462dacf0002e080501d01c1dc801a0232600024061aa800780800101061238805e486fe4006c4f5d74002003469c000a0801ac901968080440a4578000cdc142000182639b000b8640440006608002bd038b1480bc0803c5b0059fc806c0cae2c021a0800d2100e67080020806cc7001324808e4928d0000c0800599016998806c,
  0x7043800a60921b40038080b40b00217c802e05cee00068080001d089f90803c080877f00083880fa08007b50023c481d408aa73b0000cc802008009497a18ec80420817d71001e288036088484700016480720802cef02a898801608000e302ea7c801e08000d307c740802047e90000240813b6b000ab8805a0814021003784804002490c00bc0801ca3000f8c8096080259d04e8e0803c0800653931138800a104064000e080fc790000e8804041d5b802f00804efb01c8b8830603634c00120897cc9000038800a5fb5e4002608025430e1f28801c207630001a0e692c003602e99000100830f8b00021080180379e0003e1000047642c4c80281c52dc0002085ff630001308016425f4c0042441ba0002024d960002e7b6e94002408010a33045fc802c0800e952bf4d4805208006470102c0801408001750c7bc880360805d6500034c804208007ed010f1880ae4411e4014e,
  0x80103901d89880420ff42c01020c73e0024c3d5798000808044fb002108802a11411c001e0800419013f888070215808005c080065b2b00f080961a8b2c00540ef38c01d21e841800380805a67003ae880ac5aefd0000c7fb55800600808065001428803c0800b23ab3d8080620801085007e1c800c0801ac900786480120810a83005480800c0800d87005ac880f01fb698000c4a7b90001c080004f08004eb07096900129b1d44000c28d19c00500807af900024480902c219c00f604aab000720800b5d0d80bc825208826b70000b8814208000970cf33c80542ca51c001806b1cc007a140f78004034d148001a08090530018ec800aa848f0001e0800011149754804a16bc200010080071f6fd74080300800e9b0332a0800205d7b4004608001390e5470804a528fec009a08003131ad01883180c48d800680801639000d2880a8,
  0x71b4c4006624f060008a080218502b254808a0800acf0038b8805408003ad080043f008eb1000808000df049dc0800a08000e501fb54809e5af050009608008e9007b3480700805345003dd480300475a4003008031ed019a34800e080164f018568806c080244d0217f080840d2db800ca0805197004224801e08184670001f8800602423400780800071080040705c97d00b608b343b000070806c04bc0800dc08007c3bb2ba0811606885403cc08082b100170c8034080d12f000c54802a100001f130620805a080033d17eca4806e0801bd108e2d0800409b538000c0800a3d9cfbd080322083840148080010f051a8c8084082d9af000a148030080a93700888c800608009d9058968801e080004f03c09c802c09d784001804af8c001c08005bf01d5ec80260800db700238080220801b9d0473f48006080033708003c7017af10084519168014c08016450042b080d81c5460000625432c001e32c8b8004c080003531dd00824c,
  0x80c1c300012c805a0f0e10004a04a30c00c608038350008908016080258d0459e4804e080121d070a28800605c9dc000e870d40002e0805b2b00381c80020800e9500d2a0804008ed3ad000060804a25375402260809bb100030084742bbe58018c080001f080009d457b01000608000ef08001af0e3c4d003e08016cf005c98803037b248005ac4fcac00ae09d6ea900000880540808995004b20801808042cb002cf0801c0b2f980014ae8030001808004bd36d5a08058114f3000085f6360002205064c0006080037719e8d0802650dfdc000608000a70180f8811205d0cc023608013c30166a882a6a0e7b401e608000a70bffb082520442c4008208215cb0003d88006dc37ac002a01f8d8001208001910229a4800e0b77b4b0000088028083c373000558801a02152c002a0804a230016d0803c0800f4f00291880224cc3ec00320800a9f0056f0801c6bf6880096,
  0x89485b0000f8806008304430000888178080334100868882122cbab40640080373f001734802a1bbd600012080013d0bbe5480080833ba50006ac801e58aef000240803b1b0041088004031620002a08003f10635c4802020d34c0024075c1400fa0804a6b0156f0800e080bea90003ec8010c93a8c00320800e2f1873d0800ad420a4002003297400400800bb7001e84803c0806d3f0061a4803001bf0c00140c283c002862d6b40042066c78005c0843fe5000410801c0800515d5931880020813b290014b4804e08006b92a76588114081a219000b308006080077304e23c820808002dd1a8d948014080074500940c826e071010055a1ad5bc003c6190840076080661d006a68800202d484000c08d434000a0800d7903fbb88006080130d001194800e0bc2400040baffc0002a08000a703708c805008627a30000648016080326f000660803e093f4c0010,
  0x8007793743b880ce080028d0216ec809608034010164e080fc08007610334e880e408015650195a081ba47910c034a080041944ce58801e08026ef00297480061ec3500034731448002a9bea94001201c710000608007cd00513c800208457ab00046080460801931008b74802c08040a304b944807e080074f01144081a2038a9c001e06d5c0026c0801cb50301e880520ac1ac000c09bf8c500000c800260e5b8006a080048b0106bc8008080183713903c802a7f8f500034080135d0256c88038380d9800c0080e6210001b8818a03fc24039808004e11346a4812a080006b10000ad03db010012084512100030c800c3c1f8c006e0802e85001df8801e07c414003a7d1e28000e08000ef220a2c809c080025902ca74800c1dca8c001608023c90107a0804e080281b07e12c800c45be8c008aabdb18003c32106000300805ed9002d00803e0800eef05ee2c80780e8cdc0006,
  0x44eafc00be080269b0449408002035624003a0800b23014e68813a477e7400345fcafc00240800fd900120c80260802eeb0143d881c808023f3002038801008003370048a88030d679b80078080b179000558800c0800a85d6bb40803208000df0280b4814e0e0dc001c20807e67000b1c807208029e906a45880660801f91024dec8248992134004c08097b100030c801408865190000dc80d0080026b080032900929500660800c9d2a5fd0808c0803bb90019288048081bd01000c28807808003c70d6e28800667bf1400040801f850198cc8044081a59700015480cc0801d7b014a2c801c0941dcd00000c80aa08109930045c8802808005bf005478801e08026c3071e14817c0419cc00520803761000930800e8a2d4c001808000c50548548070128844004a08012b5064990802267e324001208001190aa3e880668f6ae40080080122b00184c811208009851688b880bc0804555036040808215b58c0026090d300004,
  0x8044a10098b88018020958004e0800b570ec5a4803c080032902f5448044d1174c00ac080006152f83c827e0e8bc8009a08078dd00063c80420811ba500306081a008008231dcde080120261dc002e08015b5003c6080a46bd9c800a201c88c01a2080011b00dd1080a8080006708000951b1981004a0405a400580804c1500269481d6045d70000c0808edb0005f880360800ce303f5cc80520e215800147caec0009a07bbf40240080011b02216480980800e9500164c801e08010e712ab20804e08000bf46747c801c080016703d224801e080004f1052d080660801fd300db248032080001f080006538d2e1002a1cfb040084112d8c03960947d80030080006b08000b50359f9000402feb00024080520900043880540804a8700030080363dde1400babbb1e0008a91cdc400381f9a6c000a0c68e800563a42fc0004080153700afd480500346f4001e0805a01018c58801e,
  0x80152b00645080364bc08400260be9e8000a489d14009608006b9343e78806e08017e90523e4800a2880d8001e08000df0305f4801e2e7490003802cbc0007e21d1cc007e08034970167d8801e0772540048039b2400f6080389903e4d0802e08030df00e5bc804a0485e00016080263b005064803e32e288006c0820b4f0000a0809003ab800556080016fb4d23c80d408022db0043c4800c055bac00120800287010cd0801e0b85499000004801c23c1840032080033d0435588052be2da4002405e62c006608036af0023a0802c0800c8903bab880061b79ac002a098ae800a8093876700002880a89a2008002208423f700009c80963c6af8000608003fb02979c802a08d7f110000788012040794001809faa400600801a050645cc8158098b240030494594001278673000a0080556f006e7080067e1a4c0036,
  0x64400001e0a636c00286de6e400f20315b002a00800283078c7080100214b00018080020900cc00800646dd6c0096080eeab000dc8802a09d65c0036be5558004e0800b23052d0480300867f4900003c801e0804ed7014eb08014020198036428de2000ce2c062400600800049099fac806405efec01c40ac7d4000c74c0bc001008254b1000fb48020a20f2c0030146a040054080772d003244800a0801ef70022e080120800a850d266c800c024ef400060800685111f48805c27ade0002a099f7401a208006070039d8800c08038c50004508006080125f201bc480020882e0004e08009ad3abca48022d47c0001aa08064c7001d4c803208006df53eb9880a2587b64008405bd2c01b44a3f9402de08020110035f8805a08006fb0b990c80420800a93004a6080b25ac83400320803f37000838803402b11000f0,
  0x83522b0000e0816e08529ff00015480180809715002e3c80282b107c000608007371352b88002066be4009c08028d90427c48034081ae9d00030c80c61c0608000c080010f080022300fa51008a0804025000d74800c08199e500029480840801e1700fb1c80300513240026080079d06767080400ac830001e080137b002a3c804808063b3004f44806c02b35c008a080009709fee8800813ea280036a7234c012c08011c5262fcc800602333807ea0800b0300a32c8014080067901091c8042084647b000118801208016750050e4808e080205f007788804e08000d36aa45480500800107012e2c800408000490c23ac803049b36c001208016f70de1b080188034c0007a03a7cc005e082b1990000908002083bb01000604805a1083f8004008000ef0691f88030080091d00913880068c5bb4005c042cd4000a0801b3b00ee20801e0800617002f1c800c0805da901d6c4808c0802beb0226fc80787900940222,
  0x1197cc01380d299c021e093b680124084b46300006080b00d0ac000b21c7e8c003621b730003e08058bd008bb4806001d3bc004e40f4180024c1ae70004c08012c1125b3880200803ec3000ce880d0083d0c10001688002080726700d094802808b9740012080032b00d7a0805c08023631253488066080281b018464808a080337300102880ee08008510fc33c80d4080143327baac807e080c4a50034b8802a080009d080019905d23d002a031ee0026408018371e902880dc68ca6001b80422b0002e080cd3f00047480080813f99000cdc800a01c5900020924f50003c080235102f1988046082119d0001a480020e07580016085e1bf00006c80300801345004bfc800c0800209022794801808007c9011a0c8032025a9003040893679000078803c2069d0000e5dfd9c004608000c5a37358801808004eb115368800e0869e5300004c81ae157fe001a40801981042078823c,
  0x80062f00d8a480162268d8005a08004a3c788ac802008062510002a48018082c39500020c802846d58c001a080260b02794080ea0c6dac004603cae0006808000f118d4f080060e1b24001806e824002a05b28000b20800ceb0012cc82246a390c011a178c6003cc0802b3302bf588010080052f0699d880d4211dc0003c1cd7b80042082fbd30000948046080377f0021a88042080346300045c805a08003df037f8080a80843825000450803001e6900008be91c0002204bda4002a08004192cf38880540800335080064d00588100480801e2f00b4f080bc083a4f5000098801e1ecfec003408ad91100003c80620800175033af0807857c4a0008e08044a502ff94801208001b73d5d20803c0a19b8000c08002ab4f4070803008000f104ce3080b60d2d840090080004708002a1037e5d0118080050900318c813a08133e70014c0805e0805f99006ce4821c08066b9001044802608008cb0110808076,
  0x2439405be080051723f7688022467a84000608ee04b000018801e08007510262a4801a0806db10009088010120f48000c01fce0000c080406d015be880f608032e90667ec80145885cc003a0815ddb0018c08078241d10001401b838006a08004b103d7c48006080000d115a5880200803c0100530880460844905000114806008328450000fc806e1770e000a09422a00024dbdb78003208009a36fbf74802e084412b00007880184e346800140801a891cd0c0803c3b76b800100800eef04477880480803df3000678802a080062304413c80440822ca500046c803a0800b1b006e28806e0fee34014ecec7300828080ace1000900803e08b4b400100810dc5000474801e080006104936880140800fa701b80080520d84d4001405db84003c080284901a41c807608011a70179d08044080003d08005a707dab9001e0801297001d2c8004b6a1ec00081423dc003a74f28000b6,
  0x8057d10255f0803c0803e0500cc188210080c1790006188054dcbff00042045eac006e05a230000a0801e4d01881c80020802a970028d8800c01ff00006c082522f000328801e29601400600c7447f00000480821d88a800360801b83029184801208002dd0062e880e408001fd03603081a00802d07001eb080720e739400100a6f5c000e0800ffd2ef0108016080156500819c802a01ad300012080078b065e8c80b60805713002320813c088f9800480800f25019a28813404f61004d208051490035c48044080022d235a3c800a08111ad0000f08026080610f0186bc808808430b10000cc80380808ddf001004801208000651e37c0803608001cf00a11480e8080ca75000bdc801a10423000c008005930053f0801c0802fdd003f48803c08004cf00f5a0804807485000320a304c00280d80e4002602297000580801f85023520802a08011d7007ecc80320800d215ad9a8805a0391fc0210,
  0x80d6d90001388032080048b7f04fc801c0800821226e9c8002080023b080038f006fc900101d00e800020809bb700033480460c56e8004e07947c002c0800c0b5f0ef48010080006da871c48042080006b1391a080120822ddb00057c8024080353b006d8c80203adaf4000cb8bc64004608131530027308012080032900909c8374080103f001264801808af7a700001c805e0801169002f888080a62bd8005208078610003b4847608002096d11f8802406bf80004602295c006876a89400280cd914001a08008bd4106e080120bb234000c081f5010001548004058e84001a08074dd0011a880400800e3b0099a880300801e6d00f588801a0816c7b0006ec8028080a397007a64802c849c74002e2a49b000683508c00030080ff650029e0805e6636fc000608ce47100007880081f0d98002808008e1360078801a165d0c0208032544038c08086d700a8f4801e1100e00028,
  0x172f10008a080ea1900130480520808405011268808a6acb0c012c08000c53ccb7c815008138950001bc80207d6fcc0030085ae2f0000bc8024080259300893c800652dca8000c1340e00006080010f15abf4802a0804f81004240805a947b04005203e598000608023f901cf8c800e080102b00d9c0803c1976c8002e0332dc009233ff58001031af880036239dfc024e0802e7f03d2e0836a0d41e401c4080914f00580c8070322a7c001208016970012c0800808001df017a1080103230100068080a9bb00034080060802a2500769c801c03ed8400024e56c8001008072a30006188116080076d0044248018080098903a814805810000470814d480140ca15c00182d3bcc00f00574b4019e70ce68004c080161901434080185857b000c0080058f0946b0802a08022b7016b6c802a08006cd0286988104069920045008004e100a7c0825c,
  0x80a24d00473080e80a74c00060021480003e2146f40006080023b006868802e0d58340042080049d006e2880aa126d1c01200a00f4022208009354da740804008003370219c0805c0801b37000c08807208020ff000a5483488e31bc000a08007c3447a8080ba019e240036080031300b520800e6b195c00100801fe7100a34804408002870639ec800a081073f00082880200807f4300600880540806e7b0019608006080032b00e2c48120077dac00a812203c00122d8720001008006d307d70080120802e5b003b7c807e0800119036ea08096bae124000e08016331c10a8807e12b7c4002823ea1c00f608000e5080011b0262e1003c6563e800720826c3300071480d4025cc40046cc2c70000c08004a916a448807a0800f170057d4801c04dbec00440800b57041d3481ea3617d004260806d0f0067bc8002080c4f1001fa080283a6cb00012cd554c003e,
  0x8004a3004534805408001150462dc80103f69b4006e0998edb00001080b808000970257a0c222080077910dea4818818b7bc006c0815c7300013c800a085a9f7000060802c33d918001008005030a7fe8806e08062a500502c800c080b2630058ac802a26c4a000160802467000d4480780690540006080510d000528803e0800e8701c874802a2fa8a8008a0803d4300076480100277740002080d721000af08004080017f083ad8806e7c63cc001caf6d3402f048052401d208985005b485aa98002a06c884000a0fc3c00012080042501557c8032ad58b8005208004c702a2ac8074080079f038a4480104e26dc0006080010106360080142c4638004008000c7122b988062160b4c0006087c8cd000058800408007270aea8080260806b1100053c803c062da400040527ac0012028ef0005a0fb424005008000ad08000c701876d0058080006d3cc06c803e,
  0x803b710004d8801e18b884005415775c004c0800125045894802c143594003c0803d1f0006d480360f8f000042034e44001c0ae9b4001e080139d004ae8801a6a8874005403994c008e0a1bb001400804bad02d6108004622db800380a4fa80012082ae8f00005c80e2080023b00add08024039b58006808002c50178d8800c08002e308007d3006e01036a087a12900014480260800065080008b024da100ee08028490995ac806808031090222bc80ee060f7800080801c81017e5880e824eaa801160802ecd001f0480b8080033513cfd4825e080bfa10005a080027842ec001c080015100d1c480440801f0f009094800a02c2c8003808002b301e178804222b334001e1103c8007218904c0028080a72d00126c8032080553900fe80802e080cf79007ecc801e08019790052f8801e11cc0400620800053080013902be69000437836004bc08007cd47170880f6042b940044,
  0x8002e70e81e88002029abc04d808007cdab1fa4818e0800959006d8881b671eb4c00162139f000b408129af0008e88036082d08f00005480060804283000870805008008530117b0800c335a3800c408007c90b5dd0807a0800f250018c4807008393790005c4800615105000203d06d0000c01a288003a08018b90115bc803208006470c63e080480802b27003850802e1ad624001a28e400001e080001d080021d3a03e5000a23ae7000127bbd0c002408003b90112a4802c0260b40166080155f03ba60803008003c700bac080a237e1140020080700f001d6c806408021c700615c82948d1be40174083d4db00011480ba081b4a5000e10800e115214002e01ccc8000e0a0a84004018000133db6e48098204a7c004e08022ed007b5080240800f6702f048809a080042545183c800e0b5078000608670c70000ac805a0ac02800544c205000524d7a8c03da,
  0x8052450015b0827a046b0c0048299ebc001a0bf9c80048565438003476668000080c5db000240800287016b5880102e1718001a080038f08003cb00c56d000409ed44700000c801e0803ec3003c30802401baf8005008025e100066880300800f0d0033288010080116f006fa880180800a9f033f7880200806aa30003e8805e08665b100005480600846e5900003c80cc06a9a400ce0803661004ee8800a24435c00781e6aa4020a08002cf01a5b0823a037a7c0026081cc79000550803c081f303000c5880660800655019bdc8006081509b0005e08448766170006e023bfc00280800107020f7c8054080463901bb0480a4081f7ff00007c80bebca198005c05a200001c0800065080040f040d89004408001c1a9c0408004080295d013e18804abb6fe40016080002b26c5c88018bda7880074081412f00046080280801c8d0031b0803e080109d18ac94801608294ef000318800e31a4bc00ca,
  0x8020ef00373080420578d400040801bd700669c8012021fc00018080079f005f7080120e5a940024080cb3500059480025622a000464d0274002c080389900122c80a64bbe50000c080002905fda88056364db40028081e93b0008dc80ea080b1730070c881b60802d890156e4819a140ed800300b9c18000a03f54c005006a5740046229c98022a080a3fd00019c81b608023c5008f48801208001a30311fc805a,
]

theorem S0 : RSFrame.seg 52999820000000 52999820997692 0x410400000110500115451155144455455551015555555515551551551555555555555455555555455555514555555554551555555555515555555555155455551551555555555555555555555555555555555555555555555455555551555515555551555555551555555555551555555555555555555555515555555555455555551555555455455555555551551555555455555555555555555555455555555551555555555555555555555555555555555555555555555555555555555555455555555455555555555555555555555451455551555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555455555555455555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999819991808 0x0 D0 7669 = true := by decide +kernel

theorem F : RSFrame.finOK 52999820000000 52999821000000 52999820997692 0x410400000110500115451155144455455551015555555515551551551555555555555455555555455555514555555554551555555555515555555555155455551551555555555555555555555555555555555555555555555455555551555515555551555555551555555555551555555555555555555555515555555555455555551555555455455555555551551555555455555555555555555555455555555551555555555555555555555555555555555555555555555555555555555555455555555455555555555555555555555451455551555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555455555555455555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999820 * 1000000 ≤ n → n < 52999821 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999820000000 52999819991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999820 <= b) (hhi : b < 52999821) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999820 52999821 RSData.cov b hb hlo hhi
