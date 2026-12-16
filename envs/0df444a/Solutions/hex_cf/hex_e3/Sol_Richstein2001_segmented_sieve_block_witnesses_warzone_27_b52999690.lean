-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999690
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:38:23.15423+00:00
-- url     : https://prove2.me/submissions/75682557-e9da-4fb9-8371-778894f9a11f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999690. Every even n in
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
  0x61e768001a080b893005b1c80721fa6c0001208002d7089774801206ef48001008104990024d8806e081467b0000d480040801525005ae4802a0800125014820801208002a10da7e4800c4325c4000808016a901ce2c8070036b6400aa080489b003160809a07ca3400e0156c5c00ae081d9000dc072798000c0801f49002400802461069800260dcb1c000a033d08001e0803a63001404808408036f705f49c804a6db8800388a94d300200080de9700055081de085ee530000fc801a085e039000080802208021130e29ec801404dbe400100806d3f0002dc80ae2d83e80060080346d0027788008081ef3d00009880a205fbfc008a080438b00367080462ab9340012080067f017ac08036080045d1624a480240801c8100576c80540d2a5c000e0801ad70226e8802a570d3c00363af8f8002408048f700064080287323f0008008009554a5fd095fc,
  0x80a585001d2c802808016b5018a14801a0800a5785cb688270054e7800040809e2d00c900802c0800a85003fc8800617e3ac005e16e060002a3ab4740060080016700a71c803c08180a900012c800c2d1e54008c0800a8b282844804608001b7081918800cbcc8800060080009d10be40c02a080441700051c80d408002f508611c80d80800f5b003afc823a080021d04d62080ee08009fd10fbfc80840800b5d0047f4803c041d84002c080548f0003c4812009951401b00ffd1c000a21a698001e0800cb393963c801e04e54000b4a39c98005408000c5080023308ff11004a7b077c000c06502400540800455471cdc804c51d05c000e0801625002308805401d300002e080080f0796d4800c08000710d398c800c08acfc004e080062314980880327f1354004001dd0c06d243e0900008343fc00018080033d034510802a08001a505110c80581a9ebc005a,
  0x132258001e08000d3080026b05988d00020bc8180058039c78003c1542f00050079d500100465630002c08001255ea6f8800408016d30012f08012055104003e2fab90002a200f8c000a0813561000288818c300b1000322f4d4c02080800ad9007cec80688dfea4001c080d78300069c812e0896593000098848c0816b0d00134080280b0430000208003ad00701c80300b51cc00181c7534000a0849ded0003d8804876012800bc08006d90c9140800a0801145002f34809615480000060db2c40042024ff00056081281100323c80520803e1d062ee080d40812ea70010788010037c0800c0080125f005b388006080070902b26c802408001a50c2cdc801a08058f1000cd080160849abf0002048060080836f00e334803e0800d6901862882700b2d3dd0000088148081f7bf0000d880bc08003054bc80080ee0802db3077094819408034ff00388c8006064bd00042,
  0x3a924006008009ef02e564800408967c00986c5b9c001e0800c5f28dde080400807e91001ce08042080001108002233d2e1d0030392b74001808008510b76b4803e0a51d0005e080c8ef0038c48006080041b0048488078204d6802c6080b8a500272c80120c1088001c07aa30001208009ad01aeec80020801cb5003fe880284ba5780018080634100f8b8812c080341b00117080bc0800c0702ef28801c080061f119f4080680a1569f000010801e82309c006a08030230041a080de64ac640084080a72d001854800608007cf4326f080860801d7d009b9c80fa051e70025e5b30ec0012080010101e75080500806ff7006a70800c62fb88001e145d0c0054041ee4002808001390193bc8026869788001c07e54000680803b030009708004021d08005465ebc000b6143cd4005a2047a0014408025f903993882b80800a2100360880220803067006dd48096,
  0x65b5d400281f22340038081f2bf00011c802408e864006c08003fb0153d4802aa62f980036080036d018304800409ebbf100000c810a04f66000601d3da00052123f0c016a05526800d8158e48040e080248508e2dc801e1c8e20005a1e62bc003c082959d000374800a0800cb3064f20807e0816fa50000cc800608001a3017a4880484cad4800120803b9b028794807208227f50000c0801208031730023f4804e0800011080001da85701002c02adb8001c645c90001e0809a4f000594801e08009250029e8805039ebd800c6080027708006cd00698d019c165234003c0803871023b748038b3898400f008045f70068d481180ebee400060800e3b2a7530801808023dd00e9a080900f4a40000c484b18003634fdac003808b9a6700001c8004084c72700036c80420808321000fc0807e080043f023fdc823c035eac01ec2e64b40088380acc0008,
  0x844f77000058801808012af0c2ac8804608002234f92fc80e602a02000d0080006b08000e3030841030208042190028b48148108e4c002a0813ccd0019c8803c021a2000ae0800815167cdc806070d2bc00aa04e07000a0080d069001ef080b6080128f01675c802a080085f0296b080102fcf10003e0800d69001294803cc33934001608adb000c20b8534f00000480280601ec006894d9540024080109d01a9cc8022080079f2772008066ce39c400a81c6cec002608000a31784c880365436dc00060b5ea0003015ed4000520800eed00396c80de08000e908001250fde6105b274877c004406b08400460afe18012609031a700002480e40812121000294806e080040701a518803c08002e7355480801c08005513851e8800e03bd7c000a08000ad0238f8801a02630c00100804d81012b948012080086900ace0801402c138012a08000c508003e505c97d002a0801625001e30801a,
  0x80e8e500630c8068080038f417e1480780bdd8ed000004802405e2d40028080010d01f35c80320801003025e70806c083a069000268802e080107917e2fc82ee080003508000c1b312a100b40ece68005401b570010403b0f8001c0efd300116b2f2ac00780800293015574805a09062f7000040807e02f90c02680800a39001b6c81c2045c900032098b269000014804801abfc00460800833031cb0803e080b66f0003bc80ba080f499006680803a08021970700a4800e079d3000060d0f540006085cee10001a88046080771d000f0c802c08014b7014f44801e0ae0080070085505700034880184e7f68000e027e9c002a082fe550000c88030072d180078112778001e0800f4d00b56480069313a0003a0801273091cec8006c5bce000b487d878005c08003290800577005f0100340819c1b00145880840501f0001202d534007406f48400c003b27c004e,
  0x8001910242dc81b6080534100df088024021270000c0a3cc80078080173300ab18802c3bc510003a032e14000c05433c00060801253126858800815d1a800ae0891e8b00002c801c18a2cc00aa080abf10022608046080e7e900146480620810ae9000a30807e0847d4f000034806a029040012c0800c070166988260080022ddd9d388054066100003a080049309d65c801e08093950011d080081b0ec000160806f11005ab4802608001390ef6f880180638d800f66716ec0022080017f00ef5882420334dc041e025218001402e880001e01e55c001026198400129e6400003601b624001a0f81e0002a08005933a2d0c803ab635f8000c08000130800061493681011a0808a4f0001ec8056080187d0080e080a62e059c00a80800a13005004808c08017cb001c2480247b77ec002a0834955000050803a085c9150001bc802026df0400b8,
  0x8046a9025734807a080b983000640803a0801b050090b4800608009a901c740803008002230419a080600b59200018c6b850009808c904d000040801028000059bc1608012923e2c0018081fe4700027c800c080159b320c3480564d5558000a0702240012080055d08007bb0032d1001808021c10148e08026080075120e5f480288d7aac00a20219c000800247c0034208001e7020f1480900800cb5045824800a080038f009f78804808391b700016880de0808f450009848006080035bc6f9f080840829f93000438801202589c003650341800260803dbb001dec8040026de400ce080064703aed0801e03361c007c080051502c85c802608011c5268f30803a086ec090000b4800c0855639000114805a1343d0004e08091c1004e0c801e3afbd800800803b89000ea8803c0ee5e0001021e4000054090816300001880ba423f8400b0042b4400f0c3d44400ae4951180262,
  0x800065080017502d8fd0022a6d058000601d22c00e0080622700b72c800620495000be08000b306651c80540800bfb21ac7483d2645ee8007e0800c77065184803e08002810081b0801e0809535003e6c800a30c1e0004a9d6f2400720801d4118b82880061d2fc400a00800a750ef9f48032086824300005881200f2b88012a02268c0264b9fa6c00d8080034702c4e4801406c2cc002a716a1000166cf30c000208019db0c2cc080969e0d4400720800fa707c090806401b318002a0808cf300bcac80d40800dc70018ac81840829a6b00012c803c08002f90fd14c803208044a100b9c880220651b4001a0806b93009290808e0812f17000534814639fb1802d6061eec0120085dde100002c80100808b0d000d74801e08000670e39a0800208015c50498f481020806539004988800a0800a8b00b274803670b91800600802033006168805c1473a0001c205608005a,
  0x37ab400052033804003008003050800647005e75001e08000fbb84e80803601f4c400260806745000248803a08000d30800125264e0500ae080016102a8e88090066888007a2becc40090080157f27a8d4804008008cb03ed6c828a837f100216080eb310005fc805808002bd102f8480200b97dc00dc0b4ccc001a0801af3000ce8800c08006490056908016030894004e745e780084080004f0c93c08030080006708000ef02dd210048080aa8d00015080600c11d0000e08000a308006fb0267a500f6082093f000148807e08005990051dc823a080008b4312d884e60801ad5002aac803408018df04f86c806c0800301138b1c800e080266f0171d0800a044a6c0012080422f04b7f88002080009536938c802452254400160800eb10012c08030049e600048080097725251080480809ca300024080c80800a61005cb080ba080594b001aec80160f9e70001e08003f10d175480960800599011c88800c08001c1010530805a0807f3d00048c8008,
  0x80661d001260808a08001c1077bbc83fe3b813000cc0b6716f000008804008192d300073880508e0dd800a0080157d0037f8800c080357700054080aa08f6a7300005c803a08008151926d88002b848fc001c175ca40024080184d01770c8264080074b0b6f1c803e0832a53000470802a0b1a9c001208003d1080044f00bb2900581db1b80104b91680012c66d8980076080f6ad0005ac8072080141b004008802a080108702b0a4801e080160f211008802409a380000e08008f935b6f4806408096a100668480425f296800c20800cb90013048006033c98014a08065c501dd1c82e20407b000960ac9fc00640800e7d25a2a4807e0803b2303f6c0805a08469270002ac803208002770845c880100802f750a6248809e02b84c013001d5a400a808035ef00c06c8026080de7d0003b08046080084101a5148036080006708003a104a5c900660801c4b01f7f4802408001990122dc80140805209010aa4802a080e16d00014882c4,
  0x8093d700bed4802a080009542aef0805a02f634000c0830c6700006c802471f754002c0a1474002a394ff000780800e270093e08088080006108002410267f1002008000a301f330807608010930039e48032080119b00fdc0801c08057470290e8802a08002cf025d648030c91ac4004a080041b004dc0803c0834897000818809c0800d8d5281f0801608792230000b4802a0800f07016d70802461d0b8005a07f7ac004a08012bf00428080460801edd00786c800601d47800380f5fa801dab3c13400a0b0013c007a11927000a2080121f02a55c80100a9098300000c80d40803e2f021ee4810212ec800034080a111000258811005b628006a032664001a0804dcf00151082680538e0003e03d6cc00a008007275a6c9c801a0801d53042f70807c0800d3f02482880486e90b800aa0b866c000a0800af314cdc08072081354d000594802c66d82c001e088a6070000988034,
  0x9de90000e080068300c6bc80105b9e24000e08135a9000688800408000fb0c3150801402b73800280801db30783188032080170f01da1c800c701cb400400320ac002c1879f4006a080e68100027080140d6418006008001f70a7eb8802a0fc1e40016022c380008075488001e088bd4000608085d30011b08394033468018608023530046a48024080092bb4434480480836f5f00009c800c0806d730007a4800e08003b309f1908018a257e0001222f2f4000a0802903027fd8808c08011fb0473b080f0cf39b0003a0a07e6900000c80022de99800540385d000040801bc510666880920800ec315065c808a0800161070930800a230e5c002a080033d006fa88014080185500854080e22a0864001433366400300e0804007001d484005088d204055c0535bc00141ae3c402f40be8e850000048048080615700634c801c,
  0x8010fd4ec6f080240800119080065b01c42900a8cd7b0800c02a1b4800625a54f4004208001150114b080060dae24007c0800557024a8c806605be000050025b2000480827ed70003b0800608e19c001e0801dc5003c0880360800c6d8de8f4804808004a300908c8018085166b00004c80963f4d9000b8080005317cf40823605500c02460800295080035901614901d4ac8fe000062e5074003c02050c001e08004eb004460801021e1c0004a97cbdc0012080105103bb48802806a0980006053964001e04a4f00042081a4fd000414800e09c135f000010807c081460f000b2880620e98cc0004bb8c84000608007eb0fac80801e4435a4001404b8fc0022090d2c900001880aa082fa9d00005c853208020e300f7e084020756fc000c080115f0c08c480a801fe3c000c08a0baf000084807402f19400163f469800080af77690000088034,
  0x81486300274880d4082d2510003208030206a40001601ded4000830d06c00180b9db2300000480d2136a90003008029ed0079908016080063d08009250026c5008c0ab1f4059408000b308004eb035bc5013e08155c30009e8801604fe0c0012095fb8001a5dbe9c002ed8ca9800080801733108748802e7cfb8400240760d400480806f0d003774800c08033070950dc802c08009771375b48022128cd0002a019e3c0012374748008008004ff00624881560aa66c0184080296500cd14802a080080f01afd0802a058c74006e1b51a0005802be900042097a2e900000c802a0d06380002061804004208001c958bd70811a1b70c4003a0800d3d0b6a48800659d87c008c08035410015ac8094badfa40384080f79d00018c822805bfbc004a1dd9d0002a080009708000e508f2dd001208211b70000f8800601d5040012220f28004c,
  0x73ce0000384351d000e2b9dd5c002603c58000a8080018d8f7d70800c08008bf62dcb8806c413d40001c0c6c4800149d42a00040c36960001408007610717b8801c08004270f3c00808a08e2ba7000054800e279bf0002a08085eb008cfc80ee0fd260002670a6d4003a02cee0000e01f53400300af654001c0ae66c005608013f908918080129f2f6c004e08007cf1895c080280804969002850800c0b48280042080042505271c807210d8b000061607ac002c16abdc007e08052150007908060082894b000110818408004fd004f6880302c3e6801f207cb540294080222500117c82ca0808db50001c8805004db8800120a0cb75000014803a0802669010c50800e182ec4002a6276a00042080684501d164800a0804645018c18802a1634ac001e0683b8003008001190128b8803e037bec006a,
  0x1ab3001840800e5d3f0be8801a0800cc70040cc8078089e9c000406a79400024345b8003423a5d0004208002b301a1fc800208322b50002a88052028d7c005a0812733000630803c1fbee8008a08031a900b1e4801408251c300026c800a082a8b7000078802a1000011984b04800c31bd140104038a94004c041a3c00c21f941804501840580226764cdc00061e048000b039b0200186a93bd400160848d57000048803eaf7414002e080d855001ef0806e08162170000dc803608004190a625880905021f80042160c34001e08002d7080032902c669000a0800d1300d1ac80060801ac9003a988066100000d080005935cb45004e080c1ff001860800809bc31f0000108016081ef7700021c801874cae40036080065565a3a880060285840078023754005a5bb888006e0802afb00076484600801a2f00723c824c080317f063174809caca40c0036,
  0x8004cf18bf50804817bca00034079638003609c89400f008000adb398bc80185a8064000cc60fb400e0a659c4004c08283d50002c481340376640028080142f002ba480560800c3100ed8880ac0883b0001416dc08003a76224c036037b12c01c40807dd5000524831c080de5900198c805a02b200001e0809133010e3c802008026c300ed2c800ad954b0002695b1cc000c4ed8d400340813069002b14800e089e839000058802a0227a40022054b700056081aaf700017c80c60a4b5800063132f4020885fd34006224de680006080086900a7ec800a0802ff5007338803608026530409ec801408b792900004c834e0e4f28004008026ad001938800c01f9b000d22d19d40026080008b0953008480277600000608007c34d4f7c803a480180001e0800ed5003234800e863c180046275a6c0026,
  0x80017b08003e500ca71019608049030021e4816204602000aa0800209007bc4804e2435b00022311f340014080025900ab1c805e08002e70138d8801a20435c02b8080186707f51c8004080044f0e96dc80260d6e500064cc15180062080184d0058fc800a080003d5a8bb0800e0801a690084a4804608003d73f27d8803215554c00b20b7cc000661f40c401ee08082150018f8815a0808ac7009aa4801a37efb0002a021ea400a0082acc700006c8066080015b670410806e0810e070038748208045e94001a4beab000460877bd50000b480300802aeb001bcc800e0ea4a8006a080032b096f6c802aafd700000208000b30800269074fbd001e084c5c500004080100800d87038ca0800c08000710c84d8801241c91c002a08054b3000c30805a27f81c01860802ccb088ef080a408006d300fef881d4037b2000ee080338302637c80c20802029137200803c7f1bb801260370240066,
  0x80335b076d0c83ee0802e19083f4080080801105002630805e08015830a3b848056056638001e0e6714000a07f72800380807e2f00f808801e0802b6f075d6c80880800139080049d026a8503980a5c94004808005db005aec801008059ff003b64801e08017cb24d32080540f8c88000203e98400404bca14005a08098870008408018080e90b000bd0809221e14c002203ded80024080a0bd000a20808c039f280052080003508000435d2a3d000208007cd417020802a08002d703001c80040810b9b0048fc80682d1e04010c86469c0122081097500011880e408097d300367080101bad70004e080468b01f65c80560804bdf003d28809a0800b1b16637481dc12764c002811be3c00501201fc003408027a70050dc806808003a108003f1006c75006a07f8000054080013309289880360805c3900c45c8084080066528f104803e0416f8004e0338ec0214024e34003208001a5047b408078,
  0x80044f00b840801e08053b901a25480fc0803085001e2c8082afea98036e0805afb00d3ac804e08000e31c83b0800a0b5c5c0050080076103a19c800c6f2bac0246082c11700006880ae02da7c0156124a3000c6080076d1d50cc801008005c9016e848038080f5fb001e14804608013910016f8805a084ea1300003c80500805ebb019fdc801608086e900103880120315240048080189d0009cc80083567040012080007f08000d30c23210028025830006608023b1023424811a02c190044a088de5100012c806c08039bb02436c805c080002b08000830d30f500480bbc94005808180ef0006cc80680804a1d02dd4c810c080125331760480fc83439c01080800b290da604802c32fb6400100800eb9672edc802008009ad0b5edc80183ea97400c6941848007e034cfc0048080009502173c801c0316d4000e08006550028a88042027e74009a065df0001a080d247001864806615fa9000ea,
  0x80d51f000dac80dc080380b0006cc8012151ed80002080146f033acc801808096cb0088248046473c280006080442900a80c8134db795400340800469032c1c801401a734005a0802da10082a0807208001c108949480227082b80086080363700907c80280800ae506288c81380a993fb00000c80da08036cd000d1880ba080082389a68c80480806e9f0080fc801c08086d100b6dc8098080003b08001af1bbd2d0012080518f0030f880468d5574003e08000a701c5208276138b0c0432080004f1b76d0804079f9b00038048220003a083669d00008480120800cf7055fc8807a0e116c0028027b9400020802dc700250080881c40d00138081268b001c8080a8080160f005730802608010870015d4804c77274c00c60758400006080059900a8cc80360801807168eb8803e080422300055480120800c89053e28801c021750001408000c7017bd88048089f68000a08009eb007af48030080009d9492248002,
  0x8007730b3374800abc947800322b085c00a6093cfaf00001880020829c230003d4801c080058f0173c4802a1849f8005a0805f6500b70c81b0108714005c0804c73015d9483c0059884031e08035a1030e2080700802b4b001ec0802408003fd070ff880b40847c650004b080361ea0bc00246d626c00080a6d44001e058130005e0800f4f4689848020323fb4001c08008cb0029ac80120438780068039578001c01ab500008823a20005a0950461000014800a080017f1304e88020082b7c50000f88046081047b001d7c806c080023311b5fc80de32d9d8004802d648001218c9e4002a0801ab9001a7080060801d1b0ac6d48054080dd9b0048fc809608026f50014708086083744002e17ca48021c0800b4748c4b080c6082eafb00050483d210fa40018e9a65ec005a13c330000c080026ba9dc3880180803f8b010ef8808808079cf0002588032,
  0x345fc8002e085bbbf00027c800e0800dbd0028d080de5a916c00c6080032b08003370077f902502e5cd802e2c05b74006c3e333401da633768017a02b88400143b86f40028080b28100024c80380800745065ffc800608062d50005308024086768001e41e6b400b408004550cbd0480120a7de00070080205f000f00800e08000e300fd1c802402eacc003003b41c0064121b0c002a01de20004e08014a10152f481f808001af90c954808c15c1b4001c50553c000e0802e330079d8801eb3a98c00240804c4b00dda480160289c803da4c14ac016e3448580036128294009c0800c071576fc809008fa0401bc05e144000c07e41c0004080269b05fff4802a080169700a758801808005ad0082688006088e5e300003c80264b15b0002201bd74000601e4e0007a0800a9930073c811881d1ac0020,
  0x6b9c8005427c740005a0a7f8400180802fab00149c803c02cb9c000a08109570004508098081fba70000e0800402c598000c197580001e081bf37000f3c800c02016c00b40b19e402760801a1100295881d44d76f0002608870f700007c80660801c8d02f5a8800a01ffa400020d8d00000a0803ee1001e84815e0a4090017e080098f21897c810a080013d080026900d16100deca30fc001608021730389e8813e0235ec005c1e95d40060085a1c9000064802a0b82b0002e08078e5000b1c801e080008908002ef01fcf900b66d8a940016080038b01c44080aa0807af9004b5c840c08118fd0041f480540800e7d0017f4803c02ff640044080066525f88c801608000bf0268808002081a9a100091c80060801795008a70803a08046130027548014080ef1b000934802208ca033000030802608116b3000fdc8028080183b010644804a5f58a000100800049414240801408009851ac4f88048,
  0x8024c5000a00803c021548004608404c90000b48026077f9000ac43d9880296037dec0066daa5e0007c3c8388003808ab78001c0501c000020800b2d1657b48024080d5df0001cc80e80805a01013e5480620c5c6000b40800295005b1880b420000056320308082441f24008c024e8c000a0fe6a000b4b12cb8004a47654c000a11b950004208016a9003d2c804e087ac9900003080060800653238dc4805acd6a1000f640f77c01bc065db40014080aaef00041c801c0801b7f00fd14800215987800e4205960002a312c8c003a0cc8e800c80a71f80156225584015a0207d8006e02dba400304080ec0070080094306273c8012080823300f4988086080c28f00032c801c01b95400660800833516df880980b9828018c4f709000d609ae45700000c817c080159b08b78c81c2,
  0x46f230006e08deb6f0000148030080819d01399c801e08001e70452c880420804205002f5c8046080018d96f7388062038e5401366cbaa801ec12a740009210762403160801bd900609080e0088c30010808013c30a5a60800a0fbae4003c0800223022794800e2c4068018c0802db5000520801008008270183c080c84ac150005a08123d3002d1c8058032a84007e7ec3f00032041c840070080319100a5b480960b41e0003e0803e1d004774800a08dbd9f000030808c083262f0001a8804608002cf0a70ac805c02e844006a08000292cdc6080180801021562650803208026c000a0801c33048798804203701401c40801d63001f9c80fa0811e57000858828a77a94400c408007cd0a356c825498bfb4001c080019903237c8030069564003608059450026d0809c082a16f0000788032080044319021c80ca080a5a300030080020804f91012a3c804608002830069908038,
  0x34d6c00066c17d8003417502000260800cf12b4eb48042080480700b0f080ba0ebb7c040e081d00004c531228001e089167b0000e4801e0836c6b00015080a408002e7022f28817e0491c4021e16c9f0002408020e70061788018081aa4d001d188012084912f00026c803409afa4002002029400220331c80018022c080038a6860800a6394e54000e40d0e000be29187c003621f3d800c0192fd800422c76e4003208002e301a0908004080074500685880140803e4100176080061cbca4005a08002ef005d20801c6e2938000c1e915005dc1ab3c8026a0831d6f0002c480201246ac003041d4b400282966c4003c0800305011784802408006bb009324801403971c00960803b7b00134080041312c800500813ddd0030c880182619c800a20861fbd00019c804662bdb80024,
  0x80047f009924847a37257000cc080bcb7000e58800202381c0046080bfd5000828802608127610008b4800caad704005a0801ebb043810804c6ecd78003c08000c75e128084440805b8700d7b8802a0ab444000808036af000494804e081af03000a7880340800b65038d9080260827d2d0001f4801c02fba40048080076d0053348002022468001e023b84000c080c51d0039a480420811b21000be0806c09cee5700000880cc08b45e7000070806611431c00066474b800dc0802f51010fe0811c082746d000068825608010253caecc803003375c002005d3ec0016080085d6c6ed0802c080269f0246c8804608090c50034a4808c08004250050fc805202d0f000d437871801aa2ba5640222becff0007c08087350001c8802c9e5640001cb4e62800c0029b68005a2262b4002a08002f5008a0080300811b55000c608084081209b00118880080aa4697000008805a,
  0x8046b100b61c8018147a8c00180935ffd00000c800608e41f300004880f602655c00e6080adcb00032081cc080092500df988102087130b00008480427167c0000e02c0fc001608002ef0214f880082cc4f8001e031b5c001e14e690005e08001990ec30480200800a1f24475480f00802419000acc801c195114001a080165502ddb880880800277087cd8800e08004ff4861fc84320ea2d800e408368f90002308028080007f104280803608011f5204e4c8054025a64007208009c71d01d8802a080017b00971480300ce9f401280dea8401da080d2170018708006080495500248c80640800af31a71a4803608005170078308012081a07d000b7c803008006c50aa54480060800647004e00801e08022e500b6c4801a08134b70007d080040803c010151c880320800eb912e5b480c403519c004aa7f078001c029c10003c08021b300ae48801e02e62c0026bc48f000be0801e130015cc8048,
  0x8175d50005fc801609d158002c1b70f0000a0800b890ad8bc8054465e3400f205cff000900689b0003408001bb008d188030080010d0199c8807408003132072c08022080007f1c4004807a96944800a0080015d1b541880260809cbb0005248046150e700098050b40016256d02c04cc080130d1534148012080ef9500294080480802f4d027e10806c8484d800264f93840022082e66f00013880320803127005be480068f9fd800a2479834002201ef30001896b520005a082b7b70000e48050080011500e134805a2831f80016080006d080021d0c597d00ae0819dab0001b0808a08003d10507848024237f3c000601e2e80038080127300b9c88072b76cec008816d514003201e320003a0260c4002a0801c4b0c1548807208003e502e1f481160800c831af588808a0807f43001144810e08002690174f881300826fb700064880780800eb1003e888042,
  0x1e6e4002c080094d00f784849e08003b30152c880a002ea88005a081980b00027c8006080299b00985880680800305013118801c0803805004b6080b408000b30fe5688038080067f0024888010080013d02a6a88042080fd5100012c800c081b6e90003e4802a1833480030083d4630003d8804408220e5000230812684a244002e27aa8800140800ce3009b0080541c2e080012a73e8401e60e56e80004080035f170a60800c40f668001e030fe4007e01b7b0000e08018d7001084800a190f20000603f264002a0802735020b80805c0801aa70af7d8804c08027530011d0801e08054c500056485640800d5548957c802008016eb003e24806a37e70800423de71400140802a6b002a7480060800cf1462260800c0802e0100227880241c8200004c0800151080020b01cb7903980800d8d426d48803a08031ed002e44801447dafc002801fa9400023cab5800123ba5e40078,
  0x8009ad00a7e8802402df30001408a2380070080259f0a2fa8805cda2390005203351c0240042d74007a08096ef00092880520800f0b003abc826c03ff640202080017b5da6c8819205445c000226e1f00012261a4c00400a34ae100000c803009813c00024369b800300800e95001ee88012b5af2c000c02613400a608003370cfc00807202ba7c009c7f842c000e03a258000c146a5003e8045960001a05e72c02b608a5400008020dd000d262809c005a080327b000628802e029b14003e080099b00410080c00825087000080803a080189d128bbc801e080061f68709080fc0801ca300a30880440e5ab000160e0b74000808002231066348016080058fb5f2a880120801efd00e8bc805a08043bd000e10802c02d24801aa080170909545c8034080016708c16c8002080b82100a018801c7dd6c00042,
  0x808ab300088c8048a210c4005414bd3c001608339e90003c080440801367340b08805407f010003008013273cbdb080040800053080007104084900e408001c11fd5e080b66fc5e4028e0802f7d000ab8842a080015d0411e480c8960d6c009408006ad0069fc8044d37a5c00301de14400282e74cc000c62541c00200801a4d00e2e4803a0801c81001338806e0801b9101ac5c80c00800d0f101ca4800c08087710037fc802462645c0018021d6400100801b05012d2c800c08006bb0039cc803c70b7bc001418160c00100801aa70068ac836245f6e001180303300008c1c520012408021af0084d884460ebcb40082377fb8006804c7c800100800fad009f48801e0ec034003208009f7001e68805205382c002c34c184003608004430047b0802e080f8f9002f7c8024b72ba4002608fe06300002080180253d000b20801b3b00f8ac802a,
  0x60d240016080d5c7005a30806e080a387000eb4800c0801b7315ec5c80040800d8100917480480844c5300003c80620801e4912fce0802a0826a17000104803085d86c02c208002932af258835c080134f0c3fd0806473f27801d04ccbb8001e080a45900331c800a09dbb8f00001880561c9f24001212d238009c0801c4b002e70805e04bb3400080800e5700107c8018080032963dc04804e0800d4f5fc548801cb8362000e0081def10000e0803a0ceb740056313b40000a080025100ff9c801e328650001e044484000619d44800b0687fb800344cb0600242047414038e0800e7d0012c0837808003fb02c310800e17a6f40034080082902202c808a0800a9f00ce5880020803383000464802899d7f4005a0899efb0000308024d8d6c8004e080009710fc8c800e080b43d006a30802a08008db20a6bc80124093d8007e089becd00005c809a080204d0058c88032,
  0x80dd69007b54804408020c511b3f4800c08022bd007aec80602250f40004080083f004bcc801a08d77800ae080da150003bc800609bd17b0000108010094dd0008065ec10001c36418800720800745002604828e08007d3006dc88728082f7800220807ca3004d64801a0800061261a108034080052f0201188038080038f006b98809c0803a790004408004127b48001aae00d400303ce6bc002e03a8a8000e08200e100020c80165da0800026a582e40006080783d0006e8803c2a7e10002204161c008a0802719039a08809e02834c002203c79800260800511005dd4800a0844ced00016882b208086b700828c845612d338004e08007bb0049ec81da06ea48006008017b9002568802c08003f5019300801c0c9b5800080808f69003b98809008003131435a8801e0378dc00120c906800401f90680038081fa47000118805a080177b0ee87c803c,
  0x800923626808807a02596400d80a834c01b06a408c03600800167052a2481f2b9de2000160800f4d00266480d8080044f49b89480c80e2acc00a208030c70007108034080008301f21880069ee29c00440227d40016080017b020d78800c18e370002a08000c50141248030057b04001e080a8b50009c0806c0800049080023b137839001401a2c0001208009770d354c8004864d44000c03288c00240802ddf03ac8c8026036a48003c0800515008b3080280801f7b026fa0801808003979b5a1080a892e320003e16390400f657bc9801a8941898011a081141f001f8c828e02fec802cab836a4000c04feb4001808005932b4a0c8050080397904ef4c80181d065400606409640006080076d013ca0801c47dbe800eca602b0001608001c9091a64804a08335e70000b080960806dcd01b9bc804c06fb94000226a6e8000a,
  0x8001a5011408802a08009ad064dcc806a08003ad283a7080cc0805455000738812cb28f6003600863fb900006083301dbec00036081c201000204802a08005d50ca800800e0478dc0036080d069000dd8800c08000530452e0802808000b32429d0805a64187400da55f1c8006408003051fdbe0800c08009a3006108801408007b50e61e0804808000e9021df080660c7ce39000004803a3338700038091660001008000350800283055a410038080011b07bbb08012143bcc000608001af02a8e08064080a76f0035b888826ceeec00780803d73003abc80023867e00018059b300006109ae4001808040430004b4800a0800eb9026820802c0816073000148801211ed740028080006d0384b480260a4e3ad00000880ac078ff0003009aad000500a44b00042077374002ea13f10002a08044db01733480080800955c98e84806408a201d00003c80449c8d5c001007ef0c00ba,
  0x80085f5f23e080320eab2c000c6c8c44000406204c000208000c7066ff8802274364c00120a2ff00042069b94005c080009d0288ac83c411670c039e32483000ae20d31c0004b67f6c00840a22c4007a08020b9019cf08028080875b00150080aa34cda4006408df2400060800329044d4880380803bff001dc88030080033d005a08802e0801609003c548036080215f0072c0805cd5c808004608011a1000f9c807408011e711353c801c08000f10147848002089e76d00002880340307b0001a086354b00002c80ba080247d002038810e128f4404f208079af0002a88162080013701d78c80360800af10046a880a60800683584f4c8060146d9c000832a68c00160834f000121962b4001896af74001e247bc0002005f08000b80800bcf001dd0810408019c70317a880460829af5000e1c80a4c5a244001c080007f02592c8002,
  0x208f68004e082df0b00075c801405435c00f008540c700031480700801c8d0675e4803208016550247a08012026fcc00fc21180400220817add0009c081220800d3d193064826e6b0ee0006608000830846cc8354080017b25c23c801208008e9009a98805c082d2bd000a90801008000c70647d0808a08067ab00060c80aa080096b007e388004d56fc0003e1d8e340018080295d00b774817e080285d020e688014080217d0f343080120803b2d04475c804604adc0005408006d9798be880242c4d50000e1bbd64000c0800b8d00329c80580237cc001a080e6bd000268802a0800b110262dc802a0d9e70000c0801eef0008088040080139f003d9883fe080e9150005b481bc0800cbb057cdc80e208000f1080017502db4101da0800fef002ebc805007a71c001e080051b34885080104227f0001e0803161081984801e080300100d81880624f00e4001608008710a2a088050080158f003688801243789c0022,
  0x1b0d6c00161acec800c8b8dde8002e0801433114aa481580850d7700019c81f00834b830005dc82a0080025102f514800608004fd1e86d08018b08680002408022ed076d28800633939c00260947e8900002080b408433fd0003b880b42a43900006083ebbd00005c800c01f66c008e0800eb709b31080b0080163902abf0811242144c0098081564f0005e4800608000f15c19d081c008009f7005e5080569cbe240036080059500c118800608005d10106cc80040801edd01122c805010dadc00420a04c000280814e8b0021308024080055d0047b8801e6726cc004e0802881002370807a124274024408090df00308480f214e45002c4080097102bf48829408002ab0cea4080162a7224002004c334000a08007c9a257c0807202b734002a08240a1000078800e4b1e2c00f003266c004c080004308001cf23e255000c1bad4c001e08044fb0016e0800608006fb3a2c248006,
  0x1302ec008408088fd00565482260806415000bb880ea4c9494001208a80590000c0809c0f26b80038174748009a098277100000c816833768c030ed2f398001c080195b0087c0805408004eb009918803028eb2800027fb0ec00067aad580024084722b0002e08012b2adbc00160a75b0000646d0ac006808186cb00013c807e0d2758002a04dfb4000c069b0c0006080134501c840807008091c1000420803ec0861403422205e0019c081172f001ab8800c08005ad011a90802008086e9000d9080220800805005c4c8042157fc8003c0807aed016a10800e0803d0300958c81b0080d5ef0032b48106080002f22ba3881c408001f7011600800a080299b00059480140801e6d0034fc806a08000979b52308030080c2030001b0800c0808f45002148806e0801ec100706c801808005bf002f14801008000670e3f1c802a046ab8001234b1ec003208012370304d08066,
  0x1c2cc008a0800071246fa886c20800a9743f594801624ca08034e6006fc0048080044308004c100d6ed000e0800049616f3080040de7680036080179b00591c80080822aed000b2c8018263d040006298b500036137ecc004e01db18001c080014b779f70800e9dbe54001e08004ff0476c8802e08077f3002ea4801855de2c0044080083f1adf1c8046080a3af006c788002255d0c001c08014710e616c802020180c004c0804be900378c800208008bd1b7fc0802808033a101a25080080800c6100ece0801208291550000c48006028d50001808006c500c700808209ee2c00183edcfc00240f206400060db82800420800dc9094c1481440502a4001e37779000c8080b263002a2080180802897000d1080100803fdd000750802652589c00a6080850d000b5880480623b800840802ce108f22080140249380028080004f08000a30ad71900120802e9d00227480bc,
  0x8139690003f8807808006d97c7fa88004062a9000a217e7c401520812c710002688052080a44d00650482c40801cb70081cc802001f2d400ae080417b005600807c0808e63001ae88014080205f001d20802a0910a4d000014801c08001a3042ef4804a08021a1008540802e0817c950000fc802a08021f1022dd0800e02bb0400280f1bfc000806ee5400b20800a990a0f50805c080031d06b408801008052190004f880380d8218001c080003d08005c904ec31011052f550053206555c03505f2cac001238bf58000cab1070001c08002e723abb880443fe5f000161da6b400500b8c7c00727d6f200006cff09400580e502c00380e15fc004204303000041c67e800187b78d80018093d68009e08003f100733c80341a9ff4005023b6ac00280802bbd000984801a080064109c50080600804a45000440809408156a90005b8801e,
  0x2ba70000ec9871c005a08004d500c280800428d7d800360801b2f009e94800808832b5000104801e5f30c000040807be90090788024080075546dbb0807206009c006c0802db302739c8012080009d01c4d0803679bc0c00781a38d401d408004191080e4817456b62c03aa080082700d5b0824410ae680056080035f1ab2bc801e095b3b1000020801e0804c99001bdc801810da140034086e9bd0000248008080933d003fbc8006080c3bf0011508046080067f01757480380826a1300038c80040801b831fed44803e1a1e90002a081b2570010c4802a06ff28006a244794003e9b0678002e080f1070004a4800e0802581003e00804c08039eb003fd88024080038b08004eb007aa1004a029bf400340802d6500486c80e6080092500da988214081236500033080025cc17400640800161080023900ffcd000808005bf004424802e0e0d78009201f744006a080550d02fd0080261da3040006,
  0x80ff7f0001108064080dbcd007398800605337c000208028bb006778806608099ad001c3c805a2f813800040800779ccde30803e080003b1a712481260e0f48004ed4bf9c00d20d50c8028807e1a802640376d000d2080014b01111c80480880fc90000ec8040123ccc00480c51fc00360800cb90204c0804e0800329023274806c08016eb0528b4800e465d3000469941940030080016f01f35c806e2e8d2800b20821f40014027fec01842bf68c00e00805bfd00101c802a080064d006dc080400800a8bb0d3c0804823b1d000305f2d7000480801843013ec080b416e018003603af8c002401cd7c001208095b9000a8080140dea2801500802f41007b688126082320100012480ea08002cf9d6348828035656801403fcd5800e40802dc5046af080189f4120010e0802e03003c4481140a607c001e058ca00028,
  0x8022bd0edffc8050080139d01977480f4080cd490002648006033ab000187eace000a20801223005ae4804a25abd800340801c8d0c0c60806e02cf74003008000ad22639c81060800083023118812222090c000493d4f400300b42f4006c08cc1c01b0029484027c0804c2d003ccc81a002242c002e080003d08005db07242100200800b650066e0801208020b9043d8c805827a5cc00a4172a6c00ca0804cf1010c50804a795fc400040804fdb01f26c80aa8bf280001c08005cb034f08802c08006b9002a508040025230002c087878002e08020c5004c8c80e60801d87017a10805a0fdb64000408018b3002844801a08000c1180a0080ca14a834035a080c827009258837401aad0001c08001671bdc0881ec0b12400078c1c7100008080263f0024408018097cdc7000010800a0803607000f8480440801c27000c4c801e081dbbd0009e88058080033b00e538802c,
  0x8032f900c11080060801b73159c4480285bae140014080235900364c801e196090000a2cf84400aa022768003a595ee4002408043bd00489c8056052940028208a14cb00002c81b63f06b0001e0800c2f0069dc8070080043f01f014802a01e420007244c8ec00063017d000060803a67005f6480301b9d2c004204b18000140346d800280800dbd0579d880082b5fc8007608002a1983ba48012bd4e18007a08030e501159480402092bc00c20811be7002230805208003737f245c802a17f9e8003c0804f6302e38080aa0805c4700048480465bfda000de080164f0045fc810a3dc070008a0802c2f000c4c81080883c4100001c8412035a780284083389500008080540802881007c28800604fcc4000c08043e100382c800a0846ec10001e080680807057000610801008072d90089d0801207e534001e0804e79001d7080780802e6f00bfa0801e,
  0x2441400c20a73d8004e0d478c008a0fd0480016080a2a90008048050080602f0252048046080139f003c60807a0e9f44009c080166f0068ec816c080009501bad4801e080009d080010f042c6100a408032ad00e3988022096da4008a080035b719d00801446e3f8000408022390099f080085a034000ca0ca9ec00f8080159700824c83dcd994dc002c01cdec001e08e43110000108042af7b0c00340800b2d01e06c803e2e1848002408011ef1430c0800419c7e8003808c9d8008e050fac009608032ed0040808078b2f8f003d208000950a134c803e77f7500034080011508001eb05aa69004a03187400421c7470000a080021d00ac74807e080025f08002cf03912100540803e87000678802c0a3ee0002a080434f00ac94800cdd41ac0052080002f369630803608004bd07b9548056867178003c09adc003000869bbf00004080fc368cf8003c,
  0x800db716a1348034080e1250079148050080298f0034048058080405d010194804a08006f10038b080066eda0c00b23341a00060231060001e0b1dec001a08003ad004b50801e080bd3500358480c00800161042f4c835823583c0002080022305e880803008002ef009da0806a080108700c99c803c02955c000e080017f010e5880426b807c000a081bf790001208050080014b030280801c0a44d80024c3f600007a4fa07400ac08002570ae06c809e342088001c0d9ec0002a08036b9000bf4803008002e70336fc800e3f54100058d497c001200800047153480803e03ba7400ea0800b9b006e30804634a5d4003208045110019c0801808001f305dcd0803408000fb01330880960801a51002db4802002ac04008e08011d7057de0808002c9e0000a0804d65000e04801e2a3bd001640b3ef510000088406080bd9b0026f4800e104b60001e08003350062bc801c,
  0x82673100028c80dc0801d7513fbcc80920a31d8025608011a7000f84819a072a580042080279d000724800a8e7cd00060020fd000f20805b0101c4ec803c01eecc000a06d440005a0800443005b448012080017b5e25b8803e62f6bc022645a3e00006085dcad000174803e08003c70161988078086984700002881420b5f8c006e08031ed00c538802402540001424354a4003e08002ab00a900804e080157f0011448022080013900d260805008097930086808060080069d3f6ec0800a19107c001e3ac9b0012608007f761eb4c836c080059f10584c806208000f12377b88016080006b08000b311db7d000e0a90c0007e02150c001c34ea8c00560807d1b0011e080aed6231c004623599800f00804445007ab88048107e0800986716a800484a5c78001008003df467328806e9fea34012408005290757d48038080303702646482d6019ee80006,
  0x8a601500006480a28b3610007001e33002c608bc567000044823a0ece7000100800ce30013b080020c83913000004804608007550721e0801e081c3c006245baa0004054b16000065d807c007a080177b112960800c1f2628013c08000fb080011b0824110054081178b0006a8804a0f45a4003c080152900ee1c80060a7470003634d27c004c4df25c00cc151704022a0804e1900f86081cc08010850013c8804e0807b5f000e4c822a080033508da588244085ab5d000030804e0867c2500006c803873c32400041bd854001a08248ff000b9880180801faf01a638804204e0040042095329900001080360801ba7002584800a0800dab037ef08018045ea000120800e092cfc04801401c7b40012af2a1000040806811002bc8803e033d0c003a1999c800bc0801bd7000c8080121ba08400109bcfac0036080026b6f25b08108083ee370000c0803e,
  0x1090c8023c08003350267d0809618661c006a0801d990062d0802a092576b00003c800e08016d301f4e0807e08002f90ad584805a0800d1f0614908052381b4c001e0a5090001e08012df006c9c804208013690227d080b66bef0400125fa440000408250790001388008087848003c08019b1001130801c08006d9ab7758804207a7cc00120800e590047d0805c065728004008017ff000e5880d40800c0b00a3708124080739f000678845e53749c00726e541802fe08296dd0004ec80442ab36c00404be1e40014081d131000c648078080605f00856c805a81c238001263effc000a0805bc9016080802c93a838002e080038f89010c80729a3bd80006080179f0140dc803e0800b7b0132a0800a08000b57fa6f480a8d2f474001203c4c80006080014b029634804e08000e90156f080140850ff900029880480662a8008a080062b4cd6a48064080ae4d0046ec8134,
  0xb5daeb00000881e6084211b0001dc8058080c8110029dc8006080631d002520803208034bb009d7c800c08001eb057e2c804008008f531d16c800609c4c8003c080161911bf20800e0bf174005876f9a400243c9ec400484bf5dc00a20f709801b808007374926e880129ab5b4000408089950002f4803808000c1094da48072d3170800105e3d28003e08004cd0376dc802a0808911013388804c07008003fc0800b230fba1882b260633c0174cfdb3c00560b6770004c080024102c118800e04d00c0040473ae4003809a5d6b00001c800c06331c001e08001fd050de8803a08006550213b480380ad47c001008000970508d480142cad94010208082930002c88024c93b20004e5b109c00063797d8002e36b01c002c0466340024080283f04d44c801e06f4c00040081e87d0000c0805411ddf802a83634d803a0,
  0x9071d401a20800fd101450882d0090ac45000018815202191c005a0800095062480803a08000a70bf5bc801401c07c003c080d21100772c806608118a3003020825618f00c00d882e6fc00548a0a2c001a081ca7d001a7880129ec5c4002a0800fa100ead080363fe5c400181b0cbc001208002e315c110808208005e7285fb48008084880b00016c80340800593002db4806215a73000180810321000440805237bffc00360809f73000330804807c92001f48154e8012a08005811e92ac803e08c009d000028822608b254003e2bcc6000e816f6b00018080143b0024608020046460000a01a4b4008401ba8c006211dc800270081a2af000160800428ae08007218ec3400563d66880028297888005608002419fd30480400836cd30005c480869a3180004208007b50082cc807c080e1890016a480e408052bb0345e483aa,
  0xd406c001e08001b774cf988052a4cfac001a081fd4b0003b08082080882100d704800e08023c9003050801c0a057800869738f4007e393550000c08017f30b3d28800c0925a5300002080300800bb704af00804208c61e500002c801ea9acc0001e0802333001934806003fe8c00463349980030080006789a3a8812e08005290077fc80540a19840622252c30001843bc6000b608040eb00f7348010083c3530001a48054080082700f08480440802add09a4148016024b28006208039b300106c801641bed800120801741000f9c804408008e10247ac801e0800137567020802a0801e3d0273dc800a080af7500853880200806779005a88818a0802e57014ed4800cca6854001879d004002c43d8cc00280bf31c0002080032b9fe4d0802a08d50c0046620370000c08070ff000738800e08009a329573c80f4083bbbd00006c80260806989000668801c040890001a,
  0x800c9513f0a4800205b978028e5db02c00721a783801547d4ea0005c085dc9d000028809a0800cc71124c480620802d890019908030080187f133fd080220822ab700045c802408000e50a46648014564e240012079f780010025cf80008080098f0563988012081b18d00094c800a379fb000843d1568007e0800e210686ac82160829e7500012083661c62e4034408058970003ec80103138cc00620801b25006de8802408118270001a080240871b750001e88006144b3c00840834e4d00014c805a815db0001608011fb014394801832532c0002026570001608029f3006534800208001010908c08028080026511fe5080080800841003460800a08000d31b18e4838a027d6800240801d21000f90805025f0100042080044343f094823e0819583000b1081f80201600038080109d01c7b0806a059a9c006c08003e50315cc80020802e3700064080120801a69001cf4800c,
  0x7a6b8004ab69f84006407cecc0054058644007e08004d500754880380ca168002e080023903177c807813482c00120805afd004788802a080011508003a90164050050085e940012052e100004083d3af000138807a3bf054001e0801ba70039c880720806efb006f5c800a08008833d7b80800208004b100d99480361043b0007208055850004348028080018501563c80562faaf00024080096b001f1880e808007c305b75882f0080229f0060e8803a7dd12c006e08008e1c0c9b8804c03f21000a443cbe8006c1c4e90009408100010002b8824608001c900f12c8228d6c8fc0030692ea400448ea264000a84051000380249400018a3b4100016080004f08000651c776d0080081fac90010e4800608064f1000e488022080008b07da24802008149c50003d48058080079f00267c807a0800373020210800a1c50fc005a080098902f508819408cfc0009a,
  0x8000ef680fd8801e10000831cd054802208558cb000048809002197800022d1f7c005808004fd29f754802a02d3c000187a43f00056881cec001c08000ef032cf48002080153d0150688016390dd4005037fd14010c08000bf06ffcc817c08039ef0019b48070080041b102f3c803c08008f9002064800ca7a96c001854a80c007808037490214d480140800bb70982fc8024371b2400a008388fd0004a4805a0800edb0024d8806c097980003c1b7338034808003d7004f0880c601eb7c003c0667ec00300825435000144803647f598001a01e304002a273ee0008a03ee3c00060800493041b00802e1d6064008c08006fd47d0ec802a08035b7000788800c0241600018086fa6700007080360809575002dbc800c2d868400540802ba9003874802e0800eb902f898801a08011a107fe2c816608049550011e8828a031774007203973004e4,
  0x14cac00032086f1400547fcb5c003455674c002617c080001e08111710003dc8012d48fa000180e85b0002408220f7000208803c080391d0253f08046080016108004810276b50012867d8001e20800751002ef4811808082cf0039e481fe080147508769080980225a001660802eb701566c8264080060d002a54801e0949339000030803808020c507f5208018080645d002ff080240801bd109a3e8805a75f32c00545c8c34006608000a322c28080542ed37800640286b00036032f1c001a111cb0000401f3f8003e0b21bc003a0825bfb0008b880321e6fbc004c0683ac000c14afb4006222bda000a0aa80e00098088db0022895eba0009604185401863576f803720800ce32b2f4c800602a008004008005b3017808806c084deab000120805a08000b5030c5480428e1c58000c0800dc9024db08014,
  0x1a17d400260808a4f000368804c2961600024080013d052c988062074ffc04ce85bb48012c11906002c4034378003408000c70471f08042080d28300221480240801d23065f34800608005ad1a1378800e0bea25700000480400801d5d0051e480421147c800063f465c000e080094d065230802208006413643ec8074080acbd00029c801e2013980006107c8c003008012bf01c7e4803408043cf01e03c80840801ebb0037a480020800f6714ece8802e7fe7d4003008031db001e6c8060080e9510000fc801260b2c8006e700c1c003a08002830a10b8800c08054e900558080420270e4003837220c001e080b0fb003a30802815f300000608067cd000a8c800e080064d00b528800a0801697027f8480e0aa9e24000408303a3000264880412795c001e0233b8001e5d836400428771e800360800239076e3c804e08001b10a3bf0806008002090947108078,
  0x80069d2374088054080034718621080a80826ecd0003c080bc0800c4100eac8812608152a1000724811e0dcec0000603092400b04713dc0034080016103167481e80803a5b040cf483c008043370019dc80961c56100012080106901562c803cbfc384002e082b3370000a8801808001cd01b0d8802a08001bb024c0c80122b46d0000602363400320516e0001008322970003c0800e1393b400465bb1f8019814a2e800140801a6b0096408454080219703c438802c08004090086c0803a0800ddb0036fc80a80806ddb0032648194321b9c00b867dd3c012e6a2458002a0442fc004e080139d0b7b3880220800f17005bec80180800a57003fcc8032080221b0ae0408046097f14000c08004550a503c80020346780042080160f02b89480ca080467f005a0080080832ad10000d0801e119f24005a0647000028080210d0019b080200809ce9000cd08070080240b0647708066,
  0x200000543d604802c0810d6300037c8018619bd4006a0800fad09043880060801d9500f384805c057514004c021384003c5c79cc002498cb440012456408007a080076d87ad2c810c08018430046a480060800047080026b06f2a1009208007610aa27c8018072ddc00ae09ec46f00001080700800c250d86f08024082ba7d0002588008c5bc48001008053f5007368806e0823de500047c83ca0806d4f005958800602d21c03d408001b11a2f3480a813bcec003408009052acf24804a2c6408000a08000ad02a804803003da3400200bf5ccf000004801238ebb0007e08003e5004474808808009f70026dc801808437e10004bc813a080158333a060800608015bb0ad2c4800a0ab0000006165744002c2a127c004202fd08000408003fd011cd080140802069009ba880520800fef113604800891a3440022142d10003808054d101b880801e0cbdff10000048040080481d00c7d48006,
  0x8000610ddb80801e0801763000dd48096080022d00b748822a463a6c01980821b39000e5c8046080cfcd0088f8801a080074f35081c80340803707000a14800c080006563ee1480841c1544002408004fd007fbc80182fd5f4005417577c0084142fbc01d4080095901b7d4824e0de1600022082afd1000114801408010fd003394802a0802cdb0339e0802e080006708000a7075ef500200b36a40060080066500802c805a0800b11531770800408196e10000a880120802afb000e4c80a40800199080035904c09500600801b31000e9c805808029110240fc80a40346b4000c2365c40088080108500aa64801818fbf400ba0800101053ef8800e08300310000d480408e1c34003ca6dae4006008030e50005c4803c0804ce7000684800e088d97f000110803c0800a61020a6880f008204890000f88160080074f057918802c77f14006640801edd0ba018800c08046cf039f60801e0800185ccf42c8074290d0400160d8db0001e,
  0xa51cb3000010804e50bacc016c087aa4026a082a9910008b88060a330c800060802e9d06476480802589f4003a0802f27001d88800e081e5cb00013480300853fd10001b48024092eb6f00001c804608002b300d1588042080079f00d704804a067f60002208001074febf480c008024cb003bf48062080017b038cf8800c2ec3c000101a27a000480804e530213f080e6ac4a34006608016d90099588006081cc8b0000dc803008007f701e47c80be03aef0007a7c748c003c02ac4c00a28b0be004b00801087031280818c02874800046fb5e000840801b83001128802c2743000016080ab1100030c803208053ff0050f0800c0801a5122bd28809c0803299005a20804208078590003a4803a0800c5f00c4c8801a48ae34007008006fd00db248008099fa4000c01a6e4000c51dc24003408be6cf00002480060800d851951e0806668f124007e020ec8000c,
  0x8b7b87000030814407bac800060812ddf000a748024b214fc005c08007cd00a18c80a6080099b14487080200778d0004e0800641003524805a3a4200003408032090514c880140694100018080b1a90001c08028080029302d81080740801147000ed8807208000490d8d9480360b4ab8003408018e502f85081e81e658000640800be9014b08800211883400aed6adb801860d9f7c00f63732a0001208088eb00748c804024225c021e0e4080021a11151c00080800067225efc801c08004430054b4800602cf28001e07f014000e41d3a0000a08044510036b4805a4dd138001a0814a130009bc809a08000ad080031d01ad31002c08006530027c8802892f77800b603780400b808008db007e24811c4edf84000c0818e03001d14800a038f88009c08004cd032550802a0cdc2c005006956c002e14d900003608027370006e48122,
  0x8027c10a9b78801808009e30f12a8809e080013908004b101183500a20f699800c4080010704137080b6081640f0010848060080dc51000b8480cc0beff6500000480943732b4026408003d145f6248314080044302e2d48018080560f0004f4809010f3040046080078d0383b8802c080040f007400800c3d1fd8000408000a30c61e0800603ee1400380803b5f017e6c80940bb524000c08004bd003f848044c5feac00221b3dc8003820a688000c0c5710002810085e100078080540561d802c6287ce400f056ba5c001e0806b950003d080a80804f75000b20804608330af000084802a080052917460080429d040400de72c240003c0800a130662b88020083cd2d00012880180915667000038802a100ff400520800025080018d0c46e1026a0800ed500120c80300423b4006801d294005a08f5d8007e080009708000fb019845006001f85c00e241b9c803784691580024,
  0x80334101bdd48084329ae4050a08016130608d0801ad16fb40028080013740ce3c803c08002e7080031300747d00680824995000ff48012ccc1a00024128458004208559c70000c48004021c24002c381bbc00c00339d400b40d2c5c00068dc20000300a62e0002208009ad6f4be480080d09e40084082be2500061c804cd6e02400b61defc00030080030101c060800c0803ec9000578801e41da0c00400a23fc0038180ca4004e52340000de080158300f104800a5b2750004e173d0c005a089246b00006080660811f750007bc82ba080b4c7000b60851a0808551009e1c80140808f6500b084802403ca6400169d84500074080ada5000238808e080004f08001012158a5000c09873c005c080614b0085b48004080006b160584800c03d89c001208001af0a66388018080b7c10002888006089802f00008480560802afb000890802e0800cb9009d448096,
  0x82090300011c86a20800e4b00d9d0800a0222cc002c1a13ec0010080c7bd001c5c80260800b7b80cae8801e055acc002a030e0800520536dc002a0801393202890805a2a48b400306d09bc001e0800bfb64d0a080a205ff3400cc0802f4b0a32e4803653b0f800440823e990004108022080f679002394800e681d900072080222b001b5c804608002dd0a3f808084080296f04a928802c057be003c008002bd080050300e321027a08207e90012e4831408042dd002b3480040801ab101761c802c642c140004080249b01a18480260800fe9094610800a0800bc3008e448002a29cf80010058848015608047b101f0a480120673080024080003d08000ef07728100120f39cc00aa72af78000c0800cf100a090801c15cc1800020811b2d00022c804e01a69800340e1b7000080674e00100097560006e884444006a0802bcd01899080421a9f6402a0,
  0x200698003020f398005208016331ed854804a0805c47002180801c0807e550019688024080a8550003008006080008907c2fc800608006a105c0588008086e0c9000058801608008e1074d2480300800e1d042e7c80427b0df8001208002390231848042080005306a7a08066080026500bf04804802ca0c008a08000c70800119044071000c0919f8000c08000fb86d180801a0eda94000c47450c00be080b051000558817c616e40052805f6b0001208016d30061e4802225828800b001e48800b221d7c40020280000735da54802808002812afc9c800c9ffb040006080028d0e35b0802a08000290c1b9c806e0800aed012520808a08002c5008cec80460359400002080011921850480b408001cf012ebc8004080026b78a13480181ace2c003839908c00040353c4001a01bb3000280800665108660803208016cf0027f480a81ed2f4006a080021d0800265036d6900a43e49d0001e,
  0x3b61fc0024651c24002c136054007e080042504aa88807c08002773f26108006080e8510016bc8078c193140062bb787000b808007272a0ae080020800e95721c3c8394080090704293c83c808001f301761480fc29827c00ee0804429007b3080e00b73d0003a2ce7dc00143bc2fc00289058bc000248aba0007004224000624a75e4002408008f916a5dc802e08047390010c88024767eb0000c1183f8001241ed1c00020800c9528e6d0800a05a15c0002510998009a09696c001456ffe40016080024b06f27080180804b6d0082808008049ab0001e2dd9640012074b30005808072f50017a081080807a2d0023d083200583d00006080386f01198c80520807d09004920809608096a7001f2c806808035ef00329c834808006bb121bc4810801b4340010165e3400bc02368c003a08001b7016c388050,
  0x801a2f0034b0800602f0c40002c1ac0000124e575c001e17f120000c4a3b48005408000e902dce0804608038050016148018070764004a121270013c080004f02dd388408029a18003c08003d706aef08008080a4ef003c80806608019a31bbb2480340803daf0097148030080694f01c8cc804e08000e9080017b01e3f10020080c28f002030800408001b70120788038080062b00a618805a21f1240012080c22f0013c0804208017e9000ecc806008001bb0ad05c8040099cf8d00000c800e1492600042022e94004639e61001a4034c980018080235308d7088534084d0810000f0800c080b23f00b44880623a1524005a08000c1496ba0802a0ca19d70000048024021fdc001e3d96280070080748d016a5880aa2f551c002a08011d103a30080100c2520000e0804283006fc480c06f7ce4001e08001f3434eb8801208005e7ac2d9c803010adc4012a735c900006,
  0x27d58c00120800557072bc080582ebd500096080006561c704806e08086410001b8800408001f318b700803208de6c006402b47c001404bf5c000608001391f2f208012233e3c00349bb6bc004a01a080005e08059e302dbac8024080045db49dec807805c91c001a0800fd901d2b880d20808b9300206c800aab9d2001bc0867d510000d8804a081799500025480ba0801a35009f20804e5dee9c044208001850e6400836c01a5980018080191b005568803e080123703417480040eca9c001e08005d1004a5880320804fbb00056c801e0800727d4b3e88036081d0230005bc8046ac4760000208191ff0014748018618224009a08008e10353588006080044f02c10c8074081619b001094805e080006109c768800208004e107592c8028088fadd00003c800808001670322f480220694e00002080094d1f771c80780802f4d00c7ac807258ccb80046080fb4d00063c80200800ed10021348016,
  0x806377005b0c80241d4a34000a0807a9f01158080200484c00048a945d00010080e42b0002d0800e060854001e3153b80022099787b00000c800c02d7bc000208054f70018e8801e080263f00683c808408027af00220c80580938fd900002480084762c40070080013300c45c80fc847be400fe03a00001a8080a42300e9108218029c80010e02822c03c4080443f025c2c80260800da34e7cd080280801c2b026ac08012b34e64002008b958b00006480281114bc003c554934003e08806f50000f880660b5654004203be48000c08013bb00187080768d570c000e080cd97006898806006a298000408010c901e8a080380800cbb02a350800a080246700b2d48018207fe4003808000df01250c803a0b0da8002c082fe2b000070807008105cd003db0834e080564b000b0480a40808d230016f4849608000a308002870c2e81009c126e58002617ed9c000c,
  0x803b9f000428827c08013af0130308162080179500185c804e293150000c01f31800106c280800540860623000090801e47b854001208036bb000a5080f8080025700c38083ea449f4401ce0802615001730803a35e134001e0328200018080b8c1000bd08014300e68002801db3800060800dab03195c802c080546b005e3480101000017992c94803e083ed7f0000f8802402c450005e0802fb300312c801239a7100036085aef90002c4805409319d500000c807208005d5005b38802608390d700049c8090203dc400040802ff5058b0c805a03e550002c080403f000958806a080015b0be6d4807e0800503004ff8800602baac0020182ffc00a20801bc5008fc8801e0803ba5000494804c34f8b4001e08001a305dc788078083b70d000348802c2012e00040197ca0001e0801b5900132c810e02fe38069c0802429000690811a22a3f40008563f240018,
  0x27567800a2b2561c00a8080065507a42c8154082a0730000b485768b440000369fb16c0026028ca8003481c5a000123a4b5c00500b41f40018080061f09bc5c80040835a7100009c80140800a810bcd1c8052080c065000258805c0801cc91a08a0802a41f59c007208004e1039b78802e172dc400620800ed10304488030087c729000028807008427d5000048806225876c001c0801147061eb4801a08002a100c9e880b808331450001c8809c040b30001403573801de080380b00177c82f6080109100992084540806ee3001c08802c08977cb000020800a08017b90424d480020431a8006c080259f016d30801c0803b9b0027d8800c080009d8ac8a080140e41a8006a080ef9b0032c480181cef9c00120800d8b0b7390803008000591c8c9080740800d032bc5b8805a0800a63001a0c800608032e903b038801c0800347005f7080180340200042080f47f001cec8032027a180018,
  0x80025f37273880fc6d9950004236ea9c01d00cc89fd00000482325cc7a801021f17e400e408091ed00c7ec80720812db7000108800e09a12c00640d239c00200801ae30020e4804608009e342259880020822769000cc480120800bfb0e3f808018080eec9003d70802808001cd04bc008072217a94007408010af00368c8006035bd80018b08cd8002202517c016807350c072801e6a40012507230000a080015106e07c8002129058000405a210001427686800040cd920006008002ef02a1e08086080305502d9d4802a8f2a0000040800c5f0fa4b880080800277a950c8804618daf40002065698003005cc6800be080130d14e20c8050029ca400287bfbdc00440abfa40030080062b47e0c480240a76cc0004172e3c00200800aa91a674c80d0118ddc00a221d1d0001e807ce400e6,
  0x87c2490000308056ada4b400fa08013d500fed080c6084dfed00033c80500803a790053e4802a0802141004e50801c08005db00a9f88020080b50d000248801c0800a6f466bc08024080041b086b08803c080008b08003f1044101002a0bb7c400f84d90fc000608001eb0e0870804c080042500b0b8801247157c002c080ed37001064800c08009770416d480720924e00262080061f423ef48318080dcdf00119481860800e8f5f7120802c03fd88001c371cd000020801a2d0b52648012032608004811e5e80076080036d0435fc804406c64c00ac971a9c02d0080a32b00432c80080800ae50090748040080946700024c801209165e50000188008080017f0565b8808e08001df04281c8014088984003c042f440006080469d0090208018055fd000280e8e600080c27860002897b7b00002055c6400c4080363100426c801433fadc012608010b10331708174080251907ce088010,
  0x802113006abc802a080033d0bc610801224774c0132cfee9801020200f4008008008c30055b4803a08001f7016e308056080031301099c802401c8040012041c6800060806439004f0c80760800cc70042c082fa05790c037e111f30000e0801b37064f4c80420ff970004608058a301ab1480020271a000542e5628000a0853e1b0002dc800e08018eb000c3880044b684000260814dbf0006f4806cdb82e40042036bf8001e06d5f4006c082fa3100086c8012080420700d8e080226b415c008608086ef00d1f080be0800ab5aa334c806e08010790926c88022084401d000114806e10000b501859880a008b0a0b0000188012080833300722480322104d00018bbbee000541af4e80588050db8003a2df7d400260c41f80012026ce400220803feb0008408012080010d99a5fc803608023830175b0804a5d5a74003c955454000a,
  0x8001190826388050031f2801d408011a10126b080640800c31008fe8802c083281f0006508112080a9fd000a2c807a0812be3003278802a0dbf34002a080510b011f50804c080080f008868801e036d44000e0801ad50cdba08040cdec600066080fabb00012c814c1c879404e008010734a9ffc800408022a300948c801e35b42800f6080010f1179fc802c0803cc70004dc8042080016f1bd5508028bc62e00026080618b000fc480062e92c800540800f25190a208004299ad80020080f5fb0000f8802808002d738e548801e080055100d56c81160800ce5003620806a081725b000eac803608173830004e0803208178af0011ec8028080f551004fa48060030aa40054187254006233f40000dcb13bb8047c0800b1500169080100800757127470801a080316100f334801808212db00073c8028049734008c16bc040030249c340100081f5d9000594803e08b9c6b000028808a1ada940028,
  0x80d7b3000170815c0246f800580802ce9004f08800c07887000500805e0700fcd0800c08018710064488010b59458003c0dc380002c807658024454c5a003a408052eb005e1880100806421002c88809008005bf10672880180806c970002b8802401a6a0004a08006b90754dc812c08011810015bc8034081b46900030c818005a324001a5f697800c0467248001c01e1e0002008028df006620801606054c01807bdddc003e049b88000c0826c27000620801c0800641042a68800c0834033000090813821d62000088ff410001e0693f400120eb190008a0800b9b02099c800c08002f5343e7481020f0e00003408054110058988596080800300187480ac0c87cc003808279c000a86ef50001a37c34c00a0080bbc00260800aed01721080de1f35bc002810542c00560829b87000118805e0591240012,
  0x8000bf256fc080547985c800fa3020f4006816082c002a0c6e80008a64e03404c8080aa81000ed48250021a44000610ce30000209718ff00002c8016080163d037b00808001b20000060241b4003c65fd34000a092aa8002a080130700ad34801208007bb4e285080500800e757318d08112080080f0036cc808a080019101123880f2052aa4000a0800bf50020a08024597048005c9a9ca000b808048cd0143d080c6655ddc00620800251014960823808009e30090f0802c1d366801140807f31001fd08066080023901e974839c1d516c009608012d1002cc08010089ee0001e08011f503a23c80489357b4001a080175d1baea0804c0e0568006c08ee6ff000030805c09bf1ab000008803a38c1cc0006080275501705880240801763004950808c0812785000d18801e08010b100182c801c0d74fc0002080010d0f34a080283a0ad00080,
  0x80d5c10061f081da092b84f000034804666bcd0002a0803be102c0c480d208002f97e4b188050080016100cff880a2a37ad400280a6377900000c80d215f8a0001484a2e800e20801387024fe4806e023378001801bbc8004c08025f7001d708036080cef500081c801e0328f800840801979231660800e080085302be04803616c898000c0801003002840801201d48c001e01bce000ee080102503c12c832a037050017c08000473f4738814e01e18c010806495c003c078fe400384d36e4002408007bbd003f4801c0818e8300078c80361fd0e8001408002a52400b0808a1df27c00d0034a4c0050082864300011c803c081d297000a9c807008003291af2d480300802ea5000eac800e1717e8008a0803f6700044c807206341000180813895001fc0800c080003d07ece8800a0289740068080577d00d654803622fe08000a0807b7100d74c8002,
  0x8004073092e880181eea780002080001f0bcd7c801e0b6d2800b20801f1b0122ac80600801fbb002d54801e08007db32e9f8818c080011b02c790817408b1e8005a05190c026408002b300eb2c83d40cf70c00360800cb5228088802a03785c002208027b90350a0801a0802bfd00350c801c080027707ca04804a26cda00048930730001c2173c800080a1ab8003008004a30f53f8800c08013c3015590800c068b88001238a734005401c60c0028795e4c0050080064d0f42c4803a08000d38347688060080031301f0c8804a080730d008fb4800c08172a9000614802408041ab0037b480582e3734001e080c55100040882ea1f1e24004002a78c007208000c50135f08008081b4d50000a0801e08009490051a4801e082b87d0001188160082101d000a98807a0eb75c001018d224000c080121d001b9c809e080004721f70080d208027c100ab7c814e08000d301b3c080c8,
  0x8007cf0b5800801408006175fc998804ea5711400be0803481024840805c35c9f8019e080058f7b43e481440275d4006c0800959001c84802a0815fa700231880e8080035f00ad88839213f544007e150e9800a0c4fcc8013408017b900638080609d34c00022927114005c0802443000efc80420bd4c0001c2de838001e0831d6500006c807204f7280002061474002e0bbff800545729a00042080038b003f84801e0803991041be0812c080a0610026e8803c08008db09ebb080140800f17083c9880280e1ac80026a9ae6400480800c9d010234823404aa6405820280900058082eb6d00012080788001300044084f13b0000c8800c080be8d004b10801004bf90000203e1ac00040812640096097cc8000e08001e70913048010080273701220480380803335000ba4800408009850b21f4801423000c007c085e9c0006,
  0x834de90000608036175404000608004cf003a388042080249b00099c805408397f9000084806010000676f0a2c8198076c7401c80800de501a99482f408000c726fbec80aa03bec00048080145906a0108010080015b080018d069b71000c0800fa702b90880020817177002b04803c081be2d001e1c80460807a9300051080020874b6f000034801e08004a300bf30802e080016f3853ec805c024d040012086f0e900002880dc3dfa40004a08032ad00750480640a1ce7b00000c806c0803139004a7c824c05dd2c02060800071125158807e1b316400280801bc503ccb4817a080075100514880d8040a2801f80804c1b0275b8801e0800649763fbc804423837c00460814c9b0019c880140805f95000b90804e08005f344c4d4805e081b227000dc880200824551001268809426d2d00012080067f004e0c805c04d20c00102ef8b4009260a5b000420800b233acba48030d82a7c000c080008318cc3480727b8cf00028,
  0x80843b0021d880320a49540052080004f0800137325e61002a0801d87048804804202a408000c0f98d0013445573800242c78800022069b1c001e03c300003607b63c005c080143300154c80221bf3d80020028ac80022080123700606c804208064390101d0806c2e8ca800ae039f2402540802aeb00a64c843e2b499800040802d4908379080b00801b83001430807e080028791e04c803a0806a2b000ae0802030002000640800313030408801208009590a755c801e0806d6100493880de05d78c00802bedc40018249ff4006c09eacd900001480041bb1cc0080b84bfc001007077c001e08005db01cbf0805c080a76b002878800a781c5c0012159060000c27607800aa080298300094c800409b5bc0026080e6810010a0802898df90011008140110023908150080032b354ad0801e05cfbc007c3d0a64001e,
  0x69abc00d80800acf2f850c80062d4ed8001e08024af00072c801408012bf001ed480240807a5f00044c8018143384006a080273501e348801e0800f250254f4800c0e205c00422cfeb00090180000db39a90801e099e64d000024826c085008f0003748186080016f0193d080100a6e3000244d73d8002408014a10097e08008080408700079081420c0ef400080800a6712a36c80160800223080023900d8910018080007f080038f01c921009e027dc400d208004c70946c082a0081757300188080420810bbb00364c809602693000223911f400ba059ad80054100000b5e6350c00e02e94c0004052974005a08000b508001c90e3dd900300817e37001f6880ae03b64c00246e7d14004405df2c00660d084003a608002a1080075100aa1d022e080015d02e39881be081908500083c800c08022090018ec801c58d1fc000e02cb90001c1713a8001402b7f0004e08039ef004ec48046,
  0x80122922c434801a34ad08008408039950095b0823a0800fa10017fc81b6051f1000487137200028348a50002a08001fd2253cc80440800c41001acc800408004ff00705c80421c9878000e0800e7d57c29c805802399400de1c266002c003b62000240812dd30006c8802808007d32d0dc8804a080417702d3ec8004080568301224c802a0bbb18003c0800a312abee0801208008ad0f42fc803c083945b0000cc807a0801ac9005390802202fe8c00920a1966d000008838e0a0ae6b00000c800e51023000a00800f9500d8f080c008005c9736ef080120801367284bd480480800f4f00ff3c8084080161500edb4806208165f70007d0803609ebf4001c22abbc005a08019a9000be8800208025ab00a72480540287a401f8080258d03611c80ca080079d670d28800808000e90800161024b39006414cd90008a02bd0400502000bc00340802cff00050480f808009f7054c7c836008004bd06b8fc8058,
  0x2f458001205bb1c0094080010d85ef3c808609d52bb0000108024198a88007c4ff410000c0800ffd0014e8801e08412c90001d480263a6b1000102b3e90000208029110667c4813e0833773000070811e08005cf06f09c82100800821097c2c809e0800d557cf0d88016080d8bf0002f48074080120d0011848046085297900022884be0801faf00151c800c0804f7b00db7c8094081a9510000e480f2028b0800a86a1df8001208038cf0127dc801c0800fa72cc904802c027d0c002aad45600058084b5750000308014080062b0075288024020180001608004bd0a17fc803603ccd80024080003b852d20802608003478e3dcc80344712c400a2080008905c17884160abc1c0046080008308000e303e1f100ec01e09800e40a11099000010803a080016f04f68c802613c210004808275b100050081606e5740000c08006f1301d88800605f1cc0018086c3400240802eb10004ec800c,
  0x1ae50000e022e04007e08007d300561880f00800eb1005b18807808000bf04e68882ec8d5970001a080e61d000224806a08023bf0ff7088068033bd800a01c9458029c0810b830037408058080393d032370806208013430080ec80040803e2f0016a4801a09df1000640800f0711c1d8802c0800fad0035f0800a0801fd300d74c80300800b996cc21c804e08003470061e0803e08003f11e259481420800c95049da080980802e2d0049d0808a131f8400e408004935c2fc4809a2209e000b0080becf0085c082ca13d074005801d544004e082e06f0009608018029f70004a568ebc00160435300018080009d030e40805a0834e1f000084802475948c00b4080026b01df4c819808000e9085134819a0800ef90956188054083019100025080a66bc2bc00600800655008acc8042080016747874080720801ce1006d8c80080338b400160827c0d0002a0801e04fbfc008c14036c0012,
  0x341fc00ee12bfd0000c04fd58005a0876aa500003c800204e4a0007e100006d348044808208003295fac608084080007108001c1047bf9003218b53c000a08019c7002b2080e608002390fc92c80220800815704d90800e01cfe4002421211c002e080260b003cf082e4139d68011806c7c8000e08006f107fa5c801c4b4dac000210f3400040080017f00ef4080320a6a2400de86f920004e18988402860800e351700b880ae08002c571cbd480721780080012c4fa7c00624470b0006a5b1a8400380800b5d006d24804804b9bc00a62d5790003804e640023802eb90025808008530788a080202fe8e0003612650c003c0a7bb4004643893000b016f690000a080099b002a84807408001df080023b05d67500e4081a53d00032c808e080006b08000a70293110020ba2470003006bcb0005208070c3001cec804e,
  0x2587700058080000d080006b20d00100200817fd1000a40808e8588f400140800c8310726c80240802a5f0015f48028c5612401ec03a56c03de107f10000211864c0144137ddc007005fc1c004a08003a12b10f08006081056b00067c800a46f5f0002c0806f4d001148804c08012b5005dc0800808018b9112ff080546ca4180010053748006ea925e4007208198e5000098801204937c0078080156513432c803a0520e000563c243401124d95500054081f9430006d8800803dd38004608004819bbeb4803205bf18004608001fd08002950487ed009e3804e0005a140bb400402f337c000c0800ac100546c80b408014a104704c84a60841e1b0000e0806008009850024e08298080007108001b7025831001a08006fd0083a480fc071aa400460803cdd0206288012137acc000e09f6bd1000008802e0800c7702699480840803e41004cec8026064c58001e,
  0x118e2401ee080571f006e1880240749f0000c08005a701be3880160800115080020900d6a5004e30b61000060811b31000234806005bcbc00060800095080009712d0690054089abe900003080a44ef7d8010008009434f54c8803828c6e8000a0b6f94002a421650007a08107ab000124801e040de000dcaba5d801da042474003c16a43c0042184518010e040734000e3aea40001e0804831000824803450b7ac003e19d4e0004e0816aff0024a481ea0805c8900069082f0080325900319080340801a35000af88050080fd85005308804208441ef000244803a0664b0001a01e7c4002e08256130003c0800eba551c008a08003e500af70801e08007eb0023ec80de466b6800420808c8900d19c803ab7e0a001a408079cd0057788092412f0c00060800bcf0030e8800a181b54000e124e280030080017b147a88802a080269f09f47c808a,
  0x2a6e000641000011acdb98802a0803067004d1c801208010fd1f9020802c03d5e8002a7a803400043d22c4002c2fedfc001208db30001234711c000a28e7080002104b5401661d4258007e04928402ee08008ad0054f08414210fa8001401de0000420807133000e3c809a72af98000e080089b0026e48010081c6df0004a4802c0673340016080158f306a98804408000d3040d0080c4080007103d2a8800262ce9c001208073f3004a30800c08096a10018888048059db800108bedf8005414a060006c29dee80002080006d0800137035c5d006c4ba334006c495704011412935c0004080f4250024e4801464dcbc000a08051f50023b8802a023244003232749000d208057890025e48096375be003ea85d09c012c08042070011a4801c38421c0054d9368c0060080019908001c111f01d00f0,
  0x800823080508802a0803a1f00b34c80020806917016130800cd2b9d8007ec42dcc001e01d380003c66f7d800180800283146df8801208052c900cd548010080259f005cac800e0368c8003c0800043042200800c0802441001a08807c08140d10009f08054021fd8004e27cc8400c808200b300085c826a0b2c480060a4982801bc0801b25000fd084740bc2480004080010762e32080420803ea10034148060061e0c00140737ec00120b977000a808403c7000140803008003df083620802272abfc002a3262f8001808003590abbb8800608308c300009c803615c06000241ab398009c0801169000d20802a85740c003e08013f3004fd0800408bddbd000018807202118c00243684fc006e0800e950227c08298520e3001d6c32ee403ea08000c108002410b02f100581a44e000b4080009704bd68806ca8cd20001808052090003308068,
  0x80157f0221688034080006d270e70800c310968005ac2a12c00146b98dc003085712c006c0c0d24002a25e13000040802a010081188096080028108002e7011d2500c2c7617801b0021a480244b572500018029dc00132cbe404000817460400247f8584003a08015830ab330807a0801ab9001cb481c80800397396f5c80521dd3a80038080625f0009f8802e08014cb002244800e0e5d000042d3957c005e080045d3cf0c08036081e7eb00009c80320800dd5001d308016080356500be2c80300e3c040038136cfc00220800a67900750804808001250145208054080ed370014e8801e081c79f00024c80540800e95001c8c803c0a5ef4000808036bb005b0480ac082337100042c806e89cd2801d808035bf043098881c0800029080032b079d11001408132af0000c8800408182710000c0800e20243c0010037df40006080006d05ae8880843298500024,
  0x800abd0020c8809cc81d00008808000f10654f0800c0800d55004848801e3ca3ec00060856fd70001b08014080900d001828802403eaa0007c0d2be8001e080399101a28c8086080015104a8a0801208121f7002cec8070045d74029c084cf2b00008c822608002bd01d9e88030080634100097880420800511002dcc8018088d04007e0902a550000188032a0345c032e080ca0900040880c201b89c00121f27a0003c055078005a0717640046080373f02a288801e02169c000805b0b4006a97156800e61fa80400120829a0700006880a0080856f00f5b881e07fe528015c0d3c20008408098e300382880e690150400160803cd1001da0803c08000ef02caa8802c0826beb000d108018c9f460003a08000e3012c3c80aa08019ed084e6880640800bb7142e90821608006f100368482300834cc70000ec808a080028d00d310801c0818bef000168802c080092300c6e08054,
  0x61ee803e40849715000370855e11ad1c0030080100f3946fc80101e7824003c52299c000208003e50c3a28803a29a8dc0036080a3e7000d38804208ffc400200a1af400300806371001604800acf612000140881cd30000e880101751e800620216f4002a080080518e900801c080065b00295880302a1bd800180beb4800360802ba3012654800c0802acd0834b4803008249070000e48048bf598c0036081f80d0008588006080201b0251ac800805924c011496ccac009613b008008808004eb0208c880b4080142101fb30806c081288900049880420472a400ae080092303fdf881765ca16c00820801cc9001c08804e0801e4f02e4648008080158301f48480460800c5b001ad080ae0526a400120800c91003b1080ae4eccb4001208005a70095d0806c42448800f202edb4023a236de0005a0800bb700d0e480a00801ddb0017dc801a,
  0x800c1109c958803406f84000d20604a40150100002b46788c81a6475730005a084d4e900016483ea1c5b780010080115f019a28801801c7b8002c09b80000223e046c003808512e100005c800a08015cd038e3880c008018b3047dd880a209d15a700000c80021dac100082570c3c006c08000bf0149948008159eec00540fc55c001e0801f4900cb6080040800c5f019f988050080393d0008d8802e204894004222e4f8003697907400ba0f37c80336080017b00d4f4845c28f98c0020080004f31b76c805808004a900849c800e08d2fdd000088802409dcc0008208000ef02a00c80180a8892300000c8048080008908001990327850026a47e30003008002f900b8108018d35920002e0802831093b348036080042d01ab38801a0800989001b1c8076189468001a3c79fc000a08002958f277080080803d1b03a7e08042045e7400ba0802d610067888078,
  0x8007612f7480808a03432c004e080e4b5004fb0800808000a33496c0801e08020690041a48090932f3c002e08057d100082882ea089910300001c803631f1f80036080337f00519480065384b000b808004eb0e66a0806c080017f08002d701e25900800802cad00ab88801819410800520b9f7c000608000ef0800313038ec901200802f75005f88810a2f83940012028b7000a01bebb0003e91763c005a092ff4100004080945a53b800f60801675000aa480180800713021e4c804211d408004a080467f017f44801e6d0988000a08004c713f73480b602ba7800a608008bd2718fc84220801609002f68802406c950009a6ffd44003e4109600058058650002c579278002808001e71cee58805a034c8c00f209ff54d000010800408001d300c88880b666c4fc001808b212d000044804211c038007c080016f07563080e4027438004208017412ad59c800e,
  0x36508006c43265000701896f00032080599f006ee4800c0801615007994804c089b1d700003c80200a60640118376bcc00bca03cdc004e080463900e1f88046080006b08001df0a7b150060aa2ca400060a55a0000e091aec00300801c4501c424806a167070015e08362c021c080d6af000a1c829a080474d001778807e09917cd000014804e08002a1007070802808004a345da4080241a2b780006081321f00021c807807df64008a2a874800ea080012509f7d480ce243028006a77088c004e08071ef00580880bc08016af01667080180825f3d0000e08108080065504d1d0801608007797c482c806808011590053ec806a08001a3053e80800c045618002607473400ca33a908009208c2cc900002c802e080103f033738815e08002dd030c7c8028080011b01992c807232a5e80048127c0801100b1c36100000880e408020c300f0a080fa0800259080038b00684d0216,
  0x803c6b01dee0800e0ffc4c00221d6400000608030ef0062f4803c080d1d700039c8042083bd4f000108801e08644b1000024801403aeac003a9280e0002609bf1c9000014808e04c30800244147b0000604d4fc00c2080064100f02080cc080050917096884fe08075070062fc819808009ef01eee48004807b4c000c08039bb015b4c801408010730010dc80782b5ab40088080009565958c803c083235900038480ae0806cb3000c0080801b95000010579960000e08020a104790c80e20800ec3027f00800c0803f8b0016f880120335dc00500804b0700055c8004080024b0107dc80380810f7300052c8022082518003e0802501000ca480be0b9fd0017cddb8e80028080628d0033a880420800359013434805ad25190031408050e3002d68804608301c700018c80504a96a402440745ec01321f977000080801d71102ce0804c0ac45800de08002e3017e448002,
  0x92d000002081c93d000de4805808002b30eb4f480020cfc080042080215900c2ec800a5f7f30000e2145d4003008d9baf00003480520ae63000c208831a90000c4816208107b700021884f208016bd01440480fc0808acd002b0c80460800bdd1f4460803c025f08002c0801d89003490809401d7a8007a87ab74004e08002871d2a9880340805b790014d080c808000a708001913066e1001c30e9e8006601e44400140800359289ff4804c044214003c1d4da400200853515000094804611d678000252b9a400820c771000180802c17037620800c080021d029bf8801e0be884004a062798007282896405880deacc001c02ccac00120802027006d3880121e07a4000208003a9085340800408120f5000468804408006470023b0803a08000c102dfb480680842e3b00022c801c08013490b352c80060804b590116888006081990300050480120388f8000c,
  0x8007cd6ae488801c102510001e1ab944002408848c900006c803c080014b01fb9c803008352f90004a480200808af10034fc80040802e85056124801808003f1390d5c804e0805e8b0258008080080028797ff008022bbea74001a04380800061656ec00ee01a2e0006e080157d002c1480060a1b18002e0800ae5008dfc80120398b8006c0801e0b0187e080303e4600002a0801d3500263480de02529000480412e001d608038dd0051c4805a084a16d000100804e44621c003a080014b02661080680801bd70020208018447950007e01fd5c009008004e1019cb4802a08001751c04808052097788f00000c80660800685002430807e2a27cc02282a3dec01520803e0000c08d230b00008880280811f51000108803e0863daf00004480720800b2901140880180803a87039d18803c38615001f66c53640054025aac00b40805bfd013f4481bc0800b6f06e694801e,
  0x803925003c64805a26ccf800580803c4f002928808408006fd0f37508036043e0c0008a3270c004207d270023e07200c0038080353b000efc84a848b28c007a10a320000608d56c004203d8d0001008098150002d080800802f81001070802a137554000a01cea8002c08001250dab70805808229970000c0808c08017b312bf1880160236ac001a081b761000488800c03ae1000100871e73000030802c08209b7000b9880a8080184d0212788004a0356000240800f4700142880080c48e8002e0801e7116e92480083781dc005a08002e7264028801c66b9d0001e0800e9b18faec80200437cc002adcaf6001c2080052965f924807208008e9037c8880240800871054af080580800b890ae300804e08001e71c230c8020104e6c009440bb04003208001c97dd908847419ab9000183fd48002caa6060c00522104080050,
  0x81e9df000424801e7abf48000415a200002c080a421000308807801c388005a9699dc002a727a90019008019790040b0800808003fd0042808004080008315904880c008011ab001ed8805002e58800060cb1c400121986e800a62ccd0c04fa0239f800646a1ca0003c08005ab0c7638802c0800af107b490800c10aa3800580763f800260242fc004e5205a0001608016d9055e2480201f6b44002808049e500564c8026080161304c978801608006d300393c800643e4e0004a03c22c011815993c003c080076162a204813207f5c000b03acee0007287f9a400060ba5f000fa08006a100bb14812816153400de080061f00fa9081ba0800d8106efac801208013d50054a88014080cf07001ed0800a8c3b44000c4c4274002608005bf133d688102081715f00076c8070098049700002481a408000b304e8ac8008,
  0x807d450034bc8018080078d109d948008a891b400a008052930029948044080354017208009d90049208120080013d5a882080200800029664ea0800c29bfb8005240eb34001816170c007e0b248804ca04faec009a08001330135f0807e080008305508c80de080010115d878806642fbf4000e060670002440e80800540fe3e0001807da7000660800d21003bd480301ee32400a20800655272d4080b882665000ce1ed70c00f0152a1c0018583d14001e09d003b0000088016d06344002ac8cec8003c082f1a300009080260af56400460800ae5018df8801208023ad09ff8480660801609002aa880f2156c34004608000b5018e88800824dfd801265a4f6c033c09a55c0346781158002a06b55c001e080044314d6a8801e0858a3b000144802408001cd01ce84802a1b003001ce49836c0008,
  0x8469e10001d48050080747b004ad480ca07a208001a428894000a0800e5703228080120804a0f007e0c801808020110196d4803e06a790006a080bf33001eb480120d3398000c08000650800377051361000e08070c30009f4808816722c002a0dc620002628517c002808005c91b7efc80a22d60c0034a09af6c031e0cb15000c608082bd0098e4802808001d3020b5c8002080079d00233080dc0a3c98000c08000ad08000df01d7c100182486d0003208009a9002c84802a08004b1027b78803408001854851f0809e08026830ce57c80ac0bda44000c081a9ed0000cc802c0804b3100094480a00be344005008019930261dc80a6089c0430000c0801a2293f40096080349d0028a080120801a23003094805208001cd01baf880501251380166080157d005ebc81d6154c0000f0080da5d007d20801e05fe84002a0c2fb0002a072ecc00120800617043918800a0800c41014eec803c,
  0x802bcd019fe0800608070570062dc80fc080378d059c7c80020fd538003c0800bcf0061a08006080811d00172c803c080009508000d30296ed007e025060001e05d404003a0800b9922c350802a8c9dfc004e070740000202bacc000a0800191009d68800603fa5c00260800b930419f083220800d8d073adc805008249c0036022a000072082c8c30000bc848a08067bd0002588020106b3800785c39a80042080b8cd00097c800a08000b30c0fc0809008e020006c3c2f58004a0802527003c5c80044aef74004247230800248f17e0003e2f3a2c003c11f1f400345bd274005408007c9171dd4800e08069b50004c0801208013ed005d5c802a080087161d9c880e883daf8008009beeb700000882b83e7418000adc2744001a080d3eb0023c0807806bff0018680a2cc018a080058f0b2290815e3ce5940034080684b0004ec8048,
  0x17b0980008080006d156e68800c08003f5011cc0801e0eb60c001e08085a50010d88012080751f012c8c80be0800043688ff8802c0801c8b08a1d080126dc22c00340802c410009848012080e525000f6080083565100040080c9530061b080085800002d036dec01c0800d5512d42881b8039d78013e02158c000c0803fe9000a64861208002bd0069e0800a0803413001bfc802c08018351304ec8072080439300b4b0803a0849b110000b48018080654d0028d48024080058f02f88c80b408404650003fc8018642b4c00380f4b1400360363b000040804be3030648801e080085d0ab294800608000e5035ee0801208070e501284c802608024430106308012080474b00197c8066080c277000140805a3332cc001227eb58000408017cb26e560813408002dd043a08800a0260ac001e0803a2b00052880082d26c800400803bd10005888224083e5ed000050823808001b704d9a0807e0800a6f0548348056080037103ced880ac,
  0x8001b10271b0816e01eedc001a6658a00016d5ee1400320f8710004e081bf730004248084081428b0005d48096080015b032f8080960b9acc300000480964ccee800a8038e780004080817d0100508074080103f0bf798801e71005c006403ac8c0096c294a8001e080095500279c80202dda1403ee050a6000a402d4b8000672674c00340c0684006e08134d7000118805e025bcc01440804c5702fab4800e183688001e0800ffd0bae6c802a0804be5001a08801cc11760001208038710165e48026401b10000c0800047103da881020807ded0057dc808e10000172a12788096080052f002bd48008031cac00166072f000622a615402020800ddb2ad00883e409db0003120756e4002644b930005210470c001a080121f000f28801889c4b80012a6841c003c92d7dc0010080043f0339fc8072,
  0x8080e1013460804608020a1013104800e082925d0000588076c17eec00f8d35de402349edebc024a3c25e0002008268d30000a08040080024108002f5027361002c4572b8000a322524000e11a6080064080010f0724508030080031d006bd0802a97137c00960800067070e308134086c2f90000c881a808019fd178e1881da0295ec001a05f77000780800a75106be0800aaa5284002408003c708007450060cd00de0e3298000c082825f000210800808016e50233608024087e583000058802e080730300081c8104082b0cd0003bc8054080037704f6e4800408040f700323480440802e3f000e9c80460800049080007f1c24b1006e08012d1066544817a08001eb066ca0818a08003012a003c80020800c9102c1e880a0967f6801c8080006d13cd88811608037f30015d48082179ef802940800905400c20800c033c4800e4061140005010142000540801319016c2880660800035245abc80281d61240036,
  0x800257a07310801e0804f6702eaac803c0800071030e3480a8080181d003a5c801e027510000e709eac003c08014b10030ec803608062210176f080040820e97000318802a08237290005f4801e080481d021a0880080258e800a8080835d00bf68801801d5b8019801b0880076629b5c02480a3eec02f801b72c02e803c144000c08000a7034134808408002e701e1bcc00601b33000184d778000300812f490001e08050080017b2a9680802208001610e34fc804a08000f12a1028804c080015d00c090801a23af8c000c03fed400300c6d7c001c0800acf04e3e480cca68804005c04ee3c000a08115a9000198803235d50c003c02bc5400060546a0000c08028db0008d88088081c6d50000a8800e080015d08001c9093e8d001c0800029080017f0c876d00f00844d470000b4832a1d9bb0009808024410e6800801e2150bc009c2573a400240801e0103248c8072,
  0x800611008d9480f4798e1c000808001b118f31c800a9cf888005001f388003c75b660001604b4a400a8080148d005c1c800204ed6000060801f0f01c36c801808000c708002bd0a450d001e0808a6d000ae8801c081b1ff0002d080782a1d4000780800853019b90801445d198001208501c100013480660801f9d0011088072081282d00022c837808020ef01263482a60800a678f36a8800a08022e100189c806c080eac5004e9c8078123e1c0072100003b080328808401d850001e080011955f9a4800e0559280082080008b08f96481100dcb7c00400809e2d0074ac80240800ddb0129e4800e080074b23e450803008002ab00ac70801e080cb3500178c80d80803ec50126948082080c5fb000120800ca3d1a8003e100002f19ddc4801c0804ed7025fbc802a0803509000480801a59c02400460802f570312c08084080030500caf88084030d5002d2080062b0340fc846e080179503d510802e211dc40012,
  0x8035e70305b4808e0a1e3800c63dcdc40008080108543cccc800a03ff48000e04e80c004e081ffe10000708048037b80001ea8fc5c004c080394100a08c803015a164016858f02c003e08001eb05c800800c0809b2f00024880ac0d14f0057203ddbc0064087311100015c807e0803daf051498804a0684a4015a080004308003970595e100180800d0f00e6d0802a080645d000474800c0800c891d83d48020080108705428480220800277c51180808c080dc75002068807c08003ad1de0b0800c0801393050c88801a080010706c73c801ccd2aa40048080a60300029480323a3c4800180800359ba40e8803c38ec9000d208e6329000034805a07e308007208059db004eec80060899181000088801cb23ad0002008001cf3e7550802e080004342039c806810110400040e54c4047a100001108000492284c903960800dc9003ef480f60800833020910802069dd9000a80807b350002c0801e,
  0x4a8240012026048008404ba40000c0b03780060080110b01727880409e6568004408001cf08002770139a1006a08004ff1b02f4806e08001370460d0802e0803071083e2c800623b608059a0802d3b00224481580cd62400e8085c3a10001a4806c0806d730002c4802a080004f090c1880620817fb3001f6c80160801b8300e1788032d17cd4005208004090064b0807a073ed400120802e79000ec8805808005db6ead98807205dd740072052020006e0803a6d00410c8036022a180030081e6b90001b880160814ffb001944808c4eb56400c6027038001ece98fc008adafe88007c08002093cb6a080300800029080018d06b941000e080c15b0066348094447cb401a036634404c60800b890013b0801e080035597a7fc805009b4c40016080102b00826880fc08047830005d080144c7af800408f01780006080026956892c800e0d47a0006a080841100f4d480bc,
  0x808233000294802a0804e170363c08048088972b00003080060800c6d0cd17c800808026b3003d6c802208093430005d0804e45f204001208a477100003080480800511033900806608003a148d02c80800af49c00ae020ea8006c32710001f608056f30321b48072046170003e080728f00080c805443a83405ec0801327001374801803c204002c143be4002a080134f126f888022894f2400500800c2f0f4cdc80540802c41002d44801691d520004a35c9fc0006080064d047e0080360934e4004c08002d708003d101e565001e08005659c6e40803601b81c0030081b4d500069c80480802b4f00ebd481081bfe4c002008036350155a481b6080041900ace880ea0801c8b057eb4824a1fb0c001dc2856e8001e080138b001124804009806400423020e80024080178d072600805c0807079002998803a08000e90800269062bed00540489e40006080003508002bd0529e1002a1234ec0230,
  0x809c650008d0802408030590051a880142b89200042a1b00c0262065a480032091a67100001c8036081e1af000e6880b824f13800140801b2301ee5080600b0f5000ea01e9ac008401b35c005847be0c009213a980014a0bc2cc00cc778ce4004674ef38006c08000430800067082d71008408004e13261d8803008003b32213e8801212bbd4004a0818c5b000e308066080561702aa8481a80800c830014ac80421c92f00038080d0ab002e408030079c60002e06f81c0018082170d000d2c802a08021e500078080120b23440006080031d006ff0805a08028030016ec80080803cdf00836c851a2bf3f8001aa8f014000a080024b0106b080540809bb7000468802a080035901dc04803e40ee38006a04fd34003208067cd0007a0801008005995214c0813254789c012e7b758000060800a310d9bf4804818fe8400188c99540010,
  0x802b99000c90801e4d652c002007d4dc0046023b3800a80804969045558803235f68c004c080f92500015c80500800e590063348054097a0cd00001c812c08004fd007d84876e0800859ae8380803641860400280801e710baf848042080015d0a74c080060800a6f1a061c80a22da71000120802a8303c99c8014080056500c9f4805e0803541000468803c082ebeb0002108006082a33500021c800e0280d800e4190580002808023e30018f0806c080005908000fb1ab0090012707d3c00500755b400106e811c003c03e31c004a1614380034080061f00960080020a1d94004c0806ae10004d487e65e747801b20426a4000a19fce0002c080118d018d788022bcbee4005c0255f4007e08013071265b0801e1b05e4005201e1b00056511dbc001863c1fc000606cc580006080f6610009ac80180804c5503fd84804c08098cf0001ec8012,
  0x6a13fc0012080014b08001bb00ae21004808b5d0049c10a9e800bc0d8520004e08d4a41000064802208004e1011a008072526eb4003c0800ad90d833c8048080033d5ef95c81bc463a940198095640100000c8002843ea8003c080092b05731080040803167003d088038b08fa8003608570b50000f480463bf58000b00ae6e0002e4f03bc0012051de0000c08001a30128b880020800b7b009f5c800c01de04008a080096b001a48801208001370bdde4803c02865400ae0d8b60007604e68401320800757062310800208009250077748720212d040030564ee400460304e0001a24df7c004c342774007877c1fc0012080e1d1002a00803008028d9054ba0801408002f9013268800c0801aa70813e0804e08004cd086344803a080006b0347708066053034000808001a5080034700b23d002a08004c1013a60801801ac5000a801e3e00028,
  0x1f128003801cb68001e2da6c400a074283c025e080009d031ad08060080038b2f8d708090ba23d00024081309f001428806e027c2c00300801aff14f90c800c080040900701c80c0140cfc0190082e79f00009c80d26064b00050b364d000520fa6ec004a02bb68001008058f90006d8800e8a14a4002a080c86b0033b88118080300d011aa8800808003ad01796880488f0318016808e6c4b00002880700800aab006eb881c20801ba7001494802008131990006ec808a080091d003950805a0a92340058026a0c00a40805449000c14804e316388005805dd6800260815af10013cc837c0800b470026ac806608000a308004a301c429000202161c00180800e71007c848006416b88001008017cb070a58800835c468002e05a7d4002408021a10618b4807208000bfb5eb7080560804549007ae4812408257bd000e1c80500811b13000af480ca022ba80032,
  0x1f250001c054f180006a5ef04007e08005510038d081265014d400920800fb30301c080060834c270001cc837c0c4bb402be08015050144c082889ad7900008080c7bb004a60808a08028db01eaac8004080040f080048b003f9d00080a0f6dd000014803c08020ed0a2cc4801c08002f9011c7c801a0802beb0029308072948c440018080800f00121c804681165000020803f650020d4803065301400b20800223007968803c0814e9d001ef08002522494008203ab78007408002d70ee1c080360800515006b748010080245f059f7c80ec08150a700205c810261308800eec08244008a01f84800367f0eb4001208008e10e5d58805a08005cb002ae4807a080010108533083d2080465d00bcfc800a0800049042a6880620431bc006608001cd2d5bb881ae14c54400360801105003d20801a080517900088480341bf1bc00247c8edc00180812bd10003b48056d7372000f4,
  0x800191022900802801b870003875dac0025e08628e70000dc839a246ff000020800f2904eb5480b4c0eb4c002e082ace5000078802c0800b57008f30801203446c002e2312d000920801d8700e5dc8004082414300018c805608023590055d8802e08000ef390d1480120241c8002a24741c000e409df800360800e3525447c800a050598001a08006230ab21480300c3be4005a08001151f1ea0802e0821fa900078c800208038d500b540805266cc9c004469114400fa080135d113fa08012080023304a61c813808417cd00030c83c22322c803e406cdc0003408000470800067c4f249400c0627c000260aa8ac00340800b995b155c80380819f150016c4803610c45000c0099290000a5f7564000e5558000016080052f7c55c480020800b8900667080120e608c0016459a80009e306074007c08e17e10000248012031608005c,
  0x802af100ff00800e082f77f00005c802208001f7012420802c0c47a8003c08006d30e98108078081f1ab00022080240806511005e18810e080048101786480060bb79000ee02f40c021e26d688024003a958005e03693c0006050af00054020ce800180801a2d014838805c08005cb009380805403c1a80088156738003608003d10040a4803c0802c2f019b3c8008039c14006404ec5400d20800115066e88806e08006491355b480ee0801c3d0011d0809803d280000661c334006403fd5c001e080013708002e302fe51000e080009d08000a30bbedd00ac0821b5d00006c800e080422f002fe0802e9b8e3c00360800101cdf1e8802c0801e4f007fc0835834c4d000a208002b30d08cc80bc0802c570122cc80d60800df3001398803c08a72e100009080b6af8f1400040800d3d0015fc800c0c015c00861b9a8800301052f800300800fb5030f98800a08001af08002d701e0b50062,
  0x805da3002dec8022080010f030a0880029a649c000c4b19ac00940801bd900380482fa0800209247470803e681d24000a08081890075008008082e37f000a1080120805713011f6c802a08005950902088024080007106d07080ae159bd400841f417401f2da10e800a20807a27004144818ca27b8c0016032ee0000608001b1018d8c8048454b24004477017c00160800151040290802c1600e8004e153e2c000a08edfb500001880120800e57671c7c801803479400240db18c008c0801f0d061ae4817e08007130c0bb8828a09818c0016a3fba801461a730401d808005cf0e43b4806002ca6c002a0c95b800620895b2100004c8046cdac28000c08000611199a080080807655000e30800c6b2f880012085222300010c804c0800a9702807480066063f0006e0a99ac01360808d5b00043880c6096054003608002390c10b08198,
  0x29e3e00050081c17b001a00801e121c3c0078080018d080021d0c680d0522092430900001080848ff278013008048f701fe18815248a39c0066080003d080011916b02900dc0800293017a008042080179507704c8020080060d0085c4801e0800a9f1c6f0080160a8e4c002408145d90006cc80300802e3f001614805a080005908004cf0a7a49001e0800773011a548006029cd000082b90a000940806c7d0145c8803c08005bf59bc80802c907e08002208bb77100008480145ee0c4001002499c000808059750002ec801c080426100182480c809fb16d00001482ac68f3a4022c7d0c1c002ace3040007a0800c5b018eb4804e08006c50767b0801e08005b3049f94806a08004c739672080020802bf900c83c8082121a8800262906a4002401fe1c013c0691a4016a0800e6b42eeb881b411c670001823d1e0003008003d77137c0807208030ef041f1c806c08005db541b3c81ec3165e40050,
  0x807eb90009b4800c08005bf0080c4806c080032b0081e4801a080017f0800233011249006425cf2000180802291021a508168d952a0009808001c1080023901043100040800427c6ec5880b4080003d07d10081dc080fb2f00407881cc080009d0800287059cd100b00800281aa22b08048092b61100004081c8080021da143d080183a4600000a067e24005a20cf28003e0e8424004e0a8be0003a6f7aac0044082059f000d248022024f6000c00800511094260800e099faf300001c8048082f53700035c802803672c006c4d3a54007809ef6400420362e800540800241b35b30801e05f10c023a08003d100714082040801c13032ec8805649ddc4001e08006fb06b99080340815913000f48802408000f1079560800c9ad5f800860807f1300362c8010d99a04006608000c7018b708012081165100119480300800c770038dc806619dac0000c0a7b6800389ad708001e080092b06c3ac802e,
  0x38e9c00a80804be5028514802a021c4000340512b801024ad624007460bee4009c080100f2415d480240800869023e9c800409813c000616825800120820ec0018080224f0b6124809c080555100048c80a208000e914d9a8802c07b3d0008808007130079e0801208000e50657e4809c08107f900084c801e0802acd0217f881aa034e5401ce08002bd014568833e72375400120802cef001d3880cc29d820001e5b897c00121a9300020462c67800464051bc001a08009fd0080d880100801337000f7880080800bb731a818804ca1c3700078107580008606850c004c08010870037d48080080063d669a348028080032908003e5005a0d00a208077f3007e78800608071ef002a6c806608000fb15c63081140aaad8002075bc78021608000971894dc82040edecc000a0801241018240803008007cd07632080b00801615058f00803008005d1a5d060800a,
  0x8024dd002ebc8066116958006e58cc6c001808017330032a480ae028bd0000a24f7a401da08002a57403e880600801b5505f2c880a20239c403fe30b1880028913608001a080008308002b301e32d000401f7f4000808005951ddddc80180c358f300000480580c062400262e0f40000408000495448d88044029570002a542c2400600800e8703244c803c08008232b5f348030bf7be400166b8cf8006608ea64022401d8e4021a0571500090080046308004930049b100de1c48bc00ba24cc0000de08004bd03b904811402af54004808000430d69d4802a0807d090132788002083e14700050c801e080207d0039b880240311f000120800ad900359c811808009eb002304801a03c4e8004234bf5c002a080013903a850801c084b467000438805003e558008408003f5027cd08078a1f48002d608075b500649481b0103bdc0048,
  0x800e8f020a7c815608e3fd7000058820408009e30239b0804885c2e0004c080371b00b6b8806603834c00120803dc900e4a8806608012b33e6b74802008046a90009bc825e354e5000d8080a5a30042208010131dc000120802f6f04470c8060039f9c00360804d0f000450803e0800dfd0146cc80b208000e305ee90806608018a7033144805a080035f007530808442e0580024026dc000780800e7d3751b080241aadc8001a451a3c00160802fb30009488084689fa000ce08000fb84272c806c4f49d400fa232c68040a0801795001fac81361816c8007405b7b0004208001d3080026b00c8ed003a5ae8c8007ad0e22c002408137c900169480547ab43c01f2934bb0000a3d0494002a6ec7a80006b9aec4004a0800097037bf88030027818000c0806a07013610806a7f1a0c00ae08000ef4111e0803c080006b080018d0462d900600803d7901f9c88012,
  0x1b52c004206c628003408215990001e0814a1ec7ec0036081875d000120808681af7c00240828ec700047c80048f88fc0068080692900130c80840cbd8c00240801069001dec803a5fbcb000020800b57007594801808012bf000c74804c080007108002c504976500902c307c00440565c4007e08002ab08003df00d101007c08009a961ec788002566b24001c105b64004409bb8c9000014802a01fc10003a080082101e4ec822e080d433000420809608003a10065dc838409767400a2dbb4d800267e849400a208004a300b6a8801802ab18001e11218400f624eb4000400800239008dc080a495a6f8005e0801f99004cbc802a0528480026301dd400483bc404001e08002a109fd70803603a6f4006a08000890800095296b51000829b18000124a3404002a08011a50025e880100800ffb0794e880840484e0002a1137fc01f4,
  0x1e64800260746e400300802e37003ba480160800fb3003de0803208011ab05d99480308f05b4003c0802173002354802a08003fd025df080540804c1b000ff88004080060d01fda0801a2278f400880800611498e6482060800161016bb080162883cc005c0804465020f14801208458450001b88030080128f001eb8804c08003c7006c90801a0800c91007d3c80661e48b0006c2c6de8006656b1b4030022130c0192087f885000128802413fa80000a706e9c00720800125080017b01594900140800049080010d17cc6100a2bf198c0114080004908001c115a2350064223b84006c080045d0aa484801e08026c9001308800c0802063005a00800808346f30000b0806a04aea401b6080298f0059d080b408200470015d8801e0800dd30030b4805a080264b0d24c8805a9ea204005601a0c8018a4ce90c00a80801d71013ac482a8082e6a900094c80280801bf70052bc803010ba7400381096e4006c,
  0x90a4df00005480121c1ad8005a226d34003208011ef0bee10802213d13c01a0036c04009608003fb5050a0817406b4c8024626693c001036d134000e8d00b00022088cadd00008480540222e400d808197830007748024056094001ea60bf000680800d55001d0080ea080006703afc48016080032901ad00801208002d7392964803e0846a000220805db900026480b408003fb0146ac80140801c1900164c80ac02aa44008408030c700a38c80a2080067900abd880243ee8600018171030001208080cb002eec804808387d30000cc80600800151012f84802c07c61c00120a3780006a080002b08001a30ed4bd008c2c5dd4007e0800083655328813608036ad0156fc82b8054f9c009e0802345027080806a0802c390a7ebc816e08025e107a67081740800071162078800808001190800871012cc9001830d1480012081500b002744800c4d72e40012030d780028,
  0x7c3314000e04ccd8005e08011a708160c800c081a099000fb480aa0800cc7014d2080d20850ac03c0080002f080004320092d008a08018ad079ca8804c088230006c08009ef0092288188039ce801900800c5f007ea88018080059f28bfd8802c05ab80001618111c000e0800b2d001c888004590df000061cfb84003204514000460a4f96100000c807e1c24980018021e88003808050530020388042080032b0f9b8c80821f0950003608069f7003dbc807e08013430025f8802a03dcec04e808063c500200c8006080ae130013288024080a3310002308076a0859400e64515e8002a086f3950000dc801208324cb00010080040801981121f988044080017b0140508084665728001c21ce1000480800e210377a0810202367c00f808004fd004c3c81a40801e130270dc8070080035901fe3c802a01e450000658dbd400200802b8d00f5b48096083be9f0003e88016,
  0x800a8101c56084f206974401da08000a305af18800e0825c39000194804208404690005488018080363b00678880366533fc000c26a314005a042bc000280800a67018f30803801ec80002a67531c00668e9ee0004e08002230288ec802a0814fe7002c3080060800a1f00503c803608002c500a868801c36bf4001880800511391210809c0278a80004059490001208543d100005480300f34bc00201d6264001008007095ad554800e575b90004808220ed0000e0801c038e38003008000970336a880120cfec400201dbf3c033c0415c4021608017a52026c0807828a33002260b2ecc0116081bfef00192880544d4ad000040801bd700175880420800b8900f66c8014080144000a0800e270024a8801e0800e2f0022bc8024082f0590000b480541912ec004e08008e1092be080085ce8b00028080147103b4c080d40800305009db8803a,
  0x800e59005c98807c08015410663c0804e08000c108000e320b32d004a106cd00018021ce00318081435d00019080a008031ff0053708048038fa0001e080900700024c800c214a0400c2080027711b64880660800dd30cb0fc80ae65d020000403f9780006913ca40018078ffc001a0b6618000459a12000f0080016f02b080808c0b1ce800cc02d470038e13e9b400240c2f64008c02d19c008404872400dc0800107b2337482c60900d4b000028802808015bb04fc6880900801dc5023148808610a6b4000c0c821c003a08000f145ff008006080bc41005c7c8018a80b7c00020803f79001cc080b8174c30004208005cb016a94806210000530e2d4880707b856800200b17dcb000008802808011c31aba2880020b3b0c000a08032a7005e8080140d691800460878ee9000024814002534c00880800dbd08cfdc802a082f0450000a88084,
  0x915650007c1334e800840318f0002c08050770009e8802208016d3015474801e2ae8f800d4094afc100001084fe080051b01ec7c829e8a59b800068ce3a40002080044f0afc5880a00560b800440801b2f001160800c080052f02b688808a5d7e5c006425391400360e6940007e082ac9d00009c807208002f97e56a0801aaf825c003608001eb0c8bc0803a0801bbf008124803e093b397000010807003f8d000363c79bc00380800d7900b6b480ba08002cf0105e0800a080850d00639c803c6f570c004e0801951050d78800c0800119023be08200082427b000160801608003c7043e6c80b43d563c00320800b6f004fb880a090e6580038080119b1c63a88064080715f007cb08018025d4000146dde58006c08011ab0670408016083cead0003548030080005308003371ba105004408003475e77ac8040138fb401e808010a505188c82c408007bb1ed37c801608019fd024b888038,
  0x8006f700627880c61af6e40034918a44001208001e706b58080180a69b00042080205f000a1482160825ef50000608008b75f3000a208029bf011a14800a080d1ff0004f8802408088cf0069f0808007d8f000160806c9b001554801e0800f67460938804429e400000a0802a6b0a1ab4805c56705c006c01b6ec002208052b1001668803202b244005808052ab00369c80326bb2a00094057c78007a07fae4000c5cb1e4008e020f70031408002a508004490104690210080045d032a28803c0803b2d00073080fc080751f003fb8815602ff7400060ad7a000520800de50063fc800c05c04c005a080187d012f908012080a561000abc8012b067d800480800517729b5880740ae110014201c14c008c0800083035df480dc3f4b84001e5e0920000c166758004202dad4004a0802263028ab080160813e6d000c0c8038080142100431c8012,
  0x8000a7080028d0d853500600805d3d0059f4820a08002e76cbad880a4080229f059a4083dc0785e80014080303b03d2e080120ec7d4005825fe3c0024080cdf100573c801a0287300030022d9000047c45c800623cc97c004605e4e8004a08012970086b481d402df04015a02fe98012808008530b9a68802e08005a7004d948018080037301c91480180800d7910ee7c80060801b6b0165f0809e08087b300d694804201d1d000ac048eb8005408000473d51b08302088ace500002c81622d648800347b7aa000140230c800227723d400565781b80034022aa0002403dd2800140810a750018d0802a18fc040012081dfd7001a4880b40809f0004622a454002408215050002c4801e080010107e00080360800119080025101c38d00ba08012c1069ea08038080361100ded0803c2986780046080260f02c8bc803c08023351318d480b603c5d80618,
  0x1bed00050700db001da075ff403ca1605d8005a03579c00064ba9c8001e10053c012636cc000080684700001608ea32500002481500802bcd064c7480b008030e500eb24802808039eb06a50c802c0803bb900168480700801543005334800808003370cb074801006c03c00ec285e740022128100008c080384100dbb88060100002f10b0f8800a924a1400080aff7c005404781c0060c0baa4052c2fe47c00480800cbb00a50c8068040ffc00160f5118000e0800bcf018e3c80a003042c0008027a7c001c0800223023fdc801409d42d5000014800401b9e401f20803b8104fe00802417d0a8001a1e1ef400425d2f00007867b5b000c07358b000160800c310569c480f603aae800300800125015d98805008000a701e728804c02d8a000080800ce5003bf08096080037307e4548064,
  0x801741000e60812a0801ea100368482840258d40058054024006c030a2c00e60800c9536f530807808008ef025900807c15f2580014747fa0007e0923a5500002c8004028ca400d8b632ec019a02bd480022080089b02a45c80b408010f3013f44801208002c50342d8806808004cd0106d8814a79bd84000a0800d2b1273b080365e0fd4001e360a68000208002650e1ab480160800b2d007518806c087f0000da08030ef06080c802a882688008408009550057508372080687100638c839608926690000e0801c08006f18a84788002264fac007001ddb40018081ee890000cc803608040bd00037880300800013080015b0d5a99002c76a0f00018a98d40002a7a1f3400360800a9925ad808040589e000032080606b0094dc800a08003710098b88018060d080044080022301ecd08034081d72b0001f8800c16b6f00030721950004808013ff00f0608018,
  0x8003a9007524805a080163900aea880d86b4c48007208019fd0387548050080037108007550046f500060800b03008f9880940800c31676b9082640262c80084057960017a08040f7005fdc80e608001c1096be08036030e740018080139101bdc4807c0800fa12fe16480bc0a157c02ce0853ae50000d88014192230002202124c0026080c5db0008c080660800bf5070664801e029c08003426c4f00044022b6800480806e170009c8813208004c7489f048244080028d1b2574806208152a10027f8801808001b7080052f00ecd90034065010003c070278001e0804b430158ac8008080025900c7f4801e0803c65024e30801c0a2a08020a05e8cc004809a138b00000c833e0806b2300428880ba08011a100143c803a1a52f0001a0927e5f00001c801e0353c00046080e68d0006b48012080057700baf08042084bbe300006c802a0800dd3030d6880260802e250028c48024568c1c0006bb2088003c,
  0x578be00032081abcd00008c8018080060d248174803a0268f800140d7cb0000c080481900056880360ba344000c08007f71809d4801204f27000f63c397c001e0800a670b59e8800408094630003008036080435700338481340800c9d031a9c805413c864003608002f50d8178803c0c16a0000a6d9ecc001408175810000f4801eb9f9a801a85e2a9800080eb618002a7754b400240800b29001514802e1ae5900036080036d00e16c80f08b40640056078c880268941bc80072086ea4008a080e1770019b082120af8bc011a0a6a7801c0080138b08c4488050080b639000268811866a638004233a0ec0002080010708001fd07742100780803d03005690801808014590049408010080cd510032a0800808013270013908010137250001a08001a309ce14802a0802ba3000548801e022874003080483c00363200e0000a,
  0x800c5b003570800c08004cf002fe8806cceaea00008b8aad00036dc62c4001207954000461935fc002608015370a27a88018291088002a08508ab0001ac8046080018502df4882600b1928028205c09c01680802683001984801c1793ac00242908a4004208958310000c0803801f3100018c07960014408039cd003f3880a622eb64001aba2db8003008b8cbb000068806608048cd006b6c80289cb79c000c063f8400262069f8003a08026530555548006080037100451880680b6febd000008808e080007f119784804408081af005414800c08028ed000d8480be7c8d50019e08046d500b394805a8f1cc00080080079d0bf240801c080157f003048817a65463c03cc080044305274c80b40803d3f01665c806808006c5036dfc801e0800a8b00ba38803a080071f06f90c80420804900098080158300d660800c0a6a48005a042334003a,
  0x80486d0004c8801e02d8c4006c0406bc007417164c002e0809ebf0005d0801ebf5884003c05f0f4004a0d2428000433de600006036d74007806c33c002a080db6b001590801e08047e1007404805c196984001c0db894001237470000420800db7550ac4800e080038f11d6a08028080303700c510818008012b5003f3081402055b00066080156b075b4480940802d6100078c80600df53c000e080148d1f0840800c080040f0c2b58800a05907c002461ca4c001e0803bb90285f080122a57b4008c3e4c7c007c08004a902cebc8300093ed3f00003c829c019e8c00460801271002388803630c84c001405fcd4001e085618001e084825900022c800602a2000004080044901fcf88012080016108002cf00fce500620806f4d0051108022080046357ad4c8002080042d08005e7006549006408009f75acc008086084e28f00039481a8080243d000984826a,
  0x9a4f14005a92edb000a805bae005040802197004d98810e0804ec1006f8c821008030df000c8c80781607a400160800da3004d4080420800d130484a4803608010f11005308006080122b08b344805008008bf2a06ac807024b9c400060808143005328800608014b1011fac80300800dfd05529c805008bbfeb00001c802808008c3005afc80244717d4005c0809cc1000c948004080675b0002348054167214009604d70000180806f0d012030804e08000e50138e4808a0641a00042b377ec000e72e1800010080062f0056a0807e0800449655734804a080259f00d5b0826a080266f07a3d4800628de90000408441df000288804e0800b512524d480e61c0e8000be990f840422ca5340001e085305d000074800c560a04000a0800059032a78801809280c50000188012080d6c700024c800c080052909a17c8012098b08000208005a701f574801c080049304a73c804830fd14005a,
  0x30e504001c0cc6fc004445f48400120803085000a60800c2de0d800360802395002194807c0800083a6fc44805625b29800a8080652f000268809c13e3b00124080274d00d548806608f70c01100807825006bfc80060aab9000cc19428801681000043b1c118808207149c012c1adc24000e8a9190004808010c91183c081b00cd2a000a808000471d8df081e0033e50002a01d99c002e362fa000243f9d680006245cac003c080055164e45c801208000c50800139048331001803090000c00800abd833e8081aa01aacc00e408003cb0c2544802a0800b2d00681080442a0388000a080012538b7dc807e07fae800e098b268000a14b0bc003e0800d8d008818801c0fb2b0001e08035650005c480b6080006704daf8803a04e8940098257e8400280804b490042cc802a080032b0ae0008038081e6110007108036,
  0x29a64800d45d9970001001c6b000260814b0100025c80900563a400520800d1f0256808036064bb4003608025970075d880268d8ccc00542b2cd4008a0db8e000760800e3505427c8014081f55300049c800408066b500066c80620800833006d4080e40804e95000ed88034080006d0f86d080b42af2b8009c569d300174080032b114a68815e02998c011a5d2c78001008001150800425011899001a029134001c01a424002a847c3801680800580204081ab010001e081260800a6700de0c803804c69400541c5fc40042080071f004f8880460800dc705efec808408364510003e48066aff188004a0f0c7c0060485dac001c15a9ec008a0801aab02e518805c0899c0019c08009a318e448818608004810123b48018080005908003f5114445004a05bf88001208010f100337c801808059d101fbd4803a11739000b00801aad0282708006,
  0x2a29c4002408002d702957480545491d4000c0800871a02abc808a20ba58001e082bded00023480180f9414003c08051a100045c815e15875800700801d6300fe5882580808db50005e8800e0800287370c34800608004810528708060080010d13f1508076080011500d3ec80740802a550076e4837001e51c00120802a8902cef880b4c4aa3000260807b5f00d7b4801e080a1350077d880120b95e6f000004804808000c7152674804608000b528507881920c168c001a080011b830b908006080018d01513c8022025320005a6e987400200a163cd00001480a80802a97003d0c802a08015430548a88004045480009208008f50e38dc807808247400a8080568f01129480d802f85401b6030a0000d00e2860001808021f5032f1080360801a3500122480d40b2ffc007601fa70002023b6d0003aa982940032027f08011e284c1c01ee080092301ee0082d4,
  0x7c474c003a0802bf9000d38800c0803bb7063840801401e358006a0846f21000474802a080b4670001b0818e0d465c0016080574d00dc9880380800985002248804c3cf66000380b851000de080097107c1ec82aa0800ae7182a6082c60804937014af480600547cc008e08098510002b880060804831006d8c8024080015d01775480441110bc002a0802c3500b07880280813409002088803c9963c000180800a9f00e4f0801e080872b00068480060c6ca8008c08001eb08004a900c1310024111b38000a080039709b8d4800e155a58004c0800373528960805c080521f0084c880100835c830002b8804810000173d3f38804e080049305f8ec800c08005091308e4802c0822bf700016480280398f4008005d33402580853f5900011c8288080018d08690c83600861cd9000274801e080153d0112a080100f61800036700614000e01db880016082e4ad00021c80080bcc9c009c0653b40040,
  0x812839000100802e08373990003e480424441e0001e082a1db00096c804208007e18d73e08036080d37b00011480d208005110070b0801282d9c400200839bbf00012480820800925018d38800e0807c8b011e94800a174e5800ae035a9c000803f8540028080121d03d644805c0803c9700bdac80e80d997401b22a719000d606a29c004208ba2e7000060800c08016ed008778801eaf0f14002a08020ed00feb8815ca0b18000a40801b8301b2a880220808dd3002c7c807a6000002da0b60c0be68de040026405dd800cc0800a971168608028075c90000801bbc0002a0d2cdc003c083633b00013c8138991c9c01960800a310502f880200852f570002388228080ab9d0044688286569604001202ff8800b4080001f0d55d0800e98527c003008004ff7bd8c480d01566e4003e3841b8001c0800dc900dda0802a08004eb00371480c80f95740018,
  0x805ca7000288802c8679b00016080007f01da24809e4386f8017435e760001c069a38001e03354c00968dc9c0014c0800cb9234ad882ca082687500007c8370c7c71c001e7c9878003c080013d00cc00803808fc4e1000050801c1d4738008c080004306434080040804337000f188026907e8c005a0800305019ac88016388e3c001443499c0010080070901b81c802c0808c4700244c801608001a500f6c080260819b97000f0480341607f40008080336b004c3c80282c7534004e084711f0000f080b43b5038006e08006fb01e4c4802808001af03b93480120811357000468800e081eedb00118c804608025010128d08014195b08002a08012fd00a3e4804e08003131bd298822208004cd382abc870208041f9036cd080660284440010081686d00030c800c080034700a8b4801e083ca330001b0800c12fac8001ebf35d400140e98e40036080fe4d0024088054,
  0x1749480024024de00036020c9400420800a610027f0800e054634006a08000252a2400814c941d5802c808046c9001308836808394d9000058801e0807a4b002f14801c080188f00309c800607ccc8002a08003f521195c802a03ee2000300800071080016103c78100300cdda00050cb6680003c0800359044038804c08a179100003080b0080002f5743108072080092b00fd548004135ffc003c0895f4b0000848006080686b00b8208054081fbfb0002288056080007f1b8dec803a080b6e3001a888078080a5e300364880560800c5f012d4c806001bb54002208002f504e978800278f794022801b2a4004208001b7080033b00b7a1054c0802ba500fab88114080004f45cfe080fa080010106b7248030088ef730000cc800c01b0e40008032aac00224ee16000601864e0000208017f3029554801c0809df100183c801808009430c645c802a9100e0006e08002ab0ba9a48076a95e580048,
  0x1db490002a0800a75001b44803a0801f9701c578800c093b70003e02048c001602f178007205d204002a08000fb84ea90801e0800eef0a20e4805002d8d400e8081f1450012e483aa0810a3300037080cc091292d0000388418081e93b00076880327e23bc001c08036310017ac80120802a25000cd88024080009d03a6208018080005909fb708020080026b041690813008005b305fe5080301125f00014080dd5f0001588010cccb28000225d9240012493ac000420806943011a64801004509c00e60801a870225b08064cf66d800f2bbc124008a0801a930ec1d08034,
]

theorem S0 : RSFrame.seg 52999690000000 52999690997756 0x410400000110510114004514145541454515055451515515551454555555551455555511514515551555515545550555455550515541555551555551555415555554551455555555451555555511554555555555555455555451555555455551555550555555155455555555555555555455455555555555555555555451551555455555555155455555555551551555555455511555550555555555551541555555551555555515555551550555555555451555555555455554555555555555551555555555555555555551555555555551515555551555155555555555555555555555555455551555554555555551555555555555555555551555555555555551555515455555515555455555545515555555555555555555555555555551555555555455555555555555555555455555551555515555555555555554555555555555455555555551555555554555551555555555555555555515555455555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999689991808 0x0 D0 7628 = true := by decide +kernel

theorem F : RSFrame.finOK 52999690000000 52999691000000 52999690997756 0x410400000110510114004514145541454515055451515515551454555555551455555511514515551555515545550555455550515541555551555551555415555554551455555555451555555511554555555555555455555451555555455551555550555555155455555555555555555455455555555555555555555451551555455555555155455555555551551555555455511555550555555555551541555555551555555515555551550555555555451555555555455554555555555555551555555555555555555551555555555551515555551555155555555555555555555555555455551555554555555551555555555555555555551555555555555551555515455555515555455555545515555555555555555555555555555551555555555455555555555555555555455555551555515555555555555554555555555555455555555551555555554555551555555555555555555515555455555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999690 * 1000000 ≤ n → n < 52999691 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999690000000 52999689991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999690 <= b) (hhi : b < 52999691) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999690 52999691 RSData.cov b hb hlo hhi
