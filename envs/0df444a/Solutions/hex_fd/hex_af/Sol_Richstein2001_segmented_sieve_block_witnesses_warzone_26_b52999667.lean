-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999667
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:36:01.286292+00:00
-- url     : https://prove2.me/submissions/ff52b0e4-7e87-4cd7-b310-ac3fb8c1527a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999667. Every even n in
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
  0x41dc400700809bdd00192c8006080704f000780804a0803b1b0103f480228e7898000c08002e30202b080080805e73005f80805a080357d00050c804608001b7242dc0816828a07001802657d00056143f2c00220804ffd02748080e4086b7c500016880540800a577f539080a4212108000c08589af0000508064b99358002a0807c81016f5c80d208469d9000090805c0804d59007268807603c4a400120830d3f00007880a80b5e1803fe0801fb500076c808208012af3bf26880e66d3364034c0818325000234800612c7f80012048c3c00500800ffb00128c800c051cac002a08084f10006c880640206100012080049320c394805a0800fb5063ee8801401b6700036051a1c001208002691a552080062b5874000604a438000a08008bf2f3fac801e1a6f2800243912f0001e08542f500003c80020800757035ad0800a0808a6d004584809c050b5c1516,
  0x8015113684f880300800cf700dcd88066081e7e10000ec802e775fb0011c5bc2e8000a098604003208001bb0800277008da10024080297501d4e880be08008ad0024cc80a2833778014608170bf0000d480960261e00036283bdc004e08001b1080041b0101f900d6185e8c00ae26a7b0004a08028d50006d480ee0817c2f0005a0809e08002c544bb4c80d6080dbc700073881640800581405b3081c6b86c5c002a080094f0041d0802c0874f35000038802a0b4b540030089bce300004c80220803ebf003b40800808002bd08006b900695100220800a9f0019d480305f2d340026054c400048039fb000420ca62cf00000480ca11c17802d20e0fe4004c08004c713a8a480066f48f000300800c9501467080260801f85010e8c80d608a8e8100001880180803059001098802002f3780028080c24b001d88806e29c23c004e0800175982fc0804202cdf400f008004cf3e644c836c1a62c4000c,
  0x80fd7b000da48156081452b0037f8829a080a5a300459c812c15c78c005c58bf04008408014bd0030f4807201bbc802e0080427d019e78808c080317f000c20800608354790003348052080534b01881080080800d0100cee080180287f0004c08003f50055c8806e082b931000cbc80167c66b0001a080f08f000f44803c0831f7b00016c80660800a1f76a7c88028080224b01399880180808fc900a54880140800509026e708006aed774001c08148ff00348c800e28f070003c1fdf9800a8080033d253e38810c08359d7000570800e0b6c14000a08006d9060e4080485db73000500803a6304ab708018023ea000349caf6801b608011a748c30c82ca080065b0c5b688228693a38003008001190179b8800c045090000873462001720800d85001d94800808018df03857c80125d0788001e29db540004401d540044030cdc003408067ab00174c818c0374940092,
  0x7f48c0006afc8f8000a0800581647dfc807437fe340072080012552bc58800c08f3e0008408004a900ad68801003bf28000c080035b0ccf60800e090633f00003480120818ebd000620801e080163900e4dc8034032a9c006eb69320000608331070000648012c1ab90002ac6bac4002208003ad008d7880081f75a80042080260502a26c80ea08013af001bb0849e081d13d001934803649f2380046c5904c009645bc1000e008024cd0063d0804e080011537fa3c812008001e716cf6c80060800dfd00333880580805fc500031880200804e1d011678800a6f8a3c0072080028d29d78080060878c9d000024805a0800e2f00e7c0813e0802d07013284800c086d5c70001ec800e080022d008c90801008011a516e4b080440801b25055cd8800c080739f003730801c4060f800660803f0b001d7c80600800a81001e3c804e08087c7004a70805cc212f8000c04bb60000a02b554003c,
  0x8189850002dc8024080496d02b824800e08005d1015440802208296c30006b480122bc758005008063c10089a8802a080041b4288048028100002559c19c80020819b2f0000d08012080384700289c802e0417f0005408001a31ba158801e4292dc004835db7c00300800dc900234c806608007b50041708026beed0c002e08037f70018188068080007f3be028809c3173c000a008021b505e500819e081e77f000174803e02c9f8026855b3d8001e08002817a1da483000a7c84d00000c80720264d801020801ff30adafc80260803cd10006588048080031d04d91880186262d8004c0800ac1044bb08026080166f00b884800a113d30005cd8b968003a080391d068dcc801419d5b400360810e1f0038508030080b9dd0007d0803a059e74007a080341b004da8817208006ad010a0484c2080101f07ec6080c2aa0194008e08017951248c0803208006170067cc803a6e1ac800b60801591042afc806c,
  0x16fa780036628d3c003409741c002c7e3ee400280800185081744803604bb10007a096095b00002c801c01cb84000c080fb2f00041480240800dbd008d54817c08004cf96cc74809002e42c01f00801af301638c8480080720701c914802a0802fdb00646881f808000473c50e880ba080b9d1000174800e04f70800060805ca7006c148042080010d11af588034080122b0731a0806e080186703cd1c80c40800b650014ac801808d4ec002072d2dc0006080022d0453808004080673102392880300800301006b88801a08016a90865fc80420800481a737e0801c085f0a7000048805c1e5510000a2ee714000624f810001408004fd00525880a2dd9e8400a8b274c4003c73486c06c0080033d01d7c4819208009ef2749a88004022d100042032d84002c0800a81005bfc8004080017b08001e704659d0018a3b9b4000c080130700d02c804e176a480024189420001e,
  0x80bacb0005e88060080085100f0a880841aeb90004808003b90369608024032fb800680cb10800c00800de5020ca88024080017500b68080f4080064127bce882a80e1158016838bf18007c0800463004680800c081e50b0001688026045e440144080319f01e0ec81020392b00022160be4006203fda800120e47b4005208003a90fbac08044aa1c98002808020690108d881100cf958002e0814f3b00033c801401a714000c1369240070089664001e01d2b00030249ff0003603ab0c0036080676f001ae880060801f8505dbf480d804059c004e080001f0800427090481002a01e2940134b1e27c007c70f46403da08001cd69d588806643dec400540ebd8c0042087a6090000a081840a7ef8003e024e8c00304327dc000608000c108002ab014bf100040800059295b4880840802419002ee0803008003cb00edc08014,
  0x800713003654805008022750072d4800a0803d7901ce78801e0801ec713512c8014119bf4000a08000a75d28e0800806547000ac9ca188005608029a700265c80a2116b2801600800c9100d4b88302080e7d70036a4816e08000670d6088803608000a308002a105767d00040801db300093c800e0829ba90003c8801c0800bc30140a081580304f0013c08001f70800281035c2900685fc758000a0801a2d0458c480600a84bc002a725580006c0801693233598800c0801231009d5080560804879000524807c17d08400669323a000a8080015d5c28f080081acfc000404bedc0001e080a8c1008b8c80440817573001f9480f6080017f17b61081ce109b7c00a20800af3003d70810008001e700855080d8080125f0e8e00800e080f373000614804208046090050e0801e08025b1025ba48180081b5bd000ddc80821e6ba00048060bd000e602902c002a0517f000520701040072088a0470001388018,
  0x822b8300019880600804511034ff8805a29d6b4001208002cf0527a08068081e0d3000950801c08006110281b8800202260c000c5bd554004e080018d0f9860800a080f2410021e480320801a230172e88012080fe9b0010f4801852963c00580800061080017f15d83d00269bdef800d6614f94004412547c00ba08003f1009cb080c409de78001abe508c000a08140650005a08068047870004003d890000203dfcc003c58195c00460815175001c98801866871800e60f5e7c00a0080096b439b0c8086080097704780081aa0800f5903698c85d6247d00003634c234000c025b8c004008008530081848068d4b0040064966c24002410e954002c0d8db4001018e25c0060080023b0080f4801208000e9080049d01104100066ea1ec005408004e1065ae480300860c0500003c801208008e9006dc8801a0270f4004c080022300a9ec8018,
  0x817acd00012c805a206ac00002025834000a114558001a052f0c003c08008cb446ce48040080856f0007d480322167a800ac14ae4000243bfad800080b141550000088066045ed4009008030950038d4802e080059f1cec60801e56e9ec003ea91ae8003008000479085a8802a0450f40024081057f001d448034081e5b10001a48090081d747000174815208003b3048d40803002bde006a60804db1000a74807809228c0002aa04a0001e080846100211c806a08002e70267f0807808103db0001e0801209d3f1100000c807a1aadd8000a0802501020d3c8032080060dd160f0800a978d44002008007b5047354804608006832d25b0802a08016750050f4801201c42800020cdb8c000a46d3a000060800a6f005dfc80086359e400ac0a3e6c0002080c7fd0016488006af92ec0042148aa800cc080002f08000671cee010586346ca400de,
  0x8051f7002658800252ef8c002e134b38000c02df3000740a33a5b000008800c045fb0000a9e0b74000c118aac003c04ea4400800c487400c00850ba50000c4820a080529300918880102e9cf800660a2b1c00a208038650697c88006080178d0010a480661e70500006026874000e0744b8006a0805aef00bc04801418efb4002e08006235701b0805a08029d7009bc48012083075b000198800601af9400360802ff9009b40801e080289700c6e4800812b4d4006608029f300f278802a20453c008209fe10013a40eff4006a100e18000608004a900e04c802a0800e2f0019388014075500010c01d53800482b0c0800260801bc50ef114801c0999d930000248024d9faac005a7de398007e0a2d1402a80801549000d84809408016b50010bc803603cf1804b60802a8b00df7480020800185038f68800a,
  0x521c00004b679a8008a169014012042f50403420809127008a608014203a88001e23182c000601a3b000161b645c000608004d5005c28801416db1000840800c111d1b68836a6777540038039e2c002a0803e23034910804c290778002c0806e89015b00800ac6696c00060388e0004a080254f010dbc80580800b9903da04800e0803c85006c8080420808c3b008e1c819c12fd44004408001150e68ac8082d1b938003e1f078c004208017f500984880a2080009704513c80a0080047f00f6cc816a02e420002811d7b0007e0800223022e54801802eb9c00320800b1b735400802a058db400820a64e8010a0811ae5000104823e510fd8003096493800380814c2d0021888016080108500111c81100803611001114802a0800ec3003128809a0800761d9ed14807e0800d212341f881ee1cb364032a87f5080040,
  0x800107080065301970d00120800a63269818806403690000b0080090500296082200802c770139e080800800095110da081d40801e13000778802442f25000580801f9d00414081700826ee10000a08004097e46f000018809c080826f0001e0803e080069d028b34801e0cb068002808052610009a880300803ee105ec688002080023908002ef0369bd008e811428001e06851400080dbcac006c04999400be28dfe8013808006c50086e8800806fdd80048041728000608fe9c00180800fd9557f5480341b2244027008003290055ec80f6080a4c500a6088162080f6970017dc808608091db000368801208001b103a0fc8034082abbf0000e480560a567000341d7f18002c06d490001e08017d501cccc8004068964003804f5040024080623b00337c808404240c015605c38000f61d24b400ae08000c7080044501aca9013c100010f18d440800c0b4e2801200800cbb6ddf588014,
  0x801b41001f80800e080157f283954803c08001df17579c806a1acad80048080002b427bd88012027474006812499c03720803991023ef08072369fbc001609e16000260eac5c005e0bdd98001e0808dad010a1c8012080269b025698802c8167a0002e080139f017bec801e080015d04cba880486189a8003c0c18c00026068f74000a08000e908003cb019aa1003008001d308002dd0286810048028d70005a09a9d40096080006d08003370618f1029c8aabc8001e08173c900023c807010b7ec000c08007550020648024034c8c000e5248400048080002f080032b077c31007c0800c5f042a9880ba01f26c0294026d8400c61e7c5000020cebac005408012cd0fdc7c80240800c9137af2c80040be6d4005c507c7400160800fef098130803c08001c101e2e8803213799c007887d31c001e082303b00026880700823135000498803c0800139b192108032,
  0xae214402ac0879b3d00004c80a003f12c00240804dfb025fbc80080801e6d15111480160801675001518802a0808d400024cc100001e08002930c9fdc805405875c000c487f4c00a80803605002eb480d216e0d000de0e6a8c00720826df7000070811408168c1002738804002b42800ae080a1e300066c8020080395b0019b4801c0811e1b0002f4800c12f624001e05e56000302bac40007e180000db03ff4c2ee084e59b0000a88036080283d007d348156087735f0000f080300800ce50014708038080010d080069d0123810004080229d000c78802033bf0800a208ee1c0024069cec01d88175540026080080f00445080fa0800af1001efc805008042c5012a5480240269a4001e0800de7006d58804008023bf00c8e8805606580400b408005570034cc806a080034705a870805415cb58001a15485c0016dd1d9800a808004190d3ab8805003509803dc,
  0x8018b3000b3080100846900038080fe750012e0808a02386400ca0a6c08001a6e4de4012a080486b0055b081c230fbdc001460b3a40004080a2af000c3c800832ad34001e080d867000550801641ea64003c1fda0c009e04d3f00046237f6c000208014710038c0812a081244500021c802605a560009a2b24a4000c0802e3f00453c820c16960c00460800f2514c910820c0800557741428820808012b519a478802003c8a80042080010104d47c805a033a9000e808014330c72c0801a08447590001ac8022193938001a7921540046080013d030f78802a01d40c0072080151f230a3080180802581001ce0802c24c178008251699c001408041ef00122c80120800a67001f1881382d630800160803f6700231c801808058bd00398481442c010c0120080014b1f05cc806e08f94a30000288030019f880090080051b0b6ea8808a,
  0x80078b002a348046131c100578028b80007e08052c7008c44802aaeb9b000400801b05039ab0803c08019ab015d98804402e1f000f60abf74003c082ca53000134804c08067c100192c8042081dc1b0000f0800c08010a30fb4d8807e08003d7b14944802a0844da3000348801e080002b080016f12fbc5008a23b4e800181fe76800240801949105f00809c080166d005ad8804e080be750017f4802608007e106b4e0801601b4d40006080025f0800355007db9005004892802040800095158e008006081748900044c8076080097100fcd8803c0800649056550806e0817f5f0001ac812407946400500800071080051b0691cd001e03f4d000280803379000b40805a05e2cc00146923b4003c29d68c00280595ec01161ddd700078090c8002807b558000f00eb920007ad235d400167c488000063ae0540054044814002a0e39e800122564340032,
  0x8060650024ec80e8080cf5f000b7c811c0801d35000f5c81da080042501866881900f1e48007408023e300bad080040802dd3012d0880720800557305acc819a080064d029290813808006fb5ef1c0808808003d703cc3080021691540016027f000044114cc8000c0800ed5004ae0800a08016e1000bac801208eab9300004880608890680036083d2830000e48066311b50003c056d7800380870cf3000028805a0344cc0058080388f00615c80380806d73000c3481c21054300210033fb00052119d0c0012196c38001e0800e2101407c806027aa940020074dec005e0802807001230801e08017b300114c805a25e9600096dd1f3c005a080201d0a95c080c21d2fc400be0803c8901a640800c1507980002034474000c42334c004208008a5001a18800c056110018c08092d5003758802e042e9400720803fad003168800c0800aa91086008002,
  0x23417c00a62a8fb8000e20cfe401ce0800337886940824c0800a6f040e6880360809a4f0006ec80060dadb0000618e044004e17e8980070080010d053298800e022304000a0641e8005a15b49c00241b0bc4001e391a40003c174f180024080085d94ae80819a08046270060a482020762a8000e422164002208000590a08d880240764a000ba080025700e96480d808011fb3a7eec801208242e9000888802c08021970fa900814a083945b00012483b81e73bc00508d11a4000408007b5010f8c80140800f173e2f84808e04ab50000e06d724008a0800a31002960801c17842800aa0825cf70008fc805244b5f0009c030198009c08001190750c080a4080e6150001e8804826b2b8007687482400060801d9f0017d080320835fa500056c801e5de0f0002ebb6d040008080e197004d5c807eaa891800ea,
  0x830c7f0008f4800e1093a000580801849000c30800c08002ab924c1880087d4ad800120a0004002808001df03b73c80d408005d501c64c806c0800ce5013ab48048081d30500008c800a0803a790084308066087c6f700005480aa0809e5f000250806408002a500d1288024081412b000300801e39e27400187c49dc007817d71401220801003415ca0809c06f0880004140a60003008009ad788ac0801208003df2bb68480c0080ed8b000c6c8014d2bcd402bc08003e507d514835cce089c001608005db024d9880021c60640040080095f6a86cc800608006f1004d8880240a5b4000020803805009d8480ba080187f0092988016080e14f000834801e0800047041be08138131d90001a0826fe900007c800a083559f0000a880560b8ddcd00000480ea0800773002ca8808e4b6c84015e08040bd05041080340804ab1014478801477e4c0001001a460000e0223cc001e08001e72950a88042,
  0x8004eb0269e8803e080260f001b4480c027ced400e802406c0042082263f000078813408949090000808018083a3210000d080060801fa5068224800c0a00a13000014800a080f8ef000e88800e08047bf00031c804e06a2a00034180001158309880ec080092f282da0803402f62802dc08019150f5700836e7d363c0006907f780042080259d00af6c80640800c61183bdc8074080bf93003d04808e080071302431880d201e84c004201f320007e0807e9d00050480260802ba500132880b402a190004c028f38003223ba6c00068862b800360314b4003408005cb566db48014dce164003408004e10202bc800c0c9bf400620a6e5f500000880a00269b8005c0802ed30092b0806408ad3800a878139800d408008f5241330840e0acf64029a080a56d0012a08034080013300e538800e08001f314e8d4803c0802ab9008654802e16da780066080034709672c8060,
  0x8013c314a16c805e08007bb003be880b0082939300017881487afda800fc080001108000e50d5e4101e8097670034608002650ec52c801e08013f9001068801408036e9001400805a05f8fc001608000f10717608024080483100463881460bbaa4001c294c3c003808ce92100002c802804b1bc00501d18cc00220803d3f010a108014085ce4300008880420844e810000ac80fc02a92c016c0800fd3001f5c808a03f060002a03ec7c003208043f9012c0880060800d55003674801608009254a58f08030095f1000480802abb0012008038080006d08000830f85f1000c0e9048011808000a707e2e8835c0800185011d50808e0800dc75538fc80840af2b4000608138cd00096080620736fc00222db208003828dee80004080df37004f2080c008005ab005d60807e085d9bb0000b480320d2a00001208000710921ac805a17b0a800d608007e1132a1480d80a10f0500000c814608028670005c08004,
  0xd02b4019407c5940030080723b0037c482280805189000dc4803608df37500003880900209d800460807bc7007554806c08018df0cbbec8122094ac0001608005d100a89c80ce080009705eec8800a0800f6b00f09c8020041744003c08016f701967c8034080320904242c8038095eced00001c801001edbc002602d0f8001e08053ab00b494806669e4e0007c0adf58006008037c90004988036080387100066c83fc2786c400320807973000260818a0a461c00123b0bc8003c08012fd2e2b1080180517800032081c22500133480300805435000eb480120810ab9000118802a080043f010bdc80300801d7506a2d480369c729800b8a21d2800c8aa11e800ae0e69bc00bab571c800ac080002508000df834c31002c0a6e0800762ace7c00023a8b980028044d480036080b64700a404800c080d6af0004ec802c39cf14002e0800061133f80800e,
  0xa6410001a0bc2f4000a08331510003a88026080016702eeec801e0803037015f20801c080f421000e8880080848439000478805408016eb003730801e080ff7f001864801005eb84003632a04800f2bf5954006a080161b001b30803c080b4670053e8800c56e1a0003008008cb4ee1c0803c080575f028758802c080766f00329080540837c80064080610f007e008074a8c2d80006193a84001e93b1b0013608005db06813c810208001a32939a080ea08032630009fc84347a58f4005208093d70025808002030644004202c2780046080007f68d1a48006080982f0026a080c80899b0008247ec8c00080804d950006c4801c03582c008020e54c000a11e050000208098cf002a9480a20805a3b02b898800c081e39b0001708024080b50d00327880400800833009c7880600847e7b000168805c6c4d90001605bac400680800469083b0482fe069dc80006,
  0x8015412678948060080037700864c809802d1fc00066c6070003c0804fa9000c88801001aaa80080086fdd50000388030081ae31000b1880767049f400860837df500004080820807a0500180c80b0081f80d0002cc804608003010a4430812208008bd0b00bc80d8080786d00056c802e080001f080025f0c3f0100123c683400060802f4500ec7080300d0e90001e5d53c4001ed82bf8038c03aca0014208059890002f481c20b512800a80808231000528800e1c20a4001e080440b02b5b080400800305080038b0082b1003208022db01c9cc806608006832e3d80802a0802221002a5c802a03b168009a0801ee3000774803c08002a10066b4801806636c002408006b901e6e4809c0c921c00bab857680026080048b2edf2c800a784068002a08006230096b4800e0a2e48005454cdd00024080178d0bbad8800602911c005e183780036c0800d2101bfa881e80847a4d0002988334,
  0x1b2640001a080cf4d00272c806008000490f6f2c800a08009717bc348801e08000c508001e718aefd00363c5b50000804378000423fd334004c98643c0038080793900ef74800a0800d850d8ea08018029b50038421eb68003c100000bd0a49080680cef200046080028d0adea482de0534c80114080bd8b003cd0800c0f9d58003a08000e3080014b1ca9dd000608030a9004548807e8c4bdc0068419c6c001e080017f1f23b0801004bc30009002907000440800b29007628800608034d300092c803c08590cb0000c480660800359c225b8805221d8b400129d84b0003e05fd9400a6080017b14a94880246500a0005a080b07b00129c816405684c003c0802a97036344804e1a05d0000a8f8ee40006080229f0051308008080015b03a0a0806c61d668002208016e502469c807408070c70009748028b6fcc4005a0837d7b00007880182689f8001e,
  0x8d6c5b000024800808000df080014b045f7500580b8404000e0800df3047600801608301c30000cc803c080006724846c804a03c5d8024a08048e5000e648132080085f00ed3081380808281000de080f649b42c0312085dcc100009080540218880002120cdc00180e2664001008002d754d40480200974fc00940802beb068e5c803673ae80004e0800233014ea4805008225550001fc8012023e60000c08007f7c27848800608001390875a480180b4d6c004c49980c000202c290001e1e620c00960805d55009038801c240870004a0690a400a8020c240036037e4000a608008bd010a0483aa0801d2101826080de3942d400720800125080020b0c3b01020e228774003208001b7047180801e080006508002b315340d0016057ac8007a0801273007a0c802208015c100be20804808005a71f7430800c041928005c0801f7b007d8080cc043fd80022085e4c900006c8132,
  0x82acbb00013080041784580024045fc0005a197e7400549dad6c0024080a5a900134481fa08029d7004c2880d2ca27ac002208007b5584f40829008005095e27608432081637500070c8016080000b1f2570801e080611b001dc4801208003ad018570800608006df2bb8c480080812db70004cc800a2092800042155a0c003ebc2280002ab756140006080eb6100482080460a772a300000c80b60802b6d004bc880160356dc001e0800a7bdbef408164a087d800b80bcf58004208193db00054c808c080db430040cc804010ecb4013e0824b6f000690823c081d473000368805a033cc401740800e09002644804c080905300756c80ea1b2d9000bc0800a9f012118808a080dc610001f4801835bf0c009c4d074c000a0601f800840803e630326a0800216c4cc009a17dc18007e080058f03296480140804ed100121c8024080c42d00035c800a08044c90070f88066,
  0xa94d5c00040b77ec001a080227f051a2880540800469008ab080340ea5880012080071f114774800c0801f9701efb480660a8900004208509930001ec80140800ed5007aa48034d6a574002a9075a8003c0859ce1000120801e080095f063e04807e080050902626880360807f5b000edc802a0d1ef800560801ec70050b4805808020a10307bc80240b05bc00060d3ba800200804e1702c338801e067cf4005808016d900201c80301d1204000e09c11000e208000e508002ab07644d0144080142f00defc822e080003b58aef882e4080a2000580801bd1046a70801e037344006801fe7c000a153d50001a3ceaa400180805bc90158a480880802da900a554801813a0ac002a2974c8004a114f74001e080085f2e1bb880480802c57002cd880480800527004d98806a0318240020080082102d26c800a035e80007a086076f000074806613ef400018,
  0x8100330005a480480800cbb36d85c8076cac6f80110821b4800d87a9f6800fa0aa6f400268d12080060080015b08001f7018aa9013e1f1534025008025e10f5c3480ae080368b0380a0803855f1b00010080b2690019508072080034707446c801435979400300b840dd000004803a1f7d9000084892e000e20801aff03a7f4823a1ce138006e0874a49000034805808042b50014ac8006396db0006e89879c005e40dbc8003c08009490b208081160802c0f000eec82aa080110b0cdb0081c8084f66f000210801408190cf000bc8804c080035908006fb005971000676ff5c000207c8e00030081191b000140801e19d5ac00d008001df0bc934800c080085d07c68c8020047c24002408017e9095d2c800a2d3bd0002a028e24007a08095bd01053880d80804bb3019dc8802808054e900466880740803f0d0440808102289b9403d20946d8030c02e7c00036,
  0x837891000134800a47575800306921a8000c0803925000540801802aff0003c08001e72e37888056090565b00003480189962bc003c2dc1e4004201ce400312080033d01f8c48336080031d00ccd0819015ae30001a02dfec00540809851000a248024027fdc005a1208c800b40811bf10005b08022089bbf3000024804e08003b3393e10801829934000300801a2317e860801a080374f00adcc801e083faff0003d0800a08011ef01d46c800cbad0ec0048080114752286480da080018d01b8008052080064900608480da09a76800640a4e20013a080a5a700160482a40810c87001194830c082e83b0006cc806272ec18009008001af271f4880480802beb00678880221303ec001a0800b5d441460805e99c1bc000204b320001c0800167017808801e080340101a3dc800208033a302f738801808178c90002d8802208106eb0009b4803608008ad0b43188008086c40f000028802a,
  0x8008bf00dcc4810c0fb7fc001208006490032e880140879a5f00002080181dc170004c0801c2b197ad8802413479001c8d83600004a080582b00074c80ea080065b48813882440805f99002af0830808091d9006b00806a08019db000a14801208003f1004b4880360868a59000054802a20e1b800060aa76c005a01c638003c025e9000081c0600002a0849a4005a0803aa9006478803a97a844001408582fb00010c800a08001bb22f758808c080094d00347080183d33000034080388f0027a880444a4af0005aabe50c01b408001c9018564822a97d3e0005a082994006403414c00a2080aac9005160806e08002e70287a4819601ace80270082c18f00040880180834915000048809802f828005a10520c00300800f290015ac801e08000e5086a08801e96f9a4000a080098502ce08800e9cb0ec0006089d3f90000b0801008072cd00aef08032,
  0x80005908001250d1da9003208000ef18e3a48004157fbc003008027b303b70c80060809733001230806e0810957003cec80700a602c002a08000950a8d20802a0850bcf00039c812808f4873000014835443df6c00280800ddb002de4807425fd2c0060088ce2b00001c8072052ad802080802be70208f8805408006df101a0081a00800a930502c0800608015650249a4800408044230037bc80420312780008085c07500026880064f304c002e24591000860dabf4001608000a308001a3187d89000c0801e2f00252080021c11bc00640803161052e9c8006204888004a080016f0231ac8042905e70000c07386800ca0807d030008c4868608003d708dae8810208009ef0695bc804c01e2c4003808008a50ea74c80460800167029fa0800805a070004c08000b308c62880020238340004080364d006eac801a058048003a0200c4005c0815ef9000104800408013450497c480743aa3cc000c,
  0x9366c003808009c7001de480c40800b6fb53c44806c01f50c01700801517000f6481ec7199fc00425b47680046080011b01d214801e082637b000900800c08021b3002f58802a0806ff5003b34804208a7809000030804808003e51240808030080c4550008a0826c01db48005a080079d01c67c81c2097aea50000108142baa98c00140f95ec001e09df58002808070bb00331880021fb034001008009d9002124802a024ea0002ad36b3c001e082154700075080020f02d400ae8ddcf00408080b6d70006e080040ea34800420800595a5be14803660f49800360800f310b3bec82d20a4b7800a208003b900f6c4800a08072fd015000803859d61000049e1e58006c080042d017610801e08015c508d6e4819402b1d4008a0800be9029e18805a0800371018a04800a080011b0ebad0802a080021d008a24801405ffa4001c1aef7400e40811aa100021c8096,
  0x7560c011c02005c02c208044a1011ee0804e0800199020e44805a07f6b000ae08018fd0026f480249bdc84005a1696c80002080042d03e044803c09ee7c1000014804e713ce000460800df34e524483fc0817fdd0000e480020804801009cb8800c08003473bc380800a04a91c0002354518001e025e14003a080161b03637880848885d0002608044ab00073c806c081495300125c800c01e70c009c0813d470001b4812408000670f945c808408001b700bb2c803220d8f8003008016b5000b188040081574f0001f8802606640c002a0800125398068801c08037a9000ab080a2239b2c00aa0823edb00111880cc08016550a7f208444080189d01b238808402141000ac056bc8001808166e10005b88054080023b0077a0801a0d7fcc0016080011b0232808020080004f08000b5051dc1000a080bb4300032480660650a00042081e34000c8b0a64000208003b90c9c408076,
  0x8121e1000d94809c08059b1000b14819e08040df0075a0821034d14000040805f33023328804a5b66c40004080025f052fec801e05b0200012078f3c0180087264001a08024af003ea880300805d650003f880105e009800143447a000f4080e2030007c8800e0336c4002e092d00005004b22001ccd76aa8026c786cd0000a5898fc002a0e0f8800123b9ae4001825d5ec00f805ce04005a08128a1000190803c08023e3004538802a1172b4001c080065b0035ac8090080a63d001794810a02e838005a055ba401200805c510098ec817208000a7080044305fe8100600802b33021cc0800e0800137162b24802808000d308001cf103735002a0801da5039300800e080008352acbc8076080030101d83880483b155800680966c800160800043042d7480300802605007dc4801a0804c7f017668803c0806053003aa080420845f5300035c80460800503005cd0805a,
  0x1ddcb8000a0da574001a08033a1002170802201b2dc004205836800aa0686b400820b9190001e0800f43003174802a0a25a0015e080c997001b5c814208002390e3fa0800808013c3004e50800a03ad1c004e22542000025548b4002e021b4000d21bcd2c0054db15840080049ad4004808103c300040c80d825f21c02141df57403241cf2840074080d5c10033a4807216ce280018100001f8baf48800a08001b10091a4803c080015b00b034807e0800ac1006e40804203ed3c0180080059f016a64809c0800db70022ec8072080069d08736080440498f80006081698700070c8006086ea59000200807e01eab4003c2a0a1c0036080622100052080300814513000340805a148154001208006651d2ec8803008006cd02e228800608021c1001e5c80720266c8003c0801fe1003da08016084108d00003c80500303a400c0,
  0x80150b0ea420805c299b5800760daa8400480837e2f000054801e080049300d530802008035bf000dd08006080fd6d0007e480781043d4001608374930005e88038082926f0003b880280801021003dc880740803ba7005ea0805e080080f0391a4806608000a723d6d8801208029e302ed7c801a0310c0001c276108001a22e51400360814863000188800c08014e3001af0803a0800bcb00246c801a02eb6800160801bf705c1fc8044080265903d55c80220801a7b043110803808067bd00734080220803fd3000a7480500802a1d0019f48046080010702c4f0806e08049e5004cdc849208004c700caf0800c08b169700009882ee08018c70087448024020594000a0800061080035b02df010012098f6a700000c8018080030500b814805014c104000a08002f5007548806c08005651220a0800e21204400048ced3400a466f1dc007e080146b005648801e08656950000a4800a01cff800967ec9b400200804b650189348072,
  0x800d0f22bae0803c6912d80042080004708001a5094945005408018350021cc8026154610001e11e83400c4a0f3ec00323fa20800547d01200082086b5310001d480806040dc00460834fe100087080120801ec7002394801a37751800040ed63000aa08003a103ad14806a080adf9007038801a608024005828232400c86d12dc02980800ed1001aac80c8258bec021cc6b8c400100807673000edc82760800e71002970804808003970868808018081551b0006f0802c068338002e11697c0008080316d0050fc800a08006490377b8801a080589700adb48006080059900348880ae08032cb0023ec803631229001000801e0b00b550801e0418a4004a09e120006c20d898004e080016108001f70a6305000408012cd038dcc805008e7b4001c15ae3c005a24c4f80744080009d467490800853ea0000240802d49000aa880360cb9d070000048016,
  0x93742001800803d730020e081b60537bc00243a6fdc00340800b6f1021ec8026085257f0001d880281633c8001a03f1ac000608008e10537c88022080115f365fdc8006080214106c318802a0a56e400200270d4002208009a306c24080020a9c54003a081661900019881be0240bc0562023418003c343590005008005cf012fb080340802da90009788018361818000c4068c0001e0cd17c004408052ff0006ec80420372b800600800107049e08c03a0800935003d74801a0f985000360801a690a6fe4802a08b33000121bcd9c011208000e508001c1024ca900600800a9701c4b88054c06ea0011608000e50800239012e450090147064005a08001151a3de080220800905021024800605eef000186bf16000a40804f7500894883ea080103f0017e4825203e7a0004c0800ad9009288801208006f700450c802a0801de100ca50804e08001b726c61c802a,
  0x3a4ab401040831dc90000bc8048080083f00440c801208054fd0011c8817e0bbd640036089840100003081821987dc03cc04529c0042c0965000340806f530064c88050442b6800120bceb40004034ee4004808031c300432c82160800167018c0080602cdfc00060a72380000e080029300bb24801008006a301a16c80180815515000174800e29ad780090080187d276868801c080051500ae60803c02302800120804339007d34805c0f00dc000a08008c38277d8808045bee800880812f710009a8808a2363ac050a080026901560080020809c2f0001dc801805a4940042080c46f004a78802e43a01c0020080296502fe9c800c03694c00300818df10000d4800608170530000f8801e05af94008e0800ce525dcd0804a03808400240852985000104801e0860d8003c0802e9d02e040807c080010f1e1878801a081a2db00008c80460800f0d036c188014,
  0x83cd63000284800608001393dd740800c5136e8004c08006cd0084f080020af1cc008e100050001e0800119059b7480b408017770ecb8c801a023ba80072080050b0c70e481420803191000bd081d05924b0012608016cf013c4c80ee0816655000258800e02159c001008009eb05e86c801e0573f000120800833005f94801e5ebcf0002c0800283cb4cc8802e0802d4900195c809201a768004c041460006c08c6df1000018803c08008bf138390801e0495e4000e0802635009c9880768cfeec0050826cfc016208000df014be8819e70a524001edc961002f408047990227f8801c08020e30044d080a28ee7a400382ced54005204c218002a73b8640036043518005a03e514001860e3c4008a033180013808010b10958b080a810000070800013ac92c100367e3b3400320806ebd0015d0801c2558b8003e080032b08ebec8004,
  0x80006503227c802a0801d87038540805216c854000c0800cfb01005c805436c87c0096079bf0015008000ad02e2308324725f580036080023b080052900f4bd0012080bcd1000348808c0800043080007f0abfe1005408005d100e818803c13660000600860a61000140802a04bf04000c0804505003bd4800415f3b400183b61b40014058b04000c05abe4006c1589b4001e03d718003cd3d590000605d014001e080039705ee58800435fb8000149b5d18001e01d14c004808000ad08003f5090ea501781497cc005c292d9c017424f9a401e60804e1d003a7080f408001252c9568801e083c00b000684800e07a6f0007008002ef00609080980423e00010043140001e14636400d208002dd08d12080060f0f54000e194798005a080033708004a9011375004c08081b300324c807820979c0036080044900e9d0814608035ef001174821c,
  0x80040949edf0803a36f87c002c0804a4014208016cf0cd680804208008e100c864801e080832d006cc080320810a4100026c8012128378005a09c704001872f9ec002e606168003c166380000c03bf880026081544001844d5440030080d9730081ec800c08085d300254c80120803ec3013e70804e0bf4dcf000004804c64719c0024034a1c00120801147001a10800e6a34cc002e0840e91000318800e3ae67c002e64404000560807bc700c4b4802409626df000014813e033cb00168b7878000ae3c542c03c0060adc02464f6328005a0590a4007801b02c004c080a9930003848086087284d0001708004029988003c0800bc30091b08018084a5f7000060804e0800cb304b12c8026035b78004602bd34000c0818d750008ac8048080116f116ae480062dd5d8000c19a82000025cc2640024,
  0x3664c00520879b23000060801e080094d0064bc803824ea8c0012080152b0136708006080048b01564c80ee08000a3016578803802d1e8023402473003a869d300018c038218007c0801297009c308038080006108002390ce481401c080092503bec8805a0224dc003e088e7e9000058801e215b3c0012767458000a08040a3001ddc800c64f1dc004e08001a5da85f0803c08048b900f588801208001af047acc80300801f7b151a048024080011514d114803c08000b5d00ac480060b3cb80072391d6400f086d90c001a0800233080061101171100548dba3800d60c4f8c0060080109118fa2c8014083f2630004e4801c08952c3000024802408002a5817104801e08004a9058de8803c7f1940002008002dd7d61808058080033d008490803e0818e8f001f048012089810004c80e038003c0241e0004a01a79400782d1f0c009a080146b0e533887402c5e38000c,
  0x81970f00253882fc40000027c1ad6c06a65dad400020800af3004c1880041bfde00006394c5c00020805b49000350803a0238d40026080ab73001c90800a080565f03453c803803ce44002e03741000200a9310004c080553d016f388056080a98b00476c80180814be7002f2c817e0800df3001a40800c06fca800440f87a0000a2e028400ae28737000aad0c43c00642bb39c00ba0800e1d404160803208003e5db6f8c800c1f634c01b6080233301c4a8807c080004716fd4081622a5c04000e08021f1002aa0831218d19c002ed159e0008c089f33700006880220801d8904fc8c80781c0a1c0048080040706e51480aa03575000ac080137b0167e8809c378d20011cd187c8001611877c01c8085d3f700003c800c4cd55c0038071974004608018b3206028801e08737bd0000cc8002080122b0c6958800c13fdc0001e,
  0x8006d3002e408186080b5af0076ac842408003cb008cdc80120800b7b00c588801428682000040801d7b025ea8809608001e7c756e480b408037f700b124805a08025190544b08092080032903394c805208047ed001d8880c608bddbd00002480c265a028001e080201d019da480120801625001888801808044a1011cc8800a0800511003954803c080a4e100e5d4802608001b1080049d01d5f10012080e1fd00247c803a2633e800480800bcb00d4588014080e045004c4081380998509000010816e081cab3001c2480ca080033502b3e0808008d7afb0000208010080305b00ccc0801208000df08001a501c4ad01ec082f5510005ac81ac08093b3000674804608001eb0e0ee080440802bbd002468804601fa04006e0e80d000940acfc800720803bd100c204807808011c3002664813208004fd0800685004d11000e080a213001544800c3eb4ec00ae08015c5001000807c080244300ea4880620803daf00f8d4800c045dfc003c0801b0500083c80580800a750048e481d61bae6802b0,
  0x800bf501143c81820497e0002e080051b0034d4800e085523b000038809019136800341672200012080012508003a905ab95000801dccc002864c22400300e438400320363280172088077700014480244df28c064a080007f08001672e9dd90018081d50300155880040f3360001e0814f47000b94802a3ab45000380ef92000300876bb30000408054073d380028222c1800081e278800ae17694400d008000e508001670767950014088735300005c804208113ab0040d0800a5636c40014029f84003408000df031bb4801409455c000abcdbd0000201d8fc004c11cebc0002080011b1aa59080be1532f4010e08685f9000078803c02418000500809ef9007760803c17e9b8000c01f970002808018d1000c00806c080bfb9002238800e0866e6b0000748012080071f0133e88048635ba80006080033d080060d008e1d00be08002bd04083080c8,
  0x802573002c408038080041b00911081b408001c913c7e8803008001f703235880a408b040004608e681300005480380806dcd00182c802e4a6da8001e080112702028c803c084abc90000cc8042080036d431d90809803bc00016e2ecf5401f806f0c4008808000e501445480ea01c41000e603e9740102030980004606f57c000e2aefa800460a937400180803ebf019434800c095a24002c16a254022601b360002608007270496fc80a003885c003811cbe4002e444a9800380800a9f169c4880580802add018d98801a0800d2d10a00c80780803be104267c813c08011c500452481c40806b050007cc807e35f4c80018080241900333880b222052400960800c3108b7b8804e061074000c080b1070007bc806c0801b3b0145d4803c05b8fc0374083c413000074802428e1c4007c0955a6100000c8014031c4c00060800971008b288022,
  0x80c6850023b4805e0801bc5016aa080ba08004cd15b88c8050c0c9340012080022308003710169790034080027700a8c0800c08003df1fddd880480781f80056080103d1c9d8c80161f6ec00012080011b08001c1032335000c080f21b000f6c809c2abacc001819de5c0044080468d005884806c08001190a0e34809a083bea9000378805a08002a578e97c803c080094d0113348078080026b01c6bc801217d3d80012157b8400064e3318008606376c007c0805ced000aa4800c02bddc003c95c8bc004e080052f02b878800833c5480018033938007c080c775000150800c0800e7d009c18801e07b8f400480c9bdc002a08486d700004880540be0b0000e080570b00120480660804bf700077880b40808d9b001d00811808685000186b052000540800529013278820a080021d080029504a12501220d29a0001808082250002908024080156721bfc880a80801183181478802a081ee23000ebc8022,
  0x16124401a0081f2df000254805a0289a0022e08218570001248028080283f008a24802a0802a130542a0801e08012b9013794801a080028300b590800a03357c006208173710004a88048338858001601bc5400663908d0000803184000060406c4001e6c98d800b8089da8002a08014cb218ab480ba1d5ec0003621a284024008004551408d48102937110018808044830033408070137ca0001e033474000208001510b19208042082c6c0018730844002847b20c006c1274ac002a0848e110003f08038035980005408008231618a881980814d85001258804e08086090054ec806493849c009e08016e5000bd880a208005ad02d3d480e40734d4005a1666b80016080080f9d362c802a08016b50b2de881640f4c0000ccd404e800340800f6b007200801803db9000240fa51800fe04d62c0138,
  0x8169a50000a0800c08008a5054a48801e17624c008a0804bad00057880b2dcb80400920801709026470801c0800119023fb8802009cf28002e196be40014080364f0006a4805430c0f4013c07335c01026260d000740859417000058806a6bfae40080109234005e01eb2800b408019a901e750849a23d304007c080810d0117b480240802419128f04801801e00c0044080020bcffd1c803a080015d4357b0801e080003b3238a4808005f58400187e143c00d80802be7000f74803408001a3153984802c149974004c080004f19dd5480aa080228511ffa880360801c8d00916c8040036c840006081001500021080260801d69017ca480244e2e6c00423747f8004c080055100ea608078bda8300014027218001c08017c926bd1080420accfe300000c80720842aa30000a8801a1a13a401a819838401380803b590250bc811c0807faf00193480f4,
  0x801da5004fb480760800977013f20845208000470516a480340800985143ebc80180800af1001e54828a080051506967080942d69d800aa02e354000608014330040b880160817063001a7c803208251590001b8807c246cc000720800709003bdc803608027350e0250800c0803d3f04a0b8803808016750409e880cc0243d000220a3404003c080fe7b000f9c802008018b903361c800a3f87c0005c078298000a01c38c0062080317f000730806c631fd800700802267003a98803201c8a400ae01af38001c08003d79f6c008026080f63500017c801208012df0b90b081240800a9301d718869c08414590001b0800829cc00004e08029470088fc8036080244d00bac88016085b80500006c804a080531d00c51880060cad14500000480227531f8002ccf0e3000060b2c54003408006072d756c806c2f205c005c01cc64001c1e6fb400320801d5d0012d0802a3a3a2c001e,
  0x8000830e1b7080540801aad006fa88054177a80008c03aee8002408a83b900002080d6b3f3dc007a08002bd0e93808060080024b08002510481c100be08603ef00021c802a95c97000020291ec005e09656df000030803806fc400198073e70024001f93000ac075dc80066250d1c0056b1a0c002dc0800827003958801c068fd00066080006b0a718480a208014bd0939c0800c0842ead000048803c08a6ff10000308008080135d204be0800608004c72d93ac8040080003b080011907548d00f037fb3c009e77d4b800046352b000c651849c000c0801d21175ecc80180803577082f748050060f1c000c08005ab0090ec8072080946700548080640b0898001e080a24d004134800608000653b619080680934a000103e5f80005a080055d002e2c804e222c90000e1e51ec000a08002a5010200800c0638b8001217a7740030077f4c002c,
  0x800a63054118807c0805219000510802008069b3005bd08010039f300110080251306a99081d4080047f030f9880962eee740120083f840178090477300002481fa7271f800540802753000950806a19107c003c08004eb7165ec801e081c41d000258803c0694b0003c0818b9f00034880c203173c003c081e9a90004ac805e081dc410000c0801e08190d3000e1c800208000b5029680800a080224f03861c801208245c50002888024080963b002400802c08abe5700006880846969a0004617fa840050024acc007608361630001088014191620009a080227500a4dc801e06c090007a0bc37400e402853401140801931003424816e08009230485f082d6033d2400161e997800420803c65008c1c80360802e1900fb88801208a8b0900003c800c08111fd0000fc803c080038b00ef94826a0800371010c2080085e9ab0004c080434f0012a8805001e9b8003c08da3170000208028,
  0x35520003c08086801b008467800de0878da90000fc83b0081a4c700034c8060027c340028081227b0001d480601acebc002c080015b03ad2480461f97280032080d5910002a480040800aab00c14480180805a8500033c807808008a500bf94808a0bbc38005408000a39214b0808c049238006a08f2dfd00003c80087af614001608012730234d8802a22575c003c66bc1c00380800c7700149c8018019ed40048080024b0087f4801e0802e5b0028d0806c0854fad000158806a08015c51a2fbc80240800223119d6c80e0080082703bcec805e60a02001703efe40049608004fd105864804a0a0400008e06354c000e09e5d3b0000088022433e54000202378000d0080137b001aa08042a8ad1c00128139a8003030f8b800540506d0006201a77400120d8bf800160802a0108697c801a686138003c2f863000b4,
  0x9b5e0002606275c004e080098500f6b8800c08016932fe660808ed4c00400302cca0c00560b3a58001013fcc800aa25f0cc00a60800aed005f28804409d5a63000010824603e06c002802aabc000876bb440046345d680048080044508005d10037c900200aee9c10000088052080025f00780c80c2d64780016808295010001d0836a080fc410011048012223a580014080b6a50007d080400fdb30003c0803a15003258804e35c8140006080976f0012f0803c0aaaa8003c2a330000020736f4003c25e28400ac08000f10c2e2c807e08000611e65d0804a0800d21001fc480060800977006f70802e08008c3002124801e080095505803880ce08a21810000648072058c5800280800ceb7973e880920812f9b000b5480f4dd18c400144958fc0162102670002a094da63000014800c08016e5001b2c80280802f7d0006fc807a08054370005808010,
  0x3b4fac0066080015d017c308010080050b20df308002da53cc004e0800907020930801601bc2400128ded6000020807e29007d1480280803b11000dd4801e08006f1019b90805c19c53800a801cc28078a08009c7222b94804803bafc0008059fec0004270f0c00382eb01c002a983f380078080c395006998800c100003d5420008018093d30000a0e98ec0018094316d00000c801a0800c2f07e058801608031ed00300c8048082252b000624808c240d340046080001708000672525e9006c0800d2131812080320802f7501339480160800cc701cb90800c08ef40100001880180800337219f18802c080092b039f10801c8b288800140801655002b70800c08015c504cd188030063f38005e080fff1000aa48006080002508000e51623310002077674007608000ef4376a08104086c5fb0001188418080060d0af2788126080fb0f0005f481a608004c705cff080e21f6fbc0020082d0010001b48016,
  0x805e2700032c800a080049314d79880d8080029325ad78832c08055ed0005308070ad10f00198087b503000120801e0a46f7f00000c80384c6a9c004c080085307401c800e080e39f0049408084080076d746878805417b910007e0821df30000dc80480801d950029ec801608070cf000dc88038080031302eb08801c248a30004a080074f03fae4801e080283d0a92a0801c410e3800840802e010076e0803e02a9dc00b40ce66d9000004802e09312000cc026ec801bc08030e50005d080325ae35c04b60efe0000227a89a4000c080001f386b5c800e0d2bf80022080229d0049bc8018bdb9ac008a0800029080011908ac01000e18dafc003a1e8df00038080022d00c7008048080004708000e903bbf1003408053ab0009188032020adc002408007bb0081048024b1ad540058249ccc0002080092f0059e08004087888007e090b7c003808024d90044fc805252d9580026,
  0x8228a801e6080127907c0948022350b68001e080828100213c800c08009fd1ffbe4800c08ab1eb000054801e083423500030080aa084d561000034801607548000800800a5700188080700800335520fe080bc175f18003c56abb0008208010fd006bf482f608090070080c0803c0800287042158803408069830074a080ba08006d900482483f8080035b02e22c802e083a4410005a0800219034c002802ee54000815cee4001e0800bf55ead80800408001a3016c088042716d6c000e113a3800183018e8002a0800107088d74807208b750006408003713123a8800e565904003c080051728ca7480160800b030063d8801408017330024408094080149911de2880020802a1d0024a480ac08029e301bc3c80561578b000ea0807aa500868c80b408002931a71fc805a062ce002260832f510001748042511ef0005008002f515e17080340893f830000788068193f28000ad408bc008c,
  0x3625800360805035012a748002096f280040aec94800300801d210581e880560803f91000914801002cff40018080008908002dd0615b5001e08013f31889a0803808016f9000a1080041e226800021cc1a4009a080193301fa70809208059bd0005b48016080017b0800295010aa100080800a810115d0800c0ec498008e083a3250002f4802608025ab0031f080ee08023330823d480cc080036d0aa61c80080802bf3003a7c820402aeec02640801a2f0f98448016080474d0003f0805a0801b250033e4800c01c4dc001a0802159052a3082be05d6bc004c4cd0ac005a0802c9f002da88098127ca8000408046270006308044075c680010080181d01fe4880180800e4b5010a8800c0861bcb000060800e0d6154007041940c008a0800e1d12dfb0801467e248002e0801ab900165c803005565c00aa0801345163978802e02019c000e020aa0003408003017c2eb88090080bc23007cc88050,
  0x78c4f400d00ac944003c08060df01ef24805021f65c00ea0867099000068800601c8ac00f608003d702299081d40853d0b000158801c0801163002a3080440a2b0b3000008802aaf760c0004080232901c13480540800c95025584804205f9a0009005fd000108095bbbd000030802a08006ad2a0f9c80123363a8008a0809bcf0001a4817608009a300d5f8810008014b70072d8801408000a35b47d0800a0805b1f002ae4804e085d335000060803edcaa1400d001d0f40140080a9b100264480a002c4e4000c01fa7c00120d3ff8003e08012b5010d248016261c60006c08000c72bba38802a0aa76c900000c801a080052f7abb8080d608378310001448002080336b005c90801208006c5019e5c80a008007e16db69c8026081ba150000a0825808030d7021bb0813008024d70fd59080320f5e1c005a118a08022c33ca2000d4080467f0027e8806a080013d5f352c8038080025f01790c8046,
  0x802581003cfc855a0232b800400825ce100022880120b57ac00021dae00001c080019900d188802a08027950865a480020548b000280801529005e20800608000c101f55480540801a110ca9bc8014080648d0144a48054088bca50000f4803c16487c01000f8f7c00500271e400580817a1d0005048020a26f2c000603eeb800d2080003d08000e50b0a7d006609b948001c55c9e0002a67425c008c0801d3500802c802439d69400360b924000ac0ea82800081d6c38012a08009a325218c80020818e710001008082080007f080010d041f7d0002080345701449880b802e0f802fa080048b23b2848134080038b00438480ca08002952989988012a3329c005003241c00705b782c0036181db80038023f78001c0802aeb001da080742cf978000a0801ec1002c3480060da0e8000e080a56d0005e4804023f09400960800fa12c77b0803e,
  0x253cc0262080007113a748805402b44000500516e0000a42a614002a08001cf0228a880488d55f8001408001df00a180806a0801bd100b73c800c19790400200820b4f0005cc800a29d3c0001208003b3acbf0c80260d3a50003c0db028000608010930449ec801808000fb45c1b480280825fcf000e1c811008052090005b4808a080cf0b00152884b40800f0d0015f082360804ab10319c4807e08034130533d88058080048b095d48807e080093500ca74800c080003d0f731480f208d40fb0000208012bcd9dc0028080038f010c5c802a0800a9f002a788006080139100183c802a08007e11de2788012082b2a7000444801a054320001c080052750be4881be3d6e9400040803e33000f6c801a026ef0000c8c3cc8007001ff08003c080415900054080de0519e4001462ea5c0006080078d011030804808000890800265062bc10024c02ff8005a0800c25361e448132080217300b3e08202,
  0x8000650ba5048002080078b00cce080a20801f67006e6c802e022740006c0801e89000d3880145a46400004080303705efc88020dce418001004dc8800b408007cda5a9b08020b3ef1000640eb9f800480800a6f00712883320800c5f02f494807804cce401a2080624b00c6c084220b90ec002e032b20002c0ae155b0000088028080067f08007c30033d900060808f1d001a4c806c086d55500002480021b65300006080da7100283c80163f0978001ad388ec0064080024b00827480020b1008001208409b70000bc805e026d48001208010510199ec80480814ebb00215480123f426000180802ae3021450806208062830095e4802e11a870005c0806697018f8880720800bb9074adc803a080004308000650d98c100060f83dc008408001f363827480b6a3dec0029e08d389d00002481c436a87401020800257020818800a08350fb0001448012c24840002a08002f50800407014c350020,
  0x2668d0000c08068ff000388804610ef54005608046d5008180800a081e7430000e4805a0804735000be88072050db400321b2630002e0806c3500072c80361d2398000c088350003808162df000320803c6303080054080480b001f0081c80382700054080136d002ba8804c080074f03d590802a0800f59000eac804840ac1c00780800071048804801e080008b08000b3151ce100364fea14003205f710000a087855d00002480784735d4000608001d304af40804e2bd46c00840b057400a40801145001d448064080066500525c800208001b70133a8802808004bd00a0c8820c0801f0d005fe0807e08e868500001485ac045ae40028080232701d4e480121b69a8001e0816d3300099c8020080021d011734802e080047f094f8080020bf7ac0016080013d1e7a70801208046b1000ec4802a768ee80042603ec400383d291400640a7847900000c808cbe2aac0010,
  0xe3e7c00460800b5d00160880360ec7e40120023afc005aa5dba800da2ead4c00366d7f08003a080021d040adc8030080033d070ecc801808005b30439d4801e080170f01075880ec0800c830094c080c60c7858f00000480a60800b5715c19883f208c6eed00003481200bba54001c022bb4003c050e74003008003b901dd84802a0800685bc48a0805ab6f6ac009008001b70800565010495008c08013d50022348036591ef8009a08009ad3dcb3c803e080e72f00062880940eb830002a0805f95001ddc803002990400420804fbb013398807a0800dd51c145c804e2967c8002808020c5005fe8802449f41000620800acf01a69c80c609178000282c6370000875dd60002417f668008208011630493748060b9b64400180b2ddc00780800bdd02d9e481aa08013bb0e98e080bc22e428057a0800277022ca4800cac5ccc001a0803feb033788800c,
  0x2d177c01dc0bd28c037e0800655050e58800a22ac34002a0800445007bc0802c08016ed035588801008106c900106880020800a9f00598480e407a29c0052066048000c080156712c540807808088930102308014110498005808269800300803cdd028488800808334db00006880a208a08ad00008c807c14df9c00147c9ec400d07852d4006602f65800da08002cf060b54803a0800649025350806cda8668001a080006108000a30c3f2d003a0805a11007d10805a316fbc002a08004270343388186082652b00015c810a0801183016fa8807208000d3025e64855808031450089ec800613f91800900800305164378801004b468000c0b9550001808020110008408006080006d08000c50d2ce5005a1501800018039ff00090080c6850002108036085635d00009c8038080013901b40c80162d4c6800500803cf7062908803c0800c0b018830802a0802f81000784804c2394b40020,
  0x1edb1804fa080052700df94809a080188f08832080260801db700e1dc803008009e301708c811808003df7f386c80a40800e3b01aeac8042027de8000c0800065080021d0a8021003c0800935084008801e0f053c003a1d1858000207dd34004008001af038fdc8042080292304047080200814035000310800a080118d07ad6c804208006f1005a18801a082d85300005c801c0800a85364f148026083abd7000460807604c9d400d808006650659c480c608000a7080024101f21906240800199037fb0807206617400660ca08000083aac30001008088ed000270804a80704c000608003fb00877080ea08105bb0004f4807802ead400600256040024080036d1e68ec802a080bf5f0020508006081381f002924800a08000c1140fd08002092c840070080475100324c802001e7fc0054080138103074c801602e8d800480800aed02ab8880200800d4f0cbc98802e08007d301190481ac040654007c76ce6c0150,
  0x74a4bc0048d23b940006263b080008080179b004ce8800c082028100028080f0080f5b7000be08040080092309d560809c3960480020339068008808039fb01b408803608001b708001fd08a09d01160802303001900800c01bdd800160899ec90000848042092a18035608003f1d5144483d20af7557000008803a080cdbb000b7c8012151d70005ac805d400141af014002a0817ea9002120800ab6ca9c002a18a638001a08000b34a891c808202e9800002037064006c01b61400100826ec7000c2480121fdca000444ea138008204dc4c00b608002bd006b18806a08017270015fc803c025644003808001d3009adc801c80d7a400300800af30068c4806c08593650001d4803218b9180052080015b00c51c8002055810004c080074f004db88084080091d029a90800815418000a206a43c001c0276fc00de0fd9f80180,
  0x1eea0027646ba5c025816da240036077a780092039d1c000a08003014428608068082001d0000b08078080017b0121a080120827bb300042480a20241880084081e8b9001510801c08003ad0950b88002080006b0291c480124c9250001208019450864ac801e080128f00113080160c618c005614772800220851ac0048bed48400080800f4d00127c800c0800b89001e94802808006070160d480683c5ffc006601e41000360806d610021ec81c0a1037c00ec080e8750001ac80603397cc0018065ccc004c024f840042020b2000360806155000b6480180d16c400320702a0034008001a300d3e081ac08000e30a26f8806608003710d753c80281f32cc00fe0818afd000a908022092f9b90000248002080061f1595c8803c08004b10800607007c1100581f6d40000e0394c40052060d8001943cecc800fc080392500cb20808e,
  0x828ad1000a64805a080007f028e38801208067ab0204ac801608030a3000bb8801408045ad00eba0804e0800c8901765c80a00802c2309f32480420800593103c80800eb7815c02340810bbf002f8c804e080020b009ce082620808cc50007bc802a0aef78001a3fbb340004224f94001401a74c00160803cb500c04880500235b800040800029080004906993101380800133080035b063061003008002dd14d2408002081fd3f00076c801e0800d85066d00800ac2a11400a4d1ad7c014a080082101523082ec083938f000648805a099c67b00000c807808043ed00045c814c08002bd1d73bc806a08001150138a88014080016700c800806410000112d2058804e12ffb40020266a4c01540800a9f0492b481f2b74dd00020043c10001608039bb016a3480328acd000088080446f02be90800e05720c003a08000e528ef6080620804679012e7480061fa89000180815d690003a08006051fec0054080560f002bcc8226,
  0x125e5c001a080f8770005a88016039a44003e4535c00012688594000c080009505d77c80c0922a24012c08adaf100009480240801b8300cf1c8094025b3c00a2091de800140815967001130800a08000c503186c8054081e05300174c8014080624b0002d4807e0801f6704beb0802201a73c000e377830000c855a480004080467f00405080440af3580084089a9c7000020805a1b6be400b217b938008c08fef00210443770013e084aac100005c83ee08f4f5500004880180829c2900013880740801df5051e6080041e3f18002c1d8dc0006c0819eb30002f880040808927000ae0802c08074b700150880100800199050a1880d8080030101b2888030040a58001802e63800507e1c78002e08005e7264d5c800208051e3004ad88018080106901274880a0541e180030029808028a0802a6d00695c800a0801777036d5081040808ac1000b38804e,
  0x801979009ca88006cc62940078041c9400aa080507100e3a8803c08003350e3530803a03336c00b4081479d0009fc802a08003f100d9808032080485b001c3480120801307008618807e080352d042ee480042c79e4005a0801a4d07c14080148d8b180028949b78002c50305000be0812497000f2480d4290974010c04314c004208021c10c24f0821854ab80000608036350266ec82ac08533400b2319c680020080075502d328800609288af00001480220800283017898803806ea28002808002d7008d188018083aa03000198806217bd74002e08064f9002028807a039364021408001cf1d46e4806c0803b710123cc817408022f700b4cc8030080594d00eb148020080097700192480066014f00036080099b013304801e081087d00102880dc088c5000b4042048028808000c7cd8d68802c0808ad10002e0805e094d4f7000024811a0801e07161f7080202220d0000a,
  0x86bcb700015c803c08009fd12a734811c0c69129000004802808001d30a44b480565cc3380064080076d025c8080e0080085f0f9d40816616df6400720800f0b0d17f0804a08085ff00371c805a74f948003c1df3b00016080028d01dcf48012080138b0093008006080042d0296348008080102500801480100802f8101fd6480c8cc51ec002a24176001a2080041b01a49c823a4ac8c800140800aa9288500808408341290001b8817208006a303f5ac80481ffd1c003e0bf288003c3b9e70009a080b21f006c2480a42c032c001e0c1558016e04a404005e0800107087e40808008288850008c080120d231400100800f17011874807808007f701c3d4804208001a32a49c880841fd58000740808e7f0012688040075048017c080f9610001a0839605f384004e08006f705cd98804c080033d9b9940804e0d92b400bc06da9c008e4558b000064be6340006,
  0x810003001780800c7dba18000c08009a31ef1d0800a191c94005008313c300028c803005c59400120a8898000408faf000380811b150010608078080009501b0b0802e080dac9000114801a07bca0006c08004fd436af8808e0800d3d05742c83cc029e2c0290080059f3a3c1c80360803c710012b880780a409800120801229016ef4803c08002871592bc803a0823680020080d69d000fc88004080000d148740802c034d48006a080258d001d04807208024bb00cc30804a036a0c01840839dd3000294800e085db930000b880040801d21045e1080542a634800240802531003900805c080af4f000b68802202e70404d68270c800c634b5840022080d1690005588092084776700035c80161902780012080545f000b7c806c080010701437c803c08098b9000a2c801a08007611de310805a97f3cc002209cfd800320809d9f001cb4805a08006d3016280802e023b440018,
  0x8000c108002dd09c37500e807896c004ed0b240016a031b2c02860802b97007aa0809208031390034548028186d44022406c6bc0028777e940056565f28000608003fd0040cc805436811c0034080017b65bcec801850b0d400500856779000164804654fa500024355bd800b4370c80002c08e680f0000388046080002f0fed9c804408008bf00301480843e27e400ccd32b2c000c6865b40046c99ff0002c080059301b248802e01ad24000c0801f7b05f814803008019ed00e04c8012a43b8000200800029087140c21a08018b304cbfc840a066e9800887b4ba80020080116317eaf8800a0d4904004a0c650000100259e0005c08008e103a568803008006fd00c2d880300c1258026802b8d8004e0805999022b54800602d7b0001e03ed0c00d2080589700e31080180802e7f0071a0807e407ab40032,
  0x140b5c00da08024a1004ec88148080010700e538808a0c6abc000608008231785488026080135d303f14801008000b52ececc800c091e240014166f0c00a204a878003c09038a700001080d00800083027c90800208121f70040b4800a08008ef0977b8800c0804e8b03eb80805609fd1d3000014807009db3c000c0800a6f001ee483c00829b3100006c8056080055701f8b0805a02356400300869afd0000bc801e080d2000f40849c1f0002e8804444e2100066098e27b00001c835808192010009e480d231abb0000e0800a85009494800a113a60004409611b3000028803002d718000408006d3298f50807819494000200260800006080048b0062d480302b495c000406ea0c00620b14b80090080152b0a9f78804c49b6f001d64b751c006c0c0f7c002808022ed035de4801e297a80004a491ce4006a081e515000138806808068690155a8804e,
  0xcc86b4005803eafc002401b1a4004808005cb00b0f4803c0801273077b8c8020080281f007b7480c42f3bd400203fdacc0030d9c42c003408011a510e8348036824700001e01eb4c015e4f629800fa02331c00080800fb30030ec80280204e4000c035184008a8b04b8013408002872702e081de0801d53000d74823001c3640022086e7310000c080300853e000480802b8d00237080800808245001f9080cc0445580018c636280040081e8590000a88026543274025208013ed05e50880780dc22800180800d85008038802e08001c10879b4801e0395a00006080227f000d5c805a08000fb4531208002dbe7ac007006d794009c0800ce30a8444816216f140016408000c7021a48804e08002ab0061b48124080a2d7003a5c804e01c668006841c5280016080f79f0046d4804e08039a702c9a0801e082a340084,
  0x810d930001a4802608b775d00002083b20800a49045d8c81820804b250002f8801cbdc840002a083e31500012c80020b753800121c249c00360828fcf000598801818afb80144080020b08004eb008ea1000c23a3c8006002b4a8008232bcd4025a080569b002290801008002cf080041b013351006e080006b0d8094800a0800f4301170080148a570800400800e270012188020d39478000a0803cc702237480543000e40020080003d080011b0c379501a808033fd0134f48158081d86d00048480d2882b48002801a088003244f6d40016076ea800540801d75005c1080801cef50003a2a4fa400ea08005adad335880e60801367176bfc8018080201d00541c808407fbd400ac254ae400aa08036110841b8808a0804f6703a91c8022296220006c1eeb380030020238008c05fb9000dc0801ecb0dc75881220803b21025db482c415fc4400ea080032b09f74880de,
  0x80867500d66c818c080108700184c83cc0842dff00013c80280802dc5002ba480203642d4001876ac540022180000bb1f2288008080036d236158801809df0870000088004038af0009002b5f000420800cb917e8848054080139d01bbf480a84c20fc004a164e6000ea081d159001714801e0868ee50000b08066080dab300067c801c08089c30001bc803c26d08400420c7530005abd61ec005a21ab48038a11d5dc0426080faab001db8801a45337400220802f0b00063080081e94c0000a080588d001fa4800c0800223015a748026020788006c080181d0bcef080540b6e8800460800d0100d1dc80140dee14003c080983b00089c80120975a8f00002880040800e170c2a90801208004cf63a2fc80620807aed00fd48805a0802629029d74801e080501d0024b880400804bb30317e8800e03843400047907040032498fb0001c0800043080004711d8e90008080021d283438808e,
  0x805b67024bb8835c4c399000161fbc84003c35bb5400067d3e80000e09fea4001c080178d00444c801a058d08000c080247d000aa0801ea869d4003404c3a40006080023b0234f0803205fe6c0018081be650002d48066081c42d001d5080060800e6b00fcbc801c08003a10b051480360e03a0000c080107b003198801e477594008008f3c0b00003481d82b2984047c088893d000044802a4394300310092990d0000308024b747b8001221876c000c51fe1c00120e58d80002080074b11c534806008006d909ebc4803405778c001e08015830407a0806608047bf0039fc80420a05f000140dcf2800120c74b4002e080ae050005e880300cb478005c083f6e5000070801248c4cc00240802e1900a01c80460805453000648801a05d6ac005e0804ac500e59880387958a8005805e548011aa5beec0104,
  0x82439d00028880300802443030048802c080006108000ad09ea4100780802cef061970801e08005e7acad94802808034af03e28c811408001af12431480500800e4b0074cc8016080090506ea9080440802ecd0006b8801e0800e3b0082b4804608001a511d78080a40207e8000a08042e3014fc48054080071f00c45c801a078ab8004e25ed3c0012080024b056ba880460bb40401cea039e002580802c9f0279f0809c08046b10014e883200807c070004b880104188d8013e080281b0b13e4801202f418004417d53000183418c0001e51121c004e01a33800162bd91c0014dd0c3c001e086989f00005880060341240022181e48000202b57c003004080400480a34ec005a01d2a00082c85b6c0036036630002ab62e0c000e01df8001680804d95001790821c081581d000c8880100802b5501df8880780800065032a78802008002e706875880a0,
  0x802b6f001a90853e0800eef1d5134801208043eb00cf308054d82c88002cd6f4f000363a441400e26efd60000603c81c00380f832c003619bae8001204c91c000a13b180005c05aea800c408001b732e740802a080f2330068f480e602386000120b417c001e764440001e0828b010006a480a208346ff00034080646747a8006e0800d810306ac806a080100f00820880a208000950738fc822e080727f002b68826603e8fc00960818c49000670802e08087cb0006b480720801997184b30824e08001c908002a100ef6d004608003370196388012080122b03fa5c802655c6580066080038b011a1c800c080075700a094801c84b30400260263f0002e0803e57019d04807e5c587800080801a0516ff1880041dd18000620c4b4400180808fe10041448024029734001e0e4d18009a0800a7b02fb1480300817e1500249c830802977c02b6,
  0x99cb9400ba035ee00006080056500911480321ce8f0001608000b308001510198e5006050217c003c080090500bc4c80320837cab00018880d82313f800460d8e0402d80800959154ebc800c0805f2700212c801c9d88f40060b0f21400180813b8b00045c80020800b890b58c880060cfbd4005a08075970017488028081394f000528800e051afc004e0ff29001f2492064037873a49400dc0800c9d0bee848036080014b08002510218e900aa06022400340802f45015a8c80780800df3195b1c801408029f3002fa48090dae8940028081f4930002c4800c080ac9d0007bc806c08002a500e7e481043291bc002e0808a0b001320802c080157f2f52688022696ad40074080199918849480349a22340012080ec690007b0802c1e6b68000a0848d9f000054803e724288009a0377f400ce0807a4b0102f8806c08028db01d98081f60378540090080051bb7093c8002,
  0x8001a50116f880c402190000540e3b380056080399100719c805408073030083e4820e080357d0150a880380802149000e38813608d83e500003c80080807e41003d4c802a140528006616c214016e085cd9500020082200800b1b1f85408006080125f036324806e512d380010080a7ab000648804e0801bef19f58480140832e7f00009480dc08012cd001cbc8032080894d0143c8806c08000e50217008004138b5800b00fe94800e80801d990028388246096804000608006fb556950802c0800ce3004558805a0807f4300532c806a0807669006270820616ffc4025e0abad1f000008800a0802dc701b414805618daf8001c045690008c0425c8001882c3e800483b2618002e57c2f4007a08008dd113e28800c0e485000a659c25c004803ab0c000c43e78c001e08005e7008820803c52bbe800560801e070011bc80ee08022e504a16080563f85dc0310,
  0x86e62300003080480c34e0024e08004c700934c808a0842f0000a08026dd0be20c800608000b308000e36344110024080015b7e11b88030080030504ab68801a08000ef08002dd01271d000a08005d5019c2080480806fd7000c30801808000a708003df044fa10012089cc1f000024800208017b30d5ab88076300f3c004252a4a8004a08271750000a4804608003fd005298801e08093b5006abc803c112df4000208038e3001070800a1730c400120c6d3800080801c3d0010b8802808001a5014e3880124f8e64003c085669300006c801a02f8b800dc08007370060f0801e0de7d4000e0260c803cc65fc20000a1b40a400b60800233007de080fc7cef0802e0080013300dea880081aa898006a080427d001d6480060800977109ed880a80801733001b78803609a5b4000c08015c100f9b4801208033eb04fd40803008000f1080041904ae210032080b44300ae4c804008041bf02442c809e5d17c0008e1a4f84000e,
  0x5cc88000c500880002a08047b100a8cc80d2088b04f00004881ee3a042400880804b6500f5f4800808002690dd1ac808a1f7f98001e0809cf10024f48030080141b004fac800a0c7248016408003fb00f70080b80800ec3039570803c01e5e8004203282c0074080b6e1005384807c0530dc00380802f5102950480127bf9e000ca20c5ec03c0080059f052a94800e16a5700030934a300064b5d3280074080648d001ca080721d7aac00a6080930b004e3081dc0680c800460288e4004208004c1013128800208005b3008c44800a1872300002084a6530000c48006862f4000660800bcb01bb3c8042049eb0001608001c902a594804a1cb2b000220800685452ab480320800e09004658800c084444300005080b83bce800092080521501933480940867d5d0001ec81587b92fc00ba3c499002e00800509009630802c08345250004588004,
  0x50d9c001a0800c730b213880ac0817a0b000d808008080ab4d002ad0800c0409a8000ac90c6c007e09ba4800e617d4ac006a0800685003f78811609418c00300801183017aac803407eb04002647204800780782a800160801faf00075c80480ce4fc006e0802a9d000fe080400818ca10025208048100005308000a707c471000c0fdf08001e08000ad016014801a1a897800d820fee80042896d04045001f04c01c0069b64005c6f9454007808025970faa74808238af78001802509800141870d0001608012b904f77c803c080131901665c80300a2ba6100000c80ae3ab7b0001e0b4324000c6e7b9400da04a428005a118aec000a513cc000320834d3500009480066608300082047b8c002c0801f0d00a6b48034080083f00453c800e080003b080003d04ad7100f40800283023628802082c6a80358,
  0x31e3c0042080006704b258808c032f5000181d480000940800c2f02fb68806040f2d800e601cf3c0084affa3c003a955f50000e1ee83400060266f8001807c798002a08002ab068044805808c93d9000084805c0811ec9004994805e100000752b000802c52bb18006408000fb8ae1608048082398f0001b0820610234c004e1bb4f8008e0877bdb00002482000ba3ac01a870701c00ae0800a9f011be08044281ba8002209765c001216ec300062023ec4000c1eaf7c000c08041bd000464802e080007f0b202080180231f000140635980058a95f78002045858800182283b8003c08198830001f0807808003df041740802203dfd400a8081aa53000c6c80ea0801c190017888074081a2bd0005508064096d9800e40800ffd001560801a051034035ab22908019c067a40005a,
  0x800e59006e888032086d35700010c8018080011902ae448060080122304f514801e32ba480054ac7320003c0b9818012c0801357052370809c0e73b8001c08003d7170a60801a0814b7b0011cc807e08009c700d670802e08004270038f480203a00b400e8088fed900005484aa08000535c03d080d810b78000300786600008311690006677078c0030080276b008d2c80120296c00084a87898017e08007270185ac815e080006d080010d899001002e08001bb009fe4802c0800f25074e7c80060800259006d4080340800137080025f097249003e080028741057c804c08015f70084b4800c02ea04000e090d56d000010803c0443c8001c07fce00012080139d00461480960800047080060d0926d1016805c1c00144080958f00dd5881c202301c017a7c56c00056080076da11c64802a2f7c400018080040701e650800608006d305b7848070080de9700033c800267a8a000360d634c01b4,
  0xa94b8002432a480006839c730005a790ec400340800b5d1a646c821608027950006d8800e08026ef03dc1c80340aa184004497d03c019630ae90025408001b1020d98811e04f70400261165000022d7dedc003808000b301433c801e908a70000cb24a580066080092b0bf114807e096f573000010803c080425b01c058809034f8580034052bf0004202583c00028a91a8001c08015c100a050806c16963800ec022fc0001c080006702cec880e60550c400e2080011903f4c883a214e284003e6730b800300343a800883c81a8006c08000e502bef080c00802351015b108074068d080058080099b85645881e00802527014f88802a096ec40002233240003c08017f30025b880b448bce0006608108ad001154801e1c16480046080df8500018c8006080043fa5dd40801e08000ad08000d35ee1750036,
  0x1ef94000c0c56ee1000004809408197bd0005ac8024080c109000594801808032cf00fa2c80200801105016714802e15f9f000c008000351cee70802a0800565015ccc8068084dbc300014c812606b2a000880802b2700c3308002d465fc001801ff1c003c4ce18401443d41bc002e130680012007b3c0026008008ad00b18080cc08007370184d8825c0803b53000ab0800c0880dcb00007880140803f0d0007d080042a8d18002c08007b52bfc90802a03f85400a20803ff105844880160803e290122f4807808005930121a4804e8d5ac000d208000e5080014b018d15005a1189f80020332f78003c0802c59017050815a080018d1661c4800e0800b150076a0803608032b30025f4800408001156e4d5c80062062e000540802c390321d880140893a51000110801e080dd690001948028080058100749480380f2174000a080006108000e984480101b00800f5b19c260806205a284003c02b2ec014e,
  0x800d550069f08026080c8390092fc805201e78000b608127bb002adc8012080844f000af080460800727009f248044080333502ec1c802208006d309c1c88056438cac00280800d87413d9c801a292298002e080549d00146480081a04d400420801afb0084b8821a080206500219c825e08042890033a88248080019901db48818c0764200018080245f0141508060080064d0026f08048080035b00a960800c080033d00a6e88066074804001c041a6c002697e3e800760cbf4c00320805293004ef88018d05668005a0800f530753f4800a0215d000123bb974000c085ddd500024c803008013d900279c806e0800c89202588805209311400a8080008306e2448018059ab4002c0801a89011ffc80d808005fb015884822c0da73c04fa0803d9700304080401701c0016408006d9003308801291a77400460d34e800063006cc00200b49c400040800e350018b48008,
  0x8cca0000500cd4e000300a8b00008e01b204002408094e100468c806e47644000220801a2f00243c80a80aa5ec037a02003803ee08016af02a294802008001eb03c0dc8030bec92400ac01ee4c0032080015d06f400803420092800a808007570158888012751bb40002271be00040344e20002615e534006408038c9001e54804807de5c000608027af03d3b08008080103d13b620805a0802c87002a04802208050a1000318802a080080f00b064801a080399502cba080700800107095580806c0fd63800083adb480022096c9c00120801da71097d0808c08031d50011a880481a3048006096b3a80126080016708006790178dd02260805441030270805608011470564bc81ec0833abb00067c81120802209000a38808611441c003c08003df01dcec800408ccf43000054800c427f4400060483780008080010f0105f8802a080094f01ba948082,
  0x800c770021708030083127100067080461bfa2c06080925fc004e08018df00e03880ca04cddc002007add4000a08cbf83000030802408003b30065b880260f5d440006080e59300295080180810f330002c0801e081003f0001dc802a0800ab5028e108012082f1d10005fc801008003351166348078080006708000b302fed5001808030b90087cc80060800de701f440802c0a71d03000008800608d90270000348006082d48b0000508036080133707c64c807e9a5128001c080018508006fd0129f100540807f3d003918800c09eaf0010a026a340052195c18000808006470159288016319d4c0014080040904cd3c80a009d97401e0100007f0c1f148276080281f00c04880f80bf7e801b60359d400341635b400484a11d4006e05e4d800240801051008230800c36ea98000a0818e71001914802a080a4c5000ab0803008001bb08001e7018511008014015000160800935007b0c800214cd200070,
  0x80015b0d22bc80fa08005a71ea668817c080008908000b51e85c10072080135d0013e48072080004f08001850a4819007008097a500025880260801ecb0035ec800a080087105e068803c68724000742dafa800dc3bc52000180800623002bb08042041a0c004e0806f5300c6308186abe004005c79e134002212b2980086447eb400060811d3b00061080460800af10068f48146080303700b57883c00802fc30404f8805a02095c001008001cd43e5f480140801e8f01511c802a080595d0005d8800a08067df000d14807e0800b29005ad880902af138003c0801877002ca080d808005276413d0812687c87c000808002e337cf1c80280812fe5000e4c802a2a9e10001ab2436c0070086103d000294801e08002ab008ca08044dc83080084928d30000c038ff800ac0f3d20006008085a50001e080c00379200102a8ce4c0018080003b0c25a4807e080047f0a3a7080203015500030,
  0x8005ab00dcc8807803e6e8013a1976ec04c808435cd00031c831208023f9000f20800608007570079548012434510002e057ce4003037ffd400660801b830059b88072780a2c0006b53f6800060822543000a8c801e08007b54e6150800c049308004e51b88c0032035728000c028900001e081d297000a4c803ada9df00030080c9df0024f080380803497001a8080060801da5018394802846b23402300567d401da060010008208006fd2bdd5483b40801db300078c808a080505300159080140800edb043c8880282ca3a8000eb394ac00be0800e6b2f5680800808017bf00fa90800a08072a300a65c800208359ed0005d880241579d000b212abb4000c186654002a08025070033c0802608041bf004114800c080202d00101c8010787ac4001a03ab68001209539c0010096d8c003808038c500164c80640800599201c9c80b0,
  0x1f89c000144fe0e800220802c410099548008080046300fd1c80660800a67402ef88010080836f0056b88020080042700dfd88024021a90000608007270183ec8012422c2001389bf9500010547ef000622ff6cc005282edf8008a0801ce1002964800288441000dc080891b0028c880260802e6f000c34819e080887b010c30837008004192f5a70826c0802353001c8880b220b67400541b67ec003206921800280229c8001a0804e5300035c802a250450003c0804fa5008fd8806a08169fd0000fc80028b80800046080b46500b78480720b34900018080044f68c3a0801421e228008208000e5031fbc803208000ad1467d08010080127900d470801a08006d9002a948040051d440030a80864000c0801ac90afcec80860811e93004228802e07514400061d0d300086080181d005e64805a0f74f000300803a790537108016b554440006,
  0x1ebef400c0080607900034c804e0806f7900c53880287059d80002080673f00991c8046c784c800604bebc8001e080d7bd0086c4801e0801f7b0011d080300800443003e7080e602b7740006a842f8003a587b440084029f1c03a213f758026a1e68640044080ae1300017c802a326ee8003a0826ba90000b4802c080094d01118c80040805f77004d64802a0801fff01ab80802603cea4000a08004b15c7d20803c08010e724ffa8800c24f63000bc0801d2100414880a00802b99005388803e081d15b00010480b49f57f401a20802b3d01c7d0802a08016330f3804803e080061140ad20801620d69c000e0ba0080024067990003090fe900010080001d087990806e032584016c080292300224481c401fb8c0202081d75f000090800609326e300000c80261ef908006c0800a991875e080220ec90400d2084883b000048807e9fad94001e,
  0x81cfdb00009480227a314800787c3c98002431d46000140fa838002208c6af3000024801e08116a1000588800c01e12000440800115844fe8800a080aef500015c804e381468000c0f3690009808087350023e0804c08039cd00caf8805c08015d72eaad081fc0806e950061f8838c0888ca9000040803608017e104d914808a0800151547cc0803a0800581339954801a0800fad006268810e19261c0096080103f00b6b080220800f470b072480ec08e49c001808013f900dc4c80540800a7500259c801c3bff4c005a056e50006e1c4abc0028080ae8b0001a480120801d990121e080420dd8140018d2233400720817b99001e18803c0801d5304e21080de0800d1301b36c812c080db3b0002dc81ca4980c8025ea2dc3400220800cb500838880e608009430307e480c403c204005404cf8c00960800f53000fc080382c9dd0007e08052c7027a0c800608002e300c50880a2,
  0x6a4e40018080b3f9000a0c80340b5f5c0024080540d0004ec8026042a2800101026a800381d3be80064080074f0120c0813408015410191d8805415fb9000340803103001a888012080015d031dac802601fbf8001608003e50fe004808c081e0f1000d4c80246733ac002a2b8068001e373ebc003404b1d40066080007f0b404881c20802303001ecc803c05e104001a080108705d1d88034080214f000930800c0800fd90014e880627c7224042608001af028e28834e045614003c0800649015554801c080023b31722c8024027a44003058817400b00804285035fbc800c0a382c00a8198c1c00104239e400360801d5d057c00804808000df080015b0eb05100120803fdd008e74806008007ed004adc8018d32e6400020803ffd029158803036462800403ed2b8001e1a2e24000c33e37c006008f9b8100003c803655cb78000e,
  0x800c8307af1c80680803edb00dab480240800029080008bbf5fcd0012952cd800221671fc0002080ef950003e080226b559c000e0801ddb00478080b4141f88003a08071f50047f4807a081a63900157081de0800b6518045c8002080014b0128b08408080193308c0e08018080025100a3f080845e65c80064085f2970001e080fe08017b9001c6480540d9eac00220800eef05998880a80804e950181c8801e0798240012087c3150000d8801e0b706c00380800c31121da480280801a89008b148056080008908005110341210012081a453001d3c8004034d94001403e614002a03ef48005a0804bb500bb8480400720e400b40b1174008c9243a4009a080079d024b708140080c641001d9080120c18a4005a080112705016880e8059e0802f4080015d0800409014d01019408004190166b8820e080618700822c808608359e3000710802e080010157332480380806b3900c874804c0800cfb077c0480020803c170192288042,
  0x8055c900241880121c9c44000e080a9a30014d880240a580000460816a77000edc802015179c00340801693030ce480b6080448f00b9e0836aafb96c001a08013f3008428802e08000b5051d74801482d6ec000401b4ec001e08004550041108092082fad10001cc8084970de4058807b5bc000c081d773000424800c08018f5005684800a08a0c730000308012080144d15bb5c800c08000bf08001c101da3d00241bdefc006816a2e401720800469526a28800224ea340004080468100258c803c0800a81014e5c801a08019990237a0808215846c006c03621c0132080018500d6e0800e221d74001208001330159a08064027ee8005c15a96000124cca84001e28244001a8080e5a50008d0856a0661d400081b01b40042082b9390006f8804008127fd0002b880180806b57016ae8801482b37000065b5c94008218eee000b4080040701ecd8802a,
  0x8936a900006880460ad00400440b61ec000c08004bd012374807e080048101d380801e082be8900017c800c0801b7f00cc14800c0809d310015c4807c0801763008964800e08003df170e00801008088eb0002a080600820123000120801e08000b508001010ce1fd002601bde8003408006493610b0804a193a9c007e08ab6b3000020803c3fc4a8009a0ad3ac00ce4ebf1800be0811b810005f481b8080b8bd0046e4812a0820cd1000b2880484114080054b07120007a080157d020ddc80220803a27046db880381bcbc800340801ba703dc508114082376b00103880fc08006c5060f90813a080f89f00023c80be080af4f0054c0806240e6ac002a080164f0e915880120800a971b4b348030022894006c378434005e08002f5053a30804808002650a950080a80800b510bc1908026080e675000794824410001370b8e848134080115f128f3c802e0802597031db8815ec368a40004093354000e08023d51224688058,
  0x8007db4fb008802e08028490012cc80920800599090c68800c36c52000a05963a0004e08e74c0066080224b01978880060804c7f00036c8006180003d55da60803c74a918000e0a6dd400b872ddf4006e080dd170003408010080025f010ce08006203004000e03bb58003c080005908001513aae0100b80800b89015cf0808a7f1dcc01b2da8e5801500806cfd0021e8820a58561401980800151681cbc80de0802291016858800a053094001aa57270002a080cc410037dc80300800c6d01071480100806917010524807e080100304fce08030080c6eb008a0080ba08009a300261c80080801a3500142c806404baa400740840e3b0005d48028081cc3100024c8014ac206400280807be900bb2c802a01eff00030468e70002408006df003378805a0964497000024825e0beed8047408003b34582b081e0080089b0357f0805018f3d0000c080ce15000928802a12f86c001e,
  0x97258800de0453e4002c04c5ac013ca03944000e083493700007080300802263016bd08076565cd4008624dc580040080085d008a7882760803fbf001d34809c052e3c008c0b10a400d608037c9074b50806654153c004808249950011c480320d721000422d7c3c0036080715d001c008012098864005a01f0b8000402fbe00054696078001a093df4009c060d4c005a3b69d800220801f9907617c836c08814e500003c80500848b45000104805804fdc400180804807004a1c80aa0dcc48002406832000480804831008e30803c4f8418012c0803fdd0062c0832417e92800186e65e8003c0800407007f908004080044300349880d8784ff8001e08083dd000984803808193e10005cc8010080007f06c3548036080023b00cf608042080039703339c811c12fc4c01ea080040f0057f08006080151103f0848026,
  0x3e1e8004804286800300805da3000d48801e0800107080060d012d5500840ba341d0000048046080644900df3880440809d2700019080700800f1700bdf080d80801a11217e0081ce0800a630443f48026b2e988002424e6f00018163a600072c25e7c009cb6008c002a08037f7015310801e01dccc00b81d1a44000e080009d08002ef0519f900244013e00078a4e21000fa08089450024fc801ea2de0000607bcb4001a608609a700002c8184260afc0066089cde100006080380807295000e3080240800e3b1d18a88064080036d672420806ed481b400180803e1d007a54809a06462000120bb8b400300791ac002a0800239017868805c080128f02377080dc02c4a800920802333003ca482ac068dec012409297c007416ecd4003a03dfc800062746d4000e080178d06fd9080160965640018c56c1c008c0b12e40022,
  0x4939ec00180800425003984801e152aa800aa0b8174004802fbdc000a1a75d000fe0a510c005e083da2f00004880140816a09002690800c04b9c801000800097214b4881080800db700c708801a080019108002510097cd03520801acf03b0108066080009d01932c813e08001cf0091c8804408070f9000b00809a22cc7400c6026ac000b60803d97000904802898f8a4000809338d9000014800a1195e000440a0b980028080144d005688803202f8cc0022080060d8486a0801e0803aa502bdc4805c09298400d6083d5070000c080205800002929aaac02a980074000c226ebc003002186c005a08003017c4180801227536c00f408016f900417c8026080df01000fe8801c17007000a228ce6c03ea0804613002dd88026a22884003a77a498005c08011a1009c2081844597c800de04a514001408009590440a48010136524003e,
  0x804859006270804412d048007c6c8fd0003808023590b786080160802be701809c800e0a77127000008804608004b10138fc800e071ef0001e020fd40004733284003012fe1c001e080285b019410807208028f700084c805a45865801ee0800b3f625f1c80ba08002239664d883d806cab800900ff448000a68f244010e08005091d8de880bc081ce61000910806c080186700a478808e0800dd30140dc806c08383ef000054800e08014b703f6c8800a03d47c003e2328980010080008301ed98806c08003a900bd00800c08001e712883880300ba768000608036610024e48014080189b0041fc800a0dddc000a8185850001e080430f00ab9c80203f1f1c00220800fd100d410801808176450006008062bc8324009a09bf58d0000188186071094051e080953900034080360808ac700089c803c01ea1c003412b39400140800acf02227c801808006fd0077cc8004,
  0x1861ec001e0319080026b45c44003a0800607002568804808004070082c8817a08250a5000b64802a055d70000e052ad40018081fa470001ac80720801777009ca08042086da5300014c800a14119800140363a00048080035518b410803608036af0043ac803a081d64d000150808c080040f088e58800a1a1f9c011a03c33000b00be9100070322110000808011f5002300803a0800a499e71bc801a4d876800180282980336080048100aa8c805a08ce51b000028800c08039cd0029b08016088dc1f00009c808a1be970001e0800a99007c44802404ba44001e08006cd2cb8f08014080059f03147881aa11e3b4017a04d6800294063848000a080564b001e9c804208002ef0107408036089cf5b00006c8006080235300490880240800773028200801413e17800400f922800de132fcc0018080033d085194806808034bb0794fc807e0803383058e208088,
  0x3b0e4001e0a70643000010805404c768004208007cd009a84806a831e1000420801f9100099c80544957ec0026085d53f000248804e08493a500026c802a4915a8004608062fb02031c8020080095f08deec801c062bd4003c080f9400bc105bbc0012877cd003c6080cf6d00028c837818bf6c002a08007e1030e6080940802501001cc880060800f53076a04807e0802b31000cf0801e0800dab05228480720800851040a70801a2204a40096080080f00a4f080ba080081583e51480161d4c30001e08560470000fc8030080028108008050070bd003c02349c00084b6d3c000c0b8a24000a08002e702c880801e080184923de9480362357e800245860b00008066280009a01e4a40026106d00008271046c009e0800a8503e0c082d40c178803200803f7902ff4880520df8e4003c152754003607bdb000200212500016,
  0x963d8f000030804e26025c0024128a0c006e08010bb004fd0803402adc800180337c8008003b438003c0803ebd006800801c080048b00994880780812a85000258800e080299b0015d4801208019ed003218800c02348000f05a2d200036277ffc01e40800907073164826c7febd4025e08008a5001a0880285bd6e800680299d800842507f000b2032db4000c6f222c00367cf728000e0800425008abc8034164994004a106c30000a04b8940020080c655005e24800c08008f90d6a44806408003d1014bec809e0337c000ac080039709982880560250340016200000591cdd0803c08004bd00e088802c85cfc0010e088f46100003480d60803dcf001d2886866c1cdc00100805b2b003d4480ba1f9938002a09230f5000024802a6d7f70002c0801c27000cb8801608007270776648002090c9d9000038802801f9080056,
  0x80010d083a54800809ce6c002e08037df00f3788026c0c0d4001607bcc0001808002a50632d0801a08006fb2df25c80b40a781c003008003c700590c80ac080565d00075c81e0045fb400420703c800080801c990508a8804604628400020816781000488801201bd840036501808001e05ab6c000c04276c0028080006104350c80d20aba80006003624001620800737197874844a0800b1b00e3e880b012078800400f7cc8004408021af06e0008004024ca800060804aed00549c802696ac60006606aa2c027408063c1000774801e0ced9000061bd67400140801b91000a84800a199c98002c080013701f070806403f3780014761020002a080de8300080c80041849a40006082bc21000078803e080881f00884c805a70ca1800ca050e5c017608041e7002bb8820408011d105360080dc06f1c8003c,
  0x2980d800580804e190072a8800e048fa4009c082c80700013c801e020b78008408000833e7a1080ee0811a4f00018c80b04badec0046080147101cff8803c08443210000908014080014b08002830226a900240c97c00052080222b0fa07480d402998400e2080467b00f4b0803208000350a4d94803408002331a88b48056b355c80004769ef000320b91ac01de0802275000e108156122a0c00ec083e71300064c816209c02a900000882e2080009501e884800a0258f00068046160004608bb69f00002480540e56ec003e08002090573508058729e40009c31a1d80044080059906d28080760800d8700a10480442ed17c001e0802ed30017908022d5f1bc00120802a9701e168801e08007c9002f1c8014352fdc000a0814ecf001590802a94a154004208369370002e8806626ea1c000808017b900568482e6080079f0127508336080d09f000174802a0800bc3008c108006,
  0x642cf0001a16d8fc01080804c61006d3c8018030d2400161367d0008008154fd001b50804205d59c001008001750f69b480980803f3d002174801c2800140032be0fa0009a8dc4d400420cb2c80048611058009804691800a6186fb4014c0801d39001fc4801608e12ab000018800e080008908003c703da45004008092b9000f5481b8080540d02fffc83360800425036da0817a081c0c900016c800a0801f7b017f288030087e88009e0819e9100029c803c13894c001008029d7001f8c801e080024116a208800e084ab810001dc8028080046909c03c801a08004fd2bd00880100812ddf00115880320b6bfc00ca0800d7905cd3080bc1001080048cc97d8003c080c92f0006708088080246b074460803c1edf6800ea0800c2534cf8c8156048c1802d6081933f00012c80120836bc5000498804a02eccc002408011f5058a9c802e081007900012080420801cb70091148032,
  0x808c9f000a8080060d1a54004429f5b40010080fc01000204801a08ccd5100008880a80c2cc8001c081313b000e10800c082718d0003788048080045d3055388080080a693000a1880165a0f0c0036080246704e2708036080032b08ae048032081b5bd000d008370022b6000320803c9700bf3c8012204dd8000408003f1065070801447ac3800220ea294002a9f1230014c0801877030418826808010b1005478800608000b3090fe480240801cf3003a5c8014080487900959c802801b24c00da09e2d8002a0c970c00120b7b90001008011f50094b0808c080977f0015088010080010101984880bc08010af06d8208004177a98003c080043fa63c2080c6080217d05283c81080800b4705787c8006904ea8005c08028c1001940806c08001b70300e880d60801c2d01092c80b0091ec4008a023c38002208021f1087edc80509235cc0028150264005a080074fae0ae084f8,
  0xd31100018cbc7858000eac83140052021318002a08014b704ce5480ec40d164011a0802573006608818a0bf37c023608105830005c8806608332d700021480340809efb0002048018080855d000804800e0802d65000c88804625827c003e080f377003940802289fa0c00060c26d0001e056b8c0054080086902fe74802a080055163ac6880028f377c000c07fd7400a66cd77000020911bcf00002c80ac080ad45000cfc801a08001f7a44d4081e0076e800432c5333c001c098064002a0880a0b000150805a08000e520ee2480180800cbb034f2c804a07ed78004c100009d073080805c8ff728000408009a300eac08018080010d1005f0804209bff0500000c80120b527800246edae0005a080011b032de48092257918006a0804e5f001644805c080d4f90009f48156080006d026b7082f4705f0800580800e4b6c5e98801408017270035b08028,
  0x800cfb2a01cc801c08a9de100002480960804d5100a4e880440263e00016080c6b90005ac801a049240000609c9ec0012082484b000df080300800bf5001630803a03147c001e9efb80001e0587940050292ccc01864195a8021c08000f101d32080160e7d7400200800623005f9c801601cba80072024f9c000e1b6b080046270b04001207267801e20800f0704e4dc83de082e3ed000148806c3019c0003408004d500fd388006080115f005814805c095e4370000148076a7edb80036aeefc400480800515035bd4803608022630123c0800e08000a70800377028a85008e08008291b03a88018138fd80084080050b010770807a0c5675b00000480340800e27001c14806e08f06800400800d81089298800c080010f06bd00800808004a90031d0806607d104001805fb64000a1b55e00078080003b4e585080180800755028d40807a0800e9b1cd0548166,
  0x81096300087080540800e2126dfd8801a42610c0124085e4470000cc823c6051a40046092163100004880e412c12000260289c4005e080f425003be880540808d0100021080200801d5300f230802a080007f08005cf031865003a09f8580002080268f026a14801c0808f4b0001a4802001d5dc000608005ad324da08082469824002a08044170079688018bffc5800c806e97802340804aed01796082820a0fb4000a08003970f3c78801e05bfa40026080121d057a00801e0574dc00ac12b574012e1431700226080122b001ddc8002067e40000a0806df700216c807808003551e0d2c8032084e6170002d8802222a1e4003e0cfa58006608003df008bcc80160800e3b00306080181d87d0005c08003771b9ce880280874c0500007880480800b470562c8801201d5ec003008035bd00417c800612f1680050080068300222881ea5a464402c4bf997c0020,
  0x8124b10001e880220815583000234807a080021d00ea108130080d0810030308144080ff070001088024080015d3a78e0804208006d901e30c8054080152b009cb480320802a130053b0803c2671580042190d0c000a228a80005408046810049c8808c0881c0003006d46000520806d4f0009cc81e008003c7006c9c83c6081a0fb0013b0801408008db672578802808004450046c8800e0800827338f5c801c13eb9400020999e4900002080301208c0003008bc4d30000a0801e09e82b1000014800c296cd4043608029d5018060805008000fb0800185021e810028355c50000c027f18003808020c50087e8800408022bd0856208056080043f0de94c802440f9e401120802089045978801e01cfbc00ea0808a4f00cb888062080ae230022c4806408000f12112cc800e081a8d90008b08030223e1000d802a34000608afd00005402e9b8002a01f9dc025848a60c00760455e8000c,
  0x8b4e800140801181017c008084081646b00060880e40804855027dd0816c464d480116061ff4030008e9b390000148090080052f0084ec805e08002934edd7080240861513000198800808043330087f88010080059528b378800608007eb0877d480120801885000d08806208002ab00682480640802e7900fd5c803602271000360bf9ac007a21e350007604358400540f6b4c00a2c0e0280030084f1ab000288806ea0dd8c003a0815be1001338802c05ca7000180800083120a40801818cd90000a07acac00260809fdf0046f080580802d9d001200805c073988030605f2fc004c01c76400b610002a50633b880dc080033b00648083b6025ec4004201fcd000ae058b8c001608000ef159a38801e0225e4007207cff8000608020ff05e5cc800e12ed400016080e5850010a48054080059f0a11cc800e09215000060800dd500275c801e,
  0xbdf6d00040080064d247d108002035cd4001e0a0d30015a080061102fe2c828a048a580040100001764d838c01a08013ed00ab7c800c05aa4c00100f5fac001e080094f002220802c0c2f180060514048002221ff54002008008dd0022cc80540807d3900056c808e08000df08007ed012841018812da30033492bc980014232f60001203b36c000c08046cf029f748048056ddc000408000df049a94807a1e980800900839db70003c8800408002e36e3e5080480800313026520804a07225c005e1fbcf000540803847011b38800808007090f0988800a081f0d5000bf4808c061f1c01c00815f6b0001bc800e02b0100012080085331bdac800429279400aa546ad0001c0800dd5010638804e08b61af0000b48050080cb090004c4803608002bda8acd0805e376e84007e0800035120fd880920800e1d6ce51c803a1441200032080031d0b585c80ca,
  0x806a7b0047e480ee0803dc103b9e8801e08000c7029b44834208031a905f29881520b2e74000a0807cd50003308014080326f002998801e08013870021f480840803aeb00041c805808017d5000e1c800c088f0a10000e481940a843c0286080011b0122e8800608005cf15147c80020576b8003c0800283122a8080dc44b9380008080038f0daae8805e047d8400423acde8002ab9e41c000801a7d400e430aed4000a080025f02f9e880aa3a034c002a08003fb0699108052080346906d29c809e0852ed7000370810c0801087028e78819e0801fff0061748002084b79100006880041fe210001a080035f08f594806a08023c9001c98805a026bec008c2c48a4005e080004708000b58de4c102220818a910004ec82a60804c0f000330808c861688002e0811b63002c94805055897c000a15df68003215f8e40010080191b060c0c808008005cb00c41c801e0450980036080059f01a5dc8006,
  0x322f002860800059080029307e1a5003c068b5c00860878d5b000040803008008dd5e20e080780801a350e29f0803a1a5944000c080b599000c6c803e0800083022198800c080136906ed108012080025792a58480dc0803325002a8480de1cc9080218080103f138d2880b4080085f0078a080040800515005538801a8cee34001e08009ad0b25e880220b3064003202f180000a0805fcf02115c8038080013d07f06c800a12ef58002a2e56cc00200826ecd000ed480a6163cf800d218d224005a080015101d01082960806ebd00b60c81b608005d1012cc88030080354100c53880067909c4001e04d690002e08001c127359480e00e4fa400b808003b30109ec8090064a4c005608a3b4f000098820411c2d0005e0800b9ba9044c800608002ab018198806895aa78002208038b7005a848084093f240056080042d1ad38080220800e5d001c14802c0800f53002dbc80640e47a4002c,
  0x802e7f000b9c826a08002c500b8b8800a11514c001e08003e501bc78804408000470e38008022080266500435c800e0251e0000a0801b4707257c8002085f1550002a8806c46157000340810a2d000258804a0803d750009bc803c0c0cd400463b5cb000d2080d1bd000204800808006a12b100c802a08175a300024880103ea3780030080be210020b881aa080085da37b74829a0e2860009e08014590013648018080eb6f0004fc800608055630323f880542e2c8000520804f3f02453480241ecc24002a080061700354080060a4ebc012e0803bff0198e8801e080119b1197ac802a5aa088001602bf2c0294bcfed401042af5b40024083013700015480280cd014001e133ff80044080166d1200d0807ed9b43c001008550a300003c80540333b40050080ff710004b4804c080234501acac805c032164002a04ee680042081fec0084060d540096,
  0x122ae4001208001990bc820801e0802e070018fc802608197bd001c4880300805e45011ae8807c0800a81004bc0801e0800e95452e2c801a081794d0028d0807c08002ab115cc882720804a8100bdbc83de0806ee30078e880281b63a80002080343700cddc800438eaf400620800d79002068801c07c5600012087fddd000054808c03ed7c00101d760c001808423a9000114803e4ff0880168080008b058868817a9431ec00042ac4bc004208010f302c6b8801a04f8140040080a135001c44801893cffc000c095124005a4553b8001289931c0002d549d0001c08036310014b88006080047f0049448054081acef000204802608000df4be8a8800a06c084002a4a61f0004e08004b1bd70a480320d3630001e23215c0012a8e57000a6080345500216c804e0800af3004ba882185312a800b80829acd00082880a808001b132bf6881b0080044900b5c881a6,
  0x8024430c8154804a246628001cc3be80013e807c6c002c04651c0094025bb40006050e6800b009f59ef00000884b40800757033a508150681b700008022d0000120801ae308a55c801e0800503009e208028048f3000140809df10011a8802a9ff8a400120801b6501e730802210c8b400e68fcb6000a008001e70706e0802c0800b8d0018f8801008000e5082248801e031824001e08000610800191031171002608007cd3e4c1480b4080d04b0050a4809c0801b050a2b7480100807f3d0138cc802c0ac8a400520802e010029b8800c94a01000124f2fcc000208065ff01a16880580804dc9000ca8808677320400240815af3000f8c80ee080bafd000be882fa080018d0ce7fc809608017e90016f880d4059c8001360804c0101c2cc807a19c820001e4de2dc0082088059100012080380225b0001608013f9006bf4807e29b5d800382da178000a,
  0x800dbd0072a0801e0808351002e9480420801387006460808e080071f02e73480480804c6100057c803c08023ad00b04c803008178f100021c80440801fff003b8c800a0483c000060ba18c000e080224b003008800c08065a101a90080b80809ea100021080561f98d4000c216e8c001c10bd1400f212373000880800b5700bb208002080fd99000604803c08080ff0008fc804008063b30061ec808c08d37ad00002c8024080125f00ce54816608001cf03b6e885c08464a8004001ea6800083e42d8003408001dfb86800801a080621d0004c48022080006d0dec48802408046f9000b40800206eca400e4232db4002808004c7c9147c801e9a9bd8003e19568c008808018d100e9c4803e0800af302de608118080006b080015b106531001408008ef00b2e88036080decd000afc80400800737002604800e01e38000346062e800e008011630179d8808428d2f0002aa9f43c004e7c8ee0000a,
  0x234ec005e497790002408002d7027ee88054085b000006080072709a2cc80bc395a74007008185e9000ce480020805d650007d880525bcbb400b00e84540004080227f00b814802608001eb665b40801e04d2e4000c06d1440024bfb4cc02920803c6500ee8081c80803a51000c90804e027c84009ecb996802441bc15001ac08472270004b88004080005902d3308006081cec7000fe4803602ff880014025a50001208005fb1687e4801208000b3080035f081c390048085916d000028802208789c7000024800e028af8007808023090f3e18800c080549d001e5080a00800dd5004bf080080804337000b00802a0801ca30012ac806c083423500016c80821ee0d0004808000670837c080ae42af8c004e7af808045c0800b6f004530818c08068b10027188044bd54d0003003e8f0003c0802d4901bf58808a1c0aec00480897fb700008c8018170d5c0012,
  0x80081500378080240234a80032781fb4000608073810003e880ae0806d7f0002b48040080029500678c80060a11600006203fdc00900801df90023ac80bc080008315757481420854a7300013884fe0c1efc013e1368c000142183d80078ca73a8005808023630029e8808638f744002a47eeb8002207c8fc000c0800aab0160bc800e08000b3080010d01c461004208016ed002d8c803008008ef21097c800c0800b231be6bc80de0801b6b0013a8808e080022308002bd021b1d001808001d304ee04800208008e9002be8802201fadc000e07ec58001822cbb8001e08006ad4e286c800c06141400220a275000b608003fd009de480a201b04000062d7f7c0006080180708ce28806025be08009408033cb0048c081bc0800971169e1880e60800f29001fb480be0808d5b00540081a008047e10005c0819c080051500ac08800e08042d300a52c801e323510001e0800d010019348024,
  0xa0f0000484bdc70001208002e7083c0c8030dd393c002408017d5075254801e25cbe800100800d815687b880183de318001208000174d54c4805a0800cb50fcb408096080dca9000c54876a13114000121f759c0046770d90008c08000530635a8804808096fd0011f880280b4ac8000c080004f29d480802a068cdc000608003a9179ee080140802ce90751e8801208056830340ac802208000e9033390801401f208001204a72c0048080094f0064ac800c08034d3061b8c8018553ff4006a0806f4d0098288008140048001204135c003a5105d0001808004ff0138c080a2080007127464481ee080b443007460809c05c428014e08024af00cc6c80420801c81082308804206d4ac035c0801faf001054828811897c0064209a6c000e1e23380006080097104943c80040806c2900024c80028a9700000a01cd9400060812eb10001e08030,
  0x810cff000a88801e08006bb02f1ec80120b95a8002ac8866c0006080076d0249c8804e0802263003a1c801e0379c0000c0805fcf0002f8801eab4c1c003405b76400120801b4704d760808c08006d30a43a881c0084430f00010880063d8f3c001402791c00e203b1f00020080205f012470801c0801a0300160880020801543001354805ad722e0004c080011b1bf8e8826cb59d9000f4080088300c9a8827605550c00e608e11b5000010806a0c9204001a01c0d80010080975b001ab880441b31a00016080003509a344805a080050908006a300438100183ff2d0004408048f700a658803c080637f00ea708028080067f20e500802a0e5e9c016415361401260f3538004205cd640064080d535001374824808001b101c984800607003000304400b0002208a8f6700009c80240804f670009cc807e035928001a01a41400ee0fd338005c,
  0x8007c982493480200b1e3c00640803aeb00141c808a1d7d38004e030e4c00180486b40030080006d036b64803c0810e8b0010a480a20865f2d0000608048080062306dc50804a2b27fc005ea414800008088b01900005080b408058d30156f8803008019510008c8802408008e1003d608118080353b0050d0826a87d97400382713b400040800529003f6c80f6139068008408094c30002d0817c1960180052080eccf0008f4813e05de580008080156b001f4880061c8d9400360802aeb000fb080e208007610973d480ea135078003c08003c7018540800c1c9c3801043e09e0000c0ae64d50000088024ad5040000c137ba8004807467800b205e3bc00c8200d64009a0800071080008b0293d1023a12903c009c25281c00205e208c007808231b50013cc8058080010741571c801407d6cc00180340f40006080072702da008054,
  0x6b3d38017e174d8c004e0803f8b00084082ee2c26d402ac612e7c017a08017e1038fb8802c0805e8502c0c080060800abd00c92c80180800fef003184801c0814ca7001104801208018d10e2d88801808139690002e8806008000fb50dc7880080801b83041d58800c6ac610002a03c04c0024081eb5d0000f480100801df508039480321c7770003c080735700c48880300812cf100017880486450680030080310300239880060230e40034091a8f300003c804a06cbe0006c17a7d800123409f400187f1f3c002808030cb01469480ea240c300054080004916d148801a080179f005a44809c080201b00163480ae082260d0003a0805408002ef08004810119c900c0080009d08001b1021ff9002e01dcf40020084eb2f000034813808002a52007f48096028700007eb38d14022608001eb02c808823c0803e6500044080660801505036c4c802e218298000c080005308000c508100100480802d4d0034b08006,
  0x1bcf0034e08111790001d480061b5d4800a8ccd9c8009208007db215adc800a08015910aa22080061c88dc0036083ed7f0001388014245b40001008004d501bf6080060811449000bf4800e08203d1001028804608023510f734480506a2ab400120f8768001e08014b70019f4825608016cf04ca40800e0803ad500061480183fac2400a24df7b0007c32ad38009c08001af4dfd00800e82462400540315f404080333ec00a21ec688003008002a102faf88058038ef800062570ac0006385a4000260803941052cdc80a60800301006588800e87163c002208059d100b35880440806a75000dc0801e03d6e4003a080f5f90002108036ca10f4000c08363d300018c803c0801f0110407c80424739700062083447500004c804208024f50009588006354a6c0054081b8770014bc8018083a5e90000c48010080184d0012e480740802ff908564c8102,
  0x800e7102c3f4801a2b17e0000408000df14fb08800608001eb200a6c8012603e8800488b5498001e08015b503ef94800e08b7509000040802209c8feb00000c805c08001075db95c8004081d9cb000f548102080c2890093d8800c080085d317ee08042081564f000564801e08028490e7360800e02eae4001208013c3000ca0801058a5800042080121d005cdc801e09c9c000c80802eb7000950802e080013d080021d0281f5003c0832d970001a4807a1811a800300388d8017e0813ddb0001d4814003439c033c080440902c344804008162370019ec80060824d070000788086080074b0342a4800a10005fb01afe880240803a03040920800290343c002a082c3bf0000f8804206bb8400700804a6b02874c801e11c1a8004e080ebb10050dc80780807eeb0047f4800e08000e5057e8080400805c0501b900807e0801b310047dc80600800e350024cc802a476910006e05b5ac0066080c5fb000268800a8181540012,
  0x6aa6f400420aa3a0001e02118c00360d2a980308b09c180036080008908003970389bd007e08007cf0d8740809a080021d148c2c81460800bb9011500831c0800a6708cf28808a0626ac0038caff3c007e034918000a01d66400143024c4000c080348b00163480281be1fc002a080aa7100027080300807d63004f5080568cfa340016b87478001410dab0005a85c4ec003008002dd0aa414805e08008dd06ace08038080009d080016717a851004808020c5124ee0803408005770042a8805638cdbc00361b56e000ee080001f08001b17e705d011608044f9000628803c080009714e160807e0800e9502d3bc80c60dce28001002ca78000613659c0030083d4530000cc801e6b37f00006056b1400a2424c8000360800347006e4c81160883797000038808a1071c405340804d59007a2c800c04145c005815225c00423190e00006,
  0x800b2913c6a4800c53037c003208019b5000eb080f40806b95000c18806009382801520809ca3000d4c802a080052916b4d0804808019150d9d2080105d5c4001d608188a7000194802e0804df90083e880501d39d8001c080187f006420803808161a1001330804c1a8db8005408bdbb100009080d4080051b3d6198801808000e50bff08804686436c00300801615008f7c806c06d2cc000e0801543001c78809c080a0df00bcc080c60bc0e4017408002510f81c48022080013731d2c880d80812f31003b888200291f3803fc08001a30b8460800a080065501a304801e0800a3115d590801a08004810061048018021e140016032e80004e06cb9400060800c5f295cf880422013fc00180a9c77700000c802a1536f0002008022870295f080061547cc005208020c302c6a080361fa28c0032080035501fd50803c25c958003608000e9266464802e0800239058b90801808012b50065a0801e,
  0x80bfcf002dfc808c04d5b4001c080091d001a1c8048080038f006d14801805778c00c8089854006a0d5090024008005d50060908170688610026e05c79c0012080031d0800425004951017c05b808000a0803d0d03b34c800e0800607002798801c082924b000690805008005cb01f27080180800a9f0035008042031bdc0018083499300014c80c608005090047c080ac080860f000318803601a9f400ec50ad9c00d0080da09001e5480480800445006e9480180d026c000208ad40001e080025f024e1480a80844aef0004b4815608005db0041c8803c4399f00106082a8d10001d480660800e093a420880aa01fde400040802821002d0c801e08007ed00e8e08042088cec00a80802221002a5481380fdb8400261526f0002a68a19c009005a5e400be08b62910000608164080161b003b78825c08000c70797a080500800067080015d057201005204fe0c009e085ab83000160800a,
  0x80042516cd80801e080014b1c889c8036080aee300030880401bb238000613445400067722c001020aec24003802d0ec0528080b6b100036481c6082136b00009080860806a930059cc800608148ff000bc88060c12ae8000a10c97400381a43d4003401b5f40006082bfc1000360800c08000e597489880840800029141c00807e23c67c00b6080f1a500278880300805dad00f8c88010897ca800180819c93001bd880021acbc4003c0d7b04007072bff4009c4334dc002c08373870001e483e8c2c514006e08034af00053081f217e2c401260800c410036e08024233bd80016086f53900009c803c08020c503d5fc80500801369010c6c8016080cc89007188804208001610ba23480127a2a4000563f6e9c00364a2ad800189db7a8007e1af21c00100528cc0006080004308000d3b27cd1006e080305b0010cc801e080358f003cc8809a,
  0x715458045809e951b00000880420800fb302167c80ac01cdf400123dd6b8000608004a90194ac804a7e6278004808b04ef000028805408006bb5815d080240803071000d488054d27c00002e92d81c00120800065080025702fe81001a080467900073480240810da700394480b2bb0f200036080e8db00059480ba01df4000428cc25c00686ab3bc00a01f0b0c002020ec0c0028150054004801cf2c00a20807c1b0020888114086e4f70001e0816808000a726c370802a0800e5700161485d058c08c001875f09c002608df7b30000208016208b84003808003df95e2dc80180800ec30037fc803c4f46cc00040316d4003c03354c000e02db80001008011e70037e0802002062000820b30c4000e08014b728ba008030080002912e0e0801e08008dd048a7c80b406cf4c0060080322900fa9480604e70c400040800a750350c4807a,
  0x80100f0132b88022ae204c001e0802d61002ce88032c0ef3c00287af3040024080b5ab00927c802a0280680006080b5e700017480540a0ac4001209b910008005ad9000065c2ad40004138edc0098080470f00053c802a22820800160805a13001e6c8036835d4000d871af900030080061f00bf10803808000adaa4640c0b808013370084f0810a081693300058480f60211f0002462dba8020a09c28c001208000671a1ad0801cdba818000e3b883400765651d0002a0802c2f004cd480780800f590cd6d481880800709002d2c81aa3a96480018080041b08005150040b900be2506ec000608010b100eb50801205691c002a1819380036080013d080026b02a48d00ce08000df15fc70800a08002510708b480e0157154005e0800c6100966080cc082f3b70005e880e612b1bc010e080026b0f25a080162583b4001e08afcff0000188060,
  0x800c910069e4805020b18c00c408047c30009cc801e0802f450187c880560801b4f011f44800c12c25400340800985002f04805a7dbf3801a4080001d14b800815808910d90000b0806a080015d0fc36c801e0420c000620b4acc004e023d200036cd8f74023e080172301e0a880b40800d8d00345080ae085689300009c806008001a57c2294801a043c400036050dec005a0e80600048084cb00036047e7c015a0e0970004e0d683c00140bf35c00060a8c20001008000a3142f808008080716900a5d0818a080011b00e3c4807e0a0fe00018089fbe3000090801a080041b08004bd007475009c60743c00b40806fc001c02cd84000281b920003c08054e9033fc88010080058f22daa880180800d21520608801403f7900132083200300006481020ab5380084c542c0015c080c9eb002a3883cc2d37f0007078f15000bc,
  0x807f4b0001f480160803383000600803835b8b0001608000b501a25c80500c2a4c001208a19950000e080044e2fe80006080016100ab6c80d202a1c80066080a4d500af8c80a40802221001dcc807608002dd0ccd6884a6b9494c017a1140b800040a18e00044083f63b000598804c466080001e04362c00322cdca0006a080297500a11c80601ff4dc000c24c09c00301b08640044082af7900055c804608004e1008dc0800c03d8d8002a080007108006f702994d00a212dbf0001408001b70158088054080049d4945c0802e0800b290046ec801a0800641009290802a08000c1148fe480ee0800061080006d265981004a01ec8c020408d284001809571c006a5533e000d21c940402d2080064900fd1880a0080026b020a4880b608002870072ac80760969000014024c58000a08002e3005ed48038080055d11116c802e080011501d95880320801fb5003c948004,
  0x6b454006608002cf029f888032080857b00d06481c80814f8f0005d480165ed9b800f20bfc71f000004801e22061800fa16dafc002a217080008608027d1027674807e0361b8001c08000d3127ec0800216271c007603d6b0007832f2e000600800259080067f00be21033608011e70160bc80840800d0105de4c80da020788000a0800fef01e4ec800e5b172800880801a51002e68802a0a2914500000c8014059ffc00de036800000605e36c0082023eb0004e0867bd1000054801ab4ce6000220bc01c000208006230031888052044c0400420de8d00122080055100c3d4801e0801843013d908358285180000e0801a35032da48060080067f02318c803c0802e0d04750c805e08092d70010b08024080049d2d2e0880ec080067900b6308120080326b005cf0806a9e865c00060800cb504bff0805408139b500010882600346a8000c08002f900e0f08042,
  0x87324300004081fe0803833030e84802ed46ef80014080025106a04080520802d1f006b6480ba08030cb004a288084080127d004920806e88c0fc0048089a14008208003291d11b08012a088040050080189b05e9ac803a080f1ed0003a880020807d330133e480ae1b84e8000a0817ab90019a480320800fd11b13a0800408004459de9a8804a08001af00a33c801606bf8800ba080062f655fa48104274e94016815bbac03221f6548003032fc58000208001f352c4ec825608007090031388090080891100388880860953ec002a32c1e80036612ab400900800869288ea4801e080557900035080180ab940001c01b198004e027fe4004208030ef003ee880e4080392506c12080b008050fb034640802808016e501c17081280963a001302370c002480820179001550806608009a300313c802e08005cf02a73880141e00a0000a08016a924f93c802621e9000016,
  0x806c5f000780807a080e6f300016c800c0233b40004bb8d74003c0b0a0c007e2ea8c80024080483d000690806813bb2000220800083047454808c08011ab464bf4806608014d50ae088800a509ed4000c360f6c003e080036d01d4d0805e279d14003c01dcac009c080993100027c8252080033b02e80080ce02749c003c0828fc700037480d808029f301327c80be096b40029c115f780096091e94000403a7f40020080215b00e8b4805e2834b8005408001af0787b0803c080019903bce88056637a5c000602858000184c6910009a0809733004884802a189ca80006080232f002ae4806c08009a984f5dc80360cf94800560286dc0048080a15300ad8482140a3643500000c812208000836b2cf0804c3f0fa8003e03acdc001c08004bd7f70ac802a0801c55134250800808024d70068e0806035bfa00030080626500040082a0,
  0x6fc7800cc0837fa30004e0808a08000e3927624819a080074b005438801836a1f800720800a310599e48090080dac90028e4806a46ad90001e083003500018c804a0e1440006008004eb07f180802e08160f700053480bc08014bd0032e4805808353350001a4801406a0cc000a0c8640007a06532c001663ed60022a08007f70022ac8282155e78011a060bfc0012081595b0019f08016080492b00368480601642a4000e01cd48002a080739f0002a482760b4ea91000008801250f4440064484adc006cc00abc0012d0cec00056057d1c000a080017f5d9900803c0800329007ed88030a7f56800120b115c016a0447d0021c1c2ce800b40800bdd01457080100624f0000c3aeaf800300806ff10112c880540809f95000db0800608008597c0e54803c08018491f998c80540890901000024807a1905b0025e080008b197d1480fa,
  0x8000b322a070800e08003010c3ee4803008014b1004024800a29496000262c4314000408059030026c48030c063cc00301446cc0002212ca800ae2660e40166080059301e660807e083caf900008480ae08011e71ccea88134080051700afa081540803121010428806c072d2002040800cf700532880ce4fccfc00b40801c2d01ffcc802208011a1004e30800657330c00080802c2f00cfa48004080035f054b7c80ec080ce5100031480222169f0001a223444002a080010f027358803c0393500018080311900b1208072cde514002408be52b00007481fc01ffbc0056b66bf0012c1f278800160801813000f3c80260800419087f40801e76c684002e02e2d800620800d85018e2c80280806dc300132c82f007d02400f40ac2fc02180727c4001208dc38001008009eb081618800c080008b9bc1c08054355d28005a5870340036,
  0x803c7100138480160806601006cd8803008000618a136880da563aec0046085eb8900007880083c0dd8001608008a58facb4801408000ad08003d7017ee5000c080a80b002b04802e0811167004c208042080c6f10003548006020c10007a081106b0003bc803a080563900520880f8162d18012c08003b30566e081ea08005ab0091ec81b001a5a401e862575401e00d65a40018389d7c004858598c00281a0b5c006068b104002a02665800260800fd116f8dc801c080155f00347480740800d7900cf5c800a080240b008238803008000df080016108e60900060826263000bac802403cb4c00aa0801b4f06bc30800a0806ac1004e9c80560659f0005224cf3c00260803b89043a80804e751574063a080d085001c50800c02c47800069d63a400500805c2900051480b808007db00e55c80bc080074f0a94a480de10a848003008024c5001d78802e07b1bc005617c4a000b8,
  0x9d5180078080881b0002e8800e08079a30009d4801608014990043508018080020b080061100fd81001808362b100009080021bebc4000608019ed017d40800c081fdb30010e8802409651d3000020805208771fd00003c802ad8d3c8001ed88f1c04920638e8006057c5e803cc080007f36489080620800f4700b9448016080033d1aff40800214d6a4002403a514001008059db00036c801e35fec8005002c9c800d6080161b005d24802c0804f9100826c801608bd28000e080033502cd2c804208016c3000f68800408043a50399608050076280001805905000067168540064080099b032acc802c080535d009e6c800c725194001e72c230002808000591dfb80822411a2a801cc0804dcf0128a0829ca4e86800120977a0900001c80b80800305059184805c12e3d4003c08002d700e4ec80580803a4b0063cc809808f8e40024080011901453c80dc080374f0107ac8020,
  0x1fdfc407ec0860c8b0000e4803e080238f033fe0803c081abcd00057880480802149041e48800a08006b9686f7c8038082603b0002ec802e0884e8000e04208c00160804c150011d08050059bf0001c057f7800060800101b8eef48012080011b077058805c08008218585b0800608007d305880480820805633001fe0805c7850a8000a0801e0100171c8020080f257000214803c0a310c004208000b301d30880ee08aca27000054801a0805c2f00077880060800ffb00849480165db250005a8b7424001a08001d308005f30090c90004080566b017b208032080babf0004b4800604ab70003c0836be9000178804c08001bb0be4a081ee0262f40700080a511000c6c800801ecf4001823eb4c00300802a2504450c801c479a6c0036080008914d600801a080075502e924804c025fd4003808085a500b66c800c080ab890002cc800a06c8880056080177705c4ac805e0800b6f002310800801aea0001c,
  0x8003b902a1c08018080748900611080768977d4008a080003b080003d15a95100e0086987b00007081267355740106080f45500124881ca6ec78c000ab0715000241b205800540800a750291608002080009d08000fb086a75001e638c60000c199f58004c0803af30044d08014da850800d6080c36700039c81e6080009701ab50811ad9f3140080080166d00572c8048084233b0000dc80180802a970b6d1c802e0800ad9365100802a0805b4b01f52481ca916c48020a080ac8b00271480940454d400020827e23000418801e08083d50001dc80a8080003b080028d0cb9bd009602e22000040800607347778803808006b909120880d03881e80032080181300106c800408000b305c214802608054df002210805e08010fd090bc4804e080080f2e72f880b00800b65048ad88036220e74001c08002ab9bcea48044102a6c00040817e57000114801e08362f500004880e40801843002ee0801240881c004247da680042,
  0xa9cc8004808318190002b880740815091000910817208000a3066fe480eab7418800a808190d300010881c808a7f800ce01b4c40046080103f009b70808608007bb03a8ec809008314c30007c480301858e4002203b5e0003202503c000423d84c00328428f0007c0b026800ba08072a30004bc815608000f1017868800e082bef100011c80544230d400b408009f707d0ec81303840cc015e080373f000610802a080022d008bcc802e0800641a1b800800808007270036d080a00800c770079b0802a08df8e300003c8018080114500110481040df75c001e04470800180800f31003f5881080800c3102dae881ae08005d1081fb480120800a61018b2880b651382c0016dc73d0008c080010d0181e88018728e48002a081a4ad00008c800408001df0355bc80384665f40018080015b62969c802e080009508001f313d49102c60ba0a400acdd69dc00080295f4001e,
  0x80014b09cc8080ac081b9d7000348806808000610bcd38801c08060e90030608042080002f055a4c80560802c690006d080b408004d502a028800a9aef24007208023ad009ed08054080037109be68801225b96c003007b38400207c11f4006621f0380030487498004006d818000608001eb07fcec80180801f0d006cb4804208007b5006888802608273c500005c82bec42a70039c0800c5b0c0f38803a1482240008080293f01fd9c800427123c002c0fa8040016058368001408003fd0110808136082dad30000b4802a081f76f0000c0800c69a4280024080002f3fdfe0802008017e90382a0801c0801db7045ee8800e080184d2850bc8028080038b00d4dc801a7fd758005444d4600010080001d08001613739810030086964d00012081940813b250008a880c006ad0800401fd5980020831aa8000408019cf208a708030a2da1000200800e95001690802e56cafc0066,
  0x800fe9029630803a6a956c00180286bc00480c560400a80814be700260482420816cdf0020a8802a083596f0000948016279528003c0853563000030801a080335f000ab48058ca96d40024026004008002ce1c002e0709c800ec080e2cd00013080640b2ff80006a4f8bc0020080e14300103c80240806023002e3c8088aae6ec007819946401e60d6a8801800a4c8800380800f5b282148806606266c00120802e0d000758803c0806b95001c70808a080585d00e5fc800c0be49c003008a475300005c8028375ffc00c851a8040034080c8b70004ec80804f59bc0016aa5b90009e184544003c080009d1bdffc800c51458c00fa30ae30006c021e88002c081ab430018e0820e0800a8100432c80e0026d1c000a3e5e30009617f48401100224540094080022d08002390106ed010e080bbc900072080b0,
  0x80110b518778801ebd2b740062439fb8009a3ebca4001808007eb00f5c48002080f6070003708016080010703534c8084080224f073254800e0b41c0003ca3acd8007c97cfb0004408022310016a8800c35eff000428ed164006a0802a6500943880ae02b4c4001881344405ca0a3158014a0802b7b0447fc801a08000b528307080a8080059300946080468919cc001413ad04003601f100002e06120c0018080031d21d044802a1a86e0001845a590002003a1b0000c0c1b5800640801a872144d0809c044e68002c08004e1586040800608043b5013d0c8096087ff31000178800608030370020fc804087cec4001408021fb00769480060fa4f80036304d740046080128f002910801abb7854001e08bde0004ed4fcbc016e51824802ac087a100006b4abac001008000e908000fb04386d001a,
  0x19bf4000220812e0b0026dc800608084af000e1080480296a00098080c731000130800a08003c794c50c80ae0800223065dc082300800f59017f6081ae08000f10657e481920800e7d32dde080849be7880008080064796278880661a2e6400ee08000470f6ea081380801b9d00fc908174c8ef680014918aa000460801cb700a74c80380801583017c3c800cd9fdec002a035ee80018080116f09842880540801fe7003c2080840800dff5a4d1880640446d0001205dfe40092080333500107880281bb568004a07a944000a08013d90210f08038d9a72000880804061000d508078080037701a820816e522bdc00c88940a4014a0801bef008020800a0802c5703393c800e08014d507ab108042080868700024480b8415cd400c8080076101e674821608005030434008258050ad000340814d310017e8800c17bd1000a8080009702e680802c0800bcf00a8c8804c51b0d0000c,
  0x2eb000078314910002a082238b0006e480140803ea1000fac804e01cce8003a081886b0003fc85220b0dc0013e08007e1009834803806c45400f4089881b000024800c14dedc00b407593c000608006650097e0806c0801fbb034c9880204390b8001c0802c090072f0801a080152900218c801e08002f90050e08024100038f02c7b88028290838002008cbdcb00003880f001c1c8006621c8540004080085d033c54803c0803e1d0016a4805a0b5638004203f474004a04fb10001608066f501b60c801885026c02300801e3d0ff55482a6120b08006008001bb00ba28823a080101f002c6c800408d9bb3000054801208000bf0b506880b463a38000aa0803d4302cd44801608021f101200080660433bc0060080968f0049d4801e180000d3afea880c00833c470004f880301a5158003e616474002a190238000a1b73d4000e01c088000c,
  0x8485a1000054803c26cbec05cc02eb34001608019ed00c750800e07d48c00240f40ac0012978a5800481bfc98002408001250c44f0800a08002bd08005b3007c75001208012bf013488800c08002f531ede0813e0807c370062c4804828f8fc0018291f2400080801a51004fe480ba08013271fece0807e080046300b44c8030083a765000044801608026c900e83880a80c796800f80c8de8001c08000b308003f10424e1000c0889c8004e082191300069c802008024cd0233fc800aacc038003c080018d01ad60802a2990f40434969634020a023a50012c2d2b48001608001850a482c80267a9180000a08675f500003c803008024190124148024080026b00768c802c03611c001e08000d302b1f0805e6a5c54001e080ecb90006788020081003f0000e8803a065304008008001af01cda4804e059ba8008292c1e4001e08005fb27aab8802a080102b010a04802a,
  0x1efcfc001440c2440018083ac5d00009480840802f810007f480060801b910022108036080478900b71c802e0ff8e80012206f04009c0353c4006007748400500803119000e248018080ce2f0003f4806a08002dd0f84a88032080026b18e2b480cc0597ac01540742140012080326b0057c080300bc8e0000c08005d100b62880620ad7dc000a080007f08000fb0d5cf1022a08039fb0012ec84de0800503128220802a54c72c006222f628002a7d2b4400340e7c9c0008025cb4002a08020ed0064b8806c1dc4d000c0240eb000221b10ec000e36b9f0001c50da98001208023b1001584803e0800eed0013d8801c080008304e1e0803e0800e0902cc54801c5f106c000e01ad7000480800443080055d008f010060080006b078640800c239888006408002a100c7e08006080991f000abc80320834c5d0000b0819c0800a99001e788078153858013e,
  0x19af48027036a9b80150080188f2726c8806a1d41a400503f7d3c013e081ed6d000388801229e5dc000a05eec0001208234c70000fc801e378c6000a2abad4c001465f89c005427557c001c08001df080061100e995001a0b3c20002e1367dc01a00808a5b0026d480fc14e25c00dc3f22ec0026080023b09bc0880228ce0a400320800139067d208022082119d0003cc802a08028810027d880a26c3f3c01e60f7b78028e08024410055d480f02f589c003808000c7457534800c0804bb30176ec802a7143e0005822e75000180800eb90105c0804e080008908000a7119dcd0012080025103d680800e7fe56c0006080059903171881380a984510000088012080abf5001e8c801e08009f7036b78803c08005950140508028080003b20b5c080260801c19051c8c81420806d7b0004b0849418b0f8000c7515b000180383800070a365600012,
  0x800af100330880e408006fdd05d4080340800377063b88810e02ab040104cea104004c03845401ec08004192b0ee4800e0806caf011ac8816608007791b1bcc806008000c1687c24802a0d7e3800260801337008324802a036128005e085aeed00006c800e0800e35015890800ad3dae4000c08016e50aa8d4802c618fc400460800b11179f4081dc15f65801c60795e4004a,
]

theorem S0 : RSFrame.seg 52999667000000 52999667997512 0x410400000110500114000114100000414410014410104104000000110414410004114541554004115154511414411414410155545101441110414510104515010505104415455550410445504451114554540411055454551544411451154510554515150410515505415555504551555515455555551450510454544555551544451154455514515154554555450515515055511555415555554411541410555554555515415555155541515455455554455554554555450555545555555551555555515554555451551555455555515555515454511555555515451554554555554551055451555555555555551555555555555555555555555555555555551555555555555555555551555555554555555555555555555555555555555555555555555555455555555555555551555555555555555554555555555555555555555555555555555555555455555551555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999666991808 0x0 D0 8009 = true := by decide +kernel

theorem F : RSFrame.finOK 52999667000000 52999668000000 52999667997512 0x410400000110500114000114100000414410014410104104000000110414410004114541554004115154511414411414410155545101441110414510104515010505104415455550410445504451114554540411055454551544411451154510554515150410515505415555504551555515455555551450510454544555551544451154455514515154554555450515515055511555415555554411541410555554555515415555155541515455455554455554554555450555545555555551555555515554555451551555455555515555515454511555555515451554554555554551055451555555555555551555555555555555555555555555555555551555555555555555555551555555554555555555555555555555555555555555555555555555455555555555555551555555555555555554555555555555555555555555555555555555555455555551555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999667 * 1000000 ≤ n → n < 52999668 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999667000000 52999666991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999667 <= b) (hhi : b < 52999668) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999667 52999668 RSData.cov b hb hlo hhi
