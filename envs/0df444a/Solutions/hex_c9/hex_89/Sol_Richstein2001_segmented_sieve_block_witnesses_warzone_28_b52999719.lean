-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999719
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:42:48.053193+00:00
-- url     : https://prove2.me/submissions/39b00a2c-b158-4d7f-9b9d-05110b6598f4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999719. Every even n in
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
  0x54b64c007a0805c7500d95880180814899000128804e0805707000644800c08001d3080083f00af850040080121f001c44800203e7b0003607182400060358b8007c080037101296080080800dff11e030804e08004271fcda480340dfe2400382ba6bc01ae080004f122ac08002b7677c01c0080f6df0016ec83da073a98003635c0a402b2743708006a08343b70006e480122723400044c463280004081443b001cb0801a08030a901796c805428ebbc005a080177700296080102e6800001e080c6590001a4801812d9d4001e0801b590019f88006055e9c00d41a5ccc006c36ccac0070047184008a08054a90024188014a4d0d00030268d50001008221bd00015080e02365f0004808002950399e080660801ac900142c800aa7bb00000c60c6180044080098f002aa08012080610900fba480b208010f100505880840873dad0000f0962c,
  0xbecc5d000004803a08002650092408002512cec00101a64e4003601d49000660800551002a3c80240800e8f00387c802008027350012dc802e08001df04ba808086060ed401368a75d8024e0804d8d000e2c80760811e91004380801408024a100386880940911b3b00003081ee037954006c0802d6100b7d480040801247287694809208085b7010c70800c080092f7bab58833c080155f0015408052080e377003834801a0801b6b000fb880041295a0000c0d1928005666b674004008002830d13dc80060aeab0004a2a4e1c00240b485c003008005c9055994808221dfb000541572d80044674260005808008f9004c508060071f10002601c72c0058100002516dc1c800e01ef08004273abcc000408001f7008d6c801e0800c730191d0847a0816efd000ec4825808009890cdf14801e15261000200d535000460c723c004e080143b149538804e,
  0x809301007c608490080031d12738080900803ae10059a080020803229024b2480400817d11000f54802c081513300032c81980806a07000c1c81200802f4b02b4d480164b8d18000e08008ad2f720c8006081293b00014080c0081186d003a40800a0cd67400240effac0018080a24300060c80606b7a2c002a28c9e00014076b38013601cf5c00683515cc014e0e84a000240f0318004a058f4c001e08000f1080010d012b4902f80801159046cc88074080015d00e410804011b050017434447801ac22981000340812a630014288168080010d0353b8810208002ab2ac2ac801e08025bd0abeb8807ac7d6fc0018082d01f000314801208381cd0006b0806405e7880038041cc8001e087085b00004c8052080150500bbf8804809643c5000018812e080006b08000c104f5bd01e60800815021f2081a8189810008c0800be90032188010064ed80008083af81000148816e08033a10131a4815c,
  0x624f78000c08001c1008f1080140800755296908802e080042700e31c803e080adcb000a90801208000df02bc648004080148d01b48c80184e9e1c007a046b40006603787c00e408008bf00341c805a04eef800280800a137e36788102080f1d50056ac80f22b69c0003a0f65ac005413f8b4016a03263004f008006a108cd90801802b140001e12b724005a865e30002601a6bc001208225b90005e0802861a250008c17bc480054075f10003408015670132d8802c01d570002e08016930e976c80920801039078f50800409dc9800680809887002c78811403523000d204befc0168032f24004e0ab080004e19858400460816ed7000348808a060b34000c08378a90000b4803c03609c002a08001e74e34e08006096b0df000024804208005d50027908018bbd5e00020080064d098120802805271001b8,
  0x8018eb00dcc88002081609700158c8034443b2c003804cd9c00160800139088650802a13721400cc02666400fc1ee6dc012c10000472c3cc4803208002ab3124f08004100c68009601b0fc006802104c0072073cd8008805416801a0080139f0b09a88082b6acfc03023f1af000e4080042500dd08805a081391500396480280822b110001148006da9e38001a0efda400223c1b6000740808c6f0044c8803a08019fd00b8a4806e135dd801200fbba8001608010fd00132c805c0de1cc000408978190000e4804a08015250017d8808e08001b708723481f2039e88003c08007ed2a0bd080c63741b4006e080248503e468800a03e1fc004a080191b0048a0801e080be2500038c806a2fb6b0001e08002dd22ba148080080037101fe7485c2a6c950000265dd7c001c03b64c006c080037313b294800831d4ec0022,
  0x4c89ec001c081e45d0003fc802c082cfe30001b480580b0ea400d4b9d6ac00647ca2ec003008350e7000144801e08000716bea28806e08535550001e480ee08110c9000870809005967000fe0800c95005774817803954c027e0802f410007e880dc072570003e0ecadc01d402848400b2d65ee8000e05980c001c044e2c00260808b91000cf880820a565400365d5a7800300fa098000808004c10165f88078756ef800160801a4d00270c80260280a0005e700df400182c450400720808d29004b908080080511700bf908234517658006c08006f79ae170800a0801993011d84804405f654000a080015d0800595024361002a88d0ac01508282f4066e082e21d0000d08018080033dd81660801812ac300006089b1c000a0803533003450800e4f2d3c001c7f8e4c000e080715900422080763fce34004e,
  0x7503800ca0801fe702b71c8008374e9c001c080b999004164800207d7e8002808007b53270488006a2e19c001e0804e95000300805a65d2dc002008199f9000d84816607e6c00014ae153800160800757002cc48086080044337eaa0804c0800061045df88020024ed80006080028d138af48028090b4c002405cafc00a82460fc00a808068710057e4802a098370032008028c102b73084725194ec0026080b4dd006200800c1a015800160800cb500462c80660a29f000140470f8003c104470002e08005158eea2c8020088e74001203f43000181b5720010223083c0114080a4cb000254800c081091b001324802808008db6f02ac800239ec68003c2f05f0004c08416a5000048801e0800a8b0018cc803808001c90177d48028d01bec0008331504000a08029f30011b880b6adc94400280804c0f0012cc8044,
  0xc1563000380800581025000807803fdd0004e07ac44006409984c0066080157d0067e080422ff3640026083f1d90002b0800c0805527000ed8801e0804799001dec818a08000970b5d2881440804d05005a60802a0801163006b9480540800f6b048c0c801e0809215000588802408006650488a080da20b69400240805563007bec802e083db9d00016880021b8a1c000c7e725c004e1a1eb0004e09d8d83000014801ccc7164037208006cd058278814c140840003a0e9304005a3dbbe800f008082c7001ab8803c081516d0012c080cc0801a7d001f08801201f3bc0044327f44004e080096b00b3e080060800aa901ff64801e0515c80042081e649000b2c801c09285c002c0c0839700000480300633bc0214145f7402b4c7619c00ae080274d073178829a080ed3d000374804e0873dd7000068801e080045505ecac8046132960000c08039790331688008,
  0x5a835c001603cbe8000e08007d3007984800a1b1248001408aa0a100002080600800f0b006820800a1021bc009c087c6c004a0801bc50103c0800a0b48c4002c080605f001f6480280801607000b64801a02a790008801fa4002463220a400de7e532803a80800071027c18835a0800be9044ae48002085224f000190803cd89f28003008002870244488010089236b0000a8801a0800955badeac8012080134f188ba0801e0841cc900005c806a16b2d0000e1e8abc0006080732b003748804608004fd1146fc804ed86840005631bc74015408018c109302480c008000c707d33480140fbd7400280808b9300558c806801ddd4004287faa00054dc0b2800600802a13002e18802208001eb41bca48042080132d02a7b08032705ae40048080a41d00025480e2275e68000e08004bd00770c801e0800737001fa0806008290ad0001a082fe08010c103557481da,
  0xd268dc009008000df42df4480020809a91005e1880041f998000425f63f4006c08083350002ac855208002cf1b888081f4bad3280012085ff2f00009480600816c450016dc805201eff00072080120d003eac801a0975879000028800409111fd000030816e03d734002634dba8000c0534d00036080a26b0096a48004080009d1b7a04800c088ee3500003c8008028bdc0004ad457c00620392380012365714005a0fe5f000242b4158004225b5d40046081bb59001ab8806601f65c0026310600005e01d42400b408013273d19dc80264340f0006620f254007808118a90003a481780804adb000564815e08001ebaac73884f603a1c400bc1076e400d60a66380038b72498002408005fb08cce080100800bb703da408054037d58002c3d1ec0003c08f501700006880180854b3f000038805228c7dc0008,
  0x8000d308001a302e5690012087875b000134820a05005000be0569dc0066080013d0331c880c60810a11000294815e48db40001602e47c032c8a823c003abc43a800d808009efc633a8804208022090150e4805008bb3f700007480d00801d7d0056ac80840801ead0b7dd4800808016eb0012948042ab5e48002e096c84001eaebd6000300800d0f03d8c08002080a9c100d81c803c156c4400188cdc44002ababe4000285910f002ba026edc01740d6a9c02ee501ba800e8d724e8000208085d3000b0c80821046a000083385d0000c11d538005a08001e736fd4c800a5bb630001a0b3704008225bf48000e02ea44001e1592e00040080027748042080c808003770098b08090080296500ad3080a20802f81003f4c8076066900009608060d900fbac80140800655016dbc802a27d838001c080bfd500042080ba,
  0x64494002408000d3080014b014fc50036023ef8003c0800013b2aa00804828000054f01d08036089a0c00900809c9d00fe64803e0800a93001bf880cc0800a9f0742308150172ff0004860bae0000a13cfec0012364cc80036092c94000e080581500a2e080340316c8003c08000d302fd0080fc08002dd6cf8e88032bbf844002a085755f0000b0800439a30800363d03bc0042556818002c35bf0000ca08023f9003ef481da080d65d00163880cc080202d0016e081c8080109301875080ea08062ad00039c800608001670cf09081f448801800e208497330003e480260801a3f0045c880d80305d8000c080058f010090802a0226e40024080787700073c80220e84d0003207e4ac007602cc400048080514700057080320effd40030080ca73002bfc80460800137266e2080b40806da50028c8803207d3d4004e08066c5003a18801608000ad8627348122,
  0x24804800c4080006108000a7495cf102420af2f4001e7e505000180ad960001c0803899001ba8803e4db9c401ba080017b0b54e880d8080295d00b748800815b548004030ae180038257cd8005a080028d0a4324800c080016f08003fb00c3dd00341c7e5c01560800e8731b888801408054370005c0803a0801f390c1fa480242ae60402de082ad490000b8808805e6f8004a080fb7500163c82560802f0b002b98804a99d4d40040080044500d8e4801a806bd001d2080002508001bb0a2d15002c8bd5840018080397d05a4848082100002b26328080500800ad9008420809a08006cd15e7fc8042080ff4d0005b8800e0d35ec00240399c40046080146b2d5a18806e0803d1b00b704800c08023c500143c800a02ba70002a212f04002a2f9c5800920818c1700080c81da042a3004b6080031d1b7d6c80120805f99006ce080a003efa000020826ff9000c94801c08024af0554ac803c,
  0x80299b0023b8825a8b6474015408009f50402cc804e354840002408023510015d8802c080139f0b372080ae127ad4026ea8160801aa0809b45000bf4800865131c00960887c80048080e1c1005c08800a080236b00c3b480080d957c003608001df0800239023b59000a05738400c80802c17000d4c80a8024c5c0036084e8dd0001288004338df0002a08004ff00542480620800c0b003118804c0800d3d00c72080e008001192fe4e080f408017b90cb6e8805621ac0c003c080065352f7fc80d6727cc801f4080028108003d10205c1026a02051c01de080003510000bf0521d1003c057e880002082aa3d0001f4800a1b40e000120ce24400540827881000354807aa889e0001c2485680056080efdb0008cc800a36abd8006608017230185c4813a0800da32e9198821a08029210113348038080da5900023c803c4d599c000409fc89d00000c8032161120002408259150003388060,
  0x73c9c000608023b104058880a0080049300f528800e08028ed000cdc8058084d9e10000fc80260802b7b000730800408055e7011ad88038b4b1f800ae8e912c000ac70f980032093a63300002c80580ea624006203949000d608012371bf18c809208b7ae70000a0810e08000ad03091c81440333f4041e06b340006008052b1009c00802c0806a930016788022100000d664d0480800c295c0090087de7500002c800a1027b000263be114000a080026b005e50800c08629f5000048805408082930092708042796854001e080095f7743f0800829674000160803307041e14806c0884c19000054808c08003d7038524822808255a10002a480582ebccc007e080ec21005ec88074080007104a44080460320f4003c08001c1122a6c800e08033350014608006080208900a0cc802e305c2800f8533b1800c008015f70068d8804008010510026b8801e0825e5300006c807208aa1f70000188078,
  0x83178d00013480102e9bcc000c0a60d4009203e7c80034080002b080051b0db601001e0800371008cdc80080852b5900002c808208013af106d10803204a44400e8080243d02457c8008024c2c00be08001f331a4908014080003d08001e7040889004808008ef006158800c08107d10003e080d208001df00f38c840e17656000c05df5600030080074b004d8083bac19eec005460cf1c0010080061f01af948008076fe400063e964800061ff094002e08000c108000fb11904100aa080015d3b8544800a080016f0451c8802604625c004008031090017648042080009779b768800c021b10004810001c10639608048080015b052110804e06855c002a0801ea10024608014168b98002e0806faf00281480de080834100c66080d20ba7ec00b02fd95c0208080820900024c8036089bb9100006081b61ba4f404da0801459006c00805607de94001822e8740016057f780032,
  0x803dcf001da48028102b1c006e082ebeb0000688004080002f2d25e0802003a4600064411fa8004e0800257112fd480060402f000680800529008da0801025b18000200800481b4cbc0804e25b27400220800ed500576080086b1e30007601a12401640bc24c04c808041cb01d84c80fc0802a1d0169f481ec08011fb35e2948010078bdc00a4028d4400120f95b00018083508d000080805e83e3a4001e080029308007130098e9000c0800c895b4af0801e10e654000e081d93f001a08801c081be2d0002a0803e521cd40028080332f005afc801482e7fc003a01daa8000c0800ae70029a0801e0806c91001494805a4d28f0001812a440003c0801675000be8808608784ed00005c803a177e88003c08010fd007530811a084deab00006c83b609a14b100001080e2022f2c014002978c008872e18400180807721001344802002db2c0054,
  0x35e25c000c072c0400662225c000a608002a11c6014803e08046c9002968804608aa7e300003c819208075b901bb88812e187b4c007e0806209011170801208026650058cc80ca0800b032d52f8800e4a1364002e01be4000140800cb301bc88804e34128400b8080187105d0cc80b4080068304bbc483840249fc01e80804289000f14802804ccd4001801d004002c542d0400064926e8006008018f5124e6880520801d1b186d14802608041e702cb7880043be5f000180815bb90004808006027e6401320801f010020d080200a3870001e0801d89003224810008e21b3000024802c0802ce100671c800c02762c003a0bd5d00002b30be40096153680022608007ed001ddc82067150a8046008000df0800287016ed90006080215f00167480061970100072080048b0e61e4803e696c70000a02ad14000e08497e30002c0801208019b1001a148024,
  0x1c0cc00042080ae2b000844805e08d60001d6081ab400780220cc00d81284bc00180803acd00216480160bb428004208014330a56cc80d20a1a900044082d2bd00047880b809761c7000018803c020ac0003c080378d00b71880064c5354003c2ff1cc00660afc0800aa05dc64018a1379d000f801bd60013610a5bc003c15b7e4000608df7b300003080b6636d84001e03635800220802db501ca048086080007108001af02ace9000a080118d00f48c801463de5c01e4a8a01402646f3054008c232a5c003608021c100af88800608000350b643480c4080232700092480620801e2b0009d0801608ed07d00003c802608a676f000038807e08d231d00001c80040800c0b002cdc814c28ae24014808b78ff000084814a4c6398002001b418002808498470001688050080083f0032c8800c080701f009190803002d91000c6,
  0x61508c001e08025cf00ad5080840b100bb00000880060800709725c2c80760800503100410809808007b5084580801208079ff00a9ac808e08003717784408138080022305937080aac08684035e0800a994494c082a8080007f08000bf186ef10010080033b06f81080200801241057dd0804c16c938000208001cd08002c505e5ed000408180af000144806e08749000125316bc0076181c80000e04c42400780802417024ac4806c264c94016601db5000b609589c00480802069000db480220547b000a208030fd02a51c8140a2dfb40004080004f70701c80440806539001f0c8028080267b018b4c80088fabec00521e6708007408648af0001f082a0082d70100005083180804e190054e08060607b20006a4910f4004e020130000608009a306297c8032081177d0001c080100238e0001804d1f0003c088ee430000d8800e085ab83000044801e1689a000420763dc00ae,
  0x290138002808025e100208880a208ba4c0032026ed000123c761c00060804a3901d540802408004c70e4bd8802209320400ce031588007c08013190022e0809009f7800002082090f00044c801c053fdc046a081201d003010805a06acdc001608009ad08df90801e37986c00180803eb90013a480266329f800581e09d802b40800d8b02504080100801da70499e0807a2d599c0054080cc5900032c800401ed4400020229480090abdd480018080135d06cce8808408001512805a0802202b464001e08009a907d5e0805a08005fb00528c800692e6e0002c2d099800ee082ffab0001d481880af66c014e02748001500803b2d003ba0827090570002280c1a700018308580005408637d50000a8800208d8d93000014800a1f98c00086080220f00263c80780800dc700158c8042080094925a440801208003fb00509c8018,
  0x80048b25c200807e0800a4908df3c804e08001f300bfe88012080038f735b04824c053d24000e323e900024080c853006d4880f603d0dc00300ad6a40046772470000808001e727a6a080465b098c002a0801d41004680802063734000f01c43e000be08006490194ac80a80834ed70000e4810e11908800fc08003cb7e078082fc0805d17014818802a8bb17c0066085498005808009fd12fa9881a42890b000440800a2100bc18803c283690003617f3b4000a948870008a0806ff5000ce480480422dc0062598328001e08000e918aa74810e043d50006c0820e61001358802a080021d01393480cc0578cc00c605896000fa0805551006e4c81920800bf5004ff8803008166370001c88044080035911fc60817e08099cd00078c8002304fa0008808012b302c790802c0800683016688805ecf88ec004a8d24e80154028f8002cc,
  0x7934e8002a08002c5028b2480060654180032022c1c000a0808eff0001b080320c98e400ac0800af10e4c3c813e0800d79020388809c080010109c9c0806808014b7000f70800608008ad001db4802e0804f75002aa8806e09e98ef0000148016080030508003c700c48101160659b4006408021950ad214802001a1c400100802285002cac800e1ae930001eb645e40028082e8fd000b1c800608077030002b88086854a2c0076051180002a08043a50003e4800c05a8c40128b2ceec0372093fa0008a0802b9900067c82cad04a3801b61f01b4000a0800065226098801a0807b4f0142c4800a271890005a179e7400180801ce100240c804e42d6500066080ea6d00294c802a0803463005250800e080cf550012bc800a0808a4f001320808c0801951114ed88016080004311c8bc800c08028c10b4c0c801264b72000c008001071a11e080da1d266c0066080121d0324a08010,
  0x1c493c00280210240078082959d0005c480987e302c00e20fc828013a080f2ed000d6c80360b4393700000880cc05620000700355e00012080016708001fd05a60d00442071b400d2080021d69f23080ac080f5c90037f880aa0675f4001cd455e4005a08016c30190c8818821eb580010083dd3b0004688476080b65900051480701b29040012080cff1000618802c07f0c00004225708004a038a1c00face46f0005c0806179003da8801c4b1d40003c08109990004c88042091af4000e0801bd70f74c880c408006851f6c20805614702c002e082b0850007f8801408018b901a59080040b3478000605850c004a89dbf800462e2834006c0269040012a431c000aa316384005801dcac002408007cf235e3c800e1c28c80100392c5800a808049b50011b8801e0803121018e4c8026145a00067c,
  0x8001fd00e97c811413b21c003c08000df0dc53c803e07ba580078782c18001c165b7000680802f4d014fe08018080017fd35fb0804808003fd6a8e20801206f304000608028f7014d5080185a1a800034080003d08a2288086082cca50009dc809c08030590008d482e80804b0d00055c80182534840042097c185000010801c3cc8880014080015b02f9f0801c20cda8002c0810e710000e080100800dd304efc0803208029d700503c801208016d31ac76881920800fa3005cbc800408004692b803c80360262e0003c1618f804ee0c82e400460833ffb0003c0801803591000182c32200024080001d08000472ffd49003008016a9001c088012100006b03bc7c801202559000de081e9f500021c80620802ab90055d08010080ceed000810801808005e7025920803e08003f105574480280803037067b2480440800a7b0017ec802a0800a850062988028434748000e080125300365c80120801051051968801e,
  0x513c0001408004450b28c8801208006cd008e94809408014b100429c814c59c7d4006482062c0068212b6400060e3f30003a05547c00360802e9702fb50810a080571300380c821608f4a6b000010803a080100300641480680c4ac6d000004804208083d5003ae880340bc4c00038080296f000e9080f6083f7990000bc80c40808245004a4c803004e57c0048738444016a10706800e21763f4003e0815f79001ce8805458be5000180803ee1002c80806408002810fcca8808c05daa0007001e3c00008089718300011080640802077017808800208005d50068ec802a08031d50178d080100497d000ae7a73b403ea1431c0014ad8fef4000651342000183b1e70001808374b70002408066080157f0232bc80021d52d0005217ee6c001a080013d08001750f98f90022062b8c001474666c004ca48cec016808021b50a611c8108,
  0x80098f0b5e108018248720004c0c06d80036080035f00bae4802658e8f0002299b61c005408011d7048324800608075e5009dc88054080067f003510805608015490087bc80100800841008c64803c259dc40026080033b323560800a083943300011480788c871c0078083c9fd0000548056081bfe5001e80814e080191500246c80d4080013908003df02d2bd0300093929d00001c808e14d66002481d9c30002805e1400090080002b0b1ae0800208030b902a1ac804008046df00678c802408535d300003c8002082feaf0000b08066080c30700074c80100807705001914800209aee0001e08159cb0000bc801e0801a17000908803a084c24000822d30c000a082f01b000090804a08001b72edc5c801007275c00d208002f903835880aa1d74ac00ae09eabe900000881fc188850004808026cb00144083200800419055b8080060de3f4000a8618a00024bb52280060080018508002e7020aa9000c,
  0xb64b4003e08018a700bdb080660eb7d40120c43e34001e0999580034082b7ab000060801ad45f2400822ac108002c08056e701b610805808134290018608008092e1000163916ec009e470fa80018231f3800600a73179000008811a0802f2900058c811808001f701631484e60e41f802b208024c5033b0480060802c9f01e9d88012081ef4000c0831ced0000b4802c03d42400180205340060080574d00119c809c0bd614002808003f1013614808a0804879028ab880060801625027e048050081f1d7000b448004027ef400aa080161900bbf0800a08244bd0000e4801e3b69a0001a5d49940024083d05b0005b4805408018850013dc802408ed90b000014801e080fa4300048882a0080c6eb001d78859e8e289400f8435efc007808578ad0001248006035fb0007e20f77400280803a15032dfc809e023ab800222882ac001a,
  0x80d837006cf0808c0800de7071ca880123e3e3c002a0344c000be08005a7002fdc804e0c0e8801e60795b401c8124284016213ff680002a3eddc0078080f4af0009c480480802ae301d8dc8048080d5ef0001348018b8cf3c00843b2b440016cb1210019208017f51ecc5480620783b800460803b5f002ff481d608008c303655080a6032ae4001e080561500646880380ec3c8001c0800c950dcd40803e080364d00045480040880acd00009c804a0800853c7e4d8801e0800359266cbc806608d56a700002080040836b81000048803808038b70040a8807208018b300493c811203f420021e080115f03027481de232ed800b6080064d01409c8130997df4006069cc5400301636ec00a80803acd00b43c80080d8ea4006002ad7c0024047914002808000131a25fc808a08002e30067b0803c0815ec50006a880429856a4000e08009fd0016888046,
  0x6727800500a6c4800820800e1d00120c803042c6cc0086080a37b000a48800c099d70003608b41ed0000ac8018080c22100020c800c08067030164ec80763161d0044408011833e6e68803c081b6e90018f0801a6b16740174080e705007334812c0840fa9000044804e0804801000320808a091d2c01321240d800c40804dfb0014a08044080020b0cda38807c434b20006608013f904f6ec808a01ddc00006080bed9001254801408011ab1dfb7c800c08000c5080013903785d000a08017770032a0802008001b10103a0800a081c9e70000e480260804ce70076c0803602209400100800b4700b16c80c020fc1c01b8094d0c017208004450ef460806c38a6a8033e082bd930003ac807808036d10035fc80280a1694001806b034001a0801f0d04c798801e04d51c004808030d1003af48048080003b0b05348004080156b00cb648020ac97d4007808001b1124f1c81cc7d51f40036,
  0x80371b019a4c803c148b8400f2080ecd70002f8800c08022b704e710818c71b91800360812ca30001ac803a080083f1ac3b8808608083ff0005cc8090080178d0119bc805e0800955010fb0807a10ba5400903267bc005e533160002a1d9694001e924ab0004e08000bf0800115023b8d01920800ed500e55081500800b9300825082660800d87001cc4805a01d9500076052adc001a080dfb700049080069ac4ec00ba468a70017e1d361c005c08053b900497c80420397d800360809ba7009ab4804601ede00012080023b00690c800c1a6a54006802201c004c0810d27000204800e7e02e000828d43ec0042062a780056080582b001acc803a01a9b8000c129c6005700a0800009e54103c002208000d303ac80801a080d5f50030ac80580800cb52e8654802442063c0032081fb6d0002b080580a0bc0007a08004cd08008f5003f95006a,
  0x801da70046348190080d945006cb484b6080247d00b2e0818c080d7db000708800c0c4cb0001a763d840006580670003071479000160807f5b002fc480366083e800180802a55018168806e03dbac001e0805ae5000470800c083377900017880240c6070005a16081400400562a4004408b2d2d00002c8016388368001408000df1a2a00810c0508c800ce24f88c00720810e8b0046d881361da3540746080337f0198d080100d6470002608021dd000cd4806a6e26b000060800d4f04707c80020e81e0004c0801091017628801e2d8dfc000c054f24000e082c7f50005d88018080e8bd00017880060800fe900b2e480120a1d080010bc305800060800713004df48006282a80005c080605f0009b8805a63733c008a08000ad080022307850101020800779007c64801807162c000a2a27d8020402523001283e8c60014e,
  0x2b653c01280800647016594803a081315700189081620800683002964801208000ef082a28803c0803f0d003390805a08054e9012cb480aa294de80022033714006008000bf080010d01e565000e0477c80018080283f0059a880060d62ec000608000f10800151073281006c080926b001358800645d024000602bb1001180804f9102ce20806828ac900040044eb005f60811d350038d480d8080006119652c80660ca70800c60800be900e614801e080010d432a60800a0800eef001be4802a096a680006080017f00b15480a20802063021d6880120800a7b01152c802c0242cc001c41b4dc00260abc18d000008806a6b250c004a08002bd19a440802e0801c2d009f8480e00830c490001b4804c0800eb900e2ec80061000025445200800e080110b00380c80100f95c400d4080051104864480dc1b660c000806944c00580800d8b01062c803e0802cdb018d5880be03d6bc00544edd34002c,
  0x80065501f7408266c37d9c007008012230f84e4800e364e280018228a8800821c527c008c61ccdc037e080006708000a335d9b100460800fe900681c800c0827dc003608000c1080035b03d62100b00800133015bc08040080007f06bf40815602c0c400c22ba530006a080090503440480440d15ac0034080b7d3001dc4806e08000b50151308180123b50000a0802c59000c0c81dc764c24000a08085e10059108026080029366150480222eed80000c080072708305880b4080001f0800071122101001e08010c9010c2c80420815f230003c0801e106314000c088dc19000024805a08111ad0000d8801e04440c000c0801e4f0088ec808c080a2d1006f8c800a0ccf48006e080219500082480be0812f050025e081f208000c144049c806e08042d3013960801609287df00000c800e08002813c989880281d6358007a1e2b84002a36cdc00076b5ba44016a080007f080b0080e20b89140114,
  0x44d33c00240800043161de480147c15c4016e16d1b80028080015b0304f8806e0800ad92178ac80e408009890688ac81ae1f1d4800a408008e900e500802e2a1b6c00325a7fc0004628302c0024080078d006bc480120818073000228801e08000971d7aec80a808002770066e4831e08222e900018080482388900018080006704554080260282c4000608005cb01ef68813c4d27100074b81488011a0306040028080032909212482122746a0001e08759230000d480100800829365c4c800201b80000121e5b64002a327508001c0801f390d3cb0805c08133d9001a68802a0ae19c0396081d6ed0002a8805808055270003d8805c08014991881708016080127303765c803e08009850d9b088196080668b00102c80780802a730006cc806801ca540024080bf4d0001f4803a037da000900e6940003c080135708b698803c0800c9d00db90800803b7400040,
  0x8153e5000ff080b408000fb0721c880fe0e9b0400ee08000b3080043f04c65100143ce3c8013c08193f1000270800616002c005410b924001e08003b908003df003e4100360390fc008405b9a40008028cf4047418224c01e60807c690072b8802808021f5004878801e08206170006fc803edcb400007608049ab00fe9480242d7b6c00120800d790067688026099a4e9000014801e0800c6d013f6080460800577003624801408012cd1151d48030304e14000c0a524400780800cc701d254804001d5bc000e0a74e8000c08095e900ccb080be08019ed00099c8180087c07300002480ba080006728a820808c080d12f001b5880300818ead0000e88078577d98000416abb0008c0809af70066b8804c09f6c000ea0cda4c0302080087102fed880de082b9a90000748028274c2c001a080152920b6d8803c083bbbd00005080d0080048100e250800e06c61c00340800d036a521c8054,
  0x23f08002a01cd4403120802947022e2080940800eb701fa88800e22ffb4006a080227f039a9880360814d5500195c806c4ca0f4000e0820b3d00018880300d221801001269180056a7dd4c04ba0803871000a388038122668000c0800281051ce0801c0804d2701984880320315c4005408000a72b624c8046208e9000265f8c2400e80800a210100ec803008038e1000fcc803c080074b96d92c80500800d2b0b36bc802808021dd079c2c81e803a0ac0028022254008408123370007a480b0080041900b6fc84d4207b4401500f6004001e0802e2d0960a080040801c4f00e0e8801e080097701f9d480300800d1f3993cc801a4d7418000a080aa5900015c803e0800301013948808a080020908c4bc8070080119b0026ac8066080bee7000378806003e11800422fb284003c2bc254000808138b300050c805884984c001808036b900216c80363997e00048,
  0x803af3001460803436d698004e044dfc000608553ff000270801e0800dcd001fd4802608043f1004fa880480309b800240800481016f30807602859c0024080cedd0003cc803208000df264988800a08005bf0a6dac8072080228706fa20804a080406d00239c808e0804369000c90809c02f50800360803761021e4c80560f6d6000a2c8c9fc007e078ce0016e08004ff2cd3948370081ed8500039c8062047260001e08007c3004f6c80e20827adf0001208002afcfe400dc644cf40036080159700d938802c06bc200046074c4c00028dd51000180800949004360800a375bdc00925fd598000c04fed0000c080015d16c418818a10da8400de08028bb094db8809e0808c6f001124803c0800f0705182c80040800593089994808c3126040010c55af4004a08fd200052080a54007e2c9ac0009608011a500407480206fbc14001e,
  0x8003010a81188072080125f0043648088080a14100eacc800e0801ee30050d880a2b75a5c00180800dbd0022f4802e5964d8004e0801807159e7c800e08001f3025450802ac2c084001c08032f901cc5c80420c690002c608008ef058e7c837c08002930f4d1c80720800f170109f8804408008510821b0800a4bf1ec00620800119026048803c0804339053d40803a8970b4012208001cf973be880b404d3e001a80806a3d0045f080440806113000e3880180811c0f0000e880300800ae700522880120801c4f00427c8028209f7c004e0cb748003608621050001ec801ed5eb80004808001b702ddb0803008001df015d50801a2ee6d4004c33ba0c009207a12001cc10000651850888122080063d005014856e0800133018d088036030924003608003f50fde9080020803b2100157c803c08005db005b7c8034080076d0712d48038080246700295c806a080279b001128804a02d674001608046e503d2488044,
  0x8003df08004bd003db90040081a9d50000a8806c081104100027080c608000a308002a109a16500200b83927000004800aa70f10008c3d87a8016677991c00e02dd65406360803be1009bc080362d0344002e08025cd03d9f8801e0800d01030294802642d7f000a80573a0008208030bf0012fc801e080e09f0001e0802a18cfe40006034c800006a8bc4c001a1417c0001e08664b1000154800a08004c752017080360a4c56f00000c801a0803383000eb0805a080371b02d3ac804006e6c4005a02d19801ca0832b9300010c804e110378001c080073736ff00802a080632f00173480a20c7b48025827f6a802ee70c62c002604ea700028080048b3a8cc0805a08001617fe054804a08006d3204ea880041defb00018080002f08001af0582c10008080032900703080c6080c1e1003e8c80360b35321000008804c022c20000212de64017e08003b303b22080329d79cc020a,
  0x4c976402dc0897457000024804e878c88009e081069300053c80280679bc002008251e700061c800c0800515004d84805e24859800c836a568020e22f62c008c080017b50b48482a4030714001e080425b011fd0805008004a3004c9080a80800be9077b6080060b428c009a08017e907b42080380800cfb0100108018551c00009c272768003a0819b730000cc80300854f6b00021c804a01eb2000b21239cc001a028b98000608011ef007b4c801006d95c006c080097706e64c803c065d6c007e2dc45003b00806ef9001b1083ea08005a700341c81f80801c33016024801ca5246c0032589af00016088d7c0032080002bd3730080420844c890000dc803a0801a6b0658088032085c78500005c8016c703f8000c080016f00f660800c05a6d8000808184c3000098800a085e945000054801250eb0000367b1bcc009c08006c52a1f5c80aa,
  0x806ae7000a5080da07e66400100c95640008626fcc006a13ebb800500810279000788804c0800a81056520818208039bb0161fc803408003b900f024805c73b88c002e080160f069960800c6610f80002081008d0002a480360b8b58001608001af0a2f6c805008021c10011448054388cac000408060bf00062481805c610c003c080085100bd3c802a080166f0c8df0847c1d1f88007e11f7a4002a08f7d11000028807c01c8f0001408175e500014880100803e0f04d058801408000f13499a080640806139010d88804e082392d00039c802c966ab401922fdb8000580800f7f00b1f0804433ea2801ea3174b40054080018d0094a4800e0d189000340802065001158815269eb5400ae08152bf000148800a0818f9d000594801a08019cf19ae0080400800c070022808042080158300105c805c34b584003a383df000660801e49050eec80b4080003d08001eb0c91450048,
  0xf1e640078090c0af0000148076af46b8000208088f3000e74806608502f700006881420803ea1000c8480920808923002cb0803608002930b70f48010081f80d0000b480c20800071080009702bea1003c0329c800460870ee9000024803245b768003602c5dc0276033fa00342cace4c003a08051cb0011588014080046908005cb004d81004608006473a931480900a634b300000c800e104a580028080005308000b508cb99002a08006110032dc800e0800af30cb9d880dc1047c0001208392b1000054803c080349d0788f48030310254002008016ed000bec80280808495004fd4804e100000dd218d88020085f1bf00024881ec09f5000090082a1990003e080280b6af0003e081c05d00044c801c084f4bf0000e4802421746400140808ce9001d8c80580ac674004808010390086ac807e08001070345308246031adc00b03b641c045c083d6330001e4800627038000b807b6f0003825b1600028,
  0x808e8d00060080721fbc5400b40802173004af482a208002a5053e7083ac08003fb015348803c08000d314a660804208000f10800133115d1d0002080608501d948800a244f140066c472080062080013d029c8480160906649000018801e080da2900723c807e026c10000c080142f05dc78803e080dd3900122c806c1b862c003a0aea50006606f57c0008b3a944006608016932be008801c0800dfd001cb080025e3f1c00340be4ac000c0ad70c00380806409000c1c8012080023b0423588072081c7d10000f480dc621bac003808dc1c000a08867170000d880ba32d32400d816d15400e008009770260cc84420c999000cc08001190147d8825808009432a2748804808b7b800628363d4001e0c6d4800600da2b800240bcb10000a05a0b4002c0224e4006401e1ec003c08004fd0632dc802c02cecc00822063880002,
  0x803a5100054c800e2999a8000604eb5c003a0850c2900004880b413626000c008004450184e081820dad7c02ac76908401a208005ab0897008032080292100dc248016082d2e10003908006024504001401eadc0028033fcc008008056750118f481ae0c7ef002300ad03000220800b1b07c9ec8026080d65d000460801c0fe028000209e17270000148052080003d08000fb8ca9c1001a4d438c00722ae9d800061a3f14000c081e5590013c480b206cc60022208018350150fc82880805a4d00633c805008003f1112b04809c11087c003c7d318c000408003f51d1e648020030724000a080a673004320809008002d7012600804a080601101e4cc801e1dc890000c0a2f3800e20800059145a648066080018500e2f8803e90c26c013e0800b47003cb0809c06a538009c13d1a0004e02fbdc00c60800e8700390880220801979091d7c805a,
  0x800a138559f080020809d55000fdc801208061ff00032881060800359017afc826408003a100504c80321683d0001e020444001c05cdb400320822d11000c0880722fc5cc000a15480000860848b410000ec80062e19f8001edbe45c001e1d34b00004301848003e7124ec00520786d8000801c68800283c28c800e408002234c2ae0803e08000950a6c0c84ea4ad27000505e8050003408002f9061a5880aa080040903c9ec801e152bd800cc8225600010080077302c880807a080055dceecac8046241b00002040d740000a10c70400609ad01c001406a144007201da2000961ea7fc01de0857587000048801a0801517001f64800a08036f7011d308048080002969942080a808001df01e81080020885b3700008c803c080489700053c800c05c3fc0060083aa4500013480460800161010a7080f208119ed0001f480f4,
  0x80632f000358805e08003d7966a5c80020315e802760802fc30004b4805ac781b80402081fd4b000ab4800408000b308001c10376450012020b380006094622d00000c80200830ddf00094c802a0431d800a013cb1800125eafc40012080006b080008b1db8910042080a27d00c894806208012af00c2c8804c0802add05af30800c0805c0f000348802a1df34c003e0803f3b002ae880224994c4002a08008590031b0800c2de2c8003c08006a1195e408296021b8400c608015c1000aa8807e7ebcb400be0813a590003f0802c08009fd05e238823204271400445342bc001214fca80058b183b800847ae590002a080a603005e14806c08285c500021c800e080becf000748807e2958ec004608008bdc81ea08014080467b002198806c086260000ac6f50400480801d230833c480842c2f5c008a08002cf16cce081ec0801871011208829a60a16400aa0800f67003b808028,
  0x285524001e080285d00701080060802a9d006a5480160803d850527e8800c08026b30fd4a081802f8920000c0815cf100034880141000071119360802a0806295001d2c80420800df3003848801609afec002609ffff70000108022086028100006c8002070f180042463afc0034082801500011480780802c1700ca74802091889c006008174a90005b4806402862c0026b3f098002a080065b14a8d480aed92a1801d4080b4c70023c0829408000590d433881069ca44c01d0080035501b40c802a089494f000028800408055d90005d0806c9e00b800120800d3d021624804e676ff8007a0803217000f8c801208003b99fb4a081c6080110502163c8078080260f000dbc80120803aeb008340801e08007458d057c801e08018d9028578802a072ad40008080026515953c80cc080c3e30001248006086a3eb00014080701e85e0000270b3ec0006044cf000a00fa7d000c8853400024c,
  0x8003d10a6fa0800a08020b900ee74802a08001c103709880140a6074300001080220800f0701191c807808019b10032ac80ce08000ad4678c0804c080016f109c0880b60c10a5b000004800a0800cbb0291d8830e0a710404c80804109000f4c80280800a7f747f6c800608875b1000120800e080030500631480060576b8007c080009508000d308dc010006080006b03ecdc80ba056b8000a2082facd0000e480060801e25078450802a080085301ad2480120800b9900bc588002080230300d64c801608006f10060a8803edba46c00460f1080000804ef500096a40224003408001eb00a52480380800c2f003afc8096080035b593bc0807208097eb0016348030250f9c000c0c04fc000a03885000148ca358001c11091000301122900014029a68003431428000262ac22c000a08029e902742080180801da7063a508060180001d3372f08084084d1d10001388228032a4803661274ac0050,
  0x46e9c005a0884a43000078811023648803b8080e1770004088074256250001e0800f67505244800a08043e1004740820c01a69800c44e5ca000180801f9d00d3508038094c00002a08006a317252c804608001b73e89e0808008c25090000a0807c0800755439f38802c08011a1006d70800c08002330d69488072abe0fc00240800b11005a648016a8ff600032080040f006854804602d570003e0800cf74607148028137ab4005434ade4004a08006073046d8802e2ea27400d408004fd04ec1480660803f650033c880c60296bc01060222000012cd72ec067a075e7800100381d800380a3ef800b408020510047908012020bcc000a9421c8002408004fd1efbd0801a080028708c744800403ba54000e2df95800280803be1006dc88006080518900984c8012a1d078003c0800a1f040aa08006047b2c0050083613900005c80ea,
  0x7ee6400301c8954003c08000538edfc4804801f5cc0020028b5c000a0800509095868802002cde800e408003b300dd0080be03ef3400e608030a300c11881ea0800eed0098f4805008995ab0000ec8066080006114c638800a41223c004e080009503e4d8806208256ab0003d4801208012bf09caa0808408014e70389c8800a09ae84005008023c900dafc80288896a4001e0e9ef80066081309f0001d48008080146f002044808208003f1006888806c08002dd00e9a081a6080034700a2448046080017f00994880201dd56800a208489bb00032c83ca1b39900032080e24002408079c900a6f4801608762bb0000a88012083433d00030c80320801e8912e5d0801e0ebce4003c080101f291c74800a08002872b0728801e080010d00fb7c804e080263500edf08072051f3c001a0256d800160807663011cc4802608064850033a0800608015f72a8b6c80280801de10479348018065b2c000c,
  0x8003c7131ca8805806a788003e5244dc003c08004a900391c802a01ae40004c080097702392880d408001f300af0080641800005613cf88080a4078800e8213108006208250550007f481ce0802fcf026d6880ac52c530009ec49244001608011fb003a6880425ba334010a08003cb023750801c089884500001882e2080031300909c8018080118d03963c800e0c7f78001003d3f800c2080595d0002d4804808ef041000014804808162370001e4802e2ab56801680812341004818803808000a708002cf0299d90036080181302341c804c08000e321786c82c0086c2830001dc8048080443f00b57c8064a7718c00aa08909850000c8804e36b32c00181802b4002a583c2800060800829036e84800a116e08006808008710413c8800a97800c009e080020908002a1030d890010439878001421ca90007c0a8df8001208007cd5744648284480bcc0294080092f003c748010,
  0x8049ab0004c8803808003fd08006f100462900220c8cdc021208005d11577c085c80bd390002c157118005e08021c1024c9c80327091c8001c080004908001eb042901000c0808ba900022880202c5f48002214dc84001e085bff70000a8805608045f500d33c8024080abaf000adc800408001b70820a4801a9dff5800a00fa0c800180803401001308807e08026dd00396c800208146a10001e881142468e0012c06ae3800240800d81005540801e08f826300001c80220801a35011dc080a2065d2400c20f71f8006408000bf08001851cc1d100365040fc000608000e3010a2880180b4c18010e5b0764000c081ebe90013ec8008821d7c00a210000110800071439181007c4b60d8013e0b0a8400b45c651400124d5080014488522803500800f47002ae88070080019101e918801408f75f7000010809606d9cc004009c4740032080b3cb0001c0801e0814099002ad48066,
  0x1d58a401fe0802e3f001988826808131ed0005b88068241fe800460800851003b948002176678005a08017cb008494801c08005d508008290039cd01863dff50001e0b19fc00420801f1b00fb70801a03163c001802c7bc0006106d00000a080052902cb8c800e08016cf0101908022af13f40032080134f0012f880280800c7300ac38802aa8069c003c082c2870004ec8062508f8800900641d8018608fccc006c11b4e4052283c90001de43101c001a44c290000a0805fbd00e73c812c0800257022c5c803e04a218003008142750021588016080157d001c5c8030048c0c00900800ceb01038c800c026d6c001e1b4db8001e08003cb022d64802408cc43100003c804a08000e300ff10801e30bf840054d98934001003e82c00320869a8004c02ad50000e0264ac00109e811c00a4084f34000a,
  0x5fab00066080009501e124801808000b5080017f033cc500040bb2cc00120b88a80036080937300054c801808049e1003c9c80066ff8a00024029568002c3800002728a20c060080062b08f840801618d944007e2e0c68000c7e360000720f5a24001a9824480072085ddf1000074807c2ac9b400ce080045534ac3087120803199019ddc8096080018d0460e0803008001f3217a408044080038f0ccd58802a33f9ac001e0396c8005808013ff07aaa88020080110508a7488010020208005c0905600004080067fbb6f08800e0806efb0008a480340802f45036f24809608000a7033a68813ed8eb5c002003d694001852e514001e08000f1018200803a080055700cb048020051d04006a08108170017e8803e0c0194001005a204003c08006650144cc800251b260001606b964037a0801525001c4080300801e17000820803a08eb6c008c,
  0x80074f088bb08004080312703f648802a0f998400080639ec00066e31f8000496f81000780801c330009c08018080dcb5000150803c080035515dc08809208039e5001f2480100800607048804803018993c00501b30bc0010080927d00b4fc804808008710231cc808422b42c009c080500300045c8074024ea40004080280d04e0b4804a0804db101b8e081d8084216d0001b0834e080092301e474833ccae09c00140cdd740004d93eb400307bf6240044080d09900036480465f5008000c53f16000140800607003b38801c080637f00948080060802351003f3c80801f1264005a0800c5f006340802a0858ed1000274802408b8649000014805a080015b274cf0806c08011a5059198801008054f70002b880327f7e5400720346300118080349d0006008060080010705d54081220809ea10046e4813208006b900a5c8810208239170005bc849202b5b000e20228fc009e,
  0x804bb502c1d0808a96fa6c000c0800fb30f7afc801208000bf01e98080300800b23730d20801208009a30c3484803c080a7650008bc805a0977f0006608023b10fc01c80460801ba706097880540b535000a808000710a3680801a0838c4b0005a48070139f5c024608020c3009360804e080ae7100506482fa0801ab916911081aa056ed400360818f950003908012170a0c000e06ce90001e081259f001ad4802808003a10800595005b8d002c080025f0141bc80160801eef0684c080080287900034080010d427bd88026080046901706c804008043f900d5b480500815bfb00016c800c0807c37009874803c20a28c000a2d5e68001408008e10028d080181b3b200072221e1c002466ad5c0072080064d066a10803a08000b308002f9025d6500e65000f000c006e8f001f20801597061abc84f004f974001a081f64f0000c880120800c0b00bbf48040081b35300183c808cc84e3c00f008001c105a6dc8066,
  0x9347d1000028800c4d9380001c0800bcf034968803e0802e0d00b65c806008006530bf354819c020364000e026518005a4c0bac02380813d2f00020485b4081c08b001afc806c0827b450002e480400801bf70008dc80120eb3b000021703840040080020b0cda1c800c080103f01e99c80720804a5d00165080380800a63024a40802a0d618400120301880022080048b0931148054080b2a9001524807215a3c80030080042700b388805008007f700cc88815c08002ab01ce40801e474fac000a08025f90f35d0806829bba000100800cb9003780809808000350ff73080520800d2b0569ac810e136cb0029a0403ec045008001850357e4800808003ad00413c804808063c5000394802a5fb8e80028081328f00013880180800761003d088006046b3c0042080099b51d218802008012790e84d88016080116f19b09c8038796bd400ca080bdb30001c8806c08905590000f0815c9fcdf80074,
  0x332570001608009eb0342cc802008008330e040480540803bf500117480240c350c00d297f2b000240800eb901df38828c0801a5100153082ea080594d019da48156080017f7890b0806408041ef002508800e200ee4005e0800b47068c10809208000c114929c8060052094002808002410302648026080ca730030b0802232b01400060806e3b00108080180802fe705d9f080060800cb30022a4800e0612c8006a049fa4000c080be1500012c80020858283000278811e080135d2c0724800e05f860001686fd8400864c5c2800a00800175b88b88801a34a324002208003010410708734080d1c3006358802e09a453b00000c80540c6d5c00566632d8001692a8c4003030567c001e08000430faef08042105d14005a2a4128001e051e4c000608003597d361080025f91ec000c08082850099a480d6080043f00b5c8802a0800cbb0aaba4805404fc14001a,
  0xa4f2a0005e09d9bdb00000c848e02724800060800d55001744802e081124f0001e0800e9069a4006a08002cf09fc9080020816fa9001a748034b654ac00740811f6f0009c48018080543502c02c80820ed258005408000fb05acc081260801e710053f4817a09c18000840800d4f2c6bf88008080268300633880042751600032080075784fb44801e01b340009003b36000180a5d3b700001080121ece2c004e08058d30035508042080eae5001864807e40187000300801393007eb0802ec153b40006080034701768880360766440360d4ace401e208056f300c2d880280805fc50079688188142e38000a080474d02de94813808000ef0e29748036080201b00a248801a10f0fc004c080025100b5a4802c08001bb0083e4803008016e5000afc808808010bb146334801a4bdd2000243d4ac8005a8d073400ca020610003c0800b6f015b2880140812e230001308030,
  0x96e47c005808f27401b6080012504e660803e08002770462c4801e473468000c01e1f00010080abc50011d0800e48c1fc000a2f6f40008c08006a30a4de88006080055100952480120806859000ba8800a275b7400149536ec000c4cab6c00c05436bc019c08036e900230481c2080af6d0001f8802c1b433004b608023a708b48c802204d520002a08079b7003ad4801408001cf0600a480040801273000f5480a4080051513f2ac802a066bc0002a0808fef000194802e08011d1072630800c080422903df68801808006fb5709a8800e0920b8100001c8018080128f0042348048af9c9c007e08115f900389080300816307000a708070080854b0022b0800e01cd6c0040d14c2400b00800f95002b248018113954002808b79400904ae8e400f6080179b1aa948817c0800049624e5081542614c800188fbde80170080042dab867880223955a4004a,
  0x80030500bfac8048504fcc00da16f420018608003e5022b7c804c080068580345480ce2edde0015a080388f015b1c80180802eb1094ca4804a08077710006e8801e02ee2c00221e8ce800207e7f1800a60806e29000fb4809e0800287035960801649d9dc00302de034003c080064102121c8036080009d025f508014081a0fb000bc8800a2680bc013e0802ea50552a8826a0819df300027c8158127bec00c4080c4cf002844800e081156300251081fe32bd84012c069634000a081098b0002b8809808007c9645a48806008014750559888004080b3810003308068091c6f900002080de08011e7003aac804e039a48000a9a3b9c007e0800eed0055f8803609303f700000c801e08009892aeaf0805a01deec0006106f50000e06df7c002a830ea0004603bb140072082146f0003f0814408000ef01ae0884140806553005c40817408047cb0006a880569200540018,
  0x80130704f06080f408006070366a8800608023bf025c74801e08000830b8fb0800e08007790020b4803a08008e9064fe0801a028e2c00d60ed54000147801a800e21eb3dc000208003e502c6f0804808021f1005bc0805208006df04bdbc80560808b93001310800c2cd75800100faf08004a080674500070c80603dd50c00700804a8f00972c80780f0d5c0020411d0c001608095b10001988038066f5801260872b2900010c84240801c33000f0c81d608079af014698807c0565800068123fd0003a080357102eb6c801810000a704920c8042080018d7a4888801e08211570001a4809e0801669020a508028080d9d30036c080780880b000020801ca50f094c804608018b91dcf408030081036d000360805c080059905fb188036120ea4004c080ed37000474802c1241a4004c3a2744002c080057707387480e42c5bac00c00878a850000ec83e40800025062444801c080065b00843c8018,
  0x80045d003308813808003fb021bd88292080394100462c80500541c400a24522700018080707501a1a0800408a50a90000488038080042d0071c8803c18a0d0005808145210009c0804e078294001e0812373000348800e62e4ec00180800a9374161c800a936f780054411de0004e060e64004808009550ab45c807e080188501981880de08423190001a4862c34fae4005a01b530001c02af480006094b589000024804a64bc38002a09301c00fc8f0ecc011a080a2070005688028036ac800420800301021b4c8008ac61cc006a0800b9303702080a8080042705dc90805a080020b1986848026080058f25d410800c080085d25e4588012b1b854008a5adb400034080025f047748802c58a300002e080009d06c53482c00805c330050cc8226095ba5500001881764d2dec00fa08073c10006d88002080004708006b90549d5007808023450090ec805a080013d0587f08078,
  0x80020900a2b4803201dcc807845e437000360800fb5027b948026080493700b6f880460802f0901629c802c01f1a400240801843002e04800424716400aa265b50001204602400b2080582b0040388030054468000e07ab6c003a0800151017e08800ea8068c00420800c6d006dd8801c19e300002c081381d0000e88136085da7900006c810a10242801063206f400de0810e4d0002a081160a1838f000014819e081825d00009883700d7bc800bc056ce0001608003b32f289c80420832561000690800224194c001c08b6c2d0000b4802c0ba4827000004802408016e1001144807c0fa1ac000e1a74000004087794b0000a88060085fb4b000198801e0800137080044302ce45000208001bb09413880820800067257934805a33aa4000a80801c1900f6f0826608018b9000be482b217d640003063a7e0000a087036300003c801808000e901956c801ea03260002c,
  0x80018d9157d8850a052a8c000a0bb020003e0d2a7c001008001cf00f99c800e05fa8800040853bcd000120802c08075a10001e8800c0800abd004db0805a0800e350495a480125f32e8004608002ab1e0f6c804e411630002c5e56e8009a4471ec000c08026650071348012037e180002067a5c0040080396b04fa1c803008233770002dc8024080e70500116481b00e99940020080f6c00480803a13007c6c8184080081500a3bc843a1b4850004008001cf06ff30824e02c62c000417448c0008080c8810060f480301c90ac000a0800301567e888048080055d004218809001e6d800d208a35b900009c801208002c54176308026193e940012080065301ac8080180800ce5057fb0806c0804bf10004d88004aee8500014080044f0127e8802405ff0000a808074b7000bb08004080bc4500388880241e0720000680c094010a08126590001408022,
  0x808ac1002318813808007510021e8803a0cbc4c00180800a99146f948014397bc4001608009e300bfd0800808000ef1256e08016080044f0800599008245005a1b63c00014093068002808051f70004c8803c0fa1d0002c0801f850063e8807e080006d0a86a4800a089a5c1000018801e0802bbd0012b4806ca5b514008411859c004a0c3c88005208003f50bacfc800c0844d25000084806e08138430009a08070059940005008022e1001ca08202bafe4c01e0080f13d00051c8162a88a780386080b587005a94809608003ad345aa0802e5d071400360808f2d007218805a0800bcb00dfec801e081209500067880060533f40018080045503485480360803853007c80800e080700f019d9c801e03b7c8003c2649d0006008014b1001a50801808003e500a1c0802e1c5f3c004210b3600038080adf9002170804808000fb0690e080309dbe80028836203001064a1d5c012e,
  0x91da0c0026083afb50000b08142080042d01cb2480080225d40036beea3000e2080531d0002f4811c08063b3000634810c29afcc009608001510202b080ea0841bc004e0812dc10007208032081cec700032c80120a5ed8002a08015d701416480300800095080017501b1fd001e080079d0c41a88022080101f09981c8032087eef300004081320a0580100001480e445f10403d805f77c000c084dad100037c80100827a6d000c6c80480807e730008f48062089ec59000028800a08002a50526d4800c080022303e91c805a20da380008064d480012584da4001e0372b800040801105001080805a080033d2eb8c4803c6d8ccc00e408003a98f5584822808000ad08003fb06603d0254d759fc002220dd50005c08018eb0021b88058164f5800060816cf300225c80840805245011ae48014080926b0010cc8046080011b1d24a0804e8260ec002c5d7b5c002e08018070358b08212081e2630003dc814a,
  0x85c3e300006c81d00832ecd0000f4800a7faa7800546e19c000f2088733d00014c80820800b3f043098834408058c702f170802a08069430019f480123fa22800046deab000181943a0012e0e329c002a081e8dd000c1080760800293062e4480aa080073718a51080160808e75000cb4804e0800e71029a1880140493400012080d1810001fc814402c56c0076021b8802ba08093f70001c48054080f70900103c80160800f470e0820801885da30001434637800460b3eec004a0e6dc802080800347010758814c0800577098cc080f4080031d009528830e08029f3000ab480180368b40010080d06f00102c8012080274d044658800e3b065c0012080260f006ec8803a08012c12422bc80483f0ad400182af36c0024660abc0014080044f00d8a480640802c09000bf4808c0a1aa401480801b830202448032080008308001670ee51102a4089a4800f00577680006,
  0x80000d1a9640c44c01a518008a06e74c0022085daeb000030804e080b87500038480906167c40018080163d0b40cc8002080032b2ad820800c08019ed0ccab8801629973c003c0806b05004374800e0423c8004613395c00380ef9240010080060d040d94802001e7dc004e080122b00343080ac41ab28000225ed94006c02ed3c004e64ab4000660806251000314802401f60400100800133037fec80ce080bfd500145083a60800e1d24816c815208002c501a780804c0b58a80066060054001e083b0db0001e0803e08455e100005c804c2bd1b400860800a579b8540807808022db11f11081960800da3258954805c65962c003404f29c001e08046450003d8800c01fcb0002401cdb8001416abc000040981d3f00001880ba0800167698124802a0d6410005c02025800360846fe70003a48042a6af48015c02ed5001ba,
  0x80005915d0b0801231cb24001808003357865c48092187b38002202c8d4000803de14000a080b92f002490801e080003d041fdc8026080050305fbe8800608012df00385c802208007c917f5c8801a0c29eff00000480061f78b8005802a04800840801231096780804a01ce2c0012081e81700071882820bdff403ba08046030003b081a4d4759801081c7e58002834033800502009f80046081d39500048c80060801613001410805a082d0c5000b4c801402841400420805d41000350802236885c000c081491700021c800c08008f9614c4c803c7a1a8c0006029d4800420807e47001a4c80320801d390097d0807601b0840008077efc005e05d0a8002408003b3038c708048080be0007e610bcc005408036cd01d7fc8026080d17d00163080523b457c00480801b7308349c8008080721900d1d4802a638278004008f1f9700001881ec,
  0x805f3b0165688042080201d006fc480602a128c001c08019ed001bcc80020805f33001888800c7f9120002e0800083a65b04804808b03450000b480b408006c500c9cc804a0ea7d800729f7f240006080063d6fff38807c08000ef022f50802a0800061064adc801282c2a8000e0805f95023b0c80340804e8500123c80e4298cd401fa08006df06e10883e2b5e024001a080098f022820804206d8a400a071858401946b9bf4002a080002f0be960800c08046130180f880a203c4ac002208001c904b600800c01a928001e0801ab1091a64803c08000b5080046301dcf50036944e0800740ce36000780800d7900eab080280497a000126acefc002a0800a31ce93e8800edb5eb400280801051157f2c803607947000183815a0009e2b34b403a20805f770013608108080018d15953083fa06f33c00741f798c0106080bcd1000d9880120800751080080500231d002a,
  0x4cc340016ae9b28000c0800047041010c0142144480010256f98008a43b3240024081e04d00171c804a26a0f800a64dd4bc004408030fd000b74803a0802f810013b080721eeae400360802bf900a020804208003b300612c80c608c7a3f000090815c080042d063b2880302486b800c2080ea7d0006ac80060809c9d000908805a68295401f8831254047e08017632ac438802008038c5003aa88054080151f001d208016080d01f00012c800c09e97c002a08cd03300001880ba0805a01003ffc80502030140012085666900007080842af6980076080045d0e382c80200800101056c0c800a03f9a8000202275c00343454d4005002f74400d683a2d0004808004cd00384080a208003f507d5bc81b013d4b4022a0808ec7001f58836a080132700200480080803023000ab4800c071fa4008408387c70000bc80883f78fc002c038a640072,
  0x80025f00877882de08007f7120b5480960800241028e80801808041ab01d7508054afd57800c60800059080040907475d000408005ad005ebc801a080011b121060802a08016f9002bdc8064086c4c7000024819a026350006c080004308000891a7639009a0806785003b04800e0be8580046080038f0ef0dc80020800c830c5878805a02e3c402cacc40d0001c085de8001e080696b007644801208003011946288048081523b00028880b60806719013414800a02a8880030080aceb001278800635967c004808237190001a48018080102b05bbfc80f6addf90024808031990047c0801c0800199086e68806608204cb00015c80060803fd30211b08020080051700491080060803161004bbc80520806fe90003c0802a0808771000714812c032184029c0808a230008d4806c6001ac00f64cf258005e05351400860c2710006c01a428001e0c2b3c00460800445a0dd90806850cfe0014408001df6e21088372,
  0x1b9564001e080004308003f50eb8310014289348000c064a50005e0846f630000fc8006080055100d36880304723c80036023a840102041e3800e487df50000c0800f0d00cfa88026080281f07ce64810e080060702953080f0080051b19c15080661660ac02c41f666c02e808009771353f4801208013f9002a58803a0814a1300168c8024080247d00186c803c08069c10002ac80320cc35000781e4360001e080068399730480760802b69007338807a053aec004208005d10a4b0080040800b89002928803601d4e4000208003970185d88034080095527dfe0804808008db10863080b49d5f48001202a1ec004208007c3774d80802445ac0802040800f5302c5b08002080b3090090a48274574914001e08050030242e8800c080023902dab0801a1effc4007c0832b7f00078c802a180cf0008c6baab80004b99eb0003608008270d344c80780a5bd1900000c80c6,
  0x8176ad0001808014c522c8008e08001fd18a38c8042080082707b4f88014142f300354489698035a08179b9000ba48174025d6c00700d0fa4003008006cd02fcac800204296800060800269007bd4801e08000171c78c0803608003b30c42dc8028081e83f001104802408000b30740f4808404e74400060807fcd000588801e05ad2c0036080095f65dc0080240e4a0801b801b4480066085b1b30000dc80160804e3500f570800221940c009a08f0df900001880500823de500006880a6094bcc00420838575000258801808d80a3000048801802c14800e602fe34009608002d724ccb08106020d3c00260804c55008eb880e808005f301f60880441d7e20002421ba5800f60e46c4008413f33401680f447402ee827ac8004608030950580bc80060805585007020801e12b5bc0098080fbc3000b2c810c0803cd1000b3480563ad6900022,
  0x814d73000e58801809de4800b008013bb001718806a08002d70b7084803e0825991000098800a19be1c0038a55074000a5739c0000e01d50c01fc0802a83008e44802a8f6988014608009e30212e481382851f4005408017090ac58c806a0800ec33926a080501eba4004741bed38002a01fea40012842060001621657c00d802bc4400420800647024d80801206d5cc00129a0038008c0800191028be0800a0800f43011a6c80020806d39000298806408012d1000fc08020236500028e08dfd6900001c804608007cf02ea2880060827427000864800808002e703e804804c0802bfd035ba4807e08314db00067880b408000d3013d4080562d9574001c081a3bd001d9480e0126814002877b9a4004e08054c50022b0801e080051701188c8036042498000e027b8400641efe64004a120e9001840e7f180072080046900669c8012,
  0x812c1d001cf8808c20ad40008e08098e300056480260829bdb000268866c0800d13018a008174c16dc800ba77cfa40028047ff400621c91f00016080c01900021c8012633cc0003c081352f0003d88006307c740030037f2c000c02b404006e09e82f7000008804608005d10394bc80326da378003608178f1000994804619338000860800af10883648028099d02100000c813408001b701304c819810665400040831589000174804459e0ac00460800b9b01ec30802008001c900f970801c0801f0d00a8488078083044f00016880021000095248e0480e206744000aa08004ff037c54854c0808ef7000d54801c079314000c080023321c3248006080033db25b88805a0801cc90007bc800e080078b10c5f8800408004451486e0807213116c0116c9c2f00054027fe8004008033cb0027a8803c08044fb01593080381beb00004c2bf5480012080014b0152948006,
  0x1550c400f60803b11010e008080080035f00ef008114701d5802ac0801ff30fe680820808064f70007b0800e0248a400580801e0b029b44804e8b663800180806f650019388048080052901723880d8128b0800c2080289700956c8018032c24029a0256d0002e717474002c08082c700ad2c80249a847c0022036a50001e08099e5008e14804a08006fb1bf7a080281c4070000c0818ce30016f8806801c0d800604c03d8012c674b7001ea0800c9500765c800e0800f5b001a208078132b9000400bb5f000360627e40012021a20002008007791238e0800c045c08001035077800f00800de5011aa880840800059080006707d10100780802f0b04fe9080de1d841c013a08002411bc2608018026d10000a08041bd02e05c806036b0c40060c8202c001e08001d301d0a0802c081cf8d00158880600ad518009008037f30166a88028,
  0x29cc4000244a1318000e080142f0ce86c8040680a3c006c080621d000a8c80320801127129760800a080017f00d05c806c08f31c01a00801ecb00284c802e080044f00d458803006fd68033e08004fd1a477c80160800f670013b0800c55c518004e080050301971c80500b426c00280607d40002204508000c0802eb1092510801c0809f430005e8805a08164ed002f6480740800fbb1794948040080059524e55c80620800c910449a8812c08008230e6aa080a86070100070025e9001ca044914004c08003cb016a4c84740800821022194804249afe80002080748d00737c800a0802383002880802008009fd07c840802e0805f3b007a94808c0803af300076c800c09baac00244d93bc00fc080a553001c848070080002908002332dc475000696cd0800ea0802b7b000a2c80f89677ec000a043710000e046ed4000608001cf020fa88076bc78f4008c08021490009a4804c,
  0x2ed1000014022768001e08ff8b7000014802a0805ad300275880760800043075774808c0801993003494813e080115f0013e88018147178003c08002931182a0803408012cd0919988072082beef0000cc835608000656ac28881b002ea7800100802ed3001f6880480801f97001848803c0809a0003e080bce100083c81961d2c9800840802573002bb0803808046f9013180801818661000c41bc168002a900ccc0032080016100aeb0800c0e6a9801323a8f14006408b02a900002480a208047830214f8803208001070735148058079764032008002bd00b4d480ae01abd801c20b4c1400460d1e3800060801f4b0324cc801a08015910036c88010080759d0002588072085d8f500005480361490580144080006706d59080b603dc6c00ea048e50006a0bbf74001a08033c1000fc880520801ec102dc0c800210bfe00004180f1800ec0804f870031c08040,
  0x18c6fc0060bae27400600c03cc00cc30f81c005a0800905abfba0805408001391da918805a080017f03f6fc8008080059f01fbbc8004b9f754006e09c4e0f00001080780800c6d0d816084c80c87b000a081a3b0000e0d2be40064083048700006c806208000c102b59880120468f4026e019ed8001e08053f3000a14800cc2640c0002080642100bb108060087259300005080180525e0002208cae8500002480b608000ef0131f080460801091091adc80b608044f9001178803a0802221007314801208002830e166080b601b814002202ea100170081b4f100017082e6086769d00002482ac0807e010009b4805c08005cfadac148022080038f89115080180800509b76c0080380801e01150af080060804de1001d24802808849fb0000b480a4cb79bc001c0803ebf0399b480b616ef08005ec54e1c01c80819e7d0002c4801821c0840020d45bac002a082e417000608801c,
  0x801583000c2880480308180022080df870001d4801a0800a21012ca081480a617004da350a840014080297500341c805a08000c7080013701ae01002a080194910fbac801c080165500191480124673100018080038b22d16080200810ed90000e080300804831006e8080060bca10f00000480ca0800e092446e0825208008830d05cc804e085266700006080320800eb90bf6cc8016041f1000380560e0003608056ad0023a4805a080090703b980801811d6b0002e0803ca7018b7c80180827c65000a7481be236a5800423e312c003a08004250060f0801a9e5f3c0054080017508003b301306500600cca6c00903613cc0118316464019408001f7c693a4831e02bc0000129e79f4001008004cd01ce3c803608000fb224d30800c081802b0002588078080267b00c468808408003ad0051c0805c6b95e800ea03a1fc0034080080f00828c8032224e580030027d78001608000b3080017b09f0250138,
  0x2dea0000266488ec000a156420003e450d24002ea1cef8004a5140cc00120800d8b004e50800c330db8007c184500007e08025cd02c0348024080026b08002f9008dcd00260802e97000d9080220800cf705bb3c8012080003d04a538800e026344000a080075521e928805a08005cb0800647002d5500140820d11000b2480428be4a80090904d08009a01c3440042080022d02b260801ebc72dc0060080038b0111fc800c0801e4900228c802401d3c400600806f83002de4813e080082700b08882882df52801e808078530009b880702c0e9800120801bf700816c8020082973d0002448076a2da88002a08003370094d481a605dd780006029bfc0088043cd4009208000ad03b308802802479800022983fc00123cc260001e08008510077ec80340800e8f02933482189e54d400960a37600028da5dd0000605c3c4000e,
  0x8000a3080073701b8ad004a1b9b1800600801d230cd6d8806c0803161021d70800603121c00220800dbd08e4a080301d6640004e087da4d00017480b0a021e40006404ae8003c103c40002209b251b00000c806210a0c8001c337200004a03e0540004080153d017904802c080041b01b8fc80660845bcb000040806a203dfc002608092f3011d20843001af40023008025430d39a081a2080f0e3000264802c9ddb8400160e1fd800060800373136794806c08008e15f0acc80b62f78a800b819a0e800180810f5b00436880600803c17057b288014080327500d94080360801f5100c3ac8042985d3000426457e40022080076101b228800e087b5ef00018480463632a000e60c0cf79000004800a080015d00f180802a080049300fe4c80180803923029d3c80146f50d40012080036d00fdd08058100000d08000676978014134082136b0011c8878024861800245510f00028,
  0x2189c0012091e10008e08282e50000cc801e6b2668000828aac800123046540004080392f00261c8030080002f0f2094820065771c024408000b508001510c6295011616a2d801420ecf9400c6d72b48002a08077b900026480240805a1101f59c805c180000b2b8694809a886c500210086f70003c080043f003a6880de6b4a8c0014bdca940006080024112225880040d3f80002c0a78b8000ca860b0000c0800511005f18802ec2556c0036085299100015080380851c910001c080520241bc003e0802755001be0804e080083f0116d480720327a0001203601400d04b576c008c080016109a114801e11d1b8010824bf9807de08015250043ec80142e0894002e26b2d8000608056710042cc802a08011d1002a18800c15594000140815e390000e880280800cb33dc7b8802604af140058080289705add48018,
  0x8010252011c8802008020ed00c1d8807c080089fdccec0824008018130158408042080029310c944800202dc98002e080a3210011ac803808006415b9de4800614a82000903b0e40000604af24004e206348000419503000247fd778001409486cd0000208130080004708000b5034d4100440803b1b0010b8801e16815400ea081efdf0000e880040800cf1018720801e0d69a4004201ae2000540801ec50b49a8802470fbf0002608017bf0023ec80b42baf4401d208007790053b8802c4c09c0015008002e30057e080460832ca500009c85100809fc700174c801a080125f1a05408082080514900729c80200802d9d004f34802a7c4ba800061d720c0004185874001208010bb0024f08008050aa0007c4352b800240800151305ca0800c0803a5100a788803208e06b700007c802e080011b03e74880f00971ae10000188002b55a0400a208001e7028f60803a366474005c,
  0x4b66c00127b72a80048080069dc4891881c808010fd06acc88020080d56500101880780801d1b000c58801ca828e0005408005e7014b08800608002cf023b74802a080e525001338800e46393c00180801d5301298c800c1dd1ac001208000e329a490800408023bf02e8a8804808015cd002fb8803208005c9067d8480060801e4f00ff28804e080637d00032c804635cd60014c029f180408089438004202e7b4001e080234500087880100d72c800ce91751c008207c998011c64bd4000ea080741b0005ec8004109bfc00661b0588005a0803145033864800608002ef753bb88066021a8c001a52e598001820ab18004c080013900d59080aa16c5ac019c04ead4001402ceac0018080024100d24c80760801f0f06474081160800d8b055d0c82c8080cf55000594806001a13c00b4080004308001df1125e5002a0842e7100007880320a7a1c0016,
  0x8001750a0e00802a080340104491c804e0f39f0000e0802e9d001604800608017ff024d2880281879f801dc111860012a1da1bc010a08100730000f88028085248700004880ae1be2a402060800bdd009c40839c08040db0008788082082bbdf0008dc801e08004a90148f8802c01ea3000280803ec30004e0801a080013304d39c80580800985172e548060080033b02acb480020801cc919ff2880220809bf900018c8024296094000202439800b20295a40018080a907003ccc800839935c004601bf180024080063d040e308014509db800340811d3b0001e080a8080010f0270f08074ae525800120df7fc002e03f1f8002c05bbb0001208a4e4002a0800e1d0026a88012092a72100001480d209899005207045b0020008012410f88708004080096b02ce0880d24a523c0002054a6000a8080591b00b2308004269ef8000603105c0018,
  0x80003d518a248026086a6270000588016081260d00120c8026d2e1800006080005906d10c806008003d712082c812a08334bd000360813a252dac001c02e5cc004e01fc680014044350002e3cc804003009faae300000c802a0809f530019e08050024940004e0800c0b0259b480421fbca0003403bf880002143f8c00d00802149000924808a18f00000e635a6bc00ca3c366000f208361ed0000bc83ea075bd800d80828d510000c8826408005513c9af0806001f9d00010086915b000090800607b4bc00a2080937300084080080805a170007d0800a97fc5c002019c984007608000c708001cf0b7751000c435fd80012080011b00ea9c802c0a9d8400d608007c9db84308024084a6450000a880ae0803139001a348036080018d08002590369610014080398b0067b880480d57e80058080201b016518801e083ba7300006c8042080151f004788800c080003d0436208030,
  0x80061f0093c4815c0e2edc00582e1b2c0078084e3c100009c807408043c7046a9c8046080009d08003050309010014042848000a03fe4c007e080f6790019c8804808428c50002e8801a2f4fac001e03e18800481bb9a8003c08000c10a8ac0808203672c006656ca900044391a9800823fe81407f808000979c9a14800803bbac00060ff308002409001000180808cad003c208030aba780000c0801e710a75e880946128400002080438d00f284802808068090011dc80080578ec0030893e24001608002690299d0800c0b4b88004a03b62400ca08013f9029c70803c08038c5000618803c08010c10027608018080ba25000210805a0809715001d94808a0800101094c3880060804b43000864803e1cc82000720803bd701a09c8046687b70009eb2ecdc00b208017a5019050803008d3bb900003080e00801f7501e070837608038e100504c82a0,
  0x801c4b0fc580803c08002ef119a68807c080332b02cdf08068080055703ba4080400811539002f408038080002f0bb550800a02f5ec002091049c0022089b52100001880da096dcc000c080013702927c80820800959d47ac881e00356b804be08027c1003e2480523406980012080065b0811a4805a0801c8d018ff08002088e8c0048080007104b41c803ca9e52400760803ed70052f880a4080844f005db080e4023858005828e67800bc08016c300130080700804327023fa0806608008f9a5908480300802c770043bc806e03ed2800900806a910005188022054fe400321fbd9000600a1838900001080e2080086900abcc80020805cbd00c478860408023290045c080b41be9b800140801d7d00137080300800b515f52d0801c6052f8006e080b8390002148004085acd900015c806e0a92e8002a939a3c000a08013c30715b0804a080a4ef006584809a0802e7f00a0388012080b28b000294805c,
  0x2ac4800082ef79802dc61d2c003520806b2300039c801e08019490419a080205138e000040800ae50b2788801408002c5019250805208021c7004344829c100ebc005e08021e5032ec8803e08012b306e25480a81a125c00168dee20000801b19000960802681095b0c801c2f6bec00660800025d38c60800ccdd538007e0800b6505948480860800493023600804643f254008617a428019c08001c10cdf50829625fb74000a0801d75021ab080240800425011838801403bc8000460b8a34001a8a33400166080009d08007bb01eedd045648670800440801fbb0373c0803a05d18c002a0696180008466a48005e080008936051c8024082ac25000054801a080a535004a90802408001fd8cc5a8807c130c50001a080db91001ff4803608077e1001570805808004d508005b30082e100aa080f5fb0000ec8102080f01f001888812a080156523b224807424c9ac0006,
  0x36564000c24b81400020804ec1000628809401e4b0000e118394003c9d9b2c00ae080065b591200800c084142300011880900800af3a2222880180800b1500aa68803c021c20002a0803f6501a1948270026adc00400800b8d0bd21c815e0d7e70014252308c04920815bdb000348800e080429d0404e4800a243a680006084f5430000b4800c080003d08000470b43e5006008040db000534807408546ad00007c803608041cb000b60801e080099b03bd4c80100aaebc009241c9e0001608856f30000e482040800b8900192c81289061fc0024080026b10fb44800c08004c157ccbc801e0862861000100800c1286d80012084bbc003c3531a4005247008803ba0805381001b0c800e6df82800240801a350050b0803c080028d135fe88034080a2b3000c30800251ba0400300800bf50018c480540f67e4006a080031d02cb508018080075104a760805008030fb0007c0801c,
  0x288c14001e06b7100036049754001008000595737bc80480801a2f04aff4803883c554000408001a508002e305e6a50008147b84001608054f7000360803008000bf4a7540810801f8f000c6080366101275c809e0fab6800164d1bdc007811a0cc0098080010f390214806a0235c8000e080474b00c04c8006080011b0210208018081d49b0003d08058083c82d0000c0804e0827940002080c7ff000560802409ea5ad0000088060080958f0033f8800a5079fc00140801d1b00815c80be08000e508001b7018c61008c09bae800d001b168030257e3d4000c081aac0024096c739000014803a1bd4d0005a0ba72c00de0802eb1004920830c98fc8801b608009fd001e9c8050117f3400d21106a80016080026507e6e4806c080044923ed4c801807cb6c00082e7944009694d018000402c220000e20441c000a080044f010710801e,
  0x7aa2ec003c081929d001f7c800c0506240034081a0e1000fe4800e080004908001b13db981005408002cf0800779009699003008062ad00a6b8803c08001f7012200805a080010104eb24806602228000a608000d308002f501f5b5012c08019a300a9bc81e075e58c00480410dc000c080118108895c805c0e159c00cc08007c300fc7480060800c5f13917884500b90f8019608005950077f480781b4b54000608009f536f150803208009e3010964804801c244001e080018534a5a08030081ea450001408016080028d0738548012080027700a9b0800208005f32a483480ba14ef58000608043cf0006ec801008a54490000b480144239d40040080031d269c34804e05cb0800c803465802740802e330089d081980828def0004e0846408005d5025d1880063c362c00f608010a30035e0801c029aa80006080052700327c800e3bdf40002808000c706afb080020cf8cc00403b56ec001808013f93045fc8008,
  0x800cb90085a0801608004a300a10480680800dd308137480060863329000028803408411bb0003f0801e03b604004808020e300e454803808000430b4334807608cb95f00001880c838c2e8000c080002508006230bbc610040140ca002a8080011907261080b213ee34025a080141b06a8c8800a0804a8901a6c480e408009ef07d0f48032164de801a20800371312504800c1dfa8401ec080009502082c80120889e00008080010d3b281080a008000c708002ab039b710008115600006008006d9142ac080120a636400280354cc001401c8ac004208007eb0552a0800a39ba3c0032080c07f000a88840c89bb30000808070870003808006080080f0a927480520802501003ed080b40801aab059da881b201fb74002e080078b05a16880540802405002100801808119e10009908098b5c8e0004805d550004e0800301038a7c8076081ed7300172880020801357010144802a0804dd70006b080280245a00026,
  0x8010bb00875480927fa408007201b14c00c40800a61684114803608001f318714080cc08002f50339d880300800bdd001ab8813445b8a003ae35ac6400161790e8003808022311134f88036080227300d3e4803a080049d003138805a080014b08005a701a7fd00a42eea0c001809253cf00003481ba12112800320806df7002b34808208001a508001cf07e90100180235b0004202bd040026080011505c20080cc02373800703305580036cc01d400b0080e2c9005d64807631fd70003202bfdc00520809fdf006558802608000f1765cec80d2058558008e08011e703c87c81460803b7100041083601093f000dc0833c0b000108805a0800c0b22d55c8018080082700e7fc80380f5ad4001c0800277006fe4805008276fb000af4815a0843e0d0000d88032080a475003c44800c05206c00820800cb300cdc881400802d9d00d77880540be0300076080c0f10002dc8012084e7bd0001e08080,
  0x80075703576880100800eef006e88802a46bdec002a080076d0a3500803e08016692d644c802408626030001f480366715f000045a02e8000c080dc510002d0802a0c5e5c001e080048b0e7d20810a022c9c00d808012bf000f4c80a008000df08003a1017a9d00800a0484002e720fc0000c03a18800080d227800660800251307fb4805201c338008008000650fc2d8800c7cc190004c080597b000468806e080023b019cf4802a07abe800ee08001c900e88c80f0080364f03bae48188080044f0503fc800a080015b035868800c122610015608001f30b238c81aa74cf7001520802c7700296c8060080dd9b001e7c8054032d44001008000fb01b4ec80380801e4d0009ec80280385a400140865a4d00015480701067dc01220bd89800820808893003474823c037484006cda90840030080037308003f1004a9d0046024e28000c1aa3c000120804bb502916c8030,
  0x8001cd00e618864e1f33ac00368c4130002a4d900c001c0830d970000fc807408024cb000acc801e20df2000160801d4b006414802c08095b900034c802e0800043080021d04bb41000c08000b304492880920734bc005e08e1f2f00001880140800869025520801c080097106c5e8802c05d0d00010480030011c029c08003004f2980024080417b000b30801608000a301f11c801863f804002416f7c400ea7de3c80018094f08f00001882dc080832d00069081bc0801021002b0883061e7f1400aa289dc800420804cf100232c800608000e9012278802a080195b0455a4815a0381c0000c08009e312a818800248784c000c1022cc005a03d0d800640800c83061230805008018f5002db0802e08000bf06d6148068082e7690000d4803c02c4bc003a0809e2d000228800833c868001c080071302b1d0802c50e31803ca99efac024c0805675009a7481e2,
  0x48f684002a058a28002005a748001c0db78000063b1f9c0048081c4db0000b4805c0800a7f00c14c81924577780256081d66b0009e480c8080025700638c8016024a2000089f7670000c08146870001e88004080005908000c10d86f1001a080046301027c80421fbd780084681df0000c080038f00af588010065478006c08021c70222608066762924002a475f80006c08005ab0084a8808a46d13c01b008014bd001fa48102084db03000270825a0e700401c6080a3001ee31843c0060080177b0022848012080a03f00d0d080483284e000d8227f90005e08052db0004148038216e84002802dc6c000210381000060c7f71f00000480040800d2d005874810a01ac38001608010a512d3ec804a0803fad009bf8801c0806ff5000930803008010c904d0d0800c35aac8006c0801d7d076200805a643df4013803a8e40002,
  0xd9a3001081e4dc00148088a73900009085288af060000608002b30c8454800c0802e070125ac80360b47b0000608011a70083f4803204b6e0003025b1000070080023b2c6460808a0801c73003c9c800e164530002e0800cb921be44804a080015107280080c00800119047980803c183268004e080058100c794800c01ac4400540800fa10010b48064655704005c6f1ae400a208025810096f882dc5da4b00094080092f001f0883261277b402a02f8d0c00281fdcf40012080130d000dc8803808091f10002d88010080017b889398808614d5cc004c0800df3031074800c01e00c00300800ceb002db4801208013070b90b880180f8718002a080183502517c80128b04100020080cdc1000cb08028080033b036f008038080041b080049d003c51006608008f5007cfc801608bc491000018810a080033d0169f480ea080035f005e3083302949b000400285900042,
  0xbb290003c08000f108003d103ade9000e08917c008221ea7800b008020630091e881bc088cadd000100811463f398011e080046900ab54808a080063d002bc880d8046c3801dc06bc60017408010c900f518800a200e7400060800be108d948806e085cddf0000a4800a0800b9901b948802408001e7026e20801e08038710066248036169cc800202596a8001e1b5bac00041a558400120800a130074d0801e08044c900177c801a08000bf17a620800a0800c0b0b3a3c800e0801db3006d908006085ab4017808009770108cc81220979c7d000010827608032f9000b6c816208011c334790080d6024b7c01b8080cfcd0049c4805a090effd0000108016080f96100144c80740a297c009a100e18007e08030b9087dd48030080005303c36c805a0800e5d008ce8802cc1088000100801a0300eca080387b66b000040639780032080d16900016c800608002a501505880880fc648008c,
  0x1bd74001e5cba5800a20801b050184d483f632ce08057e1017ec0052080394100be6880140817c630000b0800a080143300c20480200800ae51051ac8012042418002e086301900006c800e082a5bd000d008084080068535f7b8800408009e31b57f080600812cf70002108008030b20000c54faa800180d15280034080007f5e5150800808006490088a08018080122b01b77080700803067031410801a080103d05099c804820338c006608000c5019f40800402a1f80014b91f1000060800e17185fcc8082278880016205b1640248457afc020408cb9dd00001c834e05d0b8005e08004a300e6c4801a08009a9b3880880100817fcb000528803208072cd0002e4811806b79c00da0a4379d000010800c88cd1800520ea774001408009853a07cc80300801b25009d6c804608016cf0d7fa0808408004b10068e880060f737400180a3212d00000c80de08030370044a08078,
  0x8004a9003940807c05413802360801cb7008a4c81440806da500664c819c0849b110000cc80aa0a74f800d60800bcb12990c8048bff0040020080137b10ee14801c0806f6500021c802c0842d4003a0800773019f988074701d2000540aa3f29000008803c14b4c000ac1dd1380006080066501b4a480800879ecb00019480521ddcd8008408003df005f10801e08043250020ac81a4adbe2400082a054400a2293be802b2088741300002c808e173d18000618000111318d48050080b4e3002d64803a11d768006608002ef080037100e22d00f294800800ba64f144000c08000f108002cf01183d00720801aab001e688036028c2400100800d8712fdd4801a080069d027cb8806408015c1006270803c0800c890053e8800cce8200006c08005e700b5688008058b68007e08006d9285cf4802e4f68c0002626146c000408380fb00008480120800dbd0fc738800c9becb00006,
  0x16dc70002028825002e612ce1c0684611994005c080080506ebfc801e02ea38001c089c100012afaafc005408010250101348006082feb50009788024228e100018023e200002083392f000424800c0c9823b000004806c061f940030080055d014af4800c0813c7500292c80185a819400b408005cfc5159c802e0801279001a4080364c7f1c00441dd5240016326760031a19100c001e0ff13000400800ed100fc90807e0801855007764804a08381890000e08066068e1c015c0808ec70006bc8012019e38004684d26c00141b36040094080c149007af48192080085901d268806e265a0c0184b7efac00c0021cb4006608026c908a9d8803e85a86400720800bdd0166b8806403f3600032096c80100001c803c08057010019fc801608011c307ae688012080448f002574804a08101270007608030867e000120,
  0x17dd440018080732b00413480842a321c00020800e9b00a040800c2033c8004e0858b070000ac802a0959180036080e58b00010c800408002a58736e4800c0800edb04fc5c81040b66a4015a39a53000120e709c000e03aa30000c083059f0003c8804008000c7049fc880023a64d400120800cf10b77d080dc080c88f0053588036dc2e1c001e08002cf080033701b5110020080826f000670801e080629b00111484c825ed3c00280800f5300b49c805c0802a6d01834481e4080181d01dab4802c747e8400040830125000354805a03d56000920d06e4006a1216080054080004709120080660800191036dbc8050157bc400720804879000590801c107838008c08cd957000020808408042c50138c8806c71848000307b53e00004080010d08001fd0d60c9009608020a1001b8480180825e1f000a5c8074080159b002944805a16ea600012080243d01657c8094080215904f2cc8012,
  0x41b5fc000c080a5fb001a6480084af62400280e42ac004805615400240800053179db480020745a801de0800c83004704800c033ce400200dfcfc00240802ce30027ec8084080bd410018ac81f6080b21f0073f880420ad64c000c0800c9d013dac801402aa4c000a0801159010290801405b768000c0836e030007f08112082966f000324802c3fa774007008006231c548c801a020e4004c8080319f0030d0801c08089630006d880c008053470015a8806c08003f100c2a0806c080004f04a448801201ee94009271fb00004008026d50019808002090a62f000014801e14e24000540800d2b082ef880283319f8018e080de4f001d5c80640805e9f00e1fc8008a10284002a08007bbcce300808408002657f8238804603d52400a8033774002408012d1006c9c805408000c108000e932badd401e08018b3046530822204f88403ec0888a8300013c809c0804c990040348010,
  0x8003fbd4db1080145985e8002e08003fd003a2c8006080035b0130e0803871e21000ac14bbd8003208003f1125bf480120bfef0006c080908b0045c8835203a34401b235add00010522ff000140800c95022f48804c08075d90025b0802607ab9400120803cb50006e08034082a45d0008b88024080002b080004f06efd10150080003d07c9b080f0081b29f0015f08122088c3c002e08036cd001590801e18a59c001408013ff00a6f48064c630cc000804daec00d8081061f0001c4815c08061c70018dc80be918450003e084cf4007201c870007808013d9001c608118059c70002a08000df01cd7c8054084b88f00009c80063867d8002c080078d5475b08088274d40009e26b1fc007e63e9c8005e01a814016405c03c022c09621c00e00822c4300037c805801f4f401040d504400fc08008e1002174801808cc3c0040,
  0x98401800180d9728005a02f16c0032089155b00008080400800a7f085e0080020254cc0004080016703770480600239c4015208070f900a1b08276650aac00060831e590000f880720800dd3081cec800c0800745a413ac803c0f7c9c01261c0d9802f40800029bda6f08058080211302e5c08098022d30001601b9b4001208000470eb8c0800c08003730d0ba880500ba188004c01b6f00036080024bb664848012a132e0007208012af06456c805039d7cc00a6d2d89001f429d308003008539d1000088800c084bfef000230801c08aac8003c08013c30c0c00803e0809c9d00148c80222127c000ba080052701377c803c08070510003fc801e0809b17001ab8804a08558e500005c8004082215900042c8066080097707daf0802a236d8401d40807cf70008ac80fe15a1180094080195b152790808c05a1a800060b8d0130000048028080170f00d35c8036,
  0x8002cf05cfe4805a040510008a080107900149c802a080017f733778800a704f0400120922017000030801e081624f00240c803e0803f0b006ba88148080032b3a4ad883680800c0701ed48806c0bbf40002e3b57dc000672fb28000e0803feb0071cc802208962ef000048800e6a66e400100885d1b000054802c085e3f7000034802e080f35b0003d8800608000c7015d2c8164471bfc0078086b83f0000648004098034004a08005db067808804c0222300116a5382400343f7aac01f20802e1902509880060263ac000e040a30005a1c10fc00600c7f0400220804937017298801e02028c04da080052f02977880180809d6100022880960801b47027dec800e01cf30002a7e010400180806a690004ac8048082bc750000dc80280800af365c99481204c071c014c0477d4003608276ad000d28801e0803aa901b34480364feb00007e088187500002c811e,
  0x194db80172081460300228c80148c83fc0228728c7400042db49c005a34fc5000146d9be8000608008e9001d2480dc080156501361480b408003fb003e9480360800b2922ca108090844a7001c408026ad03f77880644273e001388f38500014179908000c08017e10083b0802e0800bdd010a04803609ef2b9000018819e080d7b100023480d208005c904a4d8802c25da70002a4166ec001208017e900396880601ad2c800d87bbdc800c4694b00006c080074f1607e88162080114700c21c805c08017b9015364805401ed9c000601e838005e055ee40020264d3c01745065dc01d2b796f000ae0902bef000024802a0818e63000840800608029e3046f14802a036360000c080010d17d7c8809e081be69000394805a08003b3283018825007f068017c080690b0004c0804e6f1acc004c0e8254005408047cb00627c8170,
  0x42d2400700800239031674803e64dd38012c051e80022223cabc0046060bd002c00b64b000e445725800281f5f48002408000a7073a7080020800259018c7c802208ef8b500001880b464a6a0000608036b903c744801e080018d07eb58804e080032901a04c80de080002908004ff05b68140180800e2f0067b0801404af7800ea0827f31000a24800402e044025808065ff000f54800802f92c000c16a50400120800fa10025308264276c28021408003b900fde0805008024dd00b6c0800a080a0990001bc802457eacc0102080fceb00012080480800e1d01f1d0803e0800ec303b71c80100800a21075d44800c0801cf30007bc802a0807bfd000fd880780a2318002a08000bf117444801a08024170842b0810608018c10ea1ec811a08006cd062310808020117000d00ea33000620800d791028748018080108701143480ba08004c11d68b882200801b4f003a38802408017a5019080808c,
  0x838bec013e080954b001bd080d2080038ba83784800a19eb28003e2491e400060800161120cb0800a08013eb17616c800e039d4000520800b5d003dd48122085e6f90002688036296dbc02e6b306a0022808049e70007b0816e02f2d400140805213000cd4802e08067190008108060082525300069080126fefc4001405374c001803ecb4000652e208002e08014a102070c800e32759000180815dbd002500804808019cf0049f0800a633ccc00060801ae3001950800208000ef041f54803a08001fd08002a501f6f90054246db000440753680276174574035e082963b000300803812c050001208281f500023c808808000ef36b25c80d2226c6800b0080610900e76880c014da58029a158cd400049ac0d4000608017b9035550800c0886f8004808004cf005bc880080811fab000e3880220b7ce400360ef7780024028fe00056,
  0x28eed000180622e00032080049d0b25ec80826b6a78001e08000ef04b1148074080248500091c805471efdc002e117a5000b64e0124005a032d700084028178002a01b3bc00361ec7a8002e0800089091bfc809208a6a23000028859408001b7080045d00f081005409d295100000880240803e230026f08064a03608001e02b92c002402694c02400809041000834804a0801b55026a50804c94450800200809167007ce8807e08046df007054800a08003fb072228809c08058d3003bd08012080618700f0fc8008080052f00364c80120800e1d0028e8800a080015d00f8f4800e08372800480801a21007ca88010080955f000348802c082c6ab000080803a15927c0336bb73a001f82b5e7001860a17a8300000c802401c884002408003290591b4803e031af8006c08002bd087dc0802a052714002401f72c00242b789c005a085d2db000058813e,
  0x804c8d006d1480480e6424000294e90800820800779002394813e0854a2b000078801408011ab003b60801c0922e87000018805408005cf08988080200800f47009040804e083ed5b00007480300684d40066149e2800be161b2c021208006850b40f8819009260df000018820a08002f90059f4808c0a75f4000408003ad04ff5c812204dcc0005e08021dd14fae4800808003a90ebab4803c087fb170000dc80280800ae757b64c80360801faf0d1ac0801a0800089240c3480b40da53400a207e3e000340803607000888814010a678001e06446c001808829fd0000bc8016080003d0709e080bc080c133000568802a1b12140076ccb6e801e60801003030fcc836c08002bd025e5480a27b5040001208078a1010af4805a93e29800e60805261006004802a032518000a08172b700258c801a02d70000240804a5d00522880882bdfb8002608107f9000224801e0264e00028,
  0x84b6d70001088002082afd900008c8106080285d005fe8802a0801af3010aac80308bdc1c000c0800c0701a4fc80f80803c1700377c8042070a98004c080c9eb00189081ac08036b901424880d20bc9a4050208077ef00237081280e1a00004031b180000e0800aa901f4bc804208000e52b7ce08024229c78000a08002a508002d700783d00020801f7b003680802a0800dfd02b34c80221d473800c0080009d08000b5065839004808416ed000558801208008ef36996c801235b4100038080283d0014e08088200000508000a332157100120805975000cb480428e66f800c20800175009b84c0e80800e35005ab481d0cdcbdc004c080008912e904800e05eb40001c08318eb000378803808148f30005a880ba08000c1080014b03527d057c083cf0700016c80063c826000600fb720000a22b3fc005008ba9c00160800b3f02cd008024027f18002409e4900060081fae30002d0800c082464d000b58806090b5f8001e,
  0x3845ac0006dacec800323a084c000a080215f0690c080326c3f1c006c082dc19000134801205df200016080d715000264808073e13c03ac99870c00a80801343001314856aa162f8006c08001af0094e0801e08000a708008db01e205001401a6cc0052080116f045f18803021f8580002082d74002408069d300116c804e01b6d000101b26d0003808095cf00208080040802bf30419b8803811ca88000c0d50d00078168b0000061dc60c00ca0800223006ea0800808221630001708022049c5c002008c2b7900001c80280800fb3013e2481d008030df0482e4835403ef6c04500806ff700081481680802659001364804c177fb4000c0826f410004148048080010d0800469031dc500362c02980018083032f0001988014083dac300004080066547f4001808023c90a26a480100799d4000ea99708003a0c626400300801b2f05ecbc801e,
  0x36330009e081a70d000f3485c208268d30009f0802608259c900008c80d0080120d0573fc801a143db0005a0c64a0d0000048054080030501d42c820a080560b008660801812d730002e0831ab90000b4800e1a52b8000a0801e89000e04801205328000b608838c700002c801c0800b4700411c8044084a44100017c801c080025f02d1bc80480801951000fb4806c09f575b00000c800c4f9d7c002608091510001f08010068610006e08025d90993ac80060938d33000028800c0801b05065b1080a60823c5700017480b6082484b000b6880400800761287c58803c12d080015e0809b6f000a7c80c408017b909dddc820a080577d001ae8821ea4b89402080442ec014a08b8be500004880745538e00018080059303e83080305777f00010085ce070001508054080004708000ef0683890026607a0c0064080015da229ac802008001b700862c802a0800dff0015a08010080445302a6c080d408fb47f0000588006081154f00259c8064,
  0xc80cb8009c08033c10013b0820608001e708e54c81780b324400120800aab0075f0802404c6c8003e098234100001481b0080083f001c1c802808004fd02fc6480923d07f8005a187b5c00180801609091c8480300801e2f024284804608041e70154c8814002ae18000408001b10128a0807e08003df0fc594801e08007db016698802c044fb0000a080026b37ddfc803cb9ddec041a050bb0001401a0f804aa0800f47003c7c8018080397d000f2c801001b3fc001418e6540016080065b00861080a201a9c4000c17573400180804ed1012b94802a08001010375f0800203319c003c0821905000184802a08e4a3f0000408030080181d0009e0800655ea7c000c039f94005408031610005e48108045e240004af92b4003e01b680007608021b503fbac804208000c70194d0811c028af8001c080021d64c9e080022b3574003a0863b45000078803c,
  0x58044005a101c70005408045d9004818801a0d745c0028080bc410012b4807e08001e7db0fd8806862f2b8001c0802b27009d20830c64783800de142d040012080448f0029e880320813363002b648066028d38002e0804289001b6c804e080094f008880801408267e5000c8880a289704c0030080134f0030c480280377f4001a080017501703080b4080314b0010d880600830cc1000208804e05e50400520e0e98027003ef8801624fc22400e00801039000ff4802a18a850003602a9bc0072080f937000d408136040ee400ec0448c4004204043801660f881400600987b9500000c8086be8ee0001c080283f0053e88078af78c800120377dc0002080229d00113080300268f00016080174101babc804415dc0c004621d1700066080007f08000972e926d007a06805000780801c9906fdc0804e06a874023e,
  0x81843f0007ac80340800337124aac800e08053ef01dae882442c7e10005ca07198000c08023e3041e4080300804ea10006e0807c112368000e5749c4000408031d5000504803c041bd4006601ae80008c0800089082be883d20e2f6c002e943968000c40ba5000721efbac003c0a692c00cc0848419000054816e02a780001a080010d17fbc48034080044900597c800898b264005a6a6c60003412253800b608001330706c481ae08000bf080016f1037110152cf07fc00be175770000202d7ac004c50742c0012080015101d670804a08033350033bc803a081970f000ac88158368ca802340804d330027d0814401bcc800e408000a7017a20803001d140005208018c7246c24802a08a6ea700001880a20802d6100b40c80360802be7006948802c080260f04e14080280800067037cb080262475d40172080222105f640817c0801e890255088022,
  0x950b24009a0e53c8003808da8c30000388028080230900286880561a5bac004c080012502e7ac80bc01baf40010080f0a300525c801a0a6838004e0802f09002efc800c0a8dcc003a4b6c00005cd1bf780004081397b0000c0805a083a8530001ec817608039e500a9a0811e08080d70004bc827c02934c00bc832c1c001665cfe80014080004f100007f0303e100480803e77000a3080280dcbc0002608f174004e1cc0b80036080033700a3e480c60805cd7016b20804610000170c042c80c202e1f001a2080008b0333b480a20800443020028806c0823b8d000bd0803c125bc8004e080ac15000294804a0340b8001238ea6c002808004a308dd44807e02cd78000c0b43c0007a084956d000194808a080a12f003458803a08184c900009c819a080094382f5b08018080175d0117a080660701b400880802911002094812c46b7d400aa0800a8501a9c880de,
  0x32b10000a080b8070093cc802403672c00120808dc5006150801812aec000d21ce1a400c608084830002d0829c25e6b801860801915010bf48004080018500a854808437c2cc00129d3ab8001423d83000b4086c0a9000038810c0809f230004b081c4b1fe9801920cc8109000004803a0807dcb000cf0802408008150f2a18802a0930e4002a0ed42000129315840032063128005ad65b8c005208008c3005e80803c03d848001a2dc1cc00e2080e6090034b08102115704002005f7a40006080110b004240805a08000a7046a3c803a08004e18168288006a424f4000823db140436ca3b90027808127bb000260802a0809f37002bc48004097c01d00000c803e080629f01c7c8805253ce4400480ddde401162c9e48015a080ae5900033c800c080191b1bed9c803e0a3be000420801db3017ce480460374700032,
  0x802861001608800803b7980016adc67c00261fcf30003697568c003a0804df90006908044080035b005f38802409fe00000601b5e4003608001b700a628803a43266c003e080e73d0001e88088080002509ba788002080efdb006b24801c0803d0300279c80960806fcd005fa0803cdd2548009614913c00362e5030001208009f70197dc80de0808b570001b08038080098f16954080160801087002b1480060804b85002e0880020801c2b00f6a4809a080075707d6d08036064f2c00660800fbb014208801801a02801400800b1505bd18806c08013eb001370837608058ab000cfc81a0269f54017a08078d900db508012080044516e284800a080052f0bac4880c803833800be080009d274944804803510c0050082dc4f000194802e08000e50145e080140800af304cac8802e0801525012564807e0803127024720804e0806e9f001b9c80aa080010f080055d031b71002a08006c50023148004028b240032,
  0x800dab0015e4802c080cd310002148034080008908000bf128e75000e0b543d3000008803c3691d00084bab558005408001910230808024080011508003e500ed59003005a8380042080829300023c80100800e954050248002080671f006410802407b328007e13dc8400060801c55002da080340800a6f1b63a8805c0800dc90bb840801ecd1cec00640800b8d0502a4828a08079cf002e78840608037070313d480ec080007106205c807808019450716ec80120800d2b002e70801e10da040016081f8ef000168805ab44f740084082288300042c801a08000df08002390d6029000c0800043085fc0810608a81c00380249740054080e56d002aec803c08025f70008a48034c2e9d4001208001998a09188002080baf1000484804001b5dc00725097f00078089bf890000c0819ad4f70400823663a800425ee114009208021f5010c608090080082100a7c08016080411104950c86660802519000888800c023730003c,
  0x1cf3e400460800209080024101434100b60800c25003cdc8030894164000cd9ee8c005408001a5080029303c37d00100864e5300003c8108081c08b00024c807e08001c900dbd8801e0800eed01c584805c08001010562dc80100818d09002304802a080008308000e3054f61019e3a775400da0202f0002808a3a29000060808c6c542803540800d2100a8a0805801e6f0001a08010e70133dc802e08032e9029be080fe0d7c8c00523b13c0005008008db076520804e0fce0c0022080013708003290261c100560804555026cec80280685a4002c203aec001e074570001608024dd00be2c80180800bfb00200480364efe8800300801de10a2be8806208023a7044044802202310000da86c6bc050208062ad010b7881982e65a8015608005c9017574817a08019ed060a6880720803a87003e04800e08008ad00b0f8801e8da424001808187ab000664802a5b3928002273f22400680eb9940010,
  0x54ea840008a93c04004c0801567000b4c8024080154101c5fc8008083d2c003608007517e9068801c67d5e001da1f2744003808045af05107c801608100ab000b7080420803607001584802408029210d5abc804a20aeb000180807705008a40801069402000860817d2b0001b4853a1cb560033c120008007001b198000e080153d000b9c805806cbf400200811bc30009bc80220211f800067ce9fc000808005ad003f14800a0800097018348803201a40400061029b8001608099490002948014094b9df0000148082793b000008d68a70007c08001391f01b8803001b64800320dbb3c0040096a6ab000024807806198c0134080292300667c80340425ac005408cf04001e69351001b213981c0028772ca40350080069d003fd482ec085ddc00380a19ec002e080690b000348800c01d700001a,
  0x800b230062b0804c5b0ae8003248d43c04840800c5f3fe514800608003e56a4a008012172c2c006e0aa90000543a8ed8004e01d86c005808095390033b48078dde3a4008405b554000e2fb6480046080111501be348042cfe838003c08002a1006db080660667a4001a08001397d6a50803c080a11b00032880040952e31000030804408001f300d1388072122d4400be080249b001c38803c0800a3d033f3080b00801d75004f10802833d1a0002c113b7801e408004cf0b2bc0801401f02800103c490800380800ffb272608807c08001af07f950816e0d69d400e60809e8f000398810e080467b00097481de0a13d000141c0918006a08042b50101ac804a0800ddb63530080401c6f80001e080064117852480aa088cd00088080134f000c6080501684c000c0082c1a700014082ca0804a7d002af4806408261fd0002dc814a0800c9d0071d08006,
  0x6e7c60000e0800ef9001864801c350634004808007130cbf1c802601ae300082084195d0003cc801e0809a7f0043b08008120520069008007c9005140800c1b228800760800fad005e74804a08005b30f67a880040801ca30883208168090bd0006660c78c008c090de4005a02fff800340800d79009810803002e950002a01e2f400020a521800040b2cb0003c027018004208056d500048c8018080489b0003cc806e32726800ca34ae2c008608010a518a9b880fa08063b3000aa4825e08003010250f8802006d50800340beef0000602f5bc005c6ad3d400280392dc0174080010108002f9036e1d02180800de75444bc800a02cf1000b60800371b9fd1c802a0806811001c30801e03b1c400420853eaf00005080cc0800a7b0086c8800608005e71c062480ac50a9e40006080040f00b68880180801697018318809601a904006e,
  0x180001126195480da6b18e0002867bab0011a44d8ac00b4080044f08cdcc8026080189b287b48801e0463fc0028080dd0f0004ec801e0801ab9000960804408000e302a6c880220802d890060b4801208006f70069f0802002da30003008046df00ccb0800c082a2d7000c68804847e228007e084321100049c804e0b6230006608018eb002b0c80180800d8d00fbe4833004a43400de080010f080025905f8b9009c0f18400036702d84001c080cb0500099c8002a18aa802f41001b00010080079f00c1b0805a080162500bc7c8072080136900295880b408b79b5000090802a0800cfb1bf15c802aa4011800bc08058c1000730801c08056ff0004f88078045b880036080259f041724804201f728004a080986f000e5c8016595248001808000c108000ef12b899003e084d7d70002e480dc2d47f4016892949c0002080862f0010a0807e0f57c400060ad8e390000088118080187d0027788024,
  0x762a8005003bdc80006080a40f0043dc805231d8c8008c0800dd30338b0812a0806d3f0083c480a23c8a48002c0805c29006200805e029664007401adf4002862ebcc0012082f1b50001988008080183b009448808408002bd14671080280800b47b0e680805008004c103b260806a081f75900051c808608012b5016000813203241c00220800623008748807444497001fe24255401ce0800e95005c08800404ca10015e0813cbb000e44818608005650c6c68803041a728002a096b240058080175d0b2c5c805a0800e7d016c5080380803229003080801e117e2c005e08002e7018e58801e08169fd00035480245eba2c00900806cf500c48c8006080019901cde880060812373001c4480720800089381ca882d0080556f0058688014b6c8a0007c080a4ad002ec880060812f35000cb4801a0362780018080465d00bc1880780807bef000d28807cc6963000fc0801c8d0ad32882e2,
  0xa6fb000920a7f54005803b034008a08000a705e4e880f00861fbd000078804e08001af094ddc800c020cc4000c0800be105bc8c80200a7dec002e080006b0800685027d8100260800355009d9c800a082775b00012080740895453000038804c080015b09cea080da080177b0014e480060808e79001e20803c09da98002407b02001740800d210049588028080017b0792788080080139f00138880784f427804680804d2700b948822234d534001c080284900063c803c8d6aec001a082a791000b008048190370001e08005bf26db6c8028babc4c004808021950006fc80320800df3006eb0803a040e0c0048080211300ef048008139714008e2f5a4000062c997c00240372fc000608010794853a0803008075bb006c0080140828aa7000058802493029001aa2972b4029208102370021a880600d8bb8001209867c023c01f29400240923ec008e,
  0xc35dbd00000480ae0808fe10004e880340803d4305a3c0802a25959c00261e86600066081a099001ebc803a798420006c0968b8002a0808281002f1c800c08093ef008cac80027a9eb8000602c98400220218e800300805b97001548808a11736c007a338d2000161dbfbc006e095398018601aaac0022c1eb28000c080004f1f7610803037bb7000b60801fd309e534818a0800d2d0041708266080149f00424c81ce077b780004080288100ba60808a0809d27001bb480ba08001259bd6488096080c4f70005ac80540800713036cb4808c03874c0064080032b01992c80061b71e8004a0c403c00160800e4b00aba8800e08000ad080018d020165004608005fb01e9f0806e140fa400400800f29006e34801408080cb00745c8124081b2170000fc80140806859008bfc8042b817080082080082939734481700803d210691c483ca080127332298080069fac5c0162,
  0x54f11803d60806ef9000b7c80c6080430f051690802c26fb18048404a6d0001408000e3080011502fdf9002408041ab001a60801e080061106bf5c80065fbfb800280800757009b288008128ca80016caadb40044056fd400100801369102e3480120b6dc000240814a4f0003d8801e080aa4700027c805a753dc8000c193c5000260268ac00700d20b4001402fef4003c0810015000bcc8052080010d05400082420746bc041803303c02a81871140082080122b48a57880180380580002080c8f900685480043f29dc001808009f5010a4c8062080096b00606880300802ccb081788802a080c953000244806c01fdcc00e238da0800320907f8d000034800a08006df00d8008006037e9c0036080160f001f98807419b8600034976de800b61dcfe400b2080975b0014b8801a080352d0004ac80d208006bb002270819e083e12900023c85e8,
  0x83dc990000488032cf0374001011fcdc0012ab9150002008a17a9000070806001d830004608554bd00003c801e080016706a068802c0800581194350804208004550037dc80940816121000e6480780d04c4001408062e9001294809a0a2048001a08005c900eddc80463eae8800a2080125f0641f482280d6d4c02547548ac00361ee1b0003402c7d800140b8dc00030083a8a7000260801608006cd13eaec802c7709bc0028080285100296480020800223086768800a08003d114eb3c806608019db01ea388168080018d0094c881ca08059ff0026fc82740f720c00060800097221490805601b79c002208000290732608026d5481c000c080326f00220c80540807f4b00eb848016bc93280054045a800008080058f00697080100816cdf0005108056080080504b2ec8036095978000c0832ee1000460801e08037c9008264800a0801b05053bb0802c4806380108,
  0x80003508280080328abc84005a576038001008005570127f880e00847adf00018880420800551042c74804802ddac00480b1eec026805eaf402b20b96d000920806409009e3c8196080011511bb60821657f144001a08003a902fa80801e0803e63052c4c8004042e4c008608000890388308042544bbc00128b6768001e09ee84007805b87c0006341f900004080020b008e98807e0803b030005348018058b6c000629ddb0009608010bb31f20c803897162c0060361eec004e09cac1d00000880ccc87880002a091844001c2ce884000c0801ec50bfde4801e08003f10167a080560800b650b0fa4823e01b5e800603e61d8032c08003290dc8e083fc08009258cbe68800c0800ec3003970801e080035f11a0ac80040eabc4001e08002b3101e50806e08021af006074802e01a868004e08000490405fc8012082dfad0007f88030,
  0xd43a34000608001fd0187b8804e40792c00241ba6c40072080244100bff08006081675d00083c8010525ef4006e754978000c080033b08389080060801433007f248072080184303b0808034080004708000e51b193901b8334408036c0800407009fb080543e0cf800060eb744001c080037101d94c8006151f380030083aae10002e8805c08000c708004250245c100cc08025970a3738806a07ad240038080010706a784803001fdd400220e0ac0000602eb3c0024080092b006864802408012cd01011c803007e9540020b47634001e04e6380186080260b001414818408003050bac6c82fa15c84002f60800d8b002a4c804008045d9036534805a08021d710caa08024080d6850005e880183083e8005c080031d0e345080102b7af0005a080b2ff0003fc804e02bb00009208003fd246eec801e0555e00054027398002a094ebc0004080f9770021b4804e,
  0x80024b1b8334800c0bb4340006080010712a8c08056080035500596c80900800a3d009fdc819e09d147f00000883cc0420a0006a6dfd940018080018500aa4c801208032150020e8800c1fd8200074080010109b398805808001990a9f6880b613027c001808045e300043c806a01dbc80012caa37c00840803a67008dcc800807d9440036080013d610a50802808013270022208060080017f07f1a0802a08000b5429a14801e0248100062019ea4004c026c1c00a808318470001bc812c080fd0d003ef48074053a8c0064095032f00000c801801a6f4005008016b5003cac8010089f5b3000024805c04fed401f61a8d8802f408000c508000df7424a10068080015b151a50802a0864ec0006080002b24fe5080be080038f0deef480a8090714007e081949900010881b6081556f000f6c801a081d8130014088066081761d0017d48046105f90001808013930018c0801e080c6cd0004448050,
  0x80101f3c06c4822e080014b1f0d6082be0803857018bcc803408000e362a5c4801e0800a810636c0809008012791c0aa0801808000d308007cd01a2b1006c0800d2b181fc880e40800eb7658770805409b928005a082d2e700035480262ff46800281f1b98006805a098001c01a1900024249be8004a324ea4001e0801c270275f880de08144670006bc80dc03be74001a09a6f000280aa640000e080393d001d2c8076080017b033dc88002080013700fc14804c36234c00300b415c003cbe4814006601b0a8015e208e4c03b80829c5f000774800603f9c0001e95b7340096122d7800480a057800e0827398004005d6a8001856c1480062080046316e61c80b40800061ce34d48018088c6330000c4804209a5380040793758006008001bb2423b88224080fe2f005dd080728dd3840016080025f00e460806e03b7440010,
  0x38cc4003c1166ac0054080033b01209c805c080181300ea4c803a085f0f9000108803e08033a3041104800a0800035080017f494d79003c080111522146080320815b4700058c801e0806b41002bc0802238922c0018aea53c0018059334006008001af08001cd10503d00b6080022303ccd08004080191b02cfe8807403e300025203115c000a0346c800548b1a60001839711000480e36a000960ae4bc001208451610005108026080d283006bbc83400807f8d00798c81340819cb10004c48270089846700001c8036a2e4100004083b3bd00022880120806fd700074480980802527002b24801e080cca7000178802801b8e8000c085ecd900003080080800829271100802408040a3003c5880160801fb504f254800c101e4400120800f5b2fdc3080800809133001390800a4c79dc0054080311904119c801208003d1019230803c08009ef0046c88030b90b3800aa06fdb400b8123f0c008c,
  0x80026978bb20801a08052ab000cf480240851ec00040811be1002c64802608016d3285590805a084a94b00004480ca08008a502f178838accc324006c046c8c0060080098530bba4806801fce400040806f6100240c801e0800373024ac8803e0800f4d004f348040691ecc0072cbafa800f8b35e980018080092b002228801208001e705434c802e1548d8007a021674001802cabc00060801615006dd8801e0b7b74000c0800c5b00a52c80127583200012080207d0b7424802481cb24003608006550d1cf8800c023d7000a808009499c2c6080c00c54e000e408052090066c880f605d634037e02bf9000420813483003adc8078080031d05e70c8004a696440066080568d0009d8805476c2c00018081641b000630807e080866300cd2c804a1000071021400800c080351700d4a8801c05d090001e37f3a4001e08004a386ecf8800c08002e7021a208036,
  0x82afa9000b0c81600807e6700023482d8087a3f300004480105be09c004808020e3049d7c8068080d013001604810e08018c70025708028080008b01c3808014083cbcb000218802ecbd9b400080875187000124801e08037a30023b0802a0802803011a1c803404b6e4001a080153d19ff4080340a68d8006c075d80000608008dd59ad148056080033d0142a8801c2bec300048080001308000295dc001000c084bc5b0000a8812808078610007d88330347d8802040800ed10126b0801e08002a108a91c800a06a860004a8ef1cc01fe099e7cf00001080a608a22e100003c802018828400ee165dc8003c080008b08ccd0801e34ca4c00300801c27005784801a08007d3032ba0803a0c69fc002a0803fe900e9588008025ca800060806cc700095c807c0800869004cec801e0803871002b6880a20800059080036d11d15d003804c964014e1384c8042008000ef71b6c8801208028bb038a9c800201f9f00058,
  0x54c900012080055706cb94804a0800067c0c3988064362490003270faa4005890090c00020488980052080ecf3003eac80300806415000534806e341a3800c6080116f0091648090050144002408011f505c7c4800cca0ba4000c0800db70cd54c801c080a351000ccc80020d0378004e0307040046219450001e881d0c004838000037c86c480120d3b6000060810c190027fc80480806a4b0008ac802c08010390041bc821008009550022cc8046027cc005c423d108001a677cb4003c08001b701519c806a0800de500ccd8802c1ef6a000304000002c6aff6c016080047f4760f48006081bc5500025880300800af10081a8805c0906e8f00005080461b536400084afdd4000a0805149028800803c0800257b9cc5880362654c4003809690cf00002c804008225d9000a44800c11c25c001a080008b080048101996100583ba3f001dc080120d0fb5e8804e,
  0x4c3a400420311e800060842ea10000b4800e0800e4b00575080461617fc004208000b502094080540833d1300031880541388700072080a625000ad4805004c2ec007003faa4003c0802bf900323480062b56d800620803821005234801808079b1002984806ad81d400054324bb80008024bf800a231ff6c01029c5cc0009641aa64071e8c9598001e080abfb00020480060803cdd001cb0801808027b308ec20805a080083300440480242457b4001a0800d4f00301080100801b37005eb0800e0529e4000617cfc80004c94ce000543c12d800a41c753000480800137016420800aa8696c00a4725aa4005208005ad472b6080260811f5100075480fc08292b70002bc800c0800b5d0081bc8016085f74f00004880380802629001018806c0f5270007c0801ec514f8c8806c20904002a803b5100514038838003c,
  0x9bd6cd00000c83ccbdea0c0032090c63f000028805a5e96c400be02e42801ce10fcbc002605e100005a08000ad180a4c8022080035f032838803208041ef000814801808038350009d48028460134001e08011a102e8a880b008009232f87788072afaa34026801be4c001e080010d016ed880500801f4900146880301fa39800660806f11004ef4801814f984005e8ad6e0002070a860001e02a644009408242ab0000cc81020805f77007878814408003fd009f9080d86a1d0000840801f850043c880f62b9efc00060800c89006c00800808003ad01aa10802e01dd240056082d65b00012880403f82f800380800481564f58804e08614570000d4803c0800ac10021dc80060802bf3027728807208043e700925c800c08008e9009874800409493dd00000c803822dd74004251a5e00004080385300772881d68b8874044a03c148018c080251306de808082,
  0x7e7eec00a60808131000e8880d4046f9003b80800649009fc0801e1783a400600800a75003bc48014080ba17001d9c805808010a5116c3481101e3494011208000a7c1eca8800e0491fc00343feea4005a4a4750002608006c5048e848046b5be58001a0802303020024800608002a501074880460ad91c00480d1a840024037ac400060808baf0059b88050080254f000818819602a24c00180800665004a34801408004cf94aecc82020800095119640801a0bb9e3d000004812c080b28b00173c83c0080c03100103c80b8052a340002100006b080007f03ee41003a08016ed0826bc800e0cc0d0008e686844000608023a70055c8800808192b5000128804c953ca0000608009850d311c802a5fe68000fc080319f00121880080836595000068801208050710126c4805282bf3000780651c0014021d24000340803847002bf88042080011506dc2c805c0810efb000a9480c4,
  0x80375d00072c803608007f7002d9080780800139012300800208002690304f48090053c740028080089b056f34805408051e3009cb480240800b8d2bda6c802c08046df0019e4802a642550002e1122cc00a402271400a806fdac002808024c5004d6480bc01a6e400b2a62210000e0d79bc003a0803551004ec080261fd21c005e080fdeb00466880740800f0d3b19708010036b10002c080026503317880289c1368004a2e928c006a0810cb7000ae080140801a7d000aa8803402f67001b602fd0c01b008003c700af8c837265a06002d80800a850f1db08018084481b00010080c60800a630060ac80160809c230005b88018080e417000678800202fcec007808006df2ac934801c045654002c1eac2400420995185000010800670d9b4000a249b10001e08055390008dc8026035ac8000a0200c400120800d131e13b0800e080161b002ee48078,
  0x8014b70552f8803c01b5800018423eb0001208004cf0800577006fad003a08000bf08001250190c9002ad6178400120800ae53c1a408018c83370006e0803b5f0004b480e4085afe5000224801c080013300d6748008082c2390000a48046097a47f000018805c0805c89000820800a0801c4f00729c80200361940012080094f009ad8800a08018b9006c0c809e0800e5900981880040ff5d000263596d40048bbe46c01b00801df90502ac84980808d2900e27c826a05d0b000a008020c30439b080540803e0502a018801e08000df129aec8008080273500060480280803c7102376c802a8a6738009e0801777000ab480280800c89039ef4805a65d76800360b18ac00260800779004d008046083488b00024c80020842c71000170800420a8e8007a080204d000b2c8004080149901be1c8012244c9800aa080eaad00493c80100b58e40060056ebc0116bf91f8002408125cb002660861012e5800012,
  0x800c41081f0c800214a7d0001808017f5026e4080420666ac005a08034190027888030080010d01b6588022080c767000534808ca72ef4003ac79db8001e088168300012c80b661f8d001c00800283046b9080300804133000b70802c028978019c0800b6f00d2c082d6081984008c080003b0961f4c05407a444006a08000a301b300805c0853d070003388006054f2c006008008510035bc8022148848005403fb70006203f994003c08021f500535c80400801bc5059e2c801401e254001c02382c00080800175183044801c080015b114a1480360871e550000c0800606c894000e02e5f80088047148001e0800061028a1c8048080496900756c8032080169304a858805412cd30005aaf0a5c03600813f87000214874412cdcc0040080027702a0b4800c0473340026080014b07e4d0802e0800c8393f48c802a2a6de0000c9532f80008,
  0x2f584010208adcf300002880beabdb3c001e1f13a000020834b130000c48046081091b0011108050080078d003cb081fc1015f8003002e998005a08006a113f0d48024411bdc001411cd4c00b408280570005e4811e08002410fda7080020815ed1000944806a08149530000d8801408005cf003df0802816ef00002a080146b07dab48050080a3400361242e0004e1b4eac016005de04006c343be4041008a724001608073930017a0800e08001370c7d5c8042b01680000a080085900d824801808001b79a54a4800e08007570032e0810602ace4003811d15400e80801307098fac813e08008e913378881b6080281b08d4bc803c0841bc00320808821000d3080640811bc3001728801a08008232f3624802408026cb0058fc80820800b89472458808a08039dd0015fc801e4a7a9800c251f62c002a0801b910069e0801208011a5001b3480a2941f080022,
  0x8000e502b7b880327a7a940004080183700cf548012080471700034880440800a97083000805408096310021f8805a0801567016874857608045c700147880c008270eb0001e88240044ac8005201e6cc002a0498c00044094bbd900002880160800e8f007eb4801408059f3000d1c801608024d70138d8807e0806ae10002948030722de4007e080384b0071a080060801ec5001a7c8020080224f0bd97c80e4080390101219c80967275e00028080031d2fcb508078080003d04db20803c08017c900ccd8801208012b90018fc80180721a4002408012d1001e0c803c080012500cbc4802aa6ef0000360810111004f5c80ae941ef8002408009f502a27080d8080038f1cc8c0800e0800815088034804c10c5fc00320ebb6801301be35800060808a4003ecded40003a08002b301746c800c080eb810001148002c3827000100800ab50087f080b40800f250016f881160b35b4031cd78a4c0134,
  0x110cd005820802e01010434811a01a80800368da80c003e23f05000cc0802da10030c880040801e7100f1b080180431a0000c12bc58003221ae64005ad33910008a05588c008808769790000e4801a3af9d8001e34fe340022,
]

theorem S0 : RSFrame.seg 52999719000000 52999719998092 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014410104504414014500104504414010510504514404104110000114414114510104504414500510114514514114514514504514514515515515554405551514514554104554505555454114515514555515555554515555554114555554555515555555514555115155554555155555554555505555555545554555555555555155555554515555555555555515555555555155555555555555555555555555555555515555555555554555555554555555515555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999718991808 0x0 D0 7464 = true := by decide +kernel

theorem F : RSFrame.finOK 52999719000000 52999720000000 52999719998092 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014410104504414014500104504414010510504514404104110000114414114510104504414500510114514514114514514504514514515515515554405551514514554104554505555454114515514555515555554515555554114555554555515555555514555115155554555155555554555505555555545554555555555555155555554515555555555555515555555555155555555555555555555555555555555515555555555554555555554555555515555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999719 * 1000000 ≤ n → n < 52999720 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999719000000 52999718991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999719 <= b) (hhi : b < 52999720) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999719 52999720 RSData.cov b hb hlo hhi
