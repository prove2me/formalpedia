-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065126
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:30:45.424907+00:00
-- url     : https://prove2.me/submissions/0b581a2f-5f8a-4ae9-8248-8a5349735c26

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065126. Every even n in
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
  0x562c8001e233f7c007408059bd0003a4800408012cd2a5cac8074083f63b000284806c027224001e08009e3025600800c081e6fd001408804217346400125b5ac00004209058007e080022300aaf4808c080063d8bb7b4807e0793a804c008042070019c880080803eff0106d8800c085838d000280800c0800eed005788802402dee0001e37055c007c0925db900002480a8080295d0006cc802608030cb03a49081140573f8005808004d50776e88116080150b001504807808058a30141a480040807a2d001974802c08010a300a27480281b1a1c0050080268300138480be080091d0021908032031b7c005e08010af2a2070801238facc001408053470096dc800c080121d00130c800a08000e50800199091129005008006f1020d8880160801ead00f45c805409fdddd00000c801e05bcf8000622acdc00300810a030044c4800608017bf002a9080180800e710332a08008cb57f000b41039481618,
  0x807b1d000608805828a7a801c40ece100118257d000014080008302c7588024080768b000310803cab239801c8316a6801b40802fdb00aaa0807208085d30009fc809c07ec0c0026320098004208003375ee284801c0802cad000a448156080006508002a10264910042080dfab000294806201fa38001e07724c002e080adf5000330806237f54c000c042bec0012080bb2d0001d0807008f1357000030810e08366a30000cc803213e530016c08eef6f00001881d608e6a2f000044806408008bf025c14813a05def000600800be90937d080b808496af0000608012080025101bc24804a0804e3d00b948809c08024bb04d030806cce87d800525da1c40050033964009408199a5000594802a08012730416b8803c01de20005a080152528baa48122080020b08003fd0118290040c6df3800060588cc007a74cc98001c08003c70101d080b40801d41008688837e08007d30bb7ac8072,
  0x800f5b023f04800208013ff196f90803001c7b000e223b7f40006080025f068a608068080ebb1001210801008192830000f0808c0beb6800d0080002b1403b881c20898740104080003d46cf7c83120819f27000d888132080026900ce2c80e40812943002914802a0804eb5000848800a0800b2900f7bc80181c79340038081d9cb00044c8030080138b003a6c80420853f15000250801c38485800da0802d61021fac802801be7c00ae08cef8003008071c90005b8806c0800101017160805a084d3b700003c8030080160f008e2c812e0800935015e5080b4080c8db000d48816208000e3080015d013a0d005401fb7400040db96c003c080096b002d9c806608014710b967081b80edfa00226021fb4003608000b50278e8805408032b3006c008066080094d003654823008012bf000be4802e08000f108002bd03cd990008080015d0204e8801e080092500719c8036096d4000100205e0005438b6f8003c0d5d80008c,
  0x7442f8000a08000350800617088af5009e0803299003f8880d8080548f000448835a08004ff016cfc80420807a15000f7080ae0800ed504565c802a08001df08001f3044aa1031e081264900286c81200975af30000148084211dec00100c606c001e0405c0004a0802c41001d8c800a08204970004f8801223eb3c003c0800151571674802a3b7468002a06a6a400440800d690010dc8010080035900c3e4801e080759700c4b0801808006790045c0803c8c503800120800a49015b94806e080077300327880a008001f30404e881c2080059903cb7c81f814e7dc002c080028759c164800c6cd07c00b80c47c400800800c9d0035bc80f608008e9004258806a08181f100036c806c0334a4003847945c001e080cd670041b080f62e3b2c0114080127101258481ce079c40004c0800a21021e88804808013f305f5c8802c0814cd10013c080fa030fe400f80801f7502e91c80460800db701be1080780819c93001f208006,
  0x1c644401de0e8050003e041cec02d043d7ec01902bdafc004e08034630656b8802a047b5c00060375780008063b08001008004934c6578805014eb08001824fcc8002a295cfc00043b265c001e080b62f0001808044067118000c2cdaa0002e080692f005e74801e080024b00ecb8800c080dc39000630801408000d3175838806408002650552c0801217c33400080e155c00720805b1f00d348801c0800a9900d2f080320bbabc01740942ec03220800727009c60846e082a3fd00060c81447518e400261cea30000a0800e09022074802a086a77b00004880320b1e9c0024080106908cb0c8054080017b02665c8006083a9ab0001e880160800805002c4c804a24b8e8003a0aa484000608055d90013c8806804e4d8001c072f60001e08009050283d4801807275c00440801e0b0156ac80060808af5004820800c,
  0x8044170006b4811693576802e20800a6f2ac66480660d3ef8002e0356040018080098f003834808a08002951a7e5880b4080235304bf0080a22fa9e4005c08070bb00556c800a0801b9d000f908122082ffd10001b4800408004492f2cbc803e0800199008b88800a02b764005a080120d00ae60801408000e9041fc880a8083d085000148803c19607000826be9ec00b60800af105050084a4080571f01746880726d715c01ec256b8c006a0805fbd018d08806c01cd10002a0408e40020161e3c0010080059f13977c80544c554c002a0442e000440802ed30006c8801c08000830c26a08018080035b7f03b080180817e97000180804208042b5001cbc802c4f128400160800151024a68802a09e8ec00021800007b5f7e0809c1139d8000a176394000e080024100dad8801e9fe8c4000a09965af00001880420bb92c004a08058df00313081f0080cc2b00735081b2,
  0x409ac0000a087eefb00003c8054080026b02ad44800e0fbcd8003409fd80002a0800133080036d00f17500300c0bac0068082676700009480400809ef90075fc800e0807e4700026080164cdafc001e02d7c800fe09a85c002e3b36a0000608703e500012c807203567000300808b07000210800808005db024a4080480800185485dd0805208134bf0017f4815289c9c807500246e8016e0806a4b000dac801c073af4003c0800b650015e4803608099ad0006f0801e0802a13001d948092080273700e210804008bf500008080c145000be0801608231cd0008f480145c1014001664dbe0000608d988900003c80a808044a10028bc802c0800c5f022d0c8030059bdc000408051e300060c8012080042500372080bc0800503019438803443254000a86e48d0000c0810a330026b8807e180000b6bf6f4800e0802c570021408066215ce40076080076d00583880300777180072,
  0xb4e35c0022a7a9f00026086ca4002a14bd300010658770002c22a9d800100828b01000138800c08003ad5e86c0804401c8f8001e0815e9f002e4c800408015b5000ffc86720800ce50e4090806e0801f9706a77480521b8c10004a068f8400160808ec7005eb08048ac8840009cc76cc8002cb82290000c027b9800780800185044738801214a43c008e26aeb8001e085aa330001ec802c3b88c40024080260500ab64801e0804219000a90801008013190a09b080441c5718001e06f8440046085ce2d000060806e080cc59009134803c08131710037c4809608018d1008da0808e0800e4b00704480480963f0100000c800808006a32691d4802208ded7b00006080ce0802b330028648048080313900129480426d8b5000900802abb0584f080c606755c012611e44803c02d0a1800c4080026503d1d081b0d2a4d0000608039230020ac8002,
  0x11af640010080005903267c801e0de6480014080079f01b170801c0800409080052f00ac39002a08000290f4434802007e80c006008002bd76f9fc802e080060d00b628801a0800557013114801c08006837cb57c800c040e84006608000e5051f48801e1e1adc00300802d710007bc80f0080046303465c803e4e1de0012008e76003fc0804973010b58805408000b3845d80801c0905cc7000018802488f200000692cfdc00240800eb10023dc805c0c0934004c0801bbf0039fc800c080010f02dec480540622d40042080005902c17880480800c1102ec38803842500800a20800757001fcc80f4080011908003f102c965003808044bf039b5c807c080184904bbc481aa080098fd0da90808608069b3001ef4801e084207f00014880b8167c5800c00800371076548807a1c84f4000a0801b470009908092075f140072081a30900026880a0036018027c0854c3d00003080140a439f50000088042080111510952c8018,
  0x8009d90067cc80b8439134001e28eb70018056ac90000683c964003208008c307a4a0802a11d7e4001c08001cd017694800202a2b000460803995026afc800e0802f290066e8804e75cb5c0016028860002c0808f650016288162082cf8700077c8046094758010e105f3c004818aa94006008076db006cfc805008084f100035c817241c7d8024e08018ad0019b484f8ad24d40016311d30000808043ed0119c080600803325000980805a2f49c4000a0800c89032d18800e08007cd9e667480120801ce1046c58800c080f241000220806401abc8001e0804087000aa48012be4bc8007808002ef024c488008081fd270000e880a2385f0400180d6234001c17484c0032036f58001c080008b07daf08012080357b037ecc80540522cc00d49fc13401e6068fb0005408003010518788162080084180c87c81bc0a486402dc,
  0x80296900869880640821f71000120807e0801b4f1609bc8032084721f00004081b60806647004a2c80e4055ce40078252e5c00ee0800095080022d1173c100d80807d1d009930826c280328020e02709c006e08007613fe6c08082980b5c000c20c3c4004e08008dd01fd888014242b6000760801e2b0011ac8014080002b08f7bc8024080079f02914c806a1149f000140801b831a24f880a0080179f0053e88008080011508003550236d900102e77480072039a5c01ee6246c80114080009d05dd10800408041330022988050080018500b7f8801c16d730000e65a77c001c08000530f0354805a2728c80060080283d00058880d4081d0bd0006e08046082d1fd00030c800c06a5b4001e02e380000808001fd00c2b0804808000c707e020805808003b91df01082ee080002533c00c801e08038dd000ac880c6080064704c6d4805603eaa000060804465032ec480d2082af000720800a630025848348,
  0x318894008404650c001e0840f4300004880900844da300004880ea1986b400240800d8520f31c801e2f4f60008c6af5c8007008019510026e88044080010f08001c101b2e101ce080108700143c80460805f650009d880140800829060e50800aa53354001208005154e0af8803e07fd14008a080146f03236880b808032b700d6088020080ddcf0006e881540842407000330803032c4f00012080742d0018248012106818005c0315b0005208138010017c48008080016108001bb0c493d01ea19c2d80296080017f1979fc8034091e6c01080801cf9002d6c822a0832cb10002b080300801a8700ebf080ae0801e49005aa480060808dd3001d38801cca8630006e0b4614003c080c15b000b848028080015d00ee44800207dde8002845382800902454a800300800c5f03b56880124798d4002a3fe6a0000c08011270588d88026c7a594000a7153f8013202b8b4006e,
  0x14073c002a0d4eb000721ef72c037e080a301000210801e019dc4002028489c009acb9100002a080037700729c80300800bcf0072cc800206213800122e1e34001608001c9080033b010c99003e60748400e4081bf2300044c80cc8f687c024c080d04f00086c801c04d01c0098080006d06a88c806614b7b001d280d0cc022e08152f30009f080540ffc48001a08a0bc0036080058f0041d8803a30b1b4004e0800b9302f3e880ba080010f04ad5480561d44a8003414c6d00030080004903a890803601c73400120a5180001a0bf1f3f000004809c0b3e9c03060800bcb029bb8809008061910002d880ee080080f3e3f64800218453800340857b2900006080aa05f73400041be75400020806403001040809604773402be029db8000c0808621013b808010080758b00e6a0800cd674a800245196000072,
  0x4aacc00aa0a634000cc34904801781615680096080191b14267480a883befc0588081b4ff0001bc8020493ff4003608000c104318080422e7084001c0801a1102ff7c80660801c8b0182b880084603580024080017b00b420807608095f9000534800208002c55377f080960802867005554807208001b715a66080a019e720005608006a3009bec80220800443d1a3f08086080ee67001934801205d340001608003296fb9dc801a0733600042174fdc00120801c73004568801e4e5314001608002a50741f08024c362e8006c14097000f21ea6f4008a080002508000e31eb219019c08001fd080030500f781020c07e1d800dc080079d00ac50814609806c014237f1a00012230eec003208003b9139b38802a33e6fc00600315ac00b4115c34000a0845bad000198803608002d700552c805c2eb85c009c080164519eb3c81180803b45006aa4800c,
  0x8085fd00045880060800283613e8c803a08001df127e48804e21d824007a08004690466d8803c08017ff1b17b080c4a9da78000e1a9144001c057e04000e08000714950888022080011b02a62480061bc198008a0d8eac0026080114701bb48801c04221000360800e7503111c80a8080018d0927fc8002036ad00070213930008608003130cd93c853e281928000808021350063b8805e0806caf013e248042080089f12b83880540222f000147077c800880a17a8000c659fa000780835f9b0000f0804e08028f70008dc807408065570015148022086c0e9000138812e080a26b00044c80843e621c002a080183b008b7080c62135fc011a0804549004910800a45d6140014083664f000254801c0803145005fac8002db77080028080036d08008bd0049f9000808005cb020d08801caa87a00002085698d00002c80a0080032b09393c803009243c001e08043b5000f008036,
  0x1af52400060548b0003a094bb4003008002b32751b4804e0b2f8000a40ede7800485c0ed8002408010690132e08058082ffab000150801e100010701e72c806e080026b4fdbb880700811f2d000348833c08234d10000c080cc027138005a43ac940398080bb090001fc800c0231d4001208061790002d8801239fa1c00365068a8003606b5f40006080222b0044808058080a3f100d770801e080023b0134948038aeb32400069d3fb80006080109d01f41480580808bf7002cf481bc08004a3008184805c080b501001154800a080049d0f0e288006080006708005e7069dd500200305a400c408066cd00b04c807805cb8c0032081f7d7000ad0802a0801b4f0dd0548028080051500f30c801e080144d02049080fe088221100001c804c0e0ed4005004d7ec022e081fa3900038083e20417b400aa1a58c8002e081895f0015e480920816595000328817a08002dd012094807e,
  0x80586f001e5880c402e4a000140800a5701259880460d724400960800935009d808048080007105df90810a08005650064948108080055d004034803008000b301d72c82ac09f7dc0006163a7800123b7484000a0fccf0001e7c593c008608099d70001d8807008026270f38e8802408000ef9c86a08030409e000098080011994d630806c08000b5096f388010659d78003637d2d4001e0806109000750804808183d9001c2080f803869003840800065080013303e4e90040080006704ca28808a17945400ea08004d5012240801a15b1ac03ba0800b65002228805808057230088088006080a1ed0044dc8038080429100b9fc80880800b99237b3480780800347032d84801208016f90b72588006080201d059f1c801e0802af100090080080806f530006d0805a099a1c000c0cbed61000004815050486c013608074410063d8808608008c32ced9c809a080022d08007bb00b8c9001e08113ef001404800c08ef1ef00003c8044,
  0x813adb0022e080020840d8700008c805e080050b73aee08024080029597eac8805c0802047073ee083400802bbd001020827c0800355036ee8802c080637d00bbf08004076ba8002a08000a7080033701836d0072080545f002730806c0800cbb00670880142a33d0000c0806c7700c2488064150ab0008a0816e07000624801a082c8730001e880600800fa701a128804c048b700018080142f058320806c08053fb007cf8803e080013701450480060472c0006608b6da300001c800608001b702bf588024726e200060080cea5006fe080cc080025906f2f8819ece1dac016c0819961000e1c82fa14b44003aa080044901d3fc80240804a7d000bec8034080124100657c8014080c6cb000e9c8046057648000e045d54001e079ab0000a9edc24002c0806c2b005fd480640812e0b0003b48024080368f003684801e08251ff0004988036080031d0fef0480020228580030622328004008000f1147c18828208025ab031a94815e,
  0x800503003cec8034180001f146154803808008bf002bfc801e08000fb01432081fc05f4a8043408000b508000e5022e41000a0477e4001e4c9290009e937a3c004808015f703053c8108071ecc0016080063d007008803c08005ab00d89080800a2a70000c62de7800482dddc8023208003a104014c8038083f80f000104802a080065b004b2080300800223008d40800401b85800120a1904001418917c000a0289f8004e08000f102ccf4806e0804e37000fa083040371580020a71c6801e413b63001c40278f8003a080275500a25480543934d4007e0800f0d001290801806cf00003812f3700052080018d084c24801e6ac4d00014c3ac58004e02761c00d808008e100199c806a0805c1d0009d880c80800a6f00ab6880640800acf009e708062080a34900130c80600804d2f002b94809c08019930b7a84802a08148df001f0080d20800c5b06aa14811e,
  0x801b6b0055b88046080e90f000abc81b80720640466022f8000026435ac009a080108501f5788036044ab4028a18ef68005a2dcd9c00880805d4100417c801e1000011ac921880360803ed700402c805608106c70011f0801c0806bef000738803e0820cb70001b480280802f5700addc804208001b7633eb8801202a00c00980801051004b148040080112d0368dc805a0803a5105b9e0801e08005110035f4803208000ad080035903f40100760804ed7000414801408007514cb8ec80303aef9400640802b3d04572c80f82aa38400d60d2918011a18d0a403323d6ff0010c080002b08000530f08e9015e036b8c005a0800851025d7880304ad778002265dd5c002a080071300ee50801a01a0cc007083cc04006c0da034000e0c30b80064029ac000740800b0300458880a00800823bdb3e8800e07a77c007608000e5a27b30802008f1393000010804008003e5565fb0800e,
  0xb394c005a080035b05a60080360d49640024cf4524001a0804ee9000898803a0800565541914800c01af04002a08a28cb00001880800800a93374e4880463e009400320801f91013ee8812a080071300309c81a6080668b001798806c080025969715080101db6b0002c6cb9a8002227b724002408008e929c76c80189aa73c002692fbd0005e08011d1001a4c80b408001f7082c14801a08ead8700002885d60805e4900050c81f2be71f800063e9f74003c082179f001534802e08001254a662880260812e770037c4802a0302980010c53c5800540867e1d000060800620a9cc001e08003051497188072080020b0333548074133774002208005d1040bd8802c08419d50002908016ccce64004e08025190a5018806604c3740048400e9c00440801da7001964806475d08c001408e09400ca08008ad063840805c5340e8002808139d500010880f8,
  0x31868000a080955700d17c8024080017b080017f17a4450002087cb530000b883640800fa3014fa081b008000a306fe40800608481bd00006c8122080123100a6d080a60800223080033d01487501ee02ee58005e6047c4007a0800709199a98801006bf5800c2080b0fb00575c803008011d700546480ba0369a0000a08018770064d4805c0801981012854801c08016150c0b048020669004000a08001af0112388014080d661000be080280800815082d70801813bae000382f4b300126483d94027c172064001e0c20b000340801241148a88806008019a9000d68809c01ccb00060054ab0002a068dfc003c080048bc057b48024080020b006bdc800605fc7000180800bcb023ac08002080006d02de7480180803373000a04807e067570005a08018df146fcc81900800cb91643c480bc04a35402ac0809deb0051ec81501236c4002e02f5b0001408042cb005788800408004550044408006,
  0x750008001c020610006e0803235039bb48036035e88001c08002cf19d070800e0803f3d001f9c80043a4ed4003e0839be700005080220800aed0032c4802406ad4c004899644400020800a750cb690809c02b3b800a80c5548035808045ad000b5884e61087bc000e07f0100046860cdc00060806695000a0880140800557010cd08004080161b0aeaf8806e0804c0700fcdc819cad2fa400066f7638000208f7a4000c08c3140006080006126a200800c025958000a2c778c001e6354180038485d08002a080082300f6f480487d351c002a080253d003410801e08001a3017f2c804201c430003001e2b00028062280003608001c10ef82c80020803e6300ea70806008002f90171b0815c0abc8800909c7e380190080f0f7001c688080547b58009a0800a990078fc805608008c300d0e88012080affd00101c8006,
  0xb281e4002801ae8c001e05aca80032364f34000c498c2c003c0721e400520853800036080028307221c802a0800059080017b05f64100981b38b0004e0bb1fc000a0389a0002008002930440e0801602337c008006320c00106ebb9c00420802a6d0098108206031e2c00a8082f3710003ac82080803991000834800e2cf82800e2080914f00594c805008031b10152fc81da484910021c0802e3f004fe88028cd0e78001808003598e95a8802c0540e000302b9940000a080004906c53480320f624800402855b800240800647002580800217e45c00820802089017bc88056095af4002808002650086ac80720368b8021209dc9400d0231c0c026408012370713648174080ba41006ec4806e02766800423ccdb4003c216b3c000c08002e7ca5ff4806a08004a310e720802008001af00b360803c,
  0x8001cf0094ac80700dec540032043498000a08003f10089f480380800281007c0c802408006d3316d44800a0805b790157c880240809041001770802a0803cf1002394808a23d6d8003c080003508007db04b691001808d5607000060802622ec74009c08245c5000214807008002f5056d9c841c080f0a30042448168752bac0304077d3c003808001b700c10c802a028c88004608031c3011a848002080116f001e98801c210120002408032630069d88032869dac004609bb68f00001880cc66465000660800e2f0080c4801e0800883003b5880380801445037e888016024ce40002081395d001228803608008051aeb3480160804e0b0004b0800c097bd80026023b7c0082433938007a164a3400a02454e402960831c5d000338812663d054025cc38b8c022894b05400421af13000200806ddb000f70804e049f34000442a6a4001a0800397005668805a,
  0x95a214000a082580b00006080320a7f840006080019928ce5080400804f0901fad08032107cec00601d14b400f4084c45100015c80180802bf9004794809e02640800c696d66c002a024338000a0810c9f0001a4802c080139300110c804208011d700110885702bba28033a0802b27001df4801a01ade0002418c388001207189c000a080013700ed6080480805341000870801e080043f04950c80360ece38001a080ff8b005cbc800a0800c6d1b756080b408107ef0026e8803609cf1bd00000c809c0297840098099c3400100c94a40014081c8c5000124802a28de58004008022bd02d22880360808d9b000624807405c02401ea8c0d6000540807091000318803203101c001814488c001c1d84f400c62107e003e008025310d26e0821a9f141c00380b5e4c000a08006792583a880c8330e48006c0823be70007c08012,
  0x2b2900060284df000860800f5b2316f480dc2f26bc000605d180000e08002cf55c6f480842679ec0030081d47300011c8052116778000c08002870fcfc08038080064911123081180800a2105fa6080420800af36095c480185478fc000e0ae2f000b2080120d23067c80120801c1300085885d808203570001288102080160f002a2c806a08002b312dbc080980490700186056fcc004602adc8004a165f5c001034f044001808079af0002ac806e030388008830a548005a0227040008083afbd00010c8018085d8c000a90c9600044049c28003408003e500c090800838cde00016080085106ecc4805a89694002645bfed80488084a357000148806a08bf5b700003c809637471800a808fa41700001880de08019ab16731c80121000025acbd08800202f9a4001208000f1010eb080ae08007450439b4803a08000e3039e408026,
  0x805c0f0110888080040df8001e0571840066c54a60003c31a098002e01dc1c000c08041bd0080ac8084080013907e5ac806e082e97b0006d080242534a8002e2efc1400060800c770871e0801408009f7004c18821c080113900190082c403e15800343ab6f000f02076f0000e0809c490003f4810208082490001f0803a080325d04275c80d20800277007a5880140800f0d2c2a9080700803079000b70801a08297b5000acc80ea081a30f000278808803a668000c770c40011c080195102c578800a08512b9000054808a08052610068a080140800b6f009638800a085cc0900024c801e0b0e0800baac023c00903796a400120800d1313d0d08026081740100056c80240800679033404824008397e500024483ea080227f00600880d20800449003464804c0800151080049d00f0fd00060800709002100801e0d5c0c008c0804025006094801e09532cb00001080dc0800355d89ee88030080ea7d0005b88024,
  0x81037f000460800a08039ef01773c801207cf98001802725801d6080acf10003ec841808057d3002094805406233400180ceed4001a2bcab00010080c8dd008bb080081f97e0003608628f700014c8052579e10003680fd84003c0804325011ebc8086080beb10005e0800cba12980012080faed001c54802808004d50064a4807831c9d4002a384d5001080474c0001e081e6b90000e48066081e92500025880aa084134003a0806d2b0003f0820a0801fd31642d4801e0809b17001fe0859408000c70800223132e59006e08006b900a45c8060046e3400cc05b3cc002a080275f00c17080120815c13001bac80100808225000bac804208002f50804a8805c0805a9500e350802a0800b5703c7fc802413fe340036a3cd780040c02838000e0d4324002801bdbc004415d2f4004e08026dd03fb48801e033fd4002a080277f0007588036080607300236c803a,
  0x80075153a704801c032c7c001a7658c8001608007e19e9904800e080003508e70080043c72480038080843b008f68802e08011c500ba54800808000fb0fe23c803408039010151bc801836d89c004e080368f0019988006056c7c00f63db930006c0812ff500031880200807a59002b18804c0803b71009240802008000ad05dd008042a0b2540024080e4f500013480ee08a52ab0000a881ec0819fd300048085a00804ded002f4080060801723044e44803e1c625800d2086a46b00009480580801ab1033edc803c080074f5c097c800877b6c4002a08b628003c044890003408000fb0100988050096068001c1eb8b000a41d1f080006080068501d45c808408003710083d4802a08118210013a0801c4c93c80006207dec00fe3d7ba000108c0c4000ce14755c00dc0800c7300618c80681fd1c4012c03eb2400f0022a0c002a0801849010bd08078,
  0x8008cb01ed08803c080051b6153308066080e7d70009fc808a080dbc7003bd0803c080033b1ab9f8844a910e240032081efe50000a08102036adc00242dbfe4000a057900000807c1300024027e08000a3cb3040054053b14001e068bb0006c0805c2f001518807808005ad026778804408002f91134a0802a08ef6ef000014821c081870d00010480363d36d801e6096b913000014813e08354250001a0800a08003f10091d480749bbf0c000a6dfad000e4080326f0084d88020080760f0091888004021f0000a408000a71ad778c02e0806c590116f4802402265c00260875ae5000188800a0ac5cc00b6082c880010cf3528002c08001df00e930802e041f64000c095084500000c8024088c1cb0000cc803e08007b501ac988094080132d01b8108024093a2010000188060083cda900025880d40802429005440856208009c70038f48014080fa510002e4803408000e30213b4805c,
  0x9924f100000c801e251508004e08005516cc5ac8012082c78f000618804814dfa80008562778004688f91400200802e5b02f84c801c0800aab03a50c806261fc90001804d8c0003408c7a3f00001880740800fd1325af0805ea95684033208160f100025080600802c590005b0805203ed3c000c6c2cac002008001670b04ac801c0800e5d1120bc815e2ac86004d45830d8005415acf000520d7724007808017b300186c804208003b3009b2880080800469005eb880040801c990223e0804e1b8f6400324a88a00054037d6800580800dff021f78802a080046300bae4803c38e47c004a08e84830000588016084881700029480120800a6f20158880ce08008bd07b35c80220804067032f5880ce080044507e71c803c1db3b40040080008b042a44802a022bf0000e40a12c01b60b36aff000008807019528800120af70400060800dfd12e7188108,
  0x5e21f000b402dcb8000605854c0006060170002408001df7a96a8801e413944005208003b96c89e8801a08012b906cf948016078e88005008382ab00020880360acb44003a080080f05734880240806f9b001f8080667c304400ae080134f0014e88078080319100433880aa063d2400240802195092414801e03101000580803d91057d2082de09db44010e082736b000478820408054fd000700825c0804807034ae8808a0802f450050648014080854f002b8480dc08007cd23d9e4802669fef8002e03d62c0038080010f01e884803402bd64001e08001df0800223099c49000c100001f9e89808014020fc800281aae88001212f924003008020290846848030651924001a142ab0009601d3b4007e08070bb01b5088124025980024e63c9ec011a080089b008030816e7425d402c40d05140082080003b080015d3eaf4900720627840048,
  0x8ace40026080120d0037f0805805c640005a0800577005f34812e081d111000190804816ad20001c084ec49000258804e0801693034164803807237c001c08090fd004a0480420805dc10029a0804a0800d0f096b5c80280325740050046e1c000608034910195b080ac02848801ac1c8e2001180800191052b908356080285b00070c81861be3980034082984f000090800e3691540036053168002a0806601000484802e083281f0003488068080010101fef8800a246c6c001e169c080044080001f22b310807037a0100012082650d00009c8066080684d00cea08038080b4350020308018200000b9d0dc0801c0800161011e38804e08005a7498d7484860400e0004a082860700047c800cce7fdc007e32034800040f8f1003a80800f5917d720803e0803db50060648028029a3c00d4080015101ddf48006089c6000280801c8101b9908002aeac4c001e,
  0x80006708000e90a992500ae1997a80040080029502e1b8807e0800bb704053c80060541e000185a9b10001a080358100421c8064080006b02118c806201c910022c7f1238010a027db4011208000a708002570af26103ea04bd5c000c0557ac0012080008b02535080960801223000ce4800e08365f90000e8803603457c000c05b1e400460e878800300225a8001e08000f108002ab018ec500927be8e80078082a16f000d88801208117a9001b4c800a089b173000030800808054df0008c08028414e7000020850e45000134802a08028d50013e880b40bfff00012080e5670031e4804e24c430030c0ed1e805ac0804261008c80800a0eb134001e08006796cb4f0801a080009da317bc80067379b0006a08090430026ac805a7cb078001e080142100111c800e0800c95088ab08018097d6f7000020800a1b7c5c001e0800517002b50803ca70658009c8df4e00012,
  0x81b03100164880340800955256230804210000891a061c800c081460f001a64803001b3b40026081546d0004188022022e3c00560aeb4c3000008804c0802a130009c080084d7590002403bc98000c47b2b0004e0b97a402e008005c90038c4809008000a301b27c81fa7d01a0028001fe60029a3f1254000e0819639000430803ab64e1c00240800779002de480182db9f400a80a800c002612c3c8001002c2c8000e0806f650024dc800408009852ee54c800808007eb00d0fc800c08000c501ffdc806c08c6a400180804a4501064c80042896740086214000005201cb3c0068093f8c05d4081ebed0010a4810408001016ce3148022080163300a6f8806208040910008e4802a080a745004e8080727e7754001802a3c4001c0800c7300e4fc800208004c1275990801e08009f77c4c24809c038e9c000a84d8a8003603fdbc005c,
  0x800527010ddc80ea0673c800560800f6b0016c481ae082922b0000c082cc0800c892abb78803608051cb0025b4824008008a500293c801c08079390006e4803814033c007c05fa2400320ceac8002e080044500b94c8054228084003808004690071ec805e1c05a80096080079d008c4c808a08000e30800641018d09002c080183508059080a88e5860001e01c3dc00162e3fc8009c0802e9d006900801e1771a4005c2532340046177d8001820802479001dd482b808005930a2f2c803a0882780038880c58003c08f212b000010806aa6902c006c0804e950127bc80300814c23001914801208031c30022808006080013d080020910ac65000612ff48005a080502900128480120820af5001110800608017a50056dc8006084cd8003c544200006608048130051fc80320800ce30f7610805808001253be3e0800c0323b800320800551106a5c80164a4df80030080132700ec888050,
  0x55c53c006008005cf258fe4800e082d2bd0007b88124080166d01be4083e6080132d0133fc813c080daf500588c80d8080fbb10003fc829451974400200802b5504016c803c080e33b00016c80663cb9e0000a24218400180800713823af480240d8654000808012df002f84801e0fa74800280801337001ff880b60ba746b000004804e0800f4308035080121d1f64003c02bebc002a04f30000300801db70305208030c889c0002e03f504006208009fd076ea080dc08002cf38599881e0080005303802880742071c002d619c0c4015a080008bc170a0808a0d1b5c012e080159b0a4c9080460832bb70000b4801472b53c00b47c557400120800935005470802e180001127ec0480d80800dc9001c5c8014080073701b0bc800449272c006e0808e790002488040087a23f000108802c08016d32bd6c08034334e18003808000a308000e59147b900ca05bddc0074080032b006ca48028,
  0x80105100ebf0822e086224002a0800b992625a0802a0804e9b003b5480460800d790294c080240813f03003798805408025b1009bd080ba080166900a6bc8056082499500035080b8080042701524080680801d1b00425080108861d0001e0800e3b01df9480240f13a400120dd3280030139cc800bc080019100fc5080ae6bd07c001c71280c01e2081227b0000e880aca6b7e0004a080403f008fe4801603912000080809dc3000430805e483f84001208000673b32b082e421dd380442080010f04860c800c021144000c113814003c08000c102327480328473d8003a08005d1003c84801e0800049904a58803e080723b000d6c800408019ab007a348024080125f001584800e0803c29003e0080607c8140001808063430035f0802a08260f30001048084323d74001c200364009608004c104d8508030283b9000ae08002a1066a2c80741c57f4004808003c7210afc801c,
  0x8009a3007a30801e08dbc2f000064806c02537c000485b744003008004271c6704803e08001f301383880849192d000300802c0f004190800c0802e85011d08804c06ea0000305f2c20001a0e9f14003a080325d002ad880061079c400146f4ed4007208ce33b000020805808003d130fb10803c1b2da800da0801025017ac4802a080ab0d001810806c733738033008006f10045c884ce0805bc9000544809408024850028a4801a0801d750152808040080049d6c360080200808eeb000340804606d08c00267e9ba80076080074b0130ec800c0800059170a3c80084bbeb4007002544c0032392a50003a080144d0d9ddc80120800685032b0880480833aeb000258804a47c164001c4d47ec000c0822f250002f4801e08011a10bc448800808002e325ae78805a05404400461d0b68003239cb5c001c0a22c4002a0800cb57fc39880b009e61801ec,
  0x8080ff005bec814a0800c310505988144101bb000620b9ec40018080240b002924804621c210018c080279b0107e8800816a6f8001814030800be02129400021fd8880040118d28001811851800bc114310001e0803f7d00060480660aac2cf00000880c608ba7405b829a4ac00c410a16c00023e7b80006a08054eb009f54800e3f2750003021151000280800101017ca080a8035670000e08298490005248052151d70006201aeac00284693a4002a0672d8002c34a0b0004608006cd3a07ac80200827adf00006480e4230e3400dc080774b0026dc800c0800c6d115c74806206eeb80004ca8f6000242c37180066430c740026080094f071c80802a08008f50b615c803c93bd2c038804d07c0420046f8c001e080296f09b5c88044080358f0295a0804008005d500cba08008,
  0x802e2d001fcc801e080f599000aa0802208005510091d480068f8d1002a20801163001cf48204080944f00049c80400800ae7024e34805a055d10002409c888002a0264cc020004106c001e08028c100204880460808981003a2c8018081c8af0006fc805c06a0cc015401b954010222f1b800ae080006b068304803c064bfc006208021af023140802a3979c4002e8e83f0002008005fb45b69080e48477480036024e44004c080d52300077481881278ac00cc08041210029148010c7473c0036080018d0454b0801208000ad08000e501ed75005001d1ec003a080006d1cfae88230080667d0033688192094ea3f00002c838e082b3510009a88020c609b800041dc910000608016c30ad544801405ec4c004008126590019a4801882362c0006080069d007d40803693cc9c00080815cf100076c8022164280000e11b72400647dd8c40078,
  0x800fd10050548018080017f027d9c803008005b3002f6c80e80800175030dbc8032080096b150ad08346080023901f02c81e20877f4b0000408048081770100061080120813adb001f6c8052080008905e4b88062bc216c00305a0c94000a080292100285080120801115010b2480c008410710003848002080460300869880a0292c68005692cccc021c085e0550001fc80c007538c001608018d7042af8800620ca0c00fe111d700028080dbf7001da080200ac9a0000a02877c001a0800dc900359880760ab204000c4e4f4400967e7188004855e2e8018c080602f01698082ea0805fcf0082548004a5330c000e0808c0b00e0a880640802a830480c080200805623004a8080cc0b5cb8016c01f41000500278f00046099a1b900000c8012080025100834081400800dcd0116c0808e0a863c0140b165cc00660800b51004138802e52d58c004a0f0ad80006,
  0x8028db0423c8819008068ff00a8d8801808004eb0112f8801a0252a4001c092929b00000c802a07579800360edf24000e66be40006635bf0c001c74ebe4007a2b313800220804c7300363c801a08042f10005b0801c04bd6800920801ec7004e1c80060802443003b1882080815dd90001f8800e14bf9400820808cab00b95880180800c91049c9880800807b190016a880ac08006bb16e390810e0801307019d4c80e608026290539d8802a08f2ac0042ccc8b000de08002ef125d8c8376d21ae8000e0801f9100f19c800a08000fbd9b528803e5d6eec000408013c301104c80b0a500bc002e080007122e4088032636cbc0084080f23b000ddc801c36d4f4006c15eb4400420800305a2388881f20800f0d0574bc806c08005e72de7cc80a40cf844002406c1240084021eec00420809787010480803408006fd028fc88008080a53b007538800a0800829019a1c8050,
  0x80be07000594801a0e4848007e080010d0c1ebc800c0808ad10115cc80480807f390012bc801002259c00720800a49023d3080440800581220438802a08089390001dc817230bc70004408229eb00009880ee0804d290021fc80180801ab9116c34801a0834a150000c88102080be8d0005ec808408001017f9bbc80ea08005ab37fc8883be0800fef0228fc80740800fd3136ef4801e02db780028025548002c080a6ab0009e080600806a93004ee08088145dd0003647b824004a3229100084080c937002c48800a19ab4400180b6f4c000c2525c40032023fc8000a08011a5001f2c804a080883700602080420800d1f003ee4800c089eac004e0800445b07c28808208015cd002364801e08062ad00070883140801ab1023ec08142343dac0054a145c4008c42d2740012027898001201b79c0082080004703b790806c08002ab0169c880a40806d7b00083080f6080024100af5481e6,
  0x2932c00e863951c0050080fe8f000a84805a8b9b5801320854d7f00024481ce0827c6500009880c40a6230002008000130de2b0800a08003e512f3cc805a08395ed000258805008001330165f88046080010f8314a4802c080820900a34c80460800c77095d488050136778001c080b2490018008002080179f04d9ec802e7166a000489965d001e23e493403523a83a8006008005270081d88050080059304e4588124080004fce1f0082a808030bf000530801c080020900ff78803e0280940024261974005408013d91d827c804669af80000603bcc4003208470bf000490808208999400320805f090143c880340800241015540800c02d8b80092069ed402da0806fbb000450825408011fb36fe1880040ab7e000380800095080020901e31100401abc50000e04c98400ac2b02cc001208002875190488038086254b00014880847ca060000c0b96a8002e,
  0x81c00000c080187d21b7a8803808005cb02d0c8800a08064ab0114548026b09b4800040369f000843d2798008c0801e4916b2b0821608df6f700005c823a15c47001b407abf8001a0800a8b7c61cc803c0970c4500001480160806ca9000ab0800c08025d9067248804e080183b0070a48008080007f06ab4482a002080c000c081e71b00007c802e0800265006c488066080020b00e34c806e0801ad500f13080100812c8f00057080842a9f18001e059934000e0815073000170802e080006163dfbc8036213318000602367c0078080201d015d74800e0805125002a7080a808249f10001c085760803f8b002d1480040800b5705f4848024080004376ee04805a0800175076a70802a0ca14c000c0801a9301e15c8012082f4fd000240804209ab0c003c38fa0c001808016db0ca10480060800d133d780880209dc6780004cc66c0003629ea94001a3590e00058080abb90081f080aa,
  0x25bd7400123a0ae8002001b898004e084935500008c801808045d9000454801886648c00fc0800d8500d82c802a08193e70000d08094026598028e080b79500060c82360801de1005b408036378f74000a823140001203eb1400509660ac00660801b230899f0803a2d7c8c002408007f70bc664803208016690bdf70800a040d34008408403b10000b480300a0b01300000c83f608002dd04d5c8802408011a100be2080380801aff006b50801008000ef046230807a672d6c002408002bd0073f480841890ac004e097b4950000108016080c8930005dc8002092e40001e099a040096027a1801f006e9b8030e06c494000408000c1270b348008084ca7d000214801008033ad0006b4806e080dd15000268802897c7b80024080138b00e43080145582a8004c08000c701ae5080e655b3740174080c7f900100c8024a2fe6c008e080025703e8c881ec,
  0xc4034001803512c0024083a21700004c803082fa0c000c2c258c000a024c3000420801d0902295c80da080238f1087d8800a18b75400604a484c013e5bc7b80080080066502942880480831e4f000088800c0801bf70146208018ae2530004c1bf978003803b4e803d20e6bc4022693b898003647fde400b60824727000160807608006b917e2fc80024ecd1000a6080f56b0007bc800e080808d006d58807e06769c00180806db7000a6c804c0800d7900db9c802c08018e5079a8c801203dad8000a080486d006bf4808a03eee0000c01db680048051768003c08000a363f780802c07ebc8004628d9c400a408039e500812c801c080001708004a913c89d00200ba2d0f00000480e80800a8b007704810817eb9c0086080006d0d52b080a008003f10ae99081640c612802a41aade000a401b0680052080082300b964800c,
  0x800b4713122080ce0800dff04ec64806425f6d4008001f1ec00fa08000e510846880ec188ed000040803c11000858804209132c004e08000e3012978803808003fd1026b880220f813c00aa08008f9351340801c2006e8004e0848ff1000144808c080085f019864802808055b100f9e4817c0b822cb000004805425c694000676ead800240801bbf08b6108178080167514fbe080fe0800fb3051ca481184145dc00da0805123013b40831e82184c002828cbfc00023cdff00012d11e9c00040803ed7002124800608097150017e88036080aa1700084c807805003400f010569c0012039d080050676cd8000a7fbe340008080044500dcb480540801b2501eaf4806408007551eee8c80b00802f810788d4803008002ab080035b01aee50070080004f0800265211bb5003c08d757f00003c80d2bd6f7803de08002c500b6948260097a5c017208008ad3def1880180605880002,
  0x800409ceef30811248855c0002082c7a1000118802a080029307bd1c800a01f9e0006c080023305f1188062080357b00253c81960801b910010388290081e39b00020881d80801a3f070d588002087f5eb0000bc8042134980002808003471bd4108080080684b00487080f00807fcd0044b080705dd95000180800355140340801408023510012c88058080010d01bca88006027a8c005c01bf440034088b5402763d02900044080017b08001cd00bf69000c0805d170013f080ba1f3d14001608009eb179490802008d1bc9000070811e65c1cc0182034f7001f00800061080009d0edd5101b8ac774000040801145422ce8802c08042530171208022080094d6c7d94803803f49c0024351004007634e37800380282c8004801fb58001c08fc40000c0800923003c7880540800f6b007b0080500806db1001ba080400811f0b001260800c045a38011012278802fe08005cb00f90c8006,
  0x80940900024081a0306280000a08007730364bc80380800335154a5c805e058bc0006808004811dbf10800c0800d8b04c958802203a89c036208079c9000d90826a081f2ef0000d480ac08081af0001bc8024082cb7f000b7c802adb4068001e2b4ff4001a6a9558001002950800601fa56800365f74d4001a08000e3080016704c97900580e2f0800020800977013754805e080008b995f288024080006708000ef065d61000ec97d0c01020804b49031cc0805a0806c970093348006080009702240083220802303000834802002785c00521c7da8007809b501b000018800e4b496400100800277310eb4808a595428007a080946700deec812604539803d0b852880032241aec004608847e50000d8803c0fe0d00006030c3c00140804ffd03c604802a08004fd1c9da880280507780024c70530002c0263c800a008361b500013880c6080009706569481ee,
  0x8052db000394800a080a8d700c2a080062459ac005413152c00e603f76002040800923041068801041cc2800aa25468c012c080116947662c8144081badb000e8c80ae5d87c8010208d942d00006480a008028f70038048018080041911403c803808000bf02ce0c805e080085d619c38806cb54fd000a208010f301731c801802675400480801e4d1574948002084f1750003b880109138d8003c081f303000570804208111970015b480f810d7640028080743f01749c8026080052900370080704910a000a2138654019a0805491006de8821c064930037608083b1000a14801e0719580044080c4cf0018408042080108501162c80360801df9002e70801e086cee300009480162cc29800129ac62c003e08012c116adc880d008007bb01b9a8801430ce00004008002bd02fe80801408007eb0af4a880060433cc000408023d5010fd4801208001a302652080c808007ed01a3b080e8,
  0x809bcb0027ec809608006fd012ea8800424e7600006b721cc000c08005f30e59a480020806c350111f880120800a63560434801e019f4800780802e07000e6880160800dcd00342c803024dbfc00ce080032996ff80804658d76c006008138ef000c24803c080051b0bca9c80922bbc68001e05e4fc0040080052f840eac8032080406d00279880a01cfcf801e80803c6500a79880c4080161b2d2220807808021b3054cf080248216e8001a080016100bcfc803608430190000988100080007103289880260cc33cf00000480f6019ed004665ee354002603fc68002e08030d100114c802c03355c00280a9e9c0002080008b02ae908022080103d007d34800e082be6d000c70801008026cb0083d0809c08020ed059358803c08084770007808044bb6fb8002a3e137c00acae7adc003808124910000f481ba080025f3734588044921be00016080137b08e314801408008db0c65d4800c,
  0x8000c115a650801802cf4000200800083496100805a080c9af0001f48046080401b000b40802c040b68019004f698001201c7ac0038080015d080045d0275b501bc2fd2ec00e814abac02ba080066503609881fc0800071080009704a10142480814b7900083080ae0801a1109e564800c0805b9700a064801c09e59f300000c801e102558001808181a90000a8802a08001850b3184801e080022369e4a880120ec1fc003e0b145c3000008801c01b690000c01c308004a47c284002808002d700a0448020029dc400160804973000a38802a08bf99500006c806c0801f0f06ddf480b4279ce4002a080036d008760802c080f69b001648804c08047b1000750803008000ef080019100f9f1404402ce48003cbe5cd0000a084372100003c81d60a1ef001900803d7b00c5d080c0107670003c025e480026080013903e2c480820800281008598802c3ce9f0016c08785802b40800373012110801e,
  0x82c20f000b8c8064080c27b00063c802a080223100bfa0803803cd700018081bf29000080802e080006703609c80800465ec002e08050c903ae48809e0804bf1006a0c807e2b13900040051ed003c805fc800076080159b00c474842e08015970cbc9880100815c1300058880060801079000e4c800e092ba07000010801008005095e76d0800e080050b0078a4803c0f49cc007c0800823b69e2c802a080652f008070804e0a1454003e14052800d208107e700062c800c073dcc0042163388007e080077900c554803cc54d0c00642cedac0012080025f073f08803e08ac2df00002c802e080151f10d2e080c02c0be0004e08003ad9ed48c8050070184057a0800095283590800239b90c001c08026ef000cb480300b2d04001e0822625000348800c080310308b440800206f4f4000408030ef0025ec80b401c83c00b405217c00560803c71006e18805e669a740006,
  0x8c239f000054800610000b536ed18802a08064f1006534801a47c50000280800f435801d080180a1e80000214668c001208013f92d7a98801c7d442000440810d1b00410880180835753000388802e080072700333c803c03dac4003c5d4734005635d9b0004e080170f10f154802e0805dad0016c88006080046911094c80a804d8d40012080011b08001c10415c9001203bb74006607a0580020205b0800102dc5b80006080136d000edc809c08039af005d84800e0800bcb0029c880120ca54c000a918210001a2a6f1c0060c9911c00b80808acb001b54805459007c01460800a6301116884003377b8020053db980036080031d01266480040801f9d000e1c8026422bd8009a1b8b8c002408018e50ed4a4800e087e4df0000208010080035f2d5a008018080033d1514d0802602fd7c005211b260008c0e7178001c078c9000aa,
  0x800851103a64804808001fd54531c80b4080041b082884803c08000350800199057ef500268bbbf800040803a1f037c50801e080015b9727ec8014081d0710006d4802408c6ec002a0840c7b000050800c675988003a0802ec30a062c81f40811c0f00292c800c08189b30000c480accc68040030080356f002304801e08043a5000d508762080ac9d00105c803821fbfc00060800ad91c1cb0801008001af0bd5108018019da000180800cc76c1d108002019dfc003608023bf01804080061b4cfc008a080037300f5608096080eab30006c48024080afcf005e8480040ace32500000c8096476cb8000609b544001a0800a210c915880345c7390003808005090b25e0808205610c0024758db400140f8344004003db24000e523310001e080661d0013f4820a0800af30d1500815a0802a2f05ba048110d7aa9405320897c6f000048807e08000f1016dc4808c0801cf90040cc8006045c98000a,
  0x80032b018cb4802622f2400058061b30003e0800c5b013f4c80fa080014b01ad6080c00808d9b0103e0806008026dd02bda0800208001eb0206fc8046080017b5f6310802601e964019606dfc8001229fe5c007456d0bc014e08001eb08f5508168d23f600390d37f40006008119a70016808020086e141000040804887deb000420800f2504ad1c801e080052f1d9e3080e401da680016080c7630004ec8072081494b002e38808c080009d04f700805469891800040335d0000801acc000120801003053144801608026f5005370805c0f4408004e08011632d4eac800c080d783003e9c800c08049d3000a1c80ea4c85680022080127d020acc80080277540030094d91f00002c802a0800ceb0023508076080c0b30005f48042080006b03a920800e03481c007e0d67f80018080099b0b1ea8866c080013d08001af0cc40100165238b4002c08130af00214c8010080d397000ccc8054,
  0x80082102f43c801408001e706677c800a045f30000c01dcb80008a7a2080006080023b080035500647d00180809c9d00632c806601d74000a0945480012608080db0070a4819e08a378900004881e00800133070428816a535ad4003a08006110233108068080c4570001a081cc0a5cd8009205c464007205d880000c08010f30022b880880801837008598813e504924000c08016ed1a3b148002035540006402d048001a0812bbd00023c803608007b500f9288010080363701e2888056020284000605a280005a0808bf700ebdc805e0906165000030805635fc14000c3151840094185484013e08001a3063dc882f40800dab01344080ec5e01c80004c389a0002608000fb080028d0c8a7d00a00af194014c3a267400d28e3a9801b60800e4b09f3c480b2058f98002c08004e10436f0803a0f6b64002608001d3043fd080280800191cac560802a,
  0x800f9510ed708004116808000608001190c312c805c4287dc00066aba780018082997b00090882a60293ec00a008003730fa6a4808c06179c004e095278000c0802c39001f908612086926300002c802e0800af353985080de19c554003873eb9c001008062d700063c8038080201b026b9c800a08000c5062160804a080090706224c801c080074f055c8c8042082f7b30003308024582888001e080004f080035902d8dd000e0812c530001f080220800529002bec801e8883f0008408093ef0003d8802408002e3212be080a80801f49006a508018221ca0008c0802a2f00644880783bff08001c080006d116520803008015910f4f80802c30d808002e0fd734000e08000890800209188b11015408c6bb300001882a6080a0c900128483fe08000c5018140808211e92c0038ab035c003c0803e87014b3c80180506d4003a080883d0022b0800e080121d00a8dc804201c0700070080152b000bd08042,
  0x56e574001007b05400540802fdd00c264806e040d18037886fdf800a808009f5010e88802a0801327011bfc800c08178bb0000d480281afae4000c0800133080023b05eb9d00303253ec002a08b23390000c0803003e160006e087a01100007c801e0a1eb80076081316f000b0480183486e4003c0801607006714808008063430039048082080316700147080500800067080067f02fbd100121965f40030579bcc003608007133490a0800c0800b1100215880d6063a8c01a4029bec0042215a300044035a68003408039290004e080440ff8780060080026b01d2e881780825dc900049881da1db32c02ac08227a500006c80f608023b100891080500855def00007080660809589004de48054085083d0002a4801e30316000303a6940002e5b14fc00600802eb700078c80140d27240042082a8d10000c8805208004810082ec8026080f3410002f8803471d2a00008,
  0x15175400280800aa91b177c80021a5d90001c63b1d8001408043c700a030801c22bd98006c0806ff50004e08050080098988174082ac0800119080044901f529009684f6740010091854001e08036bb0031e0800c081ec3d000078802a08014210306848024acadcc005a08028f7008f5880cc080009d0b57a080b0080064d081b808162080017502b25c800a2a81480030080052f4785d8800e0803277001954801c0800b5132787c80064e2ad8009c080a04f0003f0801e33bcac002408010a500477c808c0803aeb013a2480ee0800dd538bfc8807e1be7cc0012a18c38001a06698c00042c5af40002054ba800540800e4b00941081fe0fc3c40112080098f00417080b008099290002b08118079380002408a0ed70000d8800ec8940400429cb798004022f518003808010c9001178829a08071c300026c8172083e15b0004b08048097b00007873b7500032,
  0x8087b300f9c880c608002810073348048080007f066d6c80247965440084080088306211c80341968fc00361dc268001a0801b41012e74803614ece801182a10f80374080085f323c8080a608016f70d476c81e001ad84001402470400040daf040026adc578003404d9d0001a646934001e08004e1021560834cbee2880044149b00002a024a6400700800c4100e6348014080059900467c801008529670000b480fc02f1e4003c703c2c00f80800f5900e54c80ee08ff2bf000018809808001d317f63880180fcb7800600197a8005e081538f0017f4806008001bb0800223050a3d0014083a7650000dc8036becd980072080454900160c82643e4824000a0801c3d0b4f788078081e137000ac8800e07243c007c084611b0001148048080884300f30c8054080045500543c802608015c5001ab0801c0805df10016f8801408004070bced083b80800805006600806e,
  0x6bd3c002c547f1c005433e25400241571fc004606241800140804f25000ce0809c02fa08007805a4d8002808001c1009d08806e08001b70177dc8030548b5400162d0780000208352e50002cc805a08026dd010288826e189dd401e60803e1d019aa08276bb263c003208010c12ccd10800430f288001a08007271ec56c80ac437e2c008c8e03240028080005302ea4c806e936418000c0800dd500356082041358a800b8023268004a08491d500020c80184b3adc002802e9ec00140843740010080063d027a2c804aadc1c8002e0800c91006954800e02e60000a83d83d0016ca49e68015c1999e000fc13a2f803960a6015300000c80381cbd34001608001a508001eb03d861013a0edbe400121099b800a8076e58001c7fe0c0009008000c70bb32080300802159015cc080a4,
  0x80078b497cc880180800d1f018de880060801e3d04a2b480520802363000ac8800c084971500024080600800ec301ae8080380847e3d000070801811e4e000e20819df9000bdc8012997a88030c080004f080021d072a2101b02da080011414db880012080ba550028ec803c0802acd0b84dc803e025940001c0800c5b00745880147b24a00048282fd0002a0800be10031fc806c8fe1d4030a080005908006c502f3710042080481d00078c801e0800407068f70804a0d8aac0054080075508127480120809c7f000550800408001a301a9e880140800d3d2e844080060e789c00305520d4001808006554a5a6c80660801b650167a8807ca9cda004ce71ac6c01c2063540005608004a90399148010079cd4000e080739300087880760800bf500252c80a208014590185e8804ab8c33c007e0aa458003a021abc0002080387101f1e0805808010e702ac9080020804faf01040c803c08024f7002e1c804c,
  0x800107049890802a04568400084b8c3c001e0aebf0006cb683b80046463eb4000e0801a2d0015b081c80826293000100802808005e7002cd080782cb5c0010a0870cf300007c8252082450b00074880463dacdc00020800c0b32c558805801da48006604ea5c003002fe8c004a17e2e800d899a8c80052080062f025a1c80266db8680016080088300d944800c081748900233480240845edb0000cc8018080346300b73c8038395c2c000a35008800ba0800c5f00e87480360d6938004807852800bc080eab90003408046065904001e081d80f0001f880362077ec000608171e5000300802a0800cc70cc3e4802c0943ac00460800e270076688042080066500d2b4846a6b07b0039c0ff908003a08000bf02340c804208971e30000c0800e1a204c0012550a00001c08005030097988054170fa0001201cee40062,
  0x42300006008002e70ac440812608001b7571c5c800e080483d012a2880462e13c4007a0800685415f28803a0801e4f0790d4802c143be40066080013911b040800a0800aa95cf694806201f288003a072aec0050080c4d30001f4801c535524001a081293b0000e881629cfcdc023404f0e401860801a21000b50800c08002571d8bb88036081e17b000464807cb0be84012caacf040098080002516976c810e07bd30007808b076d00002080f408010c9001788800208005cb002d14804069f27c001215177000065e1ebc005a080052768091080360800fb519d94c80068a1c08008404e9300036080061700690c8006080015104b9d8804a172b44000a080529d000cf082cc08000ad2399988106100006b07b84c80a856ef14016a030f88001c3552f0000237f52c003c085a7e500007480d808009490d32bc81d808000d307eb1c803e0933080094,
  0x815e210003e0801608001df0dc794806808a14790000ac80dc080329f03a98c805a0802777031e78803009c0d80014080013900ead0827c01fb880016080ca3900012c800e497a700030082619b0000b08010080774100a890800c080229f0007f8802a51b004003c20accc003e080585d007e5081b6080236307031c85500636240038080026900cc5c80100728640006080285b0057a8808404faa0001e09d852500000c8008080224f002e7c801e075aa80040019d880074080004715491082280a5ce0002402f128001009d533900001880320e49ac0006080013302c3f8800a080049302e194804e0809103000378802408024dd0876f08006080e43b00012c806608007550030d8801e028f74003e08001fd10b70081f2021b140178082726f00053480240800287038934800e08001bb0234c8814e08028ed007e8481280797e4014204e04801fe080395b001cd48096234e700018,
  0x53ef0c008a11ce700028080009508001193e85010008cea5b0000c77e1d800180800d6900eac8801e084a5690001dc801cbdb2d400422285700392034c7c045608013c30192a081e608021dd0006ac80103d9bb4001e097a580038446d58003a100008b04029c8084081a82b000ce4804808031c001a08075d90004e8802206917400305e7e1400141cc6040012080e3ff003a58800a046344003209b01a5000020801008000e310ae80800663108c00020802969002950801c0800a63002e6880625eb77c002a08000677bf8e080e80800043080008b036b71002a0820ba50000fc80a8b60214019808004cf05a654804408000f114240c8004080075701bb1c8740080015b068194802208086f5000ee8802601a6bc000c346a14001608010210056e8801a0df87c00180801a1704169c804204ec50001c0d6d280014024eb0001008006b90111f08068,
  0x2636080030080118d04ef2880480800b03004f888012020c6c00100840a87000204801e08000c10b14f880449789a000e2302a9c0074205354013e08008f90a1d5884c20edecc00b488f1bc00b808005a7003d5c80600800eef02abac801e02b7a0008a08003b900992480682067ac001608001c100dad08060188c10001808017cb0329a080140801ba70009c880065ecbbc002808042610019148090080048b00f81c80380823c6b0004c48076028020001e080acd900039c801a08004a900419080640802da10547388050071c08001208030ef000524802e02ce6800863c7894000c0803cdf00c6ec80ba080007f19933082a605ddb403ee0804b31014b3880567a9dec0004d5504c00cc080007157fc5480ea080046901e64880c8d99e88010c080003b080026b0891c100620417d400224a8428007e0807c49000b34801e8aac80000251ba1c000c,
  0xc5fd8017a08001610286c4801008006a3027c848006028ab8007208005650694448006080078d12b1d8800608005cb00774c804a0803565009e0880100800d0f018ee8801e08000f108cb2c801808022ed003bac803608132b5001260804203624c00300e0b5c009e08003130b414080400858c0001a3cdc64001c0802921010a6480fc080094311001c809024a2e400ba11eab8003208012b303ba4c8022059b20001a08119cb0003ac800a082c117000348802c01aa8001660255b4014c08448b7000374802208001f3080065b008119016a3cee0c004808d76c043e35631800180801723002ee8801c08002efa56810803c0803b0302956880da080033708004630158a500100564e4008608008a504f738800a083664003c172a9400060daa6000a4038a9800720c94fc0028028164010a03f6700010122f70001808000ef0da1c0807e08bbcc0056,
  0x36a1400032081e33b00036480421bb3680004078ab0001209ea1f300000c805608005db025400817e0918cf700003c8090080011917061c81ca053530001e080871f0024ac802411e45c000a080894d002718800e0813edd00179c803408002a101194c8062080036d004ed080d237031c0204080016702b56481f0083f03d00057c801a080065b4ac270801c02f9e800020803be104c9b4803a08001b10ae0008024080103d00838880380728f80004a632c00024081f26d000bb88078080010d437f88808c7412b00070080004908005170b37f10192080148d0029ac80aa5518b800240805b25000370803a083d3130003b4803e13ef20001c034488001ed8bd6c0024081619f0006e4801a08003fb013ab0809410000e9053478805c15ef50003003ad3001e67386bc00102d65040054080003b08000478263bd0018060fb4007416d96c013e0804d41001bc882d0080009708000df05f7b901b0,
  0x53ed7000ea080026b08003b301565502720376e8002a080689f000eec80280aa1cc008a3bd9c000020800017080025131ef3500727783d8004258d84c00360b2a4cd00000880960767540028080815f002c7c802cac2df4008208024f50787b0800e080e003000e14801605cdd8010a06690403fa08009850cc6c0800e08060730020b4808e021c48001809acfa100001880fc98bf2000860ac57c0226080259300a038807249fd4c000e0800fb5007bc8802e090173b000024800e08314690001f0801c3dc098000e08001bb02c4f480b808fc04014a02e3c8001403bb9000340802bf300b478803e080100300118c80120867841000028803c0803413024c7080f00805035006d10800c65276800b2080002f82710c805408447350002ac80080c3d4c014208002f908003b301c849007e0983dc011a080c0d3001488805a08000ef534f0c82420800cfb20dd708154020f580054,
  0x81319500033c808008002d7009e0c800a0800f0d432150802001e0d000480801b3b0045a080900804c8d000d0081cc081fb91000c18807a0800955012494800c080cedd00218c8024085425f00007480a2579c7000460801319014d0c803c1f1a6c006c080016708001e700dc2d001a531f400028a88d90002c090916900005881b40805bf1000bd080304c52100330080017f022e90825208e08d900006c803820d194001e0ffd600010080183511fe808006049f5c000e08243190000b8805408006a3006af0803608007c3018e8c801ea1ee6800640802821019ec0813e18a2cc00024610c00010080fa990002a08002790f7c003608001a30faa9080069cf11c0094080033b512544800208017cb003bd88016080008908001af2dd77d00140803dbb01f30c80120665800036225f3400d203d3f0003009988e7000010807e35de2403344632fc00de08004555d741080e40800b23654648803c,
  0x80085100889c80a80800cfb00835c801e94f1f8000c0801fd30dee80803a0800de700c74480260800a9f0026c08064080006b08000c135b129001409b0f0001606419400f2080101f3742c082620803703006fb4802c080028d04be2c802e54dd88020c10eb30004208000e9db9de4803003c854008a0b8f88005a0801813000bcc814208003c702460080480b0010004e02b4f4015e0850b5b00008880065d61e40048069adc000a08001a50a6e7880f219fe340042080019108001e709e90100040800175144618800808000c50983c880049784e00036080d97900057c80726ec97000247b598800780801a0300b3b88284080049d0b123080760800b0324615c804e0800b1103e92880960a076400380806f2f0040848024083217300051481d80e7e04007e0817995000138800c0800a8509e8e0806c0810cd30001f882120801073021604814e0801fe7005148812e081490f0007cc800a09d8a8008a,
  0x3c7bac007208000e90cdd788054080ba650030a08034080009507618880121720ec002c080463300115c807008009a320f5a4806808008e912fed4800408001250800269014fad001e080399b0050e880780825d110001c8801e08001a5174d2cc02a09cf0e50000188056080fd0d00422c800a08003f501dad880320992c8b00001480a856d2d4020e0351a8013202a7ec01a4080006b10bb34841445506400eadad03000060800cf70b25e4804e039768003e08000df0cc11c80367f6580000608019cf005284803c080010f1f6a7480060811bfd000190805a04964c00120806863000dd880420fcd1c00ba082860f0000a0801e37ef74000c019e64002e791f10003208003a1b3262480540801da70480ec80700800b291ba6a4802608016f701c568801299ed140018080047f00329c804c08002bd080040900ae9d000808001b700a8a4809cce2f4c001e0800737002e28805a08025ab002aa4803c080020903d5ec803c,
  0x4465080008818c98001608003ad00732c801208014a101e2e880b4080580f000cf0807a43777400120ebb38002a082e61f0007dc808a080159b002290809608016e10018dc8670081436f000b0480b6080176300e0f881200800bdd003368801e01bc740016080032b2077b080020715f4001c078684003008001cf023334806e080abfb007c888040061998002637e7dc0076080d20d0012c0808a080085155617c800208943ed000028800401cce00032080e0b9000a54806a08000f108c2f880620a8f8c001036858c001a080358d009830807608097d300db0c821c080038b01d3f480020837d030003e882a0147f88005808008c3205b48834a0801ae3004784808e01ff380018924fa800b009e498005a8d568c003a1bb67000140aa038000a0800493014724805a165ea00062080d1bd0080fc8016080026b0072308026080d82b000154802206f2a0001a,
  0x80028302c9b8804a0800b0300affc8028081744f0003e48066084405f000078801e17d39c000c0e4324000859810c000a080020901590080120c1f44004208e2180018080a9bb0001c8807a080064d008df4805429b6cc004008003e5006594801404e53c00cc080015d08001f30b3ffd002e5af57002ea48184400a6080072700b8b08044080fc4f000b4881a80b905800c6080017f01ffa480da119cf8000a36d73403540ba7d4000e1c35a000280807091000c90801a080247d004114805a810268000c0800185080041900cd11000608015c5002aec800aa3e39000360800653045b3480020811179002f00803c080218503b1b8809608005299dd3cc84ea05e638008a29fe1400264043480010080008908000df05212900ea01c0bc002008070a50131b4804608010910902b880481266480038075fb8002e39327c00320804d510006c880120809cbb000ed48016,
  0x4828c000a0809f890003308042a047fc00486f390c002a080096b02f898805020baa8004608009890fa3148032140468007e080134f0318c48018072f94000608024dd0014e08046080001d21ffb480b4028c14006e08003fb00383081360800b9b09993c86060800a9900c0a8810e080023b008a8480660806ee301b270808c081b0110008f880a615f744005c0808c8f00689c80a808210df00007c8028023afc001e1911480038081263b0034e880120805a5b001d0c803c0800815dbfb54800a02e7580020080cb59002a38801c081196f002220801e07689c003c080353300adc480260804eb3000fa0801802eb700006080281b000ab480183c368c00f48c28e4006e39ce30001e08077350037cc80225f40300062080051700a8ac83340800071025cec84a0080006d069524812c025fc40006262820000c79c6280064080010f0363c08006080258d000dec8006,
  0x8003cb01b204804204c158002602c7bc003408004bd002ea4800e972c6800060801a2f08d2fc82320801db3001848828a1aa40c036c5b724c001008002931cf7c4806e4dbc90001808035090016008046b9811c0024099864006259748800420814719000364801863efb400160800097039678804e0814bb1000174800608868bb000120802c6bed78006c080079f213a908040083ca030006308012095514005a94f5d8008a08002dd8e056c800e0800295080037100a01900420b5414001c02784c00140273dc008208022870057c0805a08097c300393c83e05f2774001c086fffb0000548534024d740008a00004001088db2c00068ad1d000300859fd1000090802c080017f00cb78800c08034570040a080128181a400300800f4d0402f48036099af3b000010802208041bf0006b4802c11084c007015438c00060800047080018519b7990002,
  0x8010a5055848806e380644003a9fe1a800740714e0004e08009437288c4817e08001070b53988086080035f00a9f4842408086ef0007d4803c0217a40018101a84000858d5cc001c0803d7900c48c80364bef58000611567400c20ae7a65000008801c12edf00050080295d0028f0804808005d101e92080ac080ada1000c188030039108007a0800c25001d2c81a82147340038080154900b40480128e919000120800cf10853cc801e08013f3010e5080160b0c1c02ae080090501b9388028b67c48005438c8b0005a080037719607483a4081d6b700084480600803c1f013f24802a0800d79001fa0800a080452b0044c480201958ec006a08001150800481010249002608002410107ec8046b8b420005009b5c0002e07a49c003c08026350a1b5c8026081719d0000e080c608e0e6f000014801e080010f08d8d880480827adb00032880d00512e800f008060530006188036,
  0xbb1c40042080012514c178800201a3740052296ac00038019c70001008008f55e4a30802c2593480042d96dfc00300800329164c6c80d808d1dc009c07e57406c608057c500a9008048080046326fa70803a0800c8304373480200803ba50193ac8094080cce500678c803c080480104113c801e0801247004320802c0801f990009b880840800d0301d480803a08024f500e4b480140ba9c9d000004802809c80400500809283000284803401f044000641e380001e066c9c005008001a3080021d0099ad00460800bcb1e8b3880800b8b68000a03c204008408003e506903c80c008005bf00b034808c08086090014e483be0801ac90314e88138020bc80080486548009a080002b17c3dc813a2ee6b00204080f96d0001488010080d34b000168807282c464001a639a700028028140004401be080006082a17b0004fc8004037b9c002a0955b0003c,
  0x801a89003b4c806205f72000220882c4b000084808cab8804001208019db026f208004080e87500013880920edc74002a0ce26000e25c8b9c003e0263e0000a08002a12f7e34806c01c314000208002778b835080a8080006b080006d145c6100dc0804b1f0007c8808c080061f146410820a085444028e08007cf0037608012080019950219c8076081116d000e10804e084018f00005480aa0829ca10003a0811408035330398a88040080385f016128801a0816097000554802807f5b4000e0b1349b00000880820806faf00048c802a0800161b4b7c0800c080e9e7001038800c080032b00b5b0800e18c604000a080222100216080143da63803e808006d3813588802a087e09b00012c801e0831327000168800231d44c0046558a68000609e4b7f00000c812608007f701713084041ac7c8000405472000180391b0008c022258002a083a0df00026c80289c408c0050084a1c0034,
  0x8187b70001cc802208003fd030ac880060534e400028aadf800940800295ad3220802a080020b1041848056080cd09003e2080280511b0002a080191b0058d48014043c9c000aa57f80001e0779ac019a108a1002aa04665c0050080045500c8fc800c3e3b0c004603eec8001208f9dc009e2a87f80040025d5800140808ac1011e30801e3ca994000a08007ed09b520806c5e8d3800081adcb80028080348b001f6881bc9900f0002c0513b80088d5b9b8003808007cd001c48805808001b102bc6880383912b801a4098650007c080018d08002f90127f902a20803445002cfc803a0800053080006117688100180800107ba02d0805a081c265000b4c801a0805441028f78805a0829b39000cbc80b271f73000b60abcd400dc32067c0264124194001208000e53d98c0805c0da668002a080fd2b00068c8024031dbc0064,
  0x40b68400e60800b1b189a18801e0811ef3000bec803008027af0abe8480060800a67c9c7408046187e0c001a0800239008300802224b214000c08000137e246c804431d2cc004c08047fb01716c8030080721100c02481d6080228700d14881ae051aec009c8d771c00fc08d259f00003c80621515b80018028c78003a08000bf080040903fe1d0044080037709069480362521700088157c8004500800071033d2080b4082dc1f0004c8802608006a30699748012080077901007880160800067025b0c801408d0a5d00001480184b454400720803d2d0010a080700ea9c002ca0800599002e44801a0fed5800308a9d48001808000c7063d888010080401b000a98801a08005035f329c804208009770197308054054548001e7cf744000402e8e400501847d4002274eec000020800cb90023a480ea70b02800e20800a670353c4848235632000900801f6713e8008012,
  0x80028d0123b4800606ae48001a0802ec3001db4806a0807c1b004fb0820a03863400420803023029ad8810e236bec000c084e3e30001a480d4080f56b003bcc8028054054001ac8c6c8005a1d36cc001808026cb000914804603085800920b14b40016080cbc3001068808c022ba000840abf30f00000880940800c77354b7081ee080013d08003e50488850060080017f01bb0c80780457f4001667636800d4080ba7d0001d0815408006df02bf388270cbcb08004815736800e002916800220802a250096fc802c0dd92c008a0809bb10087c880580820123000108810a041774010c080159b00161482643c61a4005a0825579000090801a080009505d6c4801e080064d0085c0800c0802263003428803a026fac005c080043f019aec801e52394000280808edb00b910807a133a9c009c1dd10c0136080078d002418815208258d900034c802422736c00dc,
  0x800e4b001254810a9d2830007808020c3002c60802a1b67fc005808003b3065e8c804a02a6c8024a0801acf14751c8014080003b1a5414803608015b500aae0800408977db000048803601c92c015e03dd5001aa084a10700004c809c08007ed001fac80940800493004d7c80669d50900056080025f01dc2c801cadbd4c0006080122b0252c080180822681000150814653b67c0240023f14004e0804a5d0006c88028080ea710010c8808408004b17cd850801ebff9dc00980800977007144803408004cf00453c803608003ad2660d080723fd3a400ba0800cc702e5d8800e715f3c00423d6e9800f40853d5300003083443da49800160800d0f07b1748014080125f00f5b480283f1b3c0044081215d000c8c80400801a510023348026080043f0045b08052080045d02efbc8084029dfc0026080438d0110d8801608009d9001bfc800802e604000c501e5c007c08000ad08001991a05450054,
  0x8009c7002a688004080009702f160801e1184dc003c0808759003a8c80c008010a3005b14802c08002650070dc8022080285d01fb9080c608003d10059c4804806351c009801c9c4024408086870049bc8176099190004808001370391c080283db3f000444a1608006a0805f57002cdc80120820f8900009081b6081a3570001a4801e080a8fd0001688072080aa9500066c80184f650c004a0554e00060c189e0000c0800043044908814e0dc58400cc08214510009e4807a08003ad05faa0801208016e10054dc802204d478000205658402160a2073500000880180800f59067dc88082080138b08a6cc8032080bc230002f081960800b11007c2c803e22b5c8001208585c700004480ca08005651092308110080c3650060508292080091d003174800c100004368616c8032080a76b000790808e3e730c003c0800d8564f704803c0ab497100000c80d202e9e0019e0d7454003e0c11380022,
  0x247e400240800907ab53ec802811d03c000803ecbc000a0827c05000270809c2a53e8001a0827b33000104802a4482b000161d75c400b05f927c02da080007103d3b0820a080d0e7000354816e49050002e808002412c067080c60806a4b0035348012026280002008025cf0463c08030080109d075ce0800c1f4758000408002e7006fc080060ce52c003208025e1049570801808000ad08000d30539e1001e1fefbc002e080074f007c38801208171f500095480560800977021ce880c44625d0005c0d4c08004e0bca3400120857f55000128800a1c812c00c808058d5015e6c80c00808f8d0003d484364b0678000c0820407001590804a0804c9300fa1c8240081af030000dc8228086982700004c8024080085f09013480060366080004080cd1f0016508018bedbe00042080bd6700015c806608090c5008bb0804a080083300326c807601e9f00006080dd89001efc806e,
  0x80d1ff00709080120802ac50054c48064460adc008603bc7800ae08001e708001eb02764500fa1b7908000c382c500020a6f93000480288a0007220f3ec01f608001eb1f1490847c080db850055d88060080079d003328804e087622b0000d480b20828337000078805c8affa000300800035079b808078080e8790036b080900800f4d0078b0801c0800529007f38800c080006d080010dc3a1a1003210add4001e080013903ba808028574d7000540d28280024080160f0d20c0806c0802479000b28801e08049030070a48098d39f4c00040937dcb00000c801a03e8c000f6035aac005a0b5360006408e11b700007881da034f140038258e24008a080550d0023e080f40d07e8043a082326900007c80cc0800d3f0050548018193aec00521000035534b288108023628002c18f0d0002808000f117682080060c660c003c0804e1702ef74800c0804327011454802c,
  0x8008056f6814801e0f3f70000a0801d9906417c801e9b9a60000c080a3ff004de8801a0801f67015d0c8004080127315e0c48060037bfc002a0800061401e3886a408f19e700005080e808b15c500006080f6b33d6c01e23df31000940816b7d001188801a0803cf10233e4802808026ef002ff4800e0e961800100800599024a388006080006139f1d48026bf729000280804897001aa0800e0edaac001e0800a7f003e68806601d2dc005408584c0018080003d082e04800a75c210007e08884d1000144810a080033d0065c080cc06e1380408080062b074ab8800c13b98000464e2b14001e080560b018378802a1447bc00b40461c402520ca57800480800c074143a88032999f4400280800047080004f3ceed500304b8f04001e4d509800a2080289f00f384800805c6a4003c11afac000a080064700cc18807e080004908002a12fc58d00123d6ae80014,
  0x9b640002a0801ddb025efc800c080158f05c9c4801e081621700091880500916e5b000038801e19165c0064965f7c004208000653b99d08036034524001a0800b150018b080480802a9701024080a076f080004e080092b0cd1f48036cc5928003820000057f8388c004095a00005a18b1840018a0e12c00024ca608000a080003540322480440ff9140126080f9cd001930802e170394002a08108af00168080780801253472c5080a43243e804740803001058d20800408009eb00595880c20800e4b0621a4806408006c55da464807e08008835283f080240206b800e40800511645300800c080034716e468804a08009550bb0cc805208004eb004830801e065874000c08055fd01e354801a03e45800be14460c002aa43058008a085d94002c1d4cc400580f8e44003008bfdd700006c804a08008292f556880127c4df4000a0377d00032,
  0x26060002a080241700206c809a0805e57004278800e136f5400420801feb177718802244bbe4000e080011522e758801c080050b04e66080a208000975c20a4805a0806efb00ae18803228f8f405ac0d330400100c3474006e0b9e1000a09fa650009008a9d4b000030803601ff5c01441014b400080800067080064d0452550084080b05100317c8006080258d0f0e08807c5721c000c0080092f22cbc08018080041b03b4308020080074b1ebbd08066356d4c0046080132d1453c8803c080076d15c7808006080018d011484802a080042705cee0800808005031a03308010071850005663941c0040081d30b00183c803608021950013c880a20b8e840086a81b88025c044fd000063cb2bc0008080668b003fc4803008001c9019d84814a0db4c000540803d6f008df8845034be48002208007e111ca6c8060080706300027c8096aa4af800600803fe9010b788024,
  0x22e6b40014da9024000c0800059029c5c80120801511002470803c0838dd70000f8816c15816000b00800cb306b18080343034c80054080bac10072308038080094d181000802a081b6a9000214801208121570004888052545724002437e0cc0068081cce50001b4802a29b59800240803a1300073080820807f19000834803e085f4c70000d0808a2b7c6c005208000b5080014b095929006608014cb13a5a4818e0d7db0031c0800161c196c880420705fc04820f71f00054080155f269ac88010081b1010007388014088cb7b000020802808008e901ab50800c08727b1000078800e249df4006a3125b8005a08054f70015cc8008785d4400540803e77002e9480120808491002cd8800c150f200064021c180042080085d01b4ec802a08011830111c080140965cd70000288072571934001c22b66c00021c6c78007e080017b9eb2f480120800427012ba8809a3001a40182,
  0x1f290c0006080012508004d50366a9003c48b6d00090084a62f0003f0800c036fd8005405e230009e08043f900f9a4809408001c10edabc81b884a7ec011208d3df5000048801e04a28c004408002dd00a3e4805a61336000c4080025f1eb4d8809c2b8de0001a0809ba700017c8028019f14002c08002950800935005e05002e080745d00214880840800233063a2080140850d97000058805201c98c012608a1f8d0000d881b0080321d0058988002c7c5bc0042088775b000020800608003a90478948126080013308a9b8805e080ff2b00135c806e0800095080016f09a6710006080769f000a7c80161467480032080091d740af48028082349d000fb480269ce4e8004c0819777000ae0800e08029e900264480de7b04a80028038b0801580800b5102f48880c4cd44c0006601e00c010e63c28804a40813d830004b0800c07321800440ef150001e08105850003d48018080101f003f0480b8,
  0xd118e0004005b62000442c67f8005a0805d4700a7448354080b0cf0079ac80b2080128f000e88805c1438a0001255fe4c0066080007f02f470800a080a7d100795c802408001390800313068245000208006d9084fd080b208d77a1000024800c1e7c7400d2040650000205fc240010080595d000bdc806e881c900040080134f06eb50804e038c340078080ef93004e0c80543a75d4013284fa08012c0198c000260802db3015584805a01f6c000101c15200024664ba800540802a250203d0801e080362300ae6c80180800bb98f0ed4806808013df015cc4801e084ff93000218802e082c1bb00006c82522fda6800f802bfe80418b8bd080014a6f030000c12e5a8000c0808f53003040802e0bcd9c0056080e3c9000908810c080d23b00042080204f232000300838389000080803c5f6728004263529c0010093a6450000248018,
  0x801aab00280c827cbaf4f4034839cb7400060803ae10090c8802e0846fc008a4d2de800060802c590005ac80d8907af400d408001fd080024b01b9950046080136d088d288026080dd390033f4800a30f048004a0857ae700016c809c0819945000d348052080013d1191488012080808f00099c805008008e10844f4816c03ae0c003008003771d8e6c800608017ff0315c0800c08001df0a2be8805a02e5540050086dea1000104818a08000e5010bc080440800b3f32d2d8844a08001cf01627481ce4bfd18006a08005652b1a5480320801a6b002570807808103e5000ee0802208002f50226a4804e0589800068036b30001208233290000ac80060822b59000080804003ff00001e08011fb00b1248048080008b08001df0d9d050018c2d9b40072232fe0006204522c002203c1f800420800509275b148062080082301ae10804c5f8848019a080438b000e14817207bf60015808001cf691df08168,
  0x677b6c001e08003d70261c8800a0800445085a9480020802e1908c3e0805a0342140024080138700125c803608011e7114208800a71270400380801d2100d55c803006220400101c58ac00140800db728cbc480900812eed00092c81ce702790007809c86000188c01d000b2080135d0aa4fc801e06f5d0008c1cebd80094080006b3cbc70805408000f1bbada8805a4cf49400680507dc00a00800a7b2ec824847608007bb0130d88004081aa71001110806008000ad07959080b63bbb340052d4a6600024084e103000078802a97e204007807be0401d406c1ec0008080095f005f748054882e2400460858d39000198800c01a790005409dfc6f00001880720f30b400c612f4f8002c0557e0001e039004001802ade4002a0831631000460806607391c0078080075701e0a4801608092ad0013c88074087f61900005080a2,
  0x13814c00060950e0000c082791f0002a880b409f9200046080006d51893480200c73b4000a0801127001d4080240802605015a3880020d8eb40012081f733000830803c1ecb380004062eb0003e0800bcf01799c80180822ced0000f48190144b4c002a06789001f2af1ebc02c0080040f09a82c80a009a64df00000c80260e18c000820800059257fc48032080238300cff8800a0802c09000834803c080bcf3004254800e08008272299f0804e0860e4016e03c9b801780397f800b00800ddb068768800c8fc3300084b5f058003c076a5000f4089ad4b000018815629dd4400846600cc00140800125080042d01e635001609852000140aaf18009608003d10520348004da5344002a59c6d00014030db8005e080265901e5ac804a0585b8002808000bf080013303292905a608032a700413480cc10ed74004a1f0850001e,
  0xcda94401e01222f4000608000f1080030501ad390004080023b3f5e2080180b85f0007a7fb9bc00221d18880036080074b054dd4801808013692f7dec80060a73d000540801e89000858800c082790b0003308284080013703e5888240080130d117118800618868400340f18b400ba01c2600128bbf450009c080187d001fb8829210be4c001e046f68001e080f8b70000e4802a080000d740b08806277e32400785b10ec003c88564c00340804eaf000564801208074b101647080b0080095f1c0670801001ca70006e0806c3100d03480780805803000f8c80300803f7d02561c80340f4164003019340400360800f4d0184b0804e0802629047b44821008040870197dc80c002eeb40008080d69d000b6c8028080123700c8f480184f56fc00320800493005c60803c083da5d000058804c0d3e9003180398a001f20eb91401da080316d061188806e,
  0x6e81f402ba0800b65010a68803a0a6e9c000208000a705c4e0800a0804f3f0005648032b821a8001608015c11e2334803808003773b5a44802806ab54007801bf2400140805957002f54816c08093550001d481f2192558001408001d30800241008d41007605c91c005a0800d2b122b208056bb477c00723aee50001eb0e0cc001005694c002c061d6c000617d0d00058085efa30000608348081a500032148a74009408010a551390c800e082c9330000588046100018d00edcc800e08006f11535c08150080078d00e7a0806a03528c0350080394101738480663d46e00018080f48b000fb080240827f8001c08027d10091b0800c08258a30007f880029547840048080179f001f1c800a08016e5274b90803c022a2800ec081aa5300046080300800f5301354080820acb3c004213ba0800780205c800360610a4001a0d01a8023a,
  0x8005290800751003e7101ce08004eb004c8c801a080017b00d1608018038ad0009408047fb0166f8806c020c1000080804d830040a0804608004256a5a4480180800ac13e975480260b7cc800480800ae500e9788012165544004e0802d3b0006088004080001108000ef399601000206008c00940ea95400080803cbf02cd9482200800af10646ec80ce08a2a070000c8805432b1c00090080134f0996e08010a935000036091add900002480600803fdd00039c800e3d9c8800283c1c38045213335402e008001f30482c480200805093002df480060e4e98007008015d7002e68801e13acf400180802f2909960c800e08055a9002290802804f50000060811c0f0031448006081541f0007f88026081d39300118c80660816bfb00019080180cbba000404982a0006e080490300b984802208023bf058800805a08739bd000174803208121b1000308804e084f51d00006480040eb1640074296d6400e8,
  0x8005d10032dc8096080169f000ca88072080607300090c802c082aec004209b1c8002e08007eb0384b4802008000ad0800883014bb500be086a8d7000060807e081bf130000cc803808030cb019fac80a00801edd01455c802408013430010a480440806943009d2480220810c19000a2080a8118410004e09d54a500000c802c08102590000ec803a0804783009a38805a1d3f1c018e080156706839880be1eae0c02b41bca9c01b03f2cec001663c4f80060d229b80086105c040090080021d08005d5010c4d0082034c68000208008f59fb30c8036043e38019eaf4cb400041dbd4c00a808017ff0122dc804808008e15f1e94806e0b79680010047d4800242e28a0001a05e6dc003008003e5040ffc806a173808012008006471fcfc880d80817279000198802402d0c0006270301c02620806c290022f880de0397d4003c09e5740062081436f000c408028,
  0x148b4800b40818c65000e708042080098f1741ec802c081800d001afc8016080017f01cae880c00806ff10015d881c80edb88012c080055d058380837e0805a1f00bdfc80fc08063050002f4800e080049300467080040d0a28006ca8ce1000141e2e18000a080341b0047f48044092fb3f00001c801e0a6c6ad000010802a092fa9f00001480780804819027b3c8016080043f0158a080440802b6906c18880040219900086082ca1d000364801e08136b10002188024080107b0274008090064760003c080009507e0f880420800de706010c803608030df00d10880520319d40090345e34006e54555800364f8ee40018112f7c0006080794b013990802408123d900308880120cf2e406242bd3cc024014b75c001e0800649011bc0801e080309100a0dc8028024504005408005c90de27c8018021d140050080175d00f664805e081d08100060080240800071cffb88800606cf240024,
  0x146bd0000c08e596f0000388058080263b01afb8800202efdc034ea3fbe8017808011ef008ce880e00807d53000ad880fc08001cd08002e3009b01006c23fa38022c080017f00f63081143d52e800026c904c001cd90e54002a080060d010c68806e0c404c004608b8603000030800208000a308000a70769fd001c0800b8903f1a48030080043f0047048030080af750002c4803866a6f4002219b000005c04c2e8005a0800b3f0dc474801c0800d7982fcec8380080024b00ef54824008003770314d48186080005904c13080de0c17a2d0000048010049a04005c040aec00160803367060e70800c080023918370880cc0851215000060800608002594b374480240803ee7017b74801e0811365000690803c306768002c080096ba3fa00800619490c0004081387300048c802c080023bca5c648034080000dd3f7ac811602110000240538d80078054188001008000a303d158802a2f05d4007e,
  0x80044904547480182741dc0056c4da5800180801d9f045fc8802e17cc34003e01a8100012080e5210009f480600818e290016c48012080a105003c08800c087684700007080360c8533b000004800408021e90c18b480120800e7501993880120801d6905a2f4800608003f5059568802c4280f00018499880001c080049d1371a8818624291c00b408006ad035fac804a08077e900de4085da083e31500063c8084080079f0c8a9c801408005a70ba0c48012d2443800120800a1302501c809a080009508001b7035e21001a043c4c004e0f15500006080d6a500081480780800a8b002d04800408006559332f4803802e5ec0018b3909c00be46e270000c08008ad0075a8802c083ddb7000080800a08005770041048056080062b01dec080a806b690000619e374003a08019a900369080020963d1d00001c8042080b26d000758803a0804c0700072c80061108f800780f2ce8005408006490b9b508020,
  0x80730d003eac806e0800115061840804e080410b00b4f4803c0804fdb001c6c806a0800821002a78805c080062f0290e080d287869c00544ea9f4001008007d30a80fc80682e7c44004e2b8f38006c0800ae700c0d0803026c1d0008e080085f10cd0482760a0c0803c859f548008408069650228d0803c08212ab000a2880040820545001410809608016bd0178bc801208001df0166e08050082d39b000400800a089fd0100006c804e9181b0004e08005030db4a48038035c7400186082340018064ae401aa0800443053ad0807215874c008208023a700076880060809f7300033c8086080184d028e508048080003d097f008006094543b000014807809c041d0000148336117b0800a611c814001e080002b05f850803c080d6e10002b88014081a6b9000110802426205800223ca194002c08b430500001c80b47ea024004608008e902c9b880302aa5a80390081cc510003a88222,
  0x8006cd02d89c8046080c9b5007ba8802605b25c00360810d230032c080468d18fc004a08029690794208016080036d00c15c802a082bd29000060802002a820004e37ee3c01aa0805179002950806a080162500215480181407fc0006080b2c3006060806e0ad9140010080010d049d7c804e08031c70735d880060680f40092c5c2b8001c07536000420f9504001403548c00220801e710008d0804a0806fe90002d480480374a4009461be64006005c55c002a0800ab5003390819a293b3c001c07b7a4001a8babd00024078c0800ca080824f0005f4806008007510037d4805a0804c010019e084aa099e61d00000c80ba90c7c8002445249000780800293093420801a09adbc002a08000bf02c438801202de7400220800025080025907bb710042b4f4ec005c08044a5008c5c805a12bfc00042080008944f42c80060804ffd0214f0800a,
  0x800cfb0288408018080008924b230800c0814a95000c08805a08000e5171d1c8274aecbdc029a0800a99afed68802c8f9ff0000619101400402bc67400061316e80042080008b01cb9c806e01d9980022124464000832ae2c0010080446f000ffc816e0800ef902b39880082dfb08003a55b41400441f961c007c8b1d5400c00e6a24011c080046901b0f480346aaff4012e0818f3b0002d8801236f3940018080157d10ab7c800a0563a00080080ce2f0006a08046066054034a0800923002d8080a0744e400164080108704e9f880160802f5700b0c480141a83cc004e01ec58009408000b3093d20800c081b331001608802007f5b800a808007736eaa28805813360800543190e00014086e2f10000b8802e0ac4c4002a0803275002328808636451c00763a137005e45468480066059404003c,
  0x800f43007f8c805c05f44c003008001910800283038e4d000671b83800dca3df10000808c3cd7000020802a7ffebc004208029ab00183880485410180042080179b0025f4802852349400680cbca33000004800c080046300695c802e08111350001e08012059db4003808009eb001b8c801c09a03d700000c808c0800cc7014edc82b0080090500560480fe3758e001d206f2ac008a0803e0f0012d8836c721e300062036724000608006d31802c08004080bd950001388050057f6800660800b6500b56480d808003d1007c4c8004063ec400240806bbd015c0c80e008042b500109480180801c8b0a1f7480241c1084009a080018d034020803c0cd2180054080014b4aa6c0801e01f62c002a081215d00027080083081200012080370700850c805a08008831ebe2880c6087b46100002c812cc8acd401f04b7fec00ea080ad5f0001b0800e3937ac001c08012730016bc800e,
  0x38c6803ca080563903104480326f39a0003a084921300006c80200800407080049d007745001008002654eebd4800c278c1c00260800e71003818801c08000df031d10806008001af0b4db080082d23600016102324000808dfba300001c803a1d2d10000809a02a5000020800a6464ac002a08137530004388032080002b0c3794801209bd6e100001080fc08071fb00e588801c0804735001ec0805401db0800140800a99003590805808006a113614080e609a703d000014806c080f50b0002ec80540802417001514801c0807f1300f834808008d754300007c8046081444f000f308042081a23f000e1c8006080061103732080184226d00042080023b01f3ec80200800b1101227480420800985003a88816c3c66f004e0034e900018793c200012080ba4100843c802a046d580128080188f198688801208013d916c714803c08003d7009ea4803c079afc0036555368000c081bf73001d0080100800047045060808a,
  0x96a5a8045208261df0006dc80c408327e3000774827c080007104b4ec80d2080015b00d02080084a177000520800191013e84800e3028d000180be9a000047b1608002608059ff000a3c804e024e30000606d33c00949b7c84003e0db080005820ccd000080801e4d0b4dc0801802ec900012080207d01aac4804c2c820c002cc9dbec00100806a370043ec837e08ab157000060819a0c796a700000480e808089270008c4802c080067f01b82c8010080013d03542480fe08008a501de78808e08014a110c0d480aa791b4800308177a800060726f4014e0801d1b00bcd080aa0807577001de4800c0801afb07185480580a758c003e1bbbd8003608001f312cf4c800408996400020831c510000a0809437d388001e0800071080008b042bdd00842235e400320800eef14c0308016080036d153d2c80660805b3d01a6e8800606057c00440b107c0696,
  0x8005ab07f8cc8060080a4630004ec803c100002908000ad085df5002c0a4b4c000427660c005c02b37c016c0806785013be4805a0801ce1003b70800606f3240032bd3940004608260ad000e4c800e01a5e800060806b270002e4801e33455000341a62c8006008065a5009918811c08001af00899081c8c63da0000408026f5000738805a08079d9005d9c808406a8840102032ef8008c08001df02480082d634bf7c035e073cf8001808031090136988012080715d007fec802608012230012e8803608000b30800293018aad002202d2e80018080022301b0488026080157f047dec801e08024a108359080eabc82c4000a080137b003df880300803fcd013a28800806105800580806f11000498816808030ef0391f880200800049080006b1af249001e08002a10fc10c801e019f00002a080026508003c70067dd001e04253000341e4e180018080112d017bc880900ddcb8000c1ac0a0015c,
  0x131d3c0048086f3710000cc80c6037bc00204291b880186082924f000bc481926128580020080f2770008d88010080402b000f48800208023ef090ca480160800ec30bfd4880800803853060928802a836fd400de0fe4f801a4058fa0003001d4400030039760004640a7cc005c087755700003480ee080f21b00564080e6080098900175c804e0801d7b018668802e0803ca7028d1c804e08ac60000c08359801d00a280801ae048a8c0060bb70f40086080082100880082e608003134129a4800c02eb84000608011a7000f3080140ec5d8004008064a300667880260800a75030ee4803408250d9000cfc804e110328001208000e306b3c480c808606c004c08081a70026c4805608008f50303e08072081bee700021480120b397800fc080003d204560804608240a10006248078080554f000c8480da0801dd7000c10834e0800445a877b4829a08006df007f60800a,
  0x801b7f00150c806e0800cbb0026f0817808004190800517004f2102ac0802fed01a41880144a3060000c2ce408002a08ecf400880807b5f0046748006d2b35800da21e284005814f33400020818a7b0001708024083e0f50004a880422992b40004237edc003ec666a0005e04a73c0030094b0c0038860554002a08002c501d740803008010f30420a0801e0878be300003480220801b590010208008463390002a26b10c01c80803079000a84802409593c00960356780054080f791000c1081e02af9d0001e0800de50012f4806408001a302e0148048080009708001671867bd004439eb84009c4210cc006c13e70c04420800a8500e9a08030c76c8000120745bc0024080244300b154801403ce3c00120809c5f000658803a2e02fc002cc3574c00069735b0003a13adfc000c08002a10dc62c80320800199080021d0c1c010052,
  0x8005e7006d8080020809e0b0003c480ae08010870a5b208006080028d00598480ba9b88e0001208060230189648042080049d004478802ec8850c004408073c9000cdc801e08363f100009885a408006c50569d080080bd38000040a50d80018a03998000c080074b00da70819a080114700dafc8036080170f01141080ba08273f500035c811a08044f90007488058082960b000708803ece1844004e08001f7469a6080ee0807beb0020c480907223340002248e6000b40866e05000038800421e55000320338e400f0080d825000134817eaf18b0015801afc000b867aeb0003603ec7c0012176c40004a16e1ac00402a7dac004808000599b8c8c802a0809c2f00079880f0080332b002a48815c080555b000ff083480800449065d60805c020678001201cf34001c0803b9b03d17c805008022b705219c801808036070016848030082be19000064803c9b9524001c,
  0x80602f0057c8802ebaaf14002c3827fc00cc14074c00e2034458026c16e7300066092a7c001cd5a80c010aa7f2b8016c0b6100000e080dc51001fac800c02b094007660246000240825ca30009a8800c0800529007080802a080357d002004801e6c2a3000560800fd1006afc800c080458f00427c800a0802e93001d8880260198c400343e75c4006e08013af09341881246c3fc004ca03f8240034080130d2bd4b4808608c99a300003880181434b8006a16dcf4000e0804c4b025ce8801ed2fd64002867707c001e31d310005c080035510ec5881241609b00260187c70002a08063e9001ae4801695955000080815061002f00804c02d0180060dbbec800240801091001c2080300800427006f008420080398300174080968cf7cc003c080010d080011902dc3d001a082c4d1000c08801e02d67c0016,
  0x46eb80012080116f0035d4802208002dd0051c0819a1ef3440024080144d1c127c818608016eb02dc0881c2080032903005c8244087a53300003c8020057bec002453185c003408018d700ac44801e08001c10800257014a0100266a47ac000c082bf40022579d08002c080999b001700810862249000a84bfaa0008ad510fc000a734aa80024022e9000180808b0d005400800c0802fe70117d8804e0800f670072fc802403dfec000e08000531684b8801008022b700220880600800a638fbf3880ea080070900383480f0314784002c656fb400f411a45c036c083554f00078c81aa0800f534b19f880260800449076d1480462602b0003805c5a0000c0b04c800300801c8109dd6880c00812247001bf8806c0465700006a3c04c00a608002f924c7c8801e86e2b4000e0801d530dee60806c087ef23000038817e08001f308abdc811408084af0025bc8026,
  0x8009c70165788014080010d080019101b6a101ba180001715cffc826a08121c10001f8803c0868a7700006081b80d9450002a083a285000154802a080035b01b488801e3ffb5c00d802b9c400de0800029080009708aca1001608001b700b60480a2080021d020250801808000430800059201d81002c08005030d7ea880280800a99001ed8805a08032c90466ec8020072634000608038c5039698801ea4bfb400ca09c6180074080887b001420800a0800293070734802a080366b0039a8806c08026ef0314a0814611701c0310080500300f77483060800b4771ec6880020412b40004080018d080050300f09d005c08cb83900008c800408007e13395c4800608030790258f0800e086362b000074806ca3b34c000a0804eaf0389e8804207d78400061b4cc8001e08041cb00e4e4804202ff5800320803d9d004c54806601fe5800345612a00006080021d7357bc8036562fc801a0080af430034a880160814ac10006248092081574f0000f88018,
  0x2b87400220804bdd000a08800c0800053196e00811c080017f02b3d880180800fa7005f9880660801b37007abc8078080688700213480f40833e4d00008482840846a400606657d4000a90b838008c081e03b00010080ee080136d00114c819a01b110005208003f5bb3d7c8030080051503054c801a08003cb3945f881c615c474024002ea34000e08014e31223f0805267ee1c0080080181d03c9348024080095f03e48c800c08017230125fc80180802e2500182c8004080191b004854800c64a334002a400ba8005c0801433005fb0805a0801237000ebc80a60801c4f0519f0817c7be788019e08001eb063e8c81f208388db0002c880160800ddb00c69c801e0805a7f003db0805008008bf003b908022080045d18cffc804808004558670cc80f020d30c0314080946300454480048b629c00560807fb50015808028036630002c3bf0980010175008000e08010a5003754801601c4100054,
  0x10000bf6251088052080075100429c809e1117b8003008004cd0ad18881fc3a3b6000e60803071007d248006019748007808010a3005ab8806005fbb8000c0814f3b00010080240222f80042080044531c864801c10edec00240aee94001a080026b00cb808072023a2c007c25f4ac0084054e04008008086630002d4818c01dffc00e82594dc002c47e84c0258287e1c0024080771d01075c8012219c40000426a19800c00800335027f788024026bb0001208016db00660c801874054400804aef0c001c08008dbbde3c4801a0807b710011b081020800aa9c4e5fc81540351e4011403984c000e080adff0002c081660808509000c6c846a0801d1b0096a080900dc400000408018b9004e18800cc0daa0001e080ddab001554801808003010052d480080805fc500031c803a40d67000180800935013d40801a9c82cc0018,
  0x800907067914800e5dd0f0004c9443580086080005308000c702d1b5006a0800be901fde8801813249800140805125007880801c26fc28000c08000b3023d908026286e8c0018080922f000cdc80a6080014b08001b116942900020572bc008a0802c0f0007308232d71e7c0030080b69f003d2c803c080387100099c81585388140058080008303efac80300800a3d003084813a0800a7b001be081a80800af308ec5081b008035d50013b0800e08b914300001c804609cb880026538c94001c080224f00d4948086042c580006080013d0beba4801e08000970800527024d11004031f8900038157340003008003730d9ae080100a8540016802aa50043241a62400180803229000dec80c8021bd4002408003fb02e034801002d41400560801d63000a788054201b30000a080022d063da48050425cb4003a2e615800481854780014025cd000120cbbb8d000004805a,
  0x8000a708004cd02619d003c1be0f40020081ee110001c4804225db6000286728d0001e04c8840054b85ce4002008b7b8100007c804e0261700076080040981287480120197400006c8cdcc000e080013318ccf8800c3aca0000c00809af7005d8080101688a000480800859004830803c2332c801100252b80070025d8800320a8c4400fa08001b113f20081e6088644001e676c6800300802947061278806e02e2ec01d883b47c011008026590ead8480120800c0b0048f8803a30845400600802029009b1c81980800295034ca4812e081c1d10000b880600568d80016080092b2faf84809e08003fd0047e080480fd090000a08023f30305648074080340102fe9480280800ac108bee4801a08001150a7cf0803072d970004211fe9c001001bf84011407e6e4011601b5980312213b1400ba08000ad0231e0803a,
  0x72398002e4de0d40192080024101d80880260805d650015ac8028080026506dc5c80cc080100f009924803008001c10726b48014310d44002a080122b049748801c080a111000f008018080004f0d1c7080140b969800300801021049f18804608020fb02478c802608d59000120e93e400709bcf94001808044510253a4805a090ab8d000018827066df68006e0509d40174cbc88400a8080202700103c8444025c24005a0883c27000028800c080051100f7408016218db400d8080438d046e9c801e0804d59001158805a9e532c002a0803be1001aa0800608065f300833480560a3f28001e01bfd40018d8b16400fc092d1dd00001480520263a000200801b2f002c2080a00800515002e20805608014c00220800b2d07db5080060853ccb0000b48030080057701b62480ea46c5f003860805707030d34814a0800dc710069082040809cfd001ce881200806c9b0009b88016,
  0x6c59f4004e080658f00e808801808042cb000d08804208140590000b4803203e5300016080026598fbec801402d674000a19948800448dda60007208007791aebac80ba08007e100db3882e2090509700002c814208001fd19f8c0812c0a543800300800cbb429858808c021850001e08008cb070dfc8022091a1002f4419ce80024080285b02b8c0803801a9f000180dbc20000a0ac207500000c80da0ac52800300800d030052a880ae0805bf3004c0c804208021dd0007a8802843b40800b4080007186ef20808008093c700296080d21d8ec400540ec9e4003008014e3001edc8048080f7630008bc8096080521b00e638803a08052c300030c80681257a400a008075f500090c804a0800305025e2080400800053041760803c08002ef04789880b60bcd073000004805a482618004208002c51805ec80661907380154080059304cdd081b608003d10800709003d2d02de08162230003888030,
  0xa4f7c000208dbf430000508016036f0c00380801ca5000e54800608010250078e8800a0800655a97f1c80565596780052154aac008a080890b0013b0831a0fe234005a0800f4d0dd3788384080089f58378080a80801d7d001d90806c0849af50000c8805e0269ac001208001fd08002e7009bb9009c4beac0004251ea24002c01b4e40054d349a4008208009d93a5d08805a08014e700390c801208025930781e0803638b7dc006c08013bb023274807408c59a700001c802a0777e000ee0444fc00020800f3100de80802808001cf09de90808a0cb1e4039008001f701d394802608021fb139df080c4396f78006c08002955a2250802008068ff0022d080cc084b1b100005880b4c11b300066080353b0012ac81cc02c5ec01760807859000c40801c080489700073880264b3e6c001e08006f701220080721dd5540022031fc8000e3781cc003c01cfb400a0,
  0x800107086220805008004e15ccbc0804e0800c830472dc8034080413502717480240872e7d0001a48026b08e880048080107b057f08805209a53c0096128e6800240800827004980800208002ef1f49ec800c03920c004608011f52a3288811018de9800242a49f000180803c85000a40803001976000600413e000ba087002d0000f4803a0800c5f5a16c88044828bb001480dc260032c273d280252b2b7340004080038b89528480c04edfa40026667250001608024a1004d9480620801b37090e60802e0806a91002334801e75d7b8002404a880009e02459c0048083c84001e05886800340800251033e70809608049b500f2f48008d3c44400220804d83004d108068080006b0235c080160800133080013d00ea25003e080010106075880e4a4bc3000341bfb2800a208004071a78dc8032039340008208006df1eb1b4802608009ef300d30802e,
  0x9d1734002e081b551000af88032080004311a3c4802802c6940060b3c0c4002608255070005d8803008980bd000028800c169f00000aa1cacc001408109c9001d1480e8080351d06ccfc80d802c7cc00365580a80008019828006c0802077003f70806c0806fd70006e8801801d2580058120e580032584b0c001c0800f400320800175715b08814408548f900007083fc08001e70295e882d6083c7e500028c8004054834001a08a3da50000d08052bd67bc0012080010708004690312d9000e08000f101475c800621e420004008018490017a08030411900009e5a7c940070080154912fc3c80082ecb44000a08000c1037740807247b3ec003c0805e390050f480420245a0002008014e7000e608012b952dc009c080078d02203c802e080490d00afc88048460ba802468a8d3c04200a682401b008037f1001df4805608b1800010,
  0x806d5d00693480ba080094d010c40804608292f90003e480b00801639002b8480480848317000044801e0800ed10045c8808e080ed3d00017480c6088ab6b000060817a080005304bf3c8522893268000e383a04000a080002f332988801ac6e434003c08000e5028454804c356f4c00e40a09cd500000c818c2be5f4001a0801391043c60806608041cb009ea4803c0800971002df4800a08008bd002ce880261be39c0028294b7c00260810747003ce080362d39640042080345700e3f080fa0805df100113480600832d5900006c80085946bc0006187160005408427ff000148806a0c717c005c99be3400f4080259d0018e4801417f84c001208000e9010aa88550080061f278c58806e0802e2d000c5c802e9b90a0002429fc28001a0811be1000104801e0806e890098f880660801d6302dc2c80349131dc001a100007f383240801c08023dd01aaa880cc757770002a083c4c0044,
  0x8019fd11cb7c801e0803f670008e0801c0800c0b00445880b005cc08013c104df003fc0221e80092b10224003a31f8c00002235d8400760801a51007110803e0801b2f0012ac80cc080019124d25c801251d70800245c8010000c0800139295798800c08005150707e0803c0ba178001c080006d0570308008080029300aa60805a082b20b0002248016080bd4f0007808078100001d08000bf2b9351003e0d59c4004e080013302870880280800755008958806e3fe38c0124080829300024c803eba08080004080044f05e68085040831b8500013880922bfe34000c35968400c00800dc90458fc8024080025f04f74482c84f88dc00544d1abc0062361058001008000e584c528804a080063d0073548034083b8db00005480bc0c187cf000004800a080e219005b508024080118000202632c000c02c56c002e4295700018080048101362080080ce630004e,
  0x807ead0007c0800c080042d628b5880580806ee30003a8802a0802a5500387c802a85ec90005a051174000808003a9006eb4805a0485a80030c6dbe8000c8bace00018217ab0009408021fb0037f880563f18f401140c4ac6d00000481c804d4a4000406b70c0036080038b004170806e08010f100b9a481ce673fb8003408467ab000210804401a3d8002208003590097bc80321a8ea0006408002f50288188012116484002408009c70078fc80180800dbd016c8c809804c6cc00a6046140007208030df005f1c816420d33401cc080091d046b54802a185a48001a195f040046080ad45000738801e080179500123c81f48fb36400283c2c64002004bd8400760800af100919880e00804b1f0025b8810607aff401321c3608002c0cd54000040800c9501627880380807f430066e880420dda04000418c27c0050,
  0x7e1c00001808012b528817080e8058200001e25b4bc000c019f4400020801a030c70488042081fe8b000884801608009e300337880425122d4020a080d0bd004ce080f20d6a0c01d208018b30091f880141808b0004c03cc18001a95068c006408e61e900003c801e01de20003008568af000180810408193800e89c49380008892d1800d20800185039a648246c5be08000a15fc84000808019a9000c34800a08000c50800409076dd1003c01afe8003e080074500c314805a669ce8000408003df0cd0808050ce9f20001c0800e5900bc288038080745d00029880fc03a34000d20808c53005e4c814e080051b0ae90081fe064d4c003008080a5002ebc8012180d80002608111350003a4802204b150000c080006b333f78801a08002652e032480904a4b5c001c349e9c04760a7fe00004081244f00010880780800b6f0015488014,
  0x800161186bf4802a1a94f0005c3a7c180042082b9b5000064805208001df0293d0836608032590007a4805a01adf00048080159727b940809e078694003008003297163e48096723c38000c0735e0031c080195b0fa15880d4054b00004e30197c0004bdb634007e0804577000ae08002080047f00565480960809203000af08052083e76100042c80aa08007e100eea8801e78be6c0048998cbc0024081b7cd0005b4801e677bb8004639e3c4001e0adca0001e028cbc0072080124106e10081b80383500204080170902e7488064043bc0000c080dd3500055880240801723063c60800e080526d0004048030080187700ee34802a090b659000010801603ca2c0042397920000e296e340058088e3a300011480ec08019ed00b92483ae76796001800808acb00022080104fac40001e3c3444004e853668001828dc58005c,
  0x24607c012a0800a751abe9080080ae2c0000a0800abd00e21480740817afd000b84802408eda550000148022087268f00004880062187fc0026106f6001960800071080018d032c65033e099ff8001c49b30000060807883000414800c08000530b4c6c80300800cf1160ca4803808002c501e9d482c474f7ec0060027fdc016e080338301ac1880d001b3a8001e47508c004408d5c8f00006480580810321003924801e041688002c0850935000040801c0a039800180a9728001203cad4000808bb140004080585500153c805a0805fe7018078803c0824583000150803683580c001e08007510040f880b4080cc61001320800c08008411de548803c0807e4300fff0800c0668b8003218597400161de5d8009c2dc3f00090a8c930004208014cb04dea480080800a7f005d7c800a03d78800360800b1504afac80ec0806caf0010248034330e64003c,
  0x8005cf3d6f34805e08015b502b2908026080399b0042f4807c3325a400b06ed214016c2b05cc016e08002413f121881080806bbd000fd880302659980014080010f132b6080100801a7d0028808014080092f0027688016093231100003c81043ec45c003c08000b303fdf48036080003504ce40804ca0237800080801edd02763880c40add30006e08120f5000904818c13c3c401fc080008904fa34815024252c0026082e5fb00008880666a50bc005a1c72780004088e3000200c0cb0000c05955800840805ea50040f084a2194e5c0036698760007808071ad0007508006080028701dfc4801e2f28a8000c1df310000808004450274c0802223e8cc000e08000b5032120801008006f7002340804a5be0ec01aa0800779002c98820807ae98000e028b6400068925a00006d2d0ac004808014a1035404801c85c62c00d4,
  0xb888400300804ac5000a8c80122c1fd800188dbf88001e0816997002a548006080018500ab3080b4080bfcf007608803690a1c40062100011b012a488004025b90000e0801d41001a0c800c531704006c080095509718480220534c000380801a2f00d8108156080370302f51c8028084b33100003c823067b2a4041e080051508a198801809513e50000188002088aa4003a08000bf053eb080060a2f240008082766b0000c480100804f87000864800c0801777001f2c800208003d1016ec880e4652f7000220806ddb01dd2480360801609167040800e607c540096126d78000a0835d4010443d1ec00c01003e400be0810795004c208054b0518800360800d2b00d2cc80200802be70236ec80187b0d9401423b8d2800da08002b300b60c81da08005f3026e70805208008f5034b5482160800a7b001620802c3f461800760286a400020806fbf000a488006,
  0x3fe89400280803067004f2c80140a582400360801ddb059710801e04a174004648fb880002081794d0005148034053724001a08db07100006880543993a0004637697400244bc21c000e05347000a20801ee305c944803a08006550122e8810e0801d9500cec48074080eb9d000d7c827c080b9f90059a480f61071100526090b7c003c08030590091ec800e035bf000520802d71001a9480380808d230002bc8012b8f328002408065b90087b0804c0b1378002c088b2fd00008080580805147005a30803008031ed02b2f08002024cec003a0c5b98006276739c004c9754440036051930003c0802ea301f0c88006086da5d00002480140800949008b648004080079d03d104800c0bd2f4002006c22c05ac0801f67004504827c087c9400ae0a11c800240800aab3ef8f080041597c8010e08011d700621c802c5b21540004,
  0x80d12d000c548006080006108001750c8209002a1dd204004e086b62d000078804e0f0a2c006e08029a7088af08070086010002603922c003608035bd002908800c4aa800014e0800a971e8d84801a08013d5003c70806408000bf1a8788804a0800097080019901e13500160805dd30047b8817047b9480034080005902c2e080f20801931000904821c085544034e081daa30000b8802e0bb1f4004e15fd50021808011fb1ee680804c0807a150002288062b698b400661c8ae80006080036d1e7db4800a0874ef3000078802a0c104400260800d0100db8880160810601004764804201f578005608004817b12ec81f219f6e800460236c4004e08006d3232710806eb7daa400640806c91000fb4800c080655f0021e4802a08001674e666086202e4ba001a2027894000c5aceac00140819cb10019948016100830000608000a7036f9c802a072bd00014041048002a,
  0x80af33005f60800408046e5008718803e04cfdc039ca7d86c01965798e8002608e174f00002c8190080594b007fa48006080189d132840803802b5b0001217ffe4011a08305d10000b88010019a280012080011b0377dc809801e2bc002808002e70198848002080064d01495080102307f00092080c731005204800adb424800901018680056080076d1e02b480a619104000e61580ec04d20800161014fd0801e0b6b8c005a1b6ea002700800283006480806e08006b90bac7c800608002590102b880040800e573914108042117504008002cdc4008a534058002a0cea94001208000293f3b808028128e50006e024734001250fbd0002208165f7000804802408000d30374f480720224400074119b2800ca08001f31a7804835a08000fb085710823c080ca7f000578823203f294000808204110008d4802a0243700016,
  0x80fb3f0014ac8002085309f00008880241234000034080006d372948805008009f7318e088016082ec31000abc80240807c37000564803e586288001610000256efd9c801a0800557062d6880e4286460019e08005950045ac815c01ccdc008a091868006a0800f0b001494801a0801acf00f230808a0811f750001dc80100801f0d0125f4801ed7f5e0000808005d500463081d43e7b7802520801aad00225480a80802d490141ec80dc08000d308003ad011b150024080024b044f7c809c567894000e0800d3d396820801002ebc000301119600012080001d080004916be95001412a5d4003c08023f9001e648046081779d001590801e08001f70a698c800c9d94c400961e2a90004e080148d04743c800c0931ec000c08121730002dc809608012730030a8800e083f6f500043c805e08006651ce8408024d1fc28004a08033fd0296ec80102ba9dc007809a58bb00000c807208e11000f00800b1b0016508038,
  0x805897014618801207dfcc0004080214f0349ec8006d9ac70002c08750c7000038800678241c0018084636d00029c80480856a170002fc8076080e95f0029a080920802b3103a16c82623e4b28018c082da7b0007e0817613f9e402080805455001a1c814a0d0dd00138080074f0479a080204fec20003008005f314e600805808045ef000b708020080016f080017f163551000a080287500c42c800813ffdc00460876b2300006080386b0f50001032ac30005a8a90e4002c25324c001c4d80bc001a08001f708004b10078e900060800abd00164c80b4074ee4001008205b100021c80860801b3101dbb880f60454fc003008032350007cc808208063ef000a6880ce1aae0c00300802011171b0c80de0803d73019f1080b807344001ec08000a34ed518817a0806e1701017c823a08005932e3800809c067c98002c082c70003608e870900004c801c0803b030296948098080be2700389c8028,
  0x1db58007008003f107f6f8802608029210021bc808e08000d307ea5080060854b350000b4806e080abc5000ed880360801aff00112c8172080321d0006d88012097eab300000c8078753d8c0002455b40007c0f964803604f6c980030080052701e52880da08016e101e12481e6082282f000bc8802e080032b080071f005a3d005a06eb68000e24d5dc000a66358800620802db50012c4801e08df55f000058800a11d33c00206f7f6c001c08059210197648032080ca07000328804e117ac400ca0802303013db88066080f241000f0c80080801a4d00120480c408004070117cc83840800277011d248128080159700146c803a08b822f00004880320803f3d004d5c80280897a53000024807e080013d2a6258808408000710299a0820a08029a7005bec817a08526310002588008080122b0147e8803c08007ed023cf0803602552c00601a47fc003c40708c00109fb63400860e0e0000040800a610519a88008,
  0x805107000ee4804608a4383000018823c178a900012d62994001e0800107080014b32d771014201cb2400a20d012800440801849000c80800c77e648007008073f3000d68802408028d50047408026080041b83d6d4808e08024cb0194888072408a2c002c901f34002a0f39f80022080305b001134801e0800593013a5882520800f5354adf480a40bd6e25000004803a08003550c433880a20800185028d948044069eec0082817e780020492158000a0807af900285c801208000df096d20801e34694400540bdabc0182821798002a080028d00be34822809e9fc0006081bb2d0001b880a0024798004408004270074c0800a0615840066050820002a08001fd30716480c608001390d4d0080bc0d7a6800a2080285d0028dc80d208000c12b19208028080183507017080e452264800200230c800a808419b10000f8800408003730800425018091003e0801223000f7c804e,
  0x801ead00075c803057384c001a716f18000408055390015c0802a080015d0122ac80540800e1d00ccb480068d3dc80044080155f001cf0802e0800e2f01c91480540812e870000fc808c08018070037ac8034080040900a47c80240803bf501271480620c296000160800509da988c80481dbcd4001e08007c3143088802408049b502b1a0802003c6e0001c0218280072d187ac0026080064100a348817203096c012203da90051c0809073002df880065eb2fc0010019bcc015208009a3007c5880280ea13800062e0f7400120804819000378809c08077e900669080c2081fa69000a6c80fc080c07f0003ec8024082190b00035c8018080281f000b44800a0588a8001e0800e75142344801e080024b009ed08062080228503b8c4800c080012508d55c802803e42400300800359080036d00fe3500d40545e4007c08010a3026d6c836207bc20014e081591100011480360812cf70028688092,
  0x80662900701c803c08000a3023a8c80282643b4003c08020651572b4801802ae4c057803a3dc00240eea0c0046080092f0394e08012089c04005a0801a210466f88024040f80009608001bb0181a4802419134c001e080001d0800029a0acd10008039a4000367cd4ac00760900d8003602d5c4001a0d62b8000a08002e320c934800e9e95880090081975900042882b80802b3d0084b881f0080002b08001610dcb1900500807a59002e18803a08277e100063c8020080360501b4cc812c07394c002217344800240800c5f005cd080860802c7700a664805a08077c5000c10800a080467b01b96c8344080babf00562c8144276344002218ffa8001808018f5001188800808019db1366b8801208083d501416480220804e53000360805a08033eb00354c804208180a30002b8802408130eb003360804e080002b080003b44651500e40851fc100003c807a0800af31ec098811a0818edb0016ac807e080016f0a0348805e,
  0x1f9adc00201d50b4001e01e710006a3caa4c000c0aa76c00200368b4000a08013d90083d0804e0c2de401100762bc0244080684500107481a60804bbf0041608018031d90006473a71800240b5da000d80800c6111a5d080188439c0007814f85000cc080023b08cf88801a05e21400060a0528005e08000c502efbc8026080475d0028d0804e3144bc00780801079037ab48046a485a8009003c8b8007403c19001d80469e0006e08002e741bbac804c323a6c002a080057789f328800e0800709011a5c804e071260001c5b1e680026666964002408005d128a18c80360800a6f01613880042a8220002a08156950000e4808c1b3994042c58e254000a0d05a8003c0800071081030c014a4b328001c08241510008708012080034700c084802a04d328001808000a7352c68801a,
  0x17dc9c001806aca4001208002d708003d1007ad100320d5b9c000a2a91f8003edbe224000c2ba7d4006008010f100f884803c36c25c001e0802141000cd08034072cd80062080205f0454848096080065b0060688016080c37f002ed48038080754d000b6c83040257c4000c0824a49000174804210f3c8006e0bbd7400400809a7f00c504802a080018d0d37588014081a7d3001a2080120820f0b00010c80b20820363000ac880bc95f26000480800ed51713d08040080109d0026108018330c60005608165b90020cc80ee0821cc10002b881b608019ab00ba5480e402da74010e080008b0800295084949000e08014cb003f0480580800047236874800209e6df3000008801e0da84c003408002831dfb2c8026080004f080007f0dfe69002408031d5006c40803608137cf00188c816008002b300a134815814c6e402f201f500010ad5e81c00780a1d14001008a8145000024808c0352ac004c,
  0x81e4a3000228802401b8a0001e080006508004b108c605000c58cb9c0020746eac004008039e501950c801e0805125000630800609e226700000c800e5d486800180801e170b9218801c080003b1539c0800c2fdf1800d224206400800800dab0d4b3480180800f53102d4c81e408060e9006534801808002f902a8348006133e3000200800b8904b05080040418080012080c1c00381b7b94008e0800c07544ea8803c122fa0002a2acad4002006bd2c00c60405400012080175d01967c803c080071f01e3ac80048f6cdc000605b1d0006801f240006a05904c00a4080103f0c406481ae080609d018f4884fa04f99c01720802653005a30802436d278001a03014c0016080dbcb006f7880780356b8008a08001eb080061700b70d001808093dd0053f480b008585ef00008c806c080013908001750124b500060802969000fb080423b32c4006608073e7004a80802e,
  0xe3314037208007ed52fb4080060826369000454805e08022e104231880120803d1f01f89c80081f7f7400060ade3d7000008801c080017f046800801a0b452c000a06dcc8000608255f100006c80120805d05004f98807a08056170002ec808a0800ce505608080940800a6f0019c880da080073702479c806004d824019608001fd5b18c8813e080031d01a10c809808086d100067c8016080f269000120801a0802a730075ec805a0807267000368800a08085a50036b4803205f9800160083b04b0003c0801e662484027e08003a10800445004d79016004bac8000c08116e700021080200802ba500071080b8080011b02d300801a73978c001e080107301043080280801e2500d140805408023ad01f63880b608000a30beb2c800c080068301253c81aa1ae04000ba09204400ba080082114c28880040800ab508f550803008017b3000ed080780800577d66980800c081ec5500175880600800281018678802030fa580198081714f0002088568,
  0x8000a306e8e08186080016f013dac802408005cf00dc14800804bff40018080455300151c803a08048550055c8800e26ade400820814425002298800608006a100b16c808608005db04ffa0807e080017f012a3480300800241048de480160443b800200803c5b00054880300ded7800a8045c38006a0812f91001674800e080881f0131a88006080006502b8bc803a093d68038a080064138b884804810f5cc004411596400368174e0002ebf9e44000c0800371009894801401aaf400664c0b9800122146ac003608010bb03bcf8807c0803d850008d0804a080058f00b494802e02ad80003e03cfdc0054080010d080035903017d00d820a47c00dc08045770032648032080033d016f308094080668b002bf881bc08001190105f080080a7c6000182a2d1000301a3390000685540c003c1723f4004608001f301254080a408032ed092308807049acb801fa,
  0x81c46f000128802e08253b50007bc80087ae17400282a5f4c002a388a88003e514774001ecfa2a0004c08008ef006dc8800667008c00540a5ff8b00000c802a080100f2af300800e02616400542a6c1c00100801613010b54807e08002516a752081b208005f30026bc801c08589bd000204800812120400760804d0f000468803213adec00040c063c03a20804ce70052c883d40938433000010808e0255fc00120802cdb000c90800c080394102a498808c080082302824080120845b2100003480704fd1e40038080026b009a4c80720804919000308804c0800d130c9f90803ca36038000e896ac4003a02ca7800f01e2448005c3aa230005408007cd2ec5b8800c0d5610005808155c30006c080020bd77c00361c22b0003ccfc09800280801cb5004ed881263014c40140086ab9d000044822c12c4a4025e080007f0caff88144,
  0x4f0fe00072bedba400242425bc007a10270000d0080049d0470a0803e97994c004e0808c7b00b7888028138d08002c0d5e20010e080edd90002cc804c13db14020a080044308004cd00c19901864315d401da3629b80038080023903f958802a0800c5f05b47480a208016250a16f080060801327008674802a0807895007e1080109912f0000c082caa9000168803c0800025080006b06f90100980800bb70aacb0800608003cb01c7748052993ae0001e080616f00db9c802a2c9a90001401e4a8000a1139f4000864792c0018080108700826c803c0800cb50d6c3c80426d274800121997e4000c09f3440078080857b000884800c11170401ae080844f003d08845809948802ee5faff4003601eb8000040b8bd8001e02652c007e5fe8c0002401aa78002401fb30000c0f11e800260800e5900bb948072,
  0x3dbd000ea0808ec700b86480300a084400642ca834002a3e52c0000e070e8c002208001c90c5460801a224ecc0024082689100029c80041055ac0132832ba801ca080172301f24481380800b1538311c8456080b26300083880a80801f4b000b78807608005bf0a413c801246cba800720804a5700072c80080358cc010e54ad08002a0553cc0006054bd800220801e4d0070ec80060802afb006438803608004551ddf24803c4c0bcc002408000e9080011b259795000265e168003a0803ad505c4b4800208008efc01480801c08008f900cc48802a0800b990034bc803e02f57804980807c8100078880d2080c4f100574c80160800175021f4880364da324004404490c003a08025070211b0805408081310049c8807e0802e39000b048050abafcc004626a840002a08004930539c4803e080010f080013d1c10f101782a8280001805d6f000141d81180004,
  0x2d9154013c08000c50800527025bb50204080c1790044ac806604b978003e080455500236c8030086f30d00014c80240715dc000c0803c6500878c8018080916100119c801e0205a0001008000170800049adac01000c6b6f5800746c8b0000600805dd301ec40801c0800b6f00b44880960fe9040026,
]

theorem S0 : RSFrame.seg 52065126000000 52065126997646 0x410400000110500114000114100000414410014410104104000000110004010004104000504004041044510011450415410111414100041451411541114410410100111014415110410404550410504500551410044044501411000410004401545550010450101055454001511551155410455555051451451451541450410550510515555445555551514555514514555555555554555555555555554555555555555555555555514515545555555555555555555555554554555555555555555555555554555555555555555515555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065125991808 0x0 D0 7563 = true := by decide +kernel

theorem F : RSFrame.finOK 52065126000000 52065127000000 52065126997646 0x410400000110500114000114100000414410014410104104000000110004010004104000504004041044510011450415410111414100041451411541114410410100111014415110410404550410504500551410044044501411000410004401545550010450101055454001511551155410455555051451451451541450410550510515555445555551514555514514555555555554555555555555554555555555555555555555514515545555555555555555555555554554555555555555555555555554555555555555555515555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065126 * 1000000 ≤ n → n < 52065127 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065126000000 52065125991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065126 <= b) (hhi : b < 52065127) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065126 52065127 RSData.cov b hb hlo hhi
