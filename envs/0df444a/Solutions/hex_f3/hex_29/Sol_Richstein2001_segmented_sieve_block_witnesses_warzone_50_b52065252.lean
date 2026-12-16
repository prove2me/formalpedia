-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065252
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:44:03.730339+00:00
-- url     : https://prove2.me/submissions/9dee095c-013b-4823-9368-9f11757fbcd2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065252. Every even n in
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
  0x800dd500249480a00801feb026b44806608001eb14a618805a080064d006a2c802a0803dcf03c1b080420e03c400660800a9f0088e080200ed920000a1e135c001208017a500c91880d40805c5101c10080280800c251c2f3080c0080045500c4b0801805f100000208003a904310c80de16e34004020800d4f00307c838e100001f0dbde08024080004708005110d14d9001a080025f45a36c80d62392f80050024b480072080addb0001dc802e03742800145166b000400801f1b049b308002516bd400040808b5d0008c480060821d01000168800e0800d3f002e24800408002cf10f584800c080037701449c806e08003550134c0803c049fe800227633d40014080092b00335c805445e39c005e0867d8000c0dffe0000e052c04000408054eb0142ec802a169488001a1ba1d400640802a1d096834803603f00000060801f7500074480a20800071026cd0805008018eb00cdd0960c,
  0x808c5d008080800608012fd14180c802e4eeb98006e0800f310479b4814eaff9e000b00807357004c40804e02fe9c0028487914002c080026903124c805a02b288005806a338005a0e5ac4002a080db1d000450806c1c0bd800620801f670061c4804801c78c035a3a64b00042080b45b00032c81da10d5a8000c68c0e000040803b71000888804a04ae24002a08040a903b6f08112082ad3300009c8036cbc220004a57824c0028080164500a68c800683f61000244fa778007808004e108005b3002da9000808001375d1978803c5dd190003408039fb02d13880a8080b53f002808802a08001f30147cc807e406848005a0801fff058b9c80200c706c004c080003d0ee044843a08225b90005c88108080dbc700044881c808000710e44588046080b1bf001e3c800caeda4c001e0800871004758804408005d502ab20800a687aa40026050cc0001e,
  0xcc6394000a0802ba5014220802427e838013408009d900427080600e567000de0825f330002bc80c0045bd4001008011c300b04c8038080288100a864801c0800c9d290cf4801e54a410001e08002933859d4803c8238fc00420833dc7000378802a82f44c00480801ca506c2ac80de0814d53002868804e3da814012e0242e004f608016d91d268c801a0587000030080041b08005cf0035e100a00805d0b02c3a0800608030a9013914803605266800600895bf300001880382f56e8002a0f4c94002a080179f001e1080240802e7f001b088046023154003e10e4c000a80801d71005ff081240800fe9061d5880120806dcf000b7c8036089988001a16ff6c00583788ac009602ff8800e0053d58042408002c501ff8081ce01ddfc00244a0a24003c07856400020bfda0003c42ae5800580ab3d8006807b3580054,
  0x3e790c006e0844b800c077c4b800be0ef70c00a208023530011b8805681a3e40012a959880088067ed800240813a590001e085480801b230781d0800c08002a500990880361f801c002208cbf800260800bf504dddc80e808000490800377074e2d00560803e05000f40802e396aec00320801d69001a00803081b1a0006c4b6b08001e0804679022d448036b510e000460bbaf400c8bc9504005e09509f1000018820a080258d01e99c802c0d6354004608004cf0039f080a4181dc800d60819bfb000bac80780800ec300b40c8056080004f12c740800622fa8c001c08006850512c4806c08011c50066e4800c080008908000d304ecfd001a25a1380078185c38006a080025701341c800e08192b500050880a67845b4000801fda40030c7944400a80801c130023ec8208051f84021e08000c7080022301c8e1018a040884000e080044f06d810801e,
  0x2a164000a08044ad00f8d080621892fc011471e0540154080101f001344802a080704f00c288800810002a100df58800c10d920003a02de04001812a2fc004e0801a3f0023a080263332bc0142035bb0001e5391fc016a080003b077000805a0800db7001994801608004eb0253e0801202430c01a6080340f01e4f0814a01cf6c001c8ffa9c0026082022b0005c88004080085f057db0803867c960003c019898005a080179b006e1481c603c828000e0801b59000d94802a0820d6b0000c880160808c8100069c80060815fcb0000c080180800acf001530800c023ad8000e08047bf001954800a0800c6101f81881f40383e00126020b0400422f435001084c138000f63399bc007e073a48006a36b24401a45bd394008a02c3880024083e9e900006080065f3304005a0800ac101d2e0800c0e49480012,
  0x800eb7136d0c804e0807de90003c8800408000e5013ad080620804b0b008674801e0809ce3000370801c3b7b2800920800e3b6b819c81fe08173750001d880045f6af0002c16193800120808cad00229c80040824dcf0000cc801e8d99300072529224005a0710580036080080f569b4480066d0200000248a9cc00d60801da706ef708108080095f0ad94081400800af3012bc0807c084bbe30000d880c87ada58038a0cbbac00ca08008512337f0802c0800761370f1880e2087d54900003c803606c858009608015c101770c816e080394d01fe0080200f86c0000cc45188004e084ccb500005c804c0802beb0161dc803eb8fad8001c0734400038080f7430058908010607c500012080016108002ef01b44500fe08008cb0088d0813e0800745037d0c81d80800fbb00195c841008286490000c4800a0805c0f0009f0800608004c72f469c80320802441002a4080240800373008e78803a19086c0020,
  0x800529005688801e087ac0300002480085b1dec007e01e3a0002473a76800540abad000e80803f8b0389a080d205a5640050080009501afa4805a08062a5004f8881860802c2f02a9f4800a080022d00ba18809608008a500c1d480623a1ca80042083d99f00022480901182a40118140acc02d60706f8002c080123700dcc081000801ead18a5c0802c41c76800600808db500d328803c0297b00006081f37b00058c80360800ae5ba1df8801c080010f46d88082640801b37002fe8806808072ef0004e880160260ac003008075bb01473c8086056a700030080039702143080162ab8140006023388001408071c3001070802208072b300036c803008001af0800301024c0d006c080fe4100020480b0080281f027ea4811e56aa68004a309d54003c07bf1400b2080042700448880800800bcf04fee880c66b2aa402ca0800d210c1be88028080033b00b268803e080758b00029c8024,
  0x26544002c080082314a8bc802471d37c00245794b400840802ce9001d3c802e06c3d8002a0800a8107740c80620805db9000850804662166c00b602e6a80058094218008c1520300034080025142f888817c080094d7cb5f081367ad1a40026042de80010772a5800120805c4d000774805a0800511043fe0805c08103990006f8802843aa480056080002b08000f1418d2d00ea02bb280010042b5800080800283138818800c1f58b003605d50f000a8080020b080025106eec101200917800034080428900097880300800e1d00eda8800c0800059083be080740972580046080e8ed00234c802c083492100004c8042080159700d630800a08005db00ef94802c48dc7c00701f6614009608016e10340688006228e0400d2ab6558001215ebbc00ea08006650046b08060080469d0042f08366384d44006008003fda07c348006080065b068da88018,
  0x8001cfbe07d0800c023e680002080038f08003a101ca2d0054080020b008164800610d840004c0800fbb0020588032988334001608008a50035288002081424300023c8036119228004208001f700fdc48024080010108002330dc7450022086b6800aa082ee610002fc801e0835880010080c0d3001c98802c0805411000c10801e135a0c005eaab9f800ea2de9dc04c219974000aa96e59c0004080015b010a94802c060ab4004209af78003a1026fc00500800c1135db0c80460800107080026900d69902fa08020ef002b148054080632f01c77c801a0803f410040b88018c7f348004203709c000a0e2830003808003fb029ea08022034efc00721ea2d800200805beb00084880962fc90c001855ba3c00ea08473cf00006880cc08001c9d3a7108514038f58002408003fd00c540803206952400220871f8000c853200005a0800d0100147c803c,
  0x357b8002808000f1027c7880603b8d580050080fd7b001678806a03599400149222dc004ea151f00064085b2fd00019880680801b4f0c72e880129cf9dc0004080107900d914802408004b1046a648018080badd00a344809c01fb6c00fc2cc334050aa79d90006c077ad8004e0a2e1c005408055e70041c4803808004937cadc4805a10a0f000720819cff002024806008169e7001204809c05d08c0028080222500ab6c804e24a4e800440b3ba00090080cc23000680807808002ab005ef08010080025704a970804810c6e0002a01a37c000601c9800002d787cc00f65deb9000c003953003b8066ea002d8080efe90005508198080065309adc0804cce9058000608c76c000c080a2310088d4809c31e66c002a02965800180814d410001c8801e9dd1b40014080055101d4bc801c08019db009c24804e,
  0x802983001d9c80f00fd4440052080009d08003730649810204022158001a08048a100926c8022209d00006815e8d00010307dd000320805f11000f04800c080008b58d824805a081f3130000a080180802d4d0079d08058337e0000e407654804288f9ca8005a025c0c00e40801c8d006a9c812a1de728003608c5bc0038298a74000c7cbdf4002e2c51e8001e67e2f40002080401b04a218803408007b50118e0804208030fb000abc80c00807bfd000924801201f578002c0403a0002808004451c4550800808000c708000e95f7441004808007db012550800608e497f00005c801608035b7001ba8802001afc8003c08001bb08001cd01d6c100a0019f80023c38441803c0061fd8016208001b1074b0c817408009fd08ce24806c0831e8f000074802815c594001808007c3550ac4801201a22000020801d7d000784804c36752400de080af090092b88008,
  0x1d42c0048897c1c001c0804d330002f4808a0b7390000e0801675005f9c805408052c70026b4801603d68001b8080d2f10005f082ec080bedb00a158801a080a31f0026bc801e081c8bb00008880060ab25c0046080017518849080320826d050008fc806c7672240022992df0010a0850e5500013c80d20d709800400804c4b0004988150080008b3e392881380802485007878805008007cf042ec8803008007cd08008a5001cd9000c5b6f30000a080151f08604c80fe1fc540004608007d302d90c809008077b30018b483cc0805a1300137480620871f6300006880e8102d68012c08004d558e5d0801214ee6c00320800295823588800608049730477ec801208016f7001178802a080046901fd1480060801115406f288022052a7c000e34b9c8018a04d24401ac080033500698c800c080a22f00604c80700810543003e3480c804037c003c04c79c00fa08005510059b880084d33a80012,
  0x475fc000a08033a300396080140816ba9000128801008003c71bc1c882c60800d3f0d30f480b808008f51613c4800847981c00a20804bdf0084e8800a0802bbd00c87c801a0802203008200800c0800e8765b318802e0f777c000619b480001808001070280b08042081762700036c8006ce52c0001e0801625294294803608ca180060081a26f0001688456096744000804807c00520748380048080001708000c5258eb900483cea4800ceab9d0c002a02e048000c080492b00833080780b11a000460800409050b8c8044080368b00d0e480781553bc00100802b7b004e54806e1a2d2000fc17351802d40800bdd13f2c080080800257014f9080100806ac1000390809602715c0032084d8a90000808108080a4ed00017080880801b3b04e4208128081a0050006b0801e0805b2b015d54803a5a43200168058bf000020801b9d00173c80a6080d44b0012c080363f135c0044,
  0x17accc0014080121d1b67f480660800059052030800408022bd125b68802c0cc7d000de4ee38c0022357390028808014210a0f80807a08059570004e4804cd0e954004a0835a000c602242400d201df3000fc08003770177f882ec053e200042080004906b43c8024c573fc003808008a500a03c80180802d1d00122c8042080232f04db70803c080179f002b48802203ba6c00781f47cc004a0800347065870809c059c98019e080ae13002854805e0802a89002100807e0800445087dbc80060801a87001bd880ba04680c003c08009eb0688448036080016f034b60801e0800641117d2c80620800e6b3bbb20816608002d7053c6481a60a8a2802dc0d6690002807278000602529c000367731540062193210001e08815170000448046081d07b0001388060080008903e388807a112ed400220800b47166ad0803c082072f000d6880080800d8d188818802a,
  0x95a16f00002c8048080099b009c148064080149900884480445296f400520801ab9000918830801b788009607c1b400d2020be80034022800000205d7cc0058082942b0000cc81f208005110301388012080652f0106d48020085e45100017c802804e00c00d20357f000320816183000eec818008001cf0d766c803c08108d9002df4801c0802c6900186c80506318f4001008011390026f4806808684c0078080020b4a70448256829bf0017c3ce038000a0801183001914800208007c90032c0802a0805d6d00605c802808007270067a4807e18b82000de08559c70000cc80c808005b300349c83f408556f30000e481320f2f58000c31c4700020080c4550077308006164c5c004e0801cb5014a9880220800a572b29b480560783b8000c08000e30a7f80803c0801afb1245f8806c2d2db0000408004c104bd68801a02540c00b4080183700d834810621c780004e,
  0x8001af39f300808a08004c7510834802c08002c5080032b01aaed00280804e190017c4802434ef0c01fa081a0cf0000e881961aa144008c0800e8f00691481da0e9f9001aa08070ed00100481026aaf780040080a279000a98801e080006b08001eb07a995000249c018005e0820a4d0005ac80662c3850002008051a700067080060726bc0034080991f000654807a4ef9c8009c08012bf004c308022034284013e080d8a10084308018b57e20002c2eb428004c143c10059ca4bca800640802f6f00c990816804e2a0004e537ccc003e07028800120808c99011dbc80160806b270124088012052ee4002c2af1e400061474100064131b0800e60805b79005cd4800c0802c9f000c1c800c06866c000c0808cc5001474805a080411100e260804e080a6cf000284807008007bbc44184827693b5c80026080676f000ff4802a080c133001e9880766d2a8c0050,
  0x82d8b7000068802e8c037c004e080179f15093080200802b31000dd08130bae490006808003a91aa98083b2080045d00a9a480360803c6b0006f080120c30b400200802fa5024974804608004cf1d304081880a122e7000010825808001bb00d10080280801bd9025590800e03722c003681b9f8001e080eb61000d548042084b86f00029880100800025080014b08fec9004a08000a30d5cc4802a08015491476208054080230b008078801006ca98008408008f90554d0802a080039708009250041ad002408054e9013344806c040c44000c08001eb0df3a4809608048130028c88050d93e3804422b2f3c00a4020504000a08019a90015d8801e08000d308001f70154a5003c03b97c03480801951001524818c02d47400300802665004a1c8036222ff00026080e6150004248016083d6d90000a8804224b6f4008c080ed8b000c64800608014b10454f080120dc45c000c0e288c00186df9e4002a0827131000af08028,
  0x386bbc0090080018d080025100a2fd000e080010f0a67b08064080010703d578805a021ec4003008a35400305a0abc00021b0850001c064ba8005c367ea0001825b7d0008828b360008a08000bf08000e9067ced00b6080164f12d5e0810e0804ea10003d480ac096840300000c803e0806e45009b9080427324cc005808042d30027fc8092080259d00329880a80800eb10045e880282e2d080020048d18007c2b44c0005619c19c00420801a110032508064080093509a99880440dbf4000540801a93035558803a047d2400860800a8b1a6b588358056838019808004cd03142880840804807011850802a08061790002ac8050233a64006011101c02e6081e4130013b0800c2f09e8004408005f30b815080b209483c000e08006cd6e1370800a08000bf323cf480800807a9300599c804608468050004b080080621e0000c0800c9500bc98802a0428cc0006,
  0x835b3700012c802671bb5800480439b8009a073cec02ea08000bf0800137012e81003008002cf0afba08006addc2c005e069588003c320e20001a13129c00220804db1019f08802a080025f01020c800c08010510037ec8032080c3010002c880481205380010078bb8003635a3b400ce082130100082082d40801a7b000ee881be0802627027ac480180d010c003c08006f11f61a4801c01e42c007806b8bc00629c76d800ae01b58c01e4080008901e33c81ec080766f000ec4805a08001619e5458800e6a74f4002e12b100000808007eb03767080060800e71002ffc8042080102100136080840250d8000c08018c1000ac08022a5d61400c00c4554004e080b0ed0035a080360800e870023ac800608003050858a8808c082729300089080180804627023a2080a8462c1000be0801a510af08c817613a438001202c82401a40801fb500e59483b8,
  0x1719a4000408254930002c4800c080011b01af7c80122904180072818e74008c08055d900fc3480c40345840038039dac002208038cf0043e080020800a8b253834800a08000df08001af13b4390066080993100acec807e08009fd957b4080020802e9d002c74806676d8f000a619a9ac001808001b15381ac803c086cf3500015c80502660d4025808166af000584855215413800ba0801807001dec800a46050000261ba21400de062368001c0800713248340800e0801e071647ec800a08010a30053d0805c01b77800640f10b0004e63a0bc00840a95ab100000c803808020c30152d4800a080036d00f078803606e66400120800259059f288042081de1500036c803c2143d400360806f2f000750801208001370107ac804e01f710003201ab24008ec97a7000682fe2e001c00800a672dbee0808c0a59c803b208268c10005348024080009502283c809c,
  0x812649001fd8806c02b3c000100fa260003e144574001225f780006094d840001c08007cf00e7788006080143b00861c80920800f17015958807802be98013c0806467001b30800c4242d800620968121000014801801aadc00360801bd9001a38800a0800593580a9480ae0c652802a60807f6100416481880c8f2c04fc0800ae7004884803c081c43b0018e480029c84e800120afb94006a3741c00006208dac004a34fd20001e454f54009008d082500007c80242a70540028019aac000e027890002430eed80042080adff000794800c42767c000a06caf800483534180120080017504d028806630237c012c89403c01f8084ae5d000204802a0800cb32d1fe0800808006fd00469080660801b7f0073648250080289f04e7d482ba08161a1000730804e0812f4f00199c80041f1e8c005608011810014e08042,
  0x808c270136f8806808106d9001858800c3c5a2000041cf068006805e5c800580803a790027d8803009570e1000018800e0804ffd00614c802a083a2130001e8808208340c00080b12e4001208046b102d230800c08039e50208188024032bd00016080022300e1b481ec03ce0401040246dc01c008030c700c33c8230080174104f894836a1c2810004a0474a40024080075750500c801e03b3c8003c080014b08002ab087a6100580800185016110803c0a7ce800240805e7300153080200800eed0a6f90803a11430c003229f84800100805a11001c3880180800259008718802a08003970338c4807a81d04000ac58b64801521221dc001009141c0180080dcd3000edc81220800a130040a0840c134e680060080337901ff3880746906e0003608017e10040f480040fb7b400060800ed50016e0808c0829467000058806008002dd217168800a0824c4000e,
  0xb1d40006408f93f100004880b408051a10373b0801408116dd000278800a08001bb08002ef01ee650002512db00022099b6a100000c800608000fb34f200801e35a06c005408004e18c6db480a4083546500039482ee0800f5b0178d8817408116bf0001f080040801ca511ab58801a095b1e900001c805809071400080816a81001b44801c2ca654001e549060000609b32e300000c809008002dd070614804a051a60005208002ab0b5dac8012110c28001a1e1534000449e714004415002c004607a5f8010e03762c005003e51c002801f11c0012060df8000e08025f900e3b4802401afe4004008257690000cc8024080048b12200482ca080e6110011b88506080be8d00064480060811f890002c0801808098dd00bf3080340800d210147a8804e21141c001e137190007802f6a0004a0e0b34004e505af0001608000df01ee1c805a08740f50000308024,
  0x1d5ec000808009eb1a7c948070080026b03e364804e083bb990000a8804a080348b000fec803a080c197006db0801808030790087c0810e0a2e9400140806c7300f98c80103b048400264fa3900064080e5cf002f888020042f6800b808fb9f3000048801a080110539144481620dd260004e0e587c005a37dbd000e82f0b80003818655002f8080152b01da6080b6083f65300037c808429225c007e0660d0000408190090022c880aa0810cd3003a0480f6081e83b00098880343c7e0000080617b001f8080485b03fe00801e0849c3f00034c8040080033701875c802a3f59d000800917e990000108024080aa3b000bc8803c1498f000be080026503720c801e08032090036488018089513b000018800c080021d825a50800c041778003e080080f00d30c850402626c001008090730023f4809c1719fc000c0817cf300042c80083095e4000a2a99000020,
  0x6b450017208017bf01d0ac80c00809215000da48042345cd800020802a6d016cfc803a2616f00012087152d00006c800c080503f00ad3480787fa3dc0036080875b013ae880aa061ed4003a0307b000200828b000060801fa5008c3c804e0802231002ba8804c0340b000d2026a3c033201bba8009608000712e9f848456039a7000a20803b710034dc800a0801d23005448800e16494400a2527d0800040800fe93ef37080600800a7502f670800c0816d390000a8801e1d730c001a08030a3001df881b4080011b029d00800e08012df039df4800c080002f080016f07e16d004608013c31539c0803c08001e7042f18805a08017f30093e48032083ad65000050802808000e9845ee080620801bd70192f481c2080c71b003b6880c008004c12afe6880460801dd700f7bc800c41db1c00320800cb3227bf080ac08028510028988012082c74021e080c81d000218821a81e4fc0204080078b089424800c,
  0x804c67001c20833608016ed003c6c801408000e3080023901828d0142080556f00ba4880e408006855e3b00806008002dd099e408038354c5000120801db70198448042093faa5000038804c4d38b0002607a05c000a080006102d8d0803830d1c00108676a5000b22a25740008080004f143bac803408007d30744b480627035100384282898002a080017500d28c808a080018d06e3e081c6359304000c081500b0003e4801202d198005c03d4e00036223c3c01b4080be090010bc800e080157d00b2f0804c0801b250032e8801402a9b001da6f7414003408001eb10aa54800c08007db0d0d1c80140814f8f00019480100248dc00060805441021888801e08001f70f264c8096080076dd0e78080540804207016608802c0fa480003008085e10028a0804019ff2000aa55b76400d8020c9c0246ad2d500192080438b000a9480d60fbc40003c0c91c8011c,
  0x1c71cc002a0802383003798801a0810ed90022348010080201b06384c80301730ac004208001e7080025901fd4100180801837002730801ebf31e4000c059f940012567e880014080368f07d17080d20800737010b0482ee080035b41a31081ec0843c850000b8839c0801bef01e860800409e4f1300001880981c3708003a080d1770001d480080801bbf05210c803408002f50570cc801e080a6f10051008030355b6000080804b43001d9080046bbc98004e0809a5500722480180800bc3010d9480060669900014299438001e08b99e1000014807008008db05394c804e01f95000840801d1b13d4d880200807b370051f8801008002c503c528802a15062400f6023ad800ea27f294008002e9dc01c2082d74f00005081620ed914004c28da0c006e08072770070a8803a0e53ec0018080188f04aa848032080008308001912e51f1000a08573970000e4800c112a94001808004fd05f7b4802a,
  0x31344002a080623b00eec8802008004270039e8805e1b3f240138080044300387c828208031390016c8820405a0c0000e01d69c001602aa38000628ce5400660800a3d211b60807e722b2c006e02147801360802b3d032b8c80143a3fb40006080c3ad000148801e0801faf0162bc80060a1ae0000c4a0338001e0c9d065000004810e0803037008330810e080120d005d44802a080160f026a8080d8081f6ff00041080463ed12c04c423e63c0072080038b080055100e319001c0a0560003c064368004293fa2c0054080078d1ca4cc802a080a4590005b8803ca8e2500018080013308001cf04e001000c0b6b98001e0801709000b0480c8080051b029edc802a081bea70001a88052082a2cf0001748072080c37f000240803e080bdd10015f4803a0800e9501ba50807e080753b006c9c801205d3f0000808008ad1dcea0809a78d1f400ba0800b230036d88080080189b000db88016,
  0x88db70008208177dd00026480989d0da403820814413000108808c1a8120005a08056390017448030080b3810017d4800a0800d8538f74880660802e0300edcc800202e5e800181badf8000a080fb7d001ecc8006080e455000588801a082e96700008c800c82d33c046c08287290000cc805a0804ac500570080383610f0003a0234fc001e08006d92596e08006080e98f000c0c805672f35800760322d400202ac66400400800e2704299c8060a25e2c005005344401d4042b5402400800c9d017dc480420805689033130802a08007e10136e4801603cbd0006cbbd6e80006b6f7fc000c081afe3000dd4805008006cd080074f0025950022b850f000a8081cec7000240801e0804fcf0017f48006081ca3b00079880060800e09001704800608005510a55a0806208005292b588c804867b934014e0806e9500027080060cef04003e080b61b0004a880d008001d305f5c8801e,
  0xeef9c01a2080175d00a260802a042bc40014080125f00f4948010087d34b0000b48036084bffd000048802408007c33a755080d208005fb00369c801403244c0046025c38006c08005810d45e080207698a00106088b1e70000248014080570700388480788336a4002a080d9390005d8803608001913b0c84805e1a5b00005a0ae7740014080131902bea4805a080c3b5000a3080d8080006708000c504c941000a03dc2c004808006070b7084801478e3bc000405be240102081c35b00013880120801ca5000ce480960810999001518836817ae7801f013591800200802b6d00e678817e05609400660804c2d0025e0809008000bf053040800e0801a890209d4808814ca3c003208011a72f23708028080008904c260800c08000f1080011b01ef79004803e298001a27e9b4002209bf40005c088d66b000038800608000a703a96c80fa08761800300812af90000d8810e2821ec000e,
  0x1320000002050c2c05380800ec3001374803054267c000e08019cf016370801225e964005a08007f7076d688070081846700031881d606f094006408ae10700009c806e0803be1003988801208001f7007864801608006d3144af8803c0360c000240f736800c00803ea100e53880440805cbf0004f0800625160c0022080006508001d3058aa1004a080157d004e9480ca389e08003008061090004c880960802e3305a6b4801a08117ad0043e880e8080002f95a1c88158080051500383881bc1e6dc001a808000471080f0802a0800b6f3d5864800e02ed00006621532c00520800aed001ad081ec080102b005a1882300209a800280800e7d0195d8802408000490cf6c0802c0a67cf5000008809c0827ba7000af0801e0aed94000a08002f90800373005821000e01a9a40040024dbc003c2a3ccc007e081a82b0001b0801208000b50dea748014074a4c0102bff180039634eb2c00d8,
  0x364670028c220218000e0ccee4000a0801cb5000cd880080800059056648803c192ca0001c0689e8002608000ef1436a4804c080a0f30003cc806c08260f30009b480321a7e4800100805b67008178806808086f5002498801c08001af016da0813a080eb07000394806a089b4550000788030080023b049cf88084052e9000200830f830007f081020800c5b004ccc803001c48c06360c802000fc01bb9800040800dc9017be080800219e0000a080055d00e6048006080475d01f8c0803c08007bb020a48801808086170005888020039cc800c60802d0700e0bc80e208000a33e10788018027528002a08081a700c89480240851bb900003c80180800089063a5c801a0800b6f1766c880780259b80076968e2c001a5069f8001c678b700032080774b00b1dc802a08019b117a8c8806c08052c701ab008010059fa0003c08090af000be8802a22491c010801f1040102,
  0x19abfc0180a21a9c01980802b6f00233c801e08002236374508022080276b00eb2c80365c80e0009c8b0d880054078900001408574d30000988186080cdf700038c80100803f41005ebc801e0805b0f002b50808c8736c8019608022ed0c24fc80300800fb3039e94800e08022db0026908084080240b003928803a080006d08000710696e501a0083a95500004480847737ec00ac080232f00162c807e08004cf15163880ae12eafc02d82cc234005a58f1d8001c0804cf3000a208068057550006a77f91c008c080079f0020d4802a08005cb02bed08022059dfc00b00800a997df9ec80b404bdac0064072eac005a0252d8001208003d7018cb4801449ce64007e08597b90000408094080047f216108802a02355c00a819acac01a6a3bf5800280800c91036978801e67692c002405823c0084526adc0020031ba4006008007d3633ea4822e,
  0x81a07b0016748002083401f000188800608003b3118dd480120802275003968805a666a1c00180801cf9063fac8012080033d03ade0803c056a6800661a870c00240800265360904801660c7c8003e0800577004354802aa7d9f800c605addc009408083d5000834800c08004cf00a89c8020ba1a74003608016390823608028a599f000600803d2d05f31080060801d21000dd4800208003378dc280808ad2f71c000c0800fd100ca3c800c17c78c004c42aaf400e01df7c4011408178df00060481b60ade70002a01b79c007618f45001808249d0000c080006d08000950d01290056b9ebdc000c08006d304a7dc80580816933001dc48050080881f000a648072080715f004c0080880c2b5000fc0808ca70002b882dc088e2f70000c0801202645400064adb10000e01b784006001e304003c1705e40072080023b015728808e0801e25001bcc80e0,
  0x18d99c00ae207080001e2d9c64007e01d2780058081fdd500010880080809ff5004b28800a954da4002008004eb00ecd48042084ec5900007080520800de712519c80300803be301b84c807e08020c500a830803601f94400aa62281000d20814d4100019c808406e5b4010214b9400220080002f4fbc008368a0403001320800ae5027c2c80a81800f401428bb168004408000fb62acd0800a0dc284000e08007b501ffc080160800773004d34801e14ac78003209b6ae100001c803a082b457000300802a08008e1001bfc801e0804e19001d70804e62e764008422a1e4018e82b9d0009c169f58000c08046430164e080162fed1c01220199f0003008000b30216b0800c08032e904ab4880283bf7480042301b5401e008034970033e482dc08004c7025b0c8032080062b009c688004b1c3c000625ec77400e28488f800ae,
  0x121464007e25ec7800860805a67000bec808e080015b43e900802616eb24015005f65c00cc825ff4004608777f100003081d6acc804009007e35c00063b41e8003416107000c00812700170080b8c700389083103d9110002408007b50e99588002080f8d10003948052026640007e080006d14c88c808c4426f4002803d7ac004eb41140000c58fbd8000c7cec900008208000006418a3f80126020c64000e08020a10080b0802eae4b3c00420c23d0002001c2b00024088f15300008880720801b2300a31c81360800e87009e28826c083cd13000040801e5aa72c0006081aa37000418800c080003d080078b055461003a0803f0b00485483560801387001ac0801008020690edba0805005770000ca08001a3239c7c803608015cd001500803608036f70023ac802c080153708b9c4804c08008a50104ac813801ec6c002c,
  0x2d3d98003c08023c9002a9080b0080022d01b89081300803217000ab080bc43604800400850bdf000048802c0825b29000100801e893c74005a080077900503080a20800b510047a481b608004a908004d500736101b43df1e800060805a2f00092480080eaaac002a0340a800400806b9300ff48808c02cd10004c080025707249880b60803d79003044801c40338c005c0801ef700de5c80ba57e398001612762c003c080275300470480020430a00088080051b15a6b0809023c25000b03edcb0019c0a20a8014cc3f580001e1514d400163c1458001e08017e907077c805a0800067080023308bc0900620c4864019c08007790594cc80b009829c002a3de728003401e990003802c92002164fceac006a0800ef9006360805a08028bb000ce4802624fbe000100802beb000a80803608056e700ed9c803c08125090000cc803208033cb04c3a8800a,
  0x3e9f7c0008835894002a08004cf0a1fe0800a06b2ec00480839e2100069c805008070570013cc80e408039790512fc801808027af0029e4801c0802c590026648116080079fa8944081241ea4b8039008005bf0284b8828408001a30091308060a1783000301ef350003408650800361ee0ac000208011a7007468804008006558fa9488050056a88004004f1b800240803b110082b080180808bd9008dc0800c083ab35000078802008006831d8c78802a080079d0069bc803c080044301040c80b208001372ea3e8802408080e7013cb0800e0b0ccc003a08005d503a0208012080306701bc84801a08005990baef880420811b670000dc802a498dd0008408078ad010688818a080b03f000d2c8072cb5770006e0584a40034080440b01206c8150da07b4001e30615001b0100032b1d1b1080260961ec90000148048022e6400a60808c8f00085880b00a9721b00000880780802d8900cc088058,
  0x80002b16ee64803e083a849000080803030000053c10a0c0720b8453300000480820afb48003008013d9150468801226e29c00440803a3100049480a026aeac0006084360006c0f3378010e0800bfb00264c802008012c100e06c803c08330c0018080202700415c80060807ba10012c88012050a5c000a080afd50048c0801e48d7ac0066080183710f098801e096801300000c8360080223108376c8168d67ab4043a5652e800124380f4005a08c147d0000208028061a1000840c6f48005c08031ed00bff080120340e400c60bf1e000368c53e4002a152ae0000608006a302470c801608035770185288042af857c003826f6fc00182f2aa4006a08015250b925080a446b668000a08004eb00411c80205dd93c00340805cbf002874802a081ff1b0002888008035248006008185b700029880ca0822f490000b4806c182cc4000c,
  0x81b338002e0bbb0c003c6c0e1c00b60801e130008a8800601e0bc00ac08008f92346b480a40803cbf000e0c803608004bd0046c080ae08035a1000854801c080048b003f0c80aa080052f0af3e880f4082f6270002708074080092304d738802808124bd001e78803070e2b800140800abd0035b08090087d863000070802806f9c0001e04479c003c0806bbf003dec804408c481d00001485fe5caf78009e222a9c011a0b65947000008800408630890001b08078080008908000df2d1b610098080079d0032f08064047298000c08001f310995080480800067074d00809208005fb35e33c8052885138001a08005e711a32c80184b5b9c002a08004cd10d180803a0801f0d001014805023777c002a596a5800580800fb501b31880309a585800362b9b6c005008003970800565008165003c080303707378c807c2ce8b4000e080094f003dd086de67fcdc003408004cd00444c804266cf780066,
  0x3456e4000208002573fb1408004080023985e2b8807e05421c00120800eb10cbe68804e0813679003cb4802c080295d032fcc801cd3ef9c003c09323400440b370400407b79bc0024080156700111c805a401190000c0800a49003ac8803c1585e0008a29f70c000803a57c0006022670001c042df8004e08c6f4003e0811b8100026081984cdc9000ea227e240526034590000208000e5080017509c125004208055d900174880840c4580000c08000df0468888046081120d00510c8012194d48002a0c1314002c08052ab0016f4800a08011631058288024032a9000120800239080043f007efd00a806b9040014207934000a08000a70ef100803603b00400440800ac103e85480581a9ba4007808017410013748018080a0b50046d48090080c95f00132c81a0080becf00073c832808102fd0007a48048080ef45000a7480244293fc000e,
  0x80028d080040f01f91500200379f4008e0801ce1006348824008005ab341a4880020801d8700506c801208007b501e050808a10a33c005e100000d08000833833a100d404f408009c0732800078082df0b00005082c4080f5990024288172080f6df000c3c801acdf7b000cc080007f8689a880fa0334bc005608018fd085bb8804c0800b5168baa0801ea1340c002a039a50001201d13c0020080240b008a448016080099b024c008012cec9ac00800268cc0004038c0400420690f0006c235f3800980804c2d002f08800c08000c10199d082581118800486080645d01230481084fca0c00100801eef07c3bc800e0801d7b02c6d88022086fdcd0001bc802a443130003c0af39800720d7f34007208220e500009080b4022ed8003208223bd0014848016c9db78005c46e620000c2f80b8003a08000112e0fd4815008003710b36c4800c6c40bc000c,
  0x6d2d8007e545574000208006d902097880420802d4d03dbc48006080013d72345880400800d8d02c56881080800617003f78805c0e7bf000e4080242902d30880c40801f9d001e608092b3fa9400820803979007848811c081aa070014808006087f88500007c80361531a8000a080426103476480a2080033500cd5080846ed888013408000a30800233056541009601a644005e0800119023868806276f54c002e0803995004e78800c08004cd15efa080725209ec0006080005902cf10800c8cb75800f2081bd93001e4c80d08f7b64004e08002e300a84885000632680016080013d08005f300e88d005a069d0800083694580004080bc330006008012080120d0ad45480600800283020c7c80141c7d640018783d84000603b018002208044bf01bdbc805a5c99400024064818000c080410902bf208002073304000608003c700437080343c26e8001250f8140048,
  0x3a2978001aa16ecc00040457d4005008002a100644c804c4acc3401e20801693000f108412081ad170000e4801a098f08001208000e303196c80160804c730016f880300a351800429f0dec002c072fac0046412ce0005407213800481d7df80086080160f18488c809c0800e8f3cedec804015f8f402640800fef017304800e022d0000540c74a80022492e940008023014000443c7ac005ad98ee8002406bd00000e083a28f0002b480be080026500e98880380803103003958805e0801ca501380c84380204840012757ed8001a0815a0d00010c80421226b000a82d632001d40970a8500002880ee202f2c018808034e103203c802a0405f800160802fcf0012b4800e8a53b0001003e3700038054e20001e080ddcb0013c480160800b7b399198810e08045ef00048c8020081c8e9000f5c800a,
  0x1ca91c00aa2dc698001c08032c90009908002080151f000b5480280b726400089f18ec001e082cfb1000310804805b040000c0801d7d001ca8804608014b70e2974800ca01c4c004a08007cf039770804608041cb03ee8c80fc06c5ac0098080d21f000674802e080089f02202080d40802fed010a68801223f2c4002215a4d002180b986000c40357d8004e34ae440398d16854030a08003df012f488026083614002a0d04a8001859c728005e080f6eb004df480141198840016080085d6a27c8802060afa8002e1a0dcc001a3caaf800ee0815db1002a9c8002083afbd00018880221212fc0054080624100051c802008a1dc003c08da46b00001c800a08010af0043b080325c2aa4002408bb93f0000648022080da77006780806e08001d3080075100a115009a080064d147db080600800fa348f39081281d7c20015408018850021488018,
  0x818bd5000cec80040800373007e24805a08000d301ce1881b007e1f8003e05f18c00660808f45004a50804c080363700cdc8803c080008308001c90203a100140979bbd000028801208003ad005a2c802e7c4bf80018a1f5f8000c08001070847b080fc0800a850233b880380811d67004018819608000c758b48c801a599a9800520800445d7e884804208161fb0003008126080b70d0030cc800c08016931ad4ec842806c10402bc0807d09000a5c80720800cc706f6908014121288001208c1e59000014800c0196fc0028081c0030015848074080bdcd00025c804008042cb003c9c802672e2280012080f35f00202c800608026810033c88004080286703cb10800e02c5ac000a18aaa0004e080025703ff84813470c60401c80801c81001334803a080741b000558800c1d5800001e72e52c003c1a9cf406a402bc4c0010087d5c00260e5dd8000608014a10438ec808201f9380006,
  0x82b793000280803a08000d3037b848096153ea00020080021d0bc6608018496bd0003c080fe7b001d18805408004a301d3b0804c0805a5b005ec880242000003c2191080260800287009e2c807e08069430063c8808208000b50297cc801e080582d00079880cc08008270105f08092080044f00c794832a08003a9da9b7880720800eed0430c4801008016a9001ee4804e080049300b448801e08003fd0048848060080035b60a2e4810e0e4ba002ee840ffc001e08323590002b8802a080359901b6fc80020533500028081ce190001208038081370b00025080603d9cf0002e811a64001425b12400540800d2100622c800416da6c002a150c480018080028d033dc8804a0800f1700257c803c0802c8103d9cc802a04c388004615f66c002a5805a800de64937401b2080de9d0003c882dc080009d08000b53499a10054cad458026a4bf31c002804173c0008084ca4b000064800a1e00f0000e,
  0x3ca894001c09a3bc004e080020908002e3020bc9003e0804e3d0008fc809a08095090010c880500804f7501f258804e08001190467d4800608b5651000020800405bc68006c080258d061bc0801405d68800ea080468b001864849611eb48000c080006b03570080ea39c5f4004e08001c908007f700873140120832e0300012c805c080125f007b4c802ad73ce0001208023dd02521c81980b96a40034080044f0fd014803c0801a03001a1c8002072b6800280800c115117e88018d555c8000203b09c00540818afd000874804e0432e0007808181810004f081ae066504011408002bd316a4c80181096d4002a048ca8000e08343e5000784802a5dae0800940800313b40db0802a02e3ec00980f1c9c0102080028d0320c88028089bcc300007880720808803000264809c0801433001284800c01bedc006c0800f252199cc80aa04f71802bc030a20001802cc100038,
  0x4e7d78009605e3640034080152b01ad9c804a2c1920001808001c1343a30800a08025bd0297e4800c067fd4001208000c1067320802c0800101039758800c080003d0800053042251000408001af092448806e080491f001e0480640888b40068080010d03bf2c80820825ad100015083cc0802c590049c880360801843005544802a6e3868005a08004e16ab24c800e03bb58004e0800bcb01ed6c8274a6424400b60800c89003c68820405d370007008013d90013b0800e0806857006254807608036f70197b880080802345001298803c10e0a000182197f00054080005908003f10ca5b9000a08280f9000354803820f4ac0042080080f53b9c08022094c9e100000c80320805c2f00599880a60422ac037e08009f5636ed08036704ab4004a8aca30000c08293c300038881b60811f75003ca4812a3ab858012208011d100b75c8004080467900141c805008149d50002748036040c600118080118103c39080c2,
  0x924fc006e083d8250001a080060545a4000a202f800038081a0fb001330801c03907800de080003d08006a308bee500500947fc00541bd00c0018c727dc002a08069650135d0801e37624c0030869ec400ca57a7a0055a0801091133e5c80462cad20002c080123700162880280fdd8800023516dc00460800a390c8208800830f478022c080044302bec080060815e030013ec803e886fd8001c4daa80015e080089f3aff348016b42388001e080170902205c8026ac8f50000409d8a800507b3ae8002208007f7035394804a0f58f000de0807dbf0071e4802408004c7016ea4801603ee20000ca438f80116032494040608030670070508006030504003208015cd19be6083587375500038062980004808bc8b70000708006080093500ca4c80362e2ce8007608027c5002724803e08022730418908024,
  0x802903004530801a0970bc100001c8066431e3000641e90d800120800a991f167c800607cdb8009e0800425025ad480fa0f98b8001e0b7d14002002684c00400dd2bc04a008014991dd6648154080493d0007a4800208005b30afc60802208078d900068480200800b1b00166c80b202f3b8001404c67001f816366000e4093fe5500002880041cec3000240800cb3534dc8809608000ad05ed9480120929253000018802a0856b0100029480367a7e28007471d4f0004e01bf7400040986ff100000c8026080361101f720805425f6d800280800b8d029bc8802c081b817001030802e081235b0002dc80600800043505014807805f6040062080024b036bc081a8391e9001341e1dd80168250828024402247003140803ba50319b88004080007f08005cf0321010048080018d080056501ff5100600800a610db510801838e0800042080085f005c9480aa2584880016,
  0x2b370001e0a5a0c0012b2d950001e2029ac00660811b2d003428803a07bffc0014080a3510012d480a0084516100003c801e11dff00012177a2c001a08005e7bcb02880a60810da5000dd48012080e933000138802408017b30a7640805641d9bc00460f07f805280806c67000258838c08b820000601f94c001c41bb54000608001076cda70801e08008cb17fd8480020822ef5000910802a080893900029c80106e7714000e08277d90001008016437e8c000e01bda800644b4770003c098ce8002c6cb7a00016080570500063c8062083d68d000070800613d63c0112059400002a0800151080027704203d00ce08044d701ff9080403460500158080025f3276e081fe4269640324081714f000bfc81d804233c001a1dcd88001e2bd234001c08017a50037d4803e08fff670000288076504d8c000c02b0d4002a,
  0x5b58d8006c080658f00061080540808bdb00d678800c080660100d09080e4080065b007f88805a1efe3c004e08038c50007a8801879db18001021adb8000c080031300d050802408024190006d880026d8ea400360239080028173718002408045f70010e080862108b404920bddf0001c08fd169000048803202c6bc00120711b00018063b8000ae03a9dc02040729a40022080c697000d088042080023b02c37c801e0800a1f0076c8803c50c8e000fe081f93d0000ac80dc097dd6100000c816a3db968001c080010f02fbe080480800d550397b0804808003ad02034080060803275008544802c0801e2506086c801e0813a690000e0802e08027d1036bf4802a083d7710000f0801e080206502d7bc8180d89c0c01be080263f0005c881d817b9f800749288a000ea08105430001c481860800b8915794080100801db700d1a08060710fa00006080045d00567c8002,
  0x20de400500828f3100055c8012081d7fd0000c8802896f7f800a41c14a0002240191c0072080a9a3000198801a042794006008001cd07328c810008004b100c7ec80081d17040070080004708002090d8ded002c08328270000ac807c0319bc0072834ae0002408016af01a328819208001670800335034b0d0180080057712d92c83e608007f700249880fc01c49000600804d590243b0809a1c0bb400e00cd00c0036af4930005808000c5011ee0802c0a193800100800d3d0043088020019838002a03070c001c072e1c003e01eee00040786c60004a031604003a08b1eff00007880c29efdd400a032e1f400420800185080044300e791011a0800dfd16f35c801408a004008e4d8638026a0509dc0336ac3038000801c3e8000a945b7c007a081d1fd000200811e66b82c01080800061080059902aec5001a080521f002080803c,
  0x80033b36040c8028080694300a6a480900800b9309d23c805408002b3013d7c8024caebc4006e0d44e8000408021f10006c0803612b8ec009803168400c40800b510013ec8036036270001201e204003c10c86c009c20325c000c10af7c00080833a2d00005c80700804025012b4c8194080944b002e248012080f72d00096880881cc4580054080063d006f30801e91ef6c000608ffaf10000188024084325f0000c0801e190b3c004408019fd0040ac80de080100f013e40810c080555b0012d880301d2338005a088f2c00085ada240010030594001a08001df216bf08034080109d0266e88044081cf9f0001408046080141b03645c800c0803be10010d4803e0801ca504c3a08342081f1a7000304851a080326b0039188036081753300060c80a2080013308001d300b83900129106d4004a08009e302d800800a5d1e6c0006080015b01fb60802cb92a1800300800d1f0ab3888016,
  0x8011830966cc803e0801b2501a0b080283efbe0000c6ce3b8000e080443f0016ac808808009590142d48054020304001e08001c101c6c8801e08038c905448c8018d1e6a40060080059908610c802408003b300746480300352a400262526c80168020af8004e23bef4001e080871700187080160802a97002b5c80183bca2400320807e2b014ab0801c10000970b158880a214ff1c0018039b04000208008dd0b270080a80806a690033d0800a09a60b900000c8054249b64000604ab3800060691d400300800805005ebc803c0265a400f6080155f02cbf880060b9ae40026080159113c3c08016080018d08001c902b135015e08101890005f8828808003ad338198806008004cd0084688004081f691000900801ebd25ec00f8219ae400280ae63c0072080b1190007e0813a0809ba10007f4822201ad5800b2080052fd2b154800c41da1400264128e0004e,
  0x80028700d20880c6080be7f00086c8058080006b08000ad1b5cc50044080486b000ecc802a1a3ce000b20d64c4005c9fef84016cbc520c005a080087165b5d88012080b5af0004148044080007f08000b30e3ced001804750c001808006b907eca4800408053db0177848032080041b137380804c096a5c3000018802c08066cd00349080280813b6d0000c080420800d2b04fddc819a05c908008e04b7bc00302fb6a405ae0821b09000dd0803a087db8500003c805a0801279089148813e1b02ac001a026f78004e0442e4000604f250000c097412d000028801201996c00040801445018c6c801e080044973d85080b0161590004056bb90000206ba7400426bbc2800900c062801681f49c80024080076d6a1530800c0916480042388b7400520801727013fb0807208060df006564820607a720054c06c388001e1b41240034080033d004c2c803c,
  0x802e03009fd4800c0236a4000a08002cf25fda0802c0e48c8023e0269ac001e165ff0000c0b2f980050c15598001632115c002a0377280008aad988001c0802197000690803c080015d0171d880a80801a17003b28800e08051cb0281bc81720a3d28005c4971d000782ac3a000367911dc009005065c01a2080003b080003d648b1101e202683c01e60801bd700700083ca0800509032274807e0d2b7000060801f0100099c800806b9fc000a0800cc700444080064987ec004408085e100c87480280800ac1007494804e08007db00474080500802f0b0024e08030c9d94000040947ae1000018805666895c002a448298000c34e46000160800277027e7c805608009c72aaa08803c36ee300052076f740012080012504d058806801b428025c080004774c40084bc135a38000c08007cd0023d08032135d3c002a,
  0x8040f9000b208036082557f0004ac800605f76800180818f2500120880160361ec00060495c0002a362e440044bbd35c008a080016f08002cf023db1005208091c100189c80480800095792ce481dc030ea401ec65c35401ba0644580074053e90007c0847dcb000498806262b574000a0800557217e608018145290004e08012d101491c80260801a21017f48801e0801025130394805808c075d000024803627f990004804d8e00018080492b0029708036080307901a7cc804e08378cd000078823a076a340014083589d0000dc801c0197f4000e0808675000638800c043ba00040080007f0820208032080483d0005d48024080563f0004b480360804ad5019d68807208004550a78e4809c0805e1300081483100824e510011c48416b3d22000400802ed30022e08014174c68002808001b10af9088048c871080024144e70002008026dd00d010802e080062b00f27c8014,
  0x2dfa80056b7f52c00360bca50000c080416b027e488022080165501a274803806e8fc016808010f1000dac803cdae9540022080aa47000318805008022e5008528801230575c002a080059f040de0801205987c00100800ed1001f8c80a460fd0400d87d4e2c005e08013d500b32880480800139034e488018090c0a5000018801a092f1400040800f6b04e12c805a08401b7000048803e74827c006609aab11000010802434c028000608d42401360abe70044ca68de8002e6c1164024e0807bfd0029e080280805e1b001770806c0807a0f0003d880680800af1001c188060060788000a08010c9027e4c80720f1bf0001214625c00d208076f1011508806e080103f0925f480360804c0700e2a08018202e5000160800aed0c65ac8018080125f02bddc800624cb880008080018d012a288060080067fca61c880100800089074478809e08026590a825c801e,
  0x80771b000d1c82100cec7401fe9a392801321983140016080003d1878d880260823053000074800a0448c80032c0ee3400062a7d38000a8ff814000606f6a8001e22bd5c0030080046902b9a4826c19eb4400360804327000968800a080189b0025d480240ec5440038048c940024408a9400f4080147100e7848018098c3400020806a750089f8801c3dc050003608928e500005480de142b7800084c4788004c08010e71e3d80801e083ae6500005480fc08002d762daa480f80c939403b8080074b0751d4801208027af0015a8803c08000b30396f08048080035b35fac0802a0801ac90838d4800c2625e400329e7fb0001e06d76c002e0efe98002c04a300003c03c128005e44229c013a0807853003b98801608188ef00045c807493e7d40112080162502a72081860d21bc00184b498c001e,
  0x3133c00100804c0d0063b4802a383880000808005d52653d0801808000fb0154c08076080357b0035ac801e08003fb014f288002196d5c01740807b190022e480a80800737547f34800a6379380096080069d371cdc80061784100048080001d15540080142b4a08005a085da400283e9d24002a08002ef03b280803c08014331ecf78802008057ef0295e8804e54de140076080040703c3c085eac3c734001c08001010183fc801208000d3080025f03b971001208009ef086acc8068b4baac004c0800abd2eb2f4805442fd2c001a0d452800ac0800d85070cb080a8080004308000530e070101bcbbd688005c080004735ccb0804c080271900f34880cc54ee20002c08029110053d88018034408000c080002fb63800801c08199f30000a8800c080076d0bedd0801a08001fd044fd4803c0878c9d00008c802ac13bb000280800fbb001aa0803e082bcb70000ac80640ab0d5700000c80a405a1640150,
  0x8003b3193be4803608007e1001ea88120080012508002ab019939019a08e22cb000014802a080040705b6f0821c0805c0b01ceb8809c08005ab21a7c08048080004f0800071043f31008e03a734001e59b518011a40d85c009602233800da07bc1c002e0802b4b0b0538821e72860c0082080016702d52880140800acf0075808070080653f00cd20802005ca200058081d401000150806608000c7018b048024080464300648c802a5c1b58021871b1f800540432d000160800e7503f5c4805004954c00820800d8d11cca0810a0c5e7c012c885194008202a7b0003601fddc00060801505296e688018215cb8005402be600038240dd0000a27675c0026080004f42da50800608005bf009b4480182545fc001061d45400e008098cf00064c85b008011051f1e5c817c045044001011d4140006082d9af0004b0800e06a45c00101dce8c0020,
  0x3fb238009676f8e400743f8eb400b80804fa50012548032083f5ab0000e080d807099001f603fb6402c40802fed00c24c81340801d0900416c803c0ac09c001608000df10a4f080260800bfb02f54c800a7535d000600804e170003f08038080024b2e0ea0802a503c84004228c95800ac0a05f000020c92e400280821d33000ccc801a08022ed0985e88196071e5c001a2394e8000a0801871009b64806208008bd064510813c0bd5e802a2080b6830024ec804208000610c6f50803a08000830516fc804208014d5011fb8802c0807dad009320804c952ae8002c080698900347080940825b310003488012081cfbd00131481fa100001d4a689080820800f170190d4803208002cf02c708800a082b1a50002f480361312c8000208015d7000dac80460821f0d0009d8802a02a4ec030e08040bd00ba58802e08131710022ec805c019cb40024059ce4000a0f86e8005a,
  0x80b867002a84806208002ab0081b0825025911002e20806a87001cd480441920ac004208003a1011380800a080043f09567c804a1bbe7800720243f4001203e5300058080131900dce0812c080025fb3c53880740805c1d002a20806cbee608000602c41c000c022f24001e08000b501b148802a48f76c004ea800e80022020a9c00080a349c005201e9c0006809da500118082a7430006c0802a04dae4002c779564000a0ed90000624d0d0400d295897800b2d64afc002c4d737400e476daac00280800e3b0bd054815e4257f802dc0379f0014e085a00b000114800c03672c000e08007e1002680807c091967500001880326e06d40046080121d0f8e6880506fa6b8000c080089b49d860800a08000f1080016704e00d001808005d193f0cc8054080062f006d8c80ec7938d401360b349000b4,
  0x807b370087788002025ebc001608001850345d880a808006fd727f38804408004270082f08046b2dacc00c0032b14006644fcb8052e081b9050000b48026081c100016081000f004d9480120801543053820800608024fb00b0ac80440919f4004647cd00004201a64c0014081b22d001fac800c081fd41000c1c803a080107b27e62882dc5cf2b000cc080074b002b08800e99feb400180b60fc0028080edd9003654804e01d4c0008c2d7148005a080574d00085c80309051ec005a0804b590008608046080063d007b9c803e08001bb027cb881900e90e800184498f800080800107080016f09b069002a01e9ac003c08007cf8a4244813607e9c0006e0802d43000e0c801c6c570c00082a59a400fc432fd4006008049b5003a04802e0800409024f48804a09a5dc001e242a8800240800617004e50801c96196801b0080080f307f688012,
  0xec67000260801525052024804808008274e832c801008007db01b9cc800c3081b4000608003770fdd10800e0892e9700005c801c6817bc00b634b370001289c59c0054083868d0006ac80061b7678008a0804f7503a27c811401d0bc00b208044a103c858829c080eb81002a808228080078d09ff7080289e91600038173710001808027af0013c08012d0b4840040080580d0009fc8036080003d0800455070e31005008ddd1d0000108142080065500495c800e08005d10097f0801019c350000e238f640022038f700096080224f0723b48060069ad400720c49e00042025c5c0078627e7c00784e59f404700803acd03b72c8004098d9c00080801ee30619c4805808059ed002b5c808c0cedec01bc08cf6c0162080357b01afc080280801b91035490802c108118001c08005090079e0802c1ebb4800068baca4003a0800287080038f0161b90048,
  0x800e9b0a94ac803e28cb50006ac2d354000c08bcfdb00003c801259ec20004a036cec002808002f907b48c8014085025b000184801608006cd0b1138806e0710e4009a01e0a800c0080094302956880c882b65801b0734a6805342a28c0001c0801c1310a058802608122ab0021ac80120816c99000aa8800408002bd005f7080420801367001c748024080015d00bd8480bc0813d9b0010fc800a31942800060817065001b9c802a45ab78001e0800ae700dc8c804402a73c00c0080ab0b007d3c802a0802b69031fc0804205068400100804c01000804800623e0b00050614d100066050be40010080e16d006654800c01a7fc005006e924001e0800f0b01ced0810c0800fd901b798817c080fdf3001000823ab135e402a405bbcc011c0801fff0011248022434fe8002a0801ae300654c8042080002508000350b5ef101f20806fbb00a7dc805008074e70092d4802e,
  0x2aaa3400de080061708006790031b100083856c0006408bbd80036081495f0018cc801e6df53000e4100001d1bb1d88054080012509096080180392d00006090c8b5000024807408001cd00841c8066080a723000d90823a35603c01c8080136d00257c81bc25109c013e241cd8007808006c5036da8805e01efcc0030081b227000a4480200802b3106e06c801e0804a5d0011b0803a080006d274bfc8030b343cc003667bcf00014080002f06a9d8802e08007ed0535d480540800b9b009dd4803608007bb39bfb8803c08001c101a3a080b0080058108006a3002cc10010080004708000c5094f2100de5f586c0096a0f7b8003e0821d0f0011ec8030081f3250002ec80164914f00006d0983c005408000ef0103a483e4adae1c00e608019db01853881c6a4c6040122c1b5f8009008238a90000b8804208041f30005cc80100981fc0002080109d4f2290805a0800eed017fa480240227140034,
  0xda3034052408155d70001b48024092224007208022f70062a880460806493007dac801a2df8c8002208000b50faddc80380dfe74000a0806e7b008880808c080279d005128803a0800923915e7c806001bdec001e38deb8001e080019108cbbc801401eaac00fc08011ab009c7c809a028728014408001b75620e0804a40328c004608574000260302b400cc0456ac002e03f480004808000951cbcf0802011ce30001c08006fb004ae8806c04c860002c08014a1004168801e0800c89007564807e080177b1b067080a8080020b047fc082222d3b5403660802e0300b990801c0800e210078a8809608002f5bd9fcc804408d333f000014802a0800b57002ff08016080152b0cf63c80300800097080011b03f115005608002b31867b8801008051e30042a880a408000b305489080707a58f000020800e1719defc8010080026b06074480ba076b78003808000c51829c880160800be15fe35c80d8,
  0x60f4d4008008226df00038c801e0803ea1023ab8800a8a204c0030089bdfb00003c802a0519900044080025f080048b006a1900520819f7f00009c80080800a61004c54800408004ff19ab44801e5df4b000600803b030483f081380b5f200012819f84003008007db814014804aafa138000c03ba70002225aa0c00a408002570a633c80847c721c000408008c3007944836c080009d080015101b57d003808001df044da4800c6c2fec001621d1280080029e18001e23ce640034b00a0c02400eb17c01ee081222f000538801008365800621a93240052080037708d540800202fbf4001e08000bf080010d06710100166106bc005a9b23e00018080004f08001010742510032bbe064007e0808fad0088d0804208013bb26062480360825ca30002e0807e08047fb000f14803086872c009008649fd00016c806008006fb0255a48022080006d37c6e080a20803e1d00159c8030,
  0x804e1900244880060803bb70123248012495f18001a05ea14000a08003e5054db08032052d240048080074b002ddc80a8d8d07c003c08001616bd874801011a3cc00440801afb0992d4801c0802f6f000d5c803c08008530164048062080017b00d4d88070075828004a12344c013e080b005001228811808000b508a1988020653ed8004e080041b003d84806009ebf400040800a3901b804806208092030032508364080833500049880960800dff0160d480780837b6b00027c811a08021f1007e1881684dc088000e0c3d6401b41fc6ec00c2080f44b0022008064080fed70002b8800e08527c500038c801e080cca30067a0803604fc2401142170ac000a0841ddf0000488024080f121000cf0803801bf800072ce6a8c002408001b708002e300dc6500340808bd90007ec81340800f6700f6f482a027c45400340806e03001e24806c100003b83e2548134b9c774019e0f17e00046,
  0x8015c50bec78801c080006d08002f910383100780800b3f034bc0801e080872f0001a4801e080467f00115880ea02910c00720610b00084080010703694882dc237b1004c42f32b80064080018513320080260740cc001608038d7056bc880080800c89251ea88022080552701e3cc80361a6388002a08002ab6eadd4806275953000465289fc000e21e548002a53533400360919b810000388018165568004202818c0052080125f0942f0803e0815f97000f4c802408002b3080038b00727d00720805273001328808a01d254001c03d254000c0867c8d00003c804a080a4c30036d080280df500006008005cf0030c0816808001af08001bb03471105b808005f300ae00800808176b3002a7080420802fdb0004ac805ea3a790009205fd2c0004080019100f2f480fc060ce4002c080028108003f101b50d000c08001f30800259015acd000c08022ed00625480121382600064080006d080043f057af900500800c251bc1788058,
  0x83a5770005308036358e7c0018080ee8100010c8012080b93900a870801c080099b123a98810815b8980020075ce8003c08001cd0291708012080047f0037c480960adba0002a18bf2400365c12e00052102084006608034c9001830801a0801a1106512c80520800dab016968803608100b10000fc80563ad68000a854fd900024080062f015c88831e34cf64025e1a5730025208061930019fc80280801795000ffc801a0801fe1122588807008000a7080026b02c8f900660802bf9000c9c8084216d7400ae08db880048031b78005a08032ad002b5c800e0348b8004603bf940012633948002a080f563000aa480080c87bc7000004804608011813b39e880664dedac001a036d58003009b8a13000008801008000b501e7c8807e806e5c00084e961c005e08016d9037bf0800801fd60001c08223c3000d688050519b480072082137900025c801e,
  0x2222400a2071688011c0800593058eb0821c08053630002c880220800eef0013bc80180800047b12c64800c115974001e33b9d0001a0801a9300706c800c0a5904001e45ca4801b663a48401bc080217d000934830001f90c009408000c1022a4c80020bbd98003008002b3103538809a08064ab0007748012080010727f0008042483abc00240826927000174800e081be29000098803c0800b891e3e6080100800dd5001c8080125a935400380802f0900259c8052080152b354828801e0800151023d0c80a803eff40036d2d0b000026a873401c2080015105cf98801008004c701060880cc06fa5001020800b9b02685c800608003a1009c0082a0080022d38acc080660801b651b8f348282042b100068080222b0048e080600801c99000b20804208001610a6144803a08003d70a04b8805408172630000c0808008001a3029540803008047b10090e080be03e49c000e080037313fdc8800c,
  0x8011c3001cac801e08002dd2dfb1880186aba88006010000253ec2b881201db14801ae0aca85f00000c802c01b3bc003408001257b417c811698a6500588081dcb90003808052082fe0f0008ac801404d4040036081f26700012880280800101080026b0394c9006c27ba60001216a79c000c09b754000c1bd7040012080a3db0011b880060a7d54002a3578e800a409e80000b20809feb0041048008b21434005e080006d9469508044090e1f700003880ca0c7eb4000e48c7780054080020b01d1d080343de6a80032080ade7000964816c0804553011e5c812e0903e13000050843c37486800f623cf9400a80a80cc0050080121f0122d48018a352bc002412bbcc002854d8240078b6ad7400660c4428008a080139d08d654810808f79c001408111290008548016080061701c4a0800e0800fbb001fdc805a08006a32699308082,
  0x90c964000c2f6464001202b6d8003004bef80228089c84500002882620893dc02ba08004c1906040802e08424030000548006087745b00007880a802b9c8000e2f1bb4004e080d7cb00181080041a60b8005006950800180824a250000e88018055718006c080e3770054b08016080ee0900573c805a052a10003c0801f0d0786d8802408004696d7f1080060335c400081c1be400420800b3f0049908024080011b080092b00e069012c080d91b005290802e080029505bc5c80260800fa30376e8802aa4c144008e1d7f480564c0a3b0021e31fffc0100080006b03e9f480a2080022d16bf90802a0803d75004c748038080236b005b54800a0fb4780002080a4ef0004e4801c080015d04f074800237226800460811d8300024c805a04720800064394f4003297c3a800344bb400000c02c958002a02076c000ece67b8011a,
  0x3ab480002aa7adc0078083145f000524804217ca50002a019f04004e08004c705b7c08030081d6ed00016080187cc5d00100080010f01e810801e08016e1078b1c84e60800c9d016728804e08590390001a4802006d1a4003a3223c8003c080011903e760802625b4dc000c0800af100512c801c100000b08000677988dd00067f3db800721918140074063bec007e0805399001090804e068dac008408002b3043bac806c08009f501210480b40803fd3001abc8250100000b0800115986e4500de080be7900345083d40800a670dad28811e0a09b1f00000c819e0801a4d0046b0803008000bf0c5c108044080068501efb8800408c8e000200dac20004c06a158001e080b56700099c803209a538001e08005511f219c8012080157d005e2880423e4eec00107a8bcc009608006650c6048802c2465e000580e96d000c60d7514010e084fb8b0000788026070384000c,
  0x80f359002690803a1f7b740030081405700011480060800061080007f4c2f310060080060d06d83080620802fed04846c80a6232d40005419b9a80048219eb8002005c9a804ba3a635c018e23318800b8080b705000228802c20cad00016080028d0260ac8026080059f00fbf8802a080001f09c784803008035d500c16c801e04aed8004018cd0801280809c2b000968800a080bb4b0048cc800e0807385006d18800a132a4400de0fcd68007208009d900390c8038080310300395c804e0801a6b000f88800608009c7004b7480060800af301e11080580801ee30a26008012087c31500003c80440802f7d00064480f40de90c004e080119b15c57081c209405c04a608003df019a00800a1000035080011b0662c5000208012bf02c668804855c1d8008a5c3fa4002411db0c000601bc70000a1cbb9401520803079004028816008001fdaa32f880181812d8005a09828c0036,
  0x8010f1001bd0801289366c0040080018d00e28c802608010c1418e808004080044335e7e8801e47c634005a08009490118f88086c250dc00461033b0033608203db00021c819e080187700df088038080132d004cb88048064868001c0804253000c308084080041b003d9880240800301169d40805c0801a11013ee8805209a1d1300000c80bc08019fd0355fc83a616cfe00036231bc4000e084d92d0000f8800c5b7600005e080f9fd0011ac802c08364fd000284802a0800db7002e288010080014b0c3ca880080821be1000458801008003d10044b8800e08029ed00142c803c0678bc002e1f92780012059b44007408001750fdef4804808268ed00026c80360c9c5001d4027fb80174080368f000c40831c0800abd0034f880ae219c3c000e080092335c170802834b240000c08000611fb91880440803c85005ae0807c08000590800683052579009e0292fc001e08021b30ebeb08234080066503eb28806c,
  0x1c25c002e0801e49054ae081b20800a49d61174800a08086a70011e8801a044d44004c8f9814001e5b2de0001e08006a1b14be48002080136902bf6080100806023004d4080d80805df10024f080120f8154005008001cd0800265009a65002e046cb0020a0e390400540b39f4019408040b100057482220808da70019d88004080046300f9c0800608033d301d0ac8038080064d00413c807808027c50023b48166080080500295880d8338b68007801b9a8002c23dd10002808369df000540805a08063c102508c800e08019db00f01080280801c2b07d6a0802a01d49c00140802e5b02e0c4805408006d90a081c80ac31644c001408319c70007e4800c0841ef90000ec8084812bfc014408037a3001b348306080030101299881cc080074f1301708014087f65100008880960fc34c000a08001cf02a8b88024080239501f080800c05836800a20e3574004e0800ab515ed48801447de200078,
  0x1a231c02b208000e92e8a3081688d178000428e3bf400786d179400481a9af401b6080002b05221080120e3d3400840cd654005a020d500022b6669400780801a0500af4480360801da504c830801e0800a7b010b9c801808009e30a0ecc8006080018500da28807ea5de0c0024080005903609c801808033a100b7cc8062083783b0004a0802e08032a7009a8c8048b098d40270080217300249c806c0d4cdc030e34696000a6a3dcac005408009c700e634801a080003d09a26880460b69f40048080018501e8048008080094f028e4c80042cb55401320a91a00012080132700450c805608002bd206050805aaaea8400400805cc301f0bc80686f190c0012080211304fe9880de66f074011a080c27b0002d8801e06f1fc00e40807361001e9481f2030890019c08021e504d4a8803201bf04001e1d2a78008a08009fd041a8c81d4,
  0x140a9c0246026520000e10c33c00400a01e6500000c80362aa338002a01c2540018042e040068082a8750000bc803c835cdc005a02dc380042080033b0b719480040810e2b00045c800824016c000a080100f0028c8806829da58002408a1911000050804e08001193fae74800a08aa7c7000060800e03b9240066202bb8008a080829300aa5c810e04a2a8015c100003b31d3508058c7212000e00800fef0a0220804e0353a4003a1abf500084112f3803fe062a7c0058080016100c2c481bc076824002408009adbfe1f480140906b8f00001480340817ff90002c4800c08080a500024c804ac1fd6000220801349050e1480060804d1b02fe5080600803d1b00d0b0801a053b24001e080127d00a1e08022080130d01218c803608002e7006ed0800627642c000e05d8d80072080988300d0b480820801b830172e08098089777d00007081fe,
  0x10000111739e880840800dc9015ae080025547ac004e080002908000c71b8c8101e00848f41000140814808000b505115080180d4100000c09f6589000018801a1d2acc00b205205002a89a4800002a5aba2c01cc080144d0017ac800809412d100002c814e0207480020066248001e08005f30149d4801008023c5022ac4808608024af0483408028248070002693abc4000a9f1710002408032cb000858806803f74800c402487000187ac340005c0809e510013a8801c0800761018ff0814608008216206d4813045ea5400420800065040fe08056080099b00467c807cb3a87c015808052150138348010080351700081c8074080f6eb00494c8042080002f0be000801e08001a304973c803008002ab0268dc80063308f800640800647adcc70803808004630b80608034081cd9b00019881ec080078d0688e081980b4b7000620882c1500008c82080658ec00fed966a0009a,
  0xaa19a4008408248f5000ecc801808003fd04e22c8022da3d0000300b67600014083066b0000c8802a06c9d4008e08009852d4158809e2e7b1c020a080141b0be1c882e02d90d8000c0800869025f2083540801471057108803c08001b105844080180689d0000208001c90207ec8012080011b6c53d8807008000530614b8803c08003b93198908020080028703d3d0801e9cc5a4001608005c9003eb880ba10efb400868d1c5800780587d8003625ec4c000a187de8000e0802e0700b44c80a032147400140aecbc008a3700a000b803819002040f697800aa06c8cc0202080001f5ab0d0800e0800985003154809c0fe06c003a08016a91fbfd8808c2d3a1000f00800251039f7080d80266e000067ffebc00100c489c006608028030691088074080003b04ce40815008006f703df60800411521800480a42680030,
  0x80031d016be880c608ae5ef0000a48052080010d074838801e080015b045204805a08003f502d168802c0800935b2f46081ea4fcc140062083030500050885b6080062367be6480240800f3100b964801402be9400280801367032e748008082b05d00023c80364d5ae0007608026c30e0484805c080ff8b003db480c608005a78673b0800411da080062082b7ab0007b480a806c41c004e068c38002e0868d23000054801808001df2a5d24804208003ad011da8802608069a3013ba480b2037b1800d2080016108001e702bd7d00020805b01016570802a08d58c900001c8018d3cd24009a08a8109000018803e0838cb900010c827a0800c6d0105a8850c08eaa8700005080040800f6b1a9748809c9523b00048081a8e100048080020800d55002f1480120802f0900c2a8807003ed4800500800a39021aa880cc0c6bc0000a1e2d6c0006080004708003131c2ea1001a09a0c4006408027e30754a4803c08018e502a4a48054092b2c0044,
  0x213e58007e08026d50c2484808a0820593000198802408182c5000840801a0810567000e2480ac0800dcd001e6c80e418b85c04b8222d04000a08056710313c8803202e0240010080115921fb048230020fb400d60c28c8004204898400740800cc711cb3c800408039a102ef1480122313c0001a7c31bc007e08008530052f08010081027d0000f0803e08001510947e480700800053090ad4801e0199f80030080130d00f7988030080046301a47880140801693064eb0803c0800ed103a7c8805e08001b101313480a86ddbbc012208053f3016e28806a6811d4004a0801d5d00ea4080e808004bd0214b0814003c3b0046e080022d08002ef00ee65002a08000838c03c0801c094fc1d00001880240852cb10000c080180800acf002d90803e034b5c001e08865910001188022086e7400080800bfb082c3c802e08011693cbe08809608002bd0dd574806003381c001a030c280004080238f0631808074,
  0x2af5400b003140c00b40801655001d9c8084086ddb300004480100eae940020080038f02623c801208174d3001688803c1ab9d0000a0805beb011c7c803c3bdf84002a08001af309f308036c49344007e021b88007201b0fc002410a5a40104594afc009a0800ce516f740800802cc3000460800305080064900b76d00e40800f95074d9c81a406c44400300822f0300018c80b6081cfdf0002a8801601ca1c0014051e0c00960802fc3035dc8805a0c1c84041808006fb02aabc802c080e995000acc8006068d80002a4d0e6c000a080e9d70059e880660800823a401cc802c422e3c005a08020110064408046058ca4012e08000e51f632880460800283075abc800c046e6c0002080061105b8d08054789748009a08003b300471c80b6080889300716881daa279dc019e080e4d30007d880120800d81001414800c080013d0e4c04802e08000b52233e08024,
  0x800191346ea880f00801f97009a388062b9557400100e000400780801c4500195c80900800097018c0c80066d8a68023a080b8eb0049bc804418ff34000c080115f000df48024c97174009408000ef01d19c80020235f0004e08012b503341c80cc08058f100031c81960800449003c9080380800a7f00e3c08042080a37b007364803408012b31147148092080b4b5009170801e0676b4015a08000f104bcc083080806d99001310802208012af0037d4801e08042b500d5f0801889e200000208069d300116c804e774220000608fd2490000348010059ed4008c025c4c00ac100009d042aec80080800e9501c2dc80940802d0700b40c802001b6340034798d74006e08fe98d0000588084032300009608439b50004dc80220800a67001710805a0813a6b001df480a2bb30c8006252250c00220eb1100092080b33f0064cc867608002810e1a8080202f08c0007c080011b0211988006,
  0x405a6c00f6022598002e02c9c4000808003fb31addc808410b41c005407f41400e806615c003671ef50001208148ff00057c801a223da800520c8c9400540830c770000e480e4027054014a048ed0015208103490045ec827a0800b510017b8820c08009c700c56080640822bef0000a8804a274b2c00a20800cc7004cc08040080018d08004c700dec10092080032b06eb248064080077900786c805408000a30dcd94803c080177b201d448024080661d001ac4800e09dd3000065d1c3c0042079f40001e0a34e4000c01b3a4007e08dc17b000070807e08086d700437c80d009ba9d300000c81340800ce3008624814208003010051a880300fa0c8004e0243fc003e080028d01b8f08072080161b034a54801208006bb01e158801208230c01680eea5c0022328a10003c08006df008da8806808507730001488006b7e71c001001e56403a2,
  0x236f64000e08036610172d88006080394d0041448048260d2c000a05c5f800362b58dc0050081a1d10000bc807233fe080022080047f010b248698150d9c001c08066290002ac800c080009d0175d480120801ca50128a0802c2243c8001e080041b6df0fc8078108724003a080ca9d0016f8801408000a30463c080460800e1d00c8dc80c80369ac0078094523d0000148022092ffc1000030805608149ef0001f4801c0809c230046d4800208001010800185135bc9002a0610cc0070080042d30d7dc8044080065b002944800c02e85c00581ebf640006080c1370008b8800c146d60008ac05f34009803307c003608002a108005510105b1002e7779b40036080156b26c1d8818c02a99001b00805d0b011eb0823c11b2f800b8029208002c03127000420800b1503f7fc8070029f04002c01e874005ed53bb800aa080041900b7a48034080075719c74c80d4,
  0x64ee4006e080cf07000c4083c60802ac501d89c802221a8f0003008349610000f080080800151022400800c085873f000028801c16e7b000182b848000260860c0d0000648004080386500b814802608038cf005060801008004070060c08014be8e78001008003e50056e8801206816c002608002930087288022080116f00177c805428091400240808ddf0037ec802420b0d40054080004312032481220801a11006e20806c44b988012a365fc401d4085779100018c81881deffc049c085e4f900003c804e080127901e3a880180300180032079fdc0034080206300231c800e054af0005208a78c002c080dcd3000bec81ae0d2c480018080401b005328800c08762610000f0800e080273703f68c801808002b342514c801e08045c70035388016058df400202c607400a6daabd0003e08006550048948048026e3400c008064150140bc80d001f3140060,
  0x1d6980005403d95800de1c6de400dc01efb402420e42600334080040f03a51880f008015910f505880380278780004356be0000e5da114003a872850004446e2f8003c5347d0002e085f51300006c801a08000b536f100813008032c90494a0809e2f88dc00602a90440036080035f01f4a8805857ac3800d287e754004808085a50077ac8116086475700002880780800bdd0618288154080086904899084440a94580044210e80001208375ef000704800c080124700350c8034080ba4100026480082351a40022082ce6d000108801854cf78000e0bdd03500000480420e25e80052080003d080007f04464d001408001b103e42c80120978980066080028d00c2248022270cd800080802ba5000ce880642197e0007a080085d00df1c80241262a400c0cdd04400fc14107403ca026148011c08007db3b72608022,
  0x34426401ae0faf80000e0800355181dcc817849e4bc003608049b500268880740801feb002ea0813c02bdb800e008002f50082188054092ec000104cb2a001583cd4f000220800acf08838c80200800fe900230c807211df58004c080215f0b0430800608000430ad91c800cad8344004207a5c8007408005d1003e20804208099fb0001cc805405a0d4002e08002f940891880440287b00084962fa801420813967002bec805a08a1b0900003085a6080bb2d000594800cad74ec00303ea1a4003e08abaf70000508030080002f060c108016dac514004a0801a4d0162d0805e080b0bf007824802a153f60006808015b5001390801e0800f470d07ec800608008bf4951888012046a9c002e09333010000188006080010f080024103906d003c08008f5040e8480020644000012082088d00051480040800e1701ffd480080c82c9300000480640442a4001452bc4c002a,
  0x3ead800420800fd30522cc80062687e8004a08d37c002408038d5023654806c06180400280804b5903d524802c22033c002e476ca0000c55c4b8008a080147500510c800c0de51c001208002f500e1d8801e2a749400020803b7b02bc28807c080006109f000807e08004e100d85480fc18093c0038080068318aff4873008b9611000024803808d420900002c80540e66840006084481500015880c608041e701eb9c8016086d6cf000060801e8a93e4003808000f10706ac80040816a8900171c8026080112d0126e08058160ad0000808000a701d4a0802a080bd950009ec8004080006508000831dd2350032550a2000120800da300c25c808408014d5000a948022083084d00021080020817daf0002bc800c087d80900004c800c0991f400040803c1f017904807a7da8c00012080b069000b0c801e01bfa0003c04f7c800044954e0004824ef1000ae08004bd07427482cc,
  0x994f0003ac04d34001408038a7056b24802a0801979000940801008000a722a6a0800c08006f7003cd88024080015d0dfec0803208002f500578c80605f694400220f4968004a035aec012a080138b0822308206020554021c089dacf0000348072080010f08005cb01017903e805f658004e080004929859c8062080374f0220e880ba0800b15002b3c80a008004270046bc80122283c00002080077902b1b48004532d7c0068080c6410073548010080398b04bbc4801e1de2a8000c08006fd02a3f0803c080848b00a848802697981c000c08e4ca100001480640800233d90b0c808013562c0088080a4ff00db0c801408269bd00011c80fa08230e900102080ea395e44006824dcac00ca0802d61003ee8804a05134400102c8ac4002601ae88060c1248500112d7ef8c0012080bc9900067880068b3e24002c20b0b4007808094a50063d480122aa2100094,
  0x2ebb4c006c01a5d4001a08057230006c881787299d80036084c3c003e08000534303008004172ba8004e022ecc001e08013870ca0e0820608016750b2ad480120804d51002690800406f3a800120800b8d653664809801d1f4008208004491f485080386c78e0007c080d03d0001f8802a445ddc010e0824629000378843408000ad02837080900f2770002e1ee4fc0032080694300145080ae0e382400040869331000054800e08007570083b0801c08005571a9f28801e080079d04e4bc8098080134f005dbc8042029b7800342a2e2000666a086c00500824ddf00023c814a185360021a7e401400080806b93002e0c809a0800c5f2ba358800c48dfb000906860d00042c2d27c003008004b102694c84f80801f7b000c54807e081e57500096080260258ec000c02560c007808035bf07f42c802202ae5800140874d730000208078,
  0xd5ad94000c08002ef11177481d408009fd0045b480501d94ec00160802543001110804a0f1684002a07edd8001608000e923073c801e020280000c080867d002268801a1d90fc00826d2090053c0800be1012fe8812a0806c910010bc8140080017b30008c80240805d0b003ac480540801ebb000cf4808408012b500751c801655704000e60800649090f0480120804165000730802a08a018d000044803c0df18c00160816471000c78801e0800dff0053948018053b8c009001b054002a080b377001c68805008101f50001588036083c9e300037c801608067030003c08126081dc51000144806c08081df00381c8002600818048c0807e0100218080481108f003cc080d5800120801b830452cc802a0463a0002a02b1cc002e080de0b0002d0802a293874000808191170003d4801809c19c002e0803be1056f4080300806faf0011a0803802dad000048f7cd80042,
  0x8016bd0062948018080024b00e1e48044080020953e4548052032fd0001258695c002a037908000209019a700002c805a080911300a8a0803c080008301bfc8800628c42c0052080103900298880140b3b9003b4227a6800de080df990006c4808ed23f90002627b4ac0010132084004208044590017a080060800eb70140dc805a0b81a0009008012d10dd1c0801805c610003e080be25005654800a0806fbf00d2008054080060d01a4a8807e0802c69000b7c800e153d40011e08003010076d4806208002dd05e84080220cc15c00121e9c18002c9cd180005a0b26f40112080013301be5880e6beacd4038e08023330fdbc080140801d2300470880540800685004bd08048097ee0700002081980801d991469b0800604bee4000c1a11fc000455fd94009c080d523002e2c802c3cd3e400104030bc006e081306d003458807c735d800012,
  0x8112eb0014bc80160800fe900f66080a829cdf000249b6c8802d00809de700103880c8081e5270005a884320711ac001c0807d53009eac808419518c00aa0800463009b6080121b0094000408059e90093fc8054089770f000054806602f1c000cc0801433001a58804a025d7400280802329030fe4804202a24000120802ec30015fc8006100003b4e03308014085cabb000098801608001d385364480260815035000e508004080085d0039d88062098065b000014802a0800aed0066b0804e08a0bf100008c804698b818005a01a43c005008007ed14d944800a08000176cd2c08002080007f08002e30c62750042d9dc38003c08103e10001c0808410dee8005a1dbeec00be080283d000e8882ee08029c302187c801e081d2c10004b0804a0834b2b000484804e08000250c1b40807e081013b0001dc801e080585b022b8880600809c110008f8804208cb040022027300040a08017412493ec805e08059f50006f08042,
  0x37e5e80048084378000c0800517005700801a1d1b9c0082080009708002dd06e44900020886683000104801c080568300966c807e9188700036270b94006e0804be50042f88034080041b00d3e0805c08024af0924e8802801e40800440801fb501ab30806c080377f0018f880280803d8500d848802c0806f7900407080a8081248700028080c60806be100289480ca0346200264080199710bd6880440801c99000f5080180800fbb203ba08018022c30017e0ada84015e04242803ba0800f7f0379e4801c0800481016c2c802a087e5d50000488036080187d136c5c80383e5de40004080540d00039c800e08004490204e880101d02f8006608019b5006edc80300c2bbc002c0800443003694801004e8dc004a084c2001c80802afb01ac50802a61c934000a02fb9800140807e6b000280800a0813b79000474803c080060d008214800c08007db223f2c806e080007f0c6b00805236417c0008,
  0x80183703e27483240803aa904404c80920831903000398805a76cc6c00160800e71001de880500801d41000818804816ef8800548a451000400f2430001e0835aa1000084801e0b3b08001408402f50003b0802829f2800008032410003a5b104c0066bae37000080806403001d20801608001990e4e1c80660803dc10005b880263f307c007608001eb25cb908014082bc2b000ba880060872fa300002c80781f105c01449b782c04080800a85055f3c835a0809319001780800c082c947000488803a0800a9908b6bc8018080023b0081fc8050080545502a87480102809a4000c0834c2b0003fc802a4dba88000c080015d08001a501b781009020202000660801a170214448072405b70002608019150092fc806005faec000a08004630035108006080004703bba4801808001f7231ce480020e58d0006408002810094988026081784b00289c8142080031300769880fc359040018c,
  0x8004c10c7b6c8008080051700bbdc803024638c003608001b7030a0080e208052c30021fc804e0882c75000120803c21efe8003c080013d180f90802a0805df1007134804807464c011a1bb62800ec05adc001f20802429015cec8196080f89f0001b0804a080169302c82480e208011a541f5988042080013d080023901e65500d4080009d16fc7c808208e9f800b0064888002a07b3a4005a08019ed01c84080540801a7b00d768801c0800115064ce080da0805ca7002bfc8108080033d03ba7c81a8083c1730000fc800e0801231472f3080340711780030080378d00fa3880428b8ccc00480802d1f0abf54807209981000420804b1f000384800229fa88001e45f244003c0800e171dc51c804c84030c00e0107ec400840800e2f4700e4815a08412000260bce59100000480160264a800323990f4004e03d9a8001612177c005408069c1018d5c82ac2976b40174,
  0x7a46800d60801d410048548036977dc0000c08023450035e8803608007d34ff11c802408021c70010a482305470cc01740feb4c005271de5800aa5ce30c0058080503500509480fc08eb303000024824e080f4af000790803a08ab373000024801a5a672800340802b33023460805475d728006e3bb0340010080025150760c800e08414e50000e0804c080ff7f000168801410eaa000480800e270051d0801c0801bbf0599e881340801ec10044b080f00800be105545082e033ad70002409a12800685335280010080684b003a98802c032f80000a09f42c006208003b303678880b208033ad00378c806e090e35b000028803a080dc3100410480980801e3d0694c483360803e23001538804c1050c0001808006cd3a353080380e30e000b4128098000408002ef11b2908030080076d03327081b2080219702d3c480f402370c00ea18c0f000140498980016,
  0x1a13c000603b0d0001a0801f51003074804603eeb001320817c8f00012c8012088a8ed000108837e083947500024c8044d27c4c004608004eb0b49d8800808001fd00fb08802e0800425d38c848078053c7c015c08000e905361c80e4080006708003710f0e4d000809261f900001c808402a8b4001808001d3007afc80c608059bd00410880480890a4f00009880780a0ee8002e0802069000a8c80367fab80003605afe4001a55b1a0001012f8400018089c4c10000308056d1ef84003c0800277c45f2c80360800061083b00804c9eb9980014210340006408000e9012a988044100006d0a5a10800c7d2198001808004490097888012404e34010e0bc70801d42d2e4002560801bef002604801a0800517003560805e0800e1d04b8dc8068080087174f32c804e0800b51014de880585b2108004201f16400120800f430056a080140800ac10050388006080098f00707c802a,
  0x800bcf001794803297e358004c08040eb00432080600c8fa0001808002650a1c108032834a34004608015430ecc408044082740d0007d88058080003d08003b303e419005cb0a7f000d809002af0000208204080068300f42881aa08009f50030d4805808026d5008a24800284431000280800745004ec08084090488b0000188030074a180008d73d38007c0801b2f00633080240bf8980054080cd5b000ea0805a08083a700933c803e734c500004080001d09f6d8803e0810e8f0011bc802a01f34803727a3d44000a080071f002e2080aa30e504016e0800fe90055f080040802ea3002dd8801808016d9001728805408604ab000090802603ac3c0034b8e204003c08011a110cecc809c2bc0ec00240805cf90063fc809c8cd174011636f1c00070100004729ee608080080026508002e7009e61000a08020c514685c809c0800805b51fc480c80802653003ecc802803a824003808002a1055e4c8034,
  0x80229100071c80c601c100002aa6444c0066084fff90002e0860a0800cb90021e4808cbac974006408019db012b94806607c1a000500800511012980800ad0c80c003011bcd4001a02c4f800040800cb5007ef080b40676f8015e11b5dc0016080055d050280802a080edd70010448012080a1c5004b7880300801e13000e5880380801c270033c8803008007c91d63a880ac08000f107cf808024192648000e085526b0000d480b8082e28b0000cc806601de20014008000e301ee608064d3e7f801220805afd001b1c821612d9d8013e9ea1cc00e20800515314fb8813a080032b02f2348010127614003c075f54000e0800c5f26a7c080300330e00052080138100246c81023c9fd800de08072ef0009548156080aefd00549080a4080106900185880060289f4002216f6f8000c08368570001e080720828af300018c801a0815583002e18811a080217d03bf3c831c,
  0x6882c00240800035080006d2723f500180854c49000324800e08004c11ed450803a0800107262dac8008093dcc000c0800269011b3480222d24f0000e1e5fa40114039034000a0488b8001e1c2c9c00f808009d9017044800a0802d49002688801208000b5321f54803e0b12acd0000088024401b1002bc0815f670000a8803c065940044408d6d51000078801808000e305f71880a45227c00106081acfb0003fc803e080038f011db8801c5ac3000032087a32700017c806c08698c000a47f2b000780803367002c4080200802c9304bc808018080a99300b110803008008db7f69108030080062b90cef08084080026900fe18803a080271902763c801e17cd48002008011e70454b8809c0800d550801a0800c02b7c8007c15dc5000da9c6cd4000a080283f017718804e10c8cc016808006790793ec8066080047f0235b0801a0808db50003f480241a213c000608062db0040d8801e,
  0x2132d400161560f0001a030d9c0036080024b0980f0808208001cd011874804e08039b3008d9081ce1d102401561ff00801a0112df800520b9ea400140b79117000004800a08000c72438288050080037713b3288010080576d000678801a080769f0002cc800408005993a515c80380da5c400f4080061f006084803208245e10004d0804c19f3c80024080428500069080f2081c4a5000ac480a8044a5c039c0d225403424f3be0007e0829f7100010c806008007450c38d480160801247008e3880322760a4005808030e50007bc801e080060701f248806c081391500165080140800bf500c11880280819379000318800608015c1001b0c8012082fb550000a8800c08005110066f0801215f69c00ba0899463000018806e080013d00fc4c8034080015170326c80500d0ebc0090080097705845c80c408002f50800685006aa5015608003cb1f6d4080d80d90b003620808b570035e4825e08001df99a9d08076,
  0x9927e500000c803c08100a30000fc8002080011b0420b08078081080004e08003d7024f1487c2080074f2d9da08078921590006408dfa9f000018800c080359903bd3080120a098c00060802a1d00072080960654fc001e0800c61352158802609d73c001c08001b10256d4801408009490b6abc800a0800dfd2dd9f8812e16679c001208012cd0295b8801c08000b3146280801810ee70006c7809d80044080802100257080848a02c8003c08000c70ad390802a043c04001c08001331279ec80e644d29800b20806f7900020482cc0800b8917f6cc800615c070030c2dcf580058080290301336881ce0810e770005dc804a0801039009338801c0800b993a40a0806608124bd001ecc8026081d7800060b7f13900000480281725fc004208024fb042bb880501adfb8001882c1a80022080658f0043a480660444d8000e08003c70f773c806615626000580801c4f010c50825a,
  0x164f10002a086876b00012c800c0800137080027702c69500620803d43058ca08070080017f3a230080de080020b007d94800e0342e800641a5b6000c008000351960e081e0080022301b4e08462aea8fc005016b8b4014a08004e13d6658803c080362300b2f0803c033da8002804d9e800440800175a5ece0800a08016cf002db4800209f788004c65ae1000d80bcd00002601e5fc000c080732b00b63c80780e3f3c005846e03c0080090d14f00001480640802777014c1c804a0801e3d0066a080420926055000014803c0808f9f00eaec80780317cc0016080a5c5000378801e080010f0355748048041c0400560800ed5029950802a080044303b6d4809408792a900012c80200814f950000ac806a08000d329d18080140802c9f007ad880781ffad8002408005097893e080225ec6d40042089bea90000188044511bb000340801bd11167488050080903b00078880784e3e180076,
  0xc9c65000123114f400880657e4001a1bf248001c99b850000808015250f1ae080300c6100002a24089c0036816bc00004052518001a080517900196c801e08003130455488010020c88008a080205f002eec802a0806e81004ec08014086f9df000028805402cff0004628533c007887e8140018080f8b70007d480200805c4b009e0c8046248448000e0801b7f00bd8c807c0800649002b7480ae042ca8003e842a1c00cc080009d06259c86b845c0b4000e510db8004808147d1000ba8802408137b9001130818608016330609dc80185bfcb400a06f71f4000802725c000c0800b5d175f7c804c09eafc002a2491800024974ec800c00800119327cd880440802e930015d080780209c0002e164d3c00320804fbb001d80801e02dafc00049cea6c0048221f64003c08000c5013a4c8012,
  0x807f190004bc80360856c8003808082850024f88004080079f44d330800808000ad2be1c0803c08025f703c8488036080b60900021480060203500022080008908000e308efd5007e150450000208000ef031054801c0800bfb0056f48072bf6b500042080056500b7fc80022914d80034032400003c08001c97b35588068161798031c080d95700288080382b985000180803a4b00dd6080280a0ad0001a08000c701c4e4803c0815911000a64800a08000c1080017f291991005a0e4d2c0044020b940010080bf33006b64816e0803c0d00043883d408009350023f080642231e800080921c8007c043f2000240309d80032081479d00200c804223e8100022168aec002001d77c004608002c5b02b60801207932c005608029a1004a90801e080079f3ae1f4803a0800c414939e08026baad7400220800481448e90802c25afc803ca060a5c02a85e0bec0042,
  0x80570b000f008086080013302e3f480600e197400040a3a02f00000c800e042cb0002a0944b21000014805e080046915f0008012080052702b0a480140805c2f01064c80de080438d0018c88094843b7001320801607007a0481588a278c01ba0887b801a008062ff01e028813e15ca94021c04c2bc002a080025907c600801cbe1b38002a609b7c001408014bd000ab4807808003291ae1a4800a1422d8000e24ab8c00760806ac1016ec0800608016ed02b5e4800608003a1022848804e1f9d64001a0802e25009ce8804c0801ec10a1ac08044553eb80064301f5000600753900084080be9f0046c8800e080416500189480369cb1e0005e080c3bf00492c8102080c4f1001c2081381a65b002d22074dc007802d4f4002208027370088f8800c080001f08001bbbaea010008080a6b50003d080540803805006c5885e8b3d0e8000a08002d700b6dc8008080440b0078348010,
  0x45a9a4000603f450001e0800bf5124f74800807190c002e26ca18001e337bb4075017585400d2997848007a0802309020e24801010000133105cc804a55be600006080468b000ddc80720802b270b9650800623773c0042473da0007e01a6bc000402850c000823c414009cacb4c4000a080138b001c80800631b234001a08001b19bd34080a808e4500004187728000c86d1b0007425a87800302b39b8000c0809fa30007d0802a080166900176c81420763980068080015d13329880540802a2f0006a080285b1c70007a08176e30004dc80dc080691700035481b88dc34c00580aa3fa300000c807808030d7004b9c80ba0431a001221258940460080a111002424802c94a74c001c0a5e4c0014dac8ac0022020d60000818b59000be0898a40032023fb00058,
  0x802275000880812c0a074800de08003d1016774800a0e27e8004a080194500c3a480422132c0001608015b5007efc801e080c7bb0001388024084c30003cb5cb48001e0802f7d03e34c80740808551004d2480220a263000240353e800320800e1700affc801c080135d265fbc801e72f210002605c4a4004601fba8003e318e0c006a080560f0004f8803801df1800f457e01001b2080364f017fb483c008000610505c482b204836800280800251080037102e639002604ecdc004614ad20001848969000320803e11001b0480a0599784004a1fc658003c7c0640002a1fd72c005208013bb009e888006080bc6f00a05c8024780144005a0804e9b006fc0803808040f7009f1080642fe3380008024a7800540801619005b70817e08017f512702c8006080090700afc88030080529300db48801a08009f500ed048006091d5b30000288076,
  0x80043f221a3c801207ed08000c077c400090080052900dce0800e08005b32f1c1c80240806b2300bdac8046080009702601081462d5dac0058080044f3b783481040cdc8401b003562404ea888708007201ec3c0020041ccc00d0078c54000223a4d00024162f880096027efc0058080628d0004d48006080139d2262c08026080063d018604801c0c60840014080068300961480180803c110016dc804608000c16aee28805a0800b7b00384c80a826970c003c08006f100363c803e080770300a22080cc5f465802b204d2f40466343f68003009d73950000188048647718005608000e509ec14801e0801327000dc08046080028100594c80140800107015eb4801e12101000309c3a70005e0800fd901b8ac8042080100301bc908002080133700a0b4802808016db00380480a20800b890adb6880622b8c5c005e08018550490c8806e1ffc3c019e,
  0x80064700623884fc084ff430003c08050080015b015860800c080071f00fe78809626df4c0034080011505fa24807208100ab000210800603fa14003803c014000408030a90300cc805408037f30262a4801a0b29f0002801dee000142d2318000402bef0006e08154d300011c8028064d1c00240800409023f04802c080010d05182c802a1e81b000040803ba700067880a8021648009605ffac058401f514013c3fc12c000e97fc100018360d40002a034e04001e7af5d0000408003d72dbd48804a080346904c214804608519a7000048802a080094912ee2c8072694230019459adb800cc080080f00377080426f0b5400640800d81120e04808c08037750140548004084ac4700008480a2080035900d9e080440833c0100006880520801d7d030dbc8018080994700ad7c80420800acf01098080120885e3700006c80240800c5f001e848002080060d2ae630800a,
  0x80061100a3b880160801085011634802a2e4718002408010693353708006080133700bd0c80180af764003c025104007e080061fb3d0c083840801cf900ef58835a02d4d402102ee8ac000e08071210057c88040075a38001e080010706252c804a1f28d8002a08010bb0010e480040814ac1001404801a0802fa5001408806a081900900038480680801b6b067aa4801201b6a0007e0801e13000b14800cd3ce1c000c0803571000fec80461774f8021208008e96f81bc82c40959d8b00001480b810fadc0140292634007c06c9cc000c02394c0012080dc5100013880680c7e6800123ba4340250080a13500060c8026080116f04e688802803cac8002a13fa340006399eb8000ea7677c002a0820add0008a880100805341003f4880c8080c5a7004ee882080832827000168801e0942b400d4080052700f32c806604bb080058080015b01f8488020,
  0x8001a5057304800cd7bf54000a080016108250080080ff07000161f47e400140800d8502614c8046080015b0fb8b0806808011810028c08036080008b064d6c800a059ac0003202714c007c10842c002a3a09b0000668ce1400300b70e4010a08001c93df330802e284a9c000c6659dc002abe8c18005a0f7e84001e0802f2701864880b409f69000600800397104190806e019ab400b8080154103c87c800e0a424800469265a4002a082204f000ca8805c0abeb007380807a9b000dc081ec0816a5f0000b8804c0801837007b908024080066560b448801e0bee84006023535c004e0335100014079148001e32cefc002e288ab000240800b7ba2e38880200824de500009880660800b93042e8480048bfa64002a100006d1d1780802c0626a800780c2c38003604582400b408696b900002c8096,
  0xc8ec8020c080762d0011e0802e08390bf00006c801808030a30236648038d5e194002410dfec008479927401ec052384001847bdec0004380d54002a0b3310004208007e1795c84803c1372d400540b3a6c001a080b213008818856e08025bd0008ac800e08f1a0001c02bc680006080986f00582c8036019a10007a65eff400580801b7f0059348006d197c0000c0802fdd0010688002080143b164d1c801208001c136da808070927960001208001a50468848018087b4450000e480061098c00020704b00000a39d644008a080037301bcd88032081205f0002e480545436bc0046080051701bfc080140806c6700086880946bd9f001568c7114004e64aec80056083350f0005a48024598edc034e0802e3900b88884ea0e859c002a037d70000808006fd05f9208004083f41b0002e88038080316d001808801e,
  0x3772ec0018080018d198f24800ea1fca80022080be6f0003548042080565d0016e0800e0583640094026bec002a06967800ba08773230000fc800c0800e093dc5848044211864001e179c68004c08040a30008a0807206a80c001812b61c00120800d8b030408803c080d069005370802c052808007608004070070d4806c0805411009bdc80c63bd6a801221c096400f008001150fc86c81685d61cc002a04f9c0003c5d0638000a044c6400120800b110b4630806608001d330503480361fde6800a848754800200802ff9000bc880d801f888009404e2700032080015b08001a306c00500186e624c03d6751bf0001a08041ab0315c48016081c9c7000210804266d32c002a08002773d33f8801e0804453016cec807802027400aa143368008e080040f0245c4806005cb44009808064f1004fc4804ed44170004c,
  0x800e4b026e9480220801645034ce0802403b2680078021408000e029224002e0800191020df0801428d40800280800e211f5018808c3f14200070080037701d34080140800151080025100aaa9002449afb00042080332b0005bc81fe2be05002d6080ee63000a64811a08012bf10a530804e08033cb000ab48004080008b18fd74806c04fa340008befd0c001609a4187000018801a085934100020c80040eedac0012080307d067368800c08277930006c0803c0826f81000a08802408000c5081480800c081212100151880120a7f7c00180800f4309633c804e0b461800125e64f400180800abd3d5d5c806c042d7400fe0800779080085d0024b1017ac566bc001ca8a3a4004e924dc8002a4c782c004e01dc88002462c7f0005a0807a1b000e948018cd271400386f925c04a408002950aa044833c0800305004b64800c01c39c004208069010002e08016,
  0x294cd800e408093a70005a0806208013d500239c81ec080102b00d00c81a84cd9f4026a08013af012f60824e080051504b64c80886efa540066029a18001211b68c001a08017330032b0801e33e0740006080005931f268805e2d345c001802d75c0098448edc002a0398480010080d17d006e5880b0080022301e508801e080b840028080c9bf000144816e080006503309081b810f7c0008e080148d001f8c806608060bb0235f8805a080097710f1f481f80800d8d0010d4800c080004f06d34480360800515022d7080087c2760002a0802beb00676c80120b7698002a08a17ad00004c805a08a460023ad4465c00fa19846800bc0802263037c40800c08000b3016f4880060800f6b00c65c800a07591800440801d3517b18080c0080006708000a7047e0100b20801b6b00fc24819e8f90a000d808013df00ba30803208059b1017ac480540800c89812da480423f8f2002be,
  0x63379800d20804f85019194805a7bae600008046cd0001819fe200046268e9c00f00f9e4c00a4080030500763c80060802db5056f208018080019107bbf0805e080983b001f74801e0808ec700de78801e08004eb05879480c0081037f000234807e08004a30b5a408014636578001808002dd015038800a080521f00573c800e09ebeb1000008803c3878c0002a080bd9d0003d481c00805347009dd4823422344c0300080015d06444c80200801933002f1480301ad22c00661f5e48002a171a0c001e01c5c802525928dc003443137c0018686994006008001f3080058f0077c5002c08e064006404e30c007808002cf00764480120d4e38001e080025707068c8008abfdc400460802b4b008700804408023dd00068880341ba53000660800107085a4c8024087bb410000e4803e0801b3101bf80803aa2c0cc000208001a3012868802a08000c7080019902879d0046,
  0x80442900de20805402a158000a0803d190069e4803e0800209080072700d409003a0805b4900027c80745c561c000abb9a280008835618008a08011470dc1cc801c084537f00009c804a0477080024023f80000a0801f67000b64800c46800c00d4081cbd900034c80520824cef00055882240837c4b0002c0822e6988cc00340803c97000c24801e0c81c0002a080181d032e2c806e07c390009c083c49d00066881740800347005330828816d960010c08005cb0800821003f19000c08008e1006f9080260806f53000a34804c080f21b0034a4809015674400148f21240004080013301434c802401f43400844a23ec002020f104000603a5e000526444fc0026090a4a10000108018211ac000c4181bd8000c402360000c0800c070021d8800c7dff100006080116f012bc4804808001f30090e4838a080003b080038f12654102e4044dc8002a2ca2540016,
  0x197854002476c6840022260130008c0800cb302ac6881ea080429100042c826408010f10024548026210770002e080f93b0003cc803220321000280cb6a000da0800373095fa480ee142ad0039208021e50026bc810208000f108002a507df69000a15f8dc003001bb340026080e7610003b880100436c8001a0800ab5d17f7c802208018e516ddf08006080083f2dffb48002080a829006ac0800c083e0c30000b880640806fe90002a080920800e87000f648082055de8004a1f08ac00a808003010087bc80969a862800300215480082556cd401bc01df340026108b8000602adf400010080501b000ba0801e08002ef0254dc801a0800f7f03b650804e08182210002cc8024080307d00197c80067268c000180801003006b5080be08003730238ec80380801d21070d8c801c0801f7b00d9d4801808031ff00591c82e208023c50361c881da0800a136879cc83da0802c23000cd08018,
  0x800955a27ebc800a08111df000378801e0807dfb0002f480120800293008d7880f8080082102aff8801e081874900035c8004080298f01ebac8030022f2c0066234c48001a0842f250003d480480203bc001e084e3af0001a8801e0806b3900cb2c801208003e500903880540e9da00058100006729ccd080aa11149c00a803b344018608027c500118080220808ce30007d482720401c8005208006cd04db4480300800f1700cc24804e080009d5ee078818628e6e402a20808c1d0002688042032434001e27ab88002a26f1c4003010a53c00160802c810275888036089cb3300009c8030080134f05e14c826a08491800023f88fc00280a49c4000c08028c10c0c3c80c6080f0a90007b0805c149368001c0405c0000c080013d058ff880f80808eaf003e9880c007bb68001803a628001002c568003c05283000b40802185012708805678b1940030,
  0x80abc1000864801aa95328000a080da8d00054c801208003a100db008006283a64005402834400440818199000fdc8046080002b15da8880aa43eaf4029e08003b914cd788252080303b040b6c81020803103064800801408350990000688084019f10001807bce0003c08006b90626f880d80820efd000da8806a08004490dac648122080008b3b8b208184080022d08002bd00fd69000e2977f400342bb62400cc64f86c000c0f7b0c0002d68160002a08005d1009cc4805a207fc80010080014b00bb0880a80445f800ba08006bb002c7c80060800a13586128805c080327502fbf080880800065a0e4e0800c062ef8002008004cd02471880240844c0007e030d4c004208000c7051040804e03664c00ac0904b0d00003c867e080050908005cb003331007e080161b00ef3481b0d3e6cc005c080040904fc3c802a16a948003c058550002e0800059080016f050155000e03a108001e,
  0x8d58c000a08024f503a3c8801e5a3a4400061ff08000fc083b0810004388036080c917008f04814008316e700040c830c9fd1ec0010080922f00378c819a26561001de08039a703e9348018080576d00174c803e081fb7f000598801208052c7010774806608002cf030cb8800605d6c400280918f9900003c800c08020ab02f61c80260585e800840d5010017a08091d900242c8064603b64003608110690000d8801e45dd7c0036225e40000c080a53b00052880200a3eb8000a4478940048080a82b0001ec80f0080235306951c804e1d0958006e0807e730004dc80ac0802d650013d4809e0a081a500000880287763b80024d3ca400258086095b000030800e0800d87127c3c811a080665b01b4c080c40846ee300007881520800101018af480660803383007378810206e114026207c20000c2345afc001c3beb24003608014752b72c8800e08bc62300001c8028,
  0x8091f3003c84802008b5999000014800463dfec0164d026a4011a0801fb50f7c40802807c950004e061fbc002a0f3000014c026ba800180f3f88005e082589d00053480aa42953800340a83c000a43240980180c8c39800580859c210000788066516264000c0801bef003ce481260e9148014c3d40000004080006d080018502a5890054081ecaf0005d0804808004690047408138080011b126a50809e4b475400120800e2700a750802803906000c008014e30916e08080cc42e00036028bdc002e089ec8000e08a9c4015c4c5694013e0804a1d045bf88144655d80013202f68c019c066c9c0020443d9400584031ac008408013d5000c3c804208a4f09000018812e0ae0ec001c08112f90001d4801408005bfb46a9c802a133b9800a858b968001608001fd5f6cac806808b1bc0198,
  0x82fdcb000668804e081500b002a5c801e0227b000180804faf02f74080ba1c907c02be040b50023208000c70699e480561000013b3864080220331d4003208002ab19e748802e081eedb0001d4806608005650d683080180de5400092a638440028080107b02952c808c1b2ccc007c0811ed900327c806e0b80a0001008008270648c080da19783400340801367000d5c80a8c4bf0c003208022910006b080a00801ddb0009908096db1e840014089663d0000448010080224b0035f48210080151f00389481f408003f108005ad00b62d0016069b5800380800125023b18807c1d77e0001a0801471008534805808006bb004ee4802408769c0162080356f03d410800e02d844006c020a44000c2493bc009c08616af0001dc802236c438007459c7400174080c277000208800a85659c003c08007c3009aec820c0bb58b300000481e008058f100bb24804c1a5e3c006c,
  0xb5f9800b408047dd00cf6080180563d0005608001a300b0fc800405091c000c0c3fe400060ac878000c094680002a4949c4003608133bb002ac08002022bdc0096080002f0a8d90800a08172070000b480120800047674a4880560811aaf00205c806a59b488005a08176d70006cc80180808fd5000bac803808006a300440c80400800599020a848006bb177800200802e0d014828803a08003f1077c0480ae0811dad001548806808004c101f23880400b29c8002601c17400120800097038cf880ac181f5000d40218f801de08000bf0bdf9c80ae0805dd300243081e65c097c00c24cf640007c0800463004ab8823a08016d900d5548056080103f006b68805408000fb151c00802e253344001403eb54000405892c006821e30c00160803d3f00892880180ed348005008012c102b88880069079f4009c0801c8d0048bc802219da6000ec,
  0x8001ebc9690c800c084cb3d00015c800e024fe8001e0800f4d00352c80040800fd1185e8c805a211aa00038024f70000c038ab800183671d8009c08001b706c610805a080078b391d2c8028038d2400de08000a70800293097ad1001e08046f9007a7c8002121a3000c40ebcf802be121a9401ca0839c8000c3cd540002e149c4c00180800061080013303fccd00200d2074007e1b230800e809b31b5000018808008018c71ddc38803408012df00324080f60805aa3000d8c815e080029301b898800c0ad48000040768a800064d1c3c00480811f0b0000fc800c076b0c001476a45c0030081cf5b00007c80c0033ca4000a08181f90010388090080658f000a08800601acc4002c16e274002a080011b32a9b08028025f8000440802327117e6880fc0f5500036008001cd01b8c081e00801b2500278083c0085fc15000100802804f2300054,
  0xb9f0800100800e3b044208801208002e70083ac80de0dc18800c629d864008433807c00120825c4b000540806208018b9044bc4825c083219100027c822a0bfb100040080205f0006f080aa08006fd1048e4803c0800fb32d7a9c80f617a21801ba08042dd0005648036021d9800140813139000f70807c027a9800740814e49000470801e06a54c001c080031d08003f100b55d001208009c7002d78802c06f6e0002208189050000cc80321eae58025c080024b06e400806c75b0e80032081262b0010cc802239bb8000544a200801228ea234007810c7ec002e0ab588046a08000a76dc4bc801c038c94000cbad74c009c08000b30277a4801409e67400180ed53c003accaf200026080dc49002044805e08040a900f828803001a8f800f80800935003e08814e2787fc01aa0800e6b11e42880080366080040034c08001e,
  0x40c74001e0220800018080015d045cf0806cbc626800a4080acab004e10803c2801c8000655f30c002a70bf380034092fd6900003080f6080010f0fa44c81760808eb1003c08813c08006b90488a08180036de001169f81f4002a080003d08001fd1bf2e1007c0800f9503f588806808074e100d29880ee08021a100ec0480bc4222e4006a08e11bb00003082120826fb300007480ba06b288003c0a5e60001c08007db008448802c080eaad004390800c2e74e8005808011e730a1b88002080f28100199c80400a0f44001808008bf00b2ec802a0800ddb011340804a0e869401ae0811b3700045081320805789022fbc8006dabce00032080076d09d594803608016b500abb080401188f0035c0807a650171f8803c4c4120010802e250002a1bc1ac00064cba30005e080187d0031a4807e080008908000bf056ec9019408038d7043970800a0d2d7400622b7cd80060,
  0x19f96400362de1200060080ef270008e0802ecf6bac00cc0800427003c5480720802065000df880aa0802c77003d94803c0c3bb6b0000048034081d4af000ad480060218b8000838bef80042081178b003cf480cc08e4e750000748010bfdc24001a01bb98002208004c101095c802c078b4400160369c000500800d690022608046569ba400f299c2f0002819e4e0006c125e0800140800e8f01ca208040083a2d30002a0801a080910300067c821c0cf56c008a0a4d2000400809299004da080aa081aa3700040c84f20667b8005e192fcc00b408023ef0086dc802026d7e400b2080067906882080140801471001258800a74264400600800c610117e4800608080c9000288801408000c7080022d02257100228a6d140038083d24900005c80400801ac9002dcc801e0806df700054080540818e290015a8806631e114000e08016e5039d3080de080078d00508c801c,
  0x2968800f802b47800520807aa100042c800e080040f00d808802206f9240032c52be00006a4a4cc001e723da800041ba1d0007402f7c8000a038574003204e5b0008e057d8c001e0800301030318801e08035d5040d9480c0080229d07f734804e08178c30012c0801808000f103f8d08036080061f009fcc807a080028d10fc7081ea04b4ec001208045bb001c38822208039af0008dc80fe0806845000e78802a12f3f40058076a1c03e0080006d033a04802a08039bb0219208034083ddb90000a8802c0a73e00024080023300bb4880400801aff007f3880380802fcf092de880460800e6b001524804208006650e3d78800208123df0000f480123124f00004155c28000803d6e80006321d540072128df80012978e5c000c06622c00100807d77000ffc80b6c8456000d002e44000c0d15ec000c636f14405b4,
  0x8be51700006080746d71e80004080006b0655b080420801ca3014c3480241bc6cc005a080071f09d2308006084fd1d0000b480360da208004e083377b000114801e06a620000c4d185800a808016b500244880560803afd0095d480d2080a0db000c38818cbc1e9000940817e4f001188800207777405fa5b06f0006aa7b944002c083ba730001c4800a08039fb0278708054080297500064880780bb8a8001408001e71f1c90801e0804bdf02a6a48034080010f03951c802a08000250f8ec8804224267c001849800c0014080095908e154801c1fb684001e080020901dbc8806e2211f4002a38b4f8002e098053500000c800c0800119d31f1c813a08003d7009730800a02811c00080bf9bc00f6083f97300004080b4080244d1249d880660604dc00820800f7f5bed98811c47d73000d21936fc028849381c008a08083e9000b18837e0b0164000a,
  0x19723000846b49c8039a0801393107514811408001330294fc802a025e18000808003f5552f6880340800233080025f046c810002080c4870002fc8006065350004c067068000e05908c006602783000ca0a892400d208002c5018888801208015411104cc8032080144d022f10804808001a50171e0800606c6a400241cfbbc001808025b10045f4801e06fe600034d7b42800c80800a9701f5b88214cbe5c002a8080df330001d0824c74295801861a6134000a3b45e8006c331c20001a082bc030004b4801802de6c0078088e5130000f48016080085f0d9260800c0801fbb03655880120800779bdef3480620802a2500ac60801e305c6c00520e8f80006808000b50211f0802249f80c00541f0c8c004808003fd02148c80ce01b05800a0080008b035958802c0800071043000804c080159b0017e880720801949013e24800e080121f0215c88004,
  0x84cf3f0000388028081437d0006a8802c08050e3001570801808000ad08001390312810138080020b06d21080180abfa002a0080188504ff6080660802dc5000de4802a5a0e80004284c13c006c07f4bc007cb5bc0c0030c1ef6c00968ce56000b6080094937363c802a08011ab18fda0803008041ef002380802a0e1d4c00100801aab09b58c805408000b50446f4800e08003970d2818802e7a1b64000608057e50009608066080236300c7d4800c08143d7000dbc805a0803e770045188054c832200036080036d015abc80600800fa10019ec81c40804fd9003aac82be0818841000ef081d2081f49300009c81448096040030471e7c00480278c4006208003fb017890804e0803611000b0c8004080040f1877c480320ab793f000008801c0802cff009e7080200800b3f0086f0801e33b0d400300802b1300904c805e0803c1100e778817a2130b4002424b7cc001e08000ad08003050942c1002031600000a8,
  0x5e2d44003805299c000c488c44005a28a438003002ee5800b40804bbb00062080c09818e000cc08005d502996880d802294801c008005b38b51088032080285b0005fc80ae08007c31727488042080118300199c807e08024f5009c08801c354960007e09f59400780805551001d34804816d6f4001e0a3bd80036021b94005427fef400d4238fac00ca3897d8002042d2e8001e046e64008a080163d0342f881009cc2b80294080bc77001020804a0802c35001cb4801010cbb4000208196e1000118815420f940005008000950e70e0800c039cc8005812d9c80158a6946800582b6458001e080648d003e3480560a057270000108024537b480150681a7801180800469014f28804808094e1011448801208091c0026084733f00003880545eac300028080016f132600804808001e70392d0808c,
  0x2df8401a608017a502e1388028080427d033228801a08008e1454264800407374c000e080ad3f00223080700800097062610800e0803fcd00379480042ed3c4003c7f6164002a0801231000d2080621a00740070080240500189c81a60845f5300013080d00800b03268770805008044a1015590801603a95c000c0801c8b015d14801e08001cf01deb08006080205f00099c807208004c1006480800608000b3080023313284d0008b3b06c004c028d940014080046308004eb00386d000a080067906a530803008004430d81b080080800665223c6080400803bb7061f2080180c63300056291a4c009c08011a7000dac80e4b8093c01b008055d9002ddc81fc03b1840042562ba800540806e75001d40806001ed80005a080644f013d3480180800f0d00422482d6309690015c0801c81009f188044c1df900012080d481000d3c804608006fd007e0080365abfac00602fb074000e01d1e8000a,
  0x805273005f94802a52e798003207a83c001608011a700cb2880740883c000ca0cf6840062062068008208002695bafdc81221774a001f608080f500189c8090080251304370480061730b800262a9fbc00160804f85000690800ebd9274008a08002810da1208060080015d0e8520803c080127d001618802a080eb070019b480460805e750044e880545017e0000e080ec69000d04802208000530356408014080815f0032d8807615066c025a09c6f3700000882e60800185023a54800832cffc004e03818000584d8cb0009c0dc06800380805bf100093880223c8ea400060801a7d0014288086088cdaf000034801e0807c7300067080280d9ec0001a0409fc0058027c9c003c080914f0010d4805a0871adf00003081580800a31009080804605789400120800dfd18f15080b44cbfa800142fcec0009606825402b20e38f002e6,
  0x8023f306ae68805e080120d00333c80020fe7b8001203d8f4002e03d30800780832080006024b1c007a080838f000388803c080a0750015d080d2d28abc00d008002e7167d6c85be0806a750008708108080158f00d8c080b00800d0105e420803cc85d98003a93243c001a08034bb053740805a02e544007c08215f5000084802401982400081a950c001c080016110da24800c0871e930000248006080265300fde0801424f03800a20b02fc002a0800ddb002f2080822e56b400380ef89c006011f3fc00d8044804019c03d3440066080253d08ddf881080342a80036249e1c00080800f4700fd0c80de026a50000a08018131b504c803c037b3c00560800503080668805208006d9696e6480e0080082703069480cc0804d050006bc8156080002970dc3082b00803d91007e30801a08001cd057974807203bd2800240e88700022,
  0x6994f80012a5b16c002c0801f7b07f3c48024174634003494a964002a1b763800142cd5200072080eb6f005f8481f64d39100288080ada1001440820c028658011a0b61dc006c08001f708005f3009ea500b2086bccb00007881ca3095fc00280829d4d00044480560eb4480004080904f000ae08014080c101001a38806003abc8001c0800eb11d190080380802405000ad08018080008305bb20800a08002511cd5ec806008005ab0800713002ba5001e919ad000780800623812fa0804a081a94d000134801c027e3400c208003cb00c4d0801c0812cf10000d8863208032c900046480600e77540046c25ed800604511b800624e97ac00480816add00071c8048081545d000a4c806c071aac01cc08009a301179c805408011d7016fa4808c080402b01fe44805a08001a300af6080040283f8003808d1880006080135700100480160802abb034c5080240800d2d030d988038,
  0x9d1c4009208006537492308124043f38021008002b3047fb883cc0801085017190809e080025f046564804e0297c80006080051101ad1c804c0beb54000808001eb0cdbd4801808004fd06211c80242bc8dc002a0cbea800360801e3d0bcd1c807e938a50001c080038b1a9bc8803e080b5ab0099d480d0292c2c000c7e41f400360800281017e38801e457df4000e080ff8b0001c08006081683d001a3c8024080ae4f00132480120801655004af8800c0818343002350800c0802db5027c588010749568003208009050e486c80822c6f7000c808022ed003500807e0d430c000a08009550057f08026099bd4002a2ddc100006082101d00049c80dec279880012085c9ab0000648040b6133c005a0800233144270804e08002f500c9e4801a2d48a00082ac20e400f0028e6c00021d1f2800d00c685800d208017cb004af48018055a04001e,
  0x81ff9d00018881e60d7834001e080063d034d0080220808c6f0090cc802401ef3c002a6a8de00060d53960002cd26cf8004e08000b508000d352b64d00700803a87003024808c08002c5469ab4800c6a04fc01c00806bef000354818ea6a54001fc0801127068b6880020800137080014b1d833d0034080aaef0001d4801408002410363c480841b1e4c00b20805cc30003d8803e080059300c86c80223a0d280084080017b00e10080480800119080070901bbd100480532e0006c080491f0179b88350086b6c90000c8801e0202c4005801df040056335510007e080483100330480160809cbf0005b8800c08087dd000d508080120470002e08001e70800329008f0500ea2312a0001a1bf58c000a080122340e6488068080136d006f98803018ad08003a0800427170cac801a080689f00224080280ac47000420803d3f0588cc8008080016108002bd00bbcd000c2166dc003a27ec700048080155f0fbf408036,
  0xb970cc003c08f9f40092080055102b028803c0812a370000e080c4025b1800f011e3c8029a080297500ad3482a26d6300001e08d851b00001c805a118e5000420806c7d018a2480a20802f0505df288010098cfa1000018801a08018d70f874480a8080122300854c80100d215c000e08182c500036880100c5a78006603555c004802f6c4001aa277d8005208005510540248032080026500feb081ae08002ab04428c820007eefc00ca080009d080038b02e5c1017a081027d0000e4805a08022e5008ec8830242914c002e08a19c90000d8801e0846c910000cc8002080109300a708800c01c5a000167bdaac006008002d700567c8080383b0c004603a21800060901a400241460f40068080108504e79c80360800223006d78800c08002410701c0801c961ea8007a08164fb0001f4801208007bb08ec30802a397bdc003c1203f4005e2cc4180230,
  0x3f0bc02460803ee100a258801608a5c7d0000cc8006080299b01b480800214c0e4009a6c2d18005008000b308000fb15bc79002207b12c0002039da0006408005ab41692880260901c400160802ccf0005a0801e67140c0062d429a000040800a3d26d7c8804808ff580008085c52500005880de05314400ee06546001e20802a250023e480d008004193fa3bc81ec08017bf167fdc801855e57c005c07630400520513a8017a080028714402481b00800bf56761c48074080a9390018f480880800fad002b2c804401b254001208003cb1c98a0804809b731f00001080160801a35003a14802c08021f1113fec8048080ba0700017c80962d019000544ea9e8022c0813d570000f0802a3926ac007a113c980042bb0c9c00480805d130012bc8010083b113000534805008734b900007c800c1a25340030080c5a100064480180aac3c003a0800eef0149888192,
  0x800b23003688800c0803b2300475080d09a227000449142e8002208003fd004d34801e080ae4d0004f880f8c3e58800300800bc3002df881860800cbb001cdc80061d21e0004e3676c400340800649057c0c80420800089102228803012b868002c065b60067c0801e0700235881868fa8640048089d24d00006c803231fe0800040520e000540c26880014afc910000c1f7468004c08574b70001e0802a086e2c001a1ad188001880fcf8001c08005810a2d50801e01e474005408017e90013bc810808006cd2aa50c8074080100f20cd3480181bd1bc0034b23a7c003c03609c004408113270002ec8060080554f008eac803c080cf8900032c8018080004305eaa48070080059f011364806245eff0000410e9480026024c340180080032b04e4f480606d2e3c006408003df0180248176a73f18018a08008bd001c8c80c8,
  0x8020ff02566880920810d81001f9480240800f0d001d74804e08003e5033160801e080059f004334819208007b501ff40801e08016b50eef848070080003b08000890ad7850006080156b03df0880fc080003d041820817008040b700364081960807105000e1c83b408054df000fe48026078e6000520ffc24002408654010000e4802004e32c002a08001e7280060802a081883300029c8010051144008a080465d000a08805408063c10017d0803208009eb260a4c807e2b535000f408893800d408d17bb0000408030080045d8ccc2080060df22c00100802a2f0026dc805008031a90125e4809008009a31f92c480dc080023b01fcec80ce0849c2b000220802412b99800f4080089f005850802408005e76854e8806c080ccd1000bd080c808000fb0c074084604fbd80001e080076d8d97ec8018081f2050007ec80c6085e00300007880020802ba3000af4802a08003a101bf50806a0800bcf584ae4803e180001337f7e0804234693c00040800a490028a48026,
  0x8077810015e88088080023b00f078801208006f1002bbc80381bc514004608013bb00673884e2c8fd8c00066c1ad8007208002930185b4804c09bfdc005a0803a1302b1888002081e1ab000284802823afe4004e080dbaf0001688032080486d0026d480127c1db000240e47e8003a0803e63000ad480982e628c00040829ef3000aa4802a08040a300e808802a023c64001208006f701617080323fb45c003408b350900006c808013f664003c25a83c005217bd880026080044912abec80ccc74834019002361c00862c11a8000408046cf028a70802aa006ec006203c568017e08000590977dc800e0800d3d6575808324038bd8027c08005810031c08010080319f0007e0801eda63ac00180c810c004802e734005a946fb0001408002a100cd28801e19231400229d4aa8002470ff80005404e7680018,
  0x8001f30b3214801e0800d5509aad080180efb20009c08005d115f2b88074044480005401b90801e008003e5012f28828022c5d8003008e998003e08019fd0066dc807203f98800f408021af000ab080b40803b9f008088810408043eb0236008006080074f042674800608063ef0009b8803a2d3b1c0078085b10b00006c801a0800dab0072d08040c82d7001a608009770532f4805408016c3006e54802e08005c9017b80800608002510099fc802c201ca4000a08087350064688006080064702871c8036080e131004b90801e1733040078080c8dd005c34801808037ab001344803c080016774c9c4807a08001cf02253880220a296c0384715b84003801c28c003c1e472c003a080010f08005db01146100027902d4004608003550096f0809002d270002c08003d1003bf880b408003b901ca90802a08121f700015480640809ac3004164802a115140047a081c94f000b64800e42ed10000c,
  0x80130d00c324804e3cd9800096100824012292d1f001600806899000d5082400800dff2ba6d080920219d400fad4adf80356080743f005ffc8004077f340002080143b089e0080360801d87000de48006080d6e1001c28806008003050141b8800c08011a10e7110800a0a443c001a0808af100c02880cc241c7000dc15256800128a18e40072084e3a1000030813e0802ecd01130480b00be4fc0180b9f7dc0012c5891000760800755078bc4802008002950161fc80fa0802719000690800e905b840064,
]

theorem S0 : RSFrame.seg 52065252000000 52065252997522 0x410400000110500114010514100004414414514414504104010510510514414104114500514404114504514514414514510114114500010110514514504504010504514414054550455404545450514505514415114455545514404054505504515555110551505514415154510510515014554515544404514514550555510514454554515415454514105554514555154544504115515544514510504405514555544514414554115515414454544555504515555414114514514554514514554514155514515515404555155515555501555454515554515555115155554515555150551515555555555554554514555514555554554515554555514515514515555555505515515514554555555154555515515555555515515554555514554545514554515545515514515554554554515455515555515545555514555154515414554115555515154514155554515555554155555555555515555555555555555555555545555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065251991808 0x0 D0 7576 = true := by decide +kernel

theorem F : RSFrame.finOK 52065252000000 52065253000000 52065252997522 0x410400000110500114010514100004414414514414504104010510510514414104114500514404114504514514414514510114114500010110514514504504010504514414054550455404545450514505514415114455545514404054505504515555110551505514415154510510515014554515544404514514550555510514454554515415454514105554514555154544504115515544514510504405514555544514414554115515414454544555504515555414114514514554514514554514155514515515404555155515555501555454515554515555115155554515555150551515555555555554554514555514555554554515554555514515514515555555505515515514554555555154555515515555555515515554555514554545514554515545515514515554554554515455515555515545555514555154515414554115555515154514155554515555554155555555555515555555555555555555555545555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065252 * 1000000 ≤ n → n < 52065253 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065252000000 52065251991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065252 <= b) (hhi : b < 52065253) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065252 52065253 RSData.cov b hb hlo hhi
