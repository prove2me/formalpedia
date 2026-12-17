-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065328
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:56:14.983548+00:00
-- url     : https://prove2.me/submissions/219fe3b2-5996-4e6c-928a-d667b92c0c77

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065328. Every even n in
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
  0x800445134284804c31410c0024080001f2912c4802608010a30016a08112080835700363c8206082ff1b0005f0806c0803b23069038803c0482e000240575380058a8eb38002a08050c90035dc80440429a4003a0803e230155b8801e0cfc9c000801ddec00fa0804067000b88803c080286705bb60803c08024f70150d8802a082035d001464800208016af202430806c1f1c380016080210d00168c858804ab2c02ca08cdd8002004a3680010080c70d0029b8803ed510640030080807700a99c801c0810585004c14802a0801c451aaae0800808004692d0a308034080006d4af5388078083a27f00034880143db530005e0435fc000811a5ec007e0806dc30035a880d8019a380018369c08007008003fd057648801e084e60d0001a48020081b0e50004dc80520800c830b824880320850940022021d8000180edc90001229db64009828f8f41602,
  0x4a1abc000c08013930579fc805408004bd00552c8006080560b02887880183995280020080ca07000208805a080e83d00035c80480805a7f0103b480760800cb3145848819e08019cf0d4b74801819632c002c08015f72af6bc8028080094fc0dfec805601980800340800419041640800256f224000608003b9782570805e08013d91db1dc810e08009711a3c5886cc081a9a10000c08014080376101b8a8802802c56800120800757216b648008080486b040b94800c9d70ec0004080001d1d4fe4802c02b6e4003601f330000635887c000a0803bff000db080320f44b40016080006d08001610f0001004e0800883173ab4802c610dbc00120aaed8000a0802fe709810c800208021c1003a90805808a66000540864ce5000228801a080649f001dec800c05abec0012080377f00bc9880b40832a77000820809408024af02f38880fe13c12c0102078f28029e1c8414002c4c12e400cc,
  0x80222500864881c8080006d05b6a881020801471017f2c80de439a68005a11182c00220800335445e90812c0804ab10003a8808003012800522513940018068c64001a01f6f0002e0809f73001734800ed5fe980012034d9c004c41cebc00140e7c2c002a080011b014aa080940e0ef8002a080198100d67480024cbe60008808ca3ed0000308072095a3af000024800c6e412c00187f0764002a0811e3d0037508570080b0410005d080480800a6381fd2080c60d3d1c011a0801df5002a60806201a12c005208003df055638801a65ab6c0054088aa8100001c80ae23338001ae0806a8700033c800e08000e903db9880a20d4174001208011ef002ae0802808001196e0bb08006080035b08d21c807a0eed900028ab8100000e08169cf0002b4802424aaa4009a080dd350012a880ec15a4500252080b8c700113c816203bfa8036a,
  0xef5080008080d3fd0007a8800a0801247274c8c80720800a81132ab080540802b6f003c488054088bed7000060801a0803c8900268c805a0b447a900000880340803d73005910801e08000e33ef094806208003a10bffb080220800ac15d0b64805c08001eb00820c802808069430003cc80720802cb7034020801a08000d308002b3022e15003c090df8f00004c800402bfbc000608018a70094e080740804c8d002dc8800acbc49c00c801eab4026a37a90002d0cec7e0028c0f1ba8003607cc140012057258006008012bf000c48801e081bd99000a5c8020080050b1fda4c805a730e38003c26f5700004080ddcb00022880061e549c002c08221db00010c807229a8000028ce0910003e038734003c08000f108001a511c68d002a0800259332858805a08148a900038c8024b096fc001008003a908006ad005cad00a80977b1700000c8044080028d03839c801cb4cf9c0048080120d00b5a4825808001671bc81c82a2,
  0x800abd001ee8800a02f31c006601d058008a049284002a3644a00006080268300fb7c80900808a0b00024c807208005ab009b70801a088f60500001c803a0801597007218801e05c9c40014673b5c003008ca991000014801208007d3111040800c080049d1001a8805e080019901077c806c08002cf1d888480bc08024cb037e74801c080017508001bb00f11502942a7f8c0374086735d0000d483b808000d3080095901335d000e08016cf0083d88004080020b5004c08002080074500221c80043e3a9c000e081f1a7000f68800c081da190003808058080015b0763b0801a080d289000b3c801e772b2000060802b33001e44801e1db1d8004c08001f302f5808096172794000c9dca34005c076f94000a08204bf0001b0801208044fb00f9e4805c08024790453dc808a080085f7bd780808208030b9002154808cba3d3c004e9795c8012c08007571aff9081366cc47404dc08106bd004c6c8114082b14d0000dc8016,
  0x821fc100050480560203d8000a6b7a5c001208001cd04ddc0803e86940400463ba9d8008a06ecf400149d3b74000c0cb594000a080023b10b2708030080158f004cb0806c08006f100b6588296082529b0001fc80280800133067224802608008f9002f30804808037ab005ec0820e1305fc027c08004a301ab748258080062b0b1f54806c08011a504c0ec803e42102800240806db7001ae0804e795904000c0801039010054804012be7400320431d8002e08001373562a480260a95e0000408004b15ce30880301602d800020803e3300b7ec8006134258006a09f409500000c80380801b91015d2480b408626d70000dc808e06cae00098570470005a0802f510082c48184080071f0e3a3c801a0800527014ec080640800be90065588006080091d1119b480e0ba382c0420b56144026a080413b0005f8803a420dec0018059a6c000681aa880020,
  0x95f7b8018008058802e008010e7001068813a01eaf400d00803b2100809481b01d07fc009c0802507005ab48002091a080006d745bc001e0804f0700a0908052400e840014080690d0005148030b54f840006080bbf9002f688072019f04004208001cda1b75080d0080027708006d9008fd1001e05f4cc00120802947001ef08008055900002203af8c000604ca70000608934b7000024803608007c90ab28880140850ebb000130808256fd0c011009c7fc001608001c90108c0c0f00801697017fa0805632731c020a0425e00336086583900013480fc0810fd900016c801c080576d00ba0c80482bd37c00320806f9b000ef080180802a13000b208018081b59300025080be0bd384001ea2c828002a080665b0162cc804e0809d310006a8800608002390190bc8036080076d00c090805a0807fc00200801c8b06d1fc8040080010702e53c80380801a23015a9c8004,
  0x1162400004109368001e08618400120882e4d0001688018028b7800302ebd380206080002b1d79148138080006d080016f406025000a12e47800560dc73c000608008f5795580800a3b094c0044080052f00e5cc8052080067f8b56c0805605a79400d608000bf08003a904a4190042080264b002c4c80200800dfd00b7748046080266f0524e8804408082b50009b08018080fc650006a084480825cb7000a50806e080095903f8a4809a080006708000d309b341008a495b34002410000b30873cc802006110c002a08005650259108066080cc9b000e54802e08048190057a880301509a80096080e96900183c815805effc000a08020890043388026028474005e080074f012f90801a0800259042694800a038388000e122e940114cc868400a001b7ec00204d440400340846ea900018c8036a10370001eda259c008608047350026688060080412100ad6880700801e17003a988050,
  0x9eb0ad00001480226fd530003808006a10708a080160802b3f0013a48032093a2bb000010800a7f61640044c11b3c001e0804aef0014c88048ce2cd8002801d92800740801aad2151d0800a0250ec001a0a80f801d40d5b000538080e84f002550803e48b23c002808044bd04fac48014080136702272c80901335ac001008136fd000654803608003fb25b9908042082cf170004748078ad31e40014081ae27001dec8030abeddc00220c4d7000560800685002ccc8172080228700c36080020802c2f015c5c801c0801cb7113cf4800208000c11149a0803c08592eb0000c8806c0806cc70003b080900800cb900511080520803ed700138c813411512403c0080cfc0094080015b012624803208044ad000578803408040f7000390803e433e44002808003010110ac800e0803653004b088064080224f018fc080740a23b80040080013308001d3010099003c14ade0000c4da1980044,
  0x1473c000240800d0300ebf8802412c0f0001e080052733714c800c6339fc00143416fc001e4b1678006a3a833c00a411b04c0010080050b036a8c800c080051b002b5c805a06c390004437eba80036668374000c18038c00882eb7ec00da044f60028609cb76900000c80ec9011cc00483d0f6c003a0816f9d0017e8806e0803b110268cc8216816830002408012b5009cb8803a0835d350000fc80140a681400520610f8000c6fe4f0000c07be88007408006490193708246080033d05108c808a08071fb0064f080b20800fa7009b0480140801f01002efc804605716800363998dc02280a67dc006e3d33c0001c097cc8013208003470356f483ae080004f0f3e58802a08012b902c8ec800814ebdc0018080bb9d00677c802ed22508002626540c023a0806b1101b4e88088081cbf70000d8801a,
  0x839d5d0000e8800a0bd8dc008008001df080061100c31500ea08001fd200cf0809408067cd0005b8810e02b61400082383540036445e700028080007137f4a08014be2e98007c08031210818408014089f54d0000b880061bdc4c006c0e98ac00a25a07700190080055700ae908366080040904c47c801e080083f004cf8807e0800bcf02001c8032021ef800120805a9500092c800c080d65d00215c800c08b9bb700005c80600801fe70018348006031cd800045dd8c000cc148a88007a29e86400cc046484013641df9001040489c80028080062f0037f880aeaede3c0024424fbc007808078bf007974805c080044f37975480b40826ffb0002448016081c933001cc88026c7ec14000a080069d00679880320800655002d14806c08002ab0e524c80040807e35003a7480744a7cdc029a0e4e780324080152b013af08088148da0006c08005150280688024,
  0x808fb900160080121d7c1c00b2019ed800c60800b232cfa3c807237ba98001e080062307fadc8230073dbc0030078adc02e2080c34f000158838a03c0ac0126080139f000bf880183a8008004c0800c0b01b7e0800e08249e90000948064bccf0400740e42e40004080564d0302c48062080016f00a2f8800a080064d0616d4802c79e9dc002208000c5080010d012649000c080041b0f564080188249100014080a4210048c8801c14a6f0000c091d58004222dc4c00480830083000054802a0800233384c9080180800139090480804a01d35c0076080b5df00960080c0b7af80001207c434033601ef9002ea0cec6c01a408006650197b480160803a6d0009d8803c18beb0003001b750001408059b3000548800a080b4c70001bc81f8412f5c000208001156fff20805a0804c1b002a5c80120825a0f000068801e0c818c000c08ea3c004e,
  0x8228e3000084818808d818700007c808870191c001e085222300007880f0081595b0018d8810252e59400140283f40088086601300024c800606432000120804c210315e4801808008f5145c5c804408016e100466480c60801693004208805a080338304d3748082d06f80011c04674801fe3ae5cc01560a77e00010080078b240180804e019fbc001e065d180024ab5ca0010a17242401c20b4c5800de2aa024002e08000bf4ca490801e16c9a4000c08000a311a7ec80540802573009e7c803008084f700a98c80140800c89014d648046080036d0413a08012080955d00111c80c22d4e58005a72e9b4002e08001910a1fb880660803ebf0062c480620eec7801080800dbd4eb1888004499740001808000e30450f080380800a6f1137e080160809de70004748066087f54300013880120828bfd000b7c802a0800a8590a590806c0ef718002a3fe1b40002,
  0xb73ac01b4080f1fd0047c480140814c6300211c80460528900002084b84005e0800043080006d4dacf1001409f728003c0805cc30020f0802e080247d0017348048082fecf0001d4809208e3b45000020803608007370c27ec81b04cd5e4028e0840d450001a881380800f5906dda880ca0800f7f0018548012080163d017bb0804808000c1080022d1a40c1000c0374e8007e267a8c0026080035f0af76081300804e9b00108080ec02efd800183175d8001608008dd0044dc806c080007f024474803c08008e9176f9480b00801fa50368cc804c080026bbbca1c8006080222b07609880300800089024d0880fc08003b30126608050080011b0efb008004057c78018c080dfa30072608104080022d00eb28809015f08803ac0871ed900012080500ce5c0006008021b300460080040808d910020e8800808004b108008e10035a9000c069e30001c9153d80026080075500ef74801203d1d80070270a3800505bea280142,
  0x804e530155408020083fb690002008028080244d1016d0806c080115f0d63f8802c2e71800088080dbad0004b08018194f40000e080074500345480460801f39000d6880960801d95000e94802a0800097225c18802a0c3ccc020606bff800520800ae7003abc808a0800da341cd00806e27202c003a08013872325f08056037484000401ca1c012609ea9003c24cdf8400040a46c40050082887d000bec80ca5b905000500318d00046086b8c000c0801fe10036cc80020821c85000748801c0800943464c10800202a6c4003a08000891e400880240807d630057f0803e08026c90116fc80700800a3103fb648014082a4cf00088c8006046760006418eb08037e080059500336c8008080112d24fd9c804e03f5900016080008b079eb48080a603e4009c0818b93001994807c35744400ba080c103001b60810a025ae4005e0800c410187b0814a08051170013d48008,
  0x8107950001a4802a153fa8006016ed98004808000c508000df1bac39000e08000f15cf704801e080a8050009208024083663b0001b8801809ce08002804b228004409a3700028b9838001ec0802e37000a088108077a4803020804f7501ae9c81300514ec004227be50008603af240012028280000c0803d1f00e608800c080203308d110804621e3f40054080000d1225448018080cc610016d480260800061080007f0cd1e100fc08061ff000298807e0803ca7006224805a1275680010080015b08001a3013ba900b40800c9d02bf508008290c60006c45c24800468964e4008c080130704e304800c08006bb08feac8012038c98007008005fb004ae8828a11293c006637b41800060382fc000a080044900d1888138080dc85003df881160801cc90716248258317e6400c006eef400fcac4f6c00120802f4b049d60803c243ed8001c04e1b00078,
  0x93ebdc00120800bb9011fa880901e815802ac08002f900d4b0816c492b28000203f85c00363e0078008e1f14cc0102080002f08000df25b3a900f262116400220801f670fe4608026a2008c0024381434002415cf1c000608680590000288040080010724cca88024080003d0627f08066080020b035f94806c44f9940014080220f0230b4805208011fb02550080f60809ce30001bc81380800b0301c32c81620803607000de0805a0800a814cde748050420c040024053b4c010c080049374cd248212c270c801ce03cf1400360800095080031d061001004c08003372126b8801e0801bef03177c80840801a93001104808a080045d181410800e080296500761c801016d154000e3a4e58002402b39000b408013df00246880400800049061c68806008001b708006df00ead900d2080f7cf00030c80bc1431ac00663651a001c60800c6101071c806e08079b7008a38800421ecd0002a,
  0x96bd0013808026350246c0801e08005cb0347dc802c08002cf080050b009cad001e1f9250000a08000e30800623012dd500c008001910b2e6c804a412888008a08009f5002c8480060801ea1007d48800c01fe50007c0800b9b097c38810e0800b3f001e54810805d7bc001e082941f0001b0800e0815b230000ac803005ce7c000c0803dcf0005fc8012080266900de08803003f628000c080095f0089808072080496900307c80be08004450292e082120b43ec04141bfdcc00160800007b5afb8c00208137cf000cac801608013690ec538801e08001e70bc49c80303d86cc001a68a77800ea061f9c0132044810000a08039a70014c4802008018d10078648058080045d02841c800c01c14c00140293ec00a808091d900ec14803606ae1000a605217c016a03c7d000be026214005408024d70030cc80420800ce54fa71880480b0ef80030080040f00f43880300800af31d18588086,
  0x800c0793d27081b00800a63004e1080240803119001d38830c08011d7009dd0811a8c3294004208030fd008a088034060f9000305b4b50000c0805705000348807a03ca4c00580813fed001554807a1162c0008803d41000061800017117144801208000bf03cc00801e080125f03c0fc800c09b319700000c804e081f769000450803208067910033dc801c03332400da0802a73000bc080b40803c01003dd8807008008bd0115f880080df7d800280800101080013d0a3a2901580800e09001738828c08020b10032d084400247300064080094da31ef880080202d800340801a6b00b2b0801232af3c00804163e40006080047f050de080180800713062770807008002b30800595010d11000c0803cd1005e088024080bbf7006e70805008016e101fc10802a08006adca3f3c802808001b73f492c802608004cf1cb8e0803401b7380044080065b008f30807e7f9ba400244698bc016c2746a400722d9ff00360,
  0x2ec14001a221bd8001c08008dd006120800c0800b47001e188038087b1b700002880040811f2d001890804e080144d129f848026410bb8000a08001c926d8c4800c1340c4001e02f280005001efe0035a08003a90a97a480780800a6f1f0d74801265f188000409379c9000030801e05db940006080f1e70001088086082025700110c801698c490003c08015430128888056081e84000a046ed800120800edb079e9c80964a47f800021474f40298063834001208003e508006df005011006008001510b3cd0806008023dd00099080a427ee88003c0806f9d011ef0800408001c900a60880200478a8003a092bdf500000c805a0800623c6d2008030080e045001860805a0800bc3024d7481b8083a387000154800c026e04000a146d90004208014710092c4800e06017000280cfae00002124f340040082038100078c805608004eb0105708046080044fa2ca5c82ba,
  0x82fb5500005c8024ba4924007c0800eef0038ac80060806dcd0004b0806e0800bdd05fcbc800408026ef00129c80389e0d0400040800043d45f74801e085660f00010880060810805000d5c80720800649006ca8801a080059501b38c80220800acf0fb8508018080033d00ee808020080015b0e5c40803a0801dc500ad64802001b9f400ac0803dbb0006fc80260800d1f271078801208113ef00014c800a08006cd8cfdf0807a4a3e7c00403acfec001202179800020630dc003c0800d13034f3c801e2d32e0006008002a1191860801c082fef1000198802408057d3022e60801e14e194002408036cd000bf4800808006c50ed52c804c0c3d2c00f808164a70001ac80f608006bb0048c8806608000e5034e0480b20cd9f8000608000c502fb748078243d5c000e1ddf500016080dee30003fc81d60800a576ec55880cc080215f001ee0808a4728ac045c036ae4004c0494f40012080ee0f0051d88006,
  0x57a1800409cccd800900ab048000c085bf9900006080b008003dfd11140800a08003f505f7e4800e06d7f00022304f74007e023df000360851ec50001bc80507ce98c000a080025700a8f08018080061f077d00802008065210007c080641012c800180800269008e6880140351e0002a1314ec0022c10758012c4dbfb001c80800e1d056d6083f6111f3c005a080357d00918080140801f0f003088804008005fb0fbaa88048089e6800120800c8300f75c803c2578a4005cb0fc0c000c4f1284004e5f17c0005a5f387c009011813c00289658bc00183d464c001e080e6ef0007b0801414eca800180801fa5076c48803c0800f594715e080b4046a980060052ac801800817627000ae8802a025b440006080119b0020a880780803ae10123b88046080011b080026901aff503fc0800e3b0d71cc8008084424f0000ec836c,
  0x9ddc0007608721c005010e42400180805dad00034480f608002cf00584880ea0717f4000451105c003208037750169d88040080003507bdf8806c105900004e0ac25ad00000c8002479960008e708c5400ba080570b00543080d808007cd067c20800ea2fa0c00220801039003b40804408004450121d880040800d87004b9080387f364003ea081b41500034481b00b16c400100809feb004ca4803c080085d07d3ac800e08011d100f2388136085ff170001ec8140be9b4c00120812b3500111880280800a7b2928488080075878001608004a908005c900843d0050508d5c003408e254001299036000aa0520ac003c9ffaf40016da7138005408002830800397005b81003206d88c001608001c90800209034ad1001408006c533c778802a08009ad00da74801c08027ef00f384818808038990232dc82f47c6bbc0042172ac0003ac864cc0290080059904250c81aa,
  0x8011ef044cfc804e08002f509dbe880640297c000b41b028800680662a8005e21db24007270b9480014080416b001b40803c01c5b80012080016f0ab6948018048494000608006fd06f9c8801208121d90016f480780cc97c00c008001cd08001cf01e06500bea246f8004408010b10206b08216080042508008dd003ba503360cdbf800640801c2b001cb08018091ec0001e08001d30c25a480740801159002df4802408026b300067c8028080101f00198c801208000e308001391d8aa1006008003e502c5e0810208000c508001852f3ae540240816e050017dc802008110e10008d480be0801e2b008a48805047376800ee72d20c00cc08004930a8b7c801a08041b7006ad08024080f2270001a8802e086430f00003c80680800649200254801013be4c00721b7a28027e0812b5700013483ae0dc180002208033a300c45c8020123cac001e9284c00028100000b2fc1f0801408009710b5e28808211916c0002,
  0x805c3900165c804ec5aaf800f208004ff00455c80dc13ca4c002a080386f00178880aa16d66c012a08009592f8a10829a05b5b402e40206440070080258d05517c800e0804f870126c8801208013c30031fc80f0082ad9f00029c802a08000e30174e08036090943b00001c800a0803cb500066080327fd144000608012c1003d70801814fe00005a08000650800199027f5d00d64c24e0004e080015bae0bdc801eb87a18003603015c00300805dd7000e04804e080060707b660803e039c2c0010080046302f7e4806803b0bc00a81ba1fc009a080071f4c80908468080103d001b60805a081886b000504805003dfc400ac0e1c9c000608058df0017e880205fb8080006509fe4002e08026f500084080e00423800036623b6400ba0205a000e808013810011d0812c080026939efb880a40800515015af0803a62c6940002c22dc800640800883332af08026,
  0x800abd06dad8802a08101f90002fc801008006d31644248032615410000608005bf1b42c4804008001e700f51c80060800d1301bb288008033028000a11df9c00bc080eb6f0019dc800c03fdac007e0b8d480034080050340470080aa993dc400a82cbb1400a249d6f8002203d2e4001208007090de270806c0800d4f009ee880080800e4b004568805208005fb013bb4801e0d324800c2080457f007bbc82520864f250000408078082188900047082640838b4300011882a60ade4c00700806e03000384803099059400060828de100009080ec3b4a48004608007278a8e8c801208000b30188e8801808062d7011a7880ec1861600034052698003e0d3de4000a08021f1061ea8801408006832f39c0801019c6e0006691f08c000eda85f8007e0801855009ed480e808016db004d4c804478d804002a73de9000161843d40072080023900810080ae,
  0x182f4000120a5144003208f49800244cfe70002e08000f1080026906c00d001808023e3002ff4802c080055d01789480420800a6709695880720723d400240802897097dbc802808018711d3124809612cba0002c033268001e024d94005a0c8c98007213691c02260802f09001f38803c0809a1b003510805c0804513001a78821065ed0804060815ad500069c8024080006b024e7c803208b2a9f000020800a080396b000aec8036102ba0000c08003711696c88074080275f005aa080043fa1e8008605da54000608004a321a24080181cde3000040800cb305596880080ff2f8005e084f4c900027c801e080266f004e0080ae070f2c00180800c1110221c8056080455500e4088046085e03f000144806e0823d710000e080f41782d8000c08013c306972080363ea8040032083b0f30003b0807025161001c2080175d0024cc8012080026506fe5883fc0823c2d0003f081c4,
  0x180000d3f7aa4805e616938005c08007b5026600804008001bb767e80805a02f4b40036046860000208008dd01bc1483a8080a5c002a167348001c080011b090d80800c01e948003c100004342bf10800c0c20e800cc08029d7017c40801a120db4004c08002ef00722480ea08034a50211208024305ef8001419645000484f1da0011e0ed90c002a4c7430009092733000260802795000a8480340fb57400720842d8b00010881080800bf595b878817003b588002210239c0068585b440010080775f018c6c8068080ed9500059c81c208061390033a0803601ff9c0066089ad39000058803a08011a7002a84802424527400fe0aaed00028080078b0223e0801e0800653018234804408001c9035c14802a0215d8008e0258240134080165506676c84180e937c001203bdf0003608001511e753c80ba08008cb0303f08048,
  0x81ee0002208169df0013148002080684d0015b8803c08822000160800f4d051ffc8078080004f0de99c830217618000160801a3f01d81480360802b330098b880021dc1bc009001bd2400b24a0d6001e208003d1054b9c808a0800c3100389882080801d5d002a188182080186700362c802818b454004a08001cf00c550802e08000df01dba480324a4970000c0800053290428800a0800509012714803e031408002a4c8e44002e0800e57605568802c08001c90800347017c61001004ce00000808bb3ab0000708046306d8c0096021fa8018808958e70000c88412830ae4000c094a9400120ea4f8001459d1a0004e080021d04a434801e080003d1448f880360f65b40022080024b03808880180f11b8001a07ef8c000a0577200050085600048c0808c3b000308802a01e1ac0004157c2c00240be8b400120800e4b0cc9608056,
  0x639c00020080358d04ce8080160800ffb001e24806805084c00060803a6d0008d88004487e30003ea3843c01ba080bd67001c808422082484b00008c806408000e506642c822408004a300791c8072cd968800d008a22800625ed53c000c080cf6d006be4800408008e14afacc80b0080875b000a648004032934001aaaf488000493db60005a082b17d0001148044164da4006608047c3004a98804c080161930408080301fec600072080058122d9648044080010d01561c802276185000300800e21064350814c3c25e8022c0800683010c20801e08083510003fc80800800b930a75f4811873ce2403ea08000c5080033b08f8e100540462d8000e080059f025d9c80486ce594003605d22000120800527231524800a081ca7b0000a8800243c1cc007c15771c004a080098f0024c88028034938000c080259d027f3080bc044d580006023d7c0006,
  0x5a1d9c00fc4d0624028217fd88001014dd6805a85ab85800160800d8b0c81cc800c080008908001c10dac95001a59198000368c14cc002808004070066fc800808121b7001cac802a08006df00542080160804ec1001e0c8072026a3000420800e7d00a434803c080143301265480060cf73800b608003f5004c0c8016189ab000b408025bd00a6f880322a348400040801eef05c9ac800e0800e1d057a40801609bbc8900000c801e0ca668000e226a6c001667a430000c0803c11023628801e080ba2b001fd480a807d334003e0d43b00736080842500072c8006080049d005178802c08000a308001330510a1002eb5d6340042a4a9c000081aec7001e408024a1005748801e08028c10056348012080016f02afa880e00800a210991a88018091d18002e080045d012fb4801a08005b30040d880180801807000ab8801237b10c00100808f3f00d5e4802484963c0006,
  0x804ed100065080101ccd70003001b630001a080057701595c8022080019108002bd015c19000c08005c907134084863ad5bc00f208001bb009fb080220a036d500000c80360403e0000e08289810003bc803a05edd0006ec166dc0036080cabb0008c8806008316fd0007a8802a080109100a3f4800c081240900034c804608000e52cc85080c6020cac004809560eb000024802c0807939003c94802a972d18001c0b5fb0012e0334b400f001a374021a08010e70346e080360800fef005664811a08000e90fb7008008080023354299080b4080110b0eaf68804e02dc1c003601a48000d008028750323a082900e5940000cc032a8002a080099b30e1948010916ac400900801741000aec802a160d400024042018000e080692f00025480be082a227000420800e03bc3c000c11033c00160eb6800024121bd800f208006170aa5dc801c05bdf4005c,
  0x800e8733de54807a084be69000058800a3206ac00240801d3f06e24480da0968a800180c5048022608f3c47000054807e08002770167a080f00800e6b00990083fc08066e3004e188068b48938000c080011b00f0e0800606bc74000469b6c4000e0fa3900006080094d164c6c801c08002f503a8e4802a03b0e80096080078b045d8c804208009a3ce7f48804e08001330210548084176a9c0062080042509c8c080480fb270005e030b3400fe080089b02754883940802e1903ba9080262b575400284834a400020812cbf000310803c08156830009e8806c103d2000345393e8010e6a0ac40042599fe800208098580066087366f0000f4828608005a731c2c08120595f8000022e8b3c001808005f3002d7c8072080a8550001888036057ff4003a0800eb93e9ce8800c0803581016a70801a1a8fac00960801525010970803c081c919001b388024,
  0x463c14005c081686d000814802e61c8f0010a5c5c3403a808004cd026ee4803c08003130bb9f480224de6500050541c90004e080094900691c801c2a194400200320a4005293f13801228059c400040800655003f6c801a0808eaf001a08800a0826b1900006c801e4826b80006080118302b494803e0800b1500614080a802a0d0000466b0b8005a0800b1b10b83480240800e751f96a480d2d25898001217e4dc0192080015121390080360d21ec01620818ded0015308264085cc80372026eec0002080013718f46080180802947000a30801802a740003c46169800480482a80004080052f011af080200336d0005e08004eb90729c802c1a191c000c10d3e400344f3a7c00c8083025300004c80700800c950050f4804402833c00960b18ce3000008802a08018f5050e3480b8080939500158480aa080089f00fce08022,
  0x83fdb5000228805a0806629008ea481161000025d9a1e8802a0801163173e048060080041b014e9480363a5f380274080819b006ea080e0451ea001e60972b5b0000148102080da09000590808e03816c006e09538ff00002880301b80f8000c08034e108782080040835c09000318803c081227b0047a0803008382ff000480800c081a5eb0000a880602b3f6800902ab628003616c28400f220000054a33d880220abf84003c066f84003ccfee5c000623a70800086938f8007e0842781000044804c0805fc500210c81100800fe900126484620c81b0003a5ea2d40012080004f08001df40e5e900660806781000d74806e08079670073308070080ca0700033080300800aa90056d080081c0160003c08003b3502af880900803cb5005c78802e0801d7d03d8248002b7b338001608005fbba5b7480140f494c00940ca68c003e971f5002e808161690000e0817291f464000c,
  0x80468b0349bc830e0835243000050800c08005775a93b88084080061100f710802e1ce774002a10152000d21b1314000201dac8007e17c71c0058080f5cf0010ec80420802629000a68809c01d1f00012d7c034004808003370159b48008081fc7b00047c800c041564003a0815ea7000fc080060804e4f0003b4801408014e30012bc80104b5244002608005a7008fe0804636c6cc006832cd1c004e080b269003868811804a9e803b4080074f00b97083a80630c00014080406d04e9b8803008742ff0001a8800c2b8aa0009c0529b8003a082c5c0054080024b04454480960800b030abc6080561bde7c000c055f64003408280fd00042c807e0805f77020f28800605d51c0032c598a8006c1d66f0004206a4bc000c034544002a020b40003c0aac180030080125300c1e880165e638c007a1d4d2800d0,
  0x8038c50008dc801808000fb034a0480060802e850141a8807802344800320267d4000a17091000260806aa30009a4800a08000bf0a82d0806e0807d53000d24805a0804dc9000d40802a08005d1003134802e094110001e08003970173f480021293b00064080458f00799880420f0dec001a0807d330132b080880558c0003c080040f074b08805a080dde700012c806e0804b77015fb88202092b140056159de8023e080294701527c80eaaa36e800ae08052270004d48030081306d002bd4800e08bd27500002080120801bd90b560c802a080d459000ab881a8069a0800180800d550c03d8801a082e8070000ec8084116d2c0256080295d000a80802c0800049080010d0392f90028145368006e080856f000224802e0800bcf09f9608032b51d5c00162f5ad0000c0cd24800600809941001ae8801a08001f71e1c2480940802cb705c76c800608001bb02295080560800eb120f23c806c02f34402e0,
  0x1f2a0c002a0554a800580805ed9001068802c08015c502d8808040080002b0800065066001007a45865c00280803bd700461480140cce0c006608d848003c08009070297d080d00808c7b000c30810808006537f13a082a608029d7007c44843e08000610800599044c89000614259c001a2d03980040080007108004930250690032080e045000554800aacda60005008016cf245600801c06ab18000208ca8fd00001c800a080013302c6d0807e090f69f00003c802008003c7005d14803a08002dd7e1800800208004c1005cd480600817bbd00059c80660a8f70005408000b50800449019f49004e4a177c00840800265079f0c80060208280028226848003e176804002a947818049806c0e8004801e1d804ec10136000303eb700001c08006cd1ea308804808037610291a8800e080114704439c802e6c3cc0000e08016eb02f32480040800101019524800c0821641000474800c080130740bc0c800c,
  0x8001f308002d7007f2500340819cc900045c8044628f240006080ddcb000c2080ea081507900022c801c0800b471a1fe480320800c6196e290800a0804a5d00065480480804de100b46c808403efc4006227a6c0004885ab900046080183b000e648062622c60006478bcb8032c0808821000c40833c0802d9d000638816e082cb010004e480100803a030228cc80d20802d89000be880380800043ca46a880ac03e0a000240800cb30025c880180c2b38004806a0f800240800a678c4ab0806217f7f4002a084d780016080386f02006480321f16f8001045ec880050256928001e771bbc00540807e2f002054801c08048790075e480de0802231001cb0879a08005fb2a757c8006080125f0d94b08072d47eec004026354400060818a91000720802a080259d03078c801479d95c006608550a3000038800a09d922100000c80260802923000898801c0800097080010f0ad641007e0200040074,
  0x8000831d4a208008294f7000100c375000380346c0001c80c35800c0081538f000528802c080249b0b339080cc081b180082080526d002f0480480495fc002c02c95400e40804a8901bdcc80782dcc2c00a8141be4025c3ca61400080800a6f065ee480d2084fb8b0000388012080057708f67480280fe5ec00e4080b0e1004d04800e087ce002562c6d840200086c2b70001b48012d081300012909db40096bbbc40000a0267fc001e085a38300027080060800d5506aa4c8042080205f045ba080200803cdd018460800a2fa02400440800883002fbc802208000a3080025f041c4100e008001f318500080b40c8608005e0809b8d0076448030085dedd00003c82fc0804c0d037c34812c0802ae303bd04816e08a05a9000050821a080bb9d0001d4803c0e2cec010e0810631000648801a0d808c006c09fd8400060805e070086f080e819fe600002,
  0x8000a3022640802808273e30003f0800c0806c6700ad28806008007eb151698800e08013810591f4811e08040b70003c0800208001910a0a9c802408038ff0047bc80369fed88001c0800c2504f0b0801e080011908001b1076c8d0014081e1cd001414800c08017ff001544806a086258100018080067559dc004208009e30071708084297cd80024080ac93000a2080480c61b002ac0800083049ab881b808032ad0912b88364082680002a08004e102c88c8044080062f029c7480c60800371147418800c02e10001682f153000124e1a2400be7012500012080069dad40fc8048080050900594c80120810fa30041888014080c6f1008f908016080027738f16c800c08155b900126c8014086d0fd0001ac8016080fd0f000138806c08012b3001ce0803cc05dd800b408810310000c0800806419000120800d2d0077fc8046080003d0ea48080f008000fb0da22082f00827e09000140821a080020901fd3480a205f2f800ae0801a2d01ae448006,
  0xd2f8400240804409000444873a0800a9f189800802a120d7c000c08000ad01fffc801c54897c003c78a26c001e080049336ba78805a080204d07155c80140b0464000a08004e1044b38800e0805c87000bec80060c84100034080da7b001ff8815edb7bdc003c01e284000c080036d005a2c807808002d7007534806a08004b104cf688030080015100b2f8803608086990007ec80061293c0003202f70400043abbac003e0a647f30000088090084e71f0001a8801808051970045f8801212b27c00180b1fac004662134800ba08012410246e4804a08046250010a080100800b1b0fd200801814a210005a080931f00eb7480420800d1f007ff882d808009a9005278843c0800fbb0012f081e8080091d044de0800a08000970cf6fc801e0991b00008080020b0bcec080040800e0900d1588014081c2770017f0806c51fb0800160800595381eac805ca9cd6c004208000b3058bb08048,
  0x31a80000a0803d1b010f44803e0808447011d5083540812fb300114883b4034760000a080577d008214800c232adc002ac52020001856c8b00014080386f006458804608075e50007148038081309f000274809a080017f13294880380904063000058800a04962c00080ef504004e23877800360801357004e6480e24775e800f8708bc800b8080038f00d7b8800c067b00005625646c00120308300004216f1800ba0878c830000fc82d60610980422c702ec001c0801147158fc4802a080017500c888805c02338000120802e2d002d94800ccb761c004008002b35a7f2c800e08016eb001448803405bd40000e260f6c0028b2b6840092594730005808017e1007e0080561a8a140066036088002a080062b003cd4808a01df6000160805b0100789c804408676550000648046080002f08b56080ae08002dd005dcc80e4,
  0x2d33fc0002036fb0006c122d380022080139d04fbcc802a08001d300cea080260802e030904cc802e08c5f8002c080015d028c6080160d4124002c0801369000cdc80180492ac0012080b435007a088004038d00003007eba000de0800a3100896480785db274006e080059f022e58812a631ac40116360e48003410da300066034a640056080b52d001d3881182e114801680e611803ba05a4d400261fb6080010081228007828c8a8000e08012df1f73d4801225d0c80022c3603c000606cf4800120a1229f00000c807e0800a670849d88044d959b0001e0835a73000124808e08039ef00b7d88018080035f005c88801a083564003c109cf400240d9774004008001cf00cf84822e08000ef01933880420196d4000e080048102a568803caa3ec0001e033d04002a09b3900018,
  0x12cf78002a03603c007824a95c000c08151cd00045c80800809da900ea2c80ba0fa018008e0801d23013ac4800e081ed810000b0802e08002811a403c811a0800107047fa081524c3a24011820000076bba34807208005cf084978804e0880d4001e08020ef001710811026947001ea3dfb3c010a64ad980142367494000818bc6c002a08002bd0800977005921002a1385cc00a8085ad8b00020c801096ad640060080006b0800101023ea50044cbd0bc000a427f80003811375000ae0827f2b0008cc811a02e28002ce02796c004e1117c8002c0804ecd0005b0802e161bec003009ee8f900000c801e0982c800367dccf400145a17ec008a098b70007008000b308002e703fbd100380806c7300e00085a608010f301f244807c12a8fc000c08000433e286c80020a92a0000a10b21c001e0f1170000608010730016d48078,
  0x8002390089d880180800257013e5880600801c2b00f90880ba08002e7080087100517d0036082b29d00062880cc03bb9000180805d6d006e8080c0080017b20860081da082395d00055480ea08008690136b880601fbbd80034080201d0013b0808a26eb9c003e08000c70689c0c0647b0138005a08041bf00209480120800bcb05ec2080360805fe3017c4c806c0800e572fbc8c807809b0640008080d12f0001fc806080089c0010080179b001e3c80140812be9003fac8016297a3800660804e9503e0ac801e08006111b41a0800608075f5010644805408042c5000aec800e0800c89016510801601a16c013e09d0c8019408773d100010080d8121fd00370095da710000308020081b5f9000d708028080758b0001e0800c080078b009d98802008138c7000388804219724c0094b7cd44000e17e84000303a1ce000341db3c8001e080009706630c80440800e7525b73c80120804de1000b50802a08609dd0000648082,
  0x801b2f006c2480380800313014504801e08004bd01520080180812715001ff0806408002dd026bc8801a080067904bf4480d608019ed0b8698820c0803a4b00abb0816608000a708000ad558805006828c5ec026a08016690e426081366bce4400bc08005ad0053fc808a2365580010080085301f66880500264980004080035b00be20803e08000c70346ac80540472240022080087104534880480b95c8000c080d5f50013508062089f6c00b808022310065c4801a08001af00cd28800a0baedc002a11100000b60801d9f00182c805e08711730000d88462084b15100003c82be0820bc70000a8802a08011d70709148056027f88003408f576500003080140802333009158804208005515ebcec8022080c6dd000240802408002cf020da8800c080015108004eb0166210008239f50009008122c90000d0803419d62800da09158e500001c80069d4c1800840804465006b8080be06f05400680801741000e6c80be08077210019388050,
  0x8013eb00dc248004080033704fa1c803e08029a70013a0800407d7d8002c0af240000604d174001841e814000a19bb100002080b14100020c86be01c11001ee08100c300220c8024080262700238c803c0b5edc0022044a3000080802b270a7d80808808184130001508054080003d0a40588012080663b00d50c801426e0e4000a08000a708000e30c0199000c0e3610006c0800a85ccefe8800c083e21b00036080920804f6d0004948016080158f008d908002847ae400d808156f500020c809a0800d0302161881e808001cd05642880160c009c0002081af69000188801e26ea84008a087a2c1000038801002b8d8003210c52c004008001c9063e7c80420864e73000150812610f61405f676e518004c01e180003201cec4003002debc00160800b47229cb0800e08001e700b29c800c08032590015048016579cf00012b447f400084420940028,
  0x8002cf00ae488008080016106e668800c08002810ed7a0801608015d7015dd4803c080521900192c807e080483d005a0080f243fba4000a0314580006107d3c0066080008910ee10805c080008b06774880344b08d0005469d9c8000208000b32ae11c8082300de000120266f4001810000430f5cac805c080730300a7848058039da4001417ad2400de04dec000100812a4f0001e08032b511ac00280826c1b000294806e08003f5044890875610594c001017dffc0054098304003c02bc2c00b4081568b0002ac800e080017508001850b7da1002808003a9049950800c080092500865880062c676c005a08008330f4c6880205b9e98001c0800ce5468c008020087d543000040805201f254004e27528000241adbb800020739c4000a08000c7022920800ca5a24800c68b275c0012057b58003802a35800d25f2e940090,
  0x800853039a7c804e0804639003238801012e29800720800b8902778c802a075450009e3e0f74010008003df003a44805c0b4014014e080723b0004808104080413500083880100800e210018d8805c08039a70007a0824a319adc023a3d5378008c2ec5800006080220f01bd9c801208029f30067308066080042d0093c480220804ec100c9c080781b54f001bc081352b001f08801284dbcc002008023ef001b3480061fdf78000a1f2a74008602f128001c080090750e0b0800e08005ad629434802e118b18001e038004005401cecc0026473a980058080018d06e4d8805c0800ae51a5c00803a080320903de3c81581ee9740024744104002832f604001208034bb0025e0806808004450056b081ec08020fb0060e884f2c4cb4c01e408062d70012b4804208244d3000258803e0818a310007848016081d6f30013e08018497b500020080037306ae508034,
  0x8025ab017040800e0800f1700972480a0454734003c08000e51fe45c8018083978500009c801a057ed80018080051501f80880520801147002fac8024082c6ab0000b4806e080033d08004cf008ed1001808003fd0abb60802e08000a305a4ec80120c94e0004808003f1021ed080e408f2bff0000188068080aa5d00c3b88028102e280030080052f01e1688008080045d02ba1880640804d33006c30809210b5cc003a080008907d26880fc3062a001583992f0071408f91e50000288120073448002e0803b5f00516c80300813195000174800870b91c001c080177b00360c80841cbf9c00080802345001d3c8034926ea400020805f470012808028024030008c0807075000ea8805831eb880014080276d000dc080340d6c38000608006bb18e2a4800c08001df04ebc480840835f8f00009c800c08028d905fa0c8018080064101a19c80020875e7d0000a0804008000df04d2e0801a08066cd0043e4805208008c35dfcd88002,
  0x80085385995880d808121db0002c8800a080078d08dec48012080033700de0080840806869005d1880080800029279dd8803408730d5000180807402258800a8081a6a100041880e80801d89197e68804808577a9000048803816e4b8037c6f108003aa1c0a7400040800b65003e4c808c080189d11632480ac0842b8100015c80960e1468002c08052430174b080541bc5480016082fe510001d4803807583c001c3962040006080018508003e5032da9002408006a10140a080bc0410380018080010d2a3368800a08015110041c480260889cd5000028809628bd2400be081f1bf0000f08002080842500023c806008008f9009f7c8024080664d0054bc80c40801b3b006504801403703c0022060ab0003808000b308001910213410058080bcd10013508014049198002a5e2c340190080529d000f3c816a08002cfd950e084f8388a9000ba03da2c010e08038530298608058c55f50001a4b8f9c00be,
  0x8005d507bc74801c08001615a09248026316978000a0800133144b04800608130eb0020e8802c334c00001e08003cb175d14801e6519c800243b6fc0003a1e14c4005a08032e901336881a415807000384a6120000c081e671000c58801c080dabd004e90804283a2c4003008b1c9100006c8038051ca4000a29512800324f52ec008836b544048204067000101c97d001f810f320004a04262c00100448bc003224f59800280811dad0000d880020800d4f0047a4800a02ce2000500ba40000a20801ecb01dcfc80485e08ec003606094000540800aed008a0880840803d910004f080961a04ac00b2080b8d50040808030080b5690010e080360687e4000e080051b0055d8810e02085400040302340024d34904000e080114519cc70801e04723c003020bc3c006603b1880060,
  0x8071630064c48006817e3800060800c61001b9481480802bfd0017c480480870f510000b481260ed7800030080118d063c6080060afcd400c20ab6b001480800fb306720087140801a89007668809808022e100bed880180dce0800180b4a50f000008800c0802f270004d0801c0807525001c3880200a961e500000880180856dc7000038801e09430c002808000d3031dac800208028d903db5880280800de55e94588014084584b00028080580800815002d308002082b1710001cc8004080480700057c801808022670335dc800e34c4a8002404b17000e801b120002c04df780024080b6d7008840800a0825d030000b48030023a0c003c205e9c003208566e10001d0804608004270800557004d65002c0801ba7001e34806a0693d800aeb08a9401ac0800edb0022248598080913d00474c80bc53d02c003608000a308001cf16a9b10064a0f90800800867de1000088803a021a5c003054ae54002c,
  0x80214f00aad08018080002516704080240801fbb01e13880ea0801b6b00114c811608006c50ce3d8803a08043a90006b480600801f670251948018080b9150001748078af7e74012208118cf00062081061204440018c79f44000e0805db90004b88036080303b0014ec803a085ceaf0001688086080ea71002a8c81ea86e48801f41b4ee0028e32c80c002208014bd105a80803018a560004404d2b80066080188f1e95ec803408d6b400080805efd007b5c801c0bdd2c00021a4ed8003a08008334188b480e60692980028080151f348f48805a09e874005c080654b00224c807608012df04d430803c1c6e780050080232900fa8881ae080092b02a5c48150080015d0644f4804a08001a3144188802208058c0042080008b02d0c0800c080042d2011388050041a28003c30e7b0001623a80400620803635004f60800c08003730800449011249000a197fac003208001af0096708006,
  0x67828802300e969800100801ef700e1d8806e08398650004fc805e0bb5c0009e080010741d32c80360809b1700b58880420801b5500b75c803001b394004208a0769000070807e081198900071c8004511dc4009605fd0000420800355008fac800e0486a0006a114324003608016a90154e080362aab9c000c033d7400a21ba6080030599778009e0838c8f00019c800c0800c95001e1480280800223013a4c8032080267b00221080220acee40008080323507873c8078080043f01cb4480c608013810092e081388aa91000601cf3f0022208004a91455ac806c03bb9c0058023ab4005a0739b000a4080078d3d7e78818c080033b08004fd0052d1027007afb0000608064ab001b1c80468676a800303be758002c0800199040d6080be2076fc000c080249b03939c80420800bb90018d8802628919c000408fb5c00060554b8003c,
  0x8002e30247dc80040800b29001e24806c0896ef300003c8014080006507cc5480285306c400027e1eb00048080006b08000971dcaa1004cb95c080044080dff3002c808004080013302c028803008300230001688012180a2c003208002b30441508028051fc00002080020b007e2c81c6080cff7000450806808bbd83000020804205f5cc015008019fd007f9480160ba0f00006528bdc004808000a701ac3480020802b4f000e50802a48b9840036083a7b7000070802e3acf2c00c60897a4d00004882d6080003b03e664800c7cd72401b002aa2c0362080044900aa60802e1242b400ea1bfab00002024f2c000c0800869882fdc80100800049231bac80200803a5101dac48018061874003008012af007534805a080035f0691d08064080011b0ccb588014081f8c5000080802e277314002a080246b0595b0801408062e9013858803608013d90010848010080164500cef480321097f80430,
  0x800977004e0c80c00822a93000324801208001b704cd888008080118305d178803401e960001808002691cdbb0801408001bb198fb8c00621221c001c0b810400542ed97c00480800d3f022e6c8096083a391000060800e0809fe5006b8c80340807fb5004434803608046df0080d080e4083c5ef0000a8803808013af035f68802a08008f50185ec805436ff14002209529800740806ca9019b10830c08056e70054f8822c0800c7702a4e080322f0b34002216d65800a80b50380056080349d00101c805a15d6d8001608ecec00026c2ee8001209194c00660804561040fb88058080194900340880840800bcb0019b0803808000ad08001cd09a8410016080015b02ab34805005a44c005a08002ef3e3140805e080179b00183c823a1c96b0009e02345c00120807a930007308034080009d0800665026f5900b401bba000ba77862c008608000fb27e6e08024793ef801cea98b0c0378,
  0x801f0f0027348120089831b00002c81b60800359025fd080c008084050003b0812008004a917d31080ea08007c3001e74802402cd9400161a5b78003008003970078788014080025700cee080342af4f800060801169004cec802a08008dd007b4880800804045007e5880ba080120d003664802208001915ceb60802a08683f50000b4808a08002bd05cd18805a085074005a08fe67b00003080481cd040008a0435cc0036080040f0552c0811a08011810e8254808c04f65400060a82c8003abd438c0032080009d08000df01b891000404732801ac0803a6d01937080fa9c64a400f20e6bd80124080565f000390801a2097d4000408005db56dcb480920808fad0048d0813e02a52c00522a52b0000c2620980024080121d001c50800c077178000833ffe80004823080009e080e61b00080c80be081816d001d88814c0904d0000a0229a4008c45695c0364,
  0x80055701945880063739a4004e0805cd7009a208026796ef400400225cc00084f73d4002a0a3330001e8a110c0024084a6d10002bc8058309e4c00ec02163401620a132002680800083080010f02cc11008a080253d0026c4805a06afc800f60801003044d0c81dc2f9b040024080041900995c805a08001f3060d8880780803857001a18813803474800c01ce2a80006080031d0800737005975000c08012bf00ae1c803a44bbf0001801a94000360445140054080064106021c801e08000599ddfd0800c084160f000048808613373c00f60805135002ae080d8080008b16927080700800c911b2a90802a6acbfc0054080357700483c807822b5f400603ee434002c133804005e100e3000a209783c00ec2a650c0034081c70b00096c804e143070004408155f3000ec882fa0787e40004080715d00fc54804208071ad00a2a88086,
  0x515a0004e1b25ec0014d1c0cc001801ac540024080127300844480340817e15000114807a0801951119f0882680819cc300052883fe1d1f34004608a5a01000030805a2597c40006080660100b790802c0803acd0077f8803a05814c003608015c1012c488102080fee900023480e6051cf8008802cce8000c02940000300e052000b608000bf01354c801e080079d02b4088030661bc8009621734c002e080833f000270806008005f30068108080080030518e810800c01be18004808003c703e578800a0b559c000c083a3b700006c801427e6540040080d597007c8c8002021c5001267dd0a4001c0ac0a405f60801ba7052be081240848c3b00007880c8080d50d000208808208039af03645c819a0d43f0003009dfcb70000108064a9c8a8002472ee20001408038c5000cb8800a08001fd3ccd4480120e4780008c080c173000e688010,
  0x829a0700087480ee14e7a0002a8240f4000e30b2f000780800b650015808034b2bd08012c08003cb0477c0802a07377c00b60800a39bfb60080420b1c740040080b215001584800e0807e730017e0809c0ad8d800460e6694010a17e7d800ee0198e400020207880004080015105d3608014080009d021568804c080051528faa0808008006d300fe208042080f8d7000284803a0800233391c388026065fcc0154402b1c00180788c401580e723c04de02e4b800680811c0f00032880287a065800240802ec1001e90800608023ef003e94802c139204003a08001eb194c88805a0998c4000c080f4df000234802408008210137f4800e08006493dc11880060800f7f06a00480ae0800b6f004c00801c098ad7d00001880c638e44c018e0802ff90081e080c4529f38005008058d5002108801c080122b0039c0803e080010d00f094806008007cd1ee8e48052,
  0xc82b0000e0800b93007a0c804e9a751800540248500004054348000c080007f04f83080140831c210002a880a00814287000e88803c060630005a08119e90006cc813e40afa0016ea1f8bc001401c564003cb62c84004c0d72bc00120bb098018204713400b81e726c00ae0800107389c28802008258a3000c6880360803cbf01f54480ae69fa30000609dbdc0016089b97d00007880086d983800420800503025a0c808808041e700549c80546c60e400d808177dd0000b482de2a66e00018080d70b000770802e08012c1002874809c0800a4923742c806e080a55b00028081e408010af001218801a0804133001d2480a00815ee9000b04800c1018ec00060859881000060800c0800bc302c71881520cc994026e080006d08002f50235c900325fc7c4004e0e375800421384dc00302f5e5c00a2730f60009418a518003e,
  0x9ed67800860802ac5015814824a0812037000468811a0800095033a2c802010457c002a20f2f0002e1ba404000e080106902bdf881020e7afc023802394c020c2b5a3c002e257970001208018c1051e34803c04305c0072080089f1262d08008080007f2292a08064080024b06b6e880b481fe7000360800c9522f7dc8038080031300e8e48012080026b05c5f08046b445fc02c6080135d0365c8802e081402f00015c802c082882b000df4802a085696b0001908022027b04004e126450000c024be8004408007610034f08010080243d00beb080200804723000eb0803c080091d0c3c08805e03b61c033835ee5c000c046a3c00b408008510026d481ea0800cb3003138800e041b34002208074b7006c78800c35c64000180800c6d0aab50806e082c4fb0002cc80900800bc300ad148430051054004a27e260004289795c001c0801885001674805a,
  0x80044305ba3c802a08000950d202881680cc5380118118578002a01fcec006e0803dab005f38801c092a90002a08077cf00045c801a058678007e080ebb700019483340802b4b000da4802c56abd400220809f5300c3a88030080457f000438802649d614007c08000e30d68cc806248b5c00028032910000802566000407310a0001e080433900492c804404075400fa08014a10063d8800225962401fc08013f3001c5c817a080bd590018a882040801369001b90808c08002e32a31a88006080074f11b304804e08006cd00f8f0801e180314002e08213850006a8815c080f9a3000120812c34702800380d5b78002408002dd0dacb080d0080e68d0014708024080577d0148f880d4080ef930005008016080051b00314480440ba914001c0800191b3e2fc80500802203001e4c80520800c11015270802c0a3028006c4e32e0004e08257b1000f64815c10e784000a,
  0x8030ef00b6b0813808004d501810081b008084f700022080060c0f340016080340f013218802c01de3000100802f4500519080120800de77a037c804208000c507fe48804e0813f5500141c803c0807441008f64823c08050c90088ac8324056d1c003605fd680064061a40004208000ad06cb64802c0860ec50000ec80161df38800180956e8002a40e264000c0800b9b0e8644806c895ecc0072167460009c08009234b787880180849a800120800ceb01be648056080464300036880060748b4004e49f900003408024a1002c588018080026b08003970175c900920cdcb43000004801e4482f800240800517031c40807026da2000120800f43025224800c08137110001148012080003508000650f2581001221fcfc0014bc77840052180000508000c19d2ff104d6a15f1c002e0802e390013c8801408010a3014ae0800408004d5ba2f2880682d7da8004656ec2c0024080546100125482e4,
  0x72350000c07c588007c08000834f0140804e6fbc34001208014452e0680803e031334022e59df0801f6081396f0000e4803e0865f5f00004080640a27c8001a08ddc4005e0805435002028801e02befc005608001fd013ba0821a01af1c018237c078001e053d6400280801db70016ec805a0c2b680056080113901205c802808208250000b4801e050eb0003cc5b9f8000c0928200020056420002408000c79a60288064080029500d89080e00802ed3002d108028af7100000e08067190071248006c47158005e37932c01b8081c66900028c81d2080080f002478801e0818e8700180c80720804b59000c78801824f9d800120800fb51a1d8c805a080040f0050a0802608008f5001f248066192a58000a080005903e01c80626086b00042083ff530001c482080800d8500ae3c80800819939001594803c08014e30027d4806a08008e1544ad08050,
  0x8000a30246f883c4081412b0002108300168750004208000fb016e24801a5f06780010080011bb1f918808c08899a7000140800c0a6fd8004602184c0026083d4b3000230800a080064905eb3c800806edc4000c63ed04001c0803e65001ca4808c085977d0000ac80720808a8500496080b4080095f0043b8802a1f2ea40028019734001819d0dc002a0802a6d016530804e3093cc00c21c1a50006c0800f4f001658807c577da002ae1701ec030608001a5080030101aeb90036074a1c0072080032b1b3308829e080011901671c802a08009ef001bd8803235a3bc002848cffc00600805a2f00eed4803c0809241008fac802008efdc007808109db0003a480966919d00034dacdd8000e08002399268ac802e08000611db89080060800883c64fbc80120818e71000240801808001cd08004bd0104d100a80800fd30a08c0801808003c708005cb00a4d100909b11500006080668b00051c804a,
  0x806f17002a688004080004908001cd1c4a01005c0803b21055f288004080096b2168408006080035f01926c805a2ccb800072080033506e84480920974a4f000028801608004d53fb61c802008000bf137c74800a080288100439880920d109c000a08000df080051101cd41001228412400600800095080021d078e1d0006080120d10d97080a2352b0c00a808000610724d4801e0808c1d000f0080301ef2a0001e08002b306d734803608012fd020bf8805a0f2fdc0078ba3ffc001ab5802000f4247d88001e094951b00000c8048080023901d60482d001bf8401f20604f8013e1d67e400024995280046080015100ed54803262436800240803f8b0008908006080d1950002748022080a283008760803e080b989002ddc801ec22f18000c08119e70007108070080042d006c3080380da84000783baf10000a0e667c0186080049d04fdd0805c08042f10019e880060197d4002e08029d706a89080ec,
  0x801a93002830810e7e01b4001008002410e57ac8036213768009e1165340036080186701bd40809a0800aab0087fc8024084f13f00006c8024080085f003624803e01f3000082bb16040020032714002208011e700103886ba0807f6100b1e480444611a400060282500010080025f029a90801e08014bd0f24cc800c08d5ca10000848030080568d01be7c809808021e90deaf48024080011503158c80662b8c98008a9d97e400548e0f04000c080e61500325c8042097400005805a9f00020023f50005e03b274005a0800de70454e0800e1f1bcc0060080ad0500297481e00c3de4011e080033d0046c880bc08179830002b083720800a85039d3c81bc183f8c002263021000aa542594000a21fa08003654cdbc001a041828000c0800d01006310801c36a1b80054c41790003c0800ac1107718807a0800c7302a9dc801e,
  0x82df40003265f0440024031cac0016080008908002e31029a9001e080073701b15c802a08002a1031c988044080042d0043d080ca0c21e4004208005db063fa8804208099fb000264801a08021f50b1d0080c00800b03007180802402cf78011e06fdbc00923f9238001e08012370af94c80ee0800283008dc082d60804d1b01784482a80808aa3000ac48024086a69100008c800a0889b130000788054080683f0009c08008080018506ee7080de080118302d9ac8040c1f7340066138be8001807ab38007e080017510b8dc804e080012501e2a0802c08030790022b8802408000ef192d40819608008f920732480140800853013274804c64f3d40008025c1c000408dd44001e0801fbb10260080020800a9f00716c8004118d1c006e5a7598021617d74c015c080010d06a39c842c08002e7048de4802408a0b0b00001c800aca9f800012080015d03d17c805a08eb780030616548005c,
  0x3c5380010a746a800200800607075398806408002f500507080120824c4000c08df9c0050080007103a4148136080dcd3003c4880800801e2b0d5368800a0801f5100210c804a080002b08001f723c861003604f2ec002e09c9f3d0000188026049c9c00280421ec00620802ccb00b888803a0804b310003548074080040f12e764812027e9240550080adf9003ec4819a080215b002308800a080097700411c800208d490003acd88c4003884d52c0016080132740d3a080140800f0b00ffc8804e075bb4004c0800ac10b574c801e2454a8004e080157f0049a4802408000d3080059901860d006e08018d10016b8806a08069b30011ac803001a49c00140804f91006c94803001d984003c5d9a9400180800335008ac4800a08004b1037cb081b8731a2003a808000674adad080160e313c0192080030500774081b852a63000300800709038750803408001a30800527022d29006e08065710030448076,
  0x831cc100004880740800655037e708046085e2f700015c8024080e2bb00558c80d40e7454048408000f13377c4c14a0800679622878804a08071c9001484802401c6f4002408006fd331c6480220800557016c508006080094943f05c80561658c800220949b4900000c8006080079d17ca78805c0802e39006d70800c123d78001e081873900169c802e04cfe000aa209734003a154d580024085034700015080140858d350000688018228748007e0ab60402400801bbf01f07c803a0800f4f2feb188054080066506cea080200806fb5001820804295e87c00d610fe90005a08006a183565c801a08205c30007a8804808d0e800100ce77806800802581001e588016166c5c0024080080f00bf7c800e5df9b8001844f39800280310c80006086246100002480184bb8a40038081363f00200c801c407124004808005bf389754808a492c0001be08000df080065301972d0006,
  0x80bae30001e0801408065fb000a2880d206967c000a080137b06f180801208000c505bc4480060813447000390801a08006830099ac801c08301c3000054805402a054001e17e200004e08011a5095b8c80900801b4102a444802c1c9da400540801f0f000a7c800a0341d0006208020e307fd3c804008089db004b6c80328fc01800183018b80088080097700568880ae0fd61402460800257015ae080cc01b8580482080352d008aec819008e4dc003e464678005208008ef0d9194806242f7c0000a0804d270004ec80804ff474000457d3a400260805123018e48800a080994100021c800e1764f800060800ed500274c800a0902b800b408036f7023be080200804b77014ea080882b1730000c0dc1b800080800d0f001fd8804808a95ad000028800a2d5b2c00020800281006280810252619c003c6fbe7c02a001dbac00820808ecf0002408024,
  0x190f28006601df0c00a6058d7000360807f19003c9c804e0804ab101ff688018080421f015f788008083c88300060880349de8a000b008000f1010f40801e080017b08001b70293250184050acc00aa08013f90057b880180810a830003f88082122d240012080061f076a708002028874021c080049301196c80c4081aef30000fc828a081825d0004b8802808429df00013880240800dcd005e20801404d2280010081e5bf000bb8802a7dff1c00600801525001adc80b60803b890366288034084a8ff0003f080ce0819ff70003dc804608057230005b8800608006d901d55c80b0c3baf40018080dc9f00052c806a02659800542ccb500006084738900012c80a80968f1d000024815608007c90214f880c2208f4c0012080f599000c4080600800bcf003d00800c081a561001ec8809a0801e2b021a148104214f6403ba0804e91002998832a020fa400729d390000283a5090003008000ad0721508078,
  0x80051106b6b8803e02d08c00fa080683900e628802614b20400646179c40098080120d01ad4c81b6746d08001e01ba04001608004b1bf8b0080180800679005df080ae01f68c002a5e0560003608028ed00f714812c3ec064005a01cf6800060801273177564800c080026976d244804814dfb40030195234000808051a70076348054080725501d854807e081023b000e6082c8a71090002a0bb98c00240800fe9002ea480300e3784002a080020b072600802a04beac00260802dd3085a20802a0801537000c64802e0800aa90b5e30801a08003d700514480545ee1e4001e08032cf0583a8801008016ed026da8804e02fab4000208ceafd0000388118547d5801220be5b9700000481c208055d9009aa08004081f523000a08801a0801d3500311c804608004813cd6c8802c0822955000d4081420800dff62f6c4814008001eb00d4bc812608009ef00a33081a2080118d00903c8062,
  0x80052f04f65c803808095e3000404809c0f9cf4003408148f30014ac801e080a0790001808008115c10003a0805e070054b4816e06d6e0005011c480001ca0ec78008c6dfeb0000a080055db2e45c8008080bfb90002bc803c0d94a4006c08008a500cd4c805408003fd12281c870682bf180030080125f007158808c080f403000530800c0802467017638801c081f0e70018c0801808000add1b950805c0f86780018115e08002a2f402c000408a144002c04b134000c2b8af4006c080246b001c7c80160800683ad1498801e08019cf00128480660828e2f00051080aa935b6c00780813fbd00088c80fa081a3f500136880320800c7700322c805819e114000208019ed001f00800a08008050d5b6480840d6af400e408015c100144c820608003f11a81f080d6080061705925c80560800239021ef881da08cccc007620d28801be0549dc0006080017f3a7ef08004,
  0x5a2c8003008003d7004858803421429000140810b9b0021b8815c080018d0f9010824c08002f50059c880e808038c500070882063250cc0070080025f006054822a08014a1075fc88042080052f14f794801c08005db5dcfcc801809d2e40014ccfb7400280485f4007e080019904e4c8800608002a1010404803008007370591fc80020801cc906257880040802309006150802c081755d0015e8803c5256e000640849fcd00040880c8080016701f8f8820a33e96c025662a8e8004e105b1c000e063770001209a869700001c801c082aea50001a48050c0ba34010c0800161080027701fdf5008c09ce2400e80800f0b1dba64803e080735b000358800c18c34000404092c0000e09127400460e22a801b00925980050111e48005a1e1a14045a0800209007590809274936c000a08003df0931f8802c021fa000480225b0011a08011630046248088,
  0x715c200032cb85d4004c4dbe54002a13b87004a00809167008270836005641000ba6a72c4001e08002e78bb5208028052b90000808003730088c080522bf4ac00180e14bc007e08036bb000db08072080c96b0064bc800c0d61dc00b6a76158004802189800c60dcad4000a0800dd3047d7880080835d3500075880220a68dbd00000c804e080011508001bb00e2390006711144003c080059f0041348018080028d0b7a8c801e083c7a50000a8801208072b3002a6c803e082cf45000058809c09b120028609fb1c030ca8ca2c01acada8fc00be0ea8b8001a08015cd046bac808402885c000cc185bc001008019ed1ac694800c032c1c002a08016f707c3c880260800c5b0026848096080263b0014f080a00800455094a70800208056e7000524803408011a70c7c14811408014b1008a84804e080130701db20806e5a039400246265b40012,
  0x8049df000858806c0f0c30003e083030d0003c480422ffc500016080007f04833c803204100000468d921c000c04e9840032039fe8004eadf71400ca98f68802240800029511580806416ee28000c0679e00002080109d37183c802e04f740002a080236b01886480020851a39000238801802d298004255f724002e8f9b9800080b71a800660801d4b02b084800c080442900e8f4801c08170d500198c803008065c50096e481ce0e5a10000c594a68006c080085f4b384081d6081009700067c83105c9d84006008000bf07bda4806e0ad368004e1e58c4009a0696d801ce0826d890003cc80260800a3d008720800c08052450180e880880800185080018d012a990030084a4cb000048801aad5504003008002570155148012d48be000760802683026c34800642064800440957fdf00002080240fa0d800180809c5f0001888064,
  0x80428501d2988006081b2a50000848096080049d1e900080a20800b5d7fd3ac80627577a801800803b530047a882320802eeb000cb4804e025f3801c83c6fa800cc0800655727830806e080221b01763c803a08000c501d880817a0803b8100207c814c08002594c4d34801e0808df7001b08801e1987b40084c36df4006c0804681038cfc800c0cbf6c000cc0df34004c44b70400540814ed50001748006a4cd6000180805f47018a50804215e0dc008a03f34800505245480090080c9bf002e288258d7bcd801560802b3d00624480b808001d36b79e48174b02b24002c08001fd042e448136186c60016e1950b4000804ea9400220820699000450805c04944800120805dc70004f4808a08046e500190080ac021378000c032b50002602068c002e0805cf90161888072019854003e083be0d0000f8803a44439c01c208022850053d08294,
  0x4aa560005a0800265358a2c8048080e1f70032cc802818747c000634bd80003cd94148005c0802a830a0190802808001c917bb008090080fa7b0001208506080055108906c802808017cb002a6c8008080112719cb1c802a08224b90000a08184080115f00d338829a08e014000801f8ac0030080043f00850c80160e791800480806cf50003d88042083680b0000b4802008171b900164c80060810f6100506880280296b80006080551b034614802c08030790084ec807e3ec9a8004c0802b3f049b60803c48eb0801b80802b8d055d9880280872cb900007882c60800fd900b84c800c08002cf01167480602157c404920840d8d00026081aa5bd944002408d6c7f000014800a0800d5511eb3080020800aa907864c801c0802acd08226c80480803d33000a74800c0aba29900000c800805dfec00240d7714000a08001cf014d6080020835c030000dc80160bfaf00006d2eb5c001808154b5000114801e,
  0x60b4f4009603aed0005a01edac00222c7a380072080035b0445a4802c080024100c52480c408014cb00678c805c033c34003a0800923002ce8804a0806703000dcc803a0632400002081d3650000ac80580802a2f00729c8030036e1c001e0b36d00018030e40004266512400380801ef701691c80060d0340004e0802285001214802408012af02a42480062ac3d0001c36e0b8003e08049e50005b481740801ca31058b484f2080061114a610837e094f66b00001c8028080109d0699cc805a080882100f510804208000890b0c1c800c08004491db8fc800c0800c2f21cc2480063bb2f000020805f650003ac803a08011c500aea8808c080364d037d80800aac6ecc000e080127d00b89080161d3c1c001e080035f056f58800608002a500a79480180804b6d00564c8012080b0e100358880380297b800400802b270006a8804e032fdc00182a94d40042cb5ea80014,
  0x8002591f1c94805608005db07077880720801f0d0472548054080a5e90005bc802808001a3011f4c803208060530014688016080033d00b154803213c3480024a9e4300004051ca80024259860005a08006a300378c8192080018535ce6882820d4e14002c18805c001801b2a4001e0800061080022d05ff8100a6080b6390003e48036bb5b580002034b7c003c0814e9d000a54801201b868002a120574004007626c04b602a108005a080004f0760bc80860800577012178802a0ffeec005a080260f009ce080166bfbec00061000029d4d6a8801e02109c00360800167080020b03aa4100020801ab102280480120599a800241c31900006080010701a6fc80a80537bc0006042128003c0800ec3003a3080060801b4f0066ac8036065ff8001e152abc00be08000e308001fd051b410020080e84f000280805408515ab0000f8801e43fb8c00546d2c4c000c,
  0x80092b002094805a080082929acc0802c080230b0152d8801c080032b01afd0807a05fb84001e0800e1d00628080300b402000b21d937c00620800b110018b880220800cc700ec64803014c36400320801357000b908018255dc000785714b0009c1e2a5802c808a00c900001881a0999908002a08070ab0009c4801630f078012c05c010029c01db28003c0800c9d1223c0803622345c000a08001858cf340801473ffa800a60808a6d013434810401b81400580540b4001a081002b0000e080040800f530b9ce880960801087001d34801e08009f50260d0801a0f8a4c000a0801051002a18800e22fdcc0016080028166d320803e0809221000e6c801e08023bf0008d88136080e92d00429c80620800a63003598818402af90005c08058550030988118080047f00f7f884860861205000054816e08023c9003960800808246970000d0800608025e1003c7480180887e9900010c8010,
  0xbfcdc016e08029750222a8802c0833ebd000560800a0c6edc000c0b205c001e08004070629588072066aec000e080c3b5003448801e0800c6d28bb74804208013ff00cc58801e22844c01e6ba8e7001c605ca54011608001cd00daf880d008190fd00124881380800511c4abc880c80674d801e6352c64000a08002815b1868819408033fd000c70801208004250ecd4c801c029c640014154714002e3c945000300812ac1001350801e08224ef00006c802608001df8403c8801e083edb3000064801c025ca40002080383500f910803a080138701f974805a11c568001e08318a9000054807a08018d717a9f8801ebb3ce401601588d400560802f510046908052081bbef0001a480fe0800c77007cd084ea0808be100318c801a080bacb004d68800c12acf0005408000ef013fa880642b2f60002408002950b8218804408027e30010708010ca3a700006037c440078,
  0x80322900620c8016082af6b0001b0800270e674000a0800853006768802408000e5674490802a08a313b0000248042080059302c568807e24719400540603e40006643338001208c564b00008480060803cbf019a58802c11600000300800ab50024e0801c08007e1a20e88805c08020650045b0803408021d7013f9880980347a80022080006708001392d177d00b4026ae40036507900003c080033b0998e8802a0b37840006133b4800500801615005d9880525c32a4008c08003ad16407480480803d9705e9e480ea080dd69000c98801e059f6c0054080064d003e14806a080092f37fad080680800443007f60804c0884b7b000048811a080136700245480900a5888f00000c80540bc90403d40800ce302239c801813d6a400fa02dd80015e08468c00be080039700d7b8804e08a0fc00446f831400c01ef8fc0004060b4c00320800fa70b8d388042080100f0010f480d0,
  0x9e4fed00000c800c08000ad46f1948014030d9400760d56c0006008001195e020080480800ae501ae50804408193e70003b880044696e000d80805dc7002eb080560846cdb000044801e06db08001e0801025215a04801e223f700028080045d5ef080801a080199902cac4801208000e51908888010023b0800e620565406040800f2500588c80ba080014b4e4440808c085b64f0001b880160800a8103135c8048b6766c00e60801d5301c5a08010080d033001e00800e0860a1b000034805812a1340014028c9c001027627c007a1838780066080cd93002474817a080550d004268801608002091a733c8006ac7400001e61a514000608002b3055c9880085961f8005a3f91e400460209e80104020960006c1e30e801840804be3001080804a080245f0335fc808a080113902541880fc080081527c9e081b03a0580018c12158803488261a8001e,
  0x8011f50049b0806008001f300e5b0802c080448f001648803c0800a31013d00803608059b100629c800a0801127014580807411cf180118080031d086c28800604563c0012080013302197880600802755009c488062080229d00868c80be08d5689000018855867c4880282602844003803bc4400060800b6f03a2988006072f74005a08761230000288036080c6f100743c8028080037100ba0c8056081c71b0000a0804e05b6fc001088017c00080800833daf89c800a0369000002080033b0054d4809608776db000070800a080144d2d350480545924ac003267b2f000160390e4001208017e1238fe0804208000830800151065de5001a088f933000028804e915344004217628800300c1178004e0803b5f00c56c8096b85e200726b6678c001608048a1005c88809e05d034005e072ed00018080032b005ac080180801a110032d08066080b8b7001674802c08145490005bc8040,
  0x93738700003080140484d8002409c80000460e1aec0056846998008abb7cfc01c2080122b0532908624081ba4b00009880100802875001338800c08059890027f0801224203400020a6e38002e0800c07001e9c802a080003d06b2388062832604002a0f5b4001da0c5b0a700000480180807d4500502c803c080065524fcc480a00392640002080004304be60801c080065302b2188060080cc43000b588012080051501de14801e8dbbf8000c08039b30003f080e008004630065f080522918dc004e0800bb7019710800c3bbcf8000c619f800050082ea0001c677a7800bc025a5000340805bfd0044e88186080299b0005dc81b0080efc3001254842e08000492ac800801c080605f0014288036caefb4001a047018008e08001bb145a4c803846223c0048872fbc003c02b214012c17f23c001e08000d3080024103020100120875fc00a6,
  0x802be706b698809008415801300803c4f02434880aa0801709043b8c800408001eb6c2754804e1fc200002c0801ddb0394e88078080269b00402880f60ca3dc028801e3a40372089da6b0000288016224c0400240800fe900162c80182077ec008c16bd6c01b008010bb00b6fc8010a1598c002a080026508003f1018a0900240800b9b0291008018021d5000200824cd70006d0802208008a50630b4801a0898d83000038801c0800cf182a520801a0802f0502f68c806408022db0208bc807e25a11800260801993002a7c801008003010101c4809c021dbc00c81cc0e4014ad1a0e000824f1b740074080b0cb0004c4835e08000672c9f58800c023760003c905838004485436001506ccec00046080005908006ad02a63d002a080049d01e5a0800e080004704322c802e1abe18001e080006b080092502529d002a01e858003e021254001062eb0c005a08025f90d1448800c,
  0x8031ff00334481c208003350086f882a60800949002b0c8004019944000e08155d70020188022080da7100045c802a0800551008cd0802407e01801102fd6e8006c080109d1bc650803c08036af00a348805222bf24000c09d9440054080b0b1002604800e906c28000632932c00061947a0002230204c002a080332b0006188002081054300014c80be08016af0013f880060890e530000cc80600a5f6af00000c802c0800a630385ac805e08000831474388060080e279007368804808000ad0416b8806c01e480005c04a218031823b648019002f68800a808013931b8208803c0469b000081cad20002408032cb003c688064080c5950028b0800e0802f81002824800a0e7f60005002b94001542714b8018c080156b002a0082480842c5f000170800408018f500bef880840800bcb001b60800803c5900006052f5400160816811000348800c36fc000044,
  0x805b4b001ae0800440ac88000602178c001808020ed03657c804a080249b0f8008804c0802fdb002e5084100802429021910803a08047c3027abc802a03034800080d70d8001e52738400a6080351d0014d08054ae42d80006097dda300002480020807d59000c58804e0bf2040004175adc00080800649008f5c80220800067050700805633499c004ebe2868001e16a804000cc39bb400d2080005908000fbd30f4101c008000a709a8c082ea08009fd03676c80a089945401a00800ce302f7ec8016bc9c4000600806caf01dd00809c08003fd7875d8806278a79c0064080142f00ef94800202f06800b8723a6800500832b1b000098808220186400860801d390008188042080574d014374801e035698000c088cc0005408005570bf8588004608bb0000c089a5cb0000788020080214f00f32880285605c8000c0810ca3004ef080300840def0001b0837a,
  0x6d708003a2d057c00261fd12800580a29d8006e082a947000b8480c008009350018c4807201bbd800b2080392303b12480967c432801e09a897800260da80400eac8b088006a080024b4f36d48002080832d00ce50800608002ab90bccc800601adc80010080062f0788e8803e085719900002c809414fba400c608012bf07f848807a171074028e11f0d8018c6b9c2001d41a9cd800ba213c94000408004190038ac805a5bc2d800980802fd1021f98801c0407a0003c0803f5f00da5880143889000022071c7c00260815997000910807c0fbe68005608016e500562c806408005a700506481b80c2a4c004e63c578003408000a70a1a908018080040900d1a080300804d6b027900802a080101f1373948012080195100181880a2080ee7b0002dc83ba0a6fb0001408069010016e8800c922430000c36f398006c,
  0x832ecf0000fc8062080014b0393e8800a0cfad4001e160d58002a06a9a4001208062210277b080325916ec004808002dd080031d015fd501c66932d002f00800a570eb910801c038a48000c0fa50001161867840082080017b08dd50802a080030510179c81c4143f2401ea0845577000060806c180000d6aa748c07a080337302277480481ca7d4001e02ec58001208065210003bc800a080018502b3b08002063d24003608022e50588a0803601f4240064080016108003b900f51d0044031f2400168ca4c800841b3c90009c0800e9b45ca6881b2039244020204deb0000218309400c63bf8c0006408001cf080024b007de9000e0816ecd0022fc801c080052f0676ec80c20606a0007620fdcc001a08059d1001600803408007e12e21388140c36518030a080026924a59c8042080077304ba808012080214101410c804e0805213001a408012080c6dd000714801a,
  0x65e7a800a8081c03d0002188052100001329f874800e3d57d8004c08026d500843080080805029003e208010765780000e2f2a0c00e20800923011fa0805a01a1fc00240800409004ac482840800049080024107e155010c080024b01ed148012023be0025a0801e490016b4806a71fdd8001a0edde400420768e0001c08032990004f880060f50ac0032140c98026808001395ff4d881342654c000840800e5d0013d8801c0800293006000801408700cd0000b88022080058112e96480440835f8d00071c802a080159b014468806c082b5130000a080dcc192d8020072d1380084080a0f1003c20802e3b676c001239d7a0001e32045400200802ff900ae4c80e85449d4016a080136903e980831c0800e6b002b9881e20800d3d091a6c800c1bbeb4001804628c00060c6850003a4571c400321c1168001e5eae7c003a08001c9080028700c9190036,
  0x34fb84000208013672a71688066080035f0044a48024080030548808c801608000ef024258805008000e56a9478803008011ef08766880460b8614000e1deb70002e08dbf6d00003c805009e1cdb0000148022080004305847080f608000a70aad84810e080a24d000618838603d154004801d564002837c77c002c08005a70151fc847a053a1000823744cc001852aa0c001a1d3cf80010080070931639880660a0f5c007aa9b428001808001eb1012a88048080031308003b901b2390012080059f07cc3c800c080a72900cfbc80789c214c000a08011d101d80880900a7f280072080a6ab00354c805a20ff10000c080006508000fb0250f9003c06702000320801ca301b72480040800161011f04801a08005933c1cc0807c01e3a8003c0c6d5001165388bc0124080007109d074806208007cd00bcc8842c0323c00028080062b02a7b0802a082467f00009c803c0208740026,
  0x80203301449080920332a40042b94d28005a081f72d00061c8006470c980022d20f24005422b06c000214bc4800fc0800623015580808e1e44f400620800dbd27eba0806a0812805000ad4817688796001d808006a3038b508348080266900de6080240803119035ef8800208057c5023d7c80160816d2f000798800e08001bb00e93c8016b221e0001e11cd6c000e080002b245168805a05456c005a0808d5f00332080720804a7d000dcc801602625001da72911400380800b8d02c61480300800acf0223848022082deff0003a8800202d124004c080064902fcc4800c0800b1b4c0c8c8062439c700078084159700032082e80a42f00402036c0400720ccc58004c080135d002fd0800e1e922400d6080169f093b28808408002f50486c080121ac1b4004208043bd001a88807e0800d554a676c808a08b4d5500001880b457e8e0009c080567500cb588006,
  0x28c69803f0090cf51000048800e81dde4005808005e7005b2c804e08071630060c080361c74cc001a04cba0000c08b0863000028802810a1a80032080060719ebb4808a6350c0001808003cb39a510805a080748900030480fa080006508001f309f469436e0802b3f000f6480360ca5a0001c08046f901e0d8800204352c002404b884003c25759c009a080d4b10012f0846e080120d275ae48002ba9b90000c21c44800100802e190ac1b8800e2c59dc003a0730c8000e2b8c4400180bf6b400720802605007cb8805808003a100cdc88044080042d931ea080040802d650006488042081cf910000fc80660806fd7017ef88168028cf8014c8da06000162055b4002c0801d3f1af9ec80de08034450226a0801e0804a5d0005b4805e0800dff1853b880080e56b8030a08020a104824c821008007ed004dc4800e080c221000428801020a7c8008c108b300040,
  0x8011f5014650803408002770122e8801a205724001c03561c003c070b3c008412ac14000e080146f0097c0803a080020b37af1c800608005b312c0c08018080136d1249b08042085365d0002dc80560c1e20001c0800d2b0016c8815c080041900807083360800089028f7480240822b470000fc805a0801e6d0067c880382e2788003608160b10000ec805e123c900026080156500be64804e080305b003998809c136f70006a080d0850060cc800e080026900b8a0803c08006df7aea3880420809bb1005fb4820808130d900021c802c0803be30003ec80c6053bd00142168edc00540800cf1014c04805c41f80c0046444a8000500800a992e586080165a861c006e0805c29000958806008a2257000038801e091c3a700002c8036019bb0015a0800119019374820a080007f041d4880e011e468007c0806f2f00033080a208033c1006144801274080800203950a8001e0800ab5b3860c8082,
  0x38dfc4001e08003ad3c638880580808ddf0084d88020035a980036080f8590047bc801e0801c1300937080222d807c00500801105014a1c80e808665e10000b480aa13472804a8081f90d000f18815e169034006012ac4c0070084ddc700012c805c0c6b59b00000480a023e3a4003c08012b5323784800202cca80040112158001a02b18c00220906300020080254b107e3080a259a724003a080954b00ead880020c66f6700000480942e3efc00d208000e904a448804e08003f10691448006080591b001080801209b5e6f00000c809e03d72000160b934c004805dd8c0050bf5334004c08002f5005dfc805008000fb4f7edc80b802043c021808000a701f6e482620836ee1000348800c0800d87008a30807417a35800340804bf70012c0800824c8b000361911ac00780801c4f18859c804c023694001408013c3015e0c814a01c90002e8,
  0x802b8d00a6f0802e3b169c001a081acad00086081780802063003750820013ad5001b4023598027601e4bc003608002a10189308002080004f080013d162d35003c5d035c004e323998001e04ebb400a20801d63028958801808b58f500009880280c775800de080023b08007ed006edd001e08013c307d820800c8aa6f801984161a8002a0800eb1013f44801208009a30212a080501007c00022080df010003cc8014080528102dd4c803c4a1f2c004676a370000e080010f08001bb00fc750070080871700b52c806e109b68027a443364031a080008b0713b0837008041930288f0802c0800fef0685b8804c08029e9000c00801408001d3080024b01c1c90016081461500030c80500800b930041b4807867bc2c00220802ce1000fd8801e033bac00360801837001350802c0800ceb009508804e30cc94003c03019c0028080442900396c80360802ac5000648805408029a7002d60803605a9840008,
  0x82e9a90008ec80240807735001b94800c080d9a5003f4c807608005cf01a310804a25066c005e76956002d25e5b14005ad856f800a208048e500034c8012709ae000ac08000592428c88030c5ee78003e027ee400a608038350310e082181a20d0008a2f4064006c0800cb90d4d1480120b3ae00010c4020000f60802bf30bc30480900800985322644815c03b544001e0802821015c0080480802a8904aa90802c0f5a680028109068000c1a8bf0002c080762d0042588010a01bf8003289ddac01fe0800b1513229880e808011ef05878881be9833e400ac5dcb7c02c60800043048058804046a0e8000604059c002c037d44001008022090007bc800201b56000240802c1700aa088004576870004808000d308000fb074c41002c061b880118080dcb500193880540803aa5002d9080320802c570031548012029d38000c,
  0x1e52bc00a21b5a6000d204884c002a0ad23800060812c470022ec802a0a4ef8001e21822c001208052b1036fd8805408003fb1a3b80806c08019fd028908801ed1b644001e0802d89000ed080080800493066b20802814b3b000181a1f60001a08e184002a2a7b3800c40801ba70032d0800c6c00480036022a34006c085bab90001d48024080039700b934800c901f8c001e080008908001b11f411900080801dc5000dd88024080020b1825c0801c080253d01ef18803e08021c7003a94812a0d4c280074807890028c03937800d208006d90060cc80300801ea100798c804a0807f4b001a2080880813bbf003210802a02e20c01f8070c2c0180087bc4005608922c70000e0801c10a26801929ea66c004a2d9b90000c01fbf80012083815f0004dc801e241fe80042471ee40004080377f046dc4800cac18a4002c,
  0x800049080018d0875a1023c84eb78003c0b58d000a808088850003208012080416500b03c8036081037f000e908048080029508003a100afc10082044724001464145c00dc0800049080025f25dd6d015808006cd00448c81540800e9b27ae9c802403d71c0006082c9630000f0805c07838800282dfee8003c080095f1d75708042054cb4000e08002ef020e1080240800b2d002c7880040812e3900054080ce080866300aafc804608000df010ae881ee08004e189df34800c1ea1e401020800a5742b060800608061790014fc801e0800dbd0021388028080723b0182e88002c125140040c9ab24004a0803fad001970809a08003f10130bc80502cf03c00280804f2500d0a480e608000e304840082e20aff3c005208009eb010b78803e080006508000b508a1cd0004179e5c00020ce270000a08bfec00aa0814f1500011882e8080738d0008d880360800ae5cb64bc808e080013304fa10800e080348b03259c804e0809883000338803a,
  0x85def8009e44aa7c00101e066c00600806fbf00c804807e0800f4d040ec081105fe760004e0802629000e9c801c08006ad023874804a080002b05daa8801008355b700046880fe8f180c00ded7896001500800d855300c080400813d93000240800e0800dab004f34805e0803701017da880da08003ad1507fc833c0802a1d01402c802819d3640038080016f148874801c07827c002a16b270004208006f70ba054803c080008b29a66c803006288c00b4657474002a06079800780802dc5002b98800c08004931dc97081020800a8b03ecc480028f139800160800223006ccc8062c41b2800161d7aec001a4c42a800220a82a1b00000c8056023758017208001fd02ec5c822a6b2d50009c08013bb0047188018843da8000a08042f100045c805a080a0bd004020801e08157c00060809d9f00421880083818480066c99244001c08043a500048c8192,
  0x80afa30001f880364794b4002a081bda30002e8826672ff9403344e075c0024091b24001a0800ad91b956880220800923045c0c803c9f06e4008a025e78025872f8e800c0c62aa800ba08003b3103a4c802a1ea65000488c04c0008089adc000240800503005f98802ac5e70c00040b3d8400080801c450aeb5480300816b17000104800c080002f08005cf08e425008a080035906a1808028179fd0004a09b54c0078080abfd007d44804e06fe9000d0080033b07bed080f206aa44009646fe2001ce0805e39027ae480d208009f53d7ae08028136a7000129aba2c0038159ed4001e0801367016700800408000b30288a8803c0800a75082980800221aa9c001209db1ad0000088052080082311f4248284080d709000be481ba116a480134208e7000160818ed70000b480140761ec0016080386f061e3080a80800cc706bd008054,
  0x81497d000ec48080080a72300205480460800199042fd8814c08002830b491085a4080023b010b1880186ce2f8003e08005031036dc8046080228700f870808a178b54004823274c0026818860001008011c5007e008092082fb0d0003ac804e080061f0055c080180e54500010037e90000c08000ef0b812880862959ac00460818c6b0000c08014125678001c01c86000380800277070010801608001512afe7c80260801b5901fd788042084cd930000bc803c0800de50012ec81d20809751000258837ac55e7c00ae08016f70067d883d2380d2c007e080759100023880405c22d800505a00580084041e4000064aeffc000a8ca1e0001e0804f87001e3c800c08009ad4079ac801e080541901a9108012080a74d005c94802a037728001408006f1022c3080300800d3f0142d0800a0800b15112b3c80183b571c00560801eef0966e080660e7664000a18bc40009c,
  0xaf8f480018052de800300800dbd2e3f0880c6a1d5c4007a08068390160d880760800bb70052bc80a22a93a8000202ea8407a40804d9b00051480721d4e78003a0bab04001a0467e0000a080098901b894807a13c1a800220800bfb0ca80c803608072cd000228803c08073c10003f0800c7a5d28001408000ef080074b017cf100520801505008514800808012310038a4803a080e61d00082880860ab3a400060803cf7003a1080040d72c800a80805c89000ac8800cb28a80001e081c8c50001ec8024172fd40024459fe400ae0800f6700a548805a7cbdbc004a2fefd000a608022e501a934803e08154b50000c8806406018000300801e1701fce080540872d7f000048800208770b70000448030080da1d008114802e94f248009608028c1009ef480aa5b39180036081753d0008748046080055727e940807808008291b35d0801a0b7ff01000004801e37ec200016,
  0x21c38c00820934c80012bd6b64006c095de4003c08066eb00c06c803c080006b03dd4c801e080064d016e90805402c68801fa080006d08001df3222c501cc0800d3d08613c80447b50cc00420800bcb010490805a1980f400d608004e100ad108114048b2801408569a800b808000a711b6f8811c0249e00058bef5f000181484400042080460300abcc800c08004fd00e16c80740802db5054dc480220800e1d00dc98809c08005950057c0806e0b38c400040800815005ed48002023d080024081b5002aa1a823c001a0dfbc8019e0808587010ab4842a080a6b5001998801a080018507598c803a0225f0003e08008e943f0848030ca6e040006088c78b0001288010373488005a08001c9008694803608005e74b1de880060a197c000e08023a701d800801608087a10005dc802c0806c8f003614803c13325c0024037744005a2cde180028,
  0x67a50025e020e2400821047900018080028d2ab880803608132ad0000cc808008003e502407c804e082332d0002688036080c8db000fc480460815adf001380803008002336d14608002408ff4006a08017b31b3a0882de2947340190c367a4000c080227300705c80542c6994003c08108df001224800e02919800b408149c5000a1080284e432000060800bf5056db4805008001850c1e34804848e66c005479388c00dc0800b8d01bcfc81940218e401d8080334100387c80320804b25000e388004199080001a0957b6b00001480160341a00062080008b056324800408e804b000054801e0278e800b4917f700012037c5c004808011f500ceac8026776bd000944d08c8002a08006b908d7ec809e0b9528041e019b84006e088b7a700002080544e7238001608001b100db248014080d711001b94801208023e30073c0800c4faa880036,
  0x800407b6253c8014080071300281c800c0565f400123eb2d0006008034a50030b0800408005cf010d28805a01c974000e102b78003002f738001e634c3c0004080011b00d6a4803221a370011e08005fb0065f48002168d30008e08001f301e93c800e020fd800341a6a3000aa0831bc00be08015430085208188028c1000780800287079ca0808808013ed005c70803c08008db91fcc8800e20384c007e188000009a08105f50023c480a80808951002f9484aa216c780026080097103ce6c802a080153d000ff88058aaf0e800500284a8000606db1c00281ddb7c00540800d012deeec801a4f750000360803f4101d94480301c582c0030080154905d83c8004080ee630005c4801a0803d37000d58805208046330003848002080092500dc10800cc4c628001c0d2360003023ba4000f82660f000420800a3d001ed480ae,
  0x86ab400501b400c005a809068003603049c00340801ab101c9bc803c0800fa1490aac80540806df701fc14804405e46c000c08007db004d54800a080114701e72080080801a230ad0308030080494500d390826a08053ab0075648162025ec80250080010f076248807855ff38001acd74a40156060e68006a0a78bc002a080011b03b880806e081280b0001cc807608037a3016de8826c08001850328608052770cf400261cf030000a07ddcc002a0325c8001408b9b490000a08058080bb4300051080240477d8001a08007730024f480ca080a81d0004e0801408043800ee0803ec5000bf480326cd88800368a10b4004608009fd00e64080240803217000618802c233ae000c404666804bc0d266003c068a96000a8bf9190002086c030006c0803aa50184488064030ed000200cf1d0000c0c60b80022,
  0xa77f2800280801b9102c5088038107548008a03b62c0018081cb3b0002ec8046080c509000af880200800059080050b03abc9003a080ce8f00041480aa080038b0b3de0800a0800779032a6c8030083140300012c815c064b6c001a08005d1015140803008011052a18a0801e3bdd0400160800f5323ffb88012080033b00c78c801e0803d1f0005888012080069d0b393480f210000596ec3b080280800923106740819a13dcb4003402f1540092080595d00a000816002e5c0000608014d516374c84bc080028379ce6c80140817deb000244803c08005db02fe54804e0809929001580801814cc30003c05dbc800301e6068003c08031a9027100801c0801d5d000a08800e41a574001207c85800300bd0e8002a0997dc010e019e38003408a6900002b8631c0022082ee710003188024080772d0057c08050082cb4f0000e0801203a01c0010033ad4001408009e30812bc804c,
  0x17de0c001014e6ec00920f2fb0000608023d500616c803a080003d080006108a511003201c93c00100804b0700039c803c0800a6300179480f6080cf8900142881f80800f07000fa88204080085320d0f083b4080048b007e7880381644b800421b234400d00833aff0002f4810e0801feb007db8800e0807361011c8c803a08039a70007088008081f1390018b8802a064a8c000401b4ec006e1e58a00036bdb264001e57cbd8002410c3f000060652fc001608c345d0000188074810b300022081a7fd0001ec800802ce0c000408143c300011480140802a55026d4c801e08013490d59b0804cc0edd8002c114b60000a02c7e400620796e8002a0b97c400cc0f596c00249e5f1c0366097028016c3ed15000860e1acc001e058498003a074e140054086ff6700006c80b001aa2c02b00833ac010a,
  0x81683b00107880be08006c5002b44800c08001a300d7ac80260802ce1037cb8804c085a98b0000308038022a20000a0800a85003b0480600291e4003008029470047ac805a130f08004a08018eb00094480e412f3a4028c06216c024208009eb010900820201ed2c00060827a270000f0804a0de5d4003008093b30077a4805208609f70000a880260877a49000074801c0801369023d84806608edb8015c0800815289bf0800c08245830004c8804804cd58001e08000ada8cdbc8026022fa0004808004bd009130803c617ea8004608005b300516c802608041ab00074080061261f4000a080016108001c1021f610072081ad17001d7c81680199bc01700b629c001c049e0c0020080609d01c5ac8054299f9c00540f3e8c0222027c80022e334afc017a08afc4b000050800a0808621008b74800e080013705080080064276c40016080174100892880a8082ae050009d88002,
  0x8002231dc25c805a08022e5052f8080125a563400b01eafcc00221d1408002a08018d100092480320802e39005f0081841646b801ee080045db34fbc802e0803d1b00054080d208042610094a48050080b3f900ab5c802a15fb080018085b5df000058804608015cd0017c480120800293032da8812008048b9000438800808003df01a8a8803c08005cf9c9b80802e0801c73000abc8026080cef5007538801c1e6ea000d4049f58001624ac44005608001d31270a080220800da3001764808a612f78008a080031d02f97c80620803f650003d086d626ebe400020805ba3000dc080700800edb06ba60803e0e1efc0012080040707c9408076080005909888c8032080065b0066d0803a0800337061be48018080018d02ae94801a59a89800a23ab57400521966b00032333cdc0012082beeb000118813814b138000a194454001e4980d800080804fa9005a28800a080062f0129e4803e,
  0x7c348001e9c316c004608003a1048ed0801a0ee15c004602dab000900bb230000c0806871012e888062083a7400580800eed05e9d48002402800008a1e71d400160800cb301f14080303562e00086080010101f174814e03ae4802d208000e3217654800c0806241000a7c800a0829bc9000b888012190e9c004a0803e870297d0801801c40000e80809d55009150812c76ca28019206027c005ad5b400001e099512d000024803208003cb00e620802a08008ef094244804cb3327401080800095159e0480860803a130045f8805a1c52540006063c58003c04a8a0016e082f9e900017c8028080028143d604800c0d0a1c00800800b1b04b4c4800c36982401c2053e4001ec1710c801080800f590029c8801008001df318d38801e08dffc0038080080f74b6ac80ee08002b347be3082a20c361400167760400006,
  0x8051cb00033480c6080c499000c20806408126d7001188803c08006790082e08174080227300214880b634151c006c1261dc00480227fc002e08007c9007398800c0824c3b0000f080360800185030bdc810a7ea450016002379000e626d59c02da08001cd05517080f0071c7000202a23f00024080bd7100237880546f0f20000608001d3080024100800d003a029160004a32fdbc019625dca0026c1c08f8001e07c784001801d79400160eacf0000e08002e71a7bbc8070056e14005a080224b000b40803e08000a3018094807694dbf800140388100058080017f3c540080500845601000260816e028754004c080062302457c805008003010cf01c8052080066500b0e8823c08011e7009bb08004080109330cdf8802a08019a3029d24805c0810217001864801e0e6620002401b818032208008bf00954c82dc84c444001e3798600014,
  0x32c88002a0800c77602514801a9cfef0005401e2c80006080038fbb28bc80a8237964005422cd8400300811a4d001b1c801208000e3080016700ffe1000c08002ab00543880ac09b850006c7b0f4800aa6f0284000c080562f02404c803408150e30003e4800e01d488011a23fcbc00d0045a8c010a0805c7700080080969a9d24003610f67800460802ecd000624810405c02c007008026c300f1a480f208029030040d080d008000b32e9410806e0630c40016080011b017ce880200801433277318803c043e50000aa59294004acf570802761769a4025212345801ea1977fc00088c215c0058080247d000bac80380802f51001d0c807e2b0e080034080917b0003f08006414b4c00065bada8002c080028d19a360800608026ad00520c806c08465590003bc80163f0d5000420800943003e1c803023640c0020,
  0x8009eb08009480e0081ca530002b4800c0811fa50005b4805e0819469000c60826c0800b93004fb8818a080035980be548068507be400640824d6d00075c808c0814225000a0c82580857ee70002ec817a021520000408010e7056fe8803608004a90031148002080033d4542c8800a3f12540084036fe4001e08000433dc290807e4206cc004803afd4002ad8b0100038080004f4f6240802208002dd0800853004d35001a08016af007e88803c1cc2b0001e10b46c003608d27ab000038815a028bb400682d19940124082c71f00024c827c08004c1882f0c805a04eed000680616a00042b5994c00040804c8d000e0485b8273b04000c12d4dc001244d4f8001808001bb0b17c880260807faf00035c804008000df05853c80260804ecd0067608084028cb80024045290004608193e70000b480d208001070a60e08002266fbc003c040ce400240811975003c748022,
  0x819cdb0003b080120800f53001f9c801c95a98401260805cc902a5e882d808004a3003ad8801e080089f0052b4801210a8d80046087c6c00080800dfd6a39cc81a805b35c000803fa34007008003d703a26c80300800709094aac80cc08039cd005544836232e2e00118080502900249080260395b400280800ab50071f48002025670001808000e90800493014021004e3b390c001e080446f006278801c43f71000020802ae30015c48010080715101b8f480c00842b650000b4805a0800b1b00aa28816a02a794035e0809d2d005bf88008213e3800060800cb901ea9c80100915fc00120800337b50f08802a16ad2400a40547e400400927b4002a0806bbd000318802408036230013b080e608005fb619f5482500826d6100008480a23f65a000080aac5000240a00a800062c5654006a1b1f98000808002952ca3b880a60809c4008a019e7800a2,
  0xf3018001408019810292f080ba08008cb166cc480183d348c00220800a8b0387d88254080061700314080fc0800175080041901fdd9005e08000f108001b101b48d00683cd65400404b1b840006080038f13bb10800e0800425c5a524803c2c3cfc008e020880008c078d58004c0af5f002060b0fbc00c413550400260963d5d000010801608007eb0030e4809052f194005417aa44008a080201d0d2618815808007bb2dec7880d61f641c003603f4e000020800eb900c3ac8082080d9430013f8800e08001bb01109c800c08033fd01078481da082e0ed0004d080300806c050003b0806c0800c5b0e4e08803a0800f400360d35480132107f4c001a08009ef00178080d61e78e4002c08027950054bc8070080ebd50005f4807e08006d33c6360815603083400140802b6900ecbc82e0808e8401f4080048100c11c805e558b28001e080027708003a1016d0500260800097059f608018,
  0x802629001a14801c89ed4c0002080df370002208024080386500168880283840480020b85038005e0f735c00a80800b1b00d92c800608008bf1ccfb0805a0816ceb001f7481bc0803b7101cb3c81c4082eda70000ec83e20804dc90006d8818808007c918bfc88004081e7e10012608038080023901aef0805408d70290000388046469cbc001a019a78003a06b3c4003e10c408002a0800c5f007354807808001e702099c802a0802135028cc0803c08014b70064488010bbb2280050019bb8000a05c274001276b3f0000e0e196400b20801c990011d0802c03302800460801bef1854248042181b18033608151c3001314806608006414126b0804e03941403ea1113c000140614380028071d4800a4633880003608013430057f480580800dab100a7c800e32e108001205e28c001e0804f7b000bd8800a07e8640080080770500033480ee,
  0x205c80030081b433000108803e058fb40046080006b0500d08078663240004e080510d00771c801206db00002c0801af3006c28827c08018df00307080b8080f7bb002f408012080051b004c14801a3252c8003c08ff4430000108082080575f0046bc801e08028df066db080600804ec100171080080807703010c6080d008000c52f814080da03cd6c005e0801445027a50806008e5f000fc0800f95001158824ebe542400dccefd24000808004d5004c84811408003df004e8c802e08005ab016ad08048082746d000120800604d0640002043030001c5ef39800240801d3901d49080a41b82e8002a0801327055c6c845a08028ed023ac080420801b4706b5bc800e0800d03076ba0801008010030052808050080004303f160806608098f500061c80a608000432ab088806e03fa1c032a0714e8002237a724003805428c003605529800c408003e5005a90800609ee2c0044,
  0x10272400280801343005b74806e084e23900011080041c82280002084b89b00007c802808001fd0800397017f95009e113af807180800773026838800e08014cb005aac800c081412f00301c80400801f9701218c80360800be116c0f880d43d7540000408007c3037e18804204dc34000e080d463000868803608039fb0048c48028080e4e90002c480de08032e90056a080680801835003470802208008f9003cfc809e08001c1048ad0800c5a567800120800821a496ec80340800c77001c8c807e0bf370006e35008c00160294780018107ad800b47bb7f000360804c6701470c8068080247f003f7c8064207e1c0042080da1d004c08800cca701000f27d040401985066e40162364058035a1a455c00c087ced401003f044400302a147c000c339c6c005008007131363fc8022084d2390001c8801808003b3786be8803208007eb07f5f480043f27b4002a,
  0x80e75300017c8096081b623000140801836aaf000100805c6f0035708026251f44008807398c000608000590800305192199000e064d3c00a6069d2000502bde0000f408001d33b42e8803604adfc0090080010f01152c815e019df001023e0cec000a08005a700f7088008161bb8005408000ad080011902a701003a0216240032cc30f8001c072930000608100070007148018080009d2bf68c802408001370800293016ac500904ed83c00f208000354a7298800a0801c2707245c803e080008b08000ef08aa89001c9b29e000fe0599e4033a0802303001d10807a16f6cc0010080016f00ec4c805c0e8f94007259848000be080148d003d14813a080060703233081800801169035fb08046080003b0800115098d9d0062084384d00014080cc111dd800582e0f0800080800053225d5880be0801d4b00201c802602ff60001008000f1080038f02dc01003c080aec50042a8803608068b10154748050,
  0x80002508001c9679a710024c41418000e072a34008a08457eb000238804e0810769000ba4802a08017bf0026a8801c02dff000bc1adff800cc080652f00806085ac05568801d4a0cde0000c15b0680028080230903a2a880320fc4e40054080023306712c8022345a38005cc4ae1000220c1e24001e109e30004208bbe3d000054804208044d70138a8804813f938000c0800bb90014408030081acdd00102080080801b31003c50809a33e4e4000e050f80004c080157f002118800e66afdc0048080b98d0031248046080153709b19081020720fc0038080254b0006bc801008006496b063480148b6bf4000c1369f400d28b563801865f33ec003416c584019e034ba800846cb8800248199c3002ec08109e70000d880080807b4f004358803c08002ef02963080043f7428003c08055fd00e250807208006530217bc8020,
  0x93ec84008408300bf0002b4804c0800a7fc9339c80140800a49265b34802e080159725e948802608076db00d22c80481ccff4005814c034032608001c108002cf0080b1000408000251c39f8806c0840d6b0004b080c6062e1400980d0b74002a085b94f000040801c0e1e88009e080281f002eb4824a5db38801d60800d8d027bfc80120b900800660a1674001c08063c100078c801e488e080024081e8ad0001208078031110000208013bb00139c80540800b2d00160480ae03fda800ca080276d00f9248140080179f02ca7482da080021d2ac06081d620f13400940803c53058e2480060800a494c974080b008520f10000a080120803ba500965c801015150c004a08001a5018e08803c036050005a493bac01540808b93006a5c80de0c5e68001e377cc4000c080004308000472d8fdd001a0802fcf00535080b80806be10111008038089089300007080100807e7d013d1080ce0800dcd00f26c8022,
  0x80546d0019f082748785f800fe41da7c0078080092ba872dc80161ba9b0002c080059f025d0880186151b8001c08091bd007e90809879258000960802b6d002f54800aa91940008c08031910006288094080003d647d00802008026270507408034080cbb30001f88012202fa400264558a800040800059080029304d1610008032bd0008208078e500033c8008080187d005ec4800a33c5e8010e3a884c03720800427195e58800823985800ae080022dc615ac802e040ce000149ef0480082bf7ffc001e0801835004308808a0800823084da4802a0804283001b30800294a8e400240802ec3000b148060072554006a080005909e61080842d8d480026159ba4000c1c075c004c10ee040038080fb1700070480280c0dd403a807e39c00aa08040f900b068803c0802a5f00c350801608009f50ef97c803808003350245fc807208a8ae70000d08012,
  0x80db4300641080160801ee302dccc800608071cb0034f880c0084e7bd0001f880f8080109d00c05883a608001eb01bdbc801a08002dd1592088124085bd59000180807408009ad02a278800c24748001240d8528000208003f504a65c819e08048f70028b881da0837cab000094801c0801b4f049e6c803c080044fc78c24801e47524800540865dd700003080362a2124000e08002d70dc3d8801c0800083030cf080020800c31001b3480580800071080007f0e0b8d000c2fcf3401a601ef5800e4d488b001b6127c1c002a0801229003cd0811e08006bb00d16482d60800fd10e5ff880140c8fc0001008002e70079e08030127740001808000ef45bb508060080190002c081e335000428803408008dd00291080564a3864004e01de780052219b34002c0480c401960500a000c2019c840040080015b0ded44809810cf0c003c08002230278bc802208004bd05c19080ec080076100ae3880b4,
  0x2f7a40042080028341bc70805e0807e7300395480080518fc00a6123c7800720317ac001a0800b3f020900803c157528003c080e203000130800601aa3400c428db740036080980b000930806c080040700586880480822f9f0012788006080035903959480f80800b150015c48006080d27f0003e08030044540001e50bc7c006c1c29ec06603464b4003a080022d008c28802635ae8c00d620ac00003e9d81b40028080009d080010f090c8500960895cad00001880120804bb5002bec804e08000e501abf8803e08001c9080064d007ba50064108834000c085dc400260800a8b008d20801652f53c0006086358002608001670233e48016080f4af0000f080080800b2d026c20800608b08e100007c80101df0c400120800713d342b08042080202904116c80301c7964006236f358006c4740b000100934f95000030803c356a1800182d31f8002c,
  0x80072701f728817a0be53c00b402673c0116047fb000f6b904a4000a08072c7008370803c080060d002f88804a08023830010ac800608003ad04af08805808011a70074e880c8032468001e08001c101f4bc808a08009fd0035488168080039707b59882462c0504008e0803a63066450803c0f3b2800360800df3027ad4802c0827c2b000a0c800a896dc00008090aea3000050800a273e7c005c0815ffb00016c805209dec001d608001fd06de1c8012240cd0011e08009c7718a34806e0800cc74ca768807009b3e800120807ebb000504800c080017b00972c804a080c8570001d8802208017e9279ce48002113e60005208000bf080013d018b7d00020808fe100c3588006031c7c007050d41400f263bf3800c402ac60013e08002950064a483e0066314000c080026b13195c805208020ed007188800e50243c00b8099c6c009c080089b316e54802a0cdf50000e,
  0x80002f08001750d9c5d000e08000c10fd8808030528460002a0809a4b0060dc81d40807f4b008804816c0f435c001a08005db00a7a880ea30b5b4007e0800281005de88184086d9e10000c0816208004a90162cc81320801e3d063dc880a49071f00046080006708002810ed8ad00927e6c2000162019e4000e080c88f0002d88018080151100e48880420814ef7000a6c80ae08004fd011ba8805a0819e2f00175480480f86ec00120fa9a0000408023c5077b98804201bb940086184208007608000e308005a70210fd0018080064704b39c80325f62d800760804243000aec80e608054f70253d080f610665400ae08007cd02879880c66deb7400961ee0b001e0080017502297080c05496d00016095622100000c805a1082d000ea080becf002e74819e0800a399785a0801e0807840012080015b04380080680802ea302efd080300823fc50000d080a208c1f69000044802e086d30007808000651aff408084,
  0x1c7910006c080e0b70001c8801a141f4400180240340066083d2d70002f8800a08db1c00a40800e750037f48036080004f08002810a74a10064080015d507048802c3395c001ced97f5c00d01143e4021e0800aab4eb258806008026050006b881bc12f59002b60863b6b00005480e62689880046026814009802f1d4000c08006230bae448016080bf71002ce88026258214001c3d7a0c00360800c7701e0188042080161305ed9480182ad89c00120800ce5002370802608140d10000dc800a123db000262122fc002e084269d000138830c12717002880805413000720805ca2e4f8003a080d823002394804419981c0022029c28006008002f9004d58800802dd580040d1d678009e02a1fc00be0800305004ce080a22c1a2c00ec01db0c007e0333f8007608028ed000d14801204d9b8003e0800a4900d0f48010,
  0x8091d0009c58f0a8007e0801d531a136480a8488e540040080052f86a444800808001c111597c801c080385300287480246cb7e4000e8927200010080032b601740812808003a11d911080300800bfb012010828e080319f00185c85140357840044080047f092504800a0800907ccafb0801208001b10f17f480020888c2b000028803a0ade5c005c05ec7c005a1f15a8012c0802a1d000b90804608000d308000e30281f5003c0817cdb00012c80029e5258004c0801e0b010ad08018030600002001b340000408000b323c898806007111801086a690800662013540062080e46d000188800c08f840007201fabc005e195f6000ce297d0c006c063064013c290ab4020ca75bc40124080294700101480d80e211c0066080197900952880b0080303b01c078807c080227301ea808098032e30000608032ed00c9a48004045f840006,
  0xde918003e9d1bcc003001fd740034080092b041bd4801a0800641014da080400813333001020801e08000d304577480302c400c001e01c818003e080045d0fb29c819c02e2b4015208017b3001570802e33060c00fc08010211095b482f60809bb100fdf082c80800065ca6f2080840b7168003c16c0e0003813a890005e18c18c0006080043f01a4d880020ea68c001801aca4000608034a50123688016cf480c007401d03c0024699994005a283f180010080097743c038803c092400002008000470800565088641003a080004909cc0c808c084262f00026c819e086368b0000988064080003b066ff080cc08000890202c881100800d7901db7880ee086395b00026482f4080aac9006444803608008ad03ebc880fc0804f750008708068081b163001780803a0818ac000cc178ec003808007c3120f34800a01f59000aa103de4000c11b8d400ba,
  0x276b80064082da7b000750806810ace00004080058f017bf8804201fd1c00f6080064114c3888108043b1800b408003350b5dd084c80802795011a6080d8080ce7b0038d081081250a00080080016108002dd00da21001c080076d010f38801a0852c37000224804c080175d036f9c8044a6d4a4000c08025ab014f8c806608f9ef3000010801c9f715800980f1528002a5caa040018080103900c9148054d160e400b20208c8000e083898d00004c802409649c001e5c2bc8004e080446f00039480189bda64001202e29800400c8e68002c2b3ab0002409446650000388058100001d167ec8823c3b36e000240801949000ed88096062b4c00ea3194780442087085b0000fc805008001c9048bb480040807415010c148006303d20010e0fbc7c007e019c0800123db834000e102a88003a0800e8f0a574480080573ec0016,
  0x47734001216731800540365f00012d22864000a080078b01ccc8801408a1669000050801e0800c6d05305c806c08b2a7700007c8034080015108002a10a5925004a0811a910002208064464988003808004b108005e7005849003a08033fd05073c802c08003ad004cfc80c608655ab000190800c3f453800120800761561ecc809428bccc0006080db67000120800ecd80a4004613489800b008016e119d6c8805e0275f4003c080013d02283c815e03b7c803fc42d250000c08317750003988126080ad6500208c82108dbc3c015c0800b9900ec54800a2a80a0002a080085d002afc8026084e20b0002808016080017f08002410169d5004e040b7800361f503c002608037c9013a00800a0329dc00ce0dc990000403607800420816033000504800c0802c09083b44801e0800cb9622d70804a60637c004208116e70003e880400800a990e9628801808003710bd978802c098230000c,
  0x8000c502bb8880f40800709860ee08008090cd000120fad5c00120803af30241488004080023300f3008056080b66f00014c800a089d7cb0000c080745ac118000a080067f00489c8062107c80000c08005032eec3882d408004c73507c0802c080020b053fa8801008033a10015a8802004b3e8001c0803d2d0159908302080078d08008ad001ead0006100002f45d040808820c5b000b408000a308001eb039be90050291f580292889fd4002c08057d30005fc804608042230082e0800c0800f95002958800e03b8c400180e297c00780800e8f0a799c8006718b4000160db72c00507d684c0076080021d00edd8802a080006d0239c48018082b6f9000a4480320a6ee00010080187d1cdb808032343f64002a080089b0055b8805a05b6cc0082082661b000090832a3e7b1c058408006fd001f9480c4080375d01d31c801208001d3008d48801e0800e95006ef480421c2cd80042081d755000b048014,
  0x285b400080fb32c001e0807e35000428800a08008ef0336fc802c080a15300187c801205ccd8000a0800d3d00f8ac8068088b5c50000a4809c0800049080095f03c35d00340801fb5000edc800c080640300024c8080080528100829482760cbf0006d8077950008808000c15b28408020103a00001092a8a0002008201e9000aa080ac082d5e90000a8801e080047f008064802608001a308002c500c4414040231e4000307525e00014039b68001c0803cb500f780800272e7440052d8523800140991f15000010805808002bd1d9d0080744826080048080015b021ef8806c0800515070370800c0f94e800580800265113e088092080472900a3b4805808000b5080055d04763500c0031734004e080217d011a4881fe4136dc031e080025700c6c08264080b465000a3880fc050d00004408299ad0000e8802a692054000608000c1ba0518805e08016af000c8480860800f5b02f39080480c0940003c,
  0x16dd38002408001d30a68108058853da0002416f18800446304f001660802a8b07335c810e08001390c4ab880f2080871d000e84805a0812adb0012108318090a0dd00002080a008003fb7114e08006080129710d13c802c0821eb900045480400809e8f000804802008010870b6404803a0803e65005148804844ef080090832f38005a0342540146083efe30002f8808a335314003404815c00620802e2d08fc98803c08bc95900002080160922a1d00003c800e752f18002e08018370161ac806c7e9534010e0800ec30f448880181bd54805de080154900259c803c080094f68d23c80460800515030e28803c0c34e000060808ec70122dc80c0081f12d0007a48098080fd0f0023e48024698b24008e0399c0005a01bbdc00ba0814099003378803c08018eb0011a0803218f91400060802d0700071080120800d2d4f7a64803a14cc88001e080772d0132cc80140dea940028,
  0x575c4009801f3c4001208009d927aac0802477fa08003a01c194000808b29e7000064801c19c0a4003808168bb0004ac8064080a553002b14805401e63c0066080016f5743b08354089d8430000a8800204c2dc00242983940066d36f10000c0a86b8002208001dfc3c83480380806fa300410c822c08002e3020814821e0810061000ad0800a0684b40006080023b080062300e0d1005a16dbbc001a08002b30143688012158ad40046080019108002cf037369004408114c1002d50821602f86c01126b8da001100800151080d4080304dbb2000460800745003cfc8006080aa570090a88072104214028a080191b0036d0813c08002d700775880248dfdb00072080116f0360b4806c0801cf302ec448048c076ec00120e1120003e77b954009cd328a4001e08006df03d63080180cb900004c08006656691f8815808011a50048c880ee080371b0042248002,
  0x87485d000128801008038e3033408801a2d3bb400423e1980000c080072704838880300800f0d001388800a8e7a24001443e6bc004e07367000220802333012aa480bc0800b5d041474830c080de9700042481ccc121a4008ad96470003603a2e40060043b3c021208032f303a4208096080111501a5b4815008005ab0a6c04801c080029305ac3c802a06ba480026082376b000494802805fff4004808bd223000084802c273b2c0036cb48f8002a08031610136fc8012025fa0002808005153e9bb080a808002d7021c0080840831b1d00022880120800c7302c31c800e04e0680012077014033a08030ef06f4e08060aabaa001b60801a931ee3dc80e408492cb000474800816316c004202c4f8003a0804cf3000abc80b002efac0096041d0800180807a15000ec880160802669002de48012065ad801521e56a4014e0802717000b288162,
  0x80e59300112c80228704e000060834cc7000414806608030e5002c88808c2f57b0017a083f6fd0000bc801003192c00b49dfaac004e8a3288009c0807f3d004860801e5b14e4000c21b31c000c0806f6500b5bc801e08048cd00e02880aa7d00d4003a080187f00e1f080542a2ec8001e080067944196c8060088679d00003c801e08002693bd21080080800d3f2621008006081280500320c8028ba9e64001e25f3f8001e18e70c008a08006d35cee1880c64e6dbc006e024b30002a069d5400520bfc28006c0801a6b011ca08002d0a0cc00220a267800783f36780168d831f8017c0815daf001e2081f80804a23000490835e080134f00716480180803fe900408c8038080120d04131480821409d000080c1280000a0817b910000cc80140801b230152b48016080166f005d7880cc0846117000480801408597800164285ec016a,
  0x184a4c00360801ad500148880d808016450d88b88006080a111001434800608008337d6400806e0809c4d003854800c2c4cd40030597824000a084554b000348810205ba4c001808389ef0003e4806002e494002a080001f080006d5efa1101ee080010d0a0e34810859fdec000c4a3d8c000408995cb00006c80b40801e2b00980480d2083e68003c509f4000901148a0008c080008907c2f880d64297140012080247f009b288122623f54035a080366100344080062210e40022080b0690008d080604aa4b0009e18524c002408031730011b480540847599000034804608048590123d880b408016af000db080200805f63001030800a8afc0c006c080109300c57c8060080077902d2ac80d2400800000c081ed0f000078806cab33f000200800209041410801609d061100000c81044b315402580800edb014894814a22aba800880800167080016f00ef59000c080099b0031b08026,
  0x808a2300048881cc08019790942f085b20800761019d048024081546d0006e4800e58a4e80042080222b036ddc806c080048b015b148042069598010608f214f00003c808c0808a5b0026848052080082906b040801204dd3c00480fd5cc000c0821deb00063c809201a8100034325278001e0800fd9013a6480320801e1301f8e8803002ffa80018034678001e080041b00c014801c0806037000cfc800c08008bf00b424804408017f5002b2480f0089521b0000c4808ac8b3100102155114022c080026907086c817c08002c508fa7482340800115402ae4802847ecd4005a066bd000960805cdd00366c8006158bf8001a09331400160802593004608800c08000c1373ec080720c0aec0056095d861000010802e080090702e914801e0801e2505a438800c080069d00cd8081ca04ea0c00cc081d07500013480d82e2e44017a0f07f0000a0811e570033e48056399410005e,
  0x809f050033e480b01cf91c001608038e1005d18807e08003ad00d86c802408023dd000ad4808c080086900200c818a08004cd04eee880c80800ad914dc888090080348100072880160821127000bac800820d5ec004e0812b990028a08070080193101440081229e042c006c3d2214002a0801f850166f080f609940400de08026ef000de880ca0800a6f2294648024080049300e154809608000a344efe0800614516400120897fb10000308008133c60001808080ad0145108022bf0c1c01620816c87002a4883bc08046df0005b080040c32b8000c187c50003c080285100f198805a08003770152c480560805413020be8805834aef801a0105098001c112b90008a08003cb00ee5c804e0800241029760801a0800fa100244c808a0803b7101ce288010097380d000018800e02f3840006080098525f1b08040080122b001170807a01a80c00964e0cb0008203f594003801c55c005a,
  0x80026900d8388024080983b000260803c0805b2b000ab880426d8f4c001c142c14003c08004d500b37c802a08000fb02cca080128242440014080413f014f54801208000c10800233028551014e080006508001bb1465bd006e083bc2d00005886280803857001158800e58c61c0078cb515c002e08006ad01af40800c31ef1800120801dc510f7348026080155f0317388010403a2800360d8804002a91a4d800122f2a940006080063d047328803c0805c0f0091b08050084f7570000d0804e0801d691adfa4803a0801fb5001680802031b04000580800ec30020d080b6080385f028b8c800a1ce09000020801511034c048072cdd91800100801d63184788804408018df01e680801e59ae3c009c03ad44004c2cde1c02e8080692f000234815608002a5006d3880445cbdf000241bea98000a01f0bc000608019a303c618802c081198d00085080540771f80196019734003c,
  0x3b688006eb2159402100824a5b00035c84860c0200000a0801127000f248038080032930671c802e2db22000180800295016290804e0fddac001e04ed080048080030508003d7009109005aa78c5c00260826d110009b8800a3405b4004408002e708004eb0085ad00300800a3d75a4fc81a8080051508005d1003f9d013e080529d0021c08086080337900f32c8004c00f3c004834f8b40026181b10001009e670000608031ed000a8c80362282e8001e080195b0120e48038080006510ff0480ee0800b3f134130802008016e10500f0803a163c1400140adcbc005a09586a7000020802ec630fc015e135e68006408002a10e6f40836017e68000900730e0006e087b9d700016c801e3b65a800120249dc000a37a55000cc164208000e0800f6b1da67480964125700022081799b00276c80c8080564d00128c81000805f770052a4818808012b3061d3c8192,
  0x224e8002a080387100bf64805c1c042c001e0800a67030310807c0800301080041b008f5900060b8fbc001408015bb001064806c080806500abc480120e9c7800720810e7f0008bc801e0807efb002d6880220806439007a3480660805fbd000258838c080016f031700805e0806fe900066c808408001510800257037f2d026c0811fff0001ac817827d56c000e09953800102a9b580008081c835000d5880223f837c0020080006d8740b4802e0800757b5e4388050082d62f0002a88018080013d00f1a881fc08219eb000180802a0803b1b004ddc80541101cc005c10041400c6064e4000400802a97012b408002080f779000d9480466d5d50004e0833edd0001148026add068028868b86800480e5e98001215ecec00700e0e5c000c0800a49014c648020022e4c008802b2b4002c0801db306e77c80420800dbd00e420806408000c705d4f8800c2d5e80002a08002a51d988c8012,
  0x103b8c0016080a7d1002358803c087b65500003080322f41b4000608002573d5ec0801808005d100781080245d7d7800880803eef026c5880a405f7b001600802c9f000690803c0801c4f0007f880022e1b7c00c4080083300206480420806c8f0002e881a0080031d00921882da4be2a4015c08017950009cc800e08c60c7000020804801cbd0006c08037f700c158800a05985c001a0807f430003b0800a6bb0bc007e10d8e000bc084cd110000888016080480b0030e480140800f170011748028080081500225c80320789a0003609247400a0080051b0447fc80482881ec000eaf7bd8001e05c26c0100080486b03251480c805440c00b48aef6c00e83a80b40062080006b02288080f408026d508e398822408010b1088a3082b808004430041208016163adc00300802d9d01aba4805608010f1000fb880120801993006164810e0800761032f38802808004a30268c88030,
  0x800dcd4564808006059e8c002c479d1c05b008002dd080051700b03501c406133c000c31ac8c00120815eb3000898800a0baf54006c082a71b00009c82280800a6f09e9948062080037700770880640c3930000602dd8c005608059b100b248803608001997ac584801008001df03e724803083ccf4003e07ed100022080f25f00278480080f0aac004802a55c00820ab37800140801b050458008042080079f9fb80c800c7349bc003a44331000121edbb400560802fab009fe0805a2b22a400dc0800469005844803013890c07ec371ff4004452aa8c002a080c04700a460800c083de7f0003b880520800d3f23046c80749a1294001c083e4d700018c803608019b5087b88808c080032907d740805a080739300af9480580aca1c001808032770681fc80066dfce0002c08023bf0135f8801e0801acf025da480180b26e400640f32940020,
  0x1d09c00ee0802a73009d20801e123474006808011c300c91c815cb76c0401f2062798000a08000ad080033706afbd00960801345001218818805ffc8009a09912a300002480180883e39000084801e080031d005c88805a1a74140038092d70f00002c8004023ae400540810a7b0004a48024201414004208011470261a88006057684003012534c000608053ff0030f0803222b47c008a026e28026a40897c032e0801ad70040f880260814d530000f4805808004450122648098115ffc01980564dc000c08003f5029f0c801c03555c0012036c48000c08000b5b81be0800e30730400583f5d0c005a1c9fe000425068a4004a0acf28008e01b11401405631ac0030029e6c007e08030d7004d50805225d49c00261cc420001808005abad837080822676fc001e091f4eb000030802a08001f3011f04804e,
  0x8001c107e12080306be8c00032085ec7300016480240800373b6131480040800da30242dc805c0802051001f2480420804285001c70817208000b308000c54ee97d03fc08027b3005c94806e0802a010b3c68800c080023b01688080300375a0005408199f90001a880061f1044002208020690204a880061b8d840014061f6c003a4dc580000c114888004e09275b300000c810a08002e700a76881c09ba948007408035d5033b5080d60a3df1d00000c8014137d2c003c080098f74d94c80700813a810004448026045d4800062c710c0052c0e388000c08008c30e9d30809208007cf001dbc8046db7e6000560800223009f348004403344002445a494008c01be84011e081150008408026f500067881043a040000f6083d94900005c81b406aa1c00d801abbc00447a8c84001e3506480006046fcc00640801a3f11589c80680e648c000c,
  0xa154401a6080037306f158803c0800c5f001b80801e09b00e500001482440808ce30035ac800e0805b3d008620809408004690575e8803008012d100f3488002579014003c0c5778d000004800c05c57c002e08052ab00dea8807a08024b500187c8012043850015604dfcc008a092590016607680c002408001370f5e448074c0b4bc001c048534006647955000a80f660000b0025060003008000ef08bf4080780814021000cb0803a169824036e41cc00006474e5a8002c091cfb900002080be08d13fb00008480d808002e300e3c4802a0801139091e6081261879ec01046969d4001208002ab08002c5006009005808105250054d8802c0b3da000180818a490001308088,
]

theorem S0 : RSFrame.seg 52065328000000 52065328997926 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004104100010454540145500055144140155115155554045545514105544141555105045144541005111045544545551105055144005555101104144145151514155144540155515145154441545105155554145154515545154551555155045154145155414515154555555545145554555555115555145555515545555515555545555555555555545555545155555555555555555155155155555555555545545555555545155555555555155545545555555555555555555555155555555145555545555555555115555545555555155550555545155555555555555555554555555555155555555545155555555555545555555555555555555555555545555555555555555555555555555555555555555555555555555555155554555555555555555555555555555555555555555555545555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065327991808 0x0 D0 7634 = true := by decide +kernel

theorem F : RSFrame.finOK 52065328000000 52065329000000 52065328997926 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004104100010454540145500055144140155115155554045545514105544141555105045144541005111045544545551105055144005555101104144145151514155144540155515145154441545105155554145154515545154551555155045154145155414515154555555545145554555555115555145555515545555515555545555555555555545555545155555555555555555155155155555555555545545555555545155555555555155545545555555555555555555555155555555145555545555555555115555545555555155550555545155555555555555555554555555555155555555545155555555555545555555555555555555555555545555555555555555555555555555555555555555555555555555555155554555555555555555555555555555555555555555555545555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065328 * 1000000 ≤ n → n < 52065329 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065328000000 52065327991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065328 <= b) (hhi : b < 52065329) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065328 52065329 RSData.cov b hb hlo hhi
