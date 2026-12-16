-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065178
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:36:29.416568+00:00
-- url     : https://prove2.me/submissions/63d88d31-90f4-49da-b34e-faaf48415a68

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065178. Every even n in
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
  0xd50ba400061a89d000363463ac001c1adf24005a13e4f8003c08002e30bce808032082514b0008d48030080743f0006348018d4e88c003428fe54007401b90400780803e1100350c80120eefd8000c080d82f00019080523ebac40048081c3af00015c801a0800e3b096758807c4bad10006e08006a117fefc801808052c3010bc481bc596b6401a228b1f800122a52a4001e080224b11422880900801f49003ac8812c39a5f0033e2f3bfc00d208011630026b0806a078bac0050077c140040080bbf9002844806c080015b04778480680251e400368c1988005a3e5c940066085853d000118803404cb000008c17050003050baf000e203a0bc007e080011548b61080360414e4003c0f2c04003008027730a998c800c081023700114c801a080574d008fc0804849f7300028081e0f10006609634,
  0x80dbcd00012480f61ce5e002a4067cf800ba081a11d0006548018083aadb0000548038080003d3baac4800a0805761016530804a73f78c0042078e380016080258101824c806208011e7003688801e0800a6300850c806c0804c550002ec8016080018d0800511014f29002a080340f002c1c804202f070002a01ed5c008c0802db3000d848118083151100021c82d0082f15b0000b4803608007cd008358803c0743d0002c3a5758000c080033d02d64080960816903000154803003a58c007e08041e70015588012080384702335480a00805e73015024813432ad34001236f81800040804b1f013a408020080004f04d900809602ba740006230848002a080069d002254808a150d600048079750003a080d6030001a48030166c7400500839a2500007c806408240e9000e7c81da08000ef080040f05aae101d608000b30c42a483a0080b069000ec480366be0c800a808001bb09d15880200806ee90031e8804e,
  0x353f4027608018c70018d8800808006490046b8800a080b93b002fdc8002072bf0000c082714f0000b8801c080022d00b9a0801208026dd04b66c804273c458004e0801e0b0255cc801e0323a0005c0807cdb000568807808001250204e8803c0801763004cc0805a08007db00a3948112105af80050080018d080098f009489011807de0802b4080065b002e90803c08c2765000028801c05e08000660800a1f0053ac8044080025100fc1480660800d8738bc60803a5bb294012e0803ca7002350801c0803659002718821808030cb013a78813246bff40004863e14003008022b7001e24805a0802b7b003a08800c0801b31007f508026080092b0359fc80160ed8b80062907fac004208000bf0248f080100814a470033f0801202fc64008acab22801343e0a1001e60802b130009bc829220e260001408017e1000958801c08111470003c080120801ca50817148006080048100507080240803a2b057a08803e,
  0x25f1c0036080c27d000158804216321c0072a45280000a06f87c0030080094f00192c8026029cc0004e0800445080052700979d001814f594000c0804b13011074804c08008bf002634803208000590df660800cb245e8001e08327e3000134802e081809500027080c031c1d0014c0a48b5100000885462cf20c002426b6f4005a08034f102fbd080362948cc005808125cb0008ac8014080078b00c36480220805ddd020a18801e291da4003869b6bc008a08007270ec6c8802808006cd0083e880e60865ad900007480240800281019a44800a08010f30d4d9080740802a0100408880220499ec0024080032b27f54c80180838fcf00018c80240801237054aec80aa0800359004e7080521e0a5c005a0801367001098806c08001990691e0806c083506f00031881bc080067f1294b0811608036cd0009ec808208000710268e080500800e176683c080fc0800a13106f18807608697e100003c821e080013949d1e080ee,
  0x23698c006c080011b114e2c80340a8f8400540800107027b04801204134000ba080562f0006e480de2910300008080004719300080160d8414001e0804b6d038bf880180847c7d000048808c08583c3000110800408000c50257e880de076a3400c20c0f280196080021d0b796c820c82c07c031c08387400320834a15000848803c33d790001c080259f068e0880060891e8500002480683fe8cc0066080546102c510803c530e58003008016eb015ef8801608024a10409d4804408028df0026e48018080121d31039c802a08000ad080028d0691c100100f01e0001818bf100032080049d024dfc802e08032ed005370800208215f50006dc80ac305e14005008006490519f4804608003ad04bdc880540800607072a80827c139c6801800cf4c802e801a5c802000474f8000ad7d7d4004a096ef0007e08019331c44bc80123602b0004c08aee7b0000188002,
  0xa437c008a080031d02fd0080f008000b3034260800205455c005a35b7080012080eb5b001f04804e12b7e8008e1fcdf40096b659e0029613edb400de0b7a88000a080017f05130c80a40adc84033a0bc17802d80800cfb107998803a080009501dcf4803255da20007c095e38002c0ba650000408012730041e88030083efc500007880120a667d300000c805c0807bb3004c048046080001fc2d300802a0803979000444801e08017b90047d08008080004f08000f106ffe1001601d2bc003202471000160b6ff4008a08009a90039908002487d0c00b40801d99001a6c804c0800a7500281480d4076694003c0437fc03a8080314b00055c82e60800053080018511337100140803bb900ec18809608006bb0272cc801808031c300266c801c08007132bac7c809205f39000420800469017044800a08007b5037c6880560805fb30010048046080069d002b2080660802b8d014acc8044,
  0x8050ef0007508258124aa004bc08000d3068718800e0805e8b00094480e2080026b00ead88008aaca9800780805c870005088048080230b0010b8803c1e0140000c68a158005ab9b91c003415923400060d6380001e080004f08000711bdbcd00f09809f400481d5cbc008c080365903667480b208001d300bb08800c08022310105c080140b074ed000008804e08003fb23272481da08010f10824f8802408f9800016082e00100042c800208089cf0021b0801c37bcd8000c080139d0558008008082425d0001d0801ca2dde8001208014b1001854808cd3e944004805f474005a08006550031d886ee08000ad01544481c20803383013938801a0800e7d034e04800c86db24003a08000490800151117859000e01f2dc001201fe88000630b14c0046262ec00024086c6530001088054057c30001e0806443000da4801a08f4a000b8035eb000a45e9f78000a,
  0x80095f5d2a90802c01f0a8001608017e9044a3c80263068e0001e033224002e080042d011bc8802a1a4fb400120b98b0000e080aec00461412b80008027088003c0b00e00084080d38003424cd50003205bde4004608029d7011640803c2dfa08003608006fd1188e4800e0844c0007808044ad000d3084da0800821088cc480243633dc0022c1ec3002840816655000128832a269c2c000608046f9005c68800a0800c9d02aeac800821ed5c004608367af0000a88030081903d000708801273476c0054080001709ae9c802a080092b00622880145087b0001c080496d015bb8808a08000b508000f101953d001e0801d7514b428800c08000610bbef080c008029bf0704708018091380001808099410005108038be1e6000480806bdb00037080ae38fd94005e0801b3b0088f8800608017c9011fac801e0fd3b0006208468fb0000c4802e,
  0x2c66400066c47cc40056081a9150007b8800a0800da3025b3c804808063b300b5a4804409d324008e0802653000f008054080163304441880421a93ac00360801d87001a58801a0806b5f00984480c008141c500203c800a7c9620002408450910001c880e60802ba908141c838e08006bb08c7f0839008011690011d081b00800d8d105330802a0a3e97900000c80c29dfa4800040800b9b0072908008080116f01360080120833dff0002a4800441ccdc00060800cf70085f880140a646000dc080175d042d0880140862cbf000040802a1ec83c001820c48c002408c1867000064802a0800e71014f608042080aae90011848016080047fca0710800201a63c002a08045af0006e88036080410b0014e4803608e6fad00004080640800dc900199880020800d69001744801823d7c4001001a79c008c0800a3101292c86be0800377054330800c2454d800de08018d7005b8c81324302d8015e02ac740076,
  0x8141af0005ac801a08a898009a08007e100488480c05c952c013408e35f100005c8048080068504561482be0801faf00a4f0808208023510b7eac80242f4b4c006803e65401ce08024d7000a18825214cbb4002a080954b00032080beda6ed4001808003d70cb40c8018080038f15fbdc803203c2200024080077300fd58801c0800107a366e0807e0802903003c5480666e2e18001eb79ef4001408114df00116c80220804df9013230801e080454900180c8050998e24004c08014a10e5074807a0a6ca80016080042707338c80060801949000e10807874fd6000aa0811be70027c4840e0802cdb000850807e083a8f100016c80460800959013668801a04630c00f40253bc00440c9954f000004800a0802629021270801a0bb91c00040ccda4003e615098002403e3500052b94324000c0a7360d00000c8014ba21a4007c0803d0d002cf4800e08004cd00a058801c,
  0x800a7f9e26e0821e08010910040fc804e082b063000118801c08000a74f95f08038024b20005e0803fdd0053f480140806751000274809c083f0fb000094804208000950dc640801e083387b0004c4802802259c00120800a9f00a470805c080007f08002d7069899000408019db0009f0806e027ff4001c080026950048480b6080b92f0026f0805408028490463b880ae0808159010dbc848a0828eef00013880300800a93356c5880d208084e3005a54801a081d219000100806a0567e4015004106402060800db7041480802208000b52e7f9480080805efd028eec80160800257058500802a3d4ed4005606040000120199cc00340800bcf0084e4802c0801fd3000a84803a08adc7100001880060805c29006ef4808c0806f2f00043480480ef434009a080b08d001ec080b0080020b21476082448e50a8000c0802b270006c0802008001610122808006203b040036211a480064054e40004405a8f800880802a1d065c28801e,
  0x80065b00983482840800a7501dc3c802408006a31497dc80404140b4002086f894001601e498003808003b37f45a881080808717000aa8801e020ad4006408002cf0089f480420234f0000c08026830037c880e60801d7101543c80300bc68c01180800d210042e4802c9239ec00e2080e1350004e0811c0800e09039fc881c80890aff00003880060803b5300598c802808030790330e480783e7a1400380800f4300c40480ca0800b2300916882944be0a002420800139c8f4ec8040161a3c00181261a4002c5ea594002808008ef53cbd4802a3994b000140802429044de88018052018001843f3d8011a0800fe917d73c8010953ae4003608002f9088f388168591888029408012cd03a590806e03db0400301139bc0010080546100384c80420805029007a10800ea4641c00281811c4000e034628001008008a591f638807e58907401e6,
  0x47778c007acbe11800120f418c0036080026b01b89880a6080128f00d05c8014082875900080c800c083a661000194801c094e6c0018080038f004dc480360803f41006348800208002f901a374804610000073919f881b20800737068aa4805a023740000a080c98f0029dc801a2974a800a80af268009002add800a00211c8003c0264f0005a080b6ef00294c8066080040f08005f30036f100ba6ae744007a04ca4800840806221006ce08352080015b00e99480b4096d8c011404a6dc008608002bd059da0809a08797e1000054801e29ae100032084dd5b00037c804808009ef7e331c804e04a86000fa04dc64006eabe290002e26a7bc002619934800280800da3003d088050082a4f10005a880960824b8d0007ac804627318000420ccdec001e08021490057c0809608051b900059480e008005cf1372dc803a5e542001082e3ad0010e,
  0x427d4000c85b5dc0032205dd800340800aed00cc90806e31831c00600e48cc000a08001392990a0803008009ad70848080420804c55027c3c805a082145100085880ae080e8190007ec8006080336b0151e0802408002650435a8800208016970010848006b412380034080051111c6a080b40800191011d78803c0809c4d0003c0813401c768037c080001f0a9ce08036080a6ab0043148006c425e800a40801a6b052a20800a47b164001e034d10001208347b7000084802a0c160800420800bb700369c80120804b77036b108024027438006801ac7800f00897e6b00005880346227d0002628771c002e08150610000a8803804b898001c080003566de008002080ee6700033482dcafa05c000a08001bb07b450802a45a4f400380800e8f006d4c803a2b636800066050dc009e74ed50008aae3c74001c57c8ac038402535c0048,
  0x5b91000240855b4100014880045cd6c00014aae5b800340800161033810805c080c18d001dc8804e080955f000334804e0800419092240813203f0440082080008b6432d880383d8da8001c22cbf0009608005810f51e4800e032c18008208023b1002664818c08019a30072e484521d8c58003008044db0027f8803408001d3008ee0803815e870004e059f0c001e0808c39000698800a08002a50c666c8084039f6c000c6f465c0026082ce15000398805a8fca1400220803835002d608018080025101a0d080500800a3900473080ea08018b3010dcc81d40943f4019e08003a95db3d8801006fc4800721b3f8400240808fab000ce4800208001d304bf8880160802ecd031824807e08000fb288a208008098390000a106b6c0050028d2c00900801fb500434c83c008021410042ec82101a2f0c00f003288400400804723001adc800e816b200016,
  0x80bedb009284804608012af00183080260800b2300146c8012080035b007120800a19422c00124b100800960800529078f24801a08062a5001d688054080008308000ad390be1076608004097bb6f4809e081f4990002f8800c080794b001580801208bfbe10000148034096da4004492390c004805426c01e00801a2d00b984802e0826a3d0000c0803c034c9800025ab55400180807f33005b3480060dc5c80034081098b0002a0802a086a7b30000fc8006080004308001cd35fac1003c1137a8002008255f10006588012173324001c08004c100ad64800c08007c30021fc804808007bb00527480aad65110015404f27800300e8968008c0802bfd0019f080460803659003b4c817416cdc4010e080022d148c8085b2140ab4000e514900003c080834d002a28802407594000220800035547adc8006051450002008040b101b7f08088aaa120003203e71400461850700050,
  0x80050b061740812c080ea6d0006d880202001c80022080015d08001b101074d0020304bac00120800871036800802a1775b4000a0800139056ec88078080568302fc88801e54018c00260800e8f2794a0821c081491700267880ae08010510c3d548070080939700167480060817a1d0001e080300800c77001bc0802408018071ad7f88006057e7c000808029a10095d4807c080045d0551ac80021535200006554984005e0807e670002b880060800b3f04941c801e0801a89206d908242358c7c03b20811b2d003c18800808000ad04d548803008001bb02267880580308280020027808000c0806b9300c3b0806c209608008e20b59c000c11cd54003c1295dc002608007ed00d2e08102080d6c70017fc80d6080ab0d000ab0812c066858001a0800e2100143c801e08000bf01b968801e038a040028080077300981c8026129f10003608005f3107f2c800a01a070007808005571065608002,
  0x80c8cf00113c8022080042d00f360805c0806c2b0004888046103ca4000835d404000608000e5044680801e4d64d40078026d94007608043c7005c288042dc1544005c1f10e400a001efb401b008009250302c483f002ac24003c093bac005ccefce4004835560c00ae0b8310002a08001070146cc80220815c8f000e288036080079d25185c802aaa41c80210383b38002a080060d1340ac8008086866300016c8054042e7400c008186a30025ac80300800e871b004c806008022ed0061ac801008022250033e4801a080006729e438806c08001750df64080240b103800c60b03b4036408012472c273480080819df3000364803608157c10001a880100801f7b0fed48801a0808d5b001264800403cb1c002c081e2a100045480840806ef900068c81fe08005cb29fa7080ea08007c90748ac806a080cb350028688012c3de9c001e0818293000b58822407fb200070,
  0x7dc19c006608000e90140a0804a087ee4001e0815d850000b08004060078002a0815fd9000744806c08057890006b48084080008b02c4fc80861017f8043e0817b91000104800401abd401b8597224001c08008f50033b4803c0800355029cf48020082cbcf0000f480121ffc40001c080040f42e4d8818e10b16c00a234ee78003c0800a7b0081b08034080c77f005b3880420828f0300011480060800b47bd95b8802c1b52a0004008005f3003360800603f9fc001808a2bbf00005480300801a17002ae4806238168001080800e6b0482f0806c3b1e380036080060d0bc90c802208005996447a8807803058800660bee9c013e3e0eb0028a080075709089c824401eb1c00420803b9b001170804408093c70006f881c801e6280022293a0c0002080fd51000a70804008016c300ce1080360801da7000dbc80800800859031ccc80040808861005cf48024b8e9e40068,
  0x3c7cb802f4080197908aa00805a06b5dc0010ba49a40006080135d0018608002080503f00209c801208017770a0348802260f444001a028780004808012b518563080240be5580048080e74700534882c802cb9800260bd31c00040800b2304b11480082cfb94002a687c10006a08a0fc0020080142f000cdc8010021f2400480808ad700d14c802a0964df5000018806008368ab0000488084080026501c2f08048303ba000840803eff00238880ea0800c9d00660c8006080031d03f16880e408025ab005d9083de098a07b00000c802608002ab01f2e880484b68180052080041b0656dc801ab0cfc0000a0804dd700657c800e0236b0001808003c70f59208054080ca8d004418806605dbcc001208001eb18bd08808a73f47400780807f13003cdc81244b3b34010a086feed00008880cc0804ac300121080b442a6d8006408001cd0da760801208002f506129c80a8,
  0x2eb30000e03bfd4005408932c00ae0ce4b003cc08006cd031cd8805e2eb894000603ff9000600801a3508d630802c71ccc800420cfb5c00281f1814000c0a816db00000c802006095c004c08070c700030c800c097adc005a8c36b8001e12d0d40060198fe4002c0800d2d0ace14807008008590dd67c8006161d180008034a480004a6e39000800801df503e530803479fe4802420ab78400ee0803e1d019ba88056080018500bd648256080003b4b6b108396218acc00b69e0e78000a531b94002a08557cf000030804240000035c89ec800c083714d00024c800c0233dc009e02392000420d21fc0006080775f011570800608004cf173d4c802205d9c0006008001a300d200800e08204970000c48042080607900cb2080a20800427016ba4803005ef9c0058080bd61000594814c080310303811c8246,
  0x8045610006cc81043658e4012a07aa78023c08002c5af3480801e08005810038a4800c0800cc762c02c801002e25400a208003cb01cae8801e0b88e40002206578003c3ec4b000160800101a2c0cc80060800335cdf39880d204428c00c2091618900001083100800c835bbed0800c080002b080958801208d3999000024800e63d4a8003a0815bb1000a8c8098080edd9000a7c806c03a124000a17ae5800180c0168003c033600000e08038c50250848162105ca003de080336700cadc807008000c702daa4807e08003d1019578801e081aec0008c03dc4004208004cf43e328803c0800d8b005a40800408a067900001880ba08010694efa14806c0dadb40030b3fc04005416f89c0056080040900d13880160800065080013311bfed0006071400000204fa7400824fdaa8011a17c364002408022db01c04482960802ea3036b5081480824c370011408048,
  0xee4600034080037700f108800ea0a6240034294c6c01c4448a6c04b60806b050004008028288630005a084147f00006c8020080022d1aab6c800a16f008001810dbf8002c0dc720002806c030002a100003b0e7edc803e080060d021500803412187800d81605a800b4080099b75558080304f8420003e0800185032cbc800c179adc0030081b15b0000dc8046032820006e1c6dbc004808003050392cc80520804625018b7080cc0800821002928805c080002509344080a29ad024019608028c10146d08068080340f00c200819008003a10095a08308080de4f001330803408005bf00e8088018080004f08001619eb57900e0181c48018a08001b70e1c548044080309508d2d480465185b000980b152000060801ac900232c8018080152b004634802e086eb01000048800e094954002407ef5c0034080236b079a04803c038a540018312f840060,
  0x44b560004a08a6c7900001c802e08268d30000f0805a080020b013434804e0801af310c8608084080151102947882a6084cdcb00006c82b80de38400386aae3c000c01deb4001c6d86840002aefa5800160a86c6900000c8008080650b014644802e0802467087cc0827803ccd0001808a260100002080420802b3d0b822c807602b35000140802113000c988034080022300db60804a1b4b7400f608004633fa660807008000891fd340817c022258003404c920002408002ab694c68804e08023ef00132c80a4080043f03f94c81ec0802d3b001c04803a21e1780050085a0950000388034a2b6a000b005fc800252080063d021524817a101618004c080555b0005d080541b5bf8001e08001150b89ec80069c67e00032090f00700002c802461810c000615b878002808a5e800b408009ad06cb108014080006d080008303d5b9004608327d700029480ae037c200080,
  0x60b6000240804fb7005fd8800a0800ef925acac805c0810967000fdc800c23363c000c390fa4000a7803d8003c0800679060930800e21f1dc002401a654008a0261c8003c05cf6000b405a748004808005cf00bdb880180801073078e1880be080ec21001b0c80540f2c6401a004baf4014e43f4280344080a3ff0004d082945cffc800b408097eb000ee080d8082e10500079080047f945800180250c80014664330000cba3f58004008015c1005148800608021e90692648030080015b01113c800809c189300001480460800dfd0692d0800e08263050000ec800a97dd0000060577ec00303e366400b0080033700679c80400801de1138a2c801801af640044080059948d154800a0800577002d788018080001f07de988012079aac001208001cd080024103ec11008a080513502f52c8002472ef80018297d7800883cb838003c,
  0xbcbe60005408009ef01b5b8803608012470e30f4801a080c0b50019a8806408d4ef100003081d002ca70000a0ab08400020836ca7000538802808007574b69d88018080010d19df588074b973b0001c2bb6d801e0080006d08000ef113bf9049a08053f5000424809452cee4000e952c40000a4c065c003808569a70002cc800a0800f4700aa588138080051b10b1988090080021d04ccc88014b456f0004647312400741964140036393b300018447560001808064490006d0801e0308fc00661229c800040802ee7002d608020080049d56f3608054047b88000a0375e40026082bb6b000598804209cbec00600be4a4004c106d6400800801bef02cd7c802868fa84055e091590033c16186800121b8304003e0802e6f0051b8805e080438b01146c802c04ee840004080bc1d00060c800c08033f10073a480182f9fc4004a,
  0xcb96710000048018497e6400760801b4700ea60809e4ec2740178122c7c000e546628002869d57800360800de700507c8048bd1ee4003620f520004a861d940034081436f0002c48014081cb2300160c80c40889a1f00003c80a41716ac0550020cac001a0b21d8003c0804dc9022e20805808090c5000d50801802c700001208006bb00eb8c80080feeb4009c08064270002cc801c08008ad9007d4805c080722f000b5c81200bb9a7900000480fc08007e10024c4804c08000ef09f4d4800208004a9017830801008008efb3d930805401bd98000222bc7400e21acac0006c082337d0000a8800c0801aff0ec6d0809e0809cfd00029c856a0809931007040806c0800ef904d608801c080008b08001df27d71100300820b4f000090800c080076127ca6880320377bc001608000f10148f8800608059f501a7b480f03f0474005a0820a650003788042081e4250000fc8062083e9510001c08070,
  0x6b68c001008007db001df480600820281000fb4804e076d70002a17f3f400205a3244002e080a97f000f6080060810c1f0006248012080016f044550802a083b8c001808120a9001c14800631ba2000c6080f2ef001a348092267ef000164534a4001e08010a523a8e880de08006c52c4eac80fc0806a4b00c03c800ecbdff800104cb348001a080f13d000104800c0800f17000f2c8028080127323a42c804803e9ac00380800c73097f0480d203c0c80174082496b00013085e808003970a1ba0805e0800eed31ed148014081ebe10000d4801e10f940000a08061b5000e7c805a08122ab003be8803cb07000005408015170c80e8800c0800cf7213840804e0805fcf0021e4801e043b780138844bd80102097764700000c8008080045500535c8018085271100021480460ded6800260807bef009be480580ce69400680a811c00360800edb01c870801630b8bc0044,
  0x8062410056b8800c080065b07386081e8083ef0020a0800d8103dbec80ca0801433003708804e0c252c004e2854b0000808388bb0001a08006080163930aed4803a397e6000740800f5b0018588052080366b00902480960818bcb000bb8834808018eb1c4b98812c0808d5b0003c08068080006504bc1080540800bc3003b0880660b273c000403312c003601e01800420801139000f24802c31c72c000c08013d902e7fc80640800df30260ac803e147e50002408002dd72683880100802e85008268801e9348b400420800ab51da58880bc0802dc50008308156251b9c002208002b3014c4080960c909c00380800b991dcd748022846120010a080817d0005b480c0080b6870025c481200801ce10009ec831e4b461002341370c8002808015bb0143b8803008001f30acd28800e08002c51004a480220b36e80002080128f2e5d9c80520799b0003c18c40800384c2ce8001e,
  0x801e4d1078448044a5e02401ba080034701ec788198080274d0037c8804408379190001108124119ce801a408002f500d5c080cc0698b8000807223800162678640050066efc00600800c9501c78c80040971c4017608020630d8b688070080387d00ceb880aa080004f04ae84802a0301d000700b14b00050081a7000300412100030080eac7001310801201d89c00184f780400be080652100378080a213af7c00362bb210011c080013909047881de080410b0068c480663daa3000204d795000429b2b34042402a51c00260317d8000403f8d0002408014bd0013c8800e0800d3f00622c802e0800cc78792708042080114501251c80068c0be000800831a00028027570001e0a79f6d00000c8006080121d0064f8802c0801b3b00ca108046117cfc00aa080e7610005b080600da0900004084a3d10003d88048,
  0x50d20000c0800f67004f2880060803275000544800a080507102149880e0053ca8000a0801253223074800814878c0012080043f2ef760801029d840004408000df080011b07607900b203d464002a04f080004e1c3c5c001e08269b100016880140800c9d009880801e080015b329d1c8072080024b025420807e080089b00e68c801e0800757010fb880489807b8001c0f8520001408000ef8667f8804008000950a3b4880f697bd14006c080e25b0022d480321500d0000c022448011a051efc01d40323fc005408c5fc011402353c02886ce2f4013808010bb0329ec800408009ad0123e4805a18bb500078080d98b0015608006080012508002a107586500142456bc001c08b944000e31fdd8002a0802363001d8c801202546001aab636b4004c06d38c004e0864199000108803c05142000500800259034900801c401d4800a2,
  0x2a134002a1d9168002a082b0af00040c8046080087101bc48801a131b7c002208009590204608054c6172800380800059031388804606c6fc00fe05e340016208eacc05348cd5bc00cc0bfcc5f0000048108351c8c0060d72f24001e219410000a0d8804001e08002931f332080660336e4000c0800d2d23343c800c0803c8903bcdc803610001d3044358800602e7c40012080450500190880301cced8001e0834cc3000294800208147d10019b880127c7dc4001c08055a9000894802a0800aa92f8668804e0800a8b34284c800604e270003c08072250033d8802c0800b4701214080a60d470c00068a62b80014080015d01e8c080280800d2b6ed39080480800b112bf1a080b467d0e80024081f7ad000270809608001eb00fef481560808491002328806201e43c009010307c00940667ec01f20802b27001de8832a2c916c007a,
  0x1860d801460808d0d00033482aa02434801e008003fd01c4b880148fce90001008026ef033c3080a4b08408001608169fd00054c8008080b93b0066648006121c00001e0801529002564801616da7800180800a63031518801205ef8c00420801c55015240805c0800f07002dc8800c0a23ebf0000108082080017f0ceeec8024080425b00059480680a75fc003c324634002e0803d19003f00802a0813c930001a481ce202950007a0e6b9400180803c6501e61c80060803dcf004c608004b9f5680038032a880120490fd8010003f1f8003e095e57500001480b204f57804bc0e79f0009608014451194b48018d143e4005608f742100002880780884a01000028803608bb3400640286d4006808002dd05a9a4801e08031030092d88022080085d4b55ec802a05c4000036081556b0014f480240801e8900960c80aeaa8230001408002e3025b3880de,
  0x5b99d0000c080124104eae880ae0801aa70e11848060837cdc008e08039dd01ae20803c01b4c800120800e3500362480722771a000266a148c005a08002bd9a5ee0801e08143c3002fec800a4ab83000620803ee70017fc813608000bf019e6081d008002ab028c00807c08016e5029028800c084eb810000f080320d24c4004877792c00460805189000450808c08064c9000358848008004a9004c8880640800949d9197080080800c5b00cb808016051f3c007e0800047241c38804e081ba7f00044481083e508c00560800dbd206e008010080030114f9a0804a08015c11030948066080065b336580801c09d4775000018800e080d1870023d48012080048b31d00880ca20e1c40050080002507405c800c080038f004964805e080665b000300804a3723d4000a02c32800240818ccd000c9080ce080033500820c804608023f3008148801a084c1050000648046081075d001248817c88eeb001da0807ced00700c8082,
  0x5ac2000301bd78000160bee3c00120359d0007a3720ec005a01c538005a209a8c003408b93c9000054801a021ae80216080008b01aaac8012da6198039a0800a810783548050086103d00002c80040800a310053c4805608004cd004b20801064d340005c08004a30bf728802e5901e400180450cc002a080031d01ecd88050050818001808023e30041f8800623fdec004ebe52f002e2080016103f91c81982ce57c00220800e0900a068817068616800720800a6f004ef48042079bd00048080011900cbe08058080022d00a5f0812c0800287008c28808608151a900151480288744dc008055deac001608005d101929080540800ce511011881a6080ca390002bc808e08003b37e0780802a06ca8c00180801d21002994800c082396b0000b4803e0c8c78000a0804efb000804809c93e94c0156d21b30043ac5f7a40006,
  0x8007e1001cb8813009f6a8030643359c01460801c27001df0802808019db01fce081be42295c00246b74ac003a0801aad11f17880f66ad88c000808093730022e480600800f5903e5ac802e0801021005b5080320397cc007608005172d9e4080020815869001d44803009845c000a6a87f8004401b1c0004808003ad19d95080061b354400220b74e0010208005d101127480d20806df7002b9880aa08596b30000dc8430080031d5921ac82128bf0a0002a029d640006133a8000160801147049404801e080254f00175880240802d070081f0801a080763d000614802208001c90736388068080042767cb38801010ffc8000c07e810002608266570004dc800c08000fb08001bb0a038500a0080038b006c0c802c7b25c400d6080049d27e05880ea5f51c4003e65f94800a60800a632b749c811a08032cf00079880c6b9b89c00a4058acc000a0800ac100afb08008,
  0x800125048b70815e4897840154265c8c00c60803541009000804a229d140012030ea80016081111700098480125f683800301c09380074489190002209704eb00000c803c080082708496c80382fdd7c008208003df011b8080f8080277f00e950803a08000f10588cc804808000e9102f3c8026080042d00a3c08066081848d000754819c41189403080afce4002201e19800a80801e71001098801e0800bb9034c1481f20800a2116ee28811a0b15ac00204f77940054192ab4004c08000ef01212c801a067bb000760811c9b00312c80e00808bdb006ac4800c080011b323dbc809a0801003018918801a668efc00360a510b30000088162059d140114080094338603c800608000df0800191029f010028054bd00018080075199b58081560841d9b00003c8050d588240016080004908002772a886900120800c07002e2c804826e82401b60806c190034f880980802ff500b9488048,
  0x3383a400340801ddb01224c8012168f60001e07995c0032080009d28d6c0801203415c001e03b4200052080003d0800295130bcd000c08028030045e480063d56a8006c0803cf703c6c0800208032cb01af2c80360806139004e10802808000490a8000800e040ef40070081101d000834802c1e953c01129de28802b208004930613a481aa08f1300026084d040028057f54014008a602d0000448300080023b00b98c80e4080055db75ec48018089a4c001c0800b5d007044802608f1e8000a3976bc001827372c00020803191000770806c08015c504595880160800f5b065db48026a9156000420a1f1400f42df06c002608008db0093088030070fb800460801357006d8c803e080052700a280801646ef3c008002e2ac030c7f9cfc01300803cbf00504c8024215cdc000e080050921fc98804006e0b800066298bc007e,
  0x4d6f4005c01e194009004b574003608006bb0cff50800c080003d1db1c8801c0800017080015b11c7c1003008000670e0e20800830d210007c2530080032083df6900005c8096194008003408005a700fae0801408010c1261bf88040080064d040578803248f88400ca08001af00f3c0802c0dfcb8000a75e85c003808002830d226c80347d2074047a080149f01a05884920802d6101d6c4802a0829cff0000f0803208ee207000014800406afbc003234c04000a002fa00004a08012df005d4c800a08005cb0214688002080857b013d6c80220bd750001408010a501d008804e02023400240800d1f033f74801e047458005e933b3400aa02cde80046080069d19a784801a516ad8004208053b90018f4805408012bf002d34808806b334009e080249b001780800608000e300fca48052081002d0000f08026080e6ab0008e4844408008590bb95481b61228100252,
  0xbcd9bc01202e3b5c004208021b5039b388088034038001208003595292e48074080cb0900040c801005769c00420802b130055c8801408192000b4080158301da888036080c9df007b44801c03687c001e0801e0702a798813e12f87c00cc0817f510000e481080801b6b0019bc801ad8bd40003608008290051448010080128f17031c800e0277e8000c080003d080026b064a0104e03ea8c0006a09582c010e08079d50003f0801e1e2a3c004e08004d5080050300727900120800bf5008ebc802002a25c00640349bc003802863c0052080017b01c908802608263ad0001dc804209e288001e08077f30045d4805414a91c0016080061100ddb8803e513ebc006408002ef1451c4805a08004e1019b6080146a64080084104a700040080006702e9b0800c0806c7d000ca88048083d249000048803e0ad23401f001be7c05340b8f2c000808008cb0266ec8070,
  0x9dc38005a0885cc002c0e3a640088180000dc9f57c80b4080006108f0ac805a0802b3d0005a0808c0801381064618806ca64ed002861628340092080074f024f40839c0800b6502e208801c31d370003c08001eb03f9d880123800003a684d4800c4e381c0024025ee400200255bc00ac1d3214006005bf4400360800959004050803c08001cd02ec0880320297c4002aa3b4a000e2036a7400c830189400d20aa2a8002208064ab002d6c803c37a784000e08010a338f2d0804c066438004e080d29d00063c801e080006708000971003e1000201d4bc000a6d5d98000608007d3068934807808001cf0e5ca4803e12a0d00094080008b0416b8809801a858031801d3c800d8080004f08001b13612f902200803d430004f8800695bf8c001e0800107080023901ce31002c08002a51df4c8803c0841605000080801e025bbc00d601aad80146,
  0xd3b7c0001c080455301b258806654ff0c0042045678005408061c70061b080ce068e0c0022027e100026080228700197c802a813290004c080f547002238800c5863200008080044f9fd3f080127bb42c0048492e74001c08174400500800883002b6c8022a00680002408242bd0000a8801809c22b1000018801e08048130070d48020081698d0000bc80360802221007460800632a23c00220800d69066ff08054080316107e558801a701fa403420a0ed0010253c3d4050808040b7014d3c803e082faef0006e080280810ed9000690800c080be930084788074084ffcd000110807e080071300a8dc802e080030546bc4880082fa15800460800b9904e474806e01cb40005208006fb012ad480320f8ae800180806e9f004018807c0801639008c10800e77f32c00280393e4006c080611301a3c480121d077800180812c71000108800608001c161a52c802a,
  0x80040f08004a30038f50002813e980030070fa8007c080700f00084081ac0bb028012a08017ff11ea7c80080803119000cc48054083ddb100011c801201ed48000a08020a1001d4c801e02c448000803af2800240800371085e70807608003cb5ea01c806c08004bd49d9dc80020800397080044900699900460800b5d00e334808a58eaf801080813a17001308842e08380110000ec800a0900f91000018803c152f10013205a9240050284ccc0034cfd85400240819dff000bdc800e0801279157220801e080061701799c80661ab478014408e7d93000010812c080038f3a0bf88034023af0005a043e540050033a7c005208002cf0800869006469005a01fe9c0008080092f4cc62480180d480c00120b6000007008029690446a081ee024d7c027c0b8264040008004810ab3b480684c892c002a20f6680046696a440006082a68b0002d0804e03ab54001a,
  0x80341300c054805602505800a20800df3006b84800a066960006c3776e8000e08007bb28a23c804e08003550082d080a0320f7000120346d4003c03258c0044080e57500713c803c0801c130009348036080363b02e8688084080001f3bed00800408000e900fb2880fe02bc8401ec080070900a73c82160814b010012b8800401a250011608004c72d9f4c8040087f6c002c08003d117bf64805247e75801e2064e340294085b67500005c805804ef0c001808143950001d48006080001d192d50804808002510fdce080020276ac005e280620002cc2091800344513e00012cf5e5c00443338e4001e08010c90df9a8801e08001cf01c1ec8118d6e8f401b277af98029404a680028e0801e2b07f58c802e28888800080329f800460800b5715aac4801e167df0000c196e180054100017509ec10801a45134c0010,
  0x1b3234000e022ce800462a5b44004e09975000480c19200006080f44b00015c805c63a7a4007808000ef07f51c80181355cc01f032d8f4063e0803ffd0096e08042080334100067480041dc58c005606db58001c2680b000c00801d9501e81081144fff380002080bbed00139480101000d4001a0800fa70227b080ae087d6c000c082661b0001f4801e0800a7f008840801c03d548003e080015170caec801c06ee8c00360ed01800d808039eb0035b8802a6ceae40020080060d21797c8024080374f018d24802e33ca8000140804b0d000958805a082306b0001b4801e0a6b3c9000008805e080046908007cd0040a500140bfa940150080074b01416480ba0819907000190866a0804ea100246c8150074a0c002009365c002201db680068058b98003408001c10cf6c0803e0800ef905d244801e080fbe300311880280991017000018802a,
  0x801549003c0c80260802ac5051560805a01ce2c001c080063d012e1c8018492f54006008024af04f4ac81228e6e8000368e04840040202b6c02360b472802b808030a9012ef8835408010fd3974308028080008333aec08032080268301d654809409f9fc003c8ccc4c003608000c5080017509cc3100260b8bc5500000480be0800a85001f0880068acd44000608001c104ef9080240480a8002c056dd0004c108768001e06660c000e0801b31055ca0808a06eb640024a2f494007c0807c93000f54800608007b5022680800c0309a8006806f71801da0a437400e2080074f21006082a8081a85d00149081b4080494500052880d408044a10232c080e8082e96d000270810a56aeb400122f43c800700831a6300025880120ee92c0018080020911f6c4808a0800fd90696908048080005308000a31abf21001e080263500abb480563f9298002a9171d40058,
  0x829de30006ac824c08012bf056c84824c7741f4013266dfb800c406f630002a0804f85027f6c80a808032cf008cdc81d601cde0001c061668007e0804ab102a12c801808033eb002e74800c080035b0049d4801e0800119010248804a0807bfd00b1c4802808001e704efcc805008000e5057af4809a095df0000206296c00401f029c002c01f89400a60286f800120ee71c000620b038000c080011500ff0080141d9b8801ec080266f008b0080640802911000b288038080847700c898802808040eb001398802008113dd004498836002330804aa0801aa7004b1c8028085a0f10000fc805a72f2a0003608027e3001d1c801e3750d800303b9c28005a080229f0069b4801803759c003c292ecc0006080f1fd0000f0800202be04006a027e580020c47228001c0801afb0040e0805a080649f0050ac805608038330035008006082b6db0000dc8004,
  0xbccbac0016080037701bbd0801a0802f0b0240a4803008026ef011e9c802211fc580026080078d5fe18c80a80801c33031b5c80480802fed0031c4801e0830443000190802adc2ca40034043b54002c080050b0208f48006191e90001808003a10f41c0804248a22c00104dc4fc0002045208001005e45800062beffc00500a42e400d007869c03440802c770007c4801e049a3800720627d4003a08026d504e390828808000b302ac0081e608002a508004e1009c3d000808290cf000214800cbd313c0046080010d080051b024481008651d74400369e5738004608004c101488c806c083871d0001a480020363e00034080524300ce5880141049900018080010121ad60805a0801ecb001444800a038aa800749dbaf0007c0849267000468802c020720000621943400040b9d54000226ee9800060801eef00cb0c8096083d91500055080a2,
  0x1d783800ac04d4c000386446b00016049aac01f20800b23104f40800e0801b910034c4800a5c3a90002008026050043708018080033585f5e08006c7a89c002e0731b8004a08005b30fc86c803008144e90000bc80944e3e64005001c73c0040080efc3000d8c800e080a1c500be60802a080011b109e7485860800049080022d04518101b81ab3d000a81cd5c0001e029d1c001608000b37cc0c88024080006b0662108020037f30008a0801b3b000ab4801e08002f500668080c00317000030087b0790000a0802808004a329adb0807821a020001208008830182ac804208046e500d3388056020d8c001208011c30d2f988022151614000608030d1000af8802a1f10940026074998002a3cb194005a08e3ad700005080cc62561800d008000950900a8812008015412cc83881da0800133080021d038d6d02700800b1b001c2c82d00801d5d02202c8048294bf4005c,
  0x953e5d000030803890bd80001008003a17165208090200ac0002a08000f1084c2480183a3b2400260814bb10000b0810e01cab40070039e1c02229a0fb00140b256b0001612ba0c000c080e09f00213c802456fff4006204e220060035cf20000408006fd0eb8a88014c388d0002e019734001e04db68000808006170084b8803a03d554002a07a7c000081000013080004945dd510036080007103dd2c80c636cea801500716480004085cbbd000030802a081718500015c8024028974002c08005512ad66c80ee0852eb50000c08030062ca0004a3426ac00fa3e0dd8005a0800a3d08cb8c804459dd2400940c518400ae0808ef700706881f4176170007e080017f0d622c801c09a3d4002a08002233cd818802c0761300028080277f02568081501a32e0003c337f98008a020064021e,
  0x1ade000e8080139f003e1080320c2a2b50000048006082e625000820803c08027190013d88004d6b2a00014413b480010080085134c4e8808a0810be500033c80e613041800f4502a70008c0800923054338804205d0c40028088a373000024806e84e94800c03c494802c4031a0001b0080067f532960809a08002b301500c80140826b93000374812602625800040a93b00042c312e40006080424302c4608042098724005a080013d080090500c3794030080060d007cf8804208044a1008d84800808d04c002e08024bb005628800208170ff0000dc800a7d0640002008002f9012880807008000470800257090a2103ce7e4ea402ac0c467a1000004815c080321d00213482e60802bf30ab8e88012b9139c001407088c005408114070002fc80460e8f3800080800a3d004a98803a08021f5009e34800208051f502c360802a0802a650225dc803a080551b0003d8803e0be7cc0076,
  0x34a0e80044080103d05ab308046081293b001ddc80140b93b4003c04378c004c080458f00057c80200ba6940030083b02f0000a480700807883006c0c804e08001510eead0800c0800dd3017ef88080080bb2d002c0881c6080010108003b906b575003201d698003024cae80022080232900bdcc8050080d57700036480c6b961b80060081a1cd0005088004087172f0000308056080025703100c817e089db55000078807808017d501b828828408002bd01ba90807e080cd970028dc80b8bc5cbc0006080049301894880200800191019fa8800c080017f080031d0126e10004080009d092a78803e080467b00033480c008002e30083d48030159014001c0296dc000e0d3328009c0800fad001570808208000b505763c800c0815805000b04808a08001a508001af015fc10336039f6c00021ffa300012091f3c000c080110b00548c847e0800c6113360880c60801bd10a9fec801408056830004248012083ed650001c080880f95700008,
  0x71f260005e01df1c01c20802af108466080480800cc71d1a50808c08000b302c94880162a8b8c014c080083303e69c822cbf01e4010845cb64007e0805a3b0062708050408670009a08007eb008c7c8092080092f264008800c0bc3c000520802d49000aec804a080be7f0006888018039cc800120901dcb000014806408a1af500003c80300800d2b4d895c8032037508005a0800c6d03f9ac80062fc338007201cf4c019e081673500014882620825b9b000084825408012b3007fdc8082a5b058002c0800b6f3f928081860800b0300e05c803a0800bcf5f190080a420ead8004608003ad010884807807ca94006807e17c00780a0d74003408104210007bc800846a18c002e069588000812f998002e0800d8b02898c80b0399794001e08091f10001a0802e080025931b1a4804e0805c7d005478801e08001f300d284801a08005cfb6df98843e0800aa906a39c82f2,
  0x8014e3008cb880741000061156c10801c18a0980006080753b000b64805408011d7002064800c17dfcc00a40802429001ef4803a213930002008017c904421084060803d6f001b3c80720808f1d00024082be08157870000b482fc04c4a4000408046d501dfdc8018080021d07b63c805a0efd600008080040f197b70803048be900006081e7150004ac80067a3bb8001c08012fd00432080320285040048080085f001f7c801e74c890003c080123700345880a006ea78003c08008e1032dc081684f0fb0020c47873800cc08152ef000ec0801002c9a0001a01ac84001c027294003c080079d52b4ec809205321800960800529006d6c83d21b81c800de08083b9002f0c807e08039eb034850803008071e1011ed0805e084469b0002f4801e08002f5080051500c67900a239a8e4001e063348004e080a829007b3c813408004934e3f2c801c0800b47007ee4806e02e1600060,
  0x167608001008036f70004f8800c22b1e000a4082fb8d0000888024080008b0e0a1080c0084b3b90000b0800a701844000808003a90e7e8c8030080064900884c80180814b3900052c80240813c750000d4802a03a3400022036c8401a435d92400540800c73055434801e080427300e43080380803d7b001760801c08014e7034a28800808013bb2527188066716f3c000c08002330e43ec8006087b0b5000028806c2cbe70001614501400324897c00028080e4b5006bd08080035a50004008004450be530800c130f68009c02472000b4085db5d00007880aa07af6c002808002871c2f3c81c4080139d001da481b6401d2004c20bdacc00a00801f7b002004801e0872b8300012080245673480062080f8590023e48060081205b002ad480402b1dfc00123cf870000c080051b018fa880500fc3f8003446287000260808d41000ebc8010080065b09e4b48006,
  0x8ef92300003c80d208010692827b0803c0803a6306c9a881ca080170f00145482400802e3f0160dc800a3f5010001e0233c4004203c0f000787a6ac0002040d680003427442803480800fd310ba6880140ee96001860802e5703314c800a08002bd013d408024080001f34df28800e08021a1007de4802e080de3d000780801e596fdc008c0800a7b8e76148046082fdcb000960801808015f7014a3080da0806cb30071248012080e59300287880b40384500028450060004809248d300003080082a22400004649ff800540515d000380282e0000408001990bd9d8835c3442a000165e752c005409c204017a086a77b0000a8802a019a7c03303b112c002c01f594002e0801d5302373080320803d750005148016bb5de0009208112a5000a8480e804ebc400fe5ec3d0001c08009ad2436d88020044d98000625c9fc002a,
  0x803e5700053480380852c37000064801c0b4d44001e035b0800362976fc001426ee8c001e080166f0014a88034882d800038080033711279080041df9b8000e09f0ac000406d6d400aa082c345000250808e0db2ac00c2365770000408066eb001968801e082ed5d0001bc80308428440048080d26100234c801e08004b108928080920805c0500078481aa02c31800100800823122988801408093dd0017c0810e415fb4019219958000a808052b102a0d08046398dfc003608002a5016188806e086ad400902037c40360080cae5001994802e08003732c47e0802408004fd005dd880140826167000d30801c0800b1521295880061518840036055e0000320803995000dc4801c08009715d645c806c0437dc000e0807b7100cef08030080089f16b110800a28a58c003608000a3062310809c223f08006e13711c00582d02dc000c,
  0x6bc7640174045d9c00cc0800a99002e84800c746a94007050d45c00320800a9700205080ca727ecc024e023ec000286901b00024080031d0576488072080432500fc0c8068080510b00250c801608263cf0000788066079d9400b603437000a83179c0012a0800ae5018114803006975c009c1602e40006304788006e0415dc001e080040700f190800c08015d70012c88052081297f00014481140806a67004bb4821c02448c00301c037400aeb161980014080035b011dd08046d1b92c00200807fb50092e48136d3ae38011c080031d14f240828c154a280026081f76900011c8004080819d001c8c801a080063d009520800c050d9800300889c810000b880400202080014924b80003c1d07e800a208003e5083fb4806c25206400060800d3f00b2a080160873c1900003c807a2a1e4000660800d8774c74c83ac,
  0x843def0004e0804a08245830000ec802808009fd21ee8c8026033d10000c199f48007e20da4c006a08165bf000eb880b008043af0463488004080267b0598e0802c08886450000e880d6082990900006c816e080020908003a90276c1000eb8d4bc002a4e0a10003c0810f570000e88010080c685001c9880300800f6b011d48803c0e292000060b781c00740807507019a8c810e080c2cf00023081ae904f5c002c0800e8716a4748058178d64018208008ad0024588154080093500ccc0809226e93c00900cf7f400ca08002e703f22881c40802fb3000860815406e5980012041eec0020080078d01173480840dc2f4002e080007f811f5080120800e950027cc8014085ef8b0000a480100805f110046bc8030081d7f7000324803808055c900268c8084d0118c00966d17800052080004f0ad78482f6080166d015c70801c08005ab0eb278801a12cf44006003ef6c0064159a140098,
  0x8018491cc21880021a3aec00224bca20006e768f34002408014b70016948022080de6d000198801a08000c1188e548004080037703a5e4800608231c5000c30802a08004450ac7f4801e0802c930008a080060800dbd03965480322a84d0001621f69c000e08a8b350000b8802e080062f2e8eac802a0203e800120808a35001be480443edf04002e182250009c08004e1055668827608001fd01f0a480fc49d4e4031e0805afd001f68821c080e9b9003a20800c42ab48018c3cd2300020066df000220823575000894804a165f88004217e234001e080b213000178801205692400249fa55c0048a73bcc000408003df204ec480084efcd40006d818f8003c08002f50068c08006080348100f79c8004238f44005602c180006404a658002417f7f0002009b6aa9000010810608011f5000ccc81a40801ad50297cc8554ca62ec000a,
  0x81058f0009b0802a0804e850003a4801e6bd3a00012095321b00001480780e77840058080132701dc94802008001990174bc812438cde4022866b13c003c5dfb1c00500c068fb0000048024490da4000a200000797e2d0803e056714002e081710d0011288006080332b00426c8044080904f0018d4815a080026909bbb08066080011501539c8014080613900170c804e1205e00042087c92100014c8012080016108aba8801c08000a30c8280800e080025708004a900e5cd004604d118001828c368002408502b5000060801aa70044008a6abe0800342d4830007879a04000e008000e3080010d44a80102f409daa80516d1b0cc001c08008f9086484801808020ed0af86c805a1016100012022d4c0012080157d057fa8803c01d3d00036080188f002f7c801218000110e5f80800608007c949f2e480380800f6b00b04480d0092ab6d00000c802008113ab004a44801008002f901b1d4804e,
  0x800e1d0448788078080d1710072088030095405d00002880040d092000084e037000604bf0d0000617676400420966400034d59108003e2aa3ac00400803b7b0009b480420457f800380800abd1684d881fc0800f47063bd0836608b224018c481d9400500823b490008ec80302b655c006c08002d700664480280800d8700477c8020d59ff400a20801b47002d2080420804bcb02b0fc802803a854001e0800d3f00519080080804a8f000c40809cb440580012113ee40100505fec004814db4c0032080bc4100041080700801cf303ecd0802625a8b40016040db80008081b5c3001018806c22cb100052b35614000e0800cc7007270802408f408000c98ac70000a08006550150fc80a809845400e6119c2000460800035080050b0a0e9d00e60289d8019e57cbe402980800b9b3b564480ae65cdc00008,
  0x12c5f80010080044f4165f8802409e3d0001408000e3027de8803008002c5a016188010087f3c90000a880480804eb501de98804e0800eed05d7d4804208138eb00118880da08e70c001c08005db0411cc80a48fafbc001e080a05700186880780803f3b0010488012028a84003a0800305033540815c24e4780006080206905d6cc80561ac750000a0811b15000ec4801e0805afb000780800e7d83940058080071f17d68480320212b006e80803551038b808080968080000a0c0114005608406db0000408018081f7c90000708072260a74006c0e423c009408119330000e4809008a179100009c8002075ad8005807ea9800320800cb508a014808459b4bc00180b9cfc00060800277022f30805a0806ff5000254801e3c2a400012110624000a112518000208018eb10ba24802e080143b000bb88030080067f137778802428b600000808314c3000350803c,
  0x15564c0080080285b00cea480fa33b7d80192108c8400200804c0f017cbc801c083931f000054806c083454f000294803004f4c4001883c4cc02469f82f804560802135001cbc8006081c5490002d08050531d300090080016701b9b08018080195b01f780805a09e89c005490e68400760801b5500aa2880140800133080013d0a393100120c16e400040801d710696fc808c080fc59000ebc8012080e3c9000118801c11ce50001421c158001808008a5026b78801e080cbd7002054806c0845b6300008c800c0806f2f00efbc809c081f90d00052480420800bb900b4708100080215b0013b080bc211d4800220800821001f74809c0800d85046efc803c3951e4002408023d50088bc829a0800097080e0880080805a010003b880061e99140006080491901c16080121638c400362168b000120800065157bc4806c090d54f00001c80de0e9f4804ea2868e4007e3c61980008,
  0x801b9d0d239c806808000e9010b64802203c330001a01a11400100822f9f0001d480cc1f1d54005a08de12d000030801e08002330092ac80de080295d00061881100802755001808844e7f077c034408042f100051480ee4d068800f60801993006b048006081d1c1000f00802a01c704000808045a300067c801801badc007208000e3025e088004514380000620364c002a08001bb080051701ed2100020800fe900437c802a08314bf00050880283bb3080024837cf0003201a7d4001e0536b0009a22760400a810956c00a25c3bf800e607ed0c04542cd0540044080a31f000c4480de08321190005b08034080028100f4f88078080058f004878801a0800cf1600dc481f208016e1006b20801e080144d081b24804808002b3164dec8070130314001a0690400078093cb4d000010800a080074b16068c80980800139080046901e85d0004080038f0429cc800608024fb0f74b88066,
  0x8a2c2f000078803008039ef00c6a88048080135d0d5e588020025e88002408010bb004610800ca99f48009a081831f00027c80cc1ff4f400060802fe703dbc0801e085e4f900009c803808012710046dc80a816050403d808139970004e48010080a10f00e45480029656900028080007f021660801808000c108005a701afd1001209b96400300800dff026cdc80140a09465000014807c2dec64000619a6400050081dfa5000820807c080fcfb000b2880065ca7ec0008080e1fd001ef480461eed0000b42ada5800f008225430000a8800208003cb11f224805e0804115022a58803602469c00560802ea309dbe080640802593066d3880380800167b4863880180413080042080101f021494815608249950011d884800d1dc802b808b2199000028801e08029690013248064081e7eb00012c80087c8fdc000408000131a5fd48012042018003e0694fc0046080f3c100033080260873ac0040,
  0x8001cd0526208002080add5005f44801c57132c002a08077cf000e70802608038e3003304800405de7c007208000ad0954a8801808021c71131a8802a0813e9b00054c87c40809f6100154c80460800551004800821208097c300e80c8006074bf000520801835011f1c801e8b9a70000202bd84000a0f9d38001a0534c400e208067df001260802c0824679000088800408008830c1f80800c183d3800320cf154003a04e030000208019cf00592c801e083befd000290806a0816f9d000ce48078085102b00003c806e082a7df0005f08036087437700013c809a21015000fc080025f080027702e51903140858d0058c08054f7006d0880069f58a40018080062f06fd448002080298300651880360920240010083627500012c800208012b300b308801c044070000e081386b00037c8076025cc800200814ddd000428800a26d54c005a0800aed02a240801a3355f400de081c24f0015508094,
  0x86354400e008413c30000ac80107b537c04580801ad5001ccc81f2080031d00741881260803d2100169c80940804a7d00135c81340800e95001acc80120801c8d000f68802808003a907fcf88002039454010c0800b930036b4805084b1dc001001eabc0026080002b1e9eb081180801c8b1a8c20800c080e7fb0005888006040074004408c523700002c80100800f5342b13c800e1577d8005203564c0018c9fa7400360800fd9114be880a4080b1d3001cd0812c08003e5471e3880a6088c4a700009c80e6280cc000160907f3300003c82dc08005bf041a5483daba08780018020b58000a08011a503ae24802a0598b000d2080fe8f00015c801a0803b0300b108801e01b97c003a0800089055458802c02bdf00042080051b01b88480485f2f1c008208ccb03000078800c080023b30e280803c0800a13694c08809808008ad002678805a0800ce300c4ac804269cb200054080037706b948804c,
  0xcbcd8d000004804208024170007a8800a1c8e640018aae674003208000b3a45750806008c6f8f0000508004dc1598001a080009703dc34801c0801ec70121bc807a0800647006f6880120acff400820800c61008460803e080cf6d0063c4804e0e47580024080060d0fe180804c08000e9080010d033a6900a40c78e0042408e86e50000188092080ae6b003c6480e413cfac0246080002f26e1208036127bbc0022080382105d870801a0800de500131c80100802dd3000924803008008156415ec800608004fd5cfc708018080008908000fb023f41006609a34401220802849002d50803a08000534b1f14800c081bb830000b48054223f14007e0800805003c008008080ca0700035080280b232000060803b81010ee4802408079d50002948014080b82b00067c80b8132804001a0bc48000900f60a00036080201100088c800401ebac00660803f3d012ba0800e9f7924004c4fe24c00a821141c0030,
  0x2f66b800600802ecd004ed8803208075a700cf648108113bfc003407d334000208096cb000178800c0800d3f1d2c9080460633240044030ea403840bbc53f000004819206a4b0015c0801a2f06da68810203f64c0036080020b1117a881fe023a340012056d080010080018501f038803208007bb004384800408128a1000cfc809c74e0d4000c0832e6d0000b480020591880016157704003618261000540e5698003808008e10198c88046080c4bb003c5480180226ec005a04fde800780800bcf001998809604f74c00420232380032080155f13bd3c802e5eb97800a869835800140800a7500337081fc080006b219198858a8ea89c00f40806db7000ef4802005a91c0006c485b0002208036bb00087c80724d4948007e0800455673ecc80380849c5d0002bc800c0800161908ccc80520800e950018c080180803e650219f0801a,
  0x80004f080009d07968100140800dff0030e8801610964400b60815d45001340800608004d5072c2c806c268a4400dc28c0ec00f0080191b001ddc8122087e000042080ca69007a54804c0801acf056784802003667c000a080184d021030809e080052901b544857608697c900003881300441180020267238001c080048124c150808408703e50000d8804408007cf790000801c080085f9fd3c880080800b1502f72880485b6af8000a08002d70ea27c802a0803e29001bc08152308fcc001604cb90000c080d081003e8880b08b97c800f02b7b180004080008b08000e3036ed100780808eaf0004e080060809b1d00981c80180800823053bbc8080c3de14001e6a0fa8007608f734500003c821e0800581035900851a291f0c00cc087529f000114801a0853635000100805ea800e4003812a03c00062e4798004e080a5c5005ddc804c08002a1041bbc800c0801c8d035124805025d744003a,
  0x53f85c00320806ddb01d248801e1cf43c008e08027c5014a90821208091d9001f9c814e01b8d0001a39b7d4004c081b01f0000b4804e0801777000a98802c398210005808011c53fc000803c1c351800d214139c028404c114000408000c5014124802c0800a4918487480100827cbb0000fc800e08014e7000c4080661e81140024154b0400120805683000f9880780f8ab800107c5dc800860800b6f13a56c809608129fb000340801e8a608c014a0802a6d000df081e008013f905a0708016070404003008001076d811480180359dc00ba082ec2d000900801e08063d90037a4800682e738006208017c901ec34800a0800df308b6e080240c18d8055415fdf000340802b4b00da58807408000bf34f3a080580800dd501c170802c022b58001c0800a3d005460802a235e3c0048082e20b0000548006080152500a23080500800293012430801c149958000c,
  0x8007bb00314c8012722cc80090072b48001c08157190000f0804a259e94005408018c1008474804c026eec004208000e9890d78820a080276b016dac817008d3c4003a155790002c08000b56da018821a41a65400e003b014024a3ac2300078194a6000300801a230113408002102d5400c015fa1c000a0826305001008800208016cf00609480b408105cd00118c800605e97000220e5a7c009e0813481003a3080d8080109300f08080043dc758000608001151695fc804208001a51d3688802c45a810007008062d7006270823a080075100344480900de72c00a8590f1c0062028f28002808004090820c8858a045e1400100804cfd0206f4800e080065b3c03388054080d141006140804e080003dc24ee480220800ce30530a0804e080377f000684801479031c007e5436e0000c3a491800546fd5e0000a3681240030,
  0x801c190dbf98801c08015112a3a50803c08001a508002cf010c990008991ec80006024b5400180807aed00c9c4802808006851bdeb4803e01a54000a80c2930019622416c007408129070021ac805209104b9000018809c08000b3017b80813a080504500046c80109f726c00ec0ae21402d056d4dc000a08000719a1b20801e06e784001208004d568a000801a03f644004608028bb011c408032733a3c00d608006410061508042b228f4000c0801369005f648014080371b02015c8036040c00001c8497380062080227f0c8bcc803408060790030b4819a080fe6900161880c408005770103e084e214ca7c017201d0e8004808039a1001248800c09dc50006c0631c8005a08041930005dc802ca0a74c001257caa8000ac3a4ac004208057ef003ab0803cdbac08002004463800b808025ab0023588044083140004255f73c0048,
  0x8e62c006c02c4cc00240805945000bdc8006080144504a1c080260444f40042100006b236e30801e0c86c1f000004808409ca6bd000014809a08018c10293288018082626d0001c8803c0819a0b0001b08092080019108001b100a2ad001805ac3400de0800397086ec082d4082dafd0003a881ac0800745006740803a0800a1f07c3bc802c12c88c01f808007ed1206d480e20800e17001440803c080900d00a338803003b898004e08001cf1d3db48026a42280009a0800f4305ef2c8024080012505a024802c26f8240046080010f045ea08044080026500e0388034080006b07a73080127fd58c00120804919001c68803e082c7f50001f48004081bf8b00174c802c0481f400660800e4b114f40808a0801271019dcc817208001d3294b58801808022f700523881f40800a3d72d61081ae080618700033c81560800b2d02f68880140809f530002008018080a0fd00367080520800cf100297c800e02c9300060085244100005081900800fb500b4f080d4,
  0x5204b800960804c930022ec800e09103ed0000108004128958003e0802e850035d4801209faa8000a03416400360809c110001c881640808d0100058080f408006bb03016881707dcd28001c080a80b000180800e0803b210013b48034080044f0144cc802408bff9900003c813e027eb8004208002d70186fc8146080088302d02882ca07921c013208006cd9c9f50807c258a38001814bcc8001a6b926c00120801bbf01ae108012080030508006d3009f75000c91561400c608007db029ab8801e083a9f100006480dc0802f45000fb480180394bc0044080020908005ad006f8d002403627400067f6eb80010080dabd001ab88012080009d02c4e4807e0800cfb223c08802408004ff172e6083660804339013efc8098081c0c3000b9c804cc3360c007803b76c00900801e071312d483d20800137016f08806e08047830014b480480d77c400d2156448002a27d18c00360dcaf8002e,
  0x8002cf005f648212067f480048080276d0d1c78806a0800dc90014ac80180817e8700017480241101cc00ec3668b4000a0836adb00009081dc080015108001f30e5679007c0800a1f042b40800e080059505311c800a08085630007b0803e02e32401600804c150015fc818608017a500262880840de3c0002c0800871664df880341bdc8000a407d228001c08011054833008038080beb500a8b080d801e020007e2b8d4c00840800df306be4c83581e132c011a0323e80012080083f006ec4800e0a8488004207282400c00800e6b00193c80189098140006081573d000758804009cee8006e051a9c006a0800821be8c78813408014a1122ae080f6080b7d3000164800a080b68300156080e4019f0800fc08016d90028e0827012b940002005aa0000ca2673b4005a036648001a0bde5400fc0ad41c00de0272b000f03c72d0001c,
  0x2492800ac59cbe0004402e5b8000a03aaac000e05b4f80046080002f178a1c80720800e87008fb8803e0813d2d0000dc828e01d62000d6082aedd00015c8348042da40020080040f005d5c80484fa7bc004c0802a4f0b981480061435b0006c08003f57cb67880320816e9b000efc81a20804bad018ab08108080321d00072080a408024af0026f880242910b000b2080895700090c801208000f1088c988026080819d001dbc803407989c0036080247d037b788008329e280052019f2c00260351c80012080011539e374806c0c24dff000004802e34c110004a08028bd002194807c08000df397f1480da086dd001fc080187f0049c8828e0ac183500000c8006065d90002a08051df005ba4802c08044230012ec801e08092b9000f58808a12dc24009601cec800a2080685d007d24803608039bf01f82880520a0e24001e080e3230035e8807a080021da999c48094,
  0x80247f002080802204aae400081d7a84001eb04c70001c028a28002608080ab0038b4802808000f1080010d25887d021208200b3000a1880162b09bc002a0874f41000048807808003d1012fd8803e0a6214000608003d708004e1006401003c02c768000a02f2ec0044080694f00091c81ce080004914131080aebddb7c00d655b198010a01d744034208caa330000708028080013900c5a080840843d1b0001688008080b4e5000d18808408000df11d8c08016080b63900089480028110700046080069d9ff6fc807e3e4108005a08001cf02e89c80cc08003e503e1e48026147c70001698b0bc00143e3e34001808027190332cc80a6175ce00204080024b0085988168080010d7b26b880bc0242b004420800ae50aa01c800c01f464001808179e100018c804a08020ed000850802a025e7c0018171cd400120c8e18008228601400080800517039d3c801e,
  0x48c7400400800ae707866c80120801d39007860801e08015430011ac807e0811ecd0014e8806e03538400beadbe300146080012500cebc802408002835b4b7c8078d9dfb4001c0804f3f023004809c257e4400a44721cc0052080002b08001251cd6d1002643984401ec087b0970000dc80e40801b591d5f1c81600802a13007ecc804434b4240010097617f00000c80140801e0704a1d4806405226c001a03fdb8004005437800ae08095b10084b4811a08038c5000618806e096d34006408057a90007bc8002080006d02354080100805bfd0127e080561800011adc824803a0f390001e008004490036c0836608045f7000774801408000e302096c802408088930027f4802e080094d004cf88116080009513a8ac801001f47c003860c08c007e0252b0005e01a66400c60800053031818804408006c5470360818a0801a7d00cbc4801e0dca100078543ea000324ac14c007e,
  0xc76d480058087a97d0000d88066080014b0a9b3c802008001c908008ad007c1d00e8d1076c00ba0315d800c008001f715ffa883540801c090182d080620810cd50004ac804e0800259052030800c31ec8800120800e270022c4803002834c0046080146b2999e8801a1066dc001e082ba8f0005d8800408000e50800347028ad10024080152500c88880920803a27000d34802ab56f70000a0800649329f9480020804679023738803002c048010e080502900031481480827f5f00021c80c201eaa800100767280062072acc002a080080500a550801c1fb258015e1be1d400dc08006bb004c8c80024287e000580284d0001e27a8cc052408116e70000ec80060816b1d000320805a0a3714005e08078830003f080420b56bc004e080025100a290802c080074b0022e88016080017f00b76c801a033ab8008a8536b4002e0cafc8001404fdc0006c15cb080012,
  0x283f1800e808001af00ca08815e079784023e023e20026608031ff00734c80d60801db301555880505771480028080043f004788800604326c004208126f7000138802c080049d003dd0804c0a19880062b616ac000608002590a7ac880280831fed0005e8801a0801bbf01d53c81ea0800e213ae8d080440b66539000008803c0800b9b156970803c028b08007608024d900272480c8024f2c005e08000710eaa208078080443f0024f080b00802443007d5080e40800e3b01445883d60800509c55224803e081a0c500022080100800161010740801a567d3c004c0390e4001e08006ad01ebb88032081fd3f00010480be0c046800e60800a7f290b6c80d008003370471cc805653f9c00054080132d065af880280895c330000188078084fbd90001988036080065b01c824804e08005b3024450808608011150028f4801e106dd80364080003d08001eb0c0841003806235000840800095025198800408000650968408074,
  0x86444d000228800e030cac00420804e35021d8880781e7a9800ea0849f5d0001e4802a08027550085908010d2843000840814111000ee88030039288000208beaad0000a4802e08068ff0123d8802c94367000b2080036d8cf58c80e408256c00980800e2100c6ac805804fcec01081d1594007a0802ec101a4e0805a0800cb9074dd480042f33940056082ace500035883100800ae703eef8802c1e6d40011e0886ec00b608151e50001b8805e0800551011e44800e241340007208054b3014c5c80ca9e137800180800025151f9880a21370040122023b90007603bfac00aa0803ab7001970801008514850001b080cc08043a500073880f07a6c580018217cc80032d3f76c006c08000f15d7a8c801895ba4400301182dc000a080025708003a100bc59003808067e50009688022080026548f57c805013552c001e0836e03000478805a829904007e,
  0x2cd90002408019150212e88062095554300001c800c07ba24001e08238c10008508012080ae9d00022480a2081f9510002c880220804bf1009c3c8018085b76f00005480440806343000514802208002f50c6ca88086080184d0a7a04800c0951dc001805e66c007808036590006ac802e0800a210402188002041b9c002e043d8800680816411002ae880100843fa50000d880022e88bc00042558c4000804bbd400425c8ad801b008852fd0000c88372ced7c4001e08000c703483880a0057c4800b6081857b00019c83a84e1204000a08000b51329788054634740005a8b14e4006c0800e59017fdc80020801af3025630800608004bd038d4c8022749ee000600800011564960802a022cd40012181758000e080c9d90010dc8010b919b400300a393ff00000c800e080008908006fd02edf1001208022ed04450c801808028c1080ef4837811e4e402aa08007bb9843488018,
  0x80028d08002e7007a05004a734960001c08029110169688048080202700136880440834da100005080340263e8000604404c002047efdc00be08000593dcb6080322f3dd4004e0b6ae0001e08006d3005d1480288ae4fc003606133800200750b8006401b42000da08004fd00574c8114080013901378c825e05790803ba37e70c014a08010873d3b80800c7bd478000a08027530d1b14802c01a6b400240202240094629fac001a08085e1005218806c08020ff025e80803a08000e929a66c806c257b2c002408001910d4064800608006851555e0801e0803c8500b7fc802a080003d31f590801e08431f3000054803c02580c00420490c800023dc354001608001670539e8803008002f90135d8802a0810345002dfc801283f4f000cc0801675075ac8800e1309dc004621b3100138082f3570001e08540080004f080006d046861022e81ac5c00ba,
  0x3caf680002645e9c00909a3504000608000a701dd0880a25337640028bb041c00140800a3d009d3c86fc40b62c003601a9f80024080008b01a3b08072080bee700016c802e02f490002c756008000608011c300463c80280800647008d54809008042c501d19c803c08138c700147c8042080040f8f0ac080d20802afb0025bc801206f438002c080dfb500106080960800aab0020a4802808011fb00492c804416673c000c08001fd43a764802a1a0a1000580280800056081ccd90005fc8004080ae610018cc8024080abc500039c8084080143b162a7480440817aef0003dc802408050b7001fb4803008047ed00c6ec80160689a00044035378000ad9d70c002404f62c00660802429007ad0806202ca4400880609240126359cd00048069b4003380269500036080018d0afd24800408089db00654c803c080831b00daf480c8080080fa106d483d0,
  0x8013570086588002088772d00001c801008000c104697480440812c2f00016c80360800623010340803a01af7c002c080016f8ad01c80580800083080009506b34d00d2080b40d00ace080f203a3940268080003b18cb1c803e3ba1d0000c266eb8002802a16800143cbce000640801e0102ad68806012cbb8012208054550320148130080022d103c8c805408012cd000e34800603270000aa08002e32a1c0c80240cf10c00221c4820003608015d70012cc8066dc2dc800f202334400d2030920001003b94000380d6fd0007e08004eb00832c818a0812f7700054081460800e176ccb2c80ae0807c19001cb882d48a9930001a5ce97c006a0805a29004308801e084ef350001a4808a0806ca10004c88228080067f0145c8800c08000a7080021d052fb100260804ecd02bc64801213c700001608002510f29048048080048110fe248074080ce6500022c80ac080033504581c8032c99320001c,
  0x800cf7001710805005f270001208000e50b266c811408024b5000d7c835e0801ff304c158801208001a501830c800e0832a31000328802a107e84003a080032b2081a0800803089000340800641039318802427dfe0003804513000dc01cc08015c33858001c864b8d0025a0806bbd00ea7480300418c4002888a934000e163610007802e780000a717e7c004263a6f80042080184d0071c48032080006b08000c515f501001e040f0400a608071510065b8807201a49c00c20804be9007310815a080d489001074808c0800d1f21c41c80308121dc004808257230002a48022608af0003c08014b7214038800c49188000c808002230356b08028212be0018e04b9bc00ca08001f71001d080f00fb6d0000c081679300028880ba14736c00ce38bce800e4080029500a8a0806c0813af50001b8826e14cd54012812d2940022,
  0x8053630091cc804608004fd02d28880600346c80014080003b08000f10b620100721ce6c4009041caec00249a2de4002a7c51a00064402978000814f5b8005a2c623c00a61afd1803ec08001eb26f7708244179f88000c080092f360510801408003b900ae388064080044f0079e08014094fb4b000028803a0d1e44003603b928006e0fcf14005808051c1000bf4804e808710009c068a480008631df8002409235870000208060080b6a5000220803c080041b003f88801809bb047000008815a081ea9d00008481324be6a0001808000ad0226b0801805c2800050177da0002a08017b3019c6c800c01c2c400420a6bb00154084c9790001388092080c21100658c82760801b4f005d88824045a44800162ca41400021e0b08002e08003fb07fcec801e0800ffd02e3b0801807af4000380804c61009a10800c6a5ea80034,
  0x802c350007a480420c20280008080067f01082880102cca7800320800a7b0c059c800c0807ba9003b74802a168d5800520801bd100365480504f1054001c04f944001e080009708000fb3d6141034a0804109000f4c80cc1de79c0172080214100ecd0808608b776700003482aa2ce3b0000e089e640084080013302ca4c801e08012b9308b3080700801a2f183c3080aa07495c00b218000050800101b28e590044081d8cf000110804608021fb000e0480060806b95001788801e0802b31000ef4802c080014b017bac8016080094f29dfd8802c0800cb337e02080360803835004ce4803c0cad54004802d1f4004608246dd0001e080960801675222cfc80120800b2d0014d080420401f4062a08032cb0013988132570aec00a40bd0ac007603e3a0014a082c4400300812e050001448048037adc000208136f9000418801e0800551482404800c0800dd501f8f4803a1019d0007a9090040054,
  0x825e410000648016080637f0013e080480800029068430803c0319f80026080163302221c8010080049302af3c804a10000177d0d08800c08009eb00d3008136080582b00033c801a0806dcd0006e0804836d3d002aa0804291000d8c80aa0800209019ee88204080024b080037300dca100f008008ef0a564081f205681c000408023c50c1974800c08003c700824480300807c670011dc80320803085004be8801210ff04003611bb08000454d3e000180803cb5002430801e2769b4005a08098870060c080060805189007c148072465ed00032080e3fb0003a48028080a07500645c80020802f75023bd88006039bfc00280df9bc0086080036d019bd08042080040720a56c801802101c009a08000e901f668811a04f68c01526e8a90020ebf6b2c044a3d6d40004e080101f002904808a1511d000204de6d0003a080166f0a8e64802c0babb400120d71e000a808018b30177b0800a,
  0x80020900a96880560802735010c4c805a080191b005be880460802e3f021b6481162a487000780803a5b000a4083160d055401400cda2c00be0818df700019881100802e7f008bb880180803b2d000808807e2dd654002e080374f001d108032080b14d0032b480460800a75002580806608027c1012e348050103184003008000df013b1480520803b39003db080120801147010af48018080050b0459548012085d69d000048800229519c011e0880b4b000168803c0a28a000440aa64800660800ae500323c80ca5069880020080235302c0988010703fc8002038ad180034083b33b00057080240801dd7002148803001c99803ba045834026a080003b03fc008032d3c8a4005408009a93eaa24807c1da2ac00560800e95029dd0807e024be400a802b2ec00f008001b13099dc802ed3c938001a080409100085c802a080bc23002b4080300325a000c60506ec0084,
  0x8023c900085c800a5066d001040240b80322028ecc024208026650fdc0080483cd010001c163b1800a41be750001008000f16b20b08018080159700d1a0802408083e9001608802a540654001a080017500e110809c080038b013798803a08038c5009804806c081169f0015cc808a0804d5100049880180c8cb8003e09cd340060046c94007c0800a7f14ccdc8014042f94000a4d8d88004401e310001c9c6eb800020454f40060080da1d0017ec80641dd3240176080c07d0018e0816608006a100b70c803208002bd5ef1f0822608003c70eedf482061e98d8025009076800780593580014045a60004e09a20e100001c80100825fb1000204805608000c7080033504daf900360bb894001008014b70c7e84806e02e450003a55c974005001c754005e08018d1028380803c07ccf8001e0800503054b34803c08002950072cc8006,
  0xa6dac001806ef94000c05e254003008004cf520d04802c08012b901584480480802a7301ce8c800403d7dc002a01b3f0008008003fb361c1080403e39d001880337600004080101f0022f8801817b1b8004809943800ba080363501a07c80540801fb5001fec8030082aeed00009c8110080889100e824824a536268000803dad80016082666b0000b480d20800083026d18805085a138012632d014011429101c00580800239080f94800203b38000047a3328002615e5f400242e3e9403940800e350294cc804a7a2b6800044a29200012080005308000d33d42bd41bc096fabf0000248012080001d3ff42080500640c0002e0801dc50010bc800208a95c10000a0803408010e7001fc8805a080064d17d3e4812c0800a1f015954807a08372800465fea34019abc5a1801800832ef300071880180803e090008788006149a44000c,
  0x805e850004b8803c080141b2534f080661f8fd40024907004001c08022e500162c800e0801ba7072658800c3b5cf0004608001f703b72480c80802b4f000ddc82c40805e1b00293c847a08004490143d88022080022d0442a4802a080041904bde0805a10878c003c3f2d9c0012080715f000c908080080349d000eb0802808003df32d480800e08015cd000fac801e0800bc30014688040547968009008003fb01636880f6c8a0840056080015100c5508006081756d00265c802a1c5c70001c029568002aac94ac00d808026dd000c0c800208010f100299080ee08002230d15d48014097e7c002e059bb001d0043250018c0803d2d0156e882c4081dec10001d081c208040a900109480160c450000bc0a00933000008801c080da230002d08002aa9adc001c0800eb900120c80540252e4001a08085cd0001b8803a08010a5107c04807e2926c8001e08013ff002d8480720881f3b0000d88006,
  0x800509012ad080d0593f10005a025df40044086f0170001f4807c93bff400260800fef0030b0803c0807f790003b880280809a0f002b68800808246cd000398800c22a98000420890e2900001c800a05c8980050050db800340800029126420805c0801a890b2e288030080135d01b0f88064100001d0ed300807808000e508002c503ae3101d4085a8cb00004886960804e950036e4804a04061800040802f0901b360805a080b17f00018c80305c4fcc00320800bdd0014788046080007145a434805a0801d210008e880023f91b4000c083e7e900005c806a835e780020080429d005f988012027f74000c03bb1c0066045250004208b6d110000148054162f2c003a0800ac1002bb080301d5bf00012315b1c002c0804dfb0005d4801e09cbd8001c5b73400002c2759c000608002d75ab2d0801e080079d0022ac80ae080b98d0026c880d00840d6300007880780800abd5a77888020,
  0x8006a30a2be8802605c8c400c408034af001efc8074080aa390001f4810e080020b175390805e055a4c00b4080b70d0081b480240801ad51cc62c800e080144d013a188090b06ea8003c02207000224677b400a80800d4f03f5ac8116080066509d9108010080025908c970804e592c8c0138080109304f02c82e80800fd3003aa480147f13d4002808000f1031884803c08092d50098ac80740800191080051501f60d0012573958002a086319d0001dc84000b8f8c003608018c70e4e888014c6f170003009e89000166f8904003e52b148005a3cd07c006004a07400a870337c0046080574d0018a8801808010c14fc9f880140826d050003408010080648d016320801a3b2f6c001c9fb54400260809c2b0007a8802218749400264a838800940800059080015147af910216080046300ab0c81d4093a19d00000c8116030c5001f608000a708007c301c3d502400800469031fbc801a,
  0x800425032c8c8042080138b008e18800608002e7009d6c800408962ef0000e4800e0aef73f000008802a02edec00e40552a400e21cab6800aa094e11d00001c8090080ae4d0005d4801807a5b4001c0800d3d244794801822e54c0024080009702c22c8002080560f001b1080ac0fa78803c808148fd00324881fc12edf001d0080010f0182f080460800427005a0c807e037398000c08189ef000ed0805c7f51d800540a1d66300001080ae10b28c000a080160f0456c08132805f74003c2d7adc003c08034550018548032086c9800782906180024080098f819490800613a984005a05be5001cc2a64f800960800e1765cdcc801808162c70003cc803608002a105dc30830c08030fd084d08818c0800df30111008030156360001a08005cf015bd4803608001fd063400806a080ca390012e480320805db90198b880060d5134001e1d0f800036086174d0000ec8106,
  0x100004908000650a8175000814f48c029408196490007548276080254f0b14c08034403008006c080002f080016f092d01027206c89c007c0299c4002a01ec30007a080155f05d79c801683607000140eb4f800100808e75000ca8801408009ad1c3f4080400801d63022a408060080007103de00808442073800320804771003164802e08264a90000a88038085b091000038807e08002cf00c10c83a01505ac00140802b3f007eec82700a4cd400a8080038b494d1480c0d3ed64000a0800be1013f20804e08072d9001cd481da0802fdb04431080620816fff00011c8024080517902be3480160800cb54e1038800c2b320000488d14d0001408012b90262e8801c0805e69000b108066080044900342c80060435a800080800eb1065288805a02725c00160802e2d0009d88068080058f0d8f2881840800f5b61a7f0856a0a75d6d00000c800249d8d8005a08000b308001330198350034dbd614001201f6f8009e,
  0x86634012208009eb024550804208092990004ac83dc0e2584005615d048003c0800da3015fb080f608012df2d68b4803a0b3310006608003d7813264814a0800025196cb080fe0414bc000a0800337008fa0804aa3c5c4001602e7a0004a0800c251079d4804601f800000c08024dd001f68807808002cf5ad548805c0800f7f0086c0803c0800cbb008258800a0ce1fc00aa08002650da920811a5b22540024387b9c001608e96b30000188012102624005a01c02001e802c990004622002c00c00837d27000474821c080049300c60c8270100003d11b3ec81640800be1033acc80360acf61d000008807e081c8af00053c80160801ec5001cb0800608010c9001e0c802c151f0c005a08000c508002a501cfb9005a6a9fcc0034036b4c001455aa1c002202a750002a0801367001b6c8014085a0c00400800bcf00480c80ea080207d0175e0803ecb591c00a0,
  0x8001390178dc824a29146801d4080269f062400804a0807f8d0003ec802a08103390005d8805ebc96f40036080138b008c1080aa08188cf001c7c8030080014b33818c803a0805f77001ae8818c0223b000360801d7d00252c803607bbe8005615f8fc0048080092502464480ae080bc030007408030060e60003a0800a6f1a34fc8026beb2e000480f4c90004e0806b89005594801627ae4800500800773002f088022080019901e0fc827e0802831000ce8805808000ad08001df07fe1901100801ee30215788376050d24003e08022e1001bd08078061e40001e0800751106db4807008011c5006f6c80c601d80800aa041bf40012c5d5200010809b8000080800e57031e50800a021b7c002008078850009948022248298003c3dfce000420267240014add10c00600801d4101471c804e392db8001e3c2a04000c0802ce9008b4c80041266e40054,
  0xce384002a082b5910000e0805a02c26c01140800a670b188c8028021f0c0062d783d0003c0834235000608801e0800e7533eb3c8004080259f020eec802a0805dfd0076e0807e021a5c0012b50b00002a080006d02ea7c802a081ee110011b8808a1f9cbc00320802e030290e080700bb200032c1051d800301000025b61de880646019800098080ac270004f082ac0853563000058800416e1b0008010c570006608060df001744804208023b1021d6080100804b5900828080080911300006047674000a08002e300c63080724359b4002409132c009c2ffcf40038081280b002c7480e4210574008233b610005408000fb08003370396d9004403db800070082642f0001208014204a78003c0800dd31b9700801c4b6798003052c578000c082d16f0000f0800212b47c00520b884800ec0aa69000e8080020b02400081e2,
  0xb0af0007e0801247016bfc80fc03e154007808762e30001448014066d840010080b91d00018c801a1eee1000420800599319cdc800c080044f0e0a8c80100843301000324800e08001df8588c8801c08003290119408036080319f002934810a92a0400304066ee8010a0807a7d002c5c829a0800f950132b0801206d45400100801471003ec4800c0990fc00320802f0b0016d0837e6a2d3c00120801ce1004670802810000130800053aa82c1000608004a90139bc8014080077319becc804c05baac000e0e45a80016088130100003c8012080001f1bc288801408032f30279e0809a1719b40006736f20005403c3d80008080023b1ab7d880280267780036031104002402612400b6088067b00012881d208784b1000054808c08029bf02e99c8228702ed403be1b3c9000068b95b400602b4184000e0800b3f0db6f8802e4617fc004e01e6f0000e,
  0x801273106748836004871800040800815023d308012080095907e9b4800c080240500ebbc80480800aed417054803805e7a400280e71bc001408001e7080039700968d0034044cf4000c062154007208740470000488084089f98f0000f0800e09508c003a0b1d8000140800035245168803c08b45e7000020802e8aa644009c059ebc001a080202d000e38808210000171ad6b480360730f8005087fae80064361ec000740802fed01ae7880281796e8004e7d4594009608024c500f9c080424f683c007408053f3002a94805408006f750d07c802e07c0b000180c1e6000385366f00118080cc59001e00803c08001c933844880c808144ad00057886581c7a480038080d5970001188030080518f031228810008009f7005f58804a0800097021e9c803401f98c00120866a090001f8807a080205f0b1f4480400812d870001148026080a7ed003de8802e020d840006,
  0x28a9b80078083ebf900028880060816c67000d2c8090029f94000c3aba5c000e17be68000c0602c0001c031f08000c0801f4b0028508066080524300b6c480e4080174109a8e4802c086a44d0000d4837e0802363001258802a08006f10181dc8564080f7a500017c80400800f310016d480240de9cc003e080298301388880280807a650039d880482940d800540801ec7000c60803c0800acf2cd498800e084b8d500007480100801093005364802c03824c0012472b10000c080aabf000748803a04a31c000c0802c5901cecc800c28f9d400060b00b8002608777d30001948048a4806c0022080022d011fb8800602d5dc001808001a305211c8036066a20001808082810066f0805cb8c95800040800427005a30802408028d900529880c602aec4003809c104100001c80061000025266ae08018080999b0003b081b0080118102c29082ca080269f00bf84808868c2d4013a,
  0x651f7800542407e0002a01b24c00080800427246c1c80060801a2f000e308118080358f03654080960826e730001448008031414000a0808da7006ff0804e080035f6d671c803e0800a3905667880b20804483027bdc81080800445587ebc82660869425000158839a080098f06893480e4614eec009608003df077bb0803e082e921000b2c800403c1ec0026082a209000520802e080127302220c80500804c990006ec802808001cf01842c80680800593053f4480c008008a504958c801262fda0000aa463f400f808015f7050adc801608026ef0014108008080028d00a1e080180807243004c1080300c8ed0003a080f4bd00012c8036d9f5f0015c080094d03dcf8824208003df00aa8c82ca233c20007204ff5400d80800a9f021e24807c0800a2104ddfc80e608001b188b938801619620c002a0801369000d3880420f4a64000e6c776800160802e33077b44802608001f30852d0803001c7500034,
  0x801a35004068813454c730000c594f88003608317dd00020c80780800ef9029f9c807c0806fe300de3c8282080018503fea0812278575c009c3d4a64004608000e9077268802008264e50000e880286a8168001e027774003883317c0036096a045000010802e08c66d9000024804208007090bca9080625615b4004608003e5733e00806008025730024c080f298419400dc08001eb030e948186080bef300331881e835ba18003c08000c7017c3084ec08241cf0003b8800c08293630000a0803a08058ff0194948038080018508002e701a17d008814f76c000e08016251547b08064402dc8003636ba54002048817c000a08000e50108d880080f632800160800107093c9c800201ad6800f00804253001048801c08003770473108012080019900c39c807a9c77c800525ea7b40050085f155000094804866343c004e080b9d1000a18800c01f390004c84cee80018,
  0x283f1400c6083357b0000f0800808000df08003b3075e8100361e989c000c59363c00c6080003b08002c50d52b1001203058400a81068340096081cb19000590801003e43000266ed2a4002e0800f674a0fb88056080107b47572c802e0800fd300b40080ae083a217000174806802ec4c00a61465380044038000000c080a4ff00e2a88046c5a54c00ae08021e500ae00800e0cc0afb000004804c0802a97018fb487020200e8004e08e723500003c805a08010f3051888801e023c94000e080a3c70009a0807e080d0bd005fb48030080079f002794800c0800d8b00e434801e87dd900106034ca4003808004a363c49c804608031c7003798804a08001eb01b8fc8006080015d262a38800c13a830002226400c001208001b108004cd00a1e90008029c480084d97170002408009a9001a788006c586e4003c08012cd0025fc801817a0a4009695943801080334180160,
  0x80159b0393bc802408062e90056cc80040800f95001d0480120800ceb0370b08020080017b034eb08010a663500032080056517faac80720d82c8001821f1e802ca02e95401320800c2f0b9de080224b8934000c084d67700005480120805f63005ee08084076248001821cf180024080864d0002a08018080d64300795080020800e7d0e7d24801c0801b830032f4800c0800ae500af1480da645268008e0801cf3001464810808007270dbb1c813a0801297001088821c140bf0010608004d50032dc800e0800c5b133cb8805e03b9f4005633dc00009a08003cb0797dc801e08000d3080026b0625b100480800e71001e008018080170f264e1080061b5c4c004e08381910002e8801a0806b2300ff7c81020800557054ad080640800b150162a8813408006bb0088408048022df005b60802c2f00b0ac805a081e5b3000330803008004c76cf6f0801e08004eb00b3f4801a12e9c0004208299e90009d480307c2d6400a0,
  0x8001e705706c8048083cfe90000548006022bc000360801eef0099b4801e0816c450007688020221d38004608082d50039b480140bbf64000a0803b1b00d770802408024430c9b58807a0806b3900063482d60800119015c088064080029503cea084f8080c18b00069080200800ae50236f080160800fef4c5d2c8032080dc93001be080760801a510015e4806e0cd778006c081546f0020808004080065b016b188030069a6800749330d00028cd39e0009c08003a10844f880264b85b4002802fb8c000208143c3000338800a05fe140012080023300b490800c08002f90462d8808c0806475000b60805403dc8800820802cb301f49481a00ad14400dc0312fc001e02e7400014087cd2f000058809c080074f00406080e4063238046e0800a610b5f648034677a2400500801fe700280c801e08133010021388042085b10f00008c8034149c340006080007f564d80802a08189f50000b480a4,
  0x8000bf7b68a881d4130f300016080246b089c4c80300800b03001674802c080075142c7f480302a3ba4000c03b6e4003c01c7ec0016042b10009e083fe5900004480060d5a88001035be7800240802c87007080800c0801549022de8806c0800013080010110545101f4080092300a5c8830c08001c90806b0801c78a158000c080001d601bc0805a0ca8b4002a2671f8003c0357c0006e5b91e40028080c3e9000e7c807a08001f323ab608028064dd0022a08000bf07443481861e69d000180800529016c40800a0dd9c40002b80508006a05b20c00860a4d4b7000008808808033f10056b880120803bd1002c7c803808001b73fb6a480287cf01400180801997007914800e0803023012da880760800a8b121d94804e09c300020c019748012008067c10070a8839008165e5000f0880ac08005fb327ff080f608000830328d4805008000a303166480120800a6f006c808052,
  0x80207d001a8c8106081d7410007f881ac53fc8000de077ac400de08001df007cb8803a08026c304e264805a158a6000180801f990e6430806208009f7001c54800608002ef0bdc20805401af38008808006f106202882780259b80016084180300006c800c0801ec7006c3c80a8091b6c00b008011c539b464800c01a75c00540800755018f7c801c0802519007f14800c01e00c0030080025900e0dc806e01c2f8006a0c2094036c080279d02202c81620bbab800020801e0b001aa48048026cec00960959f8001608124130031a4802c08223e7000e8480220804b3b000600800208c063b00001c803a0e00b8004208012bf003e34803806158c005808943ed00011483ea0215d00024409548002a0802285064f74802a813360005646af3c000a3931e000120d9344006806a80400060802ba50346a08072081eb29000a4c807e08000711aa9808354,
  0x800107010e3082f40800edb00334883bc5042900036080440b00e644801e08009494f00e880040800139080044f02340100020803aa5003f5c8070080afbb008fdc806008013ff00c17480062d24f000c60801e13000b94801a080220301a750802a25ca9c000a08002e74b32288036080586d0110f4803008000a749739480960802ac500291080488998e000269d771c003c08007090020ec806c16f4a400b8080683f000954804a08003fb0a6600805211592c013408013571b2e548114080041b0f7b6480720810d11004d68821608051a7000364808801de2c003e088ef2d000050807802d14000702e9260031208001bb38505c801e0801253017a00807a0fb1bc0018080010737bb8480f60800e75049250803a0800191146cdc805c080013901e58c80160810d3f0013988048630d980012080146f0949748012080010704d1c080e0080189d003100804206e26c001e08000a3080087101c84100540a094bb00000881360efe1400a4,
  0x8530450000b080283569a0000c3ae6480048080037108005bf00a8a90042052584005004eea40040080090700db8481382a938400f00800301130cd4818c03f4bc00120801ec50026b880980937d80016080032b019bfc800608002c500ace0806808f21000340800833015738810a0a39e4037e1ea0480004ba4830000e50f7740010022c14001808003cb0db93c805a0806c67000510804208000ef08001a302fb15001e08003b308005f300423100aacc07dc00fa082a4cf00013880b0080c43700017880ba08030290007e4826a43b880001e0818251000124802e0802c230006a8807e0800ec35a48e480ae3360f0001a080059301093c80180806943000614801808c6bb700003480221d70a800300197580032038a7c004606295800120804ded00999c8056126d2800220800503034014803c0800c730038c4800c08026f50007bc816a0803cf10269f080a208010fd029a74814e,
  0x7f67ac005a08030a300076881040b31d001780cb3400018080007f0800239049471003019fdd00042080804b012ce48014090b54009a601b90030008432d70002d0800808006a102464080224f19640002080bc6f001598809ad6d64c008c13f514027abc152800d4085a90005a080019927ff64800626fed0001e08045c700aba4801608095b10112c880500258680034069360002408003c710a478807a02db0c002e04ccf802de027fa4005808002ab00738c802635c8d0000408000e9019f9880c6080e61b000ce480260574100018080007108000df4585010030080481d0082a084380801b9d006d10801c0d5c18007e0a7ba3d00000c802c2b27c4003c316a44000408000fb0219cc801208001d30a6e0080540801a87001008800e543fec0070080922f00102c802a080d2830068b880020807fcd001c94801c080fc410001d480264e728000a8,
  0x80335f000d8880180804603000338800c080008b0988f0811808198eb000960811008002b30070c081c8080075116007080e80d566000c00da5e0001202db7c004e0800a672782e080f0119340001a96a13c00060801d7101c48080a80e8eb000f4080062b0b86088110329db8018408006ad08007ed0026a10092045964000cdc2ecc000a0801c811d097080120800e1d00138c8002084ddc70001b8805a03a034012006362c007c2b2cfc0344087807700013c809a08007d301b000800605d2f4001411113c001e06cfb0000c274fe8001c0af740003e12c1540004110dfc00780399b400380835f2d00008c810e080062f30a0c083fc2462d8000a08000c1080045501ba45001e08000974c81c880620800e950a592c803408018c1088a0480ae03e7f0003c0800d870055388008090e18001208004fd00b4dc807801b40400de08052130018f88016,
  0x4b345c002443dc340212080f667001e388016276384002002a8bc001608003ad08004bd00c2a1010a0807d39002f6c802a8aadc8003c08001e706778080fa0801319021e0480060809d01001c808042090ed2b0000548036089d3310000308006404f7c002c061ed4004208078d9000728801c1316d000260800d1307d8fc803a0c76b0002c08c9809000058801c080002b08005bf06e821001e029964002c019b8c00040c66540020080611300071c801808025cd00ff1c803a53a4e001d608059990069ec847a080fb3f00010080220800f0d28146c802608057130016308022095678b000024805a67b13801c2080241701527c80b0085aa7900008c803008ce1dd00002c80040803c89001d7c80240800e5d0c16148086080025f0b6848802e08017cb02bbb4801e1323c000545fb87800060827c6500036c803e08ddb61000050803608060bb00067480ba055a500298080025701d400800616506c000e,
  0x39538000a08000a702ea4c80380839f4300006480e838ea940006cf9a98007408016c3082670801008003290a9dd0801e01dcf40018100001f080006123001d001808036af03fdec802001ecbc004602a0a8000c0800b9b1fef30802a0802467006d14801a080f5db00020880a808000651748d880ac01d88000962804c4006608000ef1186c8820408000a3044880814017bf00018a080136700cccc814004a11c008408682eb00007c8040080783d00ad64816808033fd003aec80740803e4100038c8018080065369ca248006046ed0005a02323c003024bee40046038670002a08049ab00057c80720804e17000a08800c10b30000e0080642b0002c08088b45190000c02206800080803680030080048119c138801e185e9c00520dea08000e08000c5012f0480280800a7f0027cc80386ae08c0018083c81500012482d002519c034e0800a4931a380808e,
  0x8001a3179784800224352000427a0ecc005e083fcd1000060809c058818006e072de401ae080044524225081b00800f250495f0802608008534cb38c824c5013d400820817113000318809208000df080036d01003d01500806a910118dc802a022cd0006c08000b31408e8800c11f360000c5d57b8001c14d2d0003c080143b005cb880300800551080079f002e69003c0803091000f00802a08232c003c080037300e6c4807a0802b27057ac0813c0b39e8007816b40805cc0841d9b00004080280802ff501ecf080080800139012820804c08028c1000588802007b098000a08001070d758c803c080022d0312cc800e08055a900d0608004030d08007e08027c50a25348054091c5c00020803ea1002210805a0801d3f00a5dc814a08017f5047a6881380801c990f3ce880120df624001c071bd4001812b67c0032081fd030004a880ee591d5c0020080b17900476c80280584f40002,
  0x832c450000f480720843f8d00005880160254940074080033d00d0848018080069d011bdc8012ca7aa00094237648004408001bb0baf50801808015110214408060b7860000040831ddb0001f880bc01dd80005a0252ec004008022e10eb5cc80246ea56400440852d1700004c805a080121d090ff8802a0801da50009c4803408007eb1011b480300801d6303e544802007dcec063c081f58900009482220819283001510806a0767dc001e48cba0004e028d4c0002080142f00be008004080009d08002e30174d900ba1c3b6c002a01e7500012079eb4006e080011508001330e5c91003a182244000201bf0800ea084b55900011c802208010c900696080c008002f900aaa0802a0a0d7c005a46aef8003008006790035e880084d5e28000c08012fd001630801c081f2050008b880a408038c900ecb080d008003594f209080140871857000028803a08001f72a2d0c800609f5280012,
  0x4db7c002208000fb08004d50145f90066020db4000e0348100030080165503f53080168d294c006208003350058a08030080014b140140800a080a7ab000d5c813404e4c4015456bc44024e02cf0000f4080637d01df28802608c5dc007c04a3f402f44de2fc00680801a7d00169c807e0b44600022082684b000c3c803c0445bc000e036d28002a08005ad1988548018080139300358c809cb4f974001c073d4c00020d36300022080049d00699c800e7814b00036081e00700009480100803dab001cbc806681445800d4152e70004cc0b29800060809b2f00395480248b55c4001e0801525045fd8802008014e709cd5880e40809985009c4082500acf200048080326b00207083da0804a390058ac82742a30cc002c08039e501148c803a082b37b000168800c08d6d51000030800608f84400201fa824000a0800b57112fb08062,
  0x800883487a1080a408001f706cb18807208b07c001e0802795002ac8801608004817cbec48018a0a6640026080025f080051100c521002a0537c4002830e0040024080158f000b04800c503b8c0032082dfd100060880840806c0500c050805418cb9800221cc3a4009c080092b647d24801e080029500b2508138cc70e0052a024df400e80294fc001e08004e1005040803009f6600038375530030c0800acf015f8880b4080094d010cd080240818ffd000278800404d2e0001806b55000080438a00022229b54001a10781800300806929003248801001dbf800060202ec00bc080088300b404801808009eb00d3ac803008008cb2afc4c817e08007b535bfc88042080590302f22c812c080eaf500152484d008016e5028a8c80be08152bf0001e0805c02b6480016394a34001408567a1000274807808023030c3c2c8030080051700359c80be25231800b6,
  0x807a1101546c82a408046430027b48068080033b9df62480220560a0003e08029690006d480100801835002724805a025e900036080086907d8a480540804ac50027548006080260f002d3082e211a45c001e08000b55679f0801408175db00021880f6080286100683c800c0802d4d0094ac804613c33800140802e970ab31080cc2e9748002e01fb6c00a4080109302862480b8061c2c00143d6bc4001808009c702bb1c800c0c1504001804f264016c08025d9003b94821801a5dc005e1d37c00032156584007e03e3e000060e911c0006080022346f6b8800a0818ae100030c803c080004f0adb7480120809cbf0003a8805a5a0894000e247f5801b608000fb01276483e201e678003208051f7009a9480180800a6f0a2e74800a08009fd0039f0803832cf00000a0dd0c4001408420d300056c80a6080002f080006111a37903380800abd1d97f88006080244d0010048046,
  0x8093010046fc8028071934001a080575f00037080763833ac00422bcda0001e387984002c020e9c003615dd60001c08004690044e88012075d5c005a080028d4601d08068232f0000160754ec005a08416ed00012080500801ec7002c80809a08000130cdbe4815001dd9c024c0807b370127ec811aaea26003a808000c508c7308054d591c80008081bc910002788078080a64b0086f8803a362a54006c080143b00138c801e0dc560001a0ee97c00040936d6f00000c800e04a9f80010b4c258000e0802a89002d94804e0800a21008750801608080ad016d0480241c923c001a0800883197a38807e08005e703abc48012080005308000c502ee69000408007c37f30e08042080b467000edc802008161a10014b480840b9fa400280d65fc004201ca40010e955a94002c03946c00245efbc400280800209011c9481f4080b599000de48168,
  0x8001cf0ca29c824e0820897001090805e04848c025817301c00180800709005484802c0811e570000ec80280884a390000e480a823eac400080801b3b019f0c80241267dc00120862905000080804808001a500cf5080467b43ec012c087bcdf00002481645d77bc02560803fd303c9788144195510002a57927c00420217c800080804ac3012d288070080094900ff78802c9b2eb00012097c6c00be085efe1000030808424fcd8007474fae00030080050b02c20080cc08ecc8d000038803c64d690000c083941f00009880e2080078d0d55ac80841d154c00260bf2c000180198500040166ef000540ca57800504b9c980070080d50b0001c882040803c53002ee0819404f6d8039608008593d333c801c0803dcf000ce4801e293cb800686d8458006c080580f01d2d080fc08069df001bc880ba3ecd440016289cc80002,
  0x1be1c00380f07840042083be33000578800a2218d40030080f5b7001ca48002cf4310004e26a55401ba08025b10014a08396080007f0601ec80de0800043080013305eb79000808055670220a8801808018df0fcc2880467165bc007408058c1004a2c81aa05435000fa60222c006c45624c00140dcf34002a081a02f0001788024080a52b002c6080663ec3540064080007f16dbd4800808031b100600480120388b8005e022a94002a08001a3036af88042574f2c009808085cd00028482f459d434016008000ad028974804a080599f0003c8808804e9a80018080cd250033a8800e1c1354000c08071cb0004c480c026b9b4000c2b33dc004c08005cf331e54802a0800287090c608002082106d000274804e0800c9d009400804c082d763000a98800c4c12b0004808022a3000840807816bc30017a035214019a0800fa70ead588058033f780066,
  0x857c4d00008480602d630c02c608000490807688130080222b0be3f8800c01f9500012081ad710001bc8048087e1bd00003c803cb3228400a80801391052bcc819e031fc8005a0220d4015208004eb10d1a0800c18a3e8001e190d24004809ab440090080045503513480ae3a2d0000bed9e9fc008c04cf4c001008007b50f6ec480240813679002d9c800e4c9f880010080109100376880080803aa5000808815a0802e85009f3c808635ea780058080a759000168829402a4e000de02e584013e0800167010338800e01fe0400100800d1f2d35ac800e08273c7000890801e08008db069ee481020808fc90010d0808e080bfd5000b1c8062082b23b0008308064080b7d10011b880bc08001bb08005ab007fd101120800581030954804a0800241066d4880a209d7b4d00001480ac59d114018608002231480b080020828b530002a48018081b4d900019c802e08005510801c0801a0c367c0058,
  0x32231c005a08de180034080006d08001c90d740100ba7b618c00e6039bc00090087eeed0000e08046170814004a6aaf8000ca085df4004e08000fb08006c5012bd10054080038f005598805008005953fa838801e27a354001208bd5bd00002880183b810800f007c23800760800ce5062ba48024080244d00555c80fe0a2868020a080037700a5ac83fa09a4a000140803ec902a5388070080510b00aea8809c03a3e0003e0806a37000b6c804e0804729001b5880120a57b40046080055d0482b880ce0800371038f6c809a0816fff0000a8801a0800137080016f0cce8d00061f736800366a15c4001c081f25f00023480120800059142f80802004fe40001c080e4f5000168802a03e85c00140802e19015394801c0802f27001734800223ad3000300a66d0007605b254006608000e5013c68803c0800515030fc0801e7916ac0008048914008208029230138f0801e,
  0x80025179c698800e080dd5f0004fc801608008bd1c6c8080140801181463388809a03144c0006074e080006034e5400a8035634003207fb380048080440b03f188803cc2281000c0080127901a0f0809caefdb801742d4e7000345b2768004e02bfd40050080727f00f3ac80ac0801d7d1777a4827c432c84034e080275f0049e080ba080022d097fa48090080110b0800dc8018080033d65f73c807ac026c8000c0800fa1005e3080160800f294e2cf4802c0817321002a748006080039708005d500bbc1006a6909240012080ea850065288068080033500500880fc2ba0000024098ff8003c08009eb888c4080dc08003470045d8801e08000d302709c8008057fa40084047a04005a329d80000a510cfc00b608000d30b6e00805808000f100ed30815c117798033675213c00980801ca500bb6480c00610fc000608073ab0021708028080042d00d3e08002,
  0x8020e300d95481546e9cc40054b8494c003008057a1008e44801208000e30b11b0805014009000ae1074d400a8080065b376a54801e080006108001370287f90016344f4c001e956e200026ba78040004080653f02340c80440c405a9000004804c0803899056a6c83202f9c5402acb09704011a1b5360002429f5b80058086748000c0817f510000f0806608000ad02f55c80300801d21001a0480de08af7800300807e61001ab8801808093d7008b98800e086df6300004c80460800dfd001050802008848db000050800a0526d4003272bac800168459dc000c033eac001208000df08000e906c2d1004e0800199073e9c803c791e2c005a0a075800140855df50000a0801e056eb4008a080b2c7004090812407f4b800ea06612c007e080010f0415c8803208003972724648054080a17500036481500802cff000fdc84a80807d8d002b8c8020064d54009a,
  0x800c7733134480180f3d7400420800cc7007a88805624af7c000cd7d34400100800ad905f964801a088c2510001008004080128f0046f8801a082556b000134804c10f734009608028490a230080180225300074080006b080010f144d59000a6970bc000e35b078002411f53000cc63f0c8002e0800f4d65b0bc801e080078b473c40803e0800fd10c625c83d202cba001b6080229d010a8c805204dfd0033c0802011008e6880d4083fc31000050801808adc0001e091684300001c8022080be930054c0803608008dd03639c8006081965500010880140806011004ea08016288da4005c394ae400c4083bd2900018c80544e954c001a08000df080085f016109001008001f3021b28804248a13400146c841400180829e61000074803a0383e800780852711000048801e0802cb300525c8002080d1ff000148803a08007b53a1bbc83f80a994c01f02d5cf400f6114b580152,
  0x800de50029e8800e0f5fe4003c09e6fc007008033cb001d3481320218400020274f00008e08bb0270000248176080473500909880220cde3c00b4080944b00042c808c080092b00b86c80460804e350010388014408c800006052cb40036436498002e03e34c007a08008330818a885c8027ee800182d4a28001201fc7400200806ee900139480060800c5b0a0c5880d20801345022f9c8004080448f00087c80180814ee5002c0480320829ef10002d8807c08010852357708038080055d04cc608024080015d080019900cce9000a696ad4002c3f715c005e080005908000a3d9bf3100b4080e2d3005ec880020800209059224801e08030bf00e0f880420802f81029c84801e082168002808011a700d90880200809ca3001d4880f0694b68031808242cb0005f8804c0800199014cd0802c05fd68000a387e7c000e0359d8009a04d82c014a082a84500018084bc080032b0c97c8801e,
  0x72ed0064805ece00044023ba8005e07b594003e7924600022104934005c01e9ec002a08000c7080033d02eaf1009c080038b0280b880280800f170561d8801e080b01b00039c8050081a0cb000374802eaca3d0000e0a97bc000a079020009c08015d7004c988080ce9768002e1cb684002c0806745001384800608b558000c0800f59016f30801211ec9c002a07d078005408032b3038a1080300801e0b01cdb0804c0819bad0003788020033388004608000591d25cc804a01f618005808004bd007f38801e08023ad0008048288030624000830afdc04bc02452c001e09828800ac080002f080024107c501006c09fb2800140442000064080006708001b738c4a9008c04b320000408029ab00ce88803201a2f4001e0804d8d003448800a097441f00000c804a0cb1500034080395b00052880021d83c4001e08065570044088088,
  0x813f07000bc0803c1a48f8007208ecdd900004c8018070e14003a0800059080023906dec1006e080047f01b634800c90e59c00120800083080013901d0d90022080094d0062048014080508300059c8012080010d04d1b8803a0305ac00cc081753d00015c8044080332f04aa048030080006d080011902146d0052263a00005a137ebc014c087291f00003481da0800515130f00848a0801acf005d848110084fa030003a480300803413001aa48016080026b0582c0803e080059f0676b480580e4fcc001a1bc8e00006080833f001fac80300894fb5000044803a080001f08002e7089d010002083385f0000ac800c0419e40010709644000c12b5a40006029be0003808ddf000400800e5d0018f0800e5f56b4008e080062b004c38800e2732b4005e080147500306080567e739c00700800b575b6b8480308ec46400900802a6b00195c802002347c000a23f94000cc059d1801b012a818000c,
  0x2d7740138179cdc004208007c9004ec08018080084183ab70802408000c7048378804e06f2f4001a07b7a800240801d41171bf0805408009350146788022080489b00225c800e28b368004208536c0106080f7bb000258800808002ab08003c700dbb900400800ffb0c56588026257d1c04ba01eac8007a081cbc700014c80a6080005331d388809208087c500188c81d208001015dbc40800208a00c7000044808e04f3e0003633ce340038042a3400ee04ba68006627d1c40036080019957123080180800b1519b000803834435000180728e0001208b74450000148030080015b03f5e480360808245002ed0800c1a9a08001c6f4fe00056473684000c0800c25121f4c803a0808d0b011ad8812c95af30050608002e308006d900914d01ae080010126e2a880540800ab5001f808018080059300f630800601ed4400381bf3f400f6080545302a5f8803c080da29003f708018,
  0x801e8f001d94800eb66ff000100c9a5000260800943001e7c80164e607800088580f8006008002dd080049d012b1900400800eed17a0d8809608202c100009c81d408002950245f480b408009230135248008080d60300034c800c0801091002224800a0645f000080801d63001d808022080375d016644801e080006508000e302b501001408006f10037888076080628d002ea481c249888802280802f11091e7880f60802e3f0751448168080015d08004a90122ad016e0800071080015b02c5810080080006d080014b058281001e0805e6900038c800c081611d00047c8036273c4000060800371081fac808ad780a001c008174bb0001e0800e150634003a108f30002a036dec00080804b850005fc8006044960001808000978979d0804c0639a8000e0817825002834801c9d7a9c00144117fc0016080011b0a3dd080420800ddb047f1c8038747a0403de0813fff000100816e080051101c55c800a1945b000a40e2348030a,
  0x80175d0045208010c5b3800024084da1100016880262c74040082052038000609b4ce100000c8026080101f00a1f0802a0828751000d9c80240810279000cbc802a4398a0012a08003c700594c8032080128f001e288070080377f011628801e025d4c00660803feb019200801208001c9017664801260781800780fb748005408001250ba2a081fa080023b012d5482f82a37bc011609dd5d7000010804008002596210f0805a0fc7bc000c292a640072080ba7d000360801e08018d9001884801e1a43a8000649242c000e089240001e0800cb900eb0c8046065058018608021b308195480480803f9100468c80d401f37c009ca3d9ec001008217e700006c80380cd6f4013811ef0c00a808124cf00015485b2436d48001008002b323be188014038600002e0c42fc0048098c7f900000c80120802afb0ac350804e08009f5001b0c80061c31b8001e,
  0x16ee0c001e037cd800181ffeb800100800a49ae0eb8802608004ff537e5c8030061c24000c243f7c00064349680084080163305ff508046080015100c42c80aaa7189001081799200208080222506c0908014080260500074882529290e4002208006d90096c0806008dd80002a480594000c3cda6400300804d9b009b648266080044303e60882f20800edb0011dc80501c6afc000c0f7094006c11b5c4007c08000ad700cd4800809a7a4002a1a58280016412014001808002a10442a480b608001df016c1080b808000c7024f6080369da40c00180800b6f028704802408001330b22e4800623e530002c08003d101f288801e0814c9b00010c802e08940000320802cad06e76480100802fdd0017ac8122082b049000a7880782b2938017408a40210000e085ee5d80cc01745a7c6c002e24174000420823f59000c24800e,
  0x81cf5d0001bc800c3ddf0400080eed6c002425efc400427d6840003a08009590204fc81640804d1b00d5ec817e080041905c7d880f2080097109a2ec80600800d7909bc7485be08027770037a8802e2292fc000801cd74000609bce15000010802e085025b000084802401b15c004e22bdb0005c0ba7e80078200a08001c08013d92484f0803808a0c730000e08010c006c0004a03a0f4007808f300d00001c802e0fd3e0004e26c9f40036185b98005c051160002208071590048b480740800287080038b00997500760803dcf0055388078258c18009e0800d4f002ef4808edc2fc005a0080018509d680805a0800bcf002f04807e2f0af0000e10d824001608d528000608013f9000c6c8068081183d001ad480b4048f5c001e0802735003da880b250424c00240800115765c5480b60803127039350802808000a3405f6080ae09740400c8,
  0x64d48000c0d8230004c4d6bc8000e206b1c003a080030534cf388008080006108004270ad439002e08028bb02ef7480b010b13400ae63a5a003dc08132f700175881460608a4003408011150068c4803c08001612d0294801e08004e11afb80806c080b70d0001f880c208200ef00048481b401a64c000208007cf002378804e5f95f400487c4f5c008e057b10005a080366d00573c802614d4300018019840005408040df002ed8809c080015b02266080880801849000ff0801e089eca100003c801e03e238000c19aac0003e0488bc00d2081e335000160813608006f102eecc8392915010000a099170b00000c80243216cc022ecd1328006e081fc87000194801c0800dfd0192e4802008386110000c480a80820d1100008c81185d4a9400140a01e81000014802884851400300a7424007e08085a500207080f6164e8c000208090e9003ec08046,
  0x57d4840004023c7c005a0801ebb003b588158050d5805ac081692d001b5080060a731400520802665000cc080620801c730d5e6c80dc97593c0026079c58000c0800e57005320800a06b094002a080db3b000318800208029a70019ac80460800c250178988012080030500a4f4801a08006d30270508052080009706129c80840803979003414801e084b6410000d880628cb5f4001c39a43400060802cb304b7e0801e0800bb91087d4807210dd0000e001a6c0003c0b4134d000008802a08095f90005bc800a08041ab00ff6080242f5878005a0801ca30031ec82e208099170020a084522206e40024080999b00634c800a099a20000c5a0d68008c02f47000100803d3f0293708036080020908002b3008a25009e05f8e8018a10000e9167f048170028c7c001c056874000e7756600046106914004a08020271627c080040905d0d0000488006b3a6cc00f2,
  0x970c700028041820003e0b75cc0034080049d080083f003d5d000e080045500b1a0800a080169300600c801802c7e40038b9154400900800209080028d016d8500460881b270000c0809e080422903163c800440ddcc005a082beef0004f88008080008b086d6880a6080023300caec8024095e9cf000024804a0802a01001ff082049b7518031008001c1080044902b7b9012e08029bf00067c81f2080017b06743880040800dc70039608006080e8690051848006080277f0a321880240801efd0030c080080b7dd00048080dcd5000e60802802c3d0000e8a04f4007e08004ff04dd2880f038a5680084080014b0f8f5080103c1530006008003b35686b08024125a48005401aa00007403ad1800900e7e38002e0800313157b9c803008001cd08002f501f8cd0042256d58002408000b502b110803633addc004e422b08011458ca40001a08022db0c535c804c080048b0047f480bc05e5f40024,
  0x23554000a086bf3b000030800208000b30230548006080051526872080767dde7c00361c0ba8000851cf98000a080080f05742c803c1899e4000c08003370f081c802408005930f6abc804814de9400c20808be1000308800a08025bd0067ec80b00b09b4002a469c30001e3c765401ce0809d3d000418813e01be44008a082918b000c58800408003fdd3b3c080a4122f1802bc080003dd9d88080180800b2304e7b0803c0801fd3000fa881020800f290173f48122150ef000700802f75003a5080c6080092f07c6148020216064000c080029300e20c80280800eb904242c805408003f1352074807e02e0f8001a080045d10999c80ee080068504f5a88014080024b099860811e041a6c0062080e6cb00022082a6080448f000b2c84f697f248000c0283b00002a0096c007c06483c001e0800d85011fe8800e86a3a4002a440708009008054b3000c98800c,
  0x9f43a4000c294da400420807f15000f30803208013ff025afc8004100003b904f2c8096080048135a2b8805a08153910003e4818e08000d3039c888030516a28001e085411b00005c804223af580046080051708007cf003e6500560800fd9143390801e01d9fc0046080071f01cf9880e608001df0fa1a480760800be904a37081940800e090c9d18832801eca802dc080010f0800295075001400c1a1a9800260809fa3003f4c80060803209009bb0800c07e428008a446a94001e0821401000d588018058ca800160800af1001c2c80380800089020d14802ac4eef8000a01e204006c083997d0005dc8018080305506191480900e3bbc00200800337079d9c807c080007f0800133028f5d00f00eb7340014083e54008214c0b80438294468020408000e30548d0803e209354001257b11000c00800463167710800c55a908001c14eda0012239f374011e08013df25fe60800e,
  0x7f0f08003c07512000bc6a31a8009c02e030001e08133f70000c480280800f5b00a22480300803b030005048042080163924420080b4a10c58000601a46c00422d97680138080b26d009738800601dcdc00680e42fc008208001b707c39881ac080004f0c63e0813e0804643006a94816034ad3c01620f3ba0000e0802d490287cc80be080341b00ca38805a0810f6900158480386d2c8c006408038e10038dc804415e6ec006a08092ab001c8080740808dd9008df8804608ff58f0000548068082366f00010c803c419aac0048028d0c00ee08ff9a70000488036080031d17c61c806c0803e570031ec8012020f1000381deb8000880819b0b0022b0814a080004308000bf1af96500020806b2d00554880784c3a48040c08010a3000f90832030fc70001e08000530ec09c802801dc3400020801f51130100809a35e2b4001a0800d695469888012080161516cf0c8034,
  0x80065b09f7f0848a0801625002274806c08643210000248092080041905372080180853711000250802a080003d08005bf07f905000446c32c000e0800d81003928804807f058001e080671300779c805e999c3000240800eb90831a88018081cb3b0013f8800856f82800300741f8000a0803761001eb4802a08008830073e0810a7bc7dc02dc0804859033f2c812008010f30180ac800a450c000090136920005a01f164004208046090006a8803608004190171cc801e0800ac104b300803c821d780020028888001e67819c003a080006b9c65288044706070046806f1c0002203603c001e0429c00030080009d0286e0803608021f5005cf4801408005e70913b48004d2c1ec004247bec0001e08002b3151efc80245cccf4001408003b9009524803640fac800a809c6255000008829408001cfba1d30808252a40c0038080844f0002d4802808000c5205254802a,
  0x2a68c006608000297d3d50807e080071300d1748046080008bcb0a4881e20b810d3000004828c08002ab0317c4804a1145c8002a04d95400b202ad2000f20800b9305da0c80caa918f8021e0c928c006038848401428f7288001a08304930006c4803608007ed069ea8803a107bec0032080025908005d1009791001202dfc40034080cb870003fc803008001f7080044901623d00200803e41002cec800ad0e3f00018080003b080055706b401408a03828c00081d4e440076080015d08002a101755100180735c00050091cd89000020810c0663780078391db8004e0803aeb000414810a023db800583fff78005004142800788353e800300808c390017488052180000b5b868480f00807c8b0156cc81d60775e8007008000a7799a88802c0800a1f0017e0802a0814ea30002e480400800427149244807e46ce900096cbb7f400786db9240020080374500059c8042,
  0x99c19c000608011a10635f8804c08325990000f08018080131905bec08014096b78005e0803469021294803e5e7fe0006c02379804a20390fc002408008bf00198c805c081e313001a5c805201a3a00038080058f086a1081de080016f1b2bec80e008000e30800329031a2d003c0800ce502264c800c080366b0012a480960ce4880010080490301a0b88090020ce8003608022f70006fc807849a76c00680800397079a3c802e6d8630002a0800a818ba844804a037ec800183a5578003c37676000042225e8017a080102b09e37c82ac08012310d6974819403d9ac005e0381d8001408732ef00004081b40804783022008818c822540014401b76800960af3a4000e0801e3d003d70803a08007e1058b9c801e0800dff0030c08014a96b680030080090705d058800cc876200036093ed5b00001c805a08198af0005808006080089f33f28480040c4f140008,
  0x7e0a8000380800ac1199db080dc37d7a8002c08005f3038300801008004e1020a6080ae0890785000024806c080af750003848036080008b080045d0285c1001e100002f0ac82480a40802b27004e1480a20cc9e8001c080005310164080320800071748d9c807c96c0fc001203d2c0002a15e1e4003c08001b100a2cc800c1800b4000e08012df00494080160800a57014514802008007bb00f6c48142080881f0018308042138d14011604aea0001008002cf04f500803c0c0d38004a520894002808009a9012eac8060080f87700072c807e0bc598015e042a7c04ae08110150001b08068080026b206b00800c0800277012f6880a8ba2d08008e03e55c006c08006f700264c8008181d5c003c2da6cc003a08e2d93000018807433cdc0005e0802f2900372c801e62d468000c0804dc90004b08036081d55d0007ec80082e483c009403582c007808005cb0bc2148044,
  0x808243007c748012080018d080057700acb100180da46000060c60cc002c082b29700016c8064080044500402c801a0812eb1000700802a06a7840004080ab11004d4c80500804a0302b43c801cb1ff0c003801af44003c082e15f00009480b4a6f634005e020640003202a424004e08003d107364080522af93c004e080009701c980802a080090508798480600803c4f00c27c8056080dbaf0005c083d008006df004920806e0800b11124684803a081e1f30005708060080025166e490809c0801aab075648809851d5e8001e08061b500172480100806a7b00090c807a44fcc8003a080197902a924801a04a9f0000609586c009a3e35b000240800679008688805a08141d9003714830e79b0b800160806901000cb48056595880001e0830e090000dc804683bd28002642161c001e08009230fe7d081ec11244800de0257b403480ba4cc0028081618300033c801e,
  0x223918006c08000b38fd010803408161d70015188032080ac1b000514803a08005ab03b2b08092080006d080024106a91d00220802303001128814a0800679046df4805c08005e70748248036157ab0005494e11800060c8b0b90000048012c3288800100806859011178802a08bb3f700003c8018080166d004044807208690d100015080d4080103d001e2880b86bfd1806f80855b2f000068804c0800e7d0032d080260807efb003eb480ca08322730001b080080d2bc0008a0a0c6c004ea55c50000c08001af08005cb011879007208297c0042080008902e9f0801c0ca7e80018080a3f1009828800608010bb0039b4803608154b70001508030080035900519080303da55000e606517c0040080bed9000144803208002ef1ccfc080289e9550002608003b306d574803a0242100108081e5bd0007e080e608013af18513486fc080288107894c8096080060700c35080460809793001c5c8002080003b080064d06e8610058a686f0001e,
  0x88a39100003c800e080683b0102a080101c2f0000300a626000140aa06230000088006080380501117480244fa254015473044c000e0e1b20002e0abe64006e5cab98002a0829bcd00010c800c08061c901811c805a081f9630000988094080368f0007e0802a0800ce57599cc800608a480000808051d3001570805a104c3c041408006230d71448148038004000e08001c9014228803604d46400280800043042ef4805008005cf0055e4805a081231f000608807c40e8a000240802231005178802a08068110220ec81020225c0006e08449dd0001dc804c2430540030080ca9f00108c8038084bed50002a4801e0866c000c4075048001808083690006d880380b142c700000880049b89500020548b70001c08020ff000b888054085501500003080b6080017f2c31c484ba03837001d4080134505d018804408081a7016b20801e08105bb00062c800c0506240012,
  0x801d9500194c800c08010fd03d97c8018023f9c000a0802e07003900807e0802e25000a5c801a021c5000820800c917b13bc800c06b4b4002a080c3650068a080a4883af8002409f1100046080004303c09c801a8bc8b0001808011d1036860802e05c88c01080801d7501f5e4823a32d300033e08006f71012dc81500cd42400706fe90400561221e800222c8794005ac9c4e0000c09c258004a06dd2c0022080059924f9308012070e5400981e2c5c0156ad2850003008020ab0011b0804808000e50f95808030bbef20001e1e3c1c01863f1058002408009c7590b70808e080263506d3448030080061f0027e48024274224006008003d701971c804808079910012b48030133b0c002a0804a230009488084080089b3090c080a814397003ea08000e501b44481b202d428011e0800581002844803208004c7081ef8802e,
  0x87f075000054815e279d78003a0800d810788ac802a08000c7080017f01254100ba0801c1300b454810a828f68012a08e0b2500002482f6080016f0fe678805208057d102e52480260411b80004080001108002e30d2601003c1da6d800560804a5d002bac80520b89c80026058b4c000408000e90800175021e650044,
]

theorem S0 : RSFrame.seg 52065178000000 52065178997542 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510104500404054150455500045150510515104515114541555514014554515504511455114555511414515544514504115114554515554514414114154145514514554550105515554514155554555555555554504515515555514455155415514555545114115545515555511454155555514515545114554515554554514514554555555514551545515555554514515555515155551554515415515554514515054555551545555515554554115115115554555545504515555555504515514554545545555514555514555515555555555515555555155555515515555555555555555555555555555555515555555515515555515555555555555555555555555555555555555555555555555555555555555555554155555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065177991808 0x0 D0 7514 = true := by decide +kernel

theorem F : RSFrame.finOK 52065178000000 52065179000000 52065178997542 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510104500404054150455500045150510515104515114541555514014554515504511455114555511414515544514504115114554515554514414114154145514514554550105515554514155554555555555554504515515555514455155415514555545114115545515555511454155555514515545114554515554554514514554555555514551545515555554514515555515155551554515415515554514515054555551545555515554554115115115554555545504515555555504515514554545545555514555514555515555555555515555555155555515515555555555555555555555555555555515555555515515555515555555555555555555555555555555555555555555555555555555555555555554155555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065178 * 1000000 ≤ n → n < 52065179 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065178000000 52065177991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065178 <= b) (hhi : b < 52065179) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065178 52065179 RSData.cov b hb hlo hhi
