-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065480
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:13:55.133186+00:00
-- url     : https://prove2.me/submissions/5fdf5c04-bd40-4ca3-853c-9fbf5c22cc28

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065480. Every even n in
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
  0x80028704ed6880362f58e4003810da74002a080c1330003588024020bd000660800f071c127c802208001371cb00080b0080115910036080b40800511004ad88004da9610002c0803e81051fc8800654d27c001e0800a631d88b08010045510006808004ff037f6080046e4528002a0807dfb00029481b805d14c0012aabb7000780801a2f1f03c082940f21f802f80801d210130c8802a06f234003606a9380032383ecc001c045da400b60804d2f00f62080580802d710016b0804412cb6800040ab66000440ae017d000008806c080091d2533c08090b2ec20001e22ecbc0042074360005aaa73640052081dc8d000318801e2b04f40006d66d40003c0800859002478800c0c61b00036025614002c36646c001e08006f1006d7080100801d69019470801e05d18c002402fe2c003608007c31cf6209614,
  0x1f39c004e0d4e4800222f2a34005008021e901b8e4808e0f3cd800120a23d2f00000c800608005ad005f88800c080280d01095080120805135002124802a080116301c1888030080029500b7d8804208014d5004e5480600800b150c114c83565e578802b8b7e28800301ba9480004028dd0003c08201a10002e880262a1bec000a08002330218b8803207d1f400164e43080006081933f0003e480f00808f3f0014f4816ab5b05800d2091586d0000148064080016f12f8f4802c01981400ae04686800280800cf10030d880240800bb701c0b08030080e6390036f08008356740001c08180a9000cd8804ab0afdc0034080018d0399e4802402dfb4002a03963000de08001c10085bc81080734f4002a0800a8b1d4750802c25e3e8068e080040902d864801267e0a8003ea3ad6400f60803a510004f0800408000c1021c48806208058270017d480be,
  0x5719800780b8e480054c3531000240800679067db8801e0a05b400ae7b15f0004a646f9400a608006df738e708060081270d0000f080800d0630002808001df046200809c0801bd104045882e803409804aa0852739000144807808009e327422480200800ec3514f94807c0c5d84002caadfec00464be148000205251400060805fe7004ee8808408029d70306808016081085f0001bc801448fd7c00182e5db4002a022628005a24250c0022d04550008634a63c002e0800511015fa88014080d2e3002a20802e08072b30007bc801413575400168d8fd000140803d3f0159b8808461d840006c09f20802880800e5718242881860260fc00e43ff844005a08083b900781080400874b57000030805c0800c31118508802817c448002408085f900e10080623e830400160800c91014190816a70225c01d4,
  0x1d3c400420a06f8004a08005f300ea1480120800da30e1500800409fca8000808003130bf0488030264ff8005e24f81c00366ac320003207a53c0028080025901f8cc809608000ad125580806e17e57c0006080156b00807880ae1b42a40004080018d08001cf01e20500140423a40030051374003a247f0800020800f9507879480120391900042080454102203c818c0917c7f000014822e077cf8000a087f6c300005484820802c870c0500804222910c0004080bc99007df4805087c3a4004208017b30353f0802235ea0400240800e172a9d5c80560800eef0260c8801c0802501006660807e2927c400140800c5b578044802808164e70003e480021a95280030080387d068018801008048ef0005e8800608001a501ec6c80ae08002593f7980806e53039c0040081068d0001ec802c07c054002e08f6281000030805a08018d90028bc800e080136d0a0760801c,
  0x800419007b54800202bb38005a0c9914001c097f72b00000c803c080003b6c0dec803602e098001e08263cf00024c8026080cca3000190801c08018e500196880420800dab5c5104807e08000c705881880080800fad0f8f38808e722e8c0012080122b1e5658806e082a1c900023c80180802cb302eaec80820804f6d00031884ac08004fd002cc0802208e1040062080062300cd2881ce080e22d003ae480de080c101005da080ae56e0c4000a07c590000c08061ff000348801401ecd000406bbb900006080079f7dd0fc8032080049d085fc080046414d8008a8dfa44003826f4a400181c31ec00824c0f80017a08006f1009ccc80020800a678329d8800a0802221037c2c800c080103d072804800e03d9c000a008000f10efa0080de0807beb000ce48606100001335cec880504bdf78000c08011d100f58080460e049c00ecd672fc0030081721b00038c800c0800c0b0054c48034,
  0x800a7f001ab88080080535d0206a8802a08016c31b2984803a0d632000362fa804003e0809deb003388804005b968004808001a3615648804e080175d1510d48032080ca37002a2880220808da70045cc806608bfe7f0000a8803608008db002f34800c2900f40072081a9d50012f0814a0fd37402c402e53c001208001394274d0803208080a500067c80be08216230004b0814a0450240012082494d00013880b408017b900b2b0802003b8d00012080e89300010c80420803a7904b06880182f36f8000a047e2c00380800089080013d0d95f500e40808d7900172480880800de76d212c81dc0808639002e24816208003fb12640080ba0a0d8c0090c71434008e261ab000360307bc0008083bf7b0001c4806008018a70023248052d719f0001255041c0036080052f3cca20801a08529790003648432d09118001c65013000186c22e000060815eef0003fc8054089edcd00006c8090,
  0x1f1bb40030080004f2582bc800a08007275c30a0803c2a77b800120802beb00f1748014203f440016080024100e79080120815263000984804208e1d45000048805a08002a1005634808c080254b00068c8166021450001e27d23c00985fceb4001801c07c00840869dff0001cc812a024e58007823aee8023001b08800340805f2701d100804a0802cdb005194807e0811f890018b0802208003f50056ac80180853e1f00033c80240800f7f242db48042088b7830000f0803208002690295f4806413824c00d20db7e000120802a4f00c96c801e01ad0000784bf63000248994a8004e0800047259b8480020800d8d1f31d8807e3bdbd4001e08b33000780800c5b17570080a862afb003ba0bfbdc01aa0806cf500128880f62e453400fa080204d12e83880aa0800f5303a74480040800c95004af480181ea9bc00140cbf017000004800c120134006a,
  0x800d6900201c80203e582c003c080164503c7fc80282a73a4007e0800d3d00cc3080c008000bf08000ef644f11008408000490d7868807a080018d14cd1c80124d1e900034080141b000f488012025a340174084106f000054806c0810ad7000d448042632ac0003823ec3000120def140096080034702f900804e0f968c0054080008b080017538a5b5000a0833d49000048805608000c5080051704822500fa08005d50115f881cac00ac401d8210c3c002c0e14cc012615e8a001aa08199a50005a480220818da5000648807893f4f8000208046cf001b1c801e084cea700011880120c1525500000480100804d1b037b6c80ae0864e6d000228800c08003c7020ee080a408007ed0027c8802808008ad078a688152082fad10002b481d4084b1c300035c80160c5bb00008088b80009a08017cb01d0f4805a080112d0aca8880120806fa300249c80960800cbb00175880300967f800202f3f4800522300c402d8,
  0x36f2d0002001d5d0001c0805a8502adf8806c39486000322ec55c00401176cc001472764c002e0593580044080026535aa90800409178e300004880740801af303f80080526f34d40104b4a30c0072b4805000ba0936151000014808a30e6f805d40218400018ab15f000082bb2000010030f60000c46b6a8000e08913690000c4802208002c5007f388110080349d0006b8802808008590c65e88162080095f5c142c8044127dbc0030080112d111764803408003370086dc804208006fd0038a08020100000d73456080040800a1300ca9880ea0891031000054804a08015490345b0802a0e8d5c00240801c45000b2c81a208105e900021080c00802ccb014370802008d83000a8080017b0413c0806c0a3ee8006008096a10011788096080c4990052cc801008043cf032c94805005071c01fe04c54003ac080144503a27880540800a75072fc08006,
  0x4c28380046087114000c0802a73013ecc8068080065b00799c811208190fd000240815008000bf08000e50386a1004a0747a400960801505002660802e3ba3fc0720084672f0002ac8030080167509f5c48020042f8c0012100036d026c00801808005c9225410801c08004c103070880440801efd001450806408013490010688030093c565000018801a07533400100800bc31bba84802a08163810006c080c00417c0000805279000241df8d800060838b4300005c80040802ce90038c48092081e10700193080126cef14003c08000b3066d1c800a08001cd02ad8080240854f8b0002e8801e074ed4005a37ada8005c01d510006c2430f803520fa74c001a688e2000241f3498001c04b8a0001408227ff0000688004080260b01d490800277ba5c002893a1c40260082e10900005c844201f818005c0801625024be0802808040f9017f10801808009550028e08018,
  0x80114704617c8012080503f004b188002981b9c000c05ef6c00241c88e40006d278e800a60817d470001a4801e08006a3cdacd0809813756002fa08038ff0008bc8036085486f0000408052029694001e0801ab9021660802608036590339048004467afc001a080a0d9003d5880462d5394000e286390002a0804e0b0016048004080345501b4ec805a0ad9a0002a0827e1700056480660800071b2788081740819f3f00085880560807a690002e484d8080c6230006cc80660805d3d006390802a081157f004df48092080018d0141b881360858bd900003c8174098cf4000210fbe000420719bc00160841ce700039080062bbda4001408029c3006bec8078241664001e0802f4b00fd308036084a3c5000034802a080cb630001d080e49482f8000a08004a30286ec805c0b398c00dc080011908005fb01770d001a8f42b000121c18c4005e02dc90004e076c8c003e,
  0x3287c0006141ba800040800c31005c4080e00fdb8000060804d27001b3482040265ac019c3769bc004208010210805b0801e080759100357c800218277000b8080040910740080180be11002f00985d0000409a188001e08664f30001448074080074f00305c80580802669000b9480240800ed50017dc80060800bdd0012c080260c47bc0060038aec00a608000df050b68828208003ad005b8c80ec0800e3500198480247cab24003003043c001c089bd7700003c803e13d2d0004e6ad2540046139548000208020110150c4808437a5cc00d60801f490048f0805008000e507c57082ca0f836c021401a6dc001208004eb00a290802a0801ad500204c802408032350041dc800c4a15ac000c08006d300804c80360807bf100b2c880f20a0ccd700001481e004d74c01a8081ae990002348054080368b003aec802a09ae4800080809a570007e88016,
  0x80429d0067a48024026ff4003c11dccc012008009230019d482d208057e5006d4081ae0800313019dc48018080028d0272dc80b636053800580800ed100145880927af48c01681d7f4c001808063d9006cf480100300cc0062080023b088a30801268afc40064080069d7c205480120800bb700a680802c0808cdd0006e880a02add580140080377f002848804603093c001a08008ad0104f88048081260d0000c8814e080010108001d309768d003c0813823001b548042b6b98000300a2f6001b808008e902be10816e080146f003d9481d20801b65012b10807802db400030330960000c645438000c08000f108006fb01b51100840801afb0256f8807e07d94c000cd7688c0048080416500a7c4806e74cc18003004fb38002408006d9474080808808001bb1ce150802601ba3c013834840c01de08008db14da08801e08023c90016ec808c08019c700d51481de0802d6509b5c8804a,
  0x800595156d48801608008e1469a4c804e0812ff50000c08024c91ed800067951bc01ee29cab0005eaf75ec000e08eef800161d427c00961783e0004208011d103d2fc800e0634400012545054002e084ef050002408096080132d2d1944802c034ff40142d58cb800805037580088080018d08001b1013f09001a030334005e199458012208004450040b480600803f5f01450c802808017f30bec2c802608ba64100009883960800f470042a482100813b2500179c8048080017b3d2a0c800a08001eb0116e8801e08116ad000474800e08028ed0371308024080ef4d003188801c3241b000d20805b4b01599c801e683b50001a2713b40082569cb8005a34d814000608001990e1708800c0800b1124ee20803c080373f000dc88074087a39500010080ca0801aad04fbb4811c084196300040c810049e1d4000e080037761f228805409494eb000010800c0868b07000028803a,
  0x5d3140412080002b056b8080b608048a1000bbc805202faf000300800335006930800803f20000d2104adc000a080264b015a68806ecb85f40016080652f00c3c0800808044ab000410803c0d9288000408000c717b3b0801a06c0d4003a0cabd800060800b9301044c80bc080664100814480fa1b70500206056dc4002a08002e71da4f0807e082203100007c80820dce9000380800053080006748afc1004c08002830bfdd8804a036d0400ea2d9140038a0818d3100018481861beda0001c0802263015dc88002050d04000408000f1013104800e080003d1e7ac0c034080bee7004ea8803608076df000984805a08008f906f948802a02862c002617a6080028082b033000b28800e080023901a76480280c15cc004e0800fd1146040805002c560002a25b97400c0080e12500014c801c080cc2b0051848048335cf4021008129e30004a482548c65b4005a,
  0x808c3b0005e880380803ec9011fa8802a3969ec000a0800097048240804ed2288c013e019f68019a080092b009bfc808e3d0f680018080738500079881be0809203000dac80e4080c3e300014c81c2080074b0112a08006d39f9400404789ec003208004251e1b70805a08016ed020714806020755c0046d465b0001e08091c900033c8024083f7c00f23caa4800c0092af8001c0801c2b000e708042080023926e32c802a08000df08002570b209901bc263d0000180800b9b0044d081dc241358034c0803a6700048080b6080010d01b10c80040812b3f0001bc81d6080101f03f82080300801aff12ef00800a5c121c0006038be000200820a01001360803c0809f8001608421c007e0801229026100800c02f0580002084874004208a872b0000208024081603d0000e8806c08000b33a93c080ee080094907c95c80440803c5b001a9c80a6062e500096080025700615c80e0,
  0x80041b0abbfc808a2b5368004e1661cc004c2d6a44008c5788940018028e64000c0fd2dc01a208001bb0124208054080043f00b7a881b8080006d080089b02b71901a20813b950001a480d408009fd02edcc806a3d8ca80048080010f019758800808006f102f8a880060801de10f48c4801e080b5a30009a0812cc3c7b800460818f7300009c8030a01ea403aa174aa800040800337010ec0801e080019906e73c8036042498002c08023f30bcb4080840813c97001d488172080d837001f4480720802e0d03b8b0800c08003050059888002080fb8f001a8c805a0c2ea0001c084e0350001688050080006b02181880ea045b6c00d20d26d000b8083c7a50004e081920800dcd05f424800c1c601400200805c0900dfc48012170a4000160800095080051b020a0d00120802a4f0421b080b608008ef0d2f1c80060866bad00002881300802c0f00298881b2251c5c010802b18c00e208116b30001208024,
  0x8001510298b882e2080496d00034480f6928af800060802a6d00a1b480400804c5501992c80147bd1fc00280df704000602b8a80024080001314aa5080300800101038df080240bd918002408026d507da0080120801d9900b48480900809f23004b6c80e4a06be4004e4692d8000e0bf0d40204080a1ed0018bc801808603e30000ec81740800607039734806a11a648000c9861900030080c5750004b0800eaab624000a080003d08004a90a2421003c080254f00580880860806fbb0003148040080de4f00060c807803801c003e08088cf004cd0801c0801b370f78a880266df7a4000407383c00261a0ca800fa08079b100342c8336097368d000018817a080beb1009cb481e09df28400020800b99181340810e90a91c003cd1a62c0054080bf4d000344800408004cd0d3c8c8026045bf00004597288002c08044bf0183b0806408010793092e880c20e5214003c,
  0x8003ad00b2e0802408017e926620880d808011e703a188804e080018d27330c800c29dc54003608053990196f880780802b9903f8e880cc248dc000d408005d101b6988066325ed400a61f2000009608000470bd9b4817c080323506caf48070080015b080033701af7d001e38784001c208001a50ac0bc805c17b6f4001e080975b0004288012080038f00454c8034080049302b16480e40800071080009db7e79d003208009774a7590819e08043cf00092c803605bd9800841389e00138080368f00103081240805585007f6880620c7214013c08018fd00455480c806583400400bf634005a080ccd10006d880080800283043eb88168080d82b00543882880b3b8750000088006080836f01550c80401a7144001e080534b01ecf08024420468001a0800241080045d006eb5003a0800139096480804808ceb0000c0808a190054a8809c3955200042874eb400120816baf0002b8803c08010c901c08080121985ac01b2,
  0x8003290800649005dd101009f9150010e07e60c01aa080085f00450082ae11fd14008e4835880042080011b08001510b6b450038bb5394001008008331149b4801e080082710fab880087b0a1800520800305009e34800e171de800dc021c90007808001af03f54080180800c0b02b230808c0affe8008808008290020b8809205ee5c0186080078b0601a880840830e230003d080fca47cf8012608002dd0059e4817408000f1080041902407d00b2080007fc2d360800e07d1c4014a08011830097d0821a081ce9d00012c800c58a5a4000604aa4800060803f7d00b49c802408059030066e4802c0802717000a0480760801fb50219008002080050300a46c800a08000e5080042d0297d9003c0803b1b0019b0804e0815fd700207c80c0183a1400420890d000980ad7e002e208020c5068f7480ea083574300008881bc0801bd9001d90806646a71c005827d71c0002d93ff000361f2cc40022,
  0x801bd9014334830e020e2800783ab7a8001c08230650008708138050ac000c008016072a4d40808a87fc9c00da08fc4610000288004080005908003d10ec5b1007e01a0f40020c807c40042080ae2b001010808e08882a100012c80c61da798000604137c001405b64c001e061888003008001b7080668804e08010c10d3d24800c08004cd05e0cc80061024480066704504008a0cd6d8007c112c200120080027708c0a080ea08002e3005ed4809e05b7900118082ede9000120823c0801115001ee88178078618009e65993c0028ab5f1c000e04c6f000520801b47141954801a0673b8005a080152b01d68c80480ca6b2b000004803c787984019008052810002ac80b47360bc00ec082f5bb00032c800cc976c4000c18911c008e26e2f0000e0703e400060803ebf0426c8800a28d9040030080007108001b112a7050122,
  0x91da5b00001080040801615000a388006c9cc240032081cf0f000298800a15bd6c001a0802051006250803a0800fe92daa04803806cac4004234bc58003c01e5900108265d2000220804fb7007104809208001df08001e700b289002802c2c8001e08016a903756c805006a60c011808014450a3404800e0ffe80000c09d2a0f0000088042084dd17000244805a080524b000eb081120808af10103bc80f846b9bc00b229efc8016a06d75c0120db66a401c011991c00cc0800685008de4801e0800059114330801a1437040010080a0390012b481e60805fe30002d081b20800af30052ac800604f24000121176ac000608139db001430801001b7b000a8be2360003608019330648e4803e171568007602190c006604f680005a43415400543c3984000c080026901377c807a2eccb8002a02dfc4006c0c89cc01fc,
  0xf675400120802f510115a8800408417dd00021080180c7e60009008038dd003600802008c3c1900004080726977d4000407b924008c0800a13070b1480f0080017f0646ac819608082b101521081f40801319003de8808e4422e40080080017b364e04827c087177100012480040884b3300005480840d023c0030080625f00e694802a1e0e10000c08011a70c09d880742ce3d00028085ce0002008017e9013e20803c0800115080017f22bfc900222eb384006008d920700003c803c08022f700882c80ae37b3900090080013d02f610803e09635c00580e9a9c001808001610d1cdc80740817239000254805455a5c4000c153f6400a608003fb0e2c20807a42efec00820870e8300004885f04597d802441c4040001208d8a9100003c808a08133d90002b8802c080098f03673080585e470000320a4344000c22970c006a080010f1ac1908032080035b7da28c801e,
  0x8154d500099c800e08003cb202e50802eabc354004a0802ec102098080060802ae303e59480160807e910008888002080139d007a5c804e0627e80102213ff4003a0802cff00c930829408042cb00343884580804393006b088054b32cf0007e086cc07000154801608006bb013098800c080ce4d000330800e080090527814c804c4033bc01220a252c500000880e408006ad0223f08030080002f0d68d0808208001df0dcb5480120800851065bc88014080187d0461008016b17efc00122874f00036104a0c006e0801db7008948805808004ff0f3d6880143e05d0004057c210000608005db4dc04c8086109cb8001e0803ec500e0148178c740ac014c080708d00b434804c08002e30538d4800e0801d3f00248080640801a93001728800808036f700a7a8808a07faec00060880519000098807e080129710b9f480721ddcb8006a08017230059c480320bf090005e03b91c0294cb36640008,
  0x22ba5c002ad27080004841151000ec0800b1102c3c8804c0c768000cc0803167001c08815008038d7022ff884ec105ab001bc02bab8000e08006552756bc8024080445102fd4c803c0801cf9000ecc800c08005fb6f1abc800408001a5009e648018083599b00006c809806d114003c31d8b400a208871d9000020800c0800115013a18800422104000188c7810001401e0e8006a08002694f3eb480200806803001acc803001e82c00163e3a78002608006b9022d2480240a93b400720803c6502b190803608047ed007b2c800a0804d2f0026108002080635f000764801e0809c67000250805a0804307003a6c813008321f10007ec8098112e5c0106080020b04a7c08014080006b174b0880a032350803da0e6e6c0010080010f03255c82d608099f100025880fc08010910209a0801a08005d501120480240e8a54005e0801c8b066258808c0a1c30003405a618010e,
  0x6ddcc00cabec56000141154f800b808024f7000e2880ae08007450067ec841a08040430004088050080013d08003770228c9005240652400320800cb90056f0800608003f1028c1c802a0d5fb0003a1f3434006c5d4764000201cde0008208006790b688c8086080875b0090508024c3e8a8001608009e327d0ec81ce023e8000084d1710001208002ab00a604805a0973d8f000028800a1d6ba4041c08007550a40e4824c08007130219948012b21210004601f61400d408010211b1624801c080019901140c806e08022f7077fc8803408018eb0475e080480800869018390802a20a36c005020582c00600801837204b4480840817c630019c4808e0f90a80018080138700535880680802513000b08801c18d44000a40800a630047c880280845b8001e57f234002c0825bfd0006dc80060800eed17ee28803a08005b30224dc801a09965b5000020801e5fe1e40028,
  0x56eb00003206a91c0006080b7f5000eb0827035acd0001e01e43c004c0800e272b2b7c800c6175d400386042ec0040272ae40006080172702077880b0080f7b100014880b27737e4002a0800611006a50803c0803be103910880420800d81022c2c803607ff3800060800427007bfc805c08cda4002e0800049080023b070cc90054065e8000080b7bb00022080065501233c809013686c015e080c3850024d08372080014b01354c8342080d5b9006fc88006473bb4000a080160902ff58800e081ab8b0003ec801c2d29c400320800ed53eb5d0801c0ccee8004eb2d55c002aa68ee80078080071f0183a8803c08000111c908080180800e17010e30800e07af3c00e2d642b00038136a0000dc0b3e98002a1896fc0006845a48000ed1a09400fa084688b0000a8800201fa24001816c12c002a028c3001ce,
  0xa77b7c001408017e9000ee480580800fef0066fc8026080cf61002030800c08035bd0031e8822622dcac01562625c0001a0803059000d84804e08023b10d25308024911d98007c080327b0007b0804801e1e005220801ee3004464800808000f1022dfc801008008cbbd64bc80360800347328440804e080113907a4cc801201cb0000500817d0d000520800c08044f902c948806c08004fd0c21d0801e0802f11005c54805408004ff01de2480120802ecd001a18800c617db000a09c7dd006ce08001bb06b80480640801f8500f96c81bc08000df01968c8018048324000808001d3080027700c88d0040105f84000e6f108800460848dbb0001448002080009d080013903a2c9001208003010358dc80403b796c009208000c501a800800a080ba40038080867500ba44803c0fb0e400be0803e870126488008080038b014428801c08f340015e22d74c03246fa0b401180679d40152c38ee80034,
  0x80043f0096a0808408642800fc672d600028080048183151080fe080065300598c800a08000d3080021d135c01001a0840a3500004c804c0800d3d00549c800803c5d4002a0803637005d7081c0083e8c70000908084080127d02e9c8838c247fd0005e08010a5004794837ad13480000a0291b40012081564f000f7880440813db30014c0807ebe0624001c1f5bac001a06a528001880f3080016072f5400a809a764002436e2a4001aa8e270004008016c3000d50800c080230b08de28805a0264e4001e080125f169d88806217ab54002a08aed69000050800c0800f5903c0b88034080049d00d470806e08c2f6900002c829208000e302edd0816408830c5000098803408002ef2ea9a080360801ec108f16c80c21c06f0009c377b1801721de1ac008c75b80c00ae080af7500026081060801b91087a1480a20422d000ec08dff800280565c800ba,
  0x8f7d3500002880160d232400620812ce50003e880400bcf88006018ed180030081abeb001278806664e3e40174080230902aec48128c26ef4006a08085db001a70820c0bd248013008008dd01819880080802db30005c880360801c19006ea4806c080020b0121f4803c083d9090000948078b430c4006a01bc7800ce07623401da0daca80010d61da8001e08040df00152480cc445fbc002408008050022bc803852457c000c08007eb14548c802a0243e0007e0802e2d001504800a080006d2b0a7080f00800cb5001ef08012080044305cc048036080029501f260804e0803055000a1481c2080082300690081220800d1f27930482bc084db6900003c8020080081500d9fc8006588f58002e03bcac0030080269f0222b4808c97d7bc002e080032905a82881a0082fd170005a8801e08864c005e080585b001b90802a0801ecb09cfcc803e08020e70cf740802e05a5ac0002,
  0x80050941b7c880c00b1f08005e02cdfc001408002090889e4800a26b11000320804e5300038c801809ae14005206b418002a080a4ff0006e4801a08009e32c0ed0807c09ebb75000018802608017e100dbc480be2373f0005a1b54cc00b640ea3004f615c9fc002409cd8c00c80802b55004424803c0376fc024608000290800185229a99001620b5b4000c962a0c00320f7a6000940269280042080068500498c801e46e258003683c40c001a91be380006043004006a080d343000348800c08030bf005b2080060801d9f004584801e0805a3b00f2b8801a1a29b400360f6b9800820731ac003c13e0cc000208ded7b000028810225dc1400483244ac00820b63a002de0800f7f001924800452d55c002a080030502cbc8803205bb44001208003ad007480800a080110b054ad4805a298ea80020,
  0x31ec4005401d5fc002853bc7401748d5004003e08003f10815c880580800527253a2880a40803f0b001ba0804e08009c7042a34802412c98c002e24be2001026828fc00020800f17002368804c080185508ef808062080545f004e048672080368b00e608804808060cd013da8802208049970359dc802c658bf4004c235d7c006e051668000a08005810a1ebc804a4e16700016080134911a24c801884bdb400142cdeec002411849c00fc3dfa2400700658a40090080021d0bbfd4800e0801c4b0c3fd080420800241006c44805a3c70780016080072703447c802a08613cf0000d8808c082f1a30002e080160800d1f0014ac805a0800a1314b5008006080041b00576c8086083abd7000068803c08747000a00fec7001c80802d4d0018608246080013900c5f482c6080041b02fe4880e4080085302f440805a040b1401840801273024c9c8032080df5b0009a0803c,
  0x3570f800820c0414001208036d10758a0800c0809ebd003c18800835f818003035cdb8004691ec24005c08babdb000064807c08079cd001e6c801208003b308003f5003fa90002b16164002e08000ad08000e9655519009e0801475002f8c80063349f000040f217800fc080018d010950821cd32a980062a3da14000408007db0656648002080474d000e98807c15f870003201c4cc001601c200000c09869530000188002080b1a900100c80b2080166906a380804402feb8006c098b600016085bde900029480320801e49068290807c0801f91003af8803c0803b890239a081643119d8034609b03400aa08513eb0000f8809a0be9bc026002a4f4005219062000240805e9f000408800e08047dd000d64803408000e90d39448080080bab500965c806032d7f400341fd7cc001208008e12057e88054be722000300acbc0005406f7380032,
  0x80922f00019480300925ffb0000148018080010117593c801c08006f70ac34481b008003971903a4804a08002bd0321b0800c031f8800a808000a31620f8802208030ef01851c803c1a3d54001208025f9002418800e1230dc000a02c7a8009208012df4289d480368c8e680010269d7800980800f7f0081b880c608066c500224c800a08008cb006a6883ea0809a5500017481d60806ee3003c988006a96e44000a91cde8006e1a3804005420234c000c0e131c006a0800ce5005988804e08004a33a8f0c802001f14400a00803c5b00c0e480fe08015d7082d3080900c6470002a08767fb00006480580801cb700b0c4806608006414bf9608032080393d00aba4801e0800509100900803c13bb1800340800751281ca0800604a16c0054080153d00d26c815c0800aa93deb7c8050080ae4900206c80ca0801a2f00468080bc080032910b968831e02b42c007e080015104237082bc0544080008,
  0x8706550000f4801c080da5d00050480a2077b38006804e8d802dc080033d086ce0815408000e50c3bb88104080004f0b6d50801c02bd28003c0802975010800807e080f07700042c8032080008304f520804c9bc32801d621b9d4000a080038b00dcc8800c08006f102c190802a194184000e1f78c0000c0800c5b5048f88040bea238004a080151f019c04800621e518007c5d05d0003ed25a6400ca298080015208175a300123480225e54c8001408015110058908082080653902055c826605006000885af510004408002e7875fd8820408007bb0ec500806408003a9a10628803c080025f016ec0802008001a5696b80807009c4e0000c080ce93002ec880420800e090ae9fc803e080359b00056881840806ef30007808066d9686c002008006ad01217c8114043cc400340801c1907dacc800208084e30080e080400356a0018808008c3002e9080a20c05a1300000482d0,
  0x5bd244001a0805f77001fa083d002ad8000907ad7e0004208050a100114c80064cfd1000142d66580018080a3b7004a488006080067901453c80120800e5901d4f8807833959800060802b99013bbc8010080099b0bfd24800c148b0c002a78bc400026102f7c002a080fdf30003e0804c0805f6300223880301e86e800b6136e74002208001d3007fc88086bd995c00160800871015cc080960800a63010194802608028bb00d11880180e1dd800243668b0000c08054b3007fa88064080016701c4d0803c08007b5026d18803e080427300642480ba22fd9800180a4ad5d0000088012080b8c100143c800c0801b83021404807e05a0e000480a77b000820800d2d01dfc48032080465d002dc8805acbf78c002a080aa6b007160804e0800cbb01fbbc803002074400422407600088081380100393080680811a730002c0822c06e028006808003130ed6c8805a,
  0x84bd13000120803c54f97800d80f7788004a0521cc000411e7dc0042165168000e08000e301f30c805e08000df06048080562a22c4004808005a711abfc80acbf53a401aca2b5340550873ffc004e392868001a0c6c4ff00000480220d82a000320851b40006081093d000a7080ae08028d907cf34802e08018770087d880540800251028c508050080181d077db080789e078000c40801bd7006768800802129800780807925008578800c01a7a00024080025901c2c8805408f2d95000010806429b338002c02d110000c08041ab02dde880040802291012bd080500800f9500173080040801f670520c88024086a3f30000c0806008000a703de00802c173be800be08037c900e6c4803ccac0a4004224987000201c409000240c0748005406320000302f4fe0003c0800c9d00129882144a9100010a080014b0ce18c834c,
  0xb112100046080103f0011c4824e080275500242880360800ef9001d8c802e47e92000480803899020fd0804ab32654004008012b5001944807e082501b000a8080680804eaf0185f0800a08007bb0035c480543c3fb4000201b5b000221d9c94002a08004e108a3188020080101f15c668801c0800071bbcce080a408001bb0c291880040802fdd00d5f0800c08042b5002058805a0ab41400507a2c54005e2322780072080289f000f0c806051549c000608009850080e8806e080064d00ba7c809a220908004a0802b6f07643c801e065ea800340800337093210808c080058100741880d2080257300097484a408001b72e969481440806e7b003a24801c08005db0e3ae48036080010715984080500a9fa00006084b949000064800a0803463018d80801452f6e80040025d8800306bdb88004e3c4344001e080680901cb6080303342c000180d0f5000c008304ff0008d08078,
  0x8192d30010d0809c7c37680084083072700005080ae0457b401c20800425006d7080f608005ad1142d480fc38e91c01feabcc700396081cbd90008d4801601d7d8001203ff84003221f610003a080202708bcd4801e08023090071a0807e080036d0231848018080028173d394802c041a1c001001d4cc002a08004c70096788048ad9388000206b5dc000608004bd111958803c0801f390798108058081f2a1000660802a518b14007808008150056f480b4080020b06974480aa0800e95001ea0803a726b1c005008036050008b4809056ca64000a08307f10006a8805a080005308001f705406d000608203e700010880500800f47624c68801649cbcc006208000890a2fb8801008259d30004f88024080002b080011b2d3a21003238f28400945f19cc01386689c4011608000fb08004430394590204054550001c0c4008003e6bd484005e09d2c000ae0800565015f2482ea,
  0x26c40001e048ffc000e0837567000628809a555c9c000608011390592c8805078b378000c08003f5099bb0806cd9c20800a00800a674384c8807e23c16c002611b210002808000174fb6c08576080025f174c9c815c067a7c004a080bcff001f48804608004c700f27c806264f438000c08ad6b7000020800c080035900e9788072821bb4001e0d38b8003408000e908001bb0a1b810030080280d00f4e0800e4eca24004e0843c2b0001b8814487682000220808acb0090cc805404f3a400380685dc000c081c0550009c4810c291384006e139af803ee08001750106d4812c4425e401c808001af15f9b4804a02fce000d008003a103c18080660292bc0006088f5c1000078800208001f30ef084802e04f698002a08936400080858ac0004080263f00090c80c81b5054005208066730003a880a4080039700cbe080040800b1100b5388014,
  0x112d34004a175dd80046080e37500060c82a84df654003a0802b33036c188084074070004e080015b02817c800c042b4c024208000b308000e501448902c49911300016076df400800b2a9c00cc080179f0080bc801202cdf800160800a632f60648020080357d004acc80100830af30002948048586f44004ec783f001d001ca5000820700ec00600832d5f00021c80260801c4f006820800c0805d95010d38801c568890002c08016af0987b8800a08008dd001cec80066672a8008c0800dc95923c0827a07fe6c05465697c0000275b08c005a08021af000808800637759400223cc048000e0807c4900022480a21d69d80082080004308000951bf51d0012080028717b1708014062bb800600801b31054ed88040030528002c08026b30cba5080300800265370c3080224eabe4008c14e43c00400803a030010d48098080011905f44c8022,
  0x804d830010d8802a08030910786a48084081c439000c7480520800f31002598803818daf800ea1a3c9c02f4538aa4011a080050311f0d8808e73854c00a489663c02dc080101f000e748028080012508001910577ed00c608004250f7e3080240800cf700d218801e08004550365dc805a08b0deb000018806008039e5000438801e0804adb0003fc800c0803d730004bc8026058408000c08037610013008052081193f00213c801208003ad01b5b88012080010d7009a4804867a9f400080802bf9002b34801805716c00782a2c74019e0b375800660b14f4000a080c119009858801e45009c00201bb80c00100801391030dd480540a8c5e300000c802404ec540096209e80002a08086d7001b6c804e0800a130437d080142503580004083a3870002a080d808007c908008690023d100360802c3900087c801e08fe4af00001880440800295485a808048083270100067080340816d29001a2880246d77c00012,
  0x8538df00028882ee07b5dc004408001910800209009615002208003770bc76080c6083be8d000084801aabf2e000481e12700084aa9b480016080059900276c805405fd3c002c0803bff002ac4800a60706800140392e000d0080017f9ea0c08054080c93d000f1880140800d2105e810809a08065ff00f4d480de5ec680000803565000464670dc00140800dc70277648084885fa4008e080b2630008288056040b7400a609d6e001640da908002208007e141d1148030047754029a080006512300080fe1aa274003c08036070004ac80240cebcc0066080013d18dc8880300802a6500a238808808001cd038bc88284059200008e0800d0100477c80fe788e48006a08c2bc0020080307d020eac805265415000725dd0ec0024080d4050002ac801e0801ce1000b28800e08011fb00c3048046080009508001af02886100188289f0004e08183f50000b48026,
  0x80001f60dce0800e081292f00089c81c81090dc008a08008db007ea080723bd4b40016080016707f830804e08209a500044480140800e7101207c8034081eae5000b4c801801d16c00720800bb91d451080027e92fc007c080067f02c5bc805a368820000c1004280084080246b0158408020080008906ac008042080314b0175ac8552080017b009bf8801c080abf1009060802008a65bf0000208076bf151c003208049d30045b08118166b60019408096fb0015e880b40800209110f90808a0ae814001c8c0ba4001e0800295c08118802a09339c000608005e7165d98802a08006c50a1bbc801808031ff00057c80546b070c005408013270019d48042523cb0000208048ef0003d480280800c0704572c800e038aa000a008010c101ede080e026b0a0002803519000c20800955647b94802e0285300024080007f01ff08819408038c500350081a80800035080009d0f36310042af4cdc0072,
  0x40084001c080122900468c800e0ed628000402b53000020800277080038b0083a5000c05f09c007e0801f85003488807e14443c00280eace400384a26e40064080a0db0013748018082ba6900063c80ec08040610007e48030080045db9f83c807206fea8004c0800095077a3081ee0b950bf00000482e0081ee170001ec815e7144780090080060700d708802e08017ff0b22cc800201a608007c080146b1e9c00801a04395400280821f4005008006a300a47480e8080454000c08c3f402b8606abc001e16ee2800140deb20000408013eb006258804a0803143000a9c802807b9540014080023302333c802a4c2db8002208021dd028e6c80a408011630d2b14802e06363000c80907c0015c0801b550d1b1882b020bf98018808000290d5b48810c080027700ff00800c0a5018000234e5ec00121415c000c00800869092b408010,
  0x73e71c000a174c00000c02c628001408010930175c0801e69754400400800b3f2e0a948026206be800120fc7c4000a080994100168080860828bbf00055480b4080239500248c808208000ef1a70a8801408006535f96e08060080070905906080be08001a5187b6c80fc081d11100017480ec2d987403ae02b4a801260250dc004e080028300e69080ac0803ca7000be8804208010871734b4801402209c002808010b10f1284813e259740012208001af080035f019d250006b3a770008a0825dc900047c8028080014b68aabc801208028510b93e8801e080d811002814801e080009d25431080180800071b538c0800884f7d000580800abd003480800c0800bc325ab3882f4c8f88002fa08000e90868bc81c2080013702bcc88008088a75100003880360805fd500149c800c3c72040018080033b11c1a48004093ec35000024800208074a70037a8803c52e14000124dfdc4005a4794c8001e,
  0x36208800200800fa101afa880100a1388002c080254f01a0808004080065341bd2880060f207c001408001a5339b44800a080802300d9b0806008000c77d7210802c18fdb8007208199af0000c4809a02220000480803e770004508012080129707e81c806c08012b517b4348002080187d001150800c0801af3000ef8806408003f1005070808a0971ac0002080048b006218804c08044ad0005a080fc0800ffb036288804e080629500030c81800694a402a608001b73cab00801a080aec500032c809c080028702a9dc80c631fac800fa08003b306f4448032239350004c0805fb3000768800c1800007080002b6a5901401408004430073788078296558000c1355900076080083f00594c823a08000df042db080b67abf54003c34d1d4005208041110005b880080812acd0000e88012082ba6f00008c803097f09c003c08811df00002c8016080004308000c18f0bb100cc0802bfd001c0880b416d13003480800cb90026a08086,
  0x83f75d0001d0803c427e280072d568d4004c86910c0048ab1bfc00080af01c002e0501600086025c0c00720bfed00006043a74000c1a1f4400728249d800042e06e0004816c470009858ca200010081b4250000c08282b070fc040e08001cf0a8f60827c07baf8000e2088ec00180a48fc001e0a3fa0003c080c56f000128806a0807a2d00a7ac802c080049300433c800c035ce400284d44ec001408c4e67000094801c080010f1314fc80440804955004394807c080041bafda6c80440920fc001601bd800032083272f0003648004080109d0028ec801a1b84e0003608003fb0656cc805e080d9450009a880c808002a1009338800c0d7bf000d808003770065e082a66a86f4004817578c05b21b502000700800065080023b092041000c14afa8002408009e32113e080200800e210042e08034,
  0x800ce503753c803c57a4f4008a08000df08000fb3d93c9001e08127210044f4800c08000e5034cec8054095124003004b45c00b608098fb000200818c08e35c3000028803c08015c50050f08220080042d005790857212385c019c66d4c4001e080102505d4f8801808015f70019f8800608b47e70000b48002080025f08002e7014fa9001e08008f9018f7c808803cbc4003608009f50070e080120803df302934c804408278400660913495000028807008448610000488006080035b0725dc807404f3f40036c4dfc8007e08002335b82448030085ea6300004c8028080a2d70003b4809204f4780138081a0f3000578800c0801163000fd08010029c10001e035b4400aa0800107080044302096101320800c5f02483c801c08734c500008486ba08046b1008670802408000f103c6188054080139f057de080321ea27c00180805b97000bec806408039eb0007ec80180341f4001e0418080080082e87700020880b808000ad0593b8802c,
  0x80ca55001c2c801a08bf1c70000288012c330ec002401a68400961ab790003c08004e101955880222f3634001402f23400460800083027660806e19161402e60d68a80102080089b00527484800c8a3c000e573d88002e080307d00218480086aa44c002a0802225006928801608122750001bc8056200000745f28080520800e170231cc802a0802c93000be8806e08012710018bc81420f2a48001e0801709000bac801408113bd00027480187a95c4000a080056509ca80800e080113900156480120b84c0001e112aec0028cd8534005a08001c9014a008050080074533f9a080a208008330486448510042b5c023a0800a13002c6880d8aac6d8002208001df00cdec8002127730001e497c6c0034080cc410006b4801e082ad0005608024190e887c8096080033d004438801007be880080d80688006a840e1c002a080388f015090801e,
  0x46489c0066d5eac8002405fe60001e08021a10006f4800c08003136582c4803a08039cd00ab18803c08000ad08000b51b79210014081315d0003988048354d88000c0801051113830803c05acc8003c3391a000060847c4000c0817e25000d3c8006080b6ef00193080240804efb0006588018b2aa5800042fd1b0000c124ea8002c042100002a0800305007364809a080025700da8880bc080021d018a00801214968c00040809f3700bd54804417755c002a08031c3000538801202e7b4001c59f0c4004410d31400181a3fb400f0080008b0800133120c7d009408000c108002650223bd00de16f7a00116afcbd401606bb5cc03da0411800066080061100f9ec80ae080044f04df988030069b78004c024060000608024d7000e04805a08020e70155a0804408006c579f89880340800c6d0012f080124495a4007e0800f6b0016508072080ce510007ec8048,
  0x612678007a527b94002a257aa0002808048cd009c308060080181d197a30803c080038b011b98805008008ef4534b880700800151027c78805a08038d50398ac806208016e5087aa0802202a144006c080689900321c80320800115016420803008001191e154081840ea888002a0803b9b003e1c8020a70fcc0028080122b000ffc802686de68003a9406a40090172bb4001a0806a750020c081420f7bfc0144080c83f00894c839c080cb1700204c803208461cb000428801e0802fdb0078bc805eb507a001106cee000114080159100287880720838bbd00039480120eda70004c0800c893328088066434b4401980807e9b0048cc800202da7800540966fe50000108022051ffc00363db36000140802b7b08df98803a0800b03180e34800201b8c00042029fd4000c08000ef02a7c4803a08053fb00f1b082ca8909dc038a01c3980228080047f00f0788002,
  0x8005cf038f1c809212b120001885afb000cc08003df4916a8806a2f594401be0800f47004ac88118080116f002f8883c6080319f0010a481c208000590423d880a80802a2f0501a8803e080735b00f974801808206d10010fc8004067af4007e0804d95004968806256e46c00060800eb723c768800c08085ff00122080900808ac10001c080069959e40004a385640038080220f00cc74801e0821563000c80803008001990b27e0802808003b32cab70801a080019108001d30b7b3d000a12e4780056080341900fadc80120800af109c4e880100803145001db880561eee8400de03b4d000e208258d90003cc8050080425301d1a4807008004630b5be483f20800b5d08b49880305139c802ee061edc0006083198500034080584b1830000c0811f6f003a38805a080229d001104803643c9f8002a08002e300d854800c2fe074001208002ab1921988048080327b02e3688050062b1800520804e9b001e848006,
  0xd546a4006003f7140078d540bc00300799a40014089547900002c803c080008b0e55dc80480800bb909829c8028080010d031bb4815e08003fb153bf0837008205390000f08030081154f001a10801a080634f000c4c803a094e780032080264b00065c8058080055d00a79480783841a4009e2eb66800a01093c800140800d8b4bb6c0803604393400c00807f7900070c800a08671930000c0801a0429dc00481e43b400a6081d60b0003f0800c0800b8d392e98817408011690062108246768024055a03eff00024080b983004bc88034a7604000200e0c00006c082cb4f000058802e0800c6d07815c8006b8e6c000360801b41007104801401dc6c00b839b8ec001a080a475000218801002c478005a032cf4002c02196400a608006ad005430800e0808eeb00191c804222e190003608001a50800463023df50022080011b2ea4c0802405b908005a,
  0x25804000ae0808e01001174806a4fbdb0009008022db011790803e100005309f4ac802808058df001af4805c0802fc30036448060983e0c033453b94402b4179134011879692c0104080135d033dc4801802d9a4001c08002230a0c2c80020802b27003e68803c7d00c0001c1c36c80012100000b849e64805029cb24000a08000f101a310800c431aa800c8080763300fbd881422a576c00420808f150069008018080005327e5b0818c080095f1bfaf8804a08029ed0bfe6c805a1a8d90000608003b303b68c800a12039000aa08013190047a4800a1aad3800d408003130de7c0808e080038b080038f00b57500564a4368016668e9d401d60817e4f00250081da093fec0028080205f000f6c801201ccc8005008000b308001a5066329006c1aabe000ea21559c006a082c8510001f8803e080091d1688d482d003e51c000413a97c0012a75110002a,
  0x805f9900c23c802208071c300c150807808000b5093060803e08004cf46cabc800c82d56c0208b3517c02f40805df1000f9c8006080002b0800089077d19006e08012310038e48036a2538000480812bad00019080040800eb101273880600800fe90271c880681232d8004c0801a7d01e3c0801e080013901fcd4802c0379340054772bac007c4092cc00c625ad00004a0878527000124801e17519000105bd97000c002fb5000500bc830000c0801369001a98805a080b93b000d2481666a11d801520a936c0036b2c6d8009a022e3c000e02df08013e0361b4029e080115944f340802c080011501cce8803c17fad00088080001f3409e0803e080004904f684c01c05e77c000e194cf0000608001bb00cb0c819008029f3041d0c8180466614009018e58c00541ae1ac00980803b8100985c802e0801d950287d0804449e4780024,
  0x93f591000024802008010790039348054080050301ef5c807277aed803660af3e400520818b9f0006d880080c70280030080055149cf78807c080157f32394080420808e510005dc801e080089f002d00804e0833c3d00042c80246c875400260218b001840800a21002058802a8aa88402d608dc501000018807a0804f090024a480180806c73000f04803a086ff490000908020053ff000240a665800ac08004cd253a10803801f3a0002a085eb4700008c803a046548001e451aac003e9c8ce001c6311b4401b6546fd80222080035b012ccc800e01c3d8002405a740003634dcb400120800de5003a708054135f2800a651417c000e08020270e2ca0818008000e908001a307e3a101da34607c000a080035f00f4c880b60800d0f217a84801c080033500858c801e2d0288007408001670725f0800a03162c001a08f60800100801b3b009588804a,
  0x10eb1400b2060108053a9acaac00ce14cab8001e07d96c000608000470800059044481000a080f7510008348018080032b08004c700cd5d0068080f3190004ac80104bc93c004405ddac002a0b0cb000401f3ad0000e080026506d4e4804208000bf01a4b0807c08008e10109688092cb09fc00640800a7f01202481dc087276900004c8006080137b149ee88030021568000a08002f59dda248036082122f0000d8801a11adcc007208292a9000c708034080017f00a6088056080919d001b94801202e6e800160800bf5001be4805008128a1003aac80182293c400d87a407c001ea0d75000fa07577400aa081f163000578831e0806ff5000fa480180807f8d00230c808208000b39e809880200800b0328b908803a6108cc0014080064900908c803c080061f0d925c8088056b74001401b8d400340804205052f4480540803f0b027edc80062215500054bbf1280012,
  0x8273d3000c6080180276300026295c8400660808215001d08840ed984c4001c15b9ac0006080074f0ecaa8812803a7c802ee08001990d226c80cc08000350bb4fc815cc59a940066052870001205162c007e0800be1168fb080160277a40012085efeb000180802a0800d810014dc802a0aeeb8008492c2b0001208001010a82f4803008005770065f481223829a800042de40000060a4484002a524e200062083caa300033480b8025ac40044080276d009d7c840c0f7554016e2af2d000bc1157c8005234b6b4003250ac5000100800059080024b048991000e0813069000d04800408000df08003050105fd005633668001000340800012080063d0347ac811a0801511008778800208003b90055e4800a080011b0b01f0803e08008ef01939c804008036b9005e2c800e080045d83d87880120ab3ec00ee0808957008dd8808408031d5009c90825a,
  0x82d9f70000b480260800c9500260880d8080480b0044a882260af56c0090093dec00320805f33001538806002be38008a211e0400480803a2b0005ec802e0800f250028c8800e07e41c00540800e6b00208c800c082e34300008c802221f768001a195d840130080696b00024c849a080224b00aa90800a08003730ac2548080bd97b40048080ab01005b848028395b4400020804291000568800a080085301a6c4804a08014e700a63080466a0d040018080275500284480380d625c00c4080166d001e9c800e6f2ea000a60ffc8400507e589401a209045000060b3c1c0002134f20003008177950015808022080038b026574810e01eae00044083112f0002a880d608000f11abf2c8116403cc000604d74000006080205f0080ec8042d57a500028080011b08004b103516100120801fa500077480420808a4f001788808c206ae00022cb6cc4001e,
  0x81acb700026c80540a3e5c001c08029ed005f04803c08022910b100c800c080833500e18480240800779009dbc800c0800f6b02e74c803e0806439013ea08004080a9c10001f8807208003e500572480240803445030834805c06d54c04269980380136d1744401e20801b6b091fe880ae08000ad01481c81920800bfb5f3728802a0801cf3002804806a08006070205b080c0080067f01c6b0801808026650a93208014cb42f800a008002bd011778800e179b24000a080026b006198802408008f91a358080140801a230e0698807608a79510000848012080179b0026e8804e0773dc002a0801655012f48809008002ef097e1880d208002391f94ac801455de9c0040083b47700024c8014080319f0172cc826208001010873008306318bdc003e0dab78002e5b200c002a08021f100ab48806e7dc2f401360800b5710878080d808001a500cab0801a0bf5e0f0000048018080061f435c64801008025b100222c800805506c001c,
  0x801a7d001ddc8006080007f05fcd0805408016cf0009a8802408022750ad160803e01f3dc00160d9188000608185ff0005648044176dec01600f22ec00c80b75d4001e0801f010022d8802808000ad01e52880080800989003d288088080dc9f0001f88054080754d00054084f20c2afc003808000f1080013700ffdd008a212788003406a3b000ae0261cc003c0d83540006046d70001244b38c006e99f0d000240abd28001e0800b2d1d1e3c807c05343c00020800c738e7c9080300800d0100d9f0802e0800b0300411c80260800da3019198805a241b74001e082a52d0002d88082027a5c00b64fc76805e208008f98f9a448138509884005201c7700018080018500be2080540802ae302ca4880320802753009244801e080143b066658801666cfe40044080032903eca480603b8ba40016080042708004c700ebc9003202838400760800869751fc8803e,
  0x30f74802463da6e4001c19419c001841333400120f4290007808000539aa10080d208005271662b4806208011270038a8805e08011a10051fc804208d9a800980801b7f08aea881ae080065500e754802c0804cfd0016ac800a100004320d4e08012d5593400020802a4f001718802811b93800380dd3d8004e08061e1000f44801608001d30c3ff0804e08005bf016c2c805a05bce00078bcd93000200306b0001e080029508002b30187cd000a080010d18c360803c024888000e080438b00479c8028089c87700009c8024c0fef4013405bc6c00100802a2f03402c80726d7a78031a031d2c0010080271700086484c80800649281afc8092084b977000040800601f57400361f3d48002808008051ffc38800c0800047041be080080d0bd000180801c27005a20802a071f9c001e08002dd0557f080be08014e3003924800808000e9082e04800a08011d7002610802a,
  0x80002508000591036c903ba098e0ff00000c80ce3aabd80070080003b08000df03fc19001e0807f33007c5c800685b660008c03af180022080ad5d007fec80b6a31c38003608ff2c000408003b301284c802a13779000501901b0000608004a3016954805208003550804c08030080003ba2d320801449838800160800f4307f7ac80148a779c00a208068ed002420809008001b70800529016101009a02fe7402f408004bd02184c80023fbce0003c033658004025a6880032080067908d5e4829808098f5000b1c822808056b1001644803c038bbc001809859d700000c8074672c1c0142035c70001a08019311c1f5c80720802c810220a8804c08033410066c0801a0802803007b648022082fc09000558801aad2cdc0076207468003808012fd10adf8800cab8ce0003011e1c000ca85cdac004a081f10f000aa880180800d03745f2880d2766e04015492a8ac028a,
  0x4f7cc0046080766f010e78808c08006d378cd0080480b9530000a080006108000710f84cd01e0611e2c00ba03aa88001408005bf0bd5008010076c20005003af4000820800c6d02a62480140801855049d0c80300807d770002ec8016069a3800800800a6fa7ff18805808008f92710c8814c0276400250080268f000ea081fa0800e8f00795480de0b5f3000344a1018001e08000ef0376ec80060c1d400044100ac800061eb3d4000a080005308000a30457c900ae5aab9c00d208013910010f881b808004550275f8808402ba20005408010f100a4a880540fbc500034ca3fc800140800599146cc0800c3369e8000ac03e040032081bc8500031080600904cdd0000108084134368005a08fc479000014801e029888001607e18c006c04cf2c01f208023ad00207081220857a6900004c80161bd6e0000c08074e700dc688084080119b1300808114,
  0x800455189edc807a088f2c1000028809401bc3000b608005e7047a2c81087cc3e402160fa478037208007f7004754806c080089f214f848034acb80400120831b950006c0810839b6d0002a81633c004a5dfd480010777a380032080154125cafc809c081cbf700141480be08068030002d0800208277670009d48010080474b00e94c803801fe04001c08000472179a480b4080484701617c805a08000d308004810452890042080024119c98c8006029ef8005404a0d0006003cab0000608009d9283aac802a0803b2d00a0b081f4080e5a3002ed8806008004bd008c48806403ada0005a080130d3e35ec801e2eabb0003624159c010408013491e331c802863770401640801b2f00091c812608021730760888328109758000808bb4b1000038802a17d69400281e5ab40012021210006008000653006308074080017f0275d8803403b8e0003e01f5ac0060,
  0x1fc394009c2b05d4016c0810fc045c084b2930001a48002080485904382080640a0098001eba54240006080033d3852308104080e48f0011c880240802f27002840808a04b72400100807e3500863480aa08000df0d3aa880780807a15000f3880f00800e210015c880fc1a6d50005aafae9c00400a3f69b00000c80240803f590013ec801808002590e1204804e080004308000e90420a9006c01e6900032080018d08001a300b3ed0066042ee0009c0d604800341b6c00004e08003ad00e5bc8072046f8006a408034e100c158800c40f0a0000a01b324002c08137c900040c800a08001911c9b60817c080b61b000248808e080009d02817c8066080004f5daec0808a0802e2d000f3c814a034d2800a4124db000180804c1501fba080040802cdb01d1188014a56e30000642c17c003608028df00060880965f03b4001608025130325208030080b4dd003240800808003b909853080b2,
  0x853d4003c0801b2500107480620815f29001c18805a0801d9f005b9480120801da507e770801c08002f5011988803608081bb00153c8020128f44007e7b9530001270fb1c005e0801a69005df080200804253029e10804e42fd0400420455900048080001708000890df701009a0807ba10047ac802c0805eb7000d3c80d8212d1c016c080d7110009fc82f40d551c004e7e9a38031408003b30251c0804e08086f50038748064bb440c006e08001c919900080220802593002934803294ca9800060805d6700113c804c08000bf08001c10e823d000e08009eb001b988090080033d0ea608802e0801b910386dc802a0808927010428805c0409f000240323c8000c08683dd000050804616812c006c133f740090133d94001e08001070800151083a3100081d4f200066021424012c55c90c0048183adc015408018371b3aec804e08a5580002080d1ff00020c802e08016eb000ca8800e,
  0x25dec001608009fd0d4fe8801e08000bf1f7ea480500732040010ccbd0c00de081c5850000c0801401a3a8004e04b79400300803d7b01100c803638abb0005205829c00060800065080006b056b810086080015108001b1156485005e417768008c19aba0005a07feec00664a39e000ca4cc4040014a7fc4403b8080079f2917a482b8109e2400ae05a1f800860e871400821036380014080202d0010f080701b14d001f408013f30020088016080003578c4448026080b5790005f0801c0250c8003208092ab00307c802408ad7a100004c8082080037305dfa8804a080b15b000584803c024764002295c20800788ad1b8003c0803be3016650808c0800025080051709231900660840b83000044806c08089ef00254c800602e9d800180803a310022a8806c083c78b00014083ac0800f7f186438803001cd880036080137b003744804e080159101c980855e,
  0x94e3c900001880d2080d5f50005c4800e081019f00342880460802dc502118c8056090b295000040801e08190510006d4805208005ab601da08014080ebab001c4880189f73480060793768007808028d5041de8802208012312a389480320802eeb001a30802208003c700a0a48006080161301116087ee080f20900012480a85536fc01562d7bb80018080092b6b7a188004173790000c0811821001848801e8e5bf40038554204005217a7380020062848000a0801cf300c7d480380803551024f2c801c08024f7004b24802c5c63ec00a601a208000c5febf0000c1c07b8001433c8f00034027e58002c26e51000ae676f1c000a37e540000867967000220803ba7000bc480960800137032c40818e0814275002c4482c2080007108000b581b16103ea08346ff0000b48080080067f00f56c802208f191b0000488024080015d0800175168fc10006954c6c0006a7cbc80002,
  0x81088b0002c4824802b9c401ce080434f001ae0800c083a8610002488102080ca9f00026c81a80fb7cc001e25030800560802ba50132048018190864001215bde8005a080659300b8cc8016080010d292f6880560800ddb0162c480280805bfd00738c8026080246704b1d0802e0801e2b0991d480ae42487800b608010854c2a0c80786cf05c00940372840048080080f00882c801e08003f10405d8800270b11c0064080178d07b3fc800c2c751c001408032ed007024801e080191501580080221fc01400e60800761002a10800648499c0088080021d01ded4803e0807f3d000688800a084b8770000fc8048154764003208000c702e73081000802c930089d0822805d900054e01e4c4000c0e0494001008007b500789c804a080e6090029f8802e080031d08004070123b500024d3b18000c080273700f7a0803008045bb010540809a08013270a8414803c024fb4003051e25c007e,
  0x1f6b0011c085a5590000b88088507318010a0914fc009a080076d00444083080803d370109d081f0080253d015f9080d2080013d08001f303215500080856fcb0001948004095a0c00560804d8d014a0880460800f7f00f5ac802408003c70069e4804e080076102533880620800bdd0205e480480ca2dc00e40e6b7c001c0808ebd0002ac801808069290031bc8032239cf000244919f800c038f6f80076bb96d400f20276280034080684b0012f0802a0237b4005a080002ba0abf8803207f124018457405c0012080013900b748805c080277301bac082860800397022dc4821222ff90000a757dc4005a80cc280048089176900007881080442f8001a0c0f1c001e08001df009448807c08000e3051b40806e0396bc003a08003fb005fd0803e0806f7d004dec80280800059504dd4800870a104007003b4540006100017501c908808095a2a8002e,
  0x800a930068ac810a2136d0000c1f55080046080d1990024b480982fe12c04de0bf04002dc9b1d08001e040adc002068372c003021b6a400fa3915d8006c0801c0901806080080801b370061908036756bcc001e0210b8002ec98db400480940d4003608010b10026d08032080062f3b776c80280a5ffc0092409d680048081363f003038801c0815f670017708054080160700640880b4ce0460001a0801933002044804802d03400120803df3024748806c0801f4b01462083de874424032e08fd780096080dc490001748066080003d05cc7080389415600022080026b13493480bc18ce240046080103f2b15f8805c0801a7d0195e08040082fb730007e080200811da1000be0805a30578c006608000c50800251022d61003c0b8208004c2560b0001e46ac4c007e3271f8006224a4ec0052080007f080049d0290d10090,
  0x8014e716c894802843829400360878ca7000150800e443adc000a080615b00798080140805ffb00da68808202db34001a08127a30018208024460168008208002f50138e48002080156b01b07081de0ba2ac002a08003df0eafc0819a3f54340012080abfb0026488004137fa00086080078d208edc803c226f340016080006d08000b5029a91009008003d705fbb0801e0801ad500669c800e080041b0aeea8800a08008dd129894810409d5ac002e051fc0006201baac0214082b26b0009b4803004a25c01c4020204028e01aad0014a0800bcb0018ac8042274168006008005d119afc8817408140e90000d0802e789d14002c080045d00fa3480301406cc00be035e8000540800335a21a288032391d14003a080000d185d00803001c020001408002e3143548802208061ff00581480427d889000120803e630067bc80b608994570000a080480800b8d005e308016,
  0x7c5a400520800761072b70800813120000160999540018c261b400f0080161300ea3c81380802c2300111c811c080099b0310848148080758b00ea8480a815ea3c003e0802ac50025c0806008003f1bd7a008040080269f0307808014085c4b9000248802a08370e500022c801e08000ef0320f8804208004cd014794801c0800d1f07509c80a40800d2d0130f4809608005d523ded88006089f0c008203cc18003808007cf521f18801247aea40088080f9410032ac803213d18002e608030a306ca5c807850f8d4000c050afc006008012730014ac800e08019fd0441d080c6026a34011a5ea4d000600802fe7001870828220f6d400ac4b939c003008036cd0005dc80960800bcb983e38800c5d6d50002a0c027c0060c914f4008a0800053080033d02f9e9000221684400180841191000044801c0ed474002a08043eb000fd8801a080029300ca1c80300822a5300011c8534,
  0x800da3022710809027e6d000182b6320000808006f7003f70806c538fd8009c02f2c000240800649003868805229826c00924fadb004c8084f6210001a080a208008a5006994804c0800fd95bea14804808006234cd63480420801da7001e30802c0810cd3000278801006997800020815d450001f4805a30e300005856e650015897e0e00226080289f0c6bdc800208502b50001308028042f00006c08d0eaf000048804208012af085adc81320807d3f0011408006080026b4250f4802661c3e8007c12dad0003808001cf00d880851015bea0001208026d501456c801208000a30509d8804013bb28004401b7f000120800053bfc944801608011631734c0802001d18000100800d0f05c3a080480800dd5020370804208001f328adb48036080ae2b00132080380801a110012b083b208051110003b4804e0804bbf018db080c01e8f1000080800b930020e0803a09b7e4005c,
  0x347d8400560f129801480e9dd8003208011d700ae7c80ca080380b000ff08050080042700faf080700800e87049fb08254cca4380106080064d03aee4803008024dd0fc8c4801a08004fd0041688004080e537006a80801a1898bc00f0058784000a05434801be47246c004e6a2a40000a0800ce3002244802a080005908002d7061c390026080b52d000ecc80660830db5000640802a08099470026e480c0032a7400220806ebd018e28800c081a2c9000870802a0802d49001d04800805c7c40022c01b78007208029870005c4801e060948008c081c5290017f0802852f7a0003e0800f950022c482f80801741094c8c80f20801ca30171508102080817d008f0c810608006c526280080120806b570083f4802a08006d30020e880a80800f53068718800e08083d500023c801e0800ef90027a0801e0ac03400b82accb400aa5e486001e6709cf4004608014710338e880a80807a59000c788084,
  0x2d574018a08078a1000a088014080056503ac108010081b6cb000f9080860800fb300d75c8082037b60010a14d9ec020e32a45000121e9b04000c080b91b0008dc801202ea70000808025cd073a00801c0801073032ad88074121de000d008001cf2e53c0803e0800b930964ac808208000970753c0803008000250ae1e0814008000bf146de080300801f1b003980808208002c508004e100551500324d2ee802e8080041b1f6cb880c40d0d400014061e6800ae5ffa74019e080746b015d00800402227800f00800ceb00c31880b032238800160804fff006c8480660800665050040801203f0fc00020800bcf1b899880d00216d8007203d05c0072047190001a0810a0f000cac8088142a1c000e44c470001c101718001208004c10b7f0c8066080b9e70001c8802452dca0000608009eb0259448078093ccc001a0eb0f00094c855a80042,
  0x7ecf00024080017502efc881920812c5300191480e408118ed00411c836852d3fc00700217d400121ace08004e1ee604005608014e710e44080427d6aa4003c0800bcb02092c807008057c500db8480500800d6901858c8228080663b001d2c810c0846cc00320398d800120813df900247c80040800551097b54800608001e700f3c0804408335e1000058800604744c0004081abc30007ec8020154ba4000a0800b9900c2108036081041b00072c80182ddbfc00380804d8100055c809a08002a1029190812208132f700043480b808225e50005ac823c070e940292080013708001b70903c1002008000df123d00806408005d5003b5880082df368000a0800d0f007a7c80064b3eb800480808e69002aa8803c0339000026080143307d414802a0825b0500046080f44525c8007e08001334b1d4c811608093b3004930802a8a846400360cd9d0013c0800bc30ea9488152435ba400b4,
  0xdad1080090052f68003c9aa46000080c86300024081dff3000b488052026bec00120804f87030e4080b4134f28003e03ba74000c080f0e900178c80122b02a00214080075500706882d808001dfa2f2d880ea4480fc009c01e154001604e9f0001a080181305e2d480062c6e7000c60801b6b002a4c831811da9400be0803cb50094c8804408260d50000b08034562e78003c3b40f0000608005cb002a6c803c25308c00120803d33025ae8802a47b8b4000c080a7bf001c1480480808357001cbc80382114d4013e2e83e000d64f10f400240320c40036080411500684080a827cbd000bc02801801960804eb5008cac814608004fd00bcc0803408001df01414880021d8334001014751c00440827059000bbc800649cba0001029b80000c2087518d00002c80100882a3b00012c803c08044530003fc802a,
  0x18231801900801bd1069e5881c20aecb4005c1918e400d80804bbf0036c48028612b64001208000fb080010703085900b408031db00cff0803e0809a1b00053c80a808001a30169ac804601cc38007e0800bc3001434804e1d226000020a04140028110dfc010a5d4fa80036080066500aaa48018084b58d00004c800c0825bcd0001f480460800611055cf8823a3240240012080326f0006608192080285d0025bc833c080006505d75c807a73429001440831735000818802e02a3b4003008002231d3cf480180800dbd00876c805c05d5bc004288e320001e08094090059ec803c080657100044c8018080621701a83c80760803e6501fa10801a08039a1015334807c08001b7102f3c803c080253d0006b4801a4b725800180803d75000538812c08505f900035081aa08664ed000224809c0800eb90b5b2c805808007610024b4800c0740dc00180800f4d0174cc808c08059bd01307c80b8080100f31989c81b6,
  0x80006d1fb774820c0a04a400d60806e930002b881dc080766300b78081bc9a1a5800c02b059801b65ed2fc000aa9cc68006608000290be3d4807810809c000c13f4040084502914001e44dab0001408056e700062880600800a8104adf8803c080a283000af0801e08001750a463c80120800fef02447080163cf74400120811317000120800c206b38000c0800a3905ba1080a808001670ed120802608011a1000cac804808081b30009ec815406ec1c008611e790001c0801b9d0a1778805c06fe20009408003474aafa881c202c7b40272080511100a010821cc6ddc8007e0800907d8f584804007a64c001e0801cf9017220800c163938001408008dd00352080400476a000060d497c00368f38f8007408f840002811085000d45aeb18002808007c904def880801b7f88005808009ad03ea788002080161904a8948066,
  0x137a54063e08006a10ad9e0800a080316701751480180801cf30fc66c80745416340052080363105a6908014080e101001ce8805408005d5551080803a0818ce30001ec80200801d630019848058317604002601f8b00046080051717118c800e070018003a13091400743b9744006a0801105066ee88068380698001e05a20c0016080035f3c3fc0800208009350069c4807e0874c0001860f37000480800b03005200821a08036e300798c80ce08002ef00a250827608f11c009c080019904516c80240800761006694831808020770032d480dc08059890038c4801e080033b0047a080120323340012080179b001d28803808011450121188040080d43b000678802a8693f4005c09083cd00002c80160803a2b00c8108012a30e9c002404beac00383a4a040042073cd000700800d4f0018f08026081050500017c800a0801f4b13c1d0802a2d14c400f2043b38002e,
  0x801efd001b3c804208002f527ad5880f0080051b01f42880c801ef280442080098f00dd7c808402c2d4007a0800a6f0043d88078331478001c1b2a00009e2a3154001c0810fa30036cc803808768e300016c800a08002b3089d1880a808001f3080064900e5f9001402e070000a0aec6c0008080033792127480400868e690000548026080132d016d20801c043968000e09200c006403b7240056180000dab803883ac2d078000200803a87020840816601b60c00c81d5b6401480802d43001a648038080df5b00131c828608002a52a1f98800e0800e4b0269b48064080a1c5000a2c8030096bac00381752c4000a08011ef047af0806e083d7b7000214809a093000002608009eb0058fc801c0acac5b00000c801e08001070126c0801408cd68005e322dc400b60804e67001570815a0800751004fec803209ae98000c080064d12bd4080c4074b38007a9c0e8c0154,
  0x8004a9801378803605b68c00c008b2e3b000024808c080071309e18c8004080214f15908480600804325014874801a08002ab33d628831e080926b000d6c8004021e04001a08009c72168b0810881404000300809aeb0006e0804008007cd021ba08008024290003408002e30067c88024080708d0049208018039c90000e0e3984008271f6d000200800517003250802208040610234e4800604bb400084080177b002a1881e80801a23132fb88480080087102a5d8800c063f70004203d144003a02e72800780502c8005076e818002e08042b50024b480fe08004698695f0801008001a5c3f7b080c617a9240012080078b0032a08012080970d00018c805a1e3858000201d63c00182d3d640058080aee500051c80b408006d38ed8ec805019a084002808012af00bcdc8002080085d02cc0880040800029080016717400100420615240038d6c84c009a0824e33000378801e,
  0x13e0040018080085f0021ec8018025b44004259f0a8002815a0c800c0043878002a08005e777361c801e08022e10017b880620924d63000014802208012b52bff50801a09da6c002803bc7c00021131c800a808000fb026db8803c080f731000c8081560295e40282080a6990035b080c4080b6290073c8803e0823a8f000aac8028c5ae6404100852de900002c800a66880801be0800ed503071c8010138264001e080fd000129780840012080c767009678801e080290300549c80980815205000934800a0813823000138801a08003b302e534800608018ad0056a880880800761003408804408000bf0288b0806a081b9c1000684800e0828c4b0003a0801008032cf000540801e0801fbb00234c800e0ac7a80046080a913000174800c2000007d99dc4800e08019db00114880d044dbb80044020a80010669f8f401c4080244d06b2f480d20b89280024741d00001c,
  0x80a4d50041a8810608006cd00a35c8032083dde900011880648a5ca0000e20811400c63becd8000cce2ee0000a08014e72c6454801e08012530bbef0805a05f91c00d80813cbb000564800208001f30291c8803c085968300011080102586f000382d7de0005e02c0dc006601e7f8003043978800140690b0005e08002e30800757008cc502960800da323fd0881b4080004f034bc08020c7ea00012a08009a91941b4831a136d080042080149905b784800a0812e870009608062080020b00eef48010088ecaf000024802608002c5025450802a0649ac00181a4a94006a080591b001788803009efe3f0000188026276b54005408047e1001c9c80b2080003508000d321b16140b4081036d0005e880621b39ec00d008e8f9700002484d4080137b04458c803808020b90025e4803608594bf00007081a408dc6ab000038811e08003550b39ac80900800ffd156c3c805408013d90056948014084ecd30000748060,
  0x529d8007c080008321f1208048230190003e94aefc006425b24c00f22afab8005e06d7c400aa080247908fb4880520800455014424801e0814aad001068802c080011508002bd02ebe100820809c97003b04801459d67c04fc080028308253c816a01cfa8004cc6e010002c08015290533c8807008029a10060488008080040980d598809c0800c410023b0802a08041e7002fe4801608009230049b0802608cab19000014805203c2a001b008000e3763800801e30e31c001801ab8c006804de3c003c086303100005c804c080022d390dbc8038081ffc30011cc80425c1ac000160800c83010ddc8062080040f0057d0803c24d588001208008dd07595c805401d86400281c4dcc00140800089080028d0592ad004e0e2928003a080005302e5e4802a04551003f21158dc02880801b8300083c8234127fcc000a0802573007a40800608018350ff54c8066271c080008,
  0x8f1a64000a0b24280038080048101f268801c0817e5b000180802608077a7000dfc8022bb63500014080696500cb18800a290304000e6583b8000a0dccd4000e062d98001c08055b700c7b0803c0bb3c8013e17f0dc0110084ccdf000244807021f77401822abd880244cd197000e00740f00210080ae8b0055f080cc1be218003008007b503060880c4174db0002c080290309bb588034281b5000385ceea00004440058000e4979fc009a08007eb014238800215271c0004098ebc000c044034001e0c2718000c082a605000090804231659c00420801d890286c8819a080044900dd44808802897401ac144f44022808001e7db6d34808208006a312d428808008012414805d8811a40fa7400341b9ccc0002591538001c08010b1124680805c101858001008016750427988068,
  0x8004a30074348032558e68001c08299810000c080247291c8001a0aa7ac004e3c19d800703ca968001424ef2000c403de7800080800ce500257880460801693039d2c8018084c0030003b4808c0cbef400ba0800b2d00454080060800dab002f0c802e038fb800b4080004317ddb081b804e98003ae0930c97000034815a0800a210968d080fc01b0a8014c0754a00016080e8eb000144804a086030d0000e080280828e1300027080722bbdec000608058550029a0802a08026c300a1f480260800053080008905a94100401ade40006237f99c0066054850001e08006c503f35c8010232fec0014080169700136c801608002e700f780802c1baa4800cc080041900e770825c082f03b00013880d208223a5001224865a080016f08001af00be81000208036ad0008d4804008009f702c3c4801408236710003c48028cc46d4002c0812d9d002a04801610000070800083bb6201003e3d7e0c0024,
  0x18c68c008a0802ec300a3e8812c080062f35c9b0805e076e2401d4067bb401460a09a00018072d7000782510800034080f85900010880500800641002bb8809429d210003e94c27c01184c590c01140830e690003fc804808014e30039b4805c082e4330000ac80220802a6b0063f080320804289002a2c82ac0800e27002b9c801e0ab8e3b000008805a080202d00596c8222080092b01210080702590e00048087fa05000030815e028d6c01a2038c70001808000bf0b00a0801a080adf90005b4801c276edc0014070c54014a15ddd800de090b14001e47cd40000404f2780054040230003c08001010800107180fa9007423399000b806c3c001860805f3500ad7c8320059ef40004080061f07f34480020800dd500446880100800727009ee880ae0e4564006e021e50004e30520c021c44d4040064033744000c,
  0x8001a501cc28800a08125ad00030c801e0819df9001d88802a02316c006c081052f00047480720800043056b9882300dc3880058080010d011808807408001c919c7508004085f5f700022880380800dbd0dae48804008006c58b519880080809715005e88803a0250ec00200804b6d018cf480d208053ef001a90805a085ff0900024480a208004ff00afe8811e046f44013a080aef500acd8800a01fb840110082607d000074804c0800655004efc81440800335244b6c808a031fe0007a035d14002422423c00040914f400320807781000a8880100800e574733588014080023b00f3708082080704f0034bc82c00803b5300febc8028080546d00912c81b23dfca8000c0dd720005808000df1e2970807415cce8003a080022d0086ac811608004cd022da880462b45bc01ec080085d001f74801a366c700016019e24002a0807e67000c90803e08007e128405c80420c779000220800d2b03165c8008,
  0x8000ad080015b282a090032a1352400544b3544003a08d6d801d6080b9dd00212c818408002cf0b93ac810e080071f20c71880180857b80036102dec0006048db000062f76b40098186f940012756a700036065d04000451cdd40024080069d026b44807801eb1c002608004cf00c12882d008008bf001d08824667264c00600f107c001e0802af1022510800c741c080006380c9c000c043c4c006401d7cc001e081089d001b30800c080312d0004f8811a0c954c00080922b9700001c82d610f91800a008009c7037c3880380803ba7069628801c024e40000608001675c3e5c8084424e24006e0800b1102e1308004163e1800180333a800180800b890110888024043020003602364c00440800295009664807608000fb16ac40800c08660cd000168804e0808a4900b094802a08003f557efb880480576780080,
  0x8036610252a0802e08013bb06e90480b005337400220801ecb0be86080c031a2e0018e8f3c3c011a0801ca50007d081a2080224b00242480240800b9b34364480080800209019cb4806003b6fc002a08017cb04fe208028080723b00285080183344a0003615fbdc002a0800305054ba08068cab9b002ca080d70900063481b48bcadc00e608000b3026a28800a7337ac000ea9b038000c08031730058c080840812931000178800a08009f705154c84220801b830064a0800a173e14002a08002e7032c8880240800095040cb080de081807300111c803c08042550152ac80321e6608002a0902c3100001c804c0f708c003c08005658b944c80420808bf700507080500802e3f0b33b080d60800ffd0012cc803203560000c001a18000c008001fd00a90082a00f914000062f2204002201e7b000e00801bc5094bd0809a08003d1ba44f480060808131013e308074021dd80010,
  0x8001b709f318801217cf94002a213510005406eb3800c00852c31000078804a048b6c0046080162510063882524ba38c028e3f6048000c8400f00042336594009008000530341c480180be314000e1d1e00003a90b0dc00080806ae10015ec8042c3f36800184f7b28001e534cbc002808043b5001e6c8054cede7c0048043a7c001a0800f95002350805408007270025888006db1e4c004e082554300008081f0080096b0163e081aa080663b0174e480020809a25000178801e0800161103c9480300804789007a44801202a868003c08001370f1870802823afc0002c08006f12c6f38801e08009433a06b480ac0609540008d794c400067a9db8005e08006bb03d68c800c08005b31a05ec801a080c4f1001e5080120a8b6c025c01dab4026a26ac00006e0809d5b000b2c8072080019126f9c080121746bc001e,
  0x1a4b20007c08018710a1f588042131b14001a0804261000e90801e080cdf7002294809408001d308001e7089d55002618ca4000162650140002af48900040082a0950001508048080151f057a8080201a5640001c082808b000258800c5a0d5000020802fdb004abc800608009e38d2b608078088a20900005080ca0f9d2c00a208006171f978880248511f0002a23907c001402f1bc0058080257301c14c803e080025939dcb881600909d8010a080041b3089b4804008005cb0117cc82fc05719400f6082c5ff00007083a685a4b40018019b6c00660802629029d48805694e56c001c0800e710019a4808603f008007e080660100997c804263aef8000a082fa40062330ca00010834fc0001a080022d00ecec806a08009430cefb880120865fc900002480b6080184d16a0f881920800283cebbec8024080179500c2cc80ac080961f008d5480a80a09d40006,
  0x801229042e48816829f99800300805afd003fb880100808fd5000498820a15a5cc067e0802d650005e880c008105bb0006d880383083380022613f5c000e01c97800360801ecb02d65c80060800b930a670080541410f800166075b400684ff8c4000a08c418000e08005cb01c154801208075b5002d28803c129850006408000bf0ebde8802c080392300077080060803a51002ecc803c080931900f4c4804e080c2b3001e1080160817a400020800065024b20804202155400045458ec003021cd5c003208006d3016030807202008c0024080153d001e6480764e0d9800380820bc1000808802408000c5263e008012039fd40018080c42d00400c803c08058550005cc805a0800aab3dad80803408008dd24dab88056080091d0062d4804003dc14003c5100b4019408100b1000134848a0800101080013d05ce6903202583980028080004f3d9cf880026fe0840042,
  0x8003f109cbd0800c21db4800503aaac8005250181c0018097fec0006080bc33001818802403a6b000d203357c00bc0216640342754570037208003a900589c80220a88e8003e53708c001c08fba4000e486dd80034080c81d000150803001e390009202a6ec0004063b34001a0e55500004080bb4b000cd8802a08095b10044048014080017b01ba848046301f8000cc09eb6802d6be4a3c008608012b300797080840816ec50000c8800a080483100be14801e08000830a02a880360800bb712b7248014084325f0000448108283d5c03c008140d100378480ae080b7c10008c880de106f5400100f85d4000805898400180802135052b948028080492b001e6c80260801bd90343a0800408001cf00cb88802c05b240006a30f4140018093c84007885263c002a0805399023028805a3d467c000e,
  0x803d9100771080500800577080060d0073f1002808005db3a34a080140803f3b006b0880e8080132d0224b880029c49b400040800d13255f0c801e08004c70698a08042085e89b00009c803813450c00340802e85016a04806641b578001ed60dc4006c0a64c4000208002ab4355e080400800ffb08f6a0805a06222c004805904c001e084ebd70001e080ae591984001e08002bd095958800608020270011948014080774100107c803603fb1800e40800ab52eb32080120801d3f01e6a4801c0810585003564812e081741d0000c880a2174b2c07a80812d8700057c803e6eada800240800223080035b013511000a08000ef080024b0b6db500540807f390063e48012080110b005b508078080d48100594080380ec470005e0880ba900015c8030080033b0b9d0c801e080ce510020588062080085158651c800c07ebe400043e14d4004a08000f1012a00801e01c74400040805eaf00e6f4801e18a080003892ef700070,
  0x8008dd28bc1483b4080236b001ccc816e0c9688005208184510008ac805035f5ac00542ad534004c1f8f24002a08000c70d70408042212cdc0014081d63f00013c80060800b89002c4880a60c81cc003208003a10050c880dc0800029080006d105ae100440833ffb0001588070080134900a2a8803c083040008c080094f01457880341ff5c0008a11907c0012080298f0005e880189f1f38007808000b3063af88008089fceb000028807608000a3050ebc81b201faa8027607b60401d40803263003fd480b8831eac0012080ed2f00552080241269a8000e08004c7012a6c80e49a969c001e080009d0178188016082492b0000e4801e0bbdd000140493a80052080026901dbbc80540805b7900255c80320800971008468802e13292400ec083c9610001f4835a0808f1500c6508010080770300411080560800d870028dc801605c3e8008c080040f489740804651fb340012,
  0x800ef937933c81d208003fb0bea7080180489c0002401b528000e080025133eda480340800265089544800e134cd8002805e9f800360872b29000024800e0849285000200804e08260c9000064801808eb1c006401ec0c006e0807b55007e108258080007f099d6080047daee8000208ed1400ca080abfb00b1c08102080020b01656c806c0800a8500488481b008038c500380481560800d2d013c98824c0945c00062081a0830000d4801841d9a400420804087005dc8802e187794006208115e7000ab880480a0a0800040801b050288f080688f344000be08007f7009bf481385baeec02520364b0000e0800a3d001724800c0801d890d493c804608000e30acd70803808001070800329087a010030080009d080079f018fa1000c080db310002f8800a04c644001e08d5611000078800808002ab442b0880060806485014b64800a080c5410002e880143ce660005a0cbb287000004801882bebc0150,
  0x564700276658154004c070cbc000663a800001808259cd0003f0800c08114890018d8801e080035505bc5c801eb44ec0002acd0194000808041b7030afc800a080554f00cdc880300800617034db8800c080028701fef0802a08009253b7b04806c2a6bc40030131e8c00f2081fa390000a0800c121cd8006c080055db8c6d080f01332100040ab1bf0016808037a3007a4081d00834c5d0004a0807c16ec78009808691a3000038801c080005908000710b0dc1002616699400305f9b04002e08005bf006a3880a80800a9901f18880240801025380460802c0800647142928838a088919700007480060354b8003a17781c0020ac5b9c004c46ebdc00260805a3b004af0801614bc5c011c080026900a54c802e08004930289b0805010bcb0001e0804b77017e6c8082080ee21001d1080480a31a000300800089077880800e0cab1c0288177a7c0060,
  0x803d970031fc800c0805035022de4801e080009704d7388046132b1c000e08005f30327a08046074a0c001e08137290002b88018080060702a01880cc0809af700add0803c09780e100001880120802e7f002904808c065c0c000c0505f4003a03c4b0000c35fcb8007e02f43c000205ca0806761790dc0038080531502abd4801e08000ef0375a080c008018430009a0807603cb7c00200c97f090000048048061f6400940818e6300015c805a327018001a0816c4500089c805e0802b97002ec8806c0816fff000780800c0920e800500800b93866eb880120bc05c00220802e0100bee08014bddfd8009a0814905000b1c8032080001f0800161113f210006a92b0c006408210c700024c801808042cb055cec800232d4a800480800c730b30f880a808008dd0021e880ac0c8e20014c02502800360800101323bac80ba08045c70063c881a208009430c8c0480500800b3f04d354823a,
  0x801b91000aa0820a0800455004b4c80c40813b8b0003248024080055120cbec807436b71c0018080475d03ae5c81de08045530003a8805a0792cc01dc08025130012dc80e2396d38001808358eb000228806e3c33ec0004080b3a5000c9c80087f583c00460809991007788801e08001a5009f2480260804483005d808016080052f00459c801408154ab001d748078080243d000ab4804e0801ca30037608004080420500e958801e080ece7000414800c0d34f400b0080141b060bbc806c01a584002a082c8730002a885ca343ea4004c3be92c03c022f674000c0e51dc008608023ad004348802e080002509603c8044080061f07e10c8022080050907fd408008038ef000280800151080015b024ae10014095153d00002880188f49080058080004f8070a8801a0417ec002e0804e850036488018083a8d70000a880020b9d34000a08009eb03c780800215b11400300800647d4f42c8066082b4b9000a9080ba,
  0x800827001b5c800c09b7d2d0000148004087b80f000084800608029c300eda88036066e4c00320299d8007e08cb335000014803008395cf00014c802a800098001608a982900002480b60837297000400816e0819f4f00049c8016974c8801dc0800fd9002840806604270c0034080a30900270c801e045450003c087be8000c08009777c5cc08042180000b0800017a5d32d0012080045d1ec3d8805a1304dc015608001af08002ef00cbe9006e0800955002d64801208395a5000068800a080134915882c800208006fd0056e080543236c8001008004098f3b088026091dbc007e0ad0f0000a080035f018564801e080553d011c40800e0909a4000c080004908000ad04e46d00400a0b3ff00000c84ca26301802fa0c3b5f90000048016bf64a80008cd86280076029a54000c04ab2c002022859c0004024a440042a2bb68000e080539900269c803c08083c0052081c5dd0003c08050,
  0x8001e7080020904e571003602250c003808101110017fc80120804dcf004d50800408011a702eff8804e08072cb00bff4802a080348b00574880020802acd000d6c800a0800097228720804a037e6400c4080526d0065ac80120802755011a608012080008301be7c8008051fd4000604a1e001000800c9d0bd7e0809e0cac695000004846e369d480042049b2c000a0801ae3000f30803c08051df023f88800c08002f508004c1012a210020061ca0008e2017a400385a5dd400160801c990030188030073fc8000c1ba2f00026be2ae40066031fe8005811d34800120806511002034801408035650025dc801e08014750bfda080104e4ec001200808ebd00498081be080065500b3e480be080055108008dd002b090006054f54009008065ad0004d4800c0804b65002c4c80185a618c00300800aed035acc801208293a50002d08086082693300016c80e2080028100bf4082d223f50c03580805d310031bc8014,
  0x99a869000020805e020d84002a08021c703c0f0802c0801f9700ce0880240cd730001204e8fc004004f73400080801e6d034cc480361d8cf0006429b8a8003610de8c002c02251c00245b8374001e080004714dec08006897064003604ab5800f041da28002e08029d500d5248030080b9930059ac806e08016eb0838d08070080136d019ad0845008018fd24909083e40801e2b10fe4880ce0814603000cbc80180b8868d00000480120577b80024080521b02a730802a08076b50051f480180801bbf0015c480226ef53800381831d800400800653010c6880485c6b38003c0755d0004a0798dc002402d3d4000a08010c100aaa0800227fa7c0034080096b0ce394809c080082705a21c802a080058f080094d00280902c60807d6300023c806c2e4b04008a080eaad00071080fc037ca800760e064c0002043d780372080064d0043dc803a,
  0x555d8000608c0ca700003c805c0829b40166177d98012c050370033604926c006e0805209007fb883f4081ee1100018080180204300084080007f067188805c2cea90001e080a6df004654800ac6aec00050080010f0a9ca0800c0918b80018068008000a080062b00419480320801079001e208070031b000030080059301aee0802008007c35120208054080116f00edc8800a0800335204c54801808003d7006354802a0800d79009420805c080075700b7f8803cb67c1000307a43b0005a0804b07021e6c805416b40400a803c2b400463b3868001a03d4fc0048080abbb00795480343c8b8c010e0800137163e308132080008334680c8018083679d00009c878008079c9000c3c80020820eb70003b8803ca78d00000601ff040004083a3190000fc803c0808a0b00036c8026051da8000c080544900071080248105d8000a097554004a,
  0x29aea0008acced840036080159101a460818807bb3000040800337077e3880666ed4440008080ea7d0059b4808e080007f08003050334510014b312a8000c0801849000c7082040c4a98000408002c502118080a228f7dc00360801d63000b108014080a7ab004508800638ed54004003957c00420800da30011b88014080f3d70006b0804e0807a5f00b68c81000a06cad00000c801804b1ec00200374e4002202352000ba080035ba3887c80f008006fd004464804438de2401c008038e1003ffc83ec9f4c1c027c115db400120805a8500047080840803611020468803608086990001ac804ccffd14004808063170050ac80241abbe4001a075bc800060801c3d027394800a0800287027498805c235de0002e08008410034a4801808021dd00165c800c08024670f669c801e080010d01140080068371ec003e08410d1000518803a0800fd34e1614801203a3200024,
  0x16bc38001834554800183374d800660e6a2c030c080160f0168f48346232818001408000610647208070a2d68000360847c650000548068080077300f7c480d00809faf00021c8032a5c1c00040c24b400006b6961c000c5d713400381744b4008e080425300a7d0801e08000d31c5bc481880800b650be78480760836d0f000078801808023dd0161588032397b7400f608d0d51000028802208002cf01bb1c8158080132701838c80280801a87001e0c803816e5d4004e02265803ae08031c304f4a4800402c3f4005408020330134f480600800f530f609c80480394a400086fd9e40016852ff0006e08005571439e48070080017b08002ab0273cd00326b7c5000c60803c0d00f9ec828808379cd00004c80de08007610039088034086095b00003080120806c0500387c80a20902de100001880800801a35156a5880400806b39003ac8800601b68400120806155002e08800c,
  0x664b8005e080018d238404801a0800409005a28827414bd40002c0802231000868840e39f31400e408005ab02a55480400a71240006080ac63004ae880682068a80096080309100ffec80de21c040002208013670020ac8032077e8800287408080018085dcfd000048800808030fd00093880040800a8b7dd18080ea08015c12f36c48060080b80f0004148024080005352fe54807824f6e4000c0801e95001f748026080316709c8b080829201e4000c080e68300015c80200f5954006a080d1c300276082a008000970800409017761045e028b040030623b340010080296902a5f4801a08000a308001330322310052080009d080046302fb2d008a080139338ffb880200b0fd15000008800c080a061002b60806c0847951000158808408010a3013480804c080109139cee8803008a0319000018800e05e39c003a0881f19000078801808004b12b1598809208003478ccb34801c0802beb001ca480b60800047059600800408114dd0042788050,
  0x38909400080239ec000a0808d410082c8813e080127d00b40c80980864ac00ac080071f454cec800245e170009a081ea0d0000848050081ef8300040482a415efc401f20800029080017f753f91003c1b328800505e90d8008413903000be080098504aab480740800af1c93ac480dc02af6c00de60b298000815c548000c09d63a5000010803a080037313a8448044c161540006080120d0067a8816e7cb49c000409402f100000c8008080065b04556c801c0801c7304716c80320de418002a080058100694c80c469669c00a4034ffc009c0837ce1000044821609794f500001081a208006b906758480b60802fc3001120815c0801387048878807c0fa0b0008a1a5f74005a0813e770001c880789415f80096617fdc00ba080006103ae4880321313740024081b6d10000ec802e8b8f300090080021d01aaf080b008037c9001810803601f6c40006,
  0x38554800de6ac6d4009e0271c00348080115f043870818604222c0042080088306326080280351f00090080118118f9f0801208193ff000384803005eb0c002003e56c003c080295d0044d4801208062fb0029308016080f87b0009248054082db4b000864807e0bec8000680811c5d000350801030d3b00014080033b17eaf880160802b6f000abc800c0858d8d0000e48038080904f0012d4804020cf1c007e0800599055de88014035110001202ab4400220801dd702ba58805063299800b208003f10ce87481980800557012a4481c403e864039a080062300c2b8810401f8d0008e08001cd01178480360804ad50014b880ba081e22f0000fc80140820b6900022c805a08005cb08006830043e900a6080b65700909c800e080072705d2b0802201bf0c002c0821361000c34800a0246c000500806065000260800608006475ffc3c8024080e4c7000c8c8078080d48d0002a4804e9f0f400082,
  0x80044f0a4c5480520fc900016a303ed405da080015108001b10328390008080006d026098800408006650046e0800604059c008c08024d70b458c815cba531400f6041a88001241bd3c0016080098f00b6e88006080317302c8bc800c01b0cc000c080005303defcc0b40818e6f000a448024081b20500021c80500800f9515c0d48064080383300443480726fad70015e08006d90f81a480540807f7900707c80520802d0706e7a8803c080169f0ef5b08026080143b0143e4803c0818bef00019c80c002317c00b403140c013e080bfb9000a88807808003b90736d881fe8a649c0222164098001803773800280800463189858800c01d6a0008a08123bf00414c80a401cf3c00340801d3906278480060800acf01851080080809947000ac0805e0ad4cc00200800fa3003bb481120614a0003c545958014408a7e000060809a4f00393c80200800287007b34802833e4240066,
  0x80016f1bcd948048064c9c0082ca2de002d6081fcd3000864815e0817c63000338800c0800445091fa0802808000950847b0808c132dd8008e083823d00048c809e08026830056e0801c084c9b100022880140d8100000c5eb1b8004e08055fd000ae4800a0490c800060800a130335c48014080020b0ff6ac802e03fa98004a02cc0c002828b264013e0803533014a18806237d14c003005ca34012408016e5145794800c08017e9002ab482a8083e31b00018485d02b4c9c000a0805ebb0012c0803c0210480012080202702cae4801a09531a9000010800a0802da106cdbc803208038d70079e880460935d1900000c80440802add02c674804208004eb0072a0802a2515340012080001f1fd5e88016085751d00012c815c08017950280a480560800af10180e8807c08069a30077a0800274dac4001689f970006cb7abd800124109f400660806845001ba8803e0cac0c00e4,
  0x802813002d3c802008011ef001ce4800633023800e289ac3c005408259910000fc801e080031302c7c0808c081f7cb000db880e82aaf0802c6482f2400127a7ce800040a7d60007e2a58ec0036080020b2ffc288006207c3c01ce080025900cd508168236040007a1d935c0154080089f0350dc8002089ef8300002080b408002691e6758801008003b9048a08809e08009070128d4808408016f7016d3c8040d08c9c001411bfb400ae09409000460842f0b0003cc805a080035b04c2f0820c08002bd38d508817e080580300108c807408004c7002e5480c601ed18001602295c0020043ba400100d7634006008001d3040df48042080125f0057a8811c0802303002c808094040398000c08005bf00e94080120800665711cfc8060684ccc00b0081bd250002d482c20480a8003208432cb000104807008118bb000204800240efb0005408001371f44b8802a,
  0x800593005848803008008e91115d880480801c2b003638808404fc70001c08001bb77710880c6616a7c00180800377008ff4802a080045d00cd088006080785301575c802601dbd00054080009508000a30489890100365ce805061350bc000608018070257b080400800407344a308038080eb01000460800c1dab68006a0812f2b0020648014511c7c0010045c9c003620d240005c0800509003cc88052080003b08003cb09c6b501020800107033360810202eac40036614df00014d6c6780006036c1c00821c3d28001a080062f00277c8054080220f01b3a4802e080024b0369008014081e6710000b8805437c810009c140ea800be080a021000f9c810e080260b00252080b00800013113000842602196400240802e7900347c801e043270000c080061f0038688082244104001e081e697000708805008005bf00525880040800581cbe2908044058478003408006412753408006,
  0x90d19d00002480500a0ff4006460063c000844e274002812ca8c006c0800ad90bd7ec80063dd3e8003608852fd00006c8014080568300065c802a087327d0000a0800a0e73240044080529d00262480660d1ee80102a476a401fe0882e0500005882e601e99c00720800f6704b19880380808e91000e388066080460900041c804e23f0f000d00800ddb02e6b0819a0802c39005a0480fa100de8001a08002c5017e9c8046080006d888af8800803e188000c0803a030013008064783e88007e080279d03deb4800c0800c9116728c8012a31100005a080007f041fdc81020809caf0003a8810a02e274009c0800acf2c74b48040080032b0080f481a008000e301f66c81c608006fb002a90806008013ed38ef50801e08006bb0139d48026081627d0003f880720819df30000c4803a0800a1304e390801e080008b020ae480440803b9b02663c80420b573800c608008dd1a884c80820803ec5010fc88008,
  0xb2aa6000265f845400460803325000f48804204346400380805afd00250480040802b2705ec74805c8f28d400ea08003771765c0800608001b700d8a4801802314c0006cc42c80034176f70008a0d5ad40008080155f00a1148414512a14001e18c84800aca6bc3001e80bab6001860284b4003a080026b00fd208008080074b158bd08006027bbc0030080358d00845c8010097418d00000c8024c483840014053c0c001c0802bfd000dec806004ae140068080020931956481ec08023a7003824802801cddc006c25ec240006280f8000240803e41002dd88014080082724b410801e082b12f0008bc802e08001d300a848804e0852613000084801e219ea00066154cbc01b6080529700a9f88218080a60d0039e8823e0364ec009208007b50bec28801c08005f3bfac60803808387830003508004080004708000e904d26900440805f9500cb208016,
  0x773d0002c08afb8006004328800e80801e2f002448805608035dd001f948016080025700b130801208018d9005004801ead98b0004208094a5000ffc80260241a000f6666694017e0801b3702b90880f00801a2f14e2188174090ab8d0000308282d92dec023608000e9063b008012ac41ec002a080f475001298800c0806a6700035080161becc400240803ba500468c803e080370700f380803c1c4d98006c7e4e10002220db9400b001afa401900528b4002a448cc8000254f7b4001e3d0fe8002808015d70039d88036080008b0800199023a9d00140809a9d00102480a20800029080014b3abf11007208c85400947be7fc00306f80c4010e0377580014080669b00320085aa303c0c00de14ab7000c601a0f4000e10ebf8004e04a5ac000c095602f00002c804c0800455003bc480a20e6928000210f534000a,
  0x157c50003e080086916c1e48046082f0e70009a8800c080032b0058b0801808008cb0b7ae0806e081c86100057480346b15ac003608051890007b0817a7d790c004e080a0c90005a0815c05d5580024761460060208047e100070c8016080750701c3b0805608bde8f00001480040801af303c51c800e0830abd00022080100801159025500801e291bc4001408013d910b1f4801e039ce0001c08000f1250cc8807a0789ac005a0804ee900cb8080420805bb100fbcc807005f6dc000605a81000680b41c0010202cdbc00e428b35c00220d7d9000321e8bcc000a080094f9eb788800c08033b9001ce080180827707000b7080420800ae703ed8480120800c5b0f32b8803c0800053124c508080080161b000eb080482167c001e60356fc04200804613002d94805445826c002e080366d0005d08062190bdc006c0803be3000ab4801c08001eb08ea4c80060794100060,
  0xb6c4c002a0801f91042318806c0800199015bd08014080e449001018804eba5fe4005a08004a9aba76880e80810d2d002418817c0802bfd00055082ee080015b01534c81ae40a448004e1deac400905c0a8401ac2a8384004e4e5e480036025c6c00e20e86c80024342d50001276b2dc0038088f4310000ac804c0204fc003022f4c40032053140004c0801cb50360a8800e082decb00010c80c6053980000a080006508001e70d9135000e2ca2300030080283d00ee90800a7779fc0074240ebc00dc6c4be4011cb2628c02d60801b550065f88048080017f03e0f88082b728d4001e086f8800d40e8420002a248774006c0808b91001e9480c696c23800e4081719d000160804808024410203f0804e0800f5300e5548016027ee8006c080e29d000270800c080006d0eb398809008000710800097467e090018962a78000c,
  0xf032c011208646003780411900050612fb000300800557003530800436082800740e5580002203ba0c009c08006851628f4802003355400700874c41000024802a54ea90008c0ae2149000008800601e8fc0096080142100884080cc089623300003880188d9538009c08003d1956fc080b805f130003c53aac8005014eeb8005e24e5d400503f88ac009408000c50800209013615056c0c6e1400cc89159c00700804aed021c9c80180e20bc00920886f000240814cd1000de880a0452478002c109270005e2ae33400181f22c400d28d80a0003cb7e1180024126ae00054080013907ca288006089c5dd000024804a42bd0800060e12d4008808001c960ad9480c606b9d00002085434d0002ec800408013af002b14802a086a2a90000f080086f6a00010808004630781d0803a,
  0x80016f42bb388044026330000607a08c002a0800ad92f1890805413d168003c485750002e0800cfb0025bc806c0802ccb08b5fc80fc20db04002c0f7ff4007c0802cb303d10480f0a9553400cc0800481120b7c81027e13c8006808654350000b880420813e3100373c801c028df4035408009e304455c80660cd0f800f84214680012074684000c08016d90436fc802a08bc46b000038803c08001cf24f4c0804e0b6bfc0004163e84006e0804e530032c0803008052ff00fa60807e362f84005202cc4001da0800c5b005cac8144025074016e080ba7d000138800808001a3020a28803c07ac20000a081167d0004448020088a86f0000a4801c082148700014480d20949561000030807a08024430c70ac803008003a101bcdc8084080046316b1948006087b5e10000c8807208038d50058648006c892b8001eb226a40012086edaf0000b88022080020b1542548038,
  0x8005f300c21c806e0357f8001c080007f08001a322c2c1001408020b9005de88078086b07700011880a80803b03000a4880d6080a74d0003cc803808ef6fb00002c802a080e1e50002f8804008002bd541d58805608001c106e80c8072080139f0fb0a88330081b5d70001b882c408cdda50000708028080006708000a3033d210074081ccd90001788004c4c830003e3caba400b80803acd0640ec80a80801565000e1c80501f2e54001c0834063000474801808000971413b480420800053035778800c0803b71008c70801a08001af01563480cc08031d509681480ca59d690001e080008933c8948006080195b0008e8812c0a78500002ac988c006608011690f2180803a099af27000024817a080122b0525a8800808000670729c880481128f800820807e430017ac80de21c3a800a226031c039202ce1001da0c41a40028080018d080033500ba85002408f4b4008408082850003fc80da02b7f80016035d5400481385f4002a,
  0x117280003c08000bf080014b0158c9005e080332b006e4c809287cea8000c83e2d000780803cdd00e06080a205966c00760800833004290817c08049e1002c3883f402f13000c80800059bcd380820e08df9c000c08067130095c4800e5abab0000408018df000ee8803c08091d900021080422c3cac001a8965e800280800fd101b64880440801f75022ee08064054f4800b6080041945cc5c801c080a6c10007ec805408001bb08003cb00a47d00140804f63003f94802a02419000607b52f0002808004d50fca80806208142870000c48004080039746a8bc807808008210101ac863e0801b47034d78801e080179b0ae7f48004b53d0400441760fc00a285898800460818e710009b4800808168970003748052080038b028cc880d808001bb13ef4880660957b4000c0d824c008c2ad23400064d7ec000dc08006bb61591880d2080012512942c80180806b8900117c801402d04c001c,
  0x5828c00012066b8c005e41be60000c024288001e10257c003240ffb8003005f6f80048c2c5a8002808001cd18d548827001c998000c08005db00ad7081da0802011002e8c81e6a6c8900020049490001c059538009808008ad03fce8800c0ce890003aae852c00020808209004e38803a180000b51d0d48056080358f000c288036080055701171480480251440022071f880032081a1f1001de480360801eef10860880340800a1304cf20800e080001f1b389c805208002831915e080305a6a8000500800a81066520804208027af034ebc801c412494000841565401680c18f401d80800209080064100d71d026c0554e402c219bdc800b608002ab01da4c807c027774007e046a2800022f1a54000a08032e904a1c0804208023b1000aa4802408005ad0ce8a4803c0279cc0050080e6ab002c3c809a3543d80014,
  0x307e00012095394002c082dc73000094808a097370001c0800089025b48805a03035401080448ec022e080010708003fd00f3a9017a034044004a080169f0e43508024087e64f0000288076080069d01a85c800e081a35d000220809c84d2c8001823aec8006c0802e07086920800425ae3800060a170c001406b9cc000c080395b009fbc8030081643f001f54805806cd14008c080135d0760f480240802a2501e434801c080005903bf1c8002080bb4b003fa0800a0416ac004a08007f70054e880cc0535a0003a03f624002007f504014a08003a10170788006dc2adc00660805e13000c80800c080004914bfd8806a081370b00395480020352f0000a080003b080004f997cbd005a080204d0082c882ee0801bd1020f9482f608005d508008db002f01018a23ec5c002a080108700295880440810bbb000f70801e08002e702d1fc80280947b7d00000c80080830ebf000104805401f7a40006,
  0x807efb002d78802c080015b52bd1081d4315928003c200000789e5d0851608000df08004c70368b5018008c1c0700004c80660800d010930f880f402f19000120805e85010bcc80420802029020a488036080074500323480fc080314b0094a4809208028ed0141e0800a1bd014000c04314c001e0d1a780044dbcd100012780bfc008e080092b0852f0805a081948f002094800e38b820000408015670047e881080801b730766988308310bf800f401e210005c2be118000408008f5007e30800e06c524001e44e4f800d0080024b01051880a408004b1003a9080f40803d9105e338819a08140650001fc80820804faf000990815808002830086c0800a081b551001ee4802a080045501aaa8803c08022730070e0803802acb00028080071305d660800808001bb00d4b08006093cef1000034802e0800a670a8d688054093780000814c2f0009c080217305c18880520801c2b02d1a4810402c18c03d6,
  0x8005bf04434c819e080004f1e3a80809e0d9f1c02580800ce50017d480120800301008450807e08008510092448036387f58000676cbdc001c080bbf700750c802a6fc150002608071cb0005bc805a8270b0013208009050155748006127700000a0ad424005409b6b7b00000c802a08000431034708068d1626000281089f000600800dcd0048308026024e540046080046900400880e60800c5f2561e480282e9314005aa18d28014c052a30003a4ac0640548080707500e16481080425140088080064102ce5c81346b0b6c0028318aa4002a080109d010860807a163ae4000a4d755800061a1324002408023090013bc80920802a8901982080720818aff0016ac80100803611010a7c800c5706540032b0a0a000280800409c7aeb0801e0212340030191b4400360805123001878802c08fb9000e80800071637fe0c03c,
  0x80f0bb0009648046080019902301080121575e40012071958021c08018710f4470800e0804d3300e26c807208006f11528f080042e2b2800060800373015354809c1827cc001411aaac0010378a5c00020800133362908802808002f9008988803e083771500037c80a0080286707ff8c805008006bb1dcbf4804e5511700006080017b1288ac800a080016708001750930f1007203006c007e080037701a850801e080089b02c7248066276bb8057c38643001e808089b9005ec08060080149903ce80815408154ab0001f880200922b2b00002880a216d81c000608001c9009908800c3f2410001608004270928148030081c3cf001824802c080011504bb3c806406200400061062d8001e08002ab0691a48026d7641000f439a54800200883acb000088800a08042f100255c805608001fd0f4a38800a080015b080021d03b5ed002a0800a8b00222082f475385801ec0230a000021995940010,
  0x802e8500133880080abd459000008802a080193314134c804811b42c00120885e00030080003b08001df1b40c100060825fe5000464803a084ec0d0000c0810202e194004e058320002c080042d11d3088028080085300bcb880d8245da802ae0800ab501946c8100080031d0407f4833608000f10cc300805c020c78002208018670179dc80020801f4b0014008078080038f04ef70803085abd000042b2318006e15143c003008114dd001a54806c0e9f3c00a228cf30003c080269b0014c8800c0581c00102080619d00600480280801741004b3c800c28364400064842a8006008017e900a038804e21ae9c004e08004bd1a4ff080125f29bc0020080001d184cb480361a168001aa0800be901ccdc80a2082a61f000178850a6fda44005208577cd000210800626a5ac003e9e22380034061d40003244ec0c005a1e6908004001bc480056,
  0x8037ab03e2f880060804e0b01196480321022d8004c0809c650002d08108022a4000360800119034854800c2e3d9400480ae75c0044080611b003f5c804008003d751d6a480140802d1f00aafc801c124a7c0060080006708001370c642d0054040aac000208035dd006b7880100803745012408803e0801ac904ef4c812c265f94001015aa4c001a134050002e0802221141d74800e11b3a8001001f068000e06b9b4005a0800c25001438804c17e530003608056330002f48012101a00004e0833ceb00012c802c080082302e8f48022080031d00586880201ac31800040b5c800018080130d049dd0802a0856e1b00003c8078080833300038480860800a7f01c60080be0803c35001b24809e08d9363000068806a0487d4008408008ef056f7c806608116450012608044080748d002738819e080079d2af7fc8466a900b000ae08141ad00048c80364fad780018080003b0510d88030,
  0x8005db008c6480181b2a6c003608001cd08215880180801c190030188024131e50002001ba3000220fd86c000606ca20003608000a74435d4802c03a86400401dee840042080032901339884980802c930b230882d60802be700dd04800c0801b2f03525c818c039edc003209ed380006082550100039480220800907715338801a083c3f500009480420800089080017b03656140580800a618dcf30802a9ad4cc00020794d800b408002f91086b0801205d8cc008a08009850191c8803603a72400660800125013e808096080055102d5848006aaf75800c6258b74000a0a4c28000272b2e4000a082b7ab0000f0803208001c108002a10169f5007008001b70800713008bd500065ac840001a080514901b4248012081d64d0010d8800a08004fd00315c80500bae2c004eaacf0802b20800eb12cc20c8432080259f0d17b08004080030508007c9005fe900140800abd001f60804c0800b1100d5188018,
  0x800af30021dc80ee1adba0022e08001cf7a35bc803edbb2a8070012d878000c05157000080800d8748d160804808018b300769080049399a80032185d7c00640215dc000c0c3834000e080aa83000158805a02c1ac0010080042700ae2480260be1380034080628d000960802c11f88800360d65dc00103fc1ec0072628de800720800a6f891984801443443400064547c0000408018d10047e8800c080363b058620807e28d6c400021b6e2000420800a3d008c6c801e0801feb000760803608016c313eab4801e08002414c4318806c0813d2f0015e0805e0a5153100000c80781334ac00bc0803bd1000d7c8288080013d00c79c83b4080175d0024bc8034080a52900cf6c802601ea3001860800e7d00a8c4802a0803a4b0025308054553f28001208008ef003b3c800a080221b08355080142a3ae8005205b614005a0809d2d0026d08006,
  0x813d2d0007ec8182080490d0098b080040c5358000c5874f0000e3e9bfc002408065fb0079b48006255260000a080009d08000f11fd66500540800ceb8131748006085284f00007880682eb928001e4212a40028164c1c00062823f0004a0c501630000048030046e0400100847be70000fc801a296bd80024080010f080012518326100ee081dd25000f248036080800b000228800c0809ca3007b00879e080da05001a1c800623eb780008080075700203880341c50c0000c0800083080014b31519900aa080035909857c8046113358003c03a8f0001a293044001e080152b021fa080060430f40012080032b35d970808e086dc91000024808a0801c2d0462008008750ad00018080013d08c740803008006cd336b60802e040dc4001a0800b039cdf7080040800f290109f8805a0824481000abc80384da2fc003c517e4c01084d6cec000c348d840076b0eae8000e,
  0x45488400060d29f000980800a39ac24c0816010000295d0180801a0800ef90294c4805e08a6fcf000030803813fc6000240800fd301f528801c146fa0009c08086d7003ac8806e95d26c025008001b79f81fc826a1099c80020080242900539880ac08029d5000a80802008030d10007408006080089b035df4802a0466a000060dc784007eb31ea804001a0a4800aa04f9dc002818cad4005c081b64f00010480360800295013f70800a0800c9500507c800e0800c83002560802408333170006c880184a1d280004080024101f020801e0800acf00249c8078058464002a08001f7080032b00ada100a408036bb001738804208008e91b7d9c800a0805c0501cb00801a081003f003c64801e08027af00073080167b4cbc005c04dfa4000608585ad0000a08078080b1bf0002308018027e80005e0ca1f4002a08005650e385081f4080bafd000a7884b0081837700020880f4086b4a70000c080c6,
  0x800eed005ae880f61c58b400f4080253108ad8c81ca080095515b120867e08068590005848006080143b0012b8801027b2c80006080030108003a900ea25003c08001eb01b9cc808a08000ad022f20801808000e305b7d08012019f14006808267c7000cac80222695c8000c08002d700b5e080200800f590e17a0800a08139c900072c806608003cb00594080382350f0003608008a5d3bbec802e08001cd1ab1e8802c10957000400800b65002190806003f6f0004e13a9640050080296f01de4c801e0834a89000278800c021860007208005270fb2f480103e23ec003008123410002348020021ed40226080215b0007508212606f6400fa0809f6d0008888126080059f0800611002cf5018074fbec0030029acc002c08007450b14dc80060817e7f0000c8805a05c7ec00486b3b0c004cc31f1401100851d670001cc805208056e7001188800808046130061a8806431ad3000260af79c0004,
  0x808af5003b10808c0803d75000c08818608028030b8fc4801e08022030160308028080004307dbe0800c0e9988003c08003b92c4ab0800608009ad0e59a4802408008bd0e20ec8014079a240094080026503cd8c80147d537c000aac4610002a5a2c04001a6e97b8007c08005d1192e10802414b51800900d9458003008000f1c5b578801a08006650275e4827c04ee5c01c0083e39500042c813e056040000204a1a4000a0806fa300de78800203ff44008a080a9bb0021b0815c08000f101fb58812a0210cc014a080a0010001b0807a0801b2300175c81ce0a13200006080051b004cfc8016081f83b000168803e080243d01481c80100800283c86de4800e08013690fe530800a08000e55073e480660832a89000150803c3f688800bc08019511918a0811edae2b4003633fac8004808001250c1ba880560801a03000f6480ea08006d908bb688010d266a800020205f4001e,
  0x17a92c001c227874006e0da200009a08000ad08002690b44bd00320810187000cb880100ac2d80008080266f05456880460a24c7100000c80f60800313378e408140082db650002c0801e592b8c005a0928ce700001080a04addb00134081fdf30001e88304045120001a0800cb3080da4801c0f91ec003c08008f5bbbce480560801bbf00275080a6082c94700030c8012080063d2b8660803608026dd000f2480320807ca300155081ec080040700c128800608016090053fc804e080024b01a9b0800a082410f00006c80d40800265006464803c08002ab00d96c800408033a3014c34801a0801df502c1a0801808007f700689080040532f80018090a9800060800e2103df8c80180802bbd017f4c8080080472f0029cc80541c33e40006162628005e1ec084004e5dc6f00020437c5000b808004b117f580807a080df4b00607c815c080002f2bda5c80540805437002434806c027a4c00300801b41094d748052,
  0x800bfb78909c819a080092f0901a080900828309000a4080100800047080013d0b45a1000e0b720d3000004803c096bb6900002c8006080074f015b80808e09b16c0026098198012a080006719059c80180800bb901bb4c80060817abf000198801808699cb000048801a081058f001714805e0849d8001e0f9b1c005c0be836d00000480061022780036080d1c012aaab1b803cc080033d0da310811c08197bf00099881aa83663c00880804243001824804813401c001a0fd4b00004080215f000948804408000e50e5f608048055d90001c36b6b8000808118c70005d880ca08001c908721c80180800233752604804a111ef0025e08006cd00f7fc807e08004eb0b7ea881a807120800300b7708003c02c6d0004208001b7099a748018080d7d100237c822408000c57ed6b480b208005ab03ff30812e0801bc500b824823208083d7000cf080203116b000221fdd54002a08002f90b11988002,
  0x80017f08002e3017ae50048080159b00357c810806e3dc010a12c7a0002e0801181080dcc816803530400c808f928d00001480b857342c00e60806719001ad8807e08011f5061274823a08000c708001d3025d7900cc0800083080020b04192100b803c7b0004a080fa0d003094803c0800c2f05e99c809408c6d3f00003c800e11b0600040d999e0000c0257880002080069d3269748024025c7c005e080085d027900806621138c01260800b23002868805c01fdb00298080235100cc0080c80395f0001c0801a2d072eb880300f8d18006c08003fd02eb00800c0800199116fe8800808005d5085e988042b6b11400280833b4100072c81080800f6b000f848038138eb4002e09db48004a063274006008fd357000014807008482a700006c81c80805d67000ffc802c091f79100002c81baba307803086d4cc8001c08023f31031108020094cf0003c0808207000f28801808092870028a8806a,
  0xe4ec0008a08170350001cc801e080003d0dccd080041d173800680800d3d00bd088004080998500a950803e079aec0006080074b4495588028080040900b298802c080092300296080040800b930b05f8801e3de63c002c0800cb52013dc804604ce48024c0a5d20062a4a7354001e084bf89000030800608003d10ca944800617c1180020081180d0026c880300803805002af880660800dd3001f0c800c05e0ac0022373710007445acd800060800c770016e481e075b2dc00700802fa50077dc802a080004308000bf0c751900084fc1780006028f84005208006df003a98803e0fe24c02560808ed300ae60807a04d294002e4ea950003e01f4b400ca023b8000260802f57009cf4805805e8b40320080259f02b45c800604a69800b8104fb8007a2ae7d4002201f4d00008482f8000163250ec006269083000be,
  0x37fc3000300802b4b000a308024080098f00b3f8803071352800420511f4001805a3ec002a0810f5b003a40805a15dcc4001208005cf062c48802a5b9c64004c969f24010e080033708005ad0079e100d208005ab0d62548440080254f00335c80d608b9d77000030800c080004f08000970b24b9000e08080db000f34802216e40800b6516e4400280800fd9003c5481d6a8835001002b101000480cfba0002a080510d0033b480320ccd780024080005308001a504196100160801d990fc1a48038065f8c003c04841c000c08004ff1faf2c80189b5c0c00821ef0c000360800f6703783c8054085d9e30000fc80140a688c000c080349700d4d4802408004e1360574816c080615b0077ac81820800c950018888250b899c8012208017d500225482b836247c00ac08000ef0715d48036080006b024e70802608032ed0032a4800c28ba3c0022021168001408000df0800199033be10090,
  0x358c0004e0807d3f00034481ea07683000840815f9100019880ce0802581005ec4800c082fd5b0000ec803003677c000a08000bf0800241050be1006208006232606e480220806db700c408804e0ba7d4003e5def00000c0a00933000008800a098885d000024802601c198000c080022d007930801e0205fc003a080132d01b9c0800603939c00a208065570002d080b44732680564c132c001f4080630d0011a880180c17d800183401f8004c0800eb908a420800608136b100012c809e0800c25a3db48803608256b70000a48010a0e294008c0805f5d000d04802e080586d000cd880ead7adec006e08005ab016f888048058a98006c073c000046058314002005be8c000c334aec00060814f4d0000d0800659db3c00302d550c006a081489900231081bc0800aed81e7d8836c0800dfd1366808006080685d0198cc80427cfbf0004e080153d003dbc8002,
  0x8001cd62d2cc80de080015dd720d08004083cec50000a8849808000a708000b509d4b9028e07c71c001208000470348a8801a1a0764000412c3b400440995d4004816abb4002a053d70000a0a4c1c004a080baa300195880180bdaa800126b399c005ed96de80044080016100d5d08016080060d0a095c8014085cf2300005c81d408024f500229480820848df300045080a808000c5149880813e05fb14025e0815dd90000d8803807a378003008002ef080059500fad9003630886c006a16d0e80050080651101b3f8807c08024c505d96080560841cd700016c802a15c160002a35b7d4002ea00bf00002d88dbc0004080bc3b00255c80bc0620a4004201d87800224235340026080521b002f08801c035a60005695e16c009a14214000de080163d00cd14817608085b700353880ea0802429001bd483c4080082100768c803008005e7019a64800e,
  0x8a63ff00001c803a080a1ad0053d0809808003b91e9200802e08000fb08001250a7905000e0d3cd80024080518900f140801e42935c001e0800ceb07fd78804e089464007218011800940e8620003608039a7000fe4803828de9400180800d790255f4807e09a498005e080015d019e0c8086059cf000f028e0700006084017700005c805a08008e9007cd0804c080032b0baf18811c08018350062e0803a0800be929feec800c774ce40140080033701433c803c17953c00a8226f9c011a080042500927882d640dfe40118208a6400080805c09005b3c802e058830004a15bb7c0108080094f005314801c068754009e45fb48002e0803a31000a74804a01c7a8001008021af0bb338808c0a49b750000108040085406d000030801801dbe000200807d1d000d608088080bc5d001d1080de0800745479bec808464a13c01801ab494004a047bd80006,
  0x80043f04cfa4816808049b501d754801e113b68004857892800441a0630007008027c5011430801e08196750003248060af451400020802543008c50801601c08c002608000a731ca68803008009e31471b8801e75b54c0036a44c70001208028130144ec816c5d1d7c014003a57c04ec081ce8900009480360827d2d00035080de080063d111f34800a1d4840001e0852c4f000294800208159ad00038080640801105000d388066080251900597c80600819dff000654807a135d18004c08001bb0800377021d2100320805efd001634803608aaf0001636dca4003808007570237bc8084080634f002f3c805891da84003c080116f001644803c08441770000b480120801525032d188042c0888c0030080da7b0010d4800c080006d2e85f480120800da3004ba8802a080089b0035f4801e45424801a40809ac30017d081a408029e9000df88162042fe4055257abc0000c05b8a80002,
  0x623a9c000c0800ab56ec64c804e08061f100e0a080440484b8001e080172700cc74803a080023305d648802a0803605006dec802602bdc8001601d844000c08141a30000cc80247d8524002421d83c001e933108001808007eb9af248801e0802a5501d07c805a08011830409088014a457b00010080006d0226b08024ccd2d8003e1cae34001030a254009693db00021601cfbc004e7547e802821f1acc00200801ea10065d4808a0893d5d00002080de5701c4038a080098f091730804004f7d000060ee6ec0014085e9df00006480040802821000f84802c08536890001fc802804469400c008018a7000bf480140816b3b00206c8022080062f0045c080080800737002870801e11e4a4046008f6f4001208001cf8f98508026026fe400060ba268009a224e5c000236d300000c08151db0034d882860800d3d66cb4c8084,
  0x800985055410803008000c1028b30805409490b3000018801a0800355039e84806437ca7c00560800175038b40802487c0f8002a01c77400764b700800680472180006080a9310017d480580801a0501eedc805c0541dc0378084706b00007c806008469401c808012b90aa1048048080af6d005a04819808005e711600c80160801d9f0008b880120801a7d00a26c806e11c218014e92361c001805442c00140805cc300494c804852b9bc005208008331af0a08038080004f22b3108004380000392be48c00808004694ffa38800408009e3090210805408184e7001ae880140802ddf08f140802e080c005000144805a081231f002eb08038080038b08005d5005141003408074150003a8803c08002b3005ee082f60804f8700a6f482be09af48038408007c9308ff0806a0801223007a4c8014b8dbe400041c38fc006619f4a0003202990c001e5c2d000028080078b0540f080125d495c003c,
  0x5f1a3c013e0804ea10060b880f4080043f08006f7006571019a16da74001808023ef0018a485520800b032525d88034080033500a440803c08006bb002b688032034924005808d324008c25b2b4009a080044500b5c8802c0812ae700083080342ed088000e8cbc1c002e08364510002d0800c055ae800562e955c0028080f635000444808cba3dc4018009544400300801675100a2c8004021894003c04362c00540339fc002a0808b09000438800c88a5b0002606e2940058317424005095944c00060800d1f0031b88088080146b1a218880fe08032f30013ac80b2080384b00217882e2ab992403ba08000a37f1040800608237970010a480180800565b778cc802624f538006408b895500003080ba04c71c005c08007370035d4803c08019cf00166c80b885bbf40026491350003005267000360c9f603000004806008000fb03aafc800a,
  0x80066500e0b080580af7a000540809d3d000a6881d608105e900050c81600819d2100054c80ba08000a7443dd8843203b2ec0032219d7000583c3720008008006bb142760801e08006850024a480540806265003af4800a080612d00e0e88024080020b080064100b5e1004408008bd0039b88016080003d08000b35395450012057138009217338c000630b12800764cbd44003e0dbd3000ee729fcc018810d27c010206b5000046080061f1e3fcc80420800371061d10804a8314b400162f02b00002080035560c53c8376040bc000fc081ad1700061880c808068b1000b1880048c03d00026080223103effc802842d884013e080f6eb0037c8811a0a5abc000202dce00010412440000808001c100adb0800408007cf009ca88062052f1c003408007370d6f148132080f9fd005178802a3d7afc00361e3ca800388057c80004080246702ad208026,
  0x800fd100ec80806c08000e5033e488034026f4000900800061040e608066080003b06ab6c8104100ff405a47cbbac00320385a0002408bdcd90000288034082740d0003f080020803c65008f6c80240d111400ae664b68006a0fcb3402c02c6cb4000a037920003c080020b00cc188036080244101986c800e08007ed01c0a0803c084ffcd000358800a081cdf300108c80560800449081c988010080136d066258806008002ab03379880120802fc30007a480782b7f1c00560d0c18001e1e15d402160800a7f00152081d8a75e9000205fe37000761382c4020008124750000ec819808011fb23774c800a09498000206562c0005a0801a3508935c80e20c03d800b4080022d00972080060f171c00180800071086784800e159f080010060078001a1a5864003669ede8004c0807a9300ae30800806f3a0008408017bf00b8e88024,
  0x8002b33676448002080ac37000998801e08001993017b4802a098308002402e7c000660801fa50034dc802408002bd01669c802408004fd2006bc804e08010030e84c8801212d2ac00de9cf4d802620a90f8d00000c81c807905c000e03c96804440801ec5002a5080180803b81001340800a08014b7002f648024080004f10a04c802c131c0c00b40801c13001034801e021f08000c9e86d00036080040701092480a6080001f0744788054080002f080009727a591008008000c108003f1014811000a080157f0b28e480841d9a9c0050037bbc000408000e9080017b025aad003801e854000606bf300018,
]

theorem S0 : RSFrame.seg 52065480000000 52065480997714 0x514500004154540155105155140145555555055555145145145145155105155145145145545145145145555144545545155155145145145155555545145545155145145155155155555145545555145545145555145145145545145155145545545555145155145145555145145145145155555155145545155555145155545545145155555145155145145155545155145145145145155555555155155545555145555545155555555155555145545155545155545155155545145545555145155555155545545155154155155155155555545545555555155155155155550555555555555555545545555155545155555555155555545555555555155545545555155145145555555555555145545155555544555555555555555555555155555545555545555145555545555155545555555545155555155555545555155155555555155545555555555545155555545145555555545155555555155555555545155555555155555555555155555555555555555555555555155555555555555555555545155555555145555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065479991808 0x0 D0 7530 = true := by decide +kernel

theorem F : RSFrame.finOK 52065480000000 52065481000000 52065480997714 0x514500004154540155105155140145555555055555145145145145155105155145145145545145145145555144545545155155145145145155555545145545155145145155155155555145545555145545145555145145145545145155145545545555145155145145555145145145145155555155145545155555145155545545145155555145155145145155545155145145145145155555555155155545555145555545155555555155555145545155545155545155155545145545555145155555155545545155154155155155155555545545555555155155155155550555555555555555545545555155545155555555155555545555555555155545545555155145145555555555555145545155555544555555555555555555555155555545555545555145555545555155545555555545155555155555545555155155555555155545555555555545155555545145555555545155555555155555555545155555555155555555555155555555555555555555555555155555555555555555555545155555555145555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065480 * 1000000 ≤ n → n < 52065481 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065480000000 52065479991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065480 <= b) (hhi : b < 52065481) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065480 52065481 RSData.cov b hb hlo hhi
