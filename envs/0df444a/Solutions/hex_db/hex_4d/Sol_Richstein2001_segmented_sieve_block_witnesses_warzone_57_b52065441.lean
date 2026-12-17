-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065441
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:08:08.729244+00:00
-- url     : https://prove2.me/submissions/4f0fa437-f1a4-47ad-9e63-9a46346fb5b0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065441. Every even n in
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
  0x1c7da000220808df5000e7c80660800577038070801e08002c502eee4802603a8f8002a08151db0013f4801e08008594431c880103d6698001e08028310250bc801e5b22a0005a023dfc017407c554003802101c005e0821839000108838003b1b8006008013f90175d883845bc330004c0be488003c11a300000e0800137014b4c80180a000c00420a27387000010801802ec00002e0800a67006c24800e0752a800422504fc003603ea88004601d0f4001408043f100487480700803fbf000dd480da12fdf0002296c8ac0098d2d1d400100819769001a0480621a6528002e080040f07b12c806c0803d0d019d948026b3d1e8000a086429100003c801e249e88000c08005ab00cc308012080345502f3dc8036434e80001e080011500e33480500800dcd1ac09c8024080110b00206c801c1d82fc00508673141606,
  0x8294bf0000c080f0c80d6000a40800293100f5881ba04a28c00080804d3300d6fc808808002510252e4801a0800a8500f130802227f57c00540803f79003ec4801e080060d004db88032080513500032c803c083cc9b00007c80280caac4000808fda400640802f2707ba5c80440923f1900002c800a08091f900244880324eda5c0268307a04016e0804ecd001428800809ef25700000880340801069000f00805c0800c4157222880d208031d500b7a4808e080110b003b28810408003e525c58080900800097080015b019a61032419439800d21dd0ac004e08011ef009808802888f6f80012083394004802d30c0018170f4c002c611af4007c5112e4003c0804a57000324802601a1d0010e6bd884040e0d00a8004008210490001f8806c08058d3002d0080e60848817000064809435669400d80800ed1018e64803627f99000149cf5480096cf3bd4001e,
  0x82eec02a60801ab900e4b8802a080d033003124808402c42c00ee2b7eb0001804e5a0003040b240005c4309880010036c18002a08013570957b480b4020e44000c08065ad00bae4800808009d90020a480160800e35011fe8801a080201b008f84800a0800f4d355a708036ba82bc0018080f499004bcc803e1516e800045e6650001404e69803003a499802040804aed0162408016036aec032a08000bf08001fd04c2c100860a4a3400220809c0100a8f0801a080061f023464800a01eee8001e0804c9300377480300800dcd001344800c4fdc94002c080d74d004f6c80220c1f08001408040430114b080d008225490004b0800e08000c5080010f25d135000a0f40e000f608004e1002d3c805c08000470639ec802a7a0ee800220801fa502e41c807a01f9f00040085d3f100003082940256c8000826aed8000c372fe002400800a6344c5a080d0,
  0x233f800720723c4006005719400fa062790016e08031c709755481880c038ef00000480a60800d55004ed882b81f5198003661cd4c001a045328001e081a1f1000a3480b40800241745f9c807c080011b028ca4801a2f7b68001208006d9002ffc801e1f0448001ebefb9400120802f29002b48800408001c903567080060800a5700722480080804393011f8c8084b7d0cc0126080011b201c40810e04bb7402c4adbdd4001c08001cd068c7c8048080079f0122348024074a0c002a080247d00c82880c07654c803960800e75005154800e04cc9000060460b40012080c349000c4080b405d788003c087add10001608016080024b00ff3c8012033ed0005a0333b40006076d10000e02584c00788bd00c0126040748004614df9c0078081a1d30017f48030083fff500003c80200f307c00ee080006d4bb40081d6,
  0x8010510034308016b6606400c608011450c1818805c04be2000584e4530002c08c110900005881000802b970052f8800e02f884014e08005fb0253e0801e0815623000f0c8492080001f472800802a080065301827c8008080169700545c801608001190ce8b0800208017d508a10c8012382a9800540815b410032e0801e08019b1034dbc803665dab800363259fc001003a3bc00e00801b4f001eec8370080f2330001bc80120802d6504d058800e08017f5014c0c80a60800eb7081240806e08009350155548072083733300008080420800137099a348034240d8c003001d5ec001808000c12626748032080003515c3a0803008dcf7f000040800c08013910283d880180807c37002318802e29c84401020822dc300067883d208017bf000b7c8014080143b004f24809002080c0030093513d00002c80b2234df8000c0801e95013ad08008080c4a50044c0801c051d98000c2aee50004a080017b02a9dc805a,
  0x80017500e9b880425b57a40030080643900240c805a080101f007ef0836609f8af300000c80a2267e40002c0816cbb0029f880160dcf1404da080116944f11880de439e5400140252640010080358f00201c80080651ec00420817ed90002f0801e08020ed03b6748006cbb62800160805da301f62c8024080332f023f04800e03c778000c080078b00b0808030096cdbf000020808808005a700b850803e149e8400360802fed00d7f8804e5f6dbc003c0224bc004202fdd002162d7084013808057130042c48042080b051003d90809011b6d000100cdd70004803486000204583e000884fd85000082adac000827904ac000608005bf097bf08054029da800181f591800240800a630028b0800208671f90000dc82be0804061000e3081b401a26800e602c564000608046810179508010080026b01fef08030080296f0015308020,
  0xd8d998000e08050830004ac800a0884bdb0000488024080002ba3bd80805a0802bfd00146480121858c800200d02c8000c0802bcd016d90800604b55c00340801525001eb48020184724004608005d55212b08012057e04005402bddc001ea3ff3800b49f7aa000383788900004027f48005408b680000ca19c58008608019db022ae480400800af1001f8c814c99064c05d606b1380010080020b0c96a8802a0285e4005a2831d0008a01aa54004e08003a96a29c080145cc6480010080003b080011905c17900240800191080022306081100665fea04000c073854005a3c5358006808357b3000748807c0805c090015f0812208378910001c4800c062194000a45732000123c7d1c000c0603fc00800cc67c001c0885e1300012c800c0800e35000fcc80621dbcd0001808824bd000020804e0a42c4002e,
  0x1a2f980050c16088003a08016d30405b480360807c69009d9880060ac1dc003c0800511019224801a02bf60001e080429704d8c4800a0800d79437af0801a080215f088004800c09762400460800821018a0880e60806caf00140c829e2f9df0002608006df0800757003d050016080373f0082f88254056c30019c08879af00007881f20800e8f112f2c800e087d23d00003880100801b5500af6880428e794c0036080060700826880780800cf100526880de080005909f27c800e0826ad30007c080600802acd09b500802a2e6214003008010f105e9ac803c080143314d1c48030083b5df0003dc80182eee2c00068d1108001008e08d900004880f80712e8000a6315e400128e1d90007a080024b0adb6482761729d005ca04704400cc0818e29000094804c27e1cc0038544ffc008e08009891191c080063f909c003e0800b470066f8800a0804087003534803c080141b002184805a,
  0x80277706159080060801ab11a8ac4802a080429103f2708024333fa8000e4bf544001613c0800006080016105454c8030080344500a56c802a080006b08001c90b7841019a080079d0157fc80f008025cf0008d480580802753019764806e080881900182082ee084099700005c808208017c902a9c080ea97d91c000c08018a7047ab480240ab39c003ea882100046080091d01076480320807cf70016a0807622cfa4001808000650842348060223c7400500820eb700008c801c08528ef0002f4805637ad40005e0923947000024807208468fb0002a0801e01ffbc005c0800b6501e79c801c629f04005a019a4000620801f9116630480b85a9ce40176197ea000ea0b56c4008204f87800062860bc00960430b0004208005d501f14c808c5a506c04140ef44400a2080063d2f0b48805896ba4800020d49cc005807ef8400542521d40012,
  0x5425c0112080072715c9f08032086f74b0000c48070081676900083480360800ad96fc600801a080478900625c80300442fc004608bcfef00006080387fa2d000884db7a0002008007ed002a208034366f4800783b2d58000e208b1c00461e53a0024808016d3046970855608000e508001df0193a500206754e4000a0802fb3002670800e1f199c00100808d0100e22c807203ba30003c080018500c498803008007db0020888030036fd8003268e034002a080003d046880801005af60005a90074400380800ab50108dc800a2eef48004a080ba7900115480180b82ac0010387774001e0800ceb55efa8809815470800649ee530003203d07c02c408266f900094480ba0800eb7002630857c88a4f8007e0bc794003c0803b8100f56c809a262ef0009c0800cc7005d188006080092b036f24803e08001a300bbf0803a08006072ab91c8036,
  0x801f9d140d6080260d5db40094084776d00012c80505f50b4030008026dd001b348016068a60001e0800493083c34803ebd929800789adbd800280975639000018800c063390000608002dd06f05480481f4ebc004e08002d700ead8802c0820f750001c080dca7bc98027e3a9bec00960801609000ee081780801843000ed080a20801d230af8848050080157f0c96948016080115f002e208014149ba8003408002bd0e931080080800985843940800a08001850561b48044d373540004086e309000024800e080033bb5d200800a16fa4c005a080854f001a58818008003470892688128081234700050880540800b6f3b2dc0810008594b5000240801e080103d04bf5485d288cd60004883dfb000280800097018d80804a24277c002e0c32d0000e08001330975c4800608511af0000c8807c08007090020708078322680001aa6976c005e6d3d10006e14de8400f0,
  0x364b8001c08007e121c0c0803e0801867004c348042048bc0005241565c027ed3eaa0022803233000e4080166f24a658800c08019c700c550800a3a40dc001e0829c5f0004e0803005f640002a092a41500000c8042080ab01000888807e192a14004208029bf005028807a080046301e02c802e8947c80018038b6800a20883bc003c0800c9500996c8008080901700113c802808459df00042c8030080eb6100030c803611640000540ad20802180805c89007fb8809608058c7001f6480ea4987d8004603b3ac01d67d639002aa0800a130104dc801403aa84009a0264c000121b711c0048400b2400360801fff0013e080b0085a51b000040804208002ab1663cc806c081bb3b001dfc802e080501b004a28806202030c002e08107a10001c88036081595b000b4c807401e4ac0282082730009679401400040800599086e44801e,
  0x803b530006f08018080069d08eb00800c0b6268000601980c0012292788002437e4b00038080333500280080180879abf00007080e40800e090017f880340643e000121856340002081b8cb0005f8803608488770003148106496b000276080431f008b748242080094d002b908048bf8100000408079ff0006d880080a45741000008801608000c5080037701ed15001e080001d773b80806c080023300cd0880240800a97055920821e080055d0187048034081c6ed0001d4800883629c0030541b8c00880806703004ecc80180804255008454801a0873001000038800a01c464000808007db016f0c801c08006c5002814806820e0240030080179f007ff485986756cc00784cd03400060800653021660803602f07c000608003971d9c2880320a28b400464a7018006839e81800240ec4a000cc0835285000478818010d25801ae0800cb90365dc8002093d3fb0000288018,
  0x1a310005c0cffe800826b7d740080a7adb400165fd16800501cb298002e08001c1045da480060800061222c0080600a17c000120803d210009848072aff9f8002a05f87400080803dcf01210c86880803e4103293480d26dce6000180abe70007e08035b7000fcc80080cc37c00820f13e0003e080fadf00031c8036079808003408004a9013fb08032433bf40018080121f0468a48010080571f001a7c80320afa78006408382d50000f080782097c000deac7e440038056efc001e157088000a6dc074001e0805399009d68807a0d23d40136083bf5300007880320800107080040903b435055208082c70009a080d808072d7001070805a0801d9515ae7c819e1d8600000c5cf3a800300800b570017a8801c080007f10c110806c0802ce900067880780d74a8000c08015c531a97080780800065236b80808a08031670412ec801e,
  0x80187d1cbd5c800c6422c400540800ae7002eec801ad595300070182430008c0800335077458806a093f33100000c806867a33c003003c974005420a214001c08007794a5a1c80a208090430032708038024b8000700800853001aa0803c421f98029408016cf009f0082cc0812f910008d8838408045f501c3a080100803e63004bc08056080163d0b96cc802208000fb012ab08032080010d564be480720802225041888808809ac41f0000188090080dc9f0001088002080038f004d44801e449c38002208017f305dcfc8072080554f02cdf080200801b23052df0800a1d83140002022cd8001c234060007a896be400120467080028310d58000c0fc720000c020e3800240800047080004f06ae01008a080063d0171e481dc08008f900524c836c08012df294dac8004056eec00440333d40012058b88005e180294000e09f579f000010804608004b100789c802a,
  0x1618c8006e4aa0d4004c398e2c002cdb0c64006002e2dc00c60270a00138021e9000c408023d50029b880cc08014e300e6d080ea0803d1f00081c80b4037cec03f6084a58b00004880f00a681800c80b6a2190000088066080a8c1004a148036080052903f880800c08215990001b8801208145e7001eec8070080003b177f3c808608002ab00aad880040656700048080050b114cc08050080413f01a0e08072a1b9b40010080019108163c800e028c0000043c8298004208402f10002ac800608013370127c88032080a03f00058c800ccdb434005a080243d0ea33880240800e17005ad0819c08001cf00d90880801f235800ae08001c900b4d48258449fd402e6087260d000120810a080307d01043c808208003f505e7b8805c04d150000c03fb6800640d8a5000561efeec00ac080109100360c80240800e2f0c0eac8020080076100634c800a0775b000c6,
  0x118e7c009a080155f020cd0800c9ef0e80012080aa4d00039c802a1c4d0000482daef0004418e9a8002808001df08003f1015b590008080bff3004d78802876750800d40839eb1000410814808002dd08004cd00b10103a40801ef7019ca880049b4db0001e0800acf031cd4806056cdcc00140810e650000dc801e0a39d000be08000ef07a4cc80200802f27007d2c801608004450317288024c5dd2000e065186000b80a79d0003e136ec40082080009d1ebe50801e08000fb01971c80080800ec3095c5c803c131284007001a69400720b5458045e0514f401fc0515f4000e0801fff0028a880120818b93000454804e18fb7800783a3a68008203906c005060ad24003a081d36b00015080184ef36000380809b8d0039708010090c30004a3a501c000c080071f00fd348064d2d494000c119c1c00021976000004,
  0x21f938003c0801f49184ab080240808fe10078c88012080dc7500040c80060800bb901f238804e086526900013480101335b4001acd556800040e5e600018080042d08006cd0074d1004408006d35c406880a2086a303000124800c02e7e40042081421f000118800a30db6c01380800a31003774802a0820af50003f0803c03a1b80008155c7800840804ad50003e0802208003df0a4ae48068081208b000d24802e0800a670192908098098e4000460b7cb4004e0800ae72a19388104080de83005350805a080019119ecec800c03a084002208021af00900080c2a4d304056a4d9b88004608915fb0000548036d09dd00020118eb0007208003350b47b480eeb3ac300140080159b0199d081140808f450081f8804608425d500018c803e080fd55003200803008000c705bb20803c086ae0b000038805258677c00321effa000340800151031db8802a08002cf0dac94801e08003591cf7588032,
  0x22328004208ba87500008c801c08000df1b24b4800208023f30011088012080abfb0007b48040080049d1d29d4802008219730000ac8252097701700001081bc08000b30f12c8855808000471f821880363d7774003619c0100028096ea0003c043b7800140800c8900130080400815233000a80803e054494001c08010730033b48024080570b004494802008fc17b00001480160800e2f0d930880122320bc006c064d040020080815900024480466b5350004e09a929300000c8006907f08007805056800121347fc002a0802beb000540801801a0d0005601fbec001c080058f09e07c80a207480800260807d3300ff4c806418507c0002047f50003626029c000a080048101cf50800619de2c001a08003f50216b080466028a4036008004c70040a480680c64d19000004862ecda5c8000c02ce8000140bcb58004621ac440002,
  0x561e40066089a2f1000030801220b0d40036080a10500162080ec08018e500af2880400389580032080258d0534ac80a60805abb011238844a01dff4039e080f4c3000238804c0815a430017708066a6f344006e0805c4b009fc8801e08026d500277c80a048c7d4005c02ece4000608045f700fde8803401b1e00008082c5670000508048036280007e33f6640022080ecf5001bc0801a21295400286cf6e4000e02bb20002e0ac05c000e0811a1d0009f880160d12ec000e080b9ef0001a0802409cc2fb0000088040080238309c64881dc082e3270000e080ba0802ed300fa3c80e8080321705be2481f20803b23024018841008000a7026548803008085a9001268800a26e68c002402cd3c00363f9150004223affc00ae9e6fd0006604c3740002317e40000c08405430000988054080116f005480801608001fd01755c800c080010108002f50229450002,
  0xdf49c002469a4740264033ba404b686c8d0007c02cd4800020810223001094802e2bdb080012059a6c0056080010d13f31880760a281c0002080268f03f0c88024080023b5c7b5080282caba0000c01b8e8000608008db0411e48018040aac005a0806e9301c60880600801645001728803601b6b4009e02e27000ae440c6c004029211c002408007370535a480360804eb3033a20802c03add800a6351324000e27d660008808027b303519083d40800fef2b0c1880e80801da509f588840808014b722b918806c5145f000441672280018080078d047f4880101184e8001e08016ed008f94802c975ca4003408047cb0080c4805001ed3c005a0800ec3007478801039cfd8008608a82dd00001c80120eaba8000608103c30000f4802208007273f706880080800f9510475880f00800bb70122c880b4b900f0000a,
  0x321338001e08018f500dd2c80a2081c7b7000f68818c08003f5003d0080c4aa45e800621f9b1c001208002d7016030803008183f5001390802a528a3c0028080375d00e2a48188023a1c03940800e7101527c81100232e4001c030c84001868ea1c005a080037700f7c88038080118114d338808e0800fe91cf23c80bc038dbc005a2190200010051840005008000a30223608028adf13000120809d3d000c3c8008080448f01cf0c800c0801a35001dbc803a08005777d5f5080aa08004e1007f6c80a85ab0b400840801fe100bfa48220080a4e1008544811414661c01760801c19048e30813c080074f012138807a01d35c0082080009502cfa081a00800727128920804c080556f0011e8807e080136915794480f808016af00267480282015f4002c089e0ad00004c801026e53c000680f088001208003d73aab44803e96bcd8002e0be4c400c8080130d00c8b48018,
  0x8003df080044f00ba29008a08000e906968c8070081f951001614801208002570141c0801e0319a40050081545d000d3c8012080007108000a3058fc1002822be10003c0804ce10040388032028c6c00520255f0001e45332400060802735026dd8802a080ae59007fbc8026420028002e080041b743afc80320801a69001f488058053fb8001408020630017b0803c026d0800e2080361102e3a4808608015c10052d8807e080bcd5007804807051e15400cc08006fb00264c84320d3b9002ac01dd78003e0807e71000b8c80468f62500014192398001c080055d15f21080bc1fd0d8006c08b1c00024080109315d0588012081428b0000bc801215707000187c078000827a09c400120801c55002fb8801e08029050bc88c80242374ec0036080ba170004c880ba080098f0bc85c800e55a5d80046072444000c0197dc002c08002e700514c80360800755015230806c,
  0x80252700cbdc80420804f750220b080480670e0004208002bd138834842e087d455000080802209b13c0014a72804007801c13c00421f68e0000c0804729018128800a08001af0666fc804433b8e400841235cc00cc080211300ebe48058a1024400c8043c6c00169e9e2000560a7abc00ac080044300825c81140803c89037d4c802a0493e00018080474d001710806008279ef0000f080bc08c99804a2bb0b54000e1a9a68004c08000b308002bd071401005008001c94248e0804608017f5075924808a0804f1900aa4080140807b350074c88028273c48006e036224008a080299b00c2d881e0aae628000caa3380003408012cd020fe8803203fd8400e2080db9100177080e008072fd00431080600842f3d00041080223b07fc0012301698003c0800dff35f13080480a11000012a7615400aa08ba780382080005905256c8356,
  0x80085d04f83c802008b99e900001c80122abf7800160880e730000248006204ae0003008001df220140805a0fc53400022aa508001e4afa4c000c0800f290016b4801e5d07b8014a05876c049c0800083034764800c0800b03034614801e9dde68001e0806faf004ee48062080025701a3f8c02a0234dc0042a3d68000280805903000690802608166690006148016080276d05827880300809af7000d088072080432500de9c80de080026b009ac88224080022d080038b00ed710016147a1400121ca8200056080058f002f9c80661ef758000416a460002434c4e8002c08269770002008036087eb40018080676f004a14805808002b30e739c803e0802717006818802e3a7bd40054080c6970009fc80321f36d0001e20581c001608023c5001c388056080703900035c80460800251206430807808000d305c1c080fe02c14c033a080015b335c7080860e645c0028,
  0x5b651800b0083395300008880043eb680001e080f93b00026481c4080ddab0002e480160800db7021e108060096630002008011e7062b108004080012501daa880440800107019700802a080c8570013b4804e51fbb0001c01b198008603779c0316080250701f6e0822a1bef74002e0810f69002310802c068c780016667344002a0803a67010b48803209a6b4f00001c801208007db1972108016b23b24006008005150a491c80023f16a000be0891d7100003c81100800511017d1480240803f8b00043480041000043ae72e480120ca35000022619ec006a0800eb70439c8801408003470e2210801e01e72400b408026c900188c81420645780104080035b67372080900349c004540c7c08004208007e1001f5c80c8498c74005e092f23300001880300801bef000ca8802ca55a70005e080214f000dbc802c4519cc001e0807925010ac08034080470f025cc8804e,
  0x34fcb00012a7bf14002c08004930046f480067c2d180006081631f00207480284ce2c4001a4565c8003c3958a0007008024670009c0800605f2ec000615c3d8001a0800ceb0324748054063554000a9281b80008080307d000878811e6c7494004801b774001404db840018106694007e087c18900011882080804067000e88820a08035a1001cec85d008003fb8a008480083608ec00961be828002808002578ca798800626273400180293dc003c15a47c002a058e3000020802cef0007f48030083e7130001cc802a08adce900005880242c7b50000a08006df00e82c801e084049b00006080060800061080015161689d00921fd15000360802dd304fb348006042388000c095d2000f628107400660801b310084f88048082d30b000458805208026b3008604806e0802db3002258805e098c07d00000c80145e9b8c0046,
  0x80276b01cd108002080016f45fca4808e04ccb0002a08045af00c54c803c17754c0062217f60002ec26c4c0072028620000827a150005e0813559000aec801a080260b00172081ae080043f02259c817c0c722c01740f172c03e80b8aac0056081bceb0007e8802a080092517299c805e08004cf003678808a898f2c0024243e04001408033cb055f848006080043f015538802808b74810000188026080064912d954801208004eb0093f880040803a31059700801474cd3800300800dc9003b088042088a10300001c80c40be74c002c366ea4001e08771350001288040080ba5f00aab8802a0802665001f748032526be0000a02af9c007e03f390002c0776680022080076d02e80c803c028fec00362a531000fc9683e8012c0800bb90053408194082966f0000f884a80801085006798801408329090000a0819c16720801220338a4003a,
  0x862947000034800a080002b2b1598804a0801a51001fc4816e85ee78021c08001f702c68081ea02ef1403680801f67000884800a08002f908004a30158890044080006508002e302b1c1004c0803d2102a7c880420ff6cc000c7e43bc0012088428003208021b304ab64803408002dd05817c806c08001610905c48044489a6c007e0803cdd00bec0805e0800449008a3c800208000475f3c008078083ef4b0000508016080008308000c505bbb500200300040010080655300774c80680500ec000408bca590000848066a550a000209dc3a0003a0814927000fb4806208059750007d8819e0224cc041801e03c005008009ad0026d4801208004fd07f1c8807c08007db038940803c08016091aff88802a08130af00026480080800bdda4297c800c030a4c003a0800a13001848812808000a3080018d10f80900d20821fa1000bbc80480803afd0040248096116f9800540c6680001c1b95e800060821a2b000684807a08020fb0345f8801c,
  0x6ca7080052080046300cabc8032080069d5e9480804e080be5b001bd48052199ec0001e7c5aec03780800c9500ab2480180800ce30674dc80e408370c006608000350a4cd0801a0802a01000554803c080883d00b72c809006913c006a4c72b00068082b3eb0001a0806612f9c400541bffc4002e026a300062080042d080052f00406d001295f678006408240e90005a080c2080006507a89482da08072250006a88012492c24009208016cf2e5da0801808014e30e9f30804e08001b108001f700b5cd025001ce3c01fa08acf81000080805a894e5c00240dbadc004e07a8b8000a060d44000807957c001e080020b08008dd007239001c040230004810824000c0b18f40001225998c0018100004f5c9cdc803801c96c001e0800e170017c0801c08004e103b5c8802a080c3e300012c804433d64c00169a0b00000205ab9c001c1db17c0044,
  0x8838f70000dc80ae100002591f94080300801f91005720801c0ada48000c08024050219f0813253768400ea02eb1804ac01cd80001e08016e5031afc80404ca3dc000608078590003788002080585d0081ec80040c19ec001e0842a55000210801e61653c000602cda8002008045e3002ca880760800191080024b0303cd00b4111ad4007201d9100104d3e23801bc08036ad00f59080b4074ae8002a02a9a400b40e6e9c00180800b1b058bd48012080023b035dc882dc08002390fe50082c408000df026b48801e0761d4005802691c002aaaa6780006080280d02c91c802a19f0c800725da7c4001a080022308005db0085c100040800c2541de28801e0808bbb00138c803688bcf0005473ea98004408007d30222e0800c0e9528012a3b0a240170080102500443c8046080052f0c8f8880240a65c000c6081790f002b2c801207f7100044,
  0x899751000074803a0800223009588802a02820c00441eac1c009a08075a10078a8801e886a4c00440803b0300782c807606ac98001208000c7030c9c808c08199030022e4800a0813b0b001b18802a080f18d0042548018080102103c87c800e0807f61006218802e0800593b043b480240803a7900279c800c5446d400200800281021634800a080c181006ca881040daad0001803cbc0000a080023b0d84d4804202f5c8008025e4e8003a03404400862cd808006a0369fc003208015970c44f0812a7b1c5c007201b2280030493c9800a408103e50007f081f0177a5002a2080326f018af480a6080281b01e1e080cc0800833006d68804e0802acd00063c807a080151f0014688150080788b00a6b8801eab9ba400520800089080014b5c73790026082144500017c80de337970001c08076b700043880ea0800e9b0206c480189dae14003c08014e3099aa4803e0800bdd0ffdc080d2,
  0x80421f04fb90805a054c6c006e0801549000f808082080022d00b034803819c2c4000a080b8a500499880320808baf00cf9480180805449002fcc802e0800a75939c48800808013d5004508807e080159b000acc8006080288101f130801c080095500208880246a6f500104d3a488008a080259d00155c833a6d0e60039c724128000c3d6410002c080079d0087088022080154100165c80080809a0f0006a4805a08004c1005410804651633c000e0802f7d01e4e8802408004a36b51c0801e38c584003c0800f290386bc804608002e30b9a008002291f5c0012080326b000a78806c214900009a080d523001e2480f0080026b965034800c85a9c4001a08001eb0096a08012082d540060080404504ee748006080b1b300aa5080725f39b4000656dec0000c080067f051de8800608002f5094c348010080031d018dec80300821ac0026026890004608000b5080017b06ad4d00f2082297900016087da,
  0x124ae80030d7d318002c157b40000a0814bff000e648018080043f080052700402d001e080008908002ef0dadc10048a4f9700026080009d2473ac803c0dc33c000a0802c870144a8809c08002a53308a080aa062c2c0082080072760bb68873e087eac00f2465b68001e08001a301ccdc800a080973900034880b605a59c00f0b9a754001008039b300249c800e0804e2b001fd0800a1e92c4001208016192a6f4880300800a9f1abbd8800608001f70a8fcc8024080333506eb2c80087822ac006a3e03400006081249100030c808c08000f108002e7070c4d0016080033787135080320805cbd000304802e26c8b000f008008f5012d50800c0800a7b013f38802c08005952feee0801e0801279022aa48006029a68000c0811953001a80803042aea000dc01a1a80032080010106002c80dc03413402a6080d19500030083ae0800edb0916a481ee089818006a080151f03422480320ce1d00040,
  0xaa675c005208005175dc060804206ef1c001e0800821024060809020208000c808003e50d8f10806606048400120a4f00029e080023b0097d480780804337000e9480060804ac5003078803e3a8784003008032f3027644801e2ade700270728a5000a20802f570070fc8082080128f115ba8803245c1f401e412230400180aaa6c004408019ed0017848030052fdc004c0800ce5001dac8024049df400301d5884001e08003ad7c9668805603521c005e08006df0062a0803e07e7340034d95e6400f2396b48007653d7ec00740806cfd0006ac828e021268043640b99c01d6b7ccd0000c036148000a01b474002004e5cc00280554ac0044080033d08007b5007b4d000643cb40000608004bd0e8b2c809a25b600004a5072fc004c1517040084080055d08006f7005335000ea0bf50001c,
  0x800a9364d5e8801c7ce960002402f62800ae0897759000024816a080406100f028819e081429f00011c81cc080326300e46c80960800a57001a28802c08447b3000070808e080007108002e302b23d004e08f82630000188020058408000a08014d500dee480840a4ed3100000c801a4cf9a8001e08004c7139904804655eb4001d60807e9d0175b4808e08003c70b0b08800e080b20100059c806a08006a3007a58800e08002bd01574c80a80289dc00760801021001590800e11eb2c000432c3f4001a089248001c080047f725ca08062080161b02ce0c805809a6a40050080582b01a5dc8136083815f00006084d408052810269b880120803d9d00aeb4800204ae10002e08007b5303fcc80da0800e4b00b74080160803ebf00765c81fe0800463013d58813808070ed0001f8803c08026d50b835080081c75a000120801223001a8c8024a347ac000608001b7009538801801eb980012af479400426794300066,
  0x1ad76c000a2433f000560800ed5007f6c800c655c6c002e08010c9025a1080fe0800bcf0122cc800a081d9b3000fc08050202b200058080016110473080140811905004cb8806608046790019f4803c0800d5501738c802a08b36750000708018080110b002e008090122020005808001b1298a1081800800e35008370803c937428002c0810e17004d60800c080138b094228801e08092f3003e6c80280800ab5376734813a4b5d28005e4af0ac02400804f8100420c8468080023306a494805a378588008057abe80012080529701e7048004080169f004734801a080df85000e988022080c5db006c3c803e315d28001e08014330830b48010080034700af8c806208002bd005e48802a080384b000a64806605c7980006083418f00065c80060800b7b6efd5080e41d38a8003c0800a1300439080a0080184d007e308080042e500022084ad400321a8fe800468493840026082210015c,
  0x57fd8000e23de540058d352ac00184f9a4c0024080187f000ce4805a0800151013650801e08000a30387fc805008007bb090e5c8034414aa40110122354007c08980c90000cc802a0800a6f056d60802a080071f004b54802008001510ba5e4824a0802a4f035c28837208007dbbb46348012180ab0004a08001010160fc800a08001b107c848800e080011501b604801e0801df9007d3080060cb5f4005a019db000cc46b4a80070ac8ac8008c0802e07003ca080d2156a9400a24765e8007053a678000e51576400a6021d50000e2d8c2c002a08023590c418080a20c4576b000004804c030dd4000cbd99e4002a080e8e1001458806c08000a7080020901932100d2081c94f0014dc800e4f5be000b821a8300036699264027608038710012a88032086794b00002c8006430748002e77151c00182817e403a241c598010a,
  0x80038bc932b4801601d088002608009e306ce7480b809eb2c00260800773005f0081a261c3740156032190011a0800fa7000f84800c48333c045608000470800281082ba90014059450001008044830013b0804a0761fc00300800ed1003ab4803ab3c65800720810f790021248132080023b09f06080020806949000914803408007cf33860480860a5573100000880f0080059f23ca68800c080073701a3b0800c080089b0ace98809c08006550d78a0801808004810064308048034de000180363500036d6783c002e080863f000f1880200805c7d0018388052411a8c01e8275f74003ac9918000725b90d4003208007cd05528883720a40d4009a0801b2f008460803c0800da304dd18805408009ef00b10080564f808c0064088c551000024800c0286a4003e1f544800c00802197115e38803c73bb00004c15f2e80080027f9800969832c400fa,
  0x3f7700072746c1401e6034ea001620800c77443d04800a0826305000138805a423bf400260800241af07a880120830ff100046c80fa0b055000b608481f90003ac82803de1a4001401d59c001c080a2c500e904803e08004a90e472880227d388c00ec086776500008c800a0800d8b02aa08802a08766c005a080041b68d930800808472090000a0801208018ad00df04802e0802f8302ece080320800821073f9c81a80800565005b148144080164f01074c8008080c005009c7c80464cebb800620be547b0000048022080059f04ddc08042080024b008cc48014080087100c5ec8006080cff10088e88078c96e080024021c50005823cfa0027202bf6401c60353100074b77ad80090080017b01db58809c085d53b0001708024080adf30010b8800408000b501c620804208015c500891c8030080128f125a3c801805ca54002a08180a3000a38801208040b1006fb4805601ff28005a,
  0x8016af020610804a080018d08002830330bd005e08006fb015120831201a8440048c703bc004a081ebe9000d1880600f7eb8007607a2d400d4080110b13180c804ec0bdc8005201e7bc002a080061176d7f0806c080229f031d5881b60955440032047e1800d80809bc500045880ee0801e95009174807a0800515004e888030083271f00006880a00805e9f008da8804e045bdc0014050fb4005a0800959348050804e85fc6c0036026888000a080163301581c801a3580a003e24cc19401ca3294e8000a06e8d40012019830002008ae30000a2433e4000e34402000223d4a54004208006fd0174d881d605d6bc02fe3fd1d00036080156b008d9c80780808f9f00363c803298cf9000300d2a70001206868c003c23682400160800a630022c88042080a6ab001254800608006c5006498802408001cd5df9308170,
  0x23bac00d20805e0d0005a88078080058f004ce881f205074c0024086640300007c8010080033700ae3c801808041cb002c7c801e08000b50262e0801a13c3640094083ae37000354801a1b13d00018c98da0001c0802429009678800823fc6800820802a5f00c894801427241c003c186cac001696697800126564840032082aaed000080805a045a5401720a15c8009608002f50397d4801408016f9000ebc804c027c6c000608000bf080024113ab51004e080247900180c81400804ded000a3482200800493006d4480de08000d32b1328806e9d5d9c003a217d280008080049d0068d880840803ff100323082e6080003b08000710a3b8500b0072f4c001608591b30000a8806c080044300f3c08020173000001c0800aed1108c88044087684700004080240801a4d03eb28802e0866e7500003c8014029edc00d2109e10001e0829ebb0000dc80b414920400180f89d40046,
  0x80020b01ca34804a0804d0f00b990803008e0900012035084000c0800c072de644801c050b2c0014080062b00bbe480180804f3f002d5c801261ec4000a2080280d000914822ccdbe640134b9e244001e0c2200006608007575cd53c802a0829a0003a080560b0252248032097388000408002770b1c008038080011b02e4508040080597500c1b0800e08000e30b7d4c800a0d6620000e0800a6108f92c834808004ff021644813e0800d8700a7088036080e5a30039a480040baa140036036018001e1481f40080311f3c023e0a986001d60801d63003934806c198cc400ac1236540006088248004e08055e70093fc8098c269ec004606efa0002c0c8558001008004cd1aa888801206a83c003202ede0004203744400100802b27006c0c803cdba074002605b0d8002203434404440800f296406bc8140,
  0x631ba80014040d00002402b9580124081f3bb0011708024056148007e080020b0a284c8030092a6f900000c80da080048b080068500674900ac0854f6b0000c080800819edf000140808a0800053111d9c802e2e377001aa080065b017a8480980804b1f006fec80100802287004014801a080009d062ee880120815edd00036480b208245830002d0824808139bd0016a081ae06858c000e08001e711d538803cbe8f50000a08002ab0116048048080079f0c2a2480143f244c002209b2e0005408010930010f8803c5322c000060805f77005fac80d254b970009e08003130800821005d45000c080184300223c802808439670003e48014061f3401ae14ef9802ca143d6c001a1772600004657a38000e1c71ec002e2a05a000180800c2f005130809c3e3a18034270971c000c08004a307c73480a4080a7d100748c800c457edc003a086233f0001088162085809100006c8030,
  0x8014b7002e8c801e0800185080052700e8b1009c6d7aa800601515480006080023901da9c80083bfbac004c0800b89080c1c8072082e02b00012081d602bf94035e097f68009608282e50003fc805a0859ccf00007880120a8474003c080154902ad2c802008006f1034f1c808a07a128000608065530003dc800a08005c900af38804ab0d694002a080055d0141e0802208007f707d6c480680800713bb082c816204a9d80190197a7800a8080143b0037c8806c081f493000300805a0813dbf0023348002329678000a229674002c8b9dfc00120835e4b000088806608024cb002ce480d2040058000a08000d308003f1027805001421cee400900805aa900a484816e0801999001b1081c8459e80012c08f0e45000028807c0800d8500147080180800059080008904a4010098114d10005802a7e0008c056db8005201dcf40078080fc4300030c80300803623079aac80aa08023510032c0804c,
  0x80007f0800095067fe1002a08012371b051c801408010a510ab94802819ca1c003c4ab17c002c02c64400600800c770017848004080001f2965a4806808caaa5000034801808125b9000494802409eaec000a298da0002a080033b01d4fc8032098322100002880280801e4907f0088008080ada50096f8802208005290275f4801a080020b0bd310801008002650396f0801a0800b991077dc80966957d0003408004fd0141a880ce0709e400660810bf5000140823ea13db400360801a931ee5f880060800be900204c8164080056500431c856e0800139013308803c751a70004a52873400120806e9f0188d8801006b1a8005a1fd67c006002dd7400124da9c0004208338b900057c803808209a5000464804e148010006002c030000a0fbc1c0068036fa400164be460000808004b10b87b0814842d74000d408000c108001bb01ee99000606a24c0042080095919e74880ee,
  0x5a90401b617998000ca1ef00c015809195401f0083567d000114802c18bf440022081f213001740802408020b1000eb8801a08095e3000554801c410c7c003c080017500ecac803c080028d05e974804208d231d000048806808026350126b8801c2e3a1000020800b890063a4804208252b900014880ac02be300488085de00066afa5c4010e2451e800b408001610a36d0815008a66430000d081500800a214dcad08006080002508000a72a865500120834a6b0000e0804810e410001c0a5768002408ac30001808000c51a7d2080fc080023300d278801808025cd000858801e0295bc0018955eb40054492cfc00420faf20000611c58c00f80434bc004c3ee34402d210fe280084080041b00c4a08016230a54003608001f70800283011c59007a080172300535c80281de6ec006c080c92f0002f483029892780208374508003c,
  0x3a47000a42183c801600800449024b58804a0803e0500e8cc809a463bc0001808dd50001e4408d400564fc20800060808f150001c4804c08009f7395bd480480801d4100b334804206c090003e08007736e39e48016100e180062080013308005c901093d0004216ef4009263f8f8001c08008150025208074080346d000ea880109201a80026847c2400fc08000e30200e4823408083ff00381481a83374dc015e08008f50169a0814e13f404012c974d54002aa8940800e408002d7007a10807409c34f9000008803408069e5016f808014723c380004080041b00b970800e080a7e30003048010080089b081054800608011c5074ec8804e0800d853943bc804808000b53f00fc800e0862e370001c080d87fc6f000cc0ccae802161f6f3400f60801a03012760804c201f48009608005d500567c8020162224000c8861ec00c4080afc0068,
  0x80061f003b2480580801433195e04801a0818c7f000d5880420a0300900001480ac0801a2d05925c8066080349d00bd30805a08027b30a36bc803c068c6400d208004c10364e08096880c7400f6080220902ee78806c080002952e5d080560890a690001248082047ac00018080010f0a3dd08018080022d0086a080020809041000214808208ff6bf00001881080801a35004ae8831a3ae64402827de210005e2eb054000608002771b31f8800604c3ec00e60800d0f004d3080483709a00024118418001808098fb00ee8880420bf96c00460800b03006138809c0800065080048108af610050080f35b0002008012171d84006408002094eedcc803c0800af10017dc801a1ede6800f008037610132888028080023302cdd88084080008b080044f020851000808015910216e080280934f290000308036080b3c50004448020232694013c080006d080008328bedd029458724400e008008dd21d74481fc44c0ac006e2cfcb00070,
  0x53988003208002f927e7f4801e080035922ec58807808005bf09c848806401ff2000b4080bb1f005ce881620801367000ccc82060800a7bc754e8800c08010fd048eb080300817dfd0005f080ca0800097033aec8260081ee230000dc8166080076138c0d0816ec1bcb400303b5e5400147f80440006081088b002f60800445ea180038235a98009a08024af02640c805a0800eb9009e40802401a418001408000bf04ba70801e2fff840010409d94002601e188002804d568009cc9c8a000200802b31000be080dc080be8d00016880a21adcb400b008093190007c48010080582b0012e480320800265008380802e0802fe700d3a480f2058c4002be08033070015bc82b8978254010e08003371398b8801243982c001003b3ac0006080193300f7088026ada1e400280800905396834807206de1800122c4444008a0fd7d00002091a3670000148078,
  0x31464c0012080009d037bc0805c02faf80046b4f7bc013a08018c700c1d880180801f670066c880069083a401e402058c0230080c25300030480821e43e000b0080026901e5c080fa64886402900808fb900238c801223cde8005e019734001475931c00ee080017f010248803e10a3cc000602b540000608002ab488aec800a08002ef0ca0e0801a06a6e400340801e1700a9a48042080001308000ad3fae0100f00800427015c60803608000ef011ed4818e080cb71001b0880047b7d100006d9632c0062080052f8f2cc0802402a0b8004002f3580014080079d00397080160806e7b001be4800e258f98023a08058d3005ecc838e08001a5042b8881201610b8003208039bb005c548012080075502fd5080f0019cd0003a037074001a080243d01154880105919d800080eaec80036080032954b27c801005dfcc002a53a2280030,
  0xc703c000a08002ef00aa888024231fc0007a08000e9507b8480121708a80022083128f0005f48020332bf4001c08003d10555fc809204d138004012f79800660800a9302f7cc810240b9180020080107b043478803c053440024a0db984009e08b83330000b0800a08009c703189c80fc080015b011ae4802c08053fb01bee4801e082b1e30001308004080eb39002b688020080044f0bdf8880820803ffd004d94802a07c350008416c6f8000e3206fc007e080585d00161080ae0808dad00bb8485203e952c000203db70002e0868edf0000e480540802353004e548048211f8c00180809ff50028bc80c2085803f000188801e027eec000c1192b4000405031c007201b9d8013408000250a7a8080f4080326f002748803c081eebd000a20811408004c128d59880bc0800f6b022b80801e8d410c001850470c0024081516d00041c802e0802159028c508006,
  0x801b9101ca9c800a08000df158640802a08000530ea11480fe50bd9001c008000e30256b08170497f500028080001708000610dd7c10048798cf0015c07b408002c0dc7e0006c09230800f68807a401780801e4d0bc2bc8180080d265001b0c8146081242d0000e080229c4fbc001410d8cc0010080bcd500024c803872e264005a26fcf0002208000ad4e81cc801e080015b02163080120807f330001ec80302efaf4001408005270cdb2c801e080040713b93883ac08000651f8ab0c23408058c1000fa8808008487ed0000f8803c0b251000520800b93001fd48026080af13000220800a0802f2901b0fc80da0b5388001e080976f0001cc802a2db18800a80a08e800720800d4f05ef84802208026ef0ec970802408009e30e0298806033448800a408001b1008b00806008332fb000140801c0801337000d388014080363b0009e0801e185a14005208003350807008036080162500f27c847c,
  0x5fe894004608001af08006a100de3100bc081c361000458809c0800445506b00801008016bd0e0a60805408005f310432880800aab780136241cd400120325c800140800b6f010b808046100002f75e5a4804408010fd01c01c801802656c0006080018d009730802e080427d000f0c822e0264d8013e080027702817c800208098cf00fd78804606e28c001214bab80030343698002c0800abd35df5081180801e01020a60801a08106730049c480780c4fb400880800fa74f425c803608000650246c08020c61880006c0804273002e28805a0826c0b0000f480ba082e64f00008084c8080008901ea308016080090519ca94802010000431dbc9c80760800b297031b88012080848b012f6c805c08077c50011448016bd7350000291582c007233f3e80066083955f00017c80d60809de7000cf0809008013ed06993080188d32a000060800b1b0428348020082c78f00006480b208008e170cd708042080285100177c802c,
  0x954d802e80822b130002b8804a080038f0c832c801e03a888000c0806d93000740802208002090c03e482fc083af9f0006348012080026bc5b66080349da62800f223285c005408b3e3700001c8046441de0003608005950089dc80386503b400240800ce500cc2c806a080051101add8805408083ed002f40809e080184301835c801c1382c4000e0800a7b17201080881040a000fe080094d07121c804603c0a800aa15b9fc008ac1c750020408038e301859880600579e8012cb6a8b000d008008530351f0807807e780003c0802add04507880140801acf000fe080167f77b4005a080122b0084008044081ec07000158811808010b10018a8808c08013bb00d0d0815a08023b1022adc800202d3980016062b5c00061d2d4000ea09573c0008607354007809b7bc00640821a0900021c802acb71b0021c0801f7b085c688368956fa80006,
  0x16d2b000020802af10227cc8012080359b0154a8801802e5c8006612157c003a56f718003803d858000a0800161080018508ebe500020801813009a10800c08001e706fc8881ba08028df0009e480305ba2ec000202384000100800049080008b0baae100cc1069f80114d4f760001401e0c8004009a548006808122e7001e38802a0727f400de53448800d226584c00fa080028d08dfc0834a01a614010c0800125034884801e080080f043db880140a89500024aacc48000c08680e30000508004080055106397881f4081656500056080100800cf70128408018057870000e1431640042175d30004208246bf000514807c04beac00360801de1000eb8803808030b900095880fa52f73400960a6f0800e408001c13b487080120800089080008b04f86d00080802d7102333c80540815a91002c44800c080015b232c6c80ba33b5a80058d63ab80150,
  0x57f48003e040ea400f408038570020ac800208040df0215208030080094d21c440801ea8d18c0004085345f000144806c02ecd4000208019fd0b1ca0805a08003f5003bfc805a080d7b3000a188006081338100031c80244e455c004c04b12c021c052044005c71053c01720807a0f005bc88380019b28007e08ba2c0058080120d00e2d4802a0801a17000fd880080801d7b00314880be050e14002408274730006b4809c0807183000ccc80060cb520008408000b3038fe880aa08002770f9e6c800c080161b000ecc801e2e60700006c44cbc006601d548000612a7540064030774015608079d5000258834210df7c016e083658002008003d712eab880300802ecd011dc8801e08006cd08007bb002b85001808006ad45d61c800408029c300483c800e08041bf0025888024080694f001480800c05cd2800d213496c001e080327b00174880160800bc30ba8dc8006,
  0xa3ed8c001209b4f00006081dd5b00009c80a80800e9500cffc802a4c08000014080015100c088802e0800161209f04803c0801357007224804803c534001eade36801a00800ce5002d0881d80801e0b111d688392080d2e9002e94807608013eb0014e8801e05f3040050080004708000d329b515000a1438380012080010d08001990f69b50030085213500006c804a0920f5b000010802e2dc99c000e4ce748001c01d88000300800ef9006a20824608003f50b52fc804401fd0c0048168f8c000a56cb38000208001cf007c6480c6084b7f9000118800a030ffc009e15a288001ea0a72c001008001cd080026900d3750038080062b18df1c80160801afb001ad080060800455009b1c806007257c003808005ad4b869c80cc26d08c038e4ff6e002c0029f2001cc083515500055880a20800b7b00be8c805a0803761051090802008000b3080032b01bb91000a080116328425c801208032750646688048,
  0x80008b080015161c081001204965c00ce1873400064080bd6100a3f88054092bca7000030801408015cd01b8a8804c0811827000750814a0836bb1000684859a08025ab054138800608072d7000aa4805c0c775400040807fed00039c805a027fa8006c03477000600801087004ad0809608039ef01ae4480aa0a6570003c078f08001e01cabc00180d699c002802ee0c002a08011f511eb488038080071f004ad8801e07473400300800fa702dae480184e59fc001215c6380054080768b0008e0802e09a68c006208001670107808006080246700092c80128c99f0002a44aeb40162080c0d900035882647b04d001e007ad5001e008001010aa7d08070a58b50008c01fd78003a022d94000c08105f5000c2480660802335012d20808c1d4b0800c408000650800665040b01000205f3e4002408006fb08e31c80360d56c80016a459440024,
  0x80009d08000df03a4a900040804e5f00d0b0805a0803af30013d4808a08094b5011538803e0804c67002234800a081439f001038804a08003e5005a34802a023870003c0801145244708802a08007bbb98d7482c20341a00104752908002a1f24e400040820377000534800e080076d002aa0801608000a708000c15a1fa5000801b0a400224da420008c60771800e8080031319d47880300803d1f0082f885f0084fc1f0000b8802408025bd03dfd0801e0803413004d24800c080e4a9003a84807295408800040810e1d000630802401f9f8004208016d908550c80a20f31e0008cc72a48006c08006850036b080045f044800380800557071f9881240806187019470803c080017b08005cf00cd39002a05a42c0018080007104019480740c77a67000004803c080006b09efec801205db50009c080394d001bb8800c0811cf900046080128200cc000a080017f0390d8801a08022400640802ce300078c80561f63000040,
  0x170db4000802dd0c001608000530b2aa08042081be7b0008c4800e15b240005a0801d7d00c93487740800d0100240480783657f4001805b154002e039378000204fa6c0048039a64001c08089810037a4807831b63c006608006df0e8aa0800e0801b471092dc806408001f301c11c802a05110800a20823e8b000bc4802417859c004a01ec2800100c9078002001f298003a08017770f62f48014080014b0156348024274a44000a0235b0006008014d506d0b0806e3aae6c006408006ad00bc34813808095b90024e4840e16bc0000020878140016080001f0c4f50c014055fa8000a080045d17a7d4800e08004eb00af18804608cb46d00002483620803fdd00daf8803c09d3fed000010801e17086c00282597dc001e08013c3001b48803c3e7690017630008c00046fe61c00060800d13003e1080380802d4900fd008024,
  0x6f673800f802d998007e080501d00ab5c80ea08007bb036ab8802e1f8a14003208c8617000058808221153c0038080049307b14c80643dcdf4000e01cf30001c080166f002928803808068390018088042051fd40022056e2000540801bc508e158805c0800035080025f0a978100760800b3f065d0c80500bcf740028080227500983480300cb82c00e60800d1f006928809003d358012c6b020000540859d4d0000e8800a049434007a046870002a08003cb008fa480521a42e802cc07f1c0010c1b472800982fcee8001c08010e71ce840801e039b0400b6080095f017db881ea0800859123edc801e08019fd0443b8805004f8f8001c04b990002a3639cc00861309d0000a08081a700138c804a080139f00299880280800b2d18163880320800aed0e288c8054080021d2936ec803c0800df301b3ec806408018eb0226bc80141c3a6c0064,
  0x8000b33ab510812609dc8c004a0c89f0008208002235b09ec807208002a503a788801a080404504addc801044ab34004a08006f100c280812c2e78d801bc0803e05026b908300071cf0023403bde800105e5b2800780817681001428806c08360e3000060800e367124001c05454c000e0803c43000a90800a08017091c43ac809608087a10003308006082306500021c8030213fb4001e0a5df8000608000ad0222848036080e7fb001c50800c157188000c5d6ea0001a11f53c002208003d700f048801a084292b0000c480280ab06c007808011a701da8480320227b00064041b98000c080085f09f8d080504a411000e808004631e114081280a63d002440802f83066c18811a08046d3047e14811a08008230e2f80804e080076103c1a4805a08003d103093080445779a8006605f3d400180802a65000f34805817df6c0030542f04023a,
  0x80017518d8f08008029740002e0803a03003954805a0805dfd00d71080180800101088200805a035064001417a0740040081dcd5000e9481e208016eb005620809c3668480022110dfc0060080b2d3008f3480d20800683002d00802a08010bb0043d4806608134bf0007e0801a08080ad00067c801ca8e1e4003e0800185176fd880b208d5c400500808a770008bc8046080426104d08880500813019000298800608025b10d3d8c8006083884f000190805467c80800a0080199300b6e880066503c4001e043080001e080d02100021c806c08003b9037734804ab7575800b4dbce30031c92f508014cb924e001fe08016bd00661c807608169330004f881c4041c300018087135f0001008012080035b07c5dc8076087bc130000f08030080085d0a01d0806008001a308003df01b3310014080653f002e488028080023b1de488801e085ad8b0001ec8008080133701c1b4800a1d7a08000c0433e000d8,
  0x8003df027eb880420269dc00c0a2d71c00300c714c00020800b1b001db080343cab780020084266d0001788040080037787058880200804fcf0005c8805e08224a5000eac80060813af50001e08036080004908f51480781ce4d40008235444003a0800dc91aacc0805407f158001a13883c00a20800e9b4daca085025b3ddc00c809b344004643290000ba25f56c01e2080c5470006e880060805149007294805a08013810121b8801005bed800eab5524c00b004439c004e163d1800160bffac002c08019810118fc803c0801997002fd480160800905002fd0800c080064d3123488020678088009a09960c0056080010f080013d012879001008001c901cae8802a020d84001a0803e11029710811a08004b13e446481240471b403f89d8f4c023408005d10046fc8010081e6610009fc8002080d631001388801ec995b4003608764b30001308010,
  0x8e74d300001080a8d503a000241050e800a20800af3b81b04800c4436fc009c089b41300002c8034232f4401ee080560f0004008024191e280028ca69f8000207055c003c0875ffb0000bc804608003d1006060802608000590b0554803c1446140046280b90002c0800053049588813e080552700b35481e00d321c019608001190e679081400253d001fe23a82c004c0801f3902915480420800be1082fc880480f1368000c081f5af0000908008046d000046081c97f000bc480302800003da41848012447390000c08008c3005f2880500802a5f000de8803c08029a7002bc0808208001f701e21c80aa0fd2c8055807dba8007e0e105c00881644b4007208000a7203b0880440800f0d220fc0801e080090557e564809608000fb184238803a3a67f4003c091eb1d00003c80480fc504001ecb7f600030cd1040005c0a361b50000088028,
  0x9a63dc000a08018d703eb3880080808e7f0004d88096080022d068f74803c0851d3900017c819208b0863000070805a08072cb014f9c802e080118312dda0800635c304007453398c00d204c1f800400801091165f188074a397600034040ae8000608010b112dbfc8020029a7c000a0800257035b3880180800e8f009018802608e6cc000c11eef4000a08007b50db6308024080238f00520880e4080c72d0059a0858e0861b4035a0800883250a10805655f4a400060c72b8000a3e23bc0008080051570388c803408021130012fc80080f2fd4002a080247f019ca880780800e3573e998805208002a54cd124802608000c502bd6880523505bc003e576158003c0411b0000a088a7df000024802402a0e400027860b00030025d50002246a9f4001a08342550001b880120925e1500003480069c8248009470806000500589000048,
  0x80084121f41c8018080019101594c806caeec84004637194000d863c570014008001cf00a79080063e0e0c000a08010bb085d10804e03822c004e0801871029ce8807827508800840801d210009c081ac5c99780444030ee0011a080004908000bf0df6b5005e08006df01d4f0802c082688002808058b500058880060800f7f00e154800e6756a0003c0800d0f015b38804c08087cb003690801a0e3144002e080001d08001c12139010054080102501d928800608032f300e8bc80660813f61002280804ecf303c0014080011900e95c80660822ddb0005b0800a06b1b40048080166f04e60c80b01d2f04001c0a2aa4001808003a101ddfc80500809ded00286c8052094ec0007e157584006c0800a8101b5c48066080153d0088e0802c02cf18051a0800cc704d814804808073c9000324808018284c00520802923001020804808052eb01c650808603832c003c08006a3015e2c8018,
  0x5876c8002e080b48b00a17c80260800c6d008cb0800c080010708bee8801c3d2f60003c78fbe8014a080501b0065c4802abbff80001408005c9009d5880340800133019590801a08345c0028052d04003e78c710004608017ff0651e480800800f9500790c80360800af3a260b8823a080291100059c82040233e4017e03e5800026182fec005435599c0046080087100600080200fa94000427532bc00b8025dac0024ce26740062080013300cc40800a06ec4c003808014bd001034800a06afc800f0080830b00b328803c53c130010808179e100024080c2081ad5900032c80d808c164300002c800401effc00020800623016e808022080b2c002a01a3880044080f02f0001a0813c08ad927000018804202ef2c022a432950004c021c780194377a7000300ac610001608084ef00027c802c080ae4f00ba74800c,
  0x8009c7007ee08036a1a7f4000608005154d98d8805a08017410135ec800a08001610122a0808603599c00360801db7002528807208045f7000b4480a60800653012258801a08006c53a81ac805a07f5b00108080041b02140084aa08000e5080042d00fc7d03de0800b8d0021b080529b2fa400060800c612fdb40800e0805f47003b84805e080217300295880020852aff0000dc808e0780a800420b86d40006080011903e2c8800e103a6c000c02a65c0016080440900ba48807809ef043000018802602a10c00640803e1100ba54804e078858000c10a22000146580d80066a7896c0078db29fc0076080002508005650ab631004a0860c55000094808208035bd0069a8800ecf671c00460800517015e70809c0f06d80326154b2c00ac0814c8d0000fc80e4049e6c000c0803f6701fcbc802402b8fc0072075a98006e080276b00449c811801e48c007a080a580168,
  0x75e3880012080006b04494c805008004cf010b04804208002f90123b082082f3040020608004e1008554826808166190000fc822808a54f700003c81020803fdd000cf0803e01d18c0018081836d001cc480180825e23000374803c081089d00197c802a08013ff330f68800c0802ee7000ef0800c0806ff10126e8806a0800a3902063480841994f4002a08007790519a88012080246700135c8014080d5310015ac8052bf0c2800a8080074f049ed881c83ad4a805107f00c8021cb33fa000264fa03c00105d6e7c007208006830d2bd08012080010f01278c803e08001e701c5d0801c59ef98002030eac800489b99a800420800313912cc4801e1c6858001e100003b19f67c80287e660c000e080005902f780801808008ef8ab3b0802a08c05390000148016119d90002608000bf02de74802a0803367007690800c39b948003008056ad00404880307be1e800161b8b740026,
  0x5bfb401b4080012503c84c828a089498002222af1c001a269fe000420abe9c00360817ff90004f080700800347d9daf080fe08005b32eef748040080036d01cefc801e0800eb1210df8800211d6a4004608000e30106f880080755d80066080037101eab48118080064100b0f480180800f5b0ce604802c0267ac004c0800a1f84315c8026080047f0613d080480243800018080026b0100d083a81be60001da03dda402da045d6800e0080069d00498880067c9c1c001006b934000608002810800493011ee1000208030fb0089b480120800f1700a6b880340556500014089a8dd000098802862bfc8000c295380001e0861fff000084806008063b300b784800c080d74d00063c803c02d06c008c088360f00002c801e08029d7019420803c54fc8800160205a4001e029dc0003c08e7ca1000048805a0800503006eac80240807db700021c802621e0000034,
  0x81bd4500045080560804c2d01c39c839c092e9400a81461bc01180bf3c4002c044c9c005e0804ded016f988048180000776ccf88066080ddcb000e9481320c436800ba08461ad00006c804a08016931d25b0802a082e83b0000dc81060bce50010a167144000408007bb02d60c8038c4d674003c0451e4009003e35400061e950000240805cd10005a880f40801d71011a9083da0800955054df4804e0804f2d024580801c084a3ff000168800e0eaadc0004083610d0000fc80b6066788007c0800067201240806269d454004c1f68e4005008003979e9384802819de14004a83c860007e5c209400669d2f88000a081d40100030c801808001370e7bdc80360800c5b0062b880140a7cc0005408025cf0070888064c58e30000627b27400f2080044900f0a0802808009070022b0801254c6fc0072055158005a080efe1004a948320,
  0x8002590104f0807635a9fc00480c66240026084ecbb0000388006026984000a080a14100b6b88060062a4800c663cabc0108089fea5000054801a0ab398000c08002dd0fc3a0800410ff98003c080009d043b608056022b8c000c35809c02e21c8928000407b8d0006808139670006808016080016700d14c8018080035509884480c8225c6400600801a89003124804e080303b0004b880340802519037d70806e04e304009a0843e470000c080ea55d6dc03bc082c9ad00013c815c4a73f4001608005db11f9d0801208000114ea17c800608037f702c5208018081f607000570806208002d701eadc803608007bb016c00800a2ebb94002639eb60001c022c6800c8080efb3000b18800408065b9000e70807e080285d033c84800c0804efb0003548002084d83100003880b808383f50001c8807e080d27f00333c8050080010700eb248006080010f08001c1038ea100c00802d1d01af608028,
  0x8004fd0e531c8004080382100132c80120f7830002402d6d800023ef9a4000c084f64300007c805a3be508006408057a900075080120800b93267e4c802608054000100800347061f2081dc23fca8010c080006508000fb3bbfb1019a082e94300005c849208002e7006f5880360807ced001c9c80160970200006080c2a7000294808408004931196f480020800d1f038758800608cc725000064807008000bf0c5b4480300800119080013d01aa55001e080002b080010d0648c100327c8ea40022197c5800183dfb4800742ee800003c299638002e080007f03744c804408003f50062a4801005eaf4009c371d24008c084d1d100006481f8114f4400885ea0c400f038393401340801cb50375d4808808002d703981c801208008e967d4188056041b240046038e800098029b3000dc080009d0800a21017ef9003e08001fd322fac801608000e530ced08056d71d9c003a0800097080042d03cc9102f0,
  0x8000610800335082755014e8b2fc000145dc8c800760800c071652c4803c08003fd021ad48050080f2bd00035c800409786c0024080319100272480260801f0f007a78801808022750063e8803c1b443000160801915003d5c801431777c00540800b57839a34805a08000d308000f10c0ce100d82006b0021a0428640008b5f694000a037fc8000208029a706ec8c803408004c70c72b4804408a5d97000044807608021fb014e38805408012b517715080960503dc001208079af005f40801a08014cb1122ec80480805b97000334803a1c1508007ebfc7fc02e8057fb402ca08537bf00004880200806187000c3880061166ec004e3ca34000161e335400363ebd28001a4653ac00281e8afc01d00802a8b011234817808010f100c864806210d3f0002a0994e4b000014804e020d20001808e3ee1000010801258986400820800359039af8802008003d70110c880c6,
  0x800ce5049fa0801c0802c81014118802608008690a0574801608004cd227c70800e5c93540006478088009a1800fc001ed10508003208023ad007d2c80580766a4000c0802965033f248042027c1800d20a00140224080102b033ee482e00a911c005408000c7013194805c06cdcc00360800779005cb080220820ed9000c3c8060080038f0824dc806e2979b0002208002f93ca07480384ce52c000454800400ba081af030017a0805603073c00160801a030016c8803208ea05900004c8030080118116ba8480fc0801ce100253c812a08082150058988066080092312f98480620800c9d0657e88174045980012c12cf68004e080098900535c80580800dd300152480727c2b280024080011503e1f0805a08000e301e86480c008045f5000834808a082f9e90001388032c70234000a0800f6b0023d080360800dbd0029ac8074080010d080064700f27500840800ae5056b1c81060800653080a788416,
  0x804d9b03e9a0804e08000df080044903e575001e080018511f65880440800c4159998080040806a8d00022880da0c392c0016080ac37000af8809611eb8400360809eb3000c00803e0801b9d1653dc8054080d2470002b4801e0800ed1002360802404634800180800dd5010d68804e078bd401201795e4001219082801d801dcb8012e6deff402ee4954400010b870a000363833f4002608018df0075f8803a0835e750005f480060807dfb00067881c2080032b0692048014080094d1f5ae4801008010391d51dc800e0fb2000054039298004c0ea8400030375ea00030080007f092400800c16192800081921480034080006b06375080bc0801b550819e8801603b06402420801a110acf58818001cf580414081e0890001a0801e32311c003688fc88004808434b900054880540800edb003440800402b00800aa089704b00007c804608061ff000288817c,
  0x250a1c00f208004b1027cc8802801eb58001e080024100dc2c80260ed3a0000a085474300012c815e081273300019080de0364f400106af1dc006e0800595004ce8800615b294003a08003b99b410881b002446801440808f3f000330843a5c4d4c001c37f7f4007a0802e330039d0800408000bf01ab6880440849c2b0001c0803c080015d010408801015c648008c0806011022570808804a70000a80802a8b0014d080380280400018054890000605b9940054080121d091f6c80420ca4d8001e080205f07454c80dec66e2000e402dd58000a4aef2c004208027d101638080181f4310005408020b10022088014082af5b00008080b4080010d2818488046340284003e177fd000826113940176056b60022208039bb00b80c82740800509002cf48156080010d080037104081900060804d8303d4dc8012080016727a69880480800fa30b2ae88054,
  0x80115f01e4a8817816a62800b00699b8000408004a36297c080665be03c00147c73ec0012590ed8000c08003ad04cf90801e0db22c0504648394004608bd400024080015b0532c8803e76a2940076080004941c850805c1600d8002e08002d7017c94800e080079f0ac6a0806008007cd0023e080100451800036080062309e184802a080004f1818c0802a080164500303c804450ac44001e080001d080025955ec690048072e08000a08237830008048008080030502c61481da1f99c00432082598700016c800aa06878000e0210a4003a022e4800480801ab10025688012041424005cb8a80c0028084c16b00008480c0080037714f274804e080031300612080300800133ca2600804e080fda900039c8060080e1610001bc80120fc78000c0452d0000440800089483e18800a34c58400244a169c00020805dfd01b968807c137e200042,
  0x79e2fc001c0804307000b1c801204fa10002a0818dcf00009c804e09cea000021669c4004c08322730001d4803806b59c003c1e128c0046b03df0000e7ebe0c004814747c01600817dfd00009c80920800259010000802808004cf0243f08038077d4000220818049001bb480860498d0002a08014590933ac804c0811435004164812009567c00020319c0005208001b718a6ec80740802263028684811408005f30254ec811e080002f08001d3195691022a080155f0010dc804092649c02a0080063d57d26c800803bd2c00402bf02c006e08013ff02d850801008013810030f0806e20d1fc0006083a7170000e8809616f1cc00400800e9b01dacc80920742580030080c11900231880120802b4f005744803a04a58000060b38ec000e0802a01005698808e043404001e080364d013b00808c080221b14d1d8803a01fa64000c3c87b401e2,
  0x801faf0010a48084080902500117c800808007790098e4800a0b6ee0002a08026b3000ad4801402a37c0006b4c51800700800101080013d0d1da9005a02a1d4005a02c01000080fac0000064b2c8400dc15594c009e0801f99000d00806650a07c018a54a6e001a03401e000760bf21400140a52ec0006080064d09b5c0803c0800e6b014378804008000250f8ec880486602e8001a08023090405c4801e080690b00912880580586680092080891b0018148334084425700027c81bc080115f016fec80cc0941b5f00000c801208009ebcf037880262324140034080156b00db248014b6cbdc007815d9340040080158f06fe94800e080036d004670801e0b7b2b90000048010080027708d9248054080017b31575c802a084d1a3000078807a04c6b4039020b1a4005e0801ac9097038801a0a21e4025e08000c70274e883be024f3c002a08007cd00dea8800e,
  0x80031d53a63c802a0ab97800140b21b0021a01fddc005008030710830d4806409f38400240827f4009e35da10027c080312d000608802a0801e25004e5c8052135a200006080221b0543248054080038b06060c802a08002bd0d24f8805a81968400260c240801ea06843c0012080062f0a15e0802a096b1c001e0807e790014d0803801f120015008000e3011b40c1300421e0003e08009055a08fc80160803229027558801208000fb00e93480320a7170007ca9d118005408006f70113d08090afdc1004d60800fbb00d444800a080015d03e670800809cce0003402bbd80020081c03d00155880342012d00050080035f00dc30800a1dab0400304af52c001408000bf1fbd348010081b9e300042c80b60813f800ae425d4400460580e0001e9d1d240012082261f00048080aa97e3f4021c080a5f70001b48274,
  0x80015108004fd027ac9001408002e304dc80807e204cbc009abd4e90016832ce8004f809ed90010841688000aa080877f002c6c800a01e648009c06f360002a0802b2700a73480024667680006080c88d000ba4803036e98c001008091ed0020348026aa3cb000ba0800137021874805a0d31680004081b54d000a80802671ae6c006c08003cb01a47480160800257080038b014eb1001e08008290024cc8054080341b00dbb481be0d2f5000fc08057d30006c88096081f5d9000574859408007e102993c80340801471010df4806c08000c51a51948134655d6c00c0080064d00e9d48028080061100477c803c49140c00200801d990027dc8016080c385000798800e0934b4300002c801008114c500063c801e08089ef00bc108038028dc0001608088c001e431da800060800ae75bd64c80180802027006f3c801e6baa20006608034570007ec8012042390003c08008dd3a6b488006,
  0x8001910b39008018019f10000a080198100c66c80ec04b91c001808005ab004e8c805208025e10a72b0801408000a7137888801203db8c0048080031308003f1013e5d003403830401b8298a3c079227b0c800fc084cafb000040805824d6500018080fee9000ba08006035fac00180ed78c0014080bb090004fc801c5d93cc001e08005112a0b8880387c21d80040309c78003869122800040804ec10013e0800c08002d7005658803608020330306b48002060a18001672981c001e08002f921b670800c12628800929307240036aff7d8001e0807507002e9c801e080281f012530801002d2d00062039a04005e01bc300024152ce800860a377400341a22cc005a080003b0c7200808cac173800460e9d8400120d864800120801241051edc811608014e732daa880040801b4104e360804e1adb64004e,
  0x3198c032a41b6b000bc08060cd00b888806608000a308000d3028145006c167c5402260801511250e188248080268100a0d8803c0800061042020800a0827c2b0005c4801208007c9009f78801e028854002408000b3017694800602a2b8002408001b10800373008f71008008174d300043080460800503100aac8020a23ba4004608090af000528800e537e5c0018080445300386c802a088a33d0000c880040800fa30223b0802c5cd2d8006008015c100e61880120392e40094080096bc7c3ec805019f3ac00b80fcda40162082757d00076881b0080aef5000348802608119ed004a5c803c047e4c001e7ef9f800780a4bc2700000880d204429c0112447d8002f46d9b18000ca2af80000e14e16c00280800101015984801a08001fd0459208022097e14700000c806c08c985f00005480982e2d4c002808869ab00002480d2a7da2000261b5374000c0814bd30020a4801e,
  0x8000970c7af480300815e990013ec817a357eb80282080834d000bf48032512390005a080009702795c807202a09800180803db50023f880a608335b700078c80360802e9d000b108078080142101a1c0806665232c001e080116304cc98803061f7b8005c172be0003c05e1c8014285f83c02d608019fd05aee8800e0805c4d008ddc801208015bb056158800c080074500b5a08042080045d04f4e480060802c230008b080ae2a6374007e0851c8018008050a10012c880420801147000d7c807805568402220801d09006400800cc9b7b8001c0802ccf000ff0804e080353b0079748006080048b033bb880d2081693f0015e480a406f59c002a0fe5d800284d6b380014079f9000160afc7400060f6918001e03e4b400967ceab0000c080059500ade8802a02f304006c4261d4002c0815d1300012480f4080150b068f7c80d408007610048948070,
  0x3a9ff8003e5e580c003435cf94000e080068515cf888036044f24007e080a1ed000ac08070080025f025da081b80203f0028e4d611c00760c2bf800a80800827021318806c0807b1d00054080380800d85173e70807c94864800c8c5fed801369469bc0002ac2da8000a03c0b40072128be0002c183368005a08067ab00dc0c800c093274001e0800295037000802808000b5288390802a08024a10127bc80420803d21000d08807e1b3bdc000808085e100bb24808408030e500b1048270088845700001c808443ceac01b0080177707fa9c82ee08000650282a0c01e0801acf00a57c80285db16c004809e0dc004208001bb14dc00801206b46c00140a069400160800cf705e2188066081363f0000cc800808001390253b480220840b3d000558805408005a7087e408006d19a6c004208716630000f08030080b91b005c10802008003fd034c108052,
  0x8029f309624c802a1404d80008533ae8004298635c0064049a94009c080059900cd14806e79c6880054080483103c65081d4080094300f728840e080074f015f2c806c8619ac00040818de700075c81c808000952e4994803c08016e1010c2c800cb3dbac006e0808cdd00fb9080520800b6500383480089102bc018408002ab090474802408208c70002048006080024b4f4520808c03a1380034080191b0037e0800c08c70f7000048803208035dd000afc80100802543090bdc801208002830edf60800229a284000408011ab00531c80c21ffd90001e08066b500e02c80b453ecdc00fc08001330cc04c81b00803a4b000664833a0800581251b20825408080ab0103e880900ffd28006a08010bb175c2c805a080366b001e9080240809e3b002c8880cc025b30008c39af4800040800a99099e70800208013bb02e43c800a080078d01ef78800e07fa5c00580803ed700057c80d20803d1b0036a88030,
  0xa75d9c027c9a0994008408001eb0500b4801cc47cac001e0800cb3008a6080240801021081d9880904e625800540897033000030816a08084af000754816850b604005a08008f9003f6880900827ae10000988016533acc00140bed840022080004380400080540804c73000a08802a080425b000bf4801403c514007c483e9400600277a4001e08420cb00016880da0bd0475000004802e62daf8003cd77a2000380800f07002210801c08008290051a8801808022730015a88080080080f00be2881a20cdc14013208070ed0008a0825808002f53918f0835a0b02ec001e063b4000120800fd30142bc800e0803fcd010700804e07502c005a080475100059080161a8494008a082608700009080740810213001448809a0800e4b001a4c80020810f1b00013080300801367008990803c2cf51800125e0984000a0af8c0006e479e240072023a800022,
  0x80095513ac108144080003d0f5c28803c08005fb00a11080201040f0003c0800c732bbcb88028198d68005c03dff000d80a0a200180080db11001be080b208007b517210481020804bf102449880a408001fd080024101e83100420801105095284804c03e04c000806f85c005a054e50000c082d2e70000f880dc080b14d000180803008005d5008be080b601aa8c009615a98801cc085a61f000030806e1c0414001c0bfdb4001e0801543053fa08056080097725de3c8004a05dbc000808012311e896c825209a32800e2080180700201c80ae07dc8800ec08000c708003a104cf4101260f7d8401721cd7300026100001157765480fc081fac50000f48012082c009000bf8803401d940003c87d5a80018073ff80078032aa8000601bb1c0054029274006608003c7020d7880c617f3c4012208008cb002f78802e080297502828480860cdb1000ae,
  0x8077c50147b48002636188001e096dfad00001c806c080a76b000f44804c139b84003c080008b080017b200d55000c551acc00320804bad002b48805a01a414009a080048100c1808086059854003c02f26400b8022e6c004208007c302e788800e11798c007e0cdb5000f40f60a800ba0800f170a50248308036f5c00420806073000a008012097b64000a0d23a8001a0abf94035a070460010201c3cc007808041ef0019b48004080396b002cdc802408004c1004ca4801e08008ad0e1960800212b5e4006409b40c001a0735e000160800a7f15930c801ed0f278005c130b4000d0081474f0001e0801828d370001e0ab2cd700000c802405c724005c0720dc005a364780002a0f9e44003a09a5180056080033502d3bc80d625ef60021c08011d102b7e880080800dd500a4d8814a080018dd82444809a,
  0x80fe03000114801e22edc8005a0810747000d14803e080071f0157e8814e055554023002416401b615e3e0000c1b8d38000456fac000b408311e9000138815608d429900003c81b8084de8d00017c801c09a764000e0b5f22b0000088052089024700005480500800d8b023f44801808a8bb900004c802e0c17b800cc0801c4509018080a206d25400120802a5f01ef18814c0741800156080826f000494804c080510d0015848006083057d0002108018080cd970003008218506f30008a0821deb0007fc809c08006cd14b334803455f1f401340c3ef2b0000048004080011901c89c804e054c9000120f501c001ab41dc80060081359b0002f8802208045f70043a480da080082116820082080808d910001b0828808001670794a0800208008cb00209c80600d7e0400182fbb64001c080020b00765c800e07ddf800d603dc740104080183b0a47bc805e29e008010e,
  0xffa4800d008000e908001250145c900300b86980048b91a68016a8428cc01180801f6700156c814c25eae400a00801fb516d55c805408040210157a480ea0805a1f002ca080620800dd302d8fc80126aa3f801aea472c40006be5ed0000666e00400980309340012034a30003c02960800162201340032080749b0024c880880800a7b43c848802c5c2040006a08018e50046a48108080a4d100110483180803e2f0004a480500808bdb000674807e0829297000230801e2ebdb4006608039b3006908803408000b502b56080381a0450025c099df6900001881dc1543c0008e080059319ea14800c08003e5003a748080080521300068c802e08003010135f080200800943016490800c0acb7db00000880241ad230000a083444700006c800203b99800280520f80066081714d00033c80202ae5b4005a080d49300041880423456d4000c1c4aa4004c,
  0x8bdb4003c04c8140006085bca3000190800a02b41c002a08032d1001cf8805c080013905f210803a0803095000aa4801a0801231010aa880721be1f4004e080164f131f7880540d4c00001e08002bd08005d100997d009a080377f002f70802a0801a8907821c80080811b0d0002d4800a11d0d8001808721ab00004880f0042288001408001b1080030501a2a1000c08080ad00cfe880780802d1d0a748880120800bcb00dec4801064818c006e0800c5f00a2e88118066618010a080312d015ecc8384080214f002e34825208024050327e8802208002590800869007765004e0801f4b0fb0b8803208003296d7c0c800a7f5f30002a0c69b4000c0800b3f085a64805a080166f00207080ba0801e0b113c1c803c04392c0048138f240008080078b00391c802a062710010e3b3354009650e508001c080d0ab00249080123ab864000208002cf01eb6880641000013927c00c01e8db6340012127b60002c,
  0x2d9cc0066080001f144a208026037a54000a082cb130000c0803c0804e2b012678800808017c9001dd8803008129e500078880480871891000028801c0800d81011bb0801e0800bc300225c808c4637a40090057674006a080120d003ac8803604a9c4000c080033702f994803c07f46400cc0af9a400246d3b9c00260811a950012a0802808000f1300e10818e59bdfc015c096a24005e08088190135c083c2080cf6d0008448126080050301819080cc13dd3801663766440036617d600014619258009a0a6b3c001e0827e800680344f80012050a14000408044fb0044dc800605a0000002080b58d00013c802e080509f01bae0805c08029ab0010b8803a18291c00de0801eef072d08802c08057070088a080280894b7d000090806208197c00c0080036d009af4814e080490300549086d805b68000080800511a0bfb08060397cd0001e,
  0x8002f5b40f5480420ef400000e2d5024001e0a41e8003a0801fe70b322c801201a610000e036b9c00840801b55083974802e03ec10006c0db6d800480800b47004a88800e0800bfb0065ec8004067794007a08001513eebd080729e288c01da0ab20800aca64fa0004408017f3225de883600801d7d02657881ce081b8ed001384802e0805f9500c4e0801e08157d30003fc80b4080004708001c903c655006c0806fbf0020dc8048080097700828c8012085a7ff00003080560800f170d292c801c08001df06c8948038080ca3900929c8072080016f038cd881540800f43006b1080380802225000da080220412ec0002a8a43800240800259273850801e08003fb01e1cc805e0814699000138809c0a91a0008407ad48000208003cb037f9c804c2b51740030080036d90777c80480803023000fb4806e059c900184033cd80114080fa0d0006008428091a6a1000010801808010c9009c80800a,
  0x100002b080005916ef410012080039700c6ec800c083d2d700015480360810033004b0880ba089e441000064802808170ef00288c80cc6ec61c01d00a546c03ea0800125080038b04c979000a0801d0900585c802c0805d5b0034fc8072022f180016080051116b804800e0800f4f02ad908058083e6e1000180803008001fd021660801263222c00200800359080042d00733d00160801acf005bb0807e0802ecd002fac8090038f1c0044023a6401d4080c8db00011c804c08042850167dc800e0804d050002f0805208000a302ff94801249cb7800200e012800460800a8108fd54801e91d3400036085b0870000e48006081270100016880200802fed04e30880460800cb9018ffc80120802cb7010ba880260b242c00a6080003d0f09c080d2080077903bf94848809bb9c000464d69400728c14e002d8080003508001010d5611001c08025d9000be880d4080081515a810803a082dac10009e4806008000831978ec80080c23ec002a0801675010b28803a,
  0x29b3a40054043284001a080298300e348800a0fa494001208003b308f3a0808a0817aeb00111c80680807bef0017ec83b20802a6b0036d8810201a55c01aa0806ac10033c080247ff9680198532b48020a08002a108002ab02ed4d00200e1b74003405a6840008084339d0004ac802a17a4d8004e7de864001e08005773a4ff08058d2b22000021326a4001c0bcafc0014066b0c002208001c103877880140814495000110801e0ec4f4002414dc8c004e08108c7001f10801818730000063a0c940040080008906a3bc805c467e94023e08000e308007130161410360080011b021780805a61af7c01140819afb0003b4800e08011ab007748803a080002f13572c802c0be5259000004801851986c000c03721c0064080061f080067f0044ad000208002f5013c78801e19b0ec00160802c8101ddc0830c08006fb2278f8805604449400160661b00008,
  0x800071080017b08f6b50006080078d0a4c6880720815dbd00020c8042b24c6000122e739c001e08003a936fbc080340800f47081df880180207a80014080d44b000b008028086596b0001b083060808cdd00dd34804a173bf00034112de8004422b3a0001e080010d0106b4806c080752500d1ec80546cb3ec005801f794003e0806d730005a8809405a6f0003008003fdcfdb90803206e03c0018080c4cf00895480100800aab003804806e0805395009a60803c202fd80030546bf800b801a9e8026a08039a7019b5483025000002cd99dec210b29fa0006415d2a800180800151098118803c038850000cd0552800140800ab506b830801808000c716420080fc0812b6b00011880280800c619ba9d8803e6482a4000608071ad0053b0802202e8cc00261554a0003c148048001ec4b79c00300801f91002d448022089b605000048800c080166d02c370801e,
  0x80042d01ba448048050d9c011a04e6000068d7669000400802fb3000510800808000d31d23608072085138f0000d480241c4cec01ae08001f700e17880cc21588000725851bc007a08013df022f88801c080a5c500381080382b300000360803707007ffc80160807f8d00043880861bf62c01185de9ac01d6728680009a08187c016208149a7002b6881fa26fbf4004c25a8ec00087b37f400160d224000300800fa30083a0800c7eebc8002c0587b000360801e4f0017cc80120800493233020801803623000542b5bc8004c08003df035c7081400811ca700031080460806a7b002664806c0800ffb38a4448174109b6c0030080069d003a7480026ad5c000a60802d3b0051cc805c6a51640010080ba250008f4803e0800265043c608048080e93b001030800a03c024003c080363b0143dc852e046cc800200801a3f00471880ea,
  0xf9094007c3c55ec011608016e500ff5080e80815f35003000801e0812f170000cc805a13b390006e081e8b300103c80de0923f8010208033f10884848186125b280076080b46b0010a4804e080486b0028e080a20800a8500738c800808005cf016a9c810808b23d5000044800c080003b19f534820e1b6f48001208002410800305011dcd000c08a11ef00003c80c8080172301cebc8028080056501b2c482be7b47d000080804b0b02a260802a080252701c3ac801050079c00f60801d750060c080b00260200034080bd670012788114050430003e0816ab1000974801208004cd160eb080185a81800006237c040042085e56b0000708036191f9c0036052168025608002f519e2f48050036c04001e04e61000c6104a740310080266500537c8026080300d027538803a08011a5000f0c80140412cc001002e38c0012080150b002c28806e08015c10253c480b208000e508002391132f9005a,
  0x802dd3074980803c0800c9500bd688042080004f0b8274801075fdbc004a088a78d0001108046b3e6bc00b0b37b3c000408005bf025a3485b8080006b10521c802408251db0003cc802008013910346ac810e0894963000118800a3bde7c013e080040900b0e88014025d30011a080019908578c80180adcec003c0804aef001d6c8036110528009a30b16c000c08009eb00f62480966539d0000608d829b00003c804a0800a85002b10803c0251a80004024f30000e08002bd0073fc80a802bb4c003c02eedc00300805ca700d43c800c085dd3d0001f4811a080247d007ae0812c5ce0a8014208008e14d4d2c80aa080119b06349080300854d6100029080a206844c0268080158300bcac81a4116cdc008c0b68dc000a0403f8002a0800b5d01b2948096080842500508880206624c8001e9745f4007c29e3ec000234bd900046080024b006fcc8008,
  0x80e52400500802be700109c85d40803b8100309c807e08005290227b8802608108d900010c80480800dab01f874805a08039a1000b6880a008007f7047bf8800c0801a23113b50801208015b500c7ec808c1711dc00520380d0009c0806e15001cc88042080004f080011b197b750014290114005416c694001807d314001c080119b039d8c806e080017b49b100800a08089ff000fb4808c21c17c001808041bf0093d4801c080236b0881dc815c0807d1b0002948002080336b02d490808a080023b03ea1c807c08005153df10482d8080249b01dabc81fc080563900e13c827e0800685091400805a0bb4c250000048016080003d33a0e0800e080077956ffec806036b5640036080f781000fb880be08024cb0030cc804e08835550000c0800285778c002887ecdc0092ac6778005e08047fb02109c809c081bdc00500e895400365300a800780810e49001418801caee2e00002608ad40040081b5c50006e4800e,
  0x3fdbc00381d0774009a08019b105e39882b408007d399868080900897e0001c2d60d800da080020b01106c831e082293d00078880040800029080003d1079110060029250000608005994a760c802608013d907f8b8804c13098000501a9ae0000c08149cf000118804603bfc4000c08020ff02bf14805608193f10003b881f80801f7b0010d8801c134d90000c080403f007de8800c049da00026a2db4c000c0807baf0005fc802808001eb0089dc805407a3ac017482ad840080088170100002c80c41cc1c403f8648fd401cc08001d301287c80720800cfb001c6880361c51a40050751ea40064d030bc001829256c001a0806cc700649080062d3014001e080341b015898804602e1c4006e5584000010083f1c30001e08044080a74d000838800a082dba7000534809208226430003a08078080065b246950802e085565b00003c802c350dc400d0,
  0x81f42100061c81da0800175025b88807c2060a00014042ed8005a2ea014001c122c1c00020802a5f001898802e08001cf0b301c8042027f18001e080036d00e2bc804208004eb1c9ff8812601c9d400800deebc01982e066c00340bba34002008039dd04123c802ecfdfc800f008079570006188036216d8c013a0680180006080064908db5c802e080007f323ac082b2080019151140482f60a4c875000010802a19ab04002247c35800260804c7f0006ac801004cac400b4080021d0546e4800e08003d1008ca88030029ab80028080015b0e82d8805a08518a5000294802008050a1006e24819c01bd5c006208086d700a14880121424a4001e080010d01c868804008089270034c880da5cdb3c0042080f94f000250810e255afc002e01ccf800240800043093210806e08075bb01480c803c083cc1d0002bc8052048438002401f0b000d2,
  0x80023302f1e081de3cb97c00421657e0002008043cf01f22080161546140012080006d0728d080020808dcb00023c800a080246b049b4880144c94f0001c08026dd00fd98805a080064705e1dc803c080062b2a867c80120ad838001409abb7300002080280cac5000d40210e800480806d4f001688801c080082703552080360814b0f00051c8006ca6db80044916960008808014cb0ff63081620800b7b0020c4802008086390005148022068d78015c4893f0006c0806e3b00aa28804a022324024c0ae6a401d4080759700b9b481ea08171610002d0803c080f02f001ba8800e08019ab01a1d48058089f64003e0806f790002b080b808029650013e0809808005150102708012047d64004c0802d7101d5a48012276db0004e080a4c300d854802608006230029f88016080006b11e64480680800c07004ef4809401f314015c08013870129e4801408c4979000014801e08030fb007a08828e,
  0x3146c4002a08008bf00c240800208139c90004fc802e08008f902d5a08012086a8ef0000248038319f7c011808016ed03ad94800e0803ffd00040080042c047800060802cb7013b24807a088d1bd0000288028080006d080023b189229006601d64c000c024354022e1ec798054e080d70b007364805a055d4800040e4d500080080102101d9b08060a79b7000ac08009f77e9f78802c08007e101366080129ca81c00063cbb1000220802b69005a9c80140801933045544801c080698901665c80180800e7d003d8c81b20801e4f0030b880041381500008080329f003520801e027efc002a080a91300b1b0804eb4f884000a080006508000c74cad61001217e0a4002a08000970c4ab880a408045550006a08190080006d1104008008080550d005350801e08f2bf900001c803c0801e070244fc804c08008cb0d4064802a0b973000bc4c45a803de081801300068c80280800d131670348086177d4001b0,
  0x801073001998802608095750004f481c806364401ea08082610009a8800c080004f02ee00800c0805411031188802a59f81403e44c944c001e0800abd01cc50801404b3e800580803259073b488036938c34000208007d306b258807c0e60d0000c48bef80008082aea70001d8809c062d1000362b61ec001808003fd06733c813211e550006608048f7002fe4801c08005d5015954800e081315300319080240805761015e488006080e287000e2c801203f75800ac2e8000000608c7aad00003c80180813c43000144801ab7d63007320659e400f608f2ca7000040807c08006a1083088801208007e1051b94802a08002590264f08006080083f00c4748014084c41d000094802809a83c00663a72800018a99350000e0801813002944802270a5b00024034db800d208004bd119fdc80327cece000840800581174698803c862360000a16bc3c003c,
  0x8388390001b0845208040430022c48208080007f080013d0933b5009648ff30002c1e9ff8004e081c96d0010fc800c0800107037e44800a08043ed000b70804e080009524abfc8050261c1c000a01b48000740826b9d000c6880060d945c00182bd9bc000621e650005e080217d000a2c803c80151c00aabc58880004022a40005602a61c002419ff0c001c20b1dc0020505fe4009c08012b500c92c80706f75b400022c4fb8001e08803b90000a480b41a987c019608001370131288126080010f03840c81d0080c5ef001d3c83602ac854002e0889f1500006080560b89489000004803608029470038c8803408004bd7562a0803e08222bf00007c803a01e0f0000c1a08f8001e082a04000864bf2c0034035a540024080448f002874801a0459f8006c341950006053e810026240431c002c08034ff00c8248016,
  0x842c71000104807008005ad04080c808c080b39b000404842401c74c02640e4ef40018080035b0e5674803e088a18001808000ad0800259030cb9002e02709c0036082aa910001808024080152b10e618801808005fb0059588006080007108002692024ad003c0801fff0fe5748002c3958000940c6a98005a08024d90030fc802a080dac9000cf0801a530e0c001e078a60008408001c100fde88054048130004c54b3e80050080119b00a11880a0d1b84800622183e401744ed4b40246026a8000ba21b21c01ea05b398002a50436c003c080348b024cfc80020802303001958802e0800a753e571c802408000e3022644803608044800560876dfb000134803c0a7c5c00067099280018da148800880324d8003c0260700116080191b01067c801008051d300d28480420823a8f000960800c74ca18005a080004903cf0c80140810ca900038c826e,
  0x803d2d00eae8801808040310003f88010086d66f0000a8806e0800409212f5480040800d3d00678c80022d67c0000a7f4f04004808046810041c480ba08175e5000138807407e74000240800923014cf88096080004708001a307b035001208003470080a8805208485f90000b4801e08050a103487880aa08d39c7000014817a151b8000220b1e640006427e90001408b2d5d00006880060802a13012c5c80040800655005f34805aad1540003616fb54000601c7b800363cd86c002046e584000a0800ce53499988128487e980036175894018a080e453004b1880de08007790914c4818e8a7160028e07847c011a0800a631151f080280801e01006840803808008bd0ceef08082081d393001b6c804a43e698000a0758c4003608030bf0103f88104074cf0002a5dd414009406c90c005a11c40000320804c0100e3b4802e0504c0009c55d0e8006e,
  0x82827d000060803c081c66900055881b808003ad38f7588066080134f00617c8024080891100ab2c808208003b300cc60800208008f907ce7c8006089b3810000d0802202058c000c081bf730004d48056080002908003551dd4b902800801b310016f8823c34dbd001480800cc706450080260803bc30024dc803c080405d00748c80102eade40008080ebab003d24802e080632f018ed0807e080109d1829f48060080a5110006cc80de08008bd00eb98816a842c6c0120081a995001cb480d8ad77f400ac1c5b4c000c08030d109eab48044080392f001414801e1ce1c0001213a78c005e080035502c220806608023e30507cc80860800b51062078806ac57f84004e0473e80020081d9b3000da8809608071ef002f24822e0801a3f0062b080d87032e001726bb53c0014021554000a080028345ca8080243ac308001401ea300010080065b293f10800c086685d000048804e08021f5004524861a0800fef2e6f188048,
  0x21f8800600809bbd000e08800608f7a400180800dd509684480242cb39400e208066eb00eb50801e1838dc009802ca34026208001af27e7c081204c428000180855981000150801e80b47c001a080004f0800161589c61000a45ed540014083047f00058c8012080eec10005808016d29204006e895be8001e08cdac003a08019a30036a88020100001f547b58800c0800d01001d9080d0144150004801f440039e2551b40024080028d00b8f4804201d678008208003e5080067f0049d5006e0802c2f0006b8807608004ff08925c807a0318f8000c1534a0004808002b30800371007311003c04e75800280808f530002e8803808009d90f57f881a208018d1000ccc8056080927d0002788058ae07980032325d3c00340800a3dbbbe4c80aa0a53bf100000880ae08107e7000c2c81180802fd1003ce4810a080064902bec88028333a6800186286980024080048100eeb080a8,
  0xf547c001015f75c008c080045508004e100ad0d003c09806d3000014800405507402602412ac001e50af800684086cf37000028802808001af1932788018080db23004a28801e05783400360c98d0009614cf340002112e20004e0809e270019c480220800a6303a2c0800801d290004009d6b000420336e40012080050b03dcf880507dc6d8001e080067f003bfc80061b95600010080003d07170080780805347006f90801e07d1cc0096080902301051880320800ad9009bb480e8080051101f8fc8012301bf00036271d7c00260803dc10021688010080658d01ee2880420800151080039700e5bd01d4042b04004e08000950192308018080063d01b180800808d0825000070802a04f3fc0022a13898005c08008c302c920801c019cc800020969e61000014803c09a5740096080003b08000a71d9841018a0805b0f01007483a2080b23f0035b880ba080b66f00954c803e,
  0x800259184758802c080276b002aa080660819a93002474801c2f9c9400125a0258005a176c040054084f585000354800e21af40007ebe0a6c025c08126890002348180080050b0037d48012080042d0b443880140800e2f0026c08090080771b0089e081b402e158002008110c500017880100cfa680084031fb0000201dd8c000c29335400961000059171608801c0a533002d215a0e401480803a870144e480322a1b58000c01d720004e08a681100002c801c08000650ca134801826d024006208003a9702518801c01a5e00224080002f080009d8aa7490172080007f08004270a1ebd003808041cb00421480420805a95000a00807008022390250e0821809be6a5000010802a08007b507772c801e039ee0004002a060000e0837aed00005c8022121f800012080229d02fdb48086215e90001808070330018a0806a4607c4005a0203e80024080008302cb50800e,
  0x8010e701b8e48046b9c13000ae83bd9400063f36d8003608013070017c480180805d31002acc80064994a0001411ecd80028080452b04a0e880240800035080013d09666100b00801993000c80801608079f70002ac800c08217bb000cfc8006080016f05e650800808023dd008e608064080036d09d848800c0802e7f02cc408030086a6c9000060803c0f73f80096080195b071094800c08261b90001a4808403d5240078020a0c001a0a61c43000008806608029690144c4806c02b22c007c08000590509948020045c640058080fcb50000e4801e08001dfb0b29080120804bbf04158c825a054b68016e7774f4007c08003478036348012afe7e0000e0252ac002e0800b9308e788800c087161d00003080620806485008ee4810c080004908006850354550054080d43b000954801a495ab8001605823c00180820740102742ba801280816f9d0002d880d261438c004216e9400004,
  0x8094130003788050c8187804c6080033508210480360807e4100504080440916d8000608015b501e934801608007c3013b00800e1da0d400460803ee1000888805a01e1d40012080008b03cd80816e180c6c020008039230006f480300813e7700101c8010080674500342c8072cba3c0001a0800b650014e4804608019b101c3808044674ed80006083edd9000184800c080da090053fc80c008047990044ec802a01a80000300800e4b007720801c535188005a08006f723c1848030080120d2b6b9c82d20832bc300005080300a5070002e080013311bd6480060d7988002c175df000e208000710376a4819a0802c35008d688336080fd6f0006d4819886fd1c001c1196c40018080002907b1bc80020f5750001e0804bb3020e0c804c084ae8d00021c805c08038c900263c803a84df50010e08000e9d2f30c804e6750a80018d84338000cae68d00090080095f19ef90801a,
  0x8037ab0045b8805a08002f91e769c80069ec9c80004386ac0002608002870375dc8004084e61d0000548056080033706dc40806c0b2a080016091379d00003c803208177b3000e3880180a00d80004081041b0002a0801e086c95f00008480200803c0100042480586bfbec009001fcec006008005cb0b508c800e08000b50aed18808a0800af300a92480041b5fc40006058a7000a8080046903b4008032080038f66b614802e02b74000080801d9900121080708e539001c8080013708007b501194104fa082fb490000a481b609aacd3000020802e08029d500e6ac809808004270045c4803c08cc2cb000014800c080013d00e0fc802a8389f0005eb4cb4c0014080175d017234801608001eb018f608014080176301c4088016080017b09c33c80300800ec30057e4802a207558000cd80240009c08078bf015c4880c8080c6b9008c78800474169000680800cb54a89a0803c0902c800220864f0300018c8006,
  0x8001a5009708800e0806601001744801e129d6000600f0ce00018080134900ab108070c609f000500800fef2cb51080309afeb000600811525000310804808000c5036740804808003f10076f0800a07d48400380805ba302391480c0b23f54000a16a148005408005ab003bd0805008019970089508258080307900062086b223478c001a02a2c80030053f68001c080026564785080320829023000064804e08003290a7830800c0800a3d08054880300803cbf002ba88010c27498003008cf5e7000048801e02eca400d4080260f0006ac800a0800abd005100803c080259f06322880500813d570002c8802e082dc110001a480660197400026611804003c080125f27e6ec802208023d50073f88012bdd6ec003c01a544003e081b385000d6080060800b5700187480a2103ff000580803d7b005be081b2659ddc00060862fe100005086d606507c0032080ee49000460800c,
  0x814db30036d080705a5bb0014605ac1c009a03975000080d4380004c097fe4b000018800c080011b12b010801208444610001d4801a08005fb14436880540803ebf03a790808e08000df080049304a7cd0014090e577000014800408000c705fff480bcca98bc006c080024b09660480120ae59000521a6db400a805e6d4001e08003a10059a080c802fa10001608000b50202ec800804810400286a4ae4002a06153000088e6120001008003b30cce40801808028db000570801a08005950b9b9c8018080543500041c8016080029500bb80819e01b00c018c0801cf90d0674855e091a1000060800a678b4f34803c080057749dc34802602d620003c02b0d8004210eb0c001208000e3010d808042806d7400040801b0501d43c800209ca5690000108042080013d08003730168dd009004d354006c13fe74004e08007db0075f880900800241017438802222a88c001e,
  0x8037a3000fe4801a08072d90002308090081568b0009d0803617863c013608003b9007cf88002081d43d00125c803c080011503d9b48004081bbf900063c80ba1d0a6000860800d1f5e6fac8030080587b00064c803408193b500044480ba01b828000c080202707c8c083c808008ef3c45b0800c08020a1001718805802aa0800203cd8e800160800dcd32925c80380d5c6400280800eed053dcc822e0f006002720801bef00ae7c81440800647231f7480100801a6b1615448006c53a780012149b5c0002b91860010c186588001408002a10a462080400802eb10142e0803c0833547000768801a6ac67c007023409c00440804bf101150c803c02cb4c004c08005c93a9f8c800608005650069f080126143ac00200ce824001808010f1012824801c26f76c0020c2cd94010e0ab9880006080de3d00337c80160d72b0001208007c921a8548096080004f08002c51e25810728,
  0x8008f5050614808808012bf1886f48038024cac005808d14b9000084802a080094314c67080c227010c001e0800c110232108024080103902f3c8807004b048002a08018c10014ac82c605a99803c6cad6a4003c08018ad0047a4801c08022e50006e48006633540001424bd88013201e06400f0080467f01c82c8046080156706c4088008087ab80016080037721a6ec802a08059b3000f188042080204d007554800618c918000eb8eae40046062880019a1468dc000403d0bc0012044160004a0808cdd000194804c08011ab00722480fe08019a3000fb8806408000830800139024ff1008a080a7590001d4809e65e1e000483b0ad0009c08011f530a9488340085ea1d000078800c0800679039d808048095d90002c0571a800280801da7139f688002083075b0003d4828008146cf00030c80a4080443b005efc800a01f6c8003603075c009201cbc8000a,
  0x818f2f0002f88052080011508003290788f5004208002ab5dc570800608003df073fd4801ea14b880038080238f020a08803c15e5a000700802363034140801e080081510224c8006087268f0001388072061f2c0062080ca690001908012079c2400040cae2400a80800107080015b074ff5000c080018d019b3c80560a2e3000340800301020c88801408006c52d93808016080dee300123c800808010c1003ebc80767b18d8000208004d50076848052080023932b83080260801c0900247c80340800b9b399fb48050045ee400120b6cd8001e09e96c00d208a899700002880c61f079c007c07e6fc00a238607006128ae4e400a20813fb70036d880680800175080017b0ab1b90006080130700a7bc8054080016101099c802408006df013e5c805401be740004101fac002409b9ac004a1d3ef000dc0801aab0a71d880140800ceb1681f0802e05d7a4002608649a300023880a2080146f0016648018,
  0x1b746c000c0807c1900b234800c01d404001201dc680046080006716632c802617d560007e08023c5000914802208039cd01c9e08054080013d6a4ef8810408567fd00031080340d2918003c74295000680808a5f000e8081d22b08fc010a08083dd002738856e08056b100e754800c080008908001af01c6bd00140a13140006088f221000020802e041d9c00060314e8003e0bd104000c19c8a40012080e611000380805a056294004215c3e8000409a440009ebbbe6c001813b9340004080011503bebc80180802fdd0006b480123335880084067650002a080151f0410f4801a0801a0506074880d249a00c002a08157d30019d080520808e69000624807411806401200d00940006080b705002018874e10086c004a5b42b80006080dc75006c448094080184d002d9c801208005cf16fad08062083b98d00004480160879600014,
  0x80042d080059500833d001e0802a4f0037d0802e29811c008608c162d000058800a06fd440020080cca70056a480340835bed000054806608005111aa4e08008a7d650003c035218004202f0fc003c22763c007250d00801aa08080ad001c7c8316080014b01ed6882ead9742c001c042d8c000c2fb11c008a0800b8958e48080260807883000b54804059c85c0036080025f006048801a094b34001e01c43800a808468fd000388806008001eb14010880180800239036238804608016bd000e94800608007d3392a00801808152a5000930809202125400060800ffd0084e08136080093503d17c811c0ab1ac01300b993400a80800053055d348090080018d016d7c81a42f86d4000808001df0791a48046988218001e0800d0f0393cc831e080055104be108110368bd0003402224800180800c11020658801a0800251006d6c801008028bb06543c800c0ed81c00b0,
  0x8001f707182c801201b24000380803d910004708024041618001c08004cf006f3080aa04ac74000a082bc7f000138859c080022304d39080a85c5f600034a983d80006066864003e022e100120027fb000160801a2f084bf48012080035f025260808c0800241080025104229901740808c890002e0808a08376030001cc801c1df3c400480908abd00003c802c13264c0072d11728001008003ad00c9a8802c08037a3021ad0800408038330042d8803008014e30561a880360d30bc001e08002650177c0817a096d441000024832a9dd0b802fa0805e2100150c800808000890415f48082080060703141080440807cd5010d38802a08013f3001e94808a08006a3026480803409d1580048083f6c7000138801a080835d000514800a0f5dc0001407c678001e080031d096c448030841244003608012b3004a30810208001cd0093bc80340295bc005001c5c4008eb9ddf8000e,
  0x12fb9c00a00899ef90000b480621a61b8014a9e459c0024080291104f3dc822c4e807c016808770b700003c8012081b03b0006008032080bc3b00ab8c8010024aec0054087672900018c805c08ce5df0000148082080025f00ecb8803e0804d83008134815c080562f01007c82925796c000c02ae040002623aac40022080161527b490801e7077fc0006087918004a0659fc00122947d0000445c7380030282f18000250092c007e80e148007008001fd065bc880060800a132ce6d48086900d10001e029d44003c080033700a54c806a08001910cef5881b20832ecd00043c81c008007d34cbd8c80686f586c00240816a6b000794808e080017b05b4d0803e08000fb096eb48004d0115400e60a826002ac08052930038a881500508a800103824b8003c08001f300b0d08012028a3400320802ba9002458800a055fd400a8,
  0x802db5000834831408002f900829481800466340030083715d00026c80460803ffd01e0f0800c080015d2fde28801aa5610c000c02f774005aa9e0e8003408128a5000570807408707530000e8800c08000d30831d0802209e0c40032080bafd004168803c01c8d001360800199080024b00d4c5006c091ac6b00002480c6080002908000530e91610084026b6800920af04c005e107928008a459624004e3ed9a804bc0667b0004808006116f2c40813e366654001807a28c0032080020b0c6fb0803c082911300029880180356a8001806dfa8002e080565d007bb4801402fb4c002a633800007808011d1001c70802a0bbed400f00802f29000d24802a080616f0026c8804e3779fc002e0800d3d016b9080200833f6b0007d0800c0b07bf10000088064728f70000c01a088030c070d400086cf17240066395b48000a04d9040014,
  0xcfff0015c024e2800f0080d1d5004a88808c080038f08005650058c1004e08253450000c4800c0986a2100001480842911b400e82350ec010a080224b01aae08046080006b039e7c806816fba40022b95680002a080093505de1c8048080159b00642c80800bca34004802dcdc002a0b211790000088004081eae50006f0800c3171a8017603f13400ba02ad78029e080566b01217480203d3ae4000a04b0d8001a080024b097a0c800a0809f950004e0807808146c50012308092087499900004480240509ec00ea08003ad313090816c08003a100a9f881fe02b56c01920839a370000788032083f6f50002e48046a91e38000e0801445010804804c022efc00200803b5f01355c8012493630002a08032ad0009ac801e080136d011060808e0803e11000d7480361000035537108802ccbec40001ecfa1e400106c954c0024080463901050c802408000df8b97648078,
  0x800425004a4c812c080031d08003c7007b8500900ca1dc01c208011a50a2528800608001d3018c5480020801127074b28801e033664003c081548b0000bc801e08066eb0013b880240800d030a33008018090f70002408097eb003a88800c11bed0009408a9b1d000018802a08006d96df59c804a080008b23e9a0801e0b207c003c2da6ac0004080010d4e066c81040801dc503932c816c08004ff40755c80f044ab7c034e08010911c8dc8834a080065b382e448046080019119a5c880260805dc10036ac80644e3c54005a563b20000608028db003744800808fa97b00003480c0080042712aff4801c08003b300492c802a08012fd148e78802c080085d31bb208028029c10000e198cf40030091ccab0000148004080023b01041c80501b5f0c0006087eee30000a08048080002929fa5080300809b77000190803002e2b00016230c1c001851146400e01ec35c00180803f7d007334812c0668d4047e,
  0x80061f1ab6c8808c080080f00380080b4086ccd1000058807c079620004a0838b1900013480060b33000028080010d08001af0bc8b100c00800a3903903080440965f8004c06a4d000c66b199c00660801c33008d48802c080009d042f20801608e9a4003002dd440038080b1bf0016c4803a080058f08005ad0042f100e410baf801587783a8011242621c02ea13c48003421457ec00e208007610024a880b00833d9f000118802a08019b5000bb4803008020c304798c8012076d000048049d900090080031308b450800a0801723003ef4803008271f300027c801e04cb6000322f30cc003419ba44006c01e45c0042340ae8000208006a102da3c800a08000e9dc19a08048a7163000081f70c0007609eeec038a0a5540022e0f02c4003c080018d0d2054800608016d900efa0806e08a6a1700005c8072086f63100002080a2080110b00119c804c,
  0x800029080006d1c160500780803d3f000594803e083d47b00041080ee0810d230034148138080033700eb1480cc080179b047de4803203e1880198bcf0780282b590840004743f94005c08000fb0e7a0480161ded58001e08037c90171e4800608046790016e0815e04127c005408002690800871007f7d000608015cd001f70801e0803dcf0005a4800a080e54500066080aa4645fc007c08021fb000b948080080e08f00049c80ca0800137056e80828a07596400580801eef15b79c8012080144d001bd8807e0800f59018ef48038a0e22c00220801d7b001f388012029cf4000c02304c006c0800049046c5c80140803ba700126480520a3a880032437cb4003a080062b2bdf10802629525c005a08003f50090108522083bea90003648012a88de8004202d0ac004c084b45d0002dc8014dbdc34002893db24001203c75000800805219004d308034085f87b000138802067dcc80028,
  0xf1df4002a080867d00a48880d40800241080035f027cb100760800943003e1c8246080059f353b38801a080b1f500106c806008016c300461c804208044a5005500800408888d70000a8807e02466c003e08012af004b80813c080766f00049881a60de184005e0807321000900805a080548f000804800608000b3014dc0800208001af05561c803029118400221050d801c808007ebd63b4880140254e00090082504f0001c08006080e66f0001f48004080071f01ad5480500819ecb00079c800a08003550186a880e00803ff10068988064080112701317083ba22607400140801afb0439b480060314f800060800bf500271c80061865f0003a0812adf000d8c80380803209046ed4801cb9dedc01984fc554012208012fd19f0a081840231480150080055dbdfe8880140835e1b0000b080180803f0d002e608088080020903a0b08050081507f001990801808001b701d0c08036071e8400120801d2101eaf0801608757130000248024,
  0x801ec502fda080de1b8b0c02b005a5640026083792d0000b8805a0a2b54002e080006b0db558807e080b37d0022ec801808062fb00035481d0080044907eafc80e81e41dc00a82a5ab4003239ca58000c43ee0000186ad570008207e00c001e0683100018081023d002820802c2668e8013eaa9d44000a10015800a20bb14c01100802185032d7c80ba08250f7000460812c065978044208001a3028a648068080059f72a5f4804c080030134c2548066023df00012023f6400261b8c6000160801e3d09180c80260809b9300e648802e08006470054fc800608000113564c0802a0803463001b548066081032700012080066e616c00440839db500013480340800fa307c0ec8012080007108001190dc801006e08051a701aa5c804662e39800366d32fc007408004b1003694822247ab00005a5123440036080636700416080400801fff001b6080ba,
  0x46cb0026c08054110016d8801c08000c71ac640800211bb7c004c08000c10751d4803c08008bd007044815c08003132a3abc81ee081735f000148809c080033d08662083b20806d5d0097ec802c080718701897c801e08007cd04290880240800949002de08004080020b3492d8802408043e7000f908018080403f000a2080922b5cac001c080413f02a84c801a0800653014fb080060801c81167f3c80600803ebf000fdc808e0801ca5004278802a33d10400320803c350004908040080206501503080920802b6900093480a803583c006c1cf28c00f4216e1c01d0081a50f000754811a062db80186340db400480319240082080179f002b6880062d79ec001e082e967000a8080140a27a800460801bc50058a4806608001b70c5d0081a60802aeb003ea4801c77202c00020800061080038b037cb9000a0915cc0066080640901c038801204cc44002a0800d2b00f66080241016e8004e02769c012e,
  0x801d1b039740801e4dcaf400121901e000161dd7d40042080065b3171f08032080125f00eec480061d6bc000280800c2f002f108024082b27100025880449487a0005a08024b5007c04805408015d7000f74804e1790a8004e70f6c40046071b80002c0be2b8002a08000d3024f8c806a02760000681000053d11b5080460801241005d548008093eb5700001c8100080017f02052c804808029c30074f481220b46400216080dc0d00022c820891bf0c004a568670007008032b70004b0804a080021d08002b300b885003607c5700028100003b080007f0c444100480ad070003667ec3c00bc0800907014cb481ec99a76c001002f09400200816da1000b748016080039721a0f8802c080119b0062b0803c0803be3002998800408002e7009c30802a08005bf006804801e080b53f00138080540b6cb80018b8084800c6080020b0125ac8098080205100272c8060080cf5f000304802e,
  0xea53c00361a366002da051da4003808026830014fc807e080095f082c00801e03c0d40024080036d050bf4803a08003a909e5c880c0080024b08002bd008779002c35fad0004608a660f000024805615597800a0d00458002a082cec0150080156707f05c800c08061570203dc805c03038c00120801fd3005c3080a208086f500ebac83ae68b0d000e208ac3c000e08035510010108028080004f2ca000805a7820c4001a0801273169798805a08000d30335cc80164e475800d402d6d0000a0818775000e04824e080b6db000160809c091f68700002880760288540014080a5fb00211c80240d43bc003a08000b3060eb88062080d6a500143c8082080f13d000a5080c03d2b70004408008e1086b788036080396b00b3cc804001e1bc008406212403020bbc10003a0808b0700051c800608025cd0b66d080240803ba7048288816208001eb0181a4836c080018d090a7480b6,
  0xc35b8c002488e3840018080a5d900153c801a48a0a80052410a6c004408027350fbc0c804e09727f900001080180817c650003808058066b70006c08000e308001750506e90002080397d002e04800a9e5b60001e0803659017e44807208006830072c0801a0800493851e8480180213ec0040442f74002a08018490d90f8801e080281f048ef4805408036610199a4801a050a50001608033250025ec8062080050308007db002f81012017adc000900804459007e2080b20802443001fa48384080064d399c0c820a0800b03739260819202c0340008080023300d90c801c080b3030030fc80080beca4900000480062b601800c671347400060801727002780802e18963c00326f3d4000ba0adaac0022080276d00163880ae0a8105300000c8086071f60006c0800c070a908880964a612c00661d273000160a8b1c012c785454004494cf34003a08002ef19bdb08062,
  0xbc78c0076da2c3800142123b00028337fe0002a0804b1f02682c804a08013bb2124f8800a028ee4001e28b70800388a1cb8004e08006071cfff4803c0aa56c00040802da90020dc80664ead1001aa080569b00038481e80801b59005aac80d8080110535b354824c0b7728b000004810208000ef4e3c20800c18f2480016b705dc006c0801fb50008dc801a4f4590000401ee58003c779a90006cc7ef480032080062f040cf48054054afc00040224f4007408036af005b24801c94d01c0002080032b008f0080241b3a7800540807e9b0044b080463de0e400aa95bf70001c06e5380042080947b0016ec800c59ef5c0090388ddc0056080017b0514f082622c25cc00140802b3305191486a22ad3a0009601c81c00241105f40004085ba99000054804803e81400020646300016,
  0x435fe4001806a0740054080071305b95c80420201000026289ea4003c08005cf01426480d008008e102ea04803002411400960b721001409da2f0002ac9226400220848abb0003a880120800e5709d7048042081810300141080e023df1001ec08008cb70740880584abcc803c0bad33800e408000df0120c080260801feb0017cc8064229554000c5f931c0002080370701fe708060080230b00065080708ca4b000500805387000370800a0801e4d0017ac801e0800059097e0080080800c0b1368108004b28f78004465f0e0006608085d5001e5c8024080d0e700601c800608014cb0212c0803608002b3005584808e17c2f8036608003d1d5663c8014323444003c080428501bbd4802a08000d30158c8801e04cbc4004e0803e1d011da0803608034af040f0480240800d03002d8c801e08eb700028080d55f002ee080680d2dd0011808003fb00966080ce,
  0x8002930625088168aaf8f802e212fe1c00669ab73800140806d3f0105b080120274fc003628d4e0000a08003590062c4801e7296f0002c08287c5000688804c08016bd005ca0801ed9d0f400b072dae4003008004690184f481866fb3d800e208298ff00018c801408945d700007481bc183afc022201c5b0001c033f7800022d745c0012080026908003fb01b7d100a02695b000240800599003ee8803cabfc900066259cd40110081cc7b001204825e92dd28002e080041b1dc604804208020b11341d8803c0801105126150802a080012503a6d48042c8b81800060800d870019a4806008000bf452e8c8036080820700378080240809631000ac8800c7c6fe0009c04d0b800500800fd301fd188042080a6510011b480403f2724004a6537100010a664d00002085f06f00008c80700a0254006608042970016e0801826b6b0002a,
  0x855600030111840000221a094002e080004904a820800e0803d3f00181c8010080539f008eec803c0808c6f00255c805a0803d19005d78800208d2f790000148016080017f02d1f882820800d1f00225c81ac08051490025cc81660cd32000020817fdd00112c80280809b77003bf4803c08000c1394f44804ec44d48001408003a100fd70800c0801c4f002338816067efd800080a0186b000008802a0800c955d71fc800408000ad08002b30af52500568048e0005e06873c0056025e2801620280e4005208002650080708122141b6c00360906d1b000020800a0806253002cac80080802ccb0053748064080298300176480da08002b309f100819c01fcf800f667b50400740801bbf00a77481782b3f2c0294080351d0004ec8014082094b000104804e080b0e10002d88088080187723afd880620857f4f00003480d20800295411a6080420b25a4004605f6d0003841e8e00090080928d0034008004,
  0x80003b08001c1066c8102680801525003bd080ae076dc4000208004a3008cf080580803d430476a0800201bb5c0018080012500fa9480040803cbf04a9c480240801583037fa4804407c0540046095e3cb00001880d430ca6000f008001c91ba8808004080019953db88806e0909e5300002c8010228d2c00860802ccf0018d08028cc67e001640819fab000238805408021dd0669d080101c275000080801a9300d8808082080a29500a74c800208002d700d7a881da5e93640016b59cf8031a0800593a61d348324081c7e300031c801608002a50800685008d91000802dfe000100800293006b4081080811ea3000e70801808003058c4780802a958eb40026080620008208008150486cc804e080065b0fd5c08078080085f02fdf080300800cf73034b080601a9f70001208002650fff9c80500800ab50237a48016080675b0006c0800e080036d9835cc802a0801b550127f0801808004cd04a3e080b2085e5a70001ec806c137bbc00a2,
  0x8037f7007d20801e12d0dc0054080a55b00202c8018275d04002e08041330015308066cfc54c01020800119240de080b6037604002808cb26700003c800e0f65d80100083936700034881f8164e0802520800a2102f67c803608091bb00a3c880140e8360001255c9f400540800bb9001bac801e7dcca800c60801fbb001f6c800608006df20dec08006080010f080025f0ecac5005e0807ced000a68800613710c001e6968d000142800d8034c0802b4b002d9080f26249f4008408021af003e8c801c08039b30013ec806e08397af000410803c0802303021b388022080006708001e704395d004408002b300a3e480c6422b60005208010bb0022bc803e08008a500728080ea087baa900005c81620800e170172e8801c083aa830000f08018080333502f88080087906700034080037109a068800e0807771016bf480340ea894019208005990f4b6080ba1a8b840024080019908002590099e50042080084115ebe08350,
  0x822b9d000100801204d3b400a295ae38000c647180058802e9f0002a0800199020f14802a0b73e8003a6d7f34000c08014590c818480560fa19000640239880036072834001208000e908005f302c869000820de38042601ef44001029ed4c004208008ad00b7a880080262a8001608061cd000dbc800608150b90002d08030ccb250001808017c90f52e080302da500000e0815ac300124c803a226ad000060802f4d01611c806047bfa40140080124704657480b432b91c00fa07b61801323088ec019208003cb5d90c08008080004f08002f91fe191003a01dfac000208088030069c88036cf305c00180457dc005208020ed030408819a1075ac00ac37e60c039001d8a40026080096b022180801c10000134c0428802008001d300afd8802a0800f0b5b38d480c4080003d1a29bc804a080025908007130088d90010050e38002c,
  0x23dec004001d1e400c808000e90246dc824a07aaf000c608005e700897c833e0802ff50008388016175bcc001a1714e80066080436904f9e480120822b4d000d48805a08020fb0018c4800a08053f30004b08008027520002a080043f08004fd0054c5003a08009050422b88002029a7c00b80521040012080cd5b004a40802401b6780002080ef710009c48018547cb4014e080990d009798805408005d501308081983b9070032c0821c95001288800c08012730db760805e0829aad00054c80020800115057da0801cc7c998001e080004f188e8c83c60802b6d003c60800e18514c00829b700000fc08006070029b8800209867400429c5980000a0a9dd4b00000c80840800df30065f4800816a0ec000603c30800423072940030089879b000044807c086ff2f00002481e60c55e000064a9fdc005a080083f018a2080aa08000612714a4805a089d53b000058806c,
  0x801e130d16dc800e0e58b0003a08002e30177fc802a0929a3300001880e0080040910a78883d8055eb80046080c4bb00015c8152051fb8030a01db5c0038080038f025f54800a1f53300012042654007a080013d03b46880122cdba40016019cc800140807243000a60801caa24e800a208009d9b2b2dc803808019930658c4800a080010f08002c5037aa100120803a0300116480aa026ab8000a08008c3cc8f0480de855e58000e21a97c00240802b4001c02d68400540800277008ba4806e0800dbd1f06d882b203afe4002ebf230800b00337b8000a08022730199d4800e080ed11003f38807008000bf01ef78801e0800f0b102444806e0808dd300929080360a9b7c005408012af005ac480a6573f300032080da8d00014c808808002230177b480260802dd30059308088080000b48000080120e4b7c01381bbba4000e02e3d0004c1794a80122,
  0x21678000e13a084000c0552940166030ac800723b43b4009803d12c03f608006a122d588802e080c065000e04806c64bb4c000c2dc1bc000e1e4ff0002a034774001c082c5090006e4800c0300fc00727b58c800264dbdd4003a08494d7000258804e081565b0007d4800e5168b001320804ccd003d4c8060083aa4b00005c805808024b500093c801a0800fb30051088016462774017c4c43fc01e00806f8501e76c803a08b6ce9000030800c921a0800840cd4d00042bcace40032080cb63000428800a660ec4006608001f31d2f6881b003f7080152025f94003a0800a750e9af080480d7dc00018080b495000e70801202e674001417ba1400ca01971000b408012d1241de8801408027c500aea0805a1e716c01080801741010cb480964d2c10000a01d964000c080e8eb002c4c803c,
  0x815ddc023a12953800341dc0a0055e08005f32387c480b4080427d00cffc800e0301a0000c91a008005a0800dc9004384802e0800517c9ca9880c808142c9001b58800a319674008c0802f830017d4801608137c90005d0802a08016090171b480560800053080005910c431000a080006708000e927b76d00320390580030490288000408000b5061d7080420367ec00c23f69380006028fc4000408003cb51edcc802a0805a8500be808032080048b013f94827002616402e00a63a7f00000c801408760e5000044808a8c77c0001c083091d000168806292e27400160804b3b00214880f808001af02aea881d89a5ee8005c08000df914d408186085061100009480b20800c5b00cf3080020544b4000a0865f57000048803885841800041b5640004202541c00843fda04002a08117130004e08008052f300022d623b400540a55f401460b2af0b0000088370,
  0x8c8575000030800eaa2c0400341ebe14005a0806791007788802a620964002a028b3000600800463b1ae9080182bc0e00018020d3000180800335cae3008074101e28003c0800e27015b60804c26ed88004e30891c01564916400018080127d003bd0800e2d7c5400284b2a3c002608061390058e880040804091000bd08012072294003e0800f17001550802e05670c000e79e478000608001c901159480820800d87002148802c0371b000a608000670e25cc80c006ff0c005a080c8530018908386a0d7c4038a04295001260800eb1002c148006053458001601d784004808002330072548042080028d00e718803c080034701f4a0804e0a531cf00000c8090080cd1f00078c800664fff80074080667300043080060809c6700ee0c80280800d3d6d5024808c0801ab9001784804608003a9042db0802008125470000d080460803bb70042848014,
  0x8054c5002d008012080cf3b008cc480ae08005a7036180800808002c5080031d01e371003008084f7015910804008000650d77f0801e05dc0c00320197b00034070b78001808006076facc8803208062d700654480040803235001a94800c08001331be46c809e01db4801ae0802ec0048093ec40114422cdc01444426d403d208040a9004f08804808760a30000d88008080012500c848800c08000d3052720801821b7700084080715100719880040800139080018506186100747a1ea800b8080014b038d7880260e933c002e02b9e000a201bf6c0012080163d011448800208003970109648028080141b0032dc803622cbd8003298ba7400424aa79000727d615c01aa705968000a2081f4000c080263b00b724801a4e11d8003408008f9167010805c021698004208a26c02760800c5b221068847ab6713400180854afd00002c8034080047f0052bc8036,
  0x802c390105f880040fe7f00002069e74003c086f3710000648078080ddf50002448034080646701025480145c2444004c08003b9136be4802c0806a91013414803c0802f4d002e1c80820800e7d063b5880264e032c00a801ac14002203bc5800445709e000f008000ad0a7f8085500802c350166208014088e217000028803c080283d0008c0801e08b810b00001480b2027ae000b41ce94800500992d800dc0233a0003207c33400040800373010cbc80068022d8004a38bb2c003c086554004611c91000848f99e8000806fbd8003404a430003c44f478000e8f54cc005e08000b32c58008024a1ae88000c08001cda79d6082bac81f5c002a0433280048080b477001178806608011f50025b4809002ce6403ae08000a7080028705780101da03313c00309d0244001c59d3b4002a0800191388aa08030,
  0x802ff9011e5c805c02551c0034080060d003fcc807403e284007099c1a400900800e8f2470ec80c6567b70003808aa6dd000040800c083096d00011880a047d498000808016b508f678802a01ab1c0408080157d00100c82ec0801c4500693c80124e0828003808562fd000308800408005150da100802008002330ce2c0804608091ed00434480661cf2a8002601c78c009601e41000400800101142b3080180800fd305ed40802a08021970025bc8036c24d80002c0803a6d006008800c7ce610001c4750f800381a8618005a29b0240030084ecd10000448082cc9f3000b6080018d080075100fe1500a0276a5c0086933d78043c35fa6001c8080383300c63081ec3bc928006eaff7bc008e08000891b714080388286700016080052f01c14c80324045c0001c09f73bf000018800c080d171000e10804e020664005008337e1000184807e,
  0x281714003406d0140008164a14000a080137b011a4880320993e2900001c802e0802531000978801a3ce17400be0800c5b0c3f4880b00803b59011e1882ec080037301cc2080860804d8d00bfb4800c0803e1d0056e4852c12df1400480800b110039e480300804bdd00036c80780802eb100504c802c10f994000c05dfdc00120c63500094080016f0305e880e0040408000608002a50069148028080008b372f6c802a76345800120802b4b01d5ec80a40317fc001ca9539c006e0800c610038f88046082b0db00009c80800800d010310c48018022d5400780803af3009214803a409d8800440811b21000550808e080151f003bf480da4ea160005a60e21c03ae03137001fc56dd0800440803e63000f70800c03b85800400803275000558801e37c8cc003005681400300df32c00329b6ba8003aa61a0c00d808179db002a9c8018,
  0x80008b14bb3c84c208342230007088062737a2c004608000430cee38801a38df040030049a9c00060800ed104eb78807e0800f25004f3480289d857c001e08416a500006080120e9e5c010e0872a00092084a6ad000124813c131d2400380800071043f1c80280800373080038b004bb500020800647015200805a08001d303400c800633e840009a08037f30013bc805a080069d673c6880081d9db8012408012b31503008012081ee1100012c80da08004bd00321880dc08198d3001f508066080464504ccd4806208002d70da960805408062e9002b18805804abc8000e0909b110000348030080187706481c8196080003d0ae1e0863803d4f0000a08bacdf00003c80321dc33800040c25500062139ae400483f16fc000a4c1868001e08005d1029e5c803001eb4c001a653198001801cf88005a,
]

theorem S0 : RSFrame.seg 52065441000000 52065441997522 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010414414010004414404500504504114014515505511554515155504514545515555545145155555545555555554155155155545555555555150555555555555555545155555555555555555514555555555544555545554545555555555555555155554555555555555555555555455555555515555555154515555515555555555554555555555555555515555555555555155555555515555555555555555155555555555555555555555555555555545555555555555555555555515555555555555555555555555554155555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065440991808 0x0 D0 7640 = true := by decide +kernel

theorem F : RSFrame.finOK 52065441000000 52065442000000 52065441997522 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010414414010004414404500504504114014515505511554515155504514545515555545145155555545555555554155155155545555555555150555555555555555545155555555555555555514555555555544555545554545555555555555555155554555555555555555555555455555555515555555154515555515555555555554555555555555555515555555555555155555555515555555555555555155555555555555555555555555555555545555555555555555555555515555555555555555555555555554155555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065441 * 1000000 ≤ n → n < 52065442 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065441000000 52065440991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065441 <= b) (hhi : b < 52065442) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065441 52065442 RSData.cov b hb hlo hhi
