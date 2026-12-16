-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065110
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:29:27.957627+00:00
-- url     : https://prove2.me/submissions/291e0902-f0e9-4939-a203-dcc2b308ab5a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065110. Every even n in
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
  0x80050900e39480360803f59008fa0802408029750c26288048081485b000738803c028e90001e08024af00d65c80320aa6f0001e08010a300d30c801c080892d010464802a068c280002aa16a4005418d60400341893cc00a4080094f001804801c0800df30033e4807808003b9021a14800605dd98002c0671800094cc69d800260800c2500133483e226f44801320802ec100303c847008016d90013ac8040080efc5000324804203ae000078030f90000e55f1fc001e09da00d000008802e67fcbc0014080017f08003cb0095e5003012eefc000c0801d350010648012072e38007608001c92667cc8008081715f001e9480460800dc90056d08068080783d000bc08010080b9d10095a080063ff06c00240802f4b00c684800e1f4bf000060ad2b40004823eb400325562c80006136334001e260390001c0a5a380066072aec15fa,
  0x2a62840022080279500132080300800de508ac00800c09a9563000018802a08000a725baec800ebc7e9800d602c2bc00a8092a60f00003c8036080044300b610808a02820c021209c178016008004690289c880aa0e99a4001e082bebb0005388088549c78001e0800151038874808637219002583e4f80006a080082102d99c80800801fe70d434480ba080013d02a5c8811208123fb00026480060803d030036a8804a080467f000efc802209115f9000030802001de9000060801e25005e24801c905afc00aa06aaf8000a08052c901380c800c03ebd4000c08020ef0015e4801457b89400f608002a5409f008276080398302d57483900800301ca597c8028080006b10287c80120ee38000c0080a837000f00804e086de35000024801a0800ddb3ffc10803c0810e8b0004b8800a08007db0f3dd4804a086d7390000b0802e0f20f4001201d490007e0800265044d84804204aa900042,
  0x80ba5500093480c00803139000dcc801028f26c0018080027701d19cc00608006fb080079d002239001208000a3080071f01f53d003e3ca708071208045af00047482e22bbc6000b02be40000040888a8000608014590041c4801a26d6580016085ff950001748014a5282400240800e8f03620c8006048890004c30a9f8004a08007ed068bf480361c00b8004039ec280020080267b006bc8802e08000df2a64bc802614da30000a088e2e300009c80060d4bb0000e0800a6300632c800408000e3080040704404d00c808041f304c3b480be0c53400056080b629005e348270102d9401e0083bb7b000134830c258a9c01ec06e57c002801ead4004e6b6f280032170d5c0058080b8d5000474800e03bb180004080317f089ca0803c0828007000318801e155154001401f1a4000a0801795003db080601647f000240800ae70e53f8801838da68004a,
  0x777d5c041c49310c056a057698006629887c0046080031308f580801208126d7000b048012080009528846880380800c25004798803ab90cdc000c080083f0543848026080147100cd70800c01e5a8000a0e43b400120860643000060801e25448400624b9560000c0808551004f48803a08e8c6300003c801801c224003c1bdd9400360a3800005c08a52f90000288066080089f00997c8034604cd400080205c4000c080024101519c80280810be5003024809e0aeaa004c20802e07000dfc80582b67ac00480297fc00360803ea1001d7080a82e7460003e1eac3401e00da48c002208002d700cde0800c69acf8002a0800fd100933c80320801115005e7081ea0800cf11cd664802608012d100cfd08030111b3000220802923031cbc801e080360703c750802601e01400040802875009dd4805401b17400020800bcf00bdb08066,
  0x110fd40042080144d00177880061b3ab40090080016708001fd01b07d004628d010003c080057700553880320801c3d003cec804208c7d0001e175ad40004082e8710000e480b008009ef75b0848066080035b19558080460554ac001e06025800aa7c57dc066458ece401b2080083f001ef8801c0800427030c00803208000a7080037104b5b540580316740014080213502db1480520802bf9006360801e990174006802a014001048000039536ac801e080038f0304f8800863db080006da85bc000a1912680036040d64000eace800003c08002e3909ec881060a22c3100000c8006080148d011c10802a08033f1001d94804e07e180001e04ceb4000e02fc480010080015d019398805ab9c544001401db64001e467cb0000a080e31100030c8002080308501d3d8801c080007f0800653048c61000e08026150006ec80460992ad9000018800699d5540084,
  0x80af7f00aa1480900814075000344812c07dd7401c008008290a707c83bc07f394005e08012cd0a7a0080fc08001a303a0f880061a38440026b2ff90003cc9bf3800c00b6558000456eb300042091eecb00003c8014080096b0028b4801e5c05a8005e4622f40024090dbc00122762a0003e08000c7103664803008064f9000d6c808208001cd0978c081b00805527000d20806c42ae180020080359b001b5880667c4b94006c0361b400300800f0b01aad480540815ec50000bc806c080009d248efc8064081233700038481d0101ffc000a0bbd880090436338000c080363b028410802c080100f127558801c08000fb03b580800c08196f30006d880683065f800180800277039578820e853f8c033001baec01a408122390028d4800608002690e49a8802c050cc0005408010a3003cb8805a5cefac0052123540008c0809fe5003908804e,
  0x99c558002a0800a57018204807224c7e00030080003b08000a71611c140081400f00072084f72d0002ec80040801d7500b8a4805004db9400280874735000054803c08364ab000774803209bc251000008802eb35674002608020511519308052083630500069c817c488174011e501b58009805eb5800600d8548004210a4bc0004080110b162264803860a36c004c50a5dc01020515d005ae094d3c0094046974000c73f6140002081a5eb000c1080280c79800036386e5c00060804ab10136988038080cef5000b68804e4e33ac001e0221c0002801a550016415f878003c90179000120824fdd0000c480060803581024b00800408012d1000fd88002058d2400e248b9d000d201e744005a083054500016880900802bfd029fe8800608093d700623480080807735002944806a0802141001b18802615481400a8,
  0x8009231a65f8800c080002f08001854dcd91400608332ad000174800c08185810004ec802a0800ae52843b8802a365b74001a0801231009790807c0800755076a28801e08008ad039b1c8024085501500003c800e082414b000238801c4a74e0008499d2780284082ead500011080542df4a8001601ee04004e08af6000d44044c8004637e2c400440800e2100326c802e038c88009c0800f67063870802401e25800fe0c8b6c003a080078d069948803e05314400040863a9f0000fc803696e688009c3d9ef0001e081da9500027c80028395f0001c083db6b00055880d80f058800240806d9900ca80800e08310670003dc80105dc4ec00120801f4b06912080e008243cd000160813c0802f41088038803208014e708aa548070086107900003c803c080002908003ad09aa4d000c080014b00d4f4804407664c00227e2a18005a032d9c009238bc1000f0a68a1003dc,
  0xf687c00a2080bc6f008ef8806e1258f400160880285000030800208000bf05f63c8090081188d003d3c80400cc93c00060801f4906df208158b69b100064080122900370880a21096ec000e0802d61000ea882680800565271878814605053c022e0c3a30017e0800359cf5cc480689f385c001e07cf28001c080648d00093080060801cf9004284804a09e6900118050ac000249f538801920800029199704800e090de31000038803c0877dd700004080a00800fa1045c0080267f96ac0042c065b00040080f209000d508014083048d000068802e427f14002a08014330170e88030080059300526880360803ec5008c34808451fe34014008003f100b6fc80d8084184024601b7e80312083c8690000ac832a2079d0000601d294002203cd80002408077e10010c8806e082fd8300007c801c0f132c000259c1a0003610664c0016,
  0x5259c02a60800043080016f18b1190032d0465c00760800b2307c5a8800e0813391003794803408005c904feb48014080392f001f4c81000800293010fa480540c789c00181461cc000e0800a8b00206880422d50bc002a1f199000ea12bc8c019e0806557000d6082aa0858cc002002212c001c08001cf0956dc80308b00bc005c08005991ba4a4803c08310a30000dc810c0802ea30111b4800608000b354252080d80f6bd00008282e200180579aa00034085666900013881da0800f6b008484805c02e0040030080152b0a6f848006080143b014fe0803a080467b021c2480620c6ea8005a3176bc0034080037308003a1004e6d007a392a5800180807d1b0112788042080035f035aa4808a080254b001f10804608149c500024c800c080163d0f96e4804e08004e11c281080625a3214025835ee04003a0843f39000138801a6963ac00360323c8007c080130d002b5080ba,
  0x800c610c255080142069c8004cd861b0003c080169700f978800c080640100d200858a0d976c00fc080006507aecc8046089d67b0000788008c9e9a8001008000ef080037107b94900620497e400580d3af4008a080161301e81080380809e170028c080540807b0100191880100a32a8001e080277f000894801a09635cb000028800a07496400020801cb70cacd082feb33b14001a6d24c0000426e2a80006c18c240030080b0cb0018fc8020a06d4400b808147bf00087c807e08058c10004208026118f3402b877a64c01e61fdcc800d008015490069d8803008040b10034f8801211514c0002306f1000720c338c00065a6e00002204e99c00240801271092d2480f2080008345b6f080fa080085f1bbcac827808172810001dc80d2161b480082419d54002415f054000208089390006588010081fae3000f48809c080007f126660804e,
  0x158a2401883b4f8c0010080254b000b648032080056511720880401a5f0800da2fc68c0046080041b0046c881da08155f500162c8288080dcb7001ddc81700804df900337c808a17f1a000f64c9d440012095c30000a01c38c001eaff200005a03c57c00060800071080017b12bf41001808000890470108030080059900bc70802c08507a70003b8802208014cb036ef4800e08013910014a8801c0804bf1010a40800e080049d0ee3ac80ba0802cff0bd0108130250bf000ec0804e2b02da7880ee080002f0800175063a8d020c06196c0288027c04022e6c8cd80006080a1fb001114803a08000c7b13108802408001f7080026b024ff1000e01eac4001006f3840002080017b6cc5508130087e6bf000150800e8bee9c002ecc35280060080003d0d49b8801e080484701aff4807a080350901be78808208a3e4700009c814c5543a400760803ca7002dc08008080042700785080480937e670000208028,
  0x80c89300147480b4081f25b00022c801005f57400ba0802777000ea083f60800f250012e4815e04c268001608000670457a4800c4166340020085c5ab0000348022085f699000030805c05fca80018aa9348000a08009d901016480320806e7701d0f08022080094f00ff8480200d8fa4000c47a6f4002a08018eb0637a080540884b7100003880520801b8306d074803e3ef22800be7bf8ac008c08fb91100005c809401da9c003e03772002740801ae300895883187d251802a8af01a8001e649aa4000c77551c003a529710009c74b1b80032a0bebc001601e618000e0800935007004802201b79800542e77600020080122304d0e0801e08179bf00013c800a08001f3080031d0095d10074080017f0237088040080346d003d38807209a26c0002080067f2006c080540ce678000a0800ce3174264803008016eb025a0480600800b1b57b1fc80fc,
  0x615e7c00b6080a0bd0001a080100811a7900090080241d3c580078339d3800141d4fa000247abef8001608004ff25df1c8030463d7c0090022c5c00803358fc04a4081099900107c809656583800be08482ef0001a481522c3398020808068e1000e28806808c2261000058803c08003df0182c080060800683017a4c80460800b89001b7880241238a0003001de800096082c8ab0003e4801a0800101080023b106e21000473ad78001a0800779062474809008f22490000448016029b680018080c065000b5880480e3238002a806634012ecc2f9804900819481000108805c08005cf0d83d080280b790000d808025ab0031b080d2080107b01638c80783d4a3c000208f2a8003c1a35c0003008194a70000a080340800a49003eb8801a0806b9f00049480cc080a2af002bb48060088113300002c802a0800df3001e28801e15ac340052080009706b0e8806e,
  0x808ef7000a78816c08004fd2d1bf082de0800e2f00a13c8028082f357000054801408089cf00c46c8016080159111eb3080bc0f4198005415fcb0004c7f5a6803ce084fb310000a480e8573bdc005a080ea890002b88006a26bc4004e08006b900b250803205806c0004080110b009534801438fadc00100d3cec002c0806ebd00484c8048077504007e286a18003c01d56000780802f41041c3080ac080028d070cc880bc08008db087fa08144080260b07c6a8807208035e7006794800c04eaac0078080069d00224c80be697cb0004808c2ff900006080c697c944017c05ff8c00160800049080033d070f51008c8c439800100807d4d0001c8800c080118d009060806eb9d2b4007c063fcc00900801a05002514814608110f50032e080be080e66f0005c4801208007db073980806c08033b9066918800237bafc008e08004eb002dd8802c053830004808009e310bee0800a,
  0x80039710674c80120839b8d000150802a5e92b4000e62d82000047499e800180c331800b40800a7f48cc00803e080107b005cb480280522b400606a019400a8080067f01452c802a080000d0800017be5691003c4b0f78008608085a3003734801e080062f40c930809c15795801260242cc01c00872b93000084802a083118001a08041f9020d8c807608019cf010de8815e0cbc2c002204d53800561138cc000a055e1800024d031403ca08103c30056408008020e1000cc16fa78004ec6b77c001c46e654000208002830060408004080089f0f3a38801a184124000a080017508001c9009e71002c08099170008f8808207116c002cd4ed840024566a140058080033700c00c802a08d750003804790000287d30700008080092f2321e080060817437000e6c803a08018370736208026080bd9d0003d4808a0809da9000340800c,
  0x800043080023b11844d004a174b50002808006a1002ac080300511e000500ccd40004201c474002a65f6f8004ed82a4c003c08011a10c11848022087765300003080060804b0b000534805c0807121002404804e5b0e700048bd7220006408041350152e880503a874803780800aa90027b8803603f92c053202c8c800320801bd701f304801c1059b4000e040b40001e026d5c00829fe2800006478fec001208003cb05b4d0803c0801fd30048788014080109100437080100800527004cb080720800089080010101d0f5002c38dab400be0807415001c0880028e28fc00107414a4008c0bec1c019808004810233b480a20801ad700165881c00804609000b888068025b38004602f82c008006bcec01480800047080035f03513d00b6080008b070030824608000e908001392ea72d004808716b100002c802e080c42d0007088026156854007c080161308544c8030,
  0x8005c9b81e44801e080112d003810801e08004c75f6fdc800604d86800367d357400060c66300074038ab8006c06b63000721d9d6400ac1689cc0170027eec012a0800b7b16cb0080480823af10005d0801e100001d28a7cc800604dc28001408092f300020080280801a1709db90805608039ef012f048118080017508002e702d41501b2d6e770008e08006c5002274813802400c018e0802a8b002d28805408002bd0053e080401897e0001a0801867000b248168540ebc004037be4c000c080080f1a32a4800c0800b1b1b8c7c808c079aec0012127910000c08013370045e88010081a4970001388068199c78005201fac4025e092388005a0802627001c5c800e080029300e378802e0806f8f00873c800e0813823000100804008035a10004808068167b1001fe0821c6100079c810c01e8ac02be08001c918ebe0802a08039b30023ac810a0800755023ac8800a,
  0x801e8f0019f8803c9e088000f00808e6300156080421f0284000e080f8a1000100801c08001615009e8800805c91800180e63780082080329f00c744807e08002e300a1b880bc02a970006a08007c3032c04806c080179503b8148008080071f0048948328082b8490007d481be1cb2d8008a0e61bc001208007730209908124094668001a050d7401f80a89a4002433714400400800329a0d75480485ef944000608003df011580809ec305540016025a580084216210000c080006d5d5d48801e0828f3100011480905f27f4003c0813967001bcc800e06df18002e079e0c0036080811900a44080060a5204002a0800de70d9da0801802529000ce035b9c0066031a48069c5ae5d0005a082f4eb000164806a0b6058005a08006f7007404806e080f0e90001b880fc08006f10a4e00800a70dcdc001e0868a070001508042,
  0x802e9d00fce4808c04982c002a057038008e08004eb006114801e08003cb00d560808a080cbb3001dac817408001a50800281018edd047a10ac7000021ae37c003a08001ebd78cc88020aefed8000a616f14001e3a1ce80098047ae800040800107080025f035a31001408002930b0e48807e2523ac00300f43cc002416c06400040da43c002608019cf002030801608005e7079f8c805a080189d00c6f080020b16c4002468ef3400340e3064004408004ff0054c4801e0800acf012bd882100809e8f00dbe882dc0804c4b00956080e80468f000847c85e800a80804be500c168804236b6c40014083d6f70003148006080158323d400801c0801fff0c8aa8802008006791779b880d6b890740002083f1450001b88028080065398d7f8837a61e34c003632b3b800940800b89b2b300801a0800761191d1c8034080045d00a794802c9b6c8c0004157adc0006,
  0xa6a170002401ef98002e117444003c0804d4100285c806c20a0fc00787a27ac00b008002ab1443d48066076ca0005208001bb216c84807e0800bfb01260080564096f400782a0acc0286b8666801080225780018080052f1c9428801a093884000a080297500c0f080180801a6b0271e080320c939b5000004801808002f900985c80d00c0b3402580617c4017006d6fc002e080cee700018081340800125056408800a082043d0008dc80020801a3500f800803aa0c4ac00080519140078080d7a100026c8016044be000de0805b9700057c801e0991c8008008c8c87000088815c080031300acd081ea47b83c00f208033a1001328804e08001c90297d480226955680026084d0c5000134800608051a700a540809608012df00146c801608001cf163b18803e080564b000fec808e05f5b0003604d58c02580836f8b000054800c080006b0ff3fc803c,
  0x80076100252080061726bc0038080b2c3000154803608007c301fcb8801e75b0cc007e08003730148c080b2080179f002e4480d208002090d0e48802a0b97e4001e0813df9001608802c08004a903311080d05c56b0013808000c508004a3013d410026080092b001e7481ae084f2c50000488002100002f07d83c80540a002400226bd3a80074019c4002e878b5d0029ab47bf4007001db14004a0836e810001e880c408064c10164408080083d5370000408004080050901b048801208008290cbafc801808074890007ec8060081f58f0001a480180815e21000534801408008ad0dbd4c81300800943005f3480606b9dcc00323f708800880800ac101fc98801e080300d000fb4801e08000250800119757741000206c97400520800e8700d6688062a03574003002fc240076126018006008000350b497881280af3e802082e09c80026080a12f00832480280dd8d4000608353a50000c08008,
  0x80426102e3748068080040700d9dc806008000676f32cc80cc3f3434002208007378e1f10802c0803bd1002d9880820e46e400240545f4000e081456f0000b08006080094d1ef29c80820805a9d006d20802002fc6000185cbdf0004e080008904fb348064080033700462c808031291400ea080609d0008188358082d79f000258802603aeac00160597900030d4559000ec0ab90803ba33f31c004608018a708251880240801ddb03f4b08086baeda4001808015bb00154c805a08002a1161e60800a04b54c000c08118b50008f480300804b1300ff548048080088350c2bc80060800191014f2880801a3ed800b8080058f0b4c18800c54e9100074170c78001eb1a9cc007603ee2000e008005db06d82081c002bb60000e9393d400400819b97001974807a62309000dc0811e91000168821e0ab22400a8070f1c00160800f670080a08060,
  0x66104002a037c00004e172e940048088e7c00180802975028eac8040084f555000204807a059bd00702264b3c009c08001611a5a1481f2c08cb0000a1378a400241d51c400180800035112554801a08000950800355066a11000446a568003c080a52b00063080260895ed500006480d20800b1b012ca0800486cfe80042041064004e080013d08002d70799f9004202262c00a8080b14d005c64801208000f10146408020080050b00ea8080580361500080080085d1d7e3080180800db72cf1e0800a0805ed90026c48014080022d962114800c1c07a40058876a4402ee7d72400156721d9403de0800c91775488800803d078002408006ada4a40080280804dc9000450802a08000493e0c4c804401cb7c001817fb9400660800a1f013dd880180671a8003c08001af02c990804208002a10351ac802e080178d0296d0804a0914140006083b42b000550800a,
  0x800d1300b0448030080229d008df4801e1ab4180004083427700042080a801daf001fa59a694010e076940000a0ab4bc0032080095f047408806608008410268cc8058389c4c003c01ce8401641c1cd402a641aac000a2080ac090004ac819e0c4940004838db50002a023b34000a08042e3045c78804811b5a800600307c8000c080159704d9a0805a561d440024080741b00174c801e081041b001368801a08002c5072a1c803c080538f006c7480d008103210031bc806c9936e400f208203db0002e0848a55095c0012080022d007cc88078080008308000972eac5900140800cb3008d70801c0ac4b802120800af102bbec802a0800e210013a080425de1bc00360a1e100082080263f00152480500804e1900425c802e4fe690001806600000a268448c00360ac89000cc080103f00b448801208289af00021c8018084417f0004bc8008,
  0x80003b08000535936490078329e48000a0800a21002f94803e081e22f000548801c4a54700018080048b750000804a080349d007e1480220800b6502a978804e1b22a403362731e000120802b4b0141548384080005908001d304da6d007267a1f000620803e0f007a2480c608001b108002f9026d41008a0801e07012644801007ffd4003608000d302d2a0803e080150b02dd348016080100f0410588006042ad40096080065b193440807232289c001a08ae480072193a1400660800f4306e7e8800608012d100850c802208029e90443e880080807db7014a9880de0849a69000274803c14813c005445b5840036080412101e4d0803c086836f00005881005083f805b80804b77002028806607a43c000608170db002670804a0f539c001284e5780024080399b029e70801e01a1ec000a08000df3252c08020112880001c06544800680800823193fb880280808ebd001bd8801a08495cd00007c8018,
  0x65a418000408000ef06a140800c027a3800080844880042080127d00de74806a080051b05d840823c5a213801980339c801c20802ac505d6ec83ea0d7d400024102718003408023b10013b0802a08003e50272648002485c78002401c430004808003c7023da080580577b0004e080079d3b89748006035e980054c41be0000eb6ba9c000a2c9c70004e080015b080037704e96d00780803f41027aec802a080067f733d10800cb11c98002c0800623025060800408000c525b588801e0ee17c002459f034001a0d0420010c9716b803c2080a65d00967c802e0237a800184893a8008c08025970db5e0801ca78f380042080058f043284803e0cca88026a031ad4002e05cb68000608008f90c024c80860950e0007802fd1000f0080001d0bc0b0801008001250800191025711006c1829880056080220f01b7948042,
  0x83f553000554806075b74c023e0802db3003b4080ce0809cf100166480700800e8f05d8f4800c5c20bc001a03ca4800360806839000e8c8376080dcd50004e08024080da59003ee8802c08000350800167254c01005408000ad080020b05c849003008041150171888028089b1470000788018080017b031818806c0c88e0001e23d774002408016e1009b4c80d20800a6f003d98814a0800b2909642c80480706d40032081c9f9000190803042d130005408001f70b1cb8807008001b7115fc88074081e15d0000a0807c491598001402f00000a00800599007740804a086ffdf00004c852c080050900974480200752b4001c080035b008d0c80480800647ad20ec8050985a54007808055e70007b481a8080044907755c800e0827e4100007080fc0870e9100003880580800dd5002ce880d214ad44001e080d70b000d68800808000b50d5c2880126ee2ec00520cf5d0008a2a9a8c000e08000830349c0803ac33bc400c2,
  0x80028312928880b418a1a00032080193100175c81020802bf309a6a880600487a8002e080193301dd6c824801ffe4028e08019db0367d080520806d9301acac8030080075180e77c803c212b8c002c08024f70050a480340e4054001a0803a4b034d00804608253670000b480120825b29000bd0802008037a90514f080160faefc000c72a92c007e1c51b0018e0804c0f00069481620805a6700eed081240801393002b38820681c58c00ee9270c001222d17fc0028080283d000a8c8032080042d008728801c08053470155d08014065a28000415cc600062d1d404000a069438000c0800a210198908026096919300001480940800cc742191480140806fe300f9d4809a0800af301a2e080e40800ae500b56880c64063a400380802e8500082c800603ead0005208018a70210548080ab3d9400943d814401b208003e5007a20804808000df053350804c0800083506ec8803e,
  0x1000107065e588046080008314d7a481460817e5b0025f080a8080e55700010080940801a1700aa2880024bd514007008003f5104a24801208008690b5e30810208281110006cc804a0818b3f0012288418080006141bb7882d00800c0746b85880080800b3f015bf8803a063324006e23c168009a193a94000c0862b6300018c800e23c2a0001e0801a9302165c802414adc4001898ec4c0034222c84004e08001af1580e880200800a8b0132b8802a08149a500065c807e5452d8008208038c90040a4801a69b9600012081683d00013c806a55ba98020a20d8340284ac8824000608000f10800347068b0100040ff1c8005602038c002a0801c8b10d79880b4022630002a02915c0090035884001e3b8be00046081d5030014f480c20800ceb01061081c2080589700432480e2080153d0023888006d58cdc00180807d8d00e874800c4de1940036080006515e0588060,
  0x1c62c0030080004f080008393c4d500547cd874001e080765500049880ec080045d033040808e080015100e9f48060bcc5740002299d2000720806ccb0002ec800a41b7b800361b3e6400d80bb284003208001153d0b388024047fe0000a080024b3281c4846a180448000a081509b002364803e080d7bd001178802408002b312a5e0806aa01b14006208091f300210880341b1e60007408020a102492880581a01180018080019908001f70190f9002008008590021288024080363500aff08084188608001c228990002a080aef5000a74800608002a506bf70802c08035c30422a8800c080071f008080805e15c93c0132ba4fe000aa08004430c48f480c433d7f400da0d17b0043c08002590099d880e60cb90c002e01af10003201c51c001008003e5199d34801a08007db00ef38813e0803bcb004abc80060802635046610802e02916c008a08002d7008880808c,
  0xb09808005a083290900027c80ae0819895000cd8801408018b9164d40800408417eb00013880bc08000e54ea8408076080046902abc48036d20b8800b40800305028b0080aa967ebc0502086d3db00019880a40802fdd0161e080e80802f5700069080200a0f435000010803008003ad07733080460283d4005c080553d00220c8030b130dc00700803f650015e4803c60b604001e08012af0058c8801a0800a9738c95c800408003550dd154808a032898005c08002ab0057b0805827600000fc080abdd0001f8807408005776e4160801e08021c114bccc8004353ed4006c080cbb900056480980802a89005c2483a8083591100009483e20fb940001e38eac4000808016a90065a48022020cd0006804bce0002a08003130cc484804e0800e9b00aed08036080bacb0004f480240804efb0065ec801008000bf02520c802405fb2c000e080184d0050188078080ac8b0008f8801c2c3af00030080092b04a010802a,
  0x801051000eb0813609252c0018d436c40030051714000c01a84400383402c404b00807b1900026c838e08002d76e0af0800e2f0c84000a0800f17002460800e08006d9015884800c08c0e69000014808a0fb8a800160800565002db4804801f9d400062102d000360bd0cc000208040bd04ec20807c292b18002c09432df00001080060801a51000f2c8022080a243002880800214aa1c00d0128b2c01ac1a9f8c00960802fa50015b8805e08002f5031d7c808a01cd5800020800557007f248046787a88003608000a7025eb48066d95e4002c408000651b69188302080096b0d70bc8010080226700b1848042080003b080006b041eb100080a1c8000960807183000b0c805209993000200806253000490811a2f239c00460bb2f000ce5f37dc0012094e50002808009430832e080360800c11328af48062bbf6700066086544900005c8016,
  0x802ce1000530821002ea90001e0462bc001c0800061080008903acbd006601d010005c0800359014a68801008000a308000c1309c790002081268b000b2c804009418db00000c80060f3b8800020801d3f05c98480300924cf700001480823737a00048080101f086af08008080008b4adf8080180807bc700409080041877b800f6054264001a051068000c080410b001ab080882ade00001e10502400900805149000da4801a1c7bd000a6046cd4006026703c001e2efab800a219695c0044080569b010a2c82b608000b510fb90809c057918019203707404ee0808c99001898804eb0cbac00060800bdd0035b080103481500036d3bad4001e083c4870000a88042080012503d5b48008024ae40042055490003608193df0001248058080411101f3ec800808008e90401ec8004032cc40002080207d1025188004080041b4ecf3080140801bbf01a5e880fc,
  0x1cb90014c026b88003a08075d100024c80060801cb50016c8803c080006b03c900804a549e0c00ea0801633003158800a080002b0b6b2c800c0d593c001a08021fb0269088058080041901e5b8806e089f50f00002c80480827ac30008fc8034100031d03c8c4805008008a50502fc8024080052f028804802a08057d30002f8803008093a700a97882c808011a1001ab881100800089080043f083379000c41a310005808302bf00006080083bb91000b433d858037c08002390094b0818c08013eb00400880062a306c0060080298f00120c802c06d94c00103d971c000e0803e11005c388040023d78001426ab30004c08006fd026f58804208075d900102c80860802ddf0120f8805e0d425c000e37eeb00012048c4c0090026884007239e048002408017d5000b608058080010f00e25080420803bd70138b48056c3a9c000f61d5f9c02a60800281875b4880fc0800755011f3082a0,
  0x8003b90800647009f5500f8080026b08002f901bb0d003001bf4c00245dd4440010080015b0dc5b4801e08024a10040b08002080018d0280ac800c0800f5b06b1ec802e30a54800540826c0b000090801a0801a2d207344801e0ee840009a080669500075c81140800151196464830c96dc14000e1d0270004008079730043b080202e3510004e04c96c001e0ba7280004080509f0070b08012080157d22ba8c800e0841e1b00007080d26638140102accb080258081106b0001a8821c4669c0001006e6a0001808000e92572b080080e52e0005e0802bf9009354801e053c5800320800425015ecc80580802fdd09435c8026054128000415dc8000800800a3d006080819208012b50011b481de084cfed0002a080b467cb480062081f23d000f14803a0800017080039712f301001e1cd45400020805c4d02c74080401860c000740c35c801c018b4a80188080021d07a648801c,
  0x80405d004840800a01c47c00120ffa98000c2f1270002c0248f80016080420504acf480080806cb300fa54802408049df004dfc802844bcec0014082b8970005d4804c08000bf0aac94803202cce000220a70640008670984001c03654c00c6080c39500820880542809e0001a080163d01ea9c80480802bbd0283348112080655f000c78836084a24801380800cbb081d0880549842a002e4080124700a86880a808027730609f8801e36e18c00700804f070345b48036080008b01fc8080a233e9c4009608123d30000f0800e0335ec00240ebc1c000a08011d1035fe8800e08083dd000cec80180800a93001e94800410b87c006013f80c001411162c003c0802c090ab88c80d208001c10800425023fc1054a01b8f40084c24aa401a00802b4f0192bc814802892c00540800af145e2bc801405b124004e0817249000398803a080b8a500b3648018,
  0x8017ff097af8800c063f80001c0844aef0000a88042323ff4003e6c009800789e0908005a080009508000e905143d4028081244f0032dc80e61aa748047208004d50915fc804a08018430208308294477f2800100801ae3004c38811408000977232a080901ae38000b4ca9f08002c080b1050004c0809473fa28004a3a204c001e07a2b80024080667300028080220ebddc005008000595d593c80181ee10400161f2fc0001e080101f00585c8012080030504e7e08042080059500e004800602c010005408005e70059b8800808002a5007cb880a608322cf00015c801408009ef0016cc80482b6bdc00be080064700c73883fc154aa005a83cac70003c08003cb0079d880223f009c0020026fcc003a4e2b2000020807721000214802808011051bbae480360805071000360802c9550b8002808021f100b98880060800cfb1fa6ac802c080a855003b14802a,
  0x2ac7a00082081ba1900018c805408031ed033e9481340800c5b283264828844ad1c008463df1c00840801e95006df48064080bc41000534800608029ab02344880146b9330001003b7f0001402d638006408000530932a08006087374d00003c8014080035b017ee4801602d0c0002a01e66c004e0833b93000150803008005cf07215080180389400054023bc8002a0c58140008080026500ecfc801608041ef00070880360801a0502658c806208003fd0050a880160821e290002c4808608002690211a0804c08038b7029f88800629d90c002a08036d10485e8806c0b487001860801a87034bfc80fe3101d801ea080566b00033c822e08012c1037d88827245f90400880800137080e2c8042082df590005a0800208019fd092024800a0807ebb00181880320cee9400a60800ffb00ec58800207a4f4005a0804879023320803008006410270408018083afeb0000d080160800239009d5c8026,
  0x80393d0058cc80640801d63000e04801a08003a16ba800804e08002ef0069d4807808026150f179c81d80807895000b7c8194491a8c001002466c000e0800757401fe080b20815ae700066c839008037f7000c848126593370003808009d900cd60802408012b5031e98801c08011d703b4608104080f5b70002688010080021d01297880180711a8004a131254001208043270176b08028080003d080014b146f41005008000c1018e20806c093c680048082605d000cf880cc08000670252a0817208011f503b604802c0804a8f000bb4802a08180410002308004080135d04c5a8806c080022d234f30803c260c580230983cd8021c289820001208bdb17000014804608236c30000f0804808012df03d020802608001c1a94b4c801c034c44001a0c20c800a6023064001409239650000148058089c3cd000024800e080170f1a339880e4a119e0012a01b02403860800a970d0ac08016080288100cb1c80120800ed51e8f708008,
  0x8099cb000290807608001bb01329c80020848401000040800a0800bcf021e64803808010e702f33c808208030df011f588002041234002829be9c003804061c0036080335f08c9488016063fe4003c080082700708c80d20636c000180800a8b00927080ce2a35e400ae56b5e804304d299800ae1eb91c015c02151c00260951e0b0000288102028d3c0024089ccc0154455124004a0800dbd2d4cd080340802f7500430880120804159034a4c800608ffc97000018801a0298c4000c08107470047bc80f008220e5000a04803050df5c0034080132d0cd59c80300800b9b01dc7c802c080006d080013906b435000408046c7000e7c80a4080bab5000a9c817802ddec010a2951680588041488003408001df08003e5008c410002b05b04000408025f9001e2480900d854c000c0a7442f00000c8024052fbc00140800b7b1e66bc801e082fe3f0007d080ac08006bb25ba38803e,
  0x8008230030ac803642e6b0005a0803c5300214480d00f48fc01525c6098000a0800ad9147684800e85a4b8003605ebac002e080228500ff608024080004908000ad0371b9005408d0c13000030804a0de2cc0066171a10002212bc1c0590081d8bd00009480468da7a000240800869005748801a9ea55c001208010032984008010024d20001e080008b080030101d0950024039bac00360801f390027908068092a9f9000020802a0964d9d00001480a008003ad6dec3c802c080cb09000f4c8004094616d000024802408000c7016e0c80062c9a48006647fba4008a08001f733d308803008002a10114a88078080044500ffa88054269400003e4cfb7c004c080930b0006cc86da02a1a80058028248003c02f7f0007e0804e3500d59c802c06d9dc001c08001610cfe7c805c3bbc64002e02cdf0000ec3a90c002a0e2300008808001fd02661080e0,
  0x81c9c7000290802e05a41400140b97a4015a080033d0c208880980821d8020414b6a00064081abe50011b8800c08062d500078080140801ead0090388046080274d0452f4800e21ee10005408063c10003f88252b94df400702cbd94006c080035b01922480441bb2b400b2d0a04000720802b4f0007d4803c08019db0a938c8032080023b399d0081a2092052100003c82063821900040080580f0034508026087d0c000a062610002a080187100327c8006080009708000c10f03f1401805ed400014081ba390000b880c408199a5000210826c080202d0082e8807208022210550c480762000005a349e8c0180800a21004a28801a084386b00044c80400820fdb00017480080c6d64000a08c4c0300006080201164e0004208007b50042f4802a435a4800dc0eb3500510080001f1db890803e08011c5284114800c4bc14c00285e3644009e022330009444bc0800b6,
  0x8001150113e880a402426000180800f0b03b0f083be0698ac00a81af01c000e0473980024083c6cd000040800a0439ec006008b5cc00246517740008080ecdd000784803602a7e8007076cae8004208008c301a25c806e2848580126061f3400ba058c78007c8bb6f000140c9a2802b60757d400180808fb30005048030085747f00012c801eb1fd50000e05730401180365ac01b808003770d1f14827a3dec60000e085e8c00061503e80028086debf000198808608048970053bc802e0805abb001140807811a9f0000203299c01120817087002928801811d558009808001070d8e78800c08e75a500001080ee0806b4101f2848072083911f000150800608003d70043bc800c08001eb0083dc8008a44c8c001e080115f00c080847808025130604b08092080048b02060c800c68fcd400280800aab5fb4f4801a,
  0x3349800383d172802c20801d5d0038ac806e080110b004978806a0805ad3001e3c82820809d9f0004e080f09b8a40006058710000247336980032be17f400185cbbbc003c26b9b400c041da84003c1c495400180800239145abc800a06bd90004a08016cf0276c4800c08003c778625c809a080284900f5d080120fbe2c010408018d900270480120800059145640803008001f72316e08024080151f02a578802209906c02840800305074984828c0800c890012b4809208005f3007030803008480a700029080d245f0dc00048563ec0012a82fa000f81e6230004215c89c00400376d4001a384e68004c0484e0005a07281c0026165aa000e88da770009e82b854004c04301400080a4944005a034b5800e20800a4930f23482c6663ef80004080032903f36080e60255ec0016,
  0x8029030063e08072080006b14ac8c819c0fb96400bc080091d1e448c800c0800ef945cc5c801c08353e700051c80d406b56c00fa06ac2001740801433008508801e02c43c0008080006d05026c8034080474d0070a4801408023ef03206c80de0896e0001874f7b00006d8fc4400580801fa5041fac80a2052ef000800433300094036a3800081edca8000c08237ef0000a0807808002591c09d0810c08003a900c88884ac08000c54a138080100800bb90014a0803e1da0440012080bb4b00064080041c1868000e13fb44003608002cf1fb05081905c14b0001e03369c001e080062f0a546880208804f8005a03ca9c0024080003b08001850debd5005408025ab05ad6480541d647c0046080283103438080320800a750068e4802a080009503b678800a0818d150000b4806601c428009e080040700409c81301e42b4001e08007eb401c10801227545400d2,
  0x81a9a10001a4802abaa2f00002d47d8400242d8264001c616d34000e0805d0501b230812c08054370009b8801208017a500512c80827d0eb000140807f33000488800c2b6730000a14ab64003c080006b039da48038080100f46915c8082080103f16aeb0801808001fd014040806c11a288004e0807807000aec801808107a50000fc80c6080026500a050803c0850f03000078800e03544c004e0371200046071784001208000a30a3c50800c08010a3004c3880420800bcf00b634800c24525c001808074dd0005ac802428eb64003c0800287080061f00dc1500a208019330013f880600801609012348802a34dc9400141fdc2c00160834cfd000120800603cd740020080b49500431c801c03b9c4001808653bd00018c8020061d8400a6080009707f9e08014080078b009a88806c66c0e0003408370f3000168826a080902500a52480ae5cbe48009207f16c0042,
  0x82bca900023882260800b93002cf4801e07b3c0008a061e2400a808015f704d01c805a08000431ad94880e60800b030015a4802a080136903c3f8800c2e4890001808002f907cf4080663a6ed4001e08018eb04aa8880120801b65066664800408006b900a5848066391740001208006f1086784857e095b600112069054013408067bd0003d4802801dde4005c02237c000c08188270000bc8006080112d4b048880b808009890564d8802465ef500012061af4000e080044300ccd08006031e4c002a0801091009f1080121d3074004003fd74000608018f5020d60800e764114004c080263b000fe480020800d2b0039f8807c080fbb7003d50804e08895c00b004d98400900ff34402220806305007c70857008017e10203f0808e5b0f5c004e08000e9029658805c08002a1005b008058080071300e97080488f1cc000300800a490385e0800869e0f00016,
  0x8191170001c080127a248c001032502c000e1cfba0002408008c300aa68800c08000ad029e0080220803ff10011048054081395100090c807a08003ad006d60806c0800b93060418802a5dbbb4005e08006d307e67880601e47b800f05eeb88006c083640001a0804d9b00052480280802abb001254804408036b90275cc8042813a9000ae081ea3900022c80520800c0b28ac7082d8211e8003fa0800d69001b6c8008080f7f1003b2c802e08009a901f6e080620b7358b00000480700800335071e8c8008498a840006a93a6000180800581454c30801041313001460c8704000a01cad000360edbf40002044c0000340bfc58002a030a4400560800047080017504ddc9003008093190022288130080017f080048101a6b9000213903c00360802f0b069d1880240806d2b00056080580a815000ba1acc7c003809290f700003480f0b88c5c002ea1e9b00284,
  0x4c81800f27127fc003a586e30002608002f9049cb480b21441e0000608a51c021c17798400180800257013464806e080023908002930199d1000c983848003c08001af0800241027101001c0806d31003c1880320801dc501a72c805208003470ecf40800203d6f4000a66814804e00800805009ee88180094092100001880080801583000e18800608013f302528c809a09b25bd0000188024080006b045e10801e080107900212480680805c0b000b8480301bc0ec000c0765f4002a0805e2b02a6f880224b94a400660340f8008608136c9002e0c80580800c2f0c2a0c80260800fd32d9ce0803002660000600800101080015d031941002808002c50bc5508108a94d60000e08973400660800259031eb8811e08000bf18cb1c820c02082403d882bdb400be0da928002c01b56000100e5e000050080035b07276080ac0812605000bb8800c0815a57000450804e080c4d3000c6c804a,
  0x802065000a7480020805147002c08804c08012b9003ed08002084674000c11d73c00180802d4d00c284800413b264001e0800a8b07a2e082965db59400e4a7951c00dc278244008a01ffe0002683bf0c00060803f59002458800a040464002c1df65c016c02ebcc03800800abd65b49c801e0800b9b103d38804602be24002404bf6c003819b1940034967164000602c910009209ab9400400801b5900be4480242b224c001806ca74000c0803acd0004ec8026089e8010000b080060651a400f0be9e2c018013514c01ae0800d8d00190880420807133007194800e08003b9009e0880040805f770004208044080099b0125988022d4be0c003897b3dc003a0802a5f0505b0800e0806a69000c6481c20272f000b20800d5501665c81b2ad01f8012a085b7710000fc80620803df3044390810e082265d0000dc8016,
  0x532a40038080acbd008fa480286b6424014008000fb19e6c4864603ad8800727c47fc006608013f90034f88002077e7c0046080dcb50028688050080135d01005880580800065274db8804e080279d01e4a4802c080759d00b16480780800883003f74800a080292300120080060a1e90f00000c800e08059570020c8802a080034700598c8004207b34000cb4279c00481bb88c0020080894500205c807ec33db80004086212f00003080ba081c4dd0008348036020790003c0806bbd000948804202f364000e0825c430000b88120080032b04c6888024041530000c27f538004608003350fc77480120a8df8001e0801e4d015cb48086ae980000a6d5930c04fa45ddc001ec080e36300134880a0080b6b3001d288038aed5f80052270ffc00ba0800f071025a0801808003f1003f30801233fb94008c0cad8c00160800833034f3880121ac91c000c,
  0x800833040df4801404de6c004808003a18278648012031f9000a222bb2c00280802b330047f4802608009f54689b0804c70bee80032689344001207a9f000123b95fc005a0806a07006ab880340857d67000030832608039dd00048480a008024bb080ff481a60801d950d7de8801c8e5b40005c038248003008a98c70000b88072542f9c010e20bd3801ec080018501ea90802808dd80001408352df0003c880280800e71063ca880b40802da102c1608036080060d00d35c802408000d30428ac80240804c0f002db4809e0810ca9000178805208002dd9fc66c80540801a2d00c7d480ba0804eaf0026e8821272617c0070766af4013408006f101f66c800402379c0050080b5690066c4809a08086410007208140131360000c04c9780004080f88d003cc080500802b55000da080300a3cc0002a026d1c004c080059f009a748012069bd0002c4a58980082,
  0x5ab280086080047f791a5c803c080263f016a5c806608030710054b880062815cc003a080977f0002e880660809faf0008ac801e080a9bb0002d0803208005ab0039bc800c08020e3000944801c08000b309ae8480660801e2f0704d0805a105684004277f988002a0800b1b010554801203dc80006e080a3e500046c858208033250054e080ca0805a1f000564800c0802f09009924802a2dbca0006e0800bf500162481180802231022fd4808a0801085081480808a04527c017401bb6400260300980016086ba9700009c80300800be1001734800e043a900024080b179000758800ac2973c000e02de7800960800b3f002534802e080009508002590dbe71005024a270005808013c30090c08032208c84002a08001b106bcd880521684a4013208000e5044580844608006b900c8fc821427246c008a08003df57ef88801e7c983c00ba0813cbb00163880480800e5d504df8805008044c90098088076,
  0x800577007eb4800c080296502d6cc80184d65ec000e08013492abf00803408004b14db9f883b458cbf0053c3caa480010080001f0d6e18801e80db7c002649009000700801741023f10802c0adac8004208055b100b74c803c0277dc001e08000e929cda08010025080003008005cb01e660800608004eb080050b0052150024080127900c3b4805c080a69100d49c802a0803ab70083c0802804b3f0002c0800dc9044648802a08011694a4124807208e65b700002080420800419003e6c8036027050000408006df0038588068080d459000128802a440e9c00180800e272c4484800a02e380000c08005810f1c988066080bb91009b04806001f2cc001a0800b6501b548806c0801a2d0701308012054a9c001c0800683004fbc805008067ab00f8b4812c02c3b4033608000df0351108094937b4803442699200082082f441000354800e0800167440440800a08058c7002424805007af5c0082,
  0x420224025e04776800fc08002ef00b9f0800a0800337080052f00fb7d00ae08037f301a820807e080028d0800557013345004808009ad00a41c8060080045d628794805c0801ba7000ba4804e0800d8700740080be1228bc01dc90a5dc005a0283a801f03a7028001e08668510000b48012260658005647cf1400d011708400080431d4001608001af0b475080022099ec002408004090f3cdc81a80e777401640800cb500260c804610d6a0002608007574d4d64800641925800280800b7b013fc8804e0800c913d1304830e22df0001ae14bf14002c080a1ad007054805e241fb000300801ff306ab30806e080158f0079f480ee080d5c100631881c40803623000910802a080b28b00022c80060ecc3000163d3ca4006c0804a1d0322ec80ce0805e2d013730802ea62534000e8ede58004c08042b5006360805c01ae4800a808011f500ca58803457e8500006,
  0x61ef0000603291c007408071d10006ac807ca57c440024080018d02aeac80bc0807255001384801c08008ef078b7c80621ebd98008e0800095053c64802a5e6518001201ebf400480b7414003c0820a250001d4804e0ee6b00008072d000024b96b18003c08467db000340800608115ff00017c800a08000670367e0802a03a0a40048080033b042eac801208018d100475880500804423000968800a0803ad50007d4808408006470b0b148042a457b8000c5a8940027c18c6180150080848300766880c8030d58004c022b00014a0866e5300003c803c08236410000b481e20801993003eb0804209abac000c0811bc7003e44803408148630029c481a00801e2f003fbc805e08736370000308020080ece7004f70800a59bf4400440801af305c7dc800a27e040009e080135d04e46c80900803b7b04d08c804254b1e00012090ef5b00001c80640800373022f448158,
  0x8000bf080041b0680fd011e03a2f0004ec84b4c0020080052700b28480821d817000125e4c940018080136d00e8a480020800c6d7f853880100fceb8003008003c705cce8802c098ba000120b377c003a947d7800a20800481006324813473e0a40118556bb401880839a610000648094078c2400b601f568002216f23c003208006111eda6083760981fc008401ad54000c080010f14883c802c080024b05414c803408011d1021b4c800808004cd00da7480ea08453a10004f08046085bf2100009c807a08032e900f130801004d850004808072d9000480803208012cd02aab4804c10f1dc00604056e4022408015cd2fefe4817e1bc180006e023d1c004e08240d900008880943f3ea0005008051230337c08094613ab8000e74c3fc0010080698300033c801a080030103e4c882f41cdcc000ae08212db0010dc800408016af0101048036,
  0x8002e70358a0800a0800d2b078ffc802001b094008e080a5e30009f080200805d3d003370801c08009a301fc388032080e4550033148060080774b011f2c80fa1bf4200006080321d00726c80c80843ac00120800a6f02392085880804d05003fb0825204ada400100800581003d74804a02c57800301ab7d80018088ee7900005880460800761004f2c80246d7f7c00c80a36c4008e080f137005658803c2286300024300078002c071170001608007b5001dac80380803cdf001f7c803c0804a3900157c803411172c0066146f88000602b0d400200801d4b006b2c800abe32a8002408060650013e0801e019fec000c080042700486c804e080a90700cc90801808006170510c080442d732800463bf6dc001e08002f9043ad080180c3fc00042347d6c0012080504500a87880900803c170050b880605af1380048055ed80098c383080246,
  0x8053b9000978809206508400ae0242a806480800a85035a9880de080067f00b2f4801008168c500135c80060800e21050a6080142a4d08002e0800a6f001a7c807a08052e50009f8801c07fcb0001e35b61400480f93cc002ab82d50001208dc8dd0000248060080074f00c054800208011832594c8817a0cd10c000a542b20007a03acdc0004041f1c00560800101080011b14d369005a08026ad0009ec800a08201770000f0801209b751d00000c800605724000968ff574000608000830742988030080229100469881c808001cf1a5968800e080b71d009d248042080b5fd000188807c019f8001800800f25427f80808a0800ac100e574808a0801d3f00202882e821421802d60800223029c64801401f60c002e0800119080074b00de1900380a8e08003409bb800006080c6850058bc801a09217a700004080240809d2700edf8801808006df0025d8803a080035900447c800c08007d314c3f4800e,
  0x2000005b83bd88002076e5c00b4080204d000b7481180dd99406b0080335b0012bc81ea446b3800248399100032080811d009a4c802208006c5347a78802408013f30010e0800802b010007008000970b08b0807808072cd007f808044033908003602c78c001c0868dfb00003c803c227a540008096a6ab00001c8006494740001c080674500172880381059f8006008007270c75088024081a4530007d0806401dbc8006c3a9230003808176ad002000800a080003b0ffa5c804e01b2700030b570700098080473500f2c081960800c5b21105c8542398dd001d201d9ac00121454b80048ab9528004413733000340803457004e48806202a4c40022081292f0000c0801e03ea2400325f5c6000120a3f84007208077c50009e8800a03128400629bef4000340800db73b9dd8801e080931900018c80560820039000af080ac,
  0x7e32c000a08010c945561080620803b3900049c805e0800a6f2e65f0806e290a3400061ae9d80018354458000a080dc9d000174800e08043bd00108880f645a10c01840808447000bc4826409966c03c80e7cf4003008004cf002e54801808034c900637c802408000c50283ac800a0802fab002490800808000b3080033b01b5c100be10000612df9e48006207be800cc8965e0000ecf50ec00602a4f64000461ac1c00500810f5b000d24806a0807a1500832880381a2028008808003c700ceb88012080c77f000bac80aa0800557006e3083305fa6b003c60800ab501582481028446600004087473d000048805c0803139007d2080b246275c003008021f102423480080808e25000ac480961f4ae0004c049968001e5fad8c001808007451634ac80060215d00026080649f000fac801e08007790e631880340803ed7030c608024080014b0167888018cb3c280060,
  0x8005db2126f48138019f5c02f02fc35c005e1cd160001427b4e800360801c8b054914804c48dca4006608001330412f8800203b35c02dc356b2400d20800167080023300bb29009c035cf0001c0802af1004938800e0800c076b881c80e8086260500006c802c8b51fc0048080179f0eb834804609f678008008001c908004d500d889004602a744000627576000122258c40006191cd00006282b9400920800283229c00800a0800f431fd1b4808a220818010e080550700048c84080a800c01ec08035b701038c80a8080202905bc5c800e0803d9d000428815014be28000c0d1170000c1000049264298805801a5f800440231e000369ada040018a25f14002408008ad0022048012020228000c081138100044080606fa180002a0425ec003418e0f4004a0800935001ab08106b23af4001809321c0008,
  0xc9a6e0006c080b9390001f8800208045ef0005fc8028088797f000054803c0800f4d02676c807208027c507e948804208000ad017814803803929c00ac0bfde40030095754009e096f80d000010801e2542f4005e080011508001d30198d9001e08004bd002fc480082af9a40070082814d00026480240801f0d041d24802ab420d0004808e6167000060807e08000bf04cf8c80660800265080030101b559013ed05d4401260802b970216f081108efab0006a08003591287fc80fc020e5c01640b73789000004821663fe90001e15f88c0088096986b00000c804a141850004e080f8401ce234748003043e248003401abb000380800a21001c6080400206a00060d1e620003672896400081e03ac00042000007455ff4804205caa8013ed23b7c0032080163d00383880f40802e2d0016b08174080267b0bc388801e08fcc40036039180002a,
  0x8070f9005608800c080006b04e9d080d6080580d002d24802428000059c65c4803e021a000244419e6800fc0800083285a808008499370003a0c83ac003c080102b001824800e0800b570b59b8803c08004d500adb0847a038dec002a0800ed55357a8800c69e2d000f61906f4001c08159950007a4808408002690800287017f350018080013907e1748078080083315c684800e08018d1014af8805201d31c001e080001709ba78802c07e490001e42b1a4003a046a4001a0ab2b0002040208d80028130f9800123b94b40060a8d83c0048081dd8b0007448032033310001608053230033b48026028898020a080dfa300545c843808025f9003c74800a1092c000a20800b2d0018cc80240800f4f0a65cc80144938ec000408008f9009b348006c65778002a2ff43c00140751e400300f8d04013e081c80b0000e0808e07056c0072,
  0x80c551000ce4802003995c004c080103f06045c801a080076d05ef00807cc9d068012c08003f102697080de08002dd00fb7c802c516194004e0ba50000300809a7f00bea084780804717000930810e88959c00b434d8bc004a44c7e800042679f00002080b2fd00061c803608b13fd00002080046174a800140a57700066210164003a08047710062d080d41c1b58005e08025f70071f480c80804751047d34802a15c278005a650eb40034caec3c007887c2dc00d80800515069414801a08026dd061e088012269f14002a622900004e3dc3dc005a0811c3f000170800c0806917008ff880600aea8800a808000e308001c10461f9009a08133810004448302033b50016031f8900086417d2400420800125035000804008003ad253380802c0801e6d001da8803a0801b6502e2fc800e08002950c28e8808808009712428688036080763d0007d4804a,
  0x80195b00375080aa0832e490003d48052084018005a25965c003e080303701e6c880f0080139105fc18802408000b3172dc0819e096854002208003c70caa408054081ee89000408803e0806ebd0012f48268081ddd100030c806210de18002201d06401561075080146059dbc00a094a6c400c80802e930044fc80e404d1dc00485ce57c0016080b569009378802a093e94005a0800a2104cf50801a080008b03bd94805213c4880074080017f08002bd01b951000a02747400380b8e5fb00000480cc080316d008ca4816c080179f049e54809e0265c0011208148af0001748018044b8c0014080035f0048d4801886da54006c09d1d400720b0ae8006c080003b8a6e00801c0800407028ed880a2080a31f001c2c806008041ab008dfc8032080560f008ae080702b9080010e0800bc310e30c800c0801d7b01130480200800a31015a4c8078084e31100005c80060801c090183d08082,
  0x46db8004e7cbda400380f79640064106e3c005a08007cf09d2f0809808447dd0000a0805a5b165c003a096c180014080a4570050908006094e2c00820803af30005408018091b3003d40ffd58025eb7f07400e41edf04003a04d670008408001af0176e8801a8ca19c00160800287006a68800c8670f0006c056298001e080d5b500675c802a080124103bd7880ec0809b630038f08082062ea4012808077a70003bc807e080015d2a3e608096b808bc00b81652340036086e8d50000a8800c0800cc712714080361b956400960c72a8000e0809e6f00066480180808fd50026e4800a0a28e800120807a7d0003fc800e149e1800120802c6905e15c813c26d1ec016832ba64022a2a6998030a080085107ec0c8032309fd00012a548340022530b08000c0800ed5026a3080120e19fc004e,
  0x812f9b0003848036080004f056808802c08113000040808acd0102a8800c0856e450000308008081ab8b0001608048080043f042cd0800a554f1c0068469864019e0803d0302b79080120aa3fc0028080014b080018d0f2bd500ae1a6a60001837851000143005d80028438d6800600d0a28001e0a27d40050878b540012083b89700032880d0080047f22a628805c03c26000340816147000c48800e08d3ed3000034807c04f1f4059c064c9c001011fbec0042083cfa3000078802a0805c510004a48012080022d0089d0803e13f5d4000c0803e29000be4800a08024d904bd688036289314000608001a501a0d0801e08003051e37bc804e08142db0011b8812c0814ee500060080c808043f9000d108012c2f114002a08009fd003448801c08000fb0120c080443d5778002a11d94c00acbd669c000839f4f4003a340b18008608004630035248052,
  0x8006f7509498805e080035903c72c812202c828008a0818aa3001de4837275c280052606c7d4000608001b7234a08800c0800e2f0022b0802a08003c7107394801a59c61800460801ae3007284800608020b9000ed0801a080696b000e24803a0eb1580050186608000c22c090003c080cd1500138880480800337062b18800c07f0f000100211b000fc08d0f810000188074080944b00739080341ad67800440806053007d8080dc0804d95000f18801a0801d35001924813c08011fb04c194802a090d02f000048800602f7b4001e0800029080067f0c2e81001408015170162f880ca96bcac003064ef6c000e8b55a8005a08023830015d4802e08001af00f0d8810a0448b40054019cac00280800191011a3c809208018490012f884ae0e834400980806317001c9c8022080468100067881040ef6b000642638f8001e179fac00b408015b5146d84802008036d104f1b48118,
  0x31bfc0032609b084013608016b50b34d8829435772000260821a63000e8c8046080152b09c4f880025af2ec006a08003710d98f080140812ce50000c880540895f09000020803c0800a1f6f6fe880300608a8001008073c90001f8800e08093dd00032c808e724410001a08001c935ab24802a0889ff90000388052081067500141c80c62def5800263796dc00a2080be7f00024880840815c2300056080e299b4fc002008006a1006d8484da62954802200ad7180164081860001c01b13800120840fff00003c80540800e2703dac480602095a400481d45040014080014b080059502581d001609594b1000018800808114dd002db88034080004320460080860801229004c6c800c02312c003c0e61a4000a0202b000c0080099b0c2a308030080422f001770806808000e3080015b03f921000408088610032888006dbce4c0026060c400010080285b01c920808408000f10360d88050,
  0xc74f801201326080184080062f042b4084b2080013301192c801e01fd60002a0814c110036dc802811325c00840a4f34002ca20ee4001e0814e1b0025a0800a08006c5651e948018080ac9d00017480980856fa50000348022c00d08002c40b610002a07e7dc002205716801043e663000160914b9300003c806608d0d6500004880780800bfb091c9880aa6b3df40178100003d6d2e7c8002b6cd800070748860008ab0fe14016a0805d4f01251883468e308c020c0800133080028d043b4d001c080260b0022a48012608f8800123390cc007497db34000608004a3290ea0806c23d3c80004070d4000bc08014e7013ee880160809535002154802068c81c009609ef371000010801c08002814d01d880088d6788003408000076c000080380800e57002d1080a60811543003924807208060bb019c2080f20801a3f00436c81d8080085109585c8006,
  0x8002dd46f2a480180835ed9000214800c558a7c003a08ad87b0000a8807e02dffc003e08093c701004082d008008330434e0830a080a0ab00183c804208022e10cf7988042da910c0012080092f0062a0802c086cad50000b88028080582b001f98803802b50800040818f49000cc080262c6c6c008a977ce0004208026b300073c805891ec0c000c081f0390003b4804a062b000160080230300c6c0800c0805cc300028880560801c0900524c80b40635b4000a08227a700060080b002476000eeb3979c00ec0806803008e9c82d0080020b080028d019355019202316801801d8888001c088a2d500003080200804b1f00899080280802c930710a0801208007610053dc8060080240b000c3c8042033558001e081182700024c80360810823005430805c566558001261ca44008485f91c000a08009f7002d7881020800409080062300597d012e01af1800460802345000ce4808409015c006e,
  0x4220c00e40800dfd00d09c814208024b5072ee8805c314420000a079fbc03da0b2e2801440800e5911e9708046080015d6df8cc80b6080089b0032f8802205de640014080354100cd34802256e878004e19376400660801da702a180800c5f611800260846efd000274802e08000c50381c0804a0ed6c4003408790ab0000fc800694cfc80032080637700373c80c025e28c00fc08066b9002bcc801e0800277022ae080400ccae0014a02b4ac03380800a613f209c81c03d5c8401b0b90bec010e04b4e0006e0883e1b00011c80302f6674005e080018d03d27880140805dc10044008060080095f0ba2c0802801ee10003c087a851000168802a3b520c000c040104000e0801ad501ae70800a01d244002006ba94006c090e48b00001c80540804e6700fcc4809c0800d55399c148028100001f2a5994806e05d9e800460801dc508418c835c,
  0x948f3d00003880a60490d401100424fc02b00803cc70016448134086c9d70001ac802808077810101c4807eac822800241b2010001e15453c000e0890a4f000038800602a79c001c6790ec001a0a08e00018080132701817080102037f0000e0800115295f3c803608002770b06188070156ee80074080006b03b60081e4359748001204d1cc002452190400380808e6300aa6c80ae02cc000052080041b0daebc82a235655803b40a1d9d30000108058080009d02b200802a080044f04308c801a080008b03b608802a47b724018a080454900729080362bfcec0018080082153004c801e0966891000018800c08000ef0376208030063fc000e407ec480062080027705f9bc809601ab48001604572c00020801cf907fcb8802807b738005a12a10400081c5494004e0800241007f288016086844008abf70780002,
  0x78c1ec002423832c00121a860800240af080004208000950ee6748012124218003e0905575000014805a0800a6100eee88004b071200012023bd40002080985100f2c880402b32180084290c70006808f6b1d00002080060801a69128c0c804009dadaf00000c802678fd78003a080031d00909c80023be0f0000acfc174001e08009fd7e04808066161de40078086362b000054801e01ad7800ce0213f405e0087c5d100002480320a7a1ef0000088220082574100109880060997da900000c8012790d28003213582c000c0805cc900b03c80280809cfd00122480720c23b8005c1e9b5000340800c5f27622880740800b2dae96a080240231f8004c08004194a394080140807bf100c8788076080082305af6c80ce0825367000070801c080022d06ec88801e83c76c005002f44400122c0df800360993a8d00001c81dec079b0023c,
  0x9746a100001c80103c447c004808019b500a4c4800c0809cf1000ffc801201fef0000c0800a9901f2a880327dfe6c00160c0b58006e184dfc001c01da840026030548005a080281b00076c80820810e890002d08126080109d0046a481dc07943c0246d150c0006cb22a78000a080235906dca4819a081dd0500046082a621fc1c00e808001b102187c802c080144d02965480580803b89002a3c8038088401f00002c80280801c811d5b9c8006080016f00b5b0801888ed80003c0ee51800140879b59000020800a080151f0064a48068080279d00070c801008009ef004d3480326327880004080011501c5f0805a0912b59000024800208001cd0430e880e40809e0b00169085fa08d0c4022e0809d9700032080d09606000002080380b00242c80520800b9b0846a8803221125c0024b10bec001608004fd015180800c088f98009c08008056eed708036a376640048,
  0x800a7b0049708028080009501b6c080360b62bc003c10559400300801df500590480120aa6b8001e0b520c00660801f5101a5b0804e080023302952c80680800acf5f1e6c8040137dcc0410080078d032fec80f00e152400fc0b20fc000a5c08c8002a080824901068c803c08021d7034944800808003f527d9f4802278ac6800860807aed00d1e480280a665c00fc0c2c7c0054537aec00720800313012e88806808006118468788016080ae8f004734800e080f6610001c0802208087a900141c80140801c19000df480060805f95025ce8800c08006657e7f70804008000bf05ac908008083fb7700016080d03abd8000a80818ce300009083546ffc4804f8a940880002080093528f8f4801801a744002408032c9003404803008037490082ac80461100100032086f1bb0000bc801e020e1000240754a800b40801eef00272080040800a93c7b6d8805c02b4e00012,
  0x8cabef00001880de1d861400380801253014d5c80840803ec30006ec81de08013910054d8802c080022d03ca308024416c98002208729bf0001d48030080e6950002dc85b2183300001408006d3023708801208013df14ec0c8034acb3540014038a7c001e080013926bad88058178c68000e080c5fb00013c80306efdac001831b04c007c708ad4001a041f2000580284d00038080089f012a4080160817a8b000b7c800c080116f001ac480600b61b4005a08052ff004ed8812e37038403d817685401980f545c01f25432d800305172f8004008019b10642188030080540d004e48804e0f64440078350fc4001888989c0066081c8bf00042080686aedd0000a080014b0ba1ec802a080178d0133f880500865fc90000c88052080150b0482ac801a08000a7024610811e080016f016dac81520800d1f029b9080e407b278005411a32001c8,
  0x8002a50150308002176ca4000c122f7400a001b35400300d3284002a08001370156608012080007108000b312573d02480803ebf0231c482ee08003ad1f7ef0828808002d701490080d01096e00048080025939c93080260800aed002954800a08009d9c1de508018080007f02ed4080c6137904008a039c60006e080151f001cfc80284187dc00540802ecd000bc480620803ad5001358801e0479ec000a085f189000138802ada8adc000e08261fd0001a88066082443900008c800a157ae800082fd788039a0800b5d01287c8054083f85f00006c8008080360500c82c84cc080005343af94806c08019db002874805c080132700779c80a20de700000605c8e40006022a780036080061f077a648006bb5dd00022080076d0abce48002d574d80052177234001a8df0d000160802429121e84808425509c001e0385200074189448000a0ada540126,
  0x807a05008c38801e183ab4002808059f30041f4803809b944007e08001b118fa10802a80f2cc001c03d374008cd1699c014208049370026b88288d8d3f80180019e48001815b3b8002a082cbc0032b833f0005e2b52c40032c754d00018080142105de60801808018c1003fb0807818a94000840800b1b0166288018080763f0002c8800c081b11f0009b080960800e1d0d5a8480700b7cfc0098254bfc001008004c7a00e9c802a0808281015fc0802608001bb08002cf02e52d00483b89fc00de1ee52801e408063b3016e6082cc03c6f8005e2245ec021c080ec5d00066c81049f4ea4001819eacc00060800199010750802e0800269010c448038080f9b9001c848046080006b0253c880500809da50032c880be2d0f3c0002028448000cd7240000900420a0007243057c0006082b8710000d08070080004907b9308030,
  0x800959041034803608101bf00055880240800a9310a6a0801e08004550800503009fcd0072071580000808031ed028cd08030080094f005330804208018d103862c803a080357b06058880aa0803821000454800a279450002418b238003608035bd02bf4480260802bfd006b30801218a96c001008017410402fc8012080a6b500220880020806d6100050c804088e0540036080460902e66880b6c9c69406b40840ceb0002448072024ce00252080b0bf009a04800a0805d0b0003a880240434a000300801a0500114080421712dc000e080155f002020801e080281300075480420821e2f0001a08016080349101011c800207055000a608055b1000f0c800c080914f010af4802a475b78002ad6e0e400120800c730118808020080006102d040803c08003b300b40880280815af1000108806008000a706ac9880960248c4003e080164f000fd0802e0c6fb400d2081eafd00009081c208bc1e500006c811a45e1d80008,
  0x8003df0148a4801209217ab000048805c080014b01ce7080d201c8dc0096080007f07ff0080125a4274000c05f11c004c0864db70000b480020806f79003428801c080307d004470802008004d5003e50805a0802773068eb4803c080017500a81480604fd54c00284e0654009604a14800aa22eb540022027d50001a080069d057df480240839be700014c80c60804adb0013788030080035f02f968803c8428d0001808bb1270000208046080049300417c8186093bbb100001880ce024e14002a0800133043d38801e0800ac106c2bc81c80c1f85b00000480661eb180007208024d90017cc802eab48c00084084480d000318806008008db0090a8800e10d8dc00c408003a1009264800603742800260342bc011808003fb333d5c8074025f6400f0080f6050006ec81cc0d9cbc00b6100001d38d38082580804c0f002530824408002ab00d188815804ae18000a104e8c0018,
  0x2a2664008430446403b406d704006c08556870000cc833008540e50000cc806c4759d400024d1f10005808001c90344a0803812e5f000c01e9970001e080094d13162c80e8080023b11154c80d208001670a5c00802a080f8ef000c8480265cd560001c080003d080016f2d8689000808001fd9cc338803c0804325000fe08054084440500047880240854a2d0002f08006080b9b70001c4806008046390022c480402028cc00f0087a7e300009c827008006f107f8cc804a86d910006a0806fcb0035c4807a0307780252610664010e3a0ac800c61acc9c00e2080018d0e5908800e742e0400060803a4b04cc3080180801795012820802a68146400100ed24c001458852c0004080068518cf84811c21688c000c080463300148c80640800d3f0453e4804838af0c00ba1ea020005408003131a2c088174080163900513081863fcffc04b60800b2303df688036,
  0x80614b00af2c800e02fa98007e4eeb540042080005903fa4880040800071080008904f8f1008c0c2f78001e1f16cc00180f15ac006404c41c001402bae4000a11a5b8001408205c30002c0802a02209c005808008e10190bc8078094a1bb000024801401ae6c0018080161300f1fc8028119ba4013436d68402ce3e45a0000e5b561400f09e55ec001208001df01400085580813d510000d0801e027d04004008415c900033c803008066eb000b04804e08002c5796b78800608013f904cfec801a080013949a8b8800a097af4004e080079f00736880960800a99002d6c800208000d303987880345ef2300014087f17b000058800a2c1714003c08004ff1bde0c80140800469020714801c0805cbd00ae24802c0803cc70600d480ba0813e8f000190800a1303bc0090080118d16df7c801a080003b080006504a03900340811bc30004e0809c08000df121878801a63c17c0010,
  0xb6c0a00038604570000608016550384dc801e080008ba8ca28801608001c90872ac80445e4f8400121573300064085a9eb00022880b602e234003408018a703cc3c8044450b1400400800269282fcc80440811f8d00082480ee0810d53000618856c289610002e0800f470099cc81bc136944003e0803565004420801e08069970033f48034025dac00380387dc0006080016708001f703e0c1004208084cd0067fc8048662c44006401f80c001a08010af021fd080360804e9b017254806406294c0030178284003e0801a89005120802a08009c700452c80300a196c001e08007f700f010800608034ff001424802e4906c8006c080d3550007b080145e54b8003010c228002a172d74006413d42401f2038a18028a497b7c00d60800251014ce8836c129210010e0803ae50125ac803c10de5c002a0816d3f0000d88014082c26f0004c08016,
  0x69e184001a082af7700075880d208003a1010f54837e080177b07b5088120070d6800343046b00030080046309fbd0800608005fb0036fc803e4d6e58001e0c432400645d71f4004408037df006a0c802e08000c5080017b14d7e1000e469d24002e080078b0021d880120805293004404801e08006ad182e988048080107b1f46e8803602658c0066080e363003c00803c130308004a080134936d62480c4080188f0581c481f84c5b04004a08018fd0596688052692a6c00201deeac004208008f500638080a0080024104e540832003040003220821c5300021c80729f6858007e1d946c00144c651c001e080007108001a30247e9000c14f020006a03a80c0032080560b0039c8806608018e52438e4800a0801a6904e9a8800c01f35000320808ce9006de4802e08019310036f0800e08837c700007480240813b2b000a248006c11800004e19968400960801933001c28804c,
  0x800a39168c4080360bac30900000480fa381ea0001e08001c16691d4833e0800bcb0bbe2880300805ba3000b6882981fba3801fe082fad10004bc8038080010d97497480400811b15000894802c41ef3c01146acacc0096985d80000408019c7001938801e06422400480806dc3000a8c805008003f100498480d0080052770ee1c80ea100011912f73880080800dd5018e98801802ae380018d2e528004c08017f3008fd08044080591700ba988178715218005c08169b10012208052095ce6900000c82f4096a08300000c826408001c104464c80ea153ca8003008006b90041b8804208000c5b9cb2c80380370ac0012a859c0000a082188f00009c803008038e304f164800c08001d30db59480385a370400180800bf56bc284806a08661e10000c0801403ccb8000c08039af01ce8080663c608c0010083c71b000114804a0dae000384c2de08002a08002b30420d4809605c1080046,
  0xfa02800824d45f400080fe23c002e0eca48000e09c42400466a89f0015e0801843002fb4813008000111274ac80e620bb58000a0801aad00252c80020801e950b3230800a255bdc000e5078200064080110502de288042074f1c01640822027000424801c081ff390000cc820c4ce93400ca08001611b39188018080463300394880922f70d400d0064fec01f2080bb690004b0801819ab2000500800b9b0019c080240811525000988806451d650009e09031400480804a4100240480184c382c001c08007f7004734803e080d5c1000f8082c40d7f9802aa0800e590f123c80e002aa24002e08000ad08000c11465c90038154c58006c08adcf9000040804808336310005f0803008044fb010190805e0801d7101f1c4815c08070c700030c80360877ca7000030800e0fa8a4003455b5f4002a1e6c780020225ff800900800ffb00e0a8803c,
  0x1783d0007e080061145e3cc816805bb4400ae081f2dd000fb8814808063c50195d8821215c77c011a3fa4600040080007f0241e080a40800c310029d88034084eca700027080363ced0c005408444d1000084805022d294002e08007d303b5e08086032cd4008a08001330800329031241000408009e3036888803c08002ef0a5840801e607d1c007e08005cb02b638801403bba0008414b708001608003770ba2c48054080017b044364807208051890098a081ce08001cd01f3a4813201de20001e019e9c000e080298f05de188078080150b03f1188058080031d3da4a8804e08013ed00201c803ccf1a3402fc0801c8b00130c804e29e600026a08003c785ecc4803008ad72900004c80220899685000018800608000df04c26c803208019db033ae8807e085080100002c800a2e2288001a080044500940c80122df010002a538acc001c0809c2b0091a4809c08013431a9d6c813e0800061af88108224,
  0x71f33400ba08032b3064ab883c0205278023008009770e3948808a0c5a331000004815c0803c1704cdec807208016c3199018801c2beba0004e0800095076674804a0808803000a1080040312a8003e08082850014b4801c080939500447c804a080042500ae20803c08005db2a5618801e08007e101d3148016026b8000ae08060e9001ecc806e08028130506988024621800004c081ab430007f8803e0578ec0006080013708005cb016fa1000473f1e800920a7a7c018a0800241ac662083fe0e93fc0022239520000c08013eb001c98801e0cd6a400182e93a400747356a400300fe87c000404a73c00125ca738001806fbb801320800b5700b2d480180801073013a64800e1700080064253d40003607fbb400d203993000e65151c40012080ceed004c40800c958f18000c0dd99000281e15c0009e0800b15048104802a,
  0x8013ff0564388060055538005e08009e3007d4c81fa0801d750009f880c41a6ee0018e0800c730083d4813608017cb018be8815e080425b00dff4802e084389d0000c080080800e090011b08006081bd1b000ae480103e0b2c00080597c4001604cbd8003808157a900129881062b72140062080ca5500647880300333b8001608032170040ec801801c22400182f3a9c00d49cd90c0016270af800029083fc000a150c30033e0800bc30385248424080177701a2ec80181937c4001880bcd40002158af800c401f68000b6032b2400fa8a8ee0001e080675b0013a4800208058a9005ce0800408000fb90f5e8805c73ee20000c08183bb000d8880284227d800264e2924001e080055700b95080a827efe0001608000e3092a54802a2746e0002a080036d006f0c80261efbc000e808003d179ebd0801814304000d2,
  0x46c160001808064f100c950801c0823b8d000078809608271cf0000b4803608a0600122080443b016ebc80460800c73011f708026080095508e5dc802a083f86900053081e608003fb04d9cc80fa080040f00f870807808002f559f4c080440800a6f357158811808021b50034c8804a375b9c005813536c004475b26c0018084b6fd000034804c08025ab00870c8002080079f5e2ef0803c08a14cb000028808e08115f9004c5c83660800bdd08ed10800c0801ba7003ac883420800d6900129c8032080205f001030800408e77b5000018808c080070901c9f0804208094a500104c80c007759c0078081fc1500017c801e4153c0003c08009c700c2388058080834d0015a8803e08047cb002fbc80180bc0731000004800a0801f010380888024654ff000684be6c00046080144d2d38648062080189b00095080060960f40016080033b0120488002080032b05ea14807608ce471000078800e5c72ec007c080202900294c802a4565a00044,
  0xdaa94004c02e2fc003208001a303f1888012080e7c500079c801008010c100471c80120901e0001206606c0020022c84000a8e207800a808001010f3d68800232b3040058087634b00012c8014080028d08002ef03febd009a08004090c1a8880241b8dc0001801cfb00012080115f003ccc803005b2fc001e08010f1101fd080660c8c34006c080000d5dd4648030080050338f7cc800c080f8b700012c80a80803d9100126c800608011c5002d18801e08003b9066624800e01b500002e0814add00216c80ba080004f0800097c981f10090066930004e080034700555c8134080065b011954804008005172a3e1c80680555d4026e08004d589d5a0817a08002d7080079f005095003c0b90ac007a15dd8000040832080036080d1bd0074c480027d11580036044d6400720802fd1087338808e0803c9702097c80500800607020f6c80126bbaa8007e3148dc00280801ca50113f48356,
  0x8009a302eba8800208044ab032c8c80280bac6c0006080015102c9b8804821f8b80032085e90d00008c8070c579e400ba0229b000022e6904005a0808021000de8801e10f48c003409ed91300000c8024080c9eb00255c80d467e274002a080138b1801d08184080000b240a68806e02cbdc021602a3e00042081853b0002448004080132d000f848012049470003e653fbc00102abd54002a08009e3059e8080260d45e4049208017230014f0809614ad34012608003d10079d8804608000f101d19c800608001b7009600802a03b304003c0801feb003504809c02daa4001a01ceb80004080cde70078c0800c020148002016d408002808011630df1588066411f24006208037450026a883120804d590017e4829a25b8f0008808017d5007da0805c0802d61008c68800a0801f0f14d06c802a080004f08000c5073801006c080321d00b028801e080020909938480d4,
  0x8029ed00d9748006080035b00d8d8802c7364e0001008026dd000600803cc95268008601dc8c00520800815006b58801e01bc9c00c6238b30001808009250af9e080060801cb5092274800e02f7f8000c08045af008620802e080016f0800175050fdd008a8aacb0004204ce2400120803571080b688026081d6b7001324800408012c11fd34c806c083953300005481320814f95000fd8809219593400226160b00006105264003cd39ee4003c080e4af0002c48032080c4cf004430801e08000c5029e0c806a08009f75f83e0803c057828003e0802d3b01979c80a0ba6b04008a9d69080288080061701c698805408000b506aaa08050080565f000380808408042230024988012231b24000a409140002402572800207eb3c8002a686a1c001c1bbcdc0080054acc0036080383302c8c083180a3efa500001081f85b26e001ea0816c7b000624802a,
  0x8037a3000a08804eb2335c000808035bf07a954800c027f5c00060807b3b00c398800a0800c0b077184802a01e96000200805323015e60804e49aaac001609197fd000018802408002d7155bb0806e019f6c00420802eb1006670815008002ab19753082bc080694f0002588018080067f501138806e2d0874003608792a300002080fc080017f02096883425a6ca400040802b6d0052a480020802f27038608803c08083ff0082a080040800a9f001b788024080038f013470800c3ac3c80044ba6350002aa1a8bc00701d6fc40024128ff4000808038cf005c24807e15a8b8004c080004927c8108108330840008c0b7118006a0800e8f08ab4c80301b0d5c0284575464036c080a26b0038d4801e0800fb3035068802208003c7143c7c805a1972e000b008000df023d808324080cfb3000248800a0c94bc0008081190b00094c80280801b23010f2c806e08004ff00372880b2,
  0x8045a3014100807208010f100435c8002080175d00a3e880be1989e40080080f0a300039487320804faf005a28805808027c1064098800208013df08389c801c080154133c954800e09262e70000108012080e2d9000104803608014bd00e3e080280800757404cd080080800493008b40800a0802bf90005f4800c01c59c00182cdd5c00060800655c3aff8804e08003cb07ee1c806e7cbd6000460816a750001ec80140800f0b695594803a080014b08001f30213190020081f7ad000088803a39ba84001e080016f04c158807a0800bdd007564803408004e1015a14800e059c30000409fa0800e608001d3080094f007965001c0809e17000564804408078530098cc80280802011016104801e0800251080028d0279f1023a080084100329480cc0813d93003c9c847433789c01028b8cd8002c0800175046720804e22163c0058080476f0078b48008216554001e076aa8002e310a9400aa06e5d80028039348001a080051b12a264805e,
  0x80cf370004b0806e0808bfd002d64803a080008902c7008264080002f080012509b4d900540e2110002c086d58b00003880427b7ea4000a08002f51a0a60801a0370b4002a187f28006c08000470800061226b41003c0f2468002808004e1010068804e080061f0fa6448002080003b03d1088048082c6830008f88060080388f02af28814e075f54003e0806217001c30808a084496b00016c80c68982d0007807b160020a0800c110e2ba481560806e950040a0804c0815695000708800c0f3810004213368c002a0801fa500b0b880209962d802460804627014c5c800a080904f006ee8807ebff5a4006608003fd2bcfb08078080856f000c00800609a2b4002c0813951001544806ad9da18001a080a4d1001454803a16abe0003c17fa78001ea5c5ac0024023bec000608004a324ef88801808f6fc1000018803c0bb590007a85cd5c004e0800de5003fa081e4081f0b5000288800c,
  0x80315d0605a4808408017b3047224800c07124c001e080226706d19080280800071080017f140d0100360802e970008648072080413f047d30808a397efc002a0805d6d006a0880f2082c8d90000ec8042080109300172080480c8b30001c08431ad00007880b603b44c0208080d6a50004d4836e08000e50bfa4080280854d0000c0818581000a3880622cef0c00541e2c440012307298006a080062b00cf9c80181591740006034f68002c080895700a8e0806009ac60007e03bd4c0076cf9eb800840800c830036f0809ecd543401c20800be100ad908024022b5800be08113dd00018c801e0803ae5000450802008000950b30b08018083f155000080807608016390100d480120800301220fb0800e4aa8cc00c6080263f00f90880a0080069d0ab828817a080037101836c813a0bd22001001f96e0008a041e5c00060800097022800809c08000d304b9d880360800a6f19cdf48006,
  0x5096b4001c29631c0002080abfb00471880360701ec009408001f32b29b4825408038d700055c83520807b190110e8827828a758004011f4a8000e0800a3932e12c800c080227f00116c80340800c0700e6ac80020856c87000088804e05434c00060808d85001c908028180000d4b3ba0803e080031d0501f4804e084646b000428800c09d2100058080300d0006c0800c080b4c700106880360810f730002dc8072080011b059f28802a40c91400c80c808c001676ea68005c0670300004080065ba31e0881500901380006080b6470007bc81340801efd04fbd4800acac7a00020080279b046fa08052088baa50000fc80c00806631014de4819a08061c9000268838ed2ebec000e08033eb0034f0802e119484000e020a38006009e438002e3aab740018080035b25b23480860802fa503a6c080b81a4c9000bc3583d8006c08020470007008006080025f02a1c48024,
  0xa44c0001218fa2c00ba0809ef900bb98806e7bf7ac01440800e3b00fb8c805a1e04300016039d8c00540da07c002426b2540012a26a50007e0801a6b001d64800808083d700088c800a080208900a830803803d1c0005437d068000c085780007c08015c1009d6880541244a00024081257d0000d880240801e4d002c70806c0800371038b98802a2d8b4400260801cf30041a88160032da8005a080047f00737480247dd00c0206080074b04753082a40814879001188822e080118d001d3481ce080007f08000c1120ab10050080078d051af0803a081123900011480020801777016ca880040805fc500225080569e66cc002e83f1a8000208a718b00002c801e0886aad0000388048080098f009b98806a0800b2d135f24800e0803a5b0026f88024080092300fbe0810c08014bd00628880140234e0007c08049df015228802608050ed01d4d4800c0828bc10000f4802405a99400fc,
  0x801e711166ac801a0802bfd021e9881060805dfd0005dc8098080252702107480c6080346d005aa08034030948004808018430015488032080004708000f10de1dd007c09f354002c15f70400520561f0002c1297b8000c080036d01306081c2080084155443480701aa384003c080acf7000c3c8042080074f79e48080aa02902400c004bf1402520817e3300072880c606fed400fc080023b01047481f80459ec0010080309100348c80181817f40042088c2f90000c0805a08018b3044c04813e081784b000930801204c20c000c4aa714004e08004eb0230288018080c71b0006a88006668dfc004a08006d900fbf8802e0801b5905c5bc815808005ab04a53c803004a2240006081415b00097080240fd8f8007c4323f002780801a3f18fec085520c10040010835cbc0006083718700027080560800599002864800a0829b0002008017d5009b9080420295b40016,
  0x805a1302b02c815e0800b3f01da58800c082dbfb0009b080121dd164005e080bf7100033082fa0805d55002cdc82a201e058000c08000a72777c080360802ec1003bd4809c0800ce5003d7c80e808004cd28410c80020800a5792ba68801053fe08001e7191fc005c080101f000e6c80465b333800d88c96e800ce60100c00360f7f70008403bb280004080009507a0a080062910e40012c9fb70003608010f300453c800c080398b002d0c800e55733000280801e2502574080c0080010d03084081108b8fe000464ecbac001a0847a610002e0802e08001851b26ac806e0c3178039608197870001fc800a08001f300b59884560801021032d9c8008b69824003a0802597000d38800c081b697000d20803605d9b40024036f240032080059f002cd8801e08024d7002ddc80a26e9dc800120804f91000c948034190434000614d03000cc5d85c8001e,
  0x6075c00aa0802231001ea0800c080f679000d788142081f85f00018c80060800a3d00e178800c080026b1fe4208012c518f4003208009f500a528800408b1451000090800e88f4e40010093d44004a0e2700005a08142630002748096b720e00010bf3700002c0448d8005e44c55c00742a3964008e1ccfc8001e1b420c0012080109d06ae18802089f878004608001cd008b7481b8080a187003df4807c08069890020f48206086500f000128832808001e7080022d015f19000cd871a000020319f4004608000291831b0806808007e1009580800608004a9003e0c809a08010250a1640800e0803d2d008054802e0e7858002a08071fb0008ac8036080b8190004988012080ed65000714815c0806e3b0067d481444a9f94003203884000307f7fe000887359f00006226074002408010791483a480500807c4900530c805a02bd68006c0828ed1000dd08046,
  0x80095f014010802c0812cdf0016188076ae98f400da0621f800100800a8b00d4e8801208013572523cc800806692c00220802897004500804e0801e07005454803e058798007c080774b004e3082642207b80014080161b04f60080cc0800cc70024f880ea0aa3b4011a08c5a0018a070c5c01b80fad3c007c08002410d0e24802c0809053000194800c5669d4004008123d30040d48066080398304f218802c187a30000a139e9c001eb7f18000260800ceb00136c806a08073930052e08140094f69300002080c4080394d0068e8806236aa0c001626113800720800685021e64809c36c564006e0800377005b70801808002235392c0802e5b6a3400060803191041208804a03a7a401c03d320c00141f0f94008a0800e3b006a1880ac0234f0009808302dd000100802e0dfdf4011c080a2290013ac81023c704803dc08180af000ff0801e,
  0x8004630800683005c95006c0805341000324801804665c000c07ad9c00a808054f7004a9480060800655030cc0803259d1b404080803a51002a948036043e20001e080521f0016fc803c082b7f900007c800a081480f0001388078082808b0000a8805a7707240044bea3bc004208004812a4e8880183f3aa8003a3ad25c003c8b9b9c001e08007bb00933080180801e13043c20801a0ff08c00280a11e4003c0800161080032900e0c500c608b9003000018801e0804dd702bbb4802a080013d029838801808010e70040f8810ea50f6c0056085753900005080b208170ff001c74801e52eff0005a08009ad14604c8182082c94100008883820373ec024c04effc003008458a700018c801eadf7c0000e080661d00086c801e080025111b978800c0801795001ff0802e0239c400a8080014b05b74cc03e30b8a8003008045530019b8803c49d53000240800d4f0028e8804208003f501106c803a,
  0xe2c2c00260803ad5000500800408078d90034c880320800be100cac4800a0801f510217808006080b939001d4c803608009eb016c688036dac664011c080121d010024804e08002dd22ef98800a6d3a9400320801efd0fe51081ae0801c990428c4805a0814da30012c0800c0802f0b01e228803e0ad18c00060236e000180800dd502c95080223feff40054c595d401be086648000c0800af3049b10803a45a26c01ec080013902727c83aa091ba6900001080f6b3e75c000608008f9001dd880460818cfb0000b480841b1b0c007e080074b00937880ae7ee63400f8080099b4a01dc803a080144d342a08800e086485f00016c800c0bffec00040cb6f4000c5d195c00b60631b8001c0800c890013b08098080a837003260802409ef7800e8080169f001068801408183410000a08054080f79d001c18809a08028130071648018080008b0a4f6480f2080657d002f9082f20806ff10007a48048,
  0x61fae4004e080c457002b108016191acc000c0800611d144ec802a080010f055d2880180811980024028b00007e080004709324c8080440a2c000ad1b2f0005410dc5800060ebefc0006210e7000d8c1368002880820741000570846e0801aff0045cc800c080432700834c800e08024170027e080c408024fb01d5f8805a0b1054004208006f72a22e080a40800b65002cf8803a0804e5300057c80080800b2901474480460642a80068088d1a5000068804e08011a100e75c80060801e6d1954d0807e01d834007e08472b50003e8800a0800a130c73bc80021dbfc000160800a970050ac80ba0800445424aa080680d7db000cc4851080018034a98004e0802467000c44807001a91c00da0802d1f0020f882ac14d50003d80205900022080202903b4e480420800115055e488096031ecc000608043b500b7f0805ac411b400a408012c101dcec8004,
  0x800b4732f6e080940804e2b004cf8805c0801d3f0f6400830001ca00046e073f94005a02a5900046080008b458c04800808b574000a080042566d8c08002080358f00d3e4804e4d1ca00040856fe0002608003df0ea11c803408080f5001c2c800808bd5d700004c804208006f7003b48807c0dffe00006052a640048b397b4003c12ea6c002c5a0c4c005803d3a4003c08084e30022d4810e0800869018d5080200813b6b002ed0801c080013301d68880480803143009318820608300490002a48582080007108000df06f96901320800851007534801827cba4001c080039735e134803cbc442c002608001cd00b64880a20801549084db480364afcf800940a7d90002609c3477000014800a1b21f00012080142f00389480661000011237c60805a0800a6f043b84806e2eaf90003a080013709fe04801e03f7e0003e08000df08001d3010f7d00040819d270004d48006aabd100032,
  0x8034d300ae48804a4679bc0022080037319056081640804aed02aba885e836f26800160228fc00140807e9b00a7d4800c08011592e8b2480580800fd300bb5c80300d1ed400360800a1f00b0a0803008022a3000cc080924ff60400160d31d0000221baac00b401c904010c083084d000924802008082b100adb48064133764000262e520007608e3579000024801a1c0e40002e08210670000fc805402c90402d00805d3d00d8848570026cdc00360803e41028ad080149f78b800180800853005878802a398b54002a08001bb8d869080300837f4f000050803a080327b0022bc803208011d710c3a88042295e1c00187880240018081d581000124806a0800fe9004260802408009f701d8c8806c03c0c00002080076d0316c48036080159108e610800431f0f8001408030cb024aa0801008001332f7000800e856b9400a20426e0001c0807eb90019f88044,
  0x8009ad00f66880160801391008de480800800fb500cd3c807c08004a902ebfc80182e6dac00c00d311c00020800805003550801c0800b89139458800203d9cc002a14f900006c06dfa8006608133330000c480121caf78003a04e44400da0306d0003c2a79a8001853082800c404bf60001a0803f6500ec0c806a086ccbf000168800e788dbc003c08026dd001294800608010c102b1d8803601f96c00e20e84b80098182f4803ae86871403d202bb6800de4244d4000a080006b05e188800608000530b23a4801e95754000a2d92dec00020899edd0000388022080040700423c802a036060008a0800fa7009dec8002027e4800580801cf9027648800626e43400503d71bc0022080285100a458800c2069d0003c678f1800120a71abf00000c802c08009495f7a9c801008003a903ae0c803c0803f6705ae648006,
  0x61db4400420813a17001c3880060801e8f060dec800820acac003608279d7000260804c085b4800420a434c02904adcc4001608068e101bf488020027fe800b813957800140875b3500002080184267f0000c080020b0168888024081d827001a908004036288000808002a5be2568806a0803bb900156c806e0923680004a9a400001e0804adb0112bc8020bb1cec005a0801aad00bc5080a008000350663308644444e08004008039b3010f388014025820000c0ff90800460cd7c4009008084110038c480540800e1d00207c80200804945007ba480dc08079670006e4802c07168400724a7d40000c1ae2b8003675b4ec0084200000d9525a4800a0804a810277e080960b1594001208008ad256a10800c083dd8001402459000ac03c22800560821cdd000ac48046132f0004ce08021f500b4fc83bac20c100044,
  0x803605000894802008b841d00001480780d68bc00b2080006b1df7d88048080166f2f9838802a6fd35c014a01b000015e0de16c00f616f1a8019c080038f03516080ae080187f0437ac80b005b8c400300db0d400040394440020081c7fb000a34806a12a638003e081329700011c806a080024104006880540817a1d0003f0801a163d8c01380802d4300123480ee9bfb5000f60801307046ca4801415d42c006a080028d54b6b880c656cf04001e080150b0063c080500812aff0039a08040085eb11000060807808024190015f0804408039bf01a3d8821c080026b080048b00f231009a0800cb3364f8c803001f08c0002119fc8001e09037c004208253790000c880347c59f0000808005cb028be0803008418c700004080d61a1d5c0512080349d000b9080163954b4001a080006506d8108084033ce80046080008902ddd4802a0473b800385177080046,
  0x800f0d049ca481680802669002124850401b38400080801e17000884802204de98003c0816a9f000930803652596c00061ce7f8002c05df8000220376d4000c0244ec000e0800199af14688040bc1f7800020af45400183225dc00280800d8700303c8002080136d058c008012080af6d0012c48006080d2e3000bb080601f531000545379c80054080035901ec4081aa14fedc00180800151080071300eecd00ca0805261001ba882d8354ec8006055cd1802b0080035500490880780852f27000048805c0802803073f90809a080107301b09c80c8080b3a5009e7480040800f5315d83c80260800a970020a8801608008ad005934808aae58f8003601d784006c08bb55b00002480260805e0d00e30880cc0815d2b000310800496b71800ce0800c890828f4809c6ac30400b408048b90285dc802844e1ac000cb523fc005604cbb800903e7a780196,
  0x800f4d0107a8800a81068400121a65800068080135d12d2b081541d7318024c191970015008005cf87231080145735f8000c08b5fa3000050802203f2c40026080f743000100800c0800e6b03cf888006a3b52400120804c0100cb0880b4080016f0256d08048080170f0968c080f40803aa900808880e6021e8c016608072fd004d40800804f510000a3bb35c004e04ba8000140fba0801cc058ec002de0f8e0c001c027c54003e080029500d490808409d3047000008813608004fd36c30c802408012df01bfe4818808005d50263bc802a0800065320990805a76336c002e08015b5004ce08020080187701f1e080ac0ef658000808c2cad000058801208002ef392d4480160dc1e800a2140664009c34c7040014080036d00526c803a080240b013c50801a67ad74001e28bee0000a080433301806c805603dd600058081e2d1000090801e,
  0x9337c001c0800cfb009984810e068448004a080064d09c04480220810ad700072080060803a27005904802c08022b70301ac805a0804bcb03abc880160801835004344807a080011508003ad011459001c1d1ff0005c080a829003298803057e3d802324dba04044c0e7eec001253f408001c0800239035a00800608003ad030984802608005990047d88066335e9400100544d4005412f1140024124d64011a150c7801a484a65000c00800371012870807245ab840038080cd97008c848064080008b08000b56237e500263821f800300af988000c080eadf000310800608004a30045dc800a0fb85000200895503000050806c08002cf006ef880660811a1f0006f481d808055fd01805482a811f20400100800c41250194806e08007f7133870801e080020b01a3d480a6080119b0034688006080217d01b1d4821c0804ded0152348014080e12500026c8034080023b0744e48002da3710006c,
  0x80014b08003a10383410006c84ccc003609d848000e0eb724006608000d33d86a08012080e42300118c80be080009508003b9023041002a3d1e2c0044098fcc0448706ddc0012088a3d9000090807ed28c04001e08030cb013ae880680a9084f00000880d208001eb03e0a4813e080041901d7688180c24a18000aa2cbf4006001f11c000c0772d400381b14a4001008003595c0664807203d8a8003808046a9001958807c0800373259740803c083a24d0003d8808c078bf000060814ad9002374801c080078b00dd34800634c9e0001e081663f0016ec80420800b652e02608050359980006a08002ef080051b0095c5006e0801d21001f9081ba08d804031408036590102ac806c0805381001d3c84fc081f18300108c801e080006d080010d6f45d90026d73bdc000a5d3d0800303839e80020117ab8006a08019a30434c48048080010708002a1036ccd000e2a08d800280808dc50010988026,
  0xeb5b4003c13158c007808c157900003c805c019a740010058a6400205373d400ca0819867000210808a2d470403ae080033b2e74c0804205f2d4001a0cd3b80004080205100d080802c0c19d8001c0800ceb0827d08002081885f0002a4804e0800133028e10805e08176d500104480262ab2d80066081154f004544809a3b3658043e01db2c002c1159840054087d43b00013c800c080003d08008bd047d950030250a3c0016ab0378002c01d230004c199818001205568c00780803299000804836c1a8eb4000608030a303114080240801933011238800808022db0011c8802a0800c830014b4801e0800dc7086998801e080223900067c817e08020ef00192080085b7930002a026e0400060af330003608006830029448006602e7800e2084c0030000cc8014080039792230c800a08000f105488883c808000e91ea978801e085609900002c8016,
  0x9e119500000c813e080a81d00069081d07a96f002e214728c020408010a5003d1c80100cd28400609b9754002c4d16f400600801a51032a8c8066080035f00e0e0802808c26cb0000308060083953b00051080d40800683183a5881da080246b0237f48022080350904c530808660c0ec00120821c830008c0801c0d870800369620ac007801cb8400420817d190002288054080007f3aa88080080dd7700076080dd23002fac805c08002a5034954804608000253e9f4082c4080187f006fd882d208c86ad000014804e080098f002ea8808220f754001e0800a2167ce488014077710000c0800abd179e18805208000a3080015d01f315001a0800fbb4914a0812408003fd2b1cb8805c0800f43015ca0803008013bb000dc0801e1c1d1c030408028df0a8054800c02fba40086a9d608001608150f10001a4803e0800a931db330800c2042c800280809d5500aa88802408002770078008014187ce8000a,
  0x804e1d0014a480a203a86800040bd090005408077e1003c1880420801ec102dc5480240f4254000e0aad800076058704003e1b97d801ea0ac48a700000c80da08713ab0000d0818608037a9000e6c800604479800c408001910c7d10808c08003fb008c48802e5b0c5c011c08088430005fc81f20411a0000c5da708001208004550930c480ee080017f2942588030080146b157e488018243138006003bc2800b40355b0006008000b501fa7080bc0809caf002708816e27fb5c011208740800ba0269c4002a89eb30014408021a10a93c88014143c60004e0800137080025f00d365001e6733480030021db8001e411c34002a080b24900693880522f15dc0032080314500ccd0800672afc40094080230b0017c480240802fd10008dc807208077f90044d080320811c5d00074c801008006f10c7224800e0ae4f0001006dad00012,
  0xb22c30003e01a8e400be76f42800960807211014f048012056298009608023c5002274806c05fdcc00140800209026f4484ce08000bf01ca8080b8386790004205e53c009c01e93c00121359f000de0801a93010a948062319b70002a0236fc002e080004703ed0080084aad70003608036af059fa4804c462d5c00420b9ad800a4080045508005bf00812100900800565056300803a080667d000f3c803c09ea84003c080b1d300021c800806e5f4007c080002b080006138c7cd006c08056ad023244801e080016f17fe80800208f248900004c80d0080004f04a57480a42092b402ce08000c705f7188212619aec00160980280060b3b488000e08007130220e48024081baaf00062c80721f376000903f388000180802615021ef08060080d867000130800c02ee2801a803460801d43ebf80001a080291102babc801602f3a00062,
  0x800013080044f0e3775002a0819769001420800c2608a8001008239270009d8802c088877d000130806c0800a6308b258811a04115c001008132cb00021c8002482b6000840800d0f0045f8804c080e1ad0003c08078966bd0000e3bca1c007609d9c800480868557000228800606345c002008000e308001f7045c65003ac68ce8006c08005996fbd6080480800017080025f1eaf514026ae515c01722203e00018192ff00008019d20000c08003f10a05688010104b38000c0811f630000f080860e530c001004671c00c8026764068424be34003c0804451037ea480c0080457d0029a4804008037f300f9b480420800ffd002490804e08001cf008dfc801822f3a4006c0cda64002a08089ff00028880200fc268009624f67400100dd70c000e9e821000900369d00010080017b00c09081022836bc002008fce5d00001c80180800e570043348016,
  0x8082f90036f880be080df13000144802616c2a0002808081bb0008d080449d91f80078080179b183d78816c295c800024080202d0352c88078080290500061880120801f0f00db0c805608000e508ddb8840e08038b7002fcc81c2080096b005f1880240800089024a308016220efc002a0801d710009f0808008002bd007df0800a08000e9d7cb5c800c08586610000fc800c08006fb0182ac8036080121d00996080420800b7b01edec81164d4dd0008a080514900062c800408002f501f884806c9be32c0026080e287001090800cb1c9280076080b8a50080ac80961d1b400012057dbc000c080001d08000ef192abd002a08009fd004d7080266d0f2400541427d400b8080023b00e5bc8078029bd40068080015101505c803c3b48d4008234d6d000f608005f3867e7c819a0800f176901d081561160fc02d480d45c01bc08002dd0d92548018080cc19000f9c80620802d1d00c5308016083dccd00054c8008,
  0x802089044c6480020801271003130805a080051511bf7c802801ed44002a09b07610000188024085d2590000f0805a080128f09789c819a08067cd007cd8813808016d90c2888823834fc380054198ba000260800713010c4c801e049bc800160801ebb02b7ac802610b8e000061e2a64002e08014750011288024c49410003208174ef0001cc8022082d41900058880f60821e2f000e4c80b6032db00048080017b08001e7088821001208d82f900005c8030080078d320e9c800a08032b7023028804408cf7db00008080100fb7600006a6c8cc002a0800025080003b15840141a00803bc305f0c084ce43b1dc00100803a5b0017f4809c08020fb0065f48020081d633000094801c01c05c0066062bc8010a01bbb401c608010bb215d48806c08026690dcf50803c080bd9b000258800e0805cc300872c80121a6d68007603276c00088c26c4000a02cb08000c080031d040650806e6b2a240036,
  0x80026908006d300aafd009408000a32813c4800c0757bc000c08072d7005454804208220090000f080200805d5b000a1081980810f5b0029e0800cae04a80060023f08002808036f700283880662a40a400a80800c0b02e344811c0801b6500604c804c0801a890391a48114321f6c003c0370a4005608000b515e50080b402e4c8008208023c9001be481da0801d1b168a2081d4087d38002a09e727f00000c802415965400020800c9d02c488805ad6e364003c0806b11017234802a0212180006a7af94001808151b5000dcc807c1091dc01380800b8900bff48050080285d05916481562f589800a608000c71aea4c82e80e3c04001a4ab748002a081d59100008c8018080139d0105c4801201db900060080c9410055d08010080078d0950d080260805d3d00128c80240fb8fc0172199e7802187be8b8009a080603700a50c801471bd74004c02de640060,
  0x80d96d005f4880b4b6fc000156764ecc008a0831400042020264005a0815745000238800a0c288c002601b9e8001e0bde5400a60804be5000660800625674c001e08000610331c88068080052f0080c880be6a8fb4006608002d704fec0806c081589f001a8880600809c2b00109882a6a50abc00d20803d3700d5d883de08004cd0c6dbc805c0801951006fac80060800685007c888076410e8c014408004490113f480120ee7a0003e08005c9002aec80120804645039f80803c07fdc8004e3e5124001008000bf0d8f3c800e13ebf00052080065513914c802c080abdd001bac8010080079f00567c802c08aa1f700004c804e08083510002e0800c080398b065fd880180b04e80078426dd8004c4160700206252884021a0801ab1057990807837e060006e0577c400ea02951001c24ec79c00ee67c470001a080b119000a9c8018,
  0x8008690043a084f21a093c0004080d7b1000f9c80120f549000123a3c5c0020d88f1400de08008c3019c1083700802f810042f0804208007b5010734801e080023300a7d080300802b7b00aef0800202d2e4001c0812271000c548036ce7fd8000c35487000a8080028302d060804e08014b70a36ec80120865e0003c080061101096880020800cf100233c801c080151700134480380bdc53d000004802e06126000207407a0003a080090705c01c80020800be1020678807e06e074004208011fb004018828603c21c00200821553000e3c800608040eb00833080040805df10072a8801e0800a1f0042fc80e641cc80005ad9c21c002a959738001c0de0c0003c4eb05802c4080002f08001b70c33c101860ede7c020c681f5c003a086757900022880380807d1d002b78800c089260001e041a6400220800e6b35bfe08054020598001ab3e74400ae,
  0x523e000300800e1d005f40801a0f376c00ac0800419012f84802c08008a500d90c803a080010d050088808008000677a64f881c008051a300094881c8436ab8006808016f700ef4880be080074f002ba4806808032cb006674800a1000029080002f0994c9001a0802dc701c24c8006054898003c052a50003a09c929100000c82ae06bea0001e1316fc00041681bc000c661cec00ba0800445d0a7f0803208083b10082b4806c080dd53000a248024619fac000612c140009408011c300a78884f879df8800c60800b5d002604800645369000060801931011e2c80480829a070009b480140800e2700172c804c085acd700020480020800a130016d080484327a0004605400c00380265f401c608218dd000df880d40804a450004d0806c08017b3005888804208002bd16cd848036834308000c09226e700001080100804cf1017f708018080009d0cbc40802c4225280018082b38000c,
  0x80006b054a3881bc0ed15000aa08020890f7354803a2bf4e800380909c8000a090a8c00320800d690044e08004a91418008c209140001008244810004208092080274d06dfdc801e0800f530023c0805418365800a61d19cc04047e54340208080689f012dbc800805ef24005e76ed0801042115a0007208134b700202c807e04dc80001c0800b479462d880200827877000298803a0809539003dd4802608001cd022858800c080068549c25080820f4cec014602c66000365353240016276f4800060eed7c00540807879000bdc8014305a94009a08024df000978804a080cd6300047c82ec08003551919dc857608025e1008460802a044afc000205d7b8002402a7000036080017b01454c804c0204e4000608010a50070b0800e0824755000094803c080abc5008f2c800601cd30005a080177700824c805407d66c006a,
  0x800b6504350c802c0800af36216d4800457569400080c754c002a098408004c0259b00078080206913548080de4e8a540002082a9eb0009408010026fa000f20800529163c9480040823a8900024c800e08004bd058478800a67aeec000e080587b00c958802a03437c0006080236301fc48802a0800823006eec807e081f25b00092880c00801e01000d48801c109e000032085ca8b0000d480160800d3f0020d0801208005ad01c43480428502d800ea08009430958ec8096025de800d2080424300162c80e65d912801b4080ac37000150801e08007f710fd1c80a41dd68c00e8080127320439c84b20807303000ef8807608000df08001af23dc3d00200d03ac00060800067080017f0e8101000c08c9e5300002880181118f8001c0815677001f8080202456c000422b7dd40070080009508000ad45f75d000608206d10000908018080170f046920807a08003d70095548004080158f00168c803c0bcfc40192,
  0xa25a2100000c80f80802a89027e148088056e7400c8080848b00a37c804608076850048608032080276d0016cc802a08001c90320c881607ef498002a080217d009e4c8032080abd300935080120802e19001ab4801c080055702d924801e0800ed1004128801e08000a702466c806608000650ede708014080a223003bc880126a9ab40048080127d01816c8436033c480078080c115005118802a04b93c005c06d1e4001002b05c0014080f12100498480a23e924000f606e2cc02140811be10001a4800c0803dc1035e7480b61296c8014408004cd013be0807e0943b4f00001c804c080089f2117048036080378d0403e08008080229d05b610802e050814001ec43548001a0c5d31b00000480420800ac10035c080224500e4002608087a900803080102759d0000e08029f30050bc804e0800833005e88803a0813cc001e088b480018080749b003348825a08016d300347c83fa08081590005d08282,
  0x11563800440804f250006a0803014320000840800a1300ef9880be14d39c00242c57dc003c0800a391aaa5c80245f52cc0018081aaf1000aa4802003c8fc00460814d37000438801e080a4b900cfe4800c0800259080033d01ecb500241fd9c4000c06156c00620bd800003c08009eb04c91882d085fda801e40802273001aa081700800be914b04080040801505008148805a08001af01a1fc80325e9b20002804143000080809cbb008540804c2934d8007e082338f0004a483c6102de0000208004b11591248010080035500633c8002809b48008a1023c4002401d3ec00060fcdf0007008003e500f5d0800c367f380018256338001808d318003e0801d870a57cc803c0809af700f1948082067bc000c2080134320021c83a20806a4b01fb88813c08008f5003780805654bf8c0046080698300d7288008080037138685880546cdd3000ca,
  0x80c9af002f44805a08a399300005080164a6b740044024a7c002a08007c92fee68803408023c900a20080ba08007bb00576c808a08000e308002cf02f9e940509457e80006080019908001d300b4bd0012038e48003008041bd011eb8802a0802fa500ebfc808245789000ba11c78403ec2fa57404060800481012b58807439e29000040808261001488800208004933626cc807608f6f8f0000188006080685900bb2c805608004d502cf00804038508000180bc3700002043aa4003608196f7000520804c04c578001e080188f003294801a0800af319e808805e14eeb4000e0805b190026008016030f0c0014080a6910070e480704510bc0066080007149bc0080747206c80096366a3c00b40466040052080707900042081d40804dc9002d788068089c6b3000058802408005150060e083ea028e04002a0801ec106dca8801c07b9c00048336b1000bc0800d8b05975880e8,
  0x8080e700cf48804a5289d4001e4b53180016082c807000bf480080e1034002a0801a051f8c68800a1bc4d40030080041b23532c80060806bef0002b88086bd380c003623d8f000420803127001084805208006fb94a95881a4073e60000e36f88c063608006d90034e8809a08024fb00da6480c208000ad080010d061e21005a080096b004ba4807e632570005e5eabbc002608126f700039880cc08f5900006080008b08005b3041f15400a10c4d0000c0800e5d1531988012080037301ac34805008015f70d1704801609c8175000018801e08008cb5d02f480060800bb9577860800e02ba2c000601b578007c080b82700084080080800175080019112de510016080b93b0049ec80560b9c780078066868014208010e702f45480a4081b40700145481480f654c033615b5e0019a4393e4010e25313001e408005c916a4a8800e085c91b00016c80a608001e70800713009661002a08002579b54c48014,
  0x1e7bc001e080049331c15880e627a1b40012307e68005e3e32a400020402980036054724001e080021d08006f100e2a10066080413f001a2c828c057a7400a2081c4fb000c18803808dca510000288004080035b0ccb40803208003fd01003c806026906c0096024e50017e0971c370000248002080321701687080400801d21009570806022467000420bb1ac001208002570a7838802c1e2110001c35f4a8003c69618000082ecc900042083c9e500034c80423d7638003c08004c700b9508106a4996400f2081996300160080c4340f0803f0080048b1742e881c80816cbb000b2882b20800dcd032544805009bcfc0012080e3690012e0802a080fb1b0027ac800608021c105a280803001e6a000048b5558001208001eb1574948002080005308000bf0a9e51000c080e0f30008688004083177500015080140800e59002df88070020148008c0a8bb00004,
  0x102db000140801a230919488022adfc94007a1390f000604ccbb00028040ec0005419f7e8001e0c183c001e08001c1080028306a7a100181ab830000e080803f00b9a480107296e4001a38cf0000060881fb3000154818a02a66000e052c36000520800d8d0161ac81f418ebc4019804735c02c8080116f08b43480b6024578002e5dcaec0078337404000e080092f1d480080ac0856a0d0000a88152021d94001214dca0001208470e10000d4800a08001bb044538801a0807c310003748018ace97c00a60265f8004e3f9bc4002a0800779002ec8805a14e50c00d2082ee2f000210802408024f70027d8808a080038b08004fd006715002c077684000a0806f0d010e488134081165d000c8081b0024b2004a219638c00180c5c640006077b2000780e0fd0001a08007eb4d5ba4809c080cf5500044c8028,
  0x2eaed0002e6ec97c00140dd57c003608092bf000220803608004a305974480103fe07c000e4f7c6800700801cf3000ac8804e081e4e50000e4807e04bc0004f20806367000bf480c60c8c7000060800089080015b164c05001a1ebd10001209d5ec001e080006b1b76d0806408047870008288362080095f003cbc803a934b9000de0803af30051e4808a0f2520001abb5004005413a7ac00164f5d6800260e04f4000c54151c000407cd34003e7eb7b0000a4ec12c0008080059387efbc802208348d100079880141268e0004e0363bc002808f865f00003c824e0656a8000a19079401ac080022d01be84817e2a5fd0003008005d1004b9084be198404002a0801de101b2808004080064d222708805c0800757278bc08084081a4ad00086880520dd0c400260921c8000c4cd6b000282047e00018,
  0x800be91ad0fc843e10001bb0146408062088864000a08006a105b6c8802a08017f300120c80020802eeb000d3080120904fc00840259940016b60d18001a080064718086c802aa99010004808021dd0094a080240270880082080001f0f59c48002bbb9500088080079f178440833e080a3e1004d14802a01f45000220217a400380a201c0046123f90001e080001108005ad1c938d401816c74c00080b8960500000480241a7284002a0807e6b000668805a3369040028080064d00a53c807820808c00085dadb400060bdb08001008002a10800373009859024e6519f403a6665700009c0d94b8000c6fd17000200e0690001c08052c901dfb880661e28ec0060080011550472c802601d8a0001e080093510ed1c807005c2ec01d00801c3d021f4c801c08006410800655002ed500440c646c0048081c30d0001848012afd7500090,
  0x8e754001e08000430fb07880460800eed279b64807e18d5c0002a0800053080006dcb820d006c9e51640020080039702de7480d208004b1004c90808a0813a6b0003a480c409543c00cc0800a310670bc80c8040ba4011839ee740182080062bc4ce688028080823f000378806e137ee4007265c3c800340a80c0001e152e4400b6080076d096d7880a8080028304e4588400a4f5f800ec0809053002530806c125948002202859c00487a535c00440807e4300551c808208004eb047868800808145c9000c088058080df6700010880c078c738007a0800e6b00a27480300994563000014800c01c7fc000ac0e538001e08008c3002214801e08017d51d490080c0080110b006480804e08216401a60810aa5000278809410449000568b51840060035b9400ee0800eb703292881e002ba880002054b5c00365e15b8005409aa65500001080ca,
  0xfa224000e080013d021b00802e0811da10000e4800e38969800880800e8f03b6e881446da0d0037455cf48013608077e900a0a481460803991001990800a0805e85005cf4801ad963a8004208001e700b50480829c48c0000c242448002a02bcec00320800071080022d10f4310018072ac000c00fadc0001e0a88cc0016080c3d10003a8800c34c8c000e60895d7f0000f481140c2bb401180802d610166d480fe080b8390069e0807206a1fc00d6087d51b000030813e086523300003c8314020e2401b00800061188a94806c0800119311a94800a080003b08000fb75c661002008006fb0038e0800c0800b8d039398807e0800dfd071794801608016152950e080300800175255cc0801e5826240048080028d82de448018062d0c00140805045000874803a0800185080033702209901dc08015bb02557080ba0e6ad40298081919b00084c8036171a20001266b3f40002080159b002ba8805a,
  0x13e90000180242d000020800923003a94803c84f70c0028b8c0bc0024421224001e0241800054080039773abf8800607b5340018020c34006e080003b1a5dc080120804f3f00126480420806731000268807c080006753ece080200326200094bc7108019808003fb00a488801408689f30000a0803a08004c13ee92c80a20800be93c6f1880120800101d6245c804206a500005a02a75c000ed74bb005860807f3900cc3c8044a88eb400160fadd0007408007eb293c98805262c0640002024760000c081c7ef000188808208009f5334ee4806c082c395000054803e875f90003c0327b8005a10357c00820810e4900114080320ddce40010032514002608007e101f1f08016a552bc0084450ec400b61d7f10002408023f30157e88016080e2d30006e48050087f237000034819859ba3c00ac466fd4000c,
  0x9743f00024a718380006114ff4005a2bc3e80018b000f8018c0802ba9058fc0807008000e96b0220809e0800fd300a6f481120800025091080801a08001c100e89480300800199012ae480420515c800285202a8004a080648d0007f48036080059900ffb8800a080015121f564801208007eb0041a080140801ad7008b88801804f778000408c580007ec4785c00a8081365b003684851e0800a7b18bfa883520801619046344800608be24f000018804808566ff000078801408027e30ad89080303fd150002808006d3005160801e080059f0074ac800e080041b0188d8804816f0e8001c0a1340004806c8d0007408100a5000668806c09d63a5000010800415e5380020d59688002208024cd003aa4801804fdf4006c4378bc004a08004cf4b00f88216089d72f0000ac8174080078d08f35480b40c306400c61148c000242ba8e8002e0800a7f462774804e,
  0x845be900006080384327d0005e0a15440306d749a8000c03ab30000603717c000e04395800043ad3a0001428f22800422f8a240096080457f033fc8803c08005a70222d0807c019b7801500802af102fb388332081714300034c80340816c8b000b648032349678007201bcac0022080003d8dcea0805c080128f035dc8803602e21c00dc551f4c0050cf6c1c004008002ef12e40c80120b2d4001880251b000120948861000014806c038f6c00220e469001020800097045aec80c608008ef7622a082f0bbcd80001811a1d0002e08002090ae81c800e321268002408d18c700005080a23ead54001611a960006824e65000520800a9701541480020801f7b00672880060a8d0c002208003017ddb5880200800199065918800a4da264007e080018561366883a2081801300012c80cccdaa6c000e,
  0x6848c001e080092f08537080d6080416b0006fc8012080017f02df008002071054001008000d3012234802c08033fd002c5c800a12e31001200806139000a50808c69147804f00804bdd005748807408018d90239b080ae080db430003f480120801d5d028a908088acc4400164043768003c08009e3014980814e0800a93005f04800608005db1026a880140801b83007970807c08012c1005c888036234174002020fc440028080019101284c800e08016e1004520802208002870236c4801221a908001e08001b1009d44811c0804ccd0008ec80720801ead00c3e082ac08000c708002650180e9021c0802e1f0517d080100800bcf00471080060806e8900c9fc8032080c22f0002c08012026be4001c0800b570042cc800c08000d30800115050005005a17a618008c532d800088b4ebb000c208006c5006c2c81de08427c90004b08104846ea8001208011f501774480525434e000cc0bf5380038720218001c,
  0x80c01300023c804604306801dc08003558fce6083b8085162500003080142e4ee8001c080031310aa90814c019e580376080bf87000504800205f52800227cffd400a424d67c002208407a500019880080f0c58000c0805c05000c10804c3075a80024395d3000241ecfa800025a0aac0006032cd8002a09ee1a1000014800a0a6950005c0f8a58001282639c0004080064736c96c801808000e96fffe4803e08313ed0000a0808a6cfc4c005e08021c1000930806c0800a8b018ee881560805d410007ec835008023bf02579c82ec0814629000414800c227f7c002a08e9c800440800e7d3b70e0805408003b900a6d880c6090a7c0060af775c008e08013af01347080480800d0f00c900802608014e72e97bc80ae0e8258008a6776ec002e08adc8300001880060aee4c001e080696502052080120849b6d00036c802a08006650d9488800e,
  0x1c6d38001204b524003a511170011008040df001070806a088a9a700002480022de03800d60800265103764804a087e4a90000388022019a340042081f5e9000f9080aa08138eb0001c48018070604003a08254bf000078805c09310000240814233000278801608016c3031f74804e0257700042080060d1576a484aa0eb278041408fcd000200811f6f0007f080180803c65002d80807c080016f08001cf021d39002a08003550065dc804e08001370a4a7880620817e9700026c804609d5a8002008073c10056088012386954000c08078e5000274801608001af3e75a080080801319001030807e080a80b000284801e03285800600800db70043288006206c8c0016db0de000621fe794003a0d2318003808007b500a2988010080177b04a2688026081202b0032a4802a029c48008208003c70245f4800808046250007b4802404508c00120802f0902f218801c080285b00fb40800e,
  0x80025108002a5011401001208140fb00012c800808005db039efc801e1241f00024080341300108880240800ae7ae0b00802841889000682d2f20000a328704001a08013d90310d8802a5f596c0012080007f21f8e080281df790000e0800f53001c1c801208400e10004f0801e082209f000cc4801c08029750a797c815e3ab1a00018080132d01e59081d20fa71c008669f88000ba080082703111480b402eaa402e208000e908002ef0202a101c61d71ec005608033a3000908800a0c6594003c08025970b8374802a0a7418003c0801feb04c95080087de640010608002510132cc8066080008308000f10cde49003810d248001808001154c94988010080b165000b58809c01ff50036e08007eb00c41c80ba08021af00a16080481e6e50003428168801140800f4d004e0081440800b571951c8801e08004b11196648042141f48000608002870d404c80144544d400060272680018,
  0x1a7a3c000408009c70806648012080240b00b9a08036081abcd0003cc8038080325d003d048096086b59100002880160835ee70004bc800c78c57c00240800c31096fb480143d61d40034080e02d005c34800263d1a8001e03abf4004c031e84003e08008e1014798824c08091c1002e9080c03792b0020e09ee72500000c80840d094400f0077a9c00e402f76c0024080aa81001d948212217b28006c080382100098080420f24d40010080050901dbec8024084914500003c80021c2530001e1f60b400a2646d50001008002cf01d7908012080820700c99c806e0800f5b005b7080660a019f1000014801e08000a70dee68806609604c00108bbc2400480800a7b01af7c83780ca17c032a08165f7000a9880d80807e290024a880080800fad000ec880240818d9d0002608016080247900ca4480620807f87001d30802a84cf740028080038b00477c817408a54c00d2,
  0x82bc03000064802a08002a50148b8804604b71400300800029259914800c261f6c000607c548001a22d644001c080065b00a4ac806c084954018606aba8000c080008b080068502b291406228c274004808064750147d4801256dbc800120ab0c400dc0800cf10492fc801a0800be10eb7188006648d0400340af14c004408038ff062ad480961c9b200192080429100091c8088081d827000174802a05d9a8021c080014b1be220811a08003050800851005ebd01b85bf87c0034048a8c002c0804d05002104816008172330000b480620afafe3000008813608c46c00660800151137f408048080071f930db08008284ba00054487148000697924400221c8fd8002608001d3017fcc803432400c00144f93b4004631ddc001d608040f9000ca480be08001c902d648828a08003058b70e48018a2224c0016127ed8003e0801c2b0013e48330,
  0x29e38006803bdc800180cae08001243c5c4005a097040005a100019100c314805207b16800ce0814aad000274804084fb1c001a08082bd010e08804808000df08001cf046029001e08027c100062c854a0d32a801c20802e57008de480240b2d04001e07341000980800257339800803c0ac2529000008802a0372dc00120b9ef000300801591001090805a15a66c000a0801aab0430f880c60807105000264804208018d10f6c18802c8c6c8000540e3c98000a081bce3001254809e0801ce10021e880180ca8680040091c68000c0800eef05fdc080780800a6394e7b0802c1375d801f80805633003f6882e02fdf480042693b4c04fa49405000120800d2b009a348046036c600026080048102446480940800fbb00108c8042272028001808012fd002e38802001fbf800160818b93001164801e0801d5301aaf0808c05b648004e,
  0xf395c007208051e3003010806608003c700427c802204ab20002c30f388009c08000c70249708036281c3c000a02c6700122080036d014d4c800a08086ef000228808c08011d700416080ac0800745408a08808a13fd0401a01c6dec007e080546b000578814208096d30027b481e80524a402a608002b3117f68807c08001c919296080620800a8105b1bc8004090374b000024803608eb7800981917e8001804ceb8004606b93400541ad03c000208009430e245080042f8ff8000e13bb6c0064082b2b30003cc80a40802149000fec80ac080115f0bdce480a40855ea9000034805e0624c000c80d10f000c40cc3480216200a9c030810242400a008014b129961c81280801e8f008d5c80880a94ac001824adac002608000591b967080880801ab1000cc0803603522c001ecd1f88000808001255b6288801e08031c7013aec809a,
  0x8183a1001374801479c0ac003a1cb28800600800eb700e3e8800601d40c001e08057130017708078080003b08001670adac10030023760002408054370004f880ae08351070004bc804808003a100bcac8066080150b0029a08014080312d0065d88312080c99d00518c808e08000c50fb38880841091d0000c04d2c8002c731c0000420890d6d00004c803c080048b006ea4801c080732100221480a8082d9370007bc803e080103d216700801c04f8a80008b9d53800065ad8dc00240803259004b6480281515e4000cba82bc006e080211306c3a0800c05c70800d607ac04037208013df0022388476056efc0010080062f0034a480060806aa30166e0800e82cccc00180854b40084385c5400043eeb3c003e080250102343880720816789001fb480dc08b3b6100005480302f052c000c0801139000f9c800e08006f12c912880280800071b55eb8800c08000f1111930800e,
  0x332ce8010a76af3c001e0c0c58003475d7d0000e080055d00297480888250b400a40800de501c7cc8352049ab8007e0d7334002008000e50ca66c805a08029d50009088010082501b00073883c20802add002d1480480801ac901a804801c083da5d00003c80da16db480004080083f133e6080080fe8d0004e0693c4002a0802a00022080028d0062048042080f1af0003488002080027707c6548058080157f016ecc803608010c14a0c28801a01aeb4004608027b308df188044031bd000060808c270001e4801205e0c000ee1c64ac01ca859630012c0800da379ec888084082362300073080cc7fc2f8004c7eedc0000c44a438003c023610005a9a25dc00207f13240058019efc0012c0f288006c080014b02caf0804a031bc403180800e17035f9c808808008f900f474802c0803085000d24802e830568005a,
]

theorem S0 : RSFrame.seg 52065110000000 52065110997832 0x410400000110500114000114100000414410014410104104000000110004010004104100504144140045515455544505155554155145155155551555555515415105145555155551455555544515555505555555145555144545545151555545505555154515505155555151154144555555555555105555555554551154455504145555555555554115515514555155155505145555115545154554151554515545544555514115555544545144515455505555555155555545155515455541155555554155555115145554555555554555555555555555555555155555555555555155555555555554555555515555155555155555555555155555555545555555555155455555554555545545555555555545555555555555555555555555555555555555555155555555555555555555555545155555515555555555555555555155155555515155555555545555555555555554555555555555545555555555555555555545555555555555555115555555555555555555555145555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065109991808 0x0 D0 7546 = true := by decide +kernel

theorem F : RSFrame.finOK 52065110000000 52065111000000 52065110997832 0x410400000110500114000114100000414410014410104104000000110004010004104100504144140045515455544505155554155145155155551555555515415105145555155551455555544515555505555555145555144545545151555545505555154515505155555151154144555555555555105555555554551154455504145555555555554115515514555155155505145555115545154554151554515545544555514115555544545144515455505555555155555545155515455541155555554155555115145554555555554555555555555555555555155555555555555155555555555554555555515555155555155555555555155555555545555555555155455555554555545545555555555545555555555555555555555555555555555555555155555555555555555555555545155555515555555555555555555155155555515155555555545555555555555554555555555555545555555555555555555545555555555555555115555555555555555555555145555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065110 * 1000000 ≤ n → n < 52065111 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065110000000 52065109991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065110 <= b) (hhi : b < 52065111) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065110 52065111 RSData.cov b hb hlo hhi
