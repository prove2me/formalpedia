-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065157
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:33:28.185873+00:00
-- url     : https://prove2.me/submissions/28062c12-57de-45be-ab32-bc48390228da

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065157. Every even n in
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
  0x80244012c080158f009804803808004270800737006225001e08008cb00e2a08028080047f0041d0800c474ca8000e080ae6700988c801c08000f112246c803208009ad04ac00800a10497c0026068f6000be1591a400140800c41002b0c8048080017f0184cc805a0f5b780076080512500e4fc82fc0800de74fd9d486040800b7b00d6a48008b5478c003c065ef40046080065b137e08808a0e8ddc000210000535503a0801603a104007809757150000248030238ca4001e030f78004e33a11c0008070a2c000c05c134000c080df670006d4805a0802983095c98800c08c5400006080015b4058bc80180804511000904800a08000e541619080801d31d0001202ce340016029ee0001a08040db003a9c800408003010066b4809208d4c000280800fa7005670802c0802737000b4880300831b950002a8803a080155f00579c800c0800c890069b4806608441df0000609634,
  0x8a81bd0000948010075aa400fe093c400028021ff0003e08712a3000034806a04e2a0000e0c9f94002209bf40006e0801675002764800c100002b6aa1448004080f17b002cdc802608029ed080a38802e08002a50b9f948006d75e9000960ac91400b008fee4023e08009eb01c6c88080605198044808b33fb000048814c02de60010608043f100311480020800c734630908010080026903a89080b4080008b08005d101a74900440800d3d005e40800408010af0012d880480802ed301927880500800c6100416880060ae3bc000c13160c0052100002924d140801805ffd00020081d9c300041080120804f2d00088c803c080d4ab0010dc8004080009d0800115060bc50066924660003604f46401820802303001e10811808011f5008c4083de6832d40134055f84020e04788000020800aed11533c80480800c8300799c800c0819ce50000a4800ad869c000380813c790007308016,
  0x33c258000615d704006e084f3eb00014080cc1190a8013206985c00760802605003078806e08000490800089221d7d00100806e17000204801aaa5f7800580847c800d808026830596b8801e2a94bc0068084c83700028c802a08007c300c6e8803408016db00a80083860800d03001bc482380808ef70017f48132078f6000240800bb700193880140804717025cf08010080690b007cb0800c0860c23000048800602f00400540800ab5002d24800c29e5cc007e3b2d10004a080201d00298c800608014e7004ab08028080025108002ef0236410014091a78001208127c9000194807808068d10020ec80660941380208080029304c42880360806d6100042c801402077c00180800685004b4c801808000e508000f124950d002a080166901baa0801808003a1030a10801e080014b080015d05206500fcae8c9c005808003df003fe4837a0803d7b0006f881e4083ad39000510807a080883d0012f480d6080136d06db30800609741a90000248044,
  0x2d1170002033a69000540658a8004608006ad02fa3c802a243c18008c080944f000af082ac0c165800a6042dec00d409874400600ee45c000441df54001a2015c80040d6d98801e008006fb06dc988014100000d080004fc224c100100805a13000720800c01ccc8004a05fb6c001226bb7000e208003552bf1048002080002f080007f7c904900220804b0700ae8480da1f8f500028248ac000b0883d2001e6082160500007c8198078af401740805e7300e53c8028080290301107c80060821bb30005a0806e0886d0100008c800a0805b670004b0800e0803d0300614c800a0802b31052680801202add4003c080119b0036cc80c80801ab900120484d808021af01605c80240664ec005c389dd4000c07d00c0012084de510003e880405ccb08002c080259d07e1708048080296f00460080b8100e90003604e864007a08002ab080033d0162110004,
  0x80050b01113c803ca922c4000e0804c0f001c58805802bae8000e0c85e4002e053e80003e02c4c400102636f400320800b1137b3808108089d10001001f530000e0a3e2c00ca080828100036080da0809af300056c8114081fcdb00010c800a08079010014d0802a08000fb06147c800c08018770034748032080135d021a60807649f2b4007808149e10000b480840c774c0066082ad0006e086467500020c80220c09f0000cd362d802240801c55196330823e0801357012774816a080336b0751a0801c080179502b698803c08000a3046590801208002a50800509013075002c03a1a40010080002906b27480020800cb500209080660804efb00697c80240804d270003d4800a0802d89000bb8800e09a82c00761f61a0013808013f90bc130800606525c016a08024f7009d90801008000c508001190ddf71002c0800c310bbac8803403a7700254080275f0f42688072164f44012a,
  0x633d580030091e28b0000288004138cc00018080003b080015b0470d1000e940064001294421000180975bd7000020810808014b700c9b0815a08041590004a48018098735d00000c809208017cb03a29880400956e802760801855017a6c819a08012b5308e4880ba98590c000654c2980090c68ae800060800709013f4c804e0800b99060560802e08005ad0123b4801e080305500c228809e1ea994000c0abe5c0030080027700868c808401ed940078772c1c000aa9258800b41192e00030080018d00f90080d208001df8abd54803c0803eb9000d7480260800829036718804e02dcdc0016080025701c6b0809808059e900146080125d7ab4002202a0180038080041b010dd8804008043af02e398809c2ba070002c100004f03138881c00200e801ca01e85c056e080098f0052f8801e0800b930c4cd480200800287057ed4800a080010101540880380829dd10005388046,
  0x38608004007eb280026019724002a0384680006080cb99001fcc8004582bc400420819f5b0000f0800c07e9d800380805ebb0009688010080020900cf4880a8092358001a0806bbf009c14802e08127b70002b8801a0800f31001694801c080028d01dd9c800c08008db63261c801208008530d0f80808c08022bd020c68804601f95c0042080025f009258800e25d46400062a68f0000608006c5059984801eb67268001c08020e3016e3080ea08039290026f4802a3ab82800921023f40052080009d1d19c080800811a5f00104082da08004cd0030fc8018038c9405580807e2f0013d48014bb47f40058080006b1a861480320800295005e10800c085cfa5000058800608021f1003c5c806402ad5c004a080159b000c7080241b82d800180809a4b000188803c361180000a082c3d100005480b68fdb00001c8c122800061e5db4000601dd900044,
  0x100029501b2d481966dfd280072082753f00054c80440800aa900eac4808e0800305055710837a0802e3700d3648016081e151000510801401ecc8002205b92c006805aebc007822c5d4005a080025101411080161503840006080040f1170d8804e07ae8c002a08a264100007880180801597004cc88038081afa700057880126afc640022080001f08003f516c801001e08011e7168bdc801a08806e300011080c408004c1004ba8800e080135705c97480d24aa068001e01a1c40004080008b0f82bc81d614e3880646659724003c08001f700f5f4805c0808cdd011e7c8046080303b000870802c3b2c58002203e94c00060800e21005f888006080698300821480ccbdaddc001a08b07c1000050803c092ca970000288004572eb0001e072444005608181f10014c8802208148130001bc800816c9f4001c0811fcf00434480806cea5c0096a2835007fc080041b0a44188008,
  0x8003f5010010801e0869b4000408001990099cc800c096f24007282bab000380416200040080080500ace0800213de7c009608255a900037080340800a9900211880d20cffb4000c08ce30900006c800808008153e7dcc8006080b7ef00b5d0805408e718002a08b2a41000034805e310ea8002c0805ae50231208318080246700061086160801e3d08379c801208002b32932e08030080011500d8c0802a08003d7009f9c8008080229d04192c800c0802ecd019b7c80360217b800281e60a8006e081ab400ba08006d300bf688004080050315b610808a5aa1c4003c080150b0af0d48024080164506cd5c800e42f8c0002a04942c00284dc3f400060b9eb000540801619003708805609ec8d10000148120c28aec001e479bc0000c3438e8002808004b100cdc8802c0dba00013208200e10002e480221f71a8001e1a22e400781047840224,
  0x81363f0002b8824e08007c913f0848018080285d00b14c800c4dad1c000408029750012e4801a161de80018080141b0bc0a8803408146b7001e00802001eec0006408797b300013880380801615302318801608033cb00648c8168b39304023a08005ad00c28881c408019cf00fdf0809c084a8f900038881ae0801085006c9c803c0821a09000a5c80cc080051b0ad78480140353e400060800107161e28806608028df00aa14801e05857002620800bcb02f724804a5be18800360328c4002408003b900de4c804208049690003208034080bcff001f9880782cbba80008080013301ed48808e038334006e0801d89000c40803008020ff01982080345c3e98008a0803d3300155483fc0801fa501c944819e08b94f5000030805002c2d0001255c24400060802683061a60800419efa8001e89d96c005c15f23c005432c94400ca08010390f35e880c0c7fea8003e0b8c3c00ae,
  0x809ebf000364804608242e1000738800608004cd29988c80140adbdc001008bf74006208036af007d90803608027a700257c8024080690b0004f4800c08014b70755bc80280379ec00c80aefec0126080208900167880a608000b3040d1c81d01ca6b4001808010af002d34805e080c2770004e08164080341b002ab88072080745d00a2748006080629f018548800c08e00350000508076bc8c440296082c6030000c880ae081586900117480120801d690027f8801608275f300009c8024081e51700012c804e08bfadf0000488014080599f018700805e04fa1c006608006fb0222788026080092356e6c4801c080089f16731c800c0803497005f9480ec0a115c04b4158ea4004202fef800240806703003330801808004810d82a08024080429d004b48804201e74400021c6cd0001c6a6d280050080071304de1881240805e0d0206d0809208054130044548190080de97005214801880cacc001423041c002e,
  0x800185038cb0800a1fe57c003c12587400c0019c4400081bcc4c01f6080000d6230b880083798c8001e08007d3005a2c807c0810a7b00033c80785c21ac00140800137628e2c835e08020a1004b30824e134bfc0006083f7010001b8805a0de63400180803635003d948022080008b598200807808000c70610b08018080187d007aa0804e03c8ac008402dbdc001e08003fd06e10080200313c0000a0801df50163d4800608001850bb620805008000110800335150e01001e0875bb3000064801c08197cf0000e48032080260b00c8a8800a79026c005008098c900f22c808856e82402d63b85a801020a3e89100000c81da08016eb0ccc008114087163f00010881e60a5cfbb00000c800808015d70013cc801e1b584000f60800347014df4801805ab3c00760800907014a788014024a90009608006fb29b7ec800c081e0f10009d48024080236b0007cc804208006ad065780801e084a36f0001248018,
  0x803367000c3c803e0805c090039b882e008000b508000e902677900c20b897c0184da64e4035a0801181014118800c08040a3000990800c13ff68001a08000c1924f148016098766f000018800c0803001046740802c13be1800a02b13e8001a080d567003efc80f40c297c00a4295fac0006080157f00a738802a08006d90204f4801808643db0001dc802208474110003308068093fe0000c782f180292084054300009c803272f5800042093c70900001c800a3aa9880020085a727000118812c0b4cd004260e7254000a080017f116a9080480238e0003c09641bf000018801a0801ab1016c24803406b7b4000c48b3c4003608005c943a658802c08007730023b0803008005f302ef90803408157b7000888804408003a90353e0801c08006ad053e68801ed5060c002a0800017145758808004796800461004340036080081501c0e0801208000bf0873848018080300d002124800e,
  0x363fc000e08002810a13c0804c0800b11bb03988014081c361000400800608008ef9bab7480282b36140044083c24d00019c8010037cd4000e054460007e0800199283724802a5d6790003c080594d00d8688052080644f00234c8062080363700ac30807c22afb8003c080008b08000d303b941001823ab10000e29b93c000c6f13c40022302aa800e61c85740048080064711b6c480700807e0101470c800808401c50005b481740946c2d00001c80662c50480328354d68047002937800a208039af00283c802a08017090061f080760d517400a4389df400104fffec00986d72c4005a251698001c0800071773ee08018080062f08007570028b1005470cba8003808002932689d880060823ac005a345c88001c080032b55a9a0800c0800eef009768802a3e9f640006062298006e080005307238c802e0800e2754ae30806008002815e0bf08066,
  0xaab280088080006708008f9027589003008026c9001548800c080005908001af488af1015e01e49c003007a71c027006859400e20622b004d0080e7f10009b0803c08019a9003728805208086a5007284801e08030d7000588806603ed54000e4098700028080024101d1c0800c2db65800620339ec000c4b33a400a008005f3165e7c804e083b0810003f0802a080bfa10001a48096080006d901d7080120882229000054801e08000952eda90801a082021b0007fc800408036bb07401c801a08016c3003ce0800408009f5001db8806e0804a23017864801e082e6c30002008022182a0c002a039678004e0800649102204802a050da800389496e80028082071d000078804808012b90222d880080a34f80072080676f01d4a480542cbf6c0106080059f005280808007ce80000679813400a601ba08050a23ca6c0408143c4c00a80802c7700111c800e11fa68005e,
  0x8009eb00d020800e080021d374bf480588f79e400060804c550008288024812580001a080cd090032b48034080064104ca348044080fd0f000adc849628bb70024008000652301908032cb5e94001823c824007c080042500f1d48002314b6001ba08001c109be8c811a086870d00010880ba081cc7b0000b4802008000c10207bc803c0806d4f0010dc80120800a130b8e98801c0eb59000020804aed00058c801859bdb4002208123fb00271880680ae712300000880580804061013e48802005d158000c090e60002e080015b03ab9c805c080fcb50004b480340e961c00fe99f5380196404ea40152080089f38d15881a4080cf6d0005b0808e080fc6100075c804a81eda00156081a1c500080c812a08107ab0001208072080011903fabc807801b84c0008080007108003fd04ef35001c093b665000024804a46283000060800a57001a0c80600812a4f000bec801c15d2fc00300800d8d00f6cc804a,
  0x44ed3400200878d8b00016c805408000ad23ad248052080001d080002b2954a100020801ec10b556480520800427b45ef8804454b290000a080463d0003cc81b0405edc001496668c00180804d0502aadc803408001c90aac94811c6eb30c011e08001a501f33882c00817645000388810c0803ba502e710803806ca0000ea080114501f42c80482beb1401bc0805273002bb4801e7f08e800460802a6b05a36c8006080089f1ee250803c0814e75000a68808c080017b02a740801e1ff5bc003a08001c9009ed080d8080118d0107a0802008003474eb560803c0800095024d8880b2080268f001c2c8014080993d00070c80280512640072080003508000670701590042080387d02318480ae0800455213258849e083220f0000cc801e0800a31035c10801a08023ef000ab480c008083cb00c8e480ee0800745031b0080f805cdb0027608090fd00121c800a18201000140467d800723135d40024090f40300001c8018032d2c0076,
  0x23053c007608000fb0800419058801005c08009590fe678809478ace0010a080457d001934820e08007c90020d0801808002f906c6c0800660d9d400083a77140262080b00500066080cc0d2138006e216fac00060801d2103dd208036648b5400069c797800607ab118006c0800b7b00f110808808395330000c0800e03d7e400240d211c000c080c65500015480520802abb0a242080f00801ebb0daf40800c1b6be800360800dc933dd7c8020080178d01255c804008081190003cc80184c956c0006025a40009e07fec4006a025c500048080006b051ae0805c080ada100198880960848d3f00019c80e435438c053e02386801c808009ef141f48803c3ce0d0001e080f1fd0016d480d4081e455000514805e082db57000570800e0863f610001e4801e081b1550020d8802a09c8215000014800c02b22c00c408002810cd0bc800c4da42c008001e20c0040,
  0x8003f541134c801c08406310002ac811a0802f7d008ef8839608006bb0034d48186288f0001da08000d302c9dc8014081d50f00007c800c080b0e900baec804c0800527cdf44c80980808077000ca4804e3ac7f8002a08018fd00188c806603d4480012080018500b7ec802415ddb40006095d0730000108028080020b5ced40813e080017b0f2c04c0620800065195c80807241c03c000a0817735000c1880b01465b800220837f4500008481ee08007f7003328803408000df0800329015721000e08082310006dc80120a19e000160938ac001208005bf00b91080800baa900028029040009e0d43a4006a08051a7000ab080ba17b9d400c208000a38843688054bc071003cac8946c00145458cc00040af47c0042080214900118880023e42fc00a20800c9d5042808078080102b0098b0800a08658870001d480780805d3d004104808c08004c7042a9c8124080f93b0014c48122080577d001268807e,
  0x80440902a17080ac080a141001758803c051e4000920831ddb00046c80ac08001eb050a3c821c080007f04d79c8134080d2a300100c80ea0800dfd0ac33081d4153998000c08135310001d0802e0803ee100039c801e0800eb1046d28800e24c98c008a0812fd7000118807c0843c2d000270801408001c132aa18801808bfb3700003880460800fa102037c80b4082008300123c80680f223c000a081c8d90007e082302a9bc0008404c8b8004e43f744000a22f18800123d73f4000e080d17d0003b8800a092f8c900000c80ea0b466000f6080586f007dac816201d250002a04de2c022e01de80000e0863daf000034804e08017950f156880120800e750538ac803608185ff00012881420804c57000edc809c08055b10104dc806e0800e6b035f20804e01ad8c00061b22280028080157f00376880080806fd3000368800a0337ec000246cd8000720844e0f00013c80a602a8700056,
  0x81f295000130803c24bf68007608083350024cc814009649c02921bcbb8001a080ba6500065c8078027b2c006c092da4003a080bf71004d58803626de340074080906d009bb4807c844b540024081040b000294801e08008bf02a7388026080e5750007f4801ed94ba000100800de51327808080080696500058082b00800407030de0800c045138002a023f94001a0800751021e8080340748980020082934d000b988030022b58012ab9d9e4001e08000972939e8800c19aa3005de080048156a1dc806401ead4002c6eed54005a080049d01fc40802208000bf05988c801a080149f0010d880ba080044300359c80a09d6a4c00f60800ab53d09c880961a4ec4008c081a0290003d48054080013d0173fc800422c86c002c0fdfc40016cd59900068354020000c0803dcf000a78812408003730d1280808a46e63c002c0503740042,
  0x803335027da8800a0f272400720e6670000e085986f000034807057939c002a080c371007c20800c08ced3b00001880180801cb50d98d8800c080276d0099c080780800e5900681080020810127000134802e27bd9000143dcfd8006608017e900445c8030080158321484480043eacb4003202ff9001c80882b3500016081aa96aebc016e2ecbb004c80800161023fe0809c08012bf020be8803c08016af02aa30800ac8d0fc00260804289004e1080040ab91800600801247136ab88014a30d200010080db110027c080120344ac0006081fac90001b0804a0235ac002808004bd07845c805a654a98006c08072cb00c12080189756f000860811299000b14801008017d5006abc8102086b3290000c082720f162400ae08001cd07190080960800209009ff4800a0801c13008f40809c080019119b82880360802113003dd4807e02ece0013a03755c001008091bd0001ec800e,
  0x802f410021fc804408003290052cc805e08006df00255080060841e490000848020085c3c001c080033b0235bc80e0aab564016606f900006e08308ad0004c48072080062300914080101dd8a0010408001070354f885080805083015618801e0800a8b037efc801e08000072b3fb0803608000df0143948078db6174003e02d3880006080045d02586480ae0800ef904e4708006080045504c2ac8054083d6e500019c806a08000e50125e880260801e17000cc480d6210810010208001cf08003a100a71d008a0800871002d4880a4042af000760801ecb00684c805c0932e400a808006c50046dc80042497a4001a08001a312e44080482319d0001c91a4d80030080120d02bc08801824d7e8001a080059f00fe8481da0800083152f0085d008003c7201160801808016bd0043f080c40800185080038f0466690002152ac400100805fd500a61480240fb40c005608001396c1b5080e4081385f001ef8816cb774700044,
  0x4def8002c0800b89952c10801008f1f0006e031c94005894d79c01140800755004a7c80b60804c9900181081244704a8002418d920050008385ab0003a080724f6cb4003408042dd001ecc8030080007f080013d09a5b50056080472f00faa880645a6c0000549dba0800bc081c17b0000a080160815ac30007148030080006d08000a303ad7d002010a7ec0028728f7c002a0800cfb115050800e08010e70035ec803616fef800120803ebd008e6c8036080411100e73880ba06a07c00340807a2d0030e480840babc400c80802b69002eac804c1f6ddc01da080018500d00880d80800dcd0027d882420ff0440336125e58003408011450015f080500807e35004bd0803a0813b0b0001a480120801bc502cb6880240801b2f013d108024080188f0033188008080101f03ee788042081c8a7000fc4804e08017d5001c7880a6083988f00009c80025c9e2800760800185026ed4804a0507c8003a,
  0x803af302bd10802a082803d0006cc805c081ee110007048058080011b0160bc801e0801e1300aed8802c0835a9700068080942db178006e080008b5377ac8076796ad000664afc34002a080021dacfa10803c0ddd18001208000a711d87c8048080c0b3000e7c80180575c400360800a49010188803e3a7ccc00404372bc00720800dff0f3108801208002c55724848018a733dc00542db04c001408003970262f4802a51a8b0042607422401a407dd6402dc2b3fe4001c01e4d40008080245f001e148052060708003c080016736db60804e06840c007808011e7017c64801e080011908001df13729900200816fa9000908800a444354000608004a9005bc880480e36e80096ce7cb400181c8f3c001208011a54639c8800608638ef00011480ce087464100004080101e6720001208009a9005db4810a148df80144080006b0431e080420800445006854800a,
  0x14854800980802f51000b0880600cb398002a0806ceb0003348012080180701b0b08136080f521003f6c820401f26c01ca08002876ed388802a42aef400220802813001530801e04431c00140f864400fc288dcc001606a7b800aa04c7bc000c05bdd4002409588f1000014802808000f1275d6c805a0807b19002670800808004078e49e080be19c8fc01f801a73c00b6080733d001fa8805408099c700346080dc08000ef322cc880600ecf88000608035710071ac801405e63c000408045a300039c8026081495f000220802a0802b3d021ac4809c0800827001b44801c08087dd00438c801a0f1c7800120801c4500ac0c804c08002b300b5d480600801727003564802c255164000c0f66bc0054080028d080063d0062ed0120082b6400d208028bd00e0908282180000b84028c806a08010bb02f7d8842e08003b90676248004080116302c3c4803802de74002a0800b1b00a4f08010,
  0x80138b08d37c803c0805855001924806a080976f0001e080320a0fb55000014804e0704200016080079f02cb14806803286c0006b7261800520634bc00240831b310001748054081f5110004bc8002080055d0c4a00803009b47b7000020804c0804e1703ea7881642b0940013c0800b1b001428800208036590013f483d201d0600030396440000c028438003018a3b801a4bf8000001607cca4007a09a9eed00002080464b546c0042080555b014d908024026838001e0f7cd400601a65bc006c296f7c005c06782c00fc03826c008e040878003008000f11ee29880300800751002508803203ad54004e0800949002fc880f40854fad000240810405150800706d00980018134b08000c080016102cb5080a8080004f251940803c3ded68003608003354cbda4807812abb4009e01f4f002260806c050043bc8096,
  0x4765a40078057174001e08ac4c9000018808a08004d50632048054022f44008a080841100d03880606871980384434df0007e1d5854004e091db8001a080a4cb000b6c803c08001d3080023907db8500de08008690055f08070395610000808004bd02f620805808006b904b9f0802c071d580012081143d000dfc801e08019b1090ad8807208000fb0804ec80a80824e650005848060833b7c00162d331800c20805fcf000ca4805a3114a000100804b310232808176080157f03e59c80a02df8f4010a100001f080010f0eeac100a00ee200000e5b2f7400106b745c000c0801c4f008484803e0819e7700011080220800e4b00884480689bbe7c000c08001a50596bc807e0b1418003c08005c90800745002d51002202c1fc007408002950085fc82f281b58004e0080017502514080480800ec3005e50805008008f503cd30804c1216c80044178930001808004cf017740802a,
  0x4eabf40024501ee40018279c4400100800bfb0082bc8050d898ec00100800101154f14802608c3adf000098801008003290065288044080016701550080a80801241019c30801c0808893001cc880020800481006d2480780810bbb000154800c04c73c0016080074f01a4c0801a33c3f4004e0a453e3000010801808001f30820c0809c0800c2f0cadf8809a0801ab1063234806c0802be700fa8c839225850802580801a6905bdc881d40800935015f80814a08002811bb3fc80580811cb9000474804e080074b0662a0807808037d503acb0803e08111fd00512c803008010fd00217c8028087658f0000248032081653d000160801e3ae75400247d6ac4002e08000c708001b704ca410018080020b008130804e084449b000444802a0800d0316bba080365a6174000c96837c002608009ad0064d0805e08011ef0202448044d98d340052080037302eb18802a25e1d400ec083bcdd000064809a06bda801760221cc0004,
  0x80e2870002d08044b602e8001608062ff0042cc80f0080020b0800241010195000c08037f70064d4800208009f71be080801008021c100a320800e080a597003514801e0800f6b2556f880b809997801be0803be1003844810802071400042a7c740012080007104182080020801ebb001c64802408909c00281e185400d4080102b02b53480280801e89025134801808096e5007524800e1000025080003b1fe20100342d8778004a02347c00a677cfb8004a080871f003ed4801eaedc28000a080049308364c80802082f4000a080127d001440809c080e1d1000b2880ea12507c063602a618022e080188505eca4808c08001755637048036080352d00b5588006080115914cfe480122e17e80016a1340c006235f3f800420c1aec0012081e9d7000d60803401c968004a0803c1f042c8c80286a137c002a0802113002d0080026c3a0c000a089843d0000a8809e0533540030,
  0x958c3002be08c99c004e08a265900006881260639bc001c080005903c6cc80441714b4001008007797b5c1c807409d4cc001c08145f30002c480901e0e1c007a08038e301bb78804e47122c0010080028d247224801e08054530002a0801e08005bf005cf4807e0883e390000d8806c080157d0701d080083730c00036083a11b000074800a565140003c164f88004e0846ecd0001148080080003508000971e404d001e0801fb5002710852012a7d000e4080bfb900016880c608001c108e17c801e033120000e420434004e226168001c63d1100020adaf7000720f178c0088c3747c015e081aa8f001540804e022bec002e03eb68002c08000970a92b08136080010f08001a313bc85001a09f9dbd000010801e084911100011c800a02ca00000e0967c1100001c8034080032b3865bc80320802383001748802a2d7da400dc08000e3078cfc802608007c99c5a4085c8,
  0x3bea400360638b800926f471400360c2428000a10d3f4003e08037a9039878800a080170f02eaf48134080a5cb00151480a6080017f9da370806c0800bfb19582881fe0800c41002a3c81460803cb500043080605745b000b4033988002e0800359010f2c80360804c1b0003008018080015b080055701eed1005608000df01b08c80400802e0d09486c80660523c8008408009894060b08050698e90011ad02554036608010a33fc8908022080030503d7dc80d407ae040012a37120001008001f300c60080540804c930019f880320800035068dec80e28d33f000120800be10083c4805c0800029080004f623f8d00a049017c00307b78e400480800593d8144c80560800223019ac8800a0a39bc000c08003295e9c748056080fe2f0009e08004080014b01e94880483098b80060080003b177bb8806263014c002808001a508004e101ad850050665374022c08b46bb00002481040803cd1054e8c8072,
  0x2431000040801e4f02e788808a0805a2f0010ec80080800aa900481c802208013f30048c08072440694003e1243a0002a080095f06b9d480ca084f1bf0000488300040f9801564e840c048c080087106d284801a28150000241012d8003c15e8c0001208000e9080016702e4450028080222100095480de08052a50006908012025b3c0002080358104364880040245a000265cae44003c39799c000a0800593014e6880080805551019e8880720b9084003c080296f004c64800608108110005f0804807e700003011fda00012080521b00531480065b02b0013cae8e68003c1e8e80003c0a732801200804be30004f8818231add400d86bd79400ca080030101728081be0807e2b00513480600bd8a40018848054029408048b9005ad481ba0800b5d2c93b8804a0897fb7000034800a080564d002a9080320803b7104a264801cd1859c0048,
  0x36c138000820000052e8bf8c090042128001004fa88006c080015d08002e7060061002c08004ff03c538800acd33d401b008190f7000bc480aa0804adb00038080a612e364001e0801ec100241882ba080295d04ffe4824608765770000c881a20800c2f0028a480aa0800665471ce0800a08038d700957c80d2cf6528005c08029050a64f080120252ac00340800fa7005604801e08023c500ab188068d54298000a5b4d54002c081068b00361c80460800095044d608020080004f08c960800a0899a6700003c80020c899800244cc1c00054080062b002498803a0528b403b4084547b00006c807e9ad640010a085623f0000dc82880807f5b00755c8052058458003609483c000608004cf00ff008002a7824c005a023548003c080072700937080660815db70029fc800a0814ced002610804a057fa400420800d8101271880100800551b4f8e8801e08069d30008ac803e0811737003b0080a8,
  0x8002b3608148802408002cf59f040803c065a48001e080a6c9003c9c800610d880009e080013365637480ac0808c3b007a1c808c046d84019208008dd665cf0858808004490810a0801006f780000608020a100ae2480320800611004790801e0808fb300440c80224ce6f00036080007f08000e301bc85004228d820003611a7bc002a10b8a0000c0804d2900f1f8803208d157f00003480340801b230091a480320b30f8003a0804729000cfc802608008bf015ec88078080952d001978803425fc80006008009eb00a2c0804808003130077108018080025f2f4f0080060804e05000d5c800c0804ed102cd2480a80800053080006113446d009801fffc000608018a700b650807e08474fd000394854c0803e2f04e41c80de08008bd6d6d00813654813c00020f38b00094029f58006c080058f011c1081208f0fd0006808001a503148080300802e57005e60800c082df13000ab8803408005fb645720801208099d7006b4c805a,
  0x2a7f8001a0d8d4c0018080021d036c1480062dcff8001e080b0690009c4804606da10003c023d4800260802c6900226480a208026290948b8805e0f7ca40014c892ac001008004451a27dc8002080ecad000200802ab9029c001c08001510608348020080154119fbac800610ac9800b40800089326a40805a08107ab0001cc80d20801ca50764f8819e417c0400040811fab003edc800cd13db40002020308001c0801cb5004470806e143b24001c02502c00020258c8030c08f020000a0802cdb09f2048002165e780052108ec403265546c8011a41764c004c7e554400060800ffb476f40800608000673b25cc80125aa3b000140bb5e8000405bf200096d8af8c007e080830b005838805001de2800180593480094080001d0c51c0803001a8e000e609bb4c00160800065d599188030,
  0x4308000025293e40052080089f00301881be01c8f400ac0800377cceeec848835c7d4009c08f9e4500001c80420803c43000ad8801c02d60000ce98423c001604d50800d4081e60b0000b0808e08059ff000534801e7b5658000e12c004002402156c00100803b810059c480443e1bbc00349f7824000808005a7036554803408001b108001f30aed45002c0801aad000a7c80400802f2900282c800689a2580050080044f08004810089190078080152b004738804c3c2940004e0c0b4c005a081b0d70005d080ae1ab2cc04ce99214802be0c651c016e1c21e0002608060e9013d3c80960804c4b03bbe8801e080adf30001dc803c068e3c002a0800e7d07ada0802208000bf04ac1c80085c65cc0024080b8130015748048081d86f0002bc801e0816b95000208803a081cf8d0000cc80020803e8100c440804611b8cc002a0377a0000808008c34dd1908004,
  0x637b30045e080683900086c848a468c00000c08b51e3000018807e0803299071e74800626bc20002408003770095888002080008308001370394e5001233a27000340809a9d0033d8808c4a1df0001e089c84d00002c803c08063eb0003ec800a0803f7d008088803c05d4b000e4344a18000228004c000608559ff000328801008161800380199d80052212964001a3fbdb0007208031c3092c54800608000d3075980801625dd84003e275c780016080b24900077481d0283c5400a008035330055bc81d608012cd000fe0811208001150280d480980800d0100b9ec82382fca3c00621367a800160800293080038b0069fd005003522400e8285444006808163d90001948196033f000006c0b5d40032032870003408005fb006528801a0877c170000348010080085dae2b14801a1334e000fa9e523c002a08f298005c0ca5e00010,
  0x6f9a58004e32b8c400127ee9f8002e080079d02223c80120810a75003ee880060801a0507b51c802404254c00320800b2d0896b0804208555c01300837a2100008480ae08002ef06ec7080423811ec009e025910006628a504001c085211d00008480240808cc500fda4801e0811705000108805c08010bb01801080fc073738000a01a49c00142f7c34000609e5f21000010805423f13800246f1a6000603b9da0010212dc5405920250980020bfdc68002803e7d8002c8eac90000a080018d08002d70182dd001808018eb006bac805027236c002a12ed28007c08001d39c43e0800808001f305e670801080be30004a0802ee7002aa4805203d8180056a16864003608784db0001a08018096a63b00001080520e9cdc0048c67194001e4dd9000030080007108000b322a6a1003008000ad028bc080920813b6d001b5c80a6,
  0x8517400521230300008080375d052a808064080004f757218803020e188000c080df5b0003c0800808000ef364a908024080481d014c1880300811c71002348803c02173000b210fcd4002a08a2c7d000018801e02693400060882e7d000030807a080047f083f5480160801619061d108014312c28001e05b42c00de0813129000110822c7890d802340461d00008045e0002aacebe9c008c04bb9c000a08005ad8a678080440dff5800482448b8007c0800061080012536dd11004a080018dd6441480300801f3911f4a48058308094002a1ba5a8001443fb70000c0800989006cc88096082a6650001348030080092f0082dc805836d6a40006080223902dbd080ec107a9800187a45c8001058d838001408046430083e0801e0800f7f1c9d8c812c04237400160800e9b03096085e20801af3003eac800c0b37540002080259d013400803c,
  0x8012d1009030800602d99c00de160f38000208397e500004c800428928400961c43100014554ab800b810001d301cc6880240203d0003c08a34c9000018802c08046c7003da080160805701002a5480600b4b7c00b60800503013c7881b40806c730002a0800e0800277017f2480ca0801900018080011b0ce9408222080038b01dbec85b448372400180801d5d0e5dd480360804c2d040618802a455854005408004270089ec8004058f44004e080d9450046c8800cb0afc0005601f31c004c2e5864000e08000e9cfe32080223642fc0042089f181000018803212c28c0034081774f000a8c804a0800139080017f01c9d90060082df9d000488802a0800f6760efec809c51f46c002e0801319035550804208058c7001f2c806e089a46900005081e4080366d000468815e08001bb3edf5c80e40800acf19628c839608138c70026988172085174f00003c800e0800e6b07d1e880120801949002ac48030,
  0x954739000014805843176c001408066e30002a480106ff6b4000e0800d55125270802a0800ab56af8c4802208031c303f6a88032080100f3bbf1c8006c4d3a8000a08005db02ecd480120696f0002a9a44e400260803983000d30802408c3637000058800a080027704c50c803806a9dc00040800397173b8c80540802f110278ac80240d86540078169b5400560800d2d088db0802a27d78c06c00804b430006a4800402e85400420801aab00447080125ffbbc00140819097000f1c806447f67c00140800e17001294805e0807a59002da880420801c4f001ca480860801b4f0014188094094b600018080894d011250800e08006ad004cac80460eb248001805d738003808001f3225c58801e0c7e6730000048046080b58d000c608002080002b1385e4801c0881c4002a080189b0013b080ae025944000e080486b0029a880340800445036e708036049d940050104fcc000a,
  0x4c934002206bdd8018e08013d500eaec812010048400700800f2900b7848078080333500201c81b20800e4b0a96a883520893d1f00006c8038080023b08007b5006825002802b2b400d2c1a520001211640c007a08000c51f88f880183531280090088e580124160ad0000808006a353b3a0800c0c0508001c553410001e97e87c000608b848001a02cc54001c0801639002784802a059cb80008ab0758001011845800541137900024080aa8d00478880441395a002d0082d245000740849811e5b0001e0805897000544802e10ff0800066ac1c4003c082ecc900012c802a01d46000840801aa700136880800802ecd03f7a8801c02b7a0001408145e70003e8800a024054006c080c3ef001434801e059550002a07d67c006c08011e700978c8072080298f02c58080300965a000500804a0f001180801e,
  0x8002cf080042d005cd5008808046b1005934823408027b3002934800e03d73802b8080c7d500032880160a37dc001e08000c702d78080540801367002718802c10f780000c088bcb50000c8803601acec003c0801f67043ce4802e080402504bd988018099d98000e60e464001e0825ab3000160800a0806023012f24803808081a70077cc801c0800e270060e4800c08107a5001c74804a0800359138da8804c08004d50034e0806008016c30014a0820033686003f0080029539d00081a808032ad012d5080f8080302304d3c0801c083dffd000258806226e0ac00a608064210009a8802c0642a00040134220004e5dfbc400505c3474006c086a2ef00010c8096022de0000a0801fd302ce74803c0e79240018080d78300351c8024080061f1886f480863fda5000301c34500004080017f0176e8809202ed9c001c031eb4003c3c00e400061874b8007204cadc0014,
  0x23d60000c60807c7300540c80d4080c2ff007ffc82260800827011280809e33fd84004890360400f608e751b0000288004068040004a31cdfc002408135c00be0800ce306661884680c4c08001e0801b910038dc8032080006b08001fd03ecc9001e7f6e34000c76d95400220803e870004e0802a0800b7b001464804808001c901e234c0260c91d0001c6dca88004ab706ac0070091b62d00002480426e5500000c077f58000602b8b4002c022f34000608006dfd0c2388324080316101ac90804c09c396300001880a408063b300065080060802c81000a6c8174080055133e26c80360800cf108b7f0807208034bb0044bc809a0803dab00064883fe48a9e4002e64de80005cb9ebe8001609482400121163e8003c82c500001a08572c000a1dfec8002a236bbc000c0de2f4006608001610fcd8080422ceee40008,
  0x80007f05246480482c130c0078054b6400360801bbf08910080aa080041b08005810097ad003c6c6724001e01d2780414080074f00259080b4079ef8009c08037490687d08004083325900004880020807d09005bf48070080011b00dd1c801a0802a8b010c908016873a5c00080800bf50017ec804208015171694b0800a0809d2700108c808c52990c0040080038f3b75ac80780839edd00015c812821256c015a1800005690cf080022440e4001614fe80008a0800af11a0484804e0808095002850807282e714006c081d07100018c847c08178910019dc80580800d4f004b248098302d34012a080280d000eb8804808007d3002f5880300a24980068c3a8f8000a08003fd00f9cc800c047d3c00140d17ec003608003550322288004082a079000060800808012af01315080a20800d2d055ff4800c080fe570006bc800a080c047004c20803c023778005a897cb40006080004909af388054,
  0x80109d0e67fc807a0370b800be0ae0cc001a1ecb98009a08d8853000024828a080015b080019102ac71400a8cddec0006090ab0008a0805189002484801a0435b80004080215b0228c08020080013302be808034020658024241556402f80642e4003c0379ec00082575f4005a0801369008eb88022bb5534010e080018d08001af08503900aa1d9e4c001c08001372ff3dc8036b16330000e0801b83016e4c8004080794b007e6c80440800dc94f6bf48048d470f4000c334afc00b8a5414c006801fe9400460802573010b90821808005b34f5bc080483a2050000408011ab299688804a027b740078a7e83402a024692c002813e4440008a9192c00be4a485800320b767c00fc2cb30c00be080006523b1d0817a0801d63003fb480c26ca678000a080289f009d2c804226cca000485bd5b00012,
  0x1d8194003c5491bc008c084a2f30000f480a20802753008f2080460b3a24000e125d380046080014b00c744839810dbc4004c080ac39000dd483ea1cad3000080f58c0003608abe400fa080022300ada080903036c0000e6f32b4000a080015b080028d0652b10056d30a6c0052080021d112ec08002080014b0507dc803a080e419000348801204272c003801fd44001e0800737028598819604a1b4001408023f906a414803c1207dc0046080332f0032a080441f6208004608059d100453c80e60801feb0083c08124361de805cc080049d005c6080a8506a10005a1d3a34002e080006508000b5054a81000608895c0024019bcc002a08282d9000498803804e0680004080014b02baa0800c080006108c0e880b00804f250012e880461000029d12a0480c80806ae7001784801e082c611000050802863c54000fe0800b5113a85480421b04400052,
  0x1720980020035818004e05f9a40016080015108001c900cc6100f204b18405ca08001f34d7118800ac7977c001e01eaf80086020a5c0040080d7150023c4800c08001614ab4dc80360802a25047c58809c270b70000808000c5089c0080ee0801a2308efbc812c080007f2cbbcc806802f27c0076080062f08006a10043b10038080a07500ade0803408380ab0006188036307be4003206b1f80006080285d0008fc800a080b5e700bb088026ce590c002e0a09e001289a4e30004008097eb0009f082e20801c4500143481f40816bcb00188c80dc1169dc00027b78b8003a14c7fc00080800f4d03b54c802a082c0710000d08030080016f01a81081ecb4a2c801cc0800e090456c0801a080226701b104804c18168c000857ffdc00ac0837c9d000264801403036400120800679006ac0800c0800d2d00950880041a95200048080135d060db0802602d5440028,
  0x159bdc0014044554000ac4d8e0002c0b475630000088018051088000627ee240052080052700eda8803208087a90044fc8046085e945000078800c396ba00024240588005a045e7c000208005fb01bee0812408002e7004ed8802008000b31fa8e880420f431c00c002d3a4000a077580006c083b3150002588032a98b8400281bb4e4003e01a84801020800c2f064604800a42ebe0076a03afdc00460803bc3012000802a080417700099c8008080027708004cf008b3d001008023c9004fa4804a3854f800160800851243dbc80300801525004a948036079110008008072b30005f0808a040ad40028032a9c000c347b14008a0806f6500e2208006080002b080025f4689fd00320806d3f000350803a08003a9080091d003ead001e08002dd3819c080020834705000194803a08000ef018d388062044e1c00586570b40054080009501aa0c8020080a28b005dbc8022,
  0x8000c113b828800e08f404004e0ddcc0004e08050a10025f480220806511018ea08030080002b624300c04a1226b400360807d63007000803408005c9016698803c08006a32ecf2081a6080d51f005ac48426080baf100ad08830c080142f0013708064025ae8000e0819009000f1c805a0813c8700023880460c354c00181de2e400562cb4f00024080019108001df0153f90058491e380084ad7bd000080830ddf0000e08010602040007208122ad000174801a0801039005f18801008cd615000018800e033754000c02ac4c002808002b3cc85448050080f89f001d24800404b1ec00063e7e70003c08070270061f880960b8b3c0030cf477c006e08000ad05d490817208007134f55ac80720800295080038b009bb9009208049b5001174801e9fe1f8004008019492287688078251dd8005a020ed40074124f64004001fb0c00aa029488019209a97c0514,
  0x8008590351f8800a1556c40012214e90005c0800fef002098802808023270027a8800601eabc00180800067252c9c8002669a7800820800eb10074dc8096b2c00801fa0a0b7c002801a9dc003609f8280014080c17b0041608018080035937e8f0803608001c9031d3c86701e42cc002a0800599017850804219b744002408018b3018e04805a5aea300008c81bc0004601f8fc001a08015c100110080520800223080033500e1b50062080269b02a12880480ba568001e2b690c006408000c11a74bc8002080060d00ec008006026ce4007e0233f800b8080088315d8d8800605ccf400060800829001ef0800e08013690073fc801e06c008000632bc0c00640f66e4006208016e10f3580804c08002b30218e8801e08087c500024c8038080028706b7ec80b20214c8003c080001d0800067199fe1002004826000460348b4004808000bf12f39c8006,
  0x802f050020a885221b21ac015a8d81000012070554006e0801ea104d600800a080135d0f30cc8020452f2c000c630904003a02a4e00078080045d0332708008080fa3f0002e080cc0800a6f0020d880760807079000564803e080069d0140e0800a51782401640800a7b0f96948022080017b015600800c01e5e8003c08000b308000e902a811013a08060bf002af4846e249e2000100fea0000a408057230014d8821c05e180005a080c63500013c801c08214190007bc802c080730d00280c801ca2c084001a0800a57002db080ac08001992ff32880264da844001008946c0032080855d00380880460800295080033702007d001208026c9002a48806644520c00960801d3911be00800608005ab03cf3c80620a9a300028309d20001e08040db00501c80180741fc008a0800107049b60824ca351c803d408000492271e08004083cd8d0000a880ec080735b000f4080480800ef90032508084,
  0x8020690259688068823388000a200f4c00d202dc0000c8265ff0028e08002511e126480160800623038bf880180804a0f0060d88008083398b000088801e6d654c002a08bb9800d6208c2c0050080329f0010c4803606eae0002e032a2400360ac3f8000c08008f90501c0805a01d5a40060080017b0b2b9c8192080061118a638847c08a079f00005080466659f4000e023368001c022770003008001b708003a1016ad1021e01e8540076080cbe9001e788078080074b53bd588078080ab9d000168802a0803a030027fc805a080283d00102080380800a49070a90802e08000fb11bf2c8032083e7b300035080462f08ec001e08016ed05cb38804a080284905c4448024080385f00c9ec800a08022e50300a880140800cb57e70f0801212c46c000a080189b09b1a880480806629000498801408000830508a0803c0800265021e9880400802197018828805c6b1f7001f608005d10210248026,
  0x1b6f34004e144338002a08036e9000a6480300837dc0034080023b00c59480440801499006adc8036080029301bec8807e0c3824001e022a500010080007f080010707047100745b5fb801da0c3eb2f00000481ae08015bb03da5881aa06417c007a3c8710026406809801da032ee4006405232c0006080007103f3c0806ea2200c0036080028d02bbc88028080074505f4a880020800e3b0019b4809a080049d18ba30803005745000320801a3502fb54800a08001af0800287008449003c08012730017a0806e4be1f4002808002650118bc805a082d6fb0000c08026080139107d71c80ac02151c01f40325cc00a2047330009a206d0c000e08000a3025f6081a2080094902270480540234e4003608031450007988018080008908001b706dc390132085cb2d00015c8344164d8c00420686c8009624e884003608056d5001430802208020b900389480020800e6b00255880a0,
  0x11027400c208381d9000188803a85079400ba0e5d4000420803c6b010b0c817c060034014408002b338441c85c40801d230af7ec801e042d780058080115902ce68800c0802a830006f080860807faf009cec8072241b4000780f30b00012471b0c00046f8fac00260800067080062302f2a9000a9fb4cc004e0800011117ee880029babe40064080003b0800043072805003e08093010016a08058068190008a0ba0cc001e0800139040ce080360776c400440803c1103e0ec808e08082b10026d0801e08001bb02c46c801ebf8bd8000e08019a300414480be0845e290000c0802008005c900f50080d008136c7000120864e0801e4f00ee7481c8080010d01cf1480727c44f0005c02e6b8002e01e4740018080619300638480600807441009eac800808e1629000044801e0800119062e008034080095f02d25880120800e6b0019ec800c08013af13be4c80980885ff300004c8066080004927f2208006,
  0x8033fd014244801808613bb000234801a080123724b4e0801208018e5000e54803c09d0cc00de3da798003608003130418248018080a9bb0003bc8010075894002411691c00180801ad500dcbc8042ad9df0001e080e1fd00396c805a033ea0000e1a690c000a080541100d530809008000670800139054b11005008e6d37000010811a0830d7f0003348654080004f040a2480ae32b718003c0436400088410af0006801d0200012022f94001601b8d00042080030100a88480780801c7305c97c803c01d5ec007808008cb36a344800e0801f0d0013a8801c5bd460000247d24400040564fc007e0800b3f019f988006080069d12c5dc80200800581016ebc804806c6640004080018500a73480360808405000558804208039bf001ddc8060080236b03702c800e67d1c8001008000c504f098801820a0d8005c08004810204e08048080170f0f7ab0803408006bb0492d8807e,
  0x713a18005a0800c6d00ce7c8068080113900f59c801208142c9000700801c0800ae50244c8801802deb80096080013d9781d4803247883800300815f2300014880d2080009542147481a40837df50004cc806a08023c900295880022c74b40016096c18001206390c00180807075000bc480060802e5b00124880ea08016b5031ee483082dbd4c022891d55400fc08014e7029f0c80a0877b3c00f8130d740064082f3630000fc800c0802ed3003c6c802c08018ad00dd4480423715c0001004c0e0002a1bf90c005a0801021015138805a08643b700006c804208005fb018960802a080001d0c3c6c80a80c8b44008c080096b00296c803413716c00082d2a7400103248c4008008585ef00016c8058084bcbf00012c8068a2da2c006a0806b23000ca880cc0890bdd000060801e0800cb924e904801208540c7000240830e0814ea3000d6482b61a581802c008455d50002d8803a,
  0x89b84b000018805c08005db50011080e24ab17c0194080683b00607481980812037000134801c08789fd0001a4806e0803d2d050780801e080050b01007c800a0801517282210801408001a5080089b00bb5900040808f4b000300802408003d728705880120800083080015d01b27d01b208001a31fb430849e09dc1c0006069028002808269bf0003488036029a0c00860827200016080035b00954c800c098ebc002408022a3001bb481b80cd13e9000004806a35bd700162a3d22c004a08000e90204e88042026b3c0016175188002a0800709003dd4807a08000a704fa008060024f40001e081e92300008c801e080080f002288805207ca0401b608000df08004250142f903c835d988007808002810225b880340800dab0078f08048024b4000da1271a4003c091b3690000148040cdc0a400064f62a800082a8eb800420806f65000364803c020dec0018080eb0900075480360800e1d010ba0801c,
  0x306f80036080a6f1008c0c803c080c77f001ef480888213940018062154014a0800e751f33e081140800097151de8803210dd0400cc080b6b30017ec819e0212c0000a3c1fbc006c0802e9d02bf5c805a02b020001e4f7d9c000815d724002a7bbb00005401d378004201a324000408174a90011648006080016121b4c080203827800030080305501e820858e25c154018c078f2c00601b823c002e0800101117c90802a155d3c0048080c9b50001748018080992900969c802a214968002a08023290d836c80260800db7020738808e08395cf00036c8002080038b02a7a8804c080087101329080cc081e5b10000a8802608cf74000a0801ec5072e88803c0800059080007f0281a100481a16f0001e0800175080030500e94d00060624a800ea080010d010ecc8012080134500153080080801e49003d408036034bf40028080044f007494804202f580000c,
  0x1789400036037f1c004609679804521eec8c0060082e5790001cc8022037b60001803d290012e51bfbc00acb7a3ec0032032e78000c08004ff0046c0803603ad9c0004080439300c3cc80560b76a0002a08039bb000424803c0808981001694802a082ce8700040080ac08044530005e880124c40040048184a94002608009fd001b28803c08001bb35a47080160800aa9002ba48006080007106b5088050037f28003c08001af02eae0838801a55000140804d830020d880820e4b04009c080bedb0012fc82a0081f7410001ec80e641d2e0000c0804b3b002818804203334c0052080013937d760806608c6ac004a080f319000bc080060280c40042165c1000ae94678c00240807c1b0054748012080082900323880d608000e30204248006080cd970006f0800c4ceca80008080138b005008806a5d63fc02ac0809319006da48182,
  0xf134c007c361e54001208004d500d8608024729be8003e2c7bbc00960801343013c90802a0800755018ff4803008d4b401921255b8000c6b038000100f1fe000620b8354005408006a117b0f4812c08012730025b48348ba3e9c01f2080469d001298802a2bfeac001c021f0c0072102eb800240800e0906315080302752500042540c9c0006daa48000b40836d0f00007880a8d6da78003c0805567005610803c10879800180cc52800602e70b800325253a40010080043f01337481280812e470001048046080030501c63880fc06ea3000b41bd0f8002608040eb0010048076080159b18fff081b008001150ae510804a0804859023864807608018710313b0808c0c440800109dd418016e080219700270c80140811ed90003f48088291d14005c0214dc0012061f58000c022cd00048,
  0x1fb6400425cee58000a8882dc00060800f7f35e2a8801204008c00240800a13b8f50c803c08cc085000054816a08001a5037460800c2e9c780490080857b00322880fe051124002408001af080072700ee85009a0800805001cb0800608005150035ac807aa5a210000c064868007c32eaa000320800d8d1fce2c804602a570000e080021d188a74800a3e0e80004207674c005a080ab0100be38806008007cd10ff98824008025b1032208800c041610005008029d70046d0803408001df051d98800e08093f7007da4800a08a92230000d88050080c4550022188024123df0006c36d768004822b96801e4021720055226fa0c002c988ed4001e9b2c48000408002a5024f60801805b8f000140806601001e08800c081248700047080065ae7f400120807e710002c0802a06e104000a032f28004a0ef17400180800c7703effc800c,
  0x801a0500afbc801e08280570006f080600803029001770820c6e3a68010c080006108000b320f40100e61a43f4017419bf5c00301ef70c0006583be0001e0d9bf4001608000d30674588032080dfc30002bc8168083c5c00300d8ebc00c408008ef545874804204ed680102071934001e835cc8007a030ee40046080430f0027d8800e02d764013208009f70afe3881022665fc00400801445054e1c801208009eb00771080683fd0a0000a0800a8b11b83c80e40801f5107286480566b6e4800040805b87005d90805c080013d01e718804c0800a7b21d2c081760801051001934846609e778001e0806c4000e63f31000122713b4001e08037a3000bf0804c0804aef000a38802408005fb0034b0808c03a62800ee08035c300f45c81b6081a69f000a50808c01f10800122d719c0082080a651000c908002083554003004f03c0018,
  0x80100300c0bc80ee61a26802d20383ec009a0802417007560828a08dd7af00004c800602bac0001e24b1d4006c082f7c005208002ab12649880720803a5b00c4148044c7cb5c00060cacd00004080224f001008802008bd3eb00003881b4080cff1005fa0808a01a4fc0018265a0400aad43608000c2ef4900058039180003c0800c6105c5c881d606c7fc016e0800b47002680804c91b0d80006160404003c0800cfb3bd24c811c23e1d4012c0858ec00101e2a6c000c7a15f400f60576300098482380000a0802f11000834801209f792d000018800c08004b10753f0803608001eb0386ac80366b5c98001e08001c1029fac80b4080509f02202c803e080028d0269a8805e1cb5ac001a46e128005a0800e35015f7c809608004fd025cd8802a0800d5500a88c82b008002bd06651c80c0080025118c4bc805c3208c40028,
  0x800acf0a9c34829a10956800d808334db000628815c054310016ea6390400c008052a50003ac807032dce4002a0800dc700b940801ad122ac009403fb6400ea08008ef001b9081400844d470000d0803a0800be1371f04800c08001f335d114804e02c628003c10851000080570e000340800463250e18800e6584b400280e2ca400304f467c0078080157f01de8c808a01a5680224080035f0d4f20802e0851b3300009c801a180000508000975b9991000a085b240014261b3c017e044bf800925f61d4013608012b50159d880ec067810007202ea440052080438d014f2880a80800a39006498802008047510003e88012021f2c00ac080018d08003df03f69d00a45b93cc00ee08010a500c0d881f208532c0036378588001a0c1a84001e08003b3080043f0045890030d1edf8006a0420fc003002d4440002028ea00006,
  0x1d5b800249f67c0053208005db0a84d4800c0800b1b04bec4804410bb9c0034080157d1e0bf4802a080015b0b4a808006ac47cc0042080b11f000150806008159ad000e108002d3719400460801aab05c0a0803e0806d7f0068d4805e080051b07879880022a0ea4005a085534f000050804605420400ae2495880158050cd80180081631500056880967d333c017a1654b800ac4d2b600044080071f02e47883ca08043f100a35c801e0b6328004a0acfac00461b7788001243bfb4003ece3138003c08066e3000710804204d6fc000a086a77b00016880360800bf5071c1c80061000017930300806c080080507c87882701757b800c60800ec31c1f4c805a080876b000708800208812c00820d2c00000801a5900030080187d00905080880805fcf00318080a4082e0150000688010129ca80026309b44004208036590029a880ae,
  0x803cdf001cd4844008002ef0bccfc8082568248002cccba4004561438c4004e02375800220803b11000b1c803605212800420800283057aec80921c1560000c080018506d408800c08012233000d0801c996b8800080460280034083284b00024080080340d0006415493800320868a55000064805808028bd01d37c803c0d7454000c6268bc001e0804969000348800208000a70cc9948430081b90d001c44809e2cf6d800640bf8200008041d70000408007b5002958801202c64c0080080340f0013c480fa080041b0f4830823a08009c70160bc810209df98005cae7cc0001c08072b3009648801e0800e710027fc8002116228005a831ae4003008001d308003a10359cd00101b594c013204fa10000217fe34002820bb840044080222b000a64807c0f7af4000e0812239000ac0814408287750003b881c0080017f1178588098,
  0x3561d800a4084f7650001f0801625a4b4005608023c908cac88016212cf400a8878bec00840566f4002a0801877058260802408001bb02686880020800a9f2740f4802e08013af0b1708802c7cf82000d008000111d4c00804a07298c0028a453a4001a08021e9001bf88046204c0c00200811f59000d1c804c08008c3001dac80a205c1c002466cf39c004422180c002a08004fd3cf5a8802a182d7c010808121e1003e9c80ca05cee004ec087b85d000078802a0322d4001a66b080002a080136d0033f480042ad074006808011c3147dcc80720495b0001208006cd002d8c801608002ab1351e080a8080462703f5708012080101f0010148020447dac0034083d24100063c8062080d6ed0008c08018191210004208062e9000f1480a2080ede3004408808202735400960800577a37088802a3978240018080025100bd6c80743f20ec0088,
  0x800a9319de1880402fa8b8001a184de40010080a373004a4c800c0807d450017648048081ad890000e480384444cc003008001513f397c80e80801cb519a67c8014455f9c00460a79b800720a7fac001e5886d8012811f378043c1b7fe00050080071f11510080300805455014f60803008001512568408018118150003008152a5000110823808001d3222540c1bc080089b011208804a3e6d1c001808002e30206b480461c3cf8002a08012470010ec80a80800da34af1fc80a208b883700003080800606100016080017f00e3648012080dd3500024080303827a0003e08128bf0006d48028219f0c0030082715700065480d22e9f5000a4045f0800a808754990001a8804e049bec006608018b900d270801205fcbc002208012bf0d0a2880740800133010f40802808000c70130b0801408011fb0012e8803ab455a4012e0804b0700f848828e0311d403e2,
  0x8006a301d15483060969780288082c9fb0001688372080b72900018c80303297cc002618b588006a03752400140808b93005584803608004cd00926080040800223293e68803e08042b50013dc8030087494002a47651800240804c61000320801206c38c004814e0c400845e2b14001e18ec18004203f34c000a2fcfd0005c085bed100002880120822ca50002d48046055ff800b62a7c54000497d214004a8ef7e0000a08001b7049314802a097f68008a0e715c003e10db780760080002f223038801a080abf500b114803605c9c80006150b3c00300bd7ac0024057be40010074fc400a88ab19c0014080020b2ed15c8006080c4730038508024080576d00222880940803c6b01ca408024323c88002a08001cf14696480300801ca305c844819203b2e0002638e66c00360803701001aa88048,
  0x800c5f006e588074085a26500004080048b8ca8005c080107b31150080280803a2b043170802a18b6c4001213df58005cc8c680000a03b52c00a29b8c980042080b04b004b3c802a085d2c5000030809643c2b4002011ed6c000612c6680046191d2400181000029a581e4808c6286ac0028114714004208012731b2d308032080201b102c6481de02e5f000540801faf07f038803c08010872c7ab080a2041a5401280809bcb0021d4848ad83258001a08054b300a3f480520800d7905bef0806ed7ddcc00120806899003e908054157e380058080354107573880840800a7504101080060801b5504c3d480500801edd0008bc80166eb6f8005a08008bd0023dc800e02558800300802e070222f8802808009f5788bc88024080ae490012f08014049328002809a2d800740801f91000c5080c401b64800260a9e4c000c0803eef02a9a48058,
  0x80136d237f288006085407100019480246f517c00820812bd1000150827201a84c049c303324003608009890122888090096df8002408009eb02ac008120080059319c2c0803008002810104a0802c083a96900009880760804253000ef4802608016f7000f50806608197750001b48060088f35d0000a48018081a1010000f4806a0866617000240800e019b740042080110b01c0a0800a1e54540002038ab800180800aab0cad68802e08000130800065516c2500203ec66c003a08056f30017e880140802fd100c76080a008058d5004920801e08000c1080034702097d003203ee40000a080062b13d6ac80663848a000421636d4002c09b894003c080107300772c801c080009d01b3b4803228ad70066c9938f801080801c55008df881fe36a1bc00407144140026075440000408001fd6935288030080166f0018188066055a1c00180b7d140006080015d080062f01ab5100061f77b4004e,
  0x8005170407cc80dc08011a1159924804e0800551013f98800e02f0d4001e08009430c0b60809c29dab8005491810000340804c2100049880808a4cb800be104574003008029a1000564809e01f5800022085e84f0000cc801408084af00235c8016378a6800060a9ac40014082751d0006a480400e9634019422802c00ba0aa6cfd00000880460802d4900f62480da080164f0013e88118023ce8006c332f70001808030230094e08006080015b01c23c80e608068c500237881ce0c86b03000004813e08010390b63f083040907af1000018805c032f900082080028139aca4802ca1de2c0004080094d03f42c80c8339d4c001c084e22700003c811c0897dc005802ec44004e080016f00a140803202973400d20800ce3005078800401d6d0002425d7a8005c0800641005510801e0c5b04002e45ade800180208680048080060d1621988008,
  0x8037ab01554080262bd2f400400802ff501af4c801e08001a502554880320800ffb0175f4801c0801dc5020ea48044085be950000a48090089aac0048084c3e1000374800626bb28000a080022d06624c802a080195b0cbdf0819a4fc8d4005a0800ae70056f8808e59364c00380802e2d003ebc80300801f1b0070f4808e080289f000780816a0800e1d018bbc8016080025708002f9036181000608051cb000384804808489cd000144800815eadc009a080001708001750bbf2100c846b6b001c00741f002640812ec90035b880140800ed101786080100800047080011969348100021edd44008a01cc78000a1344e400300815f910005c4805c02b444003408258770002ac83ae08012b3002388802408001670ff2d0802611b8c4000c0aa564000c08058030003c480840826047000bd4801e099563700001080420821a3f00008c805a0268b8005411e370003008004190068f080e808008ef0184e08068125ad00282,
  0x469ff400f61d3318004cd7d930002a046cd4006606b8b0000e08075a7001864802a080567502c920801808009c70190908054059698063c01b7f00006080f6dd00058c801cc8ee6c005c0ed134001e02dfc8004e28cde400160800907003b10801e080d247003714804e080125f4427e88038080570100617880100814afb0007088090080006708006d302dd3901b2022dd4002e02842800120800e4b00513c80240815f4300267c800ec39f400016081c53b0015b480301dc79c0026080068500a988800408007db0502e080180800115100ad0801e08019330096fc802a080001d0800053404521001808006cd0d76d0801470f7a8005e9ba144007a05e53800180802a250103288100037a280032020bfc00e808001e70392f4810a08022750006a0802a0801115003c1480f4276ffc01ca080103f002ed0849c080083f0069d880420822c150008dc800c081089d002364801e,
  0x8011ab0089f0800c0aa6a80004080025700c9f0805a08808af00006c800608009430b76f080ce0e01dc00b2080051700a1108006080ca7500069c800e1279b800ea41ae5c0010080026901a1b4801e09f408006001e4f8003629a29400560800095068f20807613848c003e308f0800280810b95000588807204362c005c09e67401a879bd44012808021a101636481fe08011630140f0828e0532540274021504001e080b1f5005d30801404a908001603d8b4009011bd4c005408008ef9319a480440801741148534800c0b2fc4000c08106750025348036080480b0086908034080026901abf880ae5612f400f608072c70003c080122c01cc001408036af02873c800ad8d320004a080102b001454804808062db00703480940803ebf000eac807e08ffdbd00001880ba04a7840056310fd800760d962c0068080d171000a848024,
  0xb27c5000580808fe10005a0803208054f7033734805a2a2f380004cb16c000260801aa7001e3480308c4efc00cc0ea29c003006d16c04802383b401e0080e8bd00675480580fe51400120800c830461b880800f0ea800be08001f7073d94801877ef44009c080033d01aa84800205d3e0008208002e300693c802a08001b199b5c880140f292000160800d0f045cb4801e18bbf8001802aa98003c08003fb03d17081743af278001493c100003008011e7001f60800c081f88002208b7155000084800843979c001c0800de5022fec80120276a8005420979000603f7e3000900b19f000420801633028164801a080025103e4e8801008123e90034f881d6249794016c08021fb00249c811c080d78300226480c4080020900a13482f602e7380058186ca8000c03d08000480855f7b000090802c0221f80054,
  0x8611400160809cf10007c8801e082ab530000fc805647d4d0003c08008050fa478810608420cb00029480f80804f7b0003bc84f20800f59013c78809a099d9f500000c80240804c4b004f448008099e8c0076080151f0488a0800208086b7000bb4800a024c1800d4080010103a3a08012083466700029c81ae0803419005ca08006081511300018c800694456800e40636c000205402000054949858002ac17b54004008000c706d9ec803808027d100d35481f287a79000160b8ac40048119bd400241fdfdc0014020a14004008bb8bf00006c819a2c8e10006408008412258e8833c1f54500032027f7401c21c0c780058995da8000c02ac60002a06951c00483800003cc22ec8054038e2c00600800e57004f2c800e080017b01c4d88036080033d0068e4803a0c118800b608529a5000034803c0800239018134804e01a9780084,
  0x8021730023a480fc0802dd30008cc803a0198d8003e7e8594002e0533400020080003d05f980805201f08c00f0081c6c700078c8042080363b02cbc880845f18d0003c4328e8006e3db67c001c0802ed30aa94c802c088a3c000a08000b5015948801208322d90001ec806208008419e467080ee10dfdc007a0800f95009740800408a5179000048806c0801f7b16ae20800808016c3001db080167f5f3c001e066b8800120835f8300030c80080808f6900070c8018080854b00778c80ac0802665013cbc803670fd4007983587d0002a0801f3900fef4801a02b6d80040215448000608002930239c480140801ba700e2548052080297500099080240845b5100028880020800f31022e34803c07ea54000c080585b0152bc800608004eb0125188016d2bff400800800aa909088c8118080012501374c8072424f98000808006a13aed788012080aa15007e74801e0af02f3000008802a,
  0x8b9ea0016008c6a0006c08023630037f8825808001f700d938806e22c1d4002a0265780006080122326db6c807cd5e934001a0800fa100ea1080120280cc0064074604000e080110b0a46d8803408007f7003b408044080118d001618805a08000c53474c48066080877100072880548df650000a0800bfb0808bc80200839b290000648016087768d00003080d8497160002c0800347012128808e08005810075cc83081c13e4000402075400381f6724038ec8c058019e08528c700009c800608000890e6a00801403c0c80048607438001e10155400a2081267d001a78807636684c00380808077000274805a0807057002f18802408092c30023b080220801565000b948006059220001a12e6840028037794000e0801e2f066980809a27e24400721463b8006e5358c400d2080011b08004bd01898901324bc82404020803dc9001480813e,
  0x49bc0000808008e1006ef0803cb85268002208021a100261c809e01c018002a08009fd00883480a63a1ad801ca08001070800511010895012652f2b80030080258d018088805418e2d00004081f3eb0006d880480806e17002148801404b7300048320c60008aaa495c002a080215901fcd880281b187800020b43c403520816465000a8080140801e4f001988800a16bfb4005417e1c4028e080a32b000d80802a0801c990eeadc80862061200018080177b04195080243f9278008202cafc010e089fccd0000188192080009d18b7e4810808008710d00ec80c2246470002204254c005008049e100b05c800615bf200006213ab4006c08024d7066a3c8024022aa4001008b0e2100006c807e64336800201cc0a8000a02676c002008652b50000948006080097703482880702c6268033242fd24000c049aa4001e,
  0x801d6301345480a6084ad4f0001b08182080009502ae5c810e10e470004e2320ac00061790380064aec5a0002026822000463d69a4004a08002a11141c080a80805f090008b0800613067c007c081cd4100192c820608027c5013ba0804e05677400ca6cd3b00120080940100057080180800115029ac082f008001b102d4a08046080006508001190271d5009c0818af9001b6c801409cb539000014808a069ce001c87f33d00022080176310f5848002080022303a86880160800a8502223c80080c85dc002a08139270009c88378084736b0002a8800404d400001e080652100606c800e0801b5500b3a8800a21e5ec001493617c000608dc355000020803a080189b01563c802a34387800b40800595a8f4b08108080cf9b005ee0821605f634005a08000291c8e40805008001a3011720807007dac0010808002390083d081b008674d10000f0800e0807c400180a75540022,
  0xcccea00020080617902522080062dae5c0066050ac800184ef568009008002e30fe5e8806a76c61400c20802c59000ce080a2080142f142fe48072040b88027008028bd0018c88004097c50003c043f68015208008dd0539e4800a80e2600548080016f0ac730803c0801c8b001358804608063b300072c8024083df25000414801a08e06e3000010806c08016f705172880100804bb300a218801808001df009018804e08005db03861c800e9590f0001087e5b000300892ce1000030806008011a5140e50801208098410017f4803e08010a5001bb0801208034af02346480420802485003478807c4752f0007808008c3157c80808a08002e70057e480cc08037f7036b7c8018080612d00024c80369ab1c8003e31c9fc00f617a2f0000c5c91b80078027aa804a8589fc80120080468d01e10880660232ec0072080015d00a818802a04df1c0018439f140044,
  0x2029c000a080033700ccd8802c08017e9003260801c5ecd280006080c6dd0004d4801a1c59b8001c075e70006e23545400fc08002e3b444ec801c08041ef001b3c801267fd4000440a52c800040803e2300f090800c080204d154818801808292990000a8801a3f9c8c000410b99c003608021d7014ac0801e080c0b500075c8056cb4e0800f63843140010080038b00bff48096a77060001204a2d4005a4e88f800fc441330000815c9400070c77d600014073a7801420804207001df481e20801ef7000970804c080565d00ead8801808019ed03325880e0080116f01ee9880100813b6b000138806008000ad080026b0df54900c001f48803780800eef003f48800208006fb00e464801c0801381031ac480682b2c64000613a60000960800df30022248016120258000c080006b3b11b0800ec4183400420810f57000850804c028a28003c,
  0x5b172c00100801543046e54809c0829849000084809c08001673d67c480f818c53c00d608003f1024ed08044080120d00d048800a2eb4a4003208238c30007d0800408044f9001c68804a08074e1006094804c0a4cc40054945abc000c038c3404467f2df00094746658008c08d322b000070819202606c00ae0846efd0000d0803608008db9114948030080042d03a82c805808029d7049bb4805c08032f9000f64801e08000c7015d6080460812eb3001824805a02e8600032743d94007608001d3034d7080200808663007d5080041ef3180012037074004808001070d18ec805a0800b1b009ea0807e08016150031ec8068101b4c00f411082c00d408005fb00251c8750080b08d000284807e646d78002a0800175080023b06ba1d000c080db8f00679c802e080064703ace0801e08007c312282c809c08311f900006c80060800119080015b2a8be100663fecf4002a08000591d09408018a336500002,
  0x811a250000fc806c73352400300800fa1019974801801cbfc002c0802a2f0218b4800a0806ceb0064f8801408003df1c5f8080047a3da800244083300038080189d00284080d209ac9401360c7c5003500804bcb0063d0803a080970f000564800e08010bb054f80802206df440060cdf64400b008009fd005dac803008040a90006d480486040b4002a08608f5000098809cb97ca000340801ea1006108815e0808d7900224c80340fa73402584e5f040038080059300cc7c8006081e41b0001e880041141200054a37d1800620802b7b00c724803c08537c004e08005035d0620801608009070185c480c8080181302db5481ea101c10031a01fc040006041ff0000a0804d6500f474808c0286f40034080161b0989c480020807b17000868801252fb1c0016a60848000e0806e930006648048080703300454c80e4081c2dd00055481ba0801bef00a1408002,
  0x25808000100801e7100e0a0804276b6fc006e0800c9100ca00800a08691c003608002bd0a5a8080420e151c0014081a94d0001ac80ea0800283005900801808036cd019990806a0270cc008608181810011f0804608007cf002eec803e16e5a800580f364800da45f7540084027a0402ee081a857000e20801619b3b4000e0abd4710000088004086550001a08d97c500001c8034080044f01110c806c08006f128932c805419c95c025ab65d80021a0805e2d001c1480a84ea8540036844bf0002408003770092b8800c0bff1000440805bb1002f08800c0801e13000a3080a8080e375000640803c7182e8001c09b5b0001e08035770019d4800225891000820ff1a403ec7ba6cc00b4025414004e0809da90007908006361b34007c022464000cc74154003608003554320a880560801da500326c80120800cf1003788844e,
  0x82a33500017c80900800623003f7c8004080535d031cec80420801d8900aff8800e0a86bc006404d31c0072060fc0022e9768b4000e080170f00897885c83217c8001408027c100b930803c0605d8003a18a29c0020a79adc001208dfdc5000040806c02d93800400805273031f68800608000e3080017b1670c5001208004b11f1ad880d8080265900c4f8802c0800233080023b031071001806c38000ac6675a8002619a2f4004e080055d026fc0800c0817eff001598802a9bbdd4002811477400600800f7f089f1c8002080013d08004430220410042448d140022064a88002407b8d0001e08328d5000234800ea81c8800be0852fc018208001c1080042d02231901420803a510004ec80020240d0004201abcc00061559c000d801e190005a080107900a564807c08039290008dc806208004930033a080c4acd8f80048d9708800ea08056d5003324849a,
  0x8a39bb000020807001e180006e080120d00f7b480d60800709007428828407ecb000dc080295d00b7a8818c080045d0046e0826408000431886e88072080028700dbfc804a0839a370005e08052080002b080010723bdc50044c694c4001608021f109d698803264c5bc00de068248001e4140f400840800905001c9c804602b1e800140800f4f0038f080280746a0003801ed700018080027700628080821c887c011c71c47c023e0506e8029433666000562549bc0018069524002a0886b3f000070801208003770054648078080148d1dfe9c801e080149f015b60803a0800b6f00f924802c1612ac000a08001a30135c080300806f8f009360804408012af07faf880180802a83036ba8816c0800199080078d009451014056c870001e080033715071c80060800dbd27465880180800eb90c8228802401e590002208129310000cc80420809de700055880680803383073c78801008053f5000a088092,
  0x868663000064803a08640b100006080541de9980062136fdc00582a63b40066187e78008c0a3ca0010e13368403fc08001335db61480ea0802db3008f68801c08001990345008002089918100001c8018082c2df000a048004080042d0846b480440801c4f0008d48040080d1770004a480360800649018270800c03b9e80054bd28500024728e6800da0ba7e4002202fe5000ba0803b3902f64c80ea529bd801ac080bfa10037f0803a0806d3901362c80ae080276b01d2208012080010d00f30c80540801f4b012894804208828830000f080024d476c003a083a6e1000168819275da7c01dc02e80401ba82e49800c0080051500d6088008080221b0bfa68804e027b6c0018080019125d624800601c960009608047990360f4802e1af3b8000e0800a8100a8a4802802d9e400020801a9300ab6880400801115010db880260669340010167604000e,
  0xa928e8000e0b3914003408052a50004bc80728b7ee0002a085cfcf00003c801808004cf0d932c801808004c7b6e80c80020801ee30729e88028080701f000d98805c08036590040a080465357f4004e08000e3092ec8809e7a8f4c00fc09d9c03000014825c019764006203b1080210080001f0962f88058097142d000018802a021b4c004e0801a2f002358803c085516f00003080600800623009990805a08040b700053480307fb09c0032080303b0009e880280806c7d004cf880240824dcd0000c0801e0871939000054805008089c30038bc80ac0800071080009d0714e503561120a0005e0c147c000e0825f3d000068801601d8a40038460ce40054d2db3400fa440f100038d737a0003c03efa80090147308003031a668002a0298fc00b208030910111f0804408014cb01be68805a08004c703bccc807c02b74c001e05664000421b23940014,
  0x827cbb00037c80280557f40002084b9110001a880240247c00046049c140030080033d029a3c8002037c30004608006bb005ba4804e080240500157880060801003000e34807e1a90a000300802881002c408024080a7150005b8804e080247d0ddd3c800c08009711054d48006080044f1c9a58806e03028c00180772c4036c08004cf0f3e6c8172080351d04e750801808039bb0033c08014133168002e1755fc001e36fd8000080808015001c908070469bf0002a080363b00042c804e081f523000960803e080138b005cfc801642b47801d60805a7f00af1c81a80801d4102c49c80c01b27540018080e8ed006b04800628f14000263e4334002a23b220003a08000533bae7c8042231318010a0800119038554803002ef0c00463794b801280bbd080492080653f00245c816e080ac7f001928807008000c70183d88020082ca91000218803a080ff7100555c807e,
  0x8002d762ecec80720815bef002ac0802c0592a80024080184d000ee0804608391f100039c803613c548019e08005f30033b48576080003d080004f040b010008083495d00067080280800161024de080140804541000568801098f0b8000608001a35e725c80260805723002000800a04cbfc001a08028ed001228801e080134f07a3248012080cc2b0038f8806c0807039000280803c0800c5b0179a8804eb6a4640022030348002402e6e0027c098c40d00001880ba080158f08f214802c2e34b40006044cf0001e7984ac00360805b19001558803013cfd8001008034e1001098801408156470007c080180800133067e1080120801e9501ee24801c1f5f3c007e080009d17b908802421417002601714f002ac08388370005f88066038d640024080553d00fc1c801c0800ddb007efc8006081e44b00018080120800f9500249c803e08118c9000560809a048e9400f60801efd0be44081ee0807a930014e48144,
  0x8027e3010e3880a0cbc14800180ef92800d80800e8f653d78802a08010c90016448032080006b04b3208004092bc800143014f0002439aaf8002a0f42940034080008918f834801e4b993000ce2d265c004e0804b77009748800a08060cd0003b4801e027a0800240800de7594ea080d2147354004a080844f002c188024080014b08001a301f2e1001802a6d0004008001a55ffdf0802a080010f080017f01620d0014080041b34d8e4802801a2bc00965fffe802a2080a09900098c8234080615700fa6c83302bd5ac002e080028108002f5012c910042205f44002a080d4f90014b88002080b7130045d4802e0f5b68000cc13ec00048080bc830014d0800e080157d047b7c803408c6f3500003c800e08d850007c09439270000188066100006d032c1c807208003370800377010e19007808002dd0092888074029b300018085a565000160802e080004f08000d32a92ad005a080032901b210804408002650157288052,
  0x8b507400340801a03001254808003c1cc0064080124702d6cc80500877e400160800f59025950801a080ac150017cc803c06c04c00220800269048ba0800c08042890003d8802408030a900960080540802353005778801a0805cd1000e2480040800313013f8c800808035e7002dd4804613cf800092080657d00e6bc80ba08043a500146880720c4e3fd00000480a008010b118a3ec80a408009eb00cfec84b02078a402b80361c4002e08005f300327080f60279fc005c3797ec003a08051a1005208801408002cf0151d0808421d408001c1ad510004a074adc002808004d503aa1c8018094465b00000c803c02bf2c00060212b80060080011bb5f9c88014022ab0001602631c003e0802653003f2880060918c6f000014804808a3ac900002c800a08000670319688062080031d1cee548036045b480076081b3ad0002ac87a0083b70d00029c8046080307d030c90800e08160a90021f4801e,
  0x41cd0004e14d45c002a08009230cd14080120803ec30011ac800c100022303b7548078083dda500012c804a080037701ca8080ba023a8c01ba080629500784880660677ac006e0800137020c9081366edf6c0018071b44000e0801039361f58800608002870c29bc805a0803bc30091588040281b38000cc53ca000441b6b78003412b6d0003ca4a798017a0cc9b401be0828643000a1882f431bd60001c0800a7505e3988012083e0bd000564800809447d500003480dc0532ec00860fd2d00064331ea8004e0800a9300774c805a081dd5b000d9880020800e575708fc8060080bfe1000b6c80188fb3ac0012081b1b5000140801e8ed654006c034dcc0006080269f027220800a0889b5d000024804e02a45000780800db7005100830e3e257c007c0800aa900660c800674142000060800e2f03cc6c801208004c100585080c005997003f2,
  0x800ceb17843c80700e73fc002a0800a9702b24880140849ea70000b0809c08045f501ecf880dc0ed8a0001e08000f108001c9022efd006e1a06f80216081314d00225482680800a9f00dc14837a071ea8001608036110004d4802a06a78800060800c9d1577dc80a8080125f00e1548098080025908004ff00696500340800517243504805c0800c9530653c8054080081568b9e48004086a5710000248024080a60300ca148006080aa390002b8805a0852f270001bc802c08024d900191c80720819e670013e880520700a400c608077ad0059e88152080015d020314805e08011e7071a18802408003b326e62080260a10e4000c0801fe1021cdc803608072430083f0801c0809041011c5880200817a590000e880be08001750416c480680da70402f47e8b0c038248b9a0001e0e9bd400320801faf000c40802a0946d6b00001c806c105e54000603f478001e01e3040018080440b004d8c802a08016cf0220e880220800fd95cd42c802a,
  0x14a5280644082bbdf000110801c0892bf700004880022836f4004e0801acf004d38801e02edcc0012846ae8004008005170122b8807401a81000a0048f300026080307d00493c80360a6a87b000008805a08015970017cc80100802e19004d34802c08e251900001c803c080018505dddc8052082d683000390801a0802065034f1c800c083794500050c80100800a8100e9f48054080010d1bed84800208015290e6108800a05bb84014a01c170000877f18000060c35cc00fc0802803007d1480b21a1ee806c608008e106515480300800e2100198c80440ef00c00ae0800cc7005008800614ad9c002428b1c4001c08081bb00069c805c0c1089f0000048088080159101bc9c807a0e5a00001e0a0bac005218f6600018081258d000cf0801a03ff1c0022080a5cb0010c8802008012b305fe888034080006708002e70c261100200801a350493308028080830b0018c08104081447f0033288006,
  0x8001f3155f20801c0835e0f0000d88008080089b029f1880a008509800300801813115038805c08024cb0bea00807204d26400241d78ec00cc109dec001005231400181f14fc00240804d0f000d5c804e12802800200738e800220801d7d0009fc815008006d900a01481c2bba760014037b4a0005811c67002186000002bb7d4cc24008098c30002808016101304003e08010030349288042bbd80c002808000a7051edc800c080016100d7ac80320993c8005202ef8c001e5bea9800241c3fe0000eb174cc00460fe56800740802fc3005230800c08f777b000058801c08005ab91de8080860801b37024eec804c0801c2b00b43c801808000d303423c801e0bf0d0005476f2a8004a08052ff000f74804c08025d9005db4803c0816bb900063c800c0833c40014a65d24001e08005950051b88058070e7801aa08001f301bfcc80f6,
  0x8008ad0e7bdc80660803df30105608006080005908001e729ccdd000808e21c00182ed03c002e080531d00265880501ac2d8001e080308501914480469ec0700036a157dc0008097310b000014806608002bd2cb8b880c40858c000500942200480ce392000041a0ef80036125364007215fcd801040809941001c4080520da7fc002408101bf00029480fc1a6484004e04ac40001408002f5012778808e33fcb400143b8dbc002808004cd98b11c809e3aaea80076080020b03a3d480846d2e6400480801f85000a2c80440800119244744801202c2d800fc042c200138392cf0001c11b278038601e7cc01560e8fc000b8080c499001c5080a40ad9ab100000880820803d1b000dec801231b960001e0809f89000a148012080007108000a30a9201000e080222b00a05480163a9e480008084c7a1000058800a08218ab000444807a,
  0x8006c50197788004080029316b510801e0854c050000cc80b60a1873d00000880b80800599003df881640807baf000950811e08003b3156d8c81a647796802a608004bd0d910c81182c525400020816417000128802e8be0b4001a1f5088000a0813153000b4c804e08001df0800223073a5900420804cfd00231c806e08004c702c0c880f008005e791d3a880ae11d554002451277400460fb4d800840801b370154508030080010d00d710800e064bec00e2d180b0002a0801931081b64801407c4d400120227f00070080cdfd0004b08008080005908000e9224081001008713830001208036083754000608002f50222d88018080298f02635880509194c8010810ab280168080ddbf00051883f408007cf0d0ef082401d47500008960340002e6923c4008004daec00fc0a162c005819f4ac0030042414009e080064900e860800a083365b0005c48054081681d001044803c,
  0x847daf0001a480120810c03000180809807a8f000280b130000020800b110028848024137dac00640804ecd0002dc800620d4e000240802beb001ab8800c081993900228080420801843000c9c800c080af7f00021c805a0802851009ab08014461c48005e08006555e881c8032080f7e70006288022214fec000e087087700015880600816f7f001028800a082ee95000abc811c08021410656d4806a0800679002538802408009a3008be0801e070674005a5acf9001e00800377b077b0838a7543ec0014080061f00427c81660302e8001a0801b470382c4801013151400ae080094d0e8db88182051f7c00180800acf001bc4808a2dc050002aca25cc00460778500036336ad4000e0800355007cb8803a080806500120c800e1a29e80006182e3c0054080ba7f001fc4802e0800e9b065b0880302c089800b008ad0fb000058803c08153a7000a1080e2080275507dd8480da,
  0x72a740011a0804d1b001674803e48c950002404c4780030080061f023b48800c0800137037730802a0816a400e8a81e3c001e03f210004e0800907038fc4802408003d70d152c80140fffa400360802831045b3880100f202800240800a1f009c30801a04f844002202f4d80060080070903fa98800c21684000e61a70bc010e080078b0020c88846081f93d000a6480300817f3500145c802210000c709fbb8800c07e330000e678d3c00a0080f94f0004d4803208013f300d4f08042232c9400061a3ec0001608001cf3c0c9c8008080063d10b0bc801c0800925924f24800604be4000e408001b7018018800808018f500c8c88022081de13000114804204cc200012391e2400061931d0000e08017a5000cec80340880a4000808732e500003480040886d5b00006c8066080d1d7005b3885ea08007c907ae3482460849e590000c88046083dff100021c803c,
  0x39c84006e44643803a208000c1204314800408049e100f2c48036955110002a080201d00261c802c08010e7003754804c295fec001e085dd6f00015080540370080048528078001e1b8c9400260806b41005c5080280800ae5b86e0080020802327000fdc8004a3394400140833d9f0004cc802e08015250013b08030080035951fd50801408017c9010c788052d3368c0018098dd7500000c80f6080045d1350d8817a02d81c02402f876401340804a8900043c806c08005f3008b24802a02872001fe5c51bc00fa080039701b090802a089768b0000e4800e7a7f40001008000e308001010fcea1001a0a05b05000014800a080013d0236b8808c080bd61000dc08054080ece70011688024080024b164bd0800a157c8c00120819ba30000d8806e0d31b4002ab3670800222ef0bc013e072d68014c080055d004a908040119370002c0813faf0000e8831e0800a971eb4dc829e,
  0x8000b508003fb040ae9000c0c3ff0003c080064702b63880544eab30008c17e4980088080622700f9d8833c08001eb984e708192080016f32dcb4803e08005cb37e910802808030cb000540809e08005e703b90c80c61eb1c8002e8dd5e4000e08006a3017800802a034d8c0016080ce0b000d8080c0080067945120082b80d9350000e0800bfb7ea294804ebffa08003008058d30002a8809008022670378588004080059f115a70805008008ef0882508064104ec801da280d9402b21c07d0000c0459d8000e080263b025534800c03e2c4002a08252e9000310800632006c0016080501d0009d8801201a2ec0038261854001008001a50968348020817bec040e02348800226fc0cc0024080d489000294806808021af023354804e0f233001ec20c7e8004c128b8000180803b45041f10801a17500c000a0bd1c8004a080079f1aba9c8028,
  0x800eed00a0f0800a8a8e14006e0317e000342a7e1802180800cb90028e8802e08f2cff000024805a08000b50bef388038176c180064d03a4000120dffbc003208000e38138d8803c080221b007c40800c0808131002918803a0b4684001a0248000006047734009a0801e0701224080c608016af010f8c814a08004bd500d60801a034fcc002a08017bf00903880e4080059300559084b608003c714a23c80308b6124001605f058003651db9c000c0800bf508e044806208025930049108018ad91a0000a08013430013a4804e08000e504d850802c09f40750000088082080055d00465c803202f8d0009c38673801de0801279039b94807e08010e702ec808024080047f018a38802c08012470025a0803008025ab0012808016190554002c0822d510001c4801e12904000369f9244001c082574d00012c80360800859085f50800602dbf4004a08087b300dd308004,
  0x213ee8003c0802a6b002b8080de082db290000cc8008043c940012081f4dd001810800a559b3c00200800d2d7c0ffc80880800065080010d33cccd000608017b30823e0814a081dba30001148056080012508001510d17e100160800a850359c48078c9a6ec0002080013d0707c08060080008914c80081380802d1f009eb084ae03c7bc00082c677c002e212f88003c79fc50001204e0e400240801087013734801e0788b8001808e66800140805fe3000dd0806025e830000a081f16f000c84803c080051734dae4806e9d0f18003603eaf4005808001617301048050818cec0048369b84004e24f7c000d2080146b1279c4807808033d300bedc803a1e418800188989f8057814be3800a2080425b001afc80186c01dc000c046fdc000aa2a96800840f5e500008080030564b4a080040817b4f000498803c087f3d50000608126991d640002,
  0x8197cf000240802c140798000408018b90f972080082f0b7000840515f8007808024410a78b88070182328009e1c1ddc01000801c8b09885c802a0800e8f220f38800202e3fc044a08091ed00faf0831e0c4bdc0070c5d924000c08021dd0975fc803c08001a508002bd039da5003c0818bad00062480563a190000345a35e8003c6af8600008a45910000a0822fbb000f84800e09a9ae5000020808e96b48400120359a000020809ba1001934800a4b442800721a006400980800db7005c6c8070ba0714002a8031c000c8080101f01a1b080a00803c5b02d150806c087c25300010880f8a37fc8013e08011fb02e7ec8078082c5630001fc84f20803cc7001588807e080022d0800295008ffd0004080010102229c80620800985023710803a2bb72c001808322790008dc805a4063c800183e8e48009808013430070a8800c0500c00058080009501c2f0800c,
  0x80139f23d1e48034152184003c08003fd137bd4808a2043f0001a0807b5f0014d480042b620c002a0800463039ea0809e02483c004601af880008228f08001e01cf340028080010708003a10302650048023f34001208020ed0011588014080116f000e6081200800469008320800a08009a3533394803e080025100feb080040800c5b07ada88024080006b02e68080985adf100028028b00004205178c009006d7dc0026080002f07e8b0801801e3a000242ee8480046080109305c634805aa0a118022e0b1dec05ca08001d30614b8800e026f44004205ecb8001c246150005a08031f700192c805685c13000180800c8908e700807e0c9dac003cb3dcdc00184a44b4000418ffb4000809de040012191da000220801afb01401c8032bd0f28000c43bee000f00885cf9000080807808075d10006508028,
  0x8002330171e883d00802bf90007c880840ffa5000909b8cb0002608030910032d4804e080085f15f9c88004080202700a020802605315c002a052fc0001204e74c007601ea50003c080035b00430881ee63230c001e08037ab0091608042057ae4001c08074410085bc804a0554f000345c45e80054118a40012608004a90158f480484249a400fe080aa5d006c5883f41a2200002008003770083c0802a74230c0024020ef400400800fe900c81c804e080574d0006a8807808003d75cf448806c080112d0021c0802c08012730e19f880220800dbd017694818857f10c004806838c00160801433041aa880500828bc1000128813c080006d039e40803608001eb133be4808c71278400180834ab90001b4802a0814603000208805808338f900040880480800ae5016ff8806c080fabb0002a0803808278bf00007080549b1368014403a10002a00807bb3002a40822e,
  0x20a0bc00820800151053e8081221000011900ca481427b2568001a01f99400340851c40044b6b364000a93b28000361a7e6402060800907005758800c080c95f000970803408188950002b880261e917c000a0266b80044080038b01c52080f4021b5800aa08012b3074774802208003b30f47a0808403e058006c5249400014380408001e0816a9f00025c80a02ff154000c08032350040ec81e00659dc030609dccc300001881b80800445158fc88196080019908002c5024a2d009e08183b90000e080221124c400085d172c005a035458003c0800f6b335720803a08001b1013b24806608000e30139208078c8e0b0000208046df03283c80480803bc30111c4805808021950018b481400810c4f001fb480be0762300026080051105001480044d9e740032a12c18002408084f1015a9080760a3d0e500000c81440571ec0008218504002a,
  0x800679045938800c080bea90006e080482b5af00030080064d87d070802826a2a0001e080422f000e4c8054080078d2e33d4801a4b9178005e123f840014080243d0069d48184a06ac4000c080018504869c804a0801b5900259081140820671000188802e99a14c00262f39e0042a083b43b0001ec801a080007183ae78808201aacc0014080b93b00017c805e0800dd500aad0804208014e30109148048467394011408233fb000984800208021fb059e70803c0a6108001ca74b400252080094f00291c80120803b230443b8804e0857e4700017480ce023cc00004036468000e01c6cc00120801ba70039f8804608018e501f11c8014080079f031574805e080d1170004688108022d2800ce0805c8700228480ee08d600013e0f1cd400cc06f36c001a0ad31800661694bc0024080109300227c803c23251402aa1e0ac8005cbdf3a0004e,
  0x8001a508006f1011c39000c08000c7079840c05808006fd2233508048446580004208189550000cc800c08000e52aba0c808424d584001a08001c15019b88072081976900020c801608002a5032e6880620800b9977e94c80121fde700016226284000c080062309de0c82d818fb6c001c58a82c001208000a70836a0802c023918000c0800805008ab0804244618c00b80800e7d0032c480e43d9ddc004211f4f00020080c205000410804008010bb0182d0804e080193100500480f841030c0018743f2c01a8080038f087204801a080082313337082bc12d728009208003d10bc00c800c080202705be34807e2b550000160c680400081c21e400e8080326f0062ac800c08170e700165c800805af1400760829519000120802c3e21d8021c0736f001a2080392f0146048048132e0400086fb6d4000a0334c800720a188c003cb2e1bc00c2,
  0x424524005a08001c1036708802c0800199011dd0800c080371b02fcd8803a080055700968480d416ee8c00ee080b729000ba0803e0eb12c00040807e550162cc803c08307670000cc8014081dc0b0000ac800608001194d92708018584b000004817ae800540495f00206027e0c0030152d14005e0807d3b00790880066724bc00020874c870001188036023cb400cc0805ced004b44862e081858000c0803437076320807a087504d0000c4800a0801253001a888006080081537cc748048080d48d0011c4800c07c23c00240811179001af4804a0bfcd8001e08005bf01378c806008038c505f8848058080112d10a6dc802408068ff001494805667d10800520de6b40350131dd40082080006d0659a0800269538c003aa5b7480048287bf800320800f670025c4804e080568300eb78805a0807e350003ac806c08a880b00002c84789f6504005608007f7696790800c,
  0xa50b400082d1ec40072a0cfe801326be264010055a9dc001a08002b3098d5080482a470000a648062400500c2169f00000480100d1a6c000e09381802dc080c24b000820810212b3240348080113900118480c0080e869000bcc801c02046c000613e1980006026b7400300800107a9b7d4801808003ad0072e48030025b0c00aa0803a1f00057880224cdeec003c0801f85001134800608008ad026610802a080184d0011dc801205908800660803a270363b4804e0803bd7001950814c0803eff00ef188012029464002a0810ed90050c0805ad134dc001c08001c100a794806601c2d8002608000f1066b84800a080033b06295880500801d2101f928801c0dc11001a68a3ff400700cba3c004204662000ce5fef84000603a4a800046d7df000361f7ba401b0080349d00092482d8080476f04b8cc813c,
  0x56c040005c118d6800ee08000bf557f04806c08002dd4676ac800c37ad3c0006028d10001415b3f8004013b85803d20807ef701377c80660847b550003788050497c68003401c29000320802b6f04d104807c15b9c40014080227509de9480041ea28400744cd4bc000c0801ad500295480540424fc00124aab1800ac08098b900c42080081e815000247a6be800660b59b4008e0801bc5075720800808005a7036290803a08004eb00a65c813a0813e3100186880845478a0011e080026b018f9c800e0682e8001813c0d800a67bad4c003608001af0218a080380805e73001c1080ae08038cf006394806a2118c000e60803ebf00074c83c416428c001e1f8030006e0822b9d000914801e0800b9b0497f8800a0806e3b00dc5c803e0801093010fb8801e081854d000424804e0800907001f10805e155364004e080002908003551ea2a9001e,
  0x800d870024f48016058e180012085f36500003c8014081254002a080a2290042e88078a364a8019008001eb00c408801e49ffa4008408af2970000248120aef21c007e080010f08001df0b18e90122082302900037c80d8066304020802a36c006cb2ca7c00440b8c0400b4080110b003fd480220802c69002778800e080475d002ce48088080d46300408c807e6d2ea000200844c15000260804811b370004e0751c4006a200160001a2dc8d400220804ec10002e8800e078df400580a97f401bc080003b453354804a0803637000d908036081719d0000d480a6080991700163881e208011a7004b8c80727da670003a0800d5500608480263bde900264c2c6980060080030500d2b880be4580c4016e08002ab08002bd0063f100260801a3509f98c801625e918002c0800035066c80804026760000c80813ed3000bb0808408bb57f000058801c0800fa3001dd08078,
  0x8000a3711f548050080178d0b2d14806408006a300543c801e080026500945083063a9c5c00020802881001fa0812614695c020e0227e8000e671a44002a03ddd800280dca28004e0800eb9006e1c800e095c8000660c954400960208a800c408001df26ca008018156ab000ce08006b9cd7c248054080100300a72c803a0e8848007a0817e8b00009480880ce43c00a40801f67004d5c8060a68344024c080035b3f54c480700800c5b55c47c806808073e700034c80120728e0006a86c49c000e0800943591430802808957dd0000608066080011b080e2c8302046610019e0800cfb0304f480100d3434001a080001f080003d1e3701000465c8c800180800a21315d68803c11b3b000360801ead00255c802430266400504b8414001803658c00d0141dec0096080046305a0008048080029508004b100a711001a179a4c019c3d110c00c8,
  0x3b1e4000cc0801357001b18818e080167502e52c82701e0b740090080101f07bd3c80040a8b3eb00000c80240b2e3c00600a0494001e080179b02afc080620800745a448fc8100082ca0500015c804808001510140dc806c0806ef9001e6c80500f2fd4007802426c00280619bc02360814515001138801208021350009bc8076b64978005a08005d1003ad4804801dcc4003e15720800240825033000230807c4b1218016402d910009658712c01da0a46ee700001080ba0800377015d2482a0069184001c08048a1000a148032080048b041b40801608414400060806fcb011748801e08001fd00a47c802a036678004e0a11b400601d59ec0006080138b061e90800e071d740010080166d0c5db480ae0467e800060800b8931df1c810e38e230015c080040707fab8806811f308000a08150e9001404808a0800c25014be0809808041b700dab0802e,
  0x8006c50d53fc8018080020b020d0c8008104e4c002808000ad08e404803226da40006c080161900620880422c32dc001008001df080030103080500c2093740001c0285a800240800755c6aa40801a08013eb0892fc803608000df080023b063fa1001601cb9c002a0804e5f01fce0805c9ad4e8001e86a2e4027a0800c95010de880aa082904d000824808e080139f016c38805a080032900d7dc809801b914006cc3d8f4014e08986c9000090819e08000b508000df02a295020408055fd015fe4806283534801ba52fa04002c08212a100028480360b8d90000c088768000a080083300789c803616162800020c821c00169389280014080194504bc4080061eca7c00ba085fe8500004080180f81d0002208021f500183c801e0909afb00003080788236e000f8080067f00979080e408005ab0204e8800a088150900006c807a09f5600034c469c8003808006470031188064,
  0xfdda80006080123700259480220800c110338588008d2951800300800b9968aad88058080006d057bb88014080283f01348083940800d032b2df881340856cab0000b08028080f2770013e0801e06036c00201882040004080026551a2b48060ccfa44012808001fd04d77483a608003df02e740801818d95000066b319c0032082420000608010c9012f5c802a056d40001e080035b5f1d94802817ffdc00ce0803775011d088022043c5c02040b20440110080ab9d000d84801603d500001a0801871024a9c80243538dc000442860400740801511001d548054188ce400ca2820a8006c58c080005031a860000c0800067080031d1173f900520927b4001e759eb8005aa26a14038408004eb71df0c815e09430d5000010801208000891eda8480540f2e340076080562f021bb88140080236b0082d882a008001bb015c58800a0802ff500a7ac8018,
  0x80360700115c802e076e78001408016c3012dd080d80826f53000140812008002bd0412008342aeefb400d20800eb11490a88052024e0400a8395eec01320865acb000180802cc0860800a601d99400200800e7d083144815c0278fc000601ad98001c080004f08001af333961001e08006790c5bec8044080c83f00625c802808001f7080073700adad00180806073008db4806001980c0084087e81b000144803c07d6ac003c08287230000cc80380800101037f3480160817513000168805c08008ef003eb080820978dcf00000c8008080035926d5cc801c08063f50015e48054080128f2fa5ac801208000890309a8803002b7e800ec3d510000240804c21027998820808004bd009a3880720c0aa402c004a83c037c38061c0032864a4800660800101080010d02137500642ed28c01280805dad000484805e2138580042080f95f0009fc8018029dfc000c080081500b30480300800fb337023c8002,
  0x20bf000720a2d9c00d27a10f800d208068ef0004ac8192080a3790008c0800c0fa2b8003a0a21d4004808246a100006c801a79a9300046100003d2f184c803c08003b9080049300870d0018db618c00b454f144006e089cb63000068804862ddb8008260e64c000801cdd4003a080089f0410a0804e0811e15001bcc801808173330005f480ba08112ed000360849e0967440174587e5c002a876c18001a07f95400c001e31c004808314f5000224804609bc98b000018803c083907700012080961630ec005408008ef002ff48108080236301b4bc803e061b80005a0994c40036091220003c086076f000038802808097930003788002095434001e080009703d5b8801808004b141b9a88030080041901a558806a73860c001e49d5f8001a1cc874001e080015d0403e88010080021d0e7c48804401bd60007e0547fc0018,
  0x802bbd0006c480223b8cf8001e08000ef01e27c806e0800f6705e6d08066080281301ca0c800401abec006208433bd000098801e081adf50019f480e4aa803400ee4a656800cc0809bcf005e20808008006fd103ba080121de5940090af72cc00ee10ef000020086a2b3000040809408c40f300007883a4080009d08003730294b100be080539f026d6c809e080144d01a5b8816c08006d30077408024081456f000f78806808050c90015f88006021e440052103ea8008c0800779007460801208011e701a5048036080327700f7f080244188b8003a01e90c016e08001b1048798803c106740006208514930002a48046045b10003e08006fb0bbec4801c01eccc007a034e8800d80792e80070085b6bd0002b8801a08107c001008006f106f1ec807e08209cf00016882d2799b6402bc08368d100006c8132047f28003e0804ac3002a44801c675f3c001e080009d03cdc88074,
  0x80d17100089880340800ec30016e0801e400bcc01e20803f4100116083a008002f908b9e08006080017508006cd00e70d001808006d90719c4805008001c100ad8c80a03bb25400300274d4002c0c373f9000004809a03af68005c08311cf000320810e01e154003a083bc890005d0802a0619a4000e502a2000601ad2e0001208014b10165c4801008001330d80fc80564e0bb000b8082376b00090081140800469006798801808019510009a8802c0800f2508eb50801ec51be400420d52300012080024b323b3c80a26ce9d8003a0812653000114801a08010c9010580802e08017f518300c80063cd0980066020fdc00b00800e2f126c3481f6080006b060900843808003df029e50802a08006a3ba2eec80060800757009870805009546d50000108268082bc090000c0801a028a8c002a0226b8003403c9f000620809cbb001b0480060801837000b008052081073f0005dc8036b6b2900032,
  0x2025800960805c47001ed481604b8424001249f21800420828189000a2c80180801115001a4c805008013af0549ec80700801499215f9480e601b368018c0802b6f065c2081bc05342800d652cadc000c99b31c000e5e2bc8002208238a90007d4803608006bbd4a108807e53aa8c00c002711400c608001611c3290800208008e924d1b4800a4212d80012080253d00ac74807a0805a2f02c0608084080c00500017885447d7d5001b62284bc004a08001b700b7d0806c0800c7306ecf8802208023290272c4804e080db11003a68805614e81400720bc6a800423ea82c003c080033b080050900787d0036080acaf0008e0800a0802e1f022a7c80200800779079f6c801010be04003e0803059000f708012080032b36a13c800c01a0fc0052533bb0001808813f1000060808606b2e400c00800337bc0aa4806a08026ad029b8080bc152b78009c0801433367d908024,
  0x8020ed01169c800608024f7000a7880763e09ac0036abdef00074194d2800280200e8005408008155904908042080010d01e9548014081d15b0000a4803425f56c0020080019105b64c800c0807bd3004c3480467c66380008080071f209f788024089310f000020800a0474e4003804e97c000a03c0d80030030df8004808146650002288026080093567607c80dc0800bcb00225c848e3205d800840804c0d0061d084360806c59000354803c081718b0001d4801e020790000c080089b0164b880140804483000910801839c4a0004cbeefd8002a0823e090001148002081ac350002f0800a34a00400780829fe1000d8c804e080003d082d10801ebb19f40042023b5000020b3a4c004e08005c9005ed0803c095a08002a8f5444000c06b93c00462caa80001212ea6c00180315cc00b4080359b001b9c802c0800d8d00df3c8072,
  0x803cf70076f8801aa891ac000a80fd900036080150b0011dc801a08001e7080080500c351001e0ea6dc009a01b2a0012208001610aa2ac803658f8d001f808001a500e0c0802408029bf0007e8828e080025708005c900c69500160804465006c308078080122b29cf4080bc08018b90071a88402c00f740006080ce5100062880220803565001134803c46df94001808003cb0a2d7480240244d400182c553c00024e1cf0001c2c4dc800300800fbb03f8b8802c0812aaf000220804c027c18000e061934006a4d2308000c08018fd1581c08024080178d00793880240801e2f031e3080440808bdb0058a8801608019b10046bc8056082cf5900037080160382bc005a08033350162f0807a0edfdc002e19686001ee080048100640481660805815018d3880482e42c8003c0820af1000750803c0802773018a6880300ad178001208004bd733764804808001b1106bb4844c0800653189e9c800c,
  0x8136c7000aec809008025bd003204801a08002392b0ee08022080060d00d4dc8018862b840008080460104318480720a10cc7000008803a08044ad0004a4800208236a70000808042080b5ff006824802a449248007e08aeb39000094801e08270c1000c10801e080144d06712c8052100001f6786308030080457f02ec508002021b240012080e36300125880040800053080008920a001001208052b1005c1c800e6ca9400030080051b06ece081000898755000060821e05887c005e03e1a8000e08001910c3364804008064c900b94c8012c180180050cdb65800540802b330068e080300800bcf0022008048725c30013031d3d0013806d1a00264076398003009364800261e1eac007c5f05bc00bc08008bf00a514800c1faf240006080c96b00356880180801ef7005138801608139b500053480080d8f4c00a60289e00048080082900807080800803ee70083f0800c080766f0070588040,
  0x7f53c005405739c0056080d65d0001a08022080e6bd00042c801ec3a3e00066021c3c000e1910a8002e345bac0018081669f002754805008363a100007c8006b1f1c0009a1b1bcc002608002231dddc0800c022138005a07539400280804fff0002c48044081210f00032c80660a4b900040080de7d0006f08138080010701356081d09b704003887bab30003213b4dc00340819bb5000744809007980c0092080002508000c70a8021408e02412c000608004438643d8803208000ad3d77ac8034088674100003c8018669c54001271ed58002608006833b36848078080068554086c808a6779480024081dcc50004c0804212b4ac000a08006a300a938804a777574000a041b800062131b6c00300656e4005a97ca480022080079d08f16c801a08069c5021c50808408020c501799881f603a314029a08002510136c884aa,
  0xc9c0fc001e0cdc080050dafe5800820f954c000e922af800540802669001510801602ca9c004e4f2768005008036e30011188064080112700624083b008010a500f56080e821f0f000ae08043f102964c809002298c0056026d3800160800de71d7e64811c0ac37c001002bdf4000c08609a70000fc800201eb3800368355c4002a08000e501ddf8801e08d84d3000014838408071cb000f8c800a08007e1288ed0802a1990d4000213fc78001c080b4f7007020809601b804000220969000b40825127000188822e01ae94031e1222d00058036840000c42f1f8002c09ce2a5000010803a1280dc00244513ec00060800f53001368802c03bf90002a052db4001c080696b008ea480063676c8004a080dae700055480343cf38400f008023ef00bff4808443da5400b0080026948df1c8010,
  0x406a4c00060801c2d00fde080300b3ac0006008000bf026b8080207e20c000300802ce30369e0802e08012790defb480c808071330088ac81f20802ea500797085760800b57021e6c812c08055a900062c8028080c011005d8480300358ec001a080373f007a688028305658006e0801145003e3c801ec2f6800004407088000c08001f3014be0807adbbbac0030080cca30008fc80340800b99003dd48024059004005a1556e80066080008901e474800c0802581000d8c800c02121c003608003ad9d0740800208113db00015480460ba63001263840e400b408007b512fa8c80260199d0019608020b90009e480ea080089f3f1770817086afb001920800427243824808204432801d60a564c009c07adf4002a03ff700070090a26900003080122ff724002608469e10002208052080003d0ccb648032080024b04b3e8802241fb74000e8236180052,
  0x8e3080012c878f400e4080026b00855c804e080002baa724080607a1780002406fd38026c02f4e001a80800e2f0f6a5080b4080159b002ad880180e020800980809007006298804e080105100fbb480060970ecf000020803a081657900138c80480800bcb031e54804208187370022388048080031300844880200a1eb49000008801e786cec00601c21f4001208060cd01929880220abcb4100000c803808000d3080010f05ec6d0246039a580016081e5b70000fc80aa0c7a1800d208026ef00176c81c808050930004e4800a083a837000360800602a384005a0800647020be0800e0800191d9d1bc8022081461500240081640773c803b8024978000e21c3ec001e080a5df001250807608003c78c91fc801208000a320a8a080a80a2ab0003c187e18008603d6b4004c06585c0056080025108006fb00baf90028080080f00f7c8801a08003f5038a7c8052249360001497361800a6,
  0x800ad9004f18802836bfb8008602c14c002e09b1f000560252c40070092cbd700000c823a0801fbb05445080f2080e60900155c8040080187d001a4c805008250150001b4802e08521870001b0801408008f532a0988036581824006472582c0072080011925881080380801b9101aec080dc0e27280020086c8e100002880ae0801e710047bc8022091d3d1000018805008001a55d5a08805223f51401d00be811b00000483785e8554026a08031a90280008052081de67000204800c04611c0038080022d00ee0c803408252df000f24801e0ba4b0001a2377f400100800f0d04ce24800608002dd04da3080546a6db80026059f5c00280800a8100584480260800d0102f4408084080f455004e08807008001194717988056080094303616480ae130bd0004c06df38003c08004bd003fc0804a08049190362748012a62e48002808000bf08000e90625f900c61758cc003c217bcc0036,
  0x79938006e18302c0078069964003625024000464668840006080913300cdf880444efaa00012080048b77ba3c805a081110b000ed88082080015127ff2480120800b5d0ea2a0800c66be08000e0800493003c04809002f50c0024080007108001673bfb0d01e6896458004808005a7016bf884f80ebeb8017a08a42550000d480420800c5b00394080be06e30400140800a9f02c3d4802e08004451941c080066421d4000c0352d4004803a17c003236b0180004127260006e0284cc00100820e2b00063c80189ef43c00060800b9300a0f880362e9a4c00020800b3f40c4c8801c080004707d9408072798834001e15c420001208010c9004b3c80260800301268cf080343e929800b40808b1300c4e08194083043300009882340800b891dbed082500801949032550801207b894002c04f4bc00280845a9f00009c801e5d4b780110,
  0x81b9370002b8803808002e3011c0880d00d3cf80002087e85f00003480400806d7f0006e4800608295ff000be8804e19aa0c003889db440028a3e35400060958cbf000030803028da90004204c224000cba9b7c00300cabcc0086080c6eb000998806c080158f04fb508148080038b08005c9007a41021c08001af03f738841c2e027001c04b6cf0009c08004270266b880320802b8d030ddc803a080090733d2c08020076b8000540802969022168801e01dee400ae0807d53004f4080060838305000094801008017b329904c801a157ca0000a0801c8b008b74806e080043f028910801208014cb000c4c80040ebd64001208000a72e78e08104677618003612572c009008111bf0003c48022175e480816080dbb90014c4805004959400820800a6f00325880120810a030004ec80120805c0b001cb0800c149178000e0800b653861bc801c11c514003808469f90000f4802e,
  0x67a53800ec0400c0000a080035f175e0c80060803b5901cf2080260807a4b00c7cc807e080d1810023f881f23e93bc00ba09bf80001008960a300006080b0100000da9c40080e4084f861000038856808011d70d0068800c0808dd90008d0803207d7ac000a080a603004638800608002a101647c800802b0f4002a533b5800280c988800780343c8002015eb780024082021b0005208010a10580000827c5f000060ec06c00364d8328000a08032d105cebc8066144f4800e05af3b800884c2348003017b7e80020080034700beb880040801ec101c0e080d4080f19300138881680832165000848807208e20f100001c80c6080280700fda884800800047080005907c8b9005808000a33b3a7880480806dc101bf78804415c0d0004c0864780066080179b0375b4802a33d098003e083a8e900050c802408061f101e35c802a082815f000a6080422a9a0c0082,
  0x8137a1000244801c080a2b300420c807e0800233013800805408045d9002cb8800c08011f50099c0804808016090016b08006158c9400140820f2300137c801008e94310000248014083a303000184802483a25c033617cd8000960823171000074824607f3b800065919c40012b5d7f8012c08071fb004040804071a2400006080bbed006384805c12c794000c080eacb00020c833c080017fba42948052138ee8001e08006ad00564c801e08096e500b250801208003b9004f748030074cf4000c0800b8d001eb4803c080063d00fe4c800cc9aa940030080003b16d94c8018030414001208008595c2530805a3349140020036454001008006a300648c80180800959a673dc801e080020900a9508012089668f000024814a156e280300080010705c8c880140818e290005f080041fcff8003808000c10800115056ba90012080179500c73c80ac0808477000ec4809836aa4400280813b8b00015c8042,
  0x807aed00052080048348880002080002508000833956fd00160816055000b5880a802f5080080080903b004fb881743f7870006c080037366c5a88024080c9b5001b708006c37904059408650b70002548004640e84000ccb2a040018080019109c204803c080035f08004b1007b25000c08003cb46260c800c0802a250008dc806608001610107b8805a0805e2700147c82ae081d417000f2880b8152928000608092830022ec8068ca567c00124fac78002809a386100001880240800061062d00803e080036d029edc803008010c10b2cf4808e3118980008080018503483880700804e8b013128800e08001eb00b264808208002a502a3d880ea08001c90800265021e65007e080010f0ab67881220803d1b00056c8024145564004802b5640094084a7530001a4805a9055b001101c9cf0006a05e764003e05bf4000845bc858003a080300100738c8176080249b008888822c08001611f770080ae0321e40038,
  0x2cb50002608531710000ac800a0800b93a0fcb080240800655009f78801e024c240012082ad9f000d088050080018502aae8800a080c109000c54809e02ca880028722388000218b76400460801b2f00cc48800c0806727001ce0801a081f295000d0c800c501d3400469657d80014233c2000fa080031d080042500d2550056080008908001393ddc01019e2abbb4010e0285f8012a020f94012608062a50175c8806c19e2d0002a08c1805000054805647ea50001e604eec003a0847800014982a08002a0ac97c003008028210c4934804c0fd91400ea0801ead00157882460801ec500083480c608000fb04fb60819e08013d90013bc800201e1a000100c684000140836de10003e8800c082f06900008080840823b7b0008a880240800fa70077b08310050850004462c9c8000a01ff140014352d3c007801c68400101c0fa400ce,
  0x8bd600006080f4ed0045ec8052094b2a300003080080800a3d023aa0804608010a300dc14808a06ac8000cc15e868000608003b9080062f004ddd004206c168004a02ad7c006a451e9000060802ac5000c6c801408086c50100048034080139103284486d80e970c001208022030eb38081b803e6b0008e33a5b400740800c310253b48082080031d00ba188044019880001807031000100800049080007f0a4af1009c08009ad01bf4880445e6a30002a08026530baba4800407c2b40006027378001408002f90070a0803008012470132808084080014b797fc880420800b65006af4803a0800595015a80806e032bc40066080051702861880480800c5b3e7ce880b40991d55000020800c55f838007c08005f312a9b0805a01e72c018205645805140831f7b000630803cb89a88000e07060400100805e69005c64800898620c0006080f2ef0063a080420be36c0286,
  0x2685d000169d23e400c210c280003a02a99c00d21189c800024ed0b4003c08962c0004054ec4001e080036d00bb98852e081370f000abc802c09ab44005e08043b5014358803c23e8c0011a1d65ec00260539c0001008000f100eee080c208d025300002c80120d4be8006408000ef169d10813e042cb40020bf9a64001e080006d1a916880ca01f7dc004408003f51403d48004080015d1c9ac480444a9adc000c0801ad50011a4804c089b5b700003c80a4080016700edf4805a080230b00ad60804c08003e5026688800204b5840030080060d01e10480520800751002dc0802008d6429000080813e024514015a0e199001b8080e755000fe082a0020c6001cc080004f040b78804a154bac001c093f240032080296f00cf98807e080fbe90009bc800a080032b0518e88014080b0ed0001a08010c739800026080397d023d74802a,
  0x8000f1060fb0807c080002944107880c6d2ce7c01580800115080041b010f250378080002f14a37c81fe095b0bd000010800c08039bf04145880101d0da8003e0802f27001804806c320dd4000a080f7bd0002d0801e08002cf080049300cabd003008008410cab248188080e17100015480b40f67fc004e0808ec70002008010d808a00072080166900a50c802a93c588011c08002871db01080100800eb90793b08012082487d0000cc8042080bea900013880080801f0f0075e880480836455000518803c2f4fb000400802795000930807208507ef00006c809605ca00002a0928daf00000c8006180420004808005d100bb5080601ba590003829f26000b208103210009848062022cb803a60805aa3000b94801e0345f000904be490005608021490188a480106c37d40084054414009e080045d04ba0080460802159052ecc80aa08012b3092c208192dbcf940124080006b080010f06e4b50092467d500030,
  0x813fed000778800a080bcff0001bc80c00803c35003bc48036087ae5500004880900de978003e080248500d0ac838829ebfc01fe08000c7080016f09fc0100060802da1000c6c800c08024d902070c807a022b88004e02324c004803ce4400880800d8d3a2d5c80303b4f3c001406afe4004c1bf65400080803be10009ac8010a966ec005c0801279008b9c81ae0803551085ae881ee08012b5008984805879eb64001408e3c6900002c802a08000290babc080185e25b0001e05413400340801f1b00263485583fb91c000c08012b90059c480080500cc001e081212b0001888028080064d021f78802c08007570bdcb080962fc29400a8038a0400580802327002ba4803808002830098cc801c0c5784003c085f740008080b6db00076c80660ac538001204ef5c0022bf2c200044080033d06302880dc0814ecf00282080080800eef0036b08012282a24001e,
  0x7cb4401601cb81c005a080052f0662888012084ca69000234803608004c708007ed004e19007e5dcd2c00d4080068500823c808e0254e8036e08015830a44d480729f21c80088080063d003408802c0802dc50012d0810008001df827a308152bf95c4002208ffed1000018800c0bc310000812f0e0000a075b1c003e0800ed13094708030080100f003710801008001fd0081f0800e087ae6f0000c4803a2e7e80000e1965c40040080564b002c1c802a08260b90000f08030050fd000fe080095f00179c820408010e728c03c854a03d878001e07d91c000c0810f030008f4800e080962f0107a8805223436c0002063c800046080e6ab0067a480020800347080059f00d2710006080aa8100b414802a059590003410a2c80074638e40000a08017331b759c80c6080174101f3e0801808e7d0001e08001fd10ddfc8062293a10003c33cf98007803b2180030,
  0x80f3590011848112041a9000e41c0ae800542192a0004a08a828f00001c806602170000c6041224006a0239a005c40802d65046a28803208003ad44933c80640800649520a1c802608259d30008e0800608001df0e1cac8114080055d010d9c800c048214002a08247a3000100807c08be37b00001880206b5648002a080022d007604801201c25000180800e090010a08042080184d03d6e4803ca6750c002208016330013e0800e6d006c00be27d03800900800eb105bb48807e08008db08e7ac82400802a5500222c8054324c24003202506000960814011000764801ea9e30800523596ac00f20805da3007e708046080183b0e65d4803e08012d107f708803c0998ded00001081a80b44e0002c0760b8019808275c500084880cc20e0c000121374440010080047fa5fad4803608001e7619ad080ce081810d000164800c1b63f4000a0826680116,
  0x32848006c030670003c0c6c68003c12a42000160801afb149c7c805c065a1c000a029148003c0efaf00030080006508001bb03db3100f25833f400100801529002334803e08047230027108012852c4c00460807507003c6080c00ad8e002dc042918001e1e90b404980800097080033d056d3d00720800397004a5880b008005ab0234f88010080085d023508804a035f54007208170630003a0802408012bf007a48801e3468dc00543c794c00de085d72b000038801e080010100eb2480040803dab0004148006080031d0145988008080258100659880304cd998001e08010c1137c0c80540c398c001e8b48d80028c023e8005a04be1c0012086bd070000308084081ab010008b8801e036b3400060800e2f00a320805a0805507014f6480260808a6d0002e0800c08006f1171f3880c004007801140806e45001760801002340000380fa370004e,
  0x8005030724d0809405c41800260804ec102106480540807a0f000214802e0800185028cc880b6080316d0098e486600803f790290b4810c04815c00c808347d1000104801c1aac6c00507ffe74001e08055c9001d90801009601db0000308030082ad7900009080386460a00064028ab8006608004a901002c8012276588001408029f3002180801e082e3fd000a9c80041d18f4000606ef7000e00800529b34830803c08f60800100808d37008bf8801a5afdb40004292a04005408040df006594801a2a6f40002a081c735000a3c801c026664015e0802da1000d88801608eb70b00003c80120803f6702962881aa0800655002a3c85060800e590025a881fe080017b02dab4804eb6827000180800e57003800800c08004439f914880122b9b4400dc08016f700b454803c08001a544d594801a663a60001e01a62c00280815d63001404800c629db4001e8ef080008c,
  0x82984002405964400420813cc90000c8800a0381e4005a08009051d5560800208053810018bc80160344100068080004f046ca0800c0802d8900660880ae080f2bf0000ec8012080037300f928800603ba0400160a893000362dc0cc0012080003b0abb408048080035508003d100c9f10018080069d013080800c080ecf5000ca8803c080017f174f30808a0803611001e84805a22abf804e6080002f08003350d205503860c47f0000408257b90003a8802a03e274002a26a7e0001e0a4904300000c801244fac000320801051002594801e08006494fc5e0804811051000580800e21024ae080d203e904001808005c90272648044026024001208001cf0ff320803408002c5019338801a0fa72400420a7d4000900800bdd0016608018191510005a080241904eaf4802e084697300042080420800b930070ec8014037034009c08029230024f48034080025f0cb0648012082a31d0000f08020,
  0x8635c0088083c2e10005dc8030080adf900084c807e0b398800ba085c20300003c801201d7c0001808004eb024a50802606098c0004080008b08000d302b1350008082482700040c803c08023f900164c800a0801a4d00222080062bcca4005a1328a0001a0bd67c00d61371000054080160f013f98804408334f900005080be27dddc04820a2c07f00001081de0d8174000608065a5021e88805c08092f3000230805e047fc400060800e1d2c9b388026028b4c003cacc97c002e27e8c80062045824007e08000e50135e880cc398e90005a08002c5007acc8190088668300005480260828d5d0009b0801608009f700587480060433f8000217e79c00120800595bd84708034462be800120800515b99424803c08007450879cc8434080be5d000ac483f675e3180022c88bfc00780801549000bc4804886979c006235725000280307200056,
  0x84dc890001648006080398302cc50801e080059f076edc802e0800191009498805c0802027001120804e080ea19000eec809a080010f0234f081c25a6e3400d80801ddb02a4a482c4080005908000bf0cd58504a608129c70003b8801009400cb000018800808066b900059880be0802d4d0207fc800208001f3007c18801c080094d44736080300800013278d00803e080481300278c802408511150000bc800408002d70308c4801e03283800320805e070096ac800c0802e250017ec803001f72400107b4c14001408011fb00efbc80220809e81004110800208027b3000f94801e09ada6700001081208dad3003d224868c00160800f43012cc0800c1333980086080e09500014c802e0800c11295bc080420800685042504804e08021590026a080900800c5b76ba8080200800a6103e3c08088020490003e39553c001c09229ed00003c80a4ba4664021a08006d301230080020803215000484815001aa7c00340801181042e1c80561f50c80042,
  0x8002cf02eaa480cc0801ab10231c4801e0805999000700803c080892700f1788060085acd90000288034030f6000380800e1d00905080fad7c6f4003e08005272e7480801eaa4e5c00160867a03000048800c080003508001018fd601004e1a676c0006080b82b0011e8801e08003f543d9dc800e08004fd24eb0080240832b5d0008a880241a9470002202d51c00425e5828003608021b5000984803c082bfc007a1ad290000a08002f9079f2c80620805123001a48809a08001eb03444c80660801f9d0067088050bd21b8012a084bc5b00005482d8185e3403720805d41009df0802e0800623216cb4800604c458004e08004cf09d9ec8032237b68008208011050329ac80660802c0f01c1b8803811b2c800400800b5d16d7d880e0508dc800040803d79001c80800c080008908000c501e139001a0c9f7c007c03597c006201df98001c065040000c026a78001e0800949014f7c8038,
  0x41a45c00620800dcd00556081680800d8700289080520801297039f3c8032080119b0c534880100dfdb8000e08001af3724e48006538f4000460800641003a5c8324a1fdfc045c1dc16c00260800a810553b8807053563801040800013104000808e0ea5ac005c66fafc001e07e110006c097b8800100800f47448b7880180800335080035f00d5a9004208002f5044e14803e1029f800720804fd900223c8012c9c040000a96108c003808006ad61a66c805a0809da5000608803608022f704e704817208404030000d881ec171720064e0800821035064802a0681f0000802fba000040802965028f98800220d824001c1e924c007e080289f00162080740ae5bb1000008800483f7f000060806d5d0009e4806208028ed00ba20800c02ac08003012eee800340801945015d80801809261000140800ed110e458800a08e11e1000054801e4bdb780002,
  0x8235f9000c0880120800eb10cf46c80188449e4000a04e2400012080047f0ee9bc81028fe3080284080a7d10031f0834008014bd30cc90802c035168000604fa2c002e2339d00068080020907a500802e08030d100d584804402bbbc00163de0f000984d95c000d808008ad004db080ac0801583342a3880140885bb3000050807c080150b0010f8808c0c1580002e08011d1023604801204d100000e1c3844003008004070847c4804002d2ac039608038b703679880020800acf28fc0483a85817f40084080fc290007ac800608017cb0f2d10800a08566d10000e4803c0c6d8c00140800a932889ec805208337ff00034880480837495000198809c08003fb00ebb080928e2d4c000a0d9e78000e043b8c0040794a2400061e4ad000542ee9a8000c23c6d00038080010108004cd03ebc100c008438f10001c0801008025730443a0804a082f1410005a48034,
  0x813b790033ec801c1624d4000c02cc64006005a2c4001e08015c5008d48800e087484001208847570000288052084853900009c80140800e4b004b4c80be0800425006f3080b608067310064e482b80800293080065300b735007008002dd0427748038080128f2ec484804208000ef012e0080100800199013560804a080010708002ef00db0500240831bc10000dc81d40800abd45f31482e80e9d7401f2087022500002880460813e4001e080006d08412080120824c3b00009c800c080314b001d4c804a4056700004a42bd8003c035e5000060263340024080017f08003f101d04d002a08017b900a218803c114150008a08005a7003ad480d408023b101e94481de080094f032e388012080c83f00699c8002a8b150001e08003df2b325c8018170c2c006a0800287080032900e97100180a87e00006089fffd00003c805a081eac90001e0800c08042d3014da880020426d400100800f4301edd4806608002d70067c8805c080527300aa60809c,
  0x34cb000f0080114503c69080622bb94c000a08010b142a09880200283e8001c08006ad9293408032215ccc013619abb002f0080397d02e310805e0813265001f5c803808027c1007724800a08001912bf11081620b064c0008080ecc300040c803c,
]

theorem S0 : RSFrame.seg 52065157000000 52065157996924 0x410400000110500114000114100000414410014410104104000000110004410404104110504114000114514510414454154555515545155150515555515554555145554555055555515115545554155555154515144555514545545454555545515515155550555115515555555545515455514555145514555555554515555555144515554555455144555554555415455515505515051554555555515555554115555554454154555555515555515515505554555554554555155155554555555555555055154155555555554555555155515555554554555555555555555545515555555555555515554555555115515555155555515555155555555555555554555555555555555555555555555555555555555555554555555555555555555555555555555555555555555155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065156991808 0x0 D0 7659 = true := by decide +kernel

theorem F : RSFrame.finOK 52065157000000 52065158000000 52065157996924 0x410400000110500114000114100000414410014410104104000000110004410404104110504114000114514510414454154555515545155150515555515554555145554555055555515115545554155555154515144555514545545454555545515515155550555115515555555545515455514555145514555555554515555555144515554555455144555554555415455515505515051554555555515555554115555554454154555555515555515515505554555554554555155155554555555555555055154155555555554555555155515555554554555555555555555545515555555555555515554555555115515555155555515555155555555555555554555555555555555555555555555555555555555555554555555555555555555555555555555555555555555155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065157 * 1000000 ≤ n → n < 52065158 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065157000000 52065156991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065157 <= b) (hhi : b < 52065158) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065157 52065158 RSData.cov b hb hlo hhi
