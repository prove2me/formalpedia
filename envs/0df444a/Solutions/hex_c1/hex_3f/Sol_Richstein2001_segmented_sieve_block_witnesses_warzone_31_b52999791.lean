-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999791
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:57:04.991596+00:00
-- url     : https://prove2.me/submissions/a72959d9-fd43-4208-b544-85486201ed73

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999791. Every even n in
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
  0xab3dc00040805215001a34807408e09c008808005bf1d019c803608065a1000c0080420d470c001a0886a8000408a6cf30000c080420bd7a40036080157d002430809c01c0980080080100f0013e880180681b8005808006bb6bfc8881c40814ab300017080a8081ddfb0000a0848c0ee1c800960250f4002419920400ac03b49c00d2105f7800c802b108005a1dcbfc001601f638001808000fb5a4098804808003a1080e08800c080b45b008490806c0650b8001408016af04475080400801bc50d5ff080180807a5f000f608092080359b000e5c8054080531500c9348028490e3c001e0800d033fd4e8800c080016735d9f080540804f190005b8800e080008b1156e4806401fc7400200801f9101c2dc8052052b0000144734080084081c529000fd0806a3d091400140ab914001c080199300141c80240805aa300138c807e060f1815f0,
  0x800d69108d8080c0080201d00090080380800059030f1080c008010f10072b080360804723006d3481840845d6d00036c8006090c189000030813a02cf44074e08000c10b8c80800605c844000e081e67d0005f8804208030fb067924802a08020fb00578080220cf5340050043bdc001c28b4bc000c2eaab4001a0800655180c68801e03bd94000a080028d0800359011329002cd2bb90003a08016e5018abc801e08004fd005f4080020800e350b0dd48028080241700c74480087b083c002408055b700122c80340804b590032dc803e080045514fcb081c808006cd02f860801008043af010980806e416cec001008005a7108c548020080201b0e2e5c802e050808004201ac7c01ac0810ca900112c8532080017b064f08813407c2400028080016122e1b0801ec6b6dc001ece605800620b708c0028080048101f8fc8138084f54d00003c8014021124001208019ab000f888018b737780006,
  0x4a064005c0980a370000148004122b1400143b7634006a9decc001f8c44490002c08001f735d7588028a3f758032606b41c0258080005302decc80880a85ac00e008174fb00041c804610000b502a330803808005290155e0800c08043a501b128800a0654540084080087100219c802c09cafc00041844c401a006fb140034c79aac001e0a8f48002008002ef255bd8806406ab6000260800347069fdc801e76fb880016772d34007403cd5400460805cd70005e88072a73874020408001cd59073c84b6080261501b3608042080035502547c80bc124dcc00420800eb70033a080060dd2840012080028317b1b080343199080078080019902c1788002081473100019c801c08001c100ec048008080105100160c80a205f2a8000a0809e3b0001a4800224e630000c0800a8b018c288022080e14f0072e4801a08007b50109608010,
  0x9769000c4a630f800080809f6d0031a8808a069d0c00b8084588700005483003662dc0014137cbc004204a6380006193f9400780221740042663938005a08001b717294c806408002dd0ea72c80260800301a808c08064676578002c6ca1e0000c080152b005df8801808b5ce50000688006080889100316c80a00805ddd00284482f40800c8934f04480a4080108700a79c80d24d7028002408003cb0e50108004193cf80042080002b08000e3186fb5001208007c30347408014080cf4d0007d8802a08001c10d3b1c803c5280dc00f429e8cc001a08006a3229570813e0808db5009cbc80ba7877c002080806d2b016d7080c8198d60018a08001df03fabc80020800013210c2880d60804b0d0006fc800609a83000124ff2240002087398004008009a3a64688800ea0e6ac009c080321700301c8006087ca9b000028800a0ae6b400de0805bf101d778807e,
  0x142f4c004e0800e7502bbf8802e084ab670000e480382579a4000ad0942800300802b5500e2388236c0df24014208169f1000438803e02da9c00425461e800780370b8067c08000ef060780801808018b30eb6508026080010d0288d48018080049d0113a4801208028970032b0801c0df098000c0801d5302a660801a0c61b7f00000480161d6a00007207692c0038057094001e0808d8500a870801c035718002014a2a80052086402700015c808c049664001c08a460b0000b480500800aa9001d9c801e08004a98c1298805a3ac6f400d28a179000300467f0008e87ce7c005008022e50058848030076ff401a4845f5c00ba08005cf0a614880406af9f8000c08003370800449017701011a2c745c01fe080adf5006e7081e0628a700014082e0800960680e400581ff6bc004a04e33800120f91c40042,
  0x824ab1000360801808011a504c7d08008080050902bde08030053800000c049598005e0a04c7900000c805610748000ca080904300036c802418aa64003e096578008e080da7d0002c4805c0706e400d21aeb1003d008003e500771080300d6d1000320800167080016f14b3ad00340801319004f7480de308538007e0807d9f003894802a0806dcd009498805008065f30014c880305e64f800ea0d01d401420af080001202910c006e0890581000080800c0280e80010080147101e9d8803e080b8c1000724802a1f9a68005e08003df0c983480b63996d0007c080279b02a018804208011c301188c8098a81e44004608092d700b89880060d35b4002c0afbc4020406eb4c02460fa5a00094049d5802181c78d80010023c580012080fa6d00069c800c40b56400480ab0ac900000c8044080014b046604803408013af00f114805c,
  0x800283005904801a1bad480094100004f08000b3032401002a88c80c00248bba14000e08006800400807c37009528802a04f2cc0194cbe124012a080f7cf004248805605449c01c2080489b0007b882c27efe9400560808cc50005c8800c0802f83018e8080300800685007c608016080496300d86c8030021ffc00e40806887002ebc819a080207d0a3f2880ea345a64001601dfb8004a0800517015fd48006543c58000a0340d40024802794006c021edc004a06e4700058035e80021002f160007a0808a7900a21c802a080006708001c10505190042080058f9030048024080092302d34c801c08004257b774c800208a5b000240801ac901d6788064080010f061800843a081c7c9000db48052049de80006082f21b00030c8014080023bd5823480de0801b73001d68817e080678500c87c8012080035b0485b880260800a9f003dcc8012100318002a0805123002ddc803a,
  0x80014b7f13a480a20807877002a38806c1374a00030080e08f006700808238ea4c00063c6390000808642a9000160809409931801380e2308013e0fc8dc00ea0800107d3546882c60832f630000ac800a08027b3059598801e080f75500023480140250cc00ba0c5f8000b4c46fa801181674480036054174000e590b6000660505b4001816dc140046080025906b1d880680258b8007c05bcb0001a0800b7b001e94802e0bcb80002c080e2fd000aa880344329c0010808001330b139080e4090d9cb0000188032a05c2c0048080195101f44480220800527031050801a01d03c007c085343100005483fe18c8d801bc028030024c080028d0077f880100c01680086bd34c40046080e1ad0018c0801a0803a6300fd24803608065fb004220801c0812373000168802c0806c9b000b508010080057707071080180801271001bc08072,
  0x478ca40008093ebc00600800f67013c3c80300805b2501c6cc80ac081702d00024c805408008dd0a29b48038350f2c04fc75c3e4030608000d3416760810e08089110003cc805008010a500177480120801b5901da80801c74cd18003002cc28003c0800685c178b08018172bc0000802cc90003a08007b504838480240806c3500060c8038080801500049c80180801d3901b46c807e49671800187c8e480022080a9a300ba3c8002080009d055fa080e81fcd70000c0808f1500aa5880080800883013c78807e1af58401240800151080016702592d03f608009c70529388014081b3e900047080040800c77010fc8806808012af020ba8802a079ce4009c0364fc002a02c108001c08016e1092d608030080288103b7c080365b7ab401a008011ef00fbe480180b7a0400dc0f3f3c02a6080038f0bd42080022454ec00060801517033710801694ca64000e02e1d80006,
  0x1b57800ac02eef0000208016b5066e2480060603a0001699735c0012d016d000de080006b05049c81ce100000da37ef88294087b013000030809c0d9638003257c01c002a958c60001c08001c901b7f8800208026d5047cfc800a03c870001e080224b010d4c80480800a9908fc7c80260800295009d58801c17ff4000320805897003eb48022b08f9800f2080be5b0004b48018083b63f0002ec8066021b380084094fd0001c041b680044081518d0000b080180800b990016c080100761a0014a02f664041408002d702418c83e0080027700d834800a0bfcd000302ee5d0001a08098e3000184807e0802a0102900080121ac92c0034080088300260480440801b2f08debc80460239a0008a08000bf052d6480020861871000038803c22eb3000420802303022874802203b5c8003e0856cbd0000bc80460800a7b0021008014080ebb7001328806a,
  0xa9a41500000880060803637041d7c80041035b40078049e0c0050080ac5b0016c480dc11703c005008003f11ee92480220801aab112b48800c07ed500008125780000602ea5c000470464c0030047964003e0808fb3005d10801e084413b00013c801c090d2bb00003c8026054ef00016d1cc34011008092c30004fc80ac01f8e400180ab924007e08001c908001f30a7a01003210a0e4000419dde4007408031db001124802460a9b4022842fea402c40800ce5074af4821c0808ce3005974800a0802af104f740803c08026290038b880200800623002c98801010dce8006e3a1b0c00ac2ee12c00506af8ec00e45802ec00700801ead01674c802a0805d7900d15880260d62f400220cf4f80060080371b0499f8803608073c1010164803c080317f008de4803608155e30025688042080565d00066c80f008b570b00002480360b1e880050,
  0xd2905400140800a13058c8480280800d130155dc80360800d0f0048d8839014626800c20800a6f01cc24802e413088000608001670430bc804a0800c5f00455880c6081985f0001848034080077315d74c80bc1d3da402b00800e3b07722c813e050970001e2e9224000608020b107879880740573a000300801a3f01070080663a082c004808006a101234c80460800595193c68809820e7f80144787de0022808021e5018b5080780809c4900e1a080400803d2d0092a0801409a8c800400843825000468800c080269f054ba0808c0800313080044500b9c9003401b6600026054434004009584bf00000c800608013f9002d78800e05b46c00820834fab0000a8801a08015bb01016c80a008020c50b3c7c807a080003b133900851c07e298001201c58c00040805d5500063c80420802e850014b880180800bb70022f8800c09a8f00006cf9d74016208001010800251057f0101da0ab6fd500000c8032,
  0x85c1e0007208014330030f4805808002bd07778480e62b0900033658237402f81618bc014005669c003c028d9c001004b21c0014080bdef0005b4809a080040f020250801a080157d13aa74809640abf00016084d8fd00024c801208034bb02f580807805fcd0000c081374d001db8803c0a9500008a0800b9b0482c480083f8a8c004c7e248400cc06483c00324953980022080059341eeb4800c0800c0705d30c8038080a3d50058ac800a249e8800d247c8a4019408004a30a1ce4820408003b900ae4c803a93252000026c92ec0052135d6800240febb000541e0f48030e0821d670001b4813e39e6f0003a0a5924001202236800660800edb001b6c80142e2e44005e080f4750006a8807430e440000a022434000c0c2f340012080000b903210803c025968002c080cd9f0004a08022,
  0x80988300166480060801e890060b880cc081a353000ad08072a2ae6400520800119080059300f9d900322ebdb400960812d730010b8800a685efc005c081eac9000644801c08012b30685ec800c0801885002064809c080e1b5000864813243506000500800455027d00801e080132d322834803a082290001ad1eba4003c080380b021c44803603228800286e92c8003c0800aa9007b30805c311228004c06fea0001408003731f57e88040080e5a500271882a808005d109a11885a40800137018ae080cc082d74b0001088062087ed6700015480721a5ca000100800017080016f0ceb8140981fa2d000124d0d8c002a0d3d08003401a730000e063e4400463535f8008408075770003c0805008011590fcee0800408006cd03ab7880240812b810000f08078080003b0659a08008700930000c08004ff03d1f880301602f800640802f57001410804a0802fcf0006ec803a188e680014,
  0x804b0d00338c802a08001b124e89080040810ba9000408804a01ddf4003008005d1052c4c80040802d07000a5c80361b9a80002c441e7800d208657e50000a482aa080028d22611080cc0806e77008ce8800c080ed1100528080140800ab5c4c2c8801e046bf4002808081c7015324800808007453aef6480480802e8500427c806c9cac9c00ba01d86000b4080018d00c5488148080d7ad000c48833e09e9d4001009e454007406016400942e2a1400bab811a8003e080007108004eb06cfd500a209749800243e95c000540800869493a4880240392f0000c08000a701a9c8800c08017cb0160608066bec8d4007c082855300015c80020649880030080a3b7006ae8801e178b8c000c08015cd0040c480288294ac00620809c0100061080d8080015d7edee0800a683664004e085b9c100021080440801b7f004b288040081480f000108801e080085102316c862a22cd280002,
  0x128ac00002024d9c004e0807d530061a0805a08105e900025c8010080043f06addc84d4081574900029480b440ae5c00860d3b10001208005150d13a4801c080047f0301748048080013901374c829010b7f4022005a42c0074a777b4001e0800509003c40800c622438001c399b70001e08001750386dc80a408053ef00158c800c0802135002e3c80240ab7840058080538f0323f4801e080006d08001330f31e1000e0802c0900058480760800b8d12e9b880c2080b98d0013e48046080139d011da880180804efb001a2880560800abd027c7480040802443009a4482169384a8000808008ad8024d8809a080013d01e2048038091c6c000cdc925c001e050090007e35671c0028080843b00036c800206aea0002808042e30004b0820008001bb01ca90824a10e4bc019228f398003c3d842000367d78ac000e0806f11000218807e085f4df00005c80102b26cc005c,
  0x80022d080025703ca51006c0d2408000c6f7b60008c4feae8002a08069e302170c804c08003350053f48020082bd3f00071c80460805aa90006908302080259d002e7c848c25315c003ad8cb40007805301000060800fd900b454800e0800b51008c98807808009850031e88048080059f1daa5880ae14b4d400a608000d3016e0080d80801003042630801808171bb0001208008080430700077080280654c0002433d8d800140802653018f508022048cfc00021162d8003c02bf30001008000c108002770240910002081b14500013480b4080c3c7000124810c08007c9473b8c836608006535d49e0814c08658870000588136049464027801c88c004008000651b008480180800287080042d01abed00140801d9900455c802a080338301cd00802408016091075e8802a02bde40006076bf80006d3a6a40018920aac00a6080033d00a830802c091f5eb000038807c0800e35011880802a0804b31006f6c8036,
  0x8001fd00c3e480186fe28c0068080028701fec4804e034b98005401b1d0003a0800c73169a64863e16c7e000540800a7504068880040800f6b0e2dd0805608010f30029b480a004d76c003805db9c001c311904005a02ea88000204d33c0022024de0004405f588002e9833dc00668d3c9000fc12c588004401de7001920801afb005a34800608000a3016c4080165872bc00120801ca301deb080020a16ac1000014801c0879f0300009c802c080206908b6fc80280951a8700000c80060849669000180802408021f1000df880800806c83000368819608009fd0a275c826c08003292670f4820e6a03c8027603e37c0014036acc007628f008009c080017b60cba08108581bb000120801aab0e3ae4801804bda400323e8568002e0daebc000e08000ad08000b5076ba100540800b15059ac880060813fcd0015348006080142f0029e08028,
  0x80dc490004448020080108700148c800c03c05c00a604beb8000608648a1000084801208001af010fc880300805c1d000f78802008b2c800340803fbf00147080e00800f5b01ceb080fa0857bf90002f48074060c8c0780032ffc0030080152b09b854812a08004430164408002081002b00211c801602ac300038080002f1b026080520ab7a40008080033b029be4803a0800161087ee8801813a4a8000871d1a80004080014b3620108006080058f02aa44806c020c7c004208059e30003a8805a080125342726c805607889800586dc4e8004a0e641404f208a4c001cc0803ad503aab880480800d2b0070088026080ae8b0092248024080079d00370c80643f048c0030050574000808041f300e27c801c08089fb00084c803808565550000a48030a23fa400280800a3100435c807e01b048005c766240000408020a10bc4d8804208006d9021cb4803cd008540054,
  0x8001cf080022d023e09001a0801a7d02c8c480a008007c9646d64803c080015d01ca64801a08004a305a118800c08178cd00010080be7c751400e6a0d2e8002a1037bc01de08011c5001758849808000c508001d3035b690014080953500ab50800a08508db0000fc8056073850004208006650d726c80128aa748000a0807dad008e2c800c080044502969480320802225006d8880d2080080f02653480cc6988c401d23977b8001e080017b1ed7648054085434004e080021d0078a8803e02a7f40024081d1bb00080c80a808014a1025aec802e200b68009e0801391000d1c80344d23d4006e080010f0110c88004080009508001391845010018080296500f570809e080010d02eb1c807c0800eb90063e4802408004490af9ec80681c199c01080a798c043297fe70000604b91c00ba480650002e1a82540018086db65000024802608002810109888010083b9b3000048802a08000f104ce3c805a08004d50a8cf08012,
  0x80019900b6d08138987f000026080052900c544803a0264c0002abd9c3c003e08003c700f1d08024230a58007e08022e5000c2c801c19edec0030aa35d40008080430f0003ec802e119e0800964900a400540882885000084803222523000041c2198005695b25c005a0811abb000158814a0801a4d04c744800c0800b6502c3448102b02618000a080ff07000114802c0800e3b16b874805a04485800300802309012e0880162b716c00201587ec01aa212bb805be5b034c0004080a8d7000414803c084817300008480149a274c002e0800d85002e6880200800101043898801608002ab3488f480500801a6903bf548022114be8002403a68000600387c0000c09c168004e08021b502fea4808c2247dc00ee08035bd002658800c039300005c0803f67004958801c08435d90002d080020803bad000a7c801e084654d000070804c,
  0x8100730001d4818c08003730fb37c80da08003b9073fa8800a4820ac0096080032b0059b8807e0871440192081c92d00052880200803a27010588802404bd300034249ca8008408044d70028e08416080011908001eb0a02d500162a32580014080486d00a0a0805a02795c005e0804a870003f0801e080796701677c80085a8fb40016080013308003a900feb90032119f0c007c0807b3b00d35c8038080e8db00019c8102080080f001ef8806a21792c044c0801aad000d9480101f106400320800097020a2880280b8ab80014080009d021500803a0805fd50004d4806c3d019400080bb00b90000048048085262d00033480720599b00076601be400a80667ec00300800d0f00134480720800a570028b08098346880001203d634012401a0640036086a9cf0000d8809808011ab05fb18801208005ad006794801e08036050006888028045af8007a099d22700001481ea0807673001e008348,
  0x80013302eee4815c2f76fc007e08004a30a69688078080094d4bca388014100013320d0208096216c1400060a76b39000008811e045f9c0044080005908003a110d20d000408637cd000054800608015672e6c50801a08003b30197b481c67e9f900110420c70001204304c005a080e9ef0009f880400814a17001e1880140809ab7000170802a0bdaacb000004807208066d101d45880ac02bb60004447e5e800b842109801040800f6b4a3920807091bd80016e030b4c00c808035bf014c6c803a3b1420009008140d100108080d808001eb05b0b0801a08000a70c589c801e0829f57000c2080122071940006277a50006408002230c5298816418ece001500804e95000500828e6a4df4003c08f8d3d00004c8004080683b00d434802a111ed000028425dc0006081236500350080160800a630b02d4810808001f308004cd01080d0054107b4400fe080056501c1e0801e2532f40010,
  0x8014b710120c8028175f2c0030043014000208003d1009b08809c0853ba5000050806c04d948000ad6827c001a0800e3b002a10800a0803eff0036fc800808003f50038fc80300800955083324800a22666800aa094bc40028080017f0f443480c0080228500122480740376dc0100972a8c00500800a6300bf8c80600800ffb049dcc815c2c9b1c0090b9ce0c02460801733297f08801008061ff0042188002082d5630001dc801c080605300a8fc80b403e4cc018e8fb258002a054ed4003a081304b00042080060819fab00035481320801aad17bfb0804e0232ec001e7b49f8000608010c900177c805434f0d400862dd0a8007009f79803bc0251c0001830a9f000360800425080bcc8060080beb7000ff481860801bd9002c68805e0ad544006608048470368d0803618e1cc00600800493022ac4804e028308008c7d759000e2,
  0xf708000cc08022db0061388014209840004c5772180026040d3c0078082b9bd0000c480a608011d70019e080560479b4007001cfa4005a8c15a000268ccecc006608000e30164a884a20591fc0020212c44004e080957500bb78800608000d301fbf4807608002dd019950815c080751f000ca880d4975df00076080138b011c4c80a478def400180803139009f34805e0813ab700183080083288e0001c08000b30387a880021fea3c004608018c704d9b88018021ee80008080c27b00252880a8080045d1d2568800410854000720814243000504800e40b94000ba080022d4adba480540816343001ae48010142614002c01beec004e080079f049b1080f01c8d10001e080ee0f00035c8052083596300021080420323dc05d20800c5b03eb88800c080201b08aa7080180954bd700002080780801e1301c6d0801c3200b8000c080085d001e608032,
  0x83028d000a4880700f7b1800545cd570001808207f50006c0800608a8dc005608009fd002fd880a0039fd8015e01e914015a2a514802880802a6500097881e01c30c800723f714c0066080c7d50007c8800e080157f007a0c801810e1240058080e2c90013ec804e08009892bf2c0800e0810c79000134800a08015b503ff30802008002f90097d08030020dd00034097728004a0a47d4002a01d1a000660ba00c30000048262564db00122110414013820eb140024cc895400f0080628300060480825d3090001467cb68008235f46c0026082358b000148817e08002570335f48332085a7800040808351002af0803008003591475d08018037a400006081fb6d0000b48026b0da78004c10c0b00060081171d0004b0808618dad4001208017ff009c2080a6080928d00101480d408013070225c48028080020b025a1c810e,
  0x800283007e28804260e3cc0082717c90004808002ef005a0080540316f800540800c2f00c870801a0ee7cc0094059334004208000df085f50801e08007b58d5124800c08009fd01ac34806875ceb4007602bec0004808001756e97f080d80800649bd588080660803f0d022014803e08030e5023d3880048785b0000c83a018008c02080000b80800c070089108114080236b0d1e988248080cc190001588498273d28004008023b10012d8804e08010af0023c4807e081326500015080065adf8c00060503e800480800565103818803c08008bf0023108050033530001e260bfc0024bb261c0006080033500acc08058080159b001c50801a08015c5001924809a0801ebb06124880080801ddb0606f8802a3a9d24004e0ef8a80012357ee4000a024210005c083af6900011880f008004251a9528807c080328d0128a080301ef30000a806d650005c,
  0x8000490d8a8880043b3820009808036d1044cf0818ab510dc002c080108500209c811e858fd801320800d2d00e1b480fcdc2aa402f0080386f001364803601d3e0001608021b30107ac803c0806efb013ac4800840f7b4005e033ff00032081aec9000364801c0b2854000e08005a7450dd880461040f4003008000f1017a9c80b0080166904d05480046ac8b40050080042708004a9010d2d02fa1d327000123e3ecc0034080d531002844801a0c96d0000a0804eb3002904801402a3dc0022080047f042f30804a0828d6500072484bc080ddcf0001cc82be080096b0f300880300803a6d00c00880280801369069168803c06d56000120802345000bac80180ea3b4000c02345400440654440010029dfc000638000039a7e80c02408000ef0236b8801e081257d000ce4801208000c503bb0880180802417016ba8806c0800593401af0800c1dbe7800260800c5b01aa2c802a,
  0xc106800e4790890000808086f5000280801e08008a55e964c802830ac14010202c4f0013808007e11e438080da08d82c002208bc91b000018803208b6d0700001c802e1325580032022bac00d82d62bc017a080446f001e40803a0e4354013e1efed0004a02035c005231eac800d81758180104080a31f004060807007c50001fa096c74001808009710be624800a08000b3176658802008144e900054880040a6c80001a08128d70027bc80f60801b2510d420800c06b6680010294b2801562d198c01d608012310016308310026e50002c291fc8000c08000a70efec0801c08007370033788002080018d11f47c801203dca0004c080049d1c3ed8801403d9600054080d973000bc88046116fdc003808438130001c4801e0823b61000340804c0800083044d1880a20800f0d0230ac8032080139f00260081a238b9a4004a,
  0x80472902964c800208023450052d0804e080575f004b1c8066080023b2a1b38807601a124018638000037a8150813a091a8ed00002c800a08001150800481025cf9009e08042830071d48058080044f1415c4805415428400083ded84000c080425b009ecc8094080147101a07c805008003d70337fc800c08028d503454c80641b147c00080801ea10031c4800c0804603000a84802a0ae4580022037efc0024080e7890016d4807279e6a800060801ef700159c804e08001cf01497080e4390198002608006c5277f9c805a0389180154080037101884082d2080092f101594813e080d957006820804608005e7016f2c804807d49c00260814e9d000298802801f66800f67bb2ec01c803053400120803ae103d728802a0800c0b042b948008080061731875480060807087005c78809a82706400320d61c0002202d39c00508722cc00d22d4f280028153c48001408000b312b4408034,
  0x8018ad0028cc815008003973e72cc8034080096b03d0bc8024080cd25002ab4801e1994a0000e0663a400160800409334998802c0804e1700040080468e20b4002c0d957c00460e6e50005008003df00619084ec32e79800460800a3d62a03c8006080006506b880803e08013eb001aa4803608020c3031d38800a08013430083ac804208002bd1e960080da0804f490004ac814a081c5bf00012880be08000d330ec7c80540807b9b0002c4803001e294004e12c8b80032db7a9c00540bdbe830000048088085491700015c803c5e544400860360b8001c03ffc0003602cfdc001a08005a78049e0812c83dbc8001e080585d001054802804eb4c00a4080710500554c810c08008e9039c54801e08259df000060806008196b70007e083d808052c30009f080d2366f0c01ac05f8ac000c40d504008451723400123d517000160801c19002514801408002dd06bb1c8004,
  0x80085f3cdca4801e080100308a7e080080807a11001f70803c0800e21004ec8801608002b300c714801408079ab00c05c80060801b9104b578809608002e700607c801203b668004008015430b02388006080e4490003cc802a081494b0006188018080062304c998803608008ef00204c802c85f5dc002e0811d4f002c5880560808ab3010d6c8042378548001208008e9004bc4803608003290139888160084886b0001c8804408039ef001bb0800a54bd3c005a08c2d89000048806c08000b38c59b080fc11d198006e0d0954008208030670023e880440803b810315b0800a047bbc001237d5c80048118de800de08009ad2331fc809c0a992c006e08044fb008378826e01c76402120549e8005aaf52e4005414683c002e0389a0012608021a1000984803c0808ecf00027c802c07f7e4005408082310024ac805801a2d4006c4fd4b400140823b8500023c80ac0813f0d0003fc8194,
  0x8004cd008c14804608001df0800269052879002610b1dc001899bbc40532057c78006248e98c0016080004f4a82a8803c08007d3925020805001b10000120800851002b348046080398300cb7081a4080235909ce2880800e8bb802040800565115600803c08000a354d0d8805e47a294001e10b390003671996400802357bc00040802b4f000d2c806c080141b000f24800806fdc400181f495c005e49393800566cf35c004206d088001c3ff96000500801181001ac080040803f7d0011b880060a87a4100000c800e0800aed2a2e90804c022f9800789d3608000c0ca170001e0245f40044080fc97002a4c8046080207d0073e0800c0800049126768807208002dd05f5a4815e0801b37000b08829a08004a90370dc8052080006d080007f2af8d105ba08140170005ec805e0828a1100066080442899e8000a03b484002601a4f8000a08004d5005ff48024,
  0x1fe84027205013800582f5938007801e6d800800800301080035b014d99008a168d04002a080118d008890803c0801795000fc880042d1470000e08003b903daec80360806c73000a588006082b4e3000b248066d3aef000282950e0000c038ad8005a07208400440205e4000a0802335000ac8808c080191b0206208048080377f036b90805a0521a4003408075d9000f6c822408222c100078480e80e25b403ba080092508695880780835a77000228802002a78800461649dc00aa08237370001b880d6080024189339480cc02d36c000222e9d0000c0856e630003388012081b3ad00071c8036082d0610008d8806a080102501bef4804a08000bf1ba000801e25e4ac0010080aea700ac4480c20800cb5001fa0803a13ee04005a08113ab002448803202bb04008e0801529003d388026080808d0007f48030080253100382c80280804e350022ec80c80802c3901e44c803c,
  0x80025108ee08805e3956dc002408061cd0089f4805a080121d0038d080060851b3300003c803e080243d00078880240800b898ae900803608167cb0000bc804e0800da30664b880220ff114002481ce64005a0800043080006131c8d900800807cdb0009f882aa080035f33642c8282083797300006080020817c950005248090083af210005848064086ea4f0000cc800e0809167002998800a080891b0061ec802a32ead0000e140054003408001f7080038b0205bd00a8080396b065394802008000a30a10a480523b28480026025fe400940800e2f063cb4800e02bf1800f608026b300d2d481b009851c011a17b8880172080a5d90018fc80025975c000b20ce97c00c808017e100a7ec80340803fad00048c80263a5b480006a990e4001e047830002408001bb016538805e0802c3501ca7c800e08025cd00d5b0802e034b9c00420870435000030805a03a20c00ea08062dd000e28824008001990336488306,
  0x8198f500089c803408007db00545483a88049cc0066080202d0226b0803208097b100f28c80a2027c98005a427834003c080230b006a6c80100845ac10000b480c2080d60f00590880f40871b39000030802408000650cafc8800e0801f0100763c80340808fb70061bc8008080835100439c800c0802803010a2c807c080f8a10000fc801208029a10127e0802a08257b90006b480600805cc9005dfc803208009ef40869880a0025ff80278b8d908044246acf400c8027824002805a6fc00140800d3f22d5648016027300000608029c300297c8090080030107eccc805408243e9000984800c7975d4005a1fc7a0005c08027c1000ef8802a080115f000d4c801e08255800060ad1c400342174ac009806f48400962ccd5800ea03de04004c09b785500000c804409d8a404f6add168003e08c40400d00228cc0146109ac0007c080183713aaa88020,
  0x6ba0cc0054080156b076dc4800208010510125488018080064d020098800a097cd2900000c813208138230000f080f209448cf00001c80120aa078001e0800ae502310480043880d4001201d0a0002a0800061080046902b6a500146bca34007808083cb00502c8022080013d03e31080421b3b9400188a506402360805a1301a8f080309e7830004c0435d8010a09632c00460801391044ec882ca0823a8f0002dc82c00557b4004208000c10188608088080041b5b6f50801228ca640008122a8c00160800d3d3292b08042089574000208000d31c44b880f00802a1d00cb48802801c098002c0e482000eec352d400320801499050f20801e2212fc001c080275500da34802a08029d50083e880420415a4014c08119ad000154803644e1300114080137b001fb88034080d48900060080a8080145919c5308014996c68004678864c00900d17e40044,
  0x7098c400520807303008b8080300806f0d01da6080120837ad1000054806e080325d0008608142080a1a500030c80480800251a3b51c806605f1c000860800a6109b174800c440aac0004080909500839480aec9cc180018028ea8001a08001f708002e3018f1d00180804df9000784802a080036d13285080d80800233080067f00ece1008e080094f00188482ba083b419000050813e0800f7f0053bc831c08006ad0047ac8008af3dec006a513f780014080743f001b708060080006b28021080967a0b7c00c408008210549fc800c0832abf00026480660800b8d44cfb8804a16bb6c0006453cc8000408003a9030270802a08002cf0125ac802a6822d8009e08085cd0040c4808408013bb2afa048088080041b03851480180800161010ddc80b40801cf3006d44833e080013d04a2c0802834b8d000020800425389254807e84ebd0000a08000ef0ddcac80488826e4002608bd8004d8080112d0f91508012080035500624c8024,
  0x834c370001bc803e08000530a7170807611af54001a079970007cae0eb8000c080051b0bb440815229427401b0080080f017444820a0f2d08031210df5c0124066e7c004e0c86a00020072920005a08002b3027de4800a0812ec9000168801e08027e300236480180800f31002a5480360809287000240801a08006df02cfbc805808008dd308c6480980e684c00ae080158310dcf0801043641000080802263003fe0808e1fbe6400125d1e600030080f44b000780801208001eb04df4c804208000e5080024b144a6900f0080f02f000498806008067c1000d9880302573b8011408006410f2bb0805608024430049848082080003d08000492b5c01000808006a1006dd080880e9fa005cc0800209021068802401ed0000060802795015bbc805a0803d7901b940802aab7e4c006608c379d000020800601f964001e08007c90084588004080223902c4908026d65cd4000c40979c0024,
  0x80094f04bd6880260228c400160802875001bc08210080179b068d608038080023304d4d080ba01e754040e08033a1068a20803008011c500c1c080d202cc2c004e253d8000160800e5951a734804402b10c001001a3ac0056a4ab00005e0810f1b0013bc801e080035901438880265c767400106e1b7c006604c1d000a20802a89021a2c802408049df00b8a4806808023dd0119bc80a8add2fc00dc1e1464004a08001e70273888024080158f012f70802260cbdc017a082ce6300013884580800db70026d8803a07a37c000c07979400720800a670065e8801e080021d016bcc800c0800fd1064f8c802a0e5ad0004408044a101d4e88058080bb1f0002288060080069d00e9288032080413f006274800625d57800ae080289f010d14801e08114dd0014b0803a08014b10fb67c80020a9b0cd000008801208009ad00485c806623e7480022dc2fcc00020801bd708ce60803a,
  0x801db300fae0804a08001bb05dc1c84148ce16c03ee084c52f0000488036029fc4004208008a500b148802408003fd2055f080300804ded000ed080140376a80028080184d0eb6f880bc2f4b8000180807f5b0002b0801e08003d700683c801c02a78c0062080010f01aba8800a06dca4003e080e02d000ad880660785440046032fd0003002ccd0004e080588d016224800c147d5c000801d7040016081c46f000a20807aa3bf8c006a0800be9044c28809608002a10afbcc808c18be4c026208005bf00f2d0844428cd88020a0812c2500075c80320846a590000b0801c15d48800800800b2d0067e880120800eed01fc6c805208436010004b080120801087008cac806804b494003009fe0c000c0261d4004e0802f290011a88016019efc0048038dfc0008639ab400461c8ab0003e0afe04001208002930557f0804e251cb4005e,
  0x8015cd00138c805a04afd0004261566c00140d5fdc004661df8800600800649079608804a080356f024ebc805a812830004e08012530265b4807e08031d50044788034080138103633080ae0f7a6400a4c306dc0006083783b000340803a1825d400420800493022de881d60827df900007c80ba08000fb068af885d601c13c004608e9a83000030802a6a1ea4003208003fd0e6f7880183d7f380082041f4c00aa0809995000670802e080281f00846c800205d49000461c356c003c025704000208072e3006cf880c4080019108a0c0802abb26cc002a021d080008080a69100b818801c826d10002a01be6400788017bc002084a36c0024368cec002808004c10062ac801e080009d126df880a2080c95f0055ec80060811821000768802c1d15b0000607766c00c4080d1e300026480c20895b800220803c650003b4802a,
  0xa254dc0064166f8c00060800e7101101080380849de300014080160803d9700054c8044032d5c00ca08009ad00b02880660b89a401640dfad4005a082f87b000370809a0804bb50090e480060801b05033270802a4c9a3400c8080044542fb0c80a60bebc0003e5ab0cc00a80801c3d0019e480d208079ff0085d084420959c4007408bee2b00005c803010150c002e083565d0003d8803c080881b000810804a080149f004a148016080260f004410801801fd40000c065298006208055fd00b08c80ca0802d890af5f0807808010855a23a0805c79c738004e0806ca100071c8064080013d07dd848026080b795005a0880460800251acba14801e080008908000c11abf51001801f5000174080137b0091f8806808016c302a638801608019810fec04827e0801a890269608286182f6402d842fe5400120800c777ba84080ae080161b283d1480100800d8b0ece1480120801d990025e08002a55294001c,
  0x82dcf500008c803008032cb0005e4801808138b30025248060080055d36ffbc800a02ec5000b00808957000fb080280dc20002540800a9f003458816021b98800560809bbd0024dc801008096cb002dcc8140080014b33b164800a080021d09d7b880620812ce5004214801208184f3000af0800c0da9180024023390000a25cfbc00d209ec8d5000018803c08003c7a8414080ce314a4c01f8081bfc0010082490700018c80060800c0b0c47e8801e2b4454000e08005150102d0815c16625802dc0802bfd07e1c0803a080175d02c91c803c0800119015e348006082d2ef000108800208116290003d4801e0802195033d88801c0eacf000020800c950141f4807005bee4001e08a6bb5000090802618748c001e6ce1980094501f00006804b17001c20bcabf100000482a60800e8f1a0c2080fa591ec4002008083d70042d48064057dbc006c0439a40012080279b0371e88032,
  0x36cf400160806f1f00c0188098080a8e500030880064c55540070080a80500404482d8198674047208001af01cd58802c0875c0001c08226df0000788002a44a04002408211c7000b8c8028080125300e7e4809c16cc74006220a7d0000c0803aeb015b38801e03bd8c002e2ecd40000208012bf012634801e035a800082b37924000808001150c3fdc804808527810000ac806a5a9348000e93683c007e082c5cf00007080600800dcd290690805a082ef0300087480a60daf70000c08001990200888050080993b00a6a8803a080006d0223bc809043e3fc008a08000f11273b083660802969001adc840e0865525000078801408000f10319c0804803e6f000061330ac00100800eef062e7480440d9394003a0f65b8001808001fd0ba0d8805008001eb0f2b2880940803dbb00051080d80813ed3002520809c170da8000e0803eff00108480e20801069008508801a,
  0x1b41e8014602bea40024081b601000f6480042abde4004e0800c9d262890802008042550049f0801e08428b700038c8010080f96d000294803008171950000cc807a275240004008000c508005d1015fc1003608024df00608480020800de5251c50802809ab000098996f5000760a779c01e0db9f0c058408c1e4300007480300210340004080552701149c80300802e0d0136d48006882288001a0c2c1b10000048090081032b0001dc80280603cc003653ad3800560b2acc00360804a870123a0800a080014b054bc480620800e592901588012080025919e6bc806a080da5f00021080920800c31002134803008010fd001a6c805e08207fd0012f080320805e0d000944803c0800ed50019ac814208004b1641f108026088d317000044804e0aab180004080002b0d86c0c03002646000246d9d58001a07a0cc00d208006172c644080d60801b31073d1c80cc788b2c0002080e22d0003688042,
  0x80092f069ee4802e080042d0118e08018d32c30003c0efe68014011c9f8006626ec54005ead67f003f20806011000f34811e9bde1000320800a6f0656cc803a298f680026080021d23959c80d00233dc003e080009d01b4908028080010f0106808084080add100019880060800cbb01887c801a06540800120809bb700476c801c0d041c0048080013d00fe64800c082ee35000054806821f8440034080116902001c80620654e800de148c64001808001eb00e1d482ca08011050c0668802eb29e84055409766400220800f0d0016b0803e08001b71aaf34800a080067f6874e0804a08636d100003480184f0814004c0807f3d0003cc802008039410560a4800a080648d0069f0803c034e180054205830003c080cfb3008a78800e080c3ad00086c8028080e28700356480060c7e60001a18388c00c60800161034be0801608001af8fc9c48068080019901a6fc805e,
  0x8001f38671e880040801549000c90801a08033c10004fc801008002a106fb34800814845c00e4036b3c04184516ec00aa027da0039a080042515d254805008010af00229c808e66fb10001208006470ce70c803c0805c7d02628c804e08047a501da7880060801d890b6ba480360652800002080078d01a2ac80340800277018d7480240800c250012cc802c0808a4f00f1b480ba080009714d4008036049d5c00340cb1fc00aa08e8b8003a02e29c006e0801a1702612880820873a21000024806e0b172800c003db98003a257e140020aceab40096080332f002d8885f40805eb7001ca0800401b31800480800257332e98809e659224000c8db27c004c0889c2f00003c80720845f4d000318802c08003d700a3a0800a080510b03066c80540fbdfc009e0800259029c48800a08039fb00729c802c3556fc002202bba800683c0ef800c4080159b0044a081b2,
  0x803ff1041a5880e20807ca30001ec8060260394003028c6ec00ec0807a5f000d048036080010d08001b1091e2100104f82400018080436900fb10800608012b901c07480020814863002a80803606481c002825959c0012080038f57a0e08044271bb8005e0936c9f00000c806224548800485918d80030416db8000a0806bbd00d554800808000e5080074f01a7ad009608000c5012bd8800c080366d0077c080340800b3f0018488134080026932e610803a0802c770453e4800e08271090001608036042fc4000c1c9fe40036165550009669e40400a816b76c0078080026508002a1006a6d019c080139f3480e480540f716401a008009ad00d7a4830009b29b700001c81380819bfb000cf4801e08013670394e8805808023270014e880240800fef03a2c0800ccc77e8000c0800727385710803c0ee7e8005a34107c001e08011271ac388805a04c62c002a1588200056080968f000514804e,
  0x36c50016808009fd0c55608100678360038c0801bd90035d8805243fddc00541e5ea400c60800c070191d082406617d0002c077c98001230a1240012028450004008010a502ee908008080139d276c8080040800e1d3b0928806e0802b55008e4c80d22c21c8001808001f7854f38801e080c1c300679c8036585220001008000b308001670ea001000215e3d400227d932800a8349bd8005c7d7ef00018081c09100148080c0080009d053c0080280801a23000ff080680809d970009e0821c06e6c8024c08f8f7b00001080100800e4b02dab080ae0800fbb002dcc803008021e900137480f0080eb010070bc800c3d25c40044080387d000b54801817b52c00121e2ae0000a08000df08003f505991d00300293c4000c0804a4501d0ac8026080cae50003e880220803ed7000684801a01d510047e080134339a83c8002080153d33ccb0834e0422e4001637ce180020,
  0x940050000855bee0000c0823ab30007d880780b18a8056e03300c001a080052700318884148040e0004008067190007e08020057da000365c9bdc001008000f1113424807a080116300436080a812359000280800257ad03408032082e6e500017c80160805f5700c8d0801a01f06c000408034630188f48032031e500016673df40006bd3be800480802fab013d8880024bcd34007615ebf800140807577002bf0802808005db058aa0801408173830007e8806c0800d1300122080160808f53011fac800c10fd6401140804423007e5480480803c4300042c83a454b66c005eccb760009647c52c018c080044305cd9c80083f9194002e080690d00045080380639400024080746b000398801c0801f0f0255c0800c0801b250090d88026080444b0005448006dca63000302e43b000241f0448005a043064000c0f80fc0036,
  0x8003e566064880a20800a630406a484c4080cd8100218c80d00802a83000b7c80680801b550008ec80240805e7300238c804608001b1080058f00bb09003605397c008a09842d1000018803e080654d00113c80540d1134001e0427a80018054428000c0802ba300ee9080a0028a10005a08018eb10ca64801eac9620000834e8f000ac080031d655cf88006c1d8ec006e0802acd000af080d008018b314ac9082180801b050ef140801e0802e790004e4804007f61400240800de70055ec86de0bc5800030080006d08000fb02562100186747f000320841a790000bc809a03a3c8000e080019102a8cc80660800ac1148a5080040ba678000c080135d001d108032dd0a04000408002b31a7abc80140ac99400300800047086d64805a080074524b048803a080161900855c8008080002f080013d0c670d0054b802d40048080016706aa74803a0800edb009d68801a2eda34001829281c00060301e8004c,
  0x100003b0769a0800c66c7480010080048b00d90881380807c690004c8805c082160500008081900801a87089d60824007ba20004a1fddd401f80800d791f1cbc80842eb6ac004e0826f8700012880100800fe9001fc8801e0800971016fd4801e157fe00008080059901501080782a2320000648d7d400041830b40060080722f0007ec80063114c00060080266902328080360801f4b000ccc802c1000097035e54808208d678005a0846e0d0000e4804a1e1c3000127f8dac00281561d400de01cec00060053580010a768254005e22dd90013a08003d1acae94829a0800c891faf98808e0800d3f35e6d480a208012bf046f68808c081381d003370802e08006d3ab09cc80200800ef9004c048004758784000e07db1000368aa16c00663f2498005e0801aa700192c803c73dc94002a178770003208033a100d28c803408096d100789c813e,
  0x87ff94004208043ed00c9d0805215543c002a05425800aa08000f104651c804ea803b80004081125500012080d8080055d0fd4d0805a20466c00023b5958021c061dc00030080013d0361a0804e078b0c00220802eb70a710080a833b2b00036c78084004e08012730015d881a645d99400b408001610317d480ae4c33d800100d0968004e0800fb30058bc804e08009a302ea40803c08000fb56a97881d6080010701fe6482b06cdb8400320800d2100225880c40800329025d10805a192d2c00360801a3f019dd0803623b6ec000808000c5226ba480a283101000c005cab0010c09c0d8000808034af001c48806440d58000320352b40094b10ce4009c02780400380801b4703da2c808aa23518002a08002cf132c34800a080ea110040b080120800029208ac4800c080985100990c804a05d50000b80800dc95d7a708158,
  0xacdcc4000c08029d7006054800e0801f9d0b88c8807e04dfe40016043bf0003208000fb1cda8c80060800595066dc0800413ffc800320920bc00ee0801c33002f5881f401a59000ee03398401bc046d94002a08002a502b698854008019ed008a18807a0ed40400460803e87034f088014063740000c0df118001e15dc34002a3f07d80054080015d08fcb08034080015b09e1d880180ceda8004a075374000c08008ef0d5f34802a0a4258008208000c108003550168cd00020801b2500b510801004ba5001260236dc004e080848b000498802008389ef0000f88042080119b001324801e0802d4d00a078800a089bcf90000b480080801a5100265481c80276c4031c72e73c0002080059f01aeb88052080fed7001794809c08018c70043448228080048b01952480b60801fbb000bc0803c6c5b1800121243ac00a809298c00580c1a040068,
  0x811c1700013081c008001b73f5bb0805c080011952892880300813613000208801208064210118348004080446f00720c830c080332b0112bc8120080011530ac8c82780977bc006008109c9000f34804208004c703f860803a123f9c000608001a500cba0802408000a305e8d880ae0852fc001a0800655231908802e0c8334001208007cd0477a8800e0800043080020b20c26d00e80802f830014948080080129717b8dc802a1c5f38004e642f74001008002a11d256c807e08000bf080014b0b67f100c86f028000ea064a0c0060083e28100013481d408085ff00cf4c802e080017506c948802408016db000c608018064d10007e080887b00f86480e408624c70001d4822402eb44009408029c304c4f480d40733fc012a080004f08003050f5f4100b60800aa900c0448028080267b0ac74c803003b904000208068d701e0a080c621034c00181aec64008803432c00fc0803af3003354802608036310607d08028300240005a,
  0x2748840032080254f0165e08018254e70003a790824004e0800af102cfa080f27b235c011a41a5f802089f6cd800486a0938006e0a1b0c003608849b500002080ca0800eed031434802c5449fc000a0c1fe00038081768900073080040800f31014d188006329fc4001e23f0a0003603f0cc0054081451b002b7481e2080002b08006df0b1009007608012bf001fbc8054080443b018d8c801e0800305004ed8804e5c54f400122921280048080002908000b3095da9000829e288008203225c0066080136d0016f8803c5561d000f808789e30000e082862e974c02660801597006cb880720800257010ec480340800dc92a3aec804a0807e6b001eb8809629369c000c0800335064654800a47a09000200800049079eb080345ff928004e080025938a6248012080428302dd9880c227d72c010c129da40014b9905c00420d1c600018,
  0x8000c724408c80845decdc0146083cb510000e080040801241002bc8801a0bcb0400a66bbd88007e20097c00a433a79c00305ab5dc016e0810b8b0021288028080035f05d588805032a6f8006a080042d1b25d480d20800209016830804208048b90140dc80aa025828003a1ca2ec000e04bc980084040f00016e0802ccb00143c80b4825bcc02ca0800239006688811208278b300051c800608004ff080074b0058f900061bc54c000ea603900028080005308001850fd681002408015cd006108803e08a89f100009480880814791000c8480b01e9764004e0afbd000820269f402460cb76000860804a8103e7d4800408016e10009cc80aa0801eef11af68802e086d52f000114801a0801ac90045c880760c5dcc006208046130338d880220864b40104080bdeb000194837e024470007203211c00160811261001ce080360800a31108804802cd6f904004c,
  0x3a46c0136080002f0ea51085667dd004001c08000bf0289ec801402284400760800083a441f8801e0800a810030548038080051b416e8480d674ed40004803ea30003e0894397000044803008c56bd000014800a08013f91ed5c0800808538df0000d0802222a724007e0d4550001a080077907ca5c803c08002598d0ac48090099c740196080102b0d9a288008022ef800bed5fe4c00da080220f00b0188162692b7c001e083f07100041880a808015050014d880340c6f00001a0803ae506557c802802b0d4000c080a9130002ac802613431800040800b233d7c10809002ddb000ce08bf47f00007481bc08103910058c480c0196f7c003a581328009c029f100026081cf3d0003bc80be0811905002f28802a1f2f6c001e080025700712880440802d71001ed080460bafb4001e08004d50fd7e880a8a98558005c088c7c500010081000800529006f008246,
  0x8006cd0039e4806e0803611004948802a0838915000214800c2cda5401500800cb301967c80ac878f040140059534000c0800b9300175480940800b1174109c8012150ae0003c08011a70031388012080f95f00141c8014075cbc016c08021b300081c805c0874303000074800a08076f100a36880128584bc00ec080a33100018484141a6054029a5b28200010080b66f00024080080802531004f30803008002c5042c70800458ae9800b001dc68002808005d500a938803c0457e00008487bb00022081452b000c848024326634000c08a2c4900003c80fc084f62100015c813808001f30139bc80503acdcc018a08001b7080026901f6b100180803551001920800608012d103765c800214947000220800833988ecc800e081187f0003b0800444e9f8003c0800ddb0097b080243eebd8002c08098fb0012d08028b175c00038080094f002d7080700800047080033d045ab10036080a28900036c8074,
  0x4efcc005690e23000de080127111c2f4824608101ed001fd881f008360e3000318815e083575300025c8006496d20002e08004810800737003cb50014080629500574480ea080ae8f0004e8801c0803145027f90818c08001af040ab8800608000df046734809c13effc00140800eef6c497c800a0812b990022388032023cbc001e08034e1000b18800408210670005d08060080002b0b8fb080c20802f7d0065b4809c02b4e4009a080010f067320808c08002dd005d6881ae164dfc004208010c10028c8800e0800d3f0034fc816608001df00a800809c01ef18001a080554f0014748010080183b00cabc800808087a9003c74803c771b3c005e080277700147080260800e8f4f52a4805a0800af103b6f080640849847000348802c081ffe100061080120812f9700066480ee01d5b004b808000b5080021d179021003408001f707d3e8807a0802581012934800a08116ab003150802a22b534004e08005b30663c080bc08006470053488064080004908002590b1301001e,
  0x810895002edc80281142f4003c0800ae714da44808c0828f8100028480280801d09002ed480240807b2b0001d4800c0800a9700369c802602ad900082033eac02a81998ec00820801a2300e2f8818201af740042080030505ec90800a080025f0070448018083599b00006c801e080045515b9108026080e2c9000344802a028930002e080ef9500120c805a08000970639c08090807660001e02febc00360500e8011a08003ad2209d480aac15890006608009ef01b02c80160896b8009c0805fe7004ec080bc0e2468017e08083e90003fc80862c1ec0006c029078028202bb6401360808423004cc8803c08006ad0166808078080009d035550800803aa800012086fec001e310ba000900802db3007100802e93b4e400301bc5640078460af400743c554c012a04f9c8006c080026503a5c08012080015b0f95ac80206db94c0070,
  0x803b7b022c7080340800ac1001d88802c080e357000130804e080625f002dc4800a845460006c0ad86800080800fbb002888803c08017b9008a40800aa9479c005c033004000a0f05a0039c080adf300670880d8123f18017401a010009c87376800b608a5e5d0000dc809a28c1280008d6899800780806b050034d8806a09f39c0002080017f03aca080185bc970006c574a7800c008083210123588024506bd00012bf4e84004c0bb254005005f87c00540800f0b1b0cbc80786d5fd40022080a373000cd8800c08007c300a2c08056094d5b7000014809a08007d3006960802c01db88034246b47c002805fbec0006080550d001128800c03417000144738a8005a0829e210004c4827008cffc00540800b7b0017e4802e08025e10527d08018cf7f20002408006d9032d1880120820d250013d480b4080051b00498c8050,
  0x8024b500226480160801b4700d72880180b5698001e08047290009b480240357b4000812abbc001878cbb400060800ec30057e8800c7457c00016055aac004801d19c005408104e700251480d80254c4003c082518100006c806c080e92d006c6c808c0b722400066690f8002e087cbdf00008480620800cbb3825f8808a0802267004574825005c0ac007e08003fb015f7880020802ec3001b1c803463186c01329f18d8007e0802b3100843c8530078824002a080032b0987c880e408006d90749208012990d54000408001679f378c8014087704100002c801808008bf008644807008016d900300c800201f058000a0800dcd01221c800208023a7001be0801e084b3a900016c804c0800f17010d4c80088bcfc4005e0801529004500805a3ad91c025a044888002e2839bc004a0866faf00021880180c1ce8003cb1b8000024026d980054,
  0x801c4f14d6488090080064d14b6c8800c080013900cb70806e08050b702860480123716b0002a0a436c0036341150003666d33c003608db98002e06e1b40038080d32b00691c801c0800ab50a9fd4826c0803d2d000a3481840800053343cbc80366c340800380857ee70001b882f2461dcc0024af9e840086035cc0001270d28400600917d4005209de18004a279acc00c40cfe04000e0801021082b80801c6fdbd80044426940000a0823fdb000384818e79ff70000408005db05e6f880060802c09036ce4803c087fe3500002480560d16d8007608021c700093c800608027550053a080a40800b11003da8805204698c0090082b439000054810a7cf7c002b206c424003a08038990004f8803c080006508000a7cf1cb100f20800083080008904b4550010080029594b90c80d4ba98bc0390239f3c002e172b180048097b95d000018801a,
  0x80014bdab3f8801854682800683b3168000a121554007408001397f750480421000011a65568808a08001f700a5c4803c395a2c008e0801e4f000ff080502895b00058078a2000022120140054080505302f77c80643b28e400620776a8001c14f910000c08020c515e6e880de080040f004a1c806c1004c4067ab34070002808007b585aac08012510d44003c1f736400c8030644000a18f780001402795800c00809bcf00a028807208146990000c4801c08000e308001c103b9dd005a080023308003970075d90012180000d8b752c802a0801051541fb0800608006f70055bc803808001cd02089c802e0809caf000258809e11ad1c00040801c73012edc802608001a5013f888078d53c9800a208b6c9f00002c80d0031614020001c8d40078080040951b50c8166b591b8015e0801f510007e480faa7e06800480800eb9013ea8812c07890000fc,
  0x800d87179670800e46e02c005ebee0a80014a28750001008038d7002b50801408001bb08003a1039029000a14649c0078080146b01c17c82720802b310029e08118ad7ff00018486300004408002810a0cb883940803feb04ca10808c0be4f80006080610f00bb3c8090343f7c001608001c103246080b608082c70008bc806601e338004610000d302ebcc801e080425b003420801209549c001408045d90003ec8046cb52d8012020aeb80138080748d000fd88024080017b0099308056080055744c11c8108080405d00103c8070ac26b400080bd4171000004802e08142a900040880264c169c00845e64cc018408000830a3e0c801a0801d750108c8802806085800020829965000d0c819055602c012c096564031807aafc00f208002e31a7b18801c080018d9b35e0800204d5b4006abaf5b8000c05b7d000080c0760004e080035505dc7c8016,
  0x684024001a080017501150080480ec9f0001808146b70005c0804e0b26fc006a0800029084e1080ae080179b27318c800241cd70002208007c300237c8006443b2000ba092bbc0020086067f0000ec800c0807e910085f4801808005510c374c80a208009eb062020837e55550c043e63b7f800540893e5d000040801c0800c2f02c3e88048193f68003052531800600751f80056042394004c08000950688bc80300813c0d001e9c80240b3d2400380f81ec004008505b700015c800e08088f3000f2080ac080107b001e78801808b2f0f000048800807a8a800120800a9357fbd48034160cbc008c08011ab008b3c81fc4c4dfc0224083618d00007c802208001bb2632e0811ac2c634006e081814300013080400844d9b00009080985dc0a0007c080015d0800161026ce9010a08042b500fd0c80be511788002008093d7010958807668408400c088f854004e,
  0x85873f000168800c0974d0003255f60c0024080037103053c80520800b23592fe080980806a75000650802a0802d710006ec80a608002414d2290801e0801f4902196c8002c0fb5000640804a8f0003d880660800a850b2f4480da19f1c801860803aa90032fc856e6076e0015e080064104c3f4801c080010d0800595012da500140f7454001c11064c00380800281009bcc80600800db70028b480040c26f40018080308502fafc801e080692f0071b880660800d8505c81480180800a39005b74800e035350002a08028d5072fec8040081abeb000774802693f4f0000c868838001c0801b050070e0804804a4f0001e04ac94000e5a500800709dca8800140801609002170825c03eef8005406a17002580bd8a00090080003d08002570621c103a804c050002c0800133085f1880841f34f0003c08047830151d8801c1088a0003c0865bf90000a8801a080138102818c8040,
  0x7e7f4002e6b7ae000360802d61005ae484b0a5cd74035c080142f0024ec800a3c964800ba08000713a1b74806e135d1800100809c35000ca880660801ba7000aec80087012b4008408008f901aeac807001bd2c001a080089b1daa6080be080431f003b4c80020801f0f0a6160800608197e10025ac802e031518000808156010004188030041a28001863d01800244ae570006c7b140800f40e1930001e080b7f5000e0480300800a7f0c0c9c80500316b400a20da0300114d8fea805c8083f28900004881220800b030511ac802a104b40004008000a30c93c0801247afb4006c08000530fa44c802a080e329004e9080661f80fc0014b728240028080067f05220c800608337df0001e0800e0801df5004a6c801c17a654006c0569dc00e6080affd0005c8805203a464004e0800f6b0c7a8880020471a400dc081485b0011048012,
  0x1f67e00006080796900085c800a03ffc0003608025130066cc800614e4e8001eb226cc0018081f65b0003e4804a024a4800e801fc9800aa08105490001cc80120bff80000a080207d00f81c800c08005f308b59c8002087010009c080b993005318800c080003b18ec0081ba099bac00f245d1d80018100009d06a5c8840c93a1a0003c080005359a46880964608b4001e0800be1116880802c0800dab0032188066094c7af000014803a0802f0901a62880ae08009f70a0044818828315c00060803095010130801609b93400380562f400160800b6501cae880445967a0000c0ef588001608670c300006c80200215a400220878e2300019880c808315c700092880721aea5c00640806b9300063c806e0801fe70355408058080319f02ad5080c209818df00001c80286de45c0024091076100003c8032080085902e9f0801810a660000608027e3007454806c,
  0x8031f700169c80644c16040042028f800008243d90008e080258107a25c80245e34040078080f835004d1c803c4874ac000e0800e1d012aa88042081dd3700071c80d60803b9f0693d88080080015d314fc880060800dc71376b480a2d0a368000c037a90004c08001d3080021d0147d9006602187c00e46fa4f40372081fa5d0001e080d23729cc028a08008410a3778804e08ba00500002c800a0842bd70000a8803808002411739d8802e080031d1919dc804e0806b8700027080721f2f9c00020801ff3046018804e01ada4003a0808ef70002588014042d100028080b7950018608002145a9c006a31d568004a0803469083ddc800c08031390009bc8004270d8c00420800427010290801a5e615400460572100086ccb4d400b23460e001c208005db00cce4863808877d900001c80100e0e5c000836aa8c004601d6700104080095fa7abf88024,
  0x47f8e00488023d50008408261e3000068805e080007f080015101d245002a08c11800202db188005208000b313890c806c3dfa9400060dd5b0000608685a500017481040807baf000c7c803608089fb001f70800c01bf580012082d9890000a4804008054e90135e480120d5cf000c808002dd0139c0804608000e9025e54804aa0e0a0003c080e4cd0018b8815a08017cb009ccc828a082ba830000a0808e068ea403ea080139301bc9080060800f4706b9f4800e080062f0c52b8804009f5ac100001880380d5998001c0a8ae0001a08005290031f4804c080755f0009e4800808012b903c284803a080d715007530803008000670280b0801406bfc800160d8c0c00140de814000a0b23e0003e08037a30629a480c60800b9b009c68804808035a1002ea8831208000bfb4def48420080559702ca7c802e08008ef033798803c863c10000201a3b4000608013af02b7808040030300001a,
  0x800617003590803a7726a40038dc9f7c002a3dfdd8001808623c3000098800a7c452c0086080454103f6288138080025f0f6f688048a6dea800e402d280002808000bf02a3f0801e080128f193df4800e0800cc7002708800a080155f00204c80860800d1f6b754880540801bd1013bd0800a0401f404b8080232f0006a4824c04fe6400164ae458005a05634c003008002e70117b4800c1080240090080ae8b00044480180802eeb005bd4805408074150003e48020082a3b50000c481540803dab0003b480681e3a240070025b8400721381f800060323ac000208037ab031d18803408005d1073b3080540812e23000768802c0fa5b0000692a49c004676d118000e0dcd8c001c1a5af4002c0800de7015c6480760804e850022808098080025101ce5082563dee1c0104087b42700003480660808153000250801e083a73f00027480120a0e3030000108028,
  0x1a03640032080cbd50001d88028080b729000198807408088cf00268080ba098a14500001480641bd35c006608df7170000188084021270009008015bb058470800e0811e5d001eec804c0800e5d00450c806009309c00aa080130732abf880be08001e700c99c80ec080db17004f24800c0815b0b000184802808035e702bd348092089262d00006880c0044a98047e0800fef1041cc8026080051b00ae20803c0485c8001008001cd04e3a8804408133f70002c08048083e47900025080180803c65038b0080400800577379080801212350400120800e950046088018080014b010b188020c533180132080082704a4ac8264080148d1b841c801c084e84b00003c800c26b2b4003c0871fd100005480420629100066080d91b000ec4801402e8ec0054080169700227c804608000e90b82d8801408000b31e31008024058138001c08003cb0800493009a81033008016130053a081143bb488013409ee3e300001080520804be5032c94800e,
  0x8018d7152f0480aa080332b009a70803c44d3b8030041e0d8001c0805f09003900805c200e18005a0802fb30034948192081849f0003b08016088184b00009c8482084b64d000040800c08001f70800359019bb9000a097e3c0032080009d080010d092b31002808003a9089b2080121e8c7c0018080042d2fcb5c801208005e72958d8802a0805f3b0067bc804202499000061f2fcc00142c57d4002e08000830a758080ea3f19bc000e0800ed1002e30803c080111500122881141c39d00010080bb0008a056ab4008c6367fc00a2075ee0001c9496680078199848003c02c640001a08004071a41dc800a080205f001a58801e0962671000024807406b47c006408012b9000bf4803e2fb8d0006a2f040c000c0802335000a8c80360800af300703880ae2658b40018080064d2134ec803c026b4404a6a6f43800522a83640014397bbc0040,
  0x80006508001b708154100120a2ef4001411f06c000a06a0e000440f9b0800de08002b3080055d008f8500580810f690006b483ae080ef710000f0838c080eb81003dd8800c2521a00048089ef0008ed16a84005a0801b471f5480800808001d3021170803408001a5094f088078080624b00040880062acccc005402e1c4005608000354dcc68800c5d97a0000c08b34d7000038804608de24b0000548014080663b01343c819e2ef028001e05ddac000a0800305006738801e0503f4000c080112706f9b480120802b9905e230809808002e702e360824c13b9680394b646600024080040f6ae8e8807208004270bd6cc809c080e1bf0008ac815c0854bb100009c802c5414d4003a08001a30a2648800e0dd3d4009a08007f700721880360a5420900000c801e0845305000300801a08dc64000c08d1940072080a4d10010108006042c5c00580801d6300303c80927e56500076,
  0x802e5706a608800c0800d85089010806e08c3035000034801608014750936a884aa080f9cd00024c80ae0807e9100b1188020080363b00adf8800a036c24004a2fde300118906180001412e5e8005229d114000c0884b0900008481f20801541000e8880660809509008a3c801eaf84b00032212d7c002a04dcf800060811a3d00148c8054032fa4003610a54800100824163000fd88060033978005c0800cf10011c08046080357d00450c812208000e30263308006710be4003608021c700107880fc7dda0002580811c0300281081da080045d015bb481800397ac0028080041904a7e4802a0931380030083688019210f1dc0114080b3c5000a14804408eba3b00001c808e08010a30a0c08801e04fbb400180800d0f0012b4800e0809c4d0062e0802e0ac254001a0802ec1001090805e08d80d7000024800808599c900005c80300246940030081a6390000bc8022,
  0x805c470006a48094080059500cf0c802038b77400a00810363000bf4802c344044013608001df0136688404080019103ef00804e0802beb000dac803a0800bfb012d50804203027c0044080d01f0050448016080247d0059b8802408000a708001510ab631001202a99c000e0735b000a808006cd016120803a0e789400d408004c10f5f1480de09cd479000008816053d708001a496fc4001e08198950000c880180898d5b0000e880d00805dd3002d4880120800025171ccc808656fa980004080055700dd708018080065522ec6080480800493011790804a08052a5000a248016080035f013fb081ac08135b3000e688348080402b005be880a208004ff04f54c80700801565089c0480e452649401d6086212b000050802260dbcc003204bbd8001213652c000a060c90003208089950005e480242103bc006408004eb07d8a4801808054c5021aa4801ab7792800903e862800ca0899d070000cc807e,
  0xa0de44009e08074dd017c68803408007f700d110801408013912f88e88082080038f15d614800e107938004e08045310067248052937d28001e08000e5080023b011c7d0026080356f03b8c08016062ff400262fc4c8001e0802329027aac801c532bcc003c080c7e1001cd4801403febc003c032adc005e080127315ff0081d0080246b1096608310080009717cf4083083d0e700090081500b0004308030080007f080024b031511008e60e7240024d4c9dc000c08fd4f500003c8020077dac012a152520003008016d90009c0801808005170041708006080161300f5f4800e65d0e8002e080013d02cc64800e080158300e450802a2a3d7c006c03100c00106b8764004203c420001e01adb400ba08231010002d0800e1e0cc40036080194903f968802808009e30075d88036976d1c0008097aa4007802d3ac0016085d00100018081ca097eb8b000014803c,
  0x8013ff017f6c800a06e340006e0813fdb00083c802208003770092a080c6ac8474003caab28400de39696000c608395ff00029480260b57f80004081cab30003008314080fd190005c8801c2056e00024080038f3e87e8808c08016cf0e834080180dbaf0004203700400041d95140612080094d021ea0804e08338f30007448062053f00000c0800377628ce8800a064014001408002510bcf8480180e220400d808092c30001cc800a0e5f38004408001f3080035900af710004066318003008071c300070880480804f6302713882180800503003c088046c43a94000c080a04f007e54800ecab4180060a7244800120c1e181000004801808006f14829e4801008021c7037a34800c0878ac003c10000a311a684824c0acfd8900000c82b808002cf0b5d1c803c080008b1dc154801a04a830009608256bd00044c809a060cf0004a43fafc000c08002e7080030102ea550028,
  0x80021d0323b0800425fc6800360806791000aa48002080370703bba8804c08095bd0005a0801803c7b001400938f3d000010810c08000c108002cf01576901681d0d18013208010af00246c81141787dc02180800b93736e64810c516cb400c008018ad00099c803001bd74008c0a45fc00244b6334007608003ad03796880322bfbf4000608006bbb6621880183e4db8002a08005e700bd1c80300801f85006bec804e082195f0005788144080289709c91080942b120800ba080042d003e0480de083991100007880360803091015e7c800e08006fd032510802e032394002c02036c005208074fb013e4881e20bf05b3000004817a0334a003dc08000e904a1d8804a0808fb7000d24808e4194780060633cd800980a07c8008a1fcf84001208003fd007010803408107cb0037c8800e08005ab1d4b14807e08000ef202790800408047e1005a18805408091f30019208072083c62b00009c8074,
  0x25e34800e40d4850000c080013d024a08802a08003d7015f6c811c04352c0088abe3dc001208284e10007c8800c080587300d920800e1560c4006402820c046a08051a700c668825c325a7000f8826180002a0800e5900911c80780801e250046948012028168000455f170003814bae0005208c2a4001a03cc380070038dd800200800e09005d68801c08001151da8d0800208084ef00169c8012080061706f9c88076080128f000f54801e0cd920001a073d3c004c0801d390547a4800208005032f2cd080e8080265907ab8080300800e3b28db20800c0801669254988804e080588d00060c81e20b1e9110000088420032528003cb7a3900372d447f400420803fe9004e08802a03154c000a080013901ad60800e6088b4004013eabc0006080062f1d84e880060803599041d0c80080834fc900005c806a080e2750018488018080022d02adf88074,
  0x8003290800905004f41002e0acfa40090075f9c000808011ab0142e48028080010102ad14802009576402040805029005e7c82e00801ee3002a9c8030080507100f80480d807017c00321dee6800640343e0002404ca8800184119d8000e156a4c00300467bc0016126300009c07fb1801ceb6745c003e4957d000ee8618ac002c0495a400d808053ab01f7848234ba88b4043e08002e7080055d007149002a0445040024044dc4004c0800f4f005784804e0bc1a8000c086d00004a0800ab5126f5c80040227ac002617cd9800341becd0000c08165ef0007388042080120d004fec80120800fb50f6030801802ebc00002080092b001afc803c41269c00a608007550037c8806201e38c004c080035b7b9b948024807ce40044484fb400280a037400184ec90c002408037f10082448036,
  0x303830000a08000bf020574804808008cb0153cc8062206a68000c0803dcf0004d0800608003a10066bc800c139b64000c0829ff500010c807c08078fb002eec8006080677900039080245b600800b62680c40006155d5000360801d0900b04480340800b6f1767e4801e0800ce50027c0803803c19000640ccd0800cc039e10000808006bb00752081f29307c401260800ec3024e3080fa042a5c0120278d6c00242f03f4003c169d7c0042080385700fdf8839e0800f47003a3480120acd9800900800bc300164880300800f591bdac880280e8c380050080059332cfa880049b02200114080006d0ed828802a0834e4001405b22c001e080065303298080460800e6b012474801437b8fc00340320ac02de67cad8001608003e51e909c80840800fd100b3f48044080018500add4804808008690721ac801e080065bae9ee08034084344100004880bc,
  0x2ebd0007243af14001e29377000640807d3900a1e88014020680001808406bb0000b0809a0e5194003203c478007e080004f0d63b4807e0800ae5101cc080f408004ff025818820c08194000a01c3380000831a0b00036080c4550002a48006044db8003604384c00044012d4005c08003a901627480b40800d013c143c801e38c4580016080098f59eadc800c080181d01a58c80321f5c8003f60aaa44004608019cf009fa880780803cc700c498803e08006d32a16c4803a3be5d80032080058fd1fb4c80dc08160c90003b4800e08dbf0003a2fe2840032023528000a4e53040008085bfd900023c800a6fe3a0000626478c00080649340016080050b00685880308dd72803960800d1f0277a480a87d8cd40006085d595000030803608025ab005a5482363080f802383f60480048080051b177a688044,
  0x33060002a08001390696e4806c01adfc00da0803023003700800a2dcd8c00720807669000fd8809e08002dd067654802a080151f000b4881180800f530010c880b00800ce5016148818a08034550005c480500806553001dbc807608001071d6f88815203111402820806b950004a0804623d5040006080037104fde8800e08233290003f4803008001a5129e54819254bdf8008a080f88100035c800a08006ad0056408012080050b02052c802a08014e32fd708803009674cd000018802c0800b7b00403081209d2fb0008208005c92c121c80080800de704cbec81609cd344009e08002935aa840805230afd4019226bae800fc080009780490081d601fcf4005e0806c83000888802c322fc0007008002b3080069d0083a10018080006d08000710d5c3101d008000f15251f08006147734003c085083300034480403a78ec005a0802c9f004b48816408c6500070086970000e0800e09172b64800a01c8000038,
  0x2a8dd802240ed9a0038e36b57400200800e8f00733480040800ce501440c803e231e00003c080083f002eb8807808001d3155f18800a080017f8ab13c80620800a9700acc08016080070900989480020f3410002a080388f001f24802808155030021cc806c5168040030362f04009001e1440042080bdef008f70800801ac00002e05d93c005a462c90006008001a300c5d0806808005ab002c2080c40800133029ec8828a0c2d1c00b402b3cc0172b5fd8800ea0c960c0038080096b6adfec80480805b1f0192c48088080052f827c1c8038080022d08006df009195009c05dee40106080aa95007fe0802408084610005888074296c30001221295c00340805ad300033c808c080de7d000494813e04e91000280800301005040801a0b2d7403de080599f014770800408013f907f1588032065764001608000ad025068800608000df1f4d0c800805c2dc005e,
  0x811938000c19b3000044080021d00f1b8803a0838a7100018c8036084968b0001f8800c0748800006080193300524480628fced0005a0805fcf00066480f6080051b172f308040082e7c3000b10805408010a5001db881320801537005f4c804a080040921f830801e1d843c000c153d240046029430000e02179c000c06b51c0012080349103de0880241867700100080033b00cb708066d41bf400a2082c5e100036081160800dfd0608a4849c0800ceb00e94c820408068ed0049748024080e81b0002c480144422d4000419e38402160b00d0006e08001191c6474802a08016bd0011e0807802c950001208082f10004b4800c0813a59000e84804c0816235000fb4808608040eb0291708006080100f1980d48022080e1010030008056098633700001480040808aa30078fc8038027ac400160801dc500081080429759cc00241d5674004a08100b500083081aa080144d010ec481ea,
  0x8000b319dcdc80ea08012d100172883740800e7d002a4082b808016e5095c3080f022241000360816b830007fc801e37a9f8002a080671f017674803a0815911002100800208006f10a1cfc805a16dbb800220800053080009504890d00065d5b380066055be40006047160003c08a867d00001880027365f4008208007db009f6080b60a7bb40088081b3530004d480a23773a00012080279b00c2dc80180a2883b00000c804e01ec3000440811fa5001b28826e321cfc01bc0fc0fc01f80801bd70188c4800e080cfef000268806c0801241384550801e3a5f3400de0374f8003c080ddcb0001c08006080463d00707c803404effc002608001f3020e0080f60801bef022ef481e608ab35f0000c88018084a7d900036880580803e11001548800809355b700002880168f5ddc00260834c6d000460801c536c5800180801079008088803001ff68003608008e900b4cc839e0800083080009508723103ac,
  0xa15dc00100802c410862448006080385f00100880123c063c0030618384004802da2c0042b4f750000c27aa8800b4080008908002830456f10054042468000e18065c0006080062b0030a082160813ec00a2080259300113080160802fb30046a480da085c647000230803c080075100e4e8801c0807d3b00f060801e0d1904008408019a9035124801e08003df012de0800c0901f80006080df37001b0c80426dcfc800140806485000b30802e080161b03ca8c80c00813b0b0022a480204c44940150096154f00001480220e145000b008001bb1643b0808e0800c9d001764800815bc24001608010690d8af8809c08007cf04d0a0802a08447070000b4802c04b2d40172080059301cb9080b008003b3b50f9080b201f3bc005a133c980018050bc8005008000b301e038801e16b83c005a07e728000601d2c40066080152500a280801601eabc006c,
  0x806e0300db04802e126f900036080071322d424805a089f97d00003080200eb79000542daf48001604ef84003e080245f0027e0801063258000029f1ce400303c1c2400c008852c002a08001b7189128802e0802a83001b9c804209f03f90000188024082c7a30001e0802603d6dc005a01eb60000645b5e400240814059000adc80c60800a390040c080c0654dc0021c0d770802acd35d3001b6080e869003eb481d401fa5400220805c2f0196c880143dcc9000100805c330098d08014080025900f2f880cc020870001008001c108001e700b1310066080023b2da5fc803264c280004c080008b08007eb01af59001e080a3e700696c80060d4be00006080ae9b001734802a0b94c0003208000e508000ef079955001c02e6bc006650a46800488b081800080800e8f0016d88064033c30003e0816fff00019c83f6082d91d0001788216023c5c00b4,
  0x230ca8001608113810000e4804208242e9000dc880480808759000438800e0800c114aca5c8010283b24004e026d00005a091a4c069c08001df00b34c80661169b8003e01cc4c0030082e7c00969959c0000a0801da700ceac8056b274800010084d90f0002a0808a0d2d2c0032433178005a0831cc30002fc81480813d8d000654800c1a71bc0038b8bac40090aefb4400240808d0b001ef4804c2e6af4002608001cf009670806c0f15b8001c08030a3000840800608718af000024800e08009fd01746880060c5ba3b000004800a339408008652829c0084b3bd0c0016080125301072880020805689009d848036030e78002a080ee4f0033f4805e0802615005328874a0809f6d0004ec80a80f1314001a080157f218c60800607934c00a20575f0000c01c1080042bbee8c000a0800dc9183c60800205ce6c0078,
  0x81468d0008fc804855d9b400840245ec00a802d8240028160464002a080150b000cc0803008000350800043063c61000611f22c00240805d190003e480140804f910269b48064b12f94023004084c014808005e70066fc80320830b87000058803a080514700722480180988b1f00000c80cc080013300d3ec80540349d40042080075505b6e0839c080ecb90002b8802408019510080a08084080009d0bfdd880146b4e500016028344003e0d5f08008208061ff01a8d4800e08374f900008880a29856ac0012a6fd0000182ffb90009c09ddf803d60801d5d04e08480264be5a0002a083803900006480cc2aa8f4000a08001252506e0804a080bd1d00100c805e08004bd0385b08042080421f00dcbc8038158f3c003c5c85ec00360801f9700107880060482840120085698d000034800c080eef1002464801e1250f800240801b2f007df0801808010730041208024,
  0x8100a5002b14805ccdf8ec001e080634f00a8d0802e30f8f4003239dff0001e149e0c003605bc78003008008bd003e688016b72ea40068080013d0288dc833a0803599000a3880320806a93000364801009a7f4006e021f980012074fd40078080055d0a40a480040824fe3000354801e286aa000c008005db0b83e0828a080baf100b354811e080f8a1001d1082fa0817a3b00060c800808016090085ac801c084e547000144800e08005030dd49880289a94b80020092f28f000038803a080051100b10c80020800aed9629508018030c80002210000173bfcdc801208016b500142880022a082c000608019c7001588800c084400f000050805808246a70000c081220801afb00829c8064234fcc00c07652dc015e08002ef2af14882080239880018033678007819189800b00800a9f0cb818814408000b308002d702d4a1029a7aa65c0084033a3c003c0808885004b748030,
  0x38bbc0020bb6394000a01b1380030b27a78001e08a87c0002541b080124080052f181e0081ca1e644c004612d7a000120801edd01a5a48018082b9c3000084800e08001cf0bde50801e0803d75001894803608104f90012c8814808ab5230000788012215904000e080079d002d88801c080153d070bc081a4080128f0017e880f8080de61001d9881bc08072e30050b0809c219518010e5b3da400400819e4005a08006fb3f47e8801a08049d3000cd4804808006652a586480760805f5702ac1880145525b000520b601c001208029ab0089b881fe0270b4003e080010d080014b018a11000a082e01b00012c800e08cce2300004081000800869119040805401e8b8029a4f61f4000208018ad0021e0803a080046906741c80660801d690094e0808a05b89c00780800ddb027bdc839c0b252400380a2fcbb000014809463b9ac003808000df02cb84806024bbac00ac,
  0x235fc0046080024b08a258806e0809b5100628c800c057a1c00760802f0b00490880420809037007efc8026c890f80034080132d004d108038030700001808005fb003730819e0cbb43b00000480cc080e6570031b4814a30efc8020493bfe0034c0970f801523de51400461af388000c0800013238f808030080010f046e60802a02d84c001208001f3007d28801e0841a7f00003c801423963c001c0ce46c000e8e069000340801981001998803c08002cf008a30804208008f9003624806e08059b100037080542e6258001e08000a3036994807c785d6c003e0800ed10011a880c640514c005e2bf8300132c95cc40056926e00009c0800277009358813608086b7004bb4804e100ec0006604545c003e08426370000b8804809fc32d00000881cc032a300074080004908003b903d74902160803e09000e3c80a6080026bc8f37080361c56fc0024,
  0x290064001405767c00a208000c115f6f8808a16f9c400640800ae700414c8398080045d0da11480ca08009e3007008819207758c00380804b49015fac804c0eb5fc006218c5a80016080070916725c800608000b305ea1080260cea4c00724ec160009608046c7000ea4805808420650000b4800e08014b700a5f8806a08e314008408001f72ca42c80620802e6f071db880461a205c004e0800abd02916080380803d1b00049080943661980026c759d4000c01f4fc001e0d7a58002e0fb7b400540804c7900050480b05072a4001008004550e41bc80061803a8000c083753d0000c0809c08082b100028881820800f290133ac82a60e50a802ce0800065080062b03d4dd01440800191c4eb1c815c023b8c00660800eef04d07080260800d790026a48042b57a4000040d2be8004e4bddf400086b78b40004b88264000c9b0c4c002c,
  0x8005118048c48104259204017208005a704840881b82572d80004750780001808e5711000030800c024f4800e4080011552d6d080800801933014690805208008bf006d1480b6080279d00e86080060344a40016080c27d003dc880ecd2f7f0004803afc0011a081d19700007c801c074a540018076bfc004e080da59001de88012bc4e7c004808006b9080075500264d010e09c66d9000018810402005000120800067080022d08465d007208225b90001a8802408002c55c5ee080280801d75006450801282ab8c00d201e5b800a40800c0b75140080245210c80060100006516b9b8846608047a501bd1482425c3f98000c08471b900005080040802ac5000798802408016450297c0800801edd0008803e820018e0246ec003008015d703faac805801d01c002c0801223005c14801008008ad0026f48036080184d00117080249f11e800380803d850081f880b408371d70002f080d6,
  0x8013932af0788032080098565c73480540a2c1c000a08f5713000018803243b704000c08000c51cf4cc80ee7bed30001e0809ebf00dc5c806e090cf80016080178d0028748006081c0fd000780806c0355f80002080739300178480ae080024b08003f500af8900a60800b9300585c821c2f8f8c002c4d56f40058082b9870001448092303b68008247e434001e09057af000048805611225c0262a8c648005a08025010b13e48072201e10005426f7d800080aa8e8005801bd38000e1c95a4005a0803bc30024e8805a0802c870b9ad48120cdf03c02a60843c850002388064081239d0001b08048080044300f7808054076ed8015c080055d021d2080c008008150700e0800e70cc3400060331880028081053d002b08802408001df030de0803c132e2800080800a210429b8802419a8d0006a202ac400f2080002b0605488078048ba80142,
  0xc7c50000c08054eb0002e8802c185660004008014b7002ca0804232246400486e64b40014080020b02b55c8028080047f008e4480a205f43000480801297052740805607b6c4002208002f9080039700a3b100140800e7507a438800408042070004e080180448b000300818dcd001b3080d42f7e7800340814243000480815208033a1000ff481667c6230004e0892edf00006c80360803d750007988042080254300078c8056081758d001b888024080033703593080c00836b450000b080120314fc00ee5697f0002c08020a1021068806a080307101f44c818808047dd0005b4804608002cf00cdc880360806fe3005784801a080545f02d48880280800c0b35419880140e76d0000c2612f8007e08453c00fa08aa35d000018804a03e3bc018408123710003fc84140804d270154a4804e08001df080042d02824901be270904001e08802e5000110801607e66c000e0810399001d688004108b40003c,
  0x4160a0004a5c1e8c000401e69c01dc08010a300b14c8022360eb8003208000430be82c80ee08002bd022a8880140876a690000a0803008013d9002c0080ac08000a758f63880207b7be8003c080081588bd70802a081ea01000224801c068e14001411b7cc004608002cf1c8390817ab58eac01f4080b88500053c808a7ffb4002a00802011035480801c08013c337b078800208011f50a67fc801c28374c00484acf04000c0800b510027fc808c06d64c002e40413000321075f4004608165b5003000804a22e25c002e0259b0000e0809e2300043c800a08008ef0e38e0802a21dd640014081669f000374807c77e8e400561b1dc0004c080011b15a338804a0a5f0401a8080135d000bc480060801f99044e388090086239b0000d8809c08008410047a081220800edb005a7482e228a4f8002ec10d3400fe080107b02428082d6150b0c0022,
  0x80042d08e4f4802c08035c304c5d48072080094f2106e0801814e8b004f2044fe4026208154fd001f38805608000d309d18c80282419bc001234b348001e0801afb0114fc80260392600004033bb80006080015d051d748014064f3c004e080017f2ae8a8802a0c9eb4005ece6bf80182080026b12e51c807608002b3027618803221cb3c002e080341b003198804e06f8f400203fc6ac002e66b9d0003c109758001408002390068b0809a080065b0a0944801e080157d004c80806208305210000f48070034c140030025a640030494274004a69e468004e035fbc02500808df5009aa480f0080107b054fe4854c2e07ac000e080033701a91880060801ea10711c480220800509003768802408015430010e08054080c6b30007688012ae462c006e0804ded022fa8801e080bc5d0008a48030037b2c00760809b9f00039081040888e7f00014880c4,
  0x2c62c4005ab74160002e1011fc005c71e22c002408024df001d3c804c08068570007d480060800bb912c5a0806e080005309301c8066080146b00b308802808042dd0073f880f2037544001205d2600030080016f0800223010401003408000250a7598802008008c3011b78801008000bf01786880080817f83001d488006213a64004c0800139080035b0632050086b8c3e8004c080003d08000b50718e100322c48cc00dc05c97c006808dce610000448018045bd4000c0800eed0f436c803a47a13800020800d810032b480cc0809bc500019c82d6080037313de9081d802ed400042082171b000f248018080092b00813c80800802485000a64803c08096650009ec80160808bff0010f8808408002dd0e39a080060800509016c7481885101dc003008006c5297a84805e3177d800c608011d100a464801a0da33800ac20b4d001b208003cb012ba4800a0800cb53eee1880080800c830012b8804608036e30008048030,
  0x8004bd3f4fd08072284a2c003a080477d000918817a080090702c4fc8186382098016a26074401a4c0af7c01b00800e57089cd480580801349001ddc813208005ab003828800208000895a4f24801c0cb604000e08002f9021ef08048080015d2e2a00804e1c48c400100a0fabf00000c801e041958008419140000f2a675c4015008ea80f00002c80341c8aa400180a4e38f00000c80960800679013e18805408001af021c30800c030e5800260d417c0016080008b32a7808012a2e58c00380816fa90000ec804c0840bf70000b48012080003d0bac9080fc08000c508000fb06baa901700802c590283a8816c0810499000180807e080149f003bdc816a0821f7300073080540800b2901322880580804c4b01aa78808408029e90005d080720800e2705fcac801e0dfad0000e08027ef001f348052123210002c295a0800360800377005b1c80c408001d30115ec82e80c180c001a080056505e7208006,
  0x8005ab0239f4807e08023030203d0803808008690aec808028092cffd00003080320f4cac000608018b3166ac08022086fdff00015c802408001070297848282080552700075081d6080c88f000194803a7442d000144e3c98005201d3dc007a0800c6d0068f08088080038b006cc0806208019db00590c8018ba4c0c0016083763700042080a4081c687000c98803c31bee0007808042050017308042a355a4011404630c00e808002ef05fb5c820410000479f132c800e080064100557080480801a6b06adc0808808007ed0066308008099e6000341984f80072080475d0020c4801a0e07e0003a2f18dc002c3a1eb400ee8c020804bc17dd80003c044ad80066080011901ac64808c03e11c003c095e54001e080033b005530800408002390a4748806e08145150006ac80180803b7b000d94800638a0d000242edc48001e0807d53002d1c80462a7a400038,
  0x83a2850000f4803a0541b000aa0823b7b000184802e0800e870094e08056215194002e60b7d800180295f8017c4a6e70015a0b769c01200802903007b24800208002f50189988040080007108003fd09cf7900b40c78f0001ab4521c008e08001f308004a9015b41001e96db5400ec07074400704546740014080123700b93c811a081b3430004308058080061703f840805a024fcc00a20a6788000202ac34002e1bf1980012080038b1c9d04804a08002c5245a70801008000c1272730807e080043f2ced9480f002784c004403be2400a2080ac93000f6881080808fef00966880c0767ac800f00800833003ae883b408157c70000b0801e0802c170559b4800607a8180030085e76f000278804c08005cb00a11080360b7bf4008c0809241003a948010083168d000144804202422800ba0800d012f5bfc803008957550000e4819a0803af3029f208046158e140054,
  0x80079f05abac803840e22c00060d2478009408028310aaac0802a0802b8d021eac800608023a700096080260800955043d2480460800577027108803e6142fc008a080c51b002ab880640c46b0072c08017f30ca608815e3c81d4003c044bdc002408076c30012d4806c081263b000214808208001e7080032b042a81006807a81000120d7294000408006bb2e1f4c800e08017e1000d1880160802eb10041648008080aee300304c80163f2a00002a08042190016a48048d05b34001208004c12119c8805a0b07e40056080009706def8802a0800fa300350c80480855e4300022c802a081dcb9000a60805e15984c010e08000df03835880c20812bad0001dc804208323bf000080870808024b5009e9080a208008cb002d1480121039580016080bbc9001a7c802a08135fd0002e880020801afb044b0480e20800269060cc0800c08010c9002cb8802a0a05540032080227f0023b08040080f13d00093080489ba5a0000e,
  0x80aa8d00144080d8bb3d70004aa059d4000a35b158001461a3c00040839c40002c04952800d0080a0e5001608804e03b3c400180800905084b048056080006d466b70800a080630d02061c80980378d4001208087a1004528803c05f890000c3344380030c5d69801ce1f8fec03b4099dfc0042080402b0013d08040080026500bd90807a01c3540058080582d01eda4801e3b7e70003c080082100a818802a1bd8fc001e01f2480030099ed97000018800e08047290040b4802e08017ff11d8d0801acdee54002408000ef08007ed0100f500580800071080039703c9e50018081d77300066c824c0800b23004704814a0804c93000348800e26d76405280800cb50523c48022081ab55000108800e08000ad08000df0218d5001c35442c008601f8f8006c08015050461c0805287231c0012080fe4100013880080ded2801262776240012080023b01d068800a,
  0x8227cf0000ac800c0800ae7bb9b1c801e0785c8005408021fb03a5e0803c0811221003ab8800602acc400cc01ab7c0024084a36f00008c8154080008308000bf2617a5002a03dd4000b601c48c00d008004bd18bb14803808064c70189c4803c08007c900808c805a02da18002a7c4a3400407f1f7c0134510d54018c075b9c03220801849013b00802608884d100011c80e20eab7000680800ce302b1208016080083308e22480080803e33000bfc805e080240b001a588024080172700c7e080240d6bd8001a08410c001c080220f0125948042080254305d768818e084d08900013c802a32baa8002420ef9000700800709003b7080206ad5d0001e08162b3002d4c8030080071f0056b4812a0800083080009d818ee1053c9696c80058080207d00463880600801d69116628803002413800aa082202d0001c480302edd44003a1fe2700020041a5000222741f40096,
  0x801f0d00963080ec0820fef0001b880780e6528000a08013670025bc8044080374900115c80060804a5d000fe0801808001250130f0805408013eb0064d8805208524050001d4801e065ad80050d7d838000408000e30318c080c004f7400018135090004e1cf4ac008c080913d0044cc801c080ce5100189c803040d6c4002a2bbc90002a0803ec500075c800c1cab5c008a0851e75000270801203852c0162080629f00d488800e2ced3c010e086861500007081240800025b52228808a0801edd00644482a208050830038f081ba08000890800295122b75015c0807f3900a40481a00803703016c1c802a050870000a08000fb080014b12d89d001401bc4c003a080061f031440800208005cf0065cc800c08002ef1a044c805208000430d260080360831b4001408002b30984bc802a1268a80028456078002c080108500cf70802204fa7c005c025ea40058080055700354c80060800d5501c668800e,
  0x8001bb05c3808004080036d5d1578804a0800101080013d0fe535006a1b9ab0005c49a5e801c008124690008b882ee06c90c005a0861cdf00010884623732b400140815fc5000f148004b0244c0014080085300a31c8046bfa060003c080064718fd388068690ef8001e08000fb012dfc802e080079d0309c0802c082d74f000788804208000b3c8bd5c80100800ec3420a2c8080788cd400061abb58004e080024b02a494801608006830e3f70801a3000005309f1cc076274290008408001010182b8802a08a32f700009c8002080010d00de10803c30dd1800184bd628003630739c0066118e700046615c0c0018165f3c00020f68b000220c290400080841bc300010c808e080c56f0002a0806005e1a000a80812f31002250803808097510005e0821c080457f0038f8801801c2e8005e080010101f8848290080030578b7bc822808000a701ee24802808006411a5be48036,
  0x1be374015c08000e9080026b013ef500606645d407a2080b3ed0007688018080076163e028805608000bf046534802a01fb080004080008b024a80801a5d30f400180800c25003a4c801c080221b067a04807e08009a31c75088074084af09000100800a080080f01c08c803601b780005c7a22b800460800c6d606d8c8008b013bc002e0354f00032080d0210001fc80a04aedc400062f30a00018080083f0adb50809008008e90493b080a40c2548006a18f59400a408049ab001bdc8340083c1ab000324803c6ae6b405be0206b80018052c080056080013908001cd026a950036087d9db00011080040bd01800380ab9777000008802808005950eda38800e71ca3400a0080110500144c8008080010f05701c800c0692cc0066025598004c3f57000012080269f0013bc80240265a40012c5c31000380803afd000e00818c5b4f48001c08000a3080022d1788910098,
  0xbfb3800081000029080003b111cc9000408734e1000090808608002c5005a34800a08007c3070f50805a3fc42c00200512fc001c0800b23147174801e082c69f000b88800c0843e670000f0805a03b40c001e569640008a08000c5014d24807e288990001e0219b4002c0ccdc6f00000480280804e67001b9c80020807441005de8801c3babd0000604602c001e0800a1f0029588036080023339413480900806d0d00a2b480b06966c400720800265d729a8823204cecc00920b6ad00514080294704f218800807bc88002465023000040a6fc8002a088633300003c8020081a35300032c80280741b4000801dd94000a5825a000b422b258006847c3f8006c7c33d000100837943000270800c080065b01df888072080609d001b0c80780accd4006075464400021c2d00002e049ecc000208002f9004e20803608008210094b48060,
  0x1e8094003828abac0036145100000c08020b10007e880be01ba5c0008358b340076080ddcf001b30806e082093f000104817257d7d0002c2845b8010242fc64008a080b3f90001408028080009795bb90802a08002510da0f480c8083b0404f608007bba0da6080bc0800137080023b02e7490018037ef800400841c47000408806602b5fc0090c58b24004208008a500a0c8806c06a890003c01a3580014080451100db50800a0803ff1005784801e08b440000208044d700076c802a03eb18008408010f1006ce080a6080230300b25c805411a6b400ae089d26d000030800225405400364aaaa0002808000d367c650800608001c18bd2ec80680801813000964800408022b700d22480b608000df0800565022101004e080096b9a9c2480d803da8c03960461a8033c082e1c500005080760801349081e7c80320804855000f40802a08013f901205c80f40804681003114804e,
  0x5883f800221ad144000c0800a7b00f12c80020839d61000158801c9208b000f21980f4006c29a11c006c197aa4000608041110076d08006080e159000eec80160801b31002cb88102b39994003c080045da36074802a0800e950a4838802a5b008c011c0513bc00783174bc000433191400502ad2dc00e2080467f0007e085c40801ba700e2f88024080092507c4708036036ad4000e20a0c80024922280002e2fd1a4009e01c658000c080003d08001b70900b100820806e8900021c815e46ded0000a2cf40c006208001a300bd588028080006d0800377023839004808004937793b8806e080134f017c8c80120800cb901692880180825b130004e8807e0800ae731598c81e4160bb401a601cfa800460210b40380080011b00c9f4803c0801c130021ac807888c084002201a820005a08001cd0f17f4805608000b51137808034083f48b000498801e,
  0x8007cd012ba88060a32f5800120a8634004c080405d050b8c80020971f800481ba0d8008205142c00440e787400b408016970ac184801e02e4c80046080a543000384807208003c700adb8802608004c104ec1c808208003d1011da8801e1cd40c00060800049040590801e080011b0800449024c550018080afbb00573c807409730c011e08006f1226680867a0801f4b0169c48070080eaf5001a1c809e080c09b002e10800a085138f0000e480300999e400fe0a4e00004203c4c4001c7e09cc0036080083f0071888014081c96d00017080240801faf008c3880100743b8007e0237e4009e080520901a21080226439d4001a1971f8000408003df02e050802008255790001f0800a080049300767480e00800b7b00fb3c80280800c895d5b14807e0821ee100009080b008003d13d8f10803036d93000160ae4d4000e5b5958009008248cf000ec8857482cb60026c,
  0x8039eb0342b0803a0800185065364801408006a34d845c801e1017b8001e080a0bd001b5c802808000e30e4aec801a08032a7001a38807c0800083080022d064801003c08002e7010878805a080082711292c804a08043ed000940801012f72000020800101015c5c801826feb4007eb4b630005a412cc4007c080458f00266480380d23d4008a0865c00108ba74b0026201f3d405a816f6fc00400a89f4300000c804e080b23f000180803e04e0dc00280316d401440743f400360e58c0001205418c00080800a7f02c744804201d528000a087914b00006c801a0800c6d0afdc080341ea2d8007a080157f02fc54801e289e58001e024634000a103d28002608058df00a45c800c01dd6400880800623004d1c817c080006108002a516358d008232e12803fe0ee274005808042610008ac808620efd0003ab0378401e2080bfb90010488090,
  0x69312c0006232ea800680353c8005e08051cb022cec809215b2e8002808002c50a468880cc099960002a080aef50017648012080065b779d48801a11c0bc001e080421f040f48803c100001d7af5c080247c6ad80054739f3000460825505000084818644be7805de4fa2f40034080016701a58c8084712194006e0803b9f0391f0805405d9c8002e080d0c010a0802ec3005ed880fa3d449c0008080ecc90002cc8040080058f00d3ec805001d324001e15c328000a2825ac000808002650d4954802a02c0c0003401d5c8006e0803277006db4802208042f1008dd8800c28a0a0003e08006ad077f54807808011f514777c80c002925400a6080006d02d43881580801efd00510880ae0c4c88b000004804c025dac02f4080060d0115bc83b4045aa4001a04d740002209918c0036085962f00009080120809ac700fc6c806e,
  0x801aab0008c8805a0807af90030c480760802d43044d7882a80815d9d000fb881de0802a89000834817c022a240040080395b0088ec801462431c009a0800b11001bd880484594f800182ab9b80036082220b0000e480b008c87c00be0806c31020130800e08008690fb9548018080380b002b64802e080041b01f8a880920818625000ebc804e08c94b100003880124506dc005208036b903036080660800071193ddc80860af26800106bf7a80050080017f0c89a880460a6d19d00000c804e164b20016408008bd001e98814407ef50001c080012511e7e8806c01ca40001e316d94005c3db4f40352080059300f528821e0812f79002384801008003770066b4803c0c1eb400560298b8005408032b3006b0080400804061000a80800c1e3378001e01e54c00a40802a73000614802408073e500074c803a0800f4716f57880263043dc00cc0805147013aa480040800a2100f51c803c,
  0x826a800060800f6b00482c80220800c7385a8f88012080018d014ab4808a0835500020564eb00112080021d01e0fc81c807524c0032082b06d000118803a0802417008d3c800208000494a0380802a74623c0006080089f16ea608154080da77000498802c6d7de003e4080cbb9000dd88018080f7bb0062a8801045eaa8001e01a88c003e1274b0001609d5fc0006033a9800d25f09340074027a0c011e17ceb0005a7b9d8c000e080094f006f8080041fcb180126080025702417480de080006504305080ec08ff74f000028803c0281e0001808119e7000970805808811b70000c081200800c77014a0080120802ce30036cc817c083b7f50001b4821c081c853000cc480fc0801a4d000f14802a0699e0001201ecbc001e08009857b3400800a1d075400120800fb500c88880ba0802ee70081548078466104000604cc9800b40816fff0000f0802c,
  0x1069ec004202de1000e40911d99000018800e1d083c0030080a5cb0018ec81300415d402a6057a2000d40813391000958808228a16c0018080228502762480860800c910313488058627258000e0a45dc002404abb4004e135548000c04a6f0001807b7c0004c0800d8b003b88807a0803feb002ffc803408052c7001ac48056581920001c08004fd0a6cf8842e0802fab0073ac805a0801f67000f988006080541301ebfc8006080144d0076c080221cd18400561a8f1000165341bc00022124e0004c865b7800c80803b2d01c0e881ec0800b9b7d2de0801ea5bdbc003a0800b2304f650808a0302c401a44ddb4c001a030320001c0956163000018800c08003130088b0802c08016f900131880404263a804d0dcf85800420821b7b0001cc803638dbd8003a0a1fffd00000c800840c4140012080003b080010f091e810054,
  0x84411d0002f880520807d1d00561c803eb875a802fe8f361c002c2084a4001c0800f4302b74c8030080021d01820480540808fc9000714801810bb4c00f0092b4b300000c802c02e3f4003c18d6c401140b81e7b000004823e08024f7009a5081e20802be7001804803003d9f400be04c710005c0800a97001e38807c080017f2197e0800282913c00340801d3507b5c4804408027d103cbcc81de0837583000270802a080052900c15c8020191c9c0006056210001008007090091b080a4bfd248008408001f39da120805e080296900186c80060800083020148803e06138404e00800d0304d65c8148134784005608d2f77000020804e080378d0025f4801e08001cf017248800a044c040012044f70001e08011a70031ec801e1325b8000c0804307018840800cbdc7680050c461680036080020908005d1010db50042047a28001c0807a2d0006608030080015100f0008036,
  0x8040db01529c800a33c8880042080f60d00012c802002bfe4002e092edef000018803e0802443002e54801c289cbc001a0d6c00001c08004c700775880660849e1100039c804a082bf21000178811e0801c2700086480120dd0880050080660100bdb880240ddf60001608041cb001cd480143fcc4400481538b40042080017f0180e8801e080161500199c801805a7cc01de649bf0007a35f60c03c00676fc00ca036be8003801c318007002e488001208106430003848050080bd41001f0480280800f6b0010a4805008000830200e480223405c00060080c01900618080268ec84c002808001a501b27c805a08005032e1d9082e80800fa3004b60800830d27000120816c450001b4802e080142133a230801811aa20005c080975b00809880be83a6e401e84c0154007eaa59a000460800a81289b2480320253d000060789c4001e,
  0x80055700806480180801bc502d5ac804809c48c004806ee14000c08019990d2b34804229e668002c0802b8d000c70806418d06800380801d9503c848807008008e904dad88062021fac00220804fa501c9b080780bc3a001140800dcd0cc0d8806808299e90000b8807c0e3b5005a20809c7f00b374803622594000b2080121d00690c8032080247d0037a8800608002ab00d7a4800c08000a702b37c803408001af080022d00d0bd004e02b110012c03cca8000c081d18b0004208032083c7b100004c807808387b30000bc8016080c29f0017a0800e080e4190031fc804208e88a100004080540286e8004c0800e0900810080600ea9c0000203766c004621b6d0001a080950900e39c80ba0817375002228809c08011c30e5ab082200802e19007b90846e092a24007e082758f000108802c0802077022a208078080050b062bd080280800095024f60806e080428301051c804008000c501a6ac806208010690bb3008072,
  0x22eb400d808013af01bf0c8132033ff005b2080037718678c801401a0bc003aba1cb0008406c6a80074045860008266f234003e0572600090080034700b9c0803603886c002e080760f000408808c0803079025e20802408286510002f88048080035f195cb8806c238b1000700423f000380210a0001e0800e090060c480461c56480072080033d0836f480260292e8003c080e903000230800a7e87cc00125dac0800022cf2f4001604033800c60800ed158992c80c24a7f980076080098500fa2c81dc0801da500a634802a080018d519c80803408057a9005ce8804402a8f0003a4d703c005c09667c04680d025c00280c465c000208010210094c0801e08019930624bc801e07c0880016097912900000c803e08005fb02bd20805e080143b2c412c8006080024b1852f8801a5fa44c001808003e500df3c80a0,
  0x80271909ceb483480822d1b00008c808a08b492f000020809008096cb0004008016169f7400140805435004294801c1c149c002608067030110088118083b905000258800c01ff20006c0b731800080800d5500b7f88018080686b000248800a804834000c4b5bd4004208001fd929e388030da35c8000603f33c001e08027b9004d70807e081f145000834801201acd000fe0807079005bb480c419eb3400320800e5965118882ac08001cf08001eb0088d10516084cd5f00003480246acd54004008382090000548006082b721000a508018080009508002410741610026080dea70048ac803a08001670800655012de10026080017b0be454804019c71c00d2080014b1a7c908006080a3c700192c8006080074b0c09d88054080006d0800161023f71000e088fa730000a480a60804ed102af188084080035f26d180803ebcfe4c007e08040b700515880065668240072080015124096880160877dfb0001a4801404775c005e08016131e8b088012,
  0x41316000a403060800247927f000185ae9600046080f1d50028bc81bc0804f09004d7c81c80800cb3137e2c80680c29b4000ca2ca9c003a2d6030002c080388f001468804c0464400540080bb1f0009c0807e08043f9021654804208029a70006c0809091e2a0000e080064100b0b4801e5d0068000c5ad0900018080305500a900803c082e47700005880c04097c8003608017e9004a5480643ee3bc004e0800e2711a3a880200a0b9cd000008809c0800511028dc080700800c5b047ca0802608000c1080014b2a209d001e081b2710012e880f03568580030066ba8001e081f3cf0009f4804804fe34001c4257240024080067901c19480242ffae40002288080000c27e918000604199c00165c9250000c080015b085c98800e1ea9cc0082081656b0004c880c87eb21800a00800f6b661d58800e080085905c524812008007ed04c5a48384,
  0x800269373c5c805008010913a32f4800a08009f7141f00804e080060700774c800e08001a308001cf00a41900065e310c003008030df0016ac801e0800cb5016a20806a08000711829f4836c02afe402ee025f0801e0083672b000438812e0800709010abc801023d414000e04c3c000f0082556b0009e0800c06af48001e06d42c008a0801307020408801002df18001e0829b4b000084805a080004f56c3e88018099f025000018801a434e6c005e2464c800809becb8001e17096c005a0877a8500002880b2684984014a08084f1001ce083680800f1720e9f080eec2643c002a06fae00002081dc0b00013c8028c7992c00260800017080008b2b3cc1005208434f3000174818e04e70002bc0801efd0083b8805c08003c73a5ad080060800a570464d480183192ac001c0801979004344803e0800167023ba081145f94580016c3f99c0012a353a80066221fdc001e,
  0x101670004a1e9f0400ae0801979012a40810808012df01e1d0844e08267490000fc806e083f39b00008880400805c4700208880360cb9640014080211300136c803c08000972ee554802a0800f0b01ec6880580804c8d00694880ce081543f000134801e0800b7b00a7f0800c02d988001c8c700000147a832800c00800049080007154d8290058035a7800060801a350037ec805601c93000580801d21000840801e08005a70dd67c808c0801fe110c1e48106081669f0001e0800e1e8b3400580396b4004e32836800660801945000e348026074360000cd8c87800480b66c8071208001670e5a94802408003350dd52c80120f8cb80002038f5400a228f5e0005a0811cb9000b8c801601e9000044800528002402a7f0001008000c103cab080322d1ccc00305cb18c008a18c838000a02e734002a10b2d0009c08009430149e88072,
  0x81f6c002a080eccf0002b880060847a3700003c805430509400300801f8504311c81040800a6100acdc8088d6e89403b6066b80008e0800b3f004e84804e2ae7a80020237328005a1f2a84009acec760007e0809dc30066e4804e913338002408004c701d9408032080187105650c8036b3ca700070080049d0af05080023b2bdc02a412287400381d1a54000a08002330ce940804a1ba35400a008006470213fc8002949aa800788261a80012080521b01e004823e0819f030023e880ce08170ff0005a4814e8d3d20029c041fc8005a8b801c000c0805efd02279c800a08009f500d608803e15875c002207d4480042080bfd5002a54801a080465d003610804008bf3590000908012091a94002403b874013a0277d0002e1ec3fc001809c490500000c80ba080052f4b1830807a08ba9c004025eb7c0006,
  0x800ae503ed5880a209c3d4002e0806ca90119b8801e080011901584c80480cf5ac002608001eb01bbc0801c1a2a88002408014b107a34080181b7ef0000645a11c003c27d644001e084ef5b00003080320826ca100037c8024081a53f0003d4803c177b2c00460803605000960800808021e9005a70808e080152500189c80bc0be80400ca081ed21000078802c08002cf09c7d081da080c2bd002014808e0801a05029040818e080991f00179c802e080042d0059b880300807aed015a98803c0aa79002ae03d26403360804f2d010a188004ae41a0001207011c00140800d2b0ba0c480a808000e9080021d01c4e5000a0510900012080035548f00c801e0ebe90001808094690007e0806e02449c000c080ed1f0007b482404be54c008a23889800400d1dd80050080295d0025d8803c0800f47002ec0802a0800d3d00496c8136080cc5900108080261bc0f4000a2bcce0005a,
  0x3aa664001a0800119032d50806c08020e7003428801e080177b028e8c80d26a6d38040c080307d00d620813a059554001602ed40007401ec080004081070b005790800608027e300adac801e05a078003c0629d0018e0d31a40214364df4005a04b34800080229b8001008016af048ca880380815dfd0001b880760290ac00020801c2b01dd0880940885600018080092507c770803008015c12c7bd080200802443002c5080300803037015a908084a5da6800a254de4c0030c8ea2c001c1380e40008083b3b900007481085cc7bc00d2588a7800f608000f100f284805203e7d800c808154d900020880580804297000558800246c86400ac0801c7301161c804808028bd003e6480783f785402905fe7cc00dc080032b00972c8008080189d00437c805208025001080800059041040c04208bc4dd00003c811c0be405b00000480c6,
  0x801e49000a7c8018030664000608015d7000b3080c47f16b80056039a94000c080116f083e548174038954014a02cb8801c0080013317b6f880560237dc004008005b328c2e4802a0816dc500067880d2c5fe5c000810d6d400420803ca7014510800c08001250cb27881361e5eec01ee0db11000720c767c00a0080473900171c800e0f9730009c080642701fd78802808024c50029e8802a039a44004e0800577057e288074868510005808005a748f780830e2b46e400762fd948002607dadc005e34a790000e085df7900002c81b40bb46400c8098c84004e4426c001fe0f236c00d0101454000c056b2c00200800269080042d00a1ed009c8b711c00ae0775480012038e1c002e083cef50003188054571ad000e62e04fc003401abd4005418635400780800a81004f1480f0,
  0x94833700001c809a84e7f0016805016001dc0803899013288806406a1a0001209ee5c00320800a3900d4c8806c0ea38000400800137287100806c0800b1b007d88804e05337c00d405dddc02820801ca3001ca0810205552c00129230d8022e08163330001e4800610000d30fed50803a08041ab03bea4801a0ad75a7000008801012f168003829b738004008003fb0183d880626a3144002a08102f5002d80803c03998800c654b6ec00820805fd5000768801e08086a70118d480300873f3900003c803608c010001808001072ea4c0800ea8c934008280da20020403268801a4080089f006a5080ba080599900552c80420209b804620804e37000fcc800808090c10001cc804e02a988003603b974000a080aa4d0004f880d4080040f0800593005cc1001844a5b0001608000df3f4e54804e0800db700ae488036059364002008001bb0097b48018,
  0x80010120bd248294083248b000134825c434bd40074b092b400220804bd9022098804a080356503b5dc8016088ed800241929900078037140003c08007eb00ee988066080975d00fd148032bd52e8002e36291c008c02e7bc01aa431cb0001003a2f0001208325ab000534804a0802467005ff88030080044f027ad8817401f2b0011808000c584780081f45ed1c801389b15c8000a0239040012080040701ab50800c080970d00178880063f47c4004edb7dd00036081ae8d0004148002033640004c02aeb8001e0802897001e3c80bc081ae670012dc843808068bd01dd1480960801b55000838806419f8f00042020cac0036241e60000e54a214004809964400a60801f1b00d458804e37bbc4001a087e48004001cc98004808005bf1fd358815617bcec002608023c5003e30800c08002a502a578802a,
  0x58c28003a0801b370011dc8042070e0000300803ae50011a08026080d4a500035c8048025ebc002a0800ae5001970801c08189290019388008080006d08000c104d919004e0e960c00160801127000d20800299a7e40066080035901c2108054053d38005e080d211000dec801e0869c7700003080240801aad00748880d4080006508005cb029901001c073c98007e0800dd5011e748030aa160c004e039d500854080d5fb0013a880300977480030080016700d528800a08001e707f6bc8038080215b000ecc8012458cc00048080123700f670801808003f108420080600802309003c40806408005270a7a1880500f249800182ed668000a080be21006b04801a080074f618f20802e080011b37e81c802a0800d2b015e108038b49140004205081c00180318ac000408001af00acec803c0804d2701422c8078159eac001e0801cc90249608048266bb00024080090500a398802c0361100276,
  0x800d7900a780803c0a1f68001608b8b4007443d5cc0048080800f00062c803ac1fdd0003e08005150493cc813808bb4c02329c942000120fa4640044080025f010b1c849211b9d000be50ed94008c081831100026c804e08001070b512080040809d01000d088002080013900bbfc8022080276b02b0b0805408b9119000048801e0801ce100f1d4800608007510020a0808c036ec800185c25f8006c08002ab0f80c08324a49c980010080074f009df880080876031000038802a05731400640821bd50000b4800c0800e870030e4801a0806a8d0024a0804c080336b025668802c058510000a0ab63c0018080826f007464801e0800a63cce0d080300800065080008b146c710062081159d00011c80340803b23003534800e0803a6d000da8813c08019b1017430813402ee98013c35fc700038081b9eb000c80803abe79c401948b7cb401a208177b30001e083ce08257530003448006,
  0x809c6500021c812001eb34003c029064005c0f125c025808001cd0089bc809a6ab8b80144080064d0787e0803e419e3400840800dcd0010ac80461e9450003c1f20d8027c128fa0000608003970bffac805601a518003c0800af333e7d0801813f280001e08653d50000d4801c0bb50c008004aa4c002808011d734f224804e136c20000e041404002a0801ad50bcdb0800608051a303406c801202e7800004b3bcc800200800bb933b068803c08f0acf00004084380824fb50003d082c43325b80030080700f0003e88034080001d080013d26130140420805b4b0006fc802008034f1042f7c80343ff41400088a6fec007cb6490c0042ca9428002602f2b4002e288360003008063ef00cb40804e08019b5095cf4800e0465e800420800097080009d71852d003aca65f000a208004eb00f384803e08002a1176110806a11f0f4003e,
  0x80091d008570803008033b900e81080840a42b80016098b5b700000c8008080078b006644802a080102b0fa6d8801c08000591d6dc080180800da3105e10809e125bf401980802351021e4481b60800f4f0015f8802293c86400560800ed5604f18804c561f9000061d9dcc010e299f2800d408011ef001a2082fa040bf4004c022e0c002a66ee800042080c691006ccc8002082dd0300057880de4b7cac00580800d3d105c0c8044088949d0000c4807e124358003a080341b0011ac80240e436c00180995c40032081b0dd000188800653275c002206e9580008081e6d9000988800a081f5850000b4801809ec9af00000c8012080011b080049d00d591003c062b080062179314009a0807807002b80806c05f838001e53f1fc00c008004b1005b8c8036c99a80001e080279d0250ec8018080017b08001f703d9ed002625604800162bf9a40012080035b016b48801e,
  0x19cf8c004208001910146b88048080005304c3f8803c05592000260801d3501203480820800337024270800c7f1bc801ac080501b0047e0803a144f0c0036038ac00074ce2df8001e0a43a4007c080007103fccc81920803ebf03cd80810a080033b07ac74805e954bd000bc952fe8007e0800d0102c28484623136e8003404aa3000129f1884000c804294001203e2b000022d66c4000c08042dd001b5c8028080044300935480622e5580002e01a5ec00e0080b633000374800c7315b4008a0a803803221e143400e00831c5100005c8040080040f00825c803250fcf00070080332b01c290802408008710c307880300800dd50037088086327124008a0820f69000de880526c390c009c08058150187ec80380815391000664804c4a775c006808047fb02d0bc8088080570502871c81741efbc401e2081e080024,
  0xb38074001e01c0c800840806511001320805a08a36c300006c803c08000ad03f83480060a56180032080060d00a6cc800a080006b0348f080080847fa500016080340805671000348803c01b3000084ad575800c0131448021005e458038c133e4000182ab1d000240554d800360850ee1000044801808054fd000f94803c0801c4500203c8040040adc00480800859027e94804408053f30052dc80160821a910001b08024080049d13a358808403c120005632240c023a0801c4b000b80803608034bb08620c80700800b3f018abc80122e7190000c096b965000018808a0b5254009e08008a5042fb88198b19148001608039250149c48018043e3c004205af78023008014bd001dd8823408001b70800347044d1100420801a5100134c80585a273c0048c96bac0002483a48000c0ac250000649145c001c038a24004808011ef09144c8018,
  0x112dcc0018c48c1c005e08796bb0000d882222deacc00380803e1100d0dc8078080083300c93480221b40200002080b5ff000244803017bb94004032c76c0390d571ac000e6f43000052052e54000e080109d0082c080b808008a500fab0809207f28c0040084cd630000fc803c08003df01bcb4802a08007ed496560803e956c8400a88417b4001e0800985985418800c6fa3c0004216ed3c003c0d4f9c0066080fef3000e38803c080001f3b600081d406747801183602280042060e1c0014112dfc008208040f900058880a808007450ee248808a01edd4015e98a698023408008e10bfbf0807c29e458007eab197400747b288401b00816307001894800610e2c8000a08046c70021b4804a45b800003a5226b4006e080139d00cdf080723fb744021605a9e0004c08004c7005da88012,
  0x80238f05b9748006d822c800c0170fb8002a08022f7011a54804e34ed0801e608002b3360aa482ca2c416800260800c5b001d24800c746dbc0006082a673000358806a13e054003c08000b50ad064806e081352b0002c080120803979002dc4803a080166d072b2880142a4400001c0803cdd0031f8800606546c005408098c9006114803211ddf0027a056e44002008017cb00f734801e08025130397408030080006b075820801e584924008208b845d0000608042c1e3cc05520803e6302992880140a8bb0005a100004f3db0bc804020697c0042080dee30008e8806208004fd0cce8c8018080085d0ae85c801c980904007a0810d2100149880661f835c006a08037ab0071e8801e080179f002e2c8030080c1c001e080062f3126008084100001dae68e88332080f8cb0000ec80160804d0f000438804a71969c001c05c994008001b454001805a094003c,
  0x41c580048080040f0b41c8808c84b9e000a8b9ad7000122e9f0c000658d26000420804531028a8c80127dfc68004218f04400300800095080030101f665008408003c7005044800a080090502aa68801a0801079001e6480c61a75180066080224b0007e481840549b402c69b3918002e082675300093c81b8080cf6d000224808208012970098b8803203ddcc006a08c370000c0824bfb0001c88012845904005a1cc6e00032080099b062aac8046080002b060db0c044080028d01422881080cf928010008000bf53083880f6080045d00c72c801408575a100002c804c0800455005424806e24b17000be06903c00320892e57000050804008017a50da1908068080115900aea0807801cf30005e020d2400dab1bd4001380805e69000a1083ae0804e8b0059a4803608007c3002768800408000c10f2400800c081bacd0006788030111798001208027770559ec8018,
  0x364b3c0012081842b0005e8800c0243c001e8080035b015530828c080058f056268800608010510052bc80d202c628001401e28000340887a490000488012080002508000c767f5fd00c20802975001ff0802e08018e501a784808608001f71b1ca880100801fff005f288068080326b003a8880241c3090008a3f08bc01240800b991249a480a80eac9c02401cba1400e60f70b80028124c98000e0800dd50203e4800c08002cf007d3c8018095000100002c805808001f30800397014875007e080771d002fe880f0ad54b8004a080120d00ae1c812c4f82e4003a0800b1b0179588050201368001e080c029000adc805805af24013208040bd001c3880680591f800361350d4006c0800b152048ec806408000672fa24c801e02fc100050082976700023084d2080ab1900123c801810aeec01088eb384000808047ed0003348034081468d002e4480440218a400d0198c2400a2,
  0x15233400a4080422f02f75c807c02b82400f80286f4000a1941000456080032b08003470077c500128c6af0000608008cb001ca4802c0801a21002c0c803c080042d1330fc815a19dfa00120106860005008009258353c0813e2cd92c003a08001df01dc70801e01c2e4004a0bd800000617b61c00060800653038a9880c4080801d0001e080480800481021c30800647f79c000e080032b3b6018801e07b22c0034086b029000024802408022b706d1dc80141bfc4c00cc16cdb40028080007f080041904cbfd048c6558cc00d406c5d4000a0801c0900d63880de100000dd7a2c4808a08005573a7a788044080116f028880802e08005e70088d4812608030d7000888805408001fda73c70801a74d73400060427d0000a08003d743296c80bc1059f40034080f93b0023ac800805fe3c01aa524c18007e080074b71593c800a0841e7300013880140810f1b000b208172,
  0x82daf700029c824005c72c004008000bf080019905487d01aa080092300a78881be080351d0016c480d809518fb000014811828376400120a9728003e492adc0046080023908004a300f781001210d8d400740803ed703d9ac80068171f800223bab94003003c08400420a3440008405b608001e0801e2f002c4c800e08137c3002e608022971ff400600800481020f7c802498ff9400021a61b0003006d79000280800083070da081525d314c0118085e3c7000174817673502001f2080dcf90001cc81380812e1b0015c48046431f40002a08007cf00b574802c023e04008208000f1442cb0803cc7f0c800060800c7300753c8074081ce610005b480120800a6f003500817e0805045029f048122080013906e8c0806408007730be4888080085d2a7000188806008001f3104698801c0802b6f00090080140825ef7000628800a0802ba900510c801e230ad80074080096b036520802e,
  0x8007451b80b8801408005510aec70807817cb00031212e08400ae08231cd000080800a0807a690009b480960800ac1005ac08048080004f060630806e5e9c64017a08002a50187a080f0ae040000423f95cc003a08007b500e3e8803008001b7af2fa8801808b15800540800251014430800208000b50196cc80160803afd000ba0800208000e908001370114dd002e08006a10201c08054080020900f4f8802450cdf0003e08140d10012c480a6080015101bd98800619dcc4008a0801a2d1a04a882cc0c0130028ed40fec00fa01ddc0007a081a69b00103c8012080044504d888808878184800841157100048082e6c3000300801a06dae400160806d990097e0804e08135cd0001ec80d21862a000980804285003430803608f5e0d00001c800a080021d03c27080c60809d550079ec803c9069cc0020b05864004c13f4ac002c080c91f000e5480120a493800b20800305978bdc814c,
  0x44de4400542adb14002a080006d080029507c6a1005e080229d002754800608001755a1d88802613a4440066b3128000400800337006600806208002f95e4824801e202700005a0801591021b6c800a032538002008096310008a8800a037a3400380b7944005208000fb1d1930805c081dc5d00077884f208ed1ff00001480d0768a7404386a592400aa04a750003c0a1a98002a080a28300026c802a25de7000168047a4002c0800e8f00147480420800199111a58801c0800e3b0208b0803008005fb0959708012162d740018053694000c0803ebd057cb480380793c4003c08de77f00006480280802c59004ac48036080003b08000435400010026082102900059c802a08036590020e0803c0830955000428801208008e90c4804800a080010d035670803c0c43f8000208018eb0014d480fa0a95c001c810e0f0005a04dc4c015289b738006a0800e5d676d648036,
  0x9f4b0008c560ea8000409723000140a02b80054080062f006140802408005031e16e8805e08006f100f2dc80126dd328017604a554035a080166d007f78800a04ffd4001a08183a1001b70800a0808cc500579c805408000b50644dc806002fc94008c1d161c01cc09d708500000c80140800ec30018a4801e6bf720009c0812733000ad8803c080295d002650800a0805347013dc48006025710001208020c504caac801a178438000602a0bc00049d8774003210a780035808867170000f080865789bc001208720fd00002080484f56d0001c082445d0006d880660803653000b1c805a080163d1683a88032bcae2400100800a9300407480140800851026a348046080021d97b120804e03846c03020845239000080808e081169f001f2c810e081f34900025880320befdc002279aa6000d2056364000603d3b00018082a3850000c08032,
  0x800a670177f0800808000610310c08018080143b00b170800c0256a8000a99d53c00180f948c00680a1fe4003408084e30108e480f0041e44009c0800757098634807208001fd027a8081220734d402740800fa700683480bc01f1bc02d4080085105de7c801201d0d0001a0801619004ae4800402517c003e4712c800900809de7001408805202952c00f008001510e11a481bc0a569c001402563c00241c460c003c08008a501dd44800a078b400008081e94d0001d080280800e2f002be08014247898001008001610655f880086d0558001209be3d7000014809003630402100c2a2c0114080037304f654802e071e20003c0f3c18029c0d2010026286c79c012e099ae6900001080041429380036314ab400840387b400180809e2300b13c8056080ba80024cf7790001c03ad580024,
  0x811c71000ad8816e3bf974006a08003a900ccd8804e080010f04df34800e948020002e1e39b400360801ec70097f88002080135701d8c480064013980040091df010000188108080276d00082880a2289e8401981efef4011c6af54c00ee12b9700026088e3210000ec8010080325d00f86480e63330e8007c17748000840d9788002a081cc7b0009fc800208000bf08001a50e096100221fed8c001e0801a87000ae080f2242a5c00cc0803b0300061c82520801ea1000f80806a0a58b5d00000c8018083e49d0000548038133e94001c065fc4002a080002908000610910810038026b1004c20800a57155294803608003fd003ee0802a2f988400060f1f400016632f34005a03c7e000849cf7c8003c285420003601b57c000c0c5814009eca262002da06774c001a08004b103f03880307aa90800ac03bd0000d8,
  0xdbc880228457fe8009ac04dac00181475040012080bd19000b40804e1fff140096080064d069888800608013af03714c802608062090090208016d5765c0032080015b07cc3080d0080019903e730814c1b099800d008011ef095b08801408006f1003ad08042173f3c0024081580f00064480b208009f5005ee0808c0807853011158801c21bf10004a0431b400040f1494002c080254f00de2c80ac080076d008694802402b32c003c08003d129de3480e60801e95002738869c0801b05004a00802417b5b800240804b0b041c90800a0800d213272f48062081b64f0005188010080006d04f27880180806a93009e28803c080312700e490803008013df3b05b0803c7b1c68002a076ecc005608361e7000638801603645c0062,
]

theorem S0 : RSFrame.seg 52999791000000 52999791997712 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014414510410114500514104514100410414414115451105155445440555515450415555455555055541555555451454554411551055551551410411551555555511555555455555551551555555455555555555455454554555555555555555555555555455555551555455455555555555451455515555555555451551555555555551555555554455555555551555555555555555555455555455555555555455555555515555555555555555455555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555515555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999790991808 0x0 D0 7538 = true := by decide +kernel

theorem F : RSFrame.finOK 52999791000000 52999792000000 52999791997712 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014414510410114500514104514100410414414115451105155445440555515450415555455555055541555555451454554411551055551551410411551555555511555555455555551551555555455555555555455454554555555555555555555555555455555551555455455555555555451455515555555555451551555555555551555555554455555555551555555555555555555455555455555555555455555555515555555555555555455555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555515555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999791 * 1000000 ≤ n → n < 52999792 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999791000000 52999790991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999791 <= b) (hhi : b < 52999792) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999791 52999792 RSData.cov b hb hlo hhi
