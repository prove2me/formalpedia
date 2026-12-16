-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999963
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:20:32.705125+00:00
-- url     : https://prove2.me/submissions/a990cd08-7828-4270-87b3-9029742de38b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999963. Every even n in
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
  0x800b8900fa988548080025110ca388030082438f0003f8800c08071db00fbb0807c05848800a20800dd502d5648020080a0c9001ebc800c0805f5700bd5c801c0a185c001e06ca68010a08d40400460974e8002c1fd8700106080fd2b0008c480060800223008598806206677c002208010e705e590802608033f10453bc8046027df800301be6e800020808bbb00166c800c08000711091b4800608023e3007630800c08053fb025dc8803a04980c04b611aac802060864123000044804203a8c8002a08116ad0016e48016080024108004c1006fa9017a080019958320c80a22ffc70009666d47c00260dc61800160800481005ebc8008081045300512c801208000c108001a312d9e900b4080299b00103080064b57c4007e0801021002a58800c01b650007e0800b8900e57c801008023530007748026a0749800160b5a1c001808001eb081f84800e0cd5d0002e14d60c162e,
  0x175ae0006c08021730007e8802a02315c004008001f34d23d4811a080004308001190bb8010372095037100000c80380801dd7051974802a143bd8002a0814ad30002a480880807d59005fc480961cf0c8003c08000b3080094d014a91000e1aa56c001068d564003877e2940036949e380046070a04002a080028d0bb00880800802ea3001678807ea257ac00300ca43c0268080110501266c80d80801ad5000e64801a080018d00cc88800a080b3cb00030c8020c83b94000c842a8c001e0f7ae0001e25c2ec0004045a5c00360c6ff0000208001b7080032b0095e5000a835128000e01c7a400820e4f7800200817207001018802a0203a4003c08032a700798480300d811c000a0271c8000ed76e54007c021fb4003856d11c00220800269025410802a6402e400320802bcd07d2a880fc47944000761b4d4c01ce,
  0x80240b0020448072080738100044880780817e8b000e78818c18934000040801d89001b18807e08004cf00f03c804887a95c0138080013701dbbc8008080158f053fa4800c31fe2c000a08000ef07d88080320803f910257fc801c0801a6b004af480b426a56400da080b91500246881021fe7540316021e28008602197400d8080137b0497ec8006080230908d7d08042080050b035cb48156080102b060620811a53d154001c08006a10a7dcc803c05a42c00b60393d001d2a2b91c0012080cc23000cd8800c2a05d0007a08019c700211c802e0819309000ae080720804bf7006264801a0a9b59d0000088028693bb800423dd694001201e450009c08000bf063528810e0804a5d00a4dc8296084ac3f000050808408644e90000f88078080135700366881360811aef00015c8074080205f000a6c800408004eb003d8c80267517f0005e08000b53c9dec801408140350000bc804c080211300b784804a,
  0x8006a3061e4480a24eba10000a0804bf1000bf4802601aad000a00802d3b005f10800c0f9c1800c0059928007808658e10000488032080185527a30c826e080136902c0e8817601f75400d2215198008808008bd02149880069b625c002a0805ddd000288808a080085d00657c800c02ff7c00621ede58002a0801bd10056bc813837b604003a025aa00020081c84300092080c408003d1004308805a0808491000474808c09cf2c000c08007790684bc80340803623010bfc803c081d7fd0002f480507e94840088080023307bcb480a24000003ba9e20815e0800a9f0093c4800c080041b00ef548010080085357f594802a17af1800382e2ad800421cf57400120807027009140801e083b0d10000a480166d9c08001805f17805b808017c90061c8816a080010f01078c800440ca9400020800dab007558803a0800b47109e3c80420815ccd000a20800e080098500ad74800c,
  0x6389a80024272d10001801a620008808003b900dc508032080440b01a324800408028c1000d2c80721b7800003e0229ac0034080002f080006d0d7e2d002002860c000ac2cbc8001e0e871c001a09dd7800348f1a500096080236b001ac4808c02698c000a08007cf0218e8802002acb8002208001df2d72cc801a0801a7d089d20803a076884001e348e70000c96904800860fe32c0016080025f0283208026032174000a027a80000c021318004408f796100002080701800011638d00811c158c7803fc08173a70001308400b0f2b000140a4a87f000008802a080035b080046300628500220800dfd0fb5b080a88cbbc00006080e22d0001d4804a0800e716bff6080482b9e70000a06d6bc000676e7b00080080452b005cf0800602c42c003a084147d0001508056043d4400040be83c00380803a1f00fa6c812c,
  0x830df7000194803a80ff8800081fbd780090085ce570001588054180001316e4608018022c10000a080317f011a3c801e338ee0000c0d0f6800260800565080059f00679d007e0802e070025408090796a60004204b7ac000a2ac258000c433050002c0dab180036cdb19c001e8227d0005e080b85500051c80b6080169f1517f883e40800d2d002300810208000bf080018d01f76d018013b88c00e4081963d00187480de080010103e158801c080003d08002591ea8c100122ac12c001824e274007e08016150218d08006080026988503c800601a65800d208000e9020904801e0800469047298806c16f920000e0800dfd0018a480962ecb9800de08016ed0016ac80d0080221b0006fc800c0812e1b001164802c05e5640016bb2420002a08210f1000114803c0801cf90069fc810a080002b4ce4008226080253d00072c809229ed900102bd8504023842a6bc02a2,
  0x75f760001231843c000a1eb208002a0805bf30048e48048080015d014cac80020800b8d01f6408004126228002c2fa4600006427114009c413ec4003a33e6e8017c0ba0b0002403de9800840800509005aa0819e08000e5042064813608018c1003a6880aa080824f001a74809a474d50033841894000285c6790001a021a1c005e83f100002408001b701b70880ba080045d2b386c8008033dac0012124c10003c0800c9d8d7598803c1d74a0002202e47c0032376c7800100809b8d000708800c08157030000c0802002290000ba195f14016c080107b13ad5480140802e190293e480180245240040080082312c2c480207242a4003a21ed4800060835605000204850c11416c009a107f1000440e5f2800100827adf00013882d60800f53002ba4806c0802b6d0a43348012702d80004a,
  0x1fbccc00240800293080034702058d00022ee6e00016080448300aa4c8056086f6a1000088804001c0680078021df80008080033701a888801c08007c903fab0801408028c1000748800610a5340042080227f09170880400a35d800e602c6ec00820823d4f0004f8812209eb6c005408188ab0000f486fa2af4c800360801ecb0012cc801e080887b000a8080020802d3b000a3c8058100013901500c80660805d310087008014adcfc800be08010a50069b480320802c69004628801e0800f5931126c80281221cc0008218d04008208033670052688038080028701a498800a073b2400140800bc30143e4809408040eb0486e480240800095a194fc8086089aaef0000708034075d0800aa01ee8c01a85235fc004a0800e5d004c30807608140830000b4814a9ea3900170080a40f0059f081d20804adb00b184822e348ab000ba08bc1fd00006c802c080089f77babc801607c7e800ec,
  0x5cfe4400600803a7901235480d406e51c002460830c00d208016a9000a1080660804c0100033480dc0800dff0025bc801e934d100044080107306107880c008042b5000cf880cc075b3000100800581002a3080a2080033b0b8c14806e8e9f100448024fc0024e0801ac9003c4c802208005776850e08020080010104c2e080040d24c8007827e9b800360808dc500eae48008080bac10007948046080035502efe080c00da5e000620aa3fc00540960c4f00001c803a020f40003c034c0800060801c1301431c805a020ce8000604fa0400420801b5518ce28806e08004fd0179bc8072980858009613762c014e128610005008019c7004430823408070ab018ec88690080356f009418807e0b698400040800107080021d128b5d001e5895180024100007189d540801a052dcc000408062d500066c8036042fa8001201c8cc00500803259044df48034,
  0x4889a000c609526d700000c8014080738500064c834802cb8402ec4dfa6c004a037b10001ca57f68006070c9f80002085466500017c804e0391b80004089101f00003080a80801709000b40804e0801d8904f80c80f20800017080021d7f904100b891b2d0003208056890085cc80120801d8700717880ac2b6d7000b008001f7038bd080300800611011650800a080ecd7004fd480480808021007a94803008e914000671f5e00128080006b0384508016080210d00080482780806b1100036485e06ac6a4005c081a35300008c802a08077ef0003b8800c81f190004c08357d9000168802c0810d110011208024080326f008f488022498ffc003c0800be107e9cc80120800d4f11cb08801a08003a900a46c801608002691ddfa8804415a5700022080a8c100a5cc803e3d055000e22f9874000c03a07400740807d7500f9ac802e25fa700018080cbb300144080380c51b00046,
  0x80187d042ae0803e034aa4004e080024b0b7ea880a2082c7c10001e4801608018d704b58880125fd924009290e9f0000a0ec754003608009c700ff908080082eccd00005080820800d81278bd480020800aa90438588010081ce970000a880181585f8009c08128a10027008006204a1400602a5b5c01220c355001ec080a2a90002d881aad1af140016080044f0272b880d401aed003120800ac1013324803408013c30866dc80260801b0500950880840800dc7509bf08034091f0800060230340024084f2cd000234801e4bc0d800bc391760001608003b30925d480620935b0007605508c001408040a300535c8016080f175000210806608007610090fc804208016332f95e0800c08001cf11aca880240802b3f00204080068426f4000e0423e8006408024cd00dd1080540a16e80146024f34000608213290004908088080020963b280807808051350253508018,
  0x80366b00074881e4c6141004b0080083304b030803e08004a306905c803c08093b5001184801e080041907280080a6382fd40026080ec5d000aa8801608004930088a4802008013bb004064803408011150017c480060801d1b059268804e01b114010a052d1800ba098ae65000014808208000291d11e0808a088efc006608000df15978080320b4f1400041a0bd400300805245001fec810438d6ec00a608008db00462080860802bcd0620e4804e0813d9b0007a881ae080766900dfd481a445b58c01700801253009194803631ed7800a20804e530083848022519240004a09df6400160fa680000817dfd00016019fd4001208005d5173760800c5548c800541e86a00060d32d2000069e415c0008021404002e0800c11046278803c08001fd64f3b0828402090800a62d2004039e0308e0003008030b9003bc0806a18a3a40006,
  0x80187d003f2c804e04779800360246f40010080025f0800329006145000808003fd1313548034080259d005e74802a080031300dda0803c080457f005e68803e080d88f0001848040268fd400060801cc9078f60804a080037100e3a48042080fc97000278802402a800000408006b931ff9880060801ac900254480e414e23c004a1b3470003a08006f701647c808401ccec029c6a735402b00800c770019d4811a082439d00007881da0801525002e5c804a0801c33009d00800407f908003008006471a00b88048026aa8001e096b36100000c812c0b391c0014175054000a080025f5aaae8801e081b4af00008480560802395001cf0804208008db2a63dc8090257fcc000c0dfebc00dc0800089025ddc805a19a6b80002060c1c0058c70434000e082201b000d28801c029b20001e0803b450180cc809e0803335068fd8800408000430533a080500801d71057b00801202f8540042,
  0x49f0800140800fb501bb8080583dd61001be0801e2b00872c81f008008bd07b75c807208014b7206fd0802a08006411d5d94800802bbac0006a524a0004c0800fe9058f98800212854c004c080064700620480180805077025b5480620811989000208803608006a104f7ec820424854c012001bb6c0022086a0000247e214800242a999000180801ba7065c40828a02f64400f608043bd000440805a03fcc4000a0800f17003fd88150080a0c900250880a808010f10029e8802c1faa70000a172fa400a202ba580054080033775f510801408007136a0868809a0212340038080048b004c6c804c6f2f4c003c08007c96714b4803808002ef15241c80940803bc300231c800c082e9c003c0f5d0c006c0802531000624802a100001f2dc300806808018ad09a2b080880cc42000c00344a00050864100002a0b23ac008a08028db0071088762,
  0x8015f70089c4800c08354130000b4806202ba6801f8080fe9b002d08808e0234840092081bf910000c8803a08009fd3b526c806e0e8048007812dc28007c05a060004e31932c0008080029501f9948016082cafd000078808a7ed674004808003f1008bec803c3a6164004a031aa8006008535190002a880a0080007108001cd2d75a9029c1d126002ee08091f9001d6c804c0803457000aa48054080fd0f00087c801a26365000ee0800d5500234c80020819085001cd080a8777e20000a08094090116dc801e1a65b00008843140000451724800249f7590009606e67c006e080266500b5b880ee5538240212533f38002408002c5024320801c08001af503c88804e7b8694021208014e31b1b8882560d6134001a08072670028a88022080538300093c806e0810f3f0006c8800670064c002208b251f000018800c06edc000c0080004908001c931ee41000c,
  0x3278e800260800dd50191e480642bd274003e607c5800240800c3100190080be0803d3700201c805a411f90002c08000fb04244880120800e6b06f52481c8080e0950001b4825208017b9005fe08166080015d0175d480441f159c0082080055101e3a8802c0827f000b40800d85026918811a080135700ac6480fa0253e00012245e44001416fa5c00060f46a8001008daf80006059b140012a136e8000e0802a6502531c8028080087100852c807e08007cf31e4b080ae0800d035cb80c8026266588001c0b2bf0023c08003d115f7488030080092fc1f5b8800a414ef40006080a2290020b8803605216400f6054c6001aa0d82ac01880800abd09a2ec80100801bf701482c80200dbfc4004608037c90011d080aa0897efd000064803086bb64007e8453e00046ac0c5c002c026b3c01900406a400380800dcd70667c8004,
  0x80015b6393148006080007f08002ef02a0f9000c7f1bf0003c02c5a800061d9af400221e97980020ab9ea800240800047067e80806c08063f5015c28803c0800ef9007310800a0801db300a764802a08d5f9b0000788008032948000c08000e39f41608004080042d0a9668804401a4d0004e0800a21042c348076080015b0550088002084137b0003ac805408043b5001064806c2d12440238080028d00837c820008057b500298c800c080122b0010c4801807e84400046c6ec40032024f2000108481c000540800fd3001fc880020803cc701be5c80ba0801549083ae080160802fa5017bbc803c0800209015e048080082cd19000b2c801c0800751051354823605ca9801c608000e30d4ff4801a0320d8003006ba8800300802627015f6880220800943184dac80501058cc0010267a8c002a080048105bc808050080013d011a208048054310015a0806e330085d480720dcae800f0,
  0x8019810017fc8018509474004610e6000018085ce1900003080660542f400500800199d06ed48030343994016c2ac15c00260800e4b0071208046083a95b0003fc80902a753c00a4105ebc01b4043dc4015e0208d806a2378ed4001e0800e9b01dea880066cad8c0004274efc001202e3b0003205279c0046080015d088fe080680801237026630801c080136d0937f88032080093508009d9001865007009378c00741fdd94001cc226a40002080064707eb30801c18c9a800180801f97109c38802a5b4e2c004a1268e00060503960004034626001f808013570637b084806be29001bc08008c3010c088066080062b71ad2c8018080673f00e43c807409cee5f0000148012080160902371080600a434f900001080180803ec5009f4080f008083b9002c20804216b3c40010081503d00189c8054080064704368c8026080444504a2e8802a,
  0x9cee1c00d008002a54f8f6c804465ae440022080247d065160803011904003d208006bb2e8654803c083f9230000fc805008026ad00191c80ba030c10004259dfbc008e08001eb0303f080fc052cc801980d9ab8008a226e9c001e080005324d99880207e4628002855a808004e3b1564010e08034d3006f908066080051552cf4480060ba678000e080152b03eb3c80060800a3d9eadf0802a081b469000154800c08003fd006794801e020f180048181448001808052c9000428800c080760f000370807860a540000c080358d005228804608002c50074c4807a080394d066a28805e75ef64003c08001997ed1ac813a08033eb0005808226083cba100018c80aa091cb4300002085700b0b00001c6eb008006e096c4c008209c6a590000188026080103d02146c801608000fb1cfd108038080028d0f10008010730b600006080064d004524801e080015b017a48806e,
  0x2a3fc00801fd704014a081afe900109081540b4e88021e080006509fc5c824008000d30120a4823a0815ad90003c880060816d53000db4800475357c004204680000ba08000ad09f02480141d801c001c488f34000c09153c0012080045d109890803e43bafc0028805aac0002080059901ab608016080038f09e2d48036088c2930000d88048080002908001eb0c6b89003c0800557006180802c08012af0c8b2881da080010da75514825211ec90001c08001d3086178801e0800edb14fba480200a0a84002e0801a87007ec080cc08004a9076fc8803c0800455500f70801e057174004e029a18006608038dd0020c4809608086c5002220802008007cd20d860804c02c53800301c267800b605cfe400580806713000f9c81882aba34011272ac08004403455000a8282580001e08007c337a6a4822608045d9002238802c08006851053a0806c02fcc8001e,
  0x80015b017ac0802c0827f2500006880cc08048190064308090289c7006d808a73c900008080360800c91001eec812c1ecab4002a08c48800820800b11001554801e77eae8000c5331f0000c08030a9097848805602092c0012495ed800a20801f7b039fbc802208005ab0043208036056fdc000c0800be91103dc808a1a3aa80020080c811001f18801c081b647000990802a0f0fb400482b4a9c006008001610800397014b45016e01f650001a080068500de44804e26224000060803f59004c9c8100080652100279c8348081367900378c820a080011b0800167057ed1005008f590006008016970017b080540812c8f0000f880283becf8006e02daf4003408069470101dc801872cda4001894fd64002a080230300f240800859df50006a08001a316ee1c80180cdf5c00b608019a900b0c080540925ec900003880060801727291de480220800e5900c1f8801a080c25d00014c8148,
  0x64d100012083a5ef000174804e68e2f000440805a7f000598808208008ad0502a4816208862d300006080020b59e406fa523fc8002c0495b0003c13b0e8007e08007f700952480b462e1840022095650f0000308006dc8f0c003c7feb1c0020104e34001e1fd5f00048d272a0008802157000020806d5d0006d4802a19cda80006080217d01133c801e0df9d0004e1cf90c000c03391400164ec750002a084908b0003b48024080191b000b7c803e0800151021338804e53d964003005b454006608011c3001310802a03831400c4050f7c007a0bb8a00022dc35cc001a080b92f0014788058040c38009203196400be01dd18003851d268007c2c2b9000240621d8000c087e7e1000090800201e844004e081205f000850800a08002ef03a1f48038081b7ed00164c8016,
  0x800029080006b1b27c10464080af8b0002c880dc08010510036c0801e08036e300ba0c8036081cf0f0000d8800c025e00001408007bb001e8880100809d2d006018800e080041b07fd2480242bedb400580800ef90011f480200801ce1000eec805808c876100002480ea08003477df16080bc080bb4f0002f8804603eea4003c08011a118db0c802c10d4040022080969d008c588014082b2a90002608090056c800058080492b0008708020238490000603040c00b4080cd630023248054100d2c03181b57d4046e080051b01b988808208096cb00888c8024043c5c003c077b440044080160914c764803a01b46800540fc000003603c20400360874d43000048805a080023300d6bc801a080008b2872c08052028bcc002a62d3780074080079f001f6080241b167800720824d69000fec800c0ec5cc00660803d75005470803a08265c7000294800801bd6c002a0739d80004,
  0x882e00028080fc730012f0805c0463a8016c0804973039cc080ba0800293118c7480fe614030002208107c30001bc800813dbac000a082c6b7000348802cad7df00040080ae4d008010800e0804e350015dc80580bd2f400e4080087101bd7480480729fc005065cda4005827b90401b2022fe8044408017cb00e570828e0d10440018080066532671c809c0801df902125c805e0801b83002a908020080364d013390801c0812a73000b288014081be6900053080240800ac101bbd8805e08064c90003cc80140805fb3000b6c8016080b6ef003438803c096480005a080003b0872c48006cceac0002a66c7bc00080800fa700123480280800ddb036024803e08005fb20e990807608000350c437480f0080038f0380f480188498dc001a0802e9701fae0800408003a103bf28801a080fc29004e34804608000d3080017f0351d900ae08000612fdb948024080501b01f46480360904b15000018805a161e2c014a,
  0x802383040be082c22169b4001e28000075377208092047f0c00400bb2cc000631bf900012080010d0800a3900dd3500204e25ac00280818b270016ec8068623d44005408000c1020fec809608001a50800469010f79028805f0c800be08010bb004c2c80484a6de400420801b31060df880246222f000420f5604000228c62800462c421c006c080e84b0043bc8020082b29d0000a480160ec808001808018430c33d8803c0810dff0008d080740803d21001d188054027c20024a01c0bc01642c540c007c141534002c02e8340022080100f003d508002127b1c002e0800071040bf08062083bc7d00005c800a1a17c800e602619400a60805f090227a0810a034184041465d89c0030251cbc0010080016100d314801a0800a8b03e390802e080098901f6bc801208007bb003e70808c080298702180880725f4fac004c96185400fe,
  0x8008c300751c80ea0800dd50cb38080c4080009703e23881e808a8bf90000b882d00811b6f0004b88088089917f0000a8800e08001d303f4b48028080240b00456c8036080246702d2a08122080089b01538c804c0262bc005a9358b00048028c8000500851d9d0000a08040112da00006080dd870030fc801810671c0030098d89500000c810a080137b005b30801e08035d500397c80060801ec101a0f88024080015b0c06208096025ea4028808002ddae6484816c24063c05240801d09006a9480040f10ec0014080011514db3c806c4951c4003a080008b040ae8801a1731ec0024dd48fc000a08001c903bcb8801208061f1006594804208002831258508050096c6b1000010806a0825add00047480683c290c00220782e800060246240008080e64004c0e29bc005c0800059080013703a0fd00de09025450000208088060ed0000e28591c00a00aa882d00000c80148fe16c0096,
  0x8002ab15ecc48132080029300ccc08014080bc410067b88042080009d24c41c801608001cd00808880020800869001c7c801e081731b0016188018130eb8004c0a9da0006e080025f010d2c800a28cf5000e001c6f000ac08012fd01e258803e08003e579a38c84f62e98f0000208002650550e4807e0802a9704f8d0800c122518003a5c84c4008603a4380058036a08000c08001996b8ef0802c04cbc8000c08415db000460801c0800a310a8dc88002142f1c000c089252d0000c4807008002c5d6107c80babf49d800a802b0f8007a080017b00b3ec816c08002390a0d7c80ce448cc0018a0815ba500027c801408006552ea54c8018080135d1084c4802208484930001b0802a0571a400440809f3b0001fc80068dc128005a5583ec000a2c41e000b40d5978000e082b7ab0005a4804ec4d9c0008e0eaf0c00840800ce53468fc802c7508fc0138,
  0x1ef428007809ca14100000880042231100002080004fdcc5d480d60801c8b074dc0805c044908001844af28000a0800fd35a4fbc80420801613006cc080080473f000e8035ca0000c7029d800741068200052080052f0070bc800208011830050188042081234700070c806a02a36000740800b3f0042b88106089015b000084824009d329d00000c830808005fb00791c801015921c00660803263007d70802008186970005b080300801445220ff080820803d7b035e1481020f0348000e699b7400240450740018080f269000c04803003fddc00fa08003710334e0813e0f9f9c004a0811677000950806c88ff780034079170000808028c1002e0080100801a7b02e9208024080058105b9f8801a0803509013b64802a0801ab1008a108060081558900097081b40803ad5008aa8804e093820f00000c8330080016f0800269028fa5000e080476f010c10807e033e5c000c0800337008c8c810c,
  0x800e5702424c809c05ad5c00980bea6c006a08032e900684080c80802a8b00851083b208000950513cc81ac1b7814002a08124ab000860801e04990c002406fcd4000404adb4005a09f1e0000608047390006cc8066080025164c518802a08002bd006e4c803811a3dc00400804159013224801e12a9c800600800d21001d8882b408007b50031a080240801db3002108800408010bb1c5ff0800c0e2b78009006ebf800a2517944001473f03c000a08004b10336a880c00800d8700505880bc0800e8700b0e08142037df4006cbb0cec000e08652cd00003881fc08008ef0a9c5080248b3608002023c698000c0802903067d30801c066be8000c0800427b1b100805ccb8ac8000a0804dfb00086480a8284a840044d8971c001e1374a000460800443067c14813e03979800b0081ed73000218828008191ad000e5883800801aa700647880a8,
  0x1a1d18005a0ca5a40144081e4db00119c80fc13c86400ee08003a1018fa881520800493072a9c8526080015d071da8802408002dd19d280803608129af00153c80025b56d0001e08072cb00204480344bc57c00021107980046033d14003808d0d4d00001480281022dc00180803445000a7480142183fc00300801e010018ac804e080a17d001c48808a080a7d700038c803408000c108002ef02a51d009608009a900456080021d65e40010080550d0007a4802a8dd03800a802b9c8011045dd78010c080004f04e42080a40800cfb00180880b2793ca402b23db2100168080017b0111c08122082bcd30009ec80a20804c57022c58801e0800655af447c8016178cb000687e7580000c08000ef06db2880661190840046bf5fb0004829ef8000ea08000ef0800115241675000e08016b5009d90801e02a55c008208000f113af7080020803d2d0035cc802408015f7040d6c8004,
  0x27bf000120c4c6c004608044fb00a920819e070fa4001208137e1000f008030083e9a70000608002b69af4004e979c00015a081357f00134480ea08f56ad0000488036080041900504c807e083190059a0a2062100000c8002b22968001808942f10000388018459928003008016bd067b88806408005fb080067f00267100142c454800120801bd700e08c8064037be4000c080006713ab1480e60808015010978800c06c74000060801c13002efc804c51fb040042937a88004e096836700002480900804937001fec80f26dbf98020413231004d802db40000c0803f370006a880260800fd31e7ea4808401d7dc006c080055700d8a4801608004d50046b080240803899005fb8800e062e3c001608006410de84080126daf1c00c608000b5018510801e161b74000c08005ab00f6e480320800e57002bb8801c48cba0002a029a840174080394104cca4800e,
  0x139c0800620805c29008504801008072d9003abc80e6080e1c100033880c4080045d0045c0803008000a302a06087400808ce90090a08066081cb8b0000dc803006f1fc002a0804c15000320801c08483b5000048804808027af0b7408800c08009e309030080020803ec5006aac807806608c0072080089b003d78800406aaa0003e082f5d300050c80100800b9334b4bc80480801d7b04a184800c08000c1080064701e27d008a08007e101cc9880b00809ef5001208802a080e3c90036ec8054679324008a08001394eeb28808a080003506ca8480ca08645790000908104080c4d3000268806608040a900b59c825802278400f608009250085c080ae080321d00bd9482700ab59c002208002ab08006d900aec10038082139d0002b08054120878000a0828cbb00035480080800757036c7c8030080061100a13c80520800a310430808030084e5f9000120800e0802543008bb4801c08006c5004e8480480809739000864802608002591d14108022084471100009c80681032640066,
  0x800e3503b33480021435c0004e080215b001634803408404d7000294802006010c011a082cbcf0001788018081e229000098805208004c7b0a414803e08014a10ea3b88010025ae80018080a40f00814881680803afd001cc880920803f9100039480528b605000200ba5f000d006423000da5a471400720800a6f07625880160802b6f0155ac8014111b1400100800fe91ae26c806c55c4dc02720812adb001d48821a92b0a400b601c5f800120806b5f000a24801002eadc0036c37b18002a0802033015bac80720800151080021d01f62100f608001e700da7c823638b5080048065a3800160800b9b06c384801a026d680016dab08c004e080026b11265080120800af1073254801a35cff80078080010d04e2088046478adc0014085412100005c8042080008308001b10644b1004023de70001807182000200800cb9006fe080280dbc90001408d11f700002880b8,
  0x800175009e94803c08002650288e480360802a9d0620a0805002e6000018080c1cd0039708030080062b2c00b08016080022d0b567480200806ff500040c807683b068000c265800023a0d4514028a0802cad001288800403ec7000180803a5b000e40802408003a901dfb8802009599e30000288018022c48003c0800a6300f830801801a4e000f408018a700bf8881e20843d630001fc804e57e2b800a008395390005588104038e300120082ada3000230800c080285d001c18800608004090149bc800a080078d235278804208000e301df7c80721a9a30000c0801d5d0164b8805003c208004008043a5000c78803c144fc00056db421400940968c4001a0a7438003c0806ebd0004c0801008116e7000960808408006830042a880087c0c1800fa0e7edc00c608001df009fa8810a168dc400282d429c00a80806629004914801a18f4600286097677100002482e8,
  0x8000490aa7d08028080002f098580807208064850045e481c20800dd31714c880a8371d1800422073b4002002812c005408b43a900002c8036179510024a04e24c037409983c000408004cf03987c80620a4308000a080440900fe4c8012080151f149550803675ffb40038081580f0004ac80241c57340042c6540800660843c8500027480580d80cc000e78d810005808077b9012a808056080cc4d0015d4802408026ef01abc4801e0816d770008f0803608a317d00001c80421c9a6000ae084bd3f000434802a5c9db0000a0801ea1001a04807808004eb007bfc80f259435800a0080064d393cd88020080e101000778803008002f900bfc880a23d6de402760239c80166082c00f00024c801e080ce0b0025b0800c0d2dc8001808349d3000558820c994c7001180803001001da0814061d8a0000c08002bd42396880240845d6d000140803003af60002e,
  0x2b754002808032ed01b8ac8038027d1c0324083f1401c008000bf01d2148060080368f000ef48002d38920003c340b9800844041a0002e06321c000c080043f00d1c480840801efd02043c80260875881000028805e08029e9000aec804e146e8000200800067045ac0807e03d5a4000c0479bc00fa0800c2f0f178880a808026c9004038800e111d6c007e08023630190f0814a083390d000064804e0806737001120805412dcb8012a08001374ae584806608ef5a900001880780800e2106bbf880d8080e37700013880320802c5701ecf4815a0803ec90011a08392080085f004d548006b5b110008a6ed8bc003a08048470440e8808a7f032c002c677cd400dc04ed5c00c827ada400766ef6b8006257a99c0048080166f058034801c8128d4001476463c002a01c340000c0832be70001a88034080014b080083f00d741001e01fb3c001a,
  0x800e570e3080807008164e70025e08002081541f0007b48018b73d5400420800b9ba1fa38805428fac0002e01bc6c001a02dcd000340800c0b001f3880d20860641000084812c080854b00698481d60279e000345cb878002408000d30800185031a11002c678b9800605f26e8001c083e7e50002a0801a7baccc001e127570016c0800e5d02158880500247b800ae0807a9300fc3482380814d790022ec82d20800a750044c8805208233dd000cb48026049388001608009c75731bc800608006fb005460806e0800cb300c72480700802b4f03c2c480080573dc001e1bb45800340e3a90000c08006cd05ede8805608012470071d4801e0806ae10090b0805a08071fb00b2fc8004080157f01b564801e170d48004e0800ddb004974803e0d11e0001217f0b40028085470d00015c804201bee8003608010f34d7324829a080188f01e5b88032080019911a664804cc086640050,
  0x8c2674001408016750038b4800a0801db30013c8809e085bcf100029c803c56f2cc004c3624cc003e0800fad4b938080a008007cf0486c0808a080227f00b67c80b60c9a4000ea01e22c00cc08024a1001ea4843e141628018c1967c0003008006bb0036e0801608017d501d13c802a317fa00042b7cccc000e080da7b0001c0802a0803cd1005a74800a79ca8800062a411c002a01f1e800080800e8f003818805a08155d50009ec8052027f300012084768900003c805408029d5003fe48006080e73d000ac88008080026908003f50153e9005e0800b2302ce4480120be0c8003608005a7002f04801e0c7e6000f60919ec01c24fa5b0000c61042800921397cc001e0813171000d78802e74831400120800d130c25f8808c4150600088086c14b00009080d2081d9650001bc80183dfadc003005661c001e01cb6001fe08017e9000b048212,
  0xb508c002cb6ff5c0028b6882400240800a992453f4800c0bf0f401b608000e5080063d0128290488513d18003610f60400101b9fb4005612ca70006c09f838008a0827f7100008c81f608025b10238388012ac95cc0018044e5c00320802cdb04d200804601e4d4004a20426000400845e5d000060805001b040006c177b1800cc08005112165f08040084a84300003080140800f4d0223488016080015d04da6c802a08f9c9d000018804408020ef0a14a08046080067f002db4832001b90402320802221044d30801208189c10003fc806801ab0c00c4abadc400020825087000130802a080815f000274804c044c640002080064193fb00829e080a6ab004a348060080e98300081c80023c1900002a555aac0016080031d9aed8080300801a7d00e220804ed2dee4001eb7c3480072046824006231742000120809247000f14807c,
  0x80001f229b60809e0801003002654806008031430186f481440800a972132ec80726bd3b8007ea2a7a4001608004b100483080300800679006e1080240801b9d1de9c8801a080357b00044c80660389a80028167028001223a99c0072117870000623f6f4002008041b700216480280800083084dec8012080b1bf008070800c08016ed02b5d88012080279b000a8c803601c87801fa080c3a700017c82145dddf400300801dd715fc0c80024a1aa800b2da415c000e1834480040080095500265880680800407010498800a08011d1005904808c080129700368c8052080033d0180a8805408001b113d2e0809c5ec0c8004a080028d00603481d272855001701bea50005228fc5c002c081e95500082c806026215c006c08050b7013c3c802808003d79671948002055328003a08110d70000fc8026279bd8000a08005f362f28c805a0800043046e6080022d3b6c0088,
  0x34f4d00042080058f869fdc8006080313900ca808018080094f376710808608015c100e75c8450048c4402fe0800821078a08800608000b503ca74c00601bb7000680c1f40004201a144001e0800377020300801c0800071af8438800c10ca7000020800469006e8480280811b130002f48042b4a72800780800fad2c03e8801406b24000ac08009f508e1e8802a080025900a1c480301c643400320c28d000b80bf5200032c7579400c6080195b00197080280a7220007a4b2bdc002e080ceed001770808c39339800e891375804ac028e700150080004f9cb87080060930fb1000014800a0a401000d4080eb010006c88010080260f00bf28809c0800bc33dc050805608003f10472348004084a8f900015c804e22e600005a0801d7500390c802ab47158003208151ed0001b4802415bb0c008208178ed001ab8805c08000fb0419f080340805a1300be688024,
  0xfcab0006eb6564c00640808ec70006b4861a0804679004678800a098b5c0008080147500b30c8036102538001e080019900e7c4802e080673f005f70800608000c70bdc84802608003a1010208800c0e9e400022080071f01a364804a09326f5000038802803025800a84ae54800841000025bada4082721032bc002e080028700af808026080009701a72c800c024814007e0857ee90000a080403cbe2000300386400044a3c7f8006610634c008416228c03fa2141d0006c08008db028c08806264b1f400e2082e72300093080300805ba3000cf0802a02ec2c00321379f8004c080dbb90001e08044080120d001d6880280801bd11f93c8801a258764000603ecd800180846823000238804208001e701e71c80641c4b5c005a0801d95001f688008d7e288018008016e5194c0880d80800869002bd88016031344003c085db5f0000b48012,
  0x800a7b27cb588086086e8030000948004b74a3400de080079f0fcfa8801201b6240002d36f300034080817f001458806c080042d03cc3080500805cc30005f0805e53e9bc007e080013936ba78803608017c90239f481260800e95103b6080360801d71001bcc80128a68d0003c6c1a88004e9ef70c002a068628001e11637c00fc15b82c0002080034700835080300af0100024cb85f800be06ee5c000c080092b0026ac8122080030100d57080520acaac00020804831001e9880364b791c000608000ad08001e70acdb105440377e800440b15800016080d2a7005634804e01dbc8003005bbd8001a080358f03ec44801009540c00620806a87000340802a0802e0d0028dc80581ddb64002c1f22fc00a0c28b6c000203f9e002e008000a30800107030661002a0807aa1001b3c812208010bb192778800606a9ac001e08004cd0b20008028,
  0x80052900b73c801809ffb4005a211b48018604ce0c022a3e62a80120081894100020880780b34e800760d6be4002a080013d07e2e880120801bc50ab17480320b2190008808000a727264080c6ac6c74002a080061701062081260818875000f2480662daa280044097240001e16d39c006a08002ddb0259081be064fb400e414aefc014e08031c3010a708026080034700f62c806408006b917756480024095c80034024990003808009770591a0810e0434cc02dc0816b7d001f6c80760801a17230fa0800e2933fc00dc0819649000114804e08009350264f0807a0d5f44004c08004d500666c8096080f5f9000438800208000f104790c803408001bb652f8c80180801b83001b9c8006080036d0edc90802c0802239000ab880520800fd301a07c80900800b3f791ab48044cab85c00e40813865000d8480362ef058022e080cc89000134800a08e8e490000188030,
  0x1a03401cab5fe80024608033cb0094e480228da8f000680be360004c2e48c8000246a17c006405328c002a02977800445f032000b4080017508001b10118290016081132700018c8008840a94003a0800305048a38800608004c1016dc4801a08011830010b88072080125f00145480243d336c003a091c68004216dd5403b0060d04016c136614007e0801f8500363080840803dbb003d6880140800ab576534081b601efa400f6080371b0005088010080085f007008801231e93c00e0080320900294480280800469028efc802404614c002001b92c001c080141b00183c801e08070ab000df880480861b7700007880180daaa80060460578006608009eb029b7480260800359007a80800a02196c003e08119a5001b508034081263b000a088044037600000a01d544012e027050004208005f30b15e4801c4234440024,
  0x8000c708002cf02324101fe08003d10de6c483000800be921869c8016080024101d05880240800083099750802a68433c0050080095908d0bc802e080018d8973008024081bbd7000d08804a080dd15001d5c80100512c4001a0884b7b0000508082034c74003c08001010170ac803c1e7fbc00301df2ec0054021b94003208005f30034f080420801b47005e04801802f12c002821e5d4004228e918003c1f3770000208000df020a1c80ca0f3108005a08001d307d75480f00973c1700000c813851dd340050036f1c01d2080022d08005110199b1015608003f1080050300af7503b60800dc9114218801272e0d4000a03cb4000121b8bd400028770a80018027748001008027a7006108804e0582240032d025a8000c045650001e046064003c081187f0001cc803c0800de77b988c801c92bf5c001ad84768001008003357451588054080015d2423d0801e,
  0x80316704e130803a0801d1b136e9c805008003732e71ec802a24efa8000a0800e9b00f1ec80080c547c0078080045d00bb948028a5a6a40030080063d00401483ea906a50000e080485b02a334804ed40ba8003c074920004c08004250139f880540801b6b00b82080421a5c74006e0806f53002780802208024170309848002080008908001d301b729009618000250f491c800a08942470000d880080800665570b7885624520f4001408577630000dc801207ed18003429abd0000208012df001214803008032cf00448480720807d3b000e7880b85ab6b8005008008270027b880180802ea300a80880780803d9705ea688028034668003c0800f0d002550800c080ea5f0011b8802c092c62b0000408028080015b028c50801a0802e2d01162c8024080046301cc3c8022085e87f000090803c08000b30347e880380801bc500147880040803a27000e40807408009a3007eb8804808001c1080033503e2e9001e42ad2c002a0800fd900edc883fc,
  0x8289af0005cc810008bff4100003c806e08002950060e0802a08a1ffb00007480887e97d4002a08079cf0070f8808c08008f59777508070080025700fbd0809ccac368005a080142f001044806808091c90007f481fc0371f400e408023bf0d4c6480b608027e30608d880ac081c883000270802024dff0000487ff48007206693c005a080081500ebb080983b08a0006c080335f012178802e0805fe700b4fc80569fdb80007863bd50000a0801723250eb48038488adc0366080008b33e140809408035d50286f880ec0806a7b004f40800a0ad90401e808000b30800515034325011a0641f800a8080193106be78800612d7a40010080004907d0948068082888500098c8004080be27009e94805a137be00048394e30000829cd8000820804465001e6c8008345724003a0800805a6cf08804a01d83c0028d9a34c010e080b71d007638815208002f900565482580800bc3073e4c802a,
  0x36e81c001808056150069f4802a3473900012378b8400300351ec00124f3f480004c33ea0007e08055f302a444801aac6e1000ba60e744005208070c70126a885e423c990001e08000e508002f5015dc5005408004b11bc67480040808981005d54802c08083b900401c801e02273000c408005d1006948809201b55c00060800f0d010a1880700eb9c800b4b1105000a208320ad000114802c0801ad50032ec80c460c0e4001e0804937005010809648d61400300a11be900000c806e035d38000c0800cfb22dbf08010080017f1239f0801e08021fb0eb014802602a4a80072080048b080050b0058b500de0801df51a3c38807c0804a87003c908020075710006c3f9a8803d008007374612c8802608463f30000d4804e080026b046190806408003f154ffd880360802e3f00d29c8092080014b080050300f5c9005208018d908b3a48030559c2c00a414e2ec0120080293f006d848138,
  0x8013bb31d2fc801ca69f4400120808405006cc0800c080075702ce0880082c20b8005a405ca40036029078003a0845a0700020480120484e0003208000df5b016c80700213e400484b7cbc00600800e2700227480aa08018e5003b38801c080dd0f0014408098080032902e9f08076080175d086f948108827ff4013e08000c708001cd01a0b9004414d770001008001fd080022d011f71008a04b41400020800a8baba958800608fa5c009a3e4168004a06e9fc00d8409fc400820358b0049808016bd002b20805c0800727003758803008001fd040c18808408196e1001d80800c032368001808008cb0019a880343be11000800db2f0004204dfa4001e10d350007808000df0135e0801c0800cf100b8c8807e08285c5000bac80eaa67bc8004e080018d389ba4801801ce0c0012bf3a48001a1c4284000c0b291c00a21585480042,
  0x2706c004a0825595000bf8801608000e90aa49c8228080041907cd7c81ca0800a6709b1b8808408006cd2f7fa0804e08023510f134c80220801a89007b00836c08001a50472988072080f911005f1c8032080006108001333f60a100122b0664002a085a00d0002d880fa2db604000e0badb800e208006a30e393480900802a97004c14802c031f7c0024080baf100028480480803e57005ce480fa195a50001e0800377015234801214e050000e0844c17000044800a0893400024080058f00c6a88104080375d013db0815608da8b50000648048080028711e5ac80842baa94015a01fc98006c0833f37000060802c0a0228001e01afec0132080004f0edc58804c0831d6f00027080447233f800480857bef000148821c0209c000be08007d3002ed480300456fc004e080026b464bc8800c0801979011070800c08018df1f1ad8807201a46c0308951c2c02e203a1e0002e0800ec3031fd48074,
  0x80003d5673908002616ff4005802da8c01b002cacc02960824dcf0001308100080c72d002fd08264080121d000e58803e08015670a81b4804c0801ecb02405480bc0d9f9c001004470c0006072ab00050d47830001c0801e2501f0c8800c0800139047040802a080fd6d00309c80746fd7b4000c08017f5116df48028080230b130e8480aa51b82800300807d59001558800a09cef3700000c8050080028300848c8060061b1c00f0080080f0b6a14818a080003b08000e318288100540802b99009b88808a080337f01c23c805c124154002e08000471898d0806801e4a002aa0802f09000b64833803f794000a0803a79006048800608020270bcd84804e0800047250860802008087b30014608004457f9800e0080c3e30034b880306167c8003406e5b00002080045508005cb00603500760800b23005e208020114e2000a898c5700028d9f5c00012080009d080031d016b8500c8081de6700017c8040,
  0x2238400100800d0305706c80441bd9fc00ca088e4f300007884aa0800b030ea96c802c0853f59000034800a3000003a1d7a8800e14a88c00c4081095b0002c4815e75711800ba08c197f0000748010022e0c01080a12ec00260815cb50001288030034418004e039f4c000c080119b002abc8078080048b00814c802ac75ee00016047574008a081f5110004e0803801b650002214ce5c009c0800f25160ee4810a08003d70dc360816e080071301e3d48070ab0294009208003f101a48083cc0802c2f0411b8801e9547b400ac08001071fdea4809608011ef0625f8803808021c70224a880beaa3d3c00026e5e3800820800c250923c4804a080063d0e05a08012564b3c002805f0ac002a08007b50c4a5880241d0f10000e0f941c0058080db17000624801eb3158800b6082ca8900041c814832a174000208008f50121a8802e08008ef418d04801e,
  0x805f3500ee2c807424fea402cacd21a0027a080406d000984800c080017b08002dd066415003c3b094c001e08f4b01000060800e08013af00202c802404d87c000604c090004670218c00a208010c10064e0817a08005170103ec80ae4bfcf001e609d31400500528dc003a080669b00057080020801a1700178480b424e35c00280800115080023b013e85000e080298f00b128807e0425cc00480c7e48900000480a240e60800f40804e6700072083620845d970004ac8012080003d08001d32376c9004c01c260006008028c1000a20801435ca98009a0606540020084cf7900008c801c080048b5f82e480b608005110d84a0803408001df08001f70b35090008080294703ba8882100801369002c6880220803f6703f7448012080cc61008520805c22b90800c608000972d9e0c8016080008908000bf116d31006208003770a5dfc804831071400581102ec00a8062ea40078080072745b70c803e080017f04abf08036,
  0x800c957592888020326ba8005a6209e4002a0800c8910d2f0800a04e024000808002c5036b14805e080103902d57080120801a0301509c801403971c0012080050901694080d008008e93766e0804a2eaa5c011e8417d000020804111015af4805a08145630000c88028086699d000078803c08016450033908078080002f4dc6a0802003f5e000463cbcc40008628e8c00840834e4d00037480ee0800a3d01de208102080044912beec81640806db7004a3c820809975bb00002480180801e4f00e9f4800658e40800240800a61008340808c08004690039f88022081f4c900009c803c0459b400243c594c000208a4e3f000020801201b044002a0801dc500077880e443e5e0008208002230134ac80da0800305c573e881560800d7902bf8480ea0736e8004208006f102498c802208001df1f74608072080988300fc24802a0800161410118801e080013d00ce04802a0800971181a88805008213c5000178802e,
  0x802ea500594c8012080044339d6208090102e40007e0800dff0e744480021250c0001c080353303aa5880fe361a5c00ca080009d390768805a0919995000024816205130004beaeed1c003a0c0b70002608013df0043b4803c3125d4000601c3c000180800943005bf080160822855000b7c801e080025f020aa88012544b6c000ed373d8001c17ff7000c2080417b03a7e4815004f8bc008a06e1c800280cbe38001a1980dc004c084d14002c0c5f140078080051b01738c802871c934001e08009070022c880604397e80014025ee0011205349c002c397a8c0028080155f00d74c802c31927400580801eef022fec804802bca4008a022308023c4aaaf0004e3aca3c003c0800b650e25f4802a0571a801ec085cd7f0000b082f2103134000c0800a6701c1c4802c0800cb301387c8022,
  0x80091d0043688224080d4050033108264080153d001e688012075794005208000b501ff20807201c2e40144080017b0259d480240801a4d00318c801a08400b10000b8803608030670022b4800a0314b8000e08006df00c4dc808a0803daf00d2288282adde9c0046080066503a6c8802608003b90bd3bc809018cde4000a0808867010de8808024b7e8001c08005db0fb04080620803775012cac8010058d34008a106f380014322960002e0aa63df00000c800208494c900014080360834703000044807639706800c0100968001e080016701491c801e034dd0003202845c00d6080042510f32084b208004fd06703481621ad068001e3e903c003a080cb8700019880a80800a8b017c2880b47f9770001854cf6001703b9ec0006c080101f009c68801e2f8294000c08c054001008009a3003b048002080149f017390806c080071f00cba8805235172c0078,
  0x803871000d988078080008b023e38804a0cb5f2f000004819e3262880456037684016e08002f5aa6620801008005c90030c0804e08000ad124fec804a080c8ef000a70803a026cdc000e08025ab0079008004080207d013ab8807a72fcf40016080031d080069d00607900fc08049970066608044080dd89000248801008001a305e4b880840800b9b1af310808c08039a1000fc8803c08009d94e9da080220af8b4000e080068300afc0802a0800089a781cc80160800f590e18408024080403f0088c8802408009a900aa10806e08031db0309a4802403c3ac03165b4820002a08006c50ac70480320804e8b00306880be080064d005904808a100006b3f18a880260827235000634812402eb6c013a03a730028e088a48d00013c80400800f530093fc8044080045d1697d48028ccfa7400020ef9d8001008001cf00f8b8805a375a2c00360800065080013703cdc900fc633ae0000e7023040060033bb4002408021b500c3dc8022,
  0x80d2f10036c8801c080025124dbf080180800dc701e7e0800808002e7006dd080280800083535f8080c83564500064080040f217908803e4384ac01ea085e0af00010880f616c2cc05e808029bf00386480140559dc00ba021080008808007e124a5f08030315d50009608d1f1d0000248024431e8c001809e7240038535924003c06409c000c17b40c000a08005776edb88802a08493c100005480029953000012083592d00007c803027205400540800de701748c8036080267b0067a8804661c89c004a081e05b0003b880640803437001c80800c08016070e96b8800e0cb8dc005a080015d8da508800c08045f5004d8080285372d00062dd61bc001808072cd0038e480120800dcd5fa2a8801e08005cf34f95480300eff44009608053db00053080180b0f60002a080bab50015ec807c08018551f1604804a0806df7000bc080281aa8d0002608000c10c5fe480be,
  0x80003d08000494d6e01000608088d3011d2c80828ead90000c080dd350004388072c3b5140072080321d0017d0802a2a2574005c0868a1900004480a00f4a04000c080490d00530480602b1754002a096888001e7836840066685a70020c080a5dd002768803c089600008208001f70099cc801a0c38f8001c081e6b90005d0802602cbb400529ae0600006096be9f00000c800c080112d09c93c802a080094d0053588060067d28004a26639c01f60d8858057ea008ac00d0152f4c001a0835635000128801e7f6f3c00a60800e17001590800c080011991f248800608e11c001a2d05d800100800455013c68801208091270024248020080223100238c80702b4b14001a08046a90004a0807c082b80b0002b8804e08006df00495c801e080052f032550801808001fd03b760805603cadc008a08038330008e08036080150b0039dc800a02d420008c,
  0xd21b300020448cf0011408081bb001348803408247910001e080140b74a80018082dba70002d880221457f4000c080b4b50003fc803008005db00293480b60807187003ca0816808b8c75000050812601d99c06369c40d80004080026b15c81080ae1aef5c006608000e33d24388026043c94001c08004cf02603480488a758400069351d80014ba5920002a08043e702d44c800408005811178048042080005908005b303b4c10008081ab33000290800a08000c5647dfc806e25d74000f005bd200010080009d052d4080ce0802f4b02e05480b808001510e5764809005b4040002128ef0004e3520ac002e0802ec309a7288008063118008a063254003a0810d81000480803608035d500060c819a121760015404de08001a0800d87001f4c8082080006b051f0080b6630a4c03d80800827022034803c3a6abc00e427afdc004208004936669a08090,
  0xc36c700040044a90001a08005fb00637480e813c3bc0020085d8c001e6ec5f0008a03600400c608000350b6d5081cc080001f35b21880c8a07eb803f40750c000309704a000021ba9340010080063d00771c802c08009350c75d4801e6b37c8008408987d700002081543028f802124fbc34007208091f3002fb08006a764740054c79a6c000c08014750011e4803408001bb0217d480120610f800023729c40006080029508003e5025cb9000408001c105c7008042080074f00258c804808068d7009894800e104ab000c4080001d094ae880260802fe7011a64806a0803ffd0004f8804e08000ad080013d0164c500660801d7500084080440964b8009c21a0000250080010108001eb0691e100448b077801b4187bf001fe08013f904eccc833808001f301c25c80100801c4f0159cc803623e93800180868423000228802609a567f000014800c098614003a,
  0x80aa830035708066080017f08002bd066ded00080813847002bfc8082070cb0000e080c3b50048148076023e680024c83d0000c2405694003a7130b800c81e1ce800a00802a5f0ad59882604f6a080142c0347400200828dad00007480128c2c1000300fa45001080800679b0cd2080ca080561500312c80360894a810000608006080021d039aa48018361cec0018b2ea2c001a0805539008f80802260465c0014080006b03e2b480a60800283124488802a080074507f04481340800565004774800a0802f09034cf880740804c79007f108120085a45700029080100800af384705081b2146bdc03ca4205880030080221b0135d880120800a85005ff4805c747ebc00340af0bc00800808f4b004a9c809a080035b009120804a0807969006d048096080a0ab000220811222001401aa0802405003f18801a9891ac00223e09d0000c025f08000e0385240006,
  0x3f0fc000c3753cc004e080c8a1000f78802005d6e80016116cc4001e0631e000921db30c000c080038b059aa4801c0800269043b84805443e6240014080116f0060c4801e0671e000f00800eed138e00854c03a868009408009ad007d4080600800071080028d1e7c8100060eec14003c08075b9000ce480865bab10017208032f300291c813a02c378004802aff8002a08036310014e4801c0db894000c04b3cc00920801d3f068440800a080014b9f6f24807e0817279002b508062081205b000364800a0b43a800f60bd1ec00720802441024048806c081f2af000870807a080128f005174801e08055c900038080660801b5900697c81ae08000e9080017f079b19001e247bfc001a0801b7f0095d880a808034970130b881aa051fd400060808d2300449880cc130b20028869c830023208047390009b48006167e20000808001d301049080040801813019a58806c,
  0x36e37c001e08008f9005b68802a6283bc00020690e0001e2ad2d4009049df3c0024088384001c080177b023364804208000b3080014b0a0a4100c8080069d171a9082440801ec101d0b880320800139080015b04250d0066389ed8001ea90a740094069444003608007eb3d56788078112158013e080057714c4cc83ba095564b00001880140800a7b078920805a048ed40060080006509f4fc801e080250703dbd0803408056b1002898803808022e10dac18800655e26c003039eb8400122574e80082b4c8dc0026179d980046080001f089f4c81c208302710009a881680e5f680036080b0fb0015b480b00800e6b06758c804208016e1004ef8803008001a30101d8802e0891c8b00009c801409180db00004c81140897033000074802403e4a4000a08000ad3d572080800458e0009c080397d01b35880cc91e6b002280801a2300fc808022080095500b93480680801979001bc481d8,
  0xace1c80006687e7c003608002bd5746b08060020af0002a0c696c026c1ed9e400120805e5700a760802409182800460800be10017f4803001a13c0030026214008c0d17f40064080001d08bf74811c3b21b4030a0e83e0015e080b28100019c801608039a70013c88042082351b00012c8008080013d076eac800a08005570afdd0807458a9d8000a04395c001a080a22f0091a08156080102100386c807609e3b8001803aab8001a080199910255c801609a6899000018800812fcc800b808019db0015a8801401ca3002ac08441850000588018087958002e0801f75005c6480960800191027b408042080b39300abb480180800a7b0064a4805c0800d211c45e481c60bfad80068229328000402b8300012b7c654003c080d1e300065483c8080cb650049e480226756000134c1bda800fa0808c8f0005dc804a059a70002e,
  0x3738cc004806387c0044094ec0f000014804008ac24001497eca4001223dd78002a0800905015afc8024080028317256482c8769e0c00748653f4002e0801183003f18803008040430034c8803e08fa8b300004c801e116ad000281daea000260800d3d35aab4800a0ecc4000380a95d00064080e22b00496880981d6de80016154f2c00020b6a0ed0000088042080047f1c933c808e9fbda8003e082ee5b00077c804c08010af00146480120805c770119d0803c94f338006827182801000815aa500019881bc08001df07c230800808000e5035c00811201f92c006e09250000460800b8d0be7dc801a033f40001c01a208002a0870b400d2080a39700069082f008001d35b6910802a0acf04001e08c894500002081a2080316705d774806208012c1007af880f008016c3012a488144080351701f33080360c7bc4014a2258f00004,
  0x80085300369481960816637000348802008060230003388016080281b000b4c803c08076690131ac802c4acf5c009a0800107015048803808b4be3000068800c082f515000aa08016080f2ed003a8c80149bb39400c44333bc00a459d06403649e2f14003c08004b10059c481261169700018080010d00f0c08038083d7b70000d080120b579c0046080019901b360806e11e9fc007008001f71e1f4480ba0801cb71545f082c60801d5300a49c80285b11fc000836cadc00bab8bc50002e08001390e00c4802a03e8200002082b7f900014c801c029c4c00200473fc0054d3b704003608247150003d080467b899402240804165001fcc82b28c92b80012080683900032c800609d72d7000008805e0be47c005c083392900049c801839b5dc00d02bbd5c00780e025c004808266a50000fc800e222ff800a00800b3f64ced880e002fdf80256,
  0x800373c19c2c8032065410000c080325d001f18807008000bf080026905626900060800c73019854802a0824d69000528805a129c24003c08002ab03fad4800c2d8544006610000495b2c48802c080024b18dd9080529f6564004808018f50009cc801e0d530000d210000c50987cc809815536c03a808003cb007c4c8012080056501a1c8827c0811d830046c080103d44600012679b9c00063957f000900972f0000c080f35b000528805c9bb78000060802c09000b5c8010080671300453c800601c908003008005a70511388020080050b004df880282700d8006808034ff0016e8803c074a70006a080962f00030c8018080d6c70002f48030052c14006003f72c002c08016a9004ae480ca0808dd9002100810a080024b3061dc80cc080a8a90003dc82c2466ef0000c0805d05000b5880d809919cb000018800c0800445124710804458d8b8007c68f2b002180a18c0007e,
  0x83ea31000564804e0800e8f02ca1880c0afe3a800e4080c8ed001d70802c49a8d80244080138703f2d082360ccf0e7000004808e0800053038ec880120800fd900bdcc80c204192000700801f510135c08014b64188000a23ae9400320813c0d000260801e08190f70000bc80820806989019020801843e6f000f658176c003c08001670f798c80721b28980056082edff00047c80d208001750fee28801c0292e0001408043f1000868804e08002f53de5b4800c06463c002a0802597015e9080121e01dc01ce0801279003c1082340859aa90001e8832a035d74009c0800aab00662c802208016cf009528801e1773b40066024f90000c0800287005e68800808003371103788046081474f0008ac801405d99400b20801e49098370804a042334004e0d8a40002208007c90183fc805408015b523b9ec800c3d8e3400900801145004ecc80800804d9b0317d4805208004a308008e10030190072,
  0x804813002220804a08033d300261480060800083035140801028e420001e080a2af00120c802a26f5b00042080033702c24480061cd88000ba11153400445c5d2c001608013af0343c880680cd1380022a56384001808000e301a3f480a23d7cd000d87a6ca0012693e97c05780245d4005408004cd005e0c80240800209049934803c080bfcf00014c804c080775f001d4c80140868f710001cc800c036f440034080035f62048480720801639004ed881b80801b23000d1880fc11387000160803d9700075c801293936000021d846c004203302800041e9ff000420302c4008c732fd4002e08263030005b8801a051af4012408006bb00285c8038080160701012480ba3a557801840803e290185d0802ab6613c001e08018d70019e08080080152908a6e08114080316700081880fc08001c101180080821fb684003e08002f90ac4808076,
  0x800a990512b88114230910003208025f7007f1c81420800977171258803e88148c00b2080510b001908802608010e70d118c8016080906d00273080206384100036082c32f00061482ca080026501ba90803c086968001639c57c0018021c8400543528e401f4080410900833c801605a2a0004e06b5a4005c060904001008004cf0542f4800e08000254cab9080040800b296d90f8808408000470837c080184fd5b00042080001f080025725353d038c04a3b4012c08044d701ecc4805202b638000e8fc7ec0040025e84001e080009726f460801808fd30000808005ab0631a0807c08140530039d880e408001153dea20828a0800515005cec804e0947f00082289434001221df08000609114c00181cac940002a90d08004079fb7800aa09569c00040b37e4005c15d18c0078648c64004049748400d2,
  0x809ebf001a2c8018c7e4f40234251b0401f60800ddb01858880860b21b400100ac6d4006e08007b52a4900805a080195102ed74804e35c5900016080008b080009d057685006e0801039009b78803a0f122400420832b0004a01df5401b00a7ef40052954a080012080ffd9000564801e080402101f5188018097f4d7000018802c0846bb500013080cc0215a80012374e34003a0805bf301ec00802408059210181f8802408012bf0577b080e6080015b080020902e6e50142081c58500042081a603f754000608006a1008188809a0803413002c1c801408002ab027b2c805407927c002a048cb0001e08005811d770c809a080001111b800810e69117c00fe080154304fd38805280c154002c7c3fb40042455fd8005e1efbac00600801f0d05321480a208012c12414e88236125894000608301250008f0806cc93d88006425863000c6080a765000e4c8036,
  0x801597001240804808000d35617108036080037114a044809c124ae400660c8e40000cd521f8001828d0f800100dc36800501e21f8003c083a31b0001c080220cb22c00244f39bc001a080031336bc80803601b8540042030a700018080023b0bd2608010080017502724080720800509229d3480420807361002d78800208004190347448042080065b01ac50801808cf091000020802a0799cc000a01ea98006e24ebe400a803cb3c01780800dd500e5a484b60800eb11b7b30801e080189b00d38c800801fc7c000c247c940028b93c94000608001bb0800419024db100080a07e0000608cb09f00002c8088092437f00003c80327fdd20000c0800bfb0033e88076081e4e5000c6c802008004630118fc80063d6c9000162df834005a080597b02a030800c01a02800da080b43d0001f4809a0800397d39d108030081fbaf0007508014c68818004e,
  0x17ac4c0096086de350000f880100800b8d31c1e8803e03fd54013e2bd1700036055bec018689a09800100e6b0801f808001192731c8804e08003c72d963c80a80809b63000da4805a0805123000948834a08013df16dce480ee0823123000288806e080ce21005fd480106783cc000e086f34300002081140800d8102cb58803a6482f4000c14eadc000e0d3510000c088b9df000118800c082c10b0004a08030111ac0009a0802cef063744804e080055105bd70800c01c938002c02a40000220dbb94005609f91000345fef3800020806467001024802a3a93100072112364011808023b101ef0c833609fab0000e02329c04d2a5927000600801517108570801e080178d00dc74803208046cf0072d0800608032a7008b4c8022080064d0074a080a4080009725c708805408017d50035b08028080386f064fe080068ed52c005c08910f3000064804e,
  0x927f7001f208004554ed2a480cc0801d2100186483ae080033d030f3882d0573608002208062e900048c80208742f4004608000e304f9988008082a4990003b8800a08023590369e480060c7e780012085d1eb0000cc800c2b845c004e080127910f380803e0832e6d0000a4802808004d52cd45c8008080ef450012bc800a3b03700006283614000208001f700e3808046080001f08002e30a38cd0066b465e800420800af30016a4800c4162d4004806b31c00f80800a6f6fc9948030890534002808086d10036cc801808048cd000b4c806c080e0530005648032dc0a500004080023324eb9880f001bf780054080384b00192080fc04e5e8036e08033f100529c818c25309400d209413001327b08cc00c0080391d0007fc800a731d7800420832a53000774802a08009eb5bb30080180ab8d000087350400058080008330fcf0801e08006070d11b480180802e3905f9948008,
  0x41c64002c2c2024000a080009508001b10233d1001206f75c000c24fa74005a08016af1f698080600801e0b01fbc0800c0802ac50009d880540808af1002a00806008000bf0173408002080b8b700021480300801c81031fc4802808011e7405dbc80a201b3a8000c080020b09ff90801e08038530009e48068080003508001391d06cd00101a28fc00140816ab1000b6c80720806377000a4880ac080040900816080c608002599cc48c803c080017f08001cf0721a5002c0c9fbc007e08004cd01a76880240803631086000804c01e7f8069008003fd2bfdb881da329eec0014094384004008003fb2be50480320801795003e4880101c50a80024080048b064e60800c2159880032080dc6f00392c802a0800527019f10804e08027e300b92c8006122d68004621f954000c08003ad39a47c807a08024af000850804808009ada22680806c0801445227a08800c0807e910007f0803c080147504523880a02785c800b0086764900011880b4,
  0x800c8907b03c805cb0abbc00122d6bf00040080281b03d7d080300800b6504eb108062ca5ca4004208008590913b8808a084a70b00005c801e0b5ba2f000008801604b2ac003608000c50184e0807a121cf4003ca02b5c05e00801357027a5c813a080017501514081a842c27000de1dcfc400240800fbb039d1480080801b9d00e0a480160800223043ad080201cdc50002810fe600050080089b010d008058152250002c0800e87142598801c0e5d4000980801613015670801e08ea88300005c804eb7de08001e0804e1d00223c801205fca800280802627104b6880022c44b4001c03339c00360575a000182a57900014236e18001e1605340024b354bc001e08b876f00009881980c5ea800061beabc00420803d9d00564881aa415fdc01022ee97005040c1c58001c0812ed1002df0800c02aa68007e,
  0x199bf0003040617000060802383017b4480240805c75006054801208012470ee4e8800e0c65b40064080013701026c8012080026b0179d0802a080327500e85c80260800c890048d08076080074f05fcc4800612edd80030080139300d1b880da08a37c01748b2ac4008e0a8ae006080832ecd000610801e0e65840016664248002a0800b47015ce480440232e400344a5e24007a0815e21000890801008002090c3870810408009070021988054080078d0c00e080580801625012a50802008027370026f0802e88a34c000208008217a39f08016083358d0000fc803808006ad03198480640800cfb04c3748018080085f001c448090080ecf500126c8060080010700dc2c8042080025900c9188002127cac0084035c5c00dc01be94059a091020002060e5a0017e0e1ef4008a18000050800095705811400207dfe40006021f4000840800a5703eeb8802208521230000cc8054,
  0x8000353366c0802a0802c93039ce4804408001fd0334b4808203ab60006c0801ba7000828800c095b50002c080f8cb000958803c0801af30767e0801216bf64006c0801eef00152c8076027eb8001a21f7e401021f3b80029a02552c04a20800b5758d8c880680800137080015b2721e900ac1555e0000e68e5bc00046f0ce4000c080011501d9ac8002087ebb3000020804c09d7b8004a0a583c0016081f42100193880260800db7002a7c804c099ae2b00000c803c08003b30429cc802a0801b05021b88810e080004708000c50c330d003e0800d0f07900080100802db500222080180873fe500009080060802f11006f9c8098cd96b40018098bf40090080ab05006f74805a0802b3f004450880e0800265007b84800e37cbf8004208eba39000014801608000493779e88002080150b0f7484800a15a2f00030356490003e0800b3f4bbecc801e45fb3800a802193800f60800cf10021448016,
  0x8000832c4b0080225e8eac008608f95e900001080e808002810a1ca0812613cb9c001e08000a701af28803e032884006608008f90025908042a391cc03c60800c2f7cde0080ba080631d025094803c3ee25c0004080f35f0002c4804e48b790003c08f8c6b000048811a04e81c006808008cb1e947c804008071e1000e7c805008db27100001c8084080cbdd001124807c6323ac001e08041bf00940880420b742c001a080016f00a1e08028080011908003ad032af100021c85fc000a08086d7001218801208105cd00155480140c2b3c0030078c74006404e7bc002a08000b30c61b08050049070007608cb8c001a03e0b0005e0816543000504833e080961f003448808409fbf00184080684b0066d8807a08000b30394f481ce090624100005881604b7c9800540b4b700048100001151b3a080540800581044148802c08012cd0018e0801008006a1017d00803607041c002a,
  0x80095500e214806c08e17bd00003c80680e7b8402ac06d61c01320801541063ec880281a01d800060233ac0066a4a690000c0801a3501027880260837ffd000134801e0802173002630801c2ae0b80018080004f08000c504b55900362a9d5c0018027e0400d208055b7003c488008080cf07000118805e0801a3f0092dc80120c4d580060080023320b0c88020146888003c05b22000662e1e4c005815318c02940c572400aa0800dff36c388857a04c53c002070bdac00100800065080026911745d0048043bcc00060bc178000c0800a8b1b44a080f808014b109005080545a8ee8000c080813b0066b0805805418000324b30040030082dae700026c800408003b304ad8480a890e004002a080033703099080320801181047d34805a083ab5900008880240800551097e50805a09f59c01060806a7b004c5080984862c0005e5c67fc0182,
  0x11db60004c0800abd0235c8803c0800029095970801e2d6aa40044b725c400de03cd7002c80800bfb010b00809808006bb006cb0802e080745d004344801e02fb98002abdba6c005caec9bc0088080006d1587cc82dc0813b29000aec8002080013d08001670283a1002e03215400020205000006acb10400180822913000b14803412648c0038076cdc00784209140046081f0930000f080b6db0584004c080013d0d1a0c82b208001330104e88162080b46500096c8002b1c7c00006d15ccc0034080349100e9f480123fa81800c208019ed09f0a4809a08034e10175b0807a0800d130226dc80160800599013350801a61af8400483a645c0030198c7400460800529012960802c0319d800480800e7519017880280800239013ba880742f8000007897d33000b4108308010e800e6c03240294a4006a6234f0002a,
  0x8000d3013180801614e704001e08009e302a468807808001eb546078820c0802e5b00bdd083b2080c5a7001f2c82649eb23c002a0803067006330803c0283c8002c085205500004080103ed720005013e800001e0323ec004eb0771800060cb30c000c080059f0924148082221a000018274ef0003008bb5d30000908050082354f000b50808227459c0050039c340010080058f03ff9c80020800fbb008278805a2cdb0c000c0800935009b8480300207ec0072c18ef800d066db48000808db0800ae081385f00074c819005cf7c01a007600c04ae0800b6f41e2f0800e0800af10325c4800c79b2d4001e080007fd38640804c099a980020080659300ba58802a0821817000374802e0830abd000348801e08043ed0034bc80120454f800ea035cc4004205d78000020329ec00462f1750000e0800c5b00f19c805a,
  0x1dbbf40028d4fcc400320800fa30e35308016080004f0340748030084553500038480e40800af10067bc80560867bcd0000d08082080413502966481220800463040e88807609dc8c00c0373a940012876e880030082668008607658c004c0f05dc014a0c28800008470cb00040080982f000b1080b008015c5049cd0800cb62ee800720807f3d00e08c808a080030507c480804e08007db732db4805207a340057008022ed1377608018080013705f490803e25c45c009a08001390800527017281009208ad4bf00006480460804a6b044f70801408058c70005c8801c08006410439508002080139f001c34801e54e4d0004808037df029c6080120802a55020fe4800c7199bc002408028d50005bc80ae3502c0008ec392c40026080bdbb003968802a0aaa04008a08009891bc170807e0804c570003648022cc075001ac080039700d9a880480a02b8b000008801208060cd00044c8012,
  0x80015b080078b00b28d006e0801cf9000c4080ba0802dd30046f48054025c3c0046a4e788007a133bf4013009c46e900000c81e001eb34003c080260f01182c80140808b130038b4804029628c000209ce200028080577d00207080385d3d60005e04f044011408024d9000d5c81d602b07000280774c0004808007d3003ab080486b54a001fe0988f6300000c808008001f711c504803c08090c500164c808a65ae78003a474cfc001a4069f0001214b1fc000a08c0dcf000048800808ac65d00002880040800283009ae08042053a84000e0800ab50f3c8080300801697010d20801c0805a4d001428803c2a8af0006e032dac006c0884bdb00001c80dc080146b02028c81b27b9a60033687da8c004208001af1024d080040804fd900b7d8805008006d90048b880880801a230380b8800e03e58400100801d7104a574804808026f50039248012080007f05c4188032,
  0x2ad0d8001c0813c790031b0802602531c002e081432900028880182cb5a8003c0800d87009cc080240484980072080003508000bf4afa55000c027eac008008a021d0000c4804208040df010e5884de08a3b3500003c82f6080028114d290802238022c000c0809b510001ec801e0800223018a988032080696b00f7ac8012080e5cf00067080660806f2f0182b481f0069dd4000819f214000a088bebf00012080900802b13009b408014035888001e18bf5400060296f0002208063d900a224803c8c7894005009820c001e387268004601dacc00420c6288008424d56000080b389000be0b54c4023611f85800580ecc880006684594003e101e9000660b38c403dc03456c002608007e17786a08004122d180048080782b0002e8801408007510ec62080ea9454b4008e080059f02823080180816a590008408012,
  0x80092b004edc8028080011b11f0f4801e080933d0035d0803c08006fd0030a8818e0369d4028c1b23c4024c0806c9700021c80440c44840070080015d0a0014801241ed40001a08009ad02c8c4804008cbbdf00002480740813205001eec80423f17e0004606804c001e07db68003c0802f5700a32080500801807002bc0801e080040f03730c8058080177b016ee4800e9ca6b800a208000df08000e325324d00360818d57002678807210cc84005a034f1000940803775005208804808006551138688044b3d850021a0802cb3023b5c805c0813559001cfc8546080028708002ef0114690082080024111bd04803008046a9002a0c80020803109028eb080643f8bf8005a0809f91002a6c804408209c00100801f0100483c803011e5b40042280608010a9559e40010777dec0062053170001e086db530001c48070087a30300003c801e1025e8000e080873500238480420247480048,
  0x8886000540801bf701c5a8809c08009d9332ac0811a09f804000208444d7000068800604a7f4002a08080e7000608809c080f94f00079081f80800dfd2dd2808232082e6090002f480062bbe70000e0802f090060dc80222489d00054080b2bd0008588236047d64019c08002570061bc80da8c0630000c05caf800520801843000a2c8012081574f0000f08014080dd7d0060b8801e367c3400300800805049aec800a08155d7001ae880ec081278b000d60806a78ddf4000c9ec8a4003e48f658010c420d200224080546d000e38823a0f30ac00841600dc001c0818011000e4c803c1f7dcc00260336e00004080008b073db88006401afc00204c336c00341b79a400300800aab02f63480720801f7502dea083026b77fc00220800d55165d08806e080095500658c8016086790002c24eb2800120811f7d000124801e024aa8001e,
  0xa7bcc4006a080079d2bdd60803c211d5800860809589001f0c84e60800581006f5080ae0ed37c001c0803805000bf4800c1bfc0c002608001f727b2a88012080043f006314800a01dca0000c8e177800480801dd70054188024028890002a0800ddb43af94802a080a1290019f8803c080022307a730800208004a308004fd00b35d00220803afd04c0f8801e0eeb6c001a08007090e063883c601c82c007608032cb07f92080a2207dbc0054bf3c34002c6144ec00900803f7900565c8070085cd4004e0801b2f004c80809808002dd0070f083c4080033d059b3880143bd0a0000c0800185021ea8801e3faf340018342d0c001cc19e0c000802d0dc003a08000351fef60800c12c348001208000b501b8ac8020085759500017c801c17ca9c005408002f5281484800c0801c1304b51c809c756b4c003008005a70800647003ec500840809a7f000a8c8050262c6c0046,
  0x1f4c64005c080010d023104800a58bd08002603ce440016619a40002cc5d428001c01a43000080803d6f0334a08040080015d080029509c061000602ec5c003e0848bef0000f880101f57f80014675130003c0814243001418802208013bb0110f480c60260e8000c080dc6100039080480801fb50016e0805a61fee4009c0800d8d002b5c8048080448f007fa48146522c2800225beeac027c084beb9000234800c080051706c624809608009715e21f88020085734d000038800604bcec0006080092f08d200801015fea0006e080017b00b02c8054080eb6f003adc80d008000e32f289c8008120994005e81fbd00012080e37700060c80480800e27002ff480c208357bf0005f8801608003d103a3a4802004f39c000c080f2bd002ac480880dde1401700412040282080b867000140808e080004311f40c80120800101240900807241f2d400081021ac000c,
  0x800dc720d7c8800e081d66f0000bc825e08017f5000d90811e08000a30bca848050119a2c001237a0b0004c098838001e08005d100c92480560c0df000120fec440004a9a49c0026189908005210adcc00023b8270002208053db008b5c800608039bf00a86080560849f400349e2fa401ca08028db026cc88348084e1801cc08438f10000f080540317580006021ffc004a13ca380028bb2738001a08007510098e480cc61d38c0216080037100bc008072c447a4002e08001339bbd40800e08123bf0006d4802a370090000a474174000e080a5a3009e60800a089f6bf0000e480380800fd3237cbc800a2f821800300804111001e48807e0800427080acc80060d09e000961016f402e208002b303333080421ffe240506096e8b300002080100800151080033d019c8100142756c8000cd18b40001c080349d0007f88102,
  0x17fbec006c02e62c001a0804eb3027850804009271d7000030802409ca24f0000188006080218502a7ec80020802947008e78802408005c90065f080044bdf38001e54e0f4003208655ff00018880100ec59800d4037f00001e0808f69000b2c803401b4ec00c008013d500681c808a09cb721000018808403e7c000321bbc9c008808019c70015cc800808001c908001cd02864d003608004cd0038308286be2edc00de1a2ae800e408022e10054c083200801de100080080b408056b1002998800402907000140815799001e8881600800071101b38807408070910017c080220228cc0032080024b00bc78805a0dd9ec001e082487700021881008b92780066080616f00054c8038dab66c0004080775900e5bc8026080121d00cd78802a08003e5096aac8076046a280044080d9f10062f080dc07093803cc08000435eb78080b4703c0800b617290400dc08006170027848066,
  0x2dfc4003a080e9170003c0800208000bf017f2c804c14bc74013a791090000c08178cd000a48803a082b2950003b4807886304c00260800059080015b0a13d9003c080058f00ae10800408004690098e8801e080b85500015c801a189688001e08006410191a4804e147020002e0348540060080b88500a2e4805c08009a9012cf481b6080247f005d20865e08006114f257c80507f98ec00160800f070015488012ac227c0066080017f080034701741900c01f8eb8006c081234100057080060801093004284808659c8a8004608084cd000234800802ae54000c0807e6b001064803c0aa75c001020cebc0042080729b006318802c1e257000520805c6f01ea8c80266e4aa0001840555000281207e0001a080082900aa9c80289fe5ec00680816d2f00232c802e0e00d00020080caed00023080c60f401c05160800f67001a1883420528a4002e037fc8001e,
  0x1673e80006283884005a05e42800da08368c001208003290109a0808a0b97740018080ce150004f48024bcf65c001e37b9b80004518730009c08112eb0024d880200895eff00002882dc08004270045e08256080645d004c2c8170222454004008004cd5be24c803e0800b51011b2880580802983016b1880020d22b400760801f01052308801e0800209080026b016105003c036b34005684bf68011e82ef54000807deac001208000df080031d036309000a080170f006144802a08000c704ae8080067df2a4002c04a23400060904725000010801616a3dc003c0811629000a1480e00803103000734808801f64404320800851705df8801802a438000208000c1b6a1fc804612991800bc08003d101ca0080069d903c00460807e670008b8804a08002dd01b35c809c760acc030a0224b8000c080259d09567080500800e950d7350804202de24000c,
  0x1becc00340806fa3017184807a04e448001892bf1800167bb9ac00660801c130e007080300803571019410802a02dc9c000808c0a8d00008c801c080025f01491c806e0ad0059000008802208001390619d485d20801e4f0d78f080ca0484440018080005308001cd3b9f05004809b58c001e081de81000780801e2f907c00080802bcd00554c800c0808d0b00ac948040080655f0021548042080006108000a30651a90018080098f0023b880ae08009f502910c801a0800ac129b958807208025190069ac807c344bd400960881100134093d8e500002880720d842400120e5d2000480817abf0011b08028048c00003c203ad800322b0a8c003c4697fc00e208007eb010e78c02a0804603025a648060080051700393c8042080c5ef000e70800e44f114002e08009a313d688851c0804ccd000ae0803ec430cc007c04b3e4001a080028108002ab00d2f90004042a50001a4349cc0022,
  0x122e300006080093500332c802a0802bf9012410804608002590ce37c8186080030109f8b881500803f7d01c2a8809c01b5a000080af5d00084080610f00036880300c1dd8001e10865c00340808da7000264802408001b1ad91fc8096080dc3f001770806e1bc4ac002a08066890004a080c60fcdb4007c08020e30052ec800e0806ebf0016008060081742f0005c080120bc2cc007e2e2da0003c08064490003288024100a20005a0f5d4400180800cb9002eac80960816f370010d080780801a3f0063e0802a08019b100251c805a27882800be02574c0020090b87100001c80761c9ad000682a856000780800d4f1e2db082ec1ad70800d4080039708e450800408faf3300001880144cbdc0004606281400e002a5d40198180000b9dc1b4801208002e303c7608046084622500008481be37ef28011e080a795000dd4804e0800f5b01b3c0803e458f6c0078,
  0x802a89001e38807e080154301e79c802a08002390f1e288058087eb8001a7a7f04001e0800185080025f022a69001c08010b10010b08002080681700a72c805e464bb000de080042d012f0c813a085900001008105830001e0804e080103f01c08c8074088322700002c80be36c7e0004e080a8b500033c829a08000a301f41080c205e25c00c407374c00020801edd032500806c0800aab410498809007964801fe082aa570000bc80f60e8420007ec7759c0058d16bd4001408007ed0046cc8094080074500d67480800800e7103c9f4800c0bbb5c0028080074b0c777c8018647d6c000804fe04001c082d22f00030c810e02c7180068080504500342881e4080088358dd30800631eaa4004408005030112dc80100695f400c0080043f11ced4824602c67002c40807b37003e5880440801ab90043c0802808008ef0162308138196e000014080b465002738801804f5b8003c,
  0x19594000d068af6000c8080025912c230803608073f300e564801c08023bf012bac80060896a000480805d1900f870804407775800660804ffd000604805e8fba400014035d0800420800685002a94805a0806efb00136081122af23400b405f70c003808002d700878c80407675d4002c048ca400fa14ac48025408022b700931080461e18fc002c080bf3300919480ac0800a5709ad1c80780800cb90e0c048020129a04008208000df0b9700803e03d1fc002804ec840054357ad4016e080016702a51081da082604500027c81dc0803b2300e80480120802cad0395e080a801dab0000a0861add0000b4800211205800126cefbc0016052b7800a80802aeb0c0738802009a88802e2069974005a08038b70024e0810601ab5c00120809ebd0002d080c608010c106798c80024ee9e0000a0a64dc002c033f4c004e,
  0x800d2d03ea088028087900100007880020801877053b348006344f0800d211bacc06d805c594005802397c00140812ff500061c801e08013690054808048080095f093c108016080026500839480020d12c00028080007108000c1196cb100060802635005fdc802608031ed0008a8800408005fb006d50803e080affd001534803a080025904afa080c60802a6d000c6c8050080e33900015480d610b168003833d538003a87587400507f0a54002201b1800030067b60001201a18400d20800f47040f98801e089f31f0000cc801e1138e0007a080d7bd007ae481f6202800006c0800aa90a624880201f4e5800520800f2900612c80060421f8016a021fc400dc08001eb07ea5c815603150002120821ea500064c802439628c009a080074500a4a0803c0801c4b1ea968802c08001c908004cf007e51000c08031c3007dc8806c0800edb216020806a08002f50800427005d3d0060d8d77c01a6,
  0x805c090029a4801604d628004e0800727d60b3c805a08037f1065298806601d16c009608003c700d41080240277f800b608001df00cf4482a001ec4c0030080227501aaf480ae0806c19004f0081a208c22bb0000248114080337f0076a480a2080001317ddb0808c778378001208137f5000404802a0800655080d40802208ac0090000cc809e08015cd08a940804c0800025cfde1880fc08085a90004b080680801271007ca0802209210c002c6a12fc004208004e10041c0800c080008b08000c102a969000a74bddc00bc08008ef086d6481548d764404560800d8d0010c8818c0800c2f1c0f5080380f0140000c30332800d8566ed8007c08043bd00048080200800e4b2ea24080d20c1dec0018739dfc000465f73c0008052d1400180800481697f648010081193f004d94801e08000431164a88014080f20f000be08070147fc00030a77ba0000205de0c003a0805deb0056b88050,
  0x8000a308000ad022201001409f802f00000880d208005090030dc802408029210357dc800402273400060800acfb8ce78803008090430010f8801a38cbfc00060895749000028803c0800511005140809a08012af00240c81206d8114015601dfa0004e08185e900023480504034fc00760801169177ca88020087dfb1000068801e052cb4007e0802bf300f700801602367c008c080242900062c8018080064d004bec804003fe34000ed24af000ba01eac400280800d7900e37c806891bf9401b03c11d4009cd3a55402b00800209691ac48428051d040024088e07900001c80060a60c0000408059b10005b8802c081a0ff000560809c29d5c800600801915005a98801002f5f80098080065b65f8a8801e08008297b7784801008001eb033eac802a080d3a5006a68800c08003551090b0801e121284002a1365c0006c07e948001e082214700039c802610e320001e,
  0x3378c400040807ef70046ec80667fdfa0000808033a3001190801e3277cc005e20c6e800240849199000390802408000b303a12880180f5b9800180829705000a3880200802dc7000d588004042120006e01b5cc018aa13e5000449a8f08008a5c4f7401864cdaf8027601fe9400ca0800089080064701a299003e0826e9d000b148034080d4f90002ac826608036310027f8802a0800ffd001d74801c08030950062dc802a1245a8002c08006fd42e7e08022b7227400de099a20002a081c90100159c803c19f0ec00120803aeb0004b0800c080ae05000978801217d6e400c0080122936c354808c9241b4004e0203000058084743b0003f0802a2d4074004a135b48014809793a7000018803ec3be040046d49550014417758800864baa5c01900800e9510211480ce6d5080049620058c001430ab1c0016,
  0x801d5d0013b0800c3f5cb8018808001372644e88058d09d8800420804a5700bfac8002080017500cfd080120eda7c00360801025001a008060080572300134080284523700054097a53300001880440800455023140800422eac800060801877007044801401bcc40136080002b08000492f1a9901ca0800859556a7482aa080016106ced0817444935801680502c800020813f69000304802426a28c000413596c00aa1bef300010080240b11d0f080620803509005bfc8096080359b0124c0804812b29001620802a2f00ac3c803a01f668006004dfb8000e082e0ed00019c80101fba74009608001eb1027b080140387f80028032808004808050e300967880ae0800dcd002b14807e58eb7003485c7f60022a0c4d2c01c80800ed524faf4805a08058a3009cb8800a0886be70000b4801e40df58003e088fac002a08003a90158a880180520880042,
  0x91a94000e0801279001390802e08002d700942c805620b838001e043ff400122e2e98007608da30500003c80540800ce30075b4801208006cd08007f7002b510020393610001e080137b0da48c800408274c9000bdc8024129b7c00c231f120009008009f7788440828247da7c0148199404009608007c948ba00805c08086ef000ea880a80808ff900cba8820a0803b810025c48042080900d0099208004020bf8000e1d7494007c073f74001e03e028000c4b1f500056083d47b0002e4801808001cf2cfbc4801c08002e30066b4805608079ff0183108016a93314003001d124009808008f9005e9c8022080cd31002f1080500997bab00001080460800eb903054c804a2f95f000161290e400e0024ebc004208000170800107248601003c03ab88071434ace000580800fd909baf080120803bb90217d4809606546000069ceacc007404ea3400be,
  0xcbb9680032080524b000364808e0808f23000198801e0451bc00441dbdbc000c080029308003c7018ced00041d6a840068031d0c00763b27e8001208003b312bfac8032080491f02f2408004349cc80002c37a14018c0f6b6c002a080b0b1002678800a75adf4006eb982f80016095e0db00000c8056080586f00af00800c080016f023a08818c08003010c61f0816c357a68019880b4e8004408016af004dc080e208001df00ae84834808063410005f480384dfd6400181ad7b4004c0803c4f011db4805a0803e0900a50080440803749000ad8803c0800029080004f2c140100361ae414001008009d9004494803e08000a703a3b88004d5bc10000e430b6400900802f4b000efc805a080147500110080240870871000188808e08016f705c364808a637c6802a0080090500ade8807a080373f00382480060806e930009f88196b8775402482a1c8400a20800565004b2880ee,
  0x8000f1080064902938d000c080094f006acc801e0801f4b004970803a08004fd0043ec807e02568000560fd55c0154080b40d000564804e145170014008000e501b77080f6570d3400760803067001758806e08004b1047abc80ca0802417009a08802608008bf002bf4801cdc431c000808cc1e700002c80422eeb50001c1d929800240bb83000c0080314302d4b080f802bc4003c60800c310018ac80120808357000a90804681ec040006baac080014080153700fc50800a0800a610072848006080158303dd708024080049d0dba38801408011c308264080545705c8002808115a900055880720201e40024080509f001ddc805018c544001c0800b2910f9d4800808119e7001054802801e47400209aef7401420895a9100006080e40297a80014080a37900b330802e50097c0042020c700144087a9dd0001088308258c98025eb06ef400543f30740076,
  0x2459c8001258cabc000408077f300408c802a1ac7480012813d2c000208004eb030730803c0c800800181c2ad800b8080017b0125b881be08063eb00efbc86a60808dad000a5080120814927002514802a2207b80002034f3c002a036820000a08007450c6774803002834400240815145000ef480200806887000d8480520800a9900fc00807408019ab005b588028072c7800204251f80034125be0001e024e7c0008079cac004885d36c00120800cf731e52080300805ea5015940811a16c9fc0040080025700dd1c80d2058e480104080103d004fa080061776f4003608002d7030578807e1209bc001e080002508000970660d10078524540010c081b9c100067885ae08223a50000c480523674e8001e08034d300a07480420800907077358801e69bd24004e285090000c170d18006e3bbb04004e080a17d00ae80801e,
  0x80061700c4bc8042530ca000500800e6b0076c08004080040f01f008803c38ea400018082952b0001b080740b242c500000880e4080163d002e6080580800b292870d080080cc16000601e0ee0002e59de7c003c08002594560b480300bf40c01c8082ae8f000a7484ac01df24014408423c01e0085bbbf00019c801c0802cb3001134800c08013f90833ac802c080035502897c800c0800751003dcc801c08000e5012edc80201cbbb4003451f15c00fc0800bfb026004806208018490165e08012811ab4001608012fd16e39080061520c4001a080094946a6f0800402d828007a073dfc009408004cf00aa04817616da80012abc34b4039808081530006f481fe03e30000d22ed8940016080064101d430801a0800e2703a774808e08000b5023820803608019a3001dac801808005bf0036cc80903e496c004e08cc4fd00007880983fb87800240803a2b000dd0800c,
  0xcb722001000800359004e6080060804e950069e4800801c72c002e0804429003528800e0800e4b005d4c808a07a0a80046080028108004a30122dd016203b92801b208e71e700005c81248bd18400ae0cbd6000d8bcff70008001c5b0001e0826a13000c74802a07a6200018088782100013080cc99b548006a0565bc001a08012d116b6b0810296949c014a0800a8b014f38807c0801357015b4080420fbeec0032b1af880052d4d56400200806c8f001334809c0801d5300202480701260240018b39c7c00420803dc1005c58802088f73800284669f8006008005db03d008803208dcbc000c43b46c00fa08001b708001cd021d69002c08001390439708210080178d0046d0837808000c1080010d21890101420e53a400260862c1100023080b820064001dc08508330002a880820c231c002003d2f40024080a1ad00020c8010080fc79000234803c,
  0x813c150001b0801208068590003848062083c93500044880ae02f41400be9c7650013411e1f803700b290803c20802983020a7c800a08127bd000db0805c71a80800100807901002508802608004094ce8548046b86da0000c080002908002f521c619000e0807c9300021480460802f7509d020806c36c258009e0802f4100a154801e0225b000160802d49007adc805608915800163e8d3400080e587c00880275f400ae080015b0b6610801a0335bc000aa9e2b80102080024100686480200802e33005e1c80a625ae680072094b589000024804a08021e50028c0831819433001bc5f8108001e2a554c000a2702e8007e080183b19bb9480140803d8500247c81180813c5d001dc48014081af5f000e9c8004080d2c70008dc803604e6a8003c08001913943208018080185504c1708024023ec8007e08005990035c4803001dbec010e5b6a1000c8,
  0x959d680028080006708000b303c529003e04f75c0088027ef400200801c8b0042f4800408002b3137c7c80500800d4f2789d4801c0815ac3000684801e080001708000ad0b5b01001a08128a50002548016080015b0587a080080806c31000250802e0a6cbc00320800209156130801e0801af319e134804c088a4a500003c8030080006d105534802a080e3e1000258803c08094e1006f9080720802e07016f7480c608689b7000120801a080068308801c807c01c13400ce1551b802ca1721ec052004c7c400683b7bb4007c063bf4001208027c5003138800e08ed4f100001c804c67d00400260800cb91c8fc8804801e398002a0ffc5c003086a22c003a080094902f5e0804808000b508001cf0a9651003608069df00312c803208002e70764c0802208029d702c064800e0800e2f0a4b60802408003ad08003cb008949007808000ef02ace88070022a8800620a002400a006b0ac00980800de7020ef480460f9a38000c,
  0x65f8980174080607900051080420801b250208148012766cf8000273585c003c081579700044c81a808b6ec00440806ae100057480240800c831a8f34800603970000240390f80082081895f00119480860804459000f688042080010d08521480840384f401c0044fac037a10cb88010c0faad0003c02ad68000cb87400005a0337d4000e0c0550001e080f7cf004e9480ee06af980006081b48700042c802c080041900377c805a08004a30f800080760852b400620803af3022df0803408038410009d880123cc18c0272080408700ae2080e20805323035304801808008f50023ac80680805c2f0004fc801608000492890b08002080051101dcfc803a0846a59000168806606f96c002409f7d4002c0b065c04305237f4006208003370667b8802a71774c004e01b8a8001615bb4400749e3f2c010e08011e71ec6e88348,
  0xfa828010008c15e500007882d86fccf8006a082f67700066c822434bcec00521d9e6801040941e75000010814e0420fc002401ea4401b60800ce30018c08024081fd770000d8803c080009d053580800c08000bf34c3088014080079d03f5c0800c0800b6f002ac88028a0b8e8002602f47c00840800cb50f0fa48048d92bd4004208004bd1144f0809a08002cf080040f007c5d0038089c74000c08003fd0212e48024949a3c026e08003f1cf7470810e0802a01000bf480669053e8005c0c5b90015c08012df0366f880eeb336ac000808594e500005c801608010b13d0fe0800e0822c75000524806051d8bc000c0cc514001e080ab19002ef0803008021c113d8f082743da4a801be0a4ffc003c08003fb009c44801c4b24240006248670003808140000100848a00014bcd6f8001e0814629002d8c8004080059579115480860563980298,
  0x85235700035880405ed0b8000e704c74002a0807669015038804c0805921004470807a08246a7000784822608007db0c80d0802a08009a9002ed480080952ac0012080047f008a9880c64cf62400360827c070001108010080036d633ed08038042580005407f3d8000614563c009408001b108001d30109d5000808005f30b39d4803a9ead20001e16556400180f2dfc002608004eb0c40b8805805b96803f207c42401f6080010f00d54880206ef6d800460da6ac000646f59000b008014bd0095908076080014b1ee634802a080f7790029108090211d70010e080027703819c8050081db210000c480606193ac005a0801f8502e8e0802402faf8001c5c7360000c083af6d000708802023b408004c09b6d00066080074b3add9c808c0892195000064803a08000df08006fd01e04900244a45d0003208738c0006103f60008a0824faf00034c8042,
  0x7f09cc00ac080041b091b2480628aef80000a0800a610042cc80480800dcd04c08c80960802fed00bbb080b60802e190009f4809c08bd6c008e0800e1d04b210803e09949c00040800b8d019dc48020080c65900206c80ea086add700003880b202af54000256d8b000a0080800f001350802407b6d8000208000fb08005ab023055006c01d984011808000e902b494835c0c5b3400403ccce400f80800a63007f0480c4027a14001408062d7000ae480a60803ae100382880800a9f58000c04b92000042bc18800141a75300018330740001c08003f500ac08801208566ef00008481aa080017b08001a5106051024c090c451000018800c0a3260000e4351f400049121ec001a0802e07000ba8809c080b62f000310805a0808ee7004b04807c09579f100000c809208099af001d008072080085f008f3c839a0801b8311f7d881f808000e3051708800808930c7000068802408099fb0002208024,
  0x802b33003c84802a08000a7080028d03a021003e0803ffd0007b4801c080043f00dc14800e01c1900076176cdc01ce08002a112f73881b608002d701b6cc832a0800c6d09c168800882d40800720adb54003c0fb56c001c0887b3500002480380c6d24001e3a5388004c5dcf60003808016db0331d08004080022d019bd8800e031aa4001e054cd000880800061069fc080740803f0b027a88800c04bac0001208075fb00710c804e35a280008208041ab0217ec8038080725500045480240810ed9001234807208000ad3745a08030081d63300098080523371940032063c580078085b1c90000f8804e08214c900151c80301d93a4004e1180700054080006506d168802808003b900bf588092b9d58c009c0804219000ca4802e080011b08005fb0111c100322e660c001c03c09c00601f8edc007ecbfb3803c80800647005af88084080118d027010803a08019a904db148020,
  0x23730002a67cd1c00b604b8f0005408003f136efd8819608079ab0033e4803c0809c7f002e148032080155f006c40804208006830071d4800c080235100929c800a026a30002a029d0c00420802923003c7880860bd46400240800c3131b3ac80fa0800223c76d70810e091e9c00b408c4ded00003c80aa1a31c800301e650800881c7bf8001201c4f400bc0800e21003afc81260800aa9001b40824c12134800c610c9e4004808cebe700004480420549c8009a08000fb04b84c802a11ce8000ba08004cf007d64804a08027550036c8805e0801db7003954800c2ff4cc00d426a01c0010260ea4012e08006530101808228080096b0a38d0804609eb2c000220296000221ba98c001a080007f04a5e8800a08068450002dc803c0800a75011b8c802688cdb0009408000475a2b988014080094395f60080582cee9002a80802f7d0074008046,
  0x44c280007808009231428f081d010cb70001c0266b801dc080e755005e00829806ce70004808001150f5c408042080035b008fac80088c676400a60861cd500012080248f9b980078080a1fb00025880020236b4005a9ffc50000608002cf012de48042080021d01c9a08058871ad00050034cd0002a08007c900349c80b20210d8008c172c40002e080059500fbac801417d2e4001608004c7019d70802008005cbb36990813651d3ec02f00800f67000f4480ba08005ad002e9080282001c0003e32d004001208000e301a860800c08229670000b8804e080166d010d7480b283a64800b408001df08004cd007b6100060810b5b001fec80240349a40072615258022408f908500002080300800427003ac0801e0802653002a4480460369480014659e10007c08049ab002f88808a0498fc00380815c1300258480340bee24000864d66c0016,
  0x80644901f9dc8148080120d00363c8020080033552bb24800a080003d080005306e911005074f630005208009050086dc81a0099374016e277bb0021c11a4a801c8080122301ddf8801c1a7db0001408070cf0028d8800408a1e00030080add1003fc0800e0802d070005a4804e080d8290017c880580802b6d062a4880c60803e570142d4811408003fb0251c48074332f0c002a2a2af80012123cd4001652e288004207b2ac003c0802ba9000984803e0800c07003b6081240801e0b19492881680823b2d0000a88170080283f003638801c0dd43001f4080010f013eb88100080059335ea28804201bfe400f20800779046de08010081af8d001c80800e080add50067c4802a01a8300006ddc00c00040807a9f0046bc802c4eb15c0052080006508000bf18f601004e080051701ee1c80020348a000e40804dc90252f8802e6e6fdc015802c194000c083268d00058c80be08011051432c8803c,
  0x1fdf80012236f3c00520803f370040e0802c08018670020988034080046910fc20800e01c85c002e08014d500fca8806e08004451415a480041c63d4004e0800a7f05023880081f4398005208e241500006c802a08004430182a08248080276d006d90817408011fb00f4d8800410f92000120d75a4003c080055d19f854800c08088a50007d4801208001370800409012769000c080999b001890804208000c73277ec81620800bf562d258806894412800180802b99003b68802408155290000e0800a0c8004004a080b1dd000a4880640d81b000aa08272c011e080268306e8e081eedc947400100801d690019d480420df6e0003c0800cb30a8018815c37b990001a0802a0102ae3c8178080205f001254818c080559703465c80260800b7b002038800aba5a9c003e0804ee90011f880127f569400180c46def0000048010080030500a50c80ce0462e80064c4cec0001a082362300116c803c,
  0x1e5998002e187374005c0338bc0034080276b01cb0c80ea08374f9000648821694581c00480801849000c24803c09601cb00000c804208017cb03a3e08072080def1002244808a02dd08002a08008a575d38c81e0082ca950000e482660800943012f38807808018eb001c28804c14e140001808000b303765080320821385000c8c803c080e875001e4480040aec9c01a408000bf08001510516fd008c08005c900c95c800c08005e7363ac48036041ea800ac39099000a40800fd90800f88006081a50100026c81a85cbe3c0018080064102d594801a0800c0b0bfb1880120513ac002a081310004008000bf08001eb03f991000208030c7000fdc80520850d770002e883b6026dbc0016029490001a08082c7010d24804008147e30008f4807e03d6800096207eac003208000ad0d70f0801203231400400800b9b001794804e01d97000301bc630001408511f10001788024080061709c26083fc,
  0x3cec800e408003b901ccf08270179a7000400f17d0000c0d4d78007808001070291a8805c025d30022e16b4940144a53224008208000c1117e88801208042f1000354804e080008932df48801294644c000c0800fd9060c0c808a08000df039df881dc29b840003a0800fd1036ec480260800a1f51b80080ac0818aff000fd880120b9d0c005a08024af04a79080300801f91001ad0801a7ab6b400100a3e6c0008080202700e5b4801ed8bd100004079d58003e23aacc013e0800cfb05fe90844a0809bf900044c82a60800bb9001b508016080006dd77bac804401ffdc005a08000b3117f6880160800d8703e5bc803008001b18b458c801a081ca7b00050880281f6998004435ff5000f60c0b4db000004800607c298006408004930049508024082d1b1000258800c0ab0300042185ff400360218a0001a08023270008248040745f440002,
  0x8043cf0004388020357ef8005808001d3080024b02cad90030084aa6b0001c8801e08004ff500db4801e0801e1309888080c208002ef080048b012dc5024408069c1001d948012080c7390004b0800208003d1106304827403fbc40084023c7c013e1942e000140801d410708c8801601a9f4000208010af41f6d8803c5189b000360890bd500004c80fc38d9d4006408008c300d23c800808074e100ac3c80160802acd00ca08803c0800d8109a8308012081ed210000fc800208187070000c88012062ca4005a072f7000ca09efac00d4020cfc00460807d1d00c1c880d80a8bb801b008059890117d882a00f5bf8025a23bd8400223d2120000208001b1080021d031575004608004cfcfff30806e06537400040800e9b01e59480f608001c91edd408002080e095001304806c0802ec300530c80cc05fa94003006c2fc007608002ab14af00805c0802ee700e2a8802e0ea2ac002007b304002a,
  0x80357b030e1c83a4bc3d7c000c0802ed300423480b40803a31000f34800a08087470001c88006080e67500012c800845119c0040241c14002a03d818001e06f5340012b3c508003808029c3000cb8800408000132730c0800c08018c10013c880140232000006030e44000a0800fa1192120801804389000080804f850009e0801208000a7080088301f57d00360818f110001308102216994001e0809539000250804c0803d33043548800e117d34002808001b74db7ac81a6032a800204080006d1eb2e884c2bfb1740016083f39b000078801408227a70006e0803a068bd4001a0a6ad8001e089b44d00009480540801087018eec8048081bfd90003d4806c04f9cc002e10da3000300f72f000248d43f8004808002dd0088688050037528001622b7d4003c0802f110038ac802a238080002408018b31704a880360816ac30000cc8024085dc4f00012c801e,
  0x841ea30001248058080467f04392c8012ce7780003e081467b0029cc80220801387243840800802f75000104cfe30001a08010bb03d334802e0348000012081a42b0008c48024020f640024084058900003c801402015c0012bc290000960803833000844801608005bf04990880660802a9d0007a4807886f10c006e073bb00088080f2db00120081e00805f990075c080ce05be44024a080509f0069f0826c08001330ab838800c0808e7f00752080a208ee1c0096080268100a51080c4d94dd800022b77ac0046038a7800500804bb5000f88800c0385a00072131c7400540800fd9012ab4801c08030ef02ea7c80660b90d0004808002931d1cc08018676cb000a20ebe24004a08fb48001c0800509633780801e0809401000e3480500a6ba4003a08021b30847b0805008001370109f0804801a200009408926bd000078804e04406405ac,
  0x82d4c300045480be0d6cb0001a09013c001816b46400280800c91236a0c80180278040014081e559000824807ece3188003c0809dc3000a308036080958f00040c802208063ef000240806e08b814008e08005cf620dd8853c0804f2d0318b08186230c24003a0521100008080ddab0001408004080092f006078805602cf7400165f6b20010a06029c000a1941d8002a08010a5001d4c803e06aef801f008d91f9000018803e02c074005e08001193157508036051294002ac1089000020b9736d000004802404c9c4005461bba4000a0257e8002608083d7000ab4807808000592298a4800a03766800f00804fa5015d3881c408046a90461b08300080002f0ba590805208002b327b1fc80600800fd3070b9c801429060c0024079b8c005808008591bf02484340800fa10b6adc8060023c2c004603f2e800569fee6c000c,
  0x8033fd005190801209ad6400323be0b8000c03d6d0002a0ae71c001e1d08c0003a08a5c9b00003c8014082c5f7000514803c03fdcc00366a97c0007e0565f4000a4a94300002080064901456c801e080661d00a5d0806c0800b9900165880820801b4701154480fe720ae8011407b89002ac166918016c4b4a4000780aa67000320b971cf0000048040084edc005c08121570009bc800608019fd075788804e02a0c40034080a17500021c803216e2c0002808006531db7d0801e080074f015cfc80180806421000ccc8062080203302434080a629ad44000608004eb44962880681cf568004c091f80019e4390bc011a080002f080010f069c3103d40803463003b3880300808041016f7880420800313019cac80300800e5d19e83c8016080028308003a10166f900260814ae900061c802e08001010bac90802008016af01261080fa0375b4010e08002e31af400804a,
  0x92423100003c80e00801e89002d5c819831a1740006080007f1e1970800608013af01073c80820b2380006c0ae6a8000c040e30001ab48f0c0028084f5890000b480180800241009e9482c408003010a0d7c81321b55b0004808000ad08007cd01cb61002008000df4069a08042346fb4007008001b104ea5c808a080011501513880de216d4400c0023f4c038a63c708001a6229e4000a719190000608020ff02691c80020804c2d000b00805a118144001e080462501ec1080300831b8f000050800c08003b900dcd8801208453f70000dc805a37b040007c305298002c08003559b149080b40801ef7046b08843c0805747004ef08026092d74008a09bf05b000010806a3000003c7537480320801139002518800401dd90002008201d700019080281955a0002a08004550aee7c804808004490873e481aa950358008445c4e001140801e07045af8802c0801319005ce08058,
  0xe23b000140801ac9002dc8800a080092b024a2c80260668a80010091a8800720800bdd002ff48024048c8400380c7eac0012397778001808000ef08001f300f689003a1bd6a401980800acf136d0482720802ba50011f082ce08038c50062dc8062085affd00005080a808002bd061600814e080e4c7001884807e0803161003858803c081c489001410800c1ff8d8000808000c50698d880840346c0000a083b2ed0001a4803ea0e5f000841be3980004c7a46000420802231040b548024100be4003e080729b000338801e0800d03015efc80522c7c1800087f3f4801ba080049d080098f003a1500c6080006b08002410fcf7900120800779003e9480140f1b440094ad169c00e607e6b802bc080035b080037101155100202ccb3000ee082510500060c816a080042d00dac081d84df370002008004cd0065f080220871c8d0000248018080daf5000174800c080431f00207c802603d4f80076,
  0x8001e723c6e880301d0ef8000608006d903b904807e08006a3003840813a08009fd00d09c809a08001d3080029500bc29004a0c548c03d00800d850023ac83b6556bc8003cacf8800006080701f01c7e4804c089a2d30000b4803c06516c000e080095f9fcda880400800c9d0ca93880020808d85007e2c802808002230084e4802c05588c00d0080019901790480060814d37000d50800e08051b90010c48046080e1fd0008b8808a080368b006d74801e080026bb3ac1880143a6c9000d0080017500aef0802c08019a91dc3188066066754001e08047cb0008b0819ec84b5c032e08043e700de78808c08004d5029f20800a37c86c003c08000a3063474805a0800eed139920800c01e1f800387ab2280028080591b00b388804408000e301880080186ed470001e7c551402ce01abf8003608ce8c001a0800bb71ac4f881da080b579000b14800a06d3500018041e200018064e900030,
  0x800565013e7885ac6d299000ec086d301000028800408026c30f603080500803d790475f0803a1514c4005a12cb58005008021fb0029c8802a08001a55be8a48090c72a3c000c084aa7700017c800c05e0e4005a0806e17003d3080a80806f9b00050081ae125e44005c080aa3900037c80061344e000188bc3f000160a21bc000608137e300052880c808d1f690000288064080099bac0da080180803fad01a01080426c05ac000e0802ce302d590803c4285780126081cbdf0006ac820808001e70104f4802408003f103201c806ca5c74400a2080024100d15882de187e7402d00c936430000048072082cfcf0003b8800a080043f281514805c02fa14003091426c003c0897f3d00001c80b403001c001c25920c00804eff8c002208008e900a830800808005c9006040800a08154090000b48048021fcc006e0801af301d140800a080247f00395480ec0e97d40016,
  0xd9ed800020466fc00420dfde001180c3e10023a4f9b240200080012501161481cc0803d3700999c81f2080047f0e5ec0800c07f2a8000808005d52226f8800c03140000580800137013a108026105ae4001808005cf0349b48010080181d22e72c8068590d040012080351d0157c080400800329018cc080060801b59058df480500871b25000064801c0499ec00504c0f64006608008db0034d0802202da5c001e08000bf144c3080563d776402e8080055d003f14839c0813d81000c3481440838f3300005c80300a3bec00040806c2901c40480081160cc003a01f51800024d468c0082080035b0e964081140800ce3049758800614db7c0030db15540056080006d03e9008052080028d0cee8c800208019450adba880580800f6b00949880ea08023f904911c801a08008510086608012080071f008f44800a0800f5b19d8c8800c08000df0110d080541e24780030,
  0x8033470005dc803c01e744008408022b70071f481160803d970005f081f20812ee700028c806a31efd800ea1b90e400b055b81400040801271009d2c800c08009eb01944c80080c92e4000a117b400066c86acc000c2bbbac00600803fdd009f84802419ef84001e0657d800600803b5f003318803c0801e0b024ea080140809a1b0015b88058098c5800205eebd80066080061f8cc2348064082b289000534817408005cf1cb1bc81d4613ca400060299b80014d17290010808000c10140e081540801e95006138843a3fa2740024080aba7000cbc805293a308004202fa540032080fc97003050810608019db0170ac8008144994001808079ff000fbc8012058c000040082e20d000180805402ba280086084afdb0001c480280801381000bac8026080013d1053b080760802ba509d2b4802c080220f000fa48030108efc000cb9081c0046,
  0x293f40092116aa000100800a8123ee00807e02ac240030080035503330c80068949d8003c4433a0004208001d34b846c80480813e1f0006e4811a08532670002e8818c08008056525c080e0492400005a080ef95002d44802208006b90ddc8880141121e000180c43d0000a533b140012ce29f80014080023905e97080280800a75014a00800e0815fd700011c8100d938fc00ae0800337a40898807408267e30000a0801e0800b1501bddc80040346ec001a379b2801028fe18c004608061c700190884ac080044305c140804008002f90089408006576a2c002c0805071000bb480180817a7d00159481380800a31276b448042080468b004f8880d2030cdc001212e6500018b02040006c0802737002198807608001f703e31c80661a6a3000120807aed00062480901d544c003c42450c002a06fba0001249d2bc002a0d71480006,
  0x80473502045880600807b2b01959880520804c9901ece48078080022d00828c8090080050332f88c80361936c80002085612500008c800c02f284003a080eb61000348800c072480009e08009ef359d64802823de940048657bac002a08027d1000c90813408032b70011c884060835b2100060c803c153e04002008000c75844148018068aa4000a0800f472049608024080a7950028388014080f18d000110804208017bf003494800a080008b14dd6880aa0805d190012d4801c0809ebd000354800e080026b0190d080480800df30026e081f2080b893000a9c83360800511007250803a06285c000c08422590001bc805408039a1000b6480380cad9cd0000048058080160f0045e4801e04a580003c0dadd80044080006b031d808046925644001408001373f50fc803aa4d94800561250cc001e0800ec3012c70800a0cbc1c00ae092a000048080044925f350823c080036d03f06882d6a94fbc0004,
  0x8021970380608072080042700ed2c800657a6d00036071f8c002a020b70001808000e3080043f011381001c8fcb980048087a20f0000a8822e0800c4100143481a408000c52af74480020de1d0002ea2cb64000e0940780150048058001823d238001c08032990146d0807a080e53700039482c2080033500502880fe08000592d1f8480ea4adc08005e0802f830037a48020080e1cb0004b4802e08000e901ce30808c0800115022678800c0ae2c0005808006fb00de30803608004451645148026c565a80070080ae4f002bf88056071d0400360801183016960803609c4cc00222a7d10006208ca3f7000014825608001370ec940830623e4c401b008003a905a15c806e16319800880850d5b000078801e080010f15a5548020021f7400480802fdb0024d4800a71ddf8001209a592500000c806c08132050001a4803e0936fbb000010803006d97001026bd5d40072,
  0x801307303e1480b8080366d0045fc81d60835e0100009881c0083a939000228808c036cb000066a482400040804f19000684801a083649f000088806a1851540054b8c524010801b66c0002089c180006605414002201a4d8000e27d51400727a0848001607d5bc0038080441700044c807c5b7a6c0044253b34001c24bf940062019f7000420800425069be48238183ad4004408d1e400220800dfd0cc0908032080047fb98f24806409c084038c080021d080064d0072a501ba4b8cb8006008463f3000258805c080010d0c7f40800a057eac0026080692f006c2080482ce79000a8032f0000040ac2a8004eccebbc005c0f841400b848d68c01080800ef95f679c808a01b5d00008081267100010080244b978800780825b0500035880464699ec0036117210002c0814e9d0001a8800c,
  0x6ca68002c08007b50024b0800a101e1400d40800ce50017bc80ae0a2a4800ac0a8c00012c0801b5517725880b60801e1701120480b208004810f09d8803c080035b014be0804a0800a931837fc8018c58b74006008574d300032c80040801085541cec80b416c8fc000208002a1146518805a08006d9b1cfc481b60801e4f00e34881320e1f4c005a04c570000a080e1f70000fc8026032fb00012083c73700008c80040857d4900009c806208012fd0229608390651ac0003008001a304ab60802a0825abf0009dc8028027ad400540801d7505697c80180800a9f02a3cc80661951080030276b88005c0800e2f02b000812a0376440060080cfb3001d6480660800779042ae080c0082466b0010208056027184000a66642000320800269332bcc8078d15d2c0006080143b29e180800629935c003408c25c032608000b5080011527c7410160080000d192300804a08a4cc0024,
  0x80008b080024b216db900180801241005b58806a0805171006f24809208007d30073d08024080029508aea88262080260f0ead4481b27832200022080a2910006848002080085da9ba28801c0801d9516c6e0805a08084a90066848006b1eb20007e2e5e6400c62ab9e800900234480006021f540032507748001808004e108005cf005c7900ee65843400e405afcc00204ca32400360899f80108b91c6803ea08003a1003df48108080ef27001d84808a08008dd023e008052080011b017a9c8038cd5a640004025bb40026080078d03d7f880d208002a1112c6c8016080024b199b18804e080427d00c924804208f5d1f000048802a06d95c00da080012501826080de0984adb000014800c02f95c001e0801a6b0008f0800a364644000c02dfcc004208000a3150720802a080016f00dac48060080017503f15c80961c93e0001e93ca5c0122080321d0018e0814e033b7c025e,
  0x8021f500099c800e08003ad8ff1d08010080015d011670803076e1b000180800623003720806c08009f70063d880e60932f41000014806608002f9007970803003fbb0001c4dd19800788c4078009208005a7009c8c80d03b6cf4003e2d77f8006c9eed9000240804c1500069880a2080877700422c80120884200018186710003433f7c8002c0ec990001608002230071ac812c385194012009057c001a03a3d80036080018543cb74804808069c100247c814a0804e670212c8814e080086900312c82b80805ced000384813e6766e0002a02268c004e086190003808808f70001008064080d7b1001fc880f0080043f56e63880262bdc3c001e1e1b10001c0800cbb231108800804434800403f1ae800020800fd909c64c803c063dac0108b2f81c00c07cf45c00ac080070901de8c83962f09b80068080283d0017788018,
  0x80376100182080820800ddb008d0c8032404c3800042ef530007e1c6d7c0038080009d028bc4811e08015bb336eb8824c0801ec5001350803608005cf043be4800222b380007c083a955000138801a08002bdde0cbc8010080038f02ecd4807a0800305005240800a031e2401c408003a9004b9480ba044e30001e080115f02899c802201bff000f60861c6100021c81da0846c37000450807e0804445001a7c8026080d16b001df880060807c1900131c8012716db80012156ecc00340806d4f00cad480840801c8d00d6bc804408000c1080015b03d3ad00dc045ef4026a0800a670d6290815e12ab4c00b4afaa8c0048080018d080044300f6950058081c9f700198c80440800c0b00158c802208003fb00b4c081640800db70030b880460744540212081cded000c8880063daf5c00040805b2502256c80420942ceb0000308024080042708004e100f43900081de67800069f308c00ae06d5500178ca0b00038a,
  0x7428c00cc0951fc003e0834c55000208803c0800aab907c708012088117b0000348034080025f5f0f648026080193116d098801e0814d850002cc8024081fe85000ac480961846b8003602bf6401a805fbbc017a60aba800f078fd980026080024b00c4ac800c60980c0066c980c800100805c4d01bb88802408000e504fbc0801e035ae4001a080015107bbb08018081b7cd000520803c080010d08ebf8801208012b30036bc801e028a68001c042f90003e08971c001e0802add004b08800c216a40001e08024c5007e1c809c01bb5c019808029e900089c81260800a9f091a3080961ff40c005208008710112808036080289f01a40c800225c510001608008270083ac800c0942cc00860800c070173c080de23170c041e1ba8480068084f3910002c8801608007578dbdb4800c0800a850b5614802034cfac000a1fb7e0009c0802d430009d88044,
  0xac63b4007e60c39800540808b5d007160801606c6e4009e2179b800101cfd280038032b88002811f2c8003208014b7096cf4804c080220f0d3824812e080644900a880800602dbe4039c0800ac106ad1480c4ca4034001e0800745112de880740806a87000bb0800a080211302024480142e50c4009c080d9f1001ff4800405f63400800875b0300003480ca18b8800078081a785000090804e080065b009e6480f608033a300685880200802fab0604288210430b5800840838c0b0000a0800c247d08002408445e500004080400800115038940800608002595f7f84800608011fb002088805a080387d0008c4807205e710005467ef4800d408001cd146b4082bc0801df5178278805602761400be0800241010c20806611f60400d8080c0ef00258c80ea080026b0247508050082e21d0002908060080357700e11080160801fb5027f248008271f04001e086caa300003882fe,
  0x21e38002408023b1000f20802a10016c00160238e0000c7add3800060923c4000c4677fc001436dffc001c0201fc003008000e9080023b0a61c500360202c8004e080026bd0c104800c03aecc002608005c93581a8800c524660003a100004f2f9d24803c52d6f400b60801bef005f4880480b0561b000008804208006b903163c81840800a3d20f21480140801da502492c8040080139d34e774805c089fc5500002c806c08041f300f2b482b20825a87000a7081749bf728000408001cd00c660801eb4f324004808002cf005514801401ac5c002a09c86af00000880ac080004308000c707eb410338287090010608010bb0113dc8048ba2514004e469f38002a0803feb00788480088d188c00340803e2900465c807e041f7000020816381001a54807602fe20007209c1d4001a0849cc7000478804c08001010a9e90804e080008902becc827e080001d08000b331e099002a,
  0x808119000584800470466400180800d7914b5fc80480800cfb01fcec815e08039830005088022083f943000174800c080020b0215ac802c062b04001c40d30400080802501005c6c81e0083d6d900006481260802f0b0025c0800a0807e79006d44800e0800abd0369b08034080298f00142880180805cc30004c8800608747405160399c00038048310002408042dd04d528807e0bd5ec00dc0800c5b5fe2cc814a0800185010a40802008001b71b6d00805806789000180310e000ae0a3a9400420800265167340801a13fe34002a3756e8006408008830047708002080b7a9000f048064081df4d0011c480bc52e0c4000604df60004225ce7c003c24d7fc003a080089b00d95080bc08006fd0023c880460801ec1006b9480f208005e70f9ea8811408553a50001a0807208d5a6900001c8030055bf40580080023900a07482780cb9e4002a031e680064082329f0001b08014,
  0x830a19000264806c08005c9393c6c804a01dd2800720800283006d34802e01c1b8000605661c000e08602f9000170803a0800593006e4c80783d815c00920e92b80028080050b4a42b884980800fa10025c8813e0813f990002dc809e79da1000180800773003440801225877c0274080036d04fe0c802c08038d5000a54812a08000fb041928801208103cd000dd48050081df5f000104801208004e10c33e0801808073c1012c108078245380008435520800420813267000dfc8004080029302c37c801819eb94004808002b30203dc800808579cb00003480160802cb7002fd08026080601100113c80180800125080059902a3ed001e0800a8100d5b8803445ccf0036c0800175229548808c01b76001c01a8f200048080016f01bb7081ac0800a930dab5880480f57f800720c77245000004804c080017f82565480140816ecd0017d48018080016f05110c80a8080013708001af160f4d0066080c0650015088004c24ff00092,
  0x806d9300af54803c080e16d004f94800a4e3eb800380800b5105d178801008005d1a5d0988018b06b68005a080c2e3000a44800601ccc8005c0800af143c48082d61787bc0376080e46d0003a880327f02ac007e0b5c48001808112cf00041880e40805ced000770802a08032b70016dc800414280c002434a064001a08f318001c080538100198080aa080345701618c8160080095f0a80fc800202c37800103a825800180833a010000a8800c08075b9015300803c0804739002ce8801803d3980072083311b0000548042080214f00e2b0800608743ef0001bc8024051e64001202755800140d60d003700800c25001f50803208588890000bc81c208001f701ac18802808f0b8001e4335e4007e080006d02f40080140844153000088802e0824f9b0006cc819a0804d0f000e3880c0056e8800d208004450177a4813808008690070fc801e0808f3f006bc8802803a3380012,
  0x80075700cc0c800e76180000040801e6d005bf880d4d00d3000d20804e19000c04804008006ad185f1c80603f750c00aaba41080270080e833000ae881da0801d7d005c7481ae08007790a3338802a0800565016b3c8014065114000608004699fb1e08028db4890001202b164007e04c5f0003c0c1968001a03fb24000408001a5031d4c81048277bc00b408c974900005c81da01d8e8004c080275500dbc0801e07c94400260801f0d000d58802e940bfc001408018ad031384800a5f1960005a022a1c000c08002ef02baac802c0df04c01d201a3880048080f82700121880840800259217ec0805001d9e003460422c4000608004cfb54e08802406e340002cb2574800660a0382d00001480841acf6c018c079f640004080782500273c803008194a700099c8008694fdc00820516000006093b1bb00000c8158,
  0x8003295544cc801e081542b0000a8806e08020650008b480104457f4006034b9540126080059f006e70808408083e7000258800c080014b0800185024ed1002474026800780800a5701564880860803a5b044b0c801c080804b0031ec803e080dc85000248809c08122f90001608004080006708001bb060f79003e08003fdd5202c801061b3cc003008008592228048006093ff0001226676c0006063a2000720890ad5000054801408006a100833c80660800295005858808808000c52d11588396080014b0eb0a481be16b13002b607d3c40018080da2300023480a2615150003803b740005808001b7008c70814009e870003c080079f12f2a8805408017e900b530800c05cae80010080006103022880127ecbdc0006080014b08002ef07c159007e080ec0b004b3c8002080013366332880300490480004130860001e08006fd00225c806851bf84001e1b82180096076bd4004608874fd0000608042,
  0x80004925bf488080080041b01aa38800408004254f18e0805008002957f5f4080b4021cf800460800e9b001d348050080398b05eda48006717e20005208008bf024324808a0944103000018805a1e74340006340b780096082d6b900026480260808ce300043083e40810b8b0001288196095ae79000024801408059b1020fec807e08016f700d6d8801608004450551c48032610df80082081e44b0002c4801a08001673166d08064080033d0336d8809c0800cb36dff5080242e150800080800599010c78803405efb000cc0293580068080109d2209a880340279c0000227169c008808001d3011b14807e2c559000060693840002626ea0003008002a500c440803c080269b09120880587e0cd800b605b57c006c1747f4061e3c67580024054dd0001808040610383e080240800d690010b88034916470015c082956f000168801e06a5cc004e04a5200036,
  0x6207c01148762dc00c00800fbb0413ac814c01e9dc015a0eaff002400401d000f644091c001408912eb000064805a08021b300e3a880181b3868003c0801da5026680802e080337907e39c80120800595116a008050080058f2a97608010229740008c0800bcf003cb8809c0801efd00a37080b208000c7080015d23febd009c03e34c000e6955e800362281e4006608011d7001100801c061758002a081db0700018c80500800a7f11393c80129bc39000d008001fd022a10802a08046f90007148080233ad400ea066638006c050ab000ca09b0f6b00000c80387c912402460807907005f8082086b631000146267c801740558a0003a08031d5005994800c080a0ab000bdc8014080847700c52c804e08001bb02b2b08024080317f002df8802e08003ad05f934807e08003f1096e10802c36f95802e0080eec1000168800c080139f2085c0806001fc80000c,
  0x877c0300018c81160803a7900062080a8080006b08002870dccd10096082b2250001f480700809737001494804208250d9000240820c2060d802040800377018320821c76f2680024069f200076087c211000084804408077e900035c8016434880005008068d70228a0806c4dcfd8000a0802e9700558c80480834cc7000054804208013f3000ea0801808000674bc450806c5c34d8002a565dac0104715cc4027c080138b033c4481e427a71c001e0801acf073980801208000e30620ac803611faf0003602e65c001a08f5aa900001080180800049080007116f661006a0802bbd01d43c80180323f4001845f24c006c33930c006617116800b608027c50a7a8c80b45c846c0022287d300074080074f006fc880467a8c5c001e0800281024d8080261a468c00247f9604003c0800167080022305f6d5021c01f8d400340800119080015b1427c5003671afd800125c3c0400f0,
  0xc70ae0001205d23c00040aa784007808193fd001f44809e0800139010bc8804808001b100fad880b808010a500838880b00803ec3000ab88114ce3600042c0807efb00e1f881d82888b80012243fb4009608065c501dbf88006080061100405c8054478c14003611d6d8006e08044090006c480061fc72000102ae280001409d08ab000008804e2f544400d0084902d00003c80e658a890005a0800f591e521c8046139e3000200801343000f7080240801feb00933880900808509007bc8813e0800443073b2c80220801b37004c9880eaaa90f400fc3363b4040808001993d283480200800445009b5c803a0e9bc800260800be901f004801e4f8cb00028080244d0189c0802c4eca88003c02a2f00090164d70005e21747c0020080106909e4a4800408016e1018cb4806e1d16d0002808039fb0011a0805ac7722c004a0800da3006a288106,
  0x84b8bd0000dc8214080102100150c80141fab6404382cdf14016e40cf58002208043570011ac803c04dc6400120800b570036d880120800bc30c1ca48002084b3b5000190801e080d03d000a64805208000a703fff0801a33a7bc00d2108338002e028aac001821bc4c00181bdb0c00bc024a040022044d6000300800ef92aee80803008004cd12f2a0802c080d5ef007588818ad6695c001408016db0029bc800c080079f1063dc80040800c0b002d9c80120802d3b00973880de081c2650002ac827001ae44037408018df146714804eb9250800de080026500766c801c08428950000b4804e0800abd01ffc8801a51f0d4004c042d74018808016cf003ca48046080098f00afb0805c52c7080046405f5400ce08015110045b080160d84bc00300801c27012804805a0852c930002d0802c223688006c,
]

theorem S0 : RSFrame.seg 52999963000000 52999963997534 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100141054414511450115500515514514141451415455114410504114015400515514410414154404514004551104554050415515010510014511141050410540105514410105515415155110450055514454114545110414414054100401404550554555514515014110541404414014510505545411414554105441414411150554514515441114411514414515154111504514514514505054415515414510544514454550511505415414554100554415544414554115511454010555555514515154555555555555450555555555555554555555555555555551555514555554555515555551554555555555555515555555415555554555555555555555555555555555554555555555555555555455515555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999962991808 0x0 D0 7592 = true := by decide +kernel

theorem F : RSFrame.finOK 52999963000000 52999964000000 52999963997534 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100141054414511450115500515514514141451415455114410504114015400515514410414154404514004551104554050415515010510014511141050410540105514410105515415155110450055514454114545110414414054100401404550554555514515014110541404414014510505545411414554105441414411150554514515441114411514414515154111504514514514505054415515414510544514454550511505415414554100554415544414554115511454010555555514515154555555555555450555555555555554555555555555555551555514555554555515555551554555555555555515555555415555554555555555555555555555555555554555555555555555555455515555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999963 * 1000000 ≤ n → n < 52999964 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999963000000 52999962991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999963 <= b) (hhi : b < 52999964) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999963 52999964 RSData.cov b hb hlo hhi
