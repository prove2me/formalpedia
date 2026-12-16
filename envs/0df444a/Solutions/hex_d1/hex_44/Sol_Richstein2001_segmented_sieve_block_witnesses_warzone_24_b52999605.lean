-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999605
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:27:44.322396+00:00
-- url     : https://prove2.me/submissions/1d32492a-1f7a-456c-ae50-944697367be2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999605. Every even n in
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
  0x861d63000160803a01ae14003e080037706f25080d80ee24000160c6da4003e18647800163e0004017608022e101d0808016080071f2275a4804a1b0640004c080051bbdc5b88068019f480024081208b001630805a02f38c00940801003001344812c080018d08001a50345cd00020804ee901e578800c08009f50a2d4080160804b77010314807808030bf00324c804e080052908006170046f900d20804e17005fac8104093f7330000348672269158003041f938000405e950000e0800de5003d248006982c28004602eddc001ac01e580018080aec5007f188064329250001e0803f3700054c802608004fd675e68801c9eceb000121299b400540800cb30dec84801e080048b0032b8802408002590fada080565a72ac0010080632f0031ec8008080060d1c625c80360d6318003a0806f790047f4800805fe1c00820802d61001d7080786acaa000721cbd741602,
  0x2ba240006080bedb007d68805420f810009008002e30074308034080016f01dc888032052b1c00182e78240034084231700003c800ca5ed0c009c0801c4f000e64845003a98c00b608e6e0d0000108102109504006a08502630002e8802a08015c5003f0c805008011e740fb64801209dac000400eebc00092081a7050018a4806a0801bd7003b2880361268f400141884bc0070083e9390000b4804408276f1000134802e06a410005016ac50004c080210d07f008808408001af0e6c70803c0a2f180038387cb8000c0800ddb185830810e0a1a0a3000014807602ebd801560caa1c01d00800a39001ba48022429a680002080163d19a26c804e4da7b800d60801aad00e63480f046eef40056be784000e204c7c400428630580278133d98017e083709300066c80c6087e3070001808008080024158b010803a69e3ac000e,
  0x8b690500002c840e9f7090000a030ad40030823b84000c6095dc0014080642b01c64c805827f87c008c0800bb900b35c800a021540003e133a4400300951d400220803229019620804875bc70008008003f5006350819848dfa0028e034d74002ea8b808006e02df8c00040801475048da4801e1ebe080018081f2130000d8801e7a5eb4000608002590bb5908008080043f13afc0801c1fd808003008004810053b8802a080006d08000fb07031500141a3894002a0815aed0009e88096044974003a08000c5031d58803c08006a3005dc080c60a60bc0018085b70900011480fc081d4ef00023481e80800c2f38c1448142080146f01c4288012b3352c0050318e84001e030a78000a0806fe3014a24809802db140022080058129aa5082a80f5f60002408006ad381208802209994b900000c8018d8dd64003e08020a100bee88072,
  0x801421000c24824e080f50300024881c055cc38005c08068d10002b0800a08024f5012a74802a08016d90051d880320800e4b0e254c80ae18caa80024080006b225aa0800a1d03f40012084f7470001f8809c08026050209d0806008004c700c8d08038080ab710008c0804608001cd035d548018c06abc003005543402902885e4019212e9e0001e01aa7c00220808e73000ae0804208000c11e96b480448adbc4004c080058103939c824808244bb00021481380847bc7000064800a0451c8000c043890000853ae80007605d9cc002022e94400825c7e700176135af40004093233100002480140802d43000e6c802208032590230d0807805f40000f2081468d00140c8004080208902262c801802274c000208000e90252a0804208003d12b348c8160080025166efdc8080081ccd50000dc80c6080013d046f10805ea7132400600802875000c248038080097731c09c815c,
  0x95ec2700001c810e08046b102570085140800757434118801208005d1004ac48008195d7c000a08018b900cc9080200807415000230806c02bbf80018354d48000a314f7c007e0803c01027648802a080bcf3000c6c80c2080015100ed208012081380100091c801627c6900036080085d1e695480240c6eac00180807fc3002d9c80920800db7038378804c1266f0001e080107303c30c80a8080468d00969c81462c8f7801f0080048b4b0438802ca37620001e0814999000134801208000d30757c0820e4081bc023608000610dcb38816c71e7a0008622e9140016083387b0002b8801408001bb136c0080283f94b0002c0818c9d000f58800c08003fb085ac080940800407010278806808108b300027880420e8c0c005e24a8a8000c1cf3b0001e4a229c0036080006b0d5fa8806e08373990000d480520b0a18002607d7a4011266952801466788b402d4,
  0xf376800080804325008068800c080962f007f7080040d3698005401e660004408023630014c8801c0800047080024103b8e1003c06979800725768dc001a08002d701067080704eb5b00014080327700417880660801ac9069214801c080281b029bbc806e080387105f48880662d6014032a123da800ac08000c503837084980800eb90576c0803246567c002a217b88001e080044906397c808e08226b1000090802c0ac56030000088048080028d00a6b88004080a0990009c0809c080058f1a4168807212a68c000e0803f8b0393e88064080005910000610de541005c0804f19003778800a0801b6b0122dc806608012230cf7c88042080014b03fc84801808007f703d85480ba0800647bee000811470dc880026080562f009ff4805a086e7eb000088801c0802c0f0175208014080014b04b84880120802ea50118fc802ed953a80042047acc001408013f30036c482580800685003034804e03460000042a7728006e,
  0x80ab0100207c8002080122b031600803c080159100af28801801bf980090d5c9f8000604534c00061997e000700800f59120cc08008289ab0008208025e1006d748036060240006e08f99dd0000348040080b0cb000894808604110806b8080010718dbd8813408003df451280801229414c0004080059f034f2c8006717d080002080015d00eefc800a0801a23001770806208125db0007ac801608005db0210c080080813747001870806a250554000608013072b1b5080446a94f8000a08ca86100006c800e0800c0700ab98802808013f9049e1880085d11780064080148d003b10807223145c00a82d09cc002a940e18003c394ad000bc3b8b880024080116f035e10800c08251dd0000c881ec080293f001fc0802e096dbab00000c801e080245f000798804808028210009d8807a13949c004c0804be3004b8483e011759c022e22a890008e1348a400ae,
  0x801307008e8480340cc6b4000206bb00001638d15c005008073c901082c8040080075500fa44804a0800509073e20801043290002c69a39ac0178080006708000e9548fad00da08002950272b0836c08002932584788006a3264c00060800233024220800a388e0c004e080098f00c390803e294154003408015670045cc810e0803ca70005d08006080071fd9d4fc80c20801b6b0016a0801008003cb207a80802a080052f00524480120800c95001cf8801aa6fd8c00060802e2d009a8880340827ed70000608080080435700122080300809ebd002200800408087850055f8800c080acbd000720810e06ae0c003808069e300044c80d612166802b209dd4d300000c838408307f100039c801e080026b21450080086590b0002e082f4dd000054802a0800a6702f94080682c6270007808039ef0018808042080033b5af85c8004024da400c60800c2f095388802608b21e300001480b46e13c40048082ec850003c48010,
  0x823cb100131081e408000350800239100639008cd6e1f0004c048be801160803e050006d480366a9340000a04efb4005a082368006e170c540366022f700046167dfc00260274e8005850b128000c080adf500ad7080900bc4900032088248900001c80ee349b9000e608040a3001b7c802808059d102015480621ec490003008033a10018d08064082cc210000d8801e2f796c0186080004f221d008074137408000a0a5894000608002830cbc28804e2cb23c002c1f855c0058080010101e21c8032055910004e094a0dd00003480360802e6f0014088034080083312fd80846e090278500005481f418bac4000a65df1800740801343003bc0802408089b90037288046cfe5a400a401adbc00540cb284000c080183b006af4803a08008e901f1708018080004926f64080b60d162400ee08007c95d2478803c08024fb020280810a,
  0x800bcb0893dc800807865c0016080010701608080de080689f0021e484d0080002908000bfda1995003c120f2c0018080428900118c801e01a6c00010c637e000120ae324004211ea8800069ca6d400060800277cbb56080540801a89000b588054029550001404c528005208864b90000b4806208b0327000080802a03118c000a748308000c06d20000ce2ecc4c00ca08003373c8250804808000a795f940810208a12e50000b480ea08024a100cf488012080dfc70013d4801a054c70002a08001755fafdc801e076480002a080bac1000694803c0cdff4002e080026908003b302827900c27ad8bc001c0803f3b00102c820608021b3000e30831c022c08008c08002cf02df40800a5630f4000e0800a31001e70800a17034c0020080035508ce4c805a0839185000398805a0814a4f00080c801e0ecd88001608008cb00429c8006152820009601fb8400f2,
  0x203aa4000a080e0f30041888056080020903e1ac80280800053080006b0ac0bd0278081616900016c801008025270121d4801e0800595005670805c0804ea101e75880d22d125c008e0800a3100b868808a01d9340036080170f01db988024523b90005c0801a2f000d788010d40088006e0812db700085481b40802c41009b3483e60806d7f002248800c08038b7000710800a08012df006834804a2895b80024034a6000125430740084c1393402920511b00008080090701b580808e08003d7192a8c8042ca5420001e0802c2303f05481860819d80072b194bc00205344b400360237c8000c080819b0032508004040278003024e5380096aad30c003808629770001c4818c162b54018019a44400160898c800a2080c719000e7c80e608445cd00014880240a031af000010802808002c52d9000800208cd615000014804e0812fd7001d20802201af340030,
  0x812fa30009c0801a19810c00100806f1f002964800608084230140a08054080128f001788800e0420ec007e2099e002b60801b250b98bc81463865e8017806ce580018a0c098002c1c1b7000fc0800de701196880300939e8004808001bb5aeee8807c08001e71f3950801e08006d91e0e94804a08000c7182000802213e39c003ca3680c00140d9d5c002a0564b8037014d858010a066a6c000a15aa400014025238001c08001c9096120803c0802ae30008b88054081b36b0008408020da2400004008000490da880801408082f900032880b4909c70043e3f2d4c002408002591552348004024b7c0018062f4c007eb21f58001208005cf01ec9c807e080010102362880503b618800161d310c0050080f2b1004f24803406276c005a04df1000b60800fd3022264801c06cef400120802b690108d8800e,
  0x588dc00fc08707b100007c80544d45bc002e0803fe9000840801e17d1a400240b546400360801a7b06ed908024080120d0c1f98803262c0b4002208001af08001f30181210074096860d000028855808011470081f880100283c800260801709001b34801208075b900129880040803bb902ec508024067ea8001214451c00020800059049ac0804008003131b3840804e09d777300000c802a0800de50085b08036273ccc000c08000252e5fcc800c08003dfc4f2b4805a08012291e57008020080112700af40803008004b12321e0801c032898000e074ad400100806ae100279c8030080487900051c801e0821979000750800c08020a10091c8801e19358400540800e59029f348032027cb001200800be103425082da46cc440290082641f0000c4804c038e44001808008591e0c24800c03fad400200812ff500368c8046084c16b0002108026080153d0030ac80182b60fc000a083e63f0000608030,
  0x1362b001e00810dcb00371080900806c59008db081b6081037f000e74803a1e2e50005608003290aaa1c805a09c3e8b0000108024080004f036e4880b80972a17000018804e3d95fc0042059838000c0f2ee000300801f3900b94080d80881c9b00003080b43c1b180114073500004e080028703c9b482402c7684019e17bed8003808004cd004018801e0800eb101574c8036082869d0000708048081e2c9000500800a08052c902b41c8030080d0990005ac80ae090e10001408007b5005288801208010f10f52e4800c0818a31000394800c7b0e3c008a25efa00088074fd002a00800047080006d975631012c02cf88002a08001d329574c801a080477d001030800c080008303f458807808007270032c880ae16e28c0060080854b000f8c80160800c5b04932080141622c80024080044fc0de7080180a6e8000520ae5dc00300800167080024100e1e500560431b0028e0818215000734803c,
  0x8024d900134c8040080047f018edc803008001bb00c36c815e0806989000ec081743c7a48002e08025cf0080ac801e180000dbba940800c07963800243a66e000500f2ec000280800dff04b45080540e3c58000808010030077d88052080055d159d8c804401bbfc0004234bc4023a08011a1004c5080740830e41000758801239cd0c002a0805f7700037080460800761003bc481b804c05403523e6d9000200802239007d30807808006fb00886080c6080fc4100058c80f4080391d01af6480c6080011b405120800633c6e400140a7d340018099d0c001e0f8a400012631d8400900801741000cd480220800be100fc4880cc4ae86000a208064db0009cc8006089b6ed0000f081020800d010089ac804a01b47800420347a4007c0813c5d00039c81a02f25440034080014b112efc800e1aa6880012030d3c001c088cd4002c0800805b4d1e482ca,
  0x80049301c23c805408016a904a5a480ae047ee0002a85d0040086080129718e68080281132b0006202f34400c40804f810123e4813a4d5ed000420b7ace3000004800c41fb04000a0811f2d0003c0800e081f8250002a480820800db70896a083840412c8002608281330009dc840c08008bd735594801801acf400320803bf5003560801e080d991000184801ca89d1400080ca461700000480480714bc0012163298000c08b970001c2c4ca8006008002a100f288804a0801319019cb4801608054e9023f288026033ddc00222f2ae8000819557800540804e85038b90806a080079d08abc4804a0802f4d00cfc8807615a0bc00300801df9003e1c800202315800301547a8001c4c7d00005c0811cb9000668801c0c03900014d2b00800220800a810018fc80987589d4041a080011b0254c08030087e1190000208006083c43100009480fc,
  0x827b8f00010c800a080753b0006608020080058f00b7a08040081a07d0007e0800c6c52c8002c08004fd9e24f08042094a5d50000148126043ca0012c36b64803e20800c6d00339c834405014c0006082fd1d0007d0800a08095cf001554803e0801237001760802808009f5002010803001bb7000660800665017d9c801e08044db007ed8807e080128f3b3784800e08000e51c2970802e5b1a9c00060800ce30039d8809c13821000140309f8002204db14007e080a18d0057a880f006ef28000208822c004208041930011e0802a080121d296e54803c1ae5dc000a0802da100078080800805e8500038080640b5a58007808006cd017ec881222bb634020a36ecf0008290162c02be0800509c6027082460800c5b0013a480141c1f54007e054740003a0801e13018954807a08003f54d5c88800c08024170ff440801e0802225006adc8076080a64b001e788026a405fc0034,
  0x801021005e008010080066500a6e08062080057701b7b480e8a897ec04fe0800151063cf0810410e538018a08003c70044948074080079d020704802808008cb50da2c802c0ea454008401d99c00180809f89000a6c8016080026900b7c08014080014b00bc4880180828adb0008d88090089138000c080018d02c830803a22d874002a01a478003e080089f22b89c80660800af1014da08010080008361a580805a0800827009024804ed2baf0003e022754016c034e2400780743f4000809398c001e081330f0025a0802e0723cc02640812ddf0001a48464080c57500061c80100657fc001808007575cfcdc802c168b0c004808099c700f80c80180801a2f000c2c80c408b729500003c803c080006b02ee3c8120a3cb6c0014080022d56debc80183bf144009c0506e4000a02b998002c13f5d0001008002e7043d10804808003a1043da0803008000430d71008086,
  0x8000b301cf20823a08002336ff8c485d008009850140c48074212f240082c097e0003008002b300d2c080321e6fdc003010e85c0058085c6e90001ec800e9621d00076060a2c007202f16000aa08003b300c704804215ba080030a89118003608121f700103c80480800c6d6a4e64801c04e23400a8082ce870007bc808ab86290009c0800ffd001278800e0cfd9c00e2080baa30002e8800e3b12b400fa08c112f000018801802a1f801b808001a3022a68849c081c4a7000210802a08019cf0854dc80320801999002408800608005db5e8ecc803c1a14cc003a0801f97085e60805414f50800480807a0500b8f8801401c28000300e81e00124032e68003808008e9003368805a7b87d400280800dff00ffb4807a29bc300028080274d002a60801e08378a1000444800c23ef4400b43fc81c0006664068000e08097cd00f50c801e,
  0xfe9300028bdd200006e08184f9000c7c806008010f3014e4c80300802da102d874803c1b6cbc002e0800a7f0567f08026080b50d0017cc813c080021d14b974822202047800900801cb5001c088192081ba15000ec480200801b31000ca4801c080cb1700198c802604fca0009c969b38002408009f50024e0802a081c9f900092c848a55f15800540805afd00cdb080482f67000008080587b003c10800c4933d800360800d5505533c80ea082af9100023880103299b8006808047ed004598800a08011050011dc801a074de000d00805afb00144080440d7348006444b470003e08061b50025c48024099e14013c08005cb129c5480322de350006c64ab8800063b61640048080031d019b7c801c059bec001a080a56d00d3f0803c9816f8002207b57c003208073f3005d50807c0a447800060800239259c8c803e0823b61000d70801208002dd11a2fc8106,
  0x879087000180800e0810a8300142c806c0800b6f104104802a080446f0036c8818c918be0005416d2d8004c0800281032e2080740802b3d0016d880be482364001808013f900126c800614b440009c08000b306baa8811674ea2c02620803f0d00292880540277b0005ad76ebc00302f736c002a080d99f0002888032081251d0011848052080019908a00080c8080116324d030802e08007f7012534800e615e38006c09fbe0008a08082250141a48012857c480010080038f00a5d880e608033b900250c83b20f55c8002608004190157c4802a18d5f800300306f800400800b5d001ae880800801d1b00476880480802467000628804c0800f43005310800e13cf840076081304b000708802a09c924001e0803991022668801e11fc04009e08008bd4502e0802a0800ae7012d3c804801bcf40060030aac035e99d380002a080d34300090c803608033f10051c08038,
  0x809f05000eb880ec080107b0018e0805e2e6a7c001a080016100d4508072080d1e3000a24807e08066b9009170875c080b9830008f8801e05b244002a189db8001c0809af7000450805608639f1000194800a50949000123441cc002a083a6810001088026080469d000f3480300806e9301cfac8034080116f002b7480a205bf8000240801e25031a88801e6229ec004a080099b015a28805808093b500073880740802c2f005ad0809608079cf00ccdc8106180000b08000533ed61900aa093cc4003c0800af3001c848040097333b00000c80060800841066e4080320800443280c1c80ca09241801382392980036080176300423c80982a9f04001e4cea00002a01d11c005239d4280054afce60003601aae402c615890800ca080da5f00036c8114080024b08002cf01c5fd00140802b6f0395bc801808fca6d00001c800a0802e25018b40803204574c0202080006d080011504fdb900aa027fd40082,
  0x676400250080ae8b000ae08128075c10004e08078970008cc804c02442c005409533a100002480e008036ad056e54804e080580d01ffb880361a8714019e08054610002f0818c39d2c8005e96d104002a0800a81003a98808c080065518fbf0801e0805ae5000604801e080df33000d48803a02bdc40024743a54004e080141b024c60806c65632800660800265036b4c803c6fad7c0024400000365bde480180801e2b08a72c80420805da3000ee880540806bbf004e608032205f240532080480702e5488026af0b7c000a08058a301eac88012080002507827c8006042318001808018551a9478807408062d5011dd0804e08984c00ac080039700bc4c806e2019e0008808006ad3aa430802c55d6f8002e3ad7fc000e0ad00000220806b5700090c803c03bb2c010816c0bc002a08626770000608006083b261000384802a08000a7082f808014080049d0040b88010,
  0x37f398002685ac9c006408002ef080079f0056c5003e0800b5d007a0880843323600046080042509ede4803c0827adf00077480f60825f5100015080060801faf0c9b7c803608038710539e88038080c211000698804e08006850106c48070080511703996c809c10000430556a480180831591000354813a0b9e3002b853504000b4037ad8033001b8c8000c080373f0098e0802e5e01c400ba4b279000063758ac002a08005656818d08044080358d024568800408005ad05bb6080060809bcf0016bc800e0800b895b1ea88168080f421006998801208003e5006854804608074150089b881ac08001c108004550136a1000a080035b004d94802a169008008c080263b0067a0801c029748000808213af000aa88036080057712d73c8016507b400054092c6d3000018807e06f26400060801655058c50803c0800a8b15f978803e08018f508d884802e080099b055440818c080249b0023e88012683eec005a1b807000c8,
  0x3633e800ae3f153400042fecec005a4ab56000300803a4b0340808020591d400034080069d02d6a8803c08000b5088e6080600800115049020801e080017500e484802ada58f000200829e15000130809608485a10002b48114080062305ddf480280801b5501728c80e0080095520000c803a041148008c08490810001a0803008008710be780814e06d83c000e081607f000128807c08016e50011108030425310002a08004cd01a55c8014749f9c001c078b7c01d0a88ef404ba080011549fa8880623d6484000a0800665012990801e080090759886c80440a79a4001e0801a7d0c46d080e808002a11d52008006080b855001e6c805c08be001000014801207cc2800342b55700020145490003a39f3b4002a71bae8005a01e51c00149020d4004208bf20d0000688022080f86300051c804276fc8000180794d00030080a6f7000870803c,
  0x7a9f6c005a277f5800340bf0d000e03549b000340801c8b004d58803c0807a7d002df080840969480032512d94003408007bb023c4c803208009ad008dc8802202ac6c02d2081fb00034080003b080013390b9e900442adfa00090080014bd67a8081188ced70003608a51b700005480364b79c8006e032b34020a7054a800d04c19e8003e05fb9c019e080f3af001b108108080205f0089e080243f55b80016033c0c0002080222b001d1880460800f593d8654800608000c701599080389504a0007e0800d8b00a21c805a081af17000370804674ab1c0084080025f051bf48042080016f08001c100bda9002c086c289000080820e08593db0002dc80061f2438003c08009253a3da0804e08013430069fc80c81c351c001c080005908000c1981e9503aa0b27d80180080514900201880e248a8e4007814f634007a057580009a08003a108003cb00801d00aa,
  0x6f050002811dde0001ec1796400323e200000420800ab548f2ec800a640ed8004e080276d01428c800203509800d006a30802cc080128f00c610803c08002390a808880b2080cd49008f4c800c19b534001823f844003219de88001e08008f501f7cc80a008003f100b4e483060409800170080364f00faa0804e08001af00e78c803c0813ad700165480224b89880074080947b000620800602ebd400a807cbbc00d0080972b000654800e3b6d080022080202900cad480024c3100001e080344500871480460807771007968802c0800dcd002860801c08025bd0036188170080e6cb0004d881f8857128001c080384b0008a08024046ab8006008015bb004818800602565c00bc0b7d24064208058bd02e270805e04d4fc001e08110c500088880064ddb04006e058070001808006f7051980802e02853c003603d2d80026,
  0xaa94c05ca0800d3d004ea8821c0804223057630803008005291a4c3080021b625400a80809b2f00042480640800ceb13ecb4802608506ff0003888042080d93900680c8024080003d08001150cf29d00544bcf64000a40f9e000626e478400586818ac001e08015c5000c308048080319f0967e0806e0807c1900064c800a0ced300002302a2c000481bb140050093c5df00001c800c8797f400360800d0101ca008006080101f324a4c85940802897003b5c840808745070000648022082c4a10001c8802698711c005208001fd01f4e8801a080016f6e8a5c8016083e4d7000108802408000b308002390b20e1007e0803e0f00987c80620807e7300b960800617600c0016080766f01498880021edd5c001c2a993c003c0803bd103afd480260c3a1800100926e8003c0802077001a70805a08000bf08f25c800e080135703ab808022080074503dbb48006080b6ef0001b080680807dcb00056080e208013ed09d41c8056,
  0x310380036080316d00087c801261b5b8000808008f50236688022086920900002480b0080058103b7a4816208008ef2028e0814e088af9b00002480200bd574000a0800e270cdb90804e08001b1029c4c8018080478300057c800c0802a8901413c80b408075a1005de480540803d330015248014080294700160c807008002233607a4806808042d3000cf4800a08001f702caf081761635bc03100cb7cc0044589bd40030080ed2f00074c800408001b701b45c81ca0800989380180810205cf740072080aa71004a98811a080800300322c80ea080004904d090800408a9711000048804e080356f07eb948012076a8800360676440008029c5c0036191ce00046b00304007208001cd00c450806e6d4cec005e0802b6d003a68801e08002ef20c424807e7a5920001a3329fc000620846000341364b8003208009ad00b944805812249c002a0805d13009ed08012052e540078,
  0x800b9323778c8012052a88000204fec40004057b4c001408159110004dc800a080305b001bf0801e0804799001d34803801a1ec00600431fc005808007e1001e0c8060080052f08def4801408548c50001648096080016760e980802840afd000508053d000060800ce300673480360802209027398809a4d15c4023c0807cf70005b480ee07f2900024080155f0bdca8803602ee840042534e28001a08ed0d1000014803a081f07f00015080ec0e03c80024a4cbd0012c0800c0701ec08813828d19801b408006a1148aa080e012772000c0ae5720008219a00400f6080067f00609080840861db7000048804210f0d4000c080cd63003f0c800e080170f00f25080ae0847ca50000ec80885dbcc4000602c718001205f78400fc080008308000e9180dbd007a06c148007679de5c015203a25800ae080bc770010e4817450bc7c0196,
  0x80103d38a07c80663247a8003c03611000be58abd4000c080f6ad000b34801aa30868008208096c10014dc8096a30638000c399e40002a7dcf0400140816a1b00014c803a0657f0000c08005f300e86882a8081165f000178810c0801b9d1330b080bc03ea58009608008bd0030d480360801b8300754080e208145450033cc80500807219001cac83ae08001330800347014e010070080006708000e5831d21002408000b5136668806808453ef000068807c118a10001e08207fd001584800c080b25b0001a48026022a3000040800209634698808408002dd0fd4a0800608005cb00326480de0801ebb00112880027afdbc00220800119c167d080021bd47400b4080135d01c5d4800c35f12c00e202a7080176086da4008e08003d1480000810e080a649000774804a08007bb010070801e0baee4001612bcb803d8080080508008ad0028990050237278003c06bf200022080149905004c8060,
  0xfe70c003c080010108001cd01cf1500146d94ec000a080582d004350800e09278c000c08053f301c71480180780f4018008001bb6201d4859809c324002697a7d000a008021f1005c70800e05a0c4001e38bef800120803e57001c8480642b6434014a08374801b0159e58001a080023902b204802408017a502041c80460800f5b000f30803008030850009f08006080260f00258c801a080094394d8f08028080119b0e1f60800806d5500034080094d00874880724fec24008c1c1adc00ae0260b000f6080281b0006c480be08008e1009318800e0f916c00700813643001dac800608004eb0169e08030080055d0435c0807a6caa0c01f8080574d01f6ac82344eb1a40246dabad8005e08dfaad0000548030086874008ccba6a4005208075b5000210802608008f5005b1c803a08000ad0224708054080af75006be8807e85c1f4004e08001cf00cb10803e,
  0x3c9f0000e1e9f040046080247d00da8881380801d950008e884040800d214a40b0802a080485b00e09c80ac0802add000c24800c24ba5400c808017d50231c480100800f4d053b74804e08003770049e080544236180056091388700001c801033a74c00080803a6700129480a8080da510015a48004044064003c080065b0788f4808008003b384e1f48034049ecc00d2080139f07104081be080080f14b3c4803008002bd28db5480040800c0b4e4a64808408005d5052f8c8018a344b401100800e3b001b44802a01e0700084080009702a33880586ede28020614745404240800af184c6b4803c0800dbd03b2a48020039cd4006a0834480056080159b03a7ec8018a071f400900b30a40052080042d088e188006080009508000df0cbd5500de090104700003080502102300048080102b002680806c030c98008408bb705000020809a89abdc013810a8ec00aed59d20001e,
  0x80221b0007b882a4080185500fff0800c080055d011778804405b130001e08002694b6acc805408022f70014d480120bc6f8001c080215901cc50801e0a260c00680824bc000608056830206488048080021d09695880060801777000a94803cc5237c00360802abb0abaa8800608003f501c84c80107d40e40006664fe0003003258000180802405000e7080aac2756c00c60507d000400800e3b001e90803808001df8bd080825c08000a7126f18803810f0b8005e083bbbd000204807408031b1055b0484260862df700005880060804445002554805a08008f900ca18808e083f67100021c8008080d1030001b48016080a985000690803008ba0a1000030801408ac8bf000098801e082431300016c809a08003d70b0a7880f814714801740800481060f8080060809c9d0004ac80100802ce3002ab4809c055d34001e08032cf00d3e080120800d8518b394800608028ed07d6708006080076d069fb480de074448000c,
  0x80098f0737a0802401ef780048038418001a08199ff0001dc802e080689f014808802c080402b008320800608019b100d27c805a08035e7001de0801808001c108002f503479100480800d035bf220800c488d6800b43429a000a208012cd001f4c80d201a81800a8080074b4222e8819202314c0058080179f0735cc800c2126dc00560801a2d0016d0800408a26b30000488006087b87b00012c80080801f7503b0cc802e5230b00072086a6eb00017481c402605c0180066e24018608005270abae881e4c23070000e0800bcb00154480522e06b0005408049e5035b688048080351700ca08802a08002bd4a3c3480240803c11001d648024684504001a08017630035c0805e15a5b40072059ca0001811919000620800a1f00d0fc8004080044315e13c80183c7fec000208077f30160308012080008920bd2480364387a000960839b2900029c808e3edfd804501aaf480290,
  0x80138700165c80240804f87009f9c80d20c6c780026050af4009c1e0ac40064082cc6500014480429242580026049bbc001e15c7c00090399760047208002bd01854c808a08a167d000018802a080118342d3448032081907b00041080300830487000130809676e2cc000c4a8a6c0012389b280046080109d0d1b2c8104021784002e08001a502a34880683b8dd8000408001b119e3608014077878002a0808b4001e0800e57001868805a0e79ec001c081d5210000e4802009ad6ef00001c80040800fa71abadc80c0492e4c00b6080134f09fdd88076085c1830000b4802008000e3042a9c80a0080138b00f8f4804208024d90015d8803e01b74c005216003803a808022871465c8849e080496d0312cc8018081ea6f000bdc80420352c8000e080d9b500145480360826b3f00071080188e0480000647696c000408144770003b4805c2f656c000a,
  0x80713300565080f008136fd00013080040800b3f1f978880c8c7ac380070115ae80026073d6c000c081f8410000c48010086c1db00012c8138362544011608009f700a3e880645057d0005c5cee9800d8476528003404f1a000a80c65d000600235b00150080357b00e5b081a6677534001e0802185110038801013da180164080035908003f500d8810028090d50000808001c10381a08084080050b0311a8804220abd4001808078e500031484aa03419000400806f4d001b90804221a35c001e08012cd000d50802c139358004608016130165fc80600886519000024800c0e3f940054080047f02c8a4804a09a738002e4f0e54006e080031d02c620807c080028da30788806e1b7a6c01ea0800b47003ee8813a30b6fc000c03eaf4003a08000b3045e58806c04dee000a40849f9f0000b88148080032900dde8805c06cd100046,
  0x83365b00017c800a340d28005008004a301371880585bf4580068080038b0af568811e08033eb0058a4801e08006b909f6308098080011b02ed608016080048b02472c806e0801d35002368800a0802ea300357c803006714c003e08395fb0000f8806a1710e4003608029ab087d0881a40800277080068300936100b0559cc0016e080129702d69481da0819ad500197080040800aa9107898800c0800dd5011cd080560800a3d0021d4801c2db634003277f258002a0801ad5004844805e13b4c80006080c0f100012c812e050a10013e0800be9001d9c804608021d70061f881ee048f04013c080058100bcac80c80805507000514807205af80002808009e31f95908120044b50003e0803a51005d6480760367380024080076100d440809c0804a7d005ad8809e6bfcfc00ac080007fb7704480ae080065b040488830e080624b0008fc801c08086d100b5d48050080b0e9000d048028080d0c10007d4817c02810c0096,
  0x800259006078803e103a74004e0a5130000a080029301349480e09f182c00420800b1151aa4880160f5fdc0066080727f005ac08014081780d001168808e028d1c00600c5db4026c035b240004082a90100009c82540800e7d13471480e804e2f4008c020e0c00280801f01009564803e0800e1d00178080a00438c0008a3a905c032080e90c0042080bc0300a9a88048142508000a080022302484c8032080006b0800071025121001c0c2238001a0815ee900295c8004383e2c00363d1e800030023fa0007808099af009330803e076bdc021a0800185075a80804e0801c9900498c8146080006b026f3880880800503004e4880fe080bc8f0079e48046080199910b24080300804bd902eda0804e7d53d400020e4ec000a808085cd000af0803a0809025001314802402409c002c08025cd000bd4817212139801d608467470000ac820402783c0024,
  0x6c4290008a08514030000e4801208000c7080010d015f19000e0813fed0020b4809a08aab3d0000a8807e06da7c0012080189d002b688042cd221c016809a987900000c80a40801f4b004dd485e6087845500006081e60951cc000e081d66b000508801280159c002a0e8240002a080031d0d70cc803a0872eb70000488006081598f000d8c8020083eb4000408002b3243bac801408008cb39b57c801c13fb840008091947900001480226fe0700038b3c6800040082bb8b000900801403eae8006a086d22b0000b48032080015159b46080340823809000588805c187d8000280800139a03a10817c9b6e1800c608008f9739aa481e003af6400b208d7ba500007880c8080044f1ba418836008018fd000fb8825e08001cd080038f0126ed00123e4b18000408016bd000db0801a55394c00100e40cc00060aeab000120823927000f6c806002a3cc001208029bf004938804419a6e0001c,
  0x29510000120819bfb001d84800c041a740024080e90f00114480d20d676801188cfb68017c425770055253453c009c081681d0008248016113c5800121d319c000e0804b6d000328815c080023b0598d0801c0ebf68004808000bf083fb880260865e0d0001e4801608023ad02f0d08012199d4c001e02e6500002cd864c0028046d34005408010c90824dc80300e049c014a0822ecd000660802404ad18006e076e7400460800191d362f080c22bf72c00780d9a24001010bad400c20801ab1002bd8801008100e1002988807e080220f05007c813a080010d658dd8800a06be44002a08082f1000d20800ed5add4025608196990002b882f0bc0708004e0802e2d032944802a0ee508004c0800305007710800808001af0f6b208006080892d01370c80240800373056194803a08d3ff1000018804a428e7c006c080004f08000b3563165005e,
  0x8000710e2044800c08002b30092f4803610f75805d208061c700037c802407c5c4002a0b4b98000a16f89c005a081a26f0000c080780bd81000c80b21c000465c6d84002a0801949001620800608002bd08003fd0115bd002c08477f100004c8028080150b008bbc809e03a870005a09adfc003008010bb12d66c80523201d8001a4f8c3400ae4d678800846d912000600801619013420803a080079f1209cc800c080368b005dfc80480e028c001e080015b01a35880260800529153d1c809a080285108cef882b808e3c8014a05d00c04aa2afe700042330504002608009f70090e080060801c81001b3480120800d2b074710805a45e45c0028081023d0011ac802a080703300385880921b187c00e83a64c400020800a8b001760801c08f7efd000018800c0800e350074708030053a9000600801349004ad0802c08008ef098108800a08000a70177548002,
  0x122118004e080d8a1000594800202b9a800b40801f85006b30805808016970121e08156080006508004bd0a19dd0162021e1000801f23100078029fc000a808002a1080055d00d1b1001c0800a8b00c1c8801408013eb000e30803608082b5000214808a08005ad0688d0805a08000292d79f4801c08c07c0036080019102e5d8801ebbe9fc00060802395004a7080140807877008f08862eb2c35c0066080e35f000120804401dee800303ddab800b808017ff001788800c08002bd080062f00e911002420695800c60801af316bb94806803eb1c01980806221006f04802802be6c000e07e4100012080430700d7e48016080a9a3002be0805405f95800180800c3103ddb8803808002230307b88016080f42100468c8012080038b0bc1788068158d3800100804061004b18802c1ecf4000460800565003b6480300b3b14002a529f80009e81f43400640860e9300003c806e081a3b10000a0812a,
  0x8033470009bc8030080110b000e9c800a0800b030285f08032052f1c00461c07a000541aa9180014080099b001d30801c0800b7b0013c882d20c32e81000004805a01b6800088080010708001e70546f100360800a3d09f35482227a814000e0080075103ee008042159dac00968a40d0006608008cb013c0c810618eaa802420804ce10027dc80240800577003c7c800a08fce8003c1000011080009d9baa21003c08018eb0039d880780801d410903d880060822b470002048050081db250016dc80462119800018b46690000e04c37c004c0804f7501e2dc80500800097045bfc8084085c6a50000dc82280616c4001027477c001a44b9d0016e176aec00520805eb701af708012080035f00dd7c811c0800ec303a8dc81b40801db303942c80c008000c7080040701ffd502124fb6f8002e4321740050080006d08003ad079205000a08035e70090a8802a7a6f340002c11e00006a080cf89006c6c802a,
  0x8005fb0079388084324c000024022c6800d42d17f0006008001f3024250805a0800f3100493c816c09d52cb00000c8050101d4401060800665023418816228a2ec001a1d606005640809f730009f88024034f30001283cbfc00785741b40088088589100005480069623a00012080e10100219c8024031ee4001a0800065037dc08054080e8e1006058803a080b8c000608475d5000408800e068354000a0800e17035d78806008a142900001880381e34e8000a080015101cfa480443c4d24009c0801393000c5c802e080329907c9c88014080a5c50001a081682b66d00508179e800116b47ea400f4156fcc00062b9da0003c036768003e92564c002a080a693000958801008000bf30cbb8800c0ef82000207d20600012049a5400662eb79000300800b110015d080e209615c00963115e0000e,
  0xb7ce07000004806c3757dc004e082e8f700093883f6176ec4004208005cb0059388058ca6998000c080003b079d10803e1b9d8401e0080062f0bacf480100239ac00540809e8100ad0480802abe6c00580800c6d842bd4800e3020c0015c080832100237880540856fff000260802802ead0005401f36800020213f4001e2384f8000c030730002808001e706d4408014023e28004c080042d37e300802a0806db7000294801e080164f1932f08054080029301b708801ac3355c001e08431c900011880ca1a5f74005a0804c150016b0818c311e0800240c8610001e081013300428480f608b747f0000788084080074f054180824c3848e8035c080029300f410800a2ff814003c078f3c0026606fe800180803d850003c8802a085c3fb00007c80462c4b2800082b90b8006421dcb00014080032b006e18809c080035f01b5f08004,
  0x80136700bbf880082a1b280006081b4a30002ec80300852ac00dc4625f400800801ec503cdac832e0800b8d00c4f88132083def10005dc8140080792b018fc4810808004c70031948010c3b07c0002547be0000a331dc400bc0827fc5000064803448c9e4003c083256700006c800606e9280074b086400036ac6c7c002a080020b03e30080ee08000e50800337022f2d000201ee6000b40800a9f00665880400b69e800624234f403b892c514005003ee4c002e0800059080010f07aaa9000e8bf504001803812c01180806e77007eb4807a080cf9b000a7882e60e361c000cd9af3400326ba5f000d00acef000da081c7cf00017c8004080006b12066c800e08003cbb662a8801008045ef00abd8806c0770a000381d0b70007c02896800200819b73001df880760800e2f00618c800c085d1a30002648062080038b01129080d808018490a39408042,
  0x807f61003368802203083400c20733f001500e783000dc08001c10b5a8882cc0801c8b0b64e081383fe2d00006080e20300320c803608000e5018fe8801602a564002c08022250fd10c809008ee4690000448016bccf88003606b0c4000c0812adb000b7c804408d9a63000074804808008cbadda54805e485130016e0829ac100029481200813753002d8480ea08b32000380801b9d00b230803408039a700598880360803a5b000fcc800808004a301fe2c806c081330100166c80640a646402dc1a6304034e0255780048760908002608247850000bc801844bcb400240801a87069bec80100f4554000e0805f35008888802e185154005a081112b002b088008080015d034bf880125dcf8c0004080137b000c2480800ee60c003c08009490456f480de080062f0261c8801008000df03cca8803e171b9c00300803701001a5480480237d400d008002c59482ac814a,
  0x81076500089881ec080286700b1b0806a0800d135e9fbc812e080826100dac08012203abc0024080046302596c80ae0800a93003e688036b52cd400341dcc7c00060802db503b62880369797c40012076b780012080025711e5cc801409cc34003425839c011608ec4a30000288058080121d01f4b880ce02f45c018a08090530030a8813a13fa6c005221819000360808e6901302c848869d5c401aad090600078c586d000060802c770063c4801c0e661c002a080009d396e58801408070c300037080340ed2e8006e048964002a146ca800281a1b28000808329b7000088800a08029f30ce4cc805a080033d40abb0801e7fc134006277ed90000a08004eb005ba4802a08a500100001880c024b028017608295c100011c8118085af40002036bc800522a4314000808015050044fc80461282980078089f68f0000788050,
  0x929b7d00000c80240800511003654801a0800d13001198801808001df00b948807c080078d0555c08008d5e3f000841d6038001cab18f00002148b14000c080023901528c804e08017770b65288006080101f0e5d5c801e0801ac90161f0805e080e16100068480060800a9f003018804a080f21b00023c812409e409300000c80420444a8035c08096350005f0831608000a709f54c803e08146e90000e88016534a7400b40804a39005274802c751954002808018772698bc801408085a3000554803c6da6bc0040080017b03b1fc81100800097080015d03663500ee0800cbb09a9b080061a481c0098475694003408764f500006c802608001c93dfea0801609fe60100000c803c73b77400061494f0000c0fead8009608091ed0004ec8020a2374c00484984fc001202a6380076bfb92c001e0a7df000b6043cb400b218eac000ea0800d3d08919c813a0801aab0012388318,
  0x81ca8d0000bc8016028bf0002466ba4800360806d31000f0c804401d5fc008201ee70001e080613900f1ec80260800e5d000fc8800c080a60d004130804c13a6e80018080089b0023b8800c032490004a0500ec00a608001cf031ad080f8106220002e080b3f9001a1c85d84ea1440018080657d000e0c806a1b9b70012260995c01c00808af500708c802650b7c0005a089e7850000dc80040801f510ec274800ead805800400806b8000608001bb045f6c802a080024b2993e8804a0813aad00175480460895819000048800e083ba7f0000ac80ae03c8b00016269d0c00320905ffb0000208022151bb4002c08083330002fc8028080028309c3e4800608044bd0303a8805408010930033c0802a03c42c025808002ab086244848c168204000e08009ef00e978803a080010f010a04804865c7cc00380800ce54346ec806a0801d4b00d74082240800815117ec8800a,
  0x800b5d03fe8880120a2cb4003c08008e9031dac80601fea2c002408052c9000dec814608014cb014668804e0284cc000a01e6480006080334700df14806c092574023a225bd0025e0800a85006534800c180000bc94a64c1a40201840002625b50001208015170b372c81806cb584000408011830503dc807208002c503a500801409fffc900000880821773b4006619d898002606247c005808001df0df7dc80440800a218fc1ec80101859dc00d8080150b00a35c80500343b4004008001f3080041902298d00260801025003238805a080d4ab0002ec802a080c24d0061408012080b5af0023bc804e08007bb0e0380803c061dc8002a0833217000544804c0805d3100bc4c810e08000bf080027705a90101fa089138d00005c803a117738024e22c2f4025e3e7040000608007b50c0f2c8040020a9c002a080718700ae608050080112d00b54080ae080033b2f045c80d20751400012,
  0x9200950000308018080c12b002f408036080356f04c7dc800814560400521000017080003b0f9d21004208012b500858c805a99d6c8000e2db3fc007608000252fca60805c0410d8002a08187370002b4805a088de0001e080adff00124480a066a23c009e080883700023881c80802f2700713880840800f472db3b0805a52c18c000c09bb53f00001c803a08005a70129308012445a4c0006080007108000c521582100d24173cc001e037200001a0bbbd402a008009230398cc83f08a7c940036080305502ca40804681e7e4002403fcb40030bcd81c005a08010c93a141880367f299c000c08011ab1321d480060800d3d00d81880480801c8b0023e8801a08003e500529c8010080061109387c8006083f7a9000438807241856c00ea10f260004a08090fd00b53c810e8651b000a808010035037a0801c080299b00058881742d2d0000442017b8007e0800af30058dc800a,
  0x80042d041fc880520b0184001e0801433010a288092080051b0124c48040082d76300018c80de062058004a080015d021be4804209683000d00804b7700093080060801b830019bc8006080021d32f32880720801387071cc4801a081e3a90003a0802408016cf2f5be882f87bf8b800ae0800151080015d09aa05003808023c5007db48034080028701032c801a08011ab018680801e1c2bd4006402aad4005a754ae8005a083221b0000cc81f8080094300372c81700803afd00530c80d008003050aaafc80b415d11c002462eadc00146ff13400ae240670001e084c77b00016480ae083acd5000068819808001d300bd3882140805cd7001f8081460619640024080059f03103c800463ae24000e0823f150004b8801c150db000200804ac30005308028b68440012e20b83402b008112ed00078c80bc0656bc0022080c989001a28800e0545fc001668c40000fc08ce357000048800c,
  0x80ac1500b5208080080857b0153208058080002518231080a208002c58ed694814c38f00c00460802987001698806c052230000c01ad78006c080001d41e440800c0800f7f003708805a082905d0000cc801a08020e30319c080280806737000690802612eeb4008e080148d0e48b883ea597ec4013e08000c708001c1126a3900e406f75000600718b0005608011a103dfcc8040080051500b814806e08060cd001028807204957c00040285fc007a1adb18002204a724000c035a840086084d7f70002e0802e10000177f6ee48062080019908001df00df41001e0800e5d0b4a6c80167b0b88005c080049d0030a080842204180024057fd0003057a7500016023eec000852ee74000c29a8ec0048479c3c007e0830c4900007083d80e6a20004e027614011208209030003608044068108003008009e31571388018080254f0182088058080015101f0088008,
  0x56c3400180234cc033e239ad00010169b3000302bb570000e08022e500692c80480da81c00060800b9b002c3880821bd17c008608092150003588012031e8c0052085ce570000608072080006b080013903d95d00020c5b48023208016cf028fd4825a139120020408130c10005c88052080235900d59c808a6a4fa0005c0800209064688801218004c00220806c55001080807403ced80004080240b004710805608068d700206c800c4dd004002e3977d0001e648a2c000c3f7a6400aedc83c000ea01a3940096080018539b940801e1a39c4004807ec0c004a080349d0008e0803c08147e300047880100802417032f28805c080079f0c4f30801608002a1030c9c807e0800e7500313881229eb204011a7d8e10012c068798012013341801c22e6594006c0800209049b1c8022080122902b2188002080095f00203c800a,
  0x80384100c6808022080099b00252c8002b98408000408001190390908012083ae400061b6300005c080a32b0042b8801808019790039688088080050b966b58809e08011f537004c800a08bdfcb000018802a08012d108064c80320785000054062c08001c04cf200014080035900cbd8803408e3c63000030800e0863ec009a08000df011040811a1fd85c0092080ce8f0002f8800a068c7c0014037ec4030602bbe001a20800283011d24808c98e7e403a208178c3000d008078a2e6f000760801a6909ecdc80140d1c54002208001af00e23880420800d8734da3c802c03eefc00282a7914001e0813ccd000db0804e0800acf002844801e08005b30068288008080259d02edd8800a0800c73007cec800c080097103108c8012081447f000708801408538f100005080169d7154005c03cfac00760851cc700012080482d23700008664e8000880800d4f06a470802a,
  0xdd1d2c003808013ed0016348162d071e800160f699c00240251ac000e0802069074e48803c080076d0025608022085fb61000084801a080031d007c788046080004907a5ec806c0803c1f0048fc80122b3860006e08419d700026c80220374400008c33df00084345e98004c02de1000263e5e3400460803623016188804204155c025408285ad000064856e0800d8109ebb08068080a74d00baa0804e08005ad008b3c80ba0800f25005bf080280819b79000300802a080028705562c810e080017f4906b080680566c000242d890800345ba2b0005608018b3006434803401d6dc000c065a0c00740804d3300133480100a3234300000c806008009a90266c480360800eef0c4f50808a08018b906231c801208040eb0170e8802c0aff60036c085e1c90002a88102d6789404300801e25008f3480ae0800bc300e1d8803208004eb00383c8036080727f005608801e0803b4007e,
  0x9b89f9000014810608018a7251af082a60a54ec002c08078590009bc803623572000522d558c0032bfee3800180875cb300018880422ee08c011204464000380800685090a1082d408036af009f788074081a981000140800c0803f410018f8803c0dc7b000827342bc000858078c016808016bd008944801c06f804000c080004306c08480900805c77002064802c0200fc007c401664004802211c000e0800af10139608060b435e0007e049ebc00ac0804d5100042c82c608076db006d40800a03867c002022febc003a0806a930002b8811008003fd058ac88040080017524aea88050080149f2552c8808e0800d8555c38c80200800a7b0966bc807e08006492484a0805a0801981007f7c80280880b3700009c80ce05f740000a08013f9003c2480420809deb00043880720800c9102e9d4806008a570f00003c80e605c1e803663f90bc001834507c00d0,
  0x80110b079124802a08010af001ea0807c08001df0800241071389008c082dae70000d0809c08002bd019c58800c082737d000bc0806406f85801460800ffb087be48114819244042a48a8f0000806026000881bcff0001a6937640016021a5000a8086a4530001e0800808003770a2e50800a177f24003c0378b4002a2fa5d0003208010f303767c800addb1e8000e08009ad13d73480ae08021e9001ac08028db58b0003e080090502d2bc80d6af3d88006804235800240802e93000dd0804e08060ad01960c817808202a50001bc814a665a90030608000670bbfec817a74de7000aa070abc00b808253f300036c80180805b79007bb480560a4fd49000010800408103450035888014c71740000c080011508c70880540c5c80004c08e06bf00007880020802f81002014804c3f036c001805ad1400746fb7d400720811e7300035080123826c40078,
  0x8ce75500006c800e08001338e9c5880c6081003f000ba4815c08095e300b38c801608004a900dea8802a34ade4000221c1100030a05770005208070e50018e48072029c58015e0417d4031808013c30c2ca48102023d380024080553d009a70802816bb40001e4eb52c00620801b55001dc0800a0802047000b64804e35fd9000020802d3b01f684800a11eae800440800c250085708022080540d0003548062043bb8011e080091d005634800e26627000de03b92c00e45ecf4c00d008053990013ec80ae0800f310523b08042dd043c00140447140106056bc8009602591405b2080037703dba880e40800869067680800208004fdcb98dc800c080074b00569c800a08018ad0c6c3080200350f0001808007611148e0801e080249b0020848034080119b003ad4804e08016c31a1ea080d80801cb5000b70806e0807973016874802e0801517202218803e090c1c0024,
  0x8386590000c08014040ac800d01ccfc8000219e7dc003008001c10a373c8072bbf970001c08067270007c8801a04b91c00480800959004ccc809408066470062c4800608000350b8e0080740803eff00048880940809c67001e90807a0606bc037050a4740002072bf8015a05a68402b811a8f400500802b6f00a214806c08000d30163348058080244300f21c801e08001e72a9db0802a0803229000e94809208000df0121a8805408021af000c5080ac03181800ba08000ad0152348062080138703eae0800a080024100636c8014081ee530000a480c00800eb10f053c80280800059080012514ab05014408037a90114e48074080146f001e8c804ec612080046080022308007510093fd010a0800a3900ec7880600822a27000d4881540ab540021c0b10a8013408003d7092420809a068b2c007808001a31aa474823c08016af002a04804e0811a73001088800a0800f5941baac800808232bd00008c802208001850460808036,
  0x806871014ff0801c04a4a8002c080c367000440801602ce7400060800751009d08805a589a94003e5518e800a62d0024002c06752c004209af53f00001080286e2b60001e08010c100261c802c0371740076080337f00e6a08044060e6800842b90d0007001de50035a08034f103672c81340800c1161ecdc803c084cecb0000bc823208086a50007f8819a0801183010e1480901065ec0028081ce610004d4807801cbcc00960801087005238801a08001850341fc805208130af0025e08008080549d007490802a09b98c00060939f310000108016089f6350000b4802a0811eff0006f0803e0801b8306c31c801e0802eb701136880060807a9f007e2c801608000670666008020086db07000040804621e51400a808030790089ac81c80803037009e948372080163d0026708156080028308002ef0086ad00260801dc501c3b88054056fb0001c03e38800207f08b8007e08003f1028ba4808e,
  0x1c8e08022c0678300006080018d168e4c801808004451e9aa4806e2597a800b8dcf2d8011c0802cb3000a90804e039d3c0054159a6c001e13acf00010057990004424e798005a0268b4000a0234c0002017d400004615afa400123de390002a080c15b003e94802608008e902321080a0080022300a4d0801a02d6440400080bfad00159c808c36fd9c004c081ef6b000e048006081417d002580804abc764c000a08f9ea50000188090065d78011a6d787403ec06cfbc003a080006508001150438d90020019eb8000a0981b4002c08010030734fc80049d27d4001a09fd90001805af20003c083b113000148803a72e82c000e087ce8004c080b0510007808002080366b000e8c80520801b73000948800808005cf589178803c66505000f0020450019c0f691803f85e5128003c,
  0x80356f01ce4881a0080283d001d48800a0800b5d890c64810a078fa0004e1b9c1402fa174fd0031e07315c007c44331c01220800fa10047d8803c19e8e0000a08006fd97025480300800f6b0048e4801408003fb0039bc800a08004cf0089d08044033398006a116d3c0006027d080030dcd7d8003842a538000a080bbb1001014805a08002874ad3908032181f34011e080d643006db0813e0d0a1c0002080006508000c71da97106a608005a7490614802090c5fc007c080013d49bd5c801a40dc480012da3ec400161ab75800381c9b980094080014b0844b0800608059e3000ef480240855b5300012c800e080346900124080d005dd20005002e88000101931a0000273fd840052080040f004a28808008080c9000398802a080e23d0031dc80427a5a20004808001bb0a591081360801813012da480ea0800175012bd0809c08000590b29f883c8,
  0x800ddb014f008336080170905d26c81ba080040f2aa86080321ac1d400220dce1801080802d6500139880ce081a84008e1d7db000de1800007bf723481700807a1b0073dc800c23d94c0058080017b03ad7c80140806dcf00224c800c080010f084fdc8078026ac400341b05dc00c20805701005cf0807008030a30188d0805a0808d0b000e4c801e16bde0004a0804a7d00fc7480be080082907f0b081d0034d90033606e53c0162080184310a980802807f83000540800517002c588006080249b08760c801e107c4000360803cdd03a6a4800208038ff000cd080280803ae102e680802a080024100fbc482f406da64005608005fb00d528801c01a2e000c6c30924002c081e99b0008e480043bc094003e04fb28008e080576d00a70480140800dab7c0724804c03a08c007e0245a000440800dd50012b8803a0857a970000b48002083b9050000e0803a02a6fc0012,
  0xf9578000a081b3d9001e8480ba0812f310005d0800c055de8000e66a89400460345f0001a08006a3005fb480180802dc5011cfc80ea08008290682d880a082486800f05fa40800f0080017b00aea880240800209030e70800808017cb0016408052080552b00f9e4800e0810bbb000680801086aae000da089eafd000034805a100002526f66880a601b69c000e082c437000170808a2e3c0401de080335b00e7c082c008012d1002240804c0800c91323b6880060973b5500000c800e2fe88000b80800ae70138f0800c02a1380026080491901984c802a08005c90701188064d7139000080800137080016f00f6810070087e0830001208126080af4f00015c82d208002dda2a490800a080010700e75480260b40b0001608c712900003c8002d423a000520804f91001d1c808a20db8800202cdea8002826b338002608240fd0001dc80600800b47001ae4802a090e98001203c0bc002a,
  0x247dc001c080246b000b94823c0805c1d00085480540d484c000c08010e700170c804e0852ba900015880044bf8a000260cc59c04aa080092b04d540809c08001b7015bf88028043788002008006b99102b8804817e9d8009a08491b700018c800e08031b10006f88034080018502121080f0080f0cb004f5080060801537008cdc805a0800b5d038e50802a5a672c0080080609d0067fc803a02bb7800c008007c312478880622aaa740024080d4e100658c80241348cc0076314cb8003e0d0714003a0809f3700409880a42b0370004c0807a6500fa3880180806bef0002888020080c917001b688078080050300cf98805a083f6ef0005fc81d42d42ac012a6f817800f20310cc00d008000bf01755c806c08013d90216848068bfe75400f60974b0007c4ac80803a80804609026808800601a7e4004e0825543000c6080301db140002c37a72800a8,
  0x8021a10011ac802405f5d40006667dd00062040a440054039824001220d6e0004040ff2000240a6f68027e19f0e4014208001332a5328804a080082905f98c809001b6c400c40fee8c0008080052f005df480b279a0b8002c0800419038b10803a039a5c005001ed6c004c01a28c014605c428002211e43400b00800b6f02929c802e8cd40802e806bb68014683872c001e080078d17494080760809031000c0c80184cf1340012080004f32fa00827e080028700f9ac8042041680003a080c7ff00036c8026080005309efc0801c080055d009048803c032670004850898000ea08005ab00efdc81be0803865019a5080125c504c002801d6340074db245c00180221740004066ad4002a0412380018080011908002c502bed9001e03b6f4002c022c3c0042080033b04de008006,
  0x8001f300b65880da080199301307c80064370180028132768003c060e10006208005cf02f2cc800c022364002208087c500c2d0806808029ab089a20800a080007f026bbc80081f8de400180805897008374808208006bb1147c8808c083e6a5000070800a8b3c2c001464e8fc009a080002b0869408056080010118539c80540955e400600c3e9c5000004801ea18930001e08bf77900004c84780806811004b9c80b4080059500530481a602d9100048080701f017180800608000f108006d3020b650010191ebc001e8f20680096080134f35a2048008320b64005a080f2db00033880063420a4002e5da440000e0803e110009dc803408024a10ec43c80360800083080045d05c73100e40810ca30017588008030ae8003c081fa69000280809a08022ed0009e480c652be4002e4125488002a08021af02893c804608002d701eb28803c0801a051ffce0807402c768001283c6a40028,
  0x4a109000060b256c00860808ed30016b8800a080b86700732c801414006c00580800097063894802a0981c190000188032082b6df0000ec8010961b5400320802d3b0648b0803408001bb2fdbb88068037ec8005e02976c000c0744b40008084cacf00004c80220800bdd019d10802008233fb000070804201c46c003c080a5e300071c804805e9cc008e0824f8500046883b672ef9c0226080ae59000b10801a080d40500777480f0080e1290025e482b208003a1638cd880120804ac300476c805a082026700148080042551c8003c08001a3253e00801408002dd00b5d8808802cc58000e2b939c000a6142f8000c53718000320800edb0012c4803ac10758006c080774100249080a42dd708011e080bfe100021c806c07fe8400422dc510002408063b30046c88212080382102ac7480720800f29045260806012002000e4175ee801c6197c7c017a,
  0xc41910001e08209b70002048026047e48002a0804aed00486480100800e7500855c802a89eb000060259440006008000a30800119018481015c0800557b5387881c20b6a9c049e08444d7000198802635f864003a081b4150001688014080357d000fa0803008000df08000e30596c10004080902500376880080802225018ad880460201840048084c36100011480261b81400058455610006608679070000b480e40812c9500188480b04325d4001e08008dd82f6a080120802f0b03638c800a01f668001a6877cc0006080affd002a9880a0024ac8001a0800e091001bc800c020c540058056e8c00440ac57400360805411000338803c08017d50091c0828208015170b59c480120803c0d00d208847e6e11740024080850d0016a4802a080032b68cb8080200991c0001e080204d01c3ac80243c3964000408005ab004044807a0802a97001340801e080043f0800611004c9500360802d490394588004,
  0x8003f102df34809405094c0080080a7950027d4800408201a100084c801e0838191000180800808006fb00c35080120816cc100014c855208005cb0d833881a808056ff0002b88042080e801004434804a022340006c03534800de080071306e65c8040369a4400480800805005d8480de1f8960003c9e323800480802c17025c08801e0838a4000808653bd00013480485184bc001e0800c0b07c64080b21da924003808000c708002dd0cd93d0004080562f00093c80a806b88c00260800c310145b880061dc7f40022080e243000648800e16db940028328d64043a0378580402508804001601c668001e080011508001b703ad65003e2692f0000608140090029a4804e08032ed000bc880047f158000300800043100006b1478a101984fbdb0003803e78000965aa51c002e080b5bb00340880089dcb68000c2a55d00004080363b01c0388018080118301b6d88024,
  0x27b4000440804c73002b488012080aced000854800c07f2ec003c08009fd012df48052080742d00036080081dbcd001c00813cdf0005d080f6086081d00006c804208002a5076f2082be46eb34004208023ad027ea080f002ca00031208002872461a4815015569400327109f800180a79980030082860300027880060262c4002a01eb6800220bee6c00320800115015ec08036230cd4000c08008dd5d316c80360801db718bb7080600800047038ef080700800167024c90804e08059e901c944805a01fc20008c080a03900dc2880480499e801ba030b7c038c0803835003de4801643950000bca65ea8004208017e910c0b4800408910ab000024801a0804e910039e880ac0800fb5071070800c08005290036a8814c1261c0007c080025f22bdf88126a825a4000c74f64c000e080668900708880240888e9d000100805413d6f80016619be40020,
  0x80006d70fee8801e080241700155c80223790980014cca660005405c9480034080570b0060f0800e080c8e70092fc806a08095050007e0800608007790024cc803c08453d700003c804a08000c108000c50379a9001c087268b000150807e080b6290004448002214df000340831751000408803c0945f000329d02340046080305b0009c0804e080032905a12c8014080201b001a2c80221726f8001a78051400302ca3ac007008014a1274d0480680c14a40078080495500040480281affc400aa252220010232bc3c04800818f59000874820e0803d910003c0804808008dd0dbe10808408002bd00e148801a08049e5000dfc80587fd88c00c008001b1080035503645d000c56634c001208027b90191b880300800139139998801e07d5bc00140bbb44000a4d8e30002a080007f08004c701e745002c08006490044ec8112097260002a080096b00254480082aa43c00422db9f8001c,
  0x4bfb8c00660802dd305eb50804e07db24001004080c007408002ab00eaec801c08018fd0039cc804a073fc0002e0803bf501815c814a019fb000a408728e30000388076080f0ad000a14805008b29db000014807c080102b0478d48050080b23f000c7480580317c4001a0801039015980802a28d14c0058080012500f48c800c03cce40002080006b1b80e0803a080015108003010223bd0008107ccc004847640400ac080001f0e523c801a49ff4002505339a0011c05d44803e8080b417000768821808006c54eac78801816a6c800180596080010025098001a08fed31000014801e03b218000a08000b301fa0480660816a95000b2880260807fcf00044c80129279e801080800e570016288028080224b0228d8801e07aafc00060801ca30027008024082d28001a08002f5012e4480581a925c01a01ae3c4013e2647280328085d0f100025884a0,
  0x364f000160752c400320a2da0001c03b928002a37788c0036075c48000e08065a100320c80540800ffd045634806a122d30007e1268ac04988bc554004e080433700991880380800ac1024698807808005990f1238800408001bb06dfe080482820300098080191b0064608016080006d04b81c805a0800287084780813a080095529fb24807e080153d055db08178080016f08f8e080260802113002bf4800a080021d448740803808faafb0000108096080055d00ab4c806c0cc104001c8b0d1c000208d110005a05bdd401060800709006d50804a0805a6701433c800c080014b02326c800c03130c003c08004a9d488dc80a0552d5c00480801ba705c8d4801808092e7007aac801836273c002608005090058e88018352538002ec6cce406a850b404003c22df0400120800269aa7a208006d8f26400140824c3d000e448016080006b080044f02bd410062,
  0x800b89003684801a048fe800300e5bf8000c080025f02c6e080540802197057908800ad24dc4003c0802b3d001a4c802408001399e4114801a9d78300012073ffc00100800c776526bc85a60811b63002b20805025738002b08398e0003e09b71c002a277970010e08069830046fc80c00acbf400040801723001c8c80068e8360001408012290b1f98803a089e5e5000054801e7d2ed800aa0974bc00420800287bdcd30801e154a74000c1f01e4003c7be24c00160802f81000a08802a200b8c00681d45b40042178b7000060831403000514800a08001b701a310800c081843f0000a88026033e8c001e0803e330005f0807255f544003c0804937008e3c809c17a76400660802a010014b0816e09ac3c01800845f7f00046481500b9e7c01b00416a400faa172a0002a08014711a5fd4800c01e3b400c2,
  0x803d730016b881ce6871e4007c0802333003ce480060800bb700d368803c080210d0096f08030080185502b290800c18409800260813a3f000524802ea2ec1001020f7674009608012b300228080080800377008e308004020538001803b9880098b03768011a0800aed00abd4830c5615b402ee0800a67003fa080d2085cc40024080a86d004d24800408051e3000e94800c0dd6c4003608005fb0068e8803c2edf700042080069d0064d480060800251080031d00b5e100500818e7d0008c0803008449410002e080286d75500086599adc002e0800b6501f5d8803203764c002208005c9005d00801e03adc4001a0807a690004308052080005908001fd10b51d0276080000d3c4b00c0a4080300100060881b40800949010ef081e8080091d00878080e808003550bb530824c08001af04c218801408016450ccdf0806450b0980014080015b080090700c501004c123eb8001408f6a19000040808a2665340010,
  0x801a2309e0a08014204038001643b7140032080006158dd88802a26f5f4003056857400280dfaac006608002d70189188084088890003c0956e8005014765800061e9d1c00f00802fab0062fc80ac1ebd0c005002825c0142080bfa1000bd0844a080568f0036fc818c08038e300096c801808010fd00113480140f7e3400c4d99a64002c774ff4001c585174007a0806fa30002c080100743a0000c08208e700115880a408005fb0140c080429808b40018cf2aa400220800f4f027af8802a080052726e0bc80089a601c00f608178e70006f8809a02064c00380800b1500412c80220809301000ed0803e0800fb50c83d4803a08ed9c500006080320dd344003c080122b0017448024080415904060c805a082ae6f00012881c8082215900020882b00801ae3000dc8802c45320000fa08003973d6eb48020c0a0dc001c08a7740056,
  0x2d72000480907c3f0000308074147ff8004e1930dc0108cafe64022ea3a3e0058e0810453004c9c80960802f29000508802e306d5c0002b37dd8005a08001c900832c803c1b8b7c00460b004000180b00d000240800d552140f8803646d1fc003608dfc8d000030803c080006d0f2a18803c08004fd0def008020080010708003f505c6c1001c0800bb9001458800e41e8f4003008008290413d4801608021e901c620802ab5518c0018033a74002a080ee4f000258805c080008b0800133020f51001e080092f06dc848016080035902086880ae0917c400184550dc0276080029300dcb0805619e11c010608020e303ef5884d004c0e8000c08010e718c50080240802681002af880402c82780072c74d0c000c01e0b4000c42d5b400440800071043d14801e08001b70b4460801201dabc000c1f46cc00280800f7f025b0c8174080183b0038ac8006,
  0x80be5d00071880be08013df001074822a59d178000a2b67ac043e08001b11b8f8880060252fc00b00fcf94007c081773b0008c4800e08009e3044ee880160819db9000474800e02bd60000408024f5004a2880140926f000286602a0001a0f6b5c0012080ac150013b880d0080cb53000438807a330c74002a08001330459e08058080253100075080ce027964000c06953c003acae6d8012208056c001608007bb0056b880960800eb700189c803008004a9688df480962e7220023408007d30860e8844c05056000ba0800bdd002b9c80f6080e07b001d808004098b723000018805c0801d090053c080120dbc4c0034081259900030c8080080027701cdec8046080aa71000648800c8900d0005008016a90f0eb08034449928002008045c7049028804008021f500703880020260fc001c080008b080014b63966d000c023c94000e4a9218000408000e50800377038cd10018,
  0x80007f08000b522ada900020802027000754800c05cc2c00544822340060083057d00031481de1000137139ab8805a01ee1c00aa0c803000280830b410002408030080006d08001671a1c61005c066bc800060cdd74001e0800295a1f9208004021cd80078073e18004e5c2c2c018608002c5051cc080d402d238002408008cb086930807e080e2bb000c14803a146a60016402796802e66af98c00f80802345090cec821c08007ed00c61c800408006fb011004801408001c9008594802808003fb019eb4801a06cfb000360360d4003408046f9000f8480740800509074b9480de0800dbd003338803a01da2400181be0ac000640d5f8000808019b501d078802208008270687fc800801a1bc004608716ed000078803009879f70000188086553ccc00100800281090a5c8066080001308000896180010072080fc650000e4801a02e2e8006409bfa00018266fd00194,
  0x9b6a2400140800883002fb4800419a7b400060803995072c00801ebe860c0006b17de8001e09750c003c09053400320803e1d0022a0801834d45000360c8b86900000480060800f4d00452880040800d690018f0806e39e624004e08086c3012db8803068d488002e0803c65005f94810a75f5f8001208001f3064d3c813812300403f40802c090113f4805aad0718000c0802203066f60806e0d5d34005e0803d8502bfc881c808058c7002298806c08001610125a080204f05a0002208010bb0060fc803e0802417000be080362721340010080002f2452d4803208000b337f69080040574f8003c03ae90005034f4300136080bbcf002d2480080800fa15f9744805801eb040098080085f026e04800a0800b470099608078080383304005080140aa6b8f000008803a080206303c03c8030089a26700002480ce0800517ca65c881cc0800841792cc0809e8576140256,
  0x800a7b00cdd88196081ec9b0004ec801401ed8400a0100002b080004f1e2bd5002ab8d0a002fa01d51401f80803707005e8c80788366f400249a5fe40012080028d6e9ee0806208354af00062c8084080163d00232c80100800f0b075804802c081544300034c800c080134f00e93c8054057d9c0024081a85700041c8040080119b001254800e0803ba500824880580314e80008036cc8006a0801f8506003c80620800cb30034a084687a855000280800047080008304e841001e0c2934004413d27c0010129264003c56fa84003208020ab0630808018100002b2da99080280802737007200803e0809d3d0001f48172067f200090080002fb0688080684e6610005a088b6390000a4800609591c300001080fa134e14019e080157f0066c08182080285d001fe4800608000d303e5d080344088b8008c08001e7008e70804608011691f8c3c806002ee2405f608014e7001b688024080045500a910803a,
  0x8003590f9aec801408003476e3764808a321260020e080317f00f0fc80a8086a14500018c81100800755029cec80a60800a9735e3c8804429a88000f00800e2700812081ce6d11a4001c08016af02258480360800137057720801272342c005c08032f300331c80a20443c000b230747c0060030c9c0054080023b010c148026080015107c808805808003c70d0e48801e0807e2f0047c48054060564007e1b0798004a19bbd4005a063190029e08000e9075b04821808001b77643fc80040802cff0059ac80b002140400160801de10011d080180800833015f60801a3b545c00280e784c000c08000a35df45c800808001d30a4f9c801639f018002408007551d850080860801f67001f6480300800a3d00763480280801093016314803eaf4098005a0801b7f00357480280800c5b2a3abc80060805689000e58805a0802ce100153c806e08001eb00d0588066080350906cdcc819219ba780138,
  0x291404004608009350018d880300815eb70000d880561e5fcc00060800a850b4050803c08001fd151328802a05804c003013c054003a080075114eb3080b4020988004a080107303071c83961abdc8001c090210002a10000357e1404800e84c020005e0d83b403440bb07410000048100080029508003b3018c5500840800b5d002b4481220b6db000060d402c004cb2aa9c00126d6818000c0226b0004408000a7893768802a08005fb06f7e4801c0800b6508eca4812863c38c00640803a2b017ba4807e0800337013668803c08a45000aa080581500415c819026679c006e08011454324008004037c68000e08040bd002254808a02d758007235f38400120fe44002ee0800061080006d07db4d0138080f56b00115c80941d5cd40006080079f01e6c0809c7d2de8006001a388000e0805f3300068c80100804a41000924801208000590514388066,
  0x80349d021c00801e08248e100029480128762a000020800acf00175c80369121f0010e081fb5f0007c48118080654b000a2c829c08080030027a4804808e911900002c800403c08400740807b770007348046080004f6c07e08062080b9d100028c804287d6480010316788001e1c614c001a09cb080018080020904dab88022111f54002a0591000548036c50003a0804e790007bc80200806dcd00084480c008008bd08504c801c0801f7b079aac803c60015c00260530c0001201a1c400400241d400bc0800f5b00114480ee021f780282084138300003c80020817e31000bc0801608133d300024c80180827ba70008948024196584000e080078b00d780800608a2a750000ac804cc2ec8c00320800397036c6880b802b3f8005660f61c02be0a2f2000ba0803a670306bc802e259e900024086628002c0e2d50001209704c006c,
  0x801541006e64806e081364900039881bc080010f080025f00daf101ae08291a100011482c60801bef03fb48808a025f3400be094f707000018801a04c3cc000a072690002a1bab84003e184120004c08007270062588020251048001c0801c8d1463d080960816e410001d4803e0821ac70001b880480804025003ed88088080058f007428806e2260f400100803d9100a85480120800aaba3bd38800608026530bbf74801849c56c01320800ce30021a8822a84fa4c00ac080257300b0c48396080003d04473080500803c650698b08006040c84001608000e31451b880300dace800020830ed100008c800408001152a7fbc80a403617c01c644bed8011610345c001638000030800049644e8100440806db70002a880180802c59006f28803c080026574e630801003f570001e08036f700189c8066cbc8f8001a52a30c00f02fad9c00d834c34c01f20800c11001d80818401add8003c,
  0x801e6d000c348052080022d0a21b08018acf8c0000e08094c30001ac80ba131d100028291660004801e4b0001e43614c0036202f9800240800371006ea0802a0804a1d042834802408173d70008c480240a8a2c300000c80120c8f58003c10d5e000740a0e53d00000880721f0f9400100800a57a7bac4800ea98988007635cc1c003c080040900c7ec836002058c015c080dde900017484983533f4005c06a5a4003a350b20001408057a1000808800c1a5220003608003770311e48018080630d0038b4804c080060700fc0c80d81e2cc400082ccc8c0024080cf37002c5c803008019db08051c801c08003136edb4c80300c3cb4000208009f500c41880123d640c000c50844400d20800e7132e3a880e40800287319580812c080118d004c888066082b483000604801c08042610006e480360602b8004409c3b0000408003fd0274088132,
  0xd8c5f400120800191080040f019a2900440ac16005700800b57002800802a080046923590c80460808b21005760800c123fa8003c08e549f000030808a08146b7000204803208022f7001e98802e08015050015e4800c0801feb000b7c8012080fd990001808084080e0270014288008ce298800220821e9300053480c603fe580110080028102c438808a571da4001c9dfdf400020800cb301aa6880160801f1b0035f48008080016f080019902b175000c080501d00113c800c08c46400120801a6b09ab68808a288df4010c080cee3000a44802a08101bf0005288012073aac00920827d610007f080040b947800360a94c400441071ec02740a955402ae080004308000471c3cd101da0808891008dbc804c345dec00ae0803c0d005e688054080076d00204080200800be10077008028023610004a0520b40010080052f7201ec800808f84c0070080051501e66c8008043bc40078030724003c,
  0x80d6ed00035480720800503028a4081ca0800e87002b34843c03747c003208448f1000070801cb08c980026670ebc008e0804db1000510815e3ab724001e080063d007ce8801c02aa8000020801a05047344801c0801c99005604800c08000bf08001a512ec1d0030450984006232b228000a08003ad0140f480560670a8001e08240650003f480240800223031ccc803408002bd0177e4810408145c900142c808e0800bb91ed698801a08006790034e48436096af803fe080538f0159dc800a0806d3f001d88804417f000000c08000ad01fb08804614c79c000e0460c0002e09b8d4006c08007f7d2e9948024223704000e1259c8006408810230001208038a76e70002e08334c00120868d65000150806e21421c000408000d30e643c807e701370002c08032350389188084081a6810000b0805408012bf1d892881b40800e570013e0806808f24890000108018080062b015620800a,
  0x76ec7800ba0a690e100000c80a42c1d9c00220800dcd00bb68802408001d300e8b080840801537132e28800e04ba34001c0800c11054bc48024069bdc000e080b58d006ad080c0080eeab001390809491e558007849462801a008000b503b6088064232bf0005c08007cd001d38803c08002f50087a080f0086196700014080641b0be8037408d1700018080060d0039a082a008004eb6fcca0805808009eb004410801a6d57dc000a0818d750001f880120802bcd016c5c80240800f3126d60c800636f7b000440801b410884f8803a084c09700012c8014080003507b7b4807616cfe000382a4550002e597054001821c5340008cd088c001228c490000a33048c003c08007ed3d494c801e0809da900043880de080314500a50c8002c0ad08009c080169701d8d080282477a00026080034700df9480d60221b80078080385f024318815eb3e70c004c,
  0x8007b500660080480a00500014c5e92800400810073001a2880c209bcb400160800abd025b48805a1542e4006e08018b9000b68801c3e79f0002c04829800061d1b7400ca08009fd3b8008805c0800c895e3160802408004b10468388034080011901f950813a032f5c009ad55118005c08013ff0e777081980802e1f0408a0801008cf400006080027708004250069b50008080d6c700263c801e08008590097d8803408005d1180d8080480c20d0006c09db48000e591d5401260802abb01a3908010080004909567084385ceaa0000647d63c004803ab8400302dbcac000e3c3ba8011408000b308d5e0803a04505400600801a6900b0dc80180491340056092e90007e08030230030d480720805c4d0019d080583eff4000961da294002a08003b9561cc08074080c9970015b8804e08005d1012d3481b00806bff0003ac80a208091030012088010,
  0x8000c102dbac80120802113002328805008101590002f8802808018ad011f58802c080483d0018e0802408008053af048800408004fd00c4b0806012ea3000202349b0002e08007090089ac80180803a3100066c80320803637029f2080d008001d32277c080026953e400302156ec00300800fe901c7cc801004b1ec0018084eeab00015c807214e458008c080e615000a30807e0801c81001f34803c066104017808713d70000548150080ba55000834801e08001011293f080a8080222b001aa0801e0800bb901e084803e1d337800300803059001aa880400809f7300022880c608004eb3d24bc816208004cf006558835a0b9d3c00780802fed000c24800218523000780802f57002fe0804e0800841012a4c8060cd4f14001001e6fc00260993880046080371b017eec80480b685c005008011e7008dc4802426131c000c08200470000bc802a080100f0207e8802408018eb004ba080722508f4041e,
  0x83254007c650c1c001e080085f00211880380800acf00236880069c8e34001208010c100a3d8804808067cd003958801886a2a8001c034c5000380800af31a64a08172080030102fe14812206552800de08e059f00001482580800305080061700510501bc2c468c021c080033700a6248028081c1750001bc8006583680004eca7d54003e08001cf02f87880960800e5901070c80220800fd1001a5880e00800bdd001be8800a0c7d4c00181e8c04000c080149f00150c8006080179f004bf0800e04c574005e61aad800482e2e5800180803cd10505f880c8080046300dc4880460973440036088fad7000030802c0890985000038801c080000d5f4f6080184c6f5000240ccee800360803cdf001ac4804e0803c5b009360808c036ec8001c16deb00002026f2c004808370b5000674800a61f09800120f2f4c001e01d4a8021245b7ec058c,
  0x80074fac1a18806c08001cf080058f012fc1002c0805c2f00050880761202ac004408f3293000064801c079fd4000c0457a4000eaabb38003a0b190c006c0807211002274804a6cbe2800b853731801b8055ef8023e4c74b400b608006bb0870e080e20ce9dc00180800469312da4804e08001d3030210800c0802f8300a72880c80802795001b288108075b68016001df88016a0805e8b008074803403243c001202590800260809167000dac801c0801fd3000f6c800208def000180cbb40001c0833dc70001388074055ba0003480f3b800201324b8020eae765c003e08008a50abd6080580e72d000380c2fc002ec08142db001a288048086d7c30001f880a805a9a8008a080340f0893dc80dea5568800323d0f8400100947040018080032b0432fc8096080093500b11880060e8254001a08366490004b8801e,
  0x80c30700623880de597d0c01a40806c5500028c82201c151400060800a4964afb881ca08016970020cc834608016eb01a1a880d4034bd0000c0807063015788800a0800a67118734805402331c0020080399b029374806c0fe0140016080059308005f30065b9003e81e5cc002e11b620007a0801ef704252c80160805b3d001500800207b71c002e0800f17352e60800e083471700014c806a03c4b0000c094a1d5000018801a080021d99eccc806408000490320ac81c8080049d05e044807408047bf0009ec80180800907002324807e6e165802fa0404ec043e08024cd01043880cc6f683000460e5a04000601b0d8005c54eb60000a2f4cfc00082ff26c007e140d80001c080091d0e9dd8801408002e3010fa0800a0803029006e4c800808013910b552c8004306ec40042080006708001c907aa310170833bd0004208003fb080044f004185000a027dc800060800679011ea4802a,
  0x6926540070080549100bb7481400801f4b03fa1c80240cbd2c0040383ea400241c42ec005a080004f06817880020800dbd001564801c080003d06a4dc8020080197925cae4802e08002ab00c630802002a170008e080142101338c800611fc280006378ce4002408016cf03cbf480080520dc00520c5d0000320782bc0064080006d0b52fc8134080028701e07c803c10003550231c4826840ce6c002c07a5640022080227f000e588092526bd4004608052e500094880de2a669c00c80801bc501f0f48346126c0000d805c370005a4fe18c003c0803bc300c21c800612c4380014161890007008019310513f0802608006490038548018402ebc000402172c0006080026b8de880803608000a703a3ec80a4080163300437c800c3eb4ec001e0800a6f41874880180580d8005408018e5053320801c096e88001401d740000c,
  0x80127103beec800e03b3c80016080820900a80c802008af70b00001c80d207a3d8006408010fd05d3c08002968374001c08038c90024e4805c0800ffd003514804e057190003c275758003a05db4c020608045bb0080a883e85da06800063ba8640018268614004208000fb08002810710890038080020b019708801e0869fc0046080017f0359d0805a1d05ec007aa2d46800e808000e53c8aa8805003749800ead123f400162500f800a43ccd9002260386ac009216a620007008007277d6c4080745e25c8001608000c107e4148026082beeb0000e0802208000610f3ec48050081170d000bd4807804c624001002acb40084080085d494094804e0800a6359f14881803aef1804ee19c57c00240800fa7014bf4801e0b7728001c20aed000200856abf0000508096080217d00d8a4811274cbe000bc399218001e,
  0x8004630046088002080470f0369ac803a0801df5017e5080140368480036080fb7d0013fc80641cf86c001e082f5550000a8803e7cf39c00040800bf516bfcc801e08000c143e1988020061508004e63d49c001008007db1b5b8c8062056458005a85e05c001e080026b3b886881ce0808fb70011848396041ae000ee08006652e8bdc80a4080a079000c7c80460801327003f90810e080008908001a33c55d5009c080030500cc24801827228c001a08042c50005c8801c080059f26298080200800c5f00dac080d008009a900756080aa0f591400b80aa6dc00248a417c007a08299e9000aa0804009f4e0000e080157d03ef74801e6ad278001608009a3373f5c804e08005e7017d00800208030c7059f2480160810b61000150811002d1100178024540040808000fb1f6c50803e2db32c00040865dcb00009c80fe0dba90001608000a78e74b480b07d7e2c005a1141d0005e,
  0x2fea4004e0804859004f988056080118d455ffc800a102888008626371400cc24bc6c01d410b65c009408021b3002f0480ec02a944033008002e702f224800a081286b001ba8800202147c0024081193f00059c8046100001f5d6f90806e080018d1678b4800a08f3a000720800aab0015b4800c0537cc0036080332f07a7788078158418003898dae8009a0881c0100009c80ce08f018002e080111501c50c802a081b1b5001038801a7a9c9c00b82e7934001208212330000f0803e0d49d40264080081503186480460800f4f003d808008121cf001aa08020c300557c8022dcc8a8027c08000ad471060804a08002415de7a480060821a79000440800a078c9c0036080011950a840801a15fa6c007c0801183006ccc80800800115060ff4804008040b100ddc4831a01b56000f0080089b02900080401b6780001e083e42f00039c80f02e39bc007e,
  0x8042970027448096080108500ce00805a059444001c0800101020f1c800c13e18c002072511c002208106510003a8807808070cf000a38805a0208ec002c97b55c001c08009f7d95bac800e0804973020678804c6d1eb0022408001bb015a2881c80a8118040e0808f53000584800c08598400600819c130001048066025bc8003a08023030142bc800e745808007c08078e5000390801e02280c002a080027702e8608048082409d00027080960207540042080008b034e60801a0807bd30041e480307760440016c01fe00008080f9cd0020b0809408022e50805988072080055100b424818e2e66d800a60801c330008c48372080341b00bce8800c521ee000382d44900054083ecf9000058819608000610300b48158d57f84003a5badd800080800419034658800c0801bd7000cd08018080021d0800377014121000608002230086ec8004817884001408013d900ce248010,
  0x80f6350001c0801e43c7fc006c6c14840078095fa2d00001480281e4efc03de08055f302ffd080b66e8b9400480801c7300205c8036048db800481bce980034142d70001e2bcbb4009c0800c0700312c8090080055700d464801a08a4b8004c8701b00014125b18007c0a5210000e368494008a0e4b6000460929640044080076125f114807208013270065a880600734c80022080b34500284480500800f671c056480e40808207001c34801e080122900aa008310087ac99000120800e090a34026e8486b800fe080e5750002cc80220815fc500013880d808009ef4c7928807208249e900015c800c05add4004e2ad620003234f07c00be09318000901811a000240805c6f00079880240f471000321a8afc002e0800347745d10800e15811c00060800257c23eb880120322ac00ba27ba100012,
  0x80029301809080ba04dab4000c04bd5c0012080652f0049e080608bf3e000060800281cd763480024438f0007608046cf000a8c80440818b530006ec807e08000ef155ba0827a06e34c01dc0ff194004e08002830494488006a14b7400160800c7701e5a0806c0800d212c4ee88056038ecc001001c9bc00720801ac9002598809602dd74002c080002907cb1c8010080026500d4348096080042500706882f408001610f32a08012a9e98400b01902c400060a109000160800d130204b4802609821bb000028804e0800bfb009ba48060080832d000cec813c0800de7437f4c806638b488020008018d904b368806a0496ec003e0b517800780815e9900060881aa1216cc00ea0802f8302cc30803a06291c0008211804003c78ee7c002a080044520440080221095e400180808e73001b0c80ba080038f03d9f88018509058018c08151130001b08008,
  0x8004ff10ea6880fc08001f708005a700e97100360800c0b19dc34800e79cbc800409b221800300829d230001688008098a680016080577d032e748032a55d9802580800f5b01ae7885b62e365c002a0800eed37d2688032081505f0002a48010142b0c000c05d2f400061d3af0005614dd0c00540804dd70069bc80900801dd7000f948120bdc16c00640806ef90015cc800c08018670082d4803e1ad4000064080c3cb000138807808006c5024d98804208aa5c000e080062f0107c8813e0814539000164809c23ef6c001e090148002a08c0e9b00001480dc02e64400de080258d001d70804e086b4350000b480fe12600800f6081eb75000604803c080b33f000e2480a0080006108019c810405b8ec01fe560ef000040805e390005e88012080008904740c807837d9ac00060559f8001e080751f0131f4804a080b01500185880840800b299cb0f080820e742c004e,
  0x5088a8008c080fd19003490804e073504000c9b6e1c001e08002f904aa4080100800b8d2c8da08098081500b0007f0800c0851a8003a08199a5000264802408026ad00273c800eb70580007e1bdf6c0040085c5c001a080118100265080040809e870081a8809871d848003a080625100c204804808032d1000cfc80ec0283fc00cc0800cb500128c80585354640048080010d012414807202b80000d813077000ae080815f0003cc80500802bcd030ac484fc0800035084dec812608001f3019ad0800e0800337080035f00d75d002a0800883087220800601d024003604fa1800242e4d20003008017c9000980800a5f62bc0036080004f08002e30c5a010024080026b006408804208001eb03ccfc80620bb0900042094c6c00b429489c00240804dc900964c805a08339f10001488040ac15c8003871a9c8003603782c000c08002f900d174805a086560001c,
  0x8006bb036a0c803c0c66bc000c01e514006c080760f0013ac80d2086f0110000d080063cee6400180803637000484811e3a1c5800305253d800960b26a400b603c74001c008033670009c08008c930b0004608016f9023fdc808c08011a70026d4803024b4d4002a8ada1800760800a7500ba6c800e02abf0006a0803ca7050184800608061cd005c70804408000530800061511ad900f6085864002a0800b650063388084d515a0010e17367402ce60187800720536dc00321827a00058080007108001330412b100060800337015dd48002080e611000820802a060a6c0010022e24000608c51f10000608060080033b00cc60801e10e5dc010201caa0000208004fd00b3ec8096083a7e30000508030080019908002a1089a71003608069e3016d6c800c08034c900226c800408007cd09bfc4801e032d78005c0800cc7933550809a3719f40542060dd801a8,
  0x328110005a081523b002ae4802a581208004e0834efd00056481a6369f8000a82c1af00022057fb4000606efa00048080284906e1f0804e0809635000ec4816a080e837005020805208079af00023482ee080023b329460810a08064010002e48094080107b001d7c80e6080cc1d004828803611f55400c00801999009fa4803005e6fc00f6087de61000020807c01e49800560802f270076b48036098b0db000010806c01cd18004608007db02475c80260801a2d178e208028080198107d430800e0800da3059f0c801c05ed940066080391d000630809c52c39801380804291044d1885160802851019e5480846fd38c00502f39a400226295b0001a060d0c001e1e3bc000280aeed0000e08a86a3000034803408062ad00648c80da08019ab002a888022c1c944002008011ab0057ac806a080085f013ce0801e080d54004a08004250fec50807e08035c3008f5c806c,
  0xc13214009402081400480a1f12d00000c802408016070a3e54811c08035a100da6c805a08013ed00182080240e8a78000412e130001a0b812c000c084916300008c8048080730d01c10c802a080131900152080122915ec006a0820cc50000a880180aa3580008080069d006ba8804e080068500286c807c0ea50400020807e670005308078080214114a1a08040081da610007e0802c0b9af800581fdf88000c14d90000bc0800d2b00453880180801a2f008c988024141b300034dd91d8003c26409000440800fa110b05880d208049400ae08021af00c4588396080077910088c83e410344400100851a43000084801e0803941023fb8801e045d2c005a08002576ba22880240cc060003e0c3addf000004802a028f90002408004c1004808800a080006708001df037dad0036412548000e0801d99000e548018033b7401140800af30040cc800a0240000048,
  0x80004f080080503ad05000208005f3004d3880120801979009f7480f40801a11004284801207f9980050080096b0018288064080050911e8f08020b701f0001c0809ce900040880568b8d9c0028c6282c001e0807f190036008002080079d00788c80223f5418007208f856f000054812608024290aafe8803c08c5d6d0000908050032110028078a890015208001df14c7c482ec734b44009c60201c003208427bd000188801c08093950118e08030508d40004e11832c00a408001cd0666a480c62d14f00234097d7800100800083080058f01f429002608019c70118c480600878a6f00013c800608000531d1d70800a0a3f5c0002080080f475bb88052035ff40036080079d0066d88056183eec000a080089f21fa3880ba0c2844000201d170002808009f76c5d00801e4bf39c001208006850203a0806c08073f300466880740809a8b0057e0811830f33004b09ca9b00242,
  0x811d25000f54829c091397700001483c40d27a400066a70e80012080203300285c801a1349e000be09498c008c08525c002408000f10800209014add00700800641188b44803e0804609021578819e33a0c400de058ed0002203678c00683d550c0004080038b089f4c806c01aff4011a01d748003009b7a800302321280024299ac0001a0878e1d0000648046081047b005a0080a269e304008c0804cf10359b481d40cc0ec008a0a79a802140801669022740804408020ff0017a8800401c050001e9bfebc006e0806d310005f8803a08007e100756c803e08039b304ec08805a08004e111764c8034080085da26d7480560800f4f083860810c080033717d49882a2c934e4004208001190f06808168080018d00abb080225f92ec00260810ca9001d6080464ed194002a0e7b4000de0808440012387d20005094b340003a,
  0xae59e803600800883002c5883b4080455300e250807e046b8400b40800b1101d0948020156ecc001e358db000a2081573d000194803c080b88500055c8046080080503d668801402d4a0004212a9f4004016794c0002080022d125a08807808080cb011978804208021c1000bcc8016080028302a228802a08009894d0e5c803808d00e500001480940e41d400240801fff0081fc820c2de11c00c024dd6c012691c96001e008118c700016081f204284400ca08007f700865880061e731400da0800c2502a2c88048080050b013da8802208189dd00015c807843809c000e01c388000a0414cc009603e358002408000c70273c0805a10001a3071a6c80120800dc9003be8804202ffdc0032080010d01708080401a16000026095f9c007008399af0000cc8170057f1c00b80803929002c94805608005ab005078803683a6a4000408021af00876c8090,
  0x800449ccfa3880080801afb000bc8864c4cfb300018082bb2b0000608080080076d08009c70020e100e409e278000c02f7800096083aa1700029c801008000c7078354800c06138c0014080082102ebbc801e080032b1d5678803608007c94ba40c802e0800a3d2cdb7080a2080006b080013d1064650012080161501b82880080275f8004c08024dd000720801808003ad005a90800e130d5c003402724c006c08103f9000aa48042084f4ad0002708140080008b097670815a1a2fa403ba3898c803ba080160f124fec802a080032b005160800e080375d000bb4802808002b3013674801408007cd008b0c800608007c301b340803a0824575000e94801e0f55b00002227d8c001208009a321efc8809606964400a207df080010085ba470002588012057ce4003c026574000e08004c701742080120804be50268f4803c6aab1c001e080e9ef0003e880645b6800000c074e38005c0800e171d5e10822c,
  0xd8ec00009a0800a4902cfac804a0805c87003f2881b0032af80022277bcc007223c8b0002a59cfc400061ce5d00036080d5fb002a84801a0800067080010777a791000a10000532d3f0c80cc081b4d3001d9480260fa588006669817c0024080032904711c801606c07800d208005950041348030080035f008d54804e08001df00cd388546068f9401dc79e3bc001008001b108003df02880d0026b653a800060822145000074804205dae80004075bd000420802f4b01557c802c01b05c0010085740d00021c80800834dbd0000bc800c08383c30000dc800a0804be90135d8803c832890003208029bf00283c807213cd78000408008710d686080f207a1d400160e0070013808286af000c60800e080060d0588ac801e1edf28000a080384105a57c800c21582c004a0800d0302d38880640390c000a420445800540552b000d252e77c003a,
  0x81068d002e44800601f878001808026ad059328801e0ab2f1100000c800807095400169d98c0003e080082300304c80100801a93001f2c80360924a8003008073030035b880426019d4003c049fa400320eba68000601b9dc0006080076107882080346992e80024080013d08001cf05247101e008007c302d990805a67bc9c00206280f4000401bb1c0026080210d051868800a0995f40326085445d00006882320f6a2c00840948d5d000024805ad3d9b800020eff84000610b9b800284387f8002a1dcebc0026260e58000422e72000680269900034080024b01df8880140803707001040801c159a68012e0534940054188dbc0046240af80014080016702aa9080240296a8004608000bf08001af12e90501040803ba700579484680438f4004208133c70026e08270080107b0103c080280841b00038,
  0x84da070002c480b0085456b00011c819625ff0801080800e09057d38822a487bec00a60af5d80032080322900173c80c4080024100db248002039ef8002a2c93fc001c070fd400660831c0d000090805621e33c0046080128f0076988002080010d08006ad015d3d003a08002cf11f3a080360800d1300b22c80360801ebb000b8880860800c7301853c804e08003fb07cf60806c08002dd02f9f880166a0c5c0356164410011e0800eb730c0b4831ecd4c28004a4a24d400060800acf065278800a08f6f4002026b754003649e66800ea0800679d1f644800cc4787c002808048f7000474801e080492b0005a08012080c8270074dc807e0802a1d001200803c506d1800e6aded7400b8080625f001014808c08005a7004f84802a0802e2d003020802825adf0000e080a55300019481d407630c04380789640318094864000404fd340002080003512b1a08016,
  0x80ca39002b1c80041d8cbc0014080219700308c8006aafc90001c080033b01d478801e0811f59000144806208030a9092d38802a0efd04007e01e298000a0801ea1006b7c802408190930009cc802c0802e03000814803c0801b590c2f848034080417b0031ec801201eb10000203dd2400ee06a5f0001a1f20a40010080006d08000a377a025004e274e0000d4085c89f00011880d609648ff00000c80cc080249b038db48188080c85700053c8072081f09d0000e080e207ce84002c08096fb002b9c8022077ac000b6112f24010e08001cd031f8882643c427000580800377004ec080260802a1301a3cc805e4bf5b8002a08028750195cc801808231af0011dc8072080968f0024f0823082d17000060ddd6400469678a80020048aa8003008079ff003428807c08088f30057c0801e6db234003240b9e0001008004a33b9400801808003df0aabb080060800cf705a5348078,
  0x74d6e4006c0800f0d01d70c808c06122c00240220e4000c0a931c000a0811b0d003a98800c081e0cb00051080082c3f8000540379780094161df0001e0808fe1003234802a08022e505d5a0808c01aeb801360800a81035d3c83800805c2f0002e4810c080398b002cdc81580809e1700266c824c026e94001e08000a7080025f0b9f01004608005290125ac801e080136d01c908805408012fd0be89080720802635011bec80360802077003cc0804234c3a4002c08a374001c0800cbb00ea9c802a0bae8800022113c4001801a2c400100705cc00620b49400034080026903b56880268950ac015c080da770006f4808e085a59300004880124a048400080235340036080cbe9002308804e65b4a4000a08007bb00d908812c08004252dbc70835c08025cd029c98851408003d708004cd00573100cc080b50100a5d88038080857b0031888072080b0cb0002d4800408c70c0038,
  0x5c5a4000240806139006b58804e082393b000e7c802a080008368d288801e0800047080006d42f6e5001808012c10b7e64801806cce4020c4c099c00280805dc100393c81a00fa6ac003c047684001e0800347122150802e08115430004d4801808000c1048bf4802c426aac00520808ab5005148805a08001df01812c80cc09c0fc000c08010f11ead34802c03091400a656ce80001e084154300012c80720e48a000d80800abd008250803008009f70063f080480804531008340800e62680400460e4be8004a095b9400180800f7f27a06c808e2aee980012208ca400300831a3900021c804ebf81e8002a629cc4000e0803cdf002578804c71787000c270702c01620800277006f5881da01c67c001623b36801140254400048080382101f650800c09da36b000018800e023d64002e429060005008001a5044e0080dc18a3c8001e,
  0x80013708002f9031691009a0800a9912624c80900561b401022052d8000e036334001e0800071080019905f681007e0803bd100049c812a0887c91000030808c05f79800180809b5100021880480596d801980800565067fa880b2162c54000c080090501ed14800808113c00220803b53000e588006080796700981c803608001510157e080ae0803979000bac80666b17c80048080083300a42882180aca5f300000880e80bf478005cddfad003a20800ffb38b70c801608003a900ed00800e022f34007e0807f63005a688028096f4800500532580004100004910b930802402c1a800120817ed90008dc801208028c1079fe0802a0883a1100009c80022801d800280800209051138806e0805c4b001444834808006ad081ecc800469033c002a080006108008f5024bd1001208009fd9b4d5c800608004d500684080543fe8980002080cf0700346c8210381014006608051970006b880cc01df500028,
  0xecc4c0036c28ae8000e17ef64006424e214002013e85c02fe0529680002080058137be44807e6233680010095f280060080043f0a44488030080159b00307881bc5f9610035418000132b01e8804a08046b1024494802a26e6c0005408052a500d8e880b2024ef4004806e9dc00360801e6d097a28801e4ab23c001adb8588003608002f901e28c800608005b3080080f002db100720801fd30046e48084080134f097b1c829e0800a8100f348805c0ca010004808000bf08001d3041021004c01d62800b408036ad02c2e0817677b86400304d6594002a4164400004080518f009fa8801e07622400d2559b18028208003f1004bb4804e026f580138059358007219e75c001a080064d0043d0800c0826b370004a88028069918008c0801d95000d10809408e5117000078836e08005d15e8bec801808008bd128074803c11b544002a,
  0x9a08a9000024812c0800101143a6c858804d394000c03159c00620f1fe80040030498004e080035f37c044804801c3140014080006d08001150291c500b419b53c002a0957e80090080008b080013d042de900180811b630008d88006080abf1000814800a045348000e0bcfec002e08027b3000ae08038080018d15a370819008000bf0ae4b08042080016f07ac4c8032084ef0d000118802a0451040012086641b00005080360cefd4012a080099b036990831430cfc800300fdd08002a0707740072080265900457080240800dff0071988028080115f0710e8800e0821a0f0004348024080016708002230153ed02d0095932b00001480ac53daec009608085cd003690804808006231c00808014080f5830004588046103b9c003008008f501b3548038080d8bf00361c803c050234005208000e9018ba0800209b1dc500001c801e4f4fe0007e080195103bc748028080007f0800125494c7d001e08001b1080064d00b2690042,
  0x87fe7c0054096d8c00500801d41006d6c81180800ad905fc64804801ac3400e4080844100dac4829a080081503c3a8800e03fba4001e04a05000280b136002b208058b50004d4801a01aac8001c08024d703f150802008437950004f08006080bce1007454801e76b7b800840804c0d008380803008021e908ba60801c08001df0076f8802a64788c00a4023b6400040806803004a948020050c440030080dee3004144800c649574002a0226e8009408003290bc250803e164cec023808003e5004e84808c080030108003a90060f501ba08003b901afe88030d09008014a3930b400c80800925021c8c80be080a3af000bb881d006333800183ad698000c08009c72189f080360801faf002dbc80300800a8b7a930c806a9d63b00002088593100008c80180809ce900055480be900d2000089fa73000100452700056080247900518c803a028d10005a,
  0x62893000060800b11201814800a4efd500014082f95f0008c88024a18d8000120802d61001924809a1b346803c00800dab0020e883440808aa3001420800c08012df03ce38802208004450ac07480060803cf1001ba8802c096f9af00002080060800a8500634c8016080b6a500238880300801eef12d8d880540824b6f0004e0803008066eb00354080ce0806e290017e480067701e8002408000c108001073034f1000a67005c002c080aba70006dc805a08007731680b0800404bd68002008033fd005de88064082cd130001e0809604725c015e08345250006688078ae17a8067e06fb0c00607ebd34001009af7a100000c8026279ce00028121a70001e08055f300efac8020124cfc000402769c00420813409000108804201d7cc0036080089b06de18802c73a6000028424bf001380804adb00bf40800e833ef4003a0803f59000510802008025ab012730816608053f3000fcc800c,
  0x675680010465438000c0800edb5bb810801e4d7ec40060080085f00276c80062cd0780032094f4c00100804ccd001f2c803c08015b5107b74800c080230b036dd480621e23f000163debc400b604ce38001e0804dcf00131c801e08000890800449077001000a0800869006354805608000bf02f440804813397000100802f4b06d7108060080ca370001508012084024d00035480320460d800a6080707500f0cc80241aaeac01fe08004c100f1f8804e06f864004e080064900e88086180824d910002d0807808000651c16a0804e08008e100350480361d09b80132080091dbf5adc803613c5a8003cb00850003804fa200036a3cc64002a08004070d7660800a076ac4002c1a8b940036083ab3500009880065c25f400540814395001e2c800c0509bc00f00800fe9002e9c804e0800653642c40804e28c724004e08000fb03c3288022c26c04001a,
  0x814e67002e44803820d13400540800ceb0fc1dc807008002cf013614800c172fbc006e0800c6d0450988016697e9c001a174ff80004080015100fb10807e08005030a242c80963e767800a4080ee1900182080ba080464300d9e4803a08078830003d881a0081396f00018881d2ba813c02beb6b5180012080f58d0008ac802c04c63c0058080191b13794c806e0905900006080982901021c8066039968008228f53c00b40804ac500639c804408082c700050c800a08020270012f081740801d41025f08800c080178d001170803e08000610ea1ac800a08001df00b520800e1115cc0034080e243001644803e6d8d6000280800137018b1080020cd0f890000048012080055d009008801c2f8410001408030e5009f38806408000e5080010701a40100260808bd50006dc80480800cf18f4b5c802a9f9230010e01b68c010e19f2280646080d74d00105c80980801d2108b13c81a4080d04f0041148036,
  0x8025430009d48088080028d08003c7008d0d00f6080a6cd0080e88026080dc5100046480160800d1f017e8080140531380528023ca800188cc63802b2080150507eee480420309d0004808000b501fee0803a151e5400303bbd7c00480b250c005008076f100832c805806105c001a09185800283b7e58003c792f900018080146f00138080180800de7452eb0801208005b30047f4801e0886a130000f0803c082a02f000078801e081cf8d0006cc802a080669700076880420800373005ed480662ec90800180800d3d0014588026080023300734c80340800449005934809608003fd01a0288062241b1c003a08008cb08008e10022b1002c0800bb7015728800441f130002c0276e8003a0803d21000b7c830e08067e50022a8813611b5b4039808006bb07986480640800aab003984801a379370000608028db00d7a4805e03b898001a0818e1d00013c80180801f0f00095c8036081ba3d000698815a,
  0x80025f00e5ec802c167f14001c08000b5299d5481fa0803229090fa083402dee2001620800db70ae47480804ea12c0076082adf10000f0800e0800f0d14941c800a0800035075240801a32f0b40022080233501ef1880080894d4100008880e48368f0003609a318500001c801008000b301aff480120dc4400060080006b027300804408de9800640800c3100f270803e08010bb003d1c80220567f000c20805ad300f7f4815c0800c0700170c808e38c89800ec082ff65000a4082520800f6b02744c830c07c1440042c2be80004602ed7c0090080025900a9a4800608042d3011f888020020f08002a080076100d7ec80e4628784000402687400361415e8000c080008903be2080120803299030e34807e080217d0d71c0800608030fb026d54801e08003a10631c88008077af800c408001b732f9a0804261632c003c1b4a04006c2355cc0024080024b0671348068,
  0x85943b0001b4801008018d9035f4c8020153434003a08396970000d8803208067130037e480d2813fb00018a59d600012081c59100008c801e499580003a0804505017b1480020809e53003188805e080013308001af00be45001a0990e800c002c0c8001ea8ae34005808008f900c7ec80a477a1ac00100800a93027e34807201d76000080800cbb0088d08030080493704619080940800b2d78d2d882dc08018fd00b13081e80208c0029a0800eb9046454805e080144501113080320805fe70004ac800a407088000c081ceb50003c0802a1c0314008a080549d007e1881b008002a17e3e58802a0800425004884802c029c240004640434009e080021d4e4fa8803408003cb005220801a0800301008204802408064390146e4803c083760300014c802408000c54a76448034080100300c9b48024ad9844000e0ce218007e0ccc8c023e0816a8100126080663596f4004451e78c0094,
  0x8004bd00d6cc80960801f75000d5880040812aff000450801e0547740036a0cd88006c2ba7f0004808068bd000660801e0329040050287384003033d13c01f2080006b20b40083cc0800fd1000f288246080253d04ee848058236d9c006e0820c3f000190802808000bf08001190df201000c03f288000c14643000140803139006c58803644c5c400103a1ab40024080b6870016bc801e1868e8003c0801025058b6080780800c1100dc50800e080005908001670560bd00100a47cc0030080020903d044801e089a5130000188042080049d018c24806e169a980010080259f0fd908808008523bb000148800603054400c4277a7c003c080013d0125ac804a2aa31800ee0805a2f00b2bc80380801cf31b25fc83947cacac0122080f0a3000b80812a0824ba70003e480f67ac9400078020970004a0807dd5002ee4803a0800a750026e880cc080164f0ad8b08012080fbb7003b1c8050,
  0x1dcc0404742777dc008c080089b02f03c80105ade3c006e191c00000a08f5c1500002480b00eb06400360806e15003fa08054249148000c1e8660006c073718000608afc1f00003480b201d7d8000c0804207001b00801403c21800a008004d500c768801e0844f77000204807208008150bed8880022b260400b812255c002c080010111734c800433c5c400aa08e31000240800337080038b00c9c9002a080040f006784801826c3e40036079d48007204baf400883b172c003e080109300ed088048157588016808008bd0a4458804208167b3000694808208230d100114086aa0803dbb00ee1c81b60809167000800801608000df34fca48012080010f080025900d711003c089bb1f000048800c169ce0005a088d30d00011480066329a000507fe7c00030080003505d5e080284b3c30000208004fd11ecfc801602d8a0001a06e8c40024,
  0x80015b080045d02a48d003c08167690002c480140801999000f4480700801c2700789c80600800827398154800c08080150008f480020804255000b60806408009250020b88056026a34011808000b50b4a14800208003a109f87887621b8c8c008208865910000908002080bb4b000c3480400549e4000607482000aa08077ef00127c8036082220b000260802ec3786c001a080062b02dcd0801c08239a50001f8803619c95c0056bf77c00028080020b283ad0803808001df2d9a00807c0a6f0800689a6568002a1aaf8c00125f7ec0004c1000a93005688800c0d3770004e049c2c002a080002508004ff07dbe10032080580f013bdc808408237d1000c7480880d74fc006018102c00364c31e800ea0721440102080018d0800455029221001e0411cc007a0eb8d0006c02dd4800541b5bd000301914b0004808000e9039500801e0377740046080be210001c8819e,
  0x74ccc001208005a704eb48801c062ac000321b82e40076080b573001350800c08001510e9958805002b1d80054536cb0001008015490130b080c203f77c01d20801565001d88800c0c13b0000610016400d40808f9f01140481ba05f328016a0803ee7000c04801c08882dd0000248024080014b82347c806e080085912a568805a0805777000d6481500815e2100049480100892bf700003c80303f9d740032b1f6e00036080cf19001f3c8120080c6b9002cec80221b49b0027e0e836c015a33a3800020c91940002802b2f00086b01dc4001008007f7051c848012230760002009aa6000bed8f0cc0048080008908000c703dd7d00120800aa908f070806208031030037cc85040801d400600800f67000fa4802a0800a6f07111080043ac9f800265efad400340362ac000627efe8002c08000e5297fb080060338ec0034,
  0x80044500a9a480060800049122910803e46f7ec001008009a9016e84801808033c10005f48008074a2c008451e9bc00840822ccf0002cc80600c7934008408002e31195dc804c0802a55000bc4816401f2bc05a40802ba500d224806e0802047010b68805e4a54f40080080064101a284803a01b2b800e00f9a48004c08001bb00dad0802008015b524b7b0803601e54400063e979800340813d0b0003f0800c6e27e8000e844334002ec14460001a08023ef00071c800c08031090028548024ac3cc4004213e5d80082080160f140e5c80420800577026700804808003d1008910805a081198d0002dc80320803a03000cb88010080139f001818803208048b90074b480b802cbd4005602b9880174080026b1d8f30819c080045500442882ba83d22c000a6f36f0002a29d0e4004835a1bc00ae080009501d6d083ce08012d10166dc80063b70880006,
  0x801d2300b648806c080013712a640800c0800641009b18802e6022140026065480002808001f700c810804a1ea87400a2081fd3b0016e8805e03090c0060230fac014a085cd7f0002b8812c0801faf072db082c608023c9000b4480ea0d627000b8088b41500006080c86b263000d011f8500014105f6800a801d408000c03a8e0000a08007d31c3e3c807a062df800ca71abf400560802975023fc880be0800427006c0c802003cfc4001003533400b4112794000e6bee08000c080041b04db60802e0cf1d4004e0828ebb000df8800229abe400040801ff300726c806811bd6c00ac080022d02c9ac8284040ebc052e17a890001c0800655b091a88032a8e21c004203a45000580896a1f0000c0800608531a3000084803c0d13dc00060800d690ee590805408066b9000678802a080792500ae9c800e081c63700083880be,
  0x10f3f4003a08005290092b88012080122b0037ec80ea08012b5000ed0801a3bb844000a3b5158004206d1940086022f48009601e25405be080123715ffd080a61a192400920802fab01e46080480800407005210805808009ad0023a0809811807000e4045f3800a0070a58003ca56bd0004a0b3adc00a0080363b00c474802c6baa0c000445e0dc005c01e25c002e0802c390379388030021078001a080543b00037c804c0802a83001374803e0800679031e80801008243af000a208228080048103ea30809008020ab0464d08258080141b01584080e43ae79800263f8c0c047e0801d8701d1f080020380ec00524069980018506ad8000e0804f190023bc805ad3f5e800240804e530007408064080163d0016388014b2f510000c220ad8001208006a100406480540d4f140024080017f023b0c800408132d90000cc8002,
  0x67b8540012081d34b001b58800a020f940002263420000c080089b026b18800a0aec0c004e080050b0394c880440846ea700005080042c7d98001e108f6c000602d3c0003008004190061e0806e416b64002a0800d01001810808a0800bdd07798c80846681a4000a093a80002c1a01b80058d714f8002a227094008c081aaf100065c804208064f70031d881cc080004f080006daa4ab1000208015050085e481360800f290abd80810a0831751000194804c080229d000f54803806d40c0004080c4bb002d9c8006081d3510000f0806608002dd05433c81e008298130000fc831408012731e42a480340803551003abc80120676b0006e08000bf08004c101474500520800581163710807a0807aa1015404804e080e37d00010081200815907000dc08124080102100cf18806208e9daf0000148004a2d5fc0056080006b51b300800a0806449000564802c65ce340042090cd2300005080220a89cc0008,
  0x4bab8005a4c274c002208135cd0000c080fc3962b8009e034f5400fa0802ff90021d8815c09f7e0017c056c48001e0800191080038b013dbd01d808019931a187c8102021228002c0800ef90036e0802208038a700426c80ce080260b0009408040080003b08002810429c1006608100fd00281480d434a95c00dc0801ebb00992480b0081964900034480060800b472d0f98802808007eb01e798812657b93400e6080010f9cd7c080a2062444025608001eb09ec10808c0800925002588809c6cf10003c602cb640040504354002408094e700747c801e0801247002fd08002729d3c00162214c0004e4af25c005a147810005c21b24800460885a7100009c8038080c72d007274806608013490013f0801206b044002a0802921006b68815a080118d049a948014081227500025c8010080749b00033c808a0909a8003c080051b002d908032051e6c076c08038dd00cad4808c,
  0xaa6ed00040080003b08003d70a2511002c080037705bf588070081667b00010880329c1f7c004c080160910a1e4800c0800ddb005b1480140811a230006bc8012080026b020558800a0802afb000d5c8012080535d000fc0802001dd80001e08004bd00319c805a08030ef00dd90802a08529930000a48006621890009601e31c001894ffcc004c083dbf7000144803243d068001808097370004e8808a0800053234934804017295c001e024ca800300803b3901333881aa08005ad08c81481c8082d8090000cc82720800047080004f057cb1006c08006790055b8808408000ef0241d0803405cbc80062080606b001acc800c0877b630001848078080089fa7965480940b4c6c003e0c74a80006a74794009c721d140004131e5c008401eec400a801c6140014080026908004c70084c5007c0d2d740056026468002808033790348a880b407d310002c08f56ed000038800a11382c0056,
  0x8b60390000188048080065502dc788006ab89ac000e080036d081820801007008000180804043000990802c4529980006ab78d40088035cdc000e0800fb3002a40805e4c5c3c00860329f8005a4a0f8c0012943ea0004e36c4ac00c005a884010c0831463000504859c4bcb4400780800e8700334c800a08035dd0166b080084f766000300eeac0006c9eae780016080006708000e90c3f3d005421d044001a9ddd200030080421f002500801006bd60000e08024df00319480660805b6700813880120802ea301c9f4807e39df48001c533b200012080087100722480542275bc0008080144d0121dc8016027d98015864f0480010509b08006208008690b41348046080091d00a188801a0907fd700001c800408027b9020b8c8042430ae8000c2c7ae00618b97b7003240627180086cfed940006,
  0x800301080031d0064f9021802049802880802d430007b88012531b140022080002f07c0208008910090025012ab900086080dae700013c80160235c8007a404ef400120800f310227e080a008000b5034da08008080089b00afd0801608000b308001f31521250012093f0000cc0800f4701c7888048715ab8001a0d672c001c7d766c0086178fa000b4458888011a08011590024bc81f2080049d017ae080120839b4004608004e10110d0800208ecad900002c80463cca20007848b730008c0800c5f65eaf8808408016af0072d081d419af18004e08021dd0cedc481487e3b4c00e02fc0a400a20582580042b3214400120800aab0057b0802e0800d85067b3c800e08291a1000218803408001af00b4f08012027abc007801e4d4007e0440a0004208004eb148d7c80360e445001fa4c0f7c0052305208010e08127630020048492,
  0x59140400c40806e930005348042081d7a30000f08044080002b08008db071ca9003c75ca300028080005917da808020080038b0139c08058033870003e1f1a94006c08470c500007c80040804b77004a3480a80801393060c0c805008003b900ca1c81c62d844800cc0804a1d0004208126081b7c017c25301c02dc0800371005f7480061b8488003a081b05900042c80060803079003ca8801e24c72c00e0080020b009224811208000590800083162be90050061348002e1e6384006ea4c560010e037684007c0805ced00e16c80065c1a80002a080387d001dc48078080006508001b10c3bf5000e08002b32ae620816806b41000dc080be5d0001c880e60afae4016e038770000a080230b0038f4800202bad80028056628001e0800ac10deeac80240802dc706e73c8018080021d00903c807a087a10b0001a080ae085b0400a60be6c801320803b5f0004ec80b6d1d4e80010,
  0x80040f00dc1480fe080281300edb880545e7e70005e080f4af0001d48002db81b00022029dcc002c078dc4002e0802fab00ffa8815e0525140078b48834008208005cf08006530059e90048063fd8037e107c04025208000c101be58803e059434002808008dd00846c800208001910404d8801c01c2f0000c0802419001ea880384c5b18003c314d70001808942000060801cb500124c802a08052c300cbc0803a5683a4048208000e90163d88046081ba0900009c802002611c001008000fb4039a4805c0967f2d00002c801c08018eb0b1d8c8072080096b01627880aa08005fb0ddce48010080444b0133bc82c00438c40036080838f0135e8804c6d59f0003808351550000a081200801c13002ce0802201d4b400120800107080019100e269000208020ed042164801c367a0400180802b9900d2cc803008004b1029d54801e08acae3000030801202790c003c71288400bc,
  0x42a2c800ee4cc46401e00800f071d2ecc81fa08007f700227880220802dd300282c802a2e1e800008077b7000940800abd012408802c11bb7000360809cbb00274480720804801002960801e04ca74002a08008271e2ff0804c157cc80030d7b45800a4080406d00f430804e08008e103e404805e08024c507c8d8824e7648f40024082fa05000104804830f9c4005a12f590008202f67c00c809824bb00001c801204aee800400801a7d0040c8800801c858002e08254bf0004d4802a071b38006c08002775e6f80800e07c76c0430080006706cb648140083509900023c801008013af06390c80480801acf003a448012030ed000203fa7b0000a0800191080031d0298bd006206d178000c52c580001609129c007802e65c00186dabd4005c080c3070063748076080003d04f5908024071ad800da08059ed00230c808a02be800136,
  0x3c01d0009a080017b08006f1009d5d002408017b3000fe480420800265026f70800c06fcd800e618401c004c02d27c00860a2ef800880ccca800fe02ddc40048080f5b10003a4801005b6bc005c08003b3004b5c800a08019cf01b000802a08004eb0773f480c608004250c46e081380800b2300837081e008019b100bf108350080a2bb00031080fca74fe8001cad96a00006021f24009208006cd00c190802808002e7007e608014080280d0024088072091836f000034800a081ad49000a80803c022ff80068048e0800100812b3b003e88805607656400121426d8005a1a8cfc004c081ab09001a64800c2d2cc40068d67ecc00601eba2c00363dbae8001ea0b074003a20c3e80044356fb0001801a780001815bbd0003c0800ad90cdbf8814e0802f450008c4823cdbee4c005a02d53000a60800493893424800e,
  0x8005091ba16c801e08005ab1560408054130e5800882b2c78002c29f6f0004602e80c0132080075700804080bc080341300d8888012d8688c000a0800a39002a3082d8080028103a5e081ba0804aef03cb04813808002c5092c6480141ecab400241f759c006408ef561000024802a0899c130000f08012080122308dad4803238b9480048080062f00291880460806ffd0023dc80080800d690041d4808808003b31e7a0480a806582c003208052eb022468802a0823a67000134803c0bc72c003a08000ad086b38800808001c9080025105e449001e0810ba90001f480ea080077900a418809408602cb0002708348418fe0002408028bd051558807a080228705350c805a080247f099c5080480800277016d6080420804fd9000524801801e7fc002e080f11b00015080380800a61072760803c0802b33000538801e0af6340042041a2800460802fdb001e3c805c080119b000cac801210048130008c0800c081b181000998800c,
  0x8025bd006b6c802a62c6f8000c08e00e1000010803a080397900071480264b1130012c08035a10379d88058080161b0070c880a2080008914d534803208007b500cb20801c03af38011a080645d0004ec803c08001855e8684800244bfa8000ac96024008c076154006c1594c4000c08355b50004048012080ce93000118805808013ff0099788038080017f042a48800a0800959003a148014080037300997c805e21cde00054040098021c0807c93007740809c01ad48005a08002f903012c801e0802359006258803e0800595034274805a0800f4f01f3888084080013701ee20802a1b23b4005a0627f800900803ec9003b088112082b24001a62fc60039409fcd8006c08000d3199fe080202ef42000880810c6700069080e6084a99b00026c802a059170000a0b982c007a08f1e8005a072884004019b2f40072080051504011080ba084943900041480b0,
  0x80074f4d34908014030bc8003a08001d308003b901395d01a408000350800043501055006819c7bc0150851efc05942c40dc00400800301006f3c801a080611b00db80800c0800503017188808e08011270185f4804e08002c5117150801802b3800038080005908001fd065451000c08032b3000f88803c082e0a3000080801c080637f000258800ebbe164001ca7d6e40030080137b01d8bc802a0800761a50240809c08001155d14b8800c0278d00084081a11f0019688020088710d00006882700568e800d221cbe4000a66fe10005a0b91b40020080059303832480040806343003b7c801e7cd44802300801b2f04335881b40289b000fc31d778001408020e301ecb080760800acf00b0f4800c20edac005a0804945000a98800208001fd080028d04696d006408007eb0029c4806c08058ab01e66c803c0e489400320800335005828826e77c73c0014772da402440e42c4002c5c2304000c,
  0x8005a700e4b88054080062b00e440813c0800aab2481a88020050488001c08039fb01c4708006d19f94000886aab400460889705000048805a42ba24005a0b58c00210080080f003a20801e0806781002c4c80800802f75001dfc8024375d04001201e41800662ae174003a0801433005fe88174080006141a3f0c17608ac1470000a480f60800067083918801c8c97c000560fad8c00ac080033ba44f0c801e08002a51d6a0080080f74b0003690fd54010208004e105b1808322080240b0006e48042080f06b0005888006035a3c003c0820c0900009c800801c01c000c7d6b3c001c1f814400660800209015438801808003b30299b8802a0800bcb00198c800208000e3011480804c1686d8004a6dcc7c00660747f800ae08000ad032f84801807ad34003a08000a76653288084080014b03e28080f027b5200060087bbf90000608006080051b0800647006abd0012,
  0x8008a535c0a08084049e780080446df8006c081640001807f19002bc056d18005a080059901bb1c806002c85c0056080028700a568801c08358330000c080322ad9f4001208000f106f15881380800445038168804808000b5080046901e5190088029838040a0804357000d048018277c64001008003fb01805480380800af30091b4803c080065b0028dc80540425bc001e080438d000fb8801e08075d90001e48040080011902c1cc802a0806ae70003488018037038003c0804be9006e40801e02ed34012018524400260800d21011eb8817ac2f48c002a148250005e0800a61005a0c80aa08072e30002208022c6ff6c019e080022d1086608044991448003a081cb0d00008480060805a3b012ca8806208002ef00574c801c0800043080006dabd1650120084a70500006c821e080010d01022081980800167080035502c2d10028adb620001a0802209002a34802e08218c50002d0806e27ae3402a6,
  0x8008bd011fe0805a01b91400460815b690034208026416e640052080006b07e69080120800bf5095574802a08c3971000018804408003cb653dd081a4080bd1d001d3883960803455000e14800630fb50000408043f1017c58800c0800029088ef08068083cfd3000040801008001fd706020810206894c024808034630007fc812c081fca300009480160802291010878801e06c1d400ba08015b5302208800c020c4000380800fe9189fb080480800281049ac080dc9366d8000c101a90001a08181f900081480520acb48001844137800961b3a44000e033160000a1a826c00e6080285d0989c08042078ddc003a08004190051a881e8080023b21824881305125080398c10d38010208162c70001b4802a0806fbb0010d080460809f4000e080011bcddbe8800408010bb06c420805008070630004c0801c0804e85001158804e759b4c00360800047080040f068d01002a3e72ac0006,
  0x2623f800680625d8001810a0a8000a080199900093c80200803d1f000914802208038d7000480801a081120d00034c80b82e0bb4004208009a300baa881a04908b8000c080009d679a008024081e2d100059880c0080042d00822880460a80fc00c0b22d1400fc0801d3f00ef6481202ad31400b448fe9400320fa478018c0af3f0000674964400061846d800540e72b00010080007f078ff08012083339500009c807822a70c001e08000ad10bea084d005fb400030080275f0045e08006080011917a46480120801675259b70801c0801ce1014f28805408042230007b0810a08003292b468480ac305f7c005c24317c003c0b4d9c02020e27d0022208002e306438c8018277b54000654dd1000aa08047dd0019848022080044510e3188020081a903000578805a080044301f50480120802417043400807208063e90010ac8016082e00f0002108008,
  0x800de726331082840a39d9b000008802e03c5dc0062080089f38dbf8809a080025f013c5c8116080de7d000988808408010fd4d7f20800a08001bb0442a4807408008dd003a048024038a74010219e6380076989bbc000809097c004008784c0032254648002a65f2dc00760806ccb014a4880782a2c8800065bcc2c000c080064d0397ec80120794400006080f95f002acc8062080963d000f708124080b7d300382882f6080aeb900377c800c08740bf00007c84600813163000d8c803060d2b4004e08192bb000ac880080800cf74abb28802a080c3ef0006f48022080005308000fb04af41001808008f9001f508018101520003c6823680026080ba7f0001cc8004080013725e894808c081421900031c806a081bddf0009d880202f4fc800300ac738001608008a5104ea4804405b5a40004080161b1072a4804e08008db004ad0800c,
]

theorem S0 : RSFrame.seg 52999605000000 52999605997564 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104504104410005115511540005555004504544514144111551545515545105141104055554115554555151455514115504554505155451515454554505155544414515445111544555504114555505515555555515555154555555514554145555555545515555555154555554545555555555555555155544555545555155155555505545555555554555555545545555544545555415555555545555115555555555555555555555555555554555545555555555155555555555555555555555555545555555555555155555555545555555555555555555555555555555555555555555555555515555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999604991808 0x0 D0 7543 = true := by decide +kernel

theorem F : RSFrame.finOK 52999605000000 52999606000000 52999605997564 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104504104410005115511540005555004504544514144111551545515545105141104055554115554555151455514115504554505155451515454554505155544414515445111544555504114555505515555555515555154555555514554145555555545515555555154555554545555555555555555155544555545555155155555505545555555554555555545545555544545555415555555545555115555555555555555555555555555554555545555555555155555555555555555555555555545555555555555155555555545555555555555555555555555555555555555555555555555515555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999605 * 1000000 ≤ n → n < 52999606 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999605000000 52999604991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999605 <= b) (hhi : b < 52999606) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999605 52999606 RSData.cov b hb hlo hhi
