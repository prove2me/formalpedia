-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065046
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:17:30.131482+00:00
-- url     : https://prove2.me/submissions/4f623202-aed9-4ea1-be3f-2818cb4247b8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065046. Every even n in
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
  0x5403c0086084070500007080642b1028000208002cf3f896c800645a498001e0801f7500076c808e0cd3e0000c0800df302440880140807b170005e0800a0818bdd00098480140348ec002405bd74009008000650722b481f8081683d00049482ac439f34006c0824b3300053c800407446c001202ee3000380802f0b035c80802e0800b5764c76480060800097080048105da9900320800727003f3480460800f472468288012080007f08001992193e5001e698ec800420dfca40152032ce001ea090f8402cc3b3a74004207edf0003608065ad00248c801008000591adabc806e0818cdf001ee8800408001e70b4cc0803e086014f000064800a080017f145230800802f7e000040802da1026058801e08002ef0ce58c80440800b99232b348004080141b099fb4802616688000100a45e0004a0814c8100329c804208006fb009c28802802f74800c008000d326392880080809bc5005c789638,
  0xbc5740074d96bc400840448fc009c080029372b864800c0800fa100157c80160813bdf0001088020080a26b0006e88024118b400030080243d00112080f401a8c8000c080001d08001c962d66100625293ac009616c6300070080023b044f108102080275500228c802a25531800da08572db00009482b0080d8e9003d2c814a080022db125b0802a0632940020080160f0034ac80060804a8f001bd080180800067080006b2b2041005417ed18000608069490005d4804e3a577000107dc790003e0807c930009748058080083f00e1548158081d6e70000a4813c5856cc032a0de1c8005405b200003c0b5548008a023a3c0032182f900018034ae00010438b4000260803373002eb4800c03b3e4007008103e10024fc80080801a870021d4804e2b37f0003401c7280224080a70f0006a081180800ceb002310811c08022f700bdb8801608033cb0025748018,
  0x50d48000c08001cd834ba0807e08018fd004d7c800e08005ad010358801c0800161191130802a01dbd4000208003e5031fb880282524c80050082aeed0002d8810001d62800080803653000628834c08020ef0fbee083440800af33b6018809c142460003a0800265014d54802a16060800781189f8002c080505300c05080240c48b80030080901700fa48803c08008c317d530803a0aedbc003208023ad0179f8801606b8d40062081cf690000c8800a080f60b00021c808c0802a550037dc80340800859008a5480080e0bdc007c08004b1007764801808017f5012edc80060804243006750810210f6a4000c283a9400061132f800360800281006564810ecbf2200024080d8550007088054025d7000560803d1b00143c82500800cb3020694802406de54028225da7800fe2ce3ac00d6080410b0173d0802a2aafbc002a0b1a680012080b6e30021848018,
  0x111e200078043a5000460803b11004bfc80080802ccb001e14800ab6418000122c0964009c08057a9007884800e08312710005d8804008037a300085880ba082d52900005480600800043286a34827c083b30900003c864208466ed0001988020083c41b0001888012082a7910004cc8010080265305a774802408003a91fd5a4803802443c00040801f9100093c800e03461800100835ee70000488014080158308375080300800c83002650807602358c001e9b1c480008023a98002a197e7c00540202fc006001d8e4004e59ec40009c1ef5f800062e26c400581c1214003e0800ef90045b0805828c0e000ae0d092c024208f5c001c2080dcdf001a2c82100807c0700091480a046002c000c044c64000e08051d30097788022173b5c002a060270007a88cbbc004c08002e33eb08c80e622910801240800821085110803c,
  0x8042dd005574810a08008f9043988847a0866b0500008c80de080f9cd0007e8801e0805bfd01738c803c0803853000664800c03d264002808024190374f48026080688700029080700938e33000030802c743de8004019738800b60f82ac004608000f1080017f0194a100061193c4004808108cd00044480c6087d44d0000788044080dcd30019d0804207879c004e09c850000a08000e307572c801a215008005208008834e3f5480320804f49017200805e08017ff001a94803630e6b800b409d9b0008408003f5039dc8804e0a88f1d00000c800608000e9080017501bb410012a0b63c0006080010d069570842820bdc0031e080156500463c8070080041b0593c480920800dd50671008006085599900005c8042946b500028080810d0001e080020800e210734fc8016ae93f00006080006712026480a208000650cb460803e080844100448c80420800c7700a960800a0804ac30003fc8084c464640024023b14000e,
  0x8032b304b92480c608000a702c688800208012b500f884801e0806073003fe8805808002dd189c48802c09e800001ec77d440066080038b05f00880540801025009fd080280801db70066008038080cb0001230f70c006a09d36800540800eb702457080260804adb004dbc8076080153703940880a4150f7000840a1ee9d0000088024080236b00f6e080f408001d31bf8e8831a02014c00100802a25079944807e119838004807cc9800020c502c003c088334004208000df08000e301673900a0080085309d698803002cc88026603bb0401a2035868001808032f9012528800e03324400240544cc001e0809739000a8881263c3d9400ca0802e03007878800e0801dc500153480c4080013d01d22c81380800aed02c4b4803c08028bb00159c808c019864004e08257f5000c08801c08002410b5c80800208036610195dc802a0800a2119f4688016c644c400ea1ffe480096,
  0x8024f5034b84801e100000b83d3a8804a5d85c4003a0c6210003201c36400420800ab5004058803c08041bd00ebd0802e080208903fbf480443f976c00f00230a404f60c1c20000657dd64006803ac34001c08016a900387c8098a69fc40384c04bd400480801b410037cc8040021744002a0800071080044504a1f1002a080453102715c801208014452bf368804a0c6b44006a08001cf06243080542848c8000e03876400240e2b14004c040f7400120821a8d000468804284570c007e08015f7009588803c0801945018ab0800c510df8001409e09c500001080a85000002a02580c0040292f8001852bbe80024080001308001510d3f810038082dff7000230803a0800cfb0fc8c48002080116f017188800a080014b00b2d4803c080097701271480a40800761024a24847e0800af30cd3f882b2080861700033c813208013d531ec00802a02331c005c080061f011e4c8010,
  0x801445018eec818c080dbcb0016dc800609c18bb0000088024a4e660000c080019134ede881de288c3c017a0801085012d3883081675a8006a08030230004ec818808000ef04949c808e080006708002b302a04900381a439800ac045b4000420800a7f013194802407e18c00240d5f84000c01e18c001204b4b0001808001370a4f408086099d4c0004a1763c00500800a9301091c8016186ea0008c154e28009c1df8d0009008029030b8030800601a2840046080013909efe8802612b47400102a93fc002c081437d00031480480802335022e3480b208001676a5d208192088960f00003c81ee520e2001360821b7b0007a482c60568a8001c08006f7001fb08032120d2400340807e29001104802c0905f4900002c804606864000962f0c7c003e08297d70000c880a8779be80004c516c000120800125080065500f7bd008008005ad220bd48034,
  0x1891380014080010f0a573080340dcc980030157638003c08007cf0059108078133f80004e027a2c04700827b2900013482b8080085300a3fc803408003593f45548024080224b0cc51c817c078cd4000a08491990001c8806e1ece5c003408000b50800233037a6500320e3170003a087a843000174801a08adfb7000038802e080003b03bd6c800c054d5c00500812ccb000194803a08000174ffb00c020095e40001602823c00860804e050036688016b1141c008c0805c750090ec803a0801645040410808c0800f0d046d1880880800445004608805a4427c4001e2c8cc800500e171800e2080125f00263483c0080040f6a30ec826008006d90069d4802202d810008c176b180012105824000c0e35ac001008043e10043ec809208016b51a90d88094080055700a6b0802a050dcc00360899db5000030802408003a105bed880240800043080009d0c33c10066080df670022448014,
  0xb7218001e05e5a400105dcce40066080409102ca30804e080005908000950302dd002c080065b003574810e71eba0003a2403b4009c080082900207c8018080060d00ba84804e0813dcf002f5880fe08029bf06517c8094080430f003a148014080026b8f8db4801608006d326d0f081dcd02f2800fc082ac9d000700807620cc7c000801d74c0004080067f64dc04807808001a3023544803c0dc55400a2080b015009e108014055b08006a08013870d8c84801e080007103fa98803c08001c101bc6080780802abb001d108078639840013403f08801da028c54000a08033ad04adf0801e05c784001a1547e000d203ff7c01ce080064736f6a08234082703700017881bc080067f0bb000803691b4c4000a0800b1b075180800c08003fd16a718803205041c00220800ffd0b7b40806e0772ac002808004b102ef148048085b0510000b4803201dba000580360f0000c,
  0x8004cf9fb9a0800c080035500b388803061dd78008608cda8300007c804c0801459002b44814a082436b0001b0812e09d8d8f00001480400801f4b002d9c803616c248010834423800120800035caf83c800e0805e1b001d18800608001bb0145b4802a5bc6e8010e08018b30012a481e6278db0008408006bb00f6b880046f54c000b408001cd097b78818e165e4401a2080169f07ab988018080020b092b6880420f04ec00320828ca9000320801c08041150197b880020800679012e448012080a105002c80803c080e363000268803408001332635e080140806401003ae883de07c90c0012080202710eab8803c07e3a000040679380006020eec00780801c2d08b4dc801e080281f0013e0801e08001cf080032b00e55d002a05aa50001841c2e001344a6b5802d00801e71008fc881c2240a64000a08008410b9b80801e0854dc003c05ac54000c03815400326535d0003c,
  0x709cc006c2f5cfc006008008ef100e4c807c08029830007a4801808002abdbb1fc80746a966c004c1bdbfc007453b27c005a08005fb785ac880d008001b74865b8827c08012710512d080b03c2530004008018ad03627080aa06c01400060805a290046f0800c3f63b8003c1bac00003c54cb980042080227501c39c81060c6f48010e0e6334010e0c06c00068060ad000b80819bad000180803c0800b6f007ed8805408002a1173a6080080803b2d000410803008005ab00355080900801e2b007a908028080002f0800293199c8100325cff9c005a0806c5f003b0880de08020ab0057a48132080d03300011882520800d85426dac827c145dd4000404dd0c006205db2000349016c80078080136912c1f880ba075fe4003e0800dbd36dfb880820803109066dec804e3d7c28002c01af20014a14d2ec001208098c90002688028021b28009c,
  0xa571c000d006a02002ee7b4fa400c008000c508000fb0132cd001e0801021071b3880020c1e5cb00000480100e49fc000e718ee80006115b1c0006030c70000a080178d07de5c805a08a858017a03d314045e080046901be18808a081c1ad0014ec80240665a40042080611b00ab68801c043560000614e5fc000683a1f8005c080079f00589080787845e000d808067e500b1b0813269af0400f6080092b00ece0810c08349670001c8800c080032b235d70804e080642100fbc480140800c5f07cdfc801e6791b0002208042cb0019bc801a08010bb223b8880060801915001b4c8040c8c73c0090131a0c002603a0c00250085d2bd0002a0801216155c041a08014b70456788116080127901082c804208328e1000058800408001f31baef080022b1bb4006408170ff00030c80180801fe70041ac801a05c2600064033f18003621597c0074,
  0x801ca50074208006081d65100007c802e0845e7d000258822801fe48029402568002948e72c8001a03dfb40006ccb55800060800d2b02380c802a035b580010085d9e30001f88084d17db0000e08a269700003480120cc61000100800d2100c9f0813a080071f22643c806008d933900007c8064080008b064c5c8096080006b0800199037549010a0800eb7007ec4809c3dffcc02620800115080012501dcb900200bff78001c08009f52a0a80806619a5a4004e08001c1080025700b1a902340a9530003c1c9ae800f608002e73f492c802a081a579000dc880060801aad1aed1c800e080062b0ef35080e4055e88001208049e1011704805401e2740048cc212c001e080fbe9004df080d002415001a00802ee700d73081c808042c500290080466807b4006c08cc0af00006c8174162054003808051cb0002e48040224bd4002c4deffc00ae080268300e5d0802a0814dc70034c4807e,
  0x8919ed0000748240202924040625257000060804dcf01575c800c1c9dac00061f0080004a08002dd0173bc803401d8740018437964005c080085105aeec802808738cd00012c800c4367f4021256ec9000421389ec00cc826e7c00b408028bd004474802a08003df0ac3a8800483e5300074aa25380012071554001c08003d103bfc4802a0807fb5000b28801e0801f490d6f44801215b6e8006e08006c5080082700319d0046080008b0397b08018080004708000e3105061000e09109c0028080092304fbcc81c40801d1b088fcc8372076418016608001b1378ad48032a6a6f8001c2036a0002c0802b990116d88034088e60001208000d3079aac800c080545500d5248032080116f01f700801e2c4ddc00600800d5507a8dc8054081f9fd0000d4804c087c8af00003c80687cbebc007e14c0f800f4093de0d0000308114870708000e0803607015adc8036,
  0x812c250025ec800608000b508000bf0574e1005008000c1032b40805a08120f500085c80040802fc3003bf4801a080019100b9f0805808001010c88e08036356904006e0800f25007b28806408000e501995080424eb0ac002c05a72402b84fda8c005a05c9f0001608153c50017ac805a74dab0002c08075b90002c880d80cbb8800a0168d9800aa0800eef0f481c83e2330b10003808007e10047e0800c0800c2f02bec88034080ca5b000120807808000592abcd08026080bb4f002164800c0931dc00220859a7f0001088042085fc4d00018c802402f6ac0018080016f009b7c8030715af400022f79f8001e022a54007e03a7f00004080013308002f5070a89003c08004cf6b2d7082360f526c0016080050910ea68801e35a33c002a0800e3b0c5ce8809209ccac0018082634700047c804c0210fc00202db834006434a5a4009e44e238000a0205440044,
  0x6446c00340800e2700176480783be82400260206e000ac5e96680042080023b080052f00fe4d000c0800287011f4c802a080539900a4288044125b7003be09171c0090095943f00000c80060803833001158800c3a6a7000080800829044c0080400814413000180803c0800a6300154880b0080051741f07880ea09957401aa075580011808006530aec9080f00527100036080356f0519fc802c08016f7006334800a0afcc8000204552400160817d470003d88044024fe0005a09c89c006608063670201a0802a42e8e4003002a494002ec6a4100024080016108003710179e90044082c423000580815404870800743ccb9002a408001a56081d8862a081caa50000cc80200808b0900461c800a07ce00001e08000c1049e0c80122a9120004408020ed00b248800a08553a50000b4800212a900000c08266590006f8802267cecc008c7ec3940010,
  0x66acb4007e5ecf6000300aea0001c001e780003e0b797401840800db72054f48428080c3e9001d6c80ee0800419ae52508030080018508002a500f87100501d2a90001601d81400a20814a47000a20805008242b90001c08060080348b000500803a0804c07006f3c80428ab4d800cc718fb0000206d934003008b03400286b3afc000e03646000160816ef1002424803608c6af900004880023bd4cc005aabf4f000d2080b75500044c8046180000da5fd2080c6082f6170001bc801a0197600024039418006c0683c0009008004fd003d6080940431e802d822cac80400087e28007a0beb64000a08064c7000240801a0800377014e4c805e080016f009c30801a6050cc000c08034550584a480ba3b05f000662347f40016039258005602d0ac0010080033d10c1dc8024086499300003c801e08002c50141188002,
  0x1a2bc016e72bb68003222bd0c005e3e89680024080006b080025709bfa100260834ff900005c80220901363000030807e0800853165bf480f6080371b000a9881dc08007130235f0834008006df004d108024bc674800a435a760000c3107a80028088da5b0000d880440853d610000d080060b6fcc001e089090b0000b8800aa3e654001a04a260004c080011b0679f8801405866001380800f4d0021b08102080075704fb648016081b5e1000fc080200800b6501fa808088080ba17000690803e0516dc0006260258005208e92c00f00800c2504c82482ac08032e907299c844c07909c006408001bb030774800e9b0bf00022c05d6c001429bed4000c13a554002808016690252e4800e08013d51d28a080a0066ba0002408002e70301c8807e05f0dc00123bc5f800de15372c002611971000de08d3af300001480120800955467a10805a,
  0x3e2bf4004005a714000e98bfb8000c0800b29009f208040099f60003620847c000806fd4c002a0800e9b0134b0801008003a1024c90805c2f997800360b947c003608012fd023920804208009ef341fcc80965496d0002806882000300802c570159c0804e08286930001a480840801d7b0013d4803e0250a0001e4e5134004c09746403ce12a910027618afcc0288080135700920c803a3285c0003e080d53500019c801208000fb01892080640ce928001e028e24000c08004270065ac801e0806bbd0034c880380801ebb00cc68804c99e7c0003025a52000081333f0001e08015c5000dac80280206340014080e5930003ac804605f730006c02caa800183e0ec8002404c440000c0606a800aa080013309eee48052080014b08001af022111003c080327b0009a880f837ce68006c49eb5000a6,
  0x80008305eb7880320c781c000a080001708000291f4fa1002608001d300babc8016d8448800ae080235100278480060528000002080cb630039a480702dac1401863217b00086a5ffec00ac08008ad013d9480721fa268013408000e96b9960811e080193104449c816a82901001c202a92c02a601b68000160800419273b34803008009f502d35480060b99e8001a03839c000ca14a34009486400c00360804801031f0880f008000bf17bd288044bd3be000a808055390032f080a80802ecd017f008016a84a9400020800089187cf0801c0820663000348808408001eb0d28d080420c414c00720800d131166b8801e099aaa100000c8008030d7c00480802fb3001fac80de08000a708001cd134e71007c080016101e1f88078080164f002c2881264f2e34023607801005b608520cf0000b4803608002770aeac8803c019fe00062080050b258e5c802e08003474b10808056,
  0x1da9d8025a0800a93051f2c8214263994000cbb887c009608009ad001b7881500800b6f02a2888026080a0bd009a6c81681e07cc0036080098fc131b0801c080019101d718801808002230084d8810401e9200006096ece5000014802a41cc80001c0820e55000438805ac344ac0036080637d00067880e4380ee0003e08104bf00109c802208001c9242760806e0802359009e1480a0080eb63000c848108086736700005480ba080d1d7005100859a26d7a400800dc21c002a0894c39000058801c08001010800133016bc1000208006fb002584802808002c529ecec801238227800b6d3cf7c001213cd380018082baf500029880900bac88000c08005ad0ca2108022ac53e400423a4d78013e01ae5c048c109f2c0044081172f0012d480de0826c530000708042169fc4002a080064d485468810c213240004a113404001e080040f02d01080de082d62900029c802e,
  0x41b140014aa0e84001e08077f300c938800c08006fb16c60080520800955085fa480c005e3d4000810fec4022c084f681000054802a080189b0513608066080b1bf003cfc801e0805fe7000d68803008000351afce880aa08000b30800409057bd500900cbc9c004208001b11142c0803a02505c004208009710270a8802408000bf0967808354b8b3a8016a0314e4002e08000c501df88801808000a308001c9069f4900540801db3001dd0802a04787400180807dbd0002c4800825b8ec00940800e7d005a3c8012080043f0036f0803ed10f7400a8080134f02f28480900523ac001e03b3c80078226388013c58cce001fa08000491aa79c80300800b290ccfa48006080976f00020080640800bf502b60880140800481004df0803c0800347080f38807e4e2314001c50e26c00080aeb8c000a0804fff006cc0800c318d6800ec080366b04d3b0808812f9c0000802afb0004c,
  0x80028119c2c4810c086eed900002482a001eb04005c08217c100019c8006563fe0000c14a3e8001805e4080018795698005208016450bd81c80cc05c7cc001a09849250000288066cc53d4016802549c00c608c7d0001205109400400651840048622c7400360800c890034b0806608000ef04151480bc0d568c001608000ad0f618080d24ff95c002a080351d042918806609456c001a08011d700926883420800c0701334c82620841fa10000c0801a08006f10051a4802a0e76b8001619b9fc00122488380020424b28008a083de71000074800a0804db1000600804808003d7883530803008009f70088b080600802c3904cb90801a06dc340028082090b0008dc803663d6e0002c198aa800b20800959099a5c80a889255400c810030c02b8080085900edd4804e103be8000604fb740016082823d0007808102,
  0x80136d0054b48086210050002a08083e700167c802408003fb0b4b548064080011b07029c801e082e1510000f080c608016191fe45c800e0800e1d0026788028080269b00973880140818101000e90805a080061103620c8064080092f00bc94807a0802239000ee08072c7daec029eda6340013a073a2400423bb1980118c402a8001a09046ad00001c802e0d0638002c080ee0900049082ac080020900954880fc080035b08003d700a0a10192080010d012dfc801003845400420800b1b0e3d18802c0803a87012440802e080033d01de2c80600811d3100111c802a08025f9000750804808030df001440801827e7300038060da0015c080c24d007208801c080042502337081b26df8ec00040800ae702073c801e0801505060708802a0800cfb3fb1b4805008011393cadfc8022080030108005270119d1001a34849c00cc08ec5d3000044802808017c900984c80182726dc002414030400c604833000d208002e70171b481e8,
  0x8000c70d6a6880185aec9800120a0efe7000014804e03abf800060623e40042080042d71784883dc01cc8003ea82a85c00fc0800c5f0132fc80026127d00082d03014002608000c10d4aa08142b89fbc000808042dd0172ac80520f87a8002c08e9a3b000070802a080103d2713fc80360811b2d004630801e629a8c00060801fff000fc88012d9d1dc000a0bf43000ae080abf5003d8c8062081a915001e508016080a72d0005c4802608006d9007c88803a4ed314002a800f7000021e692c0012075b980054080025f80456080180800ac10b8fd0804208001af08002dd011dad000a61e288001a080800b00026c804e080076d0041a880ea08003d708bc6480660b9038013c0802bcd00087081e81aff60000608079a30002fc80400448bc0092254c90017808000c108000d32f10c100ea11fc3401b60800097080014b45900100c616272c005c4013a40010,
  0x5c9b000b8080a26b0002a084be0800dbd05054c801608863b9000048804e0831e9b0000cc800808001d300c904805208002cf0343f8804808361e700013880300817b7f00100881041383b0028c080060795de58803808023270bb5f880580d08d8000c74c520006203e8f40052080de410003488020878c08001008015f702b9c880140800c5f396590800c2d8b88001e080305b0079cc803a3a2af8006008019ab0020e8802401bc60003c0805c470038b8800e8ae584001e0a42f000940876a0500004880920803eff000cd481120801f1b0683a083360802d4300536482104e4a6403f008000e90800647021ffd00120a1490003808095e900022080100800869001e00800c08492df000048801e080131900572480080ea9ac0012083998002a080d97300067c80280800ce54b3e94802a08000e33292808050080060d029b60801e089a53500003480125c87800046aeaf740080026f44001e,
  0x800d2b009a44807e084049b0004c880ec08000a30576e0801e43c1ec009a02b950006e0801d8702350c8022080049d006d5084c20803ec30416f4800c21953402240803929000eec81ba08008dd007a28802a0961bc0042a3926000500fadc0000c0800a1300375880348b89c000745702380004b699d000382b1060008eaba5e40008721c6c00120273b000100c64b00014060ad8001e41d8fc000a0808333001488808c082d7330001a08046cdb96c00260800bfb00180880460800a49004d4c808c0810d630000ec813208069170006808114049d08034c080089b4137c080d444f45800ae4651e4001c5b47b4003008000b308004bd0159b5002a080c54100021080060803ae10657cc804208019b5000cc080140bf858001c082650d0000608038080010d08005f302491100400bb590000832e0600030075880000a07eabc00ce,
  0x800071106f80c01808007f70095708032090a040022080bc450003a880320df57c000608000651897e880420802405001504800c0800bb963f43c802a080cd150001e881ae08013ed02d5f481160800097080013d0aad4101420800a6317088c80b0822a6c007c0f81e4000e05bee80004080161305ed40804418b48800f004ed1803ac080006118420080980806d610011f08006030e74003c01d08c0016080025f00cc60801e0800a991c2bf4803c0800665003e1c80720800d87010bd880240300c00014080041908a0e8800c08008e100b20080c0347f8002b207609c004011e0ec007208018c7007758800808000c70d4f0881680800e7d654c58800408002cf1470f08030b0cd3000300801e2f099b10801208000c50a61c48054bc3094001a0800de563afd08004084e4330002b88008033068003c09f880000c019a9800601708e8000c0801459028a50806408009a9003d68802a,
  0x9033a0002a0ca8e0d0000048028080451300318c802a0800a4900295880960800b9b03ff2480d8032604003608008e90ae66080180800329021210801808239e90002408044080134900ae8880700801625064e188002084fc3300010c80900527fc00061def1800a81a8798006008d3e8011e0ca434019e0800025080038f1094a10374163ec802e602625c00424e2988003260a25c0030082dd6700005c807e02dd2800900889f1500009880340943e000140800a75047f18804e05399c001e0896ed70000e080040800cb901e198805a08002a501d64c8008279494001c0dd9c4001a0802185007688802e0800e3504d8148020049ed400102ba9ac005608017e1003b8085c22050d400020dc6b800701437a800380805db900083880700867dab00007880081000029091358800a08430c001808718b700002480962436a800480801159003198809c,
  0x80782b0059788186080100300661481f60c594000480c447000060804e0b00e3c4800c0800ab500e04c805007e89c0028081d61d0003fc804a198b18002203441c007408000530cf5d48018080619100655c80be080854b0003f08092080aa470001e480400802cb3044c3481c436318402e89dc7e4004c0804c73000b0480080f235c005208012b9292278803e080cd67003224801608056d5001d408018136a7000560802c0f01a2b4810e080024100a778825203dcb400460dc7280048080031d27cc48803c0800fd100d110805404e3d8003808000bf06a97880165b76f40012a3e1980054080004304968080180801eef016fb0800e2d5a1c002408008a59aa354804008003cb08bcd48020080236b0528bc8006727d60003a0548ac0072d6eb58006008017f50202c882a208004bd00659c803c08177d30000a4810c1032cc01e849a05402640800e9b08bb14801e,
  0x80dd17007b7c802e0800061025da080720800d8119f4f4804e085e2350002a080bc080013908002a5057c39008a22b614016c406b9c006c07e054000c2a1224000803c604011812e544003e21deb005a00804801000490803c0800f53010258802e04031400060847cef00009080240800ad91f26d880320800115080016f0172dd007c080055700d374802403c7bc002a080006508000c1152a910050080009708003fb04bd31404801e9400036081bb3b0000c480483d723c009608a0651000028803c08002d701cca0802a047bfc00580a4de4013e0674a00018031ef00032080067900700c804c848cdc00ec080064d02b21c804c8ec4ac000833ada4000608002a10056f8802446f46000e8b4ad1003086ddec0000a0803ebd019b0c801a17a3c800ee080d8cd00252c8002080489b003e38807c0800053080036d0443a10096080048103e52c808c08253490009f4802a0803509005ac880a8,
  0x80de190004ac804e12f098005808052bb013ea8805a669b34011a3f5ca0000216eba401869d1d5000a60805da90135fc808637cd1800280818fc10006a8801a08003e50069c48042080135702b21080220805d670010ec80ec08ab3e900001c80360808a79006538829a08031f70023bc81a408152630000d480e410cedc009c06f4540010080048b1b24b4806001fbe4001e08000c702d870800c0c44e8001e081f1bf000594801e081b4ff000240800883a1d0001c080059fc9d278802408034c9001cb08036080058101a13c809008001b101473c8008081580f0019b48210112c24001e02e02805a001c4d8009a01d1e4003001f644005c080092f01afd48030202e34000a080003d077cb880120800f95001b24804208085b700435080060c0594000c092fdc0048080056513557c8018080a5400180806a3d00075c80060801de1000c90800e1d76a4000c,
  0x1049640008d87d0c006408003c70f32f481f2116e8000480800527892770810a0801639000cdc802a482948003a08005a7005124800c02dc6c014a01e7f80032080175d000adc816608028970471d880b6080469d00f9748036241160001812f550008408062fb005708815c0800c9d0de730803c787d48003408000e3080030501ae51008c0800e1716d2a88156040504001e7e9490008e080029313af1c8018276aa4003c08016e1008d9c800c080007f024a2c800cb16d8c0066344af002c60801ae300a09c80ba238750000c506578000a08021fb00ef34805a0800577028530802408003d15fbcf88036087e659000024804408005950b3b3c802a834e20002e97ab5c007e272d78011c080477d005750807c0dbd68030c08175510000c0814008024290202c08012248704000408799310000cc801eca0e78001809f7df5000018802a08004a9011e2c8020,
  0x80078d082b8c80180d3cf4003c3412e400cc96736c012408ac2401aa0806ff7000b40827608001192ed4fc8110100007f3b3ccc80300a3b4c001c0800151265284801a0800a390256b88022080536301d55c801a080c0d9002650801c08093d700a4e88006081963d001df480200891c5100008c804804736c002401fd4400045ed99400480534b4007808016d3000cb480120802665004788804208006b902f55c80060800d4f1329a88018a36728000c01cc50004e083063100014480140800e7100207483580805eb70005ac804a080017505438881b031f53802ca12d36400d24c7470008212ad34000608001751870e080a408009f75980d8800a0dd88c008008093430003dc80342bf8fc00302592e400062fea1000901cbc3000620800cf1048a94801cad649c006004e66c001e08038d50004f880cc08015d7142c808014189f08020e,
  0x801acf0fe65881920800fd927ad1c81080815f3500221480da01de40024a080ac57007d9480380dfd6c000a0beae80014060800000608095e3003ebc80120801d41004a90804822a9c0008417523801f20914ec002208013430e8fb080d80801ecb00db60803208000e932b2d480160834475000090804208072cb0040a4803e0800bf5029db0800a080069d0bc124802c0813d330000bc8042086ce00072080017f01416481f808005d52b9a8480101147ec0026087eacf0000e0808808000d3080023907be71002a08000c7202bb480183c822c010e37e2d0009c0800b890b632880300803d330007688036257d9c004808887c900009c801a08019510057588004075d200030080b03f001d4080120802b270a6c5c80f01af1e4000c080501b0314c4800c080099b001944800e080599900085080422707dc001c080013d32a204802a117c600078c5e9b000240800b576539e8806e4503440018,
  0x804417026f288026081f10900166c800c2416c4001008008330dd814802c7eb974006608053f5000680801208005db0031f4805a080015d053c08800c08024cd000d90801c080013340f0c880b4231e10001408120e90006288076080027705652c801e080009d08001b702e0e10014080017b00ea88811286f3ac00740804fdb000f8c80640856071000294801408050d500303480180802b4b0145048040080ad8100a1c480ec08100b50002b48136080015b0939d8819a4eeb9400dc0803581000a2c81280800bdd04423c80ac2669640020080018501eb8480220803ba700e49080d2b34bdc002a080008b08002a507e2e9006c01b960001e0c7e3c0050080aaef002234816e0800d550cc508800608039eb06c9bc802208193f100028880120801885000ccc8222080009d080032b03441100180802029024f00803208218dd0014a480420811539002a3880420bb4e400be08000fb080057702995900067c338c003e08e330006aa2a854010a6c5a080040,
  0x80011b08002650c9931000e5f0a440046080517101915880120e1d5c004a08004c7021cd0825c08026ad0077588090195b58005c080010f0eb040800a080052902e44c806008001bb08002bd03e10d000e282cd000240222680004080003535c400803871b01000780800dff0451a08082080003b0e282483f60800a5745d2908120023310000278331400129418480034080081511eaa080380800dab4f6e108016094fcbd00000c80020804a0f002540803c3c04b8001e0801a7b189e24800a080008310ed3880f8089cdf30000f88078617708003a08010b1549174804e5ad8d800f2080142f10e9ec80de7dfa38007e0735a400702289cc021c66ffe4000e1307a8001c20f28000387f3570023e0801807001b9c84e0019974003208028750bb3f0801c8c75880032aa8064002237f11000200819b79000fb0801822bc200004080a793001ea88078,
  0x85c335000070807608000ad020ae4808c83539c00de370f300048050f8000820800dfd0054cc80ce08005bf039620807c35c508002c0819211000130802201c62c009203f1b800220803feb014a8480020d3160001e080059501797480220800f5900462080141de898005a0298fc01120804d2f0004e080f00800ab503d08084e008001df00e4c0805c127d78001e0800fd91639348012216ad8003407f8c0000c03f918009c0374100080080003d08f4108064080676f00082880500d7af800280800a851ecc7880fe736a6c00120805dc100a258801808003d15b1ab8803a08000ad080024107e44500020a5c10003c0e4698002808026d5020ad880ce0a7fe4000a0800607003c788012080033b0772bc8002080023908004190106d100fc0afbba90000088390035c98001831cf280022d2399c030277b0400070080094303d3e0801204c8b40006,
  0x800751019a688004080051700f480806e080d187007384803408001eb08003d100b57500540d649400720813a990024f08002080f1a500019480ae11d670012c02b238033008905210000b8801c0c10e0003008000c101d100803004e1e000140827e4b000728804609b1e4002a08008bd00d36880c00809d3d0008b880982c6ea8003084a168000a08000c72dbcc4804203c09000386f8780008209e021b00000c800e089593f00002080be04c79400360800fb3110f8880120804e19005244808c01fff4014e08075fb0002a08044080291103ff388010080e2ff006078800cb67f60005a08114bb00012c8026ad0fe00042171014000a080229f016b188042080038b4f4afc814408379430000e480c2201328004007f1280012080035b0e667c838c08002d707ba1c801e08055b1011d4080340800049d61e3880f8107608000408288c10001208032081ddd300014c801c10000296eb824807a,
  0x22cf4003c06f3c400720800611021fe08030080156700ef80802a4501e400181f78e4002a0810edd002cd88054080006b29890080600800989011bc0801607ab8c018608003d10044b880c00c3af8018c03093000320801bc507e52c800c0820ab30000bc80460f91f800b62099ec013008001cd01634481e059c72400a48d4a84003058a94400120805b79014d10802802cf40001a056a6400720c5ed8004201e874004008005fb0ac7f480860806811018e7880d00825213000ac8807a55251400ee0805461019488802a0841b010003e480300803e33001284803e08016a9000db880ee08010730092f481b21512b800360800bb9015d9480dc09c65c500000c803e523988002808000e32b1da880c8080959b00c69883a208002bd006824805287bf7000060800565057e948036137598007a080194505713c801c0803cc700813c8078223d7c001a,
  0xce9dc0008a080069d46d61c805602488000420803c110060a480a25958c80042080027708002f901a17d045c080d78300295c802e08003353424208036080986f00222c8024023064009608001154700408032ad2e4c003a08021fb0ba648802008042dd000de8803408001670800199028ec1003808006f1013a308330623350003a0800277006e4c800c38814c0042080002f0691e0802a05dd1400aa01cb2800101a36880072079d7c001e0801c81000c488012080052f094b9c8026080080f1b9098800c0872b1b0000508046080867d00c1d4807808150b900038480200852c4000c08006a305cb3c805aaf3fd80030db1628002e080051b032ff483ae080014b08004e100f4b1003208005cb2a58b4805e1f5ff000ba08046d5012f84801809d4e5900000c80862e4300007008043f9001fe0830254f77c000c08018d1081acc80460807b2b000a38805c08002f5163840802223c76c000e01f2a00012,
  0x80085900ec74804e26141000940805b4900e0888156081cd6f00009c82be658e600054080024b0db34880020806a7b00094c801c305e74000e02f860008e092634000808092e7000d6480d80800f5300b704804832189c005408005d1004dcc80600800371095dbc80400802b3f006384803208005150961d8811e28079401f42896b400ea038ff00010080022d010590802608005e7002e0c8084253c6c00761805d0002a0ca65c001e293880003c081dd25000258802c0a3db001da12f2d400480801da50018748112080009d0588d8806208d604300001c815408001a500cbf480de0ccd20003c082b53b0001388186081bd510001d4815c0801271001f74812802ee4c005251ddd0006c08007cf0096d88014096010004208248cf00086c802e080144d0cfd50800208039a700154c801c0a977c003228aa50001e080033d0ad05c801662e5d800e4,
  0x298644008c05f84c00e208003a911fb2080fc08031c3007b18806c0800577521d9080e6088d7190001048184d4a44400368b84b0001203f5ac00a8a13d84001a2afbc80028ac8d38000e20590c005416abf4007e0803ca70007e882080e2488013808d2e8007a066ff4000c0800373046534807e0800d8700f550803c08009a9084e68802a071024007e080a27d0014f881c20d84e400a67a91d800562005e40064080157f00210c806c080457f00177c8188080dc750001cc8028080009d5a4e0c8044082b7090000ac8028087b079000024801408071e1005b6c804008011d102604c80e608021a106e480807e081ff9d000b3c80c00801f7b00265c801e080044500845880280830a4f000168801e080010d011544811602ba9002260816e0700051c8020080079f0863bc805896a4f4009c0800cc7097254804a2f5348000a0800b1b006924802a10000ad027060804a,
  0x8003c70048b4800e080004f080007f4a1b7900a2c3281c0004045cb4004201ee58003c0801ad5006150801a086514300008c80ea08006f1b9c7088168080083fcfbfd8813c08000a7080021d10c3e1009008508000e0ae4dc000c4db81a80008318c6800480aeb6801320800b6f5f6b6c8198313ffc00461060c800480800853029dd88036aaf99400540343bc01da20322000325196d4002408014d5032c548028960c3c000c085127b0000b4803c08163610001a4802c179494002408250eb00053c80f0080a1ad00044c8084080295d02bf24801e08000fb031fd080160485f400061d82d801260806fcd00141c805005f11c02f4083cb6b0000dc8136080050b0eebd880080bd688001005b2d8009e0800bb70115cc804c08176d5001f148066080161b0037c880305ec87800240800977055ce0803c08018fd0017b88006084fe5f00021c807a080320900ab988016,
  0x809343003e10802c08017b90268e8805208016190035ac80080791fc00460800b570176588072050e8c005a0863a9100006080380970d000061f069c001e48ae580100080276b0027d880e008009a3066c68831208009ad14fdac82cad4ecf001c8025120000a1d5ac4000885bf64003c0809d9f00016c8006080132710e4b8805e08173f30020dc80380232dc00460800fd11b1a4080560800a4908807c805e080730d008e688012073674001e080112700a30880066c55bc00687c385c0106080044f01a550804203c21c01026287580032021b5c04800f60f40004080148d22f38c802408000530bf61c80146776a4005e080ad0500015080ea080010d022b6c816e0877f210000c0804a08001c1070f4c828c08002b3032eec801208006a3358a70800e080058f0624ec800a3165c000560807dfb002d1c8040720774000c08358c00380803eef0014b4801c,
  0x801327003eac80021f56d0005e0803a13040b24807270023002c6029264008208002e70056a0800e09340c001c08004e1841d7c804a0807ead003e7886464e2424007a080ec1b0007d88006080df09001e7c802e080009d020310801208d0463000084801eae069000020e708c00722657a8000a17e98c000208022ed0025308022082b271000264800607d0a0000e02a6ec001c3a33bc008a080078d06e028802008bcfff000038803c08431dd000040801608006a39de47480e6419e8801bc080006508000c704145102d60801733026884832ed93608000609393c004e08007ed02a2a0808a080051126af84804e037ad000240802d610047888012080187d003fe480a80800e21005c948048069fe400e608000bf08005ab0308f9000607a0fc000a10a7a800380fb858000470df40000208020b900a94c800a53a31800900800ec3001188802608002f90206148016,
  0x8000f10309bc801e03a610000a2dbbbc00080bc1ca900000480180800c73048cbc80340800133080028d0296dd00800805d6d00124c801035b17c002c2b5eec0024097fe400240802c3900a06c80b403d31c0012080093502d700801208001fd059d1c803c080085300ae7480340801f9700389480ba0802f51001ed88038080007f093c08801c080204d02d720805a081b1ff0003b4802a2ef6380006080065b18e304804808010f134545c809e04330000400800c6d002b8080a80800a75017a3081566c42e40176080c317003de8812608021410c7bd482b82766c40318080470f0005b480b815e634006c080115f00633c80080803001001414805e08023ad0414788018080125f001a58801e8420dc000607d9a000080b7ef0000c0800ce3489148801c2c82c0006208151ed00049c800a08069b5009768806681371400440801e4f0a0f3c80480781e4004897b4ac00b808636b50000248078,
  0xcd3ab300000480180809505006d7c804608009a3003fa8804210003130114fc801830392400688b6e7c0066031138000a2ce70400b0147ecc001c10000bf02eadc8060a7b7f400a853903402780801cf3000e0c819e1c5da000060800515029d048004232d4c007e8b107000243beae8018006cdf800620285f4003c081b2d500047c8156020f20004e067c6c000a0809a8b000b10807abcdcec00060205d000780800115367180800a4147a400783c927c00c808040a301528480540ff704018a080073701deb0802a1b4be4001e08001611852e080141640180004080eae50011108060080035f018e7080c60800e1700b184816a0367900616080174104bbdc802c08359400160822fb70001208044030f680016111e4c00263e1d60002e080017500978c801416bf94001650b1d00032,
  0x807ef10002e8814c027b50005808003e508c34082900811ccf0001a080d815ed7001620815bab0009bc83a80ff6f4001220dd78000c43dd20003001bec00016080047f0311dc809e86c04800160800ec3000fb48032025fa80034080226711c5e0801e01eedc000c03563400120800985002b3880062ef4c400d408007c300a49c802808000831ff7ac800888e4640016062a4800360800779153e7c804e02d36001680812907000510801a3d3174001e08da9ed000020800a0d530c0020080332f0819d4803a08000b354b568806008007095c68c880e008056710008788250080033501984880322586f4006c03ba94000605ae3000180822b1300008080643099d8000605c51400420800af1027df880501f15580022087a9c900015c8030080d44b000174813408105bb00439480f072cfa4015408525bb00003c817608100c3001718805a,
  0x436a4006203e518006a080070937d3ac807a08016a91193b082020283a40620a9a834001c01e12c000812d27c0042554e4000600806ff10019008064080098fa482d8801824abd800b0080362300b2e8806408003ad1397a08012080044903b58c801e08004451a7d80801486514800b80800bcb123ca8801208018eb0a3494801e080003b22daa8800e01fbdc00240d2f64005818be8c001e248f58005c04178000162415b400440800cbb01cfac80ae0821a2b000170809a23663400fe080332b06c4c080602af680036a023a6c034e5241900018081604f002e2080140a71963000008807008016eb0447a8801a10aaa4001260028000602bea40003a0800347026b14800808001c11bd65480040c1a640080b2b67400301782340036189e38006408252e50004208072354924000c0c43ec004e,
  0x853cf90000648082080983b000d9880120808d0d000a2c801851b73c08a0080043f1ed9bc800e0809c350002c8801808a0cb50000b8800a0800d690046d480060819025000138804413fea0003c08137d50001488030019a78001c362eb000480800011080074513b00100a8023d900020080028d008ed080ae0f25dc0010115cec003c0fa5b400260d6090000c0800d4f360bc8802a45358400967497b801422b49dc004408221c90000a482aa080465d002568821008002a50800301020cb901d4080066500d6b0800e02974c00d2049eb000400801609000f9080cc061758008a01d844006201fb40003c8fb438001808008270066c88034276db00074080363700fc5880160803be100045c80b60801e0b00b17080101c4fd0000885130000180803b9f00655080164e9a2c0014c3e89c00540800955132bb480666c3e7800b408016c3000e608022,
  0x69067c02f8080006b080024b1686cd002008020c50033ec800c080b8cd002534801e0801a2d0228b08018080020bc2828080c02b390000ac069dc801321d555400e004db6c00a003e394011a0800cf746c95081a0080091d1ef0508036089ce3500001c80760804f91028608801a019e1c000608521770001e880760487a4001a07e038002a0b54140004080a91300027c802c6ead9c004608197b1000648800c081474100294080a203b9f4012e02afa0012c08000f102e70883be0899ab500006c8026080002f0a87008018033af00010086cae50000f080d2046b54008008035e704293480ac3f9e0400962da4880044082ed9f000100800c08074dd003688803c085a7bb000230808a3b09cc012c1458f40006080207d007bc88006080f4af0001cc801e01f270009a056b8c005a037ab8007e083b46d000654801e0800199080025704f651000c08133f70002e88026,
  0x215f80082084ee1d00018c8164080a2230089e480300803c17003f44810808eb1cb00001c8084080059345328481fc08295910005f481c4031b440154083866b0000e4808a0ffdc8001e08000fb01e1ec8008080352d0107fc816c2315ac00e608027e3008f38804c02d3c00018080096b0941d0803c0821559000408800602010c00e40805c510019a48096035ec80002080fbe300321480c0081b15b000134806004451c002a16fa80000c0800e59163e988088081ebe900010881e2081e107000bcc820a201b8000c00af400001c0a8eb8001208015c500eb14801e0801cb70a3bd8800c082255300039080800800035080005321b8d1003a5476a400540804c0700066c822e1f858801d00800c61001988801220008c0064088e42100002480da08006cd02f1e8807002da0800080804be9028438805808c409900001880480804dc9006888800e080050b005174801c08001d300aecc80a20bbc5000ce,
  0x1294dc00240809bcf0021ac80400b4fcc0008080253107c124801608240ad0000a880ce01e3ac004009c33c002c9bcedc00360ba238001008045ef020748802008015bb10c7c8801c08023b102cb80800208001f301174c804072404400ae0800443004f2080320801127008ac48066042c7000221230e4004e080006b08000a31052d1003ed671040010080101f167c04805008000d301cf34800a0df5c0001e08007cf28e90c809008517c0096080149f000d088006080134527b604807a08002bd2a31a8803c08002ab09fa40814a08afc40052094fb7f00001881a00479c800a0084a26f00007880c6088cc45000054804808004495dbde481766a0480026a080006702a08c80ee0802beb0ad7f0808a024aec000602adb00014081b22d000088800a08073ab0004d4803001df34001a08083a7001ca08048088ee9700005080540b1dd800a63c7b0c0032080004908000970c7b290018,
  0x81ed630000c8801e1b565c0018aed6dc0018080221b003e2c80c40295ec00080822e3b000f348010080096b0bfc64805602b19800180800c5f04ad38808e08006df00300c804a080b28007c0860d39000030805c080a60300485880f00801b23000c08805208003050066fc80da057ee0005e1b591c00600800cf7002c4c8072112440014a92a81c019e0800c2501cd10800e08119e9004c6c801e155b48002808064a3008058808a4f248c006e08090950014c881c00800f0d3b0e088192c5c2a4000803ed9400220801b41036d20805a041634009c273c8400500800fb35399bc8114080cf65000c1480181e3104009a32a948009205f4040024081068d0002fc800608004930075d080460803e410003fc80080800bf500cc8c80ba0853537000040813c04837801b0972498000215d42c041a15ad90001057d5f000360c69fc0014,
  0x8017b9000ad0801c08002a101b55880125c02d4002408001e71f038c80d2097b2b9000018806e08075bb00072480d045549c00f203dc58006425fc20004a4d8b4c010e0800e2f512410808803df20012008000c7080051b037c2100a808001155f4510815c080038b038fe8807408012530015b08022080863f00080482d208005c9005618800a090d4c100003c801e0803dcf008958801424c6b00046021c3c004e1f219800140803841057e00801808030230048b0804e133724012601f7c8003608012bf003344801e080cc23002840805408c337900003881ae08001fd6074c482b2097a2800060a07b3900000c8050080793f00037c8052446178001408ab6000840227d8002a08d0c4001e0779d80046080097100246c800608016930a7490801810b900010e080144d02021484680aca7c001a0800359007060800c952ce8006608006230e41f4806007dddc002a,
  0x2b06800060807577003084802a08009e3081b8880060802b7b00bba4801e08001510da5e0800e08007cd7c88848012aea6a0008408313c900038880340b64f003a80842ff70001e0804e08005cf3eae64802a081d33b000870809008002870e469080805b89b0002a01a624004e23e16000fa0800fb31d5a34838a0af0f80138890aa8002008000673d58488048045248001804680800280803aeb00118880b0080035920b148801c0806ee901320080380919cf90000108048028f00004e0801b410012ec80040802ec101295480144e57f40024080b52d000a5480100356f40182080033701263881380800dff539f98800caac740001031c4a00002ab320c005a635798002e5dbfac001808649fd00006c82a01f3cd40218ba217401de03135000680817d0b0001a0803008006f70a3480801859d1d00030054350007e0804c67000e448072,
  0x8803a5000088800a028704004e08066c5000e88804e11202c00068b9b000018080051100b0d08042081ddbb000144804a080010f39612881fe3d2e8c0048356bb402641128a403ea08490cd000350805a45802c00c40802f510173f48012081972f0003f0801e0832a6d00009c803608062a5014e08801208043ed005b2c801e0800e9b015108802601cf1c002a1a7638000a080388f02c39480cc082255f000b4c8006051090000c08002510383e8805689a6140010082ce9700024c80723763f8001a03c184005408ba5cb00001c80a6080be09000360805a0803acd000f0c800e080003b513c5080542c0a08011e080877f00af2c80c8ac79b4049608069e501b570802008021c1055b508060020210030c0805189004d088070081b01f000108802608004b147a9dc800a080002f080016f07ed39003614cc7c00120803469000828801a0802bf90008ec803408002514fb0b4804a0830ffb0000b88028,
  0x1931cc000a0528a80026080a6910087ec801e0ee46000760803c9700576c804a371ce000b26e688c014c15dabc0208080093509d23c814a08215f30001808332023e94003a053ef80008049d780070080008928219880020d85ec00a80800d8148d3fc8028080420700b964804402babc002483873c0078028e64000abd6240006808004eb0f15b0804008014710127b0800608018070928148054026b44001205575800180800ce5079848801e08019451e708c801e08003130068d08024080064901b46880260801e25003784803c08013910b5c9c8126080074502040884e030275802644bd85000641a5308001408021af09ade080060eb7fc002e61f248006c080f763000120803e37c54c0010087ebef00003c8012635160000608001910beaf4803c08004fd02e0bc8006080005902dc30801e081598f002c4c800e08095bd0010d88030,
  0x2c0a18001e08000971dfb2c802c084392d00007c80a608598c30000a8805004a4c8021c7c3fc00442c319d4003808038d7059bac809602272000a608009ad004d94800e080031d0112a8800404d310005408001f704fdb88030493e78002008044bd00ef788286080103900162c800609fb10003805992000180800ad92b489080b20c0aec0042080009d069408804a3cba14001e4d5b8800527b7704007e08002d70120488012080015d01245c80540800f4d0546e4801403b684008a0813e370003708436084cafb000084816a08008bf6530b0803647c7c40046050ec8000616793400180800ae786ef8c80ec08071f50024a4801c0808021001d34810e0854a19000030801a08013ed041404800a070cf8000805e018001c08000670800509034da10032082178100008c80b208006650f68e8803208126590027dc805e080179f19a478802a4ed9ec000e0651380006,
  0x14afb4006c089df7900009c804808029bf0328d480680b6d2c004e08034d300a4808010151f2000740821d49000bf8807e080cb650005b4802273c93800d80f7c3800de0800cf7045d7480020800d2d0026d88018080317f000b98802e4e6654002608006df5f79d0803c080486d0004a880be0997e0100000c80921ca1680034080059f03f930801408202c7000cf8807808001f30ba2488046444594000e08019c70100d0801e082ebdd0003a4802808000bf0275ac808c080001f7b98fc8436080078b6c2b2083da043b4c0046080364f000c60802a0807f150003fc801808009d9008274801e088aca1000060803685065c001a08001a50c5500808a512b0c00169d68c000084ff7f0008408067e5000788801808001990095088072080a4e100118480346f40ec006208c818007e02a214000c054cf400281ad9fc00120800223024420806e08023a7001514802ece7a680018,
  0x8019ab041f4080b6080017f080020b01663500480c21d400460806467000828800208575330000f480180311a400d6080067f1b0c78801408003b96f0df080063decac0042080279b0016a080400a9f20003e08009d900a21c80120c5c80001604554c0080065f3c002401b2b4004e495d7000d86b8f40008408003719062a8804e0807c3100988c802e0801df502d0c080426b9e8c013461e18404b4033f8401e64aa1e000740800b7b7f1dc880280803a51008bf880060c09cc00300805179008e5c800e0803ec304c420800c998a8800420801741001d2480be24b508001e08574c10000b4801406e01400120d6840002a239984006c41e0e400040803b2d01148480023e0848001808004a3015c0880222814fc005a0803653002520806208004190382fc80ee087813d0000c0835613c9e400c408008bd02a71480aa1a99780232,
  0x80028704ab64802a92aee000461a9694004402e4b4019c1783a402f0080464300952c820e08047510402188258029838002c080723b001df0804008000650bbef0805a492d74000e086b4000ca0308c40008263b3c000c080037107dfec800a37d3d0000610d4840008080194504f904802a080003b08001b7114b81001c08225d7000dc8801801aa78002a085824008c091b9310000448058080002b08000832cc7b50006080e16d001bf0803e08010b101c19c806604a3c8003a080031d16bffc8002080041b014930802a083263f0004fc80d6080343700147081b2080474d0004ac812a08000716366188044080546b003a90802a080091d18bb04805805d1a4006e75a97005a02aeff0004005559000960800d8b1bea6c8002080015d3cde20800a28c89c005a080227301dc58804208038c5008a0c8018080f7790038dc802c080031d08003fd01c2bd002a0f34a8000c0800ffb0060208010,
  0x88ab7b000034808803171c006e0a37180010080003d0416b880020c5720d000004802a03fa300028ae900000ae08306c100057c801808e3a400385d1b4400ac02295c017608dc40014a2ba1bc0010044f3400200806b2d004c4c801c08147050005dc803608006110475388012080179b0088148026080017b080022d09bca9001e099214005208003370276a880b653b00c061209fc880034032460001e0800abd074e8c806e03a40800221052c4005408001c100d88480360806a8d007770800c2470c8001a08006fb017534800408007e127831c801208000e502b3388026080b2010003d4801c66d28400061ae4e800301be86800481b838800060283d4004e207ff0002c099f8800940806b590004b081a40806157017a48801408015831662a0800408020b1000a38804402a9b000100819289001830803820b5400006,
  0x8005a7087d5c8186033a6800a2080074bc8abac8098025e8c007216c430005208b43400022343e80052080a0db000e04802c324af40088080028d08002ab020a0d003602ca300284081bacf0004e880601c3cb802260815edd00039c80f208010a5007328805a229da4017e080597b02215880208836d800220438cc007a02d550000a0800047080022d1c27bd020a0ffc78001a4ecf4c002241ca900002bacc4400e20803b450530e88020097238001c531ab0002c08c904d00005880062e5b6c0046c9e2800090080016704c92080a802dd500438080109d3b84a08008080065b353ef080300801f0d001990800a201894001a56f5e8001e0b4224004c2f5134002608020ab0227f880240fcb8000d272e7ac001008080bd0161ac80bc1839ec00602c71ac00e40537bc01ba080534501a358804a,
  0x800bcb025500803208051230003ec802a08003a10085e8802208014a100456c80ce14def8003c0800c2f01e050802a0801ecb037d2480460818ba100021080140800a6f086978802a080468b0268b484d805ce5c007e08004550800905003a99015c080008b4e777081e610f7c4000815fbfc002a04f900006a080016f074ff480720804e1d002a788050081042900069880060813e8b0032b480de0800199080050900e7a10096052acc002805c31c001e03f3d8001a080035b0c19f48066083b857000118809a37542c02cc336fbc002808002a10635c4800e080020b35c0b081de06fb04007e53206801f416fd9001780801e4d0ef8e080f0733f80000689e374002c56e70c004e08058150042808012048ecc0046af18b000020803d7b0008148012d2c2d800780800493139c28806c142d2000881c9f5000080a93c0003a2e424400c808003771ee3bc8064,
  0x80397d00a758800c08000e3080011502e2610014087d51f0000988088083429b0000a885184716c8013635a7440102080006d249348800e81a03c0082080040708005d1006af900440d83a0000608a7c4001e0a85c800160801c270356c4808c252c2c004608005810144d8809e1aa904002a08010af0d1588804012c8b8000e09329e90000348060080007108000d32a6b3d001e0800de501a6e0804e0995bc003c67bd7c001259481800360719a400360800d13113b10800a269934000e05ace000820800f5b0077dc8002112cd8004c0800295005a008014136988005e2e3eb403f05456ac02eecf6d20003e08005bf00991c805a08dfd000120839feb00007c803c02d9bc006c080013324e9ec80280802ce90004ec80180800c950020f4800e080051127aee0808808533f3000030801408007db089c78801e20306c0064080696b0008948036d03fc8003c,
  0x804d2f0030c4830a080215f001f68802a66fbf40062080136911a260807008001f308003b9009c0101884662100010080017508005990190510012080125f06cc54800e089450004c0591480006069c0c0140604054005e080015d080050301d671001408ce7800160800e8f0068c48048561bf40060080009d08000fb342925030208035c3000cb8802a080bdb3000244816608000e30187088188080151f00bb5881ea174abc0080149e040066080491f0437d88030081b6970008d880900ef90800285dcc480078ab0bb8002008008cb001dc8801008017a5000ac88030045738003c0830493000540802c1c7218006c13213000d629e8e4003208004cf003e00807e0801cf9011d14801608008db004758801e46d5ec00780800b2302e14c80500801c4f001604804207cc58000408006b90a5d80807a0800b2d05fd948024031de4000c01af24000c0306ac0012080141b001490801c,
  0x80038b724804809602cd8000346a6578003008001c9955a8880120f4a0400320800089051bb0800a08003cb03129c807a08026c3025f58805ed3a1fc00c80800a6101091c800a08001f308008c3008aa9000e2ff9e401120800af1003258803205191c001c049aac00449348dc002a08001bb23573080400800065080009d07e87102fc0800151229cd880a008001078c74c8827205350400ba17e300003a76f0740006080052f00d380800edae63c007c21516c00ecb2426c00f0080051b0fb3fc8004080096b43cb248014043204001c080100f043e548014063b1400220b6e200030080034718af8080426d9cd400660802b8d0267f080661fe2ac005008003cb0a03cc80e414dafc00760800a7f02b1d080e608057d10015dc81780802e010173ac800e279578000c080092f005320809a04c59c001e0800ef90031508024080229d0958f880260816ac3000a348108,
  0xfb698003621043c00703abe3400de08004430ae5a0803e0803a1500149c8072080017b1122808024080021d009ed8804030ebc8021809076ed000058803a2d8c340030080079d0ef13c8050189ebc0064961af4002a048168019808002930064c883ea080a56d0005ac8138080a43b0003e480c208001d37769008006081997b0001fc8024081882700238c80300823cb9000224802401db0400420800257059d8080221d975400420825bf50002588014021d90000a08008bd006dec8002080ef6b00086880641f42b000927b19b40072082d9190002c88048244ee8009c2071a00004281aa8008a0801169046a348056061898009a134d8400c80802bcd03ddb4819008112a500216c835c0804a1d006c7c8190199c74006001b534004a65af38001208036d10120ac80400273cc005a08006a310bb108008080014b0133a0808e2cc6c400ec,
  0x8000e908006110139bd00f005dc24024c08000e510d0f4800808185ef0005148016080199320013080080807b55000460803608007ed6903c480100800b8d00ac44804a5d7fc00028081394f0005708026214b2c0060425894005e08004c1982608800810000891875b880124fb5bc00340800277990bc480140800071080024118f165001608000d308000e98739d900aa080329f00bc54802838a77400200c8b59f000004801e02fc7800a6080025908003df0115bd0014022f4c001e0807c370011f8808a2a6ed4005410001c10340b4800697616000fc1829780120086569f0000588304085fbb10001e0802c0800ac1728978803c32851000063f35a4005e0804ee901e2888096087567100002480860811e910031f082340801541040e6880100286f80036080157d01d82c8006080025f00a83080380800e3b00c5e080280800a9917ec5080320800097080010771576d00460811359000120805ace4444005a06caf8006c0800757078720805c,
  0xa5010c007c13f494001e08afdef000048803c0801ac90008d0803e080405d000b8c8004bdee5c0038189e74000a0800f950795a8802c2a0af000420828b7d000074842008073ab00076c804608007093582c0847c6ce4f8001e82d2ac00460800377217080801a08000530fdbdc80580c5214001408002cf045194804c0801693002c34808408000ef023dfc8018714d2c0036080030507eb8880681aeb98000608000bf0a5ddc802804ab5c001a058dc80022169f74000c080e453004ac4801808700e10000cc800e080b1650071308010080067f0d587080ce027074008201ec30003608002ab010134805a0802ee70293d0803608014bd09e70c801801ae5c001a0801c73009f80802e03d0d4000608040b1006e2880185a8bc800420800dc7007ecc801408003fb06c494800aa854a80048080089b00946882e2080045505706c804e0800abd00a6f880782a0c780312,
  0x8526c90001d4816a033d8800be09f81c001e050460022e080c34037e20e4e8004e08b598b00003c802c08005b30b93e480d20800a67085330805823bf8000260802f050005b4801c0829599000da4800216b778001e069794001628d190007808002cf922560803e085f52500003480300e7e5c001e08040610006e8800a0cc714000205c410001208198cb00019c802a3eed48001c0330c0002408003350ad9e8809c12f6c0005008c033d00002080220800dcd16796480c231e838002414a1300054086b773000218801c08002bd56d8d0804a08006df95611c8042080bedb000488804808011f50033f880122402fc00540b3a2c007c080035900564c81b20953e0044e080999b0004bc839c080044f080047f0077f500140811e1500211c8060095b68100001c80280800151080016f00bf9500600801567327ef480080800e7d350314801e08020e7016a3880420805e070043648054,
  0x42d9c008405d80c02a608009d9004d8080a00ddf40003208023b100440c8106080106902dab080840803c9700b02881b802c4c801a2051f0c007408004630c2b248034064b54002608021f5003a88802a0800925003124800c27f5cc00160963600006080185503cf3c801e08431a50002588012100002f9ab7d4800e0800443008558805208001990aded4805008112370000f480040800a39023754809c08005290192cc801ea682880038080707900b1f8803608029a703b5cc822e08005d102bb20833604291c0006092f18003411748000060819775000b3480185d117c006e2a3518004c08113bd0041d0802a02e98c003608016e50460b08018080150509342080860802ba9028354814801f37400800800883006e248004080031d050ea480260bd5b0001e0863ded0000dc809a02838000180899d0001e368f4c001a0800593141ee0801c0800d697a7978807e,
  0x807703016d7c8030080199700d614800c080040919e87c804208004e119ae388036080321d00089480cebfc6b0024408028bd01cf98816208005ad0800655003fcd0044093e83300001c802a0344480030080417b00086880600803995000f0880185be26800d208008a50becc4800c08381d10004fc802809abe4002408d17f500003c802c041ddc004c080010d0288fc802a0800fd10a656080140800a130cd4a88076081561f00021c8084080071f0379148132080095f001ce0819208003c705490c805c080059308279c80420805803009140802215350400b6091c10008808001d3660a80811a0800b470061ec83660800eb702c280800808000b3080010d1630f1002208009eb0019a4802603ec200048080018d0800623009cd1014804dac000380312d000104b0b7000440801039003a18801608028df0005ac801e080221b0009c080081c89d0002a11fb7c005a688d38000a086263b00011480800807a690004fc800a0f18000116,
  0x1baf5c0042080003d0b05e0801209d32c0014080637d00f614806a1a58000018080009d080012508a0f1008402eba8012e027184009c080671f00077c842a01b5a00024080013978b0b8801e2861940014080058f010144801208089c3001c30802e7af214009005dd8c000225d230003467819800e4270060004e080095903d2248236b7d2c8004e080f9e900016c807e0804d0503af40802e0845c0d0002dc800608069e30190c8805008006077abfe8800a08007553daf7c801e30d518007a0815d690000c481b60800bb9001a6881fe02c2cc00460805147001680804829d0f0003c0806ffd01cc38800c021f600068aaa610000408018370020e880c608008dd041f64801e08001a5128f40807a019ebc003003929c001608055a9007a40805a080d06f0006fc827201b53801f80800dc9097ca88010080027701606880480cf828003c08002e301d97080ae,
  0x74ea98002e081aec10000fc80960800f530016e0803c08043eb000888801a080023900850c8040adc79c005a0def00001a08004e106dcf480640210fc00029f9400004281f9c400060801543003530802e080090500dd0480141965f40040049dac001a2da988003008022b70ea6b8801e6c817c0072080011516d998808408c09002d608008bd2c351c807202a2e004a2080037388253481220800617011198804085a4d8000e0612ac003408031c70017ac800c0804bdd0008dc8006080017519c1d0802403c9480006429834001468d65c003008001b70122a4804883485c001608002e3c61ba8801402fb900088082b1bd000060800c080004f08000a702e24902160803119011e1480aa93b4c80028027dc8005603ea9400840806929006e5481ce09f8c80102080096b050674807e02d548000c08021e901bc1080d042c9900006,
  0x805dad00069c809c5a0dbc001803fb64007808000350800083104ed5007e08007b5009d5080180800e6b082ec080200800161aa1e00801e080063d01471c802808036110014dc81b206625005b208b93c0196150480002008000b324a5408016080016f00c9fc8006209ef8003e080db6b0019dc8018125b3c00a802adfc0046080f60d00228080442a0d780018080026908008210086690178069ac8001e08006f103a14c80080803cc700672480040763d400624afec0005227af2c002404308c0038080033721c1e4802e080004908000710ae859000e08002a114e6f4803a08002932a319880602f5998003c080074bc66cc08018080032b25a070841a0800a7b02244c838a91a3b80006099bb4500000c801e080207d00138080380365b0001e0d2e74001805df14004251cca000284b84300026080025f0066f480880629ac0056080005904a768802808023290020588008,
  0x932478001e0800e871bc8c4800e487d00004c08000bf06b1d881040800463009ca084f80854de50000508274081451f000918802408003e5d27140801808009f502f55080140800f0d00ef48803408000bf067980804403efc80042080005306c0bc8004080006b08009230282250002080071f3da068804008097d3000e5880143359c0002e6f318c001808009ad14bb54802c0801e07021604811830449400020800101080037103bc19001608003ad15342c804467997c002a094666b00002082a608375c04260db398003446b660009017ad80000c0aa028001408012af001540800a0282e4004a0b060ef000008807c734520001a08008f9027b74801e0c6830007808013d90029c0801005ffa0000c08005d1026bc880a8d94568001e08057ef0156e4800e080036d447fe080760407c4002002183c0022080f40d000210802408070ab0003d88054080020b038a00800e080cf0b0006dc8010,
  0x80f70f000a9880140801c09134500837e0d5314004c0800b93002964803208006830a253880420b86be100000480120ef26000580800a6300843080260800b6524803c809c02338c000a22b498001a080010710dccc800a03237001bc08000b5015138808603ed0402fe081436f0001b0801808007510046208050c30580003c5b11c80018080b443000808801e039be400280803dbb0142a4802407a0c4001815756c000805eb8c00044e4a3400300805fb3002ed480080808f4b001cfc8594d5878c002ac6a930006408005cb0029b88048090671b000018800c08018f5003360808c08001eb0c5818802e080045d0039e4803008e50c005411336400140806ef901abcc8016080269b006d50801a02ef54004e0dae40000a03e28c009c08047b102310c809601b88800bc2963b0000a30d53c0006080006d080011b0b259100ce3e62ac005e,
  0x1cbc84000602cb68001408006ad8de0b08042081ec9100017c819ec034f0026808003557c9f20814c59a8180010080018508004190102d9000202a5bc00288a04bc000c08002650139ec80807bfa3400be08018ad0873c080b66c955c01ba082bad1000a20804a04c75402022f03b800780837c450000a8800c0804d2902ff40804a01fe5c0036080059903694080603bad00002805f430009c08013df01ce4880320805215000544831e038ac801240800463056430801408000e5080020b1885b900120368b40006580648005e05d054003c0c17f4000c08001fd01eabc80620bbce800a002ba8800140227c00034d89c48004a08053150172c480340800709080dcc83f602cf7001200818553000750801e02ab7c000202bcd0002e08072a300030c804a080440b02b00080c60804109001354805a080188f026440800c0e63d80040,
  0x8005fb031dac82a211219801180dfba8004e0800db70010a48020023e1c006608352b500058080180801337016c70803c0653180268487a5800e6376c6c0042080010d00ed08802817149800140800191013c40807608000f10223d4804a7486c00030adb6a00028080013d6a1c10803073c230007e0800481248fdc8018080016f11177480360804b31003af8813401de700094083f2f30002b883cc10df10005c3014780034080017f00ae90802608003ad1d7d3c803408008ef0262d48018a248fc000c3a6a4c00200814f9500340c804208023f30049f0800c09a678003a0e820c01a4c3216c006e08023350008e080cc0a6261500000880a009179730000188020080134f0019b880123db6dc0012080377502030080780829999000190802a08004eb0044bc81c008000a308005030547a5006208335ab000088800a08000df2cdffc80ba020eb00030080f37300021080f6,
  0x803bf5005dd884f8158b3800080800c3142f5d8800a2be474004213ec30003202152c00220804897012258803008012df00160880c00802f7d0068588020080187101049880422f3bf4007208003d109adc0801008021dd010fe08072932e1400861cf8100034473cb800d205d1ec0062080100f006ee0802aaeb7bc00780892c400402fcd9c000e08001df085400800c01e118011201c4c4004419e4cc00420c4af80006080121d0a8bd4804e0828e05000170813208030d70031cc81ba08000f10124f8840e0800d87007fd480960e6d3000024ad74c003a146508001a105b5c00420800acf361b40801c080560f028908805601d44c00101861a40008082376b0002a480108db9c4001e0800805012ab080560802e5700abf4802a8d2db0000a08016af03801c805608070c7003b3080640802b970007988014083c9fd0001a08082,
  0x800a631f9e4c805408000ad35314c816808005ad0f271c80100ddf0400120806b0f00969080cc08030a9004098800802a8c8001c24b7300054080642b004fc88060081f2cb0006a880600801a2300b328840a24eb4c03ae08005c900aca8802a33dfe40010080113920411480420800335009840801208012fd0037a4802a0805f27000558801807f6f8001408019b501bb5080a0334590001402e958004007bdf8000c0804e5f000d50802408028db000618802662f404000a84c19800868de50c00a00808dd90003e4801402a7840070080060d016af4801a08002950b0a408048069c700012082055500024480042d3d5c001e08001cf14e9f88008375cb8001c136500006e0d33c40070025bcc007e080028308002a501ba39001e2d7aac00060800199033000806008005e7125340806c08000c52525e880380d16f8004e080031d01888c807608001a50251708174,
  0x4fe708004a5e387c000c08006a102540c803a080cd1f000b888026080467f017e94801602c7c0004e2f801400e68e84d80004080993b00111080180527a0000e081da1700070c81960800443005058805008005fb04ec0880227d4f0c00207ecc040058178b3c0006a542d8000c08000831eaaa0803e230c2c003a08000e50121b0818008231d7000b1081d40804c7301b528802a0809a8b0005ac8008081604b000314800a73a13000080800175013240805408005950dcec8800a08091bd000c54802c08006c500493c802408002b3009f34802208b3c6500006080e63009ac001019df1c0074094f59700001480820800aed174378818608005db33633c83000806b57002244804a0804db1002db8806c0800f470016d0800446a058002608328bd0000f480480c841400240813f6d00010480180801f8500073c80b206ad7000200802197000a908018094360001e08021b30007fc80fc,
  0x80f2a700044880644faac000064ef59401a008000b505d3f4827a02b800001402144803760801c4f04f86c800e0822ad70000b0805e080045d07d9dc80ec080184d01849c8010080384702691c80360800581003db0803607c9bc000208047e1027ec0807608019ed0031d4800eb3dbd8002e08024af0a7b74801e0801c8b0033608014a8a8f800840802c77006770806c1c4708002808015d7000d3880242df300001407f07800601a3998008a0802795000fa4807c060ef400087c35bc016808194bd00053c80be0806901001ef080120800175043bcc804203c6d8001e01ead4006208001f7080037101a0a9001008000a7416ad8802c0826579000490805808274730005a080080e7d90005a08010c90020fc81560800a9f01bad0808e045fe4000608010850030d8803c08000c708001eb02c551004879c5c0004402934800220aaae403b606aa7803540803335001ba08004,
  0x825add0001dc836018f8fc002208018c704d100800c08003cb08003d7014a19001e21d50c00120800a970f7908800621abfc000c086078500003c800808bdc8500004c8024080050900b56c800408008f55f89a480b4080259f004fbc800c15183c000e097b6800be0815b690004a4803002a5dc00842eb41400060805413002d78800e0372dc001c0576540276080006508001af04dcb90032142f9c004248e2f00034080396b00043880181eac980006080003b08003d10daa85403608009eb001ec08078039cf000261b3a2400c60a787801240800d85268cb0803e0803235000904800a08e862b00006080240800d69059cb8801208022090034d4800208000ad0800377029631008a080588d01353481068d6210001862ca600062081c20b000094802a0b566bf000008801c080a7b900141080b402be1800080800107048ff88190065388003e0c3775b0000048028080080f02c2ec806208482590000c88030,
  0x80009708000c51f412100040346f8004e04dcc40014080062327239c80122dda9000222371740030080dac3005244804e080139d187fb0800c08003fd3887b880c608efb33000024819a0800b5d0029a882620802867095154820405388c001201d4a80030080358f0241f88014080003b071de0801608bc44000208024bb02839080284d96a0001a080071f017c3c80180800af300229480240815ec005a0806983002a80805a8d65bc039c1e158c000608046df007cd8806401a7c0001208000c10b89ec800e080028700c980804e85f69c00b808001a307cbe4800e0ae4880016cd01f4004a08004bd5face880100d144800300e5b48009801ce58000a08b95c001201bb10006608001b70211ec815e152db80096259d9c021c084be53000064807c080096b1f21a4804a080138100177880ba4640cc00100233ac01080802a65000c3c80c8,
  0x80a64b0091ec800608000f10245d080aa080410b00ef6c80040466ec000c0fbacc004e0803191029520802462aca800180b0688000e0321d4002e09df50005017d6b0007e10a52400a60800c6d05ee488002a569bc0076080009505845880260804f6701eefc83a808025bd000c5c834e084daaf000320802208005d12a1cd4807808005fbdbbcac80ba072d0800680802fdb01253880040373e0001a0d09ac000a080266f04c0088006055adc0054080012507a8a4804a080217d021130804008fd300006080a3e500093c802426ed3400068f36d00012087b76d00005480065976c0002408016392f06e880680de9280024080f21d004a60806c0808951002c78805a666ddc000a080153d09ce40807e080033700672c8218080630d002864801897decc004008000b3080021d03f84d0014080068300dec480100800bb90226448068039e74025e080378d0006d08018,
  0x3384c00a20801ddb00139881460804d51000664802a08012b90030988034080015b00ac2080925a9acc008e080124700c4e08014085d64d000028802208006530cad348092080006d080017f04123100ea0801e2b00baec82f20807a8000c0800047080013304b001400204b184002a0800b9b0155a8803c10ce7000400801f39010350804a08002ab02776c801e0c20e0006a019b84001e0800cb516f4d080fe0d78b40046080018d095568803c0849a4b000030807a0833b1d00032c8028086314300009c801e0809a0f004050801e03b55c001e208698005a01ac1c001e080943f003af88036020ba40006086bba9000030802608017b30389cc824c080098501f2d4844a10697800a0236fe800240ef8b0005a086623500015c808c08da0c0022080004708000833ed421008c0800abd05aba88010081581d0001c88056080cd250014b4812408007eb003dd4801a04c3000040081ba0900108080140800fb3081788802e,
  0x8033c10183b4805c46ff04002408121730042a4807624b4f0002c08307d50003b8808e0800a1f007ac480080800167088b148024080cb5300244c8052080151700b4008018080327b030f3080360800f6b1316ac8056080020b01a288802e0800f471101fc8188080060d004f9480c40802d8900596480740800acf2baa1c85eebc3b00004607f5cc001e08019c70022c880602acdc8002408c59ed000090806e08051cb01a1dc8060043c9c001c05c424006e12b080002e8fdaec007208015110165c0801808004ff86337080440835d61000118800408000e90139808042293d6c002c06a3ac000a080112d018270800608007db5b03ec802a080016f00ff90803808d030f00004080cc0806341000278808e36486c024c08004fd00aee480060acbd8008c080049308006a100373100780800bfb02ea60800409a37eb00001880060815cf10009fc800e092ad000f6176294008e080144d056838800e0801f750023cc81f0,
  0x81798063645332400620236c8003a08001eb01b3b48020070b64000c080892300091c807c08002e70a63d4809c7bec6400060800515d81e908032023c4400220af5a80006080052903f2dc80080802e37007bbc80060803a270008e080d20964e4002455ce04004832fc2400060270e8000c080006b0faf00800a280cbc009e0efc30001808025ab038780801008013d9001260801a18db94001c0808995001044803e0802e3f00aa48808a03453400420804a7d01222080b8078810001401f508003492f6a001f4080006b08004c102aef9039601bd4c049c3b064c002a0800185236c40802408001fd008ef880140284b00018080041b0108a0802808003df07ee10808a080010d016fec8024027384001e032748002c068f20000c032d5800300e03d800102f278800180802fa504b108800c19f6800012,
  0x81509b001a8880c20811fb30011d4810c10d844015c2b8384004a080006508000711388b101ae083a87300039c8044065824001608005d1108c008038bb28f000060800cbb27ac4c80ba02a0d0001c037ff8000208003ad11ffe4800a080006506414080120800aa900bd3c800e0800133112480800cac10f801141285400142080637d01c4ac80a2080006d077568805a08006c500261c808a0f225000c8080026b00976083d2039bfc01720800fd90035e880f8043a98002e095a47100002480bc0800dc90047fc805a108260000c08001851f7a88803a09c4d4001ea19058001a61c6c4009c087581500019480401f3734000e080de770021d080660800125080022d00c0f5005808012d1005f3480260800b2d01a338801ca611f00066032424002a520a70017008009f53f3d10800435a6a8005403c8a0001a10bd7c00d220d1780166449964002a,
  0x2458400120801ac904b09880240c1b500054256028003a1f836c003602ede8001e06f30c01f80805fa100096c806e081bd45000080819c080038b00697880020811be1000f1c804e580868000a1032540036969a0801280836a800de12911c045c653ddc00d22599c000460801d4100a2cc8024133aac00242fa33c001e03ce88008a08069b30003b4801a033620001008006d331650080800803f67009a00800a0801843021024803c08003d70141e48084d8633c00ae1c8a50013a078ac401da0800199049268800c0800377054230800a027fb4007e0800061142bc0812001cf80001819d5b0002a080187100900c8014106da400068ace38009a0980d3100000c821208073bd000790803c0805d79001df8801c080002508cc4080200802627042080805e01a454015608005b30336a881ac0800971005cc08064,
  0x295d10010403b3f800220b5884000802b7cc00122fcab0002808000357a4cc0802a16511400aa01db58001c080015b2f6ca0801e080280d000924804408009ef06ae4c80900b75f9500000480341c4d540096080009508004cf042fd9003c0800d0061208006470f1cec802a09ce28004a4cbca40046080374900067880140811aaf000130805805c880005008000ef080014b0138a1001229d68c000a08004cd03b268800808032c90017c88054055f9000069ca3dc00100800a97001fbc80ba01f3b000540644580042256aac00320800ceb002e40800c0805047005858803a093e6eb00003c80322f28d000d034fdd0000e1dd17c002a046340038208000ad08001610e724d008a8c8728005c01b550004e0814e730002bc85e064aae40006083a2e9000168805408004a31b25e08006080903b000a8c8008080a3f10007ac80220235800002,
  0x80a82b000160800608027b902e2ac8016138768000c0839b2d000450801401b66800f42874c00074225f6800060c85b40022032c2800181a23c8001e080e2190039b4811408115c03020800119080019100df1100f4021f7800180f2ef8008c080298f002140834e1bca6400cc08031b1028b1c804c08011a70026f4803e08121570000c8802805b068002613c42c0066080100306cbb0801c07768800720879099000174803c08007cf002244801a080341b002db8802801ab680032875cb400280800b1b0b9d5480060811e15002b388006080009d0800407040d1d00780dbeac008603aff0002808034d300e820815e0800ce5001a1484ea039ff000208ea0f000101f1c10000c1aa918005caa13e0002408015b50a21e8805209bc3400060800bcb116ce880ae0802ab9005c7c8206080187100104080360806dc300032c8006c1ef0800dc,
  0x671cc01e408400cf000504803e0800287107d40806c0805f5d02a1a880ac6830d0000e0eb9ac0262220d100122aacadc013008062950002ac801803507c003c5eb09c00f20800ac1017a80815c72f39800300800b0301cc28801608002cf195dbc800c052c8c002c2849e4002a080110b001108809a083983900009c802c576b0c000a028bd800020800a8b001c0c8034080060701d63480b40268bc00e6073748013c04f5c0001e082f1cb00024c80200800af10018c4801854701c006468aec4003608000a704b4e080727c4874000850083401c6080023b1079a080542a7bd802be57b6c4019e047a00004a0804bdf000314802418a6f40022317520005c033dd8004802340800a62632ec012e080071f0408d0823a08009251a1fbc802808001eb019a64802c02c93c000a0808f65007ec08050,
  0x800a496e23c8811c0802659006d00806c01c65801fe81cbec0052024ee801941288a0015a3132e4000e08002511a40d0800c0858f550002a88094028590005406bc5800020802d430b33cc8004073b24003801be44024008006a30191a4801209815800100800d4f00ba48808a080013302e26c8024083660b00006c802c08002770e24bc802e03cfa8002c080154306b00080a00800977011f40803808001510800167133a91000a3838d40186082174500027081920eab64010808000fb01cb54827008002c50e1aec80f6ad6370005608002e318946c805e4241580036b31c9c0048c08154000218f118005a080163300214480e83c7b3c012208001c905d80080240cd2f8000a080491f001f2c8050080623b00d4e4803005ff44003c0be0ed3000004804606a1a00020019be0003c0805261024d8880181b76580030080a4f3008528802a,
  0x800a6f0041d4815c210f2c006a451b00008c0839cc100005880040800e57001da080440aaf78001229452c00281f92cc00a407891c03d6080009508002dd01dc7100e010a3f000222d627c00300800d7905411480808bfb4c006409e081d00000c80381bd954000a080085912234080382b561001ba0e30c4006c080c3650012fc807808018a7033edc80200802f810006ac808a0820335000dc0801c01fea8016a078c94000a0815c8b0001e080260a4ec4001866f58c003a08007ed00b13080b4081600f000168809e080738d0003f481e60aacc0027c08050ed0008988016175bb400300802bbd00945c800e0831fcd0002608030144ac000127a5a44009acbf148000e0801da500262c8106a56cc000ea08d60c013e080001108002a1173251001a6d3f84004603f150006052a7f0002c080d45f00065880221effe4004e,
  0xaf4a400880800fa129a1bc80020262d0004c08e3213000048802008000a3018f38806420b89000c002ba1001700801499147490826a21b80400c408009770c242480ea0eb980003c0800089034f6880364f7f64001a080132700b7888018050818000a080011b0689f4803217b6c0004206c8240004080017b017cf4805a082e4d50004808020081f8c700184080a808018c10e6c90810c17bc68002c080009d09fe8080ee08002e702a2f4815236790000940800fa7002a18814c1633c0001c08013f9011028858e03465c003c0a1d9c003e0801b650a4c08801e0800cc71160a480523a3ae80032090bee300002c8096027e180058080125f07858880840265b000080852f57000040801c0bac4800320801bd7019384800416a0340026080b91d000590800c04e418003c264d400004080116933cb2880060cac8c00240801f0112dcd4802c,
  0x7b3a24002802061c001a08129dd0033b8805409a610004c08005d507fe1880080493880070081b3b30008e8800ece1764014e0270f000b00801915017810831c080406d02df7882d817afb801120849fcd00009c80e60faa680016082e02b0001bc80424e4788001803dd5800120800fbb31f02c803e08020fb01df68802e080006133309c8020080110b0060bc8024275bf4002a080069d68b5a0805e08009fd057b4c801804df0400867b960800660a4354009c09220c02f808011ab011db4817c08001bb7485c480705addac00f6029b50003e08008ef004f9c8324867fac003a080c685000138800c0802a6d02b56080145b9bc80006022894001808002cf02e82c8022080832d003018801e26f2a40014080175d0c8ca480060c98180010080037702cbc88008080023900c27880601e02c8002e0b1a4400ea033fd80032,
  0x1dff1c00020874a7f000140800c083f9800b4080008308000d3044bc1010005d3c000180905d2d00003080120808b57001c5c813419e50c00460af30800b408122e700015080f0024c3000863023ec02440800c5b0b8b24802415df5c0048080139d003534804a0273b000604006f00168057760016208cbcfb00001c8006086519d0000508004785748003c08022bd01125080060801a89133b0c80180524ac003c034e0c0024af31c4003c080178d00182480360800329005c70802608002510f15bc804e42d17800ca94d6ac003e080c6eb007928813608007e194617c801a08236e10000c880a208002230800269034c95021c34eefc04a202899800ba080653f018c9c80060cbfe8003204ac5400160a5be8002a08c1d65000054800608089b3001e788008080d04b0003b88048091ff4b000028805803b028006e0aa414000c08004cf1198c48054,
  0x87d21f00004880301ae998008008007f7001e2880d608044530161dc80063c1e0000120801c4500393c800e0802543001c40803c0805f57004438801c19f23000260298cc0052080015113c86080d4741a1801f2090d1c00d00801e07002a8480de080474d009498804e08017410015848236028310001c06733800382842a800104eb988000e0758e4008e0801a6b0368d0802c08017cb13ac98801e080020b025ffc809a31f00800540800337029c40802a08002ef0287f4801a080a9eb0002f8805e080078b0942848062ce69d8001634f8cc0024134f34002c0802851017864810c0801d8700234c8272431fb000422b240c01024a1308006c0b99b0027008012d1080ef08126080100f07552c804c065a0c001208117710000d8800208080f50010dc802239e160003c083bb990000a8800608027b90032ac805008003f109ffbc805404b70c0028,
  0x8029030036e8805404d690002a08008a501723c800408017f517ce2c80c20f99d00004cd6038000805052800580800c610d9b78800c037f50001e02aabc002ab06520010208187c3000c6c8002080006d0d992880462e788c00020800e2f2f5a788036080e76b006d34802209ac98004408030010005f080d608016f905754c8044022c1c00ca0aa92800ea04562401920800a3d0503708186080184907f74c806208001cd03cd00805e2dcc5403180801ce100ae84804e077898009c08000833b3f40800e0800edb05d04480580ac404002c0800f9500c1048036089f500022080148d00e67c801408014d529747c804208644000540803607000f5881de080036d0a97f4802008000bf08001e714068d0006b019100018080cca70001a0805a08003df00d01c8010032acc00560edca0007eb0efb400d00723540014080803f0003dc827c0802e3907b5a48046,
  0x8019fd0015d88072115c2c002a0844abf0000f080b60804043000f2c805a5edff000ba254d2c02709ddc2400580bf3c4002a4323d8001a07733c001004aff4003c0802cad002cac809608001b102d7208230080158301b20082a408005174549f880e64853140156081a95d000ec0800a080649300075c80841badf40018019b240056080111500549880544b23e00034080010f0795188068036ef8007c64647000501aad9000a60807507003744801408000b308001751e3d0d004002b2840006080315d068df0810e063d5c000e4d798800961df9bc003408077b90007bc812e8591c8003c64793000120863cbb00008c80ac0806e77000a5c80d808001cd0a30a48068074804062a080057700eba0803c08290990000c880161542cc003c0800313013df4800c066dd4008c0801e8f0ba0c480040b80a4000c08000a70256d4800e,
  0x24f0000560801ab9007ef4802211b710002450d40800180816da1000b2880440800c6100f350802408cb7800340800e6b043620804408f11a7000038802e089d79300009c8056083eb85000190805208004a90111cc803008069f700369c803c0805bfd000ec4808a08005152bf1408054080047f1936988084080004f08002871521f10006033a2c004e08000e5080058f01ad190318080857b000e8881987dbf08008c08005170e4910801832e34000e20801cb500087c801425c94c0036093668020408065f3004de080ac08064c1003408801e08000ef0310ec80440801e1701a14c802a085eb490000508120080cf190089f080160211740036051af8002608040df001ebc80340a87ec004e08040a90088988002081cd9b00014c80420801ea1099340801c08041e7031ed8806e080028d05df948022107c8800bc084de97000050801e080034701697c805e23b84800142d6730000408e3eaf000018805008001eb080028105baf90010,
  0x2e568002a0812a2d000304804213a770002a080222b04de7c800a1000053c80988802008000fb73f9a8804208051b900a66480f408002f502040c804219d8f800f20805347001e8c81ea053ca0001e08003fb4994f480120ae7800020080035f01acc080584a5cb000240641280038080038f080044300e589002a33a574001e0801367001378800608095e30004ac807e642140003008087a1000520800c081f9d300062880dc080328d002910803608017e102aa74803608001071225688008080195b069938805808016e500cd6880c008007610fef8880e6080177b01771480540802e250021a480e408015490bb51480b41186fc071e01a778000e32d08c0034031e0c004a06620000240488780004d722300008133be000480b057000105034300048040f20001e080119b008b2c8024083039100024c8090d7b56c002a025b7800307938780084,
  0x621c18011a30f2ac000802f7ec001c081d7fd0001d4801a0fff6800b40ff580001801bd300022087634b0000cc800608000430534008074080a82900afa88006198aac00820813729000438801208055390300cc80602779d4004408045e300988480069cc6d0000a01d10c006808004630050fc8106080462500516080ce0b0af401300e4e7c021208065a500dd8081200813b890010c08010023ee004d4213e880018080009d080017b01ab390014566ba0000408000bfc2ce98803c08005270224a0808016b3e0003a0800a67002424800e0801e130085108016080a8e500c4bc8008021e240024058b5c00480800107065734801c08000c191fca48018b7a77c0044082cc9b00058c8154080268107abd48002080008302aaa0811808014330214508026086962b00006480280800ab50a439480720801247006b1080d8080043f2ad50080321d5f9c00721aba4800d8,
  0x80819d0170fc80040800d69001674800608003e5c0bac08018080038b735990804a030d1c001e664c40003408001990f511880180808c8f0037f88012081da3b0000fc8026483898013608000a789907c8116090e60046208001f701753480221e2028002c09e2c00040088d40001208003130c3c6c8030399f9c00ae083282700006080f2083fbc500046c80e447b8c400a2089b100088080003d129c60808a02865c0060089e8010000248006080013900e880800208093550001e48034199f8c0026080092f068a58802e04d754002c083bb3100052c80168ff89800068ee14400901234bc00860288d000ac02afa800c2b5666c033c0829e150003ec8364080201100567c8030081522d0006b4801808006d3094f74806c0811a4f0007bc800e98c3f0006a08574cf00003c8014080b49d0001f480160857efb0000488024080003529e92080022167540082,
  0x802159009ff0801a0800f4700138480100800d1301242c806802c014014a080e611002b5880720800101015b0c801008021af000894804a08007d3004f00802a08012af002bb4806008012bf007b34803004c06400c0081fe61000d84823e01d7f003381400200016080033700af14801e48c3a8001e0814cdd0003fc80360800ab5008f10807e08000476a0eb480e059865400e408032b30065b48106080263b001f808060022ec0002c2047b800541bf040004c080163901e8b880440801d4b0132a0801c08001bb02eab88002b192cc004208069c500026080b83abc3000445f2cd8001c30db9000240801a4d0106c88014080afcf000ac080104921e0037a080995300116c8058080fbc30000e4801a08022670010d8802e080f35b00012c80320800d8b00908882340800199773e60840e08008ef02c42c802804638c00241b8394001e08264a1000210801430a79801189bbae80002,
  0x80025901740080ce080042503c67c80360ac3b8001c0818f370000c0802401c8d8006e080019126b0fc8142082342b00007880a2080008301f8cc8024080013908001f301f1dd03208af4cc00603cf47c00580801537011d9c80328eb23800a00f11b8008aa7bc140050080035f00c364811a019c7000c60800577021cdc81243521dc0030c8b554008a0800427003fd8800c0802911000690803e0800097080022d01fd3d000c02dcdc001e0800fe90047608024120d18002218e2ec001a0807a27009e2081800801dc5095f20806a0806fe900038480c6d9ef0001b00800251080044901f4a102a64c7c94025e0861b1d0000a8804a05fb1c0006086996b0000b880420800bc300152c802a6a922000244a5c48009684f6c4002e08021b506b370801808006cd002e2080fe03b28400780ea87400340d008c00620802755024e488064033fc0006e029314000a,
  0x81745f0006ac8046080065300999080149ad7b800400812121002fe8809603b874007408052a500055c81440802ea500232c8004057d74007a08008590869b08046080329900750c83b63632a8000630df0400300524d400060800e1d1aea60802208008e10026dc802c04dda400280810f3300014480f608002d715ac08803e224b4c0096080024b0393a0809a06ba3c01aa08a018d00007880120808ba30001bc816aba202001a20f2de40006080b71d000210802408001190c3528800e080a55b000304805454706c0084055dd400640802c810403bc83aa08a7eab000020801808175db000650801e043dec00e209b9700282083fa6d0000b480260800925253ee0800a048e64000e2394b0006c08005810155188004080028d089430802c049d38005203a32c0008080422300424c80060800a4910c7a8801222286c004c08007cd0028d480ce081286b0004a08190,
  0x8008510692bc8048142b1c002814ce740042cc381001b2080d6850002ec816804e904000a0809995005b988012080115f034fbc80120801cc91cd280805408023ef028d5881680806d9300fd6880ec8465b00010080009702b590805a0801a11039a14800e0801115003040800c0827a8006408002e701842080081a13b0000408057d3000408802424690000140800ceb00488880f40f10500038080a80006a0971dc0080080835d0003ec80122ac26800540909a0006a080122b0832d4815e08006410f3a70826208005db0218f48044082757d0000f48034080dd15000654808a0801a7d00ba48805046bf3801ce080004708f44480fc27aacc0166080038f057918800e080008308002c513d2ad003a27fa98000206d71400402f5644000e0803a150037d8819c08020690920a080180800115398790802a4e37d4000c0802be700284480320800137137d20802e080172309015c8074,
  0x802173007bd480843d57dc007004728c001a08002ab0060b8801208015370089a4805a01c7200010080019921e640803c08045d9000cd880c208022390029bc82ca1e3d10061e0bd5cc0022d422300006055ca4006005640c001e0810a1100067880320fdccc001c0d56fc0044080025f090b8c80226639c0001208140990000fc807e01d0a0003e5e0ed4001c0800bfb00e5a4804a081b005000c988034080006d08001011e7a71001897cec0003c0801945000be880180678d8000c98dd80000601971c0020080d60300342480660800133025808802e221514001e30b790003c0803401002e6882a8076b88001c080150b10893080380801433000b2082ec0808fd50031c88020164bd800220804e1903900c80420806ddb01f08081fa0801a6b0079cc813608003a900852080da08050d500fa2480720800935059e7880420fce1400220d9ec00026,
  0xe2fac0222080109302b4a8805808032770180a8824608000a308000b3161305004e080c8030002108032123afc002a0702880162baac6c009608000f10108c8832408baeb7000020804202657c000402a75c00140806d7b01fb1480044b504c0012035ac0007203240c0018080167500330c802408046c9001344800818a45400b2080021d02e590803e0de16400420807d3f0073d0801e10691c00102b76ac01260815d130001988018080768b0002288200d1555802025acb94030608025f90006a8807a249b1400540800a7b05b174802408023090618ac8036080013908001671d853900b40800c6d002930802e08008f9031dac806c0806cc7000bc480483db8040012080450500b268804849b6480030040de8005c3a1140000a0801aad001a94800e084f51d000070800c2048380022080049302102480240803bad015b94806802d6340010081fca300021c8014,
  0x815e3b001eb4801408003cb02f0bc80960800859001ce8807c08006f1006990807209498c01380bff7c00d208000fb08004a9016f09001418ae700186080078b0285dc80ee0883680002884e4c00343e52e4002015cbbc001e08005db1fef8080220818587000bdc80024daa58003c38eb40003a080ba7900057c8056351160006a0800059715d0481a6081003f003080814a09da54030c0806ee300586c810e080683b0019b8805801add8000e08000bf02328480b808040430061a480487f0b84001808002830a64c4804202cda800840b1c900008384aa00040080142f001e60807e0818eab000384804808005db283e54800c095018d00000c806e080003d0d8460800a08013f30054e480141a1284007c01cd4c001a0802f570041688010be5ca8000c01ae8000064cef540096080030581e7d8804808079ab00043880304b28f800500dddf80006,
  0x15293400f6084ed55000288806004f6c800a40802abb036670815c24ed08002e080035b079974808c35ee4c00b8b9426400600800de7018c0c82900ebad4006001a8c4004e22725801680804f4901d848805408002934a07a0801c080125f017fe880840800d4f001da0809208021850026e480400800653003ce48030100002994983c80980800209042dfc801e771770003a08001e712b4fc80f00801c2d01b6fc802a080222102ad38803c080022d016410807a0206e4008208055a900fcd883421c81d40126083e8a30000a8801208031ed002bd4806c080109d003abc8074080179500e2ac80187bcf74001e16ceb80064080035508006490051f1001a252e740042080e0530011f88082b37c840002053f50007608002e71e5ab4801e080006d02983880440376c0006418163803ce081289b000554803005fe24000c080d55f0047e4803a080028d024450801e080035f1fb42c803c,
  0x1af9d00108080076d02736080c01a29e0002608060d9021ff4803c08077e100994c8034081dcc50000cc800805248c001e079268004622cb2404b0080254300a55481d6db59f000060804ccd00045480660800cb919bf6880540810e07003ef080460801d2102fa9c800e313a98004208001bb00c334803a0d143000260805e9f02acec8082029d60003c8cfd48002c0a382c7000010805e08001a502d5348002048670000a0800101392574813a42b548000a08025b100081c80261c9628005808001bb5b849880720800bc30014f4800e08000e312785880fc0a474000463c7d64000812338c00fa082462300009084ac03b84802880e6c98005208004550a05fc800670a508003c131fa000260811ccf002d04800a0806ebd008640800c038838000c080bfad0005d0801218b514004408918c002a0803103002170802a36881c004c,
  0xba7a400d208008410f6420807214c7b40032ce17480162102484008239e49001ac37ade8009a56c1e400081a8444001c0808d0d00021c801208007b59e4f488006080121f027cb480260800737011a40801c0800241025008800c0800b3f863f70802408000b30174d88104080045d0096e0806a080716900b544805420c7b4002a080004f04f47080080800551c130c0800a0800bdd2ea88c80421085e80014080267b033580807e0891e3700006482f835bf74011c0800c73018d4c831c257b8c000c080249b0016d4801a6321680028418fc8004856cfe8008c293ce001860800dab003d04808424571400280800dff015f9c801e08005a7005c40806c01cea800020c97719000004801208534000361bb2540088080004306a554810208005fb08ba4080680800b5157a7f0801008001fd9af8f08038024260001eae3d040064080a05b000f548036,
  0xbd144004e0258f000624487b4002408004cd3f5a4c801232bfa0003a8d7d7c00620eb0b800600801f1b000d2880540f6980000601b7e4003608f842f00003880040800b9906300080065e137c003e079dd80052080052f41991c81b0080399b0004bc83b00658ac002a0801d7b18fec0801e08000e919de6c801c080013700ee44803e52d9b0001c080030116f51880f06e6fe802b2080114514031c80021492900028080700003e08030fd0522ac802e0800b6f0da148807e08cdd47000054801e08000e3af4cd08018080041b3318c08002081429f00071c80360800da30076108004076038000e49c60c000c08008dd00365c80723b531000100800e59027e1083020802b55001f0c801e08005cb10e9d08096051dcc005801aebc001a3a84c001c8023d500072080009d13328c801803638c00340804be900413480240491c40054,
  0x80024127b0e88078d2f888004218ce3400060801915025de88060042c48001e0802b8d00639c806c0805b4b00104480545a6c24003c0807f4b00af2c804e0804c6102b458802c0852f81000110805e0800551b67fe4800e08000fb08001371cb579011e08076b70035048188d35be402ee3949f000f4389148000e2a6ae40028059184015e08006df009dc080780a29c250000108006034f6400c601d918006a041f34000208002ab00a1e0800a02d0b40054080a9c1000aa4801e08041ab01b01880e6080e0d500232c800a1fe1c80038078848002825537800a20f9684001a08025f906479080180800de50010a081d80820db5000090805408001af054438805c083e7b30000508016bb44e400240f76740032161d0801d2a159bc030c08012fd07008c80e40209c4005c0802ecd00160c800601a09000c608004fd1e74e4804c080082700618c8030,
  0x80032b00bdb08232081410d0017648014080332f001c248010ac3c2c00744a08f4013c088ee2300003c80140215d4007c080095f00318c80380800e1d034e04819202a0100094022308004804f278000c56f640008a19d04c000c080cf190014ac806208000df08004ff02863100dc08029a10279d880300804cf300895881e8084825d0002d88018080020bbba94881000800049080074f05d6490128080283d0b3ff88090080177701bb1880dc080067f00c8108108080009d032880804408010e70024b8801c080008955f5c0802c02e868003c048770004808109750002e0805e08029bf005f94805c9d01fc0112080475d00bb9881d0080160f002a98801608006c54eec4c8014100001f08000832b136d0036032188004c0802c35007530803c0800025070ff880180803659017c88806c08000591bbeb080f204b57403c608004cd8643e0819808020b1001430800607aaac0018081578700262c801e0b82e800160367a4002a,
  0x801e89008a3880b808031b100073885cc080cc1d0008508160085ac7700027080260801c550dffb48006080366d002618801001e01800681752e800227250f4006c080055700468c8098023774001608005cf007ef0800e08032e9000c64806094216c004e080236b0058d880060800611003064801818592c00060ee45000780312a00034032f28001e01cf5c000e08024dd001060804612fb7c003815f00400121004c0000c08008bf0edd288018c1edd8011267127400e00aab840178398f7c009806d22c01420800ce3074910801a08025d9003a04821c08003d1008b3480520800419015ae080ae02246400240483b4008608075f50146f080040d7fb800cc4e4bf0001e4f8edc0008080026908003010099d5006604407800121354ac009008006dfcce02c80360801159001178800a08006850078fc807e1219f80074,
  0x800a31001d58802a08231bf00074480180804bad02a7a480560816a770003988304071e500264c64e48000808000bf08000d3064fa9003c0220400012086c2c000a080014b0af5788084080545f00b100808a0800aed004164804e757b90001e0801e01001a94800e08006830027988010084e0ef000108800edbda24001e0800fa1007e80800a08005930ad5a480840800137120bf480320a3300007e08000e5065c0c80540800cc700fcc48064080803f00138c80120569700012019cbc00140801181314bc48192052700031e080074505864c82160859ad9000038804608da5c002c0288bc003c08016071390e4802e01a46000260804b3b007084802aabd640000608014d5002774804608000f105c50880f0100011b0186788048080091d0054488060080016740978880060800a5705d75c801a080e045005ca8802a08000f1045a0c80a63af998014a080827b0087e4801890cfb400300800e6b0194c4800e,
  0x8004c103ee6081c00ebf20007e080325d002f7c807a08f4bc1000050803c08030b90004d880b8058ba80024423240004a26bbf4004e080008b0536f0800613932402260800a630111a8809c057600000805cef0001ec46d84002808057d1001c44805023bb7c031c58b1a400480877b0900003c80623b342800600ad88330000088024080038b00f9b0805a08008c300dbec801608034af01d67080447367980016060e7c04881d4044001c0800a1f4afa24806c11de7c003808bfe5d00007480f6082771b0000a0803c1683e8000a080181d09d2248044080015d0ad6fc801008006f11c8f84801a028ca8006c080011506f9e08010080116f093240808a0800cf1076cd48056080062b080074b002601000c080097129ad8880d208215c900094c81983c43c4002e04da780018a226b800cc0241b0002008075e50007708018080722f00c88080ac07c7b80030,
  0x86fc4004a0801fd30016488148072888000208862d500001c8006088298002818b5c800140801e8f002b7080403800003cddf1080080e0da0002e080051bd25cc4810e08021590c72d880e6081381f0007ac813209fdc4d000008806a080001f080004327b15503020800d8d001ae080460802b4f002e2c801e0801655007a5880120807beb000b1c800e0a30a1f000008808e080398303083480560800133080048b014a5100fa4e19d40066403dd0007a08002c502c3cc8216080220f001f108004081e17b00085880ec080655f0242308004031698003c0800c4118d0b08038080141b02906080644f1268003c080010f0da2208002033f2c003403e5d40138082fa1100051c80b008010f10069dc801c36b22c00060805e9f0059a0802608645f70000c4801017372400421ec39000b008045d900055081c0a4a7b000200800095027b5080a0025e90008093ef3000340d0278007a080103f007c84802a,
  0x1f4b64004208a957d00002080640804dc9000828805c080146b0082a084fe0808f1d00019c80720803b71001d8080520817383002cdc8014083e3dd00010c801c079c4400240805aa30029dc800208547f1000050804008000fb00f9f08030176bb0002408016cf0032e8805abcd6cc003c080262900f9fc8048080035b007cec8030080229d036d5c80188bb75c010e0d33e000502761000028080074b01d25080066d36bc00201126dc0034046d9400f840b6f400840801e3d0032bc82141b3444001abbf288001e02e34c00163368400008117dd0001c080042d4a20c880f20800e8f00689c800c05311c0448086a97f00006c80200800511005b04803c080108508e7ec801c080004307548c8002080e5070010b8801c01ac40000c0444a8003c0821cd30000f080bc97866801c60810e1d0053f4803c0816c490003248020080a291008384804208802e5000050800a,
  0x80025755598c805223f3e80018090eb80006080329f000564800208014451c22d8800c08001d310e3b0801004ba50002607aaf40006080856f000238803608001af1dfb1c80060435a00040b94360001402cf4800420802b970016cc802e0800083080015d06a429003c0801a2f000d20805008002ef01db00809a068ff4000ea5cb9000161ee934002c080282100747481720800a4903d36880e00800c7301f89881aa0a138c03de0801f7508787882680808293000348802a080013701731c8048027b34008a0486f0003c08009ef04b01880265297d4000a08009c700598880500803445010748801623c8440020080281f09bc74802284d12800140800d81008120800c08d92800480808eff00d79880100a0908002c03b840006a08080db004bcc801808001eb035bd4801e08000e308000ef1c68010006bbd1b4001808006410030e48030080078d0151bc801402182c01ec,
  0x9cc51d0000088004080002b4b9a80802479b9a801145e49d0002028d3b000100800469bb38f08038081895b001840801c3ebff8004416dc80000a476b5c005a8e98d8000e253edc0024080588d014cbc80ca0800107a8bdc081c811127001d6080137b133d0c802a08c23002260801ec5002b5c80e01b098c003ad472700060062eb00048080109300ea60805c08001e7009fe8811e080490d002a8480a20800301183cd88062080025100d1e48036019e68004e080045d115c4c8030281ca4000c0376cc009045c934003a0834de700045080381635e00010081c051001bc08008083f2b7000110803007fc10001ccb5158001e14b01400320800815d99cd8800c0800b9b1505e080704e708004b63976d4030c020f34003e9deb800004069018005a634a94008c08540d10000a4801003a8cc0080,
  0xc6cdb000380658a0004c100004f0e5a888020080413f0004e88016080035b00a0bc80080800a57002e94805a4eb8e80058080178d008d18800c0801afb001710803e4e4eac00300bd2fc10000048042080275f00bc30802e081e44f0003b480ba080ca000a808003f50042f0814021085002d60801a93001f9482ee08155c30000b88112080089f00612c808c0800c5f0d943c80400888cc0026080004904e5c080d2080cbff00637480340800853003fb480148b654c001e03bed000a6315abc001e53dd980024287100007402c768004608004c10800745003355001e08201b3000c3080206c60d0000a080002f084f84804e08000b30800137180ba1009605bf2c008c234bb4005805e7ac001a08039010082d880e42c983003d605dc5400aa217850007e226834000a0800a310c9720834a08008332479c48016d0212000567fd474001c65919c001a,
  0x800cc7017ca080500800b23053480801c0806e7700040880060361a400180815cb9001d64808c06d474006a0800c890638a0806c080439304bd38801a20870c000c080021d61f454801e081a9810008c080ee08000e9033354801408008e901c8c48022049578001264a6f4003c08052db00459c80180803001011c648042081329700016880cc08004930b043080320969a40496042000002a0800647024d74800c2fcf340006c71ef8005608028bd00622c80241300c4001e079798001c08006ad0070e0801408481800360801d9f002084806a0845d790003d880c808001f3080026b0205d903a608008c30070d480080800481022c048004080403f00abe4803203cce0001c080269f01aef88062083dc79000064802a0801cf90062b08052c96da4002408072ef00146481040800ac1038b1c817a080c613003cb8818a0deb64010408016db00548c80ca1806180014080119b07a8d0802e07a01c0012,
  0x24053400420800bc30ae9d880620801df50d0514803c36ba44002844739c019204213801763404e401aa062ac8019608004273116f4802a56d5e8008a080101f3ce394800c029ed4006006d2b4002a080023930bf8880120801acf0399b4803c99dbfc01500801da701cbcc811640b61000480800fa30f2f20802402712800305ac1d800540801a3500355080100800053432d50800e153ea4002e8cdd3800900804bf102476880067959cc0054080293f00f264800c080df370009fc801ec620700074047e28001808010af0026d8808808012b50690788036080064d232824801208732a7000048806c249b40002a087ba8b00005480e40800097077c04808c081c3610000dc8246080047f36788080580800101028f5080360243cc001208003b327c9c080060b9fac011a080003b040b0080440802ce30039388010054af8008c01c0400010,
  0x83eb8004608015d700c1ec80361bd89000b408007edaf76b884e2080e56d00365c80060801c2700ba888012362c14007608037df00a66880027c426c0010394c4400c00801aa700443480260a507c5000008806a1ef96c00621bc8c00042087dabf00004c802e080002b07c020809601a214016e081b0e3001428800e0cb194000608012bf02981080160805dfd009cb480980818d8b0000bc803617c3a8000a0be9a4000e17160800a80800dc75238e8801e08029750344548084080029300718c807008005db005c64802c0fb33c000a1000011475398800e0875f8b00002c801e08004e1003280801c0801d71011508812c04b870048608096a100f63c805a080490300129080020800b2d00b84c805a0800bb9001a1880169e2b9c000220e7780036080184301196c80a008051f50356648050846ae40270080178d01db9480420800049093308802e080033b0a8144800e5edaa0000a,
  0x80429d00f1a48608024e6c00a602067000300800cf1271bf0802408007d32722f880ec082f695000550801c09ce880020080a6f10011f880fc08000c5027800808a055e4c0058080141b00e43c80420ff67800180a8078000e083ad750003bc8024080010f08001252ad965006408451ab000174800e565fc0004229414c001e080aef5000b8080223fd53c00120801cf3046578800c0801aad009900800c0c2e68015203b23c008a08002ab00a55086c00803a1f06a25080c0080011bc57dd0801c0800bdd001968803c110b8000240dd9e80018077c28002a0a7454006c0b25e400b608001cd97dab0802804aa600002390c3400340931c6300000c804408cea5500007c802a0800eed0086c880100556680098085105f0000e8800a0a1904d00000c804281111000660281f4008602dec8005808aa213000018820608009ef03299c80180464b400d2,
  0x6e68800012080c5ef002c4c802009993400d00800d8100f0b48018883c7400063d0a4000503d676000720800a31012bfc8028080092b01635c801a080092f03aef8801c08002f918d2008020086ffdf0001408096042cac00b40809283000244801c094143d00000c80c0064014000e0523a8003c080074f015920801208000f103ef74804c068d2403bc08005cf0800611002df5063c08064f700026c80040804e3700135c800e0254500022088981300011480300807dcb004ca480024b0608000c08012b510d7b080120dae24002a2aa718001208001c13c6a84802a02da60001c315bb8007408009050046c0801608086b300111c804e6b0958002c08023bf0009a0805208051470139bc80ba3b66b800541000035514260806c4e39480044080000b25d00080400800ddb004080801808000b365e890801a217b44004c0801d3901557c803e286948004c080075709cd508192,
  0x8000c7045e0480380801ce1012b9c800aa9f2180048633678000c07b4b0000e0a385c00520801ec7001b30800c08005ab017e388066080052901097480ae1165b001400800359008d10805e075fb400f20ebf1004140802e3f06c29881c6618984000236d9a800460809581002a0c804e034410001208006bb0241bc807a021748014803b088008602adac001e180001376bc208094086d1bd000138802a05badc0008539d2c001c080009508001f302f6ad001808017950cedcc802c08a603f00002c802e081ce4700040880080805bd50023388028080611b0012d8802a0802d4900276c8036554b98002c0801b830bdf80801e8f286401067fc1b80038080166f011a58807875be5801ce0819d590000ac840c121f1400420800971744a208044d24b88001c086a6000aa080015d07cdbc806403b48400180800f6b2700fc80560800dab0101088034,
  0x8001750285c0805649dabc001808067030020fc84fc082fc6b0000fc801808025bd0976ec801e080002f08000a309d38100240800083047598804208002dd00561c802608017f507dc688016084c41d000414801a080006702f4688016041c3400123cc648001e01b15c0026085af00048a22ba001a2a888d4009608051a301be1080480a7b20005408004fd054a0880240800b2d002c10800c08022910088c8800c1552800042080026b0078b4806e061ee000e4080955d002a388108080118122956880a2080033500868c80120804ccd0021e08046776d24005686c90800160f71ac003e086b16d000100803a0805c4700819c80b408004699228548012063f00008c01d978000c080152b020f30805e0cf71400680b3aa400ea080358d0315d082c2093b94006869853c01ae05ea400062080033b14b9dc80402a0e1c00fe080046901118080540801583002cf8808e,
  0x121f08013208017090018fc804a08030370009e080400801edd0124e0801408164030009e8802a0a98c4007c0844b25000054803c083052700006c806809ed34003008e000f000014803c0800397008ffc804e080016f00a09080066e761c004e08900cb000038800c3b9990001e05aecc004608006fd12f10880420ca0bc004a1d9ad000540800d5500b0f88052080028d0e964c803608000a3080044f01657901ac346d000030080032b08003b90078a10090080003b080d80808a043d7403184b2ac401e608002776e8d9080400852b730000308080aa03300058080325d010a4080900dc0e0004216137c006c01bffc005aaed4100036a59bf4007a08004d552e8308118945180004e082d2ef00006c800c0800de702d204807803af440006080230b017d908018080050902ad208038080868700c7108084080673f001d7880fc0800e8f051bf0815c8dd19800d25e4404000a,
  0x800359034e408214028068006e081770d000134802a0365f8002819d028007808349eb000198801a080045d1c30cc8048172e340058aa85fc003ea4aed800640805aa10016b0802ad4964c001808000296bf4fc816e17c430003212149c003080821c001608a7015000060801412de0800581a27e8009205dc2c0060080017f08003df015d6d01180800dff09f06c8402080006128c8f08048bd1fe00012080025f025b0c823a0834bd700016880f008001c100b0b880023f2864000a080003b05f070801a080038f07b3ec802a0802b97001298802a01b9c4000608149990006f88006b3eab4007e0813685000820801e0c540401a2082a277000060800e1872f4000c0f8b8400180800565005404804258395800240803bad001090804e0bf9a8b0000048010096471900000c824c080578900587481a4039b4c006608345a10002888168a097280270,
  0x81ff0d000350802205cf7c00020802273029108805e7d62a4004e08014b70748508012081d023000b7c801208003ad5066e8801eac0e6c00240801981008acc8054080085f012114800c021da40012080003508001751a11e10002080125300247c804e080063d1e1100801027fae0010e0b0cdc0060080079f0057e4812e0808cc5010d78820e087c3c017c0fdb2c00de080029514e0d8804e6f77a40108080235900709c801608013f3025e0080300800233750f60802a082688d0002dc800653a0c000187d8530003c08005db0ebf0880c608009ad0060fc8030080015d0d866c800e0382f0000a08002bd03eed4806e0818eb700052080760552fc00b6088fd8036602286400100803dbb00120c80680756a40022080850d0001c880723e454c001a02b5d00010080179f005a9080060a6cd4007836f7a40048855bac003c0a8987900000c801408006cd00863c8012,
  0x80563f01a4b880820800283074574802a080d3fd000690806e08e818f000014803a080402b0126008036b51afc001a0808405002d20806608025d900f6a480125a2090000a0a266c001a0803b450011c880409182e8001495d280002208026c300b40c80562a3c7007262c85d40036126428000a2d048c000646e8e8001a187fac00b45491840006b6f35000180dfd60001c240a3801500804d81000dc8800c080beb1001d10801e47663400620806ef3000770800408000ad02e1b880140802405037340806aa966ec0036070c8000c6100002f7165ec8072080a469000390817008004692e89b0800a0800cc70097d4808c0bc218b000004807808151c30023fc810604f00801a0081a6d7001bf88156080051b035b548118080336b011de4807408054a901b9bc8064080071f00d74c812c08013070fd5e4818208001a5135f20805e618fe40002d127200018,
  0x83688700077c802808025f90e181c801a08004bd04fda8801c04e5a000389af75000780925c0002e08006ad03537c800e08e6615000038804c0800313008f70805001ddd000d60800d0103639c80500255ec000a526dd00030080063d0037b080261a71c401ec74576c03acb929140030041e74005ccde55c000c99c31c01d21a478000080c68b0010608006111ae014800e0527f8001208026650035ec80a8080023900652c803ab1b7600056080299b0b920c800a08029050643e08012080170f0165cc827e0800fe91b6e8080163ca0440008db36ac0028b1d10400120309f0000c34c4e800500802d3b031088830c080e08f0055008300150500002808053fb017910803819c5400010080002b080008b090ba10026080006d106c0c803c26806c000c5a80d40004082a05f0000e4800608059b30002d0802a0e7a5c001a,
  0x564e4000e097988b000020802a080247d00085c80b20804c8d001cc880069d884c00620f578800160800dd50027fc80262550e000484e9b3000722b42ac0174081a56100008c80540820c71000de48006071c5000763a3d1c010e0802cdb000b5884c408046450370c080480415f00004290da8003c080c739000930806e0310cc00a002a66c00f80260e4003c0802a8b01139c8034084458500005480ba0807e410002d0800c93a12800bab895cc0020019fdc00a0be3b9c001208020e3076aa08084080077315f1f8800e0f8374003c29344400122face0003c080082302b2b8803a058df4000e37f73800a0044f880236054b1402e286a008001608001eb05b5cc80260abaf0007008010bb05c67080f00803aeb04989081100f2650001606843c006801ebfc006484bf640038,
  0x8001cf080035901c769000606bbcc002e080008308000f108796100363786b400120804783002f10800208034810009dc8040080023908002f50082ed0018098c76300000c807e0834b37000060800610caf4009e0802719001cb8808a5c236c0190080f3400540804ed70019748030081db6f0001bc809c0800337031b5480cece6108031c08008bd003b10838cc9f5a80004ae3cf0000808007553a20a080120604c40006082ee5b0000d0803620decc002a3f6bf00078080026b12d180804008059b1000900805a080a6c10036fc801a0801eef10e11880160a9a1c0006080029300c2a0801e08002bd0d236c801e080076d4b2f2880601f3ff800ec0b5810038e0802e37022e0c8054080037100516c803c08e5c9700005480140816df30018048040081056b0000fc803808003fd004d54804c0760d400ae01c998001e080148d06a35c804213e5e8000e1d9cfc0004070d0400840800071080035b039e7d0090,
  0x801f1b0007e0818c08003970252d8808a0809b1d00642c804208001191179f0812808009ef8b6fa0805808000890250b083ce08018d9002384815090b0ec002a032aa0005a30c67c003403aac400380590d40066082ea3f0001b880840806b570002c0800a08056230068f48012080013d0e17f88096080006d02bd7c800c080ca8d000b4c80440846d5900017c800a08002930324d880025c2cac0034084f03f0001bc81280800bfb006af48076080156513aa00801ed8a79400b6080172700426880e408798cb00017080227a4b3400de292a10006008001eb015090815c080556f00874884e23d7c0c001e16e038006040fbb80006d34ec4001205c578001e09256c006a7adf180018100001d974d18801a080025100e7c4801c01b6b4001e25bcc0007e0801b7f00741c8020080010d0100cc823408020330008bc80120798080034081ca510002108050084ab5b0002508054,
  0x822283000960806c08006f1002bf8800e08000c765e28c816e292490001608014e7002f1c80781fa004069c02b26c002011761c0004080096b00422480a4080a231000394800c080c06500574c801e080011916b058804208077e9011594800416aff400180801da514c5d480a408017f30021f481cc08034c90682d480200800463737d7c80125f49c800160c5b14003209de8070000088024431840008e1bad04004408002b3dbe49480580800a3d0068dc808c0a4eb400f008006a10787ac82b208694450000b081f8028ba00010043b0000240800551047d4880240800d030020d0802a85ead4002a08049ab0271688044410d4001d22426f4004208018d100b8988146080017f14281480f074703400341ef72c003e08052ab000568803c5d383000100c7650008403e35800980801639005cd880126ac294002e08a7b8d000048809c080026507434080f0,
  0x80002908003b9082fe1000c08000c5080010750ea8900a80800bb90534d880060df3ec0042100001f43b408802c759d90025c11458800920800b3f163544801c080018d3aa6948020081018100038c80421249b8000402949000080800685661d20803c824cf80076080326f000474802008bc9d70000a481ae082b963000060814c128458000a081996300015c803c163fa400c683b110000c08017ff001f98803808000c702f558803c14cb7000820802ba50079a48048080016700a5cc819a08044db01fef8831c064a70008c031e380088080489b028e1880249bba4000187cb3f00074d4fa0800520806439002334804e6fbc880014080006175ea40801201bfa4015464a184007a06ab80008408053b900fc988064021630003c13ff98001a08011fb0800bc804208002b308003ad008681006408068d1000b28800e02d3bc01000a54cb700000c8062a8dbb8001c,
  0x802abb006e2c802804547402940800b89008d3c80ce55aa68003c080763f000650802a08005d100c2ec80160800d2d020e50804854f1e00108080226701221080501fc1f00034080040f3a80188032080007f01dc5480120539c0004602fde400780800047a8948c8006080812f00e7d8800603107400260804627000760813008089f5000c00808c0800649029de88304080450500192080560801b5903d41480400e778c0054080183b001944801808050fb000aa4802408757cf00009c8018080009d0864e4809c1f10ac001a1e7018011857c6a8005408000df63bd608018091870f00003080143bdb68001e08016f714bcb481060805eb702178080687110d0000a6b9b8c009608024f7001fb0808c8cf81801866e6fe4000a08163c70013c8800c08000c1015ea080500803dc1007a8080180800bb7002f90800408006473409388006732744019a3c036800e40800db7007fc08010,
  0x800c890075a8803c805a70001e56fbbc000c080123100d44c802a03c40800265242e4002e080881b0002a081eed304cc01ae3d22e8009e4e99f4003408001d311048480143064dc006023ff84001e090e49d0000208070080007f0800083835e0100e006e6c000301ec6a00006349c6c001009ddc40012080655300b2508128031940043013cc2000080800137015a108052080138700297c805401a22c001a20fe900058081a5eb0017a080e016cee0002e080028120273480a20801e250021c080360502ec005030e3cc001c0802b31001ecc806208000890494a8800a080c7ff00065480f008b614000e08018ad00f8f880180800aab0056d880060812247001ec480422a2ee8001c080007f02a8108060080760300abf0808c0ec43801723426fc0014066ed40334080b56f00162c80084ec8a400821d889000aa,
  0x3582800060807d63003fd4809409fe4c00140399ac0022033558007e0aabd4002a08001df062ef88020084150300003880281f12f800e6024e54000c08003d739ceec8046081648002c0814e8b0001308022080019108001c106e91d007e08000a7015510812e08002930146a4800a0800049141900801408000ad5a6a1880220ab50a900000c8068a37bdc000c08d7f0900006480120d8f9800a2080062b00eccc807250692000b83bc9700144080006b13f2d88396024cfc008c0800c9500b50482a606612800340800623004bf08098080023b0112c0801008000bf08000d36b6d61401a0802f27003b2c8018817ccc004608001c90508b080660800199028b54800208b8ff7000020800a41621400e60807859018080800698a8240054080112d00195480e214ddf80006081434700153c801e080018512f2408038a8fa700016080002909b78480e64e52a80024025ed00034,
  0x8003fb083c1881240cdc80033c0800779002808807a0800223a76944801e0800925001a18808a0800935029b64800608089fb001678801202b14400300800f290163b4808408075f5000f2c801608070910030008036068f1c001e4c9d88000c080015d0317408096081d4a30000b4800e1f098800580c9a08003e08401400600800647a9379c806402376c00a20800b1100360080aa0807ce5000494803c0805ced012e7480dc08002cfbc2fbc818204d7f8040808004c1021638802a080beb50014cc83000cc4ac0046080092b190ed88002080025f0a1a14802e0804bf70022f880140803d850044008022080016f0cfbc4804425a0e400283218c4000e08034130017d880222607540024035184003c0803b03018aa480966d531800720803cf100060c80020497f000180800167023380802808000e508001e70233d1000603ba240080081520300019c81300801d5d001f14855801a7fc000e,
  0x838d6b000174802a01c980000e0803c7103206c80360a67c8001601b6fc0078080dc9f000474804e08007ed430a4080145b08c8004c08001bb655f80801208044ab00060c80081e6914017e08012710afa10801e03ff24003c9c0804000c08001b100ba2480c6080189b001de880501090a8002808001670ee57880480800599bebe58806e080106900127c802e08000250738c0800235383c00581964dc00140800e7100689c80ac08070cf00066c806208002870800815006659005e029eec007e0802f7d00087080fe0800059080006504492d0024080033b01113482b60800b3f00f7e08014080044f0a80c8800608005cb0c14e4804608016ed0a37a08078020c100072080013d20ac3c815e027ad0001008002ef22f470800e080024104e71c8018081609f0000ec809a0bdcf0005608000e95f85f480043bbfa40008080035f0270ec80520801d0902a228809c1e5010005c0803347036178830a080316100207c815e,
  0x80647501bd74807a887818001c074ee0000e0803ae5001b14801c080141b160134803c20d924000208016250105b0801e0800503006164801c080007f0288fc802086aff4001c080043f0800565007ecd00181fb7a400300800277080033700d17d00140c341e3000004803a08002590b75e8806e08000a329066c818408004a300804c82b4057db4019c0869e0f0001148012080119b3d527080d2db1adc00260c7ea00190019b00023401d7a8002008001b1079418807208504850000ec802e08aa1b50000188006080033d00f564800e0803275000a30801e01b334001e3cc298002e14a744003e0800b23718760800611f174005a0800fbb001d208066028fb400341bbdfc003e21c590026208116b900032482420800f95274f28803008000fbb700e880ac3af9500020080843b0005b080648d520800380b25e80078081b2d50006b8820a01bc2c017a08009490457408076,
  0x800cfb36b3c48014082a6770000f48090097076d00001c8070100002bc9336c806e1a196800820807a9f0042548020022ff4004e08057b5005cf8806416e810004845726000da083a00d0000dc81fe67efd0025c31a5680074080234501031081c0a44150018008943cd000030802a08b964b0000248012039fd8001a08003df00f93480480556540004050a0c001408104f90001e4801208497a700044080460800989920b748012035d90009608008530231cc80e408102fd0005ac803c080c99d0014ac80184da12c00560801dc507ca98800c080026500a73080308a95b0003608003d700667c80de08091f900068880fa08089ff000abc82ea0f0e6000464c3164003e24a408005a080fd5100019c80a208004a3003ce080f62e42940058c3a13401a607a008009a0801e8f00b97c80600807771003534804e08026dd010f38807413ee00006a080109100567c8030,
  0x802b69001d9c804024443400ce5fdea80030080247f0041f8803c08013d900430080160805c750085d480140800a7b086704809602a580007603126c007433b9bc00361bf740002e0804b6d01dbec801808002cf01b80480140805df1001afc8046080c4bb009000800e03e7ac0030080f6df0018ec802a16a2300064a776d800200804bb3022b88804e62b06400100824839000e1c805408010210dea74800208006c500b6c0807c080095909eda88266196a5c044231b5e800500801f3902a158802a04fc6c00363ec8e8000a23300400026b7b00007c08000f106058880420804d650048e48048bbe294006012a104017c0800161055f248066080036da613f08028315f60001e08006f7b27a3c80cc08148a30002ac804e389790002a,
]

theorem S0 : RSFrame.seg 52065046000000 52065046998014 0x410400000110500155040114111050415410015410104145441001551014410404114411504405414414510054514414510555544554455555515514515514515541555515555515514514515515515555114554555155550514555555515550555515515551551555555555555514554555554555555555515555515554555555555555555555555514555555515555554555555555515555555555515555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555554555555555555555555555555555554555555555555555555555515555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065045991808 0x0 D0 7638 = true := by decide +kernel

theorem F : RSFrame.finOK 52065046000000 52065047000000 52065046998014 0x410400000110500155040114111050415410015410104145441001551014410404114411504405414414510054514414510555544554455555515514515514515541555515555515514514515515515555114554555155550514555555515550555515515551551555555555555514554555554555555555515555515554555555555555555555555514555555515555554555555555515555555555515555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555554555555555555555555555555555554555555555555555555555515555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065046 * 1000000 ≤ n → n < 52065047 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065046000000 52065045991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065046 <= b) (hhi : b < 52065047) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065046 52065047 RSData.cov b hb hlo hhi
