-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999653
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:33:04.841782+00:00
-- url     : https://prove2.me/submissions/614c5902-2590-4786-89f8-4a9f0086cda9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999653. Every even n in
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
  0x80689f0025e8804c0e93d000246bdb8800141109c0004e0c9e961000004806a2a5eb000140a5b98006a05991c0032080015b02b030801856f6c0004008030fb01f740801408007ed00653880120825a2f00008c8004bf256c0008ad128c0076080121d2fcd308156080026b07bbdc8096a08e88009e04c61c001608000bf01977080a808010691f7520851603324c02760800761003888800c2d699000b4094d88003834992800120c1f4c700000480240800b8d01d1a480100807e550008348018081a869000f5480b0b0f6bc00160800f6b010230804e0e7f54002608199bb0001a88042080bf93000ee48046080005908002a502c98900b0a87a78002208009e304b24c809e08012df153bf8803c0800445222ec080240801b91029d288108db8b88006455bba0005079c280000a03dddc000c06ab84002c1a885c00162294d0162c,
  0x1c68a80048080141b011b0882300802ccb01401880160938a5b000024803802e39c001c0801093003b1c802430c62400300800f5b03975c806625b3f0003c0800259010098804296db24019a08023f9066440810e05738c01c20803ba5000e60808a080a2a90003f4801e080c917001b70804209e5b40058094d94000c08a3b4f0000cc801e080986b0073088030080048b08aee8803e0849c5b0000ac801018711c0030087054002a0800a99078258801e2dc3b400c058e7d4003e081ed67000160809c27f99800544fd380008a1fb6a4015019053400040a3fbc00380802fdd008374801608006fd56f0b88030199d880050086c625000058800a2d150c00721764f0009c7b42a802a20244240574080179500d2fc8014089c3fd00007c802208087c500a620802a0800bdd001c4480240800287465a8c80143d82a4001608003b30207908014,
  0x76136c000a080010d096960807a08003c7005e0c80dc03b58c001208542350000f0800808df80000451e5f8000c02ee600036080116f12de54821e085a52700020881984ef5d80052080023b00bb44804801bdbc00a80806217000294814a080009708001bb02c7910030d19a30008608041ab0016c480120e16e0004608223cd0000b4800809546400520807cdb00546083680806283000bb0802e0398f4008603f0c80042080a529000bb4800c080186703785c80040a875c004208002b31abbc080320800de761e16c801c08002591041848054487c14007a0893a19000088802edde62c0018438a7400360800aed003db0800c08002e75f88188008085aeb100029880365f5c040222dbd1780114955c3000045cc9b800240800a13284040804a81acb4017e77bb90000802d020001e01f8a400540f0d0400f01337fc021a,
  0x811fed001e78803e0800e09110f5480b4185edc00120821f71000410801e617ccc001c080883d0007d48024080def500039c8074062df401cc0804d5902f4cc80c0080821500084c800808004cd0036c48022028f80004408006df037568801217b39400660800ffd11efd88024a5e440002e610bb400f6058db800026dfb9403641945ec003602e740010a0801877081f748040825f6c00360810b8b000e40801a08004ff012ff4801809758c002a080044358cf78800a0801bef01e7bc800e01eb38008ac201940034056f9404821458b800180806dc30006e8800c028630002e088d4c000c0d94ac0024cc4a4c00540803191012d748014080026508002f50076b5002a0805a1f00883080c60813c990008cc8192176800000a080275f000b1c8038080d4e70001548250403a04009269fb48000c0800277645be0808a0830f7d000074800c,
  0x8003c70120f080120801d89027f3c80c00e442c00180a11a6300000c802a08003e500769880b4080006b0320a0809008075eb007680806803e770000622c75401c80a14dc00d208004930516d0807208011150192f4826208066e30016c883140f7e20003a080154301064480080808f1d002dc4800a54a2a8000c5d7d7000300800c8900141080cc080420502cfe8804208007db1ef00c802008021c700094c80040801c3d00399c807815300c010208005bf0505f88032032a2c0030c16b14000c0802089055bbc801008221110000e48042080013701ee28803c6096c00078d732b000800806ffd004f3080107c9f50007a08000bf08002a101a7ad00540bc0f13000004821608007372276d880343800003080002f781e01004e04c26c002a080229100b4f08008080502901370080700801d3f0050a0815c08006d301bfd881923582fc03560f9368000402c490001401b4780082644ff40066,
  0xb446e001160bfd2c0048080010f145504801846d88400160800eef009678806e0d2c1c003a0800089b0df18803c0801ad5024600805008af661000020810012ace000260804dfb01eee481ae08c1d9b000018821e08018eb00c694816208017330098488004080025f6b1c90803e83027c001c028c2c001a0800b233213988022079134007408370df00004c80de14686000f0080003505a50081f80597b0003c080652f018748801208047c30012ec806454f2dc000c2818bc000608554cb000078802a08004690385d48006080061f1e82f8802aad7bf40030d48f2c015e02a178048a1388dc0044080023956504c805e0803a6d000ba0802a0faa1c004e9e2a70005a255624001a0e5c78009008002e30053c880420800d8158ee74800609048ff0000588040049fc8001e09af44000e0800709030b008016080181d03b1e4809e7efb180034,
  0x8035dd002dec80c608000bf0aa488801e342b8c003a0807aa10113b8800e0757e4010603bcd002880804847000a2083f00800ae5009240800802ce90002a203b540036957d90002e02fe2c004a838c00001e080fed700598c8012080025927436080060800b5102e6f4801e83f588001e0fb474000408000f108001751ff56d000811c61400640813df9000654802a08007eb008028803e08075d90115c4802e0800515442f5080360e71a400560f52a8005e0800b1b04458c80ec7a9fa40162080178d0f8fe080120813f990034c48024083af990000d4802809c687d00000c800609175cf00001880e090240803880d75680062080064124dc7c814a0821900252080377f00073480100809caf005eec800c0803f3b0013a4808408012bf0124ec803c08026b302724c80240808fab0001a4800c0815ad50002ac800c080f74f000204803c245f3400c8019f6c0010080013901604480ea,
  0x8e99a406c601c170002a80abf4003c08004c712b79c8006080008305e4e880080631b80036087ea49000044805208001c100c49880140800089080044f02f591006a08041ef01bbac80020801d53028e2880a20658cc0012065390000601e92c009604a758001e28f9640004085e3f900009c8050080018501f93480c6242188003a0807b3700036c810a0801087020d808040039000017c0800565048fe884d2080015d029b2c802a080e0450009f080260833dff00016480060802fed001178830408164fb000e10803208007790155cc802a0800e170032f8800a19f3bc002a829710000e4c6b8c000a080038f6a51e0807a1f273c000a122c58000238969c0096087e041000058803408026f509144080620827b3f0000ec80281a27f400600801b3101497c800e08036bb0187f080523c528c00ec08006a30039bc80b808005d585dc6481b835fd74001c08015251188cc8014,
  0x8003291c3dc4800c085427500006c803c024744005a0800dc7490ec080aa08045f7000de4830c08005a7017e348048d720fc004c08048e5004bb4800c086604001201db500050037910001c1041a8004208003fb0bccf48072a42110000e4d3624000a080007f02e500809e06a43c0216070c480414029f500078081595b002480800604543c001005409c0030080017f1a92a4801831cdf4003009d92c006c08003591170e480240805deb00702c80f00ab561700000c804e261fa8014646138400f608187ab0004f080240800a49029428803004bf68001009c32a30000188014204ce0001008018f5008340800e08002591b787c80460638b80036230ed4000601a8e000a8086a3000060801a0500273c805608001cd00b8a8802201ba2c00020800b470988f080040f4b4800321f535c009a09e8b0014a,
  0x80094f0076e88040080f20f0004f88038cbdd88004008000df9bc1188006086b1b300003c80207f8d6c006608000fb173fc0801040bd20003619bfb400c20800107012eb08022ad07cc0006bd576001040b1f2800a608046250004d48042cee3980078081449100061881046887b0004815e080003c080041b0bbe08803418f36000128fe50c003e1d120000220801085003c84800601b1b000f610494c0002042dc0006a050544054205f5e8009c126650028c08001390800821011e390014080175d01fb70801c0236b800263ca50400901912240052080b1dd0050e8806c08006df8b5750804815ccc0002c059548007008004e105abb8802c04c91000105fbb3000080800d3f18758080040800f1704e1f880d83da718000e5e5d7c0012080109d2f0fa8800a0801e2b14cdb48030080023b871fd48048,
  0x9354370000148034080c3070017dc80a80802cad004f74804401d03c0216102658003c08350830001608046160e6c002608018df001e2880220800b990013a480380800af3006b6c80fa08000430436208050080010f0e12808004053808007e0803ab702ebe4801208437db0000a8802c080004919880080e8080085100aad08042bfcdcc0078080001708003b309dced00620806d390110c8814e1154dc00b601c630010208001190834f480a8080479901e3d480460800a7b04d0d0801803996000380801feb0073f080dc080682d000258801e434cac01560b9bb00014082a277000638802e087a3ef000054800c080037303852c803033cf9c003e23ddb8005a050b0402760801e3d04ebd8819e08cfddf000044818a08acefb00001880060800f593da2a4801e0800de71c1520800e42e6d4005a1bff7000ac080003d267f78800c08000a335d7e0809206844400f60800a7f001f10813604557c00ce,
  0x8009a9853b30800c080e17f0002b8804e4e66b400020e868801ea0350dc000208037d500ec6080120c21bc0016080247d060e10804a183334009a08187070001988030080e7050004388002080738101c684803007213c007608199d5000768802a0800949007a1c817016a53404422c5da0022a0f791c002ed3fc50002c0801c551d2778801008009f75909888060d21cf8009c08001f729f04080aa9f64c4003a08001fd1558f8801e0499d4003e06fa40007008000bf01f7a080300801039005a0080140800061094408801eae8d6400520ab76800e4080586f014eb080c24e0094001e080011991f210804c08005d525c038804e0800805066504804a05d2980030d6cbf800700804f090004c88014080015d08002410bef41004608005f313fa1c8012030570006e0803dbb002d8c81f80c84f9900000481ae08266170005e88122056264012c08101f5000cd48024,
  0x8130910004c480409d9944020408037a3008c6480020801a7d005278808a080236b00d8f4804e0800edb0adfa8804c0808ab3007320800e1667ec00de08003c70040d88012080067900ba44809c024454001c0800a6f002ff481f21fbb700002036e8c00480800925c9416c80600804faf012e4480700f05340038082ef7f0004fc8006124820024a085982700030c8104080644f00afb48064362f040002c266480034081a5c3000c9080080801d4b02b600806013e74000660801a3f00b66c802804b1a4000208002a500bc608006080368b001f4c8082080a223000b708066b1e8740020254794001002220c000e15e5d8005a08008f9002b1c8088080562300063c815e080972b00114881ea0819729000ccc84ac0803023029a748046098970001224143400960b4e40000808005810153108028080004710176080140800cb9037f28803601cdbc0024080010f30ad54800a,
  0x803ae10021248092715570019c0802cb7005b08817c6d8ca002920800313bbb44480ea3000003734328c05020a518003008005297ebc48800c01f0d0003a0448bc00562f7170008e08415c00c815b2c400a20eb0c000b20804c3302bd7c802c1039c4002e080c997000528800e43a4ac002e0800b57bba850806c0231a800500521c801360844bc019a22a72800060ccb9d3000004800a0800a61005b9880b00ed698000ccd1f00002a0cc85c004e78ffb00016081f38500063c803ca6f56c006e0801b91000df080242ab818001c0b6bb00192083ad470000b48456024cc0001e0801f1b005b2c80bc1284d4000608001bb06d780807e1898a400040226ec0014043d7400220800115080075500d8f1004a080058f00bc8c800a08002410218e88030080240b00133880020c5a2b900000480820807bfd0009008026,
  0x113214002a0800611048ea08030080023b02bc80804eb808e4001e81b98801b00801d5d00a5488110082fb8d000328809c0802b97005870802a08062a500d7ec8016046a1000361877dc005a0801f510efa908098080821f00032080ea358064007c0800c730071f481b22bf130004c036e2800d408adc1b000050801808006f700968080fa0810c330042fc8056025760002808000430ba450805a0b92bc015c11dc2403c20ea1a000460c5d3c001e080441704e22880208279f80034217170004a18e77400700800167048bac8036080006102feb080420807781003f0c80440800b030054648016dd2cc8001408cdd7b000050802a0c6e505000004802a035968001e0388e400120800751010c1880700800cb50011888194081357f000b60800c0a2968000c08099af0003b08012081dea500008c800a0342d80014080009d04763080e80800cb90046808066,
  0x8024790064688002080963b00034c80240a6d74002a08092210007488012082100500008c80a8080010704322c817e0803b21000438800ca6047000240803be10103f880200239d800305722d802647f6520008e081ef8b000264809c08020ed00c5ac80b0705844018c0801297000c1c809a0260a0008008051e3000e20809602e5ec00c424cdd4002a082cfd100061880d20820c5300099c8012d779f0003e0801af30c2c54808a02b640002e17a8dc0012604d4000d8046110004a081016b003934806c0ba194005a081126900019080045d0cd800780800529017bf8805608077ad008ee480fa08000bf5e1118802608011a502fd1c810001df6402361536a0022608555e300021c800803f2ec01c23d394000ba08012d10014bc80580a0cd4002a919668001802a4c800427067ac0008080247f03c814801e08053f5001b68800a,
  0x808803000230836408013910b7b58802c0804ce1001850800ca8de0800d0080101f003828803895150800160803071000bf4800e0830929000200801c08028d5032e088024146280002c087910500006880460800ab507629c80a80802e7f030ffc82245460bc00720800c8391d1a0821c080205101c508800c08089db0002f08010937a10001810f980004e08040f904a46c800208000b308001190277a1000408002b30359288002080040900a0b48040073d0400327acf30003a080016f0800265063f0d000c0458ac00c60203b800c0c54c78023408002591124d082160800059080015b120a75009230f6a000480802467109690801c08af13500004880380805707005138801c0811aaf000210802008c270006a0245f404461ddc50002e08023f901bb34800c085365300005480260802e0d002350801c081767d00055880020808a41001004801e08666b900011880482236d8000c080038b080040f00a25100100f5730000c,
  0x596d540024179d9c0078080474b04485c80aa080146b001bb0801608001191913c4802038a62c00420801b310055c0802879bf9000660808c1d002cc4803608032f3000498809e2ad62400343512ac011c0801efd00532480600803a5b01ca7480fad8df6800120a53d8100000c80080802fab014474800c44f61400a008000670aec3c81f42f016400d0374e5c023a08008330538e080c8068470000a1398cc007808015490459fc80ea1cebb802c619b85c00363f6a400024089c69d0000f8804008009fd041ad8801408000e300fbf0804c080204d002f888050080002b110a88803a618da400f21e22c0007c0800e6b03eb38803e08020b90118b480300417ac0004084db150003e4816a09e49490000108196080215904304480180802f0b00492c820603731800b208001a304ad6c802a08036f7011eb0801e08000c508000d34a666500740e82dc008e08008f5013a108050,
  0x80021d01ef84806c0542f4004a0dbc580030083af8006c3c848000280800469017f7080020d9f4c003c08151cd002e94806a70b4e001d0368740005821aa70005c0801069014e58828641f40c04760810b25000460805808082b1000ab080320854e4500011c801e0800ed100e23080040804c6700196880020c76c450000048018b1fe44002a0800107181f00809a08007b501608c806009f72c000c080613900026480241ec17400061000013080008b35a1e100740800b11004808804808001f3012158803a0800043080016f0e1385001208000610293d080720805cd700770480147c20ac003a08080d70011d0804a6da8c4001c0671340096082faef0002b8804225205400660804a890017e88008080d463000188809c0800c9500308085e208008db2532448234080c3a700962c8064080005907b54c8008080264b003044802a74d1580004080074b0374a08036080042700633c8012069e10002a,
  0x19ec0002a080010d08002a1022ecd0330d58f7c054e080179f1365d0805a01cd6c003c0800ddb009d64802e8b6f3800300801e3d118638800661992c00240c1e84002602cff800300800b931fc4a8805a3159ac0078080033b07c3948052599c4000060800ad90de18c807e08130d90010f880360800761063324801e080e183000210805615dea40042039b200004080047f0081a880063571a4000e9f9290006c1c1f68000662d7540078080100304d494801808047a5001664808242f8e8001a0c2abc0036034b0801141c6ae000e8cd61d0024c08002410118f882f0b9f1b8030408005e7003810800808077f3000500804808004e1093af08034080040f043d58800618000170a9704807a08048b90038788012080007f080009da691550048082588f000fc480241ea2ec002e8b8c9000546f85c8005657dd44000610a9f00016,
  0xf42900036081ad5900180c801e025ae800ec08000c7015e50832e08007c976c4f480421054500002080aa9500046480160800ed500c960806c0800779bc99588020081018100077880f4ce20e0001e024c3c007809f5e5900000c800e08005cb01e238808208008ef884afc8062327710004e080071300b0b4804c47d6fc0150080184901962c822e080002f056ca080ce0211f400128b26200006084378700005c800408005db165a5c8020080e33b00032c801872475c0010231b6401fa080004f04490883700800c950f93a880bc0808ba90002f0800c08067c100c698802808000c1017958806208009590070fc8042080dcd5000200801207e08c00dc08027d1001344800202092000120800f251366b480120803d6f00b5b8801c2178600036080b00500213c801e0668e8002a0804eb301437c80061967e8004808001339d2b5880620801df900ce2c80540348c400b8080063d1552bc8036,
  0x80df33000cf8801c080059f005430806607b9e4004e08038e301e108810894ce78000c4d14e0001e0eea4c004e11a978000c08097d900b850809c080007108000b30352c9012c080014b28d520815208001af00a004811a0800ae70191188138080008b037478808808c4a80020809788000a6bfa6c00320819c1300073080400b6430005a08023830057cc8012080017f030c488002080127d3405a480181bf154001e08015370085a8806601b184001c625ac4003e0800bfb0589a880dc1e1590049408145c9000148805808009e3002f58812008063c1002e98824809dae15000008808e080732100060c80c2649168001008008f5008e3880a80801b590308888002080158f0139248012080d0cd000170801008172b7000510805a080ca5b0025d4801e195ba0001408016eb043658805e080062f1729bc8026a81330001c074e3800020876c6d00008c803c0800641005d5c80180801ebb0e49d4802e,
  0x80280705a084807e08085b7000228825446ed30005a080cf4d0002e4808272f1c8004a1c243c06160812f010019f88002080091d0018948004632c4c002cdb5f8c00b4179edc000a08001fd009af880380801025001d48801e01bcd4000c03e9cc004002a48c00360800655016cc8800c1965900080080038b004db0800a0800b5d2f910c80aa0800ab5013b08800a080d099002d0c80020800ec3036d3080d00e703000200ba8b0002808016b51dfe2080960625d4004e0df2d801880800b57009ad8800c3d0af00016545afc000e0800f5b2216088022080017b43ad24808a0800277034170803c080008352c12880d2080059501f73481ce080aa3900076881ec08034f1049e00800e0504ac004008011450016a480306dbdd4017608000f110d2d8803608028db000de48060080694900d45c80e40207bc029a0805491015d308004044358002608002390bfa04805a,
  0x83c98900010880f60829c9f000894801a08020ef001888808e0c636c004e080786d017ac0820008b8a17000040832a0956bc02f404c4fc00160803e11036858804808811270000a880960ab0840032928a4800a80806cb3007288807601b834002a0806b93001f68803c08021b5021390801811130000120800685240dd48026082bd87000cd0801208010a50067cc802e082839f00009080080944000078080007f08001b1034eb10012157cdc00940800a13004a94801821e004008a0800083025080815e0827a870000dc80a2080d51f00068082aaa6b1740218080442900035c80840818e9b000cac803a0807c07009d80803c080096b002238812c08002230548d080a20433a4002408000675fa0fc80480806e7700362480362b9f980060080009d12adb8803235186c00180805b0100d3dc80a84b718c00060e6018000401c530003c08021c7000738801a08260f500011c80be2eed68005a,
  0x8383c500005c80343c17dc00320804ffd000ce88064166230003208012cd000c04802e080574d00483080201664b00426156014005e052b18001a0818d090027dc80220802db304a550800e5255d40070080cb63001ca4801e05f8c8004e08004cf43c5cc80600caa6400660b33d0002c0800aed4eafd881c0038c2800fc3a4460003608022f70082ec802c244634002e0801625003cc080360800251c6f56480141688740010080004908000c51ca01d00322b1f68003cd02b30002a08a8f5300006481bc08001d3008dbc81e6080015113d008803a082a9c500027c827209eec000b40804dfb001c58800408084a90017d0802c0800c95026e18801e01ddac000a081fb65000828806c07b390002a086f28d0001bc80060805147000db0800205611c0028080005908001370457a5006c08044bf004fbc80020832e7500014080160804d0500093c802609b398005208949ff0000248006,
  0x9a4a670000188038ae461800280803383001a5880aad8b03c01544b2b44001a03f3b8001c08003ad21da7080a40827587000088806a7433640450af8c6c0012080006d0800517020c1101382735a00012080042507d9c480262b4b100070080018d01437080080814ebb001640801e08002f509431c800c370334004608001cd007da080080a76900084080094d0023c8803a0378b4002a080149f20b200803e085c1c700007c80ca046290029a08010934499048014080009503cdac801e531128001c08008f50409e080200801a7d013ba0801e03bccc000c906b84000601d080005208006830404ac80440804ce70127848084081c23b000104803a080006b02e69880ce220bac006a080002b0ec928836e080065500ded4802208005b3006ca8805608035e704851480720804a6b0460d8801208068d1007e04809408001f30605348054088b9d50000548030082b17d0007bc800e0800f07001cd88012,
  0x3e2c20003c423cd8004208010c10047ac806808000f108002ab01256d00be0c9528004a045724008a08001f31503b08048c8806001c0100002508000491b04e1000e0808ac7001864802e08000890b6058800c0819b3d0021f0800c07e498001a4d9a7c008e1b34c8000c16d5b0012667d604005608015c507a0c8806001dfd802f82f1d6801ac02ecf0000a08461ad0000cc8006082950008c12503800d20801ee30dee74807808312b9000374809601bf98002808040db00dfc880143ee7e000426d5cf401440801f97086c74819836b66c0042080029307ad2080468bf08c001808000df0162e4801e082b03f0000a88030c90888008602749400040a0351f00000c802428da3c001204525800380805111004e3880f6080085d01f364806c0c4ec7f000004804c09186c00546a6b9c001208002dd0daf70800c0803f0d0015a88060,
  0xa55680003408008cb3b2c38805a08009a901f2e4808608006d902dc98816e26a87400cc0801d95003d9c80d608001df08003d1013279001e0811abb0031d4800c08009232cc124800608ce14f00007880180800cc70a6368803608001e71bd7348056080823f0035f0816e08002410116d480ae0803e8700054880581158d80026104dac001c0800ffd003984801e0a531800ae09b949700000c81f4080139108d63482e20809d27001360823e08003c70088448068080a7ed0072a4804008003cb0674dc8012396570001e080032b0bfd2480721ad7b0000e0812c950003a4814408008c322b694804cdbddf400480800dfd02b94480a40805ebb00052c800614465000640800dcd004c68800c02d1b000387a4ca00064030a68000e080149f002d04805a047b1800421666f4005208000c770c5608216030c2401581069dc028e03f3e8002e080008301f26c8036080092b0028e08020359b600040,
  0x80d2590005dc81a408001c106bcc4811008363f10006ec8042080172300210880a608006fbb3316c805602daa000ac01d898016a0800d2100154c807255313002860800e2f006ad4800e08005b30495b88004198f6000082d63b000280a62c0002c07ed180114a418c0000a080161901343480080800a8b001afc8024080a0b7002d7c810c089ab350000fc83aa08014d51e7be8801e0808927013aec80280800565007134801e34c560008086a3e0003408051e3032a788012080371b014454801e0800107080016703da29003e0391fc0030080023b008eac80e80b4b7c00680800c9130f3648022bc17f8006608002694d06ac801e080079f061cb080200801517261490803c601268006c0806713000a00802808174e50000f08086085614d000194804c16560c01d60802209004ba0802a082741500014c802a0802605000bc8803a6c932400d2080009d6277e0809208036e3000f4482520802aeb067a38812c,
  0x824319000cc080d8080088304f8908042080021d8f22e481ca01e96800720800139080022d06176d002a08032c9000ec0801c08005291185a88044080ddcf0002808016080003d1b207c80421284900092121654009c080006d08001a304e945004805bd8c015a080002b080010d39b5b14054030558000604665c002a0800509002e6880140800a67005f0080160800581077b5c809c0800af3002ff48338135274004e6277300036c977fc00a01450bc00500293cc020e0802e250008e8809e0801a6b002f54806ad3a9b80038054f38001885be180022080c37f0009e480c00801ea1129864800e01d9d8000a8110a4001e39efe801bc080049d00e2b08150573330000e888404001808043af00673c80300809887004754805a0801ec101e7308072052ec4000a08006110aa6888018080575f0040c880c82e71e8008808009c7006ac881460c8d5c00160802ab9000db080c6,
  0xd092c0012080275f003528803c02a510001e242d24002a080a6bb0032408032080f017000524802e59da80005a080122301b0e48078081724500164480300802c23007d4c80189dcadc00c00b5bfc00e00820d2500023c86000805147001e3480722690d8001001b5e80024392c40001408004d5acee78800a0de594001e080007f03c7f881400941deb0000288058a5145800660800a61023dfc807a75594800b4032d50004c638ef800981ca458003408004cf5e50c080060800be9069fe48014322d0c00100835da30000548006080009d021de080140818da500075880460804043018024800e091d7610000108006082e9a90000648016029e38008408001670fced080180805afb001ce080480800335088d1084281825c002b2080219500d12c8006208a50002208104090013a480563ffca0002203a164003c0800e7103e9dc803ccafe840036,
  0x380f3c0010198a74001a150d60003c64d368001ec11fec00de1e0bb001c20802da10b2a6c83d201fec8018401d58000e6613234000405225400121f5b58000808134b7002e5880960800f171623ec80820800d81001218801a08001e70ae35c8028080038f33c2ac80d810dde4010e088518009e08012b314ef7c800c37ffb40022081833b0004e080301dac000030083ca8d0001e08012082187d0007a480200813e8f00067c804e0804253037ea08016080348b00bd2480080600dc000c291f4400840c27a5100000485be142dd802b8039668002408000ad080010779537100040805035000e58801808049e1008298806c080cdbb000f008048080f80b00297080301bf5d0002a08000f1010a9480260800377101710805a0818167000f8c80120800b890045688064125f10007208a432d0000548056273d40001008001c9055da08032089df40028,
  0x80927d000264834a21f218003a08085eb0071c4854621e4d8004808001c1010db8801a08002590435bc807c575d0c00420800c2500994880182f407800080528f8003008001fd00dc78800c1b0e800058477cf0002c0801c3300bcd8801c0800773002ac0801a08019ab00872c801e01edd0002e06c324001e0801e8f017628801a8b63fc00160803b39000d38800cd521c0004411a488001e0c388c001c0801aa70024cc80080819a47000e44804c08003b904a67c801205ca48004e08000c508001b10125ad006c08085e100d0148366080118d00d33880ae18dd04047013c3e4004c080070928cc14804a28f1f000240807741000c8880407bcc780078a5e3b80108081a13100055880122be4a40014080009d0f562c8016080269b006cf0804208025730161f4800e0811435001d90802a10847c00060806697002710801807bfe000280800d8b6a1970800e,
  0x80048b2723a0801a0804be300d76c80040d176c001e08149530004c88050092b831000038804c08009c72731b0805c3436b8003a711414000208002ab034a80803a087c9f10001748060080222b0006fc800eb09630001664b48c004a1ae030025808004550254c082c208006110cc2f48012080006d0800125052309002c044140004c077a7800b6125fd401c2080f01f0005c8800408114c5000330803c023a48005408008bd003090801e2c9d6c0018256e24012c080023b1134cc800608006d90216c080782507d0003808002593cd1e0815c48179800100800ceb015168802a250e540030080043f0118bc800e838fe8000a08017411ae74c800608010bb0c1ba880020a4b640018090ce3b000044804004f05c0036081c39d001008804e080b1b900ae9c802606bb9000280800d13026c40801a0801393003db4806a09cb5800180387d800442a740000fa,
  0x18dc9800380b23280022889ee40056081421f00077880600803f590207688088080004708002d70614b90012080136900110480c046ddcc0020081087d00145c802a08009d914a98081200801acf003140801c02875801b808056ff0005c880400803581000918801e08021af0010748060081cf3700099c80123eef98002c080a039000760833a080546b0002c481fa400c28006c080268f0025a0801208006b901282c804e8d922002ac4c3fa800240851875000100800c082ba6f0008988004082101d000a208054080061fc551b880a4aad19000244ddc28005e08009710e4a14802076db9c006a08003f10d18f8801e08024df00db2480cc0801387038d3c80d208011fb00bfa0800608c8e2500003c800c0a762b900000c804e0800a63025da0802a083e04b00045c838c080b377003fd4801c9fc9240278080743f00b7d4818608020fb00410080820800161083f7c80e005214400360802c6902a73080840803ab70660088034,
  0x8006b97e21f88024080010d0ae6a0800a0800ac1c0b0ac800c0800c2f01dd54807437547c00d21bd3b8001002fa180050603e78003c081c2a3001390808a0813f870007f4828608120e900021081aa0b2c5c0038d40e7c00120dde8800066f1c1c012c096724014a0800d8500d2d0807808002c500efc080c608036af00061c81d20804855008190800c4bd278001408127150004108034084fd930003a8805a0800119045a2c804e0801051000e88801808051a100166880e008006850c7238802a08002e71962d4801208053b9004a50804084135000800801ec7057850812a080023b153b34800e080160f004840804c08001b724f7f880f208004191180b4820808016e50012fc80180801bf70665ac80447f838c00826fe53800a2080422303b3dc8122313150030a0889641000054801a0e87c80040348cd8009208002c500b09c800c080027708006650086ed0018d02964004e08485570000e080dc,
  0x80a5e90029e88074080092305c800803a721fbc0002085ef80012b91904000408008e900a854800c41261400fe08016e52cec58800408008f90072c0817c91716800d20802f7d006ddc834e82a768005408183d90005208214085ead70000d8805a08006df07d5bc806294274000641369f8008c0999915000020800c0803379003298802209ad8f900000c8162080064908cc40801e08010731167e4800c28be1c0054081273f0000fc800601db6800123bdf84009203f3d0000c08001c1080026500e49900d6080059f34908c80a44cbafc002204c02002307b94c00030080296f00dde08036080059506a49c801808271fd00007480280801f91006da48110080645d000ba4803a08021dd001b6080241351680050080587b004888803c05408000602a4cc000282fd2d00200049fd0021454d5d800420fefc400c04773e4010e104c880020,
  0x82d1330000cc808c3b2fe400dc0801e250a3b848006080099b21e0108032634e7c00160800089056220801e15d2cc004808058270007ec81ca080010700fdc0815c04188801d21f94dc001a080002b08000351e09110052136e3c0014105e840088082b1cf0000fc81a08e3b34001001a0f4000208005e73ad170800c9e63c8004033ac68001a0851acd0000ac80100e68d40012080020b080033d024de10072080283d01794c8032036ea8000a080655700c5f4803c02bd6400080800053090c0480520800bf501d65881640d8fb001bc08006f71c98e882400a0928007c08007c92e6b60800c91d508004e08288d300018c80988a322c00d808c4f9100001481ae0806521015db0801208023f30835bc80a2080002520a3788158080026b480728805802887800020abae400280802b4b005d5480120802ccb000db0802008050ed017cb0801008000651bc150803e0800265022a0c8016,
  0x800d210011dc800e3590c000ca0800a99076b24800c09e22c00c0a2f3e4006208131ed000130805808002a5021a2080206ad9e000480e5750013208028c10196cc80300806317002b7c82521604780210cbe14802460800bc300131c803008002cf00abf4808e08002770174c080304493a0006c081753d0004c880020802d1f01dac480640800089080009503d8250018080206900699c8090080035f106b6c80060bd8a000081ae45000ac20fc580012047634007408b6e5d00002c8010080fadf00036c81b82ecf9401a2095e59d00001880240da55000020800ad905263480be71e530001208007eb01ad0c80020800097044368805432698000120812487000a6c80e40804d0f0283ac81ce080004907ffb880de080b05300b74480cc080b3f9000b9c80ba0943d001ea07a9ac000608000c708001cf06e7310012080064913fd04802a0800f7f06d12880261f030c0004080045d7db4ac803c,
  0x37416800a2080259d001cb4809cdcc904014e0800517005880804e093fcc0002080046380ede08004059fb8001e01dcac002006b8b4001820d4dc000a08000e30800107068fb9003810002ab0065688124080009708001330643e10014d60fa8003c0803437009940807e08001910328c4803404ecb401700d085c00b81c7ae400f008137e1000ad4807456a7940052080001308001a5b31961023a0800edb001644804e01c5f001b20386fc0052083585700022880381e3bd8006c08007e1139240802808000c70800283014b51016e05f37c00741844bc000c584e24004804b2fc005ab3b990001c080010129e4e8809e080097734ae7c80b42b46fc015c0809e5f00128c819c914d6c01c202b980003e0604cc001005460c0014b752ac0010061d3400380800191012b9c801c0828fd300096c807e08000bf08002ab01ff0901080804d6b020bc88006,
  0x1ebc340026080010f072db880100528180042081ef8900146480300800da303b85c8014bb43540004081fd030002f4801a08058b50099a081b4021c18026002c96800940c5490002aa1e52400060932d000062843040086083bf0f00005880402fbab80140085f0b300006882040802a130d8b50824608178df0009c4809608003df004718800a08045610186b4802c08156a9001664807608001af22ad00801e0a33d400267b423800540800eb10282508094080266f00eec880c60899c890000b4800841699c003403b4fc006c08001c10240e4801425d59c009c08238a9000374804c085071100003c811008b8115000094808a0254e000401f1fa00012080085910404c806c0addcc042e0808a770004d8821606efbc002208007130800727002359003c08034e100a560800c0800e3b64f93880021882f400420320c00024080050b0129688006517bec002a,
  0x80008305cb70801c4967e800060806f4d00471c80920d7f7802b2039e5402640bd2fc00580a87140044081244b001604800a0805e130028b0801808082df00c90080480857b5f000270806e0808851006214800a071280002408050c9002aa880a40800db7074e30800408003d73b65f8801a080bd9d0041cc802e089a373000078806c058680003e1ea21c001e1726180036090f687000034800a08029e900367881e808054c500a7788028675648017c08003370114d085caae9e24004e9ee00000280861a890000308038299a400010108d20003605205c00c2033290003008006ad25b070800a8bcb6c002a08000bf653f28802a080031303ab54801297cb90006672396c00180800c0b00489c801a0c35c0004255387c002206f228003003049800a2080269b0278ac8012c6e19000120800cfb019884800c08054130032f48030,
  0x10db74000822363400464ea908006c046800009008047bf001260803004038000da01b98c042ac34ff801f4053e100024b3021800220817279000d2c80120801d7100966080620800aed00968c802854ebec003c01eec4000e1940f8002208004a922722c80ae19276800124c269c002ad67be0006c08000591a380880544cb1e00074081c4bf0012e8803008006536737388022021f9c00260801345016e68800c081836d0000b080100e5ef0002008e7f8500005080a80853ed90001008054022b3802105f9218016c2dd86001a0061ee0010e08018d10a37b482ec3d655400860800c0b00d820800c0843aff0003c880120298dc0028168cb4001e084f35500010880b4080189d010a7080300820c7d000e10805408279e5000228801401a740002208000df08001b102c9dd007238f9e800240936900020,
  0xa39b1b0000088004156cf00020d2ffb0001c07e5280038080061f01ae88800655703c002208155d50001c8806e08023830007548010023fac004a050c3800780a5328005a08028f702699c8084081051900510481744a9e54014a089215b0000e0807ece78e40004082371900006c80c008ab4bb00005480361f91d00024081cbdf000b5880120e82fc0056093ae800101c5978000608023dd00830480780800517763554803e0800209045440866404e558000602eadc0006645d20002c08b4c8006a08000df08001151fd0c500680ecc7400220803bc3000420803207eaac0010080610f003c54803275680800ea0800c5b02a644806408024d7011e14802008022e50d28d480460800bf583abd0801e0410dc0014043fe40048643edc01b0080191b003f94802e08090af0041a080b60804d51000d04801c0435e4006e0298600016,
  0x80af330016c8802408007d3003570807808108eb00096080620800cb9004dcc8006459b9000300802a890010108030080863f0055f08028080060709d800812c0442c8025203a80c015808009fd18c88c8016080115f27076880020804bf1002804806a080546d0069308020084c45d000230800c080005904e658801608013ff000ef4804a0a68d090000088054080556f0004308012050d5c003a08a713100001880b010997801f04bf708028e0800823a1327480080a9ec4003007f88c0016204000006057b940000e04067c003008027c10312a480843e80840034087268b00008480f621cac800140800269011440801e0800e75005fb4800404ed74002c0802273002734819c06a02c01b00b1ec400b6080ab010006a0800417bd88001a081184003008441170000bc804e0e922800483da70800ac08004cd00b880808c0b9b2802c23fd5540206,
  0x86f2210000f0802a4da2ac002008036bb002d2c802e0800cf703e1c0805c9664b8001c08001a3116f7080b4d3bbe800180800b1b4359d880540807a0f000ab081bc07cc3800440800fe9472750805a080042d0cbffc801208010510020188016080215f03852c8048098ced100000c84bc490254001435f51c00180802b970006bc8054530384002a08056750007908108043fa0000432df78003e080b9830003f4802e0800335ac29c080301945e0006602f094003c0800d1f013614810e08004c10043808008082fe97000a9080248893a8002e080015d080020900c15d00260809bb700178080520cc81c006c08065110099e4801408103490022cc802a031df8000c08013490bef7080b2084fe4010e080015b0130b0809882b340007e0662fc022c0801aa7000dec801215346802a0110598000e080079d087af480163cbf400026a43384000608000bf018e688028,
  0xdb63d4001608006fb004ab8812e0800c893dddd4808808145c9000654810e0c3a50006c08003f50078a881d001f1c8001e076fe4033608f3abd000010806c9e1908017808005b3052ea8800618adac0006080058103d7708018296c40003c080100f0060a8803c080268f024ed080060804c0103159c802a08b4461000030810aa6394c003608311bf000170801273b34c00544b0704007e080044f003c28803c0806dcd01e410803008036e9001190800408009a30054a8815c08002cf30ea308170080d1d5007910802e02ffdc009077891400ae08004ff0487088038672338029e08001cf04e7bc803e05de3002c808000a308a12080240824f2f000108803e0800eb712f73c803025c6e4002a0259b8001e0816325000154801605d2400116080161900260c805408010850139c480060800f0d572560803008018df00b48080640c6918000e0800599004234804208023a701b3f88034,
  0x803853002b4c806c081e2bd00071c80dc0800611007a94806608002a507f458800c080091d0056108006022fec000208001cf1837408006683aec000601ca680040030738001a05ac04006a0800083072f60808a0a9b65100000c80860802ff9089d8081c819a8f0020201a064034a8b7348002e554664002008005bf056bfc802e08000efa047608002249d0c0082080006b061a5880f241728c00120800dff0236908082080061f023424803608e9119000060806c060678005605471c0052057738004439ae50000402caa8006e3f1bbc002e0313b000420800e9b006d2c804e0675f000420800af116fc8c814611dc4000582b67d0000608603ad00017480a40412b4003a0ef53800120800425007fd48048aa6acc000808003df34de648018870bb4015451885c000c09701fd00000c80146cbddc0024,
  0x2472c001a08077e1006a7080363222a40046080199300e2388056c8ef54002408003293c98e4801208002ab080036d005361005e0800cf10ecd3c80081c39b400180800191008ecc80b4473294002e04b1e00078084e6c50000f0809e0dfab4009009d0f4039a084333f00006082ba08a166900002c802814397c00120800c9d010068804e0801aab0ded5c803e5cf260005201e6e400740e94f4011866995400200810d1b001c0c8018080ecb900379c805801b48c0002104ec00022080014b02d7ec802a411c4800ae0479c4000e08003130f00b0807e08000b524a73c80c43397bc00f204ba58003a080044f006b94803c0800959338f4c8036114690001e080243d002b2c803008002338bd8a4804e0804d8300043882c60803bc300100482ac0801d3f002a8c811e0843bb500007880bc0800edb0018a0800403e748006208083410002e4801c0809e950070a4802c,
  0x60eb40000c22b958008406ca60006c12a808009cb10190015a09120b1000054801a2be148002208023f90bd9b48086083ba9d00005880cc086c2b3000040808808014710063308374080a1290002c8807e21808400220843211000408803c08000e3b53e30800270ea84008808001bb080038b03233501ac080acf700054480ea0445d00028080a373001500801e0804ce70045548066b0f32800186eddc80018ce9fe80084080055700549080c621950400ec0800fbb004a848036080033b019cc0803a0f201c00320800b1b07e74880ac02b0b00008184e8000180800fa702e0f0805e01b1ec004a080009d08000c5024701018cd4697801180801cc90d2408804201a3dc00260804f8700aee88088080c9bf005cb8816e10d9dc01e055011c016e084c0330001e080ea03fc9c01b68e70a000080808be1005e108034080a2c5001ff8803e01fc1c0004,
  0x8003ad08005ab00bb1500960665700008080025900a8e0801052e0c001dc1e9f680190040ea8010a13d95400900257440022260130000c02dd98001808011d7001308800e01dfd400a6080e10100324080680802333014b10809a080040f0085bc803e0815c8f0005c080a0081d843000180804a3b885c006a0a52b800300804b250003a8804404fe700106213174017c08003fd009554804e0800a6300c350807621be44003c08039dd00f96c8074080016f075a3480400acb84900000c82000c92d400fc08098b10003c480a60802f6f0a7880811a0800ffd00ff3c80c60f90c000c26a40d4001208004bd080548800c4ade00000a0802581060cb4800802acec000a0800049080020b037fc9001e3c198c0044080bc8f0017bc804c0a730401d408087cb0146c48102233340000e08011d113fe44806c08016d904e58c80302db89c0046083226d0001e08050,
  0x8008cb0e36cc815c080092b01a44c80d00800fe9023d848050029fcc00120802507001d0080ac0812b990016f8806808125db0037e880542eacb000840801d750577888154910c80011c08000c50b418881480809e5f0003d8803c080078b047c40801e08050a1000714802a08001af1c3350806008189cb0002d08050080b0e90028f080a80800f2900100081540809a610047e880240800053261f3080d203f3240018430e2400b0bbcb74005408ae2c900001c80281ccfd4002c081a16d000524809c4dfc140240426b14009c0810e1f003a3480e8080249b01cdac806608000350a770082660270bc01060ea2b80014080007f49e8008016058b840032080481300265080340800a7f005328801e080c5d700141c80ae0800e6b0e8f50801e02d24c00380803cf10026cc802e19f758004408001cf012a60808e080025904248c82d26531e0002e0ed5640084080037308004a301449d0032080005308001b730f0e9005e,
  0x4d8014005a0815391000168800808025190006c880480800251479ed881268a4b1c019e08080f5010880802408c1565000068803001cc1801c24ffd0c0136385e480012025cec00a2080086920fb808020381f400190081cc0d000de0813a0802921003f4c801008025b100840c806c080075501b21c80300937c8d00003c805a080023b006720803c084d0590001688018080109339ec88801408001250294108010072ab0008c6616d8000c0804e1d000980801c083f63b00025880aa0a01a40040082641f000c2481680d81ec01220807d4d000260806a34dd8400500917b59000014804608005d5003660802c080227310733881c808001cd00f898823801c6c8004a08011c5001c9480340de48c00f80801fff000c348010080032937533c801e08002d708002f502d9c10048080014b018510803c12bad800b605f6ec0042080130d0c0e4880240800b2909b080807608031c3001bfc8066096e2801d6,
  0x80008b080052f02ec8500524f7118003cccb430012cbc5968000808011fb1d8918800a8f7ce4006208064f7001df0807008000fb013a10802c0800dff20cc98804c080025908004bd00d02100145079b800ca69273c012808b1de700009480280209940020080013729e67c806c1bd91c0052023e3802a60800edb02ac6c80380746d40450082f2130000f4800608016f728832080240804ac3000668800a0806c310211ec801e0801f97158cb880c22a701c002213b0c0001a08682d5000034803a0b5218005c068120001008005990be140800c01ab38002a058f140006080015d0c4ba880208c9c080012080055d05026c800a08000c502b6b0803e080059311f57c801208000718536308054082e9bd000128807c08004ff009e1080d80802af1003ba080900800e87045e40817608002cf01858480485f85c400100806c7300b2d4803c08017b301647c813a0807187000538801008007e1002148801e,
  0x1efe00028080076d03dbf080060868c8d00003c800805b79c0024080fa070025ac804e32bf30000ab4609c00c89aef4c0012081e02900179880160a29e7900000c801a0856e8000c6c7eb00082030cb4002c080098f00250c812c305fa4020407063400300800c830b875c80164fc518002c0800779009e90806a0ef93400140803ea1001d74803a0800cb372300080361bce94008a080011578078080542dc61801ca06d444025eaedf48018a2939f400301f002c005004441c00220e535001580834a15000380816e426d9400e26ac7a00030080009712828080200800059080006d18fc41401ea819ac003a08146510005d080600a9b3000d2080078d00324c802c0998840048080001d08000c14830dd003608047bf000c8880600e42c800dc08014cb042ae0802a5301fc028a08057d30005f8837c022200001a,
  0x80233309f228802c080058f32b8d080100800025080013d07c9b1001e01a40c009e083145d0006e8803c0329e0000abe989c00120834289000258801208715c0054080005384a94480020830ef500005880b20838cdd000174800c088eaed0000248072091c980092080986f0002548006098adc50000288084108e00001c080366b00052881d60801c090008d4832422893404a20803f0d00b310802c0c4348000a08001cd013494803c08044ab0093fc806002aef4000202cf08001e0819a930010dc802e8d6db0000c039eb8000e06d2ec00946a251c001a080550d011b4080340803ae10126d8802a09b410500000c801408003ad079a7480280800eb9012144804201fa58003e0800065061184805a0800fad0036888052c4991402640693e400cc0b49fc013207c8f0000e0800b6f00682c806a08012b500978084aa08004274bac5c80d408003fb080040f01741d002a0806e2900b0f08048,
  0x63defc003208054490038a8802a0800c610046fc805e080044f021e888056082b7210000948006080030508003c70052d1000a08030bf001554806801a71c001c08073ab00a14c801a08001016c00e0809685cdbc00889192b4009c080031303780c82a00800f53001fbc821202abf800e4080cfd100118080700800d3d00ba60844007b020001e08023290011bc8028081b9bb00021c800208183110008f08016080148d00183c802408046a9001be4800e0800755082600803608f6cd3000044809008379f300079c801037b18c0036091bf03000048804e080026b02d474803e26fdb000b208005e7082c4480480b211c003808004eb003074801e0373d0004010443000b0181bb001740866d9f000028860c0a49b0005208005ab014c94801e0801d5d08e17080201ee270004c05e90800540801cb502205080440802a2500d0e88022093f1bd00002480080800115029f3c80640806fcd00053480420a6c680060,
  0x80032b01c07080a00800e8f1a71b0806806e6200004080004f032808887e1b15c4001608002ab062310800e0f6404000a0800fad023ac0803c4e4e7800180801723032418805c0801c99001ca08010080002508002337577410012080484702f4b480380a92340010080118300146480320804d8d01dd088070690588007437f6a0000a08004fd01faac801808027af008db4805c08020a10080748040080078d0c69b4801408737c001e0800b9308270080520709a400081a73c400404c71fc0080080ea2f00071c80aca2b814008429355c003808001c94717c480b2080030506076880b408001250800337015991001e8d8c640282284790039c08000ef08001c1122e6900260816361000214800c0811339000cdc806a080007f0bce8080fc0322c8002404b240003808003b902b7308012080302300084480fc0833f7300011c800612fa480022080d7570002648050083cf950000bc807208001610410608022,
  0x90218b0000488018d5427800480800bfb2c0da88068572488008802d348004e08088fd009384805008992400602aeef400060802fb30017c0803c1345e800220819907000d44823017062c001804eefc058e09102bb000028808e6340a4002408019b5064944801a428cc0004608017bf114d8c805074a92c005e08032a7070308800e0804e17000d7c8046080b0b100279080123efdb4005aa2c3a800200800c770013a8804208031db0096c480040a6b3c01140801b6b007df48036064ba800320800c412600ec80600800a850b2f94804c1ced44004a7376c800340802149003fc0807ad22d4c0024080283f004f1c80d60804d590097c88020080efb3001538802e0adbec0032078cf8000408000bf36ec7080540a6ae800a4028ee0003c74ef180058a2802800260803d1b000b24803401d48400980fcc040012,
  0x83e0bd0001ec81b2080f94f000a188028d24d280014080020b6f47b080040261a800b4080f50b0021008006679eb400180b2f8c00f808007c3004a74812613d638003a08052ff01ac6480e408001df0092f4802c080155f017bac807c935004001e08000c50bb2c0800e1fa834000c08005572626c4819808051f500befc816813bc5c00067dea80007008001bb01e1e08488d707d000526b5d1c00120e6d4800080826fd5000508801008011ef02f178802408091610002d0800e08008bf02f26c8012026db0001007bab00036d4b1640044080071f0beec4803a080006d08000bf08a199000611aa140012b04768001208030ef007134800e08069df0232d88010197d78012e08002b308004fd0077bd030408000bf0e730c82ee44fe380062933494000602b4d8007e0816223000ca480040a57d4003c2f5e0c000e0801d6306fad080305724700004,
  0x1df90c0022127d40005608009a9007b34807c08018f502138480a80c02ac037a08030bf003ff881b408058a900219080f60808837001c8c803002d174004e080003b0fe178802a0800abd0017f48026218b580012080050900f2b4804c23b4f4000e0809d31000490800a0800e9b0153e480200bb72400302b2b3c001608615130000f080081b2620000402c5c800ec0800493004840800c01f83802e608009f757ed0c805a12877802727ce8ec003408170ab00021c800e1d83c0001c0829a89000198802a094f440032080254300be1080a81a7280016802f89001e00f0430002e08006d300431480380807b01006134803a08001e70f97b08008d11be0004008000a308001911e9661001a08000fb0ac9cc8028b4d3a4003c02c6640072080b807006fc0801e01dbec00b0080075702cd9480a008000832744948212c952c000e8080a0790003908192,
  0x813af300173080844913a8001801e8f8002408000d30234b0800a08052c900065480900801369003864811c194aac02042c1c6400e4080ea11002cfc813ea620980304040e3000a808000b508003df02c4c100443477f80010080941300130880380800f5900a98880581e40f8003e23911400460823e270002d08048080002b080027708cb21008007fb20003a284a3c005688afc0003a089cd990000cc8006080bf5d0090c080020800283c0083c8018040a8c004608003a14fc98080140489880004080042d0094b080960781bc0042043ce0004404ab1803dec0f9d404f2081bd6f0004a880840800e750126b080701f875000240b26f8000c024db0003c08010c914a618800c08004a908007550049e10002dd4c3400100800e6b001c5c800203d708003a078fb4005c04b374002a080120d00d5b8801c0804513000fc0808a080024103e3648014,
  0x8006796392b08024082ec13000178801002572800ce081bbb700049c8018ca004c002278cc1800b0080298704cb88804c068e200020105ce0000c0801a690ffb48800408001d30474c080180c1d70003004a010002a0800419301b54800808000650800089045f75006c9b2ffc0018d6028c0012080946d00fe608016080052f49bd8c8032080119b003a108030681d700028080005308002bd035ca1008c02e978001c2323b004d40808095001008825808023f301561882100800e35056e98807a0801981003a04801c03d05c0056c82f40009c080327704b12880062ba174002a080ed6b00180880240fd420000493abd800060800623003fcc807808001a31c470c802c136a44000a1985d0007403f988000c028870003605cce4014e08040f900781880200805e8b0002a8800acd9254000e08017c91ca2188022093744000608153b90009a8802c,
  0x80e0d70047d4800603a138005e08008050197dc80c660a5c0007e081f5550000e4800c08069b500434480aaa490480018499208001008015f7136b18803e1cabcc0076080035b58b420805c022c580354a5f74002daa9f14c004a09fe72700000880be0200c401be9d16800036025d9c000c080169f009394807c080082353a564800e080a5f7000158800a066894000e0804847002bd8801606e1b400381aca5c0018561d0c001c0fce6400f22a63500022080036d028b0c8006080aee9003a80801e080015107331480060800287006f18802a0800c7703e6c480300673a400140800a1f008d0480c008018df003d24801c02745c0084085021500027c80120827ba70000788018080b0ed00031880f6150a2c056c037b34027a0803b8900a8308024080061f0728e880480818415000f78801e0810e4d001af4808a08002094afd18802434e1e00008,
  0x80378d001110801e0c32ac0002023290003a01b54c00125b10580014046e1000184e946000060813e1f0000dc80460431e800860334fc0012080c4f70044c8801c0800115319020801209930c00cc0801d950744cc80125b2c00008c08b602d000028804608007370502bc800208005f3a959b880160901f3300005485603d3754003a080ddcf0002b880320803f3700349c803408003c73bce8c809e084605d000070809a080ea8500488480f21cefc8015c33a5a0009c0800a572db668800a18d6bc007e0803dbb000738805a080058f0ff63c800e0800e1d2b4ea880c002d4d8000a20286c00080815b89001214804608031a9010f98803c1000011aaa4e0802a08008ad003534802603a240004c08f20800c60e43b400e60e0ed00322080017f08006f100ff8500141ee08c00820800f2502352080780800233007a1080146a8a78002e17f5d4002c,
  0x523e000f6080050300a77c802a080ecdd0001e080b608a19e900005c820a0807597007160833c0784b8027401af40004a0808e150025248004080026908002dd0148450014077e240016080006d08001192c4391000808003a90800443007dc1005a03b21c00840800049063c7c806c1da3ec00065337e000c40800dab2b8e28801803a4880018081e7af00037880cc80ee6000020808249002d4c8022084cf85000048803208134ff003ea4801608001910293888030053c8800b408003e53e5380801808000670a7190802672043401f23a3e20001084b100005408018df13a1488006205e3c000808077a7007304831e0806227002800800416e1c80056205ef400160802ae3012d20805c0387380004080189d0176a0802a15624c002a8bc78800060803109022f448024080590301aba4804208000ad017ca081260808a230008dc80740802c3503cc9482462d542001a2026fac0066,
  0x9b6a000300800047080e8080b408000d327a03880200807075000818803a03323400e0080095f006df4803a08288af000090801e08003971ac7fc80080ed4f4003a0801ead016a708024080689f00076880120807d1d008634800c080715100033c801a85f868003408003b9066ff081e008000e50df47080020800fb5001754802810b8f400564f24f0003c0800cfb13de18809009c00802c202493c011a080004305e2c080481c5030027e01cdbc001208016070050f0802a29d53c00a0094cec003e285b80003601b4b400961a1748000a5abf34002410a0ac007808010c143dcac800608256ab000a50802a08011c501248c801425975400886124140014b3ae5400880801a4d00285c803c0802f8300d224800e03cc8800220aeb34001e080177b002b6880380a1ad930000088010080a0f30014588006084df1b0000b480860803071005b708058,
  0x8000ef08005db011f010028084f29b0003308084034f0800500875bc300011880b863f5b803066a137c006613d1c0000e08005032f453c8012080299b041d8080300801d4b00b860803408000f103df0880120825769000b04802012199c003408014e7001c44847a08006ad3384488032097324005a02c1a000400800c5f2ed76080328720fc0018cd3544004019c5cc0002031d3800060813987001bbc80340805671000ad480420833245000210805c080086902f55880cc08032d1003a00803608453c004614a4f80048188148000c14aa2000020325940024077b6400181fed64001e0dbde8007205a8440222080998500b480805a083abc008a9932f8006caa2b2000280801a69009150805a08006d92a53648002af5638007803e528056a0e7c4c004c080011b080026905b17d000e563a200010080d559000fc08030,
  0x805eaf0124ac80b21155480030040b78006e664acc01200800ceb00b79480160801fb507e360807808005fb004a1080201c7f30004e0803275008b4c8462080005937f1b08094080144d0410288012058a04001a08026f50301708058080325d01992080060805dd7016dc48036080010f22f75880120f7a1c000c0810d63005034802a02ebd800b47f4370002407d9880030c46428001e08127790046a4801e039570001408348170001e880040c3360001e08086090001d4802a080141b0012f08090a10430009808000df038e0080b4082604b0000c8815c081d13d0014e08040071e20001e080d405001764806e0800dd500603880602c55b80064026dc0001e0800e6b29189480cc0800905005304816408001f7028fcc815a19cef0022e082860300059480022b2e90003a0800b6f00372c802416cf8c001e0800f530aa17880203633c80030c0a9a8003c,
  0x1aaf40172cf87a80080032588000404d88000022ef12c003a0801591000dc88098a7916800280804855020e0880680b67ceb000008807885b968008208032cb00338480d8080223106119483560b92b8004608000fb2b0c74801808000d312498c800808013d500b6bc80160800259479790803e0800c730b64c4801032aa8c0014080390100364c802801ce6c008c08000df11a4f4801c37ca340020086ac1f000104808a08014a1066d58801e628fb4008808268ff00015c807215382800b402b92002e4080fc590006c8801802eb28002e0c34bc00021001a800dc0801e49000870802016b55000e208080e100132c8110026f0c0046058b6000c674c58c00480e8a94000c080028702b9a4807e17c130002c08006fb0bdea880e208005090628448074085fc690000948018258f0400905f1ee40060d9d45c00d8,
  0x8191ad0018f08020081c019000250809a080132d0056ac802a08006df35c02880260da12c0114080202d00455c802208006410079b080721fc7c4003008361c04b03f177c016202593800e4080010d31c32081680801afb00153080a20801619000abc808628db000064080280702a888800e3372d40010080812f0002ac800208050830115a8803a042e7c001a0803a87025f10800609bc6c00d20ceea00048084fa050000d0807e08000fb7556cc803603d178003c0804f2d0004d0802808fb20003e0821ca10000a4804608006470410b88014080006108001bb264a710010080011502a7b08068080144504c0c0855808024cd02ad908070189d500036d7c1540006d474f80092080035f138f44800a08008052f5080804a080014b00c794800411ad2c010a0800443004210800408911f50000488042087bdc003c080e50700045c801808044ad001164801a038528001201ab3c006c,
  0x802069059720814a08026c9002bdc81f009ce04f00000c800c04b30c003602cce8008c080377f000c1083ca33fe7c000608000110d59308086080a207002834800405a5ac00200d53f4003c0535840052067bc0000808016d300b810801619dd0c0042080011b08001670b2801005009e42000220801e890cc7ec803808013eb00281c803c1496ec01bc0800af103a3348034a0371c00241c6ca4001408001010d297480220808b21001320805a1ab43402428cc2780366c61acc00c6080003b08002dd2c939102580800a8b009ce0801214dae400160800aab394b30800c024d68000608005bf0873cc801e13da9000320804e8502657c800a5dab1800900805b670083e8800208006172960cc8046080013d024ee88008471a28001605ebe400060801877000b4080900804ea1013320803008b31130000c0803c0800c91049e1880121a520c00020802fdb0048e08028,
  0x3f36e400c0080380b03ebbc806e086078000c080044950e1e080420785b40022a9dfe802c40800377065b5081880818eab001f00804c0801d530c5508800c0804289001410803e080377500272c80e42d37f4000a0803c170021d881321f8834002a0801c8d00b7c080140800fd90d25c88054080004928165080cc0802231070f88806664e664001808002bd02585c803602d590004c212088004e080009d0188dc80080800c3100a9c4805a08131290000c880b8080db250001f88194087ef07000020822608094a5000534805c08038c500134c800a080035b009df8800e08040eb0004e4800420a75c002408001c108004d50203350032105a88007c080003d080010f1bde01001808024bb00795080620b85ec0078026854008a08048e5033b488040080025794ed6880140800e59002f208048062f5000040801159434868801808001eb05b8188050080399101aed8801608003c702e3bc8140080059306490c8166080d0990004808050,
  0x4de2c00803701b4002e080076137c8c0800608fdcf700003c808c14fdd4004e0845f4f000200800a039c54000e080e09f0053908082080175d010efc82120802077000c3881d806f7c8001a081ec9b00058c802a08001cf01d770802a04039c003c080136702d4648022cdc86000603ea360012602fa240050080b9e700032c8028787254000608022b700a54880140800a99068ad08042040754000a08002dd00a1b88032080191505c4f4801c0804c61003d4480180802e9d02a57c80e4083d88500003c80e00500fc00240806caf020c24817a0809feb000e98817804be5800da0512ec00fc5660a4020e08015050338108206081aeb50001b48042044240001008034370398a0806e0809e950002bc801e08c16c700002880126cff1c000408002f900ab0c801e483de0008a080d8730062ac80484cfcec00060800dcd00fdb080aa90bc7400be0800eb70485a08066,
  0x8010a512d01880123b3c6c00a603a00800240477c00008086e56100017080243edda80046080037100660c80300802e9302787c804e0800f7f117ba0803c080293f005b68821c2395b00068d5b3200210080008308000b505f0c101026a048c001604d310001e0802d4901bb04800816088c0058080035b309e1c80f0c46b6c021e08003f54155288190254748000e049b140060080217d005dd4801c08017e10070148014086174006a080161300190880680800dbd125f6880040801ec710cfb0812c055158002a080dfc3000d148062080052703dd00809404729801a40801051083a9080200ae4f001d4026d68001805c2e8004e08e389f00001c802a531a1800220801b41004a04801814340c012808024050019e480106671340032080157d0032c0803c0827f9d0005d8819009b8c650000188134080010d0205c0825065ffa000180801f910038d0802a,
  0x800755258efc83720a259001861b292c004008006df090bac8024688efc000e0801d7b004f00807008088430054608008099830000408003b97deea8800c93b13000120aa8c8300000c802405846400480800e8f70a1fc8080088244500002c800a17916000244f8a38009e042ecc026a080002b1ee7b8804080101800c2379f0c014208007c30a9b0082a8029bd0001e08008272f7d9480282a6d2c000c2e17cc00120216d800300259f800140802f11003d6080400800f53007ce0800620ce1400980800ce30097f4809404f83c001e080017b00d8c0801a0802e7f0016c4807208004cd005d88802e080019900b304801e085011f00003080fed7f0a401720fff30022a0804f3f01b13c803008014450018ec801837a75c003c080028302493480460812337000b58817608d239b00002c80cc1b898402500804e5302c27480380800c9512b3e4801e,
  0x800a817f31648012316e6000da08000a70730248208087324008608799df0000708240036cb000400800da3030db08008080187f0026c0802808006c5003570801803324000f608000710220ec8032080012503601080ea1c13b400100800061049c1480b4251dcc001212d4d000060800f95140124801208001eb0096c080c60800ddb06956480320346700352cb7c6c014008ce02f00008c800c3a8904003a08005b30ca9e08018a22250003c030af8001e2379b40032080047f044d88802208002e3010ecc8024080c5c3000e0480ae0800b9303909080a40fb8b80048108208023e08018711a83ec81dc2ae08c0036080a5df000b48800c027e200022038dcc001e036c600032080074b00f59c801c07cbcc006041bc14005004b3c4000c08001c1afa9248030355384001e292d50001008000d31431f0806c01e5b80032,
  0x2d2fe400b208003ad1602008024091b48005a081468d000c84803c0801505024744806227051800460a7900d00000c813808001eb2bf6a4836033770402f4080013708001fd00e70d006c08018b31927a4802408000e50164c48032080653f007460803c08161d700045880845cf620003a06504c005c080da8d00017c800c082c7a30002ec808408d742f00002c803c1b8e94003a08efc8000244eab4000a02235000148331880022080efb300153c800606b4a800860800db70018dc80c40807663001e54856a086cfb30000f0813a0c3c4c00180371e4000a01abc8001e3c80c401386606fc001208014b7003b58803608001392c5374805015801401ce08001331b91c08022080616f000414803c07389c002c080106900328480122f4c98003608009431e7114808808012bf01d484805426766c0080722abc00e403da2c003a0800dc9544c088072,
  0x8002a108003370272a100607a0b200066a13cac007801fb9c00067700b8000608001a50ff7a4809003f1bc0048080538f00e664833202dd18011e05ef5c058a08173b10000b8800a439f5c005c0804f1900088c80041d64e4001e404178006ec9d69c00420800377008878803a0800a7f00474c801e0800dbd540f188002072e6c00280801a3f002e4480120800853189c90802a0a12ea500000c806e1aaee00010080013308001b105d481000809bcbd1000010803608016bd01076c8012080003d9ed9a0801e998b1c00f0803be402e60800043040638825a08005291df39c836008130eb002a8c800a0800dd30cabf08066025044004406f2cc014e0800035059b80801409eab1900000880281b67f8000c0802e0104b3308014080490d032cd880240a0780000c08015f7009c58801601d34c001e084372100030080380803bd70460f080160c0ffc003c07776c0044,
  0x872cc10000948024080071f2b52ec80240806b59003a8480a00800083a65414803c080b39b000564803c0817d73000ec4800205fbd001540b5cf800b408005090fd0e0801e0382ec00262dc8c800040644d00024080001708001390a9309003c08007f709c63087941437c800b4080629b000500802a080040924a30c801e1178f0002e08037c900770480540971e6f00000c80120809f9100025880123bf4e4001408011c3001dd4800a07ab680020080074f9d172880660db3ec0016080004f080005302ddb1003c6cb568002c01f2e00040071b200042caa37c00780b9a540036124680000c0809f530001f8803c080931f000c908054589e78005c081646b0005f0802a081e517000644801e0b6000000641afc400460801f1b004758808408012af001860800c08000ad01c3c8804808003a90045a8801e0804e5f0006e4801437d23400d0b009c40014080a41d0009d48016,
  0x2985b4001e08090e9003120800c080690d0008e880260818e1d00021480720801f7b17c55880120297d40054026e4c00582694240012080023901e8e8800c17c5200012080134505c814815c2646cc003e096090f000028801607086c002a080158f01dd1880a4080af270025c081740800dff0470188036080083f8db3ec801e080b24900025080420800a3d008fd4803a19120800200800d850011f8802207a0c4007808005950b4b64807808001b709213c81fa01ebe004c2190954001602af30001e22770c002a080413f000420802a0800d8b2491d4802c0800233052294808e08005f30134e8800e0812d19001f1c805402353400040800eef0174cc802408000d3025194801e0801ea100cb2880360801a2103ec64801e23ca60009608001390f3e4c80080800199025c2481f6333168003e097364001c0803ba7000f9c80020800745002c0080120ea80c00be08062d5003ea08056,
  0x80099b091d78804608030fb000d1482d004721401f205ce9800500809241007a48807008002f508009eb004f69008c676a00003a080019108001d30a4b5d005008713d5000034804808011a7036ae4804c0cae540032080015bace5e080640802cdb001428800c08006b9011b808062081c9d9000dac800c4a0444001c6242c400680800fad0011fc803a080202700a3c8800808060cd00c5f8805a0801bbf00597480300395a4002a0814cd1000b9080b80841aad000540858245b6c4007e080038f003fc0811a02579401380800eb1011a548056080013702f7b0801c10b858002c08ff06b0000208082080d7b30002dc800224318800a80802c3900f95880c4033780004a0801afb000e5c800c08008c3140d14801e0805dfd01032880100800a7f00ebc880300800515003498800e02e724001208000bf019c5880821151340098bef24c006608021e5000ad880ba9b7bfc004025647c029c40508c0448,
  0x80549d0002ac80c2080390103eed881a2080189d0b3574802008008410171ac802a0801039007ca0806a18009c00628c6fd804b6080037700b3b4814407823c00780807e73000ff4806a478b90006208023f3007024801006eebc0006154b6000ba080221b000a8c800c080040900c1448002079fd00018a767e00010080009591fec0808a082a2f3000b34803003e10c002a22f6f800629656a400b208087710042f080680802405013d0081d4117b7803ca63522c00180809d3d002b2c802c08f01df00001c804217e8580022083c97d00006c80960800b29001b7880200fbb5802160801aab0040cc800a080002b097e18804a08007eb08d09480720801de100eff08016080065bbb401c8030082f4e300020480b00365a401060800a39089058801e080102112e10c804e08008cb0031808014159778001008008ef0fb6288018210fd800421e5bec0006bb89d80068,
  0x80035b10ac7880180800c9500302880645cf0a00006080d4b10011ac805408001c100a89c805a08000c11edf68804808021a1000c18801202dfe4000cd56294006008021e503b1b4806808067e5003f6480cc0896440010080835d001c8c800e08006f700f5a88046080003b341a9c802008080f5000244803a081a57f0002b880180800469004c388002083789100004c80c408000d301d22c80021152e8000a4c7244002a0808ba300036080ce080058131d33c80ca4d6fd006fe080032b1cdbac8012094750003626efb4009a09330f1000030803606af14007408a2f5500007c8054080478702467c8016080007f08000b5cac609000e2bd3cc00463115e0004208004eb1bb76c800e3eae0000420a3c240022083e1e50001088014065dd0006a2ed2d40008082359700037c8030141dc400700914d4f0000248020175834000a084e27100013880380809bf900179880304262a80046,
  0x80089b3331f881922e0fa4026c08063d900b1bc803003890c00060248e000be072dec00420804be90005a0800c32e0980066027b4c0044116c5400b208018a706e91080c60c432c0098068aec007208038e3013550801080e350002c27d8e8001c0804e190009c08416096b9c02680abb64006208001a57af3808028080187f00dcb0805c0810c1f001d68801cc864c000060802fd107e99c8060080010f224e2c80089e7f7c00d204b74000dc0800c9d003288803002857800145ef880000403e028009c0801b4f000b40815808003372a383080360800da30011cc8006080563301f49880b80803455020fb8800608059ed01125c80620800cb960090880465ffb1400120808c8900868880fe26ee740040081224d0002ac810a08001910320f882220800a1343f81480a80803cc700157480e82295fc0050080008340bd0c80ee2a9cd80230,
  0x288a8000806a1080018054c08001c59ded000200800a6f0ae3b080180940a0004208009ef009554801008001f300acbc801e5391c0004a08026c3000d24807e08011a70149b08106080013908f2a4807a157cd001300800c9517b890811c0c65a8003408004690058b0800808340d90000e080424f37bc0048cc74140028050d8400300807bef004b9c85ae0813f6d00070080882ed73000140800ce5263788802a08011a10b5cac80040803fbf0244bc8030039a1400304ccfd4000201d9d8005a01b85c0012067610001e02fa1c001c08abb45000024803802cbfc010c0782340044081814300080c8142080283d0023e881be08106c900056c80340800cc761650c8002080091d00c860802a0803121001474802e01b03000181d9d000042219a4400141f034c00900800593a31bcc80880619a4009e080043f005a688190,
  0x80698900d4b480360245d80096080374502d74c802808003df00e28c80066bd7b0001a080402501249480462094f0001408007790020a8804018ea1801942564200004080235101c1b8801a080524500182c800c081e6d90001f480700803b110031d480660801475114d2080e408029ed0010c880203fb4b800c60c2bdd1000004801e08000ef402d70833c6b7448000a08217c0446225c980004094ac3b000030800c1e9b2800123150cc001a084b8000b8080102559fc108032097f87900001c8034081d2430003fc803008057d10016d4801e0801c2707594880320802a2f00a4bc809a0801e130017d08020043f900004080019900aa5880140f452000720801a0506768480460883c0500015080500454f0002e08004cf0f4794802a080011b20256080203c482000302579c000a21266ec0190094e24026a0802291001d88802c080071301a2908042080a3870009ec8052,
  0x43a0c004601f170005a0800859001c2c801217b27800200800d8d190b5880580a99080078080144d0198a880443e6110003a0d110c009814c15c0012093b2ff00003880520847dc10000b480540f9624002408007b56fd2cc80b6080f4bd00056882580804be300477882463483ec003a081a43d0000a8803e0821d3f000614806a080474d0031388068b1674800121c2d04004c080098911c28c805408009ef01e75c81700802d650276dc8070080a4cb000fcc804e08000470beed880a408012bf059d508040080129741b9b0809c08131ed003888804208121eb00030c806e35b9e8000c1be74001980806bdb000f50800a1319c4000205f888000608001df00aebc801e01ee50002e080035b481f74801e0801073000ee880060800a9f011a6c8084035d84045808004eb00df4c83280804855026b4480600838c4100009c805a080bbed0014708042080338301e6e480060800871008e80800e,
  0x8a9da70000a8800e040ef4005e082705900006080080800283024ef0801c442d58007a31f90c0004080443f00b364806208080db0001d880102c5f980006087bd0300002480120818181000a6880240800cf100120080783ef7f00014112af80016b32284002a0800815576ee8808a0802359001e3c8054080048b7e654c815208410150004e8801c01ae50001e44433c00620805afd0030b08046080011b080028107413d0006080006108000c733b0e9002c08003290491e08060080179b0053e080ba08004c7013664800408005b304260c804e2b4628008a085f02f00003c804a08013430026608270216e8003e204689c0032c4d2e8001c080f3af0005a0801e08003d70800463005ba5007a0d4b90003a4cdde40014241b34001c082a185000bc480964107f000a40255e8010c4ab050021e0812d73000364803097b1ac001c0274bc000e080134f00d0a0801614f3dc008c,
  0x165b5c003a08013d522bae0800c0821da500007880f0080001d0de198808c080bde300023080480803127002a40807e04cf94002a080015100dbb080160bce8c007a37c2d001c008051df00e4f082283e8e00001a0801693000f64814808033730031448162486108012e080163d0dc8c4810808faf8100002c80160808d79006720801808001e700a3b0801e7c21d4000808038cf00230c801e0b65e80136080cdf100258c81160b49b0003c096cf8000a080610f000834802a080006d02c3708002045f1c004208026d500098880540802d07007780801008007552d10e0801e086095b00029480b69d17b8002a1ea274006c0479a400460802eb7053d00804e04f86c04821a44a0002e08000c5a5111c80480800737b29af4803226b630001008007c9c5fcd0800e047c8c006c1cb614001c0802e6f004794807a6f991002760800b1b16b46c82a6082a9bf000cc88010,
  0x80184308a62480489c761400743d645c00600800d8b1801ac8022080023b009e408018492cf0008a080002908004cd0e4f85001467442c00189d17d40036104998033612a46c028808004a914dab480420567b80024080808d008c5080160800eb901e51c80120804327000960800c0801bd7001ae8800c0813a570014d0803610074c00661315c8004808002b308002f90381d9002a080089f00c66c806c03fb64005a5cddc800a808000d31a9028806802f3080006080013308001611858e5004008664ed000024808c0800aab02ba54805a08052eb000e9081082fb54000ac0800185080028100bdd905cc080a05700b6b0806c0b3d38012a28f17c008c11be4400164cf3e0002a080016108003d701c2cd001e080571f0003f08012080060d08006a1004e55001a01f5580034080055708005ab006451000c08007cf05023880380cb2a8001808356d10004788070033fd8006c0e7c6000083e0990001e,
  0xc09ac001865dbd04002e0800043095808800c12aa4000480819051000150801e0816d2f0001ec8038207d9401bc5ba51c00060cf080001612324c001e9b4d980038080193107383880100800455299688801a080024110340c803a0328e0003c08069a300274880781eb148009c08039dd006b408056080310303c8fc83ea080045d17c6c080f601a6ec006a08001b153580080600800083023dc0801e0803a630128f48068054974000a080350900a9e0806c08002d7c124088024080098502c7008018080079d015030802406fb8800723a782c00065e681800380800d8101ce9880760801a4d00b604803e0803eff0004c081fc0800d87003b28817001e1180016080463900e4cc801a41b5080036080204d013f7c808e080243d03150080d2080044f009da4804e0800175058a40808002ef4002dc083177d000248802e08443b700008480de036510003e03ddcc001c,
  0x80732b0030a08082080078b836e44810a020e18000a037884000e7ecd58001e080028147cdec800608074b9001630802208002ab293724800e259750004c0805b0f00e0e8806c157bc0033c08003d708006c5005209020c0801cb509511080a6110bd400c2080ee4f000f208018085b5170000d0801e080195b03c18480100800ce51791b4801a080038f01b9e0802208005db00360c81080270e4005c0800905019a14801232e490000a0800e1d0048fc80780238ec03260800071027fa080100802069007800803608002cf00e7fc802605e04800a80801e2b0008988094080548f00201080b4085876b00004880200810cd500066880dc08000b5999f308026080ad5d0020fc800cbb8e9c004eb40490000c0800481013268801e08000e53776d481da6b0fc8003a02fc04001457793c003a0800167031308800c08de40003c080035f00dd28801a0802b4f031ebc82e00804d51011ff4819a08025310015a080f0,
  0xa80c4001008013d9002de4800e135140002e1c4ed40066019fc8008c0800e1700c80082b608056230163ec802c080072700c11c8016035bb0009623e3bc000208287750002e080160a857c00421cbab00020605ed001fc08023c5052b48816206b07c02b2b307f0009c48e1a80012450aa40032080a0d9000490800c0800ab5451ac8800c3a2f20000601d5ac0042080c9eb002b30809a080259701bcb4800e44f00000a808010e70162108160081778900063081c808067130158a080ba757d7c006208005f300e788803c203b10002a08007c3be7fb4802410205c001e0803f5f019d48806c61540000068635cc002208004195e5e1080200311500072081f09300022c800a08046b100235880721b3cfc008c092bf400660859d4d000050838208018d705a84c80b408009f5049224800c082736d00012c802c086f68900005c805a,
  0x8003290800397017689004a080cc2b00328480460583c805a808001f708002b30092a9001e0820cc300151c84262ace30000402a618002008008f5009cb8801c68a450005a04182c0054080036d03af2c8056264608000c080434f003e3080040806b9f000c488072080071f004cec800e4e9448000a08006ad0640ec800608005e7055e488006c2799c001a08002a100683880b210000532106b4802008010392f9dec816807ea54001c08017c900a944809608000e98f3cd0801a0801d8700108480100800815116f3480121bff48000c081a2eb0010e08036029d840026080e6b70004e8801e080927500b6fc8058bd8bd4000e080010705b4e0805a08001df02d28c800a0800a8100337880420dbeac005408030e50006fc807e08001a500e01081940800cb50013e8813005860800783043f8012e60aa54026a080011502e718800c08003e500947080b808001a3080048b009841004208000e3c2f04c801810dc1c0008,
  0x1f97c0002a16aa2c00364475800060037ac000060808df70018ec80ae01a7380006080e40b00017c80640800259036f9c80260801c45007ee88064080028d01d8508032068b040028ce2254000e1cc9a00030080099b1471c0807008021f500c1e08020080429d03ef6080400803347006120800e0801e8901306480d807c444000c0225ec040008016ed001344801812ffe400788dcbac00900803d9d04b1ec803c08015913018cc804e088068005c080033b0304908156022afc039c080184d08822c80360800ddb001ba0800a05d60c001a5a79a80042224a1c0028080c203000bac80064e6858000e187654002804677c001ac37c880030054748000a08007b5063bf4801e08001a50790c8800608007d301ddb4801206aae8008a262e9c0002b757e0008808008e1d49a3080140806a93002a688016080052f0035ac805a,
  0x8025e105703080141ec0f80004854d60001a59cbe4000a08010bb00a938803c0805cdd00aaa080140801ac900381880580c18a8014ca7c6f0004e39031c000a0802bfd003cc0802a896c64001e553e30005c0805c39012cb8805808000bf08003cb08ed2901bc054ff0000802fcc000e2021594039c01bb1c00500804a5d000464800c09d4b400100801ec700a97480aa08020ed06911880a839af280010c385f8000e41c49400240775b4006c39b8c400760a488002c40800503026ce88090080e8ed0001088030085d125000168800e08015bb15fe9c8004080003508001330cecc5000e0800071080036d0632d9001c08001157d6400802608006070054d4804801b9a400640a51a40020080144d000ddc80484a6cec00a6068c40009e1ec6640072080f8a1000760801008001251ce600806e205e1c002408000e903100c80300800a39001f24801e,
  0x777e5000cc08a44d70000388036080640100e4bc801608001f30288c0802a091d04000815e08c0054080028700755c802e0f0ac800f808039ef03f26881082928c800c40801ce1020f7080560801b2300147480ba08001b1020cb08148080455500bbe081e0080c3d10002a0800e08018b3015604803401a364004208000e308001390ca3c901a4081756d0011d08078469920004a04fd24001c60468c00260804e19001b58805408007610179208028c153f0001495e2080076068304003008002ef023e748050094d3eb00001480300801583049984836a08023f300b6e880080804f91001bf8803008004ff011228801808005ad03c778802455af60000a08079390022a480b608009430424a0802a026554003c0c2d14008208026cb0009f08026080017f01f34c803408192bb0001bc809c0bbbb4005605442802d4081f547000270803808a0e19000020806408053e90003a88012080066500957c8012,
  0x8001370d8c2081e40800397039048804a0804c15007d74803408023d50c1fd4803e0437e0000c08007ed0045c8800651deac001601d490001408006fd1b5f688066052384000a082387b000e28806009bc58004408019490077c0800a08000537fd5448002356d58014808008e90396a8800c08003a9102c00808408039eb000648806628d514010801b8c404aa0809cf1001908804408006df04f4c0806608008cb00677c8006080018505b1388004080007f01c0e080120806d3101af04800808029e901132c801e08340ff0000708036080ddab00014c817e2c2c6802e23e0604001a21a130002a23fa14001808005e7007fc4805a956b780024037ff0000408040eb00b598804e08001670800745014ae500140c05b81000004801e210628003a0807dbd00189c80aa0800d81013c40809a08006ad029ab4822a6fd6e8019c4d2380002a8888c400080812ff5000e24803c2484d4005a,
  0x3d2f1c00100432b40084080099b15adc4c00208008691a730880644f2510003e02b2940004047bd40002313508004e08020270076f4802220d7c80008342f8800840830bb300035080640802a6d0bfd488002080e995003364805418ee34000c4460ec00360862e2d000128803605b10c0066019fa000dc08006ad0084a881f408004ff054ec081e408019150c5fb884e20800d79033304801e0800191431f68801c082f38f0000c080bc798178000412a1400050091a36700002080360803e050029ec804001e05400322842d0004808008f5099040801e080f0d300029c80040800f6b013104801408064c9001dfc800c3ee6e40012080146f00153880040af6500006a2d14c005005a77c0028080227300455480144826e40016104640000208000ef0113a4807e0800b5d831a40800410b498008c54832002320577bc048e,
  0x80013d0756ac805e083f7f1000210801e083385f0008dc8162077610000c08000e5080010101cae90020074c68002a0a040c0006080a2c50033b8805404da700046080568f013d04805a1921b0003008000b5080044f03ff3101040adedb300000881ec080026b05089083fc1f17980028080015d012f18805475e7600032080151100e6a4802208121a50008b880380805ced00c4d8801008028df000b88800e118694001e080018d7074508022080052f02a144800c11a3e400540453540006080d1770006c0804210b42c000833e054000448b75400020816b9b001760807c080637f018dc8806610000495ff514803c08b61400680990a400400800b470074c48032082c61d0001d080ac080253d000ca8814408f550053008086a700e270802e08008f5021b64801408412c30002d48028080061f025aac805a080a98500d0388042080259d030dd4801a2c015000163daea4001e585ac80122,
  0x369b680040080268f0021a880200809031008db88036588a1c005a06be4800ee09951c04164ea3a0004008001d302cbe08030080052f3a944080860a327c007808026290022fc82100e1404001c08023f90a0e2480480da8ec0044080a56d000604801c2edd3c003e1ab4e000041a917800180802f57004bd8808c050d10003c06ff0800223961a4011a02fe20000e0809f7d00034c806415c77400061321500060080013d08001bb0267f100c608629f50001d4801a0808047000dd080300826d530000b080c603e7740030056eac0070aa6964005a08006b900ab908062140c14016e064670031e02dbe401d4080055783e3fc801c6b09940018080374f005874802401a64c002a044b3800bc0800d8b0022d0801602711400482ffe440032100001f33d6d080460ef46c00422947e0007a,
  0x28573c004c01c07400780336fc004e0782a0012e0c96dc022c0897c0f00003c805ccf3374002e080474b00328880c008000531146a8802a0800ac120030480c8045644021058288401c00a2aa401d6080083f0029a8801608696290000b4803203b5d80052081757300009c80080354bc001e10c2c80004080045500e5e0801e0800aa93870b4803827c4b40004059b74001409c5440058080035904e9fc806208000c7019a50801c0ab468001814f3b8006e080074f007ec4845c0263d402c2080031d61b3f080503bbf90003c050e78001e080177b00566c801c31353c003e081ab810015e8806a09ea840036c05e38002608a65cb00004c801208c282700002880583661c800503884a8015a0803f3d024204803208002233655f080040308e8002003c5c8001c080d4950018f0805a6cea54001a,
  0x8017b91b9a10800a0401ac0042080217d00427880240802e3f026f70800c098088000c021a8000380faff0001608ca51d000024801a07a0b00118080017b012d80816a0803ab7023834823e08001cf042b10827c60b148004402e0d000720e8b44001c0aedbc002008001eb28d1ac806451d6ec00020808777005ba880302659180046022404005051acb4000c02e8bc007c0842b5100006c801e0803bad000e70803e08b3cad00006480220d9dd0001eb1e4cc00420801ab100159080f208033a100219480a00807381001314837a01fad800a0167b38000c82c2c0000e35b4a400720226c000060801db303e08c803608c55f7000068803a21a944009e084da470001d8837c08008831103a0805c080931f000c38808408005ab0054a08010080032908003b3004ec1005047446000163c6f8400089a7a04001c0800905bdc8348014,
  0xab354c0122051568002a0657c4005a0886100060046d9001aa8a0b8c00580200c4004e080025f00ba90808a0860c1700009c8054080006708000c5027235012e0b68d8005a0800409143ecc83820265e0000808513df0000508016080030108004eb00a3ed00243b2944002c1f936c00a608001398a83288218024038003051a2f800161210a4000e080047f0800529007821002208001b7032844803001be7c002a138f78000808007573154e8800a9183cc004a05d350007208d27cf000034805208003fb1de278803c020670001e0800df32a0d1480aaa717a001360800ed100c864814c0b6354016808996c700007c82be279410005e09ee87500000c805c0800dab031d6c8016083bdbf0000908066043914001e0804771002fb880600800959018fd8806659ab0400065b54b000487919400002085b55f0000d482be08040df0014c08018,
  0x80510700770c801e080dc6f00026880100801f010da2388038080071f3c29d880be0800b4718012c80541004ac002a7911c0005008065930042e0802211d2ac00060b2e30000c081ca800664f974c0030024f240062080017500b5188052080f865004fd4800606dfc8000c08000fb4209008036082d33100054c804a050c00001008018371e7860801a06fe3c000408001d30cf32480122c8c8000660803635010cbc8030023bd401ac08009f700701c800408001c90101648038080073707fc4c80220801e8f0087c0805a097570b00000c8036209e2000a42265f8008e1f893c01868b4c70031a080a0b7001cb4806a0800b6557c6a880300800dab0059b88006391e8401aa0289680008233ba80012080125f0073b4804602e1580002059b3400301267cc0012083e5610000e080040bfbc800e60801e2f005414803c094e4c001c,
  0x80095f004fb080320802f810082dc804e0800d871cf090804246eb2c00dc08010c1005bec80740929c4300001480040802a9d0011dc801208003df171000807e0b88b4003e081b4ff000b68800a0845f59000384801e080413302b45880180801d8702d8b8800e080a6030085f48006080038f62cb60807c105b8800140b15c0007e0802803000ee4807c01d4b400140800283052a248022181ce0001e65169c003e08080c90009b884fc080079d1edc50817a0ebc8c0020755cec000c08002dd043ff4802a5e115000040800779006cd8801808000833a9158803c6d5ae0002608004ebc00094805208001cd0af8f0805c0803ee100060880120800935d54f84800a08004a94d0b80800609707e900000c8084baf054001e080023b0800287035071002a0f8d9c003c2c517c0032080dca9001f0080a0080b25b0027c08026080236303451c8148080402b0021e4805608002590071188012a06a3c01ec20cf14051c,
  0x800f4d0026a080240806ee30007f8806e08031c3001d74803408592f100009c8056084d00f000038805e0800185080051b00eb2d009e080016f00c710805e095c01300000c805686cb5800660afb1c004201dba8003c080177b048100803c08000a3026848813c08001c90242d0805408004a301e4f8800209775c0012081460f0031c0803611854400c008024f700be3480b80801da5029f1c823a080135700da1082ee58c9a400e0080399505539c802808043a501383c806e0dbe3800780800061048c5880460801c1902a45c803c044064001208001f3439d10802ad39194008008241e1000424804e3a7360003c08013870280a880185bdc48007608017cb0a7e2c8014080e2af000154808208014b70a8660804e1c092c005c449f6c003050441c016001db8c011008959f50000d480fc0800b9b41d62c84ea80988000383304d00010080085f0b64f080ea08008236ef964802001b5440046,
  0x80044f00873081a408003a10087d881aa0808c81013fd4800608005f34d91a880020c9a3c001003279c007a080560b001a90808208017e100567c809004620c0018080166d222da480500439b4001e084f20002a0800481431c1480529b68f800024f52e40006080010d0bd62880305d3e48002440979000040801b3b000b5880f20db31c00348ed21405ba082b4ab00005880fc08005ab00569081860805a3b02c59c806c080004708000a70e09150006074200002e08000a3021b4c802005287c004c0807d77000264800608007eb004bc080360812cdf0001bc800605995800540801a2300f4e080f608011a1004b8480080801475003b6c80fc0801f01001994800a0800be10283c880ba080b01b0005dc801e080501b000438803008098a7000be881d0080085faaa42880760801b0501334480963cb6d0042c0a9248004201a67c002641c048007e44dd0400460821b390008a08060,
  0x8008230162e8802e081ee4d00060c8014082ef40010080009708000df1b96e50018088a793000084810a080052f0048d082e2034034002208026ef0212b88048daa978003675146400380801cb714969c801229310800ee08219a100012c802a080e1cb00748880a208002bd0065c48008100010f02434482c202b1700048080078b003fc0801408031430287f8808456e2b0000a08412db0002c4804e08000b54d4360802003f9e0000c080075500a8c8807c0800071025a70800c137b0801040805da9003a70820a083d25300059c80820817e390004988096080292300188480308ccea400083d8724004208006fb00e8b8805401e67001ea08001bb080063d00dfa5006008127070000e4800e080139d009fe08088080891b0003f0800e080ab0b00016c803601ac78003a0800287039864801e0800fe902d61880a2080195b005e4480140800989189cec800cd4959c007e08014a104d0a880fc0cfc20010e032a34015a,
  0x80002b08001750bfa6100684debb000a2080110b00556481d80350040008080017500f6a480340a07f4004e9e6628002a4e1f2c008026c5dc007c080ab050007ec83323caee800760800295080033500d8550066849a20001a0801a110736ac8036080041965f8008060080337f05bfc0800608019ed12e18c80360801a5105112880960860d5d0001348028080e7e900215480660800dfd0025808048be0ef0004e210714004e08002ab0a141880c808030670004b8800a0802e370a164c801808005e7099fb480240830e650007a4808c40933c037603b05801220812adf0002a4801e8a57b80030081831f001318800a080044502c07c803c0d2f84003208262a90001a880ee080023904662c805ca4e22c00460802a25010fc880060d45ec000e74828000064b1da4005a080030117efc08064097bb7700001881c407ad5000481409e00024080f2650022a880ba08009ef151fcc8126,
  0x38c080003a08001f708004b100b1e5003208015bb004c1880042397600030080599f0264c08008080bd4100181080707fb270001e08082b100219c814a0800043080009504ae81001e2f931c00929730a00016080496d01f91481580849a8700029c8022080018501aa00803208046d30003bc805ac903080052080013d11cb1482c408015f701b69c81944a366c00240667ac007808003f5005e1c801ebe80e00024080364f07a528802e08003e504716c8084095c7e700000c80628c4bf001ea0802479042b94805408000b505bbfc8008156ba4008e08003cb585348800808001912fd1e8802e080254300cad480141cceac000408050ef001d34807e3a0590001a0b8ca3b00000480d0080092512a47c81640a98340264091696900001481c01b0fcc003201d878000604a74c007c0800be1011a2480a205d660005007c240009008003b90287208018081c30300077080100443d00078,
  0x8001a5ada8ac810a0299e0001e07a3ec00242b1ac4023a08c668027604656401a808069650021b4800608006412254208044db58e8008e08008f51b1b9c81160eebd00124172cf8003c01c2f000480802a89003d8080447efce8008e0804c1b00033c805a285fa8003e044ecc001208018671c254880765e1f64005405a2dc000e141da800461ecf540014aaac4c005a08061e1002ab08022058104001e203490027215b3ec00fa089668900001880b608189dd00017c801c08004c7004a94810808007f7001f14809e08021af00f3e880f408001cf18d2c0802408000a701c818802a5983ec001e080160700448880388c9bd80072080046309e984811a080010d1085e080d82bf750007808019ab1c5ac081ae06291c00209775f4006a08002a1be7370800e0800ddb03266c804608000d31f06988140078b380294,
  0x8001b708005990093e1001c04cfc8001208e1b0f00003c8078080193100ec7c803208002510228d0806c1b00e800520d427400ae027e58011c0801145003e6084aa5768440030081f59b00134c803c12ea4400302e2ca4002e0800c830033488018080074501bd3880d408004b106b2608184080090524f288802c01c5800024190f1800b8083d9e7000048802008037f700f7e88004080115905bf808020080037701e640805e08039230009fc80260800cb3044b4880dc085bcc90001808092576a9c00160802239014cd080b60801edd00542c803a5d97b0003608018c110464c8006083f3a7000258802a0bc4cc000804df44005a0800e2700f8c081f6080279b00612c812008009f7001b6c80b6080187100117881200804451007148809a126d2c0006067728000e08002ef7bda8480881e7b0c008a0800a850c9138807e01abec0108080c2a70024e48036c96ed000560804f3f00635c8028,
  0x1dd08009406489000840800139080028303d42900360803be304e1bc8024080e171004164812601c218001a0809e5100b02c80041459bc00420b58d800020804f25000544807093ba6c0026080260f006b68803c080fa0700574080460855751000084805603507800886f103801160801d0900289481cc080460902b5cc80920800dd552a4b0819e368f0c001c291ef400121385e8009008005ab075a9880f808006c502a008848a0800761036fcc801e08017e104df288002115b640024082f2b100008c8018818cd4003c107a4400100805c87006e64801e080109d0126d88036080283d01107c8036080ec5100501080382d5980003c0b5bc8001c0802beb0055b080bcc81608026e03461400743fc6ac002808404590001748006080a855000198800e080067f01de3c80704378bc00e64783d0008e08055fd0233dc800c70b474000e157fa00060,
  0x80014b04e340803c20f738006c989e10005208004a901d6648036080e767000360808c08000831518588022081c27f0006fc8032c58de0011a01c3540126668860011e07af940026023ff8004c08000ad19cb008006081ed630000b4805c1125f400063fdfd000c408006110104e880ae04f56c04c440885c00ac08006a100f21c806c13212c005408011fb01cadc8012455f88002c04067000240d914800901573e800940822a6b0004e0801a091664001e0801d63016b108016080089f41a99c801208001d302f2e080aa2ae8940150137b4c0006080085900dca0800a080005308ec74800e0be07000120f94c4008407568c025e167858038408008e1028a008154054b28000ecb461c0046082630300015080300977d0002a0802ddf008ab48032026288000a01c98c0024081f9c0032,
  0x12aa1801080800e3b093a8880960818fdf00052c800a15985800740814bb7000170802208018e508eefc80383a587400160800a61008610808a08005c9ca47e480720801e2f0674b8834e5b649400720850fab0000a880121263e40014080015108002510c06ad00041ab08c00ba05d39000300800313036f30802001dab0001242ccc40036933b00005808015f703ac5081261f94640042080229f10ba80814a83a6e4027608000e30ca800808c03b7b8004e084437d000254801e0801cb70a6210800a06636c001a0819cc30001888012044ec4000c0866013000124801e07451000880800059050640802a286ac401680b715c03de08353d50001208084080010f2191f8800808215f50000888042750a2400040812a0f002de48026146d1000180e824000c608ca2c011a08006b924d280802808002cf06a11080140804255001d788022080089b00adf48002,
  0x797180012080363100049480100d2a5c005a080c18b00048080f01034a0005410c308005a0287dc003e0db478004c0800329169d10810255d79c00180800a9f01dfdc80149193cc000c080f1070006ec80240cb0d4001808003010b79348042080bbb1001540808a08061f100052480f40809cfd00048c802008484b50000a481847d0b5c01e60ccb10002c080156500758880d205483c00160268c8006e28370c00a808f1bc00a20b26b801a20805a1300216c803865963c000a080438b0008d0802074b0d0004801f880005215c8ac00440800dff1a081c80340807d0300be5c8320c0c34c0010037e240012368838002a26f304004e08022bd0019388066080041b01e474806e08000b5013d30803408030fb0004c880320800c413b2ce4803090f1dc00301640bc000a0813c930009f081883f0ca0024c,
  0x80043f080044f00c259005a08016d914aa7480c208d4cd7000020801e166e74002808049e1000504807807aacc004e4c9398001e035124005cd2334c00481b1fcc002e0882f8d000168800c0800233008910800261d41c000a19d028003803aef8008208139d500201c80ae04fe7802840808a0036c080025f141688800408006110096c0809008000970c072080260bbcc400a80801025007c64809a08002dd2e047080a20423540024080046900335480200659bc016e033e380084345620000402143800124a0184002631d468002208008ad0543248096080013915a4e8800885b0e8000a4dd7d40006080092b03f618801a09646c0046080002f06efb8804a080015d145694808208059f5007470801ea3211400b6086b3750002088262080056500cd14854608030ef00c288801411daf0007008045f503da1080380a8f400024,
  0x376c8009e21ac3c0066b8efb0018c080de4d0013588034080184304371080443affb8005e081b30d00039c80300800269080052f00632500120806539005fe880560800af302f6a481f00804b13000474820c0f00c40004080002f064c14806608000e59a94d08018080803f00f180805427649800022c5f9c0046080006d0febc8802c080bc410006708094aad858006002392802a2be820c00160801b410ee0688026081cafb00145c800a037068004408090370040108082678b94005a0802afb0375788018087b4870000d8803608006a317f5a4811c350f6c009436e28c00120807a690003a8800208005b301129c80960caaf800c0081742f002a288006080038b207ee4801608000fb18867080684f35a0007e0da4940096826c48010e2c160403960bb1b000c445e6b80006080048b01bd14807208022910139f880da080033d08004bd01092500c40800aed06e9f480d2,
  0x80003d0bf1b480321b85d80010084cf39000288800e08027af06dda4802a0803865015538803607f54c0072080024b01b848806c080010d565c708136080028700a9ec824808009fd01333c81c246907001bc0800e5d02ecb880a208006fb008494800c080361100081480602c904400280de09c000c085a78100012c802a080010d57c000806008005290d2e40800e0275fc000a080df5b0009f080060802719026db480a201e3c0008a0f45fc006e080e0d50013f0804221a31c001209e680f00000880d07e29580026081045d000a7c802e95ec2000aa081f10900031c825c174b4c00aa081da9d00058080240ea058002837594801265fbd0400067ae650005606df24001c0dcf44009608003d106c78081504fd2e002a23a776400240868b3f000194803008134bf0006bc8024044abc001e08004550093708034513768002c08353fb000110801c,
  0x804c33000edc842809b1dc000620fa28004608007ed00450c801a01c378003608002ab0176d4800a0811a3d0000d88024080285b000cf08014080015d00dbb88012047b0400280808911013d34800c080413301ed74806208034ff000b48800a080010105091c8174b6cf7c0014d18444005a0808acd000800803008006839f086080b2196914040a0800c89004f78804602d4bc00080803983001e1c8006121a80003c0369b8001008006410a6008802c2218f000340823035000168802a034194007405006c028254dfa8009a07935c00320800a75002bd080280800161080024b069c010086080059502b654800c03190c00180800ffd0050548022082170d0007c880425f47d4028408001c1017204801e3167e0001ea05a0c0036081b9830008c8803c0d9880007e0807a0500052c80dc095493100000c80964060200084080c81100025880de1f0f8c0078,
  0x19324000be0802d3b0064ec80843d35e40164080139d019834822617437801f80cd1e802061ec7b400881ae8e400860800c5b052ed0801c50a078001e08000830800295046f8d002604c850000c080574700a988801e96049c004838ecb400161c3ec0003c0801c810204a88074080061f004e208046084f62b00003c806e080127d012ae8801c55dc40007a080690d00094c80845d8b64006c080017b00aa8c821c08166a50001cc804e049718001008000592698688032080af2700243480880274d4006247ce40000a08001071e258c8014080125f1382b480b4287114004802c90c00f008003970e30e4822e0800dd30ad4b080280800d8b052e0080022f650c0052b7f558001e08023450beaf4802a2a1e48003008000438f9e38801a08228c70008cc807c01b414001e080038f035100801e080580d000aec809604363800662634cc00cc,
  0x126240004808065b900039080205eb850040e0d5ac400be08016bd067248801a0af274004c082c9ad00057c801eda067000324de6b400180c35e4007803f02c017e08003b9019050801e0813e97002724800e081e4610006e880180c9308002208126890001748014b17c6c00060875d51000170806408043570003d8807a95bb04000a0f1680004e337b3c000c0871a4001208007c3071088800c0800b99002c1080440801675190178808e08021fb0605f480260865dd70000e0808e14ee8400500812e05002864829e082af5900007881d4080c197000600800c940728000e080098f001f6480360234200052080059388b51c81bc0730bc01f40802f270105c4805e080229d00f120804a0800fa1027ae4806015dbbc0036098560006a3e253c0018022eb4007408bb2590000748052080065b002490802c080169f2c1308803c08002e70339808120,
  0xab37200336080cca7000cb4816208033a300ee50800c0d44180044743f5000be08046390005ac803e080fa5b000208801e08000bf08000f103163d00220800f6b001e48800e9549c400160800223020670802014c3b0006009a53c3000010803603935c00841cb244003c0800dfd01a01480d603ea18000e08230d10009f4807e0801d69002e60811808177df000150803c0663180018570c48003e08b3261000044823408053fb037574825208013670359c080521151f400122d2118006c021a20001e0496ec006e086768001808001e70325e88022087df6f0000cc80200803be30005b480cc68c62400b20f86b800c8381bc8035202db34002008001611fce34807263f700000ccfd9d8000408c54910000608036080469d0091a480020814c2d000d7080360805f7b004ffc80400e93dc003c0801e2508ff1c801e0800089080075702ca9100026773d40046,
  0x4e189c000c0803941000fb4800e08887cb0000208088085c0390000f08044a904a80064364c800006034b2401a408007510040bc803c17e2cc0024080055d00adac803c080025101f7ac8012233d30003208008a500496c80540804a3900059c80640800eb9019dc480e6b79f7001720af65c02360809ebd00b4e08006080c36500316c801e08583e10000888030081533b0027f8807802003800060fc944002844abac005c08003590056548022080052909d2f0801a04db0c005a080003b08000b5664479037c7eab9000c008033eb06b730801e5d68c4001269f63000ecc2b0b800ac0802f8104920080e0080680900644081ae836b1401c82d344400261dbdf800180801c4b0051f8806008007450125c8801808006d303f088809408011150021c080a4bfd2f800121baa0c00301f3b1400040803c89011694801a084f08003a14a8640072,
  0x80de410006c0806c0c7b48006208022390030ac803a08013eb010ad0800c080030500dbd8805408000710c3270c044cb1de8003c08090e900911080348aa7b801280803e0f03a2c8801e0800c2f0029cc807c43df340090042f2400920800cb90065c0810008012b5001a4081b0080ba410065a08002081387f0008a48006059830005a08011ef00125c801c0800fd900131482d203fac0002808268cd000c30807208009776126cc802460b01c002008010a50303ac800c0802303005f5c807c08045d90467c481760fd178012c03c6500052027a44003c09f378d00000c80540803e33019af4803e08003fb658f10803a0800dc903050480200804fa90009ec81ec12806c000c1847cc005e53e95000141ba8e8007809da75b00000880820800e71006d8c805008066eb00e0a4804064284c00781d40cc0012081f3250003c0803602250c0080026834029e0253680042,
  0x53bf400e2028830009c1974d800b45bc95000c8567080000a0800ad9b50c8c801a081b7bb00057881060800dbd01aa9c8002080010f8055088054082ed2f000080803637871c00580801607001f2c802002eb0401780550d40390080abfd00650480ea0804b07000540800e0800a6100349c802a08025310515908036080279d0006148094a70e7400300801525001af48012080009d080015d04ca29002c080efc3000160800a08009070037748006080017f12894080687786d0001003495000062226cc00500307c4002e082259100016880200800623b2274880dc080018508005a7009f310170085803d000190803a08002dd0071f4822a080293f0009c8800cca8fd00526083e95d000204801a08074a7006e908040052890000208009890045ac8006196180005a081052500017c80ee08023f9001290801e081814f000444803c08000b33a8e348002142fa800160cf1bc00441eed940022,
  0x817ee1000ad8805ad9e0140040080038b08009a900479500421d8a700086083517100016c80700813c21001404802c088979b0000348060246c8c005a123448003c10c3c0001204db7c001c08007d354a70480480800dd5009f0c80201545ec007e0800dd30282f885980800a3d002da880e40800269191220804a04bb0c00241f228c00822c4fc000441b18c80022080008b023c7c8006073338004808020ef143d188002080e33b00050c809c084abc90000ec801813f30c004608039010278a0800c0803d79001488802408004b1b84e80803e0800f0b00988c80d802bab4007c0804fb700036c809625a3d000800802a5f003250803430c01800921b310c0082021ae0016a08066890008fc8202080050b52c458800e08005ad00efa480480812d0d001004800a3ed8e800e008a8f95000058815c02df1000580268e0001499c848007c94d1c00026,
  0x18eb7800280802ba3000ee880501fadc8001611201400ae08042e3032fd080420834e490004148054082404001a08030b900245080c40309a800180804205000648803c5c26e0001a0a51cc001602a90002ee01ae2c01e264562000d620e884005a0e0d00000e10c834000a0c0570008a0318e400f20b7928001c08002650ff1e0802c08087590008088088084c5c5000078806e08009f5004ed482940802821001f7c800c08064db0026ec80248eab9c003435c67c001ed2da70002067b170009421c61800300801e1300085880503a1e78000408037610057c0801a0808563000ed480246cc9a400065269a800302e5088000a08007510032c4807e131238056408000e508001150bfa0100183211b000186ea7e0005a65dce4000808000950318bc802209fdc802e821f7f80050,
  0x36dfc002219cc08005a066bc4000e080090700c1888016080015d07ef0c803c04ec84000e08000ad135d28801e0800e1700322c801610f3b0002a83c01c0012080034708007c30075a90012b880540036026bf800501000053cba0c8815c0225b00136080019901c67483000805ca70009b4807e060858028a0816f1b000584813e0800d3d001688808e04e414000e08001c909dde0801e19affc002808085a900456c803c0800b5d41daa480980be76c004608000c708002b301356100680803e41000e508006d3f41400be0803dab001e7880020d5d0c00100801073009d2c80740819ecb0000bc80600cd4740070080b2b7000e94803c94d5ec015c08001f73d32cc80f84c867c02f20801c4f047f2881e806cae800480800e8f00348881740214f00096021394004e9a77f8004c0800d0f001230800c08000651a1558801808038e3001db88038091009f0000288048,
  0x134acc004e088d6cd00010881020802dc50015cc803c080107b005b2c805009c9717000014807008003d104386c8056200ab0028e08015b5000f04817ec79998014408002650f945080f608007c90bf6f4801e098ffcb000018806208ba18d0000348010080563f0002f480200f82b400960801a931a4c08800c0801e71001000802a0808ff90034fc803c0804b1301cf548082080025f015c9080549e34a8005408427e700036082d83f287000583e4480001e080128f2e530c801a080040f7ef190800a1d5bfc00b4080144d00e9dc815008b8d9f00003c803008029e901e444800ea3dcd8007002de2800320234ac012008003f1a91c2c80305f475400ea0800a8b07ccc0803a080011b0293f480320804fbb0007d88006081002d0014fc801e2861e0009608122890000c4808408034d3010ff4801c686994011018d06c0066059488013208001a51e6cec80b4caf444019e08002650f7c40802a,
  0xec04400f603b948004002e3080384085484b0002108032069b9c009c0811a3b0021ac80161b6948002008016150af6788018184448003c033ce000340800bc3002418801e1c2834002c1360ac004208000c5098da0802a0800a4900334c80520802225025308803c08fc23b000030803208001d3021a7c8072082707d000b38803c1f2f50000c0800cb902429880520800925006c3c803202f4b0004e0800419080f5c82ec080077900dd348096080319100e8b08072080e6290028bc8008080033705fdac802a0800bcb381de8807808012fd007d18802a08332450001ac802408019fd0090ec800a053c28002a1b5f64001e0801945015d9880022813b400a0249ad400440800f4f017f4481ec03e9ec03de8935a800e408007c3ca89d081180d82a000120803cdd001374802c08016b5001a6c80a0126e7c001a01b710003c095218001c08017ff0898808006,
  0x804c61033f748028158c94005c0800c61002a94805208009e30ec2f8803c48000039db900806e080336b071a64804802970400dc0ff054045208008cb002968803480fdf0006004b21000ba070d040038020d8c0018738c440018478bf4000610c540003c082a5b30003f88028048b88004a080063d0a1404801e0804c7300dac880665e252c00340820683000954803208000fb03797080a6080a6cf00036c80842e811400264b6610002a08007f701b4f4805a08033eb02a148817e0801b05003fcc81149738fc0138051b1c005a0800a3d0097e0801208b40cb00002480861d4eb0006025eaf000100704d000060800be1022efc8032081c3af0015e0801808f5ef9000010809003cad0001e3ac91c003410f824004407ac6c0268480a7401aa080017f03b880809608039dd012cb480080df474005208006470d0020800e,
  0x212bbc01ac08155c300133c84fc35a27c00ae08003d70079208008493f90001208062d50014a48016080cde70061808080081dd610000808006080149f194b4c800408004a300435c8056080026b05a940801008010030401a08014557eb801de0806aa300078c80aa081cf69000f58814a33f884007008ddae300003c80c84632dc000c18859c004c08068ef0007ec802a01fc20009808018c70010708010020610008c080d74500044880e8083c8830000788072d940340012082e17700012080480810a2d000630801a08001c101192c804e58acc004a808050830013b080e6080115f023b54801608005030638b880060287c40036080006b0b8e0080320938ecb000034804e080052fd4030080460800d8d0035348026081da7d0004e8801e0803be1001c7c802232da3800d4080061f0a1200806008682390001408004080011b22789880c602ca6c02c4080b0cf00201c803c08012fd00189c802008ed5c0024,
  0x87faff000094801208000e301c8e080160217a4008008b2a4001608001eb013668805a0a23fcf00000c80140800e3500b97480120823b7b00075880280800ae51dda088054067470007e12a494008011effc0010020c34001a0800259009380803408001cd080031d048d69002a08010210410c4801a080025108006530070d10064080016f75f46881fe020544014c081c52900067480dc08c74bd00006c807e080003d08001bb087481014a08000b524b7e482de149db0002403af58000c08012d100e0b08052080036d02efbc800c08019cf000a44804e69d0c80044080004f08003b905cad10094080253d05ab5880aa082c42300075480064248c80024080011b0366a08030088c3e7000040802a01f784000add5248006e0804b1f00b84c801e0800071195140804605c184009e080015b0c3038803c0801229001f00807005bfe000a40801edd0031b88058024fd8001e08005cf00441c813808002f905549480620800257181ad88016,
  0x801279004328800408013f30aa7c080240b0058000608009250106bc802a08000bf084348800c080035501a100801a080050300445c803c0800eed0fdd2c800a08001610fb0408096066d140096129648042608001b75b90d48594080031d2eefb4805c9eb3b400120803bcb004628802801add8002a082a07d00024c8038081fe3d000b44803c0818b6500014c80100532bc00120803491022c088020084f00f0000388028045f18009c08000350800065468c01001e08001d30920f48026448268000c08006ad00e920802208054d10218c48062080051101ef38800c08015c11d4040801e08024d900f91c8024091eec001873453c0042080283d04bde8852208005d500ed74806408007eb9db9fc801e0808a410057c080360801d69001c448002098f30002208020ef069b94802c080e4eb0030c480a2883010000a080075701e03c804aa8731801185dfbb8015e080590300eaac81ea293e38004408009f7012380801e,
  0x815745000168800c085491f00003082880800cf10396c0812208114dd00088480120a40c800645f0bb00038080044525a92084d808001d309d5908018080089f003540805c08057d3025aa8803c08009d9003c5080300a61e1700001080240809e2d00ed2880104a0628000e0809b170007b48082093108005408018eb00108080180802065124a7080c00800745011730803608ef9e1000054803e08035bd000758800c02ed30007e0c6a6a500000480400800c6d0325a480e422f524008c080085104d65c805204c890003008003ad00fc308018080041b94ca40806e0393940360080035f1087ac85c40cef9c001e03a8a000100cef400032080299b01aa04801c0802ec30445a480683c6f940070080006b080018d02b1350008082434d000754801c080c9e30004ec800c02c1e4001406543400340802807015ad4803c1212b4002608001910365c08042081e16700097c808e080134f003a20802a15dbe40002,
  0x2f31b8000a0867f5500003c802a6d7610000c080247f0092e8803008028df070158801208604c006208001c908001cd06ccd1013801ebe002640800653002a388028093bdfd00001881520800557007f6c83160cd398003c251340002a080024100d9148024042d140048080001d0995ac803086457c005404a5d400b00c02d4000a08024a100436880182c7468006e0a244c006a08044bd006168801808030bf0005e8800c642c3000360811e99003144802c0816987001e2c801e0800e1d0805308064081567700019880ce08d074000c080020b0083a4808208044bf00069081520800977a1ab14808e080089b005eb08044080024b07a2e880360412ac00462ecdd0002008052b1005ed080184533400004080518f00040880985b1338001e0800c2f0baa64813e0800b99004130817e0800455461664801a0712a00034080006552a838802a0801e1702d2ac805a01e8d00024,
  0x80028d0fb184800e0712300042085af9500002c80409309840020080024102194480400800175038ba48024d0965c010e08020ff0007f88020606028024a56382c0476101c380130080632f000318801e165da40026082c68f000700801e02df4c003a080102100a7d0800208030c700074c80420bcfd800420f073c00e20802615003480805401eb880018080020b02863880061c68b40008037e4400480e283400120819841000178804686fa0c005c080fe4b002a7c802231d8b0002a55f10400f80803b2d00191c81ea394f08003208010f10080e480460800463006b88800c080027701e69080728555040060880194028e08043930003f0808c082a23f000428826a5240140154080486d0391a4800803f8a400540d3ebc0004777534000208022bd08eb98808a0801297036ea4800c084e2c00ee028bf0005c,
  0x8000b502d70c801c081342d0030848008090f13b00002c8040030e040012081522100016880300800713005cb8806e1f091c001e0511900484080017b1253588008080292100bbd8800608000e5033334816c080170f1b2724812808026b30045bc800604fb58000a02730c002602acf8000a16095c002608093a70085488034425010003c080003b0489d8802a01f88401220800269174920806005ea60003a08084af0003cc806008008053e9c648026080a855006e20807e01cb6400401e12cc001a0b79100016d18404021230f8e006700800b47009300802c080021d080028302ce59001cc98790000c046d58003e04477400180cc9ba700000480160800083026e8080180824781000210803608020ab0115d4802a080026b3f1dd0806e0804adb004bdc80d636bdd8001a1da0c40064080032b0057e480205fcb9400162f62e000446082880016,
  0x80007fcf9ce882388229d801ee1fdadc008e080653f009a80837a08045f700dc6c8012080038f01ca38802aafde0c0046d8af08001a080067915b29c803c08042530037dc8034a78254002a08007d3010920806208000c508000fb5567bd000a581838000605a4d400660f8430007a0800907837b6c808e0804c550149a0801e0706ec001202190000800d48000082080028308004c70092f5001e0800859cfc240802c1305f800062fb7b4003a080016108001670594a9002a0800fd900c9cc80545942f4001e03f210000808017b3006760807026ff4000740809e2700de0881c0022e78034a09d274000409000c0012080026b08004ff016cf900240435f00002136ce40078dc481c0054023d0400102824a40078bae1cc005a0800527017d90803208d866d00001481c60831ec7000300829008000350ef420800c0adeca7000008801e0893a8100001c803c,
  0x8042cb0059e8802023caf8007250e214008a081903d000560800608013ff09b984800616b06800b82a7698000e02e474013c0370440306080187f016398801e0781ec0008075e54001e0800d552f84b0800c2035e8001c08019fd0023a080200802b69000da08070085ce2d0000c08060080acd9006900800e3b4934007208001678d460080cc4b6668024008018fd08177881da45476c00f60803cf70478188010080671301483880180800469342d3880181de4e80048080089b0026b881940819a3b00017080b408018d70015c88024043f60002214bb5400f00f4fbc009c0b60c400420800551662880803c0800e570093a88036080013302b7ac805410311c00480802fc300920480aa1ed7f0001c0801039001b78801e08016cf0192cc80ce0800b5d172900802e0802531005dfc804e080072760f9d88020512c7800120872a27000194806a080050911a1b08074,
  0x259dd4002a1a6d68000608051f7007544803c080ba530002bc8034625404005008006fb1e4c64800c080ca4000a08208e50002a0802c16be3800240dd08000309669e000ba66a9b4014a0802b4f05ed7880b46bad3000600476b00114d6f358000a080872f009dbc803c08011a503591c805a0800f25008b3880020800a810048f4801c080008b080037104ea5d001e071d90000e72eb7c001e17bb38000a0869fbb00005480fe0802353030b9881e4c15c6003480c3c90013e4f9f5c006608001df019d8880320801c1300836c804c076d94017463d47c00c00801f7b000a2c8062080085d892e20801c02a5e8007a080c15b00292c801e0803ba5014bb8801208245ff000bfc800c162d1c00de2aef8000160803d7500150c800808017b900104c803008000b502ec8480b208007cd4f7580800e0816169000acc807e08014bd00c9f8800a0815d1b00036c801e,
  0x80118d003dbc800cb4588c002c2c92f4003408002dd12ac8c801e08b128000c080c7bd008a008008080017f08b7908012080050900f0bc811e3b65b0020c7789e800fa08001c101b714835c31dccc0304084d31d0003fc80021b8440006a080044f250f1480360faf8000120800293080052f01287d002c08193db0004fc805a0804d590015d0805408008e115dfb8800a0809af7004a1c800e0800b1b006cf8802e371f64001e59292000360855cb500006c802a0d93e000500801c2700dd8080b40801a21006d488072041a4c00424afd70001c080092f022338801e04443c031e08115cf001e0081200808e79007a4080020c5bac000a08005b3033978800e04bd9c009609822a90000208054044ca800180800fe9002e88803c08006a3aee690808208032d101313480d2145b7800420802113000804838a0803745023130806ed7677c00040800d81008a54800c0801a7b09351c80d4,
  0x19e570001808016d9002e8080680800f2500d8d0801c0800a210017e8806e1c4d8c002208015cd000af880ec080023900758082100800ce30165e0822879405002aa080005312afa480a80846fc000e347390007c06250800020808bbb013f9c80180800c07015cdc803608021e5005c68800a08087b3001614804a103e5000a2039d7c0010080b40d00021c817471e4dc007a0802c590033708010bbb570006e245374001c7b2c340018080ffa9000f848006080022d030360800e080063d59f834800603ba08000a080006702375480c2b2342000f008052e500c5c0807015ba60038c6bceb8013863ccf802ee0254140024080092f0033a4803a0801e2b07b3c08018080141b0efd9080443bf49800460ddff4000c08007e1038cdc80480802173012a448056080aa170004d8808ac45aac002e28c2a80024080022300a5f0801e080d279001f2c8084,
  0x8087710049088188942bc801ea08000f14b9564802c083c9e50004dc804c465c9c001a031f6001fc080f8dd0015a880ec08016391aecf0803a0f33e40012377238006245a264002202a2d000c00803cc7003f3080382b7f00000a0802ce10015cc80364f9c80000e088544004808c564000c7ac30c006009bd14007c0804ccd00444c8042134b80000e081d0400a208019491701a085865f7da402a21a71f0006c137b58003a080519701803c80920800dbd10cee080280be35000360803d37023b8c80480809ff500b7fc8014048f440034097740700000c80204455a40010080473500e394804e44fdd800063ddd0c004a7747b800421f5c2c003a0800067080006d0272110014080a24d000218800608064c70053bc800cb6c68c001e09446cb0000288004080023b19926081f40800757071678803671b054002e,
  0x1b2f80028080033b34237880480801d3903946880da497dbc03d60b6f58021232a2bc001c1efe040002051ba8000408030cb0042c080506d4fe0000404b28800900800ce309b74882a01ffe18010408149e10007708004080a7950038288014080062300e30080040800b7b003fa880200813e31001da880220832503000714805c349bbc007808002f5023f14806608047ed002200800a466b0c001a0800bc300371880400e593800fc0803f65045b408158081032b001a30807c080391d004b48828808000670699d882a2080106902509c81a80a1d02b00000c806608000e50bc86880140389000036144d64000a75bb80009e0802513007bec80120802e5b00082080a00800e6b00ee20804a080015ba21f1c800a08003133de79880124766dc00620800c83003f7080300a5010006608000ad10569480040801d5d00342c8038080559700143c801c080002f1a35d4800209eed00304,
  0x925c800385956780192080215b002504815c211c04001c29d65400020800347080051b005e61007008000e93ba000802a09b644f00000c800887d9ac003a02e7e80014080006b08001c10a0f010018080259f0044b080ba0802ac501f8ec80b202dd08014411e9b0015c422d18006211ae4400d2073b10005208012b50320648020aea5440042080058f03f6e8809c02227000a808d0a0005808041f90035708002d4f54c006a01b70800f002728800fe0802a4f00c9c4801c03e5bc005a1a8dd0008608002650f6bfc80be08334db00004880d2412164014603ff9800e809fd473000018813808398210001f8821808010fd00b51880ea0802d1d02b1d48018096a15300002c800a080dabd00033080b609a29eb000014803c0800f9505e84480120800be9004b08800a0a454fd00000c801e081395d0021a880064a7ad4001e0fa650005051bcf00054,
  0x811ba90000f080c808001750f53c08162085e03f00004c84480801609000b7c80d40808af1000d248196b9e24800020800b03001cac801e0b178800583ee0080048080028118f2b88072080038f009744801e0803e8100f9a8800e235cf40042080064716b0c88046080b0e90005f4805608028d90bfae08096043e2c0046054858002608020c30b9ccc8070080006702f3dc800c0811a5500282c808a1f9f500158080030133ef2081bc6b117805b6080631d022344800e0a2ca0001e1c4edc007608021e90103f8804244f16c0018093f2d900000c80080810e8b000154801c080071303d344800608000830ce970802408040db00ac08805c049790004c080534b0004c8803e042e8c000c0801c09000c7480b2080011b08007c300fd21000808000e9080016702e3d1002e063f5400540815e990007d480b4c2058c0096080023b66d9c881860801bef006a5c8002063358000c08003df1902b080307a11100004,
  0x805fcf001570825c08005fb5d514880c808018a70127e882a408008710024008162080248500d2fc809e0800cc700280080280800f4d426030802a3e7d5c003808023f301f8f48016093e400002043c7c008a120db80004062460006208020ed0523ac80b20800ec30a0de880e008055790269c8801c08004270037808020081510f0016c0807c0800607004158800e03761c003004b42400dc0535d4002692afc801aa82c76c01f29b945001000801d9903e190834a03bd1c00b425f10c00044e3984000608006fd77cb8080660804d59005304801e6d7958000c0801cf310e3608026634ed40076948108002c0579d000be04a1fc00540817929000324801a08032c90046d8807208004bd0503e480226bcbb0007a08000ef08003b903f94d000a05aa3800ba08007550032dc801809fe1c004a1c62700022080063d0091d4812008000b5093f6c801e,
  0x8241ed0000fc801e08dafb900003080260800ec30098b48028080a76f00393c8012080020b080023306b0d10030080ad3f0016b0801a22b02c008808009c7002904802c08ddac000a117c0000060805cd101647c80080800d1300290c806a0b28300024065ec8006e08006230890bc80300af4140070080250100855c8050080391d015914800433c72c00960802209003a68873a9dafd40010080116f026b74801e5f548800443f148000183b735000520800b030437ac80540610140126080169f0158588014080210d004db0801e06439c001c0801583002ea4800c1073340026048aa800120ce5fe9000004804c0519cc00500801faf1700b480b2031c38000c0805c0f0002a0800e080120d0863cc8004067c2c00bc080b1790008d4803a08028210010b08180075a5000ce080026b66a45c8018419e3c001002160c006e08089cf0003688004080001d0888008038,
  0x1e510001408022210011c88010080b380008087cb2f000038800c2f0260000c65fde80030606b4800784efbd8001801c3580004540300003c1b115800140c9b600018085db0000c208648011e080285d000fb48104b440c4006c044f6c007832c61400b8084c68b00018c809201f3b8022607334404aa11ff280084080188f031110803208008e9b13a0c80285fd5f40014021d0c0006080089f011cd8803c080062b147cb080520a36fe900000c80800881c73000154805264f78800022abb64000ac5ae70001e08030ef000aa4801a519e6000a80838baf0003b080180801e950408a0805208293bd0001bc8056080015b08001cf029811000c0832ef30000b880121d719400280818af900021c8014044ee4026ad2a77804241188000338080028700f8f0802a3029140108080ac1b00631c8010,
  0x8007e16f9360800808002e30f6a908048111b80004e080060d01d16480300809b630039d4800c080063d096e9c801c081fe4700161480540803d9100132c8038c4da4400100a72bc004a0803821005a88811a080014b00d69c81180800133024f5482fc2f2e7403fc66fb14007e08831250000c8800c8815000010080071f0059a0800e0806f3d001c6c801008045a3003f3c805055eb84006403092400960f1bf000480800de50ee980803208010e7238e4480160801549012150801e083ca5700008480240801349000d74801e08019cf007590800e01c10c008a122f00007008008a58078a0801e09552c004e047568006c08004430097b080b40800481034ea8803ecb607400e8080009508000a725c4f501689fa05c05d0080207702f4cc803208001c900c508808a0800959c880dc8004080396b00bea48026ced8800012078b740006080071303d5b0805e080036d04e4d4800e01d3980034,
  0x801529000f2c81020882b002b8080a5770003808036131b34003a080187f028320800c080a6cd00b62880240805803001ec0800608685c003808039a1000cbc8052,
]

theorem S0 : RSFrame.seg 52999653000000 52999653997310 0x410400000110500114000114100000414410014410104104000000110004010014514000504414004504514504400414510510514504104110410504504500410104100014114110410114500410114500504410104004100410414014114400504514000510504414414114110504114014414514100514410410104414514514114514511555555514555555554554555454555555451555555555551555555554555554454555555555515455555555555515515551555555554555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555514555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999652991808 0x0 D0 7556 = true := by decide +kernel

theorem F : RSFrame.finOK 52999653000000 52999654000000 52999653997310 0x410400000110500114000114100000414410014410104104000000110004010014514000504414004504514504400414510510514504104110410504504500410104100014114110410114500410114500504410104004100410414014114400504514000510504414414114110504114014414514100514410410104414514514114514511555555514555555554554555454555555451555555555551555555554555554454555555555515455555555555515515551555555554555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555514555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999653 * 1000000 ≤ n → n < 52999654 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999653000000 52999652991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999653 <= b) (hhi : b < 52999654) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999653 52999654 RSData.cov b hb hlo hhi
