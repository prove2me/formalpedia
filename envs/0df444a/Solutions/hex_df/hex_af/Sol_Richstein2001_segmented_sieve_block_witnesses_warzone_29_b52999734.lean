-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999734
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:44:18.25351+00:00
-- url     : https://prove2.me/submissions/bd8b8e70-6d3d-4a8f-9095-282f59ecae9f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999734. Every even n in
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
  0x8007d324ef40801a01bb9c006a08004bd0056e880240807e350013b0802a01d634009208076df000688801608009591386fc80620801c130e5eb8807c0803b71052830821c0804bbb000678802608004552d0e9c805e03f9f0000808000ad095b4080300874b190000a0803608c96c0030080314500097c806c080443b00058c8070c65604003008008db00459c8504240f240054be5d740002080074b041668804e0805563003dac8054696ea40024156e3c00182b6cc4005a0c2e58000c084e5170002c080420800757ad4d3c800a0800cf142e7a8802c080114700275080360800b15381074804c1228a4003604e420001a080100f01342c80580800b89046ee480080800a31024c5c802208001011697b8803808002773345c880940ed45000c0087abfd0000f08008350500000a05c7fc00c0025b8400320a3b88008a0800cb9007b94801008030a300174c80624e86b0160c,
  0x80930b00265c803a0801253013800830e48740c00128395c0007008005a710f8608012972504000e08008e98324608010080018545978080504673e0002e08463c00320820a290000e080f40800edb00121880a408047a5034d90800c080138101e5d88036080139f000bbc804c37872c0086508a680016036f9c000e08026dd0038808028d517d00042081d297000b7c803015c15c00840807655000fb481b005546400e60302f8016e0800c0701a06c80160800065025710810402294800c0080e1f7000178808a0fd19c019828357c006a08000ef08001a302bf51008c49d1c8009408000e3016950804419fb68004e08202d500083c8048084ecbb0000dc8084c435f4003a080247d024900804a0a5d940040095784007e088b3f7000030804208000470b4c6c805a081e223000e88803625b39c0042993b58032a08001df00efc48110a5a24c000a,
  0x3baeb00036080315d08acf480528d4c80019a0809de70067fc80fc0aa9bc02d6050ae805a0d64668000608004b100947c8004160e6c0054080df13006cb480028e2e38001008002cf19cd28801208b6c4100006c800c496254001e08001f70080708018080281f0431a080140802da10014a8801c0800137849480801ab4b9cc00521731a800180269b8008c080051b07dc60803a088ee4008004bd0c0130caac6400c20e6f1800240497c0001808024f502315080460808dd900473480840288fc00444bc6440208115df40098085ee410000dc809a08000c70a920080140808f53000e088022080008308003b301be6501284181d4001c36bf7c000c07fb5400b054f52400307b7cf400160800fa349bee881440801cf30136808194080033b0bc9188216080856f000824804e0302f00034048d9800b4062c400026,
  0x801ab1143bb0803c080079d00e268800c021d80001208042910509c4800c12480c002008006f704b5d480101398cc003608004e13f71e880c2391204001e04ae2800ae0520f4006a080023300835881ce08007c30ba0cc8072c44598049208001c9009c84802c0805cc300289c80d62a7e600060a6cc2000b05b8f4000240d0c28001c02154000b00808ed3000b6080121417b4001e08001eb008c80c01c080207d012e58804e083151100063c805608000ad272c00c01e08185b7001c4c801c0f33fc0024080574d01e1bc80380800b7b043804803608003fb0a62b8805408015830014c0802a08012cd003274809008023630028948064069d440086059368001e0802cb7009ff48006080a597000fb08016093cec100003c801408000530800065bcf8f50072112d98000408006c50b8cb080320801549007034800a219c18005a080b6a50009cc800e08005f300a5f8800ab7abcc0002,
  0x11a1bc001e408ae0002408c50630000488006080421900272482760808b070001e0815c041fb8009c08008e9255c90812c0800281a333f8809c08001e70479a081ca0800463080059f00679d009008192470024ac802a03bfc800120805f5d0059e4800a082188900012080260800565083f2c80161d05080078080065508e158801a0800647c1387c802a1fde70001808001cf268640802408028670d9a0880120249c4008834dc0400620801e4d004a00800a661c44001e0808cab000810800c281cb8008c12a880014a0823b1b0001c48396080141b06ddc080b2319f5c02f60801c990062b08004080ab4d0001c8806c080002908003770cd9b100028ecb4c002a080595d00068880b2080051100318c8006080015d0c8c2880e6081514500095c807c17d6540062144c40000a0801ab9015fcc806201ccd8000c554150003408475ab0000a880020955ac001c080836f000e04801a080195b00a7c88034,
  0x800a75017904801e4493b800240802b4b000570807408001330397d880ae03862c0046080049314b44080500800449022ca080122945e4002e4ed3e0004208027b308d18c800e026b00005e12c84c002005c3fc017a080096b0d0e5080fc285f5800360c02f91000004804002f49c002408f10c0060080010f0ec394836e080c38500026882a673d714001c1dfdfc0066080552b0008e88066083d52b00005480bc08001190abc5c80840807bb3006b0c8052081a98000e12b5840010080155f083424803c024bc4001a0800d210717a080460966cc00c808039290029a48072090efbf00002080060465dc00280df494003007718400480803f4002c06e68c000403a7f40056d24f2800282f3fe8004211f5bc0078080124006208000350c0d40803408015650017e880cc08002f902574080e608011e70b83cc816c,
  0x804b43006f3080cc0a0f68002441b7d0001408018e5029bb8806a08dcfb1000024804e0715680012039abc0002050a10004c64a718002c16fbe0004c08003df1cc8d8806008040f90041e8803c05079000e6082629f0000ec813e080009503e4e881e0a05638032818000059d4bf8804e01f6d400d80800e4b54918c80180786840060a99704006c080125300435c800608f66f700001880a2080019103f00c805002af940004094774b00002480142a60c400b80832845000444803c01bdd4001a08002ab00d8388060119b58001c587490001a0800a630047248054a81a84000c080d4ab00035c805a15173800ac08ac5250000308050080028d0c5230835408380ff000188817a0e32dc0060080481300f59c832e0800dd54f0a28801e6d9ecc002a08003fb4517b88060d38678001266b9040048047d9c00201637140100,
  0x801d210043c480a26fb5300064080062f1e65b880200808a1900027880880a861800720f2d6c0008080042d0089e4804e0a72cff00000880540801d990099e0801208066b9010cfc8012029bd80004080d17d001290806e095854001c08024fb0010a48212067d68001c080e1fd0031e08090080416505b740821c08000b3080064d0189a9043e05bd1c00060806a93002700800808008050a9210804e01aa04001208019330022f0804008003a10054908006080074f00222c8002c365e0000a0804333000dd480020801073038b8880484a47580036125384006408000e91899fc800e081a12300126880de03cecc01200808f650027048058080022d186bf480a20bc41800420801c8103ab84801408006fb1af4c4803c08159cb000d9480e20800223007c5080f06e697001a043f21001bc084ed2b0000f8836408044d701a850800608250f7000084804808007790ad2148008c2c7bc000608006d9090c388004,
  0x80017501c8188068668888002808016551afa4883aa681664004c0805fbd001584800608008ad0025e080cc0801e2f00d24880180800bf5004f98800c0800ad9024300800e052b2c000caa9614003a086dd80048080038b0b29088084c8b8c0004e04b744007a080207d002230803453995800600800be1009ee8c03e081645d0023ec800a091248001e0800551009dd4805a08010a3002a188030080026900877880982d3718016008024f501be8880060835f770003fc800e022e50001e080016f46eee480be0820c630000a8806808024190c905880dc08029030007b0800c080229f023e38803002a4f80014080109d001df080220a2024007803fce40020080087103f64484ea0800061080028311a10902186628e8002a0802ee7003c6480940842aab0000e4800c082cb310005dc803c13248c003c080003b0e63ac801e0ccee8000c087899b0000608008075670001213b094003c,
  0x5dcc3003de08404f300003c800201f190006408203150000a8802a34ed440026050a98001c0827a6d0000f080620816a5900137c8054410c2400120801f850008c0808208001190116ac80080808f8d000c8c8004089aceb0000cc81fa0fbff000be0526ec002a8903a0004e08000bf014124804a08036b9003af0803008012af027a10803a08011fb001c74802c42193c0046080134500a7e880d221afa400260805cd10110f882e808008bf0a518881aa03a8a4005408b17030000a48064087f3f1000024806005ace4002a82476000aa0826ac000c08008532a062c80f078400c022208011450aa050807615c5f40024022914004e0ca980000c080052f002c288036028f74001a0801f9d000968804c08125990004b080b4b01cd80002080142100e26c8052080fe030004e08036070584002c0807d45000c2c800a1819680042080436903d4948066,
  0x809d610009a0801c080253100607880440810ccd003160802228c10400380800257bb1c8c80280806bbf01836c806617dab00078100006b168720802a2503ec005008001c908006cd00d58d013e0801247212210812c0e4c9801d45d3d10003a08006ad0042fc80360801d3f009390801e02da5c008a0800059080006d52a941003209f127300001484501c02c400100802e03003354803e0800083026c20802808051df005e508056081d3930000948018098724100001c8042031430004608009d9237dd48006344a48009c0517200026080090500365c80281110240006a8c67800720801565000d2c800c080172700ee5c80860800b1100197081c80800829055be081f20802f41004dfc800a0807a0500ec88802a083158900012c802016555c0046080026b08002a503fdc900482caf4800120802e250660cc800c0848ec5000084806008004a9016a1c801205f4a8006e08016d301045c8010dcd0040018a655dc00de,
  0x80015d080028100f4690030080bfad001c98810e0801ca50010a4801208003ad00cbb88024055680001e08006530027e48024080130706813c8012766098005c08000e3d5a16080ae94141400e208013bb0942008200080035901420080960262fc01d20800d0f01029082c608006f109b174802449d51c00401d50d400060697b000060800269016cec8032023aa0003001d20001540800b51072b88808408008db39c8d0804e08011592625fc800c08005110c975c800863e774002a0cfa5800040800ab5164f70804e093818500002480149300d400e417618c00341525440014080409101549480a209e082d000010818008475250001d080de08cf04100008c83720809f91001ab08096a1b7d40366077f480076080086905823c802c03718c004c1fb1d4002a080da7700097880120800607040434808a0225f000060388d40006a14618002a091ac40002,
  0x62b500320d10750029e080160702e4ac827808006bb00f75480601da0ec00a0080b79100585c809608031b10081d8801e01da2400022bf178003487c930001a080dde700544c8058080673101f85480600800a970033e48014080713301ec8c80100696cc0032544de000d00471000032081c4930003a4803408018490031ec8062c27290003c0ddde8002a0800cb90e3d14805408001fd01450c80760913c59000030803208003b3014ca480d00802923032a3c8002084c66d000098803008003c700ff28800408006d93dcda08054084cef7000138811c061cc00210080337f02b66083ba0a9dcc021c0f25640022080026901b4508014080151f009c38803408001eb01b4e08020081c23b0001a0800a5f4b4c001a08013ed0076b8806061292800c60802135000fec80100879ae10000e480ae080116f0015f0800c081f267001968803c045e40001808001f30245d080144e29c80040,
  0x801f970770b88006032cf4012c0800223098afc82d209d580021a23622c0138080055700f12c8014062f84000c0691c400066041f00066054524003a079e30016e080aac900249c801a126740000c08a03db00003880520bbcbc006037b0cc00320803983053a2080c66410b4001808008e1001c64803a08001510d6290800e0800e7125550c801c081c6a300014480060819a47001ad0804a08045e3014ecc80ba0ce738019e0fb0ec00a00b5e0c01a40800e8f08fc34818608000ad023cb881500811b2d00010880020ca86400180803c890009bc801247b70000160800d3f3e31fc80621d15b0001e05c7f400c6080794b006ec8803602122400040800e350547ec801a17bc6000420844ea9000104800408081590002dc801e0902e590000188050c65f780006045ed400ca50d768002492e6b00086dc7564000a,
  0x810e4d003398816c04f110008c1219a800160800eb7001974801435a4ac000608003fb21e0a881124a4abc00120aab50001a1ba4d4002204e8e80026192f1c001c080bfd5000a2c804a08008dd003c40805a10ba6400ac080071300453c80360801997000918802a0d767c005408001070416c4803808002ab020e7c812a08004bd00916880aa080cce500070480b85dedcc02fa0c381002c030ca1000640800bcb00c2b8802a08001eb04293c803208e7b0010c0800bb9010f08801a0e431c002408130c1002abc80280800c6d00a1f480500801003003ee4808a019eb80156080952d00067c804e094fc7d000010808e08001016a8b64800c080158f31f38c801a0800d010630b880240807e9100fd408166cf935400441b178c004608004cf18e8e0804e09550e300000c8092067d6000060886da10000648028080641500d05c802a080507100405080845d08880030,
  0x64d4e400f8080069d08006bb0024dd002e7b16b0007806e700002c1c72d80006080985100065c8024034774003608011050031788040115db800860d10cc0030080100f4ecc4480160d87b000307bc87002640800377005a48810451d2200048b6e3d000fa09c469b00000c817c2b40b400586a17840210080010d0800241012355026a080006d08000b30a368100420808dcb000234804a7f0178000623fd4c000408014753312fc80020801073008cf0805a8967dc00160d08f000240800c2f00f5b8800e0392d4001c1ef4ec0032080a3f1003f70805a0800935addbe48012080f847000308802a022f4c00f43ce0040294b80d04000e059b48000c089800001808072430007f0801008007270cff30800202bea400580846c3d0000b4803ecccc80006659656c00a60800e5704864880e008036d1014a8882940831b8f00098080cc,
  0x806a6900170c807808000612d6f04c052080142100a518801208015bb04c98c8216ae61c800260490b40006119510005a080004f0c9fdc822c088506f000024817608007eb0a20b880600803173021e48801c080001308000c51ad841003c08087850027a88006d4f37c002408009a301bbdc80300802a8b0014f4802015a73c00584b941401d602c288011e0811da70000e480b4080636d00e064816e080a49b000798800814cc68001e057154000c0803509001de48006b25e0800ae08003a1032af4801808087c70103b480245cadf4004c0800095ae2d24808408337db0002c4801402b10c001c08011f52284a480c0080023b014fac80aa08005a70052a080240802beb000f688040080127301ff0880300801afb006888845808029ab01647883340316e000020800527029bb480604e9274002a08111e9003e68802404dcc00034080002948d0c8809609261c003208014e7004df880400337680006,
  0x5203800024034e1800320800b1102b624806c9e7eb404261ac11000c008003f5285010831e0782bc000408043a50004448006080015d0221a080440a73f0b00000880220800f6b00333c8026023f7800400800b8d7fb5b8811c02da700010080f01f001dd08074081b9e30002a88030080018508001a50bf139004608d4d2f00006c800e0817a01000200801cadb3f80012024f6c00140800d13061bec802a08004bd02f8788046080119b105d74802a080089f007ae880b60811b21000a4c80220801e4900be688018089eb4b0000a880309268c800845caf00031808001e717b1d0800608016e5012714862c0dca8c00cc04df2c009a0800bc300b460800625e63c003808000e3056144803c439c0c001808095bd004d2c802e080141b391020800e059fb4003c08000df08001d303a27d001e08072c7000250802e0653c400480800bb908d8f4803008023ef006a2c800e080016f05f278801c0465300062,
  0x24554002886559c01a6080071f00d580802a080950900a57c805815d91400141e70fc005a0801b73001be0802808006d903bf7080264d81cc00cc89ccbc027c26023c011a03c3400016c7b1440024080008908003a1048e7d003c080421f01fbe4815c0802d710201e4813802916c000ea5f4700006080d94500026c805208000bf0800529036961008c080332b06bc9880480808a6d000598818c0800e17002620811808096d1001ef080201ef2f0006c080364d0060b8805e2cbd7c006e0800d3f08414080460804ce7015e4c827608058ff0056e8808c03bcf00006080015d10840c8066082ebdd000278801c08000130d9da0802a0ab12c001a64b7180024082102b000dd08030080903b00d49080420252040124373a34000ca19de400201d6da4002e11bc50002ab6271c007a0847b5b000038805808003b90486a880a808012b900610880500806085000c088004,
  0x80028d088e6080260808963009914810e08003ad012488801c080036d08005570074410026021fa401081303ac00605be164001e9adf68001619cbfc00d41b49e4019808132eb0001f480040cc2c4000e08215f5000340800a08098fb00b364805c0804801009164807609a2c6d00001883c208afd401c01f0a6400060807ef7003b588068080358d000ba880460804be50005ac80680fb8dc010c082f13100012c808408068710177fc803c0801f0f046134800c14c19c00300800d3f0087cc80020801a2d02c4c8801208212f9000be4800a08005db0f7380807408082cf001b28804802cd080036080006703373c801808105430005e4800a080b1d3000e2880500802fb3001f78803c0805341011ec0800a0802fdd002d8480c20801ddb00267880d8080470f00108880340800581561210811c0802d430064b8841e05a20400200801b9d00085c808e08032ed0216c080de0815faf0001ec80060800623038568802608049550058cc8048,
  0x12671000a01163d000120800c730066fc80604d5aac00a4080099b004f0480120222e000c008020c30741e080e802b1d00044cb4728000a081d8550001d4801e08005a7c4b018805a2275740060092592d000024802a080018500eb50808608094e70003a480e203f2a0003c171b2800307e20b8003e080448300062c802a094898002e083606100015c80180805437000d14804408a30d300008c807659725802904cb68800e2037d34000808001cf5d61fc80ae067cd8003401ff8001be01e974000a08000f1168ff080181446c0013a02f6e40016080020b020760803008007730105c080860b699c00fa01b0c0003802167000a20800e9b0995fc81180625d4000208012790b9f3880600801bef0720e880f4080013708001a31271710006080706300951c8002080002b080006106b9e1007c0800dab0188888078097cb6f000018807812d84800b4,
  0x8003d1004d1c805a08030590008e8800e038c54000408116ad000b4c801e0689b8001a08002d77ffc9480d80e6cbc003436e6f4007e01db80000c08007f7615dc88078080150b001428800e08277c100034c80780813cdf0010b480f608006a3105b8080ee469d7c0032064f400060083598d0000808054080030509b4e8804607949400780805e490012548420568a7c018208025ab02910880ac46be4000320b90cc000c034afc0028080102b3621b4807e080011903865880c6080033701445480a20bda380002048fc4009408022e10b02d4803c0acb84004e24988800c008002512983f8802c0b9b70003c046c880040080028d009258815e081023b001a5c8036080ee810002f08006080c3e9000124800c080394101250c802a080082104d9c8802a080524b003164816e6eef8803eaa1a41c001e08ebf800066f323c001808022ed0006d48066,
  0x802c23000ccc801a02eab00124080129702a2888002083265300009480240801aab12d654800a1d5848002c025c90002808000950eeda0806c325b18000e58cc5400240c07c40034049cbc00260803b53043d50804e042e9c00369464f8003408016e502d480800e11f6e40234222aac007e08007bb00680080ae1b3dc40150080afb700065c819212ce60004e08020270040dc80ac679cec001808000ef11b11c803c081171d00051c8036082b7ab000138807a0800e8f0028b48052080010f0f4bc0803c04ab08006e080e9e700063480280c843c002608db3000dc0831499000078802a08034bb05d5dc802a080024107c41080da01da1c010e23fce002040800137012a88804c0800151146580801e0e74d4001a08068450019f0801602f334004e086c57100016880126d7a6c007e0802573004728831a08668e9000044824a08a8a00042,
  0x26c15c00fc0802263003fd48078080de7d00328c8018080078d006ddc80042d86340074080242900548c801c080007f080008308850d0030080035576d07c804e3ec838031a02dfa4002e08000710800095024ca904820362d400167ec588006008078bf015c48803c81eca0001e3e6994004e080024b01f0f8804808000ad080014b01cea9002c0809991000b20801c080a0750004c88024080026908005a700882100180c9990007a4d98e4000a0801aff0199f8804a0800fa3006d348028056cf4000c080e73d00012c801e08003df042090806608006230800805002fad001a0800a3d016a508004080683f001818800608001d30f66b4800c08001eb25173c8012080022d048ae0804a080f2db00052c80460630c00002245a4c00061422b0000c080aa830018f8804e08033ad001d2480720800a13007958807c080009d08000df01b2a105ba145934022632cfa000300800ffd1e2e80805c73be680028080051b03ffa880800814413000358800a,
  0x135b74006c0800de701537480a208005d100bde882763956a400280807c1900ec1c807a45236800b804f1e800aa5d718c00fc08020ab000d848198080371b0026e480520803dc1008a48800c0986a0002a681aa4009c0811e6f001914802c71e0dc008a0800d3f30c3f8800a080038b010404806e0cce08003a0801517001374802a06df50004808000c71f33e0814604507401b008dcf400520802965000930803c08008591483088018298d28027846e448002ac1e26c0010080232f00384c80920737e001547b2ad8018e39be640012080009703aef8800a08037a906750c801208010a5000d8080062214fc00420800f43010b30800201a6140066080834100022080180800017345130807c37a508016495ad100204080d20d0035a880be081001b000fe4805a080006b2e0e4880320bc5eb10000048094080004f5395ec8062080025f0a0ca8808a,
  0x10dfd800c60ca9dc00360802441037b70806a3c4644002a08012790ad77880868cc3cc009c16d2e4019e08005f300e8888088035d1801700807883005978819c080263f003fc08014080033d0cf968801607565400500877f4d00002c801c080007f15471c806c080220f000bac805c2bb1b4005e080ace70010f8801808d2119000018802a05d62401d608000ad08001010dbe49005e58d0dc00c80802cdb002554801801a9ec006a0801f1b000e28809e049e740046080018d02ca008006081ba4b0000e4804208002cf024a50806006f2700198080017f021d80800e32ca8c00c681b3480036080020900854c816c0630cc02f00800373084f94801608012fd0160c8801a03ac0c00160800eb902f05880480800d0300ab48809e05008c002a080bcd10001e8801618495c0014086bbdb000034801e029398014e291dbc00060323d00030080213500c6f0806e,
  0x19b0a003a20801565003bb4800a0800373658548802c033fb0004606f804006e0801c2d00c63881d42a7420010c8e2288008608010bb00522480c60800fef35cf508016080023b0316ec803e8bea18004208374e300017c80280803577010a04804e0800a930017588006080046300bebc809c051b1c003c080040f00927c821c08049ab0012848086044078021c028ba0035a118fc4000c7322b400100825033000384803c03fe940030081c9d900045c801e3d836000140854fad000178802e0780fc00320807af90004b8806c0801a2f000b60800a027774003c100015d08436c80921212500192aad32c01849fa32c002c80917400c0039bec0012a33508003c0e1a90001604143c00240800b57512ebc801808001f30a33d4801e03b49000420803a5102f454802ab41b7802f4080006704ae508060080277703a0b08074,
  0xb1f814000a0800209039210802c083cd8d000428804608041ab025eb4800608005653cd02080120805c8701014c809204c98800600802467000c0880ae0ca1540012cabe180058d179780084083375500012080420800083054d148036080017b39f3308006846f6c00244d91cc00fe0820b9100052080b40800abd0ef6f880a608002ef017964800e02dad001e02c47d002be45fc0401fe0808891000c588034080003d0ae570804e1b37bc000c08dfbe3000024808a080e61b0008e8804a0417ec003610455800467e4df4002404364400180a149c000e080006d5bdcf8801c108c9000ea81df7400f00a989c0072080047f003498802449f5300024080015d5893c880081d3b7800720801f910007fc8058080a86d0017ac80480ac23ed00000c801222eb10002c8f7e18001202f36c00a60be458015e08049970085c48096,
  0x800a85006e50801c08013df00aab880060a43bb300000c803c30327c0050078f7c00305194f40066069cc800460304ec009e0990a000fc08060bf000f68803c0815fd7003170810008006c50101d080182bed80000608096ef0051cc804e04d1180020050a28000c080350902d880807e0800db700358c819e0800709014b5880103eac780014080015d08f3008052081d923000b0480482c1eac00de0800bdd00201081da080007f034c448248081437d000704826409d804004608016cf00103880e40681300066b2fbb4001208005c93228c0801a1d4b2c0034ab2f34001e4e400800120cccb4000e0809e47002518800c0800c250298d080580804e79000420801408004fd04c808804e376f54001c0834d350004d48050080ffef000dcc800c080008b080019909f1b5005a0806c190012e881b0065d5805340bcab001780425400044080170f000bc8802a,
  0x2e34ac00300805855000ffc8074080068300326c800a080ae8f000fa880060807fed001734800ec5bae0001008001eb0bf7c080aa03af840156b710c0002e080b875000324800c02ccf4004a08010c1011bd8801c276480000c080119b02830880120816c67000864805a51f570000208001bb097574801c080026b01b6b4805009edec043e0805e9f01b0b88460080040f0156788060dab188001e080159b00b79c8044216184007e083712f00077880040801f390047d080120801cb500515480120800335048a38805a14568c0018080ea2f00036c8078164604006608000e308002bd02ee19001a080683901f414803c0816d3f001a548004053d6c000e0944380054082a90008a08011452504a480b40802c69028e4c806407d2bc00360391e000362c321400140801e49001c3c806608000a708000b3376181000a080240b04f254826c1d9f5c00dc0290f4026408018c10023348152,
  0x50011c00a808d90a50000648040080079f01c95c804a02e15000540800851002ca8801008e71510000488006080103f001c2c8006453b70015201b62c01720800427bf6a7880500811f330006c8808e08004cf00803480320616e800340803c1f067260800608021130473f4802414478c005a048d080014385cf0007c0800a61322188803c0800043189a8083f80dbd1000580801b6b00ff6080b01ed180012417d2e800900e18b80026080021d04c7e480e419f1cc0108364a4400060800c2f0012e8804008092d7000228801adacc44005409b764001003285c003c58e15c00c2080285d005c50800408030e501b4f8801808011470e5ba8800c0800b89035e20801e080630d00024c8062080540d00e2a080de39244c002808003b300d5b4801ed1749800304ddb2800600800cfb00364882a20805281014a1c844a1f7de00066080541300d6b48058,
  0x80229102d624801a25dac8001608c3f5b00002480ec8e535c005e0830c070000a88012083ed0100003c80a4290dbc004208001a3447e38806c08000c5080014b0d3e41002e029e74009c08001dfd2f30c802c0800ed1002bdc80640381b400ce08009710054b0818607a7ec00a00bbfbc0098080059911a664802e080164f0ad7d880b608001c100c5e4800c080015b09f544800c022874001003276c00542b38fc0044080136d00171481ec0a2dc4022603dd28002608174c50005748094029a54019a080af330004608034169878005608033d300361c8064084804002c0800a8500412c801e080079d6c27b080160804efb00879c802cb418f400280816ec50014348054b320d4004e08004fd0034f8803c079c200230709b8000b20a3f5b700000c80380285bc004608038dd04f0208044773338001e080072726c8648426053450002808002a56a43408026,
  0x801afb01af98807c39cae000066744e4000e0801433096568804c0804ed70011a0802c725ff800160babdc0030086d12f0001bc803e08028df00fb80803a09708c0006b74b00010a0816c430000f4802889d7d4001808000c103f0248018080307900294c801a08006073148d8800611519c003c20023c007608004a90288d88026081ac5f0019dc80120800e57351a5880100607c805d201c12c03960d367800280800d8700e41880260801ead00a424803a047d18004208002ab08002dd019efd000808a476500002c8042080067f1176d0800a080016f080047f00a9450078080c83900237c80020800049034f588096080da7d0023b480120a14457000008806a080130d000d74800645bc58005c06caa00042080015b13e974808e080080f043f80801209cc58900000c8096be3dd0006008015112c15d0805008f0b0000427280800140801e2f00322080be10000b50f2fac84c4256bbc0010,
  0x8379c00d808415430000b480201f288400165ff9b8001e01b00c001a080031307e51880180800557089e88801c08003370d98c0801e0800de500402c8008462814000a080095902ac6080500c36400028080032b08caf0808a0804a03001584821631f3b000120800ab5005e74801e08023630028508020020d100030d36990006408016f703685884c208008bd003f2481a408045a3004014802a0800a8100dea8804e149d840056080003b08b58080d89c883000360806f0d019cfc801008001b708002e70621250008080103f0ccc1c801e0509c8002808000a30800265094c39002c080360500a9f0802402de78002260aca4008c080214f0219ec80c00820c450001ac803a080026900af3880060804bdf02159480140473a4005a102c70007801e1600004080025f3911b880500ca6a800d0021c7801bc080d95700012080680462b000be09fd63900000c808608016c3172af88498,
  0x6bd78002a080a57700291c80080895e4008e080088300f1f88008143048003408051a10049b0802604336400340800b6f001b2480600a292a100000c80ae0892633000120804e08005cf0552e480500945ac001608019c708056880140dd6f0000c31e9e80022060b7c0096846918007e08027d10c4764886a0252a8003e1c631c004e08019970008e0801e0846a7500031c80420207a0008a0807621002f5c801c54b0dc002608006830022a8800642f77c0010080188f000dd4801867f1f4000e84ac7000060805b01001e04800608003370047688022080263f0b2374805a080067f2aa50080140ff4a800120802f6f0004fc801c08001c108514c802a1180080030085908003c080013d13d49081da080d15d00024c809eadb3a0019208963d300001c81b64e8050032a0d98bc00e82afccc0018080045d0401048020080081503fb9c8004,
  0x820e6100010880500800c3103ab08812408118c9001a1080e008081bb00287080063c230c002408001b10b8484800a080173300133880ae08008dd5ed46c8008033e5c004e0800f5b042fe0802a08005a70fa5a4803a1f6008004808004e108004fd006d0907ec0800d4f00c0308008080f8210024a0800408001af223ed880740802881001b108040080006108001cd244771000203e25400060800053cd3ca08016b9f4b4009853ae5c005a0801d9900089080a8102800004c879b58002a0804963000a8c80a808da5b70000848002073dc0004008000e303f6c080140832387000068804c3d3380000cbae05800562c4c4c0036080219500a3f0801204b2bc001808410330001c48054094e19500002c80c4080385301130482d80801d7b0748ac8082b84d48005c08082d5000620809a0800eb9009a8c821208016db0021b8827c080cd9f006fb080be1be49c004404025c002a9bece800722e2bfc0016,
  0x219508000408005510032708032054dac0030135c7400305b561c0064080003b08004691303bd00ea226710009208b6b9900001481080212cc03be0807d3f00bbe083b6092dbc000a03c360006e349024004e0fb2e800280800eef01c908805a05e86c00201f0724000606b278004004d3b8000608b674000608037f3059ac0806e178204000a0427b00032497dec00100802f2700585c80a4080119b003d6480b80800a6f7f7514800c08001eb375dd4804a065d980028113808001220eaac003841854c000a2f60d0004a5fa79c005a09c3da5000008811e076a7c00c004f59c011008052bb003964838e0800f4f0173d0808a0802b4b00182480720800e350023b8807208021f1001cbc80c0080008b0f7fbc806207f910003c080484700e06880180800b650033088060080023911b288800608005d52a589480b2,
  0x8007c94d4888801e1136f4001408390a900049c80160801d690071588060080364f000588801e09f3b4000608606d3000030803c03c64800800b63b0b000008800a175ac4006c0847c6500012c80320b853800400801ddb001038801208002230c1a0480260806d3f0043588082534a44003608030c705059880bc080092359d13080060bd11af000004800cc1fad400160800a7502f22080308601000066080035f00a65c800c04817400120988e550000188042085be9500015c800e0817afd000098804c4011c000fc0800761003d68808a0800649b0b2b483440800ceb01f04c814e0807d0900585081ec0804db1017ef8805406b1f0003019aa30003808013ff0235c080220b32740026334eb0005e080472f0252fc800e080042701a768801e205b7400be08040f9007860803c542088006e080049d01b28c805e084c3d9000030803c027be8005a088dde1000024802008016cf011a7c8006,
  0x800f2518402c804a080052f06e5c0800408015f701af8880020b56cc000608002c579ca9880040800305029fa080c20c2294000408013930314c48006d8dbd8001e186c54005a04924800720739d4005a08000e531368080aa0810b8b00028486d6080015b083e8080300e11e000a20809b170004448044060d240028214f4400264e762800c408607000121ba8cc0020081270d00047c800408025f905bb9c801802c7b4007a6c1fa0002e08005811e6234802c080ce21000554806008000436a8074801e082f11700005080460800b890071ac808c081c4470008d480dc069474008608002d708006a100b459001c0b799000080800db73d48c08004080095913957880e002dfb800185553b8022c0803b9b050310812208017771ef3dc84aa4fec3800820808e79008244800c0803103000504800e08028310007a080de3d552c005a0800b9b1dd350802a24ab04003a,
  0x80d5910003c4805a831550006a2cd084000e08013ed0014c08142080375d05be8480740805d3101f39c80ca146c4005340807fb5014ec8804408022bd1435f0800a0809b9500234c80080802c570006f4803c18016400723e1850001008003a9021390801491f7a8000a08006f100c954802c020624003a130c380026096cad700001480340473040014080308500160c807e11f05000280800251007c80801e0800dc7005bbc80560809cbb008d988022031af400e60b52df300000886726b82ec023a0b30f0006a08009a3119a9c80542b6dc400b40800f59001fbc800c08002cf008dcc8032ddd8300018080207d058ba0802e083025700021c801e080090500c738808c080092517d13080041a5de8003c080002508004cd1052d1000e08117ef000fd4802a056e00001c0801bd1099378802a043cec003608030fd010278801a9cc5d4001e30e288000a08000977bf9e48018,
  0x234cc00012080047f007fbc800c1d1444001a0a873000900b87f00016ba6444009e145b38000c0aa81000100801a7d16d19081080c228003920800ce5019f1c80220263880056081517500047c801080bb0c00240865acb0000b480120cb460001a1a13ac0028080bbdb000684800808016db00452c80a208036530017f8805a080a7d70003bc81180811975000f24800e08021590017a880222ac504003e08016e50026f8807c3738f0003610298400d406821c00c4d95d14002608006c54d5178807013f998002678827c00242c2a6c001e04bf68022e08001259a357c82dc080047f00847c81da085bbcd0000b080100f3030000608000fb04c89c801208004c7368fa0805a059c6400060800043d0d2e0802408000c708001c9039919005038a2980130288738002c0800aa90adcc08018488ab0007608fe59f00003c8020,
  0x805b7900292c801eae5f60003a08071cb00d644800e0800449003410809c084d593000328800c080092f517c00819207bdac011a0800709006988815c08559eb0001f08226293c1c0048080b6b10012cc800ea0bf280046080c6b9001224804208009eb03cdc880062b7c9400320800223071db8807c086cb63000180806c08001cf07aa78809e08008dd0056a4805a56bd7800361112bc001c029484007405182c026802cdb40140082c6b7000074807808004d500e974801008087bb0007bc805408000a76f2184801a0811a13000370805ec8540400125654d0002a08002ef004cd480140801bf7001e34801295a8b0052808003470e9da0801003450000980801085031d30800a78c9540014021fd4008e08377930005e8803c080075103000080060808b130054e4803e080bf330001b8800a08a4ab300003c8014c543ec001c0856c2100011481f41f625c02e608018490096f08048,
  0x39a0000fa1f001401fa080067908009a3002619010212437c001c0807b770017ac8068080460900a04c806403c5340032080019909f3a0840c4e649800cc08000fb019a70804a09df4c003c0813d9b00190c802238ade0002608002e305d4e48040098062500000c803c080094d002eec80680476fc00060815b410002c080300802f4d002ce0801008221c90000c08020347600003a0800e6b0032048002080094f005ac8807608d89e500006c807808000df016fd480b402dd8c00602bcbe403ba080028301da3080c8036c80017e0800eb9001a7c80302de6c4001421062c0042080bf6b0003b8805e0801b41000f9c8002080057700a708802208003a9187fbc801e080560f0041b8800e6c89e4000a080151117974880c808019ed05ff38800477f07000140801d410d6978801e080c0110004cc810608031db001500817a08003fd0796d48050085d05300002c8006045fa000160800301024d74808c,
  0x1a468002a0616fc001e1ca13801440552a000ba81e87c000c0a2c14001660355800080800a85002e58802e08000e9039a1480840811ccf000b04801208036b9000570800e082ede9000094801608017e1002e9880fe0801d2306b1448004080044901860c80660813e37000f48802c08001b10fa52080109267c0001a080110508fe1c81562cd920001c657e5800140800599347d8080400800955007200809c04b7f8000c080016f096630814a957834003e080121d009460822e081034500194c80b2080308508e26083aa080083f004c84800608053f3014380801c0c66a8000808001f34df4b880309af408002217250c000605e1e800420805579005ebc801a0800427008a7080780801127008a2080e80810f190012f0815202029c00360e5f0000100f3a20001e58389c001e2019a8001408006490aa8c0809a999bf40050023fec0036,
  0x8020ab014fc480840802fdb00084c801a0800bfb03e5d0802a087203b0000a4804c08e0537000024800208019fd1d894080ee080e74900068481be2e56e8010e080adf5006e7480821743d80008083674b00005880424508b4004c0801f7b004ecc8092080015b1655a881726e8854004e080068300dc98803c08006bb00ab008048080044900fa5080080800455008e6080400800373005b208098386f5001b4080006b03cca8815e08020ed048ecc83fa0802777001578804208326a50000e4800e032d08000c08002690065e0802a205e64006428b8040014080365900057480520800869001c08806c3fb8e0004e02475c004e5f6e38000624fec4000e080037700a9408036080044500495480d8080493d00167c802e4f90080012be3e54003e08006076cd6e88030d75af80066a4bda400b20804d2f0419b880c608002ef006234827808336c70000bc84600801a69001b0c804e0800017080009728e9c10044,
  0x807c7300053c8064088258500003c81040804f85000604800408005a706c5dc806e08024b5003a788036080298300406c807e08000a70b34b080360afdb4002808006fd272ba480aa6f5e60000c253b680016085e00300006c80265345300022080009d9dd70c80060800685050a008030273d20000e080e183002e24804e0802da100b978800408000471039e080c20801645014b84801e05e5e0000c0801505002cd88052080003508000ad29486500d208001c1038340800202497c001c02022c00ce08010c10018988144094eac5000020824c08016070015b8804608aab7500003c800209135800dc033480002409e196d00001880020800fef012afc8022541cb0007458892801360806e810094d4816861f1ac02a2c972b800b408006b90023e0801008003594ac4008054080a3d50045a8800e0800277040b94804212ea98001c080d021000180803c08351710001988038452408008808002cf06fe58804e,
  0x28274008208812e9000108802c080be0700aa80801e080a4210006bc800608000ef054ba8804608046c70063e4806e0a92500024080481d000f68813208001670800283030e45001808068590002a48154080413b01137c801831fc44002a01bfa8003e08000b303242c813c03db84024e0800ceb0145b8813818000136ec2d8830008002f90e4a888136038ba400320800161014998809c08009d910afc0800621ec24005207e2d000080bb30000361e2b6c000409585c000c02baac001e080015dac9c98805a4dd30c004e10000299773e880424058ac0006080dd15001e7880ea0800115192aec803208038c5001660807c08003ad007ae881a00801bef00cf28802208002570201b4800c080738d000e4c8008268ae4000409e997d00000c806c0800cf10221dc805c05afa4002a080035901ded0840208005fb029a04801c152f4c02b20b8a70008408000fb0800283031a89003c22c7700032,
  0x800a570098b881c40b0360023a08007793dcf3480a208006d301400880300802a1d00d1388004080019908006c5011e81000e0af3cc002e0803c8500b71880561e2cec0004362f1c0032080193103019083de06e50c00062b14980046494c4c003608003f131341080e65dad6c006a134070004402e1480022dd8bcc001e02a228008408001cd025c8080327f97bc00120803c0101c92880700663a8005a08003a1021744801203a8c000780802c8702d090809601ef84001e08010a5029ad880e60800b150077bc807008000a30169d480ce08000ef0343a081f65bc404001e08048f70039188030086718001808002d710b3d8801a0807d09002b3480b80801d990dd64c808608028d500234880180800f310016488028045f78022408003d1003d9081cc25a32801b00f3108000c133f200030dca40000122dcf6c003c121e0c0044,
  0xa4f58000608d9fbd00006c808c13709c0060472ffc027066b98c02b098bcec011008158e1001ccc80464514280060037c080008081a5510001e8808208001df076104800c08005cf00c4a48014080111500eeac801c0800a6303a9ec805425724401dc0804645027f64820408004cd011f3c802e08001d301b64880960800455019b548050651e2c001e08003554de9a0801c08004070800443009cd900180dacb80024083300b000090801e0946d40042080245f0007b0803808001612c5c40804808950230000b0800608003772c4704804c10fbb40056570760010202616402aa537528005090d328000a02268c0012080118300a8308056099b54000a08001395e6ef0800e0800623008bac80280ca41c00020801a3f00230080044d2d2800540801ec100f330805c3220a800ac08001a51527c0801202cf4c00ae29a9c0001e07ce9c00ae,
  0x4529f4000c67dd54000e0ab0a65000008804c08031610007b080420826e010001a4801808014a12e9c14803c08001330800337035b5d0194036f2c02da08000b308000df0a738900fe0945ec0046080035f037b00800813583000580801cb50024c0803e0222a4005e387258004e0b2a1c000861414400180b4b8c001c08001af03ddf4809e0608d80016094c02900000c80440833bb300044c834006caec002408006f10048cc802a080006d17a8b880200800d1f0079d8800c080cb0010e07e44c029e0807b0101924880fe081c17b0004e481ec0800a133e55bc8072080006108c480800608135a9000ab48022022ef0000e080214f0090dc805e1e8898000c0802795039540801a081432100058c800a080059f0048a8802a515154005a0a3e90003012b970008c08e508004604e9e400085f4cbc008e08002cf177b40800c080093501c128806208156a90001f480ee,
  0x803e77007608804208009770053ac804808045af006dd48012080585502a30080140814879000398800c02dac0002e08540c7000054800e080b821000268801008021c1060a988108080056501c038801408059e300053080520800fa10022148036053ee0002c059428001e10ea04001c0802263001cd4801243be70003c08003290795d88006461c7c002408001c9009bdc80ae043ea801dc08000d3118c30809a080011b00ed54806801ce7c009002ab5401ec0b134c00b408001910224a4803a080082719588880d2080110b00117c8024021aec00729b056800120c006c002a08136db00063080fcb64b88004e029ed400142a52dc000a5f05e000120800d1301d934806c0800139080018500e55d01a004eb54003028aad4007e0802b1300e61880d208001f704bb6c8276080e43100438880040d91d000a801d2e00014079a68007808063050002a88016,
  0x8021e910752c80360800049076740800c0804735007698800208006550517dc801e08026b30027e8800c0802681012590804608015970021cc8012100000bb608208024022608006608000fb08001f30bd09d0036080057748c5a0805610831c000a9560a00054080010f080019905fce900ae0801e2b0301a4803608085870039f0809808007bb4448c080580804219002af0805a14880c005a16ac5800740800565007cc082980803dcf00045083022a4ad400a608000e917a9c0800e08036cd005e048046080179b005e68805a0809e81000714801a0233f00036080028d08005770061b5003025204c00a01c0d7c006c08018b90087cc800c080004f0800557051ded004e08a3a8001e081a5f70002f4800e080013d0112c0801291fbf4004e0ea68000a2080014b053df480161ccc50004808005950d6c808036080038b0a343480e66ba90802760800de7453eec82ee080050b317a80827c0a5ef8500000880040806be1001980801e0f9fcc0006,
  0x8027a70096e4802404ef840012080067f1586d080d40912e8f0000288022baabb4003208151610005608010088e0002c630da54053a03b200009c0800d691740e88058aa0aa8001254e28c0012046e3000ce0887229000074807608009f56e86c8805c2ce790000401e1c8004a0edcd4000a492f60002608007570719bc803402a69c0032130e28001008c451100001880720aeb4c006e08004eb00a68880640df4a00096080084105301c802a02e32000240801ebb024798802a081aa5300054c800248560000d20801c8b00167c800a1c7d780054789d2000742489a8002e08002b3aae434801808634310001bc800e1fab90005e0ec514002006552404aa3f26c003183cea100046082ed57000744803608000c708001cd1b8149001210323c00240836ca700005480743cb6b401bc260f740010,
  0x3c62c021c0fd4440040080e1290001148008080a58b000b9c801e08000df02ff98803c0970f3b000010808e08001990114248006080023302884880300727f8003e8f6b6400480800709073d14804e08010c1468700800a0288fc002004d0cc002e08043f1025a10808c2269a800349312f0002603d58c007c08034af003c0c8002547da8003a0235ec0008080100f18c2fc8012027b200028078d500038080ddcb00062084740a8a21f00000880400802029009f78800c105720005a0f567c001808000b30aa9ac8006080007103309080da289cdc000a08017d5007308804a10991c02262de2c8007e01d55c02120801df507484880100f0fa800420801087001be4801e08007ed021318803c08000c7080010118a651001403ad180084cfeda0000ad6704c00aa09f8d8001608008290a881c800e08025970008b080660802fb301444c8004,
  0x80033bb066fc801608000fb080047f013e010084080240b015258803c0801c3d050880801a081434b0001cc818603ebc000360842a4b0004b480720283d000780801391002500801e0803c17015fc480160803c0d016008803e0c2daef000004804cbe8b94001808001bb07509c800c07179c007ea017c0008027ab40000a0334ec002402549400a4080db1d0008a4800408127d300165c87100800f5b0029a4800c083501700059c803a0800409026fe88018080018545f168800808011c301a498803a0800059030e1c808a7b9f60008c2215a800100800175011a7880329b5714004c080052f03195c807213d9580006080016f0574a4809e28624000346f5478002a06ff8400063479280006062064000608014591bc7e080960801625003ad4805008003f5689c3c80180800623070c0480460800649004db8802c08026c30007008048089d2c5000050802a080788300068c8028083c9610000548710,
  0x800be988d39c8024078b8c002215ea60000e39884c001c9e05d40002081ac0b0004b880122ccc5c001e0b20e800400987b7f000018802c08051970241f0803c8477f8002a8424d40028ba2ebc002021c824005a1e1840012084da0000700800095080023b0515a1007a01fe4c001808003550e5334806a21733800389451d800fa0800161080035b0350ad00b60801ad7007a3881de0806b2d012a5c84d64032d000826d55ac000e080a59d000a90806606a4ec002e9b9cb800780a0a28000e0819f7b0001ac8022080685900e1d880f0180001352f1b8800203442c000a08007eb0032a0803e01a05c00100800191080019903af15001453a59c000a073db8002408000670b8140800e0800cb50074ec811a080179b0028f0800c08002a1060668802a08050ef0096d4800a0300f000ba0800ec34679f4853c22f98400a29cbb40008a,
  0x8034c9000950802208000ad1aeaac806208c3b15000028801c01ffb001448f2ae801e2961c7c014822ca64005c08003a900791c80240800b893729f481ec081aba90000ec80f611fe300034080044301beb880440801ad502f98080d81eff10003a02feec00440805e6900049c803a08001333194a0801e06eed400146951d4002e024d2000240800065051888817c081153900032082025d6b940176080184906569080ac08001df04f218802a08294400a80807ed300029480c0080074b03111c812c20bc5c0006080a985001dd0801e0800be10049bc80064c26480014080ed6b0001a081627825ac0028080026b0ab33c80840800337216e34807a0800083080008b03d011000c08134d7000218805a08014d5002ccc80180fa72c007e08052c70025d8803c0804b0b003220803a080832d000cb48156080181303ee80822419a8d8001c0800017080016f4b7801017a01b75c000c08001fd07d5148044,
  0x800d1f652e48802c08005bf002b90804c08023c9006c78800608002a1229dc48024080085910244480a2080003d4e780080260800aa919544c84e008000bf0f296c801e080a4b9000238800a0801393000f6c801e10be58002c0800d130078d0807056ceb0002c082fca7000088802802dbe8002a08b62270000b4805a08023c5015180803023dc6000180825ac9000cf080300808ebd0069f080180d8120003601a1840002080044f008e30800c0eea6800b40801039013e50801622d8d4001e20341800181290480038b44af8000a7462d401e808001b704aee481c00801b3706749481ac0827db1000bbc8046081a2db0004e08420044220005a08d63c003808001cf131e9c803a080036d026268800c08004190159f0800c08004cf008928800280a38c001e077668009619b6f400280351cc000818ace4004e0800223080051700a871000408075a1003be8801401a4800018,
  0x8021c1005b1480121e0870001e134a8400260802c0f002db88034031ce000506cd1800052108ec40030024f54000808a96270000ac80840801915000e74801808006cd277354800a080007119f4a0801a080026909784c801e445f7003d20230540088080035f0112d48032080b32d0002188088080007102bae8803008184f90001388110081daf70001b8801208003350083e4806a0803307002af0800e31852400220800cbb01281080f0032a3001ce09b665500000c80aa080013d08ed208076106a34002a023760002c0840be900003880600801675009148805a027c5c026213575000b4056c2800ea0a568400060271f800aa080094f004d8c8006827be8005808001eb08003770102d9003208005e700a5ac80220800eef0029108038942da000c008002cf0483a0811808005db01a13083320801d09004b1c802e08e950000e0800655078ca48042156af00004,
  0x1c0980012080006502c7fc804a0821c4f000070825e08150fd000e6c81da783c8000240835143000338826208000c13ddcc4818238065000240805671000fc880228ff27400060803f6500331880325084bc00161d0b380062080228500634c800a080201d023eb08018084c6c7000240804e08030bf000eac8062113d20005a080208905c6fc80540827a6d0000bc81d272a560001e9f333c006c08003ad9e41ec81260800cb902fe8080f8080118300e51080900816d75000d9080280800925449e20800808006550914308034080019908002b301c2a9002408000df099de080120801a7b005c34804202b24800320801d5d004db4807e080017507a82881ce080c5db00092c83960801241001bd080160801de103bab480120800355007bc0802ad40cdc0014029e840070a5dd64000801df14006ca119f4037e14800000400807087001c80802408007270025c880240800233067c50802c72d10800b2,
  0x850ddf0000b080040806ac901afe88020be08e80066080855100d454813c044694001e08012793e83f880020813711003494809608ad521000028802a08079ab01982c801608001d30265f880080800b1511a6b880645fe140008c0802fdd0019888046080457d01d69480080801c1300baa4806408068bd00a35c803cc3f5dc023c08016d900190c800677b5e800522628fc003e083c68f000088801618c83400320826c81000ec8804c3a27800050080103f1403208202d8ec04014682e6500096398dac01202cb33c01860800a210122a88088080599f000678803008ed580098080132d322448801c93c000003c13a50800261048ac000a080026b03cd98800c53493000d81371600038994d900010639ed0007808022750dd220800c08174a900010880489163980012080093500389480800800a7b00be64803608007cd025138809608054c5000bbc806a,
  0x80375d026600809008007ed0036e08010447e40001801e990001a2d18f4001e0bc4a0002e080e4490012fc801837bdd4002c08001b1cfbdac80400a335c020608024cd06c43082e8094ddff00002080c43848e80066080177b0464948042082a52f000108802c080001322f27080120802c7700c01c8022080a4e10003a8803c066750001a39f8140078080074f0045ec8124080289702748c801404560400425f0e48000401a910001206f41400140805441002d148148085f8c01ec080088305d69c820c08005db04be5480880801b91052d6480440800db738ec24801001e1d4001a0800757008f48800c08002e3080035502296100ca0800b3f00980480e69c038001e0080017f023540807601c1940008171b8c002208029bf04c080803801ba30000408046130004f8824c1f84b001a610e434000408071950037d4805c08003d1026c3c80a008001e705a924804a,
  0x8008bf1b3280800a17cb2c000808010fd47fa34805a0d14880072554fcc00c6080185501f298809055299801fe082e4cb000a248190080759701adcc82841a2d6c00be08cb3c300001880501b1ee800720b50dc000a08002f500c2a0802a3e9244000e08003f505a8f0805a080015d0800223054405006a06a818001202d804000c050d2400800b438c01360802ccf094ec080bc08005ab026f9880700800be9050b98802a06e784001809b867100000c8098080657d003afc801e080eabb0001b880a00801e6d174198808c08010bb006fe0805a0800bc300274c80160800a67306e40817408000b5070a88807408003290228d0840620ba34004e031e7800140805d31002360802a0532dc00280800b51a61d3c80440a775c002a019fa0000c08022ed0465988010080153d02ac78805008004434a8a18802408018c7001e80814e080035b016dac8230162584002a08000c5080013d12f2510018,
  0x80029506e5d480080d74c40058080043f02322c80cc0800d0f0028bc805a1cd1f0039e7be3bc003c080202d037d7483e40a00340010080249b018b64802002801c004c9f111c00320a0df80010080366d0138d880544813b00066080041b02e374806208000fbb4344080a0100000b080006d3e2801001e1ccd04002a08000df021ed0800c0800a81004548808c0a0940000a08151cd0022bc8008055ab40004092d11d00000c803c5bf94400420856e7f0000788008080b06900128880360801241000f2c80420804bdf043f288048080003b0800065169b09000408000a3cf6780804e080716300dbb48006112a28002c080008308001e701e981001207c90c0136080491f0011d0834a08008232630448274495084021c08004cd6e823c804e741ae000180801e3d0565b080060800bb700801c805c025ea40018080b885006b54800601ced0000402455800620801c27067574800c0807d59000b448006,
  0x2ca3c001414b5c4004e08007572bfba0800c08184a900090880100853635000168803203235c00221a82c0007808011fb08b350802608004450315a480460806b050002b88020082c807000b988012080006508002e30351ad004e5072d8001c0222c0001e3b5b24001808554c500006c80320d1e30004208006c50031fc803c04caec008e080050b02e9c8811608003fb6ac3ac814a0800565057d8881da03ca54000a08014210138f0803008012d1171ab082f60801e7105fa4480603f31f402400b032400040800841075504800e080018537e9e0806a0f1f5c005a080078b003b28800608015c5000c6c8078d0742400140800c0700ac1c8072080028d080036d0076f10010561b7000900803b81029f7080960800293017cf480421013a0006608008ad001b3c800c0812e87001fec802c1796b400101bb88c00420800455007bc0802c08059d10010d8801c08006bb06e01080200800481162af0803a,
  0x102df0002e08009f71bef4c800c080138b002364800c08010fd00b39480027235c0007c3eb578011c080446f001850800a0f4fd4000c080095f4c11e4803c5ddfec0512764c68006008010c900b1b8801e0803533061804800aa75458001808007cf00ed788030080099b0c84d8803c080011900fe10801213625400362e686000320825dcf00007c801608009eb0137d08006126f9c009ea58fc8002e9efab400cc0800be901a3ac809206f7d00004080134300118880f608004931b3b1c805417dc9c01a40801271006a8c8002044c7800180800407818e4880100800511039af880300800d3d80f4188006313e24003c080028d00bfac800e08005e703b9d88006a7d4b400600807cd5000244805e12c990005a2bf5e40038080007f206494800c0811861002834801e4628a8007608001079f75cc85ca1730e801d604b0740016038a60001e,
  0x8005c90233d0804e03876c0038080644f00d0e4802a5e7770017e08000c508002a103cf0d020a1336e0004e0461dc006e2fa868002e080016f00a8cc801e0819f0000214fb54000c08141d90022dc805a0800409004cc0801e0800e1d0cc4dc8012080832d00bae0800c56efd800420e88a400066475e800940d3230002008001fd09db1080d62c8734016a08002ef4a6ff081900a9830003e087b0c0034d72f1400380802735003e44801e041e60009a2b17e400388c10f400dc080024b76a12480262117a8008208012c1003e7c809663a2d80050d1370802625041a401b20800511002e008042080dc510003bc8016080026b02e5908044812e18002208003474e755480a808058bd006144802a08031a9000ba08008080023302a17080760216e4001a039970002808062dd0002a081be3af6c401b6197ee80054,
  0xdb4c20009c080cc4300034880202c0ca8003013d4b80076080026b04bdec807e08004692ddce0805608056d5006e8c80b2080684b0003f0800e080146b000efc8052080431f0191d0807208422ad00039c84884478e4001608000a752fcb0803c0800d4f010ba8801e0800f533ed21c805c0fe474000a4b48f0005034cc10002e1c542c00205fd0340034080058102241c806008000b31b1adc802008000490821a48018373c1c007e55b4a003220802a0100d9a480da08001c10bc188818020580800280800d0f614a4880540804601000ab0800c0800355005f2880200b4599d00000880240807655000b30802404f828001c3faef0001a0801a3f00163c8046080094d066ff0803202adcc00400800c9d00714c8030177d5c002c080057712fcf4809602624800a008007f70a7268803c0d07d0005408000170ac48883c6081651f0027e481320808acb00025880440805aa30075108010,
  0xafa76c00bc27faac003608000b5015038801cb59f50002a0805d3d013df480021f4bd800240817edb0005f081600800d2b002af0848e0e2bd4006601ffb800340800043080022d080401003208003471065648010dd4b64005a0801d99002658801402fb600084080127d04440880040567f000e0080102b003670822608003a102478c818c08004c18792c4802c59eb34005201b7b000620801a17202a14800c0800557093c4c801e08003f50f048880042cdf90003808004b11136e0800a9dd3ac003008055c9002874800602b860008c0800757021608801208009a3010a6c80461d0dd8001214c3dc005008381950001f480b819065c03c80f1e4c02d6413b18024008036e9009208805a24d88c003a05dd80001a08005031c821480160800859038d60802a08005db01fb0c80600d2354001a0801183109dc8807c79bea0000c28bb580054,
  0x7714c8006e020e1c004c0800359778c5c8032080048b00f970805a27459401da048118003a080085109b7e482a878042402701ffc0400d88664c400220811e5d0034b0806808002a5053320802208036bb008094800208370b10000588094080077301b39080a808053870005a0802a080143b16947c808408012b3007974802608007f75581a8801c072d80000c04e198024e0804945000b0c801208023b103081880760a1a31b00000c801e08009a908e9808032a3c3e400be135ea0011c080018501f4d8818411e4a001620243b4001e082c7df000360805a08009f5001f5c8056080032b1b350081481708b0006e08174230002ec802a08000b308003f1029541007208076f100e02c8006080b57300b1d08084080445900a888801c025cb00030080543b01ce90800212d004002a07ea5800460804f7b0196d480300804c6700369c803208013eb066418802201d9dc001a5edd500262,
  0x8028ed00543080482bf500002446f398004808012370b2f3880440263e000520801bef0036fc801e4e30c00032024fac00120801597010f188004660ff00060082f5000b60800e590104bc804604f938003c08012c10a8f00802a067f8c00321260c80006079874000cc26b34002e0808b07000948800602154c0038080a699007e7c80780ad8f40016b35770018e05e20400be044a4801a422c1d0012e05716c002a082f95f0003e08036056f3c002208000970800209018211018e118a1404140800685016fb480400948a51000024803601bfc0002047878000220357cc004a565618001604efcc0054080564d00108c802008001bb08003d700e86d004602fc88003c0805b25001590801408000470800125036bc9002234ad6c01340800d8738554c8058138c9c003608869b3000060803208bf34003a,
  0x7a12c4004208003fb010aa080360441b4008408041150495fc807a020668001008004d501a508800608060cd00702c8018081810d002004804a821d2800660fa8ec003608009e3008bd080360803e290074248160133c440044080059903e20c80468022f000e40516a8005008003a9008188807012d728005a211e2406fc0800427005e74801e08000671d11e0802a0803b7100ff9c80509108bc00240db1fc001879504400120838a9b000050801c08030bf0077e880020805ad300d64c80182ff14400280800679278124801a08029470885e080400425a0006815155000521f6044003208003fb6e3818800a08005110284c480548ff4b400e6080023909c5008012080229f002074804c04eb3400b4080179f01e204801a0813373001cd8802ea3992c002c021efc0078080904300019480ae047698069608031450861c4805e08097b10020408018,
  0x237ec0040033bdc00120804453000e108002080ba650080548174080137b03e794805a09947d90000108196080198100eed481ee2130380120080867d000518804e085643500026c801c080224f0c75e480ae381a38005610d444000417b6d400420ff4e0002452aa180018071dd8001e0800409033f84801a08693230001a882d01e8f080198080b7290001e88034097980002c01f168000a0b9c64002a178a40002a0800191053184803c08013bb00f5f4803c06cef400080b86640046c400e0003c080013708a40880300802383000e2880320800aab251524803408025310077c4802a5bdb680026080a24d004024802a08021c10f810880c608020a101304c809a081792d001c0881820f45ec03720800fef0c66e083002f9720008408098e3006848801c080616f002ee08030080dc39000c00801e080103d007c2c80c00808cc5006414800e0fe2580022,
  0x801d2307549880243ffde0002c0800679238508801cc5c9100066024924006c1f938c0030080062f016c74804a28c5c800365bede4004810ef8c000408000e9015d2c80b03b266c003c0805dad0046648016080f7eb001d7080480801ad5006ba08026564a5400ba080058f080094f002e6101ec0800c83011a08809402cbe0001e03f60c002c08000b39d775c80a0080037308003ad008905000605a180006e061e44008e080380b002f5880bc08020fb019630809a0324fc004e09b64001b2328fcc013c080c99d000294815e03090800040806a0002c1b8f18006a0805f77000b3480e60b02a8004c08005170179d0800c0934c8001e08dff9f00002480080800b8d0020e4801e080f0a3000af0801c12d03800b6080105101db3c80840803dc90096bc838413456c0070083f44f00008480140860b0b000194808203d05000080201a00006,
  0x2fb21c0064039d2c00387707f400640821b0f0005648012080faab00060080021f30c4001c080071305c964802c0800259046e8c8012086de41000028804008065110174d8807233eea400183291cc000208085d30001d080540856fe7000238802211a12c00383835e400160804135000f7880300800955001b18810a6bcdec00d2cea4d002a607265c01c008000a31f7dcc80aa0ae790001c08024d70df128805a0801c4b0019a481c8060abc01d4b26584001e085d131000270800808008e1035980801c10cf08003c080143b03f510801a19edfc001208002231e4d78804e08001cf0b75fc800c08dc7c004e2945c801060616140050080cb17002a748058080010f0f84e4802a127038009e0800c890f46dc802a080dfc3001918826e080032901509c801e080083f06579080500800e5900cd108030080b9ef005c90818608024d901333c826a23dbb001e4,
  0x80156504aee08030080004f0bb44080982094100066577f0c00067a5f580324080150501417084720853e0700009c802408968950000548048032064000819a4bc001664c96800621c54cc000a0800c83077ee080a4080298303bbd88006127754005e0c2df0001e08006d900251480261044380066080219515d174803a083429b000078800808004c100bc3880100801549000c18805a0871c9900006c802608022f7048808802e08020e3000b94805a084ea2d0003d8804a094e14005a08074b7000a4080a60756e400920cf3b0001e02c3b4004c0817387000a8c800c0ad0f40002080017f009be0803603356c001e697c28001e080e14f000d6c8796069a500086080275506c96480302b3fdc008e05371800545c9ee0005408bd55d000018801410000177ab2b0801e027f8c004608001c12c51588062080be5d000334802290f900006e,
  0x81bec900056c820e08442e50003188018138a6800740807d3f001430801e0548fc000408009850018b48032039dd8003a08009ef00300c808c051e3c006405fab4000c01cdc4005a080e35f0006488006080374506894c80020800bcf00377880760840ea3000504805c026aac005a08082070003208052080016757ecc4808a08054130109c880d4517280006a17aaec04640800815083e9c801c0801d090f24cc800e080355101291080363699740040080022d19dc3480240e9ba40074080016f02af64801823c41c018c1cf2c401c608008dd013e6080f2048d6400220815bbd0005888018144978003c08002b3005df080365f6124003208001eb026000802876bcf00062080006104f13c8018082c1dd0002d480760800e57038f1080026566bc003a0b24e80044080c3ad000230807c2a736800929f0ca40052064dd00042064f440036,
  0x31f1b800620207a400880808f4500432c80420344d000380800c6d604820805808d5ec5000030802408085d5004bd8802608001cd080023b035edd000c1a42fc009a0e2890014091369000700800047080067f04a1f100f20803a5b0033bc801e424b7000160800fd10024248168080045d00690c80300828f0300051c8200090d3c03160800bfb00a638809e08010c9009d0c8012033ba8001808020b1007e98814e04ff5c000e9dfc400028362f7000300801273017d90802c0810e8000408006a104419080783963c0006e4ac7a4003c080194500352c80160801c8b06aa40800242937c00fa08002cf0f52688044074540003c0808e010005c8802808025e10016f8806c0805083000de080329abfec00ca0802a2500061880300b0aa8023c0801c19034a3084aa0802f7d006d04804c08013eb00ec7c8014080250706133c800a0800b9917e2d8800e4204c4007c9a578c0068,
  0xb9de800900800397838748806c0803b53004280801225dbf400b80efbbc003606f780003e4f04fc00120800061080046902b5e10010080021d23c7c0808a2df594000c080141b1cf884806e04935800ba713374060608017f300524880420800dfd001b5c8004081ab090002dc803896400c000a081cd23001098801e0801c1300897c801808b35c002a080e01700013880740800a9300c080803a6a2b04004823ed9400f8080067907897c8082080010117773880145f6da0005a080069d00be4c80160800d7900bb80802a3065f400a2203628001409a34000540ea65801060800059080038f051b1d00300830be90001ec80247afc04008c2e324c00584589ac003e080087100a6608216082874b00025c809c03f6dc03a80fca6c001e080281b001db080ae0319dc000421f6cc00860814e7b0005c080660801afb05cb04802e019fc80018,
  0x2b578004e06128404d6080035f0076c0800c082e8f5000a48803a7e15e40062476890005e080028d22d2a48074080474b00059c8070156abc00080f55f4000608001f7027a90802e59be9c002a0d3aa0001208079070074f48032081898b00020880308378080042081091b00020c800a01b5a0003853b15000402f84d000143f3c8800640800ae752fd40814008eb4000040819ba3000cd881b80801680060a92008004e0322fc00280803cc7026ab4801a71198800700804fbb00ef88801e08002a5d196c480200807e2f0021f48024bd82b400de08ed0bb000028801cc79170003608000fb016df4801211bd400068034930002e08002e308005fb00cb3500a808002b30e59bc862408000a3031bb480021a3a680028138e8800120803059001464800e08003ad0079e88022115f2c0050080049304282c8034080095f08e4048212,
  0x80030106376c81320802bfd08a6a0807c08002e7052d588488080312100441881140e5270005801ff8000ba08202c3000a2c80748baa0400b808049df00032480b605c738000a45aac4001e01bcd8004808df63f000018800c080c96b002730802c02b978008808074390038e880620800f430017cc8058080036d05229c8008059684004208016190017608040035760006e080227f001f84807001d2a400980800e3b0d33cc8552080046300605081ea55b8f400181f4c7c000608006a3766bc08032081f04b00032c803023b924005a0801d4b01a0f880820819f750000e48096080c77f000198802008040450005a8808a2ba8b4000a0364b0004808353330000608006080080f006cfc808c0b9bcc001814216c001e13d4d0009a0802333009ffc800e069bc00088afeb10002409b0b0500001880440806697000a60810c080a0f3007698831408003d106e3e0804c,
  0x806241000614801c0802e5b018e34803202da000052080bc0300672c803e636ee0004008000ef47652080060f900c001e080015b0800599010e190024080025f077970803e0800b510d72f48136087ffff00010881d408142e10012c0843808205002760800d1300120c806e02aa58003c1f5c700016080fd990026f480081ce9a4001c0800097036c3c80020834753000488805408047b10022308018080004f03514080183bc0f0004e08035ef0037dc8016112c38007e080f7790000fc8020022f4c009404e3b400380804e3700110c80241525fc002a080132702b088803c031ea0001c6b74980030029d1800540802519021c60801e081ad770000cc801401d42c001e080092300778080a803ba100012036d0c002808027170fc78c801407a5f40028ba13bc002c019e940006080abc50084a0801e080084109a59480600818eb700019c8022080a2470094e0806e,
  0x55125c00d208007510695a0801801c410003c08096cb003d98805608000fb080045501ba9500dc08005031c20b48044081405d000194800c2793a4001602c83800c0338dd8001467fd20005808006df437a308078080726700240085c00804f63029f80808808000ad08007d3018e71001e080102b09d74c802a08026b30100208002080018d100da48090080033b23c4ac8084084514f000064804602f7d801921110cc001404b934001e080458f01d8a080340802ce101ce78800e29e904003608b19000280899f310000608002459b0c00ea45ed58007801bb38000a080027708003b900ba0d008440caf404d6080044f1c9810811a08002f508006ad00b73540d208000c508000c72f0b49007252990c007c080def50019ec800e080003d5bfc00805207b63c004408025bd001954801608016f907c93880260801633034dcc80104aae64005c080015b21faac809008b99b100001c8042080151f0428608034080011b051bb8806e,
  0xa2bcb8013e0804739032e7481985fa23402b408000bf080020b15e8fd00d0094d91900000c80ec0800071029adc8208080b8f9005fac802c08212db0000a4804208283130000e0801c0800aed62f7d880a84aafd8000e084339d000134801e080ca9f0004c0803c104f18004e0263840066082f6000224a798400020801f97003ea880160807c490065348008020c7401c601b630007408003fd0250588046041334002a0800de50033a8803808165bf0006388078080df87000388802a158074004e0894ddd00008880b8080006107b558807e02accc00060800ffd20a3c080cc0d53d8001408002e713688081180800c5f06db30816a08075250023b482381a7d8c010425b9ac0016080043f007ff8808c0373c0019814147000480800305035200800a080115f008ebc80200474c400280800b9b87303c803278aaa8006c1596e000040836215000558811408005150f57308096,
  0x167fa00042088d1910000cc8114080d95700218480f20803835000d1080660800259080059300ab45000408015c5001e84801a1f5098003c404bd0003c6d8bd8004608011c500242480421361b80176086e1c00760447300098080013308001b700c641010c0837049000228801e08008ad138c6c80620800d2d001108c0040806661000ae0803c08019150c01388006021354001808001391079dc801a08011fb001fb8805a081006f0010cc8126080c09100035880e45bc4b002940801bbf00111881c8080632f0006f8823a0b22d4002e1b748800300800e4b00b958803c13f7100012080019138d114803056d354000208008f9004948801c3dbe70000c0800fa10081d880901bacc8003607293c001a414f6800045b6bf0002a08007bb002bd4803c0808a19000f3c80440821109000074800c0514dc007c0801edd000ad48006028500012208005d101e0dc803408003fb01590c801e,
  0x7d11400122b3ec800400802bbd033588802c080026b78e5d0803410d7180002078e0c000c08013270f581c801c0804df901311c804208071c3000570803808000bf13c580816e9414d4003a0802b31088050803c080074bda61d880064255d4009e082c9ad0000d08082080012502b26c812023f58c000201dde800487d0bd8002212ffe4014a08004c70e67c080ae5ad1340390caca04018c5208b4000289cb18001e0801acf003164805a5bfd68001008015b5093c788072080059f0ee17c80480802ba9090324803202efc00060416180001c080074f011fb8800e080364f02009c800a5ab9b800501d9218001e058024003002b8a4006c0ae35c000c060c5c00400801dc500264c8198486abc00380800577042bd480d25d698801d8080023310a92881c40822219000070802a7652a4001008acb4004e,
  0x80001d180e40811417d8580020038ab80004084dc7d00003080141a531800060a193c001e08000970d32208078087d407000050804e080151f07375c80361a31e800be096f66f000024803e100009591ffd0808808029d5002760835c08000e5023fc88052d832dc0056464ca80046093d4af00002480060b1240006e08059e900b67480420804eb500316080ac1ff998009e07ced400460816057001a40806208ea38300001c8258020fd4016e0845f00010081f7590004b08054080bcb9007db8801a080095f0e74b4800c0812b69000cac8046405450005a230fac006c080025704671c804ab8f5d000b41a2e2803820808e51000f9c80062021e800420dbbc400320800b5d0518308006081afc500049c8004ae83ac001e17f100003008000b508003d7070aa1001e01e77400080800ac12dd30480c601ab7803e419390002560fc4440014,
  0x65917400061b8f000058088dee9000090804a0899c0d00002c804c08001192a0e94801a086038b0001708054b159a8005e07ef3c016a01d668009c0800617046280809a08007c900cc5481260827e99000600800c0cd668000e0801fbb053dbc804e03d2d0000c08013eb0019d8803c985420000a0811b1500132c800808045d9002e4c8124069e3401820803dc9013b50845a15c864005432d38400b68a3ec8003408001e7492c00805a023b8c003c080025140a73c801208000650b8fb0805408020ef09e08880504d9ee8004c0fc990003233d2f400541137640018080079d00447481140800d4f0275d480fa08003b35cf838800e0800355024014807ec4c6a0001c0804bd90055f880600802ccb001398802c0818f350004d082a4078b28001808007738daa588030747a98003ca233c0002008003d1032f80808a12794c017e08029210010b08258,
  0x801d5303dd20801c0800dcd02cf88802c46ca50001c0812d61000198803e1472b4001c08003a1004d04800c08006fd6cc86480447bf9ac003c25c30400de09039f1000010809c064a780030100002b08000a308d7590048248b78002808066e3015b58803c08000ef7940a08030080044f0175808014056c3804e40800d6907ef908108cfbb8001f20803b450009b4800808004fd00346c80ae4d89f0005e080007f054f84805a080a6cf000e4080560800d2b0072bc805e0801807000eb8803c5095e000201905a0001844f830005e08006d900c78c80cc0801567000d44801a02e288001e080d7db000d648060082b4570001248004bd24240014086a7c000459531400380800e17002b7c80b808044d70233dc80081b99dc001e080013db1cc6880d20801d7101a37481c208021c10013608064082f371000168829c081394f0009a080a00800025d6a22080ce03520c00285e2bac0014,
  0x80227500407c80460818073000570800c080139d001428800c0636c0003c08078dd0028988008080a5d90002f8802808091f3002b98805072eae8000a0806b0500021c8078080217d000b04801208003ad828060804a447c8c00641d6f4c000808014e700a3848084088e6690000a4804208061c701dfa883100809ba7009468820004b1580096080f281000c8c82d008013ff00109c804e021aa0006a2681dc002a080003d4dafa88020080dd3900108880340800d550178b0801e56b3440036143bc8001e2fac540018a19034003201dbd8002808022390b83c880920839db70000948046080013914bff8800208008f50753dc800c08013810078c480160724b00080994f70022208198af0002cc805206f2e8002627db7c007e080199301102087480801e49002af080502f01b000040849861000108802a08014d51156ec803608000970800745026ad9004a06b72c00460c30480014,
  0x15e0fc00842322c401ce08d7ec70000208052080990d0008048008036fac002e0800679c82590802c871da8014808001f70a10b880540802467006b40801e0acadc00120826f03000120809e08015170423c480700f144c00140801d3905d04c80240801169011a6481300244ec02240265fc030a0806a2b001b18802a2d87b4000e023458005a4d2dec007c0800a8b026a6c810e5698e00042d75bb40008080064715bf8c8006038ec0000c08654ad000118803001e508002e080238f00aa048014cd448c001002ea04014008076210003ac8072080cd25003a40804e60e05c001208001eb10c480800a0800d2b0f10a4807828c92c005a0545880020024d580286080006b101dfc84820846927000238809c0804111002cc0800403a7e800201bbd3800060224fc0046080023317e620822408002870060e880e295a42c002c,
  0x28fbc00142746cc008a0800329028910800cabd4a800060813a5900046c8082191e38005c02d73000cc46215802ec657a8000f604ae74005c10886c00fa08003b90ac1e8803609e3dc000808013af03b40480960814b4b0002c0802408010f300137880f408002d70cf1b0820a42fbf400300801fff00075c80660807bfd000270805008011c50098908004080490d001488808c1061b0002408002f9028b38804608008291b7df480aa1a2058002408016eb012f20800a01a7840228080312d0014c48012080088300d3688062b6690c001e0800d2b607b68800c081a6b90005008018080030535297080121f54840024080201b0202e4802a0804bf1000730803a07b684003c717e3400f285534000840a06e803ac02442001984906b0000c08002837eeb988026080177b00d2648004082f12b0000fc80682e7a0400240f7afc0054,
  0x483f8000608006fb00b69c809408012530013bc801208f610005c13dde8003c08006ad004de080de0800fe90084f481b60801499000c3880f608007550071448016080c8f900672080309aa34000184b1170006c08072d7000e88800e5b198400582ee60c0006080051b0209a080560800c9d0046fc80a0080f94100093c801a0b914000400f8dc00024080087100f258804a284584004208000a301e4608154082a6d30001688456080941300083480660801ec500234082a0080269f01f08080140801d1b000958801c0eb02000f20216f40042080166f00fd48805405cb30000406dcc8003ebafe14004e080c1330051d08006080585b00e06c804e0f3668001c080008308000d311a991006c0801ab10558788014128150000c0800779004da88066244acc001608001c1080028d04b601001a080015d08001b10227a50096d9de600016080021d006d448002418730004208186970014b48070,
  0x86bdf10000588046080017f039ccc80562fc950008218543c029c0844dc006a07e2a000d42d9088000c4935a00064d30ae8002608008bf059114806429c73c009e065ca8016e03096400240872e40052080009d016e00808402cf2800445c5eb0010c081782500025880f818467800040c86a0001e075b7c003008011a107b00c82a6164208023c08000d304420080d60341dc002408008c302952c80020801a2d003a288012080286107e964800a08087b30035708020056570001c0806b9500ba18805c08006df7f7ae080341083d8019e080797300081c81d6080ac7f003190806431fae8002a08003b30332ac80260814180016070224003e01e340005a226e9400420804a7d01620880061555ac00100551f400e0080034703ba4480b218f288001e080025958cc74815e08842e9000040836c,
  0x9de3ec0040080036d1715dc811c080b0cf000d54807e01dab801721ae764022408004450044bc804e08df3bb00005080300809bb700d9908064080002b08001fd24f7c9018c08004a3596790803205e264000464a88c001e021fd80084080076d00438080320a19de7000014802809207c005c0c26240208080108500c0cc81c80800b6f8d12fc807408023b10b503480060800191049e808018080820900a130800609dc54b000014801e054f38002a19397c002e0802807035c88800608004cf1cf73480542a2ab4026408152f3000c6c80ded4e32000381452b0001879078000240804e53001a788054023bd0005a080c9af00179c8030223774004808002bd012f1480960801f5100c14080a80800751012250804e4c460c002202559000780800bfb739fe08006a082f400241f2a2c005604fba0002a080121f058904805a6bda4800c6080475d03e60c8012,
  0x80000b151a408146080476f00059c809c3421ac004c085feaf00021c801255ca4000907f5720000834a5300408080022d03a180802451950800a608065710018e480180803e0f0120e4803e56b1c000280802027022a10801e03654c00269c6598004c1203f00074080020b12a4a880460805689004efc80b601faf000a00800b3f00255082b2696dd4002469a0740036080025708e4e8801411e1b0004e1523cc00e8035f04000c0812fe90019a4800e0820c8f000f1080181e99e000880262b002ca2254ec00425d1548007a0800185018d1c803a080cf79006d50801e42c18c00c034a79c00120808c5300855080380800713d93fc080421e2d8c00520c79f800920809463004a3c80180805e5700664c806c0800443003bec80a03aa28c026a01e9180050080017505a9e880360806601006094802a0808dad0003b88006,
  0x80cc2b00169881400b1c001000008824401a8e00036080194525c62c804a080130d00b2a0803a0802ddf00056481ee082d9190003d083dc081bceb001f38800671cebc004a13d25800060800239084cdc8016080316100ec4080140893c8000a020e2c00446d831c000c07312c000408002a520291480d264b318006208007db0989e4800a08013190f62a0808008016cf187d6080300807d33008b00846c08513eb000078801e080038b0dbd4480324a4908005808c8e4500004880240809af70015f0805608002ab1326bc804877df7c00700805c7700876c803204f4b0007808009770117a080180800ffb00103080546bfd68003a022b3c003c0815ba50015cc805008000a708001a5081ed502260856b000683bbae0004e22d4640088028e84004202c730002c0822f87000ea8802208009fd0046a48008080052700eccc800c802594006401cefc007e0800a130075788054,
  0x555dfc000a08000a7b1f7b0803c08105a10053e8803ea82a34006a7081c8038416dac001b23a286c001608001df030e70802c04ee4800180819d87000c28801e080187102e0c4805a4dbe3800100812e47000378800c08019a9005a00812c080e933006b58811a024bc400781f215c001408002879ba13c80300a293fd000014800a08018850035e880260800c89015a84802808000c70ade2c802a16cd58002636a9040024080ec4d005264807808028070097ac80100800061080009703ea6d009eb2db18004208023e301b9c481780800cbb004b3c80ae0808c81009d6882de5dfc5c003c041c8400b42c350c010808a8c1f0000ac812abdfdf801a605144c004850bd3c001808054530007c4800408aeae10000248042048450002c080cb290048c88046061524000871215400180801543000b6c8004a30404010e080064108006b90048d9005a0a6bcc0006,
  0x2e7200036028a54002808007db1a352c801a0621b00048080d66100062080f0080fd3100058086a6073374004208008ad008070c02a559adc0030088a50900012c8008097474000a082f417000408800221256400a008049690047f48080081784b00121481a8080ace100066c805c78745c00103c3e94004802c514000c46680c0032080f9a300506080040800493ae0648802c0805cd7020b00800608199070000f4800a4bde6000aa122434000a0802519023928802008354a70000c8803a1ac72402d247932000a2ae4b2c052e01dc80002a1396c400040802bfd086db48042080ea4d0050a08066080044508006f70063b5004408072c7000b5480b27a6f2800141db34000460807f33000d44808408000fb14f1548012080060d00a908801a080017f00b29c801c2866d4001261690800360800239013b24804411108c001c08001fd240fcc8014,
  0xc40f0c02a008001eb00a4b4807c08f983b000054803e080586d000be080282000005830670805008001190145f0802808031f7003660803e08005fba0d2cc800ac0ba30000c08063c50009a8803c0800013080006b4e6001001213edd4006e057b00002a080260502432c80229cf9d80024080d9250001208036080289701cbfc812e09a448001c0800713024660807a08fc1f9000014802808378fd00012c8044035ddc006608003ad0800557009a8900d608296870003e4807e1f842000180e175000420801619022a4c80b4a2d9ec04d60802b970015888220080074b005868804e01c6ec00a24fc6680014086876b0000b0801e02260c003c2f3734000650be70001002f430003208104210057ac805408031c7002504805ec7b55800320800eef00113c803a03b97000a808006c53cf90080480801517086f1080200916f00024055498002a9efd04002808227cf0004748032,
  0x800527003c7480288f9d54001e3226f8009008007db018be880900988719000018804408021dd001f40801c08334db000198800e02b75c0076028c800066071acc00ba6e7cc000840800f590091c884e602c25c02ae08007cd00a3708078a8c6e0000c080d261000d88801c84cab00030a4f430001a0800469003fc4803a33f0780002085c7c500003480108b9a340014080035b00cddc8064080175d0049d480480802987002a0c806e080d279000188800c080074b038ab0804c086358003e04b8cc00a841bc840078080c1150003ac803a024918000e03b9e400249e869c008208039dd00db00803603f3b400500800b8902257c802e0800ac1003e88807a70e34c00b467f9e40136080050b0469b0800808004bd008bc08024080062b811f888060080240b00719880042cba70001207b93c00300803923007314815214583803ba,
  0xa45e800300b49f03000008802ada548c0024035c140046052440023c077c48033a02fc7c000208002570b0270803408003f1004668802a01ae7400260818e33001fa880581f9758000808316e70000888024081bb9f00034081b428b3d800505584a8021c080020900988080940ac938001ace047c006008004a9212fb4802a0aba30002e0800c0b006684801a0841aa9000080801c080042701f0f8803c08035b702a090803c0b4c48003e10cf54003a0800bdd1277e880420b95ec00140822af300023c800a080118100166880f608159c1000114803808072f500114480d23dddf801f80599d800e437b37003a20805e6900a4bc813e084c9630000508052058fbc0026c03dc00066a4beac001c70e05400260800dff00cd708004080006d0800119035b09002072c628004608016b500e7e4803008000c5080010f20f76d0096070e30003e,
  0x1bdb0000c080085f0b46188032192364002201bbd0000e4f5dfc00240801e6d01ae8480cc104e54004c1960440050083a1570005d48054080e575000664803c080562301339c809c0cfb74000408002950a7ed48018080017b00e994801a0a1385900000880d608004091072d481aa080042d01e0188038104338023e1ee1cc0302040bf8000c28b1d0004009879000a813c140008a080097113d10c80fe030b9000a62721e4002a02a510003808008290972e08004080005904fdb8801e0824b6500048c801239370800260b585c00360802287023e00805ad54a24008a080aed1000cf880d201ebcc01c608001fd011fe88032035d64013e0801df9011218814217b014009208011e70a6180802208937030000e4807e080005338c340805c11fc68002e08005770a364481f8080229d06141c801e080006d080014b1eba01000803e3f00054,
  0x810f0d00180480a6080058f13e528800c04317000f02a1110001e08044bf0010a48002080ae05000a30811e034b3c000205eb5000163e0664000808003ad00fd3480180810f61002014811208074dd0002408014ba359800240800f4f4b0670805a081a23d001f0c85fe0440a001be08017b901ed6c802443858c00167f845000021baab4002808006a302ef44809608008a5003330801208029d700d47c808c0c17fc006c08001a308001af0c51d5002808000df01a3c4805c25f22c008a0802bf30064008028a20f3000120800f2502c694800c082cbc002608008e10341a88034080106900b0408012080098500318c803c0801885022e6c80240ed23400681711c4009a321648013e0800ad900dd7c8116087c8950000d08006027604001c080089b020a54851208002a5015ce8801c080003508006f704a13100c00800905173e50802609a694000c4f4a3400b805e0a40036,
  0x8081c70003f0801e08206990000848024080032bb7a8cc8002c338980046990b7c0056081045300421080280802303094e608024080201d0008588008516268000c082a0d30001f08040a86ed0003825d380014e080017b00f95482cc06a22c03ee026bb0018608010390121ec8066081b817001008806c08000ad08000f10567c1000e08002dd572f84801205a080000608007bb01c34c8022182af00008a1f72000040b00e800c2697754000608077d500f26880780eb558002e08019330f585c801408023ad02e1e480302f5b4c0036a6db18000a080514700389480840809787002fc4800802615c00100803dbb0005c4810a080038b0299d880b4275f8005e208013f90a1f2c80ca0343f800480300d800300803b030004f8801e08001150170dc8012024d38003c08008cb0041a08036470214008a0809301001560805a0816a410004a4801a080cab50024888072,
  0x243fc00080801b25000ab4803022799c001e2d1070003408000610ed648804808537bb000318811608001854fb5b4800408007c900b184808c08b811500001c80720800dd50daf68812402c4c0003e0849483000094804c0e8fa40110085fe6900006481080802fcf0008bc8450080b9dd0013948028080568d02388c802027adbc0052081a7d10000a88006082cd6d00023480ba0800df30157f880260806227017fbc80460899337000090806c080321500aa28805c08059ff0227c0807e086d901000044803c3dccfc0088080003b08002230f9e1d00124a3c58001a165b1400c4037e0c023608012cd0fa19080220801d4b029fdc8080080afb700056c8066028b20003c0800a3d0015c88058081b1810001c8813e15183c01ca080c173001648807cb64c9000f208024670e524c800608008f901f7c080402f394000620827be3000f7c8084080051b0134ec800a24aaa0000e0800b15006e54804c1a2e3c001e,
  0x5f32ec00120238080002080098f71f15c8036080a6c90001a8802a08001012526dc801e85c988001816a438007208005150033448010080a0b5000bdc802c08002e7080094d00514d013008042e30004bc806cc7f77c003c272874007a795908009c0800a7b002ae080602293600004086890b0000488048796a58023c0200f0013c6be878005c40e52002be1b9e0c0060083874900004c801008031270093b480b008ca6400547a9b3c00e40820af50009d4803a08000a308000c5021c0100180eaf9000380800c075b90a0801208002a100969480340800ed100b004806c02021400063b8e3000180a65c0003829e2b002260804459004224812008003d112a62c855a0801d750179f081000800d85031770800208001eb0e71e4802a02382800100518e80084081d8390000f08032081b9d70002e48018080281b00086c805a063fc800400dbb880036,
  0xda239c022208004090ca21080fa0803bc3002ae4800c053484003e1a2708003608159970002b48022080259d00ac6880560804c7900176c80820801c811834c8800258e7c4004e29ee280070094098015e53618c001c0a74e400aa2c8a20000a1408140018080052f0095348200149444001c080082301c7c480740802cb3035adc801608000b50c495081d408014e700157881100899bb7000028801808010af0f08c8803008018350942f880100acf6800660832ffb00030c80d40810f5b0005d4821c15388c0006080033504046080064fb47c001008007cf6f8e5c8018123e4c0012080684d0007e0800c4ee598003c0bd8700036080065500381c805629bc5800a601b60c0248084d54007e08010b123afa08022147bdc0090187b54002a08007613db82880de04350c024e08016af0658908204557c4800640800aa936b88081aa,
  0x37704002c0213dc00240bfa8c004208005290044e0807608037490009b4807aab050000ee080028102b9a4804808001e703d764805608011150064788046080123700684c80083bbf0c0078080016f042c1c807008003371f04648152080015d0145188118ce41c800c86768c80034080031300e1f0805c08001a53867e880420800d0f481d9c8112080102b2d093080c00ac050009002367000680b70e000fc0b1b0803341d8680000e080157f197f84801808007d30db04480340b180400140491d4000a08003770161d0806e080282100ec9c805e080064d0103c880ae87d4c4003e02c7a000420800f6700cae4801c08002a100aee4827c2ab8d400740fd124002206c540003670cf4400021904b0001c080254301738882b80801877016ea88014c028000054083b1890001e880720804109000554801c08070f90043bc803e0800a570095c08156,
  0x801d35002a80804071dc0000180800c070fb0d08002080cabb00049c801c0737c4008c5c817400d608169a50012f0843a080ec5d0004ac802e08000171ef000805a081514500021c8044d7153c0150080f7ff00047c82e206d3a00012036fec00280fe40c0020080035b0194b4803a0800bb79c5ec8800c08004a915fd2080660800049178f8c8044080009d0173148016081cfe5000c6080244a75b800181199b80018083221b0002b8804855c2d8006608001f7020334800808000b502568480120800f7f00fe788052028b54008a08015370816908048080481900276080f20a8d1c005a0800c9500b81881f008dd30f00004880562147440036139a50005e080195b03d254801295f3d0000c0800e57004398801409ea10012407d7d800c608002dd01c22481040265b4002a080025917c840802e080063d003f0c800e0801afb003bf8804c0801d950345308288080e351001260810e,
  0x80092f009280806a080102500ee1480060c9360019a092aa402d4080febd00036c803c08004c700429c802c0ebb340028084d2a300005480568a2b4801cc0806ac90002a080e476c54800f808003598779b8812aba993c003e0801039001a6880120801d8900158c801044bf140032080076d005ed0805e94b504001a080385700584080242147d8001208441530000bc804202011000766671ac000608103f90008288024080024b0800425008551000622c82400fe100006d6ec4e8801e0800233080044500bbcd00ea08002d701e26880d2080183b0326e4805e08035ef06feb8821c022f20028a080af9900049482500806bbd0060e481140868a7700003c803e01aa28003c08021fb0007f0806ad8a14c00680befe4007e30a27000240532e80006080081502d2bc8048119684000a08132970008888060080032911fe08802c30cfe0000603475c000c0801acf00206c801e,
  0xd428d80044025400004e0800b3f1accb4800a06081000440806f790003888118080008b08001394bb71901c809d24804e00c4c080002054a04009a080048105355081da08053fb013a0480061bed90002aa8b31c0032080033b1f6198801e8805f4006c02cbac001651e6b8000e6c7a74000a0a8ca800800800a7b00f908807e0802aeb0025dc8016080058f032a0080140800241010658802a0800b1142124480280305f4001a3b090000540800fa7102d288058087078005a0800eb900533480020808f69000ef080d033e19000cc20cc58019402105002aa080b1a9000a8c803e0800133d0e8c080601daa00002a18000050800061816285400a0804b070007f8805405bfb000380c4180001627d07400202a47b40030080040f0127e480c608003df008728801607b9fc00a208006a1036378c0120800139080024b058fa50012080430f00069080f8,
  0x58f4800120802c6901ebfc805e08fa19b00004880202e72b8009cb08c4000300801ab108422080060814fe7000164803a0800a6f0220e080120426e40044080045d052a3c80100f255c0120080016f08002e701bfcd0062d6385000160800cfb043ee4809601b9a8021808465bf0000e884440800565060680804608003a10d8cfc802c0803b11008314810208003b300a7688028c2b4b800482ed2c8003c034740004239f24c0012b92cc8001e08a907b000084801808016db002124808a0342d8000c0805cf9022e00807a02cadc000608006bb018b00803a08004cf01785c801408123df0005bc800a080ae2b001830802a08060bf000564801208047dd00efb880d20804625001a4c80ce0808a490024e88042080007106034c801608039af000fa8800c1554300042096d5c000c0250a40006cf3a08000c080406700d6b080440800a61014ee8807c10a7300060080011b0353708024,
  0x800b6f4ef99480ca09016b900001882f6c86a0402a002d52c001008023830194948006080a459001350803208009a900b9d480b202b1e80042080043f00540c806e9e4628029e084821100006c80360571e0003008004fd5c4180805a0800047080004945a4350054055d1c000e2e5fe8000603d3fc0006080032b080064100677100460800eed00164480020e91a0001e081429f001244801e641738002a080067f011d1c80040a3232100000c80a2080062b004b7880120822025000d4480980835b3700010482500b352c0042080061f469110847a0806db100e2bc83660800409021990800894df0000100d7ca0005408005990047e8800885be98002808005e7137a18803214d674000c88339c00060806971004630801e0802a0100058480242bf89400061868c000344ba698004408007610077b080840800a97004a48800a01d2ec005a080030541040080320806d2b00946c8102,
  0x200080000a080906d0041648048348f6c00bc06cafc00220c1860004e0801069001b9c800c64c35c006208057050019d8805a03d264010608bcddf00001880680800eed01a3088004037e3001c4080b7ef0036688118080001f0b9928803808001672dc148806c0443f000c0062ed0009a0800fd1260c348060035fac002c46ed64007c0800c73317f9480660808edb00348080e40da2f8008c2715e000ae0a151c03780800d87036a9c803408c09c5000024809c0802c390058ec801e08ad26f000018800e0381d4004208f2e8002a080011b080038f03910d0052b92fe0000208008ad1fa5c4803008031270032e480160800eef001e90802406b148011c888d10005410f118003c194ef0000a7ecedc0084080240b06b3dc802008001eb0095d4800c0c9a4c00400802f0900444c803c4ec90c002c08000c516198c808813e4d40020,
  0x801cf30ca8f8804e0ec654020e03c7e00006080ed6500372c801e080009d03dc3880065c2b3c001808011470010bc809e0bc06000425ffc840054027494002e099f615000018816a27b03c05dc0f754400346ed0b4008a08007f7006bd0800c945af80020084dd1f00003880580802501004de8800210a0840018085cbe500029c80160800f0d014988801807996800120a44b40056080e8a900554880100253380018cca428014608001fd080037701cf6d00ba08bad80016081540100023480382c780c000c08000ad0912448034da2044003c086016d0000cc80920d6960000a080299b0007a480d812fdec00a408053db019b5c80ca54bdc000080f1cd0053e40590c000811620c0046083d97b00004880420f5e5c0012080319f01cd70801201a34c006664db800042080c38300177c80140800cb52c3d5c802a,
  0x6d5f78000e158b24000417928c0020087cc25000124801008000b532c454801206cc30000209d89f3000014802217995801f4036320003a080266907d364843a10b548020e08002510356c480fe8a60e0011208010b100e28c803e08013432e66c0801c08019ab01d328803608002650080f480120c4f6800de08024670917dc800803a3f40022082ebe3000138802c0857781000110800c24d80800401e8028001e096f6e7000024801e08004a31a7f0080380808e7900a8708004080a2bb0008b8802c08004930033b08066080a561002ddc801808031390a18b4800487e34c00145c63e400be0a49b8006603e724003c472b9c004401f5bc0118a1e6ec05fa162738002008000c101fb5880544d2490000a08006d3150c3c8014080037308a53c8030081fc4f000094800608003cb17e02880160809ef5000924802a278118001e08093f70011dc807a,
  0x1703dc001808006850a491c8014080085f00394c80248969ec006008002dd080064d00805500d0081577b000324819a083be1500010080ee080080f09692480da71f17000460805bd5004e6c813a0f5830016618000076621b480180800fe9001bcc8012188af000020c743050000048024081f37b000e9c8154080003504af4c8206080004308000b509b81100a008000df1550d0801a080201d00f70c8024138e54004008001df08002ef0114e5001a06df60000c0848e53000418801e06d3dc00e808000d303558c80381216b400dea65170035e05dfb40030230bd4001e0800815002c5880480808bd5002bf880362e93a400743655ac013c0801c4f020e2c81a408034010644c4804a045200016e0800ef905cb8480b81240a40044751ed4002871e19400aa035e48001010d5c80002cc2be4001608000e503b2f8801201c6ec000e08015c5005248800a0801f670640ec8096,
  0x8000df05f03c80c00c40b27000004807608008ad06cd68803e080040700e44c801e299c90003c080292104be78849e02992c008a0800e710243e8808e080007f08f184800e080a111006bb0801656ab1c00a2caa2e00128069e50012608009715cb2ac805824cf8400626e1170001008026b30620d080300800463009ff0800c032c2800185bcb78006606df7400a40803347003dc48112080003d19e45080fc48c2b8006e01c0ac0078b4616c00520832c630008b880060b300400360800dff018b10802009663cd000010804e081b64f0006bc80100796d402c008018d7108eec80a298fa500072a1a1fc01f00809809001b54808c08b4a6f000094800a10170000180806a910158d0806e14822c006a12b9a000148eff8800f645964c021408000e503587480021c9fa000540a131010000088028386928000e224a04004c,
  0x85f01d00004c80c41774bc009ed19ab005800b13f00188289ac0001c0ecb0800660812e0b000e1c807e080004f0621c08060080585d000480803808014d52a0c10801603cbac007a0800aab006650803c081ecbf000518803c080302300dd00804c0800c5b00b8388012082bd4d0001448038080119b001294801c08002e704584c80081ed0ac000c0800ce50016ac808a080b269000320804808062090086f0803c0802ab9019df880be04e45c00020804f910242788024080e8e10003708016052ca4001a45d4500006232754013c08004250052448002080a0b50017d88058080148d0017e885d60801b4103282c82d81489fc00460814669001e3080300800047080010103a89100145c2178004002ad3800680801241135548806a080d14100036c8018165a14003808005e703887c805408012b300bb3c80d6080008b080050301c59100080d84a0002808000e908005bf020df1002c08000590800623057ad9001c08001af1645808026,
  0x8e8d2700001885dcc08760001408000d3080016f0251a90048081624f000a7880160800dc9004e6c805a5d3648000c080004904cbf080382ece80006408054fd0057a8803c1cb2400026671944003c080d945002c0c802e080429703a920803805a5f0001c0800dc7001848800e0800679011464801e08005fb0144e0802a11f41c0352153f78000e08002e7625f5480660af64000360421fc00580801945012ccc82d8176f2401240800b110039fc82301206d4000a95b18800020c463c001808001bb0083748016080d70b0001688036080a53b0005348018228c6c0002194e4800463935dc008a10b2b8000c08000530800067031b01005c0a1d98003468c8e0000e0252ac003429aedc0014295dec000c0716a400100371dc00180802da908b20c801e031f5000120800a81104e7480321ecc3800ae05410400cc,
  0x41b2b000fc03a50801781d76a8008621877c002808038e107974c808a6067980060b28ac8000609b3c4000601af400014094a4800520801b050123b4802a08000610421e0803608022f700e4e480020800065080006b05159100907097b0000609b654003c0800761014104828804ca8c008408061b500404c80d208002a501dfb082800a839001e21a236c008e0801cb7008730806c93fac800020248bc001006bc4c001203bc70000611b47c00f0080683b00048c801e100001d132828806e08070ab00169c803004b404003410001c912ef648018080003b392364803208036af0019308010080122b002d30801208026810a5fcc80f2a1892800300217580024080018500fb20806609cc5c001805f1bc001c082f059000054806c031614012ccdbe64004e0829b69000060811a08003a17ca754806608000c70984608024,
  0x82cb330002d880100800f6b10ca28803c08014a106cff0803c913e18004e0805093002d8480060804bdf0005d0803e08004250d1f24800444457c001a1500b8000a062f34002c9ad8fc001e080f17b000130803607702c000a0802cad001050800c080043f72fb288032089b911000064805e0800c41072e288006028a64009803cacc004e0c9e0003e2080e16100057c80140805f47008dbc802802cdfc008a5e05f0001208026d5000654800e09977001121f5834016a0800a1f2e7188803408009c7007b308050a8f590011406f6380054096760001008018df055f808048080f6610000f0801e0801fbb060054808c0935bc00d201ab5800760800305010f44802c659c74000c03443c0012d6f6b8005205187c0120d64f64005c0c0b2c02681b6f84026a04a1a8000e0b4cf4001c0800ddb19080c807a,
  0x8007510c72c0801804deb000320800035080009505240d0046a166a0003e02b2c40010080352d00099c800e859f48001e0eadcc0010080580f00891c807803788400c6c464100006080111549fcec803805260c05220b017002c4ba6f2800100800469065fe8804a09ac840016080085300e1a88042080f02f002ea480360899d07000018802c0a5da0007c02d738001e0528cc000c39336c002c5dfff4003408001e722dd3c80a2080127d02a9f0803008012fd04e39080de080fda90019ec801a086db07000080802a066e2c002208015670112c8804208000fb01395c80020342e0001c0805135001ba8800c08219130003f080ec0800fd1005c78801e08001c90120a4802e080b827000660806c08006cd034de88260080016105b6a8868a080610900bb2480180205b40010173b8c0012080025753c5808060072840007208041b701cadc80020425480018,
  0xf9af40058080357d0014ac806c01d22c00480800e3b01de8c80080804c070018ec80124d1920006a080064101f6d48024a0f35c006e08050fb003e08800409186000360804e5300dcbc802c080020b008554810c0801eef001194802a080fa4300021080ba18c714036208038e3002bb882da0802531010dac813401bdac002e0800043062dc0801e1a0f94002a080033b00d2f0804e044e8c002004883c003a0808f7100042080200800ad9072a6080040804efb000d08801a080043f04ec14800a08080e1000690800e08065a5025f248054374cbc00100a273d100000c801e0800565025a1081580800821078e008010035fa00056ca330c000cad4f34001e275aa000940801f670127c8805c100002597af00859e0801163009bdc8018040974004a9251000046080092b002e44801e08cdeb3000018806e6529b4002a080116f08d2988198080a81d0019d8813808003f52186f88094,
  0x4223e4001e08019330ea800818046bb00000c4d48a8003a02a84c0030143dcc001e08000b55ca198802a080044f028224803e021ad8001c080e0d5000210803e0801ad504d9d48076360be8004e0801b911166c4803608f2467000060809c0820aa9000078802a080082900324c8048080aaab00024c811c07995400e801d48401101c5f4c057a01fc68000e0807efb002a64802808003010095dc800e2aaca000c008002f50c08e080d008001b105cb8080129e4e7c00960804b25040470817a080157f002484806608686e70000f080268d5f0c00042716140026bb3c300012a979440016080010d08001390b298100200800653018640803a14f6f4000e08002d7697ed0807837c4c000a80800dd500a0308172080007f12c69c80dec38eb000c80803e87003440809605faec047ac2fce00112a27be400686ec2e4005a7526480006,
  0x801a510e371880563f685c01021419f801d202433c020a0800bf501db5080200d62700016a5af2c00ae08023ef00a30880560ca8ec0072080036d006a88802a45156400301c5044003c047df4000636b3e0002808032cb00111080360808ed30004d4803833788c00a60813d3300016880022ca6a4002e08006650028f8812e080955d008d7c80040800e7100897c802c08107b7001b8c80346ce1fc00b4080094f0157d4803c059b8c004a169690007802b580014a171824006a080074b15ee388050080025105205880160801a0503150c80260803e11002300828e21377c01d40bdb9d9000004801c0b5194001208030a300cde080660800c7750c01c824e08018df00ce1880d004a05800020832e7300026c8064080fe5f000b7c80020801c8b0019e880340800d69008be0803c080074f00793880605d5fe8000c0802cb702df3081020800a61007a1c8008,
  0xa3c28001c08000c1136f80800602c37c002608000bf127ce8802e0802b33002b8c801e0869a5700003080325024d4001608001852067008012080e9510057b480ea0806cfd005748802a0802ce30abe0480a40800eb90028e4803c08008278c1e848082080195100633080720831271000084803207fdf8020a13ddf400ae0800f6b001258804c032ee0001801e5100024089c77b000018806808003f5048a188016086ac9900003c809e01a15004d20801c190a9c748002cabf0800287d7858001a0c02ec008408025e10061648052080009d024a08806c08114df001ec08030025620003c0354a800260d09ac00160800679006810802a0800ed14b836480020802273006f98801e083b2f300040c801251ee18000c083cadf0002608094040cf800e408027b3011a3080120805a4d01c2cc80f60800dc70437a0812008010c101416080de03ad4c00920804c01000500808408070570019a88010,
  0x8dff21000014805408001070800359014df5004269def8005203f4ec005a0801f0f02c9408044088fb57000028804608725ef00003c8072081d09300109880a80800463019f08804e6b7114008c0800d81017d2c80b2351c600054080047f006a98801404cbb000e8b1444001760934c403220800e8700f0f0837808000e98fd7e0801a08013670c0e3c801c0800223007674808a08002cf033720800e08007573b95248064086f99d000054801a080303700b2e8803c080cdc1000730802a036c14006c08015cd00d2dc80120917c0001008003b901fce08030080009708000c701b9c100026b4fac005804ffbc00501641c4005a08008e10033c8802808000530ae378806e082e16b00013480460dc80003021d849c000609331e7000010800a44df0c001e0a17600018081861f0016508098286640014a835aec034e14be50008a08013f3002234804008006f1015c3c800c0fc2dc0056,
  0x8061910197588036344514001208004fd0c4998801a060e7400101add74000636efe800300800e3521a5a8801808007d3007818801e1fe6240002081090d000148806a06084c00808d73c4000403b124006e081728100016081b46141d800780a47a8018808fe86100002881cc08214d30014a0814c08002f5005158800c13f61000640801a110024488044a8de20029408004191d589880ee01f89c0014080683f00157c80540449ec00300316cc0016080017b0183c0802c0774280060321db8002e08018b300099c80fc45da34000802e8ec00e86d4c94011001d53c00040683dc007e0825efb00015080182d0f6000ba06087c0074080217300242c802238f100017c08028df001cb881083e3698011e08005170235bc831aaa6ac8001e24ed6400367b6da0004806e8d00006,
  0x801c130ac82480b4ca12d4004808000d322b2c4808c080909b0037c48456091a3000b4040148003c0c24b000960804135005ca4802e0800059080013d0a6339001e080df330042548036080061f01fbc0801e084b45d0003e4804a080107b0083f0808408006b9090998819808007270025b8803603e5b4001e0811767000d10801c6f3c18005a21dbe4001208010e701c3808018169290001208003771da09c801e02c010000c080008bbd4b78803c080071f33a26080840828ac5000288800608001c90800449027ccd001208026830312788006080081508cf0480c81aead4007e08000e90bdfb083540f9788002e08018a70952ec800603ac800018080100f15b6d0802a080f0710002948036080035945ba30802403d7e800120800d1300132c80320803d6f001940808e03f87c001e08005f30c44288018327ee800241d4b1000020806da50006bc80760800b033ca50080c203a67c039c080560f00070c8016,
  0x82f899000094804e080b40b0030208058080018d00bfd08036086b9ff000024803805b88c00280801ebb10c77c803e01d85801120b6c94003808024dd000fdc801c0802209059ae480180dbc0c0002068fa8009a08072a30007d4802c0d6654006032858c0040c346a4014a6d8798003e0801693000c64804c20000030800071d6b6cd419a8681200190080002908001c1188581013a080033d0595f48064080bb3d0043a4802c080102501d3d483b2084858002c0804f75001b10809a08003a1088dac80780800edb0097d48026024040000c0ece8800480800eb900686880b205f3dc00320807d030064d080640811aef00208880240800ad929184080200800c252ca1008012cbb3b400280802513002b14800c03aa3400f00800ed5000fb480541125b40078d591bc00c20804d8d003a5880401494780002a538840058395a0c001a08004c14039d08096081d51b000a04816c,
  0x8004810225008042080042d00b76c801e29ba40004e07bccc00a20842b2900006080f808001a300e77082440800191098a48801a0843e2f00011c800c08310090000dc806c0813aad0017a4802808173210007748020080010f012a0c80040e876400800b284401e6091307b000020814a0808ce9000ae481903996cc01be4e4f10000a0805713013c4480122ad1280062080a5a30045c48028081db570015548002080006d25f2a0805208041bd00231c804404d9e400300946c1700001480280a574400cc01c8b401b6080067f1c620081520801e2513cb1c803c0804613013664802808093e500021c801e0800d013cc91880e417d6f0015002fc70015808014e3003940815a318a5c00440801079001804802a08024bb007eb080120805bd50134cc802a0830e410002c8802408000b5216bf0801e098c24000c1153fc008801d334000c0506f4035002945c00040803b2d0014c480c8,
  0x80d6430015e08096080098f00d73c802a08005cf335ba08016080067f0042b4801e7b2b38001209a97400141ab5f400d00811cc50001a48002080240b06bf38800a0804a7d007554802a0801d8700e5e08030080006d08000830c81010122059e6402e212c39801bc080267b037480800a061af400c8083e70d00005c831e0744e0008408035d5001168801c0805d6d0277208002080dff100484c802e0800d3d01e000806c082d01f0000a8801e08176f50000e4802c73d9fc000a080210d000a80806202b82c000a080253d04cab8804a0800d0f2c179c80c48ee1bc003008cea4002a083e057000078802a0803dbb01e09c802a080008b0201908012215c040012080051b272ec8801e03d11c007216999800720800a575e22f481b2080026b00638083cc080065b2e69a880041061a000600802abb0a0f20800e080009d08002ef01cde500042f8e5400080800053056be4803c0824ab10008d480040a52c40036,
  0x800acf004998801e0801bd7040614802a05ea580006019fec0002080019101fb0880580802a6b084f78802a080118305b19480180800c892bded4803c0803f8b0045cc8024080085d01df4c809608009ef3a17188044080011b037180800a08017e9004f1480681f608400e80801079110bbc83c808042290286c4809408019ab03a944806208022db001bb0802241f3f400240800f29010c8c800e08008f90184188016080385f03b01c8008080186700257c80520829dd900022880f00821a67000108806208007ed002284803a080564b007cb0801e0801a7d001194801e0800623130c68803208004cd18608c80520cf6300042019f5c028208005270038b880480801a2d20f838803802f408000619e64c006008021fb005d5c80120800509011218834c0800fd35f0a6080443000e8003c08000672805a08166080015d15e7fc816e0801c1914a67880080a9229d000008806c188b70001223df14001e08023f3003dd0802a09f3d11000014801e,
  0x8031d5000f90800c0803dc9001068802602bfc400460cda400032083b66f000584801802d9340012089d9690000c880ee1ec264012e08001cf0283708046080c9df000294806e29e348003c124fd000c00901da900001080c401c93800062012c4000e0800ab5006440804005a2400042080071f29f39483ae02a8a0001e08013ed038f04802c099634500001c8010da64fc0072083bf750001c881b224ffdc0006080017b080033d00f419034e0fa384000c080023908007cd006725000c995bb4002ed7bef0001808000a30fdb00802c080042713cdf8800a0311ac00061af6e8003221509c0006080038f00449880c00725c801480800dbd37f0c8813a0801297004514810e5101b8003a08202bb00041480120b94600008080392f004750804608003d17b138c8072080f293003f60808c08000bf19b7d8802818658800a8196ab80080083bdb50000988070,
  0x28c6d4006e030e08003658c99400ba02a7d8025c08073bd0036f0824e080319104235c801c080152500129c802408031ff00aaf4808c16d55400102c54c401a401dba40090080a6730001bc8156025ff800620800b9302392c801e080170f0106b8805a3aa38400280805d5b0082a4802c9ff73c001608000c123a9c08018a7acf00084080023303cd98809003ba180014372040001c080602f0016c88002027c74008a084e157000170803c0801c5505a3688024081c26d0013d0818008021b5033f7080a8080092b0056e082ca61b244005e1c09b0003c080dbcb0003a88056c799ac00be08562b7000030803025f41000da0470a4007c08002e300fd8c815208001b7b4b3c080de01ed54016608041bf003018804e080161b003714801e5dab6000aa2c91c4001c0802e6f01700480020801271000cd08052484d940048033a5c0036,
  0x9d43f700001c823e0800125217560804402f0f8017208001c1646dc48002710d70004209028c0138080116319373c8378080b6ef00191c8024080094d009fdc800a08399710001b08078080d4c500270080180814500068080224b008e00819c080f0cb003af880069b489400122736a8002c0c2b40002a020fec003a08001eb01765880064c116c002ab3224800a408090230001d080182b2e2003041cebe8038c08019930077808040080002f080020914e20100840801c4f041ad8801a0803841000a6480280800049497244802c080130d074c74800408001cd00870c8002a7e4f000d20800dff096e24800a080a6df00016880b408000532e5f90808408aea9f00001880200802f11068db8804645fc0c003c25bcfc0044081d8a900007c8012080006706a1a8800a0df5840098080245f083b7c8082080001f080010f160d11002a2a3e04003001f884001208007090b3268804a8b415c0010,
  0x1c11c002c0be784001c02edc4011a0803481003798839e0478cc004608014b10042c0808608013490042348012087d68f000050803a3d8dd4002a0801979000e888014443ae0000a0897a5300003c80c013acc4001a7dbe9800606320c8001e0818b9300127c8012045d1804b008000bf02f04880060841d4900029c802801bbdc001e08011693b2bc0800c0e27e8003e43521400ca08005cb0b82d8803c0304e000380ed170000a0833b450008ac830216c1c80004220050007450d728002208020c500354c803299fa0000d6087e9c5000054803801abc4000a8db5b000543800003c18d5880480801597061a58804406019001ea0803a2700d74c811a0335b800440c0e80006a01a58c004e26dd50003c0800557007ae8800242460c00b4080336b0004e48028063474005608005653281b0808a,
  0x80009705af78800c772a70006002e4d00032b5475c00540800469012b2c801208381d10000a080700806785001bc080060801dd70064d4804a404960004208779ad00002c80160802e010629d0843208042f1018a4480383a519c00827f3fc8003c08002e703f2a0801208029c30007d480180800241022adc802ac66fa8000e083d0d90000c4802a080018d1880a880280800869290928809e0800bdd08f7c48048075ecc0084081002d000184801295bdc00036a368dc010c03f05401c4052ebc000608016f9032258800405e0200026a2109c002a0800b5d006280802e080069d01bfe480e40811989000b4c8002077d08004e080630d000f348004288f240014080f971000b8c80120800b9305cc388052080701f00c81c802a080036d0800445005c710080440950006408473cf0003a8800c0c087000e4080608501a71881fa1a2274015a0d5960008008029d5000920806a,
  0x8092d5009270802a080a3e500027c80bc54f3c400280a1742f00000c802008007515604ec8040081167700024c806808043bd00aa4480e4a948cc002a080d52300038880340836ccd0004208006081195300030c802a0c50400006074fac002a1a7660004e33558c003e09192f90000288076088d7c1000024802cbc0efc00d20800dff272960801001c8c0000e0804e350080bc801c081843f0001a48036080011b86b080809008000b34bbbe0800c0800cfb00f618809008003e5193c988050080120d0db6b8815c09c43e900001080d039c330002008144350017308088b87be0008c54e4b80250082359700034880120800f7f0025a48002ae1f00000408006d301da188024080004704f0b080180800059040f80806008106550030c0806619b2dc006c085792f0000b480080817b87000bbc805a080a7290009088052a35a5c004e03d9f800782487d8045208012bf2a84648006108f880028,
  0x8038a7043b348028080102511c22c803c08001af14a3fc80c604ae68015e080254f002764800669cdc00006020e54001c0800ddb3297e4803e047e00007208017cb00ffbc80062ce1b0005e08020c301b8048054711a1400ae0807baf0008d0806c1de18802a80805563020fa8841e84780c002c08039eb001c7c8028080138100174c802003d84c0046081bce3000708802a024c6c001a03e1d000ac0801999028c08800c429a8000080800923025490805202352c0048080009d1010048024080ce2f0065f4809ed5759800340820fdb0000f0800c08013271970b8803806b04800222d09e4002a1c1250008623cdec001808000c111e024801222d35000960640b4003608022f705c18880280802027001bd880da080a3a9006c7c804e0800ce58eb9f88084080e8af000110804808e1000076080c56b00633c803808b0e070000948624081b4a500148c8106,
  0x7eb46c00240800d1300918c805a08000ad08001cd13dd01004a0802c9308102c80ea2038a80006080158f000b84802408053ff00058c802242d200002c080156b009d78803c080dbeb00035081060801079015b94807808021d7141dec855eaa9898003202c084001e15a628001c080ecdd00066080440429280070081ec7f000228809c1134000002cbd98c00180805209007174803008009ad1457b480120800f6b01c8b8805208003d102963480242bfe84003c9b7144001a0847a3700007080060b785400b21cd640008c02e6b8004801ba5801d4084e2530001108016080648d0044348008082231900023c8048080029500b0a4800a20ba7000f8080b855000f20809a0d5e34027c01a94c03b008006f7034eec800c0808509000494800a08010730e2ff8800e080134f02807c808201f308000c08002cf054e70802a40efcc000208030a90077c88064824730001a,
  0x80385f00661c803a08000fb01980080020801a2f0087dc801608000e30307b08020088992d0000d080600804273006310801e0dd11c00400280ec0060082344300030c802a21ff000062080008b02f6fc802abbb20800460818b3f0001bc80120804c8d0037c880a40800653366170801e01b9ec00040801597000b94803672a8c0007a0835d37000044802470ce5c001808002cf01db04801802716c00a04cdbd4002c081297d0045148006381e0000544961380034080215b007ef08038076e8000be08000b308002a1055d350026080cfb5000f68802e0816d5300044480381c127c007608001cf00db0083920ce6b4001e080006502dce080240d920800163c4fec00aa0839a6100048881e408845a7000030809008142a900015080d2811e54000c1deb9c003e0569d80028d9c84800320802fb300fe54802e08057c500073880b608062090003d481de080358f0139808042,
  0x8002830561588154082cec70000f0800c080059f30fd9880ba08259e1000864801a4f09d000940802635014a48815608002a1d0a36480600812ddf00290480d208001df0800427009a3900260c99979000004801823d734006a08011470b45888014080178d01f940800c0701480052080b1410048b480aa0817dfb000c7080a8080595701216080dc080003d0bba58802a912bc40096595f08041009a7a8007e08007510eb1848006055e80004c0800371027768804403d76000420802c1703e80c8042240ba8012a77d12c002a080004f080042d0ef971001408002cf0800445009b790064080002b06aa4080b40800b11009fd8806222eecc003c0800a7b0019cc802a080062f008cc880520ab624001208001bb01590080540802d490a16b880602c75b802c609a04c002208018850538f8801e0386dc004408033fd0101ec8064080089b00213c805c080aa830007c480306a1b4c01c008015831926fc838c0806371008314800c,
  0x8043a9000398801e9f61cc003408008ad0044c48012080003b08005570cff310054080002f11bf38804407b9200058981cf000b602733401000800dab18f4a480140808d9b00c28c81ba081890500115881084ff008001a3f33ec005e08a42b7000018809c01d1f0001408000e5080029301d3a9001c08174a1000630801408026c3000f58802e02118c002c0800d1f00f8b480340802e1f00d3a4806e67c55001cc07fff8009e0802b4b001a5c845c080bfe1000824800a0800061b995508026621b5c0048076b7c002408d824010c08133910000fc801a0800c5b232d2080cc0802b330079288016ae3ef400900802a6b00570c80f027486c0060080aa1500a44c804e080062f0b9c4080540800ed1021d38801a5383e40022080011911b4a080202f6d2000ee080047f190044804401e94c00c608048590003d0802a081ab4f00015480903cad44002e68f2e0006808008e9004cd0827c,
  0xa9ca401ac1bd36c00160806fe90008e880361215e400082b077400300800abd4df5e4801c0840651000144800c0254040020c2a3ac000608177b3001c40806a081fccd000bdc80120800b938370d8c0480803cf7002bc880320801609000ecc805403145401740c2a740142080060d1d2440843407e4b801b408005db06381080ba0802333000924808008022bd000ff4800a078f180072080059955bf6c806258da40003a11ab4c002a0805bf300fe88800c0b7ae0005a080056502a9248014133dfc002a08044510038b080542264180024075ac000404a0ac00036080051700566480aa1abe80000c0e6738003c01c37000e44c22f8008408071510048e080880800985001d10813808028d90011a08026026084001208024af038a5081380806ef9006f40839608a803b00001c80820a989000360ea8ac000c380000396d6bc801a,
  0x52320003808013070999708082091b9c01440801ba701de74809e09e3180016089688d0000e4800210aac8002e080006b0b7624804e0800463035a00800601b7a40114c0123c01760801f1b02516082b0ca3380005c0800cf7090098806406ba00001a08096ef00157c80302ea7ec004809c687d000014800c0801733027224802a0fecb0001008006530400b080d22a4d4c026008002a5007f3c811e1190100036080ec5d00026480502ed71400a2083ae00012080082700289c8022520ba800202512a800180a4604700000880de08051230061e4800a037ed8000243d55400606c00a4002201b4b00024080122b008328802c286c1000604bab500414080013701d0c882e2080159701b3dc803a087ca41000030801804a1c0003e080018500aedc80400800b1b2facfc80020800025080058f1214c1000ad7b734005a057eb8001e,
  0x80119b003d9081540800eb125c7b8804a0800e277672cc80180bf9cb3000004801e08008ef1b16e880404583e800320806593023674801c253a64000e06ad5000a80800bcf03b480804601a4fc007406cba401f608e620010808270bb00015081dc080025190c7e8817a0839a1f00013480b805970c0042144cf00032084279f000224805402eeac004608055fd000378802409ee50000c080013d02203880540913557000030806204015400c40800b6f14f93480e0080959b008054806a08002937254f081384b8e80013e0a5a41700000c801a0f1fd0001e0811bc90006ec8006080094959bbb8803c08b743d00005080580274e0001a09263c005a0c7108013c080005915f9008168159c300048082021b00012081ce0850d8500009c8290080486d001324801804e3ec004208363f5000050800c0801693100058800c15ce000028bac2700044080281f002e788064,
  0x533b8003e8d752c005863a2cc0066d3b2a000780b84d0004e260afc00080cc82c00223c0240003c35dfd8002a0800815adfdb480ba0ef880018005d780001808010fd005df080540896fc7000018803c080018d08001b7023431006008e650045c0801105023a488216080be75000bac816208029870c15d88020187028002406ff40006c0856813000038800608019fd0ecb4c801223880800120bfb6c003608047fb00071880580801df90285a8801a08027b300262c81309515c400621c76e0006602ffb400060819f850000e8805408002a5010fa0813cd28928007a080006d08001392b5fd5001808011ef000f04801c1abf8c000c0807a1b000b1c80780937b3100000c80ec03d4b4005a0814f570001b88016082971700018c802408064210048fc810802411400ec8e928c0034080265300099c800205a1f000b49d4878006c,
  0x7505580020080006b8db7e8815c0800089ccca9080a2020d4c035e9ab7500060072e70006608175330001d4804ea73898003054385800960800259017d2480200800641007a6c81e443dea40014080049d003f748072404888000a080004708000f104a61d00baaf02c000b008021e902bde0806608012533fdcc480640800bcb008b2c804801c56c00241d9d5400a40839d75000254805e25e510001808094a5000240804416c268000c0488e0000c0808b0d0002c8801e7c7014003a0800da3037008805a0808bd5000c8481400805111004a6c83180809e530002ec84688d9fec00162dce88002c7a6ea000100804253003180803608064f100060c805611d4b8004c03b3d0003ed9c2ec00280800c11684894805603a918000a7dea7c0038100bc400be04ffc800080800c4150fab88012091dad5000014800c0806a9300a36c803a,
  0x800233c3d89882c208035a1062c1c81b208021c10485c0802a0804ecd0008b48010080305500ac44805a01c638003c0800df300d7a08008080007f8d8630800a6c9084001a1a93a8007c08007e10043b08006080072700398480ea08003471894b08014a8ed980018080e8070002688058081dee5000528803006f7f8005608034370026b4803ccc656c007226b180000a080096bcdd88c8020080008908b40c801c0228b4009c04311c00a8080122b012ef480fc08009ef002fc482c0080004308005bf03b5dd00420275300036035dbc006a14a15000c80b72e0001008001b10fe88080c0080015108001a303db01002603848c00a0080fed70016bc806e604e38005401d2d0005e362afc002c08153b90008bc809cb7b1ac007e08008a5001e6881b6100f6c001ea2af0000160817ff9001a94801408051e30005d480c408003f1080051700891d006c5a2424002a245b080078,
  0x800d030026ec802a3384a0007808151e50005908022080cc41003474800629bfe00050023fc000b84aa930026c08009a9003cf88022446acc00020803ec90005b0802e8995a4001808001910b84dc805608879800700802c8700118880240800ab5010dd080b008016bd0035f080180803445058b40800c080dc85004e98802833bc88017a080067f0027fc82f40807207003d8c80bc129e8400460da23800020804807049bf4805e01bee8000e0800175080017f01c9f5024a08015c100f04881c8aa5128004a0293840064026634001a080010d080014b25ec69001e0e2a5c0012080729b00bf78809c0800b2d00431080f45b2d98001410abc00016080783d0009fc80060801a5101e1688032080092300d78c8054080a98b00019c80044c0fec000e0814e2d00081880e40626b0009408006231c3b1881c408004ff0be1e0811208004bda2ca14809c080dccf002b5c80300805eaf02571c80fe,
  0x8001f30bca248006068118001808001f701684880140800d21004760807008000670800283112981000e46f4b400220801b0501866080060807a050011c4802c08007f70250dc8034028ac40356080c27b0006e880ea0800053194fe4c0a04020fc01e6080402b048798c05675b2340054080010101891c800a080069d3558608038635050001c08004450500e8800208001af3fb30c80040829459000da4800c67569c0032193570003c080d7ad000118801201d0fc007c08049d30073ec80480ef42400ec08076b7000244808ed7023801b82a51b8003a080c7d5000474804a0f9aa000780848d0700029081b40710e800440800755093f40803c081bc770002d8807008001853496f882b2ba999c021e0814c63000268808e080042d08f0f4800ecf8b30001e080068500da2480640804bb5007d4c80420a8ac800263016f400106d45a4013a89efd8002e03aa7c002c,
  0x80004f0468e882c40817ffb0002c08006084ce4d00004480100802287005f64803c0800cc700378c80b608004cdd8b470802e080909b000444808c0800ce3032a5c807c,
]

theorem S0 : RSFrame.seg 52999734000000 52999734998504 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100410411051114514555511555514550455515455550555544511455154455550414554510514555551154514555555455515554555555155555455555555514415514555555554555551545555455555555555555515555555555555555555551555555555554555555515555555555555551555555555555555455555555555555555555555555555555555555551555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999733991808 0x0 D0 7555 = true := by decide +kernel

theorem F : RSFrame.finOK 52999734000000 52999735000000 52999734998504 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100410411051114514555511555514550455515455550555544511455154455550414554510514555551154514555555455515554555555155555455555555514415514555555554555551545555455555555555555515555555555555555555551555555555554555555515555555555555551555555555555555455555555555555555555555555555555555555551555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999734 * 1000000 ≤ n → n < 52999735 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999734000000 52999733991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999734 <= b) (hhi : b < 52999735) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999734 52999735 RSData.cov b hb hlo hhi
