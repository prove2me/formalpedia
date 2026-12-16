-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065240
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:43:00.352534+00:00
-- url     : https://prove2.me/submissions/02bb979d-391d-4a68-a6a2-3c4e04ff7d28

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065240. Every even n in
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
  0x374a000361dcae4013424181400640800047554e5c8036088129b0000d88044182290003c0845f0500018880340535b000e0081319900035080a203884c00225762b8005a0a9af9100000c80120803afd0008d08032080009d26cb24801002460c000c7c03bc001e0e9a4800b4080023b20535082dc0800905030e28800c0800259d3db80864417ae6800181b9bd800340805179010ce08026080282100771480122a39b000341166b800440801f75008200803a44c814002a0cc1c8001408005d59e1010807808345250000a08058080020b023430802a5ee624003608004070eb590801e080b6470004a4800e08000bf08002cf034479006008001156b07f8800a18be44002405652c002c08248ff000824803c30b2b4000a7f1628000ec72bcc0096080134301d93080600800a7f004f30802e0808bd9001e3c806e8e5d2800722f6234161e,
  0x8ff50033a080026b013434844008803b900004c809001b434004c77a51c000e6b4028004e19891c001c0278040114136af4000601da60000208019b1004034801208000bf08000c101fa19001c080d55f003cc08068078ad000a01cc2f000264921f4001e2d953801180802669057fa8803c248880004e080d7cb000174805a0715b0000602b134003008069b5002d5480080800c4100d9e480d20e8c10003a471d7400240818f6d00018c805a0806a2b000a20803008054d1010ec0805008000716e4b60804808003f5023b3081780801aab078960803caa22d801b00a0518014c053e90001c180000b6fa938c4f40800089080046305cad100046a084800560934ee1000014800c085525b00007480344f75bc000808017bf0031548028027e9400661ce090001a396fd4001e08000950346c0803a028314007a080059f32ba18801c,
  0x270fc023a12522003f00821563000b40800812f290001804400000be08c1e4000808006c5004cf4803608118e500033880180800d1f8b7ed8802208e149d000024800808006d30e4bec80180cd269900000480240809f7d003f3480041438d400263ce798013e08000d30c34c480580a1a40f00000c80060800a6100d38081220803fbf046354809c0e46c4002208007db00624080060419c400140800f2907a06c80760a8360034e080094d01853481d00801ce100deec82aa09de900030080154301b2d0800c0802f7500b1a8804e08008150027cc8020080079f07295c800c03656c00ba0808c81000470800c028bb8000c7df200002a1b3b74007c0802af1003c248092080080532ebb0805e080067f365ebc809202a61000dc085a04d000048801808067df000d688020024bf8003a08003fd0099cc802409f2dcd00000c8006bb65c000440811cff001898800c2896a00018,
  0x9aded8004e080763f000f8c802209d5973000018801e01a6ac005650cd5000285cc6a0003e3e7ba4001e1d0a68004e0800fd1001b44801604b4e000fc08000df070d5883a809c5b80098128618006c2565700030088aaf100011080102da2900038081afe3000460800a081a25100047480c60fc84001ce0801a6b0010a4826a08003e50c76b0802004abf0001e4050ec000c15bca4002a050a08000acc8d24000e0839bef0001888036028abc009c02531c001e080a6df0001e8803c080016708001d3014061001608000d3030804801246923000380801c19000d60800a080002f08001a3088c4500c2080baf1001fa8809c04535000ae031cb400168ccc88004a082261b000a24805e10cf08001e08004bd269d24820a080d0130029b880140806965000280800c073af80030080026902a6e880665697ac0034463f740120,
  0x800d010047d8805808025ab0053888030082098f000258803c05b3b0008a0801d2300ce6480361abb30019808002e7271e6080aa0706fc00700821c5300018c80740ef414003667cdd8000a0801ef70ac14c801a02e370004806a18000706512a0002a08259f10000fc8036084f4630001208090080003b04aac080ec62f6f8007e02313400420e94080148b4835801dc01ff60026202093401140807e47002ea481e2269410003a08200f90001a4801228da78008c031040001807be50006408007cd01da18800c0800f4d02f7f0801a0801d39069014803a08009d90061c881b22a92e4007e080dc9f000188808846e10800300fd1280062080038b047e6480348e6374001a180003505b4488016081da070003848008075ff401cc08007e100600c801808039bf01ffd484760808441009728810c416850005664e8540036,
  0x800419006abc80722617b002940800a31340e78825e03347400020cfaa8005ea2c6fc001a080a53500615880905747d8017208007f70035dc814463c624009008000a70386648002806878001808014d500b398808412fbb0000c65d7d8001028e1680014080361100eed08052294ce4003c080010f18002480680819d9b00041c804208006175b9000803c080252700453880305cb678002408000672b3e20805e0800cfb001df480860800a67144758802a080875b00892c81122ab82001940bfae8023802bdb80242190ef40088081d49100015c8014088c49d0000ac803c0800bcb00357480060802b69017e58801603caa4002408010930692f4802c0fbd1400c0080091d06367c80060815da90005f0800a0c9b1c01261000007080018dcbb0510030115ef0005c232e28003c08000c5039280804208005770033f4801e01d740003a0819ab700015c801a,
  0x2e1240120080539900092c8028080013300caa4802a080041900e8208060080022d1040a0802008001b7015fa0803a1814c4000c08006c501104c804e0800a63002c88804e0824bf5000dec80a2219198020a01b0b4015e080045d2194d8805204d00400ced8ba08010208001cf069574804003e39402760809031001578809c0542a0002c0802fdb005c38800a0d77240006080092500d128801408017bf0226c08016080435702439c8014080009707600c803c080df67002d6480480800f530010ac8016080080f4514e881d40802b3f067a10800203c094001e278e1000b421ffb8009a0810cd3000a5c819229c25003c25bd3d4003c080398302983c8058080043f08005ab0081250062088436d0000208022080119b12864c80241d7f6c002c080727f0050ec804e10000114fcae080900801bd103d7008018033b50007e01d554000a01ca40005a306744008a0442080042,
  0x83e3f300009c809e417a90002e083f3a10002f4802a0800509080063d0041a100141fda880154080125f001590824808021e9002900836008002b302a74081f82a33b0004801984000060800f5b17f264805e08007371c2b588008102fc80010080078b1c3f08803202dbec00040802d1f0048848020080b0cb0002d4801c08427cd00018c805a08090c10001b080060801aab02bd648038081555700145c80460821cdd000228806c08000ad076fb0801e08000ef07b1bc8012058c5000d2090423700003c803608058b500d1a0805608008bd01825480226caa100062121c64044a024338015c0804c61000b60800c0476a8001e083f2cb0003d4800a0800a9389c0888012080b875000ad480180dc5cc007e09fb14f0000188072023bd4005c0838a0b0004cc8058080864101416c808440358400cc0c79ec00320adca8004008009f50020b880622b24c400ca01ec000008080076d0084d08036,
  0xa2d48006a080003d0a8294806e0809463001c7880820800cb30040a483f2080605301c45080e27eacd400a206e3b8002a33b1b4002c0800c9d002cbc80de03034001c0080006508000c702d6c10068080093508b370800c08020110bdfb8801e0806caf0006c4804edb340000822a138c005c08005d103e48c804e0abda5b000008804e01d61400280803feb0006cc800297eb780046268224001a08015f7001a38801637ef9c0078080049302be6c800e069ec0002e1a9ba4002a08007c902faf080c608168c500056481ac083bdc02080807dbd004f1481bc08fb5c00f608004434239d881c219f20c003e828f9800300820c93000218802a0838dbb000064800a080048105f910806e0801003007814805a991e20001eabb1340012080071f00b300802208006f70098f4800c43f8cc006e8a7bf80010080258100ceb8804a2065f4005a087f861000020800a,
  0x80f107000fb4802a048cf0018806e480026276980c027e0200c001de084789d00003c82000804b13035fe4803c082792b000524809c0802ba50188cc801e0434a8002a08e2c40046080015d01b558803005bde8007a0800b57001f54801c076e84000c080032b00c3b480020817b390001d0800a08452a70001748024081ef400021dbe10001c080c6a9005a488054044790001e4b3aa40062080006d080015b08c691000408039bb06ee688050080060d004ef880d607b39c03e4038ba4004a864da0012c08005512b2b9881ec08030e50039d08028a0dca0002a098dd8d00000c80200c3121f000004813208fa8d1000028804009d576b0000188024080033b5f5aa08018a104900074038f68001808008298caba88010081b08b001e78813a08027c50010b4804658c308004e09b55ab00000c8042035088001e08020ff03e8bc808c08024df00cc648016048eb80008,
  0x80df3d00120882620324e40018d1871c0048080075701ffa480440800107011fd48100053e5c00c208001e710e0e881a8d7f7d800500813481000c888012c37bd40034080037300a68c80980809eb3005cec80f40800493041f7c800e08017cb001498807805bef8007e0800cbb053404805a092cf8002e080032908004a9004ddd003c081c39300023480060469380002a21a6c00100802da10229a4806608091c10106088260121e6803b20810d9b000c848042083d2850000f0800c080144503fbb8805a0802ba90a3f4480b60801cc9002fc8801c082f5d30009008014b3eb980064080521f026e5080a80800f4705c1c08002080062b003ddc802803da940014080af990040f480120c9860005408130c100065880060806d5d015874803008016db04cc54804c6ce7fc0006257bc8001e08005152e818c801208001750844c880b40292e0000ca518d80030089f280050081831f0008188052,
  0x20afd8004410eaf0008208000470af10480a208005650036a8801248b82c007a080535d0002b0801e039e0c000603327800600800167080024b023c99007eae697400ee023670025e021d5c001408004ff007c848012080dae900014880120800aed15ee4c803c080059500cb5c804e100030500a070807008006fb00e79080a4bb3628004c02de1002ba3fe4d4009a095fb80210396228001238a8f4001e045f48002a08001a59dffbc807a08021b5000ca0835231cfd400020800f5b003ec8809c2678c0004008001156aac4080140cdb38000408002cf095a30801a0bcc24007e0704e0001e0805f47001b1c80047ea68c003004d13c00740801327053744802211e2f000020801849017fcc80060801795261b0080d0361f20003816f7f0002204ece4002c080562f0007b4802408003cb00734c804c09c1d8900000c81d6,
  0x2a1e000200800a990137e080167f08cc0030080078b8b64c48032080024b080045d008e31001808027a700094080040808215002958808410d5b0000e08000f136226480040804b3b003dec802407aa5400320801087481820815096b5400274132fd800720800b8900161480200800f0d00abdc803c08087dd00046480764fbf30050643ec9400640801d6907530c800c1c839c0018080d48100081c80180802c39007b9c801e021d3800540dbd200002021154003008016ed001d4480841518a40010130f740032d4297000304f3a50007c44aeb8006c02aa8000e60802359034a6c800c34292c003408000a301fcec8014087ca6900007c8102304b68017e020a54009e1774f000b411f848013c02a390015008000617aeb9081460803b590007e480ee03ef280054081ac330000c0800c04339800a4080a64900a0608004,
  0x92b44001e208236d500121c80d00800175010cd4804804113c0008080dd57000104804e080156702b5e0808208005a7030dd480d499288400162f8e18060e076c4c006a08007db00208880861b7a84000c0a06ac006a19a0a0004e8e0704001a7a1910001024ccf0001225896c0054603534000208000e908002d706dca1000a219fb4002c49fd5c00460800bc3001908806608e2e3500003c805408039a706b0c480300801a69034a7c80740ba31b3000004824608005db077ba0800a08003a129b134800808030d70153648004080014b288e7c802a08006550238e0801e080b91d00033c804201a9a0000e0804f250004048058080146b0041048024022b84007e080094d1034d0808a0804627005124836c1e392401740eb1f402062a02300010080c707001830800e1a8e2c004208913210000b080060800bf502fa948054080064702a67c80281001040126,
  0x80203300b4a8808c080227f00238081cc08012d123ed8880080883119000028802a080038f0046f4804822bdc4005472b074002a081fee3001568810810e698002208b38db00006c802a04047001e80800445004280807071dea0000e080015d0dde6c80040801a4d006ce48006074d300072070e84000c08005cb003a5c8068136f0c004e0897b8002a061cf4009a0800ffb05658080380801c8d001b10819801c6a001c208091bb0007fc80120877323000028801c08039790042008018080038b023070805001d750002e08023c9010d6480ea0807a23003300805c08f888005a0800c730026e484fe021748000a063e640050081df1d0006d4802e08000e502df4880241161c00018082be79000150807e08000d3342bac8014bb78dc00a6080001f08001e70b45a1000801b6b00010174ab0001414c1f8004232682400161ec318001e0800db705d6b4804e,
  0x248450002208024b5000d14803e0834dcb0001f080a008100b50002708012080771d0002dc8014080560f002504801008001f300b574800e080061fb7a89880100800ce3033588807e08001c98bedd4806c04c2cc00128d56d00036080ca01000ccc803008016c30020f480500800c6d0024ec8120080031304685c80480803d9100cba4815c05fbf4064e0a2dc00042080146f00f44c80220801acf015fa8806004ce78000c0800989225ae08002040714000409e16c004808002bd5dbe5c800c044184002401f56c0038082709b000194801c08000490d383c802a82f128001ea9380c003c114594005609297800e4080028100f38080100809faf001e60806809147af00001080960800101acae6c80a038d264001a153ad0007c08032150004f8802404cd70003c080b2fd001308807208ba6400c0080091d084a4480360813c43000468813a0e1764023207f35000fc,
  0x5f140007208005950a5d54800601cf700052086738500009c82c60801e71003fe08490402900005408039250439c8800608562ab00021c8008080156500211c80162d0a50008aba7344004a0800ad934ae4880340800a7f004e00803c88b2e8023a38bc8c0024080165500b7fc80140551cc001c081ddbb00060c80321a08e8000c07a99000540800da301e4e88006080005308002092513cd003c04cf04002a019bb00052043c8c00a808002dd091e3c800208000d30231888006080963500042480d2139a980012080d6a500038c800a0800d3d00123080740a267d1000008804c080f5f90000f0822a03ccc401d401f85c01ce082b9d30009e88234080aceb00323080180d6b2000100801237266dc0801e4d241c007e0800ae58a9498800808cb885000038804c080a37b004aa0805c0800cb300129880ee3fdd7c00060800293009cc0801232c70c004208033eb0208988014,
  0x800199a77180801e62f88c00d242de600060054ba0024e08005bf2ce46c81cc787b8401ac3ae23c000a01d34000200800119080013320b701000a0800e5901ac34800c080050b2d82d4803c0800269032f34801e1af7600050c00c80004c080062f378678803c080480b028cb08020080055d46ea1080180803df300040080ba08014b71377ac8052080e2ff002898800808012730478d880544453700054b3fd38003c082ca250001f0800accc00c004a3999f80012175354007c10b7d4007208009ef9fc228859008016b50ce07882225a3bbc001808012fd01f3e4800a136a40001208001a308001b10b5465006202ab18008408002832b65b0801c08041650131e88038081918d000518802808007e1356b0880960287dc00620802a83003b0880b208019ab02763c802a022710002408001af011568802a0803c5b04f5248018060e7c0008713dbc003a080005908005f302a8a10050,
  0x8394f700033c800c0801ec1003444802a0802011002688802a0821da50001748024080138705b554806601bd8000600800c5f1491c0805408004c70c8ef880060ef6f4002408002810af524800608a7879000078803e081eff700041c803a08012fd005208803e02c734002e08038a7000450805a2ff91c0042080033d8600e88044080d98b0002f0807804db40004c31ed98014a0450540018081c58500044481640dfd840006090b30003a02f25c0026029ef000340801b6b012cd8808c03d990030c0802a6501c01883ae01ac1400d002516400060804819000ab0802a065cac002015644c0030080035f080045d00f85d004608006792a7dd0809650f0640050080123100116c80b8080019118f0fc80740df4e4000a08000b52e34e880500800175013bc880128382d400723693500012861e24002801b3b4009608009a959bf50800c0800ec30087a8800c,
  0x433c80072080017f080035505853d000e080dd690002d88006126e3c001c0800481004d34802608038d70148e8800c0803b530012d08034ccb0b8002c608110000488a1d8002a048b7c00ba3acc80015e08005c90ee96c81b601b9e8023442893000ac26aeb8001408006ad1f57d0801808004b103c4c0804608081bb000da4802008006076f6ecc803a080010d00f300806601ec6c00e40801ef703b60483b0081a2f3000194804c0809a9d001ecc80361fe198008a03c30c0048080010d07700480240f6fe40054c64104000693a308000c08017b9031a1080620e76ac00100d8cb4006e0800e3b042250820408016eb01e0c8804e0bb7fc014a02e408000630e54c004e100009507ea1080c60809acf00044c81260800269005d08843e08004fd06f914807808006d34561548046d66e60002a080a8c70012cc805a0801c270eecf88012080b1050001a48030,
  0x80003d0654f0800201c9c4004e080038f1b73d0804808007c908f8a0801c02c268004aaf27cc008a8f950000282135d0005c3028a80076073eb401160800b7b004f60805e084e1bb00009c803c02051400180805c7d0058a480c030be5c0020841b7c00d808049e100bc548006a25600008a0ad824008e08007452bd970813a09533a100002c80f61eb7d000220802141003b1c802c4f2bb4012a08001eb060180802012b0c00042212804001e08006df163a8081c81843d00022080139d0082a480540ea4bc007a048d100030c088300058080944b002d00804e08006650034ec8036080fa5100046880f60bc18400140800d13009034802e0bf898007e08000fb080013d3c549d006e08002690126b0804808010f11d212080a098142000660800125158994845e08099ad0004288076080227303035480307b20c4000e0d94b0001c,
  0x8002c50081c4801c0a31f400f208001b108002510784d900040800257080032900b3a100080802653004610800a082a41f0000548002b237c8000a097f413000024800e4b45680040080003d0971b880060cd944001e080006d02eec080180806fd301a85080aa081ad8900013c80700333cc02400806c2901da2483b426a95401fa08005fb0503008090080074f004ea080100800c2f217a408008080002b080040f06cdd1004608001af046cd480320802acd071cc0801206fff400220801d8902b15880740819a4d0014f08078080000d16378080640801343032d4880e40849b2b00003080f60723fc003807bb240054080615700277c801203ba080048050e18009ad054ec01104969fc004608009492503c880200800557014558804806c57800460b685c00ea01c6c802ca080787700174c80aa01e34000120a355c004008006d300ab9c80445b65dc00120811ce9001e508018088ffc30000408358,
  0x1f5cf800661df494009c081c8bb001144800c08002ef036f8c804208004cfca8878804040fde8003e08029ed0054bc80823fe718007408004bd9de040809025cd20001c6625680014080008b0205c0800a0800ac1001884800652b720000202527400d6043110014a155d0c01f20e716801140800c6d029df080a23bbadc002698cfc002ca01cfcc01380554fc012a08037f7039df8804282401c002a083e6a10000f0803e07013c0028c4a934006e08002a50800377005a99002a0800185080080f00b4d5002e0801529009768800e08024f500181c803a52f12800620db8e4004808070790086bc800c08005d103a04c8076083f0e50000908002088f24004c08004cd0fa1048018c89694006831f94c0142080064903c2d080b6080024101161485bc3b4084001e0800ce3004dd080201a43b0002a08e55c025e08042b50008c0801e,
  0xb008800660864a1b00003c800c0800a99035b5c803e661fb8003c080102500bb00810ca9c7b80002085d3c00300683ec003c5176e400063c94000036080077900262c80120801aa701ff908070b5a85000020804e5f0021ec802e08001b74e6e70805a080051b027dbc804408000e908000fb01aaad01f008005172bf5e4802408012470056f480024ed1980082044d0c01880802ecd017bb485860804813002a7880202553c8001605550c000c03a83c001207950000242e77d8004208000df08004bd029185003cd41684003074334c00082cd65c001208035bd0021588042080100306f104803614675800400804ed10008b8811608422710000dc816808009073533ec80ac08c8bc005013279c003419db2c0032080022d0bf638801c080082174f1c0802408fc88000c4ed4a0004e097cd2b00000c802a080008b10c110808a0802e3700f504804a,
  0x40bacc000c0802405000b248040080062f8f007c800c080ac5b003444800e0803aeb0026d8803c0800301004f4080040800edb0365e8801e072594003e082869d000280803408002230f3c18801459c2900174080009505ea68807e37db240036ad966003a8080a5e3008cf08148080134f0d5540815e080155f0cbbe4807008071830121ec83060800aa90084d8807e0814b190005648030461b5c002a08087a1000258801408000fb012ac0801e0800d1f00b66c800c08011270acad48006081813d00016080408cc9a0000604506c000e02def800160456e4006e08006410fd1508060b7f6b00004080159b040bd88006080399503cd5c8008b60324007e022870005e06b9ac004a080040734eb0080640d2c18002a0472a4000608007b501d628806e01b38c006c0812fcd00023c81cc0d902c017c080a85f001c4c802208000ef0d8e1081e80800c5b00848083e2080170f0017948072,
  0x1abc40022098485f00001880b00802f5700861880040801069017b80805a0807d750005f48084080298307b2dc80321415e0002208122470036e486de0546600012042f540044188a0400460d61e8001aab125c00640d26fc000e08333bb0001108010080007f0800199081091007e4f16f400442f66fc0016080749b0003c0813a75fafc00220800e27300d088002080135700e3e4c0580811b0d00153c803c080085907f554802c0575cc000c1837b4009c723ddc002a149ea00024581818001061c698006e02cb4c0022080402100f408803c080125f04e720801a5f2b4c00b28358480048059e080036082b3570000fc800e05549000760806719001d4c806e08770e1000028828008002bd00f61883fe08016bd0009f4801c080022d008b7480140818a5d000794805243bd98002402dea000060800f2503090c800608004a90a0b188002,
  0x435c800100800137162498800e080011b0800151017b7d00040803611052e3c80f6081f3bb0000a880e00800d3d020d3882b229c3440034080003d080047f0428c500e4094ea95000024809c01ec2400242d4d94003c083bdbf00021c803208031670004d88028035e08004a08016330058b4803c08000c74ef664804c04635c002006c1fc002a6d0b2001d4080251900ca1881b66f0b4400160801bd70b22608006084625f000204803e08016db030d188046080a3f100a3d4802608050b7000b00804c11059800060800f2900927c80660800b891c7310809608053870010ec80c608003fb0527888368035f38000a02a38400b04420cc000a03be8000de03a584002a08118ed001e308014080046908352880ca0894b4007408049ab0071fc80d2080013901c0e880e80800f4d068bf8801408073e50001f080940802b4b003d68807a080010701053480a204fed0004c04aad8000e08092750006bc8078,
  0x80f8b300041080586d6920004a034384009608007bb0153a08034083f9dd000138803608187370004bc82b808009a3001a94822e08002f900d38080560804dc9015bec8048c3184c00460804d270135d8802a08000950b457c801a08007610097d08028bd6de0000c37a2f8005c080371b03c7f0801c129af8000c080033b23a6c080120a7814002008002b300aaa4803c0f9a0c000c08572f500005c81805aa42c034e08003590c2f90800639220400d208020ff000c8080543e6128004207687c03fc08008dd03387480121d1448004c080018d38bf2080060801cf9000a14800c08002bd00c1a4803c58b7d4004808422b30002dc803c08007d3002d0c803608000c7015ab0801e03ee14002402298c0018080095501d0dc8090080207d12b5a480423c6bb8007208025e100066c800209a850002e08001a512294c800208022a30f3530804c09bad8011006cdb80018,
  0x800d3f002de4822a11a820000643fcfc001002403c0056081063100011880220a56d1700000c8042706980004408003ad009488801042a36800560eaac4001e217eb0005201d67c003e08019b50014b080466436a4004e146538016a08087350017ec8010cf770400540800b9900582c80560801b2301216081900675c00248157810011e08016f907a3dc80180a45c6900000c80243a03a4006e088895b0000a080160802f41002424805608002abbc79e88010085698f0001088056424294008a097bc8004608000b383a4a4807a082c159000a78800408006490696608266119014001007175400ce0805d6d0090888030080d9390001e88028081b37f00091881b2ae3e7400a2080cbb3001f00805808123dd001650802a080155f0054fc8006120750007a0a905400100803ebf000504803e02a76000406fdb600056080023b007864c0d2,
  0xd47980084080486d01360081380807993012d1081000e08500020080b4e50005f0800a08001010335f480020823a830003388012c0f74c00340809b9f00045c804ec8efb0000201bc04005a09d9e8003a080020b19ce548062080eedf0004a0802e6a15740026080155f006808809408000711574d08014080c4bb00066880d60808639004d7c80fe0800f47004a8080cc080a9a300410880ee041d84006608017cb000e40802a080bfad003cfc8042080071fc3d188805c0800a6f021010806c02217805280800301080079f0082290036adba5c00f620521000340801ca300a7b8800802cee80004080008301b510800610a61c00360806bef00acc880aa3aff3c001cb7882c005c084f59b0001dc80280f471c0024881814004a0801529002f3880d624b91c007410a18c0076178fc8015e02ed6c01b4080077304eedc802471094c00920654c801a2,
  0x1818cc00b008000ad01d11c8052022c68003c080207706c660800e08003fd00536c807604a8c8001a4b9904009c080aed10034fc8012cd4d6800f60f2ec40006080df1f0024d0807c0800199040d88803c0869e27000060803e38f5f401603f936c03326188c0046808000650da4b0804c43b108005008090c1000968801008024a1000708800c0800335028b0080260800cc7001edc80165395c8007a08015d7036aac800a08000f1138d8080060805db900549c80021fc0d0003a080107b12825c800e0802417042b20801c023ef800604908d800e05ee7480030080055d003fe88096080052f003e44804e072a00000a0806e7500053480a2080458f0017e8805408005c93bdc0080c68e1394004e08002a12bb858807a1127d4003a08403000726dca3400a41a207c03e80dc824007204347002cc080a1fb0004b88034075f300044,
  0x84690f0003108012170bc4001c104b8c00380800257027794809a1c28d000a4080127d01d4c8801009c6e37000018806640a9ac001208448250000d8803808000ef08001af00ed69004208000e50100cc807c080c575003b04801e0800abd3fdfb080363ab48c00680801237062fec804223e55001d2282804019a08090df00042881a4081a2eb000310814e0ad24401ee5b99b800c003ea3800222a3dbc008408003050216248008224efc001808000d301b91c806408178bb00096c8074068b7c017e0800b6f006ea0800e0800ed103a76c801c06ad940006081dea5000300800ea22464002e1b73680108c4e6d8027e0a2162d000014839a01a2c800020801a87002adc805a083089b0001108064080392f0188b88030080008b08004ff01c2a9005c081e45d00017080280807f61000420803203740c0028080048b0031bc801808034910623c4803c04a7fc003e06e4880016,
  0x1db2e4001e0802345005640803208032cf0153c48004080aa4d000d44804a080028d0093408028080155f00a7108524080a52b0051f882e09c574800140c74c0000c080846500029880245c1b200034080049dcc6f78802604387c00401de1f400920800fad5ca928802469e6c0001e081b1c300065c8036080319103c7e88048080063d288e08809051b1f8000a88c404001e080008b08000df04a9b90014027a90000a08130e1000c84807808068ef0018fc802c0658940048919dbc008ed6d6b800740800337bae080806008cec00010c54ea0005a08080bd0008ac81e0080016f49085482e808013490c735c816e739380003608002a502cebc802c556f4c002a4337a800660800b9903bbac802a0801105076d088004080c6cb002f408056136ad400be0316f801b208732130001b4800621b3c8005401d0000046517dac001e08007e100abd880a4,
  0x6d9b80042043844001801bebc002808500770003548044080059f00616c805e0902619000030804e0800be108a324803c080fc790024b481520801ab901a24881fc08014cb283ec0814601b49c006a7bd0e002060800cf7093284815008f84c700001c81980e9bb4002808055c900044480440800d6900b0cc801c080154900b91c80320611500090082c6ed000350804264052c0022080406d000af8802a7a2c14005a02a720000809ab700076ad550c009604ada800122334fc006e08005810216f880b806061802d208009ad0047e4809a09be500110080fe690016d083880800089020a0080540ba3a8000e54dff4000c19d324003a0800fd900dcb080120ae63c0020115dcc006c07b584006408017b30339b4804e2c0490005604a73400d2080eac70001c0803a1871dc0044080009718a8948036082928002e,
  0x1d0b8000140807f43002158803a0804f81007524801a55d9f0002401e7e80114080071f07c9c082500301e00020ba3820001e0811d65000ebc80220b9220002c31faa8001208281150006a4804009d7dc00aa0452f001c808001df01c70081980800043062c9081ce08003fd330914811a1d5c000084080044f01c588802e080003d0491c4801e08009fd779160800cb97858000c080038b0075f080064826640054080138b0042fc800608001a3069ff08030080091d1edad08032080135700435480f40def3c001e0801e25022d88807a02e114003ca8ca54018a150558000c3727b000140823167000ed88118027a3800da080f409000a0c80220801c81004020803c08341650000a880f2328cf4018a0fbfd00014088db05000058800408001c1240000806c40b9d8004808000831f6e48804814d708001812fac801c20882489000054800e,
  0x803659000aa880880807f790013f88054083e75f00021080020800a97a957c4801c0800e7501e4a48012021b1000620648a40048ced254002229629800302a3738000683c0dc00204861c400ea0800c0b635228804c080001f080008b164401013808045ad0390f08096086d08500009c81860800d1f02197881d408005c90548d0830c080041bc442f880e4133830001a08021490f28ac80d8080616f00062c801211bfa800520803551013bb4800c0803b71032de4802006c93400640800e277351d4804e080015b080019101018900386d8f2800048131b000020ba36550000048018c736b4000401d3ac000801be540018a517a400cc081023d0020b48034080754d00030c802c1177dc002408a6ddb00006480520589b0003202738c000608164e90002c0802a0800aa909291480720800af340e158819e08000e3080011b01276d03700c162c00cc0889c4b00009c8012080006d3cf2d08018,
  0x8001190448808002130214001208050e300ecd88058080045d00fca88036bc385c0062082a755000458805808410b1000438801203789c0036331ed800300994f8004e08009fd0ba294806808006a300fbd4801608024f50006c0800e0803ea10584d480280801da70171fc8050080644900bf448322080177700a5f0813808008a5002280811408012310cd3f8839c38af60006c08003f10d38d880620811cb300031c80400805f33006c24802038b57c0004bccdcc005008280d30002248072343fd800120802da900213480d208053450003708018080747b00704080280800305004f508014081e26f001a38800a08000bf0194f480080cc2bcf0000048006082d953000158804c01c50002702b032000c808305fb0000d0811438027800760800dab244764804408001bb080072700bf55003608012410791788088080074b10777882f631700c000c03299c005411225c001208005d500512880e408009a31b2060800c,
  0x1e954001408203d100025c806a0800d8d0803408048100000b3f8f10801e0800e5900177c8098051c04005808009432672048026080002f172b688004a239c0004e0af6bc000c08006ad03b9f4801208021b5007578801a4d395c003c08b19c000aab6b28000c0800469048d50806601e894007e09bbc8003637fbb401f2080409100f0788282080162507fbcc8326036c08002a08271210000648094073b0c003e2aca10000c080362301752880108b414800361f938c0012080023b06097880a808016bd0b2b48802c08005c951c440801208011a1006284805ea057e00036084c4950000fc8092057af0006008058d5000410802202328c002608b0f8f000080804208000df08001b10355f500420800fd1156e4881022f7b5c045c50f67401ce0805f110004608046020184002a080bc23006e40803e8795e400123b4ce00096672fac00fa,
  0x81390c00660bc250006809518000100d962000302aff0000420800cb300b28c8062082f2810001a8800a0f7df4006601dec8016208001af2d1e84821819f9cc00ae06e45801e080d4180088c7573802c00837d7d0003588052bae76c0048082667b00027c800c43d04c005a0993a800120800b2909eab480260e43b8001e08648230001f48082325de80002085bff3000034800c080191502d64c807c49545c002a4b85200018cb5fb0002c47db18002a08018eb1a3e84801c080893900027c804863b33400143bcfa4003c9689e4046e370600003a02b1f4017008000e50800335015a55013815626c024602bff000360800e3571176c8016080008308000b55f9809002a080008b0dd7e480080817761000c94801c08143230006e4800e0d636000340bc9b8000608062dd00594c801207dfb80006,
  0x80003b38c16080140800ae52cc8d880520801bd900912c80021090d0007613ddcc00b60db00804920801a7b001ba4800401f53c002a08011c31f64b8801e0858fa300003c80a20800a4903a39881be0800257006b0c800c08004bd1026c4800408016690162e4810e66fc0000143e3a98000a080580d01bda4806212d300001c08005ab03a4588020032ee8001230979c0030081ffcf0000d4808e080052720faa88002081370500241480d05e92b4002608646f30000f880161219d4004409214bd00004480c00800a390179bc801601d2080096080b7c100156c8096080f8cb0009c0804808007ed48f63083140800d3d00195883cc04ba300010080485901d790802a09204c00060801e89000ab0803e0418fc002a080021d052960805a0f988c002a08007130694b880885203c80066292d4c00085497dc008e036c30009e08000c5080074b01c3f50018080aaab000be48004,
  0x29710006408062ad0031f8805008dcb8007c081091b000e70808004f330000406ecb8003613794c0110084047d0003ac80640800265007314816a080082300376080160197f4006208007e117b61080d212ca7c00b208000e3040998800c080048b00bf70801208008690d72bc800208187c9000958805a064e34002403a6dc0022440b080038367c88001013da1800c2122a7c0078080017b08001df00db2d00220801d951ac220805611e2dc03c40f234c01880800b2923f4f4800a09b0ca90000188008081104d001228807614cae4003008082b10142ec807202476802062ad334003c0804eb500ae4c8040c6acbc001a08df571000050805833dfe0002a080006b02c9ac800e98bbd0010c0805441003f188042cc300c002c08014d50042d4800c706f54004608004bd0ae6a880300802da9013e188014081bc91001430804208004ff00af048016,
  0x25d02c002e051018002c0800f2907565080b481b368000a100224007826388c00240762b4002a0803ea1000fa880020803fc002267ede0005050d04000280801fe7007230803e048184018008e40bf00004c80640e055c001e08000490500d0802c080243d0321f880fa08005fb01479c811c0802e9700087482b21c632802a40801ca503e0408066080283f00b70c8036080804700fbe8802618fff4008e25a9a000064c8f9c002a081b2710009c080a80c03f0006e0819d6500017c801e042bf80028080068300f4388032543e54001c0882801000144800211e5b800124f795400060801297008078805a07fc84003a084fe2300003083ea2007cc004e08007450236a0805c030b68003c33181000300cb5d000c609f710700001481440804d4100d9c4809c08001c1d4042c81ea0801d0900a7d0806c57ea480014,
  0x4a0ab00018080330700052080460800a3d00171c80420801ca300de3080083af40000461a459400504bd9f4000608009590756c8802e08002e7078d5c80540e6214005a08000bf01b39080080800295218b008030080183b000fa08012080df99007394803416c4ac006eb11e0801067814c400b0a60d5c00520800fad00d09880e64a49bc0076080384700045080200800463555f5080340801ab9001cc88006cd46c400866c2f30008e0800ec311dcb480c22377f00064081341d00013880a208091c0512054c20001605213400080ca90c002a08044a101d0b0808e02103c008acbe2600054127098000e080031d00b774802435aeec003c081365b0003048036082e417000070804c08004fd004968800e08001f310b67c809a0803bcb0206b880060801d410392dc800c3b88b400083180a4002a09ed40007208004bd003064803c,
  0x86689c005e08000e904bbe8805a12cb34005c2f6fbc0022080055d0088f8802a080cabb0013ec802a08034e1026b2080ec0d4a380004080684d000240805c080058f08006070038d90024080032903214080be280000541aec480300a7697f00000c801401e94400720800c950168b880520806e150037ec80140edf3400b20800fe9024a08806e0455e4000c080937300025c804c0f05dc03d803e4e40116080022320b6c0808808003c7004ad081560801bd100c864803e088378f00005880ac1fbf9000ba1ed14c019a1558880018474748000a3390e400120807a570034e0803e0807a6501137480060f98f80048059428003008ce8800e40bc7e0003632dd3400460bc62800124d4aa40002085862b0000408052021b34007e080009508000b501806100c004e9600110419e0000d60932dc03ce06ba6803b215267c0002,
  0x3a9e0000808020510007d0804e86857c0006080b43d009c38802408004690ee2a080180800e0900161080240800c41113c08800a080227f02f79c809e043ee8001e080386f025964809a7fe94800a802398800300801e2b00f1f8800289330c000c08051470013fc808e08002410a50c0808012ac40013c084bb80092083084d00011c84967b00d80060080052701b97880322feb7c00d60800fb500f498828e44061c00260800067029540800c2df2d80012080003b06dfc480300826bc700070480160800f290022388068996b980042d5794c0070080062b0075b4804e021048002c0814999001b70801e08067ab015dfc800608000ef03bee8804e080094f1f301c8016080011b1cd7c0801e080545f02ac24800246da800024163d180046057b4c00a425f93c01a208001334bcc608596080091d0044fc80400803ebd001fd480381bfa6c0054080090530dce48054,
  0x80c6b9008e5880040800d55059b808044080bc3b00018880340805fe7000450806810fdc0002e08e3d1f000024806e081363f0021f880360d5acc00180802c87005c54805a01bd18000c0800dd5009fa0826209b34c01ca0801607066f98843e080358101d0bc8018080083f02851c806401a22c00248ba2d40006080001772c000805408000ad08000e90779b9000e08079ab009b5c80fa9084d800302f39880044024b200036024044004c0d1f64000c02088c00960804679000438801e0caecc007209e8080008082b24900006880306e7ff8004e065e8400100686f400727195c8000209c8a69000014800c08023f90198f4800a292488005c2b7200006c082dca700026880c6081430b0018ec800a076f98015c080011b82c2f081800806c05016ef0803c40084800305e6848004a4c30e4018a0801a23000b708360080006b0543f08258,
  0x80017f00e74080223cb91c018e0800c7300466080a8080a7450007d080284403400018061c5000240425b80014266ce000280804937020c10803008005e700f930804808000650800175445b6100fe0808245000f1c8028083d1f9000624806c080d0690021cc803c087237900015c802a0801471005070808a08267ef0001ec800c08001fd1292dc800e08a56d3000038800c08098f9003a70810208050a100b68480060800335040a00800a0883aa700002480380800dd30056cc80a0080102b57fc9c800c0800db700384c80140429ec0034080260b011784812015d4c401b601f068049e05220c02646a8dd4002c0800ffb00499c80066ff98000040a8768000206872c0036150808001040e3180008461e58002208016130162cc8020687704003a8248e000260800ed5022024806411cb140078080214f00d2b480265cdd30002408540a70000388042045614001e,
  0x4c1ccc008801f29c001a22622000066e2f1c000a080c98f00078080620812f9700038c806008048310016048004080008b0b7bac801e0803b0302ac18800e080016108002d700faad00c00c8bdc00120802d6507af6880ee080141b001b6c80081a54ec000a080007129aaf88014081d2ed0000b081080802851001e40847208033250004ec80680811731001c4c8012080903b00d55880120433b40022080316102a18081ca0802b33002fb481de350f70002ca23e6800040803635010f50803c47cb980018111ac8003c08018c10018f0801a42184c0064080351700135c80fc08003134b65f4800c30000035a22b48092080069d00fb808022321bac002043b37400220800a93820f68805ab2980c001a508670003a1087ec01822c1c9800181d91c801c8083b5b1000298800608029e90a528480cc49a16401b4025b9c02de08007c32c9ef0801608006a10285b48032,
  0x8032ed0032cc81da080249b06a9c08252080260f09f76c85ce0803aa900108080180802479004590800c0804c070003d880240801fb500d1108014080026903dd38802a08233b3000a6c800608003a9aac078805e086336d000054806008003471d94fc801a0806ceb0003f8804c080529300c8a0809e78418400224d54a00038080016f0371f0805a0808ef70002ec807201ad080046080015102d5ac803c8aa9a400240aa8ec100000c801ebdf690000601aa0c004e037b48004e08003e52d6b1c800e082ddaf0000708018080697100a180804c7386180096c4874400060801253002670807808006d30ee5c0803206ddbc00164695300066066b1c00860800aab08921881b408000d30216308258080015108001991479c101a408010850037688236083f07d0002448054028ff4004cd5b8bc001445aaec00b408004250076ac801c08016190169448006080014b08001b1074779019e026bd4000e08ffe0001e,
  0x74ba7c00920801ead005b1880fc0637c001ae080232f102e0482460593e8008a19c34400300a3e6c00480c7d0400484175ac009208000c11c57a0802a033b3c0058080028d00a794801808003f522c1348032b787c8003605dbcc001e02186000220802b6900ab0c802603ee900016b695740014028f6c0052080071f0813d880ec080042d64730081120806fa301254c81040806c8f000e8c85c42f77f4009408971f5000054800c08020290080ac803008007d3092f94802c02b51401d4080771b016d1480120807c190051088034080037714b8608014083cfa30001b88046080195b000d5c806231c17800101f2dc8001842e688000c080002f08000fb308041006e0855da50000dc8070080010d03ca5c8006080036d01f188806002a408000e341b3c007c082216b000ad4801208000d339be80802c0632c80004094c20001e080177b0044048038,
  0x8006cd00af2c80983f1984004842892c019c08008e90036fc80e6080080f05a62080f4080015d02b248838408018070462908192080023b058c148008163a8400169c3ab00008025ac000782a2050004c11f778001e03e67c006e080048b0183e0800412e208000e089dbc006408ece97000024805c28262c00120c4198002a1887bc0040030b7c007a08004b105fa508036139acc01c801ba9400a2029210034e0806ac1000eb482c20801a7b0154b08062080b417000a4c806c080037155387c8012521dd0002207872c009256271800f00800095080010d0287990042162494006c05741c001002400c000610902000060800347080041b008afd001e612df80084085a301000030800c080049d00a2488060686c5800120807b7700bb148036065b38001e57b76c005c088f4d10000ac801c2ff1b401b0,
  0x800aab002d7880080873085000178803c08c5389000080800a0800ad90095dc805c0800971002954800c08012b5015a9480060816d3f0000d080040800d870187c880120219e400320800dbd006400800408001c103eb3880180800b5701ed68801a08282f70000ac801c6239c40012080038f01fc98800e08087c700067480420806a370002f881568c2e8c00240c31b850000048018080013d01813480340bcd9c00a4357a84007208b8200066080c9410003f481a208109030016b080da08001af47917c808e0802159065a0080200802077000f40801e080732b00444480180829da300016c80a608065ad00037880780805d1900fc4880680801b83013d488036608c14014808000ef4bede4801e34afd000320801ba70018ec802a0807e9d007678801c37d8e000540816ba1002208801432a130010c0800f170143b880c8153f5800300205a8001c0801f3911aff08050080dbb900049080166b98ec00140f1964001c,
  0x3543c0044080e279000134800a08000b308000c50a7c71004808012df0178808008080033d25b350804e2bd55400660800059080007f034d3900105803c8005c0800287008110800a8eadb4001e080002509bfa0800208005e701f934805a080038f0076b8806c0862389000050800c06a7d8003c0805e8b020cc0803a0811ce3004074800808023d5001244800c144e84001c0806bbf0063e4803887b4f4007e08029ed0c6980801c08003fb00b8c880b608000ad03064c85500c876c035c0802ec300ec2c80301fb37c002e572fe8000e040f3400cc148eec007608008bd9afb78801e01eb7c000c03d4ac00960803857012678800603a404000e0806869001a80801047a960000e0801d9500a4b480780800a7f007b7c8006083ccb90006088028755b68002c8b41a0002e080a8b5000e7c811408005930bdc0c805008318c01f206f598022608000b508000f11377e502dc080081508b37483c6,
  0x8515690001088008369428002a3cf004000a080872b0007508036019b0c00fe318e48004c051d5001b8080151700392081e408c08801048a8b70006a080059f00285c80060804e79004230803001b2d000563ae22c00100800557007e9c801a08000650ae0b080480800de7018400802a573a0c003608001f30739c080640802d43003888808c0800c9d0014e0814206ba6c015e37c4e0012a5da4ac02d6d96920005008c380005e0689f400728f6ee0000608076db009c0c8048205f4400080835a71000364806008004bd112ff4806044eb340064080010f013d1c800e09019bf000010801e080008308002f90f6ddd001e3036b80024068a1001680b5cc0019c82e10801ec046cb00054080d98b001998807a0817ff90020e4800a080004f043f808030080cdbb001560803824d0f0004c124e1800140802cb3001db08022,
  0xd4c34002a0826a230000d8803808004cf1b992880222abcc4000608000e5080010d49e82900680804b49005ee8804002f2f8017c0801efd0f9f4080d8080c01900013081da080009d038474801608007bb027510800208013af002b4c80523fc498001808006fb0af6c8802a080035b62c064800e0801807009bf8804c08005773f7050811c080202d005a9883664a5edc014a0801feb002c08808a579cec000a0800af3009c30800608008bd00255c80840808c0b0003848002084388002820e12800660800c110d262480122a5ef800b608004270085e480be12ccf0001808059b30137a080a40af91d300000880120800683244fdc801c0800bcf0ab984808601b2300010080003d080015d043bf100680800bb7017e0080a808000df6bd7308112128c1c010a080059f003f9880a00800347007d2881fe4108d4004e13a460001a0845f310000f4806c0801f99000bd48096080ba610026a8802808012473a285880060800a67057b048042,
  0x13542000142c04980076080119b00720c80c20800d2d00e36882be0800e7100133c81da0800ed16d932880400607680026080d217005e9c8034088e0c00020800d69001ba080c67c6e7c01b6027218001e0863299000064802a080c3a7005228802808031b102c208800608001d3080020b00e6f50006080064d1843b0806008003d70220b0805a25f0bc000e0800b03037520834e110fbc00f4080016708001f302073d00cc0dc3a4005c0803f7d017fd481ae080d12f001ef0819e245a24005a0804fd900090080ba080035f79c2b480260803029005bc080fa30477c000c080026912e1fc8014080017b025d3c805e0800a130b9a308014a89ad8001208016550b5424802a080071f1145f0801208000890ff50c805a0fe558022c08000b521f78080421be4e4000e08033350088a080a00807d8d000360806808145cf0002f0802e08000f1022adc832c0835ed900008c80b40803e23000d34826a03a06000040800557009288801e,
  0x80a2d100738480040275940050080253d0033d4803603e630001e1d4f440046080d7b300028880840ca1a0008a026bbc003c0811da7001f448008025f9400700809aff0006e4800602b7b800540800b8d00aa7080120800dc90026ac80ae0815fd3001e90802c0802a6d00107881c2162794012c0a8bfc002a875d98001e060c34000a603fd8001e0808293004434801e0805a5b000d208012080074504458c805c042b6c000416ecb40120080056501527c800208216c1000178807c0234c00054080031d07c1b8807e0e57c4002c0800089080042d01da3500ee08000a301bcd881381980d800500811e1b00185880be0712a4002608000b301469080340b59680044080cd25000aa080ac09778802400800d1301e2e8807e08fb39500002481bc0804255037dc48054748a7c001a01e3f8002a5eca540012080082301df8080060800fd1029e9c806a,
  0x80080f001ee4802a0819c8d0001e0802008001a512526080286575100002080031302fa5c801c94e53400440800049085bec801e0243100066214ed4006a0264f000c80806109009b2087c20801a6b017cfc801878572c001e059b700046080007f080038f023755009c031c74002607eaa0007e0802363004bbc802858af64000601ca280008bab8b8004c08001c1358ce0800c080006b0dc75880120cfc0c0006589668001208003130e9514801a08000c5018a00806608013d915e5b4803c077eac000a08000c108000e30173b90012080107901fdf481b008023b10185c4801e0800e3b11dd9880080801271000d588028080388f002cb88024080094d005c4080b4080c347000948827e0803533007eac821a0800c11414d08815808002bd01b4a8825e0803199002224800c01d714004208022870d9160808e6c0ffc008008011a516d7148022080a8a9000840801a17fdec0010074b2c0014,
  0x81f2cb00021c801202092800b60822b830003ac80545150fc0100080018d49140c800c0805b3d0002c4802a070cc8006808125c900090881bc0800137080013d0c3351026808000b33640e080f208890630000dc801e03340000e871ea70006e631f4c005808039bf000f3c803608020690155e88044080031302437080a808009eb025ee0808a08ccd2500007c81aa0805c39003118801c0800ce38817c080509e5460015c08042d3000c58800a0800ac1019f8c801807d22c001201f200002a191b140024080bb5b0001a48062033920002805d2700024080092561b37880aeb14b240156080014b50280081e2083fb3900025480dc027c9c005c0808cf300040c805a085329900014880b4080055d646510818a080016f09a974829008001d300d7e4805a8c4698000a74b3ec00966cc468000e08058a900fed48016080093500e4c0805001cde0000c0800c89008038804c01daf0001e,
  0x8976b000421151a4001e2dc83000460803bc3006fe4807e0800ec304f8788056080f6df0021d4801c0801acf00e3f4806e08019cf00e1f8804c08badff000030800e09349b100002c807c8b575c00ec08004c72aeb24816e0800bb707efe880280800f5b006be88032022ebc00243e15fc000c080009508d1f4800a435600003208003d700653c802e046bc0003c0801a6b000888805408000832f57a0811018520004900800449080050b003ba100140800185039578801619c14c006801eff400160801feb001d10801e02a24c005a0794a0000c0834ed30006a8803255ced400a2089a6ed00002080d208044d7000a948180080138b00205c802a1e5758000402cee0004e080033d006594801408001c9080064d01004d00e408008ad29a25c8028080024100fce4800c080010700df2c808a08023a71164a88030496d28000604236c002410cee4006e0809deb0012e8805a036de400dc,
  0x2e681800060e9d840068111344004c900a2c002418c054000208a984d000038808e5f7a8c001e082b7b70000c0800e032a4400340e3f1c002a01fb48004203ab84004a08037610049f0816808047cb000400801c3759d801920800095080032b037d1d00080ed7240004094874500000c80300800773101c04801208071f50016f8804a02a554021ab1dec0029608017ff00739c8042086830001208ef4bf00001c802e0f8d30000608007d31ff98c80200800683007f34800a080074b002130809c8ba238000602715c009608013870024c0806c86806801f408008e1002c80811e2b3b9c00060800397007cc88008080229f000778803a61128c00aa01f3600018901210002e08052b10075e480020c7d90000682a63c002e47629801ca21a684029208017e1010950803c2f6fe800ae080aee50052748026,
  0xb3f0000e8080069d4463d0800c324a08007e08115f9000aa4800e195800002e01f1ac00140801ae3001bd48006026b70001c11c028001e0805b9701bfb4803208001eb0232d88028080045d0b4108803806e5580052080351d04b3fc80b60812319002818803a03bb1400480b640c009608032800149a76b000d008000257b2cd0802c080008b0632d880e40801a230079f080a008076730002108024080854f00040883c002293802f09052b800220367ec001a0803707000f508036080010f879aac803ca52204001c921dd4007a04ffc0008a0a9ae4001c0802065000d5c801e080015d0315d88072080ce7b000ccc806208003f500a5d0800a087e7eb000024805037ff8400e424910400f0081f4bd0009ec80ca0804f630004e08092c0b39c002a054128008208033c10060cc835c0801b2506ac348282080015d01610880840808fab0032e08004,
  0x8036530081cc8002097639b00001080e208001010800239010195008c34699400d2080005305bbd0810803d300001c08003cb81fbb881a6080029503136480820800c7700c0188008080051b0582e880100807e29002028802a080d99f0001a480540813bd1001fd480680801583001ba480466db3f0002a08005d100981c81580803d210045ac819605d84001c408001611db08880e208526c700036c8188049e44005e0800e4b00c0d8802c08271d90000b0805402a908001c080b0fb008bb0800e0c7804000a04c740000e31d104008837863c000e0803f67012998801608436db000384802628978001560802fdd0065a480d23515b00004858ac8000ead4ee400160801df500ae60801e0800e2700137480180c5bec00aa0801afb0301a080240357c8003a0297240074081a975000554839608009f5006cb080f60359840016027fd801761f948c009a024fa8008c,
  0x8018430c3f74801c073854003008012d1035e4481b00800511155e4480440800137080050b00c1ad001c1217ac008608006ad08e48080240ac7181000008804205a2540012080232f001b70804659f9dc000808001015723e48028079a04002c9211b400722354a8027a0cbff401b00f915c022e080029300cd6880140800d4f006cd080160e0d3c00426fcde000320800de700170c804e05a520000608048f700efb4804234c3d0003c0817b870001b880300800cf15ff048803c0801633000e00800681eaf400063414f8005287feac00c80d588c000c0801297002efc804c0802c77000a8c802608044bf016b5880ba0807ded00059c801ca230cc00320804a7d011a38808a0801d7501465480ca0801e01038a00807430d9e80046071ea4006e08011832dde708132123a6401b408019b50017ac805c0801c19100214802e3132f0002c05b9a80172,
  0x5bc56800641c44c000061025ac002a09d7a0000208a6ee300001c804c08017bf026124800eb1513800060b6f4400be08082810122a0803e0801a2d0014d4804e0e6758000408002dd060000804208002411ae9ec800c0c31140002411520002e04241400260811be7000308805e08014a100336c802a080083f0e8b78807441c6c00118080010f43e270801213cf1400200de2240022b3fd180036a5d8fc003e082b26500050080120801471120acc80180804dc9003844848a080335b001e18829c080b14d0004a080e808003a110a850808c08021dd00d46880100f2b98000c030e40001208009592c7234800e0802e9300dd0080060842e63000064806c083467b00025c80164708b000145c14a80030080089f002f48802407fd60001c91cbd8003208008c30043b4800c1634bc00720800a6f007f18804208057130007b4804008000e326e85481a0,
  0x800713038bb8825808086c300473882e61f019400300a88640020085c1af00024480ee08060850013e0805c080025100ca5880122229c4007008003477aa1d48174349bb4003c0877bb500006c805c081a7f50000ac800408000ad080067901d8d500540800b230016a4806208276b500011880360511c40024154834003c09fee11000014822801f5d401240800d03001404801e0807c490006d884a40803995007770801a08006f700e6248036080e9150006d080062569040010080147500609c806802fadc00060803a2700e90880e2080027701caac80a409d175b00001c803ac166f8000c4c5b1000c2027e5400226a73e80048081517f00010880260808cc50012c4800a0823b930000d8804e08010e70013ec800c4d08d4007a08032cb0251b08006080155f00553c803c080246700814c809608007c962ed008124088dfdd000048805c0800ce52344008702080384700adcc80480801c2b00cb848052080009711a7988020,
  0x8023d5005220805c08001a308003df0276c90030080756b01983883040801a170e40c0800e08010bb000e8c801c0812ea70041f480126b4108008a05d48c004a08001df05cc2080a86d5a1000840804e53005f18803008001e7080033d02e109001eb93aac00160800239201d80801a02aa84001008734e1000054806c9d4c4c003e08fe480010333588000c080210d01c4a0804404ddc800286c60d800800919e07000038878a0c6c0c007e080166903c678802c08013f900bde080ba24a1fc0022a8eda80006080450504d9c4809c0807f790006cc803056327400720610e0000208001cd051fbc8006b2a11000540818dcd000178802e02a3b4003029adbc002a08008f5002e68802c0800665289000800a0800125194c348068080137b0022648124144e34002a022f80014a1840ec00081aa34c00940834de7000444801409c7f4002408213af000d3c8036,
  0x805a7f000304803003479c00180c41cc008808001910c786c804a82220800228500ec0006080087102b5788032080020b1292e4802202ccd0001e0800527755484801a08025d90846408022b80f2c001e08d9c0000c080157d0153d8800e68aa840030068594036c0800fe947fd1c802e080002b0eeab880120456fc00e6080680900024880a2087bd0f00004c8022080010f00f3008048180000508000b3be61d1004e080089f01634480061800013135348c024080277f00078080128bb63c00ba08002234044d880180803cdd0112088078080032b0a53788240089c88f00004881be0c7bdc005a1cde28006cc5b24000180803aa9002870802413eb78004c0805f11001c5080181c7400003e08065a10004c4802208001a30800761009fc10092080038f8b5754845a2883a800120800119929b448012080134306702080260800af13f8084802a77d58000280804be300e1f0805a08003e5010a04804e,
  0x10babc00680800283009bec80a80804561018404801c080748900030c80a81e2004007e08057d3001ea8813405a850000c08059f30022588004054d500024081ce8b0004c8801e080e3c500429c80c2161498001078aa58006298765c047e08002e303dc388132080010713a3dc80aa10fa5000c0080358f01ad10811851a86000481bd830005624824c003c080289f000b9c80060246a00028080078b008af0803008000ef06d230801e01d364001a080351704e68080821442640006080299b00327080bc5303980028080205f0427f880260a3e1c004804f7ec001008451db00045c802a48b1d8002a084e253000084800802dab4003c08453bf00008c80a80820a1900028480480800f9500399481241046dc00304afe5c00ea08006df01026081dc06aa180486b687ec01080802c5900322c804cb33334000c05d3540020,
  0x3d108002a0810d2700022c803a080564d000780803208019a91a541480040a1544006e0844b5700003880040806e1500057080020570bc004e0a4870005a0a1d5c012408006df00cfe482a208004fd08227082580804751014ce0823e048024000201e6e0000405fe98001876f398005a080036da2542480020922700028080006d0800199059a6101101a47c0007613842c00127c5ff0002a080204d0fab5480024923680016041e2c0038c1891400720801307003968801008004690f3d68800eae6c7400222b1f28003c0800821091020803c897f48003ed07f3c0096067fc000820806557000d5c8012082dc73000288800e219b3c005808010a306ea3c82c006a834001c084d4e9000204801e6c4b18016a1334fc00a0082f76d0004148042084f5770003c0808c08047c30023c8807009ded801700838ab50002f88046,
  0x80280d01dfb881b62a4644001e0349e00030080048b74c7c080c801ad70003c8b4788004666e28c016808006b9aa8f8c81620806d5d000d3882ee0803c8503ca4481b6bda830000218d654006a1766e8002008007f702df28802a0800ae740d8f4809602ac080030080233503a9a88040080032b0498a880260800f2503f11c800608000ef014f80806008000b50febc08010080033b5bfc20806e08059ed0148ac80ca08004eb00b850801205e77c0002081111700182880065bcb2c00100800bcb0255cc802608000710cbef0804e7d5f3c00121741f0002a054524002a23ac28000c01d7500090b54210008245b88c0164aae85c00102f4d74003c1000d85002db4806e0b85b002160b5514028077c1b400fe080eea3000308805e475e9c00120842767000258801e080282100198c808a0298080096192e3400f2,
  0x48014c0042115dc800be0800551238d048014250f1c000408003fd0cd194800e90401000041f27380008190d98003ad3c7c401561dc0b800f8200de800100802185008c58808c0802443000c70800a0800d013aeaec813e0800017080025f224a6100323379fc048a0950d13000018805408004d501bd80805608000712479c4802e09ee080180093b51b00001880600800067080006b02ce99000c080139d0305a080480802f2709b1f0800e01f42c000c08c9bfb000014803a08216910000a88038085a4bb00026880121a66cc000c0801c13001534801c15a7f4000c01e2ac00260804787007060802a06f7640040080368b0539f482828004a800f80805fe3000cc883ae3e79d400cc08035810112048012080008301c540803a02358c008c09159ab000014807c08e36f900005480442218cc007613ce780036080175d003c24803808b90c001204ee980040,
  0x8ab995000020804235eed4000c01c19c00d2080463300082082327713e401ce02d060004a02924c00101033ec00aa046dc800122f7b8400100800bdd005d9c808608013eb064fe88028080116905e008809204ca4400341893cc002608009a30017e080e20800c95008f4c80c60800e1d34a6108264a33a280090a432c800140800265055cc08016081a22d0001a480680803c01007bc480120660a00030080007f080069d02fbc1000a0802ba90a986c800c058eb4004e080083f561be880320d017400120562f0032208002590b6bd482b20b9b680048080fad90042a88014080092b0033708030080219501e0508012080c59b000914800408003136720cc8032081230d0001a080300804d59000640801e027ed4000c080033d0917ec807018b2ec008c0806a8d003734815a080002917afc0806208001a31014c4804223a3c800300800b8902c0c88052036684008c,
  0x8000e30659b080f0278db0002417df58019e08003550b0b0c8150950684013c0832e870001a483b60918bcd00002881486d3608009608008c35ddcec805a02ef980086080de5b000f3480280849e9b0001bc800c08149590030cc8030c37074003208042430005c0801c12c528002c080316d0250f0801c08001b10b9da880026811ac005a08b1197000040804e083a50500052480282b26240164bfc8ac00540846bc00e8087509100002480aa08026350013408102020b3c0094080065b043fbc81da55c56002ea033a7c006c0c7cac00160801f0d00c378806c0806c2b001830800e1e70240048087d51f0000ac80220805c39001ec080660801741010194803008003b304110c800e305798002eb79b1c0002086e53d000028812a080049d00fe64812e080062b00caa880e404972000d602e79400020804fbb0022f080be1a1ce4008a0800e573a8ba08140,
  0x80006d08000f10587c900660342dc000c24f28c00600802bcd0010cc802a0800b9300a15083cc08274801ae0800161127f448012080003d21aed880fc08155f3000ea0807e034404023003e15c0012080273700146080245049f800460801ecb0092ac80360800b6f5ef3e0804a0800115080029307c03d002a3b162800400800aed002ef8801808000df1b62e8803815030800660800ab539ea7c80640e32ec003c080009d022efc80264bd3c000a00814f15000900835c08024af0439d882321be00400442ba7a4005e15eca0015051e400000c0800f5b0710e880a242339c00200800af3018cc48018033ee400065c49e8001c08027e3002f10800c24bc280050632bd800240228d000040802ccb03d9f88030054e58000808008050313a8805408fad9f000010804e0801ec50243ac802a08002b3008060801e053684005e683208000e0bfee4007e,
  0x6d1cf400c637543800c86ab6e800400d2b28004208008dd1e6c8480180824a2d0006fc80080b29340142080b629001110809629e31402ae0244780262086f83b0000b4802a0989700122080ce0b001634800c056084003003bd8c0024157904001e080016f757f70801008bc765000030804a0807a5f00020c80521dbc08002a023a24006c080a71500d05c802c048a4c001e08132800f40818f37001cb080d40818f9500020880523cc48c000624937800740707f0016c0800c9503499885ac03570000020247e4001e080658f005d40800a080109d11855480260800b230cfda0806421f408002030570800f608002651984cc804c14d6cc00308dadac007e08012bf05a73880145b4990003c1405a80006a7449c0010080019108004c1010eb5001ed123b00012db35c4005c485e7c0096,
  0x150934002808001df29a7bc802622086800060800cfb03314c802e0311d0004a02e33400900801e3d00127c826804758c03d4080088314c3bc808e080028d080033d00fd99001e01c5fc001807e78c0006080137b378930801808007db014b20801a0800f0d00c79c8012084bd130000f8802a2bd6bc00280caf4401b208000bf020c008028080474b000e7080800800923014e90801634a8740030118fbc00aa171b900042080997d00812c80040802c690035048002080031d034c4080460800bb93d04c48042080036d007530805008044ad000eb0804046437000909b23b000ea8ba06400ec0b4314009a0800d8d0023d0829c2846c801ec080011b43ff0082f808001bb00e190803e081478300050c805a0803a2b0007a0804c08003ad077358800211fd7c0006080021d08003c7013109001608435e500003c800c0800fb3000e7c80120289b0002c080a04f00047880cc0800e5d387e6080d6,
  0x80a5c100aa8c800a0803661001fe080860802e1f00649480c408003cb00a3d480862a3b80006c084ea910000b88184022ce003b008000c5505e40801c0804453014178804408002394800808012515d7c00ae13ae00001208410c004608003a101e4b080480816d170000c0803838f510025c0634c800140800ed5255f70806c0825d11001018800cab2f800006118ed4000a08002cf046260801e08edac0006024cd8000808095bd002908801603cdec024c08979c700006c8074150f94055e8f7ce0003427f8e80018080090506eb08805c08003b908006830086b100360c9e8a1000004800a2c0df0004408010250063c8801c080052f0937b080840300d80026912a9400f00803ffd004c0480221954080012080fe1d00276c800628d5c800241421a00054080f4210039488020082a4550007a880180802add0af4a8801c08034ff001c508038083b600006,
  0x2877e400060b2a58004a5d5e3c002a0801b9110e1c0835202b02c00600800bf510b3b4808a080dcb5001db880b40804e5300222080720800ae700366c8056cca3700070080080f00249081a60c32cc020a0a1d50003c037af8002208001b1138b1c80420247b00078080008903222080240818067000ca8804e01b11400541c6e9c003e3bb6d800240435d0004e0800d0f077b54805e08023ad019ff880320802335001d0c801208dc700004055a88002608111fd00124480fa0800bcb21544883cc02ac90007e0955ec00c602e3680228080153700f9d880440800935001e7080544f5e08002460ae8000a20d701400160801e170016b080c87bad80001008002bd00bca08090080467b001bc0805608a0cd900004480280803f3d0012e4803208000fb08003f103d5210006083127100045480ba6702a0005e08000c51e01ec801e70f6c8001a,
  0x7f314005408000530b6d24801e8e900800aa0abf44007c08110e30000fc8006adc61000320887eed00001c80760800097053a608164b6dbc80040081ef25000678804208003cb00b01c803804e0dc00183dcb5c0036b018080232d51b240276080009708000bf10ea390024042270004a08015bb0064e4801201aac8003008767510001b880125e8f14007008016250221dc80200b399c005a0803cf1000760808a08253d5000064807008001b1080049d010c750038081a8f70008cc847a0665180058300288000608013670030cc800e02c9f00006080135d024d1c80100816d77002784800801cec4000a84066000020feb0c001e08001f300976080888b9110002c080099b003518810c08000710224a08056080009d2473b480720b7530000c0802f2907ddf8801c78aec0009e08001fd01d18c803403372c000c080122900a9a4809c03cc6c000c,
  0x98b44001808004fd0051b481760304280024789a400024152d2800be7fa8a400e050ecac00a62289f001760800aa9077a2c800406ac74001458b94c000608337b5000608801608025e10e15dc8002030ad8002a0d036c003a08002f5080044500f571002a080ce8f00915c804404ddec00281d07fc0002080092b00dd2080c409382802300b4a780036080c437009a0c801008006f700344480ae05f31000966b895c001808008e11bfcb4803808014e70037fc80780e9b0403f008008db010834821008006f10047a480c008010f1002b4c800a082d4b7000180803808013ff0128f080040801fd306dc38807e080059f0049ec80660800407056f40808408040eb02f538802403c7500014080018d074d2880dc01a670007a08018490316dc8064080061f00ea9c8018080011b67f86c800608303f5000438801828792800242bb060003022d4c0002a,
  0x74d69000fc08004c70ad35882f408009fd15b670803e080089bcfe96c806c03181c002a080e557000418801c022470001808001a50682808024081e50b000078803c08000715652c0805a6bca9c002c081462900013c804e0806a67007e288012ad9774006c0a021400fa0edd38043a0800b990027ec800a080016f021660800e02f98c001c0800175044f1c80202381d40012823ec8007e0839421000044804208003df02b378801c02fa90001e0800dfd06f624802008042cb00442c80040800eb9006294800601b1e0002601db3400ca22224000c60803d730010d4835c08069c50004e48006070db000280803599004fe0802a08018f5002cc48018b7a5b400bc0805093000db48006036fc8005a030424002e08138b3000b8881b6063c0c02a608001a302c7908002080098502c60c8084080144d164c6c80b21f8ae0006208078950010cc802801ff2c0054,
  0xa4d188014a082132b000a34804e08004490479a882880803631039508835420750000700800443009ae08060100008927c360804e030c54002a2d2df000541e4278004a080139102e7ec8004080440b03798c801e787050003208a123d0000a4802e447b1000aa08d73c00be12dce000148dfcc801248b87b000304314f0005c08012310cc53880122eb62c000c08093ef000884804608021fb0c50d0809e5465e4016208000a70d8410808808004cd00900080420800ad90cad1c828e0801ab118cc6080020e02f4005a08014a106966881ce8a06440082618b5800320b6a5c001608004a90031c880328a03dc00240800281007c248070080b5ed00285c80140800335080038f00c58d00120803b590024e080760803e770055bc830c19d69400062dc09000241112280032c506fc003c05b14400a841605c003c080197900158c809a,
  0x800ffb00187c80360800a93015a4880060801381017b3c801608020b104b0f080183550e00018029670002a08008f9013344804408009a30bfecc805a08006b922b8608024080089b00900880d804094801a8da3208029004b578005a116d04000a08001f30647d080200800d210074f080422a8c8c001e0800265028e70803408009070146b8800803ee28005e08027550079ec80aa08344c30005d8803a08000f108005c902ddd5001806c33c00243666cc013e0834a87000180800e03b6bc00a808c2e40016080033500ab48808c080033d0075b081180804e4f00fea081e2080022300e05c81d421def40006036728008808009ef067ba8800e1f672c0028080005308000e9062a3d0056080002b22d600802e08029690056048068083643d000344801008011a700210c8048036d1400500802bf30018ac8010322f2c000cb0679c006c0803b1b0008048092caf370002208000ad05b2b48092,
  0x2a79d400a208002590bc5e080480254d0003008006cd021f9080980853735000080807809adf5300001081900228f0000647ff7c003e3666980006113054004607ecf001042286680046590eec00424ec288004a080003d7439b480ba0b2db003be3b4dd4000c0289a40080a005ec0082421398006c08002834de2c081080800e7115ce70801a08b940500001480480800d6900ab1c829e080018d1579508060080061700459080020801dd7008584800408150a3001794800e08110e10000e8813808019cf0058488004080c24d0042f0801a16e7fc0052411bb8009205f87c0048080ab0d007db48052038fa0004808000ef08af30837450dc38002a08001a507213c80120805ad300fbf080a00828b17000090804808011594a8da0802a0621540008080152500475480360afc1000242000005bf0468805e02a63c00061a38800026,
  0x24eb8c0020409dcc017e0800a2100c3c0800c1195c80176080234500127c805e080021d20e980862a01acac003608008830048c0800e0523c4002208005fb112020803e0a8844001223da400012ae865c000a0800161045df8801227fc3c005608231a300008880060ca10c008e0801d87001830801a0806d2700296c801e080134f008e6080180802ec300b5d080ba9e3f5c0016080004904d850804808013810e9040800c02812800500375e80024080052f0b554081c008004ff057540803208a880b000034802405699c01e6080080f0057f88522080024b00855481320a2da000480801bd100085080280da640003e0371fc00960805a9500da18801c0800133013da08042020004000608099910023d080260803d190076c4801015d79400060800eb91d4618803c08005c9460fe08018053d30000c0fd098001853d2b8000608b347900003c803c,
  0x800611009cb080160806217000ec48018b76b94000e048598001e113a04004c0803b5900045c837817abdc019895f7540012080103f023040803208092ad0014d480c02701dc008a09e184900000880160eb08c002c08019b101ec4c80220800107010200807a026f0c003608006f724bf20801e1cc864004608003fb009dc880f80dcf8800940805683026ac0804a03e734000608004e1018920808a45cf1c008e080004fc7d49080e4080127103e20881260805d050038ac80380212e4002e0807b8b002a9080da0812db700050c82a01ace24035222a688005008009891bec68801e02d01c000497c8fc0002080fef50032f080348d3ac8002a0801b410016a4800e080035badfe18805208007e106b1fc814408007093badd4800e08033410186b0804601d58c000e04ee68003c120d3000300589d000180851fe300004080180802141062450800a,
  0x24bb6c00b2294258000e080026b20027c827a2139480036063c3c006ec943f0003c0d95b80010080096b20ab28804a080276d002344804602a5b801fe0fe96401820805975000aa88154020bb003080800515016480800a0aea8c00260807fcf012320801e080136d3af5dc8030daf5ac005e081cc9d0007688008080023b0091d8803a01ba44002c1e7e34000a0a31280096080614b0008c48032078538002e054b64000e0c361002040805ca70004d880120f195400c416404c00120800191114b288012acd2bc006e08015c500228880820849f4900030c800c0800277081c0c80120800ce50452b8802a35e59c012208001fd0800337011fe100120805c77000e9c80700d52c4008008010870626ec805a1c5a480094080020b017c40808608001a5016e4c805a93088000a008086c3008f40811a8dfe0401f408043cf0014a480ea,
  0x80002509489080a442237800040803c4f00060082d05a0660050a2649b400020800905002cd88030026108005209441c00080803c11005cfc807e81e4c80004086798b00009080560dd7740042380000292fa5ec0180809299000710802e0803095078b0480840b04fc003e076e700012080018d00cf34800a083ac4f0006d88038084cfb10000e8803601c2a400340f76140008284134000c022c1c00109ed054017a0801087002e9881860bc7e4000e0800dc7004fd080300800ae73e02108030080fe5f000790800608273f500088c802e0803c5b02cda88068275248015c5503a003dc080236300f9d881ac080235100461080240807ced000218802808000c10ab1c8802408000ad02fc108008080927d008c60803c080ed410031b880340800175117d80802a0800223072c0c8078080062b4b9bc4803e02a740002e080018500a97480180808b5701371c803c0800653038dcc8008,
  0x8011450062c0803c0a41c8000c4c9f30000a0800443d2dadc80aa0801511327538801c08001857183b080ea080dbcd0031bc81e00804735026ba48008080ba17001a8480889e8bb400c2080a3c700063880102e2ca800920a0bac00240800295177154800c0800a630020248046536f2800266b8fb400d2b36c0805f21de1dc0002080071369cbb0801e05336c001e05feb8002438ec3000302a3430004008b2e25000030803c0802c350011b88006080170f04485c802a083d541000078803e080d94500124c802e21210000560809ded00022c801c08006a3cd0af4802608008cb0036b080ca08007270d6f5c80265084300036191e0c00726729e001cc10cc68008c080137b1122d0802a54cc3400040802f51003ec4801432a82c000a080032901d2f880ba703dac00d205424000022a8314000c087486d00010c801208000b55684008058,
  0x801ab11888108094080016105eae88024080057704bc0080320932d9f00001c80420aea7a90000088088080039701b1988008092e58b000038804610f95c00060802327004fe08060019e6000803df120004208161a500061480f6464fb000163f0dec00c608001c903eaa8803e08005653b1d5481364a8a70003e12162400360b6b8eb00000880220802c8101497c80200802d4d0037ac800408002ef8e4f4c808408000adc30d5c813a080023900ff2080041ecb28007a08035c30007e480160735d800a2086526900018c806c0d431c0242085c69b00002880ae48446c0168085e0690001848082ab043800906c1ea8001808112a90001088080080036d01187880040ba870002408003770102488012080937300024c804a080220f0a9ed0801e15ff34002a2f5f400460c22200006008000e908003f502a6c10002081d12f00034c800a08000539bd4388038080031d034f78803401a31000c8,
  0x274c00000a080a91300828c80540ef3c4011c05fda402043ebaec001c2b03bc002a080074f00a4588024ba4410001e0802cdb00b964801ec79548015c082011d00150080062d0c24004e08111290005e8835419d91001c247d8640074080b9a700305c801e8e172800a208003130064f4803a08162df0000f0800c0800c1114f38880268a04e400046d9464004208056ad0023a0804a790d5400c60217c0000c027788009c0800b11068c90801809df400028192e700072079c8c00c208005d5221e28801c3653d000320349cc00ae080008b1078d0801022c3b00032a809440018082892700022480b2b355a802ea03b654002a0811de5003890805808119a7000360800c08052c7000ac88084024000002a08031b108f8ec80aa02dfe8021c08007eb0032e080e4086b22d000068817208041ef0297e48002,
  0x6b46b8001008027550368e88024109830010802dba0002c08005ad004dd882584e24280312096a04014e080e003001de8804201fcec00a40800eb729e61c805807047c002a08010c912fe2880660803821000dec80300800d8d0610d4804801c29c00740800259007c4c800a080107902265080300800d850342f0802a081fb010016bc804e02034000561a47fc007e102548012a081186d00162c8084c5f10c002c08663bf00002c8006ae0218004e0803805002da480160b42d0003208005cb3c7cc4801e0806fd3019690802808007cf1fa220801803e8b000a4080025708002e701f559011208028bb04fd6482f60800f29008db884a4080d727003170802e1cbec400180548dc00363066d8001e08005150100ec806608000530c02d080420805dfd000834801e6c1dd00002a79f0c002a08033250004e8801c0800029080035b2aed0100500812cd9001b20800c0800d8109a4d88024,
  0x8001cd62b898801008093d70009d8802c08008e102254080400801609030cc0812c9e12280018183948001e1c8e4c005635aa3000820879b5b000084803c080010f080012505253d003c7f491c000c0802467053a0c802a080033d00bcd080c608723d70001a48012080013d4eaec08050085f25b0000e081ce0636dc02f2080010f177720804e0826a0100027c802414ed4c002a0ef5380050080179b054cb8800a080ac4500021c80080ce704000c023ce4000408001eb03f8c4801235fe2000140e46f8021a0829d4d000744812294a5c0000408001d302ed28801e09d3c0f00000c80380893ea5000064828813c124019e01a6c0007e08120370018f480780bbf040004035c94006c080157d260cdc800891f96c000401dbbc0030608664017015fa3c00a208001190983c8800c024140001226d914007019d25c001205dc780020,
  0x80038fc8a2f080303e1f70015408077d5000258802ac75c0c005a1b18c000ec080157d07c828808e08008293ae95480c2080064710fac880460801fe704296c800e080157f000b608082084371700009c819e0c066000620b136401cc08003e500792c829408005f3249b7c804a90f2d8009408005bf0190e0805c4271680030081392d00023880780858e8001e08004fd01c6dc801238e3e800123853e4000403819c016e08004d5003f30803202814400521b66d8005a06dac4005c0892b8100002c804c0cdddc005614f0f800060828a1d0000648012080069d0021f8802806b958001e08000497335248128080023301352c805a29b0b800300800971001fe8853a0871040004080009502427c80500804d6500863c805a0626780040080042701fa58801e04a0f4003e10b710004e080078b25d9d4801e0802a9d015268805208024fb000a14800e,
  0x6ae7f8003207a0bc001637d538006064d74800480856f4b00007880681b8108002e080052f00675c800c0510e4000608314a1000048804808106af000168802a082963300009c812e1e1588002e080037300a884808a0ec1d800780801fbb011b38806608020ef00af8c8002050738006635272c002e080015147b26080680802875015470810c08000d31df77880b006fa7803e208418e5000174801208000a74ae2f080082532e00040080137b0075608254021988001e08053fb00223c800c08098c90001f480364927e8005808127b70005e88056451a2c000403ca2c006006579c005601d09800040801025005760803e08025930045c48052080010d010140804201ade4005a3048a8007e0801c811ca3c482182eb9a400fc02986400ac0a9cb0300000c801407fff4000405a71400540806ddb0099548024020d54000e,
  0x80071f930dc88036080035f0336fc809008068ff00162c80b409080a900005480e0080059900ac7c802a080007f5daa80801826077000d6b24dcc043a0809dc3000290800ac17a2403d808025270022bc803e084e8c5000050807205eb74003a080164f02b308800c0802e1f04ab80801e08039ef0701dc800e08000c739d378800c081188d000190800c01adb8001c0800be91b8dc0801e08019330259a4802c08007c909b4048022021cd8005a08101ab00018c803e388588007808014cb01083880540c24a000400842b89000420809617f81400200f89bc002208000c704de50809c04e22800023f271401ec0c16b3900000481200739fc001002933400181f995c002a080ba55003e2880067cba8c0026ac35e0004808b970040e08716c01b002b19c00220628b0005a339b9400440800139055d74803a080d3a5005fa0803603e6040006,
  0xc04e80024023a10001808359c3000520802208000ad06eb5c82820800e3b056d488216080539500192c80180846ee30003248138080087100a47c837a04e0f8002445f010002817a0c000020800427d1065c804208020770010d8803c0802add06a84080d201ac9c007008005650174e4804808035dd0708cc806216b4a800125982ac000425b9b4001408009f5004f94800a08000fb080033703af8100740825d930000b880245e9030001208363c7000044803008002830093448094085fa4900006c81be3ab958011208003d1006b048050081cb8b00037c800408024c501572c80f68a9870003e3ff49404061313e8001e08008dd095f4c801808096e50002ac80c608029bf00321080da208c9401c0060c2400020806a0700192880040806db7006e10800808f1637000020803010b440002a05815c000c465a24003a348ae0004e4389240002083091d0001c0801c,
  0x801e010036fc84a68a4db0002808049e500162080140804b1301e278802a08007db0154cc8024155c84000a080016f0129a880120802b3f00540c80780826bc1000b6480065e2ee8004a12559c00640800fb3003d74800208cfc6b0000288018080f7430023a8800a2acfe4003801b10c001201a0f000a008052bb0114308038099ec00030080016108cce0813c0800869a23b8882ee0286bc016208005a7029e988206081c7c900058c82441577dc0018b1f30c005008184e7001c948028d9008c001e080167500ec2880087fce88000a6c95f4000c0a2bf40008083854900004480a8081a17d000ba48022c716e8000808010931121a8803045f448000c0803c3501ba108048081292f0017e0804c0800abd0026e8800e080491f0068a4800a08e8a8001a067124000a01ec300036080cc910004148008022304000c08148310000f4805a0800e95030dd88018,
  0x800425105024801804050c0050080017f1777b480160fd368000223352400280818b2700144c803804cb7400ac0800a852d021c80c6080017b0216f08086080094902177c80be08642050000d8802408065fb000c608020080074b17692080402051a00024080080501abf8802602d88c0006db26c0007613cca4001408044f9000ebc800c0805d95002dec808a080005310b50080b208005cf00b694803e08104450001608192c5423c05aa0cf318009208007451d0eac80460314e80066080160903240c806edaca100012080017502a74c802808009ad58ee7c80120589c8000c1573e0003e82603400ba71d1f0001e08003971b9c8c801008002e70800449008fdd0042080092f76b6f0801e0863b6b00003c80020d0d50006411515800600800eb912d008811a080386503be5c80327d3570003c451208001608003fb006ad4809208010912a56a881b408143210000c08102,
  0xb8a7c4002a623a68000408002590068d0806e185584000a025380001e8f3124000608003710098588014080546d000cd0801e08004c700c79c805a08000a7080019103c0a1001c0cd8d80006080065b038424810e06eac001161c76e4018c41578c01da0801ca5039b3880f6200b6c005a56e978002e080061701e39c80b40202440092080003d08000e30c9f41010204b7cc004608c4495000030803c0e2218000c266a60005498fbc80018279fa8001808008f506bb68804e08005ab0080ac8050080202900071c80480800c410024748034080970d0009cc80120336c000420800f43004e9c80060800b570062d0805008007730328f0804608011a7001ddc80120fa9200078080b2fd000f908030080a5cb0002d081e20805aef006f9480c608006f7024040810c08000610926288266c9c4c4001204ad08001242e2b4007802b43c007c080059300bd84800c,
  0xa10dc008a843a80002002e840000476beb800200813ae30014c880180800283154e0880b20804db3005ff4803208046cf000e00808408075f5000238806c0b6fe008280805bb100113080340804e1701e108802a4054ec00140351ac000a02b2d8002404eb100030458070001e162fcc000608000e300fc48804e08000ad4a7bf480301773fc00140249640004086124003c63051c004a08145150004d08054080020b0ad438801c08002e70775b080480801cb504af408008086f23b000050801e6b015c002a2adb200060082df970002e08586034f140038086b6a500007c83f4080fb9300468c80442fe574001e0801b550a689880184ab148000a0c3c240014088036b00010c8048096b9c000a0ce7a80038b3eb38000a0807c810059c4800e4aa2d80004044d00007216f1dc002401e60c0104,
  0x80048109a738813202c164005408027af00245c802e16107000808de4d00186080a9df000e3c85a00801993001f648022080002b0d09e080126510e400120804bf700ee38802c080081500aa80803a08000250b23a4802c9e2d74001c12828c0030080004f080022d12b31d00320800aed04d198800ab5fa04009008082b100036c80420801541003c00802a0801c4f02b3ec8012061e18003008011ab005e08801a0ba0099000004800a0801b310a152080ce08020ab01aeb48082057e400032080011917d464801e0482600048bfdad000fa02de1c017404b54c00620808fc900125080880804b3b01fb608318080001f080011b58d31103c801a620000a0849ab700009c80061ad480003609380f500000c807a08008f93456208052080009703c684801208039910009d8802009e78fd00000880240802f29003e50801003afb0001a04cd2400ae13642000280800f4f246c90801a02bb740004,
  0x80399b0389448010080d1ff0001d4801817a834005a080028d021d9880c80800a1f00d41880ba0c5e4c0060057ae400540f89840006617ba0000a0228e400180803e11003d748012072108001408dfb00166404fac001e0804255027df880d408001cd0829a0804e5841d4007c217734000608000a312e5808018080010701d43080300800061299e50c0380803cf7002380816c080045d4902d8830c080955d006cf082d6080467f0075fc80d2080108500d440805c0809f950045888022080023300f80480060800d550017e88002081089d00013c80120203f000585ad6e0011a82251c002608f943300002080240ab238004c08000650800067691e0100b40800607008b38800e02c30c002408001390f72ec800c192b4400ac16c11c000803e2fc0042080d2fd003d308010080012503945080300808663000450808408000df01cfc88008080052f846878802a81cee40096,
  0x802eb103cd50802c03e9a80006086513d000034804609930000440bb6180016019f2c00c8044b640018080e56d00298c8006082d8c9000680801808004eb0221908018210a6000160800fd90024fc80261112680082080422f0135e481ec03012c01a01679d4007c0567b400c204991000360c6b68900000480243031dc036c457f3c009c0802bf3045e5c80d6080078b16a8e080501730000018080e17f000170800608030950015ac80a6080102b006c488012a0b99c00020832ff900005080160803aeb0422dc801a2a9910002270e084000608035ef008ee080201c9760000a08005bf0589bc802c0342bc002208150f10009f08060080068538ce5080ba2b5d2c009605d75001ca0f3fa40136080042700abf083380f33a002460c93dc004caf170c000c081e8d500015c804e1107d80102080051b0087248014,
  0x8005c90045e4804a086e45f0000208046080c499001d1c802c0bd6d4001603f1500030080010157d8908014080bcab0002c8800608003470df7848036080538f013310800c08000b5080022d08c039002e080006b08000a31307f5001808022e500078c80f8038aac00a0080e90f002bbc80380803469004714850408e605900005c817e08610310001088042080013d00db24802a08045bb017010800c5ebf1800624a5eec00a2080144d0013308022080024106cc6c80b62076a0002a2b8ba4001608097490077a0800e080125f004f1c80460dfe48000c08010bb174c6080aa1c65c4005208002f904219881882f8198007208198c0022088b89500003081ac0737f8000a08001cf009894800c26b53c00560800e5973e200800408008db0c00d882c44c4730034814cb2000f00800101080013722740100367e59040038080ca4b0005b48012080496d028900801e080009713ba4c800a08007277322d080420801877000fe4801e,
  0x495900036087f17b000114802a093318d000030804ea80ef40060be8c54003608009f7009e288038080184d00c898805208019450c2cf480360800751a9b2b88230486cb8027c0800427009a108426b13d04000604d8b800a0023148001e08000df08003a102a2f5005a080159b0322388032080010d080015b0236e5003c080fe75001d84802208e333b00001880240804d1b00c540801a87b78c00960ba6a0003a153c0c00300828af3000d5c801808034550473ac801a071ae80070080007f03ca98800c08000ad080017509a8f1000e080230908468c80fc08277c100058c801e354da0000403994800060801843006144801208003c7004398804a08007e11ac15c806a0809953002c40801e0554ac0002ce8d8003662ede0c0118080009502cb8c859008013eb2fba2c80060800e751b1228804e729644000609965a100001080220b5884000608184a90004e08008065c90001c6db8e80072,
  0x8792001de030ec40044080049d0968fc8030307f8400400800d3d01cc5c80140801feb076a148024381d6c002a541ca800180800565245c38803008001eb0986388028059748000603dee4000e08000950606708006080036d0122a4808208000df0433208036ca41cc00600800463a90fbc800c276c6c002a082b775000af880960844a91000084805a01bb2800120f0384003608006f1478c9880060a2abc005c18d3e401fe055508051c0800a9f0078a0801e0b480c00187e8d4c000a08009ef004f2080320802fa500104c80187bfe8c001608011c52d5820801407ef680046acbffc005a04918800320802ba90038a480900804c2100f4ac807c0800c730066fc80602e9434000615dfb000540801f9102aac88090127e18000e0800be97f6204804c08021590044f4804a080a4570001a0807009bf4000080404f00010,
  0x36458002408009d909dee0801e080085d06025c809a080026906231080c808022b7022be08060080043f0e9f208016080045da3a274805a0800829007d40807a17057c009c0800bcf0013248306070d0802c40800c77751400808e0802275001164805409921c003832c2f4001c08c2fcb000054806e08026830023f88028080019900fd6880307bf228003696537c003c14538c0032080009d0800355021f4100405747400084080002508001af70d6b90036080317f00615c801808028210225fc802408008ef8db334801a362ae000040803ed7000c4880120800a9724e7cc80923732100028080041900828080320805471001c4c80cc0b51fc0012081f0370000a08048ceba90011e4858740006081e4070002e88024080003b0800119a19dc10032080021d00c40480a808019fd0a3ec484ec08003c73f6f1481d828d7b40018080187118fc9c805a28e660009c0842431000078800c0d21b000502548700048,
  0x80121f006770801685158c009c080024b08003d701314d00240800e6b021bdc81520e76a004a40801cb7001798803a08409bd00018c80020802e3901c2a080188b45f0006a489edc001806cc0c002c08313bd00085480044f422c0050991f8400420999880070059448002a03a16400483f9a8c018e0f8c38004e6719d4001c08029ed0202d4805a080046911c340803c0815c65000cd880fe93e86401c8083a6430006dc804c0801039003b7c802408001071b77f480120831a7b0000d8803c4d7fc00038080808f000d90803a0800161173cc481be08152c9003560813005058001140802b97019c3880960801b3100258c800e082d149000250802e5fe41c007a0801583001540806c021ff800647bac2000980888100046432f2401441e287400b427858c003813289c00460803e570004388014061990001808004c7012fa0803c,
  0x3b450c005232a2a000561706fc008e0800d2d08e96880a4bcc47000e2080028da9ab8c800208004070599c8802808001150c9d6880620800b47004114802243fef000085a4220006633f034003a080150505b7a08060080075101c86080064bb76c000e0800a57116a288078080279b0228e880221f524c00da08009ef01e55087383a4f2000100dc08000363af53c001e080d5ef0001c8800e5b3e4400960800bb766755080160a97a1300000c8050080c15b007ff480d602173800145b8230005e26e50c00065263f8002a088a4a50000b4805a08016eb05f460804e08007cd014ea4803608001df00ed788050052b88001e061564000601fc9000361a3abc006a080028d02e89080061c32b400180803a1500059480062a265800260278cc00a6031f50002a036dbc009608009a9014cd0803c0803ae1001d888014,
  0x80142100382c801e114a18000a081688900245480264877d8005a0808e7f000434800c081092b00017c80040803ec300405c802408058f9000b7c801406e53c0028661d7c000e21fe9800300820f9300047880580778f800f8a16168004208002d7019ffc8004045684007a080018d0133a8806609caac001c080025700dee48008085a8470000ac801013db8c0012080463d0025e08314065a68032a0800f6b384b5480be080179f00f7088014027880001608000df023acc80f229cb9000044e1758000e0800e7136f034800c08108cd002cd480640804193000e1c81680829bc002614a0b0002808020ff01e6008006988ee40090080048b10ef84803e063a58002208018d9001b5480060800355bd6fa88014081fc630002e0807e0847675000244800a08079d90004b081b00802351094a10821008013f9246030808c0808333001b5880fa0d05fc012c1e120c01f4,
  0x86695f0000dc800a7712d0003008004490059d0809008d9f4b00003080140802da900ac78802e0801a21029fc480200805f9500cc74802203acf800aa0512bc005a08007cf0106a080463a3d34015e08401210000b880e4563230022e0418ac04bc120fdc00280801b7300491480420800233037698801408008c3005a4080183f7790003c080715f0070d8801c64cda00018276990003603b9dc00b404e29400660806cc70004b0804e02f34c001808182710001bc803201c460000608001bb00f70c804205eaf000049ad2f8000c080207d12f93080260800e8700a2348066089e9f5000028800a080c437000b7c801e080051700b568814408005779cce4080f6080c6650008ac86300820a4003051e61c0020b709f4007808059d1002a5c800a10000293dedb0804a08007c392e9dc8018d67e84009c0848d8100046c803c170b6c00060801a23003fd08006,
  0x801ec70054e8801208005270114ec815c065dc4005e48d2c000120281c4000209d7a3900000880280bf1d800260800161080045502260d002808108f500057c806e4deab00138086bba90000e0857608005c900829c812a08164650001e0802a0801e6d0009b4802a08002650d0b78803608005650adf7c800c080a74500d9448014080046901994c8040080097706123c80121d5de80008307708002a080235912cc348064080521300447c800208011050013e8804605f6c4000e64e130008404fdf8000a88ae14003c0ff5dc0032080144502190880a058171800bc0821f3b001060805a083a7a10004fc80160800e2f00294080484490100014080be8d008608801605d0b40026080154905ba5082f81a2da001b00800c5f011dc083e47bb9e8003e63ba2c00121000029a762288034080005330a9508044082192f0005c8801e0804d1b0027c4805808001c932868c803808105f50023248024,
  0x23bb9c00b0af558c0016cd14c0026a1891ec00547f6ac40006082ef75000078808a0865b510001bc8096080289701e1988138080092b0ffd988030080019912ea188002a64a140078b339a4000cb5d0bc001e080924100022080d2b2a71c003a080130d002418802608006d9013f048024080924700f0a4801e08009f5003bf88004080026508003d702a51100b627c02c026e08035d5019728815c046f500020344cb000480800f290e55e0801c4b9378000c08558ef00003080140800e17004b388114932380000417fcb804f223850c00f21fd7b0001208022750153c480582043e40038080033b8a313c8022041688001a080d96d0003148172551490001808000c5080011b26e1a1010e080062300255c80540806ff7002fac80d8080243d00180c8038080146b0458d480240802351008aac801606afc8001a052c540016080178d0aed08803e0815af1000184802a,
  0x206bf001740d806802100bcb28020408003d7003fe080101c7640001208000a30192b48126095070004e15732c0012163290001a080025700babc8036052630000c080843b009128803c08002b30172a080280801ddb00fff08012027474001e08055d90008d0802408333ad0000a88026378d1c000a0a960800600982d6100001880c20873fd30000f4814208001d308002cf0090c1017608002935fd1948220063ffc0006db2058038008430f70003c88024080075101f7c08018a33c100058c5dc6000b00bb10001560fbfa400040a9c8c0030082a3ad000174803008000a345aac4800808000a70319dc8006532f10000408008a50023b880200800301082208804e080727f0009f4802218fe28007a080089b01c52c8004080fa0d000a44801a08046e5001ac88046364fec01280823f9300035c80cc0dc3f4031c67b5c400140802d4300125c807c,
  0x80474b003dcc808e5208d8004408001bb57bd40801817b370001808011ab1314208006d8338c0078bf978c000a08000b541a450800e02eabc003c080799301195c802a080024b06add8802ac3943c000a250c8000020a0f54001c0a656fd00000c807a080425b001d5080d808000df029ae0835a03899c004c0800139c84264802408000611ab8b480ea6c83e80050080035500f8a88178080004308000bf7d4a39005001e1b80030082090f00014880d6088c4f700008481a093cf0400280583ec000c08839d500003c801208001c1080074b009f9100601f797000260829e790003ec802e120618000e080634301c604802808001c92954048074d1173400280800dc91bce04805a082baf30001b0805a1d970c005602c45000b808009f5a15ce0802a13601400024b86180034201ae000440bec7800c408b61af000090806651ccb4005005f8ac017a,
  0x47f2c00030083138b000160802a0800985080e94802a84bba805ca05446c01440801c3d000d648040044f7c00563a3330001672ff2400d4b880ac001c08058150005dc80120e97c0003602427c002608043af0123b8804808058c70007d8801008029bf007578807e094ddc001e0801d7505ac6080240800b1b8b44a880a2455b7400b40816a2300026480080802185000d8480040802ce100900c807e081f38500034880182524c8000e080030130ba44800a0805ca7002d18800608003d70b1dec8030819dec002a0819819000fa88018080013708004cd012d39003608043070009b480d2080035901f788807478bfb000b408028810d583880700800a7504e8b8810e0802f4b00d9bc8032038d88000403c180001808071fb00495081b008399bf0000f080cc02e2d804b00802c09000b2880680805689010b288018247d78001008008330058f88036080576d00e8d4800812028c003c,
  0x8001d300a9ec8026074cf0001e89c21c000620d53800060dba24001c080050b04f02c809c06f9fc00142238c4003c031174006c08007130096a480300ef614003a02a2a00138080002f080003d235d7103c208000292457c482b00800a63005ba4802008bfcc001c2c7144006208028bd0028d080c013ca90002808001df08006a10120c10020080040f009400803008ad5c10000a0808e1de1340008030afc001c58dae400c80603bc00060800b23041b6080542f69d8003611a2e4001e0876991000130800a0821bd500045c802a0fa098001e34cc74001a2d3ae800040800aab018cf080728a5184001e080067f02fe50814c1d5358003a084f2e90000e4803e0858b8006c1678700042761354006a9aeb88008008074e7000728808e149a9c000c0a6fbc00560803c1f00a678805a08018070023cc80a2,
  0x80c9af0017f480e439cb94000c0800fbb00228c845c7578e400080806fd300b1ac802a0801f67003700800adb09840048bdb5440006080aa3900d05080680968800132080058f0cfb248006ae607000180778a0001e039c1401c20803ae103f6a080b4cc2c3801c80fdf88004e5c6464006608b2067000040801e46fe34002208009a90942c08018147390006c818f580012bdfe4c0054080194502ec74802649b2e0000a0800c730d67f48030163c2c004a0800f4f031028800c08000e5080038f019d01001e082aba500046c802e080470f004e488012081188d0005ac801e01f5a801c40c4b800430080069d4ac3a0801242b1fc0066085fad100003080981fa000002808016c30018f080900800a570e6fd0836c447f18002c0800e9b017e6080480800175057ad080404c3f50012608157c30000cc803808021f1001664802208019fd0367b0802a,
  0x80055d9e602880c208132ad000af480dc10ec3c00500834b55000854803c0801a89002cbc807008e8cc007e0800061039378801e0802b8d021084800e8abf900004080230900c3d8806608b2f5100003c8104080b39300042480eaab72e000723a567c0178081451f0002f483c808063670004cc80b20804f2501cdb880780800a21318648800c0870a81000090804408002e302be58802a080014b012484801008008db04bb34806e019cd8000a0801999044e8c80b00ecb3c00420a690000360ce26c0082086cf7d00003080720803db500eebc806e084b0890000b08034080015d08003d701ef79001208022db00ce34804808b943500003c800808f376300001c805e8d829800140801f75001e408052038c94001e080538100336080740801cc9003188808208000f108004e10241bd012c5d186c01bc0805b87014e2c80cc085e240066080002b0a794080964e7bcc005aa92ae0002ccef0a800069cc9bc0040,
  0x25e3800045845e0002a08a66af00003c8026036440000402e4b8000c0803a5100192080961ae314000608003fb2f8b18802a08005d104dd54805c08002098d1e748042080025103c4d8803401be100030082f0e10004b080300cbb5000020c05bc009a0800595a2f6a8803c0801997038100802c0800a1302ffc88046106a340006320790004e0800fad0040bc80060803a3101ec18805416d9400014438cb800163730ec0026080316d001420802e34ce9c000c08005290299dc8012030b58002402a5400026080027700ce24801c080051b0033cc806608193db00165080060800dab72785486da082a0bf0001d080701bf69000080802065011a40806c915ed80058080090505f448802c3e9ba0003408f0a27000048801e0962ac001485ab04002408003c702e07c800a0f2328000c10dee000020800b990ccc8c8010c3c8dc0012,
  0x800d2d032df4809018f16c000a080028d005e208002080027709e624802a049888002808007e10607c8849e15045c02843a35bc0028081319900078c8002340ee000b408008bd028438802a5651cc005a031570004202cb7c0028080195b0c2d848018080074f7c647c8006081c1bd000660800208008e101e67c80185e756400062b48a0004e0653bc012c08007bb19b3f4803c080b6590004ac8016167088001e080083f9779948032029e78000c08045d9005030804c08131cb0004f880180488e80060080201b056b68803c1e7a100048245f40006c4e7c68000e080addb00a624804c0a3f74000c096294002a8a0af80080080001108005110e445900960a3bec002a042da800c6bbc31c04680808759002a74827c08064db00376c800a3c972000180862a0100009080d80806b8701e1808036080820700db848018080032b3faa7c803e,
  0x151b54003c02b37400020807d59000518802e383cf4006c250aac002a0800a490bb8f0804828000037b6a8080aa08315670002ec84bc08002830148b4812a27fae00030080002b080016f08700100cc446aa8000608025f90310ec80c202132800220d5edc0020080007f080008b06b04500d608005e706b628817a08017e10d601480480800bc3001c4480180411fc0056b0cbe8001808001190b6498800c08000470800095082a01001208a1147000044801e08afbdf00002080e89d35f00032119edc06ac02facc000608012d10f3108806e080514701673c80900800125077f6c80060800527003400802e5e79dc000e230918001c0238b000080805dc70053c0800cd77958001c0944d0020a2cb68c003016f4f40020021e3c002a08164170020188018083c3290002c880827338840048088734000e8d0ef800060e2e8c00121497380042,
  0x8e7caf0000308266081806b000394819c0801a0302ffc480123012780012080006d251fac80124f97400042080433300240c806c07d8bc002407cbfc000218d558009aba4b24004a08137d5000b50806a080af6d0002f4800e0800095080016f0540e1000a09d53c007835769c001a084d49b000058804004b648002c03ee1000120800089080010168b47500160800dcd2ae280802a05dc54003829bbd40030080191b000b5c80ea2e131801f2080293f06d13c85a0132d24002208016ed002a608024155b080002357844006608b118001c0800ec3089f70809604980c000808022f70031c480228c6b5000360b2e54002a09c270004408002510637a8806a080050b08423480620803ffd0107b0802e080006726274c800644bae800307657380014107080002833795000a80800cf1098ee0801218000250b20a480320880580022,
  0x800dd50044c0801c0800d85006d08800e36d5ec004c35124c00c2557470003a01b15c00126c4818002010457800400377e8001e1528d400240804723000ce4805c5ed35c0136080033d007b308182087f75900001c80de2ce2500036042bcc002e072a3800726550ec01343f8c6c00ee08002ddd7ece080a208029a70469a48024082083100057c80540804219001f8c805c6740cc010c0326dc019a080033501905880ee090eac0018080107b0c9fb480740806d7b002a948036080139d002408805e6c963c018c51d17c0032449450000a0c684c008a1cd508005a02667c00780801273003ec4801a08045ad005210801808001510800251015be100248cc618019ea225e400600812659000874814e0c4740005c08086410028a8800a0f093c01b81768040096026c68022e08193310001dc80a6,
  0x81c1ef0008c0808a0817b310000d4801e080062327f8b08006100864001808006d3005c2c800409999af00000c809208002230feff8803c0356f000460802173003b1c803208022a3142660805408024670111f8809686dff4004e08020ed024c7080d20a783c04261744c00064088758003c08003052c07008030274f20000e088346d00004c809c040dbc001608bb8a7000060806232164401f20804d27015a488028ac4448005a0612e4000608003ad0042d880780800043080020b07d7490122080738d0011d4803008000831d0d048058088e71700003c80140801b23006c3480280801b470c491480120859c800240800e170072c0800608010bb4278cc80361bae4800122f006400c008001b704c044801a16e8b00172080563f002f1c802a080187f01e3d8803002b818006208009d900232c80160cf1980032080044908555c809a02e830019808006831e11a081340833ae10006b8803c,
  0x8001c10340c8802608dd87f00002c80240b102c00528cedd0002caf808800360802a5503b22480040a3be400440800295067f34804608001df89b11080689a318000760808a5b0002048042080eb5b0038d08032083d37500007c8126080f3c100016082140320e8029a317b4402ba08019b5017dd080f008096a100475080040840ba90003a880140801d990c2f808064080424300b6288074080e3690013f0803c027608000c75d640005a0894963000064801c080064d0381cc80960812323000b888020080485b0086d8807608083410008f4800e080143b39a2e080100804e6700da408072046df40044bf494c001c0806da501b78c80541a14d400d80802d0701fc8c817408002091850c483cc1113e400125d5ca0006211d8b4002e0800653003600801a080187d0f9e0c803c080122312181c805208026d50006f080080803d9d021ca0803c0808065005b18802808006a3005208801408011630110308078,
  0x9837800a04c2318001e0d5354003e0a6c399000010801e131554004e0805999014078800c080153d007ca0802e02dbac00a42d5054004608002d700beb0803008110e10022b080800ac0f0004c0800c5b9d9f38807408001390241d0873219ce4c001009b0dc100000c8002516ff80018b20fa800c42d3b1000308fffd0008c51e5e8002a080051108c44c81248c667c007e0800af3007e0080023fd48c002a080655f000bf8802a655cc4001049587c002a0804b6d000360802a119d3c003808001a503c2e480165116500002c76f0c002809e7e4001a06579801300800a130029288392080749b00028c81d2294840028808069b5000cf080241c60f8002c266b700006651e3c00de08000d308003d106f3390016af8d8c008c0339ec00120801837003f208034080004908007b5041ef9003e04cfc4000a,
  0x20d5e4001e08a2ed7000020800a080004708000490a4a8500184a26d400543ee944012eac48b801c60659040174433e240158054e44002e0803a0306d998804808dbb800780d4fb8005608ccd0f00001c81320b6528013601d82c002c30df0c0010a8dc44004e08005d5019f38800608013190cad04805640bcb0012008001a59573d080f00becf000642cf838000808038d5001f1880220b292c001ad41020000c080058f01319880a0080035f0396a8813408000b50a38e081ae08000b308002330597cd03b62c81980030278d380022043f2c00020803835001570801e080755f005b3c800a080035940c3e0800608018550d032c80020806c5f00b0b080fa529ee40024080051b20d84c8036080402504255880301056a8001208008f5003e34803608008290176288282090d48f000024801a08013c3013240802a0491fc000c69eb1c0006,
  0x803e8701057880fc1be9a0018801b29000ba0872bdb0000ec80100ed2f4001808000bf20df6c802a080001d1829288036046f74011c1ad9f4008e5007a800cc17ee60000841e870000c0801529004d48802402675000040800c070ea0a8809008004cf3406f880320804955001bac803c08013af000c2c8018176a14016015d41c008630233001aa173f24022e08042cb0258408378080002f08345080040801c8100e83880120687240026021cc8001608029ed004bfc800608000b5151fe0804816f8f0009e0802f7d012d8480fc0d735c001c0800841005c04803c080a9390029dc807e05ec50003c08004930e59688038080026b02db688016080664100042c80a21c11d80012701a6c000801aa7c003a08004a90e9c10800e044dac002e089b680036080fe9b000594803c0800dc908afe48104080128f00555481201305c40018,
  0x80775d00062c80469a2630016a896654001e0800833002d208058023190004808001f708b3e080149436780042083294002a08000e53d55e080660fcf5c001013b4d4004a0809c7f001760802a080118d0a97448012080206900c89881183509280048092319100001880fe080cc91001d44826804a94c01e68a2550002a08020e300285c80022d12b8001c0801ad700eac0817c08000c50ba0588102080c71b000adc801c2f99f400ba08002e7106758804447b130003c09e4bad000008800a0800a390077048002080033702728080a0d97f40004a0803b1b00ca0c802a07433800400804aed0071b880d254c4a400cc2cd024001e0802c1700a02081dc08011150179c8831c0806947014370802c1773280022080c301004404800e45db380096082984f0004348052080022d19825880120806731007b9c803825a924003653d5380046081aaf70002ac8042,
  0x800f0d00fbc481dc08003f103d7fc808401e2cc001208001370aae60800a080475100e31c804a2b29b80028080092b3551b8807268e37400065200380042080668b00137480263f8ff800f6080395b0007ac80a8036b8401903fa65c00120829f33000ca8800e3f95fc00280802f0500072c8018082c419000084804808095b90001a4804a0800959043f788190020958002408010c10b43c081f8044910044a0843fe10003b4800c081037f00081c804e0800517006fd880081aabf8000c1af1e0003c07ffb8003008002e70beb6880464a5e0c000c0801ca31a1414826ad15a10000e08025930a7fcc8012753f70003c08a83d9000038802e08000e901a3f480860f48b000060c6c2f50000048054028814000608ef60b00001080400808687000f90808a08215c9000b0480081e157400160cb8e0000e38aa0c004e0800b65001778801c0301b0037a,
  0x8002810e6d6c802408009d9017a9c800633b6d000440803607004e08803a07515c003c339c6c00320800409005fc8800408072e300a17080b40800f5b001bd880540800095060480801401d0a80084024a9000340ef1d800140805aa10002c080060803b2d0003c4802202ef50003007daf0001e083cb1100003c800e01d698009c3383800202037e54015e0806a67000a4084ae4a27dc00020800e59019ba080060800cf700b144800a08029870b964080360ab474002408119530022ec805c08020ef00533c803401fb240042084703f0000788030479c28003807c1d800bad09bac00b4080743f003ee4805208003fb085ed8806e0391cc0024a3de0c00a006798c00e6080671300266881a808006f70165d8800605e884004a0340b80042080017b04f34c800c0800aab10fb44806608000df00fe30844a080010708001250eee45005208007bb003828802a,
  0x803611007978807c08002cf08007cd0084f1000801f9a000ea4f73540004a1c424001809b0ac008408000b30a095c80c60cdbc00062067f0c06ba75c6f8000c080463d000a3080220801fbb01437c800c08002571f57d48008081178b000124808e08351d9000258800c08082b10033f0802a02679c00800800b57016f7c802883ffc400928547b80016cbcc1c00905231ac0042100002b080005955723900083b58e80040932e38004801f21800560802da1024d24802a093a7800d008000d30800175158bc9004408003b3365ef080600802ce3011750803a0800aa90d671c800808060bb024ff4812a080074b0049f880f20802acd00238c8180021f8c049201edf0000a1b4d9400140d4a4c000463bbec00420801867022a2880600800c91086538809084ca08008c080037127c670800608017c900ee0c8040080be7f00020480360820c95000fd8809616b7a40054,
  0x8030950238ec8014080490d0023bc801008002f5b1618c80721e9888013208001af01284c80d47a8f6400660800f1704b0e080128d15bc072406434400ea080038f22caa08096521ae4001e05be18001e0a92b4005008069d300925c80be0232e000260800c9d30e8b4800a07f80000029f8ffc002a0800dc70043d88010028cf8001248b94c003808046d500136c808a080a82b000220801608017b301f56c800e5f8378002e58464c0014170dec002e13f5d8002661919c003c0800565005c0c80840800bb900a9c4801e080074b00f9b080540a04e7100000880727a6f74001607168800480ad538004405366004fe09a84c019e631d18001c44f250001e080648d000834803c2d10a400fe0863c000e41dd7e80160080015d080016701c1b90014497b70003a082510500009c8014080048100cb6c8006,
  0x80199900321484540e085c021806d3c4022608dc423000060800871a2b000846970e8004e087124005804284c000e2bc3a000100344400026082848900025c800a0800e7500936080205dc6e0009a0801da701c1f48054d1ec44001a0b17d0000a14ee3c00302af00c00022b20e8001801a2780034080125310c980801e080026908002770202ed00f208019ed06a7e0804608001fd08003e501ce85004408018c70d366c803a080010f00d218817c03d460056806c2d0001a0800c41311cfc802e08014b1000d80809c080005314b7e8802a248d54006c14c01c006e0801381048bc08030032920006a2729340006080004f080009715720100120800a39005c648018080401b0071048030082eefb0000b4802a0801a6b0187f8808a080006108001752b18bd0002092305b000020801c01cae8001e0801279171a74800e06bfb0003c4298c800100800125364548802a,
  0x8006fd05fde4804e0800185ad64488096123b94000e08222cd0001c080101f2de000507477000288a09c70049c080b963000d38809008005db080064d0067c90024078b10004208017c90e75948074048ecc004e08004d51fa6988036088b4c002a0800be126df88802408001017475c0805e475b0c00620613c0008e53e3ec009c04fc2c0008061b64000639a4b0006a1b6bc4001e58b240001e0800c5b00adac80f203bde002d03bff80024608043e1001654805819e0540024020a540036080f0f7000450801a20bd14024a36af98001e080b4c700024c8006080970d0025808020078ec0001608012cd09cd5c802c0de5b4004004035c00983c62e400640805a2f020a0c804408069bb01168c804804831c001002cd6c000e0818431000a7080040802ac50009188018082278f000858802a8b1ed400b0,
  0xbceda000120308c40042081dc4100088880300800713034038802aa2c174001a0811f7d0007d0805203faec004e080012508001b71a7391000801b400001610640401f8080539500932481dc08042dd041e24802208006bb137868801a0377bc000a0349e0000808fe100004b18838003e080574d0246c4802eb92ad00036032d54000e07fc48000a0881c4006830df34006a100009d01bf90801806ce4000265d6254001c0802a4f0101f4807a036b78001803e618001c080002f080006d1740610066081fc1900015c80b00800e170063ec80481fcc1c05aa0840a1b0000908074cc77f800225d9a740066069978002408001cd1cd6d080c2081e35300048480100808d910001a4800e0807d3900031080a60ca9a4003020df0c0002080045500f82080b20875e2f000084802008006bb026d7c80460812fb300249080500802ee70023f08016,
  0x80b01b0001f4800c092968300001c800a029b20002a36cb64003c067bfc0096080148d003018803271aba40042080002f0a8700805a3ba95c02b608000e5080013d139861003843af30000c0803661012c08800607d5f400420515c800120801021000dc480161c7fe800242d02d0008a080526d00fc0c80503b80fc00c408002411181dc836e080044501977881140800241047f3080dc95bff8001a081c3df000e5480040801051110e44801e0800151094bc0803e08382db000064800425c11c000e0808189001e208034a904e8000c0803e5700042080a20800059080050908295d013e0800071201060806208003fb26465c81022a981800040807b770006f08006080f50b0003e4804808001af00d1c4800208005116aaf50807804478000c008026d500160080b808837c700003080205d6b5001da23bd8c025e08000bf278c60801808000c10800151029cf101d408066070003288058638418003c,
  0x801d7100090c8072080524b00e418802a081bb81000e94804208056ff01e69080120afaac002a08001bb00c7388054c65a9000262b391c0066080496d0004b880be0851aaf00005480441e0d640028080e4e90042e480081534ac001608002a509df9880c808082450019a8807013e1680284023f90000c0808261000c088004063bd00038080175d04be60803408008a500ea4880f2080044501c4fc80ae11acc8029a081c1db00031480100805ea5001734803606bbc8006808007510024588010bee198013a081f1390000ac802208001c90844b080a8080314b014dc080664a25b400b606aca800120807d4d00034c80b20800061080008b59358100500800175080038f0258a10016a86fcc001e3807d8004432c990000a0801f9903d6bc800205745800780800745500a58800a0815f790003cc803008003050597548002081848d0004d0805a0882b6700013c8436084996f0000f080de0801b05016e0c8044,
  0x18dd10009c02fa78002c0800565005ce080180a9370000c08dadbb00003880ba08002f903dd9c807808b46ad000014801c3ce81400b608005fb6fcc50804e0804451020aa480ba2914c000a0030000001a080001f1d6d34808208024d70235c8806c08002930153f081ee0c72ac003a4ac5e0015e67936402647f7aa402220801d990469288010038868007808e5ecb00001880620226f4005a3abaf0004603f0cc0026080135700bd3880ca2cb6bc003e8d077800580a2bb800021ee47c002829ff64000e0805293000548801e086f4070000a48016080002b2ef0e0802a0809793002fdc80240ae6540006106a28015c08003e504db8080620800251021c148168080273702aae4803408029e300f8dc80ba03dd700054080e6c50002e8809602c45401a0122224029e08043b5000cc080d42b43c8006408000df0800347078ff10012,
  0x447e0002808045af0038708036198b1c001e08318050000a880380dce5802200821b750009a88062029464054606dc18007823e3580040080013d080035b031d89001808045a3005c28807808005290165188054081f759000090800616dd5400660306d800840c7d1000380800c73001d20807071c28000321016d40016082556d000150800203f70c001e0883a83000110801e093ed400300a630c001e1a7838001c08000833c23a0811a2d3e640026080091dd751e0803003a94000283cb9700036080139d002cf4817a4a9f7001d40a0d5800cc08000e911d390834847244003cc08006fb3197b880140804c0f001580801e0806f2f00d1e48030116e7c00120833305000140800a079a04002008407bf00007c801001bc54003208000d3080022d0433d900220802b8d002d24806208001a3080025f03fca1001c575298001e0802a6d001014801e,
  0x4580800ea080114705b6fc82da080305500a02080f00808ce300090083060804ffd01233c803609cbe8001416bb20003a0800cf704106480141decdc001e128c48003008041bd021d88802a08055b100b194801e32c96800128bc424000a01db20000c080001308002a10e1709004808001fd009b88801e08247030001ec822208016eb002b0880b612451c000c0830af90007fc804808107950001e4801e988b5800100803b9b01759880180803c0d0277988392cdfa54002e081c85b0016c880060aef9c0044d97c2402f80958a4005608022a311fa88805a082efaf000074803008b51e100004c807e0800e2f035a3880065795ec0010c7e8f4003c0802ecd07e66c802c0f51d400240f0adc00400a8b6ef00000c805a03d9e0009c0800107080025900f619000c0b3730001e0800871190ddc80840a263c001a080007f0651f880fc08029230113e08034957a98002c,
  0x903c8500001880502fed98003001f588001c080079f007e9080360291b4003608014b700295880180c2478001e3f9024004808001eb0d13dc8176b3b5100034083568006e08e878f000014804e081e431000b50855c9d79e80356080b45b00023c8036091b2a300002080060801ebb0086fc801c0805957018e948042080023301dd7880241c8e700036080a76f00105c80020a7da0001202d9f400a20bde48001c080058f05c400800cb45118000e128adc001e0800b891e0df080a008000b5080014b1350f1000e3ff62c002a080cad900226080760996c5b00000c801e673278007808d2a39000048800244ff840096581308001e3e82bc0016080265303b310809e08033c1003674801c26e3740074080221b0074448042939ef0001808006fd007a20801222ef14010c08007090220ec801205fc40003c09ab98d000018821801daf800d8,
  0x80179f0224a080020798ec00460808609001d1080120804d95000684802a0800043080004912112900200c9d18001c1ed7a000900357c0012c080580f0004c88114039e40000c080010f2346a880144d9200004e080154106f2fc80540803749003bd480540802aeb00946c80420a3e2f100001080240802bfd0196b8800a080006ba8b574806e0a0e88003608021d700616480b2748b48003208000e3229a9c801e084c82500008880d03a68a800c20800b2d06988c8006092428000a08061cd006dec800e080011908dd1880061b4e640034082a76d0002dc82880800dbd005e74821e0db2f800c40800abd002340800e359c5c00520800071a11180801408005db023eb8800408090e90038108056056e4c030a0800fa1021bd08098200660006cc5cc0800880588780024080107b0f75f080360a8ed6d00000c802c074d64002a081e5bf0000f88006cfab34001e0540100004,
  0x80011b080016100f6e10070080221b0ca5c08006c7f56c01b2080092f3fc0b0804822654001200800a49003a0081ea019ecc002a1853b8002408140db0002d0801208008a5002ed4802407b7ec00060801591044ef8803208002512128fc82e208018ad0451908130080001308004071973714002ca53340006080018502d2808018080089b0b5cf0800608000490a38f480b40bb3b4003402e53c0012c639f0018608012c1141d7481580801d9f0434e482e8aa1d0400460800bb7121e1880060800b7b0065dc8032a5e6a8003a080023b0936e48038024b740070080b1f1000834801819842c0008874d3c00101242e4002a17fd90000e04d8c400dc64c95c001a080017b016e68817a08109670031fc80960a878010000088082080cb5900024c81be08052c9016e58847e08b05c000e0468500028080875b0015c08032081b98f0006d48024076484005808001b7083c648042,
  0x810c3d001518802608006d900b30c803c08018c019008004cf00426c807208024b510695080442e1fa8004e1c1b4c00881c3d34005077ad7c0064207864004a0803ec5021ec080168deb2c000808275c003408012b5127974801e08016f715bb20801e11466c00cc080555b00579c809208007c315dbc880a84a9af8005a082c7190009dc80360d2f58003c0803a79003b80803a0800c89634944800ea9403001a203a044006c0807a0f008a84818008010850018fc81c250a510004285c17c00140805cbf00062c80cc5d959c00f0080023900c26c8036b62f40008e08002e74b2cc4804e1fa7a8005c080042700631080b4080c019000de88120080157f2ef0e8811208098b10007a480de08001f3007fc8800808025cd08790880463b361c00420a82e8006e72032c000684164000300801cf3000a6080120800a6f01453c800c14fabc0102,
  0x80092308f9e8802aadd144002c37928c00240800a8b003d04805a2b2be000460805c33017fac80980800fb500118c80a811812c01cc14e2cc00aa0800e3b08dce8801208523bd0000748052306ba000e016e1a0007808013690c00b0800402b8a8003611f7fc002608091670063b08120080644f0072508484080671f0085f8803220bb64001c09336ab00000c80127df208008412ff60000214851c001c08023630ee0bc801e08f3c890000188066c2a33c00b02591bc01020809ce300a62880dc0824d6d0003008014080014b06158880f4080115f0077d0800808155b9000be08004303ee8009c0801f0d000960802c080a41d000358809415cf600140149660009408093e50055c88026050d1c03760802d1f012e40809e06e2ac0064087e7d30001148014081947d0005fc80060802903017df880228abd840042080010109a14080540805f57000d688030,
  0x8005930589e0802c0f71680156980284073e0975a0004219bd0400240800241080025901f57d00181ccf1c0004239f9400560800047080065b05d5f1004208210b90009748040459c0c00b0084bae50002bc801ecefb30000a47ebcc00080800fb3212174802e272eb00012028614000608001990268208060083426b000120806e080121f08f504802e0800d3d006b5880180807115012f78808a14a1d400305d22bc0096cad6b8005404a73000184f0500002008002830107c08058080021d08005fb008911001aa238740046147270005409a7da3000018801e080da150004a481c8289aac00a4031814039c0810ad7004e44801c10e6cc0072083c2770000c0806e01b9bc00a0083f9bf00009c810808092d7001404823008008db009eb4800a0aa160000208002f90210ac8040080015b00db6c806e08c4400006262c6c00580c1bcc001e,
  0x67be4004a2e62c800425aa16c00720813d810000d080300883f5f00005080540800e6b4d3e78800408000c10c1440803e08067bd00026c812a0800071020f7080140c8a6800280a70e8003c0800d1303c300802a080177b01737c80369ac140005036a160005408001a50161f8802a03ca640036cee448003ca4f54000b40802ae3001c88801e01e904007e08000df1a55e0850808018c70cda70805027221000183dcb4000a0a3dd000060b7eac0005608026c3001844801008004b102d384800eb57cf80018082bc7f0001d880406a117802400622f800380f6938008acfcf5c0028080008908000a3b339ad00483d78d400360800397038088801a080006d1e8b1c80184a0c14000608020b9094348803ca82750004208029ab0311b48016080109100144080080a44700030510a7000ca3d2c3c0048032a540006,
  0x19b48001e065a9c000e0800f310942b0801208331150000648046085daf10001e0804e080249b01527c80740834a8700032c801808004550c2564800a08015c104c1b88068591cb800121bb2b4014253b62001920803ab70003e4804a08037c9003d58831c0801d23005fd081b208002cf4c9e1c80049f13bc009608010f3015b288026080a7650002e480121228a8000c08006170412d0805808002810061e0801a0825a450000c4801e0802363001250800a08000e9080025f014575007208172d500217880360a3104001a0207b800840822d00040085675b000210856408006df1b05e8804405b240000a0800e27021384805c08003cb01145c800a080881b00132080260808b210019e4804e08068390002f8800c08001390208608088336db0001408007570029488022080268f05448c800212d2a0007262a95c0018116014001c0d14fc001209a95000b402caa8001a05c4bc0004,
  0xd447000182418400072080188f0e974480100eed1c006e081381f0000e080b408044230082d882f4080bee50014b08024157958004608006df08730c803e79a8400046138f3c00480d6c740060043ecc001e0800fa10730c8809608010c100209480181574040060082ff95000924800c12cb9400a8080010f283c1480480800fa700543c82a8080545f01350480700801997002ed4802c08002ef0238dc800608001b110ee00800617915c00f4028344001808019ab0008dc801e08004a901a760804a08cb33500004c8082083b4af00004881820810e470023848016084626d000258803ebe1114001e08a2e89000020804c08002c5008118805412df200008081830001608016bd00e01c808410dae401e8095606d00003481ce8ea09003e808000a3080020903bd61004a83aa6c002208189bf00031880840640800072080174100acec801a28c71801c8080080500b7988058,
  0x8032a7000698805e08018f50d602c80847cbe940030080448300630c801430cae4001c0818ccd0000b4802a1a3b8000da08f11c3000064810c08d384001a340780008805aa5000140815aa50000c88016080356500098480148fe984000c08089f5007e4c804c0800481004a4c800808008a5012b84804c0801aa710e5f48176d703b000a6a36104011608024d700ec48802e02be3c003208000e9015578809685302400c0019a3c007c08110410020c481aa6f108001a40800043080005322c15901f212dc44002a08000f108002510f4b01001809609000e608016f91f3ebc805e0804bdd006498805c9f0f1000480803c0d004700800603aab4007c75ce64003208003010105388066080017500e674801866f3d40006088c300028080098f361440826c081a08d001af880d808a958010208036cd00bbc48040081ccb1000114815e080569b013b08801c2324400068,
  0x87cc8700002c80060da3a800220806983004a948062147cb0004606750c0170080033d731b7c829e0801b910ee158802c080010d08001fd034331001208077b9001d74802210c308007e08087f700021c80503f2b04003608004a300fe00801808013df05327080964138ac0246042388021c0a5be000840800a6f316768801608003a9184ecc804e080348b000450802441b458005a54ad640018080038b06c27c802a139a100060080017b04e57080180800e7127cc6081760bce540108571004008ab9e6f000ea080aa95007cac818a0800139056d488050080016708003a901436900180802513087548801c5b4be000124d71bc0006080134f00bf108056048bd4001808007b58d8ee4804c0800959bbefcc806608001250299d08006080187d003894802a08002570348f0800c08025f7003fa8805a2cf09402060db448008403f67000a035f730044a676fec0062,
  0x8008830358f8815e0746a400ac02592c00de0805f470004f880320803a4b009fbc800c0a952c001201c348008443c39000120505e4000a0814f8f001a5880b408003fd032e5081200802f81027510803c04b7f8000e08047510007248036080553d00a330809601ba6401ea080353305a57081aa080018d0b72348126086be7300003083720803b9f00927c8044041e7c0072081ceb50002c0805808000b3080013d05c2b1006808009070e5540802208d465f000024801e02e5c00020080005305b400804801e250000605c8cc004208000ef080036d0756a1005a0805a7f02558c80b40803fbf02f4ac800a1f64700038090ec000180801565003d30805808000f101eae0802008053470360a0804e,
]

theorem S0 : RSFrame.seg 52065240000000 52065240997576 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510104500404054150045100045050410505104405114151551014014554415504505555104551511410515544104500101014454501544514504114144155554155555555155555555515105545155555555555555555545155555555555555555555555555155555515555555545155455154545555555515554554555515555555555545554545555555555555515555555555555555555555555555555555555555555555555545555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555155555155555555555555555555155555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065239991808 0x0 D0 7633 = true := by decide +kernel

theorem F : RSFrame.finOK 52065240000000 52065241000000 52065240997576 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510104500404054150045100045050410505104405114151551014014554415504505555104551511410515544104500101014454501544514504114144155554155555555155555555515105545155555555555555555545155555555555555555555555555155555515555555545155455154545555555515554554555515555555555545554545555555555555515555555555555555555555555555555555555555555555555545555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555155555155555555555555555555155555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065240 * 1000000 ≤ n → n < 52065241 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065240000000 52065239991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065240 <= b) (hhi : b < 52065241) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065240 52065241 RSData.cov b hb hlo hhi
