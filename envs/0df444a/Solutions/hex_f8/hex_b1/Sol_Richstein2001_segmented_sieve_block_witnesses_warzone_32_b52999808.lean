-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999808
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:02:16.17103+00:00
-- url     : https://prove2.me/submissions/69d7a718-32dc-4c82-82c7-df1a0cfb9771

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999808. Every even n in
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
  0x813ddd0004f8800608000c502646c800c020f64009c02bfbc00480def6c007ad01648000c0833ba700031080902fabb000062bcda400300800ae57cb07c804e082415700020880820994bc001e080050b0f87788002d6bb0c016e0c3f6800be1c9eb4057c0815ed1002a9c812e0489e8002e0800aa9094b9c800802e85c008e2906d00098080011902fba080103c5f40006608007cd00666c803275f0d0003c0801fff17f90880224a5bcc00e408000a706a1f480aa021088001e07e08c00d208033fd000508811e176b44001a01cbe8000608009f5002c74801e08013190096a08022081412f000ffc8014020d4c001c08d7213000024803c0dce3c0048098b44007e1c90f800188f23680014030fa0000abeb6b4002608023e300b8c08064080276b0184f88080080010706f158800a2e449c1636,
  0x8fb5c0020080260f00b84c8220080052900330c80601c677c012c037974033651c7800312d7e464001405072c0040750f54006208004270f5f50800a08004690227f4802a0800c6d81cf48806c0802051001770803e73e8b40046080020977cda880020817a1f0000c48006080341900165880302240c8000c2dfbe0000a080338307998c800e08009070096d0800669076c00461a9d48000e0fb18c00360804f2502167080f00803a13001e108060080121f004a5080040da3e8002a0c042c00f04722b4002c30aeec002208012731bf2e8801808001f306304880b0071b5800600800c5b0812d88216766964043c08a810900002480b60800577067388801c08006b9047640804e08008a5d8cffc818e080640102543880340c1b60007801b030002a02d8dc00420d24c8004a0804483005b9480580801a87169dc4802008006fb00727c8016,
  0x83a42f00052880140800463006a408084080013333f758804eb5bea4004699ea30000207a434005808001bb33c87c8048052b9c006c08000c5080011b0411cd00180877a77000084804a01caf0002a0ce7ac0004039f5400f8090efe300001c801e080a5290046e8804802cf6800a6310d1c005408003f1087edc8152080501d01ba00835405ab0803ba1002ec000a272a300020581e70002a080026b01bf64801c36c7d40036448ff800181f79e8005408000b5293f4080380220f0003c080889100060880160800bf5002b5c8002c65438007001d5f8001201e6b400b6080586f001048801008000ad0ec838802c08461bf0000408162023f44000a097efe500001880064f9bcc00240800617004b3c8066080004308002bd04e919003020113800120b4d2c003e08247a30004d880460807b35002bd48102290e08000608006fb363a2c8054,
  0x48798000c0806a3d00ae30818008009ef0a0470803e0815263000104808203aa7000120807ea70002dc8042080015b092b688012080085900282c8032449060002a080518f00fcac801e0869383000070802808004ff01314080320803a27073c24809408002e70800347024c55032a082a089000ba08164081267d002d08807208079010108ac815608005a72a5c688040080016108001850ef7790050080023b08005d5011069002e08000f14c8d1480381e394401180802e190876cc800808051cb000d3c80f03f715c002e0809bc500252080327ba8bc001212f428008a080099b0045ec80280801b83114f54801801c8e4007e05dc78000e0809a610001ac80e41b9524000a080109d00963080127aa4a4002c0809b95000374800a1401000078080017b025a1086a4080025102003880100800425027fd880140808483000280801c0804b070005b8806849e6b8001606dddc000808001671bdd8c810002a72c001a2b0cb80010,
  0x55d1c0004208004cd25f0d4800627afb000300e63d00020091eb00012080075529112480782e3f84000a023e0800ba0908c89000054801a08006550035c0804e08002e70626a4802a08214ff00019080900803b59000d3081e60800fa319d2b48174080096b006484800a0802287000f48804e08006a37939d4802a0f3f1800240e1c90000e080fe400b408b86390000a4811408044bf000ee4847aa02bf0004c0801933003318802a96978c000857bd7c003a0800f31040f20800601a244003c08002f50f7bcc80120800d6908d7c88006080061f2fd09c802a08000e3080023b07bc79000c547c80003e0800e9b014f5480a82651cc002e9a74d80032080013700cb548034d8d0ec002c0800a2100257c8010080013308008f900fe4d006608008e121dd288006080074f026514804804070400f00809e3b000ec481e20a8028005231edbc0042080025f415e60808008196210003e0807c,
  0x8001cf08043080980613c000c60ba9dc0082177a5001f20801d35027d8c803c0c216c002c5be85400160800a5762fc7080260808b13000f04802a182930002453f6d8003608015cd01c7e4806a080120d005e3880200441980058b168b8001408517db0000508144081d7550001a8806a6c413401100814b8500076481fe0803571000da8808e080026b09b8a480360c1f5000603fc510006013d0d0014c0896d5b00008882be0806b87000994802803144c003026321400a2080004708000bf668dd90018033678005a08005170049ec80320800cfb069d40800606b5cc001003393c005a0e24a0003208006f701930c80460800949916d10808008a7d000340801343007a588020080f3af003bf8802a0868d4d00018480600889dc00a816f23401d2080163d00e64080440c4bb8028008001c9ad24b8817008004490591c880be080013d08003a100c2c5004e,
  0x6d75bc00320806ef300ebc0801c11bd8800080803325000d48804608003cb11405480180801ad519353c80123ede58003e083ac4001e95c12000043348a8009cb49ae0000e08000c19cc8148024172e14004c080025f08003b901ffa50030080016f37280480aa0dd6b000b805010003e01c0e400102033e9c024c26a91c001e0c71c800582de868000208000d308002b30d69fd00845ff65c002802e9bc007a0ddcd800a617a53400842afbdc000c080033d01a4548030026e5c000608027c101a9d0802a4647cc00141157ec0156066368004208086b70024ec80040801b2f004ecc801e080123731d460810e5944d4000c080411501077c801e775d10004a08021850731848162c2a608008808065ad006828820011483801d80800d8d001f9880b6080060d00bb8480820801a89000c78809608bf02d0000248006,
  0x79ee10019a08d98c00040ad4cc0030041ebc007e086685700013880d20409bc0002139f70004841c1a0000c08617b30002188076047fac00064671900032080420700115480060c7ca0002853cf70003c2b5108012c08004fd01e60080080801fe1018050801c08006cda96fc8814a65e5b4015802dde40132a0dc500256080af6d00039c80ec080130d0b779c80d6084038700006080500d4a40001008003f104e42080063842940032080109117f390801e08036ad000eec81065ae988017a026bec0054329d0c000eae7850001608a355f0000b480180802ddf00c4ec801e08038a703a8488026770a64000a06e1d80014070130008e32da44001e80dc78008c04ada000ba01a93c035208003b300fd98825223b6140152412ac0000c0800bcb0142188054076100002e,
  0x455ac0048297b04000e0820e550001e88004067a400062257524004045a44c00240800a990215ac806c0800bcf00e94c800606d1d0005a759d2c004e080035f010c808038266410017408016751266c880660807c8b0011ec827c52f9c4011e08000fb0142688050223568007609a1ac033c4c6a940066080166d019ae880b60886ea300007c8006080319100b0e08054080018d024db8803cbfaec00030080136d000ce080100285c0000e03c9d400061d7f280084089b70007608000950800293029b8d000e0806a4b01d278805a08136c7000a0c81060835f8d000108802408000ef06f900804808108c7003810800208078350001e481660dc620027e0805aa9000ab4800c06398c0016058fe000080bb070001608003d73e4f248036a8aa880066080a6f100210c800e080703301f0f08072c29894027c08cd1c006c083ce40256,
  0x80132d00bd48800243483c001e080438b000fb880180804903001c18800c0809c2300023080223a5d7400620803605023c988084cc6560021c0801b230092d880e40801e95012ce0801608034630035f48032080513500763080fa08016af00531c806c0802cff046f4480140800599006ddc801e0804bbb0387e08076080035b0051cc80080b0bac002a080014b013010803a080055d1dd234803c080111500c44481924fefc001bc09aac3b000018801211c91c0060755a24032c0801ec5001e148102020ee8019008047cb0071888036380c7c004406bbfc00300399ac00249b1ac4001208006fb07eb98803c08c95000a00fabf000306f58b0002a087006f000174801a080009701ba18803c09cd467000010808844d300008008007c907cc0081320801159001bac8096083a10008416d7f800164fb8dc00301043ac00a201ba3800baaa928c0018,
  0x1da08005408000d3080015d016571000626f1ac00180810e17000d54800c2bb52c005e0808663000420809220c74c000a08104b30004c880300800425bcecc88042029d0c006008044f90005f48008080028d0119b4807e0844261000128807c0800c91008040809c0800233039bb8806e083ec1d00004c807c19407c003c080017500bcdc84fe0806d0f006540809008000bfa2d26083c806ad30000a1197e40012080274d0ac4b8802c0802e0702518080180851a6f000070802a08000f103e1ac801e082a72b00064080ac0fc078005a0804f91001b548048049cec00140800a634a7b0c8042080314307e1a8802a482134001e0e1718003a255bac004401ff4c007e15cd70001808002830086c0802a5a3b740004097b7bf00000c80c264dc20001808001cd080047f007c71000608086870146d480182e790c007e0802c69000d5880281ed06801ec01d1f0019a0eaed40052,
  0xaae698001e532eb4000c17714400300c0c8400300b5a04002a0803c1f015660800808009fd00aeb08054058658001208006110080bc800a08001fd094f5080260838dad00017c8016080028d42e8c880f80800853001dd880e4080bf9300038085c80b8f50007e08076df00f36c8038a0f0640018080d661000724800a0802da101b24080181a66d0007e0a01dc001a04fa60001e0800f0d03a034803a080061f05511080020800161d149bc803a0276d8004201baa4003c0765cc000e08081890011e0801e40708c00160800f31312798801e08003b30f95c480988be4c4015c080634100f0648046b4a488001e019f14002c374284001e9d19c800420801ba7047324805e08005db01b2588030812b38058a080138723e5ec82a60ae7567000008802e09db38500000c806e080006105d680801088cb6000120806f790007ec800c08004070246e48026,
  0x805fe302569080162bd8ec00260801db3017de8808e3c05dc000c0801d2101bcfc8060080098937b20486383717ac00660800049041f08800c080505303a870800408013bb08d7f880421a940c003c8cfbec00423aad18006e080b915000424807808001a308001a5017e1d002203bc88005a08fb80900002480c817e00c00a8080568903313c80c0080eb6f0002548012082a200028081f3630002108014bed43800120800c6d061a6c805808008db0063e4800c24b2740080082be590005bc804203e5b80064135b70004e08000e302baf482a8163d6c010208002e7194ec082980800251034b9081580885505000020807808021f500083080160800e1d291abc800208003050502c0800a491d840078084481b00053480300801afb022344804a08051a3006b68807c080079f0128d0802a0804165001cd480c699ea900038080005908002c521550100ea862ed400100859ccf00006c805608017412bcd2080ac,
  0x2ca14002e0fa42800cc10b3600572a67684000601f490000408001df00a218808a08022030646a48032130010002808011150cf12080a49f966800d6082c95900018c801414647c00640a846e300000c803e0801e6d000c80802808002cf020a30801e0801da710638c80800806079001b34801808007eb00682c80a208001b1008680802e06183c005a01f770001415cdb800904fa698002436cfe0001e080563901381c80700809cfd003e4c805c08163d9000374805e08001f309a2f08588080058f1b7bc0806e9cd4a401de08001c101555880060801ae300504c804a1625c8003a8daaf40044266764000608db0000d609aae0b00000c80200813b1d000fdc80d208005cb0059b080c008059d101f0308016b3931c0068080009508000bf049755000408001f300b0dc8080080010f0c515c8040080013d080028101de7500380808f4006608717d9000070800a08092750024e48056,
  0x8696bf000030803c7248a8003653d87c005a080089b002c5880020802eb10184dc81fe0805b802b80800515a6da3883a0080065b10ec7880503e6558000a020acc0006357888006008000590da68880302bf1e800680a8f0fd0000088006223ed4002808004551dff648060063474007e080075540ce00803e766bbc000a66f330006c08002230331f8803e919afc00de83cfe0009a08004810f315c800e0800a7f0b8d90803a0445d4001e0cbca0011603dc4c017208040f9031710806608004a35e3a1c80a438ac8c018a0801e4f018a98801e0885867000054802a069348001e08002870560f480de023ee0005630139c00a2080b951000eb0801608003fd005a248132080025902142080240808e690056e880ba2d855c0002210920001208004074f2e1480543d5cf400240815e3500071c80660806ebd000980804e0f5bcc00a8,
  0x786600098080e681005db081960e955c003222bfa0004e08007e1064b5c800c092522700001481ae107bb0004409d298002e954e7c0054376c8c0018080042d01bfcc8002165af0010e04c9f4007208024cb015e90800a58629c000e0800097080028702dce1001e04678400160800455d4b21880080801bd7005878803c08198830013908010a49cd000aa080076180b2ec808208027a7021dc88032086caff0000ec80b86dbe6400ec039a84011203cf18026ca22d50005a09e42c000a0805aa900079880320804997000784805208055c900174080080803347021dd0800c05931800300ac4f801c0080016100a48882ee7b54e4001408000e901bf1c802a3a0460001c08018d11225c88018080047f01b79880da07d7ac001208bd4c70000a0803008097330002c0803c02010800060f31040010080b56900af8c802c08b2dc009a,
  0x8023f9000674805a0802a1301a2008084037d6800601495880082080018598cd6c800c080015d11aaec805c080074f038cb480180802e6f002bb4801608001f72acfd88030080031d0c7c08801e2807c400d4c75a4c0022080006504ed80806e08273c70002b480120f6880000c08052c7001f588112080518f00093c800c080044300c7ec801805a174004251c048024c254520010a0809f3b000b24806a0801dd70022388030080100f0bd978821c440fa000de0a2c9c01b608001a3163e78824801db48006c080018508d130801216aac4001006dc5c001a095e2250000288046080377507e7d48008bd731c00100808885001854800604a970000e0800445516494804208000476f31f0808a081981f002294800428a70c005679e5980006235cac007208005570575688016080094900657c80da0800377004b088178081dee70009a881dc08001339d5df080a808000c70279a08040,
  0x8010870c3abc8008070b14000a080704f0178088020466a38005a1a6d74000601d21800780801733228c38801e09bdac00220df57800500820ec90008f880540800259006dd080b40800257015ed880b477a620001e0800d2b1c34a48048080077900580c8058086ca01000024803608749e70000488026c88e9400280800f43241a1c80206db61403520802e070006d882940801ea100d41080d8080014b0760e0811408050e30069a8800613a5ec0014080260504d06c80120c3fe000360806283001c54805a080740000c0acb6b5000008800604a614002a380858002e080009708000b310f76500481bdcbc0126028bf000aa0819f1500022c801e080e2ab000d0080120803b71034fb480be080047f00e520818808c2f0000607a6d4002208057a1013e0080e0081c53b0004c0811ab20ad4004608013c33d6080851e08088fd00062c80220315000024080166f000e888002,
  0x371f8001e0cbfd0100000480be4d69700006433cd4003c01e6e4002c081e2a100013c841a0800841013340803c0801ab1021578800a0812815000714804a0a4260005229ada4009cc662f4001208004273daca08054080425302eed880f8038c48001e0dbfec01600800af32f7714816a08572a70000b881ae080378d000984803c03c9cc000e56e05800160a79f400020804e1d0022588010024fa8009808012b934118880580800e170ade6880560800d3d004864800408162d900033c803eb1f1e8037008000c125b22880c6080177b007d34802a055a28000e08f0dd500005c803a03ee38003e70c9b40006080017b336350801846c460002e080095500de6c801208026ef02e260808667796c000627501800661ffcfc003008001bb0086b48040085ddc006c080006108f91c83e6080035f03f93881000801aad02e788801415c0b00082,
  0x62fef80032b1385c003a1a75d00002080038b0067fc800a01beb800140800641002b7080b80801999000ae0812c0800c113f00788132080013709054c802a0801a87083a30803e10d2ac009608002b3020078804c0801d21008070815208000a7040b5c80ba08083b90059f8818408025d90023d080140806dc3000ef8803a080419300083481383b6cf400e68f418800120809fe5001acc804808001670418f48094081553f00021c802a08004cd0051a880740809985001dc0802203240c000608002811173f080847b3e280014080152b002e4080780eba50012639a21403a8084db330000dc800a0805aa30005a0804e080cc8b000bdc806606f888001e08001bb008dcc8036080249b0db93080803b87900318039e60007c01c5d8005c08213010004108054080051b09c14880761e1ee4002a1aaa080024080109d1d3d0080081346f00004279648009208008236341d4801e,
  0x8331f9000284800a08003b373114880180801cb50032b8802001ce980022080079f014cdc800e080b5a3000dd880a837c558006c085b1a50000b0802411dd7800540800223080038f00aa61000c8230480030080520900a858806a08017cb0e631c833201fa500196080323500126c82f008007db02d7948004080003b420ffc8014080d01f00014c803cbbcc4c002802060400780818fc1000e6480aa01aa58000a080083351726c8018080762100714c808408009851f5a2c80140f92cc00460f16f8005004e688000408219a10000c08006084d6650000b4800e05d0c8001e0800f0b08c7a4801e080009d137aa0802e08016af006f5480a20800c83052380810408000e382a3c8849208008a500220483b43d043c003a08003df18e568801e054444002a34b7c8000c080017b060b1080060801b470171b4802a16e9f000080809c11006ce0803c0899901000058803408000c1085980802c2fffd80100,
  0x83e4cb00026c800a0800b474b1c2080620800e2f001864801808040db00167c8030093d73b000014803c0804f810002e4817408058df0032a4822e0808ac70007308454080007f084d9880f0080f4210046988018080009701eb28801201ae14002601a938005208016cf02100c802c080002b09dc3c801e0821379000070809a0801b65015ec4800e0800251080051700e0e1005a08008e100ea14800a0800935001b488134080c500016080253d000abc80269219b800040800c8919fa1080241face800440803ea1000560806a16b774036e91e3b004660944d3d00000c803801e184007802fedc000603ae5800301bff2800520809f7700837c80262bcbe8000605608c00103959040026a0d530000a21ee44003617ba70001e080220f0045b4802a0e526000240d2d98006208876d70000d480e895e14c0080080ef9f00030480883745d4000e080044904b598801e,
  0xa4a77800160c0684008419e654002a0800fa102a63080080800ed1034be0802801deb0000608011590012e48050b020c400d808008bf007f3c803608011810028188004661140005a304b54001404810400ba054c10003608000fb01508c80526dfda00014ba7ee800600801afb002468801e2b1a74023e0812eed002ac0801a08bfbe1000014868408027b30013fc80880f96fc00680802fe70004e4802a080025938e4b080040800653047c58800e137d64005a080119b00c93880280804453012948801a034b04001c080062f0ce214801208011ab04e4f880080807207001858809008de68000a2950d4003c57fad4003009edcc0036080035503d110809c07b9a800e60800cb90811b480040cd464004e08017d5013ea88014080141b02ee408028086c86500015080267394d4001601afe8001a8ba6fc000c0492dc003c,
  0x802cff011a948046633468000c08000e3015690806e01ff9c01b6081741d0015b8855002bdb802de0cbc8400120802fc301557880300805539029018800c0802f0b02e0d0804264340c00182a2a34002e080078d9ac0808054084708004208a268500002480060800c0b032e0880240800035080006707f801000208002a151149c804c08017c91b8784801805f2d4003807465400041eb84400301b31a4003c080031d18e28c806e36d198007c08011d70029d080c803d780007c02c1d8029008019cf02d3c8801008010f3012f4880120802f6f02034c800c08027550c876c802093b7bc003408567df0000fc80180801c271972a4802c081476500058480060802d6500ba1080dc1851d803481d1fa802e808016d90171a8805c0800e6b0b7400802286e6bc00020801633004768801e080131901a41480780cee3c00120809ebf000238800c1440b0004808001c10467c08024,
  0x80076d0063c0836608009c701f53c80485510dc0008081a70d00089c8048081c0d500016c807e0806d4f00494880186807c8002443a53000ea206b0c005408061550081d4809c081618f00230c802407f3dc0030020e9c00040801697008d8480380810ed90000d4800409651c003e3cc658009018a8b8003408002b3009e70802c2788b8002826c2c8002c4c1bd0006016ff100010080f2690000f080180800a673d6e60809608008dd002f04819a081827b00070082a40802f750038b8821692fbec034208001a308001fd0bcb6900020807aed00e54c80e80804db3020a8480081d0ccc000a080002f08005a70ba9f1002606da84004008029470602648038aae57c0042080576d0169d0803008019a9001c308016080012500e3648012080427d000ea0801e3fe964001a06d730002208022f712ac4480320606c8000abb292400260ab0b80034026dc00026,
  0x8001f74ec9a0801e7a2edc006609bba8008a23992c001cb47ecc00ae99eb5000a80802fab0145e0801401b2c800460b6ebc007e0800cfb001bf080720805b4b0004a48032053348004c1f8f30001a22bc8c003c080089f005fe4804ca042a4004408016f700214c8016080aef500043880bc08d1009000020801820b91000340ece980074081686d0000a08190080006b60b1c080c00aa04003c808010210014f08274082fb1f00085880aa4b1e7c0054080023bb9965c801e08005035315f0801c08007cf0f43f8801401ddd0007c085b9d90000d8800e080025f06b6bc80184d64140010081212100057c802409849c0072025ce00020080221b0008208048080559700851080340803c17027408801808ae8800021250d400be257ad8006c081bea7000120802c3a9df80006080387101d03c802e01c62000f0080020b58fa408300,
  0x81a25b0006fc806e08de900088080004f08001eb077ee100028f6f74001e3c5960001c17eea80002da186c0022088078f00006080240800b3f016a5880a2080564b000444809e080010f080024b06db2901264c80dc007e08265eb000cd08112087e9bb0000248182046d480016019fbc0048081966f001b8480360800047045900816866dbf001c808011d1006d2080141325d80072089367100007c8016080006b08000e52a9d39019408125090014c080a00639000032050bdc009c080071300404c8046080028d1af838802a05ddec00060800a61001f38811c08002410271408016173dfc006819cd2400ac080124142ef64803602988001200e5d4000b00804327016de0800c5a4678005a1dac2c013602c8f800620800e8700217481ea08009350027908380401c90005803e520000c08007ed009b88801a3a258c004680d6a8001e02673c00b6,
  0x80090720001c803c0d53cc004e08001f706d788809c1a01f0001e3533ac003008001cd0304a480660802635005dd880d853f1d80032085978f0002bc804608061090009d8800e080033712636480b2080119b00139880c8081941b0002d8814245813c03200819fab00019c82100800223012ca4809c0804a3903625c802e080166f0634e08030082467f001140802a08004cf00399c805007b6ac000408017bf00390c80900807e01001fd4801a085cce10001f0802808001e70ae960805a080011b24cb3480425053f8002c07ab1000460800043164a6c809206abe0009a05469c00061f272000540c97380020089fa8001c080018d1e9180800e1a78ec016e12ee5802703606b805928655b4001863c264005c01afb4000613957000161ffefc002003a934006a1916d0003c080056527c3d880120808d9b0035048018080023b00dfec803c,
  0x2082c011c0823f8300074c822601a178004201ebc400f60802d4300106880b6c438c4002a0801cc91877788004080048b008220800e01d0d4002a3895d0007806e8000054ace2d800f607999c0022132498005642370c001e9cbd400040080055d0e18408018080017f00ab30805a0803eff003e7c84620800b1b05e9f8801e0819dd70006fc80081fbb2400b20802ea30007088020080035b0065f880240657e0000a04560c00ae08003ad08003f500ba31000808057d10004608030080ed79003a0081320807a15000584804208024dd08c348803a08023a7005a24800e080e93300083880100553f8001e1898dc0020080dfab0002448078118b04007686733001d608055ed0003ec8024654a94002408edeff000014804608001331ab1e880a40800f4d3cce008162080ce47000254825e3fd28000e42e96e801c2685f3c00120818afd001130800a,
  0x80457f005094800e08185270000b080060813bc100028c806408031c3006d2c80900c4074013e485ee0004a7fd1dc031e086289700013080161d38d40008080025100c4ac8064081ce9d0000fc800c08088030003b4804e08002e30ddf5880144bf0b00010080055162bad0801408011e7000e18804008302290000a88020081c17b0001d8802246f68c00cc7f587c010a0891c5100008881140800c2f004130823e54f51c019208096cb003570807a08860c011eb706c00002080186700a6cc804608000ad01f950801e0808405003714811608013432e2de880420800335130564801208003a9012c2080e40800a490694d8805201ac94001a0808041000700807208019cf067184802e08007c3002ac0801808033c1011d9081ca0807baf00805c8052b1508800120801af3000b7c80620801aa7004670803c393db80060bd16a8000a08038b703ea84800614bba8001808001cd0a6cf880fe2ceb140268,
  0x1dc0b8004a08bfae300001c80584ed56c002a0803cdd03c990802c0800e1d0029f8802802d978001850ff88007e02451c005002b0640034080006d08000b305e435002a08058d50025e0801a0808c4700025480a6080025f030720802408002b30798d880204215e8001c14dde0002a08027af0ee5cc80c0114ce400422e09c8000e0ba2fe5000004819e03353000de080016f08001d309c25d0046080052f003f48812c0800049080015d036c910026b7b0cc0090084b8e700004c8088229efc006e0803db500495880041b0270003c08001a5036f78807e0c9ffc00320a0e08013008006a1cbf5f882be0803a6d0024e481b608080ad00b37080020a310c00642393f4000608012af00205880021c1e4c00580801a691afacc803e080c3110047c88012081230d00166c80220800083c011a0802469313800140899853000050801802a10001e6080259f000c448334080804700030c8030,
  0x7ce9000c808001d348bf60801215261401f0042174003621bd900098080161300418080360c5a13f00000480420805df10002f080600802527002e90803408008290a3c6883b60322cc00ca0801d4104843880b00810651002288805a08098c900454c800a291e40003c027678001802644800140800337080040f00b17100ba08018b91817e4805a9f91d8000a0803fd30012fc810408019a30017fc8004083226900009c803215afc0000a20a2640060080048129007c8068141d6c004c080005911b584806205c3c0001e041dec00100800a7b015ccc802608041bd006308801c08000e30292208020083d2370000e080460803f0b00c72c80483abc6c001e080cb17009918807208008e100267c811049645c01c2ddb94001b609b02c0010088003f00002480121c9a100042d0fddc00920800dbd0021f880760801183057b1c83b609931050000108016092604007e,
  0x8a4b57000074801c06e1fc000c080017b07a2a480d80809793000c6c854e15e10800360802add0080ec80b2cf31680002189f8c009602d35800c66b975c00520804df9011da88044080a1a5000320802208006fd018fe480240948cc0002084c6b1000130804c0800043036e28800e0c3acc004e377bc000281fac7001ee080491902dd2480120ae2b00028080041b1d3220804209a35c002c0813c01001da4801225742000b40a5a78001ea69ab4009a083209300004880080808cab000ad8801208005d501fcfc8292023c1004b20800329ad1d1c800a0dccf80026081ecdd00149c80040815da90003e480480286d4001e080004908000717e94f9001a0804bdd003494800c4d104400c00322c40076084f9ff0000608006080181300e7e4802a08000538c06408036080227f045d748036653958000c084030006255b134000c144a4c0022,
  0x81a5c029a0802dc700b298802a0e1dbc001a073a8000640815aed000198805c0e7e00000c0800b2d001be880700802047002598804482e98000a208103db00089c804caffc440200080b9d100456480882f8c7400de08017770180d88044084ad2f000430801e03f5a400700807243004d94802c08009074ca1d4801e08ffaf100002080460ff2f4003c080cedd00351c80920802fe7001478801c2d59400020080006708000fb02d501008a0801bd9050f5480e2080028d033d088032b2641402620800bf5103500829a08005e701c14c80b608054c5000da08060053920009c07ca98005a080019101510c8030080904f001e5c819003c32400480801e49000da480080800d873dac9c8010601e9c0002023c300034443e08015008003a112c1c880201acf98000a0328d40066080385f003498800202214400f408000df1e561c800e2bed40000c6abbc8005a,
  0x964f0005208001f337dbec8120080089f592524808673b3a0000c036578002e05382c00500a218400cc02c0fc010208005cb08006ad0029b10138024ac00312080f4750051a480360879c490000d080ea08009ad01aa5c81742e97440004249d2c00921ba46800042339400018037950004a062a7c004610adf00008080006b46df2080a00812c2f000960807809ebb00066080121d01155c8024becb9c004804e084001e0802e5b000c30804808002bd1e0fc0807e08064c7006ce480686aaeac000a080015d01b1e0803e02441c00be14b4e8019406124002f408b161f00005880940800a67002e5081d60802ea5004f0c80a2051440004608000e31c02848018080260b0056ac8002080076d3a250080040267a8000e344fb4002801df64001e0672900020080063d00677080b208008e9160f74800ca997dc02ac,
  0x297cbc000a0b9d60006285297c0154080504503d47c810e080094900574880960846f6100020480481148f4000810b2cc0006080007102db00809c0801f010038a880460d7844002c08004cd1150f4800c08001a31d9c3c800c080d9ff0003a48064080011b065bd480140803cdd001d4480120806e9f01c160801852f79000240801fa5001b5880580de5b8005c0801505002440800408003a90e5728802c0afc600046080059503f114803e055208005a08030b90998a48004080005308001670507fd008c04e5a402f208001011c4d6084f2080010f068ea48068ac991c005408190610006ec801c08013eb16c434802a5d760800982d5948006c0721100016080cf3b000144801e1c5f78002605b90c003409b915b00000c801208020770068d0804e080016f031b3c80680803b5301285c8010208bcc0084080266f0d107c80483b0f9400440801a0500097c802a08026650009508090,
  0x803941000864807e24dcb0029a2c516401ec0280d401a411a3fc002008005a705f3148088210ffc00a401de64017a223bb00016081106b0017c48006080443b003d688078081b4e7000708805008020e7000c08800a9093cc003ebe1bd80060021e4800721f6024001c1b7e840018096a7401160821bad0004a080b208570d100003c80140b093c002a157f00022822ab700060078af000ac0800a993f9e8880b00800c5b001f4881ea086b069000054801e0802d4d020388803608001a5069c24807a204238002202e23c00720800067129a2081029d0044019a16a19800308ce5b8003c080017f033af080900802c9f001ff080300836cd9000050801c08031190973f8800e08039b30005848094100000d08000c780efbd403662f0b801980963d8017c087cbbb00010081a2080098f01edd480140803c43000c44801203a4f0007e,
  0xac7b8c0116d41208065812ab78007e08008bf007c5c800c3a6fec0084092dedd00000c813eaaeec0007208207670008f48062178958009608000c7398c74800619b560001e080b11f00a9f4800c8bea84000a0801813005f28801808000df02a858801205ecec000202a020002e0800fd900387c800e08fabfb00005880420801565001fcc800a6c10b000080a2b8000160807dfb000834806208002a1033b50800a08006650027e480cc080040f85d19c807804f08c0062080161901829080de0800871002b7c83340998dbb00000c82ba038d38009608e9be50000148036095f0000be08048e5000d4480180b52540068080154300133c80a8195154001c0803a5b00a13480203835c4004e030b20003494bee8004a594d24000a0802a6b018db0801e056e74003c04ca1c006021b664000e083f85d0000808010080004308001c1072421008a,
  0x3af5fc00a40c3170d000004805423875400062f5178000608009d917094480900397f4000401d5a400600815d2b002fac804408000fb4c2de480c002a0ac0004080059f032ebc8006080008b0db6d8803005acd80020074de800fa08004cf34101c83b608005adb1570882ac08000f10510108042080815f0001fc804006ff3c001e74faf0004208009c7024ffc809c5551a40020080ae13004e2c806a0b74e000d40800517623a68809051d168000a0800dd5002ba4803608007372703188002080919d01070c805e614a78003031d2c8001e17c3dc00505250f400880802d0708499c803210001b1025e38802408e7115000020801c08001f301b2288030080028d3225a880360801a7b00114c800e0800a310569808052081fd2d00120c80200899f950000748034363e94004208001af2bfe30807a0822d77000574800a707e08004202cae400860f560800b2,
  0x8114df0009088066080042d00d5d481480466ec002408003f164b27c80140802d4d0060648040d6035c0068080137b0118ac807609006001c20800fb5204e64825208028ed000cd882de080637f00826c80365a51d00030055550001e080067f00a3ac80180800685012ff4807606be3800441cf0700046080326f0044348002045700004c0805ca7023da880068d186c001a08042530010b880782a3028001843f3580006049e94003a02fb380048081219f002148800ed6b82c023a05087801eaa80a4402ae1418d8026e6963e40008d4f4f4001208038d7022b98809a0800cb3125b448002450cd0006408b25bf00001880600804fcf00ead8801e0803ec900b874807808016d905f424808c0804091018934808e0800527b44068800c0430500054080050b5bca588092095be4004e0800377049448802a080073703a70c800a080023b0073208006,
  0x8026f5095c2880aa6328f4000a0801e010e4b708080ca8af0007212d8340010080483d00047480b408002c51872fc80aa0e461003d80802a89059ae080180325d0000408007ed0805388006064cec002c08017f5034b2c8082889d4000300800709279de08032080bf7100058c8030080160901580c8024080048105e364801004c20c046e080f4630002b88018080169701663880185003280002080dc2700086c80300803d0d007124800613fa7800ac3484b0004e596bec003e080793f016328803a2d3c24001a06ae10004e22185400a8034634003a03e790011a920c3400f2913828035e04e4d4004a18aa78006408d660900006080b4080003d0872b8807a0dfafc0070071ba4005c01dd64000a061ba8004a080121f006a648024b34d84003a08111e50029888026080311903f37c80040e26a40086,
  0x8058f900686c852e08002bd3edaa8821c080279b00f8f0801010f3b000320804f2d01e244800408038d5074574801a7a9d1000220fb79c009c1cbccc00140800f4300d1ec803a0801cb7075ac88018489918010a0243dc006608008155d2fc8801e59b294001c08026ad0f51fc80720800d210044d0800c08024d700091880120218dc002005748400f410fc2c00740807f4b00761c802803009c0038b0217400221000095bb48e08042080008b01a9648050080b28b008e6c81a20cc8b8008408000dfb4d2f0820a22a6c400a84a02a40002080259d027758802408009e3016b40800608006f7004b1c807e080061f06e2a8803a080006b08000c711f40d002003468400960802b8d0533188046080003507c95c80de04d5500048080011b02e9808044b26dc8002a0820d11000db4807e3650380120080035bd7a8a8825008011e7016a58802a0801139051684800204d290001c,
  0x803b7b000f18808a076ee4003c03825c004e6d42e0008408726710000788008c7493800422d5e7c0036082989d000088801008007cd00eb088050051d78001c4b83a000420800971006ef4802c7a271401424cecc00236080e071005e4c805a0213e000820d7fdc002a080201d00127880660801bc5000d14805a06e71800aa80ecac01aa33766000220dc86c0012080298002a080281f00dc7483ce0800e7d001238801e0a2d4c0022593da8004222e5dc0002817f40000a102354001e08b0b0002c0f1cb800366d56ec00c004b08c004608015f7015720803008000df080059502b44100a40800ceb515db881e0080007f0dfe688024027c5001140800f070144c880060820c090001048022793068001808003974d9028800c0808215003570807801dc40003c06d128004e0c384c0014,
  0x6eba1c002a08018c7042180801808000b3080016701a7f1001e28a27400560803b9b03eff881667e846c001e08067e50002a086d2080059507b14480682707640010072cb4001e080006708001b724d6b1007402dfc8000a0856e5d00003c804484f734001808006a1006db4801008041b701c4c4800c08006f708007bb002905008a5566b0005420fcb800080800c730bc638808208002cf01a43c801408007cd4315fc801c38f22c00cc080181310d274801208035dd068cb8800208007f701193c803a08000e90218408002080153700451c800624f4d0000c091272d000028800408002ab58eab080380afd20005e21531c00bc0ca3ced000004841a080031313a1088094100000d080006b9d3231047c08011d700234880823fb6c4000e0801b59014af8801008af817000048802c08001e7099280801c080075798a6488008080063d1dfcf880160803109004ac48054080246b00062480080803379053c2c802a0818000018bb40f00004,
  0x8013450a8bb8838001d258025c2eedb00326080096b01afe48010080019101bfe480140801a3f01430c80400fce1c0026a812b0006c0809fa3000488800408000ef04a7f0802c0c3148002e0801ecb002bbc801a02843800286349080002080bdeb00086c80120801ec7002170802a080f8a1002614800a0800da348a188802a08007d3125e5c801808017f300105c800e08049e1010348800a13acac005a7cf3e00008080038f016990804e02458c0022087aad7000030802403cfd800602d59e8004e08010a3000da4815e0786d0002a01b4dc01d408e8cf900004c84f204f5d00016080028733b6ac802a0846669000390805c0348e80018080757700027880660863403000104808208002f523101880302b3cc8008c1cd9c0000c9fb57800280800821001f68803e2cf3b4000c0f5624003a080068328fe308038080125f1291a0800aadf4cc003c,
  0xbe6720002808018df000e108026080067f0acf0480700804bb3005334817408006d30a0644809e080015d281e008018035f300018b96020001e0883f7d0000348060080eb9d000484802e080009701baf8800e080006702f5dc800a22f0f8000e086c14b00005c8016080dcc70011d0803208feb630000148028080166d07ce0c80140b005400340802f6f000e04802a08000b308002e70141a901860800a1300375c805a08002932ced88803c080028100660083aa0801fe108495c809408007db3bed7c82164dd8b801ee0802353005e94811e35cc40005608044bd0087148034080052700e34c80120801b051b7128802a28749c008a08002f9004ce080080823837001150800406ce880002080359b00bcbc80220dd6400054081c32b00136880020cba5c7000004801209c8900066092174007e08005fb01f8388036cc648400ba6399080066d24e44002a080236b000c9880040825b5b0004208092865e4c009a,
  0x801c9900704c80480800a8559a1048072596f6000102db2800018080006108002090d6591014008027a702d5b0802e20861400ba0821bcf000f0080660800ed5006aec82c668163801ba0803bad01d24483b6369b78005a51c6a40006061fa800400803bcb006738803608225910002ac800e1000509006a00802a0800b5d00dc54802eb503b0000c080051b02aa3880441090f0001603d3d4004e0800a9300403880360aa518b00000c802c080044903574c802408020ff0b28bc8024682c3400e408016d9003f14803408fe19d00003c81040805707005fb481a22916a8012e080b579000c44802202cb38063c08000250ce400801e0801bd100d6ec8002080663b00034080660807f6300137c806a01ffe0000c045b58001a080035f04abc48010086a9ed0000248062c0d15000060c4cd9500000480100662dc0032080059502132080109540c0000c203ef80038086b591000038800c,
  0x804e0b003e94800e07ca18002808179db0001f8800e08003e5042f8c80360ad5d0000c6097880030080064d029968802e081fb6d00009c804a080f0470001a88048bfd0f802b6023b8c0194082299700007482da6585f0013e08024cb0219e480082edeb4002a08000c7c23e90803c0800dff002cd88064080e183001d1080e40738d800c227aa2c000a3b5050002a9a57d4007e080005308000c51a4d2140260816ae3000c2c8024afadc4004e1acc30004e0800061080006725051d001816db4c000a205290004a023494008201d32801dc039c80036a59027400780800b039614ac80669a8f3000e023887000b80800f170018c080140ab95250000088006c39ff4004c53ecec0008080009d080010107e14d001e0802ddf005b5880ac2fdff000860c514cf000004802e080565f00106880c8292598002802e9c800440807d630003808036,
  0x80582d00161c803c0808563001144800a080055d01ba8080322393bc00040800883003bdc8032a032b000b80801253000e408006a96cd4000880908c00667fc0b80004080035901593084f8096d2000020800a1348d93481b68c69f002080800d690398a0814c52bcb8004e3f1204000acc9318005c08181b1000ee0800a06a4c4003c088a9d7000054801a27d1e0004008053150011a08020080864d00256080720800ab5050ccc802208016ed00ca688002abe09c0060080539f01c2dc80220802d7100aa7080240804799004d5880080800e3503e4f881360371ac01bc0af8540114771804018c162da401e608036af04bca8837a0800c0711a044802a078b2000068347ac002e51415800320800a7b0543ec804c08dfe9500003c800e08025ab03fce08012080011b1f625c800a0431280026080664d00260c802a084cb2f0002c8800a06b1b400a8,
  0x80194500170c803688a758002e08043f900ae9c806e0800133045b50803005f8f000a2052db40016080317f011f40800210ceec001c10dd24001a093cd7500001080b802cca0003ea41b9c0024082204b0003d4802a659458003c2a655000d00800e57001b3080de080ae4f003234806e03981803ac1ca6400056080b6e3002414807e17b958010c080006508000f11b7e0100c6080009d08000a30a28dd003e0b6423d00000880060802e7900343c800a9ae34800363561e4004e054ab0002a080364d026db4809808001c901bdcc809a08013eb041448823009afa80006080329f004bac803c0e6954000a0b1360000e0801529038a34806608001a301010880d60403ec0056080010f028d20805a86d224045a080011b016db8803604c9740096080002b0da5e0805407c3c8005a080074f002dcc8074082eca9000af4800606c770003c3dde180006,
  0x80158f000edc804417246c000c45e9cc01d2080340f0005a0824c08203d1000978801a14f074001c08178d500296480080802a8905f03c80ea0802c2f09aef8800401f2300050bbb19000460ae0fc007a080009703e710801208c428500002c80240802b270013cc803c100002f49985c81200821893000254812a0802e33030048808a08065fb000ccc802a0800eef55ccb081160801a23003814802a0900ab7000050801e046604001203aa300010155eb000180800043080013705dcc1002a0cbebc005c086e5c900010c801208002ef01dab0803c09558800182e39b8005e08000e316437c80487e2d5400660306900114080161b01aef8808603b71407f6ab44100018080128f0d998080240809c9d007f08800c080298704abe0801a1e11ec0096080448f03374080461175dc00840814f450000b4801e080058f00dc50802c08015c508f06880360809f7300050c8042082af7900065880ba,
  0x805803007c94800a035dd800548987100032080178d026a048096083ec4500038080420800a850c003483c602de3000220805f350018b4801e0809581000210801a06527c001c0800683092fdc804e0800eb900ddb880200800823176c9880100802f4d0030d880420804d4100084c80380803871000b54801606a188001a080680900099484422b1c10002008008c30090b0801c1149d8004208011ab00168c804e0801c330025c880300254b80026029c440004080f0170014348008ac64e4001603d4e80044d409e000280834b2300069080b405c6e8003c080015108e7108044081a357001a0880820807a4b00c054801a125d7001620801feb015884835ea26570010e081294300387c801e06cd680008094378000c5a0190003a08d62a7000054800608015d7039e7080080800dcd075860800c69fe0800120837d4500046480fa66b2b0006008001af04ee108006,
  0x210f34002202d6f000180802e9d004860803808001eb0287b080a808e965900002080c4aa389800f2083fca1000244803a080022d01de808002080003b080006db7fb9d00840241c4000608016f70bba48801008015f702ff2880560213f4004009db37900000c80e0084eded00028c80101124c4017a08026d500094881b6a3d8740026080ba790002b0801e0805551003af4801e4a11d80010080068516f3f8803801cd6800b8073d2801768ba57c0010085c915000174801808bd7c00ce36bd40004062acc001d0080035b79dd2080822c46cc0056251450003c080074b1da958800c08210c70015e0802a0d8254004c0802f4100071480b03ac354006408006d300390c84103c943c0154081cb2300020480180817203000bdc80424e2850001e080245f0ca1f48008080be9f00408480240804ffd003c7480420801b550037e8800a36569400240f4b3c0008,
  0x80b07d00021c807a08083e9000418806401a2b00066080786d00080480c6080425b0162a880245d315000361e2a24010208001c18082c080300800107cb03a081c808005bf02ea10804e08275f3000204800c58ed44008c080051100a43c80a0080180700c234800808003f10ce8dc803008fa09f00001480042abeec0342030c48000607070400083fa42c00280807b1d00035480ba080010d0d558881ee080c03700052c80120f9e48002aca205c013cd50a44003e08007c912aa2080160802e2d0051fc805601daf8003c0a066db0000108066084ecc00a808016a909dc0c80f4080023b244d1c805c08042dd0009f480820802573005f10803203d28c003608001cf338e40802e08005b3022adc803c2d698400e02454bc016001acac019208018b90116b882400800f29163c3880f61bab9c0056030890006408002ef056928807a082e1a100063480107ffd940020,
  0x80035bac9a288002082a8f90001c4804e0946fdd000038800a08592c00d4080105100653c804c0801ba703e10c8098080c313002c3c80280813df9001c8c803e080804b0017088036086e6410000748040100003541d41486f6372cf000360803745017904800e3ff5380096080d0210054ac8024066644007e0800f530042c8801808199d5000508800608003a96dbb148054b5a08c004c080cd63000eac8038081467b001cac80040b577c000e08019ab001168806007bc58003a08009a31678148060080ca4b00039c803c028c5c00067509f00086088c4ef00005c802414eab4004c080095f00d944809608040a300fca880b408092e7001770810208011c50059ac866e0800eb9269db0801e080179503be0480060801d8901fc48802a08041ab000ac4805202ecb000080800e21001f60801e080064102e264800608000df080011b08006900360967f400421aed0800100822a8700082880120800493020c64802610000359fa2688046,
  0x80374901129c8022080541300d4b8806ed7a00400580824b8d0001148012604938003e08004630bd5fc8066080010108001c90140e100a80822cdf00029080280801ef700090081ca61493c00340874bc003c0801a0518cce480f00827683000414807e080012521f0f080a40836a090000e881b004ce680202081a4f100009c8068080a9fd00b90c80481cbb2400100865aeb00003c800c080015b08001af01149d000208276df0001e880420821b7b0002448012c44bc0005208001eb0156e480a810ce0c000e346550002e08001b7048f9c802a0804705003c00803ebd1f34006c0801fd30024f482b20802ba300fb18832e0803c7100156c803604ae8000a4d3a9980028044a18000621dfec003ea4a560000a100014b1fe294805a080060d00b298800c080088303f780801a0811ba9003704808204c1b8003613a2bc0138080c8110006b4804408000b3125aec80103600cc002008398e300035c8016,
  0x80008309946482400802f0b022abc8078080ec290005cc802203c49800388e4e48002e25bd74007e0800295010fe080781f6e900018024c000042b1f42c0066080035f0112508084080050901ccf8801808000df0119e88002690e7400ea080917b003aa0810802a13004d4317e4801686f86a8001e01eac40058c72f6c0042080102b0e2488800208074ab00bb1c8016080139300fdc8802470ccb0004222c5b4000e080016708001af0261710010080d8cd0023d080746718a8003408007739044a0802453f7a8005c080001713b6e0c08e09852c0026075f58000a080018d080038b013c2d003203bec000400381c003ba080ed1f000264823c69bdc401a80c7404003201cf600010080004708001991ffe01002a0800f4d10e8f4801a0435280054080107b010790804c080843b002268800c02a12000025f777c00e20800049080328803e,
  0x34044002c08053ef005194801e0800c11002cf88018120c980048080049300d6d881866f181401a807f53c0132080ceb7001248808a0804a5704434c8326080c1730012688022338db400480800251011ae480269bf3d8007c0f54f000020398d4006012050c002a0803275000f088010080232700352880c80804ac5011158802425bfa000be0803341046e0c801208004d502d0c0801e1aa18c003801a71c007209d250000c15d6b800220208ec00a408137290009bc804c0ac3bc0074080195b18c08c80760805e69012d20803c20f26800da0800a9700178480340825c8100018c8030087efc100003c802008073c10002b4803c080575f00b2e48070084690900045c817a08001751079a080e63f90dc005208005775527508044080295d0009088052024bdc001e5bec18005a085a1af0002c4817c12f694023a08008adc54d58809a511f8c002c,
  0x317e0006634bb0c004c08223c03c6cfed900030080062f2f06d0801a023d04002209c997f00001880146456b000060cb474004614aa9801049848900064080004708003b91723f901c40800a812e234080c02d7ac000c002804001aa0a53d4003408001b127078c8006080bee7000e288036080021d032544806008001c9008244800e361c90000c0800c2f14f408804e0800ed50084dc8012284128001e575314010e0801445005f008064081f37300052882b48b6ed000845f2538001c0800815004d1080780746a00030107340025a080947b00211480341ded4c0006080001d080048125d209003208000b5080015101ec9500543a9f840028084afe300015c804e09276000060800f31009c9c80020221f0000401fed800c603662401560801885002e5080e402f898001a060b3c0054080aa59001624804e1c3310000a,
  0x7981a001ae080219510872c803c080259f07ddfc802a0864def0000488056080836901535c803c0803cdf02d52480466ca3f8005a0806c6700219c807a08233a10000a08036024d5400a803493c003c03545c00340304ec00320241a00022049a0400185a078c00f259e808007e08080410009c4805e081196f0038d080747ce458001208000e30109e4800a080ddcb0001b0807a052c4c01240800e21005cac8182067c70011e080005308002cf0b3dcd00ea080550d00fea08452044fb400060320f000760855a3f0000e4800608a7e3f000048802608072e30192d480120800bc307e9c880c60807bef00074c80420801b41013a08802e08009ad004efc803c7e84fc001808078770022bc803c77b164000e08038e3016660802201dae400f202e62801c608079f70003548036080007f080014b0b4601006607ffd4006815dcfc00220765600044084508003c,
  0x80474b0022ec81c20810523003e588018378dc8001235e9440044080570500247c80b408093b300562c807801fd740018080132704d4448006030a48002a08070f9012104803c08003a100fc14804e08039bb001450803408038a700c438806e084a11100013c800c03808400f41893b4003608000ad15bfa08224089229f00002881300803373033708833c08004ff238500803001de20008a0b574c000e074e30003025eef0005808001f71f782080920fb51c00040807b35003054808608007eb25b71880480b16080096398c9c00180801163025a2480640801f91007524808c080195102585c804805e6dc00463690c00080080098502414080403aa7c00038652a50004008cf10007440a18800880802a4f034398845c08004c10140a0811a0800e570020ac8096080142f0732c08062080002f08001cd42791d005a08026dd0008988004250a40009e14d61c0012,
  0x813f07000b98802e08115090004bc8078080684500c1a4800e080110b0034a080be290dfc05542de7440006080060d002bf0804608001b10412a4c0240d566c002417ce740026080c2770009e8800c0beff000040bce680018062e38005408dd50000646e9cc0042080099b0be080806e08000fb1f7f74800a1869f0002408001d300f078808c0875e2d0000508034b42b38007413d4a000ccb4cb0801b0296978018c07d5f0002a505cac002e08077c50037e080ae080280300126c8008092e1c1000014800a0800293016260800e08000a306c3148010080195b000c6c801e037848004808230bf0005b8801208127130003fc805a08000ef0792c0817408006ad00be68803c080e4310002a082780800b470047f08024080006708000bfc3494900a008025270183a8807a080022d1c73cc803003631c026e08019ed009a9880420800cb50fd614800c08000670933b4803e0800463003ce0803a,
  0x23df0c006e08006f790d738805e0ec55c005a08009250b5218808a084709b0000548044080351700f94c808a080038b00b2d8802a1036dc001e1d80a80022080050900384c80140805d31000a34801c0b9394004e1d81e800e008093c7000b08818408006a3012600802004a5c0012008000ef080011508258104f20800a970e7ea4801808000430ab5ec801c080095501f4648020080043f003cf4801c08027e30007bc8030080064d00a044810e066b40000e425d1c002e0800871006228802403be800030080443f00042080140b59ad7000008800a080b7f5008eec80b6081295b000e988024929f50001ecd508c0028080060d00e0c4801e550758001e0810a7b005334802c08005b34cc9ac804008004690034d4802a2800005080001d336f0140180801499012d50801e08039fb000a44804e0800d2d01177880120801cb70233ac802051203c00284e40ec002a081cb0700021081d60800481021ff4814ac48b900054,
  0x4a0b6800320802c0900a4bc80540800fd3001db48016080102b0be9b080ae5cd39c0312080050901491080e003673001e40803e6300040880ba03414c00122cabd00056084f84100005c803408008510300fc80981433140034080834100d65c80443a970c004c48827400660b4ac800800244a8000c9f28600054080085d138638809c0800bf50048808012080ab1900023c808461be6c012008765dd0000ec85e80827440004080006b2ea45480261c55b000240d2038001e0813cbb0000bc802e065070001a080075701061c803408055630062c4801e0804bf702c328803202b4d4005a2331a00070080046900dbc08018166770002a69f30c000cd0626c008c1835b400dc085078300027c805008076550004ac829e0803259027e88802664ea240136080025904fec082d22b7b3c00ba2d821800820808acb000d748048,
  0x800209010d88804a080fc650002ec802e096d9800320806697000334801c02cf3400920818a4f000bd8812c606e300312879efc057629a740001601e1a4006c0800827004af480740234d4002e03e2380012081937b0025d4807e080043f01ebe88008026f68002808004eb46e52880260800fb502948c800a0801e2f0033188008033cf800062dac7c002e0800c610b982080180800f4304f590806c0803d0d001b48801e505d1c009e926da0001e4e53cc00300805bfd0010e4804c0217a4007829183400901a49fc00f208a3e7d0000c8819c39bc4002129ea1e400a00800d3d60c98481be0800065065aa0801008024f50006c08140b6e1c0009008004cd71f420802808000e3b70330801a08064ab0056bc802e0f83400008d93fd00052dca424003e0a6c02f000010801c081152d0025f8802c07b880018408004bd00b7188048,
  0x800dc916f56c803e1b39b8001208002f500611c8016239f5800200813f610006c88012080046300c73c801eb0dcf800d04a3e680002042fdc016626d97802dc080080f0526b082280804bd9000360847c0800bcf00170880240800c5b00ee60800c2ef1a8000c6609d0000a0453540012080051b00b47880200660b8001e08010af002b9c800608089fb006790800c08000e308000e9015389000408042f100ddd0801808529c100006080180800d7900b37080a8080490d00b22080320800083024be4801c2d912c00020800e2f28a78080c603d2dc01e4401cac0492af0ba8029a0800aab01ebdc804811268c0020180001715e3bc803402310c000e083887f000080800a0801e950388d480540802da900066c800c20b89c000e080002f062ef0801821f0a000240800805009958805a01e0d400188cdcac008a08016af0015e0801808000ef08001cf0107f10030080070909ceb0801c,
  0x8097cd0016048010080f01d001674800c08000b310ba44800e081095d002f38805e08007eb89fafc802a0800f7f0065b8806e080013d221b0480163f8550002a09264c004e080247d00c240803e508aec004608003d704bb5880240800a2117c370805408016f72d1818801a081387d001c84823208008e1021e1082cc09011a100005882800669d8000c1257000078080299b007e9080a8082b8710000c08002160f6c00160818341001650803823a8e000c00802c590012208084080048b16d10880609d4e580010271c38005408005fb003ff0801808854e1000120805c081593b00198880764acd3c009e41050000e808696710000308020376f3000ae080044900c074874408008515e80d4800a0800dcd02dfa880900800b7b03ed18802a081907b000b1c80243f2dfc00140816c87000104800a080049d00690080180801253371af08012080033500d98c8110080138b002df480220801d4b003498805c080337f01eaf08046,
  0x80d28900297c800c080012508001f702cab5001a4bfb000096080e34d00020c8036bb4c6800c60e1adc027a3470b8000ea090f40072301558001e3798ac00fcb41cc400361066880036081d37d00013c804607aeb0003c0809bb7004368800813f94802440e4fc0000e0a5764001208025930b390080300802f0b0006e080a206b14c001208007f7004948802a0488cc002a080018501b5f080122f9ee4005a08000955d4a68801c08003fd020580802ac2e6a40008080871d001ff48022080298f01cf0880320800ec303574480360dc6d80010080156702cb08804e08282e50000848084080002b0996e481801f5f9c000e0d5b08002e0262a4006e9f667000480800fa700992081300815035000300812608007db0098dc80480800059080010d04644d0488056aa402e208000ad022fd0816c080c6cb0014b8803201a3e4001e45cc58001e,
  0x3cb58800700806caf0009d8826c861820031e08032cb0011a4800a08029230d6ad080060801aa703936c8012080631700702080b05beb80005201f82400180b38a4001e080003508002570566110056121fc400040978cc0078823d1c00180800b7b008574802c0afe2c009c0e4fbc000658000029a47a6c01c0802bcd080a78809208001f702564c80160bbe1800e00515780046086642d0001148060086087100021c806c0c0234001a080c97d0002e08060080004908001fd09c0e1000a0873b6100003c80360801073001da080321277cc00a6080246b0011d080a45ce8c8012a0fe4240096044cb804260cf3fc01dc41bb4400521e7e00003c062c88003810be7800a20803a630712b4801c2eb294001a080d951000c8880ae0d56640028068964004808003b902bb24805c083158900022c803a080000708000c7b130010026080118d14548c8034,
  0x85bda70000d080d80808909000ca080180810f610005308004081c5d10002888026080023300b5f4801c08727d90001bc803e01fbf80036276224001003e454001e080059955c6208084080040900f7c88020066a880010027b28001e20c13c002c045c740012037940005a0f2284003c213bb400c0080b9ad0012c4841808006f781c2048012080166f1a25c080263183ec00dc84c2c40066101df000120801acf00fef484f2080d631001c08801408004d5143740801c01a7d800140806e33001060800c080123102fd38803604cbf4005408e85c0010080daf50018fc80381a64ec001008003cb34191c800204958000a00801a2d02b440801e0800ffb251064806220c740001c2ce398007a55533400040800e87009a8c804408002d727c7c48178080439300129c8236081a5cd0009c880721000029171f8c8018080195b06caf480300801529002b84804e,
  0x764bdc00283ed51c005608004cd2306c8800a09f807f00000c80187e873c006608068ff000618803c08026d5001a4080aa08008f507b124803602e280000608df6070000148028084a44004e0803ea10005588072080259700063c8030080654b00594c80183a39a40026080079f00b008804608008cb017454803201f1480024053a500022170d9c00260800853025d008012084814f000124800c0805e9f009de480160803ab70035b880080807f430004888090080124101eae880240285a0004e01dd7c00360801b6b001418801c023fa000141edb3800345ddad000300802fab000e108030080052708009770034b1003e08003970f1e64800a0800a7f0d9800815c53d31800421de0a4018008007b500570c814408003f500636c820a080413f03b1d884741000017320ac0800808002cf005f90801c404868002602068c0054080624b000674801e08013370088e8808a08002a51433cc8012,
  0x1ae9c4000a926760002a0800f170086f48066156d80001a35698400040a33ec00383b068c0022080586f00c870801e2b2d2c006008730c001e49bdf8000c08000d307fd40800202711c00240812ee70003348094abfad400063dcec0000e0800425104eb480d2081636d00130080c40828d1d000b8881b2214b4c04e60800833092a8880d00d4508003616a75400240801d630fa8fc80440f520c00460801b7f0905a08054026118000208f0cc00400800061cb00dc800624508800148c0480000a083f23f00015c808621986000a00860eed000060800c08005ab046b188050081e9cb00011880720802395000e14803c0800b03983b248090255464000a041b0800200800ec318b168801e08060f5002f4481720463980044080021d00781080461c2984064aa9fed0002e081a9ed0016d48126080004308005e70503590032,
  0x803637080290804c05056800ae95a7bc00f09599c4002c0bf704001631cb18000e05d7e4003c02f02c000c080010f2f2e5c814203490801f2028f14004e080370300088885d24ef784000408015290050ac801208008a5d02ac8800e080048101253c806c03723400420807beb00ec60805ad284640006b417600042625534005402657c008808010874c78a4801408003cb02fa44807008000df014cac800c08007619ec484801208001cf0c07e0801408016750263a8803a419c7c00120800655003f6080661b8514006202ecf0004003b2500074080063d2ba3488024081b3830001a0801c01be88003008001858420888068917f4800d20aa1ac00e40800287007d7483ae0745700496080095f013e24802a0a4b500036080128f0365348042c0af8000020c2e6c00be0802905000600801208df6c300003c8014,
  0x18c27c004451a1e40046080254b001680803c414df80066d7f52c001e4a1900003008083570023a0800202b27c00420a85af900000880d80787180694080005307b2408006a1ca240012080356f0026d08002080b49d005a9480360800b65006260805e05bd94002a6ccbd0006e08022bd001ba4801c08212ab00009c804e0808a41001860802c0809de7002248800408060ad02a180803e08012373afafc804e080a5c500a8c880720803925000fd4802402ae5c000a081d4ad0000d880b408024cb000fc0801a080546b0005d48030084bcd900004c804608000df1c91a0805002060003b40b47a800a80803ee701890881800801c8b0009b8801c034cb0002a03af14001a0823e670003b880b408005cb0adba080280804c730008d082ae0499f4006a586920000e08088f300b954800a0801b59004d70803808031c300f500800a22284c0068080026500735480102c2dc40026,
  0x80babf003e3c800c0800565098f8c804e3a5910004c081975f0010f88098a6c2c8005808222bf0000a8802a483b7c00fc243bc40044119fcc005809b57400420f0510001a080016f08001a506df9d000a1037b8002a08126ef0001ec80d21553d0003c0802f7d013c988048217ae8002c02c1b0003408000c50800277128fb900120803383019a7c8036080359b03c978801a0800805d1242c80a0720474002a0800b1500267080080807cdb00cc20801e20c14400164b7878003605852401dc0802159071354831e041fd801c2bbcb34004c08001df04db8c80121b7c0800420a0b24002a0800035080004315c0c1004a058b64001c121b840048085217d0001ec8072081a80002a0a33a4003e080f48b000250808e6690e400140800d3f00179c820e27e9d0002c0801051005698804e0803feb00362c80460805243008130801208000490800167125fad000c,
  0x80181d24997c82b80800d01015c9480040770940060080061105253c8066080035f83eb90804408cd4cb0000888006080f01f0001848004080003b0c25a48072080403101b3308048080283100fa80801409bdb8000aced1bc004e01e798007e0cba9c001a08020a1000b78801e0681740096080f13d000290800a080a6cd00356480081341dc0052c52db8000608059e9001644802c0806ca9006344817208009f700cc00801404907800720807381000554800a08162170016e082ae1704dc01d208008e10023a0809e0806cc7015164812601d828000a056a9c02460803a790118388042081832f000a14801407761400160c86a00014080011508002e3022c2900960815bdb0007b4800603398000840d04f800180829e79000068802ecf5544006608002dd547b60801e08002a10708248048080052996bb5c80380800905003a3480b2d77480015e080c829000e8c849818baf400a8,
  0x8001df080032b010915004e179e38003e71d0a4000a080002508002c5411b59000e084f0cd00004c8004080a8e5000d8c801e30000035599d8c048080021d00778880fc080009d238e60805c0840d5f000038800624e80c00fa080008b02eba883ec2c3150027a10b81c002c0436e40006080b6ed002a288064085d6a7000150800c081756d0002588002572cfc004211dfb0000a080161b012c248024080002b10c38c805020b6cc006434f11c025208022bd0b72b880020800edb025fe4805a080011b2788f080280806d930005a0800242b894005a0ad99dd000008800648246400be0c2b2000020800d13009b3c80a06f3a740002032df8000c0805491001300813647db0400ba0807225006360830e0fc964001e08122270004a880d008000a7037cf880b4080003d08005d503ffc100180b18d0006252340c001006f4ec00022ef10800460f111c003e0ad3600186,
  0x80071fbb9d88802608aa7e300001c801808008db02014480b2705be8000c08019a303fe40800208008150db944801208012370039c880882511a8014a08152e100059480d80823c59000cb4818c053ebc0014a53584008e08007615b4fe8801408183b30002c08466080259f00089481e008026150248348014054314003c03f95c003c02843c002a0272680028ab94380098080aac50014f8801006f348001a01abb40010080a55b007cec800c08005d5034164805608014d50588108006080464300877c803c083a68b00047c802808021fb015c5482cc0802735019424803402849400120800ae5416ec8801e08000bf0137f4800207fec8005a0800e5d0079648006080023b0f58d88034080007f03c2d0805404bdf803740803a030175a081d80800cc701ea5080620800c6d001e2c8048af2cc400300edaac00b408019fd002e2480423c06100006080527300baa4800a080b93b0020d0801e,
  0x453d90000a49fd1c000e083604d0002e0800a08001c90276e48014057344000a04677000069b952c000e73e8d8004c06f750006608032ed00b3c480020fae4000240aa4c80072024ebc001e075c98001c06a86000120904fef000024800e02a1a0001608221590008dc801208098b1001170806c027fd8001e080011b05247c806e080082303b5608058080156b020d30805c08000e50800277082709000c0800ae705e5e08016080017f0590dc801e08001fd0145988008080b281004c588030080153727837880d208031ff000514822035d11400ae08008bd00cf4880540802e5b0055208078c4c170009c1613280506086b455000044805a080a379001d988006098c7400160800137080028d062dc100da08013670a91148034715e54001e08005990056888044080276d0ada20803001f60000282f943000180dfc80003008011450a55a0804e03b34c0066,
  0xc4c02f00000480700801a210098dc80180800241080024b00cd5d00020800a13035a7080180801933009f4080220859c210000848024080009d08000a702336500360805125009918800208001f3007f6c803c21931400b8618eac003008d804d00006c802a042348005a08003b3008874802665dba80198080065500b6f880e808001c102599883aa080637d003afc8112b5aa30000608057a102763c8018447d8c0006080ddc500052880b408000e571d900801430e73800040802d3b08ff108024080101f01fc98802a0800b6f064194804401ea640078b048fc000a0800dc71a164880020804f2d0011fc801c08184c7000dd480360800f5b001800800853be50001008003fd93e670800e08068ff00059c803a0800101a5ce4080120879ebf00002480de1676a0002003dba00028085b43f00003080f60800443025dac8038080568d000464809c202b6400284f3c74003e080f463005bf08048080092300592082580a90d00630,
  0x80b2f900508c803409279c001e01f110002408066c500b3e8800c45d170001208961c005629686002100aa5c000a0080078d633f0081820801c73000e0c80ba2b79f800f627e494002a0832cb9000568800ac7b75c00202fe91c03f008014b100f22c805813ab140030080195109db24800c0272f4005a08012df0164b8804a0807af5004ab48010221154003c080033b03b13c805c080ab0100151c801e0803f59008948800a301f2c005a08029bf0014d0805a080485b0367bc802493ccb4002a080775f007800800c080006b080013907e679002a08001d3080025904d49d01da0801003038ee0800e0808f69000d3c8012778c6000841fb0b800582e2138003608046010157bc801e08090fd000540801a08013d900655480ac0800463006b64800c0804c33007d048056589030005408095090001a88438080076d335698802423c990000cd71728018c08002770bb6a080ae,
  0x800e170277a480f8081fd7700013c8040080419301d274805c080acd9003adc810008012970655a48020083511300005c805204ae380018080015d5220488014914710000608004a30210048082b4b820008009b735b00002080100800371017d0080d206d44c00660845d00012080591702bddc83fc080016f0104f4800208000717b8450800a3503f400020800b5d003388808a02ed9c002208000d308002ab05f101001a9f527c00121f602800360801e2f04bd7c803c0800409201b5c802e0819a4d0001088018080a3b7005b0880420802ccb0172a4807a080568301964081800805f7b02084081d40805d4701b68881aa1dfb0c00346f97440008081997b0016cc802406ae4c001e0801615001178800a0800a7b5528c480808b62d40148080015103ee2c8212080018562570080940800acf002358804808004fd01a0b8802a0768e4007e037bd8003803d6d800d6081a1770018e480c00215340014,
  0x1f590008a0802b55000b4c82b2086cb5f0000a88132274b6c0014080503f0007b4802808002b300caec801a0801543114608801e08008c34dbad4803608004ff009ca0806008010b1008660807601c07400920800d81034430804c083b98d000618800c080120d1b58e080620802807022b14800a080082100340880620812d87002bcc81960820c530003a880e614fabc00c65aa58000f62c0d5c02040f8344001008064c7000654803c0807ead001eb4806c0b127c00f01f0f74002010f84c028c080486d00cbdc809808037490034c4800a6218a0000608005c94f194c80480812095000ad480140815dff0001ac80162749b0001408040b101950881fe26419c008a08298ff000cc8805802c178000c2803b0002a080398b01227c804447bffc00580800241008ebc802c03e324000a0c4668007e08011a1005514804808011392fb914808c08001a501c83480fc029f7400c4,
  0x801d1b0aba908072024934005e08020c302db10803e0836c23000104807c08005e7ca154483ce0817581000400806a9d007400680801ecb043b4c800c02c074002222b60000081bb210000a4ddb1c00422166d8001a0800ae509983c8028a922f400740bda4c00120800cbb0306b88036080061f006d34803a72535800da0803a5b00d72482dace6b8000384e94100004080095f00196880860552ec001e12de40000c44a3f800b208008dd00f7ec80aa0815e470003b08028080017b08b6208008094b10013006c87000aa0c024400423603f8001c4f64a0001eb70a8c0042083c1ff000120800608006a38208fc800e080215b0325e880420801159001d9c807c080490d0041c482cc32adac004608003c70081d880540803871024870801401a948006a08001391b876c802c081a56900047c8004099225900000c80360821c310005b8806c,
  0x869899000080835204f7dc01ce08006553ecc408396080148d0e4edc80380801a05001084801008005d1020bd4804e08010250490f8802008000a718a3a8802a08000291bff0480300801247019c1c800c08f6d400a6080006b080008b2be751000c01c188000c0801087001b60802004f4e0008a0807ba100190c80300801ca302e4b48036080010108001370da541000608003b3027e8480160801f9912d728821ed8ebc4007208063050012b8802e033e1c0006080089b01158080024b6afc00520800097080010f028699014a08010af06b484800e19cbb8004c080157f000b1080320800eed34906c80540b9444000c896a5c000c2c8e44004e080003b0800119a48469001215bc3c01243ea33c00f208040250004b881f614622c010818f4a4003208d527b000058813005860800fc09ba90009c0800e572180b88174139950005c0800269005d08806a08003f50a599c807a080076119ffd080120802c690010f4801e,
  0x811a3d0027cc801208002e70189c0800c0a29a8002a08047bf00327c80065bdda8001e194c7c001205d768003c080003b080059f058051000c08008cb02c088802a0801eef00225c801229aae0003227ad440012042758000414fd30001a08007610a215480041978ec0008080ae670002bc808e080028701096880260cc31c007608206ff000090805008008bd00df90802e0800b7b00dca480f0080fe1d00552c805a080032b0049e0806808023270006d0819c0e986801d427c93004b00267300048080001708000a32418010014080064704be388018080014b08002cf01e03900421162b40016080006708003fd08d5890014080038f013b1080300500500054080c7390091d880781ea1c8002408007130b58b0800a085d1ff00003c8020080051100e8b480160802a550331b08030080020b28a6108026080044505f17c8064845814000e0ca7800078b4e2700004080071f2b9ae880fc07d3700008,
  0x8002dd1361f881ae0803ec301f314802a08b94530000a8801e0800da3001a4c803c48048c003203e900007c0863b6f000048800e78f6dc03be612c90007808013f9156a80804e0809113002e8c8054085b26d00009c8044080004305e9ac800a0800071080052901ffe100b60802ba30375d4803a95c7c0004a1adc5c00360e38400028080753d0048f0805c080110b2834088040d1c4a80018081b2170000a880ec08106310007f080d6081517500027c807e0a65d8004a034a3c00c0996b3c008a08006cd67136080600804045035860801c0800ffd048ca8808414d960000602d1a40012080183721a0b08018041d0000241798f8005c08000ad0800463029e01002208025f901ad0c805008087850013cc80600800d790643ac803c04b85c0036080006d0593c881d404b070067e0800059080015104016d019808111d300356c804e080008b04530880160802a650ba6b48024080622100525c800c07c9d4000c,
  0x1cfec001a082663b0008308004080009502ad98801a08007570276ac82400804c7f0012ac814e08339cb0001088176080247d02fe648006032b60004c0641b8004a1475fc003c428ffc000a057d680008829d38000a19fe84008a0800989cb70f0803e081badb0000d480420800727004ff080ac0800025080007108cd49004a0800f67007d7480220800883001ec080600801cf900c900800ed77bec00a6080078b101628808c0414800088080014b1563f080da21dbf4016c08072c7000e04828a06e0b0029e08993d30000cc801e080cbff0002b8815008008e9002448800c2f5da000320800d3f034724800a0430f800c2458c44001008149c50001a4807a084a9000120801c130027ec8018675184001e3800002d5e488c03a08a92400b607c4e00028080034705f070801a1ddbfc000402be8400d20800d6910c2908006083d9b500003c80a408001f72f4034826a,
  0x80001d1e2e788034d22af0001208084cd00efdc804834185c00a4080102b012a94801e18c78800ca080102501fa7c8008037e5c001e08007130198c8802a0805e210003ac80549656b4001c34800c006e0805a7f000ff880d208b4c4700001c80060fe918002849aec8005c080729b0093d0804008c60730000308006047ff4000208001010ab100801e08045ef001424801e0806e9f00396880f601c67c00e8080bbed0006cc81cedb183001a00928a7f0000108048083cbf50000a083040802a8903ad888006099942100000c807832e9bc003208017e118bfa8801805cfd8001208012df01f6948018080018505c0cc803c0b2004003c0800565006e54801c080092b04b78c800c0800f6b00176480440f3454000c080016f0b65ac80220300f0002a06516c0062069f9800160800713089f1c812c084310500030c8026080080f02135880040520e00060080137b020820801e,
  0x814dc700018c8026031ad8005805c208001808003ad416fe8803869dc18002808000b308004c1037cc9000c081cac30003c0832c9c7178002808105830033d8800c08d480000e080090723ec34807e0291e8001e080061f00346484e008003730fd75c80160d5240000e080246b00d1d4802ad840f0000a08000d3080051501ad9d000c049824000608016f7004f0880d86204d800c20800e3b00625480040ea8040014070a740016043bd80042100002b05498480aadbc3b0004e080883d00455c8034944f94003008378410000cc800208003c70067e8800a0801393056e14801e391db8003c0800aa90ef100808a05000400a47d8654004e24dd08001c47a1b0000e050e7c001004d64c007a1d1e60004008512690000608050080e4d3001480806a22ef0c01e20e8da803a0caeb58033c080076100dcb0802a08058d300f21c8002,
  0x5b087c000408014710043ec8002080169700476880042410b000cc0800b15020b088014080a3090001708024084ae0d000038802819ad18002c08001b1080058f016181007004416000e40800095274248806e06f2a401a80800fd9042ce481ac0800c2f0f896c833c0804f6d001954803c08016ed0151fc807c08072f50002ac806c0802d3b003ffc8002082763b000650804e086a7400720b221001e41ca9b8010a0800f4713376c800405c87400a21a6058000224128c000c080438b008dec800a0802e79000dc881940805d3d000bf0803c08001bb0231588040080016700b4a880d81b0d08002a080013d04059c81e0080002b080028d0c1fd5028a082a23b000dc080580c38d00018080e9d70008a080140804d2f01aa98801096f7c8002001d038004608013ff29151c8014080116f00a1a4802a09635cb000010800a08134b7001b8480ba1d1c7800180265f800aa08901e500001c8132080007f0800161026361014e,
  0x807dd50025a880e408012bf0589108084081b42b0004d880362a5aa40018081c6db0001dc805e08049b50072f080bc08003f511e4788174080080f23edf0804602cfac0006af09f800200c23f800300800133080037302798900820805a95001a648174080772d00605484da3181680084488d9000247487b800f80800a75327ad8809c080046909cc80805a08b6423000094805a027058002407f5d0003a08001cf4fe89480482496540018d393bc0056080004f03b150804605a924002a05a6f000740817add0002988052047e14000e084efd1000038804241d3a400640800a39008e44803e03356000300800043056540802a08084e300421c811e08000ad08001370290d1016e24b4fc02841c6454002a080137b0031d881b005d658001003a578003202933c0010328af400360820cff0001c880c21c105c00dc08033c100054c813e05a4b00086,
  0x5f77c00ba0811555002990804870eec000240842f0b000298816c080017f05d36080060801ab100f1748048861744005c0805a01001d8480a20270e803ca080a33100339c806808053fb00101c80604ef54400069919e8002a081ff400160550680092082fc95000064804037c11c005608b67800162d0a7400080800bdd36a984807608033a1017be0804808219050000f0801408020890012e880340800071354cc08020080b5e7007a00802208073df0010ec818c0800971013374804a058b50002a081c14b00049c804635d450044a02a41400f60805e8b006b10804208006831fd1b4804808430eb0002648020080151f02537c802404f9ac00660ad5a8002a0801f7b003ecc80360800be1196078802a080185509fcf4801279ed3000a227ccd4000c0800161025e5c802a06566001660800b89027e94802a01b540000881e350004c08000e5015eb88020,
  0x677fd0000c0803a31000528803c045d80005c080028706521882440804bcb01224080c082df400026aff5f4001c08000a316f38c802008002230700b4809608005b300ac70801008003a102c3708006173ea4001a080063db71c90800a08001fd080030100d05d004490fa84006a080590302cd0081a008016e518ed4082d47dcb08006e21407c007e0af3c0003a080330704551c803e080378d0019f0805e04f23c001806df5c002c79360c000606440000420625940022080002f0fa878806808022f704ea28802a2f11e403663d8c580036080ae6100700c8028396a4400067a4780001e081e4c00080c496ff000004803a080010f0747c08012081213f0007148018080266505088c8060085e0c0014bf15ec01da7ac77000f602a66400162cbc08002a0802a8b0089f48048080016106666c807816f70400120806b750144c0803e,
  0x2545380410080bbdb000d88846202330c000a0805fbd00f1e0800e083ce9b00019c80040a188c0032080008b18a108800404e6f000080805a1f00fa0080304252a00022080044fbb4d54801408003050070848066080512300d288803008039fb015d48804c024a500024094f3800e4851760002408174d1000108805a160944001e08001394ccba8806e021cc40040cdc85400d4080040f36fe7480040bccac013262d7080018100002b08000890b5759003e0d375c001e043a3000b80802a6d0178208090080022d186fc080e008000c70f9b808214275b0802de40c864001804006400640803ca7039e4c819a082023700043080760cd08c003208096a1002c6080303f15400004068b680062081f7ff00008c801e67aa9800520807d8f00318c801408ff3c009408007eb11e6448036076ab800ae080046901551c8038081257d00014c823e,
  0x2b084000408000c5015f3c80240801583001824804805fd54001e08010033a5870800c9e6e380038080123700e03880580856a89000048807a0803f5900698c8048162784003c0c0a0400820800259149e68836c08005fb3725a0801e05a3b40392080001f19b20080160801d09020a54806c0809589004884808408005a7b2ee34800808000e3015364800cbbcabc002e0863d00008034d200088091f381000030800828c340009c081319500059880a6101994003808000e907a314808208000290caff8806e080162525ecd4801c08017770ec0c4807a0c1fc0001e08000ad0800125340db5001e0986480016080cb8700213c80260302f0004001fbf0000e081721b0007c480340800823003c3c8008cbbb2c000608017330143308004080279501b1c880f203532c000c080561500068c80be3fa23001140802bf30981d880382b2448001c080d98b0055e0801a0800f670010e4800a,
  0x8000951827808028082d27d00015080420803aa902388c801808009070019d4800625c2f00030b1a95000240801b310bcb98803e1bdc6c004e021fb002b61b6aa4026c080fe9b002464806c081784b00125c800a350e800066055a4c00ba058a4000d2080134904f41c824e0800851038200802202b134000820c4d4000408012cd25e63c800808020b90e11dc80160284280036c62cf400020aa668001808093b30025d8802e08008cb00e22c8018080457f00039c8072b1ef8800c808d1d80004c39840007806d5f0004408006f70fdd6881b0081dabb00042885340b768000242aeb58001c1e8a00005601abcc009cc0b854002806642c000c03225c00127d61300002192cdc0154080062f016104800c08002b300866480180813840006abef10006211d34c01020802c09003638801e,
  0xb47438002a5f75cc002808007c300b55c801808021b5066aec800e067f28003c05db3000c459f1a800380c5bd800420805747002b3482b001a88c001e08092ab0038e8801e2dd2540020080cfb5000884812c28120c000408061e101b89480780821c0100078c818008cb69300006c80de0807aa10031b080020800059332c2480d0a7da140054080269b004dac80c208005770d05408070080156500186080260808f99001c24804c0800f530554348132080030108004cd007a590026087464100002c80721967a8001c080b5990013b080a408011d10069e8804c08002c508005990069f102c00801a4d009ad0800a080037334923c80083663dc0048085126f00022480304ef6f4001e0806f3d0005808084080067f008878801c4eccc00062080463d0008d48078080329901d704801808029f30010fc80be080015d012ba080aa0801a7d15808c81f208007513ea9888024080067900c6a08052c393e4005c08013d500185c8042,
  0x5d9c001fa081d1e3000154822802035400485a3cbc001852dbe4002e080017f2d7aa080080800a93004bb08034093a63f0000188006081fd8f00030c801e081a0e10001e0801e080667d00210c81340ade5400220801fd3005a488020171de801140809ebf002e90806608004ff00473c8078080039708006110094b5030a05d480001808131ed0003f08068080571f005a80806608002c5006a7c801615412800440800139613a008036080229d01c39c804608010e7000f18801e0ec2bc002408004490042cc80fc08023c901068c809c094c29900000c8002080009d08000e5029271009a0809b9f000c248096130530003008457003aa08023830010cc80700fa92c0032080118d0b3f188046150f9c0008080139f0cc95c803408007db4b992480d4c1042c00b204516801fab319ac000c192454001c080121f05d45c80480800d3f01e3fc80120822b67000210800e080085d0d0f3c800a4f8cc00014,
  0x802d89000eec80e819d7fc007e159648005a9fddf400860800f0701b0e8802e08d0e4000e08017e10048b08028031140009e185ca40018096454000a08109c900354080bc0800455028598803a0801541003f848026080af090002388040791a78001203a23c006e0800061080006b06e939016c19fbf0004e080017b0a998c8020cb39e4046e080373f00626880c00d02c800469c417c0008098e6400040a041c005008016550022e4803c0805f1100df7c803a01b0a8001408025f7003f20804e081992700061c800a259830004a08007b56d76ec806a7a24580054080092b0031e0801208000bf080022d01fcd500ae08053db006f608006236ff401740800095080010f01d8ed03182f786400421c987800366c4194006808022670035a48010091644004ad9ef080054080d3150001a08010080001f08001a517658100240800a671094e88026080068504a9e48016,
  0xffd60034608a8cb500003c8450080008b01ec8480ae01f2d80014096af63000010800ccd3b38001e081d43d00157c80280817a0b0023dc800217e858002808f7a75000018803c080011b05940080260615bc002a0800161017560802a058b2c00589ae83400622d7af8001c0e09a0000c08168ad000168801403ec60008415e3f8003042759800360800371032f2c805ec088b0026c0801d7d00168880360800c89229d6c8030080013300bcfc8522747d4800a81e0c98006401d0d0000608018552283fc809008659c90000548048170e14004208002d70800985005371000808015d70acdc0803c09485800180641a800ac080013908002c5013441003812a5700040080cd15000330802608001e774c02480340808b5700932480240960b4005a1568a0004e0800a8103b63480360d15f80066080c455000aa480427479a8003608583870000548164,
  0x3ca4b0003a080254f087864802a080310900eda8801202bf4400600801a7b001c74801a0800503023b9080be08005154f743c807a0801c8d00766080300801a3500e9c0826e666294004e0806d0d00133880488974c8002675243400402597c4005608106910053c080042b01280024042270002c080040700cef880220800d79001b54801a0813c79000b2080047e4b7800380800be948d678805e8359bc010e331ef0021e0638e402e208050b7000c70821c4464f8004802e1f8000407b7800030101e200020053fe0000a0b079c008a080003b03cc78809608005e700528c80247da8640114081ea9d0008c4802627bcb000160295d400680a6d8c003405a294000e0518f000600800cb3001c708034164688003c080340f06fa50800244e6540042800db800280800de761c128804811ef380014,
  0x37e5a00032087f72100004c80762b1d3000f8081843f0000e0805208044650107ac80660800161080050901dbb1012225a8ac001208082f9000848801279e74c002a08060530003708054086b8e50001488148100001f08000290a4a79019a0803b8100bf8c8012080ef71000140813e04e29c00280862f9900005480060526c800060810f750030fc805408002b308006110056c502884b420c032c080032b005e8480281c12440068591a6c00060802bf305d6a0801008000131a4000c00c081d5ff0000d8804408001b708004ff00b721006608d4ac00120802113001090802208059f5000b4c801808026b300255c805c1047bc0066080031307db78802a0d8bcc01024207a0002a08617c016c0803275000eac800e08004fd0387088192ce0e84000a9ee3e0000e0801b5900d3e48016054ee8001202c274002a08006f70c5b2084b87d78b0007e0802be70072648006a2fe18003408b8000008,
  0x8004eb00495c800e080010d093320806a08006170bd09c808a080035f101e38802a02853c003e0809da5000ad8800a34d2d4001a1fc4e0001040cec0008a01d28c00144bc61c00060646d80010080b8a5000468805608000e508000ef13676d001284c7d8001e0ca2f4002e01ec90004a0801d890e2154802a41f2a8027a0804d8d0003b4815288673001aa01cb9401c8101e3c028851964400700803b2d0278dc80120827707000198803c08008db002100800802d7d000160824b1d0000e480063d1358005459577000260fef2400283e4edc000e0806ac101823880640808dc5013710802c09a23800a64258bc00ea4921c802e8330bb802400800053115b78800c08004bd00dc5080bc1d7ed8002a11c95c00340809743000f6c802608011d7032410801e02434c00700537e4000208003a969e4d08058,
  0x5e5b64008408013810031d4804e0808c2700087080d2080cab50006cc80500804369004c04802a080326b042218804202e604002472343c00780809a8b0003dc8030080d04f000a94807608041bd02085080303c64b000186771600002493d2c0058515d840006171d20005402b15800120804d6b0184d4802c10567c031c080006708000b5151a9501fe7494d80314080dd350001a0803c13d25801300804c0d0071588014030760006a8a18b400744e34fc000426fe74000e080709101a9c0800a07e2f40026143f200034080164501ae988078342ca80044163280009ac196a4001208010a30018788026455c5400045ed85c004a080007f08003050307c1001608001e709ea0c808c305b9c000c4808d4000c02dddc011808002650149dc80c8512b6402101b652401b678848001184ce0f0032a,
  0x591fc005c1f933c0024d0249c002808011692e20fc81221c769000702b07d000260800abd0f8b2484c2080074f1e10c080220805b0100072c801e082ae8f000840801a081b1b70016fc801641a5a000126c4b9c005a0800dff1ecc78807e08009ef1fb87c81fe08001e701503080300869cdd000030803224c334002a24c488003a080013904131c803006a3ec0036082fe3f00019880aa033e9c001c3fa88400260800e6b459160801879645000c402d258006608001cf08004cd00b91d001e0807633000ea0807809050a300003080bc0808ad7000b688126022d8c0006080040f0aa960803c0467a80004080e76b0019208068080169300b0f080180303a0004602b1dc02180810d9b00059c8552080003b143c0080220801163000d2c80ba1cb0d8004812070800203518c8002822ec180030080cdd3000228804e300000374f07c801e0800251052ad0801e,
  0x800a6f1bb290802802de40024201fd8c003c4a82dc006a08006f146fe3080922b94fc004608186290000c0806e07f9c401c608096650008b8818201a77c009c0815aab0020e4809623479000e80482a000142d61e8001001d2c800180800067080050b02bc39004877b21800960801b5505f124800801a344000608003cb6055d080048850a80020052708007c0800a85003bd0806008000df07f950800e08012b500270480601fe254002e1b8e380030038d7800ba403e9c009e106ac804d80803ebf00fbe8806008004d5024cd880ea081c5df000c9c800c08012af00c96c80f80802ff5000b0c81fe6f1640000a3be74c0048080abf50028a4807e01c7a00014026c7800120800eed004a0c80061ace28006a0801849000b7c80260803edb00092880220801fbb04b9e4801a03dd30000ad9cee400060a31d000c6,
  0x8000c506f5648014030b3c0076035fe800669d080c005602eab002f40b0ea8007e08052c3000884801e08007e101ced081d409e468007e080028300caf482c208014bd000d9880720808617009f5480060804325012f4880148bd8f0000c08016330011d88064195810006c4b46c8000eb7c6ac006c30301c0082080235904bf60800608004550230ac808408000f10faa64807223bb78005608030a9008f8480526dd3b8007e2cc514000c0800b9900792c8302080006d08000e9097401003c08093d7000208806603c3c400de08809230001008108081a8d900011080100248d0000e9b95940006033f98001208019b10432d480583daa5402a604999800e0042848000a804804000c08010511334dc801a08003a103e28880401000049154c38801476a140001c0d52e800ba55f98c009005d9fc007e080831b000eb88074,
  0x8078830003188006767184002cdd3e3c004c0800407006e1c800c082b9b500012c800208003a10af880802808005cb06a6b0805a1002cc01220698c8001608004fd02121c81ee078950003408023950070f8800c03171000240a27f8003c08008e9014df080200223d0002809f060000c04bdc8007e7495bc000e080138b010e10812a57b6c40086080539f0021b0804608005fb013bfc8012080067f3dd3a0800243d434001213595800103007f8005408039a103a170801a0802e3700376c80240fe6fc016847f1c40136080110b01816881a0080009508002c501c229021a27a89c00d402aae400ae0803f7d005e0080069934dc00480800d8d089efc800605f5a8004008016550b8e788078080060702ac7880d20800133080018501862500d808036310059f480060e7828003c12bd90002c3322e8001608112210006cc802c5e50a4001c,
  0x2d3ef800b20805fb300d5b4806629aa6800f2da518c000a08008e10020a08044d0f40800dc08015bb2a08a0802c0800fa1260a58803c08006859dc1b08018080016f02e8e0802a083be4004e03e390000a064fbc014c872cec0154080013706d2cc80de166ce0003c08023510131e88396048c2400ae080dc9d000ea0801a080016f24ec6c800c081c267000bb48046080015d0377e880d89a834800540801505099e70801a080035b086834802208039ef0020e88048080e1290008288032024aac0058279a74003e0800359005df880900804b6d001b38802a13845400040875aed0001bc804a080013d0f963880e20801459095a0c81b2080cbb30001a081260774bc003c0801b7f025fb4801608001af094b90806e5aa1bc00060304a800b80800b2900541881ee147a0c03720800acf08888880162a435c000861abfc0036080683b000bf080b8087a4670000c08054,
  0xb83fc00ae511bb8017e080afab001d648008124c54003a468e58003243e554000a08006170543308002027fdc0046986a60003c3eb75801c20803d3f03c984800608d678002a1c8a2c00a401d76400d804cd74000408002a1057c8480420a5f00008012fa0001500800283080048101a4e102100801813009a4080c62a3c1c01260800985063ce881da0800c95002bf4806608023ef06dfd8800a080017f1be00480540800fef000e0480c861702c0004c396cc000e0832359000538801008001192e53a880180800e210043c880e468c5e0005c16614800b215ab6c001e08278db000258802aae4c5c002a08dd20003c302cb80060068cb8018e1738cc00c00edfbc00d0089a0c01460801e13090220824402518801e0080037114479880ba08f46c000e0806e950006f8802208000b5099924803e,
  0x8028810035d0802608006c500f17c80dc03ff84002a0803607000e58800c08b4d8d000060801e6ddc7c00060803be103b35880841cf9b0002408001c901819880662000005622f8c80aa0d77f80076080344500306c80962a9390003808009d90103a0806a66f4a4001e08000e30800107026071002014d170000608013490119d480820c6900046a08001cf098be4818a0800e570022c8829401b69000120800905004c2c8018043f5c000e083997300008080349a3698005408005c91d0070800808001671787e0806608032f307f2dc810c03a11c006608000971f0bf0801a03f21400180801949000a1c80180804ac3008d94800415bc1c0042022ad0005c080045d0374d8803608425d50000ac801e080017b087a70801004d670005c0e75c8002e021294014608587002c40801aad001e98803006d8f8008e05d5dc003208000c7029d288178080091d1f8bb880aa,
  0x800b9b75cf9c801843e63c0042080004f3657908020485e7000480808c810081a080cc05ddd80042080071f011d7c8042080002f08001250b02c100ee6dbd7402dc095e5c02640804e95007a7c82ae89021800060805093000ddc802208139db0002b8801804c81800200b5dce9000008800608112910002e4802a05988800660a70a4004c080246b0796bc8002080003d0ba280805a29f12c00584eb574005408e8fc001e0802947001a88801246137c0002080074f088570801008010910cea9080a4030c580010a7c538002c08037df010430808a020804001c080026b00daac808a08020ef0009f0812208038cf0051648186243f800126265fdc022208168d900011080a20800f290039bc804008005e700260480f0736df4001e0452d000740801c81129008824686c1dc00060803b1b00ad90800c01ec5800160aa0fcd00000c8012270588000c,
  0x80524302c0e8801e08011e700161480420800ad908374880122b9eb400180800097080045d026545000c08050e30064a4801e08001f3014970807205142c01da034c98003c0800c9d002a608026021cdc002a2f63000012080046900ddcc802247c328000678846c006e14f5f0006c08000fb26a2f8801e98ec040016498db000860800233009514802e0802c0f024a688032a8712c005808509b700020484440802a8b00d2b4816217c68801da08060df005d54803e0801b4700345880186cca88001808035bf0090b880402594b8002608f564d0000648030080acbd005264801e0802f0b004670802ac8a8840028080042d36c93c805c5ac14c000c04d2b400180803bad01d014802e080a9b100bc10803204157c002e0821149000870802008011fb0084708006939604002a08000fb054290c0160807fc300054c809e0800bb706c6388012080099b073dcc80180462a40058,
  0x80051b029ec8800c036c000012082afd10005dc806c081b0d70000e4801a082fccb000070817a08003ad159f5c80820803e1102b7e88116080025908002d700a0b504f870cc6c002a08013c3020d38802e08001010d8e64800ca184640024080988300018c800208008c383a8d8801e08001c900a03c80043acd7c004e75d638000c062d30006c0806efb00028880745b60f000040800595002bf8801a06c0ec008208dcea9000030800c08002bd32908880c0080c7a50006a8802a0812eb300096c8090080191b06b7b4803c19875c000617f9a0004e0800d7903eba4806c0801549000ec4806608004930fc660805cbb43780234080486b014540800ac58f2c009245764800460803eb90007ec80300803b7b001674808c1a509403ae08037a903c088800408002830339608068749ab0007804e220001c0803ee70027d88014080022d006e0080701891e0002a08000a301dbec804a60b1880010,
  0x92a39800b40800773004eb08006172054002e08000531b6e8880d8090c18037a0806bbd0026d480de080a355000298802a0800a8b00fc04805a22bd00008a051c4c003a2d25f8000c0801bd9002820803c08aa38008408078d3000420806e9e92fc00720802329006fa081c8080038b007a5080ee0402840006080002b3997c88048080089f00796881700834213000688801ea81dcc004007ac7c001e081e27d0006c0800c085cd5b0000a880740801229009c408046080ac93000924802c08012df00128c8006080394d014f508004d8685800c604ed8c00da024a1804e009130f90000388136042fe400b6059a100034080f7ff001728800608046f900045c801a415bc800282d1578004a10164400f008001af3e9e9c8052080045d4abe60805a812e8c002a08029c301e9188006a3debc005008398270003ec8046020ca000380808f690001f0804c,
  0x1c8b4000c08002770801b4807e06c228005a080299b07c8e480b60221f802220808e63005f84815a08000251f1400801ad01eac0040a29534005a0815f2300094880303ae43800240800e9b0689d0802a080003d05d624800e1f2080004e7b2f9c0012080dc9300104082340800905027f98805a0801ead000ebc82b002d62400260805d050041c88004209f70004a05d884007e4019e0000a028fec00122afe8800023d5064011e0877ed30000788120b85828016258007401683afa9400120cfd50003202fb34001e0803ebf02d5f0802a080013928db1c80700800f0b01194c805a0801d7b000f48801a08007573f2b04806608041cb01f6e8806606d384003a061d88030008412b500043880ea08112250000fc800608405bb000258803e080048b00370c802a043108007602a534005008faf400420800bfb005fd88018,
  0x26fd0401da089b9e10000b080b80807441000fc0819ab8520c000a08019b50122b880d40802b3d0030708012aa4cd400846e8c6400360cca580012047bac00580800dd50ef4fc8080069d7c00ba08014d5006610804c080e61d002328804808000a708000df07342900840803d030009c0800605c79c003207477000228dac14003c417f9c004a52e700011439a3b8015408003550064b0826a066b040014da6cb4001606388800060800de70323ac803205ca58043820c1c800b20d1904005c08007e1010c0c803416a5a400420804609003ae0803208006fd2892c480360800949c09910801c08009ad0054d8801808150e3000e5880243613200012659904000e065120001e285f94002a0dc6f0009c080038b0321b8811809a6c800c2d8df64010254a5a002760e6f440046397008001e,
  0x8000c10782dc805a080a2130094e080020399ac002e0459c0020a17b38c010256e0c8008c08003290437b080f410a6b801f4080157f001dc0807e080058f00cf4481360800a670018d880540804679004cb0801808010510066008020080e161002e40804808006170087d080d8019e800016035e44000208044d7037630802808001bb02d9008030034da0005a031c2c00125ed3b8006e9009a400a60800337105c6080380800e7d0025d0803aaff67400e03dc59402460813ad7002e3081fc08055b1008dd880f249321c002857b334001808008150eaa148018040794026a8805900030082059f000390801a04d57c0018920e0c00100ec79c0038080002508002c506244500040800dab17da7480380800a7b002d148096080149900fed880465275ec0020083a14006c0814ffb0003d4801e0801ec7083c9880700800ef9007758823c01e760007e,
  0x92d0440004080406d001974800e08001bb01b48880b408141a30001108042080159701ef9480280b088c002a334cf800aa08025010031c480ea080009d0800463018c81009aab12b402beb00e5001980800f0b006120800ebbf114001e081c7fb0000b8800a081ca470018b48080080029500eefc802a21e0200046080049325dd2480f2080b52d0005908018456ec0000c08016d3038b588046ac902c0014099944000a0801da7002760803c2b171800320800bcf00382c803a08001cf047490832c36fb7800a09c0f18005c080e1830001c0800601fe9400223f6570009c0804a87036ac88018c59b6800500803469004258803007fcd800de01fec401e005ff84024005f4440046080d69d00018080aa0800a6302171c800c08002e31a755c80b408000a303cdfc800a08006a12d06188018080220306994880380800685019e38800406ad700012080038b06a404803c,
  0x806a75009868804208008530e75cc8108081ef170003dc804c080051106624c8018080143b03ef04800608067c100096080140806073029f688064080c8d50089d080c69086dc007408096a7000c8c80c44c703402460800265513558808016f198002839f288005064e218005a46fd0c00a2422e00002e0804bd9011c7c80c008007db044a0c8228082380f0005ac802407bdbc00380800b6506fdfc80300800313016ba4813c05673c001e055ff8005a080108723a684801a04d920001809d9f3b000010806023fcb000180b1200002a080032b130bdc802a71a158001608006530495b48044080040906292c82c2080080f0904e080de080015d03c6cc80320801d4102d5008012238d6c00603281140036a83fd00010028650002c9774c80006925d3c005e27cff0003c080610f000378803e569dd400480801a2f0a7e94801c8fd7d4002c,
  0x8004fd0067808132080120d21c18c809627c0f0000c08077410063d8807a059c0c0030080006138444c84a40d20a4014aa316a800160800a5733183c803c09405c003c0800d876a38e48026080dd15000740804608066d1000b4c802008002d70e24b4800a0c97200002052acc00d82c4a7c0150110b940042028ca80028024e28008a083d5df0000848096080a6f700400880540807bc70007b0806214396c000c01f40c001208008a5001c70808212a05c00180800eb1007524801e5ee5a00042cd599c003008194990004a480d80803ebf00222c801e0861e650000308072083cb510000fc800c0802db3032dfc811a080e8af0070e0800608067bd00e25c800608040df0064f880240800cb3499080803c08002b3010ba8802c080032b35731080e216a79c002a08014d500145880668dcabc01b80807af900028c8058080018d011dcc80744ccdbc000c21cf140072,
  0x813451002430806c137058001a3837bc00d6626ec8001a08034570005cc80220800209080039701a82100e4080052700ca08824608012470128dc841604a8a000460537cc001a080092b0035e0804606dd34002401b6840020082ad2100009480300801b730374ec800408080ad00450c806e080014b063608803009cf53b0000088006082474b000f94801e0802513006be0801604914c003c08005512dc33c802c080048b022c3c803a05e890000c080521b001ff8801808165b30005e8815e0803c4300b5ac844806daf4000808043bd018374805a080ab050001a880f00805f65000b48823808026270024188018afe46800d20e8bcc00060800c250036d88008020278007e0802d61004d2c804c08009890017ac804806d7640038cf75ac001608006bb002b98800e08259d30000bc801c43f2fc003e06ac1800c4026340007a05398c011e085ee31000030806e029f9c009a,
  0x362cc00120856689000080808808000a324db9080125d87e4001a4a0bd800480806ddb001e28809a0800bb900314480cc0802e79007a3480240266f4005a2fc040000e096bbc00a208ab5a70000a0802a1bd93c00060afd00006011f1400010080010f010c2080320800b15002d148016080d37500015080260800c914f23c4800a080e97b001b3080d208000e506dbb480180818f61000e64815c08484a3000444809608013ff002b0880aa132c7c000c08016ed0017e4804c0800b6f046adc80c608006f100310880b61376bc002a08001cf159368808a082dd0300035c8354d6fc84030c0970fc001c01a9dc001e0803cdf00ea60801e65afcc001202c28000324e78740054076114001208024430023f08034096420f000018805c0800107013b10800a08471401042483b4000a0800493066f00801464d7f8005808003b90f1e48813408002e704754080b8,
  0x8006650041b88078080a2470004c880260800fd30010ac804601d7f0002a0266dc00860880479000070803645f3ec00120801d890631a08034080c6eb0001988002080008b029adc800a081721b0008a08026081331f00409486b813f944027c06fabc0056c235c0000608000ad04b79480180825ebf001084803a080004f7cf3b08012dd258400140f475400ae0801fe709b46880400814099000198800e0347bc003050b61c0040463bfc00062e3920000808006ad1575d08046023454009208003d111a0e08028080003b08000b30cfa5100744df82800942a4440004a080ebb700023c805a157918007608059ed00030c80a20726d8002a17906400380349f4001e0918589000028805a33917c003a0801a51084d2080780467700054080080f030ee88026b9c65c003a080202700cd388056080014b08001eb011f55001808033c1014f548042532fa805e2,
  0x801e0b00276080b408044f9000ca8843a0802077003a9c80fa0800b11005a9080260805e57000ba4804008021dd05190c801e0811bdf002ad8805a0aa04f700000c80320810b550003d08018106f40001e0801f490007dc80640a8edbb00000c810a0803091019f188060065e28004e080013d09cb9c801601cf2000300800463070a4081d60801ebb00dc54814a080004708000b565bf01005a080035b00cf348034080004708002410497650032080000d080049d40fd814034080003d0b6958800c2d6f00000885c03000be0fe3f4003208000dfa461d0805208003010053648006080ea6d000960815c08028f700b268802c08003e5006670806c0c6958000a0805e690070bc81d4328adc05f40801fff00078c802001e01c005a23cde0007e082ca91000b5480180805ddd00247480220802581018cf080321084b4002e0891463000030802c0856b800661ef49c000a0800709003d68804a7d9b2400120800115104740802a0804dc900470c800a,
  0x800eb7002a0c808a080003d08001070d7a0140360805c290125dc80180804fa5003ce4801e0825ef10000a8800e08006b920dd3c8034883644004a0800c913f3bf0802e08c4319000024801e3db318001803bc8800020805db9004dbc800c2480cc00121569b80016080652f0010bc803c08146a10000e48008100010f3c026c805a2ddde002e24ee54c01860959c9500001080903d0b50001691fa04004e080003b3769f880aa22837c00160800337053b6880b40801bef000c00808a0809f430052148006049920001e01a1240024080244d0a15ec80063ffcf000720879105000144805042bfec029a08001f7010dd8801808107cb001648802401ee60002a08011470144f4803a01a298001808006b9013068804a0f72dc000a038580003615eb7400064ee1a8006008004ebb145a88140081d6990004188064080006b1d9d00807e080011504743c802a1814d000a8,
  0x80142f031c0880140277f0005e0802543005acc806082db44001408030e500a5d48012c4e0b80012080092f32dfd4805ea5eb680090080015d0190f8803814d5c800e208001cdcc171c817a067c80005c08077cf0050c880120c13b4008804607406c2083c1eb000490802408049e7006ab8800408009550ba9c0801a08003010ca09480122d34e8001003e26800120800e6b0c573c80aabfb7500016902c4c002408001250b7a5c8002080475d01cc18804e08072f50164a4800a1132f800300800cb30031f8805a0769d40048082cccb000294801408009711af93c80122c019800523aaf34003008071c30007748032022270018a05cf4c001e080017508003cb018901003803a2d0001e08008414b7f3c87b6081aaf70003888016080000d080010d160b6d0054080158301e5f4804a080d6bd005d808052296d6c002429db6400080873ee900005c800c08040bd00049c80ac,
  0x8051a300082080040800b030029588074074bd0004608016d30b56bc801e082d8c900043883ae0ac475d00000c803e0802ccf010250806c0804aed00e398802e11ebfc005609f021d000010801808005d50806808004152f880008080a3db0004888004080ee0000808003971923b0805a081188100325484720810631000708801208008ad00b19c808c08021e5006f34806608005090115d0801c0800065041568801808133f700010880141be260007008026dd00084081940800d7919730880ae080076139c58c81f20807dcb010798802a080103d0029e4800608006236afd18800c08a70830000a080480801ce1001b10801608002bd101f7c80124e1980000c0800251080068300e2c9001e080144d0045fc80380806ca900042480dc0802fab00747c808a0801145077e50826c0855ab300012883220c54cc0008080064d01f5ec80100801afb00156c80120800acf00b580801a1b530c0046080033b1140c0801802fa900096098a37300000c802a08000652d2130803c,
  0x80e90f00162c80360530b8011cb79e3004860e151400164b40c80024788eb0006e0822b1100011c800a940a400002c9b8dc000408256ab00069c802408016c312f174808a08016e1008dd8801e1e37740048080035b0328d4815201b188001e080018580476c80100925bc003808305b900006480a20800af1221d2882e205b48c02440802a5f02ba3480780800ac1017a8480180840ded00033c80928f1308002201e084005a06b1f000e0084830002e0822ed7000ccc8060080365300425481b205399000ae2c08b4000a15f420009808000c1080011908f571001675b454005a081dd6b00045080080800151081b00802808062410002d080c60800b2d02d9fc801a0970e0900001080546b1b480060087c06900006880a81068680334042e10005a08005170eccc4802429f49c003842f58401967f18680072030b64001a,
  0x80273500e9b880200802581000ad8801c08093d70042c0802008000a3025a0080047f37280024057cf0009e0800d2b04d41480820938ef500003080f808009f53dec80840697a1e400320484900022c8a63c000ed3d390002a08c53c000a0801b230084a8802a08bd3af00006c80500804c0f010444800c09d9dc0012080152b0118b8800644c5040040080507100af5c80b60811da7000520807608107db0011f48182080004f02e730801608003f1004074801e080015b08004a3026c2900803a8e3801cc8ada7002780804e1d01964080040800b9300a3f88018021648001a093d04003c0879c6700002c80100800089604c44800c07068c0030085c8c00780817d2f0000b4803e03e408030c0800ef901b4c0804e08039bb00411480665529f8007607e3240050b01a1c000a08024af00304880180503b800060b40b400021beff800300800b230045388022,
  0x238c9400060818f2f000320800a057c9c002a106ed8001408001fd1ff4b08010080465d00111081c40805125001c4880a808008ad025d18860a0800a7b0099b4800e126c98002a0801fd300643c807608002ef1df0b8801a2fea84001c21f7a400c808179b90008cc80340800b3f0019ec80260800c77005a3880641eec7000125c89ec00028ecfb8001e080025f036c14803c082508d0003a48046080127900b808800605985c0078d44924000e723970003008c6d9d000050801606855c00242ec77c00ce080150b000c40803008008db065f608006080254f05eea48010d5fc24007e080002f07a05880982c78a80150080269b0078b88180089db802923b903400cc16b20400300f1104003ea936d0006a87693c006e081e7b50000a081c008002650094e080f25cd85c000408909ef0000cc80500801079001a748042085a70900019080ac,
  0x800b23011234803c081534300011c80a0ae6cfc00060800f250ed9188018257b3800140807e79002f60801c175068000c178cb000b017d590001c195558002a0af53c0026081a4fd0000e880360812e6b000464804c0801c5500081c805c0886d950000dc803a080485b00fc48800c0800a3121db308030959cd0004802fee00090103d4000ba08000c11de7dc80322e29f8008e0800a7505a1ec802605f0000030080283f06dae0802a0804d330049ac807017823c0050133874008a7d3a98003a08001bb612054802a080003d04be10800e0849e4700036480068bb938008a0809a4f000b5c81f6080122b035b3882c03cc6c8020e0a2ef40072370968004e0fdf140038081c1b70001fc800418c6fc0014080f0e30004fc801c08017e100cc9c801420d26c0058080025107433480c82110f4003c0800065080050903269d0018080156b004e2c800c,
  0x80ac090029ac80380c590c0006080949f0024e0801808015b50076f0801c08031db006cd8800c3569a0010ed8b25c003024f7bc0042081969900156080780800c77003870801a0c2c1490000048072080015b01dd88800c080299b004d808036265abc001c0ac110300000c80669fa8900062066494000609f4400018085c10000c0831043000508806405ca900504092208000222e764003c080817f00baf4801c0397d40038091c64000a08001374421d08038080006519c580801808001a327e63080820801aa700708c80260800cb500ec0080308f49e0000a0803a4b01386c804e0833c830005108122080766f0012bc801e22aad00024028a08001008011ef010338802607753c010e02a460019c08009eb0027d8804a15488c00461eb32800321b3f7c031208000357a6840826408045f50405b8802e0d08fc005408010f10d2b4c805c,
  0x801a2d00445c80220800dab7f18f8800609be74006e08010851a356083ba08001d300846480280a2090d00000c8026052930001c925158010224d83c003c086e26d00006c815e0c4120019203c8d4000c0800f47002144803a07ac10004e08039dd00327c800e804748001c0a8840005a9449f4000202c648000a024a8c00240800fa728c4c480c0080029508004c1008b75003c08027c5051c84808a08050fb008d6080209bd1600046080098505760c804e1448e8002c3bfe60001005ea400006100005368dc6c803808003ad0800755004395003409c72c00a885d70c00304c1a240006217ce000440845a610000588034080033776ab508086349f3c0142081656500096082d201e31c0070042ffc040205d138001e027ccc00500806371002bfc80180800c0b0161a4803614dce00066080046328af3c800c0c8b640010,
  0x157708000408001bb0bc2e0808c02f7b8000c19fcf000780800e21041f80802808019510010b0809c0304f8003e0af4a4001008000fb01e4a480b40a057cf00000c80020801dd7016490801c0801d630ec89880540802e7f001b908002434434003c0800407005eac807e08016eb0a49488012081546f00281c80040d4d9c00200910ea5000034800a0b7b580044118df0002e08004d508295c80320800a9f036d908048080d16b000140807203289c01180569040054b552dc030208008530aec808042cc9ba400400800d2d1a38d48092183ae800c608422530002748024080bee7000b6c80186be454000c3c414400302ea1c40016080187f004050803808001611976c0801e4990e40090080096b87559c801c1b165c006c08000fb308e8c80120b5290002408007610150a8802c03fef0023e0802f0900066c802408002d70176dc8006119940001a,
  0x80990d00879c80360658200042080046968232c800c23706c0008080051100796c800c081c3cf0002e4801604c050003208009711f936c80120800dbd178838801e08dc6a5000014806412cbf4002a7ec630001a080041b004b748040080011b156ffc805a08041bd03e9588030080013d0205f8802608003d155647480d602781000020821cdd0000a480a6080052900d9808110081e6b90003e085d0080003b076ac080840802f0b0076788154b57370001e0800949003fe4800c3ecafc003c080229f005ed4801e0805afb0002888056027b3c005a2a5dc8006c08020ab0043708024173c78009a080115f028a04803e08000e956015880280800841112d5880321ebe64003608015cd0013b8802e080014b08001df0115450014080160918f0748016080058100853880060800923004794806e08033cb007060800a080009dc2e5b480660800049069b4080300806fb500642086e44bef280012080007f0249b4800e0801fb50145488018,
  0x805789001008800616032c004a2c7c68011801b67800c2da1a84013e9e56880166081b5c3000084801e08000e57d4810800c08001330f44e8801881af08004402b300002a02d1b400a80801e6d0018f4807e979220000c5d84c8013008000e3020268822e08003290a8a74822808127c9001fbc80180b928c0050086481f00004c800c24a48c005209249bb0000308038080015b0a054080066132dc00c4080006b08000970350ad001e1f6cb000262b565c001608015910c2538803c0801231003480801e0802e3f000d5c8026084b1990000988070080006507249880020800abd2e85bc801e6b04c8007008005111f09f880380801837226f7880120831b89000314802408012410101cc801e080025f5d4360808a3cc6440736080a41d0077a0800e0808e01009094801c50d08400201e934c002a088cb550000e880120801e2b0aa6ec804e7ae388000a0800239af2774806c,
  0x8015c1005c5c805e68da38001a0e2124001001cfbc004a3469f00028080076d200f408024a3768800bc0803307008f0080ca097ca400d849c4c4001e03c78000020806d61000af4807e080574d003080802e744b64035627e828009a0809deb00aa7c809e02b22800220bea1c00e4080112d0013d4803e90ff800036080188f28a60c802a08006b90931c081cc3350b80030085f39b000048806e16693c00546c9a0401540c246c006e0801fff00194080a208011450010fc80720801df503d19880040800233037e9080d22b7ff4003e019f10002e080013dca3d34804a08560ff0000808094957048024056d3d8000e098fb401420800647079b1880d2080079f06549c800e1a37e8002e08006a30205ec8024080f5210012fc80bc62c42c01ba08183a9000f7880e60802b99009bb4800c080139d0122fc8012046fa0001c,
  0x6aadb405c00801e01002b34800a025260008c084efb30001b880407a3058002608009a3011a4c800c08236a70000f480581fb7bc00980803eff001cc4805a0fa0700004080fdeb002ec88002080531d01b0bc808208006a3005dc0802a022374000c0e7f6c0054bfaccc001e0803aa9000630801ac1b02c007207c7d80024085fd470000b0807808013f30045e0807e0f4a9c00220805135000ae081260966e401c408043f10003d4800c0800fa3030be48064080004f06201c803808078fb0001dc817e0800067046140808c080187f06ef788334042540005a086bac500003c800208024cb0f8378802a0802f4d0004dc800a06192000e4080692f0005888038081d7910005f8803c09d8b0001008017b31f8f90800e08006a3094274808e08007730172c880140333b0004e01be2400180800be901765c802a0788500078058be0007208000831dda7c8082080028d2063e88122,
  0x80091d00b458800c756b600028080019908003370123910002399d6c005a11ceb8002e0b02ec000608035990132f0801408008ad00399880040f1980000208006cd0034e4801e081b5d7000140804e2affd4000607f67800300415b80030bd22e803ba9501ac003614b628000610874c005853bcbc002a08002a5005dd88018080690b0018a8804291ba5c027e0807ba900749882a6081ae2700026c80b208508f9000108804a08038cf000484801640a208000e1518d400a0082da810002c4807a0800bb9002eb8806608005a70031648024080008302f534800c080160700b3748036027aa00054080588d001f88801e08037d50177bc806a212f580012083159100009c803030f00c004e080047f02d9a8800603db9c006c08007ebaac16c80b4052dac00780812365000aec81220800949365ca88006052b64005a0960680124080586d00258080c6,
  0x18da8400060801bd1000c70801809ac00032a01b0ec00ea08d454b0000388186080144d031e04806a0805d47006048802a1cd784007a08001eb029c5080602ce67000460845bad0002f480841990ec0104092dec0028080009702592c80120801e3d015060802a02b854000e080030106eed080181fbac0014e0812ed70009b480bc080626500a67c80b824e7cc001e080139300588080180f987000360816d7100063c803e0800b6f00141881000b67d800c803c39801cc01b6c001c208dcfc006c08005b34fbcb4803c080040f010c14801a023b780024080238300217080461f5aa4003e08166c100024880780805ba3004fe8802408030b9009370800a023db400500801d8700216480d80800f7f007c1c8004d3b54c001ec9dde8001a62adac009a0a9e6000b401b9a80390080a5a9009b28812e17bd1400065257f0003c,
  0x81b4250005dc80320809ef9009790804e08013df01ee14802a138ee000480a1f50000c36bd28003a0800f5b00695480480807d4d00138c816e08001c1080065b0080e9000e2345bc002408055b700a4748054080202702a52c80406b28cc00f208008a500c238801e080454902038c801c080169f24315c8390080015b07cfec81ce080044301c03880381e22a8001806668800060800a810ca43c80542e0bd4011403e8f400de084c165000140808e0b5d34000c08001c106ff24800801ae5400b4100000ba0651c801e033818002a1fe25c001008008156e966480300597fc00fe080629b0002d8801e058054007e53e33000180805323021ee080e80807051002eb0807e0803afd000654809628d3b8002a09f907f00000c804e080153d1e2c88805c02d58000241487a8003c080011b17a4c08052150d74002a0800b93064728806e41018c004802a16c0090,
  0x9b1e0007c0800bb7001c38801a080346300602c8022080295d0007b08008080577d000fe08076080649300128482fa28000039f7a0080c008016d91a0580803203847c007e40c9a000041be508003261a0d4007808024dd006b3c8076082292d0007688318038d7800b40800cbb5181c0803208014d515f75480040801349064d948050080004f080035f0432bd0006a0d198007202fc0c002208085d50021008002c9830c005e2823c000b60800283929884805437e034001e694df00004067b48001a0aaf5c003c45261400060800d8b03b6f0804e78bbfc000c08006850038a4802a082d0610001d880fc08030c7000530810c0810fa30046988486094fd40012081d11100013880380205b800602cea48000c030d60001e0a45e400343dd454009279e48800a0482f88003e080067f075f348048102f4c00220805a5b01b228802a,
  0x8059bd007460812c080052747ae6881d20353f4003e029ea80024080058f0037608004080d4f9003678804408eb70b0000508016080443f01104c80609a11e401f430152c000a1312c80048a3a2c8003601f62c006c0807393002bbc80060800b15081f1880a20403bc0296029c0800ee01cee4007a23111801ba020dfc019a081f769000220800ad95bc40038177ab400b2082455d000318803208061c7008314800a25d100000206a7fc00460d7eb000260805dc100446c800606f188007e08279470008d4801608001bb00cb10808a1570d4013a0ca92801e6028e74001e0800a8bc5102080340803be3014a48802a0659c4039804b524001c33d47c00380823d770000ac8066080741b001400804e06545c00be0805a010007c880aa1fc9640046281da8001e08115ff0007a480420804f91013ab88074,
  0x46a97c004202d288000608003ad01cd4c8024080092b004d1c802c4129b4001c080a58b0008f48066080014b080025901ff09025e08001e701343481e20801d6903d558801e0a657400460605d0002a080ba7d00015c816e0f4ce0006e08012fd1be5cc80720cb12000040934a550000188020080042d0732f8802808000c708004eb01e1690012165d5c001e083b68003e01ea3c0048082ab350002a48030052c2401c20801ff3006f6881c00801d7101bb888006080218500ccb4805401ab5c001e080005908000ad468ca9003803deb8006c08744770000808268080011905bdd080320fc49c020e082863d00009081940803b8900ef088040a84368001417b12000300800a3900280080820822c5500021c8050076714001e0804a8f00082080ae08005170035748004080fc6d0006e4805408004d50cf50480309171840030043e9c003208428db000130805208002cf01cb9c808c0f067c00ea,
  0x801f9109a4fc80040912fc013e03f7f8007a0866cd900010c80240806781013eac808e080a86d000720801e02909400020802149000ca0801006fcc0000e080b99900539c805a0800b23002bf080120402440058080952d00b70c800e9ec18000101d9ca0002008013190cd7e0809603820400a8080b7130007e4800a085fa490000f080260808365000b5c8010080892d006804806c0800b6500333c8002089562f0000b8807c01c0b0002008000476694f08076452c6401be0203180252043dd4052e06d2580028080547102f1d8801404ab30003c213bd80010a19f28004802a408001a53003c004008001df00b36480060804b65004728802a03708c001e08000954fc6f8800e0800409040d74800a1587d8005494db20000c01a928000801a70800189e66a800826171fc000805547402340807e91008d9481c0,
  0x132978002c0978e000100803a27002940801e0a6464000801c4ec001e08024df0041f8808202717400200800eb10d181c80040d43c4000e0800d69008030802a0818da5001324800a082c94700007880666f8fac002a08004c7004638800694fc14000e0813d150008608088675ed000265ba1ac001608035ef0005288020bd9068017e08001cf0123b4808a119058001208000e91ed5fc80260a65280010473c880012bd242400da08010690024e0814e01fcbc00d201dfa002c00d14a000fa41126400924a0c080040080029305cef880480803bad006c4880e602fe7c0058080a729000684805c34572400520801a870055e08038a64bf00060034f70003608003b9016dfc8004c1239c002608161fb000190804806ea20002e68e644000208002ab0b054080166fee2c03360b2a280416,
  0x8005032c56808036081d37700048c808602ade8007808016130017688006056b5400400800be918f0fc80420800e95003ac880184a2ea800140800ce56e1550801c2aad28001406adb0001c08001cd00b4a88006144d5c00300807d09001d7c806e080085d173150805808561790001e080cc08063050002888012afb8ac00600801307002d9c8018082baf50006fc8008080b8bd00017c80ca713430003c08006bb006ee880f0080298f004e78820a2ff394016208024af022c2081260807a570062dc81560805fd5001008806204830400121c64c000521fa0c400803b5b64000c080015b014cb4804e22c97800900800db70778b88054367ee000360803ed70008a480a808053470002bc80660800ed50802d8800609c5ec0042881ae8004608023ad00b9ac801808000c7035d0c807a0801391001748801c0800b8d027ae081100804c15011a8082ec08000e3079cc8812e0804a0300391c800a,
  0x2f4c8001e0806e3300568480640802beb001aac81fa080041b01135080b822b660001232e8b4000208034970007e88012080049301dcec806608006833949588022080015d6201cc8006c313980024080357b00195080120800c838f2c5c8042080b4f7000c48803008261e3000408800808010fd014b18803602fe4c0064381984003808001eb080030100961500f00800977015e8c826e080a45900139880c0036af8036e08213790000ac801c0cff6c001408052bb001004806c0803e81007de4802205052000120803c8502c1b4801208006072a4cc8803e08118bb00080c80a2045e08002a080048103cd5480dc428dcc004a05385800ac0a15e0000e086ccb300005c80302beb8c000a12e19000626560e4004e080119b025370801016a730007e778224000c0d30bc004208046270026888068c263d8052e8f92e40204080244100083c800a0d16700078,
  0x800e1d56fa00824c08038c900412880cc080496300117080140800dc7009b98802408007d3001d60800c145cb8002a0800647013da4801208002b3017c3080100800a755ad0b0803c0808fad002f28801a080611b00266c80100b7ad400540f25a4003c0802ce9019044802c5fb3340084080042d47d1dc813608090fd00052880326c3d9c002a080013901ef4081a42e08b803b40802f050165d0805e08002c501527c81aa038b8000782593b000140dfef800940801723063cc080380800cb3002230801808000c70f2ea0801001cf8000aa080008b032d448040100003507ead48014c614cc00cc082326d00055c800a125928001e0800257015bf4800c080013302f4e4801e08162b30003188012080e7550027cc805c9b455c001846216c00a6c39cf001520800409182ec480a00800a85007e9c83201206dc015408027190020dc807e08322f7000138801403fa00000610df0c0096,
  0x8003717ca0d080b40864a800147485e0020e080000d1464b48072080acd900b6a08024098c88002cc0bbc0003a37b60c002608005bf10ae00801201d71c0054117a0c0028088cdef00006c854c08000f12df6e4804a01d4f8003a0800de704ff7480620829c53000080805a46ab1c002208000c11638d88006794184000e1f4a2000460808f9f0018548008081f75d0005b4800c080a83b0067048010918d44000208182cf0025a880660806dc30033ec802e08000df0a87e0811a1576ec006201d40800961c268c013208038350047a880d6ca0e9c009c4d75dc001a08003a101324080fa08015411deee4817408000e9010bcc832a080fb4d00021080140800dcd001268801c0802527016ad080300800a614a0c10804a0808b210013b480600598840070080348b0839648026086e5510000708006125c5c002e0801efd05aac8802008c63cd0000388060813ea800f4,
  0x801fe1000cac80040801981001cbc806609798000180802593076a10800203dd74005203f798007e06168c0048080036d0209048108081ef250000cc80f643aee00110134f000160080827b0006c0827e9f0d3c01d80272ac00600c3f3c005a040560000e080025908007cd0083d500580843aab00008480060800d3f4b44b880200cac880036080080f27984480420d6948003a0c891c00d40256ac00340800c410015fc80200ba988b000004801804ba0400342b8054004a08000df080016f21aaf900b80800125019f3880ce4c56a4009c12b2cc0082080009709c720801e08083e700030c802a08003590074708008080069d024a40815c08111d3000f9880160801a89000a8c8050201a0c01f8080357d00353c80ea0e2738011e8094e400da08a1c8f00006880ee080022d0e42dc80665576a000a2031f5c00260804efb01bc50800a0802867000f548066,
  0x8003df02119882d60c7e0c012c080003b080006d0cf33d000825534c006005ccd4004c080166d1a9b2c800e080289701057083100810033000270803c030168007e2bdae4002608044590033d0800c080b633008ca880287c0ea8001437fcc000180800b150019d0801e5628c4000a08007eb0081c0803207c3c40022056da8003845393800540800eb9001580801e080493d003f1c802e080013d080032900bc2900320800c61116d5c80161a86c8009608000bf0b11d4802c17a42404500800cb3275b7c83d00805539003654803804360c000c0d35bc00120800e1d01d768810208009c7037ad480280460d40078085d08500009c801e080033db231e8804208014bd002f7c80242338a4005010a6e4002a08b62d5000038801e2f3b0c003a08019c701cf98801e08017bf03f96c80360259500024080041b063c188030060918000c080022300c3f0802c1804a80072,
  0x8029f300cb8880241d09a000960800a7f0b6de4809c02bdf401e82aacb4040209f9b80030a1708800060803e65020b4c80166e2530001e08034910008ac801201f350000c08000470344b8800c4cd0400092688da4001008042b500048c802608017b3000970802808040eb0007e080b471c328002a08023b1019f5c8024080003b08000e50506f500ae032100003608003fb5a7fd4800608005990121c8804208006d399350480a20814765001d40800c08180730006488006215cdc004e08386c30006008006080495500eba480a4080c59b000eb4802409b031300001c803c081853b001fac80300800ac115f94c800a0285d8006c0821491000960802a0801c8b006aec80500aea64004603bb20008a081bfef00030c805415f59400ba095b50002004b8500064080cab500028880240813c25003720802a0800373b14554800c72a0a40024020afc0024080033708c16c8276,
  0x8000df01254480900801cf900a0cc80220dcfb0008a08000a30800829020ea50044022c0c00100802755001944801a08066b901bb20801c08019cf08926880063c15fc00441b36d4006698e68800361e07fc001e0f3820000c080007108002a1181619002a47545c004c0802f7d0017dc81fa0820ed900027882e808087cb002db8804c0801ddb01560080060e103c00a8032c3400020800e710015e080d60800805009c6c801a3302c0041a0934ef1000014801e654190002802b2000066099b1c000c0805a130011f48006080735b005730800808002dd182f0080460a71c2500000c801e1695a800320800a750eb574800417d114002404f64400060873201000108801807dcb80038080049d01859881260800eb1093754828e0800e9b104950800a08e9f77000024800c08a57c001808001b7041e44800e08256bd000968800a08266b3000174801408021af0471f4800a0805d55026f888060,
  0x433b0c0638080030500f9c4803443bc54002a01dbf8004a080d96f000344803c048cdc0006c1e4d00006026354002a080052f05ac50805208005773f21b4806c08000fb0e9bbc8008080018d01471c80b21c35c00036084f273000054801a08024c5038420810eb9a394002edad4f8009e0813b8f00128c8010d9860c0048084a9510001a4801e9c88800066080254f00090c803e049cb8004e20d9d400301923dc001608007091b8bb0800808000470a6400800c08385cf000088801006eb3800b42264a001803d3e600348acb8100114080009508000ef086e6900020801ebb0217dc80460806a7500877881b22647cc001e4a75d80094355410003208008bd03536c80fc,
]

theorem S0 : RSFrame.seg 52999808000000 52999808999086 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004004114000111115515550001555510114554514154505555554115515515554515545555555155545545155555145555555555155555555555555555555555455555555155555555145155555555555555555555554545555555555555545555555155555555555555555555555555545555555555555555155555555155555555555155555555545555555555555554555555555555555555555554555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999807991808 0x0 D0 7684 = true := by decide +kernel

theorem F : RSFrame.finOK 52999808000000 52999809000000 52999808999086 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004004114000111115515550001555510114554514154505555554115515515554515545555555155545545155555145555555555155555555555555555555555455555555155555555145155555555555555555555554545555555555555545555555155555555555555555555555555545555555555555555155555555155555555555155555555545555555555555554555555555555555555555554555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999808 * 1000000 ≤ n → n < 52999809 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999808000000 52999807991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999808 <= b) (hhi : b < 52999809) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999808 52999809 RSData.cov b hb hlo hhi
