-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999894
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:12:52.207932+00:00
-- url     : https://prove2.me/submissions/4e268b22-96f5-499a-bffb-26452ed4d3ab

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999894. Every even n in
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
  0x8001910ac060801c0205f802782549380070202d2800428db094005a0203a00020081de130003a0802a1040cc000a90781800502d7ac8003a0805afd006534805c06ae2c003608010a3001b408084080051100a0288004157d70006c01aad8014a0811e8700086480380948cc1000034801e2604b800108ac8b80006080648d000f3c80a2080f305000498870e080ff5b0000fc80960802ea30098a080180fbd9000260806fd701d2f4800a5541f00044449b880010083ac7b00028880bc083ade70001d0804809188eb000020806c21ce4800788bc7180016080020b080069d008905000858f9c40016831090001808005db03c8408086080d25900407c801602ef38003608004a9019d94804203ffa8001a0800161080045d01b6d500040b71d4004a0800377018788806abb1274004a1ee9e0002401a368004604320c160a,
  0x91be000640432d8000c080058f0b1d8080aa080685d000e3c8052186d68001a080071300d444802a086789b000100800c087518003a0805f7700053480080800199034864803c0ceb1c0046080161302d96080080d42d00018080018d9b4820801e1536f400525c6dc004201266000110040d60001208012b310a7ac804008019b500239480120804ccd002958803804b4a80376080201b00807c803005a57c003808d9baf000074801808245c5000194802a08004630b7b98804c101df001ee0803835005b8480240802b4f0046b4802a8f2c180076080006508008dd0266c5002a078198000c08000d30b2800801a06edac004009958f500000c801a080259f0227688030179c68002a08039af015dc4805a1445b0039aaa54dc0002be1a5800040800067080015b0570f100f2590e3400be04227000143b6d98000a0492b4004a08000df2decc08030,
  0x800ce506427480c6078e3800a80a09cab000008800a0e3c640024aa8914004a03eac80118080251301921880200925b8000408bb69100003080441a1d480024b3adc0006a080c09b00033c808a080090502ab88819808009232fdbb883fe08006cd015fc481ce08000a708fc308072080095f001ccc80160800d21020d0080300409e000240804639029b68804408001bb0ae7f0801201ba1c0036080025100b440809008007550027208006080af750002fc801c1ffa1c0024055b0c0006080141b0079388012080004304a61c80840801db7057ccc805427fda400cc2f241c00c629d150000e080028d02e094802e0800f590a93f8833e08024af03686c84360803979076a108192081fca300038480360803145000ea080260808ff90118c4802a306d0000720da26c00040808ef700080480740800ec3001574800418b3f4002a13fad0000e9825a4000c1117dc001e,
  0x7c0240004008016390ddac0800e0801d7d00b65c809a080002f080006108eb3100240638b8004808022e5064fc8800c080007108000c12dfa81001ac76a0c0006080048b00644080300904b3d000020801e05e61c00a669bb3801920814c6f001a7c80fc080417b0034a480bc047a2c02b6990fd8001808029e303a938841008012af00f6988016080006b5ef86c80020800829090fe880120801b9d00c3dc805403859c002802c2bc000e0835a0005414ca88006c08001a3080036d00a1e100340aafb80008032bb80046080029365af54802c080008b0ff6ac807c08000d308001332e275d000c7c7f7c017a08255a90000c080c2080ecb900067482260800655577110828a04bcc40076080004305a4b0805008001fd0151308004083792b0000488008022b98002e08003df01ae2c8020080c803004f24802a12a61800520800eb900d65c80b4800dfc006001c854004a02fa98000a080972b00054c8080,
  0x8008e900f6b4800c080742d00ba54803c155784004e0222a800180b0c8800200803c1104aa9880060800f250e48a480b4080a1e300c4048046080214100151880ae03a13400120808351002fe88038087bc170000388048082662f000208800a4b675c00025e79e000eec0239400ae2c03e802d63a3a0401ca049d780010080016109dd58809008343790003a880f6080019903219c807208011ef00e4188146080dbeb000b1480fa110298000808001f708004090152190078080065345d8f8800a096ebfb00000c80261bb9a80058078c480054080370702bda0802624061c0036080014b080023b069159001e080654d006b5c809418078c002604e1d8005463e830001008000710608108030d3cdd00086080067f00ade4804ca408a402a0032b2c01c44146340294080011b0b029480ba080343704b9f8800c08003cb08b6f08016080055100669c801e080a3b7009e288044,
  0x4c964008e242fd000240849bb90003a880240690c000420e766c005c3f7bbc000a081c0c9001530805c080146b04c77880460866340062080052905d4188010080181d0074e880660d8a2c00080b2eac0072080044f00f2c880640805b87002dc0846a0828b970003648142080013908001f7016ae9002c25109000ba25996c002408091f900238c80a0080c93700021c806e08007570ebf7880f008007c3120958805209ec1c00d41dd22c001808023b10074248024080166f001334804c080026999f5348012599808002a1bbc64002002d57400122d33e000aca51de8008a084b50900003c804a10af60000418000137b4488801807df88035c04e55004bc0806f6100c158802e080022314e8e48072162798003c0809feb00030080269cda4400a60803833002a78801419a84000b410f198004c0800641020ac0801a080015b841da4801c,
  0x802ce1035d30811408c38e90000188168035298000e5f19a4000c0819c39000a64802a080065b013a9080d005bd1000d408056e700272882580827737000238802408018850b4070804c08164c3000b888032080580301ff94800407beac0038080555100836c81e00803ea100a9dc80fa080010d0174488008080a355000278802808a3bcd000018805a080305b00171c80c008006bb02759480420800089022290800e08029ab00061c80cc08020a111b45c804824566c00580801e0b02f96481e008000ad032d2480d807f98c000e0802d89000c10807c0800709008478801e1d0c9400060a275002d0423db00020080370301f4f0805a08117710000dc8028080052900f294800e081070f00241080460804e2b01178480e60801b370016e880403f1ea8005c030ca00046080217d001b6c8044080308500097c802a08001f328d13881d405dfd0010808154ab0032c0816008127fd000180804a05742400a20800095026368801e,
  0x80006d08001018ffc7d0026080976f0047c0803c08004bd7673a88052080085315518482840800acf289724820a080128f0128188018dc8d2800040802813003a5080960a3557f00000c800208050a1004420803a096b9400b00800ae507212481b4191e140116082016700176880c4136fb0001e080c51d00423c801e0802e330017288140065168003c113cc0006a08676550001a4800c080a90700375c8002678ad0001e0802c2300092c8010080025104ad6c8036a0b22800862dbc8c002a081cd41000b18801c0204300084ca7f88031e0948240254080022300a844809c11b80400540801e25005a2c80100810b5f0001a4801e080005308000df3cba1900080dafc800540e5f90008e01be340074d18454001c05bd64002052aa4400e8083104b000054816a0800445025a908004084a92900004880de080004f04464c8002080017f01b1788052074574008a080307d0079b08060,
  0x81500b000480800e04a21c003c08002a5589ec4802a07e35800ba039ae4002a080013308002390407f1002e08009fd1bb9048006081895b0000d8800847a5f8000c080348b0010c08030118e200030081b72d000280801c08082d501039880680801499034208800c08690d10000e080060800de510cbc480460800827289a8880960301ec005c08a7005000094805a08037a903fc7080100803517019470801e6d4604001a086dc750001608006081005d00017c804e05bbb800be08016bd00630c80e60850347000250809c08037d5012068804c0800199014be0801e0800101080048102ccf505c008074410004ac817e132cd80032080045d0e0b7c807e083a14d00057880180809497001678800608020ff002fe480040802a5500596480c2aa4e00000a0802ac508715c803e0800047080009d176831000a083e07700003c809008000651dd2348030097458300000c80120800761055a28804e0367140096186b1000140f4f180046c264cc00d8,
  0x800139329bd480082a36640016080003b0969c0802604664c00340800607004d7c8018080e1bb001e0c804208069e5002c28803206620c00580aab8c004802021402ba08011d146f04084020807c93001a5c8036080891b0029308064080018501741880500805f11001c88800a08009c70ff3e4800808000ef029644805e05ea28001408269f9000160801caafec8009c08022db0687308024080157f010d28805a08c7f5700002480ae0802ba3005bc8802a080009d0743c4808608069df01269880c608021a100ea4480520801ec5005418802c093313b00001080062d287c000408097b100921c802a9e5ae8000203ca84000a08013df0091b0800603bc9400060800d8104e79880d208000c1012c0c8006072678000e0806d730046848088080487900189c80ae08001e7a520a080320805d4701f0e481000800745005ba484320800cf10b1a38841a08012df06072c80360819d170003d8800202ce0c001e504cb8001c,
  0x1ce300072063a2c00149bf51c002208006df01c920804206e48400140925b4006c0805dd3027fbc80120804cfd000848802269d47c00320801fa50055308024081006f002558801e1c73d4006c0800773016754808e084564d000078800c08023830085808014080023b112e0880480f864800c408015650030c0802c0832da300044881cc08023bf00471080061936ec00089ac01c002202211000da9c31b4014a1663b8050a7baf840018080f69b000344824c0803b89000644800a06ff780014080156700305080100855939000150800c7bd15800200825dbd000458800a1871dc007e08008530104e8800608781c9000024804e0808f8d000de08014080074f00c938801c05cd000030080006d08001074a886100240801edd027978808ad1d084001a04fed0008e0807f33001374806c0801f9712fdec800c061a9400620545c000be080057711e0d48024,
  0x3be08001a08042e3003d6c8018502b74000a08000e5080028d09ea010014058dc800dc083abf7000060808a1251240020080035b0d9ccc803a08030fd000f78805408002230409b0800e080018d01fe2c802802a78c007e08259ab000738802c05ea90002a84a79c001888ae24008a066fb8002a51841400120802fab0069e08006037634002a080221b003e80809408071e10091088048197508017408002cf0c1860c170064a0000ee080059f02ed1c817c08004c1613abc8052080015d080020b02ef69004a02590c011e8090580002379f0c003c08014bd001fac8042080b993007d0880541aaf70001e021c34005a0800cf155a2a0801c086a807000078800c9652b000c008006a11bbb50800e99e80c01b0080bd670095248028023ba400300802e7f01a9c4803203e2c0009008000350570208052080b1070008048036080018d058b3081c2080df2b000f0c83ae,
  0x80287500061080061f333c00880802ff5000a1480ae0a033802361a8dbc04f663d440004a02845c0040080031301e0848002057c38002a08003e50344148076080a5cb001518802c0800de700d510800408011a540db68802a08006f700a1048050080002f1785a4800a08079cf0016808012085bfd30000fc802c033fc4000c080388f01cfdc80ee084880b00015080aa08900c000c080023b250ab48012082dac1000080804e080c5470003348012080102101b140800c08001250ac9b880043d2ba0004208094e70001a4800c0815a570009fc80441889a4006408007555be56482ac0809b9300035486985bc484002809cff5500000c801a3226a8000a1867ec004a080328d041300802808007c9065670802008001c90cf31080e208003e5ab78cc8032080490d016238801e2655ac002a08001339715d8802a32d43c0010080002905f94cc012a565a0002006f8600030080007f01cd808004,
  0x332604000208301fd0007b880240a0a50009a08002e70069fc802c1a86ac006a0443d0009c0800ddb14f2f8809e0c1b381000004834c080add100156c80c81c1d14015408003370072848260080448300097482bc35208c0008082f3a100016c80060a6bf490000088042a94c8c001208007e1002a50800a080021d49e504802010d1dc0004d0cfa4002409b2bc002c086792700002c805832b5e400660301c8001a0827b950001f480400801633006ef4803608020ed010308801a07a09c001808007b50207f48090086deaf0001e481de0800137080025f0c8b6900ea0c7af401b208001156b0600844e0804df900047480a4c3a3c4001201bfb800060d54040010082e64f0003cc8024081267100038480720801471058c2081440803c97001188801ed8ac440024080008b080088301c225001208583f700009080445e5da8002a08005e7040da4801e031ef8000a080214102d24c801a,
  0x8507b9000034801608000c50ef5b081e804640004f00808423000660802058ef20000a080385700153c8008080d8ad00040c803a088aba7000078801893a848005608000c502b4e4802a13434800341baef000120832b370002f480060801b2f007c80807e080470f003b1c804a080016746c97080ba080023303f5cc81dec690c000c608003cbb1c114800c081e8ad0004a480260816e73000190800408004fd06bda8802c0800b15002b9080180811171001340803406c94800080803e57000548801063f43800240800095024420806e9f1f6c00540801df9000d4c80100580a4006e080b105001c608046080c4910001d4842204ae10006a080155f007dac80e689f57000700800515031dd0800c092c22f00001882ee0605ac010208003a908003f50124f9007a08002ef008b3c801c08001af0160bc800e08010930b519080060801273001dec804e0c7e58001808115630009f8803a080045d0497dc806e08dab370000288016,
  0x2d584007623c23800c608045e30003e4804808009770056f4800208017e11d60388042112e74000621ffb8000a108fb400d20804a45018f0080620800665002434802a080e101002b88807e08006170033f481300a460402c60800083080020b0b69010028080116f000f30800e08016690ab35c8046080017b029118801e7f518c00207afd8c00942bc704001eb5873802e408463c10002e080a60800ac1004d64801a08008270ae2e0803603d834002419e934000a05f4d8000c08000290800557085e01001a080649f004bac80160804b250023a0805008047c3007d0080280800191080037301df1100d208001d308003b3035d55001e080037108e710805005acd000be0803b5f00d41c81b20805293036b308180dc96d0015606809c003aaf7bb000660a6f2c001402876c0016080f21d000330803c6d3f68002a08007d3015f6c80420e8440003e38e624001c140f640008,
  0x7cd10c000c085d1e50000fc800c080715f016a048056162830005e0800595015024801808bbaef000024802a032550003008004a92b7c70804a3a64740016080d1ff006b10805608005f3046b04807001e444004e2532a800c0080819d0005b880d208004c1035d9c80420a85a0005608016a91a79dc807e0800313046e388072080dfb700568c80400802b97000dbc80421bbeb0005ab4c1a4002c1cdf3c000c191a040016024600002008003470799c080040649c802fa022b3c005c08017d50abd9480601f2cf402f244452801d608060d90006c4816e83d8e00034080011901984880180800ae715028880120aa8c4b00000c802a094f50008c080f58d0005d8807e428344000a42a518005a50850c00180806c35016be480369d67e8001a080335f009a8482160f35c8000c1338a00004080007f023a48805408075fb00387081ee,
  0x800f7f05084c814a1de3a8007c0808c8f006c3081c8081210f00036080b0080008b025300802a081669f0016dc80580800e57020634808013f924000c8d6184006c080065b3839a48034080118300b9dc80180773dc00380800a9902d3d4804e088a5bf0000388004774960044a4bd50c001205cfb800380716f80012080074500e144805a080057704dfe08064378378000c5db580007813f950007e05add4001408003d700feec800a28c4b800140691900022070d1c000e58495000100c6bd0004e14f28c001a0812be300022080600802c93001660801e18e90c00c40fd76400e63420b000a208170530017a4817403aae40088082388d00099c80b608003fd01a9488048250df801f808c3d803f608016330d8ab4800a08f41800b429b50000060802add0005c480380312740042080184d051400800a,
  0x4bc96c00142f866c003c01e044002e0800083023f4080440802eeb04c8988016212afc003008017e9122b74806c043044001e080044506727881bc85fda001020a43c4005609824470000108006080799100092c810208099950021e0828c0807ca3000468804e08011810011f48002080312706bf48800a31fe9c001e9604f800e6080f87100364480d208128a1000d28819e18000111f7a04c0520803e09001ab8801e0800cfb12779480b60804c7300a360802802a4b000443f8068003008234430012c880840800d3f112ba080a208148c30000d4812c32098c006a10da9000900807439000b10804808064150003008006080110b0073148036437d48003855e53800340961ec900003080601b711000d20800df3284cdc8078030a2c01b0061a1c0050024dc4001e081b3fb00046080300800aed0061c0804c46ff9800e402a420001a0801253389b6c80d8,
  0x8000a36861d0801686d414005608068ed00af288030770ca800060848ec3000164808a08005e70d39e8807008006c5080089f003019001e628efc007804875c03f63eb4400108080770501a07080a808002ab0187e0804a16670c00061499c0005a080c8db000334803417952c002a08002cf08004ff00bbb1001a01c3f4000c9ae13c00240803edb001604802408004cf00d18480100800e6b3735fc80a4080045506c5bc80be080035503dfb080080800653004180804e06492400d6088dc1f00013880f0c6d968004a0801529181fc480b408001d309757480dc080061100b94c8086080005954d6788264080b9a7001570803a0c08f400aa0d16f80204080259f004a0080cc3327680010080151f001cc8801e08ecbc0018340734001e0801a21008ee080300803c5b01a7c0800e0800257035c5c80f0081196f00011c82c20800017080023bcae5410020091880000a0b799c000c03c17400cc,
  0x80009d2e8444803808031c7009614807c0801dc501b4ec801a080008315a130800a0807c4900021c803608003f100add080060800065080019121d0a5003c05337c0078d7ccc4003608b82cd000030801e08006cd0d061480a408017bf061ff4802a081c92d0012e8824c0800ffd08ca20805a9a33cc00ac0e5ac400e0080f06b00196c806a0800c9d1a25c0809620a95400300a3dac00a408043e7000fc480700809a2500b5148074080fb2d00058c804038b8fc01140801885000dd4818031f7ac00fe0801d690114808004060f4800442d63b0002ad28fb4003c0802e85009b54808208152630001208014080014b080026501d2a902040705b0032e08030fb02c49c809808005db00e5cc80069290780012080f7550006bc806a080033b548d60804e080041b02e6ec801a083dc55000170804c0813a030010c88038080849100228880be05eac4000e0802b31012cb081e46a207800fc080026b52deb080de0abc9c0032,
  0x8018490085c880fc08004696f1080804a080564d0002fc81e40a7bbc0002a2896000040a279800c80808aa30012b880040801c8d00498080061a1b4c0062080446504c3d080068d1834001008000e50cb60481aa0805d0b000870821c01baf80044489f7000221c30140002037b5800760803c7100291c800c1a8df400080801e2b002d748064953dfc000c0802f4d00360c8026053858016083d73800b002f87802643ba500005a0800dd300cc5c80b408108c700520c804c0303fc004a144dd800d02a66d8006208166e10001ac82286a73a402a6236e58000a0c048c000c080040f0099fc8018081844900066c812209db513000008800408337e10008d0809636afa4002a1cb8d0000e080147100f11c804e080068304a2a88016154f5c00060800755006ae0803c1800005cc79c8c068604958004008007cf35b9088006,
  0x27b368020808146b70001f881101cb698000408152030000c080241819f800240784b0001229283c00420805da9000b888036080395b001f148002080017f08007ed00da490030773f7800420801a93000914807c186cb4010a83190800764ce984001a080090502e7d880781d31f8027008009eb01856883d608066b9020b4480c20803cdd02c1f8800a08002c508003f50171cd002a2a80a000680803c97001850801808013ed002de08028080137b000bd0800c080427d01a568805a0f279c004808027af0962c4803c08fc7ed0000248066184e90004a01fe1c004208001d30136d880960801505105d84808208000df940c68803c424ad0005a0801d39033654811c0f674c00220800035080026507d9410026080044331be748034080570b030c5482a80803923000854805808016c3011c4c803208005bf003b38800a080259700ac448050080467b0044d482e208182890022d0806a089c49900005480440c6754002e,
  0x22a88002cbcd73000280804789023700801e080103f07e09c804408032b700293c800c0d1cb400ba0800af3655bd0803a8ba52c00023e61380090022c78009a080018d225e4c81740801d090131dc800e020ba00112081f59d0007748002bf2e08024c08013c3010ca080a6080675b0004148032b9407000182d1340005208000711ecb34800e080012505d6808046209fc40018a05cfc001e4a3dd8000c69a230007a1fe6bc010608024cb052b308326080146f00ae4c825608000ad3c6678800662859c002417387400080795bc0046080031301e648802006d1780028068da800ea08018d909b61c8044080a69300019c804c120d14003608025e102350881a6044b6c0010080aa4d002b5c803e3f8990003408a11fb000018800608002a5006b9480e60803d7300947080e808008f9001b6080020803fcd0043b4828e03ff800144,
  0xe73d400fc2277d4012c08029210147bc80760801639018cf080540801d69000948803c1db1d0005c08064c101b998809c0800b159cc16084800802b3f0cb3608114234ce80016aafb2c000c0801b05002ebc806c13d904002a0803a2700088880300822d77000078803c080689f000ff0800208009a91f0ba480166288c0004e0800119036bc48128081342900010c80a203cb9001180800e872e482080f8080c1cd000dd0806a11f40c006208003710ae158804208029690154fc8010080097101e81c804e0800bcf09d99880124d98740012080026b01afd080b602308c000c01bfdc0028028bb400782639f4001e16089000840802ce9024438801e1754dc002c0e9734000a08361150000608086080136700131c807008001af080022300ae0d0102571dd0048011ef50004a03db64003c08003a1006cf480900800679004964808408dd91d00002c805881bf040012,
  0x632558005e080026901e5c4801408016af000f4480240801ca500ff44801810000257a4adc805e08000bf03a0b0801a0800053080006552352d004846e7cc002a45bea800120800805014f8c80d04a984400e00800b11001a3c82fa080014b027340811e0801aff001b6c8018080293f007dc4816408000b32d6a7c808a31056800285823d8009208001512b8b54801805872c00040802e2d008bbc801ad399180028080025900640880b408111fd0002a081920805d410016bc80200805afb013144802a080151110ac088072023f44000a024a50005c03fd1800160894bcb0000fc8150824064037202adc8005005d0e800460800bcb04482c800e0800161080035f019c010012080085307f82c800a081a9ed00103880b60866bad00002c802427d09400ea080011b24b740801e29daf4003608005cb002f78800408625000840812371002bc8807814b8480026080803f00fbe48088080974300041480c8,
  0x1f0f400d6082242d0000c0800e08023f30d7984823e0801567003e28807408568570001c080520800c9159ed04805a08007e10025f88018083339b0008888014090a30005a0806c7d01933c803608121f700011080ac08016971b4338808a080a03300035482e80800b650032348062939d100090714e300060080722f009830800c08000e91f7ee88052080591b00114c80740829c53000064801c080044922debc80f20ce9f001a20f0bc402cc08059990006c4800633ae28000c08007ed52aab080340ca0c800780802a4f0667f880140651b000040800aed001d5880149f9a600016601044000208000c108000df0271d100300cc5b0001e08006d30295f4800a09984000180809cfd0092d0800e589e1c000408003550bb1c480568d9d40050208618a30000b48090080045500b154801e238aa000f60802eb7001914826a08005ad003c60818c0325f8001a08456e3000154801c08004a3026ab4801a,
  0x79044000c080494500c8dc80120801ca5001470802005a9b0000a0803071002db480200800b0301e1ac80dc080745d0002ac806624ab18066608008bd0095dc8174080138b089574809cd062cc00080800d0100743c802407588400240800c77001964801e08006b9009fb080040800be17aa2e8804e08013bb002fc480142323f4003408f618d000054802c0801fe100342480660c8c080052080052f00c4448026080024b007dc880aebe34ec00882c0b14000201bf38001e1d0144001208018ad0043a880780800503008908808a0806d7f00163c802e0c92880024080009d08000ef60009104ec0802a8300868880260ba1ec70000048048332d0400e8097acf100000c8038ddaa6c002a098af8000401d9a0002c044a28024408345b900018080c2083733300043c80120801b4f03ec3880280800665002508807a0809e2d0015c48160080004f080009718882d002401aacc00308e5f840020,
  0xbd8540072080031d045a18806007a4980016080b069002ea4800c0804dfb006d2c805c17d8bc003a08052ab030af880c008026c302fec880140903a1d000020802e8477040084080275f014574828808009f70ecacc805c0c55c23000004804e01ede801440d1810009a02be0c03da40455800a00800209080025f06fa3900ce0bb684004608001510120c080440800cbb001948801e08482750002848042080355102dcc8806409357000083731e000240800f7f34d5888004dc85d0003008008691403708084080164500ca9880200800b2d001828801c080136d024e10808a080061f115d6480620c4438001e20c11c04604579d4006605a69001344efb9800ba08025d904dd748132080130704b2308148023100001808002810218d0800226e34c00a84bfc2c00ac07896c00120800a6700ae008080320500000c0808c6f000608802a0801357003be48004,
  0x1ea80001a08008593045d4800a08019ab226bd88024080001708000c7261151002008047dd001ed0806a0596ac000208010395b2fe8800a103a4c000e022bf800c402ca60000208005935d4ba481020456c8005a0201340016348d38000208006790c214c805e080026b764838800c021a20002008001b10626e080b20463d401a6538c9000fc025cb804845effb001ee04a1f4002289f1f0000c0825079000168800c0800133087de0800801f81000400953941000030801403fed8000a293c340068094b56b00003480d608050fb001ea880a208b6717000024802c037e1c0036080023300b170802e0b8c14002008003d106cf348052bb257000485ce800002602050400281d4edc00627ff4e00030c64040002256079c003e085b80007c0802947003918813a646424017ec2875800fe,
  0x16aef800780800773013cc88092080289f004da480180be4d7300000480101185cc00183440dc002459ff7c006804963c01d8085f18300003c8036080007f03654080080cf070019053be9005066eecc400341ce24c0020080007f08000834c02f5002a055718000601a2ac001e0ff8c00022081ee1b0003b4802c084d4f50000ec800408000ad0c135c8026261b50000408f359b000018801e080650b005754801a0801253007468802a08003e50aabc4802a08006fb023990800a08298f70000cc802609430a100001080ac021af80078080172701d688801208037a900450c80ce4fcd48006603a2dc04ce6076600306027d7c001c080281b018b4c80303cc7ec0008ae800c0004043b54001408003b300c34c817408011c3002a04802208026150030f080180802b550059a08008080047f04f010802265a62400320ae65800d20802add05b0348022,
  0x803dc100595080060804a030050b4802808009f50053ac8018080da2900183c80060807a65005d48803c08000ef0800305017341003008000e9026b20800608007c9004aac801a0604a0003a080028308002cf0275650042033b88001a0800517004204812a0f5b2001a6080bde30053d4801c0278dc003e01d060003a26e194002c100002b149d74807e1a1868000ca94fc000400f0240000608080e70012fc803641cf280006339b7c00f0080ee090069b4806208001eb125df880160800d8100c0e4808007bbcc0064070164002035a46c018008004b10d3f9482da080383302ae70848808000fb015f2080100800013462300801e080409101d754803c08000e506426c8012086a18003c08000b511fd9080200ef6f000340800e8700b328801409adab100002080420817419000844802a0803a87010838800a0804bf103e3648008081396f000b74803408181430000b48002080366b0117f8808e0801169031e9c80ea,
  0x107e5c00241fba44001408196490000dc8016100000bb0457080b4080f0ad00175880240803b9f00b64080720803a150046a480d80800a31008b8c80c208035dd01d7c88010080118d0098b88024c5e740000e0808f59000e6c820808001cd1935e482f00231040166078ee8005008011ef036278800c08005290264d0801e02e504003601b718007608009c701df9480600803b1b00219c800c080009d0591b48014059eac003408002ab0149dc80d40803c5300088c807810e694001008003ad09531c80aaa035e800b8080041b006f78806c08060e9010e608044080959b000b18803c0800ab5009a6080160a7a24003808015650014ec80a2080760f004d808106080006b97ecfc81380802bf9000bac80080800d21434bcc808208bb900048101e20026607df9c028e0800af10042c8804e08004430dca3c80704ba914002a076cf8003c4dcdf0008016d990010e8e1c8400a2,
  0x80110b049644807e0801d7d016758801e0800d870026648018080153701143c80026e68d8007213876c007e81cb080046080008b080024b09b8d50002080097101a61880e80f3a3801523eac94019c06c39c00080811953002b04801608001610180c080360800757009f0c80840801d53000b04805408049e700423c8096022f08010806085801a60802c1700c134802208001d31e62b8801a09df94001608003b9007398805a6a45bc004e2ef248005c0800bcf03fe50802e1dbeb4003210b550000a0823b3f000174800e645700001c08006a301a298800e081b36b0000a4806c07b69400dc0800dcd101e44801ad403d800c41000053080e2080683c83f0013238342c01621fd7e801f6080153d002b5c8224ac5b8c01e602bca8002e080222b041e748068058ec4004205a2f8001c978780005408099d7000558806235c5dc0004,
  0x8553c1000270801a1d4ac4005e0808023012f008006105dbc008c080040f020df4801e08004eb02de2080463dfd1c000e057ad8001e0801e89001e04802a083af8006a0801b830878ac811a1309e0003c0808dd3006918807a08021850009d480364ce5680006386c5c001e0858ce700004080a862dd30001c073a2800c008003012495588002654bfc01680821233000254803a15f030000608005db003f3c807a080187100a55083700801a3f00cb70822808001e7080041b024241001404767800a008000b307234880600801b251274e8805c3fd360001c080197901bd3880a46fd660000c08053ab0080f8800a6c485400381591cc002a023e70002e1579d40056080163d005df88004bddce0000203eef400b804758c00720800d7980ba58805c02279001d408000df04fac8802a08009c701e3d481260803e3300288880cc7b51d00136,
  0x983e4100000c801e0805da3000990807a01ca5c001e0801591008840800a080004308003590abf550020080122b09e4d480940800d850123cc800c08020b90022a4818e080b1001a20e15c400060806b950009c0844a0800cbb0c3f9c8006080094f218ca08056158f0c005809f747300000c807a08000972f6ef0809a08012df0020dc81400807e050003148006080e1000820800c77001c8c802606d540001e088e81100004c8024358ce4007003ba2400200801ca3000ae4804e0802ccb053c00805208093550054b480663c327000c236d2bc000a0800095062f88800205b9b400482cc65c000a14ba700060080045d0062d08014081082f00072880180809f950018b880b403ca9000304f15f000fa0383c4002608020290018d080526d617c004e4eee50005c08001eb373ef8804e082302900019c81421c897805ac79dac00050080148d20a3e080ee0800923001a7c802a,
  0x807f39002a1c84a408010a5004124838808000e30800443037ca50038080b8270001c4802e08000f10800223037909001808022e5002ce8806e01acbc004c084354005ac40f20003c080431f00ba78806c0800047080048b0b8771003c19a358000808019c716d6188018036458000408002e301a7f0804209896400080b2bac008e69a4a000380800101089cb0800a05d78c0012a9e0d8011c022940001e0800a57008ce4801e06de88007601a43c000e3683c0002e080016f390f6c8078025fbc00620b51b000dc508428062614d104002e0a11900038088892500002080460800cb3967194800e0239f80006c4bdf400040800955ca85ac805c4a8b34001e0c71500028080395b00f960801e093bac004a0801bd90ccc10807e080390100a3ac80180bdacc00100807d8f00030c80c0252b4c0020026c2c0120369074004c,
  0x11a4e000200802c0900382080483f2c5000b20801b2302726480600f55d40108972e3400e6080ab000942fa918004e0800b5102a7a48032ddf1280064080046301a6a080d206cd5c000e22b92000961185ec012a08011c5000d20802c082a4850000f880106060a8002a080356f005f9480020de310003c15d6b802ec080015d097200825413bdb80024025730008a15d96c004e0810a410003208076378eac003c08011fb06356480180801ddb001efc8368081ec550016c480060801319050e10805208046e50005c48008b7488c003a0918f09000018808497be400068046670006a08000fb087c6c80022ff638001c080511702d1e080200800cb3393b60801c0413e8006e0800907004b8c805e08011c3006930803c080587b009c488024069e1000120801d99017664802a081895f00034880841b6b70001408002e30e75d880c6,
  0x8005c9752478801a0802a13009904800a08045ef01272080120808465006bf4850a01a418016a08000df01a0d4800a08003b94ba800800e081cd830002b4801e1a02a800164f403400200806a9100e1ec80700d6f2c00e40803e570095f48002080163901255080ea080143b018c4c800c083c5c0022177420000e08018d9080a2c802a08007cd09a7908012111a540046080035baa724080ec08009ef0021888064d18c20015c0808bbb0013f881980c55f8004a05fd4c003c08003fd0c57f4801005e9d4012608055fd003540810a08003d101f93c822e0824dcd00007080ba08001b10142248024085a89500006481560829a0d000158801c07a850000c0800727029e9880080f7c8800040805003002a00803674523c000e05a63800160802a65001b848050081736f000c8c81900800f5b006294801208000a308000a7719c590116080060d006ff4832aa9a308000405286000540801a05029cb8800c,
  0x800593003750800e08117a900020c807c0803afd0382bc82ae080568d002d8080101abda0008673e01400248a33c40120080017f08005a700dc5500060598c0004208000c52a763c80043d71b4001808062830239f4802a08020a100f2d080a87a5c20000c08002c5080040900e9e9008408002592e3a40828a08029e300c2d4817a0223a80160080058101f038809c0800049090b40800e080010f9a502c80ca0800cf12942108006c06e94003c080277303a2b4802c0a1eac001830bd2c005e08068ff00eb088014087530d000020801e0801c7316205c83de043c58000602b2a400160809d61003b10804a08004cdcf278c8010080051b556914806666f3900012051504004a08001d3022cd8801c0800029080002f228001007a08006df2242ac816808151630020d4804c084e80b00003c8020080185501bdcc80060800593166eb8807008c42b9000078802a2e5744005a0aad300080080033b0068b080402e4d300144,
  0x89ee6300001c8030037904000a080149f007650804e08000a308190c80201c778c002e3c8e3800480800fb5002328801208068e10089ac8068663394001e038e8800460498b401400813b8900375480460bf0a00026080020b007e2c80a803ba8c01ba080725501a8b081080806745001c8082e80801d5300ba30806622f164008c0801b59005a648046082d5bd0003c0808c17ad18000408000111517a0801a08054fd0038a480660bc4e0002e58eccc00a208000290589808020395b40000c54ed98006a081ed8d000c6c810408007c906c4e4803001f06c003c023e540022086835900003080de080065b00a4ac806e0317f8008a03d304000608015c118bb8880240829f57000a10802803a620002c0800d8d55191881c26a736c039a080002b0926d0803008003e5b789d08006080021d107274801a0ddbd0005e080012546f83c80260800dc900cce8801c,
  0x80b2a90006f482b008013df09792c806802974c000c082089f000fd4809c218c84000c1017ac00467649e800500800827004408803a080363700137480364771080054080025901737080560800a7b257954806a7ab4d002640803e630004c880b43da34001100800593007420802e1114440020081357d002ccc801608147790007c8800e0806b5f00091c80060b6630007608018e504f92c815006acbc04b003153c003e2d06680004080022d007ec0801e0800ed100435c802c82d654000c1b13cc001e080078b0038188052057aa4001a08018b300110080100804f190026a0801e9529ec002601c16800a21927cc02ec08016f9001974806609915000309d9a1000921700e400720821187001208801619b294003c5a147c005a0800aab0023d080140801a7d04d6a88592029bbc00200800821001c9c80300804fcf02a9048090,
  0x8002650800557005cd5020e081e2870018d8803208000e5034abc803c01b2ec001e082f3ab000aa0805e0c3354008c080d211000c74806a08029050c4ba880200813e77000ce880060800a6334ef8c80280816e7300015c80d208018ad002c58806004f758004e08032ad0833f4818c080003b16e7ec801a0800e09001430807612b97c0084037524000819dce4006002dae400164441200342a09cbc016e0800293005a00812e091844100001c80600806dc30037fc8048343eec00d6336498006c17f2b00038097fa000ba594f44002202f868007a080010708002b30c3dfd003002a6bc001e0802597000968803c111da000060809505000a9480b20800503331fb080600801cb7073cb0805621f4f40060080413f0006a4818408266f30000fc80aa08083cb00578880640801915008820801e2bf404000cb820540080089e9e100003480a608006a10027c080c2b6db7400c0,
  0x15bb8c0092080052f0030d081740d158804a408015292dbb60801008266d10000c08018080238312cb10802a08033cb031ac48078080010d016cec8014080011b01d98480780800a3d6e5fdc82160800dd306bee88036141dfc00041decbc000208020630a2ef08004080112d09d458800c21b9700044085ea9f000098801618810c00f04996d400662e7b50001a0844f09000134801e080078d00f2e080100802a5f0c8700801e08133cd0002c4806808037df01220c805210000c5016170812e0800683003b3c801608001df18ab48812603e2a401fa08001e71161288058077b08014a080e6bd0005ac839002cba4005408007b5005e2c803e0808159004100805a01a9140028080065b027ccc80fc0e208c0038025e8c001e0842467000068803c08023d5001d2080180d08b0002a080078b01d59480045a135c002c4c91fc001e080540d00d540808a08094970007e4801e08027c5000cd080ae,
  0xab2cd0007e082677900008480aa42ab40001c0801aab0984d8801408162d10001a0801008006470a74c0802008003290a208080640800e7d002b98805008053830254188018080017508003cb03a239001e08018ad061c7c802e080269f007e908050086277f000050802a08010f118e404802e1b6000002c080b443000218802a01a204007854092c000408000290aad54806e045c800048080fe1d000eb0801e240ff400180e3a1400c60c1ee8001c0802a7300294080a808016f70c75f0802c080986f0015e8811a06704c052c1cc2cc01100dfebc01300935ac002c0809e33000db480220805a110207308026044b9c004008018eb0faa0480061a461800200801f990038c8801c21c1e0002c0802f570262d880944fe120000608014b1194ab4802a0201c0000201b254004601d73000560cc632b000004801848976401240800aed0074948062059068000a,
  0x803b3900051480ee01fa8800380ad61800dc0bbf50009215c49400305bf0ac00240b80b810000048046134dd80078303ee8007408004bd183800803609a3fd100001c805408c10b500001c8070080000d22e53481d408056f300b8a4803608061910081a8807e08703f300006c863c08000df08d92480081b6224003a080002b120c008026055ccc0040089521b000024801a0800d8700b50080160e649c003e927d58003a080993b00288c800e08770d5000088803009f533b000008801e01b0a400240818c1700028c8018080038b05f9e4804208000890b8250802a081ecb300079480b8080568f01f8fc803808001f7011abc80128b2f9800461a885400ec080d89100536c8040080032b015d5c809c080003b05223c800e8abea0000c08094450110a8800a0804c0d03ba9c80680d2dcc0046396af801ee08015cd042b8c805e08000e5080059302a481065a0a29b4001a701f180004,
  0x1d4e5404bc0803f650144ac80580c153c000602e1b80018080df870077588050080136704a9d880160802acd08be548036395160002c01e598007804d03800880816f930001c88042247fbc004e0800aed067e48807e0a290c007a08025e1055f2880b8068d7801b60800c6100d4348012080132d004d58803c08496810003c0800e0805f0900bbc4801e08101a5001d9880060801aff1388b4803008031f700776c804c084aba3000264800e05e4a800104bf648001a1a8bdc000a0e7720005a03a9bc013e08002831e4e3080a42c90a8001e08aa43500002c84a8080050b00d44c8006080025900c99081680e0880009801e0d0013808b0e430000208018032d50005e0457ec005c03e9d400a8080041902e5dc80309057f400160802a4f000ae0803008000a31d2e008012aeccb4000c0c6444000c0962f4003c03daac0080,
  0x33929c0022021e28003808004a31b23d8800a01c7c4009c09b7e400480802eb700087c8080021f5c00a808023030009ac800a0f7428004808095ad000258800c4c0bf000080851f410002808040083d62d0003008008081d20f00047080e4080002f08001cf05b6a903960800dc75e07b480ca080122303e14880267eb9bc002808013af001074802c0ba7e4007608002950071e88032080036dc38354801c120a2c0090082ab51000204807808000250e7dd4834e0b0c40001eaf3c2c000201a900006c09e4b80018080370700ab28805873bf1800080272f800700801e4f008778815e090de4003408002691196f4803e9cf788006a080264b001a7c8008d53d64002e3238f8001408006df2628b08006080025912613c8034024984000c22ddcc0032080064d002b60805409bd08002405f29001a4080028d171148816e08002f9008c8c8048,
  0x8477970002f480500800c9d0f18dc8024089377f00005c80a80804b6d00d8c4810c08086d1002724803c0b070c00125a10080002080017f0247ac80949ba96c007e6e547003d80a8540028a021e140016080103d010680800c04276800aa08ac37b00001c8030080727f000eec800471c4cc0062080110b0052b8802e7ba734000c0800cf192eadc800e0801d3f035e7880ba0227a40004117abc003808405b900006480160802f750357c0800cd0ae3800b44998c0002c6696b8000c0802231002ad0810c084e60d00022880686652b8005a082ccb1000274801039fc3c00ba0800cb911b32081ac189ec805100806e950005d880be080022d00a8cc804aa29bc800160802359039b7c802408036f70031ec801e100013d346db8801270b324003e081a96b0006688136080015d6f0a2c806208b2b89000068802a080d9eb0004c4802a5359f00060661a900042,
  0x8019811d9f448036081ad31001c0080600809b59002cc0837e084294d0000f4802e1dd4c8002c4676b000f026e3d0002209acc9500000c80300804be9014c1c800c6c3d2c002a03b3a000060804b770005dc800c09fd16d00000c806e080a9a3002f20800a88b534005a08000351178b8801e538524006e04cc4000e202b2fc001808002b300848480020800d8539d4a8801e08588890000748088080a3310015cc8078080066502178c802c088227700004c80f4080399b01362c801a0804b65000c98801c551b20002408000c1021648802407623000fe12aeec010004b27c01fa080d2a3001360848009778b3000020804eafabf400ac91566c000c01a19c005a03c7e0004208e044002a0800af1924cd8803c08577870001b0806c08000830b6b988018080008902491880260a460c0034028d94001a0800035080052f081e21000c0676b8004c01a9700096,
  0x80444b008e8480124c8290004605472c0068a4963c005a080dd5f004c0080240808335009da8801e74539c003c03f584008208007cd00960080262f97dc009a08077cf003a808050038260004645c5dc0134080099b00ad0c80220433f8002c08021c70178f0802830000036ccc00802c03ba9800a0080034700da28807e01b6cc00327f7b580040080146b0022c886864f2cc4007608001e700b6d0802c8fd268006a082f9e900012c802650ba98007c2020200050080045d015f80803c100020900b94880060fbad400ca0800859001ba8800c0801fa5088c50802408001b10156188078058ff8004808001512d90d8804408007e1c90700802a01dfec001e08000a70d381080301f9310003408018eb006d388080080188f000c8880100804a39018f488008088c00b00003880dc0acd4001200800551007080815e38075c01b0080636700110c80fc,
  0x80a135006228809208185f5000b8481fe08090070001a8820e0800acf01aff4805a080074b00fac880fc0800bcf00792080d408121db004648825c0801543010bc0800625b504001a08002cf2cec00800c0805855004c28807008021f1001a888080210008009608003130e1e148028080259300d3d4800c08001c17387448012080d01f000bd0803e08018710079ac808203c7b00062914a1c00841dfbcc0088080011502b05c803c81d1ac0036080252700ce10803c0807e2b0001c8802c080518f00664080f636a75c0448c7fa4c00140802a650629e4801601c290006202f1d400520806467005fe882ae0803e770094e480bac240c800220eb0d4003e08128d50031d88054081c0d5001b5080a6084226900003c803208008ef02cf60800a0801aab0c55bc800e8f45f00004772788004a0804c8d00f7f480341079c400120800053080016189aa9900300801db70048a880e42a5ca0052e0801d990bfcdc8008,
  0x3861c0068618df400c408d025300003c805c6ccb44001002fe7400482b302c0012b50bf000022a5fe4001232b118005e06090c001a08067ab0013b8802217489400d2088eac30000908048080032975480080440800c95026d38801c080015d02bd40804808002e300d710801e08120790010bc816a082a8b70001a080f00801b230013408018433250012c21885804bc08003130328c081fe055fdc001e3582e800160af8b4004e148d40000c0800185080037304d1d90006343cec005a0802afb00b8f880a215e1540030080978700a5cc803608173e30005e8801a047aec002e080c473002f88801203c8c400c0080028704eaec8008094db0900002c80581a034c00020800c310178608016c1d27400380800b3f03f4e480040483fc0014080047f73aabc805e063f780054093697f0000308042080007f05e2e4804a0802225005ea88088,
  0x81e6d90008ec803608026b301aed880229fd05c0038067f4c002402c87c00720801e1306be7880c408008ef628a70803c070f6800503e691800c6b9561c004c0806b27000264822a0801aad0375808052080b7a9000234804e0a8240000808000950401f080ac08768e300013880320431a4000608007570209788016080006108002ab17f55d001e106800000e8e5974005e03bfb8045c15cf30015c51a3f80024040710003e06d81c00b2049bf0008c0fd61800047ac550005c0802c810009c880281e496800b00801733004a38800a08005fb023fdc8050080013d04987c80160880f80002080bfe30003dc8012080759100110080840402f80004080427d027a508014080050908ada88054141ca00048080cdd900643080960812d6f002d74820e080319f03892881880b0a7a100000884d8238698001e8d02040062265a98000a,
  0x800d4f0620c0807c08020a1002c5880443775400028030510009e081aac500049c8048080511100d24480060863daf0001588010082f4eb000498801208001c10098f4803208006ad0cb0f0801c080010d01ed9880480815dfd0015a8806e521ac4007e17497001a404b6f801740800eb100c620814a8bfe5c0282081ac2900033880ba0800fad0a9bc481ce080016771e9b8804811b0b800284ec5b8003c0865cb30000608006083ddf900060c803209106350000108006087bbdb00002c8058c0b04c00120801f9100843080180a63e0006008000c507bde08030080010d08006c501410100600800305080069d0075c1001e0804603003024803008015250105fc800c080271900264c803c080056504089c805408030ef05718c82c02f774c005219c608009c080add10051908008b11d0000a60800ae7002a2480a408003ad02b9cc805e15d23000da08001f30161fc80300212ec04080225ec0022360af80032,
  0x802a6d001c5080a208009e3009bdc808c0800097080023b04e4e5003a0800167023580802a08022630012fc809608009a301e000802c0829daf0003b8806c055ed000060877b1f00007c839a080c7e1000690808c1be518025208016ed0013e4801208043b5034310800619210400040805209001e548062025f58004006616800540803d210425d08050081514f002c5081960803ea100d4dc80540800259037fa480060805c0f001410813408229c90003f8806a0a00d4000e038a28004c080013d00b4c080aa080280709a2c4804639be20002a08001cf08da2c808c08027a7005cbc802808000712b2b04802c2b6d8400b40beb3df000004802e080b1a9000ca880302b74a80158dcb7a8027402c01000a40855543000188803a02e38c020008027c1089be4802215a7100032080038fccf20c80783e097400d208008f90251a880be080588d006a7480d20417d8000c036060001e080d0850003848032,
  0x8052b10015308126080af7500107483f80805363000ae480a60800a8b020508801808653ef0001f880121b5c1c00240804937002c94801e08006b902847080920801231010ae480040885b4d00002484d401b564001a04b5c8000c0823a9d0000b080164e9204000e0848bb3000088800c3dad10000ccdce98003c0819dab000340800614b8ac00240804d6b00edec80768bd400004e0801543018e34800e082349d000278804c080013d08003a9018511000808090c1000ca0803608017f5000bfc831ece5fb801b0080150b1cf4c880460fadf40014081ab430001b480a0081d86d0000e480980800c2f00394c81a801a10c00720802011002340808a0260ac00666cbbe001025029a4002c08381950000a4803c96961c001008007bb0fb96480321bfb48004e5ec3f4005a089c7030000b8807c0d4c4000241687980060080017508001bb023179017a0818d75000a5c80322498e00088,
  0x8034a50006b48074080048100698c802a080191500ab8080120ae9d4003401debc000608006170034688024080160f183ae08018092010002c0b4db800d2080045500b4448010278664000c080dda10003fc802a0a1c58000608000e306f8dc80c06bd6cc00b4085db5d0000b4803e292a78001c080022d03bc40800c3dd6e8002a080813b00bed480b4598b24004203b9e8003e080039708004c700c93501a208001b7020328816a11491c002e080069d69cf78807450c9b001f20800b3f8725648156c55480007808011d7000cb080360805b9700028c80041ac7540002080135d014c6880420809085000604803a08000c5080041b014521004216c584001e30d6e0002c080042500a298800a0505a400140528f40040091bb4001a088ddeb00009880249ff73000460800823023ea4803606b4d80078023238002a3d3bb4002a080004303e6408048,
  0x801a510240e081440fcfc8000a085028d0000548036080bcf3000378800605a33c000e082ed1d000350802259a5ac002a4cd0b80068024358005ebf7f6c01fa0826f6500050880b8080243d0fb9b881ac0801de1038b3084f608044a100128480200800977001de4804808009f703234480280470340086080315d0144e8802237724400660800e7d006ee880360800ef900132c802a05af78005c0812f2b000fd080247a2ca8002e8477c4002608009a90040c0801e0800d3f25f2dc802a082ab45000110804e0807121000b5c800a4b7c80002608006fb2c0ac48028063f9c00a81d05bc0042082e97500075080380e416000122e95ec00720684b8001e084877300041c8060080163302a51481ce0800853056e0085a00f35c000ac01c308006c080002f08001152c52910020092448f000010800c0812eb1000358801c080160900c000801a08330a70000c48022080052f06cc188066,
  0x810d81000130800a0800a13332f0480500cbdb8500000481060bf13000182e0ec00078080521f000f30802c085db170000688006080063d00be9c80760800de50046808038082247b000970800408024670c81d8801a0baa84002814f37c00c0c1c62c00320810e89000460842c0801849002c488240080ba7d0008088028269a180054080817d002910800c77c838003c080274d0021c0804e08433330000548054029e5c0006092bb00020080df5b00235080122ad954000a080c6410019f8800606585c006c0b8af4000208566fb00007080b83ab5a0004a0cd8fcf0000048084446aa400302863e4000a031f500006039c84015808314db000364810c08061c9000c6c8264080016147eb84801a0807f79005d40819612549c026c0800bdd001a5c8004081231f0018e4805c080035f00d73c805a086e4730000288018080009702525880040803023019170801a7c5ecc007e,
  0x801867012b9c804808166bd00032c801c080092f19ec548156081bee7001c0882540829f2f0000708070099cf0000c5a0408004408002091fbad080160837567000084810a0800e7d0014b081741e15b8001e080267b09a9848106082ab0b000660818e0970675000014803a0847b01000210800622e414005408084af00405c800e2f1f80003c1e57980006106b4400fa0801b41099168800e025ed40042080753d004ef880222c08d4005008002830ed71c801033f4ec000c08c6dc900003c80120800a81006a38800e0bb63c002805808c0042398058002a08148af000b7c80180801e4d0fe25c800601d4480020085f21b0001e880280800133176898806c080006105d840800c06883801d60c1e14002454a34c005408808cf00001c807e08000bf0800151267b3103c6c517e4037803472c0028034d34002a0800115019e9080600b1f3000123b376c006e,
  0x802e1901a784802a080019909b868806e17d5bc001608002c505b4408008080016702b370805accb5c400ba080008908645883ba08030c701c5dc800c09cc140088080aee900648c8012080f409002178800c378750000e047ca400240b86dc0066081929b000d00800a1875fc002404314c00068f85a8001205381400060818b8002008000e913fe98805e08006659eed1c804e055fb000f22a26d4011802a39c013a08008ad811928837204b014007c03606c02fcad9b240006063838001808005d1170a28801e027cd400040804681000e7c801213a1f000c60804b8501628480200c371c00ac0242dc000605a2a000020817f5f000dac802808003a909e9948048085fd370000fc809e08000ef015680803405cd18000c08c400003015486000445151f8007c05bb60001202db4c0008,
  0x8002ef080043f00f00d00302c69040002081dc5d000f98802e0ec874003c080050b02880c805a08000bf0376e080120800373b9916c802a01c908005a0836fef0000b4806c08000fb63bff4800616db500014063fc8029a080fc9700067c8372080457f000c70807e080080f1061ec81f60800f310048a8815208001f3009184800a048c30000e22232c008e3a73b800ea084a99b0000e4802408a6e470000848006565b30002a080016708001a3134dfd0024273c6c00360800f29041718800808039bb001798800c098960004c080040714e15880240800a13037080800eb1a5dc001608002870d88888026082035d00021480180873e5300010c80dc08004fd22a70c80d2080c9bf001620827c7dddf80036081d6db0001448080775a9c0054080dcb500014c8012280bd0002a0802285027a6480b40800d134408c480462a65b80042080240500639c808015904c04bc08147070002e4800a080003d0800283143959001e,
  0x8089510009ec81380803bcb01da9485380800a39008bbc81220804903012710800c0467a8003008836bf0000f8800c08001992be940806c08029d7000ab8805e614b740012476e68000c01f110002a0c6a74001e9bf8e0003c0806a37005178808a1842e4000c1a930400142cbc7c00180808f8300020c80de02ab98002a08023a700274480a007151400840e91fc000656c700002a099b6400260b1760000402cd180056082f62d00026c800c051a94000c08003d1039e6c802808001df4e67bc805a08005db002ad881fe0800cb9477bf4836208007d30060b880c638cd34002e080009d019bf08044286028003a0806dcf0085d480b6080253d0aadf881b024bfc800ee08005cf00381c805602cc8000160800049237d14802c4984fc003c080828100097c800a0611d0004403b1b800061b6e3c0018064fc40070,
  0x2103e00016080016f1770e480022172b0002e08017d5000a14800c08f6f7f00005480380801877000b0c800a0f4d88005008673690000888016082d9050001a48036084703f0000c0803c0ef5c8001e08025ab085314800809e054002408000b50800185045995002a10002b30614e08052080144526b4dc8048099a4400780801f5103446480120800295006138801a3b338400de08001af0cc308805e080014b080026b01bfcd002c7ffde402da02c2200150080016f0510c0819a72b6d4004c0b688c0054080031302e974803009ed68700000c80c608021b500096081ec08009ad0949688060080317300e3e88050037ee800180810a71001cd8805a080022d00d48c804e0800f0d006248801e7caaec008e09b490013e08003fd1e5ab4809608001010201488032c6256400040507b4001a080b735000938801ed5497c004e08008830046d08036080050302a994801208064db00bc2080524c40040044,
  0x8d1b900158080091d048e008054080b579000158800a0843e7f00044480020800821006ec0809608225c001c02fdcc004845f60c0014080020b02ed5c802e0805dad0032288026080055711ba8c800a737d4800180800fd100feb880126426fc0048080006108001670db48d06060800dd300229880380800dfd41043880ae086b12900004c80f610874001ce3a594c002403159400640a4c64002a080052f00bf4080440802b8d04a248804608015b501376480362247c00024090c78004a08013c30019fc804e08c40d3000028802217184c001408001f301e93480103a97c400500800c73008a5c8034080402500093c800608013f3003618801808014b7000e58800203a70c009c08072cb00033480b2080245f001ff880d4080004908000e507e771057c040c4802a608004c1019664816e0364d000106945900006025c7400309ae32400480800059080006d679f45005406eae40056,
  0x9e9ac00bc08d1bf100002c80940802659001194806e080092b1a9168802a08001f7016b4480420496d00022080374501f674810408003f100a214813c43eb0400200ca24c001c4adf84006811e87c001e05b408002433ff800004c64728002008010732399c8803c0801b910803c0805408001cf3399f8802a09f92f700001480760800139113e0880d4080c9d9004510805220241c001e080010f080075700e0d10128080033b01dc0080540825c430006c882f40801a930082d0803408007c300430880141e5d2000164d5f74001228875000181cdb2000800801d7d003be08078080238308c950808215e03400aa191618004608a762900009c800c080edd9001e9c80128ad290005634874c00041538ac000c2d9bf4003808007cd012df4806c01b9c402fa0800761022b288076cdc20c002a050d4800e44e48c000b6184a0c0112,
  0x801f9d00076c804608001330800283033cc1003208016b51c6b148070248b2c00e4062d54000808006bb0080e4801018219c0038080483d00350c800a0afc800026047bfc0034080103d0dafac8026080010d02f680803c080022d08003a9012f2900b80ab9a80002103e4c01a20801e4d003450800217930c007c44403c00ea0ea48002f410ed3801ec08001a53ad04080cc03c3a8000e0e1d3c00ae0817d2900025080421039cc002a080016f774bd88016087ef40062085e4710000288046100001d592a7c80324ee6480064080044f013290803c04918800bc094c40001e180724000a27c390008608003e500de6480340800d210e20ec8014080143b114aac8054080013310555c802408146a10028cc8132080062b037000817e97e75c0066080022d08002bd0188e900da8b4824008a0caa3004300812779000270808a08a12810000b480b40ac38c0018,
  0x80063d00877c80640963b2f00000c802001ab84009c0800139080050300b98d003608006b90024e8801e0e035c00361d8f40001608005b3007b848030080026509fd5c802a080019908001c112dc21000c0809c01000b28802a0800fa1016fd480360812b69000468801a0806d0f0068a481120803bcb000b1081ce0257c40270081684000e0800c11006688801e0296b4003cb7b62c000608018d10062f8805e107d2400545dd584006e407b78000ac5793c033c1f3d94000841c9b40024080029300901c806a0800a63024ae08044026ee800040800fad068c10806c57c858000293050c0024093504d00002c80240811d350017bc80b80c9c54000e01ec28000c0628c00030d18be0001c08ba7fd000078805c352790003037c3f00058080004708003b304d16100c008008690157208030036300011008000df315920828e026464027a40a8500002,
  0x80046300dc1480120320b8002401ad3000140688480090080009d18dd9880100803c97000798807e080136d166d04802c080c13700032c804c0d8c0c005c080083f001f9c80280549cc001a58fe40001e08bbb1f00003480520800f29123ae08026038174002408023530009f48058080220f02ef748008023014001e0800059137950803c22aee800a8027b3800600e60480012080033503ddd4806c07d0b40118080b2010006cc82100800529081d14807e0802485018000802c1b5608000608004c10058c4805a08020fb0054f880a6c85cbc01260802273056970800e0e2a84004c05ddbc052e05f640001417a4a8001603ec7c001408e5a4004608010030034988002080268f00124c80600806c77000244802a0809b510003e0801e0800e6b00c77c80060423c8003cb1ff2000402de0a000240801b05007218800c8185800476,
  0x8031c3001054800401cf14003808035dd00049c804e080004908001cf37d6e1001808040a300b3f0808eddd32400ae080020b01cc98804297f38c008c08130450002148006080010d657e30801602bb3c0062080016f02f4e080180990100058072300007e03eb140006080262900181880080808cb10068c8803a080d855001b6c801808221e900008480300801fbb180714807a19543000c40d29d8007a1893bc05500800d1358af7c832c080ec5d00011c8004068064002406deb40024080303b0a7cc480180804e3d000d74800e08000a3080010d0308c9005e04d03400321a4a18007016111800080b20a47000008801c089732d0000f080980ebea00012145e74002a0800017080006dbd081900485232680018100001d97ff48803c082a88d0000d0805e04bb640002080181d0d0550807208011d7037cb4800a08033ad0006a8803c0807c310051c0809804f6f0023e080198102ed1c872c,
  0x8000e3037430808811a66000181a5e90003208018eb0c7e04802e080728f000270800c08018b904d6e8800c157380001a0803a6d03ff14803c43a4dc0060182014000a080006d02280084ec01ac28004aa1d5d4002e0811435001368802c081d75f0003a0801808002c5006250800a05369400245df744007a080c719000be080be534e04002c08191710000ac801008002d7b2488c80120800257831f78801e6e66040054080247d001b54806e080be15000ec880ca3e8b9c005403c4bc01382d191400261c62d000420809301001c9c8018045154001008008cb017d6c813a1ad478003c08219bb000070801e27a8340048080059f002e048018bdc6f4006061ea5400d2080010f0800137088e51044a08095e90021f480286f3f0c00aa51b138002abcbdbc003a082f8310003308006039ffc00aa52a510003a0323dc0134,
  0x891dbd000054802a08001df007cb0800c080f2b30010388006080dfc70001ec80381a24a4001008004d5009eac800c080098f3a9a64800c080088300d314800e1eab70001608036350015cc80c6080052f006b2880ba0801fa5004c8c838c2f04d4010008117ad002ed4802a1eb47800f802c108006018a0580010080b4bf000348801e1bba0c00480802d61003c9c80bc02e3c400961669a800a00800347048fa880861584dc00880236f4001e844a40001808579890001508054019e18009c03687000324561ac0022081573d000408801a08004490a5814802808003ad09dd1c80120800bcb02a9608002080060d05b2a4807e080078d04772082fa0ee90c0412080232901e97880f80b5f2f700000880602e65c800160800a7f66993c80260b4160000c080017f02c308800c19fb70002e31311c009607576800ae080378d0016ec800c08007c30072848062,
  0x8ad9150000348040051d5c006e08008ad01d050801c01ff68003209d63400360321c80012080169f004cac804c95619c0018080091d05f09480a835d66c006608d660002408000df8cf148813a028c240088080009702931c800c2c301c0264085830100017484860800ac1777018805a0800dff0038f4815c0803a630005f4802008001b1718004802a0d65c800060850b6f00004c80060768100010034e90000c095b683000018800808082c700782880120436b4002e02bd880014080224f01492080120803dbb04d77c803c7de6f4001008101330054cc805cb76fc4005e2f667003140800425049298807e29b52c017e0802f83027c90804a0b973390000048042080006d0948b8800c0a71a0004808007b512e3b08180031430003608069b500fc4c81981d437c010208010f100151080ac3a0278004e080652100141c803208004e11688c8800a,
  0x600280000a2e12d4000e0802e85000a9080940802b99017868801408009f5029e00801808063d9003d3080760801f85154b84800608fad5d000048804ab1ba94004c1e3744001a2d23480022080029307c73480c008018c100236480120800f9501311080840844d43000078806ec7d56c025c43674c017a080341900180080b613636403b2080021d0159f080a208000c5080014b0fc9fd00a20800dfd00739880680af96a5000008807e01bcac00360800251014630802809dfe0002a08001cd0a38cc807230b8c80026080629b007bc4801e0800c830347208030462800001202b39c00180247e400060dc7e000040854f950000d8802a12324c0008080076d014ccc80120202100036080195108d0d4809a0880bdf00003080c813b76007720813a3f0009e480500d90fc009008018d702ec54802408002570173d4801c080033b0ca9ec803008002e7321c848002173cf80006,
  0x80010f0b09b88006080029308003730059c50002561cf800e408010f304303080b408005bf050398802a8584240010080118100c0548002080042700e470800c0b6e2800480a94961000008803c15d07000be02b884009c0800067080006d38796d00624a9d98002208007c90340a4803e0800185cd22f88024080b0e1002e9080580800443085b00823c081858100011884d20d3074003201f28001ae081c4950000cc8086043da8000c08001330e7400804008005cf2bd28080140800a67050428802216c50c000c1fbd14003c9f20f400fc083c66100006c803206ea580006086d77b00002c800a080097104ddd8803615bf4c005622459000180801e3d0011c080124f2b44000c08000710271f4800a08012710b4ab0805c0804b3b004618809408003f5007830833e06983c057a08001f70aa8e0813a0802c7706f35c8016080003d082c80800c0800a490033488012080bef300012c805008027b3011c248012,
  0x7f294001203eea0000a02415c005a2a5ec8007e1897d4004808006410058d4806c6371ac000e0783580012b2fa0c00b208002574851f0802477cb98000e0804e0500cbb480220358f80024080003513356080660800df30d947c8050d7a49c00483928dc002a0263f000d686c7cc002004388c00d02e5f0c0086148b2802da129ffc01ca1e1bd000640814e1300025880c8360e48009a08d4ec029a08000e506c570804a122a4c001c0801cf901b21c80020931ea3000020800a50793c001408003972d95bc80cc0802fc300313c80280a487f500000c80f0082c4950000cc800208018b31055688036b479fc002209378db0000188014080539f019a808042080667300174480f4a71e7c000c0802903000e4c802a08d2ea500004881dc081b7610000b0811808006f70b6f40802c08002b39248f880d00bd9480360,
  0x8031f700d8b480080b719c000a08002579f085880080828045000158800c0800fa7001f90800a080086911b14c80620a44580024080109d03049080f608221590003d48046080009d073de8843a3d64d404087f80740076080040708008f5003d39006c088a1070000f0803208dc34000a36f58800364e70d40006080239502ea40800e0823d9b0006148004080e99500270c803e0896d3f0000a0802209903c00300801bd90008f4801a0873bb500008880b408001c100cbe0801e080116906d694800a080147501a670806e0809e5300b42c8072079390004608009a9945744801205f0a00032080107b00e704802a0801b050033e8809c0802267014cb082c81726e0051e080108500e3bc802a280070004c0801145001b488014080013901b010802802fe800006283ddc004275e6d00032089b8400044027a4003001d4b4006e08007450a4b88800608150730001ac807e080dd0f0065c0801e,
  0x1820780018081098b0001a8801808006c51620588066080429700304c809408be24012208003973d7ae08012088305f00008c804608000a76bcb5080960800c1107bb4c800818a6cc00180250b4006608004070bf1688238b01ca8005c0805227000c10800a3eec1400544f47cc002c30b2fc008a080091d0048f883f4044dc00032744d4c001e0c9020002403e4080010378e880024080127d009ab0809601c7dc000271d1c0001c4a37d80026080013d0307cc80360803a6703389080160cbed400cc0800151297144838098287c00584727c4006008036bb000684800c0849f5d0001a4802621e33800100d5708007478d61001f606bcf40198080650b0010a48018080090700fa44802c3eabe400060d3a800006024cac00f008001250965b4800408628e100015c81200813b2f00042c806e0824c830011b0800a,
  0x808b0d00076c8052080997d0008588024080213503a23083bc0800dcd002e788010080011b0198488030d721b8007408016cf00f11080a60800125150aa4806690bfb8007802fda800e63327bc003c1be0ec0024080044f080047f0091cd0054026d5c008236f2d0007a08000950415f482b2536828009a08011fb023724800e0800ce3001678802802daf8007e0878d8b00006c8042080013d691cf88014080038f0a71d0809a453114003203bbd800641d30100048080146b0466e0802606182c00ca03084000fc088dd07000048830c29bd100020029b100018080116301a5c0805403bfa8001e13462c002a0800371533258800a0800e35011e5c801e7ff0c8002c2414600048b31730004008226df000810800608182e100012c802c100bac011e08092150002d0813aa7e97c00e20800107118a28806c08031b10029a0821c3e74c80038,
  0x61468000a08025f901b7ec80a4081623700064c80ee080e6830076b081e20801cf9003f6480d8081d49b0001048046997b90000209e894002a081c6db0003388006080033b019eec8004082450b00087c81161a8be8026a080060d02fa44819007b0fc00263002a8004c080041b7ab68080140809073001fe880640e2a100008080d67b006580809646664c0082837330003c0800a1f92c748800c0806b050066c08026053e5400280877dd700002482ea081bfe300173080520856a350000b48012100001d1ddd38809c08103e5004b90801408000a322e758803c251e1000d208008db1413a4820408bb64014a08001e711f3508018080c3e90034408046048f0c003601ee280048080175d03d6f8802c6f75a001020309ac0076080013d09a0b080860ad40400420800115d41b608040222d20001a08dbbc005227ce88000614ffc400180976a40008,
  0x80082900cf5c8028b2865400148bd08c00040417b4005060b1f4001c0803b230289ec813e37353006f608031a90035348018080098f0a61c4800e0797a8000c0800acf012e80802a080060701aec4801c080222502970c803608012cd021f18802408002a1015cc08026b2850c000608006530b3db8803c08009070039108012186a84004e24f950000c080279b0395c8807008000ad0800373030eb9002c08000c504c66080540707a80096aeb55400240fc614000c527e840016135000000646353c00cc25fc5c024c080050902385c819e08cf541000018841408010f303c2a08132081fb7d0000cc8026080006d033170806009aff0001608008bd012b4c80020326c0000a0801d350b1c6c802060884c00960808ab3012c4080060800107225f4c8048080fb4d00451c800a05469000c608017cb000a8c8002395f00002a0eebf40006263ea0003c,
  0x6f5b44000c080127d03d8b4803e1ee87000588a762000262705240066056d58000608003b90ab3a4807e10000b5728c8080821a09c400ce2588200012391eec000a0800d8d041f88807808aab4b000018804a080006b0b314c810c080141b15c69c8078139c8c00140802a4f00a8ac80162890c80014080a5c50003e0802e1f4b74000c08014bd135f24805a278b98009008507ef0001f882a213763c004601f1e805d80800065080036d023dc9001003d8d8001e0800dc701a694800c171234000208005f33a21a0803a15e3c4001205a168004a0c31ac0004080015b0a830c80066e51a000381fecd000040800337926ef880ec096550000c08092ab00071880460f273c0012080197904db98809e087dad10000ac805e0802719001110815037c6b000020812479000104804006c92400920801073009e48800a0802f7507ab5c8008,
  0x616b000063bc5a400260a3268000c08ed00001c7b0438002c5d37f0001020bef0007a0800b510013c480160801d4b001290829a0ec2740158080084110e524833006dc640018080060d01621c802809be8c002a080481d0023888056080620900058c803c096015f00001480be0274980054081cec70010b080063a02b4006c0800cbb001f14807a0801d890011a880043c6330005408004250cceb88032a65a94002e08004e103e748815c0806899014f70804202b44c007439a00c001c080157d02f85c806208006ad002eb8800c0e2990002a10301c001875544c00661c930005e80800281007690802a02749402800805df10032f480320803a15001868803a15b60400260802383038338803a1967940014148c1c001641181000ae081636d0010d4803008007db0025a4802a6530a0001a08027d1001acc8064,
  0x247fc400120844eed0004d880640801607005a0080320f9d6c00de0800035133d2080061392f40040080b07d00018c80262fc308001e04a09c016808100c3001bbc840e19a360004613ef54003e1a0f680046080061100ddf4805408005d56925ec80540804e1703846c809008000e302b9a48050080023901a5fc803ca8123400d20ccfe0010299bd9400041493ac00146a2a1c002208a4555000048800c080041b312810800e048adc00d008000c10b100c80aa0873549000080810c0800623247ea88018080025f0094f880260b87e4100000480880803ec30011f4805a08001c107108880ba09a6d40398082894b00010c81480802f830187ec803e378128004008015c50465d8805c0800cf14cf7c08030019ee000fc1f6b9800beaa9c7c019416cbc4004c08001e7421fbc80b4080098526a00c801408036ad003d54805808012af0014f480241beafc005a,
  0x7e8f000b20802d07002d6c801a89f0c80064080129700171081e608003131a664c80f608006d9020238826c0809b1d0008c0805a08f9cbb00006483060800071229b80802e1f728c00680801d3500109480061b9ec8007c08002570184508012021924000c129e1c000808011ab001dfc805a0c9a30004c4f4478006853a9c8001e082743d00016480c40804513002dcc803c0800ad9001b84800e813f500042127504002e0803e7700255081580801b5900130081e65533fc002e0801c4f00dea8801e08034d3000654800808001f3b0ff2480060806f8f01dc8086d6091301500002480120804d5100cf9080b408056800120809b930014648044045ee400246343e4001ec24f68001c53802000201000013c28e20801c0802f7d01c6988048395ef800420edc9c0018129dbc004e9e93b80060187f98007208035bd0138cc81500840c7900045c802c,
  0x13d57c00608e5a6c0306b67b68014a89ae6c0012044dd0001608045d9025a348006080103d3a6998803e84d004005a83d688008e08009770074dc80ae81e850000e376bd40076080a6b50039a8801e08034190572c4803008054eb015684800623cac0005408097d30045a88018080031300ab78801408014e703fec0800a01fb9c0006180000b9793e0801a0800ceb005d7c80100801a890057e48098080160700fe5c800608004250259108016080050b4d32bc80a2080011b0ee9208014083bd4f00045882fa080114501f45482100b2c8403b208000c7065100800e08015c1005d4c80a81bea04000a080a543001680802a080ab9d00282c806608034630046e08038a5dd90006408023630045d8801808037f10004c880920803215000a3c807c080016700c744801a0819f21000e38801224472c001e0bfde80016080098f01a8ec8096081208b0000f08090080033d034410801e0812a0f0000e48032,
  0x1ce97800180800c835410688068080267b0ad468801c0800043461400800c024dc8003008003711980488032116b24001608009a3062a78802a5b056c00081c13fc001624676800300802221005a18807808012fd01fde8809642cc8400660c65a00044bb2938013202f20c00f6081fe490000f880fa4cfa1c004208032d1002490801208001bb7f8a2c810808002a5005e2c801a1b7e6800040800599029be0806e0812be30005cc80f00823ff9000094808e0807901013db884500a2e5800363d440c003819fbdc0054bebc64002e08018d901096880020800b65003e6c805a06bcb0001c32e578009c041ca0001a248dbc004601bc60002ca258180046cc093c00260800515015a70804e080bbc90004c4803004e64400220802a83016ef080b60c25cc037e02c1e8003408000170ed4e0805a20c22c002c,
  0x8002f505c164801206aa60002a08012cd003e9c801008000b30800469056005004408123e90006ec80c02d45ec01cc300000356b47cc0327331d8011208084ef0008dc82768187a80216081d3e7000ffc801a0801efd00f0688010bc90580048036168006208006f71e5c44803a0816ee3001230803e080480b00e68c80d604c218015c080080f006cf080020800709010d14802ea53930005c080003d08002d7073599001203b1640036225068006c0800a1f05d850804c09769f300001880180d4d4800d239cb7c00260613780018148e38007c080098f039bd0800208006f100c094800a084a0b7000078808667e5740012d66f8800520801b3b005de4801407c43c0054080009702ba44800608057770044d880907745c80322dcf9ec006cc36aec001a164eb80054258b5000f0027bb003121014d4028e11a91000041640880048,
  0x8669010001808036080011b02202c801a0800043080010f59e3a100220800aa91696ec80420af63800960802519000a448054080469d0447cc80060800751002b08810a082daa9000064816608005e703e208813205235c009e08052e5009878802e0803f6702fb2c806e5cbb80004008007e1062400805c19bb68001852cd18011402b190018403d5d800429f8214000e084686d0001e8807005d1f800381832380012ad33d4005e02428800422277e4000e242b58001625185c005a298f980306080095990743481da08018ad04ea0882640631b00018084886b00006080a40800a13004318800c08000e3080048b012281003608004070d5344806037ddec00ae080033b005af881e4a05bd000140801835006b9880240800577006bc0804217f2fc00461343d0003234fd740010081285d00012c800c02c7b40084081064500090c8014086436d00016480f0,
  0x800065028d20807c0800f290126a8800e080166d05abbc8084080205f0a459c80ca382d70003008000e91792b0800842e4400004081c3df0001c88002091fc77000044804e0662c800581361b800a20ca52400560801f390888088010080042700e3b88042084602100021c801208004cd28971080020601e4001808002cf18032c814e080004f08005a7063c6100540543180152259d9c01ba080fb1b001e608008080065b002990805e10f83c006809632c00240800167080032b00ce25018408006a100555c81be0aa3b8f000008802206a43400660800e6b00130880560800b9b0300d4804e080386f024aa081e6495be4002e08000c7214b48803c08028df01be40803cab7cc8002a044e1400240800053048384802076726c00ac08014590243e4814008009fd001e94808e3f3c78018e08afad500003481aa02a7b8000a08008db02133c80360802851018be880020eb8bc006495b5cc001e,
  0x800821001efc8008080788500204480180809d310002d480220271e0004a080044f0124fc802825548c000275ef9800360d6354005208659f900007880025fd044001c080a4c50012fc80620800dc90013a88010080059f04ab6880b4080154303f42080540789a800a4080008908000df01d57101961b2bec000c30cec4001408240e9000104801e080080500ec18800408002390090c080300819cff000c608044080238f09954883f4080581500117080146125f80016080a5df0028bc80300800a850e9574806c01fdc4000c080028703d704808a6646080086aca944005a080fa21000cc880240eebb0000a063eac04741a98d4002c08023830167bc8010080a075002f1c80020800bb711e5e88046646e9c00267779a0001c377748001409d280000c17e8c8002225d2ec00140804159048af4841e065ac001be066754007613735800bc,
  0x3895c0346081c40f001d8882be08011ef1439ac80d2027cd8003808006fb0bc848806008046f900065880060804b3b001a2c800408028bb0089c4803c0844c170002f481b835630c00245770240066080018d0800469026849000a10000b5203f4c80c6080232f00985880b40d5b10001206513c001e080550d00033080ecbaf9e8008a2a6284004208039eb0009e0804c4aa4f8001eb13aa400ec0274340030080443f01057482aa083ec890003c081a4080136d01f6f8803c08001b100f780800e080042702cd74805aa449b0001043ef90003235762c003a0801ae3000f1880421e237c000608007090051188008082ebb5000058806a080285b08934c81200881fe3000024808008e5bc0106322c980152080063d05b93c803a0815a0f0002a0801e08b6663000084800216d32000540804df9009748801ea357c404b0076294014e08002a500ad40807e9f30240030,
  0x815eb3001c688090100003dc11a7880a4092620006c793858007c0819e7d000090800e080071f0060bc802e0802335006d98801210a574003e06153800945e16d000060800aab0019d480660802f110009d880140808f1d01333081120802e3908c214802608001510c2660801608000fb0bc4fc8050080094d0067cc807c8306dc009c0801a2d03dca482e208565e7000060831e080033b0b924480300f3d74003608020ab004788800692e2b4008408006b9002e2c800208001b70509c0801008001cf1678e0800e0be7527000004800ca0a8640018d3cb2c0004082575d00024c806268605000540804bb3027c58807e08002a5050c44808aba863800240802069001250807608019ed01437c80060804429006198802c062da000a049f1a000022c110c005e0a45e0000201a414007647a6f000d208015f7004aac808c080188501bbb4800603051800f05fafe80012,
  0x8002c500dd7c802c080065b0637e4812a1ecdf80060a5ac6800d4080004f080018d0762a100400508e0004a050084007069cfe40002080e83700054880a22e3ea4034c027234014c66e89c028008007454ffa4c80f0147a44003c080052703177c802059800c0024029b4c002e626b380006080500302b23c800e08014b10043f0801e251fe40058086602f000204805c080017b0193f480040803b4500f324801a356170009a0a284c000e021460000664ed64001008059bd00077480b0080026b012034803c0801eef000dfc801c080079d0049a4806008004c7011b14801a0801a170910f0808e030bac0020406ccc0054081512700022c807e983330004e080003d14389cc07ea187d8017e25c52401940c03ec036c080199900e7f4828e080332507d5c08024100002985c438803a08005150063fc800c0800e5900120c805408001a302f3ac801e,
  0x80149f00b60880480800aa90019a8800a04f134003891d6cc00102548a40096080026b08002ab00b1d9001a0812475000a3c8004080025108005cf00f63d0054996a5c0048080052f002d3c803008008bf02fdcc8006159978001e08013eb068d5480ae0800443c15030803e0802eeb0573dc80184ac5c4005408379090004e483ea080071f009bc880220800a97014a9c8006037c080086080312d009994803a081fac50001f8802a029b14001a08061b5005b908004080025f15f55880240802a9d04920080960e1fb40050080d7c001e1dfc18000a1c0d04001208006f10060c0815008000a708003cb038fa101fa0809bbd001aa48018715a24002e01a220002aae47ac000608007271d49c080680800b1b0658308060856e1000f0080024100daf081ae023a9c014c060bbc000a080215900877880540c5e20005401a6b8003289d6ac001e0cc238002e5e1ae40024,
  0x800a7b0806b88006080c12b009f5480200800259080028d010b9500d60807967000930801208012710032048056080438d01274080603869800088509f10003c08017410062e8802a08003c7005d3c80240279cc007e0800313014760808c08007092264f880720242b4014442f8fc05101195ac006a0811fff0004c8802c08026ef0085f080d8121fa000f6082ead5000064801c08075a100399c8018995cf4004e08025d90011d0801e0809ea1001b6c80485d6f540002365e60000408003a911641880841aeb9000d45b44e8002e0fa1c4002406cfe4000808004270e8dbc801c08000290800185233995009e080d8910079c080100800dff01afa08006036ccc000e0803b590095a8804038f8f800064148ac003808e2d270000148072082cd3b000058810005b6f800183e845802121aaa3c013c0802cb300ca4481ac080492b000aac83d8097fc4004c0374340002,
  0x83a68500016481360801445052f2080260800469126d3c80640800871011d0c80609656c4013a01bec80066402fd4004008028810b2be481320275b800241adf60005a08000d31d24dc803c08bb3d900003c80140829f93000104804647f7c0006e0b910401020800ce30374208072573f3400461b48900008038fe001d40909f7900005882020d8bf400628b9d9000dc0370c8008c080021d00e060800a100000d080003d69f03d0036084653500036080680a09d41000010800a1709dc000e0808f9f0001a0802a030b54002208001a3206c5880ec0800737004ed0800408011a700f0d88014085d18b0000808070080098f050820800e08002cf02bf4c803cd2f1b400b208006790723d88138080753d004d288416098fbc01b0080024b027974801e3873700046045f840006080074f92986881ee472684007854dcdc003a0801f85000ac8800e0801f4902a37c803a,
  0x5732b801e608001d302c12481280808a6d00983c804608011d10593408116a5d59400c0b173fc01180809e5100252c80d23e96400012080043f017cf48038081a5430001348054080d2a3001084801e0813f0700132880420492d4004c080561500176481b20817f4b0015e8801e080c6cb001e1c800a335358002a080025911a9cc805c0801df900ef54802e080e449003090809094d37000080800151194ce08076080d40f0002dc8036ac6a2800480803b89011d4881ac080041b2cafa082280816cbb00017082b002a450013408000ef1a673880780b55b80046080049304a22c8012159d08000603905400182b39d400140800af307d41c801608116dd000438800c08001c1484d4080b667630c00606aba94003a0fe4600068c3b570012a08000970428c482a66e4810019a02cf3c0016080069d36ed90808013093000160e76e40012080062b003300801a,
  0x4687e0002a02900401bc080065b04e18c816260b19000a40800923969f2880300802441000a78802a0bb91c00061754d8000408003050303c080427e8ab4007808005d10439bc80720385380008080222b002f08801e0c1afc000a08002819d618880020807bc7000754800c0810a410038ec801e080676f00fe30808202f42400c60a81e000980573b00366035a1400fa080044f00927080684e2720001e48e0d400040806fbf01bfcc800208022bd052c48807c08000950800251067e61002c17d27800468db9dc009242be78002a080280d02e004817e080924100049880ce082317f0000ac80a20818ffd0005c88040041928005a08039a1000684804408000ad080028701ca75004608000bf2929e0806c082187d000f7880c608001a302283c81320800925006df88032465f04005e0801a7d042d9880f0213e880050080080505ee58803c080022306df40802a01e26c0142,
  0x2f5fc000cc2fccc002a419798004c080263f0044d0801e080013d080016100cffd000ec31528000a03bb2c001a08005fb10cf10802808011f50045c080540f37f8003e90841c004e0800623002c00803c08011a5001a08803008001b7080ea8803008002570089488004116640002610138c001e08121802dc9e7e800042080026509018480960a603000220800a972866ec80080807fc900265c801e085deb3000140808208030ef000d5c80122890980096ab5a3c006608065a10005a0802a0cc534005c15eefc004608046b10061c88042044dcc004e0800959012768801e0800d55005cf4809208041ef0011788132080b17f005384821602f63800220bd294002a080002508001cf064321001e08011c502cb8c80300800a6126115c800c08001a58461ec803c08003732fe7ac800c080207d0a809c801a06570800220805e690035c48192080753b000300801e0801e6d0083948072,
  0x8c78cd000094828019cbe400080881b8f0000c4800a0805a2f0003608048080038f0800595005bb10036139134001e0801543078c1880e608cb1c00cc08357cb0001fc80060555e800160813caf00012c800e080443b000e3080300995b0000a08003d10250ec818c08000e373370480840a3d7c000e76aec00076080079d77754c82c60800f95002ea881c0077538002c57f770003a0800851009ec4800c08007ed1c293c806c5731bc004e080004308002d7040dd10018609cc0008a0802755000b6481b02f7aa400e0081fa3900118c819e09b6cbb000010807008003590c6270801a08002a108f5ac805e01a8800068081ab8b0000b0800608000f10163ac80180282740052082e7a10000f0801808001f31420e08012708eac005a0803a1503d75880260ec84c008abb9ef800de080189b1e1cfc800a268158005a0b0964000c01a7240278041c0c040c085512f00003c8008,
  0x85d655000138801a0f549400040800e8700d794803cb07d74001a080016101c040800a0802e2507338c807202cd4800c25312d4008a46d2f0000408052c3004e1880060800f4f4f8954803c083e3710000b4808c08015650cba34800409a7c400140807e7d0046e4804c0d767c000c0f5b7400204758dc007608001bb0cd800803208001190a6064804c503c3403f6054a08008408003fd008e5080420800647005a3c8062083c22f0003b8824a0a41e3d00000c80fe03e7e80006709bd4000a0eec68009c03d0e000d24800003b97e7c80260241100006072e8c003c44c33c00e4080245f0006ac8012080f5db0002808030080061100ba20802a022dbc00962f2420007008028bd0006c080ce05d22c0052080001f080016f2f5f8100f80804a2301477081741d4ef801662c98bc000e154840001008001b102ad208090080f88d000480803e,
  0x8005ab01be9480061836a8000c085aafd0001e0803e0c01e4004e084e0350002088036080e57500136480242d0b2c019011f97c03ce0801615296ca8818a0ca1040014080024b01fc94802a080064d05ab188018080adcb002368803a08024d70f7e6c803e13fa78003a639e7c00020a8a10000602f24c0004289914000845a154002a1eca78006409ecd0006c02d79800244746f0010408017c902efa8808e080094f74c304805c0b81cc000c148c94007e080033d08d0e0803c08030d700944880340802aeb0009c0801e741744006201acc0011829e9b002061180c40042098600077a0804e850005ec8028bb5e3400600800a5702361c801808023bf0007a4801a08f9c80006033cd40016034b6000060803bf500126c8020087453d0000648018a3fa54003a080236302e6b08006080014b0800683012ef5001e,
  0x4f4e7c002e181248005a049e5401ee08006d3c406b880820262bc006c08041b70031ec80140805fc5003aac80820805a5b02fdf0800c080d3550001f8809e080684b00080c82bc0e7c8402280a0f2c004208001c965e17080060807a05003a4480060802bf9000ac8806808007ed083a28800a0df91401400803491000c8c8046057ca800560834ad700076c80a8165c1c0006080968f00c340809c08000e907c358803c026ed000f4584268002c2c6b300046c3519c0066033b5800261411f400600800607005624800a080cd970001988008054e38005a08008ad0047e480b20801c8102fa308206080130713e27480600800f6701906c81980823b930000d48070081853b0019748060033c840036259ea8001a04595c000a410be000629d8d1c00a6129750005624483400220803cf10004e080ec0800e870031d882ec08034570285908036,
  0xb1d6b40016080468d0065408086080015100caac801c0729e4001a422c08002808020e702c6e8800607fdf4003827dfe4001e03a34001200800139398600804c1190e800188372880048080007f08002e30f5899009ed7ae0c03a6080094f00a9e08026081fa330001cc801cd4175c000c080127123e2cc800208016e50047808100080080519008081f4171938013c26c5e000389df7b0005431ff18008a17f864000a080006108002dd132a2100440803d1b000b188058045ca800181c7bf800203531b8001e083a8110000ac8022080421f00ad28803c080094900a2c0803804ad7000a8223880001008001b7be1ee0807808029f30072f082469e037c00c2a62b20003a03dc2c01e22e43f8005a0be274b00000481320c1750003c0801f9d0012e880a8080085d0026c8801e080090700dacc80180589ac003a623ce80002,
  0x609e00042650bdc000a08006470c53b8803c08678470001b08026968eb4005a08002ef03c79080fa08000c576e27c803872bd9404240867c9300002480660732a8000e0800fef3d7c84819808016390505fc813e0801f7500857080b46d26f8003a207b04004a114a60001e30e64400a2080314b043fa0803c0c141800a6080007108000b502097d001808007e128a0048006080ffd90005a08032080050b3343ac8028080785300021c800e08013370033d0800608007ed002bfc805e0800b7b00c6788030080585b02053880020aa224000a0807ba100351080080802f8100a240804808004d547309080102800003080002f958b71004808008cb0b5f808078080023900a89080aa08070ab0002cc813c057dec0126080007f08000e538ec69018c16ef60029608002ab00c8b4829e08001510241f880fe0800557262084806c084853900004c80067fc048000a07e534002005459c001876417c003a0801b831dd420801a,
  0xb7bccc008a02155000842eff18003c080078d001f90805e178b9c001406c87400105aa6a400620803c97002b888036080079d03452c801e080728f0009a0801c084739f000348801208008290acc2c802c0800cfb00496c803c08043c7002294802e08001f303ca98808409fe7000620804a0f0004048082157c6800026af14400120801d71000ce0807c080064d00d698801208004e10ac0bc806250d140001e08ad1c003412f2dc00208fd62c007065d41400c8a23e6c004c1f5c840174080ae130075b485dc08005cba9db2c80800bf93c001ca49c1c001a0800ed5007e58803c080016f08001a509d9110036318c1c011403770c00ba0800ac10039f8803a46c11c007e0803e2f051138802c080244d00d600800c08001f30187b8802a0c39f4003c0336c4000a0803dc90064f8801208007cf08f7b4802a080052901b930800c26d678002c,
  0x41d8400120b92c8007eb74e9c008608026530bf4b080ca080028100792c81444abecc00500804255017c8480580c5b8c006e080443f0036f882e6052f5c004e029a60003206df94004e08003010bd2e0803608024410006bc805403d354002e080076d004d7080302bb0f000e408047170004388062b01be4004006c654001a06f7d0002e080326f0133d4800e0806fbf00437881620272b403ccc70b1c001e01cf0000101dbaa00062c12c0400041746cc0012080102134521080660a073b300000c80020801697004c60801c266298006ca749f0006c08003fd45a938804a080a351000a5480280804b6d00135c8056083682d0000888048da75c8001c080127900876080480d6bf000140801c99002b48800c827590004e022cf4000a080153d06b760808a56dd2c013217c5f80012d279bc0710,
  0x18aa100014042f680034080004f080010d03ac8100840331c80056025904001216e0e80064080024b3091e0800c0e0ad8034a0c57d9b00000480a23364f00028080a3210008a0806808000950228108018081600f0010a080c60800e6b003df480e80807a7d00581480669991f8007291725c01ee080273700f2d880120bf554001c0800cf7134c3480c008002a100945c802a0801795000fd880120800cf100387c800803d54c002a84800002760804f6d0015a4823a080bd9d004a6080ac08e895100001880aa080642100037c8012080397d053110804827a3c0003c0ec0f8003408001af00d26080240800481431c288012080385f023d9c802ad2942000542c3da800620837ffd00019c80ca02e6200044080094d003c98818c08011a51f210080060ac714006423c7fc00060800e5d2a9ea080b408021c7001c98813e19787401fa080018d19e458807212f1040034,
  0x106fac006a05a9a800b453c7f0007e0800c311be34c80206bf20c00660815ad50006388030080188504df7880120802a83006a54801eaf9da8002a08289730001c4803008004451fc3548046149bc8006c0800071080009d029d31002a080836f003714801209996c100001880e0909b080030080020b051dd8801c1d8e60003c1b5bc80038080077300b9f880128b6e64001cbe7f1c0008a96d74005e0800cbb04e03080600800b29001fb0801e08000a3312d2c802008159070011e4802a08004cd0eb6c0826e0801d1b100d64837401ad0400044b5724005008024f500110c8048080039753f4f4805403617c00540801039004964804608002a1080051b00ece9003c02b470004e0807091000b048066c4ced8009e3df5f4007c0809e47000fcc806e020db8002e0800ce5004fec809808086c300bf8c804c157a94000e0803109010858802a0801981030d34805808000470b15f48012,
  0x8000c708001f301a4e5007e0800ec3060420802a04662c00020aae78001c080445102571080309245d0000208071210031c4805aa1d08800580806ef3006ac880200807dbd017b88807608004fd004d34814c08005a7178d74807c0811e1b001944800e080013905ce3081a8080a63d009720841c20d06801a408002510b25e080540800af303854880ba0d43a4006c081295b001264806a19ce78001417ac7000460240e400181e92ac006008001c1175e0c803608005f300c408800804616800040805d790005d080380800151080016f011441005e080e705001f5c80260fbf7800340d503000fe082e1db00040c800a0800f0b003b4080201ca4800064085e2f70001688044084e2d1000070800c0225380016082cf750003e4800608030d70920a08108725070005a080312d0016748066080011505097082720a7d64050209cc23b0000188024080336b0047a0807a0629bc000c9a67140024,
  0x802fdd0007fc803604b838000c08003c7006ef080a208543a900004480be0800cf1001dd080304ce2d00054080aa39006438835c685e50006a083e4ad00038480180f78cc002c0802333000ac4803423562c0008080619d002944802e080032902a3c080181e5d3000180800301007c208042ca347c002a037578008c100001727af108078080eef100028080120802581060334800601d4d0007208062dd00caf48010a3b834020c0bc92405680806ff70011348008022754001ec75a880022075fcc001a08003d70800455003b61001c0646f8009608000a31d94b48014080281b00b1ec80600b97eb3000004809661eb48004c043350003c071fe8000e6224bc000411de1c009608040430007688032915d94009c2c23fc0078084afc004e08001a500f5e0801239fbfc001e08000d31d0740801c08f9fc5000048801808008e97a9da8801e,
  0x8207400320519e0003a175b0c002a080eaeb000c48801a09ed57100001480ae080553d00347880300800ddb002348800a80cd54006e0838f4d00008880d808014bd2772b882a40800d8702a60080260800dbd00342481d802e38c041a24ad7000085ac04000240231f8000c0802f4b0258a0802a08017f50527e480161a48a0002403f5e800500800bc301efc88082080001f08cfdc800e08b920100003880540800b3f006c10803408001f309a3f880207547a8006408276ad0000c0801e0800bdd0054cc8050035d8c00280b415c0008080040f029d748082080283f0e44808020080017b0dfe40803a02baac01e008021af002544816a632f08004e7a09a4003660bbf0004c080804100e1788020082b0ff0000e8802404e650002a326be40046080049d59079080c0080089f004230847c0929c8f00002880342b1070007808006790080a0804874c8b0006e,
  0x49de7c001c0801ecb047a548032708e38002808032cf019578803603687c02601be68c04f22a021801da532094006608002bd2583588004080074f658c20800601f1ac0012080247d03a530809806218000585fecb00024bdbd1800320800757002074806a08007c90178508012080ad81004a1c808a3de52800660ab6ccf00000c803ebe7890002481e9f800304754f8001001c2a80024d850400026080083305d844800a0802d9d007aa08084380a18003608413dd0002dc800e0dcb5000040820a890002b880427a0604005c080017b08001af05d3f501e40d8c3c00aa080015d080590815a4b297c0078082481b00012c80960ee7a0020a79a91c02ee0806bbd005e5080420802773057eac80146cd82c005e0804327001188801a080387d049f54804808041e70008fc8004080024b9b2374800e0806a07001460800c0802cb3034e688022,
  0x2714a800160807ebb0087b4805a080280d002328804e07512c00180a4cac0044082e8cb0000dc80460834c5500007880300800175080024b04bd09002a0800dab0458948018080436900db548012038a600012020b5c0084080dcd50004a480a80809a7f002e2c831a0ad530028e080072704ce4c806634262800a85945c8000a08006855616b4801a1362b0001c0802bf306a6c880ba08022e103ab6c802a0800a8136fc90801271cdb4001e080dff30010b0803c08a5e89000048802a9893c4001e0818c9b000168800e084784000408003a100ecac802a8e0cb0005c0b73880034056490003633bab4001e08000ef00fc48802a082060f00099c80543f70a4005a080020901e888805a096da49000024802408008e10546b4801e0801f0f005be0800e1a861c00300807d8f00065c806a0800043080011b95ead1001a0ee66c001204bb4800b4080062f00ebd0803448e1780062,
  0x801eef0010a880229c6a8c01280800a634e65b48352406f8000062800003a9656c80120fbaf00008080002b4cc840807c0803c3500277880080507e8002a0802a25089fcc802e08000355638f880e4080a129006fc080a43221680084114470004608022db032304806ccba954006c01c8cc00aa0801505042fe082800800bdd00a6e08002a312340024513a3c005e03c108001a0800925005d14802819a73c002a310b0000126920f4005008002a5081adc802a0801633004b28800c08016450622d0800a258ef4004e08003b9012de0815602ee2403e008051a7003a94828e0800e09008ca8800c3b5d80001681237c00080801c81001e14802823bbe4002c42e024003a080236b0121f880080801669011d2880e801ed380006a6cd640068080e3270032ec805808012b507c434800c08001df044874812002349c0002082ea3f0000e0809c,
  0x196dcc006a941bc8002a080adcb00066c809c16332c000c0800101037974806e4ed3d8005208004633fec94801408001cd08003b302d905008a0801feb01da38804008080ad001368803608008a53de6e4801e0801445077e50800c08003a94976b8802c1151e000d801ddd00168082cc8d000460801c080856f0053588018080395b000918802a081385f001df48042080015b080015d0d6561003e0c99740016400008006c08000b513e5a081b608000df04ffec8102080006513bf3080200e0bf0031058ac70005402f298000c0800565007cb0806628db5c0014080010f017a4c802420878c00d20802bbd000a30809c081938b002548802e8b5114007a06e64800c40800bcb0814e08020035a20000a1d63ac004459249c0022080006d080065b021301000202bba4007208006110057b8804c143580005a0a0f08100000c803208003470141988118080b9cb007f68806e01f0840252,
  0x8000bf027b9880282750e8003e85d28400ca080397d00046880240805d5b000390802a141c0c0044097e1c009a08017f300f8a0800688e204000208000ef0109f0801e0801d890030ac808a04940000a20830cf100010483520800a970ee458801e080010f08004cf02e7ad0062022328002a0774d40028084bb4b00029480aa07dd2000220807591008de4809e08001851adca081a208001670b93ac803c08001f70beb5482f60801369001cb88018029858001001aad8004a0a6624002862f01c00441bf224000408004550c915c801808008530072fc803c080529d00081c8018256a1c003808004070a0a44806682d02001080369d000960809aff0005cc84c8080019900d9dc803408004a30b35ec807841571c000844e714004c08020b1013c4480509f7de4004c080084114571c80c808bda0f000014813808002ef06013480d80d900400103f51b40050,
  0xd00c0003c1a7598003a081552900147c80c210000bf01f25080d02ff490000208168fd00013480b2084fff300016880bc26171001b0080048b04925080522af4bc01d647a46001020808369002ef482080f6cfc004aa4e418005e080994100f5c4806e07e020004c0e13a80096166f2c0068233a7c00160f05a00012d340f400020804a0300237880d608084250005ac805a0809829007608808a080096b02db648012080139f0032a080360630fc002602493800121b6994008a148510004c46afe800120803f5f000f0c806208a06e700005080c6080c22f00022c80100806109000a2c802c080061f094b648010080215901401c805a719a78027008186830013c8806e1a338c003c0247540022124e6001b00669c000500714e0012008001cf008ea082804984e0009e1e562c00a0503d540026,
  0x20fa80008408003131126b8813207c71400f008000a309862c8156080119b0099e8811225aba4001e0800059707a48803c080005339f7508006031d1c006606d638003e081d0bd00041c814a079d48001801cbb8031008080770004088152080a5d300538480045278a40042080177b01d808803c0800139024db0800c081ed030000a88030080bf0b00070880141c9490000408002a145f168806e1af92c008808091f900297c80080b72fc00ca14aac800f20800f9500a93480700802467055ddc80384f6d5c000408019a300b3f480420800fad1a5d88803c080006b080008905fbe1026608059400c608025310503f880d207f18c01f00800eef01e78c80ce080413b001a4880d808cf5770000288090941e7800581100280078080751f0005e8814608006ad003c048022082d1210008288066512e7400067f5d500054080a805000b5880444089a00028080214f0197108008,
  0x802fd102713c802a027d18004e05d41c00fa080029306d038806808022030466a880460800e2f00e82c82660803aa90009a0821601f31c048608003d7005708804e0801e8901198c805209f2b80002080016f176dd48060080033d6a7254800a08002570965d0807202a6540042027ac8005a080033b02898c80240802ea3010884800608000e90af320801e4b506400c20800305245f60802205225400060800167022e9080421cc0140078080c5fb001644800e220840002416cb28000a022434004e20e21803620800aab0191448012084aacb0002e08016030bf400380800269039404805a04457000900801d4b0016f0809008008c300bd7080100271b0004201c2b400360f8c4000126e40fc00140802273036f8c801c0801b3100387c81040801cf3019424800a01f0e0000207b1e400104dc3ac000c080010f0800329034b85003044628c0002,
  0x8002ef004eb481260ce7a800f2cf2c3c01202abd1c00708d98f40018098601100000c803202b9a0002acba4e400d201e4d800d20800dcd353d4c8064bc1e3400300847e630001bc8002080141b00eb28801ccacfe000544778e80038663e1800f008002dd00587881060814ce700099c803608006f70038108056081a3cb0000dc809a25f890001e0800b57915bac802c02762c000a02c778002a708bf400020800fd9053a50808808003715b020080ea0809103000204830208063d90007b882bc0800a7b0049508032080007f01c984806401d874001a0258b000665163dc001c080e59300521481fa91ddf800dc0fc72000780806e3b0070b080060807f43000fb4801e0891199000078800808002330a053880042c8b900012080486b044c64800e27b65000360ff49400160800c1101afb88054080023b00b430808608097c30002b4800c,
  0x44aaec00860484c002040803f0b000b3882980800493003a08801e08126a7001adc804208002c5c0fc4880480800eef3e9388800212b42c001254c4f000120b789c004608012b3001ce080020847791000154801e08011451ff5e0800a080006708000b514dc3d001408003b901d1dc8084083f90b00005c8058080042700c95481220803d9700bb5883ba080d549003b2c806c0802dc50007b48046080008b1888b0801e0804273006c6c801208090e90002d080180803cc703d200802408003770107e8800c0a7220004e0800b3f18e3f4803c08006530b241c81701a0ca400220802683000ee882d00294a800140802b9903e1a080120802615003a84802a08005650554c880060aa3ec0052080dc390014288032080406d0038cc803c08422400b2080312d0394f88056031f3400c6080e7cd003e00803410e048007408624b500019080640803991004d58815e1e2d64001c085014019208000e303831080a40800f670c46d88022,
  0x800e6b0ba030815c33913800f80801795001fb88004080044901f3e0806008007cd33b760804a01bb9c00ee08022b7005970818e08004b108006fb00599d00361b7528001e08003f100523c80462b3560003c0800eb9008c58800e0804c7f00a28c801612a7a000260809539002c2c8016080004738d1c880ea023d6c029c08000d308001f305b67d00060e2190000c0755a80046080101f0030fc803c08004450ba5048030a1f304005a080051515dda080560bb99400181caa8c005403fc1c00ac08c293500005480600809b170007bc82de0800b15002bd8818408007bb0039c08020082889b000080801c0800d8100f0a8801addb54c002e5cdd68003609951c00ce3fc2b0003a5230d401860800335207030829008401650000b08052082a3070000b48026040d600052871a7c0080091b45700002c800401b4ec00622e9eb00066bebb84003a08000c5080015b09fab10012,
  0x834e0100006c803c27fb4c0024314184009008003f102015483e04629bc00a603345000724c9c8c001a1ccac800040822711000210805006605000060807d3300876480280ea90c00180805afb0278f480500801efd00b60c80f6330c98010808004630bc348804eaa356400960837b6b000580807e03527c0070080033d00477c800c09c68400062eff800006080035504b78c8078080326b009ef48018081cb430008048338154e94042044fa14000ab85db0003e0678f400720806295000cb080100211b0001e01cc14004e0800fa75bcd28802a080002905d624800839e45c00520804d1b005cd0800e07f7b4007e088fea9000028805408391c30001308088242520000e02102c003a09cd50009e07c6dc01ba0800ddb0dc560800215f2140028701acc004202c718001809ff4801a4,
  0x800f4d0b05b0806c0f2bf8020a08030370199448056091294900002880307d630801626d90e4015c061904017e0811200002080b0ed000fec806c05da54002e0800761336768802a0241bc000208000fb01ae9080120806e1500053c803a0817681000d0880022d96dc00b2489930005a080112740295480de0e4de000c004692004520806f7901585480ac080032b16c524802a828990010212492c004a356488009cc0ff80002808004eb020490802002aa1000e203e75400e038974c000a13d9880030da2488002608038c90041bc804c0802665003ef4804408001df08004270129c500fc642d04007e08006cd08ac288048080fb75002458803021167800fc0800751202eb0800c037888001c08030a9008fa080240809283000588800204b8d400ae1cc1a800be08002e30800347012f2500608ca4ec014c08065ad00047c8064,
  0x80047f09f64080beba195c005c080051b01f87481cc0a8a5c000c3a4f64000608009230061b080140e5028006402c760000e080078d16cb44800c05998c0022c675a802e8080008308001b70489d900b40f8190003e0c7bbb3000004800409e574004a080c4c9006d588010080035f0068288006080122b1f1d24801e08002c54b9630806208fc61700001c803c09613c006a0810ed9000ba08038077210033a39e4b4011602e69000340e1ac80030096c780002080058f0f341c800408013ed000b9480540800d03033fb480e008037d502d23c80240802c810006bc801e0800c73045350801808006c5007ca08042099a9401180800125016e9c8092080470500078880ba30334c01a80800175026ae480141352d40072080092f0a36488028050298003c08000c70147f08020080025100ccb080521da0b400061479c0003c350e68002a1cf5fc0072,
  0x8011e70020bc8016199548005c08010c90e773080040800cbb4b69d8803808055270009588010080f3d700016880de0380dc005003ffc402c8080f2ff000b348042080042d169248803608004c7003d74803209cbee9000008800408ba78b000090802c0802e25000f0880601af488000616705c00600800dff108ca4804608003f10b6ee08080080be9300026080f003bfc000400801471217440822220421c02a00800abd51921c812ea25ce0002867ffb000066b3d9c004a080004f0bc0b08058080003b0a35c082e801a5b0003c08064270053888050049478005a023edc003015d6e4000a0f7a700096292e3c0020031e8c000608041090466b8806c0e20a0000c080f5c9002f08800c0bbe500058291300008c08000c50580e8808e04cc14005a0801337002c288020080035b005f988058080094f59941880da0801d4b02038c82580805fe300d2dc8102,
  0x8006fd2a40e0804a0818fb900034c80040800b890707348018088fc8d00008480064e9df800ba0800df300108c805626e058001c08571001b80805b67010e4083e408017e9000a88804e0805f99003c4c80b2271668004801d2c8000808003593b8fa8800408001b130fd50801e080187f000dec803008058d500dcbc803003870c00123b4a50001a11b1e4007e829d8000de02fe3c0132080012508005fb00e2a1004608040eb003234806608004556fe7a8802a08005514e3894810a10f3a0008e0802f8308e4f480320e70e0003008001390205c08022080cf9d00069c802a08005290033a8802402fee000c808019150985308076081859500014481b008002f9083f7c83600801bef003b7c80966ed5b8001a0802ec3000514800c08007cd00ce5c8096087c38b0000208012d60bdc00520804133030c4880ec08004cd0800607006101007008000ef27b820803211047c00129483f80016113e74008c,
  0x722a40012080026b00ca90805208a7cff00003c800c08011fb00504c803e080021d00950881f20c1794700000481d4080050b009074815c0448b4005e08003ad962808804823f3280024812b8000120d842c00e66786100016080368f0004748018080721700158480360588a80054336660000608005290741cc80c8838b5c003406fd74003e08230d50001a08120d9396000d205ea24019c080b839008574803c08126ad001d7c803e06e27003960800e1d0a255c8070026c4c00184f9d4c0066080013d085278801402ada000361139a4001016713c001e0800503046578803c0807c19006ae080440800b990024c8802e51d464004e08c9a0002008004250187608054081729900045880340806b27003b10800c080006d08001991834090300020d7800262b30840078023a2c001e080f2930029c08018080376103e470804c08004a30031f8800c,
  0x2449c023408060e900ba74802a080033740f2e080040800b6502ddc8807408032b7003610802a118a74002e10a1c00036029f64000c08000a303d05c807e160440006608015bb1760ac80489f008401986c85440098080040700796c802e0718680054080008908001cf0e148100240800fd30e92c8800291b76c0078080567501614480102084ac006804463c00100a826e900000c80540833de500006c800808036b90062fc802801ebf400bc02691400069da6d801500800f5b00f89881de4ad8ac003c080025f0c16bc802408003b90d8894800e0802fdb007ed0808208009d908cd3c801e080055700e7f080180800c732dab00802a080013910590c8054080008b031fbc80240804c9300057c80445c80f4003408011590533348090081522d000624800c080023301656c802001a894000c1888e40136081776100117080240801da70fe178800208008cbd506bc81b40800a49041ea482b4,
  0x803c5b001e60807a080017500bd64807296b16802ac29fd70000c0cebb80046084579d0000548006080008308000ad052f8100500800fad13ef20808e0253bc0044080085909b03c803414d33c00c80807e9100037480a8281c84001e25f288005e64328400260800fb5001150804c08018df00ba48807e08003f56b65a480120802b550145988060031e78000601a94c000608132830001e0801e08009a9352b5480aa08001c147ff9080cc0800eed0504b88382080020b080026500b5d500b0080d1ff00014c80221d1cf0000c028278006c080c0b300162080ce05ba5c00d60813fdb000108809e0800b3f0099ac80042ad5540008696a0c001e080031d107be88058073cf800a809c7f800840800053126d80800808fa8fb000010801001bdb0035a079d0400dacfafa8005e0800cbb001944801a601b98008408000b58e27f0807808002410df4008028151230034a,
  0x80014b00ce64800205a9100012021fa4005e11577000de0804bcb028aac82d608016f90912a882e8074ef8003879ea2800300804553003cb8801808059750137c880240a05b0001ed39b64002a073000005a080028d105694808e01da90005009a167d00001080be02fd9c002614a118002208005c91c764c807ecf4f68006e091b2830000148018080011b212e7c800a0817e3700037880245e66e000260800f3101daa480d6209c8800261ad52400dead2de00010182700007a080050908007b500328d01e00800fe90c08b48186270c40008e080035f0800469009265008a036150010203027c00140803f910043c480240803235008e24804cb3e58402240fe1bc012c086af7500002c80040896f3d000054802a08306cb0001f88072080df69002574800e7427f8002a081326500014c800a08024430a13a080b4080069d049fc8802602b13c0046,
  0x80215901bef48012083221b000180801e080035500e874802408061cd01b84c8108080337908694c8320085026f0003a481d2100002b42cfa881b6080629f0156cc80120802b3d001f6880200800a6776edd88042158914002e0bbcf8009c212820000e080733d000ea480400a8774000208040eb019780808a0805437001bec80a20a15b8009408019db003900800c08000c1057cd880c8082324b0001188192741e6c0082082fdc7000150808c228fc805f208ed040038080468d004664800a7d64f0000e0804b070049dc8030133c0c001608005f325210880500801f99000838801e0800b5d4388bc800608182c9001ae0801e082f28100088480120a16c000b80805e13000330803008012b9013fb080780800515002d0080780800a39748bf0802a08003a9003f2480060803c290005708182080a729000a84802e08003fb02445080cc034a8800060800119b8d904804e652f50002a08581f900003c8072080008b08000a301c1b90072,
  0x1d9e3401003aa6340164087e73d00007c81c008004490082a4800208008330a5ac0804013fbc000a2080051b07254c802026a56c009c080232900b6ec8006080619d0011688022033774002c0e5f5403de093e600052080004f07ffd4824808038dd055b4480164a7cc0001e1d59d400660802abb0015d880421cd27400183620dc0038199a8c000c0dc384007201b57800a6171dbc0048081b257000624801e0804e2b0409808032080260f000b24801208033ad03bfd88064080100f07bb1080a408009fd053e78807e0801aab003dcc83cc1d6fbc000a15cb4003a408005cf01a7688006276e240064080018d02603480083cec0c000c080006d04845480ee080a1ab002fa0802c0801a350020688016a5854400ba0800061080017506385900020802f110421ac8024081d17700007c807e080de4f000da0801c0800095036f78807808004ff02a498805a1090740030,
  0x2c03b0042c8ba678005408019990009d0804c38b968001208003470294e4800c080476f02630480e6080014b047db081bc052028000a08065b9008334809626b51800120815a43000174800c080022d4db92c805408000bf08002ef01ec85000c25dab4002c0801ba70cc554801c0295d4009e080289f01b0d080960801d9f002e7c8022080006108000672c0701006002ea4000da080020901b34480040800ef90011dc80420800277031200803608042dd00129c80480366fc001a0800971002e908004081533b00073880121665e400620b6da0003a080007104ca64800608000bf083a6080440591f801ae0801c450ac97483a4080139f094c5480900801b2314039c819c0801c8d02574c801e0ba720005403ece800c608001fd00ed3c806002937c0032088d98002a08005510eb834800a08000b50bc160806e0810b7d0003d4801208024a10357e0805e083e9e300005480060800d8b1cfff8804a035474003c,
  0x9d69bc00540800d2b3baf54813208001d300b9a0801404fee800180b6a380060566648003a09e754000601c78800140935a670000208040087c039000120811c41292800b208c361f00003c80900813ccd001ca4824c080881f00027c83de026e50026a734fc400200433e40048080ad650057ac80220803cf70037088002083548900008c801e080013700c508800c154bb0000c08023f30619d880402c5398003208a599b0000c480220731d000f2111cec011812d614003c08009f7035964801a72461000300a8df0002a029b6c00942aeafc002c0800fef008bac804855d6e4002408000ad115f6c802a2b0490001231ab6400220801613210438808c30fb5000600819f43000cd0808e080177b001d948042034d70001e01b114000696880800080801fff006088804c0807091000f60805608032cb020a5c81f2,
  0x8053f300b4b4800e041e900040d23870000c08000bf92af18803e0800d3d017dac805a37122800240805b19003940811a08005810e950c8228081556b00031480d05ff8d4022a60a3580072080052902d1e480700f83040014080024b02bbec8072080197901aa58801e45f03401b6080af6d000b50802e02106c0066080151f0c1638803c2cf970007a0822255000de4803408001011460948018189c0c00aeb3da38001a08014bd02f6b480ac100000d4de5cc80a8085b3a500024c805a0f8c58007a04fe3400be2c9ef800200498380052080032bc6b37c83e40800cb3002f94803e11f86000060816987002aec800cafdc14003a1f2dc800720908f4000214f260003c08152a500014880be0583ec00bc0805a85008dc481500814f390003ec80f6063d88007608008cb004d7c801a0803a2b034118808408004a3005500800401f2180006,
  0x81139500061c80c622639003ee0802c410232ec8156275e9801088a3708000e0801837003314806009988c004c02aabc006e1fc5e800540800a6f001d20827408015050484f880ba080008308000fb01e81d002c3a93cc002408023ad00bb24804808151c300058c805e080075703c0d880320a1c740006020cd800220c342c0014084e9dd000164807803ff94001008006cd0c2664800809967c002a0801e13011b48803602c3a4002e0800fe902d78080320801a2d00e4ac80120801169022238803c3fc88000104aa5a0003802d5500082080cc9b00021c80aa0a30e80054026d50023807b18004ac0803f3b00e7f8803cd2e570000a177d440056080142f006c108046b6c3ac0006080006b08002ab058819005c081cf150000e0800a080588d0003e4803823ae54002e35cac000e6080019900cb9c8094081034500078c80263ab380000a,
  0x483580016080823f00a89c800808001eb0d676c807e938ea0002e080015b427e84800e0cddc8005e791ed4005a0800265008aa88020027d8800040800c5f0669f080360704c40002080fb4d0016c080180c5e70004208006d9013804809008078a1001d0c80720800a610fad08834e0eef4c003408000b30428c4802608013450ac9e8841a089bdc004c422cf4001a03333800660951ac001016629c00143bae7400701b33fc000c0800f6b3b4b7c80c0cdf3ec001a080cce50022d8819c0815fe9001d4080020929d4002e508f20006674e044002a031d4000240800067a5aa2880186c7e48002c4b7510001008007730210f080567c1d3402c80839db500005480120811bc70004b0802608002e3056f24801e194248001808498800940802905092130800808006c5077a80800a08dad710000248024080068500366c8014,
  0x503bc002a089be8000408020ef003630808a081fd6900054c819a0513b8012c08165c70006d085dc08006df006238809c32a760000c4b075800760800c77003474809223d66800100803565046c0880140336d00022080694f01ccd4805a081e8ff0000d8800608006b978990c812c080006d08001c103645d001208004637230908020309a3000b2914ebc00422a00d80018406b7800240441f0004203573c0008080016108002a101792d003c080110b0038fc800c12affc0052032aa800c01959480030080047f0148f8803c08008bd0ef850801e0800ddb0024848002c8c3300334080035905824883d209e98d700000c801e918d38000c0800af300aef08012ccb4e4004e4d94f0003e080939700c6dc803a067020001e080010f0cbd5481bc062ff4002602e460002e08d3fc000e082a1090008788034080636d00108080300616e00104,
  0x80b1dd0002d886e405836000a608003b304a0ac80060802027003018800608011c50012848018083319f0000cc8030cd1544001e080028708005fb0081f1001e0800d87002bec8020b99654000a0800815038e20803c03fbe80042080006164d19c801e080011500e718802c11df70006c11e2f800287dc838001a0812a5100088c801034c5e4004a0800773003b00803401ef78006e08000e508001190318bd001e08010c1014c808108083d8850002b08022080026500e79c8086080321d06a52081cc081e4db0018788030080284906c6d8864e200934000685f9800020080592102d740804808079ab0001f0803a0802ce30089c480428ddf68003808061b500117880180800d3d01c1c880240805cd7010a308082112dc400740562ac01262b63e800100807d530011588020080364d001778801208b932d000014800466870c002c0800ceb35ccb4801608007550027d8802a08007730a838480380800c7300e5fc803c,
  0x8092d700124080240800443080050b0034490072069a4c00400231240030d7d5ac002a177ba0007a0825caf000c04801e0800a6300a250805401fbb8003c1c54100022040c74004e08001df3e31908002a65d64008ab73e78007c0876bf7000060806e0801edd0a30b4802e5c0508001e4a1294000808096e50002148010080062b0063548032090ab8005a0f81bc00a60800355011058805a080025900927c823a080101f009510858a084282100005c80ae0801b4f00718081200800d3f4b44c0805808014cb001e90800e27a70c000613b6e8006a065334001e0803a67000798801404c2500010080d8290002d0801408119a50032c88040080138b00259880380800137033a18801c08006fd003e40801a05e6c4008802af6c0036080049300813080140828ae70003f8802808006b92c1678804408024790d5bf081c2080051125d6bc800a0800dff4c78f8800620c9f40122,
  0x1e979800320802e0d000b7480940800a6100f86484f808042610018e480364629c0002c42abb8001c080eb09001ef08068080a0570005208006080022d19f21c801e080cbdd000488804808012af03aaa8804803e5d800961eecfc011202b4e800e0080774b0018f88042416f24005208001990189c080a8086f539000150813290a37400360818a000560818afd0017e480100800dcd60b9f480440800eb9008c44800c08007ed47ed0c80124ba270007e08029a702db9c8012082aed5000110803008539000460800b0305e164801408a2f1d0000dc80be08004a90e89e083ba5db46c00142ab04402da06cd50006e092b54003a0800175080052f00c541000808003ad0043d08084080066505292880420800293011b048042035aa0003c08005b30acce8804208016e509fac4800c039bcc0048080083f19875480100805eb7003cb480140805b3d01787c8040080038b0141e4800e08b170d000038812c,
  0x23fa3c00300800d7912af8c80200800b9b016ae48346085291b0002408036c0bb4400022be3b0000a080009717081480445aee94001e083d909000188800601b2a4000c181424003a0791a00084080017b080022d017689008c0800c83008fc080722aead4001206c9b8002a0800f070016fc804608000b3018e88802c026780002e24b8a40012080004f080007f0f03010026080d0990055b48012080045d0c45b0800c0800595008f98804e0dce14000613639004c80804c5700f1c080521db17c001e08000df0b4960803008001cf016b0080540921a21000048802a0800b650063cc8030080236300114c805c723d24002ea5fc30000c080dc510002b8802a08035bf04e5dc80c808034010046e4829e5ba598009c080004708000fb0dd9a1008008a82e30000208018091390001201ee2400160800ad911c5e080a80800a57005af0800808093430002c08018080ff71000130802804e6c0000c,
  0x8065710004c880240801229009a20805a0800ed112612c8018a50d440038080092f004bc48060080004908003e508c0b5004008044a5000a74802c06326c002408015671f0174801c08000bf3aceb4800208000e50d99d080464c3974009e0826407000db88028c587b80014085a3000b2080006d08001370e5525028a08094a500a7f880300a0fb8002a08008ef08fa34803405dc84002008002a100d09c80b2080132706544880ce080d49300037c848a100002907cb788014080051713222080640801253014988806c0800a6705c340805408000a70198d8807e19aa0c007208bcf71000018801a08004c701498c802208081c7001d408030080006509bfa0801408166bd0024b880280842529000168804a12691c004e081a85d0002d8803c35f740004c4935a8001408023c5018c8081da08c78c000c1749c40012080c71b0030108016113964008608025190c5bb880c40802c0f0017d0825202889c024609bbe0005a,
  0x9775fc01ea0800115080013d02587900c0080095f215358803e0804043042764806c080430f0014fc8006080acbd00d178804c07aca0001e6d9cd400cc0800a8100302480ea0800c0701e8b881ce080a7d70001748182045e980144d6aef0004c0436980152086167900023c807ca87e6c00260800e572af8f0802a03d454001e0800029080004f06fec103c0085ef430000408066072e44000a0803a2b0076e080124bf1bc0006080116f0012f080506a0d3000180803daf033aa0801c080032909c5b88030080059500901880420cd434000608113ef004c68801401a590004008000bf188b508060080085107bcf0821e0296b402500a580400300804561000504801e08d7c8000c08cac0008608003f5008abc805a2afe80005e0373bc002408016db19b534811002759c01840811aaf00014481dc0806d7b0004f4806020e32400180ff04400040805da301707c801e,
  0x82684b0007c4803a0405d8009e0803821009b54802ea6e93000626b5d84001c08002ab080065b008bed000e068f18000add02bc000e08000f1125918800c65879000a00816fc90000f0802c038eb80046080bafd0026f4800e098e963000010803c08008ef1c1b18801008009a9002cb8803808031390111988040584da8008c08007c327bf9080300802d490010d0808e082971900096c800e0652b8007e0c6e2ff00000481960800a130177f0803ed5a79c01fc080177b09996c80fe0b1fe001140800c9500129884369a9d64000e0800595094730801c0804165001068800c0536a0003e16dcd4001eb7bd68004c30ac50001408001e71286f8806cc0a610000433ef8800781a29c8001a07b31400340806c19005ab480c80927fbb0000148058b14e840006080568f0007b0802408021b304a088802c0804b0d0237b0806a080094f18e0ac800826f4c400c0,
  0x37a38011e8b2aec00360800241116550801a0801e2b0c260c8006619a300042085274d00008c8028080127104518c801e0396c000621992dc002e08008bd0f71a0855abe7dc4002e1db230000c080006b615ac880c008001c13fc198800e068e94001e080002b080008914e0a1005208001eb08001fd0111fd000e140860003a080716900183c80660880c1100012083f808006bb19073080300800e0903175080165d681c004a080094d004bd0800a080035501db74800ec02ea0000c0811389001d38802a06b3ec002a482c600004080e3ff000108800e0800da36eeb9480105b9be4001826588400140409dc0028080042718cf24804e234588000e80a7f4000608001c10994d0803608214e10000ac801008004c7009f9c80a40802f7d02afa481780802fcf001cd48468080023b01f56c80a20803f7d00241883360800e5900458480480800d4f0c0324801a024428005a02d44c000c,
  0x8019db0d87a0800a08b3ee10000548108093474046e08001c9011ca0805a08feef1000024800804d0e400720800a61082d38802201b78c00506051a4001e0f8d88002a068d1c0022080715f001200803008018b30025e080120800b8d52c9d4806e0801a211ce9e080180832aa30000708022b74884001401bb6c004858505c006c1459fc004c20f13c0086080240b04f3e8811401e7f0007c080c4f1000798807a08008410099ac8054039f2c00a00803c65003c2481e8080d1c30005fc80de0819cc90000b08088080004708002571ef1e1018808031730020508300080de830019f081260802f27006a848022080026b088440803208005db065944804002cb2c00480806e89000684800e08000b30380f0805402072800340803d03001f20808a080124100231c8020080103d002344800a2424780060459228000c080195b0bf3a0803e08099470082cc807c0803635009c84805a08181db00082882c0,
  0x8df6a900003c8050080083f1d22d4803a080018508001df00a129001e2eb93c0014635294000a041ee00024086ea110000a8804a0bb804006a08dbc19000030805401dc2800900f7a88001e15a38c00240800bc303498c803e080193314dfe8802a08012cd001894803a021de0004e080012508513480060813d5700022880b4025d700006a8267c00960802ce900d9f8805a080003b080078b0605f50194082378900038c8484371e8c014c16e8cc004608005ab172dd080300bc610003608000b34e495c801a080226301af908028080553900690080200800ceb016f40803008005092bc960801e081352b001d7480ac0954565000024805602b7e0008402f5a800340801cb7068a90810a0bcefc0088d895ac001a0800db70318f8800c080c0f10030408052080246b017bd4803866899c00a004f254008ccb53f400d6b7f5b802720804bf100053c80280812bed0001a4804a,
  0xc10fd002ee81299c002e08006d335ce388012dc4c64002a0800067080008bbe82a100b40801ac9000ac880080801e4f019ec8802e080015d044d0c80180801c2b01158c80c801c1cc002808023350010bc801804c77c009608005d5022da08122223aa4014a0816b1d001138804606735c00501117e4005208002830955c880ae08001b7161b148014c0ceec005228000074f137080c80806139000280804608046cf000a1481520570b000420a6ab402ca080c3ad005a0880a24070540046080187d216ee88012080003d080008913cfd500069c7e78000602727c0102080224b0dd7d8800c0800061080006d02bc510044035b7800520800d7959a63c802a0800977009270801e03a77c003c080277f000aa482d201a1b801805d465800a2034fe4007654ed48001a01a85400880800fb303d3ec8030066bf4009c080031304620c801803b604002c0804eb50018bc801c,
  0x8029bf004f58801808013ff18e698800a08000bf08001f704265500200828e4300040c800a08000e5010980801e2004b4007208014b70d90e0800e4bf5e4001e08034a500ae6880a606bafc000caec5040012080028300648080480814425000a5080080885019000020800684e744004e08005090169a8801c06db00008008009a305f600804c02cf58007808042290005e880aa084a273000034806c0800f17020dec80d005157c019ac954c800360809749001c3c80b808000ad51de5480de1d7ea000c2189f04002403eef400e806ab9c027c6d7a9c001830630c003e01eb600012540a6c00e80800bf500393c80b456415c00620864391000080800c041c680006080036d018c048016080010108005110321f100d8649680004208002a504d85c809c0800257024f5480e602a1e800f47d6610004404ba58017a091c6c007202291000f0,
  0x80165530c52884b8,
]

theorem S0 : RSFrame.seg 52999894000000 52999894997704 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004014504014115515001545515545555555555114555555545555555555514555555555544555155555155555515555515555155155555515555554555515555555555555555555555555555555555555555155555555555555555555555515555155555515555555545555555555555555555555555555555555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555554555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999893991808 0x0 D0 7548 = true := by decide +kernel

theorem F : RSFrame.finOK 52999894000000 52999895000000 52999894997704 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004014504014115515001545515545555555555114555555545555555555514555555555544555155555155555515555515555155155555515555554555515555555555555555555555555555555555555555155555555555555555555555515555155555515555555545555555555555555555555555555555555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555554555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999894 * 1000000 ≤ n → n < 52999895 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999894000000 52999893991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999894 <= b) (hhi : b < 52999895) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999894 52999895 RSData.cov b hb hlo hhi
