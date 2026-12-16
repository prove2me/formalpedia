-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065156
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:33:22.439302+00:00
-- url     : https://prove2.me/submissions/25248d6d-bf34-43dc-8fe3-c5e7b62daaeb

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065156. Every even n in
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
  0x800af3022e28800608028c103bdf4801c080102100162c8020024c1c005420942c00600803659000614803c080037302485c800a083b7fb000090802c09220a10000388054080017f0282b080d205ee040012080004307b368808e03df5c000608001f702c3a0806e7ae984013605f1a8000208041f3000fdc86ba080299b011020802e081228d0033b48036063e8800327d2ce4001c08637e10000b4803008001f3028efc803c08a86400742aae8c002408006c525619c809407e99c0024080016f01c3ec80380c9cac000a08018f5005640800e060e5c009608026ef01149880220800359007464807205f0d000080422c00034080040f0042a8803c41b7a0001a0a71bc0010c1d214001e082a211000c9080260e444c002e024558009c3da1f0007e0679bc00260803ee10581688066080e1c10006a4800c080392304645c805806fd74160e,
  0x8272fb0007d8801808001df0085a88130bccb980006020c3400240803e2f01c374803c536814013a080312d0056088150a2a1a800d03950b8049408011d10018808154b3fdd801be08022ed00463c800a5b82b800023065e400280831043000084801a0801aab03fbc08006076d3c007cdb92c4003e080221b001cc08004083281f00091880180800827020b688032083fdcd00032c8034080210d000a1480ae08000ad02fd60804a04064c00060800f6b5eebc0807e09397c001c0499ec000c080007f13c02c802a4f7160000815b35000226975b4002601a50000ba0828ae70000a481740836f8f000154871e08002650145f8808a080085d00279c800c080094f0fba9c800c1442ac005a080146b05b710800808000530361608010338ac0002409f2455000018805608005cf02d424803a08002593ac9c880060800e2f006a5c8012080095900400880787321680038,
  0x80352d000dbc800808008ef00814c800a080134500e8f8800e8181dc001c0800281080032b024da5003c0ea12c00068b12b0005c022a3800286311b8001808064430145088170080a6cf0012888028080062b033cd8809207fc34004c7c9104001408000a7060dac80220801bd70025e0801e082bf0d00006c803e0803bb90231b8809608000a3022b14803a0ff64800560805245005114805e080312100b5208006080c70700042c80364640e8000609fb7b700000c813a080037704ce8880180803a870120c8801209707c0052080004f02e05082d006267000141983880010080c6350078188054080dd690002a081b0082066300030083aa080016700e20c803a08002870800529007ff9011608042e300205480100803afd0097ec801a0898d59000028800c0964dc1000020803c025d48001c0804c79002df08026080405d0062cc80220b0760005606f4ac00180807c73000364803a18fab0000c02bd880020,
  0x803a130126548014080089f750b44813c080006507fddc8018063e7c001e0803bd1018fc08072081b7c70000fc8050080433300ed7c800608016af207430809408004250e7fa880264ba514000a08833800122939f400ae198c18003801e9f8025c0800013532e008620629bc00004b65188001e080bd610016ec80360800fa3001050803208030e50025c4801e0801ef7015070805208012d10026ac801e08000ef2ea130808c0837f070001188018376048002e080038b0060cc802a061fc8000201bed4005e08049ab000b8880c2027f34001e080015b0197388060100d08001613338c006c08003a10045e480b60388880052080ae2300573c801a084cc1f00011085d609678400d208000e90c0740824c894068004607d94c0018081cdf300048c8018080a5dd00045c801401b0ac003404e714004808bdc4002a080be930002e880381656e80016,
  0x80541300c89c809608001cd152140800a15e694000808c82c9000014801e0802b97006c2080400604e0001e0808c53005394803c081a440044d61aec000a082529b0003f0809c0974565000018800c14d0c0004416535801384cf2e804f608188c50000b48032080452b02fc38805e0ff0cc001e02f280006c08033cb000888802a207b04007e0800de700a758808c08062090008c080540807e9b00026880b808000951004b8810a06290c00640802c23000dec805429c634003208042c502d1c08046080041b029a84800e1e72f8001e1f31cc000c081a4e3000584803a08004a90035d0802608009e387da5c801608013190464b8800608012b90106a4808408004192587448080080110b0088b4808e08007e154c4c8830615783c036e40744000840ad5275000008801c080061700ed008014080050902c7e88016081d3f5000084803608002b31b7140802052940000643277380036,
  0xb52094005402716c003a08001373d37408044080434f001238803c08001f300afc080161c1fc4000806cf7c002208018070cdec0803c08012712eac588006a8278400c804c26400a0081aa110006b480c0080006105f7e4815e0804ded0037f080700800a970372f0809208066730077e4805e431b50000c072288045e275234007036648c006c038c04000802de7400540800283012f4c800408000df04ac34805a512310013808031ed00d200802008e4d7900004080de0611bc005408008f500275c8066ba8510004e0800233801a04807e0813c79000428801020695800d408023f9000f7080d008210df000c30806e080175d0105f4801ea0d7c8003a084c73f0000cc800208008cbd04800806c08013af036ff8809c438710002208170ff0001bc81b805c72c015403635400140808df7000aac8060080ae59008fcc805808000ef1ca49c80060899ac900003080c2,
  0x1f3d8001c1678b00042080214900a8b48032109558020e08ef0e300003c806e3b899000900801a890a3c3080ee0800359071e14810248189000080ccf80003403a9080032080145900850c8048419554006a080625f0067b0801e4a0bd40284080152926ae54801c08268910005dc80da1deba0004609c8dc002c25f664002808023bf0de4d4801e0805ed900d83080ba08016930053f480cc0803067000c5480380bd104004826483c002a0800bfb0e48b0803c080c1730035a8801e080204d0029d480640bb4ac00060805fa10011888014088399f00002080342f1408039008073e7015c1880207732e80006340bac001e0280f0001c081a605001458800c080384b005dc080b67a2c3c007008046810186548008216964004e2d9998047408093a70033e080780800a7f0d5250801283aca400101c9464004e0800cfb003090801a,
  0x801e95040c1080121492f4005499247c000608000950347d880780801b7f00b2488012080689f00902c802a08651000164b92dc00240809f3700ce3480ce230f60004608004b1aa826c802623f2880094080002908000ef0ec2210174080509f003d08803c08008ef005040813408041cb00ad48806c080071f012d0080540801b6505c6f88058080051b003c7880500800f0702334881547207e000f808015f7000a1080ae04cc2403a2080c6a9007190801c06f018000809dd25700000880dcace5100038080529d0313a080400800a99004aa0806665124c006c080031d08006850063b5003c0800f7f13305c80841b2e5c000e08086c5000fe0802e021e1c00bc0804ecd02b1548010080081502e5fc801408008cb0dea8480f408010851ba1dc802009c7675000014809a0800ddb5f7e28829c08012bf00ffd0809c0257480096080177b063a9482f207b0a800440876da10000a0800408001cd00a218803008005d110b5888008,
  0xe02c8001e35715c00020802e25018448801e0800dcd0019dc8016bc7540004e05e86c00440800c770018a480dc080188f0dfb0c803608d6553000048804e2d4254002617641000040800fd10aada8801e08031ff00051c801408136f100176c810e50eb9800120803b23001d74806608019a30030b8802e25589404b60887517000030806cda497801fe080aa7100af5c80d4080cfcd000d9c80820803b53000750803808006c503d22080128c1394002a080016f08004ff017099003008fcd8007019b1f800202340e8001e08007bb08008db001fe5004e09a1f000464c953c000c16fcd4001ed51a70006ca207380008080f6670000e8807e08ad52100007c807808010a300241481360eefb000b4046e7804e00a1088014a08002f9014a6c801a080007107e8008016080044512474c8078080083fc4e1a4803e08017b901e74880163bd144001a9e3ab8000c,
  0x8005cf040ac4834808022e10008ac818e04997000220aa4cc000c08009d9081c0c803808000e5ba21c480040805e49018a44807808000b3033c6c820442192c001408000f124bddc8034080043f0078fc80481d4f3c00502fa0ec002e080079f15fb58820c08006a103427080120487fc002a02b9d8003034a318003c080ad3f0059008012143f5c001e0801c4f085a20801e06692c00b20de90001280801a8700f61083dc0809299003588804452ce70002808003c75bfc2080f2248974004e08022db00a1e080180800a3100473080760803c6b0067748008080071f27563c80347676dc003208000d301ba18806608012d1146f8c80220800373008a188032058d44007020c39400080800fad09f76c806a0803d190019b0802408028130be848803001e0180156080832d00038480ae55efc000da080bcf3001744803c120064006c1506bc04c808350770003c48022,
  0x2f7700094080043f008d1880020ff4f4000a07a610001e08013d9022ecc807a0311e0002e08006fb10dc7c8066080217d0185e880321287f400160960d800263b8b74000c08002f502afdc800a3e883000aa27fadc000641e970001c080005908003b30f8aa900140803d7b003770802a0805da300f49c80580800529002d9c8036080015108002a10711c100d8081c18700045083ce23f8cc000608040a901085880ae0311bc0048080121f1f7464801c0810dcb003e7c80660c7ab8004a56f704004608070ed00028880201ac6d8019801a78800480800061044908805a0805c1d0198348030036bd400164af538009608045d9004ac4808a436578001e18a32c004a21d62800de7b0db4004208000170d59f8800408148790000c0802c08005db0233788070082767f000438802a499824007a0803f3b02efc080280801d0900ce10801e184bfc009c,
  0x2da0a802f4176bd0021008010730051708046b9259c00060802f0b05b0088002080021d00bedc8036858e980010080003d070968806c081cfe50001b0800e0802735007354805a080448f022cc0806008003c7058d00800412f76800de04c9bc009c0a2abc017c080295d0007948046080044fb08380806c02446800ba080570b0008f4803208000b508000ef1004b100a0080adf3000390814a1715dc02900800347d7b84c820808000251b51fc802008008cb05ad4c802408031b1002a7c80060810751000cb88040080a87d002da880740801f67003050809c08034130030e8803408012970bf0d0800c765ee8000e0e7d7c00040c3a5c0012080018d17e710807a080009d080063d03bbfd002e08016bd0157808014078a48005a038df4002a080022d018a10805e080819d011b2c803608033ad0195a880148aeb00002a0803be3007e2c813e0f809003520803aa90006b480e65c374001960801f390009b48242,
  0x8001b10af0f880f63ee11c0246080007f199f50801e082a48700015c801a7ba7e000ae0800347438fa48006062c98000408003c70a1190803202ae8c02760800b2db625a0801c08001f308001f7085189006808038e10015e8804671ca84004a1ba13800240800ffb1f44d08076080244d0ee11c804208015bb0066c0800e080161b012724814a08001c909ca7082140804a45008538800608e683f00003c8026056c500040080016708001af11cc1100080802653016a80804008058f1007200807e080010d080018502871d00860807d5900177880180812605000bc880820816cf300009c8326080028100be88800ad54e6c00aa0800bb9002590815c08770b7000098804e0628cc01c602211000aa0800bf50c9fdc8060180bb4003402424c002a08001e7019ce0800e0802239000c7c81120809ef90017a081aa081c733000c9c80360817b870013e0805643ee9c000c08001cd08001f70748250016205ef000120801a1700aa64800c0805deb000ad480ce,
  0x1cfe000600800083080069d030a21013808017b3055890810a0803067003b84800c3b7eb4000a248790001e16dd0c00181cafdc001e158148002c0807925000df080420808c1700f7248136041f4001320807d4d00d23c82a60810ccd000810805c69467800b8080044fc47f88803c080002f076ad080560d0d2c00220800679013f8080540802e79002b38800e0c3eacf000004809c449fb40084097c7a7000014806c084167d0003bc8042080017f08003fb018761019e078814002a08017f3126fb08004cba768000e3304040088080c1190004a4801a097ec8005a0220c40046080a5a700601880320800305006e8c808a08025cf05e67080040800355799878806ca54a1000e43a99c8003208188270009f4804608006079de9a880ce0ad4d400460394b001040722f802800818e210000a8804a0800133080035501137500160832c8900043880360d512c003c08022f7004884801e,
  0x1bcd8002c0812c77000130812a3ac29c00a808006072ef554802c08fe24002414620c001811c33c000480658c0024081a8f70000fc809204dc38000ac619d40020089c20300004c800608044db0320388010272988001408002dd080045d0064c1001813f2b0016e080344500d57c813202bb10003a3ff06c0050080024105dc4c800608ea1b50000108028024660001e2ee2dc0006080006708000c102fd79006208001bb043a74813808003fb00fadc83ba12b4b002ca0473440016080100f20cd30803208184fd0012d480122a9ff800040c9f6000120bd114001808085eb00270c800e0444700036172904006408007c30e15c4801e2f7e40000c0800b65040ae8800608004a900b004803c0806dc3001b6c80261d5b880034080037308d270804402b0d8002a0801d3907970c81b00806a6900574c8028035f1c007408002a53ce474802e,
  0x802849096ed48016086b8d9000168800c28b12000a8081d4050002d0801e02f904000e67bf5800060809f95001f7c80160e5140002a0227dc002c081611d00190c8082080165513bab0801a03c88c0036490970007c43c7580006080012508001cf00cf850032083c3800ac080049d004bf081200800a8170f59081a00803aa901ebf080b41ee348041a56786c01bc64339c000c08085db00be64801204a4a0003c080a27d0033e88004080009d0329a0804e767f64001808003370f3b1c800e080021d28b268802208001a300adc4802a1f75e0001a07fc9c004006948c0126081b4e70004e0800208033ad07e16c800a080394d00b838804808154d50000d8800208093c70005cc80040ad334000c3c369c00080956540082080357102ca0080fc01b46802fa08018fd0078cc802a08010f10276c084a0055180001813a570007808016ed003a60801c,
  0x807f4300123c804407c574001e08044ad0221f0801608010c1019a34801e055998006206bb34006409063c003208000fb42f1a88018049ee80094080010d08001b7065e210098030fd0002209a50e100000c80500800905001e4c80100f1e8400180925203000024800e0fa2e000f0080062f008500801e088879500004480c0050b3c025e080073759bb68844e3f402c0006080008b07f3e0806e050864000408004c13131f48060080033500ae0c801a080020b08003590236d9000403ba0000061bbe14004a081014b004960804808121e1000910802808168cb000780801e08014e700b25c803e151988003a080682d005244803c08a30ff00003c80c20800fb502804880360836d75000164806408004bd016fd480c02bcc440008b7ae3400a60312a8004406b140003a0800713060b94817c5a31c40136083bfb3000528823c660af0024a0800dd301590c814c50b52c0030,
  0x800c1121f450801e081cd4100174c806c2d2f7c000608001cf0d2b1080c208011f5003bd4802e08051a70006f080600249300026a5001c009c068a34007266ca7803e41289e001c809ff700348080125f04c300803a1c158c00480800ed5001b0c801a2be418000a17028c006c093571900000c800c0800b8d0320dc800c080c7bb00117c803c08044290009fc804e0804de1038ce8801808003f50152888024080148d063060800208002bd005944802408005d1038bb48048be34e4000a088e63d0000f0804e080166d0782dc8020307ec4000408041930550bc80560805e49002da08016483f0c000608260800561addf4002208085f9003468804a26d56c010208049e700032080340809c970051d88240b9bcf8005a0802a89024ccc84ac084107100004480467631a0001ea6a19c00380804b43008674800a08000970196e0803e08003f101d93c8016c984780012,
  0x800647017e6c808e08021c70090f0806616979404fa08083650008f0800a0a6fc2900000c802a08006fd015b58803639618c004e0276600044107d6800660801ee3049fc48030d04bfc002851534c005a0800d2d0187688032080c6dd0001f4805e080013908005ad015dc9000608002b3015c0c803208010af152b88806c080055d0ae400803c7a1038001e08193df0000ac80240800cc7001e748042080016f0efd80803601fe9400a008459a300027c80320ea490007802ed8000400842dff00030080a208599350001a4813a0b57c800c40800a130099c08104080d23b0039f8809a04f62c010a211c9002ec08017770029e880500804e670004b880520f353400962cd648008c080122900ccb080b21c5edc00980800d1f02914480a2080085f005c38806615da84001e10ad700046085c5750000e480320809521000a4080284417b0003203d82c004e0778900070,
  0x808a4f01093c800403225c004208004a9ca8078802c35ae6000100846cf70003c080301a8020001e0800265171774801e0800907013668800203fcdc001806cbbc007c0f816c001859d47401b66ad2e0003202321c002a080103900d4c880700d2eb800ce080098f02b084800a0403f80026d7aafc006a080089bb821c8803608005e702acb486b038ae14003a0cd2180014036f70006408001c9238a28807408132eb0004a0802408208cf0013d8802a081540900250c801c080122b001a7c80020802b3f0aa908801c080006d537690817a0801f0f00e094801e10ede001a0080684d00152080180806ca9003d708070bde9d0005a08004090761c48002159fe8001c40c0e0001408001b1080030102f7390012c057ac0022057390000ca73928006208037a3041204802808062e900036c801214eec00020080444b00a880807e08003350a414c800c,
  0x118d98003c0801d63036a60809a78f8040012036168007e02a87c0104039914003413cbe4012c5a9b64060e0802a89007eb8804e080041b01300c800a0800ec309f7c880200822319000fc8801201ae9c00180801f97026efc806a3558f00038080b6a50003e08028081a2c1002310806e0800089080019102fe6500e22b7910000c01b1c8001217cd0c003e0800ffb069e08802a080085142cbd4804e05e018004c08009050bcd30801e059dfc000e27c09800e4279e300036156adc0012080006508000b50743010006032c2c004208168d10010f08094318b58014c08002830d6930800412f10800200955363000028802a080732b00061c80e8083efef00053480360800a610037f8810a0801e1702e3f4800408000530dd6c4801e0800359004680800c08000831c018881380804d9b003cd882ae0d408c011ad9c7180306080042508005d50097ad01804a548c000c,
  0x4b8c3c000408acd6f0000248014a4af3400468b176000180809cd90006f081940310b8004c08004bd009f30803c0800175209ad881627dc31c05c0a39ad400040802f81010b54801e8d4fb000140800dfd37586880540804bbb007e20805a080065b082754809608004fd0046c08060042200007c14b278002401f140001408068d7000388806008002dd20a4e8801008078bf000258802008003b9011c68809408003d7005550804808025ab003b4080380800e71002c5080880800425105fc08006080035b47949c808a0806e9300a9e0801a0800a3100e44480720811bd5000638878636cba4012c08021350180d4800a60ac500008080035f170a80800a0802c93043d7c800c31f74c006c25011c000202dbc800e445b630002e084324001808009fdc2fa3c804e037ed8007a081e6970011ec804608004d5003858803001b828000c03ebb0002608008db002abc8096,
  0x8043b502022c80540803ae500063c80384881ec000408003fb01425c800c11fe5c000e081d581000478805208007ed45f024800ed1e9e8008a08163d90002a4801e2afbc8005284174c001a08007cd127b4080340801eef01c848801a080ee0f0006c4802a080062f103c9080c0756d10000c0813c01000698801208109670001b4800c08002bd006b14801c08021490b58e4802041428400780c2a44008a18098000484256f000060802c9f00e3bc80966e6108001c0800fd316ed8080b608010b108cdac80363d0f88002e128c3400028e57e80006080838f014344803c07dcd4004808056d50008fc800a13ae20012e561e8c02d008187ed00167c846003423c00380800a570c9e6c80041c43ac00020807ced0036b880300801cb500b48880760d82ac000e0420800010080006508002590afe61000e169e44006008212a1000154809608074ab00b338801e,
  0xbb580004008000b50ab000807e08005cf0af35c80120461a000380dc63000126b93a4004c08109b7002c64805c28aadc00ac23448c007a088870002206f71400781b46d401620815bab0004c8802a4f55940398080ab5b0006ac82ac080f8c9000d7c804008213010005c480c018b3040050080a37b00115c801c0800acf0036e480a2039b4000080815e390004d080421b65b4004808006530059ec80465dc0f0003c080098f0b7c7880180804ac3003b2880720816cc00563b621800180824193000a58803634f09c00780801e01000bfc80645e30d400200c2fe11000004801803020c0022080060d0973508024082b3190000d8809208002830144a4810208006170027e080e2154efc00181a05bc00c68e76a000de080015b397bcc818c06317400a21d0178003e0655340052080d7bd0082688036431d8405a0,
  0x6ccbc000a080041b087fa8801a0801f850034ac80900803871003544803c08008690892b480060802417000ad0801e08016971b4ae480482ebe2c0004843444000e080007102528080181719b0004281b254007049f5fc001425d80c0048080336b00a13c805208024050c2cd080da0d8b0c00580806ff50004ec80bc68e01c00160801795007968801804867800420807e790048e4805a0813c750001e080f00c9cc0017003c620021c02fee8032e08019970093fc80500204bc003408069c5007a348032160ca0003c0892e0700005880404b94f801100823f5d0002f8812c2da550008e4d409c0002085c46b00007080302608d0002401df4800820f0d7400061ccd28003808004d5013718800a08002830c1764803c080107b00558c80d4a5379c00d20800fd9006a70802e0cd28400600406a4000e04dab8000c,
  0x80139f0093f880160800b1b1087d482c614bb70016008000c5080040901be110008080b4e3000ec0800a0800ed101d304802608002950d53e08102086fabb000184833408018c101049480200801a890db9d480b87225bc000801b8ec001208000df0117b080641878d800680800eb1002e48800a0204b40036080024b00dd88801eb95434001404591401c80800859002d7c81fc195f2400a80801aa70ce52c8012080cd5b0054a88002080017f08001fd03e7c50052080023b1814d0801208dfe7900003c804e081a9ed001dd0803e092bc5f00001480180b5484010c6c2904022e046f50000268cbb40064a6f044000808118c70012ac80280821fa10000b4801298064000a4021f380034224d300008044b0000a808042dd000f5081a268690401b202097801d20804ce700138c803c28a04c00381a04ec009008049e100f07480060805413002a10801012a6b0016a,
  0x80623b0007ac801e0800c25012920802a1d9ad400581452240002080028105c788801c05a4e000660b9c940168287db400aa080008b087370801c02b068001e080366d0195fc802c468914000608023e308f9488006a22144002808024dd003f54801808000ad03222c802c0fd774015c080070900800c8214b4ab2403cc080017b08001f30293f501681efe7c0032081c6870007e880120a874c001e08029e9001258800c0805ebb000c70801c080080f26dc788048080077326dfd880122294f40044080137b001acc8028026d5400ae0696300006021da400260811bc300030880540808a5b001f30808ad27684007c01bec4001208111eb00264080080800d13013d3080dc660828001424bb7000180801505010de080064cafcc00a808b01470000a4804c0803847001c4480740c8884003a12eaf0005001c63000460800059080006704d125012e,
  0x1dcf5c004c02de7c00c60f22c800d28e4364003e5aaf580064177d5000080806bdb001340804c08015250060d88006081604f00066c800ebf9f80000c08153800c00277d801960fc50401c40800503241a4481660ac578004208023ad0014ac8080149ef4001e08279ef000088805a08002510a77bc80060803ae5031ef88040074a7800088e9f18000a08003b3006dec8062083080003c086ef5300014880100aae680026084dc5f0001fc804e081542b00050080ae02db24002e0800ad930fb888050080ea190001b88256162ef4022a08005cf00a5688096080b22d001ba4800a38cad8001a02302c0016383bc80048880038003c0687000012080bd1d001be4804a0e4f580076080079d0020c480660808003014c1080a4114278008208002c5014db4823a08029e30448b0806808009a90f2b008160080033708003f5004a4101b2,
  0x832aa300022c801c0502bc00080819a6f000124802837e60c00060800f5b0283b0800e0800593021d3c806a05e3e000e408008cb0d53d880064a2d64003208068c50182f8803c09acf000600afab0000a0800cc704866c802430c65400b408d097300003c803e081e1f1000170800a192a5c00440800c070085ac82a6082343700008880d61fb57c00ce0801a110010c082fe0443c4018e0845f0d0000e880de921554001c04979400740806ffd0002148022101928004208003c708007eb004c8d000c080051119df34801208012cd003348800208000b501b65c801826e1cc005e080db43006fa880b09ed12800282c8758009c08923ed0000f080180801307148a4081a00800f7f004d8082f21f4754000608004cf00c5d08018047760002c08037a9001538802a0805897003dcc80ae1755280042081f979000ba4807c08003d703542480180dfd4c0270080169300bb148038,
  0x80a6cd0005ac803c08121f70001d4802c05389c00660800445233318803608005039fa72480040597e4005a0802c390294c0807a0800727047aa4800a080015b29e1b8804e08076b7000264802c257c5c019c08000f1080032903b30500180800373005c3480060200700036080789501508480e00398a4006c07e7fc05760800b23002c20809cbf82e800b40efb4000040800e4b267918806608092ab0010a4802a383c58000c08000e90127808018080102b005a90801e082c97d0001bc804a0dcd80004201dd2c00720bb2c800281f25b800b00800b8d1cc778807001fba8004e08007796167f480de76b33000360807ef70034d480800800bdd0053a48010a21644004208047bf0070e0803008001330800445013d410026080011b00f53c804806968c0034080d537002664803621d5f000869d729400782ff8f402dc0805beb0005e484b008033c100047c80d6482df0000e,
  0xc17c54001c0800397005d848030029c9400060808e1f00d4e88006080006b025b0c800e0c62c0001008031c30010e080300801d99002340802001ae000036080205f0e66ec803a0800af100f120800c0805e0d020ef880180f3c48000295734c001c0804f2d0018cc803808020ff004b7480a008004e100306c8014080868700547c801c0804b6500744c803c08012df013f44800202d61000580800ae70092a08008080028d00c710803c08023f307d578807c2b122000500800175d6acc0811e048864003683f9e800f6080195b095fc4809008074390008dc8018081bac002c359d74002a02659000120200fc001004416c02c60800d3d718c6082a462b6080290080020b06038880120ca1240070205bfc00960800ce50255a8802002c9d8000c080085f005530800a080026500a46480360800d2b0c54308092ad40d4004e0800841adc8d080100cadd00006,
  0x805b3d017f5c8022080014b02394080c229720c001608005d106bc10800208021f1004a0c800608111ad0008008018080024b00ead0802e0800ac100345c807408114bb00022c801e03dd50001008000c7080020b145411003c08005b30a2918801408390050000508058ce2ce0000e0800ef9000fa4800a4320f0004e0800293378534824602c5f801104bb558009cb018f0000c080044f00752880d20801c13008114801e0820a3b000098802808045a302b3c8805cd348f000a80801efd00176082d0100002b58664080de080cd3f0003a4808833453c003202dd70004e09b864005e0358080006080877100188480900d24a40042091e1650000188018080176301d74880200804159001738802808aabf70000a88042080a04f00030c800808078bf0014a4803631b99800823cea0c00260800cb90013888112082925500020482ea09fb0005ee1b3914002401eb6c0036080042504b670c072,
  0x66f48c00c00805e85001584800e470c000090080060d023f2080ba2ed1f4018607dae000cc0800d8b00b4688274080085f005460802c2b7d88001c088f4a9000090801e080727f01a1b48116081e355001a68802208011d709e5ec80780257f400300a221c900000c801e5432b8008a081e60d00012c82ee0804b5900ecb88020120a18000c21f3d0005a051d64005a080629500e6a8804c49c5f000540409f8005408001750d3980813a0a1d64007e080442300f2f0808208000df01a64c805a10d2c800540800d850012f0803e0805c0f00a204808a050de0000a081857b0000cc801a0405c80016020d3c002c098dbc0018110e34001e58c7c800546e9a4000a6101ba40696bf04a802401635780002081e9a90010e48060319b0400220321c00012080008908001c11276a500020a36681000008804e080819d00ed94803c,
  0x8006110efc00801808002b3009bb08042085c5430000ec807e080073700e510801c044148005424a110005a07563c0008080184904f22c820a0801fe70015e8804c0801697048c008060081e097000540802c060e1800100806553000678801e0b3d2401043f008c021a0568500042035094004a0801a4d04b62880342066d0007886b560003c080d40f00073880121980e4027603e68801100800c9100ac48804c080004308000b3035ca1001e086760700003c800e0802ea3005548804e01af840060080161506b95c800a081405d0001388084069a5000080806bbf0065c080160742d400de0832e910004c88150395298008603b824004e046af000b408019a3000a7881020800685013f04802805342400ba08787870000608182c25394000a08006230035e8803e195664001604b0600008080020b123b9080946e4768001e0ae9fc0048,
  0x80008901f42880962926ec001424145400ae277ad80088077e980030080038f279a3881500d366801b2082f3a10001e480d80807c930066dc826a084f7ff00010081202000005b5724081360805f770289ec807a0801c8b009fe0801e080a4ef003af4802814541c0044133ea4000a21cd98000c066720000208000895c7b44807c0808fc9000414806008003b30d72d4801e0800257097ed8800e086578b00002c800a08007f70059e880923fd89401146ed55c00ac1315d401140809a8b00152480f288790800520819b2f0000cc83e0080475d0028e480dc78a86c004a0800907001fe88064543ab00042033e7c00060800e3b00294080180800971039450801eb5524c00068bbd9800183a3c68004495bc10002a320e340046080052912bf7080140804681001ad88006080157d24c7dc808e1a3ee000087e955000300801d210515f082b8,
  0x822c2d000970813c0801337013ab882ae0af10c000a077d78002408085d5005be0803e78fa9c00300831d83000244800408410ab000534801e08004b11a6e80801838a5d001383f0660008c0809497000a7880160803db500e3c480440822aa70008848054080728f0002a480240a86ec002a0b5f30009ca5fc8800160a7094004a08003d7003d288022080002b0b553c8330080a56d006e94804202e3b0004a1022fc0006022c90002235511c00140807f3d000d54800608938c90000c8824c08000951a3c00834c5075b8000c1242f0006e03c7cc000608004690132688004080032bcf14a080080809c3500571080600fda50001620090400debfb0c800480801357011b38804408020110cae708094080f2230007088084080005908000a30aa521000204c51400180808eb1002e8480486002d4005e0800443003720800608006ad033504805035744c0046,
  0x81013b00073480520801a690042f080425bcd04003c088e3c004406604c013802713c01e0080006706e7bc819e854de000120801cf3004054804208007550e0578807c08001bb08005bf014341021c06d42800f8021188026ac6ea7400360c2098001c08001b70800371014be1000c0362e8006c10d5b0001e080199700c7ec800c02aa7400140801c81001c7c801c023dfc0054080232f000b34804a080076d2b204080340800f432f64a881082ec7e802ac08023f3067770802c0801241001bc880061be3cc000c0802363000b54801806e9cc002802963400440265dc001c114b1c00a40e52ec004e0d1270008202526c000c02fd9c00500a61cc00100800043080013713ab15009808017b904a87c809c0801525001474810608028f700078082e21dc51400320800ab500233880100794b8008c05e9a000787a79500030,
  0x80378d0636308030080123102931080500806a4b017390800c0b13e8006c08045d9004a60803a03c24c00b0501c44004c08002b301809c809808003771522e480ac080050304f44c803208028df0919288024546140004089cac001ee0809d9700157482aa080026b027c90808a02a72c0048080028d08002f9006415000c081a59700096c80a20800fd300117080740801d890cf4188018082337d0000688096080b61b00674c80c6669ec0008a0c0a1c0036080009539f640808808000292ce4d082be08006232de424801408008590150ac803008053f5001cac803c080020b08004430090ed001c08000251d715c801e68ae40001a18cd5401180eeb0c048c11535c000e080fdeb0002188058080018d0206e8803c080165501b300805c0b0299f00000880300802197009ad8801e05738c00040fa8cc00244c96a4006808004450210bc807e080acbd00055080ac20b5d8002601d0ec00eedbb0d0000e,
  0x601440005408000b508002e30aed9900440658f0002e080011b01d604804a08000e578bce0804e08001011feadc80ee081ad130011b8800222b94c003a021f30000e027dcc022e3d3a3803ba08084f7000f448352073fe00006180000d52614c8066080391d00448880200811449000ea8801c080ecdd000150801411efd800120806dc1000d0c8022080030108003a100e041005608067cd0004c48064080010fb6ee3c8014462184000458c19400d208013d5002688806c080189d055fe0803c0808a790034c8804e081177d000294800802c854002233fd9800c00806b8900040880c205c18c00cc0811c1d0026a4801c41544c00121a1540007221a47c006c08263330001a4802c1d363c012a062b68034e080fa0d00035480ae080071300ebe0815618a14c008008024f500218c803c088662900003480a608008596a0530804a0843fdb0002d4802a1f20b8001803b2880004,
  0x94c1c000407d4b4006c2ab6c400485522940002080032b004c3080720800c31002a14815a080086906ffd88026080187d001834806018340c00067686200004080017b2fd4c8800c0804879022b0080a40871ce900003884020802e9700148c83420268f000220591cc006044c124001208010b1000fd8801208018ad05eac48050080051503550c80160800ce300352880061118c400b410e4d4003e0803f5901b3c88048ac0568008208008a50036fc803c20c244001408019ed005b9c80603c997400784ec20c005e08004070212e880140803f410410e080524788b40006080015b7eda10803c08029e90009d880bc0bd04001909e7ea004980d461001d4080314b008628805c29ab90008a159f44003c0803995002d1c801c08af84000e22c69000780800a9f003c408040045b4000a20801cc900db24800204d5e8001c,
  0xa1f5db00000c80a40e6ad4000c0824b0f000c94800a08000832546d080309cbf700018030cc0001208003cb02a7ec801e080122b022920800212a42c010e080051b6fa4c08016087181b00018c8014126bfc005e0800df3012810805c08005930067e8800c0801297004ae0802808765a1000030801e1016c4000609b598009c0293d00042b917d4000c08003d700858c80060805d0b00fc18805a081a5930000e4800208073f3001c70800408154d3000828804248df8c006e088efc70000c88028080028d0066a8822a6ef3140006080009d080032901dd5900048cbad0000608001a5080025700c7750036084975d0001988060030f480078080177700cdc880540252c0004a5cf6240264043a6c009401acf4017405e4ac00de077148008c08009551a3800801c080078b002e68813831d0e8009808061cd0005a8802e08005d500279c802a0800d7933cd98800808012cd0284d88012,
  0x801bf70023d08056080010d0a2f2c801c7c8aec002a0852aff0000a88014085b09100025080282d73800026080276b012ab480a808221d1000dac828e117b4800760817a590005c480f208008410cab088268080038f0053e880f20809df100133481020807a0f0049c08012080b15b000e0c8022028db8004e0801b9113a0c480360892c77000030809608244390002f4804a080071f031a30814e4fee64002408009a9043d4c801e0800acf009030802c01f598001c08000b508001df01e5a1000206280c008e08ae40004e08005d100471c8044080adc300620c803c080042d00724c80660330380030938168000406b61000307a81100032080011b00c95c803408006ada9c0448096083d4cf000288800806b3a8024c0800047109a50812608240a10001dc830619b5980028080162508ff5882ae19ee2c000a28e048003828bfb8004608000e947c7b4804e080095928a3408078c92fd00006,
  0x80fbc300230c800a483fc00060069d8000a803a1d0004e08b1dc00080805705000b0c800c080043f2f2204805204c968008406da400104080201d006a2881a4181250016808003df0529a08004081647100019880029f63ac003c08062db00b464808a08000bf183fe8811408001cd080021d0101210004080009708005270577c9000c080157d0012c0803012cc600036031764001e0801085404d48802412c3300006080e327000dbc8018080195b00564c803c08016f9002a9c8014088042f0000d4802210f290007ad0b1e400be03bee0043458ca7800280a6c9800b40c68400030197e2001ee08005170cca54811808001330d5a74807a080017f00d36080064138f400d008001bb00b4e4800204687000046045a8001e35fc0401160800fa1003040800c0800f53004d388022083d6c001446eff400100648cc001a45a1c8001c,
  0x800551002be0807403b67800540416f0001e0c36427000004817a08005950afe2082e008008157e14a08050024940000a087eed1000174803608283130005408006039504001a080232902a5008028354ab0001a03cdfc0066080115f0014b0806c081962d00011881f801a588000a3350dc00067d1978001808003c71685e8803c0535e0006c8a2c28001a17a664005e080141b000b8880300ac1e800021edd5c00520800611010650801a1586b40318080009d08707480a608002f50274e080180845929000210805609538b300001c800a3848d000540800dc702dbe8809203895c01d20561c000a4932de800ba08019b5015b7480960a5424f000008802e08419ed00003c804e0806c9b0017a0809608198d30001ec80f60e476800140800f470012a0802408015650589a88022087bc1f00006c80144509a4004e9a4a5001c20800269036d64827c,
  0x5936800120803bf50314bc800a0800125010b00802a1cc0a4004a04a64801c8070118009a0215dc00f20804d95037e108048116e6000a2081049900028480061a77f00070103d10004e08005ab010eb4800208002dd305d708010080015b301530800c0494580090080022d0285a8803c039840010277abf402d20800101014a08804c0803145001e008026080041900b63c801007b84c00060803b9f039918801408000f1080011908606100e408011391ed498832a080358f02546c8108523624001c08080e100e4848032080037357618880280803d91063ee88018084f5e50000a88018093ca8003e081dc5f00100480480801e950009648136059490000c07165800e6080c0650009d4801c044f4c0114037a7c00c008020630022ec80900808a0b0002c480140804ce100e0cc80101406f400140801bbf0565cc80b208002e70740e8817c085162500004081d86562b00018,
  0x8674bf00003080440817cb3000a488082080046900cda481280da4f4007ca090d4002602fb7000042f60b80044bff560003c080fb2f00111882460802e570009bc82402bc0b402dc03a95400060801f9d0d8988802812a99800380e3d68004c080006d2e9c8080365fd63c00360813b61002a18800c080069d1207508002080307d004a8c80060807361007e808028080b659000c90802a081b6d10000b4800c55694400d208003a1004c20801a01addc00a0080065300fa44802411955c001ea9b31800540802905005e80805689c2dc00be08c896300001880e00819de1001418833a1fade4004208005b384a9e080120837c1f000324800e7985e0001614a96c003808006f1c00044800c080582b0007f4804608002d708003370260a1007a0391e4010c0800d1f517554801278be50044c020d28001c0802d61006c608002080116303d48c8048080613901ced4802a,
  0x80ebed00019882ee080d4e30005f480fc080634101e65480084d1d3c000c07e43c009a0801a2f063d38803c08000d308005fb011cd1001808008ad0043e080e0080d24700782081027e5edc00b240af5800b0091f48003c08006cd15a2e080ea0216ac010608001010ef100802601980400a608000e50800125012a09000e457c04000608008dd9ad2c0803c01fc78001c0802fcf006b10802a020d9c004aa14218006a08002bd008ed48018caad6c003c237504001413138c004202e78000220800cb30018e4811c42fcec00a843e52c00901b78140100080cbc3002184818e0abb45d00000881e401e5d0021e0874f9b0001b4803c03ca6c002208011a7002c58802a080010f052d64806c0806a75000e7c800c08028c1000fb4800805afec013210e700001e08000a729cd74804202a1c0001c08101ff003528800c080071f18add080664bda94002a,
  0x763338003c01e0f00018080c99d00018080124b0cfc00020800943042c888010804a0800440801159002c50801008002a501a5508012080240b014cdc80142084bc00880bd6fc00a20800ab53093f080620214c4004208602c9000128801ea283e400460800a4900e520810e08001d3008904802408478cf00003c804e336a200060080175d000c608072088458d00015c805a0263e8005603df9400be0227a003c602c934012005fff40014083163300014c80600804dc90005fc8054080bb9d0021f4800c08027af006f7c8012080100f151b88830c11a7f0003606a2ec000a080f6970038d0808c1504b8006c08000fb08001b1172b41001671ce8c003c5dcccc005c421c6c00e208001392111a08054b9dc18006e04a804002e0807d1b002940802a080069d35b32c801e0809631000570807a080153d23ad94801ca57d3400f815395c00ee,
  0x153020000467a9b800020806a8701c93c800408039a700b85c802a08092e7007878804e0803a310009e480542622cc002a0802033029e20801e338d54002408013df0787bc802a046d58009c0802bf300081080320804e3500031480480806a37000244801608016db1dacf08062a4b67c005808006d942b0c4805614eaf000ae080f1b7000eb480600803afd001dd4803a080006d087600813e081e1ab0001a4815e1975a80036080008308000b360a96d005a08517e1000088805408020ab030500849608002ab0071f481e00a082400060802d3b02d498801e08025ab004e6c8020662114001c080098f004584805a2e6560000e0801229002df48064380000363c17c80fc51795c00144a18bc0018061334007e0801ce10b3d70805ac24a0403240802333008edc803608008bf1c5938801c01a6d0001e080cb630008ac803208027c5032f5080666baa8401fe2148e80396ab9884000a,
  0x3c15c000608005657a26c8802abec3bc00029a54a000640806779002958802610c1e4009c080071f00618480821ffd70002c0803c01000c988084093699f000010802208027d10db60c80660848b710001e080780800a67bb91d080a40812083003b98805e449bbc002a08007455dcac880121503cc02ca080197903b16081880839b590000b080c48685a8002608001af00b1c480360800df300227080160802bfd01b87c80c87f0024003c082824300014c80a60800053126c90804e42f3e400248726dc003608006f70a2cc0800e0801ba70008548010084a2030002ac803806a2a400f4082252b0003e4800e61be50008208006490b463c8074080682d00088c80a2080003508005090d50210168623630041a080364f0008fc80ac0800ae5070a64800c0818697000114802405cd3c02660a10b1d000008800a036c6c006c0805f090003b4803811c00c000608028f70009d080c4083eeff0000788044,
  0xc713cc0010102024000c0800373465a8c809e24e308000a447bac000c0b10e4002c045acc00280823327000e04804e08002bd1652b8805008001152280e8801e080111518233c809408007e11a34fc80721d0fd0001208001670d2f54806e08f95001060bd7ec00da08036ad063a30829e0801093005814803c4c8ec4001aa62de8003604fae403ea0a89380196080045503b3948066071c7000f20410a4004006768c000203d2e80004351120001e083fc970000e480309a7c64003e08003010104088022019cec002a0802abb00b31080260802bbd0a92c4800c08000c704b5b480340487440014080642700236c815a109ff8008c0a5530000c387a48067608001c145eff481462c92a0002a75b7ac00060800b99012a40809c0824cef0011488010080868000c08011fb007a10801a066914004c,
  0x800d8b03dd60802a02a7640034081039f003bdc80180bfc6400b016e49c048601ce68031804a0f8003a617784002a0805cc9013e308024080ac9d000528802637eadc00340800617008c6480122d14100060092c18d00003080540979f8001a08335ab0001ac80100d3914000208053450002f0802408006790b2288802a08060f5000dac800a01fe000018080261500291080180bf3a0001a68e3ac0028080078d00230480a8078a2c003c0233dc008c05a5a4001c01ba4400080800c07009a3480169d474800bc0801e4d00be1083ae08001c969b84c802a08006ad020360801e0a597c009c08001f70073c4805402c804006aa1a3f000060812fe90001d4807208003377140c0800612759c003c080035f035f948056034c10030c078a78000c0ae76000a00c816000080db5b0001608001010254948014,
  0x87f48c001e080023357df68802408c7c3f00003080c6a6beac043a01b07001c00803aa90021f08002080064d01dce481840b30dc019a08242b9000c10800a080003508001070db4a5000c0802383014d3c8030080021d092c0480380802c41034cfc800a0800f47251400801ec635c4002a0800665045ab0806e1228fc000a08000350bce80804808002b304fef0803008013ed0165308008084d56f00008080b45d08380006db92d4002e10b7b00068080a46900022080220849e0500026480862a6ef000120400c40388080029301f0148224a2e32c005211fc700030080004f08001a308e0b102d6081e83300024c803e09192310000288018d293e8001009e598000c08005170ac680801203ecc4005492d744003806d9ac0030040db400b40801ac9015d94801e0803299000a4080a00811545003600800c01b6480066080017500a8248020bada3c0018139e340066,
  0x3adf60039c0800c5f07c8b8824008019cf15a0e8800a0800ae7003024806608008cb005e3880e608000ad038dc4803c0802e1f0008848016080bbf9000978804e08003b306c714801e0800515008ac08018080cf7d00027080321b87ec0040135edc0018080f40d00024c80aa08006b90789588058829d58000c6a3c200056080017501f78c8004a4ad5c00d8092d3c000c08007bba049ac853046a05c01083046e4001606efb8006c0804e4f008c70800299c6740082080176305fad880260a85e4004601cb90003208000bf25450cc0840800b23a0ef148168225e9c00400726e400a40800a7f08e39c807e1700b0000a080175d005a0c80360860101000030800801d60000460b5d4c000e08024050607d8812c0800f5b001d00802e01e3fc001808b5e4000e7380b800343606f000080bd0e0002e131e140006080046374ec088012,
  0x8007b5aa82cc8156080081500a54880382ba09801a814086804c44c5d0000120879ded000034800a2326680006753e04000e08eb6f3000020800c144398001c07b6f0007a08001bb53e5ac8010096a14006808000ef02af2c806c084f2cd0000f480de3c6e38000a08008050124748042080017b031ec080f2081437d00025c802e080000b185d008002700c9c00280835b1b000834801224b358001403a7e00168352d30063a08071ef008c34813e08084f1000d208012080089f09a644807e08010a30121808014020db8011840360800420800a75094d7c807a1fc3f0000a080489b00f504800810dd440004080011908001df131215001208000c50800137013321009816ef700006202e5c001c524d54003208018c70311988054080003b080009d0a59a1004c0802a13008aa880e63de8440054a50cec002a08008f50044808012116ca4003c0e738c0222,
  0x3fa9802060b70a400ea080c293004e0880161c197c001e061e6000180813c7b00033080240814aef000d08806e0805aa1006034806408084650001bc81b2080060d0a91208066080085f628e6480c60800e7100186880460225b4003656ed10003208050290040fc80d0085df5300003c839208ba5ff0000988004058920001871be900014080ffef0001588046047afc003e100003dca4740803a08136bd001494800c080d50d0058bc801e08001bb391878807e09076d100003c81020800737074e98815e0feb5401240800aab009aec80300800355047d84807e0800397079bd8802c0712c0001844ecd000281a04c00048085770000e0800a3105a4f4803c08003f5119c1480880826e010000fc803808005bf006f048030080abaf002794802208646af00019880140805f2700d030806c05afc80018080020b00ede880580802065008fb8800c080035f0800685005881001e0806b5700f1d480920807af5000e608016,
  0x18ead8000e0800e75011674807064758c0060221ba40050080440b001e64800a550848000c06bf40019abb559c004e0804633000410834014eb300156080011b00e88c8042080058f7713c080e4080768500cb5882941be9d00024af67b80044080154300628080060800119075d24800a0802fc300e5e0801a22cbc4001e080007f0800089a3f3d10006d6dddc003a10f71000143b7a48003c3815f0001e080262701439c807c0803d9d00a41c8084080353b0026c4819408185b10000c4811e0804997000570815c080017f05521880144c0510002a080973900073c8046080497300033080ea2e6adc00ec118fcc006008020ab007db480f008025bd034c2482980804dd7002c94803c0d503c001a2a6908002a080215f07a014803a0800049080009719a281006c0def4800661b6f84001208005150051d880780729d80068081dc6f0015c880840803d750330b080c4,
  0x80078b796170805a0800a81015414806620079000081a5ae0005208cbd4002a61d958006e08010690172e4809a0800b290050b8810a46daa404240802b550519cc80740805411005294800a080008302c100803c08029bf0c7f3880501c04080046080c22f003e1c801e08135fd0005a08012085352700006c8042080161900b6b8802c080031d0785e0803408004191c3248802008d2b9b00003880ba0800e4b00b254800c02d8d4000c0801369008cfc801e080766f0040a8802e2ad7f400de080003d0e80808192080008b080016706a4ad021e24cda0018c0197f800285e51c8001e082c5a50001a4805408024cd0006e482400b124c014c1c2d94008e081f9ed0002a0806808005770055908034aba248000808000830614088040136ba800960804879000444800608096cb0016e080908b0c800002080013d00b9a4805a08006f75176e8801c1866f000080800b574dfa80800c082261b000ec88010,
  0x801b25047e2880c649a9d4025208001eb86cbd881485e44a800ea0806c770002f4807408002c59a85e4805a064e88006c0e37a000463e1eac001878629400383a3264009a02244001ec08b88bf000018817a06bb2c0008080100f00e77c8036080016f00dfd8800608001f7041f8c800a03f048003c0c62a0007a06aea4008a080060d03b3a880b845d36802400800b8d0b6b9880440800d1f005de08082080a30100018c804a080038b0128488006080599f0032ec80a20511a8003008681b500008880221b4bcc003814f37400241893ac005808044bd000c3c810ad3fe3801f80a39280318080325d012d2880120808dcb00461c80520800f0b0025508024028a2800321184ec00120807faf0030a0804c08000e31ea518803c080aa150001508036080110b001e9c800e11e378001650b32c005408b165b00009c802002fe7c0082,
  0x56d4b8003487f5a0000203b14c0078028db4004205484800f608092c300037c80b808004eb003f2480f232093800f04427f8012c0803b9b00041081ce0800b57009aac80a008001eb009c3c8024029d3c00180800ceb006a5c800c14d0b400180802e3903ba84802a0806e95001a4080260800949857314800408010512090ac805a0316080012080a141001b6c810208a637f000030800c0800ac104099880b60802e7f016244803a08936cb00007881a67a037400f6080103f009b2081b4060048018c0800751004ce08032080150b0ab5a4800c0550040042066ca0000c035b88006c728c5001920802975030b7481d4ac280c000a01ad9000326fe00c0036066a40000a080d82900059480140801981001d54801615a9f800380800529008ae880dc080452b0004b0803c0800a855c9478802a080003b077c94801e426e880024080015d0800283079f21005c,
  0x80655700ecf48012412b78003c08011c304de508050083e8a3000490803c064be8002a08005b3018bb480400800c111d3a3c80720281a0000c080004f0800371086bc9000208002590336a4801c2a02c4004a0b9d6800040fbf700050080074f266930802808003e5015b40801808007f70107d080143679e8006a08333fd0008dc850c080349d06a57c80700800f6700eafc8050024f64000a08063ef0004c8803e085e54f0002a480f608018fd041f0080461426d4019208069b500417081b005f0d00006080201d06d95c802006aef40006330f380004394a1000141786280078080f9fd000e68806c08670bd0000a0800c42b348002a0801181004244802809ce4c0044080119b0017bc800683b5100018998e60000c08001850091e8801011de88004e26616c009c26a12c003c0a897c300000c81b607f410003802464000840800bdd0097188198,
  0x803d790004a8804e08002590162ec800a080015b00ead881100801ec106e0f880164e8304001208019cf004398800c080c3b5002ac080541284a800240821b75000b70804a08000d302016481002ce29c000e0804f2d000b60816e080013701199c801c0779dc08540828d8f0001ac800408020ab004764802c09c64c000c08041ef001fdc805e026190002a08020fb0026ac801210000254b1de8802a04275c00080bfc8c0028080292300b394800c0800bf53cc2c480120800a131e9dc88018080229d12a248801208b9d4008408036610042e48032c516580016080310301d0dc80240804717000564802612c958000c08002e30d93f080220800ffd04026c805429532c000c0805d6700927c80080a5b8c001e08023630009a0802a08001190f82dc808e081d771001230808a02bc8c004a0f0218008ad227d400a805503c014408003477e24f480be5426a0054e039cdc001c,
  0x804f870203e0811e66282c022208001c12f742082d0080001d080067909600102600809c6500484081ba0802627041fdc80480801aab0056ac8038036f34002408001e701bd0c80120805e69002ba08024080c595000218803c080a76b0098e080100801c33003a808044a96748003c08331f9000080801219029400040705cc00383a9094002208039a7003360800ecc07e4002a080443b00e0b08016061f7400980aee6c000422695c005408002770d3e9c80b63b171805a089e538001c0834d3300054082a0052b00007e08000530800071bac80500126eb1a0002c0802f57005008803c0801ef700c130803408008a50033a8801208b3f2300009c803001d1b400200806e77005ef4804c38ac9c0014081fe4700028c800608022bd000f0880220875aed00008480020801fe1001090801c895278001808001eb027e88801a0803c0d006bec80e8080121d00a80c801434222c00282ee4ec007a,
  0x1bdf98003801dc68001208ad185000034800607d0480024080dd89001540800a52f1ac00020812a0f00332880d00807361009d08807808031430007f8802c0800b1b3c5fc0807e08564c00046f5844003c9fede400d255f3e00486b6d27c00020e9470034608001bb0340a4801a0829a0d00007080100800d4f1704908044134428001c0800067948db0804a0802047005f8480a0080009d034f2c802608011ab24fd70802a913fdc002438683c0018167cfc00420801bef001400802a023734002a080211304f1a8802e080022301f7348026080014b08d3d0802a08000474741cc80300ba903d0000048010080bf6b0040a4808c100001d080003d43c5d5001c027f84006e0800b7b1458508030154e10000a080118100ac44806808011a511b60c8040100004782686c80020812973000988803a080410b002f4c80140e2634000602a2c000424fc5a40004080335b000bac804a,
  0x80025901bc88805256f64c0002080274d000ef080047e9858007a081e97300097480a880062c01860802e1f00447883726a700c0354080858700829480781fc94c007608081af001ef0802c1ff7a8000a289dac001e08009231827a8800e25f2dc00640800035136a1c802a01b7b000127c740c001402166400ca0822e310000f0801e0800511005334803620821800500800a9f0024288004080136d01854080320800cb9002ffc8034080044353b1dc8054080f52100027c804a0802485055448807007f3c80008beab88003408012fd00276080120810187005bd48006785130000e0800ad90056b48046080227f04b378805a08033a100122481d0081db1f0013fc83fa08004cdbc28c0805408010f300da88803805cc3800b40cd6400142080099b0136a4806e090746100002080583000003a20990c0c808006490244a0800a08222a7000834800e080b99300395080040834a650001088060,
  0x22750002a0811f6f00076c804008005ad01b41485a8080d5fb000d94803008065b9004ccc802239fca80006080230b0950c480080813dc9002f848052073578009e01981c00280eba1c003e0800cb301d7e08040081058300072080b459560800504f7eb8001208022310824bc8012080a6d50009b0800408032cb05e3c880925661d4003a09197ef000030802a0298ec0026080049d04a750806608005290ce84c801653dfa800aa0800167080041b0375d5004c99051c020409229cb0000248122630760001c08000c7023b988026080046313b064809a085869900022880c6582aa403c829a43c00720802c2f0005d8807e2ac59c0048080494500653c813c08001df06aefc804a0800dd5004e1080162d48840008080018d58d5b48028080031d00516c80083735ac00460800e2f02d348802667c57c007c080035528674c803008016d900648c80684355cc001c03786c0062,
  0x53471c001808038dd0083ec80900bb96ad0000048030076994003a83ae40003ebbbfd40022080238f01200083a808008db065c70800e231b8c002408dff40016c95ee0004e08010932dda34805011ed24003c067afc002a025b38002e0f8e14002008039950027ec80640803dab0266c480320802669001f90804e42e15c00a60804115001728802c0cb510001e0f1fdc055c0800dab0bb83c80140801b6501a6e4800c08005fb049894810e0800b5d002140801c090fd8000c0604b0005c08282b300027880d0080448f0193c880243d86300084081b593000168800c14af900002082a4d300059c80b208320b70007388062514c6c001ea84c8800ac08a2700026da122c003a0800a972411d080987df5000082080078d50e164813808036af04418480140801069158354801610d748007408001e7012bb0800c08008512816788024,
  0x8008f90022dc80240808b070021448006a2dfe8005a08004fd14831c80220804021002100808c0800c2f0036c880544096400046040e3c00120861f00068106340002e0801337004fec825208000a32559c083ec08018f5026588806008005170a60d88006081956b000794803c0a3034003008062a5002d94800c081c6f700107c835e08025f7001f5080142b3bc8002ecdc2e400b608002a10494808012080002b05660c802808004070084b4801a5c37b800040803c29000510801a084072f0000bc8010080015100dfd48026080098f661450800c08001b1080030500e679004007c09800240800df3141f90800c081270d0002b8800c080c499002520807e0802c2301b77480c00801357001a648230080166d00b2e480b2080006508002cf04c0e10080c150a003c4080035b0093d88002080127314a34c80421dd8f0003408004d5538de8804e0801d2302c0c48036083818b00066080420800b9b216c54826a3e8e78007e08002e70093548014,
  0xa9ab3b00000c803c1e4eb4015008012fd0266dc801405c9fc003c0f097c006c0ad414000c029f3c00541b5c0c02ac0800c5f040bec81f20800ddb005b1880ea08056f300b4f4805e08034450051a8806e6c0acc00062b7f3000041e2538005a098b9170000248090080068305214c8060c88194009c0800d55001bfc80120806dcd000af8805021a8980060080259d00fd888018082af5b000158800608001250298cc800c082a8b100008c803a5c42100216331e24000208070a50010008018079430003c080109d002ba8800a0e7264002404785c002c08021950011fc80040801b2f0021e4804e0b5e00004a2715f402da08000290f53288312492b7c002c05f56c007e84b0c000122f97dc0046080010f64be10816855cec000660821d0100012c80320804ee90246d0801e100000d08000bfb5a375000c08022ed000a7c803a0800665298e48803e,
  0x1e6e0c000606da08004808008f90287f8807c08001670800281009f01003204481c00c421d0a405a0570d1400020901a5900001080600825b47000ad08066081fa6b0010f48022080009708007cf02820100140ea1b80112080dde70004bc8038080026b017e4c803013a74c003c080ae8b005b24801c08004a900fa14801835ed7c008008002ab0d940c801208af5070000a0802a08000891292e48160314cc4004e08000491764f08062080032b039404800aab3d08009e1d71cc029e08023c50515a080e6080154100106c8052080013710e690800c080010d0800167013519001a0cd4cc0118080007f01e3e4803814e24400063eaf58004602d56400026d17e801240803463062b2081be080102b099fd481ea09849000960817aeb0006548098910f7c000a080006d080044f03ada101b008000f17eee80809c080a21300ebc8800c01eab00008080002f123fe0805a9cc41c00c008004a904adc4804c,
  0x14f784018808011c30b165c805a08011ef14965080583fb5e00024080e55700118880ba037adc000e0386c8001812fa78001630adf400020802bcd00051880fc08016071804f0801801d080000c165968000c9649d00012080383300f7948160696ef401d4080041b9513fc804809934e700000c85341a91b4001a08001e704c978804805fbe8001013f9f800185856a8001e4d11d4016808009ef8a243c80da084d1eb0002a88070080021d0dace8801a0ffcdc0016080296500aa2880263d94d4000a01f788001a056e0c00361a487800060840bb50000948028080172702499c802c0bcce4000c08b71c3000064803608047b1009680805805fc100056cca1d40126035af800c408058a300c930800e08012b30024ec804e082c3270007a8823207062c0024080042700dca4801e081008d0047d0800c0800683009d088002,
  0x8008f500fe7c80080800a9f00763c800608004e1004318800440c650003008001e75095b0800211f8f40006080026508fd2080f6d24ec4016e08d54ab000028858e0801fe70bad54816eaffd600034c8ea8800140805db900a190801c06f2b8003e18b1f40076080038b02a0f08090337950001a08016130019ac802a0808d710003e8801c08a411d000030800e0803325052cfc8052d59ed0004208013450085d4801e0719d0001e0800fd30f2cc4800808509230000748004080058f70866c808aa1ede8003c080279500717080481dbda0001a0fe76400640800f5900a68c8042080011b7bf5a080185b09b000cc100002b08000951fdd19006c08000e312c3c0801e0806f850005648012082646d0004e0800c080024b34e978804408132ad0029c080280800251023d90803606810c0012080952d0009608098080152500ef50802a0802bbd05fb9481840800115077e1481e6cb51e80024080032900984083f6,
  0x80f35f000d688056080286102bb64802e03a860016e080020b08002f901269d02a60807fc9001a58806082924803f2082884900009480fa0241200008081cd9900083080101f14f000380816f1f001a80802208072770176f4800ed1a9e00016c2e914001e08155890001f88026080387d000764803008001c90095ec80460800f0b002580807a0807a93010d8c80c60ee70000120800d0f6ae11c803625c6700066080458f00a16c800a1d1630000808021c70cab80800a63468c00a2025b1801142000003080000b50000100c808000d358589080b80800065068d00806008012bf056f4086900800595033ae08036086188500006c803067a7e400440bef3c004e01af500004b94138009226130400220800029066840801e08004cd0030e4806e08014b723b98880240806c290002e0802a080135d22f18c80180fb0d400b408013f9017d648018082e9bd00013c801808025cd0394b4804e09b8480022,
  0x800101034a5c802401c51c00060800aa9009ad880700802947011358802634e3ec030008004190043dc813c457344007e080160f003a98802c08141b90002f08040043590000e1f664c003c3ccd84003011c20403900802d3b005c3c81c2115d380030064ac8004010000112afb58800e6d337c0034080015b8acfb4803c080050b00e754800c0800329071454804e20cf88003c08000e566acb0803c0b0298002a0800161010cbc801e08049ab004ae881209428e8001466f5800034082dfbf00013880920809a570023a480de6206d800402b831800623525bc0016080a649000858806c08000bf08002a1033991002a08005cb53c34c8012afd838002413f3b0001a05821c001e083a8f10002c08012ae9ed4004608008e13a0410802402566800c00800871077ad880da0801ff30a3f24806008005a702dcdc802e5db178002a08338170004bc801e,
  0x138b4c003804f75c010008006d912260486562fe870001e08b5d110000a4808e080e07b0008288030080028d08551880120800ae703d02c80440803fe900cbbc801e1097b0004608008210108cc8138080d4dd00029480141c3324000a03a458004408130190020f0801e080d925004d1480069409d800a6080044301ded480c8080015b042464800411af84001e0f7188000e3ed9a4002e9a995000120801a5104a0dc800208001c15079c8803c0d01f000460891ea70000cc80420385e004502f9940009608002ef00f8c48042080326b06fdb08020080018d00e110800a08038410028a48066a840b003c60801999003c3c804a087daad000070801808068b10012a0800a080103d006c3c801a0866080064080cb650006f0803801c66000c00819991001ee0800a0802d9d0087cc807808000c10778d480060801979001890800e068464013c08bf3db00006c80320801163002a38801e,
  0x800329571fb48046080277300b820803c08008bf120f7880d802185801b010d08800e606ed34001217e4c800240800a7f492ce080280802011014d90803008005ab083af0808c08197c900021880101c7d78014a0801e0117673c8192080102b00708080cc08316fd00022880d80d4e68000804278800480801ab9079a18802a0800f07143d44804e0800a49026e588084064f6002040800c95038228800a0804e0b000ccc809814dfd400780800a61016184807c0801f0d0031a481f408c1dc00460a6278009c08018d90012c080500803565009ce08048080157f05f9f08006191efc00828998800066db8ae4002608011c300198880ba082cf170000c4819801d0d4008206a440001a17ff8c001008011d700b91c801210ae980002466e74001e072fe8000a0801613137ea480240800407d2387c80541117ec00540800da3001e6c801a08092470021c8805e,
  0x82410f0000b4803202dc80005806369000240b92980014080344501c72080240803c43000fc8801e0c0fbc00122796f8001603ab24001808001b7080071300bdfd001208002590535f88768dbe26800020236540072080026500ff8080180d82900088085e87f0000c0808cd740f8002e0801357038ff480026f07a800060802653002474801e08e48000ba0f27d400183c880c0016080004f0b26b08036080b63300084c80060801381002d788018048a38000e08061790038fc80280805c4d004464808c06bfec000c34bcdc01e408008bd001d1c8086094738004c09c000018e2aa5ac002402509c0006573ef000062bd414002a0d8110025638627400bc34766c01ce0800191080025f0a8bb10070080062b14b890800206974c00fa0801147167e38805a0803cb50029dc804a08038d7051ad08046080187f07cbfc802c,
  0x8005510a824c808002777c00fa080002f0800515079d11001e080008308433c802c0c30d4000adb05580014080028100d5e0801802a59000345bed980014082418d0000a08126019bd4052c08c6049000024817c07e7540154629934002a975888000801bda800240801aab00385080dc3e3f580026096122500002c8070b2a2ec003c0800a1f00716480120236d000a8080406d0556e0801213647c000e03c9e0001c536808002014a5a80114244c4000ae0806ceb0054f4801c081cde900030c8012080358d002628802008009ad03987880ca081173700036c80380269740016078258007a0853dc10001b482621001a003621c90cc00ae08000fb0a5c40816003be8001aa04bec40012080031301c848804808010870c0a088050080517100fa7880466039fc00020800e3b03eb78809646d5b400060a334370000108016,
  0x9d4a68003408002ef0d5000827e128edc001e10da38060c4d6b3000c403d1280006a1d90c00202e4e6c000a4a4d9800140802a730485608064080d03300217880140b1f7000460800751182e2c800c047c4c0042080016708008a500b47900180803277000eb88050c877480040080b4dd001458802c0836c3d000520802408007edd91ac880b804a4180012427674000815f6c4001802ca34005808001cf051dec801e294348005406d6b000e408043a50176e8809e0800ae500c9a4812a08004690046f880f6c2091c01d0312104027a0800161023bc881c27ae62c00980d6ef400240333ec003408001eb038d3c8026277108004e05a3bc0006050900004c0801f97169608806604f4940050081e76d0001ac8016d73af00032080acbd0005e4807e06de7000180a004000a0080b885000600804e,
  0x80f9a9000368809c2991e00054080433700068880886b9a1800e0044e4801300800641080080f002f89007a7449ec00d208002a19a1e10804e35012c016e08045e3002d38800406b190007e821c64000608009350018d8800e0800851009cc480461a6c40000e06e644007e13202805b876e09800400801c990cc2288012082a5750000b48002d1405000580800175080018518b82100d4080316d073be8801209f264d00001480a20811557001c30807022ef300056080591b0269e48040bcbfa400120804633020160803208b45e700002c80704da36c006c02b89c009601cb1800e60288a400167f5660005a080163d00a40480600cd2e4000e5599f0003c40e00800100804645000ca8806226174c003608001bb05cf9880160802507001044800623a6900002080059308c38c803c3b8a24002408077e1001ffc813002c5140062,
  0x803d0d0073a0800c90cfc8003a0806539009f9c80028504f0000c080686b014dc880b20801d2308472c8030080d481000474802a089c413000060802608189f50027ec805e0824faf0000d88012080016f2108c48006057fd800900a6e18006208052ab0005148018503254004c0d66140044157c3400cc10e274001c08000c7080061701e8ad00840803d4300ba3c801208000bfb50ba8809e098eac007208051e3013a78801208001eb01a2ac80821cf11001e208070ab000f448178035cf4043408000b3080015b03bfcd0094355e8400a80375b4004e08160f7000d80802a0801ba7023d848014080003b080004f1499fd00b80eafcc001e0800175009e28801a08192a70008fc8012083f761000100805e080c88100018c80440809ac700024480b8080269b000774806808007090090bc801602fa30000e0624ac00042c115c002408027ef00c8ac800808002d7082b348042080215f00ebd0805e08004ff003a2c803e,
  0x261a50000c080003b080022d47d769000e3723d40010080cf550006cc8078a828d4005a080013d214e18804845caf8009604f974002a8076a8001208012b500444c837a1fed30007008023510023d0805a08004bd02b1f4805608002ab2c15f0803c047518001608021b300105c801e114f3000f808024b500488081f808007b5002e10811215e43c020a080015108003f50237a9005a080027700a08c8026083d1e70003c8801e43d9b4000616f9700024042e78002a08062dd011b4c8030080036d0491ec8022080092500a890806e08c524006001bea4003a08031c7000fc0800208003558015748040080da0f0046d4801808002a10067a48024080006508004490cc51d005a1025d000a8080007105664080c88f9bf0004e22a59c002a03b840007e02c6cc0072080439300d3a0813c17bd8800740800b2916b100860a093a44004e0bbf500042080108700b8bc8056,
  0x800f47001774802e08024c5000ae08024033e280050080023b0cf0588004081001b0003f0803642513c005a08001c900e1908054091f68002602443c002217bff8007e123a2c04d010dbac010e080191500b7a080ac08001370b3ef8803c083e5750006308042080009d08000b5071ebd00120d300800140872c0000601dc9c005e0800dc71c00f8800208072cd0024a4802808003a1003f0c80540282fc006013f8e4000835c63c001008638c3000144804e07b9f0014655c7e40034080f88d0032dc8054080014b01a64c801441325400940d04c4001e08008e900220880b00800cc79086d880dc0801aa70037b08020080481300c53080460525e4005408001bb08001e700cd5d00120803941033a388042080109302391c837a080af09003ce081da08001d3082c4c840e42dc90002a0b88b11000004804201fd78001e33b05c0034456744000e0802ed3009cf88004,
  0xdab74004806dbfc00120803c35001ef0805408001eb0141488014b4670002f25f4fe403ba08009f5025ba8809c0fc69001f8081387f000a80806c08000356d6a28808c080019900a6908004a3ab980014080b1bf00a5e08006080055d0dc0dc802a282a00006008001af0800209075141004208007db00947c80240e1014003c090587b00001480480f3dac00465365e0003008009f7012480803c08006b908ec38800e080bb690001b4801008010f105c8148086142340008a01b8a4001e0806c670092b0807608001af06165c81c20804b3b000f00808a0855d0f00006c80fe0800c5f0012b081d8045b40000e04e22c002a6cd130017e1a14ec00f20f02b0001c0b9ce80002024d84007e02c6c8007001b94800e63b0b1c0016080cf19000120806841c150009608b540900001c80c008212e90000dc804008024a1001ee4808c080125f00106c8108,
  0x8016db0009e0858c08160b100031881046e0600003a080069d61919480089842bc00040513e4001e080392500079880ec1d76a000649bf088002008976cf0000c8803c0800283dab2e0802808010af41f910805c080244d0185a8800688eeb400ca08348dd0002588026888a64000a024bb80038020b8800040800dbd0937e080660900d9f00003c8248080dc51000bec82bcba0bac01be0f9a1000d080ea70000608012b9001b9c8056038c4802ac0800d2b19d36080900b4ec0002208023a700077480147d4c1c000608009a3002c7880104582c8002408032990023a0802a11967c002408fd3f700005480020801367019dc080340e0dd8003208775f30000ac80580805ae5005334803004d7e4000c08272b9000b7c801e8e6110005c27adc8004e0bc2dc000c47e18c00160674b8003ccddb8000120800419c19e84806c,
  0x1734c0002c08019b51464b8805213299c00080c29fcb000004803a08002ab0a5b4080140800b89028c5880300805c7d0003c880280e4078000e08108af000fbc816801f0dc00e44de3c4000408012290041f4807e080003b06ff90800c11de280020035a38009c053b6003a2770c2c03060802239000850800408028130098b88032080553d001294801608006fb7cb8e88030080fe2700013881740800ac1033f9080360806719006ffc804208001b766be80801e080050b0030fc800e285508001c17d8d0001206e58c005a0803a1f01f8d880480800239012d38803c01dbb0006050ab70002a215e440002208828001c08016a90f6540804e080149f001a4c8020083cf950001cc800a080185500e790803e8a3524000a080a457000540803001f4a0002a085c6870000cc80b0081b2a700016c810008008dd001c74807e080008b0dc7d080e0080066505f8f080760b0c4c0032,
  0x842ead0002b4801601d148005408110c50001508014db7e68002a080a2af001c3480580ed8c4002a08025190d809080140800dbd0030e880cc08ae77b0000b0801e1217d4004c08570ef00012c804e080279b017040801e080a42100024c8002080003504d300800a044dcc00080350b40066080044f4b1810803a0282b4003c0804f8502f9dc8258080022301bdec800c6afeb403900800f253d5c5481e20804e9b000998804c0db42000025ff9e40034080d37b004914808c1de7bc012a080335f000c78806608003711017cc80080801a050b4b3c803a819f4800260952ec300002c8066083860001e0800c5f0685c480040800985bc99ac803208020ed000a488006146e3c0066150da00006b8e8b40036203018008809c5d9d00001880ba27f744012c0804d050013a4860e03a87000040806901001398802008024a100093880120803c6b000b44807c915a740006,
  0x88b94007c250d7c000608057b500598880aa390cec002208001df0eb680805608009ef01831c80de4b9b48003008059f50030988016080cf6d000c3c80140802923032ccc80ba0e555000341c9c3800a44fe4c000600b0680005a08009f701c19c8004342324004a08005f30e8e70804008017ff000b1080920800d8b01213480840805aef00689c80400d57bc004e0888d1b0000488020080918008a0800065080006d039acd062405f48c00cc020e9c006608000c5020648800a179ae400480800dc959abf48012c7ae20001402cc180022c2b23c008602d09800100801c090022f880366aeef400202f49140004080328d00093c802c0800fb3002a64811808000b37b3b7c800e9f90d0004c08018d90021d88072080008908b1ac803e0809d2d00497880c40803fbf000a50806c08bb0e1000018801808000e3049068800808022b70f5668801656a24c0014,
  0x8012df008c58810a08001af059efc80ee08011c501ebe88074080250101ece081d20b14a400bc025b1c004203968000107110600048230df000300803d7b02247080864874bc006c10b55c002e19ee10001427351800160aaab400321afd38002258b8c4004a0a86a0009008085eb000380833a06963c0038080006b159f94805eadd1e001b80800259080041900bbf1000a0815835000b348006080055d00549080cc080146b0550f8800c08002f537c2608002234124002a0cab8800cc080330704769080a0089d30000ed77ac400eeb54e3800fe0807e350015c4801cb3aedc007465fb8400061092500024080009508001a51c8e790016b4045c000c08005510710c480d208009ad0016e080140821d510008a8821c03b440059e081c4470002c4806c080004f080019166fd8d003c4430f400260a004f7000008804608181a90013a48020,
  0x1fb400028081cf6900039080720c771c0038077d4c001e08009f700e020843e070c24002208022bd00a86080120ecd3c0038027e44000405165400c6080044321b628801e080022d01a784803014f82c010a08008a5be7f68819e08331af0002a481f608000bf02f76080ea0800ddb00e9dc802408000616d662c8008217f540006082243f0001d88024080045d0064a0803c1f6d78001e08da7c000a0ccfd80054a15d70002408058c700043882d2059dac0280080580300059480260875be9000028800a08052a50021fc80180806d39000354806c08020770022a4800208001df0171e880540337d0000a082e1ef00045c80140850bb700004c802408002576845cc80120841b0100050880b4251fe00100931e6002228754fc006c080085102033480c6021048000e180000da6c12c802e08017cb007080800e029a5c00360a3b81700000880660800623002954809a,
  0x80030508ba408008080002f080006d09bc310070062fd0001208003df003c3c805a02a37800f008007cd0052f880780800709024888826a1da48c000c080188f17460c80084ac72c000603d0a000607aa6200018080b90300017080240801f0f000e38803c08016bd08c4108036085d75d00019c8012080741b011320803c0802443006958807e080157f0285ac8016080244d00654081f2bac39c0216080028325fc5080380801efd009bc0801e02299c004208020fb001600802e054e34000ec18d580004080111501a880803208e744004872955c000c080008308006070432650048080b6e1000bfc803a08001b700a3b0804808001998f56208074042ab802625127b4031809963cf00000c80021d3b000018080281f0918108034258258000e080101f000ff480060804c1b0058c0807827f650000c087b317000158801e62aa3c001653691000b454bf58000e08025cd0a4d7c8006,
  0x85dccb0002b480880c807c004808058bd02b5fc80fc0bee84005a6132c000140804ccd0028a880480a8968000a6a431c002649221800a8527b780058080028d007ae8802c08002230555d0804c08020b90195a88084080098f002490803e088486f00010c800c08022090192d4803a28531800803091480342080526100863c82d00f8bcc003010000a303556c801208001995f6e008034c8f92800120814d4001208059b1017e50801808001df044be08320186ca0002e080078d22cbcc805c044bc4002a5da4980034082170d00009080380352a000180803d3f01e2f0801c08008050112c8804e09f3e40018086a5400087c70d4003a08004691c3158805c08003b3006dd0800a2938a40096019ef000c00803fdd00075084ec16d808000e0e620c000c0801d7b070594801e65a6080012a5057400160800aa90016f8800c,
  0x8002d7068e90815404d4a8011c9954100042080016706f58c801c0801efd0169d4803c080406d0004448006080469d0140d0802a0801697003bc4803c03a9bc0048080062f040a7c827e0800a85006838819c1ad72001108aa18000243c2e1800220b15040026aed7f8000a1d4b7c0050b1f6740016cdc9c8001a081228d002134805a0e88a0001c080013d0157688056720a940058080a577003654801208002b3014b688584080043f00832080760802ac50a701c803e0800e8f07be48806a080060700531c807202dc00003c0804c61000a08802008004a90cdaa8809c0804b59000d708064bcf688013e080010d0498fc809655f4a0000e6f758c00f60808dcb00333880366a935400101093ec003232de98006a0801ebb014bec806e0452d8001805f948006601e06400c6081fa110000b083ca01b3e4005a023ef8000e,
  0x6995c00580761c40054080052f003024801201a4d8003c081387d0004e080a209bc7c00621f41e8000c08001cd080077900ce01036408006d30785b880b4084d4a70003f0809208002f500a9fc810ed36130007008001cf080030501ce31004a08045ef021fec80a06fb304000808005bf004184801208011390223a8802a08030850006ec80e80803cc7040f5c80080800c0b01da348066080127d0071a8804c8f1510017608756c00d60794e800b408000831ffa10801872c1e0001407fa38002410000890682f080106a143001163907940046a97628003c0802e85035a6080aaaf9d240058080077929ae64803e080017f149c6080240836bd100029880280800c3100ce28805a080aed1005e5c81620c1050025e02e76400860a512800600802ba500b91880f011520800a20802627001f04800a100001715da10802c19a368005e04ce24002c08001390800557010ec5020a,
  0x7d70c0008080ebdf006f0480b201e6000056080d5b5007eec814a080310900094080220b49b4000c0801d95000e4c8012080041903d5c0801a03278c003a1d1e5800bc072e2001e408003b904a1d8806c814c8000aa8ee08c002e1d7150001e093d39f00000c80b605acf8000c081267d000290802e9f624c0014080d74d002cd4803c3f6a1c009c062b6c03107bbe440006080dee30002108012082166d00044480383d9144001e0800c07006b2080460803c8504692c802a0804043001e00804852cad00044080872f0002088082381e04022a0802dc70287f083a804e5c000360802bf90028c48040025dac0018080860f004c74801e0800493652d28801e08923bd00008480327a45f800580800097017688800c08001eb2f9e80800c8d14e8006201a12c004c35835c01a60801105001f4080ee0809f8f008d9c805c080023908004fd0082b5000c,
  0x80be090012ac801c080075730669c8032037e5800423673f403460659e80002080240501ef5c80b20800bb7027960829a080473900069c80d42a2e34002808063b3002f1c825208000890800443082891000e0618f4001e080021d0b5ac880480825eb50001188046033c84009e3d35a00048affc30002a174df4005a085858001605502c004408008bd07976c82e60803551000a3880b06867080004080351d002a608038628e500070862890006e08159b30000c4800a08041e702cbe0803008015bb025080802a19a10c003c080003b04b50480320f5a100030246ad001242ac1380156080c27d0002048420c37a9400083a09f4002e0d3110000e09dc0c00821d3910002c0542c8006c08003ad04970080360235cc00180de26c00340800139429ce48336c645f000980804243004de0801e8c474c0058,
  0x864afb000190800a01d57400da185968032415e1a000060800f95044e4c80280804f63000954802a082fd170002d080a826f22000b0080007f08f000803c0802db50008f880b8081a7050002b88066565734000c05598c001a054d00001608d179100003c8008080083f001b34804c0815e030009e4800808111ad000574801c08f51a700003c8002088ba000be0ba99c001e080079f042f78803c0801021006ff0800608021f50403a4804a6e9f5000fc0225e80100080025100b74885e4081cc0d00155080045f2848000605787c003c04f02c000e0a88cb5000008809c8ae77000b808001911506008026100004fad12cc803c1bf6ac00160804d33000930805a080042d1f2fe4808c7be53c00b20800241007260805008005d10ab7c0c04808009fd01fcd08010410490000c4aeae8000c0801eef00d260802a2f255400121ca7a80002087d68900005c80d8,
  0x8011270af3f880140d7c00003c6ee47800541aa7a0005212d98c004e08005fb18d3e080480800a99055b90801212b8d404ce0800fd30120f0801e08016db051abc8014205f4c00720810643000788801608008cb06e73c851008000d3059844801804c22400505f4dc40006083f145000320807226f3d4002e553b60003e0804c0100041c804e0db7b8000c080af8b000d30800a086a0eb000144808412cabc000e02a358000c080062b030ca0801e08042e30063ec800c6aa9fc001c44c76c004e0833593000048807a08020330297ac80cc99b0b40046080091d19eea080ba79bd8c00080800b9309724c80100a04f4009205f528005a06b7c4001e0d0d68002a20b10c006c082a22d00006480120806e7b0011488034080035b0199b080540800b9b00dcf8801e0800649071b8c81be08449002500f2910003804b4000048,
  0x6df4c0007c6a300800080800301b1cc58803408cc10005008000b5080020b0618d1014a08087b300041c805a080f319000328806a080021d080039701d5ed000c080e25b0004148026080008b0e91b0809607a0bc00f051935c041206a200006e0803707000994803c46237c000608091c10045e080040800337130f98805c080227500af6080d8084c17d000410800a0800083080062301ffa500080809e3b00106c802e0800371110d30807285448401aa021a680006364fd4005403d8fc005a08018b9014310803208052db01288c802205e578004ab9a8bc008208020890aeed08050080010101e830867e0eff5c0018080493d000e2c800449a544002a02ddc8005612d874002a0802b27007898800a2755d4007e1a73d80002079b1c0040080ee0f00264c804a3fff80002a08004931ad77c80049ee11c01080807d3300444c8048080007f1d6a3c80a2079d40000c,
  0x24b83c007c0803d6f009ef4803008818d10000248006084b9ad00018080900624600014118b580034080458f000330806c1cedf801b077446806140810c690003708112080588d0008948030080d3fd00036c802083db2c008a0e5198000608a177100005c800a08069c5000288802c0800ae7145b20804808006f15ebfd0804ca3fbd80012080290303828c807ad2686000360b9dda5000004803c082b2650004b48018082089d000184805e02361000380803d370007a0800c0801bf70033b8803604463c0004080010d011c04804208002770238b08036080e917003e0480020b40a0034608001a302427c813202aab0007e022704000c0800bc300456c809615d95001d4080153d00e08882ac08fc70002607a2fc003c023f740048080892d002bc4809008009eb039c9480365cd650000a0804261000e948030080b6b100639c804404918c000c0800b5146b004801e,
  0x1cdcc005a0801e8f00190082d00666200310067ec0001408000650fb168804602028c006e0800d85004670801238195c00160808d370098a0800e0821d850003dc802418dff40054257df400400e0e8c0096080681700169880027201cc002e08088210057a8817608000610b72a481b40800a311ecb34800e1a4b98001c0800517af3aa0806008010c12d56a0800c08010bb1159688020044ac80006c2f08c00420805f27000338801c0acd400020080beb1000e80825808022730270d08022080160700516c8386080016100a28080ac239fb8005c08001b12731308006108a4c007829764c003408331610006b4802608005cb4854408016054b7c006c06edfc00180285fc003c08083ed00066c80120800eed1b8970801206903c008608001070377c0803a08413e100024c801a0800c413c2228803c0f63a000a6045fe400180801b25001d948020,
  0x472d9c005808004fd0086c48008080062b007984800a08085ff00cdf880140800557074e9080ba0801d35118f9c801808afbd90000a4805206d4e80068080198111897880240800f7f0018108046080d6430001a480b60807a7d0006c8810232bacc004e2dbbb8005a02bd0c00161cfae8002a18fad4003c241c8c012815967400160800a5700cb70802a50c0dc003e080080f11c000800a0c978c004ecb709000060802b2704047c803606dcc8007e08000671902b4802a0fa66803a216031400ae08023950006a880247cc4a00012081b5c30008f480740800655003e3c801e08102fd001b88813008000a30b5308801469a01000060801a89013094800a02c2b00014023878005833ef5800c823fc9800700801613000fd88012c003fc028a0800aeda904f0805865bf8000140801319029a68801c3506a0003cc9f348007a,
  0x800943218d64801e06d5a0004c6b3898000c045090001e080f78100591c80142a0e24008a09323800120528f4002e08004cd004818805a232254008003c7fc01740801b2f001de4843e0805bfd0218e083003ebe20003408153e30003488090080014b01dc88800809f4aa100000880240800fad1d8600802819b0300018080001f0ece808006b8ca9400360825ab30007c880323cc46c0094080015b0116ac803e08022e50eb100803a36987c000c08001df07f80c800c4a5af4002608066f5008e70800a080121f0404dc8020068c8c00180802681000a048070c76cbc003c08051d300ff3c81020a50900074080a22f001868800408000bf023040803e08015432de7f480460281b80002024634004601d928003c080010f080060700fbd10300081eb0f0000f080e008005db1332508310080999b004ef08048ac56c0008608010bb205a1480b808017770c1fbc802c,
  0x800287080059f0063e9006a0e25240024080972b0013ec81e80800511248014837208006f74c0e28800aa5533400260893b0b0000f8800608002e7006574800402bfa4009008003ad1358c4800608008216a2618805401b690000802dbe000040800f47004f68806e086dced00002c806a036b28003008053db009dc8802c257750002e98def400a2133170003608007e109972c80300a721a900000c803804bf4c000a088a50f0000c0800c080018d0d76b880301825c8002cd6ab90010c080468d000f7882100e164800861e694c055807e6bc00280803145000a8c804e45bbb000380804be3004ae080400824a0005008026690068008052080009d9b6784803024beec004a027568006a0532a4001a0800773012220801203a294005a08019cf0090688010056fe8003e0801237431da48034030384008c0803df301802c800a0805989002748803e,
  0x8004ff4b8898807a17ce4c03400808f8300225c836c080095f03c36c80507926640016080006b097680802c0800f29024268802208011474ec33c802c26e5ac002408045bb03e4bc810007d2d4001a08bc779000050800c5d8a58003408023f3000b10804e080014b5055fc803ecbc9a80072034804003608024fb0f9158801c08008ad0077108086071074008809638402660802b6d012a1881320800d5502e25c80f40800377073a3480241ae71c00120808b0d001b90800e0800af10ac22c804c080045dac265480f20800f5b0b132880ea081fda500010c818c22b08c006c264aac01120800139115830802a0800c830100ec80060800083080017b0c0b7100960800bfb006234802c041ffc006408005090105e4806c080c4cf001cec8026080011501130080160800905001a4c805001e364000a08000d30424e080246cb8c8003c04386000562bdbb403c03e5f04000641bd380030,
  0x80035b009cd080060800373031f9c801c0cf35400a40a7d7c000c08736370000f4800608007bb003340803022c120005a0adc84002a08010792aa0a880963e998c000408a870900006c8032057340003a0da9c40030080082300371480260810b9b003aa08088074b500006c985ec0036b8efd800180801d1b0032e8809201e7ac0078080833301055c802e08003d1014b68804a18343c00940802195002004806e08023bf03de2080ac08136e5000498806c3669f0019a3c4f7c00120801e2f1734c880b20810a830002f481ee0800aab004958808801f9f800680801763005db880dc0800f07055800805672acc4006a08000a701c08081d408006fd00409880325a632c001e08007f7ba8f08802a020aec00226b892000c80802717000df0803c08002591fa5d880fa04fa04011a0800011100590802008011ef0062f080060818427000be480400414b40006,
  0x270800028080295d002430806624516c000e080086902c1e8800a0785ac0074127b04002228a0b8000e07b784000a0803bf50020e8805008003351115a8801008001670f4d2880180801c99001b188006080032b7aa804800e08134ff000ac08070232da0001e0800ce501ae148002080015147daa0802808000b508002870b18110030024450004e04b084002a080a5e9000f00815808eff11000010824a12744c041c06f79c0030082259100134c80180800b23013c6c80045c8bb400540800265041214801e01c5a8005a07d88c00560801ec512ed88802809c5280002106abc001801f35400ae0541b8000c099430007c860d18003c4e09c000440800b47040fb8801e0800d2b00140c80100814fe700042c802a02f9b8006e080164f009c04811801b3b401d60801eef0513b081a80800053303c0083f608024d9002244801a52d3600078,
  0x32b59c014c0800dd572d964804c080056503429c803c080035507b1ec804a080028100f818801c08007730177c0801408ea8390000588028080036daf5eb8809608001e70107c4834a030f3800220801ab10101f4802c08038e10050548024080d315001394805e08002e78114e880140800257005fc0833c020d2800fa080a38700567c80180801ac9001ca48008c11f6c0016080002505f9b880420802635008c6480140804f2500d354800a0800eed023b68803c20da50000e0211fc00423084500048080003d0800251096b8140840800abd007408803610c3dc00be604dd0000e08133790003dc8016494cb80054080013d0f0de0800e88eb440058080cfa900030c803c0819f3f0001a48002080899b003da8801c1e0d200008080f08f0002f080187daa60003c080017b1c31d8808e080b6e300465c82ba08069df002458851c942e6000ea9bfa34001008000f1037e248108045b1c0006080014b15d6508008,
  0xbf71400120800e7523a6108420080f68900011083b8310ec00020035180003c0802b3d008078800a0802287003ef480620801c2b01c7f0806c1c35080124080013d054e7080e03d3c10007e080143b01a48c800a080545f000b40801e1e201c00120800f67056e20801a0302fc001008026c3064adc8012080c763004ba8800e01e614002e0805e310005d0800e203f44004608064030003a880260804a0f00cf1c80280806751015e64806c0800d2b03d41c8042080c9cb000510803c080181d126dc8806c0ebe00003c0800fb30a9d8880d80802c87037ff88362080039709e974801808092030009f480ea08f8f0003008026f503c9b0818408126ef000198800e084960d00009480580b589c000c6491ac003c0802eb10027cc800808024af0bf46480a201b248003c031180002a2fb51c00120800c1102a268801c08094c3007cb0806605b83c00620841d050001408076080cc610013bc8090,
  0x303d44001408010c10062a4810c080239500bff486f208002ab00ee00802a792a3400346d442400502ad87c004c0287c4003e08031c30023f080700835e79000210802608003b311de9c801c04b1ec003e0800251007490800470b978003003eec80020022ef80054081f2af000a6080881df0d0003608000c1080038b0162b5008c04bbfc00040804223005214804e08013432af8288062084aecd000094803608079f30020d88150080dbaf001358820e02c9f402520801d390075d8849e080011b37e204801e0800c6d00d3e08026080522700d72480b408000590831d48054080b89300085480100800137080033b011e75003e0800397080059900944900661ae6e4000a0804c0700edd8800808027530c7ad8803a081d98d00066c8056080018d080022301d429003a095c1db00000c800c08013810af31480380825fc9000104800a083636b000348802c0a067df000010801c0803feb000768800c089fa000740825769000488806c620d200006,
  0x8c57c400a41b9634005a723dd0024a0221c4000e084e1e50000408066080169704559c812a080722f00396080c00804c2d000d20800e08005770330ec800a0806695008c1080c6080010d07449c801a33463000220801999016e248020a7c714008a08001df00d7a8801cb311e0003e23f414002a7fa570005408087770091a8802217ca2400961aaa3800380915e800d6029cf40026b5f810075a0c8454007e5764200014082888b0000e8800a080193300237c80200810795001a54804808004cd035474803006073400228aa230003cbdfa08003c080050900b9408092085bbcd000154803c0801bbf15200c80480834a4000c17248400301acdc400162b5e70011c08072ef0005f8800641a1e40004026fc4004a08001b10a6690804c0806745003eb88068036e18001c0801b41000c30805424c0180012,
  0x20dc401680f4fdc016c08023c5002e1480cc0db53400fc080724010808003732e865480de096870021608001b19fcd2c80264fdee800780b6eca700000880ac080a6bb002f7080bab80d1c003601bbd00038020620001e18bd5c00480802d7101355c8024080011912dae480061ec98000940800d2106fdc8805c0800aed006e60804233ece400702c24f40074081d7bf001654821c0804e6700066482ee0800281006ec0800406d188005c080095500638080103706e00014093858100002880049455d0009663e13c00440800c8900674c801008000c1087da4803c080da050001bc80b0080030108005ab00b0b50022080103f38f1c0804802733000ae212d2400c602f778006225b14c0048125e2400480819fbb0001648088080077900461480c20805f11003850802e0204cc018008000c721308480da0811e5d0001c081c0080307d05a3c080ea,
  0x894ca300001880d20802e5b0289d4809c475a64004208447bb000258824c08001f7080030100be21005408043f9022d88807402c990000c080122b0192588030231358000c080037100de8080485e63100076066e7c00ea08079b7014070811401d9e8000c080018508002d70331b10002b49c940012080004908000530368d900240e0a8000608453c001320807d8d0005b4836008014e700ebe4801c0800a8b005cc48020080015b00bb7c80240809f7d00017c801808050470283048058080102508b02c80840800ad942371483c821e824001608c4f8700004880188f8ed8003c0871483000030809008f9cc500003080060804c990004a48108080007152a9c4801e2d2fe8000208b7840042095fb0003c8ea1e8000a37e3e400620800edb002840802a080194518fa9c803c08006df069d8480ae0800af14fa918802402f5d0007c08015d701519880fe08002f90f83748006080429d049fd080b80e4f600056,
  0x32becc0014080028704a1a4805a080092b002848805416a9000010081b7c10002a0803c08086c5004458810a080030500c88c84420801cf900fc30828208002514a472c804804bd2c0026642a70006004c2b0000a08008bd002dfc805c07277c002a08009ef02d79080280804f6d00cfc0801e0800509035ea4801e080add10094c88002080f45500077c8010372774000e86106800464ce81c000608002770073508020080110b0051b0800c08046df0044788096c701cc009602d940013e17d4c4056a179a1000480803dbb0137e0801602240400080803aa90496c480160394c800f201b4640036080132d03e4e88034713f40001e08006230d1484800c080135711b44c800c080a295007b9c815815a85c00a208000bf0235a080a2161be400700805147002f0480060809ded000a508084080009d2097d880060c51e400a20805c470007f880620ba41eb00000480be,
  0x802e370805b0800204b1cc00040efdfc000e0c7928000c0865aeb000230808208008150131dc800808003b3007f7c80060818809000250801c58ab98003e3cac0c001e08001e7080030101fc4100126bbab4001225a698000408001c108006a100a891003201b9dc005a0884a15000058809454eb50002a25b2ac0032048478000609913c50000148084080612d00061c804e080d2e3002c38804608eaf3b00003c802608108730003108022080bf5f0002c480f208091db002018815408003fb01236080620a2c8c031201c7d803880803ba7044fb8802a08024dd000bc480420800293a5b8b08018080074f0182a0802c09f340f000008804208080db003c7c802e080422901f4288030a6c69800ae6907d4002601dba00028080325d00c7b0805a081997b0000b4801e08166e1001fe0800e99f224007c0a3e36100000c800ed85f3000e408099910006b8801c28941000600801003011eb08096,
  0x800df30687a0800a4884e400961877a0000c08005bf0054a8801a08724df000064802a809780003001a360011a03e9740132080be8b0070d88348080048b14c0d8840c080170f00b1608062080184d00234480160a47f0001a08000c50754f48034062d6c001a0803d73002320800a0544440042157a280006089316f00003c803623379000ae08de90500006c805a0801c4500ab00802c1604f8004220ac940034080143300c594807861d0dc00980802867003f44801e01b820001e6a2a040016080973700064880080801a3500be5880300801aff002fa8806612448c00c608004ff06c7f0801c085696b00004883ae080a4ed0008ac84ce033900002a08001150800683016435003e08104890006708064083932f0000488014080017b0244c0800a01baa4006803118400782754bc000c0b0dc400660802db300dc58803a082514b000b0480de77fc280024,
  0x80a9bb0096a8809263fd34000c0800779aaddcc804607ebd000a80800161056760809202104c00a6065a9002780804b07000580800a080060d00255c80260803dc901bda0803a08002f942801c80c2883b98016602df3c00c2081958300146882940729b0007e08114c100017c800c08001f35135d48010cad30400180d8dd4001e08010c10024f0807e08001b100c7148086080010f09f9b8802ebedfdc001e08003d78da6b08054081300f003798806c08000b308005d501833100260800b159645ac8022153de00020d68d600060255620007609c2fe900000c80b047851c02b637e4f801b20cb74404ae080275500f168800808011d7005d688004229d1000020711ac00280801d5d08868c8036080002b5a7b9080b40804eaf039ca8800e08008f501222c80281f170c0006145b3000380802ac5000d40800a080012546938c80063076e000120b379c000e,
  0x8018370023f080220800d8d03ac2c8006224e8001200807051010d4080320801c9901e1c4804c79eb3401d60801b4f002d58802204082400600a0d04009002558401daafb9c001fe08b800f000084840e0800175126768805c46b670001c321a68003c159b40003208003590074cc800c039bcc000a07449000080800061080027703322100363ecdac0006080044fba1738800c3e95f0000c4bf088000a081c18700096c80180d863c0014080d355002eac803c080064708885c801e02376800420222c402341b57f4047406a0b4011e0805bfd002358804e7ff284001e0801d890e2c50801a126b74002e5ea220001208035bd000d8c806e08001671bf9a0802e03507c00542a8f7c012e0800bc346c400803a0809f9500afec804e0800d0f0011d0805a080139301557c802a098d09300001880261dca04001e7466200034,
  0x782a00014083282700006880521024bc00de24a2d800b6080568f009ff4819e039bb004c808009a9019ba0800c0824f5f000088805e081aaf10008948066c581400008082177f000dd08016da0034004e08eba3900001880060bfa0c0012616d88000c080002b088aa0800e01e0ec00e208000952c8d4080aa0801ff3037c5480a608005cb40b1e080541324080050b18888001217f7a4003a080016f08001c906b941003008004450158a080ea080ba55001ee48098080033d016dbc802428fa3c0054083ea310002cc80760d8a800048080548f00cab0807e08008e902bdf4809006f68404fa95f6e0027c081a0c500090880180800653002de8805a1137640016b7df68001408a3c5b000050801808000590daf80800412c3d8000c0800d6900b220800c213318002008008f50be65880180b4908002a73f4ec001c0801fff01bbf4801a08011a10459c88024,
  0x1ede8004808552800242866100028210540001e080c22100063c8050089db5b0000ec804c080178d02a84c80aa1ba2b8001e080bcb90002d4806a01c818031e01bd440176b78fc00030144ce00090089be670000408028022ad0005672a54c0036081061f000f98800a082e2f10000548018730fbc002a08000b3080020902b5c1008474df78019a080280300146c80060800a7b0713488010082cc4d0000a8804a08005cf8079ac802a0801ea10009b0800a080033b00506480680805a5b00e15c8054c67f9400ca080149f031fb08054c39fa8009e29893c008a58e5a800c6080134f01ef04831208012af02879881c008001b10d7e98802680b3940096a9b3700004b61378008c1760900054080038b821f08800a1408a40072080559701a9d080661c305c003c08003d70800557006445001a04eb3802a0394fa8001c080020b0e1f008030,
  0x807cf700c25c80c4080004f080015b45eae546f80dd76400045406cc0056134cc0002808000650a0bf0802401f5a8004e35f2d40002080080f0182f88010080588d000528802c0c9a700024c1766800223aaf64001826d5dc000c0832d670000b480200801b2310ae6c800a080d51f002868800c0d93b00014080398b0094a8801c119610001208002bd028cbc80440802267002164800c035e940034087374b000024804e08d0441000078806c228ff0001e080c4b70021e4800e081a7f100143880480801051080ed8803c01a69000ea0dfde4000a08001df097098803808070cf006f2880fa0811cdb000c2482f40b601c011a077e08006c080024b76c9b081f80b364001b603516c00b40f150c00500ae554001008003df00bae4803e0803a03068a1080400fb790001401ed2800368601740060d1aebc008a0807303002b288030,
  0x806fe9009250802808ee60006208057d102eedc802a0800905062c08801092941800b607f24c00540803daf000824801010ad9c000e0a6e3930000088024080098f0027b0800417b81800085d2308004c5eeea005400800377080078d0044a1000201fa5c026a0b3ba8000c0800295075f10804e0836dcd00019c805246a970003c1905a80038082e6a90001188072089a8190000948012080204d05f54080660bcee85000004803a0800d1300138080560ec33c002e08002e3007c988006080112d048abc806608002ab075a20801eb1acd400020801de1000b20801e50588c004061320c000208000a30170208090080107300ec8080120804dc900112480420822cfd000da880be2a8b74007e080092b03c3608096409ecc003cade46400440803c010003c4808407aad4000ab479f8004203a5fc00540810e4d0001d48012080eedf0001f8806003fd98024e,
  0x8007db06f230815008001bb38f530834203083c0022029e38001208001f7080045501377d0018832fbc00323e19700028035d600008087cb53000110806c080038b7bb998800ac81edc002a080035f04a0d0800c089be2500001880508baeb8000a08009ad024174800e081489f0000f8800c6bc6f0000403346800b0367d38002a0542fc004c08002cf0ee95c800c080010d08002a100ff3d001e023d4800fe08003550c4d0c812008007730022e4800a080817f014e9880300800b890e2d88800c08018d91bc1e0802a01c7c40198080307d0089c484a4080071f4a7cfc81a4080186700fb0480205f29840006080458f03d4c080222dc8ac002a2266f8003808000ad0f4df880720601fc005a080259d041360804c4ac1a80050080b119002b48801227f3f400480800427003a34800c0b420c001c080438b000e4c8162080024108002b300ab61003008000250800251407c410098080701f0017b08030,
  0x727668002408cd000002080128f00aa14800c081d8e50002d4801c080018d08006c500b9dd004e696e7000787b7ce0000e031e8c001eb7ccb8004608004c71a45ac85820800f4300319883905d85f8001e0462fc002c082fc40018839aac0046080321d0007388020909508004e080004308ca0480060800b3f02b4e0803617e4bc002e0804ce10004f880145a2e1000100803853000930807408ca28003614ba3c001c128f34007a65fe90001e046f34000621bdf80022080153700edcc805608021af0518d8801e1d41c4001e084157f0003208096080b215005fb4800c0801edd06bdac805808000e9080015d01efb5002c451984007e0800125080d6880949d23f0000e45bbac00243bd334004208008531659e8802808001a500cc18802629987c000a3c55f800442089100094a9b4f8006e63175c03de,
  0x26b38005c0b3230008e0a2981700000c80d8084868b00003c800e63a478002e08000f120996480622a9c58000c08050030018108018027e6000100c0e4000e00800eb910bc80802808181db0001b0816e080052712dd4c81da8ff0a0001452cf58009a0d722c000208000173b59c0803aa5c3cc0162092ac6100001882e2080003d08000ef05948500140441c4004e0800b890d4780802410b68800360810a7b003064802a08017330526e880760805345000aa48122525ed800180717b8002e03c06c000c08000830340bc803208006fb01a540804064eb40019a08016eb00c68c84240802acd040be480180a7eef900000c800e09c3579000008803c08002f57f9280801e08061910005bc803a452c7000a808001396be08081a699ad2c001209f983500001080187659a0003043dc80007c08003059f7a288050057c68003c03a490001003ca500084,
  0x8001b100acc8801a080045d15442480180684dc0006a7ad780036080020b02879c800608016c300aa0080460800095080024101a7fd000801f2a40018080136701eb24800a0308a00020dbc6e000040627a800900803ec5014c888050d35d58005a044e8402b29f9d000472085d9b90001a4806608006d91e2f10805a08001b100a02c8002197108002e08077c50014dc800e0800047037f60802e081f4770000b4803e08019db0056988046080055d08005770058a500060a23900032892e7c023e080b9d1002f108024019ea800140809575000f20802a81a934005a55b0680034080c893000150802a0f89dc006808001e70bf6a4803416f92c032c0801b4100205483a8130dcc008808002e3780abc8012080909b001c3880060739d400240800059159894801805133c000e0538480012080026b00e52480180800ffd462fac801057786c002a080a3970035a0815c,
  0x18de88000a80112c008009860c0300089dc3700004482c8950c04000208003c712cb00805808047870004b0803e0803c1f01d734801c0a404c004808870400440800119013b148030080051511fdbc8006082595b0000e8802e080f7cf0001a4800e080011508001510405e1007c04bb28007208006530095f481dc26b9dc01240809ff50024548014092a0510000148028d7175c00120807441003b28807a080360500206c803a0800e7d02004080720bc454005002cc5c004601f5f001680803f790047a0817c01ec6800700327d800e01e4a780018080157f0820e880946fe730002c9520d800220800833002bbc808c024d1c00820801297106638813208007eb05bdac81b61f93380228084dc5f0000488056080055720bffc8036080366b016600804c08002f92dc648809e172ffc020e081a7a90003f080a808042910357c0808c08844c10000388084080d28b0006a080dc,
  0x3bb0801a0028cb8006018930800640712e0000e0820a290002d48016266e980012474414000c0f60cc001e6541e0002a8c7e1c001e08189a1001470800c0803347003a6880420801105001fa48026087f69f0000888022210c6c006e080b48b001e58806a68628c000c080085300e6dc800e08073bd000a4080240801db70f174881268936b4021c0438ec04360808413000b58802a08019db058524801a0800e95002080803a08001b7d0368c800c189d2c0012152130002a6708cc00200867333000184801c080033b00cb3481f808007130173ac801e08001c1264e288092080b6b30006a4803a0b9c4000a22f9f7c0020184094001e085280002424f36800100802cad0005b8801202ac54005a03ef4000380800d010026908072080796900182c80c61eb4a000940407e8010e08003c7031a6480ce0800407006280806c,
  0x8120b30003c4800c080015108001af01cbed000a201de0001803a9b0003c0801c450729d8801e0803ba504896c802c131504002a080096b017ed0805a047a04004008e5043000054802c080291101ae6c802e0e57880050080028d00a49880100800a61c058c8801e0800aa906b79c810808024cb0628448102082c22b0002b880f00800d850044b881aa5a5964007808049e700192c80f00808281000594848c07673400203b9594003608008db0126d08040031c500014080069d0143788042080030101292c80360283a80012456334001e08009590058e88016649a7c00020f4a18006408002e3359a60807802a6300056019c1c0012080c7bb0081e0801005bb00002c7408180028080153715ce28801a0813b0b00109481d2074b8003fe3dc7e400240802be703c2d48084080ed1100364c80300800cc77fee5c801e08003b30230a8802e08003970977648092a5e85801d8,
  0x804e67003bf0811407bcb8004002056800261dfb6400540b090c00d80c731c000c083235f000094803a08035bd01fba8803e0800f290018f4802e0800cb90126c0804a149f3c000a4a584800780800049080037716207940d2080046938c01c80a2080002f080003b94ca4100aa0800d69003efc807601ea8000300349e0007808000b308001190199b100320800d85005dac82faa4025800fc08001a5013720802e08002570160448096080033d009fd8820a23268c009c080008b08000ad68b6ed000208167230000c88036080139309846480e2080dfc300304880080808837000268802a0800e210019b480820465f000989f2140004e08001fd14026c8076080018508001a503d93901e6043d340044080059f03a594803a0b4870003c30abd8001267817400322ab83000465d2484032a088f7d3000090800208001c10688e4801e0e74f000c00803c6b0016f0831e08008bd0260fc80de1239680006,
  0x8017bf039424802eac9710002c3245680060080746b000f98802e4fdb2c003008001c90383f480ba31efd800b6080033d01924480168ed0d0003208013df0154fc80060801faf003f80800a0808617000f6c802a080003d2b55e880120ed474005673e36800122a05ec00780878949000044806a080020b0e652080840f28c801042f4590005808014bd004da0805c08004eb0052a880160a95cc001e080317f00558080e603cf74001e05f408034003ec28014645ed2c0064080aa390005dc802012c044012a08002c51491f0800808012b90364008004b158980038276cc8000a16baa4000c0848b4500047480322361f8015623b8ac01780823135000864804a09f5f8002839cbe80080080022d0d3fb880525519ac009807c9b40012083501d000380802a0d1ecc0028080366d0141248060080390101ebf48296,
  0x8063ef0069e48002d61f0000d02546a0003eb70dcc000a0800b031d05b080302794b0002408006fb024858808a08003d109158480b0354f1400ac08001c103eae4854008015bb00d11c80383bab3c003a08000ef08001072bcf3900420800d3f011e7481bc080315d01959c8138060e64000246fec8001c0803c1f000a508012080154900402c80060800185009120800808000a72b7350800c02a84800360803dc900676c802401ae9400580800ed10012b4806e08417cd0000b88006084bdf300004480a608033c10038a0800808013870089908010587010001a24676c00ea03615800400802867000dc8806e0872613000124825e01db3000420459f401de21549003e00384b000a0080006d08001cd1559d1005a080062f003864803208000b508001750155390010065388003c0801ef70010e080120800d8d004bcc800e080098f0149e0800a08039e5005e44802a080065b15f1388006080049d0ebc448020,
  0x8059f30050bc8028a0895400600800fd100495c837401cccc000a08000430885d8802c0800e2105740080368ed594002e0800481cef26880060804807001e24803c4db9740006080d433001e7880020dca2c0078080042d01c7cc80d017163c001401a3ec007c0465cc001e0217f8000e06ffbc00820802dc50005b88024080022d00ce10804a0284d400060800335004db081a80802a73001260800e85d8ac00ca0800a933a2ab0805a0497f40086351490003cbc7bd8006a0ceb14035c2e392401de08711350000308254082f5a500008880242117c000060f6194001c17b44c003c084d4e9000234802c08018df003c5c801e080040f023cb0802e08145b7002c7c809c1842240024080023300fb048014080c01900a4ec801c81c21c005c0804e5f000c94809a0800199080049d00a8a900560910b400a20825bcd000e98804204e4fc0028,
  0x800d13001830801251888c002a080116f30a128801801cb180050080e78900288880a008003b30684a880320210ec000c01e3d4002a09e36a3000008801603351c0006505c8000c60300b400541ae20c005c4e7a9c004008007c900492c8018094e84d00002480120800259398640801e01b7ec00a20800ffd06b7c080200284000072082587700007c800a04ddd80302c4a54c04060803f37003df882362f68dc005a080ee810039b88064080c491000210800eaa1d3c000a0f48600002081342d00328c805e08000c108d420803814f5f000040d4bc800062486640026c89590000464081800080801d41001388800c08010f10237a0803c01de2800a0345ac8003c08051a1006d50803c39e50800326c9d6c005808000c508000ef274945002a08043cf02a6f0814003d990015408012d1000c4882d8080052907cee880ea,
  0x1af38002204f374000c2411c40006a58d90002a18102c002008035a100050c8040095886300000c8084080048b01037480d20da430022404e8d801320eb19c021c081d4a300054480240800101039db48058086842300006c802a051cc0002a0aa8ec000809c86af000014801694cef0001e7cb6840006080959b0014b88048080085100fca8805002a418000a9e51c4004ebc0c88004807e10800021b7004004632b0c80006080671900315c803e562a2000341aa4f800e60c9e5f9000004801e0803e4100233080940f6b58014c08018e50610708396080062b03857c833c0907c1500003480d609d1a000240800a671813c8800e04abc40034b7dddc00360800101013098800608001af2fed7c806c08018fd0317c4801208227f50001e080080804627000fb08082082e4fb0001448050080a8e500025c80240800427007dfc800a,
  0x4aa5400060805633026b6880023ce3e4001e080042d37caa8800405b80000780800eb700a3b080d209ea540006035ca0002c50cfc8003c7d8010001c05edb80020024e4800b203f9b4002a07ef60004408009d9006a888070350fb804461012dc00101211040044da381c00463b6e08001a080def500119c802a080009dcaba70805408003ad00b788801c322d70005a0800c7717b08c803c080007102fa9c80240f6dbc000e08017330121408016086d0c00560800223080067f00f84904600803e11033108802a08030e500a9a4806e0800a9f0079588006d59b54000c10fcac0018087ae9d000194801e0fe87800040800191034b60801e0863c7d000114805a08fd15700003080200801541001090805808003e568bb008032121b340156086419900019082fa2c59f400060800c83008a508070083cb410000f0802c02c6080090,
  0x5d644003c2a0a54002e08055d9000960800208018a704bc2c80287a1b6400740800b3f659e848018023aac0046089ed55000018803e047314009408445c00f00841d0b0000cc803e08008ef5ceb38801002c088000e31fc34004608012fd000de08008082f85d00077080ac0800d2101291880a4081dea5000310866a033a2c002670f2d0003c0800f07467848807c0406e0000207807c002806531c00a40800d850035a4800c01adc4000408007370113f4801a453fd000665aefa4001e08000a7017f18810c072ab0000c08002b30058088050080337f009b1880ba08013870010dc80400851c7d0000e4801e0800a570054a88002073c040046080008b02a4f88012089090500006c801a080123100e500804c0801c13006c7880120806c3500135c80447a2aec0090ba590c00b20721f8034a5dc904008a08019970013f082880800ce30282808016,
  0x19db000041575a8003208006f10141bc80de0518380028080152b039a08803608011ab03cfe481320f3f4800c005f658001a08359cf00005c80540801445033ee4801602460000680806731001390800c08020650786b8808e08003051e4c44801401bdc4001208dc70004808005570a8560801c08005ad018948808c080017f0162b0812a082f9e70003e4818808072ef0152d483ea5ecfd800100802bbd00d068803c08008275f4000808c0800851002c78805e0227c40042237c18002a080011508004ff023eed005cc06934012a08002bd223ff8800e08060230003748040244e84001a02b83800120803d9101c20480300805a85012fac80160800f0b0022f880b606a31c004018282c001e01fb60001808006bb15bf708006130d3400a40b5fac0382080401b02596880120807b770046ec8038080036d0926d48036080032900cb68805e468864008a48a698004a,
  0x80fe57001ea0802808009ef007170820c080280700a41880a6080686b01e8ac801e08003e50269d080188436c000bc3cb9d800426cf80c034c0ca70400320800ed5001f48800a080101f006d5c801208000a31167f080200800191331130804608003ad009f0c8120031ca400023fd5800010086f23b00012080322760ec006a01d478000608017bf0ae3e4802c080b7d1001ae4800608ad96f0000c88072080313900aa74801c0800b3f001cec818e080007f01d3808396964744026e0806b590005288108080438b005388803c50043000ea08028bb001884800e01c3000076048c240104281144002a56df28001204c1e40036080021d08002a500c9290010037938000e080609d001b04801c08016552f463c803008c8d4002608850870000988036080357d00190c80a03742d401b0084eb9b0000e48026080d081005b70801e8da244000a0807aed00d320802008060bf000a608528,
  0x4f1328005c08000df080033b010e110054045cf80034080069d92b62080b6086b79d000164803408111fd003ce4802c0bf2540018044b1c003a080049302eef0800e0356bc01e01568fc00e4080006b65e99483403af0bc001a0546c8005808023ef0d7ec8800608007b50c1824804a7397d800343a50c0002a4dd84c018e0804553004ab0814201d694002a08453d90004f8801a0341fc00181f952c014a0800595103300805a0247240010a147bc0030d04c6401320800eef00aba880320e390c00540800047147ab48006027cd0009408000c715ffa8803e7657c4009c05943402d008083b900673481d8080020b00bb14804e0800269037fc8800244ac4c000a080022348abf080380371000022aa2d94001e130f8000780ce790003ed8a6fc007843a30c0132093940009a1d43e40056,
  0x176bf40030626dbc0046080555b0008e8802c0800745005ef080ae08284d700010c81f808257bd000344801608d378001808004630d9c6880188c29f800240800e270178b080980800bcb54d8a080402548e00030081fddb000240801a080044301beb480e2af2b58005a080015d0db66c801405161400640805b490142d4812008002092f958c811008036110029d480f6019d48019c08001752131e0817c08002b302ccd8815a45491401f41af44c000a0807b9b004f98804825c12800b4080009d6cfc00802c04db88004c0801345010770800e081962d00011c807e0420b8000a07dfdc001208016d3036b4080c00843e190003c080180bcd30000e0f60d400a2049d90004808001e7027460809c080106904fbf8800402e620008c9d2d48002408002c500c880802830b9d0002a08006d900459c80024500e8005a080dde7000314822c07eccc0072,
  0x8002cfd61d608050080005908001b7030e010016260e8c004e0801619206658801a656a8c002208006fb00c54080620803821024734810605fe5000120800e8f002cc480da0801e170c37b880161fdf4c000ca8c66c00260806d5d001928801e44555c00343b901c006e080b4f7000908803a08135af003f84804808000a321d044803808002a1020344802e52702800081b36e80064080c9790085e080a801df1001ca04292c022608002f91a43f084260510cc00480800cbb4b39fc801e1c159800120fd6ec00361361880032905be4004001e264005c03e2c4000c080586d001e2c800c080269b000b24802408012b315acfc8048080359900078480120839ca90001408018170c30000a082537b0007ec8008083794010068ba1c007a0813dc9002ff881ae082ce3f0000b483c2a0d58801a210e30c007a0800679026120800608000970463c48090,
  0x1321c4005e0801d87092280800e08d9c4000c4d564c002801c4ac00240800b9906a0a480c208013491fbc70809608006411c556c813008005d5008964821808097eb00889c8064080d9430081fc80600816b0d00120c8108080241900540c827c080023304ade4801e08014e3002148800e080834d00030480123e47a8002403f320001002010000ea273f3c000234f418004608000e501c85480180c2e2c005001f9ac0030419d34000c8072d400ae136558005e04791c0026080108707f0d0801e0d8bbc006c080092b2da5ac867808014b123c3e480d208cad7100003880b4087e461000020809a08005a75eb7d4800e2e96d00082082017700045c804208074fb00991880060800cb501887c80060800cb900eb50801e08420230000b48072080b0410001508036080042d08004eb003655000e067238004e08047cb0009c48028163cbc00680a4fcc0042080642b0006688034,
  0x8006238380f8809008f40f7000018847a02d7a4024c0800df301b2ac804208023a7000b5880140801b3703236080361d93d4005208077810028b08006080622701a2d4803c080005908000a71962fd001e0802141000ff0800e515e9c004e027fe8000c0800b57003500800609b2b99000014802a080004308005990747e1001e0801d350b356c80760800257089aa880022d3d4c000c08024dd00d3e4803045799c001c04fb3c01040800c6d0081c4806c06f48400041bfe1c00381677c40024087b80f000034806a0e079004a003019000a008023350007b0816412bd5801c608006c5007824800608000b3017070801208075d9002e44801a090d8800c6254ef4001e14b190001c08004ff175278802a0801273016674800c338ae400060800017080002b37b361003076a1c0004a08002a100692c804e08001510149b0801e0800067104e248072055d50002e401d84001e2181a8000e,
  0x7d3f1400220800409004860802a4fe0b40060080705100bc34804803addc000c133464001a08038ff001810808208007e1002b5c80620801223003488802816d3b800c291a3a4001c08168c50001a4803e221da0004e507094003a0801085020b50815e2fc2fc00ac08004810104648110470d94035a69dc78001c0800a85006ed08036080128f235764801421d49c00b401a7040052252450009c02a37800680800d13023d68803a0534cc008031595c00840910c40070213e3401040800139334bac80060806d4f0004d8801c0800095071760805c02f8280034080085f1308c0807a0a1d5c005a0a05adb00000880a60843ef500003c80120584e8000e08001a500a0ac80300294dc005e080017f0145b0804a08208510000ac80ac0a6eb4000e08002c50074c8803cbdc55000b20802e6f001b0c81e29c82d80028,
  0x1f384030608000fb08004a3013fa9001601cfd4000205e6e8000a080015b567f9c803c080060d208824803c0802c39072abc803008027770378fc80187a09ac005008008bd011174819e08004cdbe51d880340800ddb00b4f08066080121f0119ac8024899514001e080005903e400809859c270004e0805d6500a174802a0800359034b208004028f08002408000efa117b0801e136c44003e3e2ec800b4029210021008063d90037f0801c085ab0f000048803c0801d8909bee0805401def8000c080064d12a6e0805a0a395c00240af71c00128ec8c0001a62c054008208009f701cb78807408005091f14e08004080016f035c58801231880400801df614053a08001fd00770081ce0800683980abc803c08000a30d375c8016bf334000740800d217043c8803c0803d19001a2080160800dc701c32c806c08001cf43071c807408021c7000e5480581d337c005a3838b00056,
  0x8000830800125087169003e500b24002a0801d5300c0388010080021d00c828806e08029ed05aba48030071ce4000c080571f01e71c801cbdc0fc00c20800d8704c0788060081495d0001e8800c7a8370007808000e9038720804801b130011803ff6000f801dc9000e808004c1003120802008006b9003e20803a1b936c001a1b5e5800487ab778009408001cd08003ad0165c104b608004d505bbfc80720824785000930816276314c003e090f50004008046330075908002080e879000424801608001e743a28080027c9e4c0018026014004c14031c0044080148d02b8bc800c08009a304f93c804c08006ad00558c807a0c123800120800c2f02d794803c941f24004e080110b0c50f0804c0803bd10024a880e00a2e48000408008e9141a50806c1046b80032080152b000eec8174080beb10028e48024080b051003cac80421be3000058210a500012080fe270030848464,
  0x3b8b0012c084c5b500004880200800823ccaad8804874c398001c04e75000080802b69006260802a632eb400840807859000d9c800a081d8570003f0819204fb84000e08001990113b0802e043344000e08260d5000428800613c48400820801bef0279a880260801349002e34800a080081519bd0880803feaf8010208017b30055cc80a20801bc5000dc080400802b13002c408068080036d3bbf9083a60393cc003e03f848011e080b91b00aa64820a080017b1138c88008080003d2b077880041d634000500800cb5009d60805a71ee4c0090080309500095c80040801ad7000c84805008998330000a4800c4b03dc001808008c356f33c8022080112703274880b001b77800360901d3d00003480640800ce302f5a4815e05315800ac0803bc30006f080d29b9a3c00240819fc008c0802f450158ec81120807fc30013c8808a08244f300006c800608003fb0de888800208130d900116c80be,
  0x8000ef0800469048a45004e08017f50a5900802417aa08004e080910300039c809c1ea4f4010e129f180014080013302236080040813b8f000138806208001910239248012dbf4d00006d2e324003a03495000020816ef10002a4802e08004094da2108020080035901735080d808004ff0067a082b60820e1b00009c8240080100300573c800208000ef080056501117100361959f400d20804b850078e08022dab89c02c6080220901fa308022081048d00195c802603f980006c5bfb98000c0a10900058342960000e08001b143740480100740640036080244101e64880bc0800f4d0242c08004034458002c03be60005208018e5067e6c80cc052464006c8fc6c4009e0235f0000c0f3b08000c080179f0d7da080d6080d73f0002ac804208019cf0876f083f608000e908003df0155dd0020027a2400ac0802a2f00acec82e2084701500007880200800ddb72a7a8800c08102130012108040,
  0x8244930009f0800e087b58f00013c801816787c00a808000950346ac8036512578001809fb14f000008800c081fc090000a0802a08027ef038e24806019bac4003664b7a000a80800a3d01d650802a080321703852480b20803aa5000ac8804a08018eb024d3480760801b3b1f01b8872208711550000bc80360811527000418800a08002f908005f300c0850024080079f059e2c8014675e5c000c0b651c002a0c2d8800306b11d8000408016392e08f0805a2b6464005a0802a55001908803c661a10008a04aff4001e025f20005c081d9ff0009988100517ae80014081f7ff0001408018055b50000a08335e30002ac801e08001f3080033701b3c1000e08a52dd00001c800608005e700ab0880060c05e40046080001d080015b2bf20100020810e8b002c148064081e61f0000e4800c0832da3000594801aba1d78005a0afd8400840800cb902423c86de120890019204d2f4000c0802dc7000cc4804c,
  0x1986c000608000f1049cf8803208086e90004f480420e0540000a01d424003286be68013608784d500018c8012081ef170006788032968ca4000c08005db002eac8004adace4004208101ed0007b0808029eed00076080393d013d1c81e2081bfd3000080819008174c50003608030809d00004408093b5000188802e08cff8300006c80140737a400180806965000574814e0800f4d2395f884260800293c0495c819448f17c006002f9140012080181d1609108028035280001204d4cc002c0800107013ef4802e0800151019938800e08000e920871480ae134030007c0f883802647cfe9000060800eb1005334804e080d3fd0003188056031ae4004e032d80013c1a51b8001a08002e30059e480121332d00066592d3c0130062d8402940801c2716c85481260869331000030804803558000900b2e60002a0816ebf000d5c80ae,
  0x7bc50c009c0800ad952d6a4800c08068bd00d6ac8016080016f08004270167e9015c086b0290000308020080010108002b302f6b100401a4150001a067f0400220843a8001a080139f00dc94806408b797300009c801e080006108000951324810008080ede50012d08102080173301fb4482e20e3248023e07473c014030fcd4019669b28000360840c1f00045c809208175db0005908018080157d10cf408064167fb8002a08005e75745fc805408003fb0063fc801a61d2b8001c08001c108002c5010fb100489963000056292da400181cc64c006c0824a490005d4802a143038005adbb0fc00360801b73018c28802203e7e40024080348b0073d480660803be1015180801e08042b50003fc839205c3600144299548032421ee1000be0800a610031d480d80805ba3000d8c80020803eef000e6080fa05c0940054080244d0f1794801e08422800380800257087fc8800c05b2400046,
  0x819c1f0001988072080015120114480ba08006550519608024084f1270002e88092080ca730008848186c4853800280732a8003c204ea0002c0805e8b006cf8806c080017b010b5080b2080433300ff3c805a0807195000708802a0800107235cd480420800493122d0080481925d0011687df4c00360800199009ed883900800ed5002d8881b4080142105b7708030080121d3c4b90800608066890004bc8014087d84f00002c8010081bb0900012c807a01caa8004623259c002a067c6800320b75f6100000480760cb178002a0661ec00c61ab8d800c00800b15bc82a8806e08d124009421510c00d25d6930001a021754005408048b9002114800c819dc4007c080d66100024c80680800133081724832a08090df0112a082ec080299b022d5880541b1920004e2238fc000808003cb02ffbc80a016605c000c06f09c0026170890000c080e5a5000248802a,
  0x8000bf12a0f48294080121d07120c80b808008055035a480a2038130008c119a6802500801ae3000b2881e8086bd0d0000c88066888b54000c0224bc000a08021b30d6f5080ae0811bdf00162c801a08015f70082608028080161302aed08012080468d0005c4800c57c504004401d15c0010080033503060c8054127be400500855b4d0000ac800608181d50011c8800c0801381143c00801e09466ef0000148004080103f0443948012080519702c5c880d80963a800c03814680102079f4401c8081e925000d2c8006619e78001404dc600030087ca9500004080361073ec001e458188005206f2c4002c86c5e4000c0803ae500094c866a080bef3002f108048946e6000142511b8003c0800c310119808078092474d000010800408662110000a880680800d2b5c4b388066354914001e080028700da9080100647d00012035364002c19955c002e,
  0x80155f00579c800c0800c890069b4806608441df000060801a0d8b84001e234af000187e1b40004c080157d008d78800ed83b2400160804e67000a20804e08341470000cc803008013c3004b3c802c24c08c00d60801271100320804801c2f0001421d4c8007048d878001e4b08c4008c1b511c0058c0a1ac015c080c92f002064804a0805bb10005d88238080025707096880fc0dac70049808000b506882080028d9adc0046080006b0357f08026080cf9b001f3480100802add009354806e0805171002c08805808069970060d88038080a7b90014488042080008b074dd4802e0800bdd014e38803c0564f0000e2370ec0024100004f13432c801e122230007c0807277004788805608229210000dc80120808bd50119088036567b3c0030080002b942c9480300caedc007008007b524282c80200aabb400460849ded00003080b07d3ff0006419c1b800ce,
  0x8040db003a9c800408003010066b4809208d4c000280800fa7005670802c0802737000b4880300831b950002a8803a,
]

theorem S0 : RSFrame.seg 52065156000000 52065156997946 0x451440000111550115400115510000455451015451114515455004511455515454514554554515455554555551554555551555555511555515555551555555551555550555515515555555555555554551555555555555554554555455555455555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065155991808 0x0 D0 7602 = true := by decide +kernel

theorem F : RSFrame.finOK 52065156000000 52065157000000 52065156997946 0x451440000111550115400115510000455451015451114515455004511455515454514554554515455554555551554555551555555511555515555551555555551555550555515515555555555555554551555555555555554554555455555455555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065156 * 1000000 ≤ n → n < 52065157 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065156000000 52065155991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065156 <= b) (hhi : b < 52065157) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065156 52065157 RSData.cov b hb hlo hhi
