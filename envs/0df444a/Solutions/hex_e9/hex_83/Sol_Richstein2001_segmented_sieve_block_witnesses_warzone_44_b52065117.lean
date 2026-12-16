-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065117
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:29:59.877747+00:00
-- url     : https://prove2.me/submissions/dcdac73f-2ab8-4db9-8b70-1c175e976b1e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065117. Every even n in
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
  0x802e57011b0c800c01c07c001c080159b1449fc800208551e30003588010029f58001408082bd000220804c0803923003f188006943cd4001e080051500528080300341a0000c4b38b8002008000611de8e8800a02bd94013e0801a05000bb8801208296dd00009c803e0800107218ba8800c1c0a80000a01e2f40030a71da4059408002870107dc80500801b9101a744830668d2a8001e081994b00023c800a08014a10054a8802039116800603382b80028c0cfd8004408004fd002c50802208740a50000248038080d7db005c5c806a2a676800141089a00010080008b04ca4080320800083021764808a20d148007208002b3077594800c08005fb02446c803a9ec62800380442e800220802e9d00090c8084aa8cd400c6100001d20703080505c5090005808018d1008340801403ba88003008569b1000178801603e814002a2317c81620,
  0x540a74000808045c70353ec803c9a1ffc0006083b7fb000170805a6498c4001e080410b000b208060080172300c9e0801c687cd8002008003050ae128802a02e804002e0226080072384fe400020209f000543da1c8004c0800f4704df1080544507f800ce08001cd01e32c813c081c27900029480960804aed00043880ea05628c034408094450087648012080815f000958807c08003fd030a50800c43a208006285d684001003ca44001e21b47800200a6b08002a08021af05f804805a0808bdb0112d080480800425008420800645770c000a09c18000a808504e300003080d20821cbb00057c8018098e63500000c800208136490002d8806c0829e97000080802e080f4df003c0c80d89c923400680813b6b0001b480a207a8a002c8be623001e20424fc02d0050c74016e080040f02b7f0808e0804bcb00129c801204371000aa,
  0x8008c3002ce082c4bf2718015008c378022204f9c4000a080092f106fe0802c08006ad042a28805402762000461daf5400d208043ed00bfd081200a23f000262088f40004020d6c00200801a6b20bc34805e085c773000060802a080007f01c23c800e080c93700029080dcb6eb18001408001b708004cd0096d1001004209000300801cb50ae990803c0b6808002c0803fad0095c080120803bad002bac810e0800d81005f00807008026810413a08384080330700103880780810e6500406881d40800119039a80802cabb1280012085950f00009480340803d6f002cac8032080031302513880582184180038080009d2f5108803c083bb750000e0800a0801c45007cbc808608025010008808010080726700cea0800e08096a9004b34803c1b33dc0030147e5400ee080086900927082b2080a4750002c4801408003fb01a474806039248c0030174584006008004b108006790044cd00520802383043f8082ee,
  0x80421f001a10802408189410000a8801a445c6400401e5f1c0086080b8cd0086f88048083f6bb000208800a08002ef00abcc80b6080044f08006a1004f4900640d5330008c0800fd142b9f881b077e438000669f4c400222860080042b1d6a4002608067910002388016019dac00aa0bbaf8004e089cfb500004c805e0545a00024578748003cc686a0000608bc489000024800608000d308000fb01c45900127477440740080c953001bd480ae0800bb74a16c8804294ee9c001c091704003008011ef0023dc802a047268002a033c9c0036ad6898007a080429700044c802a7faf5000100c4cb00018080585b01dac080142c0048008a0dd3ec005a080615500b630807c080302901f2d88026856954001208001190800281010b5900460800f6b0307148098261a8400a693f96000140535a8001808006c5087088800a989a24016a,
  0x801ac90114e4806c0ce7fc006c099ec4002a0800bcf0528f080481d36a000140800d3d00171880280801d3f00562880a245d7ac042c0affbc002418843c0020086f17900008c803a080036d01ed508024080093583b098807e0619a400680809d970040e480d61cb57003a808533a70000c0802608012bf30335c8006080427d0009b8802276bf54001a093a70002a08019990029a4801e08011a51ad560803a0816ac3000984800e0263300028080043f01578080b455e558000808079ff0104c880180800ddb0041d880ba032c6c013e30663802046b9b6000044da97800180801a350046f8805608011a70e02848066049cf0004e3af754007e09f2c80010903558000c08000bf025320803c080051b049968801215372c00ae0800c5f006cd8809c0800e7d2c6cd08050080366b011530805a0801d8700c724804e080ca390002c080780397d00550,
  0x86a1590000e4802c82384c00280803481005a9c80244ccbb40086038b2800184b225803a008033fd05863880d408000c1080015d02ba61001e0803341001064807e08cad71000058848a0800b9b086fc481567261f80008154618003a08019cf026d9c800601bbb8002c0802e030040c0800a8fe26c00060801b3106a1a0800808001d30173508034080b82d002358801adbd4cc003408018e50337448002082413d0000888010080247f015c48803608014cb033b64801a08003ad54b168803c0800e5d2a44f080f00800a81004ab0803024a430003c0477580016023e740026080028700ad60839c080cd310008d882e29ee88c0054082195f0000bc8342021b18002e310dac00060800011588090802a040c74005a2899f80030080006b080008902e339003e0808f650008148012186208006408058c7027240803204301c001608095170005d080020816eaf00012480183c46940004,
  0x203de0002e17ab4c0032054ce0001609778d500000c8006080009d01db38813a3c8d4c0076080023b080037301f429009e1670440022c487c800620806997004c5481d801a9f4002608022e1049048816c080295d079a10829008043af039ad0814a080019915cd54808e0650a0005c08003f100f5388010400e4800443545c000360800e3b04df5c8010080bd6100078c802a08000670800097369a21006c080946d00055880e6080e8e1000e14800a08010fd0840d8801e12cc9c004a08098fb000458801e0838a430000f4804208029a1022b5880ac0efc40014a080025fb41dc4855801b78c003c080075101e7ec80c2080013308001bb09cb0100060437e40028080009708001eb18453d002a080c70d0022b0801e080047fb6ea04806851c9ac00301dcc5400120815f67000140809a086e26d00006c8008048f5c008a0228f8000424af20001ad26cd400660306e00006254f140010,
  0x5672800060334b4000a0804ea1000438801237743c002051a93c001e8a9b480058031f68009c08000670562b08038590ba000b405fb18001e08001a515994c82a6080017f060070802a0800f0d0cbf0c800a2a95b8001213974c009c0800f17002c94801e5a5250001e084991300009c801a08000170e3800807008001cd3fb520801e027564003c11ecbc000c08248e3000084800e0801a21002048802201ead4002a06b9a0003c18e4d8029c067130029a01d6bc00104275cc003603837000060801877005784803019e4ec001e080478701a7788030b5e078001e0800a13721cbc803633d68000140804819000f588028080047f0159d88050cafb8800460802bbd033da480a8086041f000144801e08000492dc51080200806db7009730801c08000a701ec78806c08006d303840081262af6cc003606f3480074,
  0x801b23004348810808067df00035880241cebe0005496d988000c08012df06e1208004080366103bd78804802f23800cc04ca7000d808003e51a1300800c28d17800625a319c00702274fc009c066804004aaee1b8006a02412c0006080032b08004270064f90006081ee530006cc802c0802add07fda480040804625001f14802430903c0072080009d018f00800e088f6cb00001c84a2080042d009a2080840804bdf001e78804408017e1008030825e158a14008a09017770000408012044d0400520803707008f2881a62ed374001c080017b09486c80120800c5b01d5b0804845e1c000380d1ad00064474318001405a620000a08001850f771c807434765c00220804a5d00a920803c080127305e3c88060cb70a80006080001d2237c4805403afa4000e0352a800a6039dd4001e0867759000090803808027e3013ba081ce0800871001abc8246,
  0x31d080064080037701a040805a3ee9140048399114008ab1979800360db99c00240841aad00012c80020806c73005d10802403c1d80010080de97006b8880440800eed01da40800c0804043021b7880280804429000918804a080b68700827c800c09274e9000014813806ab34002447e9b4003c080610f0008a480060800b996b4fd0801208028db0dfacc800a214278019a080072700c7ac81f005b614002c51398c001c0ffce4010808e8e400182872140054080568f02f9648002901e980030080ade7000368803c0800427054e308030080160f1df1508018036dc0004c08006a31e322881200264d800e008011ab0546e883be826b6c002c024b5c0022232770001a086f961000044800a08000c708001392cd4f900260805b0f003ac480161641f000425ed4cc000e0818a7b00013080b4073b3801667eca8c0098080bd1d00216480ea,
  0x3758400422e1a00001e0805705000a5c802008173d5001b1c8018080d27f000ff4801c08030e5000fe4800c08010fd0aac4c8068405cd4002e0800bcf0167288056d4263c0058090c0c00200800209073b04803c080044900d8a4801208004451235208010080496901c080803808208c7000370805208002773947948042149b6800b60801675118f64805436d3340420080026b00b0cc83a608036230018a880360ee6a400721cc54800020c455c002e1155a8000c08069d3000480800204960c00060801229001130800a08042f100065480300310bc004a0810b5f000aa88052255dd4003608000ad16f128801a08003a9829c9c80220800397058da08018080018d027d50802a9aeb6400380801fe7014a14800c027c1c00d8080042d394aec804008013df0097d4800208000e908004eb01f521007803f190013c101c8800e402d8100272d57b4c00580800e27703fec83aa,
  0x3626e80002080aa8100a034800401f53c01260801a21023040800c22fe7800500803c71000e988010c000a8000c3801f00008539bc0000a0802681006aa4802c02d56c001c0800469cedf5480660825ae3000d50805009c209d00001080240800a3937e6c880960803ebf02ac74801c0811aa10006b482708af30c013e08003290128b880fe0a853c01020823a0d0001e88166038694024e0806c050008c080180805bf1002a10804c0800f533131e8803608008830c43d480a8054f6c000608047e100ec7080500801d710055d080244a1268000a08001c12fafb4800e0800ed5001468802808009a326260880140801777093fe0805a0801df500722c802e080813100ea9080380801c4b0096a080180a16f0002408191890003e880c6033f64011e0802ee70004e08104083c36d0000688148080091d035d7883c60cf09c034401b104001e08006857d69a88004080010733def08032968a2c0004,
  0x802905000c64808208002590310e080500800827002500800a08256ff00090c80122d2d78002c08006c5002e10803a51b4fc001e178ec000480880b00026080179f0016dc805a1ac8d0001c08029d50342d8809602d1a402c071f25402a40af6a4004e340098008c0805deb002b3081e408d483d000018815c080112d005910803e02815c001608002bd0adc5880381f8c6800040849a33000150802606a78c000a0435f000209fb590000a0666cc001a0800bb90482388016080b2a900375c8020080281f000cd480100242ac002c087455b0000ac806a08005e700be508072080994100b64c80120801279001a5880501305680010080166f00268880069c3384005408456490002ac80380800d813d9e8c803a080010101ef308008081d15b0000a0847408002ef342f38818a02f6f400fe08070ff004708830608004a90fbbac804608018b303a4108014082cd130006888028,
  0x80ac8b000c50807e05eb4c006008005111c226c80721cfdb0011202670c021e81bc30003407cea800a8080025902785880020db07c00825503b0004408e4f17000028801841cf38029a32db9c02c40d588c01080801d7d07879c80281df0f400061da3f0001a0801b9100705480580838ef100006c804208001cd00fb58804208132d900042c80320802f45035bc0801017b5600020080715f0018e080b20800bb7001914828808000e308001fd0b2bcd00e0085016b00005c801208103450007a8801c0801dd7001e30806608038530074f4802c0802e190396bc80b20801a17021ca8815c080024116d730802c0801d39035378801c08000299a7a00801a08000890c398c80ac0c777c00da03f2c0021c080236b027e6881080473a80064080092503e5b0803c0819ab100139880420e718c002408002510ed0248050095a9404d468ff74002201b960004a0801025002a7c8054,
  0x800aa900b11c801201b9c80034080026b07f9e0812018846000ce08034910148b4817a080da3f00239083ea080b43d0021a48006bd367000300800859002cf0800401bf1800060800745375804806e08b866d0000208006c820dc00400800f17007d7c80a20cce70004e04fa3400725cf790002a08004a900621c8038080224b000dac801e08016f9000eb0806c11f908019001daa8001808002a50c6dc8801221dcd400f811e2a400466d9248007408004fd1afda081d20800b47031f74851e084573d0002808052729edc00028ae708001c03c420001a1209f400167dc1c000843728b800200829165000388805404bfb0002835e20000500809319000620801e080028d0977448042080078b126da0809a07b75c00542a0da400242c13cc000c080138b13fd94806c03ebbc0002100006d1a8a388028080090544c3e88044,
  0x7ecd7c007208ca0450000808046080c9b50002ac80300806f7901053c800207301000c403dd88008a4098b4005a08296110000c0807210e87c00120800b89004e48800c08000f1013860802008017ff004120802801cbf0003c08195df000a3880149c7a300010558b1000123c73d4000c64116c004808002390cc06c801ebb0e7800ec0801feb018430801e08be7c041208071ad011df080480807255002a00801a4f51e4003678f6a0008e08018490c80c4803c0a27d4014a08006a300334882f4080227f0015908030038f70000c08003f1021d68804a08090c0022080015d05d600800202289400a21524c8001208070cf01345c80ee0803c1106b0e8801e08052db0036b4802c08108c10009bc800c1fc834009c08000611912ac801e1d1938000c03ec8001de080032900d14c805023c86401f60801087341418801208000a70249b48014,
  0x80118100c4b8801c01e480003cd8c46800ce080f881003e0c8006080346d00f46080406e4ea00042865e0c03f02d762c03120800c77027a688038080070903383880460802983046f1480a405ea84000a08003ad030f0080560a9a9c000403150c002602f000000606ca940010080025f08005ad0066550096080095f01dd78803208016e5000a0c802451b0bc002205e1e8002c0801b25002f2080066fc9d4001c0948840044080046907777c80040c002400080801cf3000a9c80125bbc88008a0800185078cf480b43a03b40070080011b0470f4803e239f8000340247c802f60822e130002fc80300801e6d000d34806c2032fc0004081ba1500132c80c80e3c44029425643c005808002e303c6cc801241ee60003808002ef031570805a021c4400580827b7b00053480980806d5d000d6480be3031e000741cb628014a,
  0x8004c10f761080100800be1279f308008043880001e317ddc0012080003b059060804e04309c000a08018350f12908018080009516af4080ce0800d870320cc802a40709000400800dc909f9f081a0a743b0004804dc000142551c64002c0c2e8fd000004805a08009599cee90802a771b2c002a978ef8009c080008908001670fd81101ae080082303e0ac811c0812c950004b4802e574da0000c0f0078000e0bdaf1b00000480423a4e1801cc080d247000e1080f02e6e90009e1f60840004080281b000b348020082207b0000ac803c01bcd4001e1d3258041e08035a10072b4808640f4f001f008017b9021d508092039f8c002408017e90032b480303d42cc005a08273c70001d0806a080a91b00741c8006081e347000ff0800c0827eef0007c8801201b15c00e008298d50001b480280810bd7004d7c800e51171800240391000006080479902ef7c801e,
  0x2b9c0000a085f371000114805c03907400ae65a9880162082f591000a0c800a0800d871a19c080c0080076118c840807208024fb091764800c08005150054248014052f1c0034070914001e01fa88036209726401da0a5700002808025e101fdd08038089148100004080be080d65d0004bc800e0a4798011808018d70a072880420800199627e1c804808000670800125049765006c129edc003e12d270001c0640f8002a08000971ca5d480141cf62400349f7974002469c09c00c808028490006dc8022031098001e2cf07c000c848b8c009e08028ed001a08810c0800a8509e7f0802c08012fd0f7d9880240ab13000641977d8001e1818fc010429ab6c013808189ef00158c802e080035f080042d0084d9023608008e10036d4806a2037a8005a0793ec023a1ad8d002ee080026b00d05c804802e044000c0a1604000e,
  0x1af78001e0810f070048ac802402560c00120c1b20003608008a500235480a80bfc8400820801db30050a0817c6f1fa800c0080d96f0004488334068f4001220801ec5003eec819008000491cd3dc8044080762100391c801e08006a3002648805438c63000300e31d000dc08017ff07e0d8807e0800dab0c5e74805c083a9d90001cc8016240d98000c10c1a00008115010002a01f2f40024080cdd9000f8c8054187a9c006a08000df08002e30421f900020800e8f093d04801c082ef790004ec80022f9a980066224414006a080082313e7c8832a08005cb03a2b4850a082bc510006908018081ec9b0009c0805008002a502e060801808002938a8f508064080867d0003188104115a20000c0824dcd000668808e13013400440817d290004c48012080006708001eb0628c1009c1f0c18002e0bd9fc003208012c12c5e988052281634001208003a91d4c00800c0804d95000dc88014,
  0x81a7ad00049480ac080018500912c800827f6d400ba080a7bf00365880220720e40320a3336c03b84f44fc00120802af1001920800c08068c50050b8803c094a1000141c74b80022083c00b00009c802a08013f30011d0800819bec00024020188004008072a3003828802c0a74a0000a06de54002009968ef00001c804208643b7000028803c082db53000af0801c080394104e618800619029c004a08004450080a8804c291d20009e09484c00120800067024400801215f35c00660802c9301d1508040835e90003c01dd4800604c123802dc0801d7106e9a082102adc80017aa3a16c018c030a8c00720433b00020085204500005080e8080c9eb000180808a507d14002c0807edf003bb4804e097cd8003a0807d030004ec803676af28006e06d1ec001002fdb4002004b1e4000c07889c001e,
  0x141f2c001e36be60005a08000df0263cc809437b27c00ec080876b00201481960801bc507d280800808b21990000b0801008000c1080033b08dd5100060800d0f280d348050098d64003408001c90171b480320800fa1000f5882ec4cef0002e8d78ad000d8080008901ba80801208044db000354805c07fe04005a0502300126080d0bd00029c80f00893f230000a4800401986c00ce75bda000400825d2f000660800603d32c00c2339b50000a049014000e6464e0000c145418001c32ee9000320801f85008d1c800608003a90267e0802216205400566d9450008408001b704e598805251072c003808003b3005b9c80d608005bf0175c880140bf2400048080096b00f1f0800408134ff000198805c01e5f000120bd53bb000004809638f3e001180897b2f000030813807ad00002c416848000a2994b4005a0ee5600026,
  0x800a6720d15480d20c4d38000c080889100134080b408110e300342880ee08132cd00218480cc0803fd3000abc806e02e7a8006c080974300cc508330080051b03d5b080c4096858004208000470491c48014080075706b1ac8016080194500723080120811f8900092480140d026400040817deb00039c80364bfdb0016a08c1673000014824408006b908ae1c802a080013d08001cf03648100440eaad800700b3478000203ad440108080150b0142c4800408c4573000024807e02be00001e0804333004dac80420c3240006c0490f8003007f2d8002c0800ffd00385080180802d7106088081740803cf100318881120801ea100c0b4820672ba98001e1fc2f4006608b08f9000020804ec2eb1c00be0ac8a800240805a0d00030082d60800de706c4a48042034170002c6a052800040813b49002cd0805c5d01d80012080042703162480880d3d34004a080817f015670802a,
  0x588f00014080a33100e1588036092d77d00001c809a1db3f800620b8894001c0801ee300c14481640800d791702948094080092505c43c802a28d028001a3c1ff4001c0800c916a0e9c80ae080033d1425c0800c0bc838001a01b724002a0800265388b2080700800ad903d5c0803c0800a8183836880320800e2f0014cc814e080177b01066880f245895404e44f37ac005a0800fb313c638801a100a3c002a4b71200016080d04b00014480aa08022e1000f208016080013708003fb03a6d5004a08000ad47e2e081860801a0509b9bc801021d47c00063cc738001e08077cf006c0c80985d99ec00160806d39006b708050080a0210004d0815a242a84003208085f90001b880280efcb80002951f7400700805957003c5480060aedf8007808007130028c8806c080004708001c10765f1008c02a8f8023e311cc400129077e8002a08001af01c194802a884f10001a,
  0x28cdc00641016dc003846a09c001610de9800c80809cfd004088802808148a3000258804e080e77f00348c80420801ec105bdb8801a03d8ec001208000bf015f20805e080073705d93c81920808d9100030080cc081f585000108800e96eb9400301f5d4c0066080051100dba080d008000c701428081c40801bd71c6ec880be08059f3004824802608013432d401082ac228728007808222a300036880100800d8b108588800c0429900006049644006e08001cf01a9488036100007104897481060813643000db080c67c7eec001a7f7d500054083050500023880840802383012260801008141d300294080180801e13002370806c18fac800080800edb01bc8880b217490c021e0cdca8042c08021f1003a30800401a238001a080144002e08000b51b68588044898e500094080135d1d2c9881e208070ed00c434802aa19f900010080002b0bc9d080782394c00018,
  0x8004a307dfdc81100b7f74004897d47c01780b10e4002c092bcc900001c803a0834069000660807e024dd4001a0872cd3000070806008057610007308040552e70000808000ef2fc9608030b6e04000163eefec003c1442c4007a0871c6300003881840801127020d60827c4e8e68015e08052bb000734800c08001b100dfac80342401a400060804e850037e080aa080015d00e8cc8006036800002e08098b900189c8080080602f003a9c800a080a001001530803629e4dc0030092c23900003c800e0c98c80396208a5c003c09404c000a08335570000908048084a0990001208012080035508003b301b57d001e0800f4f007b00804808000e304059080180811269001d40800c0800089080031d0416b900b65582a4025e0800641005600832e08008532ca3b480420808baf012720801e0818ac000208458f50000a0800408002f900e8c8803801c40800040826fb30002a080420800d2d001af48020,
  0x286d00036081823500052c80240805d470032e480122a1ac8000c0c4700003a02eb8401500800d21005c6480ea0805cd1027d98835408004b100d470805a1ecce400602068a4003c01f284002c115a24000608008f905faa080589904b001bc0a210800440e0c90005a08292a900085c804e08004cf070ba08016080008b05229c80440801297003c5c8024492df401000800425006414800e01fd08001008004ff01ff6880260563cc00060cc4f000a60f245401407e46540208081d37700030c8078080153710e3fc81ac081bc1300011c801e97d9f0000c080008309b07880480806011000ad8806c0801a930527b08070080074b012690801e09c878d00000c8014d9cce4000a01c7e800060805c090006fc80060824ab1000cc0801a7ebb84041e080035b0c3ab0800e4e0fdc000a144a2000a4019c8800160800a1f003cfc8150,
  0x80009508002f9028895003402d21c001e080217d08b6c8800e0811ba5000494804008012df01218c800c019c44002c08001f7307e14812009151ef00002c801c04c02c0044080980b000af481b402adec00420842f0b0000f0801208027d10091ec801a080274d0088d880e208003a100c06c82e26de270000e0800dcd016d74800c08822470000c480ae4cc76001260a25b4027460255c008c080110b0050b480e8080402501cb3c80121bada0000c08117910011b8803e0800577002be480040811ccb000b3480960441480014052cd00048080009d022ba0803c0800e9526b8088034082b37b0005408014080152b000d188078272f38004608024d9000ccc83ae08008ad6d014080140804111004238805e0805efd005d9c804a08939650000f8800a1c433403b6d332f8008408003770c22c0802208087b3009cfc8024080c18b0006fc805a080253109e880804406b728000c08e92ab0000208060041aa00018,
  0x92d48100002c800a0800125019f088038080017524c0c88012080428500a9ac800c024d6c001c080983b00063c801e083145d0001088024080119b02ffa080ba23fd6c00a81aa2c402f00809e8f0066d4808208001a5010db88050019dc80042084b1eb000064810297cf1000820801475008a9c8072267f4802a80802c570015e88010152568005a080135d0367ec800e3704f8006608028bb02d454800a0814d3100019880440803b2104aa40801608044a100ed54801408002570a5cd4800608004eb1212e0802a501a340016080043f084ea0801a0922165000014808a0833c801cc080098f00588082de08047a5001934801608036110190988068080011b010408800a2eebac0036065f28000c6142b0001e7360bc00c2d4b9900084120a480142088510500006c81e80800f955073dc800c052bdc004c0802ec300a224816a15dab0000408003fb00901880060800b6f102bc48008,
  0x10000138db13c803808002dd054bec8004093bcbb00000c803804d20c0036080bb0900611080160806fe9014c1c8050081614500035c8030081034f0001e4801e710b18005e0803b3905fde4818e0807d8d0004108270080236b004850801008007000a80bb4a0006608cba4002a0801cb50daa008012080405d00099c803208017c90014c8803001da280004058950001215f324002c44fd640004080afbb00219c800c0c8eec00e61a001800ea08c876100007480280803ff1002ab4805a080193304431080ea0801fd30549e4808491cecc0008bf1e7400be24d458003c0811bfd000570823029af5000780887c91000020808e08016b505abf4800c080137b033594800c04ab4400500801d09021cf4806a0807b55012de0800e0800119080038b0178250028c29a540008080ed5b00527c809608003fb1c5d48841a0a4a44028c080042d01d8ec802409de540032080020b01cac08012,
  0x801f9706e820816808017d5000c3080800800bb70020b0801808010b107c16080640bb6c8000808029230057588048082410f000238800ca6aaa0016e08026c900c6ac804002294400060505c800020802fb30008a48042033e300126080184900295c81de0800a6302b368808467b120019258bc6c0108342804005a08051b9033dc880d413bb9000520908eb90000248038082874b000d6c80249c90c400cc0800a97003bcc804c1962cc00120824d3f0000608002088406500002c800a0800cb5002fe88006216d44002614ca50003c08008ef0356c881122b32cc016a038f800094080c4b7001968805c080010708001f7024b210054091f45f000038802230156c00c8372464004c08051d30009e4857c381ce40030080037700bd9c80900663cc004e0800d21011da8800651a8e40002080b467002a588022080035b0077f4808002a70c0006080c3470026d8800a,
  0x30a39c00400f6da4000c080024b032334800e080d5df0020c8804e094c24001c08005d10516e4813a07a140001e03c4cc003a5fc9d000440800059030e0880fc08b293700007080a008015d707d1f0830808024bb00b8408010b73f600036292e84000629a7c80014ae7d0000e4082c13b000428801e02c12c00de08005d5029e408006080130d12a28c801208025190308f0801005a5d0008a8f5b5400a808009a301f2fc807856e62c000837d134002a080ff1d002dc8814a080c27b0002e480e808000890243cc80fc0872ac01da12f498000256cc140012080008302ff0080a20829411000064802a080241901bde880fa03bc3403bc31c3ac006408050ed0263ac803205d49000340d36080096022ca400200800e590161a4801208001cd00bc48802a105f1c00100803533000f84800c4dae7c0048096b10d000024804e,
  0x8119050002e8800811a988005807753800540ddb5000240800db70035e880a44574e0001c080059505641880427ab64400321ed240000c080107b00101881389b5c8800b2022e0c017c0800d01002d8c801c8097e40050080238300b45c801808000d31a52048076021b88006c053f1000680802f750023c08276080194500164c802808083e9000504801a08007e100aa3080dc08003e5038d4881a60800053080014b15020d00be0d7af0002008012b50b4a10801603a74c00e62a1b680010129198000208006d31045fc801009a35c00c00800a7f84da64806e7b6448001c080024108008f9008041002a080079d01a34c8008080c293001f0c806405bddc000c01f82402ba0800dd3035848827a081167d001614813208006f168337080025f23b4005a04e0e800a2857234000c08011d70a813c805408005091ad05c8046033f480054080042d037d408002,
  0x8028f7014370804e080044f003eac801808008cb00537c803203c0e0003a080058f01200c80140372440030022454005208005ad04164081d0316a6002d00800fa7039400804004908000360223d400320800c11040c3080160e7c54001e2fda68000e0824709000074802a750788000a08002a107137c83180802285001254806208080ff010db08162030a6c00d003945c00140a0fc4001c080116901037480320268b8001602163c0006325fb0006631cc5c000206fda000b208018ad1e3e1c81d0080215b08b244804266bb880028080019191642880140803ba7007760801e0803b71000e248052080181d081cc08038214e5001d80852a950001e0824e08020c50206fc805e080051b00f8888062080a9bb0008748034085320100017480c85797cc01fc081586900207c8060221844001eb9a3a8004a080ae4900121c800c0803b110006dc800a,
  0x1be7000420800c41173c3480684763d40006080006b0c913080180f2360001c0800ddb15fdf8805a0800493003f3c823001c0cc041208002d70068d08006aa489401b2081d9e1000100800608042430008848034981f24000c10c1ac000839949c00ba080022dc936b08034081a7d10019c8802c0800883009530801caed24800bc080146f12d180804e08007730072f4807008000ef126ccc80540801f39007efc807e01b120000e18748400a608758dd000168804408009230039b08022055c2c0152080263f043d78819c0b56500006061ee4007e081490f000408801a1000067022b1480ac081de810002dc80e60800ef9001af081c201a71c01d4081199b000104808a6d58500018a0a6800006086a3d9000094800a080019112a1a0800c080152b084fa8802a0a3c2c00121a301000d237dcdc0048603ad40042080044598656880362a5e74004e,
  0x8001390139b08138106b0001321ac55c01200801a6b0ec22c802c021e0c00240800d55674b24802408003e500dfe480300b60740006d338b800461a1534003608000ad5ef9b080f6080835300d47c80cc107cf400aa08021e90f201880c405ba10030e02d35c00b808023590150fc8026b1d9b8000601c24400a608000c5078180802c201e48000a080c3d100045c803c145164000e080285b000680806008015c10112c080044b94c8002402b8300054a9fe78005c19d83000363d72c400b41e3adc000a2f38f8002408135c5002520810e111c54028e3d75c8027c080dd230010b0802c17feb8002a0800577080061f0048bd003646dd88001e08005170b2abc807c03533400d408222a700094c8030116f9c006606ef50004eb9dea40052100000b08000673dcc5100f808e8f5b00002081720800b110ae1d48006,
  0x800e2f122cbc8018080568d000d3c80040807beb000a5c80025b2b38000a0829d4d000564801e0b76d8000c080794b001bf0802405ca4800f6056a3c000e01dfc0004049e540009c085f67d0000a882dc0d6fb0014008001a505c17082823cc67c013870b5ec00a608001510800281030b11000e08006c5225914802401f0f4001c8da79400320805261004250802408144c100173880400203e800240801039001500801e080165500360c80260656180058080259f009768809e0f3ac400281186bc00840804955002d3c813a056d40003a0533c4017408021a100e79c81261aa0d800ec080195100584081540871f2d0000a883c80803c89008078800a08002bd21e3ac80020a6e10000a23592c000e08001f30397c08006053d64001c08012af004cec80080432ec00ca08000c708a618805666baf4002a08062d70086388018096ec8001c,
  0x80092300453c8048051c0c000c48729c0056511538014e080957500039c8002021838056e04c074003608023c9065df0805a08012fd000c9c801e080079d004e00807208006c50f39cc8020282104004208002872a5198804625db2c001408003a905cfbc800a040bf0000808028ed07a98080224c20cc001208039dd00043880306970c8002c02efa0007e080f791000134803c08009a31e77cc80a208012d1029a68802a080049d08005f300464d001e08000d308001850557d9015008000c127f48881bc04ed0001921ebffc007e080161500212080048fa348001e0804ac5000f548044029ec400e408090c10078dc80a008016db00288c803008001d300e82c80e608001cf08001df024321007008005ab010e00805c63501800521bb2ec001e02eff800f002e788011604bb9c00a68dd9b0003c0819ee90000a8801a04eb84006414dedc00300800bf501806c8044,
  0x15a284007a080565f00b85880300268180030053108000608029c3040a1480183a3afc00d608008e9024a8080da0800a1300364c80ac46235400803059bc01ae0811fed00052880480800397369ac88110080ca370018f8802e0800313005ab4807a08059e3004058803c081cafb000160803011e54001cc114a6800f00818f550019c8808a0800727009dd480960805abb01b4088042061c5c00423000003c7cb80800208076f100025c805a3ca53800244ec680002a080039701339480360800d8d00c4c080fa0804a810005948222081f32500034880f80fc988022808120df000398809626afd400f4080229f00e0dc8062507d900042080043f08005cf004c3d0028080018d84e88c809c03c1bc0056352ac800d601e72c009e080075518f1908010080649f0006f080020379c4003002139400160801319000d208044080303702f54880f008001bb00f9988034af5c300012,
  0x8000f101bf04804c0bb0bc003c08117d100038480020800d87622f90806a080221b01fa1c800c16eedc028e83b6c801340802b5505908080fa080bfe3000e7c828a01bcf80006b08964003c59ebd4000a08004d5004320803c08001250fd6f880540800161030e4080480800a7f253e9080540801b59002208801a08037df01035480a8080a11b00840480a615e1a80078083e0570002e8814617ad4c00060908dbb0000508046080413b050fdc800c0800bc34aa65480029a0af80082244674000e0597c8021c080026503b6b0810678783c011c081516100055c81267c7c6001c20800bcf1deaa4800a7a93580020095248900002880b20801cc9011ab4800601e768006e2b318c002408082250001f480482ae51c002ecca878007802503800900800dbd1894c880b40803517000c90815604af7c00c608113e30020b880e4467fd0001408051c10322588046,
  0x804121001aec8024951244007808006490a60cc805808001a508001cf00b9ad000e080ba7f0001a0804e08171b900134c800a08008f9022dd0803c336738002a080009d2c75c4800c080422f00066c802408009eb020274803c17d234001e4931d00008025900003c08004b10225b8812c0800e7501a530847a029c7401d410ccfc003002b534000a08308210005a08044080132d001958800a0806f83000354803608c47c3000018800c08001a501b000801e6957fc001804feb400ae03bdd8003033682800140381d0000a0803ae10004ec800c08013270519cc800814c1ac004008007090da244800608122e7000168805008004fd00c8c8801615c8dc000216e548001c080051b45f5a080f00812373002a00800c070308007231346400e6b0d98800a2080008b08e904803c2ea02c0064080009d0800409018025006c08016330107c480420800737021cd8801208069970009fc8098,
  0x8006072e7bc48190033234017c0a9f24002207e96000e6080048b1f8794800a080048139510080680800fa30020f0803c04a098055c1815000018080c4d300057080120807f3d00027c801a0800065027868800608010a51ac36c803c31f99400b80a40c5900000c802a0d6470004ea443e4020008000c7080010d22cc0d006c274eec00400a5ae6700000c801e039600000608008db01d70c80020800d4f0345d0807c023dd8004a0800cb505fb1c80046da55c006e0800989bd9b8080ee0818efb001cd4800c0800be9040cec808c01d2340070028efc0012080463900783081ca08033eb0042f4819ecd292000960800be102f3a480360801a69001208804202ba24001008613c00360800c9577fe68808a285d2c0008080096b3c256c8004619494005408019db116574801837fbfc00080b854c01a801d6040078088e4c500006c845e080d1d700795880a2,
  0x8074e10009908018097d40004a080029300753480be0442b00014080af090017c88088511578009601effc0036038e20007408051e30057b8800a080062b023c3480020803c970258a08004019c680012080ca5b0016d4807e085479d0001c88006c798b4001208033d3001668803c0a8a50004e0800a6f1c68e480d40736b400e232fcb8009c0800a211143f080360801f67002a3c800608008e11a8ed8801808010c1001f3880060812bd5000aec802c080313900293c803c08013ed0088dc80be181dd001aa1117ec020616d95001ba44205c0090080028700a05c800e08009f70718c08012a2ea04004e0804e350134008048cd2fd0009608b11400641b1a34000e08008db0edf2080585f3970000213a864004204b9380012148c84013002979c0062081280b0019a08016095321b00000c803c080134500285c801a498b380066,
  0x801fb40018089b699000024802c0809dc3001744803ad28d18002a2cccf4006c0805135002544803c084a7250001a4802a0800dc94f6bf08114080049d181d28824e080047f051d6c809a0800a9f0050e8803208006559508c483643f26040054087c87f000024806c08050710056c480b40803c4f005b8c807a0196d0000a081b81100027c80860800293256330802e1e3924016489c27c00540800d870018a480040800107276ad48002080159b005a2880041fd4900012081dff50001bc8020057934003604f1e00046080d73f00060c802003c80c01189d2ccc01203a94c401a602a058028808b7a310000b8800a1075a4002407c2fc0024091b54007208004ff01bcc0801e01f8cc000e067a18002208542dd0002ac807804f3d400060da5680038065e8800300812e410001d882f40800277005e3080c001a590001608004698181cc802a,
  0x4e4b000182274600048080095528a1908030080214100a8308050044ad0009008000a703947082c808002bd400aa0801e080509f0079d4800e38e948006a0830551000054801a1886c000400d77c0006808024d70019708024133018006a019884001208004b10092d080988abb00002808001914bda70801e4d18f40008ac0f04001608018df0760988036236e74003807b50c000c7548a400880806401002b44807408013df001f9c8006b13140006c02cb48005e0584340062c928b8017a080068303471484f2080d2b30026508294340a4800240b176000120f9a1c0016080235900ef108002080431f0009bc80580800eef0a68248018080f80500039c801208002e70abfd88024080039700570080240b89380008211a98003c080016f0150d080a008006fd7c9530802a080990d0007ec80085bb9c4002a074ff8000a,
  0x763eb401160801609000bd8819e0802e3702225c809c19b95c002e08000d303dcc88114180000dc948c0c01404b7a8004008012970061c880360800337065cf4800c080043f70d94c805c0fa0940010080078b0561b480420833cc70002e8804e080003d186d7480324f70a80168080024105514882b808001a511f2488022839874001a06bd8000702111a0000c08003b91b7d88802a083911f0002ac80123910b000b608277c3000a8480fa080001f582db080121e4f440006080028701218080b00e4920001e08036e30023bc81080807597002adc819e0abdc63000008813848d10800cc133ed00010daa5d0000606adc400540298bc00061097d000207a5e5000344988e8005a0800d792f8c148044080122300a3f48516033ca0010c0819d29001a288074099ee0002a08000c51b06d4800404436400180800c9d0263c4802401be94001e,
  0x8000b30a2be880140800a6f002c608012043c3400a208015b5010bf8802a0800647003fc480de08096cb0015e8804008009ad0e60888096080061101439480020828693000de88018080004f082fd8803a5de5a4006e029bd80006695b34002a080fc01001b08802a4c87fc018c03610402505c40cc014c0306940046080051504bc788030080011b71eff88002082c495000074800a081eb5f000150805a08060ad00186c808a05dc78016a080074b02c71c80e8080018d08001a500e67d0032082bf690004a0803a18fe4c01aa080025f00f798800e087fbfd000044802e0816c43000c608018080048100a890800808004ff004f60800c8b79a8008a06b60c00a80802467007ab4801608026c90043f8805c0800be900374080dc080005308000b5069f19003c435e7001aa0264fc005c3154340054087c85f00004c80461a5bf000b00fe0b0016208001fd18539c8268080030500ec0480080811b370008548034,
  0x4faa00008d1dfb0006604336c001860a24c000455167c001a08505f10000388082028e84003e082e62d0006b880ae0863e21000034803c08a213d00004c806c045314003c32681c00d2080b1f10019708052080321d023afc80b00801da5013c04800c0801a690330dc8010068304009cae94ec003808000354949a480549d629401320800ce5012ca0819e1b44bc001208001fd00c34080163cf24c00180cd77c0006132948000818e078008215e9040038080c829001ed48550087c5400d804c2b4001208b3c6900006080c0032220003c19a238001812a848005a049434003880bdec005a0509200030081ac33001700807001f7a00072080009d0170dc801e080074b01350081680801b4f013890800cd46c2800b44c383000200ed9d0002420a5d80022080042d05415c804e,
  0x4170cc0104080139100be4c81ba080079f021930802c08004e102d598802e03e9f40084429b9400b6080025904d608800602038c000a080050300c468801e10bef400fe01de1002e2086fcc00481dd784001c01c86c00268b9048012c080020b01df60801c06f918009c03e7f0001808002c528ca4080a40801d69003c68805a52008400421af5c0003c1144e80028080109d003678803c08000c701de808060080033d11c34080420803d7504bec48036058530003808000530c8320803a38082c006e08005d50a4710801628db7400360800ae7006eb8803c08002d7080045d00ba0101d40fbfe8035408168110001b0801897f380004a2417bc003093f1ac00480807b77005524801e08001df0383c080160800d033b8efc824c06f564030c084c6c00080b3c54001e0810327002968801ca586a0003208019ed000e54802e,
  0x65174400060331980048080031300ead88012308a0c002408006070036b48006152f700030081c50b000090817c0809b3500a0b8829e0f19bc00a2156fa8004e0a6237900000c80600e30c402d6080a135000690803c0806ee3000d98803670421401daaa94d8000e08002e303fefc800c0a05ec004c17217c000e0806f83001cf0804202141c001c080049d011fc4809212937000120614b400060875f5f0000808024051628010e08021af047a9480f403747c00de0803229005b68801408028d5026890803a08104a10018fc80203866840012080080f1170f88024545ef000101cc5f0004a08000df080028d01013d022e3063a0016e16ae6c00ea01a29000120804531001f7c800a08000ef08002ef0949f9006209044c0202087090000602a45c00420fc7e00006080098f02871c80320c4bd00076da3f34003c,
  0xc246000600809b2700e2e08020080040f0996a080063128e400a671269800420800b110178a4800e1a4b08003601fa6c028e08887cb0000e0802807ac7002a61f2cb4019208000b308e920810a511eec0006038140015a08002cf0e856c804e6db03000020801aad00175c803a050ec800de0a968c000c08000f1080013d2072350078c3c0840050080b9d100055c804207195000228663f4007e08071ef006b10800e0800c610038e4809608003d765a718801e080018502497c8010d8258c02cc0800239080033501c27504e60800653039e78800c0800ae704d8f080b8030240003808001eb04c090804808002f90691c08012069c1c000a287d78008a080119b06e9dc802a08001a5067b608032196cfc0022201d08000e311d14000408003f10312248080080ab190001548064023c1c00080801c190602cc805208148fd001428800e29c984001c,
  0x80091d03a8cc80481c6eb402c4158f4c003c1b96e400140954b4d000014802a080065b38a650802a91331c004208052eb0020f8801c08021b50597008002080427d02fa1c8072080037729f34880060823d3d000ab4801e080021d08002a5028551010272bf5404da70e338001e2a3cbc008e080bd610017408008a94cf0001e469984005408040670012a4805e080206305eb90801e8b470c000608044ab0115c880320804e4f000fa4805e080050b0a2a98804208f36f50000248050074f740054086334300005c807c08002779961bc807a01d27002260518f4001208396a9000180800c97f3f80024080017b00ae60802c080035f01f7a88010020328004828f87800380800f5b002888809608258d9000734849c080080500426c81884d05e400180fcb9c002ea78c080078026e08002a0801d5d0f3b6480025fda60001c080074500adb88080080179b0056688004,
  0x83f16700036480340800a630015b480ae365610008608210c70005d4814801c0d4002609f1485000008802a031eac001e2ddb3800040800443020a9080ec01be1804ea08118e50006e48018082fe6900009c803208001e70800679009cb1000a2e65cc003065787c00a4083c9610000d480040806809001434802a28000057a40a880ea0800bcfaab4c481280800fd100670c807808031190199c48012081a80900020080b82266b0001a61767400040311f400060ad5380068039f2801920827121000c5c80d20dc25003d808000d308006bb01970102440801f510172f8802a088ed0300003c8026080387d02202880841c9d50002a04507c0010080006d03b1fc8018131cdc00320800851007748800a280ee400660800925006b8880421000175166fd4800c0acaf4001e080006b080047f05cf110044180e98001609fde1f00000c804e080008908000e908b74100a808024850bf370802007af30000a,
  0x545220003c080107b1935a8800615027c00f299edc8002a0805f7b01a8fc80460800c6d138138803008001670bc688802a04c0bc008aaabef000203bf690013208a884004608012b92324a08006841074002c5862dc00283c9f84000208002ef27797880180edfe8006a0801fff0545c4801e032e38001e1c37ac0072080032bd3a4d880600808ad70137b8805a083fa9100003c820a08001f301da00803e080094d6dfe1c80b208040610416a08474080063d0171488168080017f054888806e0221d40030080018501dccc801e0347b000040800509042d6880066c960c001853df3c0032084a4230000e880a03cff48000653889c00aa080267b02d668805a2a952c00041d634c001a082af41000118802a0802507053c9c800c044e24003a080700f000c78807a0331f4019e0947f8001ecb8ed4000c02bf3400c0,
  0x80247d000b7c808c0803d9103028c8028080094d0b5dc48120080093500789c803e080006b08000c50214d1018a15f7bc010e08000170ea000840e08030850162fc813e08007db08b5d880080f4dc80072080835d00253c802409456f300002c809a041ad80044081442500019080640800b47168ca88062600ea400540800e27001844800c081af53000f9480461d01a8000608003f51387ec808c171a9c008208147070013b08014080042528c828806c0de31000e202250c01c208390d30002e88008080017b08001af117699002a326c5400ea62fbf000060805585010f1c82161204280018094ca8001208b9491000014801608005f30061988048080006d6dd7a880260800dab0095d480be01b1e000080cfcb0000cd5822800a0080091d006168803c060c000062080386500440c80344f02fc000809d8eaf00001484081eab64013e08c5e2d0000288040083dbef000648803c08036b90510c08030,
  0x450df80002102e3c00480800359012dfc80300819d8f0000d4801c433c4400c003981c001208001bb080022d03af990014080269b0007308076080014b05271c8002551360001c0807019000be88050717ce800160816417001e3c800e049a8000040800347046428805a31cb3c006e72bd68000a080433903aeb480ce08723b500005880041b6210001808005ad094b0080840800c250043c88042035f3400141e5b04001619ad60001a04924401ba059628011a0800125080020b11f85d003e07ee480132080017b08004b1023d3500dc08003fd0c22a480a208001fd080023900a9f902360804e0500175480f6080045d00547082105268100010090c30002c08000a3080024b0fcce9004627eacc00800e059c00a8080236b0040048066080d8cd000550800408004ff061f9880060801369025c748002039d48002a0c572c000608000a7080018504f2b9001c0b142000560878eef0000f48010,
  0x80013700dbfc80027c4fc0004625308c0012080043f052230804208000b5080010d015985001a080064d2ec228801e18680c012411dc0c02548553c400400806179000ad4801e214fb0002002737000040803c0100ec2880743c3ec000180807f6d003730801e04c09c00100b823c007e0801a230044e880c20800071080009502016505e00f1974006e080a5a300051880105324580080025ef800340777300026080160f086f44801c05ba040062238bb8007202c354001cd4e0a4000e0f5cb0000a0803e23002484807e080006708000a30bec81001e0801f85023514801402ceac000c08015290190f48034080078d118e84800e080024b276f80807012be2000022388d4001e071fe0001c0827e41000e8880540d4e800012041814005c080371b01399480640800b1103bf9481bc48fd5c00020800175272720873808133bb0005b08034,
  0x8286d300016481da080568d0018e080fc095fc80058804588001205661c001e625098005a88b954003208006c5004100802208366f7000804807e068c400030080006d40b0608006080109100126c8036080017b080025f0187c9000c080003b08000a70555f100cc0877ef30000488054083fb9900021081c807a100018c0223080014080022d0076c080723e89940004080f52900320480200800e6b12730c8012080864d002410802e08009f70032348026076c1800d87f99a8005e0952ec02d60716d0014404057800200812b3b00032880600888321000118802a0801e71006c64801e0b1de8019609820e700000c806608000e508000fb0907e1015e1399e40094028bfc001e1c6080000c0807f4b005898806e39621400304773d4001e08023bf0096b08016051edc000e080a7570002d881964e13bc01080830d43000114800820b724003c0801d9f0ae46c8010,
  0x467150011445e0d8056e08001fddb0b948006027ba000c20d187c0010107bec01400800685034cc4801843fdd400180800a3120fefc805a080856d0024e880044cba20001a0811255004dd4800608000df08001330a5da1009a18077400022f915800527c0b5400021fbb00001e106a14004601ee28000e081d3c3000134800408008db019644801a02e3a000344f288800a208063c1000e04806c08247c1000ce480800800e590034b483168e8930015608001c9062dcc8186080003b1fb9188276080026b0e0de480023b3018001e0806557002f74806408018a700480c80082f356400121060100016080029308005bf008d55008a0f67500002086efc007808001f3013b14801804edc4000401c77c00ba080035b0cfa5080261dd1940096275738004851ef1800307178d8024c127910004008000f1200eb0800e,
  0x5d438005608032cb023d5c80460f5a0002dc080035f063dc8815208039bf003df482f2080161b006b40800609e82c0020080220f012a6c8016080079f0754388050080511700074880cc080059f0e0390802408007db0063e8803a0727ec00387df98c003403ad7c002c080031dcf2bac80060812f2b0004888070030a3800bc080095f008840808e080a03900066c803208532cf000040829e080023300d6a4803e08001614a7818804e08016af1a7ae480d20d349800160804409004314801a1aa2480030282b7801e00800f4300a978825008175e100061880fe02f1f400ee0800223080068500ba31001e01a304001e08023ef00c4f8807e04e21c00661b9090005a0b28cc001460089c005a1fa180001c089be9d0000188018040bd8000c0800529109e0080180d85100014293c0800364b7264015c0198ac000c044d14003a0802ccf0242e88044,
  0x800c2f0186b480260f9e18000c3809f0003007435000c408127fd0000d8801a0815bed00042480d02676b4000e0347c8008208004c711490c817c08029650006dc801c02718c006808023270007dc8006080653901074880a20801c130022cc80825024a00060081c08b0002a080021f534c003c080150501e01480de080008b08001c909330900520821a090003548120ae732c0012100c20005408012c10022c8806e043de401903d6f8c02a6b84af0000c08063eb000948808601bf5c002809111c002c0800295013c84800c07f70c00540814f4700079c8072080031d21988080d8080574d000610809a097ecc00d4361664025c080226303daac800e080009d21932080d8387370000c0800a39011a08803406c0900048028fe0001a080697101f9dc8028080078b027ccc802a0803145003eb880ba080f043004f4481401d5e1c00180665cc0016,
  0x805e27000e3480960805db9001de88008080bc8f00018880600b417800520807f8d0044ac80080815b1d001a84801608010850e58a8800c775a70000220b3640022082abbf000318802408000a7a998008008027a90003408004c701519880c2080a10f006d0c80ba081910024a53bd940278196e740048471994002e080033b12f2a0804a0813c0d0024dc80042d1fec0072383760000601fa9404b20800d3d0b74308004cbeab8001208001b1d3191c801a01dc30000c080d9390007a8800c0198e000a6080097111526c80480b7444003001bdbc001e08112a900079880681eee78006407af700128057f400150254020010030fde00158080c39d0027d08010079950000239e4040010080092b00626485060800d8b0130a080100800bcf020580800c7a365800480807d63000378803883321800be06f414003c,
  0x9de0db000018803c10e990005c36413801e40800833208e9082361cc2bc000a0800449a36bf0800e080496d00032c80540800af30014e4800c0800b2d00c97c801208004c10492d0802e20e92c00ce01dfd800be626a9c02a247e1a8005a0800d2b07a68c805e185c5800747f2c8000220801c8d000edc81562971b0017608010f3010d0c8010080134f09252c800c08006fb1c1d0c803208005151c3268806a25d5ec02b40803bd1044ffc801801b064007c32f0ac00720d3440002a1ede2400560801afb0913c080187e11f000180804b3b000d60803c17d05800040807d4d016b6080300803497081d80800201dd5c001c04ebc4000208001a308002230119c103a8079ff004fc06a458000e1716bc01140800e9b001ed4803a4488c000b40801b73017bc88012080856f002f94800e0804c0d00fd188004b20a10000208819050000dc8004,
  0x8002ddd6c500800c08001a304b438800c081e70100021080b0080e8370007908082225084004208002bd01c51880ae07f2cc001e0ad5500068080d957000b8080de0800265080037700863d001c0e80a4007e08010c9068cd080b608036cd00431c83880dc194016208324d700009081f80801ec7000ea0806212140c004e0af40000065b3364007c0804ea100aa4c80020c2f3800180c67180010750918002c0800d3f028a30802e0cd3d4005403015c000e0801e8f0028108024080a8370002d8801808065530133e8800a03e784006810683400643bd1ec024c080303b001be481b2076970000665f9b4005408afa400060207100030080045d0c3f70801659d954005c5630d400fc4f120c0012083d22900053081680930a000be05034c020a085d08500027080c6080041b00866480201d07ac004c080095f71c7e48012,
  0x3299ac019403a954003613df7800182277c8005863c1f80014033c20002808085a30002d0808a9b2c5c00320add3c9000008802e0800a31045f3c802c08076db000e14802a7b6fb0003620c0cc040e78ae5800580800f0b0219a880189249a8001856f268000e08022e100235c800c080015110378480061e8ae8001c08006410150c08078088918f0000908024020b68005ab961fc004208003c7005eb081b808000f10824608430080010101530080240b905800020a0a65500001480040363cc0006b57ca0002a088679d0000e48032080009d0774f8801208bf7df00001480460801d75073488804e085734000e08005650422808048666b900022081c00300009c803c0800fb300be5c800208001d3007d50808408302fb0000888010080008b2a178880b6092a901000014813608006fb0ba9f080a402cfc800ae0800a6f0196dc80369552200010,
  0x805da300045c805016a4dc00060b8288000c06469000281d538000483b8410007a081a42b00137c800408006fb12a83c80500803a270044bc8046080006109e14880240800269086280808a08021c1000c54804e8e6a700014080fc61000d4880520801d4b00204c803203eae000821cb6fc000c08028df0604ec80ec0803bf5001e8c800a0800c9d6f40c8806c08000e90474c0806008007db03db0081943c33380306084d335000034804e0800af30034d0803a01f52400540800e8f01ae74801e1221a8007e08028210498fc80680fe95400ca0800083048d08817c056d800006141554003604a888001ccfe010006008006d3021c9080902f9190002031d4b00094080032908005e700b689009c080166f012db0805a067d9400f0080128f0f11c480020de238003c0800b9b0229c080160800cb9001d3480960f4878010e0801eef01245c816408189cb00011c8124,
  0x292188000c06eee00048291a50000e04552c0400080545f01d15480481a09c40006d138c8001408010910023f08058080143b0013808132080fc010005ac80500d20c4007c0809e3300147c8020082bb6100035c801e226d98011a0b87fc00b208040210071708078080421f02f58080322aba34006c0b0e840060022ec4001e0503d8005a08023830736ac8076b550480006058ac4005a13e1c80002081a32d000104803c08245c3001054802804a8bc000c5f073c00141b5e0c06000801529001cc482280800a6100ff14801c080f8ef002424800664c278000608004fd01476c800e080032b68eea0c0d0063480008a080015d64e7a4803c02798400860212d800100828c07000348802007298800640816a9f0000c0801208001cd0775ec802a0800115080017b0959290006081942f0003b48042080017f028728800608000e9a6cd04800c,
  0x22fb8004608014750036e4801e47265000120800329033054800c1fb6cc005acbfb80004e0804a0301b60c80180807b7700908480140848c2f000074800a0704e8001e080033d00b6c4803c0e5284000e042128000c080043f080060d006a91001665010c00080800241017fd48028080aa830075e4800e0874e8008208072770007ec804e08004bd015dc8814c080321d00913085e208122c00ea0808df7003de8812c0803c43002d4080d6046d1c0024080f865000174804208000e906a6f8802a26cea4003c092cf400080800301011d8c801e0805cbd008110800a08009f50ffc6c809002562c001e080142f0dcec080360c336c000261cd30004006de3000060338c4002a08014b1006e70801a689524002a082575d000578800c01c450002a080928700b0ec8010080050b109794800c0800eb10085a4804e080095500f078802a092c0bb00000c80325a2a10001c,
  0x80078d00846080f008003cb066600810e0378540014080194500bffc801e08001a305ff808028080006158c590803e0e340400040803e29006bac803208ee9800040800bcb06534080244a380800561dfeac047285c3f802a008002dd0800649007a59003008034810004688020cf9ec800702896680096080085d03b43c800804531c000a0293880020792f38001e04526c0030080015d6c8cfc802a08009052abbb8806608038e300190480100476940014080062f0099d480469492d8003e01c06c001008018d900a6d4800e01bfb0008e0805281026db480060800eb900d818804808020fb003a6880200314c800ae064d8c002208024cb00e298801a080096b007c94801e08045e3009d88809008098cf001e58803c18fd7001c80817aef0024a08582097814700001c835408024410c4e1480360801eef001ac8802208007db0056c4800202ef40000a120714007a,
  0x800aa90da070803c080a3b70093a880120874971000024805cbfacac00160806d990002708032b7062c003028cfe4001682176001aa01a3dc0336080179b000960806c077238002090e098006608001eb02b63c80dc02a17401820801aad139b408010b4d56002a813841000964c0a6c004008052610036b4800668a8e8001a0806b390127dc805a08000a305ce9080040753180042021e9400200804639000f94802e0805e850015a8801a3d2ea40090081f3cf00154482da03a38002fcd00dd8001c08323bf0002d080200800c2500419080580c13e0002ad1edac000808023530871cc80043efd8400562f0a08000402d0c00042080aac5007d6480300800ab50d953c806e126f8001e47cb97800d20e645400300805b97000f3c8002340390009ccca748004216771c00300849baf000224815a,
  0x807e9b000e1c8012667890000203b0b400400533340072080006b99e47880c0080258d0010c8801408017a5000fe0809408002c575e4d8810a0822e9100030480162082a800a20800d79005c348152080183b064e1082e608000c5213dd4803220a82000a20800cc7194a5c803a08044db00c8e8806088d688005008055a9009bf8800a03336c005a0800025080055d10080100cc081314d000408817a081bd250007448048097d9a700000c8020080f6ad00025480be08097d900706880264da554003c08095b700ccac803a087905b0000f0802c19cd98006c6fafc0002a175cc400d62db640000e080292101922c802e041e0800420e85fc0216080d3750002b880a4084b5090000d08048083260f0001c081da080035926176c82d675aae0004e0809df10004948046042dc800241c27b00054095ba4d00001880020800b5d11c99c807c08036af002d0c80020801139017db88046080010f0800611019bcd0096,
  0x2cd90000740884b3f0000b8802e08014b103af5c8080d4afc400400acf1d100000c8120080103f28797c846a0800a6f57c088802a0800709084644800c080edf700019480900b9fec002402866c006a0803db5007080800c45eda8000201ef74002490bcbc00a0080098f711a7481d6080c9d9000b90810c08000b308000fb02e399002a080011b04bfb48020ca19ec0094080008309e1248036080001708003e50a06b1008c02fbb8001cd57860005a428c1c00f072d374010a08064c10006f88010c70ab8011c3142600090080121f344480811e089cd990000248230080040f00ccf480a208001af086ce080f408063670010f8805a0817a4f0001ec801441f74c003606d810004008caac9000030812e73804c00c60ad39800581c351800540e4510000eacd15c00060800c610a2118802e08001c900b7fc805a039fa80054769d700012080030108004fd013f5d000c,
  0x80006d0a02d480244a7e6c0010080018d02646c800c09e07c00080801cb5001bbc801208018fd002cf8802e4ca90400ba080fa4300070880aac25d4400907c67fc008804061400fe080079d00876880e40404800106082b57d00005480ec0800d21035f5c839008002830396a48042080035500ee7880dc12f540003e0303f400360800685005288801c080092f0257a080f60867c2b0001ec80480873f2500003c80260809b450096088034080118302445080360218640012080049d003c6080300800049080008ba6680100de08005cf44a1bc8014064f4c02640814e2d0000d480d60815db10005b8805c071b10000a080f96d004d1c804a0803daf0005a88022080a24d00b064802a73a91000201cc63000460e9cf4000c08007510a5aa4805a080188f11be788270aa059800840806ff5002490802c269368000a63d794004a088c869000130800c081736b0009388078082d7730002088094,
  0xdf0fc00fc080d8f50079fc85888287f401600ae6b40020080ad3f00040480422d8348004c102bd0000e080015b050a5c802a08002572b8a4080460805aa10222cc80140473740028081f73f001464800e203c60000408007cd674a488006021ec4003602b5600036080c8ed0003e480247395b4003e084c41d000050805808002ab04fd4080546c16f8004e0800bfb0132cc8242080628300239880dc0285c0056a0814fe70002f4805008005b3003bcc801c01ffbc0042084b0df0000308032031444005408fe3c00640a87b9900000c80080b983400485dc314004e080013708001d302cb01000a0273e4003208ed7800cc080215b029fb0808a08b5ac000c080a53500040c80182049ac004003813c0038080ae4f00019c80060802f05017158800a335e74006c0800d3d021dec801e08014bd1586d0802a0800f530018fc80260abbf00042,
  0x8000fb080051b02c0e500d0a62bc4003008002ef0065c48032973e88000c05f8c000a81f3850009c38c7b8006c080233508422081200804b25000320801619113c009c695cdc005408008710034d4802a0802327055a4080300e75a0004e0805cbf0053ac81340805563001da48466080332b03fc9081b80801db70d4720801e08001cd0800445025125000608001cf06af188016c6a08c00389a8ebc00180863d5b000034801e08019b1003c7080280be80000488b7bb000240800af3062ef880b41737c0006e27a93400c608031ff000b38800608007cd012934805e08009f5012150806601e03c005a08009e33e58f080da05a25c00348a3b940050080188f00125c800a0d50c000b4027a3800a22051f400424cd130002c09336800340800dfd069ed0809c2b4f58004816ab68003c080132d01cef080120800a210373d48068270cd40024,
  0x80178d0071dc804a080017f009670802a081b6af00050c801008069c500c51c803eaf2380006008017bf00574080a023dd8000aa080841100e14c8010080281f001c2c800e040ed0000a08041ab01abec806e032c00012c076d3801e00b02a8005ad081ac002ec0dc98001808088fd00c2b8800208078ad01129c802208000c108c160c030caa40000080800a3100479080d63fbb5c000608001070e80f8806c080299b00072080247ece88001e152934007e091aa0002a080161b00861c800608003b300ee8081b026796000080808f002940805c75000ad88070721fc8001e080001d2da974800c081027900042c80060b32c8007e0266ac00500800fad00912480060d0c00007008006171072e08050045f80005808017330e79f0806e05b8c400f0080f7cf00141481a80807b37001f7481d6219a2801f208004fd0164fc802e047a48000e,
  0x800d21689cf48006080011561f0e0800e0800577003f2c801c220efc00840800dff4660ec80660800ed50cd3f880446039500178029100012e0cf10c00ea0803481009a3080280801ad7000d80801e0819e890008c480620801f3901fd808030080c99d000e60801611822403180800061080046907c56d02a21a3f800078022b10002256604c00b423cb8c000c0800493012fb4803608005b300f120802c0804459001ee8802a0801529003914801e0801511084fc8803c0802441001100800a0578c400560df840008a080a1e30037ac80ac086397300021c834a08008bd342d40805208010f307d99480264f2eb0003c0797d800101d5e7800c008c8705000078826649855c0348080220f02eaec8046080040908004e100999100182fd2a000067604ac0012064770003002175000080800853006e80804c0800c7727fdc8804a07cfcc000c080562f0003d48018080089f08008c3001e1d0004,
  0x9786c000c054dbc00180a5f84700000c803090ca1400600c4d6400180d71fc0024080024108007b5008bbd0138083abcb0000b4803c02af6c0026081073f000248807806a9d8008412f4d0073c627738001a10ede400240b159c001c080522701590c80067deab800540808b07002790801a080353b00110c809c0800c5b005c2c809c0806e03008c8c801e088378f0000508028080015d289b0080540800067087108801e0801df5006ec480362a0690003e0907bed0000148054080b173002e8480b4080092502bd9c803a0875d6300003080060802a2502e074805640c11801f80862fa500018880700802d650009d88014080018da8f70081f608001eb02850c806c0800b1100dd7c80c61e8eb002480801105009f2081d208f04c00a4068504001c080006b594cb4813a08003350050a880060868e4005801c284001a08202af0004188058080624b000c188008080260f04b1188016,
  0x8010bb1b1ecc804a02346801900b746801a60800d1316de4c83ca082ecdb000078802608002394fe68c802e0800047474a80800e081d64d00069480480a28b400a008004096547bc80a2080037761821080bc081bc710000c8800422b330002608026810039d4800608001fd012488802a0800af398d53c802a0800e1700ca10803a30ff0c000c24c5c4001a0ccf700028080008b08001af1413c10042080e61100018c80420e9a4800a235655c00140810a7b0002cc80f606caa000360803e29000b148010020c0400923a8110002e08127630015cc874608014592964c8811e0800d01279ccc801a0650c8000a181a0400061b6048003c08001c1cfe7c0800c210be8000c0804dd7020310800e0ac514002830faa400202cf81c01f601e768006009c3a800141c55b0000408085cd0012188014080063d0eef60802401e748002a080015d0c7ccc8094,
  0x80202901398c805404952400300802d1f01d22c803e4ec7400064b0ed58004e08000bf08001af012a5d000e19b4c0003c4fdab80060674ff800040800101069c00801801d73000063d4484000e080184d0058a8807c08089d1000390807a18832c00540974cc0060080045513a734807e081a23f0006b8806408055670220b08014080f0e90061a88034080011b0800409010201004808001a50956d080b0080015d01d330800c080010103747880660836a550000c4803a0820f0b001488800c6075600168084c687000030836e08003b9052f3480fa080045500f900808a080730d004164828208002dd0098e880020751f4004208022db0006e080662014cc00640800191197e74805008002a10476a4804208324e3000308800a4c794c000c080011508004070446c500a203e2c800143dac9000a80800089123f40803018ffe000040800e6b00631880964a5cec005604c28000a20800fef0117ec8040,
  0xc5b0db000004800a080247d00d8a8800206f57400280806085000a4480960801a93001188805a08000530501e4801404bbe40088080144d00210c803e0807e9b000b00833c0b9de801561f4fe401ba08004cf0054a8801a394054003a08002d700984080066d9b0c0012085b54d00009080240818bf30003a8805a0800833004b84803805ad3c00960b27d8009417a1500224081195f0013d8805207977c00e40802c17002bd48014080f6eb0017fc808e0815d1300292880020801169013bc4805e081000f0001388068080067f015c288064406380001e08007d3013d7c808c080da23000b7480f60823b7b0001c080480801499002f30800a0800a3925c9d480307480d4000c56e4c400e4080013300dd9480181e456c000208054b301b9888030080e33b000ae8817ab3629400e4171b5406768a0ea000560800655071fcc80101012d4007801e2ac00420802bbd018ba0804e,
  0x80100f1745f8802208002c508003ad01b0b500240800295049b24803e0800101590110803008003df00db10804608021c100297c801e0800053048a08c24e296c74029408006c50080d4807c08280fd0000fc8050cc42ac000a080051101e37880ae08020110c063c803627bb50000808000c1080035f040601002a021d3c00b206c7c8008a94fefc002a08008bd025da0801e0801a4d003ffc80120803847000480803e0cd3340058080210d00098480de08028d50006188002080132d0011d480520803a5b0010b0804e08065a501b2048060080524301b534802401e0840086080020902aec080040830c83000108805608009770213ec8036c678e00064080052798770880200a480e1000008833c1d1860012c0804e9100761881ae080246b0540e4810a08381770000b880360800883034874801c08000a308000e96e62d5002ab22f60006e041fec00160203b8004a032ddc00280802a0100b5bc806624259800a416762001f2,
  0x808dcb0013e0806608086f500063c803850251c017a0ae890005208005a76020ac80800c0b9c002e04d010001a08135070006f4800a0800071080024103e41900e010770801780b2db8002c2d50e00060073be000901368400028084f5250000908030616470000c08013430e9ad8803c080b249003780801808b558500009080860c116c023a1df4d004248fb0f800780801df900d428800608003df244c5c80200802983063ac480460807d39003fc080863d558c000a0802063001da0804208322f100030c80140802b970011bc802808004430048e480080ef29c000660c2d8001c08000fb946d70809e0803637008714805a082ee250000a0808203170400183aaab4001808093ef0056ac809067ed2c00de6cd0200042080016717c1cc80960d101000320816d2f0001cc802208029f3011f8880500800305064fa8800a080059501658480560978cbd0000288078,
  0x800c0700a500801e10a16c005a080103d100d10806e0801d4108915c81e41696a400360fed00078e5cd0ec002844ce5c0006080003d1309c8807208bfa4000607ed680038081a26f0004a8805a0802c0902d4cc80120807b35011830802e0803fd30361a4803208049630011b08040080033500789080300800409005eb08018218280000e0813dbf00013480180800d3d009d0c802a0d71a000120800c252f677c8006083576b0001f0800c08005ad0185d8813008019c7004cc880d8067188000c0ff93000324b363400829f1d58004402cd80000c08004c1080057700437900d808e2b801b00800dc7159398816205c93c01fc082ef8700006c81fe080163d003ea0818c0815b69000648807808089570011b8801409b7b000220227640008432664002208145ed002d18801a08003b9048ae48012166180003608070f9002b1c806414c0040030bcf7b40066,
  0x2b3160002aa4d224001e080011508001331f31510028080289f00348081ca0fee4c002206007800020eef4c005a08112f900287080100829633000870802abb9adc00020802807005eb8802829e8a8001a115544001863eaa400300801b6502ad1c80e8080045d00699c8032743ad0008a7d0e34001c0801b7f002db4801eae7ba80030080187f01d2c8808408145490003c080665b5174002608e23802dc08016e10770f0820a33982400a00800f3100293480360800137023670800e0800b2d1e1e7c8016080001f1a6e08802cbaacd00088db9f0000c241d69401e61a13100100080020b026250800caa8ff80024820fb0002a087f0150000b4803208125990014c880123587e400401ab68c001e0800e9b0054a8803e080a1050003f4800418651c008608487d90000b8804e09a5ec00221a089800080807efb000368801c,
  0x1ac70006e08006bb007db4801c088d04005c0f367400640801ec70870b4803e08029d7004a2080c4d0a6e80066080008907317c80bc2e642404024b1430000669404c001c0801297001b54803c054f3c004811c664000e019738003633f82c022002cc4c01c41128ec003a080033d006300801a01b6dc0010080061700363c814008122400640edccc00185c9d3c003208280850000d080100801f49039630801a37a294004613533000a8030d20003208086ef008f44800a0801c1300c5888036050e8c0062a1add8003a93d1ac001815fbdc008408e1661000024805602936000400800cbb1172a0800e08076690007ac80de0800aab006fb8803004916800100804bb500376880140800b1588a260816cb4eb3804f2082ab030001ec80186014dc00020800e2716c1508012031dfc0096,
  0x8e4275000034800a08005a70168d880440e8fc0001c08000b3055938804402fd80007c3a6c9800960800cc704962c82c416e144002608005cf0428a8849e07d30c000a081250500016880800512380018080017f0bff08800c08008f9017870809a14315400f0b3250c000e08023950028408070080244300a560800e080017b1b1a6c80460970f8002a080072706f0cc801210e240006808016af0cbbf080300800c5b06865080180800347097f60801208005ab00496c8010083e6a50000e4800e1fc300007607031400120803c43062af0800e080012505c27c804c08004e153e89c805a08096e5001cf8805437eea0021c4c9c3803aa11ea540012279e50004204ccc400123e3a88022208011f5003904806a1929f000320800a7518d5d4807c0401c4000607beb8001803e74800360802f4b00060c800885dbe400c60835d00070,
  0x802bf90512fc84bc0802ba90b76a482503e88cc0006080119b00c46880080800ae5014b58808489cec0006473d59800020805c390028cc800c47e88c0010080019907ea2c806208002f5004e8880047736d0007e0802cef0295bc80180800a93054ec4805608001bb572e28800ac80e5c016e08024c50c89b880ae09f7ec001404406c003c01c574010008001bb08001cf00e25d0006c323a0001e08002ef00f474801e050e380002090aabb00004c8084173f14006c2890dc00580efed404a60802d71000b1881a408002c5017c008016081517f00054c80421002f000360eab1c00026a4660005a21298400880815bd1000ce480540805c2f01a9c480380817afd0001cc81c019fb9c00b6026c780052080e9e70002f4801a56b0c0002e186e04004a08005d1033bb08022080112700455480301401cc003e01f5100010080214f0bf7f0801a,
  0x80028700b7d4819808125d70012048268d3ba8c002c080b2fd002b6c802208880fd000060803c0800b57001bd88020082eb6d000818806c01fbb00136080065309381c803017bac40062040580000c06d3a8001e0cf45400160800641139800802a0ad6ac001e080058102b650806c0800bb706e8688048093b7f900001882e80800989005c88802050a84800a20cc494003a080017508003470189c1002006b200007008007c303dce0801a080024b12320c8046028aa001ce82e56402e218c900005402b608000e0828a5700005c801e080285d009a00803c08001a308002f901fda90022081485b0023f480301ada74005043060c00a20819c93001700801209e9823000014800408161d70004448036080b23f001b18802a08009eb035bec800201d110005acdd6a40030b8bdac00d60817ab90005d081ac080b629000388810217e3dc000c15215c001c08002f96d7e148014,
  0x3c1b403541c9a4401c2080044f3b1a78803a080188f00207c801408003e50851e480162b52a0000c280000368ea888066080110b2bf20c807e080ae71001e00800c080007f080060d052e490038080011904b5f8805a022e1401fe1356b8021608d091b00001c8046080012508002e304fd11000c5727480012080016702dbac80120800655002490801208001d3080038b02886d003808058d5019f9c8024037fdc001c1541ac00aa080509f03756881da3f45a402e00565d400481841c4000e0805125006b68804c08529a50000f0802a29e1c40014080026501321c80104c4f94002a0a9ce0005a08013910057e4800c0978bc700000c80140802f75007ffc80d23ff038010c0db5100008088ee0000a020b74001a080006507eb98800a784f5c001208209290002a0809c100001d8125c880fc080070901bf30802008000710d673080300efa1000363ec014000408033ad02861482f0,
  0x4a21400b016ab3c00760802c2300051080aa08098290007648196089921100009080f20814cff00080c80ae0ea430000a820efc0006080040f28cad0802c08496af0000b883241716b001380bebe0000a081f4930000b480840826db50001ec80ec080096b01195c80de08008ad03c0508012078d0400461236c0000c1e66a8006e0802e93012034804608000530434408030080251906e9a08078033990007a08001190207ec82be080008b0800581026f81009c0800b3f0062a88004062f40000c0800577014688801e03077400549cd1940038080548f000aac80102257a40030055e54009c080048104074c8050089bd3d00003481b66bb2d002140801079002d4880301ee7a80006b4ba0c004a046678001c406d7000960ae54c008a31b27000900b7810006c8664d8000801cd98011438f6c0000608002dd01b1fc8030,
  0x80aea7004d94807a1b5c180010082d7930001f880020ea31c006429c37c00da080033b0c28e88010100002512a0f88030080bb9d0050e8805a080501b03b07c80800800ec303f9bc805e087279900010881aa01d31c00781011fc01040805ac01de08006f700a4d081a0108770002e08006650db2f48068080517100ca84804001f9d4015806ddfc0046080eccf0001f8805a043824006e081b9a700051880420805975019ff4802a20ba20001c01c57800aa0804e3700310480660824ba70011f8803401b420000c042e58004a4e0a040016083401f00007880da18361c005a2347a000a0080efe10004208014216c88009a0801433001044824608053b9008268822e07f82400320800e3b012f88801012be38005a08001f30ea48c806e0a0538000c0802c7701045080180819b9100098080040800557004788806801d288001c08000652bef30808a,
  0x83276b0001688002ca67e4002a0800047186680804c08041bd0035e8801e080a9870003fc80300800d8700717c802452b7bc003c09632a700000c80e00927bc004c08003d114685c801208006bb08008150027f100088edf00002a1358d4001c05e3bc000e080139302667880d20805197000de4843808015c1001c3c80ea58be50000c080014b074518803a8f790c001e080029508006550069a9000601a46c0030ba5ba40012030228009e0800f5301c97c802a0dd2e800044dc280003c080102b0178088054028860007a080387d020c9c804602472000080461f00070080033701491080140e1c5800341b7f2000920426c400f41d5c14007e0d8eb800e002cde800d20bcd93900000480fc08129af0002a480d0081873700009c81d6080061f002b90802e080166f095afc8014620f4400060800e1700392080f40800dc70b33e8800206520c00dc,
  0x12e678000a04dacc005a080037316ae50801a04e49c0010080191b06fe34801a08006bb47fe78803408051a30136808020777340004627dadc0024193f5c001228d568001e0637d400020800cb30b19b8804e02798c00a6ba08a000c6080a56d0038ac81281b895400dc092db7700000c81d608a45b100002080186a2050005208256c10006b480cc0801ecb07c20c806808003a9854d448010088bf910000548014dbefec00600de9c402d012f8b40082020c5801d017f2d800480801147005e88801e08095e3001c0c803404a874003c08990ad0000248026125b60005e236754001e0800d7900607880fe634784023a080283f000e988052080006727fdbc812e0cb2e8004c3e81a0004208114b9000e34801803ef34003608006a100a2c080020800b3f014134800a107d4800d8084092700043882ba17a49c0016,
  0x49c8a8006007a1a8014c80c3c0003c020558001c080006704f7d0811a08000a304b384801e0349e000264c087c009c02a85c003a0801609005568805603f10c000414affc008c837f9400343da3f4001a0448400034080762d010488809e0801085019384806c080f6370001dc800608002dd12330881720800923207f84806808161230008e4801008011470098f4807e08004bd78f07884a6080217d0682f4804608006b90492f08026080109100bec48064b0d8c400560800f254a41f08006080f20900116c81540800295186b048086076330004c01cbd80062080187f000c04801e04d3380028080560b00871880c2080025700f6dc803a080002b06c570800c0800029747ca8804208258f1000084805c49703c032e6e1c0002581a7a5001980576600098080010d4c583080060801051003fd480120556c0007222a3b400162eb6f000bc,
  0x800b6f018c90801e08497ad00003c80141d3b84002a08054df008c68802e080041900525c81560801763019b90806806f1000012db93ac006668945002020801727000b9482122942c8004808005ab002fa88288cd98e8002e0803a5101a04c801437e8840012080ca070007a08028080146b001cb080e6ca8b7400940801ddb01863c8014095155f000014805a080014b079b808052080004908000670334a5006008019330011048056080510d002450804c01f3380050080010f0e1b1880040803b45027cf08012080269b0d9c148008063fec004eb04560013c08004c1014dd881da0800cfb006f0c819e0825180006080738100ff6c800622dca000322842dc005405242400280844da300048c802438397c002c08085b70009ac80060800d3f001b2880be08248630001d4801a0683a80030080025f00a4a881ce080316103dd2483ac080c767000654800208016a92ee8b0804203a924009a,
  0x17ebb4001401ab2400040f97d4007e080002f06e1a8807814a4c8004a9e9aec008e087a395000198801805b548011c08002810099d0802e080035b28713c809603c9a8009008005d100cb888288080047f005f28849a080ca9d0002fc8036022b6800ee0484a400a40801b9d0769dc809cdb4ffc001608005f3006390803e08008c309041c80040802e03020a8480020800bc3019f7880180589b80130650a480014767ad00004489d08000c08002cf00603080320801b4100284c801e08000bf08000fb01b0b1000a08007270046bc804e1dcac0009280800c02e608002ab4a4ed081f80481e0005008009f500cac0812a0800e6b0104f4826c081500b0009bc8058080021d13635c804464cbf4008208006a10116b88006082bfc10000e480440408ac00060af9a8000c08006df11f620803a8a19a4005c02addc0084022a5400a608026830007e08048,
  0x80071f00562080b408c8dfd00005880420805dc700d28c800a08005770f50a0809e082f21b00040c815a114c9000260c9303f00000480820800ed53958e080f202a08c026808000a368435480f8080ff070006ec80460804609000450801e19dd84000e0362a8004e08028d5002d8c80fa0821c2b00007880a808003f1005598804217d774000e0804fd9001df8800a03207c001408014cb0038e4801e1f6fa0009a08003591ce66c800c08019991bf1a4804408055d9005f0c8006080018523c200802a080103f01d1dc80900808aa300191c85f808746db00002481c4019d240040081f6eb0000cc807a082a5a10000a0800a0802ae303c5648002028948005a02a55400120800049031e70800a02439c0012085cc5f0000a8805408774f100015080b40ebae80008080187d094e08803c080040f09db2080162698ec0008036ac4001295ed80000a08000e9080010164e41500060801733001aa0805610e7940058,
  0x805c09003b54821608057c500053884f60877cc900009c80500803b21003b0c810c06497400aa5e2a90000a080017b08004810201fd004a080063d0b7f6880040215a0003e1d62e400040f4224002408031f70026ac8054097ab8900000c8032084d87500023880f0080b8f7007958800408008050058e0805a063fe4001a03abf801305f6058001e0801357177a748038080b381002714801c4a6f7c001e08000add33a58800602c634000608005cf01b5a0800e0801edd04276480101a31e401dc1126dc01cc0a27ec000e08008ef008d98805a087b1f300002c805428ff540046080010700f150802486e308007208000c5047d6c81e60800d5506f5e88008080089f0023f8803a17ac3c006c080120d01a8d482d202019800162462f400261a2a20002a08000fb4b5864804c0801e6d001974800c0800101017a848002080c937000128800c083d71d000080803608008cb3df4bc80ba,
  0x800185558db0811a08012733b02a482d89466c4001e08082b500afd0801008c61000420802c5901b3b480180803f8b007b54800e0daa8000de0800c3106af54801808089ff001ea4801802a9d400340800095027eac800c4441740014081afbf000304804208002a1138818802408446270000d08036080045d00b5dc8018d85774003095ab140028112bb4004842242400980802f570019cc808a080f67f0010708174080010108001150f5c69014a080397d00154480780803a2b0196ac85b02c14740062080016100a6c08004080079d0a85b8800803419800045918a00056809f6c0028080069d003cb4809604ae98006c080244105d36080600800407033d2080260480ec0006a845b80040080404505b6c8803c056670001a60f66400b808058ab01a7b48014080194901f294806a08001b764a4308042295d94000608086630010e0800c588af800e6080287500538c8024,
  0x8013d5000eac82406a542c00c6080399b001968801a0802da10059448042080491f044080800408afeeb000018806008000719cf28880120f6f6c0020032c3c001807056400180800a7500c2b4803c0835fc002402b32400ae082877500056881a255e81c025a08e5f57000020814208ec68d000024801808001bb151be480540865eb10000fc807a081624f001c90807e082ab3b0000648004080582b0010bc800e09d87000181b17c0002e8e073400140bd23c004008005e7276984801e080004f0a200080260890e4001208005cf07fdb081a802a840013808002692b77f08026081e6a1000464801208005574e4ee08004080154908080880140822c370001d080b49ffc9800363c75d4002a0801a8900f488802a0800529004a8c800c0e564c003a084a78900004880480800293005ad882ee0819fc90005f4801a8ac0c8004025d14800306e61480024080263b03ca208168,
  0x8001f38ca98880b2080fe0900252c8002080024b93adf080640fdae8013a08001e765cb8480240800ad90082b4801808047cb002e4c805808001c1119b74868c3b50b40018081e8ff0015d4803007f01c001608001990301f8800c0829f5700048080060821229000294801e08058d3003f48802c08024bb0010a080a80edeb00028080025f0498c0c03008001cf4a86208030781f8000ae0807b5f00587480320800d3f52d44080840b0908018c080246b003520800c02d2c8002a068a5c00540803121005e6c800a350148006e0406f40004356afc001208010870c4d10803c080468d0136c880d20f3174004e080132d0f0d68809c08f580000e01f1a400d6080078b01e5e8801e080da3f0001d48048080009d02eb2484a408016ed0c741c8008080743f00eb64809a0800f7f492120803c0d3878000601cb9c0066271950005c0804801000508804c08007c939a440806e4676fc00d0,
  0x80417b00a3bc8006080001f080035f24f541012201e71c00400f67a4036e0807e0042c0801271388948801269eec400060a4ff8001208755ed0001b4801008054df00165c8056080050300fc388072d2025400460eab880054080044f38a99080241972f8000608e95c00120807d0900163880620d154c0102080d50008e027e34001e080092b0d26188008435d58003c042170006016f69000242369c800f420d180007801d4f00024080bee700241880a801fde8003c0801b25057d80812e0802c5701d86c8046176538045601e384006e81c5900022080253d00d374803004974c001a93b9180072553acc006a080127d01ea8080c0080002f0800067164401007a44a544000602b300000a080834d000444803c08002ab01f2e480140e3ec4009c3c1294007e080122b0304a8806408000c105c490808c,
  0x228e400181b30e4002c08001cf00d0f4803602447000587982400014080bc4100570880a83515f803700804f090274f8803e0803263000d84802a08007e122bc28808e3a896c0092b25368002808000bfa26c78806608010b10040d4802a08002510a73e880600435a8000208010a300192480066077f80022276e7c005a080a11b000c6081340801a2d03c0c8809a080166d1822bc803c08027d1009c84830031f5cc00b604ac60000608001194ae1ec803608976cd0000f880d02a0498016e090dcf50000248020a23c9401060350a000380ea35000780810d270001008066080142103477480821882b0000c53adc8010e08006f7008b8c80080cddd400b8b74674006e081b937001b2080281033b000320819dc9001ba4802e18aa10003e08004190131d48096080eb5b0031288012080262900085c805e080044557f2e880140815b57000160800a,
  0x8a84c00324a59a80004080075131287080300eb9b0036e1b8f440036082b583000158800a083040900005480e408138110010a48294177c6c003c0802c390005dc8302097f09b000028803408003e508006df004021002a3bd024004408024a1002ec48052080378d000f60802c0fe608001ebee87400182f90fc000c08001d3008554804c0801c81001fa4801208366dd000048802c59d970002e08000c70800241012ccd008c0808a5f001bec800403aca40452c68030000c08001c103e878805404bc10002402cf38003a3c3654000e08000f10204e8811e08055a9010aac8360080dabd000174809808001cd8cd59c806403a56c0060080007102538c802c080bc1d00091c806a080448f0018d8800e27baec00463558f000320801a230084c4800608010bb017d40801c26b008000e1141dc005a02687800be08009d90dfd4c81520801a1711ab9882c408011ef005bf08016,
  0x8015bb002f54800608029bf06f950807c038238002c0800b15005d808048080615700325080046b1d9800380801ef70219f8805408243a30000d080600800a9f002210805e080112d103e3c834e08494d7000078861a080385f00de64801c10d754002c080534100541c8082571bf0002ca47e98003c066be0001802c9b0001208001d33563bc800422971c0006080004909efe880a4083154d0000d0800a04317c000e0820400006b9813c0006080006b08001853a7579003408450ad0002408008080001f0800107073cd10028080036d0277e080540842ee30002e880080800fef00144880060830265000374801eda2360004c080095f01db9882a8080f06b0045c881801353b800ca0800425016c7480900800337080045d006895010803e52c001a08067130014808058080093500cbd0800201d1ec00283ce88c000805d9f400240c1fdc000c410adc00120c6578000c0800a810023f0803a,
  0x3ed9c01b20ab308020401a420005e080327b00153c80360800d4f1e562881ac7340600136080138b001a04802a0800b6f027d20803008008e9459c00800808046c70006d0800c0803e7700296880280aeb28002603cafc019c08192bb000474803e0800eef003338811a037f94007808214910000d48094080032904aab4801221df68000c0807be9000900804408039a10005788064080031d1729b080c2332ecc016e0d7410022e080329f01ed9c80220818f61000c9080121a75ac005408002513acca480500391e4004c08000a7080078d025ced000c0803bad000714807a04c160001c080c3cb00310880120816ab9001824801201d5e0003e08000a308001a311cccd00d01758e402e80800101080010d22268501b814c3d4000c0800ed50010248006080007108000a733c021001cd60ba800200296a800820801b8305b194801208000471f8000802a08022a30115448036082eab90000c0801408000df097f88801e,
  0x3ed8f00004080547100c708803c080137b00c8d0801e080016703732c801a080154312fa00802e08050ed00f30c802a08002b3006ed0800c08025190071b88054080232708d870801a080031328fc04813e083269900052080880a5570006e0802fcf001e1c80fa3dce00004a40e3bc00703f3f3c00c801f33c007e080560b00820082100887a0300002080165dcdd4007a08003df08005db00944100a0051a8000b0097147900002080720243a4012408008a50b07e48012228f900012080092300551482f05f719c00280800cf718c7bc801e080010d74dfc0806008000c708006550163810078080042d00e250812e080ebb700178481447f1894014a426b6800040bd3f0000615c6b4000e080ad0500017880d28aa04c004201a9c000100df020005008001a508003e501180100a808011f5004210809aa932cc0012083b7d900007880c011356800020b6a34001c91407c0048,
  0x80004f080011906d4e9001408027b9007d50808a05c09c00641cf59c000c0859e0d000294802c080024b03e45c807c08003d10d66d4801807664400423cf018005a23ba64008650852800300801d710014788052084ab81000054809811e264012c0806f17000484819e022730009008fc7550000108094187068003e2a6c3400f60809a4f00eea081f8082035d0002b0805a042f940174080d40500791c805e1ae038000606315c001208025e100c6a8806672eae4003608078590007508084193bd8002a024c24000608040bd001bd8809602481c006629a630001e081cdf3000564802c08079ab00c214800a0800241077ec88036686184000608000a701c3b080c8080138b0036e081b40800b8d00f52880bc06560000780819259001870804802648000dc084464100007882780cc9f8010c642e400044080cabb0019b8800c4e61a00018,
  0x6c5b800e62d543400580807e71004884819a0ece1800c40806ef90077d081760229c4004c089e1d9000024805c08004cf2c4c8c800401c8b400082ffb040012935dc8004608022671238c4800c6c0f3c0062080007f06a810804605fdfc0014044a3400580815f6b000bc4802c082b27100005c80600bcfbc002e16009801aa1eb25c00e622ddc8023208029750017f480c608018eb0026e882e40802a970d3ea080640205f8009e0912dc003c081b5ef0008ec804208001af13cee0803008005fb0070c080760806b05010554800214a2f00028080be5d000180807e11f5d4009214d460000a06df8c001207c0080014216d00004608030d702958c80960a6938012c08002a1016ef08032080233300416c80520801d63000df880c6080ea430007a48014081293100159480ee08017f30722b8843807a9b800120800e090a05fc8066,
  0x801c09000a8080f00800239057360839c080562301147880320803023014edc80a208004c700bfc0804c029ec8000e43b3ec00183bc5b40016080023311d0f08036096884500000c80bad2a23000d40269480016188e7402840a2c0401420bbad0003e080e61b000374800a082a0b50002a0802608011c300c92c801e422ea8001e08001cf008c8c80040531540014036904006c0307f400a60801edd000858802408000e9014b80801418a9d800280801d9f00b268809608003770800971004675006e0800493069b0083c0100004f048980814a08089cf01284480300801bd1018b0c801c08002cf004f74801e08000df010608800c080048100f6008006080385706a6ec80480801997075b3480120800a8b0117c0805c525f08002208047fb00413480780802e1f0b625c805408044450009b4802020fb3400122412e8005e49ded40092080033d60404881ce28a6a4012a08e75801c8,
  0x3cd544007e080146f2a6dc0849c02f748003c0800d0100e4f08062080380b00cdfc801c080305b0011948014ac6624004604fce0002a041b1400140807d4d0004ac801208013371014408004049398001e08003d70740c4804a01a4f8003408045bb00078080de080611b00603c8008052094004608015250fa938804e05ecd4003241b318004201b7e4004e08082310002988058080016f0358688062082a28f00016c80ac11db04044401ba140062067cf00016034434009e0ba51800dc01e2d001ee08493d90002fc800a039660004441b9d8008403cdd000180802dc50024a0801008027550db3008006080003b06c53480200818875000124806c08000d304d60c80be0802fab000d20801808000f105eb90804a0800c0b0015c4801e7a2ca000b40a620800e20a61f4007439dbf4000401d0dc00b0086267100024480b2,
  0x2efc68002c12b8c000cc0b5ec4b0000088058081ad23000348804408020e70f4730804608017770028ec802097cbec0054087b42700009480940800907001d7c83260800d130203a8804215c95c000402ef44000e0814b850006a0804c0805bf1001cc88018777318003e080a8290012bc802e08000970201c080c00800b7b0132c085fa0800167028464804408534d300008c800c01b77c006a080205f00103880320800c5b43c874805208051f5000870804a0800277012ba480040d218c008c0824db100007c80340806227000a8c8090020d840006080123705aac880320556cc0012080018d00cb80803c08045ad014d2880060800e21014be480122c3068001e93e9a4001605b5300024080017508002f900e8f9006220613400dc500f7c000208008bf46b06880780809043005d98807c0800ed100a4408006148d04003c3e97fc00260944c01000010800a8fbf44004208001a33ab5b883ce,
  0x3f9a000041525f8006010f6c8000e0b03bc001c82e54c008a08000ad023310808408000430800119088f6900303b8668010a034b0401360997080294a46a60003808001e720783080120804c0700070480240804bdd0118c480420800c112fad00801c97a02800f6148a94005a26d9a8013e0858f310000cc816ad3cdf800300a7d080078080044504bf68801c380c700152b090240016080038b651a80806e061f1c001c082bcfd00006c8020114ff400660d23e0000c080169f000aa8816608003a971a1d483fe3b4380004008022bd107100801a080a649002924803008070c70002ec80100801fe10007a4802a04ec78000208073810005248010080384b0018fc801a080016f3baca0805e080011901adcc80cc09a228300000c80fc0840e1d00017480860b5adcd00000880240802a550010008058080440b014010819a08001194ee7448034031e3c010e,
  0x8023f300d89c802408006fd0614f4802c0829b810007cc806a080078d687c48809008027b900217880440802b69025eb085b0080020b034770810ebacb04000c17d57c00a8080aaab00212480064805a0003c36a788007e0800eef3f44f4802c9cd8ac007217b2d000180805261000d40803a0801b5502ec5c80300fbb2c000e080385700bbf08048c608c000220801b650019bc805a086c9dd000048800c081de150000f080360807ba100063c80180800449cb663480684da9ec001208005e7011260800c03fd48003a08036d100201c804e08001bb080029300cac9001a080044500658c803c08cddab00004c80960800755007ba080100800a130b1300819a080037301bf44819008025b10905c485a80cdb4c009c080135d000d54803c082f93500092c8004080002b3c5b14808c02347c005e7b20700020d19f500036ae904c000c0365ec00ae08001f70088708082080096b005f34807e0802bfd02de108008,
  0x8f724000626d408002c08334d30001f0804602552400060806b5f003e28801a053b34001008015411c90bc800c188e14003c0aa700900000c800c0893aa500006c8030080ca3900032480240801e0b0a980c80180df2540092080038b0cd5e0803419d868017c4742800378d01030002208019cf15f2c4802402700c00a20800e3b4e2640809808001377d5f10801008009ad006f30800c2ee07800a8264ac800660805c33001644827e080161b07444081bc2a4918000a40eaec001408030df081064802e080164f003e108042080895701227c800e080cb9f0008b08010080574d02a150800e0795bc0060073c84008208005c9ab7710803605d5f4002a082f4dd000690801e12a8cc00020806ebd014c50804c08000df015048803e0800a61141b6c8046080006d0eb5f0801e0931d40044081737d0001248070d779cc00360b8e60004a8bb5a40010,
  0x10359c01b808009e3055e7484b408075f50079d4803c080001d4343ac8068083c9f500031c80166c0318000c08005db22edb0800208018f507652c80220804a1d00d6c88036ca0c2c0104080d03d0001248228083cfe90000ec80ea08007cd0887908036080118d0028fc802a3f8870003a0801e2500e4b480140cbe6f9000004804c0800097035f7c80b0034474000a05f928004a856ce400160c8c5800140800097039800800a5cdec400181e0a74004e080007f08001fd10b5a1014c0646e80058b442a8003e3db2a400048a8d3c007e0804291026bf8806008006c53c8fe8808a0800683030834803c08074b7003c9c802a08001f7140988804888ab98004208010210a99ec800629635801586f720806c40801a350014a0803c170868000e0804c73000364803c081dc410001fc8072082fc930003d0800a0802b3f028b84811c8bffb400120801343044200801208001b70120a48004,
  0x810d9b0001ac8034080042d120bf48092181fa0001e177c9403340c9b1c00fe08012d1016000825c080018500fcd880540dcce0000c021648001a080480b02cbdc8076082fb970002288086028dbc010e0803b9f0034c080700823f0b00012080420f14640044081213f0018dc800c092ca6d000014803a081123f0001c8803208024430006bc809a074df00074085d98002e10221c006202c728003a080098942398480080801e89120cd4805e71c298006c08088d30002d080f801f2e001daaea8ac033c0800e9b00aa3c801e080601100fed880642ad7d0002a08004c700392480480b7a74012608009710153c080020800133011684804e01f3a0032e0807c37000204800c0a41fc001435babc001208013070417e0801603240c0018080050bcb87f480540802c2f001d3480141b2f0c001608002dd0248b8801899343800560800ffd00367c804c,
  0xa7f4400de080050301e22082dc0800599012bc8805e080079d002d9c818805440c00ca0fcbb80038081262b0013b8802a08407c500051480460800251053fe880780800ed50316c8805a080321d0006cc800e08007c334be68803c15170000cc08024bb037a3880461260cc000e0800443014d40803408008bd0055f88006080025f02bdf4805a427cc800120f9b7c000208e2f0d00005080a00a6950001404e1d8003408b90b700006080a2d1b0bc003038547c009e044fc000048f3118002409de9001c208000a78fce7485fa0804e0b000528800e0e213c005408008a500307c80060817585000148801c095250001415992800160801a17012b64802c0803161001d6c80220801da7042300831e095934004408674b900007c800a080175d045468800e180001d0cc58c800cce422c00369ef968001808032b7016528802e180624001e08653bd000240804a,
  0x5b680c00540805c050022a48012021fc00012a85e5c008c0da1ac0018084420700011c80829e0eb000120871aad00003c8026040ca000220614c4012899661c005a0c9778000c080100f011f808040080006110ec0080da03e09c0034036aa400240801115258a14817c0801357061bac816006240c017c9ca91c00d2081910b0024e8832a082af2f00013480289f9b0400120803b5900168080441841a800040883c95000090801e75b79c001a080017b08001a500ba81000ad803e400180802b33093d2c80808341f4003a080120d09b5388084082b9ab0003c080622ada5c00d825346c00460800a6f04a1c0804ab60d7c032208004fd013308800c0800a9f0e85f0806c08007c915ee3880180e1d0800aa153d9c002808025f700b9f48012080187f12600080662decac001e08007d3003df880080ef458009c88c810002a,
  0x80274d04c7508006268fcc000a0801a89002490801e080094d0025bc80120808b5d000210802401b348001e3bd2940012031a580014080082309a34080100800959010b60805c08069c100e998820a0cfa640136085fc800740808447002900800c08038650014c880343061800020035b4000a016fb00046a040dcc0072031c88001e04161400520841ecd00052880142a6d40001216cc24000a0800397004278800e0807ded00c4948190056c940048048a1400360802c69002070801e08008e10018e4800c08039bb00182480260e7d900070d39050002c176648006c0396a0002ebe19ac001e080033d0a4f58818208007e100b5b481d405589400460800de505ee30800c09f697b00001880c6080785300027c80060800595102f608090080018d035280802008019b51ffdc080d20800295012d6c834e0800095c1ac00800a18360c0030,
  0x2d761400420823a470012488032080082102fbfc8018079bec0024080138b00a9c480720a4daa7000008806a080002b20862c80ae080148d01f188810a9bc7ec014e07ebb803120800b8d0061bc8110080357b004f9480484e5f6c00460800727006468801a108484001e08015f7015ce8803c08006c50037a082580ee430009643dce4003608002dd0b6d68800402ead0000e0808d23003004800648fb18000a0808225000f5480248262e40042080147101d088805c0804b65013390800a080016f2a9fb4803c080153d00d254806008daf99000024804805a21c00129358b0005c0800859829a3884aa35395401de080963b0029e88014195520006a2e284c0036149b20000caa48b8000e077d7400420eddb80012080035b0800463004dfd0010a327740086080637100470880e48ea3f00076080642b004d04825e0800371010fc880380800a6f203d988054,
  0xb659b400960800313080041b013b71004802588000d6631f44003c08020ef08a66c800e0935f2b000040803a12960c001408f07b500001480f003b20400760807e010008b8822a0800f0b04087c849208003a1007d2080100845d2d0000c0806e0c29cc004c08000c10800251023d5500180801d3f058e548020738d540046025170002a0803cdf000c0c8096080c0b3001fb0801a082f68300016c80700866bc30001a4800c2912f4001208000052f760080860808fe10011fc8010080028701449c80140804ec100913c8034023754014c0802ce30006c480760d01400044080004f08002cf07e659003c3082c000f40801499039408804ebbb84c02b808010690012b481140800a570c0d4480bc0601c4002471515400480d819400400494c400cc08031f700c09c802a0803a3106583880a808003290222a881104a12f800363a6aa400366e3fe000106514800030028920002a,
  0xdb101400140826a55000a3c801808000e50d469c8042083213700048880f0578bb8005896a278005008042b5004b588024080e6e300272080400800283809d60814607f4b4001010fb6c014009896430000148022374af000507e2f3000061fadc400120803067001ca0800408006470260b8801418cd90001208006f107de9c8012080047f06d5b8808208010c9017a6c8014a0f61c002809cbdc004208002f9008aa88068080aa8d0021c880160823c83000d5c86f608002f531b60081ce0809bb70004448030118044001a08012af014db08040185f700030021ed0002c081c1ef0008088018081c30f00023880360802a5501d08480060eea50005208001df080035501a005000c081740100108c8002726970001e4db7ec00244af0ec001e08004fd2cc09080120802c570012f4805a080a22f002248804008072cd007f38801aaf122400060c8968002203cfcc002c,
  0x8061f10014e880e631d27c02680801567009a7480f846f6c4002e0c95700114080004f3d5c48800c0c3c90001eb5f6a4002408001c1034a4c80384cf484005a75ab38007e080017f080067f015555003c02f4a4001e0ec7e80066081dcab00020c8100080039700fb1c825a019988007609d9bc002008002d7349c0c8028093c24000e0838ba50000e0803cca6378000a128e4400c609a226b000018802402844005180951e6b00001080de08342c001e08645dd000098801208029e303d3dc802a087cfbd000020800a082450b0001748032a03dc8000408001370172e0804808107b7003cf0801401b2d8002808001e70188588066035d84001a0a3aeed000008823e0220a400140cae7a1000004806408001072c996480147578ec000608001c100c928804c61596000cc080817f0009a880a25b2e9400840803bff004af485d008098c9002f9480b4,
  0x80085f0763c8803e0804a03001a2c8040c552cc000608008f9045ab0802c1f2e680030729418001601a844001a0833b450002a88004702db0003808010b100b2c0801e01d6b4011a08003df01f210806a31f40400a4b64d3c002a080af09003c208010080001f08a0c08084080f2bf0003788044089c6dd0000508036d67714017204ef6000b0059b00029ed56f2400909e3ed4006c026c040020074d2c003608186d9001420808808006a300e9d0804a021a0400043e991c02f017b634008a0829503000b80801008001390485a0802ca42aa80082080337900066c801442a3cc0094284a240044080078d6ce30c8016878700001e0800239021534805026c8ac0004081d71f00039c802c0801ad71be7a4809c084339d00031c801c080427d006f8480260800419007dc8803a84b00400020800be900ac3080fa14dcb40072,
  0x853d4d000070854c06cc58002e0804e1d01ad3c800e080004908000c56b2a01002e454c740006330978000c0e4780005c2b1d88024a0ce1e4007a35fec0002e080009d080028d02eb5500020804291001720803606242c009c08003b904a63c801607425000c608008c307af1c80020802231000980800c08000a308000e3521b7900a60dc3d401f20a402801a008051470277a880be081268900126c8056080058119069080ca4000003655ecc807804f14c0150080101f00a67480d408188c5001cfc80e406cecc0006080029308004eb0099114046748fa400260eff980024080276d003e90810e0819f25000ecc814e08086c500832880620ec11c000a080004908000652b368100022c9aa4003408031990146dc80e008013ff03458c803c60ffbc00341f9a64002a0803ee106132080126b5044069008003593aa8a4803023790c000c058c140044080035b0289dc806a0198180018,
  0x800851008cb880307bc4f800120830b6300012c802006a22c008e0800b5d0064f8808aaeaecc003801a26c016005c7240012084e9c700027080240812e690001988006c235bc0012774648001a1fd2dc001810d26c002a0d0a20006c0a293800a209d182d00001481da08234b90000b0818a086b89700002481be0800eef22d8c0806408001a301c6f8804402d470002808335e30002a0800c0802239007398800e08030a9001a6c80b4087abc900002c808e0bc1d800c21b9c4400c478acbc0080087394300002c802e0800b230786008018241f5000360803d73020a9c80d408054f700100c80b8026694001e080026929fbb08258081b0310002a080920800a8108b26480122edfc800160a5953500000c80cc08001a300caa48024080d2b30018e480260800a1300aac08012222004000a0820f69000078806e08192e5001324807c6e1ad4001408069df0003dc813e,
  0x80332508479880080249280012080722f00183480600800b93052eec8024080013708004fd02c1dd001c08009a9003f2480020ea880002808001b10195f080201dc3f0000c034a380024a1fb30000c080a81d0006088034085866d000150802608050ef0069f4802a08080a5001a30805e080bd4f00339c803808001f301217c80060800139080014b01a9c9004e1ceba4018005b84403b80ba00c00440800fb3000fd48058080003b0ded1480e40a6eeeb00000c821e258550001208001a3074efc80340e69c400260800371020ca88066082eefb0002bc809001e004000a2fd108001e080084103ed84806208097490107388010080023337a8388032080826f01297c800608031b100276880727ef44c002a080018d162b50801808001b100862080420801163027b8c803a08021c7002028801808064db000a68809c4023c0002a081456300065480c8080035505dbec806c08157b700048484140582ac017aa4382801a8,
  0x80329f0051048016080050b0083d0802401d89800c008001eb0d76b8803c081f7d70000f08020080008916c2708016277d7c001e08026810d44a8808a6cdb24000801c00c004e080832d004028813071aa3800260e4cdc002808111a3003da4804a080a5fb001ca880120241cc006a594180005a08005cf0083dc856a1754b8006c08012d1246960802a2139fc01620801ecb138b58821e0800b8905de44800a50c7d80014081fe3d0016308018735b2000400800a57002fa0811c1ffca800060801a2f0c06f4801608030710037508008127520000c08008e1ac4d88802a03ff1400100802b7b00b6f480240aa6dc0032b9b5880018088979b0000b880484d88e800341b51000014057e480190080052f018a68826a080285d04bd5c81ec098b3cb00002480440803469002a44806c0811f0500029c802415c91400960d64f801360803347004224826a,
  0x80912700203c810c0594b406b6080305b05d2f080640800f6b3da83880b42fee000008b8ef50001004e21000440a9994d000008803040a5d8001e0a14183000014801c081adeb00216c80320272b000f4285c18008a0800b5db4ae9c8036c9f408001e03fbf40012c30a98002608022e1012c8c804e11a020003c4329f8003c1a0750007e080035b01f894803a3dbf00003e49f25c00120800eb100472080160806e2900906c80081648b400520800c95004c80801e080232900d614800e5e2fc8000608005f3015fd4803002095c05ac081794b000194833c17afa4000a08002f500889880080f7be8005a08017e9009574800a0804205003c00803c08002a108002d7018df9001e088edcb00003c80b422068c0030080235300095480020818377000c80801e3d6684000c059d2c000a08258070000a8808a03bb8c001208774190001208002,
  0x80009d2609fc80346396240494262c4c00460aa520003022e0c0006e088eb1900006480760f59e80036046134003e080030501e350804c08054350073c88036036f3c00800801d3f00829c80700cd32c0036080072701bb40809c0801741001f08802408005090407408086068564003a0859e690000c081f408060370002c88012047c5c00900800fef00837480280800a6f001e9c803808005a70215fc8052a3677000c604007401e2da92a003946e35c800cc45aaa0002408109db0000d8801446ac5000180804bd9013c00803c42932800420802ba3011c84803c6153ac0064081516300171c800e1dea68002eb7cb340002c73828002808000832e399880200a3d780042080529d0006c48034207114001208a26df0000188086b064c4003008011a100b66c8052c277c800800800a572df398802803e8c8004a,
  0x80489700205c802408078fb01467480ba0804307000af080ae8bee0c020408026810b944c80b8080fbc30003cc8360080626502132481380802629002b5c80c806bb0c00ac080050301d7848098044e84009c085f34000a02abe8008455c5c00020292b80003c0812b6b000518807e131b540004080246b0f5f3480180802f09000504800e08006a3156ce8803c0800fa11ba340802a080026b2915d480580800577100f7480a80803edb000a1481340a99dc0064080017508002830333b5004a08021850498e882d008071c9014fd880108510b80018326a780030080100f1c94b8803008095e9005ce882a204b84401aa09abe00004d3e6a800020806d2b00050c80ae0803059006418801049cdb80024080051b00be50806c15db1800920837a4000a0805dd700060080a8080268300b0d0800c0533e8002676ccfc005208185b10008b88080081b13d0000888094072d800062,
  0x1f29000600800577002f1080180800167016b608008044390009a080044f01559480960863433000030800635064c001808394330002ac80ae081a80d0006d8801a7b32cc004e08058ab000998805808007d30e0f88801e08006b937260c8032080241900101880160800f9507a82c802a06f0d8007208063f5000954804201e5d0001208011f5003a4480621a12380028a645c800a808437350002e8802a0801223016c748018081f4630000fc805613b6b8000a084ca8700003c818e086090d0001588136cea96c0066081e6910000f0853a093631300000c80780801c3d106764802005e984001208078dd001e08805a1268d400a208001d3079e50800c972938006a08005d53907a480360582a8003e101d74000a0801fe711e728802c0801fa500aa3080181919c000120805c1d00a384803c1ad0c400640801bef0172148008080035907b0dc801008023d5039e1c801e0802e3f03a47080c2,
  0x2f6838001208029210021e480420802b6f0009f0800201ce1c005a192878002a08002a100574c802e10e0a80020080006d12cb6880ee0800ce3180bf4806808514f900004483160957f003682ed720001008bb00004e15d764005408233fb00009c801e08001a300b280810a0800e3b048c14804608001c9098160800609993eb00000c803c080013308002a10103d50056080061700a190803c0801597016c88800a0db45c00307f95fc0006080081502deb8803c07bb4000620800377d5d68481380805c0500e4c4800604510000047435c8001a0800269090b8c8046080667d00115880302cd2b800020800de503b86c8028083575b0005dc801408017d5000ba4801e16ca6000a808003cb0f0fd0836c08081c7004438846e08f5a610000348016080035b00a4108014080015b08001cf014f7900220801feb0044f4803008000b301c4ac8030080283f000ce480680801bd900671c806008001e78dd5c4803408012b302eee4801e,
  0x80155f001460825e4e59fc000a8230b0004a0bcbc8d00000481d80804e9b0388748002068468003a0801e07004ac4802a0705c00026080015d7e863c801e50b1a8001e080017b33296c80960800f291204d0802208001b70d430483606b1c6c010e28bcf0000c08023350156a8801808023e301cba880740801c3d009b008040080031308448081040800ddb00108880065c371c002a081c06f0000f88066da333c00040809c2f0011ac800608044db014c2880140c09d00108058d00007008001cf17886080c0046c20006c08080db000618807a8c03440042a27270006463f2880020027d58009a0993717000024802608011a10c8fd88264080008b080013905ed010306021ae400609741ac009a080158300990080600801ab900cb40808c080077313b9c8801c08005e7003150806658e7140012083bca100060080429c3e1c003e0806dcd000500809002e2a00064,
  0x81f1410014c48054249c8400080800565d934ec80520802e010024d8801e0a142400bc0800bb9029324806605a2480096b6522c01020accd800ca080320900048c802603761802560801537002b2c830c4738d401320675000024082b7e70006188036082fd830000cc8032060ea8001e2efe5c00540c581c0036080022d0427a8801e0800529002e3c801c07ae2c000803f76c003608094970002c88046080109306527480080800851008e6c808a34403801a8143298002a0803e4100323480aa080110b001100806a413124001e080002922ecf0812e84f884008a0800025287f8080a0199740004a0802b7b001b0480b2c0ff48041621e62c00ac1b04a4000808000df01a5e48022080576101f11080120b69f4000c508194003e582298001c03018000064253f40042080359b002c70802603b7c40042,
  0x80041b07fe18802a59bdf4007e08012af048c48803c08004c12a5970802408006cd0024788092080020b01d98480be034e18004e080110b46c14c80208f726c000401fac4000808cfd9700001c80d2cc3d30002a09cb99700001c8012043498004ea599d40004a04cac00c80338b4002e08a1c0300007880140cd0000052080257301bbf481f40819f210004048024032eac002a04e9080022080ea7d00041484c22d79b00012081c33900120c82d0059cf4002008002c50ddd9480060800977003d00801e0237ec0018063f64002808104e70004148008080078b00ca1c809a080035b054f008074073f7800a2324f3400060801b230704c8801803bc0800580233e8001808317a50001c88024154050006e07d83400480800b230091cc806c22d24c0012084407b000038808e08002932b45448008256684005e33b1600006,
  0x80664700890c80180936edf00003480ee080079f00ccd880020805ebb0028348048082662300016c8018089cb400181e8dec005a07b970007608002590a143c805a46b090001808003b90041408026086ed010001ac8028084cd5300024c8012469b0004e64fcf8c00e40801613001434800854b80c0082080040f275cb880026b4e44007807f84400243afeec005a0800fd10605788084080015101fd60800408000e901eb2880260808843003fdc807015312c00360801cb505f7c0826c5b3508001808006f100551880060ea44c0006335b60006a09098400200832e7500005c803c0802bbd009eec8060080380b0049f4802a028a000070080030108406080e6080107b00194c804c0816ef50001bc80020645280030080033704f0a88096080094f00db14805a15e9f800060c5524004c0643d4005a080069d01e96080181cadf0020c0719780430,
  0x1c3dc00545cd674002208004b14a5cc88066067bcc002c0a615c011208001bb0df53080d8080eb5b001ec0802c16868801060801253000d4482c608001190188b0807808052b1002020811408d2d2100002880961c96ac00c6080002b1339008010082e43500042080120930c8700000c800c085394500006c8050780b6c009a0e0af000c00802333000ff080260801241000d1c8040080009d676f5c800608adb5500001880d20801a3f004fa4809009e9d2d00000c82e208d63000200a24a2900001080060ae194002e4d6ec8009e4aa47c002e024d50001e080460100c354819204119000de051d4400d8080a82900023480360806421000f1880d477fb70003c0780080018066998003601fffc006c0801d7d00337c8138080010d016714803c03cde40094d92e34015e08001a3080026b015159019c0802f290016e080620802b3100292c8022108dc8004a,
  0xa5f428000614556400300806a7b001fc48006080009708001510359c1004001fbc0000e083f7a90000ec80a60800cf76a13e88050080660100d558802e029de4002608011f5005650802a08005cb2fa77c80a80800f1708234c82880800e3500b11c856e3c870000321742ec001808006cd0510748040080cd97000264801808001a5080023b00f1d50066080003d08000493c3e11001a080259f0b476c800a0859093000168804a0800337110ccc80a608001c90800371009a3900140803bd70017208012080138b053a14800417a054001408024d70eabfc803c080bfad00248c801601f78800420800de710ab44801e0802513047658805401aac0007e080030100963c80de688fc80110080011501de7881d20809887000b0480c0064c5c0024080610900acec80a4080052702aa2480480f7c54005a090c10010c07d058001a08007f702b14481080c4b6400160800fbb369498802c08188b90017508064080061100a218803e0800a7f26a19c8054,
  0x800fd902ab708474407838014401b3c0006c08146b7000eb88032280ad40078642c1c0006081aa410004a88022acb18c0006080099b1d545880f60818f0500026480961b6ea000cc0801feb00b1d8803c0802897001a70808c08001eb03f328800c87eba0007c0805e57007d588026020614002a0800cb3003158801258e244006001cdec00601fed6c001208003d1006580804208057a1000824801e2648c0006a080008b020c94803212ddc800060800c77496e34800c2ea4d4003026fd7c00460236b803de080161905427c8354822ad400080800aa900832c804e0a19480004080c665000ae0808059d3a0004e3ed7240046081ac350001c880a26ab2c4000e03317800465bb30c000e0e4670000a1966d400ae080004f0800089b184c1004801bc3000860801a231658848006080061f003388806008025270011088090,
  0x4ae0c401e008015430fbbf4808408011e700823c81fc080605f000e0483d40c5bbf3000004813cd6dc640056080004708001af0af871001808004a30acc0080107b732000540809b6f001638801a05aab4000415b0c4000e0803af300076080160a599c001e08002a100bec8803c1000035277e0080320801931002a1c8072080100f040e888004080748d00b01080540800c5b08b0c8806ea8ba5c042a08866d100004880740800199339fb0803c080018d038498855e02e3dc000408008db099ce48024d1aa5c001eabc8d0005c4988d800586375d800140803853002fe0801608000f1080010710d5ed00024a5ff0001e01fcf4000c0801697092014800acc4c08005603005c000a043a58003c0926d00054080245f04f72880140baa0000220807105002fdc800604c9b0000e08029ed000b5c80340800c610687cc808408014d50af50c807e7dda08002408039cd02ad2080d8,
  0x807ba1000e108018080499702d2a08006c0d1f4000e0ae97fb000008802808001c900e238801a08002dd0159148018084a6ef00007480f03d4b6c00d20801051006ec080820ef81400b001c8f4000a2ac3a800660800e270061ec802a0ef6e80050080181d001208801c299e5000a2080e189000ad4801408003f50800517003915000608061e1000758803a08064a30023c4806608002d7006018823c0811c2300202080480252d000420800eb9058c3c80a808a3f2d00001c804c08125ad002a248018080019100dbfc801a08001cf1704408004080259f0f7758800e080103f01234c824c097c93900001483180de23c011a08070750188e0801e01f124009c080222100e9d4800a3097380018080144d00667880780324780036085e9c00320800e590048e8800408000b3016ce080d4080473902dba8801c0800083080010f3fd8c1001e2a4efc003008028df011cc480ae080d1c30012788012abb37c00300807a1100099c8044,
  0x8034d300291c804e0db420002a05b8540062256a48002a0d638401a20800d3d052170823c0839d0d00062880b208004bd2649548012080c88f000270801813cd40000c1b7f080126080018519f22483740270ac00d002b14c002a1eba000042482cc4001a0e3b58000a090eb83000054801a080003d08000a303a7010030080044f08007e10058a1000a080155f05c4e4801e080017f057c90809808008f50064a080120472f40060080425b002144801e08000c708001b104c60100360cb23fb000004802a08029a10017c081205fe70000880f4d10009e18ef6c003a20e2c001880231100196080009d279a2c800c081790500099c800802b03c00a2080c301000208806408010391fdd3081e2047abc033a0ac7e80060088c3800360806c8300456c800e05c1b0000c0809d2d000188806003e198003008002090bb47880c408002a131ff5080380804ed70134208028,
  0x805d6700320480b013d3fc001e080455503a820806aa593e4007a0b20d8025663c93c004401d4040034080052719088480483db45c02183ee1fc02620803455005328805608016691da98c804608011ab02b080819e15d32c0054080078b641d3c8026080276b0246d08028080000b080002b276001403c332fe8008c0a11d00016081c42d0012e4803213e460002e08000e308008bd01502500200803e11003b9c8012050a200006021d3c00181e3af4003c08070ff016c0480420804a8900fc68820e0800493013ca48030a82bec002009cdbe100001481365b02c003c809a070028e092e84001c08ea940014080281f00df0c801808b5c3f00003480a6080004708000611225c9005c02498000421b99bc000408029870bee548008081edfd0001548016083f03b00055880a20dd8bc0038019ce4001c082a7a900078c806e0302300048080683f0004608052,
  0x8009f508a324807e08007f70e75b8801e0802e5708f55c800296d378000a080285b002a9c803c0803eef00a6d48012485d780030080820700b5f8812e080102b1c0a0c8388055cec02a60380d000140802875014428802e08006c500d68c804a0dcfb800120800125026854803a1d14e00048081258d0000f0802c8d4e680004080042d215a9080b0c86cf000cc8460b800a24511a40070080195b002964802a30eb8000085c01b0001c08000670800101056bf900e4080024b009270809808009a90062c0817419ea58007004dad80218081fc09000e3883f408001331c8d20800264f15c0024246634000a080009709f60080260230a4000a0805eb70028e080360804789000594803e03be78005415a21000160802a2f06f75c800c112a7c006015ff6c00384d8024004c080003d33b01c80621027c0000c033bf8001e080007108002830f530d0058,
  0x6a49b00262080055d81b15480260642e00046c950dc001875978c0074080134300604480182f9d64006a0fefe8001e080004f29de4c803c3975e400180800f0d01155c806006b3c400360800043d28178802408024bb01f920800c1ff8d80002080064d03b194802e08127a9000108800e08030d70041448006041800005217a0fc005a0803d19037cf8805c0801229028d308052080059904839c80060d23c0004408000670800305029be9000408013af0167708042080049d00735c807a0800b9b015338837e085fba500007c833c0802e9d00b86c809408000ef0303cc80180803a0300066c80080813ee500130c801c02d294004808002ab01119c80740800653003ba4800401c98c000c08064ab000d14800e01b7f0005e0286bc01e80a4f9c00be94e0a80050086ccd9000028801815bb180010080946d0016f8800c02baa0000608006831d43fc801408011ab0de154804c,
  0x660960002a0827ee900024c803808000b502a9f4803017369c0042140a6800ee08b394500006c80c60a677000681c5680004c1405c8000801b5c800060803a13001ae4808a255028003439987000241bcee8000893684800240805e07001b708036d8eaf4011e08034e10011e88342080aac9000b648420082268b0000e4805a080118d37c0b08018080007f08000d33484e1003e26ed8c001e02d4d800340802a130138c080500fa060000c31a46800100800593030f48800e08016190748ac80240809271000cbc80220b40c0005608000d369698c802a0804783001340806c0ac37800300806fd30006088024080074b00e5c0803c4da4480006096c1c0078080025707522480580800eb900bb1480720802d4d0184f8808a0e3cc400c208012b90068e08060080095f006d6081fe080064101b044826484062c009c08137050015bc800a03b2500110,
  0x1dee440148bf553c003c08034130013bc80424c65d8005486b4700020061f3000160807d630005f480d22084a000f808001e71a83d080d02aaef004b644c634000e08007f722601880182856e8003c0a9ea000060839f61000124800c08023351143c480180b25ec008808003c700567c805a080079d5c9bf880660800cf1015b048012080030523b4288008083c2ef00033880720e65e4003c026d1c00f608016b51cd600809a0813ae300153c8114080152b0095f480a43ece9c003a463cc800120cb424001a08058a301d3b0804208003d708004d5005105008e7a4cf000327d108c004e0817a5300023080540805527002db8804c0804fa5005910800e0bce3650000048030083a6f30002b48030080083f04847c804e080de7d0019188208543bb803da080944b000fec8058068ebc004208001991a58c0800c027a38003e01b3c401e60a97600040,
  0x8e8508001c0ae6000086082d11f000b0c801039a404000208001fd01361080701564b00018488940001a45de4c00cc0820257000c0480280805873000d14803602e09800780f4f08017c082e0d90000d080c608013d51e8aac807008028bb094f2c808a0584d0030002b17001e608001d30314648032071420003c15a648000605ba540064084d1fb00003c80300800283077fac802a080007103eb20801403a8680004174ab0004a08043c700391480ea0213c8001c0802267000690803c080009716d208801402bb100048080103d30dbe080700826dcb0006c0803808025930067708154344ce801f808090af001758833e0800239008ac4c00601bad0003008dbf000340802b330393788014080006741384080301c2da0001e094641700001c805208011e7002d008008080548f000470803c84144800480821d970002a88084080611b006560813e,
  0x80016f3780248002080060701c880806008009e3002bc0801c08087f70004988110081a16500089880ac080009d574b9081a6251ecc005808007cf00606c80440800d4f025c4c802a08176cb0002688012081ad3b0001cc804008006472e60d4803801f93c00224121a0004e28172400c82ad2d4041a61f88001fc4bff7800360801f010011dc800e080013300e30080100825e3700006080180800925008af0801a080357100c2cc804c0580d40066081518d000df8804203c00c003e49c61800220f915c0018082e6c00188d477c002001cc2400b40801b2501f82c81c819247c00780801f9d0027ec806408a8d2100003c80360b260800182541d800060819283000414807201be280050066b780004080175d00aa708134080036d0169b8803a081910b000e04802a08007ed1b4860805c08007d30593c880ee080051500e754836e080457f0006508072080075500cfa4814a,
  0xc3fe4002a080067f04d8508018429ae0004a2ceaec0052080139f0582788008080c7e100252880160801655001554801804599c001e02dc000054080335b0109988038080112700299880fa080230b00966c800e1ad7e8001e0801df50012a4805a3194680142d2b7fc0360bab5a4006205072000e426de78026208ee5df00003c80aa65fe00008a08815c000c080044901d1dc801608002b30114a8806e1aeda4002a6191680040080013308001a30110e90066692c4c0014cbdbe400840803e0500149c8028080259f00060c801e042a50001a080b6d7000484804008000c5017d6c802a0806dcd00bcb880b002ef1800283266580080856f1801421a688c03e00800f6757341c80be080141b001398801a75507400182c327c00a22b4b10000a2a465c001e08002e32c1900806204e1e400b4503f440028,
  0x8001cd2499c08234080033d4720688014763cf00016c760ec005608002dd125c788112b41434000608001f30800427010249003c0800e6b06d29080081361200034a913e80062080091d6cbe1c8018085f64003c477efc002e03c270003201d7d40046080037700768084e6c30e9400b026b2bc010e01a9180072666154000c080036d022da480120800f0d020948800c0804e2b000b0081009f1500002008017c901b4c0812078ed80006408021e500160880260806b570017b4807e08053630002b08010080007f080019925cfb1000c047238000c08000fb011460803047ab40015c08002cf00fca880aa080008b08000973b00ed00168a15180020094129f000038802808001a51b9918810a08bd3a700006484e40235a401ac080175d04a3bc800c3c44b4004801e04c00901edc84000c080ee4f001acc812c08021f50075bc80409c2a6c002c08023090bd5b48028,
  0x80624b001b208012080021d080033700dbc5013e08ea00005a03d1740046,
]

theorem S0 : RSFrame.seg 52065117000000 52065117997652 0x410410410110504514004514104504414410514410514504104100110004410104504104504014100104510514400514510114404514514010414514514555154504515054515514515414504555555505555514514504500515110511004514514554514510504455514150540515515114514514505555154510554415414514115515555555414551555515554555555554555555555555555554555554555514515514554555554514514115451555555555555515455554555555555555555555555555551555555555555555555555555551555555515555555555514555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555515555554555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555515555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065116991808 0x0 D0 7551 = true := by decide +kernel

theorem F : RSFrame.finOK 52065117000000 52065118000000 52065117997652 0x410410410110504514004514104504414410514410514504104100110004410104504104504014100104510514400514510114404514514010414514514555154504515054515514515414504555555505555514514504500515110511004514514554514510504455514150540515515114514514505555154510554415414514115515555555414551555515554555555554555555555555555554555554555514515514554555554514514115451555555555555515455554555555555555555555555555551555555555555555555555555551555555515555555555514555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555515555554555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555515555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065117 * 1000000 ≤ n → n < 52065118 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065117000000 52065116991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065117 <= b) (hhi : b < 52065118) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065117 52065118 RSData.cov b hb hlo hhi
