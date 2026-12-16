-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065227
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:40:49.708728+00:00
-- url     : https://prove2.me/submissions/5a62b5a6-dcc5-446e-8b8a-1619abd2a53b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065227. Every even n in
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
  0x80092b2058e080720509b400d8402104010c08578c500006c8008024e140034082de1b00009c80080381bc00b408155f3001c0c80521ccda0012ccb986801341dd620013e08d6409000034800c08001cf82409c85ee6187f000280805f110034e080240f7458003002a678000808004630be07880360801d4b024c7480644b33e4006e0801de1022f4880120800851024a248028080031d00d284805c08045050072d4801c0802629012c54800c080139f00c2ac801a0801d6302da2880342f8200000c080063d004ff8803c080aa71001e3080140a1468000a0a2f24001e075ee8007216f14c005aa0f3e0002a08070c3003e1c802c04c8ac00103c2cc4001e080079f32ae8880b60800e5701b034803401e5f400142ead4400184d24e4002a67db58003601ef5c005e08067510021f080140e9a08009ab96c4c15ee,
  0x800233080028104b2e9003e06719c001c049bb4002a08661270000f08008080277f00142080840806f65003ea8807608002e70112d4801e7450b00020175b10002a2b574c00a6161df002940948a800de08039dd0014dc817428218c012c505c2c022e0800089019d70800c02b2a8000802c998002a0851f2f0000348024080015100e054802a039c38003c98d640000a08001af7d0a3c81100802881006e44800612568000067a6af40040087dec7000024800e080be7500696880a20800c951e683c816808005cf02cb84801c6c312c00a801a70c0002154298001e0800abd317f9c80128662580012075d4c002a08014e70464608054082ec2b000818804c01d6a000300291c0006e08000a70cf85c803c4b38740070080035b92ca8480980546d4004606e97000207db93000420808fef00968c80220800c7702c9b88014,
  0x6fa34008208000c50bed40800e0535cc00060800ab515c3f8801c08a5a0000686772c000c54063c00540805b4900039c80180803df303434480421976a00044080089f0a12a8801620267400720801529042bb88038089829d00003880045dcb700054ad72b80032a383440070080dfab00027c801408005031710a4806a0800a31009fd8802a0802777040584802a0801e4d019a40809207736c0054ccc10c00220204f0001808021e505448080300808baf006ae080684d885000a0100fb001140800a5702ed88803e080fabd002f8c801601cbc00030162a20008c090873900005883040800bb7002f4081943fe2e800b85ae748007408039a70025c08018080a5a900769080120800fb50018ec80700399e4005a0993d8005a080078d027054807a27a3f0010e0800d8103ea7c80b801c3140072080004908000d329f341001a08025d900506c800a,
  0x718a40072080003505c8808018166bf00014371128003608020a100553481d80829a3700042c800608000670800161246301002608058a30003ec811e0257e80042080127d337b24808408046c700663c800608001a32311e08090083e81f0000c0832a07716c04084abcec000e6e08400006026e84003c080b8f70036d4802467dfcc000c082088d000d64800c081c05100022c805a0de7700004081a785000108806808006f70038c880669461240018b6bb0400900962bbf00002c802a083da41000418800a0802ff5038ab48006271a2800b40800fa3004740800880a5f0004c08ebc9300001880420800259017994800e045b180010080169305c7d8802c080d757000b00800a0803acd0058a480380802a2f000b2c801e03ee40004808029230041b08070080655f00495080ec0804ce1028208806c9b43a002e80800b9b08a53082d6080044378a69482dc080115f00166c8046c8b860000e,
  0x80008903df38807a0802beb08e544849c0800409b3400c8054081197500200480c80800af3062d1c814806909c0146080138b002df88036115bec001e0864a290001a0805808083690004b0800809442ff0000208022081a02d0001d480200804bdf01054c800a08026dd0007c880560242fc007201d848002e08002832691fc80ae0800a810aa580800e08009430c30bc8004081cbf700059480b61e66b000040f50e800c20800445003efc801c080075500ab5480180801a690017048140080036d00412c81b6098ef0009c080e2cd0001d884aad1bb64002865dda4000c0800bdd003a44801a08012af323048805e0801aab0008f4807208ff5801040379c00078080040f00c7f08034061c380002053374002a7a5930002808000e3080078d012e410018425a30000c0800b5d047ec880180b70d8001e9f9e0400a40800751026f9c801008003598b43c4800e0429f8004208004270480c48010,
  0x1bb1d802fa0800af10801b480200803109008ddc801e477e180024086090d00005080b208018f504ab2c80380f275c001c027abc005c08021350018d480280800d03003c54805608010b1015770803c0802b3108a3b8800a08054fd00155481b84c8ed4004e3f0e3800900811269004b988102080d5c70004c4804608000c10800107216859006821f38800a608016a900506481923615a800f2053bf403de019798001c08005e7018270803010ea5000180800347022500803c07c848001211a3cc00260803f37011738801ebcf76400220801dc5100f08800680cdfc001276a208008c080c8ef0014b080280fa20001800800e1d0789008012080143b16cefc80c80801bbf025c24801808003fd04a06c803a09a7bed000018804e080055d2f3c9480260808c2700764080180801c7300887080de081401700040c805402e654000a0802e3900df388006a1f40c00268471c0013c,
  0x9222c000c08013d92d53dc800e52c0b80016c958ec001e080010d0685b080140815edb0000c8809a080179f02df0c801e0803491023a48800601b4a40062080160f085fb8800608102df0059e4801008021130060cc800e0801c0900ab8080580ee350000816594000760e7bc40018085c21b000054805005ee8c003a081529500177081800800c2f009b708504049b48005a080009d06db6c80c80d5e0c006a0513f000fe0f50cc009a0803d2d001ec0800803bbf00036137684008a06523000300803637005050806c054328002a02588c002a531b90001208fe6b70000148034080089f00d7048020080026901b71c8040080232703d62c804a0b359001361981d4007808003f502576480085d43b400220802077000cc08062022a84004208009f5001fe880162f1f8400ea08000651cfba8803008a3b1d00001880f802de3800a0,
  0x41fac001406dd0c005e08085ff0028b080060ba21c00b60800175d505988012081908b0006bc84d838f31c0092080015b08003c700ce21003a08008710800955001b25007e01e9f000540801421048d6881b008307270001c8800807f0480030a11058001e0800bf51376bc80280800d2b004fec806c2edf04003208ddd3b000070801808010bb0011c080340801e4f02209880a8af2ac8001415faa0000c6f0058003001c3d80012ab7534000c0869ddb00005c8016080092f00660080548c8038003c08002330719a0802019ee20010808107cb000250814a08049ab0005848180080091d01012c8450907a8c023a136c1800460800acf0038348006473910001408018d90035a880100805fe7028b48803c0ad49000129df4940012080001d17356880fc08001af248e50802a0cc1ec0024080037705e614801437184c00460802417000f0080e408003e500bef88036,
  0x39f2c40098839194061808056e70047b4801089d2c4000208000c70d9508801e0b93d4000a0800f0d030b8880781148880020048208004608031c30019bc805c0ea89c001c042ccc00260800d87002bc080dc0800a4909b4d8803c0800e5d0abdb0800e12838c001c0800eb903a97480604fadcc00541bb1b40008094764f00001483d20800257016d60803608cf9470000748028081cfdb00039c804208080d7000420804208014b1064734807e1ec8a000260801655007c54813c0818ceb00020482720837add0005c88016081572d00063c80960800c5b0020a080380801021001210804207cd24010808091030083e4802808023c50045b48036080095f08fe20800c08002ab08003b3012649001a07cf4c000a080d7a70003c080320800cc7082ce4807c080007f080009504362d004a49ba7000a608016250299c48006080008b0253c8805c080011b0151c0801c0803bcb002aa8801e096564000e0806bbf00e410805e,
  0x228b5400120800bb90c0268801224da24000c292a3c01240800805840cb4808c0b25f40118092c24500000c810405212401800806fcd0003148004080ba07001d34802003d54c003610f790004297ae94005402635c00280a0725d00000c804a080ca7f000e00801003f1e000180800b5d04c2f08060080e9150006f080060809b1d000234818602716803a80800125018ee880483581e80038023b28002a69cae400d608d5c6100001881440800329005d00806608042910004748050021ebc001607e9d800440837399000320800c7a7ff800301381480028080030115da88800e080493d002b6c801e0bd940003625edfc007e4f365800060930acf0000148058029bd400b608002d7044750801e0800a7f09e764805808b20c00f60803edb0015d8800e08000710800823024935003c0800bb700628c807022725c0002080137b002a20812a,
  0x8098f900810c80682387a4011e080013d3f438081b00800f2500c4e081ee1e8ce400244ea8f4005a0805999004538800a080012507f0bc801e080006702c53880200807ded0007b8801c0802b8d0acf80801408020290023c880360821fb300013c81a808075eb00024c83e00982a37000014802a8864c800160808a5f0019a4803008000f105361c8002029d980022b44af400201531b4002a28f3a000642cd048001e0554ac00060804db101b690802a080014b05832c800c0a2102100000c805c081633300127480600800653003c14808e29e65002060809da90009ec80ca40c5f002d80801dc5006a40801c2cdf18001a084716500004c8046ac0d58000e08004ff08006a10042dd0018080c455002174801c3b310c0068068fcc008808004a301bc9c80020be7e003460800bdd005d8480bc55838c005208004d50052f8803008031090293e8803c08006530532e08074032cd8001e,
  0x801a2318e5008028c78690015c080062b131b388074818b100052080ca01003624802a03f0a800020808a3500023c801004403400a2027390005a0803aa9003894801a080f2ed002d5880426d3aa400a8080154305962c80fc0d09f40342036f08019e080468d03b464805a0800acf07dfa8800c1e8a10004025fd70002c08001dfa4d7b883720803833025f24804c08005ab87821480120805957000798800292cad40004082747300048c801e08000a308002e702073100060800e6b1f20fc80120801a87000a80800c3360a8002c1063300022080762d0002dc800c080006b08003550a422d008a080043f003ea0802a0b1ef4000c1b87cc009e23dae8007c080002f07fe0080240804cfd016d2881560ac644009c080089b07680c80920974c95000010804c1a39e800122eac4c00423fcb100018080091d0036c0800e031a140006024368002a030cdc001c,
  0x4880500016c8ecbc0032080b00000608055e7010d5c8036045908000a0802ab9000d4480fc08031f701e3cc80ea08d3c8b0000188042b828640326080296900a8e882ac0802e25002780815008a8bed0000a080480a83b00100080028d005f70800e0801b5900c1048042080033701411080461cc8e40014214084006608013df00aff08052080769f00078c80600800b2d00c12c8002b7c11800040957c0007eac33d400180c9d140068080019904a0d480f40873c390000cc80249a9dac00d2080086905ab10810408003130d4f78808808001cd080023b009d6903780ecc580408a213f8001465af10002464d818001e347c2c004608006fd005be0800208000ad08000c719e28d0016d95f90002605989c0012080025f0410008048080074f165eb080469a302c004433b7c40012a7c3d800664d8384000a08003a162a13880202b5d28000c,
  0x8023ad0013bc803208343bb0000988012080007108003df0708dd008e081fff7000408823c03c830010eb677ac01080803c6b0004fc800454614403cc0c9e4c004408001fd1146f480100814f8f00108c80680323ec00100800fa7004fa4818881040c000408b0140062914090007656df9c00260b051bb0000088022336c84001e01f7b800080801f49024fb88048080014b02c1888070198198001e0800d8501d1cc80060801127091f50800808013af000b8080160cb37c001e0800c77482cb8800e080626500484c809606b11004b02eb95002881c3f600030080016704240080a80199900064080074fad34a880420800aab00771c8018d3f8b4003c0801b410162b4802a1ff428001801f9980030080042dda7be88020037598002808024b507d2c880240800043080044305730100300d3620005401e828003208008691148d4803a0825ef5000d2080c8,
  0x3b02940006080086914fd80805e08000fb020694807806b04c013808f6d3900003c84e208002a5067a20813808000e39b47d080fc1f3e580060080e683000b6880040fd170005a08f2ec0060089677300003c80783de0b40134080296f04ad4c801e0307880022bdda7c0038a09bd400166a8498000cc1b3f000021756ac00a016ece4004ed06f50001a2f79940048080036d057a1c80521934b8001e02058c00380ad9fc01a4d28aec01140816a1b0002a4800409305ef00000c80cc0800301070c5c802a08019150cf7f880140800a570015b0831e0b5514002e0701b8015e026eb40010140acc002408cf8c900003c8018184dac006008789a90001a48036080038f195018807e0801e6d0ccccc8014114be4000a01ffe00068162190002209f5de100000c802c523db400523995100012,
  0x83418700006c803002a15c00183af5b400062eaf4000d46bbc48004208068030014448004ae2dcc00780802ce300063c8038080b15b0052cc804208001619fe498800a0212040044080123102a244806008031450005e4802a092ba8003618989c005a2c2958001c085367d000120801224e0dc008c05c33c00ca40f2f000ba32568c004a08079390008c8803016f3280046080b43d000654800e08079570038c08010080006108000a30565e100da08c2dc02320802197151c3880c20334e4019808004a902abb4826e18c5e800ec02d0a0001801ff7001187a9dc0006008000650a5000801e0801459000ec480120800d8d0439208038080146b00d370800a080017501563c801801a7240050cc977c000a0801b83000c18803c08002ef2e014080d8297f300008080004908003f1037401003c08004bd027b98801237a014000a0892b00062,
  0xcfa38c0008030604002a46636000780800a492ccdb081900800a7502b89080a8069c000002086ce8700008c806c080098500286c82a4080166f04373480262c6110012a2e5dec02760420900062080a39f0068e480060800223384b8080126dcf4c003008048ef02402c8108067144003c08085a300943c80940800ed564c2fc8008226244001c9fe22c000660de78005a03bd0c005070e94c005e036b8800920802afb008af4801c0803d1901cb3c801a0802ab9003f38800c0824bf500014080220acfd400f008075a1004d7c804208071fb0026e880180803659018a0880920fd8a40072081209500016081e40713e805904d637800420b380c00360816b770000e8807e7c8e3c00a208070190005c8800408145c70009c0806e0e55a400109640ec00663a78f8000c070c2000cc24cfd800320939ce70000348004,
  0x802507051b0c80820800871163f6880028e760c000a08002ef389df08062080b2c30018d48052080428900472880680807ef70013b885dc01daa0008808007ed01e510800808010c900c380801e567d9c00123030e0003c0936e80090080026b0376d880400811791002778804201d0f4001e080279501b04880c2638b64002a1ef55000fc58967800760840fc700003c800808549350000c480280259d4002aa736b800481b51a8000c0802c39007a70801a0616ac008208000e308002f5013129000c08000ef01c4a08002896b7c001c4e222c0212080037711f48082b2892fac039aaea1b800306b96880038d5870800340354300012044e140074080013d080094f00da450040080136700354c803e46fbb800040bc2e0003c080477d000e58801408001fd02b400800a08151c30001ec803208006ad16b2a8808a2b0bbc00100800371015b7c8048,
  0x805ba30008a880ea089808900002c8012080f6df00014080780801d95011f308232034524004e080026503edf0830c080ebfd003318815c080001f542a00800e0829f230007c48010c01ac400361e59580020080055d007c588006028d5c004e0802417000670800c10000599cd628801608d4743000024802001cf6c002e08012970028508002adc85400d808005ab013d5480040e8af40002080148d0948b0800a1d8854001208016150019688008355d68005a08006cd0f391c804e3a91a8005204383c0014083f1c300006480a20814e7b003698803c06c950007e0969dc500001c8088080016703e7e4804e0805215031ba8849a10f9dc0070150d5c00f808000df24facc8442ae1c80003c0800065083b0880440477800010080348b01aee080260a9cfc0006096a4800040824f2f000300801e0e6a54000808f9067000014800c0692ec0052080004308001612d2dd90026,
  0x37111c04b425dd5400b00801cf91774c480300684c4000a080025100c7e08020437920001808002bd009bb080280541200026080854b0018dc802a0800abd5bbb00804c080017500ab188072083e5e100005480680800ac10022cc802808031ed00fd14812cb5479c005408034910011dc8008080002f091244800c9767e400345f4354008a44fdc000b606eaec001e0800da314dba88010080ce5100034880203742e8013206fe9c04a8080032b00990c829c0811cb30001dc800408003e53d8ef4801e0800ce310da4880202f8b38001e0801655040aa48004026a540086080b5bb002a6880a80220d800a80800869078098801001c75800383e7308000c0835d7900065080060814c650000d48018080c36500721c80120800407073a508052080074b68d8f480c00962aa500000c80140801f4b00304c8004083313d00014480241728e4006ea3a33800400800665006eb88050,
  0xcd4e4000a0809ebd001500800c08001a5009948800e105614009408006cd0029348008080d01f001e1480dc08016f90a620c8030080025704efe480540802203020c64801e08033d3000978802a08293b700045c80089ae8fc00060801565020728805a030c7c006a08012b5001aa0803605f8a4001e564cd8008c080139d09d2e08108080121f004990854c321598003c0807243000d40802802d15000cc0813c750027a880321582e4022e0802113023e88801c08a5647000060800c035868000c1dd690003c080b80f0019088012bdf204001801ed1400180809acf000b94801a080376101178080580801c3d004ad0804808000b308003f102dfc1000e08e09c000408043a900045c800808006d300215c800cb5d75c00a0080062312d044805a0802b9904fe00802424d69800365658fc004808d7617000024800e471ce0004c02ac48005a02bd4c004208000c508001af021b11019a,
  0x8000e5080020b03786100060802d4d022134804208000e912bd3080020801b41001294806008006cd0025f4800c37936c001e08000a708004fd02c5d900760800287080047f0164c5000c0322bc009818353c0028080d1e300174c801a08000c50cf50080040c2b6800420e77bc00660803d6f01c548809008082250013c88086080207d0028cc80a6c51690017c0c99e800540800115041d10803608040f900f21485ce08008bd002fe880a408015b5000bc080480801525003fb0802407a468003418de00003c08d0e3100001880120e2554003e04415800169b4504000e4a7820002208155290003cc8012023c58014a08000c103bc7c802a08009c70094508056c19a3c009008019a9014abc813e1176c800340f7b60000215086c00d81327ac000c16b0f40016021e8800122f37b400a8088931700012c85c008eb7b300002c803004057400fc080067f0cb6448024,
  0x801159001fd480563ae74000dc080118d005fb8812620e8b4003602ba10006c080365300205880a405ae9004000800fd1001dd080de080102b046974806c07c974000205e678000a080158f029cac803e08001a308cae8810c08001df00f0f0800e086286f00023c806c64d234002811abf400242d1b54014c0800b8d39e57c801e080006d05fb90801606eea4001a299e3000780800f290041c08054081be530001a8800c080084101ca008136080b00500054c80860800281043b2880540800d550078e080120803e5704980480520800061107328806c0ea240017608020e3004f0c80a8080273500c88483a802e38400960800c0b00fae8802238f94c001278762000024c2be400824744980044044c50003a4d6844001e065ca0001a0804b850003bc8010080051b3b291480361282e000e0088d4db000020820202a57c007801f56c0006,
  0x8021b500084c805003a81c004608032e9008850803c08003ad0209e880240708f000186bbec000685d9e50002208305d1000114803e080ab0d000350801008000ef02a03080a80808333000cc081b0044ca000140d6cb8003c08000fb00e240800408180130000d88062b191c4000620e2c8005e08008db06276c8020080e24001e09c5f0005a065c6c0004d844dc005008002d7d60a4480f40817f8300027c81460809f61002b6081060ab39c008608161a10014d881500824fe30000c88144047de0022e0809c4d0010c4812073dad401920801093002920801e02b6e400160809581001188800653e92c0018083bd5b00009c8036084690000e0800259017edc801203fd90000a080062387981c803c073f8c000c080092f1c08fc806637a520001a08089450002bc8076083d0c30001808018080006d08000f11b3bd100e408042730008e8804a09175c0004,
  0x39aa000a236007c0010080017b019d34800e05f4a00078080103f0a633080240890f8003408003fd0411c0802a0800c736043ec803c080029302f84480141800011880eac80d211a7b800401800007422c88c03e0800aed001aa48076080013704d340802a0806ef3012ffc804e1865100018d6a8e0001ace2b0400ea0804faf00221882140bc8b003da0825987000064805e080037100c600801a02cefc007808019791f930c8172717ca801ac0b17a000340237a8000c0e40600012041dfc002c602884001c0800af33cb6048032399db8002a0832a0b0003bc80221bb490000c0235c8000e03c484009a0cfe58005008005fb290408800c0697d00094080bf870061388038080215f0019a8807c028d40003808029a10134f081084624c0000a2c80ec01a486328c0566080161b0cd078802a3799c40034,
  0xacc73c000408002f9054f3c802c48988c006c080ee630010f48046622140002a0877ec013201e6a800f203bbb4001e252da8000c0a1f077000010801608124cf0000e4801801b294010e080985100019882ae08666e500005c806c0e70940024080189d0708a4801803751c001608007b509960080540326e8005c0823a0b0000a0809487922800200804fdb00066880182e07f8009408260d70002a080f022bc0000fc080150b001a28815c0800065044550801408000d30cbd2880300801327000d4880be080059500279c806201a8e800c00800dc704ebd8802a0800ae500d61c801e02aa78008808018df001848804a0800751896ca4851c080061100355c808202a0a80026a3f3c4009008006230037e4801c0800551421e54807a0876ae7000100804c0808b0d0062b8802413fda0007e08023290ada0c80480805723007a7c802a02844000300800a817e49208140,
  0x800d8d01e85c817209a5d8009e02e354019c080002f32490c80c267e10002ce087264007808051070088bc801a08032d102f9c0802a08012af1d248c8030080059f01026480420226d8016e09d1fc00040751a400180800337080035900530500020acb70001808003ad25f040803c0809d9700134880043ee8c00104258f9800a6080069d1054d481dc08000c7033bbc8022416850004408006fd08007ed00308900ba08005170099dc8088082a829000174808a14e710004206cce40006080c0310002408056080011b056144804808003fd0075dc823a2257100046081fc330001ec805c02ded401d40803325000d1c8058080b2d30033cc803608016f9001038808004d1c8000a08098c9001adc80780a52dc002408000e30289148050a7198c00820800ceb0036a88056080220301a29c812a0800fa3232ab881c4080074f193f3080d00807295010b90804808044650518a0802608161030010e48048,
  0x5a596c005809c6f1b00000c803201cdd8007e0b9383f0000048118114e1c000e09b3f0001608081c70130bc801a060c70009408e412b000018803808007cf00204880d045aab801ce2696c4011c080102b002cbc81300802da1000504807a05cfb000300800d2b001cf08016080019108001eb00e54500620835da3000200801608003fd0631d483bc052184000a0802753027948801e094021300003c80080882a6f0000d480400cf7d4007a0801319000f88804c49ef300062035f8c00060b88a000040805d6d0002b880a2080092f3f6aec804a3610c0007c089a4800c81b9688033a027c840018080139300519c802a080006708001eb308f41003c08001611fc3688008028138008408000f115c250801c6b2ff8001e15adac000e078fe000520912840024080074557d8fc8192080037301d370802608030c700e8e48012040ee000340801421023988806e,
  0x8167cb001a2c80ac1103040080080a82b0008fc80281e396c00bc0825e730003c480f64c8788005e14e9a4000e0801c55021b8080160234b4002608063d901ddb8805a01b2d4003c0808d5b00194c801208076730004888034b8917000440804f2d001c48802a49c0ac00c61a6af800305cf8480060084bea500015880ba02c4340028088b1f300003c801e5ccf8800260807dbd00055480420434f8002e230eec005008007c3009fc48034080335f00543c806623db58002408009eb186780806e54d0e401a88e70f405a008021af14c7e480500824a1900030480e2032eb0002a086756d0001bc8014082c05d00022c800cba65b4001e21cfe0001c080a0210099a8803e0800241080048b009e2500c673916000240c30980004023a30006208ff84001608003552abee0803008000e308002f901b3010020080028d008a40801c02f5f8000e,
  0x83aabf00004483360805921007c7080f608098b10039bc81202b81c400b40a834c014a725138000408000950e0b80808003ae80005264b24c002608ea31f000050801608019450012b480202ee3bc001003e3640008080158f000e54800a0801a11074b208020080b1b9000460809a08001151bed848060027024008408435650003b4806c05742c0012d24878003e0373fc00162f610000300556e0003c1898b8003c08007510a27b08032722144004657a4400084080832d000408808a0805a5b003804813e08000e908006c5011a190038080121f00c928801c57258001860511ec001202a3f00180497b50010208000c501218c80440800565005974805a7dbc7000720801933016e44803a0bcd480012080402b054894828819a81400020a6b80003c073a7800300b41305000008804008111e50000d8805c0807db70004d08006,
  0x5e674002c0c27c400e20c63f0003e0e5c040030022304004805300c0022080cac900090080080828f31000110800c20391801ea02ff4c01500814aa90000b4800c0d48440080080040f02d42480b2047d18004203bcdc0056080018d7e2bd8803c0800bcb019640807c081d1430000a8801a08000ad6e23b4804e0807b55001198800c0818f2f0000a0803048a400002a08e3bd300001480b80345fc015c08018c1003e6481fa080018519c75082680438c0000808016e1000fb08078081930f0001c0803a029e1400480869b9b000024800698bef0005c08020e31493088072080dc3f0019fc801208070790008b080665626b4005e05dc180042af614c006c0668340080050b54004821ea2c0096379bb0001601fd7c00260c1a68004e13018c0058339e34005a5c1af80174044070016a,
  0x97b31800180800463005bc88012176394003e0800d1f02c9188028072e580014c41ef0002e08008bd2fd3cc80c00803d21002a6c805c08010e700140c8064080170906da64801a174d6000160804813002ae480680800c07040d2c8042cd5820025008031ed014e80829a49167c02e46548bc005e080038b0285a880800802da101c5e8803008007c90026c880164ef96c002008035bf00e234804e0818d150000a0800408045f70081188024081fad50002d0804a08011271c7c5c802801c9d4007808006830309848044081434b0010fc80d00800cfb0014dc80440812ff500086c80ac080da2300074480b42e7a0c00660bcd0000200801eef000bc0807e0237bc0018034c3c00060375c8002209dc0b900000c8122119500014808016af002910860c0805f2700ceb880021ca7d4000a0800335042240800c19f3c80014d76200001809d3a1f00001080720a951c0010,
  0x8052eb00145880020858d710000dc80161ae9c800060980c400562ee4a0009c09548cb0000288076690864000c0805705001464807218960000121ef81c002a0800b29007fc8801a080042d01ecbc81482d21cc00b00f3f7c00b208001f7258c0082be1057bc035a08007790337b0800c080c1810059e8804a080064d63a1cc807c0a9e8eb00000c80086e828c00300802597025244801e08c365f00008080280382b0002c08002d7015218800a08001e71220048038088995700001c800608006d905f4b8800608005cfc4bf1c804001d964001a094e58005e0860bab0000548140080139f001eec81a802d48c000c142e540020183f64004c0999d1500000c80f2080321d0439b8815c080037118acd084c008001e708002cf02d0310014080c395000248802e4385640014022cf40076503b68003e080673f002f6c80660251b0001c080004f08002330423d9001e0d6f740012,
  0x30fcc000642e73006060807d1b00defc80de0801c3d01b6a88026080014b04d97480129f99f8002a08414cd0004f4803a08284c30000f080020cf53c004808004690e18a480180b9534000605d380001808cd1f300007080c00800233d1411080c0077390000c0806ef30012f8809408fbf6f000030809c08004a301e3a88072025c5c003c71699400740804633000b3c806a080021d2f5740809609d1c4000e0800fad0079d8805e0802b3d00507c80080800fbb00c7c4806c6dd63c00420802513025af080960654a40042338ba001082d23b003525cd5f4009626e8c0004e0800dfd00e01c80420284a000200800281013f60800a01f0a400025509180024080337905db00800c12b998022817da4800a808000e30b376880c008004ff00e7f8800a080061f003d1480b40800133080032b01e4a5001208016a903bcb88008080167500bb8881a403a2100064,
  0xc38e0c000a08019ab03d96880060801763005bec801405dab4001863ff34001663fa68002608077e10010b48046080023b00b70081dc08762ef0000588004400bc00044048d78000408005fbb711d0802408005cf00bdd880140802287000dc0809a05d3b400ea01f6c80066080003d08000c725379500120f69d8000e08047390189ec802403bd5c00d608004fd1faa78801e9e8074001a08005c90779088052087a7c700003c809034a844008c08002234237ac80b402f98404de537f78000c085740d000030804e0811ce3000474802c080b9ef001dd4818008013d50013fc807801ee2c00600808333002a0480b80800f7f00948c802a080229d000708800c080413300123080aa0727ac003c0be96c0064080001f0b4a4480500807a2d000214807e080007107000080b8081bd0d001ad08012080110b0013ec802a5aebf80008b38cd8005e9840b4004208005932b65d88036,
  0x826263000a848006080325905fb2880ac0802543081f608012080201b004374807813c7c40042087b9a90000a8801201e84c0042083be000c80822ab700011083660be53401680800b154f3a74805239db90003c0802e9700ba18800c080001d9ae9c0803c08009f75f65f880080842fb5000118807c0803cbf001d408078029b50003c0800095237ca880120804339034d9480600acac40002023230001c0829ef30001f8801e021414002a2ec90800320800b3f85a9bc8004080009708000c74e91bd00120995580044080a0df0009b080280802867004ec08014030098006c1b704000520802b3f004d1c802071d8e40046089ca57000030800608028d50007a4809c080199701830c802464c9a401340805f950119748088080136d00ac8c801a08000bfc7c6a880ca0804a8f00225c80602e191c003e08047c3029f18812a08006fb01284c81eedae08803d01e580800c808007e14840588036,
  0x8038c500da78800a0855fc100027c8090080b53f00066c802a6bc790004e080006508000950dec6d004207b3f00012080005308000e50fe3c54014c5e96c00280460a4000c0800a990e83a4806008002950149c480b408002bd005eec8032080013908001b10b8151001608187af0000fc802a08009f536c2d0801e0d28f4000808047a50030dc800a08022db02973081a40381d8015e084595f0001b4822802558c01543cfe1c00180802fdb00480c802a08018c121a6b0804a080031d0c3704805e08702cb0000c08020080232f007300801e0800c83002bfc8016080006b02d3a8801408db500024080aced003c588040080ca9f0015d880600bafa801440803b45039720829c08491110000c8803c01a3b0000a0818abb0000b4803c08007cf0030fc80ea080015b0460b0800808000e301afc0801208002ef00517c8054080353b0072f48028106f2c015e080094909b3f880e40801acf00a520801e08026ef00092c80c057aba40204080bb2700a244800c,
  0xd28570000c05c8a80024091f0410000108024080128f009db883d808008f90042c8803608009230050a4802e081aef1000210800645fb04006e0a830b50000088004080003b272100800e082bb91000b0c801227bb400034196578009c1d2b6000de33fe64006c074e4400180801b4719be1c806e0800fa7003880800a0859f0f00005480428d7e18005c294f5000760800503007e6c811a0800151101c1080aa08007b5002a1c8004089cb6900009c80e008055b10008248130080dfb5003384803e0807edf001708803c0801ddb001ee081840801b3b03535880bc0802f2701a0e0826a0802afb001474803c080d631001774802a08cc80001619df7c00242684ac000e080025f2b8d7080d03059d0000e14716c001c1ef59400a208001f3080026b0528d901040802b3d02ab90808a128ccc01e60800b65046930802e045b04005a08002a55ce8c0813a0c87f39000004809c0fb1d4001e,
  0x1fd93c0054080abd30006d4812a0800e8f06ca2084fe080010f05439c83ec0cd90c003402ba040026086fa33000158801208440530000dc800a01cf200012081b65f001c2c801a0b093fd000008800606d6b4000408010bb062a9c80061cb858001406f7c0002808342910002d080080800e950f6460805a4f597c0024087f18d00002c80941da0cc0074080142104286c80be08014bd0dd118800e12cd3c00fc059dac00240803833001a2c803a4304e8030610f86c00da080019901eb688424155400005408017d5001ae8803008f21cd0000488030080028300caf880320800e9b007bac800c0800d130c2cb4806a0800dbd464b38801a10f6ac002212b430002c0825829000098804e3bab3c00660801877021370800a0806dc30020f48006080085f003990806e04d5fc003c080096b0237f48040d04f3400020800e6b0f8c08801002005801045fe33000f0,
  0x80013304164c83c0023994003808004b1005744806606a15000100806ac9000570800c08051f5001ab8804472df70005a0800985010fdc8174080061102141c80180802395015ee480300833140142097f80018219f3ac00e409c87bd00001c8034080474b021084801e0800ac100bc70803c08029ed006b58800208009f74f129c8046080035b00cca8805a3977ac001e0800b03001cf8803e080c7cf00087480220802c5900ae7880060b89a4008c0ea97c01360c18a8064a01fd6c009410a64c00240806be100867c806608002c5080031d030f49000e07f07c001c1869e4002a0803be1006e1080085390c00076080521b0121ec8012080004708000710e769100140801279008c48803c08012d107b97080d22e4cfc001e080017bc713b08028262920002409cf843000018801a2ffd14000a0453300002029bf40012499738003a086823900002480200800493003584806c,
  0xab035c003008682870000ec8078028a6c039a0802e3f024fc0808c080063d5b33e8803608028db09e02c802e0803463034b6081820800fa110340c803601a210001e0801a93025d9c801208005bf8cc5f080100804963003b70800c03964800360800259013e3c802c5b48e4004223b210021a0906a3b000024803202d608003c0800ceb6c0b00801c0801e0b00fd98803204d6d400040800337007bcc801808005990058bc807e08007cd01f890815c3cb538054e08001eb5206fc80820804d4100589880bc080091d0075e0800a2546f4007a08324d10005c880040800af10d81b080509694300036047584019c01e4ec00360402600014080275301fd18803c0800f0d013900801802db50002a266f24004608169330004b080a408001f3016fd881a21b183c003e2fbb080040078228000ecdf09c0088082830d00006c80065a70b000fe0801a11000b2480c4,
  0x80467b02a26c84ce0800bcb0042d0827c021fe8005208000e90341c480020800b5100b6908054080068573a22880040ff600000c0804e9100427880600800eb11b9d38808ac806dc000e03206800101c2eb800365d7e6c00480801945011afc804e08004bdd24a4080120800ed100396c80b4090679300003c804805999400200800ad9001aec802219dd60001808002f5007890803808847370001008016080015b00b61c801208378a1000090805c0800b7b019988801601cdc40008080008302ce0c808e080f0cb0008a080260801b9100da0c83d608007c9372f18808c08125d10003108058080368f021660800e0805cbd001d0c804c08006df01485c801e080146b051f9080140b0428000a08000ad08000d302da1500aa08077cf00172080400656a0001826ee3001224e862c005e0802a890254d081500800827017a30818008001190c2df080d8080033d01e4e08048124ad0003e0843c4900034480101fa6c40038,
  0x856a0d0000f8805a053a8c00c60af11800040804b59000ab0800e08017c90013ac800a1c968000380b7f100006cae7340066080097103020880967f36ac000c0373f40054085c7850000a480f60808ecf003860806a0483b402420251f800a01ab998005008045d9001028800408003e500b4608044099778000a01de5c004a02cc30018c0b961802e801eae800060733fc006407e6e4001820f37c009e0342f8004608016d300bc0480bc0dd39c00760acd88005a08003d100609c80a4846dc400a609027000aa0806df70116cc8042080cab500023880060c56fc0046080c205003a20802a0806a8d0035048026080008964708080541fb1d800285616780012080008308001992d00250012079a40000e09fe24005e02de58001802b69800aa0651dc001c086e8d500003c80e0,
  0xe71ac00103f2cf4000e04de70001008c0c95000030800e7d8a3c00180806e3b00194c8058093a44003c082e5e900012c8014082b9370002e4800c2a5a8c003c08043f1001634807e06965800480802531044f48801603d1340012080099b370668800e66800c00361edd8000ae0bdacc900000480a0080188f08de3483c808001af04fa9c82a608107c300090881f81f1cf800a8c15fe800307c7f78004c0800b7b053910801a3d000400340804cf300adc480480766bc004e0805ebb00169880120809c2f009114803c01dd6c001e080008b0476d080201340500028080003b05d12080020e33e40004471a5c009c1d39c403e40a66bc001e082630500052880da1550440004080016f507414802a0802c35000738810208004550041048354080c119000b1c80ae82ddc0002008001f300af00800a019cbc0062080156700ff888018,
  0x8045ad01a244800808013ff005eb480123e8960001e21712c000c080110b0d7ac480520f82f800060d758c0032080247f024d8880465c619c0044080bef3005d0480600404cc077487d8c4011a33e8b8006c085df0004e23be8c0016850ff800123479ac00300800a7500629480020cd1e000160800a314616f4803208063e90004d0800602201c00160804f85000348802a08000f138c45480440800647004a24802208015f7002118805a0802e7f012cfc800608001f31e106880540cb8b00060080002b08002a505c4910014a687b8004608003c71f7214800c0804be500249c801abb26d0000403dc680038080028302e3588016351204001e489450009e3b28dc0028092eb7300000c85ca08140dd0000f082700801b471962f08102800d0c001e080266500bf70804408a80490000c88004080015d080064700b8e1007e08007130022ec807a08f31430000108042,
  0x80044903b644800a08000b3080033702c0e90074080655300158080780814100018684d60002a08207f5000f148142022ff801fa93622c0414080f88d0060ec807e25205000780a1a80000c08006650800779003cc9001c0871ed900009080780e34c00014029f9800823e3d3c002c02b45c006408001c93b7b04804209052ad00003080506a4b100006193c4c001c08000ad01f8b4800608006c5004f808042080013900ebd4800808009d967c82c80100809739010adc801e0802b6f03f99080722d489c006601986000180801273000f9080de080b9a7003264830c080280300675c8138080010f2a0e94829a08014e7001d2882340802965030e10803208085a500065c807808021970148c4807803f92c002e08013af0016b08056080159115e23c80182e9b64004608015170a07e88020080045d007058800a17fcdc00260800a9f91d6688006598d0c004008028c107f32c8020429f640004,
  0x8001d334f74080360868ec008408000e545b67c80120800d3d003cd8800608006bb034e6c801208505810002888050083e479000238808e0217d401da0836dbb0002e8800e246cdc006008006070025b480ba08007cd00861881a401c150002e08002a1126a74808402889c02d2082fa3b0008388088080023b01939880f8c4ac68004808002a50058e8801e45d184005a0803b39001ec8802201ed8c00860800593005858806a080074f7741bc803031f82400e40825bcb0000b480026afdc80024b2f55000700801073004470806669a7f4004e0810051001f6883421071b40080247c84004208005110ab980804008001c1037b008050a3bb2001de0808ce300bd2480c00802a1d06b2bc80080800515039e548016100003ba4f6588026082b18900062c803c92ccb4004808006c5006ed480b43c7b7400120202d800280800b9b456d988012082e3370001d4805a10000ad0f76e08032,
  0xdce6c004453689400040800dd501097480300807159014c34802408be9af000054805601b55000c46baeb800fc08000ad03771080de080064100786c806207f1f0005808000830dc500813e08001cf74c52c835c0a6da4000a0800d8d030348805c08039b3000500803c080020b080048100917900040298800008056a1000240800061080013d18c27900e8100002532aac880e4083e81500033080860801cf9162334802a08035a1003ef0803008013f900209080c40644b8003e03c49c00e8080025902a48c81e8196cfc004008010b1163a4c801e08020ab103710801aa30f34000a73b4c80008041878000c080716900fa00801c08007db00cf48803e0800151048bfc80640800b0300297c823027601401e408001b702519480629fbd58003c080013964dd20803a45414c000c046ca4007e2b204800cc0800c0b07740080ec3b4aa801744199c00018040d500028,
  0x25660002ac886c4004824c5b4001e080044903e7408034080368b062ad88030080010f14a0a8803808007c306e0d8809c8b8a10023e0800dff0d6b0c80ae09c55803c001e7680230521ed8003008000590aa7f880180800e350011c880061af02c001e08002bd0698c08036081b7ed0002b480120800709013a508012080598900049c800a080def5001c98801e080ca5b003f0c801e13c680005c7828d800300c89d80052042b040044080125f00292c8028582d5c002a0562c80050d0823800dc964bc003aa080132709f86c807808004630d064c800c0d0154008e0815bed000c78807202190c0098080004f08002f9064a8d00040803853045d5c804216b31800365976b4006207e99800580800fb3000e88807a080109d00196c800c1af4f4002405f21c01900ca0bc025a0800cc7097420802e37ebac000e033b48000a,
  0x800ce3193dd080120800517013e0c8044086b7a30000c4800c0800449003aac804e08024df01495080160802d6108f3f48012080064d0237c080320825e2300028c8028253fd4007226ec68044a080006d08000fb0c4be50476080083f002528801208002a511df64801e04d788001e0803ba50009ec8016418da0005607a834001e1e9b080010028f380024080366d00e5b08030080097702f6d0808c3c1378002e0811f330022d4801403179c0024082fc0900053c8004080009d0b226c800e0f38980006070cb40054081db250004648052080048b022a108018080001f1bdc20824c4473d800fc27da10001a88129c000c027d3c00643ff384003e1a000000400800641126480802a02603400f0080efb300120c84ce080061f40f83080440808d790003c8806a080041b028c748030080359b01a01c809e080823100eb288018081f58900008880306dec88001645129c000e,
  0x802ddf005300804608001af077a3c803608004250e70d880140907f8300002080280801fd300405080aa0805921003b4480700809fa300075c8038153fec039a087a3801b8bfe298002a0801021024b8480a6080163d02e6f88032147904017208011150178e08026bbe3bc0072020810001c08000a3080021d020f59001e087e30700003c8044080060d005e0c80409a535400067e6c78001a02d00400d60806a4b000b58804204e474008c1956ec00360801aff004f4080600801fff128c00801208227dd0001348010083365f0003b4800c025d64008c080587b0119a480466d1a0004be0801f7b07c67c834e1ba198001cc18390002a0af1f4008a08168ad0000a8803e080024b08004090072750090080438d002f3c80220246780020d54b98008226b2540012080019902b500803c0804b0d001668800c099750008c082830f000208800a0809bbd0003fc800e0800a6100f968801c,
  0x36cf80002a080116308ca6480280fea24004a0488d800585dbc280012080046301244480125fdbd000180ae1e0003c0928c800123ca5b4003601f1880042034d6400203c467c001c33d4ac000c080006ba2276c8012282c60001814eef0003808001eb0580c08030070660002808000c10800577014b5100fe0800071080023b0400e5008a01f180002804e39000500b68f0002a532acc00100800101058734802a080038f13927880e421f000047a0ad4cc00080799540006080a1290004f080a61b722400420800025110760806c08051a1000c1880e614d79c0010141e94004a080a625001be8800ca69370005208003f108004270143dd009e034df002aca6be08003c628a0000940801a35074328800604017c003208000e5061a188006048e240082080037700d7b8801808dee80014,
  0x460fdc00460834705000348804a3d1ee401a4080413f007b7480640492cc00080fc5240010080353b0019bc803602d678004414ec9002ca0801f9d00190480c408018fd061a94822a0808d91000f4080a607713c00360802ecd008058802c08001150182b080220bee0c00260801b47001ae080040875817000048800808006550046b8800a080001d7ceb64808418c63c00ba086818f000078838601f21400a80804285051fa480b205a3a8007808005570060d8803e0805071005d5c803a0808e91003678814608131990002a4801e082523b0000b0800408038b7000648802a0800871006b1c803e09c65730000088150080143b1e4258807c05bb6000f204bd6c00360801d3f001430800a080080502f604806008006111e89c480540813fcd0000e480540800c91165b1c801e0fd29000082fc1a0008a2aabf40010121ecc00240800943ad7a14818e0800d010017f88426080076d0085ac813e,
  0x81ad05000150801a08165f70000a4800c06ebf4005a027b50004e055774029412711400d6080060d006a208128080074f3ee91080f68e8d24024002478401e00841a61000244800a081116d003b108020369cb000b20801981004d1c800c080c5090091748078141e1c00120dee4000022797240058080141b000bf4801e08000616a1c108026080019108001a500f74d00820801529026d008002080044f191c5c8066080201b00cbb0806a08a4ec00ec080c8ef0024448112054de00104080cb050009e8807c27fde000200803079001d2086580800b5d1178108036084aa55000204800c854a3c00240800053661d7c80020800dbd0045a0809c08002f900afa8802a080085f427174800a08000c5a8cf00801e08011a106705c806e1191580046076b9c0002021cb801000800e3510b168807408006a1004490804c08107a50056b8805a0800c4103ab9c80360800af3126d388008080462701a4088012,
  0x8005d50c6aa4804e08013bb01ca70803607cf8c0024080d715001194801e01be400020080205f02ba00804e08006831e5e24800c0bb216900000480120990e80036080b54b00031c809c08001c9055e4c823a080006d0ac2b08430273cf0005616a474007e148568011408003d7080040f016c6100de0ae83c0012080001108000956be901000c080115915e7c880469a89fc00420800955071bf880740805c6f00ef30804008009a305205080540815dff0005b8801e279dd40024080f0ad00015c802408a139b0000548026d83cd00076080084182fb54803c08008690568ec803e080df67000610808e082be6b00005480e615138800be08005a7d81cd4803808016af0e437c852669507002400802b310a6d70801a043c9c00700802fb30009b480121046b800200800d55062798803c08023b10032c0801c0599e8000c05385000021afd1c0046080283107ed20801e08002a185f02c8024080575f02b8cc8066,
  0x800be90074c0801606057c00680806695000f04806c06ee1c006a0447d800380a1f451000008802401d42000906a3f40000a08005fb15915c80620800b8900c4a8800601fea4003408001b106660c800e0803ff10544888024080006507eef08112097ff4700000c817a234ca8020604775c016007bcfc00d2082c6f9000408815609ced5700000c80ba081dd37000168807802ff58003e080bedb00688c800c08019b50078a4802e28d0e800260807d8f003154801e01aa8000240cda0800400807c8b002e088140080e567000448808e080dea1000564803224c1d8003c9a3e40004806df9000844ad80800cc0650b0013008002abc03ed082ae01c36400040ec5ec002608001df08003b900f5010036cac86400060800e9b02f64880a80815c950001d88010136e780132069294003e085d39d0000b8804e080f22700620c803408087710017f480b4,
  0x48ecb80018c7dec800240246000020a4a4c0000426d34800440835e790001d080881eeca00024425e980014095eef3000010801008063c50089d080200837ca5000290800608021dd002ad4800408000e9080028102b74d006608000a705c370800608003770944948030126e64002a039b70000c0800e5d062118801e796f14002a0f8e38008008039cd000d78815c080a44d0028f08004192ac8002608018fd0301cc800a08006fb0174d88002080169f00484c803a08019cf0008d080a8080006511292080cc975648000e05c6bc007208005c902856881ec081b01f001d5080a6080004f0cf60c801e0800dfd1ab2d8800201ad0400940800abd186b7c803c0800503020184800c062ba40102080118d062d1881ca08001af615854800a080035f005040802a1fa52c002a0392e800f00800239023c2880300800083431688801452b250000a08002f5da1e34830008161d7002844806e,
  0x47ba40007408003a10066f8824c0807af5000f4080d60800fa102c5bc80480c84fc003208009492d08e081c8072bf0007003681000920800e5d41c81c8018080029502c1bc80940784740030269d24003e2566880004080059300981080420b55cc002c0800d031aa28c80b201977000ba53a4740054087c729000054808c080098509295483fc1dba2400d00e1dd400260b1148b000008804c08a5c1f000060810a080359b002a9481a8096954002c08027c1000614805a7779d0003c080083f023f18808808008150028f880720800b8d067ecc8036907cf80006092efe3000024802a080077901cae880f86926f8002210e96c00021a6900004e0e94a4008408097250004dc80761f8d50000682f11c004890ea8400080801b3703bf5480041993d4000c10878c009e0c68d803480801475002518856a2fb2040046,
  0x801f0d18bc48800cb241d0004205f0140036032660006a0821d4900029480300801ac9038cdc809c02cbbc009c080006508000c10328d5002a080091d00964880a80800133080016702e249000210051c001008012370060e4808618bc68033408005810165c0803e1f567c00063a40f8002208064a3001fbc805608004a90076e880b4080061f008b60804008003a1078de080080801b3b0013d080240801ce100117880520800d851214ac80bc08b4b4004003f9fc012008001fd00efc4809e037330011408001f305f7b880f408015d7096360814aa30014003801d744005a039028006408037450098a0801a080218500797c803a08e966300001880500377c8016c237b40007e6d7904019a052ff000cc56969800060b8ab3b000004802812702c005c08011e70261ec800410b17400120816fa50000d88078a844e8001e08008f902b194804801a544001e,
  0x8000ad08001df033a81003804aa1000b808350f90000608014ba94e80036080ee7300022c809a0803c35000cd8805a0800295011cdc818c0aeb94000e501010006008016af03c310800c0ffa28001e304abc002a08001eb0100488060088f9a7000088801008003350045a880780807489000e58805a0800dfd002b2c80687f8b1402b608030cb008718832cb812f00022d90554002408056390004bc800e0802f270007288034280000308000714b3f21400e023fa4001e0482780064080733d00f0c080080477500016080085d001e6c805a6e62b0004e0801931003e4c803813f33c002e65a3180038943b580202080187f003e7c80322b2130001c0214380042080f421001d04801e0b72580024080004f08000e308415100603aa430006c334ae800d408000c1016990803c2983a800b208009eb09e25c800e0abba3f000008805808086b700070882a8486c280138,
  0x801e8f0ac7fc801008004cd086d6c802c166e8c0024080110b0100cc801c131124003e08007c90cdd98800c082e9c9000070801e0800b8d001dcc80a809e17402b010301400320801db7111040813208019930028fc8004080094d03fec484980f329400720806997005ac08018082d6b90005108008052d00001c080123113af28800c0cf5d0002c81a3780036080015b12c4b480107e297c0026080035f02528080460800119107b2c8050cb3d7c0028080118d0b451c80060801c3d1885c880d4089990006408b0380008594578007c0806241020880803c0412980020b5ed78006a0311dc006e0803dcf0033b882a608008332eada48072044b48017203c33c00121138200090080023b00f840802408004c74a8878801408000ad0244f0801226cc1402e027732c00c6081eab5000f6081221238b4001c080012501ee4c80660801655032448800c,
  0x1f9cc000dc03754801467e53d40040211f44008c99af3c002a6ef5f0000c9914f800e408078d900857082940802ba5001a6881b00801723003ec88156080a05b0063d480243e5544001e080560b000398801616b1a4003c080001323a0e4803008010a50219e4803e0801039002f1880280803ad5008dd8805c08015490046d0800a08141d3000594808a750318001408005031437e0800a08041350021248030093db8b00003c8026080151725c3a0800431b67800060805e0700033c802a08030fd0007f880361a531400180fcf3c014c08003b300c314801c95904c00541086e4001251aa4001ce9339e401ce0802a8900f49883f602b9a4009c08004cf01ec848038080042501142c800a0bb9e000680801ac90b4cb08072160dec0052080f99d0004388050019f78004e0563840028941784001404b394002416cf640078,
  0x2acc0005003de200010069000000212ae2c004608009230102f08020092cb001e608082fd00b89c816208138c70009e0802e5377bc005407a7fc00783a455c002408003cb0800581003e9500201772ec008e08032a70006d88006082a2c5000d5c805c2ce2a4004608002690b1e888048081857b000e588006d24704000e0804faf02050080820847767000354801293a818001a7de6040088582774004a07a000005e30c81c029685580800dc080161b1ea620852e06b1fc000208009a9002e0080104370a0000c039eb800a8092926b000018805408341470000908020080037315fcd0800ac2b9440072d7bea8001e095296900000c802a0d82e8004a0f93a4007867842400220803f3d001140804a1d7b8c001208000350bb1988004080017501ff8080362f7b1c001a5294e00006086bc3b000064808a,
  0x39087000cc12f7380002080028d50ea9c8034629dfc005c44fdac003006d01c00c608004d512996880a00826ddf00007883fe08040a303f09480a208006c50582e880b40804fdb000740807c0800f433b3028800608012291432bc82220800f0b0088688050a2d3480016081770d0006fc8078080085d1635fc8026080022308002d70401f100120800fa70dc32480360886a0002e2db8a400e03f22cc00241b83a4001e8d46c00004161118003002fe68002a080346d004a04803007a90400feaf4728005e08005dbd5675c802a0eaa38007a21ad5c00060800b7b119dc8806a08000650f114c809c01bc9c020608000a7149e008096216df4040808e8b670000148022080028308005c900f48100060276b4002c216ea4005882b60c0008146a2c000cd09564002e2aecb800069301bc001e08000470532e0809602d084005a,
  0x80bc9900084c808008001bb077e1c801e0802395000bd8800c573f40003008000ef08004eb01fba10034107568007e08001df3df89c800205781801c0a17e58027e0788ec001e0805b0f023fc0839ca7ec88000a89c88c00240800f294a57c480241a03dc0006aeb3e8000202ce3c0058062a0c001e0bd3a800fe08009a900499c801c0ad79c00062f35080038080a4ef0001e8806a08020b900fb048090080059900c8ac822407dffc000c0865b5100005c805a02a3b0007839b540002408608e300002880040800dd52721908018044f400060080082702b80080ae1794fc00900800a750ea24c814c08002cf061a2c80400804ffd0008f480fe0804bcb00bcb0809408366d30000788096082494d0007bc82ba75d3a8000a08007137812548020080091d3e88ac800c13b88c006a080134f015fa880180802a6b0791888002089fb4008a110ce000e8,
  0x10000350d51d8801c08199630008108024080010f04039880f8081fc99001778831c5ce3e0001a080715900bd94849c53f0dc001e0805b87001de880080805bb100fff8804c3438f000180802c8700222080120885a7d00003c8078080048b00864c800208051f50003b8806034aab800ac0806b570035708026081bc7100050c804c8a05c4008a0801e4f065ef880120803e6501944c80320800035061c10801e02885c00160801eef006528802005f788004608001154a08d48042081784b000f78800803b558000608005fb1e4b1c805a0816c870000e88064081c50d0013e0809c16c218020cc1e830038808003011c98c083800567400004022458003e029f2c00a2122f4800161b25d4002c080151100286c805e08002513fc46880500800259054c88801e08a732900001c803a12dba8001801a6e8000608003770052bc800e080018504c25080b4053df80004723ae00006,
  0x808e6900941480f00800f0b0d6f1483980ba6ac003008022b700290c80a8290dec000a080079d038568800c0b0d9001020800bb90ecd24807a0ac34800940804255005730800820b24000fc080402100f84881184e400801ec080160f0027c08056080045d0c382c80420878eb9000070805a080187d035ccc800a08051c100d87880080f4648005a01f83400120819a6f0000a0800c0d1888000a080464500381c803821682400229ae600000c0803497001a58809c09015000e00b911005c20800463028a3480140800c5b009aac801e4555a8001e080102b00263c80160947a000360800679176454815808009071cb2ec80e80807af900747c802c08003351fc04c806c0802a65002f54800609834800400802b3f0009a8803e08005956c4c64810c53951400060801fd3006c18804a0dd78c001008009a30155ac80a2c17460003c08072710011588044080496902de20800c,
  0x437d4003661d82800a20dba4c012c01b29c001e1bbc0000cc5729a801120800c83005844803e0800c0b078b6883540213a0000a100009d022adc806c08000830202ec802a08009c715d860800602568c00326d96f0000608021a100336480102a90cc00021592c0033a0ad7e400180d85ac00320206d800340998d000f60bab940116080f971000218808207d8bc00cc01b9b4004e0e9e80002608086e90003648018080358d00046c801e08046090008a8800608087850008748018950edc00a69206400032091313700002c814a0213c8008208021e90023f481a60f47180148297ee8003e0274fc00180806db70022ac801c0801bd9018774804808013eb002b4480500f7414009008130c100405480b808014a1000bdc801a080a5530002508082c0564c001a08b3e8005a57dffc0064,
  0x7acb00300080362302d350800a08016af010e9c800e01d440012057d780002827aa1000300818aff0001b0800e080017f00b17480060802ff9001778800a1b2ebc005a0800f25551460805a080dfa3000ffc803e08003731062b08076080ce510002dc8054080998500162c8012088062d00007880360f653400600807d8d00047480120e7378003e02c3bc00280800ab501b9cc804a14bcd8000407464000600800067080011b059b81006c17fb68006e10c25c003c080128f004034807604c6080030094f383000018802c080010d026170800a08090530082bc804e080001f17bb00800e08003b30795c4804c08034f10079a4821008245c5000714820a0809f8f00052880ae4d118c00540211d402b8080051b0146dc8032082c7df000ac080180802665006d90807c0800f291d6d188012080191504734c800c080089f090c8480021c18e8001804caf800f00894b59000098804048c3d80002,
  0x38e16400320825d2f000a308064697c0800302a97f8008a0803a790131dc8030772fbc002c0800b475e41bc806a08000b5027888805a04f7ac001a5bff600010080529d00dd4081400364c0026a97e4cc00220800f4f5bb4f8816a0801307001e94800a080341b0408c08036080060d2c79fc80320805413008630802a6fc7dc00220800ef91f14d88018198b28001a0802b8d00059c80d8080009d01778c83a202710001387a42b0001c0b5068006e30d144006468a894027008009e301491c804408012290d35ac80300801d23005f148022080101f0013688012080480700a46480500803c1700124c80940883bf900003c803008015c10345cc8014081741d00013c800a1b2520000e08006b90d3064805a0bccb00030083df49000190805408062dd0004b8812a0af32c003c08013bb01353c800c216a2c007e0803edb006b58802c03afd000b47b7978045c,
  0x800239a90b7880122e227c002c08b93cb0000948174080e9950002b48216080552b003de880d803d1d8000408005cb004bc080841aa018006608003d7080694804216eaf800323e3b9c00d6040d8800ba080001f1e2a9c80d4081d4af00035c80361b4550000a08016390dc4648026d919b000160ce1cc0024080069d6adb14802c0826f210009f48004080258d010fec811077e4e4022808006410028fc80240455fc000a059670000c050d48008408025bd014d908326080340100091c80600b1b3c00100501cc005c01cf54007e080077900533081a408004a3102b4880401a3028002408005db24bac0800c08a47f5000078800c08b8675000030802402e9f8002a0820dc5000474802a02b860004e080008971190c824208000e501868081080800463080059500953100fa0805633021eac8002d9fd18002808006414ace38801ad0bd1c00220800059199cb0801e,
  0x447d60001e019e7c002451968c009009f14c0070080399b0012fc8032080b07b000398801e8f03cc000431646400320a18d61000010803008006bb05bdf0806601a6a4006c0398ec000a08020e3008418811a08280b7000ccc81e60800151a3f18880f00d39c8026a04ce24026408007db1dfa24801401ca0c003c080021d00733c8058080524300624c811c09747a500001c8042807dd000180800565011b00801c0805fc50005288032082355b0003d4803c080061712f32c80340800cb503d41c80aa0806449001b70806c8e3f2800160801f0d00582c801a080b947000598803608009ef003844803408002a501203c8014b991a400f0080061100b704800401ed7401c208002dd080034700c691000c50fd480072bcaf6c00380803ff1055a8c801e080023b042838802aa0ada400ac8434bc0024080007f08f82c80d2080097102dc30802a3ef43c006e088960010c,
  0x84670f0001dc80040235a4003e08163250010408072400f1c005a0805e0d007948804008008dd09b448801e402f8401b007d85c004accfd88007e3cd91c00280802a65044994804a0813753000748815a019f1405041bb9dc0254080042d01958c800c04d44c0016b7b31000544ed9380092080a6df000184803608024cd0102c8800a03ede40014080006d026344803c03883c00060808909001408803a080b8190032348038080588d0015c480341638fc003e089ed00028763ce00006080183b009264801825ab740020080165503f88c800a080074f1db710800e08019b1000f448070813a440140080004705196480b2080061f3a7070852e08000fb080017b01535500080803c71000f3480a60801369010998802c080b70d002920803a8d4a64001208154d30002e8807e0838dcb0000cc804a08003cb00dd7880660800ae50179e48012080b28b001088809608005b3003694801e,
  0x8006b9007d48803c482bd00030bb79300012080044f009f7480120801c2d02268880400813c0f0022c88102086bfd700012c80f208005ab591b8085b008029d50568e08014082889b0003c880c408006110800647002eb100608add1000180800d2b032b808014167bd8007e080013306953c801c080032b008dfc807e1b8ec80026080096b015ae48066096489100001080900243d0004209cdcc00422e9f28005a062fd40034064c14001e699ff000420292bc00140b922400341a4b7c001808056710005c48006649ec0001e3dbd8c0014045664001e080007103d720805808013d504bed0806e080006d055a5c805a0ab7a0019c06d308062408000d3080017b137fa101980805789018e7080080807d330018a0804008070870053a080080806403017a70801c509fb8002a080e34d00189c8066080113900b7d8805008015b5176a68800608022ed0062a48016049020000e,
  0x8059170006cc805408b789300002480361a905803bc1000017132010847208001b7080028702b02d004e080089bd0647080020231dc007608033730088e0809008000d301a10080560802dd3003afc8028d746b40032352d20000c7c892800280429180050080983b00f748805a31ff04006c10c5d40004081378d00105c806074429400a8968de400020855ef7000050801208d05e900002c806a0641e8000e0800a3901cb44802a0800829d24948801e250cc4001c08010f105cc7c803208004692648b0801008000c197a250801a08065ad0006f480ac080078d002eec86ce0801a23006118804c08017cb0a0f50801208244bd0003e48048081a9ed00012c80d208000c108000fb0225d901080e7b88004a0803edb000544804208011c3003190800a080025970752c809c0812b7b0001a4802008568450000a4801008003fb0deccc80140800d4f05281c8054080092f0024bc80121e50f0000412ded8000808025e1000ce88048,
  0x8015410128d4850a08000e961c000802808128cf003f908062081bef30008fc8052080a033002568803c08005db9cbb508038089c24b000020802a08001f71804ac803a08148df0037f8805408514510000308012081594d00012c80d41a667401960800851002b0880020800edb004c048004080148d000d2c801a0ed5a8003c082e1230001408022040224002c22db24005a704a70000a17eaac000c0277a40018081dd61000264804a0800053080009d334c01004608523bd0000fc80eaa50de0060c08164a10007088008080065308c7c880480240680066080098900d43c80060802b7b001eb080182c87e00024080bfb90025d88034d40df0026c0221c8002a08009f50bfe7c80601d7e540006023d08000a6c74f40026080032906960880100800ac15a7a28801a03326c0012147860002838d21000441310c800227162d4003608149530001f880a45f2630003a,
  0x272dc01885e21fc00040800f0d0342fc801a082ede9000218800a5cf0ac00140800a7b4d19d4802e088680007a07899400d2080004910760881aa2a8e0401e00805eaf0170e4800cad122c000492c22c0038056914003408025070073d4809e08001b1024860813008001cd00e1c0809e54cd040010179f4c00ae033138002064ac18001028a8980198080d9ff000b88803c082952b00018081fe081544f00017481321f0f200012080026505f5bc8002080069d0057c8801c0801a93001140800c080d7a1000d3880420e9afc0014080201b003944802a0800cb5077bd880de0d9c84001c08000e308000ef025df50008502c24003c02119c008a0800c6d033f0880dc361920003870a690013008041f300057082840801bd71b5d68804e081a07b00008c801869f7b4000a0821eb9000228801a10dc2c000c41086400ee08000b308005cf02058100b6,
  0x1a6a0c00180802f2700060c801a08003fb148d60806008368630000a081c6447b4c026a08019b505838081e6161d840002080431f0009b0801808001a310aa8080540808bbb004b0880d60893b4500008480442089c402560477780068080015d2d0178800a18e67c001a08005d502d1a080049a2738002a080184314d12c802c372a0c00180801e3d1038dc808808016bd0171b480963a9a4000844d2b7800806858380004080a057000510803e2d3464012a13b7e0002a0836ea1000054808a08002bd6be0c880d2080f18d0058a4817c08033cb04505c8184080008b041fdc800e0807ce500030880304e76a8002e286614001a082f9e7000448805e0800b2302730c80d45f0f1402da2cc130025a783f74008413ca4400243db2740018029fe4003a08007db0025c8802a080018d080029500bfad003c5474940018082f37100048c804208041350019f88012,
  0x376a00000c6d1b48004608375890001ec8012055308001a0808353007f3c8054b9fa44005252e0d800260801079002464805809702c001402033c01ec172994001008015290038dc807e3f6a2000060802a970142bc803c1cc7940072353a78009c08006fd2fdf008036206424007801fbcc000e0801e0b001058800c08073f3000370801621bb2c008a368490006c19fb78004815b32800840633c00030028aa000541d6f8800601ba698002c08004270068e0801201d5e400241dfc2400642d9fcc001a0835e2500005880c6096977100002c8046033ba0001208006650180248078080707500684c8032c2d3c800520801dd700537c80c6108ee8012256703400d6080055d0031f880240800565002940803008078950086a0801a082332d000b2480122940b800460803f7900b6dc80fc,
  0x315b4007a080321d00d808801c0822600008170750005a0777f40004080336700299480180217ec000c0837fc00a40803b7101627c801208077a700812080a80dea30008e4a86bc0044080262702c7048210023a2c020a0805bf1019f2884260f557c0028080568900cc6c80200802a0101cc0480220d693800201ae2f8006442aef0004808227110003008024080029301e1f8800c080074f006ae0807205ce74006e048ce00030080063d007e80802a0805363007384800403b184005c0803eff000c94806408002410140dc800e080078b787df8800428998000060346bc003608029ed00292880ae080134302df848060019fbc00a4081c8c0016082dc190000d880060800a7501962c802c08015cd000a1c811e08005cb015c4880da08241cf000af48564088e340004a0dd84003c080011b080026b00d79500060800c770029d0803808739cd0000208030,
  0x8004bd02e2b480aa080004f08000bf7b73010172d4a21c00960800bb70210f0800c080035b38ee18803c0340e0003608003fd06d1f4807408004cd00358c8042a117d800acd8909000427d493c00b60800059031c4080180800139037ed0823807cfe0019201a844025804ad3c0056a2f3a0001e093814004e0fb378004608002c502cebc805c41440c003408039a701d97c8074080310300b23c80a0068f1c004a12a360001219dda4008a0b3c480004927d20005a0800f5928136480d40803745000524810e0803cb500146881083c47d8000416ad9002a853fe4001b408017b30098b8800c080001f30b4c0800e080669b01111c805419db7c01360800281005a3081b2080d3a5002f84801c6d4a0c0020082d56300037480840800943003b5c80223ddfb8002a7a448c001e08001fd01c63880182e7b0800081b8dc80046,
  0x27070800260801db702689c81680800f67011fcc80dec069b0012602ca1c00480800101031d6c80e807b54c056682d518004e1e0ff4004c0a0e3c000e08005bf075a188024877520002a139f0c00760800209c2e860800c0800b4700994880140280a000045344f800300e22d8002471b5f0002a0805dad014d0c80140804faf0118dc8030788e540022080051b11c2b0830808086d70008808010078720007eb10ef4008a080c2030014708066080019118e28c800e08008410da1b88046086d8d70000fc800e080ba410021408054549d48008299012c00bc05323c00300844621000184803607b130052801f7800070c6ada0001a01e33400360800577031700801804e370002a0800b5d04da1c801e080050b00e74080463f393c0072080161300261080385410a0002204b024006008186b30008ac8084,
  0x5f60cc00660805d3d0008f8801c080013d0800407019051000c080d04b006198802408057e5000cf080360808d41001bfc803205380001de080022d05b28480620801c3d00188080f408425290004f8806e037ebc013c19cd04018001e24c001a08e36d700001081500800f6b0037d08028d06e60012c08003a9186a08807411c420000a0808a0b010af4801408022bd002f6c804e0800e8f0c864882040802ba5001000807e02ea2c001c080486b02a6cc801e086b153000030802a080fabd0007bc8030080082110bfb48002080cbdd002f08800a08007091dc5a4828a0801a691224b0840801a7e000825a0bac00260869f17000050803608005990292dc805845b9ac000c503d24001201bf48001e56b62c00302586cc00120425280036c2cc04003808000b303a414808e8532c000a4111e48001008003f108004ff004a89003c08008cb00d7a0807808004eb004bf0805004ca900004,
  0x8000c102eb00800601f6d4002603ffc80010080029501924880685f47880006080025701663c80222597b8003e278dac005e08028d50030f0805008001e7029710800c080041b012868807208032b30016b4801e080d4e7000ec8807c4f69e0007a0801fd3004bdc805a0801723072f38800c0695e0002e111a14000c0802bfd0074f4800e0296f000f008007cf00a0308036080046300ae2c81b007ce5c00640259a4008c08195010000dc802a080decd00013080c00800c11987f708064030a0800180421c8003605712c006ccd7f1c003608002dd060858801801b9a800fc08000a7023460807a0801085160c3c81d40247fc03220818ffd00060082181d8ff00016085320100003c80c22415e0002408007b5003958801e39119c005a13dff80016080a49b000204800c085db2f00006c80060803e2902848880125b3b840006193128001a,
  0x8020650f57f8834603f77402660803b23001570802a084484002e1f9320003608000ad0b445c8008080393d0007ac803403f12c0078081c6210000fc8014082b60d000b24806a080a11b0013b0802628e1cc003c08c8dc002e080808f009e10800e338a640070089c4310000b48002080096b02423080240801e4d0128d8805a45055c0106080128f0054d8809e16d47c00bed3887000f20800209080022d016ea5040e046f900246080017f09de04800c372f140046223e0000480801f1b045a508006229a34003c08036bb0097a480180800071188c64804e0801c8b008b20800c08017f509dd58802c08015cd2d75108088080059304f620804ec91b9c001a0954a7b000010802408023f30b04688030152038001e0663ac000c081cb230013dc8060080044f00931c800a080001308000974f38010018081151900051080180898375000060825e0800dc915054c81140800647045c54850448719401da,
  0x940e00002afd3cc002808012af001eb4807a833fc8003a08016191c4e2c801e08006650a2468804e0801bd100b88c802c05842400b2d060b0004a08001250435ac80c6489d7000101f6110002a0fb4b400ae08033a10029a080780826ba9000270801a097234002a98def8000c0e2990001c39c1f8005003c6080226080151f0ac68c812c04f314013214ed70049208d924002a08012c10043f8800208023631227ac802ad6ece000301bf4c000240805f3b0018b8801e0a2cd4001649fa7000320813ddd0015f480540805b67015344804c641ff401ac080ad4500046c80a008a07d100002480020800ad9153fb080120811b2d00068c803c0ae6bc006a01faa00014020fc8022c02562000120810dc50017048014520aa40006080030515a178809c3579b000285451000018b9f0700074,
  0x418e3c02ea03877000040870d4500010880600801bd9000d98806c0800b89010cb080d85b3c80001408031ed0299d8801005a52800141fbdf000eaa1eccc0060c467ec004608005db002fd08090080016f08001b10253b1000e0692240004080015d0bca3c8014199064003a0800049080013917a9310068081de9f00034080460806e9500180c802408000bf03ac1480d20801a7b00106880200b408803660801b250008b4818c08037f30041cc809c3b5e74036495ac0c00120322800026157a54002a3f9da000ae022c9400060b3ee8000408000d308002f501a7f100180807c00014a54348005e08007db0025d4800c083d6c004208000b509d4408054034b78003008000b32ef758809c66a980001e0825f1f000b1c801a080d100006080dea700328c8078080064d7c2c3486a80805c330007dc80a008000fb080029301260d002c01e844001808002570b3c74802e,
  0x802fdd003c0c80420800463009ba0803c100000708000fb836c8901e8d611c801c808046d301a34881da03187400240802c9f013aa4801c08003cb0a28c4804e063fd8008a09605dd00000c800c038a54008a4c29d8000e59fce400c0080259d000a0c802e0800b11083400800c08007276e2368808008005ad03afe880580801349002f28800e080062b00b794803a2de08800540800cf726eb0080060801f9d002364802a14f220002a08000e308001250158f500600800c7702925c803c080003b080008b060b1d4012177330007e0806b9f00bb8c802657d748002e3c5124007e1ea350040e08007c90077f48116080092308d42880460806f1100030c802a0801fbb006b88803e082090b00064c80d6080050b003f00805408000710227e88014080413502bc10801213c504005a080042d0800529004a390018063e3800d23ff53c009408003fb006294802406105c000c083bc0b00003c803e16778001140801d89182848815a,
  0x6327c000e080c5750006588006362d740012290a8800220801bbf01b714800ca46ae4007209920950000188218080b61b0078b883fa04f2fc00503e98840028aef39c0038080132d0825bc802a17b060000a083df2500003c805c08127fd000524805a058ea002041d3038000a084f22f00024c80f2080029308006f100c261000a09e37c000ece76d0000a082161d000bac801208000e506d63880061d8cd400840801813006234805a080006d0800089063e710030080614b001fb0805008020ab004190847401995800600803275000aa8800a80acfc00ea08107e7000ea0804a321b5402f40871c0b0000448022080048b434fa0801e7f60140020020524006a0800de71268d0800e0b7c2f5000004809014f134002808026dd028614801e495b5800603201780006080052f0be4c4805a0820ce1000078800e08002bd00a4b48010080149f0e1474803c08000e321b4848018,
  0x800d8b1a770880b408000b3348570800e043ed400d668b2180020053ed8004e4d6114000699b020000605fbfc00720c46f000062a937c0082080263b0643e0809e08077c5001384814808000650690b4801208006d90558f0838008002699830b08088080953500456080080800083080048b01d451004c0800b2d0073688062082529b0006dc802a0807beb005ce0801208001cd00dbbc80060808a5b0009708006080074b01562c801c6c9c6c00749666ac0010467c34003602c38800a40a2bf8b00001081fc08000bf08004cd032899006e0801fb501b3dc804608008c30089d0802a0800e1d00bf4c80307ed86c0032080033b203a288090080316d05616880605970b80040023f5800542dae30003808000bf033340806a4f6b5403fe2c845000d008083530004b0804406e518000c08018710025d0803a24f96c000c3000003cb1254803e080bf3300170880340801b6b083940807e,
  0x689b78012a0815ac00bc0816171000104804014de040056514f00001c08187ab0000d8804a080a81d0002b4800c7252ac00040808e1f002ff4803e0800dc700962880b822573800125f1c540032045220002e08017bf0e95bc80200282bc00b2d66620000208000df08000e92b9f95006c0ad554003c0810f690044e480600800c9d60ec0c803c0d4dbc007808027770018ac807216e14000100800c770185a0800808001512383d080c00801837004fd0803c884ff8016c0800b2303dd40824e235c84007ec7a4680004080015d08001851448a100200829cf5000320802208213f100006c800e033200002a0803e110004c480ae080c3bf00143080be0800ec3001b9c836c01ded4000e080028100a7608006081b74b00157c8046080a3e50017e8805a0524f4000c9130a4007404af3c004201a290012a0800e751117bc802608014710124d0814268697c011a,
  0x808ca700cb70802c0805d41005e7880580300a800120527c4007a082c5310008b0843e0802267000b44800a0800aab029ee0804a3d2f7c002808012b300609c801216f1e800aa080049d018254804e08063e9003c6880280803aa501dd4880200837fbd0005788022080018d0800527010a4d004e0ee57800980807577003ff8801008000adb553d8804808016f9000fa8800c080833f011b80803c3b1378003208077e1000f04801e0800a7f022d98800401e720002408016e500e92880f615faa402de081f62500025081aa08e2f2d000064819059fb8c013a080cb71000418803a0896bff000024801a081e0530002e0811e83f0ac002c02decc003c918044002808002cf0ade2c806e01eef8000608fb04011408002393583c4802208123190037b08036080085d002b74803e7d29b80004080013d0231c080140803c430116a880764296e400785108040174956c7c040208317750000f0802c,
  0x80199300198c80c00804831000ef480300800d1f0031ec804409b47c033aab09c0001a074edc0054167c840004080a1c50004a4801802ceec0006d8f5a0003267309401aa0725c80028080134305fce880e60800cf7046d1480040800e2f005c34805008001bb0529ac80ac1af2d40002d4e958008a0802f51002044801284bb900130046a100102275b8c022826cb1400d2080c56f0002e8801a082841d0000748066a2bbd8002203f8c40042044250022a02db0c00a0083371500006c81be080018502c920801c08002690466c880020803bff000b54805e18e418001403d4c000360800e35060704800a05d9c0001e0803a27029c6480c80295dc002852a4fc002a02f0d0002c0801307026d288018877408008401f7c000e4080c8dd002d988006038bc4007227f2f802643477400118,
  0x8002e75ff85081d0818e7003d02c883000500805323003470802402feb8000c01aed000d02bfe30035a067f44009c081c645001bb480260f4f480012094d72700001480669cb188004e0800251879b148018080017508001d303d175003a0801db703eda8801e119c1c001a8befb800042e1e50002a08200b30000cc800e134aa0004007ef6000620800de70038a48076093b2ab000030806e0801d871644f4803c069ac4007e08eec570000208018aae4b0004815eaa0002815a9500012080410900186c80b4046b24005452d004021e0814cc90018a0804e080205f1213848138081c5e90011ec84200222a4000403255c006097cc1400265a0080000402623800320823f1d0000ac80cad94e80001e08088cf00af2c8038080c7e1006dc48004028d64000e0800a850803308010059070000eb5a05c00ac,
  0x56eed8003c08001a5080020902cf110020068db0000a080023300ec1c808a08018c1267348800e080100300188c8210080164502c00c80066b8ac005461a0c6c0040180ce40030080152b01b15c802a0800241080068300db01006608006d916fb6c80b4080006b14f09480260ddc80001615119400560659c800340800a9309f6c080320806e290030ec803a0800de50057a8801e08034910004ec809005f004001a08fb861000028806408003551c6bf080307009b0001805d180002645f22c0004081895f00075c800808029110211b48046085cb0003e0800b9b0020fc8018034474006608086ef00dc78800a080004f2e5b9481083b37b400360482b8016404e8c0022c0800191019398803c080015d022290808408000ad09dd888006087e8f500014480360b65b000740800f4d00215880341546e0002c75318800605e29280004080001f19bf00802c123188004c,
  0x1d6b080050585f08000c0833193000050801c080029500cca880325fed8c00d8050ca400420801e2f0015e0803a89bbcc00b032cb5400764f6260002001e8e003c0080009709fbe080a806f970004208005f30060c481180811f51002a2480480800083080025f06c1ed001e080071f7cd0d080480800841854dc08002086ec4008808005bf00434480020800be90056f880240801795005660800a105eac003e1d3530004008cfc4100003080da080625f000bb480520801147001908828403b5f000103550b0006008001cd024090804e079e6c0068699d3c022e0205a80058080011b01ea38807a0c0044030c0800805006cac80360804bdf0066e08042081f9e50002bc80280516e4002a621d6800d41805f0002208002a50a2a8c805408039bf00dc44803c49e81c001e080010d09f9f0800c28f2d80008080006b1b3c288034080092f00ca20809c,
  0x8001334a112c8216080098f0282788276081eadb00024c813a0273e802f2080033769755480d2131e80002608006fb0079f48012637930002808000bf0800853015841000208000290638bc8040080c7a500144c8012080b2490003d880261513dc007808006f1002fbc8066198b9000dc03166800320801ab9001bac800a117ae00020085a2a70000e080220807e2b00048c802001f25c010c02aeac025403080c00785b5ca40030035c44008a87f7a8003425839000420817c5d00009c801e14e7d000b608003b3007c4c8016517fc800060803857006b048002080a7950007a8811808011ef107868803e100008b059c5c80820c5b0801ca1fe2e4005208135c5000cc080ec5a19b800e220f874014012c0a401ea7405b0023a148b6c00120202980050ab2218003a08001b100f7bc8054c60e34004a05feb800a0,
  0x8023e30f723c801a0800239019090807c89ce38002682a80c017a1e5e780034042630004405d488002213b9b4006025abbc005a08017ff0014108018083675700006080240802f41013278802008005bf08007c9002a09003a0800de5007554801ac0c110001c08033cb000fa88026b2465c001c136eb4006003173400240800295007314801213a8380014080c4610026e0801e0801bbf02acdc800c2dbcfc008208274a500007880f2080008b0458b4809c08002d700955c80b801973402f40879373000054811008e2ad70000148004a8ab5400082bf6b400c008101ed00032c81620800151047ff8816e0800aed00a0948076087387300003080084dddc00018119f5000a6080056500954c803608001a50148688060083273b000168804ab0c7c4003602dce8002a688d3c00124115200024077ac8000a08025bd05a18c808a08bf4d3000030804e,
  0x8000b544bcb0802c0c5a38000a6a634400207f45cc003a01c5f0002c06edc8005a080038f631aa4802e84e3b8005013f4680010080013912316880621b4f94005208319af000060806008005ab0187e080e408000836c77e88162086800300006c83a808099c7003f6c823a093d303000030806803130000342b8288001a0800a993cbc0c800c081da5f00007c803c080b28100016c8030047b9400760801549003ac880cc0518d0006c0ffe88003c4c5360003e0800f4324c7cc8064080373f0040a48002080476f019508806c0813163000880802a040f94001008039290004ec80680859e630001848006134e3000280800cb501266080260800be906334c80ea0800737052b40801008000b5369420801a0812c77001afc8010040c2c00aa08006a30185388028080032b237468801e0814f9500065480e065907402c408005a7042d9482da08098510038108134758ed80052,
  0xc3eb80002121c9c006a0906000036d239cc0054cfd5fc00366c468000380803ae50006d080d6080c6eb00039c803008018a700783c806e0808e250085e8804608001b13351e4805408018fd0027fc805408001fd00f0cc808409b7e40054341f9401820844b801d80c24a802e40dc6a0001008000c53fbd00805608000e9080015b085f95001c0800dab0822b482720823693000128811a1685b4000a0ab9f0003201ed84004003ffb4003608003290075608032943f34000602fe30000a080358f00051c8008086f6eb0000c4801e0800607004690806402e368002a6f3f0c00300800dfd52eb7c808066736c00a008960ef0000b481040800e090fef74840e373ab0034808009251ade60803c633f68005208000c7022074806c082021b0003548086081e769000220804e02ab0c000ac5c3d00012080793f0014ac8018080026587ed9c8066,
  0x805585006bd080e4080003d39a7b8850aa86924003808002e31a22a480280806ac101cbb4804a0854bdb000080805a08005a7006a9480240eb1fc00420800061171b00803c03edc8005a9154c4004e0399080034080033508004cd013471003c08004fd0062e8801808005cf4348988006080089f0021fc80320800455007dc8800c08bd20001008003d7155e80800c080411100304880c2080570100159480400816b1f000ef4812804b6c4000a08002c500c9008056083260f0001cc8072080091dc4709080600835cf30001908094057048004a671c2404b0140d6402d60818c01000cb880460fa944000e0fb0c0003a2198dc00b408fb23d00003c8030080004953112c800c0802a550387fc802a08005ad07114880620819c2500008c800a08075a1000b40803e0800de700a3cc8016305808003208029d701613c804c080eb63006234800808067c1001f84802a08bf88000a72e034002a0800107080025900fd51003c,
  0x8001bb0293c0806c081551b000c8880ac08000a30185d08470115df000be0879fdf00012c8002059750006a0571ec00c2080092b010bc880780804705000c9882040408e0000a0807f430049ec800608afd650000c08008080137b0b651080589f8580005a0800581508df4801eb27550003208ed3c00ae080011b01403080183e3ce0002208478eb0002dc801a08003ad53d3b88022080080f0150b48048191c7c004e08003b900c88880bc080074b2227c0801213a5b4025c021b0404ac7b8eac0054174bcc0012080005340a240803646705c0058080204d000804801a081ff1b001030806408045e30024d8800208d3381000014802a0800b7b0016f0800c080bff300069880400533e80020081bee70001188034080770300b61080300824f89000870811c050f1800460807e3501053c80125617f800321c82e4001e95d578001c089ce710000f0804e08004b126abdc8192,
  0x8000a3080033b045e01043208091c900cf7c805204e7c8005a0430440008149644000408005ab2a25d4806011b31400c008016d905b7ac80143ed6f400120801349011de080340800511080079d0038b900c840ce280058082403d00013880061d09dc0026080a0b5000220802a080d2a30003f48004083406300042c80200800a1f11218c801208000b528cba0806a081047b00036c8026c70ac0042a031f8c004a02cbb8002808447f10000d881200800617004a88806e0802af100553c805e080012500e91080e40686e800d408003cb080050900a24100060800a490265fc80dc0809cf1000834812208174f7001a68804608000ef019e9c806866c20c009408006830a1afc802603a0e8001c08079d50088b0806605939400688b0d24000a080028d03be808054081495f0003d8800c0833f890003c0805c0ad0d8008a80a30400fa080006b32730080c0080044f22ea808002083d33f00004c80040800abd0d9344801a,
  0x1315d800160800599080087100381d003623a60000740802f27000bd8804230f7dc00843876f40034080146b0025148062027fa0000a3d43dc01389ec28c002c4e37c40090080135d0ce5fc805201e5400008080dd35006af080a80804679001d608028c410d001a40e8ff8001245240c000ea5b7b8003008034d304b7a880b4081da4d00064080b20800e270a6fec826c06c62c023a023cb002d053bf90001608017ff00434480020879591000040806a080036d005214804a08019c7014e7880fc082d323000620802840b63000120a848c0032b6051800581c7118000c045fc00006d0082400360800b110260b88032bd2a74004c080093500321c807e08047b100435080120459cc005c0802add00633480101921d4004abfe24000f4083461f000138801a081771100273482860800653973218808408001af0142508188,
  0x12069800540824d6d0001d0802408126190015c8803608012732419ac8012080017501af68806664d644001e637b10001088ab50008c08393e900018880d81027180316040e24004408002ab00c89c8082080009708000c58f3371006c0801517086ad880180800af3ae5d48802408007452a59408012cda544003e08001c11de520803c214b9800580231d800180c89b8001e081ae9d000114807a0816f9f00036880540800bb9004370840c056a7800cc080343700084080202ab4800016080045501431c80560653a80028080154100f408801a0806ca10138d480120802665003500800c0800167071708803601cdfc00420a6d08007207d60c00f40802abb009324822217c1d8003c08003fd04221081a016ddb0002208005ad003864805406ecac003e083006d0003088010080044307366880da0801b6b039fd4802a0800397398aa0800408001c90193f8801a08000ad080082101bc4d0066,
  0xc7398006095269800180803f670457c880080800b1b162538800c080a70f000170803a080011b08001af012355000e04e6a0001c0819dab0001c8805a08043a500fd2c80c80803121002194800601d968002408011a7008b908030080049d00b0f0805a0dc27c002a087e2d50000688054137c800028d34bb000020800c0707a47c8028081a4530022ec807a080569b001898853208030ef08bee480140805cc01365c22f001a408ac3930000a88168053bf8007e08001c90256bc803e08021af0114e0809071fb4000220800161080068300bc4d0074080c047001e1c80185443e4002e136f38000e7a9d8c002e08014450b03708008081546d001c00803a05a12c01ce08002410122d0801a1ada1c00280802d070367ec802a082afb300016882d0080006b0660a881040802987077650801e081c20b0002bc800a08013871710608050085ea5f000280806c715a18004009970b3000018801e06d314001a,
  0x800167048d88807808004e10f2248801205a974008e31add800a801bfa800300897a800321d693c002e080ee810002e8806c038bb000840801459006c788014086f1ff00002080060846ce70001048016080547100103882240800f250213e082ee082421d00008c806c0806f610070cc8022080690b002da881ca0daf0c001c0803659010dac806005a6fc0026080b587000b30808a0d017400dc08000b30800593040165005408003ad00c144807e0800ab515e460818008010b101b060800e0e6e1c002401fabc00300801ce1000df480281a988c0006080009d59b200804a6c178c00ba2c2fa8001e0802ba903badc805408015170011fc80065f5018002e8ecee4001e08025b1001cb08044080015b0138e880b202a2c403ea08f71f9000030817461d86802b82b171800140801b230061d0800c081a915001d188042080d45f001364808e0800cf700afc881167fb76c0022,
  0x80057700592480a808020110c0d2482fa080035909b32080040801981119868839808000616dc0a8800a071d24003608003c700dd28805a093d3a700000c803e0800cbb490fe8803008002d7009c2880465b17cc0006080153d003900802c402c3800100800ec300de78800609e19c008c0802ab905e8448034080004f080028d086065001a9626f80052080033d04cdc4808a0801e01005b50807208b9c45000024801e08063d9001110801a08618a300023c802a0806380090080023300bd588088192cd800900800191021bb8803c4505a000120804e67001764806608013f300d0b0801808001b74aa180803cd03a88002a08012c1002c4c800e0802eb70038a8802e080131909cb948080089375500004c8004080016f16fd7c807837ebf401280802a6b002ad481aa080100f0059e0810002a4e000260428e4000602108800360f0fbc046c13a13c001244d4e0000e080364d00103480160874f0f0000488008,
  0x805fd500d17481b07b413c00ac02cc94001a08002ef08009230050f10064080035f00e9e880a20311c4016e02e4b8002c088f5d30000708028080a32b0004e0804e280cbc0014c5c36c00d208020c500179880e8a132380038188f68002e140d3c018c080d23b000ec4823a1673d000321883b4001e3f56b00030080800b00aab08010080107300d350806208003e506224c804808044d7002b9c801e081181f0032e0804c080009d0836588066043f1400060800b7b45ad708018080007f080057705040100b6080097702852c842a0802bbd00564080360803db502de9480260800f07314df880d8a90c580186191b3c001608022730a24e080200c0aa0001c30f3180054104880008c080244d0289e880060bcad4003c5dcdac0034080b17f0002ac805a4744f8003c6653d000480804a87008f40805608000970800199017aad00460824ead0001688008085c6b7000038802a,
  0x8aaa14008a037eb000220805e0d027174803008009772ebad4800cd2509400080b8867b00000480b408004ff01ca748066080094d0080f080400c5f100018080093500c9c080800814b330017c0801608016bd000b1c8060083bfdb0002048110030d5403b807d04c0024080a7950007d4800c088b6c000c0801ac900318c801a9c822800a0070de8001e171d74028e072780005608269410001ac801e0b5d1800520801af3052a94805406ef9401080865fc50000cc804a02d8d800300914a5d000028808208038990010a4802c080021d02d14c80100800cc7016134800e6fe8f000540790880024080127305bc40801c4fb0d8010a08035d50004b482e6080030105db88812c1522500008081282d0001c0800c080098f010c48805a0804d1b00dbec8018080049d0a7e24810c040884005608001670f5180804854f7900084b0a2f8001008033410127f880b6,
  0x541b840062080181d0e40c8801e08001f79dff84803008008830161fc8016078e70001201c854006c0d8ad400140802c41003d9c8072603298000617cdf4004008023350ab6fc803e6332e000fa710dfc00380a4a740004080db1700285c808c08001d300c95c804c08010930119f483140802b4f00dc24804008acfc049e057f6001280812b9900109080ae01a8cc004223f2d0003453b69800062a3f9c000c08004c101e3fc800c1727dc001a08030d70008c88006080d099000484804608001850800283060e41001a08016db04f894800c08134510006bc804c0800251029214802a6c3c480014161de0005808025930615f0800c08228830011588008185ca8000a0808e7900b33480ce24aa780036080496d00232c80be080a10b0061b0829008070630002b0805e0802cad004ee480860b9bd804f6083187f00006c8044080cfb3007f6c801e08019970285c8802a,
  0x8020c300d9a8802808001bb01f068808c080b6ed001220800c0841425000058831808006ad00299880f408005f3013a70804a0800c2f00461c805808001370112ec801408003d107b7648040d77b7c001e1829e800120929c8900000c80621889e00280080010d11526083489788d00012080920300018c80a4085ea8f000034800a618990000c0412c8000e08000a7080023b031fdd002a180000da0f7088004d3cf80002c01f5c8000c112d300072080fb470001ac8114922f0c005e149208008a08000ef08003e5051a15000604c0c8001e043d94002c0800a7b001aec80840800b2d001d54803c4df53400d2080064d1789908058080010f23ebc080200800dab0092808148080040919f71082f002b91004a46e234800d808001bb7130f8801e084ef3500010c800a08024d9002568806808003d10079a8802808078d30003a8804851f19800180808a79012a088096039414002a08007d30d84c88036,
  0x80594d000a648004100009d34b51c8008080e54b000f7c80a208fad59000010800a08eb9c000e08011ab0017e0806a080b2fd0020f481b8039fec008208001cf08002a1014d19034408001c17ab75080a20805deb02078c80b208222d300007880683fd0a800820e13e4036003435c00862b9c1800280803cf10014b8802675781c003401d604001402a164001e022d20001c08000f10cd848802c082505b000130805e0ff72c00320801d7b002a50800408219130000a8809607101c001e08026ef08c040800c080399b00175880420874e5100012c81b008010a3002acc80c608003132bba388026429cd400cc080b6ef000554802e08a336f0000a8803808038e105fa9880b406b020000608049ab00832c80767db30801a60802573002774812601a83002ca02113c0072080da3f000658800a08907c001e0800443ab1398801e08368ab00044480068f9e8000241811880038,
  0x802a8b00b51880280802b8d029a18802a080016f0a0644802008003b9080061100a8ed004c080095500783c82d208070c701874880f60583fc02c20418c8009c0800e7506fae08012080f1fd00066c802a0800eef08068880200803571003f388042063eb40072263b000030080458f00136080300802b6f000ac0807008077d50001e08090080358d000540800608001610ab324800c6699240008023a8c0016255ba0004e080a5970001a4802a08007eba3bff080960804255001f1480f208413e10000e0816804ac3000220800883003bdc80240688140026081e287000388801c08009e3021c0080660803edb007d7c81c4080024110ba2481c008000b3015e1c8300069a1400b67973c0007805689000160801bd70415bc803c134cac002408067df0030fc802006076c0042080f06b0030e0802801d0700020080006108000a3a58ed10034031de80042080473900642c8006080029389a078802408004d52179b08032,
  0x800b990b4874803004595c001201b868004c0800133029730803608002570765cc80063ca188003c4b0fc0004a6fd9b4004c0878a9d00006c801208057c5008e508024080258d060588802c02ed500046080048b149694809e611368001c0800fb3385350800e2b862c004c50ed640014080320902dfec801016c73400240800083080014b0b14a500126c5f8800240800a2108a8a08008080a24d00259082aa080025103f45c81da0801feb0007388018080127900934880243a58d000f003531000360800425d8d11c81640804b7700118c811204b13800440800a490037f0800c080d3fd00153880d208000ef013f7c80580cde24015c38fbec00fc0a98e4002c030e3c0006062570001204f2ac001861e29c006a797ec80002082035d00051480b20801b2504224082301475e000961df4140010522fb40012080227f006f308044,
  0x800dd3002e14800c08009a30051b4802cc7b8cc000c0e572c001e0805227013b50805806a560009608008712c24348038080311903a67c800a2bf770008c0800a9900281880363f76b40022d420c80012080002b11eb6c804e038e3800d8247e1800d80dccf801fe08001eb012da4807808030df00e6dc851e080046349aa20801225750c005a0353c800e8080013308002230218b9001403e5d0002a08003a101f2748016080221b009f3080720801ce1004374800e030fd0005a5aca5400241c1044000408035bd05d8dc80320800053080006dbaa3b900660800fef006b8480220800d8b00a06880060801343000fe48024067674003c9ae3cc00140800047080011b3d5915003608035e7000b9880b8080078d4b1308802c0449500076080006708000950285b5004e0808357000ee8800608311710000848056224b10000c349588017a06e83400d2c2e0c0044a0502840270,
  0x800d0312849c803209a0b8001008519130000a8801e08005bf008bbc80600808ddf00083480d408006850034c48048028d2c006a080906d003660803231ad4401023554c800ae082166d00023c801c0800e8700300c810201e2a00002080156500904c81609dfbb4001e21e460006e084252300016c80480e94640024080227f01921c81ba09d45803960800f4f144024817408006f7018a8c800c09644a900000c80b4080521b000d8c804408002a10319f4805209f168000e030a54000c0800683004f9c8012080112700ac60801e0293d400180819b9d00049480ac0800dc9521db4801e08047cb0008a0805a2eddcc0024355854012c9875c400180803cdf01839c80060801d69157890800208185cb0004b480840800d0100299c806cd6d35c0210080011909eee4822e08005db87995083d808008dd9887c080c0bb7140000a08002b30e60ac804e0803367028c50801280dfcc000c,
  0x231ec000a08049ab0042c0801a08056f30177ec8036081ca03000ca0802409d4c010000088004080022d532290808010f270004808008f9b9ffc08082081c8a700009c81884de5c40300080096b0025b4820402f294027c03bdac004e0809787000cb0803c08003df0321988028080e43b0010088024081610b000480807808503bf0003308018052320004808b60b1000090800e08002bd81747480a2473dd00082080cd490004ec803e080123721443080581a78400012080142105a6b480541998fc0074401d4c002202ed280002080202700091c80040f60fc003608000b508005150477310030080011b00f870808c48bbd800162cc1cc0050035bb4003416bf540096267768001e02e044008a082697d0007c881200802e79003a98803c0abdb0015e0b7fd4025c2b4e14029c1e54f400160800101080016f0aab39001443b050000608001cf009754801c,
  0x80009d03aaac801808021d700c92480060800bc302cc40803e30aa54004e0b8cb800d001d5f8005c04fab002c4082c3db00054882bcdaa7b000360801aad0044dc8030640f8c004a081882700085080121a2874006408038c900a25480147bb504003a1ab96800260802cef00a87483180800e71002e0481020803dcf0029388004080004921f360801a02683c0010b0badc0006080036d08003a900e88100140803d6f020cd8801c1dfbe000020802ac50031c4805ece86e000a8abf5100056375b24003c0800eb703739c8196345cc00008093a02f000010800a10000358d4e54804e2000005743d00801208001a300887480360c29100044080010f010798823e73e75c026003ed7402e018fb7c00480cb28c006e0811db5001180800408006f72c7198800e09cd1c0042a785b8009a08001370426cc8036180001d0a47d8c006081116d000edc802c,
  0x838d77000680802431ba2800220a0e2c700000c800809c514037c3d001400860801c8b0012e080cc080373f00e3d880ac0802f41005bb080120800d4f31431c804e47f4f0000c0806c830024d880440803b590056908004080006d020da8803008003fb78b718807a02297c001c40c2b400260226f00094244b4800140800ab55d73a080480800c0703bbf082b2080010f08009d900e435000a61d5c8009e0824e950009648010080026b17c3dc801203562800200806c59002098809a784d7c02ac0209c401881003ac00f034450c01de0800511017d60801a0803871001bac8034084b45700003c803ca53264003c08997c003221bdd0001c080078b04ace8801e081c8050000fc800e16aa20008408005bf053348815a080296f006234804e5937a80072154d0400c8054db400123f7eb0002a056f3c009404778400144e1e340028,
  0x8069bb016e5481e008000c50800101013ca50080c5b01c00280823da90000fc800e029078005208005a706e7b4803008001cf0800301016e0d008009acd7d00001480340804f09009c3c80023ef4e8001e096e2c007c4e28ec001408022a30011b48048082396b0001cc8138080015d018f9480c4080226300192c812608001f7b1f948804e4830b4003e4c2040012a0820cff0014dc808c048e2c02fa08e58d900002080de7d194400d2057e0001de0870cd900008480121db32000720a6e6c00260802fcf0012d0801c3f9648002c080e8a50001608060158420000aaf71fc00200800df32444148010080360705b3bc809c0830f95000144800e4d6eb8007008010a53bfad881740b9670000608003130571bc809208027b90229a08004b430780002080a5a9002ddc8012080210d126c70804c69f858010a080018d08007c30091b5004602c448006808035bf01982880883d2048020c,
  0x80007103358480301d4d04012c1f6d3c00b40804f2d00b1448208080440b001e3c800201ebc001249ebed80044032a100058080003d084e40808c01f83800d608001f3358aac81aa082aa150008e88002080a4f30007f48064059c3400742e3684001808015830337b48042080247d0052c0802e0800bc300732c81021139a000b0080199700268080340800871003f48803e08077ad00b444802a0332180292080002f08002f512401502be080007f0825488044088237b00016080461487040048024fe4001a0800b57005c3080040801139017e68800e8e5f040006080556301ab608010372a8000b658a53c002a14c2c0009c0330b80016080088382d7e4807808009fd0c207c80323a026800240801cf316dd408066081dc89000b5480300800e871250b481cc08007370657e4803809918cf00001c807e080c9cb0059b0802808005030279c080320fd9940318080914f0009bc8184,
  0x8021e50aa4fc802408036cd0007ec805a080491f011028802a08099bf008e4480b6bc9b78003a247b9c01ce04165806e620b84400340806ddb004c2c800808006fb132584800a0f936000661588bc000234dd10004c53c298000c50bc20003008008592428808020db344000160802e2d00599480145680040012d204d8002a0801b6500dc948030076bec0004071a3c00121918680024464b200036115c8c002408027ef01c644807808042830548f4803e080022d015680814a080733d000b548130080023913475481220808f8d0054b8808214955c01b208765dd0000e08064873a68002c08005930a5c40801c0d216800320caf94001c0806011001fec807810080c00e00357040028080b72900284482120809da9000248801601f1ac0030080181300131480600e258400e61338d0000a08172450000cc8194,
  0x800a97004b0080f0080003d080059509c361030ca7893800ea087156d00002483ba08000475052c0801e038364004a08020c511a3108030145730004e08002b3007304801040cac4001a06b8a0000c0707680046080050b02d39c801a0800239648ba880540804879001420800678091c001608073570072d8802c0df31000545b6658002a0804483024fa4802808006ad92b6d480442c5c94002a0800c7300a118801e01ff540072120518000a08001df0254c4802cc3eb1c0052191ce8008c0871cdb0000a081c60f30e40008040b9400f008029a701b2fc817e08111d300010880e608005ad07494482400811e73000a3c8102083aeaf000068813608f745f0000248068080023935d62c80300801183041a6480640800f0707c254803e7da268001c0804d5901734080200832255000200801208008f50816dc801201c298001008038d50014e880240801741003ed080360803b810062648030,
  0x8037030005b882a808e208011e082e5bf0000cc819a917528001e08054d100100c80341e1fa40072080fdc9000bd08080080835100dd50804e1f84fc003402559c00240805aa30113f480060805a01002988800802c4880052080028300e88c80444a125400844f9774020e074fb8002c08058d30023c0800601afcc00840e36440058737db40018080635f0042b4800e1b4850006a10ae5c009c08002b309e73c805ad14570004801faa0003808003f500643080f4080018d010d588344023b0001ce11222c00168c92f80032080c9bf00037c806c080074500d80480280819f43000c6c804e03ee500006157c74006e0bc2d800220800851005db48002bab120003408017b3008538808c08450430000e0800c02abd8004c08000e32e6ad08050080058f725290800a0804061000654802c08036f7000664806a032eb00168,
  0x80101f5a24b4800ed0506800100810a0f0001388086080ce4d000f74809a08ab2f90000188168075f480012091195f00003c801e41539800020807bd3003c44804c06cef4006e080889300367080be0388d400146326d40018aa5a54001e6878c0002a1488ec003608010850a6e80802a12bfec0066081fdf90008e0801608020e30046bc806e0818ca100027880ae07615c016808003df006904808286704800320380b40016087438003208015051331fc8046081d28500025880201f893800f60808a0b0009ac82d00804f85011e8480a2080a213000208808e7e96e4000cd2be44000694e198001e081929b000ce480300be2cc000e09d6a000d808000d308000ef4b3291025e06c634002e0800ddb005d48801e08000a7037c448002080010f267628804c0804e0503c90080ec081bfa7000bf8804606078c008a2be318002a135f3c004e,
  0x31b6c004e1c6668007405bb5001fe0d33040018080003d06360480ee08001f302d438807808004c10034f88012080d7a1000204802a080077324fae0801e7a94b400363d999800900800a7b7b67388038080a511000a4880100842599000078803c080038f02d2d0804e07ca04001a08e0a670000408024051748000a08000a717ebfc8018081b36b0019a4805a19dd00040a2c2c9400523fb0880030080c5c30039488024080219702592081da080025f00735c80cc080a12f001854801a081836d0002e080160800b1119f1f4801e08055070016f880c231e1fc001e0804eb300050880880f7a580122080130d029c0c80ae24d3480010300000531df58c03e0800ac1002054801608001b108008410088810050080320900c0208006092d5d90000148066084f6c70000988024080eee10001c0805408011a11f2068800c0800955008e00801c12d4e8028a081a55b000bd4828c05dabc029029110c0004,
  0x3a1ca40018082ff650003ec805e0800139080015b1bf8d1006608011fb21afd480320804e9101fd608022028d94007208005ab00349880ae081f14500009c8254080074500275c810808256f9000a24802406277400160818daf0000f0803e08025d906b7a4800a14fd60000208a3f9f00002c80041dee8400b408490c004208008691d1d08803603f7a4003e04448000b23dfb2400060209d0010e08016b516fe9c84ac08032c901b544803407bc8400142dc46c00300c731c0066080118301ada08034186a38001410b910001226dab400f608000471d66c0800408004a91a9c28808a0800f310010a4808a08121b10009308050080384102fc9080348e3a28009ea4d394020aab3e9801a40800d2b0ed35080f408039250022f8800608005f30ce07c800804f21c002807635c000c0da46c0002080036d004f00800a42b9340002396d48000a,
  0xb0f654000c041884002808002d703c834807a0a2c80001e0801c55001bac8052080121f01f260802c08004555d16d880c0030b38032e0802d4d04dbbc801e08176030003f080060ca65c0012a2930000960802507000a7480380803607005b34803c08001eb01aa14801c1df91c00420422d000ec0803ed703e48883640d1310010208000130f14dc80020801cb700c42880c60800955175afc802a0899a8700003880480802a0100c598806008000ad08001c90f606900040807669000630804208008ef27d47c80020b5958002a08c357500002c8024081037f0003ac804e063230001608b25dd00003c80c608adb370000a8830808028d5008a588004080017f0366c08024080fa51001488801a080016f01401480665c5928013208002e7011b6c800a0800d8723070081100326e0007814e01000660801cf3006e548052740e80003c0a1aa8003808114dd00048882801a7228004408babd7000070802a,
  0x730c84000c0255bc002a080008b04972080760801ab90008ac803e0801655098108803c0803173015d4080160381b4002619fd7800060801dc5007da4800608477970003d0803006dcd000c4031ae800322b377400e80800e71522114808008013af12ecfc80ac08010030087b4800c0803e1d00f60c80321b1b400066080811900040c804202e0900046080016701aff48068c23f14005805bddc005c01a95c00a840a02c00ee0800977044e8083146faee8006003cbc8001208014330b115480460825d35000318806c08003cbbfadb0800c08012b90abd0880aa08102df00034c800c0587a400061e66800076080bbdb000c0c81c20808cab00111081e6082226b00132c80140ce47c01000801517014f648012082277d0003a880020801c99000f8c802808001e700927c80120800a8b46d58080a4083c81500036880e408001c11a1670823a08031ff00ff8c815408119e70001a480bc,
  0x81d093001bd08034149ef8001e080009d080052901716d006c08007c908e6d4806c32307c019a08006fb00209880f002196800520858b5f0001a4800e08368870008188030a59a28002a01df8c00222658f0001e08008334fb51c801803d35c00660238f80018083551500013880f208016a9003dcc80360800515004058800602374400220801e170580c882d87b2d68006608007f70035ec800ada3148026a6e10e4006010ea2c014a08035c301b4b081760807ead00ec24803004066400160826fd10007388030b63c5800b679bfac0012b34818001e03190c00127886680024089e92700002080061c8a04000a045240000e08027c50a311480b80800a3902523c801a080047f280c00807821b41000584276e001b608000ad28c74c8026080cad90015c8821408003fd091c8080c008015831cbf00814a0813729003d5c8462080001d0e2cf8800e,
  0x80187f03691480520839e1100007880aa1ec224026208006fb56f9a0824206f51402760e401000460c02ac001e059d48002c2c2eb000580800e7d001fe080260800c9d002d2c805a08e9bb100002080280832c810006308018393a20000c080038f0b3988801e0812af9001944801e100001d5af5708012178044003208000a3080035f043a99000605f51c00c438b8540140028de4005a080139d000b80803008000b5024aa0806a0801997003e34842827eeac021c33e60c0016080963d002298803c080149f010b60806008002a508003df005be1001e08550f700012c8008080755f006c74800a0800d55102000802462e5780068080032913d228802e03882c0014dab88c004602449800247f4e50002008010e709c61080100807393005250803271e9c4000448ac5c000c39468c0032287108006c0c3a30020802dde003980804a8700f8f08030,
  0x800419080047f005b210086080ce510016dc805a08012292a4b2080460809ebd006a5c80da0800dfd007ee080720cd3b4009601c97003e40c7ad8017a5816d40042496c10000a13aff400e008422c00d85ced44001209c80f10000088012080343700a744805208023290008a0800c08002694531c880e47ee7c0002a1481dc00360f0a80000208000470ce504806c0505540040088825f00006c8006129fd8003642465c0060b56fa400240a58df100000c801208000e90d5a80826a08001251884cc837a08844190000288030161fd80046080017b0ba2dc801e0392d001080878ca900018080380558d000602e07f0000698d1f4006608131710001d8803080d6f800720831bfb00016c803008022db0049f480fa080258d0238e0808a9d65fc002a08085a30090a8800c080032b031b608014042938005e08008db173cf4801e08003a90180c08032,
  0x80138b26369880223f150c00063762d800aa14306c00d85de38c02a008212a1000194826e08004a300325880446f6640000c223bc8014e0811ff90041ac8090080061f97f3d482000802eeb0024c4801c081ed030004a48008376f040028092ede900003c801808012b901241480860800b230deda8807804308800702faaf8004a024e54005aa82a80001c0801b470008b8803008949bd000078805006ff68004058a5f8003c080e19700075082de0802851003a3c80fa08004c1377be085068fa35c0010080133700362480180351b400185eeec4005a08002f500ebe0802c0800b3f001ca8801202fb34000c153f9400d008001fd013ca4801402803c000a02de100078080006b564000802608664a50001b4803608e898002a0814dcd00023c8046080102b0ca06880180800b5db7d848809c080004f2a6f00803c080abd300880880180839aaf0005b8803c,
  0x395b28002808027c1000d3881260800bcf007c4480aa08013810043288210041ed801440800f2513c840807e0800853024f7c80280698ac00080fb90c0052080002905ba40800c08002d7023ce88066080a6f700489c801e0886e870000608006080062f4c35248008080df0900043c80280800ae512633c80540734dc001a087ae5700017880160800175098634804e835f5000540802c4108d7f880b408077e90003008032857ffc013e080366d00b7208016080022300e6ac803c03372c002a988c68026a0a9a26900000c8242080011b080047f010811002a080c3e900037c8058136974002a0800bfb04642880bc5951000118870e10000c35212802ae08005e7010f4c802802979c004a5efb38001c080008308000c723dfc1000e0800821002ec480460894829000018800e086936d0001c4806a0801d090540a880123cc9b400e6080016108001cf0b580900125d2bf4002a08001c924d6c0800c08100030004188078,
  0x71eac00820805e3101bc00832c08000b301f95880a01140480032080063d00319482560b30e800b00811fdd0016e88016029a540002080080f0cd538801608003130173c48026080248500b470801ed8639400580197940012022a4000360828d95000204804408570ef0001f48072611c38024408058bd0004208032080114507fe4480dc08043250062c4804a0807ce5000a9081080921fb1000020826462ab08001008052c7012408800c08013690b0fa080bc263068000a0800071069834804408031990015bc81ce0800617003e30816008006537a6a9080120805b1f000924800c08007ed055c2c8012080009d065310804a084e6a300003480a04f2f9c00260954b5f0000108010080035f08003f100c631009208427e100018480220807b1d0042788098080c2bd000208803c0801b3b06d6008384c1a18800162727cc00060800101038ac08006080251300333c804a061d600136080044f1df6348038080024b016a0c8036,
  0xd523f400420800595228af881e84f62c800062c7cdc016882843400040800d217a60dc805013ce4c0036082cd8b000098802a12e98c007c0b7bdc00382c7cec0022052de800240437d0001408052eb00120880040f24c000662fc8bc000e0800f4d035b1880581d30b800a8394e7800ea01c4340252080078b0124e0823c29afb800180ca568001e080010d01a2b48010080011b102e948012081f49f000108805a08003fd09954c80385405440012080574d000310801c08000a702bae88050354d78005a083938f00024481f83444bc003608000e303111881087bbbb8005a677ad4005224b460009cab7908006c1f22d0007e04445400060804e8501489880260391e4000c08053950038548130080031d023b8c813e474df8001a680ec4000a04ad000018080ebb700027080e6,
  0x800f954de7588074080aa6b000730804e43d41c004002c424006e06a558000a0801c991527cc80621cb740009a04f2fc007808000833b3e44803008005e7002844809e083f97300050083b814f3100128037540009c085498000401da00009608321070006e4802a799c8000140800a3d002288804e0800043080006703e795002e310aa0003808088eb00523080727a0da400d80802c770006a48076080470f01df7080180801f7506e940804808003731e27f0805008006d3003d7081c00800dff0258308092032e3c0036050b00000c0800e9b0119f88004574e60002a05f49c004e082085d000450800208219eb00008c80280f899400a84f8c8400fe08021d70075b0852e080bf8900278c80040805f3b00e9f48012080006d08007bb02956900a4080f6eb00188080041d4738000c0800067382020801e146bbc00181be10c001e4e65b800080803e0f00fb488016,
  0x8f9ff700003880ba08007db3af7b48034080153702a6e48012080119b03bf88802a0800d3f007ac4800c127b8400381483cc00046da60400260802033147fe880460800c1100e12480240681fc0002080265304cbd080660800239225acc803a08008ef01383080320802e1f001d9c804808007b51825fc802808001c1088a9480440d14ac00781029bc01da096917700002081c20804ad500059c800a0809ea1004248855e079dac00500800ad932cf3c802e0800dd300d8f08044b8ea28000a080d55900315c8078080e3ff00066c803008002cf5ca15c803008030df0013d480180800b93066ad4807402ba740024080321d0023cc8010080483d009d448012084a7df0000608024344a78001e41cb44001a08716630001b8800a1708a4002a0816375000300800808002b3011e90801e080242900080c8040080556f02892c805a083be090001808026255ee4024404ec9c00b0d37d44000437f0ec0066,
  0xb22a800054020958005008003771e1ef88070080392f010308801408417790003b0801064f9b000306f9f30001a0800b890070dc807808247970001648448080121d0218f48002024ef805340800e6b0ea61080223a380c000209a268001c08007db00eaf0803e08002ef0ab89c803c0fee84000a080215f009df8803e3926a4005a08587450000e88046080008301e81c80267800002d59c38c0040795a8001e080a55b00026480f608000c11bd0508002080048b02f1a4800c0801b9d0124cc800a08001a500bbe0804e755d9c00309f6ce4001208000a31a3580800612fec4005a080701900f24080b40728880030080015d0130988026406ce4001c08002e300c9fc80665f8ea8000e0cc6fa5000004806a080b0bf000168805a08006d914fc9483c208003b9003f8081ba06cdec00f6080fc9b000d2081340800b6f00e0a8803c083b74d000040809a675c8400061e72000074,
  0x854c25000058800a080177b29ac54804808007610021b48072069810000210d25400660862c0001608000b50260c480360801003003378806008000a70262f8801a0800be119003c8058080038f08003d700c69d005003b60c0414086fa9300019c802a0330f8002e08a85bf0000b4803c080b07b001be4800e0840f13000038822c029220001429f1f8005208001bbb18cdc80b411a21c00d8084d1fb00008480a40800f4d0e9bdc812a0800133015ea08018080037712b2b08018081500b002ac0805c5da6880040080587b00b418811c08003b3014e90803c2da7680006577bec0010080144d2b8234805a2f5008003e080384100c884822e0825087000320825c055f9800d80801163001ab882c60800bb95073dc801c080ac45000ad4800e1cef88000c08004b1143140802201f56c00560800355279530804e77e83400421d8e10000408007d301bc48807e0313d4001e24c0f00078,
  0x8007cd003bd880180800409675248803a3047f400082c34a4000c08005930043548094080049d00e2a480bc080047f02215c808e080299b0abae08180080006b5a9c60803008007b50cc900808c0812c01002128807e066be4000a080188f06c0d880502cfde80010084da0700010880320800f17029e1c80120801a2f006fd0801c0f47b800a43b243004c008005db0ab45080320800c5b0018748018080011b17eaec80c4080ab0b0029048002080521300313080520923dc0096080006108003b9070aa1000e080139101fd5480183cce0c002a162e0000940800d2b01e64880f016e7f802ba080478300d28c801c080a02100897c806802a6bc00280801bc5064f44800608002a50188a080240800f590013688026080043f07a18c8064100009520d84c806c08004d52b6c2c805c08012af004e6480a80800d3d14353480ea080150b040e10812005ed90013e065be4002a04e100001208003fd004de4805e027ea00044,
  0x800eb1208cd8801c06a6500012089a94900003c801e2ebf30005008005ab024310809608021b300832c801c080159100105c805c08025cf0029cc801c27e13c0024080059304aff480bc081a1010008cc8012163d4800d204773400580803571017514800e080e8bd005c18801c01df10034a0801a4d002cb4826a01d3a8000a3b8b0c001e080003d1a2db880360804ac300d10480ae0f59d0007408444e3000238800463ea000018081dc9b00189080a802c88001ee080007108006fb035a45000a08001f30355b080085e0b8000462ffd6c009608005f314b488804441e4c0007008001af0179a0801e08178e70000fc8048080b263000d14801a0833733000460801808007ed019c108006080025100c1ac808a0234d000840800de723769880580807207013368855e080025f08bb6c805608001b700bf3080100896d0000e10ff64000c0a2cc4002a080046300a7c8801e08005bf0083848012,
  0x6c7c50014408003130add48800808033350198e8804e0344d4000a01fe48008c080006708002ab15dd5100400800a9322c650804409a768031008006554b35888050069358002e08001cf09c0cc848010440c00120f8a480008d027d8001857c248003008059750051b88094841c8000b627536c000c0801d9f01415c8060278c5c0084080640900169480e8080035900fa748048086cb0f000024801a0801da7002c60803008005dbd3de408010095d60005013dd8000180802e2508ffb0806a084ddc50001bc806c1fee94003e062e4800cc08008270271308118080006708005d105c0a10006080044f0615cc808c2a7a840018080006111fb048036080151f0023e0819808000352ee7d080ea13569400be08002930964e0818e0cc7ac0066078788001c080345707590080020800607003c7480c4100000b08000293ce0c5006c0801319002a5480f008014cb03293480180b8a340002,
  0x804511000504802a1f11d8009004b978004801abf801260801a9300957c80ec09b6a400540815db100016c80ae081951300059080660800e9500a8d4805e022968009e08385730000748010047844000c086c04007a57964000340800107011a78809c1199a000320803497021d54803c01aedc00e8080102b005124801408bae390000348034080158f00141c8014080a91b000e2c80c60817e31001430806a0c68940252c342d8003208001852b3454802a08003134424008054294568000a080123700861c802c0840f9100010c803a2e06f80012080b73500033c806832be4c06c4166d94000608002e3004dd0801e08008e90049d480020800d3f3841d0800c9014180012083ffbf0002d4808a08030290631a0806c0804c2d0003f8801e082f85700032c807c04a10c00480805a110243cc80120800a97087120801408002a1009c28805a3b4d1c001227ede00058,
  0x803be3002b2c82b8180ffc00020386f80018080cca30010d880ba05021c00d00800199038934802c81ab940010186da4001a083ed0d000088805457728001ba08005170065f48084090c0c001a029b70003602c3fc0048a29134007c0800b0396bf1c8128c2281c005806249c008a0246a8003008003d7044fb88068081ac0f0000b8808a02e61c000c08023030be6648046081dce10011a081340e580800720228ac01e009fc1400f401d4b4004a08001f7012788810610bb64002c1cba6c0016080189b07681880200af33e9000008802ac76d44004e080065b6e2318828045cfa8015e4d7fa400060398300016025044003c08003df1467fc805408016a9000bdc808a08002398f79908060bc6910000c0ab798001208001b100d3ec803c2fb26c005c33096400220ef7000012,
  0x2d18b400026bf8a8007e58e3640028080015b377634804e0801597000f60800e0e2a0c003c06d48c001608030d1054ea08062080110500647c80240434bc0024080271700307c803c0801ab90033c4803c8d58b4006c0801607000acc802e08cb080036080048b24e964805034982c00fcb3f5840364057eac011025621c00a80804bd904118c800608004a3db67a08006157c1c0010080df01000384801440e8a4004e080205f02dc10804c10b3a8007208008050045e4806608022750046c880140efb00000a083b08f00003c800e05405000040809880066080037750baf480b408001b721573c8098022744001c080c509000a8c81680800281010d4c80121e36a8000e1b1b0400d20a6628003c080032b007000800c08005bf003b18801c242eb0006e0805df100401c80c60868a770001b8815406432001c4080005976e2988046,
  0x80004708003a9069f1900920800283076fc480344fd01c00180804e3d006534801e66f5a0006e0c47fe500000481da27d63000900800dc90976708462082cc4010802bc1c005a0224a8009a0801ddb000bac80080800e8f3361fc809a08074e70042f0806e080576d00780480100800115080079d00e7550002080f865000bf08028bedb20000c0804a1d000b8880060802d070233ac801e0816f3700168080845ec128001e1344b400c603db3000540af278001a08200e10002bc800a56ff40001e08468d300047480364d9688006c080001f09a2c0801201b42c0054212694002408005270a4c0480ae2ac7b0002ca6f988003c08004cd068000802e08080bd001104807e08012b90414d8804e080022d0095f4804a137eb8003a1163f40078445c8c001e08004d50bac48821c080017508005cb00ae610138080207d0067b0816e024ffc011a29ee6000080a3e100022,
  0x94d59000b83da1c003240802735000b88816408006cd4a0f5081c8080014b21d9a08078080144d03fbb0805808000e5080012505520100b008018550439a0801c080398b001e18801208083210004ec80ea0800259074c10801401cb68009a0ad0f400900806511004974805c08013ff01594c801e0800757077f00806408a1e390000d8802c08019a9002ce0802e0700d400065c70d8004a021074001808128a100142480640e181c002a08004b112e50880aa08009250086248046081a4a7000168823a08000436f3b64833c433f4400cc08008a500a4ac80147aa3ac000c0802653045ff480360801c270420c88070080045534f2d881ce51fd2c009e08002570edcb08030080af6d0003b08022080b27b0094ec8008080025101453c80220835e8b000468806e02c194001e0b2c40001e08046c9004c6c80cc02066c00cc16a6e4006c08011d102ca4c800a082250d000168800c8e85100026080089f0033048016,
  0x802063002550802453f7780066080083f008bbc80321c5008028608233d50002f48018026874012c0801cc9000d1480483e7264001a82d2000072080076d00e9ec801e023de000180a524690000108096169f9c011e08225e50000d881940933a5100002080de88d3e400b20808867000300804a080aac90004b4802a0872ea100003880120800b471d17fc806467a2d4004e080002908000e318885100f20800943442e14806a353238036808038dd0004d88016045054002449f5e4006008006a10472bc808a080010d080015d059941001408017c91b876880de08037df002c4480220808fef00505880681883d80012b02ffc000c0804c61005ccc807e95fbd000dc0800a931200d880aa080365900077c806061c004008208000ad059dc080389902f00018021da000220801a3f00e0f480de0800397123ae080540801c8d000a0880060779ac003c08002ef023fdc800208005ad0d8f108120,
  0x80026b005bc883aa04fb1c0066a26ed8003008001a5008f0880282bb5e800240800053080006b7b21c1002a080721700eed480d4110f3c000608000d308553880be0802c2f000c2481280864207000094820e080022308005950095110168080006d20b200804a08799c700004c80120803119000ea8804c08003ad007830801808732a90001808062080c2ff001234803c09860c000417ae040026205e500016079044010809f8a4b00000c80320a745000c4080234508b818803008001330ab3a8801a0b0d640066174c380168080008b08002d702d849005409e0b8700001081e60856c4026e0804faf017f8881820803581000934800a76c2f0002418e4780012080036d00c48c8050484154002e38a528000208008bd012b9c801c2b83e400020800b6f1362f8805408001cd4ebb60809408017270011288014099906900001080760801a23014ba4802a080004f080069d02d3f10014080121d475f4880a608018b301cc5c8006,
  0xd534f800120803463010e3c8018080dfc3002d9c80140802735024eec805e080108502637080c278df9c000601ac80000612f404001e081fe85000428808203b454001a08008f98bf10083ac080017f017d18803005c8f800c8975628002805d76800140801591035140807e07000c015a28f05000a8080384b00054080505e5fe001f80800d8b02269081de0ca38c004a08011a10075e0801c08009551a3aa88012080224f005ba4806608001e70800209011a19005c03f88000180804e2b029dd0805a264bb4000c07fe2c001e5174080094080001320646080028f276c00584bbb8c0038a05b0c001c0970bc0008080008308000ef025c4d005e080b9b70003d881e0123fd80030081e9170002b880ec026300001608348530000b480a201a67001560800d2b009774803014fa8400140801a7b035c0c8048081468d000304801e08193450021b080dc,
  0x802db3008c248028098c34001401b1c4008a021ea800640806241000ff080360801c2b08db7c83420627c00078080566b002a9080360802da90707f4800208024dd0227608006020a1c001e0800c9d0014c8801c0800283088560809809be1001f2189ff400340800b57926274801207a7c0003e080f233002ddc804e0800af301bfe8805a58ce44009a02ebc00030024360006203a9cc0010024114006c09576f300000c8080026e6c024c080066508b82c8060b36d1c036408181f100171c8020080033b008abc800409ab5f700000c803c080042d01b414800c084947700012c8048b243f4023a141be801ac2267300018029f2000180815ce5002870802208154d300249c8012085b5190000788014080bfe3001d60801e08000651333dc802202c52000680950b23000010806a080023b00e6c4807e080013308005ab0102c102462973e4024e5ea8280028,
  0x2399800840800cb5379cc0807e1b551c00780800611080063d002775015c5a1ad4005206ce58005a08000d3086f4c802a0802a5f0217b080f8a19000008a08005a7008ef4818608030c70027e080160800cfb1a0d9c8014067da4001e0802e7906437080360804fb70015bc80a80811cb30005ec80700810a71004d7c8012032970006c0804e19017a48800208d75f900001c802a080164f01bf2080640805df100175880ba08038ff0521ac820a031b9000aa0ca0f401f608045550383d081c828a640024c080011901f03880021186cc00400801f99001b3c801801cf8c003e08003772ab4588048886808002a0800a3100b1348054729eec000c04937c000c081ab0900040c801c08003970149c480900801f01011844802c32ad54000608004ff019700803008018e5030ee0810c080689f01f7e8808657d64c00ee080112d3043e081220803059005164804e08001f3075bc0807271edbc006c,
  0x8003cbcd7ecc80ca034ab80056080c0b30002848022081412f002358802a0733a400082428840088080160f00611480ba08018d1092ac08554bc1c2801fe0865ad900022c8010080002508003fb0a25c5001203e118002a1a32ec000815cf64005208013c3042a50800833d040000a0827ef5000d74800608127df000ae0804208014a1000aec801a085aa67000118806408009a3006ea08050080006b08005d503f2010082080892d0011948002091058007808044bd01e778801008002f505a9a8802c081eb5f0006d0800c08217b70003b88042baf6940174080370100d81c8088080509f010c148194080217d02b30c802e0247c8007e080ded7004e2480427d06b800080223b8000a080ba410003e48060080045d010e0c80363462a803a8081c83d0006488008,
]

theorem S0 : RSFrame.seg 52065227000000 52065227997914 0x410400000110500114000114100000414410014410104104001041110004451404554000554404001155550155441554550111554551515451554555145455551555511555555151515555555414555545551555415515555550451451455551555555551511551455555555551554555551555515151411455555550554551551455555555555455451555555454555555555555514455555455551551555555555555555455555455555455450515555555555555455551555555445454455454555555554515555455555455555551551515455515554555455451555554551554551451555555555451455551551555554554451455455511515555555551555451551515555415551545555551515551551551555555551454555551155455555551455555551555555555551455155555455554515551551455555555551555555555555555555555555555455554555555555555555455555515455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065226991808 0x0 D0 7587 = true := by decide +kernel

theorem F : RSFrame.finOK 52065227000000 52065228000000 52065227997914 0x410400000110500114000114100000414410014410104104001041110004451404554000554404001155550155441554550111554551515451554555145455551555511555555151515555555414555545551555415515555550451451455551555555551511551455555555551554555551555515151411455555550554551551455555555555455451555555454555555555555514455555455551551555555555555555455555455555455450515555555555555455551555555445454455454555555554515555455555455555551551515455515554555455451555554551554551451555555555451455551551555554554451455455511515555555551555451551515555415551545555551515551551551555555551454555551155455555551455555551555555555551455155555455554515551551455555555551555555555555555555555555555455554555555555555555455555515455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065227 * 1000000 ≤ n → n < 52065228 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065227000000 52065226991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065227 <= b) (hhi : b < 52065228) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065227 52065228 RSData.cov b hb hlo hhi
