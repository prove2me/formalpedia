-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999654
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:33:11.044919+00:00
-- url     : https://prove2.me/submissions/c66b8b28-da7e-4a5c-a477-a164de90de7c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999654. Every even n in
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
  0x80b93800120800935843ec48008080026504ae7c8042080b2fd002470805408010c1081238818c08013490029b0826a1e3614004e080d7db001220800c08001cf007c1880c604def400d601a1f000240233e800180800373008298803c08006f101f9e0834406e668000c080e995000740801008161710002a080727e9d1400601274ac0054060684000c081680d001c2c804a08001e77a858880040800e950649e0806c2026c8005c080008308000c101f691001c083c21100007880ea08008690e20d4809e75777800760804705000384803c0800f5b014eec804e08017a5001308805652310c004287651800160801bf700171c8150080246b0226d4807808007d302841c801428c9fc00466340c8002a0800d3f001194800e08030950007e8806a0a5654008c05cef400f4020a2400380f256c003008444610001e48006d3eff8006a08015bb00756c804e510cd81610,
  0x8d652b000040820e02fab4022a10e3b00150795c50001e0ee0c4001c380754006003cfe400241aa12c00320800a7b017fb080100803e8700b6d08002100024b10b46c8010080055d1b315c802403243c003611125800560662d4000608003a10f2c6080e40800ae7343dc8813033082801ce08000531117a480320803067045bd8800451b430007a0805ae500c10c81c208009c7052e68813005653800121204140020051d04002408000f17846b4808208003130fa3988062082e06f00034c80160800611681348801e08001cd009f24805a38047800ae021f3c009c0801f5105af3c816a08030fb0012e080a65064e4029a0801e4908aba08026305a1400460800dc900199880200345e800640836cbb0000c081140808c530070f881bcdcc560006ea3376c00e20800061038400806e22c70c006c11a67c0016080004f08000ad1e32a1000c,
  0x385ec02a608008cb24c45080200801ecb001f108004024708000208001cd08002a500dcdd0012081f205000920806408001c90423a88014084c387000110802280df6c051c083c4a300012c800eb13b0800120be32a9000004804219d530005e023acc00320658d0002a0853eeb000034800408000a705b74c80660809103006c48800222e31c006c29cf84001c0801837017db4802c08005f30e8da4801208021b50149d8804e08013d900955480660800b570046f0800c8a1d38009c78dd20005e08123d300216c8038064574025e078dd80004069090003c1f33c8002a05df840014080069d00f85c800a14d5e8000e23aebc000408036af0463bc8060080026b318cfc807215fd2000020807d030008d4803408070cf00063c800c08011d705c76c805a1aa6780014394b40000a0264fc00900800a1f0a85648156080cf650010e080f208006fd18deac825e,
  0x805bc01beafe04000361cb32c003431eeac00140436dc00f0086e46b0000c480467642c800422d84e400263e27480034021660003208011f500cb84808205bab8003c0800dff00564080260804b3b00112c8082080a6c10007b080600801297010110801208010f1015ce480b03a4e84001001d9f400268a9a400094080002908000c709a3f900a8301a58000c080018d263e50826a0fb0c400ea084e433000108826402f7c001583b8e50002408008290086f8809c0800d875870f0800c116eb80010080614b00040880380803a2b0009f8801c0810505000390807e0800065080006b025495001a2be680001208001070bf6a4800a080080500cc18807a01db94001e02e34800f4023bb000680803b89020f20802403ebb800fa0801a2d0056c480482914a4002a08009710626408008080a2af00041080f00b455000f4db70380186,
  0x82293d0001748008582ab4004608054df000870801e084f7dd00012c80da02d2600316080047f35829c8306080f241000a388078887aa80032bb2cac000c7ba2ec001e081dd8b0000808042189b74004808047b100118480160801537000cc080380803d91002ad0800a080464304914c805c08001852415ec800c3a35d4004608002f508d060801a01ee74001c080999100546c802a08003c701f4a0801e080142f0af0148068218c5402da77706000ce0809445000b2c8004080faed005574803608003fb029d3080b010fbb001d208006fd0b267480980801da5008b3c81241000011a509cc80f6064578010e08eb62500003c803208004ff0187b8818408005cf7cec608050085e4c90002c0804008164c30006c0801e08066eb0126b480080800989004c0480120806ebf0003d08042080467b0277dc801282e4a800420849c400041a310c00140800c250580e4804e0805fe30013d88442080003d03de3c800c,
  0x800c2f0022b0804e50ecbc003c03b49c000e03e900004c080524b004ae8803e04decc0004080017f03fd14800e080348b05d358808208057af00b4fc80600549e4008c01e91c001c0800ed10299ac805a0800565011a0082b8087af39000030812c080174101030884e208007cf00a4548018080051b0656fc8030081e2ef000d848030262dec00840800a1f00fd0c803a1442e80060c64e7800240800017080035b39210140080806ae700169080228a534c007a03c1e800780800c0708087880a808006a30050488012080d96f000e24805e084449d0000a880720375e4001a271d8000121222ac002809abf6900000c80120800335080598809e0802a83000874801608004550115808030051a2000720800517092e748014080077900b0148064abc9cc00600800e1d6fb8a48098246b5c0028081ebe10004ec804402f9fc0022082b5550000c082f6098b64b00001480280804339002ae4800c,
  0x87da0007808033d3002ed08006080038b365ce4802e08e6503000018800e06b81c000a089628005a0d11240092025b8003a2b7aacc00101aebcc003608080e10003908024b3d82800c60850383000084803e0826b9d000320807008000a3080010179cc81004e08014bd02b9bc8008080045d15ed04800a0812bed0000c0801806c7b00062091f64100001480220808af1001098805601ce1c0012080015b061ec8836c1b69e0002e08000c70bd02480500805a9d00035c80a808013ed0025dc85a6080015d08002c5076719006a080576d001e3c802a5c4d20002a161a3c0012080713300670880300853a7d0000788008ad33f80006062b3c00221194d8000202e1bc001e080430f000f28800a01b24c0072b538f0005a0386dc00a80f1134002408016a90010bc807a08002a5c1df90800a08a00c0018023b7400620801e4907af98800a059bd40012,
  0x724e8000c08007730cec3080ac300000382cba8805a0800a3900a7c4818e0865627000068811808003d710a058801a082742d00054483c408001a5023364800208004cd763b8880240800d815020d0805808002bd020280801808001d31e34b08006080059f00aaac806e1c4398000607b08c00280801b3100462c8096a5a1a0013e262d940038080a60d0010dc807e149728003c0800fd3258e80802808001e70406b080380801feb0bf2c0805208001fd21738c80142e6994001e0446f8002408138c70009d0802a08022310051f4808e08103e100150080020806f0d00574c8046039e10002c052178024408005812202f080e60802eb1092df48078080032b2bf06c80a208007c3022f1080720806e150002cc800a08004450039d88060080002b0800043070ff9000c555840005a6da7e4005c0805c290007ac80940800dd50591e4807e08008ad0062d0802a08016bd0050dc800e01de40003c64d7e8038208002e7c2238c8032,
  0xb55469000008801e05897c014818a55400840802d430009e48018031a64000e029fc8001c0801e8f0320a0807a080150b001034802e08000df0608d080021afd4c00400800059044394801833d32c00540d0e2400960308e8004e5bb60c0014083479f0006f480dc080007f094e6c8098081d3e70015148064080337300150c8188113e9400580f090c01c4080043f3e56c48006080d2a7000140804604232400120801933108cf0807a0805e27001edc80f00800acf0082b4805e0800f0b010800811c1e4298016008001bb0090d8803c08164e70000f080360803bd100753c80562dedf8001602b164026a4e90a8010801d7d8000e08013af05e1fc801e0800095025e508016025a94002a0804ee9007dd0809e198124003a080049301656080b0687f80031004bae00006048bf4001e593b080008494398000c0800a1f0bd8908024,
  0x8009f710bdf08030320d5000240a15a800100800581005208802a08402250000fc80300800b4797c9448018080048b01b5c480740e374c00dc08041ef00cabc8066080010f080032902ed2900d80800af1001e48819a0800b6f00263c8132080363b05ea3082b20809b45000934808a08000e52124f8800c57f3800036432cac00160800a1f01669880300810ff7000138805a0803127009d74800c06bbd4004a19c98801262698c4002806843c01081c680c00f20451b80012acce4c004e08373330005c8805e02bb3c004207e978004808003a1013f08800c01c9500074081b551000c08800a08000b3167574802a030ae001dc080035b02097884aa01a87c003a36ace000120800b8900603c800e457820002802cd9000441142480040c91128002456ff4000321c2c440012081e3130011d8804008001f308001f702a2290128080e16d00083880d8,
  0x800a6f01cfd0808a0d9ea401ec0cb15a1000004803410602c001e080065b2ffc40802c080011b00df18802408367550000e0801e02845c000a5938b0000608011d70051cc804e2ebe58006032dcd8002c24c370001610f464000c0801bbf08c64c80260801147001180835a168be402860822ce70000c0801401ad08001c1e6a2000382ac050000408198e9001b18803c08001c9b13330806e05ca7400ca0801c091a790080bc0800ab5001d688012080403f0070e480460305e8014a08012cd148a348096080042711b7288008082586500024880f008008bd0065f8800c0304d0000c9d6a6800161e86dc00300800223312aec8078080009526eefc827c03c63c02e806f0fc02300801025104d1c80300800ddb0014b4806c082fbb70002248024080404500bc74800a08000c72f55c080721d9d3c0002d614880030080292307a408803c080e339000b008048,
  0x8002d743d3ac802008079f3000614804e080649f001d3880a0080062f00d458804e0c32f404d008003350d0cb481840800e5746311c800608008a54c1fe8801408446000120c0772b00000480160800065645210806c458bf8003808035990010888022413b5c002001e37400400813e1f00036c804808023bf004524800e08003550060c8804e0bbf5cf0000048096080064919fd9080160969157000024812003464402725000002731984c05e01bc84001419bd0c002a10fe88006c08001fd0b89d0803001bad002440813801003d688068798c28026808007e154f49881880800b11808e98801e0c5074004608085090003908026080290307970c8058324ec400180800049080013d06477d00120800469430440802c08043bd006d5880220200c4003c05e41c003c08004bd00b154801a788780009a20b1dc00180826e0100063c80260543d0008402e438002a18d6040012,
  0x82c3d1000aec802a0801d09000d6880b00590d8001e0800907030c64801e2aa7b0003cd33da8005e05163c002c08126710032748036080013700c11880c6107d04025214cac801ea0800fa7001dac80fe080335b03d98880d808017e1000da880220805c33001df4802a0800773069c3080080a7860007208009a903f6bc804e0800017080023909d3a1005a0801369015964804651bee00054080594b008478804e08000ef02451c802608010af002e90801608004550847d48030174d8c0102080098900570080740804dc902e80880c4080015d0278d0815c06bec8016e0db8c400920800f95006bf88270080031301a5e8804c049b600030080014b0e2800803608231af0000cc802a0f8f400024080033b3beea8801808016f903e7488044cbaf4000c0d2284000641c429800540720f00042180a4400060c8dc000f80800c4102a770803c7ca7c801fe086dc9d00013c8034,
  0x800a7f31b5dc80440aabe40694080295d00885c803e0560c8001005b428000e0d4e0c00300860323000034802a0816a77000b08801cbfef8000a20800335d183a48056021610000c58d818002a0800b1101a61480101877ac0054c9708c00420800083120b88808a0800c89208854801e080302300d8a8800c348c30000202fd7400060b25a0001808002bd098390800a520c5c00500806c9b00475c806c0dcf3c00180800e750570f4806030e86400c0646f6c02e60800443020fb8806802b988002e08007bb534dbc802c09968c000650f858005a18b33c005428b3dc048a0800b2328fcf88174a29780001286aa740050080a6cd000dfc801608000c50800199025ef10092080061f00ae1c805e039db0006028c5f0003808000a30c8380801c0c65b80030021228002c171e90011e09a95c00fc,
  0x800101015f90802006ba70000c0801471397078817a0807ba9001184820e1f8648036212eac4026208006d34ed740802c08111df000b9880180800df328be08804c0803217088da080480807e9d00b310803e08003ad005cec801e08a1c8100006880e8865f080008311df800461c289400120803d730117d8800c20e6b0000808006bb5ad8e080185eceb0000408008f904fea8805c080033b01d3308052080103945eeec800c40df6400060800b150161e8808a19f4ac00022f70b001e40803ebf0015a8814608489650001f4817a080224b08f7e881420800f0706156c82b408001f38814dc813c08011a5052c448072a33140000c081cc0300055880242257e0000c0803d9d0181688020027478008808000c508001a50522d900140800581457db0806c6e31b800060801ab100124c80880b4924006c080046976e62480020aaf00003c10a158006c08013f306b0b080b4080a543009ea881ba,
  0xd51e801360803cd100489c80fe08019490017b080060ebcfc006a62259000621f6e14022c1c2b6400c20800025190570807609513c00141163cc0012083a23d00008880280801993003fa88048081e38b0018d8803c0c42c0008c0801bd90013d8821c0800dc70036b081080804de1000da0801e070e8c00100288fc003208039bb0132e0801c04600800320801fe70076f480220d554000a208013f304aae48042080006d0ad4a881440401d000c808090310016a08078025ed002805eb8d00030095f2530000308012080393d000ce4806e080129720c6f0801c0800db71049b880ec080187f071c8082f4080109100ce18803a8df5c4002c0800eb1010f0c800a080011905e6f880420801b7f0020f480660800955042e28800c01d9d0003e080006d08000891c8e4540fa5c3a60004208124090008348014bd9a84000c86663c0034080103f15c924801208c49d50000308030,
  0x8003c70a3668809c08163c700090083d4080481d009c8883220800acf01b774804a080008b08000d302c18100360bd11c0016064ed8002a10001e70705fc803c08002c50230ac803c050a240042080499701bea0802aaa29a4003c01f4dc00320801d39049f70800a08123fb00092480bc195fec00660800eef01af68801608001250261fc80200c1b6db000004800a080201108a588806c08016152a21c0803e0801c8b001c6480780808eb100394c800608084a9001a68812a094adc0018080259d0fa7f48032024ee00064080064d0387788098080114503350880100f10680110080425b002ed8802808044bf001878821e02d8b4049608005d17bad10807a0d0a8400461eb4f0005a08002810dc4c4800e154220002e0828bd300012c800e3172a8004e02c32c000a080afab000798801a080102b016ad48040080037300587480200800185080033501de3d002e0b2bd8000c0800427034fb080b0b3da90003c,
  0x9629ef000030800cb03718000803fb48004c0eb65000320cbf8c001c080166f27e88c803808048ef00190480420b33000004ab016800060802f090012e4801a080034702b8b88030080c8dd0026d8824659da1c001c077604002c61579400a6246810003ec962ec0084084522f0000f4802808055a900177c8006077bb00114469398009002e698025e080009d08000df03038502b808572d70000b4800c01ad840060075ccc00064ce13800240269d00020080070903fd10803c299308000c08004e10032e0802826c970000e085d1a30002d4802a08030370019a08082109cbc000e243f40006cc7d6a8027608019810029848010083d57d0004bc803807acd4007e080013312e710803015f2b0001e7956740066025af800160da49c0012109fc8001204e924006e6436b80040,
  0x104170002e2102f4001808391f100060c80aa08086870044b08096080652f001024801608001df03f8b8803235e01c00f421204c001a149fd8025608958c00ba28006802420440ec01d80801e8907ed8c800e080064d00c818808806c5580030077c88001e086e8a5000084801a080486b00083880161d4264008008000a708001010563fd00b408012fd00121c802469c8bc002e0725100008781fc00096080236300a9348046080130d1e74e88020080319900327880b41866e001a81edef000440b6998000a0801ab110a94c801e4988b8001a0801a05005224805208004b105e1a080080800af1001c9080220851107000144803808159070032bc806605555001ea080005908000671bf51d000c47253c002a057db0002cb127880060114d78003a0802d8900096c8264055b84000e08015371ca920816e0801393070d7482740d293c0006,
  0x795ae400a0082910500057c810a0800827005510800441fb08004e6f8b14002668cb4000240f28580030080d181000cb880241e62f000160800ab504e354803ca38edc003c0ea024003c080040f0048e4804e06c96000380812ac7003b30801cdcc1b802d6219bf402c00b1d1c02bc080510b001524800861312c00520826c1d00102080140803e0900c86880dc08033a300ad4080060ab15c000c05508c0044080457f0011848036150a48000a43d574000608070e500af0880243048c0007e0800067080034707aae50008020f3c00402dc09c001e08c8f8001a0283dc000c080253d000d0c80720801a6b0241d88010080141b009a388002080d60f0005fc806004bf7c005a06f7100060080251302fb10800a0800b5d0026648012080039715efb8813e88db8c00b608010bb0065f08012080ea110006a4803a74dcd80014,
  0x801499001d4080fc080ef950042a88036080262700b42484fa86fb48004608006070069fc80260801d95001db0803c0801af305a4d8804601e7440012b604a8002a080f37700047481020803379000b708368080033d02d6408022027a5c00380bbf94002802ab3400080800a1327aba4806608024cd0074e0805808002bd013770800e3413fc00d8d7ed74006a0802e03002eb08186080094d03114c81520800d8100fca08024080015d00aad880520800b2d00a6a4805a080040700bf4080502cb0a00030080014b080060701e5c1006008004eb10490080d85f569000160800a6300dbfc805ab219d000300814a6d0000f080120440f4006e088b66f000130821608053b9000454807e08009e3005ff881e6c7174c02f202c6b8002c0800e17009da080240805ed9004c2880a2080191b00295480220805a11001350802c0a3678007008000610403f880cc046ec000420802f6f0050dc800c0802da9003f548050,
  0x801da702153481080802eb1007d1c81e8db75dc01540e613c018c0800305006864815e081bb830001d880340805dad005be080200404600006080c3170001b48004080032b01302c80661da90000380a9b50003a3d518c00a40d27f40016cce8f8001e08006a30ee8b4800e08028bb00d6f080061dc6140018097b09d00001c806408004190036fc80b40c54e400141f15ac005e136b000050b6f0e0006608b831f00004484920803bc30023308366080082135eeec8064080767300708c807201f128000c080017f01482080ae0801d7102c8d4803805ea24000aa6e00000320801b55004fc4801e0809917000be08012284bcc003cab8e04005208005a706d560805c01a9d80006080a4210015dc80160800053080011b0e0b510036029de400120800eb10d37a0801e329e14004e2162b800140d3220003a1f3aac001e0bca300018,
  0x6b26b4000a0ec6d0003c08001fd058638802c3caf60009408002f53f88f881b80805437001a48801208015f700800c802808021490021fc805a0500a0003c080010f02e248805008a7a1300002880300800bcb3beb98806a095820d000024808cb75e7c00dc08063f50070a484be0801feb0497a8800c083283100023080520801625005de4802a0800043294b58c05a08006f738703c802408007c36309fc80a20820467000558803e23053400120800cf12aafb8801c0808b09003de080da072e24024028e6ac001008000c108000f10670d5000c0e1504005a08019a3019680800808014d50167b0808a08003b30136e4801608037f30095108008080074500e720807245577400580801edd0bee2480b6080179f000fe0806c1624e800280525a800300800bb90ca908800c08004a901ba80806cddcbc8002a080051700666c800e0853d4d00006880c615a38400881ed29c005c08044bd01d18c80de0a4534b00000881a2,
  0x801d7b0a4cd080d208000b501b8048030082663b000294800808007cf002ac4800a08005992f1d0880141b2cc000b408000a70174888018080151707112880a008009fd01279881a0277238023408001a500c2c08544624648000808185f50006c8800a0807de90009e480180800b930159fc8020080038f0043dc8078108fbc001c3f39e40006081f759000090804a080188f003464803a080b3030035e8800c080046902e05080020801c2d000854801e08313c3000430801c9abe280078080bd8b000558806601fd040012080016f0369188078080177b02dd08809e080008b07123c8046080294701e3c08078193e3000140800c6d0f5d988046038e14021e04dd20040e08006f10fdd548012056960002e080163d241614804a0800821b7443080100800e87003d50801a0800083080022d02cbdd032e08032e9001080809e080044500823480ac1a0c940012d63b78001a13cfdc0016080bd5f0061f880080802479008d88802a,
  0x40478000646fbc400b8080de4100123c805608000e908004cf0144a100660802b6d00a424828008000353c07bc800e5e4d08007207dc8c00100803979001c74805acd20000006080006707dd84801808073c10005c4814a19d490010a08521170001048328080064751a2b4804210aa780054080175d14dae080560215a40018080391d00082c807eb24e280088080012508001b10660a9000e08004cd02fe3c802e08071870003c0800833415000182fb00000b408157870007e880760892e1f00003c8050080004908001513605ed01420440b80062080016166fc4c82560800e590bc26880180802dd301618880140803577001c408010080014b0e8ce0805008150fd00040081ba2a770402164d856001b802fff0007e01fc840078331184004008012d10144848012894de00008080024b08003df00f23100300801231002b10806a96f96c0068080c86b004b74801e080181d089690800a056d540036,
  0x81ab130001e0806c080275f00f648802a053afc00146131cc000c080073701457c809408003773cce0483d409a7cc001608011e700127880260d4b340028818a6c002008037df000944801208013bb02c858800417ce5000063917dc00180afddc008a0b60a00032080015108002d7058fcd000c0806fcd00039480040803f59004404806808007090be5f4802a0405f8012a080a9b10090cc82180c43ac046c01ad9c0104080103f00134c800408088d300a7dc80800496e4000a30a5a80014080457d012af08012020134008208002c500b47880147175000012080939700d45480880802a2500087c80a404387c00be06f918000203415c000c02ab24001608001751ce3c080381f20700040caf950001e08539ff00024c80ec10e49c007806f16c00760824b6b00042081880800f4f03f7f0803a91a1e4004808061f10251ac8002,
  0x8077e100067886840800ce50f9ba0803c0299280008bd5a6800540828b7d000430800a083332500024c80020837b65000098801eb022c4000608068ff0020308090296c900058080652f0086408008086890b0000508012080017b08002a10348ad004208030710061b88004650a0000182f325000120af44c017c442154000a080051b042720803e717fc400a60a063800aa0800a6359056c800603242800d84f09e800c0080289f003ad88070080871700463883f6080a5d300162c83c2081a305001108803458293000080803821003e80800408008bf12d0c8800805ddd8004c0803445000ed0801e182e2c00383506cc0022080002f08000356c73e1002c08006490226a880420806305001c6c800a0806251004710800e080085300b13480580b8d1c0012080137b05b800802a08079d9000b0480f2080b7470025e8805a0802aeb000614800a0807edf0003008098091c54f00001081c2081244b00011c8376,
  0x1aa8a400468412d800ec4205c0009608001b703c91c80ba08005291bb260806c0578f8004e08003f5d1e4e4805e080061f521190806008005fb1eaf50800c081a147000468801a110114008808787c00120801b6b001ad0806c0816a890026e880360800599059e4480260811ef300062080e202712c000c0335f401a679c8c8008a0800c0b00166c808e081237f000828830c080076d3e331083260433fc000c2768fc000c20ed44006a080006d061c20800e38290c001ca7961c00661c71c00012083cc9b00003c80ae2add4000500804205000b208058091d10011408001b702c9b8800e11a0f4000c8b9ea400060801f85000b18801e09111fd000014801c099430500000c803808004bd037394801e08079910003b8802e37763400a80805363006bc480500803db500d95480668cc5d00036080b31d005abc806c080139300155c80e40800295007774808e,
  0x1647ec0064081329700249c80320a29c2700000880361c0b0400060d8bc0009608014e70d63fc804c08db1c011608066e3002bd081a8098e800140080102536e50082ce080187f01af0481c2780960006e08e4cc000c08015b500628c8058081ff1b00030c8018081e2090000fc800e083f18500007080180371c0000602758c00360607b800520803d9d009b1c80084cc1440042080022d08002ef03a4f1002e172cec001a08001a3013d80801808003470e85708006c1352c009408006110088d4807e0801bd704e4208132080026bdd4e4c82000435ec003c04dbdc00240c57f2d000004800a037158006e01bd3400820800b1b05de888126082b97f00080481a00804261000614811276e70801340800bcb005c3080cc0800a67133d9881fe0840a5300019480060ad750001c5998c8000e360e8c003c01b1640010385f1400420801051001260809e,
  0x80338308b5e4803808003135f3204806a08000c101a4788048081138009808004cd1b23d88196080011b14fc9480200c3ed070000048088084bca70003e4842e61b1f00072080366100478c806a08024cb003528809808001991829c880e408013ed015fa080360801ea100182c812408063c501c29c801427565400308cc9ec004c0800b5d0032f48090c288540012080040708005bf004309002c087d3000240801ce10436488004082a97900012080620800373027b2c800a08022090b0ad8801a080003d080013723c705003608190c100074880be29a69c00784d379c004208001c10262f880c02ab598003c08002ef27c90082d8080011504145080480845c0b00014080400805a2f003540811c03b36804000f91080138080b9d100b3e8801a03ee5400340221ac0006080004f0844b0804a08066c001608009359248d08036080051501fecc801e0802eeb00ebf880020282bc000a0971d000320801d35009e5c8054,
  0x521378003c080151f003df0802808079f70002a080c8076e500394080245f0010c8819e027924006c0801b830060cc80124eab90004208005ab20a654809208091d900269882b6080b263000f6c80384fc07c003c08001d308007b50089e500180800e4b0017bc80a006074400141933dc003c0802c09051b2c8042080018508001b70362e1000c08b216b0000b8804809833800040491d00018022d400002408b2c00040c363c006019bb640042990cf0002a08012b30052ec82187885e4045009d069f00001c815c0807f4b00431c80fc01a3540046080115f01bed080128ad734004e08001a528f6b0807a75fa9400e84c6bcc0006080006b1c9e00802402197800360874d3b00006c801e084f073000150800e08000ad080020b06da0d002a08000a702ab6080366510ac00104e309c009230179000d208005fb85681c800a0800655017a488036080ec7b00246c8090,
  0xa5e28000c0080f121003900810444d20803ac08007570025e08030080109300f9c0803008072250169e080840800f0d247e488008082a235000a288054199d6000421f4dac006c09524c0054080d77b00097c801e0801ecb000920806c0800b9b6ffe7880340800cbb033660802408000ad03277880d4080299b044cf080160804c9300303c817a08140db0013b0811adcb5c401e60800b93006b108020081574f002b7080280801de1120c00805001d1a0010208045310004cc8048080202900cfbc808ac536a800180800071080024b0293a900480859153000188800408001af08004b10219f1003619f86c00de0f7b18001a08022b701e3ac8028080010d021ad4802c355edc00240806d99002c9c8054074fec00420803b1b063628800c0800017080007f313721001e0646e400f0080d9ff001d5c807e2b7d080108080fe5f000aa8802a0801ead0073f4801001c14c002cc5bf64003c206eb400ae08001d302fb888018,
  0x809b510002fc80b8082e5b500024c801a036ec800c6080103f3d5e84805aa8fc0800dc080332b058a1080a8b98d4000500801acf028460801c4da9780054080031d6e9340800201f93400360800a570321b08006080d62d0017b4800608002690b4ed8803c08013f3062fc0801c38c898000c08007790174308036080162500591c81ca08020330022d081200802fab000f5080ee0474e4007e080dcb70011b8807e080079d00227480506e986c03d81c2664007e19ef10002208007c94d10248030080d65d00444c805a01db68005010c648000a0801f9d0d81a480300ad7b4000c08006d300cfb4808a07e2e80030022518003808051710039c8806426b620000ec0c64c0016080000d34df2880140863fb9000050801c8f4f78000605cc040032080155f011578802e080cb0300012c805c0804a8f01904c81840823927000ec4801e08008f50c5df080e008005271047508058,
  0x806f7d0125dc80369ae1e0002008005ab053f2081422f61cc01569eda50003042bf10001a0c64b400820800283056d488014091643d000010805215516c002608000470800137071501000c080050b2f3528805a07ae54002a0d56e0023808001f7601350804a72efa400605a9a9c032808013d90b2f14817c080cf1900068c80220215100008080003b059d8080fc12f0f8000c06b51000040806859001ed8806608008ad46c74c809647dab000680e16a0001802ab5000160849c5b0000b4802634edb80016080158f000b7c802055411c0010080024b1a78dc8020080069d461b94813006b43c01080a2c29100000c80de0800b2d23be0081520b93be3000004808e080021d07a1c08018080153d001fb082ba08018f50249ec800a08002a1080048100e2f900145a41e00024799588001608001f30383c480800805ba30002b4805e0801a7b01bc9083140817d4700296880ae,
  0x100007f66a41c801808004ff0a4244802a082069900124880fe0820a8900032c80420800d8700c41880120808a4900349c811808000d3237b7c803c115d7c006808000ad0d7f74828c08026b3004c8c82ba08001f308003710097f1003a0807e2b003da480260819067001570809c080e129000dd8802408017d5007210801e0801e3d0c6dcc801c0800a63003b9480140800bc303bce480342dc06c0014080006d09a45c807008002510800259008065009e265e08014209d3c3900000c807807efb400920800eb700305080843b472800b42eac2000a00805975019e608018c81930009e46928c00c0410cd400641f649400aa0a0aedd00000880600801e4901371880a06d0f38004a0801fff000e8c8288325094005a242d80011e1cbe0400fe0af058011eb5fa4c00a20847b5b0000788072080042500374480360800e3b0135a880500855e1300003880420808243010cc4801c080101f222a5c801e08003a90124e0802a,
  0x85e86100025081b4080095f0f4488802a08017330235148044509b4c0004082d1c006208001251cb1a080b808034e103fe1082cc08088d3000de8813e1e991c000a4a65f800500804bf7010d98800c19fe10000c060968026257eafc0092092056f00001080cc080b43d0005a880120800b3f00b1bc8036af44b8003a23430c00303324e4003624bef80024080008902bf20802c080b83900176880460250ec00720800611121de880c0029478015807df68009a04ff4400f208041ef00037084e40905e8000c080003d080058f0cc571003c6688c8001a0899cc00ac05c7cc002405a9fc006001f97400440800cb9001d84809619945000d2060ee400421c6648000c02e13000040801ac9000858800685ea44002c072424006408001b102df54802c0a8844009047ac74000608003b3004048802e,
  0x81002d0038a8800613807400164b924000680813c2500017080dc0803aa5002898809e080115f0182d4813208015c50027f8817802cc58047c08010f1034bd080280802b4f0017a080420801d9500798c80200af4ec001204dc9800240801a35090a30807c08003ad038e088038057a28000a0800a7500197480260c4e9800460b526c001e08001910428a0800802b750014806b40000141175080010d1b8d800240ea150002a081edbd000684803008018d900288c803e08005090038c081b4080009d116a188098080130700bba8804843ca9800300801a0500197882f8080397d044958816a0801ce1094244800a026be00008d64cf0001c4fd478005461ae500122dd7d3400300801c271bc04c80a00800859002d3c81e0083d3750000b4805008000fb041384801208005b31dcd288036068c9c002e09144000140849b9b00006880100515e80044,
  0x1a4dc00a8080a3e1000274828e080443b0011d882047ef490000a0803cbf0067ec807e080332f000d8080ba08002a55985e4802a080010d080011b11b0c90138080110b1e7bd881582cf93800c40c303001860800e2705ccf480242379cc000c08279e500015c801208000290e17808030080138b408420800e08008dd02ac7c801208000df0470e080c008008290027e0809c27da4800280802ec3001c0880020320140034082eee90000cc8032080022d00e248805a25658c00660801655002f78805408628930000e080f008007370092008016080007f08001f30492b5028403ffc40394080010101d2a4826a06f2100014080058105dd28802ab9a7e4001808017b300874480241d888c0022081546d0003d8801808004a900a87880e0039278006408001df0088208048207db000140800d2d0116f88024cda96000340f6be8000c0804b31004c20801a08046090008fc809008316c900012480543679240036,
  0x8033a3007b64803c453a8400be03049801b60800a3d01e0b4807a0b37c8005a0804b4900d634803470791c00620801da50c809880060833fa70001fc8118080036d0435b4805a080629500bb688018080028d008dd880200800a61213da880c4080094f014460812eba574c008a18d7b0005e12ecac00bc085bdb10000bc806008196f7000d6480400800bf504faac80c610000fb0595b0802c0801bbf000ff8806c079e400030080217d044f208054cc282800886839b8003608119e100017480aa0804ded0021588208bcb72800e4322f5002760a58ee100000c8026082c5801ea08006dfdd322c804808230f900053480a208000bf02073080a408134bf002ed880360800cfb15fa3c80300801b050017d480540808ee7002bb4802e08005f300a758805a0813f690000b48036048948006e069e44004e080881900c980807008047ed000720807e0803a5b0005dc803008001674f17b480020833ab7000640801e,
  0x3d58e000b208005290365348038086a8430000c4804808002ab01f2ac802a080594b000698840208007eb11071c80d60977ce500001880c60804e1d00f65480bc14498c0196080dcd5006558807808008cbcb9bc8800613c914002c0805a5b001064801201a41000120800925069fdc80280a9d940084080f38f000edc800808166a3002d8c802803d0a400541240ec003008031c70101dc80421f2888005c080727f000370825808018ad25a30080840806e45009ef8831692e9d400a8088299f0000b4802a09be080002080a98b00225480189395140060088168300011c803a2427c000020246d4002e100001f6b77e080260800e3b0f83748028080022d03ab6c800e1ddd1800b224840c003c01af7c01b00832abf00009c812e1fc4900046084364f0002ac801a0860a73000050810c0816889002a4881be17b37c0036b16b3000161df04c008c8912140048,
  0x8009895ea4fc800c0829c270008f480080817d2b000104804008003050800355009e4d00189d2a5c00f2667240007c0805623004ea88114080b659008520809e080a2af007b14800c082668f000604803a01d1d801040800f0b4d815083580833cc100072082180804be30032f0810c081d8f90000d8805c0801231028fa0807c08000df08000e301abc90014080050b2af200801c0400c8002608072190002e480120386480004080c99d0001b0803801e5200052080fe9300012c803e0800649084640800a8aa1dc004e0806ef900627080e608023830a56f48156c565b80024080114509595080160812ab7000ec480de59fb98010e02dedc00aa0bec180172081a6050000e480aa07a8c0021409d86e70000188062104c74002e080e9e7000198800e08018d701522c803408023630148a4806201b790002a08035650004cc800408fa5e9000024806008000594dc454810e0f36a8001a080037106223c80280800607144894804a,
  0x8000f1080019101cc2901a4108fb0012098ccb000960dff9c0034689e44009608000ad0a07d080140800407297368800a02817c0014084382f0003ac80340800119023664801e0800011c4bf4880300801b41118a28803c4fda3000129f462c000608003f1026280801808025130fe91080920f52ac000415107400a40f5f9c0058020274007804266c02d201a558001e0801f67002a74806a0801ad5001458806008006535436a8804408000f1010340803a0800ce51037f481ce07f8900308080cdf7003ee0802a09e6f470000148016080015d08004e102b6e100444c263800400b6a1800180801d710025688140080030500ff8880240809343001c60801848faf000e86f6c60000208007b50073c4825e037220003408011fb0057a88008b9ac9800ba080299b001dd480be19ef780006090ee8700003c8014d7111c001c17b3d400200800035078ba48028,
  0x2ae480090080024100936882dc0801169008fb0801808000e30800259026741000408002870241388012080076143b3cc801409f2540016080a6030018c080300b81a0000e2468540004311c7c0042424518001e08049b50017c4801e08111e5003b4080261fe3bc008ab775a00018084eb2f00011080ee08000291d7ffc810a0884121000040802a080048b40a2548072080010f0a88388226847d7c03600800c89222684806803d0e4012403d5fc00440844ab90004b4802e227700000c082459b00016880500814fab003778809a080f9fd000144817a0800449276120803208024df037ea4801229b558000a08b6eb500003c800e0a9078002408012af01b9e08022080045d04e99c8024b3838c010e0c5508000c080158326b0e0804e04806c002036dd2c005808026dd0040ec800e12d3280024082e6190000508066460784009c08002e3ace4cc82220802ecd00141883a8,
  0x80766f0030c0803208011a500bb948046080455300069080120800e27057ce4801e080188f0014d0801a08000fb23354c803a482658004e022c2c016a08006df00a74880a80800481003958814208047e1004df48102331f8004da12c024001a01e7d800100800b89906738802c79226000723eda540006121a900066080032900f8d4802a0685f0001e080016f0800295014b3d00420437f0001e08000d3080025f04e58d0010080010108001371c8abd001a0592400034083089b00010880140802e97032330801c080002f080011928cf0900482591e80048086efb1000048803c0801b3b06bfa081521b160400e202b5a801ec05dde000b60802fab0096048046080026b04d1d880083f83d8005a0803f9100832c801e08032c9000a2880ea059aac04f00bea1c00ae0800cfb0be6c880388d4cd8001608053150094d4800e0f3d60000a08038dd028a0480607fa184003608001d30f5e20802c,
  0x80269f0087c480188c8844000a08b2837000030807e081880500027c8048d5ecc4014c1e895c007e080006b080063d02ced1016c1d4c48002a08009715e21d4804203b2e000080806943016e50800c0db26800580805683001e48825208144ad000324803868b7a4001e0a79380036086dca30000348030046ce4000a08008e900520880500804f8500d688846e050e64006a0801ee3011e68808c080007f02c1508040080046300aa7080921034fc006416344c000e0803ba500ec388088080031303d9c8801808017a5001728804e08008dd008b8c800624ee80004808001bb9af6508062188524002a08007f70139e8808a02ccb402940318a4002e08000c10a68c0800608024050446c480307075440024053604001202a1f80006080017559d4d480240c4b0c009220c650004e20846c000a0803dc10006c0803c08264370000a880480800c95017e08803c,
  0x8beaa100006c803e08018d90041508172080024b058fd4802c03d37c00280803d79006da480086f8a1c00160b29980072087cd39000054811c080a2d700046c81780325bc029005a28c002e080013d011760801e08000a701a7fc80200801a930617b480640c776400080801c3d001cac802208004a90aa32880e4080013700c900808a39bc640014094e44008a271a90002a01ba1c000c1ff04c00e208007094f9f8080480800a9f10a13081040809b45000c0880ae019fe401200800eed0544b4802807a574004e0801aad03e3a080206e34e0006a08024fb02e67480d408181990011e480f42c819400bc08070750021ec84f208010b10965e0802208041e70006b48024081605b0007d4800209ea700046385644003c085710d0000b4801e0395d0002a0b6f64004208003c722c9f8803e04d92c005a0804f87002fa8803a087808300005480360800b3f161bc8801a,
  0x208b4004e0bdd48005e072c3c005ad2715800b408bb9df00003080622fbafc00160800dab0b58c0800204093c002208034d3003d988090080005908001a30b08990032080267b069e3c80469ea3d8003e02e89402080801051001bb480180800f0b12c414801e1e2070004a083a7a100014c8094080030507fddc806202d950002a0800067080023b04b3ad008a0cc368003c080139d2329d0806409f5b800c00800577ad194881400801d1b004c1882380808a41008058800c080011b21084080187a7cf0000e0eea9c00ba349a00007c080391d002088802a84f42c01b0029a6c001e080006d21b5f880380aece8000417fb2000380804751005750814a2addb401080800b15517aec805808e9a400e008749e700012480ba080009508000d33f6f8900e4055ae0001e01b0ec0040080678100ceac80c008146990005ac817c080188f03fe0c8022098c9d1000018801e,
  0x4f455c0032080220f10aa68804008000e5029f5882220808e69000b7c817a08010691c2450804a08035a1000ed4803408005f300510c804a080bc99005fc0804208123d300047c801208186d10005f8802809b1d800500809d9700bf98803c08772070000d0801010e63000020801f75008bc480587188cc0002080062300eee8803008008bf0de658802a081012f0009c4804008004a310e27c80c805c1940144504d040352b980380038080a12900026880360802069024adc8004081189d002064800233ea80001008069e500186080360819867001a64810a25e4a000b40471f8004043daa800c67163c400da080399500089880460800593394fa4800e0ef5d0004e0b1eec001c42912c00b6359bf000b208001330868bc801e119130002c08019ed00ad08803a08013df02ed3480da1d957000dc080029301cbd883fe0800199080025103313d004c1ac5a4001a41f2f00006,
  0x559454001e2c13580010080103f0093d8800e957b54006617fea0014a0803e4100262c842c08003ad4ff30c81de0a7c88002008201670001788016032b8c0026080006708000715d1401001c080715f000348805a212c94013e0d31e8001a0a385c000a09c39000cc037c9800060b35bc00ce080020b01667080040800751004008803c0809e5300d0b08012080060719b90c8026af5320003041cd40000408045770082388024085c4f500009080a4080017f0385e8801c08005290096f08144087c6850001988242080228700083c8016080144d015c78800e0356540052080252708356880fc08006fd03d800805c3ec45800240800043338b00801212fbe40018080050302bb04802a080377f0352b8800665140400180800dff0ea194803a84eef8024e08007579f6f4c8334080383301077c80ba08d8700048080008305b4a080260800d21003064801e951bd80016,
  0x80bbf900245c808e08006c5bbd3708044080035f0c92d880d22a5024039c506b84011809660b7000024827e080241704cae0805408016db00171880ba08005f304bc4480a2080260f008e40800c08017b9001168801c1ceff0001208129d3001d4c80180802add000dec800e67e40000460ef85c0018080009d08001a504cc1500d80805e310015848018083761b00005480060800d010118988060080103d001ea8801a0689d40018693eb4004e08302ad0007b8800a088e6c0042ab39000048080001dcc6ff080360800d3d0011348006080010d044ef8800c2ac960009823413001f8021940002e292254009c08396df0000b4800e080024b261530840c080003b0bdd0880a208006fb00ebec8042080009d08000df6e41b10042224e1400a87e0d5c016846ae140060098f7c001a0827a370001d880360802b33000f5c801e01ec10002e080408700768c802c0801f850173d4807208005bf056a58805a,
  0xb2bf3c04d0d9c0c4004e080031d010f7080164dedc40002cf4880000a081808b002604804e080276b01bf30814c0265a801740804679042bf080e40802f7d006e1880247904c0008408008f9010c488052080064122c2cc800c089e663000054800e080006104bda0809608011c31b991c80220932f170000308096080220f0c065480140893eed0000bc806a5526780038039f88003c08010e707aae0801c0801051004548801e3e7cb40006236fa00042426744001208274f90002e880320800907027674802a99c40004960846f6f00032482ca0ebbc00138654d5000140800d4f008ba8807608d8dc001a0800125023558808e080029330b84480a4080058f006a6c8046083d8410000a88030080a53b000858800608005578fec44800e08001610aed70801e668194004201dbd000540a97cd300000880240801b4f086b60800c0671d800e808004a901942880320800065548e3c8024,
  0x81b5e700008480181b432c000c0ac18fb00000c8054080881b00a19480060805957007ba8800e08011e7000dcc811a08b811b0000288012082a8db00023c80be080052f00edd8800206142c003608067e50004488012080dae70001348076d07b6800b61c07d4001208006a116d2a88058080b579002d48800c08014590014a081f80a9a70000608000d3a45bb48014080050907d4c4804060c114013e938340062a08006f740f2cc802c0bc640d000004800608014a111a008804e1cdb0400040253740020080a2130007cc80128ea500003c0803127036ba8800c080015b08001b1013f71000601ca0c003a31b5d000860836905000754808e2197c800569b32dc003a08018350497e88068084a33b0002c88012034bac0072023710002223f5740050080a0f300a2d4804c08052150007a4800613c7e8006808076c3018ce8810cd916a0006003f120003c08008272ae8f8801e,
  0x66564001e080074b026d4880d40801d6903b510801623c5a4002aa71a50000e08009a903a7448004047cf401b8080061f0082fc805add142800100801d8901ed3883fe0802bf900f26c8040b70234007e089fd0003601d424000e0800fd90180e8800a083addd0002c4807e080179500307880060802c57005ba480200800d1304771c802e0800a8b00add08038089a171000020833001b440007608007cd2d6834801e03f528000e081df8100011c8042080017b0c7528806060e338002e0800d6901f3ec800e02da40015c0802593011758800c04d830004c0800a13004a88801408010c9001450800a01c494004e025680003e080443f0009c48016025b18003008020890053e8800c080041b04a760800cbff9880158080794b000418812c09be40002808ae1002cc08001b70c74088370043638004a0206740016080bb4f0091c8805a0800b2354a95c8030,
  0xb76cc00b6d3ba10004c6f466800b645990400a00803307011f0482a80800287100e7480c408016e500f15c80ae0805f3300f9a88002293a7c001296d6d0001c080001f0a3bd8801408002e300a69080160800419125cc480a80807121015324805c08322b50001e480a801f48c0022c7f45801f408002b300f0e082583af97000181cd740004c22e0a8006831b87800f608404c90001ac807c1c2f9c0050080015d035fbc802803d97400b6080002908000bf0b72790028080184d202c68806c0800e7d04377080184cf5c00078520a1000d80800c5f0652e0822204dd5400440807d7500086c801e755d38003c01ca600024080093500e1888052c4eb04008a5165a0014c18d3780252044894009008016f902bf94800c42101c0054080037102554c800a0918e7300003080120800c612246648048080037307e36c801808014a1003edc803c,
  0x8d99bc007e0811677000218811808169ff00154880180816f390015a88060091438500001880060800bfb26c9048032082d7010000b88012979c34001c0215ac0008080191b00149c8090080078b2723848010061f2c0122080103d02b3d8811e80664c001e080064d2a15908062088555900007480e4a0a71c02dc080026901508c800a080763300de48800608000b30b4c24802c1db8bc0042046150000a08936a90000cc8066080001776f890800c0824ecb0006d880bc0816c6300014081c2080fee900134c8186080025f007df0803408001b108001d3100789000c080092b1d0670804402e028000a08386810000e4802a080023b244ec080301defe0005a08002ab08004b1013c15000808029ed0524cc803a0800f47149ce880d4080096b1a9500803c2d84f800660813d570002ec801c08b26e500003c81266124f800180801ef7000768804a0b7bca3000004801608401650001988032660a4c00760802fd103b8988008518ee80016,
  0x6fcdf400120899323000038800c71b8d000ae059c9c009c03f73c000a0f45d800960de51c00900b7d7400c808001cd145c3c804010ed8c026c0800355035ca48504226574003a0800223018ee8807882660800140800425009a60801c01ec7800025fdf5c00400815db7000864805408059b102e0148032080997d000da880040821277000330802606f19400160804ad5000498801408003f1006250802a0804ac5007b1480580802195051024818e05c99000120801b6b000e6c805a0801807001f28801e129af4007208000b50371f880820804283001a3480060325080074b9cce0013208002dd00fd3480220848e8001801c7b8002a08008e9010dc481b0889b3c023a12afe00062268aa400cc08013f90221548150157e44000a081960f000690803699eba400440800b1b80a04c801002c334010a080279b005b788102,
  0xc11f400248080004914641080302a2c900046b39cdc008c08004490048948070d706ac017489f244003808003cb0ab20c810c0269f4016e080038b08004a9007e01002606b99c01420da5b00056a00744001e08007eb0697a88012083e6ab00005c801604be88000e8f71fc00d2080232f00c5c8801c080085d027c00803c03493800661c05e40014081129100118c801208014bd00bb908120080035500f5f0805e2ae034035a0802ed307ca4081983e5cb0000c0814083000c1880308ec1280002bca26c00840800287041b0c800608009f7152c00803408d04800389855b8006408001cf00b52084200aa9a0001216dff40020088a4010000c481020802ba9001dc880300800b8d67bb78804808008bf03f578802e08000591454ac800209576450000288004080099b26f22080260818cb900013c8042081f7d700013080400800c6d11f61080060800fbb1bdee4805c,
  0xef950000605c44c0016410898002038e108004e125264001801d2b40004080b6d7007af48006080016f047aa880240801241018150803008004d50247b0800e5585bc00107ed374075c08000fb016e9c802659d490003a0456e40014083399500025c803c01fa84001e08139eb0016a08066080091d6e459c8028735a14003e080037301c3d880240801ab10035008024131d8801b408003c702139080f0758370001e08000351407e4801408003d1056edc801ebcf6b0005208003b900a47c8006080a079003360804a08003ad0044bc808a0800761002be8811201c9a4028a08036b9003dc082d4268d58006e258dc40024059e1c000a08011a10094e080080800611019b70803c36ebb800820800e3b03704480980c7af7900000480e4a3d59401180283bc003e0ed7700040247bf000060dec0c0006080044300dcc8806c,
  0x80d0bd001a94802c0800e7d14941c80f0080ae8b0005e4800cba5d74004608005950112b0806605f16c00320803139005b00801e07803406ac08051a30006cc8018080636d000d4480240800ceb00eb148014080017f080047f015375001e080f38f00023080180800065028ee0827a04c3a400020241a8001216c81400220800419297300803010c7a0006208007cd61f27c802808000fb01104c805408025b100330c802a080010f017d30801a0c9374007c0803857003564802ca2e00c003c37bab400280808dcb001e9c803cae866400241969bc001a0b5130002810000130cf300803e080b5d50007dc80be08026650006d880320806e150002b4802408083d700023c802a080125f006dd881e4199bc002fc080031d080035900e42900f4080f30b0004e0808a9fd56c00983af7fc004e0800107034580804e6405c4005eb27e08003c1ac19002b80800d87093540800e080502902260c805a,
  0x8890bc004854edb40120080972b00df1483800807d1b00af7c81d206b37000ec4fa76801a22e7934005c22dcec005ea6f9800006083ff400501e341c00120807dad0076308016080b2b700b61c802c0800a9f00fd4c803a2d1a880024085bdad000030800e08027af0545bc8078128efc00665489c801620f94cc00de032758005208000e31929b480484cf62c0072080048b028b008138080057702463085700b3a30011408036610009a8804a08094630045948012080786d000f50800a087696100003c800e0a8320001830e4d0000c50d63800169763a4002003f44c00043f7e0c005c74d0c4002232dc480030080136916d808800202ed8c00300800511006c44807e70eb78007808044bf003ec8805a09d28c00540800b89001db4804c096ac1d00000c804a08042e3000710803c077fa80016,
  0x80163d037d14804e079ae000340800295006df8805a08000df080035f0178bd0044083628300008c802808005030ac0bc80b4a516bc005c1ec16c003408002590ac344805a08025cf01287080b00821d3f00023080040807295006e8880ea3f6b4c002a08000490a68608020089c46300002080a808002690070d080b8207de0011408000650f27d880260d1dd4004608004bd0871208014040f280052080009d442794814a08000b301680081620800737018ffc80f00807a11001854816808084230035948032110d680024080059f003020803006598000240854235000038816c0800dbd007b60807a09d5bc00484757a4001c0e6d84006e08025310110f8802ac6121400120800a13d6439080300f8f90004208004c70484248012759e380024080033706580080180804f810066508076080109100704480c2080024b01316080220c3bac001a080df67000db8806a0809a7500b25c800e413998003a,
  0xb4e0a00018624c9000500eba9004da0800ce514353481ea080012526ae58800808049e5046658802e2bf9d40036082892d000450803608c6ac005a080294700d590800808000ef1b8c80803a0aa3ad300000c8018866124000208003c709ef68808808840e5000078801208001152509d4818c0800be90490ec802408003f50f0474809e0800b23291ce88078080010708003770119c9004208082f1007b4c80120783d0002a080064700280c803c0804e8b003b2c801002e19400128060a001ee08010fd034cdc80ba1750d0038a08006fb0122cc816e080001131eca08004084032500037880380800b29003728800a0fda34008a0800ae7903180802c286a48003a1b4b6c004816052400661e43c80054082b4690000908006098a0c0030080049d04416c8042080279b0024c0802a08008dd007134802004ccf400c01b24ec002e0937b000c0656a9000d40801b6500131881b6,
  0x800905011154801ecf72a80012083627500012c803c08002812c4d2c8068080e33900029c8036080077901b7408004080153d00aff880240800ce500231080f002919000422f0ff400ae13419000b6219db400120800407010de0800604d6a4018a176b80007edc550400300803d0300183c80600672e400b60818df1002378803001c5c8002a04586c004e0800515182d9880363e7f2c0124080064101e00c836e0a7b58009452bb1000480800b9b03f960800c1179d8006c1a68b0000605bd34003c0c4fbc00ce5eb97000ba0800f4d000f64804e0806899004340807c455fe800023a9dcc02d002ac6400126ed68000060dfb0400520800377263a9080840800b6f04441880240800139080013d027a810042080020908002390361ed0030165fb4001498a0d40058190dac00080800e710011a4805a080021d080026b00e2010010,
  0x68003c003c356e7c00340802a970027cc806002c31c00180e39ac0054080044501335c803c08001f307a934801a08005296b0e28801c089075d000030809808079c90003a080220853e6d0001d480ec042f8c00f008089ef0008e4828802cf0c007614de58000c08008db521c70805a0805e850084fc8056080049d0106708178824b8001260897b400d408016ed00620c826e080667300b7f0806638e914001a08006f1033770801c1b7f08002a08017c9006a2c801208007db028800802c0800c410025188006084d0a70000ac80220808143002268800803db5800220810d1b0001d4801e08002690104e880425df87c003e080178d1524688042080e80100031481f8061834022e0b213801ce08a4c4038a0a23580090080422f006fc88028081279f0002b88078027108000c0800e5d0014d08006024a2c001e7410a800a2080077315e64c804e0801807003e58802a,
  0x8000c7664c80811c08045ef0014a8809c9a3ab000340801c2d0223f880140822cd900028080a00806dcd0012c0802a48668400481c1cc400c20834d51000328819603563401d029967401ec08008a503ecec80d06cf834000e08031990866f8801009090bb00001880b6080531d009574800c206c5c001202c510002208017f51e91d4803c22c65c00ae0808d29001188803c0800a93003f6080a4126b4800520801feb06fb648042080001d08ff70802a0800ab500251481b0080030106cd8c8032080175d140d08802e083db3b00003c80a21e9f78003809fe0d9000008800a08004a90d0f4480b603a4f8006613bfd40048033d3401e608019b517f02080d2080048b00611c814e08003470b106081f40a64180012447464006608db38006c080220f012d70801008025810016b080c001c2f0008608041bd0010248004080078d002ff48032079868003408001a50134708002,
  0x1807ac002e080d2e30054d8805408000e9080017b12bf4141a46ccdc8005402ac900162024294008a01d8080188080154100da6881b00701a80108611078006008024190025e8801208006a10112cc801008088030019bc8024080588d007d94803c0fd98c01ee06833800d8024a2800062cbec4006c11b6cc01bc0830a79000964801c080010d08001190d26cd001808288af0007148036080073701a6e88048b23068005408001bb08002e302c7c10014037e58007608001e73eb704801e579c30005a93b4b400ec022e640250080038f2fc394815608f59b3000018803eb1f5fc0004c7acdc007a080015d08002dd045561002a25771401000b277c007a0c7268015608002f500b3cc826a0812acd0002a8803617369c00b208000c51a2a58801208b9ab300003c804e08002f900aab8805a0800bdd0311ac802c287dac003401f584005603cd480094,
  0x84951f00020880ca21e0f401220801feb01fc608084080077333d55880600802cb3003fe8804808012b3003a8880520831fed000504805609684800a0081e5b7000078801e07d334001816f77c012c0801c330f2b14800e027118001604860c003c0827769000b7c802a08005fb01776080fc080692f005748808c131c900004024ac800540800133080016f0232e100060802c17000cfc80840800745004ca4800c01cc5c005a08030e5005880802a080220f0183b480ce080024b05a0508184080385f00079882c008001f300af48815c0defd0005e09b28c000e08031a900b8b8801008080e70093d8815c083a9d9000660810a08032e9001d0c80160800e755483a0803008006a33a5600802408005810346c8806c0809d01008b208038080c49900a09080180818055001240813c08036af01732880240208800014080326f00072880540803bcb011e108096080091d076024800a08010c12ac2d0803e50a58c000c2d07cc000c,
  0x8002952651a480340802f45000abc805a04e5b80036082134d00017480540800503034ac48062784c40005408ce755000068804e08078dd0025fc80107e93b400c843c1ec0024d5da5c004e080076d027ae88076035b7400544df5ec001a0800107080019106586100820804c990116ac805a1b3348019e080123103c39c801408022670079fc800408059d1013b248020341a3400d608000a7d47450804e0f480c038a0800089080010f09daa101f8036b70004253afcc002c039644001c0804b5900102c800e106cc00028082a199000090803808015c5069a0080641126c8009e0804679039ed4800c5c59f4003c1c2b5400226352c8000808006a300f2c880240800e2f2ab230803c8cbaa800ac100004f109500802008311170005c080060257840024081fb910003148382360c7800060800aed005cac808c0389a400845af49c002a0806c830097e88198,
  0x116664001e08003cb8a3f008006080025f08002e301035d000e99dac8000c0804b1f044fc0805a08b1b4002a08e5e8003c0890dab000040803c7bda98012a3649bc001876ddb400900800dc94760f4800208048ef017de0801e73a99c001608002390800565007159001a0395ec00d6080864100424880c81113c8034809ddd8030c08592490000e080d002fd00000e0801349001afc8036085510300008880220801147016764801e8f854800620cd154001c01bf84000201ec58000a08001250100a4804e080aef500a548805c080160f0144b0805a08cec1d00001480041e60e40050082ea0300009480641d0544006208003cba3acf880e40801cf305b22080d008042050024c0802a08008e15c2344802a02d678002005d08801120800067412b54800208002ab0160308220075f9003f80800125053c008046080015d49f8548008080033d038674800a181650000e,
  0x7c712c05aa0800cb912e028804e9c14f4003008032cf006204801412f404002ebc87b80006a21f5c00725f5d28002c08004cf9fdcc0800a0833cef0000e48056260900016808240e900079080180802b690008008024090a1a9000038803a0e904c002a0800cb50041d080180a74c0000608220c300032480aa7e0f2001aa9679f400304c7314004004a85c001a081189d0024c8802a08807c00040302c40012080316d0936d8802a3fcbac001e02f958002481f7e0007202262c0042080022d046938803cc7efc0037e2e99a4007402033c001c080017b02b7ac801402e1b400aea083a000dc255b5801ec02ddb0023a01a01c0014115cb4001c3d0fec001a08027af00cba8803c08079f7000f10802a0837b7f0000dc801c080045508222480d20841fbf00036080023372dc00d0,
  0x80094d01068480ae0b212000e80bbad00008080009777cc00807208243bb0000c4803a08063b301bcd88002080092b4c7a64800a0800be10195908096036d2c0080080364d006d2480b488228c00660801e17017d10800ab141f400241c356c00180803853000ad4803c080007108000d3032c4d400808002810409ac80040806f83013c8c80260800557be50b880280803b9f0004f881a408160570010b08002031e0400a0188f4c00ea080462504f878821806f058003a6e2adc04bc080025104c794801acfaeb80036080122934dd8c80100202ec012608059f30097b0801a12be0c001208144ad0024f880048b89f0001a54a454003c086e5a900013c80660812af9004538800a143c64003e080003d14c768801e08008ef006c2c802e02e170000208036b9030bec8046083682d0005a0806841e49001800793d00070080015b042bd080500800eed00c710801220e5bc0108,
  0x4a7a4000a094818000e3111c4004c08286e10006cc80621c1d40002e08009a3015e34800608001b1096e888044080013d08001c10bec910018081618f000760800608012970013e480540801159098e4c801008012cd21578480022b5278003408280c7000120809808002830e3a5080d208000df040264833c0679dc0420080011b02212c804c1147a4000846c16c0070080123703d34480240887a2500003c800c0434640048093ad3b00000c80244042140008249734001e0801e0b04cfa8807008005270119b8801867ce78001208024df0111cc808c0878bc001605a990003c08001f7405dc8806c080013905ee00803208006ada7c62c802a08047c30137388028093a98001a0827abd00008c813008002ef0089ac801e08729a3000138813208029a700111c804eb86428003e0838eb700035c80d608004cd0eaf00809c0800c4100ead883380800ad909e398809a080028700c87c801404c5140060,
  0x802da904a640800ca05fa800060803ae5018a74805408012bf38e70480f608001bb7d5758806c086406f00027080320803cc705c56480c402c214006c0d278c001e49a190009808000c702488080300802ec1007de080a60801a3f0666248018080010f08001253d8a45003c080748d0023ac802a0804a8f01d208804e08010250039fc80f601deb0015e08070cf0039ac8444167eac037e0800cb3026230805e0801ec700b22c803c0929aa500000c800c01be7c000c261f6c000c080150500831c802c08006230064f4800457288c002a0322e000260b79ec000c0801c3d001b6480120808f45000458808808017b3253d2880020820c7100008c800a0800a85081510803c0806d31000348800c0800071080010103c7e1001ad8e75c00160800ffb0b34c08032080025900b4dc801e080038b2c7c2080ea08890c300005c8262089820300001883a8080019900949880182195e802340800ce30013208114081cd8002ca0b3e0002a,
  0x803e5701edec805a2c6ac000480805045001590804ed0899c00020805e570014508058085b543000120804a086b2310000448006080035f01b8c08048080c09b00311080160810339000174805c296f7401fc052dac0032370670004c080002f080004740ff99004a080f30500040c81d2237360005c19787800720d2674001e080ea19005c7881500379d8018608002831d4d7c800a08007ed0603d88020080302300d708800a08000599c4a4cc0320a39e2b00001080765e8e04002cd660e4003a042e580050082239f0007d881ba0a1c44b00000c801e3636d8001808065c5005e98800c1588800020080062b351ac0800604ce2c00ae13dfd8001608431950004a48006080422f050be080a208a0e7d0000e4805a08252cb00076881c408020ff0f87e08288cc0c7002d06038f0000c08011a703d35880360801f4b182bc4804690be20005c080366b016eb880120802fdd0076b48022,
  0xc7640002e080061f003dd48068080c6a1001034804e033e78033c1feb80017408004bd02ab988036080038b02dfa4806401f8fc00423fdc2000302ca480003c08ba587000018803c0802327000990804218f75c00c20255e800420800923004f84800447577c004208001a32f9c88803c0aad000014080052f25b008805e0b25e402b40807aa10017d4801c04638c0060080799100107480120f7728000c0803e11003780803603f03c00389b5fcc0040080191b019fec80060806c770002b8804a08024fb003bd4807c0800df3002d54804e080003d08000e3040dd1019a0807beb0156bc817e416640032008048590074808024bfbe9800100800fe93c60d8800e080ba41005024800c6f214c00180801ba7001fc4800a080c2b30008a080782cc010039808444370000808088081a9450002d080c008017330227108002099c2c00040800d8700825c80480802a650b81648030,
  0x801b8303885080260806ee90018bc80340494dc00060800269009ab08020080083f4d02f0801230a96c001608000b507038080300801ae3006ea0837808000650fc1b080d804f980002608010874e310c801e0819775000238800c032260006482dda800621249e40046084bd3f00019880262f194400ac61ee34006c0807ed300297c833208005030067a8807caf59f0000c030d980060080101f034c38803250c7c4000c02918c00e82255dc001a01bff800120800985cc268c804c08000970ef73c804e08000bf16c8c0801217495400500824cd7000a64802a0800a810166188124080023b08742080247ebc88007808000c5080017b080fe90072080014b545514801a036d30001e080041b045a4c808e35713800081acd6800360808ad700061c802e080002908001cd39c7e100a408086a5004b988076247074021e09bab77000010802804b36000fe080bef900028c8072,
  0x81bef30001448140080161503694c80840885eb500002c802e080de41006798801402ce7000040879ad70000488042085168900003c800e080e7df005c38801e080032b02abb4803c1e60dc00100c3a8c000820d16c000a08002e7017af0802a08004c74726ec80a407a35400420837d6300073080340800b1500acc88084080a1ab008a00812208e24ed00001c81300802f5100150c80681838a400780804423014f2c80f0143d1c02fa0814b0f002188804c08015bb007e90804808000251082a0807404f9280028c4519800380ae93801da08015d72f96a48022080094307d70080020807901002eac80401b70d400b64d6890001c0805975018e58803c06462000480800265bc81d08096081f7e9000a8c80f81d285c004c3a119c001a080b47700908880042d1920003808084470028f080d2080035500eca482140800ae5001b2480daa0a2d0026a1efbb4006a08003b9006ca8803c,
  0x86ebc00500801c550ec6ec801e37dc18006408003d70408f080e00800035080005309b811009c54c9380024080521b023ad080100804faf02a210802c080b49d008ca8803a576a2c011a0800fa114fb508120119250040244373c019a081bfe50012b8807e0cbe0400aeae8420007002bd4000148aea58000a08176710001a4803c080b25b001d4c8068080135d15db2c804c6c3054001e08000a7118938801e08002419024b480148d42bc0028023ab40048049b3c001a09a1d630000108064668508004a080097784e4f480126aba3000c0029710001616bc6c000606574800321a73a400c60800eed0032d8802a0803c6b0006a48028081f9f70000b48020080cbff00499c800c01cb8c00101989e4002c390b3c003a080144d0101a080020801e3d0065bc803c03bdd400127843c0007e43c21c007e08097b70051288346,
  0x81110b000854805a03a3d0003c08004c100ae588034cb9f10000608063c1000f3c801807b20400120812ec900063080ba0239040032037238008e1ef6540036080052f0891308092238b4c013e08054130011908190080014b0135f08072087ee890000e480a203ac98032608000b30800277023a65012608128d5000310803a176fac01140800ef90c6384804808033f1003ffc80023681800012032adc000c081e15d00172c80060800b5d00164880340800239015450803c2e7e0800180474d8000e0c66440060080230b008a8c805a080013308004090234f900b20865d95000084813e0ef9e801ec08a67f3000060807814679005a256a844004c08033ad0017ac801408037df0088048012080da8d00026880540801b3b02b420804c080031d0058f8800c08006a1002c1080181ec840006e1d92540012088897b000040801c080c9370005288008087243d00017880222230740060,
  0x82a0f70001d8804c03a0b00134026b5803ea06b524002e0803cdf048cd8800eae3e14005e3b1f60003c0800db74bdb18800c1a35b0001448b098007208dcfb700002c80040801b7f0228cc80060800eed01f2308024080982f00061880fe08034ff0022b4803608004c7295700801e080161900531480165ac8280062ae95e4002e0800b7b001ff8802c08009c7001fa080160b82cc000e059d8800044db7100024170238002cbc67700052133bfc000e72a9d000c69a9774020e080063d084858846a080620901145c832e066258002a08026dd00249c803c080044f00f81c801e02e410001a0802a9d0290a480047a829c00420805fe3008250802a080d375000144801208003b3011508805c0213200028cbd2d0000c101b6800500272f8000a080244100801c801a08005bf44e5d08004080cbb9006d08802cbc65700036,
  0x8001fd014b2c802c08007c900264480ea0a3bf801a8080a43b00028882605c78f80310080062300358880080b3878005a08138c700154c804c04f64400185b8b34003808180af002a5c80460246000006465a5c002c01b214002e08006fb007a408050080876b000a60800408039b3002358805a022224003208a0d8f00008080640803d3f00e56881d00800359087db8801208010f102dab4808a0802bfd002ce0805e082240900036c83720851d030000c0813213e87c01f40800713020ef4800a0800053080033b05cee1000808001b10105b0808208021a1000f6c80020252880018080f4a90008d8806408002ab00db3080360e0cdc000208002650208a08052080009d08006cd0237250038091f24002201d8380056080065501ff9c802408004cf00af5480060800337c077688028080007f0304f8802a080052f017454810a7687d0000a07610400500f9a1c003c04fe4400540b846c038a,
  0x58b498003001d2c800380800511080076d0046890060080276b0c06e881ae08c303d00003c857224fe1800e208001cd09fe34801460584c003a080002f134f88800c08070cf00ed3080089709c000289b2bf000025acf9400304696cc0004041b8c00080817b7f00044c802a3b85a00064080a46900523880848444d001b26867f40048081106b0033a4801c02b80c009008003a100bebc806221dcc0001c0864d27000108800608010af0a3dac806208021c70065d8861e080138100f16481360fd0b00032083070900010c800406f9fc001e08e53750000188020032dc80028080019910c5a8801a0802291004a24803401f1dc006e083383f00022080661520ec004c083c82700003c805c08030670366bc815601da68006a0804a0f006414800c0800125015a44801407533400168aebf8003c03c420004a0800d0301b1b480220800a13062a188012,
  0x50d128001c08002230800517009451001e0801a2300351c80028242d0001808029bf001960804808000a308002a101b67100280800355013b0085c008039fb00248081141fbb380052941e5c00503ba344001c229d1c005a08fa3b700001880600800407005da880186e66e8003602a21c00440976a35000014801e3846b800963bbe7400340805315004ee48026080020b0e657880040808c27002a6080080801fa5003310803008431ad000050803c08009890bdf888004080235104e5d081020800295011c9480c8081b52f000214801c2729dc009e164c6800100e6f88000606075c00543b135400721280d00002080045d0be99c803a08011d132dee880a4080446f001030813e52f88c001e080004908001990a4309001601c4ac000c9c0c24006c090fb8b00005480260800649005c30800405d64800304a5ed8000c8da65001b208137400c0080163d0a0564800a,
  0x80289f02ff00808257dca401be087d23d00008080100804e05002760807a025f3400647668cc00243867b4000608ee19b0000308056081348d0003d4805870d274001a080008905a44080240801cb700a89880180800a213460a8800a0a6333500000c801a046000007c0816fd90016c8803c0802b69018e1080963af35c003208024f7015b00800408189cb0003788066080215b01bc9c800c1855d400080c9fa402bc02628c02e4334334007207e820001c08005cf0560e880f602577c0020a65bbc000a0801d7501add880f009dff8004e48285c00b0082c89f00031c80182fa5d4000608000650800083d92191007e02ddac0054080f367001a74816c03408c00247809e400260804f6301b4c0800608168e30016cc80547af5fc00460800449012f00810402e0e8003c08007eb094180802e080059941985c805c26a37c003c02e25c0036,
  0x8003c70c796081560800a9f009b8483a6121488003c2751300054207c4801b008006fd07e8b8811c0800757004a9080840804555001798804008001070110e8801a08003d16eef9c803008050c9000db48010080bb6d00032480b008045af0021d4807808006d301942480a80801b2500ead480340804a7d00c51c804a08000bf30273880880800a61028b18801208000111af184c0140800cbb0015348022080bcb90070c88032080392304bf4c800a081104d003e4080b608015f7317b9c808808004091cc26c811a59dc30000c080035500640882de080357b0013f483c41b666c007859fd3c00300801f0f02f3dc805c0804faf0003448030097f7c0016080074b097ce080420233040020080062302aecc801276e518000a3af71c00e01479640042080017b033be08040080016700ca2080068d02dc000c0805a0d0006cc801416b19c001812e074004e321d78012a08001af00e31c824808c88c900001c8432,
  0x39408400360800e170ec9b080b4081bab10002c8800c210910005e080ae8f000234803221a190002e1054ec00381ac69c00781e13c400ee065f8801fa0801307003d94815401fb84000e080081508a880801e292b5c0006080092323f248807c080017f00edc0800e08142b1000194801204c9000048021370004208002770b34148010080b9a100a46480681cd7f4002a081f2790003e8854608d8e5d000064803a0e1a0800180ccac80020080055d8bec88801050908800020818c65000cd4804c08003c714216480840885f8d0000b480fe080074b0038f881020802351004e2c80240802329120fbc80160801fe1000f00806608002770373ec80740c6fa4003401e38400261aec7800460414840066080050ba178408122080046900521c800c0800a63004924800a389430002a080314b00393c807e080022d00ca80809037506000788fe2f00008,
  0x3be16000540814495002a88802e080001371d9b4803c0800a5793a1348008080a135000b6c8022080096b21e1308044134f48003620a9640010080289f0a1e14804e08fee0003c081410d001848810a0800c950fa9cc827a08001af0163e08354059ad80206057a34015a0340680012080281b000edc801208019b1004470801401e848004e2ce664002aa830b8005e08015c501f53c802c08b3e9900005c80060430b80030080486b0004a8808a501914003c0800fa101e2bc800c08002650e13c480128e0fd000940800d1f0634c8805408040db013080801408000b3025d18803c0802a6b045be08070136200000e087366f00004c81000800089023e8c813208000590f70808366080b5870001a483665d0f48000e0800869002504805808010b123d924802408031c30027b480962bba98003e082b6df0005b4803c08011a5004b8c8018082fda30003dc800a01f29000140b6a7510000088036,
  0x982f71000024800c0800fb535b61480540822cfd001164801806594c0002040c1800646e8980000ecfd63c001008002ef047d9c80f802d904061016a544005408058f90009cc8050080015d0fdaa4809a05431800180807c8100268880d20207b4021202b6c0002a02edfc0022080353b00af08806e085ddd900012480060800cbb006ec0801e080121d0d4b64804c054d44000208000fb013508802802fb08002a080e68f004d648056a993b8000a08003b917532c800c040944001a047278006034d368002e08811c00267f7c50002e81d02c009608013871cbb5880140803cc7007fa0805e0800955194d0c80a208000e5c220e084d0080dbb900760083a20473a40024080a64b0008e4801604030800120802f75004224800e08007db0036c8808e0c08ac003c084ffc0056c4f1080052085ad630000e4801e02a1680044,
  0x8551f50002b08034555a68009047b9c800200eec7800180674c80006080003d08001bb2816e5001224c8a80006079c24003004078c007e082402f000800800cae25b8002a0850b93000074800c0800851001c54803c09e70400d846e2cc002207fa1000080800443015d00802e170ff400de08001e7208c08804e080033b3708e48020080021d09a574803c0807705000604802802b6740072080016f0103e080620800a5700158c87e6080022302dfd0802408007731187a88004080047f02b08080420800829471abc802a30d788009c08009ad4a0670809cd345080060080061fcd7d78800291f5c4002a274060005408013f9054e18800c080049309286080341e58380006080631d000f24800c76488c000c080056501578c803008ae1a900003c8008080010f046d7480b8058464007e1978200032081852700038c80220800851003be8806216862c001c,
  0x705e00048085bb9d0000d0805e080065b46c014801a13c0a000426462d4003c2ad334000a08000ef025170806c0800d791dce98803801a098011ec4638c002c0c72dc005a08005e75d3800801806877005dc363e980070080177b003048805a08674bf00003c80bc6cd654000a0800a57002ec8803205ec3c00240818e4500028480900bf56b7000004802249cb480038636808000a08000e9071c34c02a080170f262d70805c0802605061b688006054a0c00180800f5b001a74800a77b8780006080a53b00afd4805425f254002a08008690324008038080420500055080960808f8300b84c80120802c69098fc080100800b9924816080ea082bf550001d4807e67f470002408016152f44c88020022a1800429ada1400a0080048114e64484f878cc24026a080010d0cf9c080900e2ce0001a08072b3000e44802a0693e800400800f252c18588044,
  0x80696500d25c806403acbc0014080c37f004ef480280afaf40014080005308000ad2c5d5500581634c4000e08097510003b8801eab5864006008046d3017584803c81bdac0064c7428c003049295400fc0815eb700012c80e40811e150005c480600802d1f0053048012a938d80014081589f0033d0807e080037703e654802a0800397dddb00802a0800c6d0023d4802a072c3800be0800dd304be94822208002c5051978800801b6f8046c0800977003ed08026080023b006e6c8024026abc0072082ac6b0005d8801807e0f80024bfb54000061f2af400121a0c90004e0801a7d1ffc8480184840240042150f40003408030a3004f988020080739f013e588024a05eb00076a366a400b00800c770013dc803a080058108005cb0034b1001a65eb44001809a544000a1b24a8001e08007b50028bc806c08008bf09d65c8090547c14002c01a6540036,
  0x80004f080006ddb2c8100220800649004a1c801a08309410000e8803a08008bd00eb2c8014bfa9d400941bfef4004408506ff000394805a01eb98003c080391d0004d08028080094f00d8c08006046614005a0f1f80002607fb7c007008003df007a3480da07532001f603defc02ae439b5802be0819c25000284802a0801c4f0018b8807c091883d000030805a08041650070748006082098f000ed0804a01f18c001e0801a7b02200080ea12cea4001c080015b02d0b480120802485006ed0807801b2a00042080116930647480080803631013534801c162e34002644a84800480801bbf000d48802808066070084a8800808000ad01734881aa041c740064080531d00a7dc81160800529088570801208018c708690c800c21e144002e0806dc3001008801e7999a400f006c4a4003c09576c004208005ab007f20802405e218017c0800f076270a083fa080753d00027c80e0,
  0x82290000c08007c90a8d68800e071a7c002e08001910468c0802007ca800048ae59900006044d0400a25c00e0002472b0d8002a080045d067994814414ca640510080015101174c81f208155290004e8816c0d39e0000202003c008808000611fbef480663dd9400032b64424002e081c477000300805c9c22780030082626d0003f8800ab0aa74000c149664004a0ab75c9000008803608d41a300001c800a080042704144880060fdcbc001ead0b2000ae0b09c400060800e2f001c68804e080cff7004f8c801ec19e60003e0c52640064058be40036080a153003f90809c1454e8000608009850026ac807208025ab026ec880f0080017f1abed883c808029e30ba3b883fa080476f0084e4801e0810421000d988036080425502e29c807e0800071080008311f1c1001e080062f002634800e020038000a179ab400922656100018,
  0x6984001dc08007ed02b9b8831c08001bb089a30807208007eb368d6c807209a1679000018803e080017b020fe4803c2ecad40082080006b02ad5080545bc5d8006208039ef000cac803004937c001c500cdc006058895400306b505c007a243658004c277c2001880800dc7006670804808000b308001510153410024080481903fa4880301d34c800700801639000d988020080082300eb5880100800a7500c9d8801e081263b0000fc80500b63e401140750140006080166d0cc08881540802773005fa0802c08017f3000bd885c80bbf98001421b570001c0801ce10d0de8800808016a9000e38800408092470006c0801e081c0190000848030080332b00287480ba080049d2b74308036ab32ac00300802b6d00b16c802030c3a40078023314009608004252b0a3880ca0801efd0e5c74808a080058f004b6080fc4b5e98004e0801c4b0794f4803c08050d500123c8002114b500040,
  0x80e90300124880365c325c000e129b80005473f268000606e90c0016073aa0000c1234f8007e12a86c00f60d8960015e0804429000db480a88f86dc00120800e2f01be9080666398bc00a60ccf18002a2e2a5c000208000a3353600840e6764fc0028081b13d000b7c83c813b844000a080dd390007b08006084e72100033c8030080118302fb14803008002a50113dc801e0274980018080093564dec8802c081604b00092080103a53c0005408163150001088072084f9010002dc80740855e6b0001ac805e02415000060860055000084802404497c010a0800ef9002d28800a080002f0662c4804e09b685f000018802401e51000140800fad006218801801f1980006080e42b003194804c1882740002148790004c1dea88003206aec4000a082197900036080780800115038c108032047d6400220214980024,
  0xcc56a400ae21e8900136ddafb4007e0800ddb001788821201bb9c00b208003550042c083c8157d90005e08004cf002fdc801208002394870508026b07e6c00160801a7b0026888048080014b080035b021df90050313118006a08ac39300003c800808d1da100002c80840814dbf0000dc801808009eb01fbf4806a08001eb08002d70116e90026080094f6bb7e48006080010708002870b93e1013605de04001408407bf000044818c0802ac500ad5c81bc044054002e08006df2eb4e08048080e8bd001f50804e0800e597013f4801276461000c216d7a400a80809e2d00337c8052080051700c4f8835c8251600016a4609400380978ec005a0800f170023f0801c1e1a88002001af18000416f590004e09834d900000c803e080c3a70018688010094bd8000c080142f0a95c080a203048c0032080694301cd0883fc9113e0000a04f464000608043f1005280802008000ad050540801c,
  0x83221b0001bc801408001a5008f3c8036100fa002bc080b387000b2880804e2758007819e628021c226780017214616c005c20fb1c00240c772e30000048010080762100078c80067e1cb0003613eaec0006081a4c7000258800208109db000c1480240800e7142c8748078048d9c00ca5402b800127660140018080095500519c800c0800cf10027fc80c6080085d07a6d080140816769001718811a0232f400123225b00010046e90007a673f7c000c190ef40300a8c2bc011899152401b60715c80188080187f001dd8805408000e308001751b4011003a11469c0006080155f000cf0805a08002390256a480240814d53000e7c805408000fb0800301028465003e02f990000c0805ea50003b88066090469b0000448010088c00b00003c80361741e000086ddcf0005a03704c0034080629f000e1c8126081245b0011b880c20824ea10000a4800c,
  0x8000a3043a1c805a08024df015f90801808027550063c0800e0800511003314804c080af330003e48300757b0c0042081707b0000a882820800d810022ec80622509c000360800ef90ccb2c803a080018508001cf03a02100300801f49001c8080540806a750184c8806e059054008e8740e0000e08038b7000484801e081ecaf000098802a0801f7b0062848012080f0a3003130802208009ef0017c482400805f110005c480fc3ceed4000e0802b31005018801801be08000c0809f23007b7080300822a1d0010d0804808001079eb60081240803121000648830e0829b40012080010120cb888034080055761ba50802408007db7e7ae8804a080064d008be480a8604f3400ca7ba7700042080857b000b04811a080006b33ca6880440800d01040150816c0a6a88001e0800f29003ec480720c0408007808000b30800281045d99002008a2379000028807c022e3000720d371c005a0818ffd001698800e086e640066080017b0800665017291005e,
  0xe9544002c08126c0066ab510800280800577004218800808beb800c0082b7cf000398807892b41800280255a8002c04f840001c0800be90083e88062081afe900094c808e0801471000eb8805608027c500c14c801e05f740000608016a9001a148010080164500189c8030080064705b35c8114080595d019a34802c0312dc00ae0c00880024080047f05605080340803a130009d8801e1ee1b4001208000ef091698801408031190110608016080073704dea4822a08086d70009a086480800f0b029e7080300817645000cd080160800745003114800805c47c00220805705003270808a082296f00045c803008dc0c001e080230b0052808078a53ed0009802a6e0001c080a05b000168801e247c8c002a0c83b8003e4e856c001e097af6d00002080423a7ec4000425bfe400620801345004d50801c081d285000f78801880f5c80024081f1f90001e0801e,
  0x6d0740014080015d010f548004080089b1b19d48072040ad0001e668844001802040c00aa08548e10001f0804608029210054cc801411d55c0084aba4e4009414682c00da08002a51884b8802a0801ec5000ac4804608fdbf700004880380906235000058806a080c3470002ac800e0804d59001aa88090027f0800880804d8d000468807e0801229001764801e080a7ab0052b0801e0807a7d00e76c80120808d0d0004508030023eb0033c082d80b0000a880ea6aaa0c004e6637080036080156b002c34802601e010001e2c0a7c00345e6e54018c01a5a4001e080015d08004090155b9400c07188000142b8488000605a9dc000c08011ef042c34806c0c3bce9000004805a0307d8007211a5840012137860003009a3c00042080052746c55c806c0a81fc000c08006c50146ec809c08053b9000cbc85f204d8b000122b58f40018,
  0x9d3fed00000c800e7a58080016080127114f0ac80b408041090133148008080ec21000e3c800a034d40002a0810259000ad4801e080065b42597080540808861000648803608055f30023c48042ce3778003e78baf4007808001330767148046083ea950005a080086dbc7000160886bc00f2080669b007a00821c04743800062acf8c001040e90c00807ba39c01920800827c248a8801008037df00061880486fd728007e080a4ff000b4c80ae0718b0003c0938580242080146b00193c80b40801b910014b481ba08600b9000108802008211e1000c98803c080090724c3a0800408011c33251e88032109ebc008e0800713c81d38815e0de4f40028566364005008004270b552c807c5afdbc00fe08020c50031a8806408001c100d650802408091f90008b88072085f74037405dcf401381ec03400c40800e211d36ac800c63c294005c8b448c0088,
  0x800e7d0041b880080801813091f288004073f20000608090df0006cc800208447830000b0806009c657300001080246e1028000aa5e82c000e26c6a800e2080147502e62c80cc03b28c001e17b80003200800fad022ac0802a2d1d74005a069758006c066f200004100000d080009d7930c901a008013c3019df8800a0800bcb006084816e04768803ba1138ec000e080141b081e08801c0802ddf012a2080440803ba5000ab8800a08002dd0137ac800e1e0128001208007cf00dc64803408186cb0001d4805a50a768002a08066eb00ce1c8032080588d001e1080189f91000034636438000e087399900005c800a030f78006e1dacbc01fe080092f3bf99081323fb45c0126615e20006c08021dd0009e8800a080050b052b248030d8fc8400f20803b9b00043080fc080035b1e2578829a04fb6401c212d90000040918aef0000188018c25db8005a,
  0x1bb4dc001e160e20003a080233502351480440877efd0000ec802a051ef0002871688000ea080006749658480422a190800180592f80044084437500031080420899de70000ac811e08020ed069c9082cc2f9158001617dc9c000608030d70107a08068080ace70013f0802e0800347080045d004c75001a08004d5004b80809c080112d006a18805408184fd0023e0819805449002081ef36000e604150c001e08008ef0353f88012080025f0334b481cc080052708532c806c24caa4001808000b5080036d08d655003206f5f000424512740084080011b019d84800a08015c500f870800c08017ff005fb880020803bd10057ec812c4ca7640028986c94006c080065b0228fc803e08005f300a868801c08001d3771cc0800820567000a012b790001808000a7080026b143dc1045c080078d222108805c185bd0006c1f86c800548438f000760801a2d01166480500827c830000bc8226,
  0xa6f20000e1188040042082c1110004c08018091be37000010800c08181f7000ab88060d5144800543baef0009a0800a9f053e748060028b3c0008080030100725c803a080003508003f106817901fe214a9404c80800925215db480a80802a6b0aaa0c80080c0f4400ca08061cd000948800615114c002c020dec00d808016330014bc800c031ed400481415bc005a080463d047858801c945390000e08025d9002adc80060821c83000de8800a0800fef0010a4804a2d7fa0002e0803d9700f92480ae084b6490003188062080064d004c4c80243150140054069f1c003046157c00840804e3d010db48016087dc65000060804a5a6d0c001e08050ef00293080248dff0800240800265078640806603207400240800a813d05ac806487e5d4026c7a9bf4027a080013d02a348800208018c7023024803608006df662de8800a08001e708001f709150d0056080878f00443880c6,
  0x8018c1011a9080301e01b0001208071ad005f64806608002c500b640818c08006c53b42e880a21b6714018e2f6438007204a68400306d982c010c08000e903c87c803c080ab110001ec80180ccce4000c0801ddb000bdc806e02fa7000420818e4b000974801e0dccd00022082491f0000cc80600a017c0194bb6ed4003c64f9fc006a0804d6b001068803e99ae5c02d60e4770025808522c1000040807c16756800069d737c002408000c170350c80d8080f60b00281480320812f0500046080368981bc003a100000b080000d14ac01402a0c46740014389bac00b20804b3b0332a0801a0815f23002bdc8028080202d00744c807220ca18003001c90800fc37cc2002420800bb9234fc484120800bb7152e3881a009ce380082878934009c037a4c001808020e301e9e4802c32aafc001208009f75a1310801608028d5007d048042,
  0x1b954003608009f504096880240801c130203a0801408e7f1700002880220f8cc400064686d8004e0800b11005e8c8078080281b036ec48020076354003c0807d4d006c34800c0801855024ac48024023c3c003c080a5f70005bc800c10e424001e0800bcf007148800c0837beb0000e0806608023c50e98b480d808071db010c3480e481963401620805b01003b1881360a533c003e08048b9015eb080227058940024204e3400080800281009e8c804c8168f40038080139f0142348006080043f726140800a08001372ceb2484280803f59013c3481d20800685003d68801408036f70007308004377748009610b0540062268fe80010267fa80066d91bec00c248468800ba057e54001c080065b011c948002080025f00a2088052080833f0050f480923b9bf0007205f8e401b408003371d8af480fe08189b30000e880781bd0a8002eb18ed40006,
  0x8001d3080023b00cc9d006c0801ea10cf7bc803208001b70800419034f7100520800b89092f7c800c34adcc004208024d70034b0800ccc4ae8004408016690053f080180846ea7000040801e8ae85400c6139e0800280251e800f80832bb5000068809a5ff2ec000808097b100418c807c0884f400740b3164028808067450005fc84a207f5c0001217525400060f47d0000e443974000a086a9d5000120800c08004d50037988092a6db640034371ea400140800a7f001ea4804e4390b8000c01cc60002e01c52400540811a13003e048050298084011808000950634a480ce1e89500018020cc00028da5cb0002a080430f000444801a0800e170032c8802a7b5f44001208007730037f08034098fb800241c9740009008001f73620a0800208f92c00300b5c3c004c08001c1049f14801e08000590427088312281ab40498,
  0x80378d0157ec800634b1080056052a240006086a10006c080684d00081880d892e2380088080011500dea8832cbced8000e84365f004a00b38100034be3278002a11b9a4003e4bff980022085d35f00006c801a0805245007240800a08071c30005c4800805398c015c49703c00040d077c001a081b00b00011880044b44a000787955700030080b56f000510801a08ca6310000748028755b74000e0b2870007e08bf9bf00001c800402c3dc00026497f8004e080045d0d3f648046dbe280014064d50000ee28e09c00aa0802ce906f6d0801e0979cd70000148012080116300101080d80707c0004ea6df84000a0800b2d03303080600801c8d001e3083080818125000a40837808599ab000110801ea8a18c003408030790012e4802405193c007a0f649000a6080016f9a0ee48006081adef0004688006,
  0x801139334cc480060813adb0004108018cb6320005420cff803a6106104006208054d10333888004080038f71ef2080b008053fb00154080180801acf00205081a223a50400080800853001dec82ac2626ac0078292f9c004e089a6b500006880120f9a4c0004022a9400380805d67000b2c8004c835bc000608003e5b129e8802a08011270086ac80081f250c0066080107b0289e880ac08011c301b2a080184cc950002a080002f06534c802a08000c7035da8802a080153d125f04801a080036d0283c0822608001cfc30a14826453447400b00cb98c00060925c0002208008150099cc80ae032a60000806e2d0005e01a454025208004cf00879080504ce3d000b8c88c20003e0425140022843120009808002a100dcf0804608013ff01a8ec80906be65c004408296110000ac800a08027b3002d18801405ddc000240606b80022,
  0x80154100177081f85de0a00008210d10003c082fe610001788024080569b004a30801808014cb000b6080640942d800321060dc006a0811ce9003060800208003a90380a481240800c9101194c81ca039f8000820e435400020806695000638800a040eb400f6270f18001e025c44005a0804b25003be88050026a68002a080001d08000250adbc5008a08000f106b1808024028b9803ca14598c02d804fbd4001271edf00018080269f00c020802e0d9b0c00180812f8f0021548018080010f080033d0150250014d732f4003c0c9ab4000a08029210017d0800e08078ad00088c80160965bab00001880b00539a801542fe0e001920800c5b015ccc8026080009d042590804e08040430005bc8106080179b001068804a3c8f54004c28e45c005a08075e500223880fc08018d70a1bb0804209cb4c00480800f5b0b5644806e07fd000036080241908bf1c803c,
  0xcb40800160811389004584800c08dbdc001a52fd00000a2830d400020e0cf8001c0708f00008080141b008da0814a080006103d6f4800a08005d513c6c88642083646d0006548086080050916ef88804ea3d3d4006a0211f80036302ae400060800137080067f01a2810050080763d0012e0801601f5cc0086176fa8002e059d6c0036080051101fce080428085cc00300800347006c24802c01a36c007eb54dc800845b2160000c100017b009778805a04b344004e2b7e880004080001308007b5142231405408006073f9a38800e2ba33c00605eebfc00060802867046c60801c1920180002081a551001a8c801c080101f002f4c80080936ac000c1c682c0012080076103e620800cc3db08001264dfd4000c2aa484002a02aef8007e0824e090000dc80360804aef004e508118039ea0016408d1de30000288244,
  0x80006d0fe274807e08063050113a08252055e5403fc0bfbec016e08006df1a2728815679be9400e608000b385e910800c1d83580036995b64002e41f5b0000e08005cf0102ec8060d3d6840012080cbb9009490802a1aef6c001806f71c0048031f4c003408000fb08002ab024865001e080103d01b888805c0938e0003c08270eb0002d8802e08014750389dc802a178bd8001a094744004008008ad69fccc8066080009501dfb8806010d26800625e6fac01562bc52800700b1168002a080150b00642c802ccb0f2400162b5930002009660c7000010800a080295d0d08b4800c08012310192848668082879300016c806402580c00a809855c0012041e38001217496c005c0800823014b04801e96208000120cdae4003408058f100756c8018080006d12156c804e080024b00ae48802a0852bef00033c80620800c77008170824c,
  0xc5150005a029eac001808010b100106c808408001df030d3480540805b3d02b1b480409f705c00140807ba100da8c804601acb8003025a8c800aa0805f11026674803608002e7080057700a53900100800b2d0018d880540786600150080055719aa00800e0800b99001534851008002e300959c810e0849b800be0800779006504801e1e06900050080025744d4f08016b2806c00241a5aac000c0ddacc0002090340001c08000f1b6e248802c080033b4841b081da02b6ac00060a559110000108076021d7400080802bfd00481c800a080074b004ce0803c040c6800802dd7d80006080004f15a51c801c01c89c004e0c9d380012080036d01311c800e0800d2d03b1b8801e082357b0000ac80100863adb000174809008003dfb22894801e02901000120803d2d0005dc8036080246b000a8080368d9e94000ed4ebc8004c02dba00006993654003c,
  0x8033730038548028080002f0c3c6c803e02a68000dc600678017a019f14000e0800d4f0023a880221f0494000608082f1015ee8804a58da1400040800529559a9481e21a7f6803b20800e3509a59c80181e2034005001bf8c000408016e1000aec809842a5f400343f05dc00c801e5bc00120809017008980804606c17400e0063cdc00400802c3500264c81ee08018a7187e98804e7476c400183a52fc003608d171100002080062d75dc002e0fe808009e0806817004bec805a2a55b8004608370c70002dc801e302580002a03195c000c11e1c400301d6604009ed7f8280084071930021c08000ef05fb1880fa04c73402666be468003a26f424004214778000840800977155fb880a20800a97005b8c812820a974003c0b9031d00000480700b421c0012022db8008c,
  0x80ae8b004854804e0805d4701e6d880a24f148400b008001f302b304802808002331cfee4806c6414e400420800773888e58801206504c0096064368000232579c00220800dcd001b008018096008d0000308032080202d0b87ec80340a410c0072c08a60003e080c2ff000e9c8264020e3401240804273004d7c80fe03173803600804c010062d8829466faf000100800233008730803808008e90cd760801008000b33f5700801e01d1b4002a080125f2b43d0802a080041b185bbc801e0800a810ef160801a080016f080027700fc95001e081800d000370800415ccd80006080043f0094d4800c3e8ecc003048d9ec00120826731000840800e08002dd404bcc8010080314300f18c8006080044305b8a880300671b80030080028d1689d8806c080003b2c00a080060c9ef4009267831000f408004c1013758806c0d29f0008c1042e8001008018ad08df48801a11f53c009c,
  0xb914c0004332cf4002a09a368006008019330075a8800256374c004cb1e7b4001e08000bf025140803c10cc3800cc082e5a3000ab0801e080486b015e1c80020851bbf000170816c08009f5140a48800c2c178000d40800d03003248833a2edab4004803708c00360800e1d6fe3888032080485500098c803c26eb4c001004365c000208084f100054880160ebb9c00441dea3c005819df3400d4081fc090003dc8210080074b00779c801e08006550a870080300e4220000c0800cb3580a48802208724df0000cc807267266000925d0c5c0526049dd0007452fdd800f0578ae8001008012b30243788036080445101a154805a0818f2f00037880064889ac000e05ef400010080061f0102608012860fdc00600800167011c7c80200806aa3008b9c801c0802a65000bdc802a0800293058a70800248e29400240c161c0010,
  0x8002f92249a4800607b2000064080026500b388800e08000590859c4816c0369e401f40801da5004a5c80642e1dfc000c08074890007448062080013d1ba9d880340801c811bd5f080020806cfd0042d4803c022e74002830bacc00a808001af07af948096019ed80054cf4f20009008575390000c080240c3d080032080156b0646fc801e243c38004e080aea7008b04801e08004c7009080803c2e9fd8001c08022ed0add90800e023144002408009f54e857c800c06310c001c3bb6a4003c08005290f0ce4801e3ebf98034244bb840074072074007841f99c012c080cb650008d482b008002959e340c821e01bd2801061c9b9c007e0800be90e82308018053220001a080455300101c8006081d8f90004a080300734c0000a09fddef00000c800205aa18000430d260000e6336ec008e05698800140803b8900a8408306,
  0x818d73001e6c81f40802eb1026b64800415963c003e2993a8001e2776b4000608003b3005690801c08229c70007688036080856f012c54801e080380b001c50801a1ad994000a0809b6f005628812608015c1003e34803e3e9c00001e8e861c0012247a60001006f4800032080bb610005fc8040080065b0333fc81020809a25000bb880de27b54402a6080692f003390804a08008210066ec803cc3773c002414413c006622ba9003d03a72b000380858c390001a08030080035501a50080d004326000260800abd01879c80461452d80014080026503416080060d3d8c0004080018502fc3480aa08002950078988070080011914af7880203105980028080a0d90010388078083219d00028880084da788001c080c2bd0009908006080803f00968480120847f110000608032081eea7000074804608002390800905006c9100420813241000504860e8995700028026640001a,
  0x8034f100141080240800067069708800e9baa7c00d201e778004c08001cd7f8a508152080035f00a93481b4080029500f9548224080155f2ec16c800c080025f01a3d48040080aa5d0003e4807809b982f00000c805c1237ac003608030d703d4b080240800d85007418806440fec00020031300004208031ff01ec2c80181cb8d4000c2d81dc00300880e6f0000a4800c0808d910001fc809c0800e5900305c800a08013af289830807a08045af000c0480660800a130a4a708028080044501d5e080e404342800ce10802c00060f1ed00094182a78003e03094c001c04542c006608087a90002888162796a4c003608033c103841880200236f8001c08000e31c2ea0809e47890c000473af7c002c03275c0006cd39e8004210e76c0064080178d0620ac83ec3cb8ac00060800e6b006c98806c08002d70b1290804208029470b611c80c6594320011e,
  0xcd3ce800c00801e8f004e08800a01aa2400261401e8000c080163d00d190809a080143b0831b480744096e40076080011530bc8881aa030f54014a080f2410006c0805c469df80030519da8009081b13801ea703ee4000c01aa0c004e7f09800008130330000a4449cc001403a1ec001859f1a400300254ec002408002a50090dc80240cf7f4007e10e2a800040805567034a70804206561c00260826087000ac08048be4e70004808001cd0800259059e61002a14a934003c766a5c02340800269011f548108080244d010b048334b76c6c0006330708000c0801f390a0050805c08005c9006cf88006a832ec0034080030501827c800c422d0c007a33d3d8004c0803191006180804e080023b31b45c838a0b5b900018080364d042420800e4887f4004c92a06c003e0ecb300040,
  0x8007090021e88004046d10003808005770a816080480411d000340ac938015c0822e310003f080440639e80052080008305e2e481ec07b2c4000856617c000c080028d57fc8c802404f27c0036128410007217a85c00ac046adc000808004fd42f28c829808760c0002089d8c10000d080240800223030a48801c0800443007650808c08372110000e8802a08025730b309c802808016390b1abc8392080011b0800283014271405a30020c0012082800d0001588064084b331000030800808005b34fa2408004cb41c8000608006df00d1c480660444600218c44ed000d80802669004400806a87d14c0018080063d051804807808003353aafdc802601cdc0004c08001df2641f880022e61840016356b080074080227f0b84b08016080da5f0007bc80840800139046cd4808c04738c00640871e690000e4805a0801a93036fa880fc0801a35106f508150c60ed001c4,
  0x6fbeb00080080139d20983080960803cd100101c8048a0ecd400a8080d51f00034c801c08001cf00fa1480e601c340005e04c8cc00860801ab1017a3884b00c9958002e080236b03efac801e0801a030b0a0080120af4340032046b280028055f9800780800dcd0fb41881142c8a7002b80824701000ae080140863cd3000068801008048550005288044cc7a5000060884b71000044802e080017502a0a8803e081a6b3000d5480700826a1700006c8032080009705e3d8802854b80800800801c81005c188046788544001e0800e0909f090803808190930002e0841a71926c00dc080d0e700036c803839e8e4001008009fd001f2c8090080661d0002c4801e08035410055388008064648003c08000ad08002090515c1001c08009350ac968803008439d90000488032085a8b70001c4801808062d5013d1480e2050f100038080de29000160802e0267b400120d4be001629c753c0062,
  0x7f8900020080009508001376792b1001e080033700588480183d76440022080038f06ee2080480800233d4715080081ce8c0003408006790034f8804803859800028bc6240010080871700074480aa07b6b005d60814640108c69e74019c0806fd30006cc80180800a1307a69480500801c45006fd480a00800067165bdc80123a78f8004408156470006e0807c0807db7000588800e0803a0300090480460806be1000c00801e0800fd9493ecc800e081e031001588806a15a6a40002080010f849770801206a4fc000a08191d700049880420801faf090384800838ad8400e2080080f003cc080ea05d81c047c053f0c0094696744012c080155f127cd4805c53c53c00460817fad0000f080500830b8f00005080580804b59003960804213128c00ce08001a30b89c0800c0844bb7000188800c080152b0ee8708012080abfb004c64803a08006b91e2e6880180801d7b002568802c0811737000ef08010,
  0x8017a5001cb080062425ec000e080079d00e558804e0802485012cdc8004080095513041c80900285cc001a07315000600803c85011b7080460800f4d0482c4801e080457f0125e8806e0810b61000e9c805e0352b00012080230b000d44804e0868c2d0000f0800e080d2790014fc801e08190fd000638808a080148d00407c804c56e43400ec0801849009f5c8006080ba07004628805a080112d0010cc803001a1a4007e0800b03be0c78821c0805957030c40853a06efcc00342a3c54001a06e9b000220808eff00fc3c803608150a3000180802aa3bb640050080b855000a64800a08004811340e8804a080397d000f348004083594700036c8036080062b2c4f908096080191b002a24802403a4f4019208002d701fe788020026a280006081598f00227c80400dddb400620804a41000488803c08008e901c610810c080871d00ea18802a08189c10003fc800208004eb0d45a0802e080329900d7c4802c08013f300fa4c802e,
  0x8004ff02312081360802b3301119c857e0292d8006a080496901128c80120808759010d4080381be030001e2307f40054086476f00010c806a81fca8000c250f8000260d0c040084080064d05fe4c80221295e800e601e10c001e08029ed0009e080101a5a40000c0800a1f024948803c22fd1000c6088b14700012c803247e64000360801d5300610c8100080006b0628a481f4084beed0001cc805e71f490013ec0fc3c04b00dead4001ac99560006a080021d05160c800e08007cd12071080185000002d52180c0100800b5d5b76a0801e9ee6ec000c080006d08000a3045115005c080127300b9cc801c5a06540012c2641800c827df48000c080074b08d1d080720804c3300c13c8040284724002008029ab00ed448016080e44900270080d409cb2830000088064080011962937080a40800dd5081548810e7e17bc07c061f1f4000838bcc40016,
  0x80605f00a57c80280800b990b7894801403d4d400100801ee30012cc8050080619300a024800c1507fc0034072d74005608024c50f80f8802e08016190011ac803816afe4008e08008e902916080600808065001320801818ba90000c0802803000b8880d80800853015b58801207dc7c003c0829e330007ec805608002810800293041f2100220636e4007203fe88000808176cb000578807c1135b000603d1850023a06f48c01260ba03005460802a25000e7c803c606cb400268b4c20005802c5b0000e699b5c00ba0800397080052700ef61001219925c00060801cb702ef7080400c483000740801241001d18802e081cdcb000a148044080011916256c80160800577080069d0045d90032137b94005408011ef29d89c800a080099b31fc3880141f2c1000062b4f6c00460800065096258800e1904fc00600801f51001b1c8154080181d130074802a08000291265408050,
  0x49dc4c0014289f84001e100002507ffb8c01207408c001c0801cb51657748068080028d0af264801e16a960002236d20c00184d5e9c00e40800f67004bb4828e0800061080007f06193900120808f99000b1c800608000c50148f8802c080002f068800800607a3fc002401b734007e08159c100019080b4085628d000208801208000d301e194800a564cf0008c1956c8004008001a5247f68832a9485c40038080037308007f700520d000a08018fd07ffe0800e1b07f4002a0240b000060800191428d1c801eda26b8005478f4400006044f5c0030080a82b000544800a0800f7f100ec0805a0806641007d94800e297fb0004208021f1000a04800a08128d50029e8806e0809c6500877c805a08058c701d758805e037b9c006e0d93d00244080080f3e2b4881461ef07c0006ce6f5004de0855c1900003c800c03ffe400aa080127d010e88801256d4fc000c,
  0x23c544004a0806d6100160080d008071c900036080da08031b10274fc803a035b0800480cdde8002a080582b012f3c80560800fef00d3a880844245a0016208007cf0109ac803a0809c010001c8804e080772d00d7dc8008081fa6b00007c80a6a09110002408018670705a8803007c098005008032e908ec78804c081e54700051080501f1e70030c090ec803f0053258003ac0fa440002052780004c08186b300091880180800c2f7eb268800c082bcb50002a0803608007cd004e2482b40804ac500c404801c0350c4002a0800053080022d04ac410008b03530000c08003735f5e3880040805197035670801409a05800240813301000460804608004a9049854808c08070cf004f4c800a080050301a298805c2a7b7001a4da0198001c080015109c2708144be4988007e080e47100012c83ce8ea93000220800871193a1c808c77b9fc0042080006d08000ad1fc79100540803cdd000f38802e,
  0x8002ddc5eac480900808f53000f0c805608121a500021880c40ca290003808007db1f55e0807c51616800e6080024116301c80b2134478004208009f70c3324801a080f8ff000700801808013bb2992108018080058f07bce080b208000d3012ad4808a0dcc98048007f78802d80801a930046188040b6edb8003e0cc23c006418efc40032085068300031080300802cad000a30800a027f54006008000959669cc800608107ab003bd0807408004d5008c7880120876c210000c480100de6240012081caff0000c0806e0804e79009dcc800a0878c65000150802609d903f0000148016080004908002b32dbda9003e49f92400e408000c108002090e954d005a0801e3d0016a08082080064900c78c80500c769c03c00800aa935f194822e080a649002120804669551400201052bc001e08017bf0028b8804e1a6864002208091db004368801aaab5a4007286a8e000220806731003474801809b8a8b00000c806c,
  0x8030df071198803c04cd5000161bf59400d4080991700614c80580cafbc010208003df08fc88805c01b490003408089fb000a3882769a14cc009e0800ffd181fa08022080073700717c8086080958f0002b08016609ec4019408005ab002e848262080166f222a98817008002c500806880520802b4f00080480386e16bc000c08009ef007e3480064db5a0008e023334008479ed140030080006b362a5480a8040cec001e0809509005970807a0800c95363ecc80340e7d5c00c808008bf01e7b48010020c7c005008008f500a55c81e42ad38c004204b8b8001a08dc1c001e6212a800120802905059ad481740800b47a7963c81840ba00c00f2049db0038e5e323c0006080191b0032288012080748d00390c803802d4540064080c7570003cc800ed26170002823e2c000b60806e7b00cb0c8040d766c4001408002951e5ad48004,
  0x8054a900633880120802a7300a5d4800a0807897004080807e0800a6742366c8006176808005a080239502916c8030080013912c96c8308a10384014e0801ead03e388804a09440c00280363b40056019e6800640f13e0015821c9d0000a0809c5f000174801208000b50223f88026075a64001645f6000068082522f000a3080720c403c03e20814779000b58806243a7ec001e080505302aff8801e080080f00418c810c27300c000e090bd8000a0813f2700044480a8080067901f7ac80f0080015b01d7cc8018096368d00000c806e08037a900a50880f6084f0730002e4826470d024002a3f3d400028035c700036080149f0501248024080018500ebbc8042032a78003631af94001488732402c4303fec01f20874c8f00002880580800cfb012258801e07e0b4000c0d3e3c000203ab70001608e1b6f00006c8006085f980008,
  0x8085e10043a4807e080002b08000e310dbc9003e08008711720848024041614004003657c00f01856c4003e0804bcb000778803c0801f8501add0804ca9a17806983ba0e80016b4a8fc001e534c60003c2169480002080122303a874800c0808acd00e83c803c0811ca50009f4804c0a0bcc003e487b80002a08048970026ec80761434c001ca081a35d000dac801ccd7424005408032e900063c808c080a5430009bc80120802851021f70804008002ab214830803628b9cc001e0b34a8001e144b3400140801f9101636c802a0800d87143c5080520800dfd00237c802a085998008c2de2a00018081db070019d080420800b9300a2ac80c639f4a0017e080160900b21480ec09bd3400ac091914035c021db4019004bb94006c080d8cd00468c80020a2e80004e1795e4006c0803bd1002c548006080033d007900801c08009f700b5388008,
  0x55a0a0000808375b50006b080106a3cb0004e0802f750006248006080009d324918814a080022d011a0c801a0500c000180dfeb0002a53a9440022154c68001a080a7d7004844800c08003e500a394814a1e7268000608006a100f734800c0b368c00120daf300006029774000aa16a90008c767068004608005db9bfe1480140bb0dc5000004805a082d3cb000290805e084e3d700005483540800c0b00210c80320802627013cb884323973b4006003a69c000a806d30000e0807ba90181f4801808030d1004d84805a0807dbd015bb0803c120b78000c0800fb5005320801e080122b17e63480400800ed1012aa4803c1046dc00a4049eec008e08002f50d8a68800e081a7ad0002fc804608083d70011a0803c0804bf7001c688038080305b052468801e089a47b0001048016043410003008000fb127050808408a60fd000048801e08002951e3e04803e0800c5b0712708046,
  0x72498004e1502c40038085247d000034802e08224a1000f0080f806c130022002667001520800fbb0129448046262320000c0de8e80006c90bdc000208000c704deb880120530440042023830008a082d3eb000bbc8034083c3f500035480120800493c126f08026080f1a500391c80fa0800481053070808c0801db70041c8809a080551b0015848026080157d002f7880b20805a1300af1480681df6d400880803229076fd4800808077030005d4800c26582c002218b26801260937b4300000c811406654c03ec155744025e0435e00100080015108002330187e1000208038c500cbcc80580a7814004e02aff0002c4491b8004c083760001e08000b310968c800e0816f0f0000b880160830ed7000054806e02480000603271c000125be134002ab57278003008001b1080055100f189011208168bb0008dc802a0800827c74790817a0800b51009dd4840e,
  0x80015d08007cf00d3e5001005720400620a82047000008802808002f549c698801a21031400902f7e54017a283ed000fc2614d800fc0800859001c4080b2021c6c005008018eb04281480100c675c0048080adf300120c80481d5884000c08005e7397f5c801815e31c00186894cc005a0e31f0009e0805aa9018b3c84e00802a4f0c3cc4800608000b508000c7045bf9004022f0f800480800a61047568800c080069d03e220803e08429ad000484805802ceec000c08023c500269480320c31480018080049300e6388082080582701b2dc800c3fe27400541e2b8c0086069d7800be0cee2c0032080004f4e3b3880ba8f0b94007c08098a70024248002087c8af000028813614481c0026081c0510000b0800408cec95000018801208007bb38ba94809e076af8000439ee80000c0800aab8b94e8802615f994001608113ab003510803218e36c0592,
  0xfacb8004008070cf002a78809e03cf6400541294c4000408003b900d4f4806e08000bf31c1508010080014b00b3d0801e0aa4b1100000c801a08003f535d0e0802294a7fc00ce080ecc3000a0080367893ec0036080637700027880520800be91be69480144c8b8c007c080b76d003abc80500800cb51963cc80189ed434006608006230d5d188216080349100178c80c4080092f0054248072583d70001204bc0c002a12d87800e01b60b80142621a7401bc0801da50010148216080175d0196b080962bad6c00320803f37029d40807e28440400603e876c00400800e9b003594803608000bf029d188068080038b080079f007569001e22c5bc006c0801145007f6c800c0800bdd003814801c05f49c0014522754021c239c5401124dd4e00024080958004408004d5057730805a4ad1c401da0822c61000418803408002d70180c0803c12e4d8000e,
  0x262b0000e0800bcf05312c80fc08001a3056564811e08000a308002c5121b010186080109d0034448018080033b2ef4c480da080159b00c2f080061171cc0004082b1f5000b94800c0809af700024c806808003c700617c80a022371c00140801607004084816e16f630000a0b201403c6a29450002c0800869002c78803a0e429400240801c9900429c801a080122b1c9fd880300806ff5000c38803008187af000208801e080009d080022d01bc4d004008008e111558480083f8a5c00340800355148eb4803c081fe530000fc80686bf63c00ac082954300012c802a081f5d3000300806608886250000548036080003d08000470c45a9006e20b0dc02f40800d79002c5485a4080b4bf00156c801e08019fd033d8080185f919000260800871006464800424450c002408098c900a974802a08005bf007020800c02536800180868c8001403cc10013208024af000b8c804e08000f1080025f011bd100060832653000734800c0802b4b001cfc808a,
  0x8005770d3a4081a6080e6750001fc80be080010d0746b880021821a4002e028a280020084ecd1000068808a080065500bb1c801ec08f7801740803d430111e0804608013f9004f14824ebe88c800de0eaaf4004627b0100018080015d0c90008072185a54002a099be75000018800e0800d0102257c80060932bb100002080280802c9f0c591080380840951000320805825f7d000181305000042084b6d700015c800608001b10147f080b4114e88007e08c0dc003c080dd5700012c8428c5eb8c001808007e1037594801601dcb800140805d6d000dc0801611bb0c002a03fe400026080697100a9ac8030080036d0bc8f480be082578005c080007108000a34c4ae1003a03f2dc000c3918fc00b4d29f6c00da08001cd4bfd4880f428ca70026608001f302a8448018035adc000a0800419020ac08098080024b01d8f08148080699701890080a80819cc90000f08030,
  0x9bd7c3000014802a08db02b000058800a083722500024c808a0801b59022470805a6f6bac00cc080406703c60c80323939e00154663b2800ce0800737002b0c80460800067080010105d391023c0801cb701a768801622595400ba080045549cc08804a01e944000608000c1046f78803a0812f5b00063c8054080026b174c548026080d8f50052d0803421640800060804dcf0219fc805608000a708000e3146c9100886fcfc00086289384007e08065c501a8d8824c0a83a000220800d2d019cec81345018ec01260800959012158800408022000d808f5d23000030804eb21bec00140800a5787935c800a080385300fd088048088dda50001088014080091d053ce080225e76c400601178ac00420f07f8012c1a4780009e080038f070cfc80340800d2b011904810430abc4001c0a27d400420805d17001788800e130ad400c409c11400240815ddb0004ec806808006d9064dbc820e,
  0x801b550a6068805005ca0800040801b9d000c00802608003a9005144801e08b0551000058800a0802ff9016e0c800608029230005b88018074ef800200800bcf97b2a8801e1ee35c00460800d8103bd608038c39650022e081d311000a1c80fc08fa2b900001482e80cb56c002827fc9c002c7c7c1400043af3d4004221baa800ea0811b0d00053480c884a7e401b0080146b005314800a08003d10bda8080540801a230c6a3880060819939000324801a03351800181f66d8003a08001d3118cec801e01cc38002a65b6bc00bc08002ab07de64800a7483c80030037848005a0807633019104807808006d306aa7c800c0401f400247945440006a328280090080045d0534d880060a8b34d00000c801208014bd043c98803008017f500b56880860802abb006b9c8006044b600034084d08001a0811ae50035748306080038f0225b8819c0800d69003cc0801a,
  0x2baf4007818075c009c0801e2500ae9c802c1e6d640046080010d0469c88116a2b24c02ce08033f1003c0082a0422640003019cda0006e08006798c39e4801c7da9cc00322b8b68001802b76800881dd078000e0800821101cb4800a0803b03037c6880ce04c744000c0800d2d1d80e4823e081b10f002178813408000f13e22a080c4d51ff8000e0800d3f00158c80122bb308003a03533400200fa3fc00165571a8000242e27c00460800b111da4f8805a0807d45002f6480320800df300115080a0098cd000320f7e8c01864c83e000220466d4002c0478b4041808369400120aea5000360800c1162d984807e0802e970071b8801e3700d40380033c4c0004080018d054f3c80567747a8000608001fd2669fc800c34ef8c00ac22431c000e59860000043fca9800a8,
  0x80051133aa5880e408001b71e13b0807a0e447c000609cf7000a247656c03d20800e5718ae88842a080016108002e7050275007e03004800321bc9d400821ca0700054080094d9f0cd88018caf8d8004208007bb0087fc800e09d286b000008801e02a5d400f60802615002f90801008000a71a39708002149bac00460800233014520800c08060cd00ece8803001e198001415f5c0001608584270000cc8030081826f00027c801a08012d1056380802a0807f5b0004c480541ac6e4005e082d14b000288801a0e611400240800f95190c948070a1c3c400020814ea500018885a6080090703a624804802fac400585050140020082278f0001dc800a08006bb3dde388006080e6e3000204802a080e951000168804a0801ab90019fc804c093854b00003c804e083b845000060812e080017f080019100bdc50030673f9c00a6080052f019c6881403b97e8006c3bf3000010075a200006,
  0x80003b0800089c45edd000e080da23000740803008020ab003260801608059ed00048c800808027b9048914806617a29800961a83fc05763f3bc0006a32b1c400a204a8080014044480002a0802225001b2c80d06ca5fc008a2385a80014093f78700001080460803fbf01ed74802a0802209000ff0803e63091400d0080147109a7f4806608008a50bb278803801fe58004c01cc800024711d0800e6050dac0012032b4800a00800e75008508803604203c00bc056be400f4066a1401aa08087c70018d885180800e592a588880180800f2500a01880fc080390003a04b69c001a02cf98001808002a1080030501a559002a13879c001c080a3fd00132c803608000c1080028d085141004e6bdb7c00260803ca704faa8802e0800e952e9fbc8044021724006c0801d750194ec8016080bfb900a0b0804e08036d101a8ec80680803bad006bcc8004056fdc0072,
  0x50e11c001a0db1d800069716fc000a01f8d800e00801549007c28800608d694001c080011b01b81c80200804465000f8c80280800017118a64800e075208008a08410fb00010c804808003cb005fec802201e390000c0800fb327463880f80800ad90794f8817e08009a9002d3c80085f706400060804bdf02c0f08030080012509c91080fc3c33c8005a080c8ed00018481080800df346040c808808004491bd43481ee02ad580358448ed800120d3ca4003e08071fb005d08803c01d3c0009a42eb74001e08001af37b870804808001070b1e40812008085a3003f00807e0800e2f0ae0cc808a0804193043a708014095c48001c080501b00d6b0801e080032b0f44ac803608000a308000c56e37d9001a0bbc24003a18aa400060080476f000480806204eeb40082080943f0102a880bc8ffd40003a0802ac502ad7480020800b9980c1b88058d7f178003e8487bc00a0,
  0x80678100101480aa2ea000004062ec8000ea057e4c0020083b15900007c8012054118003c08002dd0aa65080700805e45000810803608001cf0208a4800e080011b0173d8802e0801e3d0867b480c8045e8c0054080358f0004cc83ca080003d0800095bbe9c101e67d847c01c808873ad000024800e08005b3050908802418518000121e978400420807ded006ed88006649544004217e3280054080008308002650cd221001e502fb4001e08029690013a8803a09af440050080266f01670c805808005f300459c808a42657000027398440052040578004e0805a4d0006cc80b4080023b064e9c817a08002932ca87084ca080bd6700077c8018d931fc001808440d700007c802e08000350ddfa0802008403450000a080282e8c9000200cb170001c0f91c800c8024ba8001e0805a6700fe74803c081032100382c80282aca7400f0c737c400aa194510003a,
  0x47f0000065a709400180b9607300000480404d86440024156804007e080011979d10080140772b800343d40d00008352960003c08001cd080048b009179003c080067f027fb0808402198800e4080188f010ae081b008033b9001b40802808150b5000570805a08005fb1d889c801e0800de704b600802a09f29a900000c80960804eb3000a80807209b46c004a13b59800700801c27000a08800e08024f7002714800c080dfb700024481bc080b5d5000364834c996144000c080004f03b754806e1072f000c60800de50025fc801608001cf0a69c880a20816f6f0001ec801e08bd77b000048801a080160912facc800a06c090000c0802285000e88809e8f778400040368c4006204619002700272f00226080370300e07c8026079178002877b3f8001206e24400360815e0b0008888006d5c7bc001820a624004410378c003a08000250a79408036,
  0x800209021b788066031c040012080438d02d788808408087c5008ed080a201a44c00be080004313431080201c8dd0004c08044bf0191b8802a08229550000e480f0080652f013c44808c715d9c03460803e0902292080540800ae53d38188090080221b0b0d18808c0803e77000c40802a0857bef00008c800a42a158002c04f18000280800137033f30801e09198c300002480800813f4008a08002b3d5c8208022080003d07ff8c80a40824e8300016c823a02c02000cc0f023800940805c7700d02080a808007090027308036080008b088b0c8012092040001e104fdc000e0820b3d000388803c08029230c54508088083082100096080120fc1bc00540800ed127e6ac8008080654b001cfc80840c4e74016608000135efa1082dc0816c610001988006080078b06948c802403eebc0008234364001c08020a10061bc804440a6e4000a0f0fc0013808074b1003390831408003a90048688114,
  0x1ff18031808000a303b138800c01d2a0009408017b907a0888032143be4002e08004ff0743e88024081098b0001b080309ef1300030080051bc5c7908032043c2400780863eb30001cc80f4082072f0000e481288f44f40112070380010e02af3c0158093d7c00224ee5b0001a080107905bd6c800a08006ad00457880d4467a800022076c5c0008a7d344000608002ab6b41a080ea080972500a5f480e20801bd7001bd8802a080445100288c8102080095f4c8db08038080024105a2c080f4080059f0028688024105d50003c08004cf01a4a8804a085ec0f00002c811a2a3b90005a08008ef02e4b481f6b4c390025402bcb80072caa2cc005a09823000480800a3d08776080ea080546b00433480160800b3f970fe080081ff6f0004808000610b0a40807c050658005a4e1e5400240804e950170ac803208df0b50000288028080121d30c7088008,
  0x24ba30000808013c305e000802e080179b011c7c800e969d88008e1288ec00a20800da30fa9988024080047f0065a0803e080092539f29c801208002870800427005cc1001087f6600018327630000625ebac00ae0806a8d000fa8800208285ad00044c8012db6520001608049ab0024cc8054080011b010e9c8006135d80002a0822b8f00057c800c080bf93005e2c808a0806d7f00180081c43264f801b60800d8b008c5c80340c788400360801ce10055f8807208000df7d061c800c044a3c004a08006553990e8804c080433900975080628588e400160550e00026080055d0065d4801c08011fb0025bc806c08406c900009c802a2c3c1000484e09600060080dcd3001320810abda8dc01ea080004f1cf3c8806801a9a8011201f04401880804a810002fc8004485cf40020191374001608013070aa0408012080017b080026503a3a500020801dd7000838804e0934393000014814a,
  0x81fd69000c748010264ad40068080dded00095c801e0801669004bd083180c42a000ba08128d500274c810277ab08003c08021dd007bd0808e08004a301827c804e244e1800060805449000f9c8036080006505e800800c08007ed0f3408801e0805c0501a5a4801208006f766130880609a08d80072080ab7100072c800e022f28006008ab36b0000b88004080ffa700030080120a350c003e080023b00ab2082b0080009d080014b03570100080809e530033b082dc1d0948003a0803a5b02b794805a080125f48d8f080720ab625300000c8060a2447c003208021af0045088022024dd4002407239c0006080b08d0077d0804a1646ec00844c520c0036080713300d55880220800ce3069f9c80380802b310152e4802e080001708000612f1a99002ab1050400bc20b00c03060800ad9029980801008003cb004ce0806202203c007c058be401ac17d0a401860801b47000dc08112076e0c0006,
  0x80035905ee0c800c08012af00f0fc801ad08788009ca8eb10015c0393e802a60aad3400346c5b140050080281b01351c801e08014d5056c688042100002b9fb6d480100800d8b005f048006080016708002e701e9d90084080007103d7d0802409232800240814f1500024080c80ff29000280800be1019c208018082466d0003308066080085dabcf8480020802a9d0169a0800a079314025a08012d1000db8821a080079f113ebc803008022a301901480120446a0000c0800f590b245880080ba0e8004c08cfa690000608032080e72f00328480b4b51b64005e0809e0b00f4c882640811953001b30805c08495df000148804e0995fc014e08004070800617006c610026191ef400160802f41000888803053179800300805135000ca8802c2d0430002e0801f49008bec805a3f3cc000d20802b4f000744801402c2cc0034080460104ee7c805c082c32f0004ac80ee04a958032c087c80b0000208012,
  0x801645002e2c82f60800f4309520080405b7280000c08044f90037f880181732c800060827af900009c8030c5bb0c00080800a97019d84803008000ef4939cc80169bac3000201032d0001e0cd0e40010085b77d00006c821e080a7ed004268803c0800ae709dee08046080327b0466a483420800f2900309080421522140012223998000c08183f50002d0809008157670007508044034678000c0804c0f0149f08030080ac090001d0806a08001b701473c80140811a1300028c802408dac2f00002c801e03ff5000580b13c0001e089f34013802274c048208007db0105d08054080026b0a0c8880120801ae30240a4802808010030820148084019f44000608001df0097208002080009d0469248078080359b002ef4805408004a33f67648312369160009a0800d4f003e04800e0806caf018e908028080092f181980802006004000400802f8100bdc0802408008a50e56c88030149ec800a2,
  0x1de5c00ea03bf2801ac0203b0043e08859f90000c482c2056bb00006082d87100047480120800a6f003d20801a6a21840004025614001e3aae98001a46bb9c000a080002908000e52b0e61003c02dd3800180805ad301e108805408000fb02d0908006042ccc001a047e10003a0800bf50130bc803e0800d55018c20801c8be8e800028613bc0018080563900083c803c0814e9d0001348010080b8f90006fc809e08053630036a081680f98f000c608003f1081fec80160807bfd001038837a4c3994001c080075593060c80320890acd000118804608001676b8b54808c0206fc01f608001cf01ca2880840800f670545d081aa0800287065ff4801e985da000080ed7900006080074f004d2c80304e3704005210000a74d394082c646a5c400060800d4f579b08800c08227f50000b080120800b5d005014801608001c101ddc080f20800de500638c80cc080284900268c80ac,
  0x23dd800360802c39006f2480320818b3f0019b8801208500ab0001f48064081b97f00012c8018262fd400f00806899004a34800e080040f62d850820e080011908001e701155d03060802581012e8880aa08003b3005b34807802003c00540add44001c4921a400620975a000ba19655c008a0913d800780a137f30000088028080f23b004f98801409b2f00106083bc4d000084815e0821e2d00015880222d1bfc002405ba4c00180da1fc009009348c004402185400cc3d10fc01080800a81a3954c82800800e6b0a443c82a808030710037e48006091217b000040801c05c1d8002408004250492c08020023c8000b84991d00026080f3d10008e4800a080027708002cf03e9d1001412e7080052821b8c001e094ab0300001880380a011800720c067400d01965fc007e08007c3058008800e270854006c080019900aa14801808001854988fc804c,
  0x80139d0016e4816c0fba8400320800a6f00a288803008049b50009e8800a1d06c4005601bbf800160b6ae4002a0813ccd000be880086dc928000c080bb3d007370803a436d7c0098088067b000074821c0dee44013c02c2d400d2,
]

theorem S0 : RSFrame.seg 52999654000000 52999654997294 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000441444010111054511400015414555545445515555511514515510455555555515555515554455514555555555545555555551555551515555555555555555551514514515555555555555555555555454555555555555554555455515555555551555555555554555555555555155555515555555554555515555554551555555515555555555555555551555555515515555555555515555555455555555555554555555555515555555554555555555555551555515551555555555555555515555555515555555555555555455555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999653991808 0x0 D0 7561 = true := by decide +kernel

theorem F : RSFrame.finOK 52999654000000 52999655000000 52999654997294 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000441444010111054511400015414555545445515555511514515510455555555515555515554455514555555555545555555551555551515555555555555555551514514515555555555555555555555454555555555555554555455515555555551555555555554555555555555155555515555555554555515555554551555555515555555555555555551555555515515555555555515555555455555555555554555555555515555555554555555555555551555515551555555555555555515555555515555555555555555455555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999654 * 1000000 ≤ n → n < 52999655 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999654000000 52999653991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999654 <= b) (hhi : b < 52999655) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999654 52999655 RSData.cov b hb hlo hhi
