-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999769
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:52:27.133485+00:00
-- url     : https://prove2.me/submissions/729bfe88-f81f-43d5-a907-fe30459f6de4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999769. Every even n in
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
  0x8004630446d8805a5ac09400160804b6d009f78803c01cd700006080048b01161c811c0adc6c0034080fbb7000d2c809008011a50b097c806073bb34001216ab80002a080006b080051b062e75003c08b56c00140455bc003a38e428000c084600008a080098500177c8012080026b16cd588030022f980014078d40003c760468000a1f3a04002408020e700f2c48086178be000d60413040336080057774c4d88068782c08000608009c790ca0c84c008116b90007448008026c74000a2fbab8001408005b301096080160800af3876c0c80e4099c72300000c80141babec00421cc70000780966b0003a08024af0022bc804408004c713eee4801e0800943004178800a080012504fd948012183360003c0804d8d000a98802a0b2f5c0032080293f0018108028080019908006410131a1000209a24c001216cfd800160460ec162a,
  0x8001f30091788036080586d00090480d8081a5930000dc801808a75e10000c4801c021c6c005a080013301fec080320800e5d52f2d4809c080020b0800277008bfd00240800d3f008c5c801c028fbc017a04ab5000261305ac001669fca8001822b28800aa0c9a1c001008042e304bfb480c2080076160e450803069f2500030080095508a890801ec230bc004e18933802522fcb0c020808000bf02e14c80bc0803cf7007e04812c10e35c001601ba9800241f1700000601fadc00320905900072021bd4000c08000c7974e9c80700804735014f04802a08000131551608054088b69d0000a8801481af70007e0808785000a8482f4bcc8840040729fe4005a2cdf48000e0812491002bb48022087288001204725c007208001072d6210805aaef87c0042b67768008608782dd00016c81c2a02368002808006bb017aa88038,
  0x810c03001b80807c0800fa1001008807e0807f3d01485c80120220c8003209933400660231b8005a0800bf500b6e48064080037719dd54803208014d500278880120801e71014044807835b49c002a0801d39067d90801808007cd66dfc08054105418016e05fef4012a0802c35012eb8817a56cd54001447336c00cc08009d902086c807c087a1c700006c80140a4c9c007208016d3000c108010044d3004ac0823f6f000e48800a41eb54001809635400360800d0f466f98800801ad8800e8080084126dca880120d776c0050395a440030480ed4006a0f5fd0006e080bbcf004d748004348c2400181597a40152020a08001e06e92400c608ad700046113d3c010a08180a30001d0803c03dfa8002408068c500023080580800469115f2080420800b8900d83c806008001a503d20c81da0787c8018c08000fb0cf210808c,
  0x808909003888802c080044f110c808030080a6c90080208046085fc9300021c8018063354000807208c002a0a9d00004c08122ab0008e8804e206f1c01dc0800c413f2d94801008012af0a6284822e08000e53a66f88414080a2a90001b0804208016bd1d46b4801a0806b410135288010080006b08001330af57900720392ac0038080d7830002e4801c08069b5000e34807408199550004e48012080006706a00080060801f7500155c80102e3c5c001a0827827000be0800a080099b0020948002a1f848006c084850002a0800f530018f48042c8d69800dcba5520001a08000610748f480060979a0003c34c9e800e855dbf801c208143d700026482180975140018080a0f100025480580804b5900f99c800808005950a534c800c0801c730395448094082166b0008c4803e055708000c01ada0006408004fd6a3ae8814a02807401ce0307f80152086e9f300009480ac0852cc0056,
  0x800685016c2881f6080236b064044824004c7340194080051b2638cc803604cc18011e6ea45c0092080c2890010188016525234001e08012cd2ca270803008010911f293080a86a1280003e08012970028b4800c080586f00163c8028080ed650002f480980800815003a0480940591e4006e08000bf08904880d8049e88008803262801b20804b0700702480c00800e8f0038a480549b966c0054080085901691c80820a4c10000c080021d05eb78804e0800c5f00cec4802a0802dd300340880300802149000a98802c59aef0001208039010279ac80d6080759d00e460806007a76000549bce9800d808001250e9598800e1bb24c007e08013bb075850814a982c540282080be7f0037488460084cb05000048800208a3ec00060565b8007201ac540024a768f400220912a6900001880420e004c0020080eb6f0034cc804214975000a608148a90008dc8036,
  0x80018dc9f57c81686fc17400de080013d0163b080b664c7440060611a5c0064a88acc0044084cff100004480240a387400300804c3303ac6c800608fcbb300002080240e13c800f0080004f080021d40787900424287f4003403ec34002a0800d85001cc8809209842c000401d67c006c0814ee50009cc801e04d3b8005a08015cd12099c8290080ff4900028c80244bbc14004c0800971008a8481d02c4f44001c0807f4b0088bc8192bcfb0801085ae208001808000e908005a70217990012366a8c004a14a970005a4323a4001805b534005e06bd900066088b6150000248074108c0400120807d030002d8800c081500d000dc080a00800e1701c200803e101ad4011e08075a70014b8815e080011b12de3480180971fc003a0808dc50016f880020821a91000304808a08005db5c16b0801e0386bc003c0e98f4000c0800fd1025fb48186,
  0x1dc000052059d54009e080401b0575208028080780700333080a843e18000140299c8001c080010f08008ef00fae10150080051b029880800608002c500ff3c81a6079cd8000608006bb0f7b8c8024086695f0000c4805e0b41f800428d14c40054579ec400901f51ec005c1277d4005e024228003604202400200afb14001e0800a4973d6908010ce99100044409258045c08001f717b49080ee080035f009c84801208017bf012cf080189857a000501dfe40002210832400780dc4940074940274003608066310038d8806616b7dc006408003ad005ab48018032ebc002608110c90016b8802e080016108e4dc8018080146b0734ac821c9e148c00de090a9dd0000188032086165d000074800a080178d0a0c50800ec262c4007809d027900001c80c0080460300ef74812a08001cd02fd30820c08040f900626880701ddee8007e,
  0x8097490003ec805a08058f9000290801609ea8df00000c80080800eef031124808e13ea680146a6dbb40126054c8000724da424002a08028db0727b88016080193300246c8060083c4c000e27724000100800ed50485a0800e08019b51a17dc800c01f4cc00d29cf6b800a6080074f011ae4808c836a440064034e5400c808009ad4b913c822e082914d000070811808000470e700080f2080055104f3948018080059f00ae04802808001eb01c6bc80060800a63001b30801880cca0007e15c87c000e0ca38800882311f800020800d0f003914804608006df005e98800c0801c8b004890803c080116f011ec8805a080019900e4248060080201b021c3c805a029c7001b20803577000f04804c0d16640108745d7c00504a657c0030728b3c009c26301402e807a98c004c03a74c002414484c008c0802bcd029cbc80e4080881b00101c810e,
  0x800f0d3cfd0880680804b59016868807810ae1800ba080144d00e594813208ccc0b00002082861fa70c020c157574000608019a900e470801c061cc800021ceb0c0082050550002a0807703002d84801e182ee0001208012b905157cc03208000a3026a98800a08001b1233a8480140800751004f24807006342c002a080553900112881d666d0fc02080781ec015211ea080030080069d02726880480853ddd00021880129082c40040060c24005a0801c3d19e000800e080011913a88480540903b2900004c80a81e68ec01ec08038d7001d1480a663e8c80182080103f08e1e48010080841100029480321d63c0003c080006d0800089023fc90034083d6a9000060800c08066b5001b18801a08000650f63ec803a01a820000c38407800a21472f400120804e2b000d2082880faa7002ac023418001a0802bfd0a5d1c8052a1d060002a080c71b00354c8014,
  0x83f8750005c4809801dc9c008238eff80042084e2ef00003c802a06cc30005ad738ec0020080f0a90016ac804e02ce60002e080349d01e324800208011a700140080120802ee701342480180223c4000608e6903000020804008015910028e08014080701f00335880ca08065c50125c486de08003d708004c10046f900a811faa8005c2684200016080460900039c802c0800061080016f041ecd0016080021d4cbd50802a08005c904169480300806023000654800e0809fc70009e08010267000003008000ef080013d0107a1016e7c4a24000e0800295104198802a08100fd000154800c4de1b4001e0800133025400801e0800f7f01e434800695ab08003c0808851005d40800608068ef000fec805e08001390420a8801a0802ddf00064c8004065bd4004a037ef8009608015f7003b2c804c080025f01f32c801a48d210002816956001040a8f8f100000880ee1b834c007a719c980046080061101fefc8162,
  0x7a874008c2f8ef400042be5340020080c02f00a57c83460ffc480012c80424002a2681a000440800241175b88801803d91800246d7c20001e0548440090080271700088c802e08000592b1ad881a459c5e001a66801ac01c008024bb007044804e0dec480032083bd2f000634811a08000ef021f20802808005570f1770805408007c90274c880300801a93003888802008002c55dbca8800a90e22c003808001190b1b0c8034b3f634019a080075100c818804e08008274c6c24803408001670ecb8c80f20802077025540804008ea40005c08b01eb00002880ea08007bb07e65c801c08029d508973c800c11fe8c00063938e800501fb878004e15d294002403b29c003a082bcd30003608042161cac02400800dcd01b81c83380a5b44006401dfac02d20801e71000c80800c080020b03957880164e2f0400360829a9100051080ea,
  0x8006ad003308809a051174001a01fb10003c08024df013f488010080269b015b58800c8cca00003e45f2bc000a09360a3000030804e02c3c400120800049080059903fcf1000e0c45f67000004805a080156b055a20801c03b7d8009c01af700014088aa3700005883c008054fd00d738802408046790036808028080460301a370806cd0219800603abbe800144ef4700010078450003655146c00060800427022d88801e0800df349e03c804e08000ad1a8500807446982800220a54b6100000c8098081df4500032c803a08006530a0bf0806c0800a21b3cfb8806808003b3004ce8802809f918017c02b1c0043c0800209291df882c0080120d041b88801c0800d2b458c108002850eac001608013570064e08038084d40d000190803c08099bf001298801c080042513b5408006066f24013a0801ee3160cc0809a0813a2d0001d48006080137b020400800e0800db700e2c4800a080554f00eaf08006,
  0x800f0b26a63481da08000c7080055d0293c1004cc586f80018039d98002a080e363002e2c81220868a130000a0838408096e500093880820800f0d0f7ecc806c0e16b400240806c97000b4c803208014d5044f308018080014b080036d044861000608000b55cde3c80280834c3f00048c80300daa9c002a08a0855000030800608003fd01926c801e082f43d00052880980800d21077af8800a0939fc00480801b47000a2c80fe082e4770007b8801601eb04001808009eb0159cc80602fdb04000c0800443005dcc80502ad54c00be084591d00004880140800fad27b48082941331c8041a056cbc02b80801e4900c1dc800408005a7004dc4802a08005ab012e888006049fd4001408005db0207ec8040080020b02f37c80060d0458003c4d526000a404010800240819e89000370805208005d144de1c805c08005fb00fd24800408b08c000c080a87d0001a480121000011080006b6d323100b408020c5000fd8801a083d37300016c801e,
  0x3280c00580802e7f001a3480020807b190014788046080089b0ef2a4808a05c568001a0802ba500055c801208010af005ed0805208070a50005c48024080130d04b4748102080dc8500504080fc0813801000bb8806e08000ef0800151017d2d403a9e5c6802f0080055124cbd882bc0804705003a20812e08000a708611c800c0801f3900095c800a6329b80026a0807c00340800e2f002694800e0a6b680186427664005e080bee7001f808026156224004601bdc800180802ee7002da880260abf4c01060808b13000c60804a08030ef0045a4816008002c500b694806c086634002c0800ceb12bad480de080bfe300062080b81bf630034217db7c02d801c304009a0666d80056080db3b0001f4803a13c5a8000e080163900f74c800c324c44001e9d9538002208072710052d48024371d0c004a080010d0176f8804008d54eb0000188030080160f072768802a080029300d1948098,
  0x8163d9000564800c080388f00ba9c8122038a280030081354d00048880040800223080042500d65100245c938800540803cd10009c0801e080300d004104807e08000611641a8801e08008db22653c80200804eb3003fbc808e0e5b3001b8083a13b00008081c8080017b08001b700bd11009a080026508004cd0067a50042080013300f25880540596d000120bd7ec029c08021e903dd24814408cab670000448018080382100055c800a080010dd5e47880540f1bc00056080011501dc44820a0816baf001400805e2d720c0014a8cdb400280802cb70029dc80ba0800dfd0f3228802a06c0b4001201bc6000b6249dcc001224c0700054081f75900096880222339640036080202702d01884700507b8006a142a6400f0080083300c27c802408030fb02efa48014080016f080035500d0fd000c5a4fcc00b2080151100403880120800d3d6d632c81da5ce320001407a308004208028610115b48006088d66b0000b88006,
  0x1869fc00960800013080070914cb8100ae080146b000d8c83b6051098008e08047bf000744803208001c90800409017b89001e080006d08004190253b5000a08008bd036b28800c0803749002010802408000535922a8809208897c001e080047f0184d880a0615df800180804561002d48800608002a10c555c80500c221c0028080078d0047dc801a0cf7d8002208314fb00009c80320765e0002808004c7002f708014174398006c5be2f0029a22855c02fa052468055e1c5e2c000608119ed001720804608007bb03eea480123d02900006080348b0086ac8018664e6c000220000055dd25080125c5324000608000f1018680800a0800f9505c0348012080037311f3e8808408002f900aa408042028a64000812c07c000a4a5368002402a390001802766000380800fa10015b0800a08000bf3d63d4801a0818e1d000c08809a89004c00060800209080033b0089590012202a7c0048,
  0x45b8401022087800018080002f0d29708040082d07900009081a00b8f9001e008011c300529081e0080013d08008dd00bf31001c348498005a1fb5dc000608053e90050e88014470e90006002f5f0009c08b4935000028800ac4b3b4001e080083f0084a8803c08000bf020df080a2100002913c4ac80d8031ee4019a024b480046080041b0153cc80241de86c003864bdc4004608003d10b5c98804e0800f43004cec802c0df56400300805261010054804e0801d3915360881602a5328020011553802460808dc50003c4801cafbb4c0080a5a514003c04a2f4000408005e700fcfc80181a381400ae01a088000c0801d4b0697e080440803f7d000478804c08043a9003780800e0af0340006080013d024db88034b6ba70000808004493213a08130094380020603dd9c015408004fd00e0c4803e084c1bf0003b0802e818b140024,
  0x807d39010f3080300800293100370803008003cb5ecf90821008006071272b0800c0803a0303cfc88034028a70008c0800a210035d8806a08008ad81191480a40495dc03ae428e00005a218fb400047c3d94007408062d700052480460543f000b403d0f8003c0801b3100f330804e0800259015e04802609de6800040800565013500800e62e67c00100801a89003504800816346c000a09ed6000081e63b000a008003a90276f08066081a02f0009b484ce08072cd00709880060ed84c00a448392c017e0801529016ba880da028d7400dc82e9b400600800cb905487c801e02b650009808005cb17e300804e080a021001534803408002f51461e480203d34cc0030bcf6740054081b26b0000a4801003a23c000e16614800540815adf000310800408005db07cd88806e080247d00367c802e1595d0003c22105800140829a710009708036,
  0x86e7b30001b484380800c25001304800a080148d00adb88008080227f02384880120d90fc00185a7d2400101c926c003c09c209d00000c807a08007e10031d88052093419500002480480aa0f4001e080025f080055d0061c900500538d80006080094918914c800406996c008c08006497e3d04800426e4340072086d3db00012080f6081dda100048c8024080031dcf5b14809e080074f00bbf0811e08396a30000e4809604a2f803b6079f6c0052200d78003c08000df011580800e08bc83f0000348024035e6c00b408155d7000adc8058080071f023e2c81c809c9c3f00000c80ce0802c81069a288018430ac800128514ec006a080027700c8d0805408000830800119062b9900e40800ffd0012c0806e20e93c0016080033b0148688074080b839005470805408011a701eaa8800c0caf700120080051b080062b007a910006196a5c0010080089b01b75c80ba03f1b00026080085d3971cc80a008112210003cc801a,
  0x80ca8d000308801e2d2c5c001203d9880066080092f01c2f48030124e14000608000a30ae980803c0345c8000a080106922131c801408006dfcb4c1c811208425800020c69ac000a08017e1059e50802c22bab8000c080d9a9007b20800a02ec5c003c0800841069564802008027370654d4807608043a5004c68809808042430016b8806402493005823d608c034408046d50005ec801e2f4578001816fb28000612dd2c002a1fdb28005808e9a0100001880c008028970273a88012adde040020054e84001208035c3003fe0800a080096b004fd48006080b2690060c08038101990001603114c008408000f108001af0ff0250096339030002404b25800320803c5b01de84800c080021d00e174801e08014e30ef3b080e43f888801081305e8023408000c50429b080160284c400540807d1d00063c806e087c7e100008080be0244d40044,
  0x8202750000d8804e3afe54000c45b64c00360803d6f0004c8802adabe84000c4aad8c007e08023b1031770803e1c0e94000c08716cf00002c804c0801607005d9c801e05c0e800248b20600012109284001e0802983003e408008089b70005408001a508001b71245294030080e4230007e88048080016700f538800a08034bb00057c80a4080460902485c802e09d1a0004a080265900a774801802ca5c000a080007f08000d301f039004e081b3b300189c802a021c1800486dcf9800089924e80058168bb80068083f6ef00005880ee08000e502c63480de080109d394ce0801a0811b370042048046080b9ef00942080266aca440010080680900b4cc805a1d5800014a080013d080048b03bf1d0150080274d018b6480260806ff7001d8085200801c09059c40805c08e8e800460800ae7001ddc801e08008ad0072c080260cd7bc00461b4e78001408006410044c0803008007130132208024,
  0x2b6244000403732c03ea0804207000df88006080069d0dfdf480860badf0007e080377f00409c80a8030014009c487814011455675c013e0b5378013008001fd056148806614ea1c0018357534003c08185890005f48090099f6c002608964800760b8c5c000208010e703e0088154080395b000870800208002e33f788c801c38753400123e5a70003c080059328c458802c080a31f005c008012081a1d1000c1c82f208007132f5b788018080259d004f68804808052970242e880027b395c00244990dc001e2fcff0001008037d502b1708170080067901819082ee9cd2dc000c46afec02ca1d7a78002e080019108004b10178ed00081b523c00120822009000578801c08007bb13dca0801e083929b00006c8018080033d00f2f4801e08001e700f2288030bc7e88000e0802881061fc480820801b6500cb28802c08004eb0b0c6080520d72bc0072,
  0x324ba000960808bdb0041dc803e08283e70000b880c008001af0462c8810005f7a80066080201b003324805c080008908002e303eaa5003608005d1137f7880b82aaf3801e20816cf30021a4814a051ec000a0021f00001208002330065c4803008005fb007a1c801858509c00684abf24001e080327b00644080040809acf00037880f20802429020884811414675c020203c2e8025e081ffcf0006cc80780800a6f01e30c80140800853aeecb480122e2bf000280818527000720800c053ef800140800115071b6080641c82e8002c182c80000a08054df004be4807e78c21001ac080146f003358818a61cc8c00120806c7d00186080500800f5b01d9c080520800a9302568c807e080d591001920801412d91800660800805026b2480220fb7d8007208001fd022adc80060800ac1006498801a082eefb0001cc802a08a490002408021800400800277006738805008040bd000ec88132,
  0x8e2840032081c80b0000b0806a08007c9002154802401a7b4000808011f50027ac800c38d514004c08fe6b300003c808c08da7c001c080e053000e94801408068e10041ec80660800f59002cb080660805b8702935c80160a57c8005a8c54dc001816d9340066080268100ab1880680800683007d4883d802e6b800ca27d29c00020802f8300229080100800b030103508096035904003c03969c000e080009508000df0accf100460827aa900027c80247d009400020800b571eee48804805c22800a8080563f02c3a880460800ce5011f1c808a4d9a78009808011c53cb4c882704e1888001008098830081d8802a080040702d5ac80080802ba3001acc80660800d0f001358804c2b31a000060c6ce4006e83219800041e15f0000e0803ffd00127480fa73ede000120912e400960802b4b03075080500800be1186f5080ee0be7ac00fc0800c2500e13c801e,
  0x801fe7002084801208002510b59f080520800043296cac802a08562b50000a8808a03d9a4015005981404343cd7a40042080014b0294288040030af8001a03587c004008092d700a5fc80062c9ef8000e5994ac00040800b29004c5c800c5a5e74001408014e3014a64807c0a830c003294cb880078082f81f000088800601a28400c6094490002a08003d1013a74801e08002a501df608012080de1900074c8054080023308944c8088080017b080037700ba6d00388e3e3400120355f000e8080014b0f73e0801408040b704f148800a08822610000cc80cc080006dd846148038080ed79004834803c050704005e084545d0001388024a28d60014a08011c3055494801208009499876d880b4169980057608002230e34cc824208310bb000130805e0801d75009b048008222be4002a032e90002808000ef03b0a0805c08004fd005f18800431bba001040488680022,
  0x70550000a059dcc0032080fa80066118b7c003c08006476ad59c805e080403f055d88802c08101c9000a60800a137ed4001e0800827547cb08014dbedc8008408001330308e0802a0537c4000c08008510020fc8054080543b009d54800a301398007a08023f30008fc803c04e41c003408009770021b4806c08133c7001eb480204848bc001007d1b4005c0803a4b00b644805808048f7004194802c042c1c000c0809fdf00868481de66fca800f80812659000118808216e1bc03b08fd9c402860802e39008ef880aa01b0940004594f3c000802932c003006faf4000a080007f4da918806208001c937a8648022080835d000990804e08001cf1406f4803e05276800162b3b540026102140003408048a10097088014080191b0020f080100f9c90002608004690602e48022134d000062084d43500026c8256c10e90000e,
  0x8024d701a52c803008023630e9f1c801a8534980006080093523fa8c800c0800ec3001c5480100f5d6c001a025c30002e080003d08008bd04d1fd003208026b3101210810c080124125747881140800295025dd0802408002d70066a8800e0837d7b00063480304572bc00e408010931e78148018080085d077aa4801e08028510027f880c408003fb0548d080540813c250029288224080155f1e0c20800c03c038001ec3400c00420cd98801d80a73e8018609390a50000248006084ebd7000180801408023dd024c88800424d950000c080184d00d1e8802c029920005ab8a4dc00060826423000520803001f3c001d8416eb002b808008db04452080963ee4dc009e26c308002408111730003d0805a131a2c004e08324590002e0801208001a31e00dc801c74c52c0068a1626c00240357a4000a29fa48000e080c8a10003bc802a0a425800cc0809e8700c13080f0,
  0x8001cf015d5c804e441c9000180808143000a20800e080049da235bc800a588f30006e0809751001034801e08004e10bbfb880180801877005b88804e01f39c0012177328009a0800b6f028df4806c99e6ac00481a4edc0030081a4ad000384805a1d48b8006c080010d08001190326a1001421236800844e151000ea080227f00091482081b2c6403960cd7a0010a08c6bcf00005c801e042cb00024534718009408000a3bd6660801208002391d4264804808003cb00720c80080c0f1c000c081c4410000a480120801777000aa0806479a3880032081076500017c806408003e5017afc8044061ce400240811a3b000184804208002b39549f8803c54ea20000a0372e400120438a8001a080026903b974824c01b68c03e80a0d9400060800b1100234080504870a00016080009703f534801403ce2400ca184ba8012c0800f9525086082e2,
  0x8003d104cf748042080ab0d00b8b0802606310c00420801acf0efb40800a2c27dc001a08040b1004ee8807803e1e80040a15bd8004e795834003208009ad1588b8802889e2d80084088f443000030800e080149910ce04804619297800a408006f10d4140816e065164004802f51c0130799254015c1f2c24004e080002508000710ed4e101921ca424032608012fd00ad508004030078001e577cec0060080069d05c43c800e0800c5b04ef1080d8080159b09d5208004080025f04d4d880381b6de800420814d370000ac804c025f44004a048cf800586cfa68003242af94003403a98c01b208680e3000158808e751df400800801b3700349c8010170d9c008c065e7c003c0a60b4003c7d2cdc002208018df0208b0804a1165f4000c148474009c080bf4d0005b480b20800f4f00e59883f80800c770017088256,
  0x20fbbc001a083a8530006e080580801ddb0079b0805408034010010c880440832c45000140804e080051108005d500881d000408001df02be3c804e44610000203d9cc0001008002230089a0806604194c00200d7d64007605ae8800200b8708000a0ba90c000c03ee5c003c074e2c00240643d400300800d1305a93c808408040b70012fc82b281d71000d20800b1119a0dc82064f0d0000725489d4017e08011a105f9a0801208000e503e1b480062efdd0005c0ce888003c08028bd002bc080540800b150017d88042080040f008d0480224da3900080996550009408000df057af880c608050b7004884806608000a7024db08008080229f03a040802a0808ba9000bcc801e51de7000180802b6f01bb0080040bb518002038b91800720802c090016cc814a01cc400586180000739cf6c802a08001b77e612080306e5380007a0800821004664807c,
  0x80cff10002308022083d3a900015c803c72e394006c08036f700aecc80a208092470001f8810208004550188f4854e08212f90002f8801608035650006e4805006e2b40048506a14004c0805c1d0008ac804408112f900101c802e080f06b000360803c0801763013c08804e0802abb000954801a33d8c80036024944002859c0ac000224f058003c0800f43053920801eb10214000a0800377019470803208108ad001264800a0809b9f000df8803c0ac4a00392032fd4042a03af380018080015b05f4a8801a35a3dc00463344e80050aa3fc8000a06806400a40bfaec00220a3038004e0c9a2c001239a488008c082de710008e080240391180030080076d009368802405e0d000340800397080069d008869003c18ef7000682d56c0005820bcb00008c2f600003c0801b65021ef88072dcef14001c08031ed008e5c800c,
  0x8001f31bafd880f60807ba9000794817418241c019008006bb0f1b3c804830dbcc003c0b130c037408000f105d88c8024080141b07d59c807c0550ec00d236aad0000c08034d307e798805c0800ad90117a08010081e923000240803208001cd3106e48004080088300203480de08022670008588036af2a8c00ec0914bc00ba08005931cb92080540215a80090080018d4496c8812c1ea840004028efc00024079c680068043e080426020bdc003a2c6da80012673b6c00840800527499e24804e02c2e000ae08001f7874b848072080096b01b2a080ec080036d0058b8807c08018fd0331b0800c080033bb393b8800e0802fc300070c80060806a4b013b50808e085e69900006c802a14e4a00044081c703000088801008016bd058ed880f6a0278c00ba084690f00016880302ae1d800aa0802d89000a2480246ba1540006077fb0000430262800ec,
  0x80028d5f79a88012080003b0bf004803233c2f00076169d64004a067cd0025803e68002380800107080024b041eb1005408008231a629880720870f8d0000fc8038080016703ed44800403fdbc003828851400460801885150870c0860800d1f004a84802291a1c0002a10d0640056080036d0800425018c410040062c40006e0800e8f02f69c803a28c11000263a3f5400460800581447ac8805a08001c901e294802008019db005c848148051d740036206298009c19929000809732100064a580580302080812f00ee4c801802154400060819d8f0007e8803403e58001ee0802f0b009aac8244af412400a408008ef002734814a05dbc00126080026b160e4481024198d0005208000bf05b704801e080089f00801080305e245000362b619400063db288002601a1c40016080014b00c6c0803c0800509515658800216cba40066,
  0x800f4305569c83be080235100f9d8802cb9c4100036080499700034c8006080112702e2f880220afc2c0072080085d211e3080a2081cd2300048c804e0212700066080062b052c14804a13fe5000522af8dc003e0801b7f010550805a0703ac0006080a4d100d87080e8549de0001808004d500b85080060e7c0c004e080645d00d7b8802018da08006c16b37000240800bb900a28880220e3afc045226684000581d55f00020020050000608002ab034594805e0804b25025e78804237a334004e08023bf0186d8803e08090af00fadc84420800065027c18804e093490f00000c8002080027708003df006fb9005a08043af040b14800c0800209080042d0132d5001c0be3d4000208005ab012bc0801208000c11f8cf480540820e79000e6c801012ac14000c0abc6c001e08001d3028800801a080650b011adc80422079b800283f3c18018223c38c00a2092bc3500001082bc,
  0x488b7c016236bc9800240800ab52d9920801811f4b0004008683bd000150803603594c003099447c003008021af01632c80908315ac001405e67c00a808e97c004608013eb198de0832c5c1ff80078080210d00d1c88064094830002408017ff127c688006080178d00692480aa08011d10043b8805e01e894001a441518001c083c1bb0000c0809c33a8180066ad19fc003e080a17d004040836c080013d080037101feb900220cc84c004e08002cf024d38804e20546400020800029237968800a02376c001e0904980078080100302983880180ca038000e0c638e30000048042973b38007c66fa2000060802e25006d14804e08019810a3ff8800808821f5000028816008006f101b10880e4084c60006c08110d7000be880860803ff1046c248042080028104df788066080025900977c805409998c008840b6cc003208005e70479508246,
  0x81097500089080100800d2104d070800c0f9d08000e080827b0135d480100cb8a4000e117580007c080f925002448801e08026530069fc801e08dea8700003080780800283006d2080d80820239000cf080cec74ad402e6080009d08006ad0174d9007e09b634d00000c803c0800c8965f7cc801a08000a719d0e080368f3dac002a0807e6b00136080840800209080026504532900e87c0cc800624e8b3c000c0803bd700982c802e080067f006f908002113c5c004208325630000888048080319104fa3880f406d170020c1dc3f8001008061c70054a8801e09aa82f00000c8012151278003e080285d016edc8072040378000a02b644018c080085903d17c807e0800f4f0013b083c22eb7b40034082662d000bc48018080ac090035f4807401bf340022080010d014568803e5408bc00300800071080024b13d73500d60804ab100b5208014080142f002248801232db9c00220800cb53646508042afa3340230,
  0x354d800ec08674001fe0a33f400700822477000084808c5154ec0048080955f000664803a50bf38016a02d91c000408321fb000204803c0bb014001a080100301b8c08042113744001c4a5d7c0054392dfc000608b7883000030814608001eb08002e302c8c5003a0801f99066f9080e408000bf24655880a40bb5400100dd0040025a080044305e64c8012336c880030080067f002a688004600d80021c081a639001d5881640800a49027c80800a08c61c001a0803605014fd8807603879c011408043a505226c812e0bc13800220800c6107617c801a0800da300d930803c0856dd7000118801c081d6330017a0805654583c00a6067f98011c2b7c5002b0063630002008008274374b0809405fec80044201520000c774c58002e0801aa7002f64804208311cf0000a880e40807f630110a081f408005ad040d1880120950e1100001480a2,
  0xdd523000120864b9b00009c801e08ca1fb000030801e1c14e400122000003080014b560ef1406e080849500fd84806c456d240174080109100a8d483160802ccb02ff5880ae0a651db00000c802c146674000408000c5029244800635418000d2072444000c08001df01fe3c817a080022d03fe70825208083cb015f84807a080429d026378805426d85000360804e9101b9c480583d48d4002c27b6fc006c0801a21001484801e0800a7f7ac548802a05bce4001c223254003e08029110061008094065b6800800807ba1001d38815c8260a000069c7c3400c6171b1800a214cfa400d2109a20006008000bf23e6a080160d2abc0006080092b0032e88050080017f020fd8800408003d700ae00804e08001bb22a75480840800f59005c4c800610d1900024b5dec800b0170548000408000590800067199321006c0806cf5005598806e0462dc02504a361c005a,
  0x801bc5180c48802c0802807073430800c0800a8b02bd18802808009eb16ea68800281c92c006072b4dc0006080254f00866880240c2bf000a208021590015d48012071db80040081152d005088806e08036ad001c9480fa0802cad0a56a88042755184003e041038001c1889400032080358d00797c804e08467ab0002c080184792f00034352788000e794b9c004039d83c00ec0c3e7d5000004805e08014e7001de884700802987020f68819605f8bc00d808012df00b07c80440801619042e4480c008021c7041dd4803608046250036f880300410a8001c0803167043710804e381bdc0032c4b5b002340811bf100117880302fc6780036080ac1b003d94801808143c30007dc802e080002b08000712deeb1001e0803cdf018bc480264b2b78003a0801e2f0029048066c88938005a299cf40038083eabb000374805e0800c5b0090188030080038f017ef88068726ff80064,
  0x801d9f001704803c080015108003b3016e9d0026039e50001c05d22800200bf738001008d7c150000188024080006d1a7c908008040300000603011c0024524fbc004608000a70cc66080ec0803d37010388800a0b0784000e0800b934e8de8803008169d30004488060080015100bed8808401fe50003001b050003401e34802a8080e159001f18817e0cecf402760812619001890826c4854f8000c0801aab068300800415a90800aa3cfe14001608069890181c880a80801b2f000a08800640704c000808003cb006f8c80240807dad0008cc80061721f8001e541a5c003c08a93af00002c8006080877f01268880342172f0004e0814da3001554802c029f1401180802291004b6c857608008a5001f80802a0cf7a40006347a6000209fd8e00012080003d080022d044df5001e0800cb302a080801808008f900313080060803fe90011bc804e080496d00fea88010,
  0x92720002808003d701db508018080065b6769e0802c0803ebd04e3e88028053b98009ca752c0001808012cd254910800e62a134006c0801c270039bc8016075e10010e0800c2f0e37cc80020353f000185b18600040080766f0068a0806c08002ab008b3880120802e03005bd4807a08006bb085cf08040080a10b0009308044821bd800a230c364031008211af0000e481560f9ee803d415a810000c02dff80006081dd9b00064c80663f778000180828b530000b08082080011908001f30c6aa5004a9e5268008264e06c003e080004726e82880040382b000500804973001510801208060230220fc802e02403000600824ecf000b708006279084002a4c4790005c37ffe8003a081c9d300078c814608018f50615c880065c89e4022c08140dd000d5c80ea080019912e1008042709374001e08001d31e0b40809e972ed4025c0f55bc03cc,
  0x47df4001608113dd002e08826c0800d0f1dc69083fcd391c80022b4aefc00140805707008b94801808024f5006cc4802e5c2200000604d64c001208001bb08001d302d8110008cb9bc0001294bf1c001008009ad02132480e411d11400120ce4f000a8080085d145d40809c0b0598002c02bb70000a06e25c00fe092310700002082b8375ad002088c196000184314f0001208003fd1dadbc804808000c7060624801a1695c8000689ba6c002e080052f006ae080800813c0f0005e0804807b2f0003c0801f1b002a08805a021fac001e4e8b58001c879c300048080026b08002a504416100c01178a001b808008f5002650804e2a75740022080041901ff5080b4080314b000dc88006084715f00003c800c750da400420800167150000801a080016f014044858026f0f4003808086a700d4a4806a0fc348001e08023030028ec8056,
  0x8061c700583c819827d42c021602a128014a029794008808005cb06e2bc80300301440060080abaf001a948038080354100215c800a060bd00084dc7ce80066080044f02c244801a7cc568010c185eb002f450b4e800143c50e0000408001d3029e988002451c940064048bac00120800b3f038ef8802c0813ddd0002f0800c08004c703a238804208007c31f2df4808408001b7011fcc813604c74004023d03d4004865d7a400780801cf900189c80900800823019404801408018850045bc80060800355005758801e088406100006480482b419400300800853d17e8c8012081fca3000b3880340815be1001d108008080510d0002e08016080f11b0001a4804a081855f001660817802c5b001e80808e75002ae080049e7498002619e164003c08018c100b20c802808508f100012c8020080d745000ddc80120399e000ca0816abf000abc804e0800c0b012390803e,
  0x8002d7015870806608ef44005a07053000c80ce540001608010f301062c80200de53c000a080013905cdc0801805f97001920800b6f01368c804a02dfb8035a13280c01d804272c001482ff8400283c0864001246af88000c3d74c0001a04ba3c000c07efec012ca2742c000a02f74802b40893abd0000208060405a60004808007b502c750803c01aed800062a523400460812d0d0002408018226e90000608022bd02df6c8024080dd1500384c80d20265c8003c50ce2001140b902800b6080263b0083ec8006080a5e9000200806408012fd010d28811002294801b6080279b009334807c080652100621c804808043f901146c801808114df000d44801a0801bf71055c080d60fbb140036170988007e91c5cc0038034784002208004e1042fd8807a50f3d4000a08002dd01ac70803e,
  0x30944005a082dddf000b90805a08000e522fbdc803c08001cf05aadc803a733770000e01d3b4004808003470113d481680dcffc02020803a2700c2d080fc08014cb00fd9882d8080b1e5000158802e0800be13dda5480500805a3b00371c812a52d2c8007469b6f0000a01f26c014008002bd00bb3c807c1e968400140c13dc001e080010708001cd0e3cc1000a1dafb40006080244100936080860803dc102398480ac080045d01c53c801e080de0b001c8080ec44040800180800595008308802e080007f080087101c76500a80801dd7006b04807232b7b8008c081245b002cf0803c09d38804fc77616000200800067080013d0ee16100480801145004ed080ca0373ec001208003ad00c588806c08007c91d4c0080080e7bf00088080023302e1a0801408004930060c881f802e4d8020a081183d004eac801208002f500cc508004082393b0003788060a2e5c8001e357aec001a0803c0d04ef288004,
  0x801b2506df9c817a08000f10147e08004080b5e70067f883de1d08d4008cad12e400062be7a8001808048b9001f48808e02eac4007808036cd0044f480080854bb300005c800c08005657ac7ac8004081282d0006b48006080a59d0004808024082b7e7000168806e08016a90d0afc80220801f49002298806801abb8003c08010e70622d0800a0826cef000bc480381a725c00120800a61001cb8802408099d7000620808406114800340802069014a308048b728e0005a080052700339c8260840004001e080285101e5b0804e9630d4010cabc06c02ae08156050009a080880492f000cc08004cf004428821001e64800ba0d5e4c00140816ae3000b9c800a08013bb297108805008312c50001d8802a949c4c001e4e0b380028080158f03f7c8802a0800b1100c1a480086d8634002a08011f5005e708030381710001e4e8b6c00360f0608000a09f265900000c8038,
  0x80033b045a588388080031307cc3881a008003b30f19888072ab535401ea080833300075080860dcf9c00460800ffb202c0880140820a29001670801c111f4800020c10baf00000480600615ac007208009a3139f3080340ad748009601c4f4001208007bb1c4ef8800c1f2000001a0801d3f0f43948046080033700a8c08020337d00001c0523c80044080139300554080cc084f4bf00033883786d57b800708781a8000882124800040800815035640801e4c74cc0032669fa000babc843c043043c50c00300801bef028f8c801201e798001e080167506af7480c0082640700065480202f15b4004608018670023408056080685d0148b4800a060780005a086e977000024801808009850353dc803808001c90095a480d292b868005283034c003e0831c5d00005880a20801ab10065d4804c035b74011002122c01360444000116,
  0x80144d001114808226e4a000021d971c003a25edc8001a0809d010015bc8016290bf800860854bb7000034807269ea98006008005fb379388801819d968003408004c70030c0800206840400061f2cd0001886f4800006daa1540096097a4800420f520c001e297e48001c08003d17dc4f08002080095f0ae19480361b946000461101e4000e4d8b58003abfd024002c108c640028554064008c08008a5014404809a075cf0022a1abffc034e967220020a024a7c0036080026b039fa080f608007ed276d0c805204c650000608005092e1004800c10c8cc01440d82f40012a2480000060232d4002a0328200020021ee0000a080166d0415d480120282a8007a08014210019fc80120806efb000730802850e740000e080b0bf0086a4804c034404004a,
  0x43faa401920258b000460f7ac4003c080b07d004ee480182d47ac00020801ead009308801211eb2c00160804d29002418803c0d0a70008a080425b0235a4805c45bdac0048080051bc1ff5480c40800185b232cc800c1b6534001e02a198000801cfa800340800565a2d320800202662c0070cc87cc00240801e4f14328c804a3dc120000a085d4330000e480380812eb1000bcc862e01bc00026011a44000345c27880012080078d1668cc80443dd5dc0016080005908001eb41be01000e0a622c009a08000896d7af08024051fa80060714558000e0949dc001e0200b000d208036bb00097c8028080015b073eb4807e08003f5008160800e080157f00100c8012032b60002a080aee50052048012a31d380010080036d11e038802003c57800048b0d4000b408009eb5b621886300e4d0800420803ea100e8d48008,
  0x8000df08000fb04ec71002e04a5bc0024081fc6300012c822408000c156ff0c81960800f17008a78805408001c9169830803c0cf9a8007808033830226f88024b04600001a0366dc00301aa1fc002204d89800260806ee90147bc80820800c5b037ed880360838927000444801a0815ddf001a6880162240f40024080363b009e7c80b4738fb4007403db4c0126469478004855ead8001e080f07100067c801c08146a500045c8018024684001e083d93f0003a881b811b208035a0807d3f014bf480460800ce3001d8880680802f27001448807809181cb00003881ae0805437014a84801226b608008a08001b10d89b4803c0804285001dc4801e051900005408002e300c708801e9ecc3400240f945c003c029e8c004e0c27c00024041328001a03ce7400460807d1d0029b88002bced4400060800515009898805408004634201008156278aec03f0,
  0x8198cb0013e8809c1e71800004092d05700001880302795e800620804c5500601c802208071f500f510801408020ff00ef688082080045d5c90dc803808287f500016c80183104e4003a2ab7f000120608f40020081e05b00100480842ce66400480818c7f00086c80ae025628048addaf5400b40801ab903456c801e080005308001914167c10026080b71d00034480183fe45c003c10066400120800c9100fb688124080194903a32080020801645000d948100053034001e20ca600008032890004008079670035d0808456e338001248bdfc00029d3ba0006a06cc3c00320800d210753c8802a9b953c004808085f90009048112089d60007a02a79c001c70b8dc00689022cc008a080210d1355b08246080048b0057ec830c7d0f44000a080993b0003d8801404b530000a08007130384fc800808023f90407cc8046a0cf800008,
  0x484b005060805c870007e484c608002331482a8801a070b1c0004080914f000c0c804e29ec80000808008270d6b70800a080070902f4fc806808d266b00004c80060800b3f0407808016080106907c344803c0801df50085d4801201e3a80014080d1d50001d0800445b3580008080c145001978803a0a7d9c001a0833f41000490800a08009890150fc80147676b40042080d12d001a90801615482400080ac5bc0046080006107d3e880029b470c002e08023ad00eb3880740d2e00007c028458001a07424c005408015491099ac80104a9e5c0072523d280092b3564c001802f984002e08050930017b8803614e5fc01aa876df80306180000792d06cc37208000b30ca6988014080089f002260801210bb6c004607a97000022f434c001e129e900012099f4c000c01a19400660828f790001d8802408003a10709a08054,
  0x810b5f0005c0804008015cd0095408002080060d2ce8a4802208027350d6338801e08079f30002ac804a0811b21001e98800a346824008c08018d7003c74806a08014a1031ff880c8020ba800180810d9b00018880340800fad56400080140409480040065418002cbd89000048082a5a1000230818608039fb0024f484e6a9974801080800137080023300b739011a0807ced001d9c802208198950024f08006080094d3d1ae48050195e24001208010510079c080164a59d4002a08047890008408024083748100013880064bc09c004a2283b800340802b55065130803c0450d8000c080022d29406080ba0802f51031a048054087522700006c8026080f25f001fb88022d0c194007801b1740012108ae00030024540001808000e50d9fb0806226353400ba08004b1013fb88016039fe4004408009c70b212c805208000df2ec200800e70facc00762502a80026066a94005e,
  0x393aa4006e08039af0006f8805a081e7610000ac804208287b90000a0802a063794005a031568001c0800e2148e9a080023d150c0024b468cc002a08000c1080034701928100280d7af0008c3648b800b803da5800060802fe7006f5480300704c4000608013eb01ffb0808a28733400fc98262c014a08001a507d0708464080201d00114881da0800fef21c45480120800d2b005d70801c0807877000a38802c0800b7b6554e080dc080630d002bf88050080006b0602f8809c1ae5100010080101f00a6b080ae0801ca30978cc8006366f48001401a6e000a60801edd190dac802a0cd080000808001f3456730801c0800b11020ad880a40800ce5004d90806062daf00034080611b002aa8803c080154902a7b0804e082c6990003cc839c859014040e080946300276080200800d5502c960801c08003f140f998802c056f3000900800301078fd0801607b2dc000844459c00ba,
  0x2be9c03ce880fd000c008002397f3970814e08089f5003a74800204b410004e08a844002a08005ad1a8600803c08002ef02a7d880de08ce84500002c806c0800c5b4975dc802a08009ef001ba0804e0800ec32753e4804e272de80004080060704fb6080f008003f1017b8080c00b6a000042ca7de4000c054174001203cb400072089cf110000248036080277f07dc1081f44ec72801ec0800d1f008ed081fe0800bfb01cbc48094084f6d5000324800c08eb75100003c8002bcb0f0002e1f44840048080a51100210c8018972384003026aa7400b00801bc51ce604803653070800660803d37018aac8010061a1c007243ebe800440cedd0004808003ad1d84c080221e37bc001e0eb440003808005f3030b308046080013908001b105088d006c335cdc0048080029550853c803c0ec90400b4080050301c71c85ea94dd98013608020fb08751c8024,
  0x34adc801ae080006b23166c801208013ff00c018803e08006230395bc804608000616b0b2080120800745009fcc8038080016703255480540800223007054802e090454f000018812c805ad003b4080121f16beb880209ebe68004c0942f001b692390400c80810f3f000b248006080b4bf00035880540801e9502ca40804608507770002dc800c0800277d628c4800208018df002458800c08000652f780080040807e6b000318803205e354001e0a7ee800ac097e00011a0801c19041b14800c2c23d400540800c07039edc80a40800a1f21e07480b423e1e4014a2436b800fc080036d004870814a08047dd02d00480a008330fb000084823411946c00fc37314c001e080017b08003050230a100200367a000100800287006f0080060b40e4005608e0b63000028800c024c100024083e7670000588046080155f00234c80060801d7b000db0803c08013f902b1b880c2085126900002c802e5062c80126,
  0xa4bd040038064ffc00b448d6c403ea0800f67002b70807008018550296108042080003b04cecc800ec78770003a4059fc000c0f98f400065e51f800b40800e4b00243080ce046214000a083b70d00006080388d2ed00018d1cc0000b40322d8022075f1c801c4026ed0001215329c003c08016a908e70c807008172e50004ec800e10a9d800100bc3b800b408003010383108018070c8000540809053006c7880ba0800b29006f3c80e60801549000c9882a608001cf0089548148080d489002724801408bef450000148076080099b05230880248828a00018080103f002f10803e44839c003c0a7a4402aa0803bcb000fa880121ad984000c2bfe3c000208015cd001d088072973c1c001e080b1310033988088543318003663276c001a08054df000e08802208001f30d0974800c94670400a404aa8c0006,
  0x8002d70483c8802a03773c001004f0d400420802531000c60801e199d04005a08138ef00045080780426c00036029574004a501dc000307512a0001c0803a4b0050888020585278001c04593000200804be9002f308036080038b021e0c8024081500100341c84c60801517015870813e080240501127480900801d0903755480260802635042f28801608161690000e4804e1000043178080837808070bb0039308032080004304789c801c08004430038c4803e08182710001b8801208005d5018e6c803408077710038f480260f31a000600800c771747a080a808b997b000070802a0808333007a9c80220801945002448800c0800313036ba0802602fb5400061403d8005a08007c3002914801018dbfc0020096b84008a0f9ce0001e8577bc00f432c69401ee08000293879a0826e0803dcf05436c8020153d5400066268b800105c4be8001e08001c90872c48030,
  0x809ebf00c40c803a08000c708004690140e9000c080046302e6b080060806e45004b3c80300807ded000d4480140803901056bf4802a080bfb9006338808a0800b930074ec808208002e308004ff0076b1000c087bb8001241a81c002a080004f07c740809e1fa53400060800a63109dd8838a08002ab0111ac820a0801d39044050802408028f707aba880646603c0000c08066c5004e48803c08001fd0ab09080800c2870001013a67000300819a4700033080961cece4006014241c00aa0801949027cb080520800d2b001824800c0c2634006c02754c0002b033c800c4025a700002080098f6007fc80b208013ed147138801413edc0000c35afe800340800295013a4083e008000492c3b00805e6f2634001a08016eb002110808808008ef289b0080aa080040f053df480dc3c3cb40258080003b0e59d480802c4194002408065b90002cc80362883100042080cf19006ecc804208010690016a88078,
  0x805bc9001fe880820588fc002009c1240054080468d003f1c80220803e2f0024d8802601e6f400821f6e18019a0a526c036a0800dcd13de8082c408160330004c881f2269c4c000216f8d0000a10487400441c4a4400180ac564000a08003f501e7b0801a08125990037b4801e54cf40001208068ef0008e48042121fa80036032a2c007c059244001a080024b02728080340a84f800121b2e8c000208fdedd00005080649f661800a41fc8a000185941d0001624c17400260eca580036ce3ffc00601a6ee4002a080118d0b8f88804e080173303722c80460800e57008970810a08087dd012e5c831e08009eb00b840802a985b94001c4d2f2c002403480c00320801f7b006a288024080058f0bd1c080300354e0056a0ce37a90000048022082eea10005888024042c00004203aefc0050,
  0x80f8d10024f8801c080004308000a321462100720803d3f000684800e080012502c620800a080279d00d4c4805c080184913009c8016081568b001c3882600395080162b5c9ac01d401bfa4013e080009d710d408102080538700095c80600802ea50448648036080aa590008508034081794d00016880a202589c004e642cd8006e01cf0c0040080a55b00d35c80420802fb3003e5880b40800c83004b00802aac260c00320815bbd00186880124c6d140046080006d30f6d88018080089f016a88803c0814183002af0805a080480b00195c8348080107b002a0c820608023030081208178080c8b700015080181f7280003801c5d000220802363001adc806e0800aab2f90f0802e080005902ae4c822808000b32a437480260800e5d014d68800c0f4f60008a0801c99003ecc802e080268f035c70802614812c000a087d3e7000090805c1032c8000628f6cc003c31379c00400802e3f0a61048006080146b04bf788020,
  0x150250007c0800449007668805c08005fb597a0080b40800aa90137c8815414985005600800dff004f10812408001b1d6132881ac08002ef00b7708030107ef000100801aff004e308008080017b01d9008030071a2000180806673008d508010080007f0cd9b0c05401d7a80018081189d000768800c08012bf005fa0803c0800923019a28805421294000420800a9f85497c8012030c48000c08020fb029b808020099440001c08024af001ba8806c0800409043ef08014037e6800520800d0f1338b48032315100004007758000326631640004081d02f000c0c800c08281870001a4809e080015138d64080ca29f3c4002608074e70096e0811808000ad19f710807408176e30000b883160806d7b00875481580429f400ae0800c6d0143f08100080e681002f70810e0466bc002a1000047142da080685408b0002e08005d55811b4804a0800b6f0066e080b8080368b0029d0802a0800aab4b6aa48002,
  0x8bfd8001c0809fe500c540801861b9900038080871700206080540803455034528809608087f70027048012083df0700011880360801e951a20c480543ae6dc000408021a10012cc80564b32200022090ffc0014037d2400a608051e300814880ea08024a10049a4800808000531d31d4807821ef44001c01c164000608000df0800359022771002c4d7638014e18509401ca198db8003a080064d01119c8336080008b168f788014080286709ec00804e0ae1540046037f68000e1799b4002a4111b800280237180038080074b007e68804e02aa2400160800e5d109320806e18e50c001804b9a4004e08005cf0aa1e8826808071ad00e118802c19ca9000700a395000ba26550c00cc08a924001a080b381000550801c0801a89001218802408b471f0000308044126778003401ae80002c08008a5907858801805d2680024,
  0x8c028000808001f768b268806aba1aac0006ac6278000c0824701000ba0801a08001f302589480420802a730006288006080056500c3648028080b3c50049d4802008b52a900005c817a0800b030022d8805209723c002a080035fd56360802c08755290000588084100001d2cb0008004080033701d7d8805a0807f3d0007a480d20800aab2354a080322157bc001c08006d309696c803e3cab8800225766fc0002080011b09cf40805a02e34c00e497498400041da87c013e0dc8c000c02ac0c0045649485c020a080031352ef0080384fa15000180826a0001228987c00127dc008004e637d5c008405ae74001634b6480020080156b0c5578802e0800175062b74802003e39c000608019b5170fe0800a0802813000864808c024d0c0082092b4a3000030800202867c03340577ec000e07c70800540808231007c008084,
  0x80032b08006850052150006080722f00c078806e08041ab05104480160c4860003ec13f9c0058298e84005a080023b32eb0080480610b0005a14285400c814132c00c608008bd002c608028080089f05ac30818e01f22c028e07b8a80318080349d00de98804220b7b400340806f8f00275480c6080107b19d0708050080a4cb0028f080160801727039ccc803208002b3006d40801c0800b9995c9288012080698901425c803caac1b4003e08003c70751708078080154101ae00803402a078001e08ab640024080033d06ab24801e081d9e900088880063376d4004e08002234e55b080420802fdd0008c480200d780c005208a4bc90000488012080002b0c3c6c80980800a930085c48010421cbc0002080033b0800409008931003608002e312e2348040080010708001510cbc1d0038080c635000b6c80942f0cdc007e01f050000206ab1c0004046d7c003c08000c501e54c82180802af1067a0c84ba,
  0x80019101ff708012083753d00024481742ba9fc0262080250100a2608012257d6c0096080029500af5080c8100006b04b50080760957ee500000c823c0801ba70889dc801c080618b00e4b480480534e40018080260b00096c808c3ede2c006a1f9de8004442acd001d8372a800044b86928001e210934000c0800c91388934804e0801b2509d618809005e5b80084093be0500002080460825aa70003b48060080015108001b1012f85012208003731bc970809408003a100c528800208003df036d9480820800fd90063608018911b500054080157d0050e88126807abc00260237d003ba170e4c009a08004fd005d788230080399b043a488078095bb8005208008e10158c480aa046b4000120835d710006ec8028080078ba03f2c802c129f5c000a080bf8d000f60804406ba58008208002a117765480f8032c2400a2303c20000a38ccdc000223d418000a,
  0x81f97b000198802c246c200016080019910296c803c3caa6400f0239ed4000802a734001009228c011408000c708002dd01460500e4081b7ed00039c805603b2d0010808004ffcb6900800c0237580012035314003cd34e6401f60817e0026a01a76c00381c3d0c00a813c724010208eeb802da0c321c003e080403f0004a88012dca35c00160b0b68002408062830009008020171ec0000c9500f800280801877170808805c02f560009499b56801ec1c536000360800b115dc35480187516440002080006108001c9034401001208005e7005f9c802a5b5098026a08007571c2fc4814808c3d6300003c820a080011b08001a5013c51002609d3a59000014803aafe5d000386512200024080a7b900da4880660855c450001b4801e07073000120d21f4000402958c00440a5acc00100fceac0086,
  0x20c808000e0800aab01f1d4800a03e7a8003c080051706e25080180800167cc8040800e081f415000d4c803c080253d0fbccc804604b7e0003e32acc4002808046390006e48012534090008403538800068e8d5c0054081147f001a64804408028c100ead48028036054006608bad000f00865f5f00003080081dc420004e093318d000014805e0f9d980036cdd34c0038276d3c00420800727a302c880961cde64017a0804c9300911880240802add0a81c08042080025901a41480820bfbf8001e080335b07f65c80020806b59007808802408002bd025c9080100800071080014b1da3910006080238f00111c80ae080163d00283880c8083ac4300062881fc467160028a6fac9404fc08128a10010148002050f50005e100001da1163c8008299624001208025ab055d2080341109e800080801241177398803001d4080004081339100204080140802cad02bfd88070,
  0x8016eb0134488016080480100135c80e6081254b001be081f608002d71bf05480da408e80012a437fc40116080026902680080a0080002905874080202e1a80001c080059f01cf0880180654a800080800869010e28801e16e61c00cc08009430073fc821c086f4390000bc800a08003ad004398803008350710001388134080076d13fe20803c08032b7001d3880660800f2547c47c801065f79c00a4080014b85e31c80581f7b740270080111500398481b63da628018c0bffa000560a8ba40054062e240016080097700276080500846b7900014080040800c89336a68801208004630210cc802408057e5000a74803808008a502eba4801e0800a3d047960804202a97c012005fabc00a208005ad07c53880ae0a318c00361db63000a2080a58b000424800a02ff58003c08000970bce80801408017c90e15c880280800265425478807a0800509032aac843e43c618000a080059302856c8336,
  0x716a00018038c1001b608410cf00003c800e4f3bb80012a74eec002e08014bd062bc8800c6aeff0000e6702f400369e1f08001003d9980044d0a9e0003a022b3c00485bc47c00980c7e3a3000004801808396230000748024125d1400600801345017da4807808fde47000014846c080057705307c8012080011b2e69688068080659300056880d2082dcef0002cc80f4411abc002c633374002a08064f101b7408006085fac00820809d000080819f6d0002e080701101c0000c028878004e0805ba300297c802c0877fa500007481c803aa8400d208024cd0228808004112fc801b80800821072a788028080046308cf8880060802fd105283c803c0801a7b15050481ac18cb14002408000df140f9c804006b82c007871de4c00489552cc010402c68c003c285014014e0f1b18008a11eb0c0026,
  0x800f953b031080380806fd700cbc08012080030519cebc80660800b471ca4d080b40804ec1006568801c0802b4f056fd080680801c8b012fe0800a03234c01f421539c05dc01a6d4006c02029c000489afcc001e080ed3d000450805408103490001388018899d48003c024fc000121ee9ac004a0800dcd0b6d58802298e40400a4265f6400f6080e2c9000110805a0fe7bc000a080d43b0001c8802a0756fc0014080605300033480360807f310002e0803a08000c106eff4804e08004c7004dd08008080cb9f00184081ba79458c000c080d65d00033c8012080077909f150800c3d00c800300802263004038801808003b30049c8808a0800239080025f00a1c500440800b9b6c61dc819008001fd6e490c831805a75c021008004b100d5fc80300802669000a5c807a080056500c4b8801e0801381029644801e7b92b00048080035900598080060816ab900023c803c0eaf1c002a08019a90019288184,
  0x801169001004804623a078000c08006d9089e50806215890c00220fe1a80006080205f00bd24801e0800581137b808050085fff30000a080d6080534100bdfc80260800c0709614880844df660009c0800d4f18c608801ec547840004080156b13c26c801408114eb00010c81125e25e800420800161593c1c8026bfcee80058080b91d001ab880541f7f10003c08000b50800469015ac9001e080c3e300048c809c89bdf4000c08007610113348048a9cb0c00060809517000a50801808002a50b6d608042080122900245481fe6b59e002100803085005e8080540800e3b094ed8801e080be250078fc800809363db000014805408055e7003e8480103568bc001208080ad003360803ccd2168003e082bd0f000064800c08708fd000094808401be8400241206ec003008759c005408050c900077c80100800f4700129c8036080026b0075f080505f0330000c08003fb08d0c88058143538000c,
  0x8825cb0000fc80e04d68ac001008005e7002bec82ba050bf0000a08000e308008dd015bdd0006080036d88ed5080540800f4d2d3df88048080044502b878800880f00800600800b930014f8802487b980001008002510abae0800e05e69c003601b8a8002a233f84000c0ef5cc0114080138b001ce4803c0800773013774809601b3e000ca09d56c023a08007550c09188168080fabb00124883180d318800086f2e58001208016e501d44480961ca158006408047cb011250801a0ac12c011803102c0006080025907260080b40801583001e788008080463d0035c8804c06e31000320800d013858348030082d6830003748024066dac0066080157d0021e8800a071f34000e0800ceb0047d8807e52ad14005e7dda500008080001d0af9a08012c3529400dc08008c312a7dc80141b65fc00660804b3b000f10812c080044302b5c884800d71e80042,
  0x7766000288117df0028007e510001a98519c000480b674000808127b7000154800496015c002c3a7efc000a833430002a08012b502952c801e0587a0002a08018f5005c4c808a080017f00a0c880800805c870218a8800c0816e9b000460804801d09000c02fddd00348080015b4e8c80804607fd7c008608090fd003e688052080397d0016bc82640e63dc007a4e8c7802560bdf3c00060801d2100a1d080c82a97400060071f800028080130d275610801a9e375c00042563140062080014b02aaf08010084dfa7000030801e080074500bc4c8032077d1000a60f2694007208407c90000c0800e0802821001574803008004550ba5a48018080234500f04c8030367124006c1010440136080de6d00195081f87c980000c601b654007a0807b1900bd80803c080078d0043e8803c080032903b1d080ee7b3a5c0138,
  0x313e0c00260801ad500181080580e1d8000140321c8001e8b3e3400100813dc500039c80300803eff001794802408028f703470480144e7d44000c1ee3bc00783afc64007008023c50e96dc8044a0b9dc02500d8b4c001a0839ac7000058805a08159950001b480720ae13001420d830c001a94851800be757b3c003c080020b01df4c80f825e0d4001008025f903b69480604dcde401d4284ff402280bf7fc003e082a24b000160801283ff2c002248e8f800080a85d8002468ab20000c080051b004268805a01a28400180398d400185a68a400662c6de8002a1a4d3c00700801a1100621c805a0806965010ec080420801241000f3c82940800d03002ae481d0091aff100002c80120d23d0000a0c8124005a01df5800380a587e7000008800c0800653045b00803c08023ad07afa88144,
  0x8f330002a08010b100866c8072d0a338017e1928dc002008156250031b480243c05a400400801fff00516c801a08035e7001160804801fbd000304f84f0002a08c564010267e248002a080006d080016f0b28f500c6080a2d100125882680813c930004688012080062f0044dc8002080a099000400804e08120170013048082088896d000120804e08019fd1ae3d4803c080044500c68480360809715007e60804a9a2a84000a080b3110002e880de0801dc500ffb4808cca9c0c012a08000c501371081e60800d3f01b69c81020893e530000c080800cdb40004e062fbc007e059ca800b402be4000b8035d300056d3df2c001208008ad02650080f0064b200166080103d05670c819a08000fb21746080d0cf7c80009001ea20000c08029c30c40c880240800035146400800808002870196d080660800a7b0039bc800a08524050000f08098293c20026e0800761004d6482c4,
  0x4320ac00660800aa91f54a082460803871002e3481a20e21d001580801200348080281b00097081802c2ab000ca08048a1001194800c02ff7c0014091a1f90000448006080358d000fd08040092b893000030802a080136d00768c8006081c3af0004b08012082027b0000cc803208003a10883e88040070518002408000a301c800800e248714002808005fb4d3b448006080276b07a1d8802008031c30018888090080366b000ad8812a119c1c001455b41c0132080425500aa4882c23c15e40168080269b001bcc82ac080c22100360c81ce08000c564500080c0080007f0de7808096029f1c00aa08005c9005c00801202824400120800455049d48802408001fd00adb08010080024b08003c701635100180ae2a0001a080023b141fa480cc05221400b206ea9000ba080a8a9005afc80560801ebb0085d0807e0d58a4000c053c5c0010621d5c000e0800f95004a80802a154e64004e,
  0x802ea3000f7880200800e95110d58802a12c3f4000a08008ad006570808a0833ba100005480500808d0b0006ec81980800a574c4b548118100001d0ef4848020822f7c002a0b7ad800283ed558002c0804e530006808024a73f08006a08006490126248026080033703e938805408010e7504410800c169b8800460800503081354801e08004ff0bf0d0802c0817203000bd8800438d0300042088ecc00361cfa40003c4270c8005a2dde8400a2080341300939083f29fb204030a0801faf13522882180414680016080127300657c806805f1d400304307cc001e060350004c0802327057e8880ae080f77900036c804e080081533c4808008080050b113d50802a08014d503b45c802208013ed005688801e0845ddb0000e480081ed694000a0800071087c48802a04622400320217c00010080011508002410230a100141a9b180046080508300927c803208062fb000ed8804e,
  0x4ea95800c002cde8001208064f7002bfc805a02c9c0004e13d18c0040080014b03558c801a0865d410001108040bddb90004e0805c0f00254480180b08d40042027ba000c60802635006ef4800c08000f10655a480540929ac0030080bb5b00018c8012080204d058110804a1938c40078080dded0023bc800608009a90e95c0804e0cd3ed500000480dc08006f1003eac80ea08070ff000cd880380817689000328804c080035b02c31080080800347025c00803c08ad7670000388010105a08004253a72c00d2318fc0036608016750cb40c80140823fb1000074803c080b1bf000184801008005e700df5c80361a8968003808002a108002b30066f9000a1e6324004408008230090bc804c0801fb50007ec8150264bac037a08000df9e101080340845fdf0000a880e608063f500098c801c314cdc0032080001f08000b3606bc1000c0803bd70262d880100803f5f0048d8801a080a28b001a8c8006143e580028,
  0x84445500028880c805f948030408005ab2c6a60800801aed000300804a89000370801608006f7099b0480660812cbf0019988018080c997007248800e2acadc00100526ec001a618718000a0800ab50291b48006bed7780014346b10006c481dd8046c028aa00014031ad8003008087a901302880c00811e3d000a788018080474d00789880280800d210eeab8801a0802fb303e0bc801c080ea71005c7c8072038118003e04009400600800b290318bc800c080004399d1ec800a0496e000300958800030080f7eb0022e080b0080009d01e1c0800a0830979000a2c80ba08000c103b08880320801945001004803c21235c0094080123100126c807a080005306a040805808003970068d0800201e76c00ae08156f500185080c40802737000ac881080804bf1033d68827e184ff4001237e9e8042c080017500c020800a08003e519cd7c803c080023912666c800e8123680030,
  0x8002a1080033d005589000c080024108002ab040511000408386690002b8804a3adf7400340771b4011a18bbc800080802e03004a388070090bb8009c080307d05787080de0d5264002c03f5cc00540c0154003608338f90000b8801e080020b00739c808a080b69f00467880120370c4004803706400e8081054900215480a2021a50036c08025810010688012044724000297ecd000220f6954004a080453100095880340800a758cded082420e68b4001e01e670003402adc8003e074ee4000a0800b2331795880260fba2c002a168f68000608135a900331c805415cdfc00de0849c6d000158802e08000e308002bd067c8d000c08002330448148008080118d084a1c80544b2014010c022d7c009c3195cc04e21a6f68003408040b100c120808a08012370010bc8002080044f7f7a88801e080a0f10014b4801c0829c2300009c80240801df5040cec808a,
  0x81294700147c800e08aa3b7000020801608001f302499c8024085826d00003c80324f634800226296f400560800e1d01358880223f405c02761abd88015e025f5400180cc7d83000004807208007cf1a1158800c080006710f0c080d0026e2000560800b99008984800a080061f00dce0809008003e500cb40802408308b700010881ec08079f30001e080ae01dd3c00aa0277d0025673541400260800833038c98805a0807ebb00a5dc80360802b13001f88803a08001910800425009f8501e2080049d0053e080100800049080005315f9010068043af0001e0800925b5acec8012a1597000f6a3031c007caf884c006c08020ed043b8480200c81ec0096086968f000158802e0804ecd004d4c801e08009eb5446508006146244005a0df3b0005608007db002bac80d208012b516df00802808008cb104190816258cc7403980801505002524801e1ad5800148053b50004e08028d9008afc8026,
  0x97a947000028800a0f5334009808046b101b974801c03ad04008c09347bb00001480a20578900136080553d0208d4815e083dec10000888184180600006c0955501000018800c08003b930b5b08020080864d0088108034559cf80024023820001e0800bb70db90c8062080067f0024a08474080e9950008088060075088002e46350c004a08070c7000dd880dcb254b0003c080015d1e9f48805414b410009808211af000280803608010fd003f1c804cb7870c005001aaf400de027fa0001c08003291afb08800e08005570564a480062c86c0001609afa400b40835cd500057c812e17581001a80800ab5009a808018776310004206fe1c00cea5d550005845d3800042080024b0c34a48060020d6c02420801a6b02499880d00729480110088475d000158801c080669501a040806c080b66f003d08801a080025908004070077bd0058080189d00b2a48024,
  0x1cc3c8000e0472b4003c02b0cc00160800c31188f58805a080107b0290048018020ff4011408002d79380dc80326e4128009a08004ff0580ec800e2415c80006080550700089c800608c50630000a0801c024af8021608003b9013674805c08a85c00d80569b4000c0360a400340819edf000114805a11bce000080bcb90004e08092ad00125c805408b2ac0558166ba4000a0801f9d1648688008423f380004021ff000863cca6400403d329c005a745d70000683dcb40084445df40054080153d00c57c801e0ea5e800261bedf40046080019126ca60813206ab9c011a1350d8000204f8d40082029c4000d8080065b13f77080240843721000048800823dd28004203725c00247319a40042080038f030548800c081b6230000b0801608189ef0005ac806028000053e2434806e,
  0x9adc4003603e910001a02e45c009a08000bf080010705f479004202553c000e0801b6b1d24a8802a0f38a4007612d008000c08001a300cb70802a3bb9a40042100668007206a47c00800821bff00008c812c08008a50ea2cc803408020e300ccfc80122aacb0000c080420700dba88042028614001451431c011215c978000c08005d500471081d61d87fc026203d5c00176080092b01040c80a20806d4f001630805a05f794003c04de5400120800fd102e940802810d670003287e17c0010080238f000f84801e0800c910153f08096080575f018c84807813abd4002c080abf100046c80040803ec50003cc801e08000830caf688080202ad8013ec9b27c00700801cf3000c6c8050080cc19000b2c802a08038d50268e880a60e355c000c0801a350069b4806608000bf02c98881e0082f9cf0001c8820a08a472500005482720a99c00004,
  0x80da29001b3c801e08018d70e4d9880960a203af00000c80120802f4b08b6c8809013b5880140080080f023db8801e080041b004724801271217801020bf14401f8080103f0c8224855e0a4fc8000a080a97f00cbc4805a0810f61000ab0800608018f500a044801a080017b0275b08058080079d18cde08050080c7310059c0804c045b88000e14f09c006a08057ef0020e88018080189b0010c8803e08020a10296e4801601ba20006c080074b2ff8c8808c080013d02003080d00801db706ed30800e0f34c400100804c7900933c802a080010d03714080a23a476c0012135df800540f55b00026085b7ad00007c801208002e301acc08030080a2910003a0810e56c384005a080075701f8d0808e15db3c08186712b400482c09440060b64e3c004e0819513000148804c0817e7f0009c0804e0713ac002408021e90036b4800c8d363c000c08001018f835c803808013af0120bc8010,
  0x57eb30001808195d10005c0800a080109342ad9480500c8d283000004800a080025f01d65880141ded3000060ceb1c003c04eebc00ca080038b003ee8806c08022ed000960802003f32000120c2f24004608005fb03c2d080088122a0001e080cd4900128c801804102401180802bbd000abc81400800fd909634c804c0803b39066444800c6a67c400500800493019ce480b403648402a60806601000740809c0830545000088804c080026900f4b08078080092511760083140844c7700017880340800e6b006bd0807a08d1ac008e080006d061860801e5cf76c000808010030016dc8070080485500078c800608616450000788032080024b033d9c80580808bbb000c9c806808085fd0026b480240822fe50002ec80280805d0502343c80180802329000e6480140823cb100130c8064080276b01be648024080006d2a246c803c08217f90010d4802a0809e0b00124880b608b2c15000034800a0abfa8001208f82c00c0,
  0x802c170014ac82beb5fba8001e08002f500d14c80020204580034c9660000320800a3906e1bc800a02266800745a7ee002e604748401ce01c4e8030c080100300a4a0800e92aba400169ca4280026080ffef001bdc8018199dfc000c1b013c004c0807fed0012fc80180d8e1c001408004cd02e094801c2153dc0074499d2400186cafe4003a0800407003b10802c2bf62800420805315024eb48048264c7c008a2389300012080494500fed4800c01ab1c00b4080038f3e4c5c80460801aff006ea0803e0e916400100d7d3c001463895c001e1eec2000c4353ef8033c0800cb92bbde08060080397d002ca0801412128801680476980010afcbd805221765d4000e01caa8000c0808a790004d0804c05e998001419cf300064080006d8b7748808408352b50003008008,
  0x3dfce0010208003b3004d04823008016a901fa2480100802dc500cf54803808007790053bc81ae08000670800611024ff101aa100000dc16b3cc0c075daf40026080051143373080360801393000cd480040af7c4006e08081a7000ce08052b2e8dc003e0801fff0280c080781c0f30006c080060d0800943002559002208000df7cedec81ee048038000a0806a930002ac80920800e4b05ab6080360299a4009c0800d0f00601480a0080bde3002d8482cc082179d00042480de18d2c8023a0af51c0034080fdf3005ebc80320802ee7004748801e64fcfc00048a8f64000e0568a80028080144d02fdd88006081d0f30000cc803c08000f104ee0480b0080cf7900142c801e080c205009ab8800a080016705ee2480260869b53000058801c080046302ea40800e0804a45028e3480642a954c007202b668001e0800a8b01697480de080005908000a70cbe8100c208007c907e3d4805e0800dfd20fc4080060804d0500321c80d210002a1013b908036,
  0xefe4400aa080093500c27880420c291c100000480ba13cd500046080078b024da4820c0803c4f02648c81780800907028a1c80509cf6f4007c0406bc001a6695b0000a0c4aac00060803eff00dc50803c0800fad00e5388050967648008409dab0004c0801d890299b8802a080395b005fdc805a0803f0d000ff0812e086f99d0000f4823808084f10005dc813e0801337003bb8807e92c9dc004a885688001e08008150534ac80066eedf0009a08109f70001d480680807e0500098c829a0a1d0b1000008807208069430009f481ce15b018001014f5c80020080481301eff880286d47d800a20801f99001b5480547f752c003ea677a00016907134009e02fbe800fc0803d6f00728080e40800a8520276880de01eff40166d2f69000020800ed12cd5b4801c080254f001be4800e37f468003a6a2fe4000c6bb55400360800e8f393ae08060,
  0x42776400c608063c1000378800e0eea2400be04c0800030080320900942080aa9f30bc000c080468b00fbbc804ebeb478003a08000df16c47c825e2111b8071a4b4f5c006c086b74300003c80120b54e8004250b9bc008008167ef000a9c805a0800455013a80803c179308000a674034001a0ce0c00036da68c4002a08094e7000200800410d418003e59dbfc001e53d7c0003c3a8838008a1185c400280833335000054800e0800053199a68800c3cdcd000240b09780078089788005e080014b12de0c8054086cc7f000174875804d3d4004c0a47fc008c02258c00cc08030d10007c480523122e800121ceaa40086076478000a0252fc003e2ba3980006a01dc4000c3603340046080015100c22880120bbd64000855d7bc00600459f4001c,
  0x4a27240004080e89300285c806808183f50005a480242e07140054bbd00c0448082fa7d0000e480500800bb900866c8018021cac004815b6a400063c8638003408000b53032d0807e0844bc01080800125011c34800c28434c034e08000c7080038b020491004a10908400400bbca4006070f9bc004e080010f58cce080121449fc003e37a9c00046062244001a0b2100001e0800dff3226dc802408000fb08e9fc804c0805b490017ac803cd6d45400180800f0d0860048132080047f068628800e01db04001e080033700a180807c1eba7800140800c0b00376080360805ddd002a1481e60650c8064e02ab24008801c7c40048026b740012073038000c2f3370000e08154f1000b6c80240803341020044803608006fd0611e0800a0e38a40018084c84001ab9348800820a46f4001a0801a17003a708046,
  0x80063d00342080380dd6f0007846918000040ede58005a08016f7000e948024424d7c000e7229600006076f1c00580811557000504801a0e615000e20291cc01a017c53c001202ab38002a08db7ab000014803408007c302c694802604d440002808002a108004a30075310078043800008008000a3084500817e08012af005b2c81c409b1a5f00001c810e212660013611364c02b8081075d001704802408002ef0052ec80140c820400cc080535d011c3c802e08009d90e48a080140800ed1046be88042402bbc000c26e36c00b2085170d000078805a02f90400320802b970019a0801c0206580056168f5c00220800a1319c7288048080e951000258805a0802ba3003da480680815fcb000e3c807e078c58000ac815f400bcabd71400e80714e400ea08001b1091698809c01b6c0002088a600003408008a5029d78806e,
  0x81052f0007a4800e14b03000102aa110008c7c4d08000408001df080021d0a1551001208207f5000ec4801409e4ee5000014804e08000a71942e880220731940024080040700c72c80140802b3100a1ec806608009d9013b2881ea08003ad005154872ead64f800069283b400220804799010908803e0800f29099764800a08000d30437888014082d595000550800c081006f0015f88024080069d002590800c0d16c8000408001af020e50807e1276a400300801a89001a4c8024486eac000608000e5026e808020042bc0002a08018d900319480e4082f131000214802e080564b015ca88042083cb83000054822e19f60800f00800829cd89788014a68ee0002e080fb470025a4818013bdbc053008002cf031ccc803a55335000200802aeb0104f0800c551f980046080e83d00084c800602c340001408003730330888024035bf00042081963d00015480467cefc0002604e2fc000a,
  0x80044313c394801213ef100006431c540010080460300045c8072080ef9b002a00850407d9b800a8080fc97000168800ec3d1d400225cfa480050081471900024880723da4bc002a03f850003c0842e6300021880a6083a5400083d9f84002a08000c72338b8809435c52001a66e1b44001208039dd002e1080040468180026080305b011864804009a59a300000c8044134a14004617bde8000208007cf19485480063a3388003c08001df1e85c0800a0da0ac005a04cf68001e080abc1000dd4801408036e90018ec800a01c200011008005cb0034608058080018508001c101653101580800257034880804e95754400245af734019e39e4e005c80a539000da0801df9002d14800a0804db3037578805c080d29d000850801003e0100002084edbb0000648034080602f022b84807a080083f0020508088202ec0006c02f778001e,
  0x80055d08006b900614d00340801543001b6c801e08007f7a006688066100009d0913bc80080801c2d0968d4801608093e500129080fc0801e8f00c40880261190b40058080044537260c804408007e1001c4c80702e458c000c034c5c00261afb3000120273ac00040803cdf002c048012072f60002001fc6000dc080492b00cfd8806c06243000da0805ea501464481689eebbc02fe08008f906bbb0808a080057700759c801a080085302c0088052080097106a554809801d774010215c6b0001e106fe400a2080295d082e50801e086df3900005c802e08009a9245c888006081c339001c14803202e2c8004005473800740801475000e8080a8080028d04cd3081ae08017b3034af4805a3be8600038549310005208002ef0161ac806c7a289c003808056ff000d048036080e663005d58800659b87c001e0321d0012c9ac25801360819de10000fc80601c7b2c002c,
  0x81cb07000ad480260818247000328800a125604001408024dd000afc800c08001b128affc80e405ed24001c08181670001a4800e024a78000a0800a9f05fa24805408588a1000114810a0924380046080221b047ab480e40800101534c84807a05d67000beb546c4009608000fb080031d0484f9000608053230015cc8014a34e04002a080010d00ec60806a140ff400240800493120ef481520986600024080041b0045b8807e0809085012a6481b6080018500c5508168083064d00086082dc0804c2100050880040804cf30004e0806001d460005402df4800500800b8d00770880ac08073df007f8080fe0800a99004b1c805a0806c31021050808808086b30021c0802a08000d3014c7c810e0803605002af08024020c28000c1d41b0003c08328270008e880c81ae618014208006d9036954800803046c002207257000067346dc0036080063d02b6f88030207f78008a08003b900fbf48044,
  0x803d1f002450803408001b7046398809e081228d00028480480801ec1034c24800408005d100801c8006080039708004b100c559003c0801d991149f0804427603800060802197000b6c80240658c4001c513c3c00b611d550001c08000c10a18f881a4456c9001e602013c04466656d8000411f130004408004bd00822880281f17d800480800419006ee881d408087c7001860809e0ce7f5d000004800a08006a304d7f0808c167548002208039cd00162c80080800a61002fe480660854f1d000058803c446ae0008808037f10008d08018188a60002008047890018e0801208000430f1a8480a809e26400640801655000fb48032080038b035d40807208001a3129b7480fa08001155178788068080125f141788803408000a7b4195080fc08012af0031c8821809c6b0b00000882e06ebcf801ee08db46900001c802208b7893000048800608043a901a2bc802a082488005c0a4f5000120802615006cac8004,
  0x801b65085fc880360800c410026c48006167f7000180801e4f0028e0805c0801e95000998803662146c0016080016f00a7d080120802fe70052ec800c11d924002010d354004c085730b00009c80321a7008000a080047f11346c806608052e500499880300800a3d06223881bc795ba0032a08010030036e48344b0e4a4009a17c8b0002608078530010cc80760802965000648819a13cf1c00180e6534002a08039bf0695608012080060d20c2ac800606c2b000400805e3101a730803c01d5f80012398b2c001e080109302a82880360801feb077d3c801e733050001a082e8770002bc8054463d5c00ea045400002e0801ec7007d048006175bd800b608045f5009134815cd26f7c030003015400100d03ec0134080a7150025cc83fc0c836c000a080a22300c6608060080b1d3000c608096b41a64000c025ecc0008141604001e,
  0x9471c00ae080ca55001bd882160800115016df4804e0be320007814ca30002c08418cd0000f88040080042500583881560525e403b41f095c004a88e790002a0825f4003c08030fb003b8480960801421006268801c498300006e052fb4002a080035b07e4d080180867200004080a29b0001f8809808001fd081f588036080030508004cf0050550196189c9000d208002a5033b7c801208002230974e8803008007c9136a28800c1c0fb000080801709002a80801e08b0240072172de0007e0265ac00340803a63008ab4800608002cfa39770805c080f76300552880300936f800ea0800b510025f481cc080036d029cf4820602f8a00282080576100cdc4802e08000130800043207c01408c08003df0063f880060802c0f0027dc8018026b0c022c2b851c000604189800140821a8b000320801204bdf40006080031d012350800a08085eb000e04808a080004708000d3278fe94060,
  0x434640062080202d04d6a8800c0800683010de0809607d3b40042080771b000730800c6fb488002e080038b12dfbc803e07760000220800e71005694801a080096b009e98802808017b303478880120788f4000208220c30004108018022120000a26f9c400aa0802f4b007928810008001f31acef8805c08079c90004c08106080032b05475c8038080163d020f4480308e238c000c01ef1400221c6f68001e080102b001c7481a01412fc039031867c02b8080177b046bdc80285195c4000e0d8410003a0801223001464802c0805bf30061ac804208059f5001f40800a080004308000679d9dc5004e01ccb00054080050bc01ff880484f1718006c32fd0000c8080480b012fd0806605234c005407a9fc007e08238e500010080064b0244005809c9f5100000c80420fe1c0006029c70000909442e00050080007108003a902b541001c0b97d800a2,
  0x223d0c00100923e2f00002480c608005d11128488038080008908000b5047ca9007c080106900fdb0825a46522c026a0803d33000968815601d03c03b2329da8008a080204d000fe4800e0b0828002808002f900abd8802605dd04002809333c0018b1c93c00181f67ac00542fde0400083de80c0018c13d54000a08001af1995c080120800259049c44804808071c9002ed4800807d9b4008e135360000e1d774c00040853ec006c080201d038c34802c0800eb7006724809c080125301624c80e80aa455300000c80262068b800300801dc500105880a0036d38005a080179f00138c807228f680021c386bc802b8408f1800aa18106c00180803b59000efc802a57fe0000288b0230000819e220004208700cd00002c802e0800c310e4cc0815c0341b8007e1cc6d401b008003e55a3e1c800e077d50000a,
  0x800e9b0148048054081b21700016c800609c730f000008800403729000200800083027830800a08026b305c5bc8032080017b168b188052257274017c0803941000544844e22bae001e67b9c240012027210001408064f700102880180812c7100035880100274f8003808004190080088042080a8a90002bc80180800b893ba8848006080015d062db8803c0833443000050800c01ea88007e428b1c00ca72c1f8006277caec013008017bf00a91480060800463168978800645da04003019a07c000208005bf01059880580816af900010883c609ececb00000c841ca3f124002a56fc00001e08002f50d00b4803c080029500fd1c804608002cf0096c080201e9c80002e08002a130b7cc800e0fe7e800c6c4b28400280aa562100000c801e0696f000080802f570087a0801e080221b00ec54800a08020111592d08072032e1400060807c1b0001e080320800c1102ff44806c,
  0x801f7b177e208030080087100a4c0807816a1100010080113907ad908018080011504b900802408003d1004ea8803208014e30132748010a9379400305c61e4001a080c1490023208082080024b047f6480189a056c00b0027a6c00c408003fd02daa4815002001c001e051798004a6c1eec000a080094f072000808a02123401d6189f40001c1324c80158180000d54ce3880400802ff502eb7882a0080050917b9988144080059f0e13f080500ba070000608303dd00035c802a1c1530004801a38000420825493000104801e080025708002ef006a41001608002a51e5a2480b03a0d5c006037976c00780fc22c00040803ca701212c805008004cda7085480223a88b8000804bb18010c0803635027f308042082649700006c80240747fc033608003a100424880020800d8b00e294801e080023b00aa38801e0254e40042089bae50000288012085ac8300002c8024,
  0x19a8d8001e0800c89001904801e0805147013a50805408037a3000598807e9196cc000c06e26c003a0807a57003900801a052b44003c7d9a140102080f38b000710806a0e994c00680800bdd0ad4dc81fe080058101d0508246080169f0015bc801008008710025bc801408002510ca9cc80be08030cb000d208012080d7bd000aa4800c0800c5f002ae4806605bde8007411d6d0028008050710283b0800e7b6f14000c0f87f400100805395014154804e08000650a9f8080600813ea10000c0801219f0d400620809df10010188034080006b08007ed02bd71000601e5340078448f44002a0804d8101c3e0803c13bd98003c08001510dad9080500803517034210830c080670300aa78801c0802d43003240805608009890a871c840e0a6fab500000880c01336b8006008005e70075f8803a0800a615f6dcc802a08000b5972750800c0800bb9032ec8802408030910027f0802408005175e6ae88006080013700d5fc800e,
  0x80354100da2081cc0802635000708830e09242e500003480dc099f39700000c800c01b50400321a5628002808001a300f88880420bfe8c00120800a7b492240805608023c900b51c8022091d6730000308066080e4eb000b7c80480805dad027fcc801208000df1e02d0801408a2f550000288012080010f311e94801801be44000c61fafc003a40f90800f20800065076d748072172c0000460539f40068081447f001ae480704bcccc035a08000c12193908576082f55500047480020801ef7058fa0803a0800eef00210c80203d274c004205c7c8000a0801ae307dacc8002080024b1386708054080368f000ce8800a45ef4c0018080019100cdec80d208000671adb4080140800cb3125d58802a09403400360805b2b00a1d8801e0811d770001e48030060044002833cf6c00c0058c2c00560800ffb2b19c080e408017cb01d3d8800a0247bc0056093778009a0800bb707302c806e,
  0xeb40403360801039005fa0851808000e304c19080362c915c004601f93800246f41d0001a06acac001e081d413000c80801608065c50021cc801409f08c0046228a20005a080727f00c36c801203874800080be828009008008152ded98808208002d7080051500f02500080807faf007ae48036085939f000308809a08005b3003024802008005110a904c80360b978800247769b000121a34a4004008038d504427486ae051ff000260263a40028080b2b700a26c80544f4e1400500812e1b002854803008ceb6100007c80101a60c400140800d4f00410c8154080271903de9c800203a5980048080c433001088806a0802c0f01247480020800139146590801e0801511005474800c07a854005801ece4001402605c00780d0c3c0096080037105bf18801208972350000748016512fe80072156d4400f80c037c01fc08013f308c2bc80e6,
  0x81293b000644802e080b03f0010e0803c0820335000078801e080d9730007bc802a1abfc800203779c80028ddabe8004431c640005a05f8040010080046300668480960802753006240801875b730003c080052f0263288048054e280072c097a4019a1f1ff0000607841c00be048d38003c080233501d9d080061df31c00a40801f490062a4831c0204cc00140a99fc00280801af301dc7c8008080854b00129480604c0dfc029a0805c05000b188070182ef800423f84e400021e3e80002a22804c000c2d6ae4000a0801741000c00803008001cd855ba0800819357000760826d400b402a78c00aa08168c50007e8802e752a8400060800c2f00bb80803e54ab9400880b4e6400980247340022080083f04068080180abb100054080178d23a9188050c54ff801020801d39067034801c,
  0x1fc9e4009034af84002e0972480048080189b007a28806cc5c4c0003e0800c41001d0c87f8080368b029c2c800a09fe40002610322c0004422ba4002c06cbcc001608000e5bf4f78802a0800959001f74803001c6ec00147103a400160eb3e0006608134810001d4801e080f69b000228800608042290012fc80260804ec103668080340801b310255a8800c080006108000974d9a01001e4b86040008082e1bd000064803a080142f168240802011cb00000408008dd05a4c880740801f6706f4f0802208033fd001a1c803833769c00401b2cdc00260801f9d0028908330052af003de0800fa31ea9dc805208000613480f080302a6f3000840800527061a58801225346400180385ec005c0887bfb0000d4813c091dac001e08011a7488e38803608089510057848042080042502794880140803e290037f0801c93f948006007c69800180801541086d188056,
  0x800abd020950806a0820ba500057c807409acac004208005177e3d30803c04e278000c0800cbb0032c080fa08444d100018c80480802c69026154801408034e10004dc804c080460900fd5c800c62c70c003e08010c1001448813008009f700166881ce0800107027f24802006cf74006408004eb012c5480e601d13802b80386780028785d780092080133700b90c806a08009a90a59608122c1f69c000a0d5318001e0808c47000a14801208027950a08d8805c0802e790a0370810203196c014e080193100b670803808327310000e0800a08005a7099774807a08003c705c0a880220801a7d11d35480300e733c002a6a6860001e6428f4003c48c87c000e08013c3001d908016080095513e3cc80440820fb1000094809c0e3b4c007e080010f00fc58801e08c268f000014805408000ad0b961480040801b2300ce34803c080075500207c80020801877001040809a037404001e7a63100056,
  0xd2184001c029f4c003c3ce85c003e02cae8005a0800c7303aabc82f401defc00164336200002080015101b334803a022ae80060080aa5700130880660ad03400021d4fb80006080793f00046c8010080bb4f002eec8018080023352a43c8072071c88001202d21c001e08001fd00a668805001e48800480d7be803640801183051cc081580803ec904e01080420800427009074804608001b70151808054080023b2dfb5880e00800b5d002408802e08083ed00042c83660614700072080305b0029ac803608043250172e0800608a8ba70000cc808633ef4800308374a8001e357b2c002a037b28000637207c002a0800f43007918801208095cf0009ac800a5da800005a074cc401d60501a003b215932400260801655022b1080240804c990003c8800a28e0fc00660805b670052f880180802f57062dd88014096820f0000108030,
  0x800815152928803e08008590a30848028080fb8f0003fc80200800c310027448012080445900066880220ce5d4002608009f5008f08802a05dd24008a0800821015e30811e49cb3c019a08006c5068120801849c07000242efbb8002a0a09a17000014807c0284ac008c70a1bc05bc08def40012080002b1aec08800202632400702082cc001806cef40032183d30000a6800f400360803979002010800208007ed04183c812632576000ae0800623024d0481fe4026e8008822c8a8000e0a36640082083857300004880c6d88c7c005a080008902d7088036295a6400320801b230351c8800a0589d400c60802333002928802408012c10092a0805c0800ab5002788805e0842961000054803c0808ce30089ac8042031a100320437e700036409814006003f0d4000c69b8b4033c071bc4002803708c0068,
  0xd75ec0024771594001e08907000b40803fcd050f588018a07358009e0da5ac008e3aa6a000200802eb70005e08012080003b051dfc806608005e7209110801c0800b033990d88008080374903f688802201c644004408000b308001750a7dd50042207f68002808055b70061688002080010d0c2b3c807c0800eed003f9c805a08021f50044b88024080008908000b3303f9100080808cad00a340804c01ad78001208031270959048002080004f080008303478100284e30f00014223ac800281b034800060801159001a04802c0be33c00280d533c00180930b070000248090ac7c6401e00800883010584806213fc90005804de8006baa48d64005a33fc4800ea080db670004bc80080b0c8c000601ad08000a0706bc003819fd5400180809f6d00f574801e094a42d000038800427a4d0000c080009d080020b0342790060080528100a0c8802c08038cf0082408004,
  0x46d12800640c3570002c0800c730f73d880306b7358002a05c234001c080319f000ce4805a4657f8006e0800c770f5f8c806c036cbc009a080013773dcd080080802f4d068ec08028080030107d5508054080041bc657a8802c080795d000d108052084cbf500030c8152b7755800a008011c506c46882e4080474d0027e0818c06c6e80256a136f400aa0802b9700b968804e38e85c0034080269b0011f4806649633800300f97980030080006d0b4e88803256ca5c0016c59a48006c032eb00018080079f5e21e0807408021e5000de880cc080018d02e3a0803a080170f0022a48014b4f25c005a0b9bd0001e080060d0132ac807810198c00a228dae00022080029504b81c8014312704002e0800f670bef98801808007bb0042a8801a0800b5d6e573c804c08064210024cc817c3e600c05a002a10c002a022030001605340c00a8,
  0x80082909f9e48002967af8004608079cd0004ec80020906f8003a085f8b700029480362c1af8005008065f3001d78802e08004b100461480980800eef001244807062aa14001208001012724a880b6081c477000f94809a0801ff3011538809802f87801620801b91056d7c80184655fc0016344bf80110bcfb2801ae18f7bc00147e9ddc008808006170572dc80fc080001110d2a483901da7bc0060081f3490002f480b6080041b086ce080220800fd900c1a48060080004f047a5480080811861000b9c80243ab5b400123fda200034088ec57000108804a5ff40400dc054e9400f208032c90006b880129d717400420800e3b00e3e08018080a9d9000a30808826e56000c65a3f2402e4370934039aa72188003c0805b250019208014106d48000603d6e4000a516918008a594a8c004a080524301259080840875bb70000588018,
  0x1c59cc001e0805afb00d2d8806c08002cf023c708006109b3c002c08124750005a4802a03fad800460803ee1000aa48006080430f025f80800208012d100197c800c16fdbc004c895a940030080842500816c804808000890800137030da5005a0800ad96ced788174aaa6c0025e10506c0036080cf6d0001f8809202fbdc001808008270e02dc8016712f0800424e0f0c002008005a70115ac803a08061cd01f86080120836dc0098080489b038284804608010e7024180802c43d3d80004080300100f06080ec02589800181edbb80070036c180002080bdbb00082480a80ab43c019e1dbad8021c0509300010080083f014af080bc0ad50d100000880041fa250006601ca7c01463db4b802e80a2a14300000880580e1288004e08007795fbdc4808402bbfc000c08005b308005e7003d5d009c0800ed100eb8c80080803a03001334804608030b909cfa8801e,
  0xd71c2000de2f094400ac0800871001cec810e0e96d00032a99ce4001c08050a100207c80f00800a6f0a629c8020082f4cd000694803c242404002e0800251016260800c0800779003588805c25619000186752e002260c69cc02840769f400d203a1c8011e0808717000414801a082bc79000058803c043b4000a81233d0000a24515400c80914fc0082023fb801040845f95000040800c0827265000368805a40ca8c001002dec4001e5aba1800900800be90024a88006711f9c00960801c3d1190408008080585b00089080820e160c00420f0eb801a0bd50d802dc08010250b6890800c0720f8000a080032b3b553c80f80519ac000a0add000030019e600212a3f2dc021cd86cc40028080082301ad24800c08060850010bc80c6081ff010002d0800c08008c30a000880200807cdb0017a8800a,
  0x80014b03e7608066080514900f09c80240800acf004a1c800c084099700003c802008b06c00a0cd7754001a046340002e08003e505723480360802ae301b5888020bcbee8003a04cb2400480806c67007ecc804e080b1730069a880609b914800320805d310137b481e008008213605fc81982ae99c027c13ba0c0088074f4c00805c04bc01320800bcf00f298809604a59400fc0800e2f00e4d4800a080cab50010e0802a26f9ac003c09b1f1300000c806606f468001e08029a704b15c8036080050b08006d9003721003e0999bc00be080022d017fe880201bb038006a03d8e4003605f3b8004ed251cc000e4ee2f000405592300054080009d0418c8809c0800a1f019ad081f4081c871000878834c080f76900015080121ceef400440800ddb0019c480240937b400227f0428009c266ee000442cbe5800e4081ab6f0022108078,
  0xa2d14004a080224b000808803a06e8bc006e08099d700707880a6080635f00f3cc80ea08007f71198f883d4080011908001cf050e41009402c53800320800373008b24801c0a5abc00320834a1500047880d601f88401aa139ed80002080068508ba74804822bdcc006c08043a900049c800a31030800800800b510098788088080213500a4288054080002b08000e30743a1007808005c903b910803e02a0bc0034046c740008080014b01007c80180800115080050901d42d000608003010b02c08052080018d00aee4804803de84004a9330080040080e161006318801408008dd004690802a084d33b00005c80300ba08d300000480ee12a5c000f2080368f0004e4824c69db7402821e274000300efba000460292d40090082552f0003cc8030093204002a080018d03ac808044466318000607d23c00a608013071db560803804f79001ce0801f39006a1c800c0e7c8c002e,
  0x4690c800244cce0000900818bad0002a081e6098bf6f00000c80ba09ff600048080a231005610805c01c028007e08395cf0000dc81060801c8d002d30800c0800bc3001f08800808001c9009b98801e039f640012080013308002e302bb89001e01afa400160801d091213e08314080016708002870566f900220a040400081337bc004e3096e8006642b08c02b8080289703ccd4802e08001cd364b30802408011e705cc888020084fa1b00003880280d198800560800a3d0553cc801e0801327003cb0800c0820cd700011880640801051001d1081400806193005e10812c080015b04ac688102040abc00040868ce10000cc804408001fd080031d03aafd00280800751009984801208006fb0e94f08054080044301a86880f608023270c67a482b2080083f0205c881b05da4580030122628001407a590001608008a50099fc81920808609001500801a0bccfc000c080024b05e36c801801e3040036084058f0000b88016,
  0xd8d4000060803dc900059c8048058b4c002a080a56d003190803abd8634001e0802d610009608012b0580c0024080025102b35c803c0332c400180800d6900579c8018074f3400503fe2dc0034a4744400722a25500056080a90700016481d40803b1b05d404801608128e1000510801205493c00965659e00044080236b0bd218804621ab9c0050c8b7d4000a74d588003c0802e5b052da0801e08000e30265d4804e08002b30148f880f003b7480110061fa8017410eee001980803835008570800c066ec80028023868002a0811db50008c480c60800709023418810a080035f08003b30121050010bb1ea4001e7c948800240323700030021210003207106c003c08272e3000134800a0806661001320802a04527c001209c3a8004808001df00b658804e04bf54001e632c40001409e3f80028,
  0x80025f080026b01ec31014016f0d000bebd3a44008610000e31a4f8880641df940026608f43af00001c8006080448f000448802276941c0038135fbc000401d03400186d91f400301a27dc010408013eb00583482ca0a40800054aebdf800461600a4000c080063d0065048008086e7e3000074800c052abc001ca2138c00aab08e80028e0801591045d0c805206dbc0004e08034bb0018848024080027700b0dc80140809397008794802e0587e800e4080006108001c91acf11003cbba748001a0895dd100009480b43ad2dc00044b14340024087aa05000024800c0806607004e848080a9979c001605e7b8003208064670002bc801c0800233007fa48090050664006e080116f00745080a80800277007d008384590c18039a66c5f401be0b65e85000008800c1586500076142b9c001806e5ec00260408580084,
  0x84be5400820800b3f090b40802a080004703ea6c8062022468004c0800d3f36b49080420800d7901791c80320800373006068803c08004e1062930803c02c49800b2048a8c008c0d9a2c006401b834050608006113ce8b880dc08011d71616d081d60c9c835000004801008001154dd7448014080172300ee84804e0804a5d0150208018080813b000890803409095cb000018801e0801ff30021248060080068307fc74803c60b72400aa083ea1d0001408072082da7b0000a480d63adb50002a08001df00b07c8002080a5e900231880e808001258a8e68800808005a70128d8800c08002bd032fe08004080101f00ae4880500800acf036848825c0804ed1004980806c0800de724b7d8827e08001b1080022301321d002a06fbf800a24933340010080c43300207c802a01e5a0003e08001af04fea480240803509000754802e0800e2714bc808072083d6af00009c803e3d0d60000c0384f8004808027950ad0a8803c0817cb3000b008178,
  0x465c04003a0935f55000018803c08006470f510080420801e7102e7f48066082dfc70002d0801e030f840002080010f052630802e697df4007208006cd00ad1083fe0a8f44000a08008150127e08038080096b001f90802a08011a700991c80a208017bf00dcd88054080042d2bb67080246674a8000a071f64009e0848c0700009880fc02d2e002767c0f0c00400884f730001448014080033d0d394c800a08001f30146288018039d98006ccec07000965ddc5c000c080162502aa2c8002080cd15000148804613b264004e0800089074c4080120811e730001a4803c08004fd0800503005dfd003208083d50049c083d208017d500389c81420808ba30127c880021b028400ca280000353e000802608007130cc8d480dc08317350005f480c808023c9026a14800c08011c3002f8c8010080151704ac0480300800d1300618c800e01d318002e08001d30c7d64803e0806989001720800a08013932525c4801e08140330006908026,
  0x80023308003c701f75900120800df3026994803e0800af36e2f18800a0800277033864800c0800293080044f017c05001a08013f9000de8839cc4c0d000e203663c008a081405d0005888024089ef590000308038029a40003c08000c70800527034fa9000c0800f5b00b230813808000a3015ec0808a08020b1033ba480ca01ba980008081d86d000968802e080d24700213c80180239f40006080092f2a345080180808939007ec08032080146f00280c806c080031308003d100682501120805873002ca0801e0cf47400b4086733700005481b218bc98000c0599c00054080872b001c8885b2080058f20adfc80460276a8001eb8da3c001208002571c58b880a2080003508005570df1ad001403404c000c0805f1102a3ec801e037018002e01e12c001254853800180eca48005008142630000b88088c558d8014c0801b5500523080b41d373800844736200052634b840030080071f2e66a48030cf63540068,
  0x801e4f02ae1480041180ec00e62288600174080c029007828828008001cd14b7e8800208084e30001c48028080d6d9001494805608009f7012b188018122218002a75f68c0022080048b003f908006dd2e9c00560816bfb000118803a080035f02262c8066081acb7000168807aa4758401f2057b2002880c5ab00132080094902a124807807c724002208f49f9000048805a080862f00dca480420800e350063c0806c080151f0091388006136c5c001e18fa200018080025700a17080060803af300908480060382c8003c080018501c560803808000170eda30803a0a1133900000c80781021bc00200800e5d31e0d4800a17ea58006e25079c015608023ad032a10806a0812649000e94800e080f653000ec080160817d2b0002dc806219237000100804db10017d08018080def5006300806c08016e5002b9880480841c750001f882420818a75000424809609b61800220840b4004e,
  0x217d1c003808001b708001c104d5dd00222971800044079748001c3a56c0004a0cb284005208001bb00ab78800eada40402dc0807957000514803a1e114000180bd930000c0268c800240800a610f9150800c0948f09000018800629829c000e08498a300011080100800a6300657080360be98c00a2080202906e220801a084170b00058c802808066b9005064818638000038386508002415204005a91d078000c0802983000ac08060024b8000de08319c70007c481780808f3f00050481da080040f080062b0055e101c408002cf3f765880600348c8001c322920003e083936700035c8022080003b08006650649e100ce0452a4005e0801f75115578834203ac5c00180811ce90006b480062395c8002a08003fb015504808a08026d50100208038080028105fdd080760817cad0009e4806e0811f59000d58808a10859c003036e61400067a9a9800060804b3b00e81c8054,
  0x8057a900f790803a0801f49064cbc802a01de6800801b7f8803484f85a80144080336700bb10826a03fd24019608006493b8e30803c0802735017ad880201c6cb8002208005f316f3a48018080137b0264b4801e0806f170006a8803608003597b4c148050081c1cf0003ec808a041438000408007ed006e40801e0a185c002604910800c608004fd054bb4801e3b79500040080039701a7908008080044f071da08094086b00900007880f036b7a8002c08024b5000880800a080056502229c801a08001bb01d128803402949000321d8e7400349784bc01260e7828008608052bb03973481ae08229e100015081be05f8cc034e020c1800540800ce5004430807e08000c1080019103383d00dc01cc5c0038080549d0013248084080275f00c22c804c080067f00354c8038081018100582480040811ff90000cc800c0f97a4002a08002931731188002020e3c004201fea00016,
  0x51c59c005a0800377022ca880841bacf0006a092416f00003c80de080026500c4208140080127d002720806003e4a00010080490d01c080802c0800e5d003f6880d8080335f003878825c08015c500fcc080aa081c0790009bc81aa080610900a0e880ee0800a81001614800c0800e4b0010d480d2080004f188b8081a408007c303391880320804c99000614801e08005d100504880227d097c003288f3f0003418a1280018080003d080006704fff9005a08005990028a48008057bcc007e0805df1002ae88034023370000808001b107676081c8059770030008023950025f0805208005bf76725c8042080042508004d5004d59003c03831000aacf970c0004080226301c2fc80060800af100214880120958b3900000c800208292330000a080403a09e00044080dd53003d5880ac08003fd3090008012093c9bd00000c804e08000b508001391a43c1003e0ac0c4000605fc98002208006bb003ccc801e080059f07a028806e0800a1f0022348096,
  0x8001617152608084080094d005a788084090b043000030803c080010f6a69988020991e38006c0807a9f00fa40801e16df5c003a080025702b2f086440800a4905bc5880040802b13012d8080181bd470007408d2f80052080159b11e2fc800c04c7dc008c0808eb10089d4817ec507a8000e0801b7306a1148010047e44001a60d8f8003a081c91f0000e480240812c9500389480082b4fcc004208007510039b8800a19155c000c0eb01400860800a2102f0e080640801f7b0a0c68804a08016eb0022f480460424f800b608001cd00dcb4805e08012c1007d70804abbcf940006080017f057b30807808008e1003d00807248f7fc000c08005ad472214878401eaa4003c08002f5051d44804408004a30eb42c8024069cac00400800a31084ad480060800e2721889880200801a030329d880040802dc70040208018081d789000210803608cbec003e97b778000408f4c0004a,
  0x80194900130080420805a3b0007ac814a020a98000a0258fc00660803dcf003138813408012370048a082f864daf00014080078d277b688034080bdbb0001e0803e0b37ac006a0807133017a308036080c5db0044dc800208024bb0012a08130276c00011a25be1c006e0800abd01c4308004082e74b00013880300804e3d0391f8801e080041b015984800608012cd01ee408050080026b080037702e2a100480800dbd0081b081ea08114c10006548018080003579068c801e0800d690015f0802c18e108002205079c0002080158301165080b40ca2f801a408002658ead80809c0806c3501f478819e0917a402f2128a4800020800f294c912c80160800a9f01a2088062156db4007608068630079f8806608baeb700003c80260801051006ad0800a08044fb0014f4808c080ae49001924807c080349701023c8084080152b1605cc801a08026c3039670812c080013704f94880400810a83000918804208260470001a4800e080023300c358807c,
  0x8001c108002a101967d000a080002535d540801e7946f400201b6c1c01320b8ea00016080049d0f495c807205acf000060800a7f02d5dc80300800295009264806e0800199011b288040080564d000978808a080e7610002948026071d58002a2cd364013608050e3001d88802008030d702dfb8803a05c81400b609f0c990000088034061aa000420800bdd00164480e6080368f00ce90825c1d25d801f208002bd2e0164808c0800c5b0e80f480c60800bf5063470803a6e0c3400cc08005153bef2c8024082c8750004148054080092b002484801a0807105000220832e080197900dac4800c08005fb02dccc80140802bf3000ea4800a086fd00036080048b00b94c80780743ac000208000ef014a50802a08002a502c2ac80a01295ac0006081a98f000090802c20dd580042616a1400160404e8011009f583500000880b208014711582a4803203c280001202e3dc0084077fec002a,
  0x800713926340802c15c35800301cb5d8002808013d900598880080b1513f000008800c0804e2b00ccb0801c08008c3614d18802401ce90005a9b9e8c000608360130000f0807209fef400360800be1126300801a0982cc0010129c9c00960801433021480804e08138ef00018c801408025970203bc80a0cd5e3400e6080016706b810837c081039900025881560800aab00360c81340f76fc00900800067d3cba481a208000c501b3c080560ce864000a08107ab000480801e4bfaec003c281ed4015008018fd013b0c801802b0140002888bc8001c0804541000e40800e01a954000c080078b04cd0c801808026830fe534801e080356f03bde080400ae8a0002a1c6c1400260845a67000100801008000954454a0805a081221100261c8056080bf3900178080b8080262900f03084ac080e593000148801257395c00829fcd50008a0800557003ad4801246ed980002,
  0x8012d10a5694806a03e0580036061f140078080e2430035048072080f38f004bd8813a0804799000a0c84de01c7e800023a1a74033604676800240841c77000110800607c5d4003a0801271005670803c0801ab900a698809e080934300260c80300defdc004882472c0064b99754009008a6c6f0000cc802408004c70177b480140804ed7018ed48004b5fe0c004208000a708000c5027ee9004e041e440038741194000a04e0a800da19ac2c004801d5340004bcd17400480801a3f0157d4805a08003f51605a8806e08933c000a0801a2f0f44e88032080775d000c44801c080337f0058bc808429421c0012080011501f740803c0809e8f00475881be11339c028608222bf0003c08018090ca41000030804a60cf9400360811d11000350804c0debb8002a080094f12440480180967d400c80469b402c40805c1d0003f481ce08293d10002c08040,
  0x81924700020c80a60375d800120801a6b0027548024082e2d3000054801e080752501aa00804a0827b6f00054480240800fb5001a5c80180bdc1400060800c77003698824a02a78c012808136f1000bcc8034080af750021e4803008032c904ed2c82b4080c1ff0003ec803a082d9770001e0803e61230400a6080280300a248805c08047170024e0801c08012b300d75880380b021f700000880400800bdd007608800cb01120000e03d7b40018d74ff4005403a184002a1000107043ca880a608005d1083bbc806c0811365000aec82ae08036e90022a881900801b7f20a01881340804eb5005b70801001e750002c0867459000178801ccf4c200078d3b3f0008c03db08000c370d8000709ceee001449f6f480056080038b00b7dc801003fb4c005008025f702a9a4803c080061f0a607c8012080078b0042b08006ac607c003a080006d0a4250801a35198c007008002a10ce8748068,
  0x8010b10089908006080890b000424800c080018d10ea0c803a0890e5d000078803603ebbc00eca01fa4025c0fec4c034e081e9a9001680802601c3b4000c02a7c4005e08009350694208012170b5c001408018d7008b0c80660e6f4800580814669000498800201c10c002e0801d63023898805c080198101a78080282cc79000380800287006640806612aafc008a08013ff02506082ca0801ab1015bec80a60801079069c0080e608059d100227c805e080d9810015a88044382d9000be08006cd4bd50c80140ae95c001209d0f87000008801003feb800a875bc880006129c84003c0801d3f06ac8c8036049f08016e98f2d40084080854f000bf481b80f314c00f4080009505246480e608009eb172840801008168ad00096080125838e4006e0814ecf0009a08006c22ec400be08df48009ca15fe00098342490007e0f8c0c01e0,
  0x123c04000a0800f4301ecc080200804cf1000700800608031730006f48066abb84800428438bc005a08062ff006610802808001330dc860803e080141b005dac8034080ee4f00026482d0027d2c008a080011504d7d880f22762ec0012083f2b1000500818452bfd80158080214100b4e880061771ac002a08013911ad1288102259b5c00540800bcb43cec482043fc3ec006a081387d0001208030080025701d7008006080099b02cebc800c08016070025bc801408023090009ec802a1c7720012a95e5fc00500801bbf12014c809608003f500d34080781cc87000a010cc50001807626001160ad524040c041d54000e080f93b004180802a0b2a5400541a1f74000408023e302649c80381c652c00700de33c00e43db9b400ead26a50001223cf1c004e080085100a650824e1e8e6400220802c870273f0801406e4b8000c,
  0x95aec700000c80240800337070b9c800e5c28700010ab52b0002a040ac4000e9a95e0001c0900a80044080031d0065e0805a080222500aab48028080496d00819c8116083e7ad0004908820296010003c080033d0079c8800208008bd003b74800c1cd894004ebc480000280820b5d0000f0803c080013752b7c880360800065029e2c80f0191ab4002408010870149c48018060e7c00087116ac0028080b4e300041480120800a3901167080080800251011aa0800c0f3958001eb22014003c080016f0256fc80305ad42c0046080020b00a3088014024a00008808017ff00303080380810be5001b80801e0801cb700736480fa49f2f003f6080b8eb00437483620800c9d001360804608001b70174e480b6080044904631880d226451400161ebd48003008013930f5cb8808a0487ec00120800a970015c0806e080dfc300154480487fc39400ae02cd980012,
  0xf416000cc019f4801ec06ed10002e39bdcc001e8646d8001e080052721e1fc801801d01c00185562e400240803091066114801208005e7233970801a08023630006dc815a1485a803f208114f500430c819608025cd01240881c4249e30000a08001bb01e15c801a11de18000c0207b0003c03bf38000a6c8acc0032033b80001c1749d80072080009d02303480500800f31228d3480dc0801d9f0b1ec4801408002d708005cf00de4d0088080069d0c7e3c803e080ed8b0005c8800408087f70005d080260f3094001204c5e000220a44e4002c080ea11000a0c80240b52ec004c038cac005cc0aa2401cc0801e7100b0c486b001d714011e080032b00b56880260c0492700000480100801bc50156fc802608082cf000c40806402e698000c080728f003c60805408058f1000dc88014080c367008d10800a01c254002c0257e40028,
  0x3c7eb800040808d37004f80800e79710400480202c4008408451fd0002ec83a2cba33800943328e0001804c350001a0346ac00de08001f75365c0816008033a1000480815808008c3009d70832a08014a106fbec800a01b9a80054be74c00002558c2c005e0800281438600800c1e5a78002a0813d0500051c80060845347000048800c073410000c0211680002925dcc002e0800d0f2231e8802a0813b290002dc806ec6a7d8001e0207f4002a08008f50047a8804c08002590079e0804808007c300a0b0807e07479c007208000b51f6470802a02be8400300801549053154800608f20dd000030800c081f303000168805408001370f86708068080020903752081742db4280034080004f050d30803c0675d80030080d21f0028c8803208003130256ac804611b548002a080166f0083c4801208000df1061708012390ffc00de080033d0086108008,
  0x1726380008080052f046f58804e0849b6d00008c81448209dc020e128ce800300802fc30006d880781b7d88002c0809feb00137084480803481027660820480c95800307c0968001408f63000660800119bad3c4806a0802807001b30801270fc8c00140829e4002a02f21000180801fbb0081a08018baf0b00004a3a358008a08000b503c6548026d47b3800101663f8002c085d455000070800c280898001c06408000745750d800a8c9c0b8029a0a76bc00540803cdd001684808208000610e10d880060f234c000c085845900021c80e60800ae5022358806c1d662001864320a404200884cdf000034805808035d50012b48006039b88003c08002cf3b202080020800a7f03e65c802a080aced006578802e08008e9064b8480026c4648000a024324000c0800049080016f03513d0066023970004206ed0c0032,
  0x8090430001c4808210f9800104082c6830003c880a812ac18007808007c9575458805a0819841000304809c08000c7080029501df0d025e1e92f002da0800377201774800808015bb000dc480120800d3d0033b880be03f96c005a080326f0085988008080815900a0d8800a08003f50351848048157b24001e02410800aa0800119238994801208006fb027c70800a4f178400cc1d7f24005a0808215000cf080b0080017500fe30800c0801c4f004ee8801645f99c0092618328001608026f500b4b480140d708c005a358d600130083e8004980815871000690813e14cfdc006608003fd08004fd00d549005a055b54002005a92c0012080215b000f508054081810100161880302ba918001208011470064dc8012d58b60009002d580002a23a5cc00180800419093dac80ba08045a3002218803a1000071280bfc80b408063eb000bac800c1532ac008607ddb80010,
  0x80245f0f7df08142080526d00eb44819808042c5013efc842c07541400240807e2f003c0c80600802cb700099c802c0800c110cb3d4805eb1328800140800481003c80802a0811629001d74801208003730048988004080d37b001800802a080011502e4ac800e8437f0006ac6a35c000e92df2000842a9518002a080cd9f00050c8096080a88f00cf88804e081abe1000a6480120801e17005f3880400804bad000378805c9d28200090138b00003401abf805be08000df604104823a5627280002317e9c00481b2194002401b1ac003608063050177e0802408e08b10000288018083d39900044880422d7ef40040080003d08003fd043e2500180c393c00321cedd00006c3815c001e0832ca500074880a004e9d8000e08004a33179d48022029418001e037fd4000206c96800040800515080074f002be1003e98eedc0034081196f0008f48044080b5a30029a48018,
  0x619380006080052f00f114804a08168d9000128804c080062b0063f08026056e040076080063d24f79881260805c3300054c80f6080079d0c9ae080b608424070003ec802808054df010ee4803e0859b80036557974000c059ccc0048080011900cb54803a240ea000861b935c004c0850be100003c802c082707d000c64801c0806fb5000f8480b0080127101eb448028080546b00ae6c82be08099d70003c0808a120aa4001e08023830169b08056080517101d74c80648f175c0218080b26d003d5482446bafe400da0316100028026c40001449ed880004a924b000a808001b70d6ec0801408000c70719f88054cbeab000360aa7dc00d8223d84001e0ac618003608059bd00082c80420818233000418800a128cc400600eaeac000c035604005a169fc800440944800040080094d0ea30080320dbecc0028161a3c01be,
  0x6f3f28000c080013902ec00803c08023950012b8807808032750186e880a808002cf0a82688012087682300006483100803d2d008b8c801e080a6cf004d88804e0d0d4c00920802a7301874884080739d801da0800d0300e8dc80600802aeb01dac4807c08090df000eac80120f8448001ebd7fbc003802a34c003608003b9031310800a080045d07f26c80486d260c001208002f902d0d880980801475000f88800409292c300003080142b14880034080138702454080b6080079d16360c8006082e86d0000b8802e01fdf4000e08009eb003830807c080082122ba38801263ae0c000c0800bb704a10c803c08018c118c5dc80c80878c9d0000bc801c03942c00ae0818235000300809c01c9f800bc0809f000464cd25c010e173268015e1e07dc015001d7bc01da0b4db8002a2e34840022080044517e200807e08020ef044034801e0802ce301fe7880300801343006f4880f0,
  0x1763e403720800c5b007250800a1ee6f400d255948800740803fd30008b0814a383474020a040bc800040316e0000e08001f7133f2481740951b77000014822808008e9002c2c801e08016eb001510800a01c6d4000c080010f08001a5087e7d001808004bd043c2c8024100006141961c800605f0a0000e08015f7000e44807808171430003ec8022046c50001862f9a00060080023b00c66080480802753000ff0804e08004cd003e0480362633e800060380ac00240345cc001e080006521139880e454efd000f0080022d080027701131102600805347004e708174439898000c0881f00006080266f004b1480220481800042d589dc00d4047864006c01e35c035e080080500d440831808a3099000030800608020c5008d54800e080078d00443880180800397009098800a0e081400063000003553d38801208a3b95000024801208001c12265f0801e14b5cc003e,
  0x8016af01b00c8320081a07d00025c801608006d9376968801a08017b9000ab480040800cfb00aaf48030080acd900b5ec800608219a7000450802a0800269020634802c0818f610001348082080015b0e3fa0803864a5f0007602c61c0072121860009e286ff40082082889b0001e080e00844d730004a0834e123d240180342c44003008402a3000194801c0800175756084803211e5680022add2c400060806449000258806c08018df13ef608054080064116b4388032c9356c0120080006712db4481b647f588004c08015c12115308054c3cdf8001808005b30af278803c01df40005c172d7800dc0800409211ad0809e083573d00005c80160b3778003c08019c7006210801801d640005c08029830064288016080006508001f30d779d000602811000200e37b000040ae07800ae257304006008009850061ec80080802eb700109c8010827acc0036080b11d000510809e,
  0x80220301746c805408033470041f4803804b06400360808ff9000c38804e14b1840024088998300001c80180803d1b002504800a087482d0000c0800808f6b0001808009a3132200804012498000240800b8d45ddb88032080085901a7c4802857881400620803b39000a40801c080028700b9288026080b4f70005248006045bb000fa08568e500018c82d808002ef030394800c66f6c400ba080ee7b000a0080ea08058d5012ac4804e080944500335080782e7560046608019cf004f2c800208000bf016fd080120802d7100621480a20800d2b0891e880220800b6f08c1fc804e964578004206546c0042080a00d000180800e4a0444000408081df000b34803004734c003e08329ed0000808024080c39d00095880700801bbf03397880480800359013cf880eca0d0b000ac3a243801944b7090011e0800511041424803208004d5031e70817a080090500691c80f01d0a94005408016f90032248118,
  0x8009d9007440803008000c7062a60803208029e3000854803411dd5c0054147dec00620801b730b26b8800c7cfdf0004c08025f70045d8803c0802975009d8080540800823012018806e06af3c00040e1774002c0805f650014ec802408011a72f299c83ea081680d000c80801c10f18800ba08004251fe7ec80263a5c88001c21345000f2080bd35001bd480848c253400fa0827adf0001508014084e77b000088804201d63c00fa90a830002c041e48000a080692f001ecc805408013c30013a4801e020280007e0648cc002608101c900270880160390fc005a080110b007fc8800e6fafdc008e07c92000e408014b70032e8800e082b17b0002a4802a0dddb8001208000fb080037301b8850016100b78011c054b2000f402f1d8034e088d58f00009c842608002cf00a41080140806c3100174880123e6dec00340800e5d0047f480140805beb00062c8064,
  0xb5f254003c5d50f400360800409184b00801e03342c006e0806f83002bb8803c0a2af001fc0800cb52d3048811a7d80bc0038080619100190480060800737cd8418809a07491c001408001391c105c811eacc170003603fccc003617aa68004808026ef0040f8804a08001a30b15fc8048297fac0030080cb0500012480360897e8003c08000d3019de0801008030ef0006c080fc0800eb7012048838c080115f00af7083103c95d00006080b3c50029dc80ce0f1aa8003a080042701202480084ce35c0072136300014e0802ba900addc801e2f0ad80020080092f013768800a995a84006c11d414004a5893d8003a03960c00aa0802add0988a0800a0804723000b7c80360802c93013b6080121959cc002a08016eb025a28808c0808c99003d308012080e63900061480ee01bf30027e02ed54000a080161b000d808278080badd001db08028,
  0xb85d1100000480540c9b2c010e2721e000041023a8004e08006fb0b985c803608078a1016d7080f6070224001e02f328000c080004f08000a71030510044049a9800406d0ff800320854740042080014b08001f705d3e1000a080001d233994803208000df08001072860b9001e080020b0080d48076081069f000480801e061cd4000c08002870ef66480368285400272080035907466c831608003d73826b0809008168110007508060321db0002a0803d190093fc803c0a1d0c00025e2100004208004c1022c7c80fa0800f1704b438807208008ad0394bc804406b3fc00303c968c006607f190006c2ccab8007009ac38007a0800b5760580480640800eb11f17e480500803bff055324801008000fb04c554803208018df09ff38801608019ed20abf4805c04d0d4004e08175910004b8812a0800a99c0ffe4809e175a38010851ddd801c20804e8500f82c825008019fd061e9c8018,
  0x81e64d00025880023bc7a4000c08001a5018f5c816cb5e77402b40d726c003002255c00060581e00064044058006c08015430e4b40833e622aa4000a3e9d90002038b6100036087aefd0000bc8010031f8c002403c4ec001e539ee000260803ca70173d481d208034ff0192f080ec077a88000c08007c3768100804247582c00243d2b8c0022080052903ed90802a080e351000bf4800e08007cd0041808090082410f00026080c409a548004a14629c00d21d73e001560aa7bc00b23294f00036080848b0015fc80140803c89000cd483ca039978002a301d4c00302434440042681090000c0834d09000078801e080413b044bec804e08001d308004bd0252c100321452dc001e2a2de0008808034190302d0802404c51802b40927fed0000208012088bbad00010480460a5690000204e4b40084,
  0x1b2cd80078080524302c1f88018064d6800100803a1f064c98805a086f785000114802c15e11400100801fbb02375480441f3a14051a085e76900024082167b965400082c018c0072089d6eb0000e0800612c76c0022080042d05a5d08024cded0800209231080048080d235008678806008024df006608801807d4b800420800d010ac10c80b20805f990004e0803608008e900a674804208000c7028cb0815608001bb080042501055500ae0804bd9042408803002c05800080801f4b007558801c08008ad01134080b60812d2500042481181c401c006208007730800871002ce100062de65c00a8080016f01ed1c80340804ec101784480d208003010295c88038080334100093881fe08010390b881c816c080019904b9fc808a08001a500876080081a0d1000cc0a9978004011ee180018db442800de08000711068fc80621fa8e8001e080098590602c806a4ab248001e0801933003aa4802a,
  0x800a7f002a18804406649001360800acf2ccbbc815e0c30c800b80807f790016c88008082c359000188804202194c006406114c0024083c27700011480628ce390007008014cb370950800849c8a0006c5260e8007666e4fc002c10bb9c00460825b050006d88032b3b2140078230864001281614001487a1270022a121b1c01540c99cc0002a7dc1000180800347004580805208174370000b480480803cc70134f480980804b770064fc82c458858c00b208000490e1ff08102080072700629480f208054410192f8801e06e794002a1b4768001c0800043036d80800c08089f500a4588012080004f080042703d02d004437a7dc00ba88055800600801fd30c27b88004109980001a061ea4001e10af9000fc0839c1d00009880b208005cb0228e4815608001150bf3e880421bf9e4007e0809917008e98801a14224c0036,
  0x112de4000a3761d0021e08002cf3b6a7c80ba08007098fc2a08028c0afb0000608009f712dee480420800b29005280804a0817daf00043c80123a9ce80030a909e800120800af102b564800c040dbc0052dd4c480012080214f000e4c802a0805a2f02d750800c08056e7000a988018080003508000e944e609401e080770500117c802a080177b000ca880cc11796000180800dfd10edb0807a08291230000dc801c083f9eb00006c80207c2be4021c08003050099ac82500838fc900032480148d1f34007e0800cf10018988064080577702d0c0800221b63c003461d79c003e0819a3f000b388004081cc250000908066080007f0db36c809608000952134c8822a088025d00001c813008529cf00009c80ce09a3e8000408000bf08003d701bc010020080009d08000c137334100040803a310039d8803846cfa8002808000b308002e70153d9002a080051b004aac803208060850002c0806aacab2c00500801db30156048252083676f0003388028,
  0x30c19c02041800007c07a6c8018081ec9b0004ac801608005955b45808042080062faf8714805a0802b55000528802a0e0e14004205d150004a08060bf00be7c806c699efc01620236c002ee08407c900021482340803a5b00070c80100816abd00045c800ecdc340002a08001df0767b48016080089f0024c080d2080058f1a55fc802a08098a70061c880060800e8f01be04803c0800d792d189c8030026c340020,
]

theorem S0 : RSFrame.seg 52999769000000 52999769997302 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010510500414515551514504555510555554550415455155554555555510455551545555015554515555455550555551555451555515551555555451554555551555510555554555555555155550455555515555555515455545554555450455555555555515515555555555555554555555555515554555555551555551554555555515555555515555555555154554515555555554555551455555455555554555555555555555515455555554555550555554555555555515555515551555554554555555515555515555555555555554555554555555555515555555555555554555515555455555555555555515555554555555555555555515554555555555555555555515555555555555555551555554555555555555555555554555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999768991808 0x0 D0 7618 = true := by decide +kernel

theorem F : RSFrame.finOK 52999769000000 52999770000000 52999769997302 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010510500414515551514504555510555554550415455155554555555510455551545555015554515555455550555551555451555515551555555451554555551555510555554555555555155550455555515555555515455545554555450455555555555515515555555555555554555555555515554555555551555551554555555515555555515555555555154554515555555554555551455555455555554555555555555555515455555554555550555554555555555515555515551555554554555555515555515555555555555554555554555555555515555555555555554555515555455555555555555515555554555555555555555515554555555555555555555515555555555555555551555554555555555555555555554555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999769 * 1000000 ≤ n → n < 52999770 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999769000000 52999768991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999769 <= b) (hhi : b < 52999770) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999769 52999770 RSData.cov b hb hlo hhi
