-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999637
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:31:23.481942+00:00
-- url     : https://prove2.me/submissions/d454531d-102c-4ab2-b570-f79ff1448cb6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999637. Every even n in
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
  0xd83dd000120b8006b000004802e08840bf0001508036080f233003bac80980800b9b0ae22c800a080227504f56080080802329079370804c080159701fd58804aa353140024080015b08002f506a0c500220805cd700094880862cea3c00be08001bb02b230800c071b0800900745c800b4080015b00e0d081800590d000060404dc010a080735b00187080e4080047f2f1328840c5b8d50002c08001a50136b88012080362301e4c480520802813003ab08014080134900ff88803c01beb000dc08000b50659e881880805f3300035880b808007270145f88020cb7ed800160fdc44001eb732100008a442000040080015d0f3780802c0884c530000b880340800b471485c0805c080037303aa7880960b45ec001e0821979000ca0804634db14005001dddc002808024b5086cac801208015cd039300801208166a300048c8006080068518d29080c808dfdc500004080180800ae5791890801001fe90163c,
  0x8000df06bb5c8032080049308a7f08028020580001408008bf002968801e05062c009009050c00d60800f594900b08050933070003c080017f3b32588022081607300015c80080801933004aec801e02d5c8003a3a39ec0038212d64004240a240006c159e680070024c48006877787800180801c8d0b2e28808408135c5000280800c080158f013c58802e08054fd00144c810e08026f502cfd08078231600000608001c9013fbc801e0800f4d04ccc8800e0801537001f0c801e082caa90000e081560926be300001481e40807b5500bea48026048560003a080cdd3000294804a081a2db0003888082080b56900624c80ec060694031808000a373bdb4805835de6400480bbf8c002608000710800125108b01000a081ce7f00012c8180080144501a13c8080061bdc004c080064d416a24802c0803cb50650fc819808026050019b481486c9a2c00540808acb0003e480420807ef70063908020,
  0x531c540066087498000276a98c00120801cf30ab440800c08000b52e03e880121bb33c000a08006f7074bb0802606f70c008e0803941000858806e08018b900094480d299b34800340800665009d208014080cfa90068f8888808fec2d00005880241b93a0000460eb080006080481d000a5c801a0803929000e38800437d010002608001a500b45c80102440d4009c388f440060080044503b4848020080004f08002a502e87d001c08001330430bc80540983c40038094e1c00280924de300003c802608017cb121f40800a0800209035d0c803208633800340808cf3000d20801e54c9b401381b6d1400060802231016e788072946d3400260803ad50011a8803a080013d041ea480240801b2500c6548054691d6401262aca9800b4080a625003420800c024ac8002603d40c000c9a3c340046020ec80078056bc8031e080d211002bbc833c,
  0x801115072cbc8058a292dc03eaa99950029408010690068588140d2a228007c080564d0003908002158ccc00480801bd1005224800c08000b308004070286c50006036da8000a080084100bcac806e1f0838002a20f7d4001c0b5d4c000c080021d0eddbc807e080022308002e30095e9009c0809d5b00027080680814a4f0011e08084080037314a898801c08008c300e160804a0800059080008902ed55000c1316bc003a081745f000540806212505c015c048a4c0174025544002808425fb0000b4807a113db8001c036f6001444f6e78019ad0e76c018c04fa7400f013e2b401a8082a185000da4809c166df400a80800dff006204801a080040f04f0a08028080cd490009308012080074b00240c801408001b70095a4802e0800b9915b718805a080cb5900036c80ae08016a9042fd88074082fa590000b080240a639b7000008803c077cb0003c0816bcd001118801c0309c000c6,
  0x9acf3f00001c857008007130070948016080014b01eae0802008ac20000a085a4a50002f4801416bf6400545bbfd4000a080650b000588800c0b26b000801000017080009523eff10004080039703526880084a3558005e0822f9d0009fc80c88005e400a008a0b91000024813a03e2e8001606cf84000c0800a39001c748014095adc00820800071080019902f899001e01cd34001e0270f0005a031b8400660810f5b0001508006080011b01f6bc80c208000b51ead8080424e023c005e08019cf002040807e0800a9308dd74810408001cf0d2ba4825601a7f0020c1b8138001208029e906502c80c00612ac001c637a04003208038a7018448818a0807e710042b4804a0a1f3000540807393000448804208aaf401304a5af400448d110c00460cec700018138fc0001208003fb0243e480020803acd059338801e061d0c004c08005f3002cc48158,
  0x8d820f000018801a01b0d4000a085291f000030800e080041b0123c4820a0812497000500816003aec00002080bee700016c80040a3ef0700000c801803a6d4047a0800db702781080140657880036080b477009004803433f12c00360809ba7001d58802a06f48c002c021b5c000604aa10005e08699490000548044081de81001ab48028080867d002d0c8024080021d13047c801aaa1f20006008004c182ece080900800175080020b022f01001e3f98e40094080314300f9b4803e080549101912081320829cf500010481180b48ac002a048d9801ac0801e2f0046a0848c1a6f780004080cce9007a40806037fb00000e088ff0b000034801008001b7019cec800e0fc90800061a239c001c3daab4002430954c00960800907007f5080360832d0b00054c80143b800400b2080003508001a32a9e29003c0499800002080020b080049300cf75004c08016c308c5a480fe1ce268007e,
  0x80e92d0007f88030129048000e0800869018d54801613fe3000860804a6b0041d48010073cec02f65c714804ae08001d33d476c8066080a2f7001110801a080158f0014ec801ea7e6a0005e476e74001e470c5800064b9e4c001431168c008e1c1e9801b25a578c009c07a9a4002a0802d650875d88006025d0c0024080017b0277dc802e38a978006c08010730085e08042080026b07f374802403b844002a08000c1015600805a0d512c003e0d009003de0819f5b00018481200ebe1c00660801433000c8880400820e850001c880060800557009ad48012026448001408021f1027cd0801c3a162801560800a85c5805c8066600d8000600a8fc00044080dc61001958800409c150001e08071150003548092080f8590048b080180800709016160812408422801dc05b360001c08a1c8000e0804d27000ae4806a,
  0x731d8020e04f0ec0090242f1c0014021a540004080048b005e2c8018080ae8b0017948008080021d01958c801808028f7027b5c807c6f0dd400660803bff001ab8833c2b590000060891b0100008480680803b3900072482f8341424000e2ebe98002a080df4b0007dc804e086a7bd0000388060059938003608cee4003a10948800124a59a40060080507701077c802c0800089548dc4802409b38c000a294510015829c2c000720d4b5402a403891c00f2080249b00f7d080540ecdb80004080051b0a3680800e0c48a4000a2ab4900084080f9b90005b880086af708008403bad0005e08014d500240c8098ce327c00a20812db700010081ec08006790064b8800a08003711bd8b4800e080018d00e66880169bd0fc00b61cf820001615105c001806d1f40042080156b053b80800e08251650002a48016,
  0xc92be000660807d9f00030c80fc065b8c001439681400c61b8348002208312b9000234807e0800f59268518811a080055d0a2d5c80500a23ac000c890b3c007c65727c03d80800d2b2ea1fc802a080585d0096c0800e68c354000c080004f04525480181f0d3c00309337dc009c0800d6900276480de0832e870002f880820801529000b048116daa41801e4080137b003210800c085068002c50fba000a0080025f08004b1016021012e08c5cff000064802208032cf000e4080080804f3f000a908016080094f01065c80080807dcb0002148006080037710832880a20dafd4000a080015b4eca50803c1608780230121a38006c105520013018780003260800e1d00827c800a0827c550000608006080768b00183c8056080bdeb000b18800a473b8c002c2d7f84001808000c508a83c80400800bcf0482dc800608023a7018840807409da96700000880c6080605f010dcc811a,
  0xb3894008208009fd00a410802a080c7bd001014806e061ae0024a0eb5240054123c540014080a5c10013dc80ba0257a8002201eabc006e1b7ec80016080227f0105e4808a0800ac101fea8801e08002e319ce6c805a0e2b48004208009eb038b8c805a0801181054780801e090edc001e084beb90000d8803231b82400f00802c410b7ab4830408000671fb42c800c08570650000848044080079d003cdc8054082f3d50008ec80060802ed3027038800a368e2c0012080023900a4d080200834f57000050805a048c7400660800ffd000f70805808006f71926c0801808058ff00ccf08038080020b012b6080340800d21004668804808000430c9828804208004430074f481b808000a74b7724834c080036d02c004801269c22800300800071080007f033a69000808005bf005a988004080016781b1008038086c289000070800c08009a30cc088807008000c7a939c8801208004e1003084800e087188003c02cc200040,
  0x80112d008b54802e08005bf05692880c8141248007c080521f018b7080960802afb038fdc807208002a500e520820008002e708006650080210084080015b044f68810c10000430d41c0823c03abe8000a0800517006d2c80aa08000470cd760805804ddf0002c0b4cc8005408050930002f080ba89486c00640985561000024804e08008ad00b778805c080036d066fa0822e1eabc400be08000b508001b7049a290024080000d14ac00801a090c62d0000348006080017b748240802a25a27c001608002ab1248c0801208007cd004b6c804208046c9000b888054080086900a77080de08016db00590480780805a17003bac8038031c5400a808065fb002e3c800608012b91019c88042080f6350001cc822804b16400fc03f77c0024a9766c0016080739f000dc8800c8a3c6000ae08043e10044dc800229f2c000180800377029ff082b808003fb08005cb007c6100220800a612066f4807e080006702fb20803e18161c00820803b9f0046e08026,
  0x83813d0000a4801608029ed0c6f4880c80843fe500048880460e3b5c000c085688b0000fc800c0801f9901d604808a068d780006080c0d300213c802402ca0c002c462c2c009c02b47400e2083267d0000f0802c0d325800b808002ab0a3a28804a0887eed0000d4801e041c48003a080008308001b7108dbd00620801ff3102040819659e9a405123c13d000a002e5f0006010f9b00068032c200016080919d003384806053b164002a080018d08004d501e2a1006007e8a0000e06efa400300896dbd000064803c2a0544000a083fdbb00007880261495e4002a08000252a7718802a080029301367c80c42e57ec009804b1cc00041000089040c8c8036080017f012ee88066cb94cc00180803c89006b04800615ecd001b00800047038550808016d9b000dc080020b08002930165a90014080103f5791d0800c080198102dae880240800a7f516bb0802205ddec005c,
  0x2b440015205b6b4000a0800ed10ad20880063567840122023198001633cbc400b6031520001e2c1704001cac2e34004a080074b006c8880941339b000f6080189b0064d4801808001cf08003ad02279500120ba09000140906d89000028804898ef88000c08287fb0006a0801e080c03b001154806a08028c1009c908068080129702ef00836622b23c0178080044508007550044ad008406936c00483ec5a4011431ceb4001e08000532fc3588080168aa8002208417eb00018c80140802851009e148006883cf00054087c675000058806c08009850089308030080153d00805080d230052401720bd708011a0809cbb00d32c800c080281f00d56c8048024dbc000e0804b0b000430800c080036d0c5ff880960800ab50134fc803a057e28001a02761c00460d9428016411431000ae08d3e7700007c82760356680132b5e1f40120,
  0x56d91400d2661978007e01bd34011826ce440066061260009008001fd15fc0080380800b290480d0802866c240001408004b10be89880e808003f51f3428805c08000ef015530801cb7ac08000c0801c55144fc0800608ba65900003c805a08003c7005280801206123c007420a8ec005e2e4cb80018080058101daa880120d3734005a080292300375080e6027ca40244063d44000208188a70028588030080aa6b000a2880401edb18001e07ee1c001e0800515b88900808c0811ae500474881e0082f5e10000988238080059503af08801e01fb0c001a0806493001df8800a080739300696c805004c274000409f487300000c800208020b101bb18801c0204f0000c082758f0001c8801808029c3001cf880cc0800a9703051080500803b030023b0801e0805fa1005194805808002396970bc80b62fdad80034120210030008003fd22bdb080c808048550440808160,
  0x8001c91d1a8c80840895e0f000024803c08003cbd5bf1c805a0801583003540806e0804ab100c9ec821043ff9401cc08021350013ec808005007401c22f862800360bcdec006c0de29c001c0803bb90536f4803208284590000b8807008001cd00c378812608000a3080033702b615007e08304c70009608098081451f0017b0801008024430cc3f0808608006b900820480701715ac006005a3fc0018081e5bd0009fc80420801025044d90802c0819939000278812c26b3c00402080877f000604802a1b21f80034080732b001200807e0801091001734817c08010f1003034807c02fff400260802b3f02cc788052080a7b900075c8006116e0800080801d6904d528807008036590045d8806c6e5e3000960835ec002408344710005c4800e2d96400016d4ad1401d40800685009dec80680800611011254802eadd840008422f038006e0d07b400fc08023d500ad9c8102082d5db0000a08192,
  0x825d3f000a68803020d3a80042080033d32bb0c80720cab30003008003a108003b9004fb100c255eb840078082faef00037c81120810c9f0013f880ec080009d187600813625752c0062bea15001d40800e5d17b58882e8090360900003881da04336c00280ced6c0024080645d00216c800801b86c00760d7370000e08035e7052a0c8054210d6400340800017080006b2c3365003e13f5080028738cd80062080121d000d0c804607e798004e0802e030059ac801e08000970d659080184098c0003c20cb6800120850f3b00012c80b62d29a800de27f554019002f55c004e080055d004d40805a7e0b4c00120800679002aa8802a0288b4003c0f33b40008080048108006d9006785014e133f50019e095f1c015e0b05137000008807872b738001038dc48001e01f23c00080800d69037f34801e4371e0005a1d25c4001c,
  0xb7b4c052a0805e2d004ac0807e0cdb1f9000004802808000e901cb6c803c0800f470f089480380803d430005cc802e08003a901e0f0806c080a3c70005e8802009a808008408003f500ca10813c080669b005e08801a08003550309ac8072084c741000400802206af5c00200803ec9000f34803a0827175000978800c080356f000bd08018080404300324080a2217adc00501bee640034073dc40032027f700184080259303ce88801e41d87c000e08002d700b0b080042615b80020080b5bb00020880300643b8001604176c015e02666006ea98105c00d008020a100b37c801802f4b400060801a210079b080360800f070126fc80661587a8000802c078004808016750128d8801e0e881c0040080078b0154d480780800e7d05c28c80240542ac00380445ac004e1c947800248c42f0001e080f60d00012480041cf9a4000c504e3400ae,
  0x801b47004228802208045e30186e4800c20e1ac007209e1df50000188032d6078c006608f408001804f32800f64199fc00a0080010f04167c80c808040eb02a04480040828c610000fc8012080273702a810804e080008907335c80b40802ba501ce6c805c0818569000124801008f22c00680803cc7064d8c80e8036804006254a030000a05dc9c00200b3ffc004c08018771753a48098084dcbd00004c85c801db5c006e044be8001c198cf0002c4dc0a800240856f05000230801e0800649004984807208049b5001e1080b80800df30f09c080ea08780d90000248048087026d00006c80a808014a10017948026c58640006408002a1308568801208000fb02dda4c05c083219d000604801e0800af1008a20803a080079f7871dc80360815a91001200803c05fcb8006208184a900260c800a08003df00c030803c080008981d5a8800808003cb05fbe88010080035f008e98804e08014d501e6e4806c,
  0x8007ebb723ac80ea01f6e00036080fc410008dc80720583b002ae026524000a08002235369a0801e080e6c50030e4803808031a900812c80060815d9d0000c8803c08047990005f0804e1e7f04004208001eb0319308004a3cc980036080040f3abdd4809c0361a400180c408c00e60ba9380100080385f012b2882180802f7d004be8803008089ff0001e8802422b2900088080033701bc0080120805cbf01134c802a042d08005a0ecfac0026106588001e038714005a08006171516588094229e3000d20b025c013e0819a3b00015080fc08000c52ec548800e0800d1f00124480281bb484003207f65800060803eb90024048022be91b800bc080183702e9c0819808adf330000508456080163d00f53c801e08001a33fff98805405ad00002202b3ec0020a17d0400840809efb0041a480120800f0d52fa308030113710002e08006a308007cf003415000e,
  0x32727c007208029a7000dc880a408001a5014810800a0800d01002c34813e080c0d7000780801205c484010a06da4800460a068c000608001750ac53080024362bc00305d5da4001808000611c37bc80b44537840030081ff9d00009480bebbc5a800500e68280094081c91f0000f0805408137c3000d3883260d555c02500805777000684800c08012fd012504803c0800515288c0c8060112f74001208156f10003a88074257020007608007552311ec806208001f300e470809020dad001680bc68000d6132b7c002a3b0880003012186000680800655022d50804808070f90002c080a008097f7000d80800817e4f0006a08000e3015444c02c170b5400281b67a40014080582d0034ac805208004ffa995d8801a6e358400662a9b980088080a07900022880aa0f9c1401aac91330022c0824c59000bb8802010599800b2,
  0x1c7d640046033510000c3f8dd800b6081723900010c80c6620c000250080c88d0004e080a80803dc9064230821c08003470e0da88512b6ce64004608002dd02827880061e399c000e08028210c0500800676f834001008082b50004ec8012299d300014080023b03bd28802e1c0fa4002608f32b300002080120801ecb00132480640965dc006c041ebc000c080269f01020c8002a6b400006a0808e1500033c801a458068003a0c531c0062080013d036ec080660806c7300566c80340809f89000bc4801a792fe800b4d31f30037e0800b891514e4800408000c508001610aea1500720800be100a278809823cb7800880804a3903379880140800fd3008f208004080a309009bb880180ac6c8003808523030000f881620ab94402be0800cf1002b488084080f2330022f080520800e0903570c801808805a3000024806817fe34002801d4b4006c0479640054,
  0xa4d6400d2080069d0aed70813c11011801b205e9f4049c080438d00296480720808c89005628808a080015101386c807205e620001408075b50013b880040816da70003f0800e0b548400060800fd145a108802e43d4fc0032080260f031688804e849ac4003c066ebc00460872e5d0000488032080611b001b7c803a0800061080026518cbd100020800e170116248030080022300abf48016080293f00bd00802a0800b6501e89480447cb2a4003a08009710168f08012080020900fbc4807a81459800ac031d4000aa0800f0d00149c86780f487c01380800be1038914809623f32000700800e57008280807e5eebdc004a0800a1f0044b080104178d00024080224f075f78800e08009f53de32c801e2e7dd0001008030d1000930803608059bd001b848014152a640040080247900126c8020048b240028080015103ae0c800608000e3011760804e2947ec0006082a88000e,
  0x51456c000208003e5005ed080287c9320000605940c002029ddac005a0cc0e000280805a1f015690803c258dc8000c08000e337e180803c08004931805288042b037cc000c0804553000e1c801208007c903be98803e08009d901675480160620a0005637015400362bf2580030080035900a5f8803c080006b219a90801029727000360674c4003c09d5ba300000c807e074970007a0c23e402b00835ab50000e4852e080e17f000900812008015c5004a40808c080062b04cd48803c3b7530004e0800095017e948046080a2b300ac08807208003b9080082700540d000e082575d00009880060cf8e400649eace4001a30980000300804f490002e0802202166c0096831c300026028ec4000a0809463009150801e08000e3022254802008000970262cc806c08001c900bedc80127b4228004808d3bbb000028803c0801d9f0151d08012080125f375f1c803c,
  0xd37e00006acc2bc001e0806b39000248807202789c002404e04c0030080ec2900029c801cb2992c008419908c004e080c49100177081ee06ec1400540803a7906d7b4801008006170481bc80146efcfc005e0b9448003c08365b3000090800208011a705adac80360e654000d2080cb1700718c81f804e49c04f80803a63001ff480120807edf0004788004084f2e90000308032080e54b002b9480640804c7300d3ec8020023a04001008f412f00003c80300815203000cb480020609a0003408032d1009c48802a1e96e4003c0800c25010f8c803008070270020f4801e3b9c70002a08a8e0f000054800618dcb00014080018d0913e8807c080035b010e90805a0801e6d073ac48012080205f014f8880600801a4d0e3b6880c203b794001e08076210137f8827c080227300088086960543dc001c11bd1c001e549ba0006c01cea8000c0806db7011610801e,
  0x8b0e5700002c80063e32c000640a45c8003208016db00209c806a08496eb000240806c080bcb90004c8800c028c50001808000e5107e208038080bc830042b0805a0807eeb00028c813c02bb24002a080ae6b0011708002080042d004e64801012f00c003c080052900d494807a0805c4700452084fc3d4d78001e084a4ad00009c8014d1f62c0046080c5750015d880200f485800542b23d000180800bb904a5a0800a0577a4000c0298ec00080800f950073948010080013702fed480680800cb50076b4820e2800003080004f81069900ec0800445013100800408018b9002658814a0809faf000fcc800608007c370c218806e0800bb727e94480280cebbc001e080011b0800481012751000e04a84c009611f12800d2080738d012b0c809602f248029808002095c4828818008584800320803f5f00c68c802a9971b0006008007ed15fef0802a120a9c001e23d920003a0805b2502d3848026,
  0x800059cc2c60804c08006a303787880382c8b9800780675e8001685b00c006e331ba000b2371964016a2baa28031e48ac9c0046080565f00186080500833f910008c08004080008b0800115177b29006c08000b5571620801a0800a9f018cc4801633a68000b604770401187c9d6400f216ba0000400802e0d036a80801808005510693f0800632a8dc00241089cc005a6903d80032080107b018dcc801c08002dd04074c8006080029504c7a080980802c9f0037f0805e0879ded000054804408d9baf00007c8102136a7802c40435a000480807321001c70802208000f1012dd4801808000590467ac802a08071d1016d28804a080047f0120bc8094080013d03335480022709b80046029a3c00360d11900074081e94d000ec8805e1e7494018808006fb37141481da01f028006a080f7b10008ac806c03372c0090054f3c0078080563f0159848050,
  0x800bf53e02d4800c080491900f48c807e080dc99004bf080c60801a7b028c5c80740801e2f000c2c8150049ebc00ee13b300012e0806ff500286480340801ec700609c80140800bc3021e7482a623ecb8035eb5b3e4001e08002e724ac5080660557dc001462213c00120b19c8002a083c48b000364800438694c000c91e72c00080393ec0016769d2800681aecd800583542e800920800de7007b4c802a0852500004375048001e2e1a84000808609b500022480281bd77c008408001a500bb2c8330082a079000b7c827625ab98010e08001254b3d2c8054080071306dc44816e0800cf700e71880080800ae5001bc8807207b9c40096a5a0a800a62ca12c0020d55c3c001e080370300203080362637440012080846100020080a211f504002408010392e3ccc80120807beb00025080040771180060080326b005e988014,
  0xc78b68006c08075f5018430806ab43b94019a16e1e800662240fc032a7ed718006401b8a0004e70e294001e08004c7007ea880180800071c7b5e880660800dd30f46448030080044302436c80660828d2d000a20812808003a103d270812c032938004602916c002a080009d1e9bb8804808008f50097c88030080067f007e488032257fb400340816bd30005ac800831dfcc001e082ae4b000670804e063614000a19c260000c4778e80030080c2800f202d8bc0114808d6c013001ac4c017c08002b31b0cbc804608002a10b7798805a08019310dd724803203fb20003008001df00adc0811209bb5c01b27d927800464119fc0042080017b00ea48803c080050b005e50805a08000df59c6f481b80800683024d04805e0801999144bd0803ebf8c54002808016cf000c6c80080816669000e2c806608002f93b3cd8800c0570500046,
  0x800c070ca568802a75ed1c004e08026dd012448811e721b6c007a0800e7d00507881f815b6d800e208000ad6dfac482821e94b00008addc20002ac72d0c00061a9a40006008026c300518080060811cc500346c80780802e970030d480049360240006065e500054052d88004e25ef8400260800095080067f0263e100ac0bd1f8008a01f4dc004402567c004814da84000c3853cc009425f29c017408006c505c7cc823628af1800c4036540037a08014cb083a6480060800a3102f4408036080025128bd84802402245c00a80800305007d84800a0803c65005da88020080040f0169b880660c662c002a17ace80028080002b5822b88032064c24000408005810719048014080092f04de6c8144d2372400280820eb5000bc4804e08000bf186870801e0e8224001e080064708f59880440804969006af080100808609000e708014,
  0x800035080006b0cdfe101e8099734d00001080a6080044f067314c13218162000620b8b3400064859500016080006709b58c8062080cdbb000b60807008002c5ba3600807208059f300069c8038080023303b36c813e08000d3080029507c9d101720800647041964811a0802b3d00d9f8807a08097d300363480a80e4cdc001e0802f0b02e108802804ed6800440800ed10040c0800c08028ed02933880760800aa91a60ac80480836031000654802070c41400c60800fd101ca2080041ceb580042054eac00660800815008dd8801e080004708000710c7d6503b40844f2d0001a4803008037a30617dc803c080087100eebc805010628c00280812491000f84800602c7f00038032320001208d0f7300001c80c003e6840072081756d001868801018b2f80026374504004c0c2514003253abf00006035fd4004877626400a6080b9ef0002b8807a041dac0012080e77f000bf0803c0749d80018,
  0x81378d0039fc806608007cd0586b0817c13ca68016204c64c043808033eb00a79c81f00801e3d019e9c8026048a8800460807a5700087c8078873d740020080b30300035c803408000c701563c8030083378b0007448018080384100527480b0082fed30001cc802209a86000129f42e4003e08000ad062680803a08000d3074574803808c69bb00001c8028080665b0082bc80020801d0903d978801c0d6d700036080100f0fd4f480020539e000060802a4f00332c8012061250019c08001f308007ed00aed902a80804f8502fdc8802209364f3000024805608082b100de58801c51a74000600817bd90003008018148770003608003137996148020080207d0009bc827a2679f0028208029a7000e4c80780803e0500056480120800d0f01c428803808cad9900003880060816b4100247c8012bd465800240f04d00042065c0c002206ba78008a3293c4002a0800905008a00808c080183705c8588064,
  0x800059033f4080340422b80042ab03fc0078080d5970002f483840800fa704355483fe08029ab020da080180298900010080386f040290800c0801fa505752880b60808af500277c8018105b0c001e080364f0098e081120801733001074801a0800805003a1880060c0c3df000004803a080041914a4f880127870bc006e080040701916880347515600092080375d0436648036076f9000280801aff0d99808048045f90001208009fd00267c803808097f700bec480603d94e400b8080f9250001d4832408001a3029f1c803c0800683036f0c80b67dcf00007e14880400220800565002ac0819e080064d0a31948128080db2500022c803608756c7000038800604aa9400120b0f78003408001af13f17080140809f53003b68801202744c001608001b103037880560d7a640012275828005e4d145c005a08002c50c6af880b401a0d000020800c0b00133480540808293000b9c8064,
  0x5e96e8000cc89fe0003601c93c00f60801d23040bb8844805a348006c2b78e000b62c4ee400ea058ee00004143dd8005a08001a502040c8002021160008e8cdd5c00b010cc3400460811f800485ea088006208005b30597ec805a079c9000280c0cc0001a0800b7b0091cc803a0d0a88002a0800d2d075da4803c081485d001ac480da0800dc941c8e880fa080035f05aa74810a08302990008908142046cbc0116080298703896083240c1d78001e04e6d4006409d10400660800c83595c08801208037450080f4801208070cf00438080b60807e6100117480a60801e130025c8800208000d30800313015dc50016080052f00ec288030840dc800c21c0484007e1c3dd800462e2f0c005c0801609003b0c807e09e850f00000881d8080044900d818803e0800239087c2c80600b198c004c08578bf00020480120802b990ab1508008,
  0x88cbed0000888120915f88027427123000d4080aa170058d88016b4bf34003627a4d0003205d5cc00f609a1c000602e0b80003c09963800160806f0d00471c806608000490e44b080360804fff012e64806634096800180976c80054080002fbf0a008002080a699007594807c080017f0a33d4801e08009f70b9058801401a62000d8c2ecf000fc081cd4d0005f88190080139d0031c8800608000590800161102235000603414000060802fcf004b3c800e0812931000ef880220807aed0001ec805c081cc130001f4821c08e60c05200810c7900024c802008357ad0000d480281cc4040012759c900060117bd0001408019cf0013a8804608044650004148050080044f114e6c802808ec5c00180764f4000608002f92ead9080d8080618700042080f60658ec006cc112bc000e4c9f40005808005b3006bd0811063ccd0001205b964002a,
  0x80ba41002e688002597a6c000c02b3fc002808010c002408001eb106ecc80a8082305300015c830c081d52700159c8258080032994a27481740800f530382d480084ea63400520801faf0a35c0800e0800cfb272fbc8060082bc21000064801221404000240801bd701b77880b41e0490005408001d3a37048809c08000a7080046302cd11005a4ffbbc00306d0874004608003ad0b2b90800c0812037003078801208004c101100480140661cc00300a715c0048210f1c01d80800da306986480921ed0e800d608001f300750c80b0b3815c00ee0800f3153a180816218497400c6343d70038408081af000708800e0805e2b000b3c806c081790f00166480121ef7d000042c0328001208000df08001610b0a6d005c0816b7d0008bc801e080008301f250801c081f07f0007388014087a0050000d0804c0800a811e0ee8800e080012509f67480660800b89004430804e01c4d4002e0434e80290,
  0x800199080033702b05d00300803067002b44805a09f4c8002a08006f1a0e5c4801208010e74173c0804a083d2c00426366e8017e06d0740516cc5580018e064d0c0052080002f08000f135574100060be0a4003e6a2818002208051a7003894800e080464300f518805408005fb002e70801c080195b00499880aa02155c0076080025101c668807e08074390147b4800804eab40012083a4ed000398802a371d64001e6e6678000c0802bfd0558e080582063100102086030d0000b481160cd7000510088079700002080280815bd10002108018089e20004a0803b1b00a02480f008019ed005bdc802e083d19b000090801a0ec68401027aab780078080f9e90024f8808401bfe000240883d8002208027e30784d4806e080061f016108800a4e24cc00360f0c18000c08001330794a08012080004308000590a1605001e080017500d500805002866000542ec5c80148,
  0x80b381004a28800e5b3c0c005208012230377b8809c0805e75003480801434ae1801084e1cd800100800dc9096348802a080050900678c800c0806b89000264806e08013c30015a08018081260d000ef0802842f0600066704ff4009008014b134223480ce08001bb0800241016e69003c080510b029ae0800a1327d4003c08010f3003a5c800e1c2e780042aac6d4006c080aceb006b74804c117c0c006208002694da20087c208063c5000bec8004a474d4001408000a701a1d4804808065c500045480100800d4f0742d4801204ab68011a18d1ac00120885c75000060800628b2040086088107d0000688016083c84100003c800208047fb00be58801c3a8ea0003608010c912072c801a1a09000078078370005408001c9174dd8801c0809037000270801e0800233006e1c804e08002c50070f8805a1794cc00080888bd100010c80460800e1d0010c8802a08003c7498cfc8054080033d00a9448060,
  0x258900036080562f0066fc824003114c021e08000710246f8806408000a30800445021de100a80ca3b000600804091009990803002c490001408004810108f880ba0801db3001f3c801e0e62b80024080149f000df083589173a0018608012fd13b384802a0c2280000808005cb00cdf0801808018a7012dc0801e08000c722af54805e080002f0521288048080008908000ad14fa7900084c098800409a4b98008c08010690012108052563a6c000e6b3b100052beff8c016207d178002c08073c9001750804c08001fd0800409009559001a06322c0018080128f000e0c8006047798004861a22802080822643000798802015b858005a0803f3b0035bc80780798ac002e0d171800320807bd3000d0c801c052b9c008608001c13f94008064080080f008a7880ec080063d08d6e080602c46a005a4074b3800980cb408000a080007f2667cc803608019fd0572b88018,
  0x800bcf0145f880b020b598003408001b766ec4080502c28e0001c080042dd78f98816a085833f0000c480ac419cdc01520e0a6806340801c19027ab08066267c540026037208001208022ed0545a4802808002390b0cc4806022c77c004a080065301f6f080241307a8002e081eac0012031548001412a2e0001008016eb14cac080063bb794004417ef04009008129d300019c8076c2c9a00030d19640001408028bb01886880423d65d40018084ee4002408023ad0169ac801e08008270026e08004248a78008c101840002a0815faf00116c803c55864c001caa289c00380803ffd00d70c81e40ce1fc007a2c87b00310080085302649080804612300024080f773000178805e08004550081fc802608004436a2ca0804e07c67c002408007e10d3ef4801208004a900cb68801cc3d020005a07bf0c004e,
  0x8000d306d2f0802a03537c000201c568008e0f5d6c00240800047080008b1200fd0032080146f17def080be0801d6903744c821266dc30001602352c0044080477d00141480460465f0003e49e49c00f013156c0148080079d08007ed002bd500c69bd3d8006008077030003a8809c08013d5321540800c085c0090001088008080112d00c4b8808221f0840008080161b2448dc800a0801655032970801a02f1c4007e032b40001601a22c00482caad40012080349d000ae0801a5d8704068202f808000808358070007b8819208023a701972480a804f94c003c0800fad0319e4800a0906d801323617ac0014080107300f3648096412460000c08a368001c2b3050001e2e3b6c002a382200004e03acbc006e96102800242bc8400018080812f007ed08010841a10002408003710228a88036080009d01e234805a,
  0x302214010a064f7800300b2299100000880dc0800de5027fc08042204e4c00387ec6ec000c06d8d400060581080028037158001e01f1ac00b408000c708000e50c336d01ee0800b7b0027c88204025a5000101856d000180801b9d01ed80806837007000a20b4c34009024d264001608046f90023a0802a272e4400020a44b8005880c328000c080002508002090c5a01004a037ae4000406cbdc00564dba3800be093aa4002a080068502bcc88066087a633000144801211b9f8004408100f1002810804608019c70009cc80061d605801040ecd50024c080079d39d7c880de78a7ec00f4327f3c0162a3f590023c080378007203e2e40066c6815800040508e00060080011b08002bd012a21001214bf8c0020076354001606e7f0002a08063f50160148068092b70500004480be,
  0x8035dd009f3c800e08011050012b8802808534070000a880500a6c3fb000008808408222a70001f0808a08161f90016dc8006080109302a37080820800b23004014804208000e3014568802608740f50000a485bc62d0cc000208001751e45a080160778ec00320800ae5002e10807608000b5043dac80088d7ffc00340800f4d04800c800c081f6090010d480321edf300004080f7cf000978800208019b1002ddc804611893800480422880074abfbe0009c77d12800d8080582b0015b8826a01c63c000641bee8002e080283f00111c802a095d1800b00b7268000a0800c0700621c801a0803ee10064c08004080de29000948802008028db004768801c08071cb000cc0805a08002cf039b1c8072080025f0800409007ab9009cd233f000600800af311433081a00802f7d0034d0826e0800ad920bdc4800c16ce54002c12db4c002e08006f10c7a288024080003b4936808020080214f002240803a08013370017348270,
  0x804c670028bc802a0800be1005da880125c8164003208030df024b2080060801a3f1f963c8082080014b9ce250804201ab5c001a0809b510084f880c001ba18041203fb1c003c0800223008cf4800e0801b7f005420802a0c2894001840c154000a0800d81001788800e08023290037548046021ae0003808067bd00e3b0811440008800720803c2900406c80760bd52800b0027ef8007e35a96402340255a4000605f468009601d134001c080016f0c357c8006358ea8005c080179514dd4080040802ce30020b8805408014b70c00f080060806fd30004bc814a08d4fbd0000308054082a631000108830c0806a670009f0807ad59e54000a08005cb1519688140b9c0a8013608217270000b4801e08000c708004490690010030040020004203657c0008161104001e0801ff3003b90800c0800851027ea8800a02954400e6080520901e2188190080076107bd0880ea,
  0x1dac7800300800425622de88002a7d5d400460d0488001408087dd000200805a450ebc000c02eb5c000408079cd0089f48042080460900088880120802a4f0022d480322d3820003c080195b0457d880600822a6b000d5880060801c130753d4804055a4fc0036020a90002a080051500809480927d061801c2174fbc05fe0871bfd0000a8800e08005bf0076e480420254c8001213cc54000a0801b410352208024080003d08000f10e5009001808000ad080032b0c403900960d344c003c2a270c001e427068006e080286702512480420843a47000058800a23e554002a08002f500b4008018191eb00080071d10004c5f2848007e08003591a3bec8006ccbaf000020800c070185d48046080022300a0e0803e0801a21112a3c804608006ad0082f8800608000adcc4c14801e084b51d0000f0802c080142f0074c880e4083d3a90000b082ec389e3801b066c468001e,
  0x800c2f0986ac8012080092b0132c0802408003b308003cb007729001a0811d3100024480120e8720002e0809e2d000714801208008411fb1e08048080062b0045f08012080503f018b34801208003df004f3880a408009fd00ef0080a6080142f07d2bc82bea10da8001443a6b000580472200002c35df4013e081c11d00046080dc0800ae768f71884f40800989005d4080220808c5d0005c4803c08028510803c48048813d5c000e081307f0001a8800420f1f000440888ef7000028801801a7b8001e2d7964003a0c6be800060aaa6c00860800191034ab0812c0804165001268808208010a50c6c8480260891a99000028804ec9083c00340804b2500120c815e080006d1752c880ae8e89dc001c0800a9f0097bc801207d5500048086ca000661fa214009e0800985023d088012300d54000408013f901d8d4803605f70005721e3664003429327400120801e891604d0803c,
  0x80038f00ab1c8022084e26500003080481677600042ace39c002a08071e1001de880660b6e8c01b84a8b040030038924025e080e2f30002f080161595dc0012080258d0017a080c00800f590f6ae08014080134501e5c8801e06d024004008143c3000534806008e5e400722a9ac8001a02dadc003a080477d003810803e0800c5f0036c480940306fc005c080035b23bb1c808a814540007c0806ac90005b88060370e4800980db3580186087dfc006608003f102290080460800b7b00135c8002082650f0000b080581697400008163550003a8892fc0158a8772403f0031bdc005404930c0004084e00b0000548036080028d7a6b50808a0801da7004ca48012265248001e40d75400784cfa1c005005aa24002a0805ca701c318812610f1a400240801bef00bedc801e084ecd30002a880700808b910003788012,
  0x11bd1801240802f830018c0815208108f500277480220816853000468802c022700011a0800593124d14812408001a3155f4c80a20809ebf00144080bc080a001004f58810c14541001020800161080034700ba3d007a080a0d9001388809010b9c800400803e87002d4880060801c2b185b448042339348000e1c52ec001814b984004c08116410007a4806808004490038e48078845614004c08021e50e5b8483d408001af01876c82a6084575d000088801e067a2c005205fc280024080073705091080a41000047470848807e0f6a540084080048b02b81c803a08048a10013b08012081b1c300072c807e03c8100032081a12300088c821c08001673b35c4800408006f107b32480200800dab1eb554801e080010f09fb50801808000d320bf00804c08019ab09661880500e4cc8000a080005316a2748012080004f0800089449551000c08002cf01f7e880300993d800780ba588013a0807fcf00655c80b20801357007cb0818e,
  0x800cb3113d50803a080031d00ce348092080132d2cf188807e2c4c5c0024030674003c05e27c00720810cd30002c8804014d79800140800b659488f08034080102b01e258804a12ec0c052e39da7802f202e1ac004a0800a3141dc20801608001994673dc803e1293f8008227f324003e08007e10cfde880820ab15c001208025b1001f50803c080011905e638800803dfb8002a0c5204001609c1d97000018804e0800c5f1c3bb4801404cb8c002818e00401b64b4d5800140308e000189ec210003a4dd4d4006e039820000a089af1300006c804e05b1d0005c0801849000ff88084040390029808018b3123480821808005fb080067f003a9101000802e9708a750803c08005ab06af688030070998003608005db01ab8c8006126300000c049db8000e076b1c01200801223001d0c8012085b59d00002880ac0210300044,
  0x348b48002e08052a501ce54801e082b337000090804e099b0400509beb1c012c0809caf0005a480e40800ae7008ffc82b208093110003708126901cfc0060082291300085c828e385438005408001dfc3430080524885140078080018d0335048030496cec0006023d000006530ebc0030080fa21000b94808c0803be1008bfc80be066c0000140b20b8001e08007ed080092b00205d000a0800a9754478880188eb2e8003c153720002a080020b2a68ac8014080164f1349d4807c0805d4f00f7a48036249900013408021f5028d48853e080011b08001850a1c950012080068300a668805006f7e8000c16fcc00028af3d10000808001012fd460800a19797c000e080316703583080420800bdd07c27c816601cfe0025249d184002a52a2f80008061c7800340804d2f023310800608a180d00003c801204fa40002c024db800060810189002ccc8006,
  0x802881000a5c800608091f1008ee0802a080038b00407480e40996283000024802a022bf00020419230055234cd3c00d80807e79005564800405db7c0030080d03d001c74801a020240000408256bd0000a8801204d81400087b895c001003ec64003ca7a384004208131cb0016f8802a080035b01ae2c8042088c0ef0000308006024d5c00360387a800d2080029306ec34809c0800727015b4c80c8026194002e081242d002fd081760800bcb0371148036024cf8004c055b60001211e44c0050080243d0009ac81c80806943011f2c8130056c4c0002106658001208007e10800971001e7500dc0803c17001c4480c01a7d8c017c0801b7f01cb7c80542455940010080260500108c80904190f400662a40e002060807ced000964801608000710d2ac880c208012b5012de4802e028758000c1b0090012008012310d8bd080300b29b00014,
  0x749030000c0569180078080f209000338803a100004f2b54a4803008003b315b45480260809e3b000818803c086b7000840801f9d00098880b208d06c021842a63c00120800065033b50803c3b0e880034080030102163083980e82e000220800425211a6480b0080138b000ff48006ab3a100072037bc4001e1c05d0005e11feec00c048b21400200bb4440052080052704abb0805608004493ef6848028080721901c674805a080006d080011b043f81005408028df000b58807e62253c01b86048d401ce0800239125c3080300800ab500d0708034028f9800300800e8701d628813e0b3c4c0020338eac006c08001b7080040f01b07d005208000c10168f080f81e818002d0c1d660002a20d01400280809f6d00189c802a081c4a5000b28803e24a40c0060487fc4002a0800827005138801e08174010000bc806c08001993c4cf4803a7f12b00072,
  0x803455000cf480100806f83000c24800608003470150188030053808009c7f872000906d44c00534080052f00c468802a0247ec000608058ff0131b8805c038cc0000a068ed4002001d224002a08008cb13f5b880300824eef0001d8801224502c00780856b8b000104804e08c209b00006881b45a35a00038080008308000bf03f611015408006530c979880200bc078001e24ff44007e080010d14105080720abd04000ab0a828001a2aa35400700814cdd00111c801e0e9fe8001808053db0005b880c802628800ee088ffbf0000fc84a6080011b01e92080100258c0014008001390197c0804608012530f9edc81380800d1300459c803608142810000d8801e080465d00cf8480081247140010080139130c8c4803e0860073000050804e10000430c28b4c00408044ab035acc803e0803bd7005350804099dbf0000e03fb6c001c0801e89005b2c80020801f85040e8880b4,
  0x8017ff0ad280802411f268008c081663700142081920253b4014208040f700d998802002f2e800766fd3740060264aec00726799c8000c08004190082b080060800fa308459480120801051054d2080c20f42740028080024b09174c809c08009250558e4801a080055d08362081e4628f080060080373f059598801a080006b48f454800c9e1f7c001e0295f00006080157d02859480700ee41c005a0804c8d00159080bc074bb800d2025a7401ce08000a308001eb0a0ca904140800be10013d0803c279ba80004080243d003c908024080134f0dbf7880060801a2f056cac802011ea0c00ca08002577c9698804e6f02040024080050b00627c8018d4cf9400f008000c17953b480260800ad9005528801c982e9000060809c400780845c4022a0800dc9026060802209691f900000c804eb6904000300803a130010208128080299b037c108018083260001e,
  0x8000290d9a58810809fea93000018840e0808423002bbc811a5b9c6800560804c01010b94801c632f640002080045d0074e0803a11e7c400660cb8e0004a080d94f00032c800a08053ff000cd880087908f8003008012af00c508803c08006bb0081108012080c4f1003844800c0803f410045c4804869a354003a080843b000e1081160ab46c002809976b700000c800e0e534800fa02bf2c0042080030100c1808308080008b08002f501f37100122e685c002e080863f003030803808aa7c70000808018372d1003d00947c23000030801808001511bf18080020cd85c00040808bbb0002648024080195100918c803e08000490c1d30801c08009e305a168801e082db1b0006cc800e0806ff5001ba0805a0e1a4c00043f8c0400726d7580000808006831a2ed0808401bf6802100801cc90042b8831e08028bd02e0dc818c097a8c000a08000610865e0801a0284ec0004ab24540012,
  0x4c2d44005a0286c80002033824003a258ae00002080228500844481f2080052f06c5c8825e0800a2100979c8090151f34004c07709400e07cde64021408b6cf500003c804a08018c7001cb880040801591052d4080180a431000620800a75289b64802808031210004ec8018080dd530001748012172158001e08002ef00af5c805c080431f037bec80640830fd100081c804e567270004202721c00780814f450007ec814c9517e4000408000974ce3b480bc0805f5d0064e4802808007790aef3c81e205af1000a0027930021808005a70134c0813e0c20b4000c02491400340812079002e5c800c08d36c00500800a973b7104800411334c0018080085d00342c8012100000b0800043314611001408057a101713880180876ba3000058806a0802bf3015054804a1576300028051ba000860834ac00420800c5f03a9f0801c080059300298881400a01d0f0000088238,
  0x3bb548000603e6dc00320803145022b8880a2080123100887c812401c0740098081f1ff0005fc85a45598fc01a408001fd007a34800e49ce20001c081e6d9000ac88096b34f0c000257bc1800480805723000c68803a03a554002a080283d00072080300801867275dc08008080195b06db508012083705d0002ec802a081da9500075880462e3f7400bc3795d40016b100a80062037cb400a00801d7d00908480cc08034970811ec800808003977a7c048018044e9c003c2d5bac00462834e800ec2bacf0028210bbe400d8081018700061c83c60e7e30000608004c7158f24805a080a30100037080520800e7100fe7c8050024df4000c0800d1300743c806a01d6a0001e052d64000c080629f008fc480620800ce30076e88046081a86900021c80301b9174008408000f1080015b086f4d00482ccb8c004815027c002608017e11e4508802e,
  0x623940066080a0df0009d880020800c5f908dec801c080127d388344801e08004c7087ff08032b3c73400300b5a84004c08012b33c8a6c8176109b9800ca080059500c59481a60f58180196080139f005b8c8380080102b00587c800a0800f250053288012080102502ca5480200809b4500bb6480240800bcf9eb7cc806408001fd010b6c80503453140030087fd6f00004c806604904800ea081b7610008b48012082cf2f000ad0800a0800095c96da4802a081e20f000648804e080ff8b0016d4801208000df033e288002c48a6c001c0b64cc00a456ee1402e0080d54006830ec5c001c100007137881cc0ba08114010000d880f0080073701e1f8812e0fc31400940803e630064ec823c08005cf3db88c8022b923f8002615686c002e265bc00014463b6800100898347000018800637e54c003c0800623011f1c80260806367010c28805418140000060537d4005e,
  0x80002b08004c1075b71006808000b5af3d80801c080059f010a288060d3e978000e07333c001e080492b005b308016058dc400d2080b6390002a0817a080051505e9a483cc01e84c003008031b100219c8020080033700c77c801e0800107010c78803002b1c800240816ebf000ad0800a2e7784002008161b300080c81204c51240046080020904b27081088734e000200801cf30c2da080ea0e945c0022080094902eae881f402afa0008e1c0c5c00360800751002928802c0b7500006c0808c8100a4388004080003d0d0320805008016cf1cc48080a008000950800137138841047c0803775002168808e0807b1700033c80080de58400161af0100050080002b145750808a0806c35006794800a08ed565000018803e080076d008f6c8010080211305841c80b6080103f00f020804c04aa78005c080035b0081b0816030b4300146080ba07002fd4804008025270050ac804e28db380086080023b0207d48004,
  0x80010708001fd00d981000202fce400120802bcd0074188046081b25300198c801808002a11c9adc8012080130d00166880120802063026dcc801402047c0012053d38002a4fd5e402b2021c50004608042230050648002080136d000bc0805808015d70bd8d0800808000ef080016708ce0101fe20908404d4110384005801c86c0060112e9c0006dac760001ea1e3bc00065a46c8004e09c95b900000c801a20fac8002408012b3002f80802a08012fd00cf8c8064080004308000e51d18c5002a0b7ab00072812e44002a1881480036080002b08004fd054b7d003608008bd003600803e9095d400300804d1b001604805e08043e100040880500801edd00ace8801c18fab000b40800095666c7880140802903083e00801c08007eb02f178808c08006a30454f0802a161f84001208075fb001d6880b822f1880008080134f24290880a80601d801e4023ee0009c69eb38000c,
  0x80430f009f24808a086ba1100004880540750c0003008002410104a0803e08079250064348034ae6cfc003c0804229051d5c8012080281f022f20805a06d26c00260841c9500032080160a5144000608017f5005178801e080038f1f542c800e1e2ab00052080da9f000a5c80240801a05007ecc805a6ef550008a08009fd357714807401f924001008000ef010554800c0ea084009608015430f77d080120804c73000b04800c1c40f400c07c2d44003008032f3008b4480924056700042080013d01d2fc805e08016ed0024f080aa09162cf00002c8018080091d1e952c802e08005e700bd9080321a254c0052080028300f528815615da9403e4080220f00a16480ec080574d00046c8024080aee9000244803a08001850166e0801a0acd84000a080acaf002dd882ee080078b023a9c802c1841bc0024323204004208009236c67188084082523b0000d0800608022a30d3c7c80dc08016c30011648066,
  0x80015b0340a880ee0800a9701116c84ee0806f83002ad0803c0801c1904b0c8802a01ad040016080082925ccc88042080011502b14c80360800d6901b2588006079fa4002c08081590156348072080002908001c921ffa1004602e29c01a008089fb0143bc8184083207500006c803e0211700010080006d026f70801e06b2ec0012084ff4b0000908068100001f08000953f1ac1002408189dd00047880180f227800b4afb520006408008f90800a210019f9004e0801d630fcfe4802039e0ec001e08009711a2180806c08834f100002881440800dcd0010a0815002648001562307040042080269f09f25080520800047161dcc803c0805227002454807208000d302feb080a8199500004e08002e702c6648012ac20c0000e0800c2f0052b480281179cc0140080543500032c828808180950001f4802208001cd08002dd01800100240800dbd009768801806751800062b8504006e08017d5028460800c0800089080015d05fc7902dc0ae730006a,
  0x80018d017a5c8400080001108003973209ad0006080010f1803a88018080266502734880a40805cd100074080d8893a700064080015d00ed78802402aa80001808008c31a0af0801808001b701fb608020081c69d0000a080a00818d450001e080481a49f0002408005d1002ec8804a06bc6c002e024a380068085fa1f000068801c0805363002c1080aa26c53c004608006410289b08026080242900157481bc0c179470000048006081a8c30002608082080321d00312c80b029410c018a08000d35cd948806608000e908001a301692d001e9f1e60017a0807a4b00d7c4800e080373f0010708042080069d0025f48034159b0400b602a3f800dcb4a68000e40809caf0029b882ca0805d670048cc801435165c002e0800c7311bb60803604e7ec00681e4d2400100ae9e400240800139014c1c8044080201d02f94480360a74789000008803c03c47000060bc1589000004801e080095511f9d880721c3724004e,
  0x81e7ed0000c4810e0800bc34b08c8800a0801a0306c384809201b490004008069bb00093081a008008db93af308288082d7250000e08046080014b0800167085dad0038086ab7900013480301613fc00ba031250038a25c36400220804c79025cf880240800d8d0ed0f080060803b530071ac8030c057b40024095a6c0086082e21d000110805e01fa34000c33ed540012080011b013938801a20bd240034080028306de0c80f2086f7803b2080035b011e4480ae081fd27000198803c080cf9b0042008008097130001e0804ce100067c80486e212c00b401c84400160803f3b03c930803224f46c001008099cd0004748090080143300108c803c0801645002e448050080149f03dc7c801c08c11b100002480da0802d71002008809423394001740daef80012cafe6c009202407000240800c4100eb78802a0801b05050d7c80f00205fc005a0803db5003e60803408000b30800251066d39001a,
  0xf8ba40006080038f004530800e04a8b4002e08038e30101b880320804253009d64802808245c300015c80480800e3b0a079480b408005274a87c480141a4ba404000acece500000c801208000e902430080060808893000bc48078081c463001494807aa2a4900040b4f750005a08024a10bbc1481c8057abc031a08000f1080062f011b29002e080162500f7bc8002080191500473880103655f800783135d800240803c1700102080144f9d780006163bf4000c0802c5700cb6c801c0a63ec00cc083791900008480560906e5b000028804e61778c026416ec34006608006bb08cf988076148b24004e0468600074912a2800420ef984004e08016bd1f715880100bc14801860800c9d1109c4817c080a6bb00491c800a1bb820001e0ef7840042a14d2000aa08000b5080011916590500ac080309100060c803c0803b890081b48030080062f02100c801e080006108000efb62921000e,
  0x807c8b002b9480100dbd14003c082e06f0001448008081217300118c807e0c150800040801c810039c0800608004e10040d480a40801cb5193e04800a08179ed001698805a0800aa9007ee4805ade1650003c49b288001a0801cf30011cc802808005030ebd948092092289900001081500a6130003c08000c508001e70e21a90004081c6ed000090804a080006d02c2ac800a274848002c04c2b000105e4cd0001e02c4240002080baa30070d0801c083a5b3000138805a2ed28c002a18a650003c0a4448003c080317f02472080b40802405001ba88162023c7c010808d72c01aa07ddf0027217166400160800095085380800673374c001a080016705f6c080180d4fb000180819469001de080c40811213000768800e0804faf003efc80f00dfeac0132080871f000e7880a208087590088f480c6020758005402fd800042ce351c002e08003353d36e08012,
  0x71048c004c1bccfc004e080032b56b3208002205c64001e3f88a0002e3a3a7c00260804a1d004f18802e080065b0d1e44806e08003cb321a0080105c7ba0000c023c28007a0802b6f0009f4801e056968001c086760f0000608410123bc0028204db3c001e08195bb00010080282758b001b2059e4c00480800ed5001f54804605a870002a0800043080013705e2e500243b97840072c59f1000120fe2a400505e4ad4003408007b501faac8056081c6db000818804c08098150006c0805408006c50206b8802001cb8800840801625106190806c080035b434108802808000ef1719488030080062b0e4738810e08001fd1efe9481c80800745013df480260800dc97eda90804204e1340270c6cd9c042c072fec003408056830019ec80420812f7100196880180644e800060804cfd0154bc802008004fd05899480661e2420000a39f2f400b0,
  0x802ea3000a3480040bbb540038081c6c7000134810008006ad0a76f4829a08084cd009b28804a08000e501be84800a7bc360000649776c00c60564d800b60429640430080568f014fac801208000a35c6ef880ae080cd2500054c80060800035080016f335c7100320800283067afc800a02ff58003208000951199b4802a0c3ac000603abe80002e06ab240044080253106f4f480520394380014c45f10001c0a61b8003205ead4004e1b6db8002a0804ecd00172c8012092c2000481c8010002408023f90008d8803604d474002a084e98006c3b9030012a039abc005a0800ddb311f28815e0802e33001c348076080059f1ff80080960a70dc0456080106914128882a20ebe2c002a0839d43000530800a08011390151a48068080051bcbf92c802e08004bd04b15080140805bc9001918807208072a30002748018571c2400300800e3500995c8030,
  0x803eb900099c80540800199230ff4815c081cedd000ef4845e43776800301b075801260504dc002a080003d1e3de880220c612c002c0bbc6c005a0afbf87000008800c08002b315d220802819b4b0002c08040430003888010080004708c0e88042080035f00459c800808068bd001abc803408011c301197c80bc080009713b544806a02d4500006080143b372fe480f208005510045a0802e083ea610001448006255e8800620802beb01638480840cbd59b00000482b8021aac04b009fd6c0054049a9c005e080653f01b4f880e008096e500c6c88138021f88000608ec71300001480340809b93000aec800608018eb0556c88006080116f0fb76c803c0569ac00360800c890c3a38800278896c000aa82dc00030254a600020080153700afa0802808008510438f0801801c0e0002c02a6f8001608042f103ca14800e150a00002208002230c6aa4800c08005ad00362480f8,
  0x80d0990039d880240864a2100006080780822f25000150820c1205d801065ec08c007e9156900234ab77b80032847a3c0004080d469000114808404886400140808fb7000e74807c02dc0c0026080a3c700045880666cb9a400180c253c008e080042d2386b0803e08016bd0178fc811a083be0900008080ba0a0860d00001481c00809f23000bac80140800b3f2dd004800c01ae6400480800595004724803a44a8b8000c0473d000420442bc003610003e501d7c08206022de403cc1aa8d4010e080128f002480801c7b52c800081542b8000c0845f7d0000a080280800125080062b01b3f1001208236470000fc80540800c5b00135c802005d34c000a01ccb0003008002599487b0806c08000174a62f88048049ed800980800d8701d638807e08f7ab300006481fc080b52d0028d4801a029150000a0458ac00620805585000ea880e208008210d68248048,
  0x80284900186c805063efbc00160815d73000690800ebf30540006047158005a0800a130d3aa480d608002f50a867880fe895dfc0006212ae000300801f75002e00806408021f502e5a8802608e4a4001e3add10002a080156b0026cc8052080321506712883ba08133bd00035484b00800dff00dac480362daae8001e0800053084cfc8024080016110923c805a0563400014080ea3500024880180800eed015a48801c080205f034e90805008003cb038db0800a02bd0400300df8fc002c0801f97000c5c801e0d6a0800247e58c000180814b85000130804e08000b3080018d021765002a0800925072220801e300af40066080042d5f0b88803caab12000240856e630000c8800c080028708002930160c100a20bdb6bf000004801001ad9c003c5e653c0032080258d09538080a00d7dc0007a08010790028c4802a030d780216b70d9c007e08018c10377b0809c080015d33aec881d8,
  0x495bf0006c08627830000288072119aac004c08003356ab6fc814c0351d4031808d58c0060083ed070001048036080abdd001418801c1b87900042754c74000e030fb0001c082972900016880146c6790001c0800679080067f00238900d20802f4500d77c8036080671301681881d61dc174001c85f584000e762c38001c0809f730006f0801a080016103dc64809008024f7001d84803c046bd400161439b800180b74c800920800871034394802e08016bd03e41880900800a753695888146080008b02d6a4801e0800d01001f40803408273730003188008025e6800120800265a13ffc80d85f9e9c005808000f124944481aa02853001eea98d8403940e5fa4001e3cf45000381b6440002e037014002608a992b000038801008008f500bbc880cc0800dd50235e0803e0800ae501ca0c80040b5cbc004e080089b2fed40800601f7c4003c,
  0x8086a500120c801e1a667000022d309400300801085008d7c8066050720001008000fb6b8a40805c080010d00dc7880460b7534015e05b04002882aa250002e27fedc00a801ead4002a086a2770000908026036c3400700813cb500078c82ac502344003c0827473000084804a080276b0009e082e208038a700085c800c0d8484000c053abc0010080022d013fec800c1037340008b36e9c001c0800a8100240c8068080083f4364848024080b5870004cc819008002950e2a1c80d208004691e65d0803e0802bf902211480780b273c007004c83c001e8e9908013e080158323f1cc807804214400180800e7d00114c800808071630155ec800602c810005e023844001201e690003212b90c005ad13ff8000c0830b4100038080282168700038025ac00100078cc0045e0933d5700001c80460a83480014,
  0x8003b302fb98802002aec80034043a70001408038ff002c088006035d2c00340801d3500080485e208003b90074d08002397e5c00186b717c0006080666101bfd080180805413000700801e3c81bc002e8d06a800bc08e04eb000010801637e4d4000e0800107066628802808998ed00001880261933b4007008000df073b9c818e08ca7000a8550dc0000a080329f014424802609a8a000045901480026040de40004080230b0006b4801a080049d3b3530810e77b74400280806fd70006cc80b40311dc00a408154510008cc80827191300038840940001808219a100017081480810d23001980810a082637b00029c81c820abb40196140cd00002042ab4004609c4e000620e423c002208ca999000018801a0803ad50172dc809a96e310003827fec0003a069b3400680803b53002914803a323e08001e,
  0x8002830c124880360802bfd09be5c81380802ec014007bdc4015a11884800e497677000c8573da00072100ba4002e08047b10004e0808608059b30009048006317b18004c02c6d001b6081a69f00050480b60800493023b588018080150b31fb8880420bf9cc004008070c70008f480060eb9f8006808002cf00f2c88018080b173004018800608ac99100004c804c0231fc03da08077ad00140082140e00b8000c028740001a095e0c0004080097103ee7480e05d92bc0024080016161f714807c080574d01185c804208000ad08001670f54010024081ce050009d8800201ce2c02aa08001d3080022d07afa1003c0802851003798800e0801eef000a34800c9a5ed4000c0801c3d08435c80120800ce5005de88016080033d01f2e4805608093d7001ba08004080323500e4d8801e081f7e90000cc804208121430005e8803c080089f0160e080aa3db344000608006bb00ce008064080002f08fec88060,
  0x8001cf23768480260800c0700137880424ba93c004208003550049c080901085e0004e0804d29010ec4800a0a1d900044080b7d1000208801e0f74a4001e0462d00016083bca100053480320810d270018a08028080003b08001013fe971000808000e321980080301731a000181544f0003c08619eb00006880641eb0d0000c17b878005008152d70004b883e4075fd003040839ee70003d880aa1bf2bc00941495740012063108003c03fc30000c080904300ecb88008084a423000088807e02f59c00a80308b40058081aa2f00173480a2075708004e1d9bec000204ff1800240800209012ec08018080139f0019108006080eb9d000344801e4a30c800220807883000c54803098655c00660906d4d000048800c08226450000c0801e866f3400060800b6f00679880c8cf582800540a4fc0001808016d3004610802a09042c3000014803a,
  0x80fa51005548801673224c00120802a65087b88809007297800ec080170f00193080700800a6f13cb30800802a0400088c4c830010e0801c0901d724839208a9d4b000070800c045e4800d2080040905e5c48052b371b0003e0826d29000254801e085c3e7000158802208463c004208170e700057081040d782800b40e9d20003a08e77c001408002ab0d054c81fe08001cd08cbd88102bd842c003408001f30a0644803007d424000e080cc89002f60800a0943ec00181fe18c00ba08005c9083c58801a04f54c006608011e700e69880460800fa3001efc802a0803f0b0003a88072083a0fd00071485a608013eb001c08808c7519c00010d0ff20004a080008308000bf03db350024bc0d2c000a0801d6914f9108030080c509001bf0800e0818197002a74807e080ae9d0009b8800c08e8a00012082f6bf00016c826809e76c01145be21c004e083538002a,
  0x86e0390001f881e008c38870000188006081600f0026ac80320802a6b04daf8806c062150005a027a84002a080077900dd68800408001eb5365e0801408031610032a8809408003f106f3f0809207eb140016080319f000b40802cc335f8003a4add74002608010a3014168806608000b3025894802808137f5000174801e305a30003e131584001208c6f0007e080976f00d16c80ae0806e330083d880822c514c0050082b01f00007c8012080040f0230f0800c08009350111f88028041448008003699806c60805c2f00068c80780fa1bc00404da1ec0006080045d449a6080060800c730da64c801e0800199080035b043c39000c0800acf1c6d408012080071f1316f48032839ac80082085973d00012c802608d848002a313f1c0070080003b043e6c821808001d3007e34800c08004ff142544804e0814a1d0010108034080279b0025f880782d48a80018c95508001454e4e00054,
  0x687cc02ba104660007208043eb00f82c800a080051b00d5a88110029d08010c080484700aad080081269200058024a5000f00800a7f00a290800c083ad9b000078803208001eb17cce480840812d550020cc8058031d940044080015b056d4480240557fc005a08000bf0b70c880be080015107383c837a0809ef9000f3881660801b7301842c80260802209000910801252467400040bbe84001a6a64b000360800c9d003b2c801208013bb000e6080f005a50003f409f7baf00001880140800a85001790800c0820af5000a48801e0205840010100001dc02fc48030080bc0300023480140801867022d54802ebb5c48007e080023b01b51c803c08003df1a64cc80da1b46700028080aea7000a20800c03adb800020805e6900dc6c80343049d4000e080340104228080460a33ce900000c803e09214bf00002880405ed8680030080033d895488808008d756f00002881e4080058f0042f084ec,
  0x8099fb00154885c60872bc0040b59dc4010806333c00388e8a4c008a080b37d000d58802a080024b018bd48010080121f024144801e0833fad000078800c019f80001208001af3f71f48050080009708001372499ed0004164244000810e96400840804d2f000ecc801899eb2400420805999000518807802084800120d165c00127df5f00036b07cac00d208000b5078c208022080067f008f94800e08018b302b7c0807808016e1004b1080460811d4d00017480305683bc01ac252cac00f00802e3900055c80fc3f7c940102080050b157010819e04f46c004890c18400f002610402520800107080059902d16100640982f0300001880cc4c8a80006608021f5009174800605ff28000c353910006612590400360f8418003608006a336a6ec8020021cc40010078d5c0012080f1b70001388020b91ce800e408015052b14e08106,
  0x801b3706a980836c08001e708002a1018ee9005008001d31df218806c04d63000c40803a1300f73880ae08038dd020154801e080060dc00c9080380800455009860804213f45c000c046e14002a59d95000364e135400180895a8f000074805a1f2560008408030d700053880780800f170023d8801001d53800b408017a502dd2080983e2210012a08007790a45ec807a9e7c2800880801f99000c4881dc4a626003dc6626e800202cc818003608016db08babc802815acec00b419a1b400062321b8000808004c702006880169eca9c00064c2ed000aa080065341ffb4801c5a13a4000c0806ceb01ded48002080008b08852880a608119e9000114801aa50698004089167800c20803533000724808e0801b5901ca288144080004308000612875e10086080279b016714801c501d74003e0801525003d608006080549d00f77c802a08010e700c44080481f75f00064,
  0xbc3b800148e0b2000e89b8290003c08000df6bb578814a53c70c00568288f8000608064490049f4808208048a10281e8801a080175d00b0a4801e55f07800481404f800240a4a4000460818da500011480560802a97029938802205fb1400141c71ec006a08002dd080051100a81900260803e0f0037f4806608009c74e1bd0805e02b59c002408002f5080031d02a57d002408000df3e036480e608003d701722883280fd6c80200100004314877883ca1ac46c007808008a51a499c807208034bb0022208050d31a40003c080188f00dee88012092714002808012b91e33e4801a037d6000103ae900001a042af400045cc244005008001751c17148018049f6c002261e1b000086c93a0003408000c17cd2688020024e98005a03ee1c000401e9b400060808c8100a8f0803c0805563000d3880560800bb70cc5ec809a0855595000108812c,
  0xdc5a7c0060080058f0028548046be46b8001e08005fbdc9944804808031b10008ac808c0806bbf008e6c80160764e8009619fddc00060c35d0000c08031270027d8801e042c84004435ec84006a08043c700132080261a99cc001e089a0e500008881200806673000a7881744d903000a004cb9000086fe6e0003a0809b4500069c800c08010f10040ec8018035b5c001e02fe980018081eedb0000d88090034f6800c006703801c20800097080011b01a1b5006c080023b0800313013135035a0800107a85b38808a47ed9400021d489000487282a0001013fa40003208000e308004cd01f3e500100800a3d0040a4802601bd30002aca156c001809cf8c003c6d7884000a080151121e46080ae08002bd0543548032b928200030080323503124080541984e800120944d40048083823d0002d48042100003dd3b9e0813e0800d8d01acec844e,
  0x80062f0c538c802a02b8e8005208916f70000548056080acf9006298803408039bf000510805c0d2538004e0e5cdc0012080934300e3f8802209de31f00000c80120846183000150802603041c00460967f800660803703006b4c801208032b70023288216241c2c000e6e95400090080010d49e9a080ca25212c007e0800be101fb3082ac080008301dfb8806824d4d8007c0800067a60ad080800800be9015e508030228ef001ce08119a50002e48058049e9c0002080594b02f6c0802a0805e570004ac81f008001c100cd44805696662000060823c510000dc80280800841636c6c80080800d8b00ba1c80640800d3d2d51b48048080033b09180c804408176e30018348022366f30001e08054550008c481160ba838001e6ce1d4000a0800d8d76ab38809008000971015c8810a08453ef00035c849e081fb5f00021880302d8db8008e10000593267e480b607f540002203b5a4002c,
  0x3b239800ce08001b7dd3024814a0819bfb0007a8800ac2c2d400181aafb40006080016f00fac8802a08030e50056dc803e1bb0d8007c080017500d41080182107e0004817e0500074047ab800ca1537ec01d40838c9f0006548002080ca070004788070957d980032030b3c0054080353b000f1c8054082667b000a7c8028085f4f7000114804e75a878023a03da0401c242ddd00032081b9bb0000dc803408074e1004764803e0803a6d06711880300b041ab000008806a08005db02085c803221d750019012dcb00048080074f008520808608009ef0182e4803002374c003c0800b650b59f480820800cfb01d208808c040d20004e08141d90011e4800c02932c001208011ab00f578800c66c310000a0800c910012b48056080094f0113b080160800581005514808404152c01fa01bfe800600864c79000088810e0f26a4013e094990017a,
  0x800359021b4c804a081551b0007e8801008000c73dfd88801e080092315345c803c0811fed00021c80802decb400361c4b58004202e0fc00167002d80002c11b84004822de0c001e080035b06a208800a0804b59000354808008007378aa04c801608cda9f00001880da080a111001c04818c05d1fc00c02a9d4c007c080008b0bdce482480800fd303dc6c828209de4001e002f800004e08021e51458f4800a73617000060800a6100642c805609af880004c6933000140484280012080f8cb0001348034080335b025f2c8024080006529b4048018080f121000594801e03f7f800420465b40012804d8000240823c800ba08006f70032dc806c0b69ac00d2080236b00100880200802861006158800a0803841002a6c80780800ac10023dc80960800c1100241880720856cf3000174802c0817c570000a48016080111502d4b0800e080080f0077b480ae03aad801f0,
  0x79098000c0800c8317697080a84c1700003608001a300cd5c80c8080a32100b7dc805a080164f01759081d4080012508002d7089969001c0801a9313e9f0802a08007f71b2574800208068ed000ea8800608719e70000bc806608008e903cdc0802208106af001e0c804a124b880034274200015c08001a5099c4881320801c1913f9a4816e080359b006c4883d84c8138000e092e467000044801e0802cb3001a008004080e1fd00019880481b865800aa08085a50043b4800608000e308001b11224890082027f9c00d405d574003008003d702d2e4802a08433c7000088802403c9e00024080006d07e0f8803c090840900002080728312a4003c0803c4303c94480180800199080023300c8e50006053df8006033df2800960bd8de5000004803a080091db24448803012130800440e1ec0002208255f50009b482881aef8c00ea08079570107888360128e0800240819ecd000bd0808ca4ad48008a229694001c,
  0x801169009c60803e8e3a14008408adc4001616c5300102080016f0154a480ec024314002e72f408002408043b5006270804408013bb09fb9880244fc96000580811ff900039080840800c610aec78802c2738b000fc03f36800de1bcdf400d0149a9c00d208007cd0d6b7880a4744c70048c0aff3e3000008802aab29bc00221ea26000360800a97018b04802408065a1001bfc801409f32c00285686bc001808015050b3f7c803c08000c5080016705bbb5005a03925800368a8274001e022710009208007ed0069d482d608005810bdfe080e4062dc8002e8dd47c0072089370d0001088006a54a3400900807b190105b4801208030a302fe68800e81d91c002e724c50005002d55000b4080026903ced8802a080352d000cf4847a0805a77000400804008009f703dc8080da0858f210000dc801e0808a850028f080160d7994007e,
  0x80a2c5000c54803c0a51bc003608005e763f000805608001a300dd44802e0815f2900043880320800b1103febc808e020c5800c80800649025d0880062c710c0040080ddfb00015c8078a1918400440801cb7002e5480ca24e7f0006c08000ef08002ef014f290030080103d006df88014088370004808003cb01a0e0803c027998001208a1cf3000044805a0800971001d90802a08b210f0000648136080001108005ab11c3d100301d1570016a272b940202253ff8001a082c03900062c808408008cb002d4c801608000616f8850807e080112d00b43c801e080aaab0009d88068080038f009b08805e023c7c0066bc2e600036b75bbc005ac04b00008c080119b000f58806c080181d00125080be02cf9400b6080427301c7a880100800de50771788002081bae500041c802a08061c700481081200801ee3006d3080f00802773009d1081b404a4d8030606392400120805b7900afc8801208009d98008bc805a,
  0x8000a723f988803e0800e1700142481b0073d14002e080006b08000e33e4ae1002a29565c002a080025f0276a880720ffc54001815c27c006037dd8400740800d8b07874c805e792540000208017b30bc14c8072080189d012b78805a16531c00360281080016083cb21000654802a08b7a09000018802a0487a4001e26413800c60812c130033248182150a5800ac08000611a8ec081b804f5b001381494e0007637440c00a8261abc00600b0f6400142e90fc004e0906e000de08000e50199ac802203e5e000060801c4500c804801e080481d015d98801e080017520ace4801e0805a2f001f208038082e72300005081600802f51002010800214450c005807287c0012080017f08001df017fe900620240bc000a0800829102300801408005c91064d880160a0a6400500801aad001c0c8166080efc5000540831a0ea2b4020802cd84000c,
  0x85a9eb00024c80560a1450006c080457f0112a8804c155c40001e01dd3c001a5d78700034080139f003fa880500801a11019cd8801c080010f00e7908072082164001a0804a45000b68800a08163f10023dc801801aafc001a0800c5f848c8080180397d0005e7142dc06120800f590068d0804408908d7000028800c0810003000bb08058080b70500b9a0800e08017bf020284800408009590bf424805002348c00160647d002dc45f4380132107364000208009eb0261b08018029f20000608cbcc00400803ffd00039c800e080823f0006588010357cd800240801ebb003390800ea685bc00100801e2f0120fc803e084839d000128804e0bb3dc0070304a7c001208002871c97888026d4bdec001e09b3b000d2080008902117c809c9ae76c02884ad0f401b6a07dc8014a08021f500076c807008054e900c81c805a08001d301eb10806c,
  0x80e4310001b8804808493c9000148803a17ae1c001e160788008008eca8004247a3ac003a08005090768f0806c080138102488881c2080055d02c31c83540800ec343ed14828808004e102718c800e094b6f9000020801e133ba4004e6df4780060790df800240202c0000a080293f0c8b5c80540800269010cbc803808086f5004184801808000fb0194a480e20804ad5000c608072080812f001fd4800243b6880004b76b70002403e8c800aeaaad8c00080b4e2c001c01da24000e146a2800280801d7b036a988030082bcc10004c880260cce84010253ce48001608033350614f48170081b77500013c839a0a61580170652cd8013c45d59000300373b000504d893000781b48a000300804e9100064080b4075a5800526a5a14004e3be098005008006ad02aa58811a084cadd00005c80280801a2f0313a4800c,
  0xf37e000120800b3f009f9c800e08006234f30a080e40827059000a488048080006b511ad880b408007b501f3a083642a7ab80164705e3000220814c4500020480320807759001d7880de6ab3c4018612ad60021614c99c004207cb700046028df40006080758b000ac8800c0800871161040801e03015c001a0800581004ff0800c630f380004b48a9000240800f070facf8803627933c0006080f0a90000f080ae0813199000324804a084c8000840801c270438288544283fb0002a0805b01006b9480ae080215b0336c08024080181d0046c880026ab194001c081095700012c80b6080058f00a5b080163b0ea4000608040a3001248819a2e589c005820a6b4001402d5fc00280802a9d02add4802c0809d5b0001ac80ca0801f0114d030804208699fd0001a4803ea551100016080032b07cf44804434c9cc0024020a14000cab539c005a,
  0x8057a90052e880880802e370504d8802c0bcf800004080315d0132488032050b1c002a3901c0005808062950042f080480800a31012480806e80dd2400a01e387c00845dad94007e08014450026a0805c0839c6100048882c45e846005c809f81000240800b8d164d1880140282e00010080067918c900804ab8b64c002e0806409006090801808030c70160208062080a31f0010b4803408001cd080025902eb9d001408127bb002564800a09aab8000e0eb37c000608028d509e150800608035bf00a0dc8076080491f0172f8800c08469070003c080b419b2e8008a07cc44005410893c01be1597a00250080006516f80081920800977109554813e5182e0000e131e7c000408005090523a480020947c8007c7fe24000747255d800120800029332c2480240375c4003a080016f04d8f8802a0800a672844b4807e0223f8003e32d95c0046,
  0x22ac2c002805ffdc000c080064d91af04806e080071302b54081e006b18001b4080670300028880380217e80268080010d3ab67880dad0fec4001e080096b00b0f88004412920009608003c7008a248080080047f021e6c812008709d9000184816c0802947006714800208020650598b8800699433c005e6e7db0003c100001d972f18c030020b38002a087ecbf00014480300630cc00320801ce10050e080ac17ecc8005408001af00fea0807208de95b00002480ce08006f701192080465d79a40072062850003072c270003208002a11dc91480849aed3400b48cb024009c080062308916480ca082226b0000f080d408000ef08000f1655fd9007006eb3801160e893c014a16c59802ce080122300210c80cc0271440128050744000410d72400ba0801b37005208803608009f70dcc74803c169b3c000808023290012648030080107901034c8036,
  0x80004f2a0418804838375800420800eb70e78cc80480809e2d0001f480b408029ed03eb0c80f408001c9099924807811d06c025e080008b37d1d88450089562f000018800808004e105e348805a08009a9d25e048186081c83700014880120845d7900008c800c08015c111be2c800608001e700e7a080420801391001c54801817093c005e080327504c9b0803c250d88006c032be0000808019cf06a9d0800c080521b000ed880e82003b800781b1fc8004208137e3000b9480e6080359901b868804805b838002a0a50bc002408009ad00a09c80364473d00010058cb000140801459010438800a40f5b4005617f8a800fa08161a10002f4801a08007790dfca0834cc1a358001e08004bd004af4801a080013d043288801208004690379948042d52ef00096081af170003dc82a4080a7b9005244803cc803340098080015161be2c801c01dfc4000c0f20f4004808080e7008c7c8038,
  0x517044006863d3fc012a0329100008082a0e30002e0806a0800bc30059dc801a1e2f0801b0044a58006608016190022848018080003b11672c80ac040344000c08001df00a2cc809608001a50bda208024252d3800060c8214000616bc000044080283f0b30a8806a0965e6b00000c8008b26174004c07011c00320804a6b0026188010080303b07d838804e080017f01284c800614cc70005c02a9680048031d4800be397224070ad96918004c0800955050be0803c080017f08001f3045679002a0800185020f7c802608737690000c880460800e8f0469ec804808000c7020ab48006b93a600014d558e8002e08008210031a4803c080505300d3bc8006080c7c1007878800c080002f08c400803e0f68e4004608011690082f8806003937800c008000bf080098f01507900082b63a8001c4d3430001e080a7b100129c8032023a100006ce635c0006,
  0x89527500006881ea2f0e5c000c080025101a8ec8068080082328dd9481ae2fbb00006c080033b83e7e8802008624770000988018080c2030024e880100800f53001458802cdb4f40003433c138004e0803637000534803208000e9550568800c080d483000140800c0800b6503386880ac080016f563af0801e0802ea30009e48036080160900280880de08014b7012b4c8140083145d00051480e8080491900372c80a2080b2d30011e88290080042507bae8802a8cccbc00340805ca70160d4807408004270f600480400802f27000c3c80080804db1001afc81a208001f7698ac080c8080486d008e308054056488000408147bf000180807209541b7000024801a835a4800061a71f40040131afc00aa080501b0065f8805a08021850b414c8046080298f0009188078080a4cb000228803808006ad005ff8800a01f794004e08008bf004ab880840800049469110802608010690f895480e4080109d05281480dc08033fd002d3c82ba080028300ba7081ae,
  0x80006d0ee160805e087aa4000e080178d00a888800a1bd19400840804b1300cf6c80020807e7d0003f880341a2c8000120800e6b00644480304de2fc0020080a493006ddc804e3a35e0023e019e54029a08003ad00ba9083660804e1700945c800c04bda4000c080004f0c2a5480fe0804325000548804001f45800327f8724000608001012a2ea8803c61d390001e081cbcd0007b480ae0809fa300cf88800aaf7fac006015fce40032080080f0145408040081ce0100144080260800f070067fc8018083ea4100014c805a9d0310002486648800040801e2b0540c080626e0404003408093ef0056c480560800161080026b03f3b9006c08055b7001b70802404b5d8002808015f700b7a880260800d870010c480280800d8b01d00480081c0dcc012408015b51295c48002084560d0001008018c5e610000a0cbcac0068083859700043c80e806cc9c0038129a6c044a,
  0x80020b05e00080a0080391d0105c0802c080470f0070e8800c0801c4f065e10807e09b736300001480160802fed00bf288008080052700584880180832923000458805e01b084003c080804b00084c800e08615890001788184080008b11c01081e808112a9001b40819c080a321001f68811c0fe3b001140809f3b003b38801607ebdc00920829d1d00012880280800d1f0111a8800e59f30c0012080035f00854880168dec0400200800c5f0028c4802e0800869049980801408287290000c88022080685d00d71c8062126730007e0bdc4590000048064080eac700011480240b0b7400ce08017a50d00e88238080becf001668823608d2a5b00002c805808063ef00039c801e4d08e00012c5f97c003e080004f040cc0802a9881e40058082bcb70001d482120800ceb116ac8822e3c503c009a0eb3680074080dd6f0051e0804e0834ed7000074801608202bb000168805c8ff1a0001003720000b40800fd92010d8805c,
  0x2ad2a80018726a0800cc080640005c69d868003c0f0910001e0803c29003a3480340c9bc4005a08022310291d8802a0dcecc0092080013312e440805a12de64025c08002833d469482724e1e7003ea3dd294000a08243f7000ee8805a080b0510003cc80060806f8f0012188018080164500bc58803808083e7000508800c08007ed00f5508022086d93d00011480420801079558e58801203de24001a1578100012083936700025c8082080007f238b7880302852580012080058f01c70480060223c8004a4041bc001602b548009e048e0c00880990cbb00000c81340800355063104820a186d30005e08012c10272ac825e07bbe801a4033990010a0c18f4003409b190900000c805608010f14c8ff880600934d800940d1ca0006c080045d00a0c8800e0800fad02209480107cb654000808231670002d480180804193017dc48006,
  0x9c30540038080011b08001a51aabbd0288081aa9b00094480ae0805df10072b8801e15b23c002e282f90009c0b680800da17cda4005a036170044a0426bc00400822da70000e4801e08008cb0039608060080031d14b0e0800c0800097219bb88026186f14000c0815f79000124802e08001df074718801e08003770058bc8024080e5a500014480120801625280560801a34b36400cc337a2400520801087028cb080780801073008b808024080300d000ca88014039fd00022d47c24001a2f91f8002a2735540096081a8b7000158801c1964a001260803ec501b144801a0800fd9009a60801ea3b52400f00801867001324804608007b5008d1882167cc0ec0194080029501123482349de1dc016e03716000f6080041908004430063a5000608059ff0005c880040803be302f82080260800223080056500ce25005208016a9000ab08054680b68001a3a2f9400401f24140066,
  0x800ffd0019448006080a24d002b98803e4c60c4002e2944e000200802159010d6080d006534000c04d3640004a080653900bfec83ac0804adb0084cc809e08065b901a00880d2080c88f00093482fa08006f101c600800401ac28000c02a8a00078080867d0004b0806208058c10005d480045e893c002a0ca830007428a7f800300803d6f0026f880663d618400520800239008bc8801a0290bc005208002830e484080182152b000080801835001c0080581430700062d1f00c006a080fb0f00067884b608011d1000ec481ec08065ad00035480c0a4fbbc003803d70c002804d3dc004a08007db42d16080127f0d8400d22142c8004e080363b0081c4807c080041b09e10c80c8aceddc001808024bb00386c802e0808d5f000f18801a080074501f70c8012080082908c6b0804208016db026be480100f873c0012050dd8000c2368b00036,
  0x800035080014b0817ad04020edfd0003a08084f10024fc8006080036d86697080a8020be0003c080015150623880263bb0b4008e2bce0000300439e000a20a0ecc001208017e9156eb88080084f6bd0002c8802408004eb007bd082e208026590c043480d8b1df7c002a0800133080039701a889003414e8c0006051d200002c04cd6800160801f0f048bf48018080061f017ae4803619c4a0019a08003355e15f48030080c1e1006be4803a2fe998012c080368f023880805408007e170e5288096083f6ef00039c80aa0e8a98017e2d7d1c010a124aa80094080043f0800511008b21001a01e29c00a8080060d06bc44802a086968004c0807e610015908080080d099003ad0805208006d9c7aa9c800e01d2300118080346d000840812c0837043000588800608026c9018dbc80083c57340090080a9b100450480060800b6530706080d8081f759000b50809c0800257dcd6d8808a080284901d9248010,
  0x80090700b208809808daa8004609186c001e1167900030082ba0300027080060800a6100f5ac8018098a96700000c8048529224007e0802065043e1880c821d388000a080092f02c9ac80d20bf22001da080283d00e5a480a8081a0e10002348024080151f000b94802a08007d361530080a40801147008858801e035d14004c080023b01d844804a2b7d10000611b19c00043912240042080006b07474881e01ea0c80270080665b000df8826a046e0c00240b43e4004a272878004208015170afd74800c080d8a10001cc801e080548f000f50803009157b700001080600814fad00013080184aa440000cb203b800126a841c0108183584001e0693c8000a13bb4c004406fc3400180800a2100241c8028080018d018f3c80680821ecf00043c8064081ba39000d8c807e0800be90055088014081810d00016080400800e5701116080020807a050006048054,
  0x80003b0466a48032080083f0058708040080f1d500039080242322d8002c0800b6fa2f4f08126024b7400de17eb98002a01cf1c003a2d942000980336b0004c29dd98006e032b94006641ed3001680805eb7000e608198cd9b70008e0802b2700137481ca080092f008f00801642fb1c0048089e957000024803008000f108007f701692d0054039a2c000806eaa4001c080011b0800283013ac500020ecb7000ac1491480036080807700126c801a080335b0064d880dc202bc0007e0801d9f0214bc8048080217d0045fc80320fee10000603b804009a080007101fd70802a02729401343d369c01fe080089b002c7881d45014f0013e236314023a0802335028340806608004eb05aa3c801c02ea34003e0807303001f40801649727400320821bc3000070803a0800059049d7c804e0819817001920802a080a0f10034bc802a0d17480078,
  0x348d0800563ee08400060219d0003a5201040014502dd400d601d0b800244270800068080247d00071080ee17a8f4004815eff40026080614b000578804619763401bc081844900033c800e380918001e080142f0911e4807c0b7bdc003e080f79f001d7880360e62fc000608011150010d0800608012970bdfec805a080622100feb080700283b001fe0800f5b09fb4c82000b733400643bbbfc00080829fa10007c4803a080033544f2c8801843b018006e0801b55000a2483a00debc401880f01940010080316d047a54800e0f21b0000a7952f400440800b930d1e54801208004bd016030802a09e68c005a03807801840815d490009608062080007103d8bc800c080160f11d4c4801c0801693001a94800e08b38f1000070806c098ff8001c4aac6000ea0826d6100042c800c0800905001bb480545a807c000c,
  0x8001cd20565c80300803199048e4c8024095bda900000c802408001077ac8bc801e08000590297c0801e0e676c0018aeb124000e08020a1028198802e09a76400b0083e77d0000dc80280805cbf0074f4808065b7cc009c08000b301b334802208021c700cb10805a2854d40048080366d007b0c813e0805bfd02d930810453dff8057408017b9000a80801e080189b1053b48074080116308a32c801608004cf2667f0806cdbdd28004a0807efb0052cc80460800373badab8801a080118301e8848064d86d8c0002079828006c0600e000160800dd500108c80ba080689f002dc08038080049326a1f080dc080a729000d38800e03150400a208002ef8ee248802a2481c4002e27c40800b40c61e0019231f524027e08035ef060800836abacccc000c0802fd10055448018080002b08001f305b2b5000e080aabf0001e8803c01d8900006080d523000aac801e08018e5008198802408026b30083c0807c,
  0x6e85c00c04983e4006e64da68001c080024b036f608108080077302b7d080320357d4023e0800f470032d0801a080377f03161c837e01d9800186080b28100040c804215ecf00010080016f055f5080660467dc003c0fa91401c4032fe40024081752700058c8034080008928bb7c801e0d6d88000805f758001c080013901af10800e073f6c004c3f1134004208024a10cba1880c80800fa703b978800a0b1a2c001a0800a6300bcc0803008025270363a08004080647500385880123d197c00141a4c44002a087103f0000b880a80867b80034080044900f300801a18478400be08002510286508086369f4c00a20816405002f0082f81928d00024080f4c30008e8839808016ed0d59f8810e260ee4002a0804d81004a08801602fb44004448e7f400163cc97800860807e2b000304802a080259706344880585ba1180066,
  0x2d923401bc080016108003cb02f46d003208151330003d082b848574003240746d80022080011b01875c806203d130006c5a65c8001032daf8001a08018b9139bc480360802a730049288006080004f03b59c80180782ec009a0804261019f68800c127f5000d2046adc000c087e03d000024802a731ac00080080139102b9c0801c06fe28000c038f10000251500c00126cb318002e0ea1bc001a08950570000888030080531d005158810e0803e1d00158c805225324801440801a2f007a108380080fb0025e08ba587000014821008013f302424480100773f4003610a3b800060773dc001408001b1080074f009ced00041f9a1c00420800e6b02845880360997740074080024100c0d48004080411500171c80140800d3f001cb4805a1337500004522f78006e08001a500956c8046080b3c50006c080380c7c3000841dc338000a,
  0x53225000245a158800ba08000e90cc77c800406c0e40014155954005404f034003422491c0072025a10010402c5b801b40800eb1109c808080080220909a28080900800655091c60806008013eb0801a0804211c654000a05a498001e080491f000e04801e4b3a50003808007450657208022080350901d15480060848b410000f080480b4cc000422638d40014065b84039c0800f4300734c80dc08006cd0b07cc803e0800049080015d066e79018007d3a8021cb70b9000100271b0002606e68c002e0801381351888802a080260f08666480180804193053964805008007610648748234911ef4000a1007b8000c02b2f0001e08003350aa0dc801e080012502e24880ea0536ac001438498c0018080064701210480240800cb501e37c802e080114703121880481d32c800d29222cc012e02e138002808121c1000138801e,
  0x83ca1f00061481360837f000201b01f00072126a0c00b43df634000608007550118e8800a080069d00252c802608009770042e8804643437c000c08005110043ec806003404400785a945c0464080492b014f9c803a080042d076578801208000bf080012505148d00c8080035f04243c8028055e9c0032181be0005a09b65d1000014804002bfa4006e08136bd0008b08022080076107ded48126080043f05c040828808017f30d13d0800808002e70054e0800603c3c400240804dc900060480180d301c00041b4e0c000e080052904ee688012084e229000064808a147c4000109572a00038080069d16b6b0807606bd54007a08000973f7eb0805808007f70151e080140807a930007d880460805abb0047c480020813ecb0006b8808a0806f2f0008cc805426fcfc02bc0806859000f54816e08052ff00355880020800ef901e064805e095598001e0d54a400681ebe0c001e,
  0x5c9bb0008c05fa9800340806a2b003e108050188c50010208147dd0001ac80304942c4000a542568001e0672b40026132f100046080235900a1ac809051c18c007404dc2c0046053f10006801fe40001213874c012a0801e2b0070c882b8108078001e1b0e1c00080803b9b00095c80480ea49c01320800283023fc88058080671900e5f883720fa10400b41427c40020080514700090480460800377005c70801a02a7040018080006708001bb02db0d003a0801b310065b88096080017f9805bc808012e344004c08001370a20b48038080e6d5000104801e08375ef0003e8807c9535500030080183b017fd08008080642100d520801e08013190134d4805a1e8930004e12427c00360800f0d0012c880300801885000b18805a09608c0004090e1c0162080013300ea1880cc08eb6c90000308008054ce000360800115080046900d4d5033c,
  0x75aa8002a080a699003f1480820ea5d000d8080259700102080602fc82000260ad684010c08009f5296bd480c00e9ae401380802f7d000a44813e0609900008080007f02a800801c0805fe30146e8800e08006176b634480ba04e3f8004008001670800515015fa9003208caec00ac01f56c001a080002f080017b7ce599000c0998f00016080010107dd9c801a030c50005a3a2e9c004e08005d1008e008084080dc3f007378833c295e8001720800ef90080c4808c081188d0001b4803408018df000b7c801434eb4401080803a87055b8c80060800e1d0a8c2880820800d3f00fe4c801e01bcd8000c08086ef001f8080300805e210014a080a4031e68001208041ef004534812a080ab4d0001e08086080159700155c802808009fd00cce4807e08000a35150b880980809b1d00114880a0080023300c108800c0808bd900a6808036080d661000c8480a208000ef142e90802a43929c043a02d8a8001c,
  0x8012df18e118804408050e3017de080340826ccf0003a88200d4174800d8080010780d1588046042b1c000e081516300016080cc08151db0023a882f40807859006f20804c08000fb057af8806c08002a100e91080c8083143f000220802e3e03f40054080036d03f84c808603e05001e608000ef08001cd0207dd005a08000c50192508040080045d0072308014080055709f5a88016036684001e025b00001e081e34700036c805408050a100ce348006080486b000390800619aeec004e106f9800181bec580038acbce8007c080cfb50058b0801e04f28400e40800ae5005ab4803208008514af948803418870000a8080001f079d1080140441880054080139323282081c6080091ddac4e4806008019ab007ca481dc08097370088f4801e080043f1077a0803c1691a800641aaae000a80800025080016f08e0b10186080009508000ad019b6d003808ac66d0000d4807e082b31b0000c8800c01d18000121ed714005a,
  0x313a0c00be0808fb300072083ae09bf6400260ae6fd300000880c00800d3d002378800a0801b41006504804e04eeb800b005a9e80072080275f02c08c80700d3af4003c70083c00209ebd840006080003d1f24608124080008310df88805c0d4ea0000c505b980006098a031000014800a8cb158002c3202900022080181302abc480d2066978002a0802ff5000f3c807808000c59b01cc809011b44c006e0d4fc80054c26ec00054080da51008038802e056e7400863fe77003a008009f73a89f083a403eea8004e0800b113b63fc804e20bd30000c0808cf300390880be080006b584f9480180800833b635d480720454c8002c080033501d050804c08028310017288020dcc058003a0540b4001e080181d00271880501039a8000c080125f00dcf0803408082b5000e58800208001b706b30c807c04311c0032124c580040,
  0x8018c7002e748006080b7ef001320801a0e101401980a89a400100800fe9000f9c801e080090503a8608068a6877000069d2f34001008016d301683c805a080587300447080a808011590164a0801e081ebed000c24800e0cf868001008215590004f8802c080950900025080d20800cf1001dcc80100800ce310323c802a08482a700007880180800dc9001368808a08014b1284c94805a01f080006620ae4c04560806b59002568815c5b5cf000200848a910001308010914010008a0a25d7500000c801a023738008209f21c0026143308002a080142f00f784808a0d16b001d203e55c004a080037300d508804205bb2c0004081ace100051c8008080064723f7bc80281000043bc58cc809e092103700001080041a3e38005c02b8100006080074f6906a4803408000c102327480b4027a4400a8080064d01b954807a149e1000e80807f630004e0804408080db002f38807e,
  0xa924cc0036080100312d2b88016080037305b374806e08eb70004e0c2ef4d000004807c08000e9017e14803e08001a30a6a60843e80e10c008208000e57b336081d079e34000100803cf70050a0800c07ed68001233b544000808f9ce300001c803611a868003a08532c005a0729c00020051500000a0802f110009e480060975600020226be000480211f0000a080509f00f7148056090cfc700001080de0805ebb00701c80ee1b6fd8076e080464500102c806214b118000c080795d006400808204f43400207f471c000c08053f50022848060684e4400660807a5f000d18801c080220f00096080440800f530011d8800a101664006e09ca7fd000008804208001b185eb14800451915c0020083659b00071c800a2d74b800aa08085db00cd64810e0768680004080d91b000330804e08037c9004bcc814c5b3474063c01e4c4001c,
  0x8005cf018fe48032c23e3000ea081845100073c802e030d80000e38718404a202136000724a127c009208002bd00f908803ac2a6e40020362494002e4da468009e08016750011cc80640a518c001a080146f3766f0803089a550002e0806401000d2c80060804ea100cdf8802c07d89000ba86bd54023a08017bf030e7880a808019b5000ce8801002f988001e42015c003e1a86a0003a07662c0002022cb80028080595d013c6880540802d9d003bd0804a08038e1005c14808e0801ec10a668080728fa2c400b4cab9cc03c80f845c00a00a3ca4001e080160f00b5c8800625538400f208000ef0800293024dd9001204da64009a0214e0001216e57c00480840cbb0000848026080024101d1a08288025d90000408005b308006df0027190008a164b80052080069d0545dc801a02ce600010080258d001140806e,
  0x3c894001430a1e4003c44e69c004008dc5400440803c65022e3480cc0651ac002809dfd400420800a9701c18880c0080017513e64880920804f2d00135480ba08011a1011f20835a0315bc02460802eb103c4a0809c0800bdd014cf881b603bc8c009c02248c002208003fb00a440802a0800ec323f9c48018030414002c080253d060a6c8004263f340014080276b0070348010080006b1df0ac801e0645a80048191658001817bed8006c080138100fcc0803e01d2ac00a6047fb8028e08006bb425fac823ac558a800120507fc00080801b55035d0480160802773039168801a08003e501725480040a3cbc001e08a208300009080260b692c02da08000e3035bb0803e0802f2909b56c80c486be5400ba090aabb000018806c1ac640006e3d2d1c000a88d7f000740800c6100134880361da8cc00120809c65002c388022,
  0x8001d373baac832806f47401ac2b07b400720800709002870801201cce4002a08009a92303a8801208449f90000a4801c0800d3d0ba32480122432e8004a18bd4c00ca08138eb002a9080620316fc02ec07b4bc00360801ac90096488018c755e800925fcd9400249599bc00e8080051704dd54800208068b1000da8800acff3cc003608003f108006b900535900c80807c19000838801008005d5025188803202034400180806e8100122c84801e4f9c001208018f50117d0807c08004c108006ad00379900420e3664003808177dd00059c80400800b1506af1480061c9428004a489b8c00360547a8003a0815a4b00111c801806e5ec0036037a58000e086c7f300002c800a98917800124c0e3c045608013f3109fc8802a0803b5302109c803813e88c000c08001f308003cb01aaa50048c08fa4000a08001d300b7d8806c0800067033090800cd4df480006,
  0x80496900063080f60802acd002d9c802a080004916fe9080b608002f9080062f004b5d007e0816739001378808408000c7a0dc0080e808021d70f0450839e02b88c003c0c9d6c00340800d872510ac804e08007ed003858800e2fefb4009442543c007808001613ebaac802008029ab002834800c7a9bac0036084980002802d03000500800065049fd081cc0802cb300c4f8816a0801f6700251c804612b268002c080010d06fec0804c08057d1020d7880cc0802209000db0800808000bf016400801615f984008c2136dc00240800517002e7c80dc1a92440020080052f00a624803a0800751009df88044080046900ff80802a02eedc000a02e7e8004a3337fc00100801bd90265d480860804819000b48805808032f3000498801a0fd40c0028027aa4002c0804b0d0117bc810c0800d1f0491c48140732454007018602400c608014590ad4a8803608017230017dc807e08012b91a0d6080c2,
  0x800527003004800ace72400006080166d03fa5c801e06a158008401c41000480237600062081d4e900109c809408007cf0f1914806601dc58020a971ba400260833de5000248807020aa680014869a400028132390009e080224f000a94811a084bef300020082684d3eb000a805ade001aa100ee401f2027a08000627e1cc0002333268003c0801e8f0c92208028080099b3009308002378d6c00240800bdd02abe4805407fafc00480d8fac00280800f171ba37480060829b190002d080260a24e4000c0d1f9c0022080009d0800223085de900c245de4c0066049d18009008f337100005882020935aff00000c80b00971d2700001c800608014e70446388034080019163840081f40805a95024418825852eda80006085394700007c801e9b94e00010021f00003c0909aef00004880420807b2b01548c801207faa00018,
  0x800db70491a08056139474005462f39c001615ab60001408000a7080014b017f19001e1f7efc00960801c730013d08060080b80f00325081d819cb60002a215934003205c8a80024080217d053de08054085b339000128808297e054002408000d3051fcc812c0b23a4011a080022d0071a080a255262403ba08000b314869880380493d8003c22c1c00018080b65f0005b0800c08050fb001018801e080089b027f4c801e08001330a8e8080900806e2901eee08028565e30000608b924300003c8050080071302004480e808029c300059481a0080115901d2648022080481d0045f0802a0c135c00560802141057fd0806408011d10056b8808647a1b4002e795ea000a408021af0229a8803a51168c0044082b9a900008c815c72d14403540d726c00ac080115f110334801a1a8fd00052080c8e700684c80c6c8d1800006080119b001074803230e4b0001e,
  0x36542c004c7a802c001a08281cb000098801808028810b7568802e0805f270189248008285664000a23a198000c08004fd15a290803208055fd00442c8028084af570000e4804a981328001e5ac4ac000c85c6f4009a08027c1001ce0804a56e9dc01ae0800617012210807e03dbfc04040804c5700046c82ce136050004a0800151010f24801808024f500272c80040800b9300e55c802008024cd01051c801850fad4001065b4dc001a01cfc000f04c3e20001e08001010217dc801808024f7098f0c8060021c14001e08709c9000118801c0800e170024c0800c113898002a08003cb004134800c13c53c00a8080e90300309c800208b6eb5000068801c04dcd0002a08015f700975c8152639e18002a08001c90f1cb4820812039c00261dade8002408013870037c080340800aa9013a888048080668b0042788050bd9bf8000a08001cd00f15c805a,
  0x18fa2c000c0800371864f8480c608001a3080041900bef9003e07f904005807ee04016263898800de0800acf02cfac830608024cb02ef5080a402ca580076080138709f90c806802689c013c080227f000dd480020e61b0003c0634180012291ecc000c08002f500f304807e072b20001008004b1029ac0807e059b8c000e0817905000658803c100006b27b770801008034a50892b08020aa4cb000120c8654008401cb14010e08364e5000308802a0802ac502e9cc808208000b51106d0803c01fbd800a40a2f1000ba08000ad0a700c804c080033518d7c48054100008302daa482de393580055c08003370073c8803608ace7d00005480180800955676914809c117e4c00b00c2d940070080044f2cea94807e080a3a900169880180800b23039888801a0805d0b00502c8022080189b08b59080140b9c4800160946ee700000c801808039bf001d64800208061c900048880a2,
  0x5076dc000a0800f5921c048803c256590002409bbe810000188024080037101ab20802c3c821800a207484c00120907ce9000020806007426000ee0809da9000dbc81a0a1627c0036080909d0003888006080725500046c80a60800233308ac080600800683130b00800208021b501475c80ac01f16401fa0800b1531759084800803367020570802a0bf804001c08006a3040e3c800808092a100404c802220919000120810a6f00039c8020080312d02263480240a0cee700001480be0805293005d4880148b9e800022023034001a5c1ae8003408001cd66cd20801e0812b6b002cf4815e08001af1b2c78801c0804dcf000690804a08ddb5100003480a8518a3400a80807825001f54804e0803871000b208066caabfc00a21dcfb00012336bd4000427b394006208064850003a0800a1f194c007a080fdeb0004b8804e24ee840006080076103851080340336a8004e,
  0x800419006720802048a8200046256cbc00a2080098f007dd0800882fb80001608007bb1bcfb480383bc144001c0228fc002005fb7c003c03af840022298ef0001a5a7364012c7e8ccc0018becc54006a0802beb0032a080440aefaf3000008835eba9a8c004e082b2a900024081380803307003ed08188080af13003bc081141297e8008207230c007a05df200046080affd008e44811613d248004c08047dd0011708008080034700f7408070083f433000060816e0824b9f000924801208165b5000120800e053464003010462c001601a688000608039bb00327c800215f2480030087f9800700703c8000e0805ae502f4ec8198062a94026a080007108001f304959901da0800815041b8480400800c2f008b4480424723b00078080039720dde0807e08002ef013d1c801e080004309e59880208a0788013c285150013a,
  0x4d988000200854f55000040801801d530000c080118d000d48803a0ccc3c004a2082b0002422af78005a0800cc700da24806a01a8e00026c359a4000a04c44000bc08053630013888262080083f07dc9484ee082fa31000178801e043034003a08002234f8288808c05a0a000120958ac000ab4e928000c0dd130001235b05c001a1b95a8001e9f1eac009408018c701f6748110100008904a9b4801e08032cb001c28801c08002cf00aa40808a995c64000e02bc90002808025ab0126c080c81077b0004c50ed58006608000df010254807808017f300596480200800cfb346064803608148d3000a3082bc0802d890ab34880ec08446001e40800337044d7883b00800e9b27e158803008001fd357d48802808055e7002aa8800c37887000120800c11003e1c80125f4618001a085c9c0010098814002a08026c300cf008030,
  0x8028c109a62080260801fe705b0948006080079f049e9880ba11db14057608057af0016b8804c080935500f510802a0804135000fb48030919b84001e08002870260a080380498b0003a08011a101722c800c13407c002408004494168ec809e9f2f20008210074c004a08014750058b8802a0808f83001d14823a01ad4000764dc0dc000c01f0bc00140b7dfa5000004801c96f114000c080118334863c80540800a61007674806609f150000802cb4000480802531037a50807c093bdc300001880747b467000640800b6f001f68829c05725000280801981084d808072080010102e14c80140627d400160802dd304f728806808016d3056a88800a08173a700206481e001e1bc030611c74800560807be9004bec8028080022303e034801e08041bd000c60800605792400800800bcb001574806c0c4d9c005424277c0018080c091000164804c0812d610028d480c6,
  0x800049051e28808a0800e870d0e548002553750000c0800c610037b8805a0892b310000a480e43a6c040102080cf610066c8803c1a2460000425eee8005c0af9a0006408164ed00193880860c0b3c0214080143315a5cc8078080017b0800281013e8503e00a58cc006002ceb40046080934300073880720840b4006e080bd9d0029c8803a0800bfb020a6c8008879c1400100801fa5000aa480600800ce500990c8008310d2c001619ce18003e16184c001608001cf01aca080901056c0006601bd8c006e08006d341c008800c082666b000080800a0260c4001201afb800660800161080021d0174fd00240537240020057f44005a08049e5000640803a08023b109927c80ae08002a5019e3080bc179be8000a0803437001824812205aaa0008e32bb540014081906300011c80423231c80028053ce8003802b9e800b434a1500028,
  0x8086630009e8804808059d10008f8801e085698f00004c801e053960001008079cd005a008284169bc804746e7910004e0e8f3c001c0800d8d1e8e4480260a73300028034fe0005a823be4002acc95e800261e965c001602e0e0003208012df00152c803613c010002802f400001808203cf000210801e0801a2305b344802a1c7640001208103e5002cac8048080bf330071ac800c0800445450b04802a0801b6b0ffea0801808034bb0156f0802c07d85800480800115018d18801c02313000d2080003b16055480620801ae3047e7880340800067024600801a047dac004c024abc05d0080454100041480307ae464004a080022301a120806ad4556c003c0800b15023fdc803c080006b08000c7205d65003208f228001208b471f00002c801e06c748003416e450006257b774001001c8e4001a0800b93021b38802208004e1013f8c8006,
  0xc9b0a800460cd62c00ae080060d0330008042216984002a080025f024a38802009c14b9000008801c08037ab0195308050157c10000c08002d7006e08802827bfe8009e08007ed0362ec800a112158001408005ad004af080603306b000640815cf1000a98805495fa0000240812eed002c2880060801d7500bd84801eca78b0013212d82403860806dc30080008088080af2b0007b0812e034bd4001e0f4df8005e02034c002c083a74001e265dc80042087747d00005c8286080008b08004cd045859006c08005d18af5a0809c148e18003c08003730076b080182937c000060801e7104c77c801e089acaf00001880380db9e800660805fc50085f48016080a289003b708008081ae67000100805208005990081fc8006088f0bd0000f0805008551f500005080480351a0001c08045a300034880b6080079f404cd4808847e14c000607c0e000c802497001d4,
  0x387630002008032ed06d1f080460801b4700d9bc801e130b78002658dad40010ade10400120803857029ad8800c0804c99006a20808a21c00c00c607a94000bc0c73b8002208009c70038dc806c08048a1000fb4808c0836f5f000154801601e8b800080818b29000118803c0801619090920803008009710029008034080013908006b9017d1903e6080263503388c82f408003fb00d144806a0800239011850800c01c008008c36ce600048498830007e05a0dc000a080208900b7c08018855c30001ed1817c0012080cb630003308042080025108006cd00c93d008608007610061a0801c01d448009608003353121448026bd8a50010e080110b003434804008005ab01e114804208004a901c7d08036082b29d0000e48006152b680056b9249c003004ff3403040800da3403b9c82540802b31051964807c0803cd1009b7c800e0bf9d8002817d198008c08021d70189e082dc,
  0x800b2300bdc4821a0389b8000608004a312939c854225e2480004081f7870000c0806c0800be1007188808c08347000660b1f7c00185f98fc003404ab8c00840803fad031374804e08008dd0028c88054080032900702080500801ff3066b808006082c6830009748076251118000e047884002808ebe0d00002480120800313006108807ac8bb4c002407c214000a080059f005058803c023b50009208000a708000b501a4ad001e7bb4500006080115f0cfd3c80460801aa70243d88014117a100070080031d08005cb00dad100080810d63000320801208053e901d324842056bc9404ec0b668c0040bb512c00020280a00054088a00d000068802419f7300058080e129000540800c6c0e58004808008c3024ca8801208000d308000e504be4d003e0809ce900080880126113a4005a1fac2000400803605036a20801e08174ef001524804208002233ae4e0809809e2d00010,
  0x805597004ba8803c11c25001140803fe9017ef880300802a970113b880200805f63004cb8809a054e6400aa081c529000b00806a08007550d86e480a263f8e801e608027a70026f4827601f890004a02634400300800af103f41c8004090b1c001e08001df05eae880680800503010bb88066c1e97c001c08007e101043480fe401128000c080501b001030807602e65c0012080002f0f1e008054311ad800c88aa628018c08003b900b3b08190080001d07daf080141f8b780030083689500036880220804dfb00348c805008d073b000034801e13b038045607a5cc00062c85b000161c7eec004e0800c9100be08803608350830007ec800291ffe8001002c178006289be2c00422fda1000ea100fdc003408007130aa6f480120810e89004a70800c080b449000f78804808053ff00e418805a080a3c700938480da080006b026a20803c08005574e3248810e,
  0x80017f907890800c02b638005008003d11eb2e8800c1531c0006c06cc28010c080079d100b90806e08d314b00001c80dc0800ddb3751bc800208229c1001478808a07fc0c00169aff3800500803d0d002648809088bd88033a080013706f234823c080345702863c804e01d290001808003350071808028182910005427676800b60803e81027934806479548c003e08001cd080025f0155f9007008067ab00181880120822979000084802a080022d080038f029e81004a080963b0014bc802408007ed0def7c800a3ccff000780805aef0004e080c6080006104395c80da0800d2b018e20816c080006108002dd176d79008c0807c8100aa30800608004193d75fc804607d2f800120800265c4f31481fa0800139026bc0819e386b6c0174073a14000a0801979002b98805c08006530c21b081b03c53b000e4080164503b708802e08014593503ac800208001c901e4d8800c080015d080023301fab1000a2ba54400060803e0f002d908024,
  0xd302c005a0800f47009c90803293cbb4008403c98c00340420e40012080afa30002e8805a14448c005c0f77e40064035454004a2ea5d0009611e78c004c08a014700009c81040812c0100245c8262042f000030082d1b1000ae0802a08107290037448012c7174800140cfa0001ea01ffec047008018eb002e64801e103910002852a340001a0f755c002e145230000c05e84800020390d40006353158001e0801b410048bc80220827e230002888038295b0800340868f570001b0802448d188007806f43801040fd630019e0f5fbc006c08a8a4001c0803f790005ac8036080061f016ed88006080745d0172d4802a08002ab141888803208021c100c79c8102713ab005d40800eed0551b8807209f6e4001a04781000340800a57001e188038028838002e0801df90017f48036,
  0xc25ee0006a080028d91dd0c800ed631f000163d0cbc002408e74c002c080735b007fdc80c60eed3800580801b25017b3881200817add0000a880180bf328007871f8f8003003e9b8006c0800191030db080060978fe700000c804407e26c00760800083444210817608008f503472c82a4080258100128480b4080232902b2b4800e05ba480114080ce150005f080be3135e4007a08001fd21c340801008003350874e0801e6319d4002408009ad001cec80080800989008054804608006072df600806208023ef116c8c805a08000e502dc58808e38190c003c08259910000848042080060d5a2d90801401a648002a080228500c1ac834c32244c0086343cf000180801931009760800aa1526c00320800869003f88805208008e92ada4c83ce08053870351c8811a080015b080048b01a50500481d2654000aa9f8f000300294f00012080118300f054807a471508000a,
  0xbb6f800500801471008428801c0f2c10007a7f80940064166fbc005a0800713034b008048080eb07003810801a0811cdb00051480340822a1d00009c80c8080741b000afc8160080092f001a64801e08022870f5f888042250bfc00a827ba2401e2080707900c67082dc0800f25059f4881cc05f8e00006029a0c0066c138d8004a08001bbbbcd5c80281800b4001a08015170703f080ea08046df00068c814a0801a6b001588801e081325b00046c801cd67ba40030080e339006fcc804a08129dd000160801c08000b5047d4880123b20a40026080050b0044c880280804553028ba88006081427f00075c800608000670e03d080200799d0002e45956400201bfc4c00940800dcd153c248006080033b0253808024087495300007880d20806e95002ae480e603e1e8026ab1da0c041a1f334000360800829001ba480160d31e800145000002b5f354c00408000c7015498802c,
  0x801e0b0033ec8076080349d0198c0800c08000e90846a8802a08709c00060408a8006eb570d40028080e6b7001e3c804a05fe78001c5402d000080ad0c000300972f3f000020800a080016700dcbc803208078070076a8809a0805c6f00356480260237f8008a0800af100c25c8004122d3c00bc1677a4002a029c00001e0209b40136080004f080007f0e3ad9002684380c0046080a9d9000780807ab253dc01387d122c01c229f2d8056a0563ec0022763c80000e7b4834000a0800a4901e990802a080112704671c808a055f6800368c32d4004e080404300f1e080024d13dc0016080005308004c7049bf1000e08005bf002ac480b808010b103c2c4806608021590075d880182d85f8002c5ad270001634d4e400ae0808861000a08801826c088001e96ee74002405370c0020080009782feec805408005f30445dc80b2,
  0x1030d401aa08011150191e8803c5897400002042b6c002201c6f8002c080008308002ab047661001e08019490bcf74803608114890003088012a89ecc003a996ea0007a1d66a4003c294d3400169e3b980014d1582001c00800cb303b6a0821c08002dd24ad8880e60a58d40202c39dc8015e0801b2f0018648154909f3c00c20394700054cae308002a0800821c1015c802408032d102966c804e081cde90004708052034ecc002608228290002e0801099954000180800bcb010cb0810e0727440006080102b001488801808006cd0dd59880180827b290001c8801e08001f301e4a4801a50e298003c0803d7900fd608072081522d00362c802a250a6800180800445a3350880060616240076080014b0abb4080de63075c03780801b23171f6c842674053800261d9b6c00460585300032080060717d40c802a01c6a800c6,
  0x85f7fb0000fc80920342b00096277b4401180800dbd001a04802c08e08400dc02784c0050dce2b4000408002ab02ca54804884fef4001205f5980038080561500036880960800b7b0b59048024080044f0460b4825202e6c002920800755002a2481e001c224003208065ad001ca8801e08001a301f1d48010076404002cae854c0070b9040c01da080abbb000210806808033fd005c60810c080026508004a300b839001e58ad54008c08006fb07b37c80120b92900016080011b080031d044bed00662d52c8006e1fcab4002809702ed00000c80026bd6e8001807d1f80042080f86500604c806a0800053080010d197b21016a029e5400122159a800be080088328f08c80840924cc01c4080b4e50004dc80220802983007b18800220739400960829147000938801c5da8300006080139f092c948056080176300ae3880fa081169f00012c825ac577300082,
  0x8003710f591c8014c30acc0072080059f08007f70031d1011e08107530010d4806e246de800520802a2f00120c80aa080c10300014080c008000890228408550080f2bf00372081ce081b6af00174c80300b0d0c00300ae98400200800ffd0b3d4c802e029868000e080032b01457c80600800b51002d7c807e080029502b370806008012b5014ff0800408d204f000048801408008a504c8e0808a08260f300050c80760800061044520803296fd0c005a3619880034034860001a47e1e400ac080259f01674c804408004c11bd72c81007a373c00ba26338805e85fa9a800a8028a280044114c100034ddba5800a408002c501e200802ed2bcac00120e0280001a0800acf009494803c080146f000e44804007ff2c001a08009f543df20804e081004900046c802408cb64d00001c8028080022d01dd9c80320808cad000418800601cf64002223a1f8002c0819a00016,
  0x6eca540020d9139c0022c5bc380006080eea30054e4801404bb24002e087f7800363450b4013419e79c0012136a5002641f11380174080100f004180804630b91c00180802d430009fc801a51367000186a23a0002e080006d08005a70327850036080b54b0021d880780800e0901bf7880900800e1d05785880240800aab0624c0800c17cf280066081451f001044806e08000ad044a80806a036084016450281c046608007553045a8801808001675b6458806c2837700026083c2770000dc804608005110798d88044184c700004081405d0001f8803008021e90027d8805008005153fd9788052dc8d740084080982f00018c80b008002bd20afbc80dc080007f08000830785dd00200801105004504808a04f790001c080025900bcb880240800d5515c810800802680000a002d54000bc18cc9800460817b4f000ce4800283d1e8000c1d99200022,
  0x80457f015f308020157ed000160802615048744803e159e180088a574b800325f6cd40018080c7f9001bf4802808004c702d264801a217460005e028fd4001a0e92f000180800053080066502b10100068b7194001608004cd7f5d08802403d080009008005031189e0806c0244c8017c08003fd0124d082c8316200002a0801d6300285c80366d4f40006608000ad0800301018c55007808062210067d4803c692274005a049cc8000e033b5c00120800de5015d788024614c500052083358d00021c800cc5a924005a0815bb9001aa081700800059080072704b2810046a6737c006c8ae4e401bc080259d01725c815c8923bc003642a38000080817735000c50800c0804115027818804e0801e1300149c8048c9a21c00605a116c001201c8e80046080d181000e04801a161de8006c09e5f000dc08466670001c881a043ac78023e,
  0x80435700077880720b0084001c02fe2c0054081b08900063c802c080775f016f7c800c0806e750027ec803665aa28004008002bd28d5c880540801c190033f0805c080089f05d178802e0ca92c00085d575c008e080175d00cb7080c819f820005e04089c002c14c6b400dc0bcff4001a08006111986a0801c0253980008080c2b3003ef880960814aef0003d4806c9ea3ac03a203613001da0800557c9999482407deb7c0016a36290003220f5e4001c0800dc90317dc801e0800bdd03553880180800059030ac8800c080064174073080181fb96000840804bcb0381a8801e0805111001464800e0800e95107800806008004a3033a408016080064900c44480120800017080031d0a05f1000c08005a7005778803c0227a000420ab9fc0060120dbc0030080100f3a6644804e027f600050100008944728080cc1205a80114080003b0800095355841008202c66400c6,
  0x80026901a500800c37b65800120309c400460800985146c5880de08001fd15471c808c0627dc003008028510048d4800c0a6fcc0016080b1e5000840803008015c5001c2080121fec2400921fbe08001eda0fcc004c0824433000924803c1113cc01620801e130021788038080013705c5a8814e08009c7099b0485ae080f7bd0004a080cc0800b3f010688800c65ee70001c1cc368006216c8bc00040800e27058464804a080a6cd001cd880180c6f28001208006f101be54804009a44c00ae513468000609c09c00320a1bbd9000008804008000e5069468801806b02800380816c99000268804808012cd0a62988096020b0c00ac08057e50009e4808c080a18d0003dc801030714c005c04e99400ac0803ba70301d480a208006071950188014080a2d100187083e208004d500474c80480850df10000b483b6080041b1ddc108012081449100232480163d37400044,
  0xe6ea80010022008001a077e0c0172080082301b5d081580800ddb002660801eb0ab540058082295500089482ba080be6f00028083ae080204700af7c80b41158ac00104d86d400c0151b0c0026266770000c0800af101367880a002c5380026c323cc001655e600001201f05c0006080032b00fdb0801208003e5273fcc801408287f50002248010157fa4004871a69c002ac92280010e0853e4f00009c808408001c100f0fc803c080066502ddec800851e41c003a0802bfd003a20803208965c000c0802a6b02bce4800a039ff0006e080463d0397e48160045c9c001822c74c00480230dc008008185f90023fc83ba080068500590082684a5170000c08000ad080014b489c49001e0802e03012714804408f8da100001c80ca0802bbd0558c080681757b0003c0801a7d10ad28803a08021c10fb19c8006560238002c080dc390038608150,
  0x8005db05f730804e4132d4000c92aa2c001e080186700258080301b69600002080254f00dcb4805803e66400360802335015000803e0803d33000704804270a30000a808005ab03ae708010080158f0012308018080006d08000f1068d61009685e11400920815f23000c5080360801ddb03da74802a081348d0018108018080a7ed001060803a6379d40062023b18001cadb3b0002a08005810041dc81340800f7f00d2f4801608000a308001370a76e900440801ce10193408036a238cc0010080048b02eac4803808471c70000a4843805965400d812f67401022102e002d408045ef01bc48801403d430005a032b64003c0802c400109c92f40024089f7390000cc80ba0872a27000168803c080094f44d810806c082880d000be8807214a35400301d42dc00660804e1901e64880c6080d6ed0023dc80200803a27032a04802418000111a29cc8172085710000c080594d0028c88008,
  0x9ff3f3000018801e08016e501aa6c8014080af5d000644801c091c0cb000024805c0800a5703e2b48022db3f6000b61fe014001c0804963000324803227f3b800420319f4008a878600004c0407580104059de0064208003fd037924804612381000260809ebd007bec808208039cd005d00801e080085f01167c802008009ef0150a480840824305000acc8150a16b640036089d70002a08004e102d9a48022080d7d1000408801408004fd00f2f0800c08045af0011a8801e08006df44f1c4803c0adda4000a0804a7d001b30801208896d100009c80360800035080005908f641003008007370457e0800c08006c50151c88044080058f15a54080ee09a80c000c0707c4006c050c64006601c8180018080065b005598806c358260005a1de884008405ac8400c6080004708001994a2a5900840800067058d108554080518902e628805e0807159000d74807a080dea10021c8809008322c30001888034,
  0x854f0c001608000d306f00080862c804c001072a1340026723608003c08000e5343610802808002e3080033b00aec1001a0ff994003c31889c01180ba7a401b805a3440006080085305f0988012305b7c004897adf4004608005a708aa088018b03dd8002a64a2bc002008253630000f4806c1d2964005814cacc000e5462c00016919134000e0268d800600801025001fe88022089dfc900002480320511f0005e0826b7500006c8032588fb000280fd0e00092d594fc005e04e6c00014027f580016081dd6b0011648072080036d008ce88090b7bec80050066a18030a0800a7f002724800e906058001cb39be0008017bf6000400800b57007fe083ec08687670000b8803c0800f29001cd080180800071b350a08046080132d002424815c08009f70b250c8012cb48e8000e08020510582348052,
  0x64d1c00180800e2f02ea1c80c0080f5f900096c801408010a3005204811e081b13d000ca880080808a85014588804c02217000540812b11000408802a086b81300003c802a080aced00c960803c08008712b294880440281e000700669c0015e21f7c4004c12d164000c0801d3f0b3664809e0802e3704d3d880a674067c01e80e1cdc05340697dc000a100001f0800029288601002c042668000c029f9000a0695cd0000c080154901660880380811e5d0000e8800a08025e1011b2c803c0803a310016148014080016f020e0c800a08002a102a90080182e569000322d87bc00880abc54000ea2e4400042083cb2d0000bc8088080d1170007a4804a0800257062978c040026cb8007aaa55a401c813bc9400d608e0b57000048800631ab8c007808016b500102c80b4d2387c00ea1052d005cc478328000419f6b0001e0368340014,
  0x163ea400540e0d64006a1fa3b80006080064100465c8038083a96900026c804608007c92777708002080043f451d54801c1d05ec001808008690035c48018081b18d000e048048102804000c0e9004001aa079d80096657ff40082082809d000138808408001f7013920806e080055124bb848028080155f00173480780800493003174812e080141b02aab8800608001b700b60c8034080ace10096b480088b05f40022085aa000260800cc7007274802a084cd7b000340803a08000a3080046901c32d006e03133005f408083d7000d18801808007570ab1b8809a1826c40024080003b09d3bc80fc0800049d4dd5c80a41f9694009608006550411d080300805d19000470801c08007f71ca2c88032029b1c000c080d099000b84803a2cbcf80030080430701aad8800e0801237001a9c8094115bfc006206b20000420906f4009a08031ed000558803c0805461001f508084028758004e,
  0xa2e2c0052025e60001e080b2010048cc807488199c0028080109336a2e480ce080002f7feb50800408005990396d8804201ca64000e0a5cc8000673e5e400ee4e63c0003c66388800123b5344000c06321c003008030e50030fc8002b6340800063b6b3c00cc08003cb03784c80ba08e584100001080d60800d6976c3bc81340800b5100b1bc821408006b904e47481320837f8100045080600ab5700234080786d00a36880684b01e8002e0daa3c000e08025d900448080060801d9900101c813808002090167ec800c0800935150b3c800c4ff28c002e0801a210019c88020080b57900ab98802a08597490000a4803c08001c91208d4803008002950690ec8070159e94006802e78c00160800a3900249081400370f0014290d854001a0d74f80090075ab800e4080007f07d2d080ac0a31e80092080401b013ec4858c043a340014,
  0x8006fb0cfc7c801c0803275004ddc80560436d0000602cf44005a0817f00024080103d0017488040bb95a8023a0731c405220800419011af0800e080cb99000314801071a3e4001808008150bd60c803c75c1d4003831f1d4002208072cb000378808c807d4000240801d69003ec8801816f028002407de000006080026bddd4f4801c3d3e9c0002063008002208ca0c002c1cc5c40006081f5b500043080164a202c000808022b70024dc807e0806e030191d88126080060d0107ec803408001250112ec800e0801eef0082d88006083a07b000064803a0cb3e8001a027dac00120801d3500e270800c3fe5280042080068301a144806608004070055d881d408004fd0073a08058080020b01e1b080c80801bd7028ca085e201c3e400280996f7500000c80300e60c40060b6f82c001a08003b92376b8802e03519c00120da268007a,
  0xa1a8c0142a21188000e08022ed006afc8054256f4c00661f4398001cb71a70007e0d1fdc034208004ff28b3f0803e2e9924004e08010c946e658802e02e6a4004208002512be6488080083a4230001a88034368850004a01fcdc005e0833bed00036080740800c89003a28806a0806ae701d2a4802008044d7001634800c0801e25000b84803c,
]

theorem S0 : RSFrame.seg 52999637000000 52999637997266 0x410400000110500114000114100000414410014410104104000000110004010004104000504004001045510400441514550114454514501051554551154410514114510455555554414555505554514554515455555545555555454515404511555555555555515545514514550555555155415515554551554515554455555505555554551515515455554555451455515454515514511555555551455515554555555555555455514550551155454155514554555551554555515415555555514555555555445551555555555555555555555555555515555554555555551551555555555555555555555555555555154515555555555555515455555555555555555555551555555555515555555555555555555555555555555555555555555555551555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999636991808 0x0 D0 7616 = true := by decide +kernel

theorem F : RSFrame.finOK 52999637000000 52999638000000 52999637997266 0x410400000110500114000114100000414410014410104104000000110004010004104000504004001045510400441514550114454514501051554551154410514114510455555554414555505554514554515455555545555555454515404511555555555555515545514514550555555155415515554551554515554455555505555554551515515455554555451455515454515514511555555551455515554555555555555455514550551155454155514554555551554555515415555555514555555555445551555555555555555555555555555515555554555555551551555555555555555555555555555555154515555555555555515455555555555555555555551555555555515555555555555555555555555555555555555555555555551555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999637 * 1000000 ≤ n → n < 52999638 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999637000000 52999636991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999637 <= b) (hhi : b < 52999638) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999637 52999638 RSData.cov b hb hlo hhi
