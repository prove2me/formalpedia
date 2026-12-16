-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999906
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:14:03.178634+00:00
-- url     : https://prove2.me/submissions/dc33b0cd-3e69-4e25-ae2f-1a26f0327883

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999906. Every even n in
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
  0x807a150004e080180454b000242c8248009c0805c870188d0801202007c003202dcc803340800f5301878081beddd734000a080041bd620f080301323f0000c080006b026f28801a1361cc001e0436e8001601c074001208000b31d7e288002209a8c002a080bfcf002960801e080028d6328fc801008038dd00065480265e73680004080aa6b003f30801208ac2a700003c800209c63cf0000088010497238002a58cadc00c8081439f0008fc81d408422410001c48226628e30031a080e2d300010c81c2a7dae8000c08032ed004040800a2f61b4000608051a7003de08048a2de30000c080b63300b23880924a243c00460884403000078804408003a13b2c4080240807057002438801c59bec000060801b5504137c802a08008330023a0804e05cfac001808012df00b9f4808c02701c002808051f500ce34801a08143c30000f88066019eec155a,
  0x84456f000330801409cee6f00000880120808a5b001324801c5df09c00022b077800160821c2b0009cc80020384e8003a080042502db64801a1b2ad00064184b48001401de4000061bca0c008a31c8a0002a0800be10016cc80183984440006052c70003c08352800120d9cfc011e8915580086080868700658c802e080b567000270833e080157d2a3d248042a27a90000a08441ef0001ec801a082be6b0000c8802808001911c6c68801211742c003e0800da30a6838847e020b5c00841363ec002031cffc004e0efea8003008029a70056188030a90a68000c2fde60002208001610b4f9c804a08067cd00a9b8801657c2040050080031d005b54800c0f622c005a080013d08005290104b1001004cfb0004220fd84001201f4e800620899540300391ce40036080043f0c52a880828b5b7c002a,
  0x80193324886c800a0e6988003c0c99f00050086eaad000050800a08000ef019f8c8078396624019e0823fc50002108032080bab5000a9480042052e4002008022bd002a94803004627c0040058fa401d4080091d27f4d480f00304bc0096041190007808002cf1f22a08014080028d080033503a5e90066586f3400603b7ba4002402a76c00402b9e6c031a0800dc70013f0808408006b9004eb8806a023a3c00120802aeb000bd0803e085120f00010480540803c01013364804001bb4c00200805273035bc4800c0815f23002f14801632fa1800680800955429e08802e083ba9d0006b480440ffe54004e08016e5007828801e0cfea4001c080249b03243c807e080004908000970d735900ba081736b0005dc80da115e2000524765bc03ccc7f0d404080802197007f14805a080279b02cbe0800806dfd0000c0c8308003c03a4c000300802ccf010a208028,
  0x8010850013b480cc088cc8700004c800a116be00096082eefb0001d480060808153000228803808666590000288028b346d8005a08012bf06660c8014080b2b700062c804608000df2a1d40818008021c70006c081c80811d4f0000f08098080094915c28083040944b80014080031d025750804c053c2800540806f9b002f108012020964003e080e44700017080220b1e6400146c67b40006026438001e72c5fc00400801f1b0243e4803e080749b00104080588a50d00090080062f098af080f8080260b028000811237c77c00380800dab0933dc810202bf28019e080718700100c80d808019a300290c804204e568001008001c97f50a880120813ae3000b1c8002080146b01c7f0802809e16000e6080e5cf0004c4801c49494c004808009550124bc80300851a5b0000cc814008004fd18f02c81180800c610250a4806e09b7a0000c0cf4b8008408012d1005ec080d25a81d40030,
  0x8009a9018dac803408797e100018c800608803f3000078800c0235e00024090827b000048800608018d71177d4801a169d38007641a264007a08002cf006dd8817e0800df300224483ea0800dc70011b8813a0805c4d00070c80840d3ff401b608004690a2ac0804867bdd0000a972ffc000c080025f01cddc801a080359b05599080644a8f38002c08000590399d0800c2f41e8002408073bd0027b0805e081590700015c807408001bb080035901e71d00541ccbec003c7b700c003a10a868003005bd88001e080b21f00b3c480860810e8900077080880803a79009f60808408cdec100004881400703b8020843d35802004fba58014a080220300092c81300804285000984801401ecdc00280801f4b165c84800e4d6a40000a856ecc002008005cb058abc806a47af1800780800067696d38808a34986c000c08004456527dc809e2a91c0000c04247800ae,
  0x2eb0fc027201e7280028087e9c500004883a87901280074100000791780081c0752e80003c7e7248001e09d6a400320800653002338800a0804a7d000a74805608000ef016ac880364ddefc0010084759100008480ba08005150297488032089247100006480040815daf0021cc806e0cafa00006080fbb1000424802207455000c854ce8000308f7fe00024080328d08ebf8800a08016a9001a3480c0080043f45d0bc804408822af000034805a080148d1170f8801e080de7700019c80b801f074012c1e78cc0260080013300cf1c849608001258300288024080056502b2f0800243d024008204a50800140815c8f0001a0800a0817d2f0001ec80060807393012180800e0804a0300068c80100800b930059348032d24fa0009c080c509000c88810808003290a0cb88048080018d080021d0972e9001608084a9002b1480483fadc4006e2818900064081159d0001988068081de790002488036,
  0x8069e3012c0c80e40801da500189c818e080240500c3b08196080142100fa4481ac08006bb00a69480c00233e401f808482b1000464801e0801bf7000e8080720e79f4000c0800a21015cec801008001f305bc5c80120828ed10000c0808c080048b00563880a60349d400240829e150002948066860028003e0ae634000604b140004008148ff0000c0800e0300bc004609ce8800900800d0302971880200800167017c68801c08018a705358080a80800355325f5080c6144b1c00ea080003b1cbcf0843a05dfdc021008082810010fc801c080366d0605f4802a0800b1100d7d080145bdf9800100819ad5000108804a764fb400780800251733c94802a0772d0001c865f6800060d2f8400ba01f4b8002682163c004608013eb1a580080060803d0d0013d4800c08001af01a5a4802a04c69800380800b5104cb68802808008410442388072233b2c00260329d80016,
  0x8022390101d0801801f800001a0803ed7018e0c818a08068bd0118388134082650d000cb080460250ec00500211e4006a088bd4d000030800e080049d004c4c81a2080316d0011d08138080085906fa8081460803c650017b48066080dd0f000118804624b0940134080105116a76480ac7372ec0026080a0df003cd0800408045d9000d68801e21a0740006059f4000243ae31800bc080463d00068080122161b400040f87240014022324003601d8c000540803401017de88184080065b085e30815808018d90397a083840807e01004d48805e925c44003c0806ff1000abc808408004630067d4804e0800851c0ac8080780801c2d002190800e01c54400280805e1b004854802416df94002a2712a8001812fe2800a482b2300010080025908b3b080600800bfb008d90805c0c7868001e081427f0001b4802401e4dc0046027168001a081cf370000a480d0,
  0x54c8f4003601b3d8001a09538c000a21ec4000d87e933000fe0447c4019608022e1023c2881da080003b05c214801a08004cf027d0080040814f39000eb8800608130ff0000cc803c02c3c4008c100006b0eb22c800a0801bd7006f7880060802c7704653c803208000e3011828801e85cb2c006608003550cbb70807802d220006608046f901118c80ee072b88003c081e40000cd4ae280032964994004208316a900064080540801529003e18802eba1b0c00b6080823f000290817a0aabcc0226080013906bdf08012080014b08002d705d45d009606d44002a20bfbb4006016738c00360305b0003005a7d00016080e22d000a748006083233b00004880181516f800c008007512ed29880ea080144d00165c8060cdc4ac002c0802d4301f8f4804c080dbcb001074803c0800371009cfc804413096c00601f8764007808003fd0112e48052,
  0xc623040044031ccc003c080052900c92c80a00800e1d014f648012080014b083e8082ea0ba0bc006a08009f5021318800229263c006043a714006a061a40000e0818895000cdc81c8056d6400061714e8003408002651aade08038a90cd0000408001f728645880300801e0100b29880b65def9c008a03653800be0802b130378fc816854b42400aa08003ad3d79088036c174ac004208005a7004358800408219410001508042086164900012c8018554c940012080183b001de880120800b9b02f79c800e087ff27000038803c0bee2000c4081da070008e880ea0da43c015008003fd217c4481b00801d9512da3480c82170cc006608010730fc2a880ee080570500075c801401b64c001619d9e800440800cb50a02b08042138ff400061983a00012080007f047d94819808035bd02d35c828c082e1150007148030a55fdc00020807957004910802e,
  0x2c268002608020c5001bdc80a20803d0d006928815c0806607000890839c08005c901c8c8801008000d354f558803243c60c0028087f5fb00002480065137080018080baaf0018488018080f6cb0003a8803e1bcbcc001c2289840012c05ee0004e41ee6c02a00ce9dc009608001330182b880c63cda94000e09ed5000ba14e774004874a34c00700a8edc0008652bec0016034c50000808004d50166c0805408070a500026880180808aa3003aa880420a72dc00a8080276d06feec80460848b8000c0800e092cfc1080603a5570003608001390e3dcc806008bdc6500003c823c0fb41c004c114d2c00fe1268d800521adb7c000e0800ddb0c6c088078391dd8018c0baad000821eef940078c530c402520801ca5002ad8814a08017c9003aa4801a03947000183db220003c0febe80022,
  0x801c451239a0802a0802875000d948058080062b8979fc814a3a07280234080009d01e060801e13e6e400260800a6105ce4880823b2fec008a0954c0012608220f70006e4802608001c108003b90080390070080135d005838812008016f700298880140228e000122773240070080098f001944803e5a18e000c413db9800ea347c9400260815443001ac88048503878001e080681101121c801e0800d1f0f6170807e03af34007601b94801b80a47fc900000882ac0800c73002d808156080024108006f100721d004e08265b500018880640800119017eb0800803cbe000220801387379554819a33f9b80058080ec4d00019880420800bb7002c94802408000ad6fd8848072110268000208015970a22248064080468d002db4810e083d6d90005a080e0dcc720024c080afb70001d880a8114518001614d03c0024085b5df0001ec803c2b5d1400020800ffd001e288018080fa5b001d188010,
  0x807b8b00043880b64d3c84010e201d60024c08163f7000488801653bd04006c34b2dc001481f1b4000a080183707bf48800c08000e9080027709d9510044080011b16d6688030030a580010074958006e090acab000034801809925400340800fb30106448018372f3c001a159d70002840fec0007a078f7400280262740008080023302ce848040026a54025414b16c0564080bb9100094c803a0801471049fc8800c8ffd90000208007cf0160c480d009117c00180299ac0050080a62500a2ec8030118534001602d990001a080040708005d100b02d001c0800305005bd48084080025900f0b4804a0800223018de88022021384000e080eedf0005a88012062e6c003408018710048b4800608000f1090ed0806e085d18b000194803403d5cc0018080286103fcfc801e080013726cc408024554f880030070e78001e08002a50231fc803e,
  0x802047008c408170080069d5a38e08282080118d00a34c8010062d840066570b700012080188f0036b4800e080033b03713080060803a6700653c801608008f9004308801208005f300ad94800c5e941c00f06c951c002c08004270078ec8028b5aebc001e08006a33a966880422be684008a080017b00f660801e0a03f6300000c8006038718001e0823cd70002dc80360995d00006544524003208096fb002780805a028714000a080013d0b21b88024d7d1b0001409891800be5fe164001e080524b0123908054120858004e0927b40038bc7124008208010bb04edf880540ba21000480802a55004320806c3a75f8005a0628bc000c3ea6cc00720802a97006678802a077ed4000c0805deb0010d4800c03c114000e0800dab75d4f8808208000fb5ef314808408000c702010c80b60800a1f050e008424108d38000603fe3400a2,
  0x8044ad001a7083ba080a2d700203480060801ad5011eb0802006fa9000780855afb0000a080300815b47000f8080245c92d8002e01f11c00a40823fbf000644804c081056b0024cc820a088b7800665f64cc002c2a69d4002a24e2d0003c0803ebf057c88804e29e40c004208012bf001358804c08015410012c0825a1f402400240800c77244d1480cc0225d4010c08172e500021c8048551b74001a08005b31af230800a08003d703cd44800e06f92000640801f0d0059e8801a080399100c76c802a12223000220891c8b00006c800808055c9006ed480ca081621100181880ea0800815dba71c800608023c900e89880f8083b8c700021880600317a800ba098dec02d60801c3d08261880e4055c100022099155b00000c80120512e800b43409e000181c6050005055fe50001208095b70005bc80580802807002c4c8018081ccd5000ffc803c0817b99001ddc808a,
  0x193cac002a109e40001e080dc9900590c806a4609b000723894e403020269d800100803c8500313880a80214380018058d58003208000c508000fb0654a5003002e66c004601d9e800260800943033f74803c96dd0c002a08000c708001670cea4100300804e4f003b2080182b0b700010080028d080062f006cf1000e0809bb10009f480107e2f7c000e08042e300041880f60802da900091c801608000c1080010f013561003008ab8270000c0804243710c017008004490210bc80707f932c017608135000700f4830011c080836f0009f880940802051018ed0836e089d27100008c803c08002b31eff8c8096080120d12ed5080580800a7f0e5e608018080239501f170800c84d968002c14bd80002e08004bd00942c80ae16e858002c11e8d000840800833019448801e0879dcf000124802e08014e3200c10800e174d0c005e02d8b8003807d968001c03cf900060,
  0x80004f05ecec800604ef780006237954011a0801f0f0c6108808a080006d0816b480304870bc002a1f6350000c0a1cb8003c08090c5004260804e0801faf001be480180b1edc0092080661d004510805812e70001f82650b000982275600378124c9000ee0801327004bb4800208001df00cd90801c086cb8004495f1b0001008005032170b080120801ef700906c801a0258080072586ef4006408026f500066c80de0815e470007b08146619fcc00342331cc00382020f4002408003370088dc804e08197e100023880341949400068d364b00018080085f059e40802808164c3000150802a492cfc0072080094f00754880b6302e4c002a495dd80058072948000c2489d0001e5b49ac0024080042500a50c8108028a94043a0801c8d0021888012421714001c080018d0a7904800808004810037e48054,
  0x800eb900c86c800608004d5005648803c81f250004cce44f80062080005908004270e3c2d00060800c730039e880160805539000a8c804808001af03a044806e08000959f5ef080580800071065400804e0802ce100216c805608117370004e88030080074b02e348800c792bc00018341db0039a08010a3107b7483f008003d100555c8024082e28500006c804e080dac3000198801e080015d019a7c8002114f880078091bf8001e1fe7c4001e24fa3000060de9f4003408001f3497394801a0802c8100ae58801e0817df1000c6480181c03c4003c0858af900002c805818dd64000808240970000c480420804e5f0003a080420e24b40054082d6430000bc800608012df00368880220803335024f6c802402bee4013a063518013e233cec03d208004810417f881c251368c00de08009a9afdcf88006082943b0000a4801e0801a05042dc0804208059bd0004fc802808004cd541be4802c080052700d4548028,
  0x10acc400de080010d080032b02d0d9003c080854b00111083c83321e001b0483380002e0dbf9c001408004a3003fd480120801f970018b88004081f42f0001b08006022aac00200800ceb0229fc800409c2f400380800d4f0acf94803a09d668000c061f800018080f03500015080060800683065bbc806608007279a83a880c808014e30c8b7882640863fe50001a080061ec88c007c0800035080003d07a5ed000608000e9080084101149100442f4b480018080518f004478802820a528004449c78000580802d610018f08018062220006208011e7002594857a08010a50013f880300801d750240188008032828001e64180c001008188c3000c0c80c608005930083d0803008381b50000f0802646a00c0108676c240034080555b002a54807e080016706b0d0802a080004f5b5924801222fb7800500804f8001c08525af0002a0800e0c8504007008002a100602480ae083a5cd000678804a,
  0x854b51000064803c080d709000ba4801608017a5000c9080020804a6b01a59c800a0803491038358801e8fb1ac000e093fb7700002080840802dc507c0888084cf6d300058080047fa1b9e0800c080002b0f5c28805c08009ad22877081180801d1b1135e08152080115f199e7480b40800dc704df5c821c080b82700908c82dc08013810fe284801008028bd0007bc8012080263b000a208002087ab4001601bff00012080003b08002f904a75500a808032b3001f8c802a02c6280018bdd818003c080011908001b103fe41002c08972c7000068811809d038001e09671e300000c803e080015b011300802a91ab3c007ebe50d00004080148d0a18c88066080259d050f94806c0281ac000ca4d29400aa02c828015008019c7034c88800c08008150079a0800a0801ec1013464803c4f4244006008d1a91000084800e080c42d000f68807003f018001e080038f2b3fec80120800611131538801e0a446c01040604fc0028,
  0x4e7960000a08005e700aadc80a2064c680038110ee801061ca304001208001eb080033b00d1590042930f54001e080015b06769880f0080085d4beec8806e2b180c0540540e2401aa0c1e2800185a0128002a080035b0055dc802a2b53800076081470700029480140801db7063254802208008210078d880540800e27113e808014086de13000148800a08052bb01a97c80d221dce0003e05ad34001e37e7b8003401f980005021f7600012080b501009ca4805e08169cf00090080420709a400660bec5000080804283000460804602d6cc00b4385eb40126080000d1cd520803603beec063008004bd0bfd6c805a5ad2600038080015100c43080286a7460001a286d2c0018082b77700072480240800dd500e9ec800a080015d02c76080364e4c1400200800b65075cec8034082100d00017480b646be2000e40def380012,
  0x800097037500802c52e54800040800139341b2080c808021f500085080100801e4f0014d0801a042d24005e04bc00002c080079f012d2880ac0891a6b0000f081882fce4004d40b5b880022080008b080030506909d0084080fe27002064800627bdc0004e08000837b1fd48014108914001608204850000f0805492b938002408081af001c20804808069c1000bd0801208b10a70000b4808422065c00480800e21001f7481464481a800189dc6d8000476b090005c0800bb9002a088012080800b00e7c4809c1b6c340018135bec022215e46802d608003590399a480340f822c00300a04c4000c039a14003c080069d00ec948006d78c98007a0817ee100017c804ea099180100080419300d6988006023154001208007cfb5f278821e080314b0204f4801201e6580004080083f003db080847973e800260803ec500d834803a080217d0953588014,
  0x80a3ff006880805aad761400160800871004ce0804a58c27c003a456d680002080010f080016109634d007c0801cf318177c826c024bfc0132487de0001e54a58c000408023f302d41480500c8e0c003461d2440048086621100005480300810693001fa4800c08ebcc003e58297000580802db300d4a080ce080cde50006148006080909d006ad880b20579fc016e08002a11d3b38816a08000b501b65c8048080253d00eec480dc080011b0f086481340801c81001f0480b808e67400601500cc0008080025108a16480ea080127d0105a081000808eaf00fde080c0080068590d62081b804a29000120811fd10028fc8040109a94000c16a1e400740288d40030080443f004fdc802a08005ad004df880120ca6c09000004809a08001a302bbc080120800b5162de64803c040ca4004808080bd0014348206081092b00020881ba08c11e900009c802008002ab0080ec805a080015b06fb208010,
  0x1a9dc00c2084c16500007080300804dd7002b3082d0c5ea30001008004430410d080c2101734010c0801933008b7481c4a5db34004e0812afd000370805a1c83ec00cc08018b3005ecc809c07de24000404ce9c005a0a881000380808015007b20805a08fd303000014800a0610f8008c0b810000400805d0b013f808006080177b01638c80ae0f7a88001802ff280018186738001e08000df03ae248056046d9000520800ae53d8eac803c07aa6c004808039ef000fe480080801021004b6480b8080058f013d4c82303aafa400dc86ad2c000ec5f89000460897f1f00009c818c01e69c002602618000580800fef006f9080440800301008ff8802a09af7a3000014804002b4c4003809237400ee095544900001880c08a6858015e02d9ec009608636d100014080a245f01c000a0804f63000f48800249ce040072,
  0x801b65003034805e0800223013ef080f8080056515ecc0816e023df4016e333118018c080f5210005f08022a65ffc002408003fb05b55480540b268c000e367ca000881000017c609f0803008138010001b080380806a3d0056c0800a080041934c41c802c086a70500014c803a08005d11013a0802a05691c0006080094d798000800608001750c546c80320800509062630803a0818aff002514802a0825e850000a880420800a6725821c82d80e61440064083bf0f00020480061ee1c0008a080724300c5648002de24b800a008004d546990880905571780020080a82b00a7a882560908f402580801f990063e480060801b2500c2a0801a080dfd5006f7c805e2654100056080009508000f1056b6d002a08041bd017d108006080093500401c804201eda0003c080701f000f98800a08208210002348012080060d8475908006043d34004a0800779070a90801608004a384b7e4808c082338f000b84803009f26c001c,
  0x80013711e5908002080139f02d2148012080179f01b9b8800a08006a104e4bc800c04e8940012354eb8008c08013690415a08072023ac4001e897d000024080263b001838809a08009070702fc803608007eb0472088096069d8c007e0800b7b0989d080240800397006c4881b008333c5000048814601bb3c0010271fbc001401aadc001e0be2c800640800293009ed080ec08df30d00002881b6080503f003eb4831040e36c003836be7c0004054774001aaa102000ca081b9eb00111c8026080994100608080340885307000078801e0800061080011512e365001408174e500017c800a6433e0007a0dfc4c02500239dc009e08003fb0852b0801c0801d2301ccc8801e19887c004e0800827005ac0803208011470e34d4801808001072d6b5c802a099f88000a0632dc001a066710002a74937400060df330001697773c00729fc4e0001a,
  0x652740014484744000602aad00012075af400f454dfd4006208095b90075808022080103900150c80aa7fa21800ae02d20c013828931c00d064aa9c00aa09419800e80e017800323d958c001c08046c9001bfc80540454a4001e0652680008080010d08004bd015ce900180800c6125f1c880a8080016f13bb088118469f9800fc08000838984a081e608000e957489c8338172de40040437e8c00061b65b80024081a5970004b0800e0acd2c00060802ea50101a880a0080064daa8188804801d4a8001a7a5c34013c09328e300000c8008085f657000184801201e2a8001c04b900000c08095810003488044040a2000900803a03000bc080b2a216ec01b80800fb3551a0480cc4f825400240804f490028dc8052082a8390004688044033860007019008000486158d00080080467b0018d083a0,
  0x26e9280174538a0000180dec500018081e209001a20800a080063d045e7c80065c448000060802d1f03fc6c805009e06c0054080109d3899e48048080055d004664802a08031450018288058044c2800a80803b030131b8826601f2bc0184aad6240122080015d00b630800408002410264488012080010d028e548042304680001e0e859c004211f4c000560803481001acc80d6080142f133e4880320800595017c6c80f60a9628007c080022d0272a080aa1c2f4c0042080c3bf001bf8801608002510800293040dc500120800551005208801e08004e10558fc80187a2a640038198ebc003088beec00ae0804639002b6080660837d8f000754805e550f6803560838dc004c12a44c02dc08001eb0080ac813e0800095040fe08018080013308001cd051ab100023c686c002e0817afd002670800c08d4e51000018807808010c91daa08805a0813a5900018c8044089227300008c8004,
  0x8c3ac00984b704c020437a35400e208003e50055b080243cf9d8006608000ef0c52bc8048386a840144080102100c21c805a023c7000540232380056080069d00450482d4080570b00ec64800808007e1008b9c80280800239012d2c80087eec3c009a0434d000303c9ab000987a7ac00064023ec800080869da900020880304b36c800420801b3104c3e48030085915b00002c826461891c012a7e65e8003215c4cc003cacd04400280bb6bc0098042c7400040801ab10086ac809651b478002a066f6c00201102dc002a784c70001c0944bbf0000188044080031d1349308118080004f02ec20808408009f702aca8812e0807ebb00055c8042217d480016077f1c00020803acd034fe8802e080279d00ec04807a080760300da08805a08007370187b480600ca8a1b000004819c1778ac00b408015292fac9c821e,
  0x81572d001858804608000c104afdc801e0808021016380803c05770802cc03d31000a20c0e5c03180828ccd00013480280802e850433bc80ae0802b270b3550801e095091f00000c808608002a544dd48803a080da1500738c80b6039fe80034080f763004bc0801e05cf64006008031c3000a148014c80a64001e5a46a0000a0800251a6d4fc8098040784008808051b902241c8050080b34500025480220ff49800440812b570013608058081b883000150803e0800c6d028ba4803c032bcc003a080ced700013880240800fd3039240803202a1dc002808284d70007d4806208021490015f8816e4cbe44007008064c900155481ee02317003d208000b515c73481860800cf70026808010080083f0d46a0801a08a094f0000c480043d1604005408006c50327cc80440809e53006b6c80160801127012e28802a22ca94003807565c002a16e410002408000670e0eb8807c13ec300012,
  0x80321d046bcc80182dd374001211a588000cbc1a2000aaadb9cc0022080f1fd0002b880840800029080042d0d0201026698f654000a082c63500006080747a325800340800dc9008d30804808001cf0141c081d408000d308fbc88002080a4e1002b9c8012ab841000d80842c001bc080700f000c38801608010a5004e9c8012080655700dba880620801cf907a864803409003c007421ea7c00220802b7b034320800c0800c5b014778803c536610001808001330103e0805606256400822e9590009e091625b00002c810208004c13298d0826208001df091f14800e08001fd0554508018080098900f9a08052c0e07c003201f1f8003a44b9140018080102b0c0e948006080332b0009788038af044800c4bcacf00176077ef4001c07fe9c00de026490000805e540006a1d907c0020095d44004608005f351036080020809931002ee4802a,
  0x80142100c5408030081841300012080300800565018d80804408021dd00096880540827f250000708012080063d0067fc80340813d570016a480060800e2104aa18801a08087bb00c344802408024d900076c802808004c70076d480020547780012080d51f0008d480a83c23a40016ad22a8015818ce9800240801e3d0293b0802a08001af72bcec81aa0281380114080ac6100188080041c92180042080015d080026b00f3250186080397900652882040574e002240b582fb00000880522afd8c00320825e43000410802a080899b00049480303a6754003a080146f003ca88002082fdf7000604800402130c003601e5100020080352d01f81080b401b968006408018eb05b68081040806d5d000e38808a080adc3002aac802808003ad01f53c804808077a7000294825a08037f10004f0800c0800713073268804e040f8402d6080b26300493080dc01a41800c20801ce10007b4803008042b5026584804008031db00147c8024,
  0xc49e1400661c6e20003c02d39800280800c5f0015188002b1c764000cd0074401260802a7308e9308282033d4c00280804ad5008ebc800c0803491001e9c80660800623023e6880f608004d5047d9c809e08008bf3ee8d080f0041ef001140803eb9000718802208402f5000234800e01bf38002408034bb06e120804c08024cd00097880420a4934001808009430043d48006080035f00b74880b43c096000260814c8d001abc809a464220000691e06c0090088eacf00009c808a141ea000140827d6d0002a8803c08000713091c0802a17e37c0058638cc400140806cfd005ec48078080103f12cdfc80340b3ff4006c15e51400540800cbb29c04c85e4089455f00002c806a0800cb93a2ba0801e02d9e4005405b1ac00ba4c34b800fc080015d026610803c08008a500b29880500894759000028803c080041bb992408012287a4c000c08c06f10000148022,
  0x80065b0026488066117d3c00240802849000584801e054968000c080099b393dc080f00800517076660805a080134301d18c801254de58004c01be700050081344700071085fe08005c90048b4802a080276d000780803c1a1af8003008003f1018018803202a3040022080026b01b000801a0803b59002f24805a2995a801780800139213ac880500801337000f88800615cebc003408041150062048104080011508dcbc809c080067902dfac80049b6c7c0062080001d2a09b880160823da9000fe4801ec0ee20002a080035900de5480603807840026080664d0004c080662baf5c00643c0a8c001208004ff064a5880020608240022585cc00042080015b06444c802a03e838009e080d8fb0001f4801608007e1006f0080420805071000a2c802a04e8b800a8083256f0001f8804808000d3011aa8808c10081002aa2570640012080009508002a1026779000c0801c5515b520801a,
  0x3e79e002f8080004f4bcff0817001bf7000423a0654000a85b0a800500801c4b00e108800c080047f098f8080480d883000769265bc00d215996000020f9a7c002e16e000000608006fd008de4805408026cb006aec80380802d9d00065c8006081d471000410801e083d99f000424801e08003350854f8800a03e88c000c61dcac002a0806f0d01da7880800809da900be58824a09ec0402b8080006d30ad1cc018080b50d004f5c807a080193301d150809608042290011bc816613708801380801fb5162498806c08003f5012510802a95b1f4004a043b5800181097c8003c0800dff3288a080220802a9d08ebe480b607f310004201b134004808001e7a1bff4803c068354003a0636f0000c080090504573880141932b00016080109106636c800e08014bd003e7880060800f4f003f948018737b1c005412fe54003c1f18240012,
  0x3a4120001608001e7009684800c10922400720800c89029d4880068cd54c000e08009350310d0801605c10c000c080a63d00054c803c0f5ae4003207c630004203ac9c0054630a6400160801e8900e688808c32f680004208002f5099a348012706fb800221dfc1c001e08cb98300001880d881ceb802540840af5000200801ec819ac0088089217f00003c801801e7d401b689b8d804200a6698000c0800a8500b7c0808005a3400016080158f000bf4803e080025f1426a880120b94c4002a0946ff5000020803013d6c000360f0dcc002208003b9008fd0800c1a434800260801cb501867c80060805d6500b4e0808208002b30065dc800808039dd00476c800608001f7244400805408849800121b3e9c00300670540028080009508000ef180b4d002024325400ca0a7bb000380802abb000bc0806a28f3bc00e6,
  0x71117c001c82af3400020808f45003d78804c0802e250100e08012080017f06189c80500a702c0016080016108001751ea23100620800445004ab4803608019ed003c40806a08089cf002dcc80ce64247000540808f230007b88072080036d050bb480fa04d3d0014c0cc2480040aff27800200b3678008208002a13e45f481da0803dc103ef408216080009708000a30341c500180801c2701482c8012056f4000200899481000100803a0ac404006204c7a800ae080fc9b001ffc803a08002d717d3d880f08ba718000c08000531ae800802008043f9001c40801c08011a50927a880322120ec00b40bbd9c004808aadc00780802e5b06ca6c804c08056170021fc8062080006d07d3e08084dbc38800be0800259080036d01f55503f20800199080022d00c5f900300edae8005208003e503887480480800cb5012c9c806c0806dcf0006cc804482c28c0042080049300790080c608006fb003db480660800cf745e8488024,
  0x80041b846d80800e080e4b500331c80343d506c0026090d90005a3a12c4001e31564000064df0a400062a18e80042080098913c324803a083ec63000570801a9a525c002e0803215009f6080140800fe900269881840800a1325c3b08158460c4000a802927000d019ee100056b4e96c0072749ec000189cfd70005202a87c0080080da5900049480300265fc01cc0800071080024106c1ed01b602d6d80006063384000e09a3a00004426e58004801a628006e0804e1700214480b208196370000d8805a769374005c080b14d002af480d808001af031bdc829471fe6c0130282c84001e0801279010d588036084924002c080ce99000574801ed2a40800120801c4f01340c80540814f39002c0c804023ee3c00a408018d100163480120800185077330806c104b58005a068d2c00d60800e4b32dfa88002,
  0x8605ed000030801ecfbc1c000c08003fb0c43bc802603b9500042080145900129480160805f5d0010e080500d4300005a08000ef02392480e8087d2c067a0309f8002a6866bc0070080006108fba480062e7b38003c01e870007a08007eb02591c801c080107b067c148002303ce0000a02652c006c1c59e40020085822900005c801208007cd06e9b080580d13a00036080457d000d8c807a06a940003608013ed2a11e480167b1f38004802fce800200808131004fe880420ca10c00460aa7a8003208016390286f480040ea15c0026080008b08002ef01d8f100a060ee5000121ae6a400661ae02006cc08009eb10a4188044080045d031240801602589c00240802ce300077480d207f398000208080cb000424801865f3cc009067470400540802905037b1c806a029cb8006631b6cc00440b73140082,
  0x2f268006c0800eb15c76f0800e516284003a081dea50000c0805c1e758800042b5000000602a354004a08107db005360801008005d50159c08074052dc8001253cecc007c717d14005006e0d4006cdbb8fc003408008cb003f6c8290080ba41000ae482f4cd8c5c00a60800977001c988020098cc8001601bf3c003808001a50795f48034080129702b314808408237f700006c800e0b30e0008e083bc2d00003c801865d534000e2594d8001e08006fb462b3c80600801319118ad480420800851002b48805e080353301a67c806c0810f070001ec8066080260503148880624e8884003c43a97403760a5c9001805a5c10022e0803fd302d5dc80fe025d98001808012b50075b88064080294700432080180800067059550805a08040210194dc801a0408c80018274eb800b2080667d00a08c800e084610b0000b8807e0464740016,
  0x1da600078080006b0964b0c0267ddf1c003c08007e1008ce4801608002950223808018080031320a750800e2922bc002208c2ef300003080b0080084100d270807c1036380012194e5c004e0804e53010c38811c080152905c9608304080228700b538801808010790ea618804a081245b0003ec802841a63c000c01d6c4000e08054530008b0808e03af5c001e1135c8002a080a62500dd4c802a08008290050d0802671188400460840f450002b8800c4b19e0001832b1100018081f675000900800c080056532d4c8806e080013908001850110850028080e4f50002ac801216828800980801c2d0234c880cc0690b001263334dc00a8080031d008ffc81860800827008ea8830453a8a0002a8a5ff400125e47d800129ccd2c000c0734dc00061c19a000060c16a4001e080068301a328808c0805d1900b800807608002092ac0548122080002b1771308154,
  0x520cc001c080150b002724808006f9ac000c4d095400161e3ca80030a617d80066a1613c0014080b0cf0036d48006080026b080038b015549004634953c002a1c8d38001408004eb01dd80805402b2e8000609997a1000014801e080022d966310801c08000c70f55f8803e080be93000b5480283943ec000e0800c2f09a2b0802863ada00054080199704ff0882d608004254df0c4802c5ebd240010080100f002304801a08000a70f65e0802a08015b500739c8042049a180016088810900003c807a080119b1bcde8802ede252c003e023a50004e38314c004208029650011f0800606901400822003a0004a0b7f6400180801709000e8480701201ec005008007790060a482b601fe9000428143a4011a080161b08cbf8800801c6d8000c08194210003d080521d483400c801aaec01624e6a1801626cbee4003a,
  0x88d4b500002082b209055f300001c8030bf22ac001208005ab0084f8803a8bfe9c00140815d6900020c804c2dae3c004250b680001208044c9001704802c03cf740082080028108003fd00840100261cd20c002a08015bb0597208028082349b000090801403147800640800337086fa0812e0802e0d00d0f48094a4d83400e60846dc9000250808a32b7fc00f408141d30015b481080801fb500621c80fc08024290050648354d00e9c00ba08006070076b0805c0802a97001d3880180a0e8f5000008805403cf20002a0801367184534803695abe00018047110002e0800cc70714548024080028d9a248c805c0802dd30007f480820804e4f0005d0809e06859c008a06e180006008011ab00e440801008003710500a080d40802beb00c4a8800a0805e6900284481100806b9f0078c4801004b564015c291ec405e813446c000e2915000040080019104938080060838ed50003b48008,
  0x436ec0054b6b794001e0804d9b0005e8801408060bf002fe0805e080063d0028bc801201fe00000c0dca88002408003f151426080b408003713747a8805c08005770e678080160803161011e8c8066020ad800180801517039d3880140231b0004808003f52079208052081cb8b00018c808a383cb8000c283b30000c071ad8008c083a31b000260809a0e7a5c021c0a4542900000c82a808001f3055acc808402068400520803e77001b4881b8107ed8004e8f7d840034319044000c3c315c00ba91aa78005c0800115b472808012080015ddb0d1c803608fd70001e0246dc00e2080080f00b6d080720804f6300db5480080ce4ec001004f044002a7102c800d2026a840348084515d0001a48014083eda3000064802a1317e8001c080043fb5ed20803e083f4550000d4803a0800257021390808a6bfcf4000c49f58401b2,
  0x87f70f00006c80e6080084100657880642b13a0006e0856c0300007c81f008008230a07ac821c080718300543c800e081cce70013708084033758004008013bb197a1880205c8e880018080135d009058804e04106c001204f53800a0080011b0314e8801e0800e9b0010a48036080058f24705081fa0802ccb000f148160080539500809480ba08bd8c5000018800ecf5ee400580800b03009f248014487c5400540409e4005802bb540012080087102ce98800e088f38300001c80100a1a54008a0800503d788d8800e080159b02c00c805a080c491001be8800c5ee0a003420801d9505b79c812608079250030b080526d0764020c0324a4028e140cd800300f7eb80040ac0ba80006088e3c90000b4800c080b7cb0049a48012081b5290000f0803e08119e90046e4806403a6d400620800fa1002648802801aec8001e080259702f10c806808009a900203c800a0800971005a188096,
  0x30f70044e05606403b608639f1000128803a58e7ec005c0bf169300000480060843e19000170800608038cf00632c803a08005d500b43080840868ce10000d8800608038b700b16c803008003731c7484801408005fb00dff480165da36800200805cd100b7888064c08160006e6bf02c001c08000890abc0c8014c4061c007c29391c0122080229f001f4880aebb019c000a08004274d63e880240801d630054908074080121d006a18831604e9e4000c0808af500e8d480380801c13000ea4804227f0d000765ffbd401f2060cc0022408786af0001a880de0a16e4010808006d901d84c802803ffcc006808065930025dc800c0800065080011b0dd5050048d398ec000a0803ed7022050802a0800b51022d6480063b6cd00036082f7ef00057c80fe0bd848007208063b300050c802808005514c9e0c8008080017b16f364804624dd58002c0808fc9001b20804608020ed0019448030,
  0x5dcf7803de06516c005c080091d0c27748042080c00500a3a0802eab5fc4003201bca0004008009590251a08024080020b7b28388018080038f00c4f8814406e5e00032081916900023c808405efe400361c4e7800060819e7d000c0480466c0e100056436b4c003a080030531cbf08068080191b0a724080060801e9501a1f480b491ed9c00600801ead00c1b480280801d0901a03480c60801c2b1d9e5081a601bd540468084aa8b0002cc800a0a9800000c7e1fc8001a0823c11000f14800a021660004e9e66f4003e080132d007e68803008083690019b88048cab9f80030296908000c058a2000a8080246702287080540805f63009278806c0aa2300004080038b0547f880f64b3da400c6306a50003c08001c902c86880063c084c001a71fe58002a04345c00640800779993264806c080020900de6c80e408002b300686480b6,
  0x80c58001a243404001008031ff010dc4802aaa202000b606950c02ac08002a50dbaac80180820f75000b9c802e0800269020cd0807a023884001c080285100df44810808002f9a4c5bc801208133004b808005d500c280802202c88c0008080121f006dc4803408001af03fd74803c08003fd2633f4800802ab84002a08abdcd000058806a082cfd10000cc801a0801b9100e020801833d5d000100800bf503ba908024080001f08af48804a08140d100158c832e08004bd007f38805c080014b080028d0316a1000408001f7080033700f0d9000e0d175c000c02245c00d6080a577005ad880080850c9b000068801c08473890002d0804e08007e101752c80ce080ae5900693881da02ca34001608001610800295029569000eb1548c0166080043f06c090800c080080f142cc8801e0805bfd002eec801814e5fc0006080021d0326a0804205669400b603b5f000240d45280070080350900070880080548180070,
  0x29bf2000ea08036e90005ac8050080062302987c807070734c005608009ad10522081303800003d5eec08080039ac0002a97b3c4002408e9cc002208001af00b460803c0801181002fb880120800f2513d99480320ba5200012080d943000974802a025498002a2a4dd4012c11d5cc01140961f4016208015c501525081de0816fc700009c803808009c7001b14802208d3181000060801408000bf8e4d2880882b7e6802000805fd5006e7880fc0808495007af0800a0802e2500261c8006080383507ab50804808118ed000f00802c18e2e8002e0222cc001e080d6e1004650804e026d3c007e1339f800902df9a8005cde2560001c021618007209bee1f00000c828a080016708002ab00ea5100f601f02401560801fff00723880400800469508668801a08017f502d104801c0800883005e44807a4ac7e8001206905c00220800ab501599080066db0cc001e,
  0x4bece4000a35e7700002a5dffc0018084f1e300032c806008006f12f740c80900c400c009c080090724ea64818a080314b001bf08038080019100d480804e34855c0028af2cfc00360ca6f800740388c0001008032350004e0800808005bf0eb5d080100801fbb01deb080320800679006ebc80e8079b6c008008097510002b480ac0bb4f400a80ad07f900000c815e08000d3239cc8802e08002ddaca55c802c08012c1055684818a0803b9f011790845808016d301972080760804d1b0234848002acad700060d0bdd00012020aac0034201b4c0002080074f042e208012231bbc004e01e1a00072c6490c00340807415001704803c08011ab002cf480680800f3100ce44800a08809bd000048805c08134ef0020808066080266500124480520800f1701aa30809e080146b01904c804208146990000b080ca02b4940174019fa4010e08008bf0045a881141cf7700078,
  0x60803c0016082494f0011d0805a35f034003208000df034198802a08cecf9000074804e08188c300084880a28374ac03a802513c004010965c00843861cc00a80801387000c84804242dcc801bc0801bd70066c080a8024450002c0817a7d0000e880180800cbb080a388054080d7bd0001c08048080181d000a30800a171f3c000608000491a6c10808408014590025388030024a680194080064d03fe00805405ee58001837e508005808003e5032a78802a080e6e900039c803e0b4808004e080008908000a31738dd004802f4ac014a080d21f0006988198081f09d00015880ca0800d1f006864802c3d240c002e0800679303e7080080800053123160801e791794002e0831a3b0001c880c0025b48015c4b9db003b00817beb0001d0803a0801ac921b13c804820d98400440801079000f14803c1fe62c000a433ed8000c0800043080015d309c01000634b6b400c8,
  0x802f050503808010080023b021a20803008001610800259014d01000c0854805000078801e08004e1044a0c803e081c8d900053080169a5e4c0014080049d00653c801c0800e7504098c804e0414d800f29fbb240078080d6af000cdc810603ac680102270624015c35efbc00f8080042d040e4c810008fed40078080410b00126c831e28deb000440803b2d004178801e84ce84011a08411bb000038800c080302303ca4080540800d13002368800602802400540fdec40018126c5c000a080007f01ff2080201bea20003aaa89a4004e041910004a0803a6d004a44800a414258001e6d524c0144089b03b000054800c0802b31050d0c822809a1d6f00000c8104080c73100050c800c01b16c0004030c9c0066888a38003e10663c00300800ceb00b39c8012030ec8000c0824b1b000190802a080277f007f24803008013070196cc80120852cc3000038801e,
  0x8152210003f0802601e6ac002a0810d3f001870807e080109d0c4d9c80700802a4f073194836614e24800fc84f0f0000808039af023ae080f625c5bc001e08014cb0107a880100777d800441684d0000c0800083037e0880122e9d2c002a080cbb3005e40804e08008bf007874805a081516d0009d0806419e7c801aa69d734001a0804ee9017ba0805a1847fc0040080cf9d0020c4802004a9d40004080023b024384805008001cd08006cd00ca3d007e12324800303a64a800280ff858001e08009250030cc80200800a2100b9b4809008029870dbeb480300801fbb0a3bd48468a213f4000a043a580002067e5c001c2a312c001208e0c7d000018801a0803e2f017194808208001f72c5f208054080143b1274e8802c0a1da000060803b890005a480040800239080028d01425d00d42e4d2c0414188464001e83dbc0002a15d4840034138dbc0002,
  0x8006070352b0809e0be2ff3000004800a0806fb500030080aa1b2a64011a696488024c3e9f6001180bffd000e40873480030068d7800320db64c004008151bd00024c800611a408005c08000b30800175398aa102105ba74000d82cc0b000e426286800a8397ad8000a04f254001e787c380030099e57d00001880380805f11003628805808008bd1a2e48801a080051b01030c801026ea34003c0803b5901d274816e08003a11c4580806e08286d3000104802a1a54b000643033a80092082bce50005d480700800083113424822a6d43300202665d5402a20414b80060a5c538003608002a5011ee48060069cac004c02a744001808016b5001d34800c4114140002787028003a746274000c0509dc000208585e9000068800abac4ec0104180000ba13b24805808036e305046c805a0e3e38000c,
  0x34f8c0002565ec8001e083cad9000064801e2ffda000460a23b40012066390002008003130ee9308028080089f0b41e08044080166f125f68811a0804087001b1c81ce0ab90801380803659025ce8804e08c88d50000348010082830f000414800e082c95900020080163881f400241283c4016808004ff01cb24801837ce0c004a0800d8d07b11880f0083c1eb0000f881fe5d6734018a1a26980008074f6800340476100030080062375c8d08036082480f0000fc8072364560001a0468dc00220800125049ed8803c1f9170001e03e754022a5b80e002a608097b100017c8022081ccc70001b080063dcc14003008008ef002b7480020bd2e000180801e9501b89080b2186444008c0e2564007008302db0003e4800e08005950134c8806402cbb0000608110c900494480ae0802f51000fd880205d1588005208060bb0003cc802a,
  0x8002410640808080062f80002ebbd88c004208b3e0003808022670808908036080025701621480100802e6f09b67c80489d8a2c00620617b0033c35f43800045baf10007e080027701248c800c080da5f0023dc8048081c8c50002ac80060804cf1000420802c08010fd045548800a080310300093c80120804f87000690800e08001eb05deec805401ee4400820801d4101cf38803608004bd018b4c800c08005f32d5a0c80720d2de000500802ccb000ec0807e0815f53000274800608013930061a88064080007108000895804d100260257fc000a080026b18c3f08048080015b04ec0080bc1364c8006a08005510162b48006080193305caa8806c0f23700066a114a400440533e4000a0995b8007a0801a87004e5c80460826b2b000bb88192094224002a081686d0001b0801408ad46d00005880ae13cf3c001024a5fc04680801a5101134c808c08008410449248082142c200042,
  0x800b9900663c8008080001f0800161529e65004805ef0c000c0548a4004208018df0019008018082b07300065080180820ed30014e0800c0802395023578805808004a9017c8884bc08001b108002590835e10084080be27009618803204c1d400c6314638001e0803e09013eac80522ec158005058c8880006678adc0096022d50001008018eb02d5d0805a03156c004210a838004808093f7009a9880080755a8003604ed4c004206ad38000c080335b007ed080840801433006028809c0800223009bf08058080118d00b64080ec08891800460803f41014bbc80300800cf70082bc83480e085c010a2a0dd80004946ef001c808019490750c081640800be90019588004047730007a088d9c10000648012082ef800222f95bc0020059644009a45afe00002081d51b00049c80840906fc70000348006028238000408004d51c230080a808001330689708018,
  0x13b850004ccc529800ae5818a4022e080013d7af94080cc080690b00031880868bd7bc01440e120c00b208781070000f0803e1ca884001e0807fb5000598801608151b50001bc806008220af000a8c803c0801c33088af4800e08a011b000038800a04dbbc00f008001f3077bbc81340235c400de0806bff001e20802e080161b007b0c80362ad87800380801e49006ab880401fc128001a7e0d24000a0dcaa0002a08141410000fc80060807dfb002280805008005654a5de080c00800f59019be0814443f17802d408206f30005d081fe0800a390031a4803821225400403ed9b40018162fb40012080fb2d004650803e03c5bc00121c12900004080f87b000378800808e2f8004608004432c7a8c800892d86c003c08002a50058fc80dc082d683000384801208068e1000e58801e1eed840018135864000c080234500e73c8186024d68013e,
  0x8001f300b250810a032224020e604200013a13b20c009a0801d7d0149e883b4080015103f93080fc147d68000208036f7010b64804e2c87a800120807d8d0155cc806433d524000804909c002e0800095a0890080420804a5d00dd048030080357d0359ac80200801025105e3c800a01c5480020091a3800668f95cc00b2092a95b000018805001c25800460802363014d2480f0080388f0007d48038080319900179c8036270c5004e00800be148e3b080400800287009210800637b66c003e02ecd8026a6b97d4014a080006711fe40808208003a11c767c80308ea844000c3584dc00021b85c0000c03cb78005408005290031008046080c8ed00078c803c0801b4f005b44802412b46c002c08006a10675a480101f1574000e080c95300016080040801f1b0019388014d42bd00028080142f00e82080120b73cc007a08000e537bff8803c,
  0x83c6610002048014080b66f006764802a08c0c770000508034276f180084080009701a700805a080f3fb000f0c80120800fa3065e6880320fece4003a080175d002490802c0801d53004c5880580669d800b010000475e9e988112080571f00b79c82ee080d1ff0001f8810e08058f100060c8056092ce0013cbd2e980036a2e0340276408e10006005c070000808002bd021c8080285bb810001a08b67c00060639100006080008902623c802a080011908004ff00e111001e08142b500021480340802ccb034d1c804a0768c80006081e9770000bc802408010c900132480360620f80036080ae4900c5ec825203d958016608005ab00d2b480140814c2d000794801e2ee4880036081fcff0002d4800a0801cb7021b28801a08000a30800223035585000408000a7022104800608009c709add08008080142100ea80805a084fd5100007c807c4f7364003808001b101de94800a080254f002370804a08008f50313cc8046,
  0xb77afc000a0304200018082afb500009081167f44dc00220826a170000c0802608015f702d184801c0806869000384803e08000e354c34081602f400004be61588400100801387039f3c80320800101049a00800a08049e10040bc801a138e180054b7443000360800c070046cc80e8080011508001250102fd005a08005273971a080a8180db0002c0e4b080012726adc00163a5af8000827bfc800be0808951000b7c802c080085f004f34804022ea2c00a49359440028080159108de1c812c0803d2d0019d48002080289f0114508024080003b08000472933f9002a070894000c0bb2157000004804e081459d0005808006081a47f0019048208375e34002a080073728f4108014090a50300002880c6022fac00420806ff7001d08801008b804f00007880e60bdb14001e0800cc70cfe9080ea080860f00183483f008001b10800337018e55001c08004cf01098c801e4602a8004808013ed2f84588006,
  0x805e5700666c80445f0a5c00101513ec00503b765c00460832d5f000060807e03071400660c33d8010a03653c02260802905001818817432ae10000c08003fb034ab880200800a8107877880281648c8003c0800c5b6d023080cc0782b800d2114564009208a6ed90000d08030034f90000614e57c00040801f67001794804408018f500157c801608004bd382698803c05b410017c08047bf005c78822c1db9e0001a084a4af00003480d2080028da23298809c08075250059b0812c0801b911542588004082eb6d00081080c608006470165cc800603772801becf958c0036080151700379080046706f8003e081e04d0000bc801008005d10808a4801e01f95000f8c53920002e080037330b124801480e93c00603e8e4c00521e2808010a01a3a4013c9d25340086b85d60003408001613d2048805a025fbc0008,
  0x8016bd01c45880200941863000038811818f0a800140801df9002ec0802a22149400f60809793004600800450308800ea43608c002a74c43000662132dc001a08069970229f083ee0805c0f0095f4819a097c4000404197c0003608069b50005c48014339754006002424400280801e0101ffd4803c437f0400ba0813679001410804a08000f10390d482680801e2f0028bc80ce081208b003c50801608007b5006c9c80200800eb9006c7c802208073c9004800800e08dc6a500002c802a080118d0e729080100800269009510800e08002770bcd1480040800029080004317d74500420514f800620406c400a20d6dc000e408042f1003aa880a2081ca47000344813008071f50069fc80420801d990062108012080060d0cf11480bad4407800180325380050080095f17916880642162a000080800de700839080360a82cc00304888e4003c0802ab901d74c80d815236c0034,
  0x8000df08001df0518bd00b808652b50000cc8096748248003203fa6c003c0508dc0048080310300aebc80060801f3901c34080220810cd30006b48032379d78002802e4b8006c080016f0105f0800601e68400de1095780080233dc80130080003b0c18d8811008022bd057428834603594c0060337f2c01280800f53033314804e08005db00503080160800e0900327c806c08a42c0008573d0c002a03030800c40800509005b80802a080032918f27c805a080045d31b258801e033aa4005c080010171b39c80101d4d44000e080242902430880c4080a3730005408038230770000a05a77400ce08001e7009560803c0805b790089088030080a3fd0005d8807c08002dd9cd170835a08262c00e066dcfc00d808008db00fadc801208051a30008f8800a0800be93611dc80320805471001790804c080033b7cb4f880503d45b8007e0802a2f000974805813470c002a,
  0x8006cd1a29bc82780819b2f0003bc806a080017f00bc58804a080021d16af24800a0600f0003e2677840040080085d7f75bc80fe0800427008cf8803c080a6910004a080c00829903000b2080820800119027a2c80180328bc00ec080050300659c8076080151731df28805c080025700bf3081f00ba450013a4fc6ac004662c6d0006808000674fd140800c020af8001808001a560b138801c080016708001750138c1001e88916400d20801e8f029820801208001a300b3c4808c0800bf50012ac82f208000bf0359408024039918003e86c53c002e04b0600074080527301e0f8801808003050800373010209002208078070003e480620801a11047680834601b3e4002c080364f00c42480100db93c002008001a5032884807c03ec9400260800fd3019808810c0803df302832080445e4f78004008f1b3d0000488020080a2bb000958802269cc5400c86ab0640018083945b0001ac800a0c94800056,
  0x8001a305736480220800c7300c090802608003e500d90c801201d3800036080580f00331480120809a4b005b10807e080074f105ed480360800971002948800a422f04004808000e910c77c80266deb98000a08020ab00273c806c13635c004a080143b001e888018157478002409a4e000a8080185502dd9082aa08205450009cc803204ed88003c080184900d7e08036080078b02a374802a080024b00faa0801c0200e8008c0861b00034080007108000c50762790012074544000e08008e101467880820a344c002a0b2710008c080132d07482880ae080011b09e39c804c09abf7900000c8050080bea900013480ee0801cc90011b8823a08016db00291c8062705670002a19ad14003c0800a6f007ad4800c08bec4004c5468340008080103f001fc480d61f63080140097a98001c0a33e0002a0698dc00300852d1700003c810e2aaad000da2a569c0070,
  0x156104000a0803e8704188082882820f000200801727014fb08036080f535000124805e14ddc800a208007bb0d26fc801404dd5c006406f60c008a0802b9909ce408032c09c7400420c1678000c08000fb6ee9c0816218696400d80800c07031f4c8078414fc4001607f95000323b95cc0154081c39d00179480323be7c00084080052f0cbee8807e08028610042a4801e083c9fd000280802808023b10285f080300833700048080015d0f03c0805a6b95a400ea0819841000c48811c02de8000480610300084080f6050009e8800a049a4c02e20764d000126df82400742b022c00061fdb7800160805243003f6c80061335c000022189b4003c09d6851000014806650e4f8000c21a5a000221670f4005618ba7000a60801a3505e59c8030976a3400fc080dd390043bc81980801d69045ad482b4,
  0x54e7b8010827b88800940267f000c034b99000300801ae3002c10800801c4e0002e0800df3063c0c8014352b34001e10e620003a8394b400322d4bb8003033678800220801855000c9c800814a57400ee0817a350011588068080060d28793880580f0d6803140835f8f000050803010c1f000a60e370c007408008e9006f048046080003d38fc70801e3a140c009e1910480258080445100f6288034080016701e5a0801e083c88700003c80da0bda7000100803c53003a50801409cde9300000880b8080bfb90002e880240800241d4f55080441eb2b800120817bbd00175c806408631430000b480186973d400306dca4c000c100005324ebec801a1131e002c404235800b8881da8016e0800251080036d018abd000c0c7e0c00360801997001728807408008ef1e212080040e38980062091b74004608011c30166c8807a,
  0x4e37c003c08e87b7000014803a08003970b203880ba92dc0c0008221774000a080546d0008d0803224bcd4002a1e0248002e11cb8c00aeb5c4a0003c037008002c200cf00052243dbc001208016af00be6880380800337d95fe88178080ede3000708808008036bb0008c8800a01c524008c080026b009afc827635455001da083a57700010c81e002992c00a8092f36500001480460801d09017700800208685af000074806a029ef800140800065032600802a08000e906df248028080075703b844802a0801d3500ab7880a202f43c00143fb144001e8bafe0003a7762a400306788c4001208015110df3388024080116f00dce08008381eb000e2080211300441c8138080125f00c06c803e0825ae3000260837c089d81100001880f00800a9f06b2c880a408014d5098840800a080cec900051c801a06db58009c084fb430001408058080384b06bd908104,
  0x1c2114005003261400160db1c800b408003f543eae08014036f3802ca2adb1c00cc086cb89000044831208008e900d19881020824425000af480e441cef400340802b9700bbd4802a2f72a0001e08008ad055be48006615dc800860801bd904461480048c5c8c000208017bf16fa80801c0813c150001088006080098f0815648024110b5c0012081e60d00147080780831c910004e08018080005907b210803e1044bc002408042430099ac807c6d5bc4007808001cf0800281015a750096080c3cb0032e8804e0800bb901b54c805a080a5a3001a5880080806c29001dd8800408002bd08007eb006a510012080b7ef00089480a2080b7350022088024254f400096159b04000ebfd668005e0635dc004aa8a88800640807f1500ac2080960803c1f00338480c6082938042608000d32d932482a61990b000860886da100001c8060ccf1dc0030080328d048e6c8036081eff70001e88012,
  0x800eef0038c4801461166c0076400b600006469404001a080bcd1000520804002df600006080ec4d0009b4800e78bcf8007c080148d0078c08096080177b07e69c802454780c000c08017f3000e4c80e0083fdb500007480460800035045cd8801a35249c000a01d2e0005a080002b08000590d06ed000c080074f0064bc809e080157f000d48810c06c18001be084a0bd00004481320684200234080e831000128807c04fa4001dc519aa8000608005e72b3a2c808208140830016f8808a08268d30001d4800c032fdc002619fc00006611a6ac00044aff94003008032b300c0fc805c072eec001c252fe4001208013d901e5288048080750700031880120350ac004a08adc890000708010080141b00de30809608e65f300003c803c0804c0f005dfc800e0a72f0006c0fd058007808038c506d77880123d4014003c12de8c005408000ef8cb8f480b8,
  0x352bc0024080041b00f21c805c080184900122c802a0fa468003c080a9d9001c40804e0806e9300121c8012080007f51c200800c05201800822ed7b40056100001151b6a881f60769bc00860804a890009408042080164f2c45d4806c0d688c007c08005778952fc80140800c5f0030ec80ca08000650800185091a110036080245f00c5c48024021864001a529b08003a47324400a2080146b004bf0805c07d37801e0048ce801600802beb007338801e080002b5e73348072080015b00d39880ec080038f0048a0807e08190930026d480de0a4d4d7000008803c042110000c1d994800885ef21800f204defc004608005110c1e1880de058eb40036752370003e4b81c4000a3629a0003cb23608001209533400180802209017f4c808a11a300004a08007612c63cc805e08024790cfc908006080004f08000831fa8150012080728f00048080020fb2240064,
  0x801147216f88808208001df0684848012080219508883080022c65dc003006c95c001e08021e9052d30800c080155f0019788112080ebd5000a5c8234019ecc002406f7bc006808004d50049dc80466d07e8007a080148d23e72c804e3a6c28000a5047ec00480817a8b000384800e0800af124f278804008000c5035c88801403161000b401b7b80024073f4000540803b71001ac88060080796700033880a60800cf103951c80620800371025e9882c8088e78000c076da0009607ded4035a08001d31c7640800e033a4c004e03b8880042152e7c001ec98008000a08107a5002c7c802c79f30400b4080004f08003a11325b5001033a7c4001404304c00844c50a40012ce7f80006a2e30bc0024080010d07344c80181e045c00b4254e2c034e0800b7b001590805c3a19180100080014b01651880cc080024b080035f032221002a,
  0x2187f4000608009430afb50803c080201b0094288024085cb130000d0804c082548d000ac880480809f910019388080417c3800ca080507100611486720800a97001c508014571678003a080025f09f27c8014087c4db00017c801ca63854005a080510b002b8080980800191093850808407d248004e080103f06971c800a081fbd3000438800e0805d6d02938c804c08005d513ed2c806c0800fd3002e8c801408001df00cf7480161feca80020080e8ed0002c8801e0800af300e924801608005810030f080360255cc00500802c8100079c803408da8d500003c805c08029870088c4807e081a23f000088804808123d900098880540801d351b5110802408023e3048c3880ee08023330066fc802008dadbb00006480720ad086f00000882f85fc2f80044080b639005b70816836c9e000a0714ea0034a081590100191c800a3066a80090080ace1000a38802a0800b150042cc8072080002f08003b308e0e1002608012730025b4802e080006b080010d0287290020,
  0x59d84016e080acbd0047a0804a44137401846d3a1c02be03175800d401cbe000600800655005d208028080feb30004b080500e8a30001c08000490800469051eb9001a0891e9b0000448018585d940036080222100150880889037f801140801e0b0884708032950f3c00220815061000ee8802034e7e8000c0856300028079ce000260800ce30011bc804e190fb8000606334c0012080079d1af9f88066080043f067e2c800406fccc00b40578ac005608007d3038020803a0827c4005c74c104001c08289910002f48038080009708006fb027c7500b498207c004008048cd02c97c8326080016f080037702d599017808000df972a3881041ea660002e08004553c23dc81ee08069bb0002d8805a080a49b00187c8022791310009c01c968006c01afa0000608109b7001c14800208001cf0587f080841875e8004e080a4ad00229c80163510000032,
  0x62c220004207c7dc002008c130d0000148054080184d018764807c085570b0000fc80360863cbb00009080c6080018503537c8068085d5c00ee080366b000828800c612f00000e08005fb0161148052080fa0d000b408054043fc8001e020e7400560808c9f0005508058080056582fe00801428b7d80064418cb0000c08042610081d88048084326d00013886ec081b163000950807e080259700134c804008026f5004d0480241a4b7c00301435bc00325d87b8002a08001af7f1854801803b914004c0803979010c5c804e081eae5000ab0803c08002391d30b880920801ca301ba9c80220826beb0004508014080078b047258802408000c701d800801208187750000ac801e4565e00024080a8fd0087f88024025190001808514c10001a08066080983b002d14801c08000fb082fa48032080074f0076588034080026b390030808c0a2008001e02caec00162523f0010e0800ceb002ff4803c,
  0x3ff50019808004430212c080120817203000cbc810e080009d037a008022230454001e081ae990010808060021fc000f812ea50000c0801bd9009bc880a003f048006608013f302520c802a0800773002208802402b11001700be79002c208004fd00d4ac80ae053cd000027fdadc004608000bf080018d3096c1003008014e71462e080028afd7c007012929401381cfeb40012080071f008d4880502c7878001608001a500939c80081da944004608020b100228080141b801800460800e7d00798c80303f267c004e0315f0005c0800c5b0071488028458c88000208961ed00004481d4081300f00017c801255f83800040804f3f00efd08002086656f00018480283fae0c007e0800025080019107a761006e08022e10009748136080cd63000168832c080014b046d0082b85a151000480802a7301450080040802965005f58800e08246a700029c80240aeb84003a,
  0x802ddf00064880a401fa30000a070a4c002a0802983001c08809c08001cd009e70802c35259800a615930c000240676800c646fd0c0160cac734000804f114002a0801b7f0031e88010080163d0166f8807408030790188f080b204238400420803f79001b788270080260507fc6880441cb4c00018080046300cd708006055dd40160080060d0097bc8096081c91900037881280801885003d48816e24883c004037d574000c080023b0758648062080049301dbd08016080909b00021c80260481d8004806e938005e0800d8b035cac800614fdc000200801091025900807008027c104a820812625faf4013a7155a000a80a4fb001a40962679000028804e08011ef00131c802e0800061080009d1cee71000678a2e40020080330706cbfc801602bb180006080083f00407480485ac7a4002407b9b400180801241002cdc808a4e435000e0,
  0x800bc300a0a080360801df5002584806c7643e4002a0d3d4800d208f6140010080105110bd8c803008002c586b134836c2f2cd4009008003c74122cc80c00808ebd00021c802c0e1f2c0004080118d022e54807a080004708001cf084d29002a0801085005d1480840800185080026b0098b500d02406b4000c08000f101305c8062d40f0000246003e8007e08c0d40006081f6330016d080c608efc4000c0b320400b80802635003d74807e0c10200108081642f000f9080805a6b90002823e2c00170082a4790000a0800c03d40800240800949588500801e088ad33000134802808d0f6f00006c800e0803a5100095880a0568ea800260844f40034080493d0004bc80740805135008bac802209b56800080802773003c28805808002ab00ec2881880803e41007e6882b649aed400387b58cc008a0257a80100085c8310000a88014080364f0004908060636910001c,
  0x80006b080015d037645004208001dfc4374080e0080043f00c100804687c6cc00180815113000204802a0804109019230802602e89401740800fd1012c14801c08318050000e4801804659c00a27d80b0001e1c1dfc00080d8fc400163cda28000801a0d8007808087dd0037d880580fac0802ee22dae400140806c5500303480ae0803ebd00431880c408002a102580081080800065041b508092040bdc009a0801f0f118a888008086c3650000388046080048b08f69480b6084545d00007080180803ad5002720802e0800f5904bbc48134029564002803969c00440805345005dd4803406e0c4002408122710002f4803608017a500aea880b008002e715960880f4080438b039a20812c0f8658012e4cc0dc01660241e001a00816ceb000da0803408000d30a9c6880cc0eefe0001877f850004a0802a010c01e48012210098001e2597d400fa1e83b80014,
  0x80ec5100034c800a08174290000c0804201a49c0042a2b9b8000809e202f00000880700898881000018800808001991eadc8800a080011b00da7c807808d364300006c801e0808a77008718804293735c00360ca3f800380dcec800520801d69006cfc804454247400060809fc7001ee0803c081cba90000b880c40800dc706ac2080e4b3ca48017605eec4009408036e30004ec80ea08008ad0049b0800e1287c405c21027b00002080016f08003f5020835003c02822c00280808cb10008f48006080009d0197588014080568d00389080522c34b4000208216170001d88018080040700ef488004080009508004d5019e9100a23a9c8c0056d97740003c080008904cce8808e435a7400600e8adc001a1aaf580042215674003c0206fc04442f264c000a08004454216e080144b5a580010080017f04c5788060180001186de5880740c215002100806c91000a7080a6,
  0x67ce0001e225384003808003fb0643c480c43c9eac00480877daf000024809608463001d63ff25c004e04a4e8002a862d8c008a02288000d2d484ec00480c0854000a8184d8002a07faac000879aac4003a0800e210010e08020167b60019608039ef02a69c807a89da00003c08054df02505881e4080098f002dc0815c08012d10029888104080016109bb00827c059f48000a098f3e3000024802408008230037d4800610d2e000483ebfb000600800fbb0b4db0804a0363f400163ea9f0000801a480009408017e9001338803c0804aed0005a0803c880518000c08002f9010350802608006a101c8a4807c05aa440014106f640046a54548001a0b7fac000c080621d0070c480c0080933d0008b4809008061f100182c8138681f1402c40863ff5000044843e080277f007228800a11a3840008,
  0x4cbb4000208012cd0f8c788016a3cb9c004e0f5370000c28de680062038b940136080010101498880a81243f80168089b9ed000018824608002953a06ec8090080001f08000ad13f1f50072129228007408046a90006d08036080164f1483248096602eb80006ad89fc003c080427300278c80106055a40098694f54008208004a90224a0802a0bbca4003807277c001e080cd15000320800c0386c8002e040d4c016a08229e10011a882a0080af090016d8803a08001c11d4d2c805c521e3c0010197a240066b87b80004808008714df4f0802a08007f7051c6c80c20801a050169e8802408943ab00011084ce0886a7d0000748004080230301d2ec8002874268001c0803847055ef0800e08057050009dc800a0800185203340801a080486d0030a4802a0985783000028805e1cc4dc0042ac528800186defa8001201b8c4002a0806ac10006308018,
  0xba0d9c053408e3419000044803a6bb7a000180802b3103d35080300800161063930803c08001a301f848805a0810ccd000144803ca1289c000208292b500036880220813e7d001a1c803c0393cc000608000b30800107020461001a137a2c001648978000a808000e3033270800e08271b70008bc801e0810805000ce880100842ae700052880782fb27800720804bcb000f2480086b7994003c08009230116a48048095d93d00002c810c080002b08000d317562d00a801e3fc003e2ae12800340800dd509bb808060080074f23fdc0804a0801acf0b46dc811e09f6f002de0807d1b00c664843e082a8150005c88004b86bf0001808003f1008580802002e7c000043835680008082874b000238801e0f65fc000608055ed0045e0801615a7ac001e08056ad005b6880480800151012c18804413cd60008a080128f46acb480ae2f09b000a8255620005e4c7fc40024080001d1922c48030,
  0x801d71001f20803c080007145a818827c080d17d0010b084f812cf0000180800053088f50802605a0ec001008008c300195c800e82196800340d7160002c67d9980004080050b3418808020d1b240000a08041bd04b624804a2bcc88001809bd1dd00000881500800eef00f4e8800c083a24d0003708054080f709001bb8800601e76c005a019f78001208002dd04a8fc802a1c0b1000a02a5490008a08006110a482c81ce08024dd006ea0813808006b90739508042047ea4000eb66fb000340800e2711b3c8803c057f900024080fc43000528803008026c900112880561d57bc00060814141002030802a0802519030a04805a1e0ba800240745c0000a08000ef0800377013df5000e0800f7f00d510804208304390006ec81740801993162394818004a9bc0210080025701dd5c806c076b7400581c6764000608228550000908006080068300387c800c24ab240008,
  0x80059300426480660804f49027530801008001f71994708078100001d4fe0c08020c1bb8000102897a0000647fd840012c3fed00008024220002a6943c4000a0803c6b000588802a57917400060800b03001e788068264da8001e044f6c001c080065b713cf4800611b42801282a3ad8011808011d7349998801e0623dc00560e69600018509ff0001c12bdd80030080a10500ccd88066080016108001af0189cd003208010f301ec38802a02eed400a6092bf800fc3f45f000de185814011c9196c400520884280162083057d00006c80c2080006d086db0829e08097cd002ed4812208b630002abc26f400126af1d8000c0d2460001808007cf00e6308010080ef9b0000f0801401e398007808007c902ad78801231b34c000c72b9ec001c080476f0004448036080166f0711a8801e08e8cc001e,
  0x2aba00018036870000e080c0310024ac8042ceccb0002e08001f308005990085750260899ccc00d8da5cf4002817ef2c0002080037301789080400800b3f146430806e2cf0cc01620808483001d5080d81d9120014a0800aa90094dc8004d9a40c00061183c8002429c610000e0800653011fcc80461057080072080008902b26c80140595fc001608095bd0069f0804a04aabc005807385400ba07c158009c1034a0037e08001330e92d4801a08012b90068f08054082f0e1000368809608041b7005ddc802e3ee440006203d484002808418ab0000fc801a05c3480070085458005c308d2003b25b311c001e08013eb0825c0804808004c7031bf0800e08024f5049aec801804934c005e1b43680026080081500206c80040801f910029948030614fc40098a9850c00ae08071690004a8801836275804ce,
  0x82398700095080be2ed55c007e080862100f37880aa080095f3978f48040c0812400300802a5500d4948032080037100b0e080c608304130000d4806a051fc0019a03b00c02b00210e400329ab50800960800d1f002024806640c01000282b6680001e081cfdb00042c80141bef5c0010300534000c08010e700131480f2500000288c450c13e0adec400160d7ef8006008008233d27c8815c0cf7200024081b8750002e8803c04d9a000560802b3100391c80723bb1b0004e9e81fc00300857b4b000104803a080fef3001560804a0804087008ec4800605c98001ae7a63dc03900800db721e54481920800a6f0107a0804e084e30b00003c80323164600016a868c4005072ba1c00241b7c3c00047e4e6c003e02dc68003c1457b0003c8675d80042094534002a08a3b07000080806c0800251c25da88004,
  0x257f5800489b8de8003c3fe5e000b00800065080009d035d410004080095904a418806c08422410000608038080bac10060d080105e0350001a0804f8700ee34803a080084102a348802c0816d33001930801e597b140118081a1e300017480de085305d000318838c08000f12d8e708034239a4800540811ca5002400801e0800727005034800e0802d71000db881000801a9313786880aa0800b110a9dd4802ab77000001c080025703403882e467a600001801d2300046080a987000324801a28039000220ba384001a258518000a0a4334001e0809041009348801e080206904b1ec800610000131b180080380810b0001606939c0056031d7800240801639001f7080580830efb00054080c808007090065b082b0550f50012245c2d40090080089b287e6c80961b37c0006408019c7005058800e1eaf84001608007bb030ed081521da10c00ac04833c0002,
  0x238a7c038a0804f09001b48820a01d7cc0030080015b080017b00a3ed003808034570154cc803c612514003a080c3670001c880560800a7f0025fc800408018b300735c8042027840000c6cfb88006803f938000605f29400180807b1900dd6c80c6d593b0000a25bdd4005608003f11a71308090080202d009a90822e0866d7900008c80460e5e480044274dc000282dc2d0003c0266e80006041784006c0800c5b00158480420815661000db081fa08004eb00889c803c26ad3c01782bc9ec0026045058009045da680058dde2a800d208003710159b48032080002508000c579b8f1005806f1e0000206f2d4003c080050b00571c807801a41400348daca400800cc77c00ea0820b4b000568823e08000c7132e0480ae080030100b2e0803203eb7c002a077d38009a0805341005b5c8002080036d0115d080ae08364810002548076,
  0x5d990006e0800df301b7e480102a12b4005a08012290b6b20802a03e4e4003808152d70002548130a2788401f2080244d01ba0880e0080181302987880dc0812e6b000420804208002811a223c805015a4b401e428c80c0030080c59f002bbc805c3584540012080079f01dc9880120800d8501b4f480520819e23000c9080622263ac0078306a9c00a2054ce80076080035b0e8314805c66ae340070c4e39c00269b8c58006cc11510000a08001af07c9d480de1038c00300080ab890003c081341bb6080048080001d08002a1120d19001c08020ab0279f080360c6f5400320800a61007dc080304c21600016080027701142480080809af30083cc80ea08018fd0012108088080001d3f00c080c05264400008317ef000a808053f30098608016080016713e5ac8014080df870016e480660801a350016c0806c05e49800dc080d727008250801408092710002f88016,
  0x6e744005410d80c00240800c610311b480165274d8000808000bf08001d30770d900360802c35006a9c80240f5924001e08047fb005f78802273743c00740800419005bf4803c080e663000c1c8066080134900dfd8803c08000c17b440081a202cb8c003c0800fb300e2a480363692e8003896e1c800460800c7700120c80440808af500028c80e2080013703bcd080680802221001b4080600802ccf077900800601b544001c080c03b00018c803ed8e1400016138384000808006f7094dcc805208016ed032160800c08007cf00202880b408008231212608086921fa40066042bf801680800ffd023a2884fe081ca7d00159480420fcd88002e084b0c700012c802a08006fb002f8880a20801b59000a448030080010704754480124257c00036063d8c007809eb17300000c801807e30c002a080016f08001a30691e100441800007c179488036080caed0006bc801008004691970f48038080928700a2348046,
  0x1e580800fe88beb400660800061024da08030081cfb5000740803a080003508000b3097a7d008a08005811373e8801e0876ebb000054801809f326700000c80aa080fd99002b28806617cefc004208002771b8758800c08025d900e5d0802e185cac003808238a900013480d60800199109818801808006790c9eb880b609d318500001c8010029b44011a080007f08000c12d6a39007e08007cd00546c800c087093f00003c800c08001df3a5dd4800c0ceed40012080096b5c1cc0800c0817d890000a88018034f9800060e169c007e080024b2cc4f0804808006df05c52083963910d4002c0813d0500016c80a849282c007048fe6400267e06e0001c0ff168001411a08000040806371001098801a08023090009ec800c0680440028079584002002de2c00220800cf70016c880860855c390000d481723dd86802c4080a4690001e0802c08067bd0005a880060800551002d14802a080041b1937a88012,
  0x21c6a00024080e675000398800a0848a1f000384801e24547800bc1e30d0009008003a9008d5080c46ef718001e080044508005d5003f9d0066080cdd90001e0827008008e19acb00850409e7d8000e08022e1035a8c8016af38300008c6e5a000300562c0001633ddc400020209f0009605dbbc006c0629a40006a8fe000070080560b004560800c0cf25800aa0800335039d0c801e080003b08000bf08dd19000a03ec3400380800c890b044c80780801733021de4805208247270001e08062090808500004c8018081d6ed0009448006af3060004008000670527a080f00bfa0000740505e8007c08005c917d5a081be0845b1100013480180801763078f948016754f98001808018a70233b880507bdb880018276cb804080812f970035d880c408000ef01f3b0800c0800c6157cd388030a85fe80122080881900080c82e226bc7000047db9f80060,
  0x1c35c0026163cd0001c01d2f8002019b338000a8cafb40026076dd8000a0805419016ac4800e429ce8009408000f10800277016441006e36784c005a08000e904123080342c0bf800600804625001ff880149a9ee0003c0800305073fa880180803cbf0077c8800632c504002401f7cc002446b7ac004e0a80800028035730017c0800a5722587880160802ae30b3cf4803e223910002a09af84001e08003d107d20080105b4be0003c0806845003b8880a40abfa0007e0d1984064c034cbc001408008db9f386c80160802b550005b88042049854000e080fa130003b8804c0803bd7019500803623054400241cda540032067138003c0802b4b04a8d0803a0809fc700042c80b01b346c000a08078fb0068b8801e081cf99000114801e3f30f0006e7c8adc00460670f8002608024fb0b580480de,
  0x6e21c002a0806e770010d080421939b4004c08068b1020dcc800e0ca8e800541135d0003a0ab0cc008c080033b070b5c8022452640000e05a854001e0e6a88000a09c539b00000c80480801e070066e480140b0a0400ae08068bd01024086fc01ab4800660808225001bec800a208c3800080d3148000a080078d6777cc80480ed0540024080044f569c1c8012080f155000d08802442f600000e06973c0016023028002a08010b1152b44812805508400040800b3f0055bc8030080065b0023648054080201d0482f480120814a350007e080120819e0d00021c804e08002a135c3a0802003c0a000a846d050006008006ad01bb30810008000c1587370800c0801aab225738800c0800a67b75460800604a6dc00080803f91007e1c802a08002bd08002c50273d100842df30800e808336c70000a8803604b9fc00d808023f30045b4841a080195b00ef5882a6,
  0x8032f307749c8078115efc00080813a17001d9c8022025f50001a43383400960408d0021c1cd518001803d9b8004e8d3dcc006682c90003a0083a4d10006c080260800ae700f6a4804608003c700589880200801511001628801c08029650539d08030080019101c5f08006035a240042879d80001e080037700954c80720800713640620808a034a4c006c08000a31ee754801805918400263e0bd80064650b5000305d3450008c08045e300089881300a7808008a71e2b4007a0393b0001208cf50900007480520476b80024080045d01fa40800208be8c001c080036d00ca44809e0bced8000c080143b038bd080b408010a5014348830a080058f00b21480f64628e8007e20000075d6b64c0960801db3003660811a0813633001d648032080127300bed8805a080659300160481600800727007c5c80fe029f48002808015f70071888002,
  0x332bc00ac080035f2b4afc82ea08000e30800493028e3900340800c070c88b080a22b227c002cb65b1400241bf1cc000429928c00720803a0000c08002332bce78803208000bfc865dc805a080a40f0076f080ba080023b00eefc801e08011a1246d0080fc0399f802464a24240166c25170001e0804031001adc8012081c987000870802003bb10001c08000950800097345be900b408019ed0cf7b0803e03b884004ea2d7a8005293c9b40038307ebc01c21c7e4000de080298f00957481f208006110af360803408001150c4ab8802a0800fd3546dec8012080009d0551408048080074b0054f0804401b1e8000a08002810c3bf4808a080004f080005939690102dc5f1018000e08064c9000344809a0801e89015d988146601754000a08002cf04732880ba080004f0492b4803208000655679808012071e9c002a1f5a18004008032d108ae88804e0802627000e34801a07d0180022,
  0x8004092b7e98808a080af5d000414802a08003f1004d4080b408002d701a5c880500dc19800d25ba63c029e0dcf68006e081b5c30001c480dc080254b07dacc8080080029508004250095bd000a08da0650000308128080889100a060836608030d70004b480a00807303000edc801a84aa60002408001eb01fb08801e177bcc003427d464003c080021d01563c8012184278002a09063510000248014081473100232c80060801e6d0062f0807e04677400100800223070404801808002f9006024800608000e91235b880e00800287784028815c080151f06a3c081c20800905014d6481560816ee30001308010081b7ed00069080180800017310440803008050a102bda0803c29cb9800ba080229d00bdcc838003eac4000410029c00180800409163e3c80060806929001a7080240800d033ea13880240800b8d005460800c065538000825bcc80082567c3c001e2080c8003233ba44001e08566150002f8802a,
  0x8000bf697e20801008067190024c080422b81bc001e080003d910500801e77dc9c0012ba4fe0001a4b03ec006c15a7ec00280801b05016d0481521488e0035e080a05b00069c80de281e980026081819900067480100425640042080038b00c258801a096f889000014805a5362900292984abc0024a97304000e2fa7480004032340004808774c1000090802c0804273000358810608000c701e7448026083942100008080420800eb908e294801c08003cb0cc59480a2080002b08000a715dc8100140805dd30015e88012037acc00a20801a2d0017f0804c080e0800784b2b98001e04c82400181673dc001a080085d7348a880043aa64000240802ccf0660a8801e0807879001554805401d8d4001a08025f70b4fa08016228ffc003208001252d2ab0801208195c0034037f7400120808e000e0080a1b7003c2080300803e2f06050080ac,
  0x80028d00bc0480307176fc01fe080298f0cf24081b805a1f0034608023c504e44480200217fc001608003fd015498802c9d7480000c23a0c8000411a360008c0829db90001a8800a025c1400aa25226000c4080006b21b628801e081d4400260801ead00077080180800cb90ca8e080300802047001f40808a0800b1b0f3f44800609a6507000020801802fdb00024a337c80076080038b055a7c801a02cf78003408000b508005cb016da1006c02ecf800ce693b3c00420ec2480022080215f00366c8006080014b2f4108804a08018c7027034802e0288480110080047f08b4c8826408001190598008094939cd800c80800d2103c8788046080811d003c6c80d20804e9b000ee880ec945ec0027a0bc94c003216a1280010080028334b07880500801c0900867880e80823b150002588026080521b001b8c804808d0da5000014801c2094e40024091a583000024800e,
  0x4a580002c0801727001808801c080a6df005370800c08003fb0079c88042080080f00a314801e080ddf5000378803608008f9029db4801a052d98001608495cd0000b48036080100f0e4960806c08000970287b88038084b6800e20802a650d2cfc80ba02f760018608009ad85e3b4811a0460200008064c30000a12d02c000808953410000a480543ebb2c008829844c0072080044501503081b6087330900003c83e60b85c8003c08013371f9ea080040800c778f77c88026080010faa46dc800402d2f4001408000d31f64b480066a4e100004080279b005ce8809208039ef0006a4801c0802cff0b32bc80328c2478008457814000a0080b015000f0080f80830dc30000708004a31688006c497eb000201e557000c63043640016081c621001ae88026028c1c0072236cc8002e08330650008ac8002044038006a080175d0508bc803e08769630000c8805e,
  0x800a9300cb40806208005cf0073dc802828332c005cb7128c00240b7c72d0000048070080285b022a4c8018080040f004c1480240800e8f0012fc80021c1ef0005a469534008e0811617000480808a0800a9f006e4c852e01eed000f0051690002a0801127000d5c80320802e03044db880820805a17000ec480bc03dafc0016062070005008e3059000050801808026ad04870080301fe1a0000c10eff800a008008ad02d5888012080077919a25c80266f95c80082080c8e30044348096080c28f000ac880782cd19800184e18d80024080021d2e0a4080027195c4001e2717000048595130006a3532d40050d301e400900806d7f000e5480a608004a34e93f0808c080044500f0c880940807c81000210805c2526280064d458f00020080090732c1b084fe08412450003ac81c20801d9900fcd0804e0289e4006002d04c001808004a900fe848082,
  0x8047a500133880320813e31000dfc800a0800649653e20802681de8c003c07a08c0034080463900b784801202a270009c2dbda80060080042712b44881a6250b2c005208004ff089a7880da4dc3b4001e2afc680394c92910006008002ab0501f0803208181f700031480ee073b300038080303b009be080400801ec50053a0802608675eb00008c803426e284007806576c00380800eef001304802a2a82a8003a080a10f001224801a0817e7f0000b0807ed13e54001649b738003202a1940012080035fc5f8a0804608018d115b3dc800e16740800100801f97004218806e03cd84003a24ed78004a08015d7003a9480960809043005068802e2b254c0488bdbdc4002a08003fb03d97882aa0815fc500096c810a08008ef02d760807e01b6f4000608003c705453880049fa1d000420800c9d95a89480260801feb06e44080100acc200030,
  0x80b34500105080c0080db6b000c3080140800f29008bd880040803c11000c6080260806a3d00ce84802e103d88000280d20c00a0080004f132aa4802660daf8003c03d610001e080664100401c805a08016750929808016083aba70000b48134080032b013f948226943aa0014c095e755000028806637eeb400de08035bf006c8080286678900006080010196684c802c0800b6f0052548040080017f048d2c80380800c25196754804c0806f7d0038f480a4026bac00428a4fa802b0080259d0c10f8803c080adc3000ae0800e081495f0025fc800a0819eeb000150803c1dc6280224a74130022608002d701efb4805a0807877002fd08066037d4c00420773a0000c08007550744788050040fd8001c0800049080059f063751007e638fdc002c08300e500023c80160802e37022290802012ee70003c08001cf00a6e8800c0c29e0003c080157d0011d88012844b2c0034080092b6480b48042,
  0x8034d3008b5080ae08087c70084b48026080d0690002f8805a0816b9b0011e480763b179800240455400032504674001c232e6c0012317400000ebf1f340058093441900002484da5f6e800360080178d0d47c0800c081f8cd00007880180802fcf001008800e311914001608021c702b110801e0800851003444805099d57c007608049550006488006034c2c00420803edb05aac880303075d8001e080033d0762fc801a0800c77929f38802e0800e7d0034bc804408023b1000fa480721cb5c000120800b111167dc8036a00db00006080069d0107fc80183f7ff400120801aad03f050801c285708006208002577457ec80340800e2f31e35480e00805b8702eebc84cc02e71c03b6080102b0a2998800a16bcfc002a1de44000380803ab7003d90804603f5340012080079f7b62a080200281e000ae79f7ec0018138a34003cc5dbbc0046,
  0xbbaee0001e0800137080037104464d00301399a40038092db9b00002c802e08009a30ab018805a08013f30059c4803208059f3001220802a0dcbbc001c0b1a44004a080020b07118080580803853003bd08044392ee801da1369e400180812bed00022c801608001b714d3188048080d36900220880067216ec000e047380005865c43002940858f3100007881a6083c05900020c836c08021730159bc8004080045d142494801e044040004e100000b1f16ac8012275b80001401ffe8000a080c24b000abc80180252b4000c0884fbb0000548044080026902080c802a126f2000400800377d9ad60805a062e5c003e080072733dc9080540804fcf00fab8804009c378001408c29bf00002080286c98d00018080026500fa208084099a68006e08005d106b8e4807894b554000a618948003008000bf0589c8801406ab7001b029d2b000282b99800018,
  0x99d6940052928458001e08040a9003b04802609ede0005e080015b00bc4c803c5bf2b4001e08200b3000f30814a081715f0002c4800608164750004b0802a4842cc006e08001d30410608012080138136a7a480220804ecd006e88800e0800f5936721c80660800c6113a5108004080050b0306188086080c39d0002a480360800fd1000e90815403118803c258fe64004008012471964ac817c0801e0b016064807c2269bc002608001f7011b4880822d1f2c0018080006d040944801a0800853c68900807c27df6800080803611032d5880528f3d3c003c0835e0900017480260cddb0002e080655700e6c480060967a4f00001880141cba00001e082268100013c800407fa3401c403028c005808003c706b4b4802c02a3c4007e0807c1b00ea50807e0804f0700050c84240804751005a9c806e080010f08001df0384d100640c1128002608041bd00052c801c32984400020800e3b007fc080d0,
  0x800017080002b1a7f010084097e48001492561000d60d38b4007a08004b1c14d50805208062e90010ec80021449f80030080a2c5000328803a100002f736f2c806c07b66c000c080005308005170349a501d01654e4000a2b4bb001fe42639c032408035d504e15c80e06743bc0012030e08001208003fd01217c8036020bb800700fdcf8000e0838bdb0002ec80d6a77cf0004208000f108001fd134e15003602d9c0013e08008ef006cfc8008080038b07cb4c802a08001c1011620803008002b3046880806408003b30994c880365a9f5400020801df9005e788004080b807002c40802a8a492c00aa034f5802aa0ca59c035c0803f3d00068c80e80450cc0054080903100c2948006187b78001408fdbdf000020802e0800f31000f3c8072080008904f9e080680800b9b009730800a08024f7000b64800e07802000420b7df87000004802408016e100854c80060c1b38001e,
  0x10739400380800f5b00de04801e08070510009a080b80813373001cb0801e080bfe100a4dc801a080058f003a00807208003a90079648040181a7c00060800443051030803e08002e300805c80040800b6500d98c80d808034a50119f480129f6eb800d20833d0f000114802c601e8c001e282400000c082a8b3000368803c82a3900040bfc1900006129aa4001208006d3baffc0803c1345f8009208334b1000374807e08115eb000d78850809f276700001880fc0802a9d00066080e0571ea00060080243d0010a080060804bcb00044c807c080a09d0006fc8060080096b02cf4c80b42bbd440012082e5d9000630801e080298300a644803e11faf800289220980018080f65b00040881160dd1a4009c10ba540006080569b0036588064080017b020a608062100009d12ed348058080164f001fa4804ea0449000381bb1a001f208010a500436480580804a41000bf48002083e7af0001488064,
  0x800c0b0048bc804608026b300762080f01179c00002087c26500005c80345be2f400060800a9f009fd880260aa3e400100801d7d006bac80d2080035f03fbe880301fda48009c083cbad000060800e21a2d4000c8c446400a808054e901fdd48076080003d04407080d4080025700f328836603b13401a408092f300c58c828808002a50089bc801860d2140040084d78f000054803eaa3e580004834b10004e76ef54002608117ef00011880e408000a304d90080460952d400180800959563364804830a44c004208085cd00465080623194d4001608004c70030c0805408197cf000978800608000f101fa04804e038490006008bcde3000030809261a954000a0633a8002608047fb000c04801608005d532d48080481233f00084080109d00f138801e08004ff03c81c8170059bac003008007eb84d5dc800c901d2c0150080127302646484b4044e2c0060,
  0x2fb87c0016345360002a080d5c10015fc8018080c1e70011ac804a0801391000ff8805aa0663400a61d2ff800420804c150021cc81b8081518d00048480be022e78003808020b9026e58800c0b8570001241b2d4006691dc20001205017c00820800fb320983881b008000c1090f488060a8d4e80066100001138bfbc8014081344700062c805a31cdb000a802cde000700be8c0000c1a2d28007808010c900aff8800c0803ba7025560805008019ab0009808012084b95f00007c814a02562801c801d79800d20804bbf0079dc81ba080163d1c21e0813a0802f05003d3c822c0260ac003e511f48000618ffbc00160802c57004560806c047ef8001a8a241c001c080041b49a31c802a080006d171828805a08036b90024fc809008024f5021054802408305fb00006c805608012c10229c0802a01e2540028083def10000cc8062081b780096,
  0x80001d130fe08074080692f002188802808016cf00a6f880c009148801f80800d130029e880e60802ce9002ee4800601d06000a80803a5b004630809a24dee4001407f7fc001206bad00034b6d67800740802cb30020c0808803cdb0008c08000d30307d8809c0802881021520801806119004600c2a900012080055d03bab4803028a94c000808018e50061348022080f4bd000318807e080040702793c805a2033b8005408000650866408128408a10000c2573f8006408006bb00537081a6082d9950004e480120800d8100ffa0804e031dec000a168b10003c1ef288008c36082000a20ac864003a080b8f7000dc8801a0a7884004e08002cf6b7c28801202498c00040382bc008a083ba430002b881b6082a4190000b481e0080c8ef00792c813a576ed800400800b11003d38802a08001af00c42c805a080035b02a030802008000c701dad08012,
  0x81eb2300027c801835a54c005c03b564001c0805c4b006a5c805a378dc800480804801000d68808a0804cf100af74803808038a700a6b48018080026b07db6c802a0f9490000408005c9095b98802c08061c7009950815004db3006d8081429f0029e080280801b830694b0800c5562a8001a03098c003408008335cfc4c807808001c105dcb4801e3527d000262b4f5c001003f564001a080cc2b000410800420eb18007e080004f17d0cc8020080014b03ebc480a002c82c000808001af24dc7c803a63ea7800062a19d400260806f610011f080100b86b000428a3b7c00440bd3b7f000004801026aef4001e53296800181fc3c8003e0845f2300031c80100800fb55cf634809608007db06a3b080180803605073980803801be90009003743002980800d1f0caec081265dfeac005008029d7000a94802808001d3012e3480661b9a38006c,
  0x80139d0139e880a808011f51e75c88048a01ba801428d95f4000c0800c6159cf64803601bf000006080e0e300041480061ca3b8002017d758001c08173a7000690801e63a0ec005c091775b00004c813e080041b0203008264080022d0074c880de08007cf077a2c807c0800a49008514800c08007e1004164800e045c7000061c78fc00700ec91c0012258b4000de0803e4103122481d6082de03000148817e0800493003c9c800821e53c000a08005e7afbd988050080059f01eff8805808004cf00dea8806808b287100005880360a093c0004082dfbf00078c80ce815188000a08560350001bc8066c3e44800da08315c7000554822c080d8110012b480c236afa8006408003970129f0802008007bb047ef080187c2be000f40808ce300406882484e51280256080a81d004ac4809e0845b81000080800a08002b3046254800229ad880004080044f01bde08056080046303cc1c801c,
  0x80008905b8808126263adc001e0800a63002fc880060800ec30110cc811e080029571a8708060080085181399080fc080110b006af8820a10fe24012c0801433057a2c802c08041ef00101c802a0202600012a8fe2c00240800281080033d01a2b500240820a41000154800a0dc0c8002c08100b5000d4080580808cb10013508062080062f01543c80581362cc00680803b21014eb481ce2fe4b0014e78521400c0080017501665c800833947c001e6fb1c80078522c880028080263b000d68800208adff500008c807008002f501e93c806e02d6f80214084d38d0000608012111fcc01a0080d96d00082481562e04f0000a080015b03c654803ea56a00002e080560b0076148032080224f0713c0800acb80bc007e0a37d000561db76c0082080ee7b00078081380800097161910800808013f308fc008076042dbc013a0835a4f00056081240f1b480006081b36b0017348032,
  0x803b890005888104933b20004808032b30006d080ee080448f00d38c809c198744007e0bef80000e080928d001a5c800608008adb1a9e8800a1a8a1c007208a96000600800d850313e080364ade1c003881cab401d20385e0004422b4b800242490d000f40800199076c9880ec08208b7000070800a08005fb00e1e480907b200400360802b270097b08182b22d940156052e4000a20813c690032e4802e3be1a000861500bc0024023f74000c034954001e080051b041ac8805808031f7000af880360800e2748045c806c23a30c002a0805bfd001a108110083339d0000b080186f052001600e33a0000c08007450067c8804e0808acd000474809802a824006a1967b800e608006f70088b480be0800bdd0355e08270080040f0087c0803c081653d001ea8802a0805d95010dac8074080d8e90033f4803c04c1bc00720800409080067f003c110018,
  0xd617c00060c2e2000f8080397d01313083e809bca0005008000d3013cc080460800cf1031674800604fe18001a08035bf0045ec800a028320000252a704001601fd70005a0804a7d00171c80420800c6104bca8817c08007e1266b00800a0800e9b03d20c8050080b0e100116c8012066a4800640c8e2001260aae44f00000c827e073e3800041281f00026080442900056c80245ed4c4007e86228000a8086bb45000070811e0806b0f01c704810a07da2000a60800265016ecc80a808140650001ec80d80c6abc001403215c0012080011b27b3d8800a1b88a4000c081069f0014ac801e08017e9004f20803c09ebf80054b235c000140800dfd000fe8801e08009ef0e80f48010084958b00048c80380a0f85d000014829402dadc018a08002f901209080360800d8d6a9ee4800e08550a300006881025383c401ae087ca800bc1103900004,
  0x480380004080001f080014b0a854100b6080024b04e0bc805a0d6ee001a40abc0800221e240c003c18777c002a0803fd3006f18809080ddc800920814ce70001f480220aecc0006e51b3a4001c0a0293d00000c803808004e10049dc8016827670002a08013df00d7348006c37230005015a1b000720e771c029208000ef01baf880e6184d2c002808009a3018a7480c2082a6310001488364083c43100012081c208001bb008c7c80501812f400109302dc000208009fd002c38802a0801633027d3480480801843000cec800a7e3ae00018049d7000d2019e54000c080058f363b3480140800d550098448078080020b080070900f2bd000a08001cd00ecb8816205fa2400380a873c00ccaa3fec000608021af1571b0807818e4800022088151d000084804a08027350f73a8801808d23800300886f2d00002882a0023128001217573c0004,
  0x803c1705cb988050080007f0752d880a20801529002b9481d81bc0fc003201d6e001841f1838006058c9f8000cac0080002008162c5000740800a3f83f40002078338003608003550078ec80420800551026a38838e0b8b9c00743075140012662230007c081a16b001488802a2a22d400362011980032081d0590001248024036604001008002f5004e0c800c080d3eb00320480480801a1708ac848062080aae900106083cc0801ab9166438801008000df080031d011d7900507c78880066705e9c0064080474b0003b4807e396a380038080276d0014d8805e080f87b0004a480062cd900001a0c074c0090084e2b30001e48082080134304a0588030080028d131568815e0800d8d004a6c806ca1defc026a0358a000460800d8700318c80360800101022848803c080091d0e87708020080262701325080041d9aa8008403a02000b408002810bce0880f8,
  0x35a2800120801c1916225c805208003cb075ea0801a0800455354ae4800c08d5c47000044807013998c007409a13d1000014800c091630500001c804208001cf3001f080640800209007758810409a217d00002080fc0800e09034a08805e0288e401400800c77004b94803c083e13100064c80940c458400620915f8700002880522b4dfc00500822d8d0004cc800a08000c1028b308096226c8c018c080065b0741cc80f2080040fc6fe08803c087ce6700019080dc084c23b00043880e425ffb0005c08d3d45000028801608001df89898c8024080052901c8e480060c4cc800060805f7b003da4802c0800287bc16c4801c0800c5b0c0b04803c080130d16cb8480924fe76000e8084386d0002d0831404d428016c3c66900030084f30006e0327440022080083f00b970804a0801ff300104c8046081e04900111080ce29d044001eaa4d78001c080122300432080021e09d4003a0801faf00706880a8,
  0x5c3ac008ada78e80014108a1000220817afd0000cc801e08000a708f790801e08032770006fc807855ac7c004a09bd50000a080d279000d14804a08003a10075e880120cc25404620802e6f000a6081fe0808bfd002e9481c23099a00006080795d00025480223f38d0003008000df0d24b0803008003470299d0800e0804dd7011c2c8010080008308000fb0de445005abea5e0001aa257f4001808008532a6184802e08001cf007c20801e0cc99c004e080563f00532880205cbf18001c080a27d000330804408011ab001298801836357800100828aa1000528802c08002330284e08004062208000e080b4c70022cc80a00b8dc4000202d5f8004c08001fd1807e0808a27f6e4007e08001c10f927081c80bf7c0026a11eaac00cc0800419015e9482c408000fb08002a5015a2d001208021b5009528801a974584006408008270030248032830dc8008aa3f5140066,
  0x804a3900111c801e08b2e610000788008038c7800068a952c00180802ac50739e48052080a3550009d8806e0800c6d00391c8064558ffc011c14a25400365f44d000b8021c60001e06e16c00446798640052080349700a968855a08012bf39d7148102085b10b0001408028080008b032eb0800e0262fc007808016e500730c805a080c317000130801c9535c800140819a89000fb0802e2c62a40006080074b07ed08802408002693751e0801208023bf118314809c081a73b00069c801a0865aa1000050803a02e56c00244fa6ac002608013eb03f628801e08334fd0000bc80700af83c00ba080269f0703c880262b009c0004b39d9c0056065f9802b80a72a80012af0dec034608f958000842c89803ba3faf6c00a60819d1700031880320800b9b0013348028080003b080015d06bd0d00184a4dd400020805ed9000620800a32172c0030,
  0x8ff5630000248234080f421001e6c835a080001f0d9878803e08002a100edd4800c3d81f4003608002950b26a8802208129830003cc80062daba80068443f78002ad18b7c0024290cfc00160803c65001740804208072f500ce6480aa08bb25900008880280801e6d113bf88066080d9a90005dc802602a700004808077c5000410809a0800acf00333c800e0806e3b0003a080040363d80014032950008e9672fc001a056fe000164b4e6c0050b6a41c003c76f634019608069d300045085f0080050b13cf1080285ed100002c410248001208001c1080020b0c9785001e022bc800d00b0d48001a08d13c004208080ad00037080700807a15001dd0804e0266c4001216cb30001e0801dc50baabc806e0801a510f6208805a07e7cc005e08b368000c08008a50298508008024aa0001c5c2308006c0801c09041b50800c085e9f9000078805a,
  0x4c45800aa080b03f00046480060260f8006001f01800820801567004d1c80206fe29c000a0800773004980808c1becf8001067d5f8004801b648006801c44800d6058884003e080047f0328c0800a081511500021c800810496c00340ae63c00780800edb003ffc80fe0b710e700000880040805413003540807a036f4c004608003c71728c0800e0ac8d400360b50e800cab9b89c019408000f1080024b0853c500cc0309ec01963c06d801160811395003164815a08001990129d880b6282ecc017e01f29000a80810e8b0001e08032080240506af7c801c08ebf0100006c800c09c14400620800f6b10b1a88060081e4610003b88022082277d0000cc8042080384b00dfe080740800b6f006ab880340691b000623a2d34000a2bf548006808713bf0001588018080c029000818805e832cbc0038080fb8f0041d4807208055970106e881d2,
  0x8004b105d7dc800c5145a4000604198000de0d361c001808005bf006db480a8080259d00923c801041b38c004209216000e608046df0010e48256064f080014080fa9d000100808a3691c4004e08002a102d8308024080739f00ef78800402f7000048087b5bf0000f0800e04a83c0040163f7400ea080008906d20082185d0cd0002260198c001405c6ec007809ce6c000c08078530002fc802408004ff2f7b8c801c0802e6f049a1c80360800d2b86e410815050cf7000b605b694003c326194000a28b6a800262329b4009a0627d80002108cdc004c01de5c004e0808837002220800c081000f005118803250d85400be08002770ead088072357414021208025070023e084f02505c000b609558b700001480300ac5dc002208126490029d0804e08867cd00012c800202b1900016081819700018c8036,
  0x80943c001202b4b8001a0800de500adcc800a08060bb01dfd08018080b1f1002340800c2c2c38002c08006490a23d0800c01d3f800280800565c4bdc88098080c349002f788028564fd8000c08ffd000ae034944002a0803e1d001860806e08016a9002b348004dc97c40036080254b0c7a70803c08004c7026538804208085a900327c8038080ba7f00058c80461dddc8006c3dd280006025f8c0002c0817d0b0003088004080180703c42080aa080f7b10002548160084f54300006c83b42a43a4000208f800f00002080a808041cb022d508016ab83ac003612e8f8002008813bf00011880460801511032c1c8054080050b057b6482c60557780010080036d00acf8803019c908002c0800d03001a2080461c56fc0020432e14000623ad480034082a0bb000120800208005810dc2a480126e3ed8003031f26800120800c91497e94800a33f1e0003e,
  0x8370f70000b8804008000c1080013d2c94d9002a080848b00b2d480200802f0b06e42c801e0859e69000178802e09dc7c700000c8090080045d004a7c803e080505301cc90804208003fb00b054804ebbe2f000340828cc3000bb8805476fe00001408032ed007768805409287000067716bc00d208324710000808042080065300f58c8604114234007a08049370016008066080507101b28c804c0801bd71141bc808c08021b300727480045ef4dc005005c2cc004004089c002008027730ac15c808a2adb38000a08091990003cc803c02300400381d281c005413723c001008062dd00057c805a1063b0000e08042050003dc800a085e883000060803608000bf09d17c8032080035ba37650802808014b100edc08096081b3950000e4802008053ff0002b4803c03c8bc0030b663e4017408017e9054e54809608098050079e88090080012508001fd01a43906120bc36c0076466338007a310b2c0034,
  0x801b370a40bc800a5bbfd80018277ff8005408005e70c0000808425b9180038c2030800180838b43000698801c027ae000300809c7f0003c08008d94e3000404b117000420803feb000804801e0911c670000308006080062f02cacc804e080097143ee58807a1de1cc001e08000a3057e988040b6ab5803d8080006d08001611b99d900b408012d1006300820008006ad05b10080d010a6a000c608af95d0000b480fc022494000608e39a10000308038080050b01e560802408001d3085d188018335d6800400800aa90a58b8805a0801ae30de114800201f130003008003d7007c70800a0ef10c001a624ab800604fb6b8001e080120d044f8480340bc52c006208001916829a0800c62f248004e10147c001208a8c800840800469016d0082f229400c04dc0800a6f001d8c800c08cf8e300006480220800d8b059658801208071ef00441c8050080411101621c8066,
  0x800f4d007070800608030d100140c804210be60004208029ed001ff4809ab7f498001e02d57c002608c261d000020807801cdb000160826bc1000414807408001afacd56480040804d0502dd2c8008080007f08000f10395fd004608007b50a0d28807e02c5bc005408001f300ad94802002dc640024080528100067c801c08e79b300006c805c068dbc007608006d3002430806605e77c0590080011505fb3c801e2da56800420f10f40054082bc3d0000ac806a080010708003fb0232090002c267dc000c02002400f40800e6b01aeec804208019a3002040802408005bf07ef18803c0258000014384848001c0804ec1000ba080ba0454bc003807ec5c00eaca81e800b80801c4b0008288002297764007cb3d48c006227101801cc3f6d2003020df49c02a618c3b0000446a8c80014c749200024080001f0bd35880222fa0b40014,
  0x8fc388002608006a1019a3c800a08001334d8de8804a02a124003c337dd400040595a4000eab0a88001e0c489b500000480662807e000040834f9f0001c880f2085d9c500008c80c00b8b4c004c080032b01d5d48098080023901bdb480ac08028d5000bac83860800b8d0305088360128eb8002e08064c100117c8038080134300611c8034ac2324007a080092b00f22080120801e3d09eb04801c08192b30007bc803c086894100003c801e08007c947af908012080c7f9003984801a08003130393e88018080011b06fef88022883d34005608097f700d678804231a624002208a258d000090808463bc58006871bac8001008011470036d88012080179f001854801e3dac580024495a50017a080771b009bc4804205aa380096082d21b00015c80784ae2e404bc0803079005a3c811608028670394e8804808001391e5b18805408f9c00018113f30006608040f704db0c802a,
  0x6a5d8002a72198c00e65ecd68000a080efb300024c80300948f4500000c803e050b2800244cdb00000a034044009608020ff09dbc08090080820009c08004695106a8818008065a501192880ba08000c1080028307abd5000e0959c8028e080149908d76c809c08005ad027104803c080d591000f7c8024084949f000064802202838000a40b4f7e300000880520803d6f000a14800e01d398003a080022d0a352480120800ffb02bb6080200802f11000b208094080006d07a0588036080035f01e96c8056175ca00018080130d00545080060ace7c000a0865b00012080321d01830c8042081d66b00013880240820f9300096080cc9ff168001208001c150f2d480f602dfd8008402d690048c0800407024d9881020871873000084812e080ce21000128810e08033cb0014cc81360833389000390807e08030d70a22c4800202a4d000600806e890002b08004080183b010cf880260827adf00017c8052,
  0x8006492b28008064067008000c080410b0055e080da080004f07abe48190093650700000c81a60800dd3042500803c073be8000a08001cf052adc803c08211f700075c80540217ec00145aa2a40042080120d030d48809c08001df017a708046080025f2740d4808ade28b00158174020014a10ae54007008000d3339e948054d9ffd4000c76983c00c6080006108001bb1864e10038022a5000600897b6b000050800c3820580084330a3000e2080013301728c80487a55540032080011505db1880280804fa9001488802a4d1834001a080033d00c58080460818dcf0014dc812601d8c801b8084305500053880ba14120c01a2058080000208670df0000dc805e55d04000423c86c4002c073cb400b208001df025380802008004e100524080461b1cd401b20801307002fb08018080364f00e660801c08001b7010428800808026290018f8802a059c540016,
  0x80019914745480040805a950002c4805608015670051e080360800a632bd3e480241994840048080838f0076e4801e0802239062ea0806c0908aaf00002883c4080020b3fd500800608001f3011e2c800e01fc58001e080fd55000344806c0800449054134803c384ed4000a08003ad04753880060801df50011ac803208f5a6d000038804c5c4390000808024d909886080d20823d950001348048d73f8c001244e86800580800125080015b00e719001428f0f0005856a84000365d92f4003207cbb0003a080064700f7bc800e036be0003026fc80001608dfe6500005483d40804f7500032c80760805d5b0048c0815c0802a650018d882f6080052764313c8024088a140076080098500db488014080082185d840802a0800eef3ef7ac80d0a1cc0400422f8968001a0801139000d2480180293a4000a080038b080052f0045f1000e08c373d00002c802a08057a10021e0800a7d27dc00120800347023fb88014,
  0x80078d4c7df0813a080614b01548480420805d3d00ae0880060810223005cbc801c05fe440036081d5e5000228801e08006fb37865480b601dbc00006083d53d00026c801e14ef88005206774c001208004273a8630800e0898e0d00001c80c408003b32d74f4806c080be150014c48078080582d017ae48018080079d04296c803e3685480024080240b02f7108004075a3800722aef94007808079f3001404801a46a24000e2080116932e77c80d208001070fcdc881e805b558019e03b95400a665418000325d407c00ca0800c731dc5688186080099b39a47c81f808000a723807480240802af10061bc8002080297509e540802809086970000308024073f080086043d5c001e46c1600030168a0000340cd158005616abcc002a080b2c30083188052143364006e080241901a3c8802e0822b8300036c80722912e803fc0e35e00014080dfb70002988012,
  0x801b83172118804008008f515cbb88096084017700017480d20800481022788807e341dcc002c02963c006a0801faf028230801e08000e901b60c800e0ce9f800600800ce5001e28803c080003b5615808154851f88004e0273b4006008000b50800115042865002408000f102b494800808003ad0f0ac480421b1ea000540803517062108805a0be200300000480186f781c0102160210008a027be40040080387d0100d48020080409100055c801c174c54014c0800053080064705d25504e60800e6b2d8260800a080092324fa14800c0800047080004f5627dd0098048d8400b2034da0000e0797a4000a080088300213080ce0802159000d84800c08010af0deacc8016423bd00060082b4150000f0800c0800713010098808408002810603f080260c90740042879b2000d69612cc006e080122302ba78812a0803bf5066b3480a40808f5300b7dc802808079a30003248086080016f48fca08180080952100026082c8,
  0x800d3d311b1080043a9e7800d80c15d8000e25369401260800ffb0d441080060803533000aac800c01b184006c6f6ca400660803e650012e880120801f49002824807c2099ac0080080376104ba3c80ee08001f70209108068081cc9d000400803008012bf01f5e080308ec6c0009a93ef4c0474080033b0800665006595018c08008cb6bdf54801a081288900056880040e8fb00114bc1f780038082f9cf0002a8803006e8180006296324009c0b2444001e08013d900b248803c2d4420001e0800239020314802808007bb5f0ba480300757a4001e0f2b68002a080198100198c800e3572c800cc080259f0006d0807008005b3140cd0800808727ed0001c08060080018d025400800605b5a40022080440b04767080ce1d5114003c01fc8400841efb740016080329900751883920958cc000a0809f3b0009f0808c080146b003388800650392c0042,
  0x119114016e2c9ed0003c085778006408018c1150f908062081a177001fb48016080007f67a70080200803a13000a40800a0d5a74000808001b108004b10283ad00282bd004001e080076d014190800c4bb538005c08e9585000040814e178c1400241215b4009002724c010a080071382b4b880240800f43002260802a08018d700e8b480701fca1c00540804b7700483c806608002ef0723a880727659b4003623eea800f001ba68002c08008f5013a3080280550e0000c0800b23c48228805a0801fb500294c806001feb400962ea478033c080030504be70800eb7022c001e0a8f00700000880840800293038390836a252ef40048080a1ed00eb14808c080333500689c801e09b398001c0800d5523ca60800e07aac4002a0910d000760ed78c00b00802ed30018bc800408000df080022d0113350008080384103cf8c80361575e000642938380014,
  0x3c2f800841defd00024054bd800ca080010f0546b480661954f800f208072e301696c80e4bafe6c003c0803eef029e24802e082a8c9000a98802a08001fd02cf4c80840645240084080016f2192f48024083cbcf0003fc801808003730800907004b85001a0800b7b0175e8801c08000590800133118f81002c0a67c800467a44ec004e08000178f8e00806208001a3c8da9c80340e92140066080093509946885ba08005a70065ec801e0805cd10038c8803608556af000034801c080026b2b78d4805c09a4e40034066264004427550c001c08000651764fc803c714e04008c0e41240004438f0c0054162cfc004a08349970001008066ac513c002e0a47180036055cec010e0801669014d90803608001cf08002a502f425015edaa2180022080346900b3ac803e102418003c074e90005808001e700f540806c0801a4d0039a8800c0806593000570818208063670058948420,
  0x804c0f003bc0802843473000180800b2904e3c0807401ac680006080a4cb000cd4809a73f0f800740803be3028a30807c0800529003e28801808001cd09ec58800c19b6f000061228d4006c080793901a3ac803808e02cf00001c835a14c1b800de0c600b7000004802e08000ef04e9308026053d14005e0802b7b089ce880080800397c366f8800408021dd0054f0803008003b901bc308024081518d003468807208015d70e871c8012080690d00708080188fc8b0009c6479b80026aeedac00040804135043d1c801208005c9033ea080500804c55002300812c08007eb05ecb880220800679006534804e85f42800de08005cb003c9c80380d8af400840807b3b0002a480dc03e55c00bc02c8e4042c084069300007c80162ead6000201d0ae0000c08017090b52b8801008002e7680358807a081f64f0003f4803a080058f008700803e4968f4006a01c590000c082bec50001688050,
  0x6b0168003a05a0840008080013d0197e48022068f40003208e55f7000034803c08002a1010204806002ec84003004524400424409c000180801391003ef0804608003290086ac80320a22e00042b88e9c005a3ac6780042dd4b2c00640e71440078080009d2210dc8110cee2f40048812e54006c0302e402b00800f5901b24c831a4afa70000a0800be1189abc8006470e50003208024d70017fc80163111600002db857c00301aee14001c15f8c4006e03d29800700902c61000048807e06a56c001408ceafd00002c80c408007cf001ecc804e061a40005c8f712801982ebec8004e080096b6d34cc837e3305c001f27c2c1c00160805989023310806e082a21100091c801008000c7080011930c6cd000c08121b70000e480120800ddb00e178800c0803b21003c60806017616001100800151052a808120,
  0x20ad6c005e59c9b8006004aa48000e02569400480800e9b66f8b4801e069460002a988cac008e4cda90009065e83001ee119a440304080391d0051e4801a3455f800641ce5d0000c0820b970008b8807a080dca9000b6c804e201c68001e080038b007ff4824c0800fa103ffd48034040e54003c080041b046ee480420efe50002008000294a79508064080013d080026b01f42900080808eaf000b38803c08562cd00004080180801de100469080300811333000190801801df80001e080006105992c80280800827007a64805a08006490800779003e41001a01fb94002808005cf03c924801e08021b3012480805449ff68006c08000c781480081348988e8005e0802e1900b7cc81b608000bf08002b30e9b5100f0092734b00003082d60831e1f0000fc8144955e9c00620801f1b001838804608001070c581480260280c000480800071453490800c143648003a081be15000834800e,
  0x81c8af001c2c800e0808c99006898801c22ad300008083faf9000040801632c9f4008a8442000074080700f000b7880fa0dedbc0030081d699000fe480386addf4000a0801f99002340801a08a224003090ddcc049c16449c001208021130568b0802608021951224f4800608007450694a8806406b7300042080006b080095902360500de0804eb500afb080e40800a49de01988080dcaab8000608e84c0076080169700117080b001a4d000640800c8300d518805c080013d080038b01b2b101086f9bc0010809fa9c5000010800a3b5a34000e034600004c347c5803b0638e48008824a0c8000c080014b080031300b9a100320800b2d002c9c804e13846000160387fc00125b0a70004808007d302c100804e5cb794006608086800c008007c9021198823a0203040026cfba98005e0800fa3003b3480440801499001a24801e2e7198002a,
  0xcff4fc002e01b7b00066080316d00ff6c80080854c190000648070080032905991c80620f81100064222f1800bc0803853013670803464219802be080944b011d8480085b50040016148410001a081ad89000164800a08018eb017808809008001eb13efd8813e080043f00c33c8026236260005404a1b8001623b71c00140821bad000314809435bd7c0404080011508004a901d95d000a0afaa0001459cc480012080469d005ef4800ccdc904001e1cc0000094080017b034d58801412e5900042642164003c501b84001008010bb002e2c80021298900078100000d71d0a0801008174230004808042085139b0002048008dab5f4004c1225a4005422a514015e08661190001f083a206b234008a0801da5000b68807c6672600176253e5c019e08cd38000a032a2400480802bbd00060c8012080485b0071108006,
  0x807c6900b27081200967909000010801013a430000e08010fd00efa4806409bf56500000c8204080399b00ae3c807408018550181b48120080034750ce8481320801615001718801e08312230000a480040557ac002a08397490001e080480800f0d0045f080080816b7d00014080760801a110011ac8050107c74001008053e90053f4802604212800fa11d204003c069594000611b7d00050290c30007861a3c00048badf10001e5fe5c400040315b4002c080e8bd000584800a080018d100b00800c080147502a0a8800c08000b308004bd048cf100c6080481300b61c801802a84c001e1a7f7800aedb951c0182bb89e8006408014d5023d90800608001012325e48066ad71080038026a280262cd86cc017602016801e00f37a8004c0800b8d0028e0809019fbc00012780384003208011fb001dd8800c08010a3000fe0801208002d707f8648018,
  0x8063c5024798801408002810f6f4081023a3aec003608006d9002450802e04efcc005608010691459b880ba08004eb0069dc80be417af800860437fc00a05e1934036e100001f5260d081ccc3e1480014240250001c3530b8002a0804a41001d0480ce1985d8000a0801a170026dc801e080c07f0016388048039378003608033350009b4802c0381a4003c08352df00004c811807a37c011a0801dc5061ff8804a19fd3c0006250288003403a7400038446f900046080826f001a64801a11dfb0006a0380f4005c1a87240024a8469400cc0802d710040dc83460800e35004038818601abbc0066080022d04dc4081225c164400586a56e400301c9f2c0032172238001eda240c004608036e9075b40803808002a5c3347080280802069175680805a6382bc006eafd530012008003cb0112308030,
  0x826c8100008c805e0807589000d688006080021d076854805026ce9c00040800a570a4ebc801a0801fa50345d080720800455027064824a08035a100ceb880660800b5100186c8048a95624003643569000f6082c8d90002dc800820af6400343b9d24002c0801cf908f0cc804208005d501d3b08060080079d02c33080660a69fc008a080017b4945d082e8257300001c486258005016aed800240946a000280800095080026512201100240fadb8004a0807e6b0003dc80180816cc100083c801c08006b901ad9c8054088620f0000848054096a9b100000c80e00d2c04001009dd94000c05850c003c08018d90a242c813803c90c00bc08095e90036c480d0080555b032e5c8444085e1ef00003c8008024f4c0036080401b0026008010080ed55000a20802c08012bf001d9880068f567c0006080ea5f0010d0806a08001070b0cac801e080065305cb2080140801ab90020a8801c08000ef07d400800c,
  0xa1471c03240800773239e04800a080029501d478801e0801feb0061748030080010108001b719bce500301392b4000c03efdc0042084f13b000030803e989e3c002a05548000b40802a55000dd8803008001910193e880b8080238f002ec88038080872f00039884b0080014b167c6880908863b8000a0650ac0006960bb800140800293005d7080167bf57c00243a6e3c000eb5d9800058080151f3281108018080001d1228e080120800161073734805608e237500001081fe081ab4f00145c813602e788006e080160f001c0480a00d1214000c1f3614004823a684001e9b1d68000c09189000062ce8cc000e3fc6f8000408007c3070b608006083942b00009c8012080ac8b000b108038cf53800232080115f01011c83b6080045d012070802a0804eb3008924802a080bdef0001d8806a99f87c0002081e595000170801c223968001408002092a35f0801e,
  0xb80fc006a081d861000240800608063770028d48006061b4800321f6b5c00400802e6f01b0fc804e01cd58004455b220000491f9c8005607743400182d052c00640803d75003dbc80180804c0d00042c802a080059f04cef08008916820008425ac380072080574d0076e4800a56e0e000420801d35001464806e080018d7eec808030079de001124b626400440800f17005a8c804009e72400d808009ef3a71548026b3bb8800700801645042108822e1d2a1c004a080031d01955880842b20e000429faed4003608011a70044b080420f1874009408058150018cc815e080064d1f7978800c01bcb0003428fe7800440800b65003ac08090080275f004de0825e4b93bc004677ff88002a080243d000ffc804208013430ee380803e08018c117078c80287aee3c00960800883031d58808408001b1099180805c0800c91063ae88042,
  0x5abdc0008080015b45694c807208017f5040ea0800a0c7b6c0024080060d21c21c800e095968001008007c912bbc880b408071fb0193208036080013319ce3c801808c1ca9000024804a08009d9017e70804e08005930a696480a8082388d00010c8138080e963005b548160099c0e700000c8002046cf000289624c00054849d980020080006708002dd02c85900fa080075501692c837a0814fab000cd0805808010b1006fc0805c082a3dd0002f88012077c2400600800cbb16729c80364250d8000a081990d0001bc803208004252faac0804c8463d8000e48ce540138090ac4000a0800b1b063b2880440eb700000c121498002808003fb0af578803e027cec001c025bfc00120801ad5010740804a08156d7002974801008068990144b4806608004bd0a08c0802a080999b0022bc80060aab20008c0800d79001b2880f008059ed011138834c0804d050171f084d09ad65000365100440018,
  0x8f3d500012d7acbc001808f02c006a080064900796880306ce3b80014c5f3c000720801105046594803402520c004e0803e2f00bcb88008088aadb000028802808024cb02faa8803e08003b34fdfcc802403fd0c000408005934050fc803e080e2790001d08046080bb970022a4806208d7d6d000020801608021c1031b0c8038080094f005294801e080b17f00a20880040813363001c80808c0af85800f404c080006e0802383003b1481d208001f700e7008194080fc37005c4880ac03a9800200080035f0059808034253998000822f8c8007011f3b8003c080047f8b2570800e080158f00166481fe080b0cb002bb880040804289000e7080420800347007d4c800e080076101d770809408000c508002cf013c69001e0803cbf000b048018032a6c00620808edb0086788012080d4e100058c800c06427c007610b7b000aa096d47d0000148460080008902aa44800e146840006a081c47d001a04800c,
  0x8025010009c880040832575000540801e1570bc003803cd2401000800a81005d0c803c080afab006d748086080006708003350be33100420800c5f04732480340b90c401c41451fc0222100009535879882288711c8006a08034c9000c248048100002fd330ec803208012290b7ac0803a0806ff50005f48054080327500a9d480800800d550329ec816008029750005c4802008003552c75b48012454f00006a2ed96400061273e0002408030290217c880360d362c006c08a3c0900006c808a080001f18a380800e0801e2b01e2cc800a080c1190001b0802408009230031388026bdd844004208014750c10588088080624100052880081ea2e80006087f853000034807c08001df570564806809676f900002c80f6080078d00a4488018087e01f0000e8801208004bd008da480643eced4076a744308008803b298003c08008db0055e080900804fff00e1c0802a029874000c07d0040030a60eb40002,
  0xa5b9c002208016f9000b10800c0800059080006ddc3f990002081c9ab0009d4801060fd2c003608004cd358368802408005d10e9b80801e75d0ec001a02881000120800a1f00202c8028172644004808002a507905c800e0815f97000bb08016520bfc000208032630256408006080a80b0038ec801804012c003408012b5003504823a0925e690000188068080128f0040a88286156f3c011c16603c038e12d548000c9f2220002c081388001808021350164c88034080011b03165080020200ec001c0b3a240012080040f57801080200803229000910805a0f38540012160f48000a08002cf08003fb00f48d009808008270032b48040026e8c017c0809b270006d480a0080792b006204813204c338002c0800d0300224080d00803e1103df2080120800025080003b2678ad000c485f040080080157d004e34811a080569b000fb080ac08007f7003018801a0804ab10101e48040080dd23003c9c806e,
  0x8001f70180e4806010f9d40008080d2c700805480421c4758002a0c65fc0052036cc0002a27dbb4001a0539080054080023b00b4d080a00803bd70265508024080008b080015b077bc90020080139d001258800c08b78ab00007080043cd6980048912be8003c08003ad02e860803e08024cb0406e4802a0800c0702a79080360d9e1c002a0803f3705e79080840802033002e88830c2fb97002320800d210ebd94841a55ebb8001808016331d3dd880069164940036030e1000140f4918000408005b3005e808096a01d540032046a30001c08079670013388030056988001450ecd0001808008cb7f2700801e089f44900001c802a8699f000060e0704000a0801c81000c30805008005bf021bb0804621d5cc00900857b8100006c805006a294009c04162c048a08a71cd0000a8836e11623c011808210970000b48020194684000c,
  0x800eb108ed1880520812cdf00024c80120d398000060807dad0002ac802c0809007001bd48010080005304d2bc8006085b22b0000308032080485500496480d6080017504356080320800161080030102835500d60873e2f000090804e0858cc700003c82243ad1f402160800e7d002840806045be00009c0802cad093268801e0390ac001008001bb2fa51c802606f2e00006080210d012b3c80768d2ce80066093f3c00749a559c009015d0f4000a08067c10048c0805a0807bfd00f96c806e08022e100f6108058557a00014c11337800c60b9d4e9000004800c080123103400c804c08031c300b34c80260802bf303602080049070f800020801db70abe0c80225fd990005a4d688c001836e39400780800a392d13a480122beeb8006608002e707886481500803afd0213e48006bc4f6005d8080010103d270801608101ed00027c805a0800c4108aff0800c0800119016578802c08058270030a0800a,
  0x80016700d480803c0800b2d004628801608146cf002e7480200800f171d193482fe080006d02436080fe080c037003a3c813c080096b001d4c8008080135d0037e4811805dfcc01ee8e6f3000dc0ba7f8000c080413503aa40804e08203db0000e4800601b018003e0812f2b000104801802be14000666a4e0004608017cb00909c805a03eb20002a10b48c0062080022d1d5bc880046121800044085fd1300003880c60801d41046384803a08f93a7000018807a2e598c0102080004951410082c87bd1d00032080ca8d000adc83ae0955ab500001081980800e87001b808034080178003c0227a0002a080064100249c8018081938b000ccc801a08006c5009b98802e08004bd004b3c800886f3fc0046080139f239bb08006088ace500009c801a5133d0001808003d7014380806408016e10c4a588012c10974008049190c00b80b0e44011c0bb2dc024608016a9290ea0800c,
  0x8001c100cfa08136c031d4000c080006d08000b52b665d001e080abf1000420807408013c3000fc8812ccc6460009a06e8bc00b02cc50400720805efd00087880220804681010aac8038100009d167ec480300909dc0016080017b02584880440287600058076a70000c082473d000108800220e21c002e0800f5b0e69888050080bc3b0003988016041e44024e0801d6900bbf0802402dab80498071858001e087a22100010c80a09bc34c000e0800d8d493ac08016080476f04a484802a239ac000d204ad9c002a803d78002c089c90001817d94000ba0805e490284fc800a080b5d5000a08805608016cf00487c80be080c56f004f50805a86dcb4000608018eb000ff080180827c9d0002a0802c08008a50cbc48800a7f5924001e08003fd006708804208010fd000d14800608047c3008ef8800c080114704e81080020d80d4004e0800139080059f01375100ee08229630003fc80aa,
  0x10c94c001206685000340dedf8006026c1780002094d0f500001480462a7c6800780810751001d888014024220054003e5a0024a080354100e57480780816a0b000384804e080002f08000710f3e41001a036d64001032ea4c0026327f2000340808143013038806e08000c10240a4802a08115e7001588800a0801d9506153c801401a7c400be080fa250004508020080020b30925080ee080015d080016700c385008021c62c005a0801763056180801c090dd4f00004880ae033aec005a78fbe8007a1b539c00468a65b8004e0800481123ef480060832e6900009080540801273000df880440800df3016ee0800a30b5ec009e9323900016de2b1400c608041bf001488803c25a22000140800a6309984880960820f0b001124802208006791a0e3880080806e330003e8801e0800bcb031a9c8028080001d080017b0a9ac5000210001b702b0d8820801e138015208bedcb000014802a,
  0x80729b005554802402c3bc00520803325001b60804e69d584000202ac8000640801c8b10cc6880020835b070003bc80646c2a6c005608005c900dfc080ca08022f709bd54807803405c0006080240b02811080020800fd101eba4801c08000b308003d70208bd000c080006d08002ab0340bd002a06d5a800604bd7b800ae0b2ddc017addb878008a08000d3021b1c80aa08076db00ee108070080802101509080120800455020de48018080246700066c803208006ad092f48800a09391a7000024800c101f04008c0801aa706f7e48060081468d0001cc803c080013302ed9c855808405b900004c8024080a03f0012dc8096080155f1b07e8805e080013908003a901d6c50032baf688001809d2c80012081099300010480c61172c800160800ed1393b0480a808149ef0000e480420dab9800420811fe300030c808408007db0058bc804260442800960a5f6c003c081b6a100024c80360800dff0011e8802411a150000e,
  0x81d80f000358809c08387670001d081900800cf10062d08134050318001e08fb84b00001c80120802b4f003818801e0eaf4c005201d86800b008134510000e88004087a197000180801207632c001808001eb02a9e480ce086edad00019080120800e4b0fef8c80240801a21001a9c809a0814500014080010707d048801e080386500052c80180806415000364803010d204001608013d900237080f802b2a0004026e02000cc0800151086958805c94255000580807f630011a081760896140262150930004412d6a800040808a230026a0803808045d9005d70800408000490800347084949001a099af21000014802a02002000b201cd04006e08ba7990000a081fe543bfc00de08201bf0006e880f0080144d0056a8804e052f1c00b408008531ce544801c0803d0d027bf4801e3619500048036240003c08045af0253c8800c0b5a7000b4080003505f9b880980b2c7590000088186,
  0x80121f2ea18080ee15bacc0032080011b080047f0100c1001608b78c500003c80680800df30300f4809a02991000362a85d4008a042090006636840c007e0800ffd252f788018080063d024228802a080018508001fd03a6d5002c05327c00166f05400008080107b0035308034055ed801ee0beba4500000485080a3ed4500000c80020d0028004e0800eb70116cc803a045498006616e09c003826a2ec0096459d60001603366c0084083d3750004a4800808006c502e6e4809a08003fd08008050056e9003c63921000560800fa302c6b480a80be8853000004806a100003d16572080246839b800261e4b74002a080247f0a11f8803647d07c0030080026900aedc801e08220270006d0800caeb8580042087268f00008c80ee026ec8001a080036d010ec48010080004308000652f95a50036064e180006080125f0062ac80c006db2404e008315730005dc804e04e5100014,
  0x2968400100800edb09a59c803c080011900e22c82c0080179f00502c82d6080023b01065883ae118a54001c02d0b40018080015d011c1c802c080146b177e6c800608bb07f000020800408d6ded00001880240800fa3000ed080141cf02800540805e2700200080ac080ae0500034880200806f83000388801008010c92ac258801a0809b77000a7c804008012d1001efc801e3512580072038cf400b6b78788007c0739500084080adf5000e8880361a4c3c00360801de117ec5080020803daf01c28c800a080007f3947e88054722c10002602b184000a6d48b0009e0cd3ac00820802b7b0020d0828ac77554044a08036110012f8809a2933340032546ef000240800175014318807c07455000022cb2ec0028069b64004a25dfd80028632c580084080143306a59080501d551000460800821a7664c80085de0b4000a080051507d1c08020,
  0x8129310002ec800a1593a800d8219e28012202093c020408000c703488c802a217e580028993b8800300801a89016878802a09d961b00000c804e08311fb000168804408044a1001a80800617e414001001b33c00360389e8001a08009710cce848046052a5800480b5ff8000c080003d19b78080ce080292300247c805e06c1c8005008055d9001f788054094186b000020803c08001671fa828800a08355f3000624801e48ac980036080c64f004d6480c003ea840080093ee1500001c8600080166d08201c8126080a4210003e0805a03590c001001e8c4001e08008f90105f080180e076000440801f0f001b58803a7fea7400562fc4880046596b8c0006033720001408670d300002880be080011b03708c80188ed4fc0036080017b0226e080180801003120ab0803815e380005e57c48c001202d1e0004808009ebb264108002,
  0x80fe93005120856a,
]

theorem S0 : RSFrame.seg 52999906000000 52999906997492 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400010451054404515554511414515514010555441511545114514400014451150415115550415554511510514455455051545415511504410011411555454510444555514410515555415545154555455114554510551555554510554405411510455555555055505550151555554414555110415555555410445415555154551554455414511545514515514155555555515555555511555555155551555515555555555555555555555555555455514555555555555555451555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999905991808 0x0 D0 7989 = true := by decide +kernel

theorem F : RSFrame.finOK 52999906000000 52999907000000 52999906997492 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400010451054404515554511414515514010555441511545114514400014451150415115550415554511510514455455051545415511504410011411555454510444555514410515555415545154555455114554510551555554510554405411510455555555055505550151555554414555110415555555410445415555154551554455414511545514515514155555555515555555511555555155551555515555555555555555555555555555455514555555555555555451555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999906 * 1000000 ≤ n → n < 52999907 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999906000000 52999905991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999906 <= b) (hhi : b < 52999907) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999906 52999907 RSData.cov b hb hlo hhi
