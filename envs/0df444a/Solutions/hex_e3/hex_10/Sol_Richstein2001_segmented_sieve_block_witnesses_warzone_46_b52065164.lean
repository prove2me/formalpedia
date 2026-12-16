-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065164
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:34:05.903051+00:00
-- url     : https://prove2.me/submissions/3feeba29-30bb-4f5b-926a-8536123cdb1b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065164. Every even n in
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
  0x8007ed01fa48813623e4dc02880800b1106b49c82040de7d4003e081ed850000c880de01a974006a08169330001088054080aea7000240803816e890001008009d908efb08014af9048004608213e300060c803c9a934400743862c400220804e37027078801a1100440064466f2c003e08cb26700002080305000002872080c046019d34008601fbe800245e24a0003602872400be3a192801ee46972406040803db5007b6c812208017e1051550800408004190049f8803c08591a100021080980450a000060800065080018505da0d407004917c0026080056503cb1880360689740006082d56300005080640803dbb002d78803603326400140800b99005f6c80100366b400480800233a97de48026027128004001f5780038b8f448000a26fd54003e335de8001008003df011598801408001a50308b0803c080294700f7889610,
  0x21728001615249c00d2080033b00cc78802a081574900066c8026459c58001208000df38a61c801c080018503cfcc80c0adceec0018080184d00cd7480600801c8b0a9e84811c378b5c005e08010fd296b08801a84c5a40028080d0850019bc802c0ec3d400400801613005e14802a041ec8001804801800a40251e00100080010d0e39a080c222de6c02d61014b0030608007bb017b8481140d0b0400104d3c7c001808002ab3d3dac800208007db05e1c8802208008bd03b724804208039ef000d20803639fe1c008008041f9007ad480c6109c58004e0800e7506376c802a0502a8005808000430438d880068d1aac004a02991800340800b9b0731408030080a5a30020a0805a5587bc0014094ad3f0000348070144dbc0030aac28c00a201ef00015e47bc4c0058080084106351c802a029040004a0c052c005a,
  0xb16a40004080010d017d2480421c20180008080094d00e968802a08071f50013cc80223525c000060800d5500978c808a0800b476e5c20803e28978c006035f58400ee08046cf0015a8813808007d300f52880320804c7300080c803a080007f079bc080020800a7f38adc4808ecce46000060803bd1003b048042237570005a0818ed50009cc8320085ef7f000284809c080c6cd00026c803c04928c00ee080144d04221080240802ab9051558800e0809eb3005224810608032b3001fe0810408087bb0001b88016830b140030b777940048080872f000234802a0802cef001a2880080802615004be8801e1af7c40024182d14001e080cff1000698801008003fb0800443006ee9005058b1a800240800f17001a90804e107e7c011208001e7016b30806e2762240024080072708008210027a500060805c7700bf208076044784027808112a500014c8396080b82b00387880d00800029080010f0ef8f900e60819f6d001ff4805a,
  0x25a75c001c02699400680abebc00a85f0d1c001e595c0001500800859003fe0801809cfc8d00001080300800a39017c50803409a87800787a656800203764f8000a08004bd397bfc80140d333c001c063e1c002a1295100038080004f14d200801e3427f40064080025f0c8e74801e30000036bcc408008099d441000010802e2219dc001e0800a6712ce588044080116f06a970801c0414d8003c080d469006ea0805a50ad5c003008218ed00006c82840819eb3000254803a080e837000870806e080b23f00ba2c80a008001610254f48224083d9a3000044802a01d498005201ad6c006c06d95c00449c64ac01aa0862227000040813e133d8400240d025c005408027950775cc8082059850002601a02c003a0800f7f0010b0806e080062f0dcb64803458bc540030026b44011c080a699000b5c81ae080016f080052f01ca2900f2,
  0xbb37000421aa48400180831a5700025480423c82480016080003d03bfc4800208004fd28ce988088082cfa70001c880020385cc00640802b1302010c811603d4e0000c0801997001dd88040b9ecc8009e080285b0045dc803c080cd0900798480ac0b292c020c06b50404a801efb40032080067900401080220800a7583847c8006080018d00d0208030080172706f9c08032080060d0215e4800a08009050140e8802c66ff70001608008590106a48092d622200052089f73d000054800238e7d8000a0482f4007e970608012c0832d0d0000f080f808013270635e0800608157c300154480220959e63000030803808059f50004a0803a081e9770000fc801217d0180098212b480034080094f0194d080f0100002bcc1170806c0805f99007638800808008691e6e7880307a22e80156080100f006c3484f0082b03300006c810e08000d30125a0801208020111724f480060802f0b000810800e,
  0x24480001e01e3cc000823f9240048080281f0843a4802a08023f30918d0800a08005270037448026080078b003290800c1237a8009c0a00a000f408152c9000558860232c16400a2080019108003fb0174b100105d1a1000300814779000510800225c6640022080012508001a3020ad900240801e0b0826e08012168d14002c08e742700004480240803fbf0062548006080636d001eb080403a88d0003e082541500062c80404a2cec00260801de10ae968800608a006f00002c8078389c5c00641ee214003c0806697001cbc8090438684001a0bf558001e684ab40018080325d06125c813608005995869e0808a0defe400440802e0302045c83220800e210070808576081f4ed000d2c8038051854003c080061f004a84805808004cf005fc480660800251640ad08012080da7d0003548024080139304aba4800208303c50008c0803a080089f004824802c4daf0400481b2194008a,
  0x80641500411480e406607c028e0a3d8000c410d058008c081b593000b60815484dc6800ae05658c04740805e13007f8c80120802ee700ef108030413730001a0d37ec003a08017092a5bc8809c0800191171e10802008023330af550802808003d7915f00804e08096fd0031d48020a94d7c005a080d6ed00217080540a6b2801a8436b18002c0800f2500c3e0803c0803cc7000aa8806614f89c005e080016100cde0803c08002e70311b8800e0809f3b00550c805a0804c0f004b8880161ec30c006e083091f0009d080b2090cb6d000054825e0800295013b9082b801d340000e0bd214004208ac20004e029e54002a0802755001390800a0804db30015fc800e2d6e8000a05fa24000381df770003018c250002e0b085c001a080122906e86080460808e7300270c80180808ac70013d4800e5caea8002e06386400c808039ef0019e4814e,
  0x57e154000e0800a9f044fc8803c1088200066080035900d0f4805808001990ac4948014081394f000c4c805a034ca800700803a1f0561d880f04a8db800185e27c800149e4fb00024440c38005a080a6ff00120480246a331c000a08202750007f88014127a5000126b49bc00de08002f5294370801c080184d000c7880380800259007b2880542be140007e0803d2d001b04807e958c8801241a460000840eb06806800808143006da880460804b1f00423c801a080050b0064d880542319d0001008092d700831080540801777000c4880023d813c0040061e0c007e080010d08003b30108d900120800e171e762c80a208000a71cff2080020807159000f7c80a806c91c00f014308400180d7a1c0022080010708001a3016db9001a0807f3d0039dc801201a7e0000c0800bcb0db928804224c2b4004608004bd0047b8800c051d20005033fd00004e,
  0x8149e900020c807808139150037e4802ad180e80028087b5470000d880ae1092b4001ed3cce000900800551012780801e770afc003c080078b00a13480202d4ae40090d1ab2c00040832119000054803008d1bc003e080044901ad98801225bb240052080102101e840803808084770004d0842a29a00c022e0800b6f3cd620808c08002836311a880120801f99005884805a0801951001db080ea37d81c001c0807dd50008c481d408649a300003c8008bdae1c00242a6cd4001212f080003408004cf0383b8806e0c373d7000004802286c898008408006a30690f0803ebbb874006c0824be1000d348040080114734832480120802b31030288807a080214900d5a48040028224004a09a1b00052098244015c08004bd00decc800208011810ea37080280800805002f40806c373c6804c20800bb729fc34821010dd54004a11d83000f00500b0002e,
  0x2d8550008008161710005b08066081c03d000904807208000fb090ac08018b1e2d0000c02ccd8003c080139f001a0080540801f9d135d28806a080061f17ab6480743e6d7c00ac08f6e47000024803e0801cf90007e880c6081d8e5000134820a05a188002208000e501440c82a2059de001ce02adc4001008053f301edd4805007eb6c00400800c5b91a5ec807208001cf00d1a0800c08098830002588018080118d003288803603bc4c0006080c133006420803208002816fe4dc807e0274c000460e9f34000c08043c700240c8006080035500d590805c08006c5048238800a08002d716f4f480f20809ebd00ec2080ba0826db500032c833a03b2f8006201d74c002a080057735662080100810e490030c080a2080055d1c448480063bfbb0001a08007272e48b4800a08207a90002888018097758005a14547c009009b533f00000c80d408235cf0000a48130080cac30016a4805a022398000e,
  0x80811d005a24803608a2fa7000090804e08d116500003c803208087f7004ab0806c0802f4b0364a880c008001d308002830496d9005808002ab0800829006709019404e14000e45e332803d6080f91100015c8014085ab3900002c802e053cb8006808f0380046a3d67c005c08118c900052482040808f8d0009ec80a2121a18000a0809cc100203480a208007c30039f080120800e750014ac8026065c200034d44eb800060800fa30049bc80325ffd580004080017b04d4c0804e08002ef5495ac801e3ecf8800620c851c003608017b903750880be286aac00e421bc7c017a8de40002d60810cd3000984806001e4ec00022eac900084080208900b12880302085e8001008002c501cd588002080aa59009754806c0480ac00b81ccbfc02888618ac001802076c00422877d800b601bb9c000608049e501e880801e103fcc005a0801d530172308010,
  0x69604003aaa5cb00060865cb0002c0858dfb00008883580803ee7012d0880ce06d8bc00343ee2e4001208021350027608002080046307130c80d0080c2ff000b7c80120b53080024080475d020010802c051718007e109024014e0800eed0bb0e0815008020ab0054c0806e08026ef001b5c809c02653400280805a01000294801e08087c70049208002080244d07724c80420a8f82b00000881800801b23008c18813e0e2d74000cac8fa4000a04a25000321a395400460800fd100150080f80aab90031002d630000633309c0020348c74001202a580001601a7e400aa134b0000280802c390106b080b60808dc0088081e7930001a480680800191080032902835500b403e5f4004e08114610001a0807e080093501c1b480cc0801ac902c71480a6080002f0ad580c0180804eb300111080600800abd726e708006050a9c000806cf7c004c,
  0x8000a37f22b880027b9de4001608013f9001e4880722e0efc00b608023a7005078814a080cea7008b2480fc08030a3001bec81540200ac00c690fc180014080069d003ac08022bdb99400380951a2d0000148030a039cc002e08093b50055b080300883ee70000308030080042d937830802c215788001c0453000024305d78009c0487800032087a785000034800a08046390004c8803c24d71000bc08084910068988124608bb0017c086346900005880e211d3840186080026b171a38802c06715000a80803ae103ac6080840800c77008918850808000d3080012512cd09002a0845be3000174803c02a39c000e0801d9900f260801e1c7ef40004215514008a0802a6b002328800846f8880006085ae4b00004c80360f2480000a080170f00402c800c0813e0d000d5c80023e65d000106b4ff0002a081640f0008348080080ea110005e4800a080019900dde88002,
  0x997040066062d40004837e1300094073b1800840661800050080ba790077e0825e080ba7d002aec83e8080d8cd000174804ac69740002a01f2a40088080018d0a986c8260136cac004824043c007201cb080078199598000410bcf0000c080077304c24880540805d41012630807e0605f4003c0274d4004a08011f51729588004080013908007e100ba6100185b179000500c38b0002e08002c508004810067a500784f3adc000c34ec0c000208000970800329078c8900700803d0d03355880143bcf6000720b3abc002e0804205006c60813e08012fd0aaf348098083f1d900022c801e0803cbf00216880c408072f5008610801e080052701dd6c813a0918a7700004081080806947010d50800a0893d9d0000548140080d55f00037c806a088b780194505f600280080089b033060803c13fbd8000202669c0040080263f0082448074080020900a8ac800a,
  0x19d5a0004002baa004700329000120080006b030dc0800a02e4c400da2bb9e8009a44079c02480804937001c4c80dc2a009c0002081d72f000c58801808081890028e88046039da4001a0800d870101f880160800083080023b1a41bd002a94f3380044470780000a7c922400440800fe91e7abc8064080b98900189c806c080097102e224802c081a6a100221c802a088718002e99a1c4031a408b1801de080019105651482600c3b5400228d55c8006003df68002c0e8c90002e1f85c400080800c0700136480420803847017740820e08000a7046a6480c003015c0048a3fe54001e01a5f800140801499009e3080120821a3f00025c80060802c17000680800c0800427005438800424b520002c9a895800a6080026901161c801a08001f70800257047159009a080038f00ec4c801e069b58006c13d4c0000c0818f11002688800e,
  0x8027e302da60801604c2b4001e0911167000048801808002cf075138804801cf980032bf8c040078080320901d86c8226080902500214880f82929b8028c08010bb007cb0806e0821e2900042480e810fcec00e61418780024080358f01baf0800c080015108bfd8803401c23000120800b5d0027248036080010d0c93008032080fbe900217c804208147d100048880120816c4f00058480645a49a4003c080025901e0cc804820709c00300800a3d00225c80c8080004908000a707238d03a208003df01097081960800be105988c81b80534c4003a080052fc55b60809c720528001e08006d9016f74802a08001850ec92880f00800d3d013218804476ea7000222b4a0c002608002950082a080581f92f0000e080102103c7fc803a168d2000900807f33000e40803808413fb00005080181bdf60006a1023540012170f88003c08004fd017df080540800265015b28809e0827be30001548036,
  0x8021950209ac80ba080006d2c71f8800e080ca93002a5c803c08001eb111484802271079000c00803d3300e010822a3e0d2c003c080092f00322c800608001252df5c8802804db98005a080013d01be04805a0800c0b91a0a0814408026ad014f5880560fbb940078080a7c9000154803008077d50005ec8028080a4f3001014803e4df990001c3c0048003e130bdc001e0801cf3005320802808048e500b6d0810208334b100008480540852f6d00006c80620823cab000e60803a09f49f300000c80200801fe7008ffc800a2631a8011008017f3001f58812a774b4c022498a9d4001808014d51e0034808e037bf001ee0226fc007e02e2f801e00802a83000da880220800a9900573c8032081ea1f0013f080103e3970003803ac00000437b7c8001a08007bb1aa98c801c08005e71f40ac800208006ad0087c88058025f680092254adc004c080dfd50005dc802a08017631c31b88014,
  0x80e58b0043a080220805fb30132e481be08006d94bcaa080f60800a6f2324b480d60f916800d85e969800f8056638015c0800955592a90801c080ad45000498800217591c00720802543005990802808000ef0800119013201026c08012cd001cb88060bf79f8000c04b250001e084c46b00037c801c08000970da6c48014947ec400042fec4400360800c5f02a0c0801e0861ad70000548048080f27700012c80180be7c40014081d0590002248094081e239000174841c080157f006db4801c08014cb02cafc83540a2e5a100000c80240d32fc0068080009d08000f111f41d0054326aac00780e1d4c000c08007c359842c801c2064840042080a693001ed8803c05862000184c4b50000211a094007c02486400600809cbf000294801202e110001a0866faf00013480c6080083f26ff30803a1df8bc0002080031d1ad598800c0800a93050a8080180823c2d000850827608003a901353481b4,
  0x8008f50c77b4810022824c021e05c8d0005208fb78b00005481dc273184001e08352850000c88004086ff4d00003080da03e98c002808005290074dc802a08007db0dc5d880360800bdd002e5c801408083d7003134802808002ef2ba45480540bd444007e08001a3080048101d9d100e0080831b00031080580802fa5001e0080300800047774ae08024d45ab8003202e96c003c7c57b40088080006508004cf02c13d40e40806e1700054c81049e902c025008008dd010eb481440c45fc005008107b700022c80280800a7b15e124800636a128000c08af600062080094d0076ac801e063560000c94bf5800a09d0608010a0802c81014e6c80ca4999e000985172100232680f0400060765c00008180df000240d3498002408006410f316080a80800359004210802a3c170c003a046bd8006e08156c700197c809a080b467000f18806c024ae00080,
  0x108940000655a9bc0042081a11d001bd0800c9bded8006c08012df00d3408016081881b000c3c802a08002cf7e36c080300b11e000c0080138b0026a08416081181b00323c80180439ac0076062e6800aa050f84000c04055c0006080098f05e6a08004081cb19000b28803008224ef000678802020c7c800040800101089910801e08137c3001bcc801e080e1d1000108803e0807c4900058c81ba080b6470001c880800d6b280084034180008e2777f400aa0800d85001070806c084441f000218803a08015bb00a5b481ee2d0e68010c035eb001b608004630092f481580802e570004dc8076080919900ae4880080d1f380022784b9c008c080170f0d18fc80040f15b4004208048a103c510806c08068c502056880420804b4300645c803206c0100078080399500f3e080482ca830000a1e5ab4010407fbd401ae080cbc3002f5880c8080587b00098880ae,
  0x809e6f00042c803c05052c00c010dc1c00da0b61709000008839ac733d4001408033c10116e48040080094903b7b4805a08194c30004f8803c08000077e0000c0062b90ec0018080033500a68c802c08cac2100002c800a04df8800481a56c8001a080011b09b35c800c08a1b5500007c80580800269223b84800808249fb0000ec8078023f0c01560730a00138080018592d67081500801b050026f08064070308021ea525e400120e1f980010080504502db28807838ec680036a6a2bc00063298e0001a08005dbd8cee4800c0812ec5000a4c801e089a93f000038802e34bc5400600ce1cc009c16506c012c8db5440200284f8400b208725800f008001cd0441d880a41590e0001c08008c302f2c880800801a2f018ad880c00800c89006da880a054d8d80038081434b0000b8802493f970005e08001b102bf1482a0179f9400da,
  0x24e44c006c1a9ecc0078093aa0700001c805e08012b50244e08048d3be10000e0800869014a2c805208016f90077108018080018d018d20806c27385800320855ebb00002c81c208055f30030e0827408ec380008081417d0015e8805a0b41e4000a0800a7f296820805a08005c902ec2c8002080023b01470880224ff94401c80e5ca401a40800043146964802a08000ad1e6528806e0800eef1863a4808a1bacd8001813f828002e0af2e400140848683000424820812c384006e080834100048880400800233044928809602b80c00bc082666b00019c8078080179b00f9ac805a040ee0000c0802b3d07fac8801e28577c000408bfdaf00002480560801247003088802217bd7c003830b06c006a080001355ee708018023ee000145b34c800960800ceb4ac1ec809c3db79c03700801b4704239c801209aef0001408002b300a2b880408df9d8005a,
  0x80028d08005290088b9000c08083e90043c08010080023900f420801ec4113c01be08004631523a8811e0803b1106273c80a8082baab00017480cc3fb42400c0083ee99000234818c0800c310973ec809026922c00300816abd00086481821baf78007008005db008b3880140800d2d00122080164cbd44006e0856d5f000298800c080033b02ae0080060852457000104801c08001d330557480a408001f338548480100800bf500aa04807a06fd6000b816fb3000082774e00006080094d12f52480601288cc001815ada4003c8051cc037208000e906d08881f657719400f26d2c88006a0d3284005a340ad0001808001a5b4660080bc2a8e580052cd197c00740650cc0028080083301ba4480a4080187710bf2c801c0810a41000444800c080011509f06c800e0cdf180066092c5c00b8041ed4005042630401c20803aeb06ef0881b402607000e6,
  0xab894000e080033506df18803c05cbd0000a01e77400320802e93005828800a080044501a72480500801c2d0008b4822291d6e0008801a9100008080982f000680804e080413300134c81e40804f3f0014f48014613d1400240805077015694801c884de40002d19930008a019a6c018a08043b504b978803e0d11ec0004227f640002105040002a0829b63000074808e0805b8700db30801802d66001a60c056c007208003cb01e0d08022087abc00368ccdc000240818271000a38832c080015b00e1a08048482b30001c0803a6703f5e8801e0804ed70059c480905be5f4009e048d400294080020b00c1588010081d6bf0005e880140800bdd0115108174081a3570021e8802a1d9dc400a60ae9d8002408003770c8100805040142000580801a7d1a889080f20c4e5c000608007610080c080285bb2100030080038f009db0805c,
  0x81a07d0011508024051ce8006c0803d6f000b308444355d6800b40801e8f00118082bc08053470003488020262c28006008002391a360880520f76d400f004d10c00a4baec9c0028080113901ac7c801e0800565004e9080c667fdc4003c08057d1000f0c80267d2ee0000408015cd000b588032080232f00494c801e0800419005278802203f3b4000e0d550800060806b570022f480ae99e9500016081048d001524815c0800bcb00474c85ee08002c502dff0801808570230003008008c9e3900076b5c5fc002008149d500043c804e08517bd0002f880120ee604002a080251901bc1080120d001c000a0800119b6c5f8801e081e7c002c080060d01d03c80420802ae300b6e08036080207d00407c801c0b13b4008608000671782d0811408021e50b9c08809a0801dc50c2a8481160807f610028e881420d991401020bd36000120801345004704800eb6b9a0005e,
  0x80035f1259ac8084088f5c029412eebc01f808000df09dc4481da53eb900002da4adc00428a1c18003a0c714c000ed725e8001008b8ea10000a8800e7bc644007e088b7a70000e0800a08f72400020803b4500480880760808ecf0103d4805c080145900175c80780802a2f037eec805e081053d0002e8801808337550000d8802c0800097080010d19af3100341e0108001408055790342a08042631d0c01b60666d0001e0800cb300c55c80520800a7b003390800e03e494000a0811b67001e60815c0807207000df881ca084fa050002e484d88134a4001208004190037808056080835d0002cc801c0812dbb0001d4802a38140800303eb7b800de080026902f7e480180800ceb00321c800e024020001601b4bc0018065fac0038023354002e08003050052088020080e447001be8804c080008308fd60801e445cd400a20e06a000200697a00048,
  0x871728003cc4c470004a0f5d6400701cd3c4002c06c4b4000a04c8f0001208072d901a8bc80502286bc009c0805ae50005ec84240800b2915a85480064a2ec0000608001cf0846848012080003b0557708018154da00002902b9c00043b8584002a080006b46aa00806808695f30000b08102080037755b8b4815a039f780164091fb1900001080548187b8000c0d8590001608025b103090c80120947a0001e08032150014dc8018080ad53000a5c80241174d400680808acb002c6c8010080044905ea4c80b608001756b8d30801c08012c10093a88098c39398000c584ff0005808007550f59a081a0497da000a20800b3f015644807c2ca66c014408012b503290481920800f0d00a0c880c20807b1700271c811e17ae5800023f0a6c004208027d102c3f0801808005950aacc080240804859002858807008000dfa8af98802608115ff0000ec8004,
  0x278af00096080071f007494801e082db8d0000a880d80800c610019f88096d8d35c01501bc4ec003201fca8000a080279500663c80e40800ae50873e480bc0375dc01360800509a824d8800c0800d210026d0801208001f30350ac80504d21b4002a08d6969000068800c01e68000728c0c740028082e82b0000fc802a08000593cd18880c802be5801860808ac70011bc81240802ccb000a2c81a005e714015a80aea00014088c12b000068800426d99000562230ac000608fb88001c589500002c08116f500012880483dca7800ee080103f00fa5c813e46014001346ce978011a080034700733c80520818b53000180803008009ad01d2e0800291696c001008005d5004e9c80240800c110347ac802c0fb38c0064080135d22878c800e1d5e5800780810bbb002c18804c02469000c208023590015d4826ab936d802580801ff3012fe88040,
  0x8012370017508034030b8800ae0824c830000cc8032080032b0c91e88058029418009c08da0a5000060802c01afc800c001ebd8007c0800f31013c50804a0802a6d0008b481740800821010dbc8094080060d0064a4813e3da3100350028b5001920ff35c00660b6c2000249676b8000a080019900e94c8014024bec0022bae83800c60800095080033705c97d000c5953a4001208034a5006450808603c48400580802e1f0010bc80e4080187100542480140800833007ae480789b71ac00c008000f10de41c80d00800abd11574c803c080052f006a2c801206d0080068080020900cec880a67706c4005654be3001aa119af4021608001cd216eb080580f15000006080017f015b4c80509f1cb400520802b8d01cc50808c2593d800820806ebf00396c80bc08006b90fdc8482580837b650004e480ae43a870001021c2700024080177b005bc8806c,
  0x80041908005b300753d00980caf1c001606b700000c080064d08006a3003ca9003008008e921d0f8800208008bf001ab4801c08172070002648048089b79500002480ba0800607003b88801408001cd009ce0840004bae00254080b33f002be880a2080af4300203c802408c24c00f4080047f0800517003aed00242ee66c0042036888001e2ec17c001208fb6800021520a4005e080049d0d81c880420801091436b8480321275b0000a21e5ec0018080006112eb8c8078c31cec002a080035506f888802a0329ac00140801faf05117c801608142270021008080211c00002e02a27c00200cdba4008a0806c05002510804608018b900252c864a03d510001e37f91c001e08000a308002570172490018081f2a1000248802a38329c009aa1fd000006082d19700018c800608004bd0e3f5880080859935000128800a080004708003d103b155001408691400460800923011bb0801a1c4f2c0036,
  0x80080f0b357481881d8c7c00d8080ad050001fc80909cafc401024b3db80108080029503452881fe34604c002e058b60002a080263f02f93480a807c9d400502717e4005e08001b713a5e080360805aef003c0c800e08000bf01526882880f6388000c1b2950001002a330004808001df00ff008026d9f52c00281443fc0018080606b000264801e0d90680032035be40042080051b97c090805e08149a500015c80120efb5000de08004eb1ea134809c080926b000204802a08007f701bfa8800c3126f000480c264000362b2a4400205a015400840800167093194801c055bcc005a08008270556e082d806c59000540fce78014a08013870a1344801c08007573cb0f480120801cb500295880500806193002a68802e0800305451254801e0801e4f001020808673993c00662409c8001216fb040040080051b02787c8024,
  0xa2710002208008292a836481640800ed5004484801801b98c001e08001b1221368831282657c000c0800551007f24801208017ff007f58802223d684000e026af8001008002332bfde881260808341001a94800e08026590044b0803a08028750007bc8012519b88000607cfa4003808004c10349f48004d554840036bdd3f80036080016f0441cc80300830049000474803079ce54002a080020b03f7c880ae02fff40152080025702de6880780800f310c2dc881cc2f0e8000ba0800f951f641c801e081023d000cf080c20815b410000c4802e01c8f002280800527878ca080900800883040f80806e095224004008006d90136d480fc081893d00099c805008018d100f85c80460805281002d00802caf3ee80040080187f02f56880320aeebc00060a1561700000880220801b05001dac808603eb78000c277eb000be0d5aa40014082528b00029c805e081c44100075080a2,
  0x801777000c10800a54abcc0074be31e40018080175d002674802e082e505000228800c08001cd1dc31080540e5278000e08071d1011074801e0f8030009c67881800f402a0f002de0db3f40042aa3b7001802ab33000100866f410001b0800c6c8b08002607ebec0042065be800220800871339f6c81d605466800d6088c3d700005480e408776990000b481400ab194000c09abecd00001c801c08000b5193e6c803e0803d0d0020c880460ee644004e17403002a008000a7080011b0879910050cb7a30011e2728d4001808009710a866c806e080057701d63880060803bf5004294804679eb70007a0800f0d0053fc80284ee814009e0838cd7000070802e08001d30e9ff48026086bef100003880460a974c003e08002870392008024227518003a08010c901f9d480f2080001f0b69e081205001200160080015b41a1e0802cd5d868009c,
  0xc6a374010a0808b0d00d6e881360801933004be480620800b93083918803a0804021000b7c801808000c1218cdcc024080050b08005f3004ac5008c080014b00e024805a234790003031d2d0009c031b8800060264bc001e081d98d001a90802a1d602c0030446f9c007208000e93a2c88802204910400f64ce4c80008bc73c80060081752b0001788006080085d003dc48078080667300ff448060958594004e07c9a0000c0800dcd15aa18808e080052f0405e4804e05cfd000c8080079f0db740804e9ae69400640975567000024802008329ed00015480e80a2398d00000c80083d6fe4014a080029501f9788310080c2cf001a2882de0823d9b00031c80b42e1dec0016080f5b1000f7880021662ac005a0f0080000a0807925000d74804808188a5000fcc804ac2ca380004089f40001208001d308002dd027115001e3832e000fc08236a70002e88080080b819002968800c,
  0x2f39240054080020908004550130e5009a0803653015a5081441bc318003e0802ccb066d0c801208000c1080043f016f494006084d23f0000ac80182466ec0046027780001213b294002a0803e23000828805002c7e80088080d8d7004f0883e0bc72f801bc01a8a0003022cc40009c100001f0f240880101b2568003c096450001808000fb080013d03f9c1003601e2ac009e43e56800a24c98bc00240c9f8f5000004826408065710006f48078080d43b00751c8012082d2ef0004d0801006f210002407c038000e0821a0900023c801c0225e400300807939000a8c80721f96b00036080029303f5f4802a080008b103bf0803c10c278003008101ff001e48802c080121f00a9c0800a0802b3301c98c802408007c39e50a481d00a6214033a080062b01857081760805d17000b9c80104cbdbc004804644c00180ac139500000c801a76f43000220450b40090,
  0x2825400ec080d69d0003648010080283f0c3a1480d20bec0800980800191944ee880fa0d790400d80800959071964801808000e504e324808a146d600020080026504dae080b40824dcd000a48801c53ac000018089e83d0000308092632b1c006408005d50065f48098111ae401ba0801bc50192c080fe02cadc00ac080018d01278c80a4080059500efbc80100801e0107461c800208000490c0280801e2a25ac002a080071fae01108030080b69b000250801c080016f0fcaf88068404ca8028e02ac8c00160263400084080025701594880f6db6f6c0006080134915b4c08030080c4cf00552082be9a6ddc00320800101080010f2db801009603ade400040800f4300858c80ae3b5110011408003b915e68881b008000ad094ae880020800827316f1c804808103c300030480060802513013268801e0800fd100d21480665191c0000c083e0bd000188809008086e9009c388072080bc41002704806c,
  0x800209018210803c08004e1051cd8802608007d30036c4800a0a3cc8001837261800b40800fad36aa40801216c32c0048080169f0028bc8054ad238c001a100910002e0824bc90003fc802a0804f4900108080320804c57000b5c800c3a1cd4000a02b1d0003001d070001e0372fc006008002a10056ac8056081ec8005a193cfc00f40a587c02ac0822a2f00117c80ba080006bc3c480807a0806f5300e07480641aa8c4006208000a705dd00834c080c455000cd880da0808a350096dc804608024cb00d0988020035d38000a451914002055ce8c0012080024b4331f080460800e2700149480145d156400160800cf704c5308006db6b04001e080417b007a58801423c9e0000cb6c078008a085ff7100008c80280800955a7a7ec805a080009d96393080020803635000c64800608003011a7be080480800025080036d0d70f1005a05119400ae0816a950002c080d6,
  0x80023b8a486c81680800d010512c4800e095922f000020802a10d684006a461748001806a1b80006080580f010d4c803e08048b90117408028c3603003080810e890001a08060080c8a100142080721282240046080001f0c02d082000801655000b90821a085bbe30000cc8086365a700034b96ad80012503ea4002a08006df00b79080da080891100b83c802a19d648004208001074ea53480040801b4f00152480720801ff3001cf8800e091e0400342d76a4006208069c101e6b0805808002a10270608012080365902043c803205f8b8001819e1b8003a3ab4d4003208041650037f08046ce7ad4029608003f5029a88830008004a9009da883fc080088300fbe08040518d60000e0805f7700419c800a080006d02d090804a070e44001001df1c002405088c00181e3bf4000e03f218002e080175d000984802a08022a30009d88044035cb00040,
  0x36f328003401a9a0001808000c50ea630814643d3fc0022084b86f000120802619e08c00301561fc000a4d2920000e22b70c00300806241009e3c802e08021f102029880e0039548003c08000c70800481037511002a063fd401f008b6dfb0000b4802a0800e7d0058f880608a460801b810e9c803880811c1d0005b880b0080064d7d0e2880480800167080025f023579005808003f100fa988002112ed40058080775900060c803c78ad4c009024f654007808221db000a44801408019490008bc804c186c3c003e54c4f0000a8f369400120805395000378802c080c83f0009e0801eb491240016080142f000c788090268ae8003e0f7e040046080095913dfd0803e2b29ac040801bb24004e08296a10009e8804c080083f12c990802a0576fc00080802033000824800a082d5c5000138800207626400720816b490001f080300800fa7087e5080e2,
  0x12e2c8003c080011b08001670109210014080045d008038808801b258001a08021490019b4803667d848009008132830001288222080160f0019e4819e0802d4d014c6884bc0a69f00016093b0c700000c804e0804d6b03a9f8800c0800dff055b308032080aabf00052c801c03e9f4004e02e1e80018080155f0e443880420806a7b018594802c0802c81018d2480482dad54002e0801021007da080182a9510004e08003130471cc80500800259074d7c80120806e33000cd08034080181d014508800c35cf10006008008bf785730808c1140b8007c01c8c0009c5f5cf80026080f755000164807008042d30007bc804a0f6db800600845c47000118803a08003fb00809480209690c400ca08000612118c080240801d71025038825208055a9000d44830e023f080238b9dee80014080047f02e8e0807e527bc4001014892c005608002a505ca0880463f8e1400200f5b6c0042,
  0x1791c000120800313329dcc8050080663b003014802a1d01280004059460001e022d4c00560804c7f01272880b44ad35001fe11678c000447508c00a844276400382174d4002a0800151054d5880701ab818001e08009550f968480c001cd94006291392801180800c7306313881a4350e200140080003d1fd9e080060253e4000a080146f3770408032250b1c000a0802fb3007668800c08001fd007cb08030080b03f00c6f08038146aa000ea0662cc00101c9ee4006e081ebed0010f0801204963c066402f67c01aa3677d0001407ff88000abcfcac004e0bcbc800265fc6d4002a2a1d9800460804bd900117c807a0252b8001206e83c008a0800b3f3e90e08064080025721ef5880260803a1f00d394804c89bb3c00360ef4d800540805f3b00dc20801e082101d000b648006,
  0x32638002408006df00bb30801606a5fc006228ac80004608007c37a79fc8068cf587c000608ee68003c08004250281e080040800b3f5f0a1880260808351010f0c8010027c0c00720806ef3010a8880060801aab13c23c805608d878b000070823a08008db0039ec8316326cd00044926a280058080037705b338800e0803b7b000bfc801c08882dd00002480ce081ca150002d8801006b92800aa0808245003394805e0800125125b68803e080177b00bf5480700812f35003bf4801a0800f430beb0880ae080067f00c20c806621dca0008807977000020199dc00fa080046306dea880800808aa30004d88004080026505d870803c02f1d8000601fc5c00e49615840320080116902a13c8252080063d3ab8e0817e0804a3902dc0c80120e86800014427e6800340bff70000e081861300030480408b0f44002633b738002a080a3e1000824801c082b153000564801e,
  0x8006b900d73880c4732c6001e810d990006a0302f400120804ee9000b288030080118d039558802a0844d1f000084826c10496c0012081756d000c088028d6d6e8005a08008a500f654801e020f58000802f908004c02b8c000bc75d1d80138465688001c0816ecd00012080a80803ec3001d1083a40800167026698803c080a673005ef08006d5658c00280801733000c8480060803335005958803208e0b250000348010080045d02268c800e080015b00f3f880dc080112717c1308062080032bc753d4805808005cf002cc4800ed6c1c0001820e3d0004282511c000608000df010400800c0f99280028082c4bf00088880380800b7b097da8800408017c90575a0808408010a302953880d211454c034809a6bf300000c80cc03c9fc0258080038b07a1248104068e5400425a5e70001c0801b91007728803c6ed120008c0825667000958801602811c0032,
  0x8125b900014c80220804111003bd0803e26627c0058080dbcd0033e480743881740076081ad310000908008d633a00046083030d00029480148200dc006c6161fc00160924780018081b36b000288805608005950060a480362ea260001e0801df501289c80186e21ec004c0811a4d0008048036080abb9000f30808436bb68005008008bd01f5b88030037f880082081c46f00150c80aa020690011e080ce7b0070148558ce490c006608001d30102a880140801bd90115708042042cd400660813f870004a08012228b5c0052080427d000d6880020800bdd062e0c8012080653f001cf0801c080024b07627880620a7ce400ea080c34f0003a08148083346f0002d08012082f85d00018c8042b8a988006e080061108007270036d5000a386a4800060353f400e6080009d0483a080a8578f9001b40804997000b8880362259b4007e1899c000080274300084,
  0xabb40000e11d38c001e0800db7039db880160803be301d8d4800e0800727ad73a0800409488a300001880300800115cb87e88086083658900007c80a004f08c0162080b443000c7880ce08188ab00100c80540c42c43000004823416f624002e0801ebb171de0803608016eb276d2c801a3a5a00005e08090b9002c048020083fb570000c4801c7bf20400260800281017980810608001b70105fc806e7298f8004c08000e90800239010b01002a0800071080012504d815002c08000e34b9dc481d4674a1400a801d34400360801949000d308064176028004e0800acf05187c802a9190f8008a08002a10098f481821f7ce00142080008b0407048002080c2050028b8802801cb48004204ab5c000c080186702e20c808c08009f52ed614806608016e101f538800c7185d00022370434005008000e9038474804001c9ec002a0800cbb01681880080400a80096080993100556c80d02cb62c0554,
  0x2343c00240336e400087c2524002a083c7b10000a0800414ec08002608aa37b00002c8016080083f037f2080540801093001ae88074080090502efd080ae0800d2117eed4808e080035500895880120805a29002fdc802a0800b4705b4a0804e03606c0002460dc0002a19685c00e2080031d1204c885220609e4038608013bb0196e880240dd450001c080258d000a98802408827ef0000308026054a340012080081576b6a0802a024434003008000ef08002ab01186500120824acd00006880160800fd9041f64801805568c004202fb980008080428900041880465fb5e40002b6ae6800721c377400a0c25194001a084d417000190807208006cd004384801842461c013008013f3017fdc801208000e301f428806e01f34c01fc0800977002a9c80ea0800337007a10811605b004011801f55403e608004d5076d0880100808207002da8801a039c4c003a,
  0x2b11c0036080015b013068801a080048b00745c801c0a85e3900000c80ce0f7cf0022808017e90017c080400222c0000e14884c004008d96c008a0802d4d02571081760800257049fc4801e0802351000a18805864f4b800f208a41d100005c80900f8d5c00342b35cc004e0800ae700213080780476400020080082109d300819e1bade40540081b3950004cc802e0800fbb00b868803c080002f07f83080260323cc006003581c001e0809a25000ff8807008c118002a0269dc006208005cb03e350801c62dee800020a7d64001c080835d003564800c080281b01e744808a08060cd00027080600800ae574871080720802db306e16c81500800139121df4809e2f9e70006c08001a504df08805208b2e40056080783d0011c8809ab22c3c02cc04771401a802befc023607ae6000061ef3bc001001b7ec001408006fd031c048040,
  0x5fa690005008004a9062930803a08a5d3300006c810a1888a800540803277000c2082149a05d8001808097930006488054398760007e0801b230049448024080166d06c5348108080227f09639c8014080b6b10003a4809c063fec012608005bf168f2083e2080069d561414800e3238000060091439500004080243057f8005ebda1c4001825f26c0038080020900bf8c80546789c400120bbfd000b8080110b11eb608012095ff40032080036d00a678807e0803f910013cc802e080014b08001d30100810116080ea85000124812a08001a5046500823a080607301f89c802a08018850091f8807e08008c32aaa7c81440801945082f2c826a08000e5013ce0800c152ec800c60803f0b003a5c80320800b9b05f1688018080069d00a568803c080020901a4708006080011b08001750d6755001608020770021788014080014b00c7d080300805a0100055081fc0800eed002718802008070bb000758800c79bca0002a0807991001e2c8064,
  0x80075100cc1880c8080a86d0081688204092af5500002081ce0837e3b0001cc80120dfc600040080023b20bda080a8080322900f2d0807ab1355401b401be64005c03424c0016071f10002a08022bd00174c80061a3b500032080169300350c803008012cd003284801608008cb001a4080120805d17000864802c08003d1209c3c800604a19800a0080006708001152344f9005408031ed0008d080a20800557002c3481e801be9c013c08017f30178ec80320804d9b003220802e0800af10038dc801206e3a000a808075890002d0800ebf6f8400220205b00048080024b188ee081ca080321d081b6c80b8032f4c005cc6e82400180d6b04000a0801a7d02712080680802e190004f0834ec88b1c00d808ad1c024a080006d1247108050080166905c5d080300746f0001042db900024080fa0d000528803c08000131feff0804808010030063008008189a7000520800cfb2db9c4804e,
  0x8000c502fd78802a0fbf940012080007107bc008080033500004008005ab006d80800c05e81800f03aeac800380805dfd003ae8800c09400000420800eef2d81d480460455d0015e080665b003a948078097668f00001c800408086390065948096076b30008402ca18010835c568005c19154000540835b21000128818c06838000fc080013d0690e880580818e8f001e788036080f35f0046d48024080ba29002d3c808a06afb00032604f9c000c03210400129c22d002f843368000900800445008b208012172bcc002a52c00800500800af101cf88805208003fd01e234806e08060bf01323880e24bbacc0152080026b067be08022081f1090002dc803208043eb0116788064080953500f090819a0815a1f00029c8120080008319dad480526b8ea8000c0800dfd018b40802c0807c490006f8802808a4f1700001880180802b8d00196880381ad0c80040,
  0x800c252a906080561fbe44001e0800d3f2c6038802408009491eb93080040869bcb00022880500a4b58003c1edf1000101d9df00026034234003003c49c008208f70000620236ec009608002ab0c01f08016059844001e03a368002c08007bb0a873080540b6fa0f000008800a06ce0406e443c4f4001e08240fd00009080b008068570007f0808808e470900006080cc35b2780006473e1400066e2ad0003007b1500122019cac005485c79c001208000f10c580080160801d1b01767c8006081060100058880b6092f4b1000014803608023090046108012031ce4000c099004003628e5a800240800b930f8b008042a8f99400820800359008b3880022017f4001e02ae380006081626b0000ec8036028f40026419f3a8024010925801740811b13001370801e024c2c00e81a90940006,
  0x886869000100805408123d9001708803c029ce00006039de4000a0823b7b000240802042e780000c08001c933efd88046082b54f00005480444df33c00640805cdd00e40c802a08011e70c96d8805008898d30000f8800a0956b63000024805008001b1080035503cf75003c37b884003c0805633001774812a08000490f1fe0802a08009a3a3ece4802a080dd87002bf8801a080295d0009ec804608005d1161e08803e0800617004aa4804e0816abd002c60803c25e568005e080152b005364803608d7800002080025908006cd00cf1d001e0800191059240801c08003c70800593006709001e024d5c00ea08024bb064128801a08032d104ad7c8126153548007e080052704096c800a080032b007fc880ce066b440094080e17700045c82429912e002f808020b900dc50802acfd6ec00382cee5c0228080b377001c84803408001c90080c480140c649c00600801bc500847c802a080033db7b5d8809407d610000603ffcc0012,
  0x800dd500d1e48100220f7402fc08000c108000d311b60500540bd73400040341f40032080d8ad0044f080e810902001ac0803067074fa880e20b75c4004a08005953a189080a008023ad00549080c084375000360ff7d400d408d4b4001c0806b8900237c808408000c7216e34806808023c5099d1c8018082c30b000284801e792220000c080cbff001fb880300c25e8005209beec00d2080007f0a7b2080080807f6d0001d080fa8c4ad40138080004f3d6a1c83aa0800b9900662880345433f0002a09e16c005608006b9010cd080520bef8c01b21ea23800120800ce300a2a4801203a660002204673400a808001d304c56c81560804c6100a860804a08441c00183151940010034e240002080087109b938802a8be254000a0866a1f00009080200d66100036083c8950001ac801801ab54010008002b300e2ec811a0801a230210c08620,
  0x822df5000bfc80f4050e2c009e9b816000fc2db5780064080c1ff0004e08030080050300708083cc0804a890003188024080ffa9000120805c080041b6aa3388106b708940062080020900f1b8805e0808fb90004d481143bb08c001416fd8c002a04cbe800300801511082f2880c0020248008208006c500597c8030080032b1cd70c80180809c11000204808608001eb080051701883900b40800fa30069b080102faa50002c08038d7009788803403f39000080800dc90133a0814e02ea64004e08025b10008e88032294d84013e080bdef00284883b808009f70b9e38824e29a98c0040099823b00000c801a02f008006635dbec001e08003010259008046080063d9d33a4803807dd2c000a04bcf0003c08020c503a84880020800bb91f11d48022039c300006080007f317874800c04907400a80800d2b0032dc808c0800f5300a7e4800a08000674e813080020995e40048,
  0x800191724c2880180804f3f000538808a088b7c300001c801c43c8e4018e08000a31dcaa081560800b1103253c84e60804577014638804c0800cb326acf0803209bd1dd000014802203328800780801f0d05db58803c0800b2302ad808032086c0a300003480b81041e4003803f454005808008a571318480260801843001cc0801608047c3014094803c0800b1b0153e480303ffbc400e008003f100ee3c80f608012d10061d0803033bc9000640cacc8004a080e1350001c481420801021008550808c5c73680060080fbe300192880644f5c9000080311200070080059500c6c0801208017b3045aa483440809413001d3c8168080bfa1004e4c80040803b23042aec802a16258800cc0484b000960804783003a1480ba0458d0001e05f67c0020080015d3f63d4802e0805cbf01c428807a080374500080c801e02ea1800520800a31024d4480e4083f0130004ec8002080075702d638804207417c0078,
  0x8016c312b9608006ba865c00240803c43027fec801e08575c500005080300805fa10150d0800c08802ab000028802acd4aa40052080004f080038b14be6100380229700028080276b000960806e0a0eca3000014810c99de240258080280d032cac80020806d3f00f398802809454800200841fbf000038800a080c2bd001ca4800808099cb00049c808e4b75180020087b0fd000068809a081d77100015c80c80e116400520802afb0d188080980bc17000a808009f572a60082705ce4e00018080006d0800943020591000c08001a30159288046080157d04afc480d23ddbc800140800c910e588080a008000e50c42c08066080102b0019ec8398084c8ad00018480ca262470007e0800a57a5f4ec80540751bc004e0803bd70238b0807e080c940014068884000408215f500093c801408002ef004b4c806608121f700013080647b7f38001e5d51e4002408000e9120084805a021750000e0801115349aec807e,
  0x80c2e30018e080a2071c54002e080138b002580801416c0d800304d48c800182382f800580806c5f00dae8801208001191d5ddc80380811dad004354803008002a539e7dc801c1e189c003e310550009ca9ea7800060800f31001ba4804e19f25000ee0214bc009e08001c9015b38817e080371b00468c800208189bf000308808208004630d5bdc80bc0803c1100431c801e080039702044080469185ac001204c650002c080119b06ecc8800c080121d00412080460eda140038083284000a0220b0002008025f9000f10803a080024b07d42480e60f5a5000f0080835d000af083a6080058101335c8078080892d012b048006080070900b748802601efc4002a1269980016080349d0276548006071e500018080534b009360813e080430703087c8020080abfd0007dc801025cf2c006808b01c014a100000dd15a20831c09c2b800fc6eefb00008,
  0x4a448007a0c96d400d0052f44017635ed480198080004f0727d8839a476ba4001e08000950204d880120a998a900000c804e08001b7080045d0233e9004a0800b2d03227c802e08000e5031308809650c4cc00140862d2b000064807804c1e400220800713003c908036092826900000c805408013df00108c80803cc5bc00340800e5d009abc80200800f470028f48022080e63f001050804a080457d02a7948034122e8c0060088f0e100003c80bc0801051002294803c577e640024080c59f0020ec8046080062b03ad10801e08001bb080020900e545004208004eb0476d08012021f9c000e01ff10006c0801709007148819e08dbde100002c80cc32170402c2037ce003963321e400140800551005eb480520c8aa8001a08006b9498c34803c0800be9044e6c800a06bc88000c080094f2b2750801e0801ad7052464806c02efa4001e025bc0000e0d684c001208037c901480080f0,
  0x801b3b044c9881240804e3d000780805c0c98680006080047f014cb48018091503900001c80483c5a040460080078b026e2c80260800aab033e3082080800a99004c20805644338c000c3da0cc0048ceea54007009f03c024802bcf40052081a9750007f880900803847004a288014060490000608367e70006a480a8199da400162d67980030046d2800200805e13017458801e656c74000c0302ec003a32c9400054080ee09003018803808001c9011198805208006bb34ba8c8078080010100f81c821c08028810551c4834a0815fa3002c4880461f82640006080062f032370800808d5200088081c613000810800e8b36e4002a48cce000460804e950088a480780804f85000654801e08de2e3000078800e8ea71402700803c8900def4802e092686f000030800608026f5006a2c8048401d9c000808006a33d45b4800436da040080200ee4003a,
  0x2ede80001e0808ad100177c801e080008b0826388006080fa5100057c80260808cf3000fd0801007dd3000145a10a8001806a318006c0800071031a60803c0800419080050b004269005267485c005c0cc2a9f000004803abe9e18000280bb7c0004080098f201d5c800e08001dfd61ad0806608e5040006081b353001798802a16a1dc006a02fb50025e0805197033a8c869e0801ce10037588028083ba8f000048802a080aa3b0003fc800c025a4c00140367ac001008008bd00feac802c080644301171c8030029fa400041d8adc0036083b38002c0800b030c0a70800a09704b300000c807e0812fb30008a0804a0a945401360800551011d60800201d8b4000a0948f3d000018801808009eb006e588014135f5000a20800851003214801e368f30001e08010a30032b4801c080d825002c34807e7b7e00001a08008e90ee8a4803c0bb4cc0052080018500c3308074,
  0x8007b509f588803008e758003c05f10000060e3ab40026877b2800480810e4d0003b88028548e3800360f4b54001401c564002a0811a730029e0803ab9c7fc00720ad50800062f24dc015608000671369b0826608001cf00be7c8280034614010ecf6558004a7d1fdc0004080166900ffcc806608013d90910808044080010108003d70277a9002e0801a6900138c80cc07d19c01f2080003b0659a080021856240012743498001e635bdc0012180000dd8564880b40c511000c0556e50006c44fd980018080f86f002978806ac8ed4c0032080016f00b5f08006bd7274003c0800151523dec80540ad3e400220df80000a208024bb00078c8014304a0c02fe080158f0183a880903ae49803ec17ee20002e070adc00cc0800283025194803c0803e5700e6f480380513dc001e01bd480004,
  0x14e650001415bc38002a1dfadc003003ad54003a080035b00c60080069ec6dc013e08000c5022788805a0803c9700045c80300802ae3008dcc801808002dd0ec4fc8012080010f3a28d0804408014e7001d3880280800ae5077f8880e4080048b00b2b0801808001c9088d408060080023b418680808408019b51d959880260d7df40070080132d00227481ca0ae00a3000008812c1d0b6002c808008050647d0806cd3e0480050615e48002a0801e8f0282bc802a0808d230004708150201310002208005d105b35c80480803551000e1c8042c19008003c08001370747c08054080062f01d298801aabdf9c006644c6c8006a1f463400420803d850011408038080d033000410828ea20efc006c0805f2700083c8028501cb4003005e59c000c2c38a4000c08010c1001b8480560800e1d05d6108022cc1494009002add400ae08bb9000f8080006d08006850314210064,
  0x81ffa50006f08078080011b03e88081d4387c18006e080a9b100263c806003bffc000c0628540012080032909b800801e07e2b4001e0800c114ce608807c08002e707875082b424b4f80360302eb801ce080094d0072c4800419356c001208109db0007e0802a16635c001e0807ea70076b080120812b3b00072c803ea8fc1000100383100018080642b000660804a1e451c001809514c00948c97cc002a31ad60007e080749b01a5d4801840000034da50c809c9868ec00c00803c35000b04805c01eaf4002e01cf3800062b9d94005069202c002414030c006c39a15400240807bc70025fc800a08004e113674080246badc80134087a82b00007080ca080240500998480c2081b5c5001a98806c0800ddb48d3a0849e080150500d43c807c080004f2cce5c802c106ab4000cd7bf3c000a08078dd001848805607795c0136,
  0x80004322ffc8800208013453b32b4803a0436b0001a0c2f6cd0000048072081a50f00027880c66cc3d4039c0c2a1db000004808a08005d100c5208076080b179000294802a08000b308001372d3ba1000808006ad064730806c08004a9028358803c08116030032808010166c2000b01acc00001c080a2130001f8801859aa980012080006108001d30bb225007a0802351000e808198080397901be908052024bdc00e408004eb1bb46c8054877f14000ea86d60007e0804c55002434800a19ecf0004e080026501de2c80b40800805010df484c2080368f00070880ea080181301de4480540800ec301d94c800608003550800407009901000808002c50324d0801c019938001e0e2eb4006e08002f94cc520802aae8fcc0006080016100f74080360800a990099c48012084547300005080b405dcc8004808024f700dce8804e098f440018080036d084a7c800a08003d705500880140ee990003c0829f6500015880240a3f700040,
  0x80037302d9008038137b3000660803e6500055480462e62480020a08698007208079d90035e481240802e0d04f0ec8096080090700456081ce080253101dcdc80626f3740001652b8640080088cfc000c08014b100124c80060809cf1005f90807e628bc4002e08004d5651dc88252080875900aa1c834208003df0909f0804a17e8c400064d1e500018080440b0099a0808a0805f650091dc801608002a5100e60801e0817ad30000fc801208000bf021c00802c10c1f8003608000b30a17a4800c3b180c0018085684007e023cf8002a080067903d3f4809c12089c01a845e7cc00b008047cb00034480240800b93010c04800a08086a7000ba0806c103098003c08031db000f90816e0800e2f078e0482d6917f2801620800cf70135cc8066080134f001c98800202e6b400240a1ef4000a27ab480020c38188008408004cf00f350803a08002390994bc802a,
  0x2d8c04009012789c00061e7998003c07bcc000180801a2f04af70808609bddbf00001c80600801b9119190c8022030d8000082fe6d0002203efc400140b73bc0010080202d01692c802a25e8d0006e080023b0e272c800608031c7004ca88016d603bc00f00804aef000a8c804e021f00000c080018508001d300aa2900500800649026368810208051a1016b7c81c802f48c017208078250008d08362b1c934009408008e100330c803601db08003c03db000038082cd19000070808216608c000652488000060802597000e4c808a0ecbe001c43e6ea8002820113800080801c810008d8802a827a1c002a0800e8f0372108010080017b0c82b0802c01b54800b40802ae300053080de086333700002c80d60b9ec800a4080663b001940815a0801da5002f7c81b80801c3d002e1c80ac08003010086c4807a080009546a2f080760800fef00111c8072,
  0x7105c0046068358004e08026690100ec80d20366d8000208013070cd67c8054c0bdbc008208381bb000108806004f038004e3c14c4000208033ad000c08809a08002952b8624819a08049370071b082b0020a9000143315e80016080074b00537c8012080002fc32a7880320802e2d067a8c80285789ac004408000e5080015d057f1d000a084a1e300007880180801367087e5880060801b5900909c80320800b3f008e5880460800823038ff4812c08057d100549c82a8081bf7900058c824603a79800460800301008394806008017e1000b1c800608e395d000030806e081e7eb0010e48004085017d00009c80180801fff00cf248032080475101fac8801c0807bf10001e08020081cba9001420801002eb0000aa09ce2c003625eac00012080bfad0004c48120276d040138080b8cd00670c81740ef06c037808009770ccefc8028080015b01253481f202ef200038072cb0000a0800233009a5c803c,
  0x8022310298d4802492a41400080802047022a6c802e211b480144080065b081360806832e55001fc066cd8060808000a7c180f8802e0d497c005a020aa8007808007cf0084a8803e47d94c0042080bb610020c88048080070900ed58800a080160f09e55c8018054d8c00603f942c0018080055d014bbc802c0b19ec0036084e8230001c0801e1310ec00a608053ab008a78803808399dd0003b8800408032ad04ddc0801e52ca7c0032080017b615aa08004044aa800b6080125f00bbb480640b60340012025d400024080033d07f3f8807a1efd8400302e0f8400601ed33c005a04bb3002ca08014bd0045648270080314501c2a481843bdd14006e0800e71410ca8801c080e2bb000420806802b7b001560824e6500022480f6087075d000028809a038a2400600813c250006cc802a1a3610006c0829cab0001688012080800b00060c8020,
  0x2d45001220867dab00016c80ea02831801a802e788001a0807e790019fc8070080044f019e24823008064ab00067c826a0406c001a808013f3095070801a40eadc0052181c08001807ed98003808001cd080035b02de39005408004fd0047f08004259bd8007408013573f16608022046704007e51312000bc8e1968000c080018d7eee7080040800dcd010308804808023b10052f8806808078070003288006030c8c000a87f43800480817e390001c8806208085b700358480400804339003f9c805a0824d6900018080800807fb5000980818408007f77023a885e408002232f53308072083b19500019c804e030d900018080981500c100800a01ee64003c0d7d540054080204d0027e4805c09985400164bdff800140801d990101c080300800281029ae08040082c239000060805608013670080fc8004a98dd40012080565d000d08801a4cda5c0084080acf100097480b8,
  0x801505002868805408003d1abada0801e9673a4009c035c1c001e1215900054080040f10a53882640800593258780826c0818fdf0002088040054408006802e4a80042080013d080023b04678d001e08003fd029e1880e408ffe4b000010801208000590b92e4819c08002f900b67c80aa080016f073ae080fc08808ed0000f88036080051100babc800a0800167080035b00de19007e080078d488e5c803c0996d7d0000248008a454e400700802861061bcc80800800d0303b38c80820809557009fc08080086ca0100014080703415e002f0c57680001e042ed40178074cac0248ca599400ae023558000c237cb000044ee5c8002405af0000c80d88b000ac080061f00f408804e0956640018080006d1cccd4803808010af001a2c80e8080183500a38c80840801fe1000c9c800808141d3001aec800a0800685145020803085db800026080b6e1000acc80a2080177b0471d0802acc53540016,
  0x8000b3dadaf4808a12d4b0001e0800c0735378c80060802bf3001048803c080015108003a100b05100223cdbcc00b46a191c0086080009d022fe881a2080062300c8648234023e8c00140850a770001e48012835d20008e080042d04bfcc80c6d1cc28013e080080500f56482a8080a07500472c81183cd7dc001e080015b41b2c08044082466d0000988028034308004a080051b50c2ac802a0826c290000808022080107b0094bc803c0ff2f4001a06c41000d6080128f08fe2c805c08001b702c1dc801e0f4970001e08001c1009b8c81200803335007e4c802208003e510785081040802fb3003e18803c080055d014f90804802c2a001e0087880f00002080240800653008f4880524f6b3c001e0804ccd0015a88042080383300f0cc80f2019910002a08018a7003704801208016af000b688046080059958da54805451e31c00e60ec468018c080022300dac08028080011b072150801405e7180040,
  0x3bab08009c08002650cdd20801c0935ef9000018825a0803ad500116c81f208539ff000310801008030ef003bd0800808039eb0090e0801c2025d8002083e83800dc01dbb0009c08042f10004f8804808017e106655880a8080cd93006708805a10751400c208021f504b5e0810c347538005c89d850002e08005273705fc802c0801d7b0012f480420399f800425d5654004c0801e070227f4807a0800b6f063d18804c08023030007508036092e705000024800637b0a8012808002810324e8804e02377402aa0d4268009c281b8000362deb7400324808b00042036c040016ce8e0000921226b40060080155f0027dc802202152800020fa8ac00ae082201b000e18807803908801cc08006f10c93f081d059479000040804783001c0880260801a030009c48028080021d0d1a9c80300349bc00ba8994a800060807bfd00b25c8014,
  0x80011b2e9f2082b80800a1302a990806608060f5008fc4842608c957b000018800e70cad40010080004919ffa4807408037a900535c802a397d20000a08193030002dc80320800e590313b8802e06f9e4009809000cf000014801e080018d035b60801808000bf015d9080908fdcd0000c08005171f3088801843fa18007c019fb001b29a912c00e20803dcf02e968800c08000430800151306e7100da07022c000cb2c49c005408116ad000bd48046021ab0003c5ea3b800320802a1301405c801c2a55a402d6ab633002b4080580f0015b880d21eb0a4000c0c1e7c0010080351700b28c8068bdc73c006c04dc740004050ea401520811e80046b5176c001a130b68003c07c78000460803263001ddc800c080018d0829ec8156080188f002f7080c0056610001408269d1000328805408000bf10c3a0803603483400300800137022de4819e,
  0x1fcd406b61a4c50001e03994400280327b40074087b840012081263b000458800c05ed000060040c40000a080fe6300012c805408009ef0041c4801e2bac88003008031390009788096080570100096c8008b2cb040016080a387000180804293e0c4000c0319d4003c08000bf01aa54807208021490039d8800e08242e1000b9c8072049508006a0800e17002cf4803c0907bc0038085e9a500002c80c60803275003f4081d201bccc02a8081b42b0003ec837e080323502777080100af3b00092218a740018b3d064006a0394c8000e08027d102593c8004512b5c000808018e50dde64801208009fd01e770807008022bd001b30803c08010f12f37a8801402035001a2075ec4005a8b9c68000e040fdc002408039410084c48010da94fc00120800fa3001890803c2fbb78003e0238b4007e0523a00040,
  0x39b03400786affa400a813335c002408031d50047ac807408011fb001c3480f0080dabd0001cc83f65e4e78002208008690078fc801a27a0c002880807e9d000a30800654893c00040369cc000c037d1c00124667a0004232a504005a9f60480036080150b01b00c806c080bf710005dc802c08046a900047c808808126f7000fb4807805c3640018092094002c03655c00240806f8f0060ac8058044f7c026003f8cc004e08005a7003cd08132081f501000bbc839403dbe400e6080630d0036888064080427d004470800808003a103a000800a067bb400020e6398000a0800d8b04a22c8036080c9bf0037f88012ac95fc0048081c94f00072c801e080002f04b55880242bdc70004812bd6000b60809bbd0007cc801e0802d1f000b78804208003c70061e4803c0802a9700193c805e119dc0029c0802f81004eb880300452680046,
  0x810618006eb10e24008209a1415000018804e461c1c005a0804f07000318806c0800313376a4082880b3af0014026f0f0019c08020290a4da880020802c0f002af4801e0800b2d018058802e0803457001bfc802c080041b0114948328061d64019408020ab01e04480182ca98c001008007c9004e5480066760b0000808006a17196608046080120d1bba248032048f10001808005510068008046b2edd4001e0803edb02fb68801408000e301157080d2023d1401428ab418013e031b6c0050080187f00091c800a0806ae1000a08803e16da7c001808013071b9d0480220cbaa803723c60e4008a720b7000080d87c00246080007f05a284808a10c2a0003a08003cb32370c81740f6cfc000c08b9795000024802a01b7c800120800e1d194a5480560b1c10b000008801e120bbc00781d2a4400180802f05000e44801208001c912c4d8800a,
  0x86703700006c8212034e38008808073ab004338814a08021b5006024804203bc40004e120a2c003e0827b830004888082080058137f794815c07c3ec001a5bcb98000659513c0058080c101004c1480180800be102a66c8098080483d0046c4800608a070005a100003b0eb3348012080046394fb28802e0801efd03732c8036080092b04b5d080a40b7d880160b433a801bc0b6eb0002a5d852c0014054d6c001808005152d656c802e0803e110208c8801408008c30026c0803c0d2e38003408050fb005ee0800208009f5005edc803008039790605fc806a0800773009198803e08163f700017c863608000fb00f140802a08068630003a48030080030100f5b48046080340f005a008026080068354223c804c032ff4000608001b100f690804808009fd00888080f24330ac00362f617000b80800829005ac0801408000a30a32e8801c080005903c1e08068060790005e08e0140006,
  0x805fb301336482220817f83000ef880246e9470003a080296f01704c802408029c3046ac4801408007bb0079fc800a08078ad0007c8802c02212000a0204960007a0801b05003bec800c08016250149fc8058080a279009a74800c991a94004e08000fb0e907080140800a9f034468801802976800b84473d8007e37f1ac00720804c8d000a388096080019900a43480480801d5d0a6374803c08005bf01b33c802a080050904db808042080d34b001c8c803e01c48001e01633c0001c0f1f9802c0451f5801ea081ba07000ad4801a19f9000040170b8000060802e5700356480ba0800b8d0027008036080994900024c801e08002ef080055700724901fa0833e5100005c81204622a400300cfd6400280805c0f002364801e117c1800080800c6d00cfb8801034ba68001208004c1554b2c80260801fb50c537880dc03af20014c16f0880012d96d2c001e964a3800ee,
  0x27fd4013c080580f00144c8108080045d01b3cc812216775000460804ea100dc5c80060800517006c788008080d2e3000bd8805a15f92c006a0872379000060800c0e04480002141fbc000c02f32c00d208002230176c88028080112d029da880180804bb30087a8800c08013d900465080180fde0000060800d1f22fac480140ef09c001e08000df01d6f08036080a585007c1c84c2080045d185720800a03036c001e171b10009e0809e5f0006a482ce04f39800a20800199349af48014025d140022080ae59000d38806e081fe490007fc80a60804c57001860802c020cc80076124fa4007a08001c9080028d013a4900b21e5c34002a44193000060800455012354802606dc58000623803c002e66819000660800e4b00fbac801a06da30005a08e73c006003c3a400fa080067f2f80f880060239c400a2080f24100049882cc67f22002b2,
  0x83858000c0839e5f00023080285915a0002c080003b0496788030120238002808001f70074588030083c847000078805cbf1d4000100804555010020802a9a1dfc00202cb544003001b274003609a1c0006408000e30358c880e00808285003238805e08002650101ac80140801d690019cc807808012b906140c80f0089aec008a0805a9d0005f08154810d08006c04659000de0800313a179e4800e252028041a08019ab02a8fc802e080051b2e90c88068ce4a4800d206e8f4000408000fb080015d01a3f5005008048e5000f1c800c01b4cc000a080005951edc08020a83d000034094c380018080290308740880480ff618001e022c2c001409a8a5d000014803408035dd00069c831803696c004a08025d9002c688022043f74006c08017b90d27448096080022d01e00080de019ee4005c08029e303211c809c37a38400300802afb013bac812c,
  0x124b5400920800fa104ac6080be26baf400ba080199700783084280800e9515c820800a08031030716dc8068070eec00a80800b1100de44807608000a304a4008068080050b0800823004811004808002b3010ee08018080004708002a1041ad10016d564d4004a019f3000580804031004500804e3ca80c002056bd4400d00802c0904ac04800208060e9000580802e030cfc0018097254003c08001e7195eac800808002f565d614802a0805aef02c098800c516500019603573c022a0809b35009580857408003df012138806e02a6ac003a0800a3102daf8802c08058a902eaf080100867d1100003080b0085f9bd000070801008005c9018c90803c080823f0043f88032a1721400b2080076d0409508018080299b001020801a080052909e9148036bb4d40000a081a4c10005f48056080999b000380800c081f5af000668805208003fb0037bc826401aa24010a080051117c398814e29532c007808009c70910ec804a,
  0x8231010008048048080000d2aea5481800800b93002f34825e08001f7013128804408035c3026c208006125a44004001af1c0048080033705bc5c800c0848ce500008480205456a400240800139023014801c1733f4008c08018c70142b480240be444001c095aac50000248026080017b2e6b9880280800851009df880620814ebb0034b4807208003051b001080640536e803e408002e7172d408078095bb870000308038080975d006560800601b97c006c0995ac900001c80360800f591cde10805a044fbc0006081c621000110802404b728002216fe9c000e08058a300aa18800644fe8400420804d83002ca8801c0a5c600062080161900418c801e0804a390015e0802a088f1c012422af94000638c3b800140800049038db0811a06bd7401d40418340016080ad5f00085880140ae3a0005259d1ec00e40e7954001a0f8ec000343034c8002a,
  0x8018fd03321c801e08017cb021648800608228ef000ef4801808461830000fc81a0082c66f000344809a0801d7b003cd8822423af50001c706878026608003d700be7c805802880c000c25bc9c00d406ab04016c9de804001eba733800b608001a5009ca4801208139150010e88004080008308001b13c8011002608131cb0021ac80460800cb90053e8808c080076d215b60805a05bb1c0012684ff8001001e88800060382d4002608035bf01925080780815f670000e08064057258000c39bac001e8094eb00082089b4402e423a7ac002802433c004a080c197005e4080248c8e28014408030fd002f90834e16ba04000608025cd000a1880400801c2705d498802405df00007208cde4000c081170500021c80660806791001b78802008394f70000b880240217f0009009715000286498c00012a83834004e16c38000c6,
  0xaa58d90000088058080002b07f008803608027350006e480f01181640090080247d019c5c8168080574d0005ac82fc0802d43030cec803a08496570002d0803208008bf070db4801204db8800ca08018d7001cd480181cf68c00740bbef4003608005030212b0801c15685800140802cb3013a5080160801ec7001b3c802c03b5dc000c01c78c003c437eac0270084f41d00013c80100804a1d00ea9c803608030590174908024026868005a4c188c0030076e0c000e0800b110cbd288016081a69f0009cc801e080177b06e010806008004550130b080bc2de2d801c837feb804140800295080062f00a6a1018008007cf00bd208070080003519f980801401fd48000601d434000408009a30068048042080003d080004f103741001808051df02f3108006080003b080045d10d31d004407fe1c004c080e819000324809e0800de7005e78802a0814b790013ac800a0800c070c9e4080123e17740012080664d000258802a,
  0x28ab000460802aeb000684807a08016db013b70801c11317801523828f401ce04ca7800c00413f8002808006b9002c28801e24b4e4001208003590068288012aa4f240020177cd4006608002ef06cec8802290eb8c005c080093503e2c4800cb0daf4008a9935900456039a9400042a45fc009608fcd0005408000711c4088800605e32c0024bda704002008007d309e464803ad412a0002a0756e4000608003f1091a4080c208101c9002e9c801e08011ab003a00812c082bf810009e880fa080035b05ccf4802608001b70575f88036081831f001db481e006edf400ae8d5f6000400715e0008408005d1019ab88006080028d03b04c8030080016700e544802a08005a7a36d58815805b52800580800685003378800808035410040d8803a08013af37b864800202b9d000040b91d8003281dc0c011e080008b02bcc88200,
  0x3d0ec00744e5e8400de05fde8001c4c88a0003808020ff001d90806c4068b800421da11c006a08003b90138c081a0080229f002300801c08007373dc06880f008000e30164e8802c2e8e50000a080357d0106d48026080003d03f610800482c3f8001408001fd21f40082a408002e700cbe883cc2734200056064a0c002a0801fbb00cb208034080023baa0ef8801a0810003000374803608003e51f5bd880340800a3d00a47080d80800053080092b033901008009220000180800283005b1081380240a0000603d9dc007c808cbc000eba2cc0002405387800900808207003ff8800c0800347ce4640802a081716d00040c80600810c330005bc8006080109d0012e08022080063d03165c801e08047dd0043e080780805623008d3080a40252f8003408030a3004c808072080011b02316c81a41c1f640236080022d08b64880c408013372e2a208020071ba0002a0803235089dd4804e,
  0x80e68d0001008006021e14001808058ff014cfc806008045e300201480300800a7f006974856408022e105b7b48010080028d425124801808009d9001674804e0800223007e90800e08026b3002b9c803008011e7289514800a1376a0001a01fa0c001689df0000540aaf580014aeb8f0001c063a680020093ba57000038801808359d70000b880060805071002084802e0801a0510a220804e1b01ec003808460cf0000c4808814e8e4005008b6be1000014809402deac03d402404c000408002e70404dc804445cbbc0036080085905ea68801c080010f017760806c0800133080015b0161e90030021498019e027f5401e60be860013202a8f4004e080015107bea08032084ca2100005c8066080307d004430801808988c700004080160800047d2882c802a0800eef002f4080420810e2b0020ac800e080016108007c90111a1000634688c00240438c4009c0804d4101e58c80360826f410001788076,
  0x80312d001ea88068080046907d6d880601dcea8012c0196f0007c080abc500a3c8801408004d5037e5080120804903001324803408020b1001f4480120813283001a40803008003fd009660800e0824fb500039480280801bd100780c80600d6ee4007a080189b0053c0801601bb7c003e080016f020978800603398c0036080f265001060806c0803f650019b880069a9934029a0a28b210000088204a3b38000300800a8b01fbe080401944600048080246b085ad08024080195b000bb8802001dd98003001b14800de080024b0accac802e0800757059c10806008004c16c5b5083060c79440020080c0ef0038a4809408019a907be4c803e08005930505a0801c080033b0aa268805408008f5127080805008958190000208030080061f00ed8080de08095b100976c8034099d9bd00000c80140800fd1001114803ad92840015608001e70f4d4c806012ac8c00540800a6312a86c804420ae0c000a0811bd50032108308,
  0x8094010059648036080009d01a4d8802a0803d3302c844802c11c9e401da085a133000068806a7aeb9c0006056ec800080805d310136188064ba6ba0002a244b54006e080527300c350800a08002b30304bc802c091cdd100004c802e080001f2b6c6880e4080055d007c20803c081db610001f8809008019c71120f880300801a2d00d908802c01acb0002e1f48d4002a0eb7a0001e0f060c0024080023918ac5c824e05eb8002da080cb87009414808c100139f0010ac801008060df01beac801a080025f055d2080400823ac500066080061dad440120080029500b85c800205663000041430b8002c0cd2b00078080df5b0014c080e208002d78a9dbc807e0a7580013a080745d001dfc80183871fc000a08059b3000df8802404ed80004286487c00c208005bf007f18801c082be73000540802613f09c0048352e1400e20d422003a80800a21006c9082ac,
  0x34860002408008ef00850880541639500030080fa97000a50802a0809b930001ec8014bb312400280801e95010014806e107f68004263e5e4001853b0f400300b4e74004808002ef10538c8028081ab0900141c80060805fe7005448801808005090076c880d8ce8f080074080cb35001be082520815bfb0001fc8052080016f00a0c88012253e6c00540594240048084881b000204803c028c8c009608089390143288024080003b08d81080200809aff00373080340807c19000c78809c08039e500b4f080d40801b5500099880960d81ac001009d33e900000c803601a01000960c93b400f806467c014a08000610d3ea081d424ac78002408000a3080290807c028f3800364f24ec0078dacfc4008a01cbd8008c0433f001ce08001a322db3c81860813553000818800abb88040020052c340010080039701719c800e84e498000a,
  0x8005bf011ce0800c08011e70ca07880c4080040fbcc64080f20812f9100419c800c1c0964001e50e408002816b948003c0831faf000240804e100006d15882c801e08a42550000488128080189d00131880483faa98001c022110000c088ec91000078803e08ae92900002c805808000472a8244803e0804e91005d1082aa052824059c096ba40004080389900270c80180806c9700ab3c80b6080039717a5208046d6149c00120811d3b00093080180acb0000c808043250049f08058082140003e083981500007480460903780038182a580024080022d6ab1008018080af33000a108004cc69a8000208039910016648018080207702952480160800d8b289a88801407b5c0003a1341e4001aadfd8802ee080025f08006f10082fd02ee03e5a001f212da140102076d6801807296c8004c080059900ee20803c082ee1d000078803c08005e70991b080260ad93c0022,
  0x8010390b1368805808004cd0046c880900805ffb000be8800e08035ef0017b480600bca940022179a7800140d3b40007e0865af10000348036076cb800360833f2900016480100800d03033a8c80200800be10f9c7c800a08004e101c818800223f20400104a2fbc016a080095f004100810c1c8678011a0802e0102f2ec805c3a4e4c004c08126490006fc81940804417000e0c844a0f2af80072080ef9f000494803a08003a90344108026080188507bc8c806404365c0036a0ca70000808024d711b6c080420800c61421ec480540383d4002a0af5400046081b677000f6c8006080402b001e78801201b6cc00020807217000280806408b3f800e013307800180804c0d0003f88016080135d00279c8018080003563627c800e0cf13000d60803df300365480c608000e5080025106cc79051e08022ed0119a481a2870858006e2fbdd4006a07123800148152c00030,
  0x8356e90001d0804c0800425522258803c89bc80007208f184001808010a34ee3c480300d2fb4000c0800b9300c8948026080244308bee88034080009507a0408008082af000220801d890152c4805408001c110bc84802a0cf990003c080006b105108802c207820006a08021405d60801273011d60810a082fb0d0001f482620800b7b002418804402ec40000c01a5b8006432e1a0002c0801a8901c7a8803a046254003201f57000300800e170018b0802808001cd3d51808002080bbcf003824808808000e9080015d090abd00360c42000014080e4cd001dc8800c080041935ce4080f405a918007a1f471c001e033e78002208028f70183b4805408039bb0573e4812e08041ef008a20838e4029b4000c0802d070010ec80380805633018034803608008ad006dd0805a03fc4401f2080011902dde880dc08007bb00a500800205015c001035bdf40006080094f03e31080bc,
  0x37c70000a0805f650003e4806608002412f65b080540824c4f0002b88038aa0218027601c5ec03c607be8001bc08328d5000628801c19e0f00014095c380030080162516721880a008cf7a5000078803c0800aa9b5c6b0800c08001bb00871880a808578c5000258800c08158c50008d080123c6a2c003008a90c70000248036080031300d6e0800c0ebc3800181488d8007208003b309618c8012081468d0004b080083fb140006609270f90000148028080144d009bdc80660803acd000918800208059e301f574804208007c90613f0800a09360c0054c5771400bc0241fc0378080064750dd7c828e14921001da0f979400dc088fa650000fc8096b76eb8000206a504001c03074400326f2828000ab8c494007834b6840002080a7e300ccb0802248de54003001e4d4001208002d771c118805a2e9dac00200801b4f0036dc8042,
  0x3571bc0068080425b0016c4800a665d90000603ae5400380800137080082900e36d002233981000065a2f9400a25fa9c0004208510a70000fc800612e910008a08267ef00006c809217f00800c01b7ee80106047124005008636d100004c80702dbd6c01980bb4c4000c080139f000f24805408012bf00230481c2080045d0054a88138080366d0048a880020a05ec0024080035b840994805408006792ca08c8042054b300016080a46300021c803eb792a8003c028010001008036ad0019b080560839e0f00007c80420800b2901f72081ea60a2fc037408047230486ec8042886120001208000c5021ac4806ab354b8002c08211bd0001f0804c1aed58008a326334001a01edf0000408007130037688014334b800006258d24009c09088c007c1de5cc0020025ef4005a0a087001a40803a63030f98800c,
  0x80d2110012fc8048080202d00110480d40800e57004f3482c20c172800b408004272e2fc0806808008cb03f8308046080142100534c801e053418001a076c3c001601f7280024053880009c080371b01a2f880140800eef012fe08010080074b006900802611f7ac002a0848815000320809408c2fb9000018801401c67000180802a2f0cbce080160801613001a94801408009c75f545c807c028c5c000e0802f6f0a4cf8804e0802cad004204801e40eca000ae08006a35ea08480a008004c70e2f448062080c3250025c08006b185c400520bbcb002f0a8107004440654e800121ab9b4007e1c65c8002a0736f4001c512c940036080141b001b9080481e1c800038930e900034080003b080004f04ad49007e3e39dc006608004190bf5e0803c080ada500016880ae08d1cb90000848030076f4400980803b3904673c80100824c1f000b0480482fa0b4000c,
  0x8000592a7038800e080055d0993dc8076080bb61000210801a13b13c000c032fb4000a083a3190000f080780ab90000180687f000187c6fe0001a08001a504f444804203a1d800940800b23006e40802c02aa180058084e1df000078805a0800a8b05d174806e080267b01173882b6094a63d00002481401232b40060080018d09f4fc81c6073290015c086388006008000c5026718821c08032990006c0800e794764003a1153500030081ed000380808a19000e2080640729a8001a08dcac00360800119019d78801e051304004208062db0091788004368b50004423eb0800120862ee50000648046081ef6b00016880da083502100016c80360a9e08b000008801c08087590001e080f208006a1003acc809c03286c012402aef4043a08266210000b8800a01b714000201fd3000300801f97025790801208000e5080032b033b6d00582d9a14000c,
  0xa788000038cec1d0000c01ed48004608022e10049d4805440e5f40056080118d015f68800c0800fa3003b80800c08cd579000058803608a897900003481801cb3ac0186080c96b001ab0803a08000b54f5f9c805403639c001e50dbe800240a2210006e067a84046208f43a50000108070080f2ed00213080900800329300450800c08060d900c82880180efc88005408016690090c080420800d5500147c804281b5c8000cd7382000440807f8700746880460a431c003c49c35c006c0803b7100aa348002139b38001e080c3110002448028080085f001f2c805a32db88001408017230946108012082a75d00014c8064084e2b30000e480e60801f850047a880a00825f150003188146048e2400cc042ee4016c0800823004a7c8006080040718ab30803608298f70005c480080803d9d0044d4803c060d9c000402fd24004a23f9c003de08e0c7d00002c8016,
  0x5216c00340833ecb0000848014c2c3fc005a086aa001360805fc50219fc80e40800f5300150c80200807e4700fc8c804608003d111cfa080b40b6dd806660800df30e037c816a082aa190004588004080bd8b003090802a080049d00396c80020800ffd037e28805205b47c001a020260000c0805d19000ad8801e080121f001bf4800c3104cc0024739d44000a022a8800024c91bc003408002236144fc80ae08007c312a3b0801a08002e3008294801c08021410283ec808002a224003a080024108002ef00d8f1007e0ce55c003808007e10080fc803608b9b2b000088818a08009ad0459b486cc0804ed701c46480ba0805f09010f088042081cf370003848054080cd25000b4c800841caac0042022d98000c08000b524716080ae05eb3400060b9ca80012080015d2ca94c80520197d00002080092b214e1c804c0805ed901c9ec809608376030006a88002b5d524000a8825700048,
  0x801e4d0010b0807408004e11ea618806c01e850004631a5d4000c080037309d9a4801287fb580006c0fbf4003c0800851010d64804a080020b0bbe50811e098a5e300000c80745f6a2c0084a9f48c00a6080030527d998800c080001d08004810d5c0100900800a63473b2080060808eaf001c5c8048080022d1d547c827208d3a35000020807e0802d070290e480960803a870090e8822e080028108003a1011ded0028080097120ee24800c0800371018234801861068c00182106840012080040904f470803c083ef2d000348804808553c1000108806008043e703e0e8804208000b3024b7c801e0800bc300e41880ba0809733000c6c80e0080f7bd00030481842717c4006008adec000608051a7020d60801808062ff008910801e08000ef08004a300f325000c01e654008008174e50001dc800abfef08002c0da050008a2fb46c00460803e65001b308026081cc7b0003ec8052af24e00032c7c3c40004080254f017b448008,
  0x8021a10070a480020b14d11000008800a08102f500333c802601cca8006008003cb0e36c883e4570980001c0800139416cb8806009b443f00001880b679659400160831241000210806e0800c2f01481c801c08002692bd70c80022181c80484d8f990000c0800c070f1ba880e4080002f4e2e50802c0802905004118808a08004fd0a783c8012ae1ea0000a08000890e580c8006080020b294cc08024080157f003138801e080614b000b0480020803cdd017a5880460971ac006c0800305049b9c803e02148800281020a8003806b9d8004c086c6d9000180800e806df4009a080085d0054f0814abf9e4401f2300000358d798819491ed7000d8080011901c8e0810808001b108002a502de9100880bacc000500597e003420c01c40012644d28002a42b374006408032f907e174803c08082d5003e34800804b3a4000a034d400012080075700a014801813e03c001e,
  0x2628580006080671f001a74803a081028f00022880020803aa902df1c801c08016a905d3fc801230eb980086088818900012480121699a8001268eb4c000a037500010408159c1002918800407bc9000420800c110337d4807a48c388002e19452c001e0809c2f0004e0800208003ad4a64ec80280801db7029cac8078080078b005d0c8062758678002e0a2af8100000c81fe080615b000480808c080018d028f588036024d34005209427801a60953e9500001c83fa50db88004e05da44002c140594006c08003c70053d4803408047e1024b6480bc08217c10009c480b203c558001408052c30002e0802208b2b4001a9eec58008806241800440800ae50062f0804e036ac400d60801f97070fc8808608005d503bf2c81a8080228703e28c801208121f70007f88068080010d2214f880e2080026b07b0fc8002348850004c08038e3000e5880141976f00022,
  0x43190400500800dd301954480100c0ec40006080002f06fb58803608034e10166bc802c9b98dc00180800a1f02cb348010080014b93276c803c3a0c440018093a83700000c806607fc20010224f4a400a2137e0802ae900cf400300a91540066a88f90000408003a1008478811408006a3003a2081080800139080014b1631d100c807244000b430075801c00bd8b800b673cdcc00280c2a3c00263d83b0001e080006b06b1c4805a2f0320001e0814aef000ae4800a76fd70001a0803fdd04ed3480480801da5002c74805208023b105fb08811a0802ae302e9bc8008082060f00014c8010020e74001a08003d703e47080100f4fb0000c080dc99000228803c0801f1b010e60808a0526d4006e06cd90005e0800101080017f1cac050050080e75500031480ee89f77801ca07411c04ea0801b650010b080b008008c301d6b0804004dcd00014,
  0x44271c004e0801807107ce8802463abc0001e05bd0400140802ecd000d54803c08009230018ac8006037438001208091f300022c800c31dcec011808003df006edc80360802ab9028f80801a08093f70080848022083ef9b00058880300935880098930b780010080002908001af197aa90014080015d0800281013971004e08012471554f4803c21f2a40042080038b00536880d8080027705d90881080801c4f000aa88112080013d00d31481c206f0f00020427390000c0800061124c18804263100c00100800295025dac80860803bf500f698803c01dbd0038a0d34d400120801741013f488016328cd40006080023905334080ea080569b018aa480063e076000200819259001be080240a698c1000008801e01ce64004008060850004a480120802429005e3880c8035cc8026e0225840146080083fa24000817e080110511664c8062081c26d0001c0802a0a39e4000c0803e0500395c8010,
  0x275cf0002e67c6bc00320807aa100025080580802485004bc081ce0803e8700a0d4801a03f4d0001e2dbcfc006c0800a8104c64c801e4398e0000a1539b400563e2a20000409ac31500001880660805cbd008e44808a08007b500b3b8860e080906d001a24802e09b100001e0804625000a5c80060801091001c98801e1dbadc003e67d800001c0507a800200820dbf000158803ab8dc4c001e08002ddd34b688030080006d08001070b1d39004a080b11900b2e480640800fd3002c7c8032082959d0003f880300814a3500075880287dff280014235960001e18e944000c0800175046b74809408003c700d32c808c78b3240054082a41f0002a4801008235c002c08842c009a08059e90160688054080363b013c50801202aa44001e08026f500fc30804e0803a8700063c80c2080529d00ea7080fc292b6801000264a8033608050a100324c83b6082947700020080ee,
  0x41e8800160fd0bc0116080068300316081662abbd401dcb2eeec000a098db55000018804e08006f10342cc80120d9ff800de08019db02237481829f30680220081224d001788800c095a30006208011053a606482104258c401126642d8000e08042970028048022080a12f0037f8800208002e31543b4803c08a0d8f00004c80a60a08c0001808003970939f0801a080015b08003350541b5017258bb28014c08012bf3469a0801608063c5024abc80241809fc001208001fd015c18802408000d308006a1016201001a0801f9102d08c8064080057727a1dc81e8086883d00011c805a03328001ce2e007c034c083b7bb0000e48008080048b01a76480a008176ad0001748030a8a6ec00cc3a353c0008080083f00437c80ac62bcbc0006080e8790002d0800808049b5001e80801e080172703029c8028255e34001a757ac000400800a31380ac0804a06772c000c0665840072,
  0x247dc0084bd446c00160800449025c50802a08c990b0000248008080606b011d34802a1bcdb800c608031d5001e44820a081f3eb0000888102080149900f79c80520800f6b001650805a037eb4000e066b80008801deb0004e063b940012080056500e5b080300805e270027f0805c08000e308c9d8804808834800c408000c7051d80801808f8d7d000030810a08191ad0001ac80240263b401fc84027c032c0816ec003a04de50000808042830006e080520800b5760db0c8006a454d0007805b9800014239af800060c72a0900000480540ae62c005208000430800101b54a01044608029bf0066048046080052f016cc880080810643002c98801205b39c000c650ce4002408041bd0005a480be08005a7239aa8803e020a940012038f38001608006d909e214802a09616d70000188006d07e140020080187102eb9480120803b5f001cb880240801d09000d008024,
  0x800107021ccc803c589704000c080013308003f500b7fd001e08006fb01b46880b4080b50d00807080200817b7f0022f081de08003b30a04c48116080a87d000e6882460800089026da481c208088d30060b880c60800ffb0163cc8010082ccb100009c802c05bd0c001810799c000a020250004e08002ef019b54802a76a1c000141269c800100800119024078803c0800d03083d008024119b68028a01dd5c015a080085f002490800c08e27a1000018800608077e9005904803608003b937476080260805b2b00530c81ae0823c2d000168811c056c8000c40800ab50061f8801202e9d4016e08139d50003a8805408019991bcf30803805566000543cc998000a080281f0f048c8138196f2c00505615e400480801795079894803008054710002e48012080076100a600807008000b508001190655e1008c8e0a0803ca0f2ea40002367df00070d1ae10001808005e7be1ee0800e0800a850048648060,
  0x3989e800380832a830005c88016083fac000242651800880317b800200d61d80012080157f000c4480540802e1f03f17c86ac9deb6400020800bc300d8a0800408de941000018803e15a48c00482fb5dc002422bd24004075b31c004e036c180030061c6801627a7e4c00020802e25000bc08022cc6fcc005008000e9968f6c8006080538f00241080a01265d0003c08020770020888036080003b06b70cc02a204978002a0800bcb001c8c807408039af00202c800c080275500427c80cc08003c702b6e482440466140074809abc01ba0800761014a18825a4dbd8c0072ca06d000160480e4008608005b3020098801e080232f0078bc804eaa2ba0007e08199d5000134810808003a103dccc8058075c9c00500a2c1050000148012080074f1245a08028080543b01fe908038039ce0002208057d1007ee48036080060d9e77b08006,
  0x800a4900fe70801e080406101544480203e8f64005e08032b7004638803808042cb02889881540800b5d63ba0080da08020ff001f84800c080017f0197e4804e5afff800400809e0b002688801eaf40340056080759d000d308040080010708001f3101f110146094405f00001c8138080bdd10018ec80fc9c442c001010932c001a081c579000088807c10000f10a49d080600242d000541c8768002c080091d1c2ad08016080098f006c54809c529be4004e9a9bf00020080fe570007d080b2080060d01f74c8230081cd4d000af48190080008b01f5b4802a084af8000c08002230172e0801e08015970f333c806e080062304976880820800d2b00294c804408043070061e4805e080015d2bc5c08030086ab55000120813812687000267a587c00120800971001b80800a08008ef003bc480320802ccb0107488004081241b003f00801a1d56dc007609642000a2b353bc009008822400a41f7c24011e,
  0x8b83e4007808012df0079bc800e08001eb12e81080ee08015c50060cc8018039f0c002c08003011dfb1c80100802d3b0016a4805408023510d43c480ae025b780008080044500d778808a080320900a7cc806a080049d71691080b009529003ca080008308002811200fd00027acf78000c0800af350d460805e08000710337ec80d4470fa400463b7bd00126080042d3c3b648074080009d048ecc800408034ff008b8c80260cb5d800120811651000adc80781e2abc000c0276ac00480800f2504443481cc080e1401bc08004a3332ed4801e90fae0000e038efc0058a460dc000208009230041b08046321fb4001a1ea97000f60801eef160aa481020800b650042a0821c2650a8007009ece80012dc164c0078080022d0800425012f9d002431053c00680800ef90031b48114096926700002c805e1832e8004e081281500030c8080877564003c019904000a,
  0x80047f041e38806e080e94002a1b5db8000c08103db0002608004083a25b000048810408007cd1287d0800c26cc08009002b4480010080079f6806288008050a080028250908007a06179c0030080026901c3848028ade23c00060594d80090080399b001b78802408007db071dc0809c08005d52aea1883d20ac9d400ea086750b00003082a6080014b062cdc80360800cc7057e588074080d82f007f3080c609472400060801b911bf578801008005f3006c488018024258000815bb58008a08128cf0023b4802a1616300012093d73b000014801c08019fd125c7c804263c210003808002bd09074080580800049057ed08066087b2f300003c80bcda638400bac455d80006080d94f00116c81184c8114000208075b9000268805208013f3001df4809208014e70d403082100802b2703d390800a080107905c61c803e03cbe001da4983d4024c95d074004c,
  0xc1d270001e066e2c005208001f7b0715080320f5ee4003cc443a4002ea8ad88014a5e47e40066081edfd00007880261a2f7c001007392c000802f164001608094130014108024080031308005290053e9001408000f1197c60808e34a37c0014080158f00462487561f027000304743d00018080006d0800097067ba100520800b15012ce4805009479c0006188b70004e08a47c004201ecb0001226185c000a0855ce1000198800c0801367324a20801e7dd7ec00240800d4f09180c8026080acbd000a308082080017b2171c4804208001cd017da8808c8e2b90002e0800b47003cb4808a081531d00090080380b87b000360c6ab40022080028102022080800b0720000a08009f748734480543ab1d40072cd5cc0010804b630019a088cfb700011c82da0801229231d6881ac3263b000d609194401284d501c0046,
  0x6abe4000208029ed0016b8802e08000c50c3d74801a0800607025d18800a0a9944001e054a0800180800ffb001cc88090080d4ab000df880080803259007a088004086c70000e0802b310037ac8018080a1ed005c5c802a14d95000b808002e306e1c080569b71cc01a26d545001b8c99e200148080026505c2b0807808000bf0e3b20845808003f100e7b080060816c7b00118c800a072b70003237cc04004008b6aa7000054801a08004fd018f08802a2688c400940803cd101b63c808608018eb007e70800a03f23400121b5d78006608026f5003114805057212c001c0802a83043fbc803c08002f90267b4807a08019fd080258801e27261400280801b250102e480740802c69000bd4800c08016390021d4806c43279c00a008000d302d2f484460801aad04299881000552180072080144d16476c80d208018fd001a7080de08135e9001b0c80e0800014005e080743f002a788044,
  0x62d39c00080800ad900280c8006081b34300146880420801093451ab480047cd76c00240800fe900102c802687d52800180247a8001008032e900427880780801d950407e8804208102df00075c804a217180000c2563b8012c080032b1eb63084a808076c3001bc08014080063d0039c880de462854003608024c5001030802e084fb4f00027c802c088283500004c804c08000e500f87c80fe304e28001e08e87c006408083d5000d8c804203e820003c0800b99003cd8808609becc0028080ae130002ac802c39d1140010287d24000e0616280058080629f0147a8801408a8e000480839ce50006d08012080b0fb0005b4800408001df00e6f480ec09adb2f0000148054055694009a08000a308002a10afb3101b0082387b0000f080440800301080031d007269067208000df091edc8016080032900d818803208003d7c4609481d80821df300048c80b00802ea3003794800c08900d90000dc801803aa3c0010,
  0x2d47401c2081dfd10001e0815e06f43c02740823b0f0012e48246081f26d000e10812008000ef2fa810806801a0600016083095500014480560800fbb15a3d8801204f38400707c1514003605e578002c0805dd7001940801008095b70004e080b05dafc000180800089039d10805a0c532a7000004803685e230009c0538e8001205b3ac00166321d800060801a3f0021848032080136d05b1f880e41cd290016008001af01455080540800fd300de48809208007ed00364c80cc3a279c00e40a15ac003c080052f05566c8592d68768002408001f300dda080128371bc001e08091f3008a0080240800b1b00a5d8801a11ab14004c08033070430bc803209094b1000028805e18aa1c001808045770427bc8006082ec8b0005108056c30adc00ca0807baf007fb080260801fb500148c8034080044502c454822e1a25c00048083136d000090801e0806779000a5c8030,
  0x8039e50109088018133488048ea2d5bc000c080999b006a0480360806b2700c7e8818608057a1012ab480300f09d4003408021a1001ca4802c0806a9301de1c80281543a400020807c3700ea8880780800c95001748803608459e9000034806a0811a79004d5880180c07c800180800c6d00649880180802afb073a58804208000950b1bc4801a08001c920cf20807e08136db000a6480520800251080048100cb4100b6080013d012a94804608021b3056c5880f008001df08001e70101e9008c069a10005e0800d130050948252080c829000f30820401a20800560807d7700124c8036080017f00a5d0800a668bbc000e1e76a000760800281024504827e08d5c8007008024df018588800808034810048b88144074e40000c01ac3800220801445000c84800e08024af0028b8801e8f24b40028d3bfcc00aa08001d300ecd8801603a5cc00300806d3f00060c80d2080092b2756e8800208007b51c7ad4800679c2280082,
  0x80021d012500804608007ed0bd354800c538b6c0054080060d00339c8042080770300555080d20801a1100468c80200806ae1001a1480520802f450028688024080006b02562080d40801a89008cf88024c53e90000c0800377129ff880a81b063800ae1c048c002ea8a4100020083659500041080340804e4f02f748808c08005090829f080100804d8100e2b0802c06f4e8001e0a531c0006080009d02a7f080540801a9303d7d8805a84da9c00b20800b893dc110819a081a12300161c807c0a55c404be036e6800d6774ccc00c608000c5080017f320551000e3c2cbc008808013913a4cc48026224468000408017f5012c90803e099ed400768d1a88009c080016102bb90809806a720008408001df1c0a68806a067a1c00020800503030200800a080102513c0a48008080156b08936c8006034750003c860258001e080eef100019c800a066768019a080022300f7fc80d6,
  0x3346800120420cc006236c280000a85305c000c26cdfc00c617779800180569b8001408000f113e1d081fe6e2a9c02fe08006f76161b8805c0ff6400034080011b08003ad021b29009e0800665003dcc80180a430c00be879570000612a584001e0808803000d98800e068474009409dbe401c80800061080a5481b008005d50d4634802003535c000a0801115003360800608010e7009edc801808002dd019e6c801a080c0470001f0807808002a108002e70056c1000619c85c00240299b4000abb0f08000e594644003c080030503aa2c805408005e702852c811e0271e000c808001a50273b0803a08001850a307480447a95f4003408071ad001e9c800c749d9c0080086870500004c802a080a9fd001700807e1830bc00ac080010d04361483a401c774034c08004bd0090b4800e080097100b2f0807603c21c005c035dc40006,
  0x2b4e0000a08cb14001a0800c4124c0f88112087808500002480d21c1cd0000c0e6a78001808001f350332880e064a128004608001b705901c80c202c4380012080006b08001c9025f95002809234c001203bfa0000c558138008a030054000c080005902b05c80c0083ce9f00009c8020665284001033525c0032224a9800045431b0004203413400b61a0620008808062dd019e308048080020900e4c080180826ef10003f0800e0800977064c84802802a48c002c0196fc00e4080014b08001fd00f85d005a08004eb11053082da0726b4012608002a103153083920808b130137b480c405c0040056b887d8003a0872fd100009c8038038b0400040869cc700002480140801b4f03e3d4802a192530003a01db44000e08003b98bca008088adc9d0003cc21738006e2c4a04002a36c838006622a584000a,
  0x1a394008a49f728004a01fb2c008208001bb32250080560c22f403422089900036407b9c007005a1a4004e1d4dc800f60803c6b002514809c08041f3002ea48026079ef8001e1683f40052080bf87000528802a08053db01a57480380801df90025cc8072081d2010012d0821a08013f3004d948014080004331261cc03a080119b00126080920800de50015148036085f6c30000d081860836a090002a4807c1cd91c002a080040900a608805608088430002e480120a4d67f00000880820814d310001bc8020059fec00760800223026b0880840804fcf000ff080a20802b3d0069cc81740810f750008dc823a0953100050081f5230003b0800464018800b61a0fcc001c080067f003c548020080222b00c22480ac0800f9531128c8008080b4e300017c801608079d5007c508008c774a0005e05d48c000e3dc82800960804f0700e404810008000430b445c827e045be00060,
  0x800dbd008ed080640802db30689e882d002e9c8002a17040c01500800d2b0172ec800e02f7e800280804d950089b8800808000e91dbf788018617638002e08004ff1b876c80200800a13501b0c8042080b0e1003b68804c08000a302a2d0810e08011c50b12f480e4080dae700017483360800e3b5a9ea0806c07bb280038080391d014fa88060080026b0062a880720252bc00240c2a7c006c186dcc00060815d370003c8801e20950c000c08002d732972c805a080043f05dac0806c26093800b408000df080016f016601002a2ce9940030083f7ab0000d4808406b594001603b148002a0987ab700000c802408011a12c86d4803208001390ef03880280801afb012f488014080535d00e0608034080024b053c588014080055d0113b0802a08009d900872c80060804645004510806c01e5d80228085f1fd00002881660805f270017f480501d5ff4004004fe3c005c0808f3f0065e48004080678100ffcc8018,
  0x80067f005e90806608005d10167ec801e774db8002227e274000802b94c00240cceeff000004801e0d8dd0001e21155c000a0803623001800804a0800209010024800c16c604007e0803a03014fc88004080f2bf001f508290086a02d000050808a083ba4300016c800608372d10000b080b408003cb97ec2880180a1dc800040800233013b3080960802419000ccc801403955c0058081a53d000384801208000ef16963880a408019ab02f500806c08931fd00002880700228480014db19a000a8564cd001b0dbd1b0010e342cc401b60800a9317c438800a08000a708002650be015003009051c00360800ed53218e8802a0800cb92c98bc808a08006f70047a080121c00d4002008030ef002bb4806493809401400801b55000d9c80844e3e840024a0076c0058358a1c002a0bd7e0001808063670036f08018459cc0018203f40c00e4080078b0083848102,
  0x2f0b4007e0802fa5016e7081aa070744009cb7af8400403160bc0182028be00004082399f0000d8802408004c10078f0804808000171a64c08030081593b00096080180805e2b001dd080500800b99278890813608002410236ac80ba0802f0500d2f0815c08018b301df2882f0420c9800d20801fbb01681480ae14964800880800377080050900ceb90026082956f00056c805e080f293000180808c08166850000f8817408002c5cbdc808012041d4c0084080037301454c80222d9cf0000e08008ad001ce4801063e7fc0014080028369ee9c80167ea680002a080067f2b2d148110c37fac0064080062b00d74c802408007d302f97c8054a64c7c004e080036d00b718808a08001c14c773c81981e0c3c00d208248f5000bd08006369d4400503fa574006c0800c31008e24806608219a7000080800402fe98013808015f713a35884920801c3d04644c806c0801139156bf4804a08003e50e3ee88024,
  0x800cfb003b7080080802a970051e08022169b0c0072083fbd5000048802c080221b0026e08012080610900a21c80840810e4d00037c802808000e508003370190a5002067d534003608008e17f958880c444e7d0001e042a8c002401b6840032188648005e0805c470003e481b6102ea0011608000a3261e0c818615411800960801bbf000adc803a0801c330333a8811a1280f4008608040a9014798803a081ed810000cc83780805aa100551480360efec80026028ffc0024080017509bad48024219a04007c075f9c0014094468f00002c805a0804eaf000568809008002331f3aa8803008005ab00d958807008e8e97000048800c8b2e10001a0309440012080b65f000308800a08103a30029dc80380805a3b0005e480b80405cc01142caad400ec0c100c0072681f20006c080521f017a68800a06caa4003c01ab2c01ac0800137080027700fdad00720800c6101ec40808a,
  0x154d9400382ff5fc00820800edb00516080a4080e3630075b8807249119402ee080035b080067f006149061e080008b08001e71359bd003608024d90a77d080280801cb502736080063fd50c000c105cfc0014080011b0e405c808e08317470002b88024080006d036ff080201b229000040300780012b0c88c00060808ba90034988018a33ed8002401c3800002080690b0096dc800408008bd002acc8018080094d4d3a54800c08009a927fbdc8048082e9ab00009c80260802a9d05af50800408002c51c1118801a0804dcf03140c810608011a10024d8802a06c66c00860800265007ef8818617691400040813ab70001ec80240801ca50a617c8038052f0c00060807807002f308040191370001808013f305112082ea353f1404cc0800251008484803c21a44c0002080109d001a988082080156517010c80306ce3ac00560ec7b800480800557b18938805e04683c016e31a1000048,
  0x80013903c0c0802609091d7000014803c08055b702fd14803a080125f018be880aab54534008e01f8d8020008011d1001688806c0801e490b6e40800408001c9024a08801e151bb4004e0802fdb00dc2080a8080e1d100087080500802a5f003bb0800a080060d00cf6c805419b54c0026080071f0b2438806a0508a4001a3f0820004206f87400e408001c9c19e6480c401a4840122090a8a500003882d60481fc002208a1749000018800608000c102592c8048080013dca869c801e0800a97b13a80805640e8ec002a080055d00b680805833ef1003da04f12c009c08009a3003dcc801c080c56f0019ec80360820335000cc0804408003cb0b222880a01e65b8000c0d0320003c080017b080035f01180900423b61b4000e3e73c8003c08002a1080034700bb11004211ffa40036080b885009fe0801008005cf0b0dc0803c0806377006d6880240800a1f01b000801e08008ad00c72c8006080049d0352c88012,
  0xf15a8002408011fb0214e0802c080b0cb001118800c080648d0004d0809c0962a8005e0802f4d001674803c0a3999f00000c801e0801d3f1c567880560800e27001cac80360a55b0007c080040f0081a8837e0e84ac01ce944820009c08004430063d880d408008db00260080a608011270239648042080788b000330827c4975c8004e080064700d65c800cbdbf64003e0cce0800120800c77011224802a08057c5000e9080160800095080013301f8fd0038074b9400120801ab1048430801808005db00c860801c08002e7007ff880360359f4004a03f29800be1714bc000208002c50ab5188012084589f00023c80660889c81000028800c36e960008a39bc3c003c09af24001202e73000422ed99c0018080375d068194831208060e9001fa8828603ca8c00501f2584002a0800445023318803a0808be1005ba4802a08079f300963080d24e13a4001a08000e9033d78807c,
  0x99b0c050808016b500d1dc80b611e940003008025070058a0801c080020b05b9c880180802e37008aa88080216728000c09105bd00002080106ed840004808086d7000f908066084e4c90002c480ba08006df01c6b080900809cbf005010806003cff0000205f84c00300802dd300d624804608017e10398a08008056ed0001ecbba8c000c247afc001c0892a010000fc80743bfbe4000a080c8810001f880260f405400c6082f6d7000190841208006b90042848396134520006e08057050026fc805808002236135fc802a3c7f800012261dec002c07da74006c08010bb0822bc801e0789b0000c08019490109d8806c0809c4900e60080120801dd70011b48018102e740024081925f000b3c80d208004cd00f2c0800a086fa190000e4801808000254230e48012080004908000ad139819003c1ac160006e0800ed100107c802a08005cf046b50800ca45298003678a9cc0022,
  0x801357020ac0805a08011ef16ae5c800e57941000ae1533d40006021e980024087f98d000040803a0817f2100009c8024080013305808c805a0800cc70a7550801a02c1ec005ad3124800600800097609668801c0800443b5cbf0805013a05000060c369400280800dd5008a24800e0800a7f001a08819608096310080f484f214b7e803ce08014a10146ec801c08001b105e11c801408000f1311ad4802e08e2f000322a0d940016080052701f8608020096550b0000208066303094000a080058f080067900324100500f002000047e40980018285eb800380802077001e38800c080060d0362e0804808008e19ac19080100de8d00002080062f012ebc800c01b52c000a850f80005a08012230368f4802a080298006c2bfc2000bc080169300e1c8801e080091d0343b480a20801619000f8880100800b930070c8802c7036f0002804ab20001e08035c304d91c82b4,
  0x8007b50046b483160802fb300f258806e080006b0266748012080d50b0025d88090368158000c080094d22c99080040803e0f0009a880320815aa50000c48022020a00004208001c1015174803608010e7007f50812808363f70004c080361cca7400dc08029ed074b2c81c4080015b061aa480fa0801837000ae0802c0802afb030b68802808029470138788020080911300d4f881cc08006d901e5a08018089903500003080680800cf70016a080de0800a8b04525480ca080006b43f47080620809037000bcc806cc4d224000a0802bcd00b2e0812e0800b4707f9048034080249b0045b4800c08003ad0171cc804a082030000c0801d3904a5d8801c08097150040e080320820bf1000fbc80060a09a1100001080f686ce6400ae0802e85002ed8801c2c205000ce0255d4002e0800ac12848c88384080b44300057080e40809a1b001548817a1f368c0264080230309e1cc80841720a4004a08364e5000110800c081d9530001188036ac69040046,
  0x801f0f11ec98813e1398b400020815835000398800c0ac9f0001c080002f080010d44a319000ec09634003008008838d03dc807608001af08005cf013dd1000c149568000225057c0058080ba7d0032ac8062080240b0a96008016acc74c002608a318f00002880300805aa101cc8880481373d8001208001330cbeac801803ba140006638e88002e080059f24e724806c2da56c0008111bec000c0800ceb00c44c808a6c2488011a08067c100a7d485381a6964021e7d59880012db64ac000c19508c00b201d1d800980a854800040801bd900a6b080d8044520002a084c4f30003548012080700f0164b8802c08041e7000b508076080c95300264c80560812d55000ec880340eb7d000d40800ae7030308801608c7f5d000084807e0807cdb0003c08002080374902339c802e08002ab739b60801a08011ab004004804608005570143a080360800ce50036cc8056081c38d00036880ba,
  0xcb274000e049450006408474ef0000d8803c02faf00050054c70008202ae640044080013392a78480280801a89001fa4802c080050b00307480460800fa30353d080720801d87002b44802c08181b1000184804c08018a70030b4801e347f4000562717b40058160efc0062080fc79000320815c102e3800040801c99017e2080d2033bc4030e08005ab039b6083de225d24003008097cd00536c802e0810399002b0880060a2114001a0803925029158801c04e2d00060209910002c0801ba7001148800a0bb1940018080045565bc2c80501e1cc4001008013191e018c805a02d4200042080d18100180c801a080031d00da4880be0806e3b00021c8048c8766c00028db7b8005e08038d50006fc806e090e00001e16315c0064123c3c002c688714003a080157d02c0108050080035f055ff08130085dac100027082ee08019c7002f0483c6,
  0x8012470cbf208012080253d000a4c815059488404721667b800081b4e280076080051100375c802a571458003c080099b01d0108026080157d08972c80220806d5d0044a0808408055b7000a08800808021af047eb8809cda55b00046053d0c0096080010d08001fd06d69900320805abb00c5d480fa8a348001880800c833250f080784bd48000480803605008e708118080539f007ec0806608009550039848008313dfc00340d047c0006026bb0000808000e904072081088cbb70005208075f501158c80243311ac01020f9ea0036008005fb1ec2a08014022ef80010080015d08002a100f019006808001f724eea88006080803f00c7dc804c04d24400083306ec000c08007d3020b0480600803e2f062674800a02c8f8010e08000a73b1ec4813408023bf00200c80c006476c006450427c00dec7f860012eb01bb400ae081292f00012882d00822fbb00006880be,
  0x5297a800180805363018cc88034080048b0121808024024f18001206a0bc001408018fd000ebc8024051fbc008a028f7000be42eb44004e08002ab0458588012082522f0009b480924bd0f003c608009850146a4804e09c6fd5000008801615ab6c0068631b8c00283c1bfc003c8539d400420800a8b008ac0802017498000340512880012087b63700002481dc33cb5401180801b3b00957c815023322c004408b917d00004c801eb2394800840808477001e20800424eb98001e080026b01a9348024232dac0024080007f03cbf48086080077900c5c0803c01a0780022080042d07ae5c807e9afcc8027c080010d00ed308230080492b011350800c16f1a8004c0801c19004e008038080006ba697b0800609d4acd0000148028080177b003d2c8002236ab000240e9698002a23b5a400042c292c004a08002230800277039689000c,
  0x6390fc0002092bce900002080a607944c002c08007cd1329d48070080120d002b2c80060800fa104cef087ca275a1c00402e48bc001401cc4c00060809b2f00ccc8801808002d70ba208802e02c7fc001e080031d0270008068080038b0800665008c910084107c78000a028014000c499e6c000608078ad00c1508036107184003e8badc8002207887c00aa0801d1b01ce70800401efa800500a8968004662931c008a01ee8800621740c4007008003710092f481580c75ac003004aaf40006080aec5000ae8801808062dd0002d8800a0800e590024fc809208000a701930081a4080026b1bcb08822005f868006e08020a100506c8052081ac0b00037880240801b730112b0804e080371b0008c4809c080016f03daac801a0800305086c6880a2080050b0d486c811435a914004608004bd006ed080500800eb1293450804cbc02f803805850980030,
  0x446d00036080003d29fd0c809e0887c230000c8807208001bb04373c803008002dd00dd6c802825f344001201df10000c080079d166cf880120800a49be6cd4806c037f2c001408272b9000a6c80700802f83000c6c800e0803ee10094b8806008007c3005078808208006df53b95c80120815edb00075081b240120c001008003b906ba3c805608000c738dd60805808001a327fb108032320dec00a809f16400661b8990012a080029577e854812e0800137a81c00824c080008908000c503f189020a534604004e0803a1f018bc8801c080931f004680801a0820429000a34806a3b6a78001e33defc00260ab670000a08ace40054095d0c0066240738004206b2ec00a20804b6503ada0801a080013721d4e482e00800283118c74802c08008ef139d8480820869de7000090800208f69c00040a67d4900000c80560254680028080008b0226c8802c7a1d70003a04eb04006c,
  0x2aec9c03c424bc040146080d59700173080060800fd9001d14802e0806ff70025f8800e0802d4902f11c8078542abc000a026448006e0801025001b7c802408010c100da84803437a964004e080210d014fa0804e076cbc00480de77400b40af9ec002a080159b0697c881ac080008906dba080d6080098577a744800e0810f330007d8801e0db4640024085d4790000bc80400dec84007e08a0751000018813208001378fce74800204c6900024338438000625602400280803d9100087c81160800c41001de081ce2938ac01da1010f000d222232c000a08087a9001fc880380ade35100000881f201b11c0030032dd400348e3af400120800e7502596880546dc170001e0930f2100000c801e0801b83000888801e080b6330003cc8042083191f000078800203752c0010080983b0007d48032080689f00089086fa080052f089874802602bf100010,
  0x8002bd270fc082400468c000140f33b8007860713800520271d40038027b6c0028083b8db00006c80a4080017510cb8c8178398a9c003e4a8d50001807c820003008009077cfc00802408002dd1e6278806080c828007608060370034ec81ca080906d0004d8801c0513c000680803d79065230804c080a907004cf8800c0b07c0001208000a708001611d541d001acacbe8003608001cf08d41c80fa08001c9a6300880a408002a10877c0807836e7b0012401a26801a40800829007ec08024223f08036008000b5073998800e0199dc000c0804807007d8c803a080008b058b90802a089beeb00003c803208000b303eaf880720e24cc00a695b1b801102fe5c8017a10813c005a12aa200030080199705c98080221302b40008080e4190044d4803408001250106d4801e0909655000018802a07ab8c00185b57bc00740bc48dd00000481bc,
  0x8001334fef788030a9f968049879cba8005c437290001844c180002226ac9c003e141a4000220801faf08f70c805674f1d0001c18f37801081e4cc801c20a8303700000c80a8080071302e2fc807a08009fd11da40802a06364c009007526c001608028030a82a0801ea1fd9c0008080594d0002ec807e370238007e0236a4006c08002650060448028080af99000f84802408026690f89f481341f58fc00fa080267b028b30803c0800151d81bd883480800277220a58801a1994a4009008012d100ee3c802e48466800b0081bf130013e880960802c2f034aa480cc030964002402612c00a08543c4000604bd200026084d4f700005c800c08b9a35000014800a06862800c8085519b0001b8803608013df145f9c804e08004a30286f0817e142284005408004fd00ae3c80360800cb30aea8080920807b710013fc80c4080025710f6ec814a,
  0x81a903000518804008009050b89388026080004304e41c80780801297002cec800a19d958004e080121d0051b480900c3f8400920800b2306b67882a4081381f0030908018080096b04dd6080cc033498000c08758990001b0800e050aa400360801d9f0178e8809c02771001da2573b400828ca318022463f0b00012da683c000608000670d9c00800471cc2801260809b7700213c80662736600014057088005e08004bd0089dc800c080016109699c801e0801777000bb8801403ea80001689e6ec015e080398b0024c88208d2a8a8003c087b76d00003080060800251024e7c803e08018ad0076e880720428bc015a08003a905c49080c61ad68402120852ca30001c0801003f4e0000e100ae4004208001b17ee180802408d84d900002880040800c2f00edf08050080429d029870804008036af0042f0800c08018851ba4b8800c080065b4fc7a0811a080042d00c66c805a,
  0x807b010080ac810e080352d002e68800824e9780040b67ac8004e0800ddb0b6094800c0811a1300080480080800eef00689c8016080018502f538801a08009250c986c80d608006c504a32881be0814d8500154c80100448ec001e08000610901e080780405f0001e0851bbf0000e4800e08005a75d005880222743140228080029300840c809008000df129d5c8002068ce0004e6f7f6400220801c81009f00807408082310001e880a60800a490c1e0c800608504310003c080141db11800040d86f0002408001df1150f8805408009a9041ca0812806a270007008008db004410801a08cde7700001c807e08386410001c0809608050b7000b6c803c080055708006830042d5006029abbc004824bdec001e01b610000a95a6cc002a0800449004c38812826612800220de84c03bc080224f003f5c8126080503502b5508058080023908009350070e1003008001f347bbc0803e7ba79c001202ab20006c,
  0x1e844000a0897a39000030805001ba10004c08003d708003fd0047b9000e03e2cc006008033a1015be480fcc54d1c011a081387d0000d0801c08018c707c7588344080074f9ae230805a0800fe936bc8482ac0a7aac000c080f293000d64802e0803d03000e10804a080694f00914c80461c3b90001e080e37d0001148068080052f0120bc8042080417701c540804c0802a2f001428809008f9ee7000018804e08180e500152480020800a3d003878805841de28003c0800565343bc0801e08019cf12ff54804408025d90e900c803a0b39580048321e28004e0800b8901013480fe6a2fa0020808006cd004530814608001eb08001fd0b04bd00520295e0002608208510001dc8018081cb430000948016a252c8000e0801e250ece2480600383840010080011b04d8148018081906700135c808c18d87c000a0801da518de60806c08000f108001250213d9005c0bdcb0028808012530f8900806c1ecf080048080098f04703880b2,
  0x8000b5080018d01d1f1000e081a6b300182c808a421280004c52150800060f12cc00300800c8900203481d60937b0f00001080060803565014e3483d8490f540076081484f000618802008016150026388016078e34008c3cf644000a0805f270014d0819e0b082c00720802db3006e70803c08046c9018558801a4cf3cc00180801b2f0749d4805a080720005a0819cb10001c48010080a18700b0dc808cb81f44002e029e9800aa1b1664014e08072110067f88014185f80006408079a30119e8805608254cf000bb480580d791c00020c33b8000a0800c6d002d0c80243df11c004a08013690585c882447df3a002ee08006df02c90481b60807321000d3880f608009d90c24e4801437fc84002208001cf018fc08084080de97004188800e12791c000a0802239026c58801e080e6bd0016a4802c584854003c08009eb01067c80840803140010369f0c0068,
  0x805c0b008058803c0804c79000300803c01d058001a08001bb03e8cc8010062c6400a8388d04003208000d30800241113d81005208008a56b4e648230a03fac0244341e440054080375d0009fc80dacbcf3800460808d5b001c44801408045a3009284806c13a59c001c08007c3018384803882215400fa0801e25001bf08104502a9800042ed820006608000351048d4800209a03000100549f000067794fc004a0300b0002808332ef00018080ba08922c1000024801e219b10002c072dd800060b848ff000004807c080009505e32c804a149d2003f008005f369230084aa0d0ccc00302bd43400880977d030000248032080038f7961a8805e0f5f1c0006080f7430008d080020801f1b0017d48018080188f0f5ccc802e08000a34a3580802a099abc0006138f60001808002e3006b1080121c9224005408f25c009208005d5062c008028,
  0x67c20003218e72c01a403ceb4002e089d7230000a8817c8e7020017808001fd868bf080601aa63002760800bb917a08480320800b5d0112608058082487b000c9080140abf69d00000880e24290cc00cc1957a40066080033d489ea0800e0265e40090394574003608001a303b188800c080038b0174a080360800d1f0015c480b8066ccc005c083225500023c803a080091d08a52880ba19041c00560800aed009638801c080f679001800803e75d4e4003a093af5d000030805620720c004808047c300053c801e08005fb002ff8801e08036e900a924805a055898000c074fb005520802e5b000c5c80c64a216000940802be7010f688048080026b0cd03880300800b89a581d8800c08000fb04c17080080416e00046084ea1900003c800e088140d000068806a72b514001882af4c001a955c400048083976900007080c615a7840220164b140036,
  0x29ddc8003c08015910426908018906de0006603fda4003608009e301e91880182e0c380014081695b0002908070080064d0e0f1080180800065063fc0800e0824a510000ac8018d087b400a83266bc000c095fe4002e6885f0002a080095590de54802a080634f011838800203421c00580804bdf02651480500a015c000a08b3200008068150004e0800779c9416c8108080097762728c820e03b1d8004208013bb2d98c4808029c54c000a05319005660800b5102333c80942a0f0c0006080033508005a700549100840801079288b8880485387280084751d10000eb03f5c001814149c001c01c2b4001258b8e8002a08004930b20d4801e080059f16bf48803c0b9820002c0801c8116f8b88018080062b031348804844a9f8001c3bcf70005c4e752800c61157e4001e1087f000462cfae40072,
  0x805cd70009488012652014002a04e960003609f84c00142458fc000608000b508000df1ccc01006cd10f6800b4083b5570000408046080065b3707348042080048b0210f0807a51737c068403d5ec017408f2dd100006480040f327c00320334600040080321d0029a0801e08005570df794806e055468004c0800607018390801808c7000048088cdef0000f0803c08000bf08005090342d9000c08004cf5fb3e0802408011050f64f8800e0800aab14057c801c2c8134001e080040983b968800c0801b4f0dea508002080019902ffec8022080008b08002ef01e2e9000e042a340034024d44001208001bb64f20080321a6cbc001c08194e3002274800e9c2af800a009b43a3000018801a2a5d8c0076083a6210001c880c80801f01003f388046080020901038c807e08004270035d0801808079b70022e08006080065500cec480120800c3100ad1083626e6f0c04da08e64800704c66380048,
  0x802065009f3c8038ccfa0400d87831c4010e0802cad002878800a080041938205c85ea080089f01508080280800bb900dcb080240808b21000618800c259d70001a0800b990037048082171228002a08000b3823aac803001ff140038174e9c0004117414006e080119b44f330802227ef040002d5a538001c0852f690002108050080281f014c508016080110b25962c809c0801c8105e86c8048080078d412e2480267fc6f0003005a7f00046587fc400960800425016ba8805a0801583003f6c8006080008901bdf880120803bb7000a2c80260909f67000028804643004400620805f35013f18806a08375e5000234823a0bbef0036e080413500073c8070080186700123c80cc081a6a10000e48072080002908000b30a0a59003003649801c2080040701a5a4801408003fb080074f00427d003040bf94002a244348004e080037109b91480de08010bb1063008016065484009801e0d40046,
  0xc4a2e00038080181d147730800608366890006f4808e080118300a7e880240800061226b008068205d30000c031af8031c080009501e5a0801e0804e9b0006cc800c080062b01c5cc801e080ca7300027080020567740018080026b005f44800a0800449003708805a1efcfc00a4795f4c000c0819c810005fc80543252ec003c080037303ffdc805e089fff7000018801e13569c005cb8c624012a21753002780581e0007c08001f70220c8831808002c5008868800c62316000b021a9c0000a0800925001c4480aedb8f10007e10cf1400480800dbd02a59480260800c31001c28806408b89c7000030803e0800ae707158480180800313913c9c801c0800c070117e4808c080137b00a18c808a0663a001c604863c00420800a49221190800e24689c000a08d1b6d000060808c24de880024036880002808ceb0003c0804705000528803217e8140058,
  0x652d700018080011501ddc08012d4f274000e080a3e5004a00802408014bd002198800c08331c3000260806a09317eb00000c801e08002e7d049d0807845cc6002d6080236b0173dc8006066fa8002a4e6d74014a080122307bf00810e0801f0d014f3482e2080023b009ba0822a080092b02ba448006080071f049fc0801e080e8e10003d48018081714f002c5c800608001bb0c6ae8803c753b9000120820a4f0002a480962c5280000a0800d87072f84802c0800fe9000e0c80340800089b61864803601c740003e0bb15c00180373dc00c40800e27456ce481e208008e194a2b88034080055d008fa080260371b400a20cccd000307f02d0005209e79c0018080033503e1b480060811a7300327080380803ca7001d6080be9cd8e401bc17d8f4031e0801a8700243080800a861000360ac7bc0060080023977ad9480283f690c001e947d48003e0487fc002e,
  0x30ccc022a033410008e074d9c00143c25e4008a0801231001d6880464f06a40014038f840054326bfc001c5b3fec000e656d9800280805461002568802c080024b031e40800a080047f093fb480060800f2900102080060800779100b6c8126080109d4b5e0880060800f1700765c800e08000c701bc20821608016f70013048264080245f0e9584805e0800a7f002c70807413cfb8000c0802903006290803c08005c95c5a38802808012c1009e28800608a27c002008e4653000014803a080abd70004c8800612fb7c000621f930002008015290015708064a73958002408006fbcb5380801e08008c300e6f4801a035450005e46f3140050081cc8100099482cad803a0005208475c001e080092f0276c08038255fd000043d423800240801c5501d880803c0800cb53a67b8802c187910011e3fa94400aa03e120001218115c0046,
  0x8071c9011bd480980e83e4014a08020b102da188204235180004c08002d71384988030228a38005604a584000608119cb0003d081d20df05c01b0898dc400a8080132d15e51480fe032f80000a0800cb900abfc804ea39830001e0800161080022300c47500260819dab0023c8800408038d700d8c0805a080028d00d2e4810a4a85f8001e08165c70002bc802a08005d51d0b1880baa8690401b4080010100f8f4800e0ed07001125a240c015e0837ed900007082860800097080020902e80d00d40804fcf0004c4800c0800c3102b42c80960b82f80058083ead3000528801808001251e63a8805401cd10011c01c0b8000c1eeb40002208037f100d2cc80060800223036db0803004929000020579d4000a0800359029328804a0dcfcc000c08001cd00ab7c80be061e90042608d4e510000248062a567c0003c0811905000118808a11afdc009c026d5c00dc,
  0x380c40072080028110fb7880a8cf145801f40554b004d214de34005608023d50006e08070080346d024fc0804461da2800120800e210089548024056ce400a00eb0d40014411fac001e18d1780010080cd5b000348804a08010730043648088080062f0049d480fc082f0750000fc8164cb26940046080210d010128809808000fb08003f5037e39001ccdb3f0005605221c0028080657d0015e480062ceae800080216e8009a0804fbb00060c801e0a8678015e2b0ed4011e0800aab05bb90825a0851f9b000104813808043a50116e481860802359016c00811e081e66100009c800c08026ef07b2dc80080c994ad00000480220800db70676f8804e08019b51b6084800eb45de0010e03f634009c0800fef294dac8018081d2850006ac80040b38a4007a08032ed00046080a0080630d026ca0802601a06c00963a26c80052796a1c002a08037490005d08012,
  0x8001b10338e88536057be40010080612d00b10c8020026aac004e14ee40004808070ab002e908046082575d000654806c3cb574014a0840a4b00010880d80921667000018808008047fb000f3880840800fe9002b0080060800a31cd1f5480640382d40032194a38000c31b610012c11ac08000c0851c1d0001c0801008000ef01cf2080360800ec340c67480300843c8500006c8024,
]

theorem S0 : RSFrame.seg 52065164000000 52065164997976 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014114114510444144555014545144545115155555505555555145115545155505145555555155055555155545555545151555554515555544544145554455554554541555555115544544515555555555555155515555555544515455415155555555554155544545555515514554555555155155555545554555555555505515554154555555555415155555545555555155555555505545555555555555515555554555555555555555545555555555555555555555555555555555555555555555555555155554545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065163991808 0x0 D0 7568 = true := by decide +kernel

theorem F : RSFrame.finOK 52065164000000 52065165000000 52065164997976 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014114114510444144555014545144545115155555505555555145115545155505145555555155055555155545555545151555554515555544544145554455554554541555555115544544515555555555555155515555555544515455415155555555554155544545555515514554555555155155555545554555555555505515554154555555555415155555545555555155555555505545555555555555515555554555555555555555545555555555555555555555555555555555555555555555555555155554545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065164 * 1000000 ≤ n → n < 52065165 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065164000000 52065163991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065164 <= b) (hhi : b < 52065165) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065164 52065165 RSData.cov b hb hlo hhi
