-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065343
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:58:44.902932+00:00
-- url     : https://prove2.me/submissions/17ca02c3-646a-4953-8b0c-9bb5c9e6eae2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065343. Every even n in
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
  0x34c938009602ffc4022e0802135000d50802a080e62100306c80260800fe90294b0806604e10c00040a3434005008016d313f79c80240b2e1400100801b6b001e3c803e02f6c8000610e9340018080139301cccc80421241f8002a0800481003a0c80c69c6f88000c0827f4d0003208192089c66d000094853808009eb3721bc8024097434004e0802b3f00ece880260a3304003c0800cf1301e5c80040800337010e54801808018d100140480f039d13401c20805dd700e8988024080073708007cd0033c100380804465003bb080700807f4b00d0508014080bb09000ae8802a01f3e4001c9fbb740002080014b00fab8802e08000290800035076855003c03744c001e08005cb12fa9880440800347004fa08010276c00001a045f74008a08025f7004e58804808007c3072e98800c08073850017b080300810fa3004510800ab9fc940096080a85f0002d08032080125f07f8dc805409378a500002c95f6,
  0x89ea790000788066081500b002c7c82a6bdf6f000140807efb0013d880cc0802be7002f90801008002e70a2d50802608013191a78d4806a02efb001f20800dff09c6b4805608000c7137aa080903da24003c008000d3134440800c75d3b80024080260b000e6080be0800251107ebc801e05bab800180800d6900235880560803a4009408013c301c9a480502bf6e400040808bfd002d2480121f9a28008c080f305000140800a088e21700003c80200db55400308c594c004608002870b31008072958d94004424dd0c0114081aebd000bd4818a084bf470001f881706567880040044418001e1460dc006c0802f0b00066c802a09cd5000540815073000d6885642354a0009c08072250010088008127fb800069ad0fc00240800097069a9c806c080026924e1448016080022d028380801a5d055c000a080030503829880024781fc0006080006504b6388088,
  0x281d8801202cffc801aa08026ad01a08c84aa063b8000ba18ca84002e0801f0d000c30800202663c00162d4c800018053790000e02b24c002a9ff7a0005e08061f10002c4803611c95800920b1cd4000a065580000c083ec80020343648003a08003d70131dc807210004cf055290802410000890b5c98814a0804e9500047480e608593e1000028807601b9240042080013d065d78801a05e22c00360802a5f00198884900801675002f8880026a85d4000a08000ad2ae46080063bd864005a08001510df3e080140aceb800343857100020080074f003290801e2c6fd401c6368dd8011009c248003001e928003c17a770004c14df780078080da71000b28803641d09c0068081fc63001624806c038d7400480805cdd000814801c08039bb005244801208c428500004880b4080044503e5e0800c,
  0x80702700021080740807a23002108803426214000b6081fe5b0000748154039cfc002a08000d308001fd104fb900140a6b94b000010802808001c90098a0800e08b43af000044812c080134f04418c803c0806899000d3c8010402fe400187a3454001e068b680050933548005401daa0001c080207d0361c880140803d9d02b84080540800557003d488024088810001608016ed009abc81e60800335abadb8800e080023b22358c804208002d7037d6880400801f970093d8808066c35802800801bbf006018844408006f73c741080420ef34c0108021384004e033900000e08040df029204804e0804e85005698802408010b134cc0080160800ceb00189c800e081c6ed001d188006065aa4004e0800337007070802e0801d5d00fcb480960488e8004404e100015469c9480026bbbdcc005204b858001215ec94003e3afa380016082c6c5000054800e0802231145480800c,
  0x33e01000080800e3b4a8b2082584f23b000ae080dc93006bb4809609fad3b000008804c08001b1013dd080180800e210167a0806008000350800233119d610066353c4c006c08016bd2d97a48054080121d00b5d480ae78bf2800028db47c001ca618d400320800923092ee8808408001a305393080460832ff900012c80c00800b6500b934802001fab401300804ac500206481f40803161004ebc814e0837dbf00012081b80a563f100001080700801ca30075f0806207b82400ee37221000081f56200006031c3c006a02490000c8080015100a870804618efac009e0544d8005258f0d400120b75a0005c08001910095d8805e0801445001ac48038213a7c0004cd07dc0060080032b07ec0c800c09b8ec007e0825ae300036080c8040c700090084d3b70000d0864c0231d800120e1b3400140c2fbc002a0458d80042230fb40052,
  0x802f29001a108006b9c514001e0800ed52f5a8880380804b1301b6e8809003b698005e0800b3f00887480de08015d7134ac080302510a0001a06ad6c0010080033d437b14801808023ad00243c804e66f3c0003808000a308000bf04e131022216c9c400420478880028080007f08000a316a5f900120800f4d3a23e4800603bb98001e08065ff001f148054d6d31c007eabffd800927da53c0034080187100270c83de14c46001e65f0e8c0042080051501a5b08060080ba29000690802caaf94800400801c8d1849688066595e840020972ed4003a3146880044080013900d370800c0805471011dc880ea2b8db4006a32ea10003e02000c005a08008ef10b28081de8df1bc000c0801069005c4c80480800c73027b04800e032900002a06f25c00161cc080001451710802ee082bb4d0000c4817a030e080058080da7b0011888054,
  0x46f9c4003a7c3e78000636b0f400306a061400b40801f0100a6bc802a0803b890452d08006083861b0000b480120803feb004da08020041320001c082035d000b58802c080fe2f00391080280801945000900806609d1c4000608001674ecca8805c05d53000480450e0009408b4751000018806c0806da50018608122080991f002d8c817e082ce0026005816000fa080183700bf04802a089d7db000018803c080008b066de0801a098edc006a080043f003ee8806c080032b028d4080320801ee3005eac803c5fdb0c002e080024bd39ea8805a080438d00060c800e080022302b3d8800608bfe6f00002c801e62b810002a08c794002271b6380018080035905455880060801381315474805a08012410181f8805008007cd0fdfb880a00800ffb01ed088014080092b006ee0808a05ef7c02aa08040670119e88170092c38044a080014b08001e704bc95001e08011fb002eb8800a080847700af8c8012,
  0x8000531c2ea08020080019172826080ca0617ac00300891cf700003c8048080552b00777c80da0628180004da38200024195ca8000c080006b06f780801408035090006e8804e2072cc0078080625f016c24805403275c0040080006708001670996e50002080d8a100532080289c7890003c02a648001e0a959c002c4e63f4022c66284400de1431f0000208030fb091a448202080999b0015d8823010b35800e815ed48007a01b0dc003c08008710493e4801c080013d080023301caad003e083f9c50000e8803008001f337dea880160d6e9c000613f140005c08095b7004768807ccf681000380891200004080179b008e688044080305b034ab080fc053b2804180802b330005b8802608020110128a4802204432800ba01a0040080080503f002554826e221a78018e17e8c4000c5a06f4008e085d91d000048801a080008950ded4800c,
  0x8000ad0806b8801808005ab02a8e8801e0814c9b002ab480380809a25000ca48004080006708003710314c500200702d400d0c6cf0c02c620f5d80058080468d000618802a08018a702661c8024026814003e03b9200036080125f0b4afc80100a88f4000e31a668001015736800a8080268102f2c8800c770f10006208008bf01943c8034080394100120c8020083cf4d00018480523fde60006c080199700f1f8841c1c1b900012081fdd100106480880800ef9017a548002080268f04f2b8815c0800d8b0054e08036635174001008013ff008cc480740802333001a84801020ccf4002ad867980044cb719000cc262e0800120804f49033dcc80c6080018501dd0880dc080b567003b10800c080017b0bc5c8800608015c101f8b4804208007b52051588042080bd1700201c802a08052a5000390809eb57aac00700957b4001a080202d00242084f248d33c00f005c914005e,
  0x800883001a48809008006a112f338801c0800f6b00d20080b6080210d02bd6c802e09ec88009c019b000018066f90015806f1600102030f34008a08028070018b8802e02cb2c02700802f1101158c801e2830b000387e8ea0000408011630012a8802c30a940000c022918001828f47800480800a3106d3a8800c01a71000ca0800db707b894811408e404000c1ef3e4006e08db33700002080128a898c0028022c2c021e0413b0006408fcb800ba080b8930035dc8278109064004608000492e0158804e08116bf0001148038080026500721c801e0800dbd0a4b108018349240009c08b5e804360cabcc001a080a1410001d8800a08071e100033c805c080030101b83c801260a76800460870d3300006c8018088d629000054803c1000083316ee4807e081819900076880183e70480026080016f08004cf0149ed005a8d47f800d0,
  0x802531078a9c8022081e4eb000b588060b615b80054080514901d550801404f6a80028080888500463880ce0bea2c002e08001f32fe80080c80809d010009508172080010f080045d03012d02c433ad1c00d2336ae0000211726c00cc080518900e6e4803406f144002cc64c64005a0371500022080b82d00570c8018d391ac006250967800120c33f400180803b1b03649c806a042330006803b4e0000c080089fd75b8880360807d8f003c04803c0801de1007c84800408234b900006c802a0800bcf00178880180804d410004f8805a8a0bf401401e6efc03e2084e1af00006081880807e710001f0803008446870001308012080a28b0011bc805208011d1006fd8802602d8fc000a080031d01d628801e033e64006608045d901140080240923b45000018804208001c9080076100dd1d00146a289c00123315c800ba035374002e04588800560800059080010170966d008a,
  0x8032d101573c80065f8c100010055b90001eb3f6dc002664983801ce38782c023e0ab03001820baf2c00520820f090005b8800c10bbd0002c528268002406d3900060080489b00df7080ee08029e30014c4807808041bd000b1c804208001d304c9e0803611c6940014a3070c00dc080268f00695480c808094c3001ffc80480803ba70043e4803608046030025e88046bbf4ac00180801d7d0036cc80c0036ccc004a0800ae50024f881c008004c1018fa8800c0806d4f004320803601f0ec01c40a297c021a053088003808002812bbd78803c093a1a1000010806a0807835004e0c805408002a101a19c80960800313008bc8809c08006f169e79080081255a0008e080a2d100021c803008013d50071f480542d858c004e0800fd101c3e0803e08049df00142480a008036f7000d148026095b280012177d6400180801b3700298482c80771e4002c,
  0x6d61640066236c7001c40841dd3000568806a0806ac10007d480ec0800aedbfb924803a08009252d979880d20338f4007a080cd67004f308010067a70006c080e3c9005628802cbb16e0012c0cebe8007608008f9001b6c8356628a3001180800dfd3d83c0802c28c4c8001e0801eef00cd94801e080044f1100f080a6082202100057c80ba080031300d4d080a227dbb40080052bac00b80804b49013644801808005cb0045e48042080c7d5002388804e5a50940050080162519d6e4800a02adf8008c08038050014e0801208005f302371c80540800a1305e1fc82da0800ceb0a2a2082d6080010dbf75ac80f8080a09d002d44802a01b670001228fff400180469040012080124142803880d008071ef0034c8802a080696b01110c8066748d2800f2080e203001264803054fdc40028080039700816c802609082ab00002880160800a8109b784806e08007d30c5bd0811808009fd006a208182,
  0x800e75185c7c80ea08003358500e0801a087c54f00006480f0080129702734480720808e73000628804023e54802645a762001580801b05019f3084b408021f500c2e8801e2b806c00320800b2d0215c8801601ce6c0054080a91b0015e48008091b5c004ec71668002a08d73c0012080546b01ff90809a080057701dd2480185b8f0c00d805036400120b51e8001a072124004c08026b300629480260800e71074aa080240294e8006a0803e1d009d5c802c01dd2c00c0080003d1f2afc8136080b4c1009600800c4384c800a80800bf5178d888002080035f0c2dec801c299a3c00ea080815301549880ce267cbc02aa0800a9300e3e880b0675d8801b00804087000398801c0800fa7002460806e08002bd00af04802e18000172db598c03c08007c9087330802c080419305837880a20837cf90003d4803a0801b370415e0801e08006490033e4806e06b678001e08019b101df6c8028,
  0x80023b1daf74800a086880001e92052c000218c34000420807925000524809c094e54300002c8370080014ba6a334800e0801159009878806408000c5217ec0802a08007731166c4806c19f5e4003e08176390011f88036cdcf0c00ee080007102a81080326355dc003404017c0030080009508000ef4092250056080166d015c08800a0800469024ce480f20800ce5002300813e08005290473bc81263abe38001c08002ab277e0080080276d000100801e070cc5d0800e08001df00a3c48022080076d252570809c3d1ef8007e9d473c00120eefc8008c080009508000ad33ee0102aa44fea4009c0800edb002364811608011c340cb9881da08009a3001c2482ee01b9080016080ad6500039c801402f53c00460401e8001208081310007d480080806a3d0011e480181576e40022126db0000c131898003213d314005202bfb000084c8100003408000a308001a50994690012,
  0x8005e75204c48074100004f08000c7054efd005408008bd0077548006080151700cdf0802208000ad0667d48012080326f035aa8801e172d94002604fd80000a080108542d164802a08001a305dee880420800ce5001c2c800c10000613e621480021f61a800840800af1014ad0801e57c0dc00060804e4f022588804e0481cc001008040c00720429a800d208006a106ecc480240800ae50bf574802c083299900016c801808001c15ca2b480660808c0b001378800405724000680818a3f0000d0812a08024cb06ccb480c60800107025f50800e25a584004e0f8d68004608016c30861b485dc17631c002026513c000c04846c007208016190024c88072080024b08003b301ee150010080107916f37480ae8b7a48005c080006503e0c080304d8de000e80800d552f1630800e3b44dc00a00802065000fe480200304e4000408000490372248092c651380012080e417003e24804608002650094c88002,
  0x83926800201b8578001808119a50036c8805a723e6c03fa309e70033608012cd0044f4803c080026502b0148036082a6050003608054080eccf0014e8802024dec8006025ef68001e01e6a4002a080028d11d538803a07e414005a080016777b500804a0ac034006c0800b150014fc80100800977005dcc802a2f95e0002c61b808002206e04c00e00a939c001284b2a002a02b62a002940801d99002ac882bc0800199080025901c441000c08006110962e880780802af100154880540801d1b0030f0800c08001af17cb68806208174b5000304803c0800fb50030f48046261990019a0801a2d002bcc8022a6d38800120800665064104800e20ade8000618e23c0016080391d039b40801208002bd2cfc04802c1a2a2c00105fd444004a113ad00028080004908d9c080720802dc700d4dc8258034adc048e59c15000120828d050001248070,
  0xbfc06400120804f2d0093a8802c027da0007c08023a700e7a885ea080059972fc1c803a1130a0005a0aa7e4000e35f5f0007808715c7000020803605e50400360803d85000a4880280e1c4800240802629004b908074705f8800422d3b2402340da3bc00220800dd50051a88072080025f177a2c801a0ecb40002e084096900041480260324e800161ce3cc0006a213e00048473670007808006f10073208008080038f0086b0848022e6d001140b4360f00000880240c8de00054080254f1117a8800a1e0b6400420997e0008a43f8540002080134f0198b8809a07080c000e0a0978001c080006b080022d03ed01000c02e93800b40801e170fb8808038707030000408e7e800240800233044940802a0222540072080b70d00ad2880863a246400cc4bde7401a2025da000500800c110a6900801c,
  0x8002e700cc208178459930001e3d3ca4002a0a9aa0000c080061f2c2938803c080a88f00597080920800eb71118cc8046080065b28ef6080ae4846d400720800527021d2082284b9ab0002a0ba6cc012202de18008208020fb00537c83020a0f4a3000010802e08006df002124802a08025970bff408020080034703c400802408022db003488803c080524b00434080480807b35000b90807801b1c00094080029305ab88803209bc9c100001c80640a0f5c005608465b5000040800a0801b41070d048012081d6330001988044080458f00aa0081983e8250027c068488019020890800181a530800660804b590006cc80180800a49914e8c80420800d2d2d6e2880262ae92c00541f17ac003c04f87400e202a40800600933d801d40806109000270803202767c001e08011ab2042f0801c6ef118002a08a4fe900002480445a9ca4003c65354c0034,
  0x1bd6c03c60800f430b410080280800a610088b0809008003df00987080060695c4002a0804fb7000c308036080076d4ccd1c804e01e888006c08000ef1326308062080bab500182c8054080d6bd00013480060440d800160801dc5001f2c801270b858007a04ff2400dc07fb0c000e083e443000040802e0800115020ea480180818eab0001748050372304003c08006ad74f63c8148080006104b8948048082a331000084818e1cfee0046808004490037f0802808451d90003c080a402849801a40801f7b005d50800610516c00180d6cac005e08001373b8638803e080108700aba480ac0801a690008c480060836dab000048801e08168c500044480024f229800de0812a4f000efc802e0198000018106950001208006f16c14ac8054085442d0001bc80440bd11c000a5fc178004e9b21ac0018c5f3ac0042080628d002148802a2bd754007408b774007e,
  0xb9205000501234d0005201dd6c01e20807dad00021880a62615ac0132a7a0480050080138b04db88806008470e10003e8801e1a03240048616edc002a0f76b80058080135700454880560aa2dc011e080134505d24080120800ffd002844804208012fd003378800e08044ad000bd4803c9266cc000a2540d000020803c71000d3c807e9c5450005a5b591400400800f95139fec81e808004c713cbc4830a08016e10af488833256350400281dbb3c0038080988700239c802e0800071023118801e057c9c001208034130015d8801a44576c00460803127000a6880600800283086f88805c0800ceb00f4c081200802b3101900080220800ae70023f480060802309001b30804e0498e400140904563000034802a0d02280004037590004e08006532fec44801e08000ef056b98800225f7bc00780816a1500012480ee0804bf1017118826c082a0110001f081c2,
  0x4f414c0034a5cd44034e0901edf000048808408009e3023640815607fb54008406d6bc00aed4d390021610edec00500dd114006c08180170000dc8016080009d053460802608093a7000a64801e08000b5080024117162900188c6c08005a8579a4001e08248e30004188054916b10002406ef9800180246280082080d1c30004448018037bb40020024a24004c084b5470003848068bf6524015c0801a2f002054822c01eaa400ce08043a90095f08024080032900b15880765eb7d4002408027b3005cf480080bc1bc000a0803f590042f0808c080fc59000ab8803c034520000c03a8f8002e9c705c030ec487f0006001b47000100c261000920800371020fe4801c3841ec004208009fd00d470800e0b15cc00040f0aa4011076336c005e040ad0019e081e59500009c8218080863900f55c800a,
  0x80204d000924803e0801d210016d880a20800c830019f480ea08001bb08002dd00c791019288c82c002808001370f2b5c800c16809c002a3ff5d00012081b6d300018c81162323000004b85eb8004e85521c00aa2f76e8001008001c101c608805475d5c000480829e990000908006081faab00012c805c711e24007e2ac950001e08004c1008eac80be080a28b000498803c1b3840007814607003860801d7b019a148046375168000836dd98002815a1e80006223dac001e0800c4100381080e6081095d0006d4821616e5f800a2080b15b00358482dc0cc721b000004803438169c008c08017f502e2048018037a9c0004019854003008002c508003c70196a50008080064d0132c4807001ba44003c0805dd7002184805408251db000144803008009c700b91c802008011ab00263c804c080033b05d5348138082434f00026480240804d330009fc80145c6c2c0048,
  0x3a7cd8004c08000831177e082781a9170016808016e110fbe08148b7c0f000180d78e000a40c74d8003622a71c006c163ab4000c0800b470f92ec8042045008002e08014cb000f8480d8080062b33552c80268862e001002a01e00014083d3b7000248801059968800bc719f20008259adec00062acbd000125b6f2c00560bc680056a05d81401da080ac570004a8804c0816793000ba0805406e178000c0805e2d0041a0800c08000ad01fc6880060801df50daa6c807a0803bb9010798801808021590b8d68802e23759400440802f41091a0c80100801a87076cd4801e0301f8001a1cb8bc002a375250005808032ad042ae08072080035f0bc664804e0800dd3025e6080926d099c000a0800b6500415880860ac8ec00ac08000c502a2f481f40803bff000a3482d40806f2f000a5c80a4071b0c000c08343f70000c48088,
  0x33689000403c71100048019fe0009c080037305dc788002080743900037480660801951008ee8805808005fb0028088014023a4001001554c0002c085b5800100800137046d58802c08043e1003650800a01d454008a080594500070880140801ddb00ef6080361bfd7c00f49d4bec019e080d099000e70801297a4b4006e033310001250f0a4003c0805c4d007844811408244f10000d48004094038300000c85dc080b1f1000f9c8036080069d03d620810299deb4001215046800385e6f8800121a6b4c001c08004cd0b151c80028f0108001e081a5f700016c805a0e9ff8004e08001fd00966480040801b0508a654800603a36800621b43b4001058b1bc00320854ff5000040800606c05c001205fdd001a458e08800dc56fb5000020802bf9001acc800a080051b0218b8802c480160001c0800e75246f788098,
  0x22312000700555c001520a486c04500805c4b00130c806a0800b9940ec78801e08006fb07c8e48032080014b05bb08808408011a500d400803a08002e704f0ec801e483ff000124d156400060800db7013c208060b706600090081dd37000540801e02bac4001e0800c89009bb880ae08032c9009864803c0803eb90038c4803e05e08800220800035080006d05c85d00060801ad7084648802679d234002876dafc0002080069d1041b880529b486400122e8240001e080af5d000654801e08045f50143e88068303ef80072019f8400220862b0001208006797e1f44802a6f38e8001e1540bc000204af6800040803745001290802a0e5074005401b53400f809fa3c0046347778005008032f301de78801e08f359b00005c858004bb7c003c080040f5187cc805c29053c00280335c4005c13e0a400d22d0da00018,
  0x5825c01b62a8be8000668d8cc02440800dd301adb48200080049327031c802a069a9000108fb41000140b95a8003408000170ff3c0805c0802f7d001a98801008024d90846a88002080015b02cbdc800a08030c700c990800e03a454002e08021b50dcde8801208015b5182d0c80240801475004c1480360803c01038d00811419684800902651e8003c08007eb0318c085520808ca7003ad4801e2a62a0001464c6e8000c606860001299102400660836bfb00025080286a8ae0000801bdf000180801387141ee0802203594c004a0dd3a8002408000610800557051f81004001cb0000d80808dcb0001b0804808002231836c080c80554b000360802273001b74808a058eb00006404044002a46c21000220f2124003224df5800c60806d250110d4805a08005770e1428804608017d509ac8c8014080285b06ee1c800a5db5e00080,
  0x8008c30c7e4c80180ba424001e0a6e58001e0837d7d00005c800a13ff6800540800427069930801a080179b00af4c803c0809d2d006d64800c08018d900e86c802a1035e8003402ded0004a1180c400040425dc015c0802c35000b0480260809cd7009eb0801e091304002891ab8c002c080c0d300086c809c08005931255e480fa036cc00128080044908005ad0087d1000a0801e950435fc8008080065b01867c80300906d4d000014800c080240502ca5c801008038d7071d3c805a080007f7e6c0081a0205ac002a4405ee801d6206f5c0058080033d07611c8050080fe63001384808e0800cb500276080a401f348003a02cc1c0038043fcc003cc6de4c002a566eb8000a08025190006cc800c08047b10006fc803208003f50202a8800a01e9e4001e040c9800020807e29002c5480401e108c000c080041b097fa4805c082c10b0000bc821422a60402e4,
  0x807ebb0045d0804c0a708800247e0b1000062ec9bc00140803cdf01ca848046081b52900087080ae29ca6c00500802f270009048018085038f000044801024cb6400720fad4002dc080dbf700061880262fc9740052ab3fd8008c0800065114400803016b92001260498d4001608011a500283881a00800fa313625881cc0800c25003ed081940800685049c4880040835f770002a08006081b7610001ec800601f338004a0802033001cf4802808001250810e4800608001750d58b8800e0816abd00023c802408004cd2f830c80360ab008007608000b32a02dc806054de3c0002091aa4f0000288018adfe18003c080036d00e5f0801808004cf12dc408066191644001e080023b02c0d883608b520800b80415f800329391c4002e6c2b38003605a954001408015410e38e48022080032901d310804e0803d3300056482fa0804fbb00cde0830008013f909cea08086,
  0x35774003407df9400129c222001380803d0d001ad0801ad271d4000c081b60100113c802e3df00802640807243000b4081b20a1104011801dcac000e08003df009c508052080249b0efa24815e0800223023690803c034738014a080245f01151c80300802467001b7c8024088094002e08003fbc0f4e08066088dd7500002480d83bf3f4006808000df3741348028080281b0174cc80560b8a08000abc916c00b6080006703d978801c08005110046e0804207bb1c004e08118c7000480801e08092c3000c54814c0802987005444803608002bd03e74080ae10675c014a080094f0184f081601a7a50001208008c301590c809e07d0f000700303f00032082a1e50000ec82109a75cc015c080082102d32c80ac080125f009a7481b008102bf002d9c801236f678002a080029534b3248008080975b001054801c0800125186a5c807208057a9021438800c0800b650ea5a08008,
  0xc81610016c03f888009c080015d19cce0802c2f0a880018858e680070080222b006078809e0806c5f008f8c814208006fb17a2b881aa080078b01494c800208010bb044d208028670770005008110f5000350804e220a740076080061f0e2b48806e16b364005e383a30014602eeac0060080b713007f3c80249c9e9c00480802ff90035148058080010101fcd481b6080028105c6d0819204106402482475c400e2133d2800721a38a4006e0800b1b007f1880602029e8003c0802383022e2080b8080067900ccf08056081164002203bac000066a889400786dd72400140832323000424800cab54ac00240816bdf002234801e9cc0800048d10470012a09e41a100000c81c8b4c2f400149ad72c0036080298f009b98800c633da00028080001d349b30803e85e11c002a01e440004e0800c95026404803c,
  0x803bb700c2d4801c0802a1d03c3fc800208075f500062080280800295028cb080080800049ce504080160878a570000fc807e73e708020c03068004980814b870006108004080025f08003a900a549001e080153d004df4800631f200000e08006d966eadc806a080051b0043b0801e08589e10000fc8002080092506b5d0803408008bd16c848809e2c900c01de17001000ec0d943800100a1b08000c08d66000082b7e10001608000c703090c8026896188001802264800d208008e9080094f001cdd010008006cd17e5e48026061bc8034c080010d5b452080f0025a40002633663400ca022b600096080010f00df74801a080161b02b300806a070d9400060800139b938e08072080015167161c808a0800241007fc88174080065b3fb340801408000c10ca978805a1e0e3c00400800be100180c804a08f1901000010803408075a7000318800e172c2401420801459000bb8802008018ad0027c8800c,
  0x4d0d400240801b05002f0c804853cec4001c26c874000e0818125002480808a271d0c002a036e38007847b0480354080758b010a808040081a20d0012008014bce4f8011808006657b38e880b00804b0b00a4a880820800c5b02a4ec8060055e9c005a57fd5001340373b800faccb214015002328c008a080018d4ba74080141fbba80012080421902e5a48046171858003c0805395000690802c105218005e081aec90000cc800c080006510a43c80480826bc00b6080021d0162e881441ec1400066080172300134c80d002c4b40050080b8190039d4824a08072e300072080ea11898c002a1bc858003207338400485b3a0c001208602810000a080280800700098080026929206080e22f4f24001a057fe80004080021d2eabe08042d546ec010a071cc8007208008830024c4820208008710031e080c2,
  0x80069d010ff880864a210c002a08003a975d98880ac08005030def908104023af800760805cf900c60c801e12f66000261a9f44002a0800301055dc0800a08003770d9ecc8054082ec5b0007a48008504ab400061f94f8002a080cb400d608013ed00367881020800a6300512482fa076e9002703f867000cc050058011a02b7ac00261b1808001e08005ab0035ec800c1c0d240036080610900041881060805c0b01cc8c8014081097500024480520359a000920801aff03d0c4801e080080f89c180804819dc50000a0800233080071300918d00326e6888001e0824767000adc80b43f2564006409b85c003c0880a400440817ac0072778268006a0800a8b002dcc81b8080149f013b4c810611c178019e03c2ac00060800161683850802001aa1000522d705c001a0812e390002088052080a6c9001224800808182b7000cbc800c,
  0x800c77001b1480161035f0001808002f503be808020082e4dd0001408052306a14001e08001b77b1aa082d608092c50026dc8156b78658007808000c111d6188002021754006c021fd4003c81c70c0070081dae30001bc80380ed7ac000a1201e000420d05cc001a4b3098000a03915c000e080017500e668804208001c908003f101221503646d4364002a0800bdd004a8880982834d8005201c02c00fe080244d001f48800403f30000440e08a8000404adf000501b6650001804532003161cfca4011408137c3000a2c80541bc42c000c08005cb0c22a480448e75b400240800e590337548030080189b0033d4801208007bb00c3c880667a0444000604f1200004155208009c0800779041520808c05f82800ea0e9ef404740800d8700176c801c08002570fe1b4805a080663b00f5a0805c99ca580070,
  0x1018d0004c772c9800360800aa95c9bd480620800bc33ea668801e080019900dec4803008001bb03875c8046100009da5b5e080080b3770007808129fb000ee0802e07fac4001e14ddc800080a7d98005a3513340094061ecc001e56e32000080800241124ed0805a0a66340088080011b00ea3c80061bd8c000b418823800500800043080017f053ae900700806ae70004088014081708f0000b0801e081ff400066eece800100800d010c68e880180802185002ec88110080813b00179883d22898ec03c642483800180802a1d042b3880f6080441701824480060800727009ce0802a01fe34003008cc44004012cf840006080e8e1003de08036084528d0000fc80302d3384004409b3d4000a080013dbd3918802a080595d0015fc803c080083f038fc480a8084cc210000b481860801837006450800c029628000c08000596f4ce080240801d99007a58803e,
  0x9a8d0900001c8072080016708002d700ce21001633354c00f20897457000070830408008230dc4e881be52aecc00520202c8006208018ad06a6e48012da7e00000a03fdd4000623aea000140801a6b0db5a8802e080001f08003370d69d5003003defc000e08005170f1760800c088c20f000088801808023ad0814b8802808000b32eb8b8801e108f0c001e042c90007a0821f4700044c803606f25001b634c424008e2bba68001e08a3477000024817c13fe64039c08000c50800191062ced00a0dba1040036b2947000240475c800cc62b95000c60801475000b7c80541e1f440014280b140004020e7400200c7eac006c080076d07661c801e080416500ba38800c08002b32521a080660808e5100efa480ba089d4e7000020802216ead40096080089f12ab908138080023906960080780801933164070833c8a2ad801340a68100250084115b0000908020,
  0x80b6b1000168822a8a46240010a3ed1404aa686340001aa94b4c00340b324400c60800347013b78804416a05000a008003d1006930800209824c0028081d7a30005dc8008056aac0010085518f000084802c08103f900013480b80800dc7001aac8032080018508ace081ce0842cc004c080015d6468248002b806b8000c08195a1001330801c0812d51000b58802408a342f0000308024411fd80038129f08002a08030b90324a480c608013d50785c880c0b3499801b4080139f001fb0802a08008c30144248048080132d011f4c826407fadc011c08092b9011df480280866eb700018c80480801b050968348044655abc0016080099b0628688036159aa400180801a0305268c80c2101d98022c080004909d0208122100001dd497a4803c02dd94002e08221ef00094880560d127c0078081b6cb001acc801208020510e5a68802a03d9dc001608811210000488002,
  0x800d3f138a00802283247c001a79d4b800ea08001c100d0b480f604295800181000053667688800605885c004c903d1400141fac5c0018080092b001d6c803c08005fb0058c480220816417000420802a25a904009006d88400740800ed103c26c803a080015b0603f0801808030a301f9e080f2aead84004e019de0001008003130ed0c0810803dc5001a40801d3900145880b4080653900108084a40800aa900769880a80800683011e38804208019ab00348c802601c1780012c08dd4001645faf8000c080249b0017d0806808006110393e0800c08070ab00a6b8801c0800397003f30803c0ffaf8000e080b7950001ac80462fb710014a080020916c32c803801ed9c000a709a58002008005db9c15f8803a08011a71c2864804a0859aad0000d0803cd59b680066080045d033ba48006080098f009ec0800c0ab7cc50000088084a9d1a0000a205d4c0042,
  0x8000df08002510115710024080769f000de88072080427300167c80283809ac008c0800fef0043dc800a629f280014082089f000c20802e086019d00003c80082535f4007809af84000a549450001408016e5000c28824416bd80003e0801feb00ce54800a03f930003608018d70056dc81d008266170000c48264cfe93c010e080207704c9008144080254304c918814aa08e3c00be080010f08003a10104b9000608000ad07e7d48012a00908000608007cf0800a21001cbd004e08000df015690801a0eb634000cd6879c000a08004a3004fb0805488f008001808084a9009d98803c5bb7e000201e1d6001b6084bf530003648036081196b0002c88064080013d0ce100801e044bbc004e2d16f8001e0bb74c001208444590002e8802a080f67900111c8020034bdc003c08015c501b61c814208037f300085883560866103000034832208003fb97df88808a09c734500000c80060800dab001f988014,
  0x45e4c006008006cd0db594800e1b2b1000ba0811ca700079c802208026b3011f28803202953400040806073013e3c808004081c00a80a86f40004daf1cc00080800c77001dec800408003df11d9cc8054080111500342c802a1df100008408bbd8f00001880f6080023935751c814622a680007e0800649010504853e0804417003fd8802008003b319dc68800a82137c006008001dfb44efc808a05fca001460801021024494809c34c13c006cd8aa5c0006080031d0162f880400802fcf0005e8800e5291b4002e4faf40000c080003d0447788008080080500396880100dc8180032402e0c002ebb12c801680837847000258800808000df135688802a0800859232c4c80f04c9294003608f4e7d00003884660480e4004a08002cf018098812a08121e10000fc8048081056b002d6c804201f3b000cc0860a6f00004881a00863a490000c8803408151190006308020,
  0xb2836000de68fa0c002a092370017602395c00660824a99000398801c4d4ba0001e082524005608048010006f8804e080035b21cc8c803a0800617009678802a0811221000114803c08000ad49fd1c80c80800e3b0211648138028844015a0800751961e7881d047eeb802a41498800048081c4fb0003308014080316d07ce58803c0803379000850801c080044300c198801215f2040054b95614000208007bb1b51b8800602bffc00ee080a5dd008ee0809c091ba8001808d7fbd000048805c2830c0002a01a404003a39c1c80126082fb73000264833e08032290217d08018827980000445cf4800325d99dc008a828700005209830400385d634c00366d82800012080056510a0cc806c177a1c00ba0800d0f002b1083ca4d9d54003608b4eb300009080500c13d0002a125e94003037507c0028,
  0x8017d52758b0807e080003d0936fc808407ac04000810b2740018083cb110000448004766a3400020813faf000280802a08be64003c024f4400160806727003df8804e030144006c3ba54c0018051bac005a025830010e5615c4006c2c6f9401880212ec00be081000f0019b080240805bd5001ba8805c080011900f770800c080004f1bd388800a07d394004a0808c2700a39082dc08020ab0012988076080033d09e04c800c02871c00320802135003110808e2fd354001e080909d0003a8803c080007f080011502460100240803d330033d8801a081b557000dc4806008e634024608007550bceb8800a081bef30016a480c809032f100002c809c082fb4900057481a40831d1b000374811e080026510690880300804f750158588008081443b0005c8807808685570000288082080189d0015cc800e0806d7f0008c8804208b09fb00001480340807fb500cf9c808c14dd0c00340807507005ea48006,
  0x80543b02230c8016b26260001208010b109a1f480380802ce100162480100800e1700f0cc806cae3e4c007e2b2948001a89a82c0072080004733cf4080100801c4b1d7120801e019ddc001e2c5e180036271ddc0006080006b08003a90c38110032080013902f8c48010080023301cee4804e307710002c0828c4300012881240800b23024ff080920807c81002c7482b20800851002af882a649391c000a08039b30090a8803608060bb000aec802008002cf0277dc803a08013c3003828804e08002e3008e4480cc080071300498c800610588800087c09a8000a0808ce300dcd480380800175106a14803c03b494001c08023a700264c805a080f547000db080020827d4005808227c90001bc80ec08040a90017bc848c0800bfb001304801c2dd584001e082d611000078803008000df08000e308de89001e0800779003684800220000057486b880d60e370c01220800277006bd880a807c898001c080266f041a008018,
  0x802fc300b7308032080503f0041bc80a83dfff4007c080370100075c80360800a310493c880140319900016080010790d044801208005fb006660805a3e01e4000c3fd20c007204ad900018d6a94000189103b0008a080274d052ddc80b60800c952dcc7084300cad100014b2dd08000a43593c004a0802d7102dee081c608004cf2bfe84814a08006d300c0c08030080064721dc2080c013992000e40822b6d00052880080806fd70002388070080db7300070880bc081595b000790802a080221b04a9fc800c056f24006408570b500018c80129f78d8003e08047c300121c8010080020b0079bc809208d1e1300005880a831dab8000a02bca4000c03db54004a08041b70362988006db774400040c9534004811eaf4016a08000c508001150e2ed1048608000c103d34c840e070d0800040806439000360802001a1a0004c2f60e8000c1071f00032,
  0x6abce800d005a7080020086e051000098801e0a357c00d208016c3000c688132c92b0405e60800a8b3068b8801a080102b00254c80182ea59400649f50dc0036020eb0001402bad800780809f370005f8800a5877fc01e8080024b4e113c803a083eb3f000120803608032f3041e8c80380806193026ce4800a047f10000623cdcc0042080181d0625208062080334102771c810602d690000208048f701e70c802e02439000021b27f400120806e7b0008388046097070700000c8042083ffdd00004880140eec7000040efc280036167514009e025120002a08ba4a300004c80a00a35b4010a3900e8054608044ab00137c805409890c00ba65bbb001620809e3b005fd4801c0801a2d004614804e080035f022cf8803801fee8008a163c0c00280801b59001ddc800c0bf37c0006710ac00018080118110ef308030,
  0x47f3c006402b56c00fe080cc19000ab8801c348d20000e5139640010086bb0d00003c805408b08e100006c801a05561800b208001cd526e248002080008b08001cf27e2a10058056790007201a03400260800617007a80806c0800c0b002bb880a006fdf8023009d028004008aa0802b4081f2cb00166080940800599b2de0880380b15fa7000008806415b040004808003f5695550802a08005a70080f480440801a2f09cb44803c8d0e1400d00800e3b0015fc800c01f194003e19fef8001e080013308001371af8dd000606d46000ccccdc28003c08013af0089b080060800a673566ec804806a9dc0076ae0f1801fa12989c0100080013301e21c81bc0803ea1058c4480f008000ef0973448006080008308001613f83110026be753c000c2941cc00660814ca70003408024082252b00017880220720fc00060cbe68002c08021dd003a90802408010a50017f88018,
  0x97d4c000e02d478005e0debdc005408000e335b10480260800d69485a08801c08007370a24b0806608001e708002f9007c75004a030f10004c081de19000078842c036660000e0803b03002254803c0808e73000dcc80120801159185df88022082df250003b480627655e00048c3b570001008020ed00cd508012659dcc00860805c4b00860081ea080043f080065b00608501880210f4023a1abe38000409d32000509886000054108668000608000f1080037101c3850004c0a55400380812547000a948022b62350001a08000a7167cbc80280800685003294802a080f563000438803e08010f1042e448034637e0c001e03799800364fda8400060801ec505706080080afe70003408006c500442882303dd36804240803c0d03990080360800ec30011c4800c6094ec004e0804c1b0013e080140800d034cf948801608012d116092c807813d79c008608245c50000d081da,
  0x80a1ed00172c80de08543000705d8790004403efa80082124c74003608198eb000be8800e08000710239b48028492b34001a08002dd0084c8803c080022d442ca08022228624000608016152e48508062080074f3fcf04807e08082150003b080fc082dfbf0006b880dc080002f080003b0fee2101ec0800a1f3679f8807e08017d50030e48006080b1a9000cc0800e45a34c0060249d3c005e4ed5a80038081758d000b9880720805d130139b4807e0398d80178080002b280de880300313c8000631cefc00c84d37dc01085c7044004667edb000060807cd500108c826c08004fd01c4a48042080063d005bb8800a080b8b7001e3c808031bb9c00102b52ac001a06ab8000780946100072091c52d00001c80d20800bb71281e880fa080026b07707c822409424402680800e27004734802c38981c0012080d187004d808028723210000c1a98380012,
  0xb1e52c001e0477c0005c0d623800e4080025f00e9c080ca0869940198042edc01986a26b400b406783c0038080fabd000e44808a0802b3d001460800c080017b698378800423bd40000e2adacc00b406ccbc00120802a2f000c58809a080022d037ca481084c560c00b0082453900011c80240800c0b094bc480beb38530010e386ea4018008003fd080044900ae8501e008011a500897c80140804be9000964808a08001cf080099b008259004208521b30002148004080296500159c800c4583ac0038025e2c003408b6cb9000024806e0862c0001e0803653000b8c800c05354c001cab4d7c005c05b8f400b2080783d007c08803c2af7e00008be82f0005a05673400340800f7f3e60dc81220c42b001de080116f001eb480e60800a3d03ebe880160800eb1011754801e08005ab0f90c0800217ebc400582ecbfc004209516a9000018833e,
  0x89e91d000038815c08036350009b080360957740058080241909aa6480300545c400360801b41003b2880300cc3d8001408b0909000020804e021afc002a6b3b7000300255d000360dbeec0028080148d0afa9480300800a93152454801a0801a87003c408028080015101ad30803808007b51cd20080423c2ef401260800b2d001f3080309628300048124840050a0801bd71ba124822e0c47300016080386f00cf9c803608c0c7700001880420663cc008a02142000240369d800240cba90003008325000060809c7f001ecc8042157620003c03e598006208bef4004e08022630033b8801e080043f01a02c8054080468b002f5c802208009775494e080540800139080017b0d24f9012e08338b90001dc800a4af7a8004e2697cc003008015670023dc80622f01c80010084d9cf0003d880124f55940056029a2800420800745003f1c822c,
  0x80082700ac98800208040b700321480460800a7b61fff8805008000ad08004d502a699001c0826f3300006080ae95727c001e0840b2f0003a88038040a48005e1732ec00600802a1d0371ac801a1d91b8002e2e5324001e08000e908002c5098851003e55cffc003a08002f503b6a0803229a28400900d73140006038810002808006b9032dc0803008001eb01c9e083da04074400f40a9644d00000c84a608a3085000058801608000252a498c80720800a2128c45880120853e0700018c80061b02b8003e0802da901c73c801c0802aeb0029dc806e0568e8002247bfd4000c08008dd00215480380806f610024f480300886cf300011c80180805dc100025c806c0a193c00180b35fc00760800dff0442f88062080087100ae4c80ca08001b700df80820a0d6fbc00ea02c2980516080052f27621c801409d9d17000014801e0919821000028803ac0fb64001a0800301004a20805a0800d2b55f70c8012,
  0xacb890002a952904002806d8cc002a1baf3800d2080044fa3a42480560e1f28006608003ad55c4d480420e1f88004c74f940000604886400500e572c005a231fe0012c08000491986388090080229f004b88827408000c50800337028081018e08017e9085264803008008c300518c80c4080368b0254ac80080b031400420800067080015b1287f9028e02dac4007e08016d900d45080220a561e900000c803e0806ae70008b08040080028302e6508084080b86700ac0880200800eed00137880640802f090526808078081f0370003908092ab3d0c001007eaec0026080c7e1000e00804206a72c002e0800c5f022f20804208035650013ec804e301800062c70ce880088080637f001788802c08003adb8514080280802089058a10802a08006f1018984801e3fd4a0008c0801525019c58800a08002d70094d48002081a0e1000970804ec207f400123a45f00112080017b048f9c8042,
  0xd197c002a17a420001208068710005948002074678013c08000474a5b0080500957e00018025f7000288b51e0000664c8b4003006c45c0060d8a0ec01980363cc008a573ff0012c038fb800aa0813ab700062c800c06477400a608004630278a080380804625005c5080ee10000531b4e0c8372081be350003f0809c080110508dd38813808071db001a28800c0800515019650800e0800df3002114803605a098001214bf0400040812d730008648014083fbe100023c801e08001510118e8801826070800040ae4e000920803be1000584801802587c006c0800e1d04ad4480a207b650004e080078d003124802a0fbbc0006008012b3007a0080d608003a915197481200800be900819c84b808edded00005c8040080448f038934800c65247c0050c59abc000409b184002008001a30d8bbc80280986340002481d300030,
  0x801ee3000c3c806c279ffc000e08165f70024f880120805c2f0025c4802436db7c00ac080002f08000b512816d013808011c3214884832a0a7250000c1a3fb800c808000b301b3e88024080386f0136a080f4082016d00031882ea0800d2d00265c8018080321d001dbc802e401b680018040938000e088c54006004a50c00a616cec0005c216898003011177800180809ab70017f8803a0802ee7000d7480608a8454002012558400a2084471f0002c0801206278c0022080a625003d38803204c91c001003f96c0098022564012a0800a131671f0841c08005b307c7a8844e0a658400086ccc7c002a080824500047880941edad000080805c47009a60803c080340100f758803608141550002148046080025908002d700945100364f358400320800a8b4b8ae080065064bc006408c16c001ec94bf0002408000e94e6948802008016b50f24e8800a,
  0x93ad2900000c800c080102b02ef2c805a80e26000020353fc001e0800709004960804c0402780036550d04001e0801145002be080788b61d00006080047f080049d006715001401afe40028080df55000b3480020d3b08001808439e10000388064080082708fa9080d208010871e4374831e08028970023d0808a72252c000202eaf8001224bbfc002a08023bf00fb008058080038b021cf08026da13d400360809917000d28809408493c10000f0803008040430005d08002097a54003608019b118a4e080c408196b10008e8802a0818e9b0007a481142cccf4014cdab40c01bc0800a3100d49c807c080052923331c801aba57e00064a3e13800569dd9ec01561e11c00148080127300735080e60280b400123939400036092294003a080074f0475e08002043bbc00643402e400300245f4001208065c50074d0802a16b8040138,
  0x24fce0002210c89c056608003550093708004092ba410000188048a42e78008408003df0086d08048484ce00006080062f032eec800e452588000a0816ceb00186c804401bd0c000c0824b9f000a248030084125700004c800a12cf90000c6b116800360801e950b54c480181ca01c000663b790004808002a1016f808030080020b01a820802a0813a6b0003fc808a0801e01075f7880021f421c000c0994ac010208008db0238e8801c0801b9d0d266080180800295014c70800808043270015e0800a081fb3d00146480121f62780018033048006601b804001e0596100042080006b080028d04167d0012025668000c08184a90013b0801408012b90016a880768f8ac4003c08002bd00f87c8042037b60001a080246b00231482ca0802bfd002d8881f801ad5804204f13180010292cc8000c027690000c2e585800122d4dac0024,
  0x5d3bc00cc59bb4c0022027198001e0c06b400140801d2100a3cc800604d248001602ff94001e0800517076890803608011e7003954802409efac008a0800095080062b035f2900aa080083304ce7c803408e7c4000208053e900035880a60817ce70000e4801a083f5cb000038806403ec4000f608013c30059c480ea10002f500660080140805efd000b78802408181f90028f080fa092acc054e08006fd0293008048080f03500131080ae057b240040080018d05214c802411b11c00060800049039e4080e00af88000be0803b9b009744801a080095f006130801e0811a7900166c80360800c11019fa8808a0801a870dbdc48006067348005208003d72496548048084c82b00006c805608002dd47dec8800c353f90003c081087d001388800a08aec5b00003c803608007ed7edbd8805408004a303ad10802a080690b001554802a080028d02e78880067106dc00240800e8f00381c817c081e1070005a4828e,
  0x4f29c0001808005b37423b08042080a4e100069c80560800fef00bde0809a08097d300098480420800c951b6cd880e0096d5800c0080092f041668814a0800b1550f834801264d9f00022080037314b35c800808005fb0a8d7c80a0080083f01089c804a080194500f5a880fa080b165008ae4801a0800f6b1f3ba08160116b2005000801e3d002ce0800608002e70c28cc803408011f5001a0480440802b3f00589c80420801f970c57a080040809e0b00f2e8801e206bbc002a0800c5f00ee98802001e9b8000608025810680e4802a0803a13028118802ac00f640034081ceb900108c8024020db4005a080068500c3f080480807c19004c20803c0f2268005a37d6dc007e0801f0101b618805c13b640001c08006d9009888809868c1f8012a41da2c004a5c00b000e8080183700972080684dfbf00070080011900fe1081b8080042714870081ce051cbc02401b606400d808294ef0000bc8078,
  0x6994c000a0c35a0001408000c518bfc8800a02835c00aa447410008a01b5840010be12a401a42e869c005608012cd37bc98805e053d8400545dc714001a038bf0006c3825380066064ffc010c0800f5b2eda5482b4080028d00590c82ec08021dd00ca5c8056080265902873880220800ac1020694802ac7d6d0000e0800e176dc51c801608000ad06c8b880e608080f500d534800a1498f800bc080032b1ad2f0807e0801fb50007f4804e09bf4800b20805f27001a04802a99d560006c48faf800140801613000e60800c48a448004c6ad610002c145e2800a60800d2b69240c805008f63e500002c80de0d90d0013608051e3000bf4822a7e40700478ab8a00001805c55000200801a6905051080940525d8005c0801c4f0015d080420800fa7001324801c08008590672cc801402ba5400420800137d662c88004,
  0x13d244001a080074f002698805e05211c001e369240001813a4f0005a080299b0702e4806003a4dc024808013df002efc80f608021a100e3e0804008001750e7c60841c0801c090067e8801e0a0ee4d0000148028019f14003e08015651429608042080684b000b5c8004080507100110480308fc064000c1d32d40030094aac001e116ac0006808005511e2950805a096c6400d21e53680004317010000c080009d080010f70d2f9002621359c005a145c18006a0803a8703ef04801a08010910077b082828fae3c050a255c2801c8080014b9ebc5880043666c0003c08000ef08001cd0143890030080017b61d4d880444b8420000a0808d23000a2c800208016d3001ce8800403b340004a080033b0048048016080006d080011b14f2810098385570008e146d84005a080017f061380803c0800871005c88806c080247d03459080240801279229218803680e41c0044,
  0x57aa8000c08371e700047080069cc92c0028026154002cd86334000a55acb8005c34439000280804307053100804e0806a4b00066c8060080101f0163ec806608002590065b880269a523c0016080015d5c0b20802c0a7ae8017a2ff41400dc0802e2d00f024819a166588006a08011c5006e9481bc34815c003e0808acd000560804008005ad5f2e6081d0069d40003a080005908001672833a5001e0539d000266743cc008e023e3801d0ce3dc80090100013d01a638c04c08036370182d08014244d3800240f92e000280800f9502193080c607778400aa08020b900229081fe080f667003acc81380fadd4003415ba240006080a6cf00039080840800757005c5880960802065072bdc80e608002dd00965080cc0eef8801023950ec000c13bf4c0028045144004e0805111023fd0807e08036af002574801e0274680006,
  0x80599f00213c80200907f8d00001c80060826ec7000dc0800a08005bf00300c803208049e7015ba8801c7c4a300020081bf0002208007bb0387e4801209e838001203a584001e0800e9b12e9b8806e080062b26bfc4801e0679d000b2080262901c824804a095a9800e4080027708003550064f100be9336cc01ca091ee0068a15af9c0088080443b00c7d48014080207d00592c8004b1f2f4002681bc80005a082f029000424801202c5580036275f3c0048c2d28c006001fd24000a0808b5d001338807804f038005a082e62d000a8c8078080028d1266b4802a081ef130015f0801e09490c500000c800608c9b80002080015d0cb32c80184402ac005806423c00de0801003001188809201b9f402aa0807589015930807a02de5c019e08032090481a082e608002f914184c800c02c2bc00983b9e4c0022080109d52b588801403e32000fc,
  0xbc8ba9000004804203afd00042250c9c001601b2a000240b33280054080016f0950d0802608013d9070fe4801c1a0cdc00e008006ad03e5f48058080011b0a010480540800bfb051c3c81447ed3ec00a2080004f06826880260f0b1404ce0f9760006408107c3000b88801408006a30313708028088f20001e080341b0018e4801408ca1a100004c8010020b4400240800617008ebc8152080189d1284108066361e74001c0806aa30004a4804a058a38001c080014b3085e0803e0224ec003c509144008808006bb06e7cc809c0bfea4001ad502f0001c089f95b00001880a4080189b001b50803c19b718002e0aecfc00201cfb4c001e08041e700226080b409918801d80249a800b00992a8016e06004401c008026c30a248c82180254ec00ca080006d09fee8805c52b8f00052080096b00273c800e080092f0030b08022,
  0x80059908006bb004ce10030080010d45f30080020bc85403040802773000e04800c0bea4c002408003472d594c80080801b650eeea4805ec568c8007e0800c2f05ae6480500800a63026a94806a0800481006cd8805008017cb228e48806a103f7400ea08015c1005f7080300198f002943b8ea800740acca000066d5c74000403fb7c0048086b25d00003c80540800aab00dbfc810e01a7180014080ce7d0001708060100001f1d53d0802a0804091047f14801e0547c0002a3468dc00100ad30401105d5bb4024a06157800d80801b5902062880540801b470b3f40805008008f900e9e0802809e9700014019978003c0800035064df0801e083a32500029c820a08003fd003ca081201db2e001542478a800187b466800500807bfd000928803008d237d000028804608005090800511008f35008a0800a81028ba880c20800b7b1bc92c812a8007f0004a7c07b40054,
  0x87970300006c8002080652f00183880300851df3000068803c11e8e000520228e4003e08003ad6ee40080a0080077325d1c080f214951c00ea0800ae74171a8802a080010f0583f4803a531e40001e1a4024003c088add300006c80060cd38000aa05adb4003a08006df29e728808c083b10b0001a0840c0816ebf000228834408030fb003400801e080059903a27480040716ac006008011590d4dcc801a08000e9270bc8800a6e61e400026f6ef0008202478c0012d0e8280012080259300afd48006061608006c080051b2ec080805a08006fb02568c802608000a3295b808030080b5670001a0802a093f9af000014802206811800300808aa300649880f60a59cc00020200f80004382950009208204490004c4800408f7b410000548074ace824013e10000293870e080ae69b95c024c0802a1d0c2c5481680fbe64004808001f75e9a2c807008059f5002e5c8006,
  0x80f599002a5480140800d2d31a20c80400800d79003f54800243835000100800edb00339080140800c4100a8e881ea83f9dc00a83bcd840270080821f001344825876c59c01e0080048b34debc80380800f311ce35c800401c11c00260839e65000050806c0800493023a08809c60000029c9b8cc00a08025d9029db480440c490c0012080c7a5003ac080120800a99018494802e080009501d640809e059e64003a080bed90002d08086080de29003f0480064d47e8002808000bf1b7e488020194ca800840b9da0019e05c3ec0018025a54001c0866dc006ea34da000160801f7b00444c81b0081e3350002dc80c202fd10002e0801e2500324c815e2a52580472094e53100000c806608000473e6478803608005fb00543c803208007c3153e38800c71ff20001659aad400244bf48c00862c16a000d001e00000144db5e8000ccf2bc000e2,
  0x5188c00a6679578007e08005a70a053c80020821b090000b8801003b838002a080280300bff480200801d5d001e04800c02836400420803d7300e0d880160800dff002d8480322022f8008e67b0cc007204ddd80144029d90034ec03dec00cc1084ec001208023e30091c8809008003730fded8802c440320001e0c8f28f000004801883a8e400700800061089d5483c808017f300304c801e0804f7b0004b88042d62dcc00180800e6b48503c8016080035f139b78801a0800bdd1d54d480360800251014318802801b6a80056206e1c00ca0800fa107a8688026080260f0158ec801e02a670003016cb70001623dffc000208001dfa7f2a080280802b4f00057080020f6fc4002408000c71a6b34805a76edf000e431b428001e89bf64002e080152902de70801202177400080802c87001e1480d6a642b0009c35a4f8004e,
  0xc4a10003c6feb080006080322900099c8048080e4c700042c800808003df29f02c8004098c48100000c801405f02c004e080b4000be251b2c03a4bd389c02980800d5504139480e67646000018118d30000607bb44000c08021a10a452480be080043f02391080020801d4b00412c802e113790004808012790030c080540800c250024d88032080006d02d70c809012c284003c080044f00349c811ed751a0003c5f82d800120800097080015b0a9d3500568f1368023e2247fc00260801dd70c233080220c6a44003805369c001604a61000920a250c0018324b8400060800b65001d908088035100009e0bedcd7000004803407448400180d2c840066080083f8ca96081e808159e300149080fa082298b00008480c2273bd8001201a7d400340800a8b01025481ca0880e6f0000288370082737300007880a408008cb0309708036,
  0x7fcee4008a0800cfb018a50805c019e6800040353d0006ebecd540072273830013e0800a6301471c80a2058790009c0f53a800a604a49c007808001070136a4801268ed5800080805c0b0002f880b808f274f0000188092721384011a22c6c00016080004f080026931eb7d00420802417001590801e0800ac100eb8c80301102d40006b90ce80042080220f00198c80c00234fc00a2080058f0035a080963ccf24004a07ade0008408243b30004d8826a0e9504002808003d1207744802a65c16000261007cc004c080564d0011ac80c241f81801740334f0000414aa08006008001bb016d28803e080035fce1b24801008001cf00c894803e080217300659080040800313019338804a08b37cd00003480220fe07000120800b890070bc803c0800f593595bc801208018eb00297080509bb1f0013c51d2d8010204173c00a2,
  0x2c0b38002a0a2fe40008080363b00e65c80c0291a6c00b21bd26000cc08003f50052c8801a04e644002e9cf7f80024080001308006111c5391001e149484000e080f0bf000218807c080015b01b660826c080097101919882e601b24c005c4ea75c000c08001512be0dc801810c2d40040080242903d17c803e08008f502a500802e08124b5000654815208000fb12800080642053f800360800851074664800c08010850e51f480680c890530000048042164c6000b408db7801b40802c59063c9080da0c1edc9000004800a080044f003c48801808740800205b34c8001c98ef20000208175e1000c7c811408005cf003b9c8214081e5590000fc80ec085d017000224805ac9344000460b52b4037a082153f0005c0800c03c84800042a2760005a10a6640014272ef40004080dabd005a84805c08002a10290a4802298fac0001209e844000c,
  0x808da700041080ca06c12c01b0028764004a0825ca300030880061bc01400dc080b8eb000f0c814077749400760803d97004ab880aa2ebfd401aa0804847000530836a08016eb000da480120800047080006b047fb9000202a034003408005e718bcc4802c08027b3001b748006041548001c48e430004e080017f105fcc80963a5d68005009726ff00002880b2080037700561c81a6a60bf8013e08005a70805f480100800a310032ac803208005db02570880040801e0708d570802c08006d30020c8802e802f2c06b0836fbc00d608011fb00d350804208000c50800125372a45002c02483c0010080016f08001a309d9a500180803c53008e5c803809012ed000014802a08000e90f52c0804c0816a090022f88036069d74000c0800c07093e4c8024046e2400500819ce50001cc81de080010f063900800c0f589800441cfea0004c09be79b0000188008391838000c113020002232d09c005a,
  0x4ddd000040669d8007a0804d8301886c8016088078f00013883440f814000840805c87011dc880a80efd98000429c5e000240800c730127688054080103f001e90803008000ef08002ef0197d10012081466900057c805a0802807021738802c080121f2a72a0804208023090419a4808208002e3014388802a08008cbc02d6c80d469164c008e0802051004d4080ec0516080018080574d021d78802201ee1c005a0801273045fc0802415b5680086080232f000994802e1e36300234019c98029008030fd0010e881ea08040b7003f3c810807b3e4002c634ea4000602bb40004023c6400008078230004881712000c42a7188002c080486b01d8c080120b5acc0030086e0401f60800971008430802a08106750002dc80420803ec50004c88092838e64007c04c35c003e16a620000c08005e70916d88006025d2400160801ddb118f508050,
  0x8012b300bb988026214094000c080f34100010c801c18423c00200801d0901fc7c802e019a7000320e4cd40046cd1d00000c08001cf029928810e0cc90c0002749d580034059ca000080803f0b001190808202f67c013e07fe900192080017f080041b0136d500ce049ab0003c08006fd0b10c880880800067080061103025901f8078018022808004eb12f40880cc0444f0005a0802ce303a74c8026084ca2100007080060bf1ec007e6c5488000608001b101e7948012263ed800425a379c00403e211c002a08001f301da608054080079d677868801a080080f3fce24800a8de370006208008c3007d7480060800c770039a08078b8a69000120800d2d00c55c808e2e0530008a0d961402be259aa00170080076d005fc080481e24b00040080065b35dff0801a0744bc006a080036d10f06880628e79ec007e0800551039dd8803c,
  0x288f90003c080ac270001f88038080016f15a83881920a766c003a0809215001b30819408014bd000ae8809c392dd001c008018670491d0800e080329f000a4c81ba080033513ffe080120803ec304467c803c0801e2b00584480ec080d463003adc80043f0a7403001993bc001208001c908008150087c1000206564400220f7f680068080151f0039e88022081d74003208009f5001f008064afc248000c3b0ee000b00314c00028080c4f1000e108026221374000c02321c01b005226402d60800059080032b08ff010124080025f00a66880c208001b107b38c8006664c48001e084cee500015480460800043080008b03a0210018052c50001808001f7209a008020080071f2d15408118080343700fff081520801b6b0030f4814e07539000420225fc00781497b400146670fc003c08000670415848006080b3e1001c90802208003fd00af7480725a8b6800566ad29c009a,
  0x66c990004808006c518c720810804f77001ee0aa6d403523571b000020247ac00360809aeb00d9a0815008040430017c080844628a800d00801357005f28802c0801ff30287c0801e08003f10a5f748040081809b000174805603d5f8005a081d96500019c8024025f94003608086b3005110801004623000800558d00046080064700705c802cd4453c000a09b2980012080009d080041b01863d00c0b79c3c00aa02a2e00046080026b0284348048080224f058f8c8018080003b08000b3404485007208001b7362cd08182a17a3c02a008781150000648216030a40025809954e5000010811e080215f01c8cc800e4523c8000a9f9aec00060801ca5008598801e08010af002184802acc1548001408148e7000760804c0edc1800024e00d4000c080011933dbbc800c5446e40058081b5c5000204806c082990300074480cc0801693000e7c800608002a1b2a0e880cc,
  0x81b49d0006dc8042080020b006d60801256cecc000c080187d0b27b4808a0801307003a30815a08003d7367a1c81d60801871009d90806c63c81800100866991000108807e09cb4ff00000c80d208009850020e8802608039a1002654802e5c6790008cc495e8000c0800e7501810080180802ba9000dd0805e093033d00000c806807eb1400a83162bc031e084c3a500005880101727e800062d01a400120805399008ec8800e085f5fd0000ac800606fd4000880805eaf005610801e0800f1737802480180800af319a904800e080c133006f0880c4080061102106080421122e4014a83b578001a0800133015d9c826e08000c50344e882120348bc004608004690070c880080800c2501227880ae08101c0018080035900863c80040525540012019c80002603c28c007204db30001c0804681025698808a0801619002214801a0b6f50003aad8e9c0042080c551003a0880b4,
  0x83de350000d480ba7bba1000e80801f97000d8080da080017b02713c809a0268f800626e81fc005a01d6200058080040fa39350805a071994005ac8197802d8082409d000098803c08003970073608040023220002a0824463000174804e2024d0007e0802ba305f9dc82ac08007c34396ec80f8af9c54004e0807ded0111b08034080f4550007088012086a3d9000024803c0804fd9000504800e0810d0f00385080488ab4a0001008002bdcd2e40805408757310000a88080080460303c148803c0808771002b608060080075100ffe0802a080106910dc2c816c08007c9672d2c828ec7a56801e00800b650829f882161be9c401c80809c4d0016a48038080080f02dc7c8018144f04005408004c7490ed4802e080006b080035b129bb9001801e1380002029abc002e080247d0043088002039c4400281b447c0062daa250001243f1a400820801633003df880727dc43c0110,
  0x801c8b0053608006080c707003d4c8088080017b080022300972d0012ca75e0005c48d5c80046080055d12c30c817a053298015832d878003441b110008a2915f4003c08002f528aed485b208003290b45a0804808009a3005bb0802001e0b0007e080b50100107c8030080634300b62c8042495310004614793c0068080038b81fc8c805408913f10000bc805a2dbb280010d6930800e66412f400400800e6b177894800808e236100001480161692f0001e080cc890056c4800207e65000220800f3100c81c81260800a3101bcc0802608021e503e7c4809a0802ae3001d408014065df80112c25bfc008c97c97c023e038520012c0801b3b000eb8813208016130096248066022a88006208091bb0069c480fc0e207c001e7df960006408005996b43d8800e3957a400226c3e58003c080004f54b7c080489e1510003c04b8e8013a,
  0x801247001ddc807e030c48003e080208900553c801c1c505400c2080489b0029c081aa0801da50052fc8096082241d0005c080660220c403d80cc4040288080276d06795480340801fe7001d34801e0c51900024d40e6800200800c11095db8819808005fb49617880280800043080028306ce59000c4cff50001e1f6ca4006c0805b79000b04800808074b90187c48006080843b00afc0804c0802d43009768800c080015b19daf0803c084e61d0003788060080934300b898805c08003fb01072080820804b2500189c80c20809a57004d488028080150b003378801803eef8002408001c9080034701d9d10006154104003cc40dc400628946880160080001f080016f25c6c9018e08016d905374c8252081f4ad000aa8808453bf0000c41dcec800aa260534000c05039c000c07c144000a1c7760004e3ce03400060822573000108805439a890001402ebc80010080033517b6388014,
  0x80259f05f4a880069d3dac003208c49db000028803c080059f00c17080be0896d3f0000b4800808000b304be54805401a49400840801b7f008d1c806a086c400048bc3490006c080017b01597880500633f8003c0328c000c6082baf5000c2c8112042750008407846800da08001a5194f3c80300800b572b226c8076080013d9ddd1880d80800d3d00811880c808005a700fae880c40803dcf004ec0840808000b508000df01c7d100b008004c704237080ae0b82027000004801201fdb0002a0801777001d6c80121c0e58000c0745c0001c190488004e106c14002c133f64004c082d94003e0800241d5278080d202b00c0016154170014a083b46d0002ac804408001990525bc806408071db00111c800808012bf002dec802e0885a47000060803802deb0002a08061c701030c801c080cde500030c800808020e300164c8096084b26f000038804208004e101286c80300800cb502995c8028,
  0x6d624c001cd41c6c001e0805ddd00433880da1c143400ae0800aa900f9f880b238126401980801d6302259c801e08004431740a8801e08001af01c1c480320803ba7030ea88040080011544bcf8801a08003c70c45048048b6c0a4006a080026b044400803e0813c8700017c803c080860900170c80040852f6d000054801e0801e2b010398802440128000200800e95021940805a0807c370011ec80669a084000100817dfd0001e080c8c571f0033c0e6888013c080074503a4a084ac54daa8005a0802e25005cbc8004020ff4003c080055715f894801404519c0006170b60003408005e7003ca8803009e4a8001e2e42440020025f54000a0801273000e5880060860d210000e4801a080121f2d3a5880040b03400006c11c64002407cfec000e867fb000361cd1ec0060173fe4001c34572c012e080cf7900049082fe0812eb300120c80ae,
  0x80003506c09881ce1c8dcc004c07e4a4002a4c4be00014214fa800360812565001f9c8018313664001e080065b02bd2080040800b937ebe388008024e780034080033700e220800c08085ff0004088030080170f00172880120800ad900747c80364ac1d8000e08025cd084ee4809a0320e8004e0dd5a4014a08005b3164a18800c5aab00003008005ad4c40a080843ae7c80114080008b08000e304b5d1007e0303fc00e0088855500014c82a0080061700c36480a008001b100a80c81d0d62b9c027a08002870154e0802a086422500003c80e003391c002803af740036080046908005930091b1002c0800abd4ba9e880160778d400260ebc00004c3446b8002002b7c800720833cef00023c80ae6997a80034a1b0800012080467f00395480500807fb5007334807ca209b400d412bd8c007608085a90005d0803808bc18500004080f46a36f80566,
  0x8004495f8910805208001610308ac80540805ad3000d7480f08d095400423b4120002c046ce8000a084bdc100020480062db8c8001219d88c000c080061f008514802608006111d5d20800a480eac0030080120d1e4ac4807a086648000c08003a9988220805815fff0015208007d30030d480be0802239114630866821034000783b551000040314880014080019901682080b808006410092d0800e0e5e8c003a081966f0005a08030082728d0000c0800e02945c002e08003b96a5678802cacb950003a080043f567a5c802a2395f8001266a74c007208012fd022fe080120a7e7400083c0b54001c56a3e4007408003df00476c801e0801e17005750807808016150021e08058022b30001e168b3400a808011ab1942a480200812e0b0002fc820e0806b59017418826c0800e1d06ab10811a0a17ead00001481929951f8010e375914008a,
  0x800d8b039580803c0801e4f025c888054080405d039ca08010080002f08003131b8dc10044923608050e080254f01a514804e4920000008080c2cf0001f0804608024190006b48002080333501b7608022a2d7ac009c0800241b6484c801802bc5c0056082f8570004d8800c5dde10003a08003c785d694805c0a645c006c0800049cccd9c8012082e08004008016ed0645d880625f774c0004a5fedc002c7f36e4002a08000bf024310804e3337c40048098574d000014801e08040f700f6b88028212b68001e080266900092480323e0dc800460808dd3001af4803001b35400244d2c74009009c129700000c802c3bbe1c006a08004cd069e2880f65010b4008a083e70d000048857e08030a904f4ec80722118e802280800b5100378880100803c85000708805a66e3c4002c0800cc704b2cc801008004d503276c804829a3fc00320829b63000688802e1a1f0c000e,
  0x802cb3095ad88014080166f1dc590800425207800fe0812469003cac81f80806d0f00087480e411c7f4005ac68a40001c0807361003d38807e080031d019e8480380365ec00160801ff301d7f08012171b6400cc080112700417c80081b754400060801f0d008a28800c0800107010b808046080143b00f30c806e5d8ba8001c411a20004207c29c00080801d7d042e9c8010904ddc0036080a17d000e40802624007c0046d7a07801448b212000e41f4418013e0353f4010e01fe0002ac08001190800493029d49001e3b5a04009208394850001b880121f399c000a08002bd037290811c0db86800a8080cd15001ec88040990498009e0801139014c9c802e16a5b00002677adc00129265e8007e1cdc54002204a298001a0429a40022080058f02ca90805a0800061035244801e03996000920804ffd0055c4807e,
  0x800a619576f88018080002907be18804c08004cd040470805c0407d8003a0819e8b001914811c1db84c016c0258fc013a0800199068480809408002f51bc0d8800c08327e50006c080140812eb10015288016080280307effc809208a3b9b00002880182a5f4800120804f2d000aac80ac02451c002c081f4ed00023c802e08013af03283880242680e00036080360502f0048006080187d0192a8802c0be330006a02187c0206080079d02c45080de0803b89000d0c834c081473d0003cc806c0642b4000c01e2dc002608021c10014e08012080031312baec8072db0b3800361caa44007011d0b4002c08000e9037ad4802808d7c1500006c800608003290b6c88806608003f12bc9a4808c62068c006608009c73532788268082388b000078800e0231ac00b23a4c580012081dee500137480c602f868008c0824d6d0001f080f608065ff000494800608003b308003cb006749005208001a516a28c804e,
  0x3a1ac003c08245e1000324801813df34001e84de48001408001cf08003f100ce6100060800529008414803608008c300f92880a8d6afd8006c42d04000c0087cffd00014080180801e950018d08012080134900cf74805a1b1378001622092c007e0826315000ff080180801709009720831408013f92123f8826203542404161638b80016235bcc0008080f23b0007dc800609ee0000283046500042b8851c000808004d500345480220800d8b3bc26880021f13d4003c080f75500014c80dc0837db90000548006495b880032480fbc000a080001f0c1b60806c08007790081a8803e272734001e113c30002808023ef01eb40809e04df8c000a035b500038080009d080035b04798100101ba2600050080009514a14080be081054300380483b40800d69049cec802c034d44001e081739b0003088030082508100098880120815115000f3480180800fd1391ccc804e,
  0x80064d04bdbc80063cb9a0003e0800a2100d654801208002f9bc9800804e06910c010e083078500050880100800649002718803c376dd00018080025f36378083261a932c01b6080399b040b5881b604926400161fda30004836e3a000b40807f130121088038032668007008baca9000018817008018710895a880120230bc001608002a50b29f88018080120d00784880123bdf0c003e0806d3f003128804c287df0001e7ecbc4000208149b10024b0805208dda4004423779400060846cc3000058807e0806a8d01cbac80640819b35000234819e14521800383bf5e8002e0855fc03b408037490138b483660802051000798800e08034e100065c801e0800455013580800c082c509000238800a3fa68c00080805d67000434802a0801cf3000e50807e0801d75001b94806c08167d7000724801e080135d005420805a6efaf40010080004912d23c8056026020003a,
  0xf77ac0138137e8c00980800dff001454800a0801b230196388134952f90015c048bc803fc068320002e0883021000054803c9729b400082e564c004c0802047000c5480480802969000a14803210001611b8a5080120801dd705ad6480ca43a7d8003e036464017a02b4a8000a05c1fc002c0898a2f00001c8064080135d04a79c80127588500012084ca7d00003c80ea1d491801143225300020088d1690001308052080009506d89c8050080b70d000c5c80d60800b5d005a60812e1f0e8c00e80802113003aa4801208194210002d0802008010690075b080280801f91082800808c668b780030080094309c1a8836a0800281025cd4800684cfd8002001b098008808000c19b21b88042080c0bb00048c805608004eb004718800415f660009c080c301000168801808001cd011d488050072ba8006a0800ec3458814809e071ff8001607e3240018,
  0x806cc700113c809c07840c002ebb3680002408002e7d66de8803e472a9c008208000ef0388f8805676b34c0054080051702e7cc82aa0b3cd0008c01afc800b80805f3b00c588828a080065b00529c80420863d6f00013080c698cecc0070094bb400c6080c77f002358801a0a56ec0016080189b0091c8808a089482f00006c80020801b05210e808030080ad0500016080b8034230002025361000be079adc00500836c3d0006ac80281aefd4001e081dc9b000f18806008000350800097396e59004808ddf80014080eb8100101084fe0800b5d16970c819e0b59897000008800a0818f55001b3c8012080009701f32080322304340058555744008608018490029c0805802c610008408008ad2a6258802403624000120802ea3000c8480380801a6901717c80100800a990254f480447763b400404d0ab400842a5f4c001a08257a50002a8803a082109700009c80b4,
  0x6ab66800120d3f7c00949aa8a40006080037308004a3007831001e08065a5000b94802c15d6ac003c080057701ffac8040101ff400b61803e80024080004308000a761bbb100040dab0800240800dfd001c2080ea279aec04e615ec40007a079f7c00ac04e324016801b5c4013808016cf0d0d4c80380390bc000c48241c0030900fec003a08000f1011628806026ff2800080817c150005f88046080164f081534801408056ad02d47c804201a9b0009601e634006409549c00242d43740026a9c1680024841300006408dd82100004880200800bb90043a88526080089f0036fc80e608302530002e08034080079f00d368806c0352e001c83963f0004e08176b30004bc8056029578005a08040bd00082c8066080071f015a18800c0f7b50003c44843800289a94b80026032a8c003a0800425004638804a,
  0xcc8aa8004808006d3104568806c08027730ab720805049d680001608014cb000f9c8030080015b08001e7040435000801dd5c00060b121800460ab742b00000c806809754400360800b23016ab08030ccf97001200b96b0000c0801ec7005848800c02dc40002e1d7dd40164080456100074c8030080071f01820c800c081a7ad000b6c804c080006d1819ec82460801a03003d8080c60800d7915c4bc8014321194005a193b38006408023f9003570808008021a1010b50803c0ac168900000880480800bb700426880584565e8040208000d3032d6c806008f0d8b00003c808a08097430095408002080085d1b64e4809a08015bb01c518800e083fde1000074800c042a7c00300803e2900dc1c803608000df13e2f8800c08043a5000c50802e08007c900263480020800b931ae5b0806c082e88001e0629e400344bb7e400e60a43ac7000008810c08005810d22d0812e0ec95c018408004493ad2d48002,
  0x806511001620808c08347b7000058802831e0a800c6c47c640032082f1a30000c88054021760000a0800107080062302150500380801c130008fc80040803299000abc8008080014b2b7f54801c0825bd3000a148098080008b08003b3057825006a08013f900e5c88006081732d0000cc8032080035f096278805a0807c310006ec80be080fceb000138801e08001c102598c81c803b844026608003b90925d080220abc54005c0f9164002208001f30646b0c26c08005650f5ab88240080004f08000a731b489005206cc0c0026182e2800e8100c68000c0667e000328226ec001c75bea400080802e010021d4801e1c4a0800660805261000bbc802e0800359196cb0802a0801b5502432480141648c4003001dee4005401a8dc0058087747d00012c803c2dc42c0012081443b002640803ed5d964002a0420b00168080a72d004820802e0800fb300171c83c608006b903b388847a775ca4001e,
  0x927ed900001880c251f38c00ae0806305006788810008004fd00b178824008001a500e1d8801e04a6c4003608009770059d0802009781000b20802f4b0005f4800e63a030001001bcf0000208008e103faac800c0838447000284803a08001cd007bc0802c0802acd0c090880360e2e0400785387e402b6080019102b560842ebd5734002e61f2a8001a0800e6b00221c80365655c8008e08005a70711248014080037100503c806401aff400320808ab3000c08803c9f15a0001e05e9fc000c080811d000fbc806a0800e1d48b9e8800e085872900007480a008110bd004a34807e08005cf004f20800e0c0b240048a12c24000408002f501b444803e080047f0c427080520806b9300078c8026100007f2d35c080d6354dbc009c08002e700585c815208002410d91d8800c061b20001278d9ac002a08142190015b8830014312801ea080e22d000bac81d6080371b0008388004,
  0xc6bf8001c046f5000a8080024104d46080549d77780026080048b03558481680800259081ed48078084e80b00008c8046080007f035520802c080116912d868800a3165e401b8cf400c032e06fa38002408000c101d0a0805008018df000e80805e080c3e9000d8c805c08395d700008c803409ce63d00000c812008006cd004c2c81441277c4000e0800611d279c080600b4200007c035c88001a0801d5d066424804604d268001234692c00380310ac00a286e07000840232e800d217b23400700803d91003cfc804429692400d00800fb5002f9480c034b8ac035a221b68002602e0c4001058d2ec006e083712d000340803005a620000c0fb2a800040813c25000840802c080094f0033e8800601a9ec002a097748005a08073e7000424805a08011a70631a0801c0813919000fd88032074da4001e0590a80088,
  0x3fa0c8001e080c0b300018c80420800251589a5881ce29163c018ecd05a0004008004c7052c20809e6bee0400160800d0100eec8819e34d13c003210f2680052080022da7dec4803e30ca5800d0080035524d9988036080543b0004d482a8080bd1d0005a4802e0a35c0004e01d07c000c0806811009dbc800c080039768d45c80024d06b000362abbcc00180234f4006608116290006c88060086ec270001b8807c62a51000060e6d84006201bb0000240808b0d007958810c08000e5080017f08742102040800c070149e882965b90b4047208d20e9000048805408002cf006960804e08028d50087b480200812c71000e8480124d58a000128c608400100666cc000e0801aad04b680809c0800089049058801c08006b90c1d708048099780003808a3d0b0000508028080016702274080200807f6d001a808048098ab0000a02a03c024e0804459026bc0806c,
  0x1f494002a493ed80008080349d000cc8800c087c237000110804e0801b2f00109c806c08000e308001390123f501740841a6d00013480fc03400401480f4c44006209788800a008007c3025968805a081106900047480c008198af0002f4803c0818055001494804e103920000e16bb5400220803263000600802404ca2800325c974c000a0800565054b408086085a8d100004c80900805579006a6c8012081eea70009b0804046ea50000e0346f4055c0ccf2400541ad6e4004a080d72100502080160800083676b3c801208008c313fd70811408003350081a880541d3f40000e08129070012948012080001708006c5160301000a08926090000b480500801087000e9c80460801c450030c0801808004fd01bc30800e080ce99002e3482a40802345006444805a0802d8904b64880240dbe70003208011ef070c248004080f115002154800815fcf4000687fad80024174220002e0800d0335acb48036,
  0x8008e1171a0c80120800c6d727c408016080088336c5dc8042080009501f3b0800c0802c17025e48806e0800a7508e2f4818606a5700010080795700b7f08036080032915c48c800c08006790093b480380800119080016701f4b500a0080153702243481f484c074011a080122b0078e080280800a8139213080300801b73010b30804e0800d1f0014048048080107303933c8080313924006087deec006443a91c00440741ec0268080141b00f0fc800c080033b04ac04805408009430ab0e48026289018002e08000fb16674c802a080015101c188802608004b10243dc80100818e33001044815008017bf00e13c8170080314503817c803605431000060806179009ee4802a08003fb02305080a203bcec001c08001a50104dc803005e9bc00389ac154002808000c103e4e480ae08002a5505f98811408000890db69081b20483bc002808009ef0d1ebc80145fc7bc0018080245f025474816608008ad1f984881e8080083f0800869001d79014e,
  0x8004690d24e88040080015100f0a8801a2516b4000c08004cf14bfcc808408001754aa7fc80820801c8d0da4008008081651f00019080220801d71028b2480062909a000ea02694c005a555558004e085cfa50001448060080043f03120c807e03d8c000ce08007cf02c0748468080011901738c81e61e4468002e080214f04671c8054052e9c001208021dd0028e080060800ed10062dc8018082a45d00075c8024193344003608011c509b310804e080675b000564801408037df002a948028aee0ac003e01ab600010080808d00114080240803cdd02ae288006080094d00cfe4805a082ee2f000258806c9eaba0002408015cd026ad8800e1abad4001e0806e1701ce40800409b5081000018805c063f80001e080671f00022c8064080c8cf000ef4800608000b508000ef467fd1001408005d5003bd880160805b01011cac80120800665a5f25880a408030cb011f508298058f80003608025b100063c8050080029302bcf48048,
  0x8295f100042c800c8c349c004a01991800068b99b401680801b37000c14802e080946d0012c082160802a9d00339c80120801bd70037b0809c4732c8002a16cf7400440b9734000402d1d400384977ac01003df794010208055c90037e084bc080004f1f52288026027d7c00122702680012080c34700032c804c08010bb00255c801a038f68005a050bf400900800f4720aa7c80060801327007be8801c1204b0000e0802e1f0094cc80de365d28005e2ad2fc000c0808281000294809e38c1e8002806cbb801940800b51001af0801c01fab80068196cb8001e0800b9b37a23480222d9558001e88251c0452249ef8028e0815fa10014a482280400c4002a325f58000c0800067078490800408002232943d8800e057bb400ee08000d30a27b080840ead68002a07f3d400060805d130005288008,
  0x80017501ddc082820e9d5400020801a4d0fab38801e89b70c007008629770000248036080016f01179080ba0800b8908ca54836c100006d1894448080206c5c002a10dbf0000a48330c000e0800a57384b6080240802e2d0a56b8809436345000140800a63002078801e4475a40004170454007407840400f42f91fc0038080188f02294c805249ec60005c1b3158000c0802f51016330800608122890003ac801c08016c3091d04801a5da3480012100003b50f20c8048085782f00002c813008001bb05331c83980805d7900728c80100802e0d00492c8018abd8fc002c02243c04f208cedd900005880520801b05007b84801805955c001e080025f007d58801408010a5078c10804008000593a0830800608000b50316a48062080071f009d008042083472100022c800c082bfd30002bc802a02f1d00028624240001208000f108001b7028f15004e08000290a8300807e05a45c0030,
  0x55c1c003006166400040800dc700474c8062080017f015e50804ea001d4000c1f30c4001ed656a0001c09058b30000188048381eb80054417270003274f00c001005d1ec00264a64e000721a941c007608002512a927080260199f4006a0805c7502259080684c17a0008e019e9c027e084e4330000e8804608004d502082c80540935c3700000c85241428c4007803166c00660805efd00d7508040080c93700033080800a104750000108016132f0c001e1d0b380024080025f7a21a08012080119b00878480420820335001728801208000650426cc806208000ef020210801805bca00096081e9c7000a84801815cfa400b402014c00660805cd10184708036080251300100c809a0826659000090804805dde000da15b744002e0806f2f00039080240804e8501ff68804a08001bb143bac80041fa7cc0068080b6e1000994802e,
  0xd28d54001e0800371020df0829408001a301f4288014080037300550080cc04518800580280f800f2047e84004c059484000e088f82500002080580803c0d039630802a0800581002fc4809224d088001608022db00a4ac80081e157c0018080492b0003648012c31738004e0800509028ba48004080064d0098348524080020b0323fc80a2b05178020a0212240058443244002a080046321e1608036b6ef44007202a39000080800e5703d5408054082de7d0000988046080389901a60480448202a400300a199b9000014801e0802dc5000a28808e27bb4400420575e8006e081e94d0001dc8018080601100a324804c093f9a500000c800208000e30288208016080254b004fd480601c503c005aa8fa80004a2cceac010009b39c100000c801479ac4400249e619400bebc5500015e61bb1402b0841e3c00789df9bc047c,
  0x37ab800364fc49400120800419006c48802c02a32000600800be10038e080228f232c00d8081d075000b04802c31e5cc0022080049d066b10800e1ed1a4000c080477d0009648046080366d03a8f0801a097b58b00001480b408001e7065234800a038d6000081699700060080acf90067f085b0080085f04e930817c08002510655b882160801b410082f4800a648888002c08004d5015f2080180800a1f051d70801c08011ab0afc08803608013ed078f54800620b200000808018431ed91080163a2924000e0a82e75000008800a9e9214008608008c3019808802e08004690288b4800608b56000200811b2d003ce0806a080594d00072c806e029570008852b1e000060562d4000e2263a800b20d692c00060800427019d28806808faf800e21ecc84003c12240c01040800a4907870c80bed1eb180138049ea800d4080089fc286a0812a,
  0x80024151fbc080a0040c80003c0801499001e18804e08006ad041bd4805008481210001dc804c26e14c003e539698009a04bf6c01f87ab77c002a0d494000207d8100000c31b4e8002808057010017588152080023308003e500edad06d80c83e40004080019108002f9020a850006501f30002c0801517014318803c022c60000c055118001e31699c00700551ac005a08000c508001330579790012080799100d3a48018d6a34c00300879807000024800c0800b2901b0cc80060800d870010e0803208000adc3d37c805a08000df08000e30dcf290022d54a7c0008080510b00268c804e08002f516c498802208017e900ef04806001a004012c27b85c000e0bc320000a08006cd01212c8024080033dc605ac80aa080bbed000910801c08013af017a788132081e7970010148014080128f05548c8022699168019e080177b084474848e08001b1124db0803c080303b0098788004082580b0000908024,
  0x802849005ee08048080062301095080862850ac00ae0216e80010080e6830007388054161e20003808cd3d5000070806008075fb0009b0804e089baa300004c8016127ed8001201e27c00060804f3f00772880141af0b0000a08011d121b37c804a0874780004081014b001aa08060080894d01152081500213c00512080074b0024dc8082080002f0845e8802453dff0001a08093b50008bc802e08003b90d6ec0800e8e321400420e57e001c214aa3c003008008f502adf48006099296b000010800405473800ea0d57bc003c82c6ec016404bbe400460800e75061f98800e19052c0042081262b00063880348b5d80000e573224000401cf8c009808012d1066814802208002f500715881f2368ff4039ebc7148001608005f30189fc802c02239c00360803341015cc880cc57eb40001c08045f70018d88080d1a6080024,
  0x801f670007e8801c080060d02e800803e5a6fac002e08006a13204d880120802b6f01f29c8048080296501179c80300803d7903da348042085db5f000150804201c5fc0084352914000808005110158ec821c0801b910096dc803a08000ad025f688018110fb800c603906c00305815440066080030504c4a0817608096fd009a6c81b6032458025e08135530000f480420a922801a4080007108003f5041d81001e0800371037ae4808207f2c000680814281000950800409130800120800da349299c80120a21e0005009508000181641500034027f780024080034711ce2080081bf6d00010a31250004e08007d304494c80620801db30a1270807659e914003603da58002a153d5c01e62351b802306f1cd800e8080c1bd0002e883360800821268674800e0a9b20001808009890113b0805a08a7de900009480f008009c709bdbc8102080177b001bf8801c,
  0x6451f8003e0bbafdf00000480120803335065188800c1b59c000600372800028c63810004e1dfc1c006e086a63900005880be23d4ec01ce0800607018f60813e6fa58400ec080348103787c8054080010f080031d02473d0034080015bd3faf4802c05553400580806b5901014c835c081737d000b2480d808029d70cf58c80847f6cb400160800c8900cd98806c0811299004ec08048080031d01b090805604e1b4003608000d3972478800c0800167117200802808007bb8a42f08086058634000c67b43402440619a4005a25e450005408c13730000188024080b0fb001860803c08004090044e88012080003508002650b6b2d0048080139d001a04803c7a46e4017c043d3c01ba0bc310004e08006fb31a5ec807a0806139000f4080b204d094007824a6bc00b6022900002a04528c0042035f48013808005b3948d788034071cd00008080048108e7c08084,
  0x800853001da0809c1a7288001e036cfc009e086491300011080ee08260470003fc85f409b2d4001404e424004211788000300806b7500f620800608ca18f00004c809a08003ad046020807808072770029708002502864001c1d268c0018080077362d35480020804555006f808012019aa4002808089db0029ac801a080060713955880be04592402c608000c1080011b3bbc11007e86afd4003ad0026000a20801ec700471c80b00807d7500024480901cd7f400f60849ff100005081123825240008080624b006a9480120800cf706830883280843181000198800c08001f70d6470800818bae0004017ac60002008008cb0c1ee08082080026900771c80180834bd7000354800e0800407031870803003d9f00040080017f234d50800608000950266c4804435a0a400ac25407c009608003b300a0c8806608d374b00002484882c2454003a3d52e8003e0805345000d4c800a,
  0x8033cb004cd08016080079d00fc6c803608008330d64b88030061c68009e1714fc000c0babd4001cac9fa40036083d0730000c080265cbef4006a08000471879e0800e08004bdb337a480642661e400440806f8f000fdc8004063fe4012c05bfd40030080004f080006d07b21d000c08077e90002f480120445c8007a0800151080017b0f56e5005e03dd28003e091092d000014800c286eec009c33da54000a198948002c4236100076bac78c00900805ffb0080c480ba08038410020d081e2565d0c026e20bcb001be0800185080024b03037d001208011c501efb0822608003f106e70c80d808002a10bb4648080080127d002a5c80600807f4b00b974800a0804121006240803238b5740010d402140026249c7000300800a2124e5f080d00804879021090801e0801ea100813c80140800edb01013c800401a3040060080016f8b82dc8074080621d01692480280807ba10004448036,
  0x800ce301b800804808001cd03ca3081b40800287027e8885f4b55a20002a08004554e2afc80560817c65000460800a083594b0000b480622c6be80004080092f054fc0801a080025f01249c800608004c700ca00806008002bd00d34080720c9dac00189a0b7c004c084705100032480060800b57038568801e02edc4009608018430b6760802c1688d8002e0806a4b00119480b607400000780801d6303cb3081360800e7d00c93c800275f520002802949003ba10d34c003e0249a000be08004c70043448014080107306078480ee0807d39016c2080c002e86000b67e2e9c00fa3d5c00006c0c7a88009608037a90005dc806e08001e70a5820812626d6dc002208092210087908006080021d008d3c802c227e0c0018080009503c61c800a0802773000a08803877d128000a18b4fc008c25361c00d20a8f680132112d3c065a08006830179308030,
  0x24718003c0800359006d408006081fd03000d84800401e0e40042080042d02bf98806e08002a123cf6c8040080c8b70024fc804e08f07ab000030800608201ad00008482460816a770001688062080232900528480e808002bd080040900d8cd003e08001990101c880102492b8001408504000160800059053fac806808011a12ae38480221bde000036080521501c554804e0801231011aa88068080112d007e88803062c5d801667ce8f4037a22850800c62188b400183568b400ee280230002608007bb1231ac80060802c9f005218805e0800035319d64804a08004a90060f881241a808000a8080295d002f10806e0800fb50020b480c008052090034c480b20df410006e13ab540064338ea400e40364d4000808014b100d42c804c09bab6700000c801e0849d93000360800e080101f00225480547c18540024089228d00004480047abe5400322a575800c408010791b25e08110,
  0x803a67000540800e0800f0d007604801c08003cb3f5304819a43b0e800542b5290000613b014005a080606b00037080180804f8103b32080582ffcd000420800cb50c93fc807e080166f000b1080600800f5301527080120801ba700a9a4801a080075703924880400969a8003e080163d001edc80223cdb48001a08479c003a083b99900045080ea0800557bf952c8366c6a95002e21861a400080800a6300298480600a051c0024080006b04c70c802a10f82002320804c150054fc80180817f2100027c804207d05800745501e000960801777001054805a046b400004080009d0364f8801e0801069009d14805a0806601011a18800877bc78007608006830d014c80200800cb332bf3c800608004e117d080800608010bb016ba4801c080018559c3f4806e0805315001de081fc0800a3d3027a882e41329a00124291c78009e080445302248480309f300400220342780020,
  0x800a9727eaac8078080538700c92c803a080004f080007f0c88390020080022304c018804008009594c97b8808c0801e3d000d0080e40fd37800640809c49003b70801e03fb6400c60800b1562cb688044080affd0001a080100800c3119b600804e21c9b400140800ce529350c80340232a4000808119cb000f4c801c080176302dbf480a21694880396080016f064dac810e08007cf907e0080f80804a39008ef080a2110d8c012a080d4ab000378801e086789d00002480d808009f7001a4c809c3eaabc001224285000029bb61c00d603b280000824be10006a0800bfb00ac8c806e0805dd3000340807e0800ae700248c804e0817819001aa88048080bcb9001808804e0800c2f00136c806009fe6c00282a98ac0056080161b02c5c080d8215a700040c1b990003210e464001e223c7000720800ddb1d644480dc08081bb00156c82fa0800e1d166f20811608002dd0ec63c8072080766f000d308088,
  0xb09cf0001e1dac8c004208046e50016308004080076d10864880080803b110310a880644e04b0003c08062d5000be880120800655069744800e5c099800b838086800840800397549fc0801871cd90000608001c9007cec80ae0842d8500031880f0080d7cb000b28807e080085301746c8054080006d08003d1058c75003c45416400721662d8012612dc14018e086e0750000a080ee04d5d4003e081603d000a78800c0801b05000fd0802a21af64009c084a1bf0000dc803a0804faf02fe50802001e050006412bcb8016a0ac13c01363e2668006e0804f19000874802a080334701a3f8800604840400520843cf70000a8803c0800c9d20c4908006081b6eb0000cc805a062a300032080085f00259c80044dbfbc003e433b280040080049d5a7ba8802a080c4910001a480b4a444bc00da20054802d40821cbb00075080ec08dd1802a415c090001a,
  0x1f34b8016a08005b3003004819801d42c004e080a3db0001b8809a0801c450a022480ae01b8b800480800b7b06b7d880261000035222f34800ac8b998003208005ad12fe9c801608002dd006b58800e0805803002edc805408011590daaf4811805514c00f204f9c0019811603000280803d1b0096c0807208003b302ad2c821008001f300cd1481da02bff8000610953c000e0808e8d000ce0800a080042700510c804a05fb88005a1c3b040016058ae800a408068bd0075b080040c3558003e0811b310001048012080090560e1388036080076d942b8c80c608010870345d0825004bf30005a0bb164008408005810034748090080202912ad64818806520c04b00800af11ba4a4804e189578000a03b8d400321afad000360800d010053a4801c09711c00120806ccb00286880248ad7a00032084d55100038c807608001610cced0803252774c01ce,
  0x80f94f001be4808c0801d69004f4c805e08010af067b48800e183a3c00040807af5000f6c801201e87000a8080011b1a8800801e312564005c515cd4000a08165b50025f880260801e1300126480880800de50064748054066204003608004cf0055f8806c1ad330036ec59aac002408088eb0001dc800a04f2d800260f298c00340804a230011f480720805585005d60804208001510e7ec481460809a25010090801c0bdfa8000c08000252e5180819e8ab1fc01aa080095501f59080080800869019ae08018150610002e0800d7932069480e0904cac000a08000973b1d80818e0806c590037b4807c0803e0f03dd948056080010150ce40804008000470480c0803008fee0017c04e8480076080028701a43c8054b1cc2400320805dc10179908010060db000200b4fb0000c08683b3000218803008001cf08005c90090b9006c1084c000466ff6e4021e0296780118,
  0x195a800024080073704e3a880c6082dfc7000054809e08991bb000050805a01a66c00460803901057b70803e08003970411dc80345fd9240146021d40000a08006df011f94800e0302b0015c143f3804b6082a4d900007c8048083342100008c80340800d81048bf480120800233014eb0809e090bd8d0000348034080005308004a902ea7d003009e75b900000c800c3d22dc000c1898dc008a082930f0003488012080074f2ab1b4806e08116bf00047880165d870c006c21e3ac02840899d9300005c807e08001151e5c00800a08008bf05052c802a1868e8004a08052a50003ec800408165c7002b14801e36cb400078080cbc3004e30804202e74c001e0800f7f00dcb080540804453001128800c0802d89001590803608001fd08004eb00ec950006080043f012b888086d064a40144046f4c00463961c80194045350003c0b8738011a080010103815c80cc06e614004c8c45640024,
  0x800c5b00ba6c800608002650078f080b40800f0759125880c6080e90f00041480145c49f4004208043c7026b308028080011516e9c0805408f6c1d0000188002083f76d000104804608027ef0026e880120b33f4005c08009ef0ec57c806c7407f400ea0567800034080049d53e9f8803c0800517002e20806208005cb00909480302f7c04003408013270e4a14800608007eb02f3e8802a080027702bd7c800c05eddc001a51221800340ed3000048c7b8100038080dbcd000800820808003010392d08050302f90003408004eb0071e880080434780004080035b022ef0807808002ef00a860802a44826c02a208006c58c0ab880ba08722d500004c81c008013430495e4801a08003591bf7a080160802069014c94806c26421c00a40800449080046300ce3d0118080222b017e7480f2080f69b0019408006019a14003c0800503d8d9ac801e08002e3014000802208004ff004cd4816e080002b0800071d31b21001e0802fcf007e548012,
  0x81b22d001bd0802a08000d30be574803a15b7d8002603b4bc000a0801183081eb8800e08099af00f4348024a897cc007c08018df005694804e0802225053d90803c0800b1b382cc8802c020ea000460815daf0022a48044044abc004e08016bd0261b0800408000470800065191fe9001408126a7000680800609cf04002a08046b102b220807008002d70134408074d4f55801da0835acb000134800a08022f7035b508068023cc002586982d001300835873000270804e0382d400da083cf2f0002608214302f28003cab5f4000180800133080038f00b7f10008084fd9300008080160ec844001a0cab2000120bd3bdd00000480180803a79000e0c81f6080fb2d004e6080420808a4f0026ac8008080636d0045ac801009b7fc005403c7ec00ba0800259013f5082a808002a5005cc080300197e001e07617a0006603f94c00100801f1b00092480320805c2f022b5081720803ebd000dd48018,
  0x81cc1b000538801c0801f85003ab08026081056b000f14801c11dabc002a0250f8003e0800a3904898c80160f67b0012208005cf02cffc81a2080657d0007388084024de00060080352d00d02080186efbb0001a08168c1001dec808a0800277007bc8804008021b501db08816808004e1012948816a292d84025c0801c5500a11c817608003136e64208012080007f0800335024f2d001e0804dfb002800806408047ed003048800e0804d270014848010077e5c004e08242e1001260800602e4f4000e08008cb0038d8812609186401aa01979800220801021030fcc808a0800049189840802008001fd2b2100803c0802239013738802a0800469107c9c804c08000470800097261bdd003c0e298c000808001c10562048006080085f04bce88028080378d001a5880180803e0500073880668ab13c001e08b38000ae0824cb30001bc821207a60003e2098fd5700000c83e4152de4001a581ec0005801fbf00020,
  0x1000053184938819e02b4f403e0080022d00a31c804c025b84004e2f87b800020800eb7001d74800408013d907e00c80361c65f000183233a000920ef2fc007208025d900f81880bebaf684003008006b9b4fe4c8116085cfc50000d080c0a5811001f8b7eaa00072080dc7b0001dc801808dfd7b00002c80160de7e0002c07e9b8006a080338304a96480ae035a7800a20e595c0072098cd0009eabd8c4001608000df069dc8803802c5d800b80800a6100658883d80825ea7000138804a08f2e4006408005ab02958c8032080abbb00d028806c0801d7506a3608036080062f4ba8048006029f68000a391d7c001e08200390007f8806c41afc0002c0a6b58b00000880162aba6c007e080011b02a6c0802008000e9080035502140100e40800139c14e18806c08003d700c86082be2e4f1400bec65868000274b1bc00ba1130900024,
  0x80079d0020b480b209a0f8001408083570001f0801007bc300048083040001408000a701e4d880120807207002384801827514c00122017a0003608ebbf500001c801e080179f00ba388012080094d8630b4801cd7cc4c00080302fc00180810f5b0005ec8012040df800300800b6f002bb880a208010fd0010f48036411f58001c093ff00062081336300010480823757f800e408c54550000608344026788004e0328f401f2484dd80210080152900344880840d435000220800611070df4805604c040005412f0280004084c7b300003080d80801b6b0013e080120221ac002608002cf0090b0804008176710026d080421d3ae4003e08008f9019030801c0817e7f000bb8801208006a3002de480ae107808009c080002b05fe8080a2081ee4d00092480084c9e1400160f2d000002a02884001c16f7c400960800e59047bf88030,
  0x803263017d348010096112b00000c801a089540500008083de0f11fc00d08d3564003c08210eb00018c815c080dd530001a4800208001a30093b0804e0899cc0016080013911cf5880386f4b080028080181d0016688050b263b80010080078d91759880300800407054f7880060812dc10002dc802c080091d02642c803a080283f001b30804a03e944005408038c503c7c483343a00a400a430525400420800b5d055900849c0802ba9000b8880020827e4000408006ad003f9c801e044580001a44320c001e08001eb01b4908028085d4000985ceb50002a0cfe6c004208ca7410000288030080bb9100036880181131280028080738d0005588024080043f544b30806808502390003408034080249b001c08803c57c5a00056080067f004934803c0801169001004804608000bf2f409080a808afd5300006083ea0bd72c01ce0800a57074f1083ae077c94008a033f000002,
  0x5ce8b4004408000bf686f1480040810bbf0020048018080042d05925c80060802821000be88024080015d01554080540800223664e4880060806341003174804e5753d00018080032b046bc080c6080004f080008bce69f5006e08003010800329014f790058080017500cac88006080017b64a79c8030080d27900447c800c08079670081b4800608131c5001518804a06e1d400120800dbd49cee0801e0800cfb0013f4801029c2a40014b5edcc002e0800347007680807808006070655b0818216a1ac005a0806cb300ae3880fa029acc004a08003050245b080d6061b3c00f208242e70008c080820801607001a0480180814cf5001d34807e080490301df10801209694e700000c8036080526101bc00814608038a706cdb480d60b0238001e0815a4b000414802a08111eb000588800608001f7025ddc8108cf8ea400260800cf13158b0801e080b8930007fc80a808261fd0002bc800c15038c003a08010910016f880840b9fd000140808735000c88805a,
  0x591fc00023bbbb8000408304af000360800602513400300404f400a208004070bf6d0802627fcd400062b1488002408018a70023508028080004908000d3130b01002c2212b800281da01800860800e5706923c802420f7940042080183513718080fc08012b90498e880fa24f774011003115c009010675401c80802485005b84806471dfe4016412fc8c00ae4b1a780018080db250030c8804634098c00982b4f4400760804859006c0080c2305a8c0058080091d0437c480660bc1000066035574001e080649f0190988024231db0000e074984001c0379bc00120800047046c08805007a00800a008009890046c88044086443f00007080b40e26e8001e08376030001348004080a3e100057c809c02757c00ba1960980134080078d013250827c1b092803a80800dff00e1f8802e12e4cc000c,
  0x8058a30003d480368c22d00208080085f0085e080260a100c001c0800e2101557c8090080c72d0034d4800e21ad6000540330280052080158f1ae23c80e40299ac01e608013d50015c0803c46e618000c080458f0096f0803ed3bf34000631d57800fc4c4e100094080062f00298880d80800a390cc16882cc080264b0422c080300800edb06f6208004080094d0035b8808c0590c000243db7780078800ee8000485ef0000080826f3500019080a008066970159f0809e08006c50693a48046080008b0331c881a001f82801360800d3d05d7d48014080365900470c800a080118120ac00800e14bbac00246f8b840072080005908000a307e489012408025ab01ec30805008037610016d080040808e91000498801a0806737010e14800c0874a7d000044800a084fd800320804705007b4480fa03a9b0023608015830950e4823208005cf00294083b408002a10187f8806e02f2cc0028,
  0x10f1240024021a640064b09ff4002c0800907017a7480822c7870004e01bc9c00485cc5a400b62c10e802e80805fd500d7f880d208005bf212c5c80ae1d5a68025603d82401701c8db4003c081e51700104c81ae080f2b10003a8801e025644000c0b3e5c001e080910300f8e8800c083a193000600800208214370001248028080116304ccec803809660400048c835c00362389c8005c080df01005a5080281c4940001e0800c7360147c8020b95fc400100801e95047e7480600810525002b44806c08016552c34e4807a08001e708003470111b901c20659cc003a0823bcf000660807e084790300015c8068085a87d00022c802e199e18007808019db0aa328807408004a327f760811e562d040018080008308000bf03ef4d0012080d16b0001b08042080993d0001bc801837a84400140802ee70006348034080032b04b7d4800e080047f01a470801e081855f000cdc800c,
  0x2fa4c001201ad2000068f3dac0022da7150009608075e5000984808c09aa91100001c821a753bb801bc08015c50019e082c024eb60002a08b8adb00001480660ab140002408141550014a88052080049d009c54802a0804f7b003600800c0f3eb8008a3b8c4400de080397d0017b880060db3e4002622bac0005a0800aa9022dd480246164a4000608027c5002af88016080d4e7001524808408005770bd654805036217c0022780ea00078081779d0003f08038080002b08000b519aec10036272c8c0052080152b024db0829c080e8af002d988574058dd0006202453c0034080215b01a85c803c0801021004b84808608c21c500002080162103cc001e08006530c2cb880ea080046300552c8032022f40001008000b5ba9d20803e08a9889000044800c0a330c002408000a304ce14804608022e101df8880a40fe71000040b87e800780832f2f000048800e,
  0x5756d40112080022319b0008026082571b0000bc802a080003d08005ab05fc610094080136900130880c00800a7b07b97880c808b5b80060216e4800160800a6f1635fc800808000df4e21f4801e08000670668f081c0080201b001fb08296079414007c080766300c6e480360873c07000060802cb7386800482d9bf800064d2aec003aa36758001a080ee730004548046080748d000f488032579e740004080366b05b23c801e7fb8100098180000d6f6b208066080427d003b2c8006080063d008a588004200700003c08001f700a608804402c60000cc860468007605c07c0060080875b00023480f2080ae8b001fb8811819da480284071260034c08080f5001b48801ed09854002008004cd1142fc803c08022bd013ed48028080a58b007ddc80903a19c40032080027703a94080f607342400220809bf9000c90807e0805197007b84800808045f500181480360801a7d13a2d8802a,
  0x8002e765675c800608001a3028b68803c08001cf18a10080040823e090000d8804208009fd00f21c801227db9000840800223052878800c0806c350014108050082393b000dd0800a18aecc00480801a93000a7480d8087fb401c441e50401020810a7b0009b0821a025104002a0865dd70000788002088fcdd00001c802a0800043080006b9e6cb1008808000170800035102fc10086080026b0731b480ae080393d0037d8809abb2dd4006608818dd0000a880741f9af000d00801da70008d0809c338868000e51df1c003608024f5000b508058377b2000bc3e2ac800224e060c0006146d18006808022910022288028081b1810000a8833c080139d0096008026080004f08000959d823d000601bb38000601bb5c000a0813339000438848626b2fc000e0921c930000208028073bf00014080062b006d4880460812f2b00081c80a871898c011c0800d210a41a4802408069c50006a4800c080355100055480a8,
  0x8002e711757080500314500018a29dc0009c08088a50010788018080058f060898810643d9c400e0081f2350002ec8010bc1dbc000e03335000603c6d1000160800da3002c7c80561458f8012c28bf2003300801b37001f00819e080094d03260c8232080051b01fc20801e0bd2f4000e0819f03000658800a052d34000601beb8002c08007db007bb0806a14229c002abb6ed80044b9cc60003c08128e1003c28803a1a315400500ba2fa9000004804c09df84500000c80a814556c004e0b1b7000200800a7bd42fd0803434d538010220600400ec081503d000194814e08000e906843083fe0800df30d2754804203fbb000cc992558004208001cd00e1dc800c082875700005c803a4fc9c800aa06e974001c08003d108e254807804e81c00664e3cc00212081ae5100100480280800fd30015cc804a080095f081368805a,
  0x8019b10039348010080128f1a14bc80180c31ec005c8de384002808001191b948c8068084e823000044825c081d8a90009fc80140806b57000b5c804628000035743f8c0420800115a653cc805a08020e7008910800603bb8c0012079c800240147600010808005b300351082ea1e1de4008208001af02e4588038ca29e800480453380052080b7050001448018171f3c004208006df02d6c0803630ad340002451c30001c5291b8002c08000530800137a7b94100240806c8f00024880164b2f1c00140800c5b3a3aa480120802c9f05e300800421e4780120183cd80014804ad002ee08acfd300008c800ab5c7a000500800a13005000807808003f53a403080fa08000c101647c82a696f51002ac09d1b8002a0800133021ef480122c5e0000320218b4002e23cf40002a08000ef230d0c8050082192f00008c8018080011508001670414450004080503f0019448042,
  0x81212b00178880181ac718003285c0cc003ca4d91c004008014b1332dfc818e0801877047090819810000fb012820803668a8cc064608e2a4b000018800e199814004c22c674001401b6f400362012e0000a878b5c000c080c3010007d4800855e1ac0046282c78002403c930003e0800d790f7bd4804e080050b0446f88022082090300009c802402c3f4006608000d30c62a0803608fb015000054800608fef8005009e728001c3611d000660800e2700111c804461eddc009a172068001e08065ad00a7dc803c080167500156c803808002a5008bfc80540e1ae4002a01ae88002401a360002a080729b01915c80d806739c00b808030e5000bc4808c080017b0b694483c00800bdd03ae8c808a080443f004240812c0800137230a2880c60801ea10053b48070080015b364944802a08dfd8001e0801ead0551648020080ffef0006948018,
  0x8009070089ac803c080763300270c802a038c40003801bc10000c0587d8001c08001850b9a0080d408f15a300003880e4302a50028e080214f0063a4807e024928044a08013d501270480840800de525c1b480a80800d3f00367c800409af44001202fb200030082f04b000300802c080201104aa988006080bafd0008cc80160802eb700cb708012cdee6400600818ad9002334801211e7b80060080648d0032588024080052700ac20800e0852e9100011c802a080d1810003708004080405d00037880420801391001464805a042f9000020801cf30ed37480062462e0009a022d4c042e46be9000d0082c6710002d080200800cc71052b0801292ba6c0082080001708000250dba3900360c525c0036080894500d9b080200800fd11800b0807008012df042330802a0800f0b24f96c80300279cc00140bc3fc008e0800727003d08803002afd8002405fe500042238cbc005a,
  0x24300000e01cb5c001608015490100f8803008044ab002d18803008014cb015e28801810d56800240800061599e808012c183e400180801d89077f348084906fcc003208038470013408004100010d037c68800c4bc120004e08002dd08003770094ed000e080a6ab000fb8800a0b94e4006603d4b80086083279d0000d4806a0644e8000808000c50261f8804c0800f0d0b4480801e08042f101ec8481940800aab02b01c800c082fe5500091c801c082757d00011480300800653017dcc807a080444b0425d880460868a4001a08053e9001aa88106496bb400c817ec9c00be08017a50014a0825a08017b9012e2c829e10737001b6080a135000f3c80261966e800280800599106de8808c0800fa71304f0800a080044f00a5cc800e833da00010088748b0000c0801a0801f91000cf4804e08004d50057b0806a34071c0036024150002008000650295f08028041a60000e704ee4007c,
  0x8004454ab0ec804208077e1006b40802c0834129000058804c02c2b000083ac340000a08033c107977c808033403c002808003fd11fd3c801811ed94005608000c505758080040800fd1045108806008009a30403088026080388f002b3c802a080015d0e9a9880c0857858000c100003d4bb980813c81625806985bac78012c08004432bee8080ae08003b3059944805212d9800060080013d02f94080022089f4004e1ea0a0001e08025e10219bc803a2cb650006606d52400180827f310000fc80140813bd10008bc807c080da770004a4801e2277d8000e03206c0028080023902007c802a0807bd3016de88008082329f000158802408005f303f500800406a7580006080247d003984803608008bf00dc80800c1cb978000608000e5060b94806ea44980002808001cd080044f020671002c0832db500012881780800d8703dba880620806949000d04827c0800c6d05923c845008005510226248046,
  0x15f72c000c08222df000a1480a82edae4005c1641bc0022082483b000630809e2526440052077cd00194081bdc100014880540488e000662bbbbc00ae080491900839880460800af10092c4807829271c001a0803533001eb8806408000250ca2008018042ed00074081fb6d001768804c0800b5715fdb0806c08000c1031db88192080016f00acbc82a80800b9b00259480d2080109100dde0804e02e65400280536dc000208038c50066d0801c0800a7f004e18803c08001670108c08014119498000aaab344000e24eaf8004e0808c3b0110e48004080df670019d480420800bb7008340807216eec400e422ad24038033f3bc00960800607005ff8800c08000b30f9830801e10fcac005e01b1680204080bf890069f0835a09156c002001f7d4001808005650041bc800608002579c27a080580800503027e1080140805d410016e8801008019450019f88072,
  0x342b0000a0809469002e2c805a08ce51b000078802c2955700022080011908001eb0168fd00060800989002d608060080009d0800199019e61000803d610001608002650c4af482c605dfe800de0801e07001a9c80be08034d30008a081c4080722f002b588004080137b01b5108020064af0001c0803d21001818816e0a3194f00000c81e6cb6790004a080ed37000394808242df6800386cf638000a6f507c000e25fb58005a384214004e18b798004c01b63000747e68d8001818c2c800640f3b70000e080226304345c800a08006fb004d4080845167c8001a3d7cb40018077a14002408010210016e4802a022e3801320803be300e6448430084029700003c81d008001cd0292dc800409d53c000c08173710025bc806e4df828012c0823035000c808084080534b004a78802a0a7e4c000a15951000320861d4007608087a1012cc08006,
  0x8011ef36ed3080184fa3a000625c69e400167b68700002085d9b900002c801e2d0430006008008710046f0804e67b61c003605e4680034080003d080031d144301002608013bb0b1fec801e3f65c80052038b7400560801cb7006f688028a01ec8011a0801b2f028e6c80c608012bf001068806208024d7039f6481ea0801951000a8082dc0803469002058800e0800c0b002c3c804e035470000c038678005a244504001208118c90001a0801208cf1400700800cb93231e48024071b4400a208020a1015450815c2fab58002a080003506f1bc80500802d0703271c80180807c3700373480363c2d08000c09673000e80819c25000c60804413c0b800186996b8000a0257040080080fb2d001a8c80302246240028080a84002c04d87c006abaed48008408001b7013ad080aa0807b19017bac817405a05c02ec04f44c0026,
  0x89feef00001c80060801acf03fe0880127fc84c000602ff4800240805461009470805808001391cd820804a1cf9c4000c080b7cb000544801e08022030014d8800a080563903075c8018080153d01df1c8090080bd41006d44804830081c0024080100f1e549c8084080008309f06c801a02b6c0000404ad4800323bb59401aa3fa60003120813607000484845c089a1c001608004930066d880420c7fa40032a79a10003408004c1038ec88030080004904e438807a12a534001c3cccfc002a22d238002c080095502e91080100800e95002c10803c0304f80014080759d001130802801f4a000180abe700090a5aa70006644d93c0044081235b000e5c800c052d8c0022080011b5a9660801ed693ec003008ad0f900009c803e0800b9b059ed8801c1c3a10018c04ccf800e02285c801fc0802da900474080f00800ec30b27a08468,
  0x127ea4000608a76b9000028804008035d503b0e880f0057528001e0a173c001e08008bd010470803223392400220fe3880032097ad400480800a4933061c8096080062b1595c880ea0740d400220a68f0002c04d1f80058907f68058e134d6c001a0802c7703705880180801357002ac8805a3ddbac005a080e419000800800a080550d0029ac806e080158300511080a2083728b00007c80580800dcd0ca1c4805602dd9000e206a74c00560800059029e00801208004c70fb7c480240812d190000c48030024e54000c8c011c003a080008308000c7167749008a2e827c000e3f14f80022080319900068481100800175a0dffc8028080048108006a3006ded001840cd1c0024080112703170480b6019d6000104d28c0000e088a18500002c802a080203301ea90803605ed14009c0800c7302561c82f208151e5000a08858809eaff3000018802408034e1000690800e,
  0x800b155c38ec803e0a4b00000c080c145000d78808408002ab0cbea0801e0802e1f0129ec801e1556d80022080267b03fe64824608001c103ef58801467f1b00012085232b000254801608000530448e08030072fc00048084c5a10000f080c60f3c6c000e0801ae3059a588042080017501e9d48016080019903838880440816f7f0000b080c0080007103d8108076080119b0fce948096080012508001f7070ab901a4080102b002b5082520805eaf002394806c0802b5500378c802065f704005a08016cf00170080120803c430035d4807804c07c0022080015d133458807208e08c007a080000d08003d12430110054570fc80064085657900006080f82308d0003008003e500f370803008014bd005a1080180ccc8000060802011009dc4800c080035b0699ec8046080003d080008b386491005c043228004e234664021a0803091005e0882be0802627028cbc80de404df0006229fd74000c080cc230001648024b108a4009c,
  0x8094a50003648264080263b001f24803a08a168006608016e1000e3480540801a7d0312b480480800c950fc7ec80720801db313e0f080cc08021c10008888014080059f0779b080160801e4f000b7c80a861947c02c0028b94001c09f894001e0436200026080e0030004f4801608003712956f8800e0803f0d002c2c800a01b9d8004208066c5005334801e08001b10c5b98808a080006707cbe4800208020e705b220800a08003f500d6ec80180800481006f848032080032b061f28809a080009d08000c7044395000610300800920805b2b00035c805208745000d8025ec001080826ddf00009080c0082957f00015080501d7230006408f6995000018802c08012af0eacd0802e0801a350110dc80080805395005c0c8048100002f25180c805a080305b000ec0810012bc40012c28a20800cc080dd0f0009f0840e20fb8c001a0827e0900008080180946e010000108012a46ec4002a08003ad00951880060c7b340028,
  0xc6af0009a0868e1500009c804808b05c900003c820a8c9e68029408022e10010b0800c080004344d49880180802d1d007e788024080ab070009c080180833acf000210800e0801d9f0008ec80240800185b6465c801030c6e4001401e7ac00060816f610002f88048080510d00baf8808e2877e40026ca98e000a81d7e5000a2300cac000644eac0032e054c3c01b82c237c001c0a04c4000e08002a5013ca0801e0815fd300022c800408005510081e480b006fcec0006085494f000050803a0829db900081c800e0800b2301f960819808273f1000f5081ec02477800600801273032a08802e0801633029b5c801e0fd680005001ece000a6080067f22a394803608026830746e8804e723dec002408014b1029c6480741a014c001c080086901f9d4802408015d709e244801e0802821001ce0801a080efe1000544803a0ea9180092080eaeb002d5c818c1615cc00e4,
  0x2f31f000ba08021f1001eb4800c01ef24056a08005f31441b080b4082a9850008b8800601ddcc0026080006508001df0e395100961ea3c400108083440006059508000e18a5ac006a0800abd5010d8808c5c6470003a686d54001a1b95c8000c08003df00eab0805a4b6464000c0336d4003aae60f000fe08009ad04170480061bd528001808009d9001c88807660029401ec0804bdf01e69c804488ca3c01b00b6aac027c084760f000064835a4d41c00028080973700705080062086bc0006080d9790074b880260812f710019fc80040801025004d6480122cfe2000680814f950005908022080051b0068348024080a53b00045c80441480f4001642c0300014082d301000218805e2e059c000c0822bef0000b480860800e3b0032d880240801871000a0080b2080033708004bd01035d00201adfec02501c3d64006c01d0c4004a,
  0x80037705a284810008004c7014ae4803032349c000208000593b6b00804606a6a4000601d44800360802d3b00072c80186c8d3c008c080086900307480ac1304ac001e08000ef093c60800c08003b3adabb8816801cab8002a72ba2400060803653005d4880140e6050003602bc94001c08549b300008480c00800853010d948006080044900528080b40800871998838801473c850007205285c017a08005fb03e36880940807af500b6d0802c08011d7000d58811808000ad79d2f880a40800119085be080a221585400c073759c00300326cc0066803110009410b288013a770df40042122ff0021408001a302d1f880320ac264000a0ab69000240800f29002da8801a08002ab673264800a1f49a000560824f85000c94800c080157d01055c801e080136d026720808e080008bd7514c817c080011b0285bc8010080006706fb1c8050084766b0003ac805e,
  0x8170ef0000b880d20807d3f0015bc80ea0800ce300847080e408dd97500002880162117c4008408011d10083648032080015d03a090827c100006567e8c880ca057e1c001ac9c3b0000408020ef000fd880b0063dd8009003ff0800588a54a8000c4211400006c6204c002c26029c002e08008e1134b80801803b310009c182a78002a08043b504815c802a0800cb337c9508012067944005c694eec0160080051b27330c815003a8cc043208003fd028ad0810201ad3c0008048c74001808014bd0ffd0480041878cc0002080bd4f00398080400800443022e0080920807f190011bc80160800c2f0075f0803c08002f90074e88026080c37f009394800a080538702f1488086396fa400040808c810002f480560806155000688809a0b5674001a080096b0027d0801808004c7014a808126c7fbf4010e065288024c3bd080010e0bf6bc0300,
  0x80010d03c18480120a60180064080191500a5f0802a14c58c001a0a1f48002a0804d95039314804e08a46db000068803c08027d1002b40806a07b3e40014c025640112047a60005a5c9a6c000e0ca7500118921060002a0c4df400440955e4300001c800c0817bcf000464803601d540008403f9f8009a223d4c00b408002ef1cf55482220803a1300c828811c080166f099be08316080207713b72c816808002bd01f674806008037610039e4802c08b886500007480120ad351700000880e40800e8727902080301a1d4000241ec9c8002e08018490048e4800c74fae400200818c9700014c806c0473bc000a0801073002988801208004cd04518c800802a52c002a08000e902bed080460800abd010dc48012080016f08005a7011e21005402caa800500801e890085d8801008101bd0004f8802c03b020005ac4d5dc008a08031c300138881080804e170009c88270,
  0x6eed40006af1478000c06a3e000560801d5d001a6c80225022300044080098f00ab68807282a95c007e0c4dd800040803e05000900801a0800f470126c4805a0712780066080077307b6dc8078358b0405da0804205020148800e1bc7dc0006645c80009408042d3016f68800ca19640001e080bb5b0003fc805408003df01104c80f8080116300365c815a0801471007b18814a0eae94000619ef78000608001751e3da48032080303b026bd8801e080146b01fb44801c08002dd0af6ec80560801b5902b298803c627bf000720593ec004608320390004e0802408009ad007d58800e077f6c006608007c900f410800a08086990001a4829408007130d19ac820aa1f6a002fa080038f003ec4816e0800f6700b130803e029654003c05d88400060656900018024f2000e2080056531f5fc80502928940070080413500585c8002080095f827488801e,
  0x801c27002a0081a408006f10f86e8802a080033b0232bc800e0a31780018036ab8001e0812acd0013b48070081bd9d000474801e0800355053ac08020080042751d180800c277418001eae0b9c002801cf74001a08001e700b6a8808aaade8c000608208850002488010097338002a082626100006c8044080631d014884803608004cd04a120828004aca0023608c0f3d000014813633d6c800440846ccf00004080245a297800640504f0014402bb180066053b740062080658d00d268800c08001cd458f8080160800853002754800c08008f500a9bc805437671c004a0800115080025103fe010028080594500075080600614d00092082d5a7000074801208ad13b000068807e0801c8d00169c8078080955d003694801e0805281001480861e080396b00040c80d60808215014ce8817608055e701e46c802808005d55e49f4801e0801a7d119b2080ba070464007a08000470962f880821c6efc0018,
  0x809f4000e40000027b3098c0280802b8d04f5f080546e57e800020802dc70200b480100284c4001e3858d80018019d28002408000970e5650800e080033b37f8648058080aef500048c80840811fd1001bfc801a08045d90007a8801c08076210003f08018080210d0a68c080060803469001764807e0de4c800cc086ca000ea0823b2d0002ac806c3c6edc005c0273dc00126e561800ac080043f003b4080020820c930000f485e27e20980082064884003e2278e8001e284e9c002e0815ad9000720801e0809ba10003cc806029553c00f008184c00622695c000600800c6100fe0080480800bc3021f7080341561c80012592194000803d97c001608039b30047b88050703028000a9f063c005a19e2400002080141b0ae8d4806a0800751340a8880920812eef00031c818408668cf0000848078080059f01ee3485461d7e400060,
  0x82f60041a0ca534002208000e51e6a388048080158f02d9a880140fe59000041f3008000c03903000a8080003b080059f05304100540800a6794e79880b68f0c2c001c08309ef0002f48014080092308597c8066080010f045980806a08002879e29ec8018080387d011a84803008097f7010ca48008bc81e4001c0802987008394802008002cf75a0e48022908f10010a162a9c00220e58d8005025281800100800d690165a8800e08002ab064904802e08001e70800335010a410110080410b01ec2084080fddf001e60806371004bdc823a080015b1506d080227a93040018082260d0000fc804a2b3df8000a55a64c000c,
]

theorem S0 : RSFrame.seg 52065343000000 52065343997876 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004055454104511454515445055551455551555555555411515555551555555555455555555451514511055451505555450555555555415555455551555555555015551555551455555555454555555515555555555555545551555555555555555555555551555555555555555555555555515555555455555555555555555555555555555555555555555555555551555555555515555555555555555555555555555555555555555555555555554555555555555555555555555551555555555555555555555555515555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065342991808 0x0 D0 7532 = true := by decide +kernel

theorem F : RSFrame.finOK 52065343000000 52065344000000 52065343997876 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004055454104511454515445055551455551555555555411515555551555555555455555555451514511055451505555450555555555415555455551555555555015551555551455555555454555555515555555555555545551555555555555555555555551555555555555555555555555515555555455555555555555555555555555555555555555555555555551555555555515555555555555555555555555555555555555555555555555554555555555555555555555555551555555555555555555555555515555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065343 * 1000000 ≤ n → n < 52065344 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065343000000 52065342991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065343 <= b) (hhi : b < 52065344) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065343 52065344 RSData.cov b hb hlo hhi
