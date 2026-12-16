-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065168
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:34:29.566483+00:00
-- url     : https://prove2.me/submissions/e082e09f-ef2b-4fe2-a48e-a7386c4adc06

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065168. Every even n in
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
  0xc52dac01fa0801b47048380804c08013df03e1a880440336a000de08020ab00a73c810c080026b172e84804e07c0b00014088818900002880040801c4f01a3408018069db0005608002cf00a22c800a08002a1017b50801a2247dc00120d35f8008e0802ee700549c80183d734c00621c5898006603b14c017a2d05f801063f99e4006c0826f0f000e9482ea021010027a0643ec00383c3db40024056794002208010a5133e008060022a4000327f693c001008004810e95d4806608531610000908038080346d000f80802801983000026d310c000a080017f0a8a9880c608001b10672cc808c080092f0031fc80546b3e5400760802e2d0005a0800e077b9400060e23880022022494003808e9f770000148192076d6000640480d8005c08009c700d9a08054059648000a0810efb00011480506e179c1606,
  0x59f8c0007c07bbe800f008002a1030d388380080453100365880dc0802e2507f2f08186029b2c0030138b4c01b6080467f0008e8807a01b26c009601b8f8004e80023c003002035c002408003c7006044801c2069040032020a28003c08005b37d8220801c08169d3000528801808006070d2c7880382ea24800280800c731310288068020c08003005b0480012d99c84003666ced8021c080135700acc080d808000ad080055701eb9103d808000d324d8e0803c08005110063c880882b91e8000808001373714f8801002eed800300803611000fa880620fb9b40016040878002a02cbd400720831600036877c5c001e0801f1b026ec880380801d35065de8802e0293ac0008080a2a9009fbc806a08000d30abfd880240800f6b461880828e02d084005408007bb926e5c804e0800fd3015ae0803214cef400a02a0fe40084,
  0x80045d005ce880ec080587302c7d081062196fc001e340c38015e207fec01c6080022d01566081aa94a124021e5fcff000120d1d1c003a08275d500013880540815221000570802408084a9000a08801a08004ff1c387c806c0801fbb00d9c480060867a170000d0802eac161c0006080008b390eb8807208056f30226bc80320858ed100004080120c38bc002e081a5af00084080060b811c00e672a7480072563464000c2dd0840048082b53b000c4c819631c17001320801d21013b848236174760004e062c6c00480800e570053fc82b6080188f01f8a8815015d3f8006204bae400700800ceb08abc4802002f45c00280403d400a81c479c0008b93684002e080098f040ae8800e180c64000425197c0006080d5130002e8800e08114350006d4801e08009550212908030080048104411080a03009300026080b2490065b48042,
  0x9fac5d00001480220413d00006080069d15c44480300652ec004808015410048e4802608001f702d5988006080042700799c80240800139080025700f8d5028e766bb802e815c6c800240729e0008808010f301ee1080080801b5500be40805e3a2b34000c1e19bc00080802807001e74803008661510001548198080055d005f5c8040083b0f30000fc80303c6fcc0102021468025409634000220800ad97fafdc80320809103001da8800c430d000016080236b018d14801e0800cb500d158811608007bb0c34c4810c083a07300005481d008016330028f4809446b57c0002080009d067988804808000e914eeb880fa080484701443c80600809d5b00021c800201bf4000600801f85031e808004081c85b0000a8801e4e5cc400420f42480072080269b00ff9c803c05cf34004e080011b793ec080c808cfdc1000050807008011d7070b30800898d8c0000a0801ff3015c84805a080529301e7088138,
  0x80013327c918806211623c00b20b4cf0002c08003b9b1cdb8800c22b1a0001e0801d0907b4cc80ba2f53f000520936cc000c0afefc0026100bc800480ab190f000008800408007d307be708072082f195000a44800808019b10a567c808408154b5001ffc806a0800a6f00624081c4af1ab8008e0958a400d8080050b011fac81e208004d50800647005de9005808001b70358c880f20a8fac002208082df0055b080422ef2fc00e008001d3010d0c800605f78000180ef570003021b39000a202347c001ecb243000be08048a103ed8481d00beed270000048010cb13cc008c30bb340010213a2c007208000250800281140a4900620800f071d5a54803a0c7ce0003215962c000c01ed9401540800737c9e45480a21efa6800540800ed500351080fe080ce7d00023c814a01c04001ba08004bd20dc24805a09cef1300001880500844eed0002488042,
  0x80e5670010d480720802c57011a18800808072e300020880222b95cc00600806ac900030c803c08025270049d4802c44020c001ec15d580010a00578001208043e1016dc48218080026b05654c803a47ded0006c0cf8280032200d8c0046081c8bf001c98804a08197b10002d481309d0f8c00780800a9f0e1324800e03fff800120800c831fdccc805213d700007e20181c031808036e900812480080802e2500b9cc807c37820400c608080bd0102c0800e74920c0010833b8c007808004cf07740c804ac77480005408188a50000e880720578d4004e019e88003602cf84009c080202909d0e48012107650004608226450008f4802c4ad82c0030080303b000884801e0800529ba829080480806c3100b08080a2080452b0013b4803c11e67c02bcada9fc00e408002ab02e80c8032080191b000ca0804c06613800b65d4c9c0052,
  0x804643015ef08090080a5df0041b0802e080402b01e21c8026d40e4801080805917013048804c0816e7300114081ee02e24c001c080063d0039e4801e08003a10040b0806284543400360800443048ec08030080078d006fe08078080277f030d90805a0806b11000244801809c394001c067b0c008010000970a7fe480040e5c5c003092130c000608006d9002e208020085b5850000a08052171b4c002a0802a0100ca6880a402efa0002a08000a7080017501dc55061802911c003c080006d080ad48072245480002e09edcc00665ddbd800621defac006c031c1c0042080063d1479f8806408007f7029430802c713b48000a43ffec006608020ff008868803c100006745e340804e0800d012881bc8066380fb8001e329b14000803d4fc000c25303c004e09ecd800dc08024df0025e080ce0361e400a802bb34015c080263f0144ec81c0,
  0x79cbc0332080142f0017088028029ad8005c0803fbf02fbd0802806012000380804fcf000410805e0927e4f00000c80262820c800480801127029d0880220d4694002a0807c310021c0803201d8e400dc080151f32d084805a122eb0005c2e0618008e01eaa4000e0eed0001ec08066cd000a7880d20800a7f84f904803408003d10db7ec802a0aa2c80042090587d00003c8018350c04008c04b6d4012c0d43bc001e0b59a8002e081338100012c8078157e6c002027febc028820000058431f4802802df3c00de1d1fc0000c08002e304a868803c08016c304d37080360a958d100000c80240a55c6b00000c801213ea680080080015b058b38800a13b6cc002c0cac64004c0800a49216984803254cef000a00800745005af081740801a21026988832c171a90000603e47c0040081e29f001164800608018371beb088014,
  0x14e330010662fd8403b608007cd03eb78801ed9da1c002e08009fd0019208020080159b003b60804008000bf01a6a08042820794002c080b91d000254803a080413b0003f08092080042d00554c80902496ac003c0800f3100572c805801e83400620801b9d02452080640bfe380036080085d001e0c801a09e973700000880400814bb70009788024020f70002c080048100e1b880fc5d5260027a023ebc024608086a50001e0801803fe700006080017b012da48062080013d032c2080fa1801a400f60800043111cc0805421ef28001e083e6a100024c802c5b5c6400489b55c4008844fd5400180804357000dbc801408184a900034c801c080f9e9004b0c8224080476f006004803008001d300e7dc80160800e57005280800e760ab4000a0802c87002370802c0ad8e80090188d38007608002bd005514806e0833f890003708030122e3000ea08008e936d6048160,
  0x5c3140004038754000608004cdcc7770808615bf14001e08059ff003f08807c0800bb722a730801e080084105d0e4807202dcf0002408000ef09352880b604a2f403d207ba58048a0812bd10007bc8020080aaef00139480300800dbd002774800c0c865c000a08009550c139880604274880006080509f005d248030082eebf00006c802004dc5c0060080052f0074cc800c0803481033c7480a8080b8af000bcc80540c6088b000004803a0fa4280002080428300e0fc803a0801f910146108048080030175ce4080320ecb3c0064080006b08000a309a08d006008005db00cf6c808a66324000f0119be0000e052474011a0800841002fb08114984478028808025f7034528816004b708022a0a3024000a0802a25005c70804e2c52e40002025f10008278327c000814c46400100828f0300008480240807eeb001ca480081662d4006a08009490045308020,
  0x95c7b700000c80441df44c00120800a85010f40803c0807aa1003778804ec3e92c00480818e59001324805a116ae8004602f6ac003c0874e9700003c803c080013908001990407f50096081a47f000b40805c08009e3002d68804e0869827000064809a1a9e680218304be800282c7d38008c0800209165ee080c608002230800265017525018608029650013e881bc08000dfa98d908114080059f00f9f880340877800036082b9a9000054809218ae70002808013671991a0808a023ff4005c54b4c40022080044f00783080da080022d026be48010080300100090c803608312bb0009f0801e70053c002a08010e7006fc080060800a1f00dfd4800814381c006608ccb3b000028805408553cd00017080822a552c04f40b5fac0058080074f1942a480360806f1f000d3880263fb6cc003034fcc4005e0808dcb000fc0801808002331fac10803e0804bd902d6f48028080238f0084e4804a0806ff10004708006,
  0x80ee67002484800875896c001e01b9280042085337100005c807005d96c0072c6dd70001a080385f00067c804628000037ab890805c08004a9043b2880160217bc000e0800b8d01bd30804602befc005a0228f000b00a046eb00001084ae029dfc005a0825055000300829a087e0530001748002080076d005ac8808278120c00360800097017cb880260808af500068c803008005292b078c80ee08005a70059d0800c08009050c9f188152080022d01027c802208007c301773080080801253001040804808003a138bf90802ad2f904002e08002e3870780801e080009708001cd01b06d001420998c004e03f6800078227a1000241429d8002e9eddec000e0795500076082494d0004a4801208000c70ac44081940800d8548608884ae087599100006c812c0db444002408002810488348032184838004c080103900b46080064142f40044080042501117480060800f0d007100800a,
  0x66bc34007e080048b0030908012080541300351c803e080264b01b29080041191480084080001108000bf10c201006c0907285000018802c0dc13000d8096bacd000020804002b4a0009606b7b40012101df00018080009708001390e4361002601e3dc00580801cf901d6dc8080080094f00f584806a0852b41000030802405926800e6081ee2300187480660800e3539f6b082320e918401ee27a6d0013c08375310001f88054080201d00777081b208bfc8d00001c803408016ed201c6c80140804091008e9c80a60805a170013b08068080e2af002e0080400fb580001408256e7000278801823538800ac088919100003080060879f3300003c800214d440000a09e6a0100000c80480800199016dac801a0805f650004d880168ff5bc01a00ea1fc064604f41000145ac538007208003710043848070080066500459c800208001eb010100807608000b30f4434808a04950000140804c2100db58806a,
  0x80259310f194801808070f9012e648042082265d000168801e0800bcf00a014806e5dbba0004610e3fc001208000c50197108036080813b01041c80420800469499a40804a3eec4c001693ca800032080c2c016c0806c3100aa7c811008020c30006f48036080017b02a0e880300ac6e5500000880120800d8b00be6480120800445cc24d080a00805bd5000b70805001feb0011ea85b5c020c0b3764015a08003fd004ba88206615064001c0348b4000808001b700816480220829183000570803e080085f001a8c801e0908cc50000388018080a153003cb88064080064d003d20803c083db5f000048800c08001cdba225080aa583dec00be08017330115808072086e593000024806809452ef00002c8078271cb400040802e0300087c800209128d1000010818001e2f0009a71858404763f667000c60469e4002a080521f009110806a08000df0c876c804a0801dd7001cb8805a0c4dbc0004,
  0x19cb4002e05a858002c086e17f000110802408008270081988018080194501467880700804c15013d5880780805efd001d88806605417400607a0964000c03da0400483bdfcc004e0800e95000f788048089b1d90000d8801203a944004a40ccd0004e0800fb5000fa482aa09e4c00018080382100c150821c0ed85800020800e710484cc80180800617050edc80a608001f70800647010d8900320800d2d003fac800a03a3e000500800fa308a340803c0800035bf579880b4081e03b0000a0807601f9d40098c1b574003c152ad401302c021400500b579c0006163dc0002234e90c001208003377aaa38811646b554007608139c90000c0801408202af0002488004100004f142f50806e0b08dc002408089ff00366480cc0801f4b026704808e080671f000288807408a890024c08097d30076788426080915100053c80400803a1504c56c801e4ade700042,
  0x800e27020f7c800e092018b0000108034080010f0288a8800e08032cf005bb4801608017f3060180800808009856833b080a06b17b00098142300000a0800dff03186c80b6080811d0003808028080031308003b3004e91007808021e900144081700689200046080033dad1f9c800e17571804780d795800e005fff8014808044c90007f8804806823801d40836a550003c080260943c400240816f9300149c804009944c7000024800608020a1061920805604c0f4007c0810e65000a44805608009e308a2f0801c081437b0005b88006080531500d5b4806e08023510064d080180803f7d033380804818c59000180800c7700d1c0801c080006b0269e880bc08015290a0af0804046977000b008004eb023870822e970064029e08003f5026058800204a63c0034080152502edac8002021a5800962c70ac0042060fb80012126a7c002e080033d20fd488006150aa4005c03473c02b8,
  0xc933c006e08000f1078560801208039e50047bc8052080440b000c78809c080d9d30005a0803c4855080054056e80012608043f9000dbc80f2080015b01a5908030375890002a0803c2900f104807089d3cc00020801b550011c880220faeb4012e0a403800300893a6d000088804c11592001205f4c600080a44f2000160f5a54000c7652f4000e32c780001e0801273118124802a0816ed9000550801c1057080042131004000e08004fd1514d8805419c310006008015d70e8ab0803c080077900a55880100802ec301a778803c01dbe0001208008f912c2c48060080ad45000aa480d2080001f0fa1e8807e080ae4d00996c8086062450043e080125f00190c83840c2a44001e039430006a0801b05001554806c270c24002a0804adb001590805a08169df000fb4801e0c13e00030080230b063900801e08009d9149274800e13a8e8002e,
  0x800397077420800a72377403500fe53c022803ab7400040801247053544803209b0ccb00001080460db92401b808009e3006064815c6be57400520803df3004188806e0bd32eb0000048004080b8f700024c802a08009490041a0801808054df00aa70801221987c00200802069054dc48094080a82b006d8c8032a5484000420ade0c00160a659000668ba63400d250ef20014c0ef7f800a0080227300e8c880382329b80040080009d080025f061c0900081cbae800a80803d8504382880be080020b011a6c8200080037703928c81d209db6eb00001880780583f800242852a000d205ea1c00060800713062bb080504cd830003c032e880022080060d0e9de480420806719000a5080260cb53c002e080116f00a188801a08216f500157c808452f4b400be267b70003216cef400c4084bef9000234808c0800b3f028c0c807208004b102166882e6,
  0x4f8048000e08001b1075e9c80280813e0100036c807e08017cb001d70805a3d22c403c0131d9c008c08008692aeddc801008144410001a4800205ce00000c0810d810003b8803a0801cb500627c80660965b80026080020b4c9abc8024080062b00a6e48042105a300042081669f00044c8048080110b0023448094ca551c00122a5910006003e970003860000029afaf6c03c130a38008a0812c25000c4c804808021e90013c4805e431e980450dac1a801aa306abc001a10f90000a208001910800239063375000a3b1a98003e080a577000254802e08002331d94308032022c04002a0b2268004e080102b01f70c800a3775f800141340c000d2080003d385e14801c0948b3500002480540800e573cbafc804e100000d080016726e9e100260802abb0ae9ec800608f3c8002e0543e400c208070270026f8805401ffc000b8080015d00e49080120858d3900003c80e6,
  0x8013d53934208030459f0000140804d1b0037e8804c2514c0012e080107305e90c811a0c0370000608018f50124048016080007101fe78800208001af1ac5c4801cce25fc0002126a78008a23e40c001c080046301bbf4804808001b7083b44800c2cf10c002a0800737015690805a0f9c240006427110004e3b43fc001a2c6de0015c0801bc5000c6881ba08db76900002481220a26c0f000010806a08008a5013fec81563d161003480800dff011be0803c080120d02fb0880067fffec000c080061f38778c800e08003291889d880540806ee9008f80810008030bf0211808032835304001008000c51f23cc8014080e40b00044c8030d6092400060e48c800220818f2f000ffc8002086a28f0000a0803c03e0f800363818d4001e08000612f870080fa7174a4004a0ae362b000008804008019b101cfc8809c08016d3030e4081ee02de4400e2043f200024,
  0x8028bd00328880aa080b9cb0001fc801c080031d30060c805ca9156c006459a6840140044f3c00ea08022310167a8800a7123bc001e08004eb02b968807e0800a9f0836ac80140b60ec006a0800355013920807808001b103d590806e080103d0014b4809a08000a3107220817c0a72df7000008822202759c008e080011b00f228818e08004197711cc802202a228014608029d70a60f4800a03e0580054080239500246080124b2dfc00080800335bc63bc800401df6400124683c0000203a5640036080010d0c5bd0836c080055d04a0c88004399b10000c02dbb8005408029ed0353d08012092914900000c804e0803ec30004b0804409a3e8004232e73c004608067450003a88030125fb8003845f3e80010080152500184880501b641800f0080093530e36884f21d0aec0048d019ec0034080024b19fca4802408012bf0f729c804e08002230494888024,
  0x80018d1d501081741e3dd8004c3b883001100801499245810804010af1000180801241002a00800603345c001808078d300933c801a0da650004c13a26800cc08084af0056a0813a08200e70000bc80d8030554001e08011592cc300800a01a034003c0808f830047dc80125a01b0004e080017510a07c8066080060d080074b004b19016a11e7cc00d802c52400de0801e4f12cd88805243af6400aa0802beb0301d0801008000430800059195ff1000c500dd8007e4f287c001e95e8c000a2080098502fe2c803c710214006e0800c7300d408821c080013d0803908058080027702a5408096080ed6b002844805c082268b0009ec80340803e87013e9c8006dc0c980024080824f0002a08026080d4950002fc801c0df854001e528d20002c2a13e8001c97abb0005a4a585400a8080138706732c82420c2c98009c08001af62a05080220cbe5c0042,
  0x8007090cf3f08078080049d003660800e02206c004c0804e8b024b948078022614012c080b1d300adac802003cd1c000608013eb008f18807ea4b90c003c27b20c0006080116f200648808e0801421052944812e1583600064037bd8003807c9e8005408000ad183680803666cc74006408025e1009b34806e389650014a196844033608002a100bdb080fc2e8848001c05eec000180857943000030807828206000060803aa90024548030737a9c0002080a4ad000190809001ac9000b8db1560002c0806421008068801c08027b900a41080480820fa5000300806679394401b844216c01f0080090502cde4805001d27c00721380e00058048f900006020eec00060585a80042100002b0d3f2c80bc0b7f8c021c08003350397f4809a0800175033ed0808408002cf109278804e080023949194c804801e9fc0056,
  0x953f6100000c80023dcc70005e08103e10001d4801e081374d00010880200800d2b00d3b8802a0804b25005b34800c0800f7f360b9c800623afa000580810999000b1080d80809d27001080820408004a90c514883560c4ad4000a0800e87008f88800e0800ffd002d4c801807117c00600856cbd0000f4800a080acf9000888807e0802b4b00194480500804bcb013bd480dc6c9ccc003c080bd9d000b3482c02901ec006408004ff07f80c80020800c11a2508080281000035d4e3b0802c08404e90000b88060082f5550004d8803a08007f70296dcc00208001fd0e66e080b408138eb0000c880c60801979057d7c80900c57340010ccf1bc00b60a370001c0080008b080009d01de81015801cdf00030080067f0022108022096d567000024801e0259b0000852916000286daa300020394e100136079b0c00ea6e3190007e8bf104001401ba9c00060800ddb2274a0801211d40c0016,
  0x8000d302aec08196080254b0a233c802c088e01f000044803002bab4002806582c0078029f3400bc080c20500017c80905aeb9c000a08000890976b080180802543003540805c08039af000898804608110c30006cc8026080103d051d90805408090c1000238802a01b5ec005e080010d08002cf0136f90032068d2c0016a7b728008a080078b00299480d20807877004410804808080a5002760802a080269f046bb4805a08005f3002a1880262d74cc00400801ab90a95b48068249f5c000a8434080090022cc8029a0805c290033fc80720ec430001e08001df068f04809208058030022d080522000005080009536dca500d24d4108013453126000e8080a187001770801218c3fc001a08000df0d1bd8803c0800337420080807208001a57496e4805e08034f10030608240080184d0137a0802c293cc800120803ebf02f0bc801208239870001c0802e08003730133d4813e08013371d6bc8811608006ad5b96f48214,
  0x80653f0027dc8250080c641000fe4812008adbc0048373a4c00560801d090077d880ea08007eb48a78c80463a6758003808000252fb3b88082160bfc0002088b93d0000b0803008002ab997190804606defc00086721240024080006b03fc9480100802173006324809e031430002808002bd4ca520802401cb48005a8fe32c002c0817a0b0004e4801808007bb00383c804808babd700005c8040796fec00320937e800360690bc0060082668900083c806604b5f00018085a95300020083f0080410b00166080a808001a500b81081b00800f0d322c90803a081df810000b4801e069b400032083d27900017c8022080cb590005888134209d5000d80836c91000400800a66a8fc0090033d8c003008004a308008150039e50012080681700550881d60815ac300013480341c5ad4001e021f48004808058a300328880020806a3d002d5c80b8080055d0222848014049f7c03c6,
  0x98531100000c801808007510537cc800c08a5e3f00003c801e080028d04c7e8801e08000592e988481b208001c121447880402a3f48006801ef88001231b6a4000a08013d923631080860ba5fc000a08002ef5a2250804e087c15300005480060a0cc8003e24b06c00580802ec100f7ec80860a1a73f00001080e8080955d00030080b01d362005441c4dd80054152e500012024d74002a6996a8000c032520002c0accdbb000008800411a780001e080b1b3000c3c80140805d050049c4800c0806737011fb48054074e0c00b80833aeb00009c808065109400a80b9a5af0000048162cdedd8000680dea400340803a79000bf4810e080085f6f1c3880480801cf30013688002597c2c00240c7934001c08001910254dc8018080082100d2cc8020b3166400309a57c4001c7f0134008a045138009608216890002f48372080005308000efb674990002,
  0x729e84007e0dafc8004202334400d208000975b7fe0803a080349100d9a480300800529006144802a08156d70002288170080010112c4d880d601e27c0036080025f029a0080369b90dc008c8bde6c01144546dc0322080006508003cb05415100540800a67001ed880440800f7f00e860804c08005dbace34880141944a000060803e1d007cb480040870efd000024806e08028bd00dab0801808003ad0ab10080580e6370002a08d54c000620c250002c03a50800be7566cc0014080783d00038c80fa080092304a400806c03a458004e6d4a3c00b63435a002b008092cb00ffc0804210f0ec001a179f0800120800d2d003af4807c08017ff0da0dc802008003470ae1fc85580801e2b03bd74802a0801fe700086880d008012af004758803c080038fca2bd0801e08002e70131f48002c39a90005402289800220c011400740800b9b003e3c802a0857d9d00011880d6,
  0x800fa700f7a080ba08007cd0fff14838e1d3df0001e08008e1266d6c822a08000892207808028047550008023f110000c0801d1b0032988186080019108001f7020b6501c808016e104ce8c8034080094d0990cc802a08000e51f704080685c2c300016080059f01c9bc8002b1524000c41283e8000c080509f000d20800c4a5de800aa0800f59006adc802e0800eef001788807803d93800f0036eb801640803c53012f4080ae0802cb30012dc8126123e68017a050ec40012080022376910080280801d75003090800c9d68180036400c7400300801867004be480b00801549000e148022080025708008bd007de900660805afd00072c8006082f0290000f0812c0800167aacc8883f6103e9c013408a604300004c817401e874000679ab300094496398000e0814b3900010c801074e7c4003e080273500e510819808086d10010a0803405cc88003006c798003608055b1004fbc8014,
  0x8304d000121abf640094080028d4486448026047db8000c0851d430000a080180800071080007f177131003a080184d04c61480120817a3700214880321f50a4001c10008cb0053048036080094300279080601ae8f000184bc72000e401b82800d20278940072a94310000e083f29300031c803c0f5abc001805467c0010080009d080050305a36d0014083cef90001248096080d1b1003538801e0803fd3000634806aae75d8002c0788f002a40803d3f002a18838a080089f0887ac80200828bc50005e480886d373400c20c6440006601a984001e080041900a328801008004fd025e1880120681fc0078bf084400143bf324005e08013df009a20800665280c00380802b310666dc80225ac420003e0e18fc006602b5380060081be17000c8880064d78ec001c0801fb5015924801e08002951092d8802408079cf016b9080020804e3d012c648036,
  0x8001c9357ca880180807f190022f88012083820f0005948044080ca07002134804015132c00180800a9f05cfac803805740c00046e1bac00180737dc009603a698005a0259bc002a02f430001808008155c9a6080a4030508003c0801ca3038d208042125194004018e604003e44c36001141f5ec80496849e9403260817edb000c80801618873c00261e2878000a08006fd05b46480b40308f4003e0801c27006230800a080582d00f4448002249cc80022030fb400900800c0b0118d4807a08000fb080010f058961002228a99400480c7d94002c715004001e08003a123189880a0080348b059bf88008080204d00479880060800f311c53c4802e040f80000e0805f27000284800a088f491000030808408012cd00142882d808007ed02b2088024be4170009065ef9001f008b136b000030824c0815493000c48826c0ad7200048,
  0x807b370134ac8098084c0210003c4806a1abb30021e080cf550019b4802208003290f10b0801808037df001800800c080004f08002b306100900140813f87002440802a040ffc01068617e002ea60ff0401d40789140064506cdc00480800a4901ad24800208051170011c8800a08022910006e48030056bbc013e1da648012e2202a4004e08351eb0005e0807204e4c40016080013d3696308018080064908e6e080380800851137ff0802e0ad304001e0800b65274098800c05304000300800b5d0097e0808608000df080051102f145022e0810b8001c751d400032080071300af6480401f5a44009c3fd28400320802f450161c080220d2fcc000852525400166696c0006c08003972d8268815e0804705010d2c8288644d1c013608f43000320806c31001e1480d009f9b7300000c8048080191b0e4c3c800e08004e1003b8080580801247002eb0803e08269f9000f94802e,
  0x800dd500946c801c05d00c0002064858000c04145000100800dff058890806208276df000a5480041c78bc003c0453540002080153d0252f8800638a3c40030087632100005c8022080074f0033a880320800cf74067ec804c037be4009008f9c4001a536c78001608009f50551f4804408000670862948022021f3000c80801ec100df60801208026c309b56480182d951400540840f2d000584805a03c310002208023dd00503480020bdc280030080091d004258807808173a7000ef8810608051f500309c81f20813531000d6880025d35bc001e080103d0023a8801e7c401403d00800eef026b748080080011504f7b4801e0defb0015a0802135006204803015593400565eba100016080076d4d036480140b77b4003408011c309c294801a08002f90ec4e080360802cdb095cd4803a02904000485c313000322424d4007e0a4f50008e,
  0x8004b103c94480106312cc000c0805db900bd24817408009f70295bc8078080224f0053dc801a083e147000058800617c89c006a087865b000168800808003e50421788006050344000a80a498003808000a7ad3e78803a080074b10d274822208001011fe0c0804401c348003008001bb1e2e1880300717e800040800c5b6a67d0802408537a70002b8803e06e10400a80801223048fd48130080052700a38c865c1e526c004010035c000664c698000c081720001a0834f2d00068c800422a5bc000208002abd9ae6080300800b65003380801c23b33800023d0f9400120f96a00090080c7310004008088a238700078080001f09f6008096080300103c21c809806eee4009c1352fc00280800da300bf6480140802b6d000b84800601f5580010080060d0ef718800e08019810008b480060800b5739ab2080700800049080079f03e641035a46b50406487c2d5c002c,
  0x80b281003b1c81ac11c4d4004e033aa8010016372800f81133a8004c42b97001620805a3b00095480c0080095909f96c800606f36000360d647c00060803fd3000ca88002067f94002a08011f5022610804e080006508001010351ad0060216bec004208465001080f1f60000a08005b300303c805a080010d041058869e0800fef03a5dc800c0801c4b0f172c809c080017520119c805a08004a30f4678800c22ae000006080025f0f2644805eaae3c8001a2892d4004839353c004e0817c5d0000b8800c3be0c000526a4cdc00260769d0008a7ce56c00241bf04c007c3ee23c002033eb54000408000dfad3ae4804208083350002d0800c0800a750033488032174ca4002e452b38000c0800061056f4080b40800713052d28801218e064001e0801a170012788024080047f007b9082600858ea10000d083fa081de790008348020,
  0x8005270033b4833c0a44e4000808b057b00008c803c08000a303d2d4802a080b7f500047080420f043400881ed6d4001201de6800120f29f400026be2d0005a029f240132028058013c194fa002b808015c509f8d0806c6ca0c8000e08021af002bf48012081742900011880307da418000c04c7200016080cd0900441c803c082dc79000264805001bf7c004e08003a11e578080340809f61001c08808008019b100e128807c04e5a0018603ee5c009c32cdb401e00801525042a2c801402b124008a0800c2f03b26080a0baae600002020864002a9547180006080a4ed00ad148018196a8c010008041f3003bf480380804729000a1c80043dc7f4006808066b90004348024080332b08dc1c800408023b1000dec806008061cd00f89481820800c6104873082bc08000ad226c9880060800f1712f17480020a38c800485190380076,
  0x8001b103aa70801207dcf40006080280d00522080245485f8000e0803dab0004f4802805682c00180803577057264801a18cf58001c0941a3300003080300801c2b00357080b6084160f0004548048c1879c0022080042d1264b0805a03da34001e058380003208090fd00248c8070081937b000474800e01e1600090020500029e080020900b76c80f2081256500032080fa08002e70050dc82961c744000820888a0f000144802a223e7800380889f15000028808208001a5080033b01746d00a808002b3036f0c80720800da307f5c080500c8860000628d56400340804ac50084e4800e080005311f4d0801805eca000100800683174840806208037df0008248150129b7400160800a8100177080e4216d9800328f9bdc0016486d68017c070ee0007c08000891e3978807201dc1c002c080079f004384804808040a300221c8184080c0910072848048080139f014cac80f0,
  0xbb9d4004a08007790e034880c40c87c0000208272350001548018025b7c005a173a5800f003b9c804f00c9318011c01bf20002e080094d0017c480b0039e6c003a080085301ccb08048100002b05fd60801804b810005408a982900004880087057d801020825ac90004cc8046af71d8002a13ebc400440285ec000404bbc400263b06c8000a1d3094003c081762f0007bc8020a63dec000c08c324003a08009a97b582080480372f0009c4960380008169d68004c0800f2902b35080140a3f47f0000088046080233307584c811c1206a403ae0800a13015dd8826a2310c400a20217f002160c87613000004801e833ed8002208024a100075c807e815c880006080020b0488dc803634dd30003008074b10006f0801208000bf71e56c8068d9af0c004608005ad004b30801e0a82040042,
  0x3b2e8004208157c3001874800408038dd0370d48056080013d0800359035c01009a0a9e75f00000c805008024850008a48358083abf700003c81f408030ef03ada4801c0b37fc0048080031300a26c80ead6d3e800080802ea306a32880060f088c001008044fb0172bc8014765adc000610dfd800041b5b80004ace398c000a08012b90011b880ea08e7b9b000024803e08001bb0082b8809008004810226e8800c04f33000fa080010f095a24805c0804d9b003484801e13f2f8003001cd6801205bc568004c0800101062970800e08000c10a4cbc800a08000b508000d3436e01000608012b30307bc801a081a54300104081d808326830003f0862a0801693024aa480263a12d000040229c8008c0809395011a7080247933e800962f0704004c2bacc4009e0fc688001c3671d00014087399f000028800a080002910172480120d90b000b0058f90000408002cf080037300dd290096,
  0x3333c001a08afe17000050810203bbcc000a08008bfa68b88863cc9666000060800e5d04266c802608003ad22694880b80800e270060a880120802f11061a1c802a080052708006bb0059a1000c11a078001a05dd0400488a19dc003408312c5000054801208227110003d8802409db90001e080029305e9a4803e0800f59000ed8801608009fd005b8c80800803235002c24801e01c7f0008e080157d0084cc800808008cb13a25481240800eb903984c8024080107b54cd5c804a0806023006f80803c08566ef0000388046092d0c003008276e3000e4c808a0801541004b1880a2080013d1b984c814003b2cc00b21c6e60025408005ab12500880305bc01800d8080e3270039b880cac78864007802e20c000c0801f4b00393c80021980080046033d44000e12286000f40804807001de881280800f4f004648816c08002930415b0806c08011d10577388036080018d011a8480680a67240042,
  0x8216b9000340808e5968d4000e08376030007b880364e09a4001608000b311be30800c08015c100157881d60fa5ac02e608004cf0ca02081b20800cb300155c806a8980f8005408012c1004e00805a435d2c00182a063c01100800ed500de7c80300802ce300464c8058084ae0f00029480cc047fdc002c08346810000448040767bd400de02334000fe1390040006080d84d000328802408000491c2af080161c3854001404666c000a8d8aa8007a084471100009481120800df300a7708018028a40006c0810033000168803e3c8164005a078ce800940811545000ff082ee0862a2b00003c83ce08096cb00029880f608004550054c48022080028108005150075d9001208003010056c48038086645d00005c802a08004c103e800812603af3c003c075374001c060dbc0038302fa400dc8005a400183edad4003e0800b7b0231708010130bf00036,
  0x80a3fd00024480900d686400f608128a1003c508168080002b102ac0830073814003a80ec870004e08006850085e480160823a67000b58800808062db0019e88034080004304983080240802cb700eda8805a396534006c03030c002a3fed78001e5a891c00482b7e8c0060080042d129a14800e08026c30010a080e40f7558004608018d10c5ea4802a952f38000c08001b10396608012081eb390004d4802a08032a7001e18801804732800ec0801b3108b12080c6050f0c00520802f05049950802c080389900ae6880fc0800083080027705e06103c408000ad9856f880422eb0e4002a02a9c0001e285f54007808000e9015c3c81ca080000d913c00801608001a308001b100a89d003e84e30800120800e0900e2ac801c080062b097644803008024af06e43c802a0803cdd000f788020d4e5080192080031d01b2b4814a229370006c08547c30000688010656118003801b8080054,
  0x800ad9031bec80460800083031ff880420801d711819ec80145ab1bc0016022ad00056aa8a2c02462277e8020a089211f00004c8012832a2000e431514800220bb05c0048086783500002480240edb3400304a910c003c0800cb500a4f48090080028700b8a480260802f81009e48802aca8b440028029b1400020800c0b111050801e32ebc400280804ee9034b3c8036080ffa90013088006133fa402f40802405016b84804a08007370036d081c0080028d74ee9082a00804bad004950809c09634800fe06986c000408003f101311c801a03a820001013fb000050047ea0004608003c7003ffc800c080413f01cddc80140804bb3006154800a080aa8d000a808026080de4d0003ac8058080094fab72fc801e08040310067388098065a68008a085065d00002c8046217ba8000c08000251a8ce0801408001c90187b8803665c9d4006086252c0078,
  0x802ff5005c5c8258cad49400de08007094712c8801c08000ef033e70802ac0fe4c006008022db0b5b6c80180878ee9000114801201d9b801640801b0501cd80816e88f09401900801bc508fc0480380800a610037b480160801ea10132d880120803ab70007bc80080802acd002cfc801010001cd073cd4807e182bf8009e08000e9080017f01a1d5004015bbec00a20847a530001c8831208017e90d9b0c8098080018d00e7648082270840002008007511ac300807c081b9eb0002e8803e12aa5c004e08145e700067080ae08018f500efbc80240261440060080478700c16c806a08000670800277131d4900a4080142122f4b0833a080283d002bd4805c11044c003008024f5007bd480220800b510d4d60801271277c00326d4348004208137f5001264804c171e04001e080014b6e1b40803808000b343fdf08052080056501c4ac80120801bef01a478800801da68001e0772e40010083d5430000fc801808009f70028d483bc,
  0x14cb3801aa08c7c7f0000848012030f30001208ff43700003c812c08058f9013164804a08005b30147e0808a3d6a54002a08036d1001d18800641c06c0030080094d0f6064801608001670d7fa0800808031d50024508006adcbdc007e08114dd004ad8805e0811d83000114808608001990800329022b81005a1207e400240427b400100d54440066146e08001a03ee940070080002905c2ec8014080161501084c83003cf89c0006028ed000240804e5f004ee880520815a4b00014482d20805fbd000340800445a5a80002082752f000334805227ba9000c808001a354f280806408030710325f88030080023300d278801e288c3c001808006230024e4804208006470160f8806e0a179190000148034037cd400600a2858d00000c803e04797800a804aba8001008289cd00028880bc0800cbb00d0008012080727f0041b4810808027b9002fcc806c4c4a4400e42ce26401ec,
  0x803d790056e0816c743988000e0800aab003cf480040800251007854801408029a70024ac80480552c4000609326000b283b0d400a4081c00100010c8282080041b98e87082f80800119047ac0806c01a898001a08020270d41648082056c10001808033ad03120080084576d000049a6368008c080112d00d5d0803a0809b2f00105c801e0802e250103e08006080c103003fcc80d208f1f000500820d000a614102400544e69b4005a0208f8005c15491001446dcb980054081bc0001e06ed94000608076df00d76880ba03ad2c003a048330006eb7e354004808004ff1043d480702c2944003c080d2e30007d480ba080366d000648804203330c001a5a686000c609552c300003480dc080b8270002ac801e08f3e05000060802a08017950012fc80780800e2f007a1c802a34141803a20801d3503597c8132037260003c,
  0x8008f90020f8802808012d1000bb882de08349790000ec80f601eeb0001208007c900a96c802a0802ab907145880180800de5008fc8800a5d64740018080029507d04c809024f92400d83e9064012c08001f71122e48032081723d000d18800c08820cf0001408022023814004e080008b190b60808402ec080042080580f002ae480ae03601802f692b5c4001208003ad34fa088004852ae0000608025cf0043bc800e0807dbf005648806c080062b0290608028da37f0006e080203303f6f48102855d9004e40e5ab800080800329273e68803608010fd2a0c1c801c08003ad057e34800c080114700207c8006080146b00609080140802b270c294880047172a00086083c4c30003dc80040800b2d0023c4801a0801d2101098880840800f4f0262f0800c080c88d0009b8804208003970080ec80360805413000bf880300800a7b0020a88082080276b0024cc8014048bfc00ca1b1d58017a0878b2100003c80aa,
  0x1d5f000580800fbb01da0080483f56d001020be764027e080861701211082380dce00001a08099e5000d7c8036080c9d9006ee080ac038928002a31776c00080899db500008c800c0802bf309721c809c09eaec009a01db200038080019100a33080520803c97010914803e248d500048085890700010080223c00fc001a05fbd8011408006ad01036080ca081f67500066c801a08023ef02c0f88040080019901e7c8807e9880ec023008051d30008b48088080010f08001330631d5013a08018b91cbbf883f401d7900018080015b00efa08008203830001e080631d00028c803c0801d9901238c800606bb10000c1afba8001614574c006c0800823001be4801808006df944cf4802408001af0800581008bed00848de2a4007a08002a50121c080580800a8b0026d0802008005fb0116b0801c08029f305920880960806f83000d8c800602c16000201e53200106080c9eb004fa48026,
  0x800e710032b4804808000254112248030080844100337c807c08011c33ce8ec807e058ae80032127654000c084c50d0000ac8034080c253007614801a0324b0007208336c00060803d6f001360803a08002a1006e94806008009d900e6c480c6080025102bce080260800ae705c134803c89f044000c087554b000044800c08130eb0006ec8024080075100247c807c158f340104616784007291b28000e2082e8f70002f4815e080001d46a800801008075bb0001e0814c0800083080011b0476c9018608688f100003483ae0237e0002e09c57c001e0802ccf08b7b88014084611b0000a08022087c48f00006c801808019491ffdac80023ce03800b208005db1e354c803c080729b0018b480021b13b8005a080007f08002f912befd005a023960002a0800133080019901342500dc080260b02a7448012b2a9d00008052520000a080074f1a3d9c805c0e1c1c00f408005270b66f4812c5cad2c00240801db70da28c800e,
  0x80b91b00021c8032088d5ed000028801c01b0f00020a979500058080011992a300802002fbc0002a0801e89125cfc8078084f643000184804c052f5c001e02b2d8001a080107b27fbd48012080003b385d30803036d850000a0803c850014dc82ee080010f1e9600827808fbd00048daed800090879e6001e608466b100032c80720197b0001011f4f0001a0d0804000c099ac7d00001c808a080280d001090807808004e1008d4080180806efb0004708004083bb6d000588807804b6d800184a284800fc03fb70000629348400a808005bf00705c800c08004ff0800509009bdd002c0812a730002d4802e0eb9380084080fcfb004a408012081b2d500146480de18000171c206083200802e7900502082bcaa1af8007402ca40002a178cac0004080ea7d000e9480061027c801ec08005a70eeb00806c08027b30adb388014028a000036070e340024,
  0x3f164002a0803127003700803c975428001602760c00420800511003d08815e05f0a4007e22d6e0003a19eb94033e1b6b90000c0801ead0030b880460805c4b0015e4822a081bc13000fb882d0080024b271ef88022080223104398c802603c668003608013490011cc80e20863ca7000078804e2c259c0018088494003e080032b03ea7080a608005fb074964800204fcc0000a084b4f300011480380800f5902863c802a629558000c019db00016241b24001a08008230048d08046326c3400a23e2c20001212c564002008001bb00eb6c8312063ab8005a1ed25c00400800b5d00c3248060080971500183c8036084ad65000378804e080049d0fec0480fc08009ad1dffac81c208025bd0c876082bec7044c00060c0dc8001408006c502a530801e01b3dc000a080013909d9e0801208004eb2baae4802c080025f00b63c80e40804d2f00346c8028,
  0x806ef90023dc80080c77e400525971f8000e0810d5300338c806408000bf25ac9480fe0800c910e3ea8809008002778a39f88408b866a8042a080be15001b6c801408002090652fc800a085fb4b0000788030081987100013880140858a0000c19fac8007c02331000125646b400024163480004773520001e080474b00126c801edada080090080297500a0f880d40800b9b1026a080d846361000301d43b00016022a4c0002bfa460001008002bd007c80801e02a56400c00805675006dec809005dfe4015e0830ea5000238805ed2c53400500802ba5001c4c808208033eb0087d882cc08013d50afed084780800f4f2a2d008014029f0800108c21580012032304001437c66c0028061794001e0800ce30c37e0803c0816e43000108803009706800320247fc00400800095085dac800e08002dd3f2c68802a07001c0030,
  0x1d3b8000808000e308002510212c9000c4c5920001610242c005016c14400ea081b865000a40801608000c70499bc805024bbac0040c960b4001e6e1ac800440226d0002aa57b04000a024b2800060822c7500012c80080806c05000eb4800a50fcb800540803341000c90807a6b90d402ac2857840084cab05c004e08035bd00428080063c545c00067094c80004080006b080007f030421004244d324009ecf542000400f80a0000808082f9001270836a0803c5300150c80fe080079fdc0cc080ba06599c00a8080094908494c803c086c1a500005c8016080139100af38808a09b5bc001e7da0d800140800ae50016a0803453539800420805945000a8c8048be4fac002a0800301035910800eb309b4000a122b200024ce93880030712ba8000608001250194ac801e08013ed00b550803608045610006fc80e4,
  0xb841ac000a085f76b000060801a037d6c00040803b7b004b24800c08002c51c5624805c0854f550000a480340800bdd003dbc807408000a301787c808208001a5012c00803eb98f3c003c039104000608004a9017b008064135ca8005008030b900224880e80b1dc800fe080343707666c81020800287538fd8806608019b102787480d0068db4020408bcde900006c800c08046d3000474808c936c1400640ff30c0162094e1801702fc01800b4080026b0185908196189c840006b36478001202ef14002a080004f5bd820802c022348009c105710004c08011450034f8802a080273700165c80b002640400240886d950000d480908e4ce4001e095c60004808850790000508030053e7000841b14f8014205b29c01a60802c23000b08800a05a59400a4170564002e080006d8c30a0817a08068ed0009fc841608af80007c,
  0x8700000a809b670002a0801d9f005dfc8032172e88006c0f6e600052080c301000d5c800e53e4600022048dbc003c080009708000a701cdad0002080e1fd002c60807c0800841002d4881dc080a06100181081a808052270029a0817abb1d3c0200337cfc0346080122900b76080300800025080002f1e21c1003208007370584bc80540801813003c2c8004215e14000e68e010001203c2e40036325400005808000c1080032b083f11002a08013c3001fbc802409917400180689f40006184ea8000e084898f00004c8040031cbc000608002ef4eabf080e05bb6b00024080580d01428880cc080147500533080100800bb712a8f0800e08026350005fc80780801ec1000e8c802e31429800443e8ea0024008440ad00052086821001c4001808001c103ef04800208051a3038e7880340800053176a00809e0803ec5000f8c801243a020005e16cd7c00020803e6500dd208036,
  0x800d8524bc6081664b950400501c7c54007008003fb24f7d4803c15282c0012083032b0003188042080a81d00183c801a043940001801ea70014e081da950003cc8380a2f68c027a08009a9437b8080980825cfd000230800a5e70f40014237724000a080009d0b5e008008084024300049080180801675050bc080becb25cc007408c67400040710640030080a54300272480480a5ad2900000c80660809b95003648805008025e1000e18811808121af0000d8800617ffac002c02c5ac00120803f0d0011c08024099f28002202f57400320259f0003408000610f175880e6ae52ac031e0341600370080016f08001bb00ba01020014020000120802c810005fc80100fcb94000e50e52000280860521000030800c08386a70000a8801804e5b8000e080015b1e09a4802e1a9010001a08000972a54ac801c02514c000655b438000c,
  0x16cb00008008000c101e80080064e8354000608008a5003d18800c02705000526d33a40012064b78007a080383300439c80284512b4011c080800f0035b481cc02a1ec04c4080013d0952e4800a0900ac500004880860801d87011d7c80341848fc013a080044f0584f080540802f2900d438803008003d102c7b880a00801a21000ca880020802051009034800a1736700048a9ea800026085fdc0030080504500058c800a080052f8a78c080480430b000140800065080028d0a6cb900240811ce9001fc080700800377288660817c1849a800400802e790005e880900803b1b005418807e080110b00180c800e08ddc59000010802408002dd1a85f880100799c800201b04d80028487f9805d80800a13072098800a080341300e544802c07bf2c0046d3c3b000780808225000660814c0800c830028a8800402be00000c085b4d100007880080800641002fc8809c5c15600060,
  0x325438000a480c2400080b6504005a4c4a2000180881f00532080349700069c807804efb4004408417790003ac806c0802b7b07094c80fa080e81b000a98802a0801bd7002d3c80f00803ba700a26c802c080025f0189c4801208008f50c2a28807809ac78007e029e2400060814f47000d60801871c110004808005c900776080b8080413f00129080120c915c0014546934009c241a0c00b40939d5d00002c803608009e306a3e88034353790008008003373300d080580802db500c6c0804802fe5000f0086977900009080da0ac184005e08002510098a084fe08009f780edc4800608003d7056058802408000c101a2b08068080c433000ac0801808002a10053f0809c7582e8000c080064d3c0640807885f250017a052e340100080023b03cd8c8050080062f031bd4801c08001670160d4804e064ed8005a08111eb000564802008046010007c4801e0a8628001c,
  0x713484007808029a700e8a480020804e8501745880400801ddb039528804ac1eacc0048477cdc005208007f7453960801408011fb310a188030080d4e10047688004080018d08e1d080360806c6500059480380454f401d408227e300037c833a026da8003216f73c009a083e8000740801a69024cf880340800bcb00be50800c0804c070004c880082ec68800580801d9500ac38801e08004ff01c73481d001da94002a080202902e3288076080305b006d14803808a569d0000ac803408115430006cc805cba93a400ac2998a400929e6dd000a20ec0d4016002aeac015c080119b0273b480987e022c003a0800a390185d080440c9158001e08b8e0b00008c803a17f1a802cc6ceb00006a10278c003008005a718bcc481ce15897000081c0ae00070039e40001e080014b6b880c800c08001eb2d9e64805a080201d062b68803e08018e51cc27c8042,
  0x8000670800577025f31000a0800a310bc034800c0801949003aa480260817180016052ca400480c82ec003c04e57c00140818f250008cc80d2080bcb7001898801006790800263983b401060800d0f02db4082d8084b8290000d0802a0919ec10000148070080086905e944803053198406b0a1d0d4000a070f68000c01a790001419bc0800180401a80016080032b0fa08c80a208c8f8000c0800e27022f50806254c974000c081d5e500014c800608006df0111e8800c28e9500034080022d1440188030067de800120800047463e6c800ed68368000408005cf019e0080060d38e400560a589800c629cc6c00783341d4015a36ebf802520806227000414801a080017b00f340810e125a2c008a0803eff010f7081fc0c4e78005008004cd09341881a249b38400603e8fd4007e03a3680044080146b106a90800a,
  0x6b15c002a0800821030d6080c00a8b20004c10b91800f803dcb8047e6119c403680800be924377c801e22a150001808071f501d4a0808a0800c91004dfc803a0801b4f0080e880720800e3b031d7c800ea6ec8800540801a2f0198b0801c026ef8001e28bb1c005a0450d8002c081a5c30008508010080002b08000b334b39100a2080004f080007f3e211d00060801a87019200800e0800cf100fb44801058d0ac000e68654800300838f7100020880ac08040f70052b0806208e5bc000c08031f70053a4808a08002239cd600801c0802e07003978804208245e100060c80ba41b1d000b6080067901904c805808007eb9ef7b4805a08000fb08006c501d10100980801d3f00079080a0164490009208024cd0af88c80100801f85004fd4801a027bc801ba08005154e315c81fa083f75d00035081aa19e9a401f87a663c004608016cf006960801406477800400800bf500e388801a08018df0050cc802a,
  0x8044510004708010080018d05e410803e08007ed0540ec8028044b740032084d38900014080820df7dc00180892957000024804a0b2666f000008800a0352bc005a081909f00021080140a64c9d0000088010542a78001a4d6d2c002208009713722d0804e0800f4313bb34805608036e900947880040800d813acc208012080080500e934803608003f1008b5080682dd640003c027c580070080087108a0488014080020b00b540800a55fa64000223f4f8007008006fd0031f88006096dd400480801807141dd4803e020a500244481308012208220db0009d4825e74f1f80136080163d01110c804a080e3510002c88064080152b0607e080bc4b3b1800ee08008e93947ac801208000431afc588006082abff00036c802454414c000c080145902bac480060802507033cf0807e3a3ecc000886854c001201f7c00004080044f004f9880a4144550007e08231250002ec8060,
  0x80007104e3cc802c05c8fc00606aae64007228a6b0007856da400006080025901381c804802333c0070080085300c9b4801e90c2b8006c0801e1700081080420802e9d016c5c80141c27340142080102b06db00801e080220305b824800e08023d500596880940805d0500c780807a080033500455c806a01e9d8053c1131400034080017f08003fd01ec49018e08022a300850c822e0810c190000e0801008004496954c08050059fe00010080005911d7808012080774b00045c8038080f6610007cc8036083082d00008080dc08001bb08004e100a069008603e00c001604f7d0004208013bb00a88480180800097080010f01afdd0014099a9c002e080c22100304880020809e5f00073c80e21ec33000c808002e3014e00803408001d302767880262819440064080006708000e50f917505d88ca18400b2080003d08001670d8f31001ed7b13400b60800fb3001d18808adc1a5c003c0ee31c002802a054006e,
  0x1ad7780054643370001c080478300c288806e0802e030a5eec805246ac280020051db80094492e70014a080819d000c9c80320813c1b0002d880060800577007cdc80b407ab7c00ca08001fd05ae1080cc08014991410d8844008016cf001148800a080026b016e3c801203f2a0005408006c52e84f880d251c36c010a08004b1019b40801c08002411dfc2880840812121000780800c08030d100d96880020841e3700004c802e0800f59001158800e082b7750001c480100802ab900ec048032080005308002511f4fc900180506f8001c51ab00014008005510f7d8080f008001150936e08012042f7c00ea04c258001c7f2b70002408221b70002b8808616a14c0166080030101059080360cdd94001208010a5006e40800608088d3002fc4800c02bd04000e0801393000b80809605a48400e2080026900e01081da0802681004bcc811c05aa840108069ee401cc08001850110ac80a8,
  0x1db44004a08fcd8013e0802e9707de4c8216080075505879080fa0802ba505226c845c08002a100783c80480819c3d0000fc8038096b9c00640800083080014b057c85000e0800b1b0239c0800c024ed80018798b980010272178006008034690812b8804e08346c9000264800e080023300ede08088080025708002f90074d1001808008f5004f20805c0807169000d7880f60800abd2bf35480120872fdf0000b8802a262dfc0090082ee950001c480060819b0b000b18803a1a184c00560811f8d00036880040802c39059c7082125979f400ea01e80801de0805e3100a01480a4401944007c08044c90037bc804808014b7005e7480c80511e401268d41f0002e08005293cb07c803010000171d337cc00e03d058007605472c003608009f7001f20804a2a6a5400ae8c95d0015403b1480044080002b080003d438a01000420d138004208011153f8e14800c0812ac002a081ca210002288068,
  0x91f88001208008bd0031f4804208002957415f0804c094df1700001881d00800eb9137918833a01a6f400380dd0a4001c080006d5e86e4800608005fb4079108032b0dddc001835d77c000605d1d0001c2d6678005c080134f003320801e12932c004e0d46c8002808107cb000cd8814008001b103575880460800883003b94829c7c0844000408077f3007554807408047fb00058c800a080033d0cb9d0803608831400060800dff005028803c02e2c0003c0d3d88002c08021d700281080cc1e60e80466080312d044ea4804e1f49d000560667940036039748004c080bd6b008640801a0ac37c007e0800a750036b0804603fe1c000e082b4950006588046b0850c003c08005811a36ac801e080246700bb38802603e2dc000a081886b0004c8803c08062ad00c750804e064e9c00025576b0017440c358004c080b7d30060908012,
  0x800b470748d48024038a0c004a2076b0001609b754001e08001994f4ce8802608004cd2165b4805239e808021008004e100ca3883ae1492bc03a2080240b0029e8800e2b6564000608016d9026f3080240804261002dc8800ab52a5c00022de39000b222c4640012019a8800140802bcd015ce0802a01efdc001ca7b9140086041fd8006c080009539a2b080120851edb0001248010ba5d6c000e080017f011ed0802a03ed64002a08029050035788016d5801c001e08011470834c080121edfec03620804429011df880600917c8004608003f1036a1480aa09dc24b000008814a717bfc0244099780100000c81c20801709014b38801a0800be1019b7c80543822ec004c080a553000a8c804e14ee78003655c44c001e0800043080017f0b382100020ac55c00120488480096080205f03710c801c080091d4df3648008080041b01157c8006,
  0x8002c5061f74803e58cfb8002808006d9002e388024080020b10176080200800b2d588fa08010080b2c3000240800ea65094011e08006bb002ec887d40803821003cc080088e4090003c080064100ae88801c0eca00000e5cd95c003405f79c00360801c8b0e5d10814a081ace100027c800e08147c70001a08010212940002c9b65d8001208005990056548022080095908dd80801e080259d0361448044080892d001f848006080630d003730807c144168004808004c1005388800e030844007c09b5f8700000c80eccef86c04d20800f0b00397880085aa70800c0d9c91800f60800d8700119c80de081b5c50000a08036080cdc100130c8010080011b03762c80c60800c0b02ac788060d02df80006080014b12a584802c1be3d400400800065b1ea0c80d4538a5400460c9bd0002a08082f10024b480200800fd300353c8012059608009474c07000260801b5900962c807c,
  0x800acf00334c80180807b3500392c8010b030f4002c24d47400180801273000f2c804c6fa05c00720801c090352f880320801a17078e0c805a0800e8f001de08052080669701dcdc807807e99c00082f8ffc001034692c0066577fb0001825f6e0001a14bedc00160801a210009c080021f8c5c0076081824d000390806e08416b700054481ec31745c00040800c2f0126e4801e0cefe80002080dbb90002bc802808018b9044124803c080037710b8dc8048080e5850007a4805a09ae92b00001880a246a8ec018208003290361008564b9a5780018080f38b0035a8801c12f3f0006e03886c001c080010f08001b702538d002c08001e70a07fc8058106be4002a08002cf1181a08018080139f045ff08002080047f4c70fc802a08018fd0343a88006080305500b74480c4084f88900011480122602e0001e0804937000504814c0800a6f0017ec8040080314b034f1480b608172d50003208016,
  0x8096310001e880040800685017fa080500800b11002f0080d801d4100010061dd0003808029d7002bc0800a08030a902c13c8086080121f173020806a0800bcf00d1c480141a730400160800869007cc88048080078d010f08807201f2cc002003cb540028031e0c007808001cf067d04805408155c300162c800608131cb0000f08002022444001601c0e0004a0800eef00317c80e2242148045c0cd5f0023a08071fb010f2c819e086188500006080140800773003a7880060801ca50d442c800a055ed8007a0800bb900e75c804608000fb0492d88008c4dd580036082fff500020c803c020614004e0801543003de8804608002590376ec803e080015d11ed8080540800f67000fe880ba08014bd29a47c800608044bd0009888012c9fa64000a50d5a0002c0713a800067c555c00040217d4007e0800ce3002fe8814c08010691e28a08490080006b080017f4332010018080079f0a5b108002,
  0x80a7150001e480300800e9b00184c8022d3e600003001ab20000c080007108000f139d309004208038ff009a748012081cf3d0002a0809008000650444c080f6083283f00008481fa0800db7333ee0812c9b1d58002e08018f50147e4801449bc04001605deb80012080044302c9ac84280823de9000b0c80580800c91001f1480840ac70bf00000c805608003f54ab000805808000a308006ad0161d1004a06b59c00304c6d140180080399500063482860753f000083e21c0004c334a580038322af80052080a1c50013bc80143ce654005a083132700023880ac08000e3241c20801824cff0004a0804831007e14801c7453740014080443b003e6c80280803fdd02a1d4803e080010708001510251f1001601bf9c0080080026900e1d48024187f64007e2ac20000040800e1d4b301880181169b800e60801b6b000fec817208004d509c0a882220a7fac100000c83f816d1dc014a08000950d04508054,
  0x8806e10000b480320b6198001c080bd9b0024f0809608008270175bc8096080095900619880720261b40078088ff0b00006c80260340a8001ca8eb80005043786000781b50b0005eb2b51c021805614c046e0803f650005d8812002b8b800040801e0b0f336080180881d57000150800608006c500fffc805a1d7b70001e08000c701491c80140804c8d00091c80ae0800277866ef0804c08004ff08007610053b9006c08000fb01d34080c608009350a3d7c802a08005e70eb02080020857c890000748010080c71b00029480540e834400b0080024b122d5c807609585c30000188014560e6000060801e4f06c3d480240802429013114802a64c2e8002850d7f80020094fb8037e5a269c047a0817a8b000f6880400802f83041a18803e080b131002594801e08011811778c08036080370300e9548030080ab730016b480a20807f610042b0802e0800565004344801e1ac2c8004e1254b4002c,
  0x50dc9c000c26a63c0038080281f000f14802208334630009008158081421900137080cc0801bd7003bc8800c07f8e0003a19cd340006081d95d00192080960800f5b1a853c80ce89b948019e07a824005e0800e2706d6e0806608021f100150c814a04e00003a80801a351c3b3080300800dcd005d90818c0807bb3016f68800e03a52c002a2a18680052080658f00096c800208018c10771e080180804ad50402b080160800bcb005334801e0833ecb000078802c080543500e6908010080006d04fdd0803c0800463011238805a0819cc90000b48032079b800058080183b0d6b90801e0802fc30110dc803e376a1800360848629000124815c080321d00c4c483365dfb480114100002fc0aee08084033308001c080004908000595c0b2100440817c57001738808e05247c004a188068009c081eac70005f080300943da7000010802208311b3000774800c0800fa71e006c803c0800a9306b0f48024080460300e31c80b4,
  0x80006d034a54806408bd3400426ee0b0002a59afb400a808007570f88a4808c080121f00116c801808002ab7fd43481a808003470127bc819209c8100062080877f0076cc8046372720007e26382c00564b9e4800ee0800c6d1faafc80063e09100038080013d0258a0807074fac0002608033f100876481ae0807a9f000528809e3bd104002856dd5c000604b300010a01e44c016c129474000809ece40012bc67e0001808005290199f0802e0800e1d02835c8050081a30500008c80304272d401000851d670000cc812c18d0740116061270045608979f300005c804c080680900f5948018080121d008ed4809608005cb1deb9080020d03b40018081adeb001bac80840315c4003458515c00200205c4004e13159000840b6bb80022080064104350c803202c50000280809da5000630801e2e077c0054,
  0x12690c001408002a195743c80d608002ab0246c080680809c9d001750809008057e5001d908138728860034e35a55c01b013460c0262080006508000ef0844210084080092301933880140800223a852d0801e26e8bc000406531c00320b423f5000008801e0803d97000c2c80460809eb3001980800c080c27b0060188012080018d080091d00a315007203f72000123d5aa4002608019450017b0802a01ec44006c0475dc007c08004cda8948c804e08034e1000c308018031e00003c49ac5800da08022390a202c810c080032b02f10c82600808047003374838407aa5c001606d12800080801d3f038a38800408010690e68b0807e03d164002a08000e5080035b058f2100120800557270edc803214a928009601bc34003408504050000b48068080018d01ad2c801c0804045000684800c3f3594001e019c68001a08018fd00274c8016080157f01a538800c080681700beb0805404cea80056,
  0x3bed400440804f7b000b44802a412c10001201f6fc00e808cba4003c080065570443c807219dd00000801f6f002680800a2108b260813a56058403ea0800a7b004ec880360800dab00106c805e01c7d00026037fdc006404f95c001410facc017a0eaf80002208641cf0000248012b8cba8000c080095506f0008042822eac000e08014e3000ee080060480ac006a08000b5080010d0328810068024470002e07b894000684f64800980820bc1000268802a080048b00625483c60a188800220800335160aac80080800f07002f2480d208003f101634081721878fc007e05e6e001500802635026040800e08240cd00046c80340236f40032031358003a08002f906672c801a031c1000420d370c00be0800b519a3170801e0d4e2c00660e7be800120800a5700fbf4800808aaf9300002c8054021334001c,
  0x8001510f87b8801008018350609d8802c0a1380007c23b87803d21bfabc00cc08023d50018cc807808068d100234c80140221cc001808007cd0089b480220501c00050056320006008000350800053187ba100100800a8b07f8c0801a08283870003d4807c0d1d9c006e20385800100800dab002148843a08004270ae014800c0e5d84000a03c1f8000608003cb008d54804893aa64001403ea7c003012f5fc001e444328007c080029501c9208042c98394001208002870084788060081b601000b28800e0800d2b001394812c736d3c02dc08027af000ab4826a0800161031798806408188ef0011108020080543b000cd0801e0801d69014f14803c08000fb08b40c8070080048b00426c802608047cb00c53080120694e400100800ddb03e5148024059934000c02e61400781b7a64004401f5f400400800e2707f344815c1a940c006608002a501b1b08042,
  0x49f74c0018080b33f0080dc803e0cf040001219b8d40154080089f009174810208005030040b0814a080958900030c8032180000732fe88c0120802b4f0019f48054222844007605d0c00014058228000c0809b45000380805a0800e9b27ae9480348032ec000ea922f8011801972801d68e351c011a089117b0000c88016080020908003f50114250042080009708001a5034ae9002c0fee90004602d1bc003008000351f4514806814dc4c002403d32401d4560bf4006028627400a0b28a5c03840800469004e54801226d438003041cb98001208000b50800337085a4d002a0800565c1458080080260500034820848001e0807d390007bc80200765f400660800761007dc080881e0c30006e0800581005e4c848608498bf0000388004080038f0093c080420800d8d00dadc80480680c4008c7b217c0018579c7400240b02fc0012,
  0x80a931000240804808002c510197080060a64640048c6fb1c001208010a30fcd50816a066c5c04fe2ff4e000180801ecb00dab0804e438184002e0f4e78000c3085e0000210cfcc01fc357dd4000e08011ab4370988024081c5df0014008004080236b01a1488050c35b7800760804ed700ef94802a3134e800322fb004003a56514000800800cb93f94408094114ac8005408004639138308012080661d0004ec802608000ad0a66008004080009501ff3880a80806fbb0052088066083356500011480d82e599c00ea79d7a800440806f5300b630807264586c03f602ab00029e08061f100f17480b61bd4380048083fc6d0000e8807808022ed00f818801c08015f71e0d20802608004ff0434ec8016080570b005c5880780802e1f010d8880260800dd5015524804c0800dfd1ca39480426de390001237e9b4007414a4340046080101f0034688126,
  0x8a40ed00005080843113f8008e0802cff00063c8006080004708000c50a48810026889c04009ccdd5dc00420800c730db808800c4a5be0000c2f5498000a08009e300e2ec800e080b90300668880240809299004e508004024858006e0d2cd400c0080006b2ed36c813801b0dc0114081d7a100010c805a08003d10063e08022cd0c8c00b6b9deb0003008007730033d0802e2c35ec01888218c40456184d18004608003a10800449008c65001806885c00905f217c00ae0800b7b272dc0801a0800bc3062284802208027af0011e880303b56c800ae080cd15001df4804e058410002408009fd42dde8802a08001c132f1cc800c14ea64000c049a94003c08004b19f11dc819e08006cd00d3508038155b00000a08008592645c480080826f4b00037c806c38ad2400a80804bf70007fc801e084dd5b0001288024080366b01a110806c038e1801ae080368f005a0c801e,
  0x8009eb5b7a48805414445000724d9e2c000e08004c70217908010080d73f007ef0801e080a10f00054c801a0800c2f00592083f0080474d0020c080a00802659043e008170080049d03c6e0801c08053ef000f18805406024000128ed58c0050080059900f58c80d608043cf000ed08042080010d08002dd062f3500540800167079e0c802c0808f6900172480c008001cd27086c80fc06315400061324e800520800191080028102cb15000e6d9888001808002a10284088048080033b05e448803a0367ec0054d398e4001208003050217c880c0080020b00bf58802a080a805001bb4809e080013389f99880e80802987087cd8813e0803fe900375c801e0800355040710805acb01cc03ea080380500172883c60807705001eb4801408004b1077bdc80180800443042a848006080826f000f2880160806d3101f074807e0803335003db080501558f000160fcd14002c080010d674234801c14b68c0030080013d096bf4801408d7ac001e,
  0x800fe90192a8803c0809b2f00d890803608025cf000a4480bc0800a97002a748016080107b31d280806808009a3025eb081c60a8ba3700000c802a08363f10000908026080057700464c80169075a800600801ad50011588086085c20300004c80d608000971f1e2080240800e2f024b88806008000c508001e701a5690044037cf0000a08002810653ac801848dfbc01b00803b7b0559d4802605e3a00042084b4c70000748156abd3d00370080017f438c30802c28d2480010022e4800262e7ef4001008008dd004944803608008f5003f0081283750d0018477fd480006b13e04005c08024af0195dc80ee055c68014008018c70875a8800a08004cdc1be0480680c3814002405b09400289ac6ec008c080205f00340c81080801391002c0c800a0801e6d006b7080a80800e4b42978081080802209018b7080aa4df2940064080098f004dc4801e1d6f58001a0d47ec00360c57580010,
  0xabe108002a0825e49000314804608005576461e8806e080127900169c801884557c002a05a938003009c458013008d35cd00001881a0d6bb780010089fb510000a8800e04e8d4002a08000c108001cd1b5919002a08065fb00794c80ac081dab3000bdc8014084c841000404802e01d538003e0809c97002714802e6767700056079bd4004e034e9802fe024fe400aa0bd14800060800277052f54800a0800bf50069d880120800c611c914c80125b5630016a080229d04d03c80a8bfe154042608008bf3939a080ac0c25f800308a9d080026091d125000014802808281b70001a4800e0885dff0000708004161238001e08000f108001e70260c500241c61ac00500801565090b4480541095f4002206c168001e03f7ec00023c8d28007c0800c9d00c7e080cc04c9f8004808006830048d880505341b801c6080788500054c804a08005c900cab88058,
  0xd9f26400060803c1f007120803c080018d138e1880b47aaf800048087290002e0991e6d00000c805a795de000c008000950497a081220759a4001808018a70191e48036080045569338080a2091adcf00001480cc08060370290b481f208000e907da40802e0800a9700f7a4801e0806a4b0011e880320389540132100001d817760c44208eb7410000248050bb189c004008002dd065c0480148edb3c00a607ea9800509fa1a800885e7bf8002a0be5e4007814cf6400060ed978001e85623c005008009fd0035ec8046080195b153c608108080243d003e10800c0804f8700a63880243680d00014039d780072026564000408036e900eae480020800841129148804e0824a4011e118f8000d808054c500f4b0802008000c5080011928f2110030080018508003e502c1510054080121d0087b880900804f49018b3880700800617124b4882a6081cabd0001d480320fb6c80018,
  0x8cfff1000018807a705a1c00040792240030081cc4f000114806207b1880064080aa350012c080e00804efb00040085ee3aafcc001c1f6b8400545645ac0072083e05f000060802a0ffb7c00320807f8700cb48803c0802f7d0184708046080032902009481e0080044f022f74802c0800bcf110534802448a60c00160d66080038ab29680016080103d0272f48032080042d010748803006edf80048d288b80004080025702d060801408018f5012698801202dc7c00421224d000d8080a28b0002e0801c03d848007e07b8ac00600800115194064854608006d906d7a0810e08761ad00006c804a08001a57582f080040a10e8007e0801e1709123c805614a1c00024080047f013c18803c08026b300fa00804808003b900e41080600800e093045b080ea7f03fc0006b615900040074910003c033858006c08000610b1300803c045498000e,
  0x80089b01384080d20f2ec400640809f400320800c8900a33080ac0e05c8000608000bf02781c80180800d013d02e48092019ac800de080266f0027bc8006025ab0005402c78800520801e4900318c806e083e831000068819808012310063f8842c1d0ec00036080134500307c80be08004fd0051d880120333fc008a0801d7d13b1e08014019ca80028148cc80044080009703cc208036473fd4003a100001f08001510c9cc10054080275f0580f8801204bbac000c03f294002c9a255c001008013870153cc80320803aa500b6008088872a30006c080238f001368828408b87001c013dc10000e080070901207c80cc67690401d20792d801aac755c40080080d0330002a48040080165500404480f208002830a418080060eebc40040080a59d00020480267ed0b8002408000ad08006fb02b421000c080088300723880640c8280002a0eced40042,
  0x7d25c4003a3ff61800140803ed7016e208012080094901ad74803c022d4400120800ab53889a080700800493008ac0802c0a72e801a4080195100562082a620582c04748191cc006a0800b230189a8802a080041b0a0dac806e0c7768004e193e5c001001a40c001a08293630002a88018080a4ff0017d8802e08001a50749dc802a0805e2b005058801e02e52400060245d000d40326180004a413600006080005302f814802606dcd80022070824004808032f9000ad480ea2270a001d60800f5900126480400fff84001a080a649000740802a0800095135c04803a080024b0471d886240800e270a0d708066746d2400060897a8004a0804d2f028d2c802e4f37e800142f8840002a080082720786c8004cd4afc0026081b8bf0012f8805a08126ad00028c801e0d8e680046080d2a3000264801a0800199015a2880060e4a24004e,
  0x8e32b1000030800625fc5c002c0806d990056fc802a0596c800720a576400180800d1f027f5c8060d5599c002808008f5004a1c81645e34cc001e15469000fa08034d300b25c800e333be0000608000f104022c80040777fc003808003e50664cc80129557f800780807be9014ea880a0080013301342880561824bc004208009770ef8a880660801b55004afc809443dc940002080cd5b0009e0801e0818f5500045480960554c800640801e07054630818204e83c0088cedf6c015e83aa60006a07d67c00360862c2f00006083c8088fd6b00007080d001b3f0000c405078003c08002871dcee0809808298f3000d108058080011508001c9017b81002a0801979000cb480ce08004810ab6d080120a8b3c008208013450082f8800e3d8d4c004e08025f9000af0803615b414001c08236a700006c806002f004003c5a87cc00720ca2f0007a,
  0x513c400340812407000b1c8066215e98012038dd6800240825417000b10809c081856900130880140803d2100e05080460a71e8b00000c800808038ff0039dc800a14f5e00042384804002a57f558005c0801efd01a390802808001993099008008080028d0800355009f110034080008b0800161123919001a2b48040084045d6c016809255405d408017e9002dcc80480812605000114805a0802027000c908014103b3800544fd140009c080042d00b8a88004081b6d3001380802c1f91c8011808896800bc9d5580002a2ca9ec0034082b89d00018c801a04e2f0000a0800c9109dcec803655c0b0000808001191d4a0080600802e39000f4080161c929c0008b71f0c0046241728009006526800320800907c24664801c55995c008a0302b8001e080478701e4bc833606f900039008eee190000608038cdcb1000105e1df00180,
  0xc6115800247bbc7000a4080dca90008d8803a080011506273c800808018c101130c808e080014b08003cb033109016a08006ad0a767481900b7dec00b474f81400f60801b55003ba080f0080004f035d0080206755c000222f01b4007e080006708001c1104281002c080064d018928803a08014cb1982ac80e402907c00080700cc00240a0cf4008208001cf56df908086089128b00007c8006038488003a0800427846e0480da0805efd0005f0811817c460042808003cb026510801808002e39c0460803608d4fed00001c801208040a90045b08016028e840044080bd5f0066bc800407f01400c209487000ba5d33a400d210b218004024c2b800c8080094900bfd8802a08058270002bc800a5175c0003008028d500216080420baa74001208008bf0032e8804408000b308000bf2de0b1030c0715e800e4080038b0d9af08004080024123f59880300801297061878808033444800de,
  0x6f240004a43bc4c002a1bd8e8000a0824f89000fb48032020260002204ce5400860cd1f0001608010a5021534804a08039fb0037d080243f2578002a01e1dc0024047c9c002e0800f7f005a30803001f470002608016e50132048040c7e81c009208000b5036ec0804808000f1011090801008004550269108050080144d042370801603a2b4008411d1bc003e08acdb10000408040080092f0e2440800c0801f4b0083b8808008032ed000548806a08000bf020a84811c01bf14040809e6fd7000014835a2b4998003401a130001408000e307fb9880160800f0d10ebc48060be72440038080497301ee5c804c09aca40008080bee70006ec80100c05f4001205508000200800c9d0219408046026c7c001ac6a480007008015490300608030080009d41d840800e080138100e7dc807c080823300081c807e08002511dc490806008048e5000690800c,
  0x8035b7001004810608009231239a88078080122303859880743b4460004cc24df8001a5f38f4001e08407e9000488806c0800dab027b8080a00faec0002c0810fa3000418828c080044f223110802608006a1013cc480240d736c001008119cb0025d48024358194000e0801ec51298a880a811a338002a080cb17000c5c802ea359a801b208cbced00002c80a80cd96c02d6618148003408007c9343f508072080262701fee48018145f7400240800565003ec4801a08017a52ad0a080b240e3b4008405292c001808018df01b8ac80140858c4005e12cc60002c08006c504cfe88034080058f04d460801408006bb073b28800408024d703cbd08014080202d002a688096140594004c3251ac002418da94014a0a89a8004a1888fc018a121c800428084e9d10003b082f40d5ff8001008020ab06a1b880540802c2f001f80803808000d308002f90265d10028,
  0x805d5b001b9480164e6b10001208020b9024c84803c01c50c003c03690c00800803c5b002074800c0294dc0078080028306f11c801c24a944000c082118700012c802c080033d080059500614d0096080425500038080044f88b8001a0241fc0028081234026a08077e101686080020800dc70014bc807626f13001a4250d88013e039e040098653a2c0016093f3690000308008a79c0000422f9ccc001e08031db059e408006080085f40d3fc806a0a51e0005c01d438001e08adb8b00001c80420a5a58001801d70801c80426e80208087b58000202687c005a0800097060220803056c000009a560ba4000c080079f01823480740800d79409f0c800c04dc6c006a080010102ade08048066030006804bb80001e039e3c002408001339c7d54800462a1440018080046329271c809607e168052a,
  0x1f18800440801597049fc0801e080013703a5ac80040801a6901f97480c815a6cc00720805d47002078802a5341ac003c083558d0001cc800a05818800120809ff5001d94819e08008e10527b880fc3812d001860806e29016ee481980800b470038c481f408082610002a481180800e1d1f4c64801207e1f8000c0802f83002c40800c0800871017a78804a4003fc007c11192400300802fab003a5c803e081279f003f40805801f950001e08001070565a480a8080913d007c44800208007cd318080801e080051101223c80961ae9d8002a08006d901198c803c097de4008a036c680028080286108a40880da08006fb013b2c807808003e500391480160805e9f002b9880484b4c0800200806511000538801e08008cb004f6c815c0801e6d0044148408d617ec02ec0812b6b00144c809e875ff000b808000e9012e40801a6e538400162b1ca000062a6e6400066de4980056,
  0x82a6fb00007c800402451c001e06696000a407b84800125efe34001208068e1009130802208012411e31bc80200801f99000b5c80420800fbb006608800c080f0770029f0800601b6c4002408008bd6aaa44809608052430050b0804008109c900015082a2080ef2f0013fc824c0800ab50bc78c814e29464800440765d0012a9a356c005008023450306c4801c4412c40060126bf4004a08a7339000070803c0c3b080022b4450c000812dacc004e023f48000650e53400100840d870000b4809608018eb004290802c5bce6801da133b0400341f1274015c080085367245c830608344050000a880380806449001df88022094d94d00000c8008128fcc000c26e39c00780800e2f001c6c81ba100001108000953881b9013a7a1fc400f608050350153b880060387ac0028080143b00549c807208001cf25e6788068ae12c80016d23354002a,
  0x8189f500042480340800e590159fc818e0802c69097cc0830482474800385f50e8004c105030003c043b180008080d867000388804c080510b000f9080a20802ea50058d4805c16aec4010c04016400aa08000df080011502fdc900120803c430012bc8028077334001a41a800000a088ab1b0000cc80360875119000180803c9f8718006e1aee5c001014e6bc0038cc16cc009608075a10041f080b2cd557c000e08007e10029308030080010702ef90803c080009d01c868809008001fd01a63880300818ce30000f8801c0800b8d1496a0800c0a30c8009e08004455fe27c802810791c004e08024190505e087b624b16c004208005150e0250800e03224c002e0801e130077b8802008071950016a88070110f28003202c8dc00160819cc3001e48808c08006d904cb7080400802a8b0069308042080152509635480c60800611147ae080020806409014944802e0800ffb025800800e,
  0x5894b8019408002658660b081da04e3ac002408021fb0159ec804e080132d000bc884480800175db1d288002191e3c000a148890001e09522c007808043cf002d3c809ec59948002e082422d0001748018139f44004209206e50000188090b5ae680096080011508002a501106500188d773400320801c2701ac188058080016138119880681f64f8006a396e9400a40800f5323e24c801208012c12414388096236d44001c08001b700fe4c817c5abd740168080c6b3004f9c83ea40496800840947f9d00001080460800a1f004464801408026dd02c374806a10312800720800b570041f4809008b7703000024805a45ae90002c05bc28001c081827b000b40801208004eb0038648056087c0810000b08028115ce0002c070c4801f608001c900a4c48020080032909709c803c080063d003434801288ec8000a00807d630012c082fc0f3208000a0801777007f748038,
  0x8009490b4ed8852c08001a308c10080188f625000e6a6348c002a06c430010e0a2ea4004e02cac8005e0801e8902256c8038081120d001684803430fda4000802c1ec00045dfa74008c14216c003c01cb1400420800a3d2d2ed8805255512c000c0258fc001208368f9000348804806fb88012e0811395001bd48222c9a018005e08019fd00089480120801993049ab8804808004d5009af880084e41d80118080078b0024d88014072ad0002e08002871ddc6c802a08001bb0853e08066036714013403b9fc00a208013f33462e8807024c88800120801f4900612c802408015c101dc94800e0e87c0001608015d7087d14807e080029501b558800c213a80005a080a28b000354801eb8f950000608008ef001cbc800608024a10098b880424cc764003608030fb032718801808001c10b4c1881c4081180d002350802a0359cc00b2,
  0x87d50001e0801c270a494c80240808af50030e4801a0801ce1000b68801c9cfe400002434a0400300804339029a8c80365b1cf0000c0efa28005408020c3002230807e0e63e4009a08047cb026880803cae1908003c083f7cf00027080240809a9d001188805aba2db4012008001eb4885ec81a014ec6c01f062b76400080800d7917531c80a8084d27f00008c80180bc03c00be08028d900457881080822a1b0013c88336080201b001914806e0800d3d007df0805808007cd035fa0805a08010b10287ac80140801d8700344c800c08006235c5f94804e92fd700006080300d00505c8090083afb5000214800a080035f28a310803208005cf3eb414801804528c00963aa0b00058080c56b000d20802c080011900e2e880a604430400b62861b000280808ce9006480803e080086932744c8036081e7af001418800c08004cf5ead8080640c83e8009008b775700001880f6118dac00aa,
  0x80049306e2b0803c0803ba5000558805c081920100064080de378664013e0800e3514d818863608098e3007c2480700801e710054fc81020800373007788805c080025104b400809c1d5b0800169151a4000e0800755009280800408024670015a8801a5ae4a400060800a9700f208801c0800e2747be0080fc0800107050b68802a2f77ec0002025730002e080af4f002094803c080008303e094802a831d380030086ad8000e03b474002e066d50001e08002c51b2c7c80020902f0003a7215b400120803cc7005a48800605235c006e056d700058080009d08001b71487410102080332b0116ac806e20c42000164af5d4005ad13b80002a10000434f85c481020801a6b00235880560657640016080282101e2d08258080014b1685a0814408002bd006fa8846405ec3000900fc5b000300800061080011b030d9100185c64e0007c0800119075d68801e340554001e,
  0x80020900b5308084146d08000401d0a001b20291ac000a08000e301e048807a4995340190083fa7300039c80e008058f9015f3480640810033002574819a080cc230013b8801608002657a9e148054020964000e092d98002808c178003e0802e3300067c803a08003a90104b8800e0801f0f04e52c8046080fe2f000e4080087f6570005a096b5d10000148018083ce4d00019c800a08010250129d8804403293000f608473c011a080756b00037082260802afb01854c85a81c297c000c080067900517c80220800c6d2594e88018080172727a698801e0806901002694802a08001a3434388805a0802db3004ca480180810f370005048026070948001c033270000803d12000343d06f8009008081df00022880384554980018754fd8001250776c00160811351003be88078080ba5f002bc8802c080166f09e6e080220801ab9000fe4805c08010794d116480280a31f40072,
  0x11a230000a08030a300063c8074198034005a39d46000ac08019b502812881aa0811b6300015c83360800035059e9882dc0801591025f50804402325800341d1720002a01cb0c001a08011e7007fa8801e7b84dc003601f150003075f070001e8f1c8c0012080028316de10803a7e3804002c08011150043b4803009f63030000148022148e00000e1b813401780808d23000d14804a0804cf1008ea0809a03426c02360817929000ac081ae08001510764ac8306080021d0800283014689002053c9c8006c3ae2c0004216ed3400a607e930003008002e305be90802a08000a744df9c801a040cb8000c258790001218a574000a08db5d7000078802a05907c0078cce5ec00120830b17000690825a038e1c012a080037104b16881f8080010f08001cd023f59001e080010116e7148092b838280036080013d08002690127f500240801445001054802a,
  0xa137f300001082520814f8f000b3c802a0816e05001478810c08005810bebc0801a08003cb15271c806c0371e400108ccfc40038080145908d434803a0800e570027f0801e04023c007e259488004208095bd00351c804201d01000680800cb900526080c41dba280018080004312d9688026210f04033a080009d08000c70ee699016e080323500c9b4809c0800665003ffc802a080028d1356c08026b3ef84001202bf100010325dd00080080f0a3001390804c0ce53802520801ab1001b0c8150080072700252c804a08cb323000040800c0817387002458800a080011505781c804408b94b90000448010080d50b0015fc800e08011f5030eb080e4081867900156880180801c1311c6a8801815d658001e166b1c002a081f8490011f8801c30126000027954dc006608036bb005830808a082a3c100026c80640231cc003e08044c9003f58809c0702800072080021dd51e1c805a07e4d8000c,
  0x28974002a08077810003908002093ba400242c8f6c005e18fe280024b5fa400014080bae30003e880dc08018c10c6de0803c0800283008778802608003050099dc80040800b5d01fe0c807a08008cb0075a0809c080189d003c28802a08002a10906c4800a08285ad00030080aa080023304bb0c8048543d940018021b140034080ebd5000654801408072250095ec816c15567c02060811b1300164882a60801c2700ab7c826e08018b3006f30800608002f901074c801a080010702d170801e08001cf011fd48004c81cb4002a05e3f800120300b4005a0809851000ae080720809401003fcc80420800d3f670c98804208055e700b10c8018223a04005005782c003c08034f10076948022082c23d000af8806205ff3c002a028e70002e080259d00951c80480800c9d0d0d7c800808b284100002c807833199c000408007db003d8c802008030d7000914809001bb2400f45d27540002,
  0x3a8fc013208003f539efb88354080262901cb30802a2594ac015cbffed4030002eaf400aa2cde90000c2492780010080031312b898805a08029e90745448032519d40000c01e2f800720800fd305c55480068428580036121c1c00600845f53000104806c612ab40028080014b2e95e4803c080008b08e19480681364fc003008966f50000648016b72fd0003e0339a4002808024c500504c802673a788007808d188b00003880660639f400060800a670488508018118580004c08075d100214880620801ab9002fd4819c080005308000654639bd000e080f96d0002b0806c080595d0002d8803c0805b3d009e8080a6080a3db000c3c808603660800160800c0b002de48014080766300056c801e09c64d50000088054080365300bab0804848fda0007003fa8000381ddf1003e20bd83402a6080004f080023b203a01002a2a8b5c0078082a041000054806c,
  0x2bb60005a08fe2f100003c817c460ba402dc0802429000b3c800608001610800259012ef1000a0effac008406ce1c00300801c4508bd64800208074ab000410800c08003a1b6838880660301ac004c080dc9d003354803c083c3d300003c801206d78800426a6fec008056386401900815f3d00048c8012373890001ebc6b1400f00804531028b5481b808010bb0027c4804e055298000408045530136e0804e08006790113dc804a0800d3f06319085820804f2d00f02c800617f7a0005e08001af02861480120800b29032f40801a080055d4ea22c809c0243f400222648100020080009505f4b080289cea0000080803551005b1080220458c400a208035e7006d6880300802851000588806e02cb1c001208005d100a988800a0d20b4001808165b3000204800e08163c900060880348909400032689e6c003403444c000608cabd30000188060085ae8f0001088096,
  0xd3260004a08013ed06a22c809a08b15110000188152709e6400c017f344003a0198c00026080c7f90025f4805e1cb0a80030246be8002a0800313011fac8048080d15d0057b4804e878e98012e0af04c006c5018cc00600e92e4001e08109630001d8801608036bb05b7348066c5e530002029515000be0c3cfc014608084cd00084880120807ead013ad4839a0802221042810821008163f7000150803c083dc2b000048800c7801e000aa06ff7c003438000036a7b34c006032628000e6374ec00c008004932e975c803a0813d9b001368801e0802ba50019d4804e0800053285ff08098034600012a050a3c002c0800fbb00da54802408003f100a7bc80520800fd11a3c8880060800ad9005b14802c3d84dc000a08005170074d0803853158000c001b800030ab062bc010a08001d316649880600809f3b007e6880b81e81180024,
  0x80358d0050cc80ac080210d000b7c801e056388008c081192300014080160807e6b0003cc80120806c2b00d89080182e83c0002607066c00d2133e7000240801a23007f88808e0e1654003608001f30800233007e01001a08000ad02c68c80041bf8f400120819a270004e0800c0801bd904072880380801835007058805e0800067054ec485a6080048b0640508062080b05300298480540800e090050e4800a3cf1b0002608236d500053c801e08106550049e8803c216470002a1e05ec004e080146f0019a0803c08002650288988030080030500a1f8805208005f303f2648098058eac000a08062170247e0800c08044ad005aa8800e5324cc00e208074e70003a8805408019810312c08032086e5bb0000a4800608008bf0072d0803a080069d002e448006080055dc840308122631c24006008016d302e22c8114081d1c04a808340e70002c4801208000b3ab67b080481ed9e000300801cb5000b40807a9af01c0016,
  0x843e370003c080140827c0d0002f8801e2906e4003c02a044002a0339d0000c08067510003b88030080076167d4b8800616a2ac00a24a675800cc08000e9040c70807c08094970004c880747a3ab00130080163926b0508054ad2f68001e0800cb541dabc80260888fb7000140806605b0fc03280266c4013e080074f015f4881b208008f9824b3480340a9a34001a0802dd304490880460803623010b6c807211b518000839adf8002e080035b00ce64809808000b308000b54db87d001208179050005d8802808007b500439880ce08f894000408000c1080018517076d003831fa5c0046080011b1e99a880aa1e62cc00240faf3c00720800a394374088102024c74004c3ae08400a2102e580158080c2a7008518854601ac440040d3b39c000e0253d0001c0804c210057a88030081b953001878800c7ae0e0008a08006bb10500c802a0800b23019a288026,
  0x94588004c080094d1ed3e080b4080031d50c9b8802a081f5550005948030023d0c005c0803bad00e3d4802a080091d003ec8805e02b3d4004a0d37d8004608058c700039c803e3df7e001660631d403b4034a1c0410080024b080032b00e985003608005db080063d0044e1002821f2d0004e086853f00006c80140c5654001072a014002c0803b710004b4803c080195b00edd4801e07d620004207c154001e044c60001694b54c00021082b000a68b4e2c000208017e90064a080040800c5b1eea48800e080089f01210c80360804b3b034130803c080cc9b000178801c5cac6000cc08004fd06472880fe0805c6f003ddc8010080240b00ae548038c7de0400c0080277301d20c810e08010730324a080e208007eb19220484aa08105f100010881ce08002b3017e14801208022a3003528801208011e7087384804e7df5f8002007c718001e0815e990000dc80180802bfd00dd0c802e,
  0x8000ad01ee18808436cfb0001003d3b00032082a4f10002bc80de080092f00211081c81e6ac00444cbbbc8030a041c4c00540800529038fdc800c0937bc300000c809008032ad0072fc801a1218b0000a28fcd4001e0801343004a408032081250500011c80186e02ac005e08042e300081080020871b4f0000c4801008001075461a4805c0803b89006d1c80242385ec000a080178010804dc280008224318001c1a6be0005a46e75c00060807b55018d208014354db800b208000f13cbf94816a086b87b00004080401a8a4002f40802803000eb8801208002bd01ca1c802022d83403000846f3300010c80600801843009be4805433c17c00f6080239501012080ae04802c0048080085d03a924805e42fb28003c0800f533a9b0080484e093000320a03340004080029308006cd00a2b500140ee7a40006080020b04349080340800445010fc88098,
  0x4e3af800f80aead802560802dc700408c80fe073b20002808008db035c7080020bf6deb000004803a0800049030a68812e27a264001cc5e6d40050135c5c0012b79d00000c080c09100036880eeb57034003030e7fc009c080296500dd1c8014081b90d00100c803c0800083080008914068d00581870d40012c7b00000a480be8800d80587c8005ab92d14000a080014b080017b0f474100300800a61110fa0805a6b69c4044c02ea74027c0801813000db480220800851009f48802408007558ed2b0804447441800160813ba900062480321e7048001c08003d1005340803006fae00072067434000804957c00460624600012080201d01a784802a66ee38000608f334009067845c003008040b700b87480200803ff100059c802e080002915f6c0806829ac1000345c6bf8001e06ec640062080a5d90008d88078,
  0x8e35c001249dd60000808b8d1b0000708010768ed0001808041f300570081c814859001640844d85000488803a515db4024e166d3801080824de10002d8800a08000c5037fbc807e08006fb0e0bf8800208000e50268f48028080016708002c50219e50014090c2c000408001bb008ed48018080526d00264c80560801e0100c028801e0800cb3042c64806c0805e750009d48082082515d00030081e6080102b044f94812e080004908000610389c904060f6414001808011f52ff574805a0802089020298804a03ba5c001e91b848001025e168006205677c001e169eb8006408001bb051cf080600801a110027908024032748004a080931100bd8c80d20805a010005b0803c080086900ae9880a0224ad800060812c2f003204800e080f93b0005308034173928002c40dff000040800f072574a8801408052ff0006a0802a0809c9d00044c80181a9ac40024080710500a7e4803c5a19b40412,
  0x6881c008208000c70dbd80808c0811ff90005788148080009704432880a4080109d045b90801c0800445033c488120080a12900376880203d3628008a4edd44002202d18000d21ca5bc01742f003401b80805293012c7c80b808005d10042b4826608003f507ffe88006080093512ed4c80240808df500473c801c1d9a3c000c25b57c00560800e75086b78804e08012af003d1c8066080052f46ab90801c28027800180801139003af880aa024244001e1b549801c805cf180064080057702fdc0808608028df0044bc802808008a501599c805a08002cf08003d700e25100380801979001240825224ce9c02ce08039a104e480805a0806da5000294801208006a19ad658803608006cd34728c800c03822c002408013ed008bec806696b5b000140800a1303db98806608002b3007a748006080007f08000a3070a310004153738005608007bb0334b4802a0801c33050b88837808018df12f278809a08003f101ad548030,
  0x6d1ff80018080009708000c70241b9002a0815e4500071c803a068dc0000c08053ff0093a8805a0800f4d30e9f480120801da500edf0805464d418001e081d56700008480604e7614001e056010001408084e3000218800ad4d81c00b432a264005c08017b30193848082dbc630005a087dd6500003c801208a6ae300001880c008002bd093eb88384080019908002b3045c91038407fb4800f808008dd002018801605184c00260800101080028702794100049e80980014080159715ce9080d25a55ac01f608088000080804b650024b0800c0818f9d000fe8802415dab0005a083c5c001e08c6e00016087d00b0000248044080aa3b000244801608020290fa2c0802a080142f02bc5c80123fdff8003c0477f00008510a40008e08008ef0332dc8038021c94000a08000fb0329a0805c05a66801fe0800e273781c480162328c00020053f8000582421300026,
  0x34cf2400540813b8f002014805402842c00160938a0005a080013701cd7c803c08230810000b4805008024c500161c80a019bc0c00080802113001afc8040215e74008c4250840190a4139c03fc05b0bc03cc2e478400600800ddb00df5c8008021ac4000a130ea8002408328d500015080140abbd800180806cf5015758803608007db00d36c80520800d6929bed8803604a94c007a02ef18001c0807d09005310806e083cebd00005c8034080006505f76c8002076e98000c01dd500022080086968405480320800649014318803c091536d00001080ea2952a400120802a65012ae88112080007102520c8032025150008808002d700a8c084760826a8f00030483b47464f4000a08080f5000258803c28000039920a0804e08057d103171c803c080018d080094300afbd001a03cff800960bbe740004d34e8c000e0804111002408802a01e034001e,
  0x8003c708009a90041f50230080025f080028104c3dd00480800e75075964801c08001b1080025105369502cc08006530252f480522a8a0000620801f0d07bf7480340800d2101c764803008009254bd3bc82f40801bd112705c803810249400220199c800141144300028875ca0006e08712fd00013c80d003417c003c0352d400921abf2800160428c4006208af8d7000038800c08006f74f024080480803a6702a07080a80843f8d000460800408004cd01b4f880420801e3d0ec8ec8050080009d4008bc81fe052cd80658080065b16df5880420274d4004402ed8400160800337cbee90801e09351c001208647dd0002108042080950900fc2480266b01e00066080133702f26c802208008f9001fb0800c080005308007bb04cf69003045d128001eb860d4007e0803ff10099608014080232f082e58804678d7c4002c037454002e096dbab0000188086080614000a09ad99b00001880380c64780006,
  0x65d1800ba0801db7002c4c8014080014b038edc809a080c1cd002b38806e08003550057f4803608044230003b080661cc85c001804777c000a08011a1000f60809208007ed07f9548052021cd8013e0398dc0062ac2b38000608809ed00002c827082f28c034c026ff4004208ae94100003080240800b47026268803c080020906f0f080c8080698900508081440801345044de88034080016703a2f080303567f00084080affd0047b880504972580004080038f005b80801408055630017a8800401bbd00086031c24004208c77e30000408042080642b000c7c80282a693c0026077b60000a08032170142a4846a0822ecd000ad881ce02b364002202308800243b6f1000260824dcd000fec805808000fb02b764808a080025f2afd8080020a8a840004c194ac00421459b000867df954007e080d0cd001298805e14937c0038080754d00062c80ac,
  0xf8a9000269af27c000a08025010258f08054080013708c0e8803262ad8400420800185d23020801e0821fe90009c480343dfb5400206838c400dc0801091003fe48008119bdc000a019b600078021db000300b739000a205406c0566076d8000226c020400242b71b401646bdcbc016006939c0012b273e800681ae0d800121271d4005a08002691998a0807e08106910002d481083885ac004e1adf3800280250f8001e08002833bdc2480680802eeb0004f48006c82030000a024b1c00300800047080082903345d401a06d4d80040233bc8004808010a3000e8880c8421be802da0801ec5000744826a080020b5b71c0802c1dcfd800104da798009608010790021cc802c080011902dfa4800ccceac4005e0639f000d80803079001140809c080007f08003a10cab49017c0899e090000508004,
  0x1eda4006008000e95ee56480380800a3901111c800463e544009c02e074018e08026ad00fba88166080102b01566c82fa2156e801aa080551b002c94823c080f89f002d148048080c34f0003ec801c0800607004bb4800c14cf4c00383dc684000c0fe54c00b214a7b00074080023322e0b880100288480012989dfc00c8080775f01493c800a0d93e000680800713287690802a02e5c401a2324ac800380800a610023d880404da618002403834000de080114701101c802611327800fa295d34004208036bb00d740809202b80400cc080092b004b94858c340ee400124b45480020cec398003602a964001e0674e00004219f78000608000e5080044f01a575002a084ff4b000258800e080059501847c803c0805d95009a5480600344cc001641acd80006080357b00c3248006358da00096d136dc0012,
  0x3c78dc005a0800337006b808028080112d00a5f081d6082bfc100006481ae281b0801709e796800a60802fed0767ac813e0822b8f000180800c080710500067880cc0800dbd053f108002080018507d834806c2d842c0036b04f58000a0800e5d007e6c80322ecc700042084d72b00032c813608006d305b020803608183b3000594800601fd5800322741b40072080022d0096e0802808003b30353d080140800737be9e5880a00b23f8002008019150015e8803629ee2c002e071be0021c08003fb47a2888062b490ac0070080023381d2848362081e33b000500819e01d0b4008a080d51f00013080341a9688000e080103d08da3c8048d6487c005808858dd00008480360801367029880800808395000780804a45011f8080b4021fe8001e08ba181000014801808002958a48a4803633cdc0004008044f9000e4080380800709047f50800434c878000608043af000e348054,
  0x80004908000ef0561010048416130002a061fec0098080079f002fb482b8087afbf00008c82d0464eac00d2033388001c0802a65004200803208016252c137480108efdc4001e08001a5008940802608023090029e480dc319b3c00060800823009db080381252400072080bdd100028c81b0080046905ef9c80661a6ef0000c06d748004c082791f000f00800e088b43500002c800a049cb000600803c0d00177080840802e1f02074882ee634e3c008062cec400b2080ca7f0006d880ba080041b21f56481c8242a0c002a080a37b00261081aa08105a10014f480de0857a0002a0a3624b00000c80082821ac001e01e14000180852e850001708004584dd800b408196f30008a0800e080619100cadc80060801105006178800605d75400780868a7700003480540809e3b001984802a0d0c00006c70734800724a68c401060bc56800da0c919c00a8,
  0x80868700453880ac0248d00024080021d28cab881f408001750415c0816c08027e30006a880260801eef00355c808a1e7e880070a8202801100804879000458801292d9ac00160830f9500013880060810ca90027cc801e9fec100002080035b010a54801213c7c80040081412f000378808a08000bfc8fdfc803e08009a307e90881ce0804b1300c0ac81300800e8700ddc4815e167c80009caadad8001208019a91230c48070081ac6900017480a8080069d2801ac8050080003d0563fc81481db8fc0032080a9a300992081f8085c16d00007080e203924c00120459d800cc3a56f0003c0800b6f055a5880840802b970c26708038080002f064000828e0806f7d00093480ee080c8db0005888024081296100054080aa0baa94000c0226b400042403b4000e0802d710772708010080151f001230802408337970003488026873c74008208008bf00328880020801709007724802808001eb015d748012,
  0xdcbc0002c08027370069f8800a0200ac000c0a493400200802e9301b21480340803c4007e08043bd002418801e05de1c0008ac33940018087b21d0000ac802e08034f10009c0805688229c001c080099b1d8e0c808a082a9eb000078806c08002cf005f70803c0803b7b009168804a080006108007c9024b3d001e4fad280016080074f011f0480308a6d7400b408cfe710000548012081ae9d001b30802c025988001c0800293015d8080301c4b2000aa08000470f2d8c81b608000e5080043f04d6e100c0081e239000460805e08001330599f4808003d804004e0801f910436488142080040900816c8006080d5fb000138800c026ca0001208586c002c0801e710c5cb4813e027cb800ac08008a5538410800c07d0e8006c0803b2304c320815008186cb0003008336259d4c0020080095500333480240278d400180803ba705cda4802a080a0210013e8803046e1b8000a08012cd069ffc8026,
  0xa84cc000a0864225000048801a0800943c781848034030bf400b6080183702c5a080060ddcd400e80800b3f56c31c80ba08cac67000090801a0ebe140064080042700fa7480080800c0b02257c8016cac8180008080020904419880060807d3300377c8052080025f00c648801805d798000e0800551133f04805a0801a2d034c78880404669000580face0003208010b1000e6c804c06b6dc002608000e30a8b98801008004a3018e88800c4529a0002605a4e400420802c5701bf508028034680002408001eb08005b30081d900363077ac0032080baf1000238808852dd4800500800a49008a98804e0801e8f130c3c80220808aa300ae488012265e6c00480806ff100066c8080080032905945c80ae08008cb03279883c60806be1014d348034080003b08000ef302cad03e008d2e6b00007c804697393800080212a80082080b6330004d480a808152030000b4800e661af8001c0409b00048,
  0xf5f2c00540651140004080120d02b4ac807419171c005e3fd2000014080abf1008f68805816e8880012087a3bf00005480960802d3b000918800616b3e4001e08000e50ccc30801408000c501610880400803a67001788802c094e433000010803cc3b848000a1ba2540008271744002a02d56000280878d6f000030801208010515646cc80720ce8f8004e09d1dc0030080009d161cdc800277162800126fcd5400040800283a5fd2c8050080d709004fb48046724a10001808003df009b40805401b25800140801b3b00139080481cbc2000a0081762f000de0804e5cc604002a7080300054106758000c36aa10005c080850900108880b208000b505ab048054080019900f624806008007cf003cb48036d41a80001404ed78005e088352b0000fc864208fe080098080244d04040880fa08008cbb3a7bc80120d7eb0004a,
  0x822963000e8480b245876001e203902c01ba08004e100640880c208001b1018e9c81bc1af1dc005808028bd00b1e4802a1d2ea80006080199900168c802009ed0400660800445008170806a0374ac0054080f5db0010ec80b608004ff0045988018080049d007658800a0808fab00554480020d2e60001c0822e13000a38801408000bf149d4080340502f80020081e9ef0001788046081d279001a4c811a0ee9c80042080a10500279c81d0083d5c00cc080b82b007e4c81cc080357100053480c8712b5c00180c733c00e40a481c005208c2fcb000018801208c311b00003c800c19146c002a8fc718001e080094003608001c108001df0301210036081807300009c8048080134909420c8036080529d008dd8800c115620002a080082924708c803e080ff2b001a3080c6080038f21b924804c08016bd04443c821808c8dc00040800805009d5c861a080015d3f0340800408275d10007988032,
  0x46c3c004e08035bf00afa0802a1caf4400961582600010b3058000207978400012420f34004c6fe874001e01f3f800181d4468002a22bdd4008408009f75f22cc804439dd5c0034034f8c000c4c78140030921fb400605bba74002c0801c4b00196c8258080119b000fd482400804963000c4c8016080b0410001e08068080045d00e7b081320809deb0001cc8016080094d002b808084080016f0a90c88044a8f1f0011a0819b35001ea482f83e244c00080801a6900311c800c08005c91ae35480760425580006023a24005427b07c003c08000ad02c07c80560813427001e2080240dfcd8006a0802737001644804808027c100093c8006034c68003c02a810000208020e7017df48028b32b6c000e080424300a4c08004080043f4acda880960c612c00360800c5f01f560801208000c1021624800c03bdb40230,
  0x70d454001408002a50f381480342e8f0c001808b894b000024800e080094901e1c0803c0df7d8002e01e75c005a74c5f80348072eb802dc247110003e108dcc001e0800dc700995880e4076b10000a399b94000e080ad3f0001c0807e61867c001e080587301899880340800409003ae0803891d59000060f1ce400060801e3d005c08803002e318006a08006a301260c80f0ce94cc008a0800a3d02613080080384a000c06eec60004808029ab00079080180c2120002a4a81d400a80535b400660800a31180d30800408006f113ff9880320820c450004b4800a0288f0004224138c000e0196d00004052f3800ceb0434c00900801253000f5c838808002d7096da4801a08001e7008bb8800a0800f535a252c802013fc7c00f00825e190010548136095ad8020c080160f024550802801e4800062,
  0x37fa400180801d7b005ed48006051918007408009eb00b300804c0800cb3001c9880721271dc00380800bc300620c804007a61c004a151a000010ce35e00092080079f0539e4809608021d70052d0811802fb20000e88900c000608003fb080074b00507900300803d2d00078880340375f0005402071800120818f6d00168c8006075708001e080489b005a54802409d5fc00f86cdc04001c0805639001194807808008cb048ef483200803dc1047e3c840e08000d32d1d208010080063d010f80801e08001c9037554800806bcfc00ac07688400420bf2980030080119b001b78800e01addc0106080224b0052b080143acb0800125c9d7c01140800d5511a9bc805e0806f17013f2080380800907032510805e08f0f400200351040064032964004e08005292c8f508012177924000208010a50cc638802403982000100897c00012,
  0x6ec5000064080c2bd001398801e080f01d000bc480020804e170012b88090037aa80082608b5c01ee0807aed01313880060819f4009a0801a21003eb88074080010705d0d0800a080f6eb001adc802a0804c07018ee8800e081187f000af4801c0a14c7300000c807a32a9e002e00800d1f3c0960803e0800b1b1176a481963a984801400c72e8000a0807dfb00a3bc803e08003350f39f8802a3395cc005257c63000380bc0c0009601f004001208016af001750801008001850ddf7080360201e4002a0802f51091410804e17e59c000c080124710d484802a080b08d002cb8804e081254b00012c800808097d9001dd48028080e05300138c81c8035514000e04cfa000540806c9b000e988172080068300267c8014081136500039482f4080558500c05c83de08172f1000218802a01f61c00221bcff00072136ee4000608112b100018080607ec0c0004808000ad05c8b08006,
  0x800b8d08188080fc11598801ce88360c009ab2a5c8002c0800943041f208232080d58b00510c8026080058f031f30805a11f7a4003a0802c5701501880c2176bfc003602c098002e404184009603981000300e0bb000200800de7006d70804c08007e1002d78808c0625c001a2bb40c400b4029d6c02cc08000e902b1d480d6080023b009bd0803e082661b0000dc801806f044006a080d0a300069080260801079002494808e080a0b70084a880f0080043f03ce88820a03978c001a2271400040175a400038097d50002408003c789658880240805c6f000640801c08014e71f7a78801a0f1114008802261400960325c8014c1d0e00039a080368f00050481bc051d44001a0f35e0000a08002d700bb5c802c081523b000d4c80160801b410017e880622471d40024080151f010f0c804201bd28008266984c007a,
  0x8059f50066dc80300808acb000d6480060314d8001601ad240072085043100037880180809c3500ae18807e085404008608025cf0510a080f0104cc002e8080016704f99081500800fa70927b0800a3c825c002c01cd9c00280301a4002008ca51300001c801e0fa678001c9ca920000c0803991003a68803c355a10003895d9e0001c0800493378fd880720a6b84000c86cc7c0050080377f00e284802e080022d17985080ae3293f4009c45647402701e1ecc018e0800727009c20806608002b33d4a4c80240912ecd00001480220800443004cf8818c0808e1f000c308096080863901098c811a08002f90345f0821c08055a90002b880020801c2b0f5bb480280808c3b0012e480140802ce9000f94803013a7ac015a0808425000978800c3d2750000208133c3000ddc802e02e5f0005008001cf01acb080045da5a8003808000ef01b9e8805ac940e400a2,
  0x18d200003e0800da33546d4806cc96cdc0022091d3bf000018800c08002f500b5b0804a0815f350002b4804608061130088b0805c0805093000e38808a08005a7013b4c813208000d3080015106710100040800af104d26880ba08008270806dc8080040d0c022e8a072802ee08343f900006480f40800b110086ac801a2a11b0001616464c00b608032b7000538800a080112d174c0c80300801669001bcc801e080b4170004988014080010708003370322c1002e0800e57011ba4805606f95800ba0be03c000a08015c100a7d0800e240ebc007c081228f000174805a1edf08005046c798014a08297e50001248046080137b0ee338802a9244740210093894002008011810105048018080285b000614800a080005308000610eee91002408b3edb000078808c08059170271f082520f0db403640d449c001e27817800260803d970006f480a0080023b00837c80200c522db000004802808143c90002ac8044098bcef0000148018,
  0x800241080051700ed3101740800af3003e28847a08006a310b93c819a446cc00028079710006e0e9e840016080384700d458806208035dd00d9dc800a08001c108001eb00dbf1000c08003d1003b88801e1a91cc00e0139e74003c082afb300014c800602ec48004601f914003604d700001a1aea8c0016080022d1b402080080c9ef00018040520009c10ac48000c3044f0004845ae8000060808a4f001e8c805a0800025304940809601bea400227935f00074d329f8000a08000df5fe68c801408007730acae480dc26b3bc003608030bf0391c8804a03ced4001e670198008408021f100505080be862cd409120815adf000db0803c0801733000e58800c0c6f000038080042d271e10803009360a9000010800608009d90031e4801208000471280008006899f6c00100b6e8c003808003a1009664800a0c5a30005cb7c478004c,
  0x7818c001e08004b100ce1085ba080294701d4148112813588002a08a786100003c80363f88c8000e080130d0016f4806003898400220e0058000c08000e3025440805a08001330112ec819e080003b0417f08144a262b8001808196bb0001c8804e080673100e6dc805c0262040016080007f08a8888030178578001a08000a3865814803c0802b6d00da1480180802c77000f4c801e06aba000100800595061680804a080be0900013c801208000c70800139020e190064080007108001d3121b01022a080315d020b0482b008018d100234c818808002d708003770086fd00464a1bd0001a206b24003c0818467001324803cc46ea4001802e65400d60800611032850800c0800c770820c880aa08122f9002d8c81b0080bfb90002cc801e0802c090009f8803a08005fb52704c805a24d380002c159fe8002e0801525001cd480da0835f05000178801604f164002a08095ad002898803c08001250784e08066080013708004c701ca650042,
  0xa5dc4000d001f2600020080179b0cc4a0801808059e30008b08004a597380042080a2af001f14803e039b9800640803e570005a080780805b19015bd0808c080c81100057880340800151181d10805c0800d690069f880d888d94800826b225400a408000ef08002f9010715003a2897e8001e1666a4006c0806b570005dc823011e05400483b0504049201a020002492abc80006bf036c002e08001c9b03f10802c0353f80046080300d0022bc80cc080011b0187bc800c0801f910b05a4800c0821d8d0000e4803c080b40d00041480060801537293040805a0ac6bc000c0800a9f09926480480800517203304806e8c5be800106d47a8001e01bb04008428259400020351a0004c177dc80078080017f080035b009f79000608f4fc00a402d47c001008000490380dc80260802e7f0046a8801c34c1a00030080139d000e40804a2abb640010,
  0x7a1090001e093d49100000c80420800fa300cb70800c6d20d80024081300f0006308006c4b1ec007808005cf08006470037d5002408006d9007b0c802601e080002408228bb0000888466961194005a325fc8000e148c7c00280800af30030e4803808000530dfb4c800a87ecb8006c080476f0356d0804a19bfac015a03391802d60b6304000e08033730045a0804808085a90007d0805a08002a1030a0c801e0800c11001ea0801808000df015b908040146d300042080d51f0016a4804408017b30694948058080076d05123480541064c400440800151080021d00ae050030641b6c00301f1b54002a0800455171dd08028080038b00ae60806c44143800960d5b7c002008029e3015694801c045594010e08081b3000a08802008008ad0021e8805a12f55c002808002f92613e48152ac8fe000e8080006d08000c10368d103d40802fdb0333388034047d000012080142100e40c800e,
  0x800283c65e5c80180801247003d44805c5fb7cc023801e0cc01b0b3061c027e83a380007008005e70055e0800803d0d0005208004bd03a6a4800808c632b000044801008001670130bc80aa1b9268002294a634001401acbc005a168cc800ca0a85dc020c4604bc007e08255f5000160804205cc24001608148c3000210803e080014b5d5b54804c0800083080015d488dfd002a08112eb000138804e041b2c00326e8b38001c084340300027080380814dcd000520800443ba680072125eec004e0800a21001f6880de0800907012ef48002528878001875a028002a01e154005208006f1003330845e100033b006284810811c1740270075bbc000c080048b461a04800a08004270073c880024543c4002e1beb98003e19297c003a0802d4d023fb8807e0811baf00126c803c0804307015924803c0801b2300939c806e0800557002c808028,
  0x339b1c0014082d4b70001c4801c8278ec002a0825105000108809e08030710838e480280837f0d00039c803c23973c00620800443041ff080ead1bb34012c12935c00ba08020b100ff5081a8021f600056034ea4005e0800ab5001b4880a895ec0804a681f884009c3b3204001008dc5ef000024803608035990083e880180807a150096a88030080546b000ca88008035218004c208fe00042080019982f08c800c08002934e25bc809e0800175031f8880660805aa901051c80a6b63010002cbbebc8006a080175d2870f4800c17e56c018e2d4030018c0800d850029f8804c08002390097e080620841d3100020c80a2080a3af0003e88058025218002a0800455005f648018a981ec005a0800c5f3a2450801208002e30344dc807eb0cfd0001a04ad8c001208011a50229b88034080102517ed70801e080039704197c801e8c9d180018030d98005a,
  0x81d20300013c8084080055d00453480601915f4003608008e90167f0801208016bd01bc8c8012080f13d003958801804aa68008a08000ef13463c80120800ffd001540801805f590005e0d439400384566bc000a0800337004e308008080018d0cdf4080d808000fb7af6b080160804fbb00b2d481d408020e3000abc800c08004cd003ad4803e0b14a9b00000880c001b51802c4080004f13e3a08012071f0c000c01bff4008a08000130c58f0805202034c003c1c674c002608059e90037288004080cae5000420802408567d3000078802603bc8c01ba080003508000c521a549009608096d10013ec803c17c1cc01ee08457910004a880281f03080026080df330003448016100002908000df11967100a459bb88006a1734cc00e608b88803dc0800e2700fbd08032938044008e0410100026080194901abf4801088875c0048081984001408a32f70000dc803c40f36c0004,
  0x4a489c0048b1817c003c4394b4002ab8e370007008000e31c7c7082720821a7900143c803a080071f944118803208803470000ac80bed0771804582f1f980004080f13700054080180806811006ff080023f1b1400160800f4703a32080240556f8002c08653f5000040804e08111470000dc8018b3930c001208003d10c281080820802e5702412c80b40800d3d066204805c1ba5ac00a8080075700515c80780314ec004608005575af120801408000a35d8b18802a1a9114005a08f5189000010804c08016970b6d7880089bced80040080052933d69880e4080155f0945c080721ba88400900a29ced00000c834808000fb02391c836019098c00080813c91000b2c800a080403f0471a8804808599ad00004880020809043003ac480360821ac700099880427986bc00420800805017d40802a08167d70003748006096210900002080d664e624003801a6cc007ccc47c40014,
  0xc269a000060815a1f0003248048080d44b006b1c80120cbe200048080003d080008b127051002a04f644005a083425f0000488006056034011a7f5eb8003203f584000c081e7eb00038c817a0815b470013d884fe089901900001c8072355348002808003a90677b88030080061f0026e8806c037d1000480800c317a77e080500701c0001c08617210000a8801821a3980030080052f0c4248801e12a5fc000e08105a10030a0800608001a3080023309dc9d001c08008e10a4a54800205016800220804ac5019be48008d769ec00240800133080048b00ff45002808000c508005950215c500ea087f2d10000a880d208006c500900c822e0b94d800c6080dd57006fe484260805179008ac08036b291dc00140817e7f000d4c801202fcc800ac7e1a7000180823e67000180803c04dc580174034da00014080046302d2a880180804d950066c8801208078a10046848012077380000c08039bf000778807e,
  0x8002a10c62e880180802b3300634881140816bd30000c080ec08010af00872880ca080018d00bbec818839c26c00d0179d0c003054117c00142f2e34003a08001670800277016459401408909b30001008084023ed8005a0800cbb05503c811a03df70020a0800fbb003efc8010080094f005244801e08000b303f2a080624f156c007c08035e701b84c80c60801afb0009d8821003c798009c01e600004e22d46c003008007610065f4803003c54c0014c539d4002a087c591000028801203e6b4008208008bf043b00805001bf2000520800eb13b53bc801401abe4005a05fd20003c02d0c800480807b3b005c7880fc0800f17008f60841e6aa9ac008408004250159b4804a04edd801080ccd1800840bea5000a80807e55000220805e8e44fc0008080004f0800101037b2d000466eebc00420801efd015c4880620800a7b3f62b480f6081d18001c,
  0x8004a37a2ad480be08aefbb00003080f6080042704dba481ac080204d003a54808a14ee9801c2080018d080052700a60501a20800ed51605f0801e080023b7da5348042080034700d0508018b94e4000e0080004707b88080a60800a633cde9c80cc09a3da900000c801a9b483800b45800002bb71b6c02a083684700071c80f40f1efc00063c106800020800c4100d21c80062376380006080119b0039c480640800053080013916b60d000608009f7002328806c080824f003f90806e028c3400de09201800ac0800511b05800804208006d90246248278080138734e98c82ec0805617005214808c0a8c2c002204b91800ec080080f02a880800608efbbd00004c80460802513001f08809c08005d5302cd08188066560001e01a2540058080fde5003804801e0801f0d0887e8802a02afb4002008010510a8acc802eb79af8003c080881f00087080780800b15122460805a05ed1c00840801529000f54805c081a8ff00013c800a,
  0x39c498005450fee0001225aa3c002637bd10002a0801d1b06156480ba08023030eaef8802a080014b08001e706223d003a03b5e0010e08015491aa1d480740201140114080092b592f04815403bfc4002008034bb005d7c80065c53c0008208f004003e08003f50c1ac0827408000d30400f881da086577900018c8074080486b009f8c81c60807415000570809c080042d007ab88002080089b7f7efc800403d67400120803d3f0072a880480800fa315c648800e0310f400106ff4bc001e043140002c063ef80006082c96f00007c80640818c5b001254817a053220018c0816d33000a0880600800f4f00a8a8800e33c77c005a082e5bf00012880060800b5d002384807208016d30c24388048049688010e0845b9f00006480180299740082080164f00157880a409f520000c080009d0f9718806cda28d000160800653072f9c80480a78c4d00000c8014080b01500019c8060,
  0x80032902e8488036080015b22fddc8032a736080238033c48000c080e6950032d0800608b08c005608110870045e8800607178c007013d13c01281a4bbc0264080175d09bce481685614040030080017b08001c10379950054080a397000fd480848780cc007e1dfc1800b20ad13c003c2b515c003c71de4c001a08009e3005450800408097870010c8801e19454400540810e170001d4804e080098900430880144000002d1eb10c01c0a0278005a38955c002a189fc001440809f23000a08802c0800371027520808823a630003808007ed027e208016080033b1cbd2c80420800dd3030270804a080c6dd0003f482da01a08802e4080397d013460809c08225bb0001d880840803d190537a0814e08eadc00a815cbdc001409011c00b2084f157000168804e0a69ec007a9b1478000a0805111001af48008629534000c0800b1100c634800a,
  0x85f4ac000e07237000100800f07022f5080745c0ac80004080158f052920c1380800011125430c05a2d32dc010e08128cb0001e080847e661803140c69d0001835dd00004e43afcc00060800fe90013b880280801445154f688014080223900f520802a18d544001c08008db00a89c801a3f85a0009c0800b89281a6880220800e6b002d6c808c080fa5b002b9480781d4eb4047a08001390e7608803404dc400002081d86d000ff48010420c0c001402e3c40016080052fa091b880060811b67004b0c80d80a035fd00000c801a02285800041381b000080800fbb24cbc0816008000e506cf00816223379c000e08000c7080028303b261004e30d48c001e0801f010042b880d0a31a78005608335ab00075480a60804d3300177081e0080621d005cd080180800043086ac0801a0811b6300010480165ce9e0001e08013071053b4802094c73c005859b32c0006,
  0x80f07900023082280801b37002c20827c080c697000c6880160800f4f0033cc800c3b5e540030083b2b500003c801808083a7000c3c8014080004746ef9480a608042730023a08048080817d000ed0815e08093a70001c4808402a35c0076080b54b0026a080060800167080022d04c2cd00480805ced00837c803201a0e00186080016104d65c813e080042700b21880ca04167c003c37c404003c01b33c00a80802e1900b5ec8138080074f00245480480801edd000a5c800208030d107a2c080220802eeb01da3c803609ca50006e26b474002a1674a000c40f16f8000803b1e8001009f52ad00001880f60801b55003354803e040fc000ee080025908005ad00cbad01700802149001e5c824608020690cc8088004304290005a0329ac001408644b700007480d802605c007008298b700006c80446430ac02b0080122300575480680800eb10c93dc808e0803c6b013e30801a080100f009efc800a0802a9d0b47f8804e,
  0x358bc002608145450014088042080166d02a73c800c0800e6b24bd64801808007e10037ac80760801d5d000f6080b60808bd900335c805e080076d264048804ad62df400b2079a40010e08068ef00092481b00802ba30005c4801e08016e1018018803c0b985000429cd1940108093e31900000c83d216f9680002396cbc001608001f3021bb88044080032b58c8a080120809fc70002bc8036080074501cc3080720a840c0018d91ce4001e08006f10b56c0802ead97fc002c08009ad001814801c0800df316e57c80de08001bb00cd9880200acb80b000008800602716400480dc54400061514f00054054568000c080694f0024b080362b21fc000a08009f7008eb080b008006830061f080cc080c2ff0075e880fa0800821001ee481d6080035f00c838805ace8ffc0024024a6c00540802f050021c4800ca8802c0022080035b2fab58800672539400544773b4001a,
  0x42a908004e08c85c004a080ce7d000b08801e0816849000be4801c0b2884026c080008301ea2485bc080046350139c800e080165500360880540801a0300bde081060823a9d0007bc804a0e3d4000541a4818003671080c0006082265b0002208010022e00003608b3dbb000024800c08004a9015fcc800e0802b7b0008e0801008000a73cbf40808a0cf53400602a2c4c001e08048550006308012084c6c00740d033400d201ef80000608007c31defe480540800c41031924800c08000b5080015d01a7d5005a0805585010900814808018b3002130810a0802e370028c483d2be6528016e3dc7e4020a0800a970436e8800a02ba3400440c7c4c00880803f0d0044f4804208004c707c30880180803e1d0543d880800804c1b011f38804836a348001c080031d0127e080480f9030002408001250136c8800c08047bf003990801208019ed0332ac8012337c08002a98637c0018,
  0x8002ab8fb330801c01f9f8004237955400180800a3118e394802a080071f003930804e180000775e49c806608000b312121880540800397820680807e79e3fc017c08fedd300001480220218580068650498027c080062b029f8080e44fe7180006049fdc00360cf5c0001c08001334d63b8803009d56fd000018801e081907b00018c80061169a0005402a2b800320285c401240805aa1000924824c0801f9100a40481c408000250ca2c4800c085c90b00004c805207f290002408000c50911b880860805975005164832e080061f004980800c080189b023b688048087065b0000a881500800c910377e88054080082100db3080140313d8001c080db43000a50800e0804297019864800608001df0472488012168a6c005e06e478004486132000300b0440000408006bb05f44880660868ecd0000248050080a6d500796c801c7c182c006208008bd01e23080ca2cb85400d2,
  0xbdef940044080059f0133e480121640c000600800e1d00cb8080400800fa3009900800208011ef04db8480b808006fd00a50c802c0804bdf01087c80480686140096081ae99001928800a02abac0012080b729000540802c042c6800660a468400a80800bb99fcfec8034114d44004e01fae801ce08000a308001eb08d9e5046402404c0228304db400280806227000dd48048372e4c00300800c4100aadc80020800097037970801008bad00018113b800020024ac00060080416b0011808018066eb000a8083a3d30001008078080043f00845080240800281008ee8805408c1a001540826315000588800c0800599017220808c4df6f8003c080582700559080226387fc0006080240b11cb808090083820002445b418000e08102fd000efc80368799d0014a0d6bac01e60801ff30173f08010095eb7900003080ec08007d302609880820dd25c0032,
  0x22420c0174080007f0800089024e15002a080468100dc10800a0829cff000b94802601b170002ad3420c00521aea88000e080169710abc480348a341400541371fc015c08136070015b480bc8f4a9400520800cfb001188809c327c00002a064b54003008174c500045c800208036af000ed881cc8edeb003c808002ef07162082dac12624000e08005770487d0802a08101bf00258480060723d0000a040074001e254d60000e08c6be100009480100d3374007a02aef0004635304c01fa029b700024080091d0699b880042dcae000380803af3001870800401b888004a07a05400120bae500082080f455001a04804e08007d30059d081320803ae10089c483f608019b100fa80813823145000120800f9500411c801820cb5c00bc11b46c00760ab46800020818aff000244801c0800b230020c4800e082e4e7000100800a,
  0x355ee403749a552c001ccb8fbc0024595d7c000603a05000120800133080028d016cbd00020806d7b0041a8807e0800e0900aab4827008017f30428bc80ae080207d06fd9080400261f0000608256310002648018177a44009e0801cf30ea9e88016080008908001af0573550024080254f008a6c808c,
]

theorem S0 : RSFrame.seg 52065168000000 52065168997654 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100104104010415515001550511555514514554540555515555554514515514555515155155155545155515555155555554545545554555555514554515555554505555455514555551155514555555555555415554514555555554155551555554155555544514555514555555555555505555555545555514554154555555515555151511555554555555555555515555554545555155555554554555515555555555555555555555555155555554555555555515555555515555555155515555551555555555555555555555555555555555555555455555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065167991808 0x0 D0 7563 = true := by decide +kernel

theorem F : RSFrame.finOK 52065168000000 52065169000000 52065168997654 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100104104010415515001550511555514514554540555515555554514515514555515155155155545155515555155555554545545554555555514554515555554505555455514555551155514555555555555415554514555555554155551555554155555544514555514555555555555505555555545555514554154555555515555151511555554555555555555515555554545555155555554554555515555555555555555555555555155555554555555555515555555515555555155515555551555555555555555555555555555555555555555455555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065168 * 1000000 ≤ n → n < 52065169 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065168000000 52065167991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065168 <= b) (hhi : b < 52065169) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065168 52065169 RSData.cov b hb hlo hhi
