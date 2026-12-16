-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999914
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:14:49.558484+00:00
-- url     : https://prove2.me/submissions/b6f7898b-ef6d-4d76-bbae-28d2f79e5285

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999914. Every even n in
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
  0x8023dd02b1e8805a0833bb30002ac80240240b4008607e410001c709ab8000e080c541004c9c800608000832724508094080b0470046f8813208001c1080079f00a0d5002c085d62f00007480160803df30010e0806e02b00c00220800bf5482d0080380302f0004e7cc15c00d80f4dd4007c084edd3000054807a11267800540ff070003008001bb00ca70806004e6500036085e0930000748580080017508721c80f24ab7c000e89e17b00006081a9510004748032080043f07df00800a04ac04004462419400a208009070078a0800c0dae1800340802db3001ce08018080029387fbd0804a4ddcd4003a2a4ab8009008015d700c49880361e2c1c000c121164000e08658db000218809c88c3900078080038f0741808030081c70b0001608042083f871000134800408037c90679148024179e8c00300800223018d8c80260800af30343a08046080105101a25c960e,
  0x80c02f009a60802a02cdac001e080282107f250801c0801ab9009678800e0376c4006a10bdc800260872be900011c800a08007d300af08801e0800e71441264807a141f68003a08185d1000b1c8054080a321005e8c802a097a58001408001750800277022541004e08003fb05ebec802e5b255800320800cf10966c48010969594000ea3af080024080b5fd000160802881e0100008565100007e0644fc004605b99803a20aca7eb00000c80780811261000e04802490a1ac001a08029650097b880486ae44800123a370c0040035004001e080247f001bd880f8080025703fb48801e1eb4c40042080a937000ab8803408073ab007bc080c80677f00018044d80005e02700c002088309c000479983c004a02bbe80022080694f000bdc806223456000fc0802f7d011ed8809608008690a456c82c8080636d006c2484380803fbf00cd2c8012,
  0x8069a301d91c80f058446c003264fdc8001608011fb00c68480b401a07c005c0af684000a080904300127880443c2e9000d60a88c4010801b4d4014c2505bc000408185ef0011ac80080703ac00242fb93c005a08007c3019ee88042506cbc004210f900006c0950180022080043f0070a4805c03b89c00d07bd74c0074080e5a30006ac8250080086904266c82e8139fa40006053fe800145dd40000a20c4a5c0016706e9000920806c8f00035c80460800be91955a0811008312710005c0810c0802cff0106f880262f5d5c0174080258d001f7c801608e8ed3000048800207f45c00240800d21018c7c806c0801aa70139b4802a0801e7100d9308004080139d018a68801408110c9002f20803c0a41e800466ce16c00180801b9d0012cc801a0aef96700000880c4080005908001fd0728d101c21bdadc067208009430c91f88014,
  0x8018eb0df23880d681bcdc0062080016108004cd011d29014e032d24001a086cfc100011880eec24594010a26d7b8009021f38801c60800aed34d0ac81460800fd300196080600805d55006260804c0811ae5004e4880320ad714004608039b30007f8806e083e4e90005b481300837b4028a080c635001e88801c080116f280cb0805c36b768005e080c59500036c808c0ef674000c08009490030ac800a0802dd3009df88002080a3e10083fc8120526034000a86f4c0003c03b178005001ff18001e02ac74000aafeb2800302d1a5800f6028d4c0438080e68d0035c480080800295037f7c800608020b900da80804008053f50006008030054f6000480803f41043a708092080010f0241348004080049328793480020b82a000180812e2f0000d0805401da980094080006d0221a0838667453401ba0256e0000808242ab00007080300bf9f0012a,
  0x800b5100438880345526c00012080af7f001f8c803c14adec00c8080af6d00140c809c080759100ff7c80100801c8b001554802c403024008812b754000c08d195f00006c803e08003f121e0c0803a080120d217734802a08001f3080045500b059013e071f64008a08000b508006f7027859017406bb80028a0511ac0136080027706cf008056083f3c000a1dd840001a1d1b1400880805f99000294802aca72c80026080038b0620d4819e0284200004082536100049880663e22cc0026080a5e3009a00801e083be2b0002a480c026cb5400720816a230000e0809c0800edb4d505881120800f590037ec82c0d27984000c1bc164007c2276dc00500230cc00422800005d14a9080d603570c001802a234003608bbe530000a880060804c7900096c818c046a3400380760ac0046946038008008058bd01332880100800265d38a68806802c9a80078,
  0x7ea10005a966fc40006866c90002819de20000e08044090023d4802408493e7000074801003602400120810543000318800602142c004e1bf0f000a20801c7300d02c818e48437001600800dfd19d370818c0800ad90053e880c60cd854002c08014b1000eb4807e0800d871f12b8802808075fb007f68800208008bd001dec8028b291340068080c433005e348046ad4b8801280800a490034a88084a95fa000e8035010005ad5f4a40026080bd95000310802a01c94c0018a26ba400160800a93107ca0800c4429c800b06afb9800cc080114735d53085dc152fa80030045e480028080ee210035e8800e37e83c001001feb400b4080441703a2b4802a2caa5000381aec00000408003d7003d088026083e1cd0000648022080163300a7e880181000029c869b8800608189cb00011480960800025066600801208abb63000024801a,
  0x803ec900040880600810bb3003048802604f0e40024a51e94015c07fc3400c004f5bc004c080096b0454d4808408a983d00009c8020184c94004208017b300381882a6080290501b71c80160593d0002a0815b5700018c802a080f56b0060d880362d642c001e080035b1a574080fea4be04000a0342f000c8080035900c16080ac0938493000018801ea28964005a2527980030080032903da88801e080349d00054c800603a8f0005c0800ae71200e880e401a7d000e216e71400600878f6500003c8008037a2c00e80800dff712a6480f20807d590026d8806c080010f89e450805a0801085003ebc806c414c8c00de080002f18008882703cac28006c0926c2f0000108028080064703384080660823f930005c480300874d40048834e64002439de9c00502a4aa400be080002b063060804e0aa214007e080010705bb4880cc32d3f00320,
  0xa65848000a080413b013584801e08000ef0d3368800e0bc7bc001209e548009604c48c00a2083a8d70001a8825605913c0008088ceeb0000948040395d0c0048080036d0bbb9c8062080042707da08801608001bb03f05480140c61c8700000480880803e8102c8bc8096323e0801520815203001ebc8114080037100a6c48102171488007e080037300847c80100800ce5001df4806005472c002a0800b47001e48800c08005b3cf54308030080047f0aa790807a01eb4400900f2f8c0250080009508000f104a755002a19ff3801740800a7b1b52e080cc081d03b0000d880020800623028fb4801ebf63c8001c08016cf060690802c0ff4e8001c08041650003c0801408033fd03bfd880fc0802903008c6080701b1bc00026080244d09331c802e0897dad000018834a0801025000dfc80d208046d30119e08046080025939303c80020800f292c9b308046080028341dabc801208137510001e0801e08002f50800373008afd0036,
  0x800d2d0313d0841408056b1004d48808a085ef7f00002c80c608387370001b8810e0802c57000dfc807608007c3493f808024d9d9e8006c0cd620001a080134f07976c802a0803e2f03059880dc0806f7900762080660803cf1007794800608002d7007548803c08000df08002230bceb10036083b4190002c4801e0800949734598800c84ba3000860a0f240090d0b6d40006083250100008880280ca9380014191f200070080001d080009d3ed7810044ac185801440803d750315508082051d140030050dfc00080803029025324823208040bd001608804806df680354264de00092080015daf5794800a02b458001408056ad00280080183de3b0003c0824d0d000b38816c080006112528080ea080059f00309c807a08001cd138818802820e2d8005608257a500062c800c0bcbd0700000480660809ba70008f88064038a30001e11cf1c00fe858d2800420804e2b000a84801c080d12f0004a4801a,
  0x80160f002664803c080156712b1cc805c13e064001c0802a9d02ac6c805c080953900022480dc080031300de84800e080ce2f000a70800a67674c003c0829a8300096c80200800097080013303df0501420800425137520816408056ff001738801008008530a8dc8800630c8ac0026080015b080028d0180a100ea03c73c008e0879fed000150826a01ebc401f2080232f0008e8802006af4800101279f8001e080019135186480960fe0d0001e038cdc011c08f37400600801f9d00106c8034245b4400a8082fcc500024c802c0b74dc00a80800cb9009fc480660ea110001608036af0376ec8038080011508004bd0154b501ae4af9e800862e2a24005402783c002a0814033000b9080b80805bfd012d20801408024df00ad3880787bfa58005e0800dfd1a86d4800208007132ff918801c080ce7d001ad080240544c8001a0935bc001c0800b2d2837ac80060808425004b308018ab15600188,
  0x80100f0eeed8802008013bb009ba880cc08025f700286080c02157a002580248b000ca0e01fc000608001a300c69080420c7644001a23dd180022080059f097b548302050590020e08011810b8ca48032043490003a0802a8b001e8480022da70800160aa004005608183650018408016080692f009a748030549b7c007e0805b790003a880126b9b740032029a70002408003970c0e4880540800e5d00574080c408006bb003588808c208d6000420203ec023404d80c001803400402d0b782f4006a0824173000150801a0800bdd026f9c801c047d840006081b15500154880c00800d8504a088818e080a5c100b024828e62cfe0007e26edcc0052080091d001a40801210bf54005a7fde080006080534b00cc84801a0474c8000408004a90e9d60805a0818c0700032480420803a4b02c088803c08000c7232170805408435470000488012,
  0x1a638001c080092f3d8d80803e020a340028c4848c0044200000508000c12dc37d003a08006a32dc0d88018080063d006ca880240801c8b05e440806004f080001e0800ae500f60c819a03ad50004c08456e3000078802a080033d2a83648008d6310c000a08001df13830080124e6e04003e6e27600058025b3003d808007510d260082be08000a30463bc80360471180002080a649003584801e08100ab000118801e0801bf7004a74801c08001cd06c4a4801a0801979006970801001eff000321b529c0016080139d1cba8080380d63f000540bf0f800c60af0b4008403ed4c010e081e5570000888060062498009c044740003a2fb53c023608794470001a0802401e598000a0800137052b5480a4080e17700094480062cd01001180800067024600800808011a1000d108016080366105b6d4800e08106930000e8800a09c4a4001802df9c0096,
  0x274d70003c01fdb800124ac2d4003c0812f4002008003291fd5dc807608000ef08003b9011671002a28b7ec004e01cb6000c2081f94004e138500049299df8400dc0256a4005a0c2df00002040ec400221b70c800ba0800fd34d7b7c82e4082083f00011c801e080008302a4d0801c08306890000a8802a0801f3915cc6c803c03df7400380958e400640800a57021b4c8012080018d034fb080240800d4f25f848801e0e9bd40032074be8003c0800a6307d83080600879001000050808e080994100e124808c1f4b0c01180295bc012252f5c8008208008210072fc8062038a40022e0487940348080399500b7bc80160371b80018081b11f00091880180eae28005c080281306d1f0805808004bd0860a0802a08009350de684801e080005907f530803c080276b00421880440801391099ef0800c08121af002788802a08033350004648096,
  0x14b438006023dd5801f25ef24402a60808c530003e880180800dd50066988022335cdc03ecba3764001c080013315345c801e08000bf0800293030409000c2fea10000808000c50127a08046086a9d50000b48012080001fc6759080b4080035900c1c8801a080110502639c803c023efc005a03a988004008745bb0000a8800e08003d10148e4801085c7f4004208060d9003a08801e86421c001803d6ec002a08010250017e8800e03d72400f6080c6dd0003208126067f9402d00826d2f00005c801c0367ec000603f0f0002c08004fd0060f88046248c3400f808023f90c646c85760814ef7000170802ab9503c00a00802c1708820c80360803d1f00057080188d0e40004aa7cb54002408542e100002c801608001079cb8c880186ed648001209f190500000c803008165410003fc8032080023b0800419011121000a08175730001a4806e03b6f0006608002a5040a14800a,
  0xde6a801b62c77d400cc134f940054d474ec005076cffc003608012bf1ccf10800c0765f800543717d00010022c50003616512c000e08011f50404d88066ba1dd40010080028100963c8396080103f0b5650800e2508d403c60806f8f00a3a880100800d3d0010f8800e3bb034001e0803b8905ecd08006080064100fd4c801c0802e9d01176c80300fc0e40002087418004c08237f7000f30808c7ff65800040a6e30002608154d30006f4809609f448000c08013d92ea0c08030080007108000bf0b95a1003c0801e3d0048588012080017f1188dc803629ef8800a008004bd04402880b608005c900674c801008000fb080011951084d00080b9c0c0028097bf9300000c8002062818002a08017e10207a48082d799d0000808001cd08005e7017fc1003c03162800160834bad000624802a0815daf0023e880061f2ffc00122ff178011408022e10e71b0811c,
  0x446e4003a02b608003c01a1f0001a02287400420800a395a80d884aa14fd7c01da0802c350a08d0812008013873141108016bdb034004208001b132de4080140804e79005248805e080024b00b4fc80120c84d8006c0f64e0001406a318000a203574002a339a50008a081bf3700027c80540817e4f00090c803c0800607003bdc801208022310ce29880180b58780036080042d00752480ba0800971003b28801e1486bc00320923efb000038808808006470046c88020086e9bd00003880060800907004c84802a4be1c8004008000895215c88036080184901c82480066832200030080467b000e408030080bdef0005a0808007dea00010226d40004e07caac0042080016770cfe0801808009ef00471081e0080a309009bd08260082c03f00041081c060759000601870b0009e08045c70019cc805208e0b57000030807409a3580012080201b004874805e,
  0x81b10f000dac809047696c006a08000ad08000b527d35100f20810d3500061481ce08007bb00ba7082622d849c000e0800b110066108022080061706d674804846fcec00ae02cac0004a080214900293c803c080520900061c804e080eb850001b880042baa30006e13b1dc00e2096ff000320c63a4000a5acdc8000c7867e0001a0811a910040e480707ada8c002c0804d27000344809608a1521000038803008003a100a298804c085c4e9000030806037b690000e08025070006dc817202127002f008008bd01abd081c0035490001a48ab94003008205ff0001948046081d0590006f0816e0803ba703dc74805408113ad00392480080801d710e6c44800c0809ded00059c804808003a900a214804c0803c53027dbc8050022484001e2e41e0021c080063d03c7a88046185934003c08019c7001f2c80543a404c001a0834ad7000398800c0827d8b0001d0801608134c30026c48014,
  0x711f0000208012b300358481540800f2502cfc4803208001850150e0803408000c703de1880c00b55a8029c08001a3035300808e082811500006c80300c396c001409251c00240809275008a64802208010f10b31908002c7d8c4005a042548001008014e322dc888002d9b2d4011405c89400400807d3f00221480d80800aab04917c82480809c2b0011b4821a0800f07001ab8808403b430001e080434f000a44802001e4b400120800c6100cc508102154eec025608000a79caf80806e080183b0016dc80100801871001aac80180800d550013bc801e08319f10000a880ae080733d003fb48092231958004008003e5a6eb8880500801e0100306880a20801b7301f10c800608006b9661ef8803409b7c0001e0802b9908162480120803a150286e0807a08153af00013483220800b6500613881142d1e00006207d644001e08016d9007100802a080e73d0006f4804608010f326d360802602a6f40048,
  0x37a6c002562d251402b208005d117a3f080145d1528000601eb0c00de0ca1c0001c080a5110057188002080027702bd2c80220800d13009cc0801e08287ff00006c80140800943047a1480300800bb716b2a482d611999001da08034c90057d4801c027aec00120807183002640802a22d094005c080ca9f001d84803008ff0c0016080392f0014b880320804d0f004da480d223ff6001b00834a8700074080a8070e50008a080545f024d4c809402607c0072080401b0594f080060806871007ca4803275c9a0002808000fb401b5080b6c1f1ec009408004490048b480180804a0f01d43c809208009adaea3d88022180e4c002a08022f7012e7080aa0802231003b2c82940800f290a5bec819608043690124f8803c1ceb700008083f7b10000e0800475fca80024429090002a604cbc000cd1b2b4001e080026502a4f88030080147100caf8803008079a300b988803c,
  0xb3320002e32dda4001408005c91848f4801c65ce740066081ffff000d98805a0800d87001af4811608022e1038ff8811e7d412c00a4082b0330000f4802408203650008bc807208004d5381758800c080a9eb008ed0801c081d305000378804a0801a2d010f24803a0800419039210800808000f1080011924ea21004c1e982800f605f58c003c0800755211344807208000e51fb60080241ad2b80030a9ab98000c080001d080037308b741001408003cb0058e8801603fc24000c0800617003654818283aa9001da2435e404d8080014b00c084802c06947c002e0807589000e58815c22a700006e12004c001c05222400200f85dc00280802aeb010fd48062080042d0071488108042ad80006080818900134c800c0806241016dec800a01c230003c080103d0216a88048081bfd1000288800e598a1400543175ac002e0800a130034988006080315d0116c480260217900048,
  0x3886000720ff8540010047b44000209c8c8002402d650002408001eb0177888022055f44001408003130074bc800ca4976400c003412c007e080663b0030288064153f0000020816589000884805e086825700024080f604cfa401e20800dd500a3108196080e6bd001b2480f005520c009208000c17f58608054abd37800460800829018b048042080264b009f1880240800d79098b20817c08611ef0000288030084027d0001a8802808116a10006d8802a97a16c0032080008b140000800a08005518e1a8480200803037003c9480580b7a5c01d0d6491400b408025f700b654803a08032ad0079808048080285b00063080080805bf300be6080600495e001144630b803a808c1aa5000028816c08013430014708018521fa0002a0803b1100c9cc80180520ec001e02802000900806c05002ac08066080aaab001c5c800808001a500b26480348ecefc000e,
  0x53d0000f60804c0f00d44c8290080098900404c809a0801ef70009c082040800455037848805c065600002a0800a852d8b948030022fcc002401ec8c000c083d05b00035c804e09c8500040318750000c0800db7007f98809e246c2c00340801763002d0c828425e5d4002a0800cb5021368809408003f1008b50800e4836440010080073700d2e4804a0803b5901cf40801e314ccc003ab7efd00084c2cb38003804796800366bdf440012093b9800f00802fab0029188048080096b01070880b20800175033fcc812608004450076c8804202a51c00300808cad00d1dc80185e27440002080bee700491080120af4d4005a32154800240803d6f0024b08078080281b000ac08022080f0d900240c806c08202af0001a4800e08004250b4e4881a216c5b400de08000c10c964880e4362940030e08017f3016f8481d2080052902fd00804e01e84c0002,
  0x83a747000684827e08f48000340811b15000828807a09020c009a136cb0010408006f7009b1880540800269008a40801009a020014c080460100255883ac0805db900fff080120801f85039234800e084d49b000130801e0f9c4400280818dcf00023480080814d550001548048d8f104004608007794ce9788066108fe4001408008bdaae3cc80640a76a9300000c80364847d00042c2c66400e6132440000408018a7001f388038332918004e27e1ac000a8ae6b8004208016d30016d481280805cf901b9bc802808199610012cc804a081eff1000160802a2d9f74003c2a452c0486116648001608001851e137480180805b8700084c80060825d3f0001e08020080349100f1a0807612aee400d40805215030d0c80d81a35ac005e080c0370004e0824e0807aa5000344807829b27c00100800035061e24800208d6d0003a6d8dec001a08008c30029a88004,
  0x8005f300354080ae080085f00c4148042b9dba0000e08035dd00092c804608008f5150f78802410bab0001e7f74e4000e04719800180800bfb0b576880522adb2400d2088cad900006080300800065080024102484100020826d250004dc809c08002dd08134483ae0d9e080058a8b718003eb5513c01c00d4544003e080003b06cc8081d208010035e77b480320502b800040801c19090f3080f08a06f000de128664001208029110036308008080007f0800371026a21003a080009708001c112162d404a7d99c800480801c81043f8880248c71c001f608021f5007e3c80d40806ae10008a4800408014d52d9624801810a40c000608082330002888020080374f0102e88424080068528afa08018ab9cf00018080010f152d00802408054b3000eb8800808000a308000d3027399002e0818ded0003b480920727e8001e0b843fd000004804e080585b00f5b080060805f950002748022085800004e08009052263d48174,
  0x8637fc002a08000fb08002f5020581002c4a2538003a0801a4d00492c8026072718004821138800482a41d8002e10b8dc00020f7c18007618063c00901588ec00a8213eac0078150ce4007e0304e000020801181017aac80ae045d40007e08054190187f4813608002830800773009949403e0803ed700eb6c801003990c000c0814e0d001734806802f084007608003550090788012080188f001be4808a08000d3080062b0282f1003807b2c00036125e0c000660b9380072080448f0016ac814201c3e000260b6a64001032b71c00360801f99026ec880360ae4ec006e0812491000d4081209ada80044208001f30cc2f480120803be3006048807a05201c005e0801b410040c8821208012291714e481260800ed10043d88010092958000e063dc4000408040bd0009b4805c033e84003c04e2ec007c080175d03f6848006,
  0x80ffa900604480422f1de80054096ef0013603dc2c00ce08000c1328fa8805808233770002288006628e0c00200800833646d24801eca23d0007805e2e0003c0235780004080123100f120801450f4b8004608015b52d7fec80241e120c007808001853eb67480900696840206187be8000a08018671a577c80de08000e3080015b3234790276080cb3b001c74821632b02000140809841008948800603a6f4003a0c3f180032080032b005254806008000432dd694801804288c0066080c7c10003088118081cb070002b8804e04398c00060804ecd00cd808050080181d083f608054080a3c7000188802a08072710022e480041b6e64007a08005d1007738805a07f60c000a0a55a000f00279c00188080061100ac90812019915001b6100005908000e503269d00703bb97400860801f39000db880100800b29003a98803205378c037c0804d590003248024,
  0x8000e908000fb026d7100a00800a49007b3082d640f3bc001208008bf747540803801bcd00076083124000279ee2000360804879002cfc8010130ddc007e0804705034d28802c08086b3000700816c08005b31b3228811004143800ca082180300006c812e0b47c210000088094209790020a2430cc001a08183d90023c88012082f3400840730b4003a1f9d88001801b7f800081510580048080c203002578801629121c00c8689b1c00f608061f10262f0805408d86800a0115f9800320800cf104e22c8028080011901431c8054080029500e70c80180ba3840062250288001c04d520001a08001e7016964807e30917000fc2eb0c80468bf5478005208085a90001d480240d9df4000c0ad28c000c080148d0230c480422d58080066112e84004a8930480112080353b00080480aa03c3d0005a,
  0x7e9c8001602562c00020270c8002e080085304c374800e08058c70049608012042ae4004838b36c00b808c0833000054807e080a397000540802c0807b8b000f388028080b2f90001f8800202ea5400cc0bd5a4002408079a300f49c8046c205380050080111500287880308767b8006629642c009008273c70001dc801e08d98fd000080806c05d428001e28df24001e06a4b00016062094000805d94c0088080013705910c800e081f58f000268825802afb8005a02d16403c608011fb001f78836c08003370166008040055980005c08004cda8f688800a08000e30276b480126101d0000e08a18c100001c800c0e05e400060807e01008a7080400809aeb00801080120800b15022bcc80120807d53010e788032080732b0010f4803a0800a310ca470802c0837d95000248800a080004f31cdf480120810dc5004560803208059d100049c8022080047f02c1188014,
  0x801b2313f9108084166d4800ea10fce40034083059f0003fc800e0801a2f1d1a90802408001150800175011649005e0abf22900000c802402583c001e67a958020c0b6950016808169970000e080e402ef4804ce1bcdc4001e02b940002a0b6b940060080db670006a48094082e723000174800e0a605800301c96e800160772d40030080063d8a915c801e08015bb013740806c08003e51b7ba880360800fa1003dd48006a5381000567258b4001c08032cf0127d4801a63a7f8000a0803c1f01857c801e0802c770020e880207affa800283ba678000c3f74a0001e098987d00000c8008080091d004f9c80f408009a90809f480360803d7500174081500801c2d002520806010f86007b608009f702301c801208001f7063cf080a2462a740014080dae900011c80640c258c00320696c8005485ae9000340802f0b04d9b880325eb4c4001e,
  0x81929b00128083240b1398003a080002b08002416f0e650030086f7c0054059f94003e08005771611408040bd57c0000c0800b1547989880841b4b6000e60803bc300828481860809469004868810e0803e3300a64c80be08005bf292950805a48bc94004408001b702dbcc80160b0b68005c0876beb0001308040080970001e2ebdbc0048080283d00099c8086035e78003c4ac3c0004c01ebb80036081362500042c8030094c861000024806208198e50015b8809a122a9c000e08006470333b880ac01aa900014080142f0872f88022450e4c0038080eccf00240483f408001fd080031d01f4950416112280003c0803ebf0041a8806a08008bf4bdf8c80080801537001f24801c0800c7304f95c803608071c3006780804210755c000204abe8004c0875587000120802a08003590837fc803602c520003841a410001c04dd18007809073e1000018801e1364dc000e,
  0x884c40003804c7f000245079e8001008003050351d8802c080006b080010f1bfcd100120801c3d00263c807808003b3080049d005a7504cc080e09f000a8c809008002e306afd4805a6bccd00018b998e0012e6230a400040805fd500059480360804f19000810805408c5380218080008b01ef5880720546a4000a080062b05cdc080121a598c00ae0801543002340809291344400125837a800c4745e3000080801da70144a08006080fb2d00046c80420800509203d5080284a520000140669280028080406101bfd8801a280334001e02a3c800220800d3d008ab484987d3a0c0030080443b020b1480180810f610006fc801e080280d005b38800c080006dbf8a408074100003b44f818806c08006df007f0080060747f4004221d450003c1649c8001e0646f400540805db9000a2480420801633015b3080480800371090e0080d8080050b002ff080540800191016c588114,
  0x40561800320417a40058080c01300528c801e08136e500157880620800e6b05a26c8082080015100af5081ec7074180104080021d08005cf0091710178080088307ce0081dc08045c700072880780c42580216afb71c00181bf8cc003a0802ea3005c58802a08008f90042e4806208029ed05c7108018080119b0104c080720cd144008254c2b8002a0817e97000fb4800cb8676400060842389000060800e0341cc005803bfc400d208009a31db5f0801e080010f103e0c800c0800d810010bc82b403eb1c00120800869180df0851a6280bc004a0c2db8000608221b7000814800408086d10009848038c8a734008208007f7003cc08048676a1000267c175c000c084e73300008c801c0b4a740006447af8010e08001af407064800608a2a000200812a87000fe08042051df40016080b3e1003750804e080804700fb9480862e8ae800e40801a890926808160,
  0x813aed0000d8804a03844c0094080038b03431480e001fa1402d40800335429e04820c08004270800a310038b502c83ba7ec004a080f0010028d880600800409077c48802e1f3d1c0156103260000234537c005e080011b1c42e0803e0801b910696f4800a080006508002e7051bd1000c08058bd01be88801e1f0fbc000c080036d1dad8c800808cfc6b00007c804c6aea74001e04ae8000540847c800080898b4b000028802a330a6c0012060e5003de08023dd005884822e080032b00ab988036a216f40028080051b004dc4800c082d49300087c8038080101f001b1c8040080e35700027c800608122f900025880901d02380026043154001012c36c002a080359b03f5e8803608006d300701480540d2abc006e5bb8f800dc082c873000a2080c205ee4c007e2841e00052a68f2400664557f0003c08014a1009eb880020858d350001c4803a080008302ca00800c,
  0x2a6ac001894dc24000a0248e8000608095390079a4805a06d6c800301c5f78001e0804eaf0185dc8024aaf124033227aed0003a7f41e4006e080013d09b780802a685c84000c03751c0010b5e744001408091f9011e7c80160800cf10133e0801e082e60f0002f4801a08013af0012508016081b49d000c6c80080804f3f00dd44804608002590924d8803808004eb0230a88004090496b000030803e0800d2100dcdc80700801b4700411c80b0080199300f93484d20800b65006690833e08071db0003bc800a080015100ea00803cc78048004e05eefc006202a9580006027e74006a0815bff0002588014080098f848aa0801ccf7818001e0800175025e24801a0804f8501cdf88010180000d08000611fc189003e080b62f009d0c80ca14afd8003c08000b505dc30802c085e2ad00024880160804ac302fcc48002048a28001c02a210003232549c005e0ed6300054,
  0x800061043e6c804226ad0800a20800d4f025f44806208129830003d08042080011502b04c800673d020008208002e3012da4801e082ab350001e0804803735000264a626c008e080024b02f028816a028bac0010025ddc0002082a3a9000070803c0816fa9000368804c053220003c08004a9005dd880020dd11c00940876eb500002480ce034060000608008bf2bf5ac801605f65800e60803b45001a6c839a01c758028a1a8a2c001808008dd009e3c804608021c7017f88800c080002908000b315cc0100120815d63000ad4801e08001d300e52080542a5268006c01d6a00014080116f00a34880489bfe480028080028302881880f8166228005a08023270009c480ca0800c0b0158a0806e0906a40034080061703f744803027dcd4000208001fd0192b880724423f4005e08006ad0800713002b0903e608021c10008d48004080dc2700066c808c085d84005a0816165003088816e,
  0x8001c90246988012c887fc000a5ead00003202d1dc0030080103d02777c80ea0806c67002d08807608009eb119a9c80ce0802f83012fa08010036540001a0f157c001201d3c8004c05a9900096b5e36c004e026ad8000c08f034900003080360c85bc001e01e6d8000e5cf9b4001008053ab00039c80609306b4008a0800d1f0802f882c408006170d7af0819e080317f0914ac82f60807c8b0038a8803a79200c00200246ac00062cf408006001e5a80022081091b002a24806051b6f400fe5d1f4800c407db800074080012575e7e880540801079002f50803c0800a495260b880040803af3003090809620145c004815a554000e390398000641350c00b24187b8008c0806811005630807c04b0d8004e037c440098176fe400a608005bf003300800e080085d4e324484fc04f3140018,
  0x9fd874004202cd20000ac00384002ca2ca54001c09427b100003c80080816d2f0000a4800474a15c009e46124800960f274c003c083824900010480ca0803f0b011c7080024688d402d65d9d0001540802f4106ea788090080016104d5c881c808002836872e881e803d50800a2697cc400541f984400d01f698c0078080031301509c800808004a301129c801806572c001808005c902fc848016080991f0003c0805008002d7040a60802a0806c290002ec801608001c12303a0803c080042d00de78801a86beec005a0346c00052080038b1c32b4807e08000d31ad660803c08cb941000018800c080c1330051908072ab024c004a08029f30041088072080179b03bfd4811e08003010a4fb8802a0804339000384802a0807a9f0005d0801a07d4340048080268f01645482ee087efaf000050846208018d116f694802a105f0800b8109e48000c081330002c,
  0x9d5344001c084b9cb0001a4804a0b2a78007608019a90b8cec8024080021d07d25c80320810ed90002b0802208003d111bf44801ed348b0018208e4aab00001c800412a4ac004e08000e5086178803e23be2c00b204b438015c08029e9038910832004a4b00052080002f0d7e74805ccbc4ac00520d85d0005401aef8002a1daf24003e15fff8001c080546b030a2080f860d39000be062604009827a63c005a090010001608003470c97bc822408013270261c48018080072704151c80061389e0003c0bafb8005404f780000a0557ac00aa042b9800100e1ac800c008020c5014d78802a0805527013c5c80cc080e4af004ee4801446174404fc082c7c100006c81680801ddb022644818c01a3c4000e08054fd00c98880300803f8b000448802a6087ac0042080cedd0025d0801c08ef171000048802498fe500026,
  0xde4b000540320e800e4080bd170041a0801e0350ac002c0813e6d00029c80c460e0dc013a1b0cd002080802239010b00807e08003350151bc801499325c004e08001b702e840806008270e9000880805e082f713000714812208bef3100008081f68fe4f40066080095f0281e8829a0800b11001f74802c0800eef064afc802e080008b01ae20800206e12c00180802bf9025c6480120801ead001628804e0804d83018934803476ca04011020fc8c00120803e2f0025c0801c082012b000078800e394f3400180802b2700052c80461b2df0000c08002ab04e8b8803ec268dc000a08020ef007fc88012579b1c01080ba4d4015e084697500008884320457940036125d3803f4080eb810026a080381b71f0000a1d70cc00024219d800280800905052218804e30eea40008a5357400361a32d0001008001c1035670800c0c50580002,
  0x439b38002408000ef0189a0803602029400ca0801ab908346080060800dff3d68b480aa0802159042e00800a02b2b4001e278fd00032080078b4a86fc8058080050b004494803c07079400481426d4002008002cf0800335011f5d001e080015d249128800c718d000010080554f0005a08008027530004c0800dab00c67880e40807a150082b081a4022cf8038c0601d000220d5d440014088d22d00003483780802d43000a1c80060a7699b00000880b80800d2b8c9508800c08032c905dc6080964abeb4000640ada8005c0291b00058080133701158080083e58d0000c1ad998000408040bd03c3308036082e9c10000e480980802f1100f7e4804e0511e8002e080013d08001c900b81500e00801c4b0029e482a402136c001e03cb880012080058102e71c802401efe4002a341d180002080024b199b7480be0856fed0000a880380800fef324d2880c429db400018,
  0x8006f7004d6c80125cbb200004080258d015dc8801e080021d18ddac803c082ccbf00066c806c08079ff002b5c80da08020330150c885b60800c6d016b0c80c00b27c400205c1a3c02080347f4006885a80c00040800527b68164802a0800059029eb08062db1f0c001001c11c003c2c12340032080358d0034f080480800ef900bae0801e0800d2b00332c801c0738cc000285400800400805fcf0026b8807426d040005e08009eb05e7ac80300803d97014a9c801a502910002208029c301745480265ea42000400a7d600056080227300125c800a168960001408016a9001018800c25252000ac0367c8003c08000e33b445080245eaf8800360800f430159cc86e008023630017b480643dfe6c00063f9468000c0800a9700765080300800107089490803c08007bb393ac8803c6770a0000e055d8c001808027c50041bc802a08028210071c0800c,
  0x8011c5036ddc804e080055712cfc880822975ac009608011a1092a1880a4080036d6f94008042080035f01d4d4838e080d5ef004ce080140d3b080040026fb8012004bd68004442f59001983cdc40000a080011b080017f0b4bdd003206159800220803611018fcc80b604d4c800220800ce300153c802a0e790000024f8464006a02fa48000e08018fd0125248046080008901f380803208027c100358c8016558870009608001d3007e9c806c0ae4a400b0092bdf500001c809601c06000ac17b998002a6414fc00500800655004ba48304985344048c3c5f0400de08007e102e9c880320801867000c44800c080028306eb248030084813300006480221e99d80054b8a0d000aa080a6ab001424801673c350003c08099310029b88020abc1b80012081f1ff0001cc8090074c74003c2bb7dc007893b9a40022080388f001f388002,
  0x801529002174809a093660004e1d1474006208e5403000040800494f51800662e2f54001aa00528003c0806fbf0044c080340800cfb004ae880ba4922ac0348110fdc04800b91cc0026080059908007bb0042290046848f4c0002080490d00368880343215d000b6080008303b7ac8012083203b0004008030080092300596080840be4980016080083f15150c802408030710015cc80080803ee701f60c802a083653f0001408016080017f039aa4802029870c0010080214f09f27c80f0080013308005cf02538d000e5e4758007c086a3eb0000c0801a42ca6c0010080006508000fb02f27500362896800026254594013e0d12b8012408039bf042b1080d44bddc800b208034a500305480bc08acf330000648018080c7070018d480121d87480052082b41500018c803c08000ad0178148008439544001c0800745bda3bc804408005fb00824c80541e7e8c002808117ef000d148050,
  0x2e7144002e080006115a3e08014088130500012880060830ea500053c814a08998690000c8803c08040f70012208078080a76b0009b0802a080c18b004dd4802408012fd000e2c80460801a4d009f48801e0801607291c54807a085442d0001b880280800355054b28802a08011ab1a4ccc800c41186400440802f4b03047c80e2174bd0010408026150acac8800c03e170003a08003971c7634800c0860ff700003c806c084b94f000444805448c5f400448980dc001e08000c107c6a0800aad58cc0020080099b005df482f4080543700476c847a080269b0062f08030080694f00035080b208110c300120c802a08162d10000a880140b4bf0001608007271efb1c8006080026500e0888014068a100028080da51004740801e787cec00540800e7101434c8030088b1fb00011480240802ec1000864802a08001c103e3a0806608021490231fc803208016970043908034080644300ec288026d038d4003a416388006e2a853c006c,
  0x8001eb0844b080060800b030f93cc803808502e5000104803a0800fa70e8200805c0b187800220803c53003414804a9cc4f000660d3acc003a06999000660800805708834800c0804193001bfc809807d5940334081cfa3001a4c84a60411c800049785a0002008075b9000820804808020c30d3e1080c00803e33000e90813e08072d9001a148024190fc40034080078d01babc800c0802051001c8c800c06cef400080bd1f4001208016e100b680807808001a35faf5080347320d800123bc25c002a080722f00bfd080600938475000030806608002091afacc803208002f92d8fc0805208058b500f0cc80fc9a6e6c001208000f151e700801a39f49c002803822c00e608005bf003550800a084859b0000548018080b93900017480120805e1b005f2880302db508001a08002bd00d0f4801c08002c500c12c82d06f0e7c0210080634100a17c83b00819229000164801e451d600072,
  0x80540d004fdc80d00322bc000e08162b300032880040321f0007401f228001819d6c80186080078d00cfa48024080090707f3f4805428bd0c002a3151780040080010708001cd082639009c233070002a080510b01833c80480801ab10115d482ba0bc7b8001608036350005ac834e080012501ee10804e05dcfc0018080e2ff000264807e748ab800324bc94400e2080044300354080080250f000fc0496a80082080024bc15954803c08041f9044274800608033d3003930804808003e50d026080440800745003ae8805e23dce400060800935001ef0803e08015c50154048016689538002c08053f30053908028443280007e0235d400320280600024080025108004a901056900280831e5900061880080d7b78002234ca04004408007090042a4803a0809ce3002ad880060d6b9c008608fa937000020809c071848001011e42800444675400028,
  0x70aa4002e080123705c9e88072c4856400bc0800a81003214801608007ed01d250801e080009d08000c7020e45002a08001910abb4080060800e1d009dbc800ecdff88005a0800ae5275e3c801008018f507614c8018ad9d9c001208001f7080038f01e271012e08d21e700001c837eb047280402080058104b484803a08000b308003010515a1001a08006a1002324802a0800095082708801c720120003601d24400265ad778001606f204002a081180d0002888024218220003c126ee8002a08001616138b48008080166f0055b4803c0e086c008a080183b005038800c45f1a00094080e63f0075d88048958ff800c0080016f00a5d881b0080754d002bf8800e65a124000c0805c87000334801608047e103ec28827c08180130010b0840a01e034010e08595c30001c0800a0800d8b002f34801219c698003c080044f00735080440811a73000218800408002a5006c008008080019908007c9009fb1001e0452a400c0,
  0x70114005a08050450005388046080468d01a55c8006080067f0519008018080af2700bbb0806208004ff0a04bc801008006fd013884805443f9d4003c080ec5d00017480080813bbf000fdc801c08005e701cefc8042062400005a18abcc00b00801a2f0157ac81fe080079f035cf082ac080006702be6880b8080010104ad7880cc096270001208046c00020fe318000cb8f55000049b1618003e079cac025c62973c003008024430c87548110239fe400465c74380068080224b0fe4688036080ccd10067cc80520800d21014dd8800616d2bc00540806bef0193bc806025f38c000c2e743c004408006cd002d8c8072080af6d000cb0803a0223d400fc080025101adcc817608e3e8041a08002870293d480280855da500009c8074080285d008b3c80280c921c001a180000d41de0880660954a4003a080e77f000258801e565e3c002a08017d51268b88032,
  0x8012af00392c8034080a3f10012cc80c6091fa7f00003080260808461001784800a08000671d7bd0802a080268f000624801e089dc0005a082c07100020480b00b8246b00000480d208020fb009988807008095210036d8801e05a8ac003c13cfa4005c1a8d2c000c080050906353c8058080085d00453c806c3342e4003e080b46b004a208222093844025808001e701111c82dc0801115002ddc800a0800029080002b2dfd21000c03fa380008080163d027cb880dc080006d080008b088e0100546fc6a80032051c94002e08034c901dbc8800c080050900558080020801d3f0041bc800a0933c6100001880180803a670169f88096047b8c000c04ac04012c0800ce3043d64800818163c000a087bc17000198805c0d4440003401a20800980362a801e431e1e00020049de0002a08061cd007924801618cf6000060812961000fb480080e2de400400286ec003c067e0c0020,
  0x1a5240001c041e68003806a91800340f2c1001e804db60007009a380008c08410ed000118805a52ebe40016428a480006080eac5000114802008083e9003f3480040800fa33094ec801216bc9000144350880046d25b74003e08000a708000c1335d2102400803ffd000e6082e60a1ce2700000c8042080003b0432f0801e391d64004a0551c0001c08de0470000788014080078b029c208004080028724802880720801069003edc8072537030005a0800a311d001c8024082cdd100081c805a04fb60001a0800595006044804e01b61001aa11e00c018022dd2c006408039950199448042080103901d730805404ca88000c312030002438515800ae6a512c001a0803335044318803a0800f3100aecc801a0800b23006cd080820986f40044080c9df00284c8376223cf8001e05d6540014082bd4d0006c480160812701002f588002,
  0x8001f7080037101ba3500dc089e7400aa080217d00632080ac08007ed1208e8801e0807a6500138c802c08001df0079fc80160800dc70a85e8803c0bcf70000808056b1000740808e039ef40018081c6db000084802408000e3d545e4806e08f7add000050800c6c992800c013c05801120800e6b002c1c816a02f6c002021d78ac018008006652964fc80681b094c00d8bb99ac005208000a301b46880120ad87400842af42c019a08286f100011880b8080085f024708801a0896b2900008c80b404fb140022154d880042080224b070e548030032ae4000e0807f8700242880061ac914005216aaa800301457e8002c059a80007608000efd8f48c80120802b33005a90800e08007ed053f74807604aad800620520cc002a1207f000caa293540006125a300650089b30012c3c7e2800040802063007b90800c080016702d438802c,
  0x5410d40008243124003a09b6b8000c08003c7004e60804808001fd00d7108008080065305860080521000bc000835b94c000608019b1062240803c080d0690017388046081f82500086481282f0fa403340aa0c400240800b990a9f74800803d5dc004608177890002a08084080dbf700610880500801d71008b88800c080014b0eb360802a025f24002e08000bf08004d50478b100020802e250049dc80fa32ee78003ebdd08400ba0809cbb000e3882f80c49c8014a082c2df00012c801408004550282bc8048b6d25c001604806000260819cc3001294800a0800713002280807e0803eef0007ec809208009e3413060803a0807edf001b3c83020800ad900dd9880100801d5d0039d8800202b3f4001c08005cf004674801e14de7000500a2860d00001080040805e0d001cc8804208008690e2df4807801f344005a023e80010408026590112e8807e1ae78c009c08006fb00a0dc81ec,
  0x80223900086c8004081d60b0013bc80020800283080058f00aca90070ba400800d801a088002c045580012c544bf800160880929000054803608034f101daf0806e01ae0405e8080092f04066481d83b2cec00660800cf10092e88030080035900943880022645d4004c0800d871e9bdc80320ad098000c9f1390004825a7a000100804e910003c08020130c00002a080049336c50c800a0801df9197ad880060801a1109ecdc802cb20d0c00040801813009294800c080150b01a694801e080055100c73880a40851613000070801e080118d00d6cc802808457b1000054803c3ffc6c016e08008bf281a9080c20808b0700a9ac804e08043370301d0809c059048025c0800119475320806e44d904000a08d199f000030823010885002ec19c1e8005054576800541d39300046356a84001a0ae01000461db6a40018080df370003b480260c9e080016,
  0x83ae190002a883ea13007c001021e7e4006608c2f8000e0817d0d001454806a0debe8017004f1680028080018d04c3f8803e08daea500001480165f8fb000022c08dc00580820d400324698e8000a0801b8300168c803008004c701c6ec801e137298002608003ad07c8ec800a09bef2d000018804824a8d8001e05b5cc01080800905684144802c08005090568cc803408045a3026034807814f1cc000e2f356000600810f5b0019a0801ec912c4003a08071510062d0801a0801d5d0093a481aa5c028800645f87a0019801f41003de3ce1e40014149be40174058b74005808001f7009354803c080263f00239480b60808735013f108016038c6400380807e7900079c801e2055b80004021c30005008000970a0510801c080c4f1000348809608006f100e7cc800e03a1300030072710007808000e5080017f0663410066,
  0x83cb83000438804e01a46c00240878a0d00009c803c0c9b4c00720800eb9001488800e0803121067d24800a08004c7028e48800c33e7600078036c3000500804e530003d0801008013c3017bb0804e03eff4002a5274c00002d86dfc0030080fd4001c0f132c008c939404007807efdc003640b77000060800d87005804805e0801609006078806e1ba1740498080b11f0001b4820e0808b13002dc08060080119b302a0080840801da7005958802003483800108ad6f8006619616400f80806b2d0158ec80048f817c0006228918004a61480c00040800d4f48831c8068080060701271c804c0800059bddd9480cc03b274004808029a701ca648062027b080058080079d00acf88026236c9c000606781000a601e21c00440800b3f5bc864802a0807c6700a34882640800ae704e2208028080085302061080c805470000e4,
  0x296c2c003618f550019615e5d402b208000c70800515017a010050085e57f0002608466cc755400020a2b173000010803014dd90005e080063d0aa25c80080805363035504804c0a4f3400d208000bf080010d09dd8900b0080161b0075e8800408019a305c04080862ba12c0010080008303912c805408017632cb4ac801a0800de51cc8f880242f8510005e59922c00d201f47000387b2a2001a42be368002408003df0800617006771000a0801a87085f5c80320802f4b0a9df8802a088840b00001c80280806305011964801218c630003608094b5000ccc80380800241006644802a080010131666080600801d87025f60800408011a500100880381092e8003c69e7500046498d2c008c211064005a04d6780318039058003408031430012008024080271700187880240808f8d000630807e08000d30afbcc81e2080051b080065b00329102b814dbc000882a4710001e08070630070748006,
  0x80aa95000218804097fb480006086b94100008480545646b4002a4e39f0005a94de8c009e080003d08001990ac0c1007209118e10000448208080228711ab04800c08005d10026f4804401c9f4003008020fb0c0b0c826e08000c50cc390803857e3800048a1d0b000360b1614006408073f3004f148006080088308008dd001ef1003005f9d0001a5f80640054032d040016259f68005a03251400c003bf94003e2336a8031008027c5007518804a0e692c00a20adaa000580800049080006506d59100060800737026ff480661fc818004a3f163400820804f2d004c80829a08002b30a68248140080022dcd3b4c80640512340066c604c800320800e1d0050e4809479cd7c00020805a01004f1880240800b93198920801e0808ff90059fc80160800c6d003f488078176f88003208013690116fc80220800059080055d02a961000602010c001407795c0018,
  0x4590c006808002b3083d1c801807364c003c0800e3b71a3448052080002508000436f82e1000208001b100cd94804805311c000608006a3012d40800408190c10000a8800e0e701c00100251c40452080018d122cf88012080526100068c807002916c004401e5d4001016152c0018221a24001a023dc8001803d3a800d604d40c002a1fdc88031404e0d0009c0212f80040080067f6336d8801208031a90038f4800c52f2fc002ac580080042091fd2900003c801e4061b80002257a3400660803aeb0022b88042080083f04cc0c801e11a4b8016008014e7340d5880380800859db72288016080163d1b2754817c0801e9505c4f480360800a2199fa8882f80801a6b00faf8801a03046c00120800e7500ddb0804c080025f1d719880440805f47009910807013e630035602057c003410e8ac006c0808d0b0010ec804a0822d6b000b50800c,
  0x800133078da480aa083c27700016080100800a61029dc0800e0800dab002af48016412f0800c602b35c000ccb1a740032122d70001808016f7000ac08028080e7fb00309080560800b9300f85c800a0803e2f01e0f080a808320db0000608234241db8006c0812ccb001fe08068059ed0005a080453100ef0c804c4513d401ec76a60402e208003df02bae88014080033d0800565006f410078080037337c5d0802804d580002c08008f9001a7880420802d49002d8c803c05cef400303c8e6400060800407af07c08004080ad05000a38802c0803d79001f60802a0833b590000bc806c08030710531ac820a0802c350066e0810c080143303010881680802a65002118804806406800080800f7f002c18800cdd1280002202fb4400660802e79002a30801208000df02249480aa02534800840809041000b90801e08000b503ac3c802a140c60003c0806c650010a8806a01edbc032a47724000a2,
  0x20bbc002a08023bf0402488054080611300027080b608006550066948232080032905808080de08002770d734c803808003df016f1c80360219e80006080096b08221c802a080041b00396880ac3fb8b0001e87f6e4005419248c009208000490e595880642deca00102080102b004a6483f808016970570a480186be4740028080149f000ad48044508a5c005808118c70002c480b608c112300002880de63ff1c001c08015f700af8c802a080094d22b300808c0804fff0010d8801e7eda2c009c0980cc02ca3b6fe000ca08007c301964480060a1f4000480800071080040908c0d1001a4a968c0042072de8004004f5480014080b9390009d0804608405400386e5c3400a01939a4024e19f5e801ea0801ef703815481be564b1800160f8c1c00120801271000ca88044080059300547080c0b3beb000042386f8002c08035ef002ff0829e,
  0x83f11b000048807a08017f500d28c802808003fd01aacc8014080715d00e4d4807026241c006c284de400200322dc001c3968f4005c08004ebcbf3b4801c1e26ac002a0efa1800240801231065580802432ce38001408018f501b1d080a80806a690183408024092d7b900003880520b6904001e083f62f00034882940b9190011608070cf000d3c8034095c7c001e080064d02e0e081580801471007d30801208116f300010c807037c284000809ec84017a08516550002a880ae082b0c700009481121cadd800780801c4f0053b880360800dff0045fc80260800f25077ec080360801a2f039424804c090074500003c80b6184bd000dc0840775000318803c1b0660004808004ff00a2f08074269fa800ac06b010007a080030508004fd009d8502168d1c300144080c8e700231880a80957680022080123701f0448006084a357000078805a080098f0259a48054085531500018c8030,
  0x80485b041504808a08000b3080051501d8c10028080263f000d50823c0801cf30008f881140f8e3001f208097eb00ad74809c09386b300002c806cb4a3e4002804c1ac04400800f7f006784804e08e5181000010804c2383f8001810abc8003c081dcf3000210803c0800ae5002958800e4303cc000a0230e8001e697794002408001250bdb1c800c0a943400480802da10007d48042980d18017c0800373021ee082b60801567002bbc800c08001f700afd4802608021f1010510800608000df013e7c80600800257008f6c804c080065b2dbacc8096049200003c08101bf0035e8800e0804f6300367c80360b8300007c0841c950000d8812e0801ff304b34480300800f4f01526c8082082161d0001988048ad497800240839c410000f08032097b2fb000014809044b62401c804f22c000cb4340c0034353e4400242ec1c400ae080041b159fd880c210e5a400420308b003c4,
  0x84b34000203951800120800089024cac8004080443b0209c4802432a29401082e0f1400780809caf00045c809608043b500409880e00805747010718806a0801e01010e9c801e08017f500ad5880080463d800420e44f400243fdc24002208754a30001088002268f5400480810e2b001174801208009050095b080a019a5500098080159b00c5c084cc0817b930001688050092ab8001c080006b08002bd0550b100740802e2501fa4880180806c29000328802212684c02120802011000bf0803008024df00f910802847d420002a02f99401880800653003464804c080cd93005b2c80180826dc1000174807403f2b40058085977f00006c8048080069d004f7480e6066580001808078ad00f1f0801c08000e919ab08800281b95c006c07fd44005803c21c000814f1d400220800e3502872880380816d330000b8802a21e15c00340803a67000edc800c080151702d8948050,
  0x803e1d02ec2080683a53b00088080246700078080cc030cd8004a36fdfc001008089230125f48036081c5d10000a88038040928000408003137b6d5080c00800b3f09d17080847c5e5800060833acf00051c814a0cc91800660804e3d01cd7c8026087fcf70001108004080689f004d288080080123108d568800c309fb000be0800f530027cc805a02ff40018e0803dc900af64803c08006cd00616c81a20225780006667b6c001404fcdc028e080465d000c6880e86c6a38006c0804a23024b7080181a94c00020080028700928080180801229001a3081500803b3900a010801c7e4728000610f794001e02a27003da2805ac003a0801b2517b5a88062071714001c01bdec00061cfb000008080083f0049f0801c0800167018678802a12b5a4004808050a1005a84805605c1e8017204520400a822319400860822f370000e88076,
  0x804ac501a250800e0773a4002e0800a5772caf8801808015f72916188026080013301a234807807a74c00400818553000f6c80144e45140028026f64003008003ad01d724803e157e68002407d230003a521934000c07b9e4005a080167501f770800c080042dd5bc28801208001d301a0048008276484000c086eac003c080007f04789c805a08000bf018ec0803c41ff78000a051414002608596b3000088806a080c8a100222c800608170ef000528801e42fdec00d20ab5b800260818b590000c4808808034190098c480060201c000480807ca300f4508050080077964243080461093a4007a034630002e09011400480800577069f24801a0fb7b0007009759001ca080744100074c806608003f5024c70800a08043af0052bc82de08242bd0002608396080201d0110b4802402354c006a080399b0017888008a131b8000c08067ab000e508088,
  0x800af300a58c801e086dea900011880040801669002460803608004fd002cac80de0544980012080120d0151ec800208030df00695080220800ad9559d648044d77bcc001208000fb08001c10208a1008e083ed470000e48024081eb150002dc80740803f3702abb48028029fdc009e084bc550003f8803a080017f14849484c408087470001f483a00a5d47f00000c8038591b140058465e6400300800b29063dbc802a080058f094248802404b630008c459d58005a02c684000c0800fe9004d44804e4468f0002208001999320348002080152500a688804c08000f101ee10800204a3ec00280845a6100014480080800d2131269480360802dc5004a80803001d2a000160800329329004801ed3a058006e08e36c900004c8022080136d00580880740a8f5002162e7b0c000c08018b30e9c148022080260502eed8808c0425b006047a52a80042080157d08082c815c08010850b1fcc801808168dd0018b48006,
  0x800c6d6a2c7480460a24c8001e44d264008608005ab0b4c2080100801867067140804a02422c000a08108c1000eb880a274c97c00125fd09000021aec840136080004708cc40801a08001bb19eb14803c0ee5d4000a081f4dd0007808078664b30023408006550025c880e0080016f149ae88070080259f08419880fc14e5f001140529f8002a08009050221dc803037aed400020808c4700acd0803c01d85800fa08254d700029480a403d2dc0022083240d00010880c008002c5024b58802650ba3c00a20820a950011088070080a7c900a0388032080026900707c80480248d4000602aaa800520716ac006cd0e774005a082101d000258803c227d600032080031d006964805e080da9f00150080140800125080020903d4490088099c7802d20855040150b3a22402d4141a8c005c046c24001e080033786577880403bce080002,
  0x3529d400d88ca7bc00300803d91004fa480020801ee3001d6080a2038d94002e08000e5099180808601e19c009c0807d330019cc832e08000890c7fe081d408002e70222188044a23d1000dc080006708002090bafd9000e45278c000c14b18c003c080163300241c801c28be4c001e0948edd00001880560802653000f94805a08012b30019d8801e08002690b797c80060225d0003c0fca78007603146402bec1a730001808071d1013da0802a080076d052bfc8012528a08005608006b901b1c4805e08199270002408020033400001209006db0000348022085c380074080074f587dd080ac08e40e90000788030080c4d3003ee8820061569800820800011080015b0e219500200eb71400420800515052e108006b0e184001208002e75d7700804e199664004e404a080084080e0f3000140802a0802b8d0b8784808a083af510001b8813e2babac00728660680222,
  0x80092506b81481082a630c01280800713003b24807603cf18003c024ff0000e080004708001c12a874d001e08004e10924988046a5a1dc004208016db00a4e88084080033d50a1e0802608001df0112dc8064080332b0013bc802a3d2f4800660800b1b002de480b008001f33a928c809c0800199080026903f07d0024915884006608006cd0d2e00840202ce9c000a01cab804ac3e0bf0002e08006471208048014080007f1c50ac8004084b98500008480189caf8c000c0328d40030080031d08005cb0067ed003209de58002a60b24c008219a8200008155330000416cf9800620801fa5000e248016029c28002a082711300014480180800be901ee1c8036039438004208006554629e4800c45d83c002a080003d177738808c0945a00070030cc0018e100015d0722b4800c27548c001014d4440096080017b00ec40800e08010f1000de480820800199011ca08276,
  0x3bb94009c0663f4005e03ea180170080152b17c9d88054054050001e54023c00ea022ae00042084eea1000034808a0800065030f68810208f674004808000d308001af07571d004c0800dab01f974800605c7f0009c08000a708000c10be66900540802dd30007b0805a08001b11ac66480060e4cf0001eac7ed40336080359901a3588062080089bcb357c821a53de7000d2077814001a1139a8000a03c1bc001a8df8b0002a1a6ccc001c0806631024504815c0800287008ab4801e080014b00ca50808c0801d3f0031b880360800bcf01376c80ca087b2800240802b3f000a508008080c1190011008006566914001008d5f4000281e0b0002a0802a83020504800a036a6801ac0802d49041c50815c10d948000408000df01845080e61be63c01260831a3b000068838e08013c30043a4801405e6e40006080c70d0080c8803a01fd640030,
  0x52b4800080647d8005e0805eaf012ce4800c7179fc0056080136712a1d880121668bc005406c62c00100801591001a34803e08069f70006e08012c28e5c000a05e1b80038080803f000368807608009050cbdb4804e08001a3041550802c08f27c100003880b2080972b0009b4844a01f4a0006c08045f70008b8808402e2c000081e3b3000b402d4e8002408000df011600800608001d319d4bc81c6164358014408029bf0955208032080048b057484801006c384000e08000bf01b040801e6449a4001e0801a7d0009088132031fcc002e7935d8005a080262901f20c803e16ee08002a0cc1225000004809a08002d7006030800e0801087001ad4801e05b7d800840801c09026a50800602cc5400180800b3f0239148030110b540024033c4c007c08008bd26519481f208086b30011d0815c08132ad003fd8805c0806d390067c0809408006d3004ea88176,
  0x8e639b0000708046466a34001208000ad8f77808008316f70003612d06400780c538d10000048174135f0401f0081187f000e4c80b4027024000e08000fb2663788004061a400032080003b06d0dc805e0802665009720803203907c038e080a58b00156083540486a80008080cbb3001b3880065b3d140024258a9c000a02e500002401a0b8000c08005a7cdd0a080240800ed1001a5880780832c630001f88014080058f0070c08024080021d08003290096b9009c0800301011440801e094724100001482fa02d0100006cfc5a4005208015430c40e08030050880001461eaa8002e03e1cc010a08012c11dd0f880342a1c8000240800313012e28800eca525400340803fad000ef482ac0800bdd02c2748278083dbe30001048012774d8800240803899001c0080821b1d4c015008028d908d7d480142830340040115d4c0096080f4df00088882b8,
  0x4696800380897f80022040b0c005a08033b907d22082248d88a800484b9a280016857f1c00060e70900020080955f001750803c0a028eb000008834829e0d80016078ccc00060a857000182623e000cc980598003620262c000208000bf20205880ee08002f9222b7c80b42976b4000603a0680002054844005801c26c007408095b10070c4804208017f3005848806c0816ef10001108040081368500015081ce0803c9706a0bc80620448d0002a08034d301b52c80060ba95001380504a001420800bf50d6cd480ba08000e52769d880140800d2d0020808012aa1f1400421aac08000408001b10800301008791002408000c70170b8807208188410000e480362665c8004208000bf08002bd0bd4ed01680811d4d0033e48452094540006c01c808008a0345bc00d0511e9c00600800427023de48060038f040002,
  0x4db7400080802f6f018fc48048c3a5940024101a7c001e223b3800240816d29002de0801c2c686800080277180004080371b00e6708072080035904404c80d261fc9800063c048c00540acaac00ba0801c4f000ea0818c0800c730217c881ac080930b00e4d08420a36d50000408070bb015618801408004070b380080040b6688003e14077400100801e1700120c800204e1e8002a09310fb00002c800a0342f0004e9864b400420817b5d001ad08024080b639000c4880687a0ed8002e08230f9000aa4805002393c00b80812725000b4c80960802443011e2080b408895c70001388014219910007e0800d69048e9c84ce4df258025808080e70002d8801201adac003a08019330098d080181c8780001e0978b4000608008bf0028c880624cdc8400346176dc000c9886140042080025916dc70804a0800d0f43de04800a,
  0x80551b00ab2480aac8c158000c3f5a400006080529d00a654800a0801d7100762080a8117a50000e08101c900197c800c32156c0024080103d003fac80522dfd50001408000bfca2b088084080059300430080180466f00072080006508001516334c5012c6c4ed4002e080c7f9000198802ca0bb200010080033d18cb40803e2b8be4000a1542300026795b3c0112cc15c000740800e3b00977880160801bd70123cc8002082fdc700077880c40800e8f6e9fa08006080275300129c8134022184002a080244104d858807c081f0b5000420809c041b38010a0de88c01484e60e401b01f84d4000c08002a50378e4800262c9480012081bfe30004cc802a0f4930002208005abcb8614804a08027730245f8801c08002e719668081762e579c00600998eef0000148094080083f010bcc802ccf42a40502aa10f0009c0809401003d68800c0800f4d0ba600805a,
  0xaa2fc0024080abaf00215c800a08001195680b080142a645800b20801c99009c0c803c05d24c004a080052903aa7882c4080018d068dd0801e36aed40462047a5001e60800a9305344c802e0800e355cc8c88006bc46840026055e500040080018508005ab00b6710060080003b08001070470d1000c082f1f5000078800819a308000a082f6d7000054800c080028d0152ac80480807b4f000444800608f6ebf0000608024198108007e080002f3d253480268ed1d000160d55ac003e3dd198003a2e24440212334cd001628fedec0064080160700de3c807e080017552357880440801445001dc0802208000652dc47480b60800d2b2f3ad08088075300008c04e63800040fb520000e0801069007da4843c3295d400d80800f0b009444800e190480002a0811401000734800a08019ed008e688018039bb80312080055dcd1fac802c0805db901eafc81fe0d2d300022,
  0x9ee26c011c11a70c00761b666002964de8d4004e080148d002be880640807075001590832a178284011a022e18003cbf6430000808000e9073280802a069acc004e08025730070d08064080004708000ad16b3190050365858001cc196500018080cca300084080200800f3100728080062bee54002a0800c61004120801e080f1fd003784803008025010722a4805803e67c000c0801cc900146480082fa6f40024080017502665c800a08083690076b0808608000970681d480600807fcf00028c81c2c42b000088080005308000fb03b79100800e0d1001f608011f501fe3c80441f50c40036080312d026530821a0826ad30000b481ee193a00013c08006fd027fd88014080fe7b00406080040803c4f009c78804e080808f003cfc80503c6c940012080ac370003e8801814123800766b6f4c00b4080125f05169c802a08003a1184ce08014264c6800940990300002,
  0x82fecf000a90814261a10c0048226a7c003c10e57c0014082d38500007c80c64fc090040e08046c9026d9482fa08054fd0019a0801c0b30e8003c081cd4d0001b080382087000040081ecc70001808018080002fc826b0800208da64003a08037f100b3e88002080489b00284c802e50a7f800cc0800455ce06a0802c081a1d30015e8802208011d702bd64802a3bd690003803d1800148a8a1d0001a93647c00285005d40060599dcc000c08000673bb194801208005c93a8630801803a2c0002c2b259800c4080075508008050025e100d8080022d51b67081f20808c47002a24818805b61c012663257001c21d666c00100800b8d02978480020f8fd80030081afed001c4880300804ed1015c688010080ebab0001c880180802ab901b31880023850040016a3d3e800a87b8298000e080022301f33c80b249c1e800a2080007108001150f834d0018,
  0x80006b0800125048f0900120233a400427b6850005e06b8bc002a058f20003008000e9c48000802408092030002b880800832b800700800fe9005808826649d2f40010080136d000c3c80780880440086bc53300282034184002a0769280028080003505ebd8800616871400866781100058080028397f68080c6066984002c081a9f90008b480280cc69c000208183b30002488018080062b009fe8802a0800c739e26cc814e2bc5d800920800bb95de134808a08028210abdf0800c037b68000a08009eb001cd4804807a43c001e08006d9025db8818c08052db0173a082664e40540288653b640112080327b003720803c0801867151518809c08001fd0467d0800e081708700029c803c07eed400780802ba9003164802209996250000188054067440002408000a72920c880140802b69006e90807242979c002a089ae8f0000f880240800c11013ab08030,
  0x67fb800400800d0304d388800c61f08000320801525016c4c81f82d6d3c002e598170002a080010d05c64c8026080008b2ee7d084c8042ee002e8d44f50000412e4a80084080f7b1002c40802615245c002e089ba1300004880547ab1d000420878ba1000084802a0800acf002508805c2265e0002415e4980022080121f001ee4800c49413c00540857ef500014480321753f0002808002699fbca080cc147df80008884ed800400d4838002608004a90060c48034023874001e0803259007c088014080ba7f000260801c043c98002608002bd0800329008625008a0617780046082036300024c81100800d7914565480820844023000078804809b8f800aa08050d5008d348048087532f0000d4828e35ace800be17516400e60800d8b001e808426080291104dc748004087443b0000fc807e0800985006270801e080026908004b100bc35005c74cc840012,
  0x8012310012f8800655741c006a08000c50141a880d20801337002acc8062d0b350002808000ad05dba080020800b8d1d8124806a08007ed1408988014bf3420005408190090000988012386704001008009f527848480240253ec007e2a2970011c080032b01c0b8810008001cf08004cd0116e90026080146b19741480109993240008080686b002c3c801c080103f00288c80360902ab700001881760c440c02be10fbd00034080637d01ee58805608159c1001394805e0801de10025e0807a02a394005a0801a511a34f8801c03780000601fa640022a7164bc00840807dcb0005ec8006075418001632ea0400060802c59007860800c0800aa914e7b8800c1bdfb0001e08129d90000fc801208000a71c0c50804808000f10e0b8080620800bcf00da5c803c092c8400f4080692900054c80a8080169300282c800808000530afba4803a080b1310002b8802408004b1016d408006080007f20e4dc800e,
  0x8152470019bc80363cd1b8001208017f300297c814c081045d0001ac80a608011811230c0800c03abd800120801ec50c8124801e080c313003498801e3faddc006843b7c40028265c5c01c422ada400e2080002905ad2080b608005270061cc80281ad93c00020803e630037608058063f90007816e840006208029ed0133e4825c1bb6dc02944b282c00360800de700477080020c0a6c00220803be3000ee8800e881164000408018370e724c80022a57400024095ffa70000288054a38890000a0801f75025e2480ae08001a30824a081100800dab2bbec0806c0858eeb00003882aa08027b901b4a4803e08446e9000068803c0b8de0002a0800e354faf0c802208016b5002ef8806e02f4ec008e08001334d4f90800e0b4a340010080015d04a574801208001bb01f1108054080009d274578818e08000f101bf448400b0685c0054082c5c00381f47dc004e,
  0x80ca9f0071f48030c355bc003208058c1000760800c08679cd000058801808013ff32d2a880600804e5f0055588100080b6830016f880f8849f38011222d8ec005c0800c9108e21480600c907c016804d38c000c080085903cde4811a662ad00040080008b080010d1478d100a4940d3800760474b400323168e8004e0f1a24005e0732c00012080045dd2be14807245fe88006008202750011588036080247d03272480780d260c036c58401c005c08028070008448190080329900a4048062080065500593881084e4bf8000a080bc5d0051b4809c080151f03825c800c0fb3dc006208072cd016d5080ac2b66080024da2cb00020080268f0064f080540800125080052f015539011803f4680044041530002e08000e9455ea4805c0802ccb08e094804608009770249f0816a19da8c00840ba5ee3000004823a19d6c00150080124702486080309a72400046,
  0x8005093f87d88006029184003e48512000660802e3900054480340804bb501482c8024080008905d3cc804e24382800140800a9714ffe08004084780f000048807a023aa4002e0800a6705944880122f65140090132a5c019208004ff008b208312080038b080044900de6d0002083bacd00008880a25ae06c00b8080107b000e1c806642da880030021738004871fd18000c081ad490005d0802408005f305ce3880e68bc24400d601f6b00152084b1ab0000dc801e08054530159508054081268900071880180803a03000a4880ba038a5c0046058e480026083a5af00047c817e0279300014b60978001c01af700014d4b208004e7f727c003c2af74c005808024d9011ab480ae08025f900382885100981d800060256bc00ae08132af00060080422af984000e08004b10fd9a0802419a6d8004c0801bef071e80802c0808f530052788082,
  0x802a01003118807e02e67c00100805c090293dc800e0801fe7059080807c0800ec301e94880e622949c003a0804327005988805a163f8c000c08003b901aa84804e08001c9015ae0814008099fb001d608250081569500024083680240d001442dc368001619260c008a1a27e80018080032b0075788060080013d00e0b8801408031a9001a50800a0b3a0c008c080152b04f5f4805a080988300dd3080ae08012d1002ec4806a180001792910080240838bbd0001f8801832ecf8005615844c004e08019790550c0800a01ec54000206cda800d0084f9a90002e8806e0800ed500bd1c80480801a7b0010fc80040de99c000c9ec76c005a4ad468003e1a97c40012090fbfb00002886f608015910015748246080048b02ed50800608b9e7300001480120d0400004c08784a3000048800608001a3019e9c804e04dac0005a08004cd011b8c802c0800bdd0238dc802e61c9080018,
  0x8008a5001ca8802808046d300082880120a7bd4000e0a944c3000008803608007c3042a848034080059f00f74480c00800dc9002d0c8222081092b00021084264bdd7c002a42e3100030bb73d00014235a780018297aa80064079a70010a080006d0800199197ef50072828bc80036081c67f0001dc800c080073703352c803c054c7c00040803c1f001c4480080803b1100d60c80c61cfb88003c8ae300000408005c90031c880141f3e5000720801d09001dcc802411b094003a081fb7f00015080020804c7f00064c804e080007105d97080e208001190162e480900810e17000114807a08000fb036e38801e041a1c025e08022db0c2ec084f808eaf9b000010803c78b348001c08634330001e0802a080232f00eacc80f217f49800e408002573b1ee0800a080f0ad001e248024080a7150045fc802a0811b81004290801e81063c000c02d144000201abe8000a0803a5b05529c8026,
  0x10677400040801f39000f8480180801a6902b404804208004253aeb88800e08017bf00367c8048082f87900017c807648e730000c0805323014898821208003297bf8cc810c05744400747f2e2400d6057438007e08001e703459c810403b8b404c0085b94f00003c80021de36000160800df3025be4802c2bd864002214d678008c94b1c0003c11a278000a210fe4007a0b29400040228cc000020800071080009d79659500120800f53001588805e1045d4000c020244001208000c70142e0803c0871c800300807ed3001ab8803e053684000a0feef8003c0800067141240817c0853d0b00017882401a1d4800de080024b874664823a8b9a48000c08017b304fa80802a08e9041000044802e0800599080089b002a31000e7db76c004008001c1054fe48048080576d001d4c80d2080032b005a00800c42eb98005a08046430050c4802a0294600044,
  0xd20304000a084a3800360800a978e0494801a0800c25177d8881f008006830800713002f5902e40ce59002b60816f9d002b44801e0808cf3011c588014044f800040397e00005a097e84005608010f10381e08006080064703dbbc8036080fbe3001648804e048cdc000c08018670281148088080924700029480300234e4000c02bf5c0090083726100009c8012080289f000918803e0800e752fb9cc802e111ed0004408026b3002f488046080a8a900054c802a023b68008a1f542c00f23c95b0000a0801e6d00c24c8044039d34005451410c001c05ed9400ea080119b009d20822409e2d8055004ac5800203bedf80010080e14f002058807a05f704002408011d101f9948016081d70100087080ea0802ff506477c806c080158f03fa4480067f3b78001a080025901e8cc801c04580400960802c9301122080802e7f20000c1525280012,
  0x8447dd00008880100212580018150498002a321eac00bc8e104400c00809d5b0024c4815c080076100533c80580c34ec00020811705001fa0801608000ad01bbf4802602214800640802ba300e5208524080023b032368802e0c3ffc005410000430700d4801a0a9b20009609e8b4005e080009d16b91880a40800bb7009bb080580800cf704ca408086032164000462f31c001808004cd1a3a6c800608008290fecd0803c01cc3800060800a8500219c801230fca8000c080275f00b9708030080751f00e550805604b31c01da5ca25001dedbf024000e09d9083000008805a080058f00c43c801c03de0c002608000df01b9e080b802de7000ba08000670f4614806607da3000e653bc0c002e0831d8002408000d3286bc0805664fa8c015c08013810c7dcc802e08006d900e400804e08af6c001e0801d89022fc8802008009a30712e8801e,
  0x8215470000a880064dd7bc00c801e01404d2d10c2803bc805d9000521f55ac002a08018e5065ad8805408000b50832b0803c68ddf8000c20b200004a08009a907ed8480780804997014cd4802e08000890418208008080c7070001f0801e33f304003401f20c00480a3b0c000c08c374b00002480140f247400180800bdd00a9e480220802ce9021ee8801e080534b00d314800c080051700fc9c8050088fc4001808526af0000ec801e08048ef0004e88046ab3ce4003208000890799b88114080c349000d30816c080353b00d1e881da0800463007a6480022248a0000430e9880036b70aa401ac080038fa9b01482ac01cce4018c04a9d400ac081d95100008480145c750c001e9bb808000c15e6f0002e0802065051504807a08024cb06044080100809af700036080660355d400780800c9d85f7dc80080dd9ec003408002c541a1a48002,
  0x45d2c06e410f3a4001a080146f024ee080243a0c78001c01d460001e11db340006c47928001e04704c0062080028708003d70085a900600801d21004748804c08000950a83c0801a0cad3c003475306c00240806449002c7c80b408d81c00060886b2500004880300864a800081c2848005808000bf4525088084024cc00008217090003c08001bb0172a880460800c5f00516c84f208004630037388452080023b02c07480043761f4001a0386a8003c7d0d700034070bd80060080018d09c9a880180813c0f0001c880200800b47002498803c08005c91f51a0801e0871eab00005c803608005b300a598800c55cc60000c0ad0bf300000880060802d4d00110c8018081407700010c806a080033502a8e8803208004272b9a0c809a08cee00002d995dc0004080364d00a0ec8060081a59700018c80421495b0001e08007ed1625c480185e5f6c001e,
  0x2856cc003017a294002408687f700009c81827b581801da512134002804094400724a274000020800a850bfedc80305ba344008e08007f70d8cc081ce080029311e38c801e08015290101e88050080130d0019888042080157d01117c807eb73d18004008007bb005b388038080061100383880100800043080018d03b08900ea14bd7c00ae08b0e43000018807a7d5b2c000c0427f4000c387a6c008201d5e001e8076f3002860800b11005844815669d188000e0800e9b001fb480280921fc00080d480c0024080a29b00bc2c800a71be00000e08015b5004154808e08007d312b1188032659dbc005a052c30004008105f1001bf0801408094e700b1b880160805a0d0007bc805405e29c0014049054007808092ab000434809042de4c0040080120d005a2480320a273cb000008802804c9f800ec04df50024008056ad000f70800a,
  0x86580f000088800c18d180002e0e388c00980f77bc00522851b001023e5e6c009608003df0082e0833c080014b4bd09883f62c08d401140804faf0015cc80440fb59c000608017bf034600803c080006d08001910627f900240800da300eec080220280ec00269ba4d000062f6ecc004c05397c00560801bd903dea0800c18c578000a03fec4000c08540b30000e480060800e2f0672f08026064d9c0048080081500319c801c0800a6300ae6c80e008058f90007ac803a080072700ac0880fe0c2d640288080855100dbac811a08010af01a49883420802d6100934c800a0800a393e895080380805c1d01028080966b3404026a89408000120cfddc000a080042d96bec880180258a800120458ac006608011a70a9ea8801408003e5815c0080045dac08000c080296f0171608036080902300048c806c1aa38400389e6ffc002e0800ec30030f0807e,
  0x80110b029654808807e654007a9c51800094501ac802280801ff3035688810808002f50311b88032080a56100055480360800d2b005fa880782d2b7800061e17bc008a08008ad00726880460804d050299c480803aa8f400e408011c325505c8004308f34007e080085f7446c0801e1c797c00f208068ef0003208028080098900fff080541cb40800440346a0005a35029c00fa080052f03526882300801b23002d3883c6080152901baac801609a92000320a2b5c002808005d502c93480482c43e400560200b000060c00c40046d8670800120802b3d0b9e44807e18ef28005460aa10003c080078b7be388808a082b11d00021c80860dead8001e08020270007c4802243add800988efa08006408002699dda00810e0803463002db4804e08000c50800161019f99006e08004fd0dfe6480040801bd100402c801a0284f000a60276cc0026,
  0x80018d08001d30838f5004c08019db03e79c812c0805a950005dc84f408003b9ac496c802e5e0ae800360c86c4005a080183502f08880860808fab0001dc8066080006176c1508010080030101fb3080200801a87009fd0805a0c39bc001608001c105a33080180803437007200819e76c9a40026080016f00e12880340d3fb000a8080002f08000431a9641403e021274000c081db6100007c803c2db704001c309b7c001208002e7064758803e5be50c0016080130d022ef0800e0417ac00a61424880302081b9c10018ac818a080094300eeb082fc260be800060c81ec00108f57f400140df22c001c035244001e0800137080022301eed10026084b1b1000154805808c40c01265884f8006c084371b0004b08078985da0000e042df40030043ccc003008089fb00085c802a0806faf0181d080600800cb3009a7080ae01c9040046d22f2802ae2e8a3c0054,
  0x800bb91997d08080080363b011530803008087a10004f0800c105ab800040800b930207f0801a0800611034a6c801e080181303ca0080220800ae700726c803203d7080028081268f000228800e08ed08300004c80341d20a4005a080016f03a2f08012100003b12fc6c800209124bd0000288012402584002a042d10002a0c4ce4000a080147103538880620809ef5001d748070081140b000f9c804808014a102cf94801a0853ba50000a080660800ce501d2fc801205d1100070096ab000bc08011fb0790b8819c08012732d0ae083d4080091d00ebb880880801d4b000888800c057d5000bc080346d00191880340803079000690807a2eb35c013e08002dd07c4c081ba086bd1f000054806e062630001608024dd0025d4801409dc04007e02a3a0003c15bb480046080008908002870e11a50012087c0b7000138805079b8d8007808024c50082e880700800017968ef8804a080094d00c61480ee080010f69ac98803e,
  0x855b41000030803e0d94cc002808007375f51f48002a9dcc000a008062d5003a808024080c38500031880e60800e21011264807e17cad0003010007ed0670d08012140924002a0858c1f000038801e05683c008a838da8008e193914003c42303c003208000890eeaf080120800bb70b183c80284dc40c00d40804c6700181c819c08004a318d58482e80802c410005ac83420808957005328803204ace400120807a690006e0800a08001cd00fb04800e041a70002202aa14002044ae6c00666fb920005810e87000de08007550156cc80320804a5d0015b0800610b64c000c3eee64000a08022670018d88090020c58002c1adaa0006008004bd25fa20801e08573e500004483ba2982b0008e08013f33a2fb480300801f75005e44800c0209f4000e0800ddb1d66008030151d20003c071828024a080098f753774824e0803ad5019c888004,
  0x1c8c0017008062530083e080182c9510003c0c5948002208001c92a05ac805a080332f0006c0802a57da6400780800da301efb4808c080048b08b984801e080961f00020880780864d15000028805e05efd4001e0bdb40002c0803b03006718809608002d700529c80280800223543eac803c08016c30016748002082bf270005508036d918b400104016f404be03cab8004008014d506c8e8820c080076101a15080ac1df4d80006245bbc005408023d5011d5480bc108c44000625b64000400b6dc0004e040ca4002a10000610a0e9080021110c4000608412450001408022080006d08003ad0e6d6d0008bf4f5c00e808003f100525c813408008bd001cc4807e08937030000388528033238024a0801c190012548036089da80018080150b000d3880120666fc000c07c98c005a09fb84500001880140fa660001c134d18001e13c5cc004e,
  0x81d633000910802206300c0006080008308002ef0b8561001217b2e400740800b1500925c8286100000d08000bf3700c9002a08012c1334914802a0808f9f007560804401e8a800480800a7b005d58802e081b6010000b480c0c8ceec0008080007108000c5197c25012c0a0dbff00001480160800089080015111b3c9005c080018508002a100c161003a21ed8401220808095006368845408001af1bfe408020b9c900000aa8342c007401c8ac00101683b4001809e5a4006e0842e8d000038803401d5b0022a1c546400ae3e2ac0000a08008f5005094802a726f78000e0804561000a0c809a1d97a800420582cc0158040d3c00d8026ccc00b408003fb0087bc8004080640900276c8048085f9ff00003c8014080d4e700689c805804c7f4005631b5e001181d89b0022a083b3f900059c80100800409031d04803008032d10025a48014080009702306c807e08116ad00024880d608270370002348186,
  0x1021ec002ab8f620003008000a3022b00803602e68c00181325c4000608003fb5282e880560525bc0022932658009c3b5dd000361bc9b4003077ac9c00121c7dc0003c082060f000078804817b15800140804b3100061080160800ce500813c801e036978003c08004eb0076b08024080021db682a8806608000c10a92848050080109d198a0480103f4dc4028a3aa3980324080013d0800329034c01007608191dd000c6c800e083097f0000e8807208024fb00ecbc80044b4b6c001e08008150095708024068688005c03da90005e08001195cbb6c8078189fe4002406de0c000c0a61640026095701f0000288004080029504d250800601d1b4000e080312d009388802403f200001c128b38007a18f3440004025a4c0018090b4c0068b0ebd400583893ac041c087a14900002c8172080568f00d8008008,
  0x8066eb0014748018081e3ad00030480100a0f55500000c8020a2f0bc003c4156040028236d9c0014338f9c00780814fab000c448018298e9401720800a850017888140080e0b9001648843c08014a1008be0803c082b9690001f8800c080056500fe10803c0800685003f4880186a855800081d22f80024080059552b2308028333b40002a1e3c3c00aa4079c8001e03fb24004008001610a85648026080179f149e30823a080062f02ea2480643beac4000808000b30bde848054053b1c0004374bec00c0286a0400120800d8b0047d0805408006f103c7c880b60f5804001021b2a4000e172060005a27924400582a44940006774990000602700c001a08004a90bf950804608009ad0051cc80bc3921340426923ce001bc1ce95800f008004250325488150081178004e0801525016ad4802408030cb00a5448088,
  0xa09813000014801e0802db305c8f0803c1393b80036080051b02828c805e0803469002d9080de0801567008a0c8072080036d0244b0808a080e77f0010d480060806f2f005490803c5fb098002a0809b450023648026175e68006a08008a50080c4802c0208fc00ca2800003d7bc48840a15cba401840801e4f00e994804808025930339e4800e02f1d0001808043af0270408042080345500296c802408005ad0072f4803c03b0b4001c02ef7400060800b93016338803e07b9940072080aac90022a8801e21f254004009d11c031a09bce3300000880b2111d2c000c08000d3014994803e0801e25000f1080100833ceb0002d08054080128f28612880080804be9000388801250134c0016036c48000808009890043a8801e0818d310002bc802a5b011800100ab22800360417b400300802ba50016bc802a080050b0039d8802608029ab00c04480700811a130022bc827608018df0282f0801a,
  0x7cc7c000a080329f006630806c7ad1f80048080017f080028d075739005408006cd118b008030115020001e80139c0048084d0e10000548030080077900234c800638e9c80002080228504559c802808003a19de39c802a080215b00dec0802a042fe400300800b2396d7c4802402b83c0048080002b0800067343cbd005a08084e3007080802ab02d34001a08157e50000f8802a5a2d14001802593c000a0d8a2000680800d8700e110800a0801181000cb480246cc954004e08008dd1b6fd8803008ba45700007880840bd39002cc0910da7000038805e2e10dc02720808e15000fe8827cd41a00012c186388000608001af2167cc802a8963080010080124701a628800c45c810005c080031dc68348801c080014b01a9a080181f69b00006080082903878480120de540003c08030c700f8b88036080035b080062300b21500a80843fe100012c80c88232dc005208043c70008888116,
  0x8006fd080075700307103160b1ef401c208006831312808002080041b0938ec80340807e61001f14801e249408001a58b8e4003608059ff0009b88040089a00d000018800c37d160017c080562f00b338800c08018d70152f08066bc926c006a08001eb014190804a0c34af500000480762f61f0013408011a70336f880ac080ac37002b50804808001c100ac20801a05b6e4002a080003d0432b880660800cb5004334823e080793f0021f08024714c180008083beab0000e8801208e8a33000014802aa12580000641c1c4001008114c50004bc801a080004708000b3311e61011205f90400382b6c0400164e4b6002540304780016080033d0093e483c21d89e800480818c010003688022080023304f44c802408135d70013d48036829f80001860e4300030080aa57001ef080180800727015fc08038080004908000ad03e351001ca67988001e080187d004014801a08e83990000388006c75ed4003c,
  0x802e010322b080300841e7b0000f080361600d4003808008a51252dc818a04356000140831b3100071880220800cf10131f4804a08002a5041a20804208382c900073c80420805a1100a14880783ec638000a0800bcf3ba78c804e314e98002408002e7016ef0808408004c7012e5882060afb64004008060cd01010480022bb47800363c73e4012647e8a00070480fc0001a51546400c6080006d088000800608022a3044d1c83b2080005308001bb2c63710030080006108000c1044f110020080008908002d7040f11001808016d9000a4080040804f8100088880181566a8003c093e70010a60715400660800167415870811806ae000084080bd1d000c4881d62bea24001e080177b0068f0802e0831055000114802a03cd20001e30a494000c080259d001314804802154c023008025cf00298480720800bdd23fdf880068930bc002402489c0004080106900228c8008055b34004e,
  0x800101053688801808000fb080032b013669001a09a6d0d000014814208034910009f0803808998cb0000408090754c60002e080228707f11c800e0800d4f0036588016080006104758c80360d0fb000060ed0fc000859a70c0076080340f000ac8800c080c9e300039080121416e40054083a45900006c8222a28be000c80800493753910825033c6f0020a7e669c002c04c814002406d4cc00300803c2901a96c80307230bc0040080029300dcbc803801f25c007c03b784000601d17801c4080004f0e4ec08060027700006a07f9d400261832e00088905bb0007208010a50019448026096e600004087cdb10000a8801808152b70009488032080020908004fd014555001e466b38006620caec003c41416400820fd980002608014590039dc81a808016eb006b348212080aa350002c081f6129624024298ae30017228f2fc001e,
  0x1a67b800600c98d8016608012b904f0a484340c6d3fb000004802e0c5b98022a24acdc00120a3960003015f040001c38aaf8004824c7c8001e08000f1ca0224802c027eec0018d49fec00040cbb8c0060080002512533480147aa6c4009608204bb000088802a039fbc0034279c540008080010f47e92480160800043080074f05bb6100600802be7082da0805a06f5dc00140c2a2b5000004800452d5bc0014072b440076080016f08005f30171d90030020f2802b40804f2d00dca0800a0806d7301683c807808018f504d6ac806e0df84001da0308fc00f608005cb0155e0814a21c33400d00cf5f400908548bc005a0800ab520ec68801408047050107b080520749f400240223bc000809823c00783963dc003408be0c008a09a18800d408005579c08608028080080f007cb080360800577ae31ec8006,
  0x80007f0387a88068242ed80156081a569000334808e467af00012080305b02a60c8008080059504de24801e08077d5007540803451475800500f10b80004cebb90003c06598800120439740050080008308000f128b13500060800295019f4880665b8a4c00a00806ee900092480440a798c002e0801b550e8f38803010138800a8136a28002a03158400740800b3f0018d481420800c5b003138804a080065300a6c480402beaa4000e080075749b788802e08000ef0158ac802a080d4dd0038b8802a080114504c0ec8408080112716599c82c43e08bc017a35a8b80012080009d347cac801408004073c103c809c6cb62c000663d9b8002a6db3bc000646eae80052080088301a8ec8068067874005e0a73b8005401ad00001ac38ecc000c93ba5c003a0e9f40007ad8bcec00180800bfb1eb0ec8018080c15b0032448042,
  0x35c90000608031390023d4801c080122b128034800675fc00004808001a502139080900800c1115033080680806ccb004e8080c408005650031f883420262bc02760800ac1081648801a45bf740012815b10002e0800209048ccc803e029b5800120802e010009d480548ef49c000a221ce8006c08080230001e08002080051101150c801c080064900468c80800802ba5000c34803c042ddc004c0806ae100185480140268b40054080955f003394804807491403400803e1d03aaf481500800d0f007074807e8f92c800142161700010064d70000808df80001ea5c94c0096130a1800101cf0680006080091d005604806204d488005408008bd002980802408000fb012a28801008125090006d8808c08132b500010080243f423800ae035af4001c4b2a9c015c08028070311dc817698ca80042c080877100806880481cda580028,
  0x800dd50b75d4804e08070ed0064d881f0080c4610001c8810ad1ff9c002a69d640004e082a5f90002bc802808016d3014424804a08052e500b8408078080399b0537108042027de40034085980700015c80240951f6f00000c802008036ad027f4c80462d9ab0000e080023b032554801c080011519c98c80665b9590005001ed1000c450d6d800721d3afc000ec7d48800b4080004f08005990606a1000a0808cb10007748068080854f00022c80a608187f7001b90818c057d680044080298f03721080820821cfd000414809e1da830003a37cb24000201b698001c080b5df002ca0800e4c0a740052043fe000e6059c24058208001df0125908060596ff0004e0806a370117bc80600851d91000044800a1cd820008a08015cd013b0c801e0800425026a308038080c3c7001420803454a4e8003e08097d300124c804608002a502d0308042082aab500006c822208df019000018802c,
  0x80006d027b7880341368600042098ce9300000c80202f76dc00482e989400160802ea50119a0804e080187101992c801a0557900022334df400060802f11000e4080380802e2d007b10803a07d3040008082ca490000dc8070080323501205481740801ba7000ad481520679a00418080018d043ad080840801837010f388024080a10b00126081101363c000a0145c8000e410e048000209143ad00001480221a8a70004e54021c003e0804bbf0005a88004080006b5f6070801808226450008a0800808324d7000550800a0800eed00396c8014080230b0e9a34801804ba24003c080121d003974801208466850002488042188dbc000c086ccd9000064803008013bb010d54806a0f3ee8001854b328019408043cf000520858008003d727eca080080808eb100b2f0803408021a110d178801805dd38006e02cecc00180801a7b09a594802808025430743dc801e0adbe0003e,
  0x8003b30094e0803c08001d300a2d8801208032a7038e8c8036515ad800303c9888003eb9c144000638059000e8251b200048081087d001ad08086080181d005d1c80e824f57c025a080007f08001a303154101b6d27ae400fc72f71c001002247c00180800fd90078fc804e080a061002a308030a58790003808040a302da6080420806e3b00062c803a15fdf801a608173e30001f481d80c9b64001408038990005a4806a03a470003808017d5002ec08058080f2b90002108078be40a00020a590200178080116909a0b08036081304500093c80120814fad0002a080605b7220001e824a3c003c08078d300354c80844edeb401e2091a4a5000020800a0801fe100faec80080801efd0175ac8030161144004c037d64008a080069d015510807a17aa5400ae0a8760006a08015c500192c81d00800251163f7c82a4054924008c080a3310021648042,
  0x805dd301effc8002080044f0cae80807e0800277016544809608072770014c8812a08074e1001614802408002cf0f573c808c08011450026a4804681ceb801d408006fd22dd90830808000c1080017f03ed21000441215800f8080377500651880a8080770500f448806a080677901659c80b426b56c0008031b04000608002ef77534080643eff88001e081ade3000264803e0fe240000408012af138438800820bfb8006cbc129002020800287080044900c45d00a4102224001608178df000438806c15f000001e0802a8b014454801e0800443014658800e206d64006608009850018e0800a08014450037bc8008080a7ed00091480a82a556c0198049f6c0024090d24b000034800a1805a001a00802bf9000fa0839023e6400076080011b100e3c80c0365214003c0802ddf0022a48254c5295400100800d2b1d2c4480501bbf44005e0843c9f000228800e0c86bf5000004807e080005908004070568a10040,
  0x7390e000024085ec009608040df00305080462ba94c00fe08201550003c8859ad6279c0010080024114e47c8018080007f5213348152150a40000c1247680064087eeed000120801401b72800100804b1303cd68804808023f902bae8802a080c06d00044480bc03d70c000408002e708002f901403500d8bb047c0012080080f04ef608018090e6a300003080980800eef011480807e02a36400a80804bbb00147480460800d870348a880143b248000221d2c2c0012057198006c08001c1464dc0803808014e700caf0804c0800af305de588596080c1330006f481fc08004fd009d5c80f6868e48005017d59800100aefd800180800761084c7880240800bcf0150908020080108511f9b08046080358d023cc480a2080cc23001560801e105c24002408004eb02c31c80d4083a68b000374803c6f1cdc0042b378a8002e027d2c004e0231c0000c08ef4710000488012,
  0x41900000040800503018e88803c29868000240c1f68001202c3dc00a257f2d0001e0382bc0128335dec00fa08004550d5b10800e080563f02f5348010080567102f544801837e0b40054064cd4003c08005ab01f32c8048080100f001eb4804403457400180843ec00660801843045cd080360801f910ba8bc803404077c00c008010390017dc81649945a4005a080085329792080100678c00050080a5a3000560801c0800a1f0051a88032080097700241c809c08022b701abac84982a9fbc02400800b1b003b9c806c0817b40010080008302b9a480080800b2d00b17c80280803a1500519c8030080001f0d29248050040d44000a080161501d79080a22bb144001e080042d22107080247efbb8000c084856b0000f0802a0802fe709620480240810e7f0039cc8048d463f400fc06c57c00aa01cad8003a2462c4006208001cd080036d0122610040,
  0x1eb5bc001808006df5f004c80022ce678005808009f7162f78806c0800649018d8080180812973001830800608002411922c4804e084c3bb000108803e72ed2c000a080050b0072d8801e082763b000fb4807201ac2800180350880014080136904cee080400253e000440804f25018178802808003a111668880d202bf5c005408002650089ac809205db38021c08197830000a0834007b7e0024c19d59800320477d4003a0802e5b032070800e0800fa1005edc803a080002b080008b27d62100ae32fd9c00060843f3900043880860b26e400dc22b6fc00b408049e500ee8c800608000956c5e808008080098f04d4d08006080305b0051bc801202f8c000300650e00058a9131000140804c670061b8805a0803c0d012134821c0800be9092e4c80280812f7100321c81ee0802753001030803415b0b800620827df90000f481c20828c6f0003408228080169f0033b0800a080a24700270c806e,
  0x3802c005e73a610000659192400cc202cec002c08099470075dc80480800347080037700cd3d00a20805cbd008920818c2df5a8000ca6c570000a08404db00003c801208aa2b10000a880420a30bc003c0800bc30079bc8012045168003055a4d801b6080030500ad9480420801b590037f884040c734000280801459032c7080620811ae5000dac800a08007e1079f6880480505f80012037bcc00321fd60000040806037000888801a08013ff0f6dc4806408000491972ec80200814425000454801c0801bef000a14801e08095b7001608800810e1d8001008012cd07975880b00800209036b78805a080015b00cb5c800408002dd00defc806c153a5c00262a2858000c06bfc0003a16be1c00d2080040763b6b8806208011e730a88c814a0e773003c005095002f4084b33100003880120800a39003e24801c0268a400540858fc004e08057050062288006,
  0xd5e1940024080096b2ec75c807672da28005c080083f052f60801208018c70035a480be08035770006008044130c18010c02aba00278080010fd36d508324080011924bdf8801c08000590299d080740801f4b007c18802a0801997002fbc81f81b5cbc0058080051b480504801e0808867000b88800cc057c0000e0801da500b53c80dc0663840048067f5c009e080006b080019104e861002a08007b5002ef4800408037a3007e2480126cb0a00008080baa1001450803a0801b23000e9480660801cb500447080d40804bd900e33881380d3b98000a09649cf00002480360803a1301b3a880c80503d800642c5da0002c11a1d806c00805b2b010b5880160801231004b0c800c080007150c5a4801208007db04c0208012080119b226adc80a2081458b001878801a045364002e171dc800924f593400040807b0100066c8056080269b004e7080402053b0001e08cced500005480260802c69003668804e,
  0x812b570000c080020803c3500051480ae683a20004c080065335f3b88012133f7400f20803ebf003340800c080efc5004fe880280c5fb800620d924c000aa8228001d45518c8000230cfdc0078080007f080008314f7450004297054002c08c71e3000094804c5920740014080033b09dc3c84560a99c4d00000880242b895000180800097331ae0800608018a713f09c805218249000263c8df4003a33ec700024080100f0805f8801225c41c009e972c28000c493a30003a0ccc5400500802e5700aba4803a0a02480024aee0a000120df31400f60800355297ff0803e21dc3400220964500440081125d000130808ec8019c01b6080028300862880442ba84000a8084d3f30002f0803c08b9280034103bf000540818ded001f38815008383800187197480012080024132160c800204efb00072,
  0x821fe900048c80fe0804c7900056881f2080632f000974805208011c5001e60805c08021490a4b5881da08000e901137482b8080007f0800293065045011e080059f01c9088002081f5790000c4801208008690127a0800a08021fb084fe480201c64440010026e2c0036080214106f6c0800617b47c005a082066500018080ba08c93cd000024803017b7dc001208000c7080020904b3490020080035b02cac8800c02a83000460800f5b00386480bc0801223007d0c81d80aaddef00000c851e0800dbd038fc0802e080170926f73c800208f0d3d00002080420805a770167548060067ed400125a01e8004c08000c7092460802a16a5bc00324d2bc8012c080099b37b590805482619800a8081a47f000098801c08001c9015ea080a20804f490010ec804e08001df014640802a08016b501beac8006080100301dee0802a0803e870007bc800e09a7f0003609b7a40088a579d4001e08010af012948813a0623e40028b4a044005a,
  0x800bcb4fdafc80c23b3360011a0804e91003e9c8022084c9e5000048803808267790000b8802e0800043848334804a035e2800941ce06000120f78b4006e08006a313aba08064080ebd5001608800e07ae1c013e8bfa00004c3ea1080006a00c7400ae0805563008400801a032944011ed5e8500188080036d080037301708100880800b5702dab080740833e1b0001d880060801345236b6c800c080a3510045d4800a0ea99000326804c4015408014712d093c83a2047a000138183c3000ae0800c5f8e89b4805c01db3c0034096896d00000c8020260564007609eefc500001880504c5f98000c080092f0075b0801810f100004c31efd8005608cefc9000014800a122988002c132350002e08003012f9bbc80080800a7f062e54803c0804e2b00113c802808006a11e498c806e1118c00018127610003402fd4801340801421002240802e,
  0x2d50400243f76a4000c27ccb4001408e37c002e08008e120bba88038c5e8e8006c3835700196080298701374c81740800a7f02036480da22056800d6064a9400500fe1d4003a0b164800020c7724002808004810880748116d4dfc802160800c771f1834822e08c2f27000020805808000a308000c1dca9110002ab5e04001008e0495000024803e080040f34783080220830c4000643b0c0005005eba0010e081116d0004c4819e08002e3021d88807c0807d8d0011708060080094d008c70804a18b20c001608013af0017708066080230b008c94804e0bdd0800300242b800c0c53e38006208021dd0006c4812c08053ff00065c847808050ef00039c801204f12800320806e8100033480283a5bc400180e2854001808160570000e4800e08011ab006cc880100801877033bb8803e0801bbf0011bc80400800101031314801a250238003a,
  0x80052709cfc08006081619f0005dc80ae0434880054080045504b7b081e203e68401de03597004c4081ed8002e080229d002c7c8012080332f0014588002080033504918480420807de9008f208064080008334a418800e0803cdf000a9c804c0851e1700021c8098080c577000194800a1000035080007f06bca1002a25b3240026080444b0287c0800a0800293430194807a08003f501ef38800a02b86c0032080008308003ad01b8c1002e08019fd000c6c80620800abd005660804c4478b80008080051501ab48813608022e10667d4803e735cb0007e081321f00062c81d40805315000584809a0802db50033788008277b08000a1000377007134805a080003b5605e0804449df38014e29004c012e0800d8d2d6520834c08097eb0001f880b608309c500008c800a0800581109ed8808002b4980060232fb8001e12011c00302ecf240052080003b08b9f88036080178d09dee4803608c193100009080140b7cf80016,
  0x80026b078448800408001cd1090b080120800b8900729c802608002f9010300804c33f678000608208250005dc809008015490046d4803808000e5080033d01a0cd000a08151c30007f88066201d5c0048080741b00060c80ea045078001808001a50ed97880082c5d0800960802c23035264802a4c52f8001284f01c000a0800de5503610801e028f14002003dda4002a0470c001fe0800b3f00cbec8006080112d09f03886b854eb38001e0800161018f24802a08082b50008b88050080539f0025d8805a0814afb00059c802a080085f888e90801c0803a2b00517880240360f0000e0806db10043b4804608070cf0011b88006d91514000608003e5003ff080121c19dc00420801de10df7b8801e07b3b40050081bd9d000c7c806605cf80004808f1ab1000010801003c930002c082bc51000158809408001d308002230096f1006808006b9080078d002c810012b320fc001e080006d0800097034de10048080049301b8908028,
  0x58c0fc01500342d401c810000b31a788cc02808dd98f00002480384a4124003606de080040694698021e04197401540800755003f0c800c0f77f40012080002b10ed98802608003370a349c80280857e9900005480364629f0001e080009502f25c80668765880032060b9c00220848f4300030081565aede4001208007db626eb0804208030ef02e3bc803801ef64002a038548049e3d18cc000a08000618d94f8808c08002a100fe80803a08001af009a8c80260800c9d001f40801c0801d750028f880780800f430019f88048080006d080008903c52900206d2bc802ce289fec0014080059954707c80520622e0005a0800a390047ac801408042b50013648010104484005a08ab887000030802008001c110b8f0801815afc000100804b310014a08014084086d000488804608008bd003e1c8002028a4800120801db700fbcc80341e67140050080047f0095b485e2,
  0x162ee4002e798a50007a03b5c402c80c7e3c00260800101020a8080040a7cb800c2080e0950001e4808e0ba6a8001e08f6c4000e039c80007e01a1bc011806f504017c08100a300265c805a0800d031b1f4880220814f390025d4800e0803feb002768805e08116e7000264804e3ed2d0001401ff18002a05e9e4003c0802ec30057dc80ac11ad5c006e08011d1008978803a08763cf00002480ec0803bcb000f4c800608001a50429b080463ae47400140801c81004e04812a0216a8035c0800a57007b10808e90e6dc002c12bcd400520800c95002aa8801802dc18006c082bf810000908042080017b0bd47481040800acf01b51480240800047036fbc8024080c2210046b480363ea6b800040807f63001500800c0805f7b004218806235b8dc00280660b4007808009a949cb3c802c0801a351e181480c406537c009826b2040390,
  0x75ce4002a080014b0c4c2080120802659006bf48068082723900007480160802da904f14080500800f95002ea080120eef6c0012080003b06a1a880de08791ff00002c802e035040004a0bcd94012a080072700fca8812c45060000c0589c800116080092500422c80723c30b0007c0802531006af88038080016110a8188064080013d2613c0803808000b302e270801e08260d700017c81cc744b7c0086080e8e50002f0823803e880004202336400200813379002a94804e080177b003e60801017f400002c086fcb9000088806408017d5026b20815e01bfa400ea138910010c08007c9b3d378800c080112d03fd20800c08118c7000b88805a08a8640008080059506dd0c803c1f8e3c00a6080033bc20b8082e4082e88f0000888054080fc61000290812408102170012d8808608003fd4fbd0480400851a3900006c803e082ff570002c0801005ece0004e08003e501023c802a0800fbb01ec308002,
  0x82508100011480120823a9d000468804e0800bc3048e0480183ba0b4001e0803cd10004e08018080187f05f07080066e31fc00063dc90800261ca9d4001617d7200026081112b000ea480181297f4002e080aac50014888024080002b0800043160b01000e0c8b53d00000480343cd6740036062490044c1769a80238080201d02a1f8824e08002090113d48052081814f001458803609fd22100000c802c1bd0340010081034900393c8002046be0001e029eb40028080001f0800035a9fe8500020817e330002508042b5b604001003b58c0014080ba2900023c805e0805e3900514880360803d9d001fec804808003130193bc806c53418c002045490c045c073604005e080027700d140801205442c00020800607d494b8804c0895800018080025164f4d08008080010d028940808a03799c01a808026810132e4831a0800347047b7880e80841a6d0000788008266278000a,
  0x3dd5e0002a08006d9032e2c803c081470500027c80420e7450001e3f37d40030080092347ccc4803c0d278c002a08496bd000348802c080c27b0089f080b408000c7018d78820801a32802f408008a500933083e616672400220801675055da080e60800d2b001ccc801c8b707c001429714c001c08001bb01233c80020805ffb00089880460800125087654802a080c1330001c8800c080470503b7c0803cc16ab80042080025f5d9e04804a05eb100036091586500004c802808011ef002de480200a6f7c006c1dd0c40016080006b04335080867fbf4400280acfa400260800fbb002368807e081466500137c80220307f8000808032c901ad3880d619e444003808039e5002b84801e08002f518b6e08270080a91b003d0082c422a5a8028808000c101ea7880ea080b647000e548168080d7b300184480100800989041424804807200c005a080035507a220801208667c10000b48018,
  0x80264b002f28803e07745c03042bb444027e0801a23000ed880040771900024026fe8017608074dd01bd54803008386c30002a48058077c0400320801bd70b6918801e080019106d13c802208dac2f000018801e520014000645b0a00020ab2c60011807ff50005c8a2a88000a0801f0f0019a48032080013707e8c080100800233037e60806c0800cfb008988802008000ef16dc0880160818b2900258c80d803198c00560804a57000b808054080014b080048b00cef90072082a4ed00058480ac1f5ec400680808d9100019482c8026dcc014008092a1001bbc8292abd2a8003c0800b931162e0801e0a3f14000208002a1008660803002f68000220b58fc008a04c6f8004808014bd0012a8811408077a700165080c804546000360803f41000a0480480803143001ba4809c08779400780800af10027ec800a080364d02c5388048080189b04d4d8800208009d90022ac803a,
  0x29c8d003a00800e1d1a99108018585300003c64366800560800115018ac481980cab639000004802a051dd800223141cc003c0803901001494807208006c500b178800624d8cc000e033d70001e0b427400040704340012042888000e080148d143e548006080189d074e00802808d45000f00285f0003c08000df01966880720838afd0001bc840408105e30016c480165bb8400360020280005a6657840024083cd0900005480e6080258102ecb8802420000055a923080280800463331260805408004c105eab8800808001370106e88006050aec000624c8b000760ee98c002608099f1000d4880220bde7c00b40808c8100498c80140816d3f00089c80360800a57147358807c086b455000120800208006ad00331480ba08000bf032258805a0800a7f09bf3c80040834c5d0000548006080033d008ca080840800fd10de498801204bf3c002621aa080028,
  0x80003d080004714ad6900060801169029a54802a0805701000a0880982aaa68007c07119000b40c0e28005c080011900d930819e187d8c00100a044c00840e754c003c0800fb5005b14803c080006505bbb480147ba0e40060603b2c00180801835001f9c806047328400f608015c10a7d08802e084fe6d00003c80a247aa0800323ef41c00a00d96ec0008095caaf0000148090080083300f55c852808084f7014d4c8004080008b023f04800608002f904a58080540800b5100ad8880200fbc980022080955d01080c80ba08036ad001c20803211e66c000a03e9b8003208009a900373c800c0263440016080dac30006c080380804f190007d080040312780012165984000c080144d007884803838ab44004608009598967f0823c0803d91000ec881203188c8005e080006112d47c801802fd0c003e075df000040801eef02f71880ba04c4dc0002,
  0x810aa5000c6c801e0800f5319b720805401f4e8006e090cd7b00004c82da0800a6105428882060802e85000dc480060225d0002208014d5004ddc80da3930c801860803ee700805c811a2127c8013e08002cf159cbc800408012d100dc5c8008085be1f00004c801e0800dff004018802e63cd5c000c8b37c400721b90f000261a2d84000a2e52d0005c0800035055508801c08003cb0424e0806c036c18001265349c00560d6f48002808006a314f9588036080351700084c80480803edb00210c804e109290002ab57bec001405639c002a084fe8f00010081140800e8f0029c884240559500356250e1c004e06335800702619a800060e50bc000608011f5091950804e08023d50084848012080153700cb70801408034c9001f18800a42336c00320802a65055cd0806c0800779025088806abb9f44001455ed24000608032a7004ab0807c,
  0x80580d009b50801c08007ed058e1880b689bf0c0052275a4800c60f281400020800223012878802409cf973000010800408003d7025338802a08002950aaf94800608002cf0121388026024bd400040800fd302ae4c808a7bc960000201cf240012188008003a4a5c74000e45c72800300800f0b0101f880543173e0000a06a4ac003c04d76c00e60801391008a5880f604917406c4080406d00039c802023724400240fcb84001e08009fd0066d0802a0801b4f0212248028080102534ce54801a01ec280054adcef000160806d3f011e448024083b0030003fc805a08001bb009498800c083d55f000330806c01b37801880800b65094888803023aa280018186278005408963dd00007080100800293015c908008080076100484080660626e400060801d4b00282880400800d8d037a88807e080003d080067f06f415004a4de6b800fa3e29ec0024,
  0x8001338b70e480109a953c00c80846efd0000ac8046080153d1215488024257d30007874f040000c0bbbd800d40803299007d80807203d87c000a08021dd000768801e07016400a24c948800320327bc00de0531f8005243bfcc001408486f50002748058081a69b00009c804e08009d914feb082060216bc0480104b540016660ac80098080325d004e08800ac09ffc00260801e1307b9e880280804c7300d158804234557c0006083e9800420e856c019a080266f019eb0805e0802653002a0c801208012bf00cc308002085df8b0000d4801c022af400060809301009af8804a080238f048b6c805a7a0500002a0800f53001894803c03adfc003c0804e3500c6f480365f993001260755140082a8cc00005008011d1005ae0801c040038012005f3b8009008007511e6a08861a08039250021a480108de6040032,
  0x14ed34000602d43800025b639c000c0800d016fb7bc804e02be50004604da24001a08009e304e71080400938d000b608054d100463480581185cc0026080174127d238814403be000022034d4c000c087025900003c800c08007cf0069fc81ca08001390800301030959007205eaa400048cc0f40060080b1b30027b480ec08002ef4fb76c82b202189001fc080d62d00058881f4081ddeb0001d08016080396b00be14802008032290061ac8010047214000208075e5003160803a08162ef0000e48018080018582c19480605d050400ae0803119001020802002c8a0003a09d67a100000c8038080434f00064c8082080096b0a954880cc08284870004208080080014b00b4a0803a080093500d104804a02a278001e1f310c022208006d9008198826804000801f4100060003a0800871050c34801e0802e07001410803c080435700cd98805c080058f04070080cc08092c5000958805a,
  0x8007eb00264880284f43b8015e08437e100035c836a068f28008a0f7be4004208024af008b808002026ffc00040cb814002c1b82b4000aca7838009c080010d0800347028ad101404e94f000a80800427022000801edb35b4003a3ce5b0005a08021f5009e3480e6080411100055080dc0804fa500313880fe99b2dc01da8c8bc80106080071f2f187c8030083c1390000cc80023d26880094089c571000090805c08002f9286c48812c080169f0346c0817e26cd9c003202686000102e0140003605879400069eb1b8000c080018508005e700e5b10018080050385ed8080680863c3d00011081bc02e0e80070c9f49802545b15d0001801af80000a08011e70a5c8480060800e713c672080a208011390933e48024080f0d9001adc80428f32500044080079d02ba7880c408045050063c0833e081199b00048480060800469004dc88238080623b023da8802a,
  0x8007c319b844800c08006cdb6a07c8004080149f041094807e08560cf000030807e080139d051aa4801205a45000324717e4001008103ed0040d48044080040f0045ac801e022e58000c080018d00f110800a0800e9b00e6f480a8080006708000fb084cfd0078080406100698480b013b43c004822bcbc002a0801f9d001378812a03422403d41a78cc019c038cc4009e080059f3d1558801c080be750003f080420804333002874801825bd5c010a081d1bb00036880220800185181fec804a09dab0001c0ac698000e95889400180511dc002a080b2bd007af880220807a9b0015e48044038d2c01382311ac02b6778110000639b2ec001a080046301e050804009f3f0000608002ab00945c800847c8b40010cf162c00380278bc008e59a10800080801f670f5de8801e033964004e081141f000160803c08050d501473880dc0805453009210805c,
  0x3eedc006a08005290abd808036080079f0078cc80022b223000a252b60400068a8240007e08b440f000044803c08007090697cc80460825bfb0000c0803c08002d7660f4880560800a63001b1c8036080110b000d90802e1769ac004e0804087005a18811a08008710511bc837208004bd09d56081320800aa9007f14801a0801583126dd8807603756c036c4e3b6400140800c6100302c803408089090038f4805a3fb8800002080006708000ad034f3d000c0816cf3000554804c0803db5000bf4800e0800ffb0ab530801802ea80003608004fd00423480a206481000047012f8000e08004d50b7194808a080079f02ab98801e03c80c002808021b3000b7c835c077e0c01f8080013301024c80181fd194002e303d98008a06a52400020805cd70005c0801c0273480014080027728cde0801c0804ecd004c6880720ad454006c0808d4100294c81281639b4028c0313bc005c,
  0x9beed500001880563e28f40040256f1400740800599033d3c80180a93fc00060c3808007210773400060800bc30366f8801208050b70041d48010081e1ed0000e481a608116b300011882740884b1500003080aa0769c4037608016e501731080cc89e5780006080047f837d8c8044778d5c008a08004fd005e10800a02565c0050080aabf000154802a08091c1005fa8808208a30c003c02b89c000299e3f8001c482a30003c08003fd080089b005239004e0818fd70001a48020081ba3d00120480286545ac000244e4c8006a0811ff90039e480bc01edc40006081b623000a7080460803259006e7c8030080ae9d00141c807808002411e75548302a7ec30049207118c016008019ab0021548012029538001208008ef2e0be480260804513001e98803489fa30000808006f73298a08042022a2c0024032ce4006c0816c450009f480220803bd101a5088092,
  0x90c3400420be3f000180806377002860801ea8c5ec00060800c95072988809a080039701ce3c809e0800f170040888082261a74006205cc20013607c26c01dc5dff7403b408005f34dcedc81ae081273f0001088012b5854c001802c4e400362259d80002080475102b87c8012080243d00b17080360801b830135dc80d208095cf0001c080280800cb501cdd0801a08274c700014c804c21b004002408016b500eb14811c081c09f00047c8072033c40008e080fc650016448018080010d014fac800e0a3648000601a59400d008005e7148b6c8006039060001e075b94001a1bc7d002e008001d3089fd084f80800c9d0135008080080200004065c88000240800737018c18808650f1340054675acc000c098ddc00ac01f524005608005bfc087e88028070c68000c08006b9006900802661d234001e2ab4280028,
  0x5cda800680894d3900006881f202dab402a00e015c0240491e9c001e0800133080014b06cc9900341477b00012080002966d32c808408043a9004fec800808d851b00001c801046983c001e08324d10004088006080041900a9ec807808003b93b793c809608000fb0dd1308030082579b000330805c0801c9900fa78803c0805597009ec0803a0cfc84000608000892483408056080029300bedc80e410000712f3624801008006b900a05c8014081f03d00025c804c0803b1b03c294800c0a3d28f00000c8012080038f08003a1005eb100320800c5b0def4481fe081ecbf00145082200802b4b037a70819ebeef6c0036080ded70004c880d2087628300009c804856fd54004a0800463007ba08028080003b080015b1080f100068e0e3c00121819e000020e539c00d20b1938005a0800f4f0190fc806a08c190002a0800c3101d21480060d347000d80800377129060813a086f5d5000034809c08cd3990000348024408ddc000c,
  0x458300028024180008c2495c800520802ce900075c825e082824f00037886d8082be5f0000788030083e58b0003d8800608025d900a5e4802608093ef0071e0803008001df14a140808a080064100f28c802e08004630332d0800e0801a6b046bac80220ae4b00006472fa4000e0802d7100314880240800481003d0080360835d1f00029c803c080041b07396c800c08007eb003f7c80940800d4f002f4c800c080079d00de84803608c178003209e1340016189e5801400804c2d0068d8830608001cf0291ec831e46d30000a2080061100370480043bfff40002080013757ed10801604d94c000601e318004a083003500048481fe08007570533d8801e06c3340052080059900283880360cf84c007e08007c303f7e0801a0f367400163b1e4000080843c85000230805ea1db1c003c08000830a617c80180800a630a461c808414328c00361260a8001208000e30139ec8006,
  0x8001f7080025901aad500300800b6f002abc808ed992f00140094744b000010814a024d1c0106080d8cd0041d08018080276d0ca8c080b00468a0005a73e4dc007e0340d00058476b8002360800f5b009b8480060800151022358801c08002b3111f308048080016f00b040800c0814cd10000d8804e080035f00e22c80320363f800129f184400340800935091c44800c5c4ffc001e78349800ce180ddc013208046b1000ff881ea36a4f4040202355000303026d0003e0800dc70e7784806c08005a7328d9c80281a38ec004a3b9378001208173c9002c9c826208004d50a041080de08037750028bc802a08002f58a31e0801208017cb0e8014801a02ebc8005a0df88c0018081624f00163480480b8e54f000004803c081b3e9000164802208006b9009318800e0531dc006a08011c30f5ec8805408152630000c0806278fc94001605b4d000567b3f5c002a,
  0x877e7900002082f408002cfb9ce588294a963d000d60803bf501c164801e722958007e08000970aa93480120816a8004e0820c7100030c8012080051100463880064929fc00240a7a6c001eaf246800260802e93000ff4800c1928b40022089e23d000030803c4e2f8800260237d401960914a0003c0810f1b001038802a08002ef04644c80e6080029343bef8807284c4640042080019908002d7031a6100160d62e4007a08000e508004c701a78100180800c5f00223080041f651800a80afc08004408010870173f0809a3319ec016e0801025093d20815004fbc0017a11741400c00a3b8a900000c804202faa800540802b970022e0806208067510007cc80309f2d74003c080007108000a3037295006c6e40ac001e084c9b100007080a60a9adc0212c58d00000a08254510001ec80606824dc0030081504300329480320816a150012b8804c08011690557108062,
  0x2c55b800521cf6ec01020800821007ec0825820ee30017623af5c00460800e9503f3d88006080229102ae64804a03ab5800ca4b7be4013401ca3c007e1d5b80001ed5a15c002a08001338cb130800a33345c005408021730af64480560805b87004df8802808d4209000078805a0de06c002a08029d704071080600800d8563e0d08230080042500c7f0802a098f4400a00202ec003c08000e501971c803c0260ac003c037f8c0072080128f00fdb08008122560002abf3b0c004608002831f26c081640807b8b000488812408cb34b0000308044080134300656882940803a5b0089808018080076d0123d0803c03ac88000609304400180872dd900010c8004442c2c000e08003df050d88803a8dbae4003c080187f0557948018080d44b00035480d810f0a4002a19684800b629454400360800e710b138080420cf64400ae,
  0x1c030400666286f0000a0800a4994c65c800c0800053051654c2363e4a18008a08019c7002aa4811201c80001be07302400340754a4003027cb34008408002a100e04c8036082b98b000a68801e3ecacc002c0ad79400820802861000b70807244ae640002080063d094bc8801e081006f000c4c80d09c638400f808242e10000648066084b1ed000070804c0a1d18003e08021d7008f84819cd7d36c02b4654afc007201b248002e080011501ac94803202ab380010080076d0066a8800c03c120003208017f3002ca48028023db4005c084e4c90000ec81aa0801d1b05456081bc411ef800280800509007368807eadfdcc00080800fd100176c8016080008b300de080840801d690007c8825a0800985c5785480c60b6d763000008800c0bc68000104376a0002011b060001c22df58002a02a714003c1d9964001a,
  0xb6568003e08123df000154801c080138b00ddc480240805777007b9c80a8080a0fd00ae6c8026083ee3700019080465efca4004a0801acf0024b0802265df8402a0080023300bf048072087c2e3000048806210000fb0803ec826e080040f0702a882e208003a1004794803c080808d0011c480020a0568001c080045501ed5080787a1ba00044081ecdd00138880460800239029694802a0476e800568d9fc4000469a82400ce5dcc880078237c08000408024cb048510803e0803c350010b4803012e884007e0800f5b049198800c27f4c00066083214d0001fc805a4ae7c000301dc4a0001c0807fcf00373880ba1b91d4001402b24c0006082f7af00028080cc287d68003a25f0d4006e0875d9d00005880160216b4008c0b6a7400060809f9100bab88058148668005008010c10d6bf8813608014b102c1cc824e0802b1300053080240800ce30a56f88006,
  0x8001f70326048048080ea89000dbc80240800bb902ca5480ae13cb480344080551b0004f0806608cdc2700001481120801e2f014d60804215930c00a4085088b0001ac80d2b558f0007c2e6158002c0f3d60006a0818df70000fc8014432cdc0016080029327d2d8802c04b9e0004e080179b25138480100937d40014023af4001e0800fa1004b8080a021b34000c20eb69c003a08bb7801da080037300c93c8198080025109f504812801a5dc00340fbacc000e252550010c1a8db803a401aa70003061f1b00016080b57300681c8018046194008688a4b8008407852000400338a0001401b9280018080e5570001a8802e080bc8f0019bc805608007270a5f80810808002c501643080ea0c158c00e2080026515e508801818b178008c0b89d00058080001d0800083801f61001808a99c1000030800e08045c70034f48046,
  0x80064906cb648056524cd80132080700f00094c8220080016100bcdc81040802e3900da4484140802485001d6c801e0814e61001f8880240306700114126b78000c0802363069fd0804656e554002a08080db001f508018080467b007b60800e08003f502d314804626deb80002084effb0002fc80e4080864d001ad4802e082e8cb0002708018c65d60004e08000e305f76c800c08005ab005f34800c03675c0006080016702479880020801139002b1c801c40fbb4002a08000c5080048b051ca900500dd788004c08039cd02334083ec08080410054b8838a383794009c0800175011f8c8010089615d00003c801887c12c001e08000891d20508012080013303345c805c475354006a0804b13044520802a0f293400301171140008080386f00a71480280802bc009c262aac00ec02713c0028c3e6640002080020908a4b8807008aff1500001880241b9cc0003208025e10085348028,
  0x85dd9300018c80f08b3374002a02cda800300fe658005c0800b51345710800a08000a389b764800c020064003e3a9c58003601bd1c004010932c00060801b2f05a99080cc08018fd01507880e40800dcd2b9ad080441327a801ba0801c1901dc7c80786a9bcc0048270edc002437de8c004208019db0d1508804a08000950b5814803c08036cd01dfd4804608027c500333080d4062f48000c080047f076f908064043e78023c3273700022082b4690002dc8006062b8000620e8ab400a6080b6a500135081b208002510289048156081c24f0001a0801287cf7401665b149000a40802fcf013e58804c120cf0001e0800c0703b664805a16ba20001808ca70300009080420800125018984801e083a4830000f0800208004fd1cdbdc800a6b82d8002a05bac40062085bcc3000080807e02206c001080feec00140b38cc0004,
  0x80b8d5000318801202723400240630b4001e080112700312080e007b260006c0800313124af880640803469000f0080480801ca3118ad0802a08021fb03449480680800b6518830c80e808006f102c0c48570080244d0013d481e0245a8400020812e05000458804206025c006c01d2fc001004dacc000608152c9000a508014080745d00188880c635f66c001008716ed000054805008005ab05de2c80300801241032e348016082c23f0000908008080a0b500d240803a7e08c4003c9210e400c8081f29b00008c80046bca0c0008069d6c001208004fd04b0c8803c22a8d0000a0819dd700030c806e0803aa900cda0802a0807e4100112c802a080044901bcb8800a080358105dc54800667c0c8006e080077900e98480285d03cc008008024af002c84810604d7600110d5470000fc0800d0100a3b880728c978c036c08001cf3167a4814acb895800462d55bc0018,
  0x8024f500c4408154080245f0108d880c6129f2401b001d57401ac080028d08d5e48024083f28f00011c805469eb9c00220959a000244cf2d8000208281f500044c80400802a8b00492c80c201da50000608004a9004b1c800608000ad5381a8801636864c00263d48c0002a0806c5f00032c80100800eed026f948254080dd530028f480220800fd1039a2080c093ada00464080cbdd000c38815c0ed2e0000c08098fb005b78803008021c7046f48808ece103c0044369b44000a299850000c08233800441a2090000a01cbe4008a08002bd25e2e8805408005156f63c080b00800e6b00bea08022697df4002c1f3ebc0204165cac00c60ab470000c0800e7104b388800a08004a3006e9480ae080014b01b6d8800608004cf0367ec80b0080033701589c800478f78c00240272040018331b5400120800f0d0b69e8803809ceae50000088010,
  0x84dd4015226793800d608027af0208448014082a6a1000acc800408001e701635c803e06784000400b42400042083adf50003fc80322447a8002803b178021659091c0038080050b01d4d480b402bafc005e0800b9b005508800604eb4c006e0800f7f0209e0801c2156e800323cc7ac0006080aa4d003748803c080035918b24080421a23f40072117ef8015c08498550001608094c077b80392080030504c33480ea080377f05dd00804808016e100cc10807c468bb800ea081aaf10000cc80061172e8006008df180090080014b435858815c08001250ca500800c08001070229c88014079940001e0802113001f8480102f4324008c0a571c000a08003fb00e538806e1aa1e400300807bef00f12480289910bc00b6080002f08000d32d2441002a0800167603584803001a504011a0837beb000058813c080018d02952080905727c00080,
  0x8001af098fd080120c0714001a084fe8006c3bcf80001e0800199011cb480760bd858000c080d159001440808c089faf300005880dc04e810012808002230103a08190080003d046b0080660802b9701a5a480021b7eb0000aaab0d400120819b970004388096082b201000744806808541010000d482ee090688b00002080780a0790011808000e3056100800608087850005dc80d2080018d08001cd01383100020801d75001a5c802808020c501536c801408a21a900005c800608011ab001178805eaf706400060800a633db60080200802e2d06d9c08090083d84f000520806c08003b91a3a688330026dc80004081e6710010208056080204700076480465ef7580048080169f0451c88050d412c800226bd5940012080094f008b50802008069d30003d0804029dd5000a20800a3d011cc4803c08000b50ccaec8012911eb0003c0800f29001b18802c080025f5775a0813c3a8a38030208479db00022c80f4,
  0x83b3001062bed2c01a00800281008aa4828c3c4ac4007208015b5001f388008ac2b48002e081089d00222c80020837f45000398802ad4e484001201aae0001e4121fc02520805803000940806c080577701c118801c,
]

theorem S0 : RSFrame.seg 52999914000000 52999914997484 0x410400000110500114000114100000414410014410104104000000110004010005145000504445400454510450400405051150055140410410410500544410050110510015414110410015540411105510140450014414100445455414515404544510410550550555454115501140515410515554114510415510100050515501411554510444414115154110410414414155150454015404555554410441515510504555055055454100555451450054450514555555451551555551514511555555555555555555551555554555555555515515514554555554514515555555555555555551515555554555551554555555555555515555555555555515554555555555555555555515554555555555555555555555555555551555555555455555555555555555555555555555554555555555555555555555555555555555555555515555555555555555555555555555555554555555555555555555554555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999913991808 0x0 D0 7609 = true := by decide +kernel

theorem F : RSFrame.finOK 52999914000000 52999915000000 52999914997484 0x410400000110500114000114100000414410014410104104000000110004010005145000504445400454510450400405051150055140410410410500544410050110510015414110410015540411105510140450014414100445455414515404544510410550550555454115501140515410515554114510415510100050515501411554510444414115154110410414414155150454015404555554410441515510504555055055454100555451450054450514555555451551555551514511555555555555555555551555554555555555515515514554555554514515555555555555555551515555554555551554555555555555515555555555555515554555555555555555555515554555555555555555555555555555551555555555455555555555555555555555555555554555555555555555555555555555555555555555515555555555555555555555555555555554555555555555555555554555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999914 * 1000000 ≤ n → n < 52999915 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999914000000 52999913991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999914 <= b) (hhi : b < 52999915) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999914 52999915 RSData.cov b hb hlo hhi
