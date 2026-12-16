-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999784
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:55:34.861694+00:00
-- url     : https://prove2.me/submissions/41d3d6b8-f006-4806-a5bb-a8d8ce789d80

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999784. Every even n in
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
  0xbab11c0024080191b050ecc802208029e3000b70807808000f1a470c080f60800059041f1c80060532c8003008111730016c88068061b0800a00841e3f0002e880440345d00070080013308001eb0d43710006054bc4005a0a5450020c0800935008e4880dc0800ce3001260801a0802eb702530480220d7fe8006c0804409000690832a08073030005648270d5575400124f9f38008c08002d7523220801c0800a61006e28809e137854001808004ff0038b4802a65c648001c080481d00baf08002b01ac4008206166800240800581003de0804a0802e6f0810ac80280801ddb05af6c801408011ef246614803055fb74001008005f3078c0c80863cef9800340800295046fe080123e8944006e08007093232608042442994007001fe3c000e08000d35622e08036079a44007208345e3000070804289e894002e08003a900b3d0801a091966f00001480c6080103f047110955c,
  0x800283235b00801aa9b7c4009a08269bd000108807e08008410cfe948002080014b00c3c8800408007c3143af0800ea24f64000a30fba00054432918001acab48401d24d0e2002484a4530027a139f8c0198082631500012c80de2d7fb0003cab8dd80020766cd8000408000ad0a5c90803e08013df00b93c801208020c5001b108034695e3800329ddb540018080089b326bfc800608053950066088058489dc8006808000492546d8801619de2c00181a6f640002815ee80094030000000208010210102ac8028080103f0f44ac808c08002cf00620c815601cee80030081afe9000668806c0816ed700049080240801e4f01e3388126080452b002c1481e6167270017a08efea500005c801c080033508003df005fdd004a3f05b001c2088966500005c81e601b4400030039fe0006a080feb30013d4803c08070e500417c80260a366ff0000088006,
  0x80e33b0004b882b80801505017728800a08017e90041dc80480806e150002dc8012d7bb300020122e70001c080eaad000528801408003df12827080042d4ba800600800a13002aa8801e0800b651a985c80a86fed3c00240802da903165c8056c4db78007c08000295033d0801208003fd080071f0041f5002601d9200004080202d004e1880140e54b0002e7bedb4011c080011903e80480e40af4bc000603b9c8000a2dee2c00602b551c003206f55000040801c2b00a6f8802c0800b2d005b108078080a10500e5c080a6080008b09de9c803e0800107087e38878008035dd000668800c684c20001247af2c000a080365903fd6880726e2674000e0800b3f01df98809a0a686c001a08026ad00d64080101dcfa0009c33286800140800bcf00e2408084305248001c147a80000808194690001f0800404ff9800120800257219f6c800808010f100c0d4809a,
  0x804adb000d9880181b6348000e088a5c000601b560006008000492e86a080580fe31000cc0805beb002fe8832a0831e950000e4807e24bda8002c089583100007080521846440062d6043800a00803f790012d8808010ffb80030081aa710013b8803c052190002e0812dcd0022d48014085bfc100027480540483d4006a080409100b97080080801127003e2080120809557008354801c26c66400321e4ca000903a3e800288080752500839082e60d6974004405745400ae08012b911f9c08010080013901c020802c0c86a8000a08000a34e383480080aa36c006c08018d1055f6480282db16c002a08006559ab888805a08102590015e480060807e35004c38807203539400120a9920009002a3c00038081d86900073080904b7af0006a0801b6b1ab92c80680802bf30044b4803064b364003c04ab54011e3683580308,
  0x2e35c001a080022d03e38080182d6850003c081e8dd0019d880160e27ac007a080cd8003a07ecfc003c081ad11001a0480a208038a702b6f88002080387d019cf480e208071f5006cc0808c08003f10093f8807c08013eb1245f08056020b3400280801d1b067f5c8062cac13000a210f4b4003a07e28801dc0800161084b80801e041c1400280800e59025efc80bc08003c7003ba480760800b512cbd7080b6080042d594d0c83367ae7c80102cb73f40016080fa7b00019880180806e810003a8800214b16c001808000ad09f56c80120807a7d001100800a08002c5017eec807e08000110800017753f910002267c94001c75369c004a18a82001020e54d4001c1bbb4400360a843800486076f800120826fb9000a74804e188f58010e08001eb080037700ac450206519100003408001f7026fe8801e500eec01e2080863f007e0880ca15f6240006,
  0x33f6c80030080022d009088804e573a04000c080102b010e6480780800c0b048a94804878cf04002a2ef49000880848a0022e08020fb07124480fc080edf70004ec8054080025f02a0fc85dc082fed30003cc80380d0624000c0801357018bd4804608003970094f88062080013d733afc801821bf2c00247bfb7400180911b3b00001c80220804417000b58801408038530125808040080003d08001df1140010030080003b08001850686a1009e0809e9500da14802a0209900016c0cd5c001408000970184f4801e080239504ac80800c0809f530001a8808a0870af900016c803a0803fcd02e86080b4080115f18ac68800247bcfc0024080976f000b5c802208026c90015788020081338007805c6f8001208002bd0c896c804208009352f2a9080460805ed900212481a00c8d04029a0e669000b20805d79018ffc830208015bb206ab880040802225003360800643d82c0020080345700132480ac0800d690044dc8024,
  0x1d2ec000620285dc000a08022ed012c78801208fb2c0036081048d00019880620800a39050654812008000b50c6a2480dc079d9402d6080008b080069d02a691001208001c10e120480021531b8008aba572c001c08009c77577f4800807d6e40064c46cd4006e596128002808124cf0010388014083575900047080400800bdd042210810e178b5403c208000291f62d080540801df5009ec8802408006a104e94080220803ee100428480181a6b2c002608000ef11e4008004084a55d00010880143001f00036085aa1b00027480dc092ca5d00002481d6023e0001a8329a90009c08701800660800d0f0268a48084080010f1c7a5480262be508003c2202e0004008028bd01326080680805713001070801608179950017ac8014266c5400182d8ddc00060802f83000500808406de380058753708006c0800ae50a6290800e1554ac000a080232f0036c08014,
  0x83bb670004f081d4080762d018d88800a080006108000832c16e500781093a400aa080962f0001d080a208009598e43b4803a04801800060805c47004c14801a0822681000128802808000613f0498803c10dc100050735e5001d23a0fd40144080024b028c74806e7d4908006a080227f013efc806642f0d800240b43600048080026b324e70802008006d900407080420800d2b462304803c08002e72cabe4802a08358af00028080540a68ea3000008830002bb5801e6080121f00b924800a04a298005a08005291f092c80026efb40000408002e74a3298804214175c004808eafe90000248012021c0000300801ce10830a08020bcba60000c0800209006fc88208b5a2c8003808021e90017a880e23564cc00920800269080055d00c62100a21617c4000a57586800120802197028c4480620468a0002a146cd4003a053da80036084101500015c807e083b9d10003308018,
  0x8000950464ec800420fa0c004e94279800b00804a45000d18807c229290002a08152ef001e5480c2071de801ae186bac01c80800ae50c30fc800e0800161414f50801808002bd15bae0802e08092a10001ec80320802b3d001b20801e08089fb00363480340a0d3400b63d20b0034e0801b31003844806a2c70600032b68304000a081ec0700055880321683c40022024780000e080028706ef6c801202c240017408002ab044eb88070082202500049880ba01d31c000e02801800360801a7d140c8c80420242f8013662036400123dedf8002408aa269000060801e26c574010e1fed68006008015f700f01880180801741014da880561ad19400604690c400d02fcdb400a2080078b01abf882240807c37003ec0807808008290026f08196085adff0000fc801a08025010554b0803c080010d080025f00e67900520800fad1f4544808c08003cb0fb2c48066,
  0x80659300e034801808077ef002c64805a08018130f6d80808011b48000282935b0002a07ce3c0014080b56700064c80461a84b8003eaff27400062fdfa00016080004f08000fb39e425007a080008307078080960806731000acc80a608000f185ccf880c20802089001c64821c0801a351cbcec80e40800137012a6480b2035ca001e0080070900d7a0812e08007f7021af4809604133800ca0800b9b048da480260847713000158806008027b300081880284009f800364042d40006082a9c5000630800e080425b03464c8034080010d06927c804a0aecaf3000008801e10a01400b8089eec001a31815800d87c2b1800400855b0d00010880320849a8700016480400869f4006c08010c100729c81b20b085df000008816c08002f91eeeb0821e08007c30107d4801e0803cb500773880de080022300eecc806009e47c00168243d0009608004cf00819c805408001cf014bbc803008013190424ec8008,
  0x80013d08001d302bab9000e080106906989c802801a28c0002080065b3921388060821f68001cc226b000d81e510000504f05e000c4030e58005c08007cd0032e0803c040f58000a0800cb30019a480063be608001e08000a7040d34810808fd84001a08006652d49a8802a08027370fa8ac80fc180494009408467ff00003c81bc0804f870002f4804220410801ac08000e90608c082140252d8003e0807dbd001d2c803c08e07c002a2400d00054bbe0c8005e09dd7c0006124c20000e080068302cfbc8034080067f45a29c8032080071f2b83e88024a460f0001c080021d0ab138800c08017f50054608008080521f000f70805e080d96f004d04807e0804087002658816a1361cc016808003c70fee8482c409055c008e0800ddb4bdc5080300800577004710802c0f2398000c6b0900007c091ca55000018801e0bd75c00560810523000ee0805e,
  0x1063b400300b94933000004809a042af800080812565000758801c0855df5000030803201cd440006151f60006032e7e000340806c55001218808435a8d0044c6763780022080ba0d0001d4801ad896a0005a085602d00002c80047768bc0036ac51f80026082c56300008c8084160e1c006a08000c7082ad0814c0801931013768802a1013440094082d0a90000b4801849c0a40026082106d000ac08160027f00000e126f8c0048082d62500008c801e08177b50001b8800a08000c503ba24809005d7d400c60801e4f0d4e3880e6dd9594001c08005ad67cf8c813a081f04b001760802e088a05900003c8032080003d08000470438a1001e08246b50007e4803a1a3730005a17976c003c0802a6b001b3c80481d921401220808f69000730809008014750b4d1084a207f9a4000e08001eb08002ef01375100360802527000a94804010694400d8020e8c001e,
  0x803ff10016bc80209fd67c004601b7f800bc51b21001120800607008f4c820cc5e1a4023408099f1000d1c802a08d41e90000888046080097702049c8018234e640048ca00bc002a310c380024424cb0000e02c1ec0052081e751000330806217ac2c01600806c67017574805a08004bd002fb8811602fb3c01c81eb1ac001e2be640004c020e080014087e137000100807602217c00c60800f47026688805a0913d40068107b040018193e2c00b8088658b0000548092320740020208024bb041d248008086f74001e0801f1b07eef08040383bb000b41eac6800ae29784c005408004fd0048b480960800bb9011d488260ab6c3800301b2ca8006a0e9f640006083018b0001688002033c74006a2bce000060080028714b8c0805408216b3000c18801a083f39b0001e4805e080741b005f88803e,
  0x85a185000108801ece349c000e08017ff0040a0800a0807b170054fc803e3a84f0002a08325d30001b48058080026901827c806c060774003c08045550004d4819251754803003ead3800248ad41000fe0803e8700595c804c08003a100b85c80120576a8008c141dc0001607b05400a408debc009c0802309001c3c8036021358005e08156f5000d148032080f403000158800cb1aeb00018752a40003608012fd0040e4800a2b0740001a08006830045d48042037468007c080fbb70021f0816214a7a40096123a20037a93fc1400600d16a400283b26d4000e080391d00d400803c08002cf024c88800a0810c4b0005c480f60800283587b38807869cf4800f0149c28016a08bed400720801e250dcd00801208009c7003814801c0800f95013434800e0807a1100635880400823f930000d880722300f400983befcc0010,
  0x800a630ea12c801a27c7a800280812dd5002cb8800e08001070a63f480600c1aec002e62c370004e05744401460800c07001c5881a408007c30a2380828e342874000608117df0003f8802208013df00683480481580c4000e03a708001e01c94c001009022fb00003c802c080491f000a6c809a0828729000180802a0299640050045f7400120800b03131b5880640800aab122ca0800608000ef046ac480ae08004a90039d8800608021b5118a04800602292000503b3f8000640824ab5000348805418000075b4d90801e0b3b7400722f7210008c053968000a766c7402e80a00a0500000c808c0841ab3000344810c091de7d00003c81e2025100012008038a70035c081cc0800dff00a848800c080032b4a3130800c1357f8002c0800bb99ef0608072085dd0300014c803c0800493009fd4801202b8e0004002b9e0000608174190000b4803219d1b0007c,
  0x83488b000050814a0800a4991ab7c80761a76f000560802b6d00118481f20800bcb001c00803008294d9000aa0800a08001e703d4dc8036080034736b9a080c226ae1400160800043080006d194791001808019310159c0808c08003d7b35fb880d20821e59000aac80e4093494002e0800e171a68208024d73ad8002408000e99820b0802a995f04003c0a4634001e0cb988007e079df400060811f8d0015c0805a0e8d7c007408037df000eec800c0800ce50e673480dc6a785c022e080350900070880aa0ac06c016c7db2e40090080259700213c801e0800df3001a1080180d7f4000b60cc2bc003608008590308c880420800737011dec80544b26b401065f4ab0004a2e06b40022080b7ef0001c8801a0800ed519a1bc800a0804dcf00045080c80800047062a80803002312001ea335214006e094150000c25cd98001826c7e800060b86cc00b8,
  0x356600054080570700045885560801db3025f4481c40802cff021c1c803408033c10466bc8012080097100721880080800da3001a6880484eb558005805c6e800127591ec000208001b1081c4080720800d5505bf4c804608002a1473610800638c5d40048049164003009548400bcb08d540048080ce4700026c801e0805fbd00c710800a080159b0fa53c805c0bfbfc000a0ba21000440586d80066933ea4004e08610b100014082e2b77144050e080013701e2a080020d2a9c00060ccd30002a0b93ae7000004800a0dbc4800600a07e8002a08000b308abc4801ec87558001e08b97f500003c801e080060d0410a0808c020008000403cc00000803d25000280804b3b003ea0800c08003c70b0bc88050021cb80078ca4138000608fb24009009d49c002808c55c7000024803008021d703141c801e0800eed02cd6081e8,
  0x243acc0028080028d292a7c8098080007102685480700437dc000c079074008a080121f171db0803208005bf1ea7848024676c2400042a825c002602161000281915e0000206f494008a100ec8001e2a7d4400543ae1dc00126da200007e0802897002504802e08026b309b62883b403f6c003725a771c00e406c36c00380809bbd0002ec80540c2d2230000048058d09ecc000852e29c00640574140066080015b080024b057cd9000801ae58008803bec8001408068b10005608006b9431c003c9f6154004e0803373005fc080060800581004bc480ba08674000968a79c4000c080116f2641c480300811ce9000b54801248b588002463719000289131a0001a01aa04000408032ed0007ec803821c0dc0016060d08001a080014b246794800a08000b50678c08032d7a3a400de,
  0x800d1300b0ec80641bf294002a080051b0a0b18800e080187d015d94801e152d10007c38e9c80024084e071000030806c081fbaf00019880600573d800a404747000580800bc34d0ee0801e0800cb5217adc80c2025220001e0807243004e2c803608e5135000038805a04462c037617f32800740273d0003c081742f002698801608003df066f0c80980802b4f0054d4804008014b71a4f2481b80806f4d001e1c81aa049798002808004a3158fb8802608012290012c480162709f000260803e2901c984800c35750c001c080012508001a5014b45002402130c002a080074b3f2118802601a38c000402a7a400121582e0000e8dce1400122803a0001c06376801a60df9ac00ee080d375000b40800c080025f0076c8806c0287d0006c08038990007c8810e01c98c01dc08038ff00055483cac961b000060800511083acc800c086a18300006c8038,
  0x8008f50a4e308156080d92500446c802e0800c5b561a08800c0800fd942f870805a0801e8f00c35480740802c0f016f64802808000b5024b4c800e1439c801aa45a30c019e08079d90002c881d40814c8d0016d08072080150b30574c802e041910001808008e9008640806c081a9530006d880b674e0e4001e16f4c000062044b40076082502d0000d880360801091007efc803c921234000c8505e4003620e26000186042f000120801f01081eac800e0c8f30002808002cf080078b00876100720806b2300063c801e2ae280002a0e0c0400085379640268080013dbf51ac805a02a6780008022ac8001c08081c7000ff0801e08011270012fc805415852c00909501fc0104080122b000f7c8054080acf10006348058af5fb400141000025080003b73c01d00fc1c475c015008058df000bbc826e080036d38eb90802a01b63c00080802a9d000bcc801608003cb2d774080ce,
  0x821227000410803408017e91ae248818808024d710bc988010080003508001fd05a709001279d6c4005c08100c3000e24800c058b1400464155480012031efc000208004cf020810802ec4f50c00240801525014874802671d82000e408002dd0f3f9881300df1e801d6c75af4004008059d100e0ac8006080005908001df02b08100620809bb700c9c48052087ccb1000048809e82c9dc00fa08021a10132a881be081665500180482a40809127000f0c800608061e1000ac880323107a4000a08000e3193b60800c341ce8007408003f502a5e08016080116f00c15c8036080062f006fa880420801e0b00909c8020082850d000074802a0990b8f000010802408c6b2f000028801e081f7ab0008d4805e035b50001a0801247001cfc800a839a7800200324c80058080501b029fb88054080550700063080265565c400d008002330067d4800e08003130165c8803a0800ffd0040a4801a0ba460009008014e7006d008078,
  0x95ef4003c080d0bd00019c8046236a78003c1046a001620248640056080980b0054d08016080079d54126c803c08001cf009f24800e08008f92cf1d0803c073828007e0800a67009074825208dcd2300006881800c7ce80060080035f0071f8802e08001b700ba54805a0800871001ab880ae024a7400f803e35c01fc0800ef9003174802c3f4c84002808105e900228c803c0800fe900ac74806871c6b40006aa0d08001c03b6d00030080179f07f7108032092a7c006c08004d5006a348034183e040078080035f017ebc803e0801025000f2080100807bb3006f00800208002f500ff64801c08000b303aeb4800c080008908002e302592d001e01f950003e080007f080028703fd850088243da4009c0801051001a6481d60801bd100fe0084d40248d8005408064c7000d30800408040a3000a68801808005e7032178804e08000ef08003e5010fa5002a080095f01b7988024080024b046bc08036080456100060c8062,
  0x8137c3000c24805688bd5800400807d0300343880260800ed500364c800a0801ddb050a78802c08024cb029ff0800a08013af0040a480363baa50005c080100304265880226773dc001a462800008e08030cb049434800c08012b30078fc8054080d1d70052d4803c080079f9f26f4818608006c500642080605809e0019807d9d000c80800223016d60825e24e074007c0b48c4002638afe000181c3e10004c080440b001c98802c08002a5080042d01e201005a084f4590001248082375d080102080b747004ecc80080847a530003d4800a08001070230a0805a0810015000294800e080346906fc50801e02c7640054380fe4005e5ad830032c080008908001df052dd9007e896e1c005e975a20001478bd08000abbbf5400360800c5f01bf1880200802b3103eaf880040810e8900123080140be088005807669800ba048b640272080085d011480803c34b3280036,
  0x36e1c00480801c2b00369c802003333400e41188d4004e0800da304003084501b4550005808016001220d7dd40004178ddc003c080be8b007f7480cc21c714001a0800089730250802e080207700e4fc80720843e0100009080328a4d84004c080a543001a04801808001d3021dbc8014080480b010f1c8022241668002c758de0000a03cda40012080260f00868880180802db302b218805408016f923a3908054080078b46315880120ab57c00182725bc009008006170ebdc4807a6c7dc0001e080a9b10007e481200876f0900005c813c082522f00063c823008029f300293c80f0080d1b100013c80b86bb2840110080091d0f9ed4804ea923e0002a06f0a4014e03c57000542773f8001a07b964000646b9280078080d96d006a18803c389aa0000a0914c4000204f0e8000a02016c007e0802ba30832f88072,
  0x23e1b80008196d98008e043aac000808000c5716da4800a021cd8002a0d17b4000e08035d5002498802a080144d260d2c804e0803599000718801608afea30000b481260d4e20000808006fb0cc670800610464400280806f8f00081c800619d5f8003c08000950241b0803c080125f000d088074080748d0122f0807074f0d000385b6040047a07a5f40012080149f030ed8802408009590028608088085781100033081460806c5f000adc80ac0278f4003008202750014dc805c03ccac008a080f5950017c080220802e070007a4801e09d5c0000608179fb001374801208009eb004e90807808010f3013c20807e080006702c454803801f2d4008e083d6a900055880060801feb01dd84811a5731680110081c14500099880280804919015198803e08000e30608fc80cc080029300b1ac80100815bd10029c4806208019ab1797d08010081012d00261080660807a57016cec801e084e2710000788012,
  0x2b768003c08021b300ad60818a08035bf02b56c800808005816ac0fc8046080b0510020d08036093a86300000c80440804799011d74803a714558003e51cc44008a08c6fc7000028803486acf000d81678e0000c08004eb37af2881620d07f4004a4e68900024a7da4802b608019c70d5d1480f008798eb00005480a43378dc002a038b40001c080a75700556880a808012b90106f8801409f6500040394410008c0800067031ca880ee29c484007801cac400420804801006858802c04ab3000240804fbb000358805a0801e950343c480041497b400782fdd2c00200209840024080016f67d6448040024eac00620805615004870811808070ed00c1e0805c080649301dca880c412b6a000c22d01c400b40f815c01aa08000b3080036d0730a104540817ffb0009788036029154004e0807439005730802a0e35a4001401e5d40016,
  0x8044d7000d9880780800c2501afb8801408004090640a0801c6d93c8000603d6d4001208068d7004cc8801a0801475050254807e080014b01be388004100001108000492d48c1403603ca44005601c3d8010e08001cf126f7c82a00862b1b00026c804608000fb1cb9c0803c0816f0f002328802037b488004c08004a900ba308024080022300703880aa0838f4d0000f48220087c2230000548140081a1e300025480400680dc001a02696000282046f000540235380012080450500855c8036080116900505880060802bcd0718a4800e0802f290079d080a00a12b000ec489388001e109ba4007c08011c315954c80420b63a00020cd63a00030081479100014081ea76ff5c00a4080010f01b604803a08c118f000030805c080136705f068809c0806c590094c08354a57528010c08000b504830080180800a8bbd1a7080121e30540012080026b08003e5005e39000c9fd59000240c11e800c8,
  0x762fc002c0867c930000bc80b80800acf563a6c806c51c80400f0673824004a0742d0005408005f3008be88084047c20007808011c3020350803c0800869004a38801801ac080082080035b06f0fc80e056eef40598758dfc000c085d640020080e0f300020c800a07dc8800c80cbd28001c0803bb700f120807e080009508001fd0386dd002a22731000120809f8f00168c8038180eb4003008022f701f9fc802a52c508004ecac16c005a07c8b8002a06b624001c443d6c000256c9c8003a08000d308000f1241a7d00420808f4b009870801480745800427df4140006553a9800040808021008eb080142612f8003a083c9400802b120401b0080431f0285ac80101ee0040020957b6c04da16112000ac08000610b323880564ce94c008eb544c0009608043bd0019bc80200aef04002e,
  0x80001308002410f3a2100c0371e20009c1353d800fc080546103525080a808005b3066660804a081d8270000ec80280803ed700579c80741d2b640018081c8bb0009f48006080052f07cec8800a0fdefc00b6af56b8003c0dd0e0003c0808ab3000f28801208006fd00f6dc800c083a18f00006480905415f400245602fc010e4d447802805e5768007a0205c401a4081397b000cc4804601c26000a80310b0015c05bd28000e08001df0341b48024080273500410c808e0809d15001d8880180842349000138806808001c901d60880640916b000246ecef80036080013d0c4d3480921d81c8001808472b5000058801e0801bd10aa00c80d81f210c000444cf1c005450ca9c00ba0800097035c58835608012311c430c80dc89ce140032080a31f0008b0800a080177b23fcc4801201fe78003602b6d400364d9ca0004808038050240908036,
  0x801a3f005d04801008677630001ec80361aa73800560800fa71713dc80160203a00002d8bd2c00e408008bf28283c801e08016ed004ad8800a0800989004614802c09c994001e054f70002e080402b0040ec801e080020b03e7d8803c080083f0f41a080126ac8b4008c08000e50108dc802e080ebab000228800602376c00cc080028d05d45c804e0800f430034688032484a6c0028080006d0729cc80780b38a4007809658930000248200080b0fb00087484020855c4500005080340800c0b032448803208e11d900001c801c08000df080042503744d001e080001308006411dc13100180802a01014700803c087571300004880241ded400054080586d013968801e10000259d8cb480060cea900050080032b0066d080727337540012081b82f00021880160800925007c5c802603121000347a2278000803e07801aa43f2dc012405f3ac008c08008c30029a480520801087000f60821c08003f5006ca880e4,
  0x1f92001ec031398033c080319900ed9080068ae394006801a08400060801d7d0bf7b8800c7c7ef0000c080351700597880485527e800240801b411fb9e080660800269012dc4806408098cf0082bc80427c6bd800240802345027840801ad11014002a258568006c551fe000700800f0b2b500080060801ead0987cc833608000250b95c8814c0800d3d001850817808085cd000c00802c08885c10000688016080079f00feac8050053e7c002408031a900a654801c524c04002c66f2fc001040bb4c00020a8f20009408094670003d88038084918900012881ae0801c13001f7481020837ce100004880200800175047fa88018b76238000c43b5200034080861700355880a807dc58000805ea68000a08027af0ed354806808026c300457c803a080002b0efc40806c05155801da3cf264010408053f300496c812c0800e27024044835a08000fb060fe081ce,
  0x2deb4000485a8d40074080037310d86480d60801b59002cb8806c0524400336109fec0242dc55f000d638a5340014080817f002f0c801e0800281080036d0189410072094fdc0006039e5000241382d8008408009ad01a600803a2cf4fc000c0aa48c500000c80240801d950cbdb480b408042b5009b948014131e7c01060bc9d0006e64222403e223c9d0000662cfdc002050b42c009c0d4dec00c00829acd000064801e080d8910018108034081607f00019880240802753002100801a0804897000724800406f59400a408008f534a4d4801e08006410b0140804c08296b10000d88086039ac4001608034e1031e90804a0812c25001a6c8004201ccc00260800e4b003548803a035f7c005a19db20004a080444b02ac5c8150080062b26b6cc8154080588d00033c80c2080026b103400801c2a91f8005479a2e000e45e75f8003c,
  0x80460302b528803c08005cb08006a1003f81004e6c535400523a0740001208023bf052ddc803e12ab2001320ba62c0312080042dc5303880b408022bd0569308316b061cc001208033a3003f60801208c0d5700003c801207f30800360806a67000a74808a2fc358002a281844002a107190001e01de74001408024cd005b2480221acd780158a2768800281fee28001acc0e44003c0800d4f57ccdc800c2cb1cc000a0800125246990801406c548004801a878015408007db005c7083140c3fc8000a1b24fc0096495b880030080064100ed1880480800e8f5917f880980800acf0158a8814a08d07dd00004c80580805189001374812c08007ed0823d4803c3b81ac000808036ad01849c801e049ca8003c03d21000247e3d78005a0802b6f000a0c80f6080006708000d303e699000408010912453408054a17bb800240288f0000e,
  0x80050ba0d924801c0c20dc003e081a995001d48802201d5a400500804223001214803c1ef18400460804bf1015f008038284f30001006ab30002c0817ad30025888004080efb3000390803808f21e50000208006022b8c003a08030df021ba080d40803bb900ac588016253134008c02faac00480e7d9400101bf51c00300800139058164802008002390110e480280800bc300e7cc806202ef10003c080048b29fdf8800a081234100045c80b408004a303b12480f60a17f00072081c40f00089484a008047c3013b1c814808011ef002db480c001a31c002a23608800720811baf0000cc80020800025432380806c08001eb0134c8801e0818e330001248036082fe6100010080a208000ad0b8384806a080017b00b83880480803b39007b78801a13030400280810645000234803816202c00720800199176f80800608030bf00c9348040080051b00795c800c020724003c16092c00b6,
  0x8009430036a8803008001cd747d088024108cf0002c08055790008c8804e1264ac002a3f7c8800303b5ad8002a88012c003a6190e0001408006115db7b8800c0d3de0004832173000b26b2f8c00f0082f4fd0001ec827608006cd013fe08026080205f000fdc800c0821923000934801608005f3dd92b08068089f539000040805a03ff0400880857c370000fc838a04f7b800180a6fc8003608006fd00b1b480380a5704003691c6f0008e0804a0f002364802c0801ab90015dc801808022e1000d548018824cfc006a080472f0033a8801808059bd002f888002080582d026884806008053db00049c801c411f84005c0837e5f0000648018063c4c00129e4d10003a8528ac0002139f2800fc08000710d5fe080128ce384001e03acc000ca045b3406f00800067080014b07146d00800800cf118b72c802a08050ef0150b880580847980056,
  0x10d71800020801ab10037ac800c08ab8d7000094804e04b9800034080312d0011e880442e5430000c0937b800580805b0100103880083fe82800b20800b5100cd2c807a01ac20009a08021850007d4803209eb537000008804003db18001ebed13c0032080098f85fdf880f408024cd046d4080920800301008974857aa0be28002a08016390f6a5c8042072bd0003e08167cf00058c801c021b7c007e08fc109000060801a080024108004e1006bbd00124a65d800547aabe000340800059080008b08d8b9006808005293929f8803453a480002c08655ff0000f88030040ac8001c1455f0005408e848003808127df0001b8805408065b9000e908064080658f00229880ec295310003c087898f000118805e15369c012c08011a100a674802c05131c004608016bd02c640814a08054c500072c83ae080210d0039308036080299b04b33c800e080009708002690a66d9004884b0480040,
  0x800d815ee220800c080006d55868880360801d7100656c801e2f4fa000420a904c000c08487e10000bc801620824800260802665006494802408002593f0ae4815a080398b0709b082c00803c0d00c59082d008050c900623080544986e8002a1fbf64002808000fb04d604801a0800167065f9080405b323000140af29800e408a0b170000808028080f58d001110803e479aa4001c0801b73001c2c803c5b6fd40024081867900015c80180800cc701f70480560810a0004802e4f000764c0ee400ba059a900090080207d0879f080183f276000122e73f400480810d2300114c802408436490000fc806e192bf8002e09e0d3300000c804e0802ec1000f3080200cd990009a051aec01ce0800aab02c4c082e2080094d1594bc827008007510138848008191aa4006646f240002a0308b400100801bc50f3ad480f80ea88c001858e064003a,
  0x8019a9002b0c8366479d7000040800623922e4880080870ed30001d8801003e7780072545eec001208099c70004b0800c01d868001a074774005e0805c2f002ef8800c03de30000e08184c7001ed4807008003a186e41c801208001af009ed08074080f8a10001288054080012527a18080060800fa701c9cc804c602afc00120b1678003208004a30091cc8004080021d080042500912d002a080014b6e19188042080041b19bb1c80542da194004407dd74001611f1a800960808867000dbc80180432fc00840800239046cbc8044298fcc003408001b103f5ac802c08050b70009f480580801345000da480d2081321f0002e8836c0800517003b4082300801625007ae08028081e9230009f08086125b3c004c08000b3075d74802a0b2f9800020806b3901c52c803a1426200002086511d00014c80a8da4bfc0046080022d030fc0806c0896cd900001880a207731c002a1403100038,
  0x121500005c046b680016048204001e08010c1038fa0806c0800287982038803c0801cb504ecf0804e0800419008964803c080030500a1c4802a08003a95a80e880140ccb0000a20846f430000c4810c080808d0010a4802606eb58002808016e1032ad8800e08001cd09ef2c8024053114000c0807e43010324801e40c9f000b2081177d001a948056081231f0002c0814a080083f40564486540809f2f0002b4800a08e410003c08003ad0299b88008080430f000428801c08211df0013b08012766ee4001e57af50006622b3840072082f94b00006080ba080035f01cdf480206293a4003c083143f00004c80460801b3105452880d40ba4c000120803401000b9c804e080169f086b00800a4bf744001407ab34003c08020e701e104822e08008f500bf30804c083bccb0001c8804e080f937005844805a3618180014081b9d70003a0803a08000670cd2e4807a0af7cbf00000882f45dc010011a,
  0x8008a5001ab080107529700036783d14000658978800180800a7f79ecd8801e08002230d24a4800e080de4f0024708024080144d00171880721602ac0022080023b183de080060802683002c04802c080071362969c803408012b5008274804208003972a2d3080960804459007a1c812003837c00023aade0062403c368002407dd5000e84972800078230cd0005a0846fc900012c802a08047cb001968801e02361c000608000d331b5408002081934001e080173307670080be0c2754002a08457000d208004810109ec80080801d6300161c80160f459000080a0b400036193b2c0024080e09f002ecc804808006b914a19c8006255dd0009a08031c7002bbc80ba0801445038d78803c0810715000150803819e5e000a608012fd01ded4804a0803577002c808042080044f17341486b8080cce5000564803008001eb080023309bc4d002c0803b5901636c80240801645002b548046,
  0x81c637000dbc808c0800da3111d0c807c0806da5000bac800c08001cf4b5e148042082c9ad0000f0800803280000220814c2d00032480421f11a800e008824590000b880a00cdf98043a03a1b401140808ab50001cc8022080065306cdc8801a05cfbc000c0770fc000a0801997001a88802a2ae6f4004e08003290890288050033aa8000a4104fc00301f3164001e5c51e8000e0802add00a55c804c08005d1079a04803e0239c8003a0800727003264808a5bd40000ea0808fef00498c8038082e60900030480280805567001c74802c080109d00172c809c1a3dec0036080100f0014b0808e2b770c0038941704005e2cf2f800741893400048080044f00355084c008028ed00ce10800c08003cb182ec8800e1b2404000608145c900307080300801e17005bd080220267cc00382eeecc002a026d68014a099e95b000014813008037450028748032,
  0x1cd1c0038683a44001c08003f50520a4800e3328d8006008009a90058b8804813ed1800a003f138012c0fc7b0028a44537c0004080161b0138fc80440801025012b84803067118c000466b844001a0a3cf00036082fe5b0000ec80180806bbd002884802a0804c9300514080300802bfd0008e0802808006cd0778b0804a0892c7700001c80ee2800005357960802ca5cfb8013008001bb2829a882b2080064901293c802c32734c000a29e908000c80dd8000740b8bc8009a08003a10129b480d2136d40008c0801b59001288802828e528000e080160f01d9b48042c1d0080114080064d0c7010802208043af003bac803058bb4c0032080069d00353880120800a310683e480900800b1500485c806c0c9274004840a9ec007c08000c108000df168b35004202e92000da5c4434008a4ff8080084080303b003230805808000430634208012,
  0x8522a700005c801c08189a10008f480120801a051441c880022d3d4c00c4695ea4000c08c42400300816073000d14803608007bb004cc8801ea09734006e02537000120800bf50da96c80cc01eacc0612079210009c061b6800180a68537000008807e08009e30997c480040849681000054806077f3dc001283da800024106098007208136f90002c48012a9b0f00008080017b08002a101a8a1007008002090210c0801e080008b08004d501fa050014080011902a56c80840806f85018cac812c081c7fb00011c80d20800b1b004bb8800c08178430001c080640801345002358806c080163d00216080300800083021840801e0deabc002a03f7b002b283a81c00f202ccd801ea080155f003b6481a4080380500194480360722a000140808580070888df8002a0800be90cbed480262388b8002a080132d0022e480d006c00c000e1bd2c800120801343409b7c8034,
  0x84b87700010081069a2894003608000e300fd68802001fbf800520804d3300039c800208041ef00c820804e085fc1500005c803c08009ad00293c801068574c000219296800ea7a1efc01a20808ee7000ed08258030f60002661f79c0082080222b00cd50806808004450f3280806008008e90071c0800c0800aa90015c880a6040fa402481319bc00d827fbd400f0187f3c008e0801741007260800808b66c30000b0804608038650013d4801802f0ac0020080b729006994807e0803ee10610a880220800e8f070d34801a7f10200022080c4570007a48026083dfcd0001708058085def50001e080a80859e0d000030807a0808f650001f482da0dc84800d4080595d021bc08204080066500f908805a180a54005e880f98002408000670e1c0080424974b4001806ef4c002408003ad10404c812808017e9007bd4800419da54003c08658d5000084803008009f7d95bdc8020,
  0x80015d080069d00ba55008008047e101850c80ae08025f9078ef8805808007c3203f2880021ba6240066a0deb800240e6d70000a097eb4004eb0f3a0005a0819d05000114803c022e54009c0804bcb00c9e480561242b0034002aab000b40800d2104c27880f008015cd00e058829601a254002e08022bd0bb08080020800dcd00848c803ac3a2a8000e019f7c000a109158001ab43b24001608168ad00064880960862bc0026063100002203c80400bc40bf5c0012080b08700046080fc0801d71004e88801c633b7000480800e574855e0802a02f5d400080800fef59b0f4803c14240c001e361ee80042afeab4004632830800b008001370262e8803608008830245d481440800c830019fc81060801de10cf528848815c6680004080b40b000240802408007730051d88006080043fa3acdc80180801d9f00aee4805023807c004e,
  0x1427ac00540940ca100000c800624dc80007e08000a7032d8480d41cfa4400b4082409d00019480b208005b36dc59080080801e2f042800800c080465d006ec8801e080020b08002dd057545000c043e94008e0800577060d6880440802903005d10824c080043f00c508834c080543500114080ea09870c001e0801087024ab080060836dc00140851107000044805452c9cc002202aed00042081a82b00039c801402e6f400289c18fc001e573df800860809f5300f74c8052099b1af0000188030080023b009d68821e0814f5300040c803a02b12800ec080015108006c5010841002e8e96d400060800175080035b009b2900321214fc001c08000e908007d301875d001e184080000c0804d8300499880b60807ead000c7480be080316d0067808014027368007e080646700121480341bbe4400f2080011b6d62b082a001aa500114618fc8000c0385d000e40222680004ce79c00006,
  0x800c252158b88030080026900951880521e092400500801ba700215c80c601b9c800160802029019e24802c07f8040030080276b000ae4801608001b7008cb88056080298301723c810c08015f701b5c48036081a3570001f88026080e1350002448256027e10028406f7d801aa08020a1010f648082138ff0007e83033400600a80fc002ca2b45c00041d37b4003606bce800380808b0700e728807031b70800180800301006708804a0d04cc000a0808ce900cf60800e080042d01b484806c080148d0092cc809005050c0058088f38900006c816a0212f8009c08110f50004108046075c9c005008030b9013dbc82dc081467b000934808808008bd474fe480d20800ed144bea8800c0800257027420805c1fe7480028080206300955880440b8ab0014405b8b8015a701b740018270774001ebe28b8003808041150006b8801608018fd012dd4800c,
  0x82d6f7000378804a07ae3400480800a6130221c801e08086d7008368807c0830aaf00009080420463d400362708a0004a080082700417483580602c4001858c8e4005008335390001b4804c027f54000e0803c29001f2880b40801df9016c7080b80805b25002100828241ac240140080427d008b6c8010080009708003f504815d00480852cc004e214170001419d728003c54eb1000fa0800551063d44807a08005cb057f38800c1b3fb0003a26886c007e080002908001c99f8fa1006822bb30000a037d4c0002255a1800280801ec10231d88074080095f90470080ac73fc980032172bdc007e1ec8a801500809737000338809a4b0da4020008013f3013c548076080155f0106c8815064eb88032008034450019d88042038edc0016081f38500172880123cea2400c8080009dd121e4800c397714000a080008302482880120800bb700486c806e,
  0x80a81d000d7480d28f1540004a025f64028008191710000fc80621ce508001c080003d080005905f3d1000681ab24000608003970053e8803c08016ed004920801801f710001e24cd7400960903d8003c083ab2500015080441604a80006080d72100064c8048a178cc000a19eb2800480954c3d000018806208002510635ec828e03efc80064080052f00af20808008068390114a08010080150500420080143f7f48003606d23400160800029080003b058741004208133d30001a4801814577c0006080014b04c680807208c8bf300009c800608019a90764d080262355d4003c07e88c001e082fe4b0000b080a00800209012e108002098d74b000014807018236400f60a368000d4028258028009a7b80032085f840004080069d8c0544805008822dd000094800a0802335071508805608005b3040f4c80760804eaf005a6080187789b0004223ae7c0042,
  0x2ef1f00160d786b000aa08071d100060481846d9d340032080b91b0021108052080055d004f74800c080009d021d148002220a30001e03b7d40022080ed2f005f7080061600140078080276d002f7c813a0804831000ce0811a0800c61001aa4819201ba8800a8080041b006a1880222d10bc0024080035b04e71480fe080027703eab082768ba5ac001e46aa5800309b1cc8005806db78001e90a1dc000e08000ad02cb6080280800137095df08012080017507758c80bc0801a35118f64801c29a26400fc0f3804002a040b30001208010bb01bc9c80360800c410052e080143f6278004c0800d5500366082101e0cc000ec0801997001708806c07e230002e27906c002a0807fed0005a0802608b378500001c80180941d9d000034800a400000363ed70804208001c108001f302da2d000c0800d2d83a0cc804a0805dc1001d20804e0805c7d02b6fc80060a93377000008800a,
  0x4fab14002a8628f0001a03aa24007c08496c700006c8038080280705e8ac828e0a9d42100000882e07ca8380020175f4803a0970ae8000c02472000540805441029fe8800602aa44000c814a7c006c14af3c001e06414000203b96000064880ae80038082742d000458800c08008db001e50804008000ad037650802c052f28000408003130800665007b3100387a8d6000400803c6501cce08060080017507caa080b00810ab90005c0805411c9f80034081a53f0020d0800c0803631051ca88044088ba77000050804e0e3c84002408001f3015f5c814808003d702910c801a08022bd00edb880c4082a05f0004e0803c0813379000318803c0800287011bb080c8080055d00e0e080901a74c0008e080130d170c6483cc022734006602c040001a5de5e4000c2baf14000608016cf0affe880280899d5b0000188038093308003a28baec0092,
  0x44a48c000c0800043080006d097f2d00b6671eb8000c53675000040801e6d010f38803208013871b20a48054080014b0c5984803a080025f11302880142422a0005208056330052a48008643b4c003636e8c0000632e57400040801ba7082d64810a06ed980058588a080072080564b000624804408033c101492480180802c9f038f3c80060265c0001208265550000a4800a2847d8003208005991a159c802e08002771a365880aa8434f400a091a03402de3efde800ae08003f1792c4c817a0fe3f8031820fee8006a64cbe4007208024a1016ec080260827b750000648004081851b00051c80cc084e6b30000548042d93ad000080802e07002ec080240803d1b005df8800408002f9014130804808000c106c1208030080002b080005306e701005a2b3e54006608019db017b80801403a0d8001ca9afa00006082f4d7000714800608058a3001548800608000e54773cc803c,
  0x809da9002880804e0800641005064808408058d501107c806c48e3c4000c0801eef05eb9c805a151a280038123628002e022b5400e60805eb700ade0801008000679d2d80800e52fe4c00540cfb4401780850f3b00006c8056026660026e154074001208001390800259045ba100360800ce500243c800608015f70054d8800e080100f059d7c809c0802417002d14812c08009e300a12c819e62a440004e080110500311c80660800b474ecec880180937a8002808032f900fa688024193d10001408002090082e88004058560002a08004ff004434804408090df00127c803408003d1068ed480080db08c00520381a80090080010f080011500d2d9022a080375d001e4c84b41f290c003e2b2c70001c08002ef019b48810208013ff04581c801208002ab12b31080b4708b58001408023ef02fe60802a080220f007ae480400808ec70014048038244564003a0800f0d022a58800e0803e0f01c6fc8010,
  0x40b69c00660800071032eb080661490ac005a0800ed105679080380814fef00022080460802e370006fc801403edbc002402b42400c408024af002b5c8014436a5c0016052c98004403f2000064cebf08006650b014006c0829825000294801e023e3800189c313800300818d1f0001c880380f79e804c008006c50101e8801a08000ad0dd8c4802808002336ab6fc8012080028d09e13080360d0b0c000c0799a40038090b3c00340ac361d00000c80060800329008dd880360800f592e4a6c807a080a8370016b8802408000430df660801e3fd2ac002a0800c25008c3080a819ba400276080303b0007e480360803b3903a7988012029924004608001cd02cb988026038fa4000408003476956ac80060803623001158810208001f7068a3c800e01a0c8001c080d12d0016808026081e5bd00056c80e208056750016508038080007188b800802a081196f0006ac8316,
  0x80c62300342c804210558800020913cdd000014802802fc4c00840800dc90012548038596aec0016080071f085890805a0a2c24005c0270d400341d40e4019a0801567001eb8803008004cd08d958818408015830587a0825a0805aa1001d3c80c6080017b07c6a080c0080139d0020208034208bd8000603797400120800419138078801e08664ed0000e4802a08024cd0a4f88800eb5be9c0036022cd0002808002f573632080680801537001c9080fa0835285000114804e0297c000a28af89400664bd1d000060800d1368937c802073dd34003404a7fc001e0240c0002c08002ab822e48803403ed000170219fe0010ec1f5c4043208002dd7dcf6080a8080035f01a810803608001c9080028100c4ad001c0ab18db00000c801e180000ba7c67080303dcc5000800280100010080074f00bd90804e080c6650001ec801208001a317a9308012039ccc0078,
  0x81a579000104804e0294f8011e0800611061eb480260803925007310800c08002770b58088006cebc9c003a04c638003c6bdd800018ba3870005c080138124e1e880a8080374f000a4881320803dab0005848022082773f0000608048080033d8e9c5080e4258cd8015e08051b90006dc821a173748015e0800dff2ec8a48168080163d001fcc803608012730018e080220804973000bdc802a117c1800a40800593043d8080e226b70400180803ec9020994800819432c002808006850035c4806003fccc002a0800a1f04fc68805408000256bc610802c01aa98004047ef680056080f02b0015348006092dc6900002080d808002f903eb708070a4a75002720f97e400360801b590b3800842608016eb0bc404807808041bf0024ec802e080004308002a52e2139006284c7ac0022080007f35fe2080500ab4400016080b6b30029948018080f88d000624802008f6f8300001480580426cc0054,
  0x377624006602611000e80801543047760803c0d4028009c0cc75002c0080039705e61083000804e9b001db08034080011508002230c74b900420801d4113b9b4800208004d50ed08080361baa0c003c3b2a240012080015d60efd88006031da4002e080a1050018f08018b3ee60007206f27c004e080076d50cee080180f8c10003c770418004a0352ac00a0903f24000e13e118001608000e58d03b480549544ec000208003370811f0801e0c16c400fc080276d0264d4817208948af00004880de4c2bf402540800119080017b0316650126080568300cc58822008004ff0572b8803202bec4004821e954000a1384e000b408015bb0037c880263d71a4004036b1e4004408003b3011d8c8048080244305fef4801c088ce9100012c802652bcb0002a080011527743c80580800313064e6c80ae0273f0006c080147502e6f88084d9b690018e,
  0x6c7c8007295c4fc0134a129cc00b20800acf559f38801208101f500072c809c13fecc001e08009ad26a18080e608001c108002a10095a50456080121f002588802408039010161c0801e05b324000c0c08e4001023b674000c08003594605b4801e0281b800088f3d28007c080177b02fbb08014081afa70001d8822209d87c027c17174c000a029da8002434bed0003c0dbc1800500801d3f016f5880040800233080035b029731007e05805c0012080030199ab9080060821ce50007ec8006080169f013218802001c5b8002a0802dd30286e4800426016c00ae05682000ba07e1d4003c0803f3b0009e4802a0800f670385e080120814ce700015c81640e1f4400287bcaa40012082f6150000c08006080009708247c800208023f30421d080041d029800b0080621700e5d8803026af38002e08006cdb187fc80300884c1900014480320893f80006,
  0x8008a503a158805617803c0094080823300564c814608007c910694881cc080028100c3c0801a08007091992dc805816bc24001413ff1c00a8048724006415f48c0020c15d9c00e80802417000bac80129c2388002008034ff0006f8800618f07400ca0238c8004e080046300fa8c818e0806ccb00c6d080424554dc01e408071c3001c74800e0804b07001078802802209800328684140028579c9c00e60803a6d067df884080800971001fa88022081a8f90012e4803208082cf0034a080640806607000738801e080026b09858c801e57ba60003803d5700024080050b01ab588046080034708424c801e08026350041a0804aba7fc400280800509005cac801e08001bbb92c8080b40c06a80012080011529e584804208000e901e09080180801615027e4080440803edb0016a8812008031b100983880180842efb000038804c0702f0007a0801025003e4480ea1520380010,
  0x8d3a7d00002480622df51800e801dc5801080801acf0052688024080001d08000952bd0d1000808006fb044c20801e0d73bc002a080047f63de1080be08213fd0002f4804a0fbf80000608311cb000094802e08278590009d88284089b44900007083a608a34050000e4802c0c30e7100000480120808a85000208804608000e370443c80260800aed0025f08004064ff800c0c3a9c800083a2ff8009408003717875308062080013301586c80600c3e47500000480223497580038081762f00029880060801df500233c80840800b1100f074802415443c001009fdd400626447e8001249a05c004e080736101305880906f7ac800583250c800b408002b3022ec0805c03d2f8007608007f700b87480c00f2334034e080033d367080800e08996c00640aaf1c00441ceea400180f31b4001008029d50006cc802a026190001a8fb384005a4eab680028,
  0x801b83012400801ea40aa4000a08003370045f080aa26408c007e08001f30e84e08028091410013e080019929462481c40804ecd01483483a0080018d08001b1036685000e032d50008403629800ba080e54b0055b480a8080344501117c800408010730069fc802071c3440042035cc80004c1b3f00006080020901a16c8020090d68100001c804808629a50000348058080863f007e84800c12dca400365b17000018081cb0d0002108008080026b08003d10085c1002a8f963c005a08002e300db08804e04f81c00461ca070000e02572c011262715000920f520c0028080093507764c82a2348ec800d80aeef802444c7460004e080191b02139c809208d33df000020800a0800be91ad2ac80ae03cb7000060801aff00420c800208001e7519aa0805e0d4d6c0032080107b06f100801808012b90034f0803403d24800a43587e0007c08018670a18c88006,
  0xc1ac4007808436730003b4809c0801d7101968c80260a91bd700000880340803db500693080600800359021b108050080006d02b9d080180eb84000100745e0001248e994001a0803eef03689880229c1e8400ae0853a83000288806e99094c00840806ff500025c83c00801ef7005b948040080015100b9ac80e608009770dda58805a080022d00aedc800c0801ab9096f8c8012080a4e1000cc88016080013700bd24806e0800a610bf180801608000530800265077eed0006080017f080025f014d190092080156b001594807c08032ad002d9c84020800119080015b028f39000809e7637000008803a1bc18c000208083d5008da08010080fa99000180802408f658003c08001990a3ec0806c526428018c08000c11839f080de0800257305a848224080179508368c800a0807e55000288800e02b1a40052080164f0b2008807208008690e3f0480142704c40018be421c003008121db00010480161690500044080022d2fe108803008016d3000e788024,
  0x28320c000c08024b5076c2c81400801e170050bc80e2080070905656880180801b41015fd8804e080037304cf5c805008001eb83d2e48006498e3000341a056800440606a000180a58607000010800a08004690044dc8032d4d4b8006008092d5006c388084088131d000050800a0256d402dc080139d003bdc809c080267b0032c4800c0c8514031e0800337b18418802c08000c5599c808030025ee00072080963d00104c80d00418140002080038f008308803c055ca0011e0800c9d48c63c80200801b65002b6c8052632a0001640800a97b97508802a05d37400420890a030000e0800a07bfcc009c8db73c00fe08008219290a880d8089b9b90000888024080076108008c3001ea10034080b15b0019f881688132e8002a0ea9b4003033923400200800a210217cc80580807a2700062480b6054748018c0611c0010e080043f00bb9481ae21d068004a0c68240004,
  0x5db4002b4080058f003098800a0803b110010a4800c09d05c00800789c40070080016f08005990122350314080092300265c80b2b00ac00014611bb800360801b91006c94802808d692d00005480302a06fc0030080236310401c802c07b22c002a067b70003a445704003201d0f8003ac9093c0014069f64019225182800343a5e7000420801d5d037dac80840c0c84001a082c06b000130801e2458fc005a02f2c0002208013670bcb2c80bc08000614dbffc81ea080095f069ff08020081576700089080dec8599400226e0a9000ea5bdd24002a01bbb80068022d78006402457000423a6d7c002c080788b0088dc804c0800f0d10457480780a74fc0072080045d0824e8827c08018c700baf0803208000972c979480360806f790002208070553d4000c2080102b10f3848168080bc9900aa5c805408006835b18848130,
  0x80008308fbe480d8082e6a90002fc80fa08078250016988122188aac004608001fd28df2880200802441012b3880120a0f040036082050f0000b8809c08006bb00a5d0803c03e818021408054df001b30801808030ef010bc0806c08556af00004880ce08013910200cc815a06aa8800560adf5c005e08008e909243080540800c953e76d88068093d18002808025930104e880241837200036080d4f90004bc801208007c31ba8f0804a0243f40042080062319a16880460800bcb584e2c800e0834f13000070800608000b302b0ac80789dc114002a0800101080013d04de01000a20460c01463a29e0038a080baaf00019c802e18000115d2eb0802a0239f4000c3c9144005a948ff0004212ecc4007a04590800060803bcb0280248046080a793000cc0802c66a3d800160800905531abc808c080038ba58fe48058098320500000c807a020780001e838dfc00066a3df801fc,
  0x27e9001b4144768004a080045520af74800a39c7200038081600f001e50801c07297800740ba25000cc0a9b6800f60800dd30013fc8042080e2f300057880a8080027714afb8809a080017b02a63c80147b47440006080721100da90808e2a71dc0014d2f26c00040367ec006208016e10020c08016080159104929c808a080183500510080240d7ce80018c689b8000808022ed0783e880120b108c00a6808698019e08402f100018c84080437c4014ad0dbf800c80802419006fb8801c0801181001da0805ca175480016093193900000c80743a926400344bfec4001416b23c00126eeca0000c487fd800820802225000bf4800e08032b7000748804005e1e800c2025ab40010c46d1c0036b839f80056080122b000fd480229338280062080434f013ccc81200802f4b0011ec805a080031300d4908072,
  0xcc3f1801e60845c3500003c84640813ddd0001e480180ca212f0000048024080adff00211c80100800281008c64801e0806b89002760809e713b3c0018080033527b8b4807e099cb8005417227000d0080026501095080660802d3b0120b4802008005ad0421ac800406257400548994fc004204ce9000064b219c0068080821f00056c807848265400280802065014e2c804a0800f07219b008060050ec0003621691401ea0802329001200824c0809b59000258854e95c524000a08103db0001388084080003d080006503ca51003008038330016b080145dc148001808131150007e88028083689500046880500997e8001009c55800020803419004d44800a02067000620f8cec0006080dfa30001008012080f0430005e480100804c730004a4801a2043e80024080021d125840804008003ad005340803019a3a00038023bf000a0080233506a5f080720bc694030e,
  0x2119fc0396081967b0000e0800a0800b29003294803c0252e4004208004eb0a2c90800609746400120359a0005405821800300800101064cf88008072e38002e04a4b40008081d56700007c80346e0f1c002c485a140028080325d01341c80c0175b24005a78ac08004a0531bc00ee080014b1f58588074080366103028080d6080153d061d7c8014a6eebc001602e980003608145c9000b348054084861f0001748012080f521000258802a08006f10d3f1480b65ea43800f6833e8401263eea30004c08104ed000168802630ecfc004064d1cc0006080033b0ba66080242300e80068253d08002e08035b701788c802c7e590c0034080119b0cc5c48030080928d001f74802008001d313162c80e402fe9c00280803b81000b1c802408199e5000144802408000954300bc8002082d0ef000160803411b698000601d9ac0072,
  0xb7af5000da080100f00ac94800cc86a8c002a0804e53003290802e88d844028401d7bc00067c7180000c394808003a12aa34005c0800c250032a48034057ad4009e080954b0002d8800c08006110a0a80807647e2840014084a36f0002d4806abd01380086080062b007394810ccbd0cc0354ac01dc006221a4f8000c08273f10000b0801c080052708b7b8803e01fd0c004e065ae00064084e1c100007880024cb0ec000a08009590045c0801408006bb949a6880160800f9500420c803c0800985011dcc8018080244300c93c80146a4e6c00362755f000fc08000e508003b307ae59002230f18c00540803d2104497c800610c740001e081ab6f00059480ce081c5c70018e88078080269b012988806c0284e00012082157d0007e4807208bf63b000058803008000ef010ef880fc0232c0003650e3b40070061f440068042c04018c,
  0x9fc9f4003a08035ef041958801e84261c004e0d5660005402bab8007418097000040800e4b048498801e080007f080015b1489d500180800e5d01eabc8090080fa5b0001148012080565f01b378804eb0ebfc002a080037700a1b8805414994000a80883a8500009080060800d852a26ac83a4080045d0043e481fe0310600058060e100006080013706f1d4801a02b1b0000c0aef56b000008800c08004b1b01100802e1b5634006e2a8cf800160802a8b04dd5480380802351000a4c807008003fb0059c4803c080017500ac44802a02fe80002a08002574dba7c816e0f375000724b156c00800c2e9f3000004804caffcec002c01f4d40048050ac400b208008e9670518857e096e44002a08015650457188018063ae80028221bf800320826f2100007c800a04dac00018081b37f000210805a16e47400020800c9547b9b880a008003d701a6588084,
  0x83a7e30003cc801e10e2700068689920002e0bc40c00322523e000640816b7d0006d880240800a1f00d3b081ca48912401ba09bfe8005608002c504638480040839c4004e2191c800423fbdcc00060813ed3003198800e2ef37c004001de8c003c12237c007e0c8fe800020803c6b01e014805a08368cf0000a0804008002778719e08068126b9000400803379000c908006080009d08000fb017695000201d74000663db80c0012100003d08000c705573101920800083080046901bb9d02b80801e4f08879c83fc19c9e4001e0800a6f003508804044bc08001e0254ac0008029a040070080011b03e4248042080c301000138802a03555c005a080033504a79080840800c5b00b208801e0813eef00015c800808006d36245e4803a287568001e11c9dc00020ac1480004c41040009208001df246c4c80040800515024fb480120350100002,
  0xa4928006e080048b0056bc80120800e8f0021f8805208233a1000a4480a408008ef001c9480e80801a35005ab4809e083b08f0004c0817215096c00980800ab5001cfc80ea0fcbf8000a096de6900000c81940562dc0046085cbd3000030800609da640090080033d07c56c803608000df08003b9031c390020080158f04bab8803c0c86c0002e22b1a40012080477d000540805a1a196c000c1a3934006c0800fd304f62c802a08001e700c198800208089ff00524c803409588c009208005ad02faf8802202c9c4004a082e2050000e0809c15243802580823ac500114880e2080001d080009d6b088d0008396d24008204f3e00050431b00004c02da9800382806b8010e0863a3f00017c819c56ed0400a2080518f006de08068b19850002208019db00aac4806c10b1d4000ea9be78002e07164c0008080016f08acc4806408000b308000e901e00d001e0820dc1000138801e,
  0x842f2500007881700800fad2cc728808408129830026c0831604a4fc0044083aba7000434805e0bffd0003c080e4d3007638800808005d1031808800c0493100046196f4400620807a27009560802808006830726f0802a020034005a080c731000648802624cb24002a0803059004fb8803a07b444000e08001a5080051b0134c9000a5e66bc018e03baf801f00800455267e2880fc02fa30005c082403d000b088460082a5ab0006a8804408653d500019080340802353002d488098080f9a9000368801e1e757400060804a2303a93080041b5a7800061e873c003207aff8000a0a30d40008080cce9000364800c081dc8900067c80b8dbf7d400a80804ce70002f4801e089dc00044021b38000a0ed6fc0030d756bc00482cd15c002601cce8000c092bd0001eab68b400d0098ff4018208008bf001b7080122c9f8c00ca,
  0x805d6701bc48801804bfd8003c08004a98121f0808c08007db073138814208001fd08002bd007b0d0026210968000408121af003c60809c08000ef06a038800e080de61006f14835208035e700dba8801e5aceac0012080195b00412880720764ac0038194bb400180801d1b0071448028173214046a08041ab002420800a080018d04e3fc806829ff44000c080008908007eb01e71d0072023d80003a0800751017cf4800611eb000020080064d4a72c0805e0f629400ae080024b0d3728805cb97fd00022086179f00006c80140811629002764807216dc60004604b9b4001a080161502a2e0801808a2b00046d26bf4007402943400608ec90c0036080229d070690800401e018001e0802e010006fc805a08012fd00eef8803208018370148b48004080060d01ac6480200800c0b009a54800a1e4278006c08024df033780807408c31f10000988172046e6c01a04aaee400a6,
  0x79b51c01f4080101f0052e4834201c33000600817a0b0016d08082313a1c00688c61f40004081684300018c801a0800869009bc0800a08014bd002a9c80323780f8004c080130d00249080180800293023400802608022090c882480580cf864000c080b2c30002ac800c23d54c004208001eb00d110800208057ef0005cc801ed17f7000c4080bdcd0062b882a208010c127d58c8034b43bf4019808358e100014483960800049080006d0acf81001835433000240d8c48005408002810152a0800e080fd850009f48048080782b009de4805208f4f00050080017b0e665080100885e2f000030801e0a02fc008c30a6dc0036080329f003b30801208058a9001e64801208019ed00dbe880a608002090b5a1c817c2dc55c012c2ca0dc017a01b5680078026558000a080849500a4dc800808050a100e68c80040806d0f0010bc80620808fb30008f8801c0800fe911fee08002081855300146c8052,
  0x9be03400e208005170895c8808c08003d102b880800408000b3080040f01a1790050080457f008b58806c5800002d7046ac64c8b2318003c035490005c080010f011098806c0956e030000208030080067f00410080220800de52fb2fc80300e79e4005c03db14003a2de0d00038080078b2fcfc080220a9a1c000639d290000e1a7554003a08003c703dc208008080399b0433d0808e2f970c00320854e7d000050804e4cfad4001008009f501a21489003aa4b4000eb0e808001c663b4000127e7a4c002c0816d8d00181c80820c78c000620f3ee40004bf042400c203e7d00022080001f080028307913500081270b400280800dfd10287c800e0800a2100a0d0804c0800175080023b01420900020346040048117e7400462b7b0800e0c09ff8005e21d1f4004408007bb3aaad4803653b3b8009c0a5910005808005570bc5e08192,
  0x80035b05d63c8042485ad800d408013df055f00828e08141370000c4825803e824003008002f5107b7c802801a124001e080042d0073088024025200009c084fea30000a880380800061080007104ddc9003a08001e71fd70c80028d05e0002a0f93d4005a08054d1000338806a080a59700051c809c6127ec00360322200048080005918c63080840800a3101be8880120aa6f4001208014e7001980806e163e8c0024089903d000074800427447c0020080191500170c80041e786c004e08006f1a547d080a8080052903b2e082d09b028001a6081d64d0015748006031d380006d3551400c60206f0006617558c00120801d4b023fe0805208019ed004df4804e18aaa00024353e38000c3ba600003208196d300079480e80a168e700000c802a08007cf0a87f88060144c1800440800fb5000e50800a08005a701a94c800e44e600005a0226840078,
  0x69a81c002a080175d003368817208207a900099c8116080220f005698838e08003d71d7b048050082dbe100032c80640bf0ac02a848d324002e0802e930005e880380c8e88001e6f36140046080060d453a80800204b0340078bc7364001008003fb00660c804201ec78003808a4f2d0000c8801602e47c00060c36c0002008003555e7900801c09b298006eb4923c0066080166d003b60805224d5fc007a1d037802f8084b4f30000a88042aceaa400200838e7b00016c807008000e90d8804c01a3c85c00094024a38006e08265b500014c802401dc6c0022080dac30010b0801a04777c008808d1bf100003c80ae08004a31c5150803008004090150f0805c08073e701a0a880600818c970003e880a80801a4d009ea88202066c84009c08005117bd9bc800c080894500477c800814ec940096080085d001c788004080749b00e250800803b9c000ca,
  0x8008f500faa880a60817f5f0001a4830c08011ef005ba480f09fc41400440f44b4002a08018b3005938803c08004e1004c908030080074b5ae050807e081f55b0008cc8022041d900038080df55000400802401f4c80096080305503adcc80181fe374004024a1f4002408027ef000984806818da840046080037101b048814a08015490d653c804a3aa3b0002408028f7000a18801e0803a1f003a4c814e0862851000030805a0827c2b00036c85dc080059926a054804e080014b072a388018098ad8002608136e5000e44807e4404700024080b713008d888036086ffc000c060e3c001210000470ad080800a0ed93c003202dc38007008003350352c8800e1b140c000ab00d48001acf8a14003c05ad34005801d4b4005001a29c00280801675192f54808408009051022dc800c08001330d64648098082c1350003a480129917c8005a240bb4009c,
  0x80018d080019900fca9003008000c50d52b8802a08054f700182480329c1b70001e6633d4000a0802b6f0111c080022d247400c02093e4001008ceec0036023c10000e080279b00079c8034c6f78c000c36dbe4000c08001eb1076ac835603cfb00060250e50005e0801c5507224c801809221401e2081177f000da083d2042334006a080db430001088092080103d0959bc801c09257bb000024800208083330024c880121443f4000a247050002a080c42d0009b4802c130d24002a0311500004080015d1f1d48804e032a540030080314b03e5bc80500800a75044df4803a033ca8001e08001070bdce4807a08074b900b0188004084f000024080027704bbb8802ccd3ee0004c086aec1000168807a08001f30fb2f4808a0811ccb0008c080520492fc0056c7505002500800a610366f080a8081a24500048080845500c800200800b9b0036e88048,
  0x80595d0044f4806c02ddd40014080086925795c803008003fb11a40c809a056af00006080020b0c08f48014038474003408001a3080039701ad9d011a280020017a086d6bb0001a4865601a80000100800277045120801a46ee1400060efba000220226a4000e08051890005c080100ab5a000544429c80056097142d00001c80ba080099b1e1a18801c080127301d4608038080d1770056f0802408024c500cd78802808006170030488012082dfc7000054802a05622000201943e0001681a4c4001e033a380072080076100bd6c802a775740008674311c000608278b10002a88048372a28006422773001346b2538003612a5bc00220f28380020080017f0149388144080ff7f001990803619ea9401141a9ac400d2328088026a0949040058081eb2300012c804438cfec006629626000b20801ba70008dc802a,
  0x82a2690003008020271640007608027d1008e7480fe5f2d680412207c24004a08054530165e081aa0801997003f7c8054080149f00d4d480be0846ecd0001f88020080007f08000837170c9003aaf80b4002408004e130179480601399bc005acf154800080800dc901aff880c4546f6000060800c5f0092f4803210f9f0002a4f4d94003c18e044001208005990058c08016036c6c006c6419dc00300805c0f00027c800c080021d39d9ec80620800c91003800802a08006c5027574808208016131dcfb881d4d3530004109194e001620809f8f00019c800c023df400423dec800162081198900022c802eb12a600012080728f001fec80240802f8100060c807e080328d02a46880020801d7b002264801208008830135b0803010895000ac0831fbd000258805a0801f85002094803208022850140008004080bd0d0001c8807808108730000d880260800ce507060480485648240094,
  0xa229680036053cbc002402aff4001e31a39800a0097f245000018801e080098900c1ec807e053eb000180804b49027ea0800609201c000e080051b06654880180804b13013688801e0803565001864801e0800a8b021290804608008530240fc806c143d54005a100003d0cded880ea08072e3001c8c80ba0811a55001770840e08000e5895c8c80360853f690000d8808c25d5300048080229f026e4080a608010c91962fc81882298c4007e073be8000a1bdb240002080745d0055f08016080102b001524805c080c70d0088e48042082aa150001188036082a34700038c80120800bf50032488028461688000270eba400360804f490003b8800c0f8c0000b80801aa70284708026bd37cc014a08195bb0002b0808a08012cd08ccbc8066037d30002808003770436808042080a89700212480726349c800e40800ce500c990800c080259706e568804208023dd0011648018021b040042,
  0x80026b2235e4803c080022d3e349c812c080059900765c8044048284001e2a9d7001c27db7b400ca98aeb800e6080c2d5000334804608001af08002090b2201000e01a9740036080281f001e5880160800859880dc480484efc8400080802c2f002b34802206c70800089310d80064080071f09d2f0801e3413c40006238518008c083cb6b00017082b608001df016074825a1b529001e608016d907579c800a080f0bb0011d0803002adb000020802813080da4801e0801f990048d0802808000c101fa40803008029470038a0801e0d028400560864789000188804c0800f31058020805a080226302cd6c808a115ed80054087738d000030801208005ad00b2d480bc0801f1b000b1480280800805128d3c808408051a103663c8026080b5ed001370804c08043a5001fc88032080013d0a22848018024db40072393f20002ab7bf540024080207d0012ac8142080066500918081ac080fc370002a88378,
  0xab2c80574b5adc0001208e25b9000024804208016090132788050080c92f0031e88034080004703e670803201b83c00660811d83000160802804d1f00008080085f01f40080180811d000180802d9d0063e08090038980001c020508000c0825e43000090800c081908b0001c88026080022336f10c801c08179db000564803c080092582d46c8044080015d08001c900ee1d004202a5f000b8086dc1f000060806808017cb000a30819808008230073a0800408001a3cb128880c6206b8c029003f514005a083cf8900014880de4de6e402740354b4005c080b71d0049fc8016083175f0003f08084080013908001cd087c490006080052f524874804408370f300055480040800ec3014a6c800659ca000014325fe8001e1f8364003408001750cad6480502495b4005e0800eed00d99880cc08000df1323c0818808001610644b0824c07308800422e3004004208002a52b9b7080360804ee900040c8010,
  0x800b9b0054fc800c082890d0000b4800e0afb580022080303b00162c801e08003f10800859004009000c124260007208034bb0075548068a4ad24018c035554001243eb500052043d9400080844ca10000f480b41b919c006a080047f2e2d80803608008ad001dac8024080283d00ffcc802a0800c31007f08801e0801a89009024804ea3b4e0000605c55c008a1f6c800006080101f00260480360800bcb001848801e833d3c00124080a8003e01e64c000c2a160400c408100a500012c82a2421f48001c028cb00020d5eed000dc0800eef001b7880b4080384100045080b0071750004801f3c0002ac63bd400424539680028080035f0800815005f290062080236b02bcc48022085725f000030813426c1b800520fb3ac003e022688006a080056512654c801802c5bc0060085e21700003c804e1000c8005448cc0000ec,
  0x8002f9080045500b3c9008816a928000607b174007808010930e5d1c808c1062ec0012025ea00034084448900007880141355b000520bc844001e08000df02bef0800804aba00012082ecc90001fc809a2e3548019a080683b00151c8156069788049209e6fc001c0800359c03fcc801e0261f0008008005c9007c1080a8080ba07002480802808003a1023fd0804208017f3010f8c80360801bd703504080c808033fd00f3b0801eaa36b4006405d954000e1466f0003008e72270000508064762528000c0443d0001208006074c629c8018039c6c00680805e130004ac801608003d1603600802608001c10c412480a60266b80096650c6400180aa306500000c803e042130008e74aec4000603ece8005a08012232d006c807208042e3000810800c08188c50000d8808c0800107080010d029de10510080006b05f78080d2080139f0065cc801808012b30039148040,
  0x800e2f0025f880d408005ab003440802a0ffc14001e08192d3001670807606926401be080052900702880c0080010d08003b9019bb9024608009ef010124807614c850002a080136d354f3c80129d8ca8005c355b20004e080efad00026c805291cc2000240803c0d030378802a0800f4d017304800c0800b5148afec8044080c7bd0026d4800a38f4f0002a08011830043d48080080008308001b101cbc500f04e59bc01b65c3cf00006064a9c001c2433fc006c08000fb01acac8030080006d08002091a0ed500060805aef00d5d88122c8bae405260812dd3001d28802a082906b00006c803c0801613000e04804e0c76b0001e080ff0d000eac803208017ff01c37080122dc92c000408000df08001f7024685004210c3e000180800fbb0b0d30804a08396bf00036480540800be1622f9480760342d800263e43dc00a20803a8700273880180800e1d038218800a06531c00124eebb000600800d850531308014,
  0x8018f500c828801e047f7c0032447cf800400a096800540829e000841391880068362fd80064080094f0018c08014080008b08903880ae0830df100007481380af5dc001208019a307035880726eccb4005203f12000064482fc002008045e3000ae480ac080eaf50004bc801e0948c0001e497874003608001c92c3da8803816d78800821ed3ec00080803c4300772c80e82c4a8c00da134f3000820b4b6400240805e3102067c808c05407c00160800089080010f047b81018ed11cac008e08008834c8c18823077945800480a3cd8000a2d55d400120800b8d04aa6080305b8b40000618a3ec003608000e901b4f880187e8b3800320d5314000a84bb20000268c9bc00f008001cd0d60dc801808009d9005eb4808e080050b0e1870828808000c16408608018246450008008361b50002308064,
  0x1cf0400c4080039705e95c803208a9cb50000288004027ff000240800a8504d5f8809603e88c00781efc6c001e0280500062094d0e9000034807e068f500414080cf79002c48815408000d3102900813a080063d541c9c806a081b6850005e880fc749640005a0800095124e5480f24678b800420805fbd00079c80040359dc003c08000530a4a84805a0effd0002007def0003c0806f61002108801808e748000a04f55400320802867014b308004a4fa18006209be4a30000148022470d0000cc0800a67001728819e331c140020ad539c028867e7940190137934004408017a500a294805208091030003308026156f440094084c02d0000fc802a08001eb092a1880c012f0780002080227f000bbc80120896abb0000208060271060008418c7e8007601f17c01b048948c00020801d69003568827c0800d03153d708034,
  0x20b80006e20302c012601ae8800104a5878000c08002510169e080300801e171658408204030d9800ae090e6404f2080275f00cd9880240f31b0002a152f0400921572b8007e14f95c0006080015d030c50802a0a162c001e03c560005a4d57cc0028260b44005a0819489000558802a08d69c0056106f580034dd3d0000265d517400120800ab50051d0804808021c7000a0080340ecef8001209153c0020bb4974004e08007c904887882aa0c290404166aa7080088167148000e125d5c007208070ff01878880241bfd400060080240500b00080c608175850001e4803a8f8e00000e3b39e400044b860400680802a6b0009d4807e134f90002e080003d08003771d826d003008297d700027c802a0803daf012f0080080810ec1000310800a05f844000608001eb030d508056,
  0x17617000180800c830af400804c0822d770000d88072080457d009abc8002d50f80001c08000498cda38805a2c73cc002a3240c000440802b3f003c0882b02113f8000c08000b50153c0802a089f3e500009c804a080103d19d0388004080092500a3508002080074b00dc248082081b9c1000e58803808035e701d85880040825441000150800e25ec040006084cc91000098802e08b434002c15f67c005a108640007ca5b0e800380801cf3067ec881d20d4e2c04221582d0018c081075100126880220bb014001e08292210002b88036133554003e080a3b70001d0803a06b22c002465cc1c00aa01f3a00034080019100f70880fe58e3bc0006080041926c2d080463e4054001495270c0016080009d08002a501a851002408024dd0776e8801a080107900b4ac8030058fe40028082d4850004448048081ea970002c4802c10c4cc000a08008f5057d0880b4,
  0x802b6d0057588036080871f000a4c8022122868003204924c0060080265900eddc806c08026b300153481020cf008009a0a6524008008011fb05497480d8080539900f7cc802e0faae8001a0800067080006b033195000a080a4c300087080483d55a000a208000ef0800517022e6d000e0846d870000808028805b900092080e7d700673c803a08098e3003ca880020800f4d440f8c8088080037301d7cc8068227d34005e0811da7000318802a08ce9f300003c80de08125d7001188823604ce34029e7b06c0003c08a470d00001880a2080388f01791c80a20801163003b40812027c900002060c040002a01a05c0010da442c000c08067bd000b348024269c04003e08000c1023870802a08004fd00b17c80ca01c7b8000808243af0003f8805a08033790023e4801c08031d5026ebc80a408020ed05587480124587e0002a08005ab8e7d5c80ae081e26b0000d080660803e41005dd483b408107c0186,
  0x8004270a1fa48004025a640030db11c400060bd96000548c30b8008a9cb634001e08105cd000258801808003cb00445880e4085c75900003080983800002080004772e559413204b33400c608059f5003170802808000ad08000bf068941000c08041bf000f7880320818e0300010480f0089a9db000064802a022c70008408038dd068f6880c43c4380005cdc5aa802bc3931b0009e08110870001048046080170f0156a8800e0d0e74000a02557800240800ffb29a810808a971574009c08010252b7a54808a0803f91000b7080060b577c000e080e5a3002e78808a0cbf5c002a080107b019760828001b720005c08533bf000128802809b77800a403a99000ac08009c70fceb8802c0802c93021760801245201400161e0b10003008001c100fb10803c4730b8001208000e327cfcc80262102f801240800d0309114081a63a6ffc010c080163d1e639c819a,
  0x80017b01927080340801a870177788008081d285001768802a080186704c52c80fa0404700008081262b00068080220800419005004800208006654f2d2880181548b8001008004a90047588056032d340082080f3af0038b880fc080bc33000e40801ad9591405fa0cb7080024080d8bf007bd080041730e8000208002b3012c14800c08046d500077c80840aff5400640800a312302d4809e080091d1836e0806c080871d000208800408121c1000cc0805402f08800c008016e51a48e88020134378005201cb0c00262e2358000a0814e6700057c800601f788002c6a7450011e080017b215bd480248494ec000e0344f000103747300008080af2b005120819204d3ec01b60800115011bd081060800b93040d64827e08003370b26e880100800cf10653e88018090def1000018800204480c0012080147501c6308046a9bc3c003205042000be0801cf30975b48008,
  0x3237c003c080d1710038c48014090f1c00601f7ffc00340870c130000fc809c7c60a40024be83e400540da1b4002c0810b550040ac807e080002f276860809a604a7c0012080188f029ce8806e08003a1008084815cc3d3940172339b10015808009a9051ce08084b731e800ea970ebc00220807b5500324080300804f4900cc60804e08003c71cf83c80420d1dc0001a04211c01d40806b870005d4802222fb6000f0100002b080006b11a8410012080ae4d0012fc80081a77f4002809b6f3b00000c80180800dc708e374801a08011ef02123880520802b3f0025448048080543700d8fc801408048e500031c812c07f8c401ec035f24047a0c9838004838f528006a08000b502c16c801e061a88001e25341c00360307b0002a0809301000c24805408001a5080031302730d007208d481f00003080260811b6700330480220800b3f017be08030080430f0057c08038,
  0x3429c002c1a36540010080010101a004805c68a58c004c08039ef01ebac80d2080047f020fb8801808008db0e428880243ca1d0001e08008c3002994804808010f3019f148030a2e244003808006a3003014801806184c018a080006d026970800c3ddd78002c080305900194080a2065a7c022007f1c4046a080268f00914880040800c95030c60809c08046a9002c5880ba6cc294001206a0b0001a0813df9001a4480240800e5d0727f4800ca7cc7400841b7ad400040637ec004a0808f990006e880460852d270001ec8008085b8f5000104808a3e51c8007072d1e8009e080fe0500016482206e304c0026070a80003008059e30017e0810e044c2401a808008a504c3a4806e08008150189b8803007f418004e08006cd0317e4802a08039af000de8810e08008bf003b248094ae85ec005a080011b02a51080b608d39df000014803c7bd0f40004,
  0x10a64c00780440f400120a02a800204eb24800a80be6b8001c96d9e00222081a6c900090c8080091ff4000608026ef000ef080160d382400081228c4008808278510001d48582368e800180081c445001380803c201dc800020808ca700472c800c09c4240058144c540026084a1bb0001d080480d1f60000c08033070037e880240804d81003b0080040804dd702eb7880140800fbb01075080120801951001d9c804e07f9f000280b7540005c026b8800946139e00014251558011808005a779ab688020063998002a159274002a08022a30009a080100800853283980803c0808bd50025f8807a08027e3000814801e253c1801860800f31081ecc80e408009c707ac2483180800a1f1779d4803a0804ed70032a080b40800355602b38801e238d040078082bdd7000474802a0800b9901996880b00da218000a021e640048,
  0x18db48006c080009d1e9840802a789b64006608003590260a08020080005902b5e080a00c3c600044082b67b00078880467cc86c006c0800c770c00e4863e3f4a48003608018c7005d148010080802300a2fc802a08000e3042108803208002231df45c802208001a52cf8b0801e08396e90000cc80a46f1bbc001e589690002e08152030001d4806008302b100012c800cbbb2940008087c94001208000c1080039701d8490028080013d0942d880367ec51c00060800167080023b010741001e0802441011d84800e0204c8002a6418cc00640745d4003c2bb66c00c80813ccd0001348108080041b42e6d485a608003f5052df881002c7798015c08000b308000c708bcb1000208060bb00f42480044775640012026b80001205e2540098085bc7300002c8012080094d016eb8800408015830e0d00803c047a78000e08020b9004ab480280806fa300fe048032081cd4d0001a88024079b50003a,
  0x80033b030d80804208001cd043a648024c8510400120829c2700009080182999a0000c08006cd048d388014080011b46fc60809c0800e57256958803c0803f0b048670801e08073ab00a0dc846808001250189bc81bc8a077c001638ba40008c08026810065d8801808021f5004cd880240b18b00130029f7000060802bbd00606c806e14766800281b886800e60800727366c8c80180802fdd00890c8006080a0bd0003b0804c0eadf8008602996c006adaad68006608006bb0b1624801e0800d2b072570803c0801db3076d58803c08003b90f98a0815008000ef080010d042481000e0800e87007ec483d2080c8db00064080f0a7422000360801999000a9480640800869029724807202404800204914e80022097bf4900000c800608007572fb278800251122c002408006d9002354805e05ae70002406241800de026f34003610d640002c080040f00a0a880a208e8640046,
  0x8037c900a8b4800edb539000280803e57001b60807e081487900216c80560801693006aa8807e0209cc000a087e2cb000168805c0804a6b02f4b080ee080003d08000c57a06ad00020802467061ab0804c08d1afd000018802a1dbcbc003208003ad01478080a844e5b000d80800f5b004580808aa6553c008a1f5b08005208050a1006d8c8098080058100306480ae08028db010678805201c6740062080da5d0001c0803c2445f80088080016756f898808c0aa92001300ed0c000e0173800005a95977400f00bda1d70000048294080e129000904814a08001e70559d08034082050900010880424a88b4005408005ad0216fc800608014b100519080a80802581017940802a73cd64002c2bc16c00761e03d8004408001f308002dd0141e1008a0804bb500451c805208059f30065b8801e0800449005c94802608003f5080044300e721002208203a100113480b001f1840226183b10001ec13c2c005a,
  0x809aff0010ec80de14c5f80002080047f029a74800602eb980010030e2800181c1ec8001a08003cb00f2b480100805671004254808c0805b2500080c8094d02aec007810cadc00780807133009fe4805a080013d05abd0801408c60b900009880160330cc0002cde1b8000c080edbb00016080760801d3509237c80021de4b0003002da10000a08314f50002f4801408a2b4500002c806029fb64000c10f8c4004e0f7fa000161b8f6400320804a810048d0812c0814f81000488816808883800b2080032b01be348032080119b01f96084660801a2f008f7c800e0803383022348801e080392300a86480041e67bc001204ab50004408a39f7000088801608009a903375c80142e75840028080464303e79c805002cc540070080804100057c8006034ba8005026abf80004053490001a09259401a87b9fcc010e0da6d00042,
  0x32a5380010184cc800442117b000220800d0300410480120801387019cf8805c080102501ab7080286c8880000c08dd5c3000018809c0800b9303f1b0801408c7cc3000028800a081d843001554806678ac9800500796480034080064d00b460818018d7a0019408011a502eda8802e6fe6dc01a008017cb000efc831c2bc6a4002a1a4f900014080ae23001bb8802808038d7007548807a05fa34009c0cc4ac00120800611010ef8811e080006703201c80bc0814be100082480460800737004c08800205dd4c002429944c001208010510165888010080a3d50023e8802c04da2000346fc4f80044080006b079ed0800a0801d0900e58c801897434c006c092368900003c814a115bc0012c05c23804686c0bb80032080029301828c8006aeec68001e08307bd0003ec80361b6100006449507800aa0800593036764800666ebd80022,
  0x80159106889880067b6144001ec7b1200014080c5410001d880363be8c4006a03574800540807357001ad080063c2b14007201f3e0001e080016f0c21248008080044914092480640806c3100a974803608004070066608038080009d01dab0801c080403101b85880de080232f091dac8068cbc3b403e2080004f08001cf0a86a90144068fa000200561a000420f305c00582f6454007a080004f0eb4d8800a02d8ac005c08034bb006ac48012080183b0bdd58802205ed4c00246fd9d4003c0803263000a8c806c08000470800287077c95002001de3400400ddf9401440653f40014080156700b97480060a46a9100001080540800821002138810e02282c063a2c8908009808df50d000068807208008231055148096080079f023a08802e07a73c001278e2f8003e080038f06ba4c8004080011b1e29c4800e0822ccf000ab8801e0e25d4000a1184580098,
  0x800191015fcc80080802527000b8c802208027190236e88102080038b019f8c81621398c000600804c01002d008032047c5c00a008d7d4003e0bdfe00066077f6c001208000b308001671a0751001ecce8c4002a3cbf2000061134c4003c0800d2d00152c804e11354000e259136c0038b7145c000c4cc59400a208001af00c4f080c615ab4c0046083670f0000d8836221e8ac001601bbe800840bb0e000080800c830023508108080035501aa8080e41a4968002a02328400580807ef7006d2c802a0235e0001e1ca16c00060800f7f030408802c5114c0004c0df09800124b72540014082001d0000ac801809ea4c0028084224100008480aa45b158007601b42c0350023d440270085f65f00002c800a04c758007a0687d40006080460300246880282abb38001e08039a7009c54802a,
  0x8c6973000024802c100f8400060845f23000080801608001eb080022301226500a808007c300e4b4801e0800e1d0068e8804201c7ac00060804b590017e8801e0800b99003804804e06ace00066208f140014080107b59824c801602f64000080807dbd011350807c08224a1000858807e0615e4007a08019c70011d8805208012b908883c8018dc7f04000208000590770b0808a0801e131317dc801008925c05422aff08003a02be9c0032080683f00f5e0820a08050d50204f4802a0800bcb5b90b8800c085a5f9000220801c08003cb00b5f8801a08006c501888c802208002231dd39081141764d8002c08148a30020f08010b490900006188784001408129c700102480400800c770014f4801e080009d024420800608005d112aa94805408040f902dbc480e0879544002e08001b77dfd90803e0802141000c1c80ac77d05400de0800abd20b8c080d223aa74008a25eb28038c080028708005ab011171000a,
  0x80071f00d68c80425ee4b000360800683002a5480363040c8000c13d700003c08006fd051168806e05591c001008005032ea964802c96c854006c0820ec900011c80ba19fcb801d20800fbb0f618c81da081f00d00009082c6092cbbf00001c804202a98000a0080089b00d1408062080a4c300681480d0083869b0004ec800c08003730800509008c4d000208078ad001340803a0801d7101095c800c040f2c0132083178f0004b0801e01ea8c004a08023d5082c00800a30b70c000e02e3d00018080205101aba0808e52a2a40014080179b0029ec801e08000ef089ea080b40800bf5071788801c079980001a08073e70009dc807e1dcad000720b0dac016e08073f300239084e609b265900001c80a001a8d40006037608005408018e51feb7080a208002f50646a480b40a4664005c080091d00c104805a2c6ee80006080ebb10042ac80164cab8000481717b00006,
  0x5ddf7c00160801ff3022ea8802a05e05c00240817b870025bc802c080280d00073c807c080e2fd004bcc805a2ed2080096080089f0c8e5c82d608000df153b10801808000710f150080060ac1ab700000c80260801ad70109b8803c0809d2d00d5b0801e0805c39003b5c806408008bf00a2b481e093642c03ea01f008007e17ea94000208006850023f88012080059301dd448012172cf0003c4a44d8007208051cb007dbc8006080cf4d0001a880040803ae5000720808a0da4e400027e1528000c08001b125a2308072021284005208004e1060978804a2b51e4000a08005e7008880806e080a379001f4c8010081227500083480b408000c701683c8008080260b000f7c81ae0800119011310814a88a75400c80870e8300016c81560801ec700c62080fa080136d03843c81ac8971040004080cf790002048012133a58000e039a0c000a08003470051a88056080025900678480d2c01b88003a,
  0x800233008990800408413b9000498800208001c100c4cc80b22c6f40008608006830306bc803c080c905001a3c803008070bb00058c8058080022308007b5008c7d00240b120400a801a1b4007a08043c700056081a808001250129f0837408000b5080017f016889001c08027ef01473082000800ae500a630801602dfe4020c01ffe40006317920001c392418002a1a759400cc594fb4001408000e303dc9c803c085b11b000164805208072ef01051880180809c2b0005e880440804aed0023c0802408047510330c880220801b650091748024098e440036080864d00468080500351a0002a081d131000c5c809c08066730009ec8004080095f001ca4806008000df06c35480082efa6c01567f369000f00801cb70046f080820ff294003228232806600f14f8002408001a508001b700bf81000a6b496c0018080122b284f7c80206b64c4003c50b1d4007c06711c00420825a2f000498801a,
  0x80001d08000ad0a794100325e5b14006408011ab02a1d480080802983001844802a080044f0039d0800c080cee700762880340800925002b508026dd6e94005a08010bb31f210819808008e100640084180801163494eb080186cfba000062389a4002a08035710486c0801e0825d6f000f3c802601b068000c0800511688120800c01c38800580c2ad8000808000e3019b28804208021fb02606c80402f3fac02300800b23111d3c803c08095b700020c800a0b7ca8006008007370569b8807806f948005a080665b00027c804403662c001c0a0cbc005c080019900dfb480280b7294004e08001190800577020491005408040db01555883b0050738000c080ed000c67281640052080002f0ac440802a01cc5c001408012b5301e1c8016028278001e0800dc70044dc80a8080072705046c803208009fd001c78803a08049d3030264801203b550004a0800b2922735c80160800c950b65b08050,
  0x9313c8002a0877c290000cc805a08002b30221d08060a18a10004404dea8000408088d30004208008a13fb0003c080b1f50036388016505a0400c008000a3478d7c8008080813b0005cc801208000b5034198800a112e84002630d0480114091f10001803ce80011209d37401040800edb003dc4802408005bf102eec80720808df70003b882b0604ed801da0800de50ddd54801808003df08003f1013cd50002aac1200030074d80002272242400e40801ca500120c80447408ac0070080023904284c8066080134500144080420800c5b0033fc800e0800a97090fe0806608037c900149c80f608003cb00971880460c678c00e609094b1000050800420f35800089f55a8007e0932b9b00001c81429fc4c8002c08001c901b860800413b1c800780803c1100535880c06c6df8003c08013df0368d082dc0284580024080026b03af5080cc0800fa1001d58806c,
  0x8088fd002cdc8024d2b24400b608681e50000288034082aa6f000090804e11a7ec000e0800a49702878809608027ef038024801021a584002008014712598bc8052085257d0000a8829408006070048c0815808024f70bbf108142086503f00003c824221b578007e128d6400060816ec1000a0080be08002a1bc0994803c01e99c001e0af050000809ba40007040722000300815bd1000180807a0a0b7c003a07b88800185dc4f800562c58640096080050b03b350800c8e18180012080127d0120a4800a0822b110000c080325a268c00700816ab900047480c008000a301a64c81fa0519e8006608069010003ac803c1aa554005e05d97804020800251028cbc8002080116902f600802e0800eb70dc59c801e83926800382a4e58004c931020000808083b1000430804845b8c0000a2000005d5ed6c80c2080024100f998807217d4ac03a6,
  0x835a950004ec80260804451012a18806a080134303b79c803208089fb0002b0802e0803d910003fc80ea082a8b300030080360808fef00176481d60801619004d98825c082aae50000908024088f38039c0438300030080004904b690801202e074009008003a1005b8c8050080269f00178c8030cb5214003c7a939c000c086e1b5000194801c0801b7f0defe4800808d7597000074800c0bdf7400180693ec00d061a0ac004e0802f570a8ed0800e04b5540036080c4a50002988042080144503e69c8166080070901048886860805171034ab4802a08138cd00071880940801fd301a49080081efdc00030081d6f9000fe080160827ee90000b48012105cf0005477fec8000250a28c001e08046d501d1b88004082f315000060801e081a7fd00048c808c08281cb000c64807cbeb384003030c0b40020080e0b7006094801c080247f00d3a48002080003b08001c114c639001e07397c00160801877010e908012,
  0x800e9500f324801208093a7002a308050023230000433052800720919bc004208004ff73a04081da082dddf0000fc83b60838e99000160802e080044f01212c80720800bc300216080de080110b0033548018029a3c004e0804bb30026288012148764009005befc0044080195b000bd4804808000a716085c801e0245c0001c080f48b00454880247d5440002c1d63a8005a4baabc001e08015d7215ee8807605d17400080806dc3001c6480ca080067f03dc98800e04709c003c08257f5000d4c816212d0d0002a08040eb0005b48030080275f00677c83e4080417700112c81e60822b8900101880842ba140014a08005f300dbac800a080048110d958803c080425304a460800801ef50001607d9940006080ed1f000a98801e0801a2d0e1114803c080f70f0045b480060731e8002408005e709e610803e08055b70003a480420f1d3000064667bc007c0401c4000c,
  0x80217d000ec080280827ccd0000908008084e1550000a0801e080fa070001548028224cdc0002030a9000be0841dd30000fc806218ab5000700800233073bf0801408005db1aa48880609c0b68000608006410077bc80ba0800c6d0d8e78801808012230172e880f0061df8004c080a46300096080020809cbf002944809408000bf080035f0735b500ea08007b5013e60805010cf00003002686000d0080201d037500806c0803599000d6880c00d63f8016a0842ae700055c800c081b1b70000ac8006080001708001cd15d1f10078080071f05b7c080466df704008408001fd0151748042305d78001a0ab2cc002208004cf5b029080d2383a3c01046e3894028608005a7031ff8801408037df06b8d080240e6fc801bc080480b02ee70801808003d101d120815671832400220849ed100021080181b5640000c080031d06a33880021af1f4000a14ecb000260802ac501776480de661858000a,
  0x8000e5080017f09a3d50090080336b00107480e6083864100053080b208041ef00056480d232cd7800080806c9b001bc88010029868001e02d9840018ab86ac004208b9c0b0000188012052e9c004404cb1c001c8f2b9c0038092a6f900002c80365ccd88011a08012730a936c8414088ca29000074807c1bc06c0018779f9400060803a2b0145f88036080732100612c806e0809f770015b0807e080a5df002ce4805257f3f0000e7607d4004208000ad08001d302f5d1002a4d389c003c04fdd4002808006f7002424800208000e5018a30803a0808f9f001ca4808a080097705ce68801839b5f800060803f410075e480da080027700942880160800eb903a7dc84bc080c697000684819808108c1003ffc82e213c9e0003e0814bb700097480728aa0000018050db0001008004691415d08008080042d01fca080240851fcd0000588010082ab6f0001388024170bb00002073f7c0096,
  0x804973001d3c806a2606400072280c5c003c08000bf024e7c80922d43c0001c0801dc5000b58801eacccec004436da44000a08005950cb7f080540e914806a2046aac000208095350065c0800a19da9c003c05178c0026a0baa8002a08074ab0011d480066f8df8004004fdb8000608039a1002cc4800e08004b1005360802e08000490cbd54805c02640400dc19131c007a2168e001e40229680056163ffc003c0847b8700007c8042059830000c02e0e8007808008590166b8803c0816fa50026b080826e9fac00080800a63bcd964800c0812b7b001dd4801c1b81cc000c7395b4004e08000e36719e8802a080748900b49c801408065a100343484fe0245e000120800443006854802408011f50039f480280819b170009e4800608070630036d8803601d58c00c601aa6000248f9838008c81a5800082,
  0x800853001f68808c0832b7f00041080640800655007b48802a29fd8402b42d9f5c004e080038f03e4b0817a0803b5302cfec8058080a321001ca480e6940e4001869e4064000c0801db700268480a0080371b0008ac800c04b7ec00600813d8300063c802001bb0c000c0800d3f0023a48016076e00008003130000460c603c00a84d252400360800a9304f5a8807408005171f789080220666b4010a0337e80058038ad8001808d7a1f0000488008080024b08955880280cdcf8001e05c63400ae080cbe90071a08086080280302c3fc80a6080023b0123d881e856f48803eac9e7c400600802e03000adc80280349a400180800287297c54801408018132548ac807e6f02c0006408006fb01e528800e045c1400760800fb353dc30805c342418007808012c100af18804608001a502a3fc801208006530027a880240848647000090809203abf400cc,
  0x6536c000a080edd70017a0807a2352d4004e08006bb07ff70806a08096ef0016ec831208015f7001848801860355800020957f4001c062cac000e063bb000c608060df000604803608024a1004e68808a08003290573d4803c08000a362d104803c080202d022e2c80a00800da310adb48114080016f01c22480b4093f135000024801a02c5700168279bc0006408000c70178088012080019901cadc80560a2b380040080017f0294d8801e08001bb0cf7bc805608004bd00b6c0804008003f5dc52408014080038b0090b880be080039731845c800880519c005219eaf800260800c5b00215c8066080257302aef0811e0815e9f000114808602e64802b0948e28012c02eef00068080aa8d00248080a00809c23000cc080e408009230f940880f80c50f80004445f8000449bd4880010082282f0001f8801a0805a5b00772c80120800047080008b062681004e07754c0004080b0690006e480ba,
  0xb72100198080005908002f906aa4101e86cf670001e019f4c000a06b5e0000270f4a400640801f670b5644802608005d50035f88084080112d02af8080120801a21095914808208000e308000e9253f6900b646b34c002a0800fad00125880960817add001e0480700824ab100108c80c29b13c8006a0810cc0014042a1c003a18000132e690880202877f8018a0f9c24013a42f6700178084ea000f6080028d010d9480ae140568001a08001cd18139c8058081aba900018c80560c7f5800040800161068a00802664049c0066084de51000068812a08003fb31d72481860802e2d02dca88266392cbc0042ac541800120fdeac00041309a4004831d04c001a06eac8001e0a266ab00001480160800f6700792080501646c00012080055104130c8030221aac007c08000e508001eb018625001a498d70004008004fd00c750800808001b1015e008066,
  0xa557740016083df9d0004b080a80800e09007f2080248b64b8001208005816565d4801a08005a708260080040eea580026126a9c0052037ff8002a02262c00320805705010f308012080c6b90066ac8070081091b00042c813e0803d3702ff70800601a484001a251530001c081ddbb000468803c0800301ac5ba0804408023c50016a880300839a6f0006388016308cac00080824cd700009482b2042028018a0a841400e604f778000c0800943002aa0802e08027530e345480660813c97000558805a08082c701704c80c80804b0b03a6b4817403434c013e23713000100801393040530805a021c54001e080002908000c538958100f608007d30e3dcc803cbfa564005a08001cd354bb8802c427f100004080018d65e1888002756fc40064080c541000354800e0876bc5000020803408003fd00fe88806c080013d0d36e0807208b1dc9000054800c080086909ed3c802c02500c014e,
  0x80062b1023c0807208183250014948026080035f75701080160800493547bfc803008006b9002184817468d36c000c0801597000c8480300a3773900000c800209b0c19000020807c2656f800200321b8002a08013df00628c80a608004fd014328802a080340f002724802a08003470096608048080a4d100b6708026498304001c04e0fc000e0800ceb0029f0809a023cdc00d408089510004c480cc0800883042cc4811e0800827d5e940808015a9c0001e02a8d400160800ad9013d58804a08057b5022174838295b74000b4054f180006084f84d00006c801431bbb400281456bc011009dae400160803091003b28802a0dbc9c003c15b5740014080997d00a51c802e02f8c800260800a75141224800a080ea5f00091880365b07c4003c0800ec330ee74804402716401a20805abb00cac881be0803b7b0131a4801c0433bc00b408009890531fc802608018eb09c0408012,
  0x12cc70009601ba3c0070080175d0d088480b02193dc001608318190002e8803e0805c2f00d3ac8286080312708b29082a008028ed09441080441e1c48002a0800b9b0069d4800a0814e5d000f608008080118d4fc4508018098c19f0000208024083f44f0002088018081c2a3000188803c072cd0000a22407c0006080045d0e99d08014bdf8a800041706a0001e175cec00bc08000c70800115044bf50006080b8eb0099e08018080aa390002b0801e0802c35000bec805a55afc0049c5bc9c80192080263f001cec8008080027711672c80480c06c2500000480be0802fcf006648817c0244d0003008000ef0ba9b0800608089570003048024081da8f0002fc806a080c8e3000d988012086757700009c806e080020900ce48802808f85e7000048805c471440000a080872f012d2c808c19706c00340662ac001e081e83f0003f08014308038006c22c8b003d86155c0002408194a7000118801c,
  0x84da0b0003b080a60cd374004e080317f018d9880020806a87020a2c80220800e5d38d3008050080122300eb6081600800e591e5460837e2e238401680b2b54011c1f8d3c0066080028d008cf08048061c4000880d9ef00104080139d29fb88802201c4c40002111fa000220802cb70541bc807a0801e4f016aa88028058458002a080010f010e54802a08006b900aa70800e0840def0000f480160800cc788b558805a61abd40002080c43300175080fa0814c6f0001448092048638007e10000531b62ec836015916c01fe080555b002020805205ba0400200803ebf003694801c080083f0092048066091ea800060800683082df4801e08045310027f0802c2889b80034099e70003008037f1013a7080800809f05001310801c080010d08007cf00feb90056080044902674c8082405048003028c54800421b0414009c08035710034d48132039af800540a54800008,
  0x8006c50f3e1080060fde9c000808006a1009cbc803a08000c5644e2080de5c436c028a61c450013c029f58006e080015b2e722480042a4ddc009608006bb400bd8804408004cd3c67c0801c0800f070057788068122c18012408007bb020bb0808c080e0950039888058080bc3b0041e88042080062f00ec94804a093b12500001080062f1e84004808004fd004d44803c02b6240012c354580016080005303609c80b62221c0004235902c000a163db80078083284b0000a8805a080332b0008f480501f720c000408001fd01338c805a080085d0030a8804e034a1c023c33befc01c20653f0039608016eb003ee48012a0f1c000480801b7f0052308040098a900030156ed0009e01c87c003c083dedd0003d4805408000837d0df480580e600400069f80e8002408000e90689d0806804456000223495e40042038b380014,
  0xc5384006408fc2f5000024800c022bb4000e080243d03a628800408009ad0054908042080028d36b904801a083247d000118807003ab18054206253c003408046090436d4803e0972c1f000010803a0800da300300c800e081e7af000200802e299f64000e080476f002398807206a2140004082cb0100018c804205d438002c2c23c0001e15e554008a080013d1a83d080660801d6903ed04801016ad6c007808000590908f480b40800095053d3c801a0b7178001872d1d800e80811abb0003488030080180700928880b608008ef00213482b60dadc000b49c99480062080ee090004f480be080085f0ea228804e19521c00840e7c9c001aa73bc0000c9aa3f800363295040100080ffef00074480bc0a0fcc005e09cef4700001881e201e3f400580800e2709d9d48002080130700f2908022257bd400560804be900086080900800151010f008028,
  0x438c802c40800313080033b0152f103f614a41c008a080e2fd00041080c6647a5c005a04f6300010080157f007950805a0837b4001a42c278002208029a100bd3c8026b93a5800643832500020025bb0001c03e53800140ac6d0002e08000ad0e9eec80a4080f8b300185c8076080002b1004a080125acfb40036080022309d1d0800c283b7800ea08073e50001ec802c27020c00769dcce00096040d1c019208028f701ab50803804522000360c97837000004801c080008908003a902630502de39d400001208e1e400940804a1d0004ec80200c44d790000048118067884001a8c7970002e0800cbb02bc5c806208028bb001190817208001330dbec4812e1069d0001202f18c002a067f1800240b41900064095ad800120ff6fc005008b69c900007c8112080032b200340802608e73af000064802a080017b0514608006,
  0x800607053bc080a682947c014c080006711920c806c0311fc004c0dab2c001e0800d0f001fb0801e022044009660af0800320801ad700487480220801faf002460800c0802e390044e8801e081bc550013748026081695700040080ac0d5408008608588c5000034803a0800745148218803008011590a318880ae38ba6400080800f5b0014a480460810f330008d0800808001a561b34081260538b400284b581400800800acf00997c804c080e0050008048006080003b08001e7258d810018080061184d3508084080032b10eca8804814107800f8080044500426881c60800137b5920c84aa0800e87044cb880a40c8fe00016080550701c5b480180801337312474801a04e970001c08000e9080017b01db990002081d17700018480cc08022ed02233480340b5eb400f0080022300b9dc8084080095f3102248014d42684004c0801d89061a04800212d3d80018053078003606202c00227b6fa80008,
  0x6b930800400800ae70134b88008080049d02bf48808a04930c007808005ab094d7480220800f31003b70804e0800c5b0fd23c80da08000b50216a08018081f85f0000b0804608000a708001150396b500380e4094007e0851fc500038880d2080274d0ef84c81c0302ff4001e080018509d15880020287d400180b84cc00166009780062080e2ab003244801ec0d1d8004208004ff008024805e080326f00283882ea03aeac024c080118102c264801208009a3007be880b4080036d010180802229481c001809d7fbf00000c803c08004eb00eebc8018080215b00801c8032184100001c5abbf8003004f428003e042644001608023ad0b1cc080060800565060e1c802c0ead2400641a95d40032080058f89e3f0803c0ecc180028080164f2e31888002cc0afc000a2533b000380848f410000a0807804ca9001e42bed08000608295010000b4807a0814fe70012288474,
  0x80701900083480d41b5e6c000a1532280030080096b442ed880140810015002170807808005030b6da0808a080d88f0002d4805208034ff0016f8807203954c002c055484002401a674004e022ca800883f5c5801621d136c009e90b618001c0219000056046484004e08155f30000b881a2293c7c028e0804fff0005e8801a096340f000014807227964001a20452dc004e08017d5006720804a9db244000a080836500abd8803214144c001e15f028003c0805d310036a080300c7040001c0800cb31fd53880680822fb7000dd880180801ff305d5d8802a0a481c001e08003c70f8318803c08003290a0a008046037cbc00960805f33002d7880200f8cd8003c080a4ad00bfb0800a08004cd10119c803e0801727001d0080067fa1d400ae08006b90061e880820801afb0ed8ac81b60801da5016638806c01aa9000141290f80030,
  0x80009d080017b055f8100420812dc1001efc80501978ac00241d0b34005a0c87e00046080102b1fb21c8012080006d092d3080241d5788006808051a1000518800a160dac0066acfc9800720800de700177c800e0cdfb80058080011b049f98801246b5c4008608002ef080032901503900460818e830000fc80060b3ac000c2080023b0095d480240855fc90002fc807208008050766d08030083343f00055082269131c4005c0801ddb0018ac80ca08002810708488134080052f046bb081b4081bd1b0001388144080003baa46c081ce08005110055a480ae08116fb0002b880a2080006708001f70a1b45000e080037301278880100518880026037264001608003fddbafb080680800a85014180801c0304980002081497b0007c4800608495df000208800c08b9a0009c084cb7f0000b880cc08005b3062f50808ab45a6400a813b74c01d21cfa8803920802c5707f37c800408047cb0063b48048158544009c,
  0xa9d430001a021034003c13c39c0094080006703147c803e25bf20004e0813adb000e8c80640837fc9000204800c7a699400480800305064614806c080004308000bf4ef1ed00b60800af1010cf0801e09c904001c08000e9080032b0a599d003e2037e0000c0213e800100803f790227b8800e0800ce3317cec804c0801f4b0016bc800e032a88004e0835b27000044803c080022d02c44c80121fb3a000480805a1f000ef080244a54c8002e080ae6700bb5c8038083258d00008c881002584c003008001fd016f0c802a0800c2f07017880640801ead062460802c03d7f8001e02fe3c000a081b6eb000498805a0801c2700861c80180f56dc00e40649ec000c0801c3d002e8c804e08051b901b738803e4e3a1c0084080036d05bab48046025998000803edf800060800c5b435d1c801808065c5000d94800a080023900a06880240802b990064e0802a08001e7094674803c5d2d0c002a,
  0x8007e125b03c802404e8f4007208002cf014d6080120a6e24004e0801981058f2080120800f311576148002061cd8002a0803dcf000ddc804e0802527005618801c021690002004a0b0002828668000548ae59800420801835002094804838660400b006bf2c002a08001fd2253d081725605a401d608002a108728080b208001fd0094bc8042080357b008aa88038081a5610003e8804e0805e39020e848052537258006e45ba14040611df00001e080febd00021c80125ad4a0001808001c9032010803e2ea4c400460ed678005008008ef384478802e153f24000e0d24f00006065d4c00a80e659400109832d4003c0805f65018edc80560805e73016b70800c0800955009e6880520800977964f8c8006080082320fd78c020434398001e080f20f00237480f60801e89002480802e081f2df00017481a408612610002048626080394d0024708010,
  0x1aab0001208016db1bd5ec80824d7d38002401d5800176080229d051dfc803a0800dcd0628e08012080534700050480181385c4005608002f50343608046080125300db5480a212417005b416b1d8007006055800983200980082190ac40044080019908001d300a025002a366bd80018080b08700027880040801505002ac0806608024d9014964801408007ed01d48c803a0801c4506b6b880305e50d800f208362400a216a2f001080800b15500fc08010829da0001e01dba40018080049d0182c480180800d13046f4480240802eb1030edc8018081fdd1000084801205bc98001408005ab005b4083cc8e428803ea808ccc001207ba100010080002f08000e51f1b5140480804511002d00806e08065ff004a2480467af9b800260806283000b0c802a080264b001928801c0803067000fc0800208000d307aecc8016204cf000560800359108f8c801008000a7025194803c,
  0x9d2240001808007cf001e3080065d645c003e080008908000c102c7e9001e3e880400701359b400260800bcb0063e080481b9190002808002c5157140804a080a53500047c80340340bc000e08033670057c880640801a87039720803608080ff000e7c8042088887f000030817008014a1002ff080e4080403f00057880de01d7640016a97b20000e02591c007c08095e300273c80a20827113000288801294af1c00ec08018b3042b2c824408016750835748060080686b005cc4801e6cbd18008c05bf70002203198c0092080241710abd8803001e4780058080028d0516a8805a32e61400140800d87145b7c801c01fd64001e0800053062508800e0822e310000c48064080002508000ef54a38d043a0803f8b0143f080baacc90c007207ede8006a04da6c005a080480100843080b604705c003a08000a7080033d015bd1002c0804b0700074880603694a8005e0803c2900062480e6,
  0x1cc04002a23dc50001c08047c30284e8804a39c60400d008e5e4012e46a4e80006080594500b1ac80520b59c8002002897801c00730c800360801f9100a7c480c208a1c030000b8800404176004260800277080044f014a550072080001f07ee70801808002e308003050351c100480805579004710801a0494e400120809bf9000ea8800c0854c5b0001408030080c311001fa080540812ff50002c880160800577045144806e03253000240800b575a674880221872240012080378d000a8080022cfb6c009a034f6800200a511800dc080fd0d002a30802008000e502f5f080a00800f0d00675080b613051400282f3964003c080994900aaf480360800f29031110803c08008ef0b57b8803201fc1c00701af9dc0012052c5000e008021fb000770801008c26830000908020080065307463081a208008a5171bf480b60800cf100a78083de08003d70047a4800a081638b0000f08078,
  0xc7d3e0005408006d30038c8803c08005ad02c5c08084080e8800d804233803de08018ad006f048018080a35100416c803c0807aa100f82c807608080cb000288806208000c1b5e514800a08009a3ab95a0800c11cef8000c41c73000322ecc24006a80ee18002a08000434bd974803008011a53c747c803c04338c00308111ac00489fc57c005a030408003009a8be30000188032b25af400040800455012edc80200ded1c006c08016bd0111c482e61cca58004a10e64c0006080015d185848809c080250709ae20801c08002f52d1f0880240803ab7000720804e3876e4006608000c58fcb98804203537c012c080007f080016735ab4d0158661664022635e4a000302e1280002408000651491d8803208003cb00bf8c809a4f9c2000240585a8004a0341e400303bf72c003c0800f430016e48052252558005a087419d0001448038,
  0x80010f3febc0803008074b900d3a08024080363b01a8b8801c080804b0022e0802408000c508000e30292f900140a49b0001e02485c00420803afd00ee30807808e593d000040801c080a1050026288048080023957616880ba0800dff11f724807a080b381001850800c08160090002988018080015d0143d8818055b098008408026c30b0b40801c059fb80002080955d0010c482b80804ed10128cc81200800e7101748c80340800fa1002b5c804e08000610279f080ae915054003c01bf0c003c0814507001ddc80660800d210032e88050080001f080002f1e2e7900100308b8000e250fdc00100677dc00a80804bbb00a0a480de0802f0b003ed081b6080004f0886ec8098080014b08005c900f1f5005e0ca7e800180800841002838801867b04800bc08008ad93170080541d5e68007608ac54003e3a5a30006a24d1dc000808382e50000ac802e02c250013e03b67c000601efa802d21cb4340012,
  0x801fd302d1588010082664b000b5880860800c8300fe84802e08301610000c0800e080173300118c806a08018350d0950802c08190bb000658803c080056500c200806a0814ddd000714820c081222f00275c80dc080366b00207c82be0802db303d62081320800335358b6c80022ab1e8002e88a8a4013a08004a9014f0880240803ee10018a0803cb2cc78001e08002570e4274806a081d42b001c68801a0806403005dac808a071170003c080024b00ab8880780801499003b4880600802b99001f28800603d504001608000e5080015b13ef91002a08064270046a4801208049630182588012081ec55000744800802a08c01260a754800d80818757000148809608007c321798480fa080243d00088880361487ac0014083e6c02802cf454002a1000017080004f4d8f81008c07757800180a6a98002e409a7c003001ee34006c233d54000c0870dfb00005480bc08001510136b4801c08004ff080079f0036e502f408001a519e1bc801a,
  0x800239018aa0801c080002b080006505b2d90012080032b73b054801e08013f302b63880080800b651bc2f8805a1612ac002e279618002c6ed31000100869d0003c2f191800260888b9700001c80460764a00020955460000a0896c40012080010101ba38809801a728003601f384001025365c00260805345003320804808002c5080092b005ef1004c086ecdb000078802004a81800880800c1100bc88808408062170097e081080800167286dd0801e0a443c007408c0983000014809a0fef5800780800edb323b0885963c0d1c001c3b952c0008064ec4001888bbbc00100ba41400027b62c0007802ebb00006080285b00b62c8024083087100032c812c080d95700347c8094080041b00ff9c800c0800a6100309c8032082cc5d000400803601e0340048204d24002808000590cd1f4802601bcb800481551080040080994100dd588008,
  0x800edb00ca54809008002b3055b4c820a174dc000041635d8003e080f2ff0019dc8004076644001a0809bcb000c80801607de2c00507e221c030c0800133077044813213e6280022081f2a9000d8c808a080013d821220801449cac8005e326c7c001e08027af0035408024646d8800129c1734000c080451300675c803c080040f0b18dc80320805723004f608022080472902e26c806c73194c007e081c9ab0011b880420802e07001efc80c60d08a8001e080006d08005d503aeb500020800907001c58800408001391445d08036080121d068b5c804208000e30800101367801000c01c368003608007d300e514800829fd5c0052080868700031880180800ae700a0f880060800943016d04803208000bf013a48802211729400020800821002c60802a0804a450009048046080051b0c270081700800b2903c0a08640100009d23d660800e080027717e8bc8004080229d0713ac801e0800d8d0228c0801a08013ed0030c48096,
  0x8000f1080088301368d001408009433a852c80129617800024501128000a374d0c001805d12c001a0800653015c40800408b946d000018800608259e100009c80180e9de4001a0cea08001c0805c0500075080241a6598003e429974001c3f7404003202a2900060bba41000823a979400140800ab500226480041b468c00060801c9900321080720e181c012616158002f00800bfb12c4a080d008001a305df008500503500004c6fead80014080de3b00694080180800989c471d08058a505a0001808011ab076b90800e081af03000484800c03a3f40018b0047400a608005cf3289808002080038b00d904800a01d41800120804faf002094804e1c0ff80128082135b0000e8827449869001ec032e98000e5dae1400106be0bc0080084f4510000f4802e080006b04260080840800dd5010068800261168c0240,
  0x4bacc00060af100000c08159110007a8805a08ea44014a0fcee00082215bec004813263c007808004630b019c801e08016e10326a0806008005c91a5260800e080413b003f8c82a412810c00c2080058f3f311880ac6f1b60008a46cd1c008008048cd005a14802a08583850000b88058061ff8011a0807fcd014124812e0801a3f000e988040080085f50d588801e0802ba5000f84804a03ee580006083c2e1000044801664e510002618947c0016080010d0612d8804a08007c300644c80720800869330bc08034049ea800480bed88000604071c005403738c001a080135d00e360800a0e238c003642a260000c080041b6432a8802606ed04001c0804f3f00353480261e1678007819035800ae081966f0006dc80b204981800a20808af100020487be0808f230006c8808208660a1000024803808054e9000c1c805a08140dd000be0800a,
  0x800d810020b880441d4c5000160aebac000222e3a0002e920874001208005b3060f60800e0801c09038e1c802a08000c10df9708006080358d0183948012080004904220080ca08008db00cbac82a802d1cc01bc080353b00188c8024080312708170480303a3184000408009f701fb84803c08003fd00786c801208067c10048a8802641bef40018080add50057ac80465291700032041bc4009408004eb0482c481ce0819ab700127880a848bfe80014080ac37000410801c09ceacf00001880500800e57131b7881680802c69002b78804c080009703b190818608005ad6091ec805456e14c002c25444c003c081370b000a9480a01cce3c003c050ff4034a080546d0042a0803608038a700c3bc802e0805003034a88800e080074b5609e4800c430a4400188a27d40088080004f367374806c4d46b4013a0804d2f00b9d88012080983b001e8c80cc080073702c4f480220809b51008dd88086,
  0x2e974000e0833d0300040080ac149508006c03cd5003126e5194001a0801669001a48803016fa18001e0aa8c4003a08011a70296588008080016103e938803408004275b29308026080121f000eb4802a389f50003008103e5005650801e08001df87ee6c800a01dfa0004a080142f0417ec80520819ad500019880380802581052148800cadba20003a080027700fce4801e08000950a61d08012081b4f7000b1c800c43a88c0036082965f0000a8808010688800780ae99870000088030303608047e0788ac002686f17004020c1294000a08d768005608030d100ebdc80040800dc700978c8078081798300024c800e088951b000038802208001c103c68480420801f6700db9080020800269080044501fa2d001806991400120800557010e688006080470f001e5c809a1255c8001208006fd92fbbc802a05cdc0000c0802263035aa8804e0822f9d0000848050438fc4000a,
  0x81544f000218802808df21700001880360806cfd0004bc80567c855000180e17a00064778368039002ed8800140947500018549c20002213de74003807a7d400061587e0001608012b30026f4802a08001bb01b2a0806204dcd400c608083330002308234190dc8004606f86400a40801a69008554807008038570507e480e09e1c4c01c20801b7306e090803608002ab26036c80280801e89000f9c803e1609b800280240180002080e68d00034c805a0805551001250800a02efd4000608387fb000570800605408400b0080030501471c80521f278000300800751014be0808a037f7400060800277053400803c06f558000608011d1199efc80181ed83c004a311db80034080011b08001cd0ec6d1008a08000a3080044304005d007ecdaac00018116e5003fe02a1ac006c170e0c002e0803071003f60804e0800089022ecc8114,
  0x62d80004808001370108b0802a080098537ed848052080047f2d112880ec08001c103f7a08012080032b01ae9c80ae3c61a0007e0c8aadd00000484a208007130788a080241fc09800c60803ea1026cac801e04773000f208004435272f480460802077001860809814f8f0004e08001070159dc80480800821362c8c80064140e80064101f70000c080001325c3f880309a1268003e38bc4c005eb8080000fe03625c00f408c62d1000024800613f1700056128d2c001c089077f00005480204f4bb400604c912c00be080001708004d50f60910428767fe000540801e8f03a6a8801008119cb00028880740800aa90bc6b0802ad02874000c769e1c001e0806f9d000328802e6d877400c801ee24023e39e8e0011c073a680004082ad57000060802a08002094b61d48024080015b0320dc80209f3d9c002808003dfa65b04803c08011d74a6afc8002,
  0x800167080049d00f3f900181ed538002204e30c009804a2b400182003a4000601a2d800b4080181303943081aa0ac9cc02f208007db008538822408017f5005290801208065710011bc803608011a70057e08036080d50d0006bc805e080002b080004f86ff2900060dd9c40018bef854003063e73c000c43eeac00920928f75000020823e080004303680480021892200094212838000855e5d8000a022fec000e0aa4b8001228ce14006008007c935c6fc801609fee800840800c95010f20803c1c5dc800268c74f4010c08f865d000054814c0801fd300268484900268440056038060003a080009508000a3238e5500060832683000120800212ff5c000a03a908001e08022670625d4801475dec4003008001e7065e248010080006b07aafc803203c68000a60800a9f3c855c80480802c77006d8c804e075eb800200800281005d088024,
  0x9320a0005607eb8c0058080037101314c803808025f7000b3c801007f53c002608ea5a70000388118c6eb0802e203db6c00a897ae5c00f208000e3026d4080461662b4001e041208008a080040f0073d481e20801fff08ab60802a04fe14006012a3e4002808010a500ef94803202eb68003c3eea20008202a0b4008601ee900076080009d02e20c805c0801ae300955c8028080249b00888c801208002a59b4ee880482088a800020804ea100b6b4803a564cf0000c0828097000a6880500a79a801bc080357d01e40081d809a650030e08053470031ac8046087905b00013880c008022ed00e5088036080240b000eac800636b610003808690290001408018276a1000460800b1b08571c8054080009708007b501cc5d00fc08002cf84e5a4804a07e7d0003a18fffc00060801c4507ca708024080061708ce6880321219e400180806341000764807e,
  0x50540002a29a0a4001803736c001e224080004e0800655080069d002ce5001e08006b90da3f8802a52a50c001c0b3e44004ec98880002a414e64006e08008830020b0802a01ea94001002f364000e7304c001da0832b2d0000a481ae08023a701c77080fc36625800ae0c8d9c035008c3b0f00001c801c0802b31077a9c8018080388f00669c8014b4a7b4000a33e0e8001408042910013308036ad0f3c000497f5b4000c0801a1705ac3c801a31de90001808001cd05bc00805aa7ac6400280804b3b00d1648074043c4c001c0da42400b608004cd013510800c032408001c0807f87001fe080e00800151041ba083000800049080024b10a661004e11b6c4004e0830dff00006880160800d2d010a0480a80808a41005e8c805c0c0d64000cd2f69400760800e3503e0d08066080058113d70c80063d41a8000c4911000030,
  0x800e1d2cba0080300806faf006e20817408613850001b8800a1415f400120801d3f003a80802c02b028002e0800641080065300293500540803a87006c3c803c080716301389c851c18494400126569d00056238f1c002223652000420803d33013cd480060595b00012041cac00b00808dcb000ee480d2156b18001e05c10401200c1371100000480520802419003d98806224608c019804aca4014208002e3006150802605ea9c000a0379b0002008005510659b0801c61f2d8004a5eb18400283d1b7400241d919c002a08054fd004c088002116fb4009a10f080006e09772c00f608000fb03ec18831c080002f0bce80806e0800db721201480160806ac90139c88024260e5003ea174abc001209914fd000018803201af8c00a00806caf00482480025be7d0005a0eb064000a08003a90a24688026083a28f000484801e,
  0x6efe8009c02193000080800cc70124c0806040d680001c080103d137508801a08009a901ef048004080718300de0c80745df96400241213cc00241a8484005a029ea000487b06d0009408037f10065b8800e0800f590160f4806c0802923011bc480fc08009c7bd5554803c31c294000408001cf08001d30148a500060911f17000030804a08038c901cccc80fabaf078014427b16000260305fc005a08032b306a360808e0336fc006c08030ef018b6480987f0ce4000c0800fb55e66c482b60801459047c588108024a380044080062b75d5a0801c080091d437fb880200800bcfa42c48801c889ad000a40ce918002a051c74004c0801a7d1c3cd4803c08091f9000fb4809e082785100018880487837780058081673900079880140832fed000760800ccfb548005e0801ddb03150c802608457d90000408070397da000260f775c003a08021951147208050,
  0x59b79c035e08006fd0839a0800e40c5640028080065b06ed9c810a239560003420c4d8015208018eb00970480460345a8007a0821775000c04814808aa89900003c8008100004322eff48010456504001a030ca000040802ccb0018a8801e0277740072080033509adb8814c0801a05044b60804e0804531006f8c8142080b1d300780080200802ea300674080700800293006120809c08000a724673880080c59d80004080021d09f0f0801a08067c100126480100802a250141e480742d8b24008e08014a1001a88818c04f32001589478d00006083408b00004c805a08077050003b0801e094e06d00003480d2080138b0022d08034311a78019804f758000c0800f5355e060801e08013af00aadc80022b8920000a08009552b838480206ef0fc00280595d400500806493000964803aac83a8003808001fd00e42880ea0836a9f00005c804e4b372800be09ae0c0522,
  0xcf1780154080468b0174c0800c0802ee700514880384f53f8001211ee340034081c687000384813820139c0300230c940048777e94016827111c006608209750005d08026840c6400101e9dec0038080374f00533c80a80800c7300d33480300800371023294806c08022db074954802e08b1aff0000308068080068302fc8080a2082bba700024481ae7be76000082fa250004c080b345002538800804ab58006a0815af100057c80382efda4004201b9e00076080909d00e07c807403436c04360800455003420807e0c5664006608045e30010688036081e5b100009c805608000590800067a832c1001c080046901c0388074ce4b200024080006108001af085f49003a08001a502efbc8066953e68000e1c600c0022083f6e5000198800616e90c0018080085f00aa1c80740403ac006a080044504a4c08020080079f062e008010080063d0043e080980beff0008a,
  0x4664001982fa8b0003c082fecf0008a88028080038f01dd1880380443c8001055444800182de6e8009c086f10002a0801597000ccc80840802e5b018594804e084b8d50000a881fe0800f0d2382fc808a021e5800264f19cc00481f0e6400122bdb1800220702b4003e2bba780042dae27400dc08005993447fc80140811be7001e6480280800f670050648054080027700cdbc83ba089df7f00004880d40800e09002cb0807208014990010b48024051ff4009008004ff050aac80180809469006a6c80061e1da800220806c7700e304800c0822e7900074480020807fc90008d8805234d9ac000608b9ae500007880020801885008e24802441ea5c0048080098f67b754800a080a987006108802c0801b3700ab70805a080539f011414800a08011f50054a88030a123f800840807d77000d8080084cbb90012c08018550048c880d283f2f40076080010119e1c88110,
  0x32795400200800cb509011c803c08010e7014e94802a5f51c8000603e134018008489b50002d481500cb4bc007c080c101009e1c80a48ccb3c0106080035bd043a0803224d93400164b819000780800c250061e0835a3ecf4c00b4080c3a7000b7c801801a01c0008050c1400241e4ad40016080009d02751080201e11b000783a3ba00010080003508003ad202441005a0802fc30063b4804a0800fd1302e2880c6080876b008aac81a20801c8d0134b88158040208000608c2bab00002c8004081725b0028ec802607d34800fc2f0060007801d5d0001c01c72800120808a790127a480420805347000cf08008361e40000aa84b24001e08bd631000030800c080009d04b978806e24d124006a0800a21008c288012080174100cbdc8018080bf6b0045fc804408038d700187480ae1cd41001b60831c1f00036482ce031b7800080a6da8000c,
  0x5f43800f408000a308001a5083d01006c0803a6d0045a8803e08006490cc644804608005fb71e0e0803808fcf0004608022e5089d3c802c08031c7055f2480fa080032b2bcae882cc08001b704a24080308eac20001602871c000e081ed190000b8800a1a16b40012080fbf3000120807808150e300015080200a91b000220713c400143bbb14001e0a19a8003408000293e99a0803c080014b0d90f8807208001bb02121c8102984e40003e127bdc00a8ade504030036912400280803d75002f948036930df8001e080335f032d6c80182729ac004a0853173000038804602427c00261695e0009a08029470006b4844a153e280042093796f0000248002034a30002a080bb2d0001dc802a0800083476b588006273e2c00a008001072a2c7c80320800a630de6988012080b1f5000b5c805e0811a95001ea880a808005cf00ca08800c08003b912a170805c0807ed3000388806a,
  0x801e2f051d5080500801525005b7081c2136db40174080a4ef000c64803c0468dc001208044bd0017f8800623e2c400424720b80094080007f080038b0e1571001ea0f46400ba080065b01f8c08018080c6f1001230802a08031c30153e480420800a6104be888036100009518abcc800e080bb09000670800608038b700301480100800409008a0c801e25cd58000c08001b101b1b0800c08116770003d88012bccbbc008c990dac01240a6074031e4f0c3801c808010e70038e880140802a830066e08046032f9400420819bad0003f080140801ead09ed288078080f485002a388004080046303c5d081c8080023b080042700c7e100440801039010b6880100523f8004808000893b7c4880685132980036a1a58c0006388c60005a08004a3295e2c80720a3e68001e0800f6700a28c800c08001bb01462c808e0800fb3054ca88024080cd5700093080480800133080015d00bb81000e085d3f100004c8090080951700018483ae,
  0xe66dc007e05de88000206e1a4004030ff9c0026203498002e59604c003e0280a0000c2e9b080010080135d00e208800601ca4c00500804c1b00572c80600804b0b038dec800c7637440016080013d015e58800608003e5084ef4803e080127100b5d0806a01a42400b60809b1d000190821408109c9000a68804895815802c003b738029e7f1bd4002c0a480c001208016e124ef00801c082918b00097880900555d8000606f5c4000e0800355087f80806618bfd4001208068bd00ca708012080adcb0031c4805a08070ed007fa8804608002090f585c80320806aa300408880120800e8700da7480403c9e94000c080eee1000e34808c0800c831b884c8004080181d19815c800ebb9b7000300801e71044ed080ee080112700105c8032085ce570000708180081e20f0006b082b80955c0005408004271c6d18803408008ad0026d080120801583003f6c801e,
  0x80f8b7000258822a080e90f00099480ba082834b000a0080a20652c4004e080848b003ca0804e088d0350000a4802e080371b0029288030080bd35006e58803c093f24900003080920804337005ac48006048fa0003a08001b102bbfc815c080177700236480e0339df400a60800c5f001428806e085e5e900008c80540800ac1003e3c805e0708a800c0049098002608194f50000d4803c0802a2501030c80be0800a630873a8807e082123f0000fc849a0800a3900d2b880484dd728001e88e8a4001c0803ec50131f4800828c2ec0012080346d000f808006035abc000a1e38a000300800f472e8900803204295c00d00800f070060548078126e3403aa08002390d7ea88004080002b1a5230805602a494000a08002f5163710805a095efdb00000c805c3b29b4000a0a5c30000208016d30073c4808a0803a5b004a38807608010f10030b480b601a900023e0803d2d00711c80ba0c32d00066,
  0x8002331c339c80160800f4d096e2880780801a2f00c9d8801aa9468400963f42e8004819c468008401d3f0000a080031d242ed48032021bc80030080018d0655b88118080f58d005e38800e080c07f000c8c801208035ef0055a880a202ea440186081eb5100077884d2080005308002413861e5400208018850028f08012217c24000404d73c00060808acd00037880aa08001997517d480061b3728002e08000c10666fc802a0a13b800120a27ec0014d2c47c004608176f5000ff0801e71e74c0032027650004689880c005a08000b308000fb32c671004435a238022608023c50006e4806858ef14001c0800871003e1c80ae08013d90079c8803631f56c00320806661000628800c080068300b1d0800a21708c007808006110059c4802a022c98006c0ddd600002080103f134d148118082425d000084802603e9e0000a08004c7062cdc80845d8d54013e,
  0x34a380172093e82100000c804208016b5003b1080f2077fe4002808001c9012d7480b029fd2c0106080a1ad0002d0800e278c6c0004a18854001e25ab50013a0804c8d000d9c823a680ac802a626c5b4000a0809fb3000708801803127800740894d51000050809408b6c9300004880380e65d8005a080cc410003f4801c0da724000808006d900229c804e0802329006080807008050fb00942080360deb64004431d024000a080058f0d1ef8802474efb0009c081b41500010880420800a3100407480180805aa100048c80600399cc006202096000880800b03183870874cafb988001e08220f70007fc809c044cd400340800b8d0015cc804808739cd0000fc80260800511039580801e0342c4002836f4d4002c03416c002e080051b01a040803c08acfd900007880660ee74c00560803c110160708028080008b191100803c080016100e7a88002,
  0x80398b0014f8802403d6c00024080092b03804880b2097883100000c8020045bcc001c08005810031148014080121f066154803008024cd00602c800a0804603006900805a0800ae52c426480500837ce500006480280800a7b02b5fc81b6157bf0017c553d7804849a75b000600800aeda36650801214c3c400240801c8d0ae03c8032080025f031960801e08074e1001904800a080031301e7b0801a08003fd05a9c4806cbd4004002208005d50090c080322cebdc00e486b33400640809a9100300c80188ed4cc00362ee0900038097240001e1c07a4001e080044503e3f880220801bc5030a14805c18e80400ae0802d07021950807e08027730030348108234fa4003a4d4510006c0824c53000bb8803c08157c10005a0801808019ab1be790804e0f375c0078705384005a081f625000b1081466fd8f401d208006d9003d808092421ea4001601bdb0005c,
  0x34581c000808284c300034c8006104380001e116c84004c4615ec017c080160f002af48090083054500004c80fc01be5405d662b0f0001e01a294002e08001b108003e5028c09000c0800c5b0018c080320bc0455000004800ad017a800500828d2d0001a880520805803000444804a080063d060c1080960800305007ec4801008016550787ec80180802a1303993c801e08004b1007578804225d64c001e0320b8004404d5f00046065ebc000808008150c2f9c801608184490007c8801eceb8fc00060800c61023220800c06475800185e0158001a67a3cc000c5e5644004c0807969000e6480367df7780048050ef8005413c470023c066e18010808184270004a88466065f04000210003290156888046100001f080009d15d555004209171090000488042029c7c00080ed244001635b908012c8e9530003c02dc780008,
  0x8013c300313080123ef9540034100b54001e08000292ef968803e0c2cbc001c0800f43250d4c803008066f5001af480300801a7d041724804a084c10f0001a080f60800449013064812402b7dc00840801ca300975c806e307678001609818af000024805452ccec00480802b99012a5c80c606a8480234bc8cb0022205d06c009608018d1009840806822b0b00070351930000e080017b01abac803404ffec00c008042dd002dfc80480806b75012e3480540804bb50019ec802c17777c001e02ce40001e03fed40034,
]

theorem S0 : RSFrame.seg 52999784000000 52999784997692 0x410410410110504515045514145545414451554451514515555554155545455555514555555455551555555555451454451551555555555154550551555515554551555515455551554455511555554545555415555445555545515555455555555555555455555555555555555555515555555554555545551455555555551555455155555555555551554555555555555555555555555555555555555455555555555555555555555551555555555555455555555555555555555555555555551555555555555555551555455555555555555555555555555555551555555555555555555551555455455555555555555555555555555555555555551555555555555555455555555555551555555555555555555555455555555551555555555555555555555555555555555555555551555555555555555555555455555555555555555555555555555455555555555555555555555551555555555555555555555555551555555555555555555555555555555555555455555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999783991808 0x0 D0 8067 = true := by decide +kernel

theorem F : RSFrame.finOK 52999784000000 52999785000000 52999784997692 0x410410410110504515045514145545414451554451514515555554155545455555514555555455551555555555451454451551555555555154550551555515554551555515455551554455511555554545555415555445555545515555455555555555555455555555555555555555515555555554555545551455555555551555455155555555555551554555555555555555555555555555555555555455555555555555555555555551555555555555455555555555555555555555555555551555555555555555551555455555555555555555555555555555551555555555555555555551555455455555555555555555555555555555555555551555555555555555455555555555551555555555555555555555455555555551555555555555555555555555555555555555555551555555555555555555555455555555555555555555555555555455555555555555555555555551555555555555555555555555551555555555555555555555555555555555555455555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999784 * 1000000 ≤ n → n < 52999785 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999784000000 52999783991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999784 <= b) (hhi : b < 52999785) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999784 52999785 RSData.cov b hb hlo hhi
