-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999713
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:40:51.134077+00:00
-- url     : https://prove2.me/submissions/77873fb0-35fd-4c47-a371-14e85823b3fe

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999713. Every even n in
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
  0x5be9340028156e3400561fd9980004080115f0da1c080420c6ffc00320800107025418800a26ca3c00c8080107b0078dc806416d06400c6413be0000e197e9c007e06e0d800880383b800126501fc005c080045522b6dc803608045d90076d086be04e90c00183f179400180802e7907d22c808c7f4b24005a0871c9f0000988010081c225001308803603af8c00200802335002d748012097af80078214658000a82c584003282ddd0002a08063f50078d4807208358d90007b8804008004cd64f27880666ce24400ae01da90002008002931d7d10803c0802501032528802a08001eb07255c80520800d2d0016208036080116f0f8934803e0800fb508d60880160dce3c000c2e302c000e02b8e80004b292f0002408002590065888024080008b04e7808078083386b000330804408079d9000908801c2fb110162c,
  0x8003f506025080c4116718000e08033cb024c7480060807bfd002fc0805e08039950004a4801e08003a1568ba8803c0aed5000502c297000d6246b7c00620800409b82f4080700800d852e8d2080020804d4103b21c800608001e742103080e408019a90055a8805e080002b0fcc0c805c68ee340028105954002428e024000e0977a45000020804c033a680084083be8d000240803c8d9408007a56e90c00c40f828c00f0048f6c0530201a24005ed0bf9000088992c0009002c360005e08678cb0000fc801e084d98f000108806e080003504bb8cc0100806b0f000b3480aa0505e8011e080042502835c8066080f2ef000150800629952c00240801837000ad4803c08074fb001cbc8060080178d237b3480020800f472c8f40802408072d900e608800c082a5e3000320808439e91800e2080832d004b6c80a40800e7d1e3e548064044a24001a08765010000708006,
  0x1f290001a080c88d0007c4800a083dead000138801408774000280800aa9059fd0801e09355b700000c801a08003051eb180805ec53cac00540872dc0048080010f0113dc801e08000b35a9e7080020809e3300130c801e0803001037bd0804e0800e17010e648022ccc030007209e694004a0801ec50333688034c5469000060800f5364c7c4804808009e3012654800c3009fc014002302c01000800751002904808c08030ef06f8748054080023b1e979483d2080e01d00470882c40806d5d0009b0804e0800fa342edec8004126ce400a89a2d7400720801b9d12898880060801c4b05c09480840810429003ccc800c080074b002f0480180294e4003c080058109189c807208036bb062e2080141027b8004c183660002c0807907003e6880068209cc00060a3e8bf0000108058080187d00114080ec07ee1800060800269179e6c803c084c74b0000c480760802d07027eb881146f2b5005f0,
  0x803dc90041fc83b25755f8007a080bf8d0054a4801208109db0016d0803608045f7001cf48046033eb800089ed8a8002e080bf33000cfc8018080044918e58c804e214bc00020080b5870009808030080035500f460802a70b8440034081b343000e3480860c4da800ae08006df0026ec81ba32749801943a8b200028080458f0085b0802c0804d95016718808806712801800801aa701e2b881e028978802000a1a00d000008800604aa4c00ca08009c71692a880600dbf780002098954002a088cbfd0000d0800c0d107800220a06e9d00000c80600800071be91c480080356bc001c6321e4000802e3dc000c080b54b00049c800a080006d604f50803603879c006008ad9d10000b481340806785000634840208006fd124dd8802e08005bf7f740c84760eeb700006034b94000a080028d01a550802a06ea3c00a40805d41000b3c801230a1f00010,
  0x8057770091208012c4881c001208235610001f880027c24640048080995300583c808a0800827bbb2508048080127d01cc6080160800af3043ee4806e0845b110001e88190165a3802f69747740058080037711bb2480840ed7bc00384e2d2c002e21493800120801e89098784804208006111e16e081ee08154f1000be482c4083bf390006a480a208132050001e8802ea6353c01225fe1a80004536af00038088ca0008808005bf0b97f0800e140954003c0886dc002407519c000a08002f901a8208054080064d543e28805a0703bc002a02f49000440a557af000008802e081068d002514800e080010701109080040800751006498802a0800827015bf48030080033d08b2b48042083b11f0001b0823408008ad682b18800826112800be080004f0800151230e7500e401bda401081ebb7400381b79cc003c080fe2700018480880800cb3019fbc803863865c0108,
  0x6b3e50000e7635ac001008859310000fc8044565ed400600801d7b178714801006708c006e0924d000ba0801afb031de48054080006d080009713fa4500541c120c0100084e16900006c80540939d8300000c80a40813e1f00016c801e0800ed51a70a0802a08251050003a4809a065bc8000e0804e8b01ba6480160852457000030804e080721900f8dc8344578e1c00462af96000a4045c88003008280d90000c8800a08026cb002094804a2051f00328040bc000480866fd700015080540800223269928804a080019902f5fc803408000e51089cc81b20800dd300d8c880820800251070254800e0365a8000c08043570372b08018081f2c1000f40804c01c6f8007e080042d93a7c4800208135d7000128802a086f5d7000164802e1ba1e8002003b13800a0691ff800120ce0f4003208005ad00cad083a26bb0fc000408000e90d9d0480060800241007d28804a48fb6c00b2,
  0x80180700b71081000800e950380708068085bb4f000160802e08004270037bc804e0800eef01ca28804208000fb08006fd0127a5016a08003a93d94b08274080014b08003d1017119003e3d502c000c2b1c44001e60acd8001c08000710800551059a61004819c59000bc08000b508000f10434190022080eed500131480360801d4b004248801e08004b100d28480242468c40074080738100b504813807b3d40016080e39f00036080d29a9b3c018665a8d000240850c5700025880841c5d2000020800c0b001804806a01d80800bc0800c070b53708010080002b0595508056080010d19c27480180801a8700a3cc801eb89af8002204a94c0054080094304bb6482c45196cc013a1591f0006a91b6e4003e0803191003ee08016082c66f000054802c06a214000a15feb8058e080017b39ed2480080810f75001244800c04900c002202c1c00050227a20001003c780000e2c7134000a,
  0x2af58018a0808077014f7c81500cf864049e08993fd0000488074a0444000186bc170001c5f6298003c08004a344e620800e08009d90200148024022f4c005408126ef003d0c80040806607008f64802a0800a630e9fe880660800a4900627c80322c8568002a08019a9001744808a041a20003c08143c3000ab8800a08281cb00041480740fbf74004c04d07c014a7b1bc0000e08203650001348034084f75700012c819a6939f80048080657d001b38801675c4ec000e08021850111108064080d98b0024d88020d17ce803e20a8eac00120717c0007e0a2b1c0036080063d002a78801e082a05f00066c81e008006790ff63c808c0800449003dc480460801faf0095e88014032750001e11435c000608039bf016178800608006170186ec803c03edf40196372a0800080801e8903fc0881f6139674010e6bfd000002080c8dd006b8c8006,
  0x13938000243dd958009c0800005080017f3cc00100f0080157f01fc2081f8d9a6d001b203ea4c000a08051d30005e8803e594944005e08468e900018080f00397200092355a0c000a08006bb0181c880260b551c006a080026900f888804208000fb01fbe4813e08002d7bc6e0880fc74f31000d207ae2c004e216d50000208008690027c4800c0804d8d00030480420fc79000181bc5c000780874d130000d0802a7d81540006080affd00109080180800dc9082540802408024d7000b68802a08005b31be69c81fc0800623d671e480c002b65c02f019fed4014e1d93d0002c03b4280016118a7c00126f211800146fe1a000308bd800003c097298000a08002e303a764802a080928d00072080922ad4cc0096778c70000c05da48003a417edc000e84fbd80046080425b006804804208dcae90000188200,
  0x800f53014bec84403e57e4002e080625300b61080e60d27040046026b68002014f0780012cbd4ac0018080206306db948012089f73d0000a0800a0804d9501d39480260801f510050c0802a231194004608019ed000960805a08004c110ba44800208013c3071858804e080eef1000104807c087b94003c080a51100617480506775e40018080089f001fc4800a080022d0077288096c5964c001e08065110018f0803c0801d71090f1880180800137018bb8802608d878b00001480160aa6d0008c271748024c080001d080013d0e9c0101f8495b3000f6778184012408006b9a6221c801208000652fb188801208001371632b48092973c7001140805cdd002378815c02e5d00036080064125dd4480460311b80024080541300a47080381b68200018321eb000160800a1f009894801208008efa067a0800608004ff11ba04807201d310002008000e5094ed0803a0801ff301488c801e,
  0xa6c3bc007a48023000365f1a6400420805e75001c008028080a27d005f10804408001f72992288058092a18001402fcb00004bfec68002c0a6a185000010800406fca802180801a05038858809008002411126d88030080e0b90003e880280828ae300034883840800f0700b5e0827ed2f2d4001608008232c93b8803007acb8003c080052904c920801808f083f00003080083cbfe0000cb71e380034080357700afe0803808017410cb4d0808a0890809000044811a0801613000c0880340dce00001e01d7b40020a51634004e2a42c8001c080006708002a1030571001e91080c011c080279b00d2a480040d0be40006080b2a90014888068232208007e8bd1ec004c0810729000d5c8030081e24100009c814c0800517036a4c80300c72673000004806404ec9c00240800a7f00525c801e080004735df60803808002cf00c53080cc080298307d81880582e102803ae,
  0x1bedc005a0800d8b00586881b80800fef004ac8803424c93001b801b1c000160801e4f0175bc80062407f80032032404008208035990011a0805c13404801260804a8f02a104806432421c0056029d3800961a278c02980804c61000aec800e0803acd02cb30805e08021c705e85480120800dc7009c90805a0f0bf40018155604004a1098f8003c08008dd543fe080dc0985c80002d24ccc000c0801ca503436c8048080158f00357480d00801bc5000d14803e0804c1b0003e083580483f002be08e17c001a0da800005a08111710026448042021fc800400801367007d58802a08000e902e73480202c2034000c7b7bdc0018466474001e081321f0037908042536534001e093c50006a08006170f021c80780dcf8c013808002a10076bc806c22374c000e1a6258001808296d10000988006080fabd00014c8094,
  0x80013d0ec4b4800c08010c119a7cc800292c54000e20895f0300003c8084199bfc0002081538b00149080d00800d2d179130801408026ad001058803408000e58196c0801e08015c5226e848074028a140288080160720861c83de03a5b0002a0800b51001a54801808010a501fa8c800a1ad7f8001e01f5b4002c08e4d4003408003cb1e8d54801408034d303ecec800a08002230800287010681002a0801d41002afc801e0800bc32a987080023d562c003a74d8b800240802c410067b0802c08008150045b8800a08011ef0f8db4800c5c2af400120844bed0000a880ba08015110011ac81dc08021490b8a84823801a1540012039468002a025df4001e080c72d001278801a0849f490000748010080051511eb0c80180801f9700078c801a6bc18000ee0ef6c4019a080112d099130814a0800f5b0012948292052c3800180800133435e88803208a81bd00001c800641bd38005a0808ee70039448094,
  0x660d60001610325400120800977034d70800e08024cd00ad9c8094043a1c00f202b7d800ca08000c108000c5767f1d016208004271f0bf0800e0808c1d0010b486ba0808af10097008018080002b0cb8f08022029d84001e0800b930018f080023ea05c002408003053c0ab48022187d40001e080618b0026dc8054170cc40002030958004ec743bc00dc22baa4003208005510a38a0804808041bd0005f080121af3fc001057624c000e24cb90006648400400a239a2e0001c08023830e6118805a0810dff005334800214141000a29eb99c00760800f7f0af800823602db2401540800cbb2650a4815e080eedf005710810806506000820af404012886aebc009617576000de0807e790139ac814408031c70159bc80460801a2d00093080180800aa94e4320800e1790140066081ad190003b880100800e6b0080e880180249180006,
  0x8016ed00136880e0080463900284880100800139046d5880a408003e5069fd08006080c0d30003a48004080064d0064448098080176300980c80a80801a7d00559c844a081492700174880820adcdc001e456618000e0c6f1c00280801931000c24805011216c0042080028d00a078800408373000680801b5908ab80801008011a50323a080421886ac00140e15b4000a8116e000480800223c9cb708026080fd2b0010f4803ab90c70009008016cf00a1d080960801dd70009e4800c08003472753dc805408010930955148278080008308000a702293503064ade78019e0800cb932d58c8054080cec90009bc8052241a40001e0923dc004208000591f3b0080660499a4000608a2b4100001880180237d8008a08002510fb874805a08006df18cf908008080392300292080220800e3509687c80140801aa700130c80160800dd3007338803c08011c301fb9080aa01cb04004c492dd4003e0efc480024,
  0x846dab0000bc800c6b88f4001c08021e50742bc80380800a7500a4cc81304a385c013e0f744001ac0801597000ef880180c8d68004c080493d0106e0809c020ef8002c098ab00018024ee000240a689f700000882f2081c1db00018c81d608078ad003418800c080baa3000610800408000670bd1f88006113d540008081aa4d0006ac8048080226700eb4c80187abd84002207c938000808000e507e6f880460878f4900012c800c0803b9b016704800208207bb0002b0808a080dd5f00011c80580c077400aa0e03a8000404b270015c08054f7001d2884165cd6dc03b82099dc0018158f1c006cbab49c001208003f1a88a90800e3abbd40022081d8bd0009f08074080017b04703880060802fb301313c802a94d4f80082080010708001851133f500500808837014b6480163abcd800500cc9f8007e080004f1cd6e4805e5368200038085d5f9000050801c,
  0x11819400800800119176a4c8054080474d00ef6c800408e50df00006c80860800409010700844808a67b9000030804a080029314b244801c0a6554001408054610018c480306d9f640040058614004e0801fbb063600808c08000b514e3a8805201fbcc0008047c840136080146f030318805a0f9f24006208000ad07a75081f6080046903cf3c805008031ed0227cc800a0801549004bf08018080085184258080441c7458028202adfc000a047fa0000e561584002208005d1030a808008080042701e050809a0800107080047f01542d00080943b400b20800115029838801808008bd004c9883d8080098500181880380c9b48005408004190f2e1080100800cbb0075908006080097701c5fc803e08005bf58aa58806a08015c128c91480aa0816a77000d0080e867a250005c244468005a0800e1700202c80760291a800f0080018524b8c8827808053ef0007b88046db65c400260a98d0002a,
  0xd206c009c08010bb04f25482240821bc300055c8010080f79f004d6480380805df101ffcc810c08048ef00035481580a6a24042c080433700aeec803a08009d9029d188032081b4af00010c801e4d3678002e130b0c00140833dc700014c8004256c44001abc3938003a436efc00566c2b780004d03a70005c0806db10002d8805e8f835c00d802670c00120800b470015d88024037740005408011f500ab48800206dd2400e2080006503c2d081fe080043f014dfc81700225d40004025014006c1858bc003c684ffc013a024a48009008033070013e881da2b6ad400a608040430027a8803c08000534e5af0811a4dd03c004a073558000a2142cc004e191f5800080808bff000898806c0d7630003c0743080034080052701f95080de082af4008c936d4c003a56c95801d00806c83009fc88256,
  0x7bbd60003806da500010186750001a0805047004a24800408002230079ec804a118840001008017ff02e560814602b304017eb2beb8003802f67800dc1bd7100038080258d00b300855e36efa400fc08004fd1d644c801c08d6240036025cc800120c579c002a3efd300012100004988a7fc801408025190293ec800a05c6700008ca37c0002201d6ac00d229c808001a080b4950004f4801e0ad75800ac02b4d0000c085f7a10001f880480802dc501fcc88026080bf89000a6c803a08006fd005f2880b488824000802500c0001001d2200024039dc800b60384340006087538f000020800a0817f4b000aec801e08006651629f08048080014b080048b015181000cc65d48000c0e427000ba06fb9400440645bc005408003fd0051ec8006025ba0003408002ab11893880500800119080046900f939014e,
  0x80080f0072e4801208018d901b870803870e5800024080011502112880422860040082080001708009070aff5102a61492ec04bc1a65bc0048080010f029cf4812e10000292d1600809ad80564003e08006fb2e4690802a0807f6d00614c803c0ce45c0016124908000605d624003204e458000a08000e908000f1053afd0012338fd000540800e57019b78802008028ed0b6ca8802463038000820fbd9c000e3d2b20008808001850a8570800808011c30638c080360813bdf0029bc8120961f040126067bb8005a1dc0b4018a080033705da808006080081500b13c805a08069c5000cc080d808003d151d470803e0800907001cdc80160f4758009e10000470d3b0484b0180fdc0088080011b08002f900f5f50006137eb0001247148c0038080b11900028c8004080089f08cd2480620802b3d000b90810608018f5004644800c711abc00420800125012e58805c8bc6100028,
  0x2070400c60800a7f0019e881b608039bf062b2480542611f4000a01a10000120d6d7c0044080100f13e0ac80341c59b400241065fc00026bc1a000a00806e0300096080663effdc0012028f5000300801b4101b9f08014062e180016070fbc00301c0434003801bc4400420800e75669c98805e1ee304003208001af0618f880281c03c8010e080de3d0003e480ec0802d7100661c83360803eb900360883cc0805c4700040080ea05542c0010080988100426c80260802da104dfc0800a14538c0030ce778c00180805cc9003fb4800608002f5015db0800c0743580026028514001e0401f0004608003df009204800c0211a400120802b970021488086026a44000405df2400540fb7cc00440801e4d09a8bc8082aef420003603d0d40030535014005a080348100ada08030039a800036,
  0x59f6f0000a2069940020080c5fb002d74802e080013d080037701f201004208002590de90c8054080096b046824801a1e2de0000a060fb4001a08cc5c30000288052211824003c09c354008a02aaf80044bd71e006cc0bf0980066080d76b00148c80162e8270003c99ca980038c8c18800720803d03002284813e01b8c801863c64dc0004205fec007e02e158001e080018504860c800218264800520801bbf0d7094805a205c20001408053630040e8801c08006ad004d40800c0807ebb0015a8801268af54001e080091d0182588020349bb800060800b3f00986c80820800f67076098806c080049d006420806008015c1002ca080aa08013df36152c802808000c7056904803c082714f0003b4805427a3a4000c68d60c004811636400960800c3103fdc880d8080006702764880ced5c05c019e03d3c00142ab9b7c0284,
  0x80147503c3f4801627ed18000e08001c104c724807c2713a4000603e2080030080006508004cd02a859019a859a5401560451e800180805ffb029b78802e08327d300081c8054c66bac005408027a70298bc81c8898ac400b60805123003f7082a60bd0ff300000481f07705bc00bc0649fc000cb966540012080da290001d080460826eab00009c801a08081b300215080160800373005604801e08000891c7e38802006efd800ee246d8c00f8080254f00e83480b813fcec001e08012d1003630809208279ad00005c80540c07fc0064225a440002048fe8000abdb9f400622d3b8000c0080062b003d0082ce080199316f98c812e0fb7b8000a08001510ae2c4804a08af7a7000020800a3febec00181c75ec00b034802c013008001af08006a30093fd006216550801b608017b30624dc81ae1bff9000060553bc009e042c38006c,
  0x4f432800120800f5b00ee8c807e0800a61009258825e8f0d2400080918b4d000044802827813c003e080001d08000a70e828100040800f59014da8806803c5d8011e080025f00e43c8018080009d08002c50e580d024c10bef40162080006d080009dd27fe1001a0800067080010d0b458d00a8080132d002884801e0bc96001e408c6e8000c0438c0006214c4c40012087040f000118800a080808d00a1f48002ae4640000605cb94000c9ec3d4001e080022d0119e080300eba80001808045e3005c908142080041900d884810a080e2750001b8815c7dc6000024080443f001208801208388af00034c808209172b90000308014081a4fd0018f8803a15dc2c003c0801d531759bc804e03e22000aa0800f0d638b9c818c08e6995000034845008063c100a124800c08007e156c69c800c08007db0ab3dc803c0806c97002d44803406cf9c005608001bb240bf88034057e70001ecdffd40030282b340080,
  0x7d4900002082416300119c803a0983e39000018810e0d871400600805fb300977482f408065ff00509484e00ff7a400300801a0300740480024b6610001209a8a77000014804608001b102f1c0800218f8b400948d3dbc002a166a40006c07da780014035fc0003c028e38001201e92c0042043d60006a6d0e84002c0800f4f016ffc801c080406102652c8012080035908006470056b9011614c72c000c04516400365e3e280036043b740016080011b5c1390807a0800da3001d3c80fa10b4c8017acfa5e400bc081403500029c802208004ff02ba588014092b90004201dcfc008e0801c55001d10822401d01801900800c83031d888002080043f058d54801e08053b9006b08801e5335cc001e08008cb0162108012080900700073c80160800ec325a580820c708a88005a095c3c007e08005cf004c18803c16e0400004,
  0x229ec00360857ae1000288837a0321140322080098fdc41008050080169703502080120815adf000754802e0800d2b00efa0800e31eb6c01cc63f354002008011d70081ec8022080031301618880140803fdd0014808030c61fa00016080976f00018c80560805dd700b60880046fce400006080123700201c800208285000240800a1304d66880520246e4018843ed3c00780bc2e400be5b5c7800c6080006505c97c813418e1ac03d60800043196e78800c169ad0005a08006df0b556c80080803229085e1c800c6cce2c008423a07c009a080127d10a0e8802a0469740078082cecd0004748020081631b0000ac80a8092af2100001480940802a550bce8c80c808090c10004b4809624994000040803c97001308800c080010d1dc82080060800595006edc800e084622f0001e88030080085902f1b8800a79ac1c0020b6e3540006139598000a083f62b0000b4802a,
  0x2e6c8018208008590207ec84ec3907c4021456273400808ed5b4016048f2ac002008001b703029c800a0800dd5037a70800e02797400340800a5700c4a4803c1bfd8c00020803cd1022d90801c080024b07ab98800c15cc60001208001b1011814801808162d1000cb480180801ab901704c801a080b11d0007e8801c08082fd00fb7080020795c4001e56a5b000889bece000bc01e77800420836d4003a0801ecb00d5f081f40800a9f9168288292dd8524002617640802140800e57004a1082c00f1e7000062484ac007006daac001a08d29a3000070802808000e505e5c0801e389d9c002a080045dc25650800e08011ab17eff4800408575b1000144807eb7c81000082c9180001208a2c2b0000dc8036080264b07f57080a82712200030024040005a080220f01168480280a8f0c003208064db000c588046b7bf4c0054,
  0xbd3300014097869f0000288052070c5c000608c878b0000188020083eda30000c8803408001f72f9730801a0be3f4005e081876f000540801205166c0018080191b005f7c803c08059f30265a480182abdfc003e08005db0046788076080452b006d5c801e0310e0004accd21c00a0080082102a02480060805db9002c40800c0805c77000348803c08000531df1f08068080336b01262081d4080235306bfc884b025ba880010081ed150005e8809008483a700004880080809e6f0058e8804e080063d0e46448046083d9b5000060802a080035b44e5e48032c87148002887f8e8000c03d1400080081402100014080402dd740004212771c002a080157d001398809e08006bb0133948004389184004249e4e0001208043e100528c80200801a2d005294800410b48c00540802db300345c808c05a7b400106b2134000605d228006e08001990099d48012080120d003c988100,
  0x800cfb73dca48006065360003608079d900e84c80a80805b1f01420c80160403380074470b3000720823a5b0000d480466403e0000e081646b00010c801e08003710c605880a20802197000a64801e1c1858003661a6a400181c43e400f601eb00038a7cf22c038e043ad00020b41a30003a7fb69c00f2081a0c50000b8801e3df4440012215a98003454fe10005a0f57cc00a2081246d0003a880060a2b34002608002e3656f6080286687900006080121d0019bc80546a587c00a408000a3026d5c800c11a61400be0804255014f408038080082100389080400805897001e30803c032bf8002408001df038c70802a0814cff00011480660814c110012908078080046305c280807e0385a4005c1c9aa402280c6f1f3000004813e0807aed013d00843ecf1a54002e02ff880024080008b1c4760802008f2c8f0000208238,
  0x80265900718880182428c800aa0d44bc000c08036310081c480660805afb0003808084080df2b0019e880d008022210046f8806e0252a400a216f798030c0b52a0036414f1480032094336500001c802e080062f041d7880ae483e34005c080035900724480400801459005fc4800c041244009e08055670191308064035f28005c8b4750000a086e63f00003c808a022338007a08021b301651c801c080011b01b6b4800608001b1bffb50807e41526c0014081eb6b000d84801208457d9000128800c08003d701c930802808005f30ddd6080080800293017db0868224e0040060080005918da1c8180080069d048aa480cc08001615c244c801a0801279001a00801835fdb0000c0803cb5018a8880340922c630000308078080022d080065b006661001e330f9c00f8058f0c001e080007f24ca488066080b32d00289c801e0a67500012098e9b3000014804608016af0012c08018080155f0197708032,
  0x805551016b2c80cc08044ab003484800403b34c0012080b76d0027d881400953833000028848c0805999007bb0806c08131c5000f888076026d54003008026c9064d4c8024081624f00027c80080803edb00b45c804c080585d004aac803e1988e0001c1860a8008408000652e8ba0809808001fd0324d080340831e410001088134080007110aaa0808e080b98d00804c806c5eb90c0002099718008208010f101afdc8012080004708000a7062b81004e080009708000c54d907d006e0802c870134988004080026b08005cf00e401001a080040705eb64802a0c95f800484ab13800640800f31004da080563608bc067c53c49c0002088dfaf0000b8800c4ce6a0001e080051b04c894802e08001370800623016f09004e14c154001e01bbd0001808014bd003b408062080061700599c806405c634004a080015d0fbce0c018173150000408024cb011088805a0800a81002cdc803e100020b03a2688004493e30000e0800fe900bd648016,
  0x80e3270002708032040aa4000608014b1007e40801e28067c003004690c0042080ac9d002aa0801c0803aa90088f880080800d13001b5880ac108f00011008007d306e72080b2082008d0001d48182088260300003880060803e8700057480180800de50c5734801608708950000f080321be234003451bcdc000632cfb8005a0800a2140a5448056080bac1000ab8811e0da73c02060826300034085419f000258804ec48a14003e0800c8903ccd0801608004a933eb4482f60894df50000288082080001f658e0c800e080ed550007e88058080202900e3e88024080d73f0002a0807a0800c951bb14c811a0800aa900e33880c40818b35000ab08074d17c2800240800a3d78fa00801c0417180024080116305928081e608008a5819084803e080217d07e7788034080022d015870801e08137f50001d4802408000ef08001d3092785003e0844cb10001d0801629df3c00060282a800446550700024080127d00143881fe,
  0x802485000954803c0800fd900cbc481224852000054101f1803186d9b58000a2849f4009208082930003708016080822500039c807e080b8210042488018935bc800f8080bd8f000488800c0800257080059f00781100281517400290080011b115360809c08bf6f5000098800a09d1d9900000c806208000590800265036e5100a6088eab900002480062d7488004a080279d000e0c8034080a3490003fc801e08003c703408080a408a1ea9000038802808031c70007c8803003988800507dfe7800125e24dc00167dcdd8000208003470309c4805e0800dc903ae7880562749b4003a080067f03f9d8806c08071e10005a080a406e498020e0821523000834802007fbbc000a0801f9d003a68801a82bf4c002a080b4e500622081de080008b11370c8438082c8c70001d48066096f78006298c2dc000a03c570001a0801e2f01b2fc804ca372bc0008080003d0f1a8480b406e2fc002e,
  0x42c23000b808004a3293340808a0844a4003c0817c1700012c819a112100028c0800c5f9e29f88006080107301e0cc801a023c68006c08003711fd1d0803c0813faf002c18828202ebec00be080f8ab000678809c046e60000e4b019c0022080215f0143408050326ce0009c0f9f080060b6d9380058081078000e08020a1001fe4803495148c005470e63c000293857800dc032910000e0fb854008a0800d2d00aa2081aa322fdc000427024c0042080080f007b00801e08029ab025074801e080139108f208803c0800577111330809c0252a804b801bce800e808004490fbef880120811abf000c24802038209c01b4055cbc00bc0805045003efc80040e67b4000c080195b000ad4804a080cbd5001d2080249452480006808054005203d4b80044080061f76a7a08064d79538002c080006b08001cd053b010022,
  0x96811b00002c80b8080b8750017048110212d7c00b8080012508002090495b5040a0a4cd8001e0803e41000de4800a08004450437588002080483101a90c802e080033b12ec88808c080097701b76080780fb1d0002a0808f5900025480be03f1e000482241300068263800011806141000543093d8003e0800f670053cc80227c7c58002a30aaac003cd8a20c004405d71c009c10810c0012081f555000cb8809408004eb006810800c07a628003e2eca2c00460800829b715308560080575f0009b080287d6220000e0800a6704fec4803608051e30325e8800a080078d037d1c800c0801b7316b714800e01b4f0002e37f7940036080e2d90004c88060086178002a0ad0f4002a08002514b9720836008001cd009c60807a080169317b45c800a033a68000e0f541400369f7cf000ae09e024000c05c9b400044df4b40032,
  0x8011e7005958802a08007b515d34480260264c8001608017ff00c8648008080bb9d00138482d40a6fec00ce0418180138080018d037b68804808001cf036778804e082d28900044c80043d7f1c001222c1a0004405ff7800160828d51000c3c8174a37bbc002c0808f45002e3c800a0ede88001e097e9c001808006cd0030e480022f35e8004002c20800180801b31000b5880060800c2f01176c802004ee44002a0d5538009c08005034a6ea0828602f7b4011c3c409400700fb2d400020800b47335b28806a08633f5000084828222cc20015c0874d8b00010880500802501001718801005e9f800500800b1b003a18802408006bb085480800c0811327003d48806409552000de29da1400240800191080025900a975003c08001f301e3fc805408003c7731754802603f410004e2d64b4001e02cee8012608001cd00997c810208b471f0000688006,
  0x80068300248080280ebef0000e0345a4002e9ed7380030114cd80006080039700e964803c0b13e4002c085bebf000034808833f294010e0349b001880800a6f0337c080e808000d310ed50805c0814a1300012880045d05d0003e08016d316867c807208025f70021d0804c08018f5004f38802a8d73ec0020080015108001a3057fc5006c08000e93a454c80340d3cbc03e63d8c88011a080062307797480b8080068301245c80c2311a10005808002092b23c0800808018ad002830802401d9d8004c588bd000300804f6300225080484cb4e0007808004e1016170803e0800239262934801cb5db14000c0901740192080efad0001808092080023bcdfe4c8018080850d00437c80060895f170000a08004080314b0705d8802c0433c0000c86d5f8000408006790056a080c208353350001fc8142086410b0000788102225f0c00a45b99ac02b208062170005d88010,
  0x8012b907c4a4800a2800003992a108056080164f01f3fc80100804f070005f48060186b7c012e01d39802f4544c60001008002650ce34080147d3f1800280804f190003a8803234c96c005808002ab0c41dc81ce08000290974e8820c08013c3011200803408000a7080011b020d79009604338c00140d34b400180806fbb00040c801c27dc5c000c0803d210027548030135624004808001f79fbf4c825408001250279d4803008025cd0030c4802802811c00360801945002c70805c0801a170017a8801c2cb3e000021470dc00589b4d8c00020988d801482660580002080316d00050c804c4653fc001e08003d105a000804e08592f70000548006080de9d001398808c021c400006100002b170bc4803c0cdb04016090c774015652a7f0011c08009c7144338843c0800b1b0082e0800625743c000e0800bf5189d488012080064739e32480c608008c30097488024,
  0x475e000180801fb503de30809c0803571000438807808012290219a880121723bc004a1087f0005805316000680800a7b0094d0800409d75800142468600042081bcf50006dc80c4080019108002330402550020080151103315481ba6dfe60009235ff0c0076030810005a195354005008268870008a48100081e6610001d48018080048b26274c800e0bc35000fa0810651000f0c80625b821801ba086876b00002482e405159c000a100002fba5b6880120828f1f0008ac8002080011901d800800c08005cb002978806a080052900b3c4804e08027d1002358806e0ed61400160805d79001950811c080483d0044a8837e08222c00340846bc500012c802a1da18000382f2f9000645ac858000c0800f2501a8b080cc0940c800320801b3700295c80fa080017501d1c081aa08054fd00d5fc801808034bb01af4c800808c3a1500004c801208043c70083688046080025708091c805c,
  0x2d7aa000540801a6b015a08802608003b3006cd4801e080047f04c45080be0c16740086278588023e0dab5c001808dc540042074058002c75faa000161ff9a400080804c8d004a0c80120da0c0009608f50c00720801e0b00305080100849ced0002d08008080029508004a3006f81009a0988759000024818608000e508005db029dc102f4080769f0089e881b89b8bf80034080015d11aa80803e0800aed008b1c803a080001d1e681080906b54d0000e0818c71001bd480248edb4c0042080e747004fd880a0080008b075558803e53d10c004803105400f40803b5900d86c807a080faed0047e0804e269464004057989400fcb1f6cc001412c47c002e080001708000e51ad3a9005a080bdb300012c81ce0802263003a388032080ad65000364802820cdfc005c08058bd000454803012517c015408013bb005db480d4144a0c022e20fe0000ba08efea500004c8016,
  0x80010106cb94800e080011901c3588082105b0400200de51400420ddd10006c350d080028985ed8005a080100f00e6348050b9095c0018080dd890033d4806403b69400060a80900018080003508000df0455410050080011b080035f052fa1001e04b5a400300800e9b04ee6c805a3bef70001e082414300008c8046080002f080003b0f3d690026082eec10001fc80ae08062ad0009e0830c303f5800ca080e0e300020482660801acf0bed68805e0506dc000641c9a0000e071e0c001e179678006a77ec5c009008000a708001990e9bbd007a79fa200088080c18d007350803e0804ded03c5cc80c65cb8b8015c080215901483080040800fa31a89088026030ee4001608110c5003bd0802a08073210010448018080092b003f6c80843d575c0062080027704c0c0806001e800011e08046e501e03c83ae1021680104217c6000760c83ac005ca6f034002e,
  0x802d1d0a2814805401f51400a8085e47d0001948148080b9f900030c847c14c30c01ba0801bd9002940802c028c180118080201b020c5880720800f5904e7ec8020080024b02595480180a90dc003a080356f02bd1080140800ab5059d38801e380bc4006a02fef800180800ffd1697b8800c28e5d000ea0800e0901b3cc80ce0d9780004e099cf2500001c80760538680122080158f10753480346395640056250a600298080013d0427b080e608010511218d483e41c26d4006008014e308c56c801208052bb0050a8802401cdf0004c314fb80018080095502f4d880367ab974002ad72c9800720806a6700bd3c8078b0394c001a0211a0004603138c00240adafc000808015b5027c34804c01ac64001a0819067000410800a0ca65c013e66d3e000201000059211420807684de5404aa0806179000ba083c00800683004b608006,
  0x806d5000dc734568014c0386e001440fbe880028080033d0cc0a8801e35a42c002a08000ef0284888032080008308003e5024a550022073b30003637461c002a082607d0000f0820a08046a900051c80d8a25dfc0132042cd8009218d774002a4c949000821c1bec00421d1048005c852f50001e080368f0272cc80120e9d700054dd3d280012080521902146c80829b55000002085119700007c855008000172ec8e480aa24dd9800240804df90034c080240800f4f006b78800a0803a670337ec803c080377f0007d4805a05698800560806c83004984800408090530005f480560861ecd00002880d202be44008e0a6788001408005f3003b5080d202c30c007608001a507f9e08014209d88002201b2f40038080006b0ef2cc808227c1800062083df3700007c80241a551c000403e76c005a080e3c90056588002,
  0x581c04001201c860001a080036d0054bc804208001391532188054085ef270001c0810c080038b738108808a0b7a5c03840805917002f1c829461eedc004409c8d4007c0827037000d2c800c15858c002635770000104270e0003608002a50062dc81c20d95f00044080010113152880d203e7ec002208006f19b2380801a2ab8f400121458280010058848000808007eb107948800608017c900ceec80060f4fa000465e4a9c0164080050b2343bc82d4340e24004402eeec017a04f8f8002208022ed0103448050020aec003a080a85f001290804208001fd00c2648056066a60002226040c00420909975000048800e046354002e034c20001a0801a1700150482160801d3f114740800608e06c00f4c82734001e06f8d0003c0800e8700397880140805615002890804008013450026d0802c083405700006880b4,
  0x5c1d18003408006470048f0800c081e973000a68804e191c04000605ac90001e1f052400540800dfd0024b4801203667803ba0802a55000dec836c17e224003e0248e000286debd0001e2f3d9c001a081406f000160801607e7d4000e081f0a3001118801802628800220814c5f000624800c0809f370022a4800e8959f0005e89616c006c110d3c000e080013902e9c0801e02d8bc00300809215001f248088080094f0725f480a4080033702cbac81ae08000970800445035c11006e01df5c03b82e032c0128079414002a0846f8d00010080a008001bb03e7c0803e080585d01d17c801808012b5365324802ad9f6c0001e10faa40064638f940026080625f000a1080342a3f7800a208000e90205ec811608017f5000988801c093ba0002a08001a500c51c80620a324f300000880520801ddb1b7ca480500800db70593bc802a080b7470055908076,
  0x8008db00a704801e2003880012c52cd40008031ccc0028c260dc00480b100c001a62a71001180804bb302eb00861408004b13641f8802e0802d650117248030020e8c00380800a631c73cc809a5567280024630f90002cb74958000430c03000a2081587100033c802c08299c9000094813009b10ff00000c806c080b2fd007cec80142f1b9c00180a50340042443c2000840de088007e29581400462243d0001a035edc004c071214003e26a1480010081881b0000a8803c08000a3060ff080d2082123f0014c480aa26d81801f826e138029a5388ac01da08001a304f120801602154c005a080146f0b7900800644ff34006c0d0fec01ee4d9240002408007790095188004080033b0055b0801201abbc0050080704f01e7948018080c3e300065c80060f73f0002a20b5c40102,
  0x2577d800b003a17800040800713218430801408022910007d880480800d0f1b85d8803c080f42b004dc08004080112d0040c88018080062f019f98800808000e908003fb00fc590040028b480024080035b021b1081105e9c3001a208023530030848036080006515df208068212fb0006608003550f2bfc80041bf4bc000e08497170000e0800608002dd05a47c80120866a0f0000b080480238a004720801d1b000dec808a0d1628004408013570886a0809008054410160c081c80a0e5b9000010806408016cf01ba3880720806e0300098480029d70800054080a6ab0024e88034080051b020fd0800c06eef800240801fbb0fdcb0801e7f4a240020080b657000154803a04002000ba080431f01c734806008002ab066d8c8026080058f003be08022080aef500b1fc80c0170334005466edcc003608287b30007c880200801bd9022318801208025e10013ac805208000f1080024102034100c8080184d1d5250809603086c0028,
  0x5392a8001c0800359010a40803c08020890182b8800203016c00d808113bd001184801001c34400b00fdb4c00340803ab7041f7c802608000bf164720803c19980801cc0800833787530804808081af000e40801a26e9c4002a08282e5000118805e052eb40068b1cc94000a08a95df000048802c0800a1f03a4c08058080006102a7b0801416d70800120833ecb00040c81240801a7d050dfc83f208018d10014c8812c08003e59734c0800c0816853000f5880940800b5d31f380803e0800e5723979480ca08029110006308006080263f00b9dc801e08000c508000e50190c9004808001c107ef78800c67d88000540e5c0800140803dc900ed5080dc019f3800ba08017a5001074812208024170011c08130080042d0068a0800208003710c27f480f41e257400da4edac000b40820759000728833a0287f401fa080023b080043f022f310054052628000a1c269c00060800a7f003ee88050092b180058,
  0x1b8b8001e080e4af0027b48050160e14000a08005b3058cf8804e039084000208003fd7d5bc8801e1da694001812f38c0004ccd4c4009c0801079068124801a96572800600869f5b0001b8800a9efa0c0048080033b005ae480ba23097000c00800abd0020d0801e088c3510000b4805c998e9c000603be300042080021d08002c5029ac5007214eb3800700610080194087a5c7000020819606bf1c026c0801d710a49fc816808058c7023744804e080df3d000110800401c5d800480801241007998805a158064006e02f2b8008204d28c0254204c3400303a82e4002e5f2b600024080074b22ae98800202a14c003c48e7740006082ca910001d0800408122710008588024021cc001a0080059f029c0080c4cb581803360800b151d510481b002d06c0086094760002808026c30016b0802008001670d4990800c,
  0x806b89000bbc802a0844869000140819ea811ec0024141d4c00940804fbb001704802a14dfc0000c0801843001cc88006080074b0027cc802c08001610210f4802408012fd02390c810e080a463004160801610764c000e043358004635e53c005a08004d502e578813208129610001a481e8523bd402ac23bf64001608000a3d01be0804201e0b4000e0ef5000018234a9001600816ec1000870816213ed14025406679c001e6f96680054175540000402c4d80056080dac0024081f2770000dc8016042318000603f75c0002080376103077880120800d79001eac80cc080e32700010c8006080006508001a50ef54100062bba0c0004285cfc000c080029506e7e4800c085d3910000cc803c025ac4001e080143308dd9881b008003a154cac882ba08002870e542482e6080247f00289881e805b1c8003008001070347d880de0cef8c0052,
  0x8001a502af2480840802b3301e144800e08027190260e0804c589db8001a19dc14000c01e9ac004625ad900002088525b00005c805407fde4001808054fd0110cc80700805f47000f54847a080003b10ef00800e080013d122cd4800607c858001e08011c50f553c801c08003c70127bc8098775e34006c08231250000948048294974001e080080f0037f0801e0921aed00001480720a6ad19000010803608007130267f480420803509023380803a0801d530c0aec809c0831e470000cc829439273c012608002f5119160801a0800db703256c80220808509011118801202538c003e0803f37023e2880340839a2d000060802418a12800021c03c40030080cf61000e248018080132d0a894c802e080259f0055c8803604ac94004a01c708002a080803f003d04800aa74cc0008008025d9001fc08408080065306ee10832e02ad2c001a08029f301b9e080340801f4b010b78801e2e78140074,
  0x8004e104fe04801c08000bf01dc7c802c08003d1069464802e08015c1000ac88002d0a5e4003c473174003408047170005f4800e089f24100005880460800d690012e48006080095f002a9080aa1be60c0018082af410000d4800a08001b70299b8802a08c5dbb00003c80360800137539868809e12c7cc000c080c8db0002fc806a08111bf0000f0806e05debc002203fa50009c0800239009b2880365884d4005a0cef88001203b7fc000c04122c000e08e361700004080a00f9480000e08005fb02020c802a0800c075b5fb0801e023c2c0010081262b0001a4801e0233e8005407ac70002c3f4858000a0801a3f0023c4802aab1cb0001e05ba7c01b214f57003dc0848b800020830911000194801c080048b060e04801e080045500ad408012080ced700021c803008001673a4fdc802410725c000e091228003608004c1069ddc8016930240013e,
  0x810675004f08801e08001eb02b26c800801edfc00125f9cf8000c0849f37000460805208081a701248c806e08011c30013a081140800dfd0014f8802e0802ecd0036e4800e082277d00094080040aec480030080062f35c02880260bf2b4000a2c77c8005a030eac00360816565000198808a08124790001a4801205a4e0005408009591c429880240800427003f90803c034ba8004a3783c4010208006a3c65f20836a093a1a900000c80c608300e50000c081aa08009d9008b14805a062c580002080008908000bf1bd49d001208069c5005db080a2080a05b0005b4801801bd7c004c0805215000c6c80120801ba702eaa0802a0802ec10087b480da474ec800ae081cdad0000f480420b73795000008802a5eb3340016069f1800440800b5100311080581000053bf0940801e0732fc0042080357b039180808c0698f8003608016db004c64800c1882240046080033d006a6883980805e690004d885ca,
  0x801115416da08016080ee6300024c801208001610133508026080c06d007c2480341a862c03f80800a6f00c05c80d208006df00e36880160e90ac00720e03b80012a2225c00480800b03005b14815e080044300b528831c0800b110710708002080170923608c804e080b1a9005e1080040800829059028802408015cd12af20800c080109d00a6988012080470f00120c803e08001b1009e0880f6081561f0001348042080136d0461a880580248b800020801cb50036f4804209a6000040080154100108080544484b8003606195c001a223fe800900245f8005208011d100888c805a080b309000240800e03fdb4005404da140010081caff000084804a025d6803840712c00106080485900060c844605d0f8004008021e90220f88044082332d000820801e1699b400160800b5d060a9880120a58ac006c0800d2d1f482c8054392ba4002464af34001a0b3bebb0000088058,
  0x80c4cf00060c803801b2a400460803745024120801e0800097077e14800e0808fd500429880280800d8103dfc88018c6cc7800bc08098b9007210805e0803eb9034074801e08013eb1de7b880560801c2d01d4d4803a0804165002a48805c3a69c0009a0801b47016b3c807e080006508000970575d1000201ffac00c00cab64002409301f300001480520c05a00006080023b06177c816e0801777001bd8800e02a6f400460889735000030803808007b5028720802475645804bc0a27a001b614c33c00160801d230082f880140804937042260810208001a3023dd4801806254c007c0aad9b100000c801408010210075dc808e0d3ef0004e347964000c081056b00012c802a067ab8012e08286af0000d481264257800046864f6c005c1633fc00220812077000648806008000591d26f880180800269024348803c084dc5f000030800803d280006a080180701ff74807e7676100008,
  0x224a6c0008080081503fe6c801e08003c70247c0803a080046303a38c8066080001108003fd18600101d009266d1000020808805997006200f7af00010081d587001ad0801a08000b5080018d05990d0018080082303f62c8024084207d000064805208001a308001af0598210008432dd0001c04e3d8005608126c00061956e0003408021e500cb58806602df6c000e1158d0000408029e304efd880028f0fcc009a08000e5080022d053f11000c047a18001e1ebd9c00f2080eb810001a8811a0801d53000b1483341b170400ae0e39a0002a08019c70c2664802c0805297021274802208002810075f08068484e20003481181800a408053ef000610809c1125b8004c0819f270001e082842d31480024036970001c01db68001e08d3cc004a022bb8001e6032e400ee08000ad2e6170801402e2e80016d46c0400b090889401260853f53000070842a,
  0x1ebd58031804a578001c1db47000080828cf7000820805208058d5002784800602d030009804c040001e2d6bbc01b00800a310175f4803a35df9000540800d2b00d488800e08048e500718c800a1e8b680006080004f256b8480269a5e8000e40f0b680018096448001008001b7044a4880368b6c74007e0800e7d427200802a08005d535bbfc803002c5740012080c253001368805402ec80006208053db003a0c809408100b5002064816e0802b6f02ad088018088092d00004880385361b8006076b178023208005e73f392483aa0800241023320800a2a13a400446d039c005e080ac45009c4880ce02adcc000c080033b00a03c800c0801ebb15521c800606259000cc081cb1900008881360804205001a94801a085d6ef000058805214ce2c00143470ec00040800bb91075148006080009708002f9042c490008178dc8003c0255500022,
  0x24523c00543f318400a001ef8402c40582b401f20ce01000140560a8000a080204705cbbc8038080341308a284802409fed4002a0922a8008e0817c6b00015c8042081dc6f0017e881023105e401dc03200c001c3d95cc00440801625058afc8036425b40003c08087a1006218804e080dc31001de4802820000030800089afd16d4032021178002403cb50005401a5e8006608058ab002f0c8112671a4804020819c87000d74801a080804b001220801c08ee1ef000018801e10000430a25c48002089a080048080c24d000608801e20ca8c009604469000700800d0f29bbf080e4080016105e84880300257880078c4bdc8005c1276c0002a02646400429635980012d21864001e08143470004188154086580f000120804a2ee07c002a0bcf38000ac1e63c007408165b3002c9c8046080046300a9b0832c,
  0x775dc00060807eeb0003c88048080004305fe888070078f4800b60800c2501a0d4809c10c37c029403517400ea080028302dc98802e08007130100a480a2082a985000a68800c0800fe90051f0801208054c5004884804803479400320305f8004c080427d014fa08002023aa4001008017a500adc4805c0815bdb0013248432080033b01aba080e401a6d8001c080015b0f5460803c0800cfb0a4f8880780806bbf01ab088030072eb8000647d03c0012138948006e084ee4d00011c806a08002ab080033d00cb89004ac85edc00343eb26c004419b604001608183f50005b8802c080013308001991192d10022080163d001fec801208000f108001bb00eda9005a08142b5000384808a080002f080006104c20100420800aed126c848078080145901133480fe2b153000ae08026ad05464c802808023b1000f9c80200865d590001dc802e087d98001e08002ef4079dc806e0800a8b002ad0810c080399b0033788174501bd00026,
  0x1558e0014c08030ef0004d88054081397b0011e080e4081333d00071880be08004690171b480140800ec3001f6c84ccabbe2c002a2742480012087e44500003c80081ef7cc00460a23a8000659d0fc00685ee974016e0a2c9bd00001080100276f000120818e8f00009c8024083419f0002dc80ae0f3dc8004204be34006e08002810071688018080045da97f08809a08041f300c92482b850fea40074054dac001c3900b4000208edb0008808008ef02544080c8080782b000410800c080006532c498800636dec400d80811fd100023c805435bb2c02862efdb8025208035dd0039b4800604cd58003c0800fef112e00806e06382c003c0800b47004c9480220808df50007c8803e080ae9d00152c803cd5184400340a776c002403fc6c03b0081c46300038c80fc034994001017325c00501d0ac40058080259d00f8c4802c,
  0x8021e5003fe0807e08001990e6f3c800ab503b0000208005a718337c800cc89f84003a0800377010d408020128380000408016af0025388014080141b001610811e093665700000c80e003f5740078086dfa900010c807c0800ceb001bcc801e0535b0001226cd0c000c0861589000054800208870f70000d0803608002b30263bc804808027af00f17c805e08a9517000048803c0802a250638408054080013917440881da0801b7f08badc857608001b108004bd021229002a0800aa912312c800608002e7015e58801a080025100fed4806a08001af080028d071611000e0802b6d0521bc807803476c00220800125037bc0802008000ad080015107dc8100840880edb000148805a03c8cc001208186950000a0809013618000280801e2503f4508050080a86d0005b08006082cf930004c4809a08001a30092d0804408017ff00245880f6095794007258f6b800e4a183d000180800355277c00802260459c004208005f39c1b7880a4080008912edb08028,
  0x802abb000f54802606a6a8000c082c0bd0001608046071724038a08018df000fc08020080001367c2808040080027700db008008082c66f000590800c06252800300813679000778802a5e0444005e070998013a08643f90001948016080bc8000e0810c5b0034848034080093501d0c4824808ad21500004c818a08034690080a080e0163f60002864deb00014427d38009608051a7008be480460e73f000fc08174c500145880060c04a4000861319c0010080002b080010f1978ed00245ed1fc0012809970003605d0cc00320861f4f000040806a155b8c0056c399400060a4330000180800185080038b01b9b100300ff310002e0319ec0212080fa0d00017081b40806ac900031880e0080af9f000d288448179c2800540caf50000ebf671c00341f4ebc00308f5ca400f60ad64000741f20f800041666500038,
  0x5546b4032e02f1d8001820f358002c0c5180009c0b30dfd000008802808042c50015a8804808012b9000ca8802a077724001addf5a000a0082f10d00006080060801d750418a48030080024125e18c82a880a3140190361944002401cefc0018707f940002631e980006080538f0042f4807808006ad00231480a804b554004067c1ac0038080016131396481e01f9f84003402010c003601a7a8000608002831a8614802a06f198003208007550062a4801c044e44001808012af084174800e0800061080022d26ba31008e0805dd700650480023e423000d008001bb016cb0820009f684700001081420808da70001ec8330b5be7c001e08002ab080094d005eb100360bba0400680b01a4002408e8cc300001c80a009593b900000c80240800049080045d08cfdd000e0800ab50543b8805419b0800006161bf4001c08001c10110c48008c2b8340034,
  0x808cdd00265080640800f53015dc8801808000e3011a1880c803d6d800ac083ba170000f08018080096b236820801a080336b002b0c8022063a98002c080050b045170800c112ad800160d0164003027aefc00362db94000320df2740102080800f003578800c1604c00088082202d0000f0814c1b13a8012a043d6400540d2b1c005608004c100e6f0805a308c84003608006115360f0809608112910014ec80720b68c001f00c822001500800ed100384080ea29dd2c00aa08001e7a1472880640800eb70226b0803008005fb004e90807e080370300681c803cac473c009c084668500023481260803ae10067388014081683b0000b0802a0801b47007bd480222adf0800c608004070056ac82ba4f1078001808235c7000128804e2742f4000c08038050004cc8118080036d01e3e4800806b03c004611b7e8003202eb14004e088eaa700011880d2,
  0x801cb5120918801e269e14000608084f10122a0806614bf44001e0800db70b2d88801205f49c00122bf0b0001804e1e0006208013071dd4cc804008014750205ec8126086001f000030804808000ad170ac0801e0800be90cc90c801e0b6c88000c0801c73010290801e08e0a4005c28d7040004080305901d8d4808c0800b5d5a37848034080322901890c802a08006b9002820803007e900001804bc90006033b2b000540826e81000978808610b7ac0042081098b0002d88022082e84f00075c80360801f9900aba8800c118ef00032088d5cf00002c801c136524003e29067800d2080149f0c1b1c803c08008f520111c8082dde0f8003c0b9e2000300804d9500120080300806c9b019320803c207588007a0809f8f0042ac82ecb40f3c002608000c7114cd086180800295026ea08022080465d00a02c800811a0bc005208098c30008288048aea1880014,
  0xc3d3e000d42a86f8000a080035f029ea484a6081dfcb00012882c208029bf017dfc800c0800481032c1c800e080303b002e608012080d94500235c802a0358e800100801c450147a880080814ef70018b880100e875800382eb9680082080335b00477c81e8080023903bbfc80400805ba3003bf48092080040702ed90804808017e1015d60800a0802e390446c480180417240024320424005408004431caf4c80240800257012264826c08020b90e5d6c81660456c001b808058a300089080eac0cff400280800089057e64813408001b108006b900ce55000c024034002a8628080064080205f0007b0803001b930006c080033b0272b880020801c9900142c80120806c670007308040bc17b0003c34d8380036023a0c005406558c00481c3d64002401d7cc001208006a1003768804808000539d4bf8805c0800455023c20813208077b3008fec82ca080103d0db4d8810208002bd8df644805e,
  0x3a914000202f300000c4169d80024080d837000f20802a0996e1d00001480360800089080048b021ee10022080094f0029dc801a08000e5080025701247900640801567003420804a095219d00002c8016080001152e720c0180800115080022305691100240859080186085a6eb00021c80500802d61005bcc80401d781c00325c756800125fddfc001c1000035c4b86480620ed20800425bf394004208029a700ec90802a080b0cf0003a4806608d9d0024c0d4728018c134aa002d0080d0cd002540834e08002f92310ec80a604ce78005a0801091002544801208007d3016380801e081060700168c802a08000951f8ab0803008009ad02db70800e084f7a1000034801608139190004088006296d3c004e08000e308001b12183a1000608006fd0083dc80183eba1c003e197fa8000a0805c8700891c8122183490001e08007cf005e9c801c08013450015fc801803c594003808012bf1f988c80180bb91850000048076,
  0x8151610020dc80323be9e801c82ac56800b408219a10002e0802a0800ddb00b234807c08008bd031284807e0800151137ec880e0080abfd000188800a08007cd00906c8126093c48001e08583c002008000f1076da4808e0801d99054c6080420805815000e1c80180892bbd000084800883188c016c080394100159c8294080094302f22c8062483458006c080189b01630080280800cf722c950802c9871b8000408003fd008970803c08096a1008d488050421168007e0805dfd0002cc80180804a7d00ec8480466f8b80006608000df1c0494801202a6f0003c08998c90000a880d808011ef00c8b880264c5c0401d80b67e4031e1e3ff00002d118e4003a0802dc7029988805c0b0b000024080618b01ec58800c02a2e0001c1147980026085685700028c801001e894006e080085f505160806a0808d5f0004748008080021d169aec80060801bf7002590801c080a63d000798847a,
  0x8022390027f080183b1e4000fc080131911f41880084a01e801f032770801d007517801801d5c480114036c70009a080098f00e34c800c08890a1000024803808000650800199299bf500460ed0a8005008000e902492881bc08006c503a7b0803a08233a10000cc800c5a1f14004e08008dd00a038801a0800b1107ecbc80fc083e9a70003ac801e080012500cb20802208006fb049eb4800e080152b1b844080229098dc0012564528003c1c70a000e408007bb009b8882123a6334027a072480003c08053fb0078a8800620f69400240479c40008080162501f2a480660800355006ef88040081a0cf001368802cd15f0000a0081279f003240805a37d8d40020a32cec017a5d2d0800120800869025ea4815610928800780800dab006b7880580800ac1100c98801804816800060800925029694802c2000007558544804607e73800b43e41200012,
  0x5210480094080017500cab08020080009764d9308012081c2a30001e480c45a089400300808c3b00dcbc8066080281305bf08802607cce4001e0803263000770801e43ea1c00120805b3d016fd08046025b84003608000a708004cf045e59003808007e108b3a88030080021d0777e8804c080fc410056d080a4084635b00029880460ddde4001a0800cf70104d88004082e2470002a080141abcb80006080a7ab000c34802821e03400380801d530137cc801e0800e6b6c2c30808a0858cc700002c8168040694024606874004b008187750000a0812c03c7a800182b6958001001b468000c080726701b7e0807e08bcb2d00006c800c08085d30005648012a68e880060080170f01564880240d1e20000e897d4c00060807e43002b48801c08278db000600801a0802ba5000734802408010e7009a9c804667f5480008080048b00d83880ac08001c90800445008431000c0800ae7038a4880120813b2f00099c8072,
  0x80027796e55c8006080ea5f006ea0805a085102b00003c8036080161b00198080441fea18004608017330017f4800c08000c7080011b037fa5005a947ee000063eb2b4000e12cd8800100801345005b68803c6d84e0001e0801dd701604480180b019c00448917540016080052718c840807e022614012c08035bd0168b4811a08f44804704b7fd800ea080127d32fb6c82460b68ebb00000880f6081ac35000c94801c080078b00ff9c800602e308000808067ab004a988028080116f0806588044080017f080025701892100400804061036d20800e030b5c00604512dc000a08010910086d080602b97100020194c500030299a50000a734664008a0800d03017e98800e17ad3c0034080035b1889dc800601b918000c10000ef0fef40806008002ef00df808036922d340210089a6c02c425e1140360080020b4af2bc802a082c68003008000830843488080,
  0x70ed6800b608003d1141a7c80e415350c00ae030c880076558534001e080032908003d7008341000e080207701170480463adc280030080008b08000df074119002608194e30002e4808e044850003036f5100152d4a5a40204081d29700012481e608004fd4f8b4882ac0c33a0005e04e5c4001e0808e25000288805408000f1080049302bb010044171358001c080027738c940805a0800a9347bca4800c96281400480801fe100491480c80c6014004603b4780096080041b03a704801a080a4e10007d88028b5bfd8000c08000e306f90080020e35240012b3ec78002a0c2e3c00528d41a0007e7c725c03ec0800de500393482b8902f2c005a0800593003cc880ea0800e2f0099f480c6138da80088cb39b800540802fed000f30806c08019ed002e68802a02e8b40006313818000e080038b007f54800615019000540803325003b18808e,
  0x80028d00d364809c0800b1500b39c8054081ad4300198486360800641006a888004089e200018080019908fa30808a0801b550311648072080552702a1f880060868e9f00012c802608025f70027a0801e05bfe4002208009c701fce0805a0802543007f74801e05a990001a08182e10000d4807009b67c002c08009492c94dc80780352cc002808119cb001974803010f944001a080483d0011f0805a0801a3f046d6c8006080195100257080580800293006a808078768ed0005c080018501a548807e0800679029e3c805a080316d01362880407abc38004481202000e407f73801da080183500109c80c610391801fe5383b4033c080023900d174801e2110d800040800115080017b07812100240800977004b7880c60a8ce4001e0800551082350800c9484c800321a3dbc002a058d80000a08039fb009ffc800808013930bc4bc807608046cf0083d080060800b9b46e06c80061dcb080030,
  0x801d390405908024080a22f000258806e77b56400d0080079d9c7dc4800208000a75e7d888028080605300dbd8800c0b67c0005a251c04000c08002cf5cf1e4801a08000290d28c080e4142d68003408000171e11d080369403d4001408010c10e393c804008010bb12dac480aa0801c55030e788046082fbc0084057e7c002a080253d0147c0805a080134900c65480b0080052900640c80160804a7d00d20084da080072703392480240e274c001a083b10003a08058ff001a64800808008ad13c57c80360273a0009408650800420751ec000c0800859010fa48002040d18002813f15800600800a610129d880140802903000da080100815aeb00024080721cadfc002a08001b702aeb880300800edb02eae880600282d8022408005773726a08024080586f00396880420801da700126480580803367013b0c8024080006d699354800608002ef15c030801a08618d9000064802a31e4b8002a,
  0x6f773c0046088b5e3000078800c0805e21005bb080380c73c0004c080047f024a38801ac7ec64009608002bd00660880040800c5f136bc08056080078d001d9c80340c4c2c001a082a18700009880a25b5bbc00fc0b1b9c03401ee1e400c681195002ee08940c012e080881f0003b880b201bda400122087d0001ebab3dc008608b65150000b8800668eb4c009a080041b006cd8801e09596400080804b07000734802a5706c80012080502900308c8064137484000808001bb7779dc80360804be30012a0804602fdcc004a080142f07a9c080040802e3f001218810232a0b400f20800409016c708060080094d028f30806a08024df0013a48030081102d00351c81280800c2f00297485d6d65160017473ca7800a8081a7d7000f9880b208000ad020b5c80147330ac005a03a1d800160801433001a4c801a541b2800462cd0b40006,
  0x801297000cd080e8335dc003480800557004e3083a40808a49001828802404222000760800f7f15b3c4802a044ca0002c0849c5700003880540815c790000e080100800869018cc0804a08006ad32b064803621d1c000840800233020cf880ba0800989028064811808060110004ec801208001eb0077d080060568440006080085d00ddb8802608022f70c392c8064080a64900116480145e6d3c000c080465d00274c805a0776f000300801a8701b1d082dad0989c003808004196116cc805a0f350800220809bb700a86c80600800751025434800e235978010008006075c86c8806c080018d52446080380849745000070800c02fcd8009ac5df8400ec0c6d540112080363701fb78800608cd0c002608004b12ce85080280800c890018c08018080195b05e17080600889d710000308014ba6518007c0805dfd001ad081280a3ba00118023f10001a080b9a10012a480fa08000add61808801a,
  0x800c0b07fcec82ba080661d0131608028080683b00e6d0801a2585bc002203b5c8001a08beb0d00001c801c0801a170010bc8132080008b2bdf28800e08009c700291480120800dbd0098a8801e0816fd900058c800c0800d010014bc8046088998002a0800a930023348032082bd870000d0805e0490a40038086ba9d0000d480040802527001bcc808611fbf0004c05848800180808c53003d38801a0801da5000c4c80067d1218011e080adff0016448138080281f00213c861a034ec8001c080025f0800305042b11003c08006790095288006c72abc0024080c919005d2480360944437000018803212dd2c000a08041090013208024080005905e6088038080274d00c3c8805271a66c0032080017f02e3a0802e436404005008002a108003350147ad0024d10e9c004210000495d4d78801808392ff0000888024241c60005a0800eb100c134804e080eabb000770800a55f19400020813ab70011a8800c01a8a000a8,
  0x8004190758dc80620839d8019008000b50ef29882d0080017f1c8048805a0a23ea100000c802a75e220000208a3ec700001c801e080158f002420809414d0480002a2a5d40006080393d0069088016089c0a100003c80364064d0005a094c72300000c806e914fc0003c021cb800300b2b5802b8081ef13000158802232b5b404b2080184308e5b0809a0802239041b5c803e031f60001e08012791622cc80704d4fb400260800883aa5d48801c080220f074d00812c05e878008401d6a00014bc4508000a4cf98c002a08003d10f14108048080055189d180801a290a04000c6db0ac00160801feb001cf8801408006790089208022080046300b8a480542ed964001a5dc1c0009a0801d75027da4805057fba4006a080133703bf58807a6849bc004843919c0046094d1af00001880c605c90401040803b590019b4843c7d65d40114,
  0x802bfd0428748036233dd000060800a6100995c806c01b95c01ce0c4e500154080009503a45880021449a400240808a850065fc8022080008908001150add49001a01e7fc014213f74000c8163e1000224624bc01ca0b7178300000881063160bc01e8053dc401000801b2f030f3c801408006df006afc809a02dde000082bc690002208035d5001f44804208001a380a04880180800aa90032b88014038ed0003008001f308002f900c971007808f9a7f000020804c10000432aa7b8818c088e9001fa08030d70249dc80487eed2c004e2cadd000520898aa700009c802020918c00d00fb79c00d2080403f00037880aaade2dc003c0280fc02f4348274008e083e3bf000438802a1b46a4002408028d50036cc80b608012b90018108054081546d0001888004080032900f360800639af5c001208000e508003df0410d1002a08002a514da44808c08009050497e4804c,
  0x800989033b2c8006054530004e1167ec000a0acce00078080058f006a5080300804e5300c03081080800cf706e100808008000b50d9c00873601ebc400020805fbd000910803068fb90003c0802077045c088042213344003a08000531731c080b40a29480098080035bbec088803a29979c000c0803cd10387e480860808ca700a270800c0644d8006443d190001808042830280808026024fc4000a14ec20000c1817e800181e46f8006ea423fc0082080006507b0a881c80e3a480072848e1400140c8b9c00066053500018080ac39006da080163b3c4c0002080cc2b00017080348217a8046e08012410d110c82cc08003354f75e4801008038350040ec80aa20d320001c61a56800f00801b37014f88801408012af00472080042e237800120fa62c000c387b34001a176d6800420f67540024,
  0x80040700f0fc800e0a608800220801ebb0230f48026081fd2700011880045d88e0001408000df080010d1503f9002e51ec1c00180806c65012d74804e088ec91000030804804fc8000bc05ea98004e0801669000d0c804e08057af00881080220328a400c0d9ddcc0096080051bd553a0801436a32800600800f47002968804008a2cc7000018801e0a08f2700000c808c080a91b00765480602e30c4000440f8540056080099b117790806402f32800629a2a9c00221910a0002a03732c025e080006b08000c1469fb1052a0800cb305fca4801602c8b00012026814002636c5e00018080026b638b908010082112b000c3080020800ab500cd4c800608743b100008080220801e07003f3c801a0811f630000e8809608026270e0864806a08013f901072880900800047428f58801818cfd800383427d800040810a6f0002408002087ab0f000164801208010870029d8805a0803daf0007248024,
  0xfc110007e080cb710003348192080080f009190801054ae9000180800107080032b01de8100120810e8b000b7c80e6d7857002620800115080013903bc7d003c0803be10008ac806c086380f000054807e9e088000180801307001dd080ce0265e4009a0804f0900048080662a6444002019051c003c0825987000a34801cbe6e3c022e08017bf00c7c8802459ca600008082ed050001308028cc9e40005c0aa8a8003004f5c800960fb27c001603b490005a703eb4004404574c00c6080b1dd002c3880721c9eec007208002f9044bc080181463f00076081216d001824805c080563900befc81c0080022d08002b3029ff501561236c0001eb55294000808004c7019424800c08ec3c00940800623004d948066080179f11179881e21d0e1c017aca89500042bc73ec033408002ab0bc93480540803bad000bac803e0800233080062b00bf210028089f10001e,
  0xec0a4007001b00c00bc08006f100265c839a080f86f00028880f208005090800599007875004e080006d1adf08800a0f0b1c003c0801c09008394800228c4980018081202b0014a8801e080489b00032c802a90eae800de3951f4003a44e4b800302e648801a4c12900002408156950007388036080015d00cdec80ba052d88045c080089f0259e082dc040cc80008080514900e4e880125ab6d4002ea623a8002c0802c41047080800c08002b3006f68808a02e33c0040080040918ab9c80141375c40042883bb800244f2b20007801c5b0003c0809527001f78816c08041770022e08014549e7800060800295008c448010042e64006e0800f670056908034038088002008018131a25b88010037758018608016eb00111c806209ea13f0000088114080cee3001510803c073b98009c0800607070d0080367ecfdc00180fbcbc00ba,
  0x806c290070c4803c01ae04007c080043f1bf3fc800c0800d8102f79c803008004c13a7e44801a1d1f1004200271f000ee82905c012208003ad01f550800c01a3380046080aa39003264800c081d449000144805605ccf80064dc1e8000067a9d84009c33e76c004a08020110009088018c714980006080013d904874802e50109000120854afd000054804804ddb4010805c8d402c008045d900b3bc800c0807d03002224809001d23c00c46070d4003013002c008408012b30fa44c801e0800de5036b28806615e8140032444b68011a07f41400ba08004d501b71081d812f360012e08033250006748004dcb00c000e058ba0000a49ba14000c9cd1f40030080510d01f5e480140800419a2efd4802409997c001808003370b5c9c8076080080f00e538808a080028300e964808408040a301485c81580739e40024,
  0x82d2ef00009080203c5c300064283ea800440801b9102038080f601b24401ea0cffc00050080c9170026608012024c7c00be01e18000300800083080067f026161001210b5c400140800713b2df5c802e0800b93144c48801e080094f520ac4806208005270080a8803a025044002a08001a51631d0806208038ff0010f4801e08028670014f08264080dc9f0001288204081314d00022080e206e2ec01ee0802089002a4081387139f00046069f3c004e79c878001808004fd1a14c8806206915400580821f650002f4800c080042d06660c81520802e03004be880540817d190006208028168e70000855d8400046040efc002a0211e0001408206f90000f8801c08012710096008066598374000c0800bb900d794801804cf440042023bc800243110a00102080e9e70002dc833617f070007a3db2e4001e067780001c0812a85003138800e,
  0x8070ed0156e4805a0856cbd000078805007dcf8000c100004924a010802a0800481004edc80ee7bd8c00030082abdb00096080629d571c0004083ee7900009c802a08004eb287f408024da419800e6041564002a080137b002128803a0800f5901809c80900801c810033e481f40a52a400d8080b6590002e482be529eb00006080649301f7248022080017f00c060805a087885900002480660c7020005408001515165e880f2080b4bf00024480aea1874800060b278c001c08002930f0774802ac422a00072403a4c006801bb44033608207fd000140805e0a24bc000808007cd014df4803a08000478f9580807808019490883b08012080df1f0003cc80fe08005cb0666b0807e081b96500072480a0301284020c08092c500f434800a029d7800a805d138000e080092f49e35c806a0800347013e48803614b2b4001e0801e49003c60809c068808003c0264300030,
  0xfca8000260819f3f002494800603c388003c080066520f41080760800a130140f480c6393438003c080001f0aadc082fa080a033002f4c820a080337300e11883661d3afc002627802000581e7530007a080585d0054648066080c401000170803c083ea31000068803c10000e9275b408030287ba0004e11515c00ac5b35b400380800c91090ea480360befd0003a080015d08001e7017e45000c88409400020805b19008f808006081028300051480121b401000a209f9169000014828c08000833a350c803e080016700dd488018470db8002a166ebc000a08005034135208008080125323d850806a046764002c08026350009148022369ba000080800a6f0171b0800c239788005a080110b155d94803a08007c902ad508018208f20004e050a2400fc0b883c011c8081b4051a080277700a9208018080009d080020b01a551000e080202d0f0e0c800604b0080016,
  0x24b040001e03368400c0978d8c005a02d570002c0803541014ff88060c92bb800a612f08400320d1998002a15027400480807dcb000b748010080009546e63c8020dc8ca4044e08000df0198d8801e601b6c001a0800409898d4880640800d2d084210800e0801645000f9480100800a8b05cc4c80364cc4e8000e05f89c011421a10c00040801ec7015a4480de02904000200809355000e8084300801e0b02f9a0802c094746f000038800c0852ae3000370801c31f3c800608cab8800060801f99010e3c802c8e84b400a60801f85112a8880c208067cd00055c80a812f77c00480f49e400b2bc9ac001e80fb450000a080529d017214801208140dd00064880c808b56d9000038807045de18000c917310001408001bb05438880605efd18008e07cefc0018072a8c00300804ce7004a1c80140c9314003a,
  0xc30f400580801541149c4c8026102728003607bdc4006c12a6940010044274002005af8c004608ad6b30000788002328d6c00882000007984e1cc0de03649802d2080e567002d4c806608033b900576880580a50180012080a2af0009248110080dbaf006ba4801208000c108001374da80100d27a7254010823686c00b80800fa30014048306475b90006c080df0900106880180689b800260803e770065bc80060802ccf010330804808007e11644a0805206284400060800907005f70801a143ec400420801c2d0881f880460799140012072f4800543c76e0002608001911160fc80cc036a1c00300849b7d00004c804e08259d3000dc0807006fc6001a0177760008e080048b003444801408031db027ac4821008383b70002d483220801ebb0115f880840800871020970802408096fd001488801e080008313cd94804a084898f00012880100802d1f0295f881bc,
  0x8010910159848026386560000a1f31040030080280d001dc480080925069000034802e60f240005a080439300f6fc81d6080042d00832080640800ae7003a3880140864baf0001f08088be0e60002608000b524752c801e645f980040150408007e0803daf004a64800e04b7c00052027c8400f008001a56c95dc82ee080565f0002a08014868e2800b208000c508000e53769ed00aa541e80004c0829717000288801408018a700574080b40800ef90053c880fa08dcff9000024801401e544000a3ec838002a0800047133ecc80441f1cfc0022080457d004cf880320810799002be48006080017580192880840941b0004608000a72f1e1c802616af48028c080a355000d20809808001cd0e179080a824a5e0030a0972b400de080164f00267080440800d850c1aa8807015c9a800180a86a80012ddee0c00560802ea5000548800c01f6300096216ed40090,
  0xf22a0002e0803bc306e76c8036094bc5b00001880060b5dc401a408017d500146480141e78dc0028080035b6c186c801e0807c730002d08012114444000c0bb1ac0008759b8400781f5b9c016c080cf370029c4829608032b3008b7080a001e15003de08039dd03b5d4802408007ed062c64803259f2b8000a06b45400f20800067102350800608034810114348006276788002405429000520809f890010448024052e0c00200800805003bec808e2a43080030219a0800147bb600003617b43c003c0b0f8c0006081ed21000d70801c4490e800682a6f380190080706300dc088026080137b00d26480300e3584000608029f3000e508042080550d0002bc809608009a30c0f8080dcb4e9e800b608011d1007c54853a0205580144812f60004e0801aab004f54807608053db000438800c08000a3080035503384100065edc1c0024,
  0x21c7b000300802eb1000f30800808000b503e4e080280805cf9007ad0801e02a33c0014080085d00265c80040800ab544d4a4809e0800edb01587880a61b030c001a052208000608313750001f480ae75ce00007c080017f01ebe8809c4669b000c808024f7024ac083880800e8705b290809c227a48042e0a5c34006a7786980030065c58000e0851d1b0000bc804e0800c11009a1080540801acf043658802e080004908001191f0195002a139b18000255cff400060800b030175e8803c084dff50002308004081d15b000fa8801a151abc000408031c7004af48060c85bcc00260801979003b808138168d700016c016bc00781fc3bc01ac045f7401fe080008308000d3021f21022e025a2400161710d8002c03f8c0001c0800a3d0f9e88800607077c001a2cec88003a02b17c006002ee0c0006080049307cde8800808004cf2cd6b8800c,
  0x8012cd003548800a0285b4000c16ac6400624ee4b800a81f3c780136082a8db0006fc81b8a9aa2c000c1ee254001808012bf000df4804c0801619002814803e67ca600010d4be00025e0f951c02ea080071f010450805206000c006019b114000606060000aa9966d4004e08001d308005570178710124027318007808019510141a8804214a12c00200e5acc00a20474b000120bcc6c000c0800e751dcad4807208006b9025f10800a08003d1012c6c800603ed900024080699700133880ae080758b000354807e0a983000780800049080033719aa0140c234463c00120804177000d58801201d34400f02ef8c4013e01f768007c1b92a005ee0ef754001408010f10029a48004080433700417c804a4add40003c0456e8001004315800084958980042c06e3c007e08252e9000bd88064,
  0x1eb20024c18c3b800a2a8306401200209d4008e08004492004a880184612f8002a080088310b8dc801e080022d019398800208612d70002548042222da00028acfbf000320817c1700010c8052532a2800360812f5b00116480260805c7500049080240801e2505ae9880460e2a6400cc080acf9009c6c81a4100001f08000490d4dcd425809525c01880801c55001d8c827008028070063f48034224afc00200802cff00073c801c11fcc4001e0800aa905f82080260801241107ecc80de08f7c8006c08003b300e440804605442c002c080027700772c800c08003050081ac809c080188500a92480040571bc00ba04d67000129f0dec00243374dc0062080341b024e60805a0c64a9b000004820e04c65000b608098fb006ff4821a086d06100009081d0988e70008a6bd85c00340635f400120800355040bf0804803ac20000208004451ae0ac8042,
  0x80079f018bb0804c03301802529d05fc008608039dd01bcf880420802b1302bfcc812a0800dfd0492908042080098912935480140806c310047fc80280800b290152c48066082e273000348800e02386c001055ac1c00f215fef800060800d0101130c8036022090001ebfb2a400060418280024080006d08000712f498100a00810903000240800864a8d00052080214f004314803803bbb401ba08063ef00ae48824e040b9400ca0805fbd000b5883a2093fe1900000c805a08037f3006d808008083a3250000d0800c09eee8002813c30800060800bf53a71cc801414bcac003008013af00109480160810c4b0028c880b408009771e1fe080020a6de40052093df800080a28671000008808408b591f00002080060802b8d00169480be0800cbb00a39880c00b4af80020022378004205fcbc00580801e0b15afec802a08005e701bd5082ca07905c01280801a870100048126,
  0x8003d103a8cc800c08001f32e362c8024084d00f00009c800c0c572400bc05d6dc002ecf1680001a19a08c004608004490800655007441000e0800053080038f05ee2d00582083bc008c080c99d000be480fc0d0c1c01da7f3b7001b0080002f3272b080a20c71d0d000004802e214bf0002008002c50145f08118080018d03ffc0803008043cf0038a0805a37e9b4009c0800b8d011d248042080011501d01080cc1e0a6800500802e5b000ea8802207fbcc002a3607e0000e2d497c005808009a317ce2c80200901d3100001c80100800d3d00e13c80120853b3100021080207eb8f0005847e3e00068d2be9001fc07df2800180802ccf004cf880182ec0c800480800283099d688032046f3c000411d39c006e0666e0000a0700ec00e0023b4c00820d774801ce100000d08000353904a500c8080087118d6ac806c0803199000674803601f9580084,
  0x3a34f00070046890002a50c13c000803ef9c009608082cf00196080ee45beec04d006ca4c001e09728800240876e4f000020802202d71400320800239103298813c0705c001a6080187d00bd74801c080035900744c800602f8b000360800287037d4c802001b1ac0004884b5c0092948748007856a6f80036c8401c000a163c68003646ee04005c080017503ac3c80700801d3f1bd98c803e08054a9002528804e0487f4000603d9c000420898a5500004c8028080479901f23c80a40807a69006094802a080059f06437080ca08005cb09d9ec802678b8100366c596e40016024738005a2bd5140050080247d01715c81eccf53440292b0abb800120800c1105148c80080986eb300001c804c0804bbf00630c80082f711c0178080241700129c800e080164f019f408012023b040004051f3c0024,
  0x52f44005a64fb9000201fe1100070080509300a1108006184fd400480dbe1c0014081c4db00011c8012080025700d9a881da0804819000f04802e08005b31611d88054034ef0007e608844032c03e8fc001e08002cf008780808a087189100015480160800241039cc08078080008312e250804e092e8c025a2f500001a208000e508000f102f725004e08057ef00e2208018084b97d000150800608039010083dc80380800b6f00352c8024080008b08005f301a37500a00a4cf4004e5b11f0002c08000f101145880820840a870000e4801a08946f700004080486b7f1003dc080359b0040f88002099421f00001480341e57240038023a74003c31e07400186f38ec004c080983b00e0dc808c07d56c00100826a8500009c800626be480080aab2280090052fe8005a04a96c001008c6bdb00006c800e032558004c08026ef060030807808000a31129808098,
  0x402b0006a0800bb700399c807e080022d2baac0800802c110000608359ff00034c802408043a90056a4805203ab780002081cd2900007c80b2cf3510023a087a2c03c80803d9700166c80225e144800b40800e71053e2080bc16946801de083dae10006548008080042d013964802a08d136f000028802291014c00c604b198000c080018d00cea0804a0800dcd0014fc80603f11d40004058f440018084447f000054801a08002ab00cc20809c08005fb29ad18800404fc20000625044c0080080046900e624808211fc7000f02f91f00002a4bd8c005a08013810301a880c4c41a3000842c94480318080dde9004f98803c084fc0002c080170f00113880240804db101d1e08004080a30100970880503a760800705665080044080151f21055081e6080a85500019c825e08008690b73b8805a03c35c00040830eb300009c80121c52b80012,
  0x804b3b037ebc805a398890003c08000fb14dec8814ea6661400421972980054dde110012208011ef0288f480840803a4b01043c81bc0803833000b24822e24ca30003a0802acd001b6c80201b91ac004808016190010dc81800800d0f01819c80220803d8500835880c80a35aa100000880d80800f2901c898804657909c000c080006108001a30eccad00200818dcd000214800a64c9500066045dec0042055aa0001e081be7b0000b48066080998500022882c65efb3401d20815c950002888048080044505881880320800cbb003f5c823802724c000c0c59f4004808000f100f2dc8020081520300110c80120803ad503150880340f02100024408eb8001e038694008418fcb40002c33dc0007ec4b29c0076080177715793880b002d598004c025260006213de9c00ba08013af001318800408020b9003c6080140847c6f00024880220f2c940092,
  0xd329e8027408ef8002644442b8000897af180004019f20006208002330162bc811e047460012808629b1000170802208468a1000234805cbce774006c2792a4002a14bbf800360d608400ba0800d8700570880120804b7700100c804608d2880050107af8000408b55a1000090800c2c4258006e080033b05f50c800a083c8bd000138801a08000c7080065b01688d020261d4f0009e0808ce9012d8480a00fc2ac004e0805c0f00430881c28bd3dc045808027c50078d4807608001673301f8803e020354002a327b68001e1bf04c0028080518f0003e4801808011a700c324802c3638e4001208019b5063b508030c48770000a029034006608000fb08025080a408009890ec8b880040805e390059a08018080014b024ed08066099472900000c809004d4b4003c9e607c003208881dd00014880c408091670008a0801a407c0c0054,
  0x8027b900063c807299e22000440805945014fc881bc080131900aa6080643eae28003802924800840806e33005c2081de08004a903807c81b808007eb01e6f4808e47b15800c022768803e62939b4004c156d74003c08063c10005c4801e08005a706d2c080203d1080002a0817bcf0002fc802a0800b03059af88024a53250001689a7d4001e0802f7d082968807e025adc009016ea7400020800851298a08801e08008e90c685c802e0800fa10930308002030ddc0028aeb1e4007a026fa800ea01f76c02e605548800200803ba5026b4882263a68840026122870010207bc9400d2126d28004008000830871088206080161500652c8012080010f1afc3880060801073177e5480047d8ecc000608003a1007e7880540806aa3019e90808408015650019c8807208596e3000054801408277cf00005c801c080040903dcec806008074e10180cc800e,
  0x800709130ed880366186b40006080161500b610801a08007ed0028b4802a6b1e68004c080028100b9708002441ed4000c0d6c640016043ab800301c3c68003e0419cc004e080028301277080100800de5008fd0802402ec380036080496900e49c800e045e00000a3c345c00e6036b6000240311f80036080be790036dc801e0803481002a7080100800e8f00a2f08024034f9800aa080b119006d548180c7aa34000606039800c64c950402ee08177b5000100853e2775e40042080001308000bf155401001208000b3080025f1424c500320801609001e58802808005d5544968804878a1b8002c71d340000608040250007e4800a08005810587a0802a0d4cac006c08640c003e080fe4b000748801c08001d3007bc0800808000a7061330801e05b2bc002e0810d210008588024035d9000300898c23000030803609075c000c16fb9c0054,
  0x8007e1be28648012051ba00002080b495000eec800428733400080801529020d2c801608001f34296a8801e0800d0f01c434806208065c50028d88210080006508001d3340919032a081ab2d00143c81441b54dc00dc0805ae500183c801e34e70800060800dbd00369c801801a55c000e08011c3014a7080100d10d0002c08002e301368880040809d3d0001b08012080e44005a080009508002a105af79002a080047f113304808a5cc1f0004808002590153c0804208005510e355c80200b665c0040080017f00f90c803c08000e30141248036080e1d10005b8800e18d6cc0016080077301203080061651d40002025b40001c5acaf8002a082d94001e5c5ba800060386dc002a0802bf903cbb8801e08012294383fc811a18712800127e02340098080078d0abeec8046080147112a9c881a4108a800254080011b01d428818640208c026e0744f0002003e2f00034,
  0x803b2d0003f0800638f25c004a1f11d000a022ed5003ec0800f31002f1880de3cbdc400760800e356cb4908036021684002602b598001e0294dc0004082e61f0001d4803294cd30006a39b64c001408000ad048ecc8046080138100115882641f58400170072a60009408121e1000198801a39de5c00045f48ac006e7c322000060800c9d079f648018316e1c0024080071f0063dc803601cf3000101607d000180802a65016020802a0801a69022164824807d04402ee08001e700922080e4081aeb5000c3880061e5abc000a01fd5800540874477000030800608008ef0306fc804808003730d041c80180985d4006c082a27100009c804e080010f02553082d8082d4d5000b608138052030001c0806cf500d218802a08013ff29fff4802608009a3b32e588028099018005a08003cbb0100c801808020ef031674802a08008710305108006,
  0x800b65060a40803a1368cc00c00800d4f00fa14811a1a6358011029c708029a102c1401da2afcd000721c1bcc000c3fc33400a008001bb080020b01665d006e080004908000e30748d90108081f205000688806a08025f700a6a480188b5edc0008084e8c00c40807d3b00042c802a18c4c800cc08088ed001da0800e07264c00be08007f7006528801e08104cb00039c80180aa4e5900000c803c09c74400bc15949c00d6060fc0020c0800d1f01c76882045ceca0001c082b60d0000a88038080051717d2f8802e0800b51825ad480440800a31068cbc80780800529003b3c801cd6833c001e01a8b000320802d9d006a54830ca3b5ec012041b24c0010087228300018c802c02ed8c000a0803f410003a880240635a000304b9b4000120fae9c0054daf2a4001408018c110ccac80580343a400240a2c8e900000c800c08208c0036,
  0x800577089c4c80660879ea1000138806208023dd00fcbc8490be81bc015e0803e570009988040080398b072468803c0809c5f005e20805601a1f400540840be900022c800608d690f000040801e082da4002208008ad001ec08012080035b01fb6c8020080293f0053548030073ce400b802841c013e08007cd278d90808415bb3800320f5a94001c098c64002634c2e00040561f6000f80800c771389b0812a0800233b4cef482d808001eb00c41c82bc08004c10f89dc802c15cd24003a080008b080009502d0790048080bd6100085880260807e61000f8c801211a1d8000a3af3ec00fe2457b8034008050e3014ec8814a5c6424000e06990800180800dfd04061880280800685009978801a0904c400062898c8003a6b240400420801c4506e010800c081510f000e888014080394d03f890800a08000e52e4d84801e080006b0a64a0803c0806d39001158800808002dd03d5f8800c,
  0x339d10001608033cb00ea9c8002039c400034047b98007e0633e400200804dc901f8f4801e343660000a0e127c00b40800ae7002a24801a2c4230004608027c1000dec805a0800955a08c308066080035900b69480080800d55010f948010111fb4003608016130473e88036083af8100014481dccec2240172cedc000692080103d00607c804608001cf179490803e08547ff0001c4801e7011b8000601bfa4000a08060f50147488002080341300067c80360800a75010468800406870000ec1c4ba80046bc987400060278d000482f520000e40809ce9000258802008060790020c8800a08009710e8644800c0801529001014802608010a3004b80804604abd4003208080a500259080280fc0c00074081e3470005d8800a02c43c00502095ac0016080143301141880c210b6f400220802c1700b5b0804a4eba3400de562e20002e,
  0x5e2b1c001e2f3820007a089574d00007c800a93f348006c08000831287c0800203ad6c000c08001f708002ef00bdad404e084e6c50000b88012080b69b00060480288154fc008c08000710584bc80480802a6d08cbb480c408010850054fc811408504d90000e480720800f671e7488821602b6a400ce21cbf0002201b57c0044cf097c00661bb0780042050624000415ee14012212d26801180811f870005e881b6037e9c0014a03214003408010c902d90c80080ff26c005e0800b47276f30801eb5f014002c4c883c0036080370100043080480800097019de08028080d099000270804402c7f8000608009ad0665b480040806e9f00ed0c8006085b97b000048801a085f9bd00004c80dc0821c53000504809e080006108000d30a240101ec0826dd700027881f0a13cb8020c081ed3f00035080ae707bcc020a0498400076080222500206480200815a0f00017c8012,
  0x2ffd38000a080a3490005c4802008a337300008c80c00958640012080aac9001c70800a0685ec004808000b508001af1f5dd5009e08001fd0d5e30802a08654710001948028c3741c009e479b90000c234ce8002452eaf00070080cab500087080da07f0ac002402e5c4003c19213c004208795ad00002880480813b6d0002d8803c0800e091dbd3080160802fdb0185dc803203e920008a08055c900d6fc802a379828004e080314301e9bc805a080267b003e488060033c08002809ec5800c0078528006219d0ec0006072c5800d00800a8500463880d808004cd9ce0b8800e0d610c007e08002f901aba08154080041b00553883a434e1d0000c048ab8002e08142b1000534800e08016a90036e0804e0adaac0018080f4990041e4801c2f1cfc001e08002ef65f82080020d164400b803defc0060d4e68c02cc03910c00dc,
  0x801505016ba88042081857d0003fc80900800c0b1046ac80080800c2501ab4c8016080071324a4b8809e080e13500020c8012080111500101880ae2864fc009a02ad0800de08058b500074481eebdc5c000c408055a90009d880f808012230018c881726c79bc000201f360008a30ad3c00ac0805a6701f91481e8080344500064c816e3db4a8001c106110007408073930002c8801e0bc9ee10000048036080133700170080480802f4b0094f08028080082720d72080120803347004bcc8026070990001e019ec4004008002dd08b404806c080046300df8c8062080259f051338805808138eb001698802408003ad0cbee0809e0aaa5c004662524800780800449004578807808002e7b26398806c080008b290d60822a01a5fc00581b78b400440800e9b00cfbc801e08008db02c3a8805a6c83ec00760467b8054c08003b31d39a0802643af0c00b25b30b0002a08018490ee2cc801a,
  0x80d0210001b48004039984009e09030800940801a2d00e190813208034f100366c806c080025976925480060800dd5009d9880420818dcf0000fc801a08013ff0014f080660805f11002b5481a2afc08000f003c960005008000970800251047e01005a04036c024c2efd8c001ebf859800c40925c9f0000308050785450003619c21c01360c9c7800ba041e2c001841f694000e08003df021a18802e08001a5145344800e080135d0956c080a0264c00003008005b30b496080020800d2d5ba24c806608000a30800397031cd100120800455003d9480340a92e400146c00a4005816512c014a375e58067a08321f100017c8046080045500895880200805c050009b8801223d91c00b2080160f00cc30802c02e20800be6b181c0008759c34001e080385f07427080660894bc00165bf4580012080035904448480b0081c27f000464806008062ad00c9148046,
  0x2a9e6000100800185109140802a11972400c0871a4c01402677ac01ea220f0800323fc6d4006c2b50c40046080036d2fc49080e4080025709ffd880181a38c8009e0bf79401c008011d101dcf4823c080227500525480280801087015ad4803003e5bc00146b33fc00a20d391800160c134400d804626c0066065be000020802441005ac48006022d30000c166d78000c193fa0002215adf4005a155418002c08002e739451082260809a4f000cb4808c080006dbaef74802a609cb8004008566e1000108805c08027950132e08102342e9c00d20c6f2804140c01f0004e2806cc01920802a73005110801007dd30000e0802303000784801c080063d00990c800e09be400058080092b0415b08012052ecc00080ab9a4001049395c001e08013671b0d8080300819eb30006608092,
  0x8beead00003c813408009fd68c744805a0969bbf00001080040808a0b00f0d8807e03990c002a5953080020495208003008005290385188004080009506ea908018080014b7154a080380801ba705d230805e4be85c003608000c7080041903aab900620800815002b84808a0801c130013d08004072af80132074a6c012208014cb03c440800408017cb06aa5885000801a7b0065c880340c2df0005408001cf08c0e880240800d030012608038080137b0a0190802a08057890009f480660801e4d0007f080360f07cc005e0800ce300dde88012082bef50000b48002081fee3001300804808113db0003b080040816bf10001c8803ea0f654000418ab0c003801ab9402ca079de000960804ab100eadc807e080148d00dfe88070081268f0014e88096322524002008000c10160fc80403623dc001e080003d080081503e0110036487b840020031f34007e080201b0007a8801c531a5000028e03dc0036,
  0x3cdd4015208005cf0072e0805e08010250dfc2c800c0800425044f1c801209cf4a7000018802602c36c00c6041a70004235ad9c000437653c0036080aa590003d8801e080150b00f9b4802a080008908001e703f73900443e23c000581000065783570802c080145900a1d881c20830b3f0004ac830c080042d0cb4a4803a51a218005a0268440012080031306969080548f6748004a0800b5715e3bc804c080300d04488c804e080015d2c766080140ae63bb00000880100b41c8005408006230046b0801408023e303a62880240804bf700158080a008003471590c0800c08008cb038b0880720800e3b0027fc802c087e8f3000044800408005cf080067900474d00d21830c00134080de610010b8803a0bf8a4013a06005001420e1e6400aa06d0b802440243f0017c082668f0003b881d208000bf09f63c80260836c5f0002688046080021d42927c806803d03c00ba1d0f68000a020fac000c,
  0x80115f002970805a0b66dc00740c32cd900000480a80882a8100004481d4080065b05b324802a0820c3f0006e881360800d79158f6480420801bf701a9b880200800a610bb198807c08033c1065b20810808031db023c1081641b999800e404d2c0006a0800d2d07ec24800e0800b990097d080280800727043e00800c084ec950000d8800608173330005648032084ff8001c080267b009e40804826b290001e08004d500882c803608165290002b880bc3373f000280651c0004e0807a5f000e4c8050080659300277481680800d8b002c9c821670751801d44aefa001b6080009708001510bcd7d00c00804633002114800603611800160801df9027f2481741f905c0060080a09d00801c800c08000ef080039702880d00540526bc000608015250130388018080394d01267880080697e800060807e7300194c802e08017bf001aa08158080d9250011f0804c0801139065c88806c08014d500c00080c82122f0013e64e5240118,
  0x802777006638800631eaac00160807853007d4080200b7d000082026c7c00420802ee7094db8814a772dc401400801e4f002314815c080022d096c7c804809e1267000014809a080f5cf0046f880080801acf0015c880ac0800337122b8080420800d1f254e8c801e080010732fdc0802c03906801b4080001f080004713ec01004e0ddc94002c08e1c9d00005c801e08286e10004d0805a0800e3b035bf4809407abd4004408153af001fe4801056a63c00d20804159000498809204b01400400800409c0300c832408006df07b0cc801808007d30027cc808c48d91c0124080020b5332ec813e0489f0006208bf2ab0000148018082d44001c0caa64003ea10bd800cc080075100529081801890d000ee02ae7c000ece47180082080076d0785f4801a08005a70166c08028080002f1001d08068038020009608014990570748196080002b070ff880021469bc006608110830011d88004,
  0x800607002e5080304e0e7000209acc9000060803e7700314c80481f300c00100802b3d01061481c40858a3500015481480801a89001e0c80de08001b7be0aa08104081f51f00084880b267b444029002df4c0010080366d018b648054836d9c0014080004904fc248030086fbc003a080003508000b505aa51002608099d70097dc807e08005cf00f9f880580bafd80002080ded700149c80405616e4005a080001d40c56080361d850c00022ef9100010ce33d0003208009ad002d8c80fa08000533b88788062732d7c00d20807d77017d7082160801ead005b9481380806cb30009ac80d05cf9dc01b801ac5400ac21e0640014502b14003a1e91b0002608013c30a6f7c802a5dd250000a45516c0084297954004e246f78001e08000bfa054a4800608005ab00a110805408000ad01d83881e6080e5cf0069548042080363b035808801e0ca9140032,
  0x27f6c00060ceb08000e03caf4004c083fdcd00003c800802cf8c0052080092f044ca081200440a000900e4b4001ca01cdcc018a08124bd002bc8800e71f33c03ea0815c230006b8815608ded4001e08000650fbe40803a080006db5ff2c80480810d810011dc800608008cb023fd080aa080c5a1004f64802a08005652b4878801c06d9b0000604215c00425bc5c0004a08204fb000a24802808063ef018fcc802c08027e30030ec80220348c00006080fe4d00015c808c05f24c00cc084afe300004481f06da9940032080299b02efc080460800b8930ae9c809003bbd4019a0822e002e00800175a15020820408003730536588026080051113deac806a2b8bb8000c0805bf30005a0801e080043f006aa48030080330704f4f480200800097080077901aa7d00120800ed5004520800c08025cd08adb8805a030f34000c30acf4001003e0dc000208250390006688004,
  0xe529c001402b0e4019e0801b230040908106083273b0000b4804e06eb3800020bc23c007c100003b158acc8026080077301a6608160cf252000a8080038b0800989004951020a31cddc022e0800c95046b60800c080008b03a4e88078ad5938000e0801a7b00091c804208001cf080041b00a979003644336c0004d0ae140080094a8ad000014803c0800455051acc8030082cd230004cc802e04be70006c080b9470003a8813208000e908003fd021e65004a0800f0d008600801e2aaad4032a080a6f10083f080d88e6940002e081023b003774800608012c1363dc8808c080031300c440805e784fbc0036080038f092628803e080079d02d71c803409176b300002480da26188000580803700074080c28f0002388028022488014663ec8c008a08582800f40abf300006081564d0002048086080025f0b1c98810002ea280050080195b0575188048138c38007608001b7008d9c8024,
  0x8f00c1000054802c1ad7940028084a2490000fc803c08000a3022d64801a0546e0006414e45800a408005155ca1d08046080824f00024c800245e8c0006a11169c001e0800049757a10800c0804bdd001a58802008005cb00788880042fb5300002080582b00305c80040800295052adc8032089e99f000020805e08002b37ed1ac800c081348100353480ae1f1cd0008627ff2c0004080102100411c801e0802263001620802603fd040004080122901bf548060080144d0030fc80480800859009f84845848884c004c5bbe04012008001b100887483200805b250004048118513d5c002c088209900001c808a0cfd2800400803cdd00418880320800b15002194800a080277f09d7a0800847a8f0000a080013700e9f4802a0806727000498800e025dd400100565d4001a08002a10bd6c8800c121be0005a08014bd23183c805ab8d1c80006ae5e9400ac0326040090,
  0x7202a800dc0808e5100057080780248a0008a0800f4d02b32c8096057c60001e080015d08d1bc80a23217e000020424cc001008004eb025d648054081d9e1000e1c80120806661000db0805605705c002808018eb006654800c086a9c100003c804e08adab90000c0801e080d32b00129c800c0800b0353055c873a21d2e801d42515f00112080139105c9c4807803558c007e4f65c0002409e478000e01c16c0006053770006c08013ff023278800a0800b5155832480060800517020ce880180800373016848802611a4540046995bb000024abbbc0010080219500eb44800e072a70004c08024cd0098b880320911ec0010080022d015294811425a88c07461d594000c642a07c003aaa4cc0003c0802fdb0827b88006153aa4001e2de58000a838f1f000380800d691ba340800c1ed318001601c5540024,
  0x1ae18002a026c1400280800bb901edd4806c609b34005c08000351073cc808a09322001bc80aa1802ec088aadb0000f080b40801c3d000e888002080eef1000dcc80485e7a14000a05a4800026081b6d3000b5c802a93ade000fa08001751c062c809e081b5ef0007708066250dbc015c03986c00c00d399400127f9a78003408000b308005ab02a0610086080c9890004cc80ac5111ac00180834b2300018c8014022f7c00040800d2b0039fc805c08023510b0284800a05db10003008005514bcbd08020058570007c08001f3008928801808002f500d9c880b6ba51bc012a11f268002001f2e8019e03fcf400587cb4d40212080b17300081883120800d3f00c5d4802e274c3800060801835014b2c80120f60a8001a83941c00100837b7f0005dc802c080121f025ffc8042122bb80034d6d3700008130ba0000c,
  0xff55800a263d0bc000208001bb268b70805208005f365d9cc80b408012c100405c800e0808281000d2880642f3580005a080187d06873c813a37992800ac0802e07023100808a0819c39000984804408b4d33000014801615ac68006e16175c001c081e7430000b48230080132d07dd3480c0025eec01143f5cec000a3293b8002008209290002f8801e080d5130008d4805802199c003c083158f00017480360812fe500013880146d27d0028807d3c001982d3eb0000a1f1334000c0801aa70518c4805008a6ac90000648022080089b001c80804e0b7edc002408055f302d96c805a1ec078000c25b390006e0800b292385d4803a0803cdf02b080806814261002aa080103907214480e4b2b0cc002008028d5001084800422ec9c000c08002870620ac80321303d000220800b8d01509c80cc088458d00006c805a080146f002ac0800208273b9000c44808a,
  0x8bc080002347f74002834ec8400aa080016f09c680807c0804b25000cd8800803ecc8001608000c51738a48014080074f001e9480120cdc0000821fd30401ca377878004651660c001e0c2a60003227bf14000a0e58a80048080362306a48880f80ea44800fc080064704bd308064080067faff8a881880802af100369883b202897400b6080406d001528801008ace850000188006925aac00806a62f4002e08001193b5680804a199d24000c0800bdd0549ec801c080574701f01480480804ee900078c800603de0000660800a7f0c2ff480b014885c01180801619004f2c80020846c3d0000a0821c08001cd5f8b888216080871d0043c4801008002590daa848026080079f014350801e0c16b400827e8bb00018080094d078720802a0800565005724802c0800c31016e4483ba080020b08002a105f9c1008a081f7e10002e4800a08002570830b8802a080024b39c39c8006,
  0x5da4c003a084c2d700019880249c7ad0000c8daf680054c9483000600800133077b50802045ad500042081eac7000304800404a6c4009c38bf5c00660800059928ec0800c0809aeb0087a8807e08009c77cc59c80ea02a1f802720800d01011adc8130083a7c50005ac84d064d45c005443a48c0006080038f005440804e0802b3f008d5c80420cb5a00042da4dc400040cb184004a080038b026e00808a0800b15c7f89480220803c11021f78800e86297c000a0812811001818802a0414240018083a8eb0001148024080b08d00b87480480800e6b01c74c801e08000fb065e208044726028008408006fb002bd0800a0edd44017a0800bdd0116e8824208012310012dc80d8080a9bb002ffc821602930802a40807039000a20802603a4b4000c0801795199b3480460ae090007e21339c00120d7010000c08012290018d8809008000fb01e5e88018,
  0x8189cb0007808012c902dc006608017950b15d0806808965e3000040804c0800a7f2ae838805c080045571f3508012089a44000a084ad2f000078804e0805d3d00041480189b1e04001a080405d050a38809008008416613488016080b15b0099b4804e028e90000c0eb3f8001a9773cc001c08004270482ac834ab37b0800283668e8001e0804ded00db9c80663343e00014081a4ad0008a8808a5b27dc00220806c290166e0804201be04000208151450006c8801e125074000c08030bf02c974801021779400180806aa3000dbc807408014d50141a480ac0c3d14005c69820c03c605bbd0030008181510004708282080246b008584802a1f9ad8003a080e01d002814805c037c0c0034080043f28c62c80360800d1f007818805a0806253015084800c08081590006cc80540801e950c1d648008191fec001c089094000cb9cb7400026bc480005a,
  0xaae418003608020ff003f74803c08069c5000cc4808a0c9e5000d00470100018162120000c0357a8004a080188f0c1ea48006b8482800f40800fd101c74080ae0a38e40056b3b538007c0801b83007ec0800608024d701d15480022ef6d0007c08020e3015d08801e449ff400c808020b900172c804208018130ed0f881c608001cf0ab27c800e02264000100b6a600032080003d08001391e497d003608008bf0093b0806a0807a59008c34801a08001b1047e78837208001eb08005ad01109d0046d10838004e080006b12b31c82d80805c1d000c8c8024080588d00425c804c01ce6c001e08000bf01c4d08012080023902f22c801406a8a4004208fda9f000020802808000110d8f3080360867fc003c0e8ca400180800647076a7c802408350e700071480382a9814001c078fe400c802dbd401b003dea403485ed8ac000401a3f40090080065b4cb6548012,
  0x8062d500418080100803d8500cf60804201d9ac00200800e1d1b080c80341a5f8c000608003fb007b4880180288a80014d526b0004e0800b4726017c821a080004304bf0082a60a60bc00e6bd921800280713e800144ef0b00004080001f1739e880143e66c000f083c7e0003059e70002ee081a42b000d0c800c03bc5c001608072fd00e7608018080002b1b735080e0080015b06af3080280815a4b0011a08062080078d0d267c80183137e4004c034a1c00089f87dc004215688000300385a0002e0800ceb00411c80062afbb8005a034cd400d20706e0006008001c9019320814c3a2aa80048080854f00b7f8801031bca8008a0805d0500078c802a08001a508001bb0168f100c00805d130009f081347b1ad80082080677901154480302bee640092080078b0d1480826228af34010e08551a700006082e20801f01050cac801a,
  0x36a3a8009a0801ae30c6c0c80aa3ff4a00078cc9a10004e0800f950507ac805a08002c500bc608006080033b00770c80700809e47007bfc801208002a5007650802008018d90156d0800408025b1001b18806208046e50003c480c604dc3801546553b000da0803cb500061480460800089026eb080fc0800bb7453dc882c06241d800ae080749b000304800c0977840084c2f17c001008008f902d3548072025488000c1c5d80000e2afc7c0084080c9e300256c80ee02c280000c0800edb001f6880360803139000c24800608006f110f3b0800c02704800482395c8002408003b9055500811628e56c00d808007ed004a8c82220802f270396208034080003d93bb08805001f11800300a44980126080e6830011748384080362300113c80d20807e43002c8080460804db1000f2480385a33f4001608031430406f8806c080040905118080780816aff000ff0800208079ab0056ec8006,
  0x1bfa80000e3c947c006a14a0f000124eadac0038734cd4003c084032d0000c4803c083aa9f00004c804c119f04001867a40c000e04baa8002a08015370b9e4c801808031c701c5dc80240908163000014803408028db0008948060329e1400360800cbb17df7880422122ec0006c4405800060813bd1000c6c80300506ac000c0dc8fc000e08003ad004ef8807c08d62d3000060801a081427f00014c801802090c0060026b7c009a0801517023448801a0801b9101cdb480a815503c002a0af3d0000432137800cc0806e150003f080300816a7700177080c00f9bd0009e5f9524050815941400180496140020080170905d22c80b40be984000adb5568035a08590cb0001448024075804005687be30000a0801ff3092124801404a744002e08001b702a468803e12ec14004e0533e0003c,
  0x83646d00027882580801a6b0113d880fa08bc70d000024805408010c10c1194801a0801df900855880040800d0f19ed5080261b72a400ae11a3b80064080001708001c96dfe0100800800be9007f0080341e8ad8001a509f9c00b408042c503613c80040801e2b01ab2c806e080026b6778a880580ff228001e034b540020b0113c0022081215d0049088002245cfc0016080112702359880bc019f000028080004f1160708576208c1402a023c454001208041350454e080140802bf9009848802a080045d00c47c80480801a1103e9e480120800199080024101b491001208051e3000af4802a4ebb78000406fe10003808007ed0026c08022d41cfc0056084f80b000050802a8609b4000a38ba28006608744dd00002480c65cfeb0000807508000122079a4006008045af000fec800a08002a5080043f010d590036080025752656c825a0802ce306df88803a93633c06a40801b05000fac8016,
  0x3561e40068063334001c08dc0c007807e75c005c08052c3013bd481ea6a11f0004ed4cc0400260804903005ee880a64fd3f4009cba9f3c003625dc28001408252110000d0801c09c26f5000018809e0807e29007b34812602a0b0028801b200006668032400f4080716300b7cc801e334770000c080015b00ccd88026080007f08000a70e2c1d0016c8c58000a40802b99007fd8804e2e963c01e667883002be0a733c002a028100001c0800293013f38802a9db83400380800061048de480100803835017544803212ba80002808014e3000b1080120802fdb000a2c802608001850a94c0800a08003d1097d4c8014080346902119c80be0800c7739fcd880180812f71000828801208001d3009264805a52c20004e2081507f0003ec806c0802329122cbc803a08012b3001e30807e080264b000d74801a080010d2e6e40802822cef0000808001f36772a080b4,
  0xd74a8006e08001cd058de4802852113c00420803c5301ba38807a08040a301573480dc01ffa400bc08002ef011f5c801008002e30052d4800608005570045d880c805859800a80801dc500d028800a8e57d4005402bac40056080059f015700802e912d2c006e0351b800360801df5025ba4803408013d50d677c844612de6800640805a1702d72080380800af302f7108022080539f00a56c800e0800f95013cf0800a08074ab0070a480f20800bfb497ac88090080085d0ed09880c408015d7023cd0824c0865fb7000048800edbbad40030080009708002950704a5007203c92800180800bb77970f880b40897df9000020802e0800043080062308edc500081bdd6c002a0800b15001de080400800c110034e080060aa591100000c803c0806c0500078c808a080d73f00319881a6093241b00001c805808070910004d481b008055b100aca4801a0a90d8008a41d6bc005a08001b100b69080de080247f03c17c80fc97000c01b4,
  0x804df900082c801008041330019bc802c04ebcc000608004b1039dd8809c08022870038e0801c0800551137ad8800208066970153ec805e0801aad001a88802c03de10004c0807ce500109880740809df10043308048080037308003d7011201008e23001c00140805fcf00310480180803eff04c0c4801e23ba3000420800b9300a42c802807d6ac001e08003132b20c0800e0801e4d045ecc805e0800c251d6b9883840800b510017a0848008010e74ca520804208000c708003710411cd002027f5fc002a045968001008dfbf5000078808c08009ef01153080b2422f1c003c08062ff00c20480a20800025c44910806808009e30206608018082308f000110800c080061f66497880580f9438005c472610003008160690000b080420800167027a0c805408004090095bc8042236560005e0816699000c9c807e307548001421e38001f808001991eb05082b208149e90004fc81ea08005c9005ad880ba095eaad00000c80140800d1300202c803a,
  0x80101f0072c48022038a7800c8116d08000408002c5a14cf080201515d000c603b66c002208002e3132fc08060080135d025c8080b0063fa00420080102b01c8e08112086880900006c80146d943c0010024b1c002c08b2d3300003480360802bf30073d0800a080063d05ecec8020dd1454009a0800e6b0030d8800808014711e7a78800c1e5600004245d3dc000a955b780062080b1f5002d448034080069d0a698c801e77c400000e080217301555c8088020904004e881ad80060083d0eb000408803c080394100750080544b9bb8001402e0f00046370c8c00c208028f7004ea0804c081a62f000468801808002cf008e9880080800097050168819008036110016f88372080f79f00194480140802ac500087483ee048540000643bedc00140862c7500009480123363f800580847d0500016880c60800aab00690c8060073ca400320b298690000088036,
  0x8005b31429ec801e08006cd00fab0801415e8a800360844c7500004c80a608200c300009080f00801a51000b70801a080048100fcbc8034036834006e16ad08007801aa380030080ec7b000668801e0a01649000014812a2aafc8005c0800059080006d052d0100f008002f5009560863a08040bd000c0c804a080114702c338803c0828ec50004a0801e3c6cdc006a5e3a700006084881700003c800c08005990f75248008044714003c0a4f2400160c3be800260802fab009ca4800a080085306c5e8802008004cf017c38801c0311a0000c05ff58008a0800cb90453e48134082e6910000a4805208001af104a78807a08019150794fc80a0a17144024e0b02a77000008803a080004f3405e4808608000b30de0b881b4927ed000de080007f034f8c828a0801b73000da0802e16c194003eb42f08001c688f50003608017d50021cc8038059e6400280801c2710f6ec801e080100f0f19f8803e,
  0x86ac1800540800d79025d10802661c58c00302d490c01420d4d60023c080026500dc48804c080202900a05080080803e410103008028567510043407e178004c088b30005408081df010458801808005cf048768807e3687cc0006080819b002fd0817c08755c90000c88004276c90001206699c000c324234007e01d17800440800a85122c50801e080024b2a199c802a080a0f100d480800c080320900078880169262a4000e16b5e0005431d75800464f47fc008c301d7401f208100490009b080f00443900136af8804042c02ec2c004208001bb97f1b8803c080199303b910806c0917ffd0000188038d3fc8800ba2f10140024083524300008c80220802b690023e8805008029c3001ef8800a08028c100171c800608007cf002328803601c9740054083bca10000e4800c03e094009e0572e000540800fd3019c288016,
  0x253b80001c080028d61e3d88014173c20009083f60000180801aad1d929080be089169d0000cc80b40a5c24000e237bb003d0c597300078093840002a0ed06c00da0805dad0008f8838e30a74c002009174400400815aed000174801a38df3800040800773025e60800608025b100855c8014082e86d00006480480801d1b00365c800c0bd28c00940805c4b00093c8008080191b00178480280f24540002080b17f0002688046134a9c002a08000b5080017b147c19001408007ed01df308076086040900006c81040802969000fec80ac08001df30c7ec80e404854c0116080079f1b7c9080ee0800fa7442644819a08b021f000020819601d49c02d874af5c00340816439001f148006027150002c03c5d8000408021730039f080480265200080080042709ad2080540800281080044f011f39008e0500c400a83ef6040056080384100c7a0801808003010efff0801c,
  0x808eab00db00803c6de0d8001812313800620405ec010633e56800300d4e6800440203e0003c0b87980022080028d087714800608000e3013008802019e268001e1826e400281ec8dc006e01dab0005aa56ff4003c08001af08001f301fb950016080102106c348800604011c00060800397007740803c547f980026ad263c00120809a55000a78801c044d6000420800493108ad4817a684858000c08009ad52f050801a08005fb002fe4801e0ce72000280fc5d0001e0800cbb00468c81ce08000890800293039b59069008031db00088880060800b2d67dd54803803d4ec001812547c000c22ac54003025310c002a080122900b8608018080092f408e50801e08096a7007084801e0804963006c38801208a10ad00002c8076081a23d0001688008080836f000958802a0b57fc000a4a99d0002613ea9c0064080326f05c5d4800e,
  0x8003df0156f8804001c0c80056080002f064a8c805a08003b31b9478809a08008290296ac809602adf8004208d3c0f00003c803e0830c8004608049e1001f1480507fb44c003008011472b307c80120803c43000b3880241019000036030e14002808068d1000a2c81aa0374d0000808002590a47208084296c1800241797b000289da1c0003208001a52ae11c8090080889300029c8010093684006208001eb025fd8800602663c00be789c30007208003a903561c801a43f768000624d664004ea6def0002808312ad0000c08068077030001604e54c003208001158eaba0800a0804a89000ccc80d20800a7505bc08806808028c100605880160fbbbc00b6080227f1222c0803a08000a7080064102a95500080803e81006b9c81260828fed00025087a40804f870110988078041878001008000950226688018058e78005a0cd02c005608008bf01b3988004,
  0x80022306e8808024074bc8003808036230037788012080e99500052c80705b002c00085a0f04001e0800ce3008668807e02a55400be08045f700240080600800a139a95c0802c0595e800a8049498002e8afe4c003213bc98002a08020a1005ce4809a1d7930044c080116929d29882d031d188000a0ea7740036062a180066b478b4005c0800241075f4c803a08044a50005a0807808000e915aef08014026278002808013ed002328803c08001f721bc40808a3a3164001a0f7208002e9c8ed4000e080f043000700801e050bdc000a082c89100009080300800c6d8f59b08006080024b0625748122081474f001000800a0802ec105f13c803c138fcc005c0800745027574805201b7c800080aff78003602a8fc005e0800eef0b00a080e60801367001fc48156080067f01c048820807a6e800120800955056d3c83f602f8080008,
  0x176bc80048b635f80012110bd400200818cdf0009f4800a08000f1013200804e080f0170005dc8048085fff900008480b47989e4000608648eb0000608024084ee810001c8801e08062dd000c5480900801c3d002acc80181df064004408005c901d68c83be19d44800560e989c00be04b2a0044001af2000b23c39e4000e080148d0024a0801e02050400360a30a8009c0800599068c80801e100000d080006bce91ad0010080385700bd2480840800d1304f3d4803808599c0042082d63d000aa88018401bd80004376fb00008080eaf50015e0800a0801a930044ac800803cacc007c080214f00462c804402ab0c00040800cc7074a84809604e768000e08006d900c02c806403213c005608049e70016b883b20800b5d00335482d20a5edeb000010801608003f57f413c801a0803cd1002b70801608006c500a4ac80243087cc001808002c5102aec802a28513800cc,
  0x8011a50035dc80020800175016d20802e0cfe0400c6080564b000858800c08002c500ea6080020936a400100809103003bf482480ceadc013815d0f400c4080074b0087b4807a082c09b000880859e18180c001e080069d03e8c880363902f4001403f064000abb4ee0001a0817bbd00260c801e088db000041465980092080036d03f0d48004080033723349c802c086bf1b00002c800404db740078021a74000608001cf01a460803e55ef74004608000ad08000b321b80900200cde080288080071f00caa881b606eaf400901ad8240010082ac7d00008480743c56bc00c408120a900486c800c02d20400502a890c001c081267f00434480b40fbd24001208018f50021f080a41e6e980282080065b077cfc807844c95400be255438002c080427d008ce0801e08010c901cbdc802a01c430004615b0940008080345700232c8016,
  0x301074000e080122303c2788072081f547000214802e06229800f6082be430000b483ce3ede20004c14c8c8000c0800641245970803e0f796c004206d790007c0819495000288805a36a14c00361eb14804327adcfc0030782724009ede0a48000c08001cf297d40800c033038007026c178000e0345140024751dec00062e0388004e056684000605593000be21489c004a033e60000c5d40a8008a082d9950002ec801009c03c100000c8060080020b08005fb011a6d01c4080184d001ef481aa7d1ef800240ed5f0009a083c7db0002f4801e080cbff001080802415bc2800080800f4f098c68810c0d9710013a08a70c02080ba06c02ae100130001e08000a708001bb02777d0016c11c88004e08028490010a480020801327002fd8802e4c8444002008ac5d100008c80040802e2502118c8030,
  0x8024a10f78a080d0080009703198080060309cc024e5a554800ba01b10c00b213b900005a0800fd3001dac802408001b70160d48024080dd170034bc8026457eb000406988b0017a42ae3c014c0800d5503a7e480609d5e3c005e08030fb00fb58800c080461304d9d08014080710500d118800602399c0034020a54002a08002b3091560804e041d9c00620800061080093502878100760a88f9b00000c80a401f27401a208123eb003e58802008044bf000e4884ea08018e501c0d480500812d0d0000dc803caf2e2c0052024df8009604ccec00380828cc30000ac8024080422900895c801c08012b300144c80843136bc001e01aa7801409062780190080135d3b0928813a0693140004080143b00453c801a0800f5911d4b8804602520c000e0807e73013460804e08004b1d2c9f48016080003d08002770728e9004201a3dc0020133724000c054fbc001c,
  0x10d73400160800281080029301fb19006008058c100a848802a343ecc005c085cb2d00028c80280467ac002408024d9021f84804808003a1005d3c80600802d4d00375c803ea014c800be1d05740090080315d005cdc8042080044957d4888008080083f0250d8806a09b33b500000c803008001e701f8b4809c080413f02348480c008041350141cc804e08002650561c08020080004f08001750fdc010046080422f001554800208f62410000108060080128f025c3080b4080048160b9788004080028302d6c0808a080a4270001a480440c40483000004806408010e701c3d480fc080035b035d5481bc02328c011c2de0cc00420dac90002e0814c7500120c818e384d88020209e45401041deff4002e02fa90003c0d21080042080043f01c1348014736c3c001808044230004ac80160800cb56c7d70802a06d9a4015e0800ed501ffc080c00800fb30109c0806005960000a00ec040003c080001d080010d3919f90014,
  0x8000a3680548800a08649cd0000fc80060800af100208880380800eb9002558800c4726d000a60800b291d83d484dc3c3dc4002e080028d00a710809c01a8c800140b8e5000e208009054b2ae4801e0800fad511cb0805015c6b0007c080531d032178801e206cac0086080004304e41080060865b930000ac801c02954401fe02e0b000a20b8404003203ede800181071f8001809b54800580800b2302c6288032291e2c0096080004f5b3538803408002a5018ae080080a901000ae1c4ad4001209e690000c0883b800100801475000e88800e0802fdb00095c80600801c55001d74804e06952001ec0800a9f06a298801c03cc90002c0800e950027e8801c0803ae1000b40801208001fd08005fb011b15005c01a374005808a3f7900002480a40379fc00c640baa002ee0406b4004e2c6698002808145e70006a88254031910004e,
  0x7615e8003a0800f6700369c80f8b6ce1c002a080020900feb0810c0818b99000df8800c080001f08b380800809a7811000010802a332674004011ffc401ca0815b23000268829415a6a001ec042508001c08001cf025f50803e02756c0022081572d0002108054196cc80008382a48005808003f5005748800e0800eb712a50480302f182c0018080132700167c802e01e96000982bae700046039ec4002a02e65000420800529004344809812d304001c080014b03690c80120802225044880809608325df0000848146080006502d7488346080e507000444800c01dbbc000603d608000889b2b8007e07fa9c001e080006102a4d08306081ed810000bc8054171cd400520801387000d0880080804025002948801e02134c003a0800c0b03a7288072080064727681c80240279fc0048080027731a55c808403dd1c00065191680008,
  0x8263a1000084814608007ed0412588054080748d000310800615f6940054028aa402580803c29000814800a093c7800300baac80038334c78016c023670002a9a5bac000631af10006e0803ed7008a34800a08019330056408012080949f0009e48054026f64003e6f2af800460aef5401c820b3a40020080004905a7cc803c080a1290081bc83a80803209007bbc811808594b50000e481b2086993500004080e4081aadf0003e880e40560b0001e311ac4001608019970208c880540804d8d03de608032124e6400b246e8b800024cc0c4003a08141d3003c6080629c1ae400280800097738a5c803008030ef0004d48036235f8000e4081a4b3001158820c080e8ed001760801c02ff88001e04d4b400481d3fac00ba080012502d16881cac1f1bc01b00800d8700238c803a0802b2703dd40801e082204f0010448002033b80000c,
  0xffa4000401cac4002e40a57d8004855c2b8045cb9573000de0b234c003408016bd157104803008018b90387e48002080eae500069880280557280012af8b640030081693f002d3c802c01d5fc007e0802f83004600800a08000b3047a54801e100000d08001071dc13100e63b333c00a208068690003a08010080002508000494252810054898db800f20800e950a33848136080139d0181f88008080038b06f778808809c82ab000018801e049734001e080812f001110803c08f6280002080010d1c906c84f60800959003b888066080364f00365480080803001050384800a08004fd0035e880540801ee3019e90805406f9d800900801df501e1088006045c6c009208107a1000638807c080191509fc0080060801dc511acfc8032080137b00d91080120888d9f00001c80580800a97093e048050082188900008c800409d8b1900000c806856f524021c0803e8700693480de2d38900208080eabb0003c080ae,
  0x80741b00c75c803c921b94008ab8c9c80122701854008e66d518001201db14008608000670293a8812608314c30002fc805411f8fc003a0808d910003c082a6092ab2f000024805a028ec0021808051f7000310820204944c0014cee2d4000c080224b03e4f4801209e51970000088034080003b08000c5a97f41002a0800f47276f6c801a080197915afd88072081b0b300036480123eff30000c5f93480010080824f005e6880384da088000ab0dda400c6080008b0800251049339005002c4c80228044be800280800151036d98801e0c0ad400925d38d800700808e750045a8803808007db00f598815a428b74006e08113b7000178805e029724000c080a85500b4b480320804c7f0091f0800c121c2800280802077016fc8806e5d2cd4003a080008308000977d3779006c0835261000120803eac9a2c000a0800a49bcf430802006407001840800869025f088044,
  0x86d924000c0bca84000c0801ad508976c808408030d1023cc48042082458900007880de0800b033e4dd48074a689ec0430080026511ac9c8104085c93300010480780802f050010f4814887ac74002403ba84005a0800a97017310800602826c005a080062b08dbd080e00800e270032b0804e08000b53408d480460801ff3003828801a08001f302df7c80160803b5f001518800815f6280024080ba7f00347080fa0939e401160864897000250807e2e9cac000c33bef4000a08bd58001408000354f100080ac080028308004190084d9001208f19c00a208007c900ef40812815569006009ad87000580801a4d000e40800c1b29580018021438000208036ad01983480182605540040080061701b9e480360c32e8002a080038f073dc480322688a000060804a8900152c80340805ea5020d54802608001c103ade0801e0959b5d0000148052c07680001208000ad0ca1ac800c,
  0x8005bf01b22881c20800b57003c2480ec082b9bd000104805428f5940004084800b00005480480811ce30007448036181b60005408005936f5448801a080102101f1d4802251ef400024080410b000a38802c54f5e00028116370002c332708005808003d73c34f880080800f5b00d298801e08003fb080050b0060950006080fc370002b080360460940024aae48c005808001c100dd348020081f14004e93a090004c08011f5001d5880cc46ea80010adac78c0442080064d004e78805601a72c0072022e3802d6080326300c064800a0845a2b000048805a080045d06000c80080801247000d64801e0acf480010080d1570005e880380230a80004080c56b004e0080140ab979900000880a2080058f011f6c80480cd30bd000004800c080f563002b94803008114a700011c803408003b9011e1480240800f1700882c803c080037389970c803042a3d400240800b934aced4801e5df1800036,
  0x80074f002b28800c031300002e386db4001e08004b10342d880187a52a800120800469080051b00699d005c024274002208146990000d8802a719634001e0800aed0017e8800c08001390cc75080240801ec100c858805607a97400240801e490088cc8028080036d008124808c02a1ac01ae026f700504,
]

theorem S0 : RSFrame.seg 52999713000000 52999713997712 0x410410400110511555114155555541455455455454555555555451551555455055555555555555515455555551451555455555555555555451551551555555455555555555555555555555554555555555511555555555545555555555555555555555555551555555555554555555555555555555555551455554555555555555555555555515455555555555555555555555555555455555555555551455555555555555555555555555555555555455555555555555451555515555555555555555555555555555555551555555555555555555555555555555555555555555555555551555555555555455555551555555555555555555555555555555555555555555551555555455555555555555555555555555555555555551555455555555555555555555555555555555555555551555555555555551455555551555555555455555555551551555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999712991808 0x0 D0 7564 = true := by decide +kernel

theorem F : RSFrame.finOK 52999713000000 52999714000000 52999713997712 0x410410400110511555114155555541455455455454555555555451551555455055555555555555515455555551451555455555555555555451551551555555455555555555555555555555554555555555511555555555545555555555555555555555555551555555555554555555555555555555555551455554555555555555555555555515455555555555555555555555555555455555555555551455555555555555555555555555555555555455555555555555451555515555555555555555555555555555555551555555555555555555555555555555555555555555555555551555555555555455555551555555555555555555555555555555555555555555551555555455555555555555555555555555555555555551555455555555555555555555555555555555555555551555555555555551455555551555555555455555555551551555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999713 * 1000000 ≤ n → n < 52999714 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999713000000 52999712991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999713 <= b) (hhi : b < 52999714) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999713 52999714 RSData.cov b hb hlo hhi
