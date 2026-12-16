-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065096
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:27:16.172927+00:00
-- url     : https://prove2.me/submissions/2ba20f71-24aa-48e4-8ca8-946ba2a58ff5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065096. Every even n in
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
  0x378bc001002c5bc000c0d6f7400080ce5dc00ae59a248006097767800707c4fe800b6080c803000f5c8006080041b005890805ec50a0c001e08007cd0022c8800208191cb00034c80540820449000b9c81680e25ac004c6f546c000608046d3001ab8800208083e7005a44801e5ded38001c0800209565680807208375d90002348072080166d0ae2e881800800eb90072a885e208008ad004c5c80020803079010130801c0849657000138800c080043f16ab208068080451100079080c60804229005a94802808036ad0031d4800208005a700313080369846d4006a08d7f8900003080420cd2e400140801b91001d24804008004555c79e480360800257080038b02c9b9001a08010a3002c0c80423c5d20000a1e7f44004a0427b8008808013870b146880020800ceb69aaa4803049c60400720803c3500ce60801057abc0003e033f64001c21fe94001408069830015a49636,
  0x41d3ec00a6405c9000e608264910001048072080013304cfa0812c5730f8007e1048ac00220fefb8005401c9e00096096d5f700000c8006080d76b002ce88060080001f08000590c3619008a65568c000e08005d5c8af68805a0ad4f400420810631005300808e0e4084012e0800f5b012d2882c4080200014a729d7c000a0800065096618803e080032906553c80580800eb70033cc802608795430000208070080207d07ad00807808164f5002c10805405e9680042081ad3b001dc48018c072b4002408011a101f3ec802ab9be4800501917b800a84d708802dcba25900010026c10003c08d549300004880240daa3000ae08002cf00fe7c8018083a28f0002ac801aa60f30005e080e08f000324800c080276b02a0b480a408016330cfe6c8006080106900627880400f6a0801441d54a0005c4adc6801d203d02c020c0800a6f00ce148030,
  0x80076d5028d8801e0f0b6400120804f7b0190688038088dceb000088820a08001b1089ef486c68d17f800220801697019efc804803429c002a081ef25000210800208fc47900001c805402d1fc0004be1a24002a0800259b5b078802c0e5690005e0816b1f000114801a0801877285a40800a0801139025e248018080aa170025a48020083a8eb00005c8004080b04700063c800c1074e40012080dc7b000b58802a4ded4c002a0823cb9000ab0800c0f03a8005603b0ec01f608009250157e0808c08013d51044c881181790e800200802e3900128881e60800065befb2c82ec08004810073bc80fc07371c003c0353f4001e08004fd0da0e880b44cb4e00068024d70001805f4a0001e08096fd000524804802fa940004081742900096c800e08090430035308006080b449008a0480048d198c000c0805803005d84804808000f10429cc806008aba0700005480741a5fb40078,
  0x8003970078c080300800be16910e0802002c720001c5eaad800c8080dac9000118800a0933c3700003c8002069340006408041330019988002084d1a3000094800a0e6ca0001e2f7abc009c196a04000cad5164001a02626000160802c93002d3c800c080031d34b294803002556c00020827b8f000998801692a3b40168080143b07a244800808163d9001ed4804c081635b000204804808053830033cc8018080040730e0648026080cd5b004318803007ce9804081957b80436082b58300038480a20801a8904bbe88092080130d0c1eec801e0803f65005978800c08017ff06257080040e24e800180ffe280020080cee30004d88012080d981004c648004080032b019404803c08d10f50000548042081a5970001b08066080bcd10001a4804408015970036f480be0801ddb023940805c080147101aba8803009ca16d000008802a08c55f9000064800a08027770047408018081363300075080740805975003db88040,
  0x80a91300015480188e9c64003020cb04004e1f5b08010e080074f0384dc83540800c6100b014803474535c00240806ee30003fc80360801597014c8880446f0a100088080006b08005c906558100e6187c94040004ad3c00386af24c00a004008c006008202a50001ec801808106eb000c84801a424de0001008026ad06d740803c10f42800020801a3f007cfc804c080038b03f9fc800c0808bdb0043bc805008015f711353c80360804c730036f8833c063b3001740270e80012c6973c003008ba097000014804010e774001e080ae13004bd88024a8f660002a876444007e080ae9d000ab0806608007bb709f2c8008080a691004684804204dbd0007c595a28003283eaec00be3b7078002a08007270b73cc806c0802615007df4807803a11c000e0afb2003cc081f66d000478843e0b64f4002a22fd3800ca81d6a40012,
  0x80363b001dd0801a080025716105c8052080050300c6d8801208009a301e30c807a175d80010008003df118f8081ec0806db70022388260024fe800040846c37000060801a080061f020aec800608506000364b98140052021cf0002c242218001004acb8003204b80c001878b4340046082647f000d3882ea0897c3f00008c803008003d10800527007395000a08119750024f080720800359004e5480320809509001aa8819809e408000a08049b500bbbc81accdfef400066b12c000040617e8000605028c008a080222100a428801a0800e5700d4fc809c0800f1700290c805e08043cf0139b080de1695cc01200736d400b0021fec02d4b7f654003e08214d30009b0800c78bee80028097a6e5000018813208003d7620a24814449ac1c000608048e500e7f08048185100000c08023a706406880140814d530010c0801e08012fd2a7ffc800c0694e40024,
  0x80008b063d94822e0801da5194eb8804c01b1800014080e4710051e8803ab35a34009c0242dc002003b63c0034287dfc0078080729500033c8042081700b000db0805a082d60d0001bc80380813ae300012480780997fc010808660fb00022c802208004e1039d98804e10ea1400149762740004082748700039c80060800ce3580890800caa64a8006c080028d01cb608048044b5000442a3de8003011d87800220988af500002480d2028e0001c4080026908003df006329009c2380c005220ab14c0060080014b0310c4802254c1c8000e1977040016c5d2d0002a04b3e4001a08072e30062088010140dd8007e08003fd0f2ea480020d47c80010080da5f0010f8807208035810068dc8024029b14000c036f24002a0800d7937c0b0815208015cd0229fc81ec438344008a080006da4d94080ac030fd800a2080020902c52c805a,
  0x9cabc100000c809c080031d080034700f99d003e02234803280800097018d08801208008db00759c8048112344008608004277229a8816c020fa0004a08203d10001848094080b25b000dd4801e080044f0ccdf880120874bff00018c8002048d00003c659de80034080340f0006608006081bff700015c80a208003f500a7d0800c080016708001a501bb2900020c4ac61000004803c080139d03ead4801857fc04004c080510b00066c814408320b30000548230070c94008808000c1015864807e252d8001bc08003ad00937880ae77895c00fc080045d13860c803255f4b000c0038750001c08006f700c468801e080010101a964800221ba08006c29c980003608020fb001f9c800a08042dd019200806208023c900ca54801c04bf3c019208011c306f06080201a1820007e0851619000104801c080142100123c8014081cbc00365e007800a8b2d518000c0808e7f00029081ec080055106b1088312,
  0x1bdec02ac5094b4001e6a8090008008004454ac090800408003c7006bb8800601d574000c0800d3f451eb4808401b9e4000e08daa29000020801805b570000c1ba348000a0808a790011ac808c0809733008524802408366e300008c809a0809b9f00c0f0806e06ca64003c044d4400ba13f8f800a2629c1400600800c5f00fa9c801008005cb02d18c800e0278d80088080049d346ff8800e080b903002c5c80640802947010ee480781bb2440110080403f03037c83000801b73051134802457b84c000a0800d870791e8801ab965cc009008007c924c49c800a1678e0005a08016090067bc801e0dd5b0000802de200030084f40b000140801208019b1000a1c81384aeda4019c081656b00017480120818a7b0000f08102025a04002c036fbc0084080009d032fbc802e0807063000690805a01f20c000e2ae440001c6bac180066,
  0x8008bf002c4080380800a7f038db08022080195b11d66c803c080058f1a445c8006087374d000168800e02c8c40082080064d003e2880180d1ec801b808004e1006cf882fe16616403c6080001f084e4080684b54d00022081cb0700162c800e076db00016129a2c00420800fd3004560802c15d13800548f0fe000420841cd7000364809a0ddc58001408006fd01b700804208054a901338480d6cbc670007e080a81d00123c80547ce6e4002008532d5000064806c08003b9699c1c802a08001010170c080460805399004e0c8030080b4e30081fc800e08004cd02f4e8800c042320001c09fdc80024171d2000024890a4006c892874001e0802753046018802208029750007d4802a63fc3000620269d4001208022f7021f98801e0800dc70e98048096085b8f50000a0801c08166a5000228804808018d70cc7688044811970000c08477c70000c880e40cc9d006d6,
  0x89ea79000050801821212000d8bccff004301c8b7000b64cb374029208007d31426808006082548d00096c802a0500a0000e060c14003c13cc4c000408e50c005cd9993c0030080259d04238c8022088188001a66c044002e08016ed06fee880720803a4b0026c4800e31451800ac25c440002408034450009d880689b95180076041e5c00080812371000514802ac1866800240802f090005b08034080043f1759f880680800301007cb883ac08094a500900080501e4b200004080d66100010880e6080e243000bbc80460800f0d047100824e080bfa100019c81ce083139d0005c880466507fc000208000b5039068803c3a7d40002812eb50002008004eb02c6b080420804bdd0005b4801608013bb0e9280803008005b30a24e080de0800f672823e4803082aa3c00980809b5900039480240800b293423048022616998004e08002931a1e7c8036,
  0x670250001208000a70941148054b2c2f4004e03b0d80078080040902bb38800408040df0227708018556aa00024438b8800380808fab00494880c00b6f9050000088030060ce800340804c8d02d060804e085080100029480183771240024229ee4001408004d5662114804608003130090d880126e187c00740801f0d049334800608017b9015b808058080060d2a01b080783bfee0041a08392db000054805415d3a400627001c000a80800f59013630802e0806dc30009e4806e0803b450008a8803c088044100004080583490b00008080044f050780808413e998001e14cc3c004eb5c520003c080229d104fc880840905e0001e0ac9fc000608002e7312ea8801e232414003c0e1c1400401eeba4001465c3e4012a6888780018080472f0079c88054082bd870005d0806e02b3940160080102500198c802a08019a3031c208008,
  0x14077801620553740038080ed95003d6c803c07f78400120215a8004e46bacc000435256c0036081ad170000a880c258b0bc0012084103500050080820800d0f0043bc819a4df1e804ae080188f00c1148018080250101f074801429ab5c002e153f18004a0800833001b04801009b034002c08091030005ec801e2be07001020801319007094803608006c504cf00801008087710023a0802002c2a0004808027b3001df0800a0800f3128031480180800f290053f480140800b3f00188c80161a047802460801e1700a7648030081b0b3000294800222794800483b6c18001003dd88005c0802821003d60806623194401d40800455008edc8292080df85000258814c0800305009bb080f6c20f6c002a080d2790056908040041070005402407800060804eb50003e4804e080518f0029a0802a0800557029e2c807e0800107322e9080080500800048,
  0x80028702e630806408001cd03c3488026206efc000c16a3b4002a8a2cb001aa080116f0d50c48414032dec02a68d9cf800220800e7d00183c804201ef00000e05bc1c0004081ecb30001448048080022300756c80120803c1f05ffe88018077d1800302b74d800144808f00004086d5530000a880120e9f7c00926265a00156081fddb0010cc805408b421100005c810c1c380c000c50ec8c0036080092f038070802a0803b210635c4800c08032b700087c800c080013700ffe48038080074b1e64b48054a103cc00d2080017500c05080a0081b5290007b08320080144500d13081bc0463b800100800755011fe8807208013930026f480427544d000260816fc7000f44800a08086a500567080060322a400380d78e400b81a7b64003609246fd00004880aa08002cf0149fc801ca367040014080015b0800185015f2d00460800199080028d008e0901ac08003d708004d5003fe1004c,
  0x80427d00b2cc801e0801ef711d400800608000c703f484802e080274d06f108802a0800e5700351c805601a96800840801f011027f0802206c7a4000808064090002cc800a0204780020a3629800720806f2f01caa4803c08066f5002f74803438967c006e08012234963a8806c207c7000b8080ca09000c00801e080010d11304c80a2080003b04728080b003d720034008003c709c4e08080080510b0004608382081e8b9000804804208000e90258d8800608000d308000e30d10c500260802275004b408054080c4a5000a4880d28f759c00061400f80016080be9f002c4c803e080010d03ea40807040fc200008171fd0000a0800871181bfc801e0625800044171cb8007603402c00541a88b400327efb00007010000c129dc608080080492b000ca0801e08003cb004964810e0814ffb0025e8804e080110500314c801e08003d100b590800408009050025c8809696caec005408001c90ad0648002,
  0x3eefa8001c08019db003ed08018080058104faa0806c08137800120800119052ecc800e0807b55003398805e08000b508000e904f49501080800eb73dbaa4807e0800af1002b808180080179f14718080740ca3a8001608004d50328d48014080013903e92c8016080a0bd0015a880020ef5b4001836bf2c00a6080844f000858800e5799ac0016080d9a50004b0803ec8944c00e8081068d00033c81148062a4001e098ee004281c48100054402f8800786c79e8000a12524400ecb8ea9c0022159eb8005c08007c300311080160535bc009e02136800a8082e87700005881b0080016700fa7881c0080002f8cbcc8800e0811aef00016c801e026120001c0804be90018d8806e07510c002208dc313000018800e0836bab00005c800408000c701499480320800b1b035000804283715400645df474002405c52c02240800b990058dc82e608045d9000798800e,
  0x8018d90e8ea880c602b41c004e0800a7f005df080e00800593002ab0801c08005d50099488032021d7c001845abd4003a08029030be59080c6a81e0c00a2240060000c0817489002208800e131164007208b6c3b000038801e23d86c003a08018b9030f4880320800409009074807c08003012e463480269e3870007808064c1015380808e08019cf165d5c810808001a307c56c84e208017a524311081441785c8019208262c900025c802408034690008d4800408052b1000ad4802c080130703028480c408044a1002574804a0982f6f00002080de08000e508000fb01e26d000a080032b4708b0802a08030010947f4806c021d2c0018080044900e28c8008031d3c002a059ef0003a0456cc001e3f1da0004202ce44001412b0cc00180800de72bcc9c8016080144d260808804208001c108001cd0239c5000808fe8bb00001c8028082b70900051c80cc431de401ac0800295042d2481ce0cbff802d0,
  0x800d4f0a819c803a080b1bf00054080b42c40a8007e01a094003c08006fb0070a48036080467f0421388038791588006404cbc0001e08001df00d56c80241409c4001e080005307ff8080480522900012d80414004410855400ae080a05b002c18800a081bd7b000b648032026870000a08002932141f480aa080095f01fa98801c0834a150000f0808ccac718001698cfac00380801ff30065ec800408002cf01ef0c80a808001e707b00c826408059b100069c801a08018d726244880f4710ee000201347e0001808026c3015370804c15109800120801fb500324c802a36846000180800c0b002c70801808000e901890081b00800de70ed36081023f70bc04d008d9340012bde998002808078070037088008039b48000c08164030006a080480eaa7000ae08003df0060ac80d208043250243d0800608018e50043848040080617900105c802c16df84000a,
  0x8006854e980880580802b310163c88032131104001802fb6400120800191080024b08eac1006a0eaa4400028b97c800581eea1800f0915a98003e0800943003df48064080049d032dfc8014060af40012080013311d1d880484813b8001802dad800ee080007102577c82060d502001261d2114002208008bf1f70d080860830b3b0000c48076048558032c0800f2503f7c08016082b2f700005480440251740120082dde500062c80460a53c000b4063ee80018028128006e130cac003a08025cf02698880500800397008038800acf7e3c006c25290c000c080015d08005d50171cd005a0800503021000803e0555a4007208002413d9f60800a08042b500147c80560801acf0020e0800608006653214b4811208008c3001dd0803c08ec9510000188062088abd1000034805808020fb06fb948098081a56100010c828203e45004020800a21d4d6f480e4080007108005fb0239b50048,
  0x800c8950c288800443b09000367809e400062a6618004e080043f00ef34800c080008b0d9d9480240804c3303d4648018081048d001974801e0800ef961be7080269082e40012080b11f004d80803409ec58003001dda800660b7fb4004208003772dad58802a0220ec0026082edff0007488162082fba90000d4821a080115913a3d0805c0800313007b8883d008143470004c880200800d13015478802208050ef0360e4801e0801cf90133c880060803145017a8481560800175147c00801e08000a302e494806208002ab37eb00800c50d65800525ed31c0014c7b68c0040094b21f00000c802c06beac003008493d90000dc8036038558001008032c9001ba8804e0deb94005603ac3003fc0ed988004c170e80006c58c3f8002c1586b0001c083fa3f000258801e159f3c00080808f59000e5c80ac4f38b4012008061cd00243c8042080169727eaf08404,
  0x410b400e40968bc00de0579e0000a8ef04400120ec62800360808d79000f6c806e0801b230043a0800608004eb0122ec80160b45280020082cd19000218801005a3a800fc08001331266f0807220606401042831e40226080159b0010f8802c08001af008bc080660809a4b00f76c8022046d10018c080b0ed003a9881ce080068300768c824c080023b13fd94806608e22a90000188030022b780062080302300fa7c803c08000f101f66480280915cdf000024801a0801051001c88808888f338000e0800d8145005c801c03ba0c00029423d0001008055ed001590802019c7f00034080028d0586f88008284398005a0800139030be48024080275f00120480187a564c0030320f1402be0323b0051c086fd8000a08003d70e1b7c801208000a708003b9035c4100ec08019db00cfc88072152a2c00ea3de070000c02a188000a080164f009c248056,
  0x801a11001aac80980804e8500047c807e3afb38010608015410aaf7c8084186c0c001a0802e6f0008c0814808022210016b0801a023534006c113fcc001008620f3000144800c01c67400664b4c20023c214bf800cc9ce03000702000005b6cd90c0120803a7900b37c80060801ee30229808026058a3c002808000d3411fb48066558f78001e08073210006b4800808002ef1070a4805a08014cb01c52883de43c5ac001c3113ac008c426e540064080004f2714c4818608020e705467880120800599080064900554500907afd0c00500801871134abc800c0b59840054080aa8300145c8010988404006c080146b00276c806665f91003440801d7b0d0138803603c5e400729bfa0800460bd5dc004a0800985038a58800c4001c0000a08009491c38548014174f8c00a80801091001ad4821a03c000018808011d10166308058974dc0006e,
  0x82303000a205ea3c002203a8d8006e47aa3c00220ab31800067ff77c005408004cddb039c803c08001b70d08fc805c0817e39001174803a01c7d0000208111b3000284802e080065b0b8a1080360815bef0000cc803c080098f0046d4800e080021d528fd080240814f5d0006c8803c05137000d80800a7597eaa0804e080085103a8c480420b92c000e408484f7000368802409003e1000010819c041988020c8e40600046080452b0007d4800608001b11d46d88008a952a800040813705000150800c0807825000558802c080d0690016c0802a080007108000e507cb8d01ea08001f30fa66882300802f2703635880a80807e6b0016888028080013702a948801e08eebc50000548054648c6c0042080033b0800493007bf10002080d3b10035d48190664a7c003e029bf000520802ecd0028ec80800e15840006080006ba25ce0800625d63c0058080037700c48c815208005cb00b6808288080c635000290805e,
  0x7295ec00a0b1d3ec00920800e1d731800803a0801af300cd44805ca60dd4006a1c3e00001236ee8c000208004e1004ad8804e08001d30a7a04800a09ed7800660809221000ce480da08012c1039ae885be4ad71c00040820ce100143480422f96a000021097e400b808044c900321c80440815a21002294803c0370e4010208018df136a78817424ab40000c3091d80022080121f000d14802c09146c004c0808a490003b4802c4668d400420800107080024100fab9000a6555240074080125f01d1348004083862f00033c8050080264b015b8c805e01987800440823225000190807608bc03f000024801e0801aff006408804207da6c00720807edf000ba08042d800e4002408022f700198c8066080012530ca08803c0801b2501eed0802008035d500d450813c08002b32e24f8806e08004d508c744827a0802441001998849a0800e950eab24806c08003d705b9dc802a1ffaf8003c,
  0x80294700770080c40801b2300f22881f40800abd138a10801c080486b000eb8829c18eb60000a080109d027dbc80122e093800680803cbf00045880e2080574d01337481e214c3f0001808009490cffe080422bb6dc00fa4ccf9800bc081e5270019308034068bc800020930a1100001c802a08010c1023cb08036b41ffc00545a608c000c0813e0100255480c60801c4505da88802808b24b9000018805a081293b00237c81740801ddb0079ec805a08779e900004880d20802263000d4485c6133a48003a0800097cdc56c803c080586d00e2a4804a0b1778006a080042720ebe480140817053002bac80120c2a68000409cd8000f2080160f03025c80420800727983708801c080132d007b60802c0800eb918e1b8801288e7e40018082d94d000314806a08006f74dd960800803127000180800a93066fa0811e0801d35000d2c800e080c6910007e8803008163f70002a880460f7cec006e080003d0800373049701004e,
  0x1ccf0005482c688000a54fc6c015c0402e4003813ee5c00360802ecd0009208024031c58002408233a10000b0808a0ba07e9000004800c23be34007208047a5014f80802a02461c005e05ceb00144020da8016a080052f004664801e08020a1000e38808e0801999031cd48026c3f550005861ee40002a08000c70219e481400801aab1eca1c801c080065310497c804208538ab00009080f60877ac700003c805008b536100008c84084cd9cc00345a18b4000e0819eeb001e70802e711834000e60f7d8003c080189d0025a080040800655b2f758800208047c302a6f4808812762c004e08010a5001c688014080eb81000ec0806403652800d40800d55002e90803048f1f000ae08a1cc0124080394d0018e480c60b3dc000bc0800419006748801e08132b5000ab480280510cc000e080d867001160801c08007b502b4e88030080006702c5388044,
  0xe5abc0060211a5c01560801fe100dfe882460827af90000748012080198116aeb88048080279b0059a8801c041cd000a4089c50b0000b8801c08047870407d080200a187f50000108054080229f06a43880520801f0104fe0c821e40281801b4080003b0c5a00823c08d476d000028800a08035bd02d4ec800c3a9efc00440801dd7064b2c80040800f2500363c803c086c661000024802c082c32f0003dc804c10a3dc006c080c54100039c801e0802f29017a3080c00d79d0004a0802d49000d6c801e08000711dd4008096187e9400660584a80102081807d0001e4800608008290060c8802e0809cc1000a8c804e080007f045900807253cafc014c0d050401720800fa302352081aa0645b403ae47d2d00092080115f001034802a08006b9004bc880581000089398cb880020800a631aaff480480800371284284803a0560400138238530006e0804adb0004e4803408032e9000e1c8096cf49200038,
  0x2bbec00160251b8000808014e31d6ca8803002670800420804c4b0056248054b6ca34001608000b308000e31491f10072080100f00222c803608001390147608092365a8c003c080da8d001fc48046048fd8000e4549f4000a0803a6d049428809c080143b03ec708026096e2e900001c80fc0808c9900b5e48072080163304040880d608003f501695c81320800d13001ff880320800eb9064594802e97de08002c0806b11000880801878a2b000d008001bb3284d080449c9458003c0800223080023b0116b1003c08007b501c9b8802a08003d1003d7c803406df1400c8083e60b000044820e038cd00320080037300d7b080280804285014f408020a0000000ac2bd7780032019d8c00424963c000340846805000078802a08040df01995c80302d41dc002c5fd524005808008bd028554800625a250004208edbbf00006c8006080006b0e7900802008009fd0232c08058074310003e,
  0x8116c30013348012026090001006495000200822f49001090804008001f304eab0801a3d66ac004808003a91827f4804808080f50005d4805410a30c0438836b940010098642b00000c8038ccb08c00220807a1b00eeb0803c0247c800ec080010108001391aba8101ce85bab4000ac61050001e08011c3003f3c8032080079f059930801c2c0cb8009608001610262148008080061106bedc802e0804193010920801a0800a9701cfac804030fdd4003c080007f080015d18b4b500121263f0008a0800125221f6480a80803f65018da480060ec520000e3db3ac008408162a30009c4805e1c74c000360789e4002a080671f000f00801eb52d2c005a0800655004a1080e60af7e4021a6e1930002411971800500852153000268801c0346b0017016f990007208069c1000acc80181ec87400b808279dd000324811a96aa5800242f247003b6,
  0x80229f005b8c801e01c69800c6080009502097c801e08002b302a6c080300804e790020a0800629529c004408000fb02cce4808e080085f010110802c14d6c80046070fd400329b469800c0080014b184868800a080022d080042d01a785003c69495c002c921524000408328e1000084809c08003ad00699c800e03e2b800de0800883004de4807208005650035f8803a0800aab00240c800c10ac7c0024080136900111c804402615c001052875c000808347210001e4805a085378029208002d709089480540ea66c002c08011a5009c4c80360808353001da8801004d2680108069a38037808000531fadd880a80800065083ef880060826ec0038080564d00878c800408008a501bbf4801208371f3000360801a0803d210004fc805e0801dd70c4e30801e08135e900270c81b00800241080031d0149ad001408100010003a480240b9fb400042eff1400c803d88c0024080052906e9248018,
  0x8029a10514f0803408004fd06487880383f8458005aa7fd3400340801db7002ae480cc08136f10005ac803c080c8e700318c806808016d301570480e8100001d11699485ee080994700021082d00a3ad0001a0411ac00180803c17004544804008001d30580a48006080a379004d40801a2b8b1400240213f40012a99ba000420ccfbc00129d386800340806899001ad080144bc0c8005aa5f544000a080013d1e4aa080602e7520000e080195b000cec801e0c48c8004caff23000200800713003710801608010fd30fb1c80b0081e0c0018080af6d000e54800608026d502f008804609260fd00003c8062080c1790012b880360af4a4002408004d500c49480d208044290460408066864994001e08047dd03e96880400800c9d005088801a01d2cc0066080013d19c62882c8049248005406c7800086080089b00ff448132080a13500ad3083901833500016,
  0x355440018053e14004a115fc0000a0899ac007a0803b7b00a4088028080199903886880063663840066392430000c01f2a8001a02902c008e0800e570023e881e21f3c24015a08160550000f082ac08000e904f2a881e608002c5083c3481ca080004708000a308fb29000a085b44d000234805a057f90000e08006f1221464805204f3b0002c0abb780024af0cf000820aa2d4003c08216ef00078c801e080010d0305588042034ddc003e08093b300083880060800d0104b7fc80065c8d80001202621c0024091b1c00340801afb1fe6cc8122311ac8024608d4e8700001c802e080069d043c80813a080103900298c812c081d1590000f4837008003b30090b4803889b924004208036ad0080e0800608356570001048034080062300b1548056080095f02f5c0807c0490f800061a3f7c002a08070bb01b648805410efc000140806cfd0058d88024,
  0x8018b30024a8800c01e7e0005a08009fd475df4806208078830053088010080340f03cee8805a0d51d400ba080031d3e1ba081440800425046d28817608007bb001e048046082ed3b00006080120804ed10008ac8096020df0000e08021130009a480760811881000108801a1d6cb403540801537000c94801e87c670002a3dce040010434c6400480800c731576ec800e0804451001cf0802808000b54a6880800603e364003c08016eb001554801e0801a0304074080320889857000064809a714a98000808191ad000098800a0e28cc004208000a76e1a8080683275b0004808003e5014360801e2596dc069a080191b002d30822aa3edcc000a0227880006080860900081c801208015c511b248800808946800660809497000fa4803c255b8c000a084bc59000150804208068450098dc80020860ff500002880300c3ae8004263becc003c08079f30063bc80360800ab50024a0802e,
  0x800c2f001cc08096080144d004e34808e034c08006008496670000a8803601f3d4008008002690079f481240800b8d0013a4806e088131d0000e8803a08003d141b64480202e1924006a0806817002a608138080045d006270813406eba800720807b9b008284817a0800ed107d7d08210080011b0800445012951017e12339c0054081ab6f001524805408001af0800409018bad000e0809113001d48808a023ec400760806253001a58807e1d988c00540802e25003aa4806803bb6c002808007090580148026072da8005412fef0000a08183a9000c548054821cdc001e08113330006a880385e4a280060029d8800be025e54002c080095f005d1c8028a40d9c009c080052905a0b4800c038eec002601c7c8005e0800d8b0b3e2c810a080006513ab78c1b6080337f0781948174080005308001a50326a50186081e26b0001b88004080580f00057080241ebdd8000208011390660d4800c081b14500109c803a,
  0x48d90000a5c2af4000e08001d35ebe808178080060d00e430802604eeb405560800ce50327d880ae08003370a430480ce029da0006a080085d00ff54802c080fb1b0003048022072690005016b0b0002e08006c513be0480420800a6101c230800ea15a74001e08109670039b88024080049d0800727003df1003c0801c1302d838801e081a7f1000a6c8004080010f18a29c802408002410186cc8012080008ba41cd8801aa79c8c007e110848001e0254bc0102081556b0005f8801c08030ef00d5c0818e0425e4011a2be71000700857d0005a08032d10039cc8012260778006e08004cf01c8048084080915100cba481e6b36428004608c458f0000548006d405b0004e0eec5c0150cf3e3401e20800cf1001630809a20c58c00600803b2d000474802cc61c1c003c028cf400120814513002798802808005170f99d8804e08005fb4dd99c805008012310a643c801e,
  0x8008cb02d3108022080101f007aac804e481a70005a17b8e40030080011b372f24804803438c001e08007375b2390804e0c134400560b79e8001c080b71d0006308048041400001a0b9014000a0801a2d008e08802c08028bb0079a081da028e3400fc106f6c004801b91c007e0802291006cb880520800bdd005ba4800c08125e7000144805a0804ac5014058806c027ba00012080013301f9d480020800c5f004448801c9a15800194080015b01ead881f20800e71001d24823208021e90111f080122fa684006e0804681001c708046080092302673c802a3c9b10001208001910133bc80180867f6d000054808c01fb6400a00804c7302def480ba10d010001e08003fd3047c480440803aa506dae48022080043f027378806c4b7cb0001e080004908000c50d69d5009849adbc0010080156b1ee76c81920804f6d00528080120673740014049a6c000c2c590c0036,
  0x831ab90000bc824449f11c0578c72a64015c0806dc1012eec80248f603c0054080055700a394801c080283f0d4544802a0800b9b10ac288024080380b001fb0808608031b108561c804e08000bf08000c536a0d9005e0810d2100255c8086081423700106080048e4e68003008004b1050c58804e18000112b32248018080aa8d0008f48006028fe0014a080089f033da48066193980000202bfe4001005172c00728b9668005c08006fd007c408184080006d070cc881a00825e11000b4881300c80e8012008114d300124880200852c0f0000388064092550001e057b4c003e0a545800ea08026c900a1ec806a084ca41000150801a33674c00220fa60800540383d000b608034ff0036ec801c0c07d40086024fa0004e0800a6f001b44805a08006a306c4d0805807d220007e09915c001a08002dd4b2b70816808ba6000ae089e4c02200855f310000fc819a,
  0x803bff01d97c80180bf33400800526ac008a0a057db0000108010c9d8f0000e09fee4001e08005290148588006d7838400281ee88c00060973b00032448e1400ea1b1b680082253e6c0006030d6800a40801537120140801ca3c158001408009e30229608030080135700320080b202d18c009208017770789c883d0080028d07eb58803621746400380801acf003dcc801819c99c0012084f68100003880641000067681420803808005650050b0801608fe34700003c81c40800049045b8482dc36e4ac00060b867800720801807000cac80101ad2040072135f300008500600003a0c76140014086056900006480dc02e0a4001822fcbc000e0824e95000160800a0800199008b14801408005b300772c8036313b58001c080a4c300618080304017600024080bb27002868804a0809da5003f1c800a2d64b00056,
  0x89d439000028800c104db0006403d488009c080095943bb7085f6306424006c083cb7d000074800a080591b0006d8801ad9fcf4000c1a453c00400804b0d01170c800e08004eb78bbf080042d937800bc080ca5b0048d080462dc24c003c1f7a84000208032f9000778801c02dc30008a08004ff4247dc80a20b31780032081b3830006f480580800407008334803608000a703f1f880742df9d0007808006531e61a0817408007bb01673880040800dd3010470807e023d0c001e08002dd05a258802a04ccec003c08009ad095c34808c080036d014f44810c0802f4d01ea14803290aa38000caded80001202f8b4005e08005c94a50208012082ad33000054802a117708001a08001cf24facc805208005ab0037b081d6080a3af004fdc815a0801db70f975080ae2061b4007e080106900457883a806fbe8004e08006c5020a3c800234524800600800cc71c8748803a,
  0x3d0a4005408000b301ac648030027ef400060800d1f002ce8801808003b94b4818805a5e89fc00da08003f50087a0800c0deef800701970e8000808000c70610d88060080100306b31880240e9a500102080062b01ff4c804c123804003c0818b35000d74811a08005291b415881b0033a3802fa0804783002c34807e08001c9069708815688383c00d808010af003ef4801a08001373a24b8801008072110028c88086080637100447480a8031bd4000c0800fd9004e8c80304adf5c003a030c000008081cbc7000830802a080119b1c393c80120802abb009248804608146150013d4801a0800cb5007f188018083ad990000b8802e080062f00621c801a0800aab0032c8800c081e4e5001660807835a55000480a3b20003c6dc258000608046450005b480120804b650221d8802408002650068908012080025f27f3748028080d7b300018c809c080a53b00dd9480ae3cdd2800200802e850056d88060,
  0x3c0364005408007b5032fcc8078030244000c320d7c0018178b14000c54c9640016080244108e0208020c6f92000460806ebd00a4048044080013d016d6c8088903714005ab8aaa8005601dd8c01840800b2963dd3480420688b0002a01b4a4001408015bb00b9b4805e080087102d19883145b765002c408000c18f423881726c9e7c00901e2cac004e0808995000738801227171c000802927c0022023a90003808d07d100002080100812c53000840806e0807415000344804208004cf2689a0801208048ef000d54801e37a0800024b3fe280004080024b2aa0b080b4264b58002c05903000701da030024004c770008a0808d23000234800c022ca40002568ae0004e081236500033480de04d10803120bdc4c009c065f8c01800801f51005f5c8022b7c918002a09079810000248024,
  0xccfe44003c033ee400ac517044003c05a4bc000608000b51b028880c208009d900810480a60525a801da0800bc333c54c80140800aab08948c808a08060ad0162e8802403a420007e0a975c00cc08007d306ce8c80220801b050040c8805c080026b440e7081aa0802b4f010aa4822e083f0eb00052080cc0800907003e18808a0801e130062848004869acc004208073bd003408801208006850037d4802008000d389bbec801c898ddc0054080022300f7ec800202f0600064087dfb70000a88026080508300066480460801421328a40801208009a903cce480ea0813c21000be8818c0803bb7024810815c038d4800b00241e800180810f690006e8802a08671690001f480ac0803551000a4481a4080a8b5000ffc83e6853ce800840244600048ac2550000a08046cf007bb4802c080240b0012c48018bedc84003a08041b7037c80800e01f5440022080022d9aabe0805c022ee80012,
  0x9da7400105f5af4003c2856240086080014b080092f00cd11002404cfd8009c0988f000d208011fb0036ec8544080087101cc44804208003710c07e0800802b49001ce080a23100354480223c27f00036080069d231cb4802a08054b3007590800e3dc5640088c4d3dc006c08028ed023b74809208077b9000248802451fec00030088f8ab0000208028080076d02c370806c08a03c9000078802a0a038c00308c4bdc01161212c801a41b8890000608088f30027048006137b580072080009d10006c81a808004450423cc81140810a750043ec827c8d15e4000ebb6a08001c08040db004b90803013f470011001db30000c0b874800100803b9b000ca8805c2c13e00070080044922ab80804408011470084b880100c56b8002a38fb44004a028490004e08c340f000094805809c5f4000e08001851b6088808a061754003c,
  0x804fff003c60801a083b1e3000584801e0868ac5000070804c628ab8000c0800043080008b162901000c171108000e0fadcc001e64ce700018080035f014120805808015670737d0807a07f27c005808000fb61083c801e039f30006e0282bc0040075b64000e07d2d801a48e84f000f006eb7000ac6c4c380008bc00d80004080455300204080aa227f740078bad62400a8057d3c005a0802717003e0880b20806d730002f48050080009d080037708ef4d001e0802da1015b4880280208f800142b4240000403e20800500a29f800ee02de4c039008007ed0024b481dc18271c010625cc6800e0083faff000038803a0838e6f0001bc804e080010f0db768813808081a700b868803e171f34004c171f9c00c20801085018e8080041d0fe8000e1800007d33e648034080222b02eb3c800809abf4004806103c0090,
  0x9947740046550c0800124ef6cc00a42bdf74001c0800d3d005ab481b8080201105f44c80ac0809dc300018c821208074b900e6488010d61688002003ab3800d20805fe700139c805a025b70001c08023ad00a188800c080006d08002590b61c1003003c4e000060eb8e401040acfb40082080908500037880c808001f71467f8800408004c70800623005bb100060ebfd40072080199900fcc0806e100005303722c800a09c87002de19b704001c08004fd0075e4804890abcc00260800049080042504d081002225f77c001e2040000032080ddf500014c801c1a001c00020e85e0002208676b10001ec8036083981500057080240b3208001e0803ee100897c802a080004313d4188050080032b0143988012080c9890037e480660800fa3001ec883403e0f8800f0080040f409c38802420052000323cf044002e08005db15282080a40800d0301f7c880c00803ec90093f881fc,
  0x51e2dc0030083b4eb0001cc803c080015b080075700d28d001e0e9548005808010850010088038045848000435de1000423998ac00140813873000f4c80100801a23000ec4802c0800347009a34803a08051a3000be880080800af1004f88801c12f510003203b92c008856157c008032aafc007e037c60014e1361c4023a09405001d6082710100077c800c01b61c000a08003550800445014f590014109bb000f40801777004368837a0c75ac00a00801c2b0d8a5c806e1242c8002e08021e50047348026080045d005330800a08043bd0097bc804e080000d080001792a181402c083b63f0000588010089238000e08010c1007acc80fa0801a210023e8801a08003730134fc802208003d700eb80800608001e70ef5ec803c01a004002c03aa3c001e01e058004e091ae4001c08399110001a48228080602f00fcb480ce08002c52d4eb8801808094450008d8803c0800cb9001700804e,
  0x803307000a64804634521000205d7330003a72b94c007a07d108011a11762c000614bf18000a0801ac901c2b4800c08174d1001134803208239a5000068804c08005cf118bc080240ab2b8009208038e3000eec80ee21f0a8003612687c001a0800f53010f78809c0941e0001c19d20801f2080043f6462fc84ec081b473000dd481f4043774003608054f70003288030663e48000a082841100035480203cc40c000a0659d000305a8c7000081d6d20001c08000830213a8800cd7ea10000e8cd71c003a5f16c000060e9634001408008830b671480226717d800420800347010e24810408f18c0004208b84005a0800c89015480800208fc23b00003480540811a23000404800c080010f9c988480ae0800119080025900ffe100361df23405ce08b30cf000018801e84120c002404293c00d20813c99002c1081e2,
  0x2c53380020379088003605692c006a6f439802240800139035780813c080063d0bcce88006081d3c3000294804479f81c00246e0054007808287a700061c8112141e8805b4080008907b73080e20af83c00141307ec001008010f3009eac803608000ef03de188014c56d100012114c44001c1c72bc002a060a2000420800463080051b004ecd004a048338000a045ef400141c2aac001c0800611010554807a08060cd00eaa080f008000ad03170080b2236e14008c26e814001c080335b001854801e0800095314b508038bbd4e0002432f7080018080015103b4c880e20842ee300003c827e08000e507b5f880fc8a737002fa191564003a081e28700007880187c1418001208018d90089ac802a5890e0004e0801b59045e94803c0818c07000144800608001d302c7c080720810237002dcc803e08c7a00040038a600002,
  0x8011593823d48098098ec7b000014800401d19c000e081172f000a108004080003b058a588030b1631800025168cc00280808a5b00687c80569641d80022080139d002b4480981c1bfc000a042fc0001e1680e401e803ec3c044a0801e6d03dd60813e0cd15c009c0404bc001c08008bd40107c809c0800c9102d60c8024261684004e0800b230021a88020080625f005d5881c20c491c007828bb74006aa09a10002a123ce400a815a464003005d86400360801bf703dce08026080d5310002bc81a408007b5014bf4800a64cb48003024c2b8001808000e3080026b04522900780802ed3012b588012ce6c4c0030080f7bb00042c802008070cf000a3c855208093190028908082304ac40020117bd400a085038c002c092aec006408003350df794802a080017f28a4d8800caaad80004808004fd8997908006082ab450000b4804e,
  0x85a2b30000308038496d00001e2a99d4000a0805551007290801e080049300627c800e080c853002518803408001372fe17080960dc83c00d8080006108001c1137a55020688b688012401be40025808002811c3b30802004d6b00028080041b00738080f2225fd400240f1cfc00c6080242908e3a880900800a570307188010c5e93800328e856c007e0800dd300693880a01556e801200800529002bf88002058fcc001208004cf00bc808024080018d021c88805e59e29c003c0803cbf00efdc80500802cb707bcd4800a3744f00042080307d000534800208000a308000ef0926a90124081013b00018080120c7434000e0800515249740816c08057af0023e88110080432500f898821cbd7090004608002950e95d4800e080491f0014488040ac117801220800779005ef48046080889100277880e60803e290004cc81ae0806b5f0046b081d00803b03000cb0800a13038c003008001a30175d4806c,
  0x39ab9c001a08030a301e610806c266f68003408010fd002070806c0803d7b003ca880200805ddd000dd8801207773400a2100005337b970800a080034708006d30094a5000e43042000040803b89002dd8801a12f8fc000c0822af3000c94802208000df014178800e08009ad0200b4800401b6e4007402b7bc000c08023c500b02c808257f1200708080023908002a500b31100cc5ae8380044074e900034207d380008228268004e313774005203ea480002080af130023fc8004499d4c006008102fd00066c802615fe60000c080245f07c2888010ce5c9800140807159001400800a08001910fa80c81ca091be80006080026b012d9c805e16dc100038080384b01cf6084b610c00c00b2da5410003e01d2540072038110000a0802b3102a834803c08098dd00ad04805008365c30001dc808a11d5b0004c0801e250018a8802c081bd5d0005c08028,
  0xc277401ccdc1a6c02ee57b670003c0800a7b008808804408025e10043d0800ca889a80024080cbb9007b108024086b3f9000038804c08003730278d0803e0806947000ae480300b4ba4038e02d258003e0801357292e64802a0290a800f611b174005208001a3080029302881900440800133020ad0802201e90c00320800a49001a78812c620e10001c155f580006bf3db4005608108cd0006208064034f68006012c0780054080044f003330810a0a82140090034ad4016c27a50c007e080014b0b42888024216ba000440802875000b78800a08003b9056cc480321634e00022080076d004aac8020020e0c005a01bf9800360a0954005a101e78000a081093d00075c809009cf70300000c85c40800373015c3c81b8ba112c00720605380034726210004a08000b50227b480600804f49000ac4805466ca940028,
  0x800e9b015068803a6182f400180800d8b02244c803c08405bb0003e4800c08003010f7f74801e8e6e780006080c3cb0007bc8066080115f0015008026080037103837480340806a8d00221480f2080008b4abce8804e0800a8100192480300800eef0204f4803012fe3c0004329bec001a028c7000409b9a90003808dee0f0000208028080e6f30006f08084080275500ab18819e0801df505f73c801e080161b001350800844650000160800815007d0480445c1a04004c0229ec05107129bc026a0800025ce1fc0809c103938001ab05f34003c227b4c00360800e27050cb0800c080008b08000b323d0e9001e0801b3b002404801e0806d730047e0800c0a92e80024444e8000820841c27000054800e0800425003560802808018130343b0805c704b880028080027701432880180ce448008c080006d06db408018024350002a9b4f640004080016708001f3009e7d002008007ed0d04448048,
  0x34bb8002e08078e50002948008056cb4002e081928300153080360800ae500c48c81b8029f6c000403a8b4003c083fe8d00005480120817b9300177083500801619026e1081b4035b0801b8b826e801200800f670052e8801c1a0b80000c6a882800606b9e38001e02d0cc002c0322b4001e0b1188001e08bea35000074808408047fb0007cc8114255b5c001603234000020801aa7004d84801c0c38f40056176ed8002213a70c0020080298705df94804608000e5080028701bee900540800a8b015d20800208014e301fcfc800404b42c001a73a1e000e8080079f25455080241c2468004a080248504e0c4803a468fc0008a081357d000b9480320a5f6eb00000884440800089047540815cb4f428017408001f7080024104f6a10064080135d03cf78802008068b100f658805808016a902c628802a37a4cc000c97031400060723300014,
  0x80228707a0ac80920c8ed8004e0847cc001809b4f400162e7790001e08077a7000d8c801a080023303ca00803a0800419008e7481100801459007d148012080125f0606388048080013302eec8805a080017b188c9c80ee026028001408009a96d4000800c0800e7526103880045b4ee0001a080227f001cac801290900800227cda0c0020c5d6ac00420800f4f002a80800405b0f800b404f530000e0801147005614804615c19800201eab68001e0973ab9000014803008021e900089c804601a700000e0add44008a10aef0000408335350000a88014080082700412080900800185080028d074c810330060320045c0805507001a6881920afe2c0028130cd4006008002b3011f4c800e03d0e80064080007f08001c9071af1000679aba4000208000b32402c08082080a5fb0015cc8048cacfbc005008004550063dc80060ee6000016080260505f0dc800e,
  0xd3176c00743db9f401b607f640002497d1e8004c100014b04cc20804e081358900240c81c408956510000dc80dc3770940048085ad5b0000fc803e0800a7f84f8f88018080197908b198810008001cd08005810195d901ee55933c011e08051110229508012045f54000c080bb4f0019bc802606c058006c0c3910014808002830800925005f4100020800d3d0163dc8112082c94700013882a808060e90002c880362e802c0018080906d00a774803c051454000a081348d0002a08084080026b03913880262ba204001001b89400020634e8004e09bf79d00001c803424c69c00a20896d27000060800c0800923018228800e08005ab005fe480180800b1b34e3ac804608002f90b88908032107d4c007e0658f000d608024bb00a1ac84ecb3a0b403b4157944004a215ef000182187e000061c1384000408002f501ab2c800c08043a5005d8480205f7a340034,
  0x313b740142a948e0002ada6f1c0026705440002288afdc009e08065570005c0801602c334000e081b0590009288172098d09d00000c8126080538014c4e52100094080201d001548803201f96c002e423168037e3a1b5c000808069df004f9c8066080019104829080120803a51001f0480180748840082025758000608005990118148168080004f02dfb4812c080062b029cac80720800bf504638080143b2cb800060808af500251c80360800cc700872080b80800985015d50800208063d9000fdc80960346c0003c08409c3000578809a21af7400360800a13001698805c080667d00271081da55064c002208000712a47b880060800d2d00359480860a16e000f629f97400b2024ab0001a17aab402b60803761003c30814608006ad02b75c800604eab80004080083f07ed50803208bfac002e0813649000750815c06f2b800a2,
  0x8006c500e3308030080375d003a10805e12ec04002a080003d047ee080e00582e0037e080289705921c83d60258480068065828000a08021b50188c4800e08055630141c8800a08203b3000d448008083b6a700006480160800fa708cbf880060804e3700ccfc805442e9f4007a080004f08002b30406c10064080014b01edc880860c00dc00660271a0004604257c00a40fa22c004e08002bd043ff0800cb60a38009c080010f080015d031061003008014d5001600804c01b4c8002c4718900034082b12300034880721fc4f4001e01fcf8001808000470bf80884dc7b0920018c080006508001af04fc59010808004c1013b38803a08013eb02628c803610bf4800560e9b24002a0800b8d0110388016080047f0f2f0480320ac26800461121c4002402baac0078080755f001374801208001510580e0803e216a24002a0545900016a2f6b400ba08064390055508026,
  0x88d4a9000074800a01aa600062080311907ea0c800a08001f7080040700c5b900121e9984002a62e1d0004e53f91c00540801ba70252e4805408014a10e56bc811a0f1ef000b604e4dc00340a49f4003c080afab00026480244449cc007a0978b8000a080326f015d44801a081e0e90009a080105ceec0000e08009a30215e4806608007eb018628805279a51401500800061080010705487d00a4033274001e056c50001c080022dc2f178818882208800c4080010178024083660802327023cac80060803b03001758801e085838d000084805608001bb04088080360800ec31e2d4c804e0806c2b0003588228080059f0366b88028080085100bf588032840ba4003a100018503e100800c080157f0459d880682c2d08008e03780c00782a669c00c00c045c0134080044f0a9cf480040800dc700144c801208003590289c880c808002e3198aa8800c080089f004cd08030b761d00030,
  0x80068311220080060809319002874801808004e100d35c80780d57d40012225c90007203684c005a083efc3000048801a02b0fc001208011ab257cc08028c5e890002a080beb50007bc80144090ac00040800119032ebc8012080028d0892c880c6080010f1c52648270361b240042080034700b748800ebad6fc00c408185ef00012c800e0816b83000178804613e6b4002c2422cc00041b08ac01a6c383600006080071303f23c803408019db08f67c8032026b48002e76b66c009805c7c4003c54f254001808050c9000a84801035109c000c11a14404a60865b6d0001f0835a080d369000154801c25a00400540806b0f0036548050081d33b00019c8016a78c500024085aab70001688050b4f5c8000408002d7080042d00b101002c08006f70eef2880421c70a40028088a4270000fc80143dd37400040817c030003e4800606c2580032,
  0x801b7f00b7608086038b34011a0316a0003c0af5280156080154903614c81741bba7c021cbef9b40046071850006e2c5d3c00960800ed5001fa881ea0826b7f0005ac8024080568302f1fc8012098cf05000018803208008dd00acac801e08a9980004080085300822080120800d2b021bc48002593768001cdbe7000048080004738a6f0804215a5b400380800727ce9084812c30b2b401f00805aa300092480e02c1e0c00100802fd1012f84800c080011b0a48ec801425a54c000a0314d0003c01ccf800140802d1d02815080424f824400281a4954002c06471400c40a11b2900000c80e6080300d000950816002f2b0001e087e80900003c801e037488046a042af4000c0879ebf0000a480580801b5900fa8c804808019451d679c803e08073bd0006d081200800e9b00115082e208001390800199026cb5006603ae400010080cd150043208090,
  0x80123103250880127fb0cc000c080163300224480fe0ce33000820802da100066c807809b050b00000c800c7eb97c01a60c9b68001c0802eeb00924081b2075dcc008a040438002a08292c30000f4805a0804735003bc080360480ec0004081b09d000504803833362c000a70264800140801c190015a0800c080160f01b418801608001a30cfccc80080f9a9c00a084a044025808006b92ee5648090229bb40014081ca8d00031484ae031818002a08005777262dc8044080db6b0013ac8028083ffdd00020480020801aad0d97c8801c080543b004a70800c080121d0ff64880cea9cf54002a382628002acf7e7c001c080b5bb00b1b4801a08021c700185880340801391116160800e08005cf0053e4804c08004430781a480980812dd50010c4803008000fb080042704a7f5002a37260800120a9394008a08002cf256150805a084a113000314803408010510204cc806c20ce44007e,
  0x800f0b0011848034080d72700189c8002080012539c22082dc080e6ab000d88829a080df3d00445c84c80801d690ea784804c08002dd0b8ca4800c03a9ec0030080016f00bf7c800c08003d7207ef4800202814800880800a216985988012456684001a0ca6d000180806bef01f66080700800eed19cf808014080b0cb0005c880040fd950001a0804eb5009ed4802208098e3005bc88078080094f004188804e06830400b4081a9bf00188480060807063012978800e126e2c001e8c8a80000a26351400960b97c000f808006070025d08028080002b0800115143701005a0350ac0032080151100971880ca08005db086b5c809608007730d1928816a0801229001abc81c20800265018ef0808a0800d3f00ea5c807009606c00b0cb7ba400401a9cac00c208003350c7078837c080015d01d88080360bb8cc00b04073ec005408002690085e4803c0801afb0f2c5c800408068e1003e0480181e6444002a,
  0x8001cf0e7018802a62b8240020080377f003134802418e14c001ed51a60001e630e0c000c02ee4c00641861440012d783e0008002c7a0002a0802f810181b4801606ace00026081de6d00035c800a080a4690030c0804408037df007c18801608152f3002bd4801406e9ec002803ecc40032080015b0ce77080dc0800a6702992880b659521c011e02097000140af9c9f0000088016080034703b13c80b40800ed10013ec801e08002570317b882280800ffb00277884a64f334c001c0807d63005c94805a080008b14a0f080082018c0000c08ce125000028803c08009d902bcf080ac0800fb50103c88002ad565400280803dcf017d248054080169300ac14802403bff40044080b6b1001e1c80528dc8880018080101f0078a8800604ae7400623c08d8002a082172700007c80461104480036080004f10ceb48060080154100ec348038043fe40030,
  0xebf6800de080021d10adcc800808000f11cb94c800a0d01b8005c1205600018081205b002c508016080478900b964802608116ad0000f88160081731b001338801e08002810970a4800e08206030000e08018085e8610000b0801008007cd005f1080620805c33000a94803a03d518002011876801a4325970001c37dfe800180801ebb017d4880502e1a68005804975800141b2a5002563ae86405ea05a65000643918d8000608048a102270480140803c4f00044c801808066f500055c80060867099000028801630db240092db3e780028080305b011658801846be88005a0f168c006c0800bdd5972ac800c087fcc00380c287c002e08013d9000eb880262536ac000c08024fb0646fc805a01c1e000d80800bcb3de910840e08025190031648024086b7f700004485c20607f8000e9ffaac001008052a500213c801e0aa0d0000c,
  0x8037a900b12c806406f45c00ba08001cd0a282880080863a6d0000f88018080013902ad5880640800959194b208026086a417000064802a08002410800737008141016e0801843048f5c800a08002a100cab0802a08001cf2c61cc803207adc8003a02edf4001a037250033408035bd03fa688152080f763000284800601a728007008008590054d880de056424024008336bb000204806608018d1000a508014038518001230e3fc01064f4e0800721c019400a40802eeb001084804c0cd2b40060080004908000a7075bad002a080309100084080143ca148001204fcf400c0287f5c001c0847e1f00003c8026b65910003c07ddc8008201d0f400660801e8f036ee8800e08001cf014cb480240801021040b8c80ac083c9a70000cc806e083c481000070842027e53003e8080007f08002e704080100f208016db0046dc80040437f40012aca190001e080048b008f4c80120a7df0000c,
  0x33cfd00030080a7450005f0805e174084000608000b30800199297f49000c01c3b000080696e000e808015c10034b08008126380001204a5fc001808017ff0015c4801ca9c5cc000c284e2c00140808f83002dc4800a080394d0085e0801ead68d400200cb9587000004800608063f5000d48803a08001b700df74805415189c00300803a670286a48014080061101589c80a00792fc00441391e4003403753c028408000e508002510b75bd007e16b340001e0800c6d04cdec80b425231c019814d344059a08000e908003290828f9001c08161a1001e0080260800cb9002b24801e0803ad50199a880400802e5b0009188002081106b00016c800610c6d80058084cbe3000048801e08013ff000bdc80060800d0f485a90806c08012c1015498804208000e90172ec80060802c81001098801e080546b0043d4804e01e21001b008b9b001020800a99007cd4806e0800251048fb08052080038b0c309c8014,
  0x8001eb00b088802c08058a900200080ba176a1c00820800be90065e880240800cbb007ec0801e03dcbc0012360a200026bd838c004e0803275001d1880700806fbb00ade8802a08000b5cca17c803e09671800368f4ff4005a0802011006968805e0801edd0008c4800801cbec00480801a3f05958480b40802e97024944802a0800329444af0804c24628801ca08020c300a844802e080541901b258804408002ef01eb00800a0809991007d04804802d72c0218080076100355c84784c74b40024444d8c005a088a40000e0800aab16a2b4801e0803b2d00e288801e0801c8100b314801808400bb00005c8060080166d0011d4800ad28ad80012080065b01062c809801972c00360808ed30009b8800a0800b8d001e5480d808006d300519c80ba08013bb00de3081984cf380005602e7240006080014b03f908804e0bb1bf500000480a0080524b01218c81b20808333004c288226082723500017482c6,
  0x1d11a402c00803cbf00b16480720806a91000430800408006d3004908802475504000320a7f140024080de7d007c0c80460809c010085088056100002b52a2c4804828f6b400120800f7f0050c880660f653c001c10f46400024773a00010080024121b700800e0823c2d0001dc8048076a5402c4080585b0018dc82ce0800a853437d0801216f524002408261730001d4801203a6e0002408007e14eb868800203adcc018007bd6400463b75280038080357700048882a06f6308001c080e377002b20800c080dc49000318804202241c00021f6940001c81d908000606fccc000608002c550efb08014201d18002a0801723004f34800c080ac6100196c8036080494500d970808402f0a8009a107394007802f5a400361fb348005c3e40e0016608009070019ec848c080009502b26c809816d324006c08224bd000c64802e,
  0xbcfb4c003c08002b30401b4805e080043f004590801801fec0000e02be7c0012080ae4d00230080540916d190000388022b0e644005a08168ef0028e08006080982f00195c803602d88800a20801cf300e2a48084080cb71000534808a08000a308000c718d3c9008c54a3300370090330008cc13838007808006d9033a18804e08009f70380fc8046083137f0007e0802cc9edc8002ecf1dac002a0800755101d78806808003c70121a8826a08012970011d480060d9e0800520808ec7012e94804e08004fd42a3f8803c08153a7001710807e08776c9000024803c080fd0d000624800e08000df0195e0805a3c0854002e080d247002310802608025d9002b9c806450d924000c1aefd40074062a34001e01db000316080373f01901481e02efeb40002028a30009c0801bd9002408801008482050001c880a82b123800440809bcb00172080760803cb5001f5c80500813aad0014848070,
  0x802e9d002880800e37bde400d8ac366c01000c3ef403ec15a5ac01e40802bf900503480320497900010122bb0001a9154ac004203efa8004e0800d8502acf4801608092ad0002d080360800bcb0c5d0c804a08012b90057108028080028dcafd40800204a7a4001e0804c6100c58080460813c2500210c804808004cf46290c8050593794000c1f3a2c02160cf98000700800737b8b96080300800dd50027c080a2080263b000834800e08002692664e08012080013da33ae4800608000d30558d08024068e18002408bc08f0000a080540a90b800c4080368b01e4b081b0c65c700006ab962400ba080002908000894dc6d10012080042738fdfc802408007cd012b1c805608002d702de08803c36e780001e0aced404560403d801c2088304000a0800053152a0080367394c4013a08002090c95208042080481d00bc3c802a1af8d8007608001911316dc805c,
  0x801475027eb080040845a750000d880322fa8840024082b1c00300800f67003a2482d0080335f01988c802e0801d3f081960803e085fc8100006480040801a6b011e44806008002ab2ff814800e01a080000404c1880018080138119b828808c02a070004c08064150007c880925bde1c002e080903b0015188020b8b8c8006a08010030f930c80960626b800180311b8004408002d71c1920832a0264bc00d60800287016fe080ba1859ac01ac05dd1c029e62f898002a08730c014c080c99700117480120800d3d01367880540aa4a0002e0815eb300201c8044119f5c004008039a70372cc80023db6c8001c0800d795405408030034620001293e2ec0018139734005a4302a800020747dc001c0800773009e7c8150080069d61779c80ce0800e5702f560801e0800511006fd4803a151650002022c990003608208970000bc8082,
  0x165e6005080806f5300f21081e008008e10311d08024080042d460a88808c539bf0003401fc9801160805747000a24804c0802eeb001d94801a08002f50c5990800c08036070550d8806c0808eff003b608048080793f0029b0802e3ce8ec0032401ab0004612351c00200800f4f07f634809a080d37b0003f080120573240056081a0ff0001008016080004308000f19236dd002c080199700568c812608007db03427083b8d5084002940806871001e78800c153780004208037490007ec803c58f6a400aa0803cf7000610815a0800233008f64804208156bb000e8880c008628e70000d8803c080006d08000d3c5f401002612799c005a0801b9d01a90080306e00600010079c80000808005110c3350802a11ab6c00d6080210d00cff0800e0eb4a4002a080283f01780080540805c39001e988018080010f08001eb0a0f59002a080184900d75c8006a7b77804960805f95009a5c80f608001a52944b080803e9a100060,
  0x804a41018f188018080035900a9f88012333bdc003202206000120801f7b0008148010d9824c0008080063d031ea4804e080259d00c17080ca01b69c002a084eb63000138832408003cb1233c0800c08008150107e880980800d85020638807e081680d0001dc800408012472732f48006080a70f003dc88086019c540006080052700605080420801387000be480120802ba30150088094080202d00078081160800b7b004364802a0800565047e0084b4223db8009c0800be90050a0800ca7f298001a080085d001c5480220803c89000570805c08006ad039308809a081e649000594801a42005000e40801bc5014cc880de080085f00f394812aaef0a800b48dde900026b7c974008e0652f8003e05f774007c08039410019d4803202f4500016084e40100003c80120802089018a2080140495c80028080042705bea880480800aabc80028803608004552aa3bc80260800ab502e2e0807808018770067f08048,
  0x80079f0a140080440806b93002c68802ed3d69400300262ec0048080011b20be54800e08034a5005210800c031da80030345f380144038350008a0298c4004613425001bc08022750006a880c20800427b22d7c80780803b7b000c04807017b9d40120080035502154c80b60800b1566ef188022080f51700015c805608059db001108800a04086c000e729e9800f6ad1a24000408456b500005480ea08b234b000030800e0977e40006022b08011a03b02401f808168e30004f480a8080274d0159a481aa890360000a212cac0042d9e678006c087ab670000308006082418d000084801a060f70000411b3f80054043a4000f2839a5c0100080b9390008348014082ef030002e48040044e2c005427fa8c00c0080060700279c837402a5d401180585cc001a0805d95000640801ebc062400221f97400054,
  0x80af2700417081080801b3b040440800eaec2440024080e84b00023c80180800c0b3a706c80340800c410318b48024080038b08003f100a3d500860a688cd000010802e080006b03807c805c03376c04020806427003c98811808000bf6bf0b8803e0d5f5c000c080a837008eb4806c083243700071c801c0800373011b2c801853ce440026166a98029e22707c017c0802fe7015d4c800489a78c00186d665c0108080151f00186c803e0210b0000a08008ef041acc80300800469003b7c800808003fb086c2c8084080526d012e548006080017f08004070171590010080006119c6f8800e0803d03012d6c803415857400aa5800002a131dcc0365a342402e008001259e037c822a0800bcb49e880803a08005ad00abfc803008a3a2900003c80540800fef00ed0c8152080096b01e920810c080002f0800047059e990018028f38004e55cc8c003208012290393e880280800e870027488014084738f000220803aa6c3a400627ab7380034,
  0x8371650000bc80280803cf70308348030279c54000808baa9300006481c6081f46f000450805408099d7004db881a003d088028802768801de10584c002608005bf004130800a08029ab00213c80020800a85030cc88040071058004201f98c00320800f31001090801608009ef0a19ac801a0800281026d108010080551b002af08006080ec4d00585c8002080df550056008030049de000540859ce10002c88006081417d0000dc83523769c8000e0803be10005a481300802659002f3480020801391003188800a08001910a7a6c801816be7c001e3d1808001a097cfc007008286e100081c8026aed198002808012530128b8805c01f0a0007023f4000326038af4009a0800853474d80817a08001af080033d011c1d00084f3d3c0028026124000e095294700001080060a8d7c006c0a27f4000a080e42b000678800e0dd9fc001e08011a10173c082380800d2b0035708180,
  0x80016f00e3648138080134316542c80e6080062f334550822608030a300af8c8020080017f080033503431d001008012b9004fa480180800f310014c480260801a6902e2e880040814dc700090080740802e3706dcb880040803703058bf0800e0e8d740048d6c48c005210b54000262b5ebc00a80829b6300038c8004080002b08009d905406d00245c115c00241ac76c017c055cc4037e4a1d88002e23a2c400863db730014285c3d401c4080078d01d66c8028021ec40032d2d91000520800295007a7c80061656c000ae0366e4001806c75c011a08000978ebc00807a0802c2f0187dc80060800259007f008046cbd03c00180800ab50076148080083acc900008c807c09b76c900000c800e0f40d000660293ec01420804613001020804e0818daf0015cc803e0811d110000f8814aa67c540010052f8c01a6201098001840de88001c08000651e04e08002,
  0x800bcf010b94826e0831ce70000608002081763900121c8054080049343ce748034080ee73002184801e080002f08001e77b4cb10032071aac0016080844f000900804e080bd9d009204801208039a100bdc0806e086ed1300002c807001b0e400120800d21326a60800c021c78008001b4580024080c7d50031008022080336b000684805c080228500445c8054080189b0cfcac80ba090435900002880c00d48e800de08083210016b482c4a424440012172f00001860475000220ba00c0084080064708ddec806c0803e650593ac801859e89c006c08001df064e9c8014080626500134c81f60800b5d0315f080b668591c006a0800e17168a508018080448301722080140800745002858811e25434c00120800ffb00e418803617952c00c0109eb40032041ba80036080035f015a84807c08035bd00044480927d69c0012c08026f50f34e881d2080550d001b248168080026500b6ac80aa080009d08000e502f861009a,
  0x97dac1000010800c08005d521c458809c0800a31026de0816c0804db100112880860800f25003cd480040800427047b74802a08007c90103e080260ae47c002e080006b08003fd024df90038701848001227b4ac00dc08001151d73548012b7df6800020279c4002807512c001a0804adb000440800408002e7004f98809e08000c502400480040800a5705a80480f8080e61b001544804e20b95803364dc0d4033c08048f702272c800a08020ed0011d080a216ed140026080128f2d1720803408316990002b88080080015b1d4e0880a008006fb2f03288030a7116801e008002a529e998800c080002931a1008020080172702ce4080060a987c00167f816800080800bb700155880ac0a3020004e28b624003808173d500212c801ecf39f8001e080e5250007fc8022202c08000c793ec00018066750009c08001b15885b8806280e4ec028e080024b01bc5881669f494401b8,
  0x3e273c001208016db030cf8802409aee0003402c62800806c50c8018a082402f0000fc8134080098f0a139c801e080892300028080547df2b8000a0fc21c00560d4878001e0801a7b000d848064087837d0000b4806808091f1004a6c80ae0801597012a88802e08000b508001c12319cd0014080650b00211c804608057a9006e8880b408299cf000ab0802c08011d1077e58800c080125f042e00801e37abf4000c03c8ec0034719cf4000808005db1620a4814265b410002c0c4be8014206999c023a2bd2200032084348f00010480ac498a7400240800de700906c803e080078b0116208166081f36300036c81dcc65edc0010082ca370005dc80300a518c001a080f20f00587880060801dc500b914801e08006df102520801817839000060904827000014803c08d2d0300006482620805c0b0081d880fc0755700042074ab4000e08000610c493080300800a99a937b080c0,
  0x8002f92d8bfc80c03e257c000a9bc89801220802fa5001dd4800423844c00d208007d301f8188036044ed4001a033458001e0456ec002208006a10078d8802602cd4400460805d0b001fe0804e0800259080037700ba6d0078080e2bb0003e4800c0862a400180ac9f2100000c8036086aa050000608084080066564183880502ac628003a0801e0b003eac84d0084a99b00008c80fa080018d800f70801e080031301f46482300801c13088694800c03cc64003c081f9db0000a48082025a40006cd01448004e05b65c007413f84c003c081fa030000a4801c2d3bac00ec080022d007514802a15c688013ec331f4006022f3b4000a08032ed003d38805a0850f830001ec807435d25c00704737e4004408097330061e480fc083e7a300055c80a0450654006c2b27bc000c0800281005cdc812c38000037f14acc3d20807f79004fb0801e0800a810292d480a4,
  0x235ec003c4507ec021ca5d5b400e60817a010004f08006080015b06739c808201ec6000ce0800ce500a90c800a080028127a8f0803c080374f005e68800e0846ee30001b4800c08032e9039a94803408090df001fec802049bd24001e0800e8f0011e08004085667d0002288038019dc800a65be47400442b5be400ea0800161080016704af010250019b6003bc08013bb1ae258805a08005570212148058080a93100d4dc803608002c5a69ba8800c0800aed24c900804e089723500008480a2328fe00054080149f065ad88020080af5700548880dc28cf8000b40376680078080064d0066a880080801777007888800408003f1164f70804408003a97437b8800a06ec94000c6dd0ac001e1c33e00038080fde5000250805aa0804c004202e868002223394c006e08021730021c88156ac5e54017a53a008004208bb9c90000ac812a0800293006960823002818000d2,
  0x813c48007801c698007e16edec010408007270024a480a02bf41c00320cfad0000c08001330459288030b0646800280a5ca800c208005e70425ec801e0800b1b3d2ab883a00807e61000588800808003cb2272e880120801dd7000c7c8084081f657000334801c03f93c000608006ad01c518802408004454277a080302101800042bdf2c400b409748c900000c801436170c00c40800da300aa6481f2080004f08001cd11280100e0080883d0002c0801208007cd013a7480960d81d002100802719003670800a080040f03675c80242f4aec0008623f440048d60cdc01020474b0003025099001bc08004ff0819f880e20805a0d003ad48018126c0c001e501348005408028750056a0800606e1fc00120801c090018908014080079f01e458801604827c00180c368400680819edf0002b4802e081acfb0000c080a40800f7f007bc8820401fe700202,
  0x1b040008a080351d0128a48046080f4db00186081b00824fcb0000c0807808001610445b0800202758c002e080122b0564f08050026e300018052ae000129166540006080064701477080520802d0700b0f482d8081e03b000c34800408e14bd000054803e080aed10014f8805418b77000461aef7400b008435d900013480b208008710353a081a408000df5853488042080201b017fc480fc0ac38c0008080011520ff2480420800151bf339880120801997008e848048450acc006a080009d2646c0802c07b4880036080be270002b480e8088577500003c800c0807b5500b39480080800b2343ca9c802a0800c31001850811408023c900222880be08508c00b40805df10147b481d60802e030017f880d608008330041948012080015d00b478800e080050b05cd34801005d5ac0036028b0000389450700234080b249008a8881020800959ac6acc8058080002508000e388fc5d001e0801d7d1b6e58800e643f04000a,
  0x1981cc008413e82c0090080040f006b0c81a81f60d4015e3a411000042fdb580048d12c6800548e7490008608002f501f81c8042271cc0001008000fb04c2608006712a64003208f40f3000050800c080154900968880be0c090c012c08009c70063b481d60836f7d000158803a065e1400b4085a7f100003c801e09c180000808050770004d0802a080428500071c801209f967900000882f44bffd000600800125c039b0804e08068ef000f4c800a0800223023ca0803e2336ec00644e93b4015608040f701a4308192080074b002fc4801e080377f01aaf0807e08009fdb38a94802c01c10c007e0804b6d00fa0080280800fd3000ff0802a10aa6c003e0814129000160800401e79800b41f1bb000140805fd5008218802a6b4194006c080ff5b00040c807224e7c8001208daf9f0000148082080006b080013969a9b100780b81a0017408000ad024678817c,
  0x8001758c46e0800a08010fd001efc804a0518680082159c0c005c0802f5701c774802898dd14001e01ff500008082ba00396080071f677a1482be0800a971fbf68835408012c1014350801e080e3690002a480040807967000954801808012b9002dfc801e0800335011220808008006530daf208034086d20700010880120804bad00369c800c044d6c0024080006703af14805a0802af100f6008006080119b25842c80060802849000ca880a40800d0f2dbda0803a0800a617939bc806c0800a1f03d7348032614ef0000a0800e5d1acb74801e080141b0edc60804e0800d1f001b8480ae081d66b00019880260986169000014805a08004634bd1d8800a080003508000c504ac05009003954c003221bad0016c08002ef08004090070c9002a08039e5005154800258fae0003008011390e1280841801a190002c089588000c0d55e000cc0810cb7001fe880b8080127102ea28806c08000a30ae6008048138150003008000c70680108026,
  0x8008e168495880b8086ce80062bc7b14022c101394002a0800107023208800e080bc41000874805a081a4dd000158802213ac4c0078080033b004af4844c0800577002df480100800dd30014ac80544fa6ac002a02d870002c0801c090009c8803a0faf5c006008005e71c1964805c0801a2d0015048018080493d00638c808804e87c001204e348000c0800167aa1db080440805f63007298803c3b2f7000ac08028070059888008080624b001448802a081023700026c803408310a50000fc803808d734100001c80422db768009c0800d1f03908084ce08026f5006ff4841402ce54004c080017b080035500d675001e03fd6800020803805058114800a0f41d00008080201b0157c0802808000b5045150800c0802f75083f288006080059500555c805019ef8c000a310a28002a08174b500030c803611e908001206699c007a02f84000040801fff000f18804808055970016088044,
  0x8001f701c47c80440af064000c08038410033948012249398009a080138700c87c803602236800380802ce1009328801e080006702d1fc80060803e2f04b8c0802a0817ae5001b2c8052080013308002e302b3f900260214c401ae3b436001ec04f42802e8080970d001ed8803e043ef400ca0805d95000c1880320800d69002f54800608027c5003e38801605b0a4006242c8c800e80800f31002418826408004e100bcd08008080026901ac2080160800f950013a480140804c6100074c800c084aafd0000f4800a0808ebd001aa0800608002ef02b1c48014080049d0bcc14802aa0f1f8004277fe6c00a013e504000e07469801ba0801a03008544845c08024f50302648036080df370002a0800e2b83bc001e127c88002a388574005408035dd026164800403d494001a25a630000a080065b038c94802c09307c003c12197c0096080654d0059c08004080049d0049c88008,
  0x800da300110480240801a2f038664802408041ef003ffc801280896800b4080021d0080d080f22df8fc0120080191b0a11dc802219ba3801a00e2328001625eb1c000e0843e0007802f27000100815c0d0002d080180a2d2001580d3eb002520a9aa4008e08001010221d0826a83df3c007a0828835000718800a4cb6b4001408015cd0096ec801c3ba75c00840800305005484805608002ef01d380801670dafc003e080830b0039b880040801693053a908048080363701eb40814cb989d8005808001df01f06880360809a5700033c800e080623b0066b080483ab560005e080156701655480c60823e67000318805602e354001e0a4c30008408052ff000758805a08072770065cc80be08000e34ea728852809535800c2081150900104c802e0bcb38002c14f6f0002208004b1014ebc80e07083f400520801139004d28813ed6116c0078,
  0x8030370094348052080013d18fca8804e53acb400bc08007c300db5c80a00800409080060d0038950042020bb0015018bcd00432079a94005608005f35ed120803c09c298004828ab8800101176d8005c080064748a1c082fa0803b71001064806608061b50038808010080ecdd0001e080120830f79000204800208001f393000880400822315000ee88008024e48000c0801367016010804c27382800021b1114005808061c900e93480a80800aab01266c80fc08000df085df480780801fe103087c800801cfc4002808001c100f1bc801e0800337016830802408166af00013880d2080bbf90001bc810a86c1d000a83c45a00084022f8805b60801b37008f94803e07c31000040dff0800061ce234001e0800137317460801208028c10ce22c803ec7904000100808189008160804408005bf0046888096080325d00540480180807bd300d57c8058094197f00003c801408001af5256ac801c,
  0x80052916b8ac80260807507000be0800a0810895000564808a08005570af998800241a7e4002208004930800599005c11010a24011c00cc2b0acc01cc02b0ec008c080443f00089c803056470c003a08143fb001e0080540800a575d65b8822208005c975c7a4802007643c004e0876ab70000288096080285b0b6b34806c0820a650012a482620e217000320398fc00360800137080013903d521001c21d60800500801a4d010a688016080cce9001a4c807e01b36001e20807d590057bc80900430c4003c082f0ed0000d480580e7abc006c08008e12d9894808c0350fc02520803d1f021e008172a39bb400262a05b0001c1800007080003d3aea09001208b744b0000248018081342d000f6c80740806b5f000a048016036ab0000e0801d710db034803001a6fc006a08091990062a08158cac37000fc0818e63000b0880783d2cf800220395dc000c9f1a6400360a3c80001a,
  0x804243014c04802a025da000300806e9500024080200800281009380800c22911800284d4b88000c08036e902a90080063479ac00122a705000060f63e4005a080055d0150f080300802c59002070814c16d248000652a38c007207bb08042408e0e0003001a8800012080016f01098c80300800445035f048002080091d08cc088004120150006208007cf003e2c804221920800b445ddc0001608001af56d7a4805c08016d916b724802e08004cd003300806e0331b4001e6a4c780040080391d001b1880660800935020064809e081e199000760823a0802581096b6c8196080683b00234081c4080072700f75880340805b2b0007b080b408105d9000f18814c080133707921080b2040764007a080c8ed00017880420800209080061700a8ad001c0801feb001ca48006033ff0005008028bd059630809a080366103cd8c80ae080092f00198080260b683c00160887d21000048810e,
  0x80326f04f1d08008227120009408079d9005028800e0801807004804825208003c7bbd99880520800047404afc803204e6b000b80822a5d0000c0813259edf4006e92e00000b214972400680805dc7000c7c81180806731001bcc81dc0802fdd0060d4820404117400dc0801741000b1c808c12739c00720800259006fc8802a2560ac002a08308000460801d39012d8c8060b3df3c004808000670800071169735006c645c0c00209d8a640054081731b000214802208039bf0028e0818008037ab00072080de2a000c002603c5d8001c080058f29cca08120080763f0002a08006080015d08002090c53350032080089b009530806c51ef9800e40877d0022e2496d402460800095080010105c0a900e40318e0002a01c30400121b1f580082080629500408c8006080397d008328802c046480004001bc00003005bc20003008002ef0264c082000801f0d0042408166,
  0x80641500636c80847177d400cc1cd334003c71e94400060904b4900003080060818235001284802008010e705299c80162cd13800aa08001670aa9cc80120802203001e80800608110e30014bc800412bdcc004808141a300011480540801f7500087c80b4660b4c00780800509008d9c802002892400843f9b2c00280803bff00ad4c8030080062f05508c801e08017b30504d880121a0244007e03d9f800447a9c00001c0800025215688808a0821d6700009c80360811a5f0007688092080b43d00019c800ad7c370011c080016f0229b881548ce9b0010a0f492401420800e276f9078801808002510800761006bb9001e0801bf700f81c8056171380000a08018d103d7ac80c8082d86500017c805e0800c610cc2a080540c694800f60a317c01ca0800eb903d148804c0808f990004e0802008024cb078460801608001fd02b62c803e083dfdf000148804208000b320f0bc801e080fb1b0026488004,
  0x5f19c027c0413ac01268af798000e08017e9004a848022080046306df98808c08001cd0090a08120ba5c200028049890002c080f445002bd8802202d72c0068080005308003fb033a35001c36beec003e08010af0182f080121a0914000a08024fb000bb8804e0d220400200800d851154cc80ea0805399003e388046514d0400e005ccbc00481ecae400660396a000660b45740058021d4400c8080002b05f92c808802ed940096080078b3c1308831a720a3c010006182400e60832a890005f8829a08005770096a4800a08002a1070290806caa1f78003e085672b0000448010082a4cf0000b4809008007eb003b34801e0802f1102ab408012080159126cd3c80024cc468003a1b837c006e08188950000f8800c08004b1024890807c08004e1003288800608001fd00876c801a0800251050a28801e57056c001803502c015c0803b53000bb48460,
  0x18f67c00720881ce9000100802a024b6c015c02dd4c03e230ef1001561e0f9c001e76df280012026a240024a865340038a850e400240808a79001edc80a009057cd00003c802c337004003070b6ac004e080c7ff0016d08028ce9640003e02749c001e08242e700006880160abfa4b00000c80cc0802ab9004b0c80e008001eb1f400c833615e45800040561900006080e8db00243c805a1ca01000067ffb0c00120214e000140dae78004003d7b800960802f0900051c80f2303e68015019e5380118081567f0010688014028ff000340b9b0801f408cd58f000020800c0800d010ea728803c080025105183080461a61cc001a08030590027b0803a0805a7f016c8c8050080303b0075d480ac08016c3009bdc80840627240026080060d00893080404ecf90005408b04e900001881c20cf5dc0024,
  0x2f961000f808022e512a880811a082589d000134813002a7bc001806cef4004e5b84200020080025f3703a081ae0222fc01f40ca4a310000048058080099b05ccc480683ef2cc00062b75f0000408045ef0006d8800e24295c001008041bf01d2d48006080005308000b30a7941008408001af3132a88080080152b00881880dc080100300d200806e08013070074a481c20438a000d0080001d080006d3e2801002a089e86900003c801e0801d5d079d10803e2c8a14013c01bdec01400e9a94006008070270038ec805e0801597004f8080a414f4c800e205a57c007e181548001e031644003c17b02c00180803a6d002de48092080067f03b35080940c100800920800409821e94816008002a5093c2480c00801efd00906c8056080289f094c488066441c2c001803214c003a7cf24800500857989000088801ead1f2c0052080263b0bce6880240802d6103c000800e,
  0x8003770220cc8160080560f02e62c80c8129c1c00cc0970df100001c80280815c7300075c812c0801c13001ecc8068355cac001c0800095038c348002080610f001028801608d3a03000084801208001330134b88012081a73b0001a48062111a10004807e4a000fa08000bf01f11c802a0800259006af880aa0291d4000c0894ccf00001c80641fea2c005412198c014c047a2c05a03b7694001e082ab8d0002f8802257b22c007e08017ff0315d8806808034630080088180080166f0009e8803630ec6c0030be92a400040804603019ecc8030ca9f8c000877ed2c003c086d55500008c801c080016741b74c80420775e0000801a3f000be0851485000084803236f890006a08005571b63b4800c01e5640030084fccf0001ec800c0802a9d005ab4804e042b70004a080251300d2c48034081dbfd000d2c8024649e84006e0800409244cd0804e427bac02c2,
  0xe170400340803a27007a1c80cc08000a701ae2c8072080279d01e48080c0080002b097e0080320807dbf000f14804006c6cc015001bfe40054231f9c003808005811fd95c802a117c10007e080062306d3b4804808067c100283c800c080580300055c806008041f300590c800401d7e4000ca2b7cc002c59d614009c1af8b400600fea74065418a1b401ea083222d0003c080080800335481ff0807c9e58d8000208bf5400300329bc0052047910001e7ec2c40068297eb4005208013270078008018300990004ab422ac0052080022d2e0068800e0801b3109c7b4810c080152b011d548038080bd4100052c80040800c6d0877a4800608000592dba60806808080230002b0800a08001b11150a480440807a7d000ba4802266f4b0001e0d731c0012085b7ad00003080bc0801ac900f398837c68532001b8080153d01e790806092bab00036,
  0x807d59001bc0804e08003770113dc80aa0800c0b522f10805249fb54001402b56401a40800251008d5c821c042d3c01d408014bd01318c802208007450eb90880360800d3d0372fc801a3b9f38007e080020bbf5964801636aad000961ea74c00200801ce11802bc80040800e7507a8bc801e7f266000740adcd8003a0800301080048100ed55002a080024b00d590801804dc40002a0511bc009002c4cc0006035ac00048082e1ff00039082240801d4100e6c880f0080124705b5b88192091347100002c810c0dfd7c001801c8e4002608001f302b45080ee0245f4008a08001b100bbe080d8081577b00183080560f0d34013643f1e8004a2c7c8c001e080c433001c588022035e8c0006080283d009e58801a0801a6b055e74805e1db3c8006860f578009a0800a9f1d589c84161f64a8022011227800080800527003728800c0778700006,
  0xdaafc0044715984001808000e30800133087a9d003a08013ed02e518801e019f14000e0800233007070801057d41000de23edac01921eec10000625d0dc00a20819517001f20801408379cd0000e8801201b38c002a240d0000120800a3d005f3c803a883758002a0808b0d00030c800803d1d400183ab8fc04029c113004020860cef000074801208012cd0029c8805a080045d004d2c8016080299b007ab8806c3233d000421bce4c002a7129380098b89dc8008e082bd6b0000cc806818b134004c071de400320800b11001d00807e08065ff004eac80520814c8d0001208008080d597000cd0802808023590b4f0080aa05fa8c001e08003ad007990801608000c508000e30572dd00bc080189d06827c80e8080045500e7fc80ba0809cd700040880aa3c264401ce13a2b8000c084dadd000080801c080007f0304088036080895700072c8044080003d08000e91a4915000a,
  0xcd83c001876e87c00502ac9c401620800b930025d882b20cca7c008e6bfe3800600813b0b003408802a0380940032081bd510000d080e408000714ed1a8803a080019108001c108e7ad0048085a34002a080fc29001a10807a0807f87000c7c809c08015670beb7c802208005d5416c408012a167cc003c08002950d2edc80480800841030dbc803016bfcc002a087ea0008a26bbfc0030080036d08daa4800c0800277085b0c804228ca10002415c91800382694b8004006481800600802b6f007c3880900708180044111130000685385c00285344ec000c08000611e7c74800c080346300561c802408002c50433bc807841967c003808008e100c61483a83f802c02f8019974002a42c0a8001a0800115b2b34c80224a9a900096498474001208008f528866080300957c0000208001b701070c803a056208002a,
  0x1044d40042028cb8005a080214f08275c80be08002a5bb5a6880d80802e1901bb88841008000d3276a8880f6082518300006481f2d37fc800180806d730010d8800a0809271005c648008080427300067c800c1b6914000a0c3e28000c08001b14d8d4080061a5dc400c60806e7b0002b8804275a98c00ec01c0ac006403fad4006e1ea3e80070bdee68001a0800e1700185c800a080f209000180800e0c1e90d0000048058080074f0060548084080092b0c2db4806c5da584026608018d90b492880ee01d69401b803ccc40060082d7bb0000c480040804a8f00144c812808005f301423c8088080395b035394802c05ef0c007c080033720868c808cc0c9dc00a6080035f0c0720808c9713a80028080013700dc3880740800971004df0801810cd600036080065500ceec801c08052bb002094803c08105e9000b7c8090047f1c00bc079a1400160818f1100198080d2,
  0x802f5100063c805a08029110008d0801a01ca5c002807d5140020080047f11360c800a080d34b000648806c08054df0079e0801e08001b102bc8c826663fbf80046048e94020c199cdc01aa0800aab9610a0804e0801eef0199b48016052c0800b008000d308005d1029799002808008590026e880140364c00004080161b0687788018081540100013880141749a0008e080a6ff00099c806e080115f01bc8882620801ab1003b4c803011865c00420801efd00204080388b7810008e0fe5bc00fc08000e301cefc801a08000971b84888166082368700134481323e9cb80014328910001c0800b03023448813808004074a482880540825e010002a080aa08013670463cc800401a55c001a3ff4f00018522320003c0800af3004138801e080b11900424c8012080349700d138807808056890006688046cb460c0014628edc001208001d3053900804c08010e70018788096080202900147c8008,
  0x8000830f64e080060800bfb205d64800c0a10ac0024080b50f0002ac803e080a07500e0d8800a0806695020bd4804e1af058002008042d300039880640812bd10003c0801e080028103503480981e98fc00100855f450000548006080023b0120d880cc08005ad29ccd08002080042d041b7c8094027fe40002191360001c08002870110e880201dd78800ac08d54a90000308024133a88008c0e299000ca05ce2c0020081fe3d00022c803c1fde64000a081761d0003308066028ca4003008004e103cfe48182080aceb0010a0819208c841300001481ea06e11800322364dc001e0800269020fa881200801c4500209880280ee5d8002a0800c6d02934c80c2080357b000c20804608001250d055480b008018b3095aec81986fd3dc0150216d04000a238cb0000e083111b0002b4808e5f4df800306371b8004808027170008e880488c8c38000c08000ad080017f044a01001e,
  0x8002f95858e8806e09982400780800409171af4800ac0cf18002410000170ccc00800608001a300b7fc806608023c9011e98803003b08800320576d4000a02193000a89a9b0000200805a950134c080482146d0001608005bf2ca3cc802482e27c003008071f5001b24800c18179401920800029080022d11712100060800859d9d96480cc08002ab36726c800617af3000680820d59000260803008001fd00dfc0801ea2e20c00520800b2906f42082000385a0008a51811c031210f288025c080078b132e10801a26b58c005a4968e8003408016a9000d20801208084610001ec800c080992900102c803c04365c00a2080094d086148802a01ebdc001444842c002e08004cd0130b08002081f69100029c804c043adc002a01bc60007201cfbc000609c810003e03595c0096080015b4469c882fa48e12c04860ce3a80034,
  0x80159b0578c4809829a9bc007202858800060800e1d001c24801801a12c0016080017f03e760808608044530034b4801c0806817002f04800c080037718b0c48074c6ac640030080f47f00211c80820800b8d0014b8803c39a380006024d44000244d203800bc080290309eb0082be0827df9000ba480d2222860035a3cbcec002408032ad00b50c8010081bb8300119480d20801807044ca0800e080041b067ff4802208008530c9fc0805401cf3800780914f7100001880260800a4904d83c8154080149910a6948018080046300612c805444a7d40038085b03d000094800408001c94f0aac8014a62974000c4edaa400781527dc014a295ae000480f8870003a0801b25000924800cc0f39c002a01d49000140a4ee43000008801c083b5a5000390818c0800125022b1880d408001c1015e50805a08004fdd400bc8534080037300725c8060047d4400220800be900a3508024,
  0x802db300b040800e467f54021c0ccf14005408003df05702c815405fd240104081643f000124800a0800089c47a008036a8c24c004e080025f00d72880841351b0032c063118007e027e84005e080279b0b5f20801e0800a6f044424801a042950001e0800de7010504804606682800362ae364010e0800acf00732081d6a8d214004c0fad34000c08077b90014948020b5fa0c00360804fbb00e7e8800c08001f761fd008036670e740006080092500fe38803c08004cf0034d0800ad6313400a208022b70011b880381a0b480006670d44005a04c0a8007c044370011c144568004608003df04691480de3ea090003c08002f504081881be0804a3904476480b417de8c0298094c4400d80802c35044034803e0800c6113c988801c080003508000e35b04a1002004d5600070080026922f80080082a73f0006c0811f2d0020a8817e,
  0x1cb68002e080c7070001ec80241078d4003c5a2e8c0036487e00001a0808ce900958c819817d7cc007e0800ef901f960807e68b40c00060849ccf0000c8800a22653c00c20800a997d9900802e03620400ea8b7a30013a080024b0fb7c48088083e7e900044481440801a7b001cec801e56d7f800ec080a5df006bf081a8081e71f0004e0812e06ee9c007635dd68005008061390006888004166710001a0804ce70003bc800613373000760801bd7003f6c809e08020fb0447288106099cc3100000c8096091a29500003080320800f073bddfc82881ce9040118080177b04a7cc81f40805b790066bc8012023420000607918400186fb3740004b2ef24009608009711e46b0800c07f9f8000608002ab7d63c480cc0802c69007df4804a4b03a000d61cec3c003808001e70189c4804208004630cb540801008004fd02f76080a808042730021908048,
  0x84b3c0028080063d005844803eaba180000431cbd80014bd13f000360803419015a9c803425c68c00320805fe300912880c0080018d39cc08801e32fc24001e03e9600016bece0c0006081b3ad00052880300d1d1803420800c5f0015b48038080285b001aec801008001851bb94c805004643c003c08018c70080ec805a08046d5000c3880f06de298003a08e6089000024802008077410100848042080031d1f94b0804e080ef4d0006bc80180a180c0030080ec1b000e248090080092500250480a80234dc00a609d0c8007a1ec634009608f7bcb000028805e08010c900d1dc8012078e58009637ea5c00269c9230004e9e94dc0078080078b013f7c8096080efe1003038801008000d3014658809c080001708001a537d521010e05fd84026608183f50004a880d008006cd0063188060080007112619881d00487280232219b4c001a080013908001a302fda1000c,
  0x812b57000a448006080034703cdc8800c042f9000142456f80004080076100cae0801223675400060878d8b00003080180841ac50004808032082cc0b00011c8076d59210005c0807ba9000c88800a0802c2f04e83482c63948080330080040900a5f8800405967000080800251013f608052080048103d8cc8084080474d0044dc808a0e6b20001e04e15c0014aad55400160800d4f00fc90801808001bb2a85e0803c082d47b0001c880380df55800880802fed0216d880480554b8004408000b5080022d15adb100580801ad70593a0808c0c5d6800060803a5100163c805e080007f03a2c0804249608c002c080028d07a53c81ba2136300120032bb002d008038710021308276149244000c4ba3d4000e081c549001370801c0805bd500ba78804808003df070ba8809c08009233aa070800232cf0c00100800f430ad4cc80aa0800dc70029088036080048b07553c804e08089b30032f08012,
  0x800449104448801408108950018a0807c08001eb009378809c08007bb013590805608003e500b39c8046080002908007c909a3f900ae085f87b00027c8384083941f000084811c08653400163b30d00030082b4150005d080680e64800030080014b5d7be0801e080040901005480824e89a0005a0800829008124804a0bdfe8000a080079f2dda7c80da04d090001e01b9ec004608595cd0000488030080114500115880083f62d8005a06b95c00162e18c8003c704f40017c02e1f80030080055d00a5688034238980001202cd84000208006bb009f8880160e2fbc00201cf87400d8a3721c001808010f10a2e748126081dad7000440854c080103903ed0881aa080025944276c803401ebc4000c08069c10005048038026fd40046080064d00f7088030080f86f000648800e3215e400b4718fc4001c080095500a5b4805401a79c0006080009d1e2328802a,
  0x821d5b0001b480a012500402cc08015250ea94c802808083dd005cf483120834f13000078805408008cb0332d0801e080155f215ae4807e080014b2380988008081af8f000ab880a05f7318000e0800ad90587cc806608000530978208006080010f03c85c800c08493850000c48012227a6800de0802f4b0008bc800c0a2e8400ae06963800160b949c0012080c277001188801a01d8cc00280dc65c00306259ec003801b8240282575080034808cfb41000050822e0811317000c7c80ac0800b5d0095c4800e08dfad70000208004127038004812fa98002c0a6e10005a319c9c006c085b1ef0000a480c0082aa6f0008b480060800151d75bb8800a080028d01712480488c30c4001e20a768000609c03c004208049ab0042d8803c30663000720804db3001ee4800e53b270005808002dd0a1b80804a1cfbdc001c3662c40140080460900d7548016,
  0x1d3a6000027b7e9400240800dc937e8e48046084481f000438808023504800100805c4b000558804e68a59400560801ec70ced20806a08017d500141c801a1849a8005a080e4530001f4807838d074010808004a300730c80240809eb3000244800a42ac98005a0cf9cc002a080092b06a8c08002080040900406c802e153060076a0437cc000cd797f400840800c0715d5f4808e08049e10003308014082bdb10000b88010089d72f000078806802ee980010020aa8001808008bf0acc98803c18ac50005a081186d000da480540804bb500105c8146795328000a91962c00380800dab00e1648012bc6e6000366d505c008a0281e000400840b1f0000608026084867100007c804802b36c00060df40800220801633293b2c803208467270001d0801c0331380042080de6d007b9c800e0701a8006601a4ec002e080021d02ffd08026,
  0x44365000220806d99000504803208018fd00ea28801e02f054000606184000c60c6289f0000048058080079d06804c8012080011b080015d04d461000c08000891214e8808462f4c0005a0cd13400b00a25a4034e08004430553f0828e080c4f1001ec480460800065039018801a3f4934001006ac5c001809fe4c003c08985c005a02a58800ec075760017a06a00c000a080303b03cd088006040dac00780800c73075b7c80307a9e5c005c08019330079648022080010101188080480800065080058107b7510090b87eb0001e0891d7700002480380873d4008a022c30005e08005ad01bdec80448525b400e408002ef28647480465ba328000c0800191042720807a08050e3002444820e125f1000e0047170020e08000351feb1c839e0bf3a80010080020b00d458800c49e900003c0800d1304f4b8802a0e6a54007e08002bd05de58800c,
  0x8274730007b0801203e55c006e08005b32e02d08034357f1800260802bf30007cc804208222830000688034100002b2ab4308048080033500fc0080380801c4f00ebd08772080011b08ac5480e008015c50100dc801e08052450021508054051938000a2e203c00301f3f7400b60238280012081635b000244803a0230100002081c1750002bc802a0803653002258801e092c3c005808010a500abcc800c080095500a7348008080e2d300193c80760800241574a28805acb51f4007227e2e000800827aa90004608084ccd2c8000ca5878000300866200070255fc00090099ba0009008016f7004200802408003d10058c8802422305000a8249060011423b72803b608293b700021480669039400034080042d2fde288020080092b80ae68805a2cf824004e01bf28001ea2a61c001c083636b00012c806c0f3114030e23b3600018,
  0x8373fc005608009430ab310807cb867e800083f6b18000c02ea30000408003552748a8805c2f891000301c9270019e08199190000c4822603a668000c0808495004770800e05c6bc002408bc46b0000a4810c080074f03729c8132099450003208017270017cc80840800a9900229c8310080244d00291c80681aaa84001e08001994f449880240819ce5000c70801ccf59580048268038006208008bd00293c8060080093513a48c802e080201d08d0488012076b3c000c11c19c007e0809d550011d080260800209021614809c080062f00b4a4804608064a30235e0805008010c900418080d203e28403940800bb700648c80540b6afc006ed37210005e67f0140048080103f00189c80140448cc00121cdac80010080021d1ce2588036da0a24003e01ff900066026f9c004c06eea40006d70160006c08805270000a8800c,
  0x8185e1000114817a08001332b9dd080aa0801e2505a5cc814a0810a8f0000e88024080009708000ad023e014022087c87d00006c803e0801c4500d9c0801008006555b00e0801e080007108ec7480328aae8000a20274540028080059510062c801208002ab00e80880443142c0001e080b0ed0006bc80040440c4005c414464002894f2e4006208004690bedf0803c080337f000d188138080091d023368836a093c90900000c80cc080062300582c802054f58c00365972b001240806731000ca8803064a1d8004216e21c007e06871803c8043168000409fb10000208008a50028fc80060801a93001220803c0802d9d006ec8801208038e104813c8054080092b009be480460ff390001208001df7f911c8020080012508001b1033a1d0066021aa0001822a03000dc03f4680180161d48043a0800cf7001424804c0800d1303b664803c0801079006edc805404746c0038080033d511d3c8040,
  0x1d7418011e0800c2f001d7c8036080022301b390800c0800293080043f011c59000808000e508002830222e900340289e0000e08009490148cc803c080042504d27c806603b9c00012363b2c002a58d3d8004e080048b0055848010080ed1f0009848054086ed2b0000548098080114714bb9480b48bb7e400040804dcf0002f480060c9798008610d11c000602a9e0013004554001a0b2de00002208015bb01716c800e048460005a0801cc900f13480421c0d980018080078b28e928803c218e40004c23215800543fd380016a080015b09e624810e2143f0016208010030011b48006080003d7880c0800a0803419061d64802608003d1008e60802a080df4b00026c808e0ae57000020801ddb0aa91480d608007cf046740809608005811c13dc80543013140012080222504d6e880480803707001a28801222923c00623893300286080172302fcac80d8490c8c01f8,
  0x66ce4c009c20441400621b8110016c08015910170b8804eade9a4000e0800c2508696080120802ba90842bc800c0807577001cb4801e01a038004268f59c00364773080028049428002478b5e000a8080667d000570801a2c506c002408096d300850c80640b1f6c012e06ee70024a0808dad00057c821c53376c0390302fdc00960807db7009ee8802008096c100ccf8801c136e60000e08000430394ac8082080229f008f40800e388ae4004c0805c470007d4800e0800aed007570804206266c0030080178d01e634800c554f8c002405cecc004608011ef013560803008007bb00234080324968c4006a12de480434080017500ad2080120865f870001348004083f6f50000cc806c03017400d285504800500801025006b0880161bd9bc002608017bf05d3e080121114fc0088080006d08003b9031dad0102080131902863882a8,
  0x812f8f001b0080c60800cf70013448008b7082c00160a03f80012a83edc008c08000830800191023b550036047f3002d4053ec800d43ba4c001860ad32c01a241ab1000560801127453a54808208000c1080014b0183c1004429f708001e074804001c08000ad0233ac807a080fe930001108058080016f0178e0803608001eb00c7d480620583d0004608006b9007a64801e080113900c40880260800ed100206c80361093100064021dc8000808029bf0b813881ba038bec028a0800977c6c650808203a7940012080041906c28880920803feb00056c80060dd2d8003c0cbb4000a6080019930f80480262502e800220822fe5000414804e0800a57033a688018099ba5d000018802608016e5000e4480240438ac01600801727001914820a2c6b50006608005e7025074804a080e521003af0809608005036c39c48006080205f092a28805408013ff000e50802808391b7000060829a,
  0x800223011b98800e23d46400460805afb01a820810e08300050000fc80260803d1b0008088034080040f014a30806c080c8b70003a8800c0800ed1013860804a08025d9004a1480604c4084001801fdd400040800949032a54804e0d46e8001212a73400420800c2f002f708012304e0c001eab3750002a02751c002403bd6c003c08000fb04d36480c60805f33001830802408082bd00d218802c023b700010082179f00015080120816ba100081c808a0217c8001808062d7012a08802c080009d080031d020c9100de08bc5400ae0800b8d001e98850402059000b8080565d02ab40823008007eb0036a0804808f030004e6f8b7c008e08165890000a880901473a800241aa6f0001a4b9fc4003a080007f0400f8803815f4a8003c08057a101dae0802e11d7bc004e06949800020802b9900251c8034019cd4008a0c47e8003c9552900018,
  0x80009d700f1c801cd8b52c001403bb54009aaf441800080f6158004008000f1062508803c08fcc25000030804e020e44012cdc1afc005650c3b0016208003c723be1c80340a93f5700000c80a408065fb00109c825005418c00440c635a300000480240801d7d0d135c8028121dc4000e1daa00000608092f30003dc800a7e6960007204094400604bc5ac007e08001150ee5c081880293f000600802cb7005db080c41000029aae4b8824c04a4f0009c095d78001408000650367d0802204d76c00087e011c000a2d27d8004803721800244fa7f00006080b9ef003fcc8044034b2c00a611f6d0015e08d1fc0006082100d000b388054277be0001845f35000120c443c02a6081ea63000340836608050fb00638c80040801e6d111bf48060080a5df001e8480a4089c2d50000f48030235dfc00be,
  0x80de5b000e04801408002ef00eecc80241c1f74023a1d8ee000360800ffb00176c80460f1f08000e0888a3300007c80700800a670ef66480800905cf500002c811208000b30e1378802a0e5aac000e203638000408002b33e51108006081b4cd00036c80420800199d65000805403dd5800e624553400a608001370b9ac080e008005f3040b80804608002f900bc4c82de0801a7b012ab880c60eb85c02c817f0c4002614bbd0005435bfa8005a080047fb5da948010080003d139a34803208023f91224108028413ca0002a2972f4004e0f2df0000e0b542c002208005ab15b790803c166e7800f0080c4c90032e8802a51f2340032d41340003c7666280016048bc40188048e3c0018408c2c000475c78c00300800b7b18a344802601fdc8001eb5a164028e01ef1000640817455000768822e08000e31ce4a48050,
  0x24f50002e5530d4007a256e40004804b2f0004609b06af00000c80a86e4d5c004808f2a4006c0800515010ddc8038080021d554e1c801608015d705bd1080800806f610042b0800a8ce98c003801b674002837bd2c01d00cc004009a08004fd0beff8815c100002f063ab080de08045530108b4839e0800305080035901ae49004c08050290044a0803209c6640012080848b0154d8800a07f7f4007410495c00842e04b4001c10f35c001e0811659003ea0802008528ef0000a080700800407004bc0809c0810dcb003b58806808036e30103588010081e0a90001c88084080022d02355080080800241bff00080660a2b8400c008000fb08004b103158d010208368ab00019082f20803a6d008b14802404da6c000e080a757003628800408012bf006660800c0802f45000d988012080726700b7e480480c5364005c193a3c024608003cb078a7081a40d2838002208009714ff6d48060,
  0x808fb70013e0800c080019908002c504e7c9008008084f7000aa88028080006d2b678880320826ccb000824807c080002506f624800808035b70005b480220802c41000588805001f2b8010815ee180042080d8f500185c807e080018500ad9880ae0806b87000374848c079afc02520800c2f3a33408030080de590006e0804008000170ae1e0801a2e12c40072080043f009de8800a080073703cfcc801808000c10156cc802a08056230004b08030080504500d710802a08004e10122dc804e020220002c080026559ddb8801c3ed4b000120809ded0089f4800c08000592129c480540245940036b7ff0000ae080a76500180c80bc1ff69400be17b290006c0815967000288800c0802593001a4080020d957c001c08078590003fc808608078d30019d8811e08180a3000a14809e03eb0001ce037eec028c080094f151c8c800c2216c400600803929049a34801e08000591ecfa8801e05af3c00c83ea4f400ae,
  0x8ce50018807e22004c875221000240800a7b036d5880120867ec00520805261010680800e080023b5b86a4808842e49c001e0800053080011b0e8b49002a08040670005c480020809ef900de4080060946a710000148012080098917dbb080462eeb4c002a02b2f000260800d1f001f0c800a05f0d00018d9f0e0006602cd2400f608002bd006108812204bcbc014e02e7280062506ee4000a02d5d0025a069d04000a08c60770000188092080578900ba2c81b602c6f8007c06576001c2080862f00cce4800808011ef00931c800c08dcf4003a5a564000c23353140022199968000e0231ac00240800e6b05c0748016080040700aa28808a55ba74046e335f28001a506164002827cfe400f208007370160d0802201ead400860202c000360824dcf00013c8042027d90004c12cb5800cc,
  0x1115600006b8af240012080386f001c9080e20800059064b24807e971850018008042b5001d70851ece2964009407064400060cbb80002c0838e80016080169f14b58480420800bcb39e47880080213f801740805873024b80806608052eb0002d480e80809733002cac803c2531dc001a0866c9100002880120368cc000c0800259b9e7cc80d008360770002348068080205f0065748006080062b0d948080ca08028c100308480de08002692bdf108030080009508000df0af9b100c80870673000140854ab47d7c0006080001f895da080c21db6e4000408000b508001013e71ed00ea080094d0051c080300b27a000021d585c00460801d3907a1f0801a05dcc4001008011c5007614800609b91000500800761038090802a04e13c01320b60d800160805b19002db4803208003a10602488016080009503c3b4808a0ef17800840800107018540807a080a4c500a34c809c08092ad00042480b2,
  0x21588003c3d1ac00006611c7c002c68d2bc0010067e9c002c04a04401981f4e9c00780803091000d84846002100c002008017e9001aec81de03dd8801e20db2240012023d20002808003e500af50802c080793f00b948801815d438005e043bb4002408015bb0846b48036bb56d8000c2882400042080033500792c80120800bf5001db8802a08003fdbb3f8c802c063044009408051d300476480d20803703000420801a0e3dbc000a01bd9800200804b3b001798805e30bba402f608005a7005dd080420802ce300112480be01bc9001b886d20000ca45caa400f808037df002f5c80060801763000d30807e0800b9b01223c80b2080289f003bd08086080625100830c80580802635002904802c3b529400280802db5089f4c80440800cf100e4148024080654b008fec80223da418000604b18c001a085025b000388803c,
  0x8001a304f170800609ff95b00000c800e0801de1004f58802e080132700bdb480086db04400420802ce10010a880d24682a400de080ea11004c1880460800b1529403c81940d680401d2081d00f000780826447f9e800421025f400c299d2b000ca15348c001a08023090014c8801caf2450007423bfe8007818312800100800053458f5880140801e3d0009b080dc080064103784880c008168c10009488008080006d6ad218801c0821d4900009080360800bc399b6ac8098042974006008001b70800209020c75002aa1a8e000122168e400c601f2b0039a3e8cbc044c0a6aa400be080136713873880b6082d6a700011c800c313bf40024080ef6b0003ac80161000239076cb0800c0af4b8006e0815f6b0009ac800a09106bf000018801a49a494001e08038470194d880ac08000fb0883208048044f1000181e76e00018b0007000120800071080045502466d002a,
  0x90b42100001c802a8035e80012a45474001009fc53b00000c804208006530054f080260c87021000004801008002a51632cc81940265240024c91a5c00160834165000348813e0806ac90020dc80fe06edd0001e080e16d000d04802a0477a0001002094000440812dd5000ce88066080017f0290a48252080056500347880ee0828caf00089480560973c000b80805e130003f080b6080cc23000284800601f5b8001c05d960006e080c09100304c807c0800649002fac80c60f99c0005a2aa6d400a40825d3f0001c4802e080085d793e48805a081e313000dd480de080468d0005e880801f0a68004e0fd274000602ac7004c00801085002df080980809ce300a76080be09af14100000c8026080048b41a93880540825b37000f7080780dea40000a080286103a89c800808001d315bdc4801c26235c000e080191b250c58832a05095c005401de6c00b8080219504eef48006,
  0x8003a906f1fc80301df59c001c080c4bb000804802c6159340046080308503fe70801e0df2e40048080010701497c800e0801d7b00bde8801608007edad22e4800808002c500955c8046366cc000843db288002008028670450f88010081c17b00085880c00800d8506ce588144080a04f0020108212096aef100001c810208001f31799d8807e8326b4005a09e253900000880220800c7300782480840800fe9001104800e080040f2d35508022080ff4d001aac807808cf94002408000f1010bcc802c0c7a1a900000480b21307b8003604911c005a0a8eb8002624766c00120206480052020de4008a080015100cd508230089990100005080f065bb7001120812ec500188480d2080626500d9c8817a062a5402d215f0d0001808039ef064ac08052080bf71002f9480300802c87000f54803e08198e9000140801252cc4c0024063c74009a08002411261e080324dc8fc0018,
  0x369fc001e080d32100069081ee481e7c00ae080187d007208844479d29000640811bf1000168804868e7b80006083c41b0001bc80cc19203c02cc3f3f5c0018081228f001e1c80240800eed0bbb2c807e1c30d800221281fc0068160f4c00100802d1f00305480060800d2d01e198801a09e96c0046082b6e1000168802c0803d2d01ff10802e0805f350034bc80128d3f30003c083bc0b00010880240802e9300e7f0804e1a3cdc008a025260007208218b10002048072280b48003e08000530a155480160c83d0001e0800c110028bc8026052378004601c8cc0012a64ef8004208036d107383c80ba080003b06018080783c8070000e08002a109115c805a080247d000f4081c2080115925efc4812c6d3ccc01ea4bf390005a080122918f5ac80123daef8000c0804eb300cea0803808016970ba9508018064d800114027a880336,
  0xab050001802d4a0000a08052ff0007d4803244c828001c92abd0001808007550498c080120802e7f002ed4802002c75c009401ec9c000808027b300d0ac803c08013450011bc803a0ebea8002a50616c0002080129702d220804608048550006b48006085b0cf000228801e06ff3c0020080096b0039bc803408001a502f6f4800cc99d8c002c080cf55000134800408160090001ec8030148aac0054080068306f8dc80120801a930039c08006080443f002154803608018d90020e880d408001a301f0a081fc08031b100067880120805123015d74803c60e94c00a209fbf1300001882a03117480270029ef8015e080608501cf3c8028a8755400060803ebf042930804e0802c5700bebc800c080565f00471c802408002510534e4805002b174001802d92c0072d260a0001808023b104c190801208002dd0a2c74800a053e0800e6061a44003c7d6fa40064,
  0x6bd58005a08003c700b1748024080305501e6f480840800bfb051d648024103d84002a080321704adf88094944a900048080000708001cfb6b9814012080022d00d4c480920805c5100099880104008a800480800f470083e8806c0294f000262e946c005e080b173000588802a22df7c00240800d8b010284803e2ba510020a296104008a080017505bf5881ea08007cf01088481e60801f7b0011b882c0080094d0235b88034080058f02ad20800e0802a8901f3f4802e760fc80024084148b0001e080140800295011468802261c08c004a080155f2f1fa0800406a3c8000c08018d100390080081d00900024abedf8000628d60c0120080564b009bfc804c0805aa101c2cc802409fd74001e08012b30069c0801804af70005001b950002a03541c001208197290000f8800c080d45f001ea0800c0800f5908ab48801c080137b009ab084a60805f270020bc846266b08000d8,
  0x80046300ff7c8022080d4330081a8800608082cf0055bc80480bfb44000e08087bb000d308114081177f00011880040d6e60004e03738c005a080018501c170801a08254c004054f0b4005039802404e40801181397104814408042290016a4809808002690634fc8160baa884001202c62800180c25f800140eb580008808004b1020df0801e080078b00576c802c053114001c08007bb98082c800c0db684001a080006708000a34a1c5900dc037320000e08034ff024574801008000890e76e48062080008b0acde0804228dd74001208142bb00026880121513640072081cd230000b08018281bc000100800b1101152081fa08f620300001480400804c610014ac85d60801d9f00828080060800c5b9bf52c804415166c00120805e07005578804608002cf04aed4800e4f316000280800b4777b8f08060ca2150002008007c9101e3080a6288e640048080c64000e,
  0x8007c9b170cc805e0800a935d0180803208001b703275c800c06235400be082a70f000438800e0801e3d06bb548040549294006608002a5021660803e08005572b685c806c82bb44003c02a8b400040806f2f00053480120800a8bbf32c880c601e1a4003c08010510014dc80180504cc0006052e180044080031301916081182515b00128081320001c915af800ec0804a87005cb0800a3449f4000c0802c090178a480a27dd0600008529bd00142b6d96c0030289d9400f00ad5d400fc44b85400e408000a7066954816821b5ec01ce08011ab0103208044080243d00b888800c0230c0000c038738004c082af190000f08008260900007e064124009001a9d4000662cb780154080df0005608000b308000fb015a55014401d494008a08002ab02b6b880d0063768000e01d89c001203f808007e,
  0x526a401580d0f7c0214068b14000208040f900581880160db0840086230fe002bcd5ab4801821576f40024b7576400341d72640002426890000609e2b40016073128001e080876b00cc0c80420801ec701dc58800e17e48c00460800fa10024f080081520c000a209ba4c003008012b50c0bfc80820251e8006c082763b00084080180800313620a3080960a9dc400381af1c401f60502f802b4024e6000880809ca300045080cc049c380276d2687c002a080078b01fa8880380802b55017458802a4f9b04001608a5a070000188024032280004e08002238dd7348014080039701bc94803608023f300ec308058ac1ca000aa08026cb0157ac801c095e4350000248060040fd40014153d9c0024a84b5c00363654f800220804f49038f4c82deba86a8046808050290005c88036,
  0x8001af00e624801c08010b100a14c804408520f10000648034199d0400200ef69c000a029e8000260800d1f004ec4803a08000110800071239c41003e080a00d00452c802a08004c12239308024087bdb1000028808e01bd5c008c12a79c00e838b9d401be080011b080026501371901601182d8038008014b7000ce880360809739000b3c802e512820000c080023900f618802c08051e30197908004021528006e0801d35038104800601f4c00042080236b0028dc800408000a3040e3c801405a9d4005e08108c10002708038080729b0006a08028080150b003ff08008080008b03dc0080be080183b053e2c803e0671180040080d3b10004088078c38aa8003e08022db00fd8482e60802479020cd0805c0ad078011208001fd151be480020801b37002350808e1c78ec001408022e5000a948064080044300498c809c080038b044c348066033360000e04a1ec002401a2340084080b8f700340c8160,
  0x95ed4003c0800d3f009b64802c0800ae7024bec80060801ad7000a78804803d3b800c40802bf30412b080240804d1b015b28801e181cec017608003df004ee080060802e2d001fc480540800833c75cd4802208815cf00004880b00353c802ac082eb6d0000d0809605854c02a001b70400122eed60001c0800e572f6c28802c51c650002811dd80001a0800e95018fc4803c2d0a3c003a08083d5010b60805a406fec0002080088301ddf8801c0cfc90004a082f1310007348006021c700016080605f006b94803608039790013688024080c5db0078f0802a082c6ab00048c803c080122b070bb480200fbda4008a1133b0004e7c5e5c03e80803ba7030bc4801816854c0068080258d01aac4804008188c50000cc801e08003df026988800c080163d0030f0819eda61e4037e0800e9b001968808c08062db0082c0806a080026b4cd88c800e080206300241080240a5a8750000088006,
  0x1de5400280cb43c0014080257304024c814a365300001e04256c003c081699900285480160aabe0006c080078d02e458804208146290000cc801a080010775779080dc08182c500016880da08545ff0000d4803401b60c003608000a308005e7039c310008080008908954085be080a5c100029c8006070ef800160689ac0018178cbc0012033a08008408b170001e9dd1b40006082ae05000078806e1b218c001c01e39c0056080264b009b98821ccb7d9001e605198c005e08014990effe880060321cc002a0802c9306cc48801e0800e1700564c801e080e9030001b08002080280300061c80b4083df510000ec80280839c7300024c803079f9ec004408001c918cc3480400800af30e796c8006083639b0001e080500800b932dc44080fa25353c01f27813980018532ae8006e313c0c006c01e17c00644e3b9400e40804513001a1c8138,
  0x8006f74ec90080600800ddb2ddd40802c0801139075998832a083c8b70005d480105fd53400200812fd700278c801c080249b00416480120809f6d0001f8801e0801541128fac800e08002cf090580801021f5a000fe090761d00002c824408090e90015e48044096fef1000014805e1598b8001a081a173001e648228080028d2387cc81920802947000710807c08005cf004698800c08015490436208090080023b0162c08068974a100010081876f000150806c0833d390004688012080014b55d4e4805a62d36000624c3b9400400835e870000548074026adc0028080015b01f8b4801a25f390003c53a8d8031008058d30011e8825a099c1bf000014801602cc58000c037b60000602aef400480ba24c001408002a1022d2c801204ddc8010804de58039408001b71494c0800203bc8c001608000ef08001611a3191000603bf4c000e0ebd78008202ddbc0006080015d2c1bb88026,
  0x100001134335c80c8a3cf64000402a2f4003c02ba7c003829a0a4000a0800a31297a2080360800745144b04801a05dd400064080032b01d62880720808be10055a4808c080116900bd1c8082080003d0f0a088362080760300033484501dd58c0022100dd00036647ed400148ef85c0012040768000a080094d0052448002080121d2c93808028080128f0419d0802605260c001c08007270760bc80140a9274002e776d78000e35ba44000c080ba7f009434800a2c556000120801bef0083948072080adc3001098800c0453c000420803a03003714800e08002390070a0865a080ba610001cc8066062ba0001cc01bd80012025fd4005c240b6c0004082c8c3000264804408f311b000044802ecca7a000240c56880042080109d2960948012081af65000bd0800c080660700bec880200800b3f004508801e7dc12c003a1e00780054,
  0x801aad001308801428948000040896d97000048800208010c9070f94801c0802e3300066c800c086d87300003c801e1eddb8003eac54e4000ad73388003804ad38003408000490eda80807804d490018e025d0c03ba083418700010082dc080109d022658800ab59fd4001e2647c8001203a4f4001e0801df51508288020027a48000a029e2c00740531ec000a1748280008040d1800c00800b518f8a18801ca08d8000240806c7d00c9488036080062f066444801a0802cb70057b8802808002ef03ddb880240800fb505a000805a080010f04c6bc80320800f0b00ac588016080009714252481704c417c00760849dfb00009080b60fdd5400a8080ded100011c80be0803f5f0004c8805a0801655072b4c804808347030000b481160c081800220a47fc00500fc7dc00760804307013d58805c085c7b900004080b4284fa80078080011b011888803a,
  0x8002a50182ac800e08001c909f4908028729b40002c7823080028080034723a1c8802408009ad0025b0800c08206030000788054715590007e0806ccb013ac4808a08002230d69808060080001f110c40808008003c7bc9540800c08002dd080063d006689001e03f86c012a70ada801b81a3488011e0807a5900e184837e0800d136fefd0802002a89000100800a570b48708018080bff30037e080fe0811527000f7c80480801a03035df480761a1f480048080071301588880660800bfb04f65c8026080eacb006040801850fed000c60800b6f0019ac804808017a5000b0c800a08005cf2884e08008080016f014ef0808a176164008e08002831264e0804e01a0f4003608029ab003e2880680fcb6800d603408c011033117406724772a8006c0802e790005c080a8081bab1000550801608005db01c7c480aa043810001c53860800189e632800ba080179503c4ec800c08000d308ffc4802a,
  0x4d47b001a0a33c30000a051a5c021204d2180190080358d0119e88102046a4c016803d47c0008283e940046057fa80026076294001e080019108002510333a100520866d7900003c80120be6f800900800b9b0058f8801a08153c002402c65c003a205d58007e3dfe8400200fffdc001873826c00a008000290a566c801a0d7258001223441c010808021e500b63c81f2080118100ff5081c2cf040403060800b5d059c0080640801d6300262880080b688800a60803b2d0087fc8090080006b33ee448048327324007863510c004e088930300012080a8080a6e70004b08008080def50001c080040c5748007a08b915f00001c80220800b990084008006080563f014c4c800e08031f7020ee8801e01da9400100806871001b5480aa631be800421f912c000450b134004e1839000012081714300021c8018,
  0x800e3b003008836408085db0019b081a40805a1700f798801a022f7c000a03012000180b00700012ab840c00200c48163000004802a080b4c7001be8800a05fc0400440805f090021c4805230334800743ea8f0000c080e25b005b588030294cf8009a6ed9840026084d0fb000038803c063aa000a20375a4003c25b01c00e22707e000501093c0004663feac0062080065b04a750803c0801e2b010ef880360a17a4006424843c011008050ef005d2c812a080002f0a035080a8090600010805ba70004a35953400be03e22001a60801139000d0c803c08006850247ac8048082d19700031c81322e4c68004222c8f4005a080033747a110801008000b50397b0803c08024b50007f880080536c8007c14d6f0000c086028f0000a8803608105f5002874806e0804177000c50800608052b1006134804208b43670000a08238,
  0x5fa9a8005c0801241004d00801008028ed0d656080321124d4008408001af0a64cc800a080283101b060803e0f0d94005a08052bb0203b0805e402b6400c0387c3c000e08002390e3488803a3274140038098bcc000c08000b30763cc804802c5ac002408008e10068cc808408019db0e8e0480e80802659011eec800608000672f0d60857008214ff0003c081c408001f702ee888058080467b00133880080464f8006608027d1044d7c80960800d2d002800805a081edd50005b48028080002b080022d1464b5001898dc0c00080cc9a2900000480787e5d140046224f4000601a8c8000242b9db8006ed96e8c007c080047f1d9a3c80a45e087c00c61be63000544cb568007236655400be02338801382f3b6800120b3a5400180805aa90006e4802a101550000e1354e400a608024d7006e58806e313c1c00a0094379700000c819a,
  0x8009ef002a34807c033984001403c10c00ee08002870348f080860805a11000acc80fa614eb0008679de7c002208017bf00c660800c080dd35002bf880140809881003da080420800c5b1791d48052082e1db0007388020af1678001c01dac001ce0801979000cfc804e42eb38019a0803fad0008bc812408041b7001c8c824e0410300058217bc0003208091f1009e44801e15a0a00138033a1000cc0881e29000038809c24aa6000cc0a62b800a20800239268d9c800a1dd030000c080047f067f08801e08000b5080028702c46d006c0816c67002ea4803e08024dd0018f880580d0368003009b4a8004a080035b006b9c803a08010a3000e10806847152000c60809bc500dba4800c0d342c00400803457018f3c801830dbcc0048080574d0045cc802458355404e613b94801020531cc001402d484004608008dd04c4d0802a13746c0012,
  0x80060d00846c80180802acd00135c801808008dd005f34803c28325400021f04f0005201ae2c00a8080040702f79c815684cc3000d80803aa500f84081e083c40001082a8c70028801fc20000211b6e40030080155f043f6c804e08008332979e0802835763001da03141c004408016f7004114801e080035f00539880340805f3b0023d0802a09bc04004a0804813001598800c02acb0003624c7840040036f840042080398b00d140800e4f7a14001e080096b0c59c8801e05bc6c00541bfdcc017a080118d004970800c080424303998881a213e00c000e0c7d68000a096b1c700002480aa07ea10009c01b6e8027a080484700c96c8068083d4b700004480100800fef01149c801808005fb2dd89c80202e043c02f8080049d42e94c816a098f200010080032902c340801e0800c61007d4c80141ecfac001e086be610000e0805a,
  0x1bfd3800b4080004905bb608060080021d0eca608006080509f02457c807ab01aa000063d89bc0084045d940046026700004e1771ec000c080538f03555c8050021cdc0124080748d00096c81460809fc10001d8800c048bc0005a080055d1122f4806c0801693013904817e08009e30174a880082800007250f28800a043674003c6808ec00420801e8f0fd128802602c87c0006198a40003603ca54063c0801d7d11d5ec804013d0640024082611100090c800c0403bc00122a8bc8007e01cb0c001408c655d00003480060800e1d005b18807808003c7944198804e080020b00c8ec804210000135c0fd880e4119110008a794bf4007c0956a1300000c80249301d4004e0731a0001e0802c6901428c801a0816ba10000b080600801d9903c2308216080f2bd001484801c325bfc0002080036d59cae88004080017b0800259019bc100020805d650046648028,
  0x8025ab0954f481e601adb001420800ab507bd5c80120988c800120800595004e6c802a080609d022dd0806201bd7c00a6080089f01632080540806811000318809c080ed11000540800608001e714af3c805402400c0284205b7c028c17e29c007a32d578004e0804b7700049c806408000950864848044147f1400180b8ba4001055fdf4002c086713b000074826e5e39080006086179f00003c80780dcdac0086052f000006276f14002a6ac420004202e7bc00040738b4001201b7b0001208009253e92a4801e0826b75000ab080189f156000f20eaa9400280cda34001408010f102a73c801c01ed14008024f4dc00705de9ac055a1f6108002408021c1071bd08006080478300c0f48030096c64003a4dd4b0000c0802969074bc88020051148014a04655c01ea080363100fab08144,
  0x3616c008801e3fc00c8080fc790001f483fa138e880294080015b033690800c20497800180800b1b4196b880122ce92c003c080371b00474c801a081f85f0007b880240a2b91d00001080240800745885298805a0450c4001c0800329004824805612f4f0008a080023304fc6c800a0955c8003c0805701002790803817c6600040020d60006c2bdfb8011604f1740252080041913db2880f60816ec50002ec82460819c3700050083242002a8004c0758a0000c0800c25007ed88002080078b004c4c801008004b100a6a4800c3e59d4005a07f72800129df7c400622f7cd0002208056ff00dc5c805c080279d0928ac800a202b600026041624000a080215f000e4080120801b910029f4802055f69c00161ed710019e0800283080031d015775005a0801e9506b7c0800c0225d8000e020744001008002a1008f34803613b1800032,
  0x9bd484014808009c78e6d64807e0800c0700c2a0813a080487900f284809425874400083387dc0016046758002a059f1c004203baf0000e442d3c00ba071e60003c080481d020db8816808a183100006880f64583a40028b941d40072080006109970880560801231095734815a0801e3d00c9188014080044f0c8ff080940800acf003b2881b0182bf8017a08074410009548188080153d00a24481480825f1f000d2c803c08007452082fc803e608420006408001b700c82880020800b5d00298c808208016b50b601080508f34d0000c3ca718007608002dd00c9b4806c4185fc00a8080096b00c98480240802629003c54802caca10400480800a970ebab4801e0804f85001a1880480831ec10005688096156b14007e162c2000ba,
]

theorem S0 : RSFrame.seg 52065096000000 52065096997850 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000045550000411454011510015510000051451501545451410550100455414511451454551450514510100451444054140411411011414410515551450111541115454554111501515451455554555555550511555455554555555555555455455555555551515555515555555554451555415555555550455555555515555555554555555551555555545555555555515555555551555555555555555555554555554555554555555555455555515555555555555555455555555515555555555555555555555555455554555555555555555554555555555551555555555555555555555555551555555555555555555555555554555455555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065095991808 0x0 D0 7588 = true := by decide +kernel

theorem F : RSFrame.finOK 52065096000000 52065097000000 52065096997850 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000045550000411454011510015510000051451501545451410550100455414511451454551450514510100451444054140411411011414410515551450111541115454554111501515451455554555555550511555455554555555555555455455555555551515555515555555554451555415555555550455555555515555555554555555551555555545555555555515555555551555555555555555555554555554555554555555555455555515555555555555555455555555515555555555555555555555555455554555555555555555554555555555551555555555555555555555555551555555555555555555555555554555455555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065096 * 1000000 ≤ n → n < 52065097 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065096000000 52065095991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065096 <= b) (hhi : b < 52065097) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065096 52065097 RSData.cov b hb hlo hhi
