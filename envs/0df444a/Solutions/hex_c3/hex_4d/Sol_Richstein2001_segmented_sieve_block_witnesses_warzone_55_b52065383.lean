-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065383
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:01:57.243057+00:00
-- url     : https://prove2.me/submissions/8472c836-6e50-44a7-b74b-240918dfcae6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065383. Every even n in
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
  0x801931002124801a0ce79800289933d8001208002410123b4802c08001cf1f5a9480344a3e1400bcbe04d4001c5b4ba40002080188f1e2b60801203c9c4001636f81000301c51b0001e08065e302405480b62833e8005a0805c2f0008ec80de080060d005b88803a64da9c00600800c89001494806e023c78008807246803200815d690001d882b60800859618ffc814c05e7a400583ca4f40050954eec00040802c2307850480502c8bdc005874aa2c004e244350006008010034cbe70801413c2b8004008048a10009a880240800139015d808018080007f53b590800c0800e710886088026120a7c007e2146300012481e2c007641bc20001408000530741f880a00806c8f0018d880140800305149fb0800a07fecc005cc8d36400420807f8d00110080163469bc004e03dd58002aba6fe41636,
  0x121424000a080aca9007a7080380805cd1001a00801808052eb000a70800c15416800c6035d7400360522400030080003b03e4e0809a2b0014015e080bf7b007870841e08187570004d480020800851266fb0830603872c001e0a32717000008800a080399b00fef4805a0800047084420801a080032b00edbc81182369640062a84cb80042031594001835d79c0010ad250c0012100006bd680008050176360008408016f701b4288094080215f0f5c10800808281150000a0809a0a9eceb00000c8032080009d08000b309a739001c1af910001208819a300003c803008042b50076ec8042398dd8004a0707e4005a08000f1080025f0c4d01003c080af8007e327fa4004065a9e400060801ec5119100807408063b30006b8804e0cc950b00000485fed9938002ba08001255a440c800408003ad05a174801a080006105f9b080120811f7500022c8016322f80001e062fac0144,
  0x80036d097c5c80441e395c003451ce94006e022b50000c080b951002d88803c08001cf03004080280801e8f00c93080840803067005f88807e091f68700003c80540a26cc00ae369288032019a33802fa08004cf0a247c82582bdc84008a086c31100007080180801fe1039c40801008002f508006fd00a0e100140c60c8000a080008908006df01f1c500360803fe90487f8803208953750000ac80120868d0003408052c9000d08802408000fb080075500f6c1000608001e7146cc48024080421f00d05c8054057ffc0036028e1800060808717004b0c801813bccc006008a4a400240e955c002a3a89c000140805bfd001d98803c2b6760005808019ed0818d080780800dd5003480828406b4f8011e0a2b34036008013870047ac80126bcef800f60803517000ad48048080024b1e506480660805a11009930803208c62fb00001c8070080018da19904801a0879115000028800c08002591ab480807e,
  0x800527008958802c080050b002c90802e0801003001af480320800043080010118eed100180b890000462b529400080218b403360838e9d0000e880220a41cc0086081fe6100008880a20803ff100352480f002b8ac013e0800f6b0500a884680800097080010d1f51a9003a08003cb009f54801408261eb00019480340800f0b16dc1c8036082dbcb000678801e11442c000e08398b30005b08004025e78004208002ef6ce52c804208004637de3e0801408044a50046488018080238f0008d88016080ab890043bc802a04c4e80014066ce000608468600010080445300e28080060808e2500e934804e08485f900028880249e3eb000600800eef00a7d08108100055700c84084a00bdf80018008006850546808010032220000608001673be4ac804208002a108005b300f4b1007808009ef0041a0800e0800071034dcc822006df8c00060805ed900850880b006a748007208000fb057af48012086ccd10000b080280803dcf0011408012,
  0x61c00000c080170901a798804608004d5003e94803c080760f002cc4806e36e04800340800043100004f06a7a1002006352000465e31640018080183b01e2048002080011b01b760804608004a3434d9c828e0832b67000198822a05098c014a0295f0001808004a900856080760375b400f0080a469000a8c81e8082582900014c81b0080699700071c801e08000470761d8808a01e434000408000b37b55ec80420f2da800020802fdd00346c8016080a8fd00c0d8803e0801b410f1bdc8040030834002008029110ce234802801d2a4003c6395340036046ff80056080205f0e3ddc80b20804c930069d881fa07bea401a2080ee67003ba08012080002b0d2474803208008f96561e88012064c4c005e0895b7b0000d880a208007eb40b69c81e607ba98037e087116700009c801e758bb0000e0801d75010f2480720801b47076bd08070093991f000030800e08a58c000a0f47a0000c,
  0x1fc6b4001e080014b00bd688018080156b0f3a2880100804db30004688054086b42b0000c0801e63d3ec003e01a108010808002bd012d28813c080c7fd002580824e0e007400520801d7117b8c080420596f4000e080025f01c7e080100a3c80003215464c00180806c5500603480d00800c731827fc80b4080042700f3fc800c0802beb093ccc8038080090500d87480283dacf4000205354800900224080022080fa210044c4802c91499c0024080033b1c7dec80060801877001e58803a0800a1f0016a48044080230301ed84800408018c702031c803c0800dd5041a24801408030d100307c81da0779e001f847909005b00805aa301a1908068080011901c880806c052b9800400800233013b48804a083c6e9000074800a080045d006a80806608019db00369c801412055c002808005951386fc8026080180700239080040801e7102b30880260800053080015102e2ad40120800ef9002e288034112bf00008,
  0x803581006808806a08001cd008f3480c80eb12c01740829afd00064c81660805d1900e2e080084e54b000a00803e410010b08020187bd00186ab1f6c01b60810421004748804208fc08900001c8010080554f00dc148020081824d000124800a08010fd0134a0806049d6a00006080003508002511fa8150086330e18009a0813af30000fc807e0bbe48001e08011d702265c80b4051d8c020a080016f0139208086080062300d61c81eaa5ab00006808f47000220836e7b000774807ea0ecf000320806a7500a39480361bffa0005813fdd0009e0813c990001b4835808083e900a38c805a08145070001b0800e0838dcb0001e48006037a3800301d501800121020d4003408001fd21d764800c0c3024001408014b70026b48094b82b4c0014080067974cfcc80a2080018d064cd88010096438008a080003b08003c703ebbd01620805a5b002130817aba372c023a36aa88004a,
  0x28d1b0003c8139b8001626b764003008006fb003264809614c3a005d0080017508ea408308080034700a9d0809408036d1002688801e097517b00000c80060806f53016ec08002080007f071fd480480368cc000a08098c30002e8803c0812c49000a20805608d1ced000044805a10a74000100805f350004e0803208072d70005a480402374ec00142aa72c0036080621d00a40880d00801a3f02faa8802c0814791001b7080060808a230114a481ec08016ed027d048058168f3c00c81ed8040166080055d0cb1c081220801343043004817e080006d32730080900a2a2000082588f000520895d4016e70adf000903e03100008212660001e9611740070080f42b00237c8044083097d0004dc8076025170005c0800829056d688024080055100919080c408005f3045cd8801e094b14d00000c804a0800b5704d018802205d4d401200805a1f000c6c80540785f400aa,
  0xdac3c00160801367015fa880082a7268000a92c46c00020804e19001910805208148f3002fac800802b31c002a6d00e80136359424000e083ec75000100805eaa877c00080801b7f144fec80640800a9300bd2480720801d870312d8803008074a700484881c43774a0003a4e275401461ed2e004f0036e4000300800ce30d4ee08012609e94005408017e900a2b4801230b970008c0800fa31eb978800a0803c8500164480aa03a250000a066d8c0002141bc8000c4c60c000280807897001530803808008dd027b00806416cd58000e08028d5029804803a19a538007a164f2400120803bff0018d080640800cbb0030788008214828004e34becc003426bc2c00080250fc00340800175047b448014052f940082080403f0004b0800e080358d007414802446eca400040871a8f00005480c208001fd0707208048,
  0x84670001c0801541002748801a0369f4005408436d500014c80a60800053038850806c4a692800500800595c47be881ce080048b009ea4836cb319740022080071f00d1a080060e3e2c001e0803e1d0024188068080138703569880dc0e2f50001a080010702b714800a081da05000258801e498fcc006e08038a700e6f080f408016c3056c28801e0f92ac000608051b90003c08012080010f01c134804a0836a4f00012880940800b3f027060805a08002bd00cf6c8062080ba53000da88034080041b041a00800e07bdc4002805a624002c432cec000402e9bc003208e11d9000010801c08005db158e9880ae0563f400320bdaa8004608075b500036c821211bc48071821dab80008026c980054080153d00214080100800757a3a820804a01a45c004c70275c009c08018b307bb948014084a77f0003dc800615e2a800780805efd003cc8804008000b36ca9c8801a,
  0x5112b0011808001eb00a32081a40800c6104d3288396d222a40024080ba07000d74806e72f1e80012223cac000c08001af00ef6c80460801567000fc08026080187d1ab46c804819880c002208002090130e080480800b1505325080320803a2701214c80040a2f54001a0839b5d000050801e080060708008330032b5008a0800a99002c20807208019c70041548174019cc4027c0cc52400a80800f4d001f2480100815799000cb4804e08013ed02ae70805008128bf0000d0811e057a2c000cd76a54000e080265300fa408046084692b00024c80380801af3001784805e0887859000108800e080049d004f6c801e75727002040808da7000f088130098808013808000df0263b8804e62db6401e20198e8000a08140650035ac80260800c8300204880280473e800480829561000168812e74e01c0232025fc80024080003d0591f0800808024a10010a080ea081c06f00019c802e0e1ab00020,
  0xc6a5a0049008001a53c18c081f401cc8800240800d0301e8b080a015a5f0008c0801a2f0062c880a224b954003c0800e17021d04800a08002e307ce488020080013900d2988028052d88005c350120005a1f222400120a5ce4f000008803408006830611a080441fe008001c38f5e0001808007510823508006197c4c0012080e8190002408018082b3d5000450807e0800125118b9c80c22ca77000dc023688006c080046301e78083a2080010f0dde14824e42c5200136c49a6400361cc908001208001df11aa1480b0080b90300013c800608149b1000728803a2eb93c00240803b1b02fd84802cc7a41c004608069e5000858801a0db1240060080404301c49c801001b954014cbbf154001e080855d001990800636521c00a22f9fe002140814ee5000228803e0e023c001e71b280002203e70c005a13d658005c,
  0x80377500185c8028080cec900015c800c2716a400a4074d1402c4080c10100796c82fe01eb7000600800e750131d0805610002ab027b14821608001011afea880ae080635f000a34804004e9fc003e1218e001980800923164b9080108a15900066080037104796480140804bbb001964801c3dba5c001e08008a501b258800e081246900065c802834089c00081cf3f4002801c8540036aa403000420800dff4666bc801e187ef000ae085dba50002ac80240801e070508d480cc0803a6d0063cc82fc33b2b401aa047fc8001c04c2f000d80c1c80000c080163d01579880cc11ee9000e6ba0844003003cd94002415b23c00100806fb50011ac80300802a890a4e448204080510d002064800e080015d08005a700bd0900428b7174006402c07c008408011c3016e5480140803be1053f5c803c080074f0135748040080062b006dd4800e080177b042a488024,
  0x8005e75f5cc8801a13558c000a1553a0001208013f905fea480c6080052917df90806e07763c006408002810137f4813446b13c005e041e68023c17c2f0012c1bbfa8009c058160001c08008051a5098801e0871b6100009c80a20817e5b002418805408003351380c080443d22f8001608c785500006c80c208003df016c188070080262900d9f8800cb64b700038080732b002960800a0801e0b00405c803c2422ec007e0940d4100001880360816d5900024c800e02171000b4079f4800d2049e3400a20807b9b017e4080d69619a4007e0837559000048845c08003a13bc9a08230080046936e20080120800859871cc480163da8b0002a6db1bc001405f7ec00c6be14280094080040905fe8080140801f39000a18802e0802bbd0006b4801a2e0b58000c15c3d0007801cf400028080247f07d2b08008372da000160f258c0038,
  0x81be3500046880066aead4003caf4e2c00d40800f4f3b98cc8124080125301c11c80c8020a2c001c03267c00b608bf2a3000020805866c6f000625198ec009a08aed81000048801e080018d02f43c802006ca64004008010c92c16b4802a26e96800cc08002e708003770060f1008a0a1a45f00000c8060084fda700005480d81d16e400bc08f80db00002c802e0801ac90160c8805c08002bd4d7100817e06867c003e161dc803420801d23000c5c8144022d8c001e08053950004c080520266f400180800c2f00171c800205b1f800640800841005fa0803c080006508001a309625900a40376a000901f8bc0009a08036530011dc804408001c90150f4800a080107b019050803c08001cf02e6f8802c090220004e080019117eaec80760800ef9021a9880b44409d002d208096e5000c7c80660800f1700374080a80819f1500013080527d2524001e08aa567000030804228431c0012,
  0x6dbfc002c03f7cc001e56512000400800137095ca0806c0807bc700b748802c080442300089080d8019dc00046080010d0395948014080060dbea08c82466aa30001c20801ddb04aaa4802e3acb6005b80ea5700092176554001e037ab00060071870000404b828003608026350a499480060800de50277b08024071418004408011390246408010081ba510004e0800c0805045003b88801e0800443070a1c80360800eb1005220800e3790b400401b58a40026082f9650007a8805208deb8d000024809e080f2b10022d88046080356f0074f4802a025ab8004e05148c01a608002ef38323082bc5443f8005c08009ef02b72083c008013eb0594e080c41157880014081a3f500019080220c03540038080a7ab001aa4803a08000a35548c88002080152902579c809a053fd000180227a000381eceb0004c0800d010029b8802c08018c7155a80801c,
  0x2fbe6401fe09ab9ab000010801880cf800010083aa2d0002a0801208023510136448042066d380006081049900054c804e08159e300237080ec0802e1f0021b884b601e8cc0018080050b2f767c8016080187f0022b080963fe364001807e294002408e195300003c8062454bb8008402c600007608022e100441c803c198e04003c0853839000174805a1ee850005c081ee93000a78800a0845ed50000b4800c29ae94002a0800a7f011f28802608005cb00d67c8034080a3db0075fc813a08019c7000e30800c033bf800523961a400060814a35000288800202b0ac00840bb6cc023208002a100b8688686080cd250049c4801c09cc5400140307ac003c080001f08d58c800a0233a0009e22110400120824cfb000f80801071e56000140800d690019e88006080476f000514800c28c334001045daf4001e0803263052b78802a3dc41c0018,
  0x12fb40001a080254b001c1c8010080059900426c804a089bee1000088804c080079d00b6408060080004309600080a808000c51950308126181e6c0014089464003a0840a800320800b9b0187f4805adb87b000a010455000da08b78c007e08066d100034083425895ac01001d96dc02a804573c003a08000ad08000bf16e8b900483195d8002c05d85000c0080047f02a53080280800c91399cc0801e0802b9700099c803208001bb1cdae0801c08358f10002888110023cf8001c400b90000e0802ce9000e44801208001c101405080280800059619e00800c0801ab9000d08807e08004fd038a6c805a053148001e42d20c000e080771d018d60811801b0f0027e080052f4eea1c823e099078001a0808461000b2c8012080010f01b320804208041f3004244810e08000b508002ab018041006002f080000a0801597000c6c801e0800047080006504f83100140803419001798807008007b5013e78803e,
  0x82d563000078803008000e5016db8800208021b5014cbc801608024fb000c788020029b1800180806521000508812608000f10b2934827625fbe001a208a61db00003c805c080085f01763c80120842821000500803c08c57800040801fa5000d80809208205ab0000dc801e0802f5701fea0805a080ae590006a48016080017508004690153c1004806a8f000722294ac001e080026b11f7908002080803f00049c801608322570002a080a82a03f00018080033700fae08026020414000a02988000200a9640009a05e23c007a080150b001a68808e0800a93055b6c80f8180000561343c8154080b0fb000e4c846806d104001a062060004204991c0018650d1400122e1458000c080011b03f71081ea08002ab0095ac80f64b1770002c549bf8003034b69800060800b93002614801e08066f500df90801854cf8000480800035068750801cab2b08002009fe10f000008801c,
  0x18ebb4004608014b10b907080241e84480038032098002e2ddd040026080d26100061080041e7128001408013070011c0801212ea440034d649f4001a542300005a8933a4000601fe40009a080217300b7b4805c080031d234ac48034093143500000c801a3a5878006406705000b0ce6b300054080350900087880183d0538005808013ed03c34884440800fb3001c8081c80803bc300201082d6080088301065c801a08002a18583b0801808005db07eda08024160dc8000c096580001c0800455115008804a0804a81000484805408164f50021ec8054080017504e40c8006c607a8004c4650c00024055758001e0800d7926963480840800e3b02361c80240801c9900e9f4805603eec0001206b53400063ecb30009cb76e680006083b093000334800402e6d401b8087524020e08023030035e8807a08057d102fbdc8076,
  0x228a6c005e1a110801461914dc00b40805f95000c4485b607552800020801273000cac803c080c6650008bc802208001191bc6d8802402097000c8080006b0b8f4080360801da513a29c804ccfcfcc0042071d180012080006b233094801a080d98b0035e0806cd92b380030080035917ba38803401a940006c93a3c8000e080082900dc948064095743b00000c802cbd350c000408009d9035d0c80061704d8002408001250800281029a3100a82eae800062080040912541c8040080b45b00816c801e2fa900000e080127d11a824800a0ba2d00042080bd17000954802402da1400c2081764b00088080284667d0001e08016d300450c800608001a508002b3023b69000e0802e9301ecc4804208023090476f8809a08006fd798c6c802c2ecc34006635fc500022080e77f00011480ba1090c8000c08000d305a66087b21b600400820801b3705194880261472ec0048,
  0x807beb0052b08020196b700024796738004096238800120800c5b0635ac8024033d5c00540290dc000cbb4a6c00125b6ab800060802af100060c801e038af000687f8b600030080164503fe80800c080152b0015f880060810a03000aac80727036a8001e080c55f005d64806c08026c300196480c60800a21199b9880221b1e3c00b6228c980040080023301aad880ae0fef7c088208031730007f8806c080d99f0011108038080003505080080040801b6b00fd38800207222c0016080061f0040f88048080254b0295c880080211a800300800fad5eca68800c0800445570dd0801e03e3240052080d3750003f0802c0800133013ef88024083c2050000d080064161bc002a081bb09001750806608026c9000cc480280711b40008080092501f11480a00804b77002c64800c08002b308003a1007fd5003608009c70bb860806008001b70163e0800807b7100012077a74003c,
  0x80a699000708800e148f6c00300808b5d0005d4803a0855e6700034881a40e2680033c180000bcc72a8828e0800ab525c44c80620808cdd0079b880a008001f3720d0880540204c0001806ed30007a0800da300c0bc80401cd6ac0024081213f00308480320d2b90003603ddcc0006418598001e03e15c00040800e870360b480560804285009a88800c4abf9000668c57ec006003244c000cd5a21c002a7611f8001e7e9754000a080089f01f758806808015c504a51880a608063e9000ffc802c080ee630012bc80963302a8000a061f8c00201986c400b20800841002a908014080510b0033588006096a1f100002c807e043b200030080154931e7c0801008000610478e08038080016f08001af031511010808055ed00952080cc1d41b800d21ab3fc032e0ca51801a631752403e80801edd00336c803c08052c9000534800e08003ad00dd088004,
  0x801b4100b0808018080293f001f708006080023ba2a9c4802a080048b016990801e08001cf025f9480de92c9c8006057da1800480807a5f008bd880460809a8b000474805c01c24400340802fa500108c80120802bbd0032b8801a08089cf00208c801008052b100390c80180800509004824801a080022d00fb2080727d00ec00160801e95001950801e08000830239c480080800ceb00e564802a08001a308bb508058080253105de40802ac13644002c082364d00040480f0080307d04231480040827b2100009c84dc0800f0700cf8c80340a8b1c000e43763000fc3fde2800a2072674023866c36c0170da900c000c2338f4001c0802b4f005934802408018b9009bc4803008002598cb9448038080281b007c7c80486b43740022c9c52800245bda60000c176bf8007a0815145000544805808006f1029c94801a080772d00a5d08096080027707154c80b8019f5c002a08000710963008024,
  0x32a4c000a486678000cbe88400068080af6d003fb0800a08011a500aaf4801808001191685c480020893fe5000028802a0c35ec00120800fb3002cb0803a55c4ac007208065e3001b488038082b5170000f8805a0804cf10007f4800c08097a5005dac801e0807a2d000fa0803608002ef007f648012085fa1f0000708042080232904e3ec838e0802831005490804a03013c00e402c68c035e0800481031a58800c0eb68000307dcca0000c0800617027168803608008e9001a6480200801ca300e074800421e28c013e0815f850030a880b40403b000b60bc794003c089f8e100005c803010f904001029d78c000213cb58010c08014b7019fb0802a08070a50113dc80080801609006ea4806608000d301e140800a6e53d40020498efc0042080a535001c5880ca09191f100003c808c08d332500006480780807277000a3c81120800101015048851c08003a100867080200800abd0019d08018,
  0x8020ab0008fc800a08004c70bdab080182da1a0006808005cf004c30800c080397d004a3880406e3448002408010a300339080021ee5cc039625648001808bd18001e08fc24002a60703ac001208008f91cee90804608005030ba8c480185e9f8c001e08017e900553880240c72900002080097700aeac8010087132f00014480f6080e3d10021008008c3e1b0000c166f88002e08009d92b508480660808f8d0009908096042a7400120ea060008409b89f9000018801a080298301c40c800608186d9000698804c5f208000020800fd10042648052080f11b0001088030530658007e080122900683480060800053032790802c080e68f0044f88070192198030008057890097c882460f33cc04921313e80044081a98f000100800a0806a9100051c80320801f490030c8805e089ba5b0000cc8002058f7800600e99a8002208010e705e0bc801208000c1080059302d8a1001a,
  0x800c1100d05c801271f1f000a208001eb00eb14808a080399500b3e88038218bd800040800293080038b0157e1001e08001c9039eac807208001f708002e302ce81001e0782ac02d2080028d7d04e0824008012290078a08036b4e8c400a008007370b4c248176085c88000a032f1c002a08001671447e0808a25b48c0048083c78d00003c801e01be4000140800cc7067b88800c0803f6700800080300e57e0003c0800a7505561880580800b1502281880cc35c5e000aa0800a8b007d74818608016cf18958081748fab7800a8080010d0c19188070080281b02ba2880180810ccd000798800c231ea0000c08137290001c8800c301530007e3e6a84007281d8300324080019925ed0880020f841c001208006a3005660805a7a536c002a0ab3380124080010702775083660800373a6c8fc8096400fc800020801147003e74806c081d7c00462f43300014080160f00d0588012,
  0x8089d10001d48066365238001e07f71c000608002a1080f7080a8082763500036080e608069830039d480ea4fab40000a234da400240800745063cb4804808061b50013748030080b0cf0001d4814c08a5a0700008c81c00803bb9003774801e0800599004260802c0a04f800240800bdd0eb5808004d7d558002a08036cd03b4cc804436fdc4017e08011f50029a0804e0a2f24008408360400aa0800b510038c88022169fec006608004a9570288811a0800f4d1576bc80623b0ce0002a7bd99c0016080156501b960801a3a217c001c08062fb00b514801e0804e91001fc8828a08008f51663c483ba0464f0012c0800e95003998800c502480001218c68c002a08003f100bb78801e080ed7900178c8010081fa4700128480ea080c0f10022c88006088c55d00012c801208003d7080047f0127690096080e76b006eac8050329b1c004008003df8c10fc807ac15608005a024e740010,
  0x80a7b900bcb08066080856d0004cc800a08006a1098430801a019c6c005e5e1700001a080013901d2548046b7ffc0000c019878009e0804fcf03a354805807fc5c003e26d2c001300805b4b029ee080600eb320007a081286b000d04803a08092d5000f7880440802db3029a50808808002e704386081f40763a800360a5aac0202af8618001e080061f00d7f4807408082df00e92c802a1526b000583ec46001e00810d350002a0803e0800283083dc4809a1a7b70000e1c09240042080115f003970814a8aa5ec00f6080dd39000550801c2b5e8800500807e35009338802208002c50072e480a2312c30004206e7e4000289f1f8005a08104b3000194801c0804627044a0c81080eddbc0120080050b00896480323bbe68008a08107290004c4801e080a2830006b88072080982f0034cc80ba35a8e003d8086654500007080120811c3b00028c8064,
  0x8a1a5f0000b4807808052ff000e4c803202a3a0001c349d58005c06f31000ae081172f0002d4801c078024003e08087c7000260800a0d3bb40074085ddfd000064804601d358003ec0ef0c0024080727f002494805408003f100b4ac802e080071f0153f0801acdcb7c004c081ace10003848048053ed4008c080013d00bb64803018b3fc00a20802b6d0a4b8880be0800257387d7482d0080180700aa948458080090704d72c802e0800b1b02b2f080a20800a1f40f80c807e08a67b900003080740800641004ef880060414ec00040806191021b7c809208001995ff410801e080074b0ab16c800a0801181030660802a080201d0143dc805068a8a400ac081b1550000fc815ccafbcc00140801c8d002854800608004bd0063c8807008a13800720eea7c008604113800fa01ff5c04886c6fbc0016726e88002c080011b01601080e208005992d6b1c800e0a05100030,
  0x1dd7d4001e1390c80032083c4210000d4806ad4af90000e080183508b0f4800a08196d3000360801a0813af500032c842008045f7004ad485e608001d30b74e080080682f0000c05738800100801f1b023f28801e08000670c56348012080010102a048800c08008e90d8ae080a4080c8ef005188801c0801d3900be20801e080d7cb005ed4801a0801837003ad0809a039d5c003229a7a800120800617011b34800a361320003608a834900002480320808fb7000ad0802e080050b0340bc806e0801e17000c08802a03f40c001e0c22a8000a6fa674007ed4a3a8003208006b9043f548022080030510a910808002251000b808017090d5f60803622ae14004a08c2d2300002080ca04497c0026081122700250086a2b9e54c001823aed400040adacc003202b12000180803d330004d0807008000a306bb5080c8080043f00ad80803a0803f0d013f14800808005ab05ff148064,
  0x15b278035403692001300af440001208011f5003144800804a2cc00720801aad100678801208900cb00002c802808014cb0083948014080f5c90010b4800c5a65440078080050301c93480240803e8700ac1c80360802300040061e30003c080158f0109388060879d98001e2bc20c003c080074b004374803019665c00120813dbf0005a0800c0680e80062439d240046080a1ab0009d8803c08000e30c0300800c0801d5d0135a88044a5ece000760803bd7054f84809208011052b8890802221a89c0554086423b00002c800a2a4350003c083ed65000048803e01f97c002e60540001e00805d310012c081700800f59014f2080b485d12800a008027b30b67188042080172300564c80140803b21000a24800628000059e7200803c3a1f38001e080101f0811b4801808005270053748042369cc8009408008f975dcb0801418f84800043e1e40001e,
  0x43cb1400661373e00024049708000c0801feb001f40801cd879c80024080071300804080080802d710005908052378b04003201cdf8004008000830e7528806e02f4140006093323700004080180813c7b0030108060241c3000c60d77ac01aa91b49000cc080063d011e8881ba03344400500800c5f001754800408097f7000a748014080f2ff00173c804808006df481bc4800a0808153001590801e08002957ad30c83680688540118080008b080015b5602ed00780803fad002f048150080037318d7f4812c0ad27400362a2ca0000c080072700f0488014022ae0003623208400346a737c008601a0c000880800265041190800e080138b2a79cc807e486728000c080327700b98080580809c11002a3080180224a0000e482e240010082c68100006c800e0835d1f0000588070082574d000168800e05dc44014a0b5918006c08361db000260854c,
  0x800a97008124806cc1aa3c048208007370f2ea0800a0828459000ccc807a2ceaf80054080028da42cf0802e01cdac000674c688006e02cca400c60800be90157a081a40a9c45f000008809a01cd94008a63597000021f1e6401328bcaf800100803dbb0008b8801208058ab00813c8030a0c38c004808075250053dc802608003b3014fc88072196184007e253258008e510a44001e7b15f00024518fe8003e080013703a96c83461d496001a01adca0000a040b9c001e080b9470001b0800e57086c004801aa04011a18c650016608015c10013ec80e419aea4009808255790005b48004052ee4001807167c008c08058bd014cfc800c596884004008964ed00006c802c08016b51d11b48046665e2000b008000f1080077301bac100280800a6318fdb08030080100f120e10816822a34002768faf240134,
  0x414fc018208001af00b5308106083475300021c80360addd8003c220d4000180813379000150800c9bed58000808011ab02a27881302e85b8001a0803161001c1c805e0231480008080382101b3288046080ad3f0008ac800803949c0006080040700f560801e08002bd01c67c805e0a3d58005c0311f000040808e1f00145880180870b790000d8800e085cf2900002c808e2a72c000b40805e070004f8858a099f0401c01aa75c002c0801aab00656c808a08e3b4b000038800a0800d1f075f9c803c09c69c002a080f637001ed88006057c24003e756730002e0801b4100110480d40814aad0001f480220829567000a9880aa02a854001c9983040056080ff7f002a70800c048e18005228b60c005a08000f1a8900080500892d0d0000208240081fe000d85d6d10005e0d00a400200c2f2400340808bf700122480480adf640060,
  0x809017001df4805a080286700220880560867d3900022c802e08000c12af1208104027bc8003a2bf4ac00382aefec00ae1662b80004080032b0049b0800c0800ec3038268801e5375f40018080023b010c44800cd097c400200a7d44005ad89ac000245a9ff8002858093800201683e8005e45f1d4005608000c508002cf0b8d8107aac33c5c01c2c0cbd8000a1d7bdc0006667ea8000cb1dd70000c08002f9022848801a08e506300001c800a0812eef00123080ba08000e90bc094801e0801df5003f6080120800fbb00228c803208cf149000038806053aa1800520800653040fec80620801f1b004a90809c0801a7d0afdf8800408016e501083080f6351c0c00140802d4d007ce48046163bf000602e527000200a3130004c0801dc500334880060807c730028748036147240000c080157f1420088320080085d9af76880ae0803daf029df482ec,
  0x6db1800240851bc30002a080a40db39800be080546b00069c802a07d688004e186e3400140310cc002a01ebb00028083408b00042080c202424403de0b9620037208cf259000014801808000a708000c107eca50012160e0800640800d3f0064208012a24c5c003608008297fc4d0801ea7cd3c002604a22800161ef9b4000e08001f7061e808034d46688009e080028308003df00f3ed002807c6ec0072080143b10f3f8800c01fc5000602a3e1000187187a00054047f28006602a06c002c04d90c003a080127d03a8608006879e1c000208010f30043d08052080010d08001a301c0ed016e073170001403a9b80034080005302bd40805c08001070430e880ee08002b30055148048080493704721482be0802a730007e082ca125b1400f2080422f01d588805a080058f37b00480180bbaf77000004808a08018e51235308042089cde500001c8028,
  0x3ccbe800260d651c00342d5fdc003018dc8c003e0800b1b109528846801b56800e8119dd801080802b31018048806c093c000024080788300e3b8800e04123c0010033ccc000c0800509050e7480020800e350034a08060038d2001bc080c3130005f8802e0adf7c006e26cd10003c0806f4d007bc880240800d01148c9080220801343053a54804a080024101919880dc0800fe9025aa0801e58ff14002608000d3080017b0cbea9010808008dd0e6518805a70b44c004e0802803000cc8805808000ad2304d880c60800e71399e94814409771c00380802f09017b9480ca29eb9000201db8b0002408095f900068880180800d2d0036588046047d840174898c14038004c1e4001e0c8f78004e080735b00085480060803ad5007ae080100808a35000b4080720801bd1007c4480600800c310625d480aa08001d3012188804003eb6800060807a7d00102c802a,
  0x8019c700102c806c52e03c001a08000b50314088024111f7000220811731001e6c80360802ec105b14080b608000bf1d9534803a080032b0089a080ba0802221000a4480360800097111a80800c080092fd476788030a60d28007e01c4c400500c43640136080574d015f00815c08020b1000c78849805ec9800380257980042031dbc00160800ddb0088988060080061f00f1088024080095f52ad30802401993800080808eab004b38800c07cd800106080241900095480fc0cd8e400aec5ad200006bf94fc008640e8a8005208015f717424c803e08068570039688012048814000c0817f9f0028848034080374f00270c80360800047075618800208021d700d80480d2080e8070002308028429d200080088a4730000e080480800ae7b3fc90808a024ebc002e08007d304446082ae0800a9911dc94800c08d968500005c80240b76d400480801253026444809033b0fc002e,
  0x80036d00ef34800c08000df08000fb31329d002008003f50251bc80129d7678001c08a0859000090804a0448940016080148d1f74f0801a03b68c002808002c52b3d4c80020829c45000b48806c0d69700030c0c49000180802d1d00fa408010080065300786080500800503379b8080240875f800066e021c00ae08007ed04d570837e0cdbf330000048384080012508001c106781501e40800a3d02e53c8030080a10f00639c8026081548002409e84a700001080420808be10007e480040800cc70c65048014080052f076d2480640da79c001e2b24f80008029fc800063d71440022080357b0009788030471828005a08009554177ec8014044b9c001e080c641001b8080400800301dbe10080120802e37065a6c80606533c4000c08005f3002a6c816a08000b54383508012080046900b734819203bcd805a64d104c000a080005306be0880060814f4d000bc4802c08034bb00295c80060802ae300bee8806a,
  0x80004f081bf0805a02dd34000a037b180048539fb8009808099470012b88082080012501df7c800e0821d4b00117880600837d950007288040080ec6f000d38803c0b56b0001a0800425023e54801801dc14001608001af08003c70115810050107de0031e8c64bc005e08d9879000018811408005b3009e4082720803feb0097e4800408003d7168aa4803e08005ad003688800462abd00024130d580002086712700005c80240212e40006051f50001e3179bc00103c7b0c004e0802441001f9880140800e093feed080d211e31c002e0800139077a30801808000ef0287a0802a090eac022a080bcab0058a882a4080013361701080360e0b5c004a08002872082b0802e43ea140074080aac9000e9c80046f717c001a080ff8b001090801e08002832edefc80d618d15801f208002ddae0354818c08041e70009fc800c08051c102bc8c80260801a510075c880705fa4380012,
  0x8064670002a480a60802e9d008778800c06e7f0003e08295ff00031c800a5eb18000f8080201d01aa708028080013d08006fd018e4100260804193023e9c80040802db50116c4806808015f700506c80280800fd901d4e480060800e7d090540818e904e4c00e408003ad029c0c801e08028070a0d20857a0804db102ffac80140801ad500098c801e529c1800dc0fe25000020859ac002e0800035080006d043351000c07750800128b36d4009608009a30e23388030b37cd8003e080064d0583cc801e08001d3272db0801e09985400040831d1b000084800808006856ef1bc80660891d650000b0801801cee00042933ddc001ca0f9bc013406df9c00340502ec002a0800233080024b00df81003608062d700b67c800e0801b650b1cb8804c0f6c6000aa081230b00167c804c08002814140fc872c788a0c01740803cc70058ec80200821a8d0001ac800a08089110007e0800e08018fd00ee5480188226bc0012,
  0xb467f90000088006080051101966c804c08001df00b85c804a08001f3016ff0800662e3fc00c42a6e1c011002b364008e08000e917d1e0808c0829363000188801e3c944c00280800089080030103a62d001a0800f4d25cee88156180001f09f98c801612f51000921d56b400301dcfec005a080dbf7006718828608038cf01788c80c61c416001860467ac00b608251090000b880407264f8003c080d7450038d08258080da0f000540812208009f777d9748010974a0c00c808002a10062bc8010080066500e4fc800c0800829010404806e08000f1359368800c080136727e6e08024175e5800180f9e08004e08a30bd00005c801605a42000920800a7f175f34806427f7a400124b7b300078080016700ac2081f4083907f000178813808057af002008803c03c910028865a2000016058df40078083ccb900012c80e4082149100006c81c80481140060080069d161994802c,
  0x22368015c0803dab003de081d40802abb00079880140dcd90001608003fd0e62bc80500e21e4000408003ad01686c801e0802a83000e408068080d7ad0059508028080057700342080860261a4004805db5403160805617003018801808000df09f6d88002882214001e049c7800165d4aac00320803ea1000478813e24430c013016148401520295480084080122903de7081500809517000190808a0808341000464804203a41800460833e6b000054806008047fb01c6ec801e557df0000c08015f70049c880aa0290240028298a7c00ba080091d05466080ea080013702250c803c080165506f894805008233c3000ebc80240802ff900205c8054690e5c005205fca0016e20000130d1fc4818692ede8026408024dd0cea3080200801bd900263080a60d580400a80201e4003c93cb4c006e7c8e80005a57e86400480803b530009c4802a,
  0x31ab400100801e95050f4c809c08002e3005e2c800e047ab00046080006707e1a480b61eefd800460800257080065b006ded00c0b7fa8c007e6383100002080002908f23c801e08000b302927080180843565000040801c080016f659aa8800608052a50004a48054069774020408006d90021248368062f5c00180805c1d013534800a026478004a026a140004084230500018c804240a89800028ec90c00e8877cd4005a0804ac30047d0820408009711aef3880480805e0d0035e8800e075de4004e0524c0000a080f38b00293480380808db500b42c800604ed30006408010e7103c088068080016f017ac8803608df71500004c805aa73678008228e0e401d408001330120fc8054316fa40018557964004a042260012a150b94039211dc880030cf5ca8004608001a30f0c248020381ed4000603ceb0001e09dbac008e,
  0x5eddc4000606fb200054d095b800160808ed300830480020801597000d58803c0803bf50004f0800a080076d01134c80060ed33000365ada6400b605276800c42c763000260801f0100a004803436450c008c080443b00085c826a080ce99002e7082ca0430c40060080025700911c80d85eb8bc00ea1c3618012c42c6400034080ca9d000348806c081468d001080800e0812ddf000124800a085ba5f0001b0806608011c3057e94807207bd20002a0ac47c0048080bae3007bb4800c080578900033c8060130b3c0012080ba7900054080180234f0002a0800fb3005cac8032080061100b468801c080062b007920815e839e3c003a08001f3109f508008080064700d2e0805408010c1000f88802e08008bd0057fc80e00804a0f0008bc82ee080177b0205c082a0080283f07e28080f60b1724000406f6fc00ba08007090de8288044428b30002e0dff140008,
  0x5cc774000a051a38000c08031210198f0801803cea0007e0bf1b4001a06dd30003a085b00f00006c800c0348b40014095627500001480164eec700014035c48003c08000ad02cd10801c080002905a7088036080004904494c80e008000c54d0c14818614b0c0005e080150b0020dc846a080a00d000e90800a0801381002a2480387b76fc003c08002650af634800a0b8620000c082e62d000528802a05b59c0006080015109295880a408d8a99000020800c49e218004208002e702ac4c8004080977f000204800808029ab005194805a0805f99010fd880121bfa6c002208013eb249ab081d406b6280320044588007008062ff003fa8804a75d844000c0801f67013e34806c080031d00473c80101412c400420800089321360803e0200ec00c008560ff00002c80d80802fb3007e2c814e80062800c8057c6800580805d6d00628880480806629024348800e,
  0x801e710b3550800e0808a350004cc801e027f680010080039701a6e8824c08036bb051c60812223e9e400a6095e30f0000308020080619301c07080120800dff0510bc80e2748818005009d29d500000880048af9c0000c080076100df98801408014e30a91008046af3aac02dc0413c40020a4ea9c001823a11c00060dbd40004c08000a3052c38819e080084100257480506e569c00960804fcf0020e08036094ec4000a05af60002008013f30091a0802a0803c5b01c27c803cc7331c000a0ced0000a80b59500078080028d0198c0800e04b73c001008004e10589bc805c080013300d0cc81d8091b3c054e0800b11022b8080c6080116f06af04803a081a251000a80801a3b4f7400361cdda000043ee668000c0de3c0004a08308b7000254803c637c0400400800f7f0ba8f4803c080059500ec6480920445d8000a08012cd003ccc80a4,
  0x800971806be08036683cdc00ba0255c0016208000df085a7c815e0805ea50007408046097453900000c805a08054f700108080200800ce3003ac0805e080017b080022301f885001a3070f00054080033b01ac18804c080008902da50800e08012c1000f74806c080a4c5000964820a080071f08165881d4081736b00092081780619b00002096bb5d00001480760801e6d000d808024028f0800140802a0101163080460808d37004284807e4021f800080504c8004014695800da0e01dc000a080b9f90004b0802c07b508009c1800005080003d5a2b6101bc08244f1000128815a17dfcc0044237be4001008002950cb0648030080062faef534803208000fb01fb88802808115190006788042080266900c09c8380099352b00001c8082089f193000030801a080c85700049c803a06e8680122b444b400c4080285d010044800e08007d327c9e080065643a400123ad03000b2b6baac004408015c501879c806a,
  0x8015d700672c802c080074f1a12548034080b0150001a4808a080052762a6c0828202943c007808003f583b56c803e0800a97001690802401b86800480800b57001a688012080289f001804804608014bd0c748881a0bfec8802fe0802dc70022ec808c080266f00f6f4802a0f9160001ca79bf8000c080010f6d08f0801a02b7e400ae3c82c0002a080664d000274805e080293f000930805627844400120813b2f0003a0801c0800c7305d6d88032080341b003dcc80fc083cdc700016c8124bc5254007405f12c01ae0810cd3002940811c0801537000e4880109184f800440800b6f004820801801e3d0000c33aee800400802665007218810898aac800088206b80276080109d01156c803a08021970157c880e0080f68003c080576d0014e0802e0800823006204804a0813b790014b080340800115169098800e08177d30006448028090138d00002480060800b99116f10806208046f9001a0c8016,
  0x8040db01c8d4805208067ab001cc8802c2f13b0005a0ce34400700801edd0023dc83a2338f88001851c5b800ea072abc00320802d43020150805a7b12d4003c168e3c000608001750f77688018080082101355880420327dc002e0814cc90017e880082000380018ab0418000a080198100fedc80fc55b51c001a08072950140788012080068501ca448018093609700001c808209ccf00092080279d01ca74804c2762dc00ec01f8c404122abd48002408071ef0028b08074084b08001c0e631000320d02d4019008583850002c4804409383c001608000e901a178805603083c0064d03f1401b208004eb016fa080248b9898006a0809cd900744c80320801931003c2080220802f0b00260480600800bf5003c54802c0800aed0035cc804826c80c000c0809509008a7480340439d4000e0800acf0032188064080352d020310807e,
  0x8000950b8360804601f80c00026c9fd0000a359544005005404c002a069f3800be08004bd00417c8008162614002208123eb0001388008024b18029e4afbd4005c08256e100013c8060cc608c003c01c174009467d46c002a079680006e045b8c001c5b862401b20816b8017e0800119037a7c8026031cc0004e0800abd09c52c80280800cc70880a4802c6772640060150ff400300801ca507a08c804c0800a99009da480b41ae3bc00380802d07022484801e08000c1080051b03eb71004608003d100693c80a4b0933c02ee081ecdd0002008102081ffcf00176c801008013bb0036cc802a0800419007ff880440800cf101690080227bbbd4007e080092b68f1c080540804d270051a8813e128d9c000253a69800282496a8000230f464006008031c30154b481480b661c01b0080038bca146c803e08351ad0005a88096,
  0x9efdb8002808027c50a507880bc5923d000480df34000760198e4001a0808a77005fe0806c080f223001d68803408064f70026a0808a0800823047d6c801a080131900150880b406dc70007008087b30002d0802abb72ec0024080025908004fd00ba6d003808007bb015f5c838e081177d000c18802608250b50001dc80fc08001f300e7c4843c080552b015fe4805c080098900e86c802a37ebe00010047c400054b28df800660302340024080000d112164802608037490005f8801608000592cd6fc80020400180066021b6c004c161bec004e0810f1900040880ae09c174000c080433902f8ec80260802c8101535880a2437c5c00608593dc027a082207b0012f08116081f16f000c7480be0804ac50007688030080ba410073c880180800425007188802605ee44004c04f1c4000c080016117a44480b608001cd00adb08408080b1a90018e0811252de2c00540801e4001a,
  0xc2b87000183d0a60003c267338004c088c5610000f08002639d4c001c082ca8f0000b48008b2c36c0016088da7b000078808404e6f000060800a67004c4480b6100c48001c0a39e000ce08001510800593023445011e080033d080035b00f259002048f2c801000803a6d000888800208009eb8510748096066968037e041074036001e1e400225bc3080006118944002a080170f0071e8800e0816ba9002edc804c92886c001e90b1180084080504500048080ce0f2264005208002cf063240816a08990c00349ff354000e08060bb005b4880040800259018ae0800614478c00180c9f9c001a0803c8900b650803c08045c70030c8802208103a3000624801207bcf0003209f31c000a080560f000348807a08169b1001924807602a468014c0e3c20006408006cd0050b88168080189b030be88404080149f0659008046080174116443c806e,
  0x21abc002606b6e0000a0827149000174803c0eedc4006c0800455080059900459d002a0918583000018800208009fd048644805e0e551800541c23000066080060d18c8948050080031d01f42c804c08000ef07c34480900801d3500d38c80620828c87000128802e0c5e1400c20624b8001c08002d709ab0084c8080006708007f703a1d100ec0806187020eb88034080385f017cd0801e16c71c001e11da380020991b380046080581500339c82d8080063d0071b4800a053b08001a05421400040803eff0282fc80300800c61002d3c800e29ae90001e394da400ba243c40014401bcc8000a080620900024c800608002e704cba8800c08013670579008024073bd80014420b5000a083157000fe01e69401780a98e0d00000c805608009439d58f8803c0800f6b0098c081e40814ea3000198825208002c503b304833e9c97d8000c080109308d1c080a0080017bc807008038,
  0x806d31000f1880380803f670007a880460801b4f0029048002080094f00f358802e2a615c006e0801ef7087620805a026c9c003408002dd1d129480263c1048000a247e8400e0080039708f594802e06af98001808388cf000288806008001a37144f8806610000175d92c480840813c790000cc81741dc604015e0800d2d15452080b227924c05c6b0f270005e08000c503daac800e08002f5024a788072080374f001dbc802a08016550009e080541cd58800040809c35000ab08030080109d00177080aa6a6634002208001850562688006080051700495c8044065944001e085c153000068806a0945b4d00000c8018026f64001e2f263800140801da5001000806608001f7023a6480340800e95211dac81345858cc040e082a6310000f882dc03863000360801f75001714801c0800d69121824800c08005a70c7104800608003fb17cc58802608028c10033bc800a72e8c80066080b01b003cb48018,
  0x7450f8000c080002f08002a51abf21008008196bb001fa080240e5828004245fcbc0024d5832400160802beb018120801e0800407099dec80204229d400c40808a41000294801808000470f8fc4803808017e90acd8c801c081c5ad001d34802a08004cf0b7570836e147d24004c080085f0132b4802c072e740018080058f08d35c80100800d2d00e25c802a0bd240041a0801a93026c64809608001992918a0804801d73000200841f0005a081a43d002174801e59a5e00046ad7114002405454c00364054e00008080144d008d1080300838afd00005080b408004810aead8800c08cfd090000708066080046301792c80400abda400560808245004478800a1fcb0c005a0805a130006f0800e0e5c1c0040081a4dd00011481a4080b5d5001ecc805c0220ac011e20000030800067a576990050080187113931882dc080017f075e00822801ea30014409e3f8001e9d0bec006a,
  0x8029a10b5098800e1121540066080002f06a810804608002d79b25e48044087ddfb00007c80660e51f000cc0800821115d18802e19e90c000c0bbd1c0012114ea0002605c86c0004033da4001a05d3380046053db400c8080719500059c809a42aff80014019760010008000df0922e083f6019b84004e0800623073de88036303ad4014a78b53802b20803f4103e31c80560800e35002a0880221f691400080838cd70001948012080017f24d33080400802a1d0012908006088f83300003c800801a044005e169128006e080c6a9000164807841d9c400060811fff0015a0807e080dd8900022c801e0b8048007c08c890f00003080320416b400ba603d18021c03b7a0013ec2b4cc002e26ba58002008009ef043be8801c0803a6300387080020823d4f0000dc80581d0acc008c08013eb003d848568081d1bb00084c801e,
  0x2e0dcc0010080491900078c80d40801ecb00607c826202bdb800e6223c4c00be5209e00002080d7b30001ac8082348108003c0800e9b2a1aa080260c385c00b208011c50018308032061b1c007c5b8234001e08073ab001788802a9045b4000608000c147a018803e49f24400be2ca3c000060b535c001808ed347000054813408002cf8d49c481c61df49000060849cc000e032008004608193c001a080783500a34881de0806521019efc802a0801307000e8880080800af3002f18800408007c331c3808020080011908001f7013941001008015c1046320800208002d701f174802a0f5f6800d0063c480146080349104308480060802f27040cf08076093a31d00000c8002025460004c080064d0b173886260803a6d000f7c804e54e060000c080d4ab000998804041ebd800420801bd70b5f74800e0800f5b0010d8803c14c8d0004008006c56ed330800c,
  0x10766400420575e80006189e1c000e0274d0003a08043cf03d5b4801a0803217000548806a2374bc01b802a0f401e442843c00020800851cfb6d880dc01f4a00002078254001e080856d001960816e08000e908001cd1458ed00c00801115001edc81ea069a50017402a948013e080a1e30003fc803606e6a0001803fc30002c080ae590001a8800c0825c13000080804002040000024094e4002808039a102844c8068654de4001208018b9034ad8805a50f92c003409abc9300000c8356144cd0000a0200ac00981a98fc000a081d5ff0007f880cc2ca000000eaace0c0064080d4dd001974804208045a3008388801a081e83b000884806608587bf000038802808006bb16603880c80801ab90066c8801c080132d3cf7808096080636d00d50c80da489460038a0802cad0005748028033a8c001a080a5a70039588004445b000026,
  0x8053b9000b9480b408032f90015fc81c2055dd00066080842500db2480ae08a5a63000048806e0e4dac0030083ddff00004c806c849be4003c0802507004dbc8072089ac800fa08002511001c481c25b9b000240080ae49008e808030ca3b60002408007e1006b288006831c9c0086084226900004080060955c1d0000148022080025761089080865ac554006008bb96100004c8010080006d08001018edf65005c08057770004ac8024088191900001c803c5e3474001008027c10761dc8008080165510427c800c2774a40024170854004001f1c40014567a54008a08032b70023c082760809ba700226480881473e4012c02e32c00688f941400120810c69003548802817ee18022413fae002e6082df9700012c804e080007108000e902f809007e07620c00327a42c8006c024dc0002a08005fb09e53c8072653578000a04d85c000c8480640030,
  0x39a864001608088d3000270802a080011b186eac806e080550700aa208024081ae670010b8800c01ce40002e0800463005874802a0bef50003e02503c00065dd238001e08044fb000a84802a080364d000fc880ea57b324007e86a218004608001cd51f1bc803208041ab00458880820800c9100989480fc033204001406e524000617744800480800dcd0014c8805408000d3080010705ab31002271f874000688c8000008136a9000d0cf05d004380808a230079e0812638cfc401f88e42bc00ae896f2800060fbc040024a0ea5c00360800bfb2a32b880200800f6b010bf8802a08023f9011d5c8084d837c4003c08053db008594801e0813bc1001d78801204ff840048710cec005a08000892ae990805409e5a79000008805e08006a117e59c8014083d18d00023c80243b566c00221de5180140040b88009c0c64000082,
  0x139014001e01dfa000e007646000ac080123133682880980ac7f8001c0805437000d2080260800d1f1dbf9c807208002690800359032c5100122dd6c400340b35bc004408024d710d5248012105e98001e0bdb2c005e1b66c0003c0801a11088cf88146be9c6400d2080641500a8c8805a16bca400a608003050b725880e00801c8b054f08805a0801c27000b9c800c080022d18e4bc80520ab588006208108af00341c81ec080b303006d7c814808a36e500003c80b677ac700016100002bb914ec809012303c001a080e97b004370806074081000280800cfb01fa40802c08395cf000188803c082a22d0003b0806a0800a8b00bf7c8066081ec070007b08060510570039008007db088590800207c274000608002ab08d6e0803c08002e302cf088004080467b01e660800802adf0001c0801615017a7880780803fe904b498809201bc7c01a20800515068640835a03dd4c00c8,
  0x802f7508dd70812008020b1000c70822808121af000a60801208033cb069f3480100824db1000774801e0801e130028e08006080015108002dd00bcdd001e080575f00d87880ba0800fad0033548018099294300000c801a0800ed1014f00801608382f900069c8092080122300c6d08004685b48003c080051b005490808a02eaf4000e7efa00005801f89001b8080878f002de081de08197bf000ec4802c062a14040008176450001748050080a97f0014e480a00d326c01ce08030cb0004b08008023540002208026c90dcc8c803c0acb6c002a08006f70cb670800808011c30040a08006084da1f000394801803aec4008a02fad0001808011fb002060800a08013690060e48014637b8c001c0806305000864804e6224100026080075724c2d4804c411e340060091bd2f00003c80a20ae3d80206080040f110d6482441abf4400d204ad30018008001eb02253080aa4b146c006a08000a7344a188036,
  0x3afb640034028be400f029f13c012801b8b401cc8e443c01c26404100044085273900003880040800eb90252c0808a080033d54bc9480260803095008f6080665db8e400940b44bc004a0802047074e88800c080045d3da1408022a3064401920deeb800c2082d35900007480040aae14006e3b4cd0002a155374006c02468c0066020e1801481e9e5801d608119e700158c83585f85e4007e08000a708001152d22b1000e11755c001260c4f0000a08008cb5e5ad480480800139080021d010a9500680806d31002ffc80169541b0002c0fc83800180800bb9002df880180811baf000e6880780801307268d98806a0800ae7014a6c8006080247f0130f8803801e668001c0813e1f0022808180080db6b00378080f2b3fee401da0289e8003603c47c003a39d1b8001e0804d6502e28480b60a0f60007e6040e4029a,
  0x6d5f00006bfd5dc000609e5f5700001880dac72aac0010080b21300024c806601d358000e86b594001c3e0d54003808ac96900005c801008017770af56c804e05f9b800666568bc00300800373b7002480022ae9480012082af5b0000ac81680e665c00a205917001680b8f00013c080094d00cbe880840316800098082d3eb00007081c20815787000734826a291e38003a06cb4c00300597fc003c01e75c002a08006bb1493588018dacb38001e85f0140060080059f06c3cc802a08002411076b880201279e8005e0801e3d002d8480020800683006e788036080269b0012dc8004080398b0062f4802a0591f0009608951e300003c800c07842c009c03b8a4000e083a0a900014880e20801bc50092ac80b60807b19000c08802a08033350007fc81de0800e2f130308803203f7dc004e2d657800b80800a310346c88122,
  0x804f190050c4802a032c28003c08001c906efd0801808c925f000060801808002e3017eb0808a08d403900003c803201a8d800040273f0008a080007104e51c803899ba1c016821d24400420853555000328800604298c0058271e540162083058009609e5a4062408018b3006dbc803c09f3cc00320801b7f0d21d8801c2ed130001a080c2b300433c80547c20c40010169ecc000c08104bd000c6c805c08001bb0bf5c4803c080139f0058b480487f6844003608005d1305db0802e0df5cc00180bc52c0038511744000408003df00635480600803b1b001254802c0800949019e7c8016134598003e054f5c004804a374002802a09c00142c33bc000a08037df0033f0803808001f303700080541e5c4801620360f4020a080075506a180805e0821fbf000114815e08076f100419880a808001cf49c3d8835a0800dc902eb9480ca,
  0x9fd94003c08001b701084c801e137a4000360801b41002cfc802e0800af1051d38814008072250034a8852208006b903ea8c8076577ab80066080071f28d754800808008410065d4801e0260b0000a08347810001bc80200b4e6c0216082b9f90001f080d8080018d1a6380803a1a6244004808012b90136bc803619cb90005a08004e1072e948002093933d000028804e08001b11e86bc802208258770006a88012092110300003c803c0800053080008390d47d004807b8c40048089983f000024803608193bd000090800c1698d8003e084ac3f000194800a9d0038000c08453bb000150808c7333a8002808098510009788270080c3d30037f8820c08007371332d0826a082b31b0003d4801e19a1e00216084464b00028c80c608000ad0308f8801c7e6f30007808081a7004ec08026029abc002e080285100a21880263dbb8c000608002cf0b0740803c084374500006880180563c80082086c143000024803c,
  0x816c4f00013c8042080001d08003711ed551000c07b7280046080004307dfdc8002665cc8002a26bb1c0042027a10039c0f474801624b610401381acd7c010e020788009099c9b802b00994749000018800601bf0c001e03384000060808d0d0002ac8006080b0cf007878803c22cd10002608024d909713c80820802ccb0a49a0800c0800c613c75a88084080179f001d408038093317d000010802e52b7ec00080800de500214c805a733270001c0807c8b018498810e080079f2f439c807a0c350801aa080696b0191ec81620a2f02100001080ac080050393a938804e145c14014c080258d00605c814408023c5000e1481c20f32a8019c0800283080046900ca81003005c8e000180803127003d508006080013340f22480540800a7f3fe124803e08088cf0002c080180262700006572bcc00409c2d24007a5dba1000ee0800bcb002874800c08137c30001a48014,
  0x8001c1080046900d1590074454af0003471d4c8003e08065a5000724800608001cd0ce08080820865c1d0001bc806608030bf047a90806e0800137080017b11b6c500d018288c0302080003b06d85084f01e99f000380812ea70012e0803415f1f8007208070bb005e8c802664bbc800342c0d6000180800d0106a050800e08029750008248082080391d0164d080022537b4001e07c6300042082317f0003ac80400803c1100672c8024819f0c00360808aa300529880a4080281b0009d08046853b84000c08058a9000dd4800c08001cf01608c8026c01ef800300821a0f0000f880160806341001a0480660800125026df0805019eaf00262080acab00957c81aa080068306e418801a05854c00760898fb900010882ee0800dbd01d0dc81e0026544000c034e0c001e082bebb0000a880180801079005958800608013bb0379bc802c0f0d1c00f0080061f00520c8034088eca500003c805017c5dc000c,
  0x71f7c000120d27440012080258d01d958808603bcfc015ccdd69c01ce0805035027728800a0800ffb1a3f7c800646402800a2080028304f7048002080f5470027d08058080003d302280800c080039749fa88800c08023c50030908042080006508002e702bd7d00da2bad98035e3e76b4000e18c1400030080112d0179e08006b9fbe402b69e524800062e82dc000e080a603000f408096084799500005c801c532bcc00120801faf0de7f880020800d0100eb3c801e0824b87000578802808002b30b56f8800e0b761c0058080c6eb00093c80241f1334008c6bfcfc002208ebf010000488080083d4090001b880460b697c00260800d790242608358095f89f00003081080800eb1002ca08374080120d0421b88190080100f0336d8806c0800047080011b22ca4100080861d290000708022229af4001a39248800c00321b8001e144c2c000a080060d03b08880020813e6500223c8046,
  0xfc000000256219c00183fb1c400284fb534001e250a4000b407660800060831e4005c5b39e400ba0801a7d03ef208046080011501284c800635d04800e6019c34002809c069100000c802c1834e4014eb32e1805ac08022730a93e08008080353b0004d0802808011ef02a3c0804e080166f03294c80200eca1c00ca08001752de610801a0d4e7c000a5efb7800e408124b50039c080ba08028db025d1c80b408056b100060c80082eb004004201e77000240800a81686a98807e26af5c003c10bc74003094f2ec006603770800120800527014dc4803634f2c8003a0801fbb0065f48008077384008205be3000f635528400620805dfd001a608210086d800346080049d04b5ac8092492cb00010634a70002c0801e71094b5880220812bd5000c3c808c0800aa905356c8046080cf790009f08018,
  0x8086800018080002f062310805a0802ddf006cb4803287f7b8000a1dcc64003208000d303644080940a73b8000c08472af00048080c6724194008c1882fc00f0080265301ffc481180fbdb400de0805f95015c30800e15accc002a2d7ee0000408018df006be8801e0c5a8401167b13100028080040f014d6080120a3aac005001a7d4000a03a63800482f30b8003201b6dc00340a4acc003c08052eb0037bc80120800f250715b08048403c80001e0498fc016e03e5f8039c0b7f9000180801c810021008020325640001e0835bf700017c804e0802275008b188006082af010000d4800a08003fd1d23988050045f68004e08264a90000ac80846d06c403780808281005dec80c60819583001c48800c33f530000c1aa698004202e694009408135b3002964801e034dd000360d76640042,
  0x800e2f0018c8823a1ea3540054080b443001774801608002ef0d485080120805bf30051b480b40800377070d7c806008007130b9d9c80140836bc90002cc801002628c001e01ef000030a26c60000c08079f7001158801e08042830031ec803c08043b501c1c480020804cf300167080600dadd00088080086900ba0080383c695000be134cdc005009a443f00001480700801f5100d3d480120802ea301c11080ea024f24004a01c838002e0830b4b00020480a81d88cc00120c235800a80d249800c20800ad90024bc81020800ed513222080d2081c44100116c8084093cac000a0850449000060803e044dec004e080059900cc68806a0ebc74015e2143b803ae18e67400de084fc070001a0800c08012370245a88028080a4ad0089b8809c08000ef13fec0806c084224100004880680800c0b0042588034090d50005a0823bf70003b4804e6655e000125baacc001e,
  0x85ae54014a1ac518000a09cd5c00328213c0003a08007f7016c74801e87a230003608005270662ac8006106c3800a4080203301753080040913f8005004f8e8003c0800f0b21931080060800cb30035cc8030081a22d00097c800a0802a250095708020080649f0122b080fa084d0590000fc812608001e701d7308624081231f0018d8814a08002231ed5fc804a08042290022c08012056e9c0016210870001e080006b389a248024082629f0000b48032080035b198638801c0800cfb0d61d0800611c5d400540199bc0014040c3c0018080059378061c802a0aaf90001c02c2980002080421f01fdcc806404ed14006c080280d00642c801a08001df01f8a0805a44b804001e080a3e50003b0807808008714a3780809c080029342d6d880302f9398002a0800c070017cc80ae0809e17000ec8806a080025701323c8044081d12f00007c825808004ff00412c813e08ecc5d00005080cc,
  0x3314a8016e032cbc010c093f10900000c80e60808bff002308802e080619d01578c802c656f3c0040a5d0ec0026140938006c080159b1965d08016080010708001eb01c765003c14f3340002080c293000928804217b5a40082027660001808068ed01935080140221f800640e544000ce080222100275c83420cfbe0026208005ab004404816a02fd58004013cea800aa080048b4b67048052031bf0002a08045a30011c480380801fa500083c8088080024100620480d8027dbc003c1ea80c0008080b0e10004fc80480eedcc001208019cf00ecf0800c080025f11762880340800d87002730803c08000e906bbf8808c0800455013cc080580800bdd0566d081940207e8001c08002bd0053108050080e7df00025080242fbbf80070080250705e4e8802a0801ab1128634849e3256980008030c680024080007f0800161036401001808fc0d700001080ba024c8c0108,
  0x808d5b006f3480a2263e8800100801c1909229880120800833001fec8074175594000a080003d08000ad18a159006016b31800f008075bb00142880089a8518000a08001e7080031300d65d0014135d9c009c0645bc026a0801733002320802408019c70009c880101358e80012646c8c00b6083daad0001d88012b12c240102d9238001c22484d4020a765ff8003408000c106468080060367a40030080063d010d94820c080a03f006a8480d8b7dcf4002208002c5014b088042576bac003c0db39c00240d70ac001408012230182bc803a08005d106a638800808010c10304a880301608b8002208002335a932480245973b400b01a3584003a09a188003e9b8d440028736e840054080b947000eac80180861b4f0000fc802a08004430128a0c2120ef71c01b41a20d40050057b84008e6a0638003008019510061088248,
  0x80e0e0003266e7140006a793b000400800f6b0018f08096082c66f00033c802605af68000c080065502b5a0800608009e31144dc814208001f300d410804803600000080801b2f000d10801608003470598ec801e08021a1108348800808013af0020488042080360703d6b4800a08019a9174720802c49b518014a081292f00013c825e082bd8900006882b86382e801c805499800120802351001fe4800a080229f04fe008060089c4000360802a130011c4801803009c0030673b6c006e0fa7f8000c08406bd0004d0801c043e18000e08169990001dc80460b241000180801bd7058140804208008c32d8d6c805ab3b63800fe044924002a08000c1451708800c8d0a600028080187d001bf0809e080763f00204481d8080c9110002c480c8080016108006ad00c6f5003a04e660004e08000b3080011504c26d036c0801b37135d74806e3c713000e20800cf75a468c8054093aa4100000c8044,
  0x4d500006c098738001269179c001811170c00580800853087a1480960b8a88001e0800517010c5c8018081aa410000fc801e3c91b0001a08006f70102ac809a0800d4f003288819a0800dc901e98c8076c4c15800621fd5c400728e10e000be1ec18c027e0800a67148ee88268080089f07837881320802f4d04e1bc80303992f4006e0806dcf0138b8800c787ca0002208016c30218dc801a08038990029d8800a08000a714ac54801a080013904b0a08028080f01700195080aa0801607000c1c805408032590091fc8006029338001e3efe54002828f08c003008000bf03f774805601acb0006408022210055f8802602d2cc001c1726a400d40801a7d03cf9480100800b1b010f5c82ea08002dd0442b880b208001a30112a4806e357e98002a08871f700002c801c080588d00e12484a4206dcc00c80803419003dcc800a042bd000080ccbc00010,
  0x3b508800fa080258d0044ac800e080028d008ff8803c125e0000640916ee700001880b40800751079b90803c033ca80026080015108879c8060080769f004dfc8010021a2c01042e621c00c40b520c004e080010f080035f021601034830e61000380277000028081189d00423080082461a00016248ff4005a08000f198e8c080180607b00050050270005e080103f0d5f248002315ef0009c0801d3500f20880b80800fa70147d8830c0e1030002c080568d014e1880280801085582d08800e0a3e7c01424c345800140e900000189b2db000105b9cb0001a01a20c0016080af750001b08254082959900012880b8080110b013ff880083750c8005a0805cdd002ecc80540805b9700fbec802e02c7900032085fbd50001048016050ca000d8082dff10001b081d0080040f6306d0810225ec340036080028300ade0820e08006fd5745548002,
  0x80008908000e339fe4101ec0806b11000d688008028e88002a0800463065f5c802e025fc8000e08034d3062374803a32011800080885003000058802a27298c003c080acaf000794801e027880005401da58012c0808e25001280803a037c5c00140800ab502aa848012106e4000ac0326e8007a10fabc00420802e01000550801c080006d08001f7040249000e0840fed0001c4801606e6d0006808037f3046f6080ca0c5b5c00a4080061100595c81a2080001d36e28080200801efd00bfc080e405eb5804bc097d0000e40802f270325e880760266c400848274fc0002694fc0002218dac4005c0997425000014800a03b790001208015d70242dc803e08000672ccef080960800871004eac801c04692c000c129d8c006e0ded28007008001a3762d08801e0801da70a7a0c80447bd66c00d0088659100005480360801c1301b6a8802a0800683005b448056,
  0x417e1800460800397009bdc80a806630c003c083c6df0000e48024081dc41000e04815208068d10002d883a8085e4530000688010295de8002c080123700adf080100800593664170801e0800971004a64806c081666900018c80120801d21000ca8800e02779c000685e0d0001c6026e800b4080008b09057080665502e401080823e0900006c82340a5824100000c80321000481004a088042080179f0bb57c8108080033736719c800a08000b5048d8080560d498c00040bc45400380800eb7048d0c801c0c23dc012c08002230926dc81fe049fb001aa15fc6c0128db97c40006164360006c082a80b000ab8802207ce6c0008080118300215c800a03462000aa0c434c00300c5ebf3000004801608006bb00780080140800b471ab7d8804e04ba7c000c35cc6c00120806241004d00808419b1a8000a3000005b691548008084e4af0000bc804c081e4db00033c843e,
  0x35848007836aec8004c08d51570000308056091ba400340a74e4006608006ad0d92908176096e6c014273c26000800804031002b6081721f983c00560800a1300197080e285e24c00d4080079d009a648138086de1d0000748040080004905bd0480060802f0b08c298802408058a300df2080303b4780004a7ed94c01ae02e470009808131530008e08030081b7bd00010080480971b000402f96100024032d18005ab91f9c001404463c019008009f70018848008080119b00ce9c801c0800851004d1c8018135f84002478ea9c007243b88800268becbc02d608018e5001f1082fa08005932ece44800402d3cc001208005ab023310808a088cd1700003c8140080045d003fd4810e6b15c0001208000fb080013704cf950010080025903bba48032ab111800580802a5f04a3b880787f4418006008e077f000048800ea906340012,
  0x1727d00002b655dc0010adda74001808012af001b0c80202841c4003a08004ff0046f8804e080004308004eb0db81d00c2080623b025448800a46be7c0068080b6e1001b14800c15e21c00842328c4002a279530001c0803c11011f2880446ac070002207c824007e08075f5003390815e0803a0306845c80dc08040f9000e4c804408039af0121f4805221ae30005c019ce800fa02f91c009209948070000208010103a4000bc01af78000c080125f013c70801e79a9d4003a0801b37004f8080242d1038001e027f54012e02b520025c16d35801b809fe7ed000008800a080064d04e1d48006bf3bc8004405be10003403adb8006e39f0440102081452b000bc88016080290304d454804805fa0c003008001e701e30c809838458401ae08108af0002a08006080161901f7c4803e080042d00386880285419380008,
  0x8000fb0ee26c8032052f40001c32ea8800500803feb023578801808009ef002c4881265f87bc0072080013300f3c88142049bcc001a0228d000c001e59000160800ffd00492c800e0804ccd00a3d88004613200006008009f70026408002836ef4002808032f901caac801e080149f029a90806e0800edb5dde14803cb88bd400a01a340c001e0875a0001e044214000867875400b808008335a9fcc82e4139c0c024606cb3001ae08009a92de724803808003d7006cd48012d536e000100800bb907e84080a8086430016860f2a0006008006070031e0805a080154134cc448098207efc003a1357f8001408004bd0298a080100342c0002c08000b504c688800c1d6b90003409237f30000488002023f24007808011fb006034802e08000e50e9a4880c808059db00057882527fb39400a0080035b04d22c854e080038f032ea8801c,
  0x8000c501647c80981f66c400160b73d80054083962b00018080ae0800d691320b4801e9dfcc8000c087507d000030801a08001e70105f4802808034f105c6ac82a28b019803d08f806800e008000e919bd7880642681a0002c080098f002e288010032f580012025adc00060c2688002414fd30004a080efc3000184802202b7b800200b0f47f00000880067d3354004008001c901bc84800e080006b080065b0314910016080009d08000e902538d00200351ac020408002b3005cb483580e498400060e7900000808031c301e7108040085b841000030812808074b1003560823e07e24c022213a820000608035770005ac800655efd8000c08007610fc810803205c34400480800e5700d27c802e0893a0001207890c00140233140006654db8001208626c00c60938bdb000028808e09cf6c020608023830f811084ae08005d50064bc8018,
  0x801d09054470800c25a248003408000d373fe308102080020901911c804820fd54002402e3ec003c02f81400322253f800460805c75016224840ac63488021c1e99800112038334002c087de4300001c803c08012310053ec80426258280004c58b000030080016f080061f01b4e100bc054fe8000c0806857008110805e0800df308a114802408008710142bc81680800c25008ebc80e608004cf007b70800c081b0a1000748801008083b90003d88060080fc97005478801e08003cb26973c8044c71f84000a08071db0002a08026077a4c00b808055850035dc80da3101b0000608004e11a146c802e0817437000318810408058b50005c0840e020c0c00de083a7b30001a880243772600030080009708002bd034cc100825e9ddc004208023e3004f98801804cae800380800be1001498813e0e34ec00281ebf6400480806d3f007f5c804470e524003c2fc2c4001c,
  0x26089c001c080006118270c802a13fd10006c0800b3f060108807a8b9f9c000c080064d00719c8742b3719800060815295000f0c800208002330800241049c29001c13b2a00042080011501fddc8008085858f00004c80300807b8b00295480a00aadfc0012057fd8000c57fd5000140831cf30000c880220a0d940032080100f001a208154080075700424880bc056740001c08000c70cfcd8803c01d010000e080098903229c801e66e7f80012ab6c04003a080112733c2a0804e536db400686a20bc0016080007106d87880360800eb1005754803e08091bb0006e081ec08002e700bd58853a08d4335000014805408033670039ec800408001991131b4c00c08007b515a7ac800c01e71400240800d2d0022d48054080244d00e82c803c169b9c00aa08012b5007258804c080189b005b20801e0803a1f013c1480661260d80008080015d2534f880c4080abd300c000802c0801445009068800c,
  0x672e94000206767800a02617c800440801025003460801e08013f33c2ac4805a0800db7104cf08016099ffdf00000c801810998c003e03da1802ee087577b00008c800407976400080804a8100320c8016184a28000e3a59d4006a096678001a04179401800201ec001e0962c8000a0811d1100027c8024030da4004e0688e0002c0801a51001988800c08131c5000790804c080457702f7d881a663c8140060688e4400040801db3019344800c78c2dc002407be1c006c17ba04001e080b49d0009f08060080006519107083aa26aa6c02ee1ed7e0006601bcd40118082a0d30002f4805083152c001e0b41c3b00000880be024a7400240eb1f4003e1b9f980024211280009a45bcf4001e770fd000380802ea300d0a080240800ab59b0968801c028260009654825c008c,
  0x8101330030a880260815ad90002448022080006d080015d02737900380a5988004e0a8a4c01001ef42c00264dffe0001608002957153ec84d44bd14c007208019fd0024488038080acf10001b8802a080198100586480284468d400240800b29005b74809608105670017a081140803d9d0014e880060239c4019e322890000e1bab4c007229bff000a20708bc002408000f1017c1480520844d4d000300816e0800293016c8c800eccf8380048029768001e0802063046dcc80420801e4f0021e881380e9be8001083ec38032608027b309e3b4800a39f1c8002c08396bf0002f0807e08140f300244480542fc6e400822b5018007802a768003e6f870400ac08001e7080028d012aa500120d5a20001808003470d7b5080440c063800600802acd011168801802d538007e080240b02cce4802a76ed7800460809acf007314831405e18401e4,
  0x80062b005ee080060496ec00b40815ba5001e3c8032cc9728001808003370d0198801208045530007f48076080163304bbb880260800859c545fc81560800095029590802201a7e401fe177810051808540ad0001a0800c08006a300bd88807608006f118da7c801a08006072f33188018080042d0152388172080017f29e86c806e3fcf9800640804e05007bf0803608010c10075cc8030080185502ae04800e08b5ded0000988022973ddc001aa129f0000408011830032888018133ab8005008093950022788046535ac4008c06b8c4004608000fb0800161069d69006e0dd3cc017a08f2b8700002886fc080187100a480801e08011a13da5fc8040080035b00d5b4803c0476dc00060803235005040800c080017b054d08802aaa457c00020802f4b00b690800a080e22b0002648026080094d0033d0801c0831193000078800c95712000d20868dfb000024801208000a7080044301f609000c51e1c0000208010e70ecb54803a,
  0x11089001b60729d402ac1f9ad40468087b06700005c803a0d0bd800440801d95037600801663e3f4001e437808005c082418d000ee080a00803c4f003f60800608000c7012a8c8024080035b0063fc802408000b5153eac802601f2c800101b3d08009208001f75027ec80180466e4005408005ad3edf4c804208053ff0226e8803c96a76000040800427383658804208001bb3ff12c805641c73806a2080c1150002a480be080015d0dbf788018080020b0d4e38802411f8b0002408000e91168f880780813ee5000fa880080802bbd00654880420ea214002a4380500004080011b080019901183900e01fe158000a05a24c002a08038d70337208014085e8b5000028800c0801ce10c676080642e6ba8007e91d3dc0042063e2800f608002c50f119480360803be10342008072ab810c00149745940016080023378f438800e0805a13011d1c80240801ad500c56c8022,
  0x801d41000984800e042b480058080202d001ab8802a4d6c04004408011a70a076c805816f644000610236000241aa6a8007808005bf01cea880d4080491f000b8080286d38300014080010f08001a3017cf900760800977053f34807208019c7002178801804c308000222900c005a019730000c080438b01626880780800c310e912880ca1eb67c045c17b61401f82e71b4005413587c00ec1568cc004e0379d0000608001c120864c8018080038b02c48c805808046250270248062028840001808226df000f708034086f2330001388032080094900188c8006080269b001018801c0800347025b00802016ae400012029774001608002cf0548d0801408008cb00f668803c0800493060ef080220a7b2c00360f0de000420800335040c8c802c0800f0b003be48096080161b000ad8805a08000674949e48016096348000808137c300038880780503680054,
  0x30ada800220803b1b00291c80087feaf400181dfc44007e01a978003a0801f7504098c803c083bf5300036c80e02a4e44001c31743c003c0800fbb008214806808047870019c483a6080384b000f608038c6bb30001e08000830f33ac8004189edc00b01a185c00120b3ea80064080041b43e1e081c29e933401d4080016104428c8044081c0fd000664800608050e3000860801c0a79580032284e9c0030080030107c6b4800c0833c0b0001dc8064080134f08358c80560867927000128801e04e65c000c048e2c010601a358002a08004b10099e4801808004bd021edc807201bab0003208019cf004144801201de48001240f1fc00460800b6f0069a8800e028e64003a0800acfcde498831488916005fa158794001e25d2f0004008003fd01cd70803043adf000141e4498000a7f9a7c0066080c99d000a388042,
  0x80112d0aca08801208004a947d74c800c059e0c000c0a975c001065b4dc00200801a5103e224805885467c000e084c52f000068801c080050b005cd0844408029e90006a8812e029ecc003a08e3f8000801dc680076080014b02d93c801e08000b5080015d11fac100ea5fa1bc00020800eb9057e08801808000fb0e0f0880720810a410044cc801c0808231000b7c8002209c18001e27d00c0006831310007e2473e4000608002cf0165f8800c0800949194c508010084a5850002708048050a0000020fbad4007608004bdab4050804420075800ea081a2190005e481200800eed020c748058082c61d00006c8018081a74700039c803022a8bc00b4082ea470000b481d612c46001fc049c38014008063b3001228801e11c5540034083aed100003c801e080040903793881b0083073d000138815e0801db708680c801e3b3d1000700d143000602962b000bc,
  0x8003df08004d500998d001c080002b070314804408007f7001cdc80609d021c004c0800aab2720f480186f6c0c004ec61e6000e608019330029b480ac4122cc00620811e910001e88114080059514e6d080cc08086b30010e88546087cd690000f480949c813c00140804d5901000480360807f87001730800610471c000a24f630002a2ada94008008023c910322c806c083e3bf00032c8046040d88000208d9ff7000014807c08108d9000ad4803008038cf0005f4800c080269b019284803608010a300c6a880203557c8000a08008297a9e8c804e0821ce5000798809c0805aef02e650801a08029ed02991480640911f4028a080011903a70080d00877243000060819208000c5080013901244500a8081ad1300053480681a422400100800d3f39e5d4807a03aef800be080033d00648c80a2257c88008c058bd0003051185000723652c40004880b9c00c8081aa7100046c802208000ad04d3d08044,
  0x59958003808b9f03000068813c138d50022a66758c004c08138eb00099c812673d418008c080058f288f808154054078004e02c79c0038081b18d0003f480aed8c350020a28241c00ba1a7d1800280800139080025702aa0900de12c414001a024028000c05f4100030080ae61000250800c0805ba3001928802208aa87b0000848030a8bfac002a08370f3000060805a02cf34000e1688300022176d5400480801ebb00507c80240812ccb0006cc80361795680416115a440022080048b06f7c8801a3cd82c003634d54800120347d4000c080db1700037c8088080040700a26c805a08000590b3e98803c0e844004b0080295d0010e080260800251080031300b1c50004823644003e080380b02f6f080460800257070644808601e4b800220801ac9000c848014110b6c00640c97740044080037700526c80ea02bb580012,
  0x1157ec0030085c49b00019c804008009430cf20480500925e1500001c8048083147700004c815c08000490800359068b4d00c608192001b608123bf00130c80d2082351b0000d080ba02239c006a084dce3000078802a32cba4001e08023d500172880128473bc001408024cd01d68c806c08181a900063480220803215008eb080420a940400541a94540012ac1e8001200bcc40009834a710003008002c501ffd080400800e575847308024b0d8e800140801f4907924080640ab708007236ab84010a031700031c10fd28000608013eb001284800208020a10009c88034437910007e0801f85097c5c80020939559000010803a13149c0086080183b03d39082fe080109100173480a25c43f0002617c2e4005808004456ee4f481a6069fc800167bbd84002a08007510048d8802c06d1b000180216400030080010708002e70a92e1004053bf200054,
  0x7ff350002605d7ac00221f76a00024080146f031518805a080064114a45c806003c204002c081cbcd00010c802208015910109f8800208b114b00004c80180d0bac00240801b7f0c8314801002475c0008c7d63c002208021d7029538801a0800edb13aec4805e091606900001880c008009254076888072064ee4000c028974000808003a959eab4801042edcc0006080058f005cd080e608003d100797c800a080006b080015d0766b100f80800ffd4bd5e080240db578006a080098fa5b004829410c0d40066151d7004b0082cb310001b0801208847ff0000b4809e080469d00c7f0801e0b20cc000a10ed80001e3989dc0054080570100d83c80060e949000140806e81000688804022d2f800086ea938002217f1cc007408025f70009ec809008b765900001c803608009771c63a080b408172750002c8802a081048900026c805808025430029ac8018099231300000c8008,
  0x4914c0012243720001a080882100fa4c805e080587b0067b0805463010800441cd5400046029b44001eb6f7d80002080473900088c801c41733c002a089697d000018800208175e100023c806a4b9510003e08012b914a34c804264e2f0052e02d76402a408014cb14beb480b40804ded0142bc8090080099b005cac802408187c30007bc801e080002b08000a30630610020087df5900002080665380fc000635090800842edcc000600806c6700110080284bd530001e0800d8b00825c805c080021d250bd480460801c81007e90802039d1f00012080667d000514800c08002cf022e0480100608f4001a080795700b960807e1c062400280800dcd3d325480180bcc040056034a08000c15af60004608187af0001bc80960800407b12988804202e50c039208008ef001e4080240901ce1000038866c0802f8301e2e080160805cc90002f48038084ced90002bc800a,
  0x79ef0c0042080003b2b7d48802a080091d008d6c803c080166d166a64801e08e620100006080120828fc700056480120800a971583e8804224af14003c129234000e08018a71f678080220e6fc400f808001f3080035502b805008a08da7805ca29723c005a4abc30000a14c1fc0054674b4400180809e81003b1c8072082d6b900006080740800bcb033ae8802e080038f013d3480060c8eb000021f8e54002808017c900183c805a042b88000608044db0004d48048080229103843c8072480000349db388014042ca00082028bb4003248e0380022080095507c494802a08000650760208018a5beb00096080da150002648026184498003c0ce500004809a21000a00806371014310802c0807c1b0059c884d8cd0e48003c05835000182c0b800008bb6ed00066097bc4005208002390c450080500cf6a00006080116900c65c8028,
  0x80095504b0a48010b6c3c4005608066b50080f080b408001250800239018fe9006c0f9050008806b40001627234ec03a80800cf70abad4804808041bd02187c8002080015d029be880480455980040063018002008030cb007eb880160a5987f00000c8042555a38038a08010c9093c3c800e98bd78001e08000950cd624800c0801843002684801606d09800502754c80016080055108c8a48036097530003220f63c000a08004cd01ff9880200801127090f8880520a5cb4001e4691880032080e17700013480a80807c49000a6480c603642801500cd0b80342080009708000df0bf47d0046080bcb700a3f8800e01df0c00108465c4003e7fbf7001b008018eb0021d0800c0225b80058028d880032045f2c00160806e45005a1880601f3d58001e08006f700344480260803ae1021dd0800c0816a9500011880a008000431086788018c26b38001e,
  0x8012731a14c080e4080006d95120882b2080017508003d702be950022756090000e083c1e70000a4803408003a1bdc39c801208000530800551096229003e0800647076304802808009430b8ac4801208035090819788068080101f1dcac8802e1a6d9c001a0801a2d069128824aa9589400b62262e8009447b8f0007a8a23e4001004335c009813d7ec00b808042c5019df48108255fcc002a8d7db800120800b231625f4800e15e318002408057a9015910804608004d50074c4803202d520005a0662b400461fd2200068080312d015fd0804c08547b7000048800648e2a40074084dad10001cc819c08001eb00bcf482d87144540004080024102910c80266efdc80006ab740c001009f9c0900000c802624533000ac0800f3104b7c88254bade7000283606000014080020936d198801658ed5c001e0803c350050108074080071f44a53880060801319061dfc8030,
  0x82c13b0000d080400719100026035e1c0090262ea400c47bbe5c006c386844000c67d9640078097be40012080240b001638808c080438d006b00800c0abec80054020b40000622cf7c005e0801615049d2880440a9c700030080010f080023303e0310022996cb400c2099c6801d208000490800097031dad00f00812ee70009b4802c080139f2ea624815001d2e401f80803af300164c8192080cbff003368818608d7f030000148052080e7fb0010388020080124703467880040afbc0000c0801d89166098803205ef4c0058080078d5ba0ac8066080036d1a88a8805c0520900028080006b0800611060e41005a080063d00be448008019fb40058080028300d2fc805a058fc8001a0863f2f000044809477376c01b606801000a20803c53000f24807a0809a13000238803c080205f000920802e08000670c0e04820a08052a502e5f080d408025ab00c6c88078080015b071378806c,
  0x800841001db08046080022325f3148012bd32a000200803e87000820800a322ddc004e2f7870004a03841c001c09e0ac0008b9460400a001b5dc009c0282fc001208008530b200880660802dd30010bc800608017770023a0804a059edc002210be280032044d5c00a20dc46002b6376df4004e09e89800ba83abc401c21939e0001408052ab00d198804808e733500002880340806d25003e40802a080191b001d04804a11fe280052089d9df00003c811a08298ff000d8080f806f95000360d59a4002e08024430084a8801e080a24700021c80361b2be0005a0fc02400260801e4f023c208096080a3d50008cc802e08062db001bd88032080146b02e76c83d0cad31c000e0807781003c3880780a8328000a08000e90aa7b480180805a0d006c54802a32e110000e01f6ac0090427bbc003a27ccc002d8,
  0x1d41806e008c48a9000068802408003f5006430801c26fe380038187ee8000608002a50e6bb480dc0803aa50005ac8008145b4c005a3200800034080446501f99880440215f0001c08005fb295e78803002275800240268b000da087ecdf000094800a08009350098e880260432c400b80800655011424800e0800aab0aae70802208113890004d48032080430700b198821a08002e70fd9bc817411177400020802353008768803a10000176685d48558080003508d1bc80680800b150090d4800a08003470b4cc0805002fde000060b8eac00120800557019010800c0800101080019123c5a9000a080010702a8dc800e025178002209e484008c0819d0500029c804202337800100800a674fb1688044080172301f0a0805208016e51276a480661239900042038a9c017608025b1010b4080241d04b80010080004f05ebd880440a60b03000010805a080184d00ebc480fc23c44401aa,
  0x96bc4001a04a810001227296c0012032758000c081ba7f00013080e8080066500edc080b0080229d000820803608002956ca0648046080016f0c043880241d42a000aa080de2900292c8040559c14001a219328006405c2b0006e10e1cc00764c6668003c08019970018f08050080035f00c3b0802a0dbe840064084753d00003c800208207df0011f08042046844002a0203c805b603015c01ec08030290006b480960ccb580012080024b008664801e08039b3004518803e0840e910003dc801208132d9000298801e030284001c0e8f4400a8087aec0048080195100f1a480200816fc9000bd48024074794005aceaf28000a080165500176480860898a13000038800c0de4c0003007156000644cb1380006080224b000d8c800e1c4110002e01c824009808001c1007f6c8076891dc800b608005cf2cb5dc812a,
  0x129574008208021350097c880425785140062607270003c08010f303d31880040801fa5012f30800606cc240050b6276c007008091ed00efc483203c961400400efeec002c76c18c002a0800d8506e43880463ad694002006ba2c0042080361100a4488028506a78001e08008e9161f1c8128081bb5d0008b4819e02b4f00316261a8c000e0828b7d000598800a026e2c000208001af1cbd70809c08f0e23000028806408000f102c7908030378d5000c0465690002622d7140004083d3cd0004d481d608026dd001570813e08003df17f2dc803008bfb610000a481781fd3ac001804c584004a135260004cbab02800380a0bc8001c0800b03275760821c11173801500fe56800063a1f94001408002ef04046c80580800b3f029154801a0d0fd00130da17b000b606b5cc00b208057b5000840834e,
  0x3eacf00006080055121ef4c805607d73800040801367151dd0800e080058f6592ac803a052260021c1f0f6801d60801d9f008da4801208114710035f8803608795f100005c801208002f903630880040800293040d40801409a2380010080003570ab98804e0385ec001e0800bc34a1ae08068187150008403a89802ee02cc7400587813d400060800fa30428d08054c417480044080000b217f00813e7d58ec00240808f4b00250c809a11bff8003807434800640801ba7002af0800608009050033cc80542bbe4c005a088188002601c604009c08001fd00a90c80cc034784015685432000b85d1b90005005c5700070080003d080004f042091001e080010f07263c802a0800eb7669a208012080bd0d0005dc80120801855026388802c0801085003c8080461626cc003c08006650077f4815c080011b080062300d05d021e01d4f802f8220518003e,
  0x805a9501310c8018080034768591c8006081c439000158802a0800281009754803406c474000825a06c00180b04bc004008017ff07acac80569a1a20000608000d3030d54805a0800757005e60805808000a703bcd083240adbf80206080c2ff0001cc82d008000b302cfec8156080085d3ef390803001eeb0005e1091c40038080ad05008764800a0c5c10000c808cf8003808001b10cad98804608007510233648014089041300010c807824c71c00344d92d400180530dc001a318968000c02cf20001e08152a5002f548052080077906a98080180863e41000030802a08006530c5c4c802c53d6c40222080048100532081264245ec00d688c1e800ae08114c50001ec83146f8d4400dc37f88401d602378000180828a11000070801c08026c90fc888801208708a900003c804402f824001008010730056348008080041937d644803c08182c90016f4800a,
  0x1700f40086070138009c08002c500f26080100d2cc000b008176f30003208012080076d07fb7480220882a80014162190001603d5240030802bb400140cabc40172beea9804760801633004a6c80061d2540000408000c7730158804ac6df340174080d12d00026c801608079cf000270802a0e7a4400ba080023b0afde8810e3e010c002a041808003808023c505c228801e243494004608456d9000120810a080136700a72c8024080172300b98c8034080b0cf004c448024254cc400023cf730001808010e705b9608004082878002c4a5700004e080018500a5dc805807ef0c01620807dbf011d90806e08a784024403962400120800047080011905e219002a21b16c009c08b5331000024819e080933d001320839e08060370184948016133788000c082892d000060804206828c00182ae2ec000608000d3080010f250021006e,
  0x890247000118803a08851e900002480028e9bd000160805a5b011fac8002080009d06b140804c082ccc9000258803e0c80d0d000004805810f5cc00780824f3d000e4c806c0707f40032aaca70003c05e2c8008e06354c008a0801a110428b8803208023a7000e0c80a2cb3e00021a08075f50002ac80f00c92940066080001308000a30c53a10026080394d00d1e480ba94c420007e08002650ac9cc80540800aa908422c80180f86cc012c0801b4f03af4c806008012cd002a1480f60802597024338824c080406702173080b8080013da40580805a0800a3d0024fc80120560b800720808333008004803c0822c750003e480868ca5c000880805ba3000270801a080ae2300503c80225e54f8005a05b8e40026080028302261880a2080074b002e9c80a61125d80144034320003ca5838800ae116a9c001e235110007808001b7024f6080f2b7fc64005408018fd00586480b8,
  0x862e40024080058126a19c8076080095f027c48829a08003370168cc800e080c0bb006cc880460983340042b9f4780008080105101386880460dc74c0002081e4e5000518801e0802ab9000b0c80a00801a2d07c98c8108086750500011483c21194c800040800025064440802c0c2bd8003408000c572fd808048080073728d5b08014081e9f5000088801c080004309cf9080c6080015d08005d501a13d004a0e28d0000c08001191fee08801283dd4c002a08009f50021e0812c0802965004958829a0ad78c007808047dd0029cc802a08002a501201080240800f67001ad8804c08410a1000090808605782c0070080274d002454804eb6980800b408000677c6d4080740800239011c68800a04398c01320800053080022302d5a1000e0804f87003ae480303122ec01cc0800a8100285c80f8080089b02c4ac804e08024d9016b40800c0800b5165b328800401dbe000da080081500c6bc80ac0809f95002bec84040800da3018e448012,
  0xd3ab24000c0f9f4c0046080008308002ab0be50100180833547000210801408caf8000a01e0e400aa0801933006ac084601c6c80013e08008591cc5e4804e0802d4908c2f8804814c358006c99a200000c080003d052f98c01e08002dd02c154800208076df004b58800a080765500db84803c080024b17d5ac803604d250000e080115f003de4804e0800d0f0bace880340801fd3004230806e080071f02225c809c080242907037c8052603d08003002506800a2080015b00ae9c8032080001f14131081201e1eb000ae08011273139b4814a0b98a00028080039786a4b080080e4ac000280800065080025709c9f1003013e270002c0800c5b0019e8805a08015830039ac81fe080010708004d502996902b0080238301ccc8803627bb1401a002c3e400169308d0006c3957d8003c47f4000032080022302478480042e5eac0024c5cf4c006649d880002a0804b1f000dbc8050,
  0x81216d00403880680802a2f000b48809c0805c33007b2080461b6ffc0084a5822c008c16daa4002e0807aa50012a880482b7f2800864723e4000426cf0400ea080008308ef2081101528000202080e8af002afc8282080006108001fd27c799005a020db40002080055d07cfc08012080009708000ad09ce3d002a01d3c8003408000530545a0800e107464005e0b18b80002bbf2ac00a608025ab000ca883b61d356c003a3e82d80020da9878005a1760240004c58fa40008080100f003c948048079a24001c15fb6400a253dfc0011605fbc400fa0800a616020a080f80801d6900163080de12b4f400ac2d0414019422df0c003c08005a70b240c80280801051003e04803c08a414900009c801a082e345000680800a0801591154824800608155d50001e0801e089634016a03d85001f0080161527ee50803203411400b4,
  0x836ec90000d0806c0802afb09e5488004080361100255080960800115278064822208000bf012a20803c080042d00ebc880321811a4000a80c19000080eab600024080410b00f78880780376d8005a32047c0072254b9001d20800305007eb48168080826f0014ac81e60801cb7036510807a0820d110002a480120963e8003c08002f90638808030199d6000160800dd534a904803c08001df0545c4800c0801b37002c948114080512302049c8072080078d03dcf88062082521d00008c80460801da500e268800c0801faf0f5f708056081a023000754802a080004908000a70bbfd1001234dccc001608002e703e3a0813429d7d8016227df04006c026e1c053460b67400d8168c340016080058120ccb880aa08004cf04af9c801808006f7122cd4801c08418f30000cc802408152a1000324802a8d450000181494f0008a13bc240012081202b000528800208001cf01a5fc806a080443b0492c0800c,
  0x80118d0cdb008036181fbc007278093000060804b43001614801a1e151000460800e9b007e0c84520251c0025005bce0008c0b36d8001208001cf705f948034a7def40024082450b00039c802c948764009c0803cdf0008b480c017a67400040801583032a0c801e080006508000df0e256100d808028bd000870801208002f5014664802403981c00187d4da400a208025b1000690808a083621b000144801e0bc580001a080175d00694c80300800bfb082544802a1ec0e800ea084f7403ac08017e1010bcc803c139b8402c601dbb8002a08000a71b68a4800a1800005991b00808602020400040801885054564802a0800be1005028801811ee180006a70db4000808168c5001ccc802408007c900be6c801008000c704806c803208001fd080020900938102100ef8a000d60b85e40096bcdf4800080801541143f488046080031302af6c802c0348040012,
  0x800ae701d92880260800b2900d8a4804608022db005dc08012b014d403d403b8c400842efacc00047de9740032080014b4f7f808024035ae80072080033702551480ae08063ef0002c8807008007730054d8847c082dbcb0003a080880801f9d0024f08012084629b000114802a036b88001201c104000208004ff0056b08010080002908001bba74451007215a83c002c11bd3c0036080121d4040a8801256c7dc00182594a4003a089d1ef00006080625b9a14006c08002b302be14800408054c500041480aa0801145019c7880282056f8032c08f521900004080b40800e7125cd9882703d743800fc080a793001900800404c3f80036080222b0014c480a2170958004a080d1400d88110640012095bd61000020806610becc00340804d41002064801a032c480018082d4c70002d8802e0800b150329f4804201c9680096101c7c00180800119080081500d5e50006,
  0x800107080018d00e8e1002c0803509001bc8803a0810b2f00012c80c84068ac00a208050770007008102080644f00233c80dc08003558cadd4802c0801565199b7c802808ba76700006c804408005fb919e64800a0fa20000063391ec0054081293b000b4c801208000a301e1688054080050913758085940804bad00d99880e608006172b4ffc808a08001190872f880400802beb0018a880a40802f51011090800408001df20704880140800b5701cd808006ba1dec000a172da00060146be0001e0802221003f3c806e07fac800e4033bc0011a0b97a40028080011529286c803608f819d00003080060864c790001bc800e080022305a83880400801271053d48808008000d30bbc8881600a528800d408cd507000040833c083856f00068880c4085e3690000c0801a07fdec01260800e3b13b4c0800c063cb8007c080263b009c308062080060d0146ec80582255c400a2080309501e888807e06bf04005a08001c12281388018,
  0x37a8c002a7a050000a00815c31001d4080600800821ca95008078080114500183081401551b000160800a7513608c80620804db100c2e08072447a2402580800eb10016ac803c0309c40034080040934134c80ae0800bdd234930805c63c928004608a8f40026080489700224080060881e830001248010d304dc0020082245d000a0c823208f3c9700003081d60812fb300021482200801eef0007d4806e0801bc51183188004080078b3bb560801403240800282466d8003016a8c801ce0805a4d028f5c80560812800112158064000c0809a0f00789c805602e978000403dbf0005a0801f9900ea0c8038bb35dc006408059db00bd24803e0802441053828827c080112d0984d081c80808465001ba0803008056b1003140803a08044ad00567c801e08001fd03cc30801408002874fd878802218fabc00d81c4d3c00840810675000144803808018710040f480de080018504114080d0,
  0x800ceb10b5d080020782b4000a397cc800620801ef7009b148276212b18008205607c0054021294008c08025cf0046c48198081391300271c8078427654006a0d5c90005c042248000c080431f0189e0801008014b7004f80805c0b150800280800517002b9880b4032190001808000e508001372735a100441a76f8001c4ca22000180800c8900acb0803608008efa7db3480241c341c004e08002ef00fba0806c01d358001e4153d4004e08032f90010b0810e023ae40176080015d00bb28824c080082300bb30805a044f84005e0801c3d0c16e08038bb2d3000a00806d27005cd08194ca1758006a1802f4002a08e340b000060805c24990800280800f5b0032e8800e080040703aa3c802a448568000a080001108004cd351205007a22cd2000880800a850191108036080038b0043a4804401cc6400b808005110073bc827608009252010008056,
  0x80189d011bbc8048080788300db9c800e081c339000088803c104a10006a0801e3d02c5ec8036080368f0005d080e00804f67005dd0811208007c300237c821e08001750dc2108078080013d0847408402142ae40040051c24001a8f351800160801e2b001c2c80308ee144003e20df8000529e5b84006202502800960805cc301f31c803006269c000a1ae938007208005b30e7ad480060808db500c46880540800a4900a260804e080092b00ce648030080103d001824808409780f100000c8032080079f021ed88028080095f0042d880381fadf8016802ba0802583d3c28009c080c3070007008018020f90028c0807a23008fe8804e03972c028a080a24d00963880fc136cd0000a08000610f69b480142bf28c0070026c1c00200817d710002b4802e09a6c8001208011c50692048050083815f00021480040412a4000694ba8000060209ac0042,
  0x205a840006760fb8001c785c70000c1fc33800380806073002ff8816808a72800ee13cfbc01c4080023904ec6483d8084cb65000304815008007d3005b04800408004c7004c5c80860245f0000a081b10f0000fc802a08055670016f8800255868c00b2245f400036350d8400240800a85001eb4803262b1c8006408000713058e0800c03d368005c0803e23003490804688dea400080809b77000efc80100cbb5c00740851ad5000044803003aeac00ee7d7f300090080430f02aed0831208521f500003c826004262c00f4080050900744c80b63e6d28005808001192e552880140806c2b00068080120801183099afc80040801c7317b76480a4025f4c0028080092500804c809c08c3379000084809e080768500530880520801cb701d7b48038039e54005e0807aa100f228801a08006a112c5b4809a497bb000620421cc0024080003d080007f15d37d0028,
  0x80131900cc288022080211307b29480180800f0d024fb48024080009d08001610446f50014080a295000f5c8016d41d6800260800419008c6c80480823959000064814e0808a19009a5080249f508801f408014bd00a1e080041288c80072053fdc00140c4bd4001e08000a70184f080420845415000274800408011f50021cc807e081d3cf000498801e03b3640086bc52800064080031310b58882660815e4700187c817a08012fd1b20d881fe106f6c004608004250077108044058088002e08001eb0097148036080eeab000de0800c6909d800180800aab4a5068802c080a56d001e80806609912402580800a8134e52c819208008c3017fe080be08c33950000248002438d60000a080b03f0017dc800e7e7ff0000401f1e8002441a7e0004857945000660a80b3d00000c80a208003971c1340806c080202d0a1da880e4d1f2e0000c0800c83017448801a07735c005a08c909b0000208096,
  0x802a5f08a82c800c05aaac00460801537068310802008008150d15f080720beb94001808004b1006754804c62829c00380b24ec0006083c4810000c8803c0800af3058750800c020728002a08001eb08003350159ed0054b2b2e401d202b24800cc080020908004490083a100c80d2d90007c0801a9301375880620800481022f248136080297500106880501c1b2800dc08000f10a587080de08018ad00a28480f607363802a80801da500186880242d4db0001e492f9400180803bd7000434803c0c4304000a083da8002a08012c1044ebc80140800133080076d01453d00940ea15c001a0800137319e408082c6c2ac0102253218021e0aec4c017a08001df0254d88010080551b007d888006080010f04bedc80742ac614005811057400320af6600010080002b082ec0810a080013708003b30279d5012c0939edd000014817e25ca58004808051b901987881a408008f500af808014,
  0x1ba36000402f952000322e0fc400180801c0902dd7c80be080064d008a30827e0b811403cc06c5a40016080a7570001b0800e080b567008a1c800a08003551e4260806808007db110090802a080e2430002b48046048c9000b432896800300859929000048801e58818c00620e3e18000408007550c3a20806e08c722500001c8168038cec013e123c080034571470003c080040717ac48811c047c6000780f899000160801dc50201fc800e023d28003a2776a40012069a5000144d069800820801d69006414800c02edf400300800335080033d009c55005a36922800cc081f69d000ea082040800edb015108815c080001f08000651a0e2100480801ddb0748b0804a50c384008a0865b800c60822f0900017c80360801127002dd080a008011c5042e1081c203921c006008001af00adac8020080062f002894808203e3e8008c0d9b50004e,
  0x808fad00b4488026080016100bdc48034080033d01554c804808e43e900002480560819c5b00011880b8078be8060e03287c01900c7be40038478e34001262b5e800222c91b4002008298610003ec80cc0802141000d3c8082044568005a086e57900008480060546d80036522b1c0038208c4c007e080ec4d0018108034238b4800020800edb002c3c8010080158304b5dc800c4f0a94004e02fa30004a0801df900229480ba087028006408e62000201d0c60001202065c007808044510004c4801608ac591000060803e08000a704cebc80e223b860000e34c1e400607216cc005408011fb0266d480420674a800f058a8b80096080004908001cd0361650250083df9d000174801e09121fb0000308084072168002408035bd04f560801808003053b62b0806c08001cd0149e88014080a0ab0098f0800a04bcb4003c48651c0002,
  0x3c840004201fd040074050b34063c08006fb00508c806c13894c02820800943b6738080580800e090aec3080021f2d7c000408016330dde2c8012084bf890002a0801208006cd90e304804448dd9c005208002b3110c108012080722f001674800608a9600006087f22b00003c80c00800d01012414807845738c0032a70cc0000c177ad8001008018a70cf55880508cce1800220dddb40024080476f0340bc801e08011d726c820806208005db22975c829e080045d06a6e0818808fc5002701fff7000d806400000b2056754000609f1b0001e08001b71089cc805a2c8e6000080806ac90011f080c4133938006e0802543007c1c801008004ff00708c811408031210578dc801808007b50128948008064cf40012078c8000161164b40012080070907e450802c52b4e8000a077d3c00bc4353c400d208091270097788028,
  0x80299b00348081080806217000750853603cb6c004814e90c00847e51c4007001a94c0030425cdc006c0800f29001dc4803e079528002a28c37c00287300bc005618f8a8002808009d992ad388048080c173001698801eccd104000c0801a2103da1c80180827cbb0006e4801a0c3130009a0806efb01b18c802a0800a610408a88048080099b004e18804408000c107931080165bc59c00266119f80036084d95100032c805419c1740022080016742f480851208000e32f9edc832e08002650800377017401001a047edc00041a193c0008063944008a08092c30069a080a2080095907384480b408015bb0e3b04802a3b626000100800139080049302238100181048500018dc0c20001e0826777000d74800e0800d870029c8811e15afd4000c08471b90000b48030055c2c0002082f0290005f0804e0803a79002884806a0ebc200012395c34001e,
  0x2d2b1800180800e5d003ec880661e1f1c003608036af004ea0802808000a30800241023071003c0936d80024080004714f49080a8080060d006480841a08003a112f6e48420080074f08651481b008011c523472c801808006a100a134801a9664280004080156b054540801a080143b0021d480300c8371f0000048016067980004a08092ad000bd480360800dff3cb080800408000bf08001fd04d1d9004e06677400020904705000038803c08598c700022080062473b400060b3e280024081070f000500804e35fd1400180810bbf000134801e6649b8001c08001d321624080180802b0002c155a58002a08d13fb00008c80180801fff104504802408663d3000104800c081647100010c8048063914001c2f859c002a31ff98002c157c60006001d720006c082a980006029d3400a20802c41001fb8800c081297f0002e08030100002916738080300800ed525c1e08228038b300028,
  0x80944b0002c4800613d7f0003209226400109b3ed4000608d540001205f31c001e09df20001e08029ab0058ec806608018350d27f8804e08049d301c95c8020082a14041e03e7c00236080051100e45c80283d910400320806ceb00faa080280e8ad000720873fc90000e48018052614002a08013df240e2880120800a99553cbc8072084a20001a0800859001fb48006080008b08000b303f92100180ac27000220800fe90117cc801a0bbc48003402f490000808000ef011f00800608d2a3f00004c8046019c68000e0800e17164a1c8088080040732d9cc80c20800259224b18817e080010f0800313034f454122080098915902882e20252a403ea08ab60001c029d7800180d495800300808d710008e8800e6bbbdc0046080017b0800185082891001409bacf7000008804008002a5089028805c1431100028081ecc7000b40804a0cdac49000004804e3985900024,
  0x8930e5000074802e08140db002238805094f0e8001601f44c002a0801247001188805a0215040012080521f00102080326c8104000a08487cd000048803808007cf9e9f18802402bc70002e0800acf0259a4808018f1fc009a080014b02cbe08030080187f03f48080da0800977d9c9dc80040808b5d013e24808c08005152c7afc80dc03245402900807a1500dce481bc080007f080048101e8cd00602837e400160537f0005c1c9798002e080052918aadc8006080023932e1d080d205f2ec002408000830800133035f3500a8080177b0030cc80060802d1d002358807e08233c30010a4813a080037713d31880d2084e92900003481b60803a5b000a888082080546d0004148008080075100382c801c080130d12bfac801808008bf00357c800608003b31b1800800c0800bf5001608808c0800107080017b02b7510096080139f00238c803a4b63300054080010101f668806040e8e8000c02c3d00002028dbc001e11ad90000a,
  0x7846400de7b8c380042080009dbf5fcc83a608003b304ca5880c60bafe4007e080276d011340800208211a9000604801e0800407080052f00820100480a4a9490000108046451b0c007a159610001e080116900193480b20800c61014670805c0806bef0043b8813e5d7bac001c050eec001e31fc6800480805f27006138800602e134002c0f17e400100813d0b002bbc812813339c055629dc18000c08075bb010980808c0801609005af88024080020b01d3e080100800137080035501a101002678934c000c0dbeec003a7bd218007a0808c8f004c9c801210f3f00094080035f009b28802061d7880010516e280048080003b080004755c1e9008408086750014708020263990001c4ac238009c080169f0015c0818602076c020c080089f17720c800a17c05801c40a8c8000420647e404360801fe1003ff0805601e3f400360808b070042088042,
  0x517a1c002608014bd003b788016485eec00267416a0001008066c5000240801a1c347400120807fcf0002d8801e01c33400c4081c4a5001854802a4af1f0004a0811a5f0002ec81e408042c50093fc8066c7b168000803ff58003c025d2000180805585001190802e07afac003608038d500130880141203800034080017b00da58801a0613dc001c080c1010068048006471de000380803c2901bcb0800c0805c51000dd88016043824002c08007f7004d8c81aa770a4001d204be4c002a08956e300001882940e0ca001ce080195b00348c8288080014b02946c80480801ee3028efc80240800a97007044802c080b53f0086a4801814e42c00240692240006086a49f000140802201f7f4001a080000d080001d6aeb1900301376d800520800067080016715a02d00e60765e8000a0800b9900ed6c807a115250009c10aa58006a08000fb0de00c8008,
  0x80067925e41880465a7bb40024075714009008124b100413480fc3e823c00da0aabdbf0000088100020b0801fa08ba48500004c82b2020650006a08005118c373c800230aaa80012080228509421480709e5bfc00b0080003d1613148028080098f11b92c80989cea8c000a0800c5b3e4180803e0800053080076103d06d0016367db80018080038b03c82880420266f4002408139db0000b4807a73abd800120f2e54001608671e90001f8800c08004694cf38080c80801697000c50829a049da4011204798801e8037ef800700802e0700097880600dd47800300800acf85e2b8806897fcb80058080010fc16b78802a152acc0074080a41d00048480220804cf3007458801a9feefc007e080c757007598809a23c4e4005c109744028c080029508004d5014e8d0008074cd4004012e43c00aa09bdb000e269cbac02ba07b068006a,
  0x952e0000480800a1f01bb10834e081297d0001bc803608028bd01ec18803c0800ddb14ba70803802c6800088085727100003080140831e29000058801206d49c002e08057d1008c5880203d8b780018080016f0bf7b884cc066fc0002608004cd248524802a03b120001010002b305310080d80853dc100027080380809f230006e0801e08005510fdd5480480802fb304f0b48012080224b0a0ff08036c493e4005e080033b06d068800c080116f1c40d080084730200042080023b05225c808a07fc18007808b2c8b00009882ec0800e35065040801227c384001a080f17b0006c8804c0c783000140800347004538803a08006b901038c804a13b5600042c5299c008207a2080042080166f000ccc8006089238001408007550344e0806608011d11077448034080383300339c801a05a758003a39828c0060080ba2500926480e4085aa39000054800235f618003c09b300015c,
  0x8015d700a638803e080116f00cd0c8196ba75c001bc080037702b008804e08026c302e074808a37b018003009a86f700001880240800c9d0132f0800808017bf001ca08030075d0000722201a4003c08236c3000074803a14e110000808490cd0000a0801808035d5000890802e0800a8b001914806e0c35c800de08000d3150904809c080032b13956480f0080565d00a21484560800ffd01f8b88024320ab00010081d1e30011d0804e080040700c1ec804a7554a000100805ed9016380802002c74004080815ae10000d080120814c8d00026c800a080329f005c5880080803d43057368800a080142100da048006080334101282880180707e8001ebe59840018229a7c01020234d80012050a24006808060f5008d748052080048102613080301c41f0000c08181f10000a8805408078590003f0800c0834bd7000078800854c958004608000e90800493011fdd002402aa2c00628e52900058,
  0x800b5100327c808ab7c0d800080803ca7000758800408059e3021630809604a5140006ceab58008690597400040800ce50071dc805008071690003448004084078700024c80bc0801b7f025d8c805208003cb0048608006080a8c1008664801e08017770311e8804a0801f390128b480429296c0001e269f2c000a08060d9000810806608001df381ef4806e029f180384082dd91000640845008005bf21cce0801214474c001c08001af8ffd5480ae056f2800727e6c6c006e0aab12b000008803c348a100042080179f1dfdf480460802f57002be080ae20f424001e188088001e0802eb1001f148060022194002c0808a2300ce2480060801a4d015d78803a080038b560c04801e08007d3002f88801208002c5b29cec809e089bffb0000988034080033598e1d0815e0800d8d001b9480ea080037312856080b208000dfb4555c81400800ed1002834815a23bde80066081499900111c801e08002598fd900800c,
  0x81d6ed000d14800c080015d014334800c032f9400bc097b44001808000ad08001eb1f8b45003a080351700feb8803c09bf7000140801c19047cd8808a080098500184c803c184a8400180c89adf000004805e091890009803f200024613bf44002e01fed8034a0801a69033874801608059f50002b8803c08001af0ad0a0816ab2efac01aa080092b05b1a88018080097700722880100801c8d0020588014874c40002a1129cc00160802a6b0c0b408018080074f02e05080a40802c2f0030088024080147500d300801005b32000120800e7501a49c80429f87a8000c0800e5701c3e080540800053080009d96595900141002d000300a4770001201c35400580793d40054080048b0033fc812c5ba064000c080251306ceac80600803857008bec80540d7a6c001e570ba002420a20dc00d20bb86803660c4632d000004821a08003376f06a880aa0800083035c3c8004,
  0x343840028081006100165c801a08088430133e880040800ae53d2240800e0350a40006080083f02b888800608051a7036cd4802423648c004008007cf27138c8044020024003a50c328003e43171c00709da604008ab17b180092080e9a10004348070080043f00b3c482ded7eaf801bc08000a708000ef0278e103540800e87020378803c080005905780080580800a8100ae30807808038350250e0802c08005510332c88058bc10d800a20ee644000c080044f097f448006139e3000180807f39003540805608058a9000604801e6426e8000a0623f40002038fc0001004bea0008c0800133080035502f4990028098dd80006080098fa9efe480680804de1000bfc8004185b74012e61ed18004659a84c039208004cd696008801008b8ba9000018806208002e7082e04800c082841d00067480c60801ea10038c08058027ab000de080f4990018fc805a08054410016e08006,
  0x8f671001140804bb5038c98822808003cb0654388282080119b07190c8114272b1c000408007130419ac8030081237f000864806608272800420840f6300003c802a08001eb00a7a080262805dc00660804087054908802e0939fcd00000c80207e84ac007001fb9c002a0801b250169988042225dbc00120464d0000e0800bcf06f484801008042dd01c38c800c08001fd1cb11480aa01dd5800b20800419266f64804a03e8d0005208001cf0800493008a2500540800a39007c5c800e08d998001208de99d000064804604c8d80086080008b01c97c80760804325000a2080de056c04015c08003711a439c80aa24f5d803fa0801f9d000fb481b60780a8001a32627c001c080021d01eb348006056dc0002008000b30262008012080612d008b0480100213fc00267856b00030088bd87000050813694014c00440c0db6f00000480a218e138004e08190d30001c48078,
  0x800bb90058e880340843c09000090801208004cf014f648002080058f010ef8804c094ce37000030800e08118210006dc803a08000a3b29bc0800c08036110016c8801e03abfc00781c01f4000608002831b0e708048080009d080014b13bd21004808008bf8957d0804412cb680076080015d3a644c811408017cb00fa44801a0ea10000340334080014063b300046b1861c0038464a8c0036953ab800646ede40001e080082106d02c81680801ae3042624822268d7500360080ed110006f080f007eed0001257c984002608002e70800e080066bef24000608004815d3838801208178430000c4806640dfa8004e080d4f5001f3c80240802bcd00429480041a9f34000608375890001208008091febb00001080704a93700038200080001c080c3170006a8804a08155d5000d3c80ac02e614000814e30c01ce6899b0004e0801a7d003b6c8052033a500050,
  0x8011e701ce60801a4a430400120803ee10008c8802a08002d712091c807c0802ccb001ac483840a51b4f00000c811404158c000e9464f0005e081f90100045c805a0800b6507014080840802683000bb8802032ffa800340804f490050708008082241d0000808060080115f04c9408064d01898007801fd580014080051b04552080b408003a11c09b88064080015108001610aebd1024622f77c000e139e2800360203bc00340800d810f7bfc80680800a49715e4c803c08018eb023a5c801008018d70040ec800807a284007c158424001430b1c4001e02a9200048083c90003c221df80010080023b4ee05880da04de9402460819edf00011882a6080703900f83c807008075a100182480260c088000400800c5f42d50080320806ffd0038ec800a7134a8000c2b1df0001e0800e5709e22c805a08000c708001af11d481005008068ef0002e080944507f801821af44400de,
  0x404b8003c08032ad0067508072071b8c003208089b30046488016080169700600c8026080136d2205d080340863f610000d8800e0828aa7000074803603c5800076080b06900201c807a042ce0007e080059900ffbc80786f514c002202901002060801a6b003fac8144a5b95c002208117ad002e38802408206f90011108012080095933675c80140801885091d4482fe0801bd70024d8809608107f90050c4809040772400c808009f52c0b1c80820800aed02437882600b8da800301fe14800040801c2d0081008038022850000c1acf480096d6a984003c080023b008714802208001e7467430803008919001f208013490afd34805ac5ef68000e028354007808111df0001c480220f64680032a9094c00180c4bc4001c0801acf000a8c81f4080120d146a2c807c082329f00008480680806a6900027480420ad078007c08001b10ff570801e0800e5d001c1480ba,
  0x23f214001805d384004808011831c3c14800608000a304a1f0802a08028f7024e7c80020802ff9001b28809a0806e890006b481e0ca61dc000c080018ddbc5f4800201d608000c080033785571080060800b2900382c806c080038b17dfac8082080230b009be880de077cf4002a080060d0ef4188024082fc93000090801a080043f08005f3005ac500300cb9fc007e08001c10854c080de0801159017354835a241310034ed8c1dc005a098900001008017270010e080980268100024080035b01ca18804613df34001808400bb00008480320800a1f044128803a2c5d1c007208002a56b1d508024080138720c7188084057060000808003a10c26508016092424001408001bb7cf58c80520802c9f0175f881dc08605890000a080220804d8d02460c85f0093ee4000408009f7005ae4801808006f777811c807e1529280014b0fd2000340801645001ab8805c08014e70037c08030cd05a0001c,
  0x80028d0629a480124da940001c1a9aa8004a090b53900001c800a0806df700036080c80800aab008b90803a080a9310006cc80020802d1d001438806c08000a30800191025301001e03857c005808108af0004a480420809fe500021080aa080092500ec14807208005ab08005bf0031b90034080042d1059f0805044fc5000480800ce31103c080700dcfe000c808b3f0002408003e51e3ef880a203a9b401741ca7ac00420841ccf0000c880220809e470001748042080022d23faf0801204278c002c07d5ac03a2c5095001b4080cc59001938815e32d1dc00540daf4400bebbfc68001208006fd6971ac8014083db5f0003ac804e1200e000346107880032c659e4000a08363a10003c080300a4b20001809f7b00060080004908000fb04a251000e0821b5d0007b481b608001390254188004100003532a06080921be50402dc080030100d2c482ec08031f701278c803c0a5a14006c,
  0x8062e9000b508060044a70003090db100004080028d9b5ea880260a0834002a38b3180030071f9800d6046374023604b5f0017a0afe6403e408004d500e054801e04db1800182bfdf800220800d2b7b5b5c803059e14c0012080007108000c109bb21002a0822a87000b7c817608073030045e080f4080293f0376c88002bf3a4c000a08027c5000d208020080f403000260800606b674002208000e9087d508002080607300ac5480400800da306a4f480060802dc700b580803255004c0022084b95f000228806e0220b4007c765d5c00f00957b9500000c800203a820026248243c00f0080f8050002f483a8080857b0003848002080021d883e28804208004bd03f20c801808154b70000ac80062988b8000c080621d002ad080580cd3e00060080069d007fe08186080070901cd1c800681733800260800727020b9c800c0801393057a6c80be088e4cb0000788002,
  0x80035f00d600802e0801bef046b24803806202c002410f48c005a080031d1a1d28802208004cd08005770032f500f0082527d0002f4801e0801d1b1bba1880cc0411c001640813c7500369881c04befe801ca03172c00cc0232fc000a08075b5001c6881ac0805a5b001c608048080137b009490820e0800713014c94800e3afcd80090117ef800040800397007a1080140805227003a5880a6080033d0055bc806e035720000a3ad4cc000c0807cd5000e4c804a080187f0f81e0800431add8000e08000f1097c6c80104c15ec00b00800a7b0018d4804c51b4cc03720811225000cc083620a76a400a60801c99003c308114027ee801020530f40050084bdc900028480060804be300284880287e400800620813d830001fc8010848cac000608005f30529f8803808893630000c8801c376890004a0820647000274803408d999700006c800608004d531db98800e090e2c001e,
  0x4c48a0004631ff5c0014c41bf40084080afb7009524800a1c31d0008608009fd02f87c80420808f9f00bcc082f836fc900110033d7000ac33d18804e20800043080011506d8f5000408ca0c002a08022850062e8800808a308007c08016c31cd250802603983c00a0080003d2afc9c804a084b17f000250803a0e15f4000c08018ad00435c80120801b65005b2080260800b1103979c801684efe800563b4844002402f6b40024624c74002a360de800707cc848001408110bd0001f081fc0897c2b00004881b806b15800fa01b75c02f60816d2f0002a8802a07099c004609dba99000018806c0802f4100c030803624bf3400060800e0900c0a880260800e211bc98c809a02da9800624af3e4001c2c07b40002080046900b6a8800c0800869002ec08058080009706153080020cba8c016808006f10b399c800c08009f5093fec8012,
  0x125448010e080d711001d948008180000508000adbce21d0030081869500025c807207d8b8001e080016f7e5294802a08007eb3bcbe880b80806a9100b05882ea067a4400540800a9f01dec4801608009c709f24080200800641009400801006b160002a05f6040120087c00f0000548020080189d002c7480cc386824009c0805c8700d5d480c60804b4900445081ec07d8e8005e0800f4d01aae4802c08034630662cc804008024fb01124480300807edf00c0e480d4080006b080010f05adcd0006080145928c630800a084b9400180803ebf0007a4801a08004eb02c4888028080046900e0b8802a180f9c00081c31cc004c3a0a9400b4080004912afa4806c0ce604058a080463900d2c880121496e4001e0857fe5000178802e080013d08001cf029f3500065e8d50002c06f0e8008a087e3c500002c803a0805fd502067080a82377e0005a1ab50c000ca929b4002a08003d104e30080a204620c000e,
  0x7ebef400160e7ed0005002a770000a42f69c005a131bc8004408007d32d0c80802a0801b7f000d0480a801ba6c00c60802f4505ecf082f2d03b84001208009250a0cf8822449c40001aeac908c007a0244f00066080775900427480fc0801e170a4494807c0806c9b00e16c801804ad0c001208000d32752e0804808c0eb7000030807a1ef9dc00060806c91000550800a08002b303ac148018080011b0332648018026904007e255ea0005a0832dfb0001148038523e74000c9905b4002ac3ec30006408003f1003f78805611920c005a1e3f98004601c6ec001203fa68013882e76800f8090e78015408005bf0bbc50805408012af00b9b882f60800fad0056a4800c1f783c00ee07861800c80800119014ac8800c03b300001c080380501afb8802c79a4b0005e080089f0062c48042039cf0006c,
  0x8001331cb71881620bce33b000004826a07442000301ebcc0003a08001cd00f1d4801808001c909165c8012080035908003fd00f619001218f7d4004203fe7000180800dc9524be08054da12e8005a0804e170169bc801a080b01b007690800408000a303ae488008080b8f90004d8807c3f648000180696f0001808070630004e08096c0090c00b4081e15d0001ec8080080026b00af6481a418000171a584c800c032ffc002e038850003e080263b067ffc81a80800805002ebc80540803071020cf4803c5bb99c002a080058f04be10804446376800060801b31000afc8018080120d3f31fc80340802573014dfc804e08110d70009a8802a08028070a3e6c81d00808663000b8c83a60da62800240835a6d0000c0801201b17401dc073bd400de0fb1080040080260f0252a8800819ca18001e13f1e40010219ce4009c08202c30002c480420800137092400800c080033504b9788026,
  0x8ce36b0000748046080028d03b400801a0800cb32ddc8481140800883006d7c801cd3689c0012080031d0053e8803e34acfc002e0801529155fd0805a08046b101590c803e0247c00046562c8c006e382138001808028490012888040022158001e0802cb3010ecc80b037d824067c026f4c005608491350000c8801608000a3039da4803e082e02b0007c08046080079d080082700242500bc0823fb100034c81a212dd88001408000ad6298f0802a080178d0f1a8c801c133404000c08009a30389f480560657800004041358007a84022c000408020ff001fbc800c080028d007f448086aeb4e800405835d8002a0802f05002cc4802682b44800460801169358944808608050ed018f20805a089370d00004480d008023c900d6ec80484c1ebc000808005810800679002c2502d40967a40260080035f1da83c8006542c780016080332b0748ec804408001e700bda4800a0c0810005c,
  0x8007eb00420c8182080038f0052d08084080bfd5000788802a080635f000d6c80040802cb7001bb480ae080268f00c750802408002e302ce38800e,
]

theorem S0 : RSFrame.seg 52065383000000 52065383997790 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404114110004144140055410545144400115104105114055555455005555551154505155515145555551555555155555505515555145555555545515554555545555554555515545555555555554555555555545155455155555155555555515555145545555555555555555555555555555545555555515555555555555555555555545555555555555555155155555555555555555555515555555555155555555555555555555555155555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065382991808 0x0 D0 7505 = true := by decide +kernel

theorem F : RSFrame.finOK 52065383000000 52065384000000 52065383997790 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404114110004144140055410545144400115104105114055555455005555551154505155515145555551555555155555505515555145555555545515554555545555554555515545555555555554555555555545155455155555155555555515555145545555555555555555555555555555545555555515555555555555555555555545555555555555555155155555555555555555555515555555555155555555555555555555555155555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065383 * 1000000 ≤ n → n < 52065384 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065383000000 52065382991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065383 <= b) (hhi : b < 52065384) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065383 52065384 RSData.cov b hb hlo hhi
