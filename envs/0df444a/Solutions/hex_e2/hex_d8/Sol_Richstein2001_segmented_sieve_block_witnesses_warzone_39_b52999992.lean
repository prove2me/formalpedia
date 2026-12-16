-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999992
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:23:58.691467+00:00
-- url     : https://prove2.me/submissions/9bffb74d-6da2-466d-acd4-b9a560953781

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999992. Every even n in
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
  0x2262800302ab698008808019450188e8807e08000ad02e46480a404d6ec00360b4f49b00000880160805b2b00704480a20802b13008d488024ba4770000693372c0012080083f033240804408001f3285848800c080005308001cd0fb261002405f068005208004eb00765c804408004490a5afc8036032a4000d008037f1030de0804808000830336f080500802ec1007790811e0e5e6c05a20a2ad0000c8922f80034081dee70000908038080067f08a200800a0800251b5197c8018080c24b0079ec804208307c700007880200801f7b000a58802e080274d001f5c800e0803f37001780803c45d49800120809b7700c79c8030c8070400185df68c008a0e9840000c52ce0800605d4e88003408004a9037500800c6030a800780805107014718800219b79c0042491330009008007bb009370801808001330561a08010c1fe0000c6302364000c2897941632,
  0x81295b0001c080820770040032087b7db0000b880900b376630000088028080001d07d778801208121f7000e4c804404a22400280801d7d00858c804a080c59b0001288042080043f01d7bc8052080004308000470bc9d10030100011b14cc70814070e410000c080078d0ee3b8800c0ea9a0001c0801e0b0340f8800e06266c001c085783b0001ec801a0800527041c20804c76c428002c0809ea10007108046082f4250000e48042080013301faa0804a080930101134485e09a497c01d60808c0b003b2080520803feb00ecc480a406421400281e633c001e080016708001f30134b9000e0e038c00a80801343000dfc8016086a91b00009080120800035080003d8dc3cd00720804219001a88805408002dd08003e50115e1003252edac004065de64002624c2f001360800dbd00111c805c1fc664000c08001c908003b3018cd50010080090500a0148134081dd230000ec802e0800d0102d3f080e479b4c8002601e01403824366980278,
  0x8d87c0006934d10006208006d9004994800a08b911900001880060265a400120870e19000198800c080015d028c50807e0800ac100ea9c804a7c6e20005414b49803de25693401e6378ef001b65fc02400460e9d48000c08000a31c4be0803808002e7047db0801c022d8800200800d550c64a88028026598006c0a8090009c08004a907477880080576c8004249c36c00342e2f8400300800f31003e4c80360800a99006c90802a08113ef0009e4800e09a0755000020806a02388c012022d9ac000813075400125f456800040271b00012067494003e08103e1003290801c080015b189b888048080057700a5488098082409700006881205b5b1800060800493212e6c80100814e7500042c804e0807f3900dd7080064aa2dc002a12b970008c0800259028e38818a0718bc02ba0810567001af082b042bdf00008,
  0x8003c708005cb004af100be090fe67000054809004fa6400360805ced000468801e080011b0112d48044922e4400460598f800625b4894001008622a9000234801a08066b9000500805e0fe6ac0008d5abd40046080042d0181f880606f595800060ec19c00aa08017cb002d8880760536ac005c080729500706480fa08058f1003e70803808080bd000280802a08008ef9ee45c806603f62000040b9b08007e891aec002c8b9a44000c081f4bd00125c800c0727e4003a362d6000d4037b8803b422ef700246a0f9640150171c6400060a25223000008806a02727c0002080ade70022c0802e7e5c4c00b408019990ce1548018084bb650002ac803c4f8534001a024460006a066c84001816c1f400600805123003b64801e080011502c16080ce08000df01994c801c08009ad0058bc8084cdf2e400360801b4101a538801e,
  0x8000fb080017b0543fd002c2ba8b4003a3ed5a0001e085cddf00021c80b42f6a0c004e0802441030f60803208cdd7b00007482580800ae70e377c81080800f070726d4801c0814d4008a080007103e730803e6e0014001c2b2e7c0006561a50009c08000b50b4e888048341f880006089c1c005a0800aab0cbbc8812608000b3388d7c83e60668f0005e080a76b000bdc802c08764e100013480700800d01183b3480540801e4f000ccc801211af900026080037708006a1004f4d001208fcccd000020804208010b1001244807e0452e0005a08012b9005e24800408faccd00002480789ebcbc00080808a41000fc480300802b4b014e9c803a08306fd000090803208091130005248072080bd190008d880c457bdc0001e080503f0144e4800208543a9000280808a0805ba3000e44826808042970009cc800687c2100020162d700006080826100a214805e2c239801a408003fd0051c083260800469003ba48042,
  0x8001af01fd3c80bebd1f08026408049730003c0804a01ac24002408000a3080031d06a785001808039910030f4801c0290640104080016711a3bc809c0800815003c04823a0800593d0b328800c080006d0f2ad0803c066878001c08198f50001808042025434001208007cd002988804e0802da90005dc800802962400e808004090053ac80180801613002e748092181a7800ac08655a50001b08062bd52f4005208069710012d880240800b47025200804a22f49c01140806989000d6c82280c5ecc000a080059510f8608030019f80012c0800c73069df8802c080ca5b001d508064080132702d8288024080835300024080780800af13d94d0807a029aa4001e08070870146e0804608000f108001bb0558fd002602dc6800220800a8500fabc80c0080109d067fec80546e54040020023c6c005212385800c07519c800301f2d08006c08007cf00ec40802014d58000460833d9f0001148024,
  0x80189b0129e480140805f110081c48082080080f08338880f8081e715000e688156086caa9000064812054fb5403ba080019914a5a8802a286dd40010080008b5e0074805c080007f02f204803a08089db00a6688012080a9310076ec80322cae60002e12c174001808018f500acd4801e02fbc80020085c36f0000c880d2182dec00ee02bd58000c044e800054080079d348dc8806c08002d700d500801203393c002a576ac800d4a9c8e000b805c37001b230944c00e8080ac9d0011dc8032082e3fd0001d880d6af17e401ec0806ef3001cd4812611f56802ac72273000eaa03fbc00080c0f1c001240b5a8000608086c500f28c80580800e1d005f7c803c0800443097c1480080cdb7c005a01ff90001e26ab9c00189f17d4004008009891c0b6c8014123f44000a1d68c8000e082bd1b00007c800c088f84900004482e8,
  0x8007cfa77c2c80782be65c0144080a55b001ab4813c026afc000c05b704005a0800b1517aa5081a002bc10014208002776599c4802a026268000608004630c011480020802cdb04e458818a08011c304161c802609a168008a08001c108003350484cd004e0800dd30155a881ea0803383015bac80b408002a1051d44802c03abac0028080158f1692b48078b392ec008408043bd03fbac808a49f2d8009e08075b50030d4807614bf2001046d5aa800480801a8909689880ae06a6f400f441c3f4024eda7ab8001808024cd0983188012080007108000df06205d00281ed32c0032080d0c100262080ca080067f7655dc80500800551031bec8030526cdc001c08004d501ac6480b602c4e800b2080157d00108c801801ab1401aa890ac000f626be54000ed1a81800160239c40008080027702fc6c809a08003f5122ad88002080094d01c22c80240801105007b3480dc,
  0x173f7c001487233c004e080b1650006e880048bbed001f40272f802f808007bb0061c8802008024d900074881ae08393530002f4803032f5bc004e08001670f88e080200251e00030082a000336080485500279480283f67bc00389dd20c006408918550000248018080277f0012cc8060080346d003384800208479510002f880040800c5f00129080860265b4000c08dbbc000401c9ec00800f153400520651c000b00800af1059420806c0c845800ba054ff400dc38e824024259fa580030080244d02cb2880120800a85534a4c80280a4f340054080047f0c897c804e080974900474080fc05fdd8003c109cb000de08000bf08000e502fcdd00f0073e5400500800b8d0185a4803c01e494009a33634801ce1c229400c05dabcc005cccfdf4006008001b700e204807803181c00121e2d40002a,
  0x557140003a78efc4009834426c0066512b7001300800647089bb080e60800dbd04795480225da9e00372b5adfc035008000431b1c848028080c3b500132c803856835400064ae09000401b54300050aa72f000c0ca4b300004c5485800363e78dc005404bdec002002ccec001c0801af3010fd4808c08002bd00e2fc802e080975d008f88810a080038fae74ec81009369e4003002e0bc0038080089b001b8c8018047a4400720802e0d0b80d0800c1ed6b8021a0804fbb003e7c811a08033cb000cf0818c2ba7780270597258001a080082101acfc804817fb94001006218400ce4cb8f800580f5778003e096d3c001c08001b10164dc80080800b990029cc800c01c0f40006080094d001f60805e08000df068c1c8008080653f0229fc800a77448000a420e4080012c2acc4001c,
  0x7341a0005808046130116108054028db8004e04716c01520e6d8801240801f0f004b0081100b6aa001200801edd0258a081da07aaac0046080904100d6e0809625cd0401500800779d521cc80aa08055b10008c0803414c68800802039d800940626d00032080ba4100032c802ac55738000408013eb05bb908006147fe40012081a4fd000540806808004a9147b90801c0805cf901dad8801868dd980060048648001808105cd0001c88032081517f00090481ea0551a0010a0801c2d0148348052080d355000678806e07660c06181b94c400061e3bf0003619f1d4005a2f5370001c4f5b280036cfa1f4000608069a30021c08026080625f00accc809a023ac0001e08004e1063ffc801a080e915000470802a23edbc002a0803dab0264388016033774007208014d5020b68800c380400000e063c740012,
  0x80004304ac04800c092ae2900000c80bc5aec5400cc31385c012a080184d09199880560800593003a04800c0802b6f0454ac807c28f344001886c9ac0002078de8005417281000b80821a0048e032a4c003a026e50003208014d503f01c801e1280f0001c081a9ab00052880183d4aa80012339444002a078270005608059b10047cc802204782000080a50d00060080017f08001af072af1008808001eb02e38080d8080156702373080c6b7f27c0122042200000c024928000404c7a0007e080193303735c811008002b3bf081c80c60804be900089883a0832ab8002a233214031a3ca7900012b1baec002a0802bcd0012c8801010d26800260800d7900c764802208013490011e8800c08002870233d080a885abe000080a8110000c0803f410472d8801c0808cf3000780802608be79300002c80040800335045e7c8026,
  0x6871e0005408e2cf3000018809e08011ef00a8ac80a0080094908009d9001a7d0044080448f00219480220803c71000750807e0800dd3007d4c810a080302300602084aa08016db06830c80ba05a0e8002e080004909f4d480d2b18d48007208008bd00234c805a0801c2d0a200080ba0801f0d03a14c800c2c52e40060710c1c0066080028d01c63880500398c8001c108f900078989a60005a4c09d400020808ad7003598806608002f5018c8c806480f934000c080442900341480080877f4b00005c803c54ded4003a0800a9901a7c0800e1c4ad4001c0801dc500b6f4807a4474480042087e6e5000064800a1982a0002637c8740124080906d0001a4863804ab0c006a059e68000c08000970249f08020031c700046080051b005b44804213cda0001e0b8224000c0a2a44001226bae8001858951800080807efb0015688018c259b8006a,
  0x5297e400b827468c02660800fb504d7c884da0801b230c85ac800a0801f670008d08068033aa000166e19b40068082bd05000094801e08df2800060d055c00642109e40054357a2c0036d05900004808186b3000c30804808002cf056760801a832574002408001d304ecd480760599b8004844a078000608002d70800737007f45004e08033ad02cf4080200800bb713c900800a671f4c002c0800ffb002d4c80540bcc740028080279d0016a4840803aa34015639d9e005060813f03000524801010346400120768f0003268c8fc00485f74fc003602b490002a08009a30405c4801805b87c002e327990001208018d903c57c8002047158009a08006fd003bf4804a25d9e0002e0856c9b0000fc804a0800139080036d00e631009c3585f800960a00f4007e0801387002e90801e1287ac003401cc5c0006,
  0x8003b9047ba88046032d0c004411195c000a080078d0021308014080fd3100323880182b21d8004c0903c00176089aa3900004480280800a13064eb480b408001eb037fbc8030027ccc001e021c0000122c139c000e6c81400012082687500008c8022080ea5f0001c880c206c9d400180802897011a4c805208001a3271b008014083b5930006f8804602733c00420800b9313b9d880020831a7700023c806692d3b80058080863900022883f00802e390011588090080b179004f6881a0ced6280226080dfc7003cb48002052018008a08004b1009ac4802a1fe0b000660806901001b7c80220800bfb313ec080320e4ddc004208006fb5fe92880c6080156b1287dc8052080022dda2f6880060800425589d6480200804fcf01a744802a08001250ab6c880102da398004e0800e7108c97c8018082d92f00089480202fbf1c002408003a900db4c8058191dfc002408005b34678bc8014,
  0x56f24c002816a9ac000293a490001208001bb03f3c4802e08007d3003870803c2615580050080109314a06880b408079ab00035080100800241094e30822810722000087aa0d0000a08011c3011ae480cc081258d00072c802608005990aca98802e033da4034a088e2f7000028801213244c001843abb4000c02bd5c01a20af51803d20800617295af4815c08002654efa2c801a0801e1300b348800408003b90191a08006080bbcf0002048012080f86f000d50800818ede000dc0800b230544988018080042d0358c880080b23695000008805a0800f5b003cd4809c5c423c014e9296a000960800b8d0f3504803c080085f47f85c80262a8f5000180800e350cc04080180800175052ed0800608001e701b5b4800655f4d800724e07e4001e080005908cf1880300800191021c38800c08000970239e080b22eaea400f208004690047d885a4080002908000353279310218080c4550001608024,
  0x80002b35d540803e082d40f0000ec82a0028abc043caff374001e0806a4b001110820c080266500ae68801c11df00000c0805abb0229c88006399d5c000278fa78001e08001197a18a4806408001750800251062125005402c004009c5b8a7400bc0811bf100407c801e01d840001e0436c4001ed6ad28000c0804ac3002990807c080067904630880120801529001974806cd97b8c001407f9cc001c2944d4000208117910001b88034080065300b190801e080553d01989c801e9cbb68000c0800eef05586080a84e501000f0080010d01e270803c0806ef90017888032331b0400280801367020844801e034e7802e408006bb2a5e00841831b4b000c6080355100143480720800d8503366080142225d8001608952c000e08010870042708028027c60001a0af9f4005a3a7428007c03024001443c094800da1864c40030,
  0x2bf6000b20800821177204801e2865c0004e08005ab037c448266080061132c0988076080e657001ac4800202b98801020816589001f6c803c063404002ed0b87000d4080068300647880a00495480216035ab40042080015d013f38807a10811c007e0802a8900ad188018080aac5000d88805824ee38003008039a70009a8803e0802fab0a981c800a080038b029a18803608001cd015c3c803c08002f500512480260800b470ffae8803c08000710accf080a8080d06f000dc0802a0803095014ddc801008044bf000fe48444080154100111c818008010b104aae4801484562c00360801e89002d10802a08002f98e6cb4805403664c001c02cafc000c080349100093c800e080c7d500468880160803c17001d4c800e08000a704b380803628ed0400ae0815ed100017880f608385490001fc806a13d3e8002c08005cf1c82608004080112d001638800c04b48000180800b57002eb08014140bd80034,
  0x868f1b000050801206e534002202689800b40800517018840800c02f2980050080ada100068880f00800f9506495881ea0800047080071f0576cd016e0800e6b573d98814c04f820001008001eb08f640800608745c001408099d7010244809c50a85c00fa08009eb041820812010a8200050080dc7500058080e203bba4007208032e90005588006080e9d7000abc803ca5a2b400729861f0000c08077d5004e488072086ad350001d4802401b8dc008008004a309db2c80660801625000aa08048176b70013808005db0570a080f001f28001960802b6d02808c804e08003b304a38881769716cc002408037df00089c803485ff5c0012080325d024e588092a57ffc00245c579c02ee168b90002a0ba17c0046080080f007110801484e078002e08008155e7e5c8068080c8d5001e44800a0f51780024080003b0ac560802a08012bf1c8f54805a3e9fb8011c,
  0x801087350b04801e3236f8004608009c7013f2c800208026d5000a1880240372d0009a0811ba50002ac8008086638b0000bc802801d88c001e0851b5900006080200e2a600022096684006008002870de5348050080011b0344fc823ab8f7a802a4080007f08000c70470410174084313f0001c882760c9ccc002ac35b9800f0080065306e1a8800e081966f00028c80366fda5000169aa1e4000ea785e8004818f268002a08000bf0b20e48030080ba6100017c801c416de400960a38c000320800101197aa4804608000a72a1290803c072108001e0d3b2400501b3c640084080022dc8f884819e080009716f95880cc02962002d0100045d06b78082fa080de61001874802a0b3758006a08ae7c005a0f3db000183697800002b7bd2c001c04790400660825bdd000318800608074390147e48036079200001e0551ac001a,
  0x800c89002c84814208002f5038c408360056880003c08029e9000b2880aa08173f30017a4802a0803e65005aa080183ea19000220800c31012f24803e08002390800337032d71001e0d8eb4000cbb8b74005801b2c4016a085154b0000688066080411100353c8060084d13100008c822e081809b0016f08078080080f0050c0802e0801e4d027dd480180b3c3400060800191080041901ad49002408001df053ca0806c8c91d800d208029c3010c74802c08ba83f00007c80060a850000180803e1d011750801608078bf0019ec801208003592aee80814c01d1b8023e17db6400d802ac8400063e69d000540800101023058800608006a300740480d40813927001ab4811ec02b9800a208001c94208c481100ae764002a080100f01f520809a9f38f4001413637c000a080005308000590d87b1000c8971c800aa08017e90ba2d4801e108f8800a808005ad5114d8808216334401460802351003e188012,
  0x80022d039580801e047d4c000c069d7c00dc1f62fc001234d19000180800bcb00be20801801f110008608e471b00004480840801f9d00603480280800b51001d34801a1db9880046156594000e0ab05002681516200084080492b000678802608015b5003a8480ea20a6880076257ba40078ac6fec0024b7c5c400ea080678100a2c0800c036f780054080025102fa00801445ef3802080804c790006a882ac01df700014267838001208005cb01723c80663142d8002a08d754008808029030b9e7480023e7cd0001208000df08001f31598fd002a08910800343dd190004a9c283400820b9808000e081ecc0382080c6f1001e7880ae097faf100000c800e02cde000100800ec31ddfc0806e08c2cc0006080096b0775d88004080004708000490a0dd10014180f08007c08006850bd5d0807e0810ba900032480f8,
  0x8044d702f67c8018c991ec004a02852000464377fc0002083178f000170803607c504000632e0b8002209446400020801b250056908030d84570004c08000e908003f102de290182080109105b5a4846208001c101c0d0847408030e5000c88801c3ca230000e1da2bc0040096eee300000c801e0800773038f88800c08000e90e13c0802a347544001a1d6e18000654e15c0040080187d14da2c804a01c4980034202ad0002408015f701d628800e172b5c001e195cb00082b3f2ec0018082ad8b00090c8024082e9c100024c801e0803f9100082880420800a3901f0a4808c96d354008e080001d55f020811008008ef004400812a0ee43401561b090001ee08013450018ac82aa0d7cd001d00688f0003008008f500409080060801085002aec80100807a0500045c8054080c49900176480140c3364000a036e40000631929c001a,
  0x807853006d84804608003a1013008800608029d500402c8008087d597000034801208008e9008ae88028394c98000c0800dc900ab60803c080047f0119888204085e08700006083d807cad000440c839800ae08000a306e14c821c08000ef0be4e4801c3588cc00aa18cc88004299202c0004b8b264001a02c1e80004080247f000c00808c0808fe1000518801c024db000626fbf5400542d58b4000a083de7f0001508060132ed0000e080338300133c804c1aa87c00060858229000090809208630ad0000dc800408005a70679ec803608d3ee900001880c2d5796c000a0801795002b80806216752400fc081663f001f24853e0bf4a8010a01ff7c0004080107b1cbd8c808a061d5800de03c96c001e059b20004e08003d100fa4480080801b37018fc480640801d3505dc3c809e08013070e297080229a34c4003008001fd009b64804408017ff036e6c8010,
  0x80001d0d7f28800c08156f50000c0803202b1bc00a208200ef0008f8801e081ba130002248004080015b0137ac800c25380c000e08e2fd500002080ee6585e4026a0802d4907887081f2082b567000ccc803c0802a7300054c812ed0fe08009401ef3001620959fc7000024801208000b308001a3019399000e080ed5b0001dc801e33fc1000a8080290300d60080640801ad7009e88803e0802441008adc801e044180001e086f2ad0000c48046397878004408000e901f1508006030c7c0034069834005408004b10692f4800687043800300800af3013428811008002a197074884d8083464b000078815208173ed0006ac802e08f7d800800ae9b65000008802802fc58004e0836a55000294802008361610000d48010126a8c0038082e6e500005c80c608385c10004f0802a037934004608066070008d0805408013d9000fd880662de04c00aa085245d0001b880661021f40016026c10000e,
  0x38e8fc001408006530823ac805a0b69e000b408047e10007a8803a080560f00072c8002700d00002208067ab00cc0c8024089a33d0000b4805c080363b000994808e135960006edc667c00d2080254f07a7a08270539140032408993800583c0bb800c603150c000c0529a4001e0801583003b88800c110c70004e08003a919698c8030074cc4001e051618000650c5140074080089b006cd4801e08001159507688004080621701c860801a08f0840016080147509dc80802408076b7005808800e484abc002a034798002808033b9000b5881fe080594b0288cc81280436ac00de9bc63000100801d41003b7081e2080180700607c827608000b308000f160626100a808017b302c750813008000d3080037707b211006e08002a100a22c802a06704000280802531003d5080501fca50005401f8c800340800305007bc0800e0805855006634807c08181b1000a2c802a,
  0x801f0d00df2c805008006df0120ec80600800df300100c800c02ddfc03460207c0002a0803c2904a8bc801e08051790002d0800c21db180050080c92f003c88806a0809fc1001224808408008f55e4a0c80860800fa30013d0802208000ad02cae4804808c487700003c8048024084002ac65808017c08010910c0ce082bc183708008008001a31ebf08807e080aed1005e0480420fe4f8001e60f32c001045d31400aa080768b018e9880300801d8907e90880ac08004490b5680806605be9c00f608011270120188140059818004640964400200801a03049f3480160808d85000990802aa2d734000602b2f0013e02550c01940800851053894843608000fb00f5a08066080a8e500174c8014088cca5000094803c2fd7dc00580811c3f003cb480ae0458b8001205ac5400329be5e0003006518000120809463002d2c80f06c1234012601ec10003a,
  0xddb50004408052270338d8806410000e3189480806e08132670004c48030080115900ceec80540bd53c001e08001390c83e0802408005110165e880820800f250017c4802008014b705e81c8064080013d0876cc807857338400fc0813e6d0007748600080496903024c821208127bd001300800a09d7ac0002882778003c08023830036108040080565f003db08044080089b7e6ec8804e0800455446aec801c2fd8dc000c08100070006cc80140b61d40018218474001211fc00001609fa5c00b0080139301cdcc80f40805dc700075c80060801bf700f78080200800e8f1261c0804202feac00540b78dd5000004800a08002ef068700805a08004d501bcb482d801ccdc002a08428c50002c88012086558500010480461045c8005008006cd86f948802a4a6f7400e80800ce30044c480260800fef029d68801e0f244c001e08114c500049081c008024df00fe1080300853500014080f2a70003688022,
  0x1cab0000280800313321b10c00e0b6c5c00600801319001ce48004583e5400c80c9514005e02c28000200c37c00012080006d1c37bc803448ba3c00085053b4004608000c108001070de58901f416541005700549d00060080016f01cd90802208005571952dc80060800eb90030c080120804c0d002064802a0800f95020c88804a080357d00f094809408001157d550c8146593680001611cc7c00bc099b4400186f56cc003a080427d016e18805cab3c80008248cd2c00060802b6d0a359080600800853004170803603ad4c000238a7c0006409f0d8019e0800277080065500b76d00264fc5d0048402ab880048080be7f0026e880969197f400440800e3b15633480063a62280202080121d2599748032187930005e0806ae10002dc801202f6700030089795700003080380800805001e8080040801cf3002a4880180800869003a38803c,
  0x411270005405d438001e24fbf40012048b5800fc08003fd00981080120e1234006608004cd028b608024080017f30f048803008001751292588048cc4458003e08c720b00002c815a043638001488471000420802e3f001a7480c6045a40069a293784006008203e700035480025269580036c01294007c24513c0020080022d0850fc805e030588000602871c000e38d140002408000891651e8800a0b5734003c08012fd0f675c803e09020a1000010803a080010d13c02c800806c86c004608027b90ac4a0800c0801229000f78804a0800ddb00962c800a08001eb0209a080560362a4011804da6c00b4039b34035a0800133025db8819208027d106156c8008323c2c002a08014211b7a608018645b50016c0800b5d10fa5880a4b597b0006c0814779002a088022080c7f9004ecc808a08000430800283055da1010e05e50c0002,
  0x80091c002c174d7c00b4051d94010c0260dc0132428b38031a17d3d40172765ab0015e0801877000c2c81ecd1d50c001c080438d01bf24801a08155000700498900018080017f080024101260100060800f59038ff4800e9b8d48006c74dd00001c0800dc709b1188026080170f000f7480040801ec715e46c803808009c70c764c806476362c000c089f1c008a0815dfd0016508192a2ef7c01ee080026953e39081b40d4238013408029f30194c080280cc810001408001f7024e38801806fa2800101983d800020800c9d016f1c8034a497fc005c4ddae403f011d7b4000a081193900012080060818ed5000bdc800e08006d9ab7798804808008c3007498801020c9e8006e095894004820e5d400467982d0004205838c003803bf5c0004cd64f4000e080078d017af880100806b890128888084,
  0x630440022842d7800380801a8902508880180802419003ad880661d9c2c00064cba30006c03ed68024a0a0d04045c08032f3003624806838d58400d60a30b00024080041b01e97880260800d69074344800a9c0048005c09046ad000010801c3952c80006081dfed00131480060800a21035b2080184649d0000e5d6be40012067cf0006c2ae7b800a20977fc007008003a1036f5480060811a130002e8801421df00003608025f9098d94802a0421c0010e26b414041481449c0294083f5ab00005c806005ce4c0046080003508002c5063b59001e08011c50a82ac808601a14000dc01fa8800060801ea10662f4803c17777400121c5ae000120254040048095c49700000c80060802d3b022620801a085064d00004c80542b684c00040931cab00000c8024066264001e0803d43004698800e080134516f58c801c,
  0x81270700025880480801a7b025f68808430eb800116080b2c30001fc81240803085042b64829008059ff0021d4800c11a7fc002408b889500004c802a14421802741dd1b00174c3160800c6080690d022e3c80601c19f400080203740028080010f080016f014cc500600817e7f002a548048086bb0d0000b4804a02fe2800584805e80038115028002a5449940054020a74002208000bf0cee9880200e8508005a08000890c84c480640809e8f0001a480d40805c47012c2c80c619692800a82f3e28011204395c00b60816f1f0017a885e01c6668003e0818daf0001cc8016080004f080016724d141008a348b040020130b740052080132d020388807808008db00f0a8803608514f100035480f208f138000a080071f00936c804808008410091ec803c073134004e08000e302283080183d0620010a823714000a08000a30fc828800218236c0024,
  0x51cb240040080010718e7cc800e0810fa3000b6080ea88b9140006080009708001331a4b01005401c148008225e54c007408056b100193480660cefe00054080067f004ef8801208001a500a39c81fe0812acd0032a8842c1ddf80026a0800137013d3c800c08029c30ca3dc801e080222100b1f88004080445301d67080180801051004f20800c0800edb002418805408002ddd76ca080a8bcf97000300f80700018080015b00fa808042431cdc00360518700006081c13900056480da0a063001c815ba4000401014c0002c080016f1721c88012023adc003a0810f370001b0802a7ac13c000c0800119039aa4801a08013910849d080280a5360001e8a3e34000c01ac340066081d2d90000c0804e0802abb083004808403566400020b59e8006a081985f000834801e0802f0b0052f8801208ef84b00002480183eb95c002a0800455566820801e076af40006,
  0x800509080050b005845001437f8dc0012080b263001ce88034083636b000210801a2231b4001608000131499708036141dd400e401ad84001e08006fb05832083447560f802320800049080004f75fd8d0054080357b004c7480060800281026ac0800e7265a400220804a89037260801a08000d3014bb480221622e8002a9ecd84002c082512900052c80a0084214b0004bc8026080045508008690033d100120afdfc009a0297a8000e21f9dc006a0801145009558803202279c00f00491fc00d808006170097cc816808008e900e9fc801c0800d2d0069cc801a08107d1002b8880280800a3100aa88802408021970050a0801808a3f0036608001850306fc832a080072700aa708036082cfcf0008dc8068080020b183acc8028080240504197c809866d484004011564400020412300016081237f0001ec808402379c002c08023bf0356548042059c00001803da5000288b0c800002,
  0x120e6c00520de660001e080074b003c24801e0e43480042099571900002482040fdddc00f00834a8100018c802c08f463900002c807e81efd8001c08001250800137055771001a178f64006a08001d31d18b880687f37c800460803db500072c802a08002510b54288044080279b0116b080ae0d2bd4017a0801d5d0195a0802808020b100195080f80800bb701c9a0800404240801520807fcf001694800a08b1a0000e50e7140010080229f000924804e08010f10b0cb88006080648d001b8480383b482c0124080668900d1f480f8022cf400de0e06a8001001b168002a08d8e6b00003c805c02b3fc021c08018c10044cc80a83bec640022080015137176080600803ca7001c208014080138b00a16880d608004e119815c809608012b30220e0806c01d38800380322e800543f72b003460e2dc4003008002b300753c8032020320004808000b30144108016,
  0x80155f08a2f4808612b788004c92f37000145180c80034080006108000673ff661012e0270dc002808000c102b2e480f05f5c2c003808019db0012ec820a080065501b17080fc07503802c803ad58005606c304003a0800fb300ef5880540edd80003818a7300006080510d001514802202cdc0005a098d79b0000248006080001f10b600802608176e30008cc8024190fac005a08046c9002c7880b808001c90bcf58802603136c008208000ad08000c5815089024809e198001008005272510e88030080006d080023305c569003e076ebc01ce0800653005cb080c00800e2700d4f0812c08086d70059488396dd39ec004e080170f00cfd0800a057c9c004e080230b00138080061bc0cc001e08bd091000018803c0802e39005c40806008000b315bd00808008002b308002f90076010010045de0000624e6040014145064003c081b5570008d4801c08006fd01194c80fc081486300279c8140,
  0x1ca17800660a2594001837935c003808073bd0001f480163003300014071ba8003a623d9c009808016f900384482aa029f7000da1236dc000a08001c1028248801e080010f0cbc1c801e100001ddd571080420836aaf0005ac8024321b0400907ef7bc01084b521400fc08e9ec01fa080059f17a818803489f6400084081576d000108802601e2ec002408033cb0021ec80c00804eb3002404803c10a7ac0028080c9df0005648078027d44000808007eb001e0480360523d0002a43ac8c00300435d40024083eeab00025c80a204bd700036486adc02387314fc003004b30c006c0801edd018a2c822808009f501e99c81e2080089f7ed0a8808a08132cd00079480664840e80016025f5c001a036da8005408015bb009c20807615a1dc008408000c5080043f03182500380802d61075cc4804e080597b02f9608046,
  0x80b6ed000b00830078b900004608001992c2cd4800e08059bd000428802208160f1001e0c8066358518001206b3c40018052c140012027c90002caf8118001c088b45f0000c080320802659024bec803a4060c8004884169800d808000a3023178805a0803aa90008c4804816317c02880b67e4008608111830046b8800608c15c000616f6f00042080dbcb0009ec80840800397022c6c84fe0800949011dc8803427ad40008a17145c009e080092b006350800408003730195d88056083a68500004c8106089efd70000f080260839a4000414f0ac0002a61768006a03afd4001e0810ca90016f8800c080037100a7108006179ed40038080f44b0047bc805410f3940010080005919e69c815e0800cb502381080401b0630006e08001c92cc86c807801a0e4018608026f5072fc8800c16a440000a0805abb01a70c800e08002a10c84708004,
  0x2931000126ebd64001a08598c7000038804cae8940000c0593e80014312200004c081052f001728809c32a510002c05c09800060804b43034bbc80540801615004f34808e4b6108003e080082710632480941ad204035a1a4cf000480804f09003a2080320800853024acc803a01fc6800a206c9e4012e080220900cf8882560256d4006c997d7c005c0bb60c0084089384d0000448066080065305e988800414b110001a45cea40024080772d00044c800a08014d5205800807a1ff934006670b4c0000409107ad000018803803d1d8003a08000430ab06c80020801625001730805808672890001208026083217300008c828808c12fb00004c823a0800071057cd080062e4644001c03630c005c043b940028084b04004e08001f70408d8803c080002b08000a31ffe31400604230c0090a1c2d40014080856f00c26c810e,
  0x8004c7104bb480521fcc680006db2964003e080055d02d590821c080360500060881c208002d73f2abc8534146884000a081216d0002b88012080048162fa24800286561000400b6550001e08056390019748014080326f0007ac8016080e831003c00806808007d37ab3d0807c080beb50006788024ce0370003808000b508001250e998100041d45b80006d6932c00180800c1100219c808c0e2394002e08030cb000d9880180801f490099a8803c0833cf100012080144420a800060800d3d004c548028084051300003c80200800557023cec802e08003c7223e0080ba0803c890526bc80180801dc5188fac801808052db000f54802a080023b0717a8800e081559300059c81b008002511a0374801603759007c8d1a1e0001a080025708d89c80640800047032eec801e11b638001e08001e78c4eac80086f412400463683d0001e1ed4ac00a20800bb9009e70800236edd400a2053168004c,
  0x80151709ec94836c37064402a6d95360003815ef900060083c9e300007080040802ba90c4008802c0800c414d67d08006080059f00f5a4801608001390407b880080357f80060704758000602e16c004608003e5388830802aaa4d2c002a085261300028880082cd1d800481b2dc8004c0800b23009c9081080800011160380806004d94000d20801d090013ec8020080413b0199b4801c0800fd900bc3480360902469000018801a918dcc00ac08004250a761c80081ad9ac005408002510b9abc81fe080599f0039b8853a08000b30207dc807e02f438002a08021350010f48058080139114d15c806e0803b71050738802e080fe09002bec801419fa8400220801dd705a2a080240800985700de8801e081423d0002f4809208003c7055b68803c0986c0002214db04008a0800013dc07e880420875d63000084801808014b7029124800c0800fef212124801a080aabf004f888046635e5c0020,
  0x8004eb0049d0801608097d3005244800cabab0c00069a40a0003c0800049075d68800c0800067048f30806608026350013a480de03f9d800140224600078080642b01c5b0801c08008bf0026b880260aa1f4003ccfaa44008a890ae000101e7ec00006080b34500245480c80802d49000514809412eeec00fe0801c4f021100810208169a50020e48040080475d00033c836e0c2de003001000011b9d160803a08006bb015bdc800c08022a305af3c803608006cd005aa88032081307f000aac805e0802351004548800e08098b9004544806a0803059055188804201aa9c001a03e4e000540b6515b000008804c08026b30556e0803058ca4000425392a4003008007ed6e9bd4802608003b308004690043d1000a02f904004e08007e10365a0803201e68c0024081b10100079c807808da9bd00001c800a3747f0003008003010694508192080d5b50002ac810a08007c300386880ca065c940060,
  0x2e629c004e1c28b800201d8d78044a0802c59016e4481fe080e70d0028188046186edc00660806f4d000a50803c080083f007788807a089e465000074806a080f2330005d08002145b040012080189b00c188800a080038b0142d4800c020634002608273c7000e9080a00801db700129080600805b4b001410800e08003130502b4801008000c708004d5040dad001e080050975f16880182c46a80024086ca0004e5eb894001e080006703b6e8804808035dd02869880747d63b000280800683bc82c0803e080035f0063bc801c54f54c002a04999800123000003c51854c15c086d840024168b94004408043370014a480280814ea50000e4800c08165050006e480060804601000618801202f244001808039b300183c806c091d8ef00003c81980804e3d0098ac839808096e5004ea4834c027a2c00f8080481d002e7c80181e0f5c0042080b10001608001750236ac80144b7f0c0006,
  0x801a211377a88002afb4dc000419796400eababc2800aa058f4c00342b742400140800bb929c1ec802808004552afbac802c081b6230005e4813075eae40110bdf66400780800d6903d07c808409041d9000044801e08000c102b3d88070a98b8800740399e000469ad274003e080090507652881000833ec500019880503ad0f800700801b250008e880180802a890b584880440652600016080003d1aac6c8006037cf8006c0800167064dd0801a0cb4ac03ac081633300168c805a1ee6d0000e268654001e08402a300003880640858dbf0002708018098b8000480cef70003c0800133303168808c3366a00184080892700b9b880ba080541100435c80fe359b28001603855c0056080007f080009d027b51023409dd48001ccbe1d000061d5d34003e59ae980030080089b02a458808e080d4630058d4801e08201710013b0801e,
  0x64070c03e8080036d01fdac804a10e2f0000408d708000c081dd97000450804270f29c0030150abc00922e6d1800542d0520001009f0000024080061f0232f8800c0d7ee0000207503400a80802d650183ac802a87f458006a02edc400020803551003620801008022ed00b70080060805e8b00366c80ba08020b90106808012080112d00a5e48050080383302a91480d81ff66400fa0a153801b20803e090004f482aa108f60044408005d101f36880200804d33003118803008000bf06071880161269540006080a7b100c30080020800d0f322484801c05141400360840b9d0000488074467cb00018105740004208ba18d000014801c0807e9d00462c803608005b3587ef8809611dd1400608ac84c000c08221330006cc80120800e170597f0801408006bb003328806675871c00460800aa9002fd08170080038bdd471083ca735e64005a,
  0x1ce2c400b60800bb706da3080be095544000c0f7efc00500827adb0000c4800a02c658001402b78000600800029080002b06644100520863cbb0001ec809e08000c74f5560800a054d44006648f60000500884803000020802858d6700026080399b001e8c80be08004a3534648807aa89874014a080fb1b00034086880802a4f00057080145fb708003a0806a750009b4804e509da8000c080018554a4a08026080390100431c800a08000e506bd008036080130d00ce64801a0836fc10000a0808208009892597348036184bf0006808015c50178a0806a080044f00ed3c8026080015d080051b00a30100420b4d3c00a008864a100009c803c088b987000024800c080008b03503480020800cfb0041f8801c33c930003c123f18007a080eedf001064804e01b968000a08a3cc00080800f170b4fec807008062db0004ec80b40802b6f010d4c80b411bd7c008c08004bd00a1cc82ee0801a690240e08126,
  0x8003f5552918802008000d305315880420801ec101830480060a4888002408003e55d2500801e107174001e080a10f001298804805f3a8001c080017f2f364080b408000b3019a2880480953e801fa082b37500007481e40244d400bc23aadc0246040528024617b6c400060800283006950804e10d4dc000601ea88001c08001372114d0802a052dc4009e0800a75002b00803a08143cb000294800208011d1001af8802e083034100009c803c08001bb06ba54803c0bcc3400240800313ae7a94803c191a3c002403350401101c6834008aa77b0000300802507000a60800a0801d710029948060089964004a06ed08000a081a11f000c2480d2068580011459f778004208004eb08343c80b608001b7008d988088081a4590015d88524080112d061070803631bf4c00720800557080091d002fc100160800dc903f564800608039290008e8800c0805fa1005d30808a,
  0x2824a8009a08157c001e03d638000c08000250e4de08044950918000c02a580001e080152b00231480ca22cb900198080653f01ab80836e9d64cc03060801a1100206880240800e7d001570802e48bea4000ed05de8009c14b8a000424d308c0054081c340036080746b01a7b8806408029d70432c0802008001a500b9008046103d1c003c088744300012c801808005db73bc6c80320508a8000a080023b087cfc804e080015b08001af00b629006207644400220804511002eb0804e060b6400920800e6b01631080700809133001d10807208000a72693ac8072081640300130883a2080141b022494838423412c003c08000a708001af079975001822902c0014057a54003a0800137120b88803e5db29c006603c130001808edc00042a5e71c006c55b0c40016084c1bf0002e880060801b410052bc806208535800de0801ad707786c800a,
  0x9a8c000260800b2d15bac4802e08066f5000f188006080010f00da1c80320b54680028081641b0004c880c84bc8f802380870a05000108829a09b9b0f00000c807e96be6800260342dc0006050bd000241c36e8008aa4e9ac0030054fec00460540d800185790d8028a0800af30c373c8022035580003c574098000e0740bc003a08214e5001248804e080247f0006b48066078690006e946c54001806fa64002e5b042800d40805297025600801c1ae1b8038c08000b5bedd5081a428d3a8006001ed8800a0093168002608004a30040dc800a08001f3082728803e3c15ac002404a4ac000a08020630024908012181ac40006080003d08002d71d7c01004208012311908fc80b608015410102b082ce08224b9000a8c813808013810047ac806e910ef80016081614500228c801e0708c0000e036aac007e,
  0x1951fc008e3dd448008602d6d402f456a7840016080238f009d3880081568c80064080da9f003de08098080214f0227b0801c1008d80002082ab1d0000a480d008002a503816c8030080059f00f45c804a0803bad015aa0808208036e9052b54800221654800580807ef7014868800803afe8002803c9d8001e0803e7700189c80141e904c002208008ef26dc6080bcd84498001e0824f070000f4812408002b3019674800802315c00e8035d8402d0b40204008c0802ba500d7d482f4020fe400fa0807441000c30803026c79000560800c1104d9d480b208000672f748080060806cf5007764805a08009c7008940802008005cf097180806c08095e90002488046080191500bfdc80020800b99021b38800a0801d690f62ac80500c470c004e08000df453538800a08003f10800511009f3d003858388c000407a5ec000208003b955fb68803408033b9040050800808000ad094ac08040,
  0x8247af0000fc801223901004400803e57007690820238288402eeaef4500014080e40b000cc8801ec9ed7400481768fc0018080fe69002d748016081663f000b408050080004308000b3051c2101064d6c1c002a11cdc0003208021e90507c48006080049d01a450801e028b04001cc46b54001e081def10002a0800e088cb4001003f924005008001b708001d301f1d500060de868001008001df116fe88012080ef2f000e0480d480884c004e7686100084080388f0015b881f89f5a280438180b6801a8c34c98001e08002d700de84802408001070150fc806012b13c001e08000e30c1638803e08002e701cae4806c0f2a940028080059502538c80200802755058de480fa08000495f8da0c0b432725800920823e210003a4810007707c002c08e57c00100701dc0006080dc270004b080120d15140002080862f0002a8804e5b7734030c,
  0x8088370026f4800e080099b732c98800c10a72000640223080002087eee300016c803002f5940028080047f00e31c80080c8e9c9000004807803359c008408011631125ec802a04e47800060f9e2400520815869001338806e04996c0036082687f000290806008009710743b081540800c2518a5d8802c080247d00071080b80831ffd000060800e08000c120e0ac80100910ec000c07236c00d41765f402680808da70009b4805075aafc00180864d2700022c8076080103d0969d8802a19ce0c00bc080950900d3cc80225fa678004a0803e330037f4821c23548c011e080006108000b5035041003208023ad0051ec802e18e70000080417500060080707500059080580800125070380803c0352f8003e0801a6900296c800423889c003e087008b0001b8802808012fd0dcfc8801808000a31034288012086318500006c80380803d97001bec809c0cab7c002808006df0ab60c806c,
  0x80012508003a9010ae500f40834cc007a08001eb007a60808a03130c002e080002b07cc508014d864480054084c04b0001a0809408003cb0ca698802c061ae0009a080e12900053480fc08000e508001a301d22d002002c29c004c080038f31575c805aa9c8a8018808278270000c8805e01a84400360801bd70322b08020100006d020d5081a40b277803ea08004eb058874802a0802e97031040800608d16c00520800265006a50806c08001390241f88048081b7130003188030080214900b748800e080ab070054a48040080214f049a0480060800071114a208018084056d000150804a080045d00d84c802a0b447800dc50583000680807cf7000e808046080013d97e774803815d1bc00060800757006ce88052028b84001208007cd023af0824c080823f0055f880180800b47006cd8856601b53c0058080c07f001bcc80204a6524002e080008308000c7025cb100960802e7f00083480900807d1b00051c8056080cf6d006d888022,
  0x5c74c8001e110e5c003e02657000300801b2f00bb10802408000530449d8804006aed8000209b8fc001804508c010c0808fad00843c800604c29000b40b9748005a40b24c001e080975b0007c8801e0800049267e948090080ae2b00089480b004bfc4000408185b100258c809c082cea300015c800c08003df0088a480a2159f60037a0803bf506067c83c0080577d00056c800c0824a2500055480126b56f0002808007735293e08002080a89700016c800408dce40014a9eea4004c08008e918f14480182bf4ac001e08020ef005b3880143995000070268fe0002a432ef4015ca0a9c40026035558002e02cbd400960510c00006904674052a080a9430017e080240800e710b7a28800c08007cf01ce808054087fda10000e880306aad580016197ab40008100003d27901480160800139080045501c7d1003657b2740014,
  0x76b5b8005a0532d4003208163db0007108042080094305d16c80540802225000a4c802a080016f08002f90471d1004808008510056c0800a28e774001a1841f8001075cca8008c08032750254c08058080ec5d00021080263f4ea400340802dd3043a04821e4cb16000ba01c6c40030141b9c002e316a10004e0806e9f00039c820a0853c990000c0802608011a501793c800c0d9ed4007c0a8ef403180396fc00a40805e75001f9c806c0800409006f3480b20800f072bbc9080da0fda2400880fe01c00cc080043f61665c806001fb0c01340c311c001e08122d1000a308006080fc9b00019480460808261002658808c0808db50002c080420800b7b00136c807608035ef0251d0800808001b101d240805e91191c0132080229d1474e082060801337002a8c816e08034a50062c8832a080064700b3b4801c08e97400480800241018c3c804a030748007c11adb00024,
  0xabb3980034152d900080081fc1f0000d0811e0801a4d01412482400805f2700c954800c080251900768c80200804ce1037bbc802e236f4000021db16c003422eabc001a08004eb0bac208018219a7000e2320d84003c0801f9d0065f4810808645f700005481aa081ca3b0000f08354917fb8009804f7380072080550d0026e48006080314b00149880180822391000a58806008015c1001b38804e08043330013b480100489e4004a051e48000c082473d000790803608000c708002a5086fd5002a0800b9b00dcf0805a74372c00780800ed503c1f4800c06a3e4000c080336b00065c8030080c7bb0005a4803c2f938c00b208034ff065d60806e080006b02d7e480040800d1f01a9f48024080f17500065480140800283842d1c801608011050052e0801e01a45400aa394d9000a807fa800130080010f00dce081020800e8f0df9ec838a0806d2500bda88204080374f021300806205836c006a,
  0x8465bf00022480060800b7b004100808e031e540020080448300b96c801c4c9eb40006115920003c097b78003602735400560802581044e108018afd6e00064071d480032cc2d04009473599c008c080009d08002ef0b296d00820804e2b00159081440801843001578809e08004cf003e5c80460805539005ee080260800fe90ae3bc81fc2f7684002405d7bc001a15c02000180801a351a7770809408a1cb9000018812c082d35f000b10805c029728013c149c4000a4489d7802a40802543000690802c0803a870022a8800408100b700549080320800595a0637c801810f8ac002e261d2000380800a75029350807c080059f4bc9788002080279d0010f48052080004f08000a312135100e6023774014801a0040206853858002a0c72f400220802af102a2d08054080ea7d000468802c03b890001e08108c100296c804c0816711001f8c80200e86ac0012,
  0x8011a700e55c800e084d9a100007080100800eef009270803c1891080050080fd7b00468880240818ad90000b0802e080385f0004ec800e080076d0024f8801e0800b1b00727c802e4dd960004e080cd4900024c81da08da04b000030828ac09d7c0030080008308000bf600d4d00180ee9fc00120800c1112c5a88082035f4c006e0802e85011fc880de0801ee300153480420801445100888837c03d4d0007a0804b8501b77c802e08006530c8be080080800443009cd0802228c0a40024080b62f005b5c8002170840004008006cd0222c0803008003f100a620801e085a84700005480260c3f28006c0802ea30257008042080dd6f000df480429b8778000c080230b003be0803a1866cc009ea35590003c4926e8004c0ee4a0003c271128009c080096b00357080540ded08004403064000a60805281003abc8410089c96b0000f480100f58440146080061147bb988262492b7c002c,
  0x81fe130005c48056082bff3000268800411511000980903a000241ca6d8003c080011b0e3c60801c0427c8000e0800265080029502c0450060db7f0c0048080246b0e437c81ec0d373c020a1043f000d8024fe0001ccc1ab800241c55a000e608000c5bd8ec482c49fe30c00c4041cc40024148adc0026b356100064141e88002408e860000c080002927e778806c0b2bf00048066c60000e080425b0108a4804001a604000608b94cb000018802c08040f9001460807866ff50001ed05cc401361c5a6804dc5d4ab0000608004e102596c80160802da90044e880443a12700010080004308001151542f1002c2844b80040080083f276d6881461bef0c02a414664c0024080008b021624800ebdb42000c4c0dc08000e08056d5002084803608001fd0f0890801e0808041000694806005bd6c0004,
  0x43750003651776c00120f67c000a20d41dc004c08000f1027ffc8038da5cf4012a089f6850000608006080089b1dd14480140c035c00180801ab900a1fc806ca1ebf400540d7494000601bfd00016080489700195c8096552a380440080031d005528802a089cfc100005c800c198ba4000438e7f4001a080059300c1f080180800c6d018c808016c05ae4005c068b840076086fb570000f08012080139f0035c4804a08000ad08001010a15e9008254855c006e08017d51122388048080028313ae18800a15a1c400bc1a96fc0024b162a400720801343003910801e1dd5b400c00807db7000c5c80b808012b5004b6c8146080017f01fa988178452b0801b2b9cbb402b00800b9901353c80846ff594003608008532c9790801e080b3e10009b48066085182100007880b6033ecc002e084f6e5000060800c08003fb006f1880980b2eb8000a,
  0x80003d04d6e080be0f56ac03daad1d30001202daac001608003350d99e08068080adc3001c308030196750007e0cd13c000c031a9c009a05f71800300800eb100d3988044088540008e0806ac9000f548006122088002a0800199025b0c804a08561f5000110816c080694700d4e8805c080022304be608022086ea4d00018c81040432ac002e0801d390009d8803005e248001ac916040046080199303a2a8802c99748000240256b800060805197000d0c8058dccfd4002a59edb80008bd1a98008e031a4c00a85dd22400de1b2010059a5b2594007418a54c00de081ed850006e8801608041ab008ae4819eb32170000e08010f10ef74c8012024d100016080467f01f56c803e27812800060a52bc00160800805001d70806c9da41800803d71c800900807105001448801c0a60e00008,
  0xe67bc00f40ed2ac008013e374000a08064850050b8800c0800241024390800e1cd95c00541416a400304e70dc00340809cbb00039c802608cdb7f000028800a0800fb302699481040800a390162ec80700374f4001a0827389000148806401b900009208461750000a480a6d7a2d0005408000df03ba48806c0317700050080079d0057b0836468b57800da6673b403ee8750e8001a56a284001e0801459081a88800405c52000060a5b04000e0803be3000458804e2f6d74004e0800125010f40800a08004b1008cdc8032022f88002808041cb005118803c08000df080010f609f01006e2dc1fc000c080590300a7ec808e08003470ac1d08042080cf3700189c801251dde80024175800001aac0b34003c08044c904b17c80b8080ff4d0009fc80780942c8500000c80189df8cc02ac0800065064e84805c0800c5f002b2480c6300f280084,
  0x899625000030802a770e5c000e047380003008005cb207d60801001c50000509c902000180805e45014e3080120800e17069adc837008000b508003df07533d028a08011c50025588034080ea890001b0801a4fb39400060803979015170801208040f700568c803a08001cf4829e8801206f27c00320841f000ac0800eb9002418811608035bf0004ac80b485ea7c00460f3b28005a08001f302eee4806008002e301b024805001b12400cc020d04004201acf80058b28e5800f8080ba5f00b24880040803df3051c008014081ca710018f88004080158f04d5b0800c0e93b80012085f8310000cc802a0585c0007a08012b5045824816e06587000ea086c5dd00002c810c083f2b700003c82d80d29040052080187d000a508032020e5400160800955232c20801e0258cc00121eec400048080058100a77080f60804a23003a1480568ce5c801a8080013702284880f2,
  0x6caa4003c30e2a4006e0a8b9000e86e2bc00102080204d000bc4845c08002cf31c764805a739710009e2f00fc01180801d21008b8c81a417de4c009e08b2e000120848c73000074802408c41c0012022610001208a5fb30000dc80180c80fc002e080042710bc6080c2080050b879acc803a02c3b80024080022d0ab1e0800c0e9ef8003614a2ac00920824cf1000d48801c08000ad014d00801a0800133080033b00c17d00120f0c98001c080098f033db0815208019810a965484060800fa14242c0818805a5f0003c0800a610a6e28805402ef70000a08004930117e4801a08023c5118bb880e8084a3db00013880920803335005b9480725aaab001244cae9800c88e1fd8002e080344501d4fc802008016930192a480120803f3b0007a8800a080022d02d834802608016b51e27c880160810bf50001a48002056fd8003a08213a3000a8c81440800cc700c50480ae,
  0x8066eb009bd48030080bee700155c800a080b69f00463880620818e03000c94802a08059750016c08060080010108001b701fa01002e0803571011b8c80260807c81000278800c08014d501c240801204591c0012080009d06bbe8803008007eb034898810002da6800067a565c00e008018770027648018180001d11e15c81420803847042b58800208ab5c002403843400d203656800360dfef4013c08002dd031b54807a03c91005701539d0001c08169ff000438800c08001510800175044a6100b43e8788003c083bf9500024080201f4900001e09fe74003a04bb70002a080009d080026513137d00300801aa7001254800c095947b00000c80300883ee5000024808c08006f74da8d4806c080136d02114c800408bb301000024800e080368f0008f08126080431f0123c4807e08091bb0001d8801007e0d80012080157f005904800817baec000408e02f1000054805646fb40004602f1fc00260801bef00d8388082,
  0xd764c0018080bab500a64480b60881edb0000a0809a080647500687c803808000df23206c8022c4a1d800180802077001f08805608064c100119c801008001c9070a1c801e080007fc7740080c208019ab0024948058080152900f0fc813206b1d8037408024dd01ee808042202d2c0070033b1c006e08000fb080028106bbc1000a08016090023dc802a72d54800200800511352fa880180ad7c13000008801e140d0400060802da9004820801e07a89c006c04db64005807d76c04aa03703800120802f570165fc8026080ba650008988018080007108003c7093ed9001c090fa2f00003080429c1d7c005671800000d0602b2002b806c630003e0800aa90256ac805a52d3c000ac065448009838ded80054272ed0000647ac74004e08054a901a55880a208007f76fad84803cb7e44c003a0803a79006168805a2070b4002608001f702a968801c08053f5001f80801a,
  0x2dd750000a1c7ab4000e08024c50020e0802401e66800540a29ae1000010802e080576d00c59482c606f0b801180c8a78006e02024c000c4af78c000c08001190330ec80180cd464300000480ca0aa3e800120837e40054bc35d400a207bbe8003c08003e500c600801a080348b00240480940800139042f0c831810a96400783db06c0086080ac4500d26880240828057000af080121a32840018080035f00e0fc802804f47c0002080ea11005278805a080685d000764800417879400720801b9d019d2880b608013492b2b6c81264c025003c6080094925fd9c8022b23f20002a080100f010af4800208dc28001206b134000408004fd0317c4803622ccb00036080410b02cea4803c080017503d17c803c0800373080039700b13d00de0bb998040a09da8ef00001c800a24de9000384edc40001203fa64003c0462d40034,
  0x80a56d004b3c8026080a4b9000f98800cbe5230001808000b3025fc084660800665002cc4804e08000590800137049fc9008408045bb010950805c2e8a58004864e7e8003608055b70212848054080d2350015bc8010080115f000da4800e088636900009880160802f81048534801499934400a008000e30121448024074acc005a080c2030090d8804e08040b700cccc802a083fb7b000078811c5e280000040803fe90126488296080843b0115e4805a080024b0c78f88066189b54006a080078d0340c882300800a6f7251e8811a0802f4b0029cc82aa10b0f00020061c3000180815fd3002de080520d0c140012050838001e1996bc0054081ef1f000c0c804e080045d36715880203c0ae800060b4814000ad9bcd8000c95dc60001e08018b3001464801802177400800801d5304a84c80100435cc00fe0800f7f005f0881c2330d94022cbc450400422003580074,
  0x80b5790099548032080789700035080100a557001400806629002b9081c8081be001f2081a91500188c802808007cd022494807e0803607022e90800c125c2801920899bb9000024838c08000e90539e4801e08560e30000a080a0100003557de60803e0802f4506b234801004fe5400141e9dc400160800067057f3080484cd5200026b08de40004174e4c002c08016970c256480ac08011ef009ccc80087a695c00825ac9d80006705a2c008c0802ea300aacc800a080010708001150279910086aa5f94009a080062b043050806208a9a2f00008c833c6900740090578a04006a080103f064920801808018430011708002080017f00e9748010080055720bdf48096025da001041a5888003403d9b000026ff614001e3d4890004609c2b2f00000c80260800709020a2883700800b650316f880f2080152b018acc801c08001b108006530117cd00080801633001004801c027bf400c0,
  0x9f96800004036798027c03708002ba29198c0082083b0d50001088044ca4180001808003df05e9d08006034c9c00480816a2300172c817ada8040003008003fb0042a08006080040903757480280800e95046d948080080012540ca7480ee076cc800183bc9b80018081d933000318805612ddb400363cc6500034100001d6980e8802a0800de50313a4803c080023b08006a300dac5001431ebcc006077adcc01d20803af305fc1082ca080025702598c81ec5097540026121dc8001e031d5c0018080189d011a14801c1000047635de480124b0b70001ed6236c00360806dc300ce28821208090c500316c81928dad8000280800827001dd080540800e75009618800e080114703c524805808001fd00882c800e080006d4b88a0803605036c00a208006a3003d90801c0800ec3003588804208e02c0026083f85d0001588012467ecc003c0807e910001f480ac,
  0x80001d080004f4704b500b42e4b2c00b60806427026f78801c080005308000653e7601008403481801740801b2f001230816809d740021c01f75802ea0e0bdc004808000650270f4801630f5b800140d03d00024027da8003a01ce24000e1fa218006002819800601345d8002808022db0009a8804a08006070056bc8004057654001e31a9d0007408051710022b8804661032c00140800eb70011248072186b5000240813115001318800c98ce7000a80801d41015a60816c080018508005e7013339024e0a682c02080402b4035409ab78700000c802408016930062ac80201b502c002e08169a5000e70802010de70001e07a5e40040080062f0064bc802c080110500c86c804208008bd012f2880040800b9b0041d080029babcc000a080139d0137b880260804bd9006b2c804608013d90015c080f028c4a0000c080079d004038800808043f9002c18809c,
  0x622d4004e0800f95003fd880781a8428003c15cc90005624f9ac00c41045a4005a08005ab1895b882ae0800a85005bcc803a49c6c800201d1d4800400814d4100037880922ad3ac00cc0814e49001b5c801008012c1000c6c804e08000d340b6c08032616aec0006922a3000060de74c00306dd974004808006dfd74b1480e835448c03d208001150d3c20800808004930210b0802e080b309008bd4801e08035c301525880140800089080038f0a87110036085c87f0000ec80463113b8014429f3d000300800ae72813108350080309100359080b40800ddb07d588800a080074f00f93c810a080384100e680800608a6253000064805e08006474e7db8801a08005d10e450c80160804177000468803c08274f9000060800226167c0060080316d000514801808017bf0086b4801208072cd0035f8801608004ff096da480084baf0c00700800eb1002ebc806e080215b019f90801e080f4a3000d7c80c4,
  0xce27a8010e0212440024080b567000b548012082bf37000700801e08064db00ef14801008116b9001e54806e9ca678000a2d8e74002c028dbc003c08000e51576dc806a035cd0003808000c508001bb0254e10246078b8c0330084bb21000164802a0801c090e4160803a08000532c01548014c2dc6400c0082a2d700060480520575a0003008015050dee40800c08010790500b88050080e2af0002c882a02dbe4800120f410c0028082c843000054806208011630059b080220803d1f025e3c804e08054d100459080300802b7b020df0803001eab0002ac630cc000c958c440008080002f08000b5180bb5001c0abb34002a08003a9080059f00afc9000c08006dfa7b41080441c8298000a61f7c4003c5003340020183f2c007801d23c03340811b630002c4803208136250001c080420804d0f00034c805e106b0000083f0d90001208001854e1c64801808011392ce5748034,
  0x804e85010d20801629112c009002fa3c0006080038b00a3f8802401d880003e08032cf04396c801c088a7510000b4802008e52b900003480064f2880000408003c7004bd88008048f08005e081ea4500033c807e08015f7009ab08078022ec0000e080003555f9f48040076d1c0078ba11640032084cb01000070800a08060d9001f5c800e08030a90066208006040964001064b18c00183bab3400480801b6b000b0480260439280054287b4002400801df5002840805e0f2bbc005a1f3710001ad584ec002808005ab0364ec800e080202700137080de0878c5f00002c837606b418006620a024008a1d4a98000243d11c002a0802ccb003530807c08500950000d882b80801183006378800e084ff2d00004c8010219bc4012608007b55cc4608002080139308c884801838500c009a08aa0ab00001880027ee83400340800565a399448002,
  0x8063b300025080180ba0a0007608002a52defc4803e08308a1000098801208017b301070c801220239000240800f590a1998801e080017b080025f00dfe500b280f8380002080a6f7000f2c80d20801c8d0407208004080028308003a100808900180801c810d4748803c05ecb0001e085ba0f0001bc803e08067310161f8809c08007550048808120080115f000ec0800a080006508000c7ae8ff50036bfc4c0000c8dbe3800c6080268f00078c8050c32cb404b608018eb034310804c080356f000a9880420570e40212048fd0001e05475400540800137062284802808339cb00057c80a802211c0006080348107854080020317a400fa5d3798000806a1c800102095980018080035f1dc958802408024cb01c9208026b9f1dc00c6080577d0179a880040770400042151f4400da27bcd80004332580005008002412084e084bc03f178039cd271b0005e08008f9079a1c80aa,
  0x8005cb0fdbf080262aa49c0064cd608c006c080007f1dbdac8002080002f0800167156201000c178ca8001c088b8d1000030801a0970c4011408011270099f487600824d910002c4802603d748000c07451000280800ed52a6ea08008080428900f370805a08038a7031eac801608000bf08001af0357910014081515500012880120800d69183a1c803a0801181007ef08036080dc9300024c801e080f373003258809609381e700000c80564156f00022105ec4003c080485900be5c801e08023c9016338803808003130235a8803c08018491746d080280801645014580801a4649b4002808000ad08002410d506d004e08051c10074a0804e08000616e7c9c801e08120d7000348806c08031db009f90814408005810c4638804860b7a8003c696de000302ab1c00056080a0f1007c548048037bf40052160c2000740800511020ae880900725f800300885b7d0000c8828201b4fc04de8c5458000620181c000e,
  0x13854c006615ad880026091a5c0004080222500ccb4805a028830001e080136d00aee480560b651df00000880400820ba50006d880080801e170f3a4880a208011d71454e480280800a2116665c803e0a1003b00000881e0081450300014880120da0b4007808014bd001484800a038ee0002a032634003c0e958c001e08001bb03d30880186a6728001816b798004408003b303f6b0803a01aafc000c07e0cc00301557b400900e8494000c0801f7b0020dc80260800d2d803fc0800a080a6e70036e480140e576c03d67b4248013e7a3cf4001204d23800260800d2109dc0c802898abc4003c08039950153fc8056069aa801b47d8e30011c0b4fe80030080e27900404880160800e35012774805a08015d7003378802c080048b0089c0807c18e8f80032080788b0072a480100e4474008c0801459000bd480640801871002d9c80ba,
  0x800b9b02dfd0803a0806b390029f4801e1d60a0000208626d700007c80708112b400902f3bd4002a8934d8001209ed24000e0816fc900159880f6096764001eb66620057008026c3001040800c03a85800160807f150120248026c43f700028080011b0275a0800c0800a3971aca88006080006505a12c80080809841000254803c08e9d7d00001c8010080025108002cf022be50024bf994c001e0e7450002061ab1000160a6b67900000c806855dd440016170fe8003c02ffd001860804465004c2c800c08028ed001e6c80320801b310216c880c4084dd5b00036080ec086044f000068800a0801d6911aec480080801ef7000cac85a60800ad914bca8800ad0824c02a899a394000401ce8400304425b40048080358f00132c804e08005db03a020802ad979c40026358040000c1157f80006cd2854004ccf81fc007808000fb010e548018,
  0x55e2403200823c5f000a3c817e080074b0729d880240803551002340800e08031670190fc80160801a2d1e9e88801a080026502b534801c08030df0004bc803c0805c2f000a2c800c0b5f2c006208612cd0000b8807809fae81000008807e0b7982500000480940800dbd00b76c81166209080052081da23000324805602027801864e0cd401145713fc007608006f7053b98801a03932c001008008ad682b3c80060800cfb151ff8808a09a891f00000c802008f0821000014807602a01800e0080b903002d888472080518f001a7c8062407480000a02142c000c08003051ab044801208138430003f0802c08fa580028080bb6900b0888020080227f02bc18803a2bc2cc00260800101080022d020649006408000c705ba4080864b236c014e0810217000378817418e7f000362072dc00441fae0c000608061910038b0805a080457f03d90c80160800223007710800808003a100d040800605c41c0012,
  0x8008234ef7c88012286f74000c082263f00012c8090080051757270c807e080005905f640801808029e902ebf080c6adc87400144aeb5c0006421e5000640800e8f0032b88036587994027e11aee00054050468003c0899800022081188d000264842802080c0016040a400038080676f000230803408008050065588012080109300fe4c803c0801087014a3c8030a9a85c004a0b1568004208d905500007c80100800bf55f1654812801aa04021408029c300381c808c091a5bd00001c80609d38740016027b28005c5c3080003a9273cc006e080102b0278308124087f5190000d88014a688c0001c080017f00c73880303ba3d800384ae028004608003b902118c80260800527a3c8e080e44ffe9801b601f0e4011a08056d5000398817e09426c00780800a8511939480420c7f0800503c9818000a6ff30c0048,
  0x8000e3010294802e28b8e80012b73fb4003e0808cdd0004e88022135e94005a01ee70001a0800623003a248348266c9c004608037ab000480801a082119300060480280266c4004e080028d11c8e080180800e210017d080320812497003cbc801e398c5001ce08018670044e48544081c7ef0018cc800c08108a70000fc80063631980020c3d978007808001a300ee58801608005c900531c801e08006550bf0d0803801e140003008045410007a0802408036e900c748800408005d100273080240d5ee8001a0597a400161596a8002a523ddc00ea4b1440003ca800780144080014b05c640800808000a705cd5080d00ebef00188080044900aa00802860027000200801f39001ab08058080002b0c60c0800808013d50503b0800c19ceb8020a0800f25009e44810e082a7df00032880b41b2f0001e6099284001008061cd00024c806e0800de7002a288010,
  0x806c91000dc080787102f0007c0e94d800c6028d9400601566e40050178cc402ac9e42840024083e7ad00004c800a08010733cfa38803803fd5800a6080132d4277dc800c08005ab05b14c8026080ff4d000de8805e08005d11260b4802c0536d40046084547b000468821208021490bff0c811a0e0ba000d008102fd000180800c06583800140355c0013e08d1e9900005c818a8a0f30003808018df0059c0800c178ce8000a080572302619c801e080abc100034880300803821002748815005371801582330c800d6080033b0347f4801e0e9640002a080049d00450c80440258f400520801ec7067bc080507a9ba0004c0b6328008027dd98002a094004d000014803c02784400640807f430007448500a52954000c020d44001605ab10007e152d54000808002a5bcff548010080045d10aba4805a08000ef024e708086,
  0x24e84000a6049ca401281cbf4c046e08002abb02fd8805a080151f002164803c0800eb9151424800412abcc00660800acf41ec688008080049356cca8802e0860ac002c0802a5500095c800a08058c70003f0800c530c280084080142f000f3080d811b4a000020804f8100076c80ae29b540000a084c663000054801e100004908000b30407110060246d50009ecb44dc017803552c00620800989014ec0806a3e8fd400186cc90c003c08008150d98e4805a01fad001f40800b990055b8813c032670025208001190198e4800851241c00520934551000018800608048e500d68c800e08007db00e39080460801d09002f348038081874005e06f4f80008060dd8001c08004ff0800529005011000214daac000c080351703b854803c5d3d7c001c0800a579605dc81ca081755d000cb083700879f0000c0800fef156a088026d590ac002a0801d89053ea8803c,
  0x8106430021e8802a8d98bc000601bef800dc0800d1f00879081400801ec100b8308252080042d3dd5ac834e09673c900001080161a2ee4000808004c7090fbc81621724900198106ee000780802bf30059b0803a08011390e754c800c0800f7f0277a4801208000b307128080060892b3900009c804a080599f0276e0802a0886a7d00008c803c0814ecf000e748016230808000c0800b23937890803cc5557800440800223007ab0801051bd300006080701f0007d4802408127330001a4802a029f5800060805395013c74806644b29000ae02c1fc0036082a2f30000a8801e08054c5001aac800c0801697212064802a08000fb01ddc0800c0cdc98007808156c7000378800608000831b54cc802a12e208000c1bf9c000503294a000220810e17001b54807e080159b001f20800608005770331448084080079d04bb34802008eec5100001c805e0801475001170800607d43c0024080082730ff84809e,
  0x81c11d0001cc80ae0339e801000fb9280518c81c88000a1af03400680800b1118361480600800241006494806408004a9017064801a080bd610084f8801e08095b700085c80040801efd009e648072080096b04b7208048080001f08000ef285ff1002c07b6b8009408004e100315080021accd4000686d080000a094c8c007a08038e101d278803a08030bf010284803618db78003025a958002608001331c24248076080064100d80080140802a1300702880ca11682c05760802a8904507882ea04e77c00c402556c005c0800a7518a97c802e1adf180002059eac000cbf726c0060c8965c002a08000a30f46288030029d0800240f08b0000a08836590000cc804225d11800180da5c800126f7434004e194358002c08196d3000ef0807c080018504bd68803e1ddb8400a0080259d0166d48008079eac0016080011b1f4640808c,
  0x80a931000da4804e0802a4f00078083cc090b74f00001881a6229cf4007208013690ae158800c085f5630000a08058080024b0e62508048081f5530001e08008080f0bb000430806402e788000208006c5004ed480120ec560000a02a2340002080127907f418803408096cb0070e0801e080dc39000c3c814a129ed0005c08203570013a881ae2320ec00aa0815a0d0002c8806008030370114b8801203829c000a02ed70000221a96c003a08008a500283880861c567c039a2490a80024080416b036150803e08185f900061c801c08053f500191480b67170b001fc080010d017fe880120802737019ac4803608000d308000e30332b900248dd44000740808a23004c58806c39c8000042080d2890002fc800a0804f070010c8801e08003010d97f480020802fed002be8801263f2e4005e0800223016ab880421a639400a408008dd0043ac80d0080005308000e506372d0168080392f0095c4806e08014e700a2d0801e,
  0x5f2080018050478001e080519701038c8038080110510c7b480040800329006cb48042592860002c0800c9d004838802e08044ab00387c800c08014cb02fb148078074bec00060801693052608809608006c5dcb18c803608015d707d1c0803808c8d000b40276f800540ea44001fc0800e6b0065b88072080009d08000ef08298d0024080018d38697c806208029e904fdc880100cd9f80012080288100c2dc80b408f34c009608013d5055e00804808024f700837080141e55e8004208000110d159c81422e7dc003de2818d40006081ceb900139880d402d7d000ca06c66c0002080011b5fb8f880280801e6d003018803008fe9d7000018801a29b8940042c45dd0000626596c0012080fe5f000220803c16ed78001e0801625003efc800c0801d3f03a5ac8058154d1c0056048c28026234e6cc019a047f80008a02bd44001c08038530102fc800c,
  0xdc39c001e0802ecd00b3e0805a08009eb0426ec8072080788300054882e20858f40456082cce30000c8807c08055c902a360802632302c00283c2d0c0030080040f00db2481b28e8380001008004eb0ec2208012080269b0038dc8002080178d002468803c08111a3000140800415a78800121fc104009c0800b653155f480240800259c29ba4808603d9e8000a080108700447c80380839f310002a4806a08002c50537f0801808000290c43808038085493d000230801c1db548001e080155f051f3c80aa080012505bf2880420810519000bec80100804a890008ac802a1bebb00002019e7c00220802b55002208804206d794009208187f70019a0802892a270024e080013d080029302cc55068402714c004216f9a80012080007f08000977d52a500280707ac007e080052f0e1be8802a01cfd4003e08058ff002d38802801e7c800120861f8700003c800e139cd8006c030440001c,
  0x802b4b0665d08054080120d0135788062080033508003770272e5001022b60c008c080708d00178c8130085aee300005480bc075a1c00fa08085fd0001e0823c23f0a802b0080002b08cd488008083896300012880825c6fc400aa387ce0009612f07c00040d50cc00260d84a0002a0804d41003a4c80340815bab0006b480500803bd703f44c80041befac01505361e4000e080080502000080060c31c400240942eeb000014800a0800371024c488018d0231800c60805623003aa480420803c5b000c78876e0801fe7138774800ec26ba0002e08118c900300c80260827283000308802a08007ed061ea4803c080068500472c80460a6c200026aed1cc006460731400f042d1f400a20268680020080cfcd0031a8801e10d0fc004208065a5015cf88046080b7d1001254800c080062b030d2c809e08018ad0f96388018266d98001e09d55c001604eb70004a,
  0x80085f6b6844807a080035f018b00806611ba2400be080006108000ad24469900b6080c6b3005f0c801214a8a8003a2d8dcc000e0824f530000e8802816b34805820804fa90068ac806893c2bc002208016db000f9080120800b29002b5c806608008e9add6c08032080c3c7000134803402121c0024023eec000208005e7027a588066a5eabc004e0802149002cc08084828518012c065320004613136400da0804e3501eda0812c080392f00051880d0161c28003008098c90001c88050060ef8006a02cbec0006080004921dba8804408007c33bffc0804807535001a4a778a8031e0804fcf00645481140806cfd000224802208023ef0a3440805c378ea800940800191036960800601a85c000608001cd00ead8801e08bac4100003c80de0901b00006083157d0000848020d45f94002244eec0006e08018370023ec811208077b30036c080fe080305b00509c803a,
  0x30e2180012227ce400243a1d4c000c0800241266f9c801c309414000e082aa3d00040080de080289705878480580800655009fcc80066eb1280096080055d5cbc74804202c388008008076f1000ff8804602accc001e0ee350054e0814a130000dc8028080008b13c89c800ebe8ec800a6082d01f0007bc8158080134f0a255c804e080606b0005b0811e08007ed04289480060800a1f045e5880380408f8007217084c005aca36a0001212b3fc001c08011d14853dc8162080007104d7008006074b44002a8e0b60000808007cfb9735080180805bf101e6a0803a089a93f000024801a02b8580042080517100056c80120814c2d0001d0818c080e71f0008f883f4080152b0022b08014080032b0066f8801c080d1870049b08006242d8400320358c0009a054954003e080158f01423080400807a690010b080500800cf10b66b0804c01b738016a080029508003590059fd0088,
  0x831ba8007614e524006ead06b000220802e37000504804a275f6800240aea90000609c9e490000148048b78d8c0010080015129e41c801a43834004560b9db7d00000480040805a0d00f4d4808408007c96c8a548030080179b0ceb148002bcbba000040e63b8000608009070122dc800c158c1c007e08032a700049880060800239080059900696d00260800935003ce0801024648000c01000043080006b041a0100c801adb000fc0808509010d188274080005305c2b080020851b4b0000a4801608028610289e0800e0801d1b03ba5c800c08374810001cc81180800029058c8c80960800af31e4fb0817a21db2400c80803ba70004948214255684001808000831d5974800801f0ac005a080631d001390803008040eb003a708160080101f026cd080140847777000068803c0801fd3090cd0804604977c007a07a0b00054062e1800823cafec01ce08002e300a848801e08004d505feec804a,
  0x55c5c001e0801b470dc0808026cd9094001c08026c3077de48018021744000e08016bd06c3b0801e02bbd40022083acc900009080260800053080006d12361d002a0800cf7004e50808808007cf102780802a0843fdb000294802a080862f001f98806c08002dd175200800808000df01fb10802a01a374000c075944010c08000a3080010106d345002c0800955001d8c80c60aa9fbf000008801e0800683097124818409746400e40255b40014080181300246486cc05b274001025f7dc000608000e5064410801208080ab00194480200813e7700148c81060800d7956a2a080200bd3e00078d7b9100010043ad0004a083b7610001b480103925ec000808068990028cc800a0800b29127548801808000e90134588020080c6230021388010080040f223a588078080154100c288805c08160b10016c0803008061c7004ba0802a08115cf001ed4800a080bf5d0010f8806e2137940066407b9001ea080677900cc3c8332,
  0xd445bc0018080d56500054480340800557013434802a5836680044080023905758080b20f4554000e08000a3032e0080660800d3f0510ac802e025f0800724e6744001a076ac000720804b4900031c800a14ec38017c08000d3080013312ee3100425b5d9c021a01ff0804f82028a8007208031ff018714801a080244d0250d0800c091ce80030080741b000398800c0804855002c80802e81f7bc001408013270016b4801e0fa940003c14cdb800420800bb700e0fc800a01c4100030080161525401080020801ec7079bc4801c080055d031a9480620807925002b70802808000170f0000800208800e9000094800c1b309400120385c00016080098f4d6d0c806e43f11801c00806ddb0110b880023847dc009c080006107293480460801a11025170801e3698f400320800fb30890308076080a75700dfbc81a0080b6c00a004cc1400c2021fa00592,
  0x8000e30cc6708006080052708938c80180804945011374803c0594a4006a06196803a40800611126fe0841208002b30d119c805a0802063011868806c0801cc901ed50801227621c001408013451fb814803c08098f90002e48012064f18000680f54c004016bc840024080022300758480622c003000de3bf4a4006c140c1400120801db7001658807ccc810000360805d6700114c801402faf400061be6e00024116db8000c58a800008a08000b52d20bc8004c20f94005468738401d03d1f5c002a080017b144668802e06c00c000eb103b00040090d50054808020110049c081f802f950007c0804cf10007c88024080017f286b90809c1d19d8006608008bf00435c802a22d02800062527a400020801dc5003a1880340c87c000060800ec306e85c803e041a08003a081c0c90001a4804a45b6b0001e,
  0x800c5b90bcf880840469000058080242900915080140824d8008e08030d1000abc8006080023b009900801408004a92f4db8800a08022390201e48048080009710737c830e08043af000908808e307a04029c08898400305a3d04001e08044a50394b880160813a6b002e1480300cb034009624bc10000e0800a6100f74c800a08001670138c0806c4a2398000c041d30002c364f78000c7404a0000a0800acf8c8c8c801e080026b0a299080660800649002ebc8012080031300c8a080020c01b401d2080025f5e9d5880b609a21b700001480402dfd1400740802e9300132482be1c109803f41095c000242f7d08003608055b7003e4c810a481868001e0968fc0022437ef80018081c6bb000378803c080078b06d3b0803e080159b0251d4805a0802dd303eda0810608000a772546c80840800a7f10353c80080824adf000de4802e2cfb20001e08001a3116c7c801a,
  0x95fe98002aa27e2400080804c8d005d34805808043f1009e64800e1848c800880b9478000c082e3370000f0805a3996e4005c0aba94000a08007cd07f95081140800a39001d28823008002ef008a58801602d2940636084e6170002d08008081127f00016080040803fbf007c688032081123f00012480580d2834006208405950001c08034043008003e48b08c001008015910035dc802448690c004a978aa00028c82bf0001a080092b338084809c0805395005b5480047e0174004e0a4400003e54ea1c007e08000950ae12880280800233080028d0246a9002008149a5001c28800a0e8254007a080134303785084368137bc003202d16001900800061067b00800c0e21880068080013d038b8880180800301006a88806408160a900012080440fa43800340808d0d0048f0804e08000b30973748032080016f0389f0801e2c2aa400300813751000ac48246,
  0x8004a30041b080700800bb764ca10801a07939c0016132690003208eb9fd000034811a0800d6906a688803a3b126400501ac1440064080002f26d72c800608000c7016ef0800c01ace800020825285000f74804e08a4a8010802e9d8009a08055b101ffec80a222191001da084494d000264835c081e917000874802208021970027c080020cc4340016080008908000952075d1002408007e1128d78807e8bbaa40008994dd4000607f0f00054bf594800d808068450079a88006080075500b434826208001b708002f501ec4900080301a8001c0800935039e4080080800dc9001ff0801808004d502de00802e08029d7000ccc80061a43180024080023921f75080681d9c80014a3a412c052e2d0b9000ae112d0c010847d554001808000d307447c8064080003b043e2480145a8bac0052050160001e17de34004e080061700715880120800df300972c801e,
  0x80028d005f9c820401f3e4002a0480800022080094f0053c4806c0800e5d0c7a7c80441cf214002202dee8000608004cd03b22c8012964458005c08009770b5f90837e089991100004483120b0810002217cea4000605eec00036080038f45dfec800e84d568000a17ad8c000c12c03c001e022650000c337d2800240802065037470801a0800047041ecc80040807b190161648002080b4130081b0800421d8a800781b7a5800800676a8001008009d96bc658801e080531d00f15c805a08006d3002da8805c080008b08004c103a7510040080144d000e708054045468005a08008f5432f6c805a080045501fb60800e0807a0500c1cc804608086410088c880120c33840002080042d04ba30803a080042700594c804e080035f8d8b8080480800a2100285084a008751190000b082980800acf006780801a08a1b40018b559940034080826f00317481ca0800059436b208018,
  0x8010791ac75483de080037702a660824608015f7046e9c84bc0800bc300429c803845b54c000c03bccc00040810fd9000c9c801e082971700021080082adc40000c5fb088002e08000c108abc48014080010f0d45e4801c05e6a4001801cbfc000c08002c5007674800e0800b2d286258804208003b91e965c803023b7e4000c0804fff00055c80100825f45000dd4808c0938e71000014801e08000bf804008805408000b50800265016271004e0800cb30043348016080003b07624880b00aab1802200800c2f31900881ee080042d02279c809a700bd80494080c83900151080a6c5376c0012053820006e080022d076eac800442caa4006608bc7dd00003080241e2238000e0802b3104a8f480040806e7b00b5bc801408071fb00a21480400c45fc0014064b4400480801727000c7480120d66c0001c08217c100025880722df09c00181a7a14001a08048a1000340801208018df01fef481e0,
  0x80e017005700802c0800a57143c3880360800c111577a480060ac070000c023f78000414a390003c3df698042003eaa80050201818001608004bd3db1ec803008001f316e7d4806208002653bb5e8804808084f7004718801203097c004c9d629c00080b351c004802c3b4001816fd9c0064082af9700086480060808c7b0005888056080b647000d34801202403800520802335005d848018082100500020480081a6adc02ee082de17000448820a5268c4046e03b5e8000a080041b74f334803e08816250000c8801608029a7002ab480605264c4003c080c1db007a64803e080beb5002468800408000d3024d808012043bcc00b60803cf1001f1080060800ad92a9c348052661ec0000c085e129000228802647a62c000c18fa04000412027c00180802f2706e1e48066080c317005940803008003d70168608008080042501bc10802203cc9c0018,
  0x8020ff009b58806e080195b0038ec805802a8dc002a0804207003288803e08098810003a4800684bc50000c0890d8001c08009590079e0809602592c001802b65c004201a04000a20349ec001208000c508000e90541c9003c1195e0001e080091d02a7ec808c08027b300da5c802a2de888001c08005e7047400807808020510708f0802c7d213800400c79c8002a080202700099c804a0800c0701cc70800a5ead5400421702c800da273944002e08004934137a88056474154014e0814e0d0017a080d8080002f116f7082e2080077300bcdc825815728400600802f2900081c8078c757140038038b6c008a20ba78012608004fd37d1a480a0080325d000624803c080031d051aec811a08004a9003e10801e0801ce1022d0480320961d00028080529700bbe080384639d000300809809000df08042087b1f7000124800608014b7008480802a06e9440016,
  0x1dae1c0038083f3a10000648070ca8e64009e0803fd300749080e40841d801d207370400140802a55001184800601b2b000a808181810003e0801679cdf4001821addc0060033c84001e08007c3098d78804a0883e1b00009480be08042e300829880801b73e8003c080035f06a94080d80905ebd000010818c0801c190018c8803a098d74d00000c812208000e305b1c081c201dd5c019642dd70000202b6240016080ce4d0082208060080063db38aa082723ad7f4004e0800cf10bafa0803c0807d3f0126f880100801d99073f68800609b305b00000c80085291fc0016727ec0001e0803edb0080048012037ce0002608e0e4000c6849ac000a0c61680048080015d02a228804e0800c6d0045848024197acc00d4080452b0164cc80f05b23f403de080006708007bb032b910274095af5500001881a6023dac000c04f01c002e04a0e80018,
  0x86453100002c807c0801e4f0334a4800c08000e501782c800ec31bb800280800c311d68388018080013d097098800c08007eb327e40805414272800604af9e8007a02b6e404fc0804e0b02c70c80600832b930001448060080045d5c126480301785240138080273701773c804a063ce80006245cfc000c0803c6b010354807608007ed047ce881bc08007370310808086026a8c00c006a52c00340819eeb0006b4802aca71180008082f3150000e8802ed1e02c002008001df05927c8054084b7270000948006086ca270000288016083ec4b00006c8002279f0800780800577006d28801e0dfb1c02ce080240b0091e0823a08007e13f74dc800208046c9001208804e02ad9c00100800e35013f4480b432a00c00480805e2101953c8066081ecdd0000d88042034ee402a00810aa50004ec8026bf4a8800400801d630d525880143615d000780860e830000408016080020900c5f4803c,
  0x816073000138800c06c48000f81185d000720801607004f348196080048b4b55808032080426105810c807c0aa1b4009605d3a8001e08001eb06e91c81c80804faf0004bc80ae3c201000020816cbb0000d480420b259800de08002a5007c8480d8418e5c0060037ffc00240820f4d00042481ae080064d1700e8804e08233dd0000fc8020080082100341c80ca54415800420331140092068c2000240604780030080c0bb001118800c08005cf003160805e08443930000cc80440812739000374801c080e93b000294800808037f7002edc80220820509000090814a0807e9d0004bc809e080009d019000811a080092309cf6482140801163258b3481b8080307d00be1c805401fc9c008e02d0f0006e0801bf700139c814ada2f00023a7108cc00580800d8d01b3fc800c26730c001e08001b1080043f009df9003e74f684006a0803703022788800c698160000808195590001108006,
  0x80417b000390802401e348005c0959e0900001080240e78f8002208001c10144e4802a12e430002405ef38000c023130004e0915a6f00003c80180802ce1005e5c8054080374903879c8020083cdf100049c807608002576648f080060d9eb400564b0c080070081b92b0004088038080830b00029880e80800dab6b9388812208008bd2d82dc80b21e98700078080061752b00080f20800cb3076a0c808e0808c6f00450080980817ab90000d0801013ab50007a08002e78e372c80340802197002cac801408068ff0003ec801c0a4e44008a08024670131a080981a9ef0017e080052901bd7483740ca39400d20527c8007e01d42c000a08085db0006a8803808115f1000c58800a0803e6302b23c80b608403ff0001a8804cb13030008403bda800d401a1a001740806e8100bea880185e93a8002e086cef500009c801485bee400760856f80026080913300094c803a,
  0x800b2308c6048036080b50d000228803c08035bd045f3080080ca42001e6080103d0a03cc81c80677d40004080848b000a74801837fd7c00de080085306b73080240800233008778802a080063d00adc4802a080094900e8e083085b73900382080415904b1ec802a080079d0065b8800261c7b4006608042dd045188801808008510d86688024038990001c144dc8001211bee4004a8b2d4000400801f51002340805608012d10017bc80220801da50c20d0800c04d9b8002a08004cf09777c8078081133900041480087903c4003617e6880006080154903d84c80160801237002ac08080080092f100f4086124cff8400dc3a1bd402ae02b4f8000a08d7d400141044ec00280800ce3003b4c80120805dd3017d788032262acc0006080033b013c58803c08029d5004e10808808009fd0139208008080072784a8108004221f8800480800649005238806e0803c650007f48046,
  0x805fc5000ea0807e4d871c00020801aff0013a0806a29f7e4000c01a07c001204abb0000c113c58003e08021d707217c80060328300046039f24003208003fb080049d008e01007e082d93700037c80280801aad00e9dc80120801945003c308026080011b0fca94802a0805d4f00ab70806008008bd09ead080b802b2c003ea0800b8d32c87480800800b150c2e2480a2063fc8008808010b11c1da8815c01a6a000f0080006708003d704b601000c080006114b338802c5037b00058104ca0002608005fb08b8948036145fa80054080d08100038080220811d670000e4806e05cf200030028a0000843b2c780016121dac00ea08009eb240678801a08084e300a1ec8006080067f0485a8808408063eb00191080120b912c039608011a70620e080b808011150ee3b080020bd994011408001190187048036076f8800060805945002c74801e08031db00163080760807c310054b48048,
  0x80023931c6c8803c080058f1e82e0806008001eb2884e0801a08074fb0002ec803c089ab1700004c802e7d9808006607644c005609adf35000020802e0800cb900171c8032441c200010080149f1de980800e1d08f401e00821a31000164809464bf9c02300800a750046c48006080031d1c1990800a081c8530012248174118b5403421063b000862079f4002202004000380800859586370805e140cdc00500801b6b044cbc800a080455500ada0801402738800160800509071ea480060808927000f00800c08000d304dfe8803817a0c800100803979019158802c032c0000180814d53001750806c2f69f8001608006fd04feb4801a0804d83000da8806608035a1007ae480ac0803aeb00a86c808408100790021548038072ca4016208022f7000d188078187d7803f60801fe70306a48478080080500848480080800f6b47adc48016083a9e50003f08006bfac3c000c72aac40036,
  0x8004d500ee84807004845c001a080023b932840811a3714dc0012c0cae800f6024d6c016c08114070000fc801ea3759800fe022bec00340805527005e2c804ab1d6f0000a08001f70bdc2480560817d470001f081000800107720ab08078080062b0189c0800c08002870d7da8803008009c70ee3688014080121f2b9ee0806c080026b9c8cc8802a080b46500049c804e090b2b1000038819683d4a4010e06e1f00132080013d00f0b4809e0842f170004f0822008115d9001ad08050050bf002c20802a8300324c801a03de9800600cde88000a08003d108d39c806208008410038c0801608043b5000fb4800e0b0fe6b000008805a08267310001948006264c38000c3779200106077d840038080074b0088f482580e593400160819cb10001988030080121d0074b8805aa8b9ac00e01ae84400460800b9b00259880566419b40018080128f246a2480220258480018,
  0xbfef500026080141b039d3480820802c77006a2080c008006790c0c6080c6031e2400180800097873e7c800227cf2000040803023007ed880480800175134ef8809e0d346c0040080044f0035c481d60808fad0067a080d015f90002420800b1101fa14802a08014330014c8802802c9e800360800b2900420c8008080d9eb00265480280d4d6c005c08076c30002ec8004aa26ec04cecceeb00006081567f00204c80447c9fe4003c07e7b4000608006173aeae880900a4978000a081b59f0007d4806608000c505c178807408411bb00019080180800e95001a8080726aa2b4012408000fb09827482d208037df01feb080060868c5100023c802e15f0a8000808002f901ee9880640567f0000205a6dc0010085e21700003c806e08095750005f08022081cf2b00042c801e080e969003c3080142d6f38001008009a9150b58808608077ef000b0c81000809cc100074481ce883e000116,
  0x801b830028e08096080035f005d3c801a08000f12b100080407459800014080364f05f828807806fc38006408005b3004c20806c08013930029b88078d47588001405b4f000cc0234b8001e081193f002054830a0806db700328881f408005fb00ab20804e067e44007608650a7000048800e32d514002e384de0005408001af01159880480803c89003eb88038080d5970001b883f0039cf8002e0816baf000c54801808005e7002cdc80020801f51003278801612608400020853e25000038803608023510bcccc80060800f59007fa0801079b300001816b9f00024080142f0052f880780802969022128806e08055b100125c819e0802cad005f80829a1bba5c00c04244d4002e080013310575080060806fe3000bdc800e10bfe8003c021d30006608007bb03cf64803a0801b9101fc50803e4c0c0c00580844bdb00051c8078082c4d300027c807208000bf01e27080240801acf00cdf8800c,
  0x8015430077dc8012080157d01377080d4091e9800302aec380012080040f518f248018080009705131c80040800f950b712c800c34e50400140807d9f00042480407e58bc00aa170e88014e080058f01140c83d8087bbd50000cc81320a80a802be08a9e4005c0800ec302cc5c801e080ddfb0004b8805808020b1001c988002080569b003184803a08000b5029e5080080801307193600801e0802fcf003ff4800408001250156fc800808029ab0033f4800a082dde500016880500800bcb01c8b880180804eaf003148801e0a345c0018080026b15e9bc800c08080ff0020bc805208009d9002be0804e0801597205c7480e00a352c00f0124c3c000a6332d00090089566300003084fa04cbc4004e0abfe000ac091338000c08051250038d0806207b04c00ac0372b402de022978001e0801aad0094dc800a02c1a800180800d2b00208880060b2bfc001e0800d00018,
  0xa660c8000c080e39f001f208018080003d4761f0802a08004d5010b6c800204775800e805992800061666ec0026bbaa7000720801475234f1480100805d6d00033c8066081b7cd0001e080666c86640030080008b08000d3b3a27d0026080af4f0009e88052141d7400e00e959c003a023490015e080022d0157dc808a14f500009608009c70692e48016378078000c0c55b0000849ce8000582cb410001208002f5009c848018399f3c00120800df3010338801e0802581008214800e042a0000400802cb3011880800ebe2d34001c0841b0d000474800808777f100013c80720c8a88028c1d1c600026036334052002c9c400060800427325848802c08031ff00103080900802d1d095ff0800a92ab04005a3cf768001a0b8c6c0018080018d0acab4c00494d7e400502f24540096080015b18ca708078099b9110000208016,
  0x800293080045500f061001408096c1002ed8810001b4680098080004707bd588064080051709ae0080b447ab88000c0800d210e7d8080560804fa90069dc807c080385704362c80500801d21002344808a01ffe8009c2b823000540528b8000c5ad0d000c408000e906ed48800c080058102f3d0804427ada8062a08007cf00aed480340803b5901a964802a89c658007808006072bb078800605b59c00320800a7b002b188006bda354000a08051c101b678801202426400300800c11001af48030080bd8b0030b48014b8c47400160801615081240802a26a90c000608016132831a0804229f244003c03f204016401eb2c00ea08f07800220800ac15f2cd4804208001f3b5d280809608069d30077ac802408005650041648054021e7c002606234800840801d7b131cf0803613fc1c001008327dd00006c80a8048ffc0038080855d013634823a080862f000610834c,
  0x8054e9009584812c05e16c02d608000ad032eb880100803b710003d88008112618001c081c739000d20800e0801e4d003cec80360616180022082a155000804801e336ca8000cb32f80007e13a31c006c16413c000c0800af111b3a480320800e57243970805a0ae77c01da2dba9800b259139c003203cd000034068d48000e0803d37000904802a080037100f9388046092e4b900003c80960b3d300012080024b1e861c8074080006d0800115331145001008377e700030c806c080ce990002c4807e08005ad00ca5080ba826dc401740b51f400f80c108400ae609d2800245b3d8000760800e277138d4804a1246000064b3e428047611afac001e01ab7000220892bc000e08002cf15ed50804262282c002aa7000800940805aa9029610803ea7e7fc000a0801a350010e0805408015110cceb880d20e922c005a,
  0x80465d00804480600804d050016cc801805bc94004808117710001f4813808005f30882c481fedb1bf800f60800e170139f48084080160f0896d4800c24407c002e508770001e039a14000299b650007cbbe318002c080d4b1004f40800c0800dff01097880340801d0902934080121df7cc00660c1ef0007e05b9a400140d10b406d0137bec001208005bf00fac8801408081c7002e4080160802e3302a294800608d21a500001881220805df10033ec80160805281005c58801408005650075d0804608011d701656c80de08269bd0003188032080026906946480f608021b30008a880220bb97400020802501026f308018080262700b4e0801802b4b0001e0309c4008e4bb718003c1acd60010408828790000388198d62c0800100800277022668802a08000a70ead44804e08030b9017988803c237a20001aa4300c000a02c988017a12bc94026c,
  0x8000470800095260ac1011603732400469c400800683027b800340760b0000e080ad45000efc8052b979900158080909d0001a0834c08004ff062a78832608018d7058f3c8078088924500007480640812c53000c24800e08011c3029ee8800c08001c901793080ee40a7e4008c0816d2f002474801e02bb20005408005e70038a8802e0800aed0030cc80060800e7500fbd0801e080025708002a101056d002c0802a2500509c807051e58c002a08008bd00c2e8801a60848c01083e2e64008e08873290000d880300814a1d0006d8801a0a0edc00280a75d40014080085d018b44805e0901e002880258f0024618d61400b4430bb40066b1ba900258080013907c86080360809301005364801e080e369000498801a229154004c0e3cc4005008002cf794014803c0801d8905986c808e073a58001a1e1334000605bd980018082ec030001d8809624c244003c,
  0x8088ed00dd34810a145130023838700000621dbbf40340080092301bad4810a07c298004c437f7000742cf678000a15d3bc0014080bcff000a3c803a080f637001188803208038350714748066080029508002f9010b59000a75669c008a08001910bc5e080680800e3b669b9080240800a49008878801e08dc32b00001c802e18d4d000240857d15000168805408002ab010f808072074b5c001eb1d4a0002a0816df30000b4812601cbc0026c0808acd0003588030085e9af0000f881246bf7c001f217f97c00b6142270016e12721c0120087e0c00d636c318000c0297f00008080001f08008bf07b801003408035bf000d688008039928007e080013d1cc7d480340801ebb0011948008080458f0069f48016080743f001338805a0800443003f84802cadad1c0018245adc005e080006d08000ef2c6131001a08075b500961c8088080838f00a434806008001b1031ca48096,
  0x214c0018a0807beb00cd5c801a59022800060802467006ff4800a32fe3800080800191050d0880b80807b01001c0880088a5638000a080035b004524806c42aa4c002a08000e508002f5013c69006c01aaf0003608005e77629b4807a148ab000180805c770018a0829a080c5410008e48006080206915a9a080160855ae300009c80d208002e35cded08066080122b01731c80ce080102500ec6884ec080261505cb708016084a57f000324800c0872fad00008480180fb58c001e0800c83204f608006080753d001ca48006200000b080001d21b629002006ef38001208046b1000424824c41a254003438f70c015e364a98000c0386900088080009702ff40802c0848493000058801c18ed900020080002b08000ad7d7651001c0800647dd416880360802ee7000a2c800608082cf0003c0803c080035f009c18808c08003fb065d10800408121cd0015a8801208029ab00624c81040a501c00e85378dc000e631b700046,
  0x32763c0060080033b02d4d4800601b9c000680802149001850804808004c10208a0808408008c301e3b8801c0801a8702616080360809d310001bc80384c71c4004e2263a8013201fc040058b939ac00bc080164f00107c8094080024b4c8aa4801e08b84e900004880180801e07003798800c080010f080064901773100325faebc0006080526d0020808072055664004e0808e1f002900802808002650c97b084ca0857ec02c23ea1f800b00783980048086a885000038801c074130006c08003e502a948803e035e1c008235cc580020080366d001e8880482c070800100803ec3027fd880840800223180960800601e57c002a08011c30f3fc0801e0804b250156e4803e0802f7d004958800c080065508d190801e0804f81014c5c8094080082300efdc807a0800acf0090b880e20800eb100102c818e080026901eff8807e0855f49000094819008045610216fc80da0806a07003118800a080010f01932c834a,
  0x458c000b4080bb910062a88004080006d03e7308038082c8f70001a080460d07ac015008002bd09c9cc802c8084440022080250100b118801e08005ab3c61a480382bbc6400180800f0b002a5c804240f0b8000a08051b9002964800e0800371042ef8800a82c94406ea29e560012c08010c91f0f3880b01079d8002434ebe0001e08002a1052994805e2c0598001e08097cd001314802c08000ad03274c803a0801ddb0032a08026638fb4002a09ce000022a4d4740032080bea90012c8801c01caa0002432f23800207db6580012174164003c21611c00780c642400b8080163d001ddc80ba8c521802661eeef4001236b618000a0801f7b028974800c063ef4001a081997f000368801005e75800aa08c3a4001e080869900215881ea080cf61000c3c82cc1ea9c401c008006d9003684801408001250251548004,
  0xd42a64006e080139d01d900801c08002812b6c6880020802b3f001064801c080035f005d0c808608001d31a7b80800402581800680807895000c38801ea38adc00ba05ed18000c0800ec300f0a0806c24b4880034c10f200252175464054208006530088b8803a4d17a400600800be1003234809e0808609000ad88010db7d2800140801337000bc0802a08001390678f48046243ba0004452d91800480800ffb000ed8805a0800dc70015f4800a080041b020d0080300803fdd0068a0803c95fe08003c080038b065cd08020085bc9f000190800c0f3e78001c75fc60005001dd8000720802d6108e0b480a8061bf400880800397005acc820c0800f7f111e1484ae081fb3d000168801849582801f431c79000420800b8d0030d48022080036d35d5588014454dc0003c08116f3000ce880460800049080037705d93d007e080048b036240802a08001d317ef14801208019a90045d88044,
  0xb3174002e0803ba700d950803016ecf0000208023330009a480420800061340238802808014bd05aac8806e37e0ec002a08001cf080038f00fec9005808001850499f8800208072f5000c7c805208003f5217170801808043f90024608038084e84b00025080762677ec04a657ffe800960f97e4002e0800b5716df7080185dabc00002080033d0061ac80101051bc00720811fcf0000d88014027a9001900a2b10027e0805e0700b36c800608001f300d80880640800f7f29af608060080016fd80c608042080451301edd480145ed06c00161f52b800440307000028026d9000a4a3edb8000408008272084a08056080478700375480780d5614009408008ad01f8fc812229bb0801000801039021ac8801a5f27cc00c4080046900909c802c08007d3005144802e080276d0070f88246080037104821c822e080006b2571008120080e311001d40805008024bb032260800617170c001c,
  0x80001d5dc7ec8006367ef0006e7855b400a0021c3c002608675830001a88042084d417000254801051cbc401d608009c7030cc880120800a3926ba2c80040800e59016e2480120800a49004c6880d408004bd00d880801c0800a9f01cae88072081db150002f48038080211312f8cc808208000b308001bb0e79f102b41168e8003c14ae3001c217cc3c030a0800cf10027d8800e06ce14000a080016105af48801808001cf080062f00d219000e08003f1003b14808808017272b103480200bfaf40040083bccf00008480560800053077d808022080562f0007a480ae21c360003c0805a77006708811a0805111009ccc809e358138005ac86b04000c080bf5f000154805e08058f90016b0807892b680001a72478c001c391614003e080064d0e52b8801808008e1072098800608006a324339480d208024290013d881260801a2f0d9ab4816608260990002a082186c749000340800593021d688162081636d00027c802c,
  0x9cffe40024083614500006c80060800a3900901880180806e17000b28801a0802a2f002af48024083091f00017c8082080059f0aa7a8802c080017b3ed2b080402eebd000ae080f1af001854800822d044001608028ed03ff18804259277c0038065ec4001c29c58c000805bff4001e0262a000040800239011bf8804e083391300009c80060801ba704767080900800b0300c0f08012083908900021c801e6879f0002a08b0249000024801408025ab017a0480580801945000bf4843a08000ad0b1e30814208a90bd00002480540800841002bec800c0940f0b00003c801408014b7004b8c800a08005570fe010802a08073e7002e748008080063d0d51c4805e0426900078307a4000da3572240016080017500b2e0803c08002f50109688030080022308005b3008119017c458d1000880800a6f42fa80814408fcd7900001880560803a790007dc8006080062b1da8c0801e5e7594001008000a7080022d076d7d0026a41bf8002e,
  0x80017f02745c80c80380a4003009e284000a072ff00060153450001808002ef080040700c241001808000ef0226b0805c114cb8001c215220001a08082150012c4803408000899d9e3c800833ffdc004008017e1003c0c80140250840006080026b0093408048080026510c610805e08001b103bb7485d60d15c800420801ead002064802608063770029f8801c08002c5ce0f4080440e71b800780801237001418805e0803dc100377480020801727238738816ebe373c002a08048f701c258811a0c3e4400960206080096752cfc00066a3c40000c858d28000a38efd4009828d3e4001008006df00855c80140201ac00180feb34001002f6ac002c0801f970230448010080032b34191c804e02e0f800020807b77000244804024ea8400620826d67000350810e08010a50067cc83660e681803d289ac74003a029af00072,
  0x34fa40074080363b00dfe4801e318fe000c40803e090020b881d0082bdc900095880b808009350024a8803208018b901f03c805a91135000060ac62400ca0811bc30000f080180800dc902bce0801a32c2c400580ac8fc007a054b780004080159724ce4080440b9b48000a0800c5f83baac80140c0c1090000048042040e58005a2eca3c0016030b88002c510dc0001c1207680122081202b002b0485da229890004a01a614007208000c10c74a8806008011fb00cf2880180ecd080024126d60001c08b6dad000018804207c6bc003608003d70800883004009003c0802c81092dc08038080125f003c10801e02db3c0022084a11d000030805062ec30005224c3840018080156700135c800c74403c009e01f5e80016080652f010734801232b698006e4cf1cc00de08007cf1e56e0836a08004e1040794801a08004d51aaa188532,
  0x8064db0234788008080325d0507088040082f5370003188006645564003e86fc2000166ef1e40006311988000e057fd4007808006bb011fa4805e080221b05ac60805c08210b9000118801c0cc2d0007e1de2e4009e047948005a0868e13000074802a04cff000040800a1f562fc8801a08001f38d898c80640f85ec008a080033d3b5bd8803e8e3c64001c0801f510111b4803e080d98b0023088078123b48000608001b100b20c8070a3440c0494080170f014f0c81780801bef01e5648036080e80100076880600800ef90016f8802c204d9000040802d43037f98800e08000b308000c704b875000a05905800260815d85000a3c812a080164501921880f6b0accc01e6080001d10ad60806e080006102932480301c76d4003c08003972500dc801e08018fd0013908036081996300047c80460824fbb0000a88134084709300023080541170e800181dd2780078b1a1780022,
  0x878ffd0000448028080276b00081c808608271570007a080060c84c7900000480a6604c08001e08016130dd07c80902f0c34006808010b10035bc801608005bf06699080200801ad7000a9080120f19dc00280800125072f9c8072037158003008012c1006be880f809b438008e3cee8c01dc080010701fbf4826e080477d0004388206080076102d70c8072080285107067881387cc2f800ba080356f007864801608059f5001998802a084ce8500039c805608080d7002dc8804e083c7390000bc80720e3818001605e4c400420800b8901f518801808d0399000048807208001eb007bb4803c08002e73d4394807202d5e800da080275f02806480340805189004a64803c080010108001f7048d2d000603be6800060240b4000608000b56a338080a20676a403bc08011e70044a4846c080007f030b4c8036080a6cf00018080560606bc000a080006d0477c0800e2b1e4c000a84b3100036080055d1c863c8036,
  0x184b00000208285c1000404801808000b301c24c80703a70dc003c08033c1001b6c8044db1324002a080015101146880724faf0c01300802d1d007284800208002c503a7f08036089414b0000c480220494a0003208001370b392c804208168ef0010588010082554100007880de08006f10f43d4842002ecec03600805fc50059f4801205188800085e2968002419d720000a08059b301e204801a0f76e800122c2354000c20dfdc00480580f400645eb9b400e618072800ac08003135ef0e0806008000490f726080cc09e41bd0000188140080018d03c0588088081be110003488050080010108001e715cae9003008037d5001d688028407418000e27647c0046080010d46ea80801a26bf34000616e94003d203281c0204080025f1ae42c800a08248ff0004808002190d5c00ac08010af047dcc806610d0e800440a6f599000010801c08030e50029b8800e,
  0x8fcb40004080177701a334801a08e4e0007208008f9001e44803a0802c770009488020099a5801c6080422905567480485a23dc006208012b9007108809c05a4d001e608024bb015dc4828201f1e00124080055100c52880240809a9d000870806620928c004e043f0800a213aba40048c5c55c0006080549100d098800c0809e2300cf90801e80fde40032083456d000070803a0802e3f025ddc8012653a7800a208056ff0032dc803e0807efb00b5288076080015d093684800e45f770003607219c00480273bc00781b2c540078080044330dcac801c066654005a08014750017b8803c080220f0010b080180809e87000d8081d604db7c049074d7a4002a08010b100b8e0800c07aa4800140466a0011408086cf001a18821a0801a4d0dbec4800c08009f50030848090d55dfc004201ccc80014d8b12000520800bb900231c801e,
  0x96cb00036114b9c001e08044f90283a8801c01d970039008001199acf508062080018d08003ad0095ed002a366bc8006012b348009c91d380017a05e85c008a090fdf3000028814e08047ed000984800e0800829225d40803c0836929000518808e080285100d764803e08024b5028b10804c553de8002cb32e4000300800b9303b920807c0800bfb002448806c080013d018ff0800625b54c001e0af1880002080380b04fa24804004206c0024080e4d3001914804e2056e0001a08008bf2f1e9c80a8080e1710002d480e208007f70188b88258080035901642884fa0879e7f00004c81020a6810000a08086210052bc800e08006f70102408024081de2100174880364e412c000a08004257c0c98801a08083cb000b54806408000110d9e5480c8084ced9000064803647c300006c08fa08002a0823e09000df48010080144d05535c801e08012b3008a48802a1ea164001e0800d0f075fd88026,
  0x80010712adf8803a08004690c5c4c800c086ea7700006c8026026750001219447400480829807000adc802a795598007e50720c000a0800595003d08805408000d305787080a808005c90027608084a9be28002004988800f407b330005008001fd08004e10196d1004c0825507000df8804e0e618400386695d4005416f6c400c6744208009a0801ca50fe46c81e01d3e5c013424be34004c083326f0001d483480277bc003e0802ccf0420b8800a174d1400a208002e300552080240804e53000498803e080795d001c34803cbdfc2c0090085f3c300013480540a4af4004c2c3334003808ba61f0000648030080025919167480161433b8006e0c0724001e055cd0001606f9fc006e08005ab028138801c1a1d500012080801d00609c806e08004a3005ef08066080059982e4fc804e08018490010e8800c1ff4500012080d259000134801e,
  0x8631c008608057b500056080362b6814002a040a600052b29b9c0002082384f000328804207be6c000452a61c00500f5a2c015a080077311bae88020080043f00aa6881e069dca800c40f9870000209c1483000014801c0705fc0032080015d0762708084080045501317880700802cb300fc1881c4047240040ca27128001208000610883bc80500f3704000480db64000c080112d02f55c800e45eb480024080065b011ae0802418b758009a08002ab05280c805608011c3001d38801e58726c000a080038b0a6ba8802a0801db7004a7c803008ceec004402446c001e123f10003408000b508002bd019849000c0827f91000bd08060080257300c51080902c53b0013801bde0003c080822500541883ba18b6dc016a0e4f2002143a11a8003208010a300467c8132063430000c02a2d800460803cf10404ac8002,
  0x1240b8003a08114c500309c8024084f0b700011480243f5c4c000608001c907ea68802008002ab28e368806c2cfec0001e09315b1000014800401fc740078080017b08a774801e045db0001418d52800304838d8001208000e90ad0d4805e6e3bc800721f196400d408225910003d48004115e9c008008053870145e480be08001bb00de7880620800095080017501dc55001c21360c000e080dbad0028408030368da000040806d3f0002e8804e08269b10005c484ee080e6c50001608060084b6730000a0801c0a4b98007242afec005a08109db001c50804e08000c51139c483c008028d906048c8002041db0000c080eb0700669880640801ce101f4d0802c080ae05002938801e01aeac000c0cbe6c0036080b9d10012088018081413d0000b88040b381b8003c080811d001a1080c8080004705a580808a08008a50ebf64801c0ec1fc02840a5e3c010c08000970232bc80b4,
  0x6f74c4000209d238006c08004499e25e0800408e69b3000018803213ccb400166def78001808006fb35fe98800209f59c002a0803661004e8082562ed6dc012e08000b5498328802ebfaabc01460800b2d02fef0801e02656c01080800ef9028144802e08005a711b8d8800e080b7950004dc800a9f4578002a0d562400301efe94000ecbd968000c09c00990000108078080c39d006e2083160464ac0114080a82900d6ec82940800ae704e69c8008c4be0c00247dd40c00360807195008e6080cc12acb800dcd8fe1000068ba91c002008000b5080010103558500040834e290005ac800803e8ac00480ca2ac001ec4a6e0000a080292302562c800eb460d0000c08087a9000d4880a80801bd1000dd880240fb8c00046080152900474c804e180708001208075d100074480bc08022250011b4804c02a564037a4aef900384,
  0x802af1003570800e0805abb009f2c80d608004bd007758801a0848740012080151f009410804c0800dd509f7f8800208a8fc10000dc80160800071080010d0bc6590008080003d08004eb07631900120c4c9c002a0803b590049c080e834d250003008007c9002a30814008006b902431081741a4178002a0a1894003cbfce7c00101680b4000e52fae00010080003507698080a40800185013eb8803a439fec0132080003d080011503b8e1000e991bbc00e2193c800018080018d015870805c080425b007028809411a450003008000590a0f50820c0806c9b002ca8824c0de2e0003a5eca7c0054034c440018121554001403f43c0004080d5310081cc80960801cf310b9a88134087342f000050820808000830800097037141002c08013f9004e58801c0b415000240801ae3009cd8803c117390002a0825055000d5c8018080af6d000594816eb919f000440308c80018025df8002e,
  0x80018d13674080aeb54d6c00a208000e508006d90140a100800800a99001760802a080f82d00256c804077484c002c08ee30300003482580802635021844802e1ea1e800060801b6b00dc8c800e486ec0007e08069e50002e481681fd5c4038425579c0174952b5c001605503800540812521000f30801a62615c006a08a16bf0000788030080e34d000318800209982c0022081a353000d8080300801ef707f3e0802424a848007e09e710300000c805002ab44001208003050e95a8803a107ebc004e08744590000a8807a080362300116c802a08006550fdb40802e1392cc006604e4f800c62eaa840086080595d001c0081b40801e13003af8807e0800185071f1c8038b0e92401b008240970000c4801c0825abf0001a48438cc5fc400180a2d44001408251c30000ac801c037c1400b40800c5b1687a48012080b13100223880a40806901019ac08042080fe9f0002448046,
  0x8006830bc1b48026080f043000770806008018d900223080220800815125d3c8008027b14001208405c50001a880720971ac300002c8042080bab50004d0805e1718c40398032ffc000c0801ff30065b486460800251014820801208007d30033b48014246c2c002a0800463873980804608004b10115bc804e01fc68002a08002ab08003b301f0a50008080179f00b854806408005570313d4801a0800d13002d088030081069f001da8800c080143303ba80800408072e3007998806008003cb1483c880243048f00002c84bfc0010080159b0132fc802008033ad004a9c8046082100d000780804a6ffcbc003c26641c00061a7458012c08fb0dd00005080c60800dbd001c5481361a0da803c602b83c0024080334100efc480a808007094ec90c80500803bf50031e481080a58240064022cbc00140826045000074802a08272c5000800801c08044a5001488803209143c00282e191c00021df7500028,
  0x803707001398801208001392799e480120a72800066080028302376c801208036e900c0f0806e556204014e08004cd002f2882f00803277001198816c0802beb062be08408252ab00018080644f0035a08014072a480018080049d281b78802e04d52c001e0800115652a1080bc1b15c8001c2000003080004fb1a08140020800ae500df3c806c082e9570008fc806408001994aaf2480120c6fa800020800f290011bc803408006d91df0ac80260800841a00a008054067a780042a4a5740012b62f90004c03d6980074af573000120c79f4009a029d480050124e280058429348019a174ddc07144eee4c0076100001d08000951dcf41002a08cb8c000608000e3080013703a321008416f5a800480811617000408802a04a5d400060801d211a93e8802608001eb2b85b4802a6dcc48002a0213ac0042044590002e01e9e4001e9a9ff8001e,
  0x8322000f071a0c0002007ad800102080281b04377480340801b7300dd4c804e085b0ed00007880e00802b270035f8845a080fc430006e480060800277080033503c679003c080002547058080720bc8d4000c04bdd4002008068ed008864801231a420001e08003ad04eafc80400806811000d74802c06e4bc03ca02e368000e1dd8fc00120874e5d00002880160620640050029c2c0034ab79d400260805c47001d0880120802e3902a97c803a10bba000b4080298700247880540802cdb0349b0800208217c1000094802e0953d0002a0c249c007408004cf00304c80360805e31001078810203391404740800aa924d7a4801808006790578bc8006080031d01f360800a21a6ec00180800eb1273fcc80aa080089b3f8fa8804e5e8c44002e08011ef0b001080862a2554000a03cf3000200686300028080016102376080240c0828002c200f00001c,
  0x80177b00a088806c26cd20002a0800f4d04a83480de0809f23003a3080288883c0000e01b6f4004c082eb400080800469125594809c10336400c01c604c002a06bf50001657ed54001408051170015ac80c667f37000060802a8300199480c00b8cf400d00f55a400e085256c00fa0ec19002e2045f9c0018080aa5900096c8026171ad00094080674500142880c2c4e8cc0042080004f0c2240801c0812b5700073880920806703000e2c80120800aed04054080ba2f08fc00d80809ce30001c4800ac98e3800960806d5d00a68c823408006a3004c14811a6282c000621140c40072105a78000c050900003a035a24001a15131800640800089080095f01fd71006808002ab2465c0802e0a6cf7700000c8254080085912853480c6080092b07b5b0804e08061b50028dc80220800425045ff080440800b2d076d3880460acac4004e,
  0x8000c580e894801c081abcf001b6c804e0800cb50051a88014abef300034165eb8019808000f110d5988482a1eb8c000c0709c4000a445d8800060809aeb001eb4805a119a18005a0c68f40008081f1d7000164804608019450016c8800608064ab0103d4803608000ef08001f301b181005008ea2fb000020801e090abe700001c803c080009508000ad088f25008408c87410000148046ab4578002631e17c002408002b308002bd0053750022080293f004a4080240801855114bb880d208f0e0900005480440805c2900056c805808118bb00198c8116087e66b000070804201c3ac006c7825b40076080f3fb0036d8809808000bf08001610ebe9900b202b0d4049e087cf0d0000d8805c08119750005e0803ca28f0800180885bef000128800a08001854ba7ac807407b65c0028138a740240082253b00021c8032080085d01263880541f3220003a080149f0010d4803208020fb000878808807c15800a208011a1152afc803e,
  0x84c669000078801408005039c00e080400f4b6000140ab3d6900000880720803bd7019fc48190080375d000e34842608006cd013c6882dc080099b016b908048140760001e080505300248480320869e3b0000408046823a640014d8f55c003008004b1004bc4802a0d39e800420800d8509734c800408005990335648012080003d08000bf03b2f9001407688000240964b800280800eb157f6a8803c9dbe1000d208000a308000e90f7df5003808005d51c48948018081dad100014c801614910000981579f000165144f4001a087a7e3000050801208047e100a4d4800603a940003008000e3495e20801e080b9ef003cec80e4060d9c03dc0ac361d00000c804a0800e1d068950800c080002510a578811ec125dc00c80800d2b437e34802a980f48006c0811aaf000280805a8fd3ec008e06453000064dfff4000c0801645022d1c805c08003474450e48154080249b01605c810403f92c012c,
  0x45410001e08009770089b4801c08005f30770c4804a03a16800b429e220003c08130c100120880180815aed0016b880dc081a44f000240800e08000c507057c800c561e44003008012970738f480828c6f280050080509f0067288012080010108005bf0109650094080937300303c81e20805a9d000d488030087c90900005880f008000d314aae88006a8ab1400226ed70800665c6dcc006e0800d136b38c0816208000a7025ff4828608003a1008d908050083ffa3000050806c0800b51003a5881f0080264b0b0d4880060805b97002724804e08006bb1c73d0805c7b77080004054870001e0ff8f4001a0fba4000120838d6100043c80464577d001f40807bc700c458800c7a2ab0007608021b500a83c805ca79fa40090080017b69604c808a022dd80066081933100025c802e080014b02373080a205d4ec00023e7bd8000405d6c000cc08029210ac7e880260800aed002b34800a,
  0x800b150af850810c0bddf8001e08000d3032604802a080491f0005b880080912639000028804603a50c015203ba6802041aa44000f04d4520004c0214f80030080063d00448880ae0800bdd0c936c80620801c4b01bb98803008170e70023d88046080f3590028bc801e10122002840800dd5001648803a08008e900fb04800208249e90001a08034080260f0020e8801408006110fdd3080360853b3f00007c805208001194d50808080080065b012b808024430d38001e0800ad930a774806408016d301635c805008013872b876c809a08002b30272a082e8080094d4205d080080800a81b4938080c008017411f1900805229c15400ce1c19c0002a01da0400340869ae50001ec80080800aa900aeac84a8080074b00224480422446e0000c27aff80012080010d035034802aaf34100080080156703ad90800c340778001299730c00180807361000de4805a5922500024080080f02a968800c,
  0x8021d700b660809c0832bd900023880284d6aa801288f4268003a080183b0180e48020aa614c007e08702590001b880960c088c001c0c2064000cd7d804001e0800089080044901b121006c0800a8b00175880200b27c800ee2dbf1c00ae08019970008d0802a764b2c003008002dd01e3b48002080903100225880d21a1e6c009c0800fa71070fc804e080a3f1001a60817208090e9001f1480182059bc04fe08006a1062250801e0800bf5058b9c8036908e08006c02499000928936740022080edd7001ea8802608063670002e4800c0ba9133000004807e0e826800540800265024b60800c084f7a7000248808211b6d40008159f94003404aa6c004a28fa9800361cec2c003c08061910002b48114080006508001c117fc45001e0850c27000070800c080021d12b03881180800685013d5880c6080e22b00044481883b23240036031ae00040080005308006d304bea10158,
  0x99f68041408068d7000530800a0805f63000594802a08003a902437880120800133080015b0460750030100a040002080015d1a00008024028558001689097c00120801ce1000a3880140982c0004c4fc3080072d5d25400540800b7b01e8f4801edbe9a001e002c0a0008c1abb88001283b8dc00728a0500026a0355c401a2080060706c318815808016cf002a88809a01e2f4000216a300004008016e5002280808a1c434c01a6080741b000520804608001bb0d13f4800809af48500001c803a080002f080003506e371002a050c64001a0801c330018b8804808001e70a6b0880d008000c50800359025db9003e080172300d12480663a961000340802e2d02647880ba0a8534001408000fb01d45c80041f158c003c0fde0c00180849861000084814ab90238012cbba37000ce080051700aa548054080123723410c80180800515074d14824412f6fc028a,
  0x180dbc00320739d800220804115024444800e08001a502ba188004084cf79000420800808016eb1416d0800a080348b0274d4800208fed800600800da35348f8802a232364000a080027701c890800c035268005006b9c8002808024af054258806008001eb1bdf38812c080fa6d0001b08042080058f1ede8480c230c038004c088ac9700003081201ee19000f20800e2f0eb9648060135ac403d6080001d080001f2283c10006d0b29400a208054df00069080261800dc0022080669b001f20804e0803f7d005dfc802a08000d3026010802a8ba694000803359c000a0800d2d0018488012091fc8f00003c802a0816813000300800211755c00540800a9f00596c80d6aef8e800080800751002828801c08014b10290a080500800827152bc0807008001850c26a0804a0800c5f001ab4806a08003f10c820880866d9e14019e50afb0006408005d1002b0881dc08004493f34d0804e0a130c007e,
  0x17ce08000c01b330001a0b728c00700263dc006608000e3011370803821ee4000b4080451300a9d8800a08013df01da24801e0e5d58000e0641d40010080044502342480722acaf800320801fa5024cc48030089a433000044869c0211f40166080d4a5000ae0800268e68400040801ec5000e048006080052f08f6b8806c085a457000090803c026a1800080316280022081373500042c807408023dd03ec9c80040932e8f00000c8080dd3a04000a080025f0211e0807a0803bff00202480721616080022080015118642c80503eef3c005202f400005a0b055c005a0803b9b000558800e0c44113000004804c0800943055314804e7e86e8006208002f900607c803c031b8c002a08011f5000cb8801c2ed880001e08011a7003534841c080082919b71c807e09a80df00001080706b9310017a0e526c0368028e4c006610fbe0003a,
  0x8147e30002f4801e124548001201be04003c08006490034bc80260801393010780800408001bb08001cd00a6f900502de6380012080016f131b7c803c0800b9b9873bc80f00802c8100b644808e0801ba710c8c0810a6aa02402c808047cb03492c800c0800185123d8c83aa35fed000700800ffd001650801e0807d3f00cb0480fc01b78c004ebfd7800014085f39b0000b8801c104fa00096080079d01325480200c94cb9000004806662f9c8009008038410026688034747a20002a0817ba30007ec80320b07680012080047f02ce3481420802d8902be00800833ef5000040817905001cc8801e041e14002c6d3c84002e08a2ffb000018804ad6dad40084085675b00010480840c8944006004bbbc007202ce90070802686001503b0c00002203f3e4000c080d5b9004ee48014080458f00c644808208faac50000188030080d235007ed880440800e8f0010908034,
  0x9542a0011c25814800960800a671c73cc80120823ea3000148800608110c50018ac800c08000b5162f4c80900401ec007617e308012c08056f300231084680811015000b4080f00801d4b0479a080620a23740010092d0c00440800d8b4fbbd4800c08000c708000e30f4b7d001208aefef000038801e0806b270002d48046cd71f00056081a7370000ec8022080159101aa00803e0eda4c009c080008908000ad09dfe500fa02ec980158023048000608035c30256fc805e11952000bc1db10800a808004c760a018805e08001df028ca4801e0800b5d0dc0e081bc09ab78f00001881940802da903668081500800b8d0301a080400800a9900c2a080a20675e4002c08002e3010bdc800a08019b10cc390803c080006702dfa880020805a95000ba4800a0800a6711bb6080623eddcc0022076ff800780889b49000048801e0803db5006c9c803008009d9205f4480080800047080028d0845d500b8080015b8f1e0480961000035ca88a0801e,
  0x8000b308000e30fe73d00ae6e54e80032080038f00c26c8010080006708000ef041215001e0801c73002d48802c06b650002e0816b170005c4814003581c0036080ba7f009ae88024080295d018580802202e674018608002d704ed5080e603c59c04ba077a90004408000a308f2788070082166d00010880060804b850052a4801e0bcc4000846629e8001e08005db07146c80320490e8002a14d1b400ca0804c0f0004508006080010f080011b010375000e6a0d98005a2b151c006a0cc600008ac777b40066,
]

theorem S0 : RSFrame.seg 52999992000000 52999992998086 0x410400000110500114000114100000414410014410114514000004514104510405515511554515555514514144554555115555544514505114555504555455115550554115155515555104555515514555544514504515515545515555555515555555555554555555555555155555515555555514555555555554545555555551155114555545555555555554544555555554555555555455555555555551555555555555515555514555555555555555555144555555555515545555555555555555555555555555555555555555555544555555515555554555555555555555555555555555155555555155555545515555155555155555555555555555555555155555145555555555515515555555515555554555555555555554555555115555545555554155555545555555555555555555555555455555555555555554555555555514555555554555555555554555555515555555555555555555554555555555555555555555515555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999991991808 0x0 D0 7575 = true := by decide +kernel

theorem F : RSFrame.finOK 52999992000000 52999993000000 52999992998086 0x410400000110500114000114100000414410014410114514000004514104510405515511554515555514514144554555115555544514505114555504555455115550554115155515555104555515514555544514504515515545515555555515555555555554555555555555155555515555555514555555555554545555555551155114555545555555555554544555555554555555555455555555555551555555555555515555514555555555555555555144555555555515545555555555555555555555555555555555555555555544555555515555554555555555555555555555555555155555555155555545515555155555155555555555555555555555155555145555555555515515555555515555554555555555555554555555115555545555554155555545555555555555555555555555455555555555555554555555555514555555554555555555554555555515555555555555555555554555555555555555555555515555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999992 * 1000000 ≤ n → n < 52999993 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999992000000 52999991991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999992 <= b) (hhi : b < 52999993) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999992 52999993 RSData.cov b hb hlo hhi
