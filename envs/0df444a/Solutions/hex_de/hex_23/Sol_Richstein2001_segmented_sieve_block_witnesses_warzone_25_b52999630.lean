-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999630
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:30:35.229479+00:00
-- url     : https://prove2.me/submissions/dfd9c6cb-6091-4356-9b7c-5449f5f4254d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999630. Every even n in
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
  0x9a2ae700000c8032063bd800180e0c78000c04f6a0000c42d928003a719f9400125126d0006608000b5015fcc81020864dd7000120826c0814cdd000328802e40113c004a0b1fd1d00000886be06867c000e143500002e08015cd0b1234800604dd78000e0f21a4005a080015126c45880401258980014080a1ab000a60800c08000c1c9e7588012047984002a08006fd04ed90801601baec002a08001150e68b080120800ffb497934808a08006412122088036053b8c002408000e9080040f020ae5000e1614380120080006b033728801c0803469000690800e123e6c004c085108300003c8018080010102d8dc80240804c67033cfc80a208133cd000a20800c080136d00ffd8801e0a3b8f700000c8026080092f00d580802e08001a30800265015f25001437f73c002e3559e000180808b9100201080c8080062b026fe08006087c1bd00013c8030080153d0dea848006057d581638,
  0x6be44001a080009702c240806408005bf25bf48800c266d600032080008308000b5108135005236f258001408008830a08d080b808004691ce840803e647224003408f6aff000054801208026350a0cf8804408a8f0008208011f51c3e9c8054080645d0009b480201a46340010080022d006edc80a2a291e000500811fe30002c08012080045d0a364c800ca64a4c0016677e0800060209f4001e0800e7506e370803008006df7096b080381beec000940f1d2800b40309f0033608005f3004494801e080277300a33885640819b170002408042229494000e080c0650001a0800628d8040066080089b2891d8803a080055d02628c802a0800edb071580802608101bf005b54800c08662bd00004c80580e3184004a0802b7b001a9880121844740042080334100c31080600800d55008fb0801808000c703d2408018080048b110a10804201da1c00a003420c00140800d0f008924804c,
  0x8000e5234cac80340820e0d000d5c801e0a46a0002c4c2d58004c0800e210325508032082693900008c8058a4f1e4001e14c220004a78905c003a6e6dd8004ed67d3c009809518c5000014800c71106400466402d8009e21460c009a08003b301900880243365d0000e2f7bd4001015e67c0020084790300031c80a208000431b63d080a02c5d7002540db808007003e4d8036e092d74001c907ca4001e080004703634880140800db70e479080c4114c7800b0085a9800720800557ae7c6c801208015b53197c0808e0800d8b4431cc801a08008e10032f0806c0537e800282a5c28007208013431a829c8110083ba6d00041c800a1de950004e097c12500000c803c08870400aa080eed50000f8806a08003cb0700d4810a08001bb8a55a081367a25cc003806020c05b20806a3700b6e0807001be400126,
  0x805e8b006904804c0cbae4019a0832e030004288148080045d0180a8815c5b419000843dcd2800ce05c8ac000402015400060429a8007e0802acd0148ec801e08079690049e084a408001190193c8804e08090b90065f48002097e68001e0801f9900127c801e08007730050c080420829b8700022c80060230b00006219cc400664072580052034e240014080314507ebcc80361994e0004808015670afa50804808b180031e0800be11425bc80124726a000042f23c80098080025fccec48801008004a90430f8810e4a16cc00087bd904006401d19c001e295788001808030df00db18803e08082df00028c80303f05a40024382edc00060ddf38001c134d000012081ad230004ec80300801d7b0379d480204caa04017a37a63806960cd722d000004824c0800aed08ceb48016da53f8001212a92c0038,
  0x800eef1bc8dc802408008270075e480a208000e9b140808024071298006e08236ad00063481084497a4006c088293700006481c60724c80012080395b0339fc802402ea34000e080008b08000e5188f21001008076330006c0800ca83f18002a080090537f6748026d799480016080059300488483847f122c008417a954004e082458900009080260cce8400dc080019149a5d4824608001fd00b46080140b99c800246796f00016080001d080001f8dc96d006e08440530001b8801e093db4008a0b5ef8005a0b4f7400a208000ef22b32081e023906000180801aa7088f10806a0805da3010fa48036033e70006e1e95d400901f3d8c0096446b8800ba50768c002808001eb0126cc8026080c137003bf8801c08002e30594c080140817c2f000f28804007a298002445d350005a080a29b000b04800e08007cd1a5000807c080c59f0005b8802a08040b701dc7c8008,
  0x2d19805f43a0830005002c9f0001c08005031a78b88018082d5d50001088006080042d006f54807208000c50150a8800e08000b32007f4805a08018e51afd98800c01a090001841c5a000180800481031fd0805a080222100a84480040800829381c0c806616d268000e71599c003c080e85100055c802e731c5800b008b76ef000028802a0804efb027eb4801249aa2000480447d000b208002f5009204800e0800c2f07a6b0818c03ac28007808095cf000208800c5d5b90002a084428b00005c81502f821c02c403c3dc03a808039790032ec80420800925005d20804008077f3002fa0805a0e11740008081ab8d0004ac802e03f9c0007804f2300018080094301b660801a08056b100899c801629cac000860800fb5012d1c800aad2ce0001208004ebccdc8c80060919deb000030805a45989400540e9c340012080016f08004490348f1000c08002ef2130788066,
  0x807a5f0003c480223c1ec00060128580001409c57801c8080068300444880340800137237ea0803c0865b1f0001388012763554000c080317f02739c8020082712100031c80360e8c00005e081d78900033c80801173bc0052080373f00072080120800f2904a8bc8026080049d1060f0804c080730d00079882c0080035b007628850449f030003a9b0fdc0036080264b09fcf0801860c000001e0777fc00507898d400661e732800ca0800fa30048fc8020515c44006408007cf5046fc801a700cd8003c1d62d0000c01b8f8001ca67340004a08008214447b4801003249c006e0800083047450805808004eb00eb80800c04747800b408010c1002d00805c8b994800060ad74c004004f83c0024081a6c900069c80062441e8000e08147e3000c1480160d3860005a26889c00b6211300020882d670018c,
  0x2520f00014416d680006080091d00304c80100800cb909ac2c80ea0800de5003fa882ea0374ec000c141514000a13b13801c448ac00006002e7c0006408186cb000bb88032892e5c003a0800bc3095520801e095904002a5e2810002a082b24006e7971200078304c9001000806403003e1080a40ad948001208006df659d5c8012602320000408003b90af9f88038080006b0b325880640803145000ae080200802f570028a081661a30ac01fa081ddeb000160823e5d9e34001a08092150001f0801e0806cc7006044802208054df001470802a50a7bc00840803d03043b3c80300800b93340d6480907f7d9c0042022830009e0839edd000134801e01a31800fc080015b06a72082bc050b68007808001a5082fc880025787a400ee1b8898006604533c00120800287009b28808c0a519000a208009a98147e48084,
  0x24d80400181359040004080006104bc0c8048082332300060c80c816f71402ac08a279f00001c80060808a0b0010a8800608046df00af6480280985bc005006aff4000a0de7380066790e2400306a51bc00a808006475857a4802a6395e8001208009eb024d1480e008007130c4b64801003ff24009608002b308003350126a9010e080312d003e7c82840800f470186c4838a148e40005a030d8400060800a39af2200803a1643dc00122a415800cc080033b5d3510801e708ef40012333210006203819400341eb19c00920495a000702e5cc00018088768f000030802408e3381000078802c08037a9000830801208485a1000224803a321d38001408270bb00019080340efec800f2080064d0068a480100800a6705eac4838c1acdd400040868d4003c08054c50172a480080e630c00460800a13003750801e3907ec0012,
  0x800fd100c4e080300805f4700ffc080180800f250abcf08032a1ccfc00160800283023b80801e0809da90010ec80380829e850001548052082aaa9000210805002fef0000c69da68010008080150018d880cc080dc31004b6080380801d8903e530801608006a3087d4481045e40a4004e0800eb90127a0802a08038dd04c30c8406021240006ecb7b8c0016707b38001409dcf0001224edc400160618c00024829d58008c7462600106086e14008c413834002a0803e6501b548800a6736a401d0080198100403c816c08002b309c5ac8048897b04001a08000e38d579880281fd808002aa6044c009c7408a4001a0cc598046e05521400060800bcf0529608010ccd080007a0800581002894804c1f497c005a08004452946c0800c489e280014080010d0800287045101001e6e9b6400460822a800300800065048408810a,
  0x587c400241820040008033f4400426507b0001843b3a000a0083b20001e0a6eecb00000c800e034fe8000606578c000a0803d3f008cb8802a34a01c00140808fd500439480280899f830000b4801208625810001f88038106838013e21865c00f6095850f00002080547e98f800c017d8a801fe080020900dcc481d408016e51674c48006024f5800640801567003a808024080013d04aef8806e08043c7000f1c809c6142ac00a80825f6d00047c801808028d9035ddc80c008001eb033e9c805e05b7b8001801ec48000c0807aa10025e08042bcceec00ea08002e70e3f88802408005cb03c780801208003b9130b9c80c008008f5004e8480961000017080008b23a69104220802e7f0039dc805e4bd8f00012080028718a0ec800e080010d080015d1893b1000a5b78d400387235e400b20814d4100085880a440d740003408fcdd5000018801a08004b1014b048082,
  0x8005510320a081b20420ac003a08002f524f0d8820a0802a8b000bdc8008082c3090001dc804c080160701155c80141459ac00060809c650005d8801e1ab9e40028076a64004208001251671788050080005308003df0e52690012080327701540c8022080006d080007f03024100300274200014080463d0157e8821c08143cb000a0086060803b710278148082554af0003e0801525107d44801e05df3800a80dc048003a3be3a4008408008ad001ca4802008081b300775c8058aafc34000c08484b5000324807208005f30de780800608001750149dc80080801ec50bef9c801c08018551de23c8066082b6000320ceecc000c04088c005e01a6e8000c0803ab70022b0801e0800c6d07290c803c0800c0b1748dc804a2896d80006b2e9a4007008014d50014f4819a0801a2d00311880ac0801543001650877a0816a410000e4803c080cf9b003e048020080348b07d97480180802e9301e664800608f548005e,
  0x8009715cb2a0805e08005d100275480300801c55006d2c807e08059b3001398800202128c008208051a7002940805a4046c4000808007e1006c04803c030e2400ac1218e40026080032b01412082160a9e8c0142081089d000ed0801e081ecbf0000848006080493d04468880260d78540054080005309346c801c47034c0050174e5400660801b9d0bd7f0856a080021d72122c80060382f00004080015d099eb8801e21ffcc003808014710227b4803a20a8e8000c236a30000624cc3c003c04e714003003443400967fbea0000c1fb288003e4dbd6c000a67e1f8004408000710557308096085d45500006480184e2954007811824c01fe082af80132080ecd7001a5480226420000012080128f0055a480120225d8008a042c6c0024092e2c000601a8b000a2080015d012a8c8048024fe4016e,
  0x800ed1055ae0805a3e44f401180808af5009b7c805a08d00c7000018875208017770023548010081338100204c803201ffa0004006fa20000e3baea4003008001b73d3dbc8072294580001e08009c7173ec4807e019e88000c0801c450189d08010080020b0163b08038080035f2299a0808a08054d1001184805a0210f8008802d678004a7cad34000608041bd00a4f880040880200002684fec001e147020003008034e1027b8080460b8bcc003c5d5cf4001e0800a3d14cdc0800c08012b5004638805a08005271841f4803208077a70012d0801c1000f8003e185474025608002596642f083ae02dccc001208037f100063082d20c8019f0000048022080103d012438802a935d3c002008003012d488c802e7d1738002c08057a10124008024500e78003c08053b90007c080360804eb302cf54800c080b70d007f3480d02177c4008a080cd490006188014,
  0xac948014208021b305111482420805e39013f90826a02487402926cd1e800b0080025f0a2ae8807c08018b900cc008092871fdc00360803ed701249080042ef5a800300821233000bb8801e080064739464480620800bcf00153880ac0802897002a3080aa02f29c00160886b0001e08009a90578f480086df2f40016b7f9d80008080069d120278802a0800a8b00b4d480e2080327b058050802c32b088000ad9e87c00560216680064081526300027080a23ee3ec02468488e005f60457dc005208004638ce290801e080608500038480140801639002d8c802a0800a7b004e688010080346d0007c8808c17cf6000720314ec00120800e21213338804816d73800a808001f301277880040804e4f03a9b0801208253390000fc80aa662b88001c0806c290102c08120080147124ee808048080f9fd000870800208963eb00001c8010096939d00002480500622040006,
  0x805689002a208006213ff40040231654001e08014d501996881d60801b31141d948406080576102d72080ec790748002808004091a9d48803c065b80002c16d0f8009a7df10c0128056fd401b408031c7011b5c806e099b60000c051e48001e081d63f00029c801e08000ad0800161016e71004c0801241013f68801e0800ffb03633c80180640d4007e080510b000330805008137290004308052b7663c0002083b70d0001e8803c08004ff023110800a08017230391bc803e0837e0500008080fa0a2a4ef00000c8068080223100de748376cbe95001c80800f6705d84082a00809cbb0015008026cc5d440030081d4cb00027480040828f430000cc803008013d524a5cc802a0903d80014081fa870000d080060de9ac00660803eef00a988805a05062c004e67cdf8003605f8cc00e242a0980014d3c63000343bb578000c0818aff0003f08060147bd0002c,
  0x80127d0059c0800a0800107080021d00dfbd05f008017cb00151c81d807af64007208011a5028698800e0262cc00482d403c0006034d0000460801feb019cbc80140812fa3000cbc8016080149f038ca0801a080b27b000274800a0826ccf0000a88002029f2c001604c81800060837f0d000264800208005ab0af898801e0801ba7067174807608005950545d08002419254009608000c1085340802a0801b6b002474801208019fd0b8a38803c040e700084347518003008009ef0401c880343d2a80000605291400e00439e4001e082a79100006881aa04000c000c2e192c004e0a1d1dd000010813c080028d02872880440ad33000c60812c77001d24805208849e30000c080d208001fd0171b48138677004003008007c90404f48042c522d800480331f800360e70b400080806ddb003cbc801208094a50070a8800c080061702830081540caa28001e1061f4003e,
  0x80005910abd4801e080011902e1a08006080035506c8dc806017b254000208018670035b080060888a3f0000d48048081a69300008c80900753f40010080014b0129e4809e0ecea801e602a0f406960803413038a408004080201d05eae880269008fc00760800223012480802a0801c99029fdc801a069538000a0807f63000b94807808367990003cc80060803daf0304c8800645827400486254f4002008027ef058fcc802e08006b90bc430804a0be0b13000004804076be940048080008b17316c80a80245c4001808000e55cbd64801e08314290001b0804808005c9c9fb40801408001b7080026502cea900221660ec001a0deaa000040802755003678800608016c312b73c8006080077995e20080020ee40c006603a4b0000a08003d76e73848018084985500018c8006083686300072080c20802ea50025f4814e08003ad0186c080600800133080017f033c010096ca16940032080eccf000cb08004754fc80014,
  0x92854011e08025e1001aa0800e081447f002dec802a0c7270004c08000c50133f8801e085ee4008038a8e4000c13f98400160816fff002988801a08086f500a52c803c08008e901658c807c080006102ed04800c158bbc006813849c00ea0a56b61000008857a07587c0056080fc430003e881cc5f0dc00014164108002a02fb04002808014b10041348098184954001c080055708006f700471d001e080568f003bd0804808a1ec70000c080428d58ec014a0800ae552d5c8800e0800a99753214803c0daf2c0090083c49100048480060496a800c40800a6fb9cee0804a08188ef00021480ba02ded800c685c82c01120803b1b005b3880840da82000180883dfd000090807808005cf131e808018c063f001ac08002ef1fb4b8831e0832d0d00086c81600835c5300029480080abac40070022d1c0104080a4570008fc805248b820003c080065b0fd9688006,
  0x808483000ce8800613c21c01c8080082397dd748004272dfc003208009772705508046b1d644000e01cc48005830478800363ddba400540800301081774801408007d31eddd4804c0800e710548f4806e028148002e36d6d4001408107cb00139c8052081d4f1001620807e09c320100000c80a21397a0000e08003f50188d4811e08009590ca96880143a3220001c34c9f800860824a2d0005a48034082af5b0002f480a814f91c002a080072700ddd0803801f72000ca1cc1940074080610f0047ec808808035b7023b14847409003c000e88c510000cb5740800e408001a308002ab009df1003602eabc001e08003df00ce48803c0804d51007e508006080121f3d59d48022b1360000122e7a0c001273df5800660807b35000b7c80140eeb4c01620a420000120800097526bdc805a080210d098408804e25952c00900cfde400a8,
  0x80067f01fe008072148fa4009c27bf640030082899d0001d4800c08005270062ac801e100007f45fab0c06e080156504fdbc801c0f04d4009008182530000fc800c0821ac7000234801a48b1b0001e58ee54000407d5bc001e0446d0007e0818a43000ce4808c090fd4d000014805e16ffe0001208047170065348084054e4c0012080033b01569080622ba764001e08255000be358c5c013a10000130f6e60803cca2a18012002ee88012a080016f00e31c81920802a550153f08330a5147000028f7f8c00124e79b8003c78a010004c033f4800140801945092b10807c080101f0a8a68800208003473e3ec48004080048bccbae48012080015dce68088032094697b00001c80340804d0f0004bc800e08007bb1ac5608024085637100006880600803df302edd8800a080052f00308480e6080008b0800107357fc9062208000bf053a0c803208046810066d0803a080aae9008c3480c2,
  0x8006790558488018080563f0079f8801e081165f0005c4800e046f90001008000bf078030804a080227f00203c801e080f0e30016a08022cdb534001a080bee50001d8801ebc969c0022024d9803780800049abac98803c0ac440005408004cf136878806815db3800cc0800685032570801e0780ec0016089eafd000018804ad7b8a4002a08007d3022ba0800408e18800060d659c003e04f930006a0804de10117fc8032080006b087ea8800c080022d01db00809a080092f009dec80440809f7d005f44810e25f1c80214080189d021f00804205a21c01680bd9fc001408000f108001eb0edf950034080594d0155dc80200802ba302483c807808007c90d18b4807ebc4cb000fc082504f000b48836601b394009c3241ac00101fc65c003c0800bcb73635c801a0811ae5000b188034c29940000c0807621017c5880e00334a8001e21c0bc038a0801c2d003808804c,
  0x97564001609d5a8000e08002e708008bf0064e500fa0423a8006208009c701091c802e0b59f8005428731000a8adebc0006c0808243004488812682067406069a7b5002a208011e71bed648006033440001e03e2fc001008006a30c26dc8050080e84b0036c48028080ee7b0007448014080118d0057448012080162500998880280dc1e80002080302900116c802a0801cb5000b80801c08000fb01597880180800edb0476b8800e08029ed026ac48018536df4004c081193f00368480680800313004c248058080001d08000834b803500c0080151f005ebc83fe080049d056c7880540800c6d00cd90804cbfa37800240801f670059108090080059f04677080aa5fc32c00420800dcd58d798801630837c03a406c49c007208004eb688a20801e248fb400100832ce3000084805014923c002e0800f47001428800c0334b00008245ea000301b4a80001802df70001c,
  0x5909d0001e08002590800371006355001808011690254348030080cde70003fc808608001391059588544be3a10000608006470867b480020314c000527094c40014080026b1b6e3c80100802fc3048084807a0801a2d039260802a08002ab00aabc801c081819d001554805a080c3e30001e080b40803f8b00787881e80abfe800520800b1b0666fc80c01dffdc001208412000208135e0006003a8a0001e0800a9902594c800c07e4dc0064080059f002cc48032080011908001c111d461000c0829ef10009f8802e053a6c0042080b9f9003828803cc443d000540fa12802c661ba6c041e08000710270c08074442df8006408007cf0034b0800c081e94d000168805a0238d4003e085b28300021880e80801391003168808c0811d83000160800402326800386eae78003c62ec90000608022a3000f14801e02e88800160824a43000894802408034bb000ccc804a08fe5250000208006,
  0x8040bd0165e4804a8faf80016c8ad18804ca08963e90000c48036080065308a298801e08002e304100c805a080254300fe7880042fdd50001e0801cf900408c801420dfd4000aaead88006004870800240800359007470805a56586c00380e0a4c005a4f78880028080050b008c28806e6b141c003a02ddf800aa26851c00460305280014080b11900139080043457f80012084e7e500003c806c08f1c3300005481923ad748022439994003c408000ef0187f8803202a6a400a680785800204c6f58005401af20003618976c000c17ab9c001c1e10bc004a08016070069d0802801a880001411846800167bb8d4002450aa1400200804c4b009464806605e2c80040caba38012208001cd78b87c809c101e340006604910002808028d5062e80809608002ef0ed4a48012,
  0x1658b8000602a3cc002a0263b800080422d8006a080036d007944806e108e78004208004c70f9a4c801c59ab04002a080189b0128b880aa0a8674046008004e100bcac802c0cd2247000004804601fad00038080043f003700801603ce0400143d6b1c008809be8c0024025a4c004415ce5c02c421e1ac01cc0800c610014dc80720837909000048800601cc14000208185f9000098802836655800024ffd7400ae562328002e081e8a500041480ba080ae8f003d6881400255f800a80801169006148814a05d934008e080006702a0a880f80804031001198801602e20c002a08529ed0000488038b439e800221cc854002a06b7c0006208008ad00868c80d26def3800100a450800240898b0000e16cbbc00840800d8502b6248438169ff400040801b5901290c805a080a8370004208006,
  0x80120d001f2c8186080006108000b5160e190078080305903c258804ac5677c005a080125f0241408004080adf500028880380819c37000218803cb2aad0001201da94002e080067f00e6108282080041908005f300738d02b20809b3500697880200801d7500c17880160802ae300057c80260800cf70bd310817203189c011608014590b30608022022e6c00ea0803d970190388092080ecf300121c801208009fd08984080100802e1f01f6e0801a083f18b0002ec801e2d439000420834c2b00008c80580804ac50052ec812e1239a003c403db7800140e5490004611d1bc001e0800869007d888014a95980004209886400280802f5700056480080803a5b0006c4807c095c535000024803832c80402080800b7b014c04806e049498000408002e30135c080bc0800c5f1c838880fc100001108000e53fcf71038a0800f291861ac8042464ac800044f77f00018080017b043500803c72994800600800e091872a88018,
  0x7de0440500afbdac01da0803b23014b2880520800ceb0128f480c008030c7024a8c8150094a7c00aa0c0c500040029af000140b0cd8004c08008bf009cf0805c043648007c0807cd500948080080d1570005a081a4b3001c24801e7d8a80001c08003d1016b488008588008002841c298000208002b300bb1c800a080051b03b970800c051e8800200802f4b00cda8808a9d5c34003c6b9b2400be080010f076dd08012080015d106a94810208000c7080010703fbe90086080152b002bf480fa0801b6b000cd8802605c24c01f20803eff00c718825e7d28ec030a4765c8004808710270001088006066774005a17c2f8001e0378840008080017f08002f900b8f5003402d8ac002a024750000614eaf4003208000a360c380800408074e7000498802608000e908002dd01c28d000a0817b870012488036084aafd00045c802c0805855000d7c807855126c0070,
  0x70ddc00200804283001e7480060807b35000d4080180280d0000c029cd80024080405d056630800c0eac38001c080002f080032b0ed4e100540800821002a4880260803637001c94804697bea000020800a3d02b63480121a1ec800480812c800127f0a0c001038876400380800f673c15c480100877440054085274d00005480f00808e7300854480c2462e980006b36fbc004e1905e001780802239000cf082d27e5e3c02fa11ff98002408081af000ef0802a4aff74003c16caec008208003972659808050218860001e08009e300475480040a677eb00000c801228baf800200800f4358e4e8803008031030022a8808808257f5000648801e08014b1054e1c80680809c970026bc8082080033b050958805c1e35000040855d800090081eef90001208026080199700305c80160d69f800b40801945051a80801e0802ec1001b2480200800949033ebc8064,
  0x2a0bdc00140800bfb556e34802e82acd0004a080a9130088dc8078081fc030000a4809a08049e504333880060802519003024811c080078b0077fc8036080013334c91880d0080004308002930d4e6901ac4cc8b000340801c2d001068828a080103900af64828e0ecdc80120091888003a080012508001af1561d50048080051702e344803c0807b55000a5c800654d9b0000202083c001c080585b0003b4804a0474e00010080b713000180801421231800340ab9f0005408006fb014c288038085664b00020880220800d79002cdc802c08000df0242b480520801445035e08800c07de800096042d2c002a035a000086aba3fc000408011a53df61480d805f43c076202efc80032d1c77c0042ceb8700030b7d0100028040da00038bb4ad00016036bdc002c0800ddb0192d480540811e93000bb4804608022ed01fb488060084c913000048805a08d9ba9000024809c,
  0x8010bb01a374802208148a90000c0804208005cb014b2c80720803dc1001de882e40803db502fab0828e085d5950002cc801e7bf568007c080007f01d7c0800cab6a98002c9c38b0002ebaa56c0036080fca700607880ae08009c71057a4800c33027c001e091c1bf000048803c08028db00daa08018324b700084394f68008a17295c0020405bb40004080025104dc348024085a59300003c801e080013708001a505c7d900120d30ec002a0800d8703edf08018161e20003808000c521e17080120801ce10017a480220801ad71426f880b608006df01af3c816e71c50002280843e7f0002b0800c08001e701850880b80800b5d19aec88086080077305a194804618f270012001bb700228080000d11d3008098080137b002e10810c080067f89d1c880e608009850b23ac801c0801a05030f848018a002cc0030045b1c0062087ae010000a0801c0800eb71abae88060081693f0000d8805627c02c0004,
  0x8016c3000b44802e0803cdd057150800c75fdc8000211ee74001e080078b00f2c8805a990d9c0024a2bbe40016cf9db000a8080107945f3c0803e0252ec001c2ca47400ec58081c001808000a7019a4480063f0ec8004ec45454000c3e4254009c08026dd00094c80220800c11014d18801a49262c000c0800761006244800c06bc84000aaf33b00006080008b02727c80081c2a940006080004f152fd8803c0801087008bd0810062a750011022ee90006c084feef0000c8820a02596403f032224c000a08002594620308002080002f08001b10a514d40340af74c001808009495d1f5c803625192800025c0fec004008002b3006b4c80680800dd3002024801608007f703a338809208c609b000014819c083d05b00006c801e08002ab00d5f080200806fb50008908094150c1800081572c8012008012c10e0ff88010080103905ab88801a,
  0x800bfb008f3080300800377007f30800a08024a1001464804a6d9298008a0293a4000c08a404018609b7ab9000010814a96d72402e20815f3d000658838a364d2401f801bca4000a0802a8902a96080120807063005334801e080547100d5c08012080151f00114c802408002f5070434805a080006b033660803666c95400480830bf5000384803c08001a305123480503efd1400540800067284cb4801008003d117028c800808083a700281c8054407b0c0016080055102c9a080429c63b4008c204fa40016080022d3fec2880d489b7b0001c0dc008006007d5080128354ab800ee48adc4010e084ab0009e080049d003674805a080044f00eec080460801b41001374809e1a05e8002e767d6c00120800bb7001a8880060275940050084c52b0000ec81a808174a10001448336989670007e080017f62ecec802c08007ed10ea0c808a3cad68001e,
  0x52f38000180803341001e308050069790001008c9bdd000030800e6b6ac400460803f3b0007c8801e10000c11f713c805008008bd001f3c802408126ad0030dc80e2067800000e0801a210038ec80400800af100174c80ba0811fb30034b0804201ce540014081609700157483ee08006b90021488644100000dbb2b60801c080004f08002e3197cb900240382e00006093f0c000608034f1000ac88014ceed2000120808d29001ebc8018080044500a8f4800a080189d000a38801a675d64001e0856773000058802478c700002811307000240803cdf003c7880440806ebf0008e080160800527030a5c80200800c31538bdc80160801ecb0129d8800e089abc100007c808208266590001f88042058a6400380550b40174085cbd30000bc8010028ac4002a1b3078007a047f740016047ad8002c0ed220002a080280305ce548046080006d08002dd08c281005408003fd059118801e08bdb890000548026,
  0x50d1f4004c080185501aa8480f894568c004e0801f0100fb90801e0800d2d007bac82640806c770006948058320154001807c014001208000c5024288801e08001370796ec805001b98c01c208007270100588034080017f080023901f14100080a281130000108012080089f02a97c8046080092503ed008054080010d00d57880300259f8000c080254b0031e080180806e9300207080183241800042080032b08004090094bd000208000a305d598809408000c108000d3013171000c080403f00d09880020777ec00240824e95000a24809a085495500010886d40801f7b000eb0801ea6f25c0046080071f002e68800e08028c10020fc802208f32800360f570c0002080009d018d18802208003fd008f1c803e080582d002eb88004348930004aa06174008808400b10000fc801e0452d000180461a000b00800e750013c080460807a2d002064808c081f7e100049480ea0809497000d78803408289070001e0802c080103d00db688004,
  0x80006b094f208008080a0b7003eb0804c04f1880038080033b55d4088022080ee09000edc806c09867b500000c802008002590198448042d663e800460805a2f004bb48120bf625c000608078d900117080143a9da800546164000036a255fc0012081e7430014508130080fc95000210831a0805d410279c484b6080015108003470101b10004080051b8c93e88050be96a8009a08269ed0002f480b402cebc001a0804261000ad8802207926c001a080050b080079f002d8100823d64640024080319905b77c8024080175d00b1e4800ecac7b00046080c38500363c803608064f9004fc8800e0804ac00060812d8700011080ba08046d30042d4801e080008b08000bf1cd501007c08050ef01c968803606f3fc010a080031307061881c60c201c00447fab34001c08015c5000b64802a0342d800a81f6c68002008119cb000398802205c0dc0074056504001e080004308000c11b7f1101681897a001b6,
  0x80399b001ef48018c6f424000a08085a90014d0800c080bf390070f8805a2f9a54003203a66003b808030a9057630805c0317d800900a4f70f00000880e808317b7000078851c93c4b0002404c728004e093dec00140802485033b0c800624f038002e080574d02bb6c8018080159100dfa480029d33e8001808136e50002d8801201e6c4001c0803fad000e4c802a080094d0300a88026086950900008c805e082be050001808014526b2800182958e8001e5735bc004c08bbfc001208013f3066ff0800603b3ac007e080004918fac8801e30489c01049363d40102644c60007002100001f4113e28005a2f68b406344cbccc0012082487d000078800236243400344612ec009008024f50051e4800652bb40002446db3800320802c39000b2c8030081b62300106c8054b3ba6c002817b32c004e,
  0x8078250078208012ccd1d4002a08056ff00a448806c0800727003430804642462c01700ba92c014220dd20032c2a87680058036d08000e080a4ad0018bc807c080033d0187bc802008140fb00033480220cedc00104a1dc0801da1240540156029428000a080843b0003fc800c68280c00089edd9c003a0800907004248800620d6b4000802f72c001e4e5e90002a080080f01664c8004201f3c00060808a5b013bd8810808035dd049c0880ba01db74001208195e90018c088768faa8c00140824ff1000af4800608011631f9720803c05e23800120802c87001eec800c080067900e20c80060618a0001632b8fc00604bf2c400360802e93003678804408005571a72008016199cd4002a064f80006e081a1b9000bfc800a08087710018f0801808001eb0304e0802402d0d800720800595003054803e0800455013df88072,
  0x81f16300047480180fad94003812659c00fa0802be7005e3880082857e80010080109110f3088014080155f02a980801208f94c7000044809408003f11051bc808c080028d08d19480b8080f74f000cb4807e08039a10004b080540840f2b00013880623b807c003a080001762f9d08036080bdbb000d148012076440000208077e9008f44804c0649ec002a4659f000f208010a5001394808a0e1f3802400807d39005a588042080b2490014bc803a0800e2f001da08012081f1390006cc80960815719002fd0800c0805bd50036a8804267b924023c040664025c08007ed01760482c0080036d028c4c8022b34f0000262e1594003a08002591b9fc080ba080d2c7000cfc80144fc72c01180800c4101de4480120800d8b51b010802a08000c503fa2c8062650a880012080010d080011902024d006408066cd0021848062762d2800ae13507c0094080064100846c803008019a3018a44806808005b3733384805a,
  0x80050b020bf080780829baf000b20814e3333fc0158313c840048067d84000a03a5f000320800241015e0c81862041400028080008908000a3402751004408577bb0001288010080429702cd48803c95e410001808001bb08002870214e1008c52c688003a05553c002a19164000b001eb20003408c35ab000078806c2171a0002a0800af33ba114800e080b39b0001708036082aec00a00c237c00c2081f13b00008080ca1701e40378080064d02570480382369cc00040830c610001448042ca3200030c080833300a5a881ec88ea50003e2e67a40006080029502fa2880240b44c0003608018770a42848048654794005e08018c70017b8801e46b9e400320d70680012080977f0010dc8064080149901e84c815e034cc000420800b299074e4802e290a600078caa8b000f0080d25900723082de9b1cbc00240800a9f1270f48010,
  0x80016f080018d08b1710012080e1fd000744801e080042d028f50800e0d20bc0022041d30000222b2bc001c080312106afec80180800eb7122c348002b9aee0007e081a97b000ba4801c62f514001a02f7f80004035af000420828aa700015c804e1000011803670803eb6fa64002e080030501204880a25c715c019a08005155e9000808808123d3001650801e05901c001e0802983004bd880860800e3b00515c80520801cb7010188803c080015d084270803c01f6c800320915507000034807208020ed02b810802808011c50348c080de702aec002647406800361129cc0208080028d080050b013c45014a08005bf53719881aa0800f53521d0c802a8d888000200b50c0001e071614004e03392800044ae6200014351cc8006008063c1001b588012081173b000c3480be08004cf00379880aa9995cc012c08babdd00002c82e606efa0001808069650098708050,
  0x4cbdc0102796880009405c8c8002008013d92b9fd88028644b080020080da770061e880a6032c1c006608004257449f0815c08000ad08004b10425b9000e08046450102ec804208a12870000288064080050302d87081440801d410276d8810a08037f7001c0c801e02799800a008038d7020b988002117c14000c08565400220800407004b18836c0812d73000600836c17e1e800020802fcf02b0b480060800f253dafa8800c0800a9f009100804808005090a775080060a6f9c006014f1d4007e08001012cb07880480803bad0054c8800a13638c000c0726e4000e0819fbb000130802208004cf03549c800608029230e6b808020080170f01acc080f440870800320803d19005ca4802e068268001e0808621001824803003704402e42db1d4027c0801d7b00790c803c26d05c003001daf4001208086170062c0846801af50004c200ad800cc01bfc00018,
  0x701d6000f8080007f2e5e5080be1b80dc0026081131d000e988024042520003c0857f2900003880f4080020b8a1e00802a20439c0026080183710be6083e408389d500032881da080bb2d00767c81e60803059000f088004081f4bd001830800c027948002c0817b930002e080360804d1b004c3c808244b6b000360808c0b007ee48012080025901a9a0801808012fd232590803c0803c35017388803608004bd4e489c80480815e99000654805c080029319f7ec80301febcc001608001b75da5788006141924007a08ae080048a0e9b8004203be3c017e5023c801ca0800d4f076d0c85881dd2a4006408043eb0056dc80142a6524005e061c9800188b915800080801169000de8801c080009701ec60812e08000970878d4800a01aa90001408091330010b8801c089562f000030804212e484004a04d7f8000c08016d920f8a0800a125fac00960804cf1009420800e,
  0x80045500433c81481582a40108043d3400600f6324000c080634f021dd4803c08003cb016c2c80424ea8a80258080430f01945880c00815749000168832ad6e0fc006e08b8ab300002880d04dc0b800205f7328000c01a0b0004e428bdc002a094578d000020807e1300cc0018053cfc001c06d3bc00120804025001188807408001bb00b830801235b42400103bcb74004a08021350006f880300804511000d48801808009f70195888024080016108001df0616c1003008027d1001a6080223f5184014c08000ad080023b0380fd00180800d3d00c62c802e08000b502bed88038080476f0163788012080098f0c45dc805e0800e5d0047888098082b64f0008d883701e634803e4080038b04eed0800c0804faf004d2880320ae3ec004c081000f0017dc800e080009503e2a080120827af900008c801e08003056d9fc0800a0800061d500848008265e8c000a080f7f1000f48803809f7e09000008801c,
  0x29cac001406afcc00fa080008908001eb08e1e900660e8c1400fc0500c401b80801ab9107abc82f4027e0c01020815cad000178802a080c6b9003304803a0528c000148053e800340800047080026b038131001808001c101350080500801e71002860825e0800dc923dc1480460800acf3ded9880f80808c270086a880246732a00018080156700f7708010269f7000180801ac90908a0801808110bd003450806608002ab00b0dc806c0802735011e1480ba0806c5f0105d8800c0800ae5004b00800c0811705000588802a08000ad0496448078b6b104002c0866bc90000a4804608007db006b4080b6080078b017ee480fcc42b8c01ce06154002ca0887d7300010c81bcd4d67400a80800ae7004c7c806c18c6140004833bd4000208000f1020680801c07e558003203d4ec008a0824ead0003708094080753d000228801e0823c6b00009c800c080082700f8348032080003b08000a71e203100221305540008,
  0x11026c00642a0cfc00060db558001e0800a6f21af448008080052f011d1c800a084417d0000d88032080197905aeb4803a083d600002056dd400420801835002948805a080083f00e5848034032334000c01e8dc0012cc27c0003008004250044a0800e080033d0800407006e550006314128001e0d71ec000a0802ac50024a880140837e59000340803408000f10800185274cc9001208007ed00372c80c008045af02aabc8078080002508000890c9c85004e08003a110b618871c08006df33235080060a655c011208000e5015fc0811c0bf1b8005a0eb5ec00303e876c005e026b6800120816c990007ec80564f6e68002a06e0b40022052590008c0834e55000448801008007091d0da8806808020c50896d8802408003130faa008022bf6fdc006008024cb000a8c804808003d105e47c80a20800c83017b68800808006fb1533c8800a08000e503842480120805c8702922080cc0801aad0382688042,
  0xf53d0009202ecc400ca4f69380014020030004607443c001208023bf00738080720800337080065500462d004805f3640014080042700496c813008a5fef00006c80ecab98b4011407628c05ee019fa8002a05fd5c0022080293f05c7f080080a6c000024077738002a04694c000408001190b9b8c809c0800e3501e7bc802a08007cd0966f080ba03f2c4002408c74e100009c805662c7f80028be831800080800fb500311880108445d80018532e48000608ca840018080373f003054800e3df760004c11a31800966c3354009c0800fef00171c8042080030108003fd0100e1004a0800a670081048072028af80048080069d095128802a080317f001bdc80460cfc1804b80c1c7801a8ce2308028a080050b023f9c802e0800dfd0029b88048080062f003a08806e032fec007e73f52000180bee700042,
  0x1c65c002a08013bb00be80802608017e90b0e7c8084b31c04003608026ef000bc081c80801c2b01c010802e080edf5003cb4800e080de6d002108800a29a72c00120800035080013d8191810030080963d0001e081c408001f3080032b00cea902461fe134043c0800515029c9480182b57d400140881f6d0000348016080048b006ff0801824e520002a1a7354000c85b30c001e90610800260824a4900006480c6098f60001821f350000a0863cf1000024803c08ba9590000848006023f58005c5ae420001e0fc81400280801b6b04c0a4808408478d900006c807819b42c000808003b3013d44806c02494401e00865e0d0000bc824a08000f103de608008399fd000240800265125d8880181047680012066a6c003408154010010bc8026080052f021d40801e01e4c400c608e029d000038800a08004c10030b48006062a78004ece2794003c32031c005a,
  0x7f400001c08111b3004f38801802350800740801ca5001310801c04cc38000e0800f9501717c81ea09619804200dcbd8028e0803fe902f93480200324f4003a0800fad047aa8808a0807303004074802c091ff400122aa2280042080089b04427c8016428cb80008080c2a7000188807008006c500ade8800e08001c90800269058d8d000a0802543003d9880080800b8d13f708800c7707d0001299209c00dc05dd4400ec442cdc00b4080136d0038e4807008008e100369c8098121d5c002a4326d0002e05b5cc013a5264e000907cb8800006080b8070002a4813c03e79c0332080303b000ad881b00249280034090bc9d0000308042906264000c08008c3004164802608bf881000038802808000df0207488006080208908d60c8024080076d03b664800e0800593646b88802808041e7046998802483a9f0006c044dd8000608066c500cd74806c,
  0x8000ef080011500f1bd00f20801feb03d5d080c608059ff0044e48024028e14000a08006658ef75880a20800209011cc481ce5137c8003e08001bb0cc8548028109cd4001a08006850287f880a85644b80048081f76f000118801c6831f000b62a0b0c0046080002f080016f13d419013a080014b9635a4805e053c58000e0831c9100082c808839ecdc00860835e63000170808824fde001a408005fb0c44b881fa8af77c000a08052ff004050800608001c1210174808c080427300493480040800cc7007b9c8026cf19480024386a500066080002b08001c927c7fd0018089b76d00001c807608007cf42889880a84c1e6800e6ce0a2c003c08c1fa900006480fa080008b30732080aa47c80400fa0801a69004b78806278cf34016c080007102730c8056306f7000ba0806731001b1480240803f8b00166c800c0862b4300005c801008009e300492c800c0800cb500576c80200809fe500376c806a08492fb0000908158,
  0x2a95e0004008021c1000de0828e06b9ac00200edfbc002208000170e3e80802c5f67c8016209eecc02bc05d92400ba08328a90000d880060770dc0062080199319a818801c080a4ad008bb08020311170001208e561f00001481f608023b100426080d80806d7b000750802008002654e8db080181c79000004306a98006006931800c8072758009008033d3000cb88006080010f4a5c1c8010080118d0036248048080509f02bd4c801a084bbd500003880060304dc01126a94e800382497180088080018d404b3880720801a21003aa48068749d1c0034080011b0191f480440e11340072086f1630000e08060ca6be001ce080016f080022d060dc501f2080005302c62081f082cec000b00801d2301a3608076083782b000204800e08004c7003338802e0976a4001808000ad080018d262b0d00068a90c0000608129af00042c8092080025f1969f080700803f41027c30810e,
  0x80010108002ef02426900301105a800220f7e24005408006cd138f3c8002080aba70003e8804e080c2bd001dcc800a1f2be800b008042d3001168808808022670056b880a4080010f01ed00801857e990001e207be4000408000a33abec4806e08066b5006b90801202bd2c00284f8c9c00144007a4001c029544003e0802b9700226080580802eb70122d081b0021ed001ec080074f0539888020033598005808005931627f8808cde2b7001ea0801ad5003a14844a08031d50106f880264ed15c0048b5c124001c0800d690b247c8018080299b0202d480066d4538002008001cd08004bd011dc90018080872f0019e880283d75c8001808002510c9eb8801e080073704233c8038026884004208008dd0511a880040850b0001a04211c00b2326a48002c08064f9001120802a08021970024948166080b45b00018080b01b66e0002e02af3c00720802a650006608020,
  0x918fc042c080007f080024b06cec500200807895003dcc80ea02f9f8000a080044502b92c80080809929010a8c816e286ee8004634fc44000e08180130007c080480802f57001c308028083e34700012080440800a21009338803c08007f700d0a080be05bd34001a0802d4d00b390816e08026c30087a480225b67d000a40802309004018805a3c2a7c007e08036b906a358800a0803eff008f4c806662a228009608009ad01c2b483b673fd20011803f930004859a36000320800eb700569c801028587c000e68b7c001ea0801d23002b7480b608005110049008022080112d01c80c80060a03b0000e0e41cc007e027e380058a9795800de3625bc00ae02edd00038025be000280804be3006690800e1107bc000c0806fe30019b4805a0273580054044a80020e1455b40048080cc230006b4806206c610056e052cec003e,
  0x80a301003880807608cc1c00500904aa7000014805a03fac0008a08030950015bc8016174300002608004d5006d0c800a08003b30064208024080917b0003188030241db800121386fc013a0800bcb006020821a5a467400de684ab0000802e160000a0806485000984801a034858008208007dba0811480240810ca90001d480380801b4103300480ee080149900fa8083306d1760025e2b0c8c00080a99dc000c0800251025ef48016c890d00024084467700013880323de094000612af18003c02f3e000780801ad5003ad0801274ec540066081ab2d0001008054c932080006083b7850000f4809a09026f5000048809c68bf2000aed704e400aa0811c71000b3081e4a37ef800d23af80c007e0b7ca80014080325d00c7a08082081d765000084819205d6d800120800d850cd83c802c08009a969f34c802e080028301d7608066,
  0x861ac30002648182049d00007808033cb07abf08046080a3a50016a4802c0800d550018bc80160800061080007102850100aa137fcc001c080427d0182c4820a0493e000f2080079f01092481cc0808ce300b334802a5c6a3000920801a2d009e5c812c0800949d581bc8004080028300ca14805411ec1400b0081fa470000c480105f45c4000e107a8800420216c4003a080006121cab080560b4734000408000252ce3bc80f208091ed0001b881c00f0048023a08029c3000b1c8042080033b00d8c0803808bcb63000050800c080013d014af8803c0804b850133c0804642870c00621aa8b000dc0216d8003608185950002348032343eb8003090b5e8003c01d0f0003c08b4f8006a19a814000208023c50233c080ee0845c0d000234810a0a173a500001080100766b000680cb86000ea08003ad07e77c80be085b3750001508048080008b66120080c208199070001dc84fe,
  0x83059b0005348030080263f00384c804e2000005aded88813808006fb195fa8844a6fa7ac000208001a5080038f028931001e0800b110044bc802a08000d301d8a080a608000254ac8ec800c081224d0001ec800c073b9c001808022730054b480020800f53233c50801229c32400b4080006502b04c81502c618c002808461d70002dc801e080c88d00391882101c69c800b0080448f01b038804808046f9004448801608000e501620c80120d9c380026080d71100461c80040804b490007d4803819e8fc005a911b6000540a58df1000008806c080002508000670762a100180eb510007c0800e59013ba88002080132702948c85dc080010d08e10c805e067b0000180875209000030803c08007b503d278801a08001e702584c801e08010f3021cf8801c05a7b0000c1a07780036058f7400066274e0006e16647400040801835004af4803e038cc000300802f1100aba080100f954000a808200dd00039080f6,
  0x508108004e08059e300adfc803a0803a630005e88054080445300405080140879ceb0000b8802813294800420d836c00e0418fb4001c0542f40068080139300b944800a0807169000ee8808667c144074a080364f001f4880128ab14c002a273c800042078244003c3fae940016080762d0047e8802a0800859003e4c803c9812f40054419b440056040e3800dc08007d3054a808018376fb00032081d08f0002d480060802b27006ce08046a121dc00780a4cdc004208000490b202080300813847000180803c08000671fff38803206686c001608016db0014288044080cf190001f08048080a69300c620800407e4f800360800829007284802a097f680054080125f04011080300800d8501b8108024080003b05266880060986eb300000c80126211f800b00802d8902a9288040080236b0123a8805a083358d00084c802a080100300885080180261000006,
  0x8b4084000a080144d0136c880660800443006ec4804e080004908001a3775dd10018379b6000440842ad9000088806072d588005e0804b590019a48038575fd4003608001df023240807006b5e0002c4066d800060851a5d00004c80060d1c90000c01bf8800420805aa100606480c4080035533bb8c801406bdec000a083792d0003f08054a8b5c8015008b6bd30000a881b6c09d8c03f20ec288019002fdd80020374f98004e0826c8f00007c804608302bf000510809e08021dd00508c80640800ad9023514800208464bd000388803c0800139cdc9108016087d2e500018c80320daba00010a14b4000b408048cd00c7388014080176307463080180804ce7030c8080061c7d5c003c08035bd007f9481360b2110001e0f074400120213f0003e029194003c13c324005a0800ae707aaf8805408016cf00c020800435587800f637659c0062,
  0xb19b4401562693c001ae0818f6d000894818208000fbb31ca080180967071000010800a0803b710074ac809205faf800f40801b2f05d3308002049aec00dc2dbc6400420800dff06081080da08035dd0431b480ea5adbf8001c0800c0717d810800c049de8007a16b814002e3b47c8002c080b1b90024b0800425006800243c4080001208068d7000dbc804e08002f50099c0803e7b63740118027d5c037a084eb170003a0801627cad400603a005c008a080856f001f2080a408002830067a8806008009590227f8804008087350107b880020809e2300025c80044f61ac001e09a1d00110a77650007c080048b659478804408005b310bc70802a02531c00460c7e900054080002f080006bc963a9002a081bc370001a4800e080e68f0003b880460725f40006109e60001408a81801fe1d743c04cc08039a702c1cc81380a6cd40014,
  0xc2e11000180800a970018c0800e0801e2b00ba1c803663f5980006290b0c00660800d8d0022608070080023986ca00807a0b1c7c003607da20001608513430000b480140d753c0096082888b00046081300801d750224408308a22150008e08176f30000cc809c09366c001407afd4002a08004eb099ca080360806887002df48018469db400340805cbd00558c81a608136130000d0823a04d2f40042080f731000b38801e080fb7d000fd4801e0800c310069e0803c0b781cd0000088064080079f0026a0803c2897e8005a05996400020841d0b000050803a08002f501e6e480200802d1f005ce48046b559f0004e11ab94001e0801147002718803608000c50129b4800c076914019403680c0036146c80003a08002690800455017e45001e08011830040b0802657f0ac006a2318d0003012c9300062081792d0001f480a002a51c005a0809d3100232881d6,
  0x8007790e977c800c09510400041077fc000e1cbed8002a0834d8300007c800a0800469127020801a0801d1b006a5480580800b1b004734802c0800e0904fad4800c42a7b4005407a4d400600800b6f55219480100efd6c000e08003a9ae57c8800608018a700148c80e40c92b40082080c9df0018f080c00809f37003ed080320804c4b00321480640800611080062300666d005c05e2dc007008006f100303c807e08001b149e7b080a80800a3909c300825a080663b01893480540d825402d00803feb00987481a80800d21001bfc801421eaac00460800a930b1c00800c08044090003488048066bb8007405d4f0003408001e7007a58804e080521f015b4c802a040b78000e0804801001bec8054da5d4400a20ca21000ca08025bd00a82480420800821039a38808c08141c5000260809008038530010c0807e08016f700f52c80045f790c028289f3e8001a39e1440004067b540006,
  0xcee0c0046159c48001a164c9c000a081f3030000c08006080009d04aed480540803059004644802408001af02277c8084080135d25f1f480b608025cf080b90837e02eb5c0360080a00d000f948066082bc0d0006c8805408035c3083f60c01e080166d020d7c800c771d34000a080022d446268804e0816b950005ac80544081bc003e58d7c80006da89640046b9a960009010e540004e061c2c005a08004d56433b0800c08001515a0c4880389ccf98002241e98c0012210f00000c08046e5002898801208f4840066081180d00175880a456993000ea0812b4002878dadc00060812017000180807a08000e30109b4802803e544002a0e8db80012080161306faa4813e08006d91c41a88180080003508004a3073a590120bea3e8031e02511c02a00801ba70083f480f20e24f800340800e6b019bc0801401e818007e080d1990002e4800c,
  0x16a434008e08002bd010d8882f006c4d800a808006ad006838811808001cd0307c88230505a78019201b9ac00120802a5f017b108036080ffef000364801804b0bc009a0800a1f01704080120800a9f00f474800e080026b03a30080040847f80018080046313e9188026080078b5a7bd4801623043000320800bcb00172c806a0801c4b19c6f8802401a55000aa08032150034f4802403e24c000432b83c00120801517001188818e080bd61000c1c86525ec3f800680809d1500b3788114080033d029cb0804c0801543027d98800e08001b70732ac801628b9f0004a0805f63009e9c801875c90400967d6d80003610546c000a0851281000300803e080119b0038e48004a99a64000e08029e9002c20802ec0666c002c0832e190000a4802e2846700048d794c000185d5370001e08003b901c0a4803c03308400683aadd400240802a83017d148018,
  0x805a9500129482b608150df000a8080022bbefc00180800935090994802808025270b622c80060800e87003390803c080275300598880080647980006088a0dd000034802262f838007208bfb37000054808001d2cc000c08001610ebff4800a31c698004e080259f018aec802a0cc2e800083a301800e41b2a4000ea05da04034603426000a2483d440282080073700301882f40800043210ed0802c080152b0013288006080277f011224802a03df480042066ed40018028984000a7069b0001ad60eec0034080032b01b8dc806c0800abd00273c801812c2040006080007f080013304ae8100180807a2d009990801413e008006608005f3023d1c806c080049d27d9ac800c2d9e3c0024189c140072085735b0001c0804606443400560800b2929b288801e2de45c005a05cfa800d653195400b414a7ec000e0802653007718805a,
  0x4075000f008025970026b0826e42ad4c0096080b2c30009d8800c08099fb0006f080147644e8006c3fdf90031008001511cd970811408016ed002f58805408004c70729008072080748900042c800208022a3054d588048081f235000178801206db140030bc060c001608d99f3000078805c037ba0000620837c00820802851004c50800208d2fc003a08013df024a08803659d6b402240800223007f6c81ec0800b5104cc54801002a1140050083b8db000284804c0945621000024801a04a3800040628200000601bb34006e080177700368880660800dab098c848154c2e9d403680808945000b0c80060803b9f0003e8803602171c00fa0801d53012528800e0c58e4001008004ff0c297c8062b919e800100335e800180840ee900004880480827b8008a0812acd0003b4801e0802327000b58801e08a6fc00240800119080026b04f2e5001896c75c014c,
  0x8005add5b30080060807721009a948022080461303105080148d1ee8004821c66800780806a4b0004d882920810b8b0037d4800c01e384000e080559700bcf08010083569f0000f0805c0800ddb0bc588800c217e400024080a00100089880284e0408003040c368005004dac800840800301036e20805a0807a5f0005b4800a080078bc41d7880120800151478134801e31beb8003c082247b000180801e05604c00e001bee4004811384c01d449a144057608006df06e5a081bc16cb68000a0809caf001b848036080065301a898801a089f0c00121c4c50000a2ce194002408002510097d4805a0ef400004808000c5013470800c08709c90000d8805c0800f43047120802879bed000247cf308000861dc7800162478cc0066080013700ed00808c08003470800425006329001608019930018b48038080017b0b188c802801f98c00fc08000e907a28c810a,
  0x800b8d0102a880c80820903000658803a2246c4002c049c4c007e1705c002be084285d0002b480dc03a4ac00240804a4100a6448014080c5fb000274801008741e5000084809c08001b100f294808657bde800880e7c4800320801e710044fc801c206cc400328633f8056479db6000040800e0915cf18801ebae5ec001408013930108f4803a080000b22ce0080c2047c9c004208120a9001b588004076770001808000a703c0c08240080011929f34080500802e010032208172080091d0b01fc810208221110004f8805c474d00002215fce4000e05dbe000062d4d74000c08034550290cc803408000b305466c80260832acb0002a88018db8038002e080025f0800313006fcd004e08001f30080a082f40840be90000a8826a08035bd00b7b480620823b930000a0800c08002c50134a88048ca7398003c4000002bc6f72c0220ace3c003c14868c0098c64cc4008a,
  0x8197cf0006fc80b0080149f002eb48018dbff1c000a080247d005b20801808002e300b43080780800d030033c080264d0404005e2001d80042080045d080059900756d0012080092f136890800e08031190117f4800c0801f0d01150c801c0801b9d041c4c80060800a7b29f448802008003a1003e08803c08047390064a080300fab80002408022250068c8806c06146000ca08002cf26724c82160800b7b0310208240049e600108080094d0138f08246081e33b00021c802c4c3e14010c08018e5014f7c802a999cc0001a3eb7b400845211d4002429756c0066080792b003890800c44dd7800120800cf7214d8c8022068af000120803cf1000bdc801a049528000c02e180003a08032a70006e4807e08009430033308014083a6fd000058800408ac0390000608068d00ab00106730f5c015e0800355006a5880e208007cd06b2748098100006d2c281c80e4080327b028ba480dc08005b3030ffc80de,
  0x8070a50009c4805a08018350085e8819803c18800280800dd5094f08801808003a9009cd881028a906c003017b3a400384336e40118080047f8a300c80122d3d5001740d88e801ee080008926407480a6084ec430000608068080276b00b6908006122b240004080297500338480380bbf7c00220802947004d888150bda96800f820a388001c08001070800335012841015e08067910003ac811808016af02709c80c2080036d01507080181000011d1522081a8080142f02ae70801a08009490605d4801008004930068ac80a808000b51a3094803c18d5b400320805cc3017b7080a2080037305fb3c80240800f7f00c10c8004c96ffc003202e4f800400d43e8006008003ad080066500514901ca040ef40282987f80003a08018b91b40ec8084478e9c00240805441008b7480ea03c3180068089cb8300005883720800dd5016e2c800c08068170062548010035f94000c080098f00882c8030,
  0x80095f9ee60080fc0802c9f0008d8801c08172030001b080240800517272c8880020800a75015fa4801e08002b3006068808208003a900bd2480cc08000b3d3e54c8012108e88001a9d54ac005e0807a4b0081188038027d48001610f4dc00362c5b90004208001393c3264800c080d06f00048c800808000e527b9ec805e08a2b47000018802c6dd470008803384002d898ef70001008df23d000030800c080030512784880180801f9702db588008067018004e08036e9003994804065433c00d8080106902a7ec805a09607800da2d2e3c012c11148401c60800a8b00948080240800a57014c288060c6ea180042048fe40014085d2db000064805408081df001a84804608bcaa30000188042082b53b0001a4803c0801c4b03bc04801e080033708232080328801e40066080ae130017f080f00803a870047f081741a5a08004c08060e9000e10801409284a1000028810c080606b015e70816a,
  0x8bc5150000b0802e0802d4d00fc3c801a1ae100003a886f74009c081ee77000084805a1316a0004ac66c44001e08001075585f0804e08002ef02937480820800025bd91b0803e3c680c031c02d3240270080427300066c803c1f2054001e1e6a3800020801cb500652480ba0c2bf00082080070901bfe4803e02eb5000840846fb1000058808a082c027000964802a0800e8f003380800a15d9bc000e0802593000c508024069a48001e08000a3080028d081885003a34996800780537d80228926b380050080377f0013e880aece4d3c0018049de4007008d00c00cc0ea5ac00ae08035e700ebf8800c080059320520080308539e000260802c930009c4801208193a50005908054337cb80016117aa404100801de113f25c818608003e511cef08012cac864000c2a06f40064080107318546c805408016cf0831548020c43b8c00a2,
  0x80007102a3d88006043374003841d23c000c0800083024b74808a025b70004073e69000360863dc9000174800c0d36bc004e031e90005605914c00c41ee844002a66be98001e0801d2100e55c801a037918000c3a5b600040ddf82000300801343001c8080121941b4000c08002bd288e7c801e080bbc9000f1880567fb044004669e9d0006008020c501e6f0803c7acb980018080048b0194e880020835ee500026c803c84ca240016080b50f002f40802a08006fb02e68c802c08013450088348004022e6c001208002d70798d8803208049e500141480dc08007f700dd7c805489d39c000604f30800c808003470212c8836a1aec5c016e080050900eda880ea0800373080040900f32501640319fc000a3b8c380032080dee3000104805808005fb2e218c80144a4b5c003c01a0e4002208024c50014708032293a8c001e,
  0x80074b49eca8800608011a1001dac802a02983800862870ec00640800107012edc800608002a50124f8804408d7275000040824a08002e3008d9c80c80bb08400364625b00028080062f003ea0806e08018a7006a6c80b80801c2b0a12448008dd23540084080050b0430ac80480800dc7030a0480600800da30385f480a804d93c0040080016104754482a00bcc34027e08071f50006a08088080176327da10801a02032c0024080c2b3000154802208021f50240f0809c08005290109c8800214b864002802726400560800c0702c828800c600000287be5ac2c87ec81000020c4ccc001868b3cc008208002c5013cf8801a01ee5400a8076fdc00120644b0007808009ad20152080700800233914340804e0a6af4001e177528003608021af0a7bec8428080234508a22c801e0802719000c7082d008007c9014e90802873c200003202f56400d8086dd57000184809a,
  0x196914008a08fcc73000018802408003cb566d90810a0800dfd00dad480580868bb1000024804a53fd28003008020a1022e98801ca677c0003698f16c00304ca8ec002611d6880006060dac00280802ec300129c81c808157b70000b482b429ea2400467c96c8003201c18401a208003d1010fe082ba091e20b00001c801e0807efb0007f080ba19fcfc003608001bb00c4d08010da961000181a9040000c080060d18571880300808bf7009c48812605694c0044026e1c001e0800f2900af2880520803f79003dbc805637989800ae0806fcd005c5483d20800517031a38805a8e588c003402b8e4001a079f58000660581c00280db00c00300804a450007d4808409b52c00fe05e3d8043c01f26000063cbe44003208016d300b4d0801603744c002a29d7500006080015d0b5a4c801a080908b0037708094,
  0x6bdac00d221e75001f00800347078e7081500d1070000e03e35c0006726d28000a08075a1000c0c804e0802635004488800808b1c8003008151630017f88022612bac003c23d5f404d4092eac700000c80b6d883a80040080023b520f3880ae477fe400144aed7400163c5e38000c0803a79010c5080620805ebb001bbc801665406000080801127004150801808157e50003a0802409506e3000028805a92408c008a0389300136037fbc020011a88c001283c6c0000458d7d8001eb6a11400384674d40052080410b000d988002ba3d24006a1814d0002c080ec1b000ec8801c08001370b74808026080d49300212c8070080c27700030c80a808011810056c4805c0801877053da484bc08010e702753c81ce12e2280058057978003e0c77d6f0000048022099618000e08006ad002a74801c0800251101b5c80b4,
  0xa664c0046082a209000150803e08043f900035c801208101f5000430808203d56c000235ce88000422cda000063307d4007808009ad040f74804e20a7f800b4157ce000aa084e85f0000c48034029004000e357368002e08024dd001f2c801803d854009e080ac9d001880803a08018430016bc818808089cf00c67481ba08001156a3788803808002879ef4588004080029300b3d0802c08009f518174880b80801ec101bd3880240800a13001b00810802c730024008010e7005d9080e60e07940006b6f2b8001c152ee0020a0802b3d001ddc8050032abc0018080b417003914801608000610800443076891001408166850001b8804094c9680060049548001208003f50180b480560807aed001028800a1496ac002c030a7c000c080065bbc875c8030cd2374000c080a37900ab7c81b008014210f2d5c80a6131bb000fc08028bd019a28807a1622fc0078,
  0x80013d02418c801a027a600036149084001e083f63b0002d8803602153c00ac080050902f904826408008ef013134806e095e26900001080480803e05007640801e0848a1f0000c480289a63bc004e8326c8001a08044bd039cac802803678c005c0893e71000104801c8584d400fe085b5650000b8803c935b10009608029d50cfbb48058084c6ab0000b480aa0800a99001b8080f0041d200166080122904349480ec0c5cc5b00000480d00802bbd013ee4803e2f88e00448080298700ed3080de087da400325f79b0003a60a6440036084eac900009080140804963023d38800a0cb4b4002c0859651000224802a060338009008492530000b8800408023c904b540809008012df3ccba0802008112cf0003e0811e08085f90004748020080068500262c80100800af3238e3c8020174314007ccf983400860803b11059c00806609022cf000014848a0a9c20034408007eb0028d8801e,
  0x8008cbc07b508046082c5a300012c80120808465002b8080720802665016854801a082b9c300068880160801dd7148df4801201d3e8000608d264006806595c00b436539c003c298724000408002c53e54dc800208011450190d0803c0800e3b00bfc8804e043d6c004e5ef060022e08000673d66e483c6040208002408019ed003e30803a08009f700d9d4803c12b43c0086080a80b0001788024080ed3d001cf08082080287500096c802408002950800821006ef500d81f05cc004e0d537800140800f2500c370801e080076150cca480460f4248006e0b1b9c0052081ace10003488030080a729000d088018039858006609b287500000c80920ab33800d208001d31b9e1480160801bd7000b588060069d380006b92fa4000816cf1c0024085462b00010c802822ce9c0066080bae3008d1880440800f07003e508054081662b001868820e030edc03540826a40108,
  0x8006b910f16c80120800313b146e8806608072e30048bc8012080064d0147c884420800c6100669c803608003b9008a7880260805149024dc4809008002bd00b45c800451f87c00180800191014874802a0800955009ae0803808010af045dd08054c1bdd800044a5e00001e08002d705ab94805a08035ef060f308056080215f00a6248018086a2e90000348016482808001808005bf075c18803684e034000c080006703a2b4802a0800dc9001b00835c0c8d08006008032ed003b48803414b860001e0803335077fc48002088ad2b0000e08046080011903fa2c80600809521002034801401d32c001008000a30f759c8018080413b006f9c8038046c7c009a08046f9003498802407347000241f9cf8005c08009ef05f1d0806a76c224010a0bfde8004c08005adbe50f0801e0800d134ef2dc8348080032b032f6480680814ecf00373480b4050a3401c6080374502c8e0803e080033b41eed481cc07e39c006e,
  0xcfc5c400c850143c0192080dfa3000400801c080bfe100430880c85064c80412033624001e0299b800a208008830105fc802c045334005e080016703e880800635e374000c08038e3000834800e2cb6c0005896b2b0003008009e30ad2508032047e6401a408000b3112484802208002ab08005f300dec1004208026c902493c808608001cd080025101c15100225fc58c003208001e7012da8802e01c11c001e080081500c45080060800aed0014dc800c1b9fe400840694a400d2180000da859a0802c08012b90600f88022beed5c00e63c4ce8007e32677c037e080042d0365c08010035760000c3489d8005431ed20003001a100002001d840003a080aceb0004d4804e0800cbb161d90802a0801e17008ae480120d66c8003008082b5001f3880e038fe58003c08026ad02a2e08460123ba000200823f83000220800a279a440038,
  0x829cc0002e08006cd05a9248018914f940014082c80700022c801e08001df017830801204729c00349c665400b408007cf2719d483f0085fba30002ac82f0080023b019a4480180800133080018513999d001e08025310b2d50802a2a088c008e0807393002f40801a070cdc01b0080018d0a42f48064080013d016a1c802cd9946c000a1c43b80006080568f0067d4805c06e714001c2c9cdc001e18000111584c0800c080026b0cc6d880ba08c6a2100005480a46bec7c006608736af0000e0808a0801345003d9c812a080c6b300133881b0097e180170080006108000c531e09900be1eb3c4000c09dfcb700000c80020800265037a6080360edf4c00720800455042af0800c83b298002208000ef04dc34801ad82380008204ec6c006e08076330002608150080298f0055008028034e90003608003f1025dac807e074748004a2ff2fc00d008003011078bc80206e10ec0010,
  0x800223342f1080527ff35c000608004bd00966080424cc8fc004229a2e80062080134301210c8016080003d0800053048fa90044080496d00146080d6837d8c012030ee2c00c2080387103725082b093849003a24f35540012080031d75c67880023a9a3c001c0817a40030080017500a34480020800e2103ba8880120800833018764800608003f10421b88036080109300e444809004e2bc004c24cdec001e0819a3f0003d8817c0800c6d0032c0805e080a22f00225c800816e7fc005e080002f086e68806807ffe80282080018505350c800a1e9510006e07cde400220801843014a90803805e4c00130129720029008002ef6f89c080fa95e1c40026031d0000401d1480005a08026dd0c453c814690f1c000ae0800a670197b480d2083b0770003408010080072700b6a0801a0800551509e7c805e08005d1074850801ead4ad4000635be180014,
  0x1c1f8001e36b9e400100c1eb4001408018e500c5d4807e04d6480018080319f000718804c080122b000e108062080c0b50006c4808e08005096789f080d208004ff0049d48066056520000c080cea5002538801e08101f9002a0c80bc09044c0280080003d1947fc822e0bd3a802d0080009542c4f880f2022aa40028081b9c100020480020803599011fe080900800ceb33f5808016080024b031704800c45af14000808186590001cc80221c7fe8000808011d1170698800c05414000120814035001384804c020c340002a24900003c0805a5b0002a880401ed2d800744d8fa00028080007f08000df074e5101ee02261c004e6ffff8004626757c00140806943009fac83d2080004f2a3a00809a0803d9d001494800e08003730268d0803c0884a800220800737004194804e0801645000ca8800808025f9056a388004080abbb0017408014058a3800640800971ae95d08080,
  0x80125f035ee4803a8652f0003e0807d63003674805e080238f0c4ff8802628a4a400460809017000ea0802602123c005e080891b008388802c4d2fc0004208003a1048eec810c304dac007808005ab01c1048218080300d02137485c4bb3ad4002201b108001a16153c0058888e1c00660872b8005008147c70009688058068028006c0389a00002031aa4003c043fc4004205bca000100802a2500144080140801541001ad880464fe894001808026d50de2348054080058101a2a4c0440800fa302353c800a08002ef1c28e8801404cbd00052080100f00330c806c08004933d14cc828ed5100800180800a630085f8803801c62800580801ad5002928801408003a908ae6080821e68dc04d6022b50007c314d78007417d950010c02752800ea091710700002480380802291001c4c80060828345000068800608006078ef2748012,
  0x800e172ba874806e0a68980048095a1dd0000288016022dc40480080009d02e49480740807ba9002d8c80767dc9e8009c23db7000300d26f0000816fd00001c09d57c500001880200805b490002f880de238acc000c02d214003c08002a1005a2c802e0800f9500ee20800c01b0480014309520006a9a0e6c003803689c007e080368b000e6080dc0805e7300520880680806efb013af8804e080058f0063dc8028080013d0800167086515005608008ef0437c08036081bc770005d480700abe32f00000c8090080074f0044dc807406a1cc00221da7c800860800a93175c548106a09e30026c14316803e2413ea400ea08bccf3000060803c08011831bfdf8804e065004001450d3a4009a08001b7145a708014158908004e745d5c004e08000354f4110801808029d7028ae080220805e1b01d07c801e08ed82f00006080180805fe7000bd080020211e40024,
  0x2200680026080a5a30002bc800408000df0800503024f6d005a042c9000140813fff000478800a0824b3900026480060802285082c08804e3e00ac001e0806ffd00e31080740809f37000368806008001fd00ae388046ca524c0026082ff23000130806408012bf010488800601ea5c006c19b12c0056080a0790002c880161dd8dc00a808080db0004bc8036080159b09d110801e0801c8b001ecc806e0800bdd001858816e0c5349100000482b2080021d01d1f8826232a24c000e0212f8003a080b705007b84800c0811167000324804877523c00122150280080100009d0f0a2880cc0802e1f03d4608024080340f00d86880580800a93007728801820962800245760f000360800bfb0040d480980221a40058086dae1000054808ccd802c0034135d2c000e96602800f40801039270d2080480801253000f90808a08da3b100002481f402a43c001e080139f0108e8801c08028d905b0e080c6,
  0x314f600024080002f167f38801208148df0003c48066080101f41d598801e080a53b000ab480280802d43009204803c09179c100003c8048039174002408522cb000054802c080642b00034c800a04b120003e0872c9700002c802808097a50008f480508fadb400820800b474a1db080540ea6d800420802c2300626486de0800a1f0027a8805007aa28001c080095933d830801825164000380809c65000eb080780801dc50168a08012023a7c00160800445004fb080c00800c3114e71080127abdf4007a1e2e780012086a0e7000064800a08000a3056f40802c08050ef01505880720c1eec006004609c001c01e78c00081a624c003408006b913d8d4806e066518002403439000480800119010ae08030081bcf5001780801601a8ec00620800503003410847a4e9bec048c0e38fc000606dc28000604b0dc0046080068501f860808005d2200004,
  0x964330001e080dcdf00150481620800d2d84101080b408169490003c88216080018503a6dc800a08007bb0045a8800c021390002009ad91300001080160badd4003c0f4be40008082328d0004e480342add4c001a081e30d0000a0803a8b4d24003689dc00000c0800223a4fef88096080943f000aec806008001f305247c81220955d5f000028807808001eb23e8f883ba22657c00880803121012804819a04187000040831d0f0000d8804409818000240800d8b002498800c565360000408021731256288006517494003c03f9e40054082270b000144815e100730013049605002460acfbc000208006fd013fc0806008006d300ab8080060c46bb5000004803672c54800460803e110282fc800608008bd006c30806c081a993000918809e08022e1005474803408008a525d9f48014080014b08001f30633a502b20800eb91f2e38806a081710d001bcc81b8080434f0006c4802a08c6ca30000508018,
  0xd4a9680004086f6b9000120802402cbc8005408021410009f080122327640060080009d08002e30280d500a40801a6906bccc8070adac540006048eb800120d4f04007a0800133080063d00e9c100c60800f533cb62480841bd1a4005e08000670dbd50806c0803ee7000678803830675800784498480066080006102650c80040c122400560800fe91140b8805a08005db0c4d9c80040ace0c300000c814402186401327596f0040e8306f4005008002cf019f84803008007bb0c1ebc800c083898d00007c80103fa02c010e0801391120c60809cb2b5b8002c0ac9f00064038238000208008cb6807a4802a067af0000a01a79c003808216c100086c800a081b37f0001c8806808009d963d358803aa3c9ec0032080035b0c323080e8080015b04716080ba209afc02be080055159a15080620861973000094803c2dc9c400360800925028b3882440802b4b0a05c08008,
  0x802c87099d28802806f64800601ee0e800240812e2f0044d080145e6e28005e08005772b2d148024396474001404267c003016413400a608835000020809caf0005b4802a080100f001438800c200ae00006045d1c005208002b3119f10803e08b7bf3000034801c026b44000801de840018080177b000b3c800a0805b2b0016c8806e080139f096c5c809c080009708465c81f62184d8038a955a1c01aa0849be50000c0811602824c00169af518008c123f50002403fb3800045409000012080aefd00039c800208216f500012880540800eef0aca5080c006f9500016d0598400320851eb30000e080309ab8c00030080142103452080520800d030137f4806c080044f080085100483d002008004c12e2034801c0807d770044c4807e354a50020c06edf803a8087545700003880b20801d690021e480020d4a200004080acab0009a88098,
  0x800fe9166380817604471c02b8318f4c001025f14c00e606261801960801b73020364800801f4540054080588d000994800a0802dc500054080440800fbb01f748805208012af01da0c8048080788b0058bc80120800175080044900ac2100020801c730087ac80a80800061058784807e026150001008001cd0848708006084bfc500012c801e080096b002418800e08039fb04012c80a85af83c00de0276800178019f5004e00806ef3004890814411f8f8010210d31c005445f5940006080004306ecd0800826d88000460804325000fcc803e08000c1021ea880580275b8002c08005bf35deb080521c2534001a080026502357880582013d8000e0d05bc00789ae25400120805077025d7880180804e9100ab888024080090701e640801808008c300739080360804625000de480480800c6d002224812a03f6c001380fa05002600801b2500223084d808007570073e0811c,
  0x80045d0630b4803e082cef9000178804e4e533c0024b1e33c00a208010a30e407087f035463000060801e07000f54804a14a170002e7beebc00180f233400320801615000ac0801c08074890038b8801e2ee1a40068752e1c009438376c005a0800e710044a080bc087a7bb0000288064080002f1f2de0800e049e340012082097b0016a080580ee4d0005008000b303f25080400646b0001a73e7f400b20805e4900928880e64f52bc023208005c92877d8817606742401fc4ed9bc000803c424001c03d95c00a408013f31b1f4c811e0809c5f0004c8804804012801940802a6b056ba080287a2e3000380800f070e8b2080581b4cb0002a0806e750011948018a70d84000e080052f006dd0800c080089b7dff7880a208017f30fb71480340c7f4400fe10033000400817f2100039080441e6f6800580205c8030c,
  0x80298f0006f0801e7ed6740006080013700be988056b4d714001c0edbdc00060844c2f000048803caee1c00056087250f00017c80ea3610c00010175020000e08008830f040c802e38a5b8000c0807907001290801405e388003408004810ae180804e08005ad00564c808c056a8c002859f55c0002080146b14b25880040800905018d50803823c20000280801e7103c6f080320809f890001ac8022229e4801f4080b2c300182081000801fe70194a08060c2e0200026715bac008e0800b3f024d38818608039eb00b43c820c2a00dc004e0832ecd000368806408008e1011a90827e08012df00588480660819dff000748800a082147f0008648024083108b00024c800e1ada70001c08000fb014b688018b39b0800507672d8000a0a5f2400181b8b74003e080003d9ae598801608002ef00bc4c800c080133704e6fc800e08003fd0055b880840221000016,
  0x804d650058d0800608010fd0f90c48030080017508d83c802a1af770003c61802800460804417003c3c800c0893da900005480442c30e4004008002cf45618c8006080254f086a60800e1cbc8c006ad7b590004e08000fb028ca480360810001000288803e0800fd14ba42c81321aed4800904e76e8001c08b530000c08015c107c758803211341c01d20802239024db0827e0818c0100146c815608103800dc09c9f00062080006d0555ec80a0093f76900000c8122080667300209880820801a6b19fca48032142b8000044633c80044080044f016d50801c08006d902350880540804207001e30803e08092a1001274802408035d5037334805e076d700024082fb0f00007880b4034da0006e0824f85000604802a0801541202cd0803c01b838002412f350002e3a782c0104080033d9249dc80120860d4b00026882d60607f4058e3d5fe0003c08002f9053ea8801c,
  0x7770c01641050bc000401c1f405e20653a0001a0f5b540012080147105a9c8801607dfdc004a0801183008df8801caa9430000c081f8cd00019880e4080918500105080f80c9e00002802247000e013da10002408008830cf508806c0800035056ed0805a064a0c007c1bb94c0026bb0fa800360ce92c00b8080004f0fb67c801419b2bc0024ae41cc000408001070800191020c650018084807d00024c809c0873963000024803608020b9055e308332473114026e31bf90001204412400542882340108080ca0700174c80020800ceb03c9b080720800949bac824801c084b88f0002c480080804223034fe480be0d3f6800ae0810c3d002bbc80bc0801a2f000eb480061a68880016ab462c0002080024b09a4c880060805a130151048066044c0000b4080107b0d6da88298082c7530000d88420080013900c28880143d31000018,
  0x5113dc00640801a2d19484480180810f030032ac809e7704d001480ebc8001561ad06c00ec07e3ac011808035b70048fc802c0800779009cac8028080ed3d0041348008080056502380c80340830bc50000fc80121610e8013a64fa0c0030082c6f900007c80120808e690007308004293508007418ef200018080628d01049080ee081cb230007d480b603882800940802eb704e000800608005110168fc802c322ebc001c0803cf1002db4806802e2c400ee155088000208000a3112e7480d020f6dc00920803a5b00fd3080ca2c3bd4023c01cd3c01c008018c1147684814c02cdf40030080862f003fac80520afff8009e080f30b00026c802ab6bad800b206bc4c005406477c000e03a6f00004047b380030084c561000078801e310e0c000852adf400062b68b000fa081154f00330c8030a3d6dc0024,
  0x800101080017b21034900240292200014080012502bb88803406d050001e0802225002754806e09285e1000038803a249384000208396eb000040806c5dd1a800f09a9408000c5a7e100034080098f03f7988014097118d000020803c08003ad0fc9f8809601a4d400420d0e58000c0800bb703a3a0804e1ac44400487483b4000608006fd002c1880365d0d24025008000350c2e2cc24c08013d901b0cc8002080988300d240805e08005510155c4800c8c6694004a085cba300003880460800fa10cc47480380813e770002bc801202eac80084753af0005808002337321808074295aa8007e0804061003fd4806401a07c01020802ee7024750800c04bbb8000e0cdf13500000480428bf3a800a2084e553000134801e0800c831daf58802408001a50e11d08018146aa0002408003df004b0881322d0a0400b805d2ac01320319e001b20800f5b4e354480fc,
  0x8002dd0fa8008020080206300e1408024222658000c08005db344f6080d805b8d00070069a5000c008009e3b60310810e5fbf8c006e02f8a8001219463c0108080013300e93c801e08c308002208104bf00570c8038080478903e9bc80061ed688005e08008e91b2b44816e0ba27000c608020e7015e4c83b6080089f01c078801e1110a400a00808f830003b4802c08184c900011c804608023bf09fb58804408000ef01739080180ba08000604abb4000181845d0011808000d30800239175921000608005f33af50c8062081201d000e50805e082db2900018c8062082af6b000190800c080115f4e1988800608250730000a4804013d46c006e067df0006607f1440090acbb2c009608000c5013e588054081db150013f08042080340f006c1c805208002a547e9388002158b9c00a608000df02287880184ed938033608008bd00c12c80ba0326b8020a081bdc10000848246,
  0x798c0000e10576c007e3b82c80004080010f02df60801408001670630b880160803f8b0005dc802a0801a690042a880068b19ac00241bfda400066d42c8000c05f700003e0806f170002248028080075510d49c8132080048b6d2bd0802c0802653000ab88018194cd80010080a0330004f880ae2586fc007e111db0005015cfd0003604ef8c0078080065b00264480d605edb8005a0803071001e24800c08002dd080079d004dc5000e080a4b90001c081a8188130046a080006719a7dc801c080122300e40c8020080092f01fdd4808a0802ec10a4c9080541bfdb8009c08013930192d080d008002ef3af7d0800c02c80800189f8ec8002c08009a301c0f0802402a9380018080ca0900014880040800f4301b1b08012080024b008a84803c08000b501505480bc049dfc00880a297ab00000c81e80800af3a1969c812a0804ded00d7288026080007f08000952bcf6d01f60800049051bd08138,
  0x8047230003c080080908b89000010801004a49000084fd480001008e0e0006e0a61b4004808658eb00015480c027181c0028390834000205266000d214049400d2dbf1e800c408008dd03ac50801e254e14000e0c29780148082bc2b0006d8855808008c30208c88018080575f0230588008284078003c080010f080024b024801004e15154400b8087e56f00006c805408114f5002fc48060080002f080055709620500180801bd10095f48036025e3000026f52dc004608016d9088020805494f0c8009805ba6800de02a49400943d56e4005a080015b0df1108014080442901137880123f3884002408053e902dbd48054080398300d6b48360dbfcc4012c0d77dc036643d5d0003403fb280042090caff00003c80180e376c0032080006b024e30805e08052c300062480180800ae709b07c800c080181300162c800610a7c00180,
  0x6abbc001e06a220001608006f722fadc80aa1a6fe00016223f5c001e08edec3000018803c56c7c00542080132708d34c811a080050900d32882801a2938000c08135cd0018f0800e08032c902da84801e3415a8005405f950002e08000ad04dcac812608006530040088024075780000c080023900b838801402bac0008a5ae71c0066080097713736080300448000016080184d001d4c803201c07000280800fd30014a0803008036ad009fc08036a5e064001a3d7fe000220eb9a4000c170fdc00180800b29002eec8002080358d064ff0800401bf1800308b25580024080006b08002830295210018047d90002401a7780588080b7350003d882900803ec900467880f404bcf0003208008db755d7c801c0801acf001d048020737e94001e0a2f43f000008804008007db013e788038081008006a080210d130bb4801e080052f00d098803c,
  0x8168970004e8804063a93800200235e8000a080676f000f2480800802a8300a18480481648ac006048eb1c003a080a81d001110801801d3a000020800119080065b00eb6d001e080a5dd0079a0802e08031f70042cc80020cefc0004c08001fd0207a8806e028c54006a0902b71000018800e0c7124006a13b82800240ba540007a08adb63000094820a38b3b80096123bd4039c08063eb001e2c800a48144000480375f0008c1954d80058080109100e5f88018059f2802ea0ac3ac001e08004c1d296988034080164f01b6c0807201cd3400320ff4280022080014b0146ac805a048480000608020510e573480084986ec0010080010d0ceae4802001aeb400166ea648003c080001f080010755eae100e409d878002a080026903471c808a082d2450000f08018080003d08000970dec0100120cfc8400120533b8004a33e5c40024,
  0x8012bf010788818608a77bb000054834a0a73047000008803c080014b0301a0805408048cd00a558801608036af00120c8026080103d065000800a9272ac00060802e93083a6080120817fd100156c819833732c003e09061f300001080060b4b5c00820ff300005008001cf0122e0800c14e9e800ac080009704e4b08014b3103801b608005171651348154aac3dc0044080021d07f414838a080169302cb4881de080edd9001c8c807e0bf76000200253a0004e080ebd5004c34802a0a8110000c08002a100ad188076b7dfa40036080079f5d7ec080600800d8d002d008068080b477000df080940804db10004c8809c0800337047490800608070c300fa74805a080c827005970803c0801a2d0fbef8801e5e494c000808001eb0c57a480163de6600006082c99f0000b4800c0aa657100000c8104080622700bc24802a08091bd00026080400889e000020e098404420800e4b0034f882ee08391d500029481ca,
  0x831ab90001c88030dc2648008c080683b000370802a0803d9100950c80960801ad521ae70808e89e35c001401d80400040801a050011f48018b95f2c007808a6fcf000054801a080684d0159d0819e11c2fc0034ae76a4009c080b9990007448320069b54005e08004b10032b880424a20a4000c0800713340c8c803808127f7000a7c805a01a638006a09fd56300000c80740800853088004801c0e576400603cdd1c00869448b8004c02a240004a080050305661480640ecf4c00ec087c95b00002c81b6a9552000b4112dd800de08007f78c2c6c80880805bd50022ec8134084ef8f00028c80600935ec00a00d404c0044080258100a57c811e08013190071408014080052f10de88816001d53800489d8858001e089f977000024807a080d16b00065880d8080146f0027888016100006d09c54c80601a54f4002a08196f30007f880aa08001eb1ac3cc808e,
  0xeadf803321e0524005e1293a800480800709015c78801808000c70282488038080092500ce98803a080ebc1000fcc800802312c000a0809991004290803208002391511fc83cc08985400f6d6fb3800242c3ae000400800bfb0026a08038097faf100001080280800053080061f0434a10026643904000c08001e70201c480100515f4000e65ed0000220a6a3d300000c8006080da09000270806090867000961acd54000808011fb01127c8034080a7c9003f84802c174bbc0022152190003808002091528c0803a029c4c001e0d55d000480800cf19318008062067b5c012a080230300afc88140080085d2762a880161f250400620800ae5095858807659baac012601f8c000420826c7b0000fc84501ac6ac00028e5d48006c08038d700074080480806f8f00df1081a80819ab1000120801a08005150ea1fc80280828ccf0000cc808608003717e1e108004,
  0x4a14140056080022300ac90802808011e703144080060800841009024801e0803653000ac880080802983000778800608077d500cf8c807e1343e0001c08080e1016d58802c0802a1d016ff0803a08a0fc000c2356bc00300849f4900021c800eb654980088370de8010808004930ee968803610b36c002c081bfb50009f480340ec3f4004e080076dacf7a08038080dfc30010d080465077d40018100006b80c7b4807e20d49800560801e2f00250483ac08051f701956c80d2150a500060080bb430002d080360800a7fa53b948180c3395402d6104388000e08002cf08ea5c802a12e0a8006c080154304d150801ed19774002808106c90010148020080015b0cf38c8018023594000603e968003008008510024e8805408023dd01862080c601b83c007208ef617000010804e080df3d001294800a0801d53006240806038fd00003207e6a4003c0800d4f01ab348016,
  0x8041ab01b24c802008009f7010cc4800c081fc1900021480367362e00006ce92f4004e080cf9d005788803c4fa900001e3203ec001c08013c32c1474830c3e709c003e084a4dd000298802a06b73400300800c11008bcc8028d2f18c00064410a8003c0950c190000308014a6a3a800060ca31cd000004804e08022b70449208012cbdfa40004226cec004e0e5ba801280801c4b012998800a08189a100057c830801a354001c08002f52eb054825a082d08006c0800ceb001b2081b40800053080010f18c52902d60a641c001e0802ac500783080380800a7f03976080160a21c7500000c803e080a9eb000bf880420802329001144801e0421a80030080436901fb68802208009a9008334800c097193100000c801808007d305f5a48036080031d02c5e0800608012790091a4800208005d1012a7080120e255c05d60836d0f0002c0827c08004fd067e9880180802f75005908800a3c153c0024,
  0x8002e30800337024f7d0004080098fc0899480aa2f58980028298758001e5aecac0056080bbb1000500802a080160f00356c802408017a505ff84807c0800d3d004c5c809c0800e8714045480840810bbf000384802008002cf01b0ec802a0802d610005a8802e08134bf0001a4803611eb90010808006cd2858408002080172701264c825208088d300117881c2080d925006b8c84aa08001d3017a408072082257300099480242a020c000a4bc900002a08009eb00adac8062198b78000403e22000428625240060083bfdb00005480360800d870259b080ae0805441002bec804208085f9000bd0800c277c980002080094902b47480600d16740040080a3e50015e4805c0810b8b0031fc800ac8bf3800140dc400001c08885850000d880602715d8005402fbe000960801e1300a32c80f645a9c8045c080013712321080f008f03fb000030804408020c50025d880420800653045f3480b80802c8703ca2c80a8,
  0x810217003c2080060a01cbb0000148064129abc00181bea24001e08000ad586da0804e0803ed704e3b48038081103b00010c80b4916f0c0048080003b0f73dc8012d456a8004808012bf1bb6d88082087477700003c802a0d383000c604068c006208000b508002b301a481003408020650144d880443446f0002e2fc4cc0036401c2801080800c5b902a788620080244100435880ca06ef040008080137b15c7b4803008279d100014c800a2d7f20006e02e82c001e08003d7007b288036080d24700025c801e1fd3200034080006504e4388012080642700044480063938b800060c6dec00c60800a21c4173081020802a8302b3a48078080023901f11c80023622b8000a08004ff005a548002387620001e08001fd01761480280805afd00039c80f009e90400c80252dc00820800425008220834e0b91cc02ba0800685003bf08028039900003e161aac0078,
  0xa3a607000008800a08003d70086ac803808013c33e9a448022080086902bda0802a08002957c545c801808002e702aec48014c69a4c004665b338002485c32005cc082ab0b00050881bc0800053032ef080040804d330057488002078814003a819f90000605c70c00020822a5300014080280801ab1009c9080020800493085dec800c0800cf102990c803a080177b0577e080066719c4002a023a00001e080017f08001fd0965650096080c2a7002d7880180863b8004e08014cb03162c80ce885b500036082214d000de4822e02ac3801b0086e95d0000b8802a07d32c000a083cf2f000060803c504018000608a08fd0000b48012730728000e39995c0046145a10000c0341b801a40803f0b0166b080f8983900002e0801b83000c84802407f5cc00546bd4bc00203217fc0294371f2c01920fe798000a06024c00300bf52c004a,
  0x803161036768803608100330036e480140245ec00960cc7580112135b7c04c80802ba30183b4802054cac4004208010f1193f7080460800b6f0205bc80120524a0002c0800cb30027088094080013d035ca08020237d60002a3f81f4004608001f7075900800e0bd514b00000480cc0800c911966cc8046080cae50006c080a208020630162cc81223a8e4800a8061a18005208000c72d849c80240812947000d5c800e0801ebb025660800406c438000e0844aef00003480c00802d4901b2d481d2080959b0080e882f6947ddc00fc08008212333cc807008009591a0b8c802a25ea800012a1eac4006e0cf980000660f86c002808117050001bc80ce102628002808007eb004b48808013b2d8001e0d82e40016022cb000c60a3986f00000c801a0800a81127750800a05cf34005051c1dc01927e2f98026a080a913002894800c868fe40012,
  0xce0dec00280ec3c40012080637f000330800206773c0124080013719515c801208000c1080028d0a08c100360958b7900000c800821bc44003c02995c00a6063c00000e08004c704bdf480124d74c0000c080236b002818807808037ab021d88808406fbf0000408005cb095b98800e08032cb02c99c80dc08004bd05d84c8354080033b019dc4844a0800c1100c4c8800c08002933a7e80808c1f2158003608033d306314c80040801727000b3480120800049080006d0b3011002008001c10720d08084080075731c268803c080062b02de30802408002e3005348801e0806cf5003fd4806694b64000667bee4c008a02ff200028029fd0002008b03f5000070804c5bb738000c080071f6e5da080060801c81000954802a3d7ac0001208009897852148050080958f003f7c81bc439a5c0150547424003403a9bc014008001010e3e0480120803457014f0880220801cf3000bdc805a084a1e3000060806c,
  0x17bcd4002408707a5000144800e1221500058080023b080e808188a8875006480800cf7006d6080040c2bf801d6110b2400280802a8b0055d4801408009e3022c6c80464a23f80024100860000e08270eb000a1c809408009350031448006081402f000330803c0e18b800200800acf003908801608007730bd57c80300998f4000e74af5000100249f0000e0b4ac400060e495800300c43a8005e080006b0227948044080767300139c80840d204c004e01df60008208002330ee3a4800c2dcc3c00301b338400300801f51060cb480780802905001044804a109340001c0800f4f006018804e0abf3d300000c80780ab5dc002a0ff16801080dcb78013e080195b00651c836816841c0076080470f003ba0818c0751f8019206df74002008095cf003c2c804c0322a4007208006a311cb08801a08662ff0001648048,
  0x86538f0000c08014080e2570028d880103f595800260849ab700005c809a0888001000048814c9bd760037e0671e4001608000c5080013d1d54e9001e080181d174e0480de080085d018b40808a0808909000654800c337f14002a19a7c0000e08026d501dcfc800a0806a6700039080380800139014da0802208051d301194c803c08008413421ec800603d93800303f34f800da0a088b9000014801e0f4ee8002a4107dc002e9471d800e6a5fb3c05ec0800dab0017f4802608131570008088070080128f003af88030a3b0a8004235e1c4000e0802063022ac880101c40880020080014b00dd18c0360816009000964803a080010703d2a880f60802149000954802008014a10ae524800a0802a130331f8800e024aac0010a47414000c08000bf2080a480a2080143300aa7080cc080007f36e44880c8a107c80016b16b4c000891d9fc0024400e7c00300830a2700092c8028,
  0x8001d303e45c806002b124000a080d2b30004b0806e09e624002acf1be0001e0b1874000601a528000c080006503520080162d750c002a134880017a0800e753a72ec826c2db624005810197c002a08005cb005130819208003fb20616c815c1386e4020a08370b10000c0802c17cc380010081814f000138803208001c10093c480c4080002b08001fd37f105004ac5f5b8006c065170009c757d98002a0801c8d0c9644801290d84000280800b93007bf0803240068400281ccd7c00020cd208008e1f883402360809c1100c410820a08003130640dc801c933aec006831e254002e040368001a080074f0030f480100f36240008047084001855fcc4002e0800053102af8801e080139f02abc4800c08030d7052bfc80c20800c8300a6308004083faa5000048800e2b10b40042026af800360805ffb000374808e,
  0x22eac40096040d48002808001393d5f48817c24db4000b273655400302f14d4007890558c007202b3080002080b1dd002654801008b8eef0000b48084413274002a68be48004208008cb0052bc805c2828ec00820b3d4800bc08021fb000eb0800a081693f000474801808008590e4a14807825565402d80c32caf000004807664e7e00090052c800024080015b0e9958806e0a963c0022080bc1d008e38800e0f3fbc00340813ba90032dc809e034e08004820000056a197880180807e35009638802e08008a50112ec80c8b0172400be0800455019410806208011f5000fd482d4080097100492c81460842680042080040900556c80060801e8f0575f8801211cd640040203fac00420800e6b00738082121f6ff4002e08009fd009f00802cb53ec8000ccc065000a208366a300007c81060801e010540c080080800679015d908066,
  0xea484005801eb4c00683f5a8c00100b6214002a08000ad280aa0800e0bd13400c68c2fb800a8d7f618010c08049e7006690805004ad7000520eb2e4007842b454003c0804c7f01cd7c80860801e710009c880100800dab0660a880180801bef00d668809008dc7801bc593a900246a2b00400063c8598023a413c64002c08014e7016acc800a65d528000e08005e701d1bc805a062ed8002408d1ac100002080ae080158f00f28480820801f750b3b808020080041b0f6f408018258590000a0aabec300000c806c0a1c84b00000c806e0801a6b006848812a040b3c0050080092b12d5f480487f384c021c081a8f7000194806c05567c010608016bd009d68810a043f340010080aac50059948036098bc800200800623153d58804e44f77c006a01b1680014080ba5300ad30803a081a569000174805c05566400a8,
  0x823f770007d0805808000b5080033d02e801007808001b1b2d670800e0283540012080013705b310805a058d2c00e4081996100014c82fac324e0008e686b14007e0817113000648800c0800125049890803c08402fd00007880320801feb0055dc80640818a7b000924802641b9c000fa0800dd500f684807a07820802f808000c5c5bcc8819808041bd0114d8801401b9d000240824f650004b8801e054b0c001e172a9000040237780038135fc80028029f8800244e69c00044080092300498880240e2d900018080178d0158c084c631d6ac000e080021d057d48801020e7e8008a06d7c400420ab1e0001e08001010103d4800e085db3f000068807c03e430002608050930005b4804096b19c0008080909500023c80ba411c40013ca987f801a0080009d080023301bff90090026308001e22c114008a081411100012880e408012d1029f90801e,
  0x80062f0166e080300800469022b008002080033b01e31c808808011fb0087e4804a0800e5901dca8800c080b107005bc0812a083602300071480da0801c4f01eb6885200803a4b00ba4880a208072cb0113f480300800b990059348008080008308000c735591d001848e1d400460491b8000e08040b100052c808e080079d0345308002137e04003a9d6ae8002004e838004e08016b50cc394800405e9bc00503167cc000a01aac0004e080cdbb00147c80560801cf9044a388004061410002404ce48000237265c005e4f5d380044db116000d2108e9c00fa08007510044b882d802ad2800a214dc44001608005150240d8800620cb8c0032084ea1900011880220f8eec004e080032984d0f8806605d30c003208014a1001178813c046b90005c080286700600882560d01c4020a084ee8000c081dd5b000660800e080438b032d7c800608002b3d81c588024,
  0x80033d149ea080120800cbb23abd4805a20cb18001608002d7080044900aaf500440830547000a7c848a080003b99ab00803603312c020a100000b2f5f80c0480800e1d1951b08020d87130002e08024a10074f4806208016bd0cb8d0802a08000fb0346ac8030080254b001cf4802808bd7c003e08000170ed67080a80557c000600800f0706bf00806a080325905076c818008000710a4094803808bfe2b000014800c1be7f40016080111501d9b8802602668c004e0801b370e84908084d7d0c8000c03f29000061d87240022080045501e2a080240306d8032408037f1007a7081b2080130700c94c80b4027ab4003408000c708002a508d235026c01becc003640d3a80022d2da7c000e08004450a1528801008008711102f880740800be10031d08012080185505750c803003c58c005a0ef498007008029830094c8801e4709ac001e0347a0000208024bb00138481c801ca0c0016,
  0xb119080062183514012407be94001e080021db3925080d208000e502bc8c804a080d15d000538801e082c8e700092c84f0990204001426aacc001e080e8e50002188024a818b000280807207001bc08024026b38002c091dea70000208030580040004c08023530164e88006080056501ebac80240802d07000ce48018a33b0c0044080028300fe0c8082b9af180048c754f8002408017e1021840804409ca7bf000008802e0302c4003c08006fd06378c806c6b22fc0020080195b01051c80fa0807e2b004f08801808008db166fc880480802405033e2881fe01d84403aa08008a508d9f8807839f3680010085df530001088062165c2c000a080004f062220803022fb000186085b46500003c80360801b230c79f8805a0801a23017ae48008020b24002e076f080002548bfc00220802cb300072080f608001010418d4800845c934002a0802773004c908018,
  0x80018d00d8548036086f689000030801408001f703c3f88004080033b0257a0808607f0f4003a08003fd0187e0801212f9fc001808002a5039edc80b63553a000f627aa7403e8089def100003c800217eca0004813523000360805f110005d480220b6a600026500d34000a1a478000201975c000160806e9f0006e480300801079008ed48006747828003c0846b17000210803208003a107ec14801008001c11c3344805a08005f3036f788018080a98700049882360802e93054c148028100002b3fe484801a0800d55008b8880520802363107c04832a080351d002be0801a6eae8400f608002e3080048100a0c1004e065b54032a16e6b0006c5f0258001c161f40000c08e1b6b00007880260800ddb3f3c7c8004100001308000711e0f6d0008080d4dd0009ec8028080067f00fa148018146d6c0024080163302b5fc801808321b500009c80062f6340002625521400048b80b4008a,
  0x801ae3000d38815048a4e800060801345000f5480060aa190000e1c0f1c004e08000d301c76880240804253009c70800c08000df080028101001900360cefb4000aaa0e08004e1d86bc003819aaf40018080020900784480c00802f05031a0c800466e3ac0024083e2eb000174802408002e7d2b694801e42b9b80030080baaf008808808408fca003780817a1d001530809c08156f5000a6880240800053270330803e0801421000cf4800c08027530005fc809008007eb7e1394804c080188f14838c837a34399000044dbcf800b6080247d002594800a08008690037c8803e0803857001a148016080045d00a2c080560800dab04e1c480b81967dc0006080039700bec8805c12e92000060c3784003c028e6400363c3010000c4ea948000402ddb00066dc0974001eb5d35800140800eb1002120805a02acc402800800ffb17003482489b0ca40010,
  0x8001e70130c480cc080345702c51c806aafa7a800624c139c000c172a8c005e08003370b2800807e03e09403740406fc000a01a988024e0ff11c0042080163d00552880780309f8001608009c720c964805c1f53bc00063d0dd8003609052c00240b336c0028080033d0800773007ddd000808158b1000544808408038c5003bec800408005d10736448054080146b2b458c803c02cbec002008005a72b9b5c800a08000df02dff0808404e948004408001c10e70e0807c08004cd0751c8805408017f3001d40801408e6180186027194020438969c0006141bf8003c0800dfd003e808048080871700269080de24cb6c0064080059900876c80120802665006a0880665483ac00125c7318000208013190ad99c802208004eb0ba510800c080007108001e7126769002a08058f9000354804e9554e800501c860801720804a8900c864855424481c003a,
  0x41a51000600ef73002cc0803109009578801008011470f72d880020800d55061dfc803008f898d000014806407abd4006c0800b6507e534800e061138001e8cc264001c08002cf014c948002722e400010080035fb245e0802a08007ed0c824480b408010af03258c8036080008301cb7881dc080003d1778c0807808029ab00163080040809e510071b88012080010f09936c80e6080078d00b3088030669ce8002802bcc80096080006d50b2fc804a080010f0800167014729001c083af000240831645000108802408046b1000f60801208177950005f480780805c6f000b1c80e6093ec000940800ed1008868801e08002e3014514800e0802363023240805408017cb0525e880600b18d8013c0800cb50081608374080173308d0c88022287b14014091adbc00540c48d4000a08002770950b8805a847bcc00f0080047f00fbac810a0800bfb0031708010080148d004410801a08009fd076174802a082fe0f0001888012,
  0x800c5b04a4ac81a4106bac019801c06c03722a311800120800c6d02b1e48162164ba0002e05e4040096080003d08001c17b490900200800aa9026cc88028080283d003f48801808073ab0055088090d097e800188e3c38000c3ff690004202ba34003e08001cf00895082822736bc00101fd75400364179600006041fdc001e40fa8800027994cc001c0801cf3001374800c0803127000d4480260a8ea80036c3a9e4001c082142d00057c806e01d828004c562da000180804d59031b308048080681701faa0803c10daa800380800ceb0179a88046080aced000924802a08ac8c10000188048cb548800060d9f44031835af9c00200802fdd001724825e0800025080003b2eeb91000c25ebc800120800251011d14805808000e5080017b2c7a15000e0a7428900000880240806d9900134080180b8ff000340818199000138804e08000c5080010d19d7fd001e,
  0xeaee40022080de0b004fc8802a04a1cc000e0803551004a7880043ec370002a08022db000a44804208001fd6f96188068080356f009c9880cc081fb65001690800a080944b000b34812208092c5009848801008638450000a8806008008cb059f88804808000b38978b88014080033d1b518080280300f0001e08008531fd07c802a0801a03001e60804a46467400720800b29002cc8801e1e1844007608009e31c11008020080319102b1c081720800943007f8c81b6023eb004320818aa30001d4803808006c5017da4803c04b62c0052080501b000480803e17e8c40012b3956000120b85ec001c0820b5d00126c802a08013433a557080441f47880036080b567002b6c801c0800dcd001f2c8108084f59b00009c8030464e7400bc6c300400be458b20000c080120d001ff880aa0c3c34000c8dd76c001e08002393fe060803a08000df021384800c55476c000e238a68002a,
  0x84c51900017481c408016ed00224c856e08005b326cc58801803a938002c09f46000245335e8006a58b72c00bca9a134000613514000060808db501363c801c080015d08008dd00b2a5000e08008050801e0800c08631800400911ce50000188006080753d001794804249063802700800f4f017658800e08037a901a3a480040801aad01c0bc80069f1a88003c08002f905cbb0804a03b104007e020960001008005c900f480810405c4e8027c0801ae303bd8080ee080a3c70001bc80b40801f1b055d64802a18000056ce65880a40a2a60012a02319c0110080621700235c804e2dd150001c08007d3002148800e08243a300019c8018064de4005e0802519056cd0800c0802ea3003288804416d510007659ee6c00360e9bc800800217880142080333500165c802608004430091e8802a04433c003008014d502486c809408009a302a8dc832c081e3d7000b0c82f4,
  0x246240018080310900840c801e6026a00038080ef950021b0801008053f5009c90800c08000bf05c928809635a36c00568a0da0002a3233cc010208051a102117880060496ac002214f418003c1e68400014080020b00e06880162f3fdc005a08044f90441d880b40800c6141cc1081b21f3e4c00423fd1a800180800b6f00e7e8801023d2280018080139f00dfc880aa0984ec06660fc908006abf37e400020800565004510804650de94002a35e23000148f51f80010207fa80020080315d00273880220800b1505c9dc803210cc60000408004cd0aa41880021eeeac005e080062f01039880300828b7d0001c8800808001cd03ae58804613df1c012605d87000e601e134009c080decd002fbc80545a38fc002809c9fc0030080040f12d2e4801e086acf90000d88038080375d0086688036080055d08966c8088,
  0x8011a11634e0802e0801fa5000f24800e08149cf001ef88010080f5350003a880064cccd4001e08261fd000fc0805a0c9864004e08023f9011cd080424aa5f40048082a8e7000654808611cbd0006008023b10ceef08018080003b168fe0801c08009fd0fc348808a080016f01557c8012080118d003810801a08001f34a2ffc804c06bb5c02fc0800565002974849c226e3c005459f904001408024df00196c80469d59a800546d04100030020df0000e14e00400cc0805da90075c480180a523c0046082b4e700006080260950a2b000014801e080654b00ba6880780800199028a7880042508600072082ddc3000aec801808010fd3bf4b4807e080009503eeb080a409491800ba16d2b4008203a710003208019a9000a7c8010080076d10589480300800f671de5548134890b8404e404b954006608094e700117080380800f53413480802808007091367d0801e0800371a4ef5c8054,
  0xa0f9ec017c1d158c005208001af01c6088146a940b40052080aefd0007088194080092367591080240810d89003ea8809006bc68001208000ad01828c8016080738500baa8804a36ebf4008208008cb289440807808001f3499e3081145debc8033008056390016f882dc0803745000f308026798614008a3360500006449dac00c402ad8c0008080208901891c804808016e50333c480900800dbd0101fc802885a4b4000e0806c5f000430803650060c0058051e64007a086e45f0000e0802808000f101683080da080dd87006c34805803372c00200801247007364803c0332d4007605dd98002c190ed000d00b0a9002420800a8b002584823a181df801c2080704f0016fc802401e644006c0845b8100010c802e23f8c8003610257c00300801e25003084805a080136d0042188054080010700dcb0808a0800be15f9bd480e605c2f00078,
  0x46c8c80096081348d000cbc8120081ba190000c4817208023bf01c0c88018088b2d70001388038080199709d0d880ea08b87c001e054428002a087f16500001c801208000f10b6a20805a080063d02b3fc803c02cfcc004803d24c05640be32ff0000048004080004708002410d5ead00060800d2b006f48801245f1d40012754e000020257bc0000c5b1908001026e1e8005a08009eb003804805c0802b4f000c34806008013d9019cf480e89c6bac00180468b400e04d9d04001608001fd06135080263095a40034080024b00d50c81260801723000f9082540805197010e28801c08000a708000bf0185d1007e9ff5040026108ce8003a020db4002a080108701de80806643e33c02ee079cc8004e14a78c006e3c1de0004e01ac0c000a08000e305d390802008007e10571d0803a08222550006cc8002087ccc9000038801243617400180800cfb01118c8010,
  0x9a5b40024080a2a9002d3c807a0809e8700077080640800a211447c88318a2763802b8490f98007a01f00c007e08002a118e678800c326a400018092df370000108040080321d0005d08110084d1b500037080160808a6d002cdc8056080c437002a88803408003ad2edd308126080ba7900069c801a0800269b1c2908082080163d01011c80020ab278004c08006b9007b30801a080e58b00068c80240806e2900193c808a22a080003c1171b800c0080906d0003e880340809cfd001320800247fb6400c674929000660803eff0003c480dc030ce40090056dcc03fc034d3402f4033ad40078080201d00932481c86fedfc000c08068690003e4800805e63c0004080236b0036b48008034424002a0cbfd8004c080003bd3a9a08002080d2b30002fc801e024be000060802db500218c80540801d750039c48006bf6e6000720823ffb00073c800a0800ad92b37888008,
  0x81ebe1000194800a08001af0098b8801808038cf00bfe8802c08001cf008b00804608031210028bc805602b2e8007e0a9fcc00581ac7cc00500804d8d02fedc80c008b35f300002c85641fc0f401200838c3300034c80fc08042e300fc3480400800b9b458964802a08004bd0063d8800804bfe8003c0f9820003c0801de10414f880d20e771c002208002c5006b4080126dd2ec005a08c8b970000788026209c2c00104f70dc000608013490a34d08138080cca7006a80805ac4cd1c00202bd56c00d008001a508005a7010c8d029a08034c900169883c61ec84c001a39816800180262a8001813f37800780218f8009c080c941000950803c5088e8002852354801ca0800ec308e2f4802e08003d1027d3880020803c35001414802801f46400680801625001684800a0800b517e3a808072080007f033264800c763194002c05bbdc007e08019ab0034d08022,
  0x8071f500fec480080800e3b01d33c806a08244bd00013881340800377036c20838e0378b4016a0255b0001004173000500800a39081dd0801e08018c10a9cf4803408305fb000054800c04a73c00440880bbb0000a480340802e0d00186c8036091d580104083d7b900053080408fc25000c808000ad08005c902dc410024100588001eb61ae402701515c4000608088510001d08022303e340002868a6800360810f4002a0c9c980004080b657000240801e03cbc400080801e2507eca4803a080001d0800029aad48101c20ca7c4001ecb1240004e09e01c04c408004d50189dc811eb6fbe0000608111790005dc8020bf7a240178080022d007d04804a12d37000be0d5e4c003848dccc00ba7061f000283fbfa0003886ba50001e178ff40012080502900ecf080040804459023838809c08029a1015b10800221dd9c0018,
  0x8004cd02bfd48098cf718400520807a1b00d06880fe0800443015a4c80160802a7301a22080961764fc00c808884cf000154801c55fd64000e080065302bdf08088045a8000aa02d25c004003543c0048080064100429c839e0801727000e60828c093aae50000188006443ea40002080bb610005c8802808008410125e8800208110e10000d4802808005810bdcfc807e3ca1880020080010f013bc880de080b807002714808807943400381356a40090585e540232080158f014f28803e0aab4c008408002810587d480241243b4002a08005ab03ae68803a04b924000e2f39a800100818b9f000d98805408005090044a0803808009eb9d5490805e0800a21041b5c80360807393000228802c0800fad1d0d708030080062b027fb08052076464012e08267e50001f080300a1a7000ac1ace3800420801b0500855c802a080005908001eb0abb410222080349d0009e48032080564b006f388016,
  0x109dec004208000c707ba408012446b6c00ac08019cf08c27481a0118fdc0036089ba9d00006880640803bc30003f08162087718b00008484be081087d000850801c49a958002a08067370002f4802001dc74000a162750004208006c5087654802c08017f3000a34803601a3f80022441fcc001a11afb00034080d211001158801403016000340801da512b928804e263acc0050080299b00961480b4080014b0103c4801e08001990183f8801802dbf80082080044301706480120726c002000801c811c39c081ea1f3f5c02ea0802ec302d5c88144027c10011e0790a4002a080b5df004800800608026dd0008c4800e08007270066b880a84e3158006408000950800241052441001414e768014aa916a4002203e7c0008c0802027000d888012080048b12d9548016031db800120803f6500e60480e4338a24007a080092bd396a880101fae0800de,
  0x4afc14000c5785f4003c091efc900002c8010080364f000dd48032080008905fed88028025a5800e041b988028008990e500001882de08003df0132c48252094f780192082ff4d0002848010b5494c002024b8fc002803b06400420800e95000fc080020866a93000064800a7a9658000c0800859003c90800801d600007808005f313fd30801c0803445026a78803205fd1400405cab1c005a0802225003e4080060801567000abc800e8e725800a6081ab5500186c80f205fe88007c0808843002010805614a35c003a08ca9002840800083080017b09d9d9038208646f300003c8032082b2950000a080c608b2e9100001c80040bd6cc0048081415500023480380edddc00160802975034aa080840801ec7004758804408031ff00f170800a0ba6fc000c0801085004c44804e0801b250013c880380800e090301488024080006d080011934211100723219f4008208004079a6c688032,
  0x53a060007a0ea8e40078080006708000a706dfc5005809501c00568d9b600012080a44d0044b480240805b0f00592c815008011fb13288c836c080029504a024800a0800107312798806c21f510003c08000c50161b8800e1208d4017202fd48007a048a0c006a08000c7020c10804a060224004c0800d2d006b94805abcddb0003204270c0012087b7010000f880720418f401421ce60001280802fe7001c70801208012410017b4805a08b68d3000058801e233b8400484625bc003a03ee38000c08003d703138080180c3ab000d25315ac025e0802b550048308278496a00002e7bd3bc00200804fb7007e2c80660806b5f0003b8808e080236301cddc8216163fb0012c4068d80014080410000a080026b005fac803e08005571f8ec08016a9f8b4001a092ff4100002080420804b7702b4ec80460821455000450808a080006708000d309e4850050,
  0x24c54001a08001c1489f4080300805b670005e080400800251080035b02fe21012c01da4800140800d0108a3a0801652724400140826ff900005c811e080004f0a0d70804a0800af300f56c803c0805fe3018d4c80900bd4b400640828d1d0003cc802c1adf1401de0faed8012e028a7401480803001011f948012bb89a8003c0801a2d005940802c082ce15000248802e0a05840014165e24049c08004ff00720c81b00800035112b3c8018043fa40038080008b19256c801e02d5f000120805f3500202c8010080a64b003474801a023ca8001203ebe4004203be30000a983304005408eee4001a0800dc9003920806c0800b151347e8802e72f0e40056080030115df008024080051502a328807808062ff00057880040ce4c0026a0a9a5e300000c80140803d43000784804c08336650007148086080724300b660803a08001cf16ec8480a8080b50d00059480020b5838001c,
  0xc66368001c41cdf0000e401e3c00100ba324000e084a5b1000178809611efb40010080001d4ebb14804808001b10843fc809e08161a10026c0800a08029ab000a14801e080007102bc50804808019ab00cba080084de3100028073c80005ac4abbc0030080064d01eeac801e03d6b0002c08001c108002f90232d9000c0800ae5038140845a242ae4001408001bb0800a3d0082950010023bec009e08009490042088024081c267000a40801e080259f006b84819c112bb400321ea7a80054819a40000608005bf0173a4810606dff800ce50cbe4009c08006bb00595c8090081224006a0800259181c20805608004fdcc51dc805e08004e100bd7880140ef8900058588120000c03a6f8001808018a70026b880a4030e50007008016ed0025b081260ed57c002035c104012a080527300ae3082160800757736efc83080804bbb00700c8004173f94000c,
  0x253ec00cc08043ed0527dc8006083bae900024080320829a71000184806a083a62b0000a8801a14aab4000c4af37400161ea65000240801ca30d6e48803e06d084000a080acf7002568802a08003adaa32bc807208011c3007680877a440d9c002008001fd00c8e4805e0800cf1003450802c0800b7b79ac78805808094690043f8803208008e9400c7c80cc032c5c01009fd83c0066080002f080014b06fe41001e08003050a41e480080350d4008201df10002c0801ba70041f88010081034f0036d8801e05489400260800e2f4bc4f0800c080082372d0588030080085f13de58800608001b7080025f00b7f5001c025854002008008210d0c4c80180283f400a2037f0001200800493016340836077cc00012c08293630000b88010027f7800420781d4003808030fb06bb348036080036d02db9880280800f5b0012188006030bc4007a08964990000588024be0130004c05e84803c8,
  0x8057e5025ac4806e2bdbe8016202167c00048b434c002a082b17d0008288014046a300010080083f2287b080140237f8002260117c004e491838009219532c002208004070077a0805a083727f0001148002082407f00008880040800d3d01c860800c080003d09eef880c00801c4b0081a8803808317750000f8808e0801163003e94803008150c1000204803604c11001045b8778001008002e700c5b8811008039cd009a8880a05dbda800d2080010f098ea4807808004d5003da483f20304d00288080fb3f000a608064056898000608000c705e89c801e0a2cf00044080753b0121e880060800eef08369c809008005a7145e04800a0800a632de958807408096a10023e0801e01b82c004008153910004bc80801b6f5c002a080232f011b9080120506540036766280003008002ef06b9608034090c07b000018801e5f0f94001e083ac5d0000c0804208066610097a4806c,
  0x82f809000394802808042e30445a4807e08101bf0001f880900800a8b011478835c080ee67000bc0811408012d10a694880182e8d7800a80245180036080018508001c10304f500220baa3800060953733000024803c02a114004e0cdd88001208001192526b4800ecd8cf8001e080017f066e0c80180800293080049d00947d017e08015250295e0811c08322b5000298813c08003dfd47c90800c082f71300037880203ddde8005e08015370408cc804a3d77b8001e026114003040bc9402b00801d7b0022a4812c06627c0150042834004404c9040042069248001608002e70564b4806201eff800420801835001a6c801c08022f7004e54804804818c001808002f50800581007dad00680801381005eb4801c08012730fcb348012386e50004808003a900f5a080200b6020002a083d07500019480e204f99800260801499072afc828e0809e6f003fa080c6080098fc85ba4834202d3d000be,
  0x9c8d8000a0806cc7000dd480020804e0b00be70807e080570b0006d4805a178c40002e0804bf700098480622b3a2000a80806da5001810822806c580020e080015b01fcec80a407e64c001030e8d4001a41ab08000a06f42c0062b34cd0006a0800f5b01c71c8048058ee4036009d34d300000c802c50dca400c0182b94001c7925dc000e3655a0004e08d4b40070080035900978c803009791400542e2594006802544400f60403a00316080be8d004314817c0afd6c0040080259301232480020800f4313b11880180785d8001e0697ac003a080bd4f007818800249a6cc00be4d7168004a08001919170748072080089b0084e0801605a0e4007e0604c8002601cbdc003408faddb00003c80c8080648d00152c8274080189d002bec80a201dda800480802911004638808c080a0db0010a0801e,
  0x1bdef4000c080006d08000bfa65be500460a4ad80030165618003c0800059032ee080380738d000402f613000021a6954006c029e9c01da08001c9008ce0808e09c61a700000c82c00541cc027a080509f019e3081702898d000c0a80470004801b6e000220a9c0bd00000c80722c9208003e0803599001214806a08005fb0045d8800eba8bcc00360f2fe0000a0806aa300059480060802273001200803843f0300028982740000809247000160803d330012fc8014081b9fb00033480400296dc015c1da00c003208a14000a249b52c008a4a691800101177c8032a0466bc003e080010f08001df012c2900300802029002818801807a70800ac04143000860de3a40154080008908006a301aed50098273bd4028c10389c00da08016c3026020800a10f194005a1e2c8800a2551ae40026,
  0x800647053a00801226fd54012e080004708000adde0e8102aa08019a300ebec803808018ad0cb32c8046546a50000c0804645000b888030049db800a408019cf0512f080a001e63000e408004fd02ad9880d2523854000604e3a8001a080028100e7c48054bbd824002e3aba8000b09a7360001608ade61000024800808007730027ec8138081352b000574817a0811bd5000c8081f207c0cc02440806b5f016524800cb8ead40012081e977000198800e0805ad300c61c801c080058f0183e480122195a0005007e3400202080049d399bdc82120813b6b0001888060080069d00a018801608816df00003c800e080004f2626f0802825e240001a08024df0023b4800414ca9c00060803533038fb880bcd0738000886e1750001a688bac023e4c4c40026a0806641017c4c802010d41c00100f22ec005408008150292bc808a08296d10004508002080065300446c8018,
  0x21e5403760442f80032033ea4001802edfc00121992e00094439f98001402ad3001360809f6d00341480420cae60009e0801b230149a4801626578800800801855018e68802810e2b8001a08042050008148040086a6b500011480260337e8001e0801ba7002f44804606e8200086020f9c003a08027550017a0803c02fd1800b009c8ceb00000882f80800cf70998e8800c080026b027600803c33da88001408022390c95e0800a10055400362ab82000aa2f689c026246b7f8004a081f6400ea35e5e00198080467900587080c008011c33758b080de0800335134f8c8010080010f45dd64802c08008bf337a4480a8411304000c080217d0537a48004207d5c002a08000e559f628805434545000e00d87100052748ac4006c0800503002fdc80660599e8000e080bc03006b14801815073c005e,
  0x800e7500a86c8048081d03b00011480080851f7100013480840338d4009a080006b080008b033c1900b60223e40028084ae0f0000b48026271d8000060827fbb0004cc80222f16300072080144d000f6c8044081babd00049c802a08250a500011080c408c71b7000018825401dd400022080363701fe248006080386f009f3080b002dd700012c233d400040f048c00509f2e6c00280876e65000054809c1833e40056080058134c2d08024080009708000e50468e90046080177b00adac803c08002830690b4822acc2b100394dd9118006e12082c001e080733d0010908004080069d013ea8803018bda80074081bd2b0015a08028cfa59000420b7b7c005098255c0028080014b080042d00d56d00420807967001068802602cecc002204af580026082528b00116c80640800fa1233dcc800205cf90004201a02400604060e4004e0895ea300011080420ea50c0324,
  0xf8df800300801e950d60b880a0d0cff8000602964c007e0801c4f020b80800e08029a1000e44803408047a500164480bc08083ed007504802a2869f000ae081c8df00095c80b26eacf003080800b2300b7e080284d7030005403c3a80062069f140072080055100a04080180e075000c0091c30001c0800935751518817408007cdd042b080540443e80114079c2001080800329704670815010000114cfb30806605cafc007a08001a311027080280802d89004e60801e1221fc00260829965000c6880120801051014f3c80120973900046081bd1b00167480560802be70b5768804e10d854003c085349500014c800608010b1116708837c08001eb07cec0805434750800500814651000148800a8567ac00380323d4002201c3500026a9984c000c86a16c005401fb8c01801b299c01cc0800d1f001cbc8272080244d0018088022,
  0x108d140012078e10000c0d7418004277bd04002001fedc00040800d0110850480740805147000b5480b811da440024085acd700003c80da041b880192080229f004a7482880807d8d0012ec8052066120000c080095f3851e880243f2700000c080c4bb00043880124880f40078237b7c0084058fd40026080249b0bdf8081383a1c900096080366100a604814e096a68002c080b20100737080161c3194006608001a5357df88006081a7590002ac8038083c4870003a4800408628c0006080bac10001388024433e60003e0c2da030000048010076d640036117a680098724ca8007c10a37000d2080024b08002ef008fdd00860800e8710c2408024a149b8002e72cf9c00380e6974007c080008b080010125341d00da0802629008c8080b210000950d14fc8014080c313001e8c80fa1db50002fab2308c00de01bf900014,
  0x8023c90174b480ae10fd70003608032cb0073ec80060804a0f001ff88018028c3800482532d8007e20e55400023bfa680024193db0006a080099b0d2d2c81b8057284000608137c90024e0801c080194909b508810a0800985010994802e2396280098080556f0009b8818408000251be400853408022a3002d18801e080019901f494801a42d83800521f30ec001e08002d70055c8803206b6fc0018a6abdc004008017f3015ad48020082cc05000104804e0a0b28002e08052e5004914801e32e5c0000801d530000c01ca18000621a8f4001e0803551002e90801c080c29f00253880c284d25c018c080406d00218c8226080002908000d30f1c510038081bb83001e408040080016100dbc080e60824cd700010c802466ea8c037850d9d400482ec4740006832ca000400893295000060804ea9f974000c8a8e740008080f80b0043848064,
  0x846a45000424804e7abca80004daa5d0000c0801f0d0e75e880682b90b800dc08000f129c2b0809608861400a20800251016800804e084ea0300005480680801279000cf480a20ece10007ca79e08007208019ed1b809480980801ddb005e94818a79a85000e0080d04b0022908370738f90004e08000e3017ebc801208074b7017790807a080015108002a502a2ed0082078078002c0802b6902ca8081e008008cb001ac0803608027af0087bc80820878011000030808608134290002a4801208004eb00d1608040070860004208004490317f4800c0828bd700006c801a05675000780800871004160802a0805da300b5f4813e0801ae3000ef08124080205f00f7f880320804ccd00150480160c6498001408001fd8a23f080100321f0001454eeb8002a1adb14037208005fb23f27080a0024390001a245ee4000a0800eb1002598803208c1340004082eee50001bc80061a30700042,
  0xd6e6700006135a84000a0819661000cf0800208531cd00008c801808029ab016d5c80120802ccb00081880060800097080016f07217d002a08001b7013fd8802261589401289570a4003608101ff003f68803c665ea001200823417000560800a080287504f11c8060080240b0150b4800208003f500624880d21a4064000428f9bc0018080085305b974803e08c05001a89851a0003221d1d40402995e5800521fe86402fa08015c500102080440e952800100f7428000e08050b700e4dc80700516b4004e1678e00024322608005c080009d24e5a0800a08008e105337c80c0081b20500045c802428fc74002a08039a70647d0800208174eb0001e4802e0800ed5054f90800c1037b8000808000ad08004fd016109008408003973b7c20810607ead40080671c2c00160801669008b688050080062f005c388024080064d334880802a0306ec0018b7ef0c0024,
  0xab54400524b1758003008000c501ae088152080507100222481b02d369401b001a1dc009c080392500062c8078087a97500017c8046d425600008080a4ad0050b08004023d180038080128f002c4880d808011a102d35880420800a9f036cf48082080013700c8a080a808014e70204f0806093e5b0003c08020ff0495d880181e5e98005a0263dc00de02abe8024608110b100518480060821b9b00012080064eef4c00300cd20c00120804045000e1084fe08016af02445c802404a97c00140eb31c008208000f108000fb4bbee100500800fb3012b00801e3bbccc008a,
]

theorem S0 : RSFrame.seg 52999630000000 52999630997282 0x410400000110500114001155100000455451454410555504451051550455051455554051544454410044510450411454010510015550011011411550545411510540555055514511451455510415554554545450055555545451415515044515514511044510150415415411550115145411455554550504515450155550454515551555454505555145544510455055414154551554455454454514551400454151514554154555515554551515515054555555515554551554555504515514555555515514155555414555415554514555555555554555555454555555554555555555555555555514555514555555555555515555555515515555555555555555554555554555555555555555555515551555515555555555555555555555555555555555554555555555554555555555555555555555555555555555555554555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999629991808 0x0 D0 7579 = true := by decide +kernel

theorem F : RSFrame.finOK 52999630000000 52999631000000 52999630997282 0x410400000110500114001155100000455451454410555504451051550455051455554051544454410044510450411454010510015550011011411550545411510540555055514511451455510415554554545450055555545451415515044515514511044510150415415411550115145411455554550504515450155550454515551555454505555145544510455055414154551554455454454514551400454151514554154555515554551515515054555555515554551554555504515514555555515514155555414555415554514555555555554555555454555555554555555555555555555514555514555555555555515555555515515555555555555555554555554555555555555555555515551555515555555555555555555555555555555555554555555555554555555555555555555555555555555555555554555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999630 * 1000000 ≤ n → n < 52999631 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999630000000 52999629991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999630 <= b) (hhi : b < 52999631) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999630 52999631 RSData.cov b hb hlo hhi
