-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999848
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:07:26.887581+00:00
-- url     : https://prove2.me/submissions/dc810452-e25e-472d-b63c-0eaff922b7fc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999848. Every even n in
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
  0x80028108008cb005935000608173ed001590800c080489700d6f8801409bfb000a20804f25001c4c809a08009e3144ca8800e0397ac003c0800257015604804c0805ced00168c80c2166c18005a71978c017a08050fb0006e080040803e570506e8803047a138002a02b11c00d80c91bc00540808861000414804480ea3c05320acce0002480887800547088d0000c08175db001128804e08092b900d1dc8014082bc210003c480281f97f400b60800083080010d0260c900300800469009658800a08285f70001d4801e068dd800080898723000028806604055c001c080ea4d0040ec803c08000975308a4800830fb140048ab746c003c0808321003e448022080141b001140806008039a1000f00804a2f5c54001cc6810c00301f43ac005002993c0046039fa8000c3733b000060804b850018cc807a084da370000508036196fdc007608cc2fb0000189620,
  0x8031730962c48014080f20f0000ec804208017b30d1890801e3ad32c00d6080124143b1c8810e080016708001b702850d034ed545f000720800a8b00809480260800b2301dce0802a855d4c001208040eb002a588028080008308000bf01c6390036080578900636c806e0800b93002390801e071474001808057d300efcc804208004450823a080b40880e6f00005883ac8be1e00180080077902862080240800757004c98801a16315400b208000890945008014c55d680016080022d0800301010eb5004a08037f700e908804c0800053080095f035e81001e080017f0c62648020080333500403c80420a828000704bc120008c080fad900066881600283c8008c081f6970011f0801c0323e8001408005f3107b10805e04f2fc002c080127d001534802a0802681000a28813e0805585008404820464bbb4018c2d1b94000a0800e7d0318a8806e3943c4000a08004439b4948803c398550008601db6c00100803d9d002d3c8054,
  0x800b7b00c8ac806c0292d4044011b9b4000c08008e100355c8034080017508001d308efd5003c0a2fc9100000c804e5d7140002608004fd023914800602adb800300b3fb7500000880100803d2d00dd28803e6449d4003c3d0b1c000408009430bb80c8072792e2800180a1778001402623000a253204c004608311bf000060804e2f0de4004eae88c800b408000fb08002a1025441003006ae6000240801d7500c8588006537a1400320298880160501348001208005e700846c807a0800c2f00d970807e080201b00293c8132070510040c2bb49800860854b53000044804cc3738c00780840fa90000b4800c66f66c0006081d813000ea08006080edc50005f480120806b0f0082b0803e01ed4c010208ede89000010801e04e0ec01780312e400981477c4004e0800fa70027088034080092b4b0ff0819e03b15400d208051790042f0808a,
  0x80fe09001c5880540805cf90128508030080e6e9001310801202b5dc00ac08000b301755c8032250d5001de47a38400145d781c000408002f50b2824801289bb6000bc60c7e8001e08ad88700001c80180802fe70019cc80a0d6a5a4001a080051b0164c88052080151f0e7e64808401b32400260443900030080069d15d9f081740801a210bf10881a80801d7d01c2a8807e080006709ba3c802a0800b9300e058801a0e911c00cc1d274402440803b7b010cec80260803419081178801c0804025038610803808001b71a452080124802440048137adc001c0800371308dfc80423cd2300092097a9bb00002c805a0802d89000a18814a1d327c001228f4e0001c0800a9904de6880480801ae30c6bb88006160fec000208001257ac03880660e49f4005808000e908006d90211ed02480807e61001cb48180080b14100b7ec8052080003b08000672d7d290072093894d00000c80420c021000a2,
  0x80017f178194803608021b50016208008080017b01e790806a03678c001402255c0028074b14000e043dd8003004eef8008e089af390000cc806e0a0df950000108096583cc400282f5734000208000fb14ce1085bc0802c090286f880bc08005d52238a080187e2ad0009a80931c0002081f3800040800a750029708008083a7a700016080120800133010d24800a081d9e9000e8880120b628c007e8d06d8008064da88001c08056d50002d0807a2d3664010e080040fb6dd00802ac30e3c0064080302300179480120f3e4001460815bdb000364802808001330800151239c95006827c56c00600686d400be4eaa8800a21073f4034a08000a3178c0082aa0823fdb000084801e0801a17006c90804e08032b300144c801205073000aa080041b003fac8046081e5890000f0803602193c003808013f300123480160a9a58000220ed2c0036,
  0x8027b9060ca0841203666c0060080028d4c58c480800338a400040ba0b4001a0856c33000200806408028d50018a8834e080e8a500050480300a45d400480800b89008334801a0802a8304aa38804808225d9000fb8805804b07800ea02a8ac006e08018670265a8801c5d4590012c01ec18002008046270051288018033d2800060297ec003608000c5018950800c477d1800541a34d00036caa564003404dc4c001408002810370dc801c080623b00060c800203f1880022080d211000a44801404174c01b47e804c03f0179bbc004a020810000c080240b00152880188e290800840805df100988080480368b0006c1ad8a80054045610000a7163f40008080a3e500043c80780515e400060231b000545782780024c0e12000ae01de3c001217b2e0000404beb80006,
  0x8433f700005080a20800fa3005d7c81fc080373f0439a480200d9e1c000a033c6000501c9cc0004e08016e10e0bb4805a0814f3900037084f69eecec002008008ad001cf480160802f410148c8806c080045d00534080020800d2b0375ec801c26f244003c564624003c0c441c003e026eb80040095be2b00001880183cbad8003c08025b1000cf0801209bc94000208034c9002f48803a080016f0742d4800e08010bb4e65a8810c080500300ac2082d80800059175b10801c082a79d000af8804808004c13c35e8807a080042d03878c80880800a97061c1480c80802ae3008e4c80100800b2d13746c808c0575cc046e555d000052387e1c00180e5dc4004e08052810375308042023bec00140ab6740006081fd270006388028022968000e080bedb000d4c805a0803b45004eb8801013fae8003218f2b4002e169608001e08c3a3300003c800e3c96800030,
  0x8000f1034160800401ecd800720491dc00b4081f1410000fc819a080058f00443880d8080183b004cd881740800acf1f8ec08028024f900036080c23f000e1c80e441121c009803e2b40096079960003a08023c502fb8c809e0801ae30985308018080c149005b00803a21576c0074080722f00485c80780804d410022ac800a08014b1040aa083180800b6f036e70808a0f83640066b51490001808003a1007ce081080804ed7003db08474792fd800680d1dc8000c0800e1d033e808054028cd80006080016108003a900a33d0010080177700a014806283e6880016707844003e0803ae100c74080240805d6d014b4880528d480c003e0802add00a4788052080007f07e8dc806208014bd149bd08012080307d06c82c8036080cea70002208018060f70009a85d6f400c804fd0c001c5891ac0044098bc4002e2ce7100080080044f5a3eb0801c1524a80014,
  0x805c770020b48064080224b0582fc80086cef6c005401d054004c080103916e50480c0052d0400800857ff700008c8684081a9450005a48124080000d08000df3267850012080045d005328800c08000351b6660c03c065fb8005c9a9b50001e2ef9c4006602fe2800960802197001064805467e214002808013af00b424803c080015d080016f0193a5003614e3e00002096c43300002c800a080074b003d08806020ce98004e12bab4003210ba7800180800abd443b8881ec8068c002d0080006d12bc20827c08016c3005d988064148020001208015f70039848042080c0ef005fb88038080035900c41880040800f0708b5c0807204d4fc000e08e090f00004080100815623000ea0807a093db40004dd3db40038a17afc000408023f30bcd6c80122ddcf800ce07ec4c00e20487c8012624a71c002c69a5440046081386b0001f88012cc1b54013a,
  0x270e8c002e031560005c0800595677858800629f0bc002e080028d0a8a80801e0813c210039cc801e0811239000be8800608011590a125c818e0804031006a608060242c20010e01f5ac005a08008050038508198080011901d5a0822e49f30400ea0808ce900605080780800d0108180080c40800167035ef8805a0c3e4c016a080c0190087b080a606a56c003602ee18001e25992c00080802d4d0014b480160800295945cc080060419f40032025d30001608005ad039a44805a08005db013fb0804808020290cb3a080e6080236b0006d480fa0801a870013e081fa0839697000074808203a128009808019fd002f088280210318006847e6e800460b97cc005608011fb0cafd0807008010bb01065081be0885d75000074800a082ef87000180800608009f70018548006080028703f40880320800c11002e54800c08687d900002c800a0801741000fa88056522e9c000c080006716d26c8048,
  0x87008062a029104004608004c1016998801ad044d4008203df20006e0fb1040054080085d0e9d64803a08168130004388018080ac8b0014b8808c94e0a000e2080039704815c8012080b8c70002e88032032e34006627111800344133a000063011c40006081ffff0012788018080050b008e9880503af6b8003c080018d039c80800c0739d8002208121a50001bc800e0837187000328804c4778d0007e08000b308002410f1285001e0800ec351d2188014080123703c9b080f404db08031408004b1078100860414a7c8005c080008b08000a705764100581cf0b00092db926c00062cb2e00018081c09f000a90808e4d0364001e058728004e08024c5013ddc801e105600002008013af001040800417c1a80008080690100cdd88082718404005c01f37c0012163058001008001cd00c5b880360800a858e5b6480020a6311f000008801e,
  0x1c187800840808eb1003670810c08008bd01e3a8823c08001610d10008030080017b0890e08228080404300065081680800b8d008c8081d45a5c78001c080872f0050a0800cca41480006080027708004930112d5002c0cfbe400c408004ff01182c800c436df4000c08026c90d7e2c806cda5b24003cbf30c4001e08000670800259041be100200816d170001a08096080ee21000584802a5d37a0000a0bf0c4007208005030f4e7881100803edb001ec881480b2a88015e0800443063134805a0800dc700141882980800df3001128827801e71800824357d400260816cc10027c8801e0800577b911dc802e08002f900720080680dcd30001c0800b7b0047b8800e0803d7500397c80223269e8000c080006b080006d0dbd81000e08002a10246dc808a0800a750b73d080168658cc000e08078790007b880365fa19400348263d4003c05c9c4003008010930257dc815e0807e41006ca0803a060c0c013a,
  0x802a55000750803808007db39d9a0803674b85c0172033cf002a8080139f14798081720800329dd165482be08006230032a08032080013900fbcc805e08b800000e0801c330043848004080167504f56c803e08001df019420802e080004303e5bc80320f59600130081514f0000c08114081594d00016880080800101017398800408002a104c200802619ee5c009008029d7035c74803c9b9fa40024080025903578c800408001a32c1cb4803608003b306a260830602ff04013e5c041801bc08c7e8300006080680228100018080153d02722080065ac40c00240802141004f94801e8508500036082a91f0005ec8022080a6030004e08026082847b00008c8048080383502933c802a080215900f6b081000249f0000c0800455038208805008736ff000038809c08000b508000c7228401000c0816bfb0021e8804819a96800702518f80074313c10005e080bc3b003324800808006a3007dfc80460809e80050,
  0x8001850ace5480840800d69014a84800801b90400de08018770012f88016080065b4a86ec803801cbc40106080a7ed006210800668499c007811600400320d2cb0000cb5bc3803c0ad9878014a33a39c008a08004e1078a9080660803ec50256fc800408e917700006c808a01fa2800249e3940010428f048010808010790173088034080296908394080126fbde4002a0800a7f01ebe880c6cd7c94005004489c00121139d80034b547900056d85c2c004c02046c00120dbb8800300837ceb000168802644738c0016080015b08001eb0b73910030a0599000aa0c4d37100000480e21ea7b802d6081b3890005dc80ae2c8b90015008002410ec4f08002081c4930000bc806a0809af3005628800e08002ef08003d700692d002403c22c004c08133690000e480441cafb4008a0800061080032915ff41003c0800de70020a8800a080559700b07c8012,
  0x804db3036f7c8028dacbbc01fa20210001720801c2d00102c803c080fc01006234801208000ad05b38080c008003971cd4008012080003508000ef17504500020807e7901439880e82a2b38004eb705ac00083e12ec0024080060d7247a48004080df4b00026480320800b7b1c80588084080bf930073a080ee29a354002c6712fc0204d7b4e4002e0483a8000e08096ef009f9480d6080649f00cb4080142eb608003a080536300a53c808008003c7006484802a1f6fd00444b5b338011e080010f02979c8024080040f01e93c80621247800010080077306c42080240d2af80042304c74000c02241c001a1c3c78002a081fe590003ac8028080026597d754805a0800209d0c9b081761d11ac00401ed64400a20a80c00134080630501856880881d9718005001a1380046086f23b000024809e2e52e00082080100f002a9c807a080963b002108802e,
  0x7156c00d80801529001964839604e38800103e25780038080006108000e90953a9000439492000065cac9c013405047c007008359890000b4803e0a3ab000349978d8001e0800fa72dad64801e08585ef0000308042081352300198c80b40750e4000e0801b5900120880400806e15009348800e0ce264000a8c6b68008c572ea0002835c6100024129c18000c08001b1a85070805c0800a3d007cb8804808030550a1ff880040802273003ba080a20800a630220ec82b225366800620803acd00257c800c081ef130002bc800a1d896800d4259e20002e08004690b382c801e026718002c07a5700070021c300204788b380156081aaf1001254807e036660027c074688001aa1bea400c015100c000608550c10000888018050a88003013a3a8001e08066e301e4c4800c83a0dc0060b3fc8c0060,
  0x800c5b05a80c8036080ec69000220812c16dbd801bc0cb870027008005db003bf08058062e80002608016970015c4804c08024fb00060c804232d318005c085852300016080121ca2dc007608006532b113080360801e8900489c817c6fa69c026808234b30013bc8006080758b0007508072080083301a79c80060802fd1050520805008009a3009b808060adf0c0000a04958400d43f8eac01900902283000024801201b6c0001e080025f071d54805a2a0210005a08002b30093e4803c3ecfc4020acd3350002608004c70679948072080224f08e36080101197c0002608ac00900001c800c0319ac002208ed0f70000488068256df8008e08754a300012c809008004a90037a481040cdfb5b00000480ba1f2e30026429964800060bba2c0004816bac00060802f75016668803c0803d7502a9f0801a0825b050000c4801012a854002a080d8fb001728807a,
  0x43d55c00ae08000f108001d3072001003c080015b308b9880c60800907b20aac80140893541000064801c068ae4000c08c97d500003c80aa08011390090b0801e9e83240034080166f0074ac8002042538002408003df02224081860800407097b1c80ca1650600050485600005208132af0001bc80501ea97c004608086b700021080500801a870061f081c809b000035a0800a993759a48066080004f031d8080460803e1100164480800c81dc000a1e2be00074c8790800040800a85167af080140802573005d5880040800425013140805a081de8700027c809c08002a500df74826408009a33562a4809e080210d0193d080102db730000808003c7003da0804e055b7c003a041f10002a08097a5000384800e0800067080006b9af8e1007e0800af1004024804614e8a8004e0815dd90002f481081ee3dc00f2116c0801a2086373d000054800c027594001a080019908002930557f9004008003b91b7c088056,
  0x425c38002e08000971219ec804808068450008ac804e0807f310072c0802a29735400440c664bf00000480240800dd5003164809a0abe8800cc0801a2f0493b0800608001c10aa61c80725395e000260c85b4001cae9f5400a456e8ec00106b2644003e08028db0033b880dc7aa6c000c6080125f024fe4819e080075577cc5880b608009850bf4c4803c080095521ae74800a08000670db180800e031994001e0802c0902ccd8800a0803dab00045c801e080065bcac1b8805a080229d002f4c80320806cf5000340802e080ebb1000fe480423a70a00198080000d2a74d0802a08042e30111fc801408005ad323c3c80ae0800c9500b1b8803a0804ded02ceec80aa08011c30f4570800a2213c4000c85901400263b44e8001c080069d08fca08014080035b15fc98803c7448c00016027dd40002080010f08002510301d10054ad5ad8019e0f0db401ce080793f00107082ac76d3f801ae,
  0x9f0d50001a08026c30110e480ee08029870017a0812608015bb02ad7480e6086e95d0001d8808a5982c4000a08008cb0041a080543b50f8000608013f300e394806208030a30669588028080013d0858a8803e23e0240004080279d001164809029e29c004209801000420801a23018204802601a960034e0802f4d00a5ac814a4328f001bc08129fb0038988016080413b000f3c80300801da5000d1480502de044001608001af52a760805408004bd01eb2881a0080388f000a2880b4080046902ee50803a0800e9b00144c800c080002906b274801245b6a000420836ae10000fc803608191690014d08024080c41f000288804e0801f010009848042085588b000048800e080142f03e7dc801628cec0006008000a7718680803c080b0bf0029b8801202f04c00a47c6ffc00125e8f58004e2c203c023a08005d11c11b88216083ba8f0003f4817e0213c0006802b150001608006a1010554803e,
  0x8d045700008480326f29d80018080f8b70002c881360393e4006e99b2c0014415c8d800d0613de8001208c3ab5000054807a049e80000a08017ff0015cc80082992f40084080b1bf000424800c2a217c001c08007370301ec805cbe7c2c00121c9558000464f1a000120801e4d011124810e1c6f200570080023b0a2600800690207c004a080ebab0005608040029ee00020080006b1f0d608012056df40016081ead3000a50805c08068d1002e4882040416b001900800337095a30808603a7fc0012080023300e24080300b3ea0000c0812ce50021e8800408015c10da7c080060800053031b3c803222d7100028497a00014a08083e900fa1480c80802333017d2c81b608018df02bdf0814401b6c8008208000c701964481a408006d3c9662480301aa93c005408002770511748018100001d507e34800e0807735017af8807e674a04002e,
  0x804bb50007f88008080009708001e71c742900100ffeb8011408000a3076980804a0802a4f03f88c805487b254002805d2ac001408153e300039480040806f1700036c802608052ff00926880040d1fd00158086e40004c686aa80090080021d0ecc8883fe0801a11002044803008235970000bc807c080ee09001d048056080f421000598800a08003cb03ceac80240884d8100006c80180802e3300eba4802479260c00620827f5f00007080060eed8c00a608010af0e42888014082a197000130838e23c2d40068086900b000184803619acc8003a08066070026ac80020849c850001a0801c0805413002f58806c0a93b0000e08210c7000efc801e0809ebf0002c8802401bd3000100806fbf000cf0801e2759c400120800e59001e9081c25f208c048808047c301195c8042040378001e4cadbc00a67d5bf000180806187000c608002080015d178c0c801e0800265034c60800c085d6370000588016,
  0x8011e70ff3dc83d801e7540090570e140016080d567000930800608012d10d7b2c800c06f3b400bc081209b000b5480165a0288000c080ff8b002af0803c3450d8006070b04800500800f673c4c1880280808003000438801408005cf14b900819c080e29d0016c8817008006f15af4d880360800c31013f34817a77cee8003a08045f70008348012080a1c30009f0801e0ea3fc0024323e2c004208034f10271c8806608002ef3972e480262e74d000340800a85038e98801a080a837007c0c805206aef0004e080181300096c8092080161b00187081080801a51009f40811e408654032608006d919b748800424fe10006215415c003a08000671fc36880cc12876000720801c73007884805c0803661001bbc80c002c41401b008001bb00d54c80ae0800dcd006c28801008000b303bb0880608837b80012080059f0030e480546675fc00060800ab524111080d808001250efbe08024,
  0x6dcdec000a080346d00a4888048080092332b9088056080105105436480040c64ec0062080142f042860809408007cdd3f7b881387be328000e12e99c01901350cc00c80800871052924802e080013d0493e08224045ff800d60256ec018832a34401f219d76800280f2928001e08b17c001a0801c45000c28802a84a9f400580810df50020c4800e0a40bc5000008804e0adaac00b80801b3b009ce48074237e2c0130056844017c080e2ab0023e4800608001cd56054080220800c9502f8a480380864549000064800a080221b00f7f8801e5eb6cc0066cd91d000c60801f4903a0d481b2080b9cb00260081a80800e9500579081b8557fc0001008000e3489c60803008021130027c080385be790003c082ad010008f8800c08025930231408022080ba7f00149480560803e410027108070dc51b0006209b564007c080074f0026f480180805abb00f27c80ec,
  0x1dfb8c00120803b0300a4e8804804a6280044b9cf900066080085301142c801c0bb2cc00200c5cec000a080034708003b300ceb900c2783d6c004c01eb7c008c7c1e2400640800d8107a274804e08000e35367c080d404b84801c20804c57000424800a23af00000c09f9180048035da8003601b81c0006083f119000360800e10000535ff29c808808032cf00059480e00598b400063cfda800580fe0e8002a0a992c0024080007108000e309e4e5002a028ae800507fe418008208000490800305114c55001408002a50077b48058080032b181dac80020a7f451000008809408008bd0050a080900800139649c80801e05ddec05eaa1d05000400862d710001b0823caa1b18002238fc64000e1cad9800e82eea680006081bf370013748008080836f00185c8016112b00007205109c002681eab0006008012733ef0b0802a,
  0x427de0024c0800a31047c0880640b8bc00606bd28ec004abd6da0002208001bbdca61c800c08014210c3ec4802a0802f270015f0801208007d30022748012896b080018bc71980026083a4f500017c805a99374800488a560800107a9d48000603110400360801b7f010b90800646ae5c00320807ea7017f6080060802069080444803408faeaf000024801a0800577546ea880041e561000265ca63400220802141041b20803608006074bbbec80a408022670cd27c801627b7c0002626ad64001c080008907ea2c81ee071da000400809d3100ada0817c08004e10191d880480801acf02ffa880b406b990000aa8b7cc0014080043f0136dc800a080c5770005a0800c0779880008080085f004588809414df900506080b05100a64c81204a4d0c001608015bb0099d8800e0811593000e2c800405604c00783461ac002408b1c40048,
  0x80686b00507080361b66cc002a339e10000e05537c002408041ef006464802807202400e408000c7080015b015115002408001cd080029303bdcd009008009250826bc80060800649007d4080500800c610034a0803625747c002a3071e0005aab89fc0018080085d00bc54800a0806e2900ed18803c0801aab015ab080e6025a84002408006fd52590480dc01a004034210bba0004249afac00120800a49beb6d8803c16b900003e083ec1d0000dc82e62aafc80174080e46d000bd0806808011fb33f50080060800cfb44c204801208023f900b47080100800101031d108078081774f0000c0800e04562c001e069f88000a14a7d40066088e56d0000a88042080011515fdec8032c1b5600018185f3000040d1bf800141ed6c0000a080b2c003e01d8d000a8080b8d5002de080045978280024081066d0001b08068080044508006df005ec100de080e2d30009bc8132,
  0x2b7acc0042080089f00b580800803a6f0007e09f80c002e0800281ab0918802408019c700fe1080c8692440012008005fb005800836005fcc0028204a104004c02ddd40012080753d000a8080606f3cc0001404fa4800300806e3b00024880300802135004538807c0800a9f31bde0803c3f55080078087ff5b0000488012080059f00aecc804801f74c00440858a090000f48024b5a33c000408000ad7ae3a480122601d8003009c708003c4a16f000480800713593b2081080801a2d200f10808a0950c3700000c8048cbc25c000e0800185299bd0802a08003c708003e5003ee5001e080002b0b9000800a0a986c004e087f5a9000090800c0801163001ba8802a9fa56c0008081408300017c808e0813f6d000f18818c1f0da002900805c0f00fb80803608001bb0189a480061672e8004208004c105792c80520800dc90278a0818801e610033c080096b9cff888034,
  0x569ee8002e0838a9b00012c80ae080040f0335d0807208009fd071f4c8014080cc9b000ac4801608004c100f43880da08020c5007d2c80960808e8d008198800419635000b608023e3001e74804e0802327078c3880ee08003374d001c820c0b9f39d00000480f6080de0b00011880840800dcd026cc08046080004f19b90c83f86c96dc002a08007cf043f30807c081c135000198801e080e85100564c80440708ec004628024800120fb0f4000c65442c001abc7cc8000c080103f002da080125e052c0070080002b0800101288265000ca8ea84007808739870001bc803243b010008e0804b5903e57480f808074e1000964828c30a5e400e00cdf9c3000004807064556400da0819cdb0023a8802ad49414003a7b0e10004202229c04341d207c003a499b30000e0c1c7c00a0b014bc000260d4300022094b76f00000c802c08011a501222c801c080165500f474806c,
  0x80cbe9000d608046080184305d77480b620ba98006401f4a0005c0842aab00009883b2089afed0000548516080015b08004c70109c9004a08047890004dc802208000253c9e408006828954004403cf4c000c424d6c009c080052701cf34802a01ec68000c080035b009af0802420f738000408eeb8b00006080180805b2b0029108036080c0b500504c803008051b9000ce48018080081501f23c803c1dba4c00720800aed00c708801a08001a308002ab06e255004212c6e00028080c1bd001ef0805c0802225041318804808024b500c20880280447d8000e049054002a080006b080010d1dbf790252080246702bb7c8108080509f002e2480963ae0c801aa0800ef9024ba4804c02b6ec001e021c00005c0804cfd0005d880c00210880352081cc1b000c3c803c0809e5f0065c4801238b06800328da6f4000a0800b9900b1f0801e11615400aa192b80003a04e5ac001e18d53000a4,
  0x1881a00058de261001520803b5f0021ac800c048644003a080003d06cfc0804e08039eb0019d4800c033054001801a3ac00421d67a8005a227a54002a080037373cef0807a0800265066d6c801e08013df0b2e2081028d3dfc0102080e4a9002378802a7dc9d400063d56e800160800095080023b121f750036d06f20004e170364000c1e5db4005675d640017a0803607000f4c853e3899100012085ca4002a0800ed50477488030527238008c0800b030066a0801608008cbba0144805c03ebf400526d6d28001a080c2cf0017fc805808007c901bf3c81da01c440007e049d1c00240801afb039744801a08000651af068800c08003fb30641080125ca72400300810061003bfc802408105190005a48006c7c92800820801433002094805c08003a109532c801c0800dc701c6ec800e082b319000ad8803c0be1f0000a080059f0be8cc800e,
  0x80066500bd8081aa02ebec001008006832390c480840ef0ac0026080022d066e18800408f5b000183c2b8000de74447400800805f65003004802a077150000c0803c5b0061788052080013708003730111cd0054671ba4000e035d10000608020fb0009a4802a0800b1500d3908064080b03f002d788018021978009c0a60e0000c080024108002dd00d939006c08013d90793b0802a08020a10020dc80e408013ff00155480ae077b08014a04131c00180c474c004869b5a4008a1995f0006608196370004ec802601e508004208f2c3b00002c80ba1b508000581800007bc85f08036091a13300002483f808003fb6963ac80340800061080038f0c579d005008d5ca1000064802a111e780006464bc4004c0801f9904c4048038080177b008b2480c60802fdd0026f8803608433db00009481fc08019970053ac801e080265901de9880320800f0b000f1480300804453028d6c80900800427007304802a,
  0x821a63000e1c801a0801b73017c7880540801849005200809a08005b300426c80020801ba7000c08804636b94c0068091f2400f408051c1016764800e0807c19008b18805801a65800080663e8005401fc00006c08098dd000398808a0601c4012645ffe801a201b6fc000c080062b012ce4800c05a5c40012079f500060027f30006008089390002108542228ecc00c002690c006a0326e80018081881b0026b8806c14faf0002631b8b4000a0800293006ed0801a080063db2a77c80100800c890067d4819a0800d6903572880d208097d9004754805208b3edb000060801a3f2bac000478633c009801f76c0054026a040006065a80001e080bcff0005ec80407dfd3c007e0817fd1001cc8806008000e313e9a8809808002950db6f8809408005cf02c3d081ca08004190063bc843e083eec30000e08004080b8670045a88024a66f500068,
  0x45c24005c086bd8900006481f247d6f804a209421dd00000c80060804e37003c78800e5a30a400128cd7b8001c455c400036080040f5febfc804e4a6088001a0855db30000348034294fb40050220c5400a20d28d800c608151c30008fc814e0807d3300051081d63be474007837d77c002208006bb0731d0805a0800a6742ad94801804c50c002a0be8d8005a19485c019a08005fbdc23d080d004bb70002008008ad005770807612891c007ea40c88004209cc82300000c801207212000080825d6f000370803008002cf01e85080acb40bb80026080125f01891c80644784f40068090b82f00002c80067220d800660801e2f00580c80829fa03801a608073ab0003f480820391680548080191b0314c8801c080075706060080240800b11aa93e8808c08000bf0800233021c210010080012513cf808056080fa0d00076c8046080080f02c7188036,
  0x804b1f002ec88026092c29500001c802e08052ab000420800204eb9c002a01b5980028b5a8f800080800755011788801608001150581ac805c080015b04794480c4080146f01b954826c0952f4000a08000a72966708044080014b305338805a7a75cc00d202d490024a024564001e08006d30064e0801a080085d193e44801204a27800365b072c0034080067f6a487481080eb56c007811cb44005c49c99c001813679c017208000a7080011b328d29013408003771a1d40802e143bd40218319c940064020c64000e152870007004ddf00048080007f066de0806228efc4001203d6780046080144500c9b4835606604000880824db700015080560803a27001cf4801008004bd09ad1c8014d6dfbc00300802501001de480281da6840042080279b01b018801202d8c4001415b75c00166f5f70001a08007bb002fbc801c,
  0x800067052ecc800e08005cb003a1080301407b0003c0f185800be080017b00f1d480c00800751004e9c8272092a42300002880a008248d100007882fc080281f08600080c40ffac8003210c9e4003a08001f70166e0802a0ca56c008c4e749c01ae08010a30e170880bc08020e3002c208070035e80002a01c38c0032080095f0253d8801e080042535a8148006022780004219323400241c6f24005e33a488001808126ad00028880200802ce1001a6880e8607c98003c0800107029c40812c0818581000be880aa08061c9004f7c80101cc224001e1330680726080701f0002dc803208e928000685beec002408844e700010480360802303002ea8802408007370f2f8080485c50700010080558501de5080481aa540000202c1bc000c08013eb01a3d48088080004f0591b4811c082aa810000ec80ee08000e30bcd00800808026ef08525080702781900084,
  0x80013728d81c8024082791f0002248234c501640064080105100cfcc805608021e50008f8802208001b700a83c80a20ed120009e08004639fd5c481bc17ffec009c0805c1d01724c811a080003d0b20c0805221773400980800a672dded4800608008330581608070080136d0d7100808a0241bc0018080de3b00024c80f8024a3c007e080063d004370800603649c001e080fe1d004fb8801008003d7446f8880303d5af8003c0440d0000c08000350e305880120834dbd00033c80b60803d370058e8803421198002d00802e0d0083a082900800c9503e2c0814a89cb94001608000b33bc400803c08063430095888054080128f00d920817c08025ab024fc8803c0801367002ef0802803b3a00080080276d0bcda0813c0d303800720800a6100561c805c024c7c0018a850ec0042080754d001b6880040805f5d01ee70800c0800047110f5880680af8d3500000880041495e0000208165890000dc8028,
  0x824ec9000c60820a080521501c9bc814403a31400f6025c3800e0b69d6800900802fe7001148803608006070fdb8c800c080dfc3000ebc8262054030000e080175d001654800a080002f4d6580802a080003d25236c8192025818001214f67c000208006850170e0803c01c9880030080b40b0004888070033bb8006202545400b40800c1105008c832808018350ec7b480384a6a440006049930008e08001d313d1cc80aa0801307026440801e0800ddb001dbc80280504e400442ad334000c040354001602d2280038260f98003008004ff022a6880ac0800191026ac080440e65b8004208002b302465c805e0773e804bc080001319d700801e08479d100003c80180808eab00a3448012080042500a830803208077a7009cec803a127668000e08019a9001abc80a607a2b0007ac96b8c002408001c901111c80060226e800360ca2040078,
  0xc1f190008ac4ee74057a0800e5d0080288050bb7ff800240801d9902f7208018032a70002408003f1182308803c394f70000c0824fb50000c880582384280042091f32f000024803c08057af00035480e403fe340008080009d0253b480160451680014080006b021c80801c080d76b000528805c08048f700061080700808af10020708008abf3a0002408001eb01fc28803425ef90005006671000460800eb948c5c4845e08918802b6080326300663c81b808043070275b4801e060670002e082171f000114803808009eb027b54800408000531f57a4802a0800935025f0880021a399c005804383c0012080585d0009f0802a080015d0152ac804e0d9b00001a084afb10000ec809409a6f4500000c8134082bc2b0004c4801208000b31de178802e0853ec00084980440024080109d00386c800402678400026eef18002e0821691000474800e08004bd004ae08040,
  0x537d50001a0918ec1000014801808000c7203c3c800a0800c0701b10880320802e0d01e1fc808a01c3000094080061f00cbe88026080bb1f0003bc802408000ad01a924823e3088c802ea04717c036a0250e0005008005c900b7808022080098500183c803c13af1c001a080d51f001570804808003d700aa0080364664bc0060042c340030029084004608070cf000558802c942610001c08000170e49a8800c142ec00048080434f02ca90809e0801c33002d1c8046068ef800087d5208001643a78400b4080017b00e82c845608000e5024f4880b4080af090079b0808c021b18001c0801183006ae08030983b80007a0dddc400640801c45068fc48288389d3c00202dd8f400225e7250000808050c90034a0800608064850004fc802a0801091318940801205500400420800c89001e888064066570004455181800160801ca3000d148026,
  0x80ca25000890804c08001757eba78801e43bfcc005a081411f0002b8802c028390004608019a901302c800608d104500001881ee0800925003c7481680d900c041e154e300096085ed110001ec80da64d6b00028100003b0800071113461002a0906240038080033b0417dc80062e1470001c0651d80042080c8cf000ccc8096080191b002e3880240924600062081199b004c0c80a222919800360817d2f001bc48054080085387c0f480580802f510a38cc800e2245d8004203f3f4004e0802ce900338881420805f77004164807a080019908002e303b0210048080b087000bf081000804bad0429f081da906e7c041401cd4c005a080006d080013d24a801007a71cb7c00f0080a7e3000b5480280ad64c000c1f08b400060a708801dc0800185096d008054a07bb800361105ac003408001e758323c801e08004d509bd18801a3bee44000c34b95c00c6080020900b8108040,
  0x69adc01f61d8e78005608043c7008fec8034061bfc00320802fb305de30803c0800dc94df5a88030080e68d000bd8802e0dbc0c00a802115c00d20800fd103fca880c801df48038284132c023a0800acf0014a08002080169f0045ac802a1135d8001c08000df105ed080380883a00028080019100ba30800c1128a8002a0806e1500069c8092029fc00010076e600056080283108dff4803c976a6c0004036e6400380c2fec00545654a401a808013c32c5314802a08005290514c8800e080a6df00057480726e56e8005a0837cbb0000f4809c07e08c00b801dfac03063e5b3002b4085358000608152330011e4819226ac68000a0852e7f0001bc802a4b36f00014653e88005438da00002a0802b97004e5c80649d7a9c000c0800f531327ec801e08001f73816f0808a08007c902925c80080aaa34001e,
  0x8004d50045b880060804ccd002ee48024081d855000314800601cd180034080d3930035a080740805c05003658805a080008908002650706c5000a383df0005c08002b3005b18805208380530001d4800c0806839000aa4850a0821e4d000be88014080042d2ad940803a09f21c001408093b50045d4804e39c53800cc02093000181492c0000408137050000d88032112bac003c047764002402dfa4020808036bb007524807408017d50222bc810201f1c8004ed11c4400220805261016728804a0802e0106095c8018080173300a15c803a054d80002c1cf7d8000a0800b6f13835480120806fcd001650804808003f5009960801a080433300fc1c80580800da36d31dc803e0801fbb001400804081f48000180804177039ab0815005f3d000ae167364008c8f34c40042116ee8015c080082909df0081cc0800209522b88804e080080f0b30c4802608000a7080032b018681000a26ac6c005c,
  0x48095400080805e850120f48066080001d0b9bb8800a0802ba501d57480a4073ea4004c0c867c018ed1121800280806557001758802036eea8000a04db5c00cc3ab26400f6082f95f0004b0803e0800fa300310c80a20800239150050805e0810e070000fc803e08003350390088054080130d002cf080063ff3f4008a08008bd02cb9081e07c68b0017204ce6c0014082593900019c8046082d2f500010880f249c8340096241418018a08220670000fc80ae9ca668007e203c640032080557900948880100800e9b1fd088800e0804a450011b4803c1c3184001c2568b4016a69c2f800fa1a490c0072080037115b880801a080207d0778ac80280678b4003c0629c4002c080112725418c804006aa94001e2012d00032dbc16400ac080085300cf0c80ea08025bd01422081c808004930156f08114080118d2b90f88002080243d018be4801e,
  0x7693c002a083d6db0003408060080085f0c3c8080349d4508005674c06c008201cb7800200808131000758800a89bb9c01340817e4500025c80400800b030227dc810408001a5080025f00babd007e05ad880010be0b78004a08001910254bc80100c0aec00560239d8024408000c11b7ce08086080139d014174828008003a9054ffc813a162620001808000ad080028d03a19100060e8a740040080121d0028bc80e64dcd88000c08001bb095e00803a08006bb0366fc80080800b150309bc80721c7b28001021aae800260814f8f000d54804608005f31d69a080600a79a000c67ba80c002a03270000900800e8f0019208050080d1bd0013c0808e080036d05049c80200596fc004e083d5530000c880220802965010c2c80ae07d448007802863804e8080099b01224880046afb6000322aa8bc005208034ff001338802c080048109ed80800402ffb8002a,
  0x2158000b40801085396f68800a0824b1b000f0c803008006cd321c9c801e0800773080079d0022c900740800049117f8080220801357030c248396080005302ad5080260802ec300a3f4800c0820dbf0000dc80720ec12800360804b49001a0c801e080000d080038b8ddb2100660801867043f6c800c03aabc002e083b7d9000660803c08042850202988032080127300536c8130081834d00063c836e541e3800540802a5f02b360801c080051b21175880423b15c400960967327000018800c0800ce30d12e08036b9ca540014b02b2c00ea02b7d8002203f21c002a0801d4b001aa080442a18e8001e08127df000ee4806c047dec0144080085903248c81e608000955658b0803a2fd2f4001e3073800006209ba400a408042530014d4800407944c001e0808641005418804e8c867400da387428048a079824008aaede30005a038d0c007207bdf800500a1c15500000880d2,
  0x800107499500801a121b1c00045c940c00aa0818253000650800a0801fb5000984809608017a52442f0803801d0c000780806d990006b081d4085f55d00027882aa464bbc0036083326f0002e88018080016708002ef018bb9001a082b8970000a4802402090c007608002e70172b080080800cb934d8c0830010c3c000c40f4758004e061f5c002008068570110a4801212da080084080085335fe90803c080026b03e758803a0a4274006209f8800136d5c8ac002a085740003c0a8ac80002224a6400220802db3007b0080240286c8003c51c24000120ea954007a04fe080064080160f05016080060a7e2c002a08011c303000080240f63480018086a7cb0001f880300802ea300d36880da0800097047014828079a31c00f6060078004e0a8f9c00240801ec700591c800e0800be1030518802a080b867002edc801214a8500048,
  0xc31df8001e5f64a4004010be1c003c08013f303b85c8078080b5ed00219c805608c588004e048fac015639ade00190b927400018cc7b90000ec1516c0024080003508000df0a60ad0010318f24003c08006b925898480240800773029acc812646db800272080b17f00323c82700e461c01540800db70deffc804e67cab8002401f290003c08021e50042a880320409e4000a08004450492c08020080004308000c7b8150100640802bf300e35880442555900064080016fd017488014080009d043ac0802a0845ac1000154807208005a72ea1688036036f04005408012af10781c80a25b0670024a080110b09548480aa1f0d38000a080006b0c0c9c801208009ef0bf010803824c9200040302ee0004817ba10002602bd84014e71d4f800aa0808bd90005e482c406f5cc0090082b4e70002748058081c0c006c080786d00021c8012,
  0x80085f5ff048807e137cd4000c043c04003a0806e03001c20801e11360400320801d411b29c08040080074f687e4080780560d000b407f188000638c91c000801e76400160800b1506bb20800c01fa580078483f48001240b0b4002a080011502a5a0803835ee70030c2ab96801724372bc00243d1844001e07f3b0000608001c1c3cef48084bd5d0c000c26f31c00320807e9d00e6e080c608170bd00019c812c0c4f11900000480be080074509e94081c80b7ff0000c0800125570eb88030151ba8000ec5693c0034089402b0000548006080019109fb2880e402aa20003e099bc1700001480160fd0f8001409833bf000010800c0d2ea8000602380c005208002d70b002880447673c00468435d3001e00877d1300007080420803833004154801008027770d35cc801ebee6f0000ea168e4001e,
  0x2724c003e08000bf15b3c8802208009590042fc802408002f51fb24c800c3ed3cc00560d5cb8002a0800841001edc81e00818c2b00017c83b802742c0042087be69000030809847248000460810b7d00297c803024be74001a08011ef05a2e080600a906002a60f444400ca08000ef0369c0802a080ba550004bc802a2444580014085170d000130800a081e3d700015c803608003e5003f3080500a87900052082ece500012c801808012b50c88148026080a1050029f0801004b7b0000e080458f00059c8048bc5f1c00906b3c7400e81e396c01a608849a700003882940801db301438080286730b00050b5861000820800b290b8f5c805a080146f230358800c08299cf0000c0803604d85c001e01cd8800569b50ac00120800a637be9788082080a29b00303c806608000532f1438805603be0c001c08030370025d480660800f430011588008547a9803a8,
  0xe6250001a0809fc70006f48064023c1c008a0865ee50000c0800607b8dc0062184e50001c080dab3005118810207efe400f032d57c059c0800ad926185c801201b8680082080277303101480200800bc3140f9c802404bfdc0096030ac0003a080664d005f048066080f661000f0080440245f80018080122302667880340800905016aa08038da06b0003c0800ab5002cd8800c08000f1047f60805a0829d8b000574803a0809b77000528800e049e6400120505a8003418b1300014b8446800100807a93003e5880fc3f28b0008a0800593050a3c8080080049d01e4dc82be08010af00104080940858c310001c881ee20870c018624d210025e06d8c4009c01bb6c000601c430001c087051f00010880140800f4d4359b080040800757002718801202b494008c287d64000a0807ed300025880e402bd70000608014e711a7148090,
  0x80a715000c2480200822e7d000854803014584c0030084cc370001f4805e0801163107310804a0800125076fc4802a0802ccf0020a8800a08182c900111c804e0804819000318801a35c6fc004e0807121000a58800cd0de3000240802e5b000a288016080026507c104801a080e90f0003388022080912700327c803208014e70077c080820800a8b2d3b34808c080450502053c809c03156403660296e0007008005e7cdf8c0800c08197800b40806be100054083200800eb702ba8080c0c8e90000041e307800740802d71001870802494f13800120839db70000a4811e08010a31799e8801808ace670000188018206898000c879a5000120802ac5084da48024080392f0003e48002080011b01b58080187bee10000a08007c31bd5fc8092048c380016080069d0089f480a20800a3d393d6880420561e400260801505247dd88016a5846c003c2db2d4003e12ff28001608bf03300006c801e,
  0x619e24001221943800300fccd80020020bb8001606303c001412f9c40030032d2c001e0800b3fc298d8800a08001f7297144800c01e234002c080118d002b6c800a0800419978180801e19acc4027608f8aaf000018819e3cedcc03540800eb900996c82120a0203f0000108004026ce80096080539901a1cc807e4f8060000e080b7f5000d54806a083fe9b0003308014080321700186880120801b65001c64801210d240000454d548000ed6e35c003623ad90002a0fbbac0006080269b043d50802a0819303000814800608047830083f0809a3b0634000804faec000c01b28400286fcabc0002080251900ecc080722a505c0028dda9e4001e0505b000680812e6b000b808106b02314001808166550009fc80cc516c3c02fa08477f100013883620a71ac010c08007577a382c80de080009508000f102ec21002a,
  0x3e51c01c00968c73000024800c025a1c026606d73800780800bfb12dc58806a08483970001a480fe4efb0800600800509002f088052a42e5400380802d43004cb4804608002e304d1788002080234500071c801c1fbffc0050370edc00e2253f38001a0805a7700323c8076081181f000c1880181b52c8024c08006410159f081d41d7ac800500457e8004c08099e50005d080cc1004e80384021a5000060806ebf0004d4800808053ab00031480b40602e4000c0805045037b1480a6450948000208259e100013480100802ed3018144800208000d31d2540802a0466b4004801b304003c0621d4001c080076102031c8020081177d00055c80900800049080006b066ebd003608021f5004b20806c0806037009e48807c081afa5001ad0815eaed3e402ca0803c17056b40812c0800335006cf88004080007f01c4a081340802e2500651880a8374e580018080092312b9a88016,
  0x32268003c082b5ef0001808068165d1000160803dcf00e7b48014029d1c001c035fdc001208037a3002d0080c0080010706ac808020080463904ef40803008004b165e4e0800c08018d7001c88804cd33650006608082330002c480267dccd800180800c0b00234880640800869007b60801e55aa84007891c85400140800a6f00286c8012080144d1d38588034081a63900024080aa301f3406ee080568d0003f0804808002dd885180801209266400240807eeb0002f4801a094a20001203cd940052080009d0da68880a421dff0017208002e708004ff007a05001a0800259603a88800a0800f5b1297ec801e08000ad08000b50c4ba90032080085d009b14801c126744000e0809509000710804e08030a300094c8046080794b00034880c60812d730001ec804a0ab131100000880f63096740054080027701fffc81420809bcb00999080122218bc000607d22000540762d800e40803bf50020d080aa,
  0x81dc890003b480c20800ed5005470805a08011fb037754804c082b6c000e0809f4300acd880520304740042080001f08000ad08c281006208138ef00028c80a00800c8900624c80aa090d1bf000038804204fb040010583eb4000c0800e750019a48080080854f0029a480e808019cf0e8fec8182c7d6d8023a08068ef002dec82620804a230107a0800c03e058000c94b7b000420801a3500249c8054025efc0020312584009a01eed00054065ad8001427854000240ac2b8004608009eb036294805408473750000fc80480800359163fbc804a080033d0d47208024080085906720880304b7318007e134f74007c0801f97005b7480060800035080006b063dc900b62fb2dc002a2b8c580012190c1c0030a5439c0016892218001203fe4c00a408024a1015f348348080493d01ef948562100003d2295488036290db4000e08101c9000440801608000970800737019d35004e,
  0x3ee20003c15acc800d8c119e8002c08012b5000c208040080552b001560810a298fb400820803d330046088060080160f16ee28800218d204004e0875e5100002880b85ce2d8004a06740c00820800755043ce0831877d7b0046a055eec005e0800557010560800e0421dc002a08002a5025d50803001e070006a080109d001f5c802608032590010f0806008013d900563080040208380024bc082000140448e800363cd9b40012080010101317880040800a310044a0800808042850004f080645e97e800e609bd7c0016838110004e0807b3700059480260940e80058060828003c08028ed0d134080b619e5ec02c83438b401c808003fb00d68c80f6080be6f000768800e080033b1c489480061528a0006c2bdeb8002408000f102d80080040a78380008138a5800121304bc007e2a9758009a,
  0x8000e508001250505610036021b14002808058bd002b8c8006105678001e0802659001ca480540800119013cbc80680815ad5001e1c801208001370800419027ec104cc0800377270708802a080ac1b0006cc8078644484008018b38c009a66b3d002460cd584001e08003a9080040f00ef5900800830b4b000728802425b6e00006022bac004608000bf141ac880c208002d7084e44805408001991aa424801c0a215c002a080184d1101f08012080990d0051cc803008167390009cc803e086cd6700005080ae08058730010dc804008cd65100002481f408841a900001c801005cd9c004208006cd01aec8803e05217403a8080059902b45c8090080023303a04c811e080565f000840810407b06800880c8418003608ff1c00fc080944500b2d4806c0f70a400189b808c004e0b2020001408004b10562e880280800de70091c8806e215aac004ea71a10001801a48000300830e00040,
  0x80103f001b40801008009550088208026080076101948c8010080013701040480780804fd9000d8c8218b2813c0280080263500126c80aa0801fa500524080221bdf5c00600327fc00440803b5f0030dc8016080038b019458804a033c14004803c6f4004608099310045d88080080c853000178800a08002510071dc80922e3be000d00801f0d000d80803e08480a900005c8072092cb890000208024080071f003538800a08005a714a2c48060080005346bedc8002374c00004ecfc22c004009fedc011408000b31a520c80f0087b15500012c806e5a8200008a0230d400b808005510a6df480e60801df9059cb084c608004090094ec80aa1b6f1000b4080127d002638800a0801069004944804e02dd08001e572d0c0012084ad91000438803008009710636a880381d37080058080002b209da8804408dc70003a7b11040002080d5970001b88096087e3cb00008c803a08b398100001880ec,
  0x86a5a700004c8166591e880026080010d0800269010535005e080325d0009c08092080cd490001e480400800dbd0022a48078080031d07f89c814c080928300673c80ccda2abc017408005090158ec801608cf9ad000018808c45b570001c0260e800260e3b94003c080074b0ad7ac802a080022300aa00805e18249c005609a448001653610c00de21dbf000380801d7b16b5c0800a98f01c006c080c5ef001c4480720800443019a70804403036801840840b850000608110080137b02d140800c01a9480010080315d0060a880061e09b40024080e72f00099c8168080001d0c876c805a0800167080064d00a7d10008029f20003408003b904a44880120803d9d0094a480ce0809a7500569880d6380de40048080046900369c8170083187d0001fc82dc0b309c00640805eb70012fc80da081297f000218802e09fc0c000608015b504e0c0803c01d8080020122818001ea05cdc0006,
  0x760e800348300a000062bdbec00020802a2f09a330801e072254027a866a60011c08000e508001511062f900040c0960029c05b888000a0801cb503053480120329d0001a0808bbb000634801c080a32b0002348012023fa0004a95152c030a080245f002958809c08152630027c080e00800a7503eb008010238320000c0800bb9283ae8802c762f10008a080264b02097482220282b8003c0801e01001760807c0800f950086e88002080164f00416c800608001390578c88028080079d0074b8808c525710005808003f126ec80802a19d214004a02288802e231b57403b83ec9dc003c0803167000ffc80060813589001860801e080044906b814803208001250c29c0803c0800cf700a25880166fa884000c08001f302ad2c8074080615b00779c8076a3185002822190e4003c080081500fe4c804408035a1003904804004506c00200f51bc006c,
  0x4a6ac004808001df00aa048024082368d000384802a08002831eac68801a080092b5badac80cc02af0402c4c4e244028c0adcc400660801afb03b9d0800608006d31b2f4c804e0800a7b011118800e080015108003b303b51d00345bd124000807f90c003469cad40056057f8000400802d6100420080140800d8b004b9880b803b988011a6f85ec02a8c8c13400125114c00022080052f370524801208002590128b880261827ec000a069378002483f9d0001e08031c3003144803802c1dc0072058fa0002e07632c00c208003fd85f1c0805e07328400aa0800883066910824a0309b4018e08009ad23768080520800cb30026f4801a08004d50082288036192974006a080f0bf001f688030080078d4c6c0882541a94a0023482ee3800540812a4f000170802e243b1c000e0800dcd03a108805808000df07c2188018c7cb780038,
  0x80016f1c0388807c080030108f0408006080035f007f5c824637183800d208005ad01ae8c8194080074b00280480dc0800bcb00536480bc49688c000626e7e00018369c700034080181d00148880240805f270021c080020807d9f005914800c0808923003a6c803008028d9004684808a082687f000230803c08d9afb00002881600800eb9039e2883141f69900022026e14003608003ad0080a0800608006a102ffac808a6bef8000060869605000024801408d35e9000034800c080033518b8fc8046080f8050010688020084361f00029880601a2ee800ba0c8aac00582a0b0400c87fbc2c017a8ae800017208007d30779ac803208007730f4628802a0e9cbc00880800ae7005b7480a20800265080042700da71005c08000831bd3a880940801241072e7080f208029c300a61c83180802c570005bc801e080094f00d6a0804008006490986a0800c1d72e800360800829004d34805a0800a851750f8807408000c705dac08106,
  0x800503003854800a2319f000120800ffd03f6e4806e29cd10004001fa1000064910f4001e0800397022bd8802a02b5fc00620800f53002450802a08004271de354805208402c5000108801a0800595064bbc803c080370701571c805a080062346c1388052080014b12c12c802a05aa20003e25acd4005808004d500c09c809608032b30192d881f40868a07000160826408051110004a880040801a51005490801408001a300cf38802a081b37f00042480b808000d30a2474836e7c4e8800a2061124009a3f285000320800107013364802a0420b800120b0e2400160802e9701c36880780800059056478801810d598001a080245f0151e480120bcad000600867a81000070805e05f8740032080cf070006b0806a81f1740006080008368c6d080ae32d5f400180802f81008064801a3e6290016602007c02dc6bb5e40018080341b001c14801e0991200014,
  0x83a66c001e080007f0fd45880301cf6080036081173b00467480481610c400a8d3388400f60808285000bd0810808002dd4db740811008007578a5e608190311d000056500adc0036080ce47002908834609f28cb00000c810409d324013e1bbdb8000c08006cd3b5dc0801238cffc0054081af5f0000ec80041ba1040084276dd4000e0808a5b002b58802ec9813c008c02d0dc000a08030bf0210c080321135b40016699ed00014402c08008a0843423000104802208035990007b080aa0803ca7000ca4802e01ba80001e080005305715c8098321c04000a0800043070200807808001cf08002f9014b51006212beac0034b581d4007e29ad98000c7c8210004808003b916e9c08044397e9800a0080024b05c9b8802002a33800586df5d800e608033a300eb64809608011d118ba50834c080014b0800337011899042e06f884009c,
  0x3ac5b4003201bbc0000408002330ed9d88032080dd5f000434801c08027af0a8f5482cc08079ff002e8483240800b470d328c80e46118cc00d6080214f005e98800603959400660800565007dd0809e0802b5509421480160802501095d488044dd6f80000ca873a80006049aa400340800a9902a33c80d40822a1b000bec8006080026b010c40800a08001cf1c6e9c811411a1bc00900803cb50056dc802008008e1019c1c802202baa000560801c55036b8c800a0800053052620805c081bcad0018c880100800679002ad8803c0bda50041008033470779308324080109d01602881140800071080047f065fc100b4080f2270008f8801008003cb0ee308802410000a704d0d080200800b99009a708058024900001e08037450078b4800c0efc4c004206f9a8002a0844ccb0001a4806e1fa6a800a20832e31000074800c08003b302564c8010080a42100021c8030a5161400024e702800ae0999dc004c,
  0x8911990000248038660b14008254e8c80074083aa4b0002b08042034904009a326c8800080800aed938e58801201d16400120802a13003140802408a8a2100009880d608138650006b48018ab99e4004808112a900098480a8080033b16e2048074080314b0053ec81da0809a4f0009208070045540006008010f1272b8080300b08e000380809b45005a1080be080036d009fcc80d208012fd08ed10816e3d188c011c247f64022003624c016a086b5eb000028801602912400200824dc3000d04809ca5eca4001e16c76800e808152a50000d8815e0b005c00ac1013f400260800b030907e8804e081230d00017c80580800e3b1082ac802c080047f010334808aaa5fa0001e080074b016814816205ff20009a08057010014c480480800b570014dc801e080071f00a32080443aae1800c435eef0000661317c00180814be700011480d208000bf01c2908006,
  0x2b9aec010001aa9c007a080128f00a98880d20ff8fc000a03b010002c0421d800040801a2f0a7b50802a0800da331b21c8008080478700e98c807e08001370288508088080010d016080800e08a7bd500003480fa26cb50015804f7c0001e227f4400520c44a000d2080009d08004c1024a2d001422912400180800653b973a4809a6f915000aa08036110007ac80880ab09c0036080763d01bf60802008000a301f72080b817ded0004422af48005abc074c01e6080b111000c3881240801b2320a8a0809608000ad01e21c810e070ff800f0080446f0047b880020c688ad00000480461ad07800622898940016184848002001fa98003c0800bcb00cc8080400800b294ae50082720800fa1000fc48006080ebed000730801e080410b01a8c4806c0514940138095dc7b00001481e4082294500009c80ae080068507c39881264a4edc002608000490800185040f110052,
  0x8022630007cc80de080e7910027b0810c60dd8800a4080041901c490830a080032b010cd480e608004bd00a0f0813e08003cb053b34803c4cf9040040080b04100027c8002071c98004e0f3974000a6dd4a80066080356f00f0cc803027b28c011a08002dd23e578815e952fe4002808006110ab86480360800d870023d080840802e5708bc68802a08027c5049b6c80081478140012080007f0540e080b8022050030c08011c501fcc880bc080051b002c6081360840ceb00003c8062406150002a56831c001c080380501221c8042080067902682080aa037234005a11eb98009a66c5340068d403cc009c08001cf457ce4805e0812fc10002a081e80800107080013d06fc71000401fae8003c676b30004a080254b0030c4805a05bd1800be4bdfec003802dd64002e0801b2511bd40801e082245d00021c80aa0800a670018b0810c4f6ba8020a080008b08000d303663d01c4,
  0x9720cc02120800557003c0882a408000d308001250f6ab100aa08060cd000f44822208036310081388018080062f0026a8803a19c44c007e080038f420d98803882784801540800ef9133b008032080c3a700041c80280805bd5012894805608002bd00e0608028031bf0001208018fd0051b48066798ba00026080cf5f000f3480a67fae98002c080013908001eb045191000a080112732c93480020ad5e80016284d9c007a08267e50005388004084450f0002708096080025f20684480fc043ecc0170080425502bbdc831608001c90c5700804808027ef0013b08098080ff2b001e40815408165b90005b880f8083e3cf00039881440d29a0011e0a7ea4003208000e5014c8080480895e6f0000b08010080008908000c7108ed10018080673f00f420800c080071f2527c8800808024cb00128880420eff3c00100800641060f6c80b008002c50704cc8022341a300042080008b6fe06480a80814b8700116481280803c89002d4480040800fe90c34d4808c,
  0x2934000060588fc001a08012290fce00801c080032b2cde588006d99b24003208004c7043168802208006f70870cc8116080101f047338848cad39b00114080003508000c787d4f9000c08002a51ee050804c02296800ae01dd9c00660803b450041d080e07cdef00004d8fac8005a080067f0042b48006080044904573880600479b800121152cc001a04acf0004c0800fa701f45880060834d3b00030c800c131964001ad40140000c1478780004d7f5200042397bb40012630f7805e8080001f0d306880180ce4a8002426fbb0000801cb20002e0807edf0012cc803c0800a991d493c800881eecc002a080042700519880180708e80040097ecf30000188206080049341e6dc804808007ed001c248030085c3350001048016080031d171cf08006028464000208000c18da400801e080285d08113c803608cafe5000038803a03948c0114,
  0x80004906b2c8803c035010006c080036d114a6880205f45a800481b06b80054743180055c0dea0801260801d89009f3c8054080111522debc80662381880032080336b0022248016080226303ab48801e0804423001d34807e080312702cf4080b608001cd62f944801e1f55180018140288005a11db140054081e4d90001c4803408009c72378dc80803f32e400162341c80012080cc2b0017f4803c01ccbc00380f266c006a21cd9800326112dc004e0800eb9055928802a3dadec01bc5ac8bc03120f90380022080189d0068dc80060c2448004a0805c2f006b14814405b634014408083410028ac808436fb6c005e1c551001a031e730000a080325d012c848060080028700ae9c804a3cfdb8001c0801b59002370802a080141b17b35c802c0801f67085dbc802e080010d080043f03b4790012080157f00bfdc808c04b6340046,
  0x24871800140830367000190805808006df0bb320807e080009d08000ef5c4d450060080015d816bf480c608002a1115b78800208e0081000014801c204ec4002c0270f400a808016450c130480ea083054b0000e081c008001c903b3a081500800ec30207c080060801aad0019d4805a0800eed0033008036b10dec0054082692f0002ac8006080136d108ae080860da5b4001e08178030018e880068fc7ac000c0938d030000148096d37e58000412dec0001208028d505bf14802040193c0082067ba8018e0ba46db00000482b213ab8802be03772c001e549760001008031d500438080a82f9a300042bf661c008a08029e304a98880f808001f32808e881860800fd3078c9480340243cc002a05fa60003024e5800030082914d0001e080a207b98400140800de522cf3c80580ce5a400080809f2300076480420801dd7013cf0800a0262ec00380800241218a048052,
  0x808153001c3480180cca34001808138010023cc80400800af3036564805a02f5c800740807c070023b0800a022f14002002c36c005a029f680118080560f004c6880081ca788002e08001a32ce2fc8012c34b18001408005650a4e0080280800eb706a7d0803008002692e74308162080013d038de480741fb2ec01740802d9d00317c80fc0809af7000184848c0800af1004a4480040462cc0042080018d29eda08020169d60003a082109700018c80320800acf7e0188804208018b300fb8c80ee0802eeb007de8802a080003d0de444803022794c00d2113e50006e08411190004b4800a642a2000123800003926b5c80020b75d800d210000177e194c801689077800124d6e5c00480419340008d365dc00ca081357d00045080e0a920d00040084a6a70000308150084f49b00003080a401b21803180800c834533e88082080227f00669c80500800a214ef2a4802e,
  0x5f59a80012bea8340030025b0400040817e3700098480800801a7b005564802a01d1f8001e01c4cc0030080066500d034803408001070eb0748020050c2c004eb260180084075380005802a690018608aa833000024808a6e7f30003c080031d12f4f8802c0800269007360804608006df002f7c822208011d700f690805c0801147059ed8804e0802ea5071d7c801c08195a1000114801474be1c0006081fc7b000110801c0899bef0000188026080089b00427c800c02203c001e08005c997131880660802d430020a4811804488c00e00e6fa40154033a5c002a0c864000e0080b893001d00803cdbf38800121adba400a60801c2d003498820c08009f50191008016044d0c001a080016f08001b7009e210096916694001c878a9c012c0800833dcbb0480aa080aa47005710800a01d33400020800e57468778803a3068f400b6130ad80096,
  0x82c69f000348800219421c001e9f732800b27c9aac000c080002bdb192c808408000f100f2dc801e08018ad01f278804a08ba14005a09c09a5000010804803bb0000de081ba25000934802817148c00260478d8003a029b5c0084999bac0120080033b080048101473d02e40801c130033ac80160cf648007240488c0260089984017a064820017433fda8001608120770044948018d7d72c000608150f70001b080320f470c0004080007f08005510372fd40060924b4f000018805a3e112c00063ac6680050080002b0db808805211b37400120841a0d0000f08044089cc8004658257c001a92e5980006b40ab400ea028c1800d60800d8100de9c809c080044f01fc8c809e8e7158002e01eb3400480abdec000e084142b000160806c2f5f18005a2167fc01a2180c90057c08007d31ee3e88008,
  0x1bf58003408bbc870000908024108378000c2042700012080056500324c80380847a4d00003480460801835003ff0811c06a07803f6080036d0106cc802a18dc28007809dbc80162080538300827c8046080d481001ed8800e9be354005a871418004c035a3000600801a93011970803206c3dc008a0800097029de880247e6e30005e03ff24003e092b18001c08017e1253800802a0438cc0044080098525346c8010048834002c08043270081648010089427700011480720805227012f7880780b8638008a13f614011a05205005c02c1a900028080010f06c12080b408023bf06cc18806c08003ad01c560801a08075fb01529c804c01b81c004a08003fd0b1a0080341b57d8003e0583340060080188f003704801e4239a0000a02d1140024095154001a5b85b000640b5338000c080207d002730806c,
  0xcfb3000540809bcb0001d880060801a2f001984802208dcca9000018805608039a700f73483700566c401d00fa66401ce08004e1398d5080900800f0d0012b0802408003df5f12a8800668d83c010e08000e904d30080780813c75000230807008060cd009ed080260818f370002e4800a032af0000c0bee18001a080179f0040fc800a080059309f930800667debc00320813fed00100081c0080f30b003a80800c080098f00b8f88006080025f080028d019cbd005011056c001e08029d5007a80809a0802cad00078c8092098828500002880400802e1f02fb38803c0bb65000ea080baa300039c8482a0db28002a0846fb100007c802e080014b00e178804e948ad4002a08168110027d8804407e5f00024080138b001ac8806a080ef710012fc803208008ef2c047080a803286002b6080078b002f0480ba08007e1006780800e03c464003a03cff000c208bf72b0000a4801208511a900003880280800acf1b36488080,
  0x80d27f00228c81bc133bcc002c0803c0d01f62482080817ae90000e482041bda7c00ea080236b001da08012081e76f0015548002050e78001633d9ec0024080348b005154803e08151450000e88012080004f080007111ef0500de08736800a80802beb01d4e88022675e34001808062ad014bbc800e047df8003c09363e50000108006056834003c96780400482703440018084cff10000a4801015d254003e0803ca700f4d080821cc3ec052e94adf0001457d4c8009c080164502e4b080040800e8f003738800208242b30001f4809608001c900a348802a08000bf016a0c801c083bd8900003c80261e27a0000c15fbf8001e0802d8900206c8040080c8f9000b4c80380338ec00c07b8da4001e0834901000860802a08209c001802fb54004808005f300436c800a0802d4302bea880d228000052d96e4801208005d105c37080200800dff0c7e708016085b0c001a,
  0x80163d0028708064080230b0dd118801455daa000665644240058080f7cf00054c80e650cee8002a0804ecd000a3c802abc6b30002408129e300063880040800d551e7e60804e08274f9000ce4802a29f910005a084a00f000084805ab68c680044080082700e380800a047d9c0008a6ec1400780804819000d6480400804601018b1c83fc0800de702166c822e8fa8b800b608002e7007744816003228c0180243c3c000208ca2800040809e8100d1a0803c0802c5701ef488036703944004208092e700e5088014080bb43000130800608028d505e5c4801e080040700c3c880182e30b8002e080009d244e248026d381100084080f241000758800c3b44f000ba0817a350003bc804208019db006fc88100054768000c081dd9700018080120803b3901629c800e9958c00006080008b08000b5248c55002837c224008c02c70400540eef5400e40801615021e9c8160,
  0x83b61c01540cff24004408136b10004fc819c2b2354004e080ef6300018080c0080002b08000ef9ed0010134080025f08003d701a049003c107960004e08009f7006f7c8016abab78003cc24f60002408008e90ee5a8800c0800c91002580809e12428c019e080a6d50006c8813e1d7e14031e080340f004f708004080019103e0e8804403e6c0003634877c000aa7ba4000187a9f7000de2aa314006e082a48500066880520aa72400a8232b0c001e08054eb008b38803c341f70004e0400d4009c08349c00ae080045d0f64e0801ebba0c4005008157c1000124804664bee8000c099660004a0802a9d00073c80241647ac0004057714000e788ce000820800d4f0028ec80781bea3c001808003cb2720dc800803d61c00360800dcd001280808a080064d00c02c81c04f93a403846f7c8c02a20801b5905de208108,
  0x80dee3002de8807814b67800420294f4001808007b508365c801608269bd000f488030100003d1c51c880380bd368001e0801565000cdc80360d19f00006666824002406ef5c0010080007f36072c8036080068308008bd002d9100729ed17400d408084f100071c828e0800b5d05b5c880e40828d050001c080ee0232bc00d408007f7cc9a5480520946f8001a0403e4009a080391d00c1b0800ebfb5f400366e39c8002e818c94002a0800293074b088014080092f00bbd080a0257d30004e21330c00180892fe7000024819a080032901ae9081920806745001afc810032b11c00c00800e7175327c80480894b53000024800e081564f000a4080400806943003540802a080273500a0448056080004fa08ac082ca089d77100001c8042098c3ef000028800408005cbb9d4e081340842e63000038801eb10f6400460860c3d00003080122ce2b4004a080028702565880120800ec300667c8048,
  0x80003d23efa4803c080091d08af6c8014080032b004e8c802e080006509c300800634830c00981b8e7c000c10000833144ac80280800d5500e6ac805a7613b80248080045507680883ac5ea640014408017270eccb8804e0800bfb0c38ac801851f2c400240800269080051b00cbad00ae01d1d801280800665003868802a16661c000c08075d900ddd4801808052db006a24802a08020c5145078800a0800347024144802608000ef01647880608acb38000a08013d9007fd4801208000df01299080020ea06400068b07e001600fcea000140808a5f000c988006081202b001ad48016080982f001e0080201f6fc00058080049d08004b1007ad1004e52a7cc000e300208008e08029e300087c80560c5cb00208080010f4a4480800c080063d05ebd8878808000c708000d301ed4900040802e01000cf0802442f79800080802db3001268800a04a5d4005c1521ec001608000530c5a00800c1496e80008,
  0xdcc68002407d2e0003c08075a7004f9880500d66a8000c04a330007808000f12de600804e08010870146448004c1986c06a40d5164013e0801021021a4881425387c400da080546b000460803a25aa24002408059ff002de48068a8c5ec000a08052810014408024080069d0029e8801408000c5060490803c07c73800043d19d0003e37fc940028080044fa57cec800e0352580030081005100051880a208971a1000094801c0a0614001e080493d002eb0801408190d300123880484d009800d60801247326994813a585ed8001008011a701edf880600acb18005608049d3005d34837014777403a40802ccf002ad48034080122300c78c803021ac5c003809268c002e095550001a0801d41115d8c805e01c440004e08018d100cdec805c318d94003a0803f5f040c388062085778500008c800c68e324000ca1c74c0004,
  0x8003f1006c84800e08087f700f4a8806008062fb00093880b468074000120806c2b00517480520800dc90019c880080804a8f00171880600322e804e60813435000bbc855e080bdb300286080160804111004b248006080067f0cf738802a093b155000024806e04041800161fb9240038045c7c0030080e70d0003748024080166f02f1c480226f4b30001e080793f00186c800e11cd88000a08055c9006eac80024a8b400088080001f08007e109de9100180804a81003a8080502b082000180625d0002a17f32c010608001010140d086ba86c19c01aa080065b00340880304eb2980014146f000016080062f81b67c80020800ac12257f0804e0fe52400280811e6f00074480020800abd0d56a0801208000b501519480700816a9f000144800815c5fc0018080045da6a60c80720801a510027f8802a02400400c62b187800520803379064adc804e08af78000e08ae1a9000034800a,
  0x3f08c00100800ffb08cd54802c085dfc00060800dab00227880243c86e0004c080150b2c6898802a19f5cc0078080011b1fd5d4803205b6a0001c0800745019c08808408006cd0fbfa0808a08002ef033a2c808c580e44001836bcd400100800af1002c4c802a08053ab00945080022d82cc00b208225770006d8807e44225400028a9a58001ccb88f0010808040a90455a081b808016cf000bb080d822b2c0000408001cf080035b022bd9001a0269fc004c01d154027e080243d0048b083642124d80014080af6d001b80801c6d8ca800b40809c35009d20802001eaa0009041b480004c08000c10313f8800c0800043b037f0803e08024dd00109c807c44087400060800e8f016d70800e080094d189a4c805e0816b170010f88042027cb40002080460100a730801c080095f9745088042080f911000a2c804a0803c6b008e608046080abdd0072fc8042080709100f5708006,
  0x4d87ac00500800409031744802408031c7004c4c801006027c00080800bb9093adc803c08014b112a9c4802a080175d005b10803a0800b8d00170480a884e4b4008008805c900001c83480912f2d00001c802e05f2e00006080169317406c802a081f861001440807ab51fb4006a01d53800120804e0500087c801e4e5988000e0291a400125cfe1800fc517fa004620805975007ed4800608013df033770804e081de9f000494800403603c004443d08c00f4098e8c001808064090003cc800c01b95400120802209003f308024080232f003c18809c10000173380108012080161b0010d4809608000bf02d9c080660726b4001408006a100a244804e08284110001708006028c7c002208158e1000c6080562d120400100801b73004524800c05df9c00f608008510049b080980801d631c0520802a4509c400640ec91c059c095a53700002c80c002766401b0,
  0x8efe7300006080424ab1c4007408001fd05446c809c086f493000064835408009590bf714801c080049d151a1c808003f9ac00cc85964c00a2727600004c08009430412f880960807af9000384809673aaf0002a080016708001cf018ec502600804ed70010cc802208000e308001a301258900080ad8e8004608009ad2d4fa4807e1522e00068022b1000420fcbe400040a4f7c008c5ce10c012c08096cb0034c480fc05bd0c00c40805d4f001d4c80200800821250a8c801c08011f5000d5c802608010690a7f5080287dbbc000060801b3b05754c806008223af0000b4801808000b502a39c8042195b40006c08009fd1a593880b40801e2f00cf0080061fe354002c574ed4000420ab1c001a0800d2d00826080460661bc00c21284d0002a0800cf71138c4805808001e7080048b0159fd00420fde18027c05817003b4080008320bcf880068e8fe4001a148d78003a,
  0x807441010a048174a462ec019802295c0228085b4b700008480660802e7f062100800e09161fd000044801e0805e8b0223788072081b87500077c802e0831247000378801e080fbe900015c800e09ac10001208003fb07768c804e08018eb056e9082262f979c02b4073f3c0034365a0c004202adb00002080108500166c805808003c7080050900c0cd002a08698090000788002a8be040006077608000608144e9000484803613496000fc080208909d37881262d8f9c0226080118304c2f0805a08017ff02418c801a6dc978000408003550b44e0800e0800e350095148018083664700022c806a0800029080018d51eb8100060806c7301c38c80a8080c2b30096fc804e13c42800c20c7602d000004825624985802044bc8d0001e799e84001a7a7ca0001e0803f3d006754800608375d90000c880460801727007cec806823abe40094080e8750002c480501362ac00061884f80004,
  0x80160702ebb0801811c000023808000c7080015b37e6f100e00800199022f30801008008e145ebb0800c080968f0030d8802608048f7004aec80f40813373000a44809608001375899988054ac827000c8022c0000820802c5700fb34800e27446000a827e750003c4a21a80046080028d54ad9480364f78e0003808efd00058093900001808026c308fd3080060800be100471c80380c6bcc00c61d40b802a418d68000320802965006304805a080d081003ff881300808c81000a3880920806c1900c43480de026bd8017a53de74011a11440000b408004c70087c880041345b000380eae200048080016f05d490803a080015d080038b032dfd00d40800af101650480a6080032b063e88801e08018d902622c800c0800755cbaa5c8008059714002208000bf0c1c8080480800655a6a9108036967c5c001e01fea800865f5bbc0046c2bcb0005a08234710003cc80e4,
  0x2b83240104080727f002a44812c0a1178700001483780804b0b0010dc800a2f8308004808002330f9fd8802c7b1520002808000530db45080180281a000860801c8b0f6db4800a18480000201f064000222d636c003c080a4c3000a2c80180801e01021e7c801e09b088001a1a659c003c415c4c00360803373000e8080d016fda0028408007cf00221881de080028108005d10058bd000c080653900075c800608000b508c89880260802a2f02a2e480640709bc00841b8fdc039c080a931002d5480605b86b4008a08025d900a1108020040d300096080024b08002a10085ad000408214e100048c806e088f15300008080180803ee1001f10807e088c9950000c48006094fb2500002880120800a6708f5e480220868e1f0000608026170b9c003a5fd7e0001a057c340082080749b00f018809c0805cd1002490802c0800edb3963588378080d945000808805808008699c79f880260fed7c001e,
  0x32b24006a08000590800551079e01002a08013d908808c8006080011b080048103cf61000208370f7000064805220281800300885753000078800e08009c70182bc814a03c87800100dc1b8000e01ac2c00100800fe902187c802c0806c9b00046c807e0807b9b00e308819808000ad0aa1388034100001d08000292a4c21008a0800a930eec74800e711cb00048080191b1eb960803a0830b3f00009c8074352fe4002e0801d7b12f288802408002513f606080e0080fb4d000160809a0801025011f3485ae08000b5253750801e111f7c001608030910009a88012080135700665480240d602c00060800e9b115e30800e48818c00700800b030934a480180823a40012a93aa0002a3ccfcc000e08003ad2bea90800c06a9280018489358000a0817acd0018848332c1cf70001e08613bb000134803a08000670bdd80801e08002dd0723e48018080035b41e734800e080028d14f3f8800c080006b02bca0804e025b6400ac,
  0x89fbc00960b8420004e575434002a080033b094250806c01f7c800aedbaffc026204aef800440346700004034f68000e0ecddc0070124a1c0062182cd8000a080521f00339c80243e20d4001831314c0020096449700001482f808006830330cc83ba08197330005b88030080031d17d1c8800808000b3043cd88066628a9c00100803e650022bc80b0080283f0eb78c809c081de8700008c800a0800acf00357080660803ec5000a2c803e0805efd007b08800498a5a000560800833001b2c802208000df080011513d25100680800119067120800601ac4400480622640102db36800054023eb80016093453700000c809208005bf023ca8806403bc4003aa4f942c03c00823cd70004f4800410694400246ba65400241e2ed400560800a8b35e7d8801c080003b0965d080360843895000264803003087c00361eff480032,
  0x80786d000e38803a05682c01b0080024b022254805a080004f04b960804e08003550173c48014082a19900011c801803075400160800035080003b1d640100320c77240024691b1c002a080079f074500800c0829011000338800a080161300c00c80300809a0f000dec80aa2947600214080020901159883600800b29001f3881b20969f40006080166d003148800c08003d7d94590800408001b701a4d88006080004f08003a10371f5006811debc009c080e837001aa4801608016070857b8805c05df100118273780013206a4dc002c03b3ec000a4d781000080807bfd0002e080840806f3d0039e88004092b500020b2ba10003408012370074e8805a0813d1d001e9c805a08cb80003208004190135f480a635505000f2080008b0f2d8c81301abb3c018c3aed8c004808011ab0fac2c806208010c1001220807c8cffb8005612451c01060801b230fa3b081400800fa1001a508012,
  0x80332f00bf6c80100800a7f0c26c4803e08005fb2a184080120215b400961c5f10015608010790067fc83ba317c3001b60b5f9c01e6ce35a800ea03d1cc0016081e865000108801421293000405bb1b0006608031f70025bc804a084e2d10003d080461fbec4003011d4bc002408016db000aa4802a080293f00214880080800d2126b198804685f734002408079cf001dac806008002a5006b1c801e0800649034d288008167e28002e9bf814004e0800f6b1e7ce0808a080067901566c81221812f8052c0c8e50005ab0ed1c000606f9f000e403f5b8001e23e4c4001e0821c07000090804a08000fb01c52c802a08081bb001e9880580800977005dd88026020f44003008505810002b4808e083bfd70002d080780bdba0004a1177b40040039f54002a08027af009fd88002294c7c002e080387d00ed48802c080020b037180806c,
  0x803d79001254807225db0801049775d0002a080251903252480180806fb501c0f4800a11b6f8000c081e5bf0003c080080801d53013c308006080002b0800397073085002e5d5958009e26d8bc000a080283f0087d8801e09b1d6f00000c806003fccc001808005270c996c803207bf8800880745c802cad67a240552332160000c0ccaf8001a08138c70018d480420802cad01f210803c197d88002e0d9fbc001e08035c30012c0804a180aac002e08001b10575d08002080040f08005c900650d00244ce2fc000408087b300039c8026ada6b0001e05e45c008a13a32000c0080acd9003ca080040c3288002cdbf200000401f098003c679c8000120800e950a431c8126080141b03d230800806af000006274f1c00241472bc00240337340028050604000804b9f4001e54e2480018036118001e,
  0x7c11c002c01b9c4001e080943f00e9188018089ba31000098801c0800bfb0101d0800e2af84400280808cc50054b480243a85f4002c0710e4005408014b1087754802e080052f0ad82080f80c90700328080169f003de080624350f4023a080098904719880fc087024d0000508232080136904dde4802a2078b80050543ea8001c0857155000060803e080303b0004fc8082080801d0065a0800808569000701e0210000ea5ff94000a0802ff9025740803c0800c2f0a35d8805a2eba140020055e74003a134d60000c2b84c80020080a85f00b55880820800bb90038dc80440805ca70004c481da086644900003880222dfe7c0066080004f065dd882061241a402ca080100f132f08833c0819dab0000a08030aec5c00088085dac3000150803c3d3a58001a08009070898dc801608009f7002c5880060800371004b84801808003c788cc2c80120885087000078804e,
  0x8000b50941148046133ae8008603ba2c006a0b5d28018c0800d81002730805a37c9d4000e080041b03cb20804217d9c400220b6c28008408012b50c8af0801470a558003c02a85001fe0809c3500d9e48102117e9000b4080045dd419b884241995000032056bdc00220800469003ac8803c080042700702080060800f5b00183c801808000970328bc803c5baab4002a0802821001818803c2ff9a00024080015d70a058803cc3df200002061a2400846ef3bc003008c464001ca2fc24002608010b1074c908072022714009408002f902ca2481a40802383000a8c8032038e2801c63250d4010208006530103f880aa0e477c009609923802080801af321499881a40315f00048161a0000602ad140000204ceec000c8ddfe4002804e66c000608004c702479880a4080e8a5001d80800a,
  0x8198800de08023b10cb74c801201e8c800103edb280002051d4c001208001751b5b60802409a7d80030080442303e218802a08002590562f480460ebab802360802683006d4c81eaa91208000e08028d5050ecc8004080dbcd001314803c842ba4002008104090052948084be68bc00521200f001ac0800e35010688800c08002a508b8a0809cba0568001e1a38e4006c24941c0174080611b00058c813edc62b000060802b4f004a84802208008e10164a080200802fdd0537a080340800a8100d3088020052078005e034a04001e08021fb002a00803608006b900a8cc80b40b3994003c0801ae30017f480060229c80054080151f24ed008110044ce0029e0813e310011dc826a080019904587080023c226c00a60802987000780808a080565d0131348032a99738004208081c7000bec806439e1b4003c08001c9009c6c8024080087107326c8044,
  0x803d03003554805a0803ebf0016488006080bcab0025ac81e6081364900041080222ea91c00140811fed0004e482b80541dc00340c1ddc002001d014000a0816a750013f880243448b0002a080051b0220d4801a0802fc30026f880400815dd900064880300fbfb800208e78b80024dae4c0005e6b31fc008c0b614c003a0819559000168808cb4f0a0004621f9e400f2024eb0000ade297c01b008025d900b6348006080df5b0008708062d25e5400dc085047d0003b4802c0800e8718481c80100800d8d03bd3c80783cf63c010e0837f93000150824e29ffec048a0800c1106cfc0803667161c001a0801c550ac3a0801235b5ac0036034f70001c080fa5b005898801412f9d0001608004550066b4803815b14c000a0d8000004a0c202c003c07e37c00100803a51017934801853e494002026c194004e,
  0x4bab90002c080018508002e7044d29003a08016d30106d4807e08011810015a8804a1024ac0052bd36f000380800049080015b3c2e41001c0800f474118b8801e0bad440024080019902ef5c80686f1d6c005a0819dd7000f80813608000ef03f7bc80020800e9b4b52d0800c084bbcf000088801c08112550030c0801ebe968c006c082075900018c8024080011b02112c808c132034029a080cd25000de881021e7414006a08046030014408036086bba900006c803c08006cd0efcc482360815bb10002b082d4080003b4f97b8800c08006a3c1ed5080180df500000e0800223080031d0129a500c0080dd17000104801c2f249400381066dc00040804ed7003c2480322c0690000a083385f000054800c08008510059c4803c0878ac900012c802608000f1080010101bbe1007008001c10800359023281000c0801e2b001188803c03cc9000261925bc0064080020b080026b02d99d01d008003d7006794801c0bb95c006c0801d8900102c824608006f10037e08182,
  0x1b368006c08153e3000310815c080045d00c698808201d5ec000c03bdcc002a082e015000b2880141c82e0007e0801f51009fc4800a08001f320ed10800c0809aff002e98800c1eebe0009209cca93000014809601e3700118080037703be20812c03eaa8000e086390d00022c8042080010f1e01b8800c0800607006eb081a2085908f000294806608026050006c0808c1ccd1802dc221110011454fcb800040393c0008a08067e5002a3c8042080415900088880ba081c97f0004bc801403a49c007eae8cb000ae08017e101798c804601df28001a0800313080064d00bedd00221cfe90006c08075d10005b88008063d5803609796a80040083bb430000a8802c08002330bbe50808e19f07400420800685002df080180328e000720800e09005394803608002b309f7b0802a297114000e0814d850003a0808e0800d2d051aa4805a0800b150c003080f8434a2001d8,
  0xc6564000603e2200010a2616bc037608058ff00690080260880a5300010c82fa080015d00c440804039b4c0019a3c2a4c000a5be408004e059dcc00082062b40058036b34000e08022ed0224808012080026508003ad01afa500ac08018eb015a1480f6215b680048772ab8002a0800aab005fc4800cd552a400320801a35008b78801e0e44cc0030088ea9b00004c80be047b20026c262508026e080026b00758480240800425006c84802c08ad64d000034800608001079223408078080046901a9f081180803095009ba0829c0b1118008e2229b4002c3d8554014a03e4a0001c0802b6f0059e88080030278003408027a7064ec080663c710400382e84ac00b808092c5010f7480380812ef50018c48016aa3b680014080059518d2708064044088009e08022030219448082080007108000df09d4b9006e36868401a20800a579acfc880b0,
  0x9fb16d00000c80508df03400d2081f693000f98822c6058e00038045a100028080059500d0208014080028303347880169dd97c004e080006b0800095112fb100480af560000c08052a5001038802c091906b00001080220801b590101ac803802f2e4002e080556301e12080420a90ec006e0802db300064082520d097c0054b760d403b81dc784003c080429d0023dc800c08418db0002c480980aa314009408052130108b480384cb0f400066f0e600024080092f2d7328808408cef0000a080245f0006fc803802018c001e080065b00731080040220f8001e0816f13000b4c804e080aa5d00069080800801eef003f5080420806ca1000cdc807e0804c070018b0809a0801349001f1480680800647006fec802209bc5b7000018803c0823b790003f0801401b338003c08000a3080013318d81100060800dcd0094cc800c874d6c00b2080574d000d0880ba1df3f4000e0804561002db8807c,
  0x1ce1d4004e0800251015c00801404c2080028080035904b76880380800fad002a9880181c5448001e09b6ff100001c807e1ee590003a21335400a26f90d800566efb04008e08004810442b08026080010d033874802a3bad70003404897804340800abd4dd64080dc0801e951777f8800208562030000a480420689800010080004f080011b17f6a10036080b8b7000bac8006d291980044080028d5c366080600800db7021320800606803c004e08037c903620881240806703000b7080d80294000228cb4570009c08009f52cd8b8803813cc580004080006d08007cf02be010018085232b00021080240201a8000e028abc006c080cb4001210627000ac0c1368002c13e4c0004e45caac00782adf0402b0292b9c02a80944bc00a2576f400006144f04004c08021590008f4803c15e0ac0018080144d017694803c,
  0x80040706089880520801c4b11fd6c80068bfb7801340800c2f0156a081da0bddf4024c0857f550000dc801608016bd131928803c024570007e0802c4100f9b4807e08000fb223d88806c05d360003c04de3800440802a83066260801684a2e4001211e590004a080152900262c803c2814ac006010000471f870480040800c25182064803c033b64009016d0f4000cdc1d2401020801a0500bf588114080022d00a02080a808003010af77080440801af3005fc880720e993c007c0801697000dec80d4b67bb4006608001c967253881f604616400b408018ad000a2c80440805bf10002cc800c080c34f0002d4800608041e700084880040803623025110806e01aa3401120804f87000d5083020fcb9c0040d3bedc00320802335007f8880304c18780004082e8c1000060804e23e9ec004245fe4000f2080e6bd000f8c81240971040048080b713001a6482f4,
  0x83e380014313bd000720800acf001afc80100467c4000e7cee90000cc980a80028080a6df0051d8810a5ba7d4048c47375c00046fa9a4003c0800c31235b9c800c08006230f5a3c806208155150001008084080280300098880120812f4f00052480644e03b400a21fb648002618394c004208147050013a880040800407014490807e0f66fc003008155f30003548002b3eff0002e080114507c34480442546d402d408709970000e480780800a3900980480780804fa900ce64804408005f311cccc8094080016f00d6a4800e1e558800423ee55c00344ceb04012c0805c0f00684c80bc06c1340142049098000803d7d80042d15004007c0805f6501c38c80e60801675021040801608001b74b873c801208003970d8e1080743e0d58006c023b3000a24ca56403124c2fe8000c0800b29001d90802e557afc000e,
  0x99673800cebc24fc000c0808243011ef4805a0815d490005508022080011908001751c36150062080471700294880d0080035b00a758806606329400022319b800400800c0702d918805608008f9b927e480b20807295000318805a0800557044d3c80086b4c5c0030080ee4f003de480280222b4001a080003b0d2ee080fa08005b302c814801e031230003c080db25000468801e08002d70800509011e5d0092094d56300002880120d6544000c080008908001c104c1e50036080b1a90004708178080010d01ef0083c20c5f5c0424319b3c00020d5f1000060a21ac000a08004a903147080442a4a780060080058f08648880580802e97008cb8801a05d10c00e868d68400120800f07002070803c080524b0216a880204bf488004808000c108003d108a7d900640800d8706c1e080440811e4b0002f8800c08018c1001240808e0958e2b00000c801e0800137030c48803c2cdcf0007808006850022808146080bc030026fc81de,
  0x800841004c50801408010a5364bf8803008002f902e468801608001eb02dbc4801a028c5800040801c090923a0801a6a32a4001e068a1000120e9a14001608002410079e0802a177e64000619af40001808005db009810804408049df00ab688246055544026805586c00a2080080f004d58803c080008b08003f101c2f1004e080044300c4d4801819dde4003c080162500822c801a3f9578001008013df00cb288044080018d00ca70803401ca88000608767e700003c801408032cb08861c8046020d78001e08003ad16c344805c0453f40078080020905f84c824a02469000ba080014b080bbc80860603500040288510007e02e9bc00240800f17001074803006e40c005c02d59c002eb813e8002c3054e000063afa5c001e3b5df8001608021b5003aec80502b81ac003a08000ad8225588044080a4ed000dd081e404db080348,
  0xa237b000d808000430610808066070b6c003208793a5000070804cbd35e8003e02cf9c005810cc2c0036080026b484260836201ccfc00a20800b15994c8880f408fc45d0000308206021f64003a24531000fe0451fc00600800a4901db3c8018c4153400061cb218000c080014b1cc160802a08024af024014801e080392f001610802e0381e4001434867c00280800e8f01f194802c01ea0400120806a3d001ac080240800185080035f0094a900060808587000c7c801e08006d30034908064059b08005002ecb80004080efad000240801a0a0ebc00960803cdd05a9e0806405c5c8008a0803bc30012b4803008000e502529c809678403803006ed64802e401ab10002a080158303d52c8046194790000808003d1003c40803c080040900ff68800608004ff0b337480780815fd900129484361505a00020080cc910048a080100f69000018,
  0x8006d9de2aec801808002770152bc8018b029cc009a080016f080025f00de19003204bd540010080007f024d1480960806109008e3881ee064c7c0406080000b2a348080ce08b274006a08030bf000db0802408104e700331880540803c4f007f2080aa054c9400126acc18004c0801d1b0ac2308002083e2a30001cc803a0805ced0054a8806e0df5dc0024080189d00270481c0080033d0df9a4800c081b4690001bc804206d4e8004408071c3000790801008000c51c21b08006042dec0008080116300a88c802a08012230132408012093944017208002cf0b16d8807e08159b300015c800678d6b0008008013190168d08450144f7001920800551011674801c080e363000b4c80320238100046066a1400300800b93001af4803c37e27c00180874e1500009c80120818f9b002778800c08003a108003cb007e01003822f510001c08000e503e4d8805008008337f83b8802408015f7082db0800a085b8910000548096,
  0x82b53b00007880900b34a800320802ed30009ac804266d00000040e7918007e080035b05b0a4806841b98400c608033fd00446082fa094b8c000a0800aed00199880605397d80014351dd0009a02df9c01402637c4028e0800f7f0561208028085546b000030806608001c962affc806c08029bf004314805c5aaa1400d0027444001821e8ec004e0800115037c088008088314d0000388028080045d35fce88056090427900001c802e080187d061da0801820cc10001a047054008e020fa000620804f7503dc3480dc080007f03573c80c00830f8f00015c826c08f2c403042e95cc001202ffa0001213d454003c08026b3086c7c8020429a24003c1d55f4003009eb9c0046080019108c0a0812c080040f1028b880a218e2ec001401d5840042148358004c0800e0900174080f80800295005ef080060879a4000c,
  0x8126590004188028329778001e086c4af0000cc80322117980042080476f003644808e27166800b6a24aec0064862cbc007e10ad4800cc18ad10042032277000380800115022ea08006210aac002a080004908000f11c9401000626d43400d84e440c0040082d17f00006c8006021ca8043e0e08bc00a2080011900ca6880083a90a800121e926c00063e4b48003c0800d2d00bd408006de2b640022080236b00f930800ec1b2b400360888445000098808a0d5ee4001c08002950494648060a628dc0024083c97100012c80963c07f802ba0b495c00c44177a4001a080102b0026988004281b50000e0800acf8ad024800c08002bd05440c8066406070013c02b96800542ebe70015208082df00a7e480040dad0c002c0452e4002808017e909e484805c08001b1052184803c081c7ef001b1c8082,
  0x811b550046c4803a0800065080006b0268b1004408133c700011880ee028224000603c0600024080559700034880980803491000e9880480800f25025258801008000c702eab8806e0493f4019c080098900813c840203bfa0001e0800ae71ae164829a08e96cb000030802608005d1002f8c80a80800ab50038cc801ea81c18008e25a304001a0da3c800ea0803e0500a7748034180cfc00063285c000a808017cb005490801a08001c900a18c800408001a505ae6480366e5188002008017950033f88012080314b00550c80940807ce500030c80b64d86f0001e0803d2d003bcc80600eff0c01140802135004ce482d00a4e94001280f2d800820801b250045e4815208002e70079408078094b100118100fe0001808646750000308038080074f00dc0082020f870c00081f69ac003c0808eb10011d4808408018550047bc804ebf9dd0001c031d58000c31f680008c,
  0x800607041220808063c7a0015a07491c0060080c7ff00017480120817cad0000a8806e0e91140010080251300bab4802034ca9c001808013191aad7c8006080040907d0f080120801f750050a4804008006550159e4801e9a2ab0007e3a39440024103134005411a5f40188081131d0003d4806c08070870180a4811e08035a10685e080740804c57004178803c08002812e2700805e080534100a56c85d808001c9024f7c812008001070119b48060083074001c30a104000808000d308a4e4802802c6dc000e08000bf1142e0802807cc5000120826f65000414800204c2c80058327858003027df080012080033b00e18480062dd2180014080085902ab00802208391850001d48006089195d00003080b4080006108000a7037a89003635b71c008417055c00f80801a7d000d04801008001b108a8c48038080015d0aa5dc80360b0a08007c081b343001c5080380802e1f063580801e,
  0x801549000d14808008025ab0015ec80160801d21117660806808002e7934190800408dfc1500001880f8066b980028030d68003208cdacf000014802224b520000e092b47900003480160802239007d2880140804937031ab0811840218000720800185080026900a0bd07585dfc7400101d1744005408005812c3f7c80fe08004a90de9e8804c08006492d2f70804e07331400141cdc74002e080507101a850802a083131b00012c802602c0f000c00462d0002808004fd07cb00800c028c68001e080253d0090b480120800fa70e2248802608e3fc005a0837dbf0001a880240800119035ec0801c2196d80050b246a8005a080348102823480120800a13004b508016080a175000594803808032350135dc800a080a8c1007ce0801e08001e7015a44803c080031321e78480500826add0004ac808408263ff000064802808001a300cb3483a40801b910145f4800608979e700002080880800287006b10815e26776402da,
  0x8059170004ec802a080009d378510808a08006490739ec80da04c498003408015f7011ee0808008025f7023420839a080368f00e844804408000c1080010d02a3d5001e81dc280004080186700a0e080081b9310001c0802ba9023ce8800e09b084003c08060bf00070c81420800139049f8080b0cfefe0007c2b4d180090080aa59000f18800c0800223010ef0802a08001cd008c4c800c09703e300000c80120508e0001a080026901ee14800c0b494c012653a4b8001c0800265040530802673814c001648a818006008062fb01e0a8802c08001a517450083588fd5d002f00809b930027b082820b45cc01500803a1f00589c80c00670ac000c0800be1157684800a0800167170a60806e080115f048bec80280800679153f0c805a081d747000cc0800c60ec2800540800101014580803c088242d000048800c0801fe7032370800808064f70044e080100428400036099f9c002008011270947148004,
  0x8004cd003b6080340897445000018802423c550005a06200400ce0800595002de0804e0457e40078080082300267480fa4b2fa0021808001f39e46b0804008001b18087108066080023b1b3e04800e7f6f5800ea0804bad013fb4803c081b3ad000a1c811e080050b1209008264080034701f068802608305030001fc804201c6b800be05aeac0024080020908002c5028b55004802e17c000808019a311784480a807895c00be08004d50084d883fe2f15fc000a0244c8002a0804e850017f4803c0801e6d002994801a08004e1cd319880a6024864003c0818ccd0002c4803217dd0000061520fc000c08026b3000904803a08002ab3801a88050080004f053bd8809a0cf5ac00420800b8d1e6810813a765c0400d00848ec50000548020080067900a86480d2080dac3001cb8800a15b574001e08032f3005bf8805001b068004c0803ca701239080540807af900e59880240820843000960801e,
  0x80615500f240821c080052f07c728822a1044940030080118d0f16e4804624f4c8002a08001eb02beb4803e0867c4f0000e8805a080521f000344805408017ff0067c480222069b8002059939800180807f31000bd882160800e0900290c824008006fb012e2c802e2e48e00030080022302688080de0800a7b2cb2b4806e08009a90941a8804c08002813e46308018080ac270007e0812208c55c7000034807825d09c01661dc760017c0800b030130488096080d9f100031c80821bf9a8001a47672c005a01d270004c03b0b8001808008ef0dfd88806e03406400180808d29010eec80282786f4000ca5d92c001e4dc98800720a6b54001a08799b7000080836a46308c014c080975d00724c803008028d5019fcc80880805827004ecc804208046cf0351608002080480b000914801c08006f101a8ec802008001cd08002a504c00d00460800c610022f880320807f79002d5c803a080099b814d408050,
  0xedc9c00180804e9b000c9c803206f84800240803c010009b080047704d8004a080346900aff48006058ce80046080364f048084804e052e6000606634e0000283f75c0016080046370e690806c080738d0080e880020804cfd00a8a4800c0985240102046198006c080008b01efa081742f45980084083a1c30004f080be0805e1300fb348078080033d00a46480d80716c4052aad5640003045a060008408011fb06b1c8808208c59e7000054801a0818895000520800603476c00420815aa5002530803a080017f1202c4804a091a08000a485b44004208006fdbd05d0802a0554c40080080038f004a0c80067fe190001c029d18002408199070003f080540800757327a38824e38ea5401060800611009b40801a6e80ac000a0805449003c7880300823bd50006a880140db910002403a6a80006080032b1de0ac807c080162500d86c8072,
  0x80081502c91c8008084de490003ac8040028e0c00ae2717e80054080018d08001990124e1051c080ad53000168800808014e703b098800408002f94dc550801408003551e34e8803008ac28002a080094d00c2bc802a08028f7004d20805408001e708004cf007c29002a08018b30646f480120800f31115880808e021e1c001405a94c001e0e0b000040080a7d100378080d808006a1019b9080082456c000181d12b0006a08035d500045c802c084fc7b0003c48028080008391803c805c08000b50800599022dfd005a0806065000a888072845dc4003c0800bcb0025048036340ba0001e0800407241cfc801204bc80001c09d17cd000018801a05d95c00780800f0701a4d480600212b40030cdeeec000408b75ef0000248012057468000e0840787000074806c042e0c011e03a0c802cc3491f001f0722310005c08009430a961881140806cfd000610807208118210005e48292080002b080004905c239001e,
  0x94638900000c80f8080003d0800061067805001208024cb0208d0802e0800329026ea48042521610004e12f6fc00ba60ee20003008002410633c080245e0698001e080118d1a5fec800c08001d3206f348026083b0750000e880780800883007898801803777800128f947c007805846c002a08021b5001210801c08a84730000788048050ec8006608011f5463e0c805a080c853000378801202991c003c080041b0780e481820803631000e08818a0801843057cb4810a0625400466080187104c974801808096a10009e48036080089f01c42880200875119000088800a0e89ec001e080035f0074e8808a08002a100b37cc098080013708002590d7ffd000608010b10d01d88076c5a4d4003808006470087348022080296f00f0a8802a0814a2b00102c802008060370003dc80880a0aaaf00000c8002081070f0003708078080068301a5408016081059d004584807402f3fc009a08d438023a081a77d000fe4812004ac040048,
  0x800d2d32f148800e0804c1500859c807045063c002008673df00005c8042cb6e5800900c33c8000c0800fa1002fb0801c0800e5907cf98803e0393a400460800c832d6a5080140816e41002b2880060e257c00be080006515bb20800c05e93803aa089a9e50000dc801608017631db7888044099340028c58f3f8002ab0b94400080800abd0546c4806008008db069db48042754480034cbbc578000c321db00026105d1c001608000a71b2bc8800208e8a400521793d000b0080385f006d108030080002f0a7050801e06433c001608001910a2a0880b60800a7500d6b482d0348d9c006a08003a119ab08800c01cc50004808000ad0bbb0080600823fb10000c080660a0a6400260803a51001d78801e3ecabc012c0d966c000408d7f0b00002480483c3bac00c23237e800d80ef018027608197b10000ec800a0425580012,
  0x31fb90030c9f1f3800060801499004ee4810408220a500007c8022080004308001c90c930100020807ba1005174807e0b1800000c080095f09d6888408085607d000068806a0801091000e4c804a0800b0302ac70802e080136d0104dc802608057070097e880460251dc0042080708700040880121cc2840012089670003c0f65b800722039ac00900802d49049c5c800208072ef00b630813608045e300954c814008008150091b4811208008bd054a20818e085f5990000f4805a08013450f61908078036e6000100800397031e00801e08041cb00315c80480807825000384800c08010c900f15c801a08006bb0182f88034971580000e7e9a9c0040043974002a08161d70000f08018028da00006080001739365480080801253002584803c9b8a240438094d740474159e8c006ab729a00042081c24f000384804e0800da3001980800e06fe6c004c08635b90001ec803c0844c3500027c8006,
  0x80144523fb2080300771000032080006d1c8554808408a4bab00007c800a08000fb0811808020080566b0011c0815a02ad8c040802d36c001e0342c0000c081972f0006a8803c5b0d70001a29a89c00120800e27001eb8800c08300df000140802a06a4540058d4853c0156082c94100033082a608001a520196c808c2466d4002806cda4000e0801549004e40803c080158300a08880180800b89005998802403fc1000220adea4005c080dc510001cc800a01a0400032a8311c001248f6580018081967500042881c008000ad08001df03bad901b6032a9c01c803aecc000e102ef0003608122e70002d48012080011b08d5e0801805c750001c04a238003e080e7910005d4803a307098000208cac13000044805e080373f00481880563b0b94002408008bd00526c804e031fb80024044630014408013ff000c68806a06405c0012,
  0x97c21c0004080f01f005184803e08001df00abe08072080634f0093ac805a08052ab001fd880420801c2d0486d4805408006f16c86748028080968f00042c80600803bad001e3c805403e784004e024b88000842f1a8003001b8f8000608026f500302c80240801ab90f9e0c8016080163d001e48801a081db15000b7480783ea17c00de0801bd101803883b4080232f000d3081440800f5b232b8883d208001b703931480160bf8f8000602115c000611dae00018080018d08006c500b3d1002c080009d123e38804ebff66c00346a526400740cdaec00103fae9c000608014cb0b5e0080360800b5707f7ac801808007d3a1ebe4802a0812d0d0000f08084165b5800320801a17009ae4804c042174000c0800db7183abc80363e4f780018089ea41000018800e080032b0719848030080c347008f84808e080013700bac080d8080042700b5b082f012f07000dc08016b50063d88008279f680004,
  0x2c808009e0802af101aac48036320f600060081dce1000ee0801e8f3c44002e29c56800bc0fecf001ce33bbb400407c21d4001808fc4cf000024801e08082850001c8800c4ed53000380800c83009c4080d2080052700c88c80641e2cc400aa08054d1030980853e08001cf00c45c800608015111dcaa8803c080021d01308080723dac9400260801003057df08012080003d2c2544809c08058df00c05c8010021a5c004408016390c587c80108357dc00261f88e0003c080226300c5488058080003508001755c3d49010e0809de70001a4803c08073df0008ac80a40814def0009f4801e08000c108000d318cee1001e02fc0c006436c3b4004a01e71800780802683003d48800a04d94c00600800e595ed7cc808602a51800180800dcd0042c881540800b6f004fe0810e080dea700026481920800f25016e6083c0080007f113ca080ae080b46b00438c804a0e2e70002e0f31440038,
  0x80318c00c6c65ed80046082b4390002348182049838050408006b9118970801e0801139003914801c3080f4001e080098f007620803073908000b6080150b0028dc80040801f9107758c8042080069d064c08808408000a707db80801e080219500b76c802a08005031e411081281f73e0002a082c1a700016480100804e0b000954801808043f10010bc8060c23f7c003c2f652c000203584000161830fc003c0806251007e9c80420800bc35c482880200822df5001108803408001070800649019cb1005c035b28008a2f341c0016097c1e3000018803c08079ab00b8808086075eec0016080f925000258805408153c5002a60809c0807d8d004a8881dab356a400141d57bc034c01de14004a082f5a5000160830a084656d00003c800207cd68008206c84c000208024bb000940802235123400b01a7c4c00060800d690a1b308028083adb70003c080260811365004e4c8016,
  0x8012310ad2c880ea0800cf14a3ab48114080092f03348c805c088db402567657c8029c435f7000ba01aca400108990f40008910a5c02d0052574001804832c00662b7ab00036080001f2618a480100220a4006c08001bb00de548006740c400060363000003208091450001fc8010ca9be4002c8015a4003c080416b0223fc805a08002e7069158802e08001a50211ec8072c29bc800720805cf9007bcc805433a7f4001e080f45500039080e408003fb219288802a08000d3061c44800208009890095f080044daca800780cbf2803740802333012dd08028080cff10034e0807a0b054c00360c70c0006a28ae2c0036080144d199e008050cc7660002a0804963004204809601fd6000120e3e0c0078080013302f61480225dbb98002408078d300d7408054080006d06e5f88048080bb4f0003188044080909d0003808066,
  0x804e8500e5ac80280800cb95aa314802a0800061699df8802c08000b5080010702bf01001288a8fc001601ecf0001808000df0445808006070b9c00920dca500016080080f009714800608001bb035aa880540800bf5009b70817a06246c008608017e101ac30806a0800e9b2f5d64806208003fb006578810809f05800342797200062033cbc004624e8b0003009213000f22b45ac003408184a900015c8074075634006408007ed01cd7c812008009e321a1dc812e080358f00129883cc08000132f3380803008005030387208016070794003e0800f5300de6880101c84c8004408072d9000ef0800c0806ca102136880400ae8e800260858eef00013480280438e4010e0813c79002280802404e3a80032080006b08000e30224cd000608008cb7076f8800408003c74feb408060080003b080033508d60100725cc94c006819310c002e0802291059af080480800e6b0010e081260826d8f00054c8006,
  0x8012d107c19881da81069400a00f7a4c00020800cb90081d08028a3adc000622834cc000c0f919c003a2e1910002408021c701b138801a0802ce100056c804001c56c0092080098f001d90801c59650800e40800b03027c908044080371b00adc882d608006a11c6c4c810c080052900f59480601691dc002013edcc0046197148001e0801073005424804e8019600114d438c802120c4263f0000048022100003d2dea3080aa080233500f85480e2023a4800140b13d0007e11a56c000c368a0400420823e430003b880880800269080029501bfd9003c082069b00015080180803b8106ed00803c0801307001458805408001c1080045d0142e1000c8caf180044084c1b9000340803a01d2a4002c6d7d3400060802ea5003b38802a03a10c00b25318d000c820896000700858dab00024081701720a0017401c3e803ac63b5e00092,
  0x5e95380042050ac4000a0804219001e908036080010f0800125026d9d000c08001fd09f20480d20801b23002c8880182e8f180054096630002c023968000c47da0000240229e800780800259ba696881ec20b490019808005d1019dc08118080006b322710811009d24dd0000108198210ac000a048b70000f808009c723bf308138080023b13d620805e1377e4001e0a8d08001808002dd004f98807426fb90003a4578cc002a0811183005418807805d4680054080037703d830803808011812b6e40803c142e8800401e46380078734aa8000603eb2c00a46af45c015014000c02020800e7d00792080380466d000b408003cb579c3880040800277114c00804208002a500ce64803c0800d8b2ca15c813a08094010031f080901f6d300028080f13700216080066e0a2400244d2adc0060084c72d0002948014080205f0064b4822e,
  0x80cd25000540809222c6ac012ca9d18c019e02fe8801a4031dc00030080b119004f608084085158d00027882640801d870964f0801c0800191153fa8806c138300001e080028306b544801e080161900c19880800809caf0076d880280f8d78003c0842ef300024080027cc504007c69c0b4004e1dee48000c080abf100441080720801feb000aa48020431b2401bc08013f902eed481c0080af4f0006fc80480800e4b77c304802c087b7b100005c80ac34c614000c1cc6d4003e08002bd34d620801008000ad08000fb023a0100080800493028cf0802e0d95b4009e080006b080007104cd99002e11c67c00a20802a5f039918803208057a90005148070080582d00a6ec85247c546c019001f1c40038335e7c006c024134000a080112d033a5080980b2d80003a08005c900d68c80de0800cb5360cf080140800257080035f0180e9002228cbcc0048c3f1a4001808002410099e4800e,
  0x80076d026c9480845806ec004e080048b07acb880380dc0d80010c2c388005c0800ec300cdd0802408012cd1117a880220801499001f8c80080809ebf005e9c80580800bcf09587480380be1840018080038b005bfc80460800b8d1583e8803e080029510390c802a0800ae703c35880de0c8bbf7000004803608000fb1f9fc0800a0a890c00140c7c5c300000480ea8a68b0004c08005b305455880901f108800aa080d73f00070c8006080007f02b028800a0800eb74cef0c80021b5a800048025910006a065ebc001a0801741005f6886fa08008c30024cc80180800949001d34802c11ae3c000ccc5984000a0806e810012c0800e9feedc00460be3f800120800d810cbb4480980803bcb02ef0c802e29fec8019404ff4000180804061003fd0801008f231500003080a808002f50328e08020a0fb20004008019490011a08038080170f0b16d0801e080667300857c80060be2f80034,
  0x3f5cd80040c17928002a15f9b4000c081d61d0010ec80aa2ba19801e60801a230012dc818005296c02da080008b042eb882006a3b5800220333cc00063ea2b8000608004bd40c02c804e080025f0098a08020989860002a0800ffd08feac802a16ee98005415475000c0080003d0496108004081117900073880420800ae702b05c801808465e300048c80ea080240505a1808132080016f07938c80d2080065517a1f8800e080029303346c803408011c3416cac805030370c01cc3abd440002080260b01fa38802e1136dc007208001d308006d9010fc901820807eeb00a2ac802e03c1c8006840ce880054080100f1a34e0803cbd2ff800668e74ec001208add800ee080d7090001a48156081aa73000330801a0802f7d010aec8072080100305d398800c20158000600800265080040901ff410004080bb2d0001c8819e0509dc025e0800ed10057c082400800a8b1836c08012,
  0x80108529632c8012080116f001bf8801608011ef0081fc804e0cd050000c0bb338006c08002510800277026ca1005a08ff91700003c80da360d8800a0083ec750001988194092c241000010838408003f10a9f58806ac9597c0014080118104c394801608002dd6820e0801e08230bf001284801e2c0ad800363603b4000802a4940058086852d0001a4806e03f520003c080285b0006b8802a1e4b1c0034084483300009c807402d94c004e09d7e1d0000088016080008306ed0c800c0902ac0044080207d057f1c80221ee65800380800acf0854f884e608001851db28c803c08362c000a085bddb00015080422df99c00308ed3dc0002080108701bff8800a1cec2400300a3a4c000c08004a9369084801e08004e1065d608036080033d05223c800e089ab800b408015251502f080106447f00024a16d78004808003050800455013909002a083f27500044480a808025970916bc803e,
  0x82bfd30009a080340801bef0015188062045aac00160801d0900b0b881b0022968003c08053fb0011708062bf37a40018032414006c080585500703480300374ec000c020cfc00fa080406701fde8806e0801f4900160c825e0800623007960802808006110042f08018081a6c9000720802ad1ebcc007208022670012d88014080051b080058f0038c1002a050014002a0800a49002368801c08009e30a46a0800299aa6c005a08004ff03e4e8808e307d4c0026231bc000e4080001f080007f1defe902260801951253b5481f4453cc4003a0932161000030802a0801565000d5c815e0802615001540841408062e9002048801807dfd8000a0f933c000c0801f67107a0c806808054b3000d7c80401bf4bc002c0280fc00342afb6400600800e210dd5a48054094c32100000c800806552400dc0803acd005cdc801e2e07400026765a0c00120813c0d0001f0800405857800e6,
  0x8019ed0022d480c217a91005ce13d37c006827182c000a08003710107d0800608038e1001c2c804211ade0001208003b3004794804e063420003c08024df00142880020d63ac000608378fd0002c8801e099011b00001c807e080055d011aa0801002cc4000621a20e4001e33e2c0000c0258c80040080071302ac488038080b23f00174880e4133a500064b16618002c02e2d0011e041364026c13d00c00b40800ec305cf3c801e17be68002e080134325115480600722f4003643ed500050062e1000c408005f30233e8802a08003d7018744809e0801979169018807672e5a4010a6eba78022c0803e77000780800c080031d12ed18802608066eb0128cc80160afdd0000208015cd16f754804c33057c002c03d3e400b8080507703594c800c08004194762ec802c080065500f734801e08011d72ba9e080e205ee84027e,
  0x8000fb03fe1083c8080c3250004608136da703c0032052490003c0e13e800344440f000140800cbb01bdd8801c08001af04da308018081a7f1000120801408057770166b880a60b2f5c005c17fadc0024b0b84c000a08011c30c832880560f98d4001008000a708002a50a5bf500480801ad700b3f4804408017e900134c81300800d2d04b33c807408006f794fad480cc080224004e082247b000478801c080107b322f80803c080303b009fd8802c0801d23000bb080280804c330316e0815801c8b0000a0806a37004e6c824e0d4f00038e905b4400b008017a5001dcc80ae100004355712880100801b47002d188030060cd800b60c78e0500000480420803c170005c880161e14c4000608006fb0dd880805c08000531445d8800a080531d01ea14803c69189c00141595b4002208001191d8d70803c0803b11002c5880801c7fd8006c080032b02cd80806608028bb001f24800a01f02002d6,
  0x80016736882880281d1078002c080311903112081f2080ad0500383c80e8080042d00381c81b207fbc8000a02db4c004208010af0024f080321195fc0022418848007439b1e0001242a1cc00c601fc70001207165c002e081fd4b000090802408000831d1e8880301310e80006080c3130069e4803608008ef16eed080729e7534004e080015d88c110831e0800d0f017fc480a20800649014370808626fef4028808009a900244c816003a47c00aa0800823649ee0800608d5611000014802808020a1015504804e0a1538000212841400280347c4003208c2909000050803a08007c3023f34800228a348001608000f1029f3480121a7e58006208043f9001ebc80100800ffb04155c802c080061700998c806a084ca8000e044414005a2dba9800780786c80226208fec000c29232c004a08045130013a0812c0834939000178810c,
  0x800fad05b554806e08013930735a08106080a7bf0001d4847c2ec5ac0034080132700255c80c814308c00168e53a8001ab1d4ec003632dbf8003a080029501a8bc81b084543c001208003d19857a0803c348018000808001fd00b608800c0803761004dc080247cb178005e848b1400140800fd900848c80dc04ce6c0026069190003a9bf34c005008043270017cc800608006b90059908036021d8400280803f37000b1c8066c6dd880018080dd800440afc9000ba081b9dd000524832204198800b6080032baa7194802808fc340026080008922c270803a08002d700a3bc8006081b9910003908026080a22300050c804208071f5019e20800608007e101d5cc8054ad3f5c00480800419037c1c83fc11024c00ea3d66f0005808007b5a50ba08030033180001e06d7f4002a093cf0001a9e2c3c00a05bad0c007a,
  0x80151f10df688036080c51b006d8480600ddd8c0082205338000606243c0074080561700b734805208005cb0099308008081b713000dc080fc08496ff0001d880120805c87001144808e09799ad00001880440801345024400803093a2a0001e36578c009a04b1b0006e3a621c00dc2725d401d408001b10167c480f833d69400060eeb080040ad101800140800083052cd0805ad86d84006a35f208000605b4dc023008011e70200e481908b833c00300803a310008c48014138d34001e52d8280280080070900cb58800208012b3009d1c809a08368ab0000c0800808149c500049081242968f800e0044d88014a08005d500281c808e0821505000168803003c828005c2e8ce000160800047033bdc805608017e1046e08800a080150b0012e4800608adb9f000018801e0d8c2400260b44a00028166b900026292dcc0064,
  0x84f90d0003d4803008016130ede8c8088081157f00041480a40c4cdc00be0856fbf000030802a080089b002544803c048ef4002a0decf0001408003f506e218803c08008bd0ab29080580800b9b01086081380801a05012c9080d81e57c0009808000df08000e904d351006c022078007c022d40011008046c702a16080780800f590063d080f6de0e2c03600500bc0088081556f003174800e02a988001003adb8011a080eab9001104801a07df90000c0a53e8005a07dec40022100006b7035c0804208054df00855c8008293864001e093036d0000108066080489b00e59c808a0803b710261d08070074c7000140800a67001d38805e080317301dafc8030193164001e08053230003f081560e3bbc004a4a7cd000a008000df080015d0f33f101620802333000cfc805077055401363e5e60008c08051c1009548847e08111670003cc80062184c0000c21dab80008,
  0x8002bd0cdb84800c08175a3001be48030333384005c080260f002a1c826a09a12000d60800823019b3c8030080002b05a654800e652d780028086806900004880aa080202900209c802e04bd98003c0800025c3f000801203bc4c00540801d0900d2cc80380c03b550000048004080003508000f1057b65001e046080000c0871e930000a8800e5c65c401323be3a8015c0812b3b004270801e0800c3132ec348076080078b00eda8815204282c00462fd58800900811ccb0004688032087453d0000a4807e107e28004604d5d4001e080e875004410802440f60800180816f3700121880740672b0001c08016f7119538801a7e9ff4008e386f58025a12ab94002e2461f8001808009f700e658800c083a97f00021080320c05e09000004803c0349ac0148080065b0f57cc842c081ae9900099c800e0800bb717bfd080302665d000300806bef0009b080466d833c0050,
  0x801b59024d788012080253d000ae4804e01bd2801480800cb902d198803c080876b00fcf080d819ff20009e085a10f000034800c0803dab007934806c0800d87006e24800c081045d0000f4806096f01400162e767000260405c400360261e80022081941b0002dc801409d7a400ac1cb45c000c080133700228c8056094ff0007e40c40c001e1e1f58006c081d8bb000a60834608117ad0021848072193fb000d8ca8b40002c2c5e88009a0803b2305f09482ca653b2000f244dc1c00820800d3f0018488018080931900409880ae08013d508d984807a0804c55000538801208068d1007f84803406369c001408000e903a51c80064d4298002a151ec4004e133328000c16433000100808341002f70805a01dd84007a4f1de8005a08049b50367cc80fa94ea80000805f6500408080014b0ee2a081b640e4cc0028,
  0x948bbb00000c809e0800511873d9080283c9d800390080002b06cc60809e3f7fb4001803c29c0012080306708ec90803408082250001f8805001c98800240819169000c808016081469900168c80320800bcb003a10801208001b714279c803408010f300b1b4802a081714100021080320da66c00280a34cfd00000c842e0806ef300bc00800a080071f4a505c80e6d3b5200036083ddf300061c806008fe54008a0267200006c0697c001608000437451588014080a64900208080344c4f580044080122b005e10801c08781610000a8803e146374000a08003d701a568805c08a95000d808af5b3000020803c0286e8002201a5ec003c08031ed01125c801e08056ff000390805a48e21401680da75404bc0813caf0002f4802c03451400881a6c7c000e08008dda04bd0805405db7800fc08110b10004908012232b04000c080642700055c801808a9dc0006,
  0x8020a11271708008080007f08000bf0222410036080039713cc4c8028080089b02307c808c0821d430003c482049507a401a210a6a0001486a9280040085ba8000851cef800467b85a4002608006c5002270808208071330009e4806e4d4df0002a053cb4005e0800025496da080361c74cc022a178ca0021a0d07dc002a080032b00bcb8801a0800a1307fa74806a0806d73000210807e04c5cc0050080011905693c800a080a0d90001e08012080016702e494806008007e18de754818608044a1017c70808c0800cb3001fe88096087a79b000034817808972400de030240002a080a85500960c803c080281f000e94800808007cd1be80c802e335d18000608006c5003564800e24f1a0003c0805e5700153880d208028970005cc8018998f5c004c08055fd00107480fe87308003120801529033334803c0808dcb0041a4804613fb18010e5c0eec0014c45ddc0004,
  0x806869020fdc8006080353300ae18801a28e3f4001808000a702334480100a8321700000c80060800469015e288036080048b01346480800801cf9002dec8336b90e40034e0aab04000408024a1001dac80aa109bc8001c0800c610454b0801e080452b0093fc80120802351024f908002080a4ed008b34805808020c50804e4801e080970d00dd4080200800655003d00803408000e5024678802408097930002d0805c4c84d80010176148001e35cde4001408077590006148004080006b026b2c808a087596100007880140c9b30009a083d33f0004d4804e2f5e00002a0803d3700fabc801e080031d01ca10801e4669ec00780b7a1400f808004c701cf6481500804855002c0c806a080020b1eb0a0800e062284000408001a30162e4809c080420704a07c84345fb204004e08024f7001a80801c080227f016878804e1bafec002a0ae2b80012201aec002408207d100009c8006082fe2b0001e08048,
  0xe2c34004e163160001e08325400660266d800340830ea5000090807a5a56d4002208030d7004fc8805a0809a6100020480fc0bdeac00800519ac005a52f9e80196bd104400ec095b61d00001480b208000c50c5070801a080009d080050b022b9500040806b59016d34800c27522c000e08010a5001600803a08082f90015fc80920800f7f0059f8819c0800cb35a1d10800e07d2f400121b75d000a608018d904e4748002086bf690000a080183bf950004608000bf014d24800e1ab4d8001e098374004c6aedbc01340ec17403b216c42802720fc04c007208048a100506080ac080b7cb00043880120815d130001d480540801ec704dba4800605187000e603ecfc007c0da6940008037a8c008e4014c0002ad586f4002c080153d02ed8c8006071f78002208000c70a48a4800c080329f007bfc8032080011b013da880ca,
  0x8b96a100009080322f19f4003c07da4400600a14ec000a08007c9012ea0802c1ad248001c3e69d0000c0e4ca800386865b80016083eeb5000384807a080699700d1c880a009fbe65000018808a0800bf5004d948008080015108001bb0311ed007e0841a110000b8802211a87c019e0dd20800989ae00806a226daac00fc08003375b561480820808441000d0880180824a43000dc8805408003fb044400801408005fb0579e8801c08092e70001e08044080881f000778803408000496683708048080009d1b0ea0800c08016bd001848800e043f84001e08000e301e97080600802531105610803c3cbe580030808708004c019f80001e50b1dc00480800ce501ec6c804402085400108796e4004208003df01a65880620800f07022384800a0800b5139dcb0800639f0fc00720801db701bcc0803c080b8210003d880cc01ac10007e2ce5240108a92bf40314,
  0x157228000a0478ec005401ea5c006008000a304af4c8014259e140052080001f21483080240801981000b88803e0801c45005f14801e08001c9047db0800a0800e27264c24800c080913d00101480ba0800f0b021f908018080166f00b520801208028c105616c805a073938001e0803b0300056480300801b4100645c801e080ff2b0014d08098080003b08000c7054741401c019e4801b0080002b5fe4e8801e08000b523768480260723e00114080055d039dd8800a01e60c007e080035547dc18804413546000365d100400a805b4140094062cc402c0092fff100001c8052cd2b5800b4767a30000e673c1c007895af940072715d80004c046368002a08014cb010d4c801426dbe4007c08007730703a483c61696f8001e080bd410035ac8044033c7400425aa760007e0807f15000e2480280807121002ae48008080146b230a34807e1ae9a8001c,
  0x8011630a394c807c08001fdd5f81c80020800049544300823a080090700705480040bd60c005c19d2dc001208006cd0e1778815008066b50005f881660800fb5002a3c8032080063d006d4880700800b2d1ac8c882ae08002870dfda4809aa22e38002676ff04001e0806b2701e9a0801208009ef0068ec800c8101240010084696900009c80780b2a4c0054ca21a400d2020c58003ec41b7c0012050c48007009c0a35000018845c080037721e2b080120800b5d003a2c8066080029536e8e080c62e4fac00320800095080015b01f5710006068c8c000413fcd4000e080012506b500804698e254006e0815343000178801e8a8e0400820812a010004c8803c0870600020080363b05f6208042080e47100143c80480807d750014a483fc78be94002a04c3c000222bd994003e08000a708000b30bb581004005e5000018080008901c3b0800e2ad1d4040232f45000fc,
  0x80dc7b006378801a0804b4900157c801208002cf0923c0800c080150b00c058801235237c00480801d41040ccc8016080060d0298f880066ac374000e08038470036e0800608fa0400220802fc3011af080382ec0a000b41701680162091e9403040986f6d00000c808c1e845c005e0803ffd0079f8801808009071738c880120807e5500021c800808fef4000a22cce00068081d9ef0008b080580817e004760800e0906889c80062f7fb800180fb278004806f008000acbc04c0090895644007a080c2bd00730080b294c434001803812400da147d7803ac081e77f0001e080720854e030000fc8014081980b0005fc8018040094000c08004ff0bd86c8070080062f00270c801406f81400461c16e8006c0807d33002b20802a03da1c00440800653118834800a22dc1000020a2674008203d2d8001e0805fb300957c8038,
  0x100ffc007610e180009208049030003dc80720787e80028085362700004880327331bc00280fedfc000c0800dc72217cc80bc08023f9007b64800a0636900044080064d028ac8803a080042501c6d485f67421c801320800fad00143c8160021fcc002a82e750003c0801979000a0880680804f190018f8806604a4ac000c08006cd00223c80dc080cbd7002154804e08000d3080022d05c671004808276f70000608030080004951900080020a35bc003a1966080002082478100019c80a215ea40001008009c70196e080540804e3501f218800e0bc2c400360814add0003d0801c10f6f80002098442d00001c803408002c50586a4800e08003130271d0803c115d38004208066950035e484d28e3ad0006608002571de5fc83902324c400920818343000580804c03e6580012080484702dbdc803e0806ac9019f4880220800d55092b8c801a08583e100013080b4080017b766c588028,
  0x800d2d04476080c86cf670011408008bf0408f88118080017500a93884b203fe8c001c047acc000ccadd2400da02a670001c08046c700e058802a080c941001dc4800c0a3948300000c80320829813000328805806f01800c80ad818004604dea4002654ce30000464fc9800120811651002ea4802c,
]

theorem S0 : RSFrame.seg 52999848000000 52999848997300 0x410400000110500114000114100000414410014410104104004104110005115005144001545004004144510144501445050110005100040110451544105440051105145154015155450105544551144501145555005045100541101051144555544550155555115045515144101554555014414114105445055555105011505544145554515045015551145551544114154145105004114515554115545110544141515555154415155541451104541154454144504111414545115005455544550545154105045514144151155155110555515440544550414115051545545140554551155555141504514544515145114550145515544015555554155555555554554515555515555555551554554555145504555555555555515515155555555555515554555555555555555555555555554555555554555545555544555555515555555555554555555554515555515555555545555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999847991808 0x0 D0 7565 = true := by decide +kernel

theorem F : RSFrame.finOK 52999848000000 52999849000000 52999848997300 0x410400000110500114000114100000414410014410104104004104110005115005144001545004004144510144501445050110005100040110451544105440051105145154015155450105544551144501145555005045100541101051144555544550155555115045515144101554555014414114105445055555105011505544145554515045015551145551544114154145105004114515554115545110544141515555154415155541451104541154454144504111414545115005455544550545154105045514144151155155110555515440544550414115051545545140554551155555141504514544515145114550145515544015555554155555555554554515555515555555551554554555145504555555555555515515155555555555515554555555555555555555555555554555555554555545555544555555515555555555554555555554515555515555555545555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999848 * 1000000 ≤ n → n < 52999849 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999848000000 52999847991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999848 <= b) (hhi : b < 52999849) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999848 52999849 RSData.cov b hb hlo hhi
