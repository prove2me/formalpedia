-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999950
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:31:47.615911+00:00
-- url     : https://prove2.me/submissions/d8edcfac-b040-49b3-9650-f8a600f56e6e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999950. Every even n in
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
  0x425a64000a132d8000200856179000140801203d1ec00043f5d3c001a08013c31f33608004192768004431f8d0002a06d4bc001c0803463043ecc80a2080025f0800611009a810032080018528cff4802e45ce40003e02a97c00dc02108400300be6ec012c082b4950000cc809241ecf0021608039a1006b0c812671eda8006408045af00243080120800f5942b01c800853ad84002208a5a15000018802a080024b008724800808259ff0006d485080801e4902b764800c15eae4004402a3640012080065b072440800a101994006008012df00e0ac80243ce8440018080177b00ef04800e12ea980054338cf0004e571f0c000446cca4003601b2a0003808f810003a08000ef71508c801a080cf610001a8803c3bab30007e0338a4000a080079f01fb00804adb7d2c007c08005090062c480020508f0163c,
  0x809bcf00577880200936e80108add5d8008828f938024602015400020802417083408806c16e200009c09d05b700000880063ba63400e20811527000708817c78000028bd486c0dc08060730056b8806608002e7009a8c8056163bb000702665b0002c0802e5b000e6880760800ad922131c8012080eb5b006c48808c0802737029f90806c01dcd8002408038ff04feb080640285a8014a05ce1404700228440028080007f08002c501bfe50048080028101afdc804e0838783000078800e08056ff0003bc801808009ad7afeac80280ab5f0500000c80241a0f94004e0827d8b0004c880320db044002e08692830002288048377508003c080049d004dd08002080147504d87c800c07657c001e2833e8009008002f501bab8807e0800e090014848040bf6754012e2e9a000036083105500013c8036080038bb7080882c80800115023c58815e080055100556482f80c068401ac,
  0x804bdd0011008024035348002205985c005c0911ed1000014812004a2dc04bc4b850c012a0abc90022a04c214004804e0dc0040083143b0002dc80740ad5cc0004080042d0036cc805429dedc00120802627000870801e0803ec900a9ec802611cd28003408020290e11e0800c147228001419076000660800f4d0d8124801c080484700ab3c804e33fcc0008c08047bf000c08801c080004303bf70802012a1b000fa080052700d944808608004b1099ef0801027c450002c080782b001a088046080312d01601480a808000c50bf664825e080118101656082a201b584000c10abcc00a003a344029c03c9ac0052725c88001e08010fd0124a480683edae40010080103d18d0d4803003732c001208260f30000788018027978001a08007370281a48018080099b0876d4805408031a90264d4803604fff0002a025cfc009a,
  0x80023300a21c803a0800199017400805a0800b47001fbc802a0800469071e0880140d129000de04807c00b208000250f0a5080e4301d28003e03cf64002864f01400a408007bb00269c8030032f2400d8080af130016ac807208491110000e081180804c6702e830801a0831e9500010c847e388f80003e080406100b98c800a0944d0005408d4c27000048801e075a2c008c081a903001124801c0800a9f00528c8024080045500f0e4800c080152501200c801e03d4a0000e080051b00a0cc80a00800f4f001074806e08244810000f8809618b9fc00f6205df0015608023630289b480580800347009b6480da0807aa10005c0825c02179800de08c5245000024815e3360b0004008000473f7e9081b0080477d0078f080c26e081c0046052860007408002951410b8800c35dfa0000a63d3bc001a01b278008208012bf00b814808408532010002948012080f0d90006d88014,
  0x801231002044808e0802b31004b30805c08142bb0010e88088527e980050097c480652080010d080027703222d00540806e93002f4c805a9fbc8800081ead980022083884f00009c810a0f4e2001080800e4b1097b0800608018370013c4804068141400360801247015f48800e0800fa100280c801008001c9027d8c80360803fdd002790801208006f7004074800e08044d700053080640809095000a6880cc08169f10010b0800c44d2e8003c056f4000021b0eec001208001bb2da3e8801c08012df0044a0801a08006d9020204809a93fb8800e00804a5d000e488196080023301f86c84be0800463003790804602d62400062cd9480074080d4f90001d0802e080033d009bdc801808093a70009b4800608858190000788002c50a5c003a6cde00000801bdd000060c0ef95000004804c0814e870003fc80303835d4005608000a708005db01d0c1014e080afcf0007d480480801bd90472d48014080c88f000334803c,
  0x20b40003c080032b04af78807e095ef35000014812c080161b190564824408057d100891c813e3b0910014408002c5005b38802008961800300ca048005808005290144d8802018000113c2ca8801617ad1400b02d107c00d602c0a001f20ba15c0002437b1800280800f31044a1880143445c0003c1427a8001808865eb000068800a0f9e6402c6081695b00015880360f92d4001e0801367017ad0801202344c003408059db000a44823c178ae4006c080052901af14801c58d00400a2080079d003b28805c0415c000ae0d55cc009a080214f000b10804e0800d7904cf2c801e0800db70c997880300249a8005a080074f00228c81320801e6d0605a080120808df700174c802008018d7065434807c08091f10005c4805020837c00f60b4246f000008803c0802fc30791008022080ce8f003c2480320800337019f18800402b3b00044080471701c0e8801e,
  0x800dd300aa50835208002396d68fc801406c23c002a080033d4d1d3080dc080074f024768809e2b7e4c001808037c903878c801e081f55b000110801008004e1033bd0806c0800ac1010b18803e04d74c01f2080326f072028803c080265300980080060813ccd00184480a0080ab4d0016ec806e51f178002e0800dd5008e44815c08192830003cc80605c1c0c001889436c005c61f2ec00b808076b70004148018adf9dc00240822273000a5c80e608042190026f8820408000491f996082800816ed7000960802608026dd000ebc80d2060ad0003c180458003c08005a700b980802a388f9c00280800fad0013ec805c08013eb01925c80ca08092a1002af0805642be04009a080a5a7004ad0801e02a5dc0012080024bc2be308078124860013e08010c11942a481381da33c00020802f7d0094308036080023300ed7480360800281009de880820845f1700042c812e08010e7136e68802e0770c4000e,
  0x849df300037c801e5e4668000a0665ac001e5195e80062080136d00409c800c128f24003a0c3ac8013e080057701ce3c8002080135d01010880280800059080006b0a9d59001408019510546a08030080037100440085b8080295d002930813e14c314001e08000b5080011507d8e9000a080206905cea4800820acf4002805a18c001e17d948003608552ef0001bc806c080a9fd0001a4802a01ad30004808000110800025374d0100740800b3f040b288028080017f0273a8802a08016ed03bd8480d80927801000024800e02db9800f60801a7d01a25481240800b93007d64800c17f10c007aaf41e80042080015d155554805208000290800265096841020608013df0127b480a209b36970000108052080010f02957481700802b99000f348046080003504b4e08132080025702831480240b45c40018165dbc000208027770113008096080649f0002bc8082080079f08ccd0800240e94c005a031bb8002e02462400b6,
  0x8001af243b3c82ac05c554002e08078fb00645084f81b09c000020ea87400060800a8501fbd0804e288be4002a0801273288ac08016080161300903c804e081210f000438804e02f64c0006080cac30085b080120490ec00425020980006d9d31c009008001193038f480241d097c000812501400f055bbcc0006080f65b000ec8803c085dbf3000040807007dfa000441235c800222cd9e400320801499008ff0807008000bf080010f21351100506205300088061620000808000e535ef1080102495700078080032b03600080561cc1a4000c0800d55048614801c081832500119480b63e33380094080022d583770814c0800035087338834001e1c802c6028a6c00900801de103fd0c800c0836d4300017c807007431c00248aaa4c000c085038d00021c801e08001391191a8801208078d900723c802008019991b0b0c80be0800133086bc88002,
  0x2145a40030080366d003d0480a0385af402c409375e100000c80e00803e2f00808c82ce080078d01275080201419d000340800d81002808801288455c001a07bb30002408003df08003fb01520900240206c0000c082d7330001d8803406b340005a0a401ed00000c801403796c002e080220f007968800e0800f0d001bac802865e6d40056080268f0171b080180529c0001c08001df122e68806c0800265020df080ea0b931c016e0812d6f000780804402af68008e16a97c002c080014b057f7481bc081731b00034481bc1675540250080302300875481040802c810b02dc801208094b5000508807608046030207248014023d3400ae0802b55000f68805e0800fd90010148048082924f00030c8012027a68005a06f294001e12cc4800a408040a301d750802416364800341aa9000012081e20500008480485f247c0030080051b0037d4800e79763001b6,
  0x81154f0000fc802c2f7b4400287e2ba4000e3a8d30015a080dd7d000864823008006c50a5d04823e238aa0010208006fd00d23c802c0804e2b009d84818471f7e4000207e728004208300830002e4805a120d4000360800fd12c63cc802808002f901b804809208423950000a0805408a2d8007c102240001e471e1c00780801039006f3c800c03906c00800800dbd006c648448133be4001a0211d800124f168c00f4080173300ee7480660805f57000420803608049ab01785c8038085054003a0803c4302b2908050080056500355080fa080004715f89480662f19f000aa0801a93002444802e833100002a08002ab028824801202bdb800081e60e8001852553800526c8664002c08051df000fa4801e047870001608000712ad5b480a805025c000e0b1a88002e0801c990019ec80d4100b4402bc08884630000b480d4,
  0xcac6c00c408005810089948008041ee4001e08027af003d30804c031b48000825f348002a0ebe1c003a080026901404080567d834c0154097825b00000c80cc0800595006fe480060839bdb000048801402e4e0004c08008e1044fb881045fd5800316082b2d900009c813a080549d029960804808003e500aff08054080b131000538803a0541a400d2080025f06f5108110112f700024080362305c3788012b4f0bc00520801c45007260803608001d3392184802cc533ec00ac08082430014dc80e40f70d4004a0d88c8001e0cff7c00640246fc001e080071302bf6880ba0800d3f2faa14818808001fd009efc81360800a9705c9b8805a080345500d1c482760a2cd80014037910003008004ff044350802a080615b00d55c801804d1440094080038f007b54801a09dc177000010805a026c74021c54409400420811fcf003640802820b410001e,
  0x80009510b3d0801815c860000c1fce58004808012bf00122881de04b744019a6a10f8003608010af00fc4c806004cff4004e08030230006808004081e8d5000738809c08153350000c0805408002650099d88008097f069000028806604790c00467f4eb000300539d000780c0c60002c08008a5024578803c080017f00c190801c08e6a4d000018812e0800aa91c1474818408f625f000024814608032c900050882140800137077c4081f405f0780040080133700b4d880920b525c000a080dac9000960801208ca54000e0800b9b00c460802e2b803c003e0e1c580018140f080082b27394004209ef7000c808017b30d8f40802a08010b107921480c408b23eb000024801a08150b500011080c6080184900184480420802c410015a0800470888800600802467035e68827c08007db0071a08102cda25c009e0227e000540801733001438809a03c66c01a0,
  0xdbee3400b40801c810149e4822866fc7c005a084786d000080840e0809c2b00458c80100805315011a848014080774b00fb148088440e5c0018080553900045c801e080049d0a6320800c10dcb8000c08003fb010470804e080102b0017ac80482510c4002008025cf043084801008028670076d48032081e05b000280801c306978001408013f301eb6080600800f2915c5e0800a0249e4003808127df00010480d008046d500057c808c3d427c0432080174100c5c080a60270fc039006fdec001406c05c005a03e73800164252bc00120800065047bf88030080395b0009a8800c0800095080017501ec3100500801709184cf0800a4534a4001408018df00418c804e0803fad00981880180800b7b3c41f880a808018d91c3b0880483ea568003a07a9f40018080148d0d0e24804e08008f5001b4880201778d8009a08b445700005482cc28df9c0088d8bcc4022e08a5dc300003080b0,
  0x1ad44009608099cd000428836a0806703011fac838008004bd0231148100172014004a08003130067408028a3e0f0000e022544000408002a107e3cc8066063f0000320809e170046c4801214a9f8009c0800f6b63ae4080820802a2f00183c8014080676f000634800a0801dd70c9600801e0801297035dfc800c401ab4000208004cd010aa8807023a67800f80583480010080033703250880746b6290008802ea40009089a06000e0021aa000be0d395c011c0811b3700016c8148080bfcf0051cc85d06c63fc001e1ac640003c0804e67000c1880360b082c000208009ef12cfb8800a03f93c000e33ef98000601dc5c00ea04c1c8002a089350900008c800a080207d00ee20804acb8da4001808072190017ec805e082da430004e080120478ec005a0800bcf5b02488008166f180006083590f00081480ea08005d501db488216,
  0x888b400b0082411f0002ec82ee080039701fc288028427d58005408068c50007508020058d90000c080251907a7c8800a08016390fc894802408009ad00d86c8024080e71f000f54802408003ad0212dc800c080274d01d21480240802807003954803e08000c702cbf0807c080138105ff5880425dd194004e0213d80018082365700121880322ddbbc000a16c8f0002408000c5021828803671b56c00300cb19c00080c1db1100000480f01b875c009008009a3007ff480d0547d4c02120800ed50028788208094f9804280a734800406d0fc80096087adad000024803c05484c0002080155f002440803c069cf8005e0f519c001408003adc5ba24801808006d306733c805231ab500068201ec0001c080610f015b88806c0800607011a3080022cf4ec0024080472301f484802233bbe0011a08013f3000dec800e0801675000ad08006080b30300584c8078,
  0x9c7328000c08003f108ed608004659f58002a080015b06219c80080803ba5001984801070c44c000602c628006c355b30014608537cb00002c806a080004f1cd13080782815e000260801a3f0df30c80340802d4d017a8486b008081590010e4800a359e980006057d2c00148a454c000a08000d308001eb02a511001a2564cc000a0a61280018cd7d180018080b0801640800509959380803c2dcfb80078131548003c22c8e000360cc25c9000004804608049b50003a8804801d298002c08027ef03644080480afe10003a0802c350301d4803c02364c000e08010f1001328802a547b74000408013ff0a24748090029274005008122f900032c803456cde4000608000e308001c90f73c900900898cad00004880607c8a08002a080224f044f1c803802174c04440800b9300242c800c0a8244003408001eb01b84c8036083ab77000480801e,
  0x1258ac00062c06f0013e0801ad5001bf4802e0800f470090a880ec020a800216b3676400c401cb9c003ec09d9000460b2cd4002a080035f02c5508102881e4400b015a2440414058984007e0803173000688800a045924005408036d1001764802a2f7cd8001a080103f03997c801e0800b9b61dca8803608000e30b72ec80d04f26fc00320801b050011d880060806c29002ca48016518c40004e027ce4004202fca000720805dc7003fb4825a0807d4d0069c882ca02e6cc002208016c3147b108018263a00007a01edf401e40803b71008f9480c2080b1dd0004c0803c43052800e80800d8538c35880060811a5f00012c80840c7b8400142bbcdc0030023c44003a0337f8006608000d30c579c8018234c0c008a1d9cb8005003ab9800120801edd00975480ac0845fdf00024c81f41b0af4010e,
  0x80179b04dc848006080074f005ce080100801459008b808006080061f0ee85481080801e4f00096c806e0801ef713e98881500800137080028700cc89022e3eb5c400ba02b19800282a6af8000e01b59c000a0802e2d004ff8804204ed14000618076800862a65e400ee08022310011a080600804de102be60803e0801915070abc8018083a85f00041c805a081cd15000100802e08000f10168b4801233228000362534640120080059f3bf31c801408000dfd5b89480d067b7bc03680800dcd00fab4817e080b9cb0009c081523ae2ec008e080091d7c6680802a08001cf03daac80fe0cd330001e08fdcb70000348070090e9ef00003c801e082132b00070880440a331d7000010808452ece8003a0816f7f00015c806e1dd128000a430c4400500ea25c0052080022d269b20806844e43000400800e8700db3080480c51c0004a07ff34000a0372480012077784005c,
  0x4b90402c40800c5b04e7cc800c081ec3b0000f4815a08004cd24b580806c08007612f75e88002080c4f100024480640800a7503152480d20800f0b003138800e0802cef0123ec80c40800c8328440c801808000ad08003a101a575003208021d702b100801c074688008c0805897011fb08078c6bbc0001060a9e000ec080f421001e88800608004e122de54807c08008ef0f22a4800e5d0608006a0880b450001748120080cc8b00036c81d40e9a0c053a0876c67000048800c17106000fe043a8c002248e7600006d69e0c0044080298f003cec80306a3c540054055a4400120954e0003008000d3013600806608000b55c0e24801c080044f18f6b480141b137c0048153f8c004203f9400006026adc000408026b3000d448014080623b0126348040080040f038b7480260800d1f001a1880125cca140006080384100095880240837f5d00014080f404f8180012080024b018d8c84c4,
  0xaf644002421b61c0044080094301fc94802402aa24008809a5b40008083dc37000364801208008e9002260803a0805b0102613c803c080017f2e974c80020800b6f001bd08028080576d0005a08012035b5c00020ec24800661003340078080af6d009a54801e46e980001ed5a95400606dfc34010004b60c042e31cb8800280800ae50fe0e8819e0804e8b01e3e4802408329e3000264800808010af089d34802e01b8b80006080091d10cd34800e0f7640007816fe5000060800c2f5399b480246c3ff4001808016751778748042459098001608066970026dc80260f77b0002208023ef00183c801e080315d00e0708044078728001003a878017c08071870009d0808245e6ac000e08007cd008fb0803c1beb88003a0802ecd000f3c806e0800985004448805a080425500170c816c080008b048bc4800e08032590083208088080f2b1001dd0815e,
  0x877a7700002084c20d19bc02c408cd99d00001481741d3d2c006a07b2e800360805093000c0c803c0800d3d0a86e4800c080125303570c805a0801a7d001278800e02115400160800ac1050be080080801cb701b5b0802808092c3004140803e080074b003e44804608001df00877880f00432d8000e08000f108008bf0117f5001202f948000a080166d0031148012080250700816080081ab450004c08024190197b880420800cfb00198c80480b2e3c008a080004708002410883b1005a083a685000654806808486eb000074803a08001bb03ba4880060826add0008c4801e08045c700d1d0802008004fd006d108064080230b0e55d88144080001f0ad94080140c80a804c0086358006c91fec0024008013ff046bc080380c3af0001c08001eb07255881381759f800200805afd0012c8809c0815f9700209080101fd5500038080009d080014b051c21005a080095906cd5480220800481054168800e0801a030046cc801e15d190000a,
  0xba3e3804b43f4e3000546df2d8001e8cce7400140955640006054698002a08022db00cfbc8028278a6c004e0816ef5002ec8802a01cdf400680322dc004e0807be90002c880064968f400a2080c019006068805e0801e1700a86c80a4208f7c0028080e203004fbc83568949e800527e6b940030080205f001ca480060800a75005ad8800208002f907e3c4802a081219300020080520808bff0007748236080017505ce9082ce04962c00ea08001cf02ad8080ba08ae34003610fb60001a0c6d97500000480420800a21017c98804e188b3c001c08dedc000c082b57d0001748002041e5800361ec17c000c2f1d7c007808001d325c7cc80225a2dc000423d818c004a0800e1d0a78b88024026b60001808002830da69080360800bc30b380c802408005ab00e82480120807d75001508806a0a9c5c005c1f4f3c0036,
  0x8000c5080017b038ec9002adb9324003805a9d4001053b92c00141d6a2c0096080062306800080040800427005e988002080005902dbcc8072494950001032d7500044085c5a5000188801e080433700322c80ba01f328004c0804d33006ea0800e08009352b9b14801cbfc25c00061b2dc0003e0800f0700c74c805a069370003a080081502cacc812e23014000a82a8ef003060495f4018c0807a1b000824815608006530c45e0820a0d543400e424197c001808001bb05a1948004080310300a0a4806014f88c00244637dc000e0807f630009f8801c08072d700051080a20800c5f00e28c80180800067080017509db6d00240801db70115a48012080015d00d3508048d7c640004a0dbfdc004c061d1c0008082910500005c801c080069d0039e4803c7b654c026408211090005c4803008049e50059c480360800611035f40800e080d7150001b48048085ada30000dc80ae,
  0xb26ba801d0051d58003c710e9001900ab5d001e608029bf0e17d480260821029001198802a161edc0058080940100366c803209d772b000010804e080df550064b4802a0819517000fe081ec08004a901c658800408004c100b1c0801e3eb20c0092080191500a1608222080c8d5000c448040080189d0ca734804208b998000c03d080003c08043e102602880da08df81f00001482820c8cb0001c080570b0008e880185de118003608016f90619ec817c4e4d2c0066a8162800340805d0b01c590805a08008ad7566e480620ed3c8003c02026001ae3b004c000c25be3400920822967000e78800c1f6b70000a89736c000804be1402760803e2f0003a0800c04f1c800728586f40022080a079006de0800676d19c004408d7d0500001c804c08002cf080047f005cad01c8080059f18d17c841a01b270001808007e133c240802a0800419049c14805a,
  0x800af105a790837c080a27d005b98803c080033d1340a08024080025f02d168800e080309100187c801c02757c001a0800761003670801605913c00300806011001524801a5cbf900004bfe548007e031f5c001808001e70ef19c805019570c00422ba91800dc08003fd02ac00801801ab5000720805c0900044480c880f5cc000c080dded000dcc80a870cdd400244d4074009a080074b006408801e0786fc007e080128f0450c0805608002a50e605c801c0802303021b1c84ac02ca3400ac0829569000a148048080187d04c8848056080cf070060b0804601b9fc032a0814107002130800608117910001ec80067d467800140800fb30010908054110ae80018080ed800063fa3ac00460827ae1000120801a03eabc003c080bc8300017c80400d7994003c08016cf00fd2c80140803eff006b0c81205c89b400422b4b3000ac146dd80018,
  0xb174c000a080007105cb20807a08009c700ea34801e0e5730002e080497300b04c8096089adc3000048800c50979000780574e00030024fc0002008003a901928080347704d8003c08005cb225c60806208037070083cc803a080f7f100010880a4a8bd20014226f13c00b00803e090003ac81480805ae501833c829608000c102198082b60817fcb0002ac800807fbc4000a08000612e47f0809608cf0400206b9d7c00b40800355018d84801008004a3087a8c802c0802881004a5c8042080c14900032081a80fff30001208546a9000234800801f9dc008a080259f0019e8802201ef5400060d61e8002002262800180e9668001e0a6274006a080061f055a2880081d0f0800424a3a6400100817daf000294803c080dcb700021c817c080025704504c80be0e35080086080240b001ed480cc080035f040e4c800a08008ef305820819a65140c028e,
  0x301074001408003a10e04d4801208043bd0004d0801808003051d9780807e080089b01b37c8006071f0800900800b0300177880284b8418002c03bbd0003c08038ff00a9e88486298cf401ae08006a328e510800c08003fd6b3f88804818cd08001a080016f08002cf00bdc5002808000ad08000df059f4d000ed264580040891498002403f540002c080018d018508800c0cf670000a0801ff30354e4800e62ee20003a30000039f89c480320a0830f000008804c01f2f000380a2ec0003c01b9f8008a08037450216bc800a0803229007c2080f07761c001e2023fe401a26dba680188080038b0135b8822e080253d008cfc82d6080051511e520802808e7f5300003080240800a5701504880180842ee3000498802001ca98000a369f0c0002080207700a180801c08010f100ac08801208002690570b4803c2dd9d40002c80398003a8977bc00141f02dc000c,
  0x80092f00be1c80e2080157f012ac880140800fd102b190800a083e67d00006c807e080006708001c903bc410032080031d1b5abc80a808007bb6cdf0c80060806f7d00148084ba0c561c003809713a90000148028080016f00e31c80684932f400360393b0002e121d0400ae078be8002a081a1b900012c800e080086904c528801008001850800419010159000e0803929069f1c801286e1c803a0032118000c080a0610001b08044031ee80094080005309558080180476100014130ac8006408269b10007e0802008018b906d1208022081f4cb00009c80a21e2d780014c1efd000580801b4f019440813809e070013e05e5b4001a03aee0005a04addc00b208002571ba99881ec0801aff1221f0804a0800239507704800a042258003809e8a8001815255800ac080015b080021d03ae310126088423500008483060922165000018803e9485540030282514004c0800b570032948024,
  0x8002cf00526880d4080b45b0011e080180802be7000cb0807e08d039900001c802860dbcc00a822cbcc016402d614013c08002770a7cf4801e089da8003008037a90096a88042d38d14010406b3bc00d6261000015008009eb1e6c60807a1b9dc4003caec0040058d31a0c000e045de8009608003c709895c810e261c20000616cd84002a0b1580002a0bd58400840801d7500142480a63975d80036080aa8d001434804e01d370001a100004913fc3480180f8f54006c04202c004008012370ac674809608483ad0000a8800e3eaf2c00a60818ae10001808314080337900422881900803f670005888008080321d07cfd88022060d8c00380802345002c74802208007b5120bd080601f329000e008027e30098b0825608006230323648042080074b02268080320f79ac000c0e612c003a08009a902ead0805a0341940050,
  0x8000c108000e50b3c71003c080021d389bf8805a679b24001a08613f300005080462a849c004e0811eab000978803e080ef9f004b6480940370a40090091e6c017c0511b4013608000531ca400821215cd6401065cd03000ae21633c001a080151f007340804c08002232efe788134085b933000040807002fee0005c56e0b801a20a788c0032080386500140080ae0834c3100010c801203b680001c04a8f800320bacac0022087f60006c080014b7c9038800c12cf900206291874000a1797f0001203e09400441ea8ec00f6080f2ff0050f8820e08001cf015d7480120800443004728832c2d956001a4080014b010018813008001f300ff48801a08001511b36f48030081d7ad0004ac800a08490150003f0805a08009c7003dbc800608009d92e7eb0801269c624000802bd2c00300b7ee77000004800a0808dad0124c880567c19d4003a,
  0x1cd4e4015e025b8003f00800d215c62a0800408000c708000ef01549900382db608002205c4fc000e195b080078066b08000c08115eb000dc0805229505c00b008b15400a20d35b8008a080199900569c802e08003130fdc38801e8f739c001212ca68002414d8a000180801e01054270802a081143d00069c802408012b50068c48030081203700282c8104080199702927c80a2972868009052a728068e0825efb00063c802a08000530800071061e79004a080044900c1248042080badd0001c0800a071b4400748bc9dc002a08064ab0004d0803a06cad40048080dda10020c48042082f6bf0000a8801a4afabc00100800e3502ac2480722ade900054080007f02b0c880180814def002118803e99617c001e0419e00006080017f00a5648012d556f0014a0802f5700d0e481441e07c4000608011c30016d8800c0a2cb0000a090a78300003c8036,
  0x8000bf018828804208000d3075f0c808c080051506469c803425128c009e08069490003b8804602706c00ea087f1801aa08002e32615f4802a080075700ee2080260808963000b3c80100822b8f000c24807e080210d0116e8823a03f53402000804799000ddc8016068868003803c898000408018b3000c60800e0826e4f0007cc804802e2ac000a08018d9000d20804a17818c005e0800025160d10803e08009ad00751c805a750ee0043c080062b1dd4f880ec3d58b0000c3d7fa8001005e6980018080385f00c8b8805608000ef08004a9017bdd0064080462500ac74802c18868c001e080a0750034608016080031d0112a4801a0801567037a008040b31180003644b22401b20800a9f00487080340801d09000dc88074052120025c160368000603a05c003208722230001b8801208002930b578c805a080450502d6a0800a13b54c000c0800139047a5480da40ef800022,
  0x87ec400184cc0a4008005ed24002e0800b230030a88050055fb80004080029502b4408008080624b0028f080161090bc004e12acc8005a080bbb10024cc8030081d25d00036c805c01e26c003c03c514000a080094f00f0f0803201f694007c08009051fa10c8024325d3400867aa92000b41d13c8001e08000a718d25c8022924558001a0806ff701259c809a096810012c080079d009bb88018080010f0a07888074080006d080024102cb6100a2080069d0e25a487320818e21000998801c029f4000080b0230008408004fd0237f8803a0813e91000594801a0800139026000801c0800281022338803001c63800260800d5513f61c805e6f816000500800095d3d8c0808205d594003008096c1011364801e0805873013ce08008080299b0435b0804c0294180024024090001e946e8400020e9e90001086cb5000420250ec0012,
  0x806c83003e5880260803dbb00089c80225ba958000c0800ddb7065f08012080013d00ba8480b608010fd002d40804201c78c002a0802263001a78809c0a1a50001e43974403660800a3100236881129d338c00380800095025124801834bf4c003a0802ba30121b08002080011b080013307120d001c080060d031bb48030080306700264c802004e674001c0800a990050f4801e088e9750000608066d897bc05840800cf148c4dc801201e668000a08039a70004ec802627fb68000608037d5003c4c804e080860f0027e08010a168800072080d103007914800c0801e25000cfc804e08013c3091368809802840803480803df304598880b825bcd80024080baaf0001508038080063d9b5000801c0804dc9002d488002080002f076a5c803a08309c500027080500800f0d00341080220800089080008b05220d00320804cf1000658801c08021c70013b0805a0801871005ab4806e0802aeb00adc080360800d8b00410c804e03d4d80562,
  0x801de100c7ac80e805e80c0006080005308001610357010048701490003c0801b65000e2880300804159029ec8803008005c90033a88036080033d04fb6c807e080c365009450801a080068305afbc80ee0800373cffcc08008d7a9b0000401db9800060801d2300d1c4803604b630002c08079a301a5e88040099648001e082650f00072c806e765dc000120800329035c3c80dc43d8d40012171cc0002a08060d9008b7480a8080507701929c801e080091d00966080500829519000a4081b4080293f000b28803808026c3002cd881060800ed500a8e48182c2ace800f6089829d00007481f2085f6a50000588012082c5a30005b48034080092b004a3480506d5ebc0028083fc3100005480620802a6b01637880300808867001f288088093fd8004238f7fc001e0272b80072080443f01fefc803608006071058e8803e080c0050008d48052080016f080023b025f6900500c80180214080ef4d0002a082e41047c80010,
  0x53fd80024080014b02c21080160800313007e54809e0801aa70d8f2880220800277008d9c8002083c493000440801e5eed0c00060801145000ed880120800b891cc01c802211fd3000a20c108c0086080013704054081424ebb8c01ec0a070a300000c8228080a26b0052a4809001a6640038122a440036126428005a5a90640054080115911e15c82a60802b6901397080700265b0006096225000900d605000200965817000010800608033cb000ba480540a2d240006080ee49000190801c080f3410037f8803c0800dab002700807a04c6e4008e081348100291080080826f53000e60800405bf98008c70bf40047a08071db000dac802a1d304800103d0bd8001a1675f400040575f400b6080288100e51080163709bc000c080132d0063b4803c0807d3901896c801e160a2800a808011ab007488806e6f84f400ba022ca8019e,
  0x80019108001f700dbc5006608001072d3e60800c2543a800760fc144002608001c101b350803417a94800060862b630000848020081e77900107c80460267f000360800b651232c4802c0e33740106026ac00050029ea0007808020e704f9708028080819d0001e087100801e13005d40800c089c35f000028802879d8f800200804e170004e88046080010d0c4d348050a636340192253e980006080094f002684803a4891380042080006b117ef4801208b320001a29fc3c001608017d50021c0800c08003d7990498811a028494000808035ef00092c8028081604b00261c80500801271006db480a00806ca900ecc48008b1dd5c00b40346ac001e0804f7b001180804608002a504c64480120802221029370814c0810429000578817e447b4c034a080a673001c888004465120002408009c71577588030080f751003ee8816e0800175178e6c815608070a500a05080024e21dc005a,
  0x800883006724802e0800fd147adb080f0080017f00d11081b2080011b015cec82c208000bf49a868815c46d730003805338000240363f8001c2be9000002080004903a5ac8016082f40500015080020800329005c74804208010c100e8a88058cd1da8030e080374f002a1c805a080085f001b088034080017b01a4608012080efb3003e1c805013ebec009a6507d8001a82d9bc002a16f8e0001e0818f730006dc80340a3b45700000c80140361cc0022128cd000381922200006080052f24f16c8058080116f003c54801a0802c93000dd08024080048b2c1b688012020a5c002408c83c0030085065300010c80520227e800061a38bc0054083823d00036c84f206f72002b208025730275c4808015e4ac00180681040046078c000002080049d1d354c80360833193000070807208008ad01358c804608002c50211e0803808527000902366b00012,
  0x80006d02e8a0806008031190597a0803c022fa80010080033500544880b008c5f0b0000288298082c4d3000228810a0831b3b000064836a080181d010f5080080801391003440809c3260c8001804e608008201af1c0014d7f6840048079664003001de24004c08026f5054dd4802008005fb05a064805808000e3022914800e0d7408002418c050010008052b1000750801a172a3c00fc0800eef001124800a0803b9f0045308012272874000c082e5fd00005480380521b4002e080218502b2d8819806ee6800e6080076d00279481a20800065057cd8802c0a045000d650d86402220803f0b002b80808608001c11b77ec80180800e6b00980c802408135a900158c80820813cb50032b880d8080335f00c618801214fb1400620550a00036080298f09e0b4805809481c50000248002d58d40010208017f3001684805a0800b3f0828088048045ab80040985b780056,
  0x800eb100b2748092b442e000960801fe70236cc80700808f23001524801ebfe0f8004808001910800347022ea900b4080112d02d720815c0801f51000f48802008039a10006f8803c0425300022025be4000206bcd8006408001c10256208032080044502dab4801ec8960003cc0891fed0000f88030080022d00eee880460725c4000e081dd77000920808205dc840018332b2c002029b274005808008a50719c480185b4964000608005f3487500803608bd34001e08168110001c88024080067f025d1083680571c00210085943b0000e080520813c01002f1c80084e1b7c00420a1f1bb000008807c08006a3099510803c036618000c14cee0007808001a539e130808002dad00028a15aa001560f78b4003c08963400080b671c0022131f58005a02f8bc002a08195a3000c608036110d6c002008085db00c454801cde26f4000e,
  0x8122d5000ac8808021f9b800485c88e80078080c57700381880700805c7d001698803c08006d3008dc080120800611442104805c0801a3f01c2a4804c0812121000354803e1e9b50002a1acd8c00c0048e3c00060cc790019c1e1728010ad2fbbc000a080bdef00165080e0080035504d690808a443c0c0004080edc5000eac8042080040f00eb5080080805827000ce08018725e30002a104c1400460808e6900ae30808601efac064008016253114e4800602926800063bba64003c03350400020800d0f1a6db0801c08004fd009498806e080092b1e10f4803c0801003001fcc80280c1c14002a51b340003008158e10032a0802a126e4c003004be4c001e080568f01b2108002197f84001204940800547d91e0004621b51400140806f3d0009d4803c0b080c000444277c0048a229340002082652b0002d882aa,
  0x8002a1005d18801aa25ac400880803bff02fd6c803808174fb0001cc80220454b0000e2d5eac001ed49938000601ce7c0028504174000e23caa0003608168df000d9c809608009770219688064083aa4b00054083e008001eb00ef80804601d094001a0800233010cc080540dd708001e0b918110000048082080042d0fe148801a227e6400220801981000c608008084151f00031081e021383003ee080061f00b934804a12e3600012075d64001608000a308000df079b910060081273f000db0803c08000c115b928803208000d301def480220856b2700021080200800071080016f0dc451001008005ad00f870802c178eb8004c080006d0718e08032080025113018c800c08002f9080042d00649d00120805eaf001900812a6d12ec02ca890dd800384b536800360801381001b7c804627c750003009baf0003c080012508001a30ab3d9008a0802e6f00150c80920ee960007c08007090acf988408,
  0x254e340142172398002a09c76d700000c802a08413290001208030080009d08dd8080080801bef0bca708030080413b0015508016082ed390007bc804401a79400820626b800d80c9fd8059cacdd7000580dddc000020a21ac001c48e3dc0056028dd8004c022ec0000c08097d9000ee88048080031d53eea8805408000a3080035f01d4f1022208024dd015c54801a0910be1000028801608000a708000b50b1bc5000808000fb0800167033a050036072310001e21bbf4008a01e880002a19a75c003601c9c0001e0802b4f00155c800ab827b000660801fb507ff44802c01e814003c0800aed0733dc801c08008bd001f14801482ae54000a0800af1001920801a8c4d7c002229fc8800120800e1d00146480129f576000a2080047f02e194842806fc1c00ee080276b00927083f0085ecb50000f0801e08079f300021c80fc08016db0073bc801a08011f50bad288040,
  0x81d2430001488060151c18003c08161a10016f08018080277f02e960801e08010c900245c83160800d550a99688260021e0802c408005bf080062f004851007ed5b044005a03d640008a080189b00a004802808138470000cc801a2aa1080078083e057000388803403def0001263e1e4000c08034970005dc800e080021d08006d900bee9002e0800aab003f0c801208018d90031688006084319f0004a480120df788007401d4a0002e080008308001a5341755002c08229330005448004080136906d91480089817dc00a00800aa90f1374806608032c9000a38809c08029e902c130845801eaa0037808ec5b1000010805a08155930033ec8018b79074000605524000101699e000425589e400180f492c007208021950028088048080f96d00025880e4080602f002d9080ce08035710045bc8060082163100008c801e3e8f28001607e294004e0202b0000c4a7e58000c0692a0004a,
  0x157d0400b4081f55b00012c8462080023b080d48806e1924b400600801ac901d28480460663900024080365900a698808009c5c80012080013900feec804e6b49580060042b1800e208085a90067d4808a12945000d2b9a45c0002169108003a0800a81031a948092d7ce10003c024218007c08007c301ce008020080352d00514080480802e330021d080160399b400560804cf30004d880461a1684000e08001e700ed70804008003710a5390857828f04001b408008f91976b8801a080045d004c7c80660273980048081ebe90008c880d00233b8003c08002590070b0802a087a44000602af30006608009a96e6c4c8012080005304f1a080502ba5c00022080096b001884804a47e62800a2080043f1c7e24808a0802cdb0007f08004080755f0006a8800c0802ce1003f90803608043250490bc802a0802e9300339080360e3c7c00684a8ffc0036,
  0x80022d1785c080020eed2c00d00800b2302076c81b802327c03840800a310057ac81960a8c18000808003f5008fc88064292920000c08011c5006bb8803608098a70001d48066080e695001d1080140808d0d000398810231d38400a608004bd120018803608023dd01409480020e7ec8002a080e6390008ec80282ac924006c08008150250bc801e080005308000a744ecb1005a08001d334650c801808011c3005994801a0d3a18001e0340e4002a193948003c080147100ac7082c8021600021208005b3047ef483460275d0002005923000362a15c40034080079d0958bc801408002dd145834804608000e9080025900fe89002010e90800c40808e15007140804295811c001ed137000014166b68008202b35c0044080872f0005ec804e9ffbf0005e1cac9400b4579a5c002c0801b47053c0c801808052610310f4802404bb7400a00800b9b00e2ec81ec,
  0xda981c001c084537f00012c800e080036d009638805a14938c0018067aa4000a1353c0002071f2000022080138b000b948006027e70001808006550d15808054bca378004815001800fe0f1334001e02d290001808003d7037f60802e0ace0c0042080006103750080260e6ad400220801de1000810803808001672024008006080534b003754805440270400220801633006048804e0800b9900830480cc0c08ac004208000bf046f5080f20c51c4006008001eb015f74820e080020b0bae10810a0801a6900256c8034080139100527480140803325008dd4806408000df080014b0394750020084276300014c85b2080139f018f808042080df5b002bcc800a0802239006fa880906dd17800440800cfb0ab2c0800408000c516b91880085ac1b8004c0800949019e308092097ad4001802b57c004c026b8c00060800ac180d018803608000a703006c802408190f70002948012,
  0x8000bf093d7480060804d950006f0801808028810009c080544a4738001208018fd000c6c80128fc4900084632ce8000cd72c5000260802b310008d48022022e60000806e1700046080244111d6e480060227880042081e64002c3623e400b4126ddc004613270800328c2ec400042a4ecc0722026668000c08003c701022080220805563001fec803603d8f000b67227ac0054080183515526c8010080043f05274c8030080046971ccac80ec02e9fc006a0800029080080505f3710014080010f00d4f88022143d3c001a080012505cd508046179db4003c06453c001e7d9f100014080044f8036f8808e13773c003001ca340030080174100327c800c08005cf003444801208531cd000150800e08000b3080024b056a1d002e0800257292998805627ebcc008808007d300e5748188047d44073601d5e000360863d7f0000cc8014,
  0x814d73000128813c083203b0007e0819a0809581000644802a089968004e052a540028080d09f002c64808408005ab628cd4807abe7d70001e3ba514000672ec980036080386f000e14804c429ffc00d21a4cc000a2080049da37d0c800808469070000348040117d2c006608002510d64a0807e0506f402000d166c03340a0dc1300000c807408025cf013f54802e051588008608009050dae8480340803fdd00533480843063840038c67d7400780a6f6c00100800d79044cc480560800223115f30800c082999500071880460266f4000c0682ec007e08015672305c8803208008dd009f74800a815a60000230001c004e0804b13000500831808091bd0004708198082b3c30000a080ea0808a49001994831e081538f000250808a13c66c00a8082c4ad00055c800401fc74009c0c8f340014080169300419c804c099054000608026f5003de08012,
  0x73f58c003a08005d5004cc8802c046600002808002ab2e84508014080ceed000c98806a100000b76d184801808009eb006f84814a03549004340804c0102fee8801e08009e3025da4800a02ff28001a08002570138a480b8080003b57cc3c80380802813038b0c8090080894d007574803408001610484a4803608ced2300009080b008003f107ee5080280800a7f18b280800203ac3400060c41900028082ad9f000ba08014c80678006411889000420801ec1005b8c808c080854f00112c80ee0800025080042d06058902ae08021fb00a88c802a08007db0b5388801e080c119003fd48040beb11400180205140570074e1400480802ed3003b6480060800e7d008760800e036f5c00840b48a4003004bbe4001e911020002e080144d000bc48006022f68001a0800101033194801c02a444001a0801fff034ac88022080ba2500b55c8014080365900f5248046080032b16bc60808402ccb80020,
  0x8004cf04c69080880da760004e0800f31029db4803060e9c4005a0819b910002d0803601a76c0014965abc014e5ee900006009d140004e2b941c00622ce660008a04369c02980864b400da140de80084080038f1d28e08010081f1830000c0800e06a444002e0800293329238805c088789f00005080ac253428001a080018d00b7f4805208000c702c2e0807808005fb0044708072080033504bd44806c09731eb00000c800208000c50c67908006032ec4007808559ff0002e4806c22b1940042080048b005288801c5f7d20033608039e500108c80600801ab91515e4840e0801ebb04d62880065ce7c4009c0ee32c0026093f28007808004c101fe88800c13f9c0000c08006d9004868802a6dc9540042027290004e22cdfc0096081c739000188801810757800425729bc002a0803215086d8080305cac20002a,
  0x8144130007a48030080245f03a5cc80e6080019950f0608256080002b2792dc801e08000830800125258619000808007cf04e8f8802408709d9000160804208003e567168c801c2fba6400d408098dd00017c800c2a9cf404080b72cc0076080011b00e9b880d4622e40009c04431800346be9e000120cc18c0008a5c5d4006008112b7003ac4803a0803c850007388060083d601000228803c0804c4b002880800c0804451000348801803b0b8001808080150002b8801a08010f1001c048036080312100294881ae0800d8519c674811a0802bbd025f08815e0809d5b000dac800c08019790045a4828859610400160e4828009208034bb006b5c800a08001392c4330801e06d92c001808085b7004b54803e080204715ec188004afb2a0010808018c10edff0812e0829bc90001e481c60814ad9002898801a080029511153c80900816c4f0025648016080059f064b188020b18428012c0a1d50010c08001a50d2f788044,
  0x801aff002580804a01f18c001e080bdeb000e50802408281570006688004080125f0022208036057e9400240800fd9041f0480b41c4c34003603f2e8004808afdb7000078801e085435900029480840800cbb049b3c80080800eef03553480180ff554001e037a380022b7aa1c00480411540030080501b008e5c806e080121f0caa48805e08002090a2ad4801a0807dbd0063088246080136d037ab4859a0800cfb037d388012683da4001eb9efe8001c082538d0000f0806c08008e92652a8801e08006c50064bc80a482bf3400343900fc0242083f1a500015880065dfe540034080074f0300fc80140460b400220800dfd0015d8803001fc6800627e622400040800a7b172fec800606bfd0003608007736e985c8012080090701ddc0809c080003d08000ad3007f9007808021e501585880680801ea1001088804e475bbc001c080112d20f6dc801e5519580090081caf90008b88066,
  0xd5501c039c08027d1001bfc8030080094311a60c80320800c73008c508016080051b0246b4807425747400340801f910e19248012069b70001e608334002c08004cd5ad4cc80069e6750003c080090700609880060800f9503869c80180220dc00a22eb238002a02ac0400960803fdd016da880c0080089b002978803a2f627400141b8f9c000608011e74748508006080289f00083c804673fba8001a0316dc00040855397000234800e020f20009a086c98b0001bc818604caa00024080158f007ba8801a082e3a50001e4800408071c30016a4800e080046900ab808048081456300373080541ccfe800161fba44002c0800617d8e8e4804cd6905c0026080047f009220810008008dda5e460806228c6cc003a39fa0801e808005c902a2c883a2990bb4014a08046a9044300827c110b78005a32a07c00120731500028080018d1a51a08030,
  0x47b14003cc08005ad0036d8802008021f106f4d88082084dd40032082996b000200802a2264fc0024081164003608034570348e88076080a8d70019a4802a08000a7045d6880060800d1f014fdc802006e89400240800a852440cc804c08007e108008c300240d0032080020b25b2988006080076100305c8030080049d3de0bc804608011d1005bb080382dde40001e0800371187174801208002c52db320800c7cc8e8004008059d10004c8802008004c1010e28801e5ff884004e08021c7001c9084f208008050518cc8366080765500020080100800355004ce080660801a35000d14801418dec401de080474d009e7080080800b5100466080720814a6d00036480125e9fe800180809a7f003ad8800406a62000186b74b0000c066ac8002408002690078f0803608490810002ac800e25bd58000a490104000e0802ec3044518806408004ff00a8908008080008904e5c080e41f5b7805ce0803d33000dbc8018,
  0x800515ac8078801808009430131e880967a0d6c00082b3afc00e80801391168b6480a8080020b0272648128ba4aa400960803571001f60836c080b6b3009cc8802e08002953951fc80200804c2d00067482100c713c003a083a20d00040880020821f0d0006048028021e1c03320801639003b20807c080284902ed288012080036d03924c80121c75e00002cdf6cc00160800ab50063f0801208413bf00012c80140bbbac003a063990003674e56c002460bba40020080041905909c805408060110259ac805e0800e2f040578802a08343c002a08018b3054a50805c5e7128006a0874a7f00003c80d4080b1650001dc8268d1bd6401262aafe000c09c3c60001e0800e0959d5ac803808186950012d48054080472f013444803c08687c00247761f40018080074502318c8022080067f2230988020080bcab0002f8803c080010f080011519ae6100783dd6f0004602187c0012,
  0x8086b300055c801e080008b080028301a961001808007c30126d0809a0801421041cac8404095ccc01c6080014b00d218804e60d76401ac0817d7300049c80160800fb3004758802408000e513f440803808bd9cb000070800a296cf40038080087100472c803001b82c002a0800359004ee880de0800377015214803a043b480066db9d14004452687c0048080055d0343cc802e047a4800660800ffb25308c804408015d70e18ec801008003131107cc80a45f5a5c000601cae0001c088c02f0000d8804408001bb0087a0856e0804031010be483200843640016080059928a6288038c2f6380034080148d391200800882493000460836d4f0007748018080f5b100044480149f2524004c0806a8d00c84c802a0804d410005a0801e080181d007e5480267eac880006090a77300002c802877001c00a40800a1f00433c8066080149f002cd88048570928000a6423e400321666a0001c,
  0x1276740056038ef000045ce0c80038a24bf8005808658cd0000a8807e08008db05eb9c80ba0800059285bb880321baabc0090085424003c08099e500473c807803266c001c080098900aaf4803c0804bb3000b4c802a080022d01d8c880a802e668000c081f3e50018c08012080045500a4f48024080024b01d784802a080008907cb00804a6350a400c413c98c00a208002950a22a080441f3df8004608001f314823c80bc2a1f4c051005479401260218d800161a19cc001e0814ca70003c0806ccfe98800381ad868004608008cb002fc4804e0809b9f004e30804e0e039400a8080064d005ff480020816e730003208022080227500329480305230a4008a087ba8b000168800c22f890002a08005ab04281c802c0811ae500164c801e049c5800520800d210122dc809617c7a80044080207700337080240801253016108807c08008e1002190801a,
  0x8041150003fc800849493c0048080169300323c801816c004002e08014a1000f00807a0805c3900617c801c081391300308480b4083cdfd0004ec80200813f6d00010c80d2031e58010208009c76dea8480a2080041b06704080c0045ac004cc080052703dcc88002080262703e66c802e72d698009613617c001e08000430355208030080006d0d80008074080d01f0009e8804062b1880054080020b00fb108008082e1c50000a0806402b458001408009f74a7a90800408016db000c1880060d05fc001e08006a303c1e080cc038778001e083d84001e022a70004208007572e1a6c822e0c1230000e0c3fc400120801a05157d90801c08200f50000a880422b9b6c003299929000360ee7e4000c03ff34000c080150501b514805a0800fd302cf008276085230d00004c83e4080162500136c801663d26000369b5bfc00b4080dcc7002f648038080060d00d9948040,
  0x86bb5c00101918d40060080055d142854803008fae4006c0800a49007ecc803204c5b8025c241f5001d062ba9004c8067ee001000806c29020a608014080024100a2b8807e0e34bc0076081165f0050d080620802327002404801608bb60002a0800cf72706cc803207fca800040801e01016e608018100050003072f510003c373188001203b88c0054829ee40006080010d030780800608019fd232d7c8090082d5a700060c804a02d4c001201d3080003689e72c0004927abc001e0800a39083610807808005930151e08020080008904ef208046256e6c0002080326b00b69082e0081fe3d000450814008001390b06f08088034ec0010e0becec03f60607c8001a13106c001c0804333009e7c8030080ce210051cc804e08004071d1db0810e220ee40036054be80008147aa8000408002690131d08042,
  0x31020000804877000820803517083e44802408013070048cc8084080004f0800595040fed0162080062b00814882102162e8056008008ef008df880280802c5701c6f881081e7938009247c7d4000a08001012d0480800208000d308001f301ff55000408223d900036c801408028f7000ac4801e08096d3002410801c080694f021dc8805a080100302d86480447e133c0036087df0001805020000f688099c00283c9a440036677448000c083f9c70003c0801413b5c8008408b0f0010645927c003c080023908004930090e50006080136d085980804aafb28c001808a267d000094862e020ee002940801807000ca8802c05fc60000403a8a80018080205f059a188006080ee810007a4803e01cca0002a1accd4001e0991c21000010803008005150502d080160800265007a0480980800139080028302e1250022080029507d790800202e234004803fa9c001e01dcc0001e,
  0x80156b06fa0080160883ce900003c80500801feb08eb5c807001ca94000601b8e80006081bcb3000204801e118800005a0802615001cec80247c98cc005008284b7000064804e04a7580022080047f2d94ec8056057b680064083c90700039080a2080120d03e3dc80c002220c00aa2b6b08034e453fdc01920800e59463e5880c008002c50e8f78801003e568001a0801b230036dc80221370a0000c088608002a08090af001b3c80664d308800380800cf14d81688040080011b080037706985900300801f851454e88024081c8c1000210803c05d0a8012e080e42b00139c80349469740014081133300094480100800815036294803c08018e5004b84803e08007570484b8801e080010101304c807601b69000320bd07c006608000950e5880800a0800287080029300fd5d000208012c1015188802808000a30995588024080552b001050803211576c00340a4e5c000e03a8280064,
  0x80bf330002c88016ba3a74000c080217d00432c80620800f4d007fd08018080159103bd40803608920210000a4800c09e4103000014800a08006bb017c28803208000130ef7f4807245ec60004e0805ad3015884803c08129b50009bc806031a71c00f008040bd00b6fc80de080c14500019080e4267fb805c8080357b012af881040804df902c7b080526814ec00180800cf1530ae48006084d4170000f0800c080b687009c488002080008308000a70cfc9500420800c890176b0800a080038f720984800e0801d3500cfe0809a05709c003c080085f005a548020081757300062c809008011d700829480880800a7f0137f4801807e774002408009891418c4800801dec4000609877000400800a6302e8f081040801f0d000748805208006c5056e8c801e080004f080006b41e99900140802ab90118a0800c0fa8c8001e0804fcf002c2c823a08044ab0393e8867e723be400121e3578002e6f32dc004808004070042cc800e08087cb00da908018,
  0x802531000ef080061d66fc0006057968001c0835a53000060800e0801f91003f7480120808b07000460801e080010708001cd00f62d007802b4bc005a62fd40035e080026b0935ac834a02bf30006a0fa62c0012081485d000a38802c062260008a080a60d00067c802a08003b3074db8803c51bcc000420819df30002ec80fc843d8400222d2e80002c080005308000a326b3e900164be22c0012034bd8002a080377f00099c802c46bba4003008003a100662c800a089fd97000018804e08007376a5054814c0824f850003f48012186be000660815f8500059c806a2eb9c0003608015970104f487bc080121f002bec8032081508001c079a40003014eb60006615ad4c005408be2e300002480060800049080009d031ce1005c080d1e30003f88024201220000a080033502553c80480bd8940002303d18000c0875e00022080067f0cbf1c80066851d0002c,
  0x3cf24001808885550000fc801808013431f5c9c803008000f198ea7c8020080267b0bab2c80844bddbc00720807163001d508028c0b280009808001010244f080a2080ca73000124836c080042500359c8016080038b080055100d7290054024de0003c08004630ce1188134080fc9500628081b6080214f0178cc801c08002099cb04c82cc0805bf300031480463a2c18002c2dd9600034080009d057fa88048c363780024021ae0005401f128002608e173d000014802a251288000603b02c001e603190005408bc8f3000038802a080025f2688dc806cdcaf540010953c04010e08002e75f6e80808c678cf800d66eef2c02760806ddb002bb0804213b00c047a0aca28001a080030102dd84804808099ad00430c800a0db180000608000c101a27480380613f4002e08295ff000168803605d39c000e080832d002020802a0abfa4002a08031730198f88024,
  0x82d4cf0007c0800a080051b4278e4801227ee08006c08035bd000bd080381658c000100b72a0003210bd3c004e6366a0021c0868c3f000058820e080007102d7a481820800f59659ed882bc078ff0006c0801231006438823608175f300064c801208018df0037b880520800a21a8b90480064597c800020308d4000c08032d10629cc801e080101f001120800414f8f80032084d52d0000f480040805d1300044480140804bb5011e4c800a0802c87005d908020080017b0a0a3080400800a9701515080f0518670003c0802275013ed8802408001390be8f0806e0760dc02f2081b64f0002708086082c76b0000f48120220894032a7926b00234059048000401da0000060849b400420800295156030803251cc640004080254f00159c806c08001d300804c802617c6e00022130cd4003c081fd770004bc8012080006d0a350080300398a00044090ac69000038802e,
  0x1000097093580803a080065300f48c80b60800241009ce0805a0800cbb00b284823e080009d02feb0808006c4f004ea080403f0142bc800e0823c050000808010c58aa0008408529eb000288806e1b39bc00420a1b2800289b2c9800208b27e8012a02ba04001a08038e1000b20800a080139f24d6a4801e08003df151410802c206a88007c08146a50000c081b011baa0001a080005306ab4480300801b7f000ddc805e1c43d0001e080006708001cf0915e5002605043800041278000050080b21f008360809008001af04f340801608020890720248368080564b00032c826808068ef0002f4801e213f4800240804819035a30811c075ba80090436cd8001c0801a51004920805a08005bf032ab4808c1e1ff4004e080085d1331a88006288bfc002217a468010ea20e1c0108080582d02742c8104b91b8400069f8a880034096f00001475bd68000c,
  0x80019905a2d08098080062b42f460808a0de5e400cc086d12f00004c8024041cbc001208092ad00c578801e5bc60c001608032c9000d208054080033b2e9c98801808018f5031488801808003cb129f48806c08049df022b00801203fce4002a26f68800081697f8000a08a38f700006c804808004630130748008080b5ab00901c80220804045002b80805cd12418002e189b4c004a2099f801185dd218003001b528022208007cf002e74848e08027af0018e88216086ef530000ac8010084b4c001208003a9893fb880500801583005278801208010af00779c80c0080052f19624c800601c4c8000a0802d9d002d248002081040b0003708016a1781c0044080a39700d37c8016196410000808029f301c520801c01e58800240800e9b000f6080f804b6b0003a0634d400140533540012080015107a6b080e20803f7900d6bc801a0800841482a88802208011c50405b4801a,
  0x8008f50096b880301e665800c00801bf702aa28801224fbbc00340805cdd0122f480620805fd50004d880480c35a8002814d19800782e27f800aa0534ec001208012df302e10802a08018490015ac80121695680046080097101020c803e0800d13154a90801e08003970e3eac80060800a6f0019d880340d8180000c0ec5f801280800d6900182880640800095047790851603206403b00806ca100031c800417d624000e080138700a72080d80671f00022825b34001e080035f00b3d08014517478001606216c001e035220000808008e1005d10800a080024100939c801a0801d09000b48801e0805215003d4c802809d44a900000c80020800373015bf8800c0800a991211e0804808245dd00059080220802a5f0019d480480800097022f748050080238300b98c817e03b8e0005a0f9c6c0024180f3c00f208000118d1d008660080254f0c55c080160a259dd00000c8042,
  0x19265802b208b08d900002c81f8093aa7d000034805863beec0012080815f0002a0801e47be9c0042082ddf900066080320819d290000bc80121000035a29c388198294938018608012bf00454c80ccd2748c00880d24ec00f208014cb33c5f080100800c41008670803c080011b0800257019b49004273eb1c001208007f700ba30800225912c004cae7914031a0df900009008013ed09d7e081c80808e5100227080040b4948001860d3c800080267280030132f0800160801675005dfc809808055ed0078f48088080085d5a55448042080d7800065295cc006c08017e9001b0c8032095b63b0000108172085d1cd00006c802aa3a4a8003656c8d4001208003b391c45880145a1e80000a0802047027e04805001f114002a1bf1b8042a0805ae50053ac83660800313183198800c0800be9008dc08020215b00001c0801139134b68802608001d3012d54802a,
  0xab1f0005407da5800be08075070027fc80060800133220980802a7e6ef400fe080035902b8108018081a981000100801049d3a0003008006f7ad8c80804215396c048008006bb93c2f48036080217d007e30800e25d0a4000a08036590083a0801401fa78001e0800cc70011b48016080001169be50803c67fbd8000803d538002a080549d000b2c801e0801cf9003598801808038050004b88010081091b000168800e0824d690001ac812a0800fd3001f98815c1cd040009e0800c8300276481e409132c007e067bc0012e049b74000a1b6cf0003608003cba1349c801a08035c3009470803608bffc000a080097732397080140341c8003c08016d900209080240802069000de881ce36b68c0214bac3e4005602451800043e4b100060080007108003550e5471001e08fb44700003c80181f6704005660e0c800d6394c8c00720805347000d688050,
  0x5b374006e0800b2330f63880040810b130003f0802c25b578002e098e96300002480060766b000540800fd9086f28801208008e16f3cb48050196b340016061d58006c0830eb30000c08078083d381000330801e087bce500006c801e0807e55005dd880140805cd1000e3080580801db7008e80818808039eb0059f080100ec6700068066880003008004ff008020800a080006777d594809e08030a30007908004c6df38000c0895b7f000090801e0801ee305c8d4806c080615b000ef480420802fdb002c58806e080404005a0800c73001b9881a80803e1d00fa0885240290b000280fd6e00074524bd800901bc958004208409ab0000bc80b4080016104399c80a008152210001ec801402412400947fe60c0006408930002a080594b0013ec801e0800029080008b11d7810020028fc0004c0807ba90003a8805060df2800464161cc003c0c58ec0048139c140062,
  0xc8fc6001d208002f90800329011f4d003814ec54006602ce40021c1d087801fe74861c01c008006cd5ba0f480a80801ad70008c4819e080023908002e3011101001225632c00680802a1300424c801008015f700e1b4800808085b70001c4800608000d308001150211710022080346900324c8036080327b08376080441d0a3800823b5e84006c08005e7034854803e080a6cf0053c08058089b5000383dc8a0000408000c708001070c79f9001a0c9124004c0a7634001401e4c400641250ac00aa080148d27fe98822804f3280150080c4bb003d4880de0805f650002e4848623eaf000701b0b70002025595000b204fac40044be466c002472eeac003c821bcc00040800377004f14800608007277614908006024c84002a04e7b000307cd67000360909df9000024807e0ddbf800360801237016b3c808a08006d903baa8809814654800e2,
  0x8007450024d0806604d33c00ca0800281009930819808000b508001d301482101bc2c95f8020c03fa9000b808324c5000060803208007dbc57814810c03d37401e208bc8c9000020806a08006fb0027b480144ea31c00d2082658500020080780800577044630800a1999bc00180803d0d0022bc801233f5b8001208035d5002e4480020805047002f80800c090f68005808545cb0000788014028eb0001e0800f170013c48004081041b00068480362ac4e0000e2b42fc015c080813100076c82921d5cc8041408002a10a74c080ec0848f3100009880228da8e400a8080dc930003fc801802b6d4001a1ad470001c0801615002448800c0869f0b0001e080501b3a0000040800199013cc880a4080055d009410801ebb1edc00060b2aa8003602630c002a4ae0480040b65ae8001e080011b00e364806808052e50005d480de04a92000f41582f8002c,
  0x8120d7001168804093fbb8002c080bd1d00026080300530c000a8080047f0611f080420c6c4c00060797200016072b340026080c941000b688004c1f920009c080044f00d63881a40823b7900096080c008050e3000420804420915800040803ebd018b1080540800359096fa880181ea87803b40801387008f7080440643d801b4080016700c2a0808609d713700001c80540800047070f34803c08002ab0800443006fd5001608006df05c0288014374d2000600805f7b0042e080b8080a3010036f08008081181b0001a0801608000ef0359ac801a0800b6f384a008102a2fdf4016c030c0c000808005037590f480460803a5b001158800808005571e52d8801608001a305dbc4805c0801e170a072480a608002ab00ab78803e1090b4004008007b5004f44800608002410300c0802608069df00112c80540650e4001c06a20c005002addc00544e12140010bd629400729d9848002c,
  0x8fec8003c08008f50111f080b6846904007c065db400186a2e7c001a88d098004242671c000a08a33000240800097b5d178833c0801ca5010e90803e080c97d00017c800a0800043080036d0d3a410012080545300072c81ec09e91c0026084038002408074b9003b30806c0802f0b004f18800a0b5584005018267401726cd140012808093c7000650822c236fe8005004e9b8001ec70bf40058034d1c00304037c4002c6c2894000608001610320788016087ad4006e0800827032bc080101c116000e6083997100007c800c080391d027ca4809608006cd386210801e08004490061e4807608136e5001a2881860f3bdc01580826b3f0005fc803a08127210009d8800c0804b3b00b8e0806e080068300dc4c80660803ec300225880040801337000ed0816e244164017008004cf003acc82101ae74400be0323e801680806403007e188068,
  0xec1b40014080f4210001c4803008018e5009c0480641dfc7c002c080336b05c884805805732401160800a3d0075f88186093a9401d8081c7ef00009c80120806a9101ccc8803c900f60007a08024410016c4801003729c00682bccdc010c03807c020c27148c00060d138000d208068bd002864809a08bed80018080377f02db88803808268800d653c52c00243c80dc0018082643700024c804a0802965000b5080424727a400222fd828001208000df02d21c801e08005f3289b788054080aac900108080244400e80036ad6064007e39a170005a3d8a74005a3c52f8006202ed2c0040080da290002c4802a080394d0005d08030080032b006c30803808008c31d590082ee83c34402e601e07800184dfce80026029c3c001e0800047080009d044aa1005a1cc57c000672202000520b45dc002a,
  0x2329c0024080026b50c3b48054080050b0bac74802208004a9007290802419030800300801e4900292880060791c4003e0eea20008e08dd737000024804297cb0000020e2e14001c3ca50c007a987bf0007208002572926b4800a08074e7000e5880f6080273700263480a8028674001a0800823bea4b8804233e99c01ec080799100b71c80340800c07035874801e0ce598005608019150a53d4800a0a3548000c0800067080025713c17100020807861007414801e0800c73022eb0802204f1f40024081001b002d9c803023e53c002608008f500e4e88142086343700017480c0081b875001df4857ed81a08000c0800e870af1008058080086900e1f0806e0802e5b000cbc800a5128e0000e53ba54000602a008003008006410163a8802a08006b90089e48022080006708000e50264c10030d6d160001208001010f48e480c004f7dc007a0808bff0111b8805808055790010f8810e,
  0xa747c00d00801d3902199c80140808785002554800a92c22000b008001390800167135f810286071034003c094f5c007887ef4c00bc0c2194002a01b94000a010000250b9a008078080c24b00375081160802a6d05b3f4806a0801ca3001170802c0801c33050a6880180800c6d00191880700c3228003c21009000442d8f080012b9503c00580800eed0012248006100003d5826d8817c08004cf4de150804608016cf000f6c806269038002a608887400c00803b5f00167c8016080022d00f138802c080007108003fb04247100222bbedc0092080069d02813880f60800f430c5ccc80fa088ae801160803c17000bec802ed34ca000360a2ac2900000c802603798801ce084f9870002fc8010080033d0086dc802a08057a101a0b880660800b89014a0c801e0bca90006214b9640166066600006021c54000360800a9701323c801e08018eb000c18828a0800a49008fec8240,
  0x804d29000dec801e08089f5000228803c08021c100ff60803208025010f644c802208013df26dfd8808008003970800463007aa9008207425c000c0aefe400200800f0d0049248006084e86f00005080040801bd71aec9880c2072364005a35d0d000100800301004b90803008115f9002f10800c08005800a808011c5000cd8803e0802fab0082ac80cc0295940006081f35d00024883e2032fac0038080195b000e0c800a4fd400003004b720001a4c20bc0144236fb40016350f58002c03bc600034080a421000438806c08001eb01e2a080a40820ec900012880ac080008b054780827e088bd400b22f706000502000005b819808016173fdc0060080e357000d1480a2080040f00f4b0812e031f6c000a08077d501a52080120808e150111fc804a080123700e36880060800ddb08fc148018080128f243a84804e504a300076a94ebc014c080016102b56480d0080017f01a25c81b8,
  0x83a7fb00032c81ae080a38700af208042154554008a0908b8000c256b30003229cf4400240e7d9c00280586ec007a08a2e9300008080780aa0b000060bf250100000480ac080008b08001eb03cf3d0008d0c214004624af500020025df0001208f8a470000348010080341b048bf481160801931000d608094080006708002230b4e8902e82b3a5802e4080b11f006ee080b4051ae8005e0a7304006e01b5e0000c0800c2f001478800c08023090254508012080024100a5dc8028080028d0f882c80781092e4005a4d28a8002a080425b0315e4804208000df011a00800c08071db009768801e080015100c2c48032080393d003a48803c08010a3002170803c34a64800120801849000b5c80f001e3f400ea5bc880055c080062f002c2881827920ac001c08011a104178480d808023dd000b648008cbab3c003442cdbc003c84b2bc0072080176304ee88805a,
  0x75b1c001a0814cc90006b8804608027e300a71c800c0804e7901d8a4806c081736f00146480140801bd71e4dbc82da080025704f290804808efe001a6081fe7f00007c802408000e90800191035d050012080028d0443f8803c056d7000700805bb1000c308098230660003a083e60f00003c825a08014a104cfa880520a344c00360801999017a18800e08f3757000034803a0800115049f98800c92c2800042080295d00561c81b80803cd10003f4805e13d61001dc1000071311d88804c06a0800038793790002a081a0cf00019c80d008007eb0bcebc805a08014710f16f880140805c87001040813008016c3003ba080443c9b68004c08108f5000240804a081dd25000554802e080029308003df01995100060c351c003c0581640092080d0bd0002088094080b5fd00030080200883e1b000140800a0809463001fa48026034a6000246022d800100800a7500b83880b43a9170005c041bd804fc080050303c6608032,
  0x3460800060350c4007408004c1048e2c808203def0004408fc4610000588016080980900792c803c16920c003c180000761d8d4c036ca6860008009266000a808004692e2f7080acbb570800621d9df401f2080092f097ab08016561f6c00120800241089a008024080c41f00058880060806631021084801e0804fd9034cb0808008752d5000070802e0800e1d04193480080bd62c5000004822e2c62a8017a081ae670000a480243d780c03a809115d1000014801c0b5614000c025a1c000c08297d10000cc800c080017b27e064801e080052f0911a08006080042d023e74803e080103f000f9880be080003d080008b19607500062fa690007a080034700aab481f2080567102d9f8801e08007e101f5bc80d20811b63000158803c082692f000260800a08059f301794c8018297f6c001e0804a7d0007e0800c0800175078588804ebcfc3400240801fff0012b481560800f95358ab88110123fe8008e,
  0x8004250188d0806c961878003612597c00060800edb046200800269ba2c001c0c97bc0024083ef810000848012126d980038057688000a080dbeb0001448006080f10700022880240800eb70cfa80804894443000020279dc00f6163a000034080032b00622886980800a63008ae8806c081f09d0002f08016082b4c30000b4800e085303f000218801e1dc2cc000a083c71b0000488090a06878001821f798006008048e502ecc8802cc976f000a824d4c0002815405000360818805000aa480620929401000040809c0dcad8002e02796c0026080c9970009a0801e37f7fc002e203508002a08613bb0000b481b20800137080055d015d31022e0809095001cf48064025284003e827a500058080006706f8408200080035bd5e54081a808000e9080012501665140140800dd547cee880f610a2f400046743ac0024082e6c300084c8068089a59100002c800a,
  0x803c01011b2c802613e328002e080061f004bcc802c080032b007fb481b0080c4cf00262c80900800727003ab48040d98abc016408072b3017f44818602cf20014e02730c01343dcebc0106080492b01acd0831e0fc4a401440800503003ce4806008013d5003804803c02b944002c0bceabb0000048028083472100039c80140800fd10249a4802203d800000e08040a300097c80120800c6d1753408046b200d4000c08000f1016014808a0fe35800320802ff5011134806606968800243ea8900016080062f151b84802c6fb0b4000608001df22c40080220329ac002c08035dd002f2480100827c4100018c81580802b3f008fb481680bfddc02281d0f74032a0258a002883da0b0001008021a100de9080120cb2a4004e0801855014eb0802048b710001c0802267003228802c1142e0002e1bd104001e08014b7006978800e099cf4002e,
  0x806b410015e0800a09314cb00003c82240805da301338480520800a8b12ab6080ae2db97c02180806475001004823e08001eb4dbb18801aab25ac0076081aa290001c88042349a4c000e026498000c0801a2301d38080160803a0300582c8008080152513e5d480660800ce5213f98802a0805815000c2c801ec07f48002e51bd3c015c08022a303282c8074084df7d000044809408005db002d5480d4081bbb7000524804c08093b300030c8480080074b00264c833608007c3007068801801de380002080eccf0012ac800c0a654c0042080114520be88801e09ae1c001008004bd148d64801a08001bb1d4778803c080010f01f7c08052080139f015e04801a080c5750003b88022080079d002a3c8032080a1c500de4080d208011c3000d3c800a080f4df000fa8800608057a901565480380800c610028548060080115901a02c8028080917b010dc480140808a7900733c800c6550b4004617af30006e747acc002e080038f5ab7d88042,
  0x800251048054808aac5648006608003550426cc80960800a49ad2fb080660800fad128664802c1516cc001602454000120891a8f0000548002080132701ec08800a08b98910000b48062080008908000bf02bf4100f4c0ccd8009208008c30ae8a4816e08214370003c8803003aa6801fe080545500106483ea2eab8801da08007610186c4801e0aae693000008800a08064ab010e0c800208002c509722080580896100090b66790001202c31c001808001cd176ea48030021dec001208052ab000bb8804e01e3540006080011506f2d08054162eb8000c080011908001a5017d9100142f4338008208010e701b60c80020801f850009e080600800d2d02282080281bd8f0000c08004a301fab880321b295c005a0d8220000a080826f0010a4803c0800f470c9d7480120800cbb1069508006165c5400241bb7b400361274d00012088990b00009c800c06d53c008a08017412345a08080,
  0x288fc0001e0802bf300693c80140e9e6c000c080481303feb480120800d6904cea0812c0804f0903cde882c401d3c0000a0802795002ed4800e01af50002a8b4ef400880807dad018024802a080100f025bd8807e0800295073a34804a022a7800580809f8f004d5880c0080881b000588800c1ba500006808027170785b0809a080076106707480e6080107300bc5080660800c3103d15c8024080019908003a101fc85009008f9bbf00001c80725f60480342080006d40025c802e0815677000888801a080265301342480d60801229150fa8803608ae4fd00005480f2640888015c0311b0001608024cd000c9c804a0800f6b02cd108084080d12f0012e880cc08012470d47d0801008004b100339080c608022390cd50c802408071e1003a2c80902e7964018808006fd00fbcc80c008138230001948010019fbc000608008a502c82080240430f8001813fea800123251340012081b77b0001e0801e0801021217bcc8084,
  0xa16a200010080036d259380800e04518400300801bf708251480460801223059e988014085800d0001908048050bc00088080016100abf0802c0800cb98cb8588064080cdc1004b9080bc080233300093880e483255001f00f4c500266080eb3f00011c80520802ddf01ef008032080adf9003304800a2d1c98004a2947fc00c6087e1ed000098802e0801387007cbc8048080341900e5ec812c08000fb00ec0480e01bc134004040eb940150038184000808003f502af2c80a2090257b00001080301012d0004c0888b9d00013880d406f590002a055afc00060297d000360801db70039748010089206b000024800208000bf080025902daa1001c080094d032e6880b608016d32a65d4800a082bff30000788018080038b2f47c880300622f806a208000672784cc802a080959f000480800c02755800440ccda00006206e6400100806e330005f48008100264009c03c4540016,
  0x8005a7009d388006080534702700c802408004a902e3748054080075500ca5c808a40c3c8006c080156504f56080026ee2dc001011c8a4001a6ca6b8007c080004f12d410805a0e51ac007a08017410c5a08800a0808b9300074482f0083953300022483522f697002e20801c2701a07c802c1f7c9c001e0800b9300293880042d34b0003e0801b4115ce6c800c0806dc300c85c806a0a5b2800860911a7300004480a608f4315000030804204e29400300425ac00560847e3d0000e0802e987e7c001a08009ad00bb30807205dd3c00246e044c003a025a70000e080f485000284802a03b480000a060024002409e214007a03d390000c08030010a187880f46c1530032608023d5001934847e08005d5006d9880ae080074b3ef6dc80240800d69002664801e0800af30b8368804e3890040066080028302f6a0800601d664000e08008bd0022a8806c,
  0xb06dc00180801ec70978cc8038080e90b0022cc8024857e6c002434286c00e40bdff4000408b4f4300006c80fc0813f0300096c801a03b588000c1cb0a0003ab9db4c0002080b1190011d8808408046d3025de08064080264b002e98839e0803cc7000cbc817a4801a80192080c7cf00247c822012270c00084127fc000c08d25db00004c802e0800053080047f065f4100080200500018080de41000200809c65fca8001e05bde400226304380008056108001c0800949207c00806008006cd002dc080568a6664004608009590044e8808a0804db10096248048080003d0aed4480840599f40032080061100ffb8803a0800083148674854e080789700bc3882b60383040002081437b003928807208006c5acde1c8034080035500855c80a20800cf171fcb88032020c44004e08000bf472228805a60ed34000c08002690c1d748012081843f000118803004b9b80028,
  0x80e90300066c80060831d7700055880126e739c014c080357b0065ec80fa1485d800b008218ab000c588034080024b3276f08038bd8ea0001019d040001a40ffc4002808000e901dcf48020c5dc4c00420801147014138800c08011d704dc6080a80800b9904039084fc067698008c09638000549ddf48001608014bd05ae4c806c083264b00081c8032080325d0013f08154288fd8000c0629d0002c080961f001f48801e0800e173f6f14803a08009230026288006080493700117c800201b968004808005510e0348803008006cd006608800a080035f04860c801e23935800020809665001db4807e0800fb34041f8806a08005270857c4806208033ad040dc08156080696b00a54c852c06a35c000c08009712dbb4480021fc8a0003003f34000160803cd101f26c8116080fbe900075880160805cbd015aec8060080ef4d0004d481ce0c31e000b40802983008868800e08005f300281c807c,
  0x800f31005390803a08007570466a481f2083d375000138810408013c3049130800c08001a320429880040803d43001bf08074c028a800480801bd90059188006094e5c00ae08001cf080025f022451000a080035900903c80500802f6f008d7480343fea2400ae1628280002081b451000104804008003710bc0948134039c1c009618fca00016ca4c6400ae080022d366d3880960806c650020c4828a01d668004008c8d2b00001880a20467c4031259d3f000da64667c0034080024b08006fd007a1d0054796a7c001402b15c000608001b106ab08804e080a9c1002c0c804c0800337011c34806e0256a8002e080169f09e4e4805c080021d08003d1008a95002e08001b7015558816e08069e300042c80380819c3d00058c80de0867100028080074f00246080447521280018023c680030080236b064dd8800c08015970fec3080a808129d30000e0800a0dabd400f208018d70013788358080018d0111488012,
  0x81e4c100057c80020803899071480807608020ef002e1480060c3198001a080f605003ee4803ab2662000a46daed800463cf4d400a21b0b58001ac6cd0c00160801efd00c0d8800208068d700794c802e2134c8008645c80c02761eaab0051c030d4800340803ffd004ad0801e09ca01d00000c804e0370980048ae2fe80006080371b003f0c800248e04800120801855000ba480160809b8d0001c8802608004a906c73c8018080118109a9248018080058fb76ab4801601f950012604ecfc005a08305d1000090804207ec0c000c08089c3004494804208000c56b0c708002056e64003a97aef8002a080134f09810c801ecfa3c8008c041a5000120a117c0016029040003e0ac7cc03348c5bfc02d8080b46b0003d480280e3db40030080a0e5000c5480960299700068080f89f000d00801c4479d8005c,
  0xf0454002a0a318210000108018d4d5c00054c0936800c4080013d770c708162511cd4019a08000c104385882f40800cb9003c1081d80800337021c0080200802a4f0005c0800a0800e2702211c804e0801b59028d7080500801625011cb0800c08039a100224880346c46b000506cd690002e0800107020b5c8020080768500145c802a08044ab00332081c2a1e8140040022d7c0002054cb8000a08030bf01a0f48012080283f0716a0800c01a0b8000e08e9b0900001c80c408001e7080035b00f475000e080089b01b158801c08006070543f0806014d090001e180001346293c800e080005908000fb0c5ca9001c0227400170097e2000340c5e68008a0800641060bdc801408005cb314c9c8034874b3c01c402134c04200305e4009608000df020fe080160832ecf0001a480360e24580024153600001202f3f400720800e75240fa8802404bdb0000c08006f70061f8808a,
  0x8017952ab93c804c05ad74001a0881a4f000118802230fe7c00122942a0009209049c002808010b10e4b94805002b5440018030424001c95676c001269e7c00020080031301ea00801808016072bcf90800608005090055b480460807859002b9880de08124070027b4849e08e7400008c6e2f0027602aa9c002e08032cf001f38800e08968bf000044801c0f2db4001408168dd00017c801e112c90001e11ad64005a03aac00028080001d080017566e8b1000c021a68009608039b30055ec804e08095b9000c3080180766e000540eaa9800b00801a05002d58801208019ed006c2c8034080b5e7000894800e080352d009b90801e0ecd7c001601e34801024c5294005c41b84c000a0205f8000808144670003c8801614123400860806be1002b308046080f667000b94807808476dd0001ec80240802ba9001554806208001b73ab4588072,
  0x80238f000d40802442c0680040080022d0800359006709001a080098999223c803c080016f009d0c80fc1d1f6400be08013430048a88002088034002e082736b000a98804a2529a4002408009e30a5d5480460800925387150829088ebb0051c8d55a80006b9b21c00100800509010e548054080009d02d48c801a080cfef0022f080b808001b7053f408002084733f00008c801c0800b9900270c80680811c17000ca4800a2066a0001e07005c004208023ef03ed60807a0800059080025104d60d002a087910500008880583b26f8003c0b22f000320800d1f021d7c8082032988011c08001399da0b080040800b472f2188807a0800be90019648034080044f0535ec801e080078b01a670805008001f331157080580801faf0a12208008098bd00070080002f08000c11f149100126802140072080015b08001b1026f590188080141b007ef880a6080033b05132483fc08007e1003ffc815e024fb8015c0801a87136660813207994c0054,
  0x8021fb0226c4803a23418003081da5900498080153d0011c080e408018490013e8803008001af075c388034080c029000990800805c62000be0877bc000c3a9374004e08000e30354308014082d32b0003e8807c463e9000267f415c001c8f67cc000817c81c00342800003c019bc8002080410b01159080a8080036d06680080340a3c3800080802ed30051b8801c08015250062d080060804e4f00638480320804a87000fe080be08034690016a4801e08013bb2258e882040800bcf44f52080d259309400300802fe70174fc85b4080004903bfcc804608011d101bc7880203c9f38002220f73c00260800943031d18806c080563f000c8080a001eb40000c5103a80048080094d020388802615406c00101942ec0002080259f0d9a0880460801afb01728c80320803f3702b958803a65a00c00200801f51005adc802a05da90001e080074b00877c8016032d180044,
  0x8001610d409480360800269036048801408001e7036e50807e080136d106ea4802a023bc0015a080060700389482ae022930001e32bc7c005e06b9580020080074b007e6880180800e7500375880101009c8004e0800551005c64803e0800acf0158b080160803463002d0c8008039454005e3dbc7800441119b0012a080db1d00012c800c2787b4015c08000e50faadc826c08e9b85000014801e080a3510003988054080cb87001e108018080007f08001af04ef8100180c763000ac081b9910000a883da0580fc0172080061f1906e0808a08001f7080059500816d001e0a94d00084080d3a500133880142141200090358840000a3450cc00387e23cc001815af3c003064bfc40024080125f027cd48034bc67cc001e099fc0002c08332a100006880120807385003c4c805808009230025bc800e08090b90003b8805a0800da33d898c8130147f240036082395f0001f88002,
  0x152c84009c0800737002df4808a028c18001c080c115000690806c080045500568880a402fb1000961bec24002866ff2400120800167096690801e080015b12a2b4802a04818000b00e85e0008e100f2c0270618c84002476f14c000c0812e230018848002080064700574080400813d0b000240803205b31c0042072a48006a0801a171a3ed4800e08001df5654d8801e0800305004994806408004c10e0e8c800e06f62800480809ac7000ed882b680bee4003c2966c4024e080016f28619880d608010790406748006de2b8000b408013670048488038029a68008e3d4e2c005608174b50000e08066080d99f00175c801e707c680018032e28007e080a7b1002f6c801e080024100767080300801b7f0f2150809008003a901efb0800a080a99300075c8174080100f02a87c80141d15fc00222748a80072080029302262c82ae0801ebb021ff88052,
  0x2fa51c0030080298300b82c801808006a301bec480660887c2500006080d8080340f00807080780802b4f000780800e082bc0300007c81fc08025270171cc823608004bd003b00817e080011904617c80303428dc0020378854000a080107b01f1d0801808658cf000060801a8ac3340018d870c400a6080130d01bb7083c0327d5000c6433344002c08042b5001174800c0cc19c00060800b8d16b0988034022980008c0c9508000c081480f002c3080061113a400547e972400180800c8300400480102bd124003805eaec000a08001af59e9f8807a0801981001034800a085cc3b0000c0805c08112eb0003b8808208010c102fb2c8008080be0900020c802a080cb170001608060080003bb604e0805a08087a100602c81240caa34004208000a30211e0806602a8dc00bc098a64005e94c86001fa01f904028234bd18003608061ff0041bc8028080199907e564802c,
  0x8008db0f7e6080aa0801d9f0d8b2481c20806c3500198881ec0373d00102080156500c104802e080259705ccd0802c22d4280016114f8400060800359135d808050080009d08003050a56e1003a08001cd164d3c801e022ef000542294b800480918d800267658d4021c06c2ec0094aa850c001408121d5001054801e080015dce21d880160801af300375c803c0517bc007e080076d01714880200c816801c6080134300261c804401f454000a0800fbb0db5a0806008062dd0074a0805a096594015e21869002bc02599800d403331000840807735001418802811926800064f760400240edccc008611559800160802f750266c48072080612d0008888056aa3b9c006c39b29c0126081a34b000158810208008ef01d2f4817401e9bc006a08ca4dd00001880380801543004b38806a08089510001a4800289557000341b3b880006,
  0x2757800540810d63000170801c09c5b8000e08002cf08633c802e080007f0882c0805a08006d900f924800e080684501b130802408000c105b1f8800401d4600026080028103c8bc805208043cf003450801a4e1c04004059b50c00063d2570001e05cc4c005a08000130d2f00802c2bd40801da08f2aa9000044826e080314b0008e8808408002870085b080e40803c5b000bb8818608003df077934819419d5dc008a080002908001152a9a0100460a2da4013e9ee1e8003c07ff8000120894fc001eaf4be0003e0800515680254800c5c04bc006608000ad0f43c0801c08016bd134f88803e5f3a1c00300840aff0004cc801e0800119013fd0804608028bd02543482cc04434401a408062650074e4800c080378d00060480c04850540082040c38000c1195b00044080ae4f0083f880160238440072522e2800205e85f8000a18395400a2,
  0x80032b03c268801608004930194ac806c8d2d6c0012228f30003208199bb00008c8022080310301324880ea08960250000248042267b70004a0806fd3003574801608000e90800151024bd10002081fb6d0005748016080144507cd40800608036af00c1d4803c08012af031704809608003730211b080800809d3d0063508162081a70500089c82f4080c55100064c8414079fb400123fecd8001c0801afb0271e0801a080015b036e2c800415e2d40024081c73b00159c800608000ef26df908108080010d10fbc0803201cc4c008808000df0939548078080250107bc3c803c080040f2ed2a480187d1c9c003006c7a40008080073709cd9c801802a064004008005f3012f54802408693e5000024800808034af0009d4804c08011e70292bc80f008005fb31b8f4800c08c0d4500003c802c0a457c001008e404002a7f6620029444f0b801a004745804960244d40002026de80006080a56100080c8012,
  0x88fa73000038802e098f49700000c80020b9d98003c0805bc901adb08058080158f01eae0800201b8b4007201b27802d077183800101713a8007808014e32240e880660802f05014f4c8084439fbc002c0a078c006a0800ceb7c7b9880360e6a24001e82d820007e08270eb00054c80f00800c9d00c7d480bc0802b3d000f74801c89f8140012080006b3cff90807aa55a14002a080430704b8c88012083f7f90000dc80301e3f7400540fb29c001003c54c0746083783100005080360d6fe40004080043f005e5c800ebf5e40004c08008f904b768802c6c4f70001e08133bd0012dc800c080064d09fa3c80540436c4007003af5c001e42b50800020807db70105ec80e201a79000240804b6500de788014080480b000d00800a094e3c000e08073df0008b080c45b5df80054081df75000c60801e080a0570007a4801808001fd09fc6c806e,
  0x80364d00627080541a94a800600800269025008806e8f686c000408000e50800407034855005a02ca9000246dd508017c080010d2235d080b42afe6803f06fc608001e0801c1302f0b48046075ea0004a080265300083c800c0800bdd9f4f7c8046080098f0d7a48809c100000b2c8350806c0800347203fb8807408009850b3630807808006f1011d4080280864207000030803c0801093004e7880563abed40030068df4006608000b5058520801c071fb8003608026c300150c800c031d4c009092aa5c00422994c000a4080060d0724b880280800c830c9cd8801e1d360400369e7300024083ad800014107b4800780b09e1b0000088022333504005a0803b11002f70807e1f5084001e08001af0800617011e3900ae024d5c00480200dc001e1c1370000e08020470fd0048018080059f002bf480fc04bb3c029e08004b109dd10830208002b308003550131d50012,
  0x7bae80018c0e00800880827509000168804e12d2b4000e0231a0000608085e1006a3c8006108c58004e0835251000094804c0801b410009e4820a0805551003c00803e290cbc00103a313400e603d2b8001606255c00020cd148001c02dff000780807e43000b408020080002538000080304dcba001da080157d06329c80184620ec008e46fe60002c0241e802b6954e04003e08064a3005e6081c008078950043e0800e077d5c003408716ad0000fc80122543b80084023a9000680816d2f00026082fe08006d9005d5480ae08012230e9388802a02ae04004e0af7b800685c30a8009c0801979002dd080280800061080009d2118c1002a080159b0eec14802c2853dc000a0800727119d008024080008b126df8800e080259f007e94809029b744002e0804ded006a208024a5b1a8005c081c5dd0002608210229c000028,
  0x4d334029a090ae0001a0c00ec00045a01ec003809133c0030036eb4001c1c15ec0032080560f0297e880040bd57000080803b03037ea0802408545230002488046980a0c003c4da6b4004a080f977000380800c0801ca5000bf8801e180f04005e08005e7006ff08020080001d196bd0803a08001f3ae633c8066089133f0000f083540807b3b0172f881b80803ea1001d788030080460101d8a880828af624002007b614006602d4480012080521500316c806008552c00643e040c0444080003507029c8026080ace1005f9880220803a13015fe48008080023306ee9c801208091db000430801608000e308000e914c9f5000202b6c0000a08e2b40006080037300a9e0801a083334f0000c4804608008510177608006080078d00288c800e0800c73985bf8805a08e1b7100002c80a0609edc00922f4220027a5d662402ca081e2650000a88002081ac4001e,
  0x80074500b9e0807e080bc6f002f84804c080010d031d948078080008312ea6c80a2080028700a09881020bf004001407c22c007801e014001808fffbb00004c803c0800557027b5480120800bf5065bf0802808361e700012080320800ac1010bf480121469780012cae454007c05e58400a2080cf6d0089e880068bb1a4012e0821b09000f7081144f028802b807f85800f608127f70000dc8028080215903512480300361bc0020c4039c00463aad90002c08029030026c880a81b6d58014211dffc029c72e59c004c3b3dfc001a0809041003ce08058bc55f0000c08003b3005ad8800601bb340102080a427003858801e33d5fc0014081182700113c801606d7b800180800029080004f064c6900140808c0b0036a080041273c800ae023724005094d59c0006080815900b5d0807c16b828003c0800175080017f035ee100440962c710000288142,
  0x81250500096c80c62b90b000380801297021820809abe89fc03a40800cbb018cc480ae044308009604c91c00f0083ccf700004c80100847a6100009c802405c88c008a0800191009cc080180826a95000b7080060800bdd00ab6c8014080068339520c800a0800089080010f01f759002004d828000a78d5fc000e02bca803280800577394f9880e408000952ea7c0801408024d7002b48803c26a520001c0817d2b0006a880a41305a0002a081bda900160c800a08025190343388276082452f0004bc840e0d54b0001a2858bc003405517c000808043a5012b8c800a08012310059d0800e15c77c001c025fbc000e0800025080017550c501002e080345708262c8032080a41d0008c0802a0800c614c2a9c806002c014000608000ad0b6c2080600804ce7012020801218e294004208096cb0019d8805427a0d000160800269005d0c8026b2a7e8003408640b10000f080020827bbf00050c8006,
  0x3912b805080808fb3001c6880d808001a5020658815e08040b10029fc80fc03a19c001e06137800040801d75047e20803205a55400940800059089eec800c08363b900006c802411ddd4005a020580006208165b30001c4802e29e92000081d7b5000489e46400010080dcc7004560810208b1c4001e0800b99789ae0805608a15b50000c4805a080084100ce0080c490364801746a1790026c0800b890045f880dc080004904d70082ae08045310005cc801e080044506b5b880160816e07000294811006137c00247f2cbc000a08001f7010740800608000a708000ef07b3e500444b7f34002a021238002401e230006408003550096788018080020b00ea18804a0801f67003efc80908c409400a007fe9c00208c65c40012086755300004080e20594b400860bf47001ba0ed36c00a4080872f00127480160800097080048b01f33900080302f8002e,
  0x95a82800ba74a84c00c608e4f95000018801a0828a57000674824c0803b2300a0ac838e1a97f000ba054cfc012e0800a1f0335e081200801e490124a08018081328f002390803a080479902b9bc802a0803367004458801e0800db7165d2c800608000c106e9a0800208002f5080033700f35d00ca125208005c1c1d5000600ac030001e08004b10062fc800a080032901ab80801e0805989000294803c08025d90cef04801e08004ff03dd10801408012af001658803c08010f302927080224f062c007e92973001fe5f175c011608022b703845880ba4f6f5400a60806695001ba882c008019fd020c48803601f88c0054080a3ff002bdc8012081402f002210804002e230003211bdd4002408c6c6700008c803408053ab0002c4801e0803bd10543c0802408eee890000488042080036d00e3c480440276c4000a080030502e5a88078080064106d0c8800801b87800049b68500096080247f035ae480e6,
  0x3f43f000480800517030620801c08008bf015b588288080033d006fa8809c080be6f000ae0813411fbb800d8080ddbf0001a880ba19505c0202067230003235216c00cc1c5c2c003a11fee000840806ee3003a0880e4080009d020df08068dde9400058080016100e9d0803801ace000400239a00002080135d005ac48012707158004612f18c00146fc1840078c1f18400dc0805ae50079d4801a0219e80022096745b00000c807e080077900775881e602c10c00ea0d0068055ece3904014c0804db300845c8006080007f08004430651f9003c3f54d0001818ed80000a05c5d4002c45224c003408000590af1048068286114003c9302e4000a0210300036050a84000208002ab0069a0806c08693ad0000f8804c080444b008eb0800e07eebc00d20807a65015c10800a0813531000a2c801e08068590044a08024,
  0x8009fd18022881880801237015d888232080006b08005ab02519501ec080041bb90934800e08001cf00b35080f00808a8500abd0800aba0ef4002a0808ad10065b880140800e7d074e00806c08043cf0057888004062b2000140569a8003a17f994015608022f70aa47881e60e4f24002a080163d09d2d88032080135700283c8072a68d1000100807bd300069080620800edb18121480420804325000928803008345c500047880160814e2d0009cc80926533f800480396b8024c08003dfa84fd0806401d628004408008db5d46a0802410b868001e59272c002e080613900960082a603516c0002914330005430f7a80054091ce63000020804002b4a0002a10da5400e608004c700a1c0804008001371b0b40803c080277f0021d8800e0800d3f07205c804811f204003a20fd480026037744004009f6cc0092080006504f58880120805945000e5480d60800359004ba880bc,
  0x800125017e14840808006550aa394824e0801367015d9080060800089080013901f50500a2081196f0000e0819c10c3c800900813c01002f28800208064030015f4801e08036b9017db88034087a5a50001208024080388f008c58800e1418a400100e5ecc00320802d3b093ce88066080ac2700a24480160802275003000800240e044000608002651588d080520811c9b003d448038057374001e0393e0002208000ad08001390b028d00200ca53400b80801ecb00114c828e46b210018c080217300883883560803eff000bd4812c4a7c14000a019f200006262cec00200806f1700409c8018107c44001c08020690c37148056080115900b600808e080005303f174800e0b2928011404f7e00082080c18b001cd4806e0803821003d4080580c5d300002712c1c000a4690380008080102b0272088078023a380010081f84900010880ae06270c0054537d74002a1918800054,
  0x803001001bfc80b408079f700f9e48050028a2c007814e33c00c4080016f0100ec833e08a6433000058801008017f50039a881f2081257d001ddc80681f75b4001c080035f00a1048008031834009a08016eb000dc8803c228150002a1411140026080035911a290802e7cc5840014080276d0020148018083dea100014c808a0800c77016198800a2cc70c00c608496b10000d8802c01f3f0004e0800097031f9c803c0804c0d000884804e0803071044d20819205332c021010000592188fc81002c2014036205ba18000a08000bf2378dc80260801517002e588010081458b00136880140800905015ad0802808003d71e606080a80802c590018908050080085900b410802e0801e95004cd480320a7110000a74c0dc004a09e6f49000008806c4221b000180802e1f009e00813c080023b083ec8801e08006ad1ba5e4800c0800cf7005b148006139c38000c08001c15db1f080b602626c0064,
  0x8009c70301d880482e9d08001262f1740052080396b00402080260a4ac40070034bcc0024137e44000e088bf9f0000b08016080f26900039c8050386efc003a649d700012044afc005c08005d100a0cc806c0f751c00540a576400e4083144500011c811e084f363000030800c82edf8000224652c00a23e02d0005808050930066608026267974001e053638001c080083f01dca0800c0e9b38011a10002f5066dec811a0bd2a00488480730007208009490072f48022037c680026080007108000e37e5cfd01ae08001750a8c0080b4a3ddd800320801543045a2480460800bfb0043f8804e08c0f1300006c80362dff60003804e7700006088a5bd0000ec801827989c002808000a301f3a480740817cb70006ac803a0813d9300022880324323dc00c00800cb9108bd480d858eb5c014208001cf0108f080384828400046,
  0x800959002474801008005b301b2ac800e0801d3502dbc08046080189b01350c805c08001df72520480461aa270002a0808ff90026648026080007fa2143080fc405868003408005ab0114308018a2b4c0002a087cfdb00003c802c0daa8c007e0293d804120389c4004812e514009c139aac003e08bbb00246080058f11dfec810808016eb00ffbc800c120f5c004008096310065348042080201b0b443880720885e13000084801804098c002408012bf00bfc480180c21240018204dd400060802da1014e50800e080298f01b08c802a1d5b4000420873cb100008c806c062e9c005e555648003208013af001394802e080017b014058800c08173b10011d0801823202000803c75e0003c080b9ad000f08814238019c01d40800c5b0012cc819808001c10080ac827805e8c4028008003fd0223d4800608006a108ded0806620e5cc005c7342dc008a,
  0x4adc800405a9078002408652f300003081040803e57008d888058080275300c2b8805c0804fa900e1e081201ea8a0026e0801763000e048038080486d00330482140800b5700a7c48014080544100043c806410e2dc003e01ac80027c98343800961e1f7c00643a79c40062100001357fbf0802e080023900761480420804bf1001ef08054025188009e08020a1001684800a08001b789980880121415f400180a0a94010a3f4a3001184619a001700832911000080802e0806bef0006b4802408010a5001eb480021fc1a800940805b4b003b10802a07716c00c808111e9000dcc8196083648b00036080c0080016f01cb60804808b8fcf000030807a0f93a40058080061708007b5003b0500329cad6800b20800bc304eb4c8044147284029a080135706318881080803871000c88822c080118d0045008042080002f080003b47dbdd000e061460001e0b777c001c0801ff304a3048038,
  0x80094d52a69c801c02ef2c005a080010d38a888805c08003550082c0801c1ac1d800140ec360001c08000e90329e88084031920007a080103900232480a6020220007a0801d3f000dac8102056dc8009a1507a4001a080006b071900802808005cb007dd080de08003fb006aa4806601c4e8000c2b88d000720817e4300051c80f003f7d401e608005a7002e8080500bc6e000640800e17060438803808d6f800180a110ed0000088078080019121cf5880240d2dc0003c0801b831a6e18802a2746dc00fa08000252c0280804809fcf0001a0e863400821c3518006c0800c5f2b57e081940800a398e70a882e012b478007e3667d4007406c764004e02f548002a080008b02966c800c08009c701b7f4803c08222c100010c803c938dbc002e08031910039c08002952cfc001635517000260801d210682048004180000b60ce348032,
  0x45340003c0801279001448827c053ad0007e0802f83006464801201cfd000fa4c0e2400143ca934000412b06400120801af30710e88014123a40004605841c000e080018500e488802205e64400a2083d4b30000f080a808001190800269046a41002c22673800ac08072cb00b5508126080c7fd000f54806608018df008fe880a82844a804ce3e91cc000c40419c002a97a3a0001a08069bb000fa4805225d6b8011c03a3d00010080006d08001af09b91100140958a8000a53361c0020053d5c00240fb00c002a08003fd1bb908801c080024b15726080de0cfabc00082e745c003c080430f00edac80ae080062f0a4200802e0867a1700015c8050082409d00020c81960805a4d0020b8811608524870000a4808e080015b17a2d081dc0800713080091d0020a9008423dad0002aaa317c0198080095f00197c80581ba1ac005008027ef01309c800c,
  0x80161b0c2208805002a848005a08169fd000a84800488acdc00360921567000030801408064f7001eb88088080336b000678802408001bb045270801408028df0006e880cc939df0002226c1e4008a08002f90290b8830008266f500013882b8635598004408001372272608046414ec4002009450ed00001c80180be01c005e08308cb0004f8801449d200001608000e304fe3c80780817a3b00078c8092080058f007940802808074dd0053708084080207d13c3f8801e0802da90014c480625c799800cc080093505c150802e0f16440014481c3c002a066298006a05ba340002080148d01f9a080540691a80006080c347005974800a47a2e800200daf080046081ce73000084800208013c30022788076054e7c0032039448005a0dc30403180815adf0006ec80240686b401421482a8002606d09c005e08041bf016980808a08009fd3bbc8c8056,
  0x40b8440004080293f00759c82ae180001170dc50802e03591c001208000831ff230801a02f7a4005413ab2400460bf7a8005601cd74001e081a3b10016408010080026b020ee080d20848f65000384803e080118101208080fc01af08031ed679fc024645a0c000220325ec003c02972400020800745080c00800a0800c9d28ccec806208009a3dd4568804065c358000c12c090002608001eb42c61c801c08005150c4c5c8026080384b0004c0802e080994100771c800e0802ce100081882bc1de7d000060802a890615fc803027590400c6071688009884183800463675fc005c0803ea1004514802208001a5015ba0801a04dbe4005e85113001b00801c8d00267080960800061b36fdc800c08021f101830c81340800fd300a2bc82260c2718009802468800420809a2500947c804008000670f987c80b008024cb00065c820a088450007c,
  0x9ab5a0005010002e301b580808a08000e3080063d0127ad00060800b1508866080300800abd002e00800608018a7003ed48010bd5d2400420800805d51a10800c046f980008556a680094564c00006e19b5bc00600238b4002e9edf1800140eb4600018080c97d000170807202bf1c00960800905a08d60828e08006f1246c94806a0716d0007ad4975c001813403c00221da648005c080222b06761080160800a4900447c806c3828cc00840812640014081f2a90017248064778f2c019a6975a00244080ba5f000678801208008f900a26c804a0806dcd0002e0806c0828b2f0003b881f6ddc4b4006e08001910789808024080177b004df880165f7dec008a0ba978005a080008908000ad0330550152081111700272081f6084906300012c802a0e8860003221cd240016046b30002c0800fe9085558800c06bda0001608000830730448020,
  0x6d9c38004208001a304070480a208007452583f080029589fc00062239400022080075500df448008081854d0000d4801c08021e50525e48032a26c5000280802b9704290080c80a6a90002827f7e0005c080020b0101c880162e035c00120e6838003e01d0cc001213c8b8000c48d8a00072083219100013480040843bfb0001d4803008002cf080059f0094d5004e73dfb8004808010f353860880a4025720015c08046d3041db885e85e0388007e080125f196e8c81020804ed100b198807c0835a230004e0808c080245f04d2e8803008007db54fe48804601b8dc000e1549000024086538f000028800a0a2864001e0428880066080b1e5000624802a080102b052ea88030991c980032a69cf40012087dee50000a080160a0da6d00000c800c0e2ee4003c08029a7058b3c8132080a5c1003fc080180ae7b000ba080991701055480c601daf004f8,
  0xcd2880000408b7ae7000018805c08001cd0d4440801c0801cb504c8488014033aa0004202ad7c0028cf4fbc008601c580002a08005990086ec85ee081a35300079080460800ffd0244ec8072154fe0007e1122e400140804bad00304c801627ebb0008608435650004b4809a29eef000b606fcd40028080385f01944c801405727400700803b5f057da4802608002330cbfc080520800d87015c54807408005116b91d4802e144a680008080a1b700cdd88064314580006c254dd80008197278003c0a54a0006a540b9400500800c91035734804225a008002202552400960802e330224b8801408006a1660370806008006f10055f0804606fc84008a01ad3000420800a310061d4874c05a464002a9575c000100943e0005408013d90f1d58803072877800782ff1a8001408003cb007d80801208003350047a48022,
  0x80dc610078f4800a08097a50004c880440811c2300011080460824d3100117c801a0a0027b000010801608d010f00003c807208003a112b340801e08876ad000054801208002770076e08030080000508001376c000100540800851593dd88054080bc03000570802a493d4c00c0999ce4027c0800685165f0c81fa080006508000a3d260b1000499a12802821e25440020080052936bc8480160804bbb000888802cd8596000540213f800700cbec8009e0800bb76a2524802a08002332414f8800a083da5d0002dc802403f624001208568610000a880ae080070901d2d48084080018d08001a300fbc500e0bccf9c00165943180014081d1c1000190808a244f84002a08006d3071048842c08000e508007d3016c71016e0a861402a4080427d000474803025abbc001e01f41000600800a4900939080060802cdb005f64800eaebc78001c080894d0015f0800608a44c70000e480182c5734003c034e24019a0803c89001d188084,
  0x8002cf28ab68802c080043f064040800a0800949d12d1c80240d5d2c0050080058f00cb84803a37e6900056080055d03953c802808028670e18dc800608005cb0eb578808c063fb000ca741f3c000c08000590676bc80269ce9f800be1056fc041a3291a8018208000653d18cc80060a54a802c20800a6100443480e6940b38002808023590009d8802608e0a91000044802e08016090fc150801a080092b005d5c801227de28002808aec650000a88072075e1c009e0800a9f07a468801c08017f309ab90803e0801085002954800c081319900338c80120801de100471880047673100018080026b04e6c0803608008bf07338c805a0800aab03d5608008082e49f000050803608000a3016f0c803c05176c00100804db1002ea48036080e71700222080ce02380c02a6080a493006458816202172402fe0a0458016a08021c70c22cc807208001254c04c0811405c4b8000c364b80002a,
  0x804963001bd0802a08002a50a47d4804c067dac000e08035d50091188034080b1dd00036080a808dcb53000030800c081012d00031880721ed1dc0006227a4800600800b29046398810e3bbc44000209aa08006a080134302f154802c0873c1900002c80a20800abd00d528802411035000183aa14006fa080010d392b8c80086b0924001608012df017f7080320854b7b00008c803c080021d0107fc80460855c4f000078804890a66800b60218fc00240c925c0048099af400160831c1f000048801e084cd7b0000e4803c0f4c440078080c3950023f48008085c7c100018480247bfe3c002a080410b030cc880164fe5f40038080015d08001af00f7b5019602f73000cc0666a8005408000652541f0800208001a502dfac800a0364c8000e080026b01d2fc803c080009708000df038fbd056e080ac27004db8806e0801c4f021e24811e0237f001520ea71c000c73aa5c002e,
  0x800fbb09e5fc800a08022f7028500802a2eec9c008c0802ff500475c80600800c830013cc8004080015b020c9480260808963014c80801e0551a400163cef28001e080050900450c80561c5470004c7be17800e40c47100084139b7803d408094c3001060816c080c4c9000378809c08003710b4150830c0801f990941b880a8080253d017bf88044080007f2004e080040991f800080801d230013a8802e0e87f400020800e59005f78800a6f723c0044084a7d90002a480060801ddb010f00802e3fd4640062080e5cf006560803608001cf0800301008c45001e080683f002018800c088ff21000020801e08503ad0003448024c47ad4000a08238eb00007880021e6574005208001d3542b20804e080384702399481e20810df5002c8085ce8f4e7c00080800e5d0077b480a207c01000281ca3400020029c000064081c9310018a8806e0800f67001c94804201cf78002a0afce4005a,
  0x801fa500336c801208003fd00bc40803208001f30bccec803c0820fdb00016c8136080bdef00472880f808016f909e45880a2080013903383c802808037d50137c480062abec80014035bc000280800053080050b0b9a31001a0800dc7002494800408008e1002f0480960806901001cc88090039078001a080300d05948c80a629b548002c08007c300ca9080c0080238f0007d080ac0800b9b0111a880748eccf0004c04e498003c080001340c8c081f471a508002427eb10000c0ba7d80058080368b0083b8800c08023ef01c290808a085533d00003c829c085a9eb00002c851404a6f4002408ae9b900002480240800df3001194803e03c0b0000a115a7c00740939ec000c082aed500006480160950ba700003080e40800287397c68805a080098904725c806c0803703007e6c800201da380018080052907cac88054059cc0000608006f10043848006137248000c091030001e15a58c0120,
  0xb9cdc0006080bf5d0002d08014d6db48000a08002ab10bb3480543eaa740054045cb4005a0470d0000c06943800548cd090000e0595cc000a08008c323cac080240805713000c48803008190a3000228804e04589400080807a2300086c800a026ce800840807e5500bc7080540bb33802ba080336700e83480c608011c30020a8800a01cdf4000808012970bfce4802a050a50000a08db46300003c8044dc7d7c01d20a21b001a008001e70266b080120800de702986c80c008003ad01b83c8082080815f0004388032026084004008000470800257071155005408004a388a184802a08072fd007f0880300b3f28001a033f4c002e08021dd0044e880bc0434c000660fbfcc002a04f1e0000a090924002464983c00025756c000340800fb30030a8818e08ca4e900001480d0c765cc00ea021b58023c3351700136,
  0x1afd60004a080040900d2a480100583a40026049c60003608059d1007aa481c8080467b00a6e4802808006c500219c800e082dcb50000e88034080116f004050800608000610800377052d65000cb1207c000808259c90000dc8036080587b00407080c42212f8004a06e0d4003002d87400580803aa5004bb48018080012504d70c822a08020ff007700852008002ef830f40801201dc1c003c08319c9000144809224a700003071d16000244cad980016382e6c01a4080042707a724800c9aa25c0020054f94000a08024d702e69880560d7d5c0030284c0c000a080094d00841880b00845647000038805a088aebd00002c800449d28c00060a3b3000128de99400a808005d12b7c94806e08013270096a0822e01bd1c01da0801a7b001ff0830c2b524802d008283d5000478801caa0820000808010790235708016080289700c594804403d1fc0010,
  0x7c96480034081cf4b000270803003b85000208dd670002e080067f00ffb480300ba4d40048080569b000ec48018081ca7b00036c80ae02bc0800ea08065e300690c801a0803f5f0062308018080023308002c500bc81006a080628d00f1d480140816f5100012480540800101080011b02316500160805e07002610801801cf80001e226af400d802e704002c32dbb4001608029f301f95080720800a8b001e24804408004cd0ed25480a609737b9000018800c0800b23021fc080da616c8400be080d1b10014d08126080ae7100834c805c1cb914004e0ad8d0001008000a3023c70805c080ac57002c38809a11f034010e57310804c808012b50436c8801a080352d008954803a0801aa70a7bb08008080000b604000804808011ab0119b0801e0ba8763000004801608000ef08e4e880320846da1000034804009546c005a10bb10016808054350008a0801a155f44003c0bb4adb000004804208028ed01dab08028,
  0x58c6d8005e041634000808004e102a65c8054a9916c001809000d90000448046089e9800780800e5d07b16880540800455b30490800208014b703821c806a08037a900d45880c04e4b180008379f88000a080804100056480540805243010a948024080016700e22c802c593bcc0030081e4450003dc800608004cd1a08c0801008d189d00006080ce111f5c0052082bc970002a08002364c0c027608008c3003590838e080038b01a754829a2adaa00002080236b000f7c801e080009d076d608030080009708000b39de40100580800065080010d0f24f1000204def4010e0805f3b012a70800a0804bf700f21c80200b8cd470000048082080218502cc88800c080148d0de0c080501e84e0004606dc740012080b6a5000330801e02d534007458c5f4000a086474d000048800e08026dd01904c803c179464026a08008ad1fddd084c208000ad080010d15a0b500d8087f0ab00002c806a08002a5010f68802a0815079001cec806e,
  0x341e8002a096aec001a0816e17000380802a0803437004c048034080265300543c822408000fb37777481f81c92640046080050b13b300804a024a3c001608007cd02d3c0800804e5f0000a08083650058ec8054031b0c000c08006f100705c805a080146f09bb98805a080808d0020c480563ab178008208000ef12ebd4817c08001cf0800751007ef501740800cf713cd148046284568003e01dcb40022080c2bd000c18800609ae240032186818002e019f1400120800199080025f089b39003e18310c004678df2000143121a80034924f30001e0a4bd400507270c4001c08006d90159b4802a315468001e88158c000c08073bd000354801442d4bc002808023c9077b4480185d789c003c4b9f0c00900800eed034344805a08001a3191be080480800b93002e5083245ecb1800680dd9a800eebc7a8c01b8080043f00d64c835a,
  0xd28e0000408001eb00dc388026080753b015eb4803c080085903541c80043e3db4007e080279d003cf0801e064f8c00140803edb001c848018080d12f000284810001ea14000c080082700a0d480d4086234005e08001c908003550101410110080011908001b11e47e1003c131258004802b4680006082a145000094808e0807b35001770801437331800300803127000c28806a08004450035dc81823d261000a0110850001e063f9c02ca081313b000a8081320822ce700111c80e427843c007a0800d2d00a0a080ae41638c008a01ded0006a4df07c004a1140c8001e020be4000c080946900556c80302a1a3c000a080017b08002bd02c04100ba08000c70162e480aec306f0003202b8c4000c5d7354003a0835eeb000300801408039cd005b8880843025d00006080007104e64c857a08006650032d0808c0ebfb8001c080062f005280802c2d8f180010,
  0x8002f9006e94807a3159f800062b2c1c00340801e01005b74805a08b235b00003080780800551009540805a080098500753c839e1d7d3000540804e3d0042088094080004f179580800c09196c300001880067cc1f400e601db700016259c5c00a4080028301b4848064097c4400380805209001d7480dc0801a2300099c800c08013f300b21480140aae9400244f6e44002e38b398006e081f8a30002cc808a276d2800c60800481006cac804e0847d670000d08130080043f183e1080fc08042b5000c18803208011ab025924800408263ff0010bc804a080529d000418804e8032340208923d6c006c08357ad0007a4800e975c88005a35226401180800b2d4819a48408080640900114c80320800287ad28a0803c0fa0180030081bc1300117880160808c8f005cac80780800257071f1c80b07bbb3c00a2cc63f800a09c59e8003e08168c50005e480300f4b7c0006,
  0x8006fd01314c83c2875d200070080001f07fe0080b65ff2cc00720800a99009350802202e80c00084bd03400d00807beb0016ec800c0800be10032dc8026080045d240ff880400805723007068802a2b860c00a409a69ed00001c800a08001eb010d588006080017b0c4c14801a16f918006408019810f97e0807a0444ac002a05bfa802ac0803ba7001780820214ecbc001a0800425023608804205cb04003c0806f6500b5dc8562080724300d12880020800517014b3c80068cc73800480807dbf000b38802e1cebdc001808128cb000b4c803208015c500360880340801efd0437d0801e3d39ec001e081e3b90000a8801a0800cf10077ec8046080044902122880781858f800120877dfb0000cc803e395648008208040f9004524805008000fb00e5c481da08000e5080018d0a823101bc08004c700d948801008c748001e0805579007284803c03786c0042280aa000180490b00012,
  0x810fa3003e2c8022085c773000270802008006cd0028f0803a080013905d57c82404543bc00d202aa6800420801ca300972c8020130afc00280805aa1006bdc801e0804ad5000be880620f2b34001c08008bf02daa48050023aa40042114b98005a44f5b4001c0802429006594801a0534880028080db110015a880c8086e280060080107910fe3880d608003d701641c80f2080099b92b91882da034044018e0823b61000068838a0749d40004080004f080024b0bfd6d0014081b27b00034c8066080013700c3c8801c080010db74c80806008009231266c0802408138730018d8800c0d8de0000c080036d00bf88801a20eacc000ac5ee00001408001eb27468880120803ebd0126948172125af00032083553300014c805208533b100016880980277d801380a53c800fa0809e170027fc80062626680026080079f002d04802e083a987000180807408010fd00a988812c5fadc000ee,
  0x2611c4005a022f7000a002967001dc0a2188000605199400a81f95ec06a04fb53400782ce59c0054080fe9f000144803c5552ac002408002690ae0fc800608010f3001f988060d29a3800141a7e30003408000c50268c8801e5fe10400020805dfd003b088024c702e0007208017b326cccc806a080077902c358809e08005170142c480d69c780000020807ef700737c807608004b11665f08044080617901ff188030047de80024027b20000a080102101afc48038112b140078080002b29327c823e0801fb505d45081b6080061f098fc4800c08005290036fc80b4080139d2e218c810a080098f00a8708036064a740030080103f0022b4804c15cb3400249accec04980800eb9254e8c800e083a51f0001e880060800f31008264804004a694000808002590a114c8006081ac290001d0804229c11c00060802f7d03124080161037c40110,
  0x1a8a4025a0805e85000a188040a003f8000c1000029220650804a08028d90005bc8012256348001208003c700580c801e080204d0e8d78800c0800305101b00804cd19fb800060800b470056c4809e089a16f000020804e08cb55d000014819202a560002808010850f999080422e2c0c0006080002908000d32afd81006012ad40021e080815f0022e481f6080ed790014888014080b2fd00b710801010671000323de26c005804538400729dc3c80396080002f637eb4800e1800007c5f95080360814dbf0000d4804c5b8e640032036458000608083a7002c24800c0811ea3000664802e0bdb580014996e000004080159101273880560801b650067dc80360802ccb0007a0807054b40000f67f51d4002658c378000c08378410000508034031578002608089b90001cc801e08001c94c7d40804074e440005a0800d2b0079d4801a08009f5403468806c0802bf900328080ae,
  0x801b2300f4448020a1a8d4001208010bb001bc8807008000e5456be880ce055924001e69ccb00064080002f0537788020b1ced8008808000ef92f4d8818801e4880054080187d032a40801008000c1072ba086da31877c0006080004f03e4e08066043f240024080116901970c800a0800be9002f28806008003f50041e880188b480800200800c31013f8880760800c4102f57480ae3c90c0001e104a6c0042080007f08000f145cf01000c94ba38004401f6a0000a02cd84002002303c001e080017f02a710803a78d404005408015bb002afc80262870a8001808002f90800425018dd90004080097700b430801808310a50006008156080055707a664800e083d517000128813c0802fd1097bc080184654500024080a72900493880ae13b3cc007a080013940332882ce0800d1f005394806068d30c0054080963b0036cc80361b22f80024080644301b840813a08031a9001ffc8028,
  0x80015b0296b4805808008bf00d50c802c1810e4004c090336100003c80480ffabc01ec0804e3d007884826a08000f10556c882d608013370603cc800c0806ac100ede48014081157f0002e480346335640044080023308f1c4806c08071c30020a4802a08030d700244080900800b9b35f06080c4957d3800681ea7d8002e08886a500003c802c0804627000634801e0802c9300050880223f55bc00321455d0004208083dd0006c4815008040870008d482a60800b2d04154080360290240070024a5c003608301370006a8800208000c503661480280813f2700308480020800823002a708010085d5dd000090801e0800dd56bf55c800e081670500035880283df6680042096e6bb00000c806608003fb003f48800255cf0c05bc0800259aedb8480120829c99000108803609acbbd00000c80140d435c004808254410002a4800408015d7002d6c802a0858775000078800c6fb220000204650400100803259010d4c8048,
  0x50837000cc1b4b88017803853801164fd61400d808002830096948036080669b014660808204f0a40008077f9c00040801bbf00390c802408048f700201c8014827e54003608160550006c88006084d36f000064800a08013812925488080240278015a0800d873e08ec8132145b90000808006d9024da08024040fb80006080a56d004de48058057fb400d4a1516c01ce0826887000068833a0bba34001e2a11b800847b1ce0000808011a704145080280375c00024081d4010006d880f62e05540012097e583000018803208013d5013da4800c080025f0098bc809080f2cc0046080077902eec0801e041e5c008a080036d407df0806e0c8f1e100000480ba0a3c600048083c60d00019080220824493000cfc809e08035990005b081b6023d34001c2f75dc0042080396b01f8a88030731208000c027d50001e2e524c0008,
  0x80082333516080020802d1d016684800c0800ed100131c80120924a0001c081fdf30000a8800e0802605016e4c806008054df000ff48040098aeb500000c800c08023d500876c804408000e90800647013f85006c2f632c00d00801565000b4c82540f8e540220080397905a87c810e6f093000fc08116b90016088018080551b002838801e081dc5100020480262cf5c0003a537744001828596c0056144290006c0edf9800340800a49b52750801428fb68002a060e8400160efc5800a84bd8a801c420de50000a072bac00387f6994006608032150277a0805808001f700f2d081a408016e1003e58803008b45dd0000188122069bfc038e08008690059288060080510d0008888038598be800480a70b1b000008813c02ecb0003e08058f900922c801619c7580062099d44100001480160805f57003c4880a802f23800020803bb70286c480160818bcb0015a88014,
  0x27b94000c08001a5034134802010e02c013e080867d00e6788084080229d001ba0800c45af18007e1e42a4000c0801d210008a4804209e5b7b0000108004080358f0005e8800c158cd0000e04ee540046080187d1cd2f8816a081da070009ec80b20800a3d00927080840800b150043088014085025b0001408052065364019808026dd00102c82240801dc5039034803c0805e8b0103cc800408000a70800199077c95001e08014b10152b8815008e068005405eda0019a050b3c00520917ac1000018806e6cc7540024248aec00040802f750567b4800e080015d04be80801e08020ef0046cc800ace32500048cc9de000e608b6515000014801826347c004212a6600012088741b00003483306022fc0040100002557e67c801e0803457000ea08072080556f000354802402c79c00d80803d3f00c9e48078099c8400240c02c40108080059503774c804e08015370013208060,
  0x80042708004a90045c9001805be58005a080026b5938348430080187700258c80d8080013308001f70a81750288208404000608025f702098880b04d5918000c080029511f60080d808007bb0c26b08004080149f0015a8809e024b4400180812e23001394805401b794001e5a87580004c4d490005a08004cf00360c8014080b1f1001114807e27eba8002a08000fb0162c480a282eb80002ed7b80c0018bf42f4007408228c70001fc8028669384003648d8f00008080064705f3c080040552d800aa080263b00109480360800fef157aa881683cba9800600802795069bf8811e0813e4002a080003d072af8801408006ad00227080640805aa3016578803208003ad2375b4806417c90400120805227001ba8801464483001843bb24804a604f7d4002208000e3080058f021109003008019510115f88084ddd7b0003e08006230ad324800a0c7e60006208013eb0099448010,
  0x445d7000303cc570003c0c7d2800f276f2a4006c0c7ff400c00b0e94026803878400900d8f9c009e5dfbf001f208005b3078ba4801c079b8400cc1731fc001e08001b185428080120b1abc00a408020c3111604809608020ff00759880040b15a000029236140012080c37f000bc8800a0d1a84004a05a6500028080035f08003f100c0c100060803feb014394801e08027e30009788086080f9fd00554c80240800d692d9acc800408002ab0de024802a4d9b680014039fa0013008006fb5484c083ae0807dbf00065480fe031a6800f608003f108006cd00547500408af6fc0042086088f0001688018088a5800240800679116e80805a0805705001914813e080092300dbf08090080050905a990800c51e2c800a40800fa10184f0800608018e5000aac80a6263dd80062080024102d70c8022080055d00ff90801408008051488388012080179f0065cc804e,
  0x51ff8011408000131b5800803616b19400b40803ec3002e64834c085b5df0000fc8002456cd0000ac725f400780800a8112da04810208001a509bda8800c0800061027510837a155aa4003a08001cf043d58802a159f3c00660901f8003c7c5ff000500802597001550803002d1900012101a1400b402978c00460803b890039d8800685ac9400260800db725f00080240800409011e588018237538003c0290b00042b108740046355e0000ae0805b8700071481c2080177b00dce081740855fc10002e8824008005a703031880680fd6e8001872e8a80028080127117eb78803e0800617002e04801281980800245b7780001e080064d00efb480240809dc300e86c806c1a84a400180800f0b00ec748042081681d000490800c082b8f10007a88012c441ec002a085993b0000a081ae0528b4003c026cdc00980301f40016,
  0x805c7d000b648080a0d0d4004e08060f5000268800603004c0012080457f00fb788094162e70018e08001bb08003970438d5008421be8400b20800199598db880066f3e0400a8038ae400a257f2e8009c02be300140080c55100055080ae08003d1d0afa480f00804dc902c4bc8102080022d00931080308068300076080130d0dd7e481d60a1ef4700000880fa08020ed0009b480604b1e6c0038080253d037564807608003772b9d5880241d8020001e1e58ec006205bba000a26a0424005e0800fad52ea2080060814d310001748024080017f9e90948012aa54e800540802d71001800802008002bd080074500754101140800c0b0077d8805a08002410b3dbc80040c4b3c000608005ab61ca10803c01dad800cc081daeb0009c0818006e1c0014408005d500ffa8804e080210d000c6c801408009552dc134800a1b396000800801f0f0210e0804008000c501c1a080200800a1f659ea0803c,
  0x4ecc4400ca760e780002080f5cf00522480180906bc00825d798000205945c000720816c67000694806a080083f7736e8809608012c101127481ac20503c02020800125080032b042f0100d20800067080010d07481500ce8cb84000220800f471db5248032082cd190000588012080763f00350c801c08001e7013f4480601c6374024c0804d59029ba481ac080491f000adc805808018c1015e948024080010700f8c480aa0800727273dc0801c458fe8000808008a5069e38800c080f4250031a0802a0803fcd006ddc80060800329052d00808a080664d0003dc800c0b552c01ae31585801bc01bf00013e0800ac1001cbc80240800d87001b548032103c880024093b900036d5b32c0018085a9c5000034802a0438e000420801f750a580c80520440b800f81b5c38017202385c02d80801d4b0032cc806a0801ab100cd20800808033790258d0800a0800a67726774801408000bf01bdfc8028,
  0x80a0f300109c806008109670042d4803622118000ae02811400240b848c00060801f4b0018d0809408000f109ee38805c0803581000fd0807e112e34021408004cd0432fc800608001510423c08014081686d002d38807e080cd9700536c800a37b258048e080013301ec94807008019790108b4815e08050fb000430805208004550803ac8026081451b000c20801c08004a30681788048080d40f000f18800208280d30001fc801e04fe88005e08016390027b4800608000f116c5f08036750cfc000208004e101dba080120f3c4400640b1f9c005401b2ac00320805dd300b2188016080ca09005994806c4f035c00025b936000c405a1680162080092b218394801a6f22a0010608002a5013fbc80740fae6403cc050b7c002a3e7340001c0800059080013903ed79003e4e1034008e0825e0100015080305396100008080103f01c700800a63450c00120b9ad8003e,
  0x26ae5800a201deec00f061320c00ce01de18001808005110800737004899005849207801740f8c700014081e779000ec881062c96f400540bea1c011404f32c006008009890a878c8080,
]

theorem S0 : RSFrame.seg 52999950000000 52999950997504 0x410400000110500114000114100000414410014410514104004414114504014504104010514404510404514100400404410110414104104414514500104514410110510514514514514104504514514505515515545015141501555554504554515555555555155504555514555554155554555154155504555514544115554545114155514515515555515155515515155555554545155514555155511155515555551554555514154544555555505455555514545554555555555555515551554555554515515554515515515515154555554554555555515555555554555554555514554554554554515555515555555555554555555555555554555555555555555515555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555545555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999949991808 0x0 D0 7559 = true := by decide +kernel

theorem F : RSFrame.finOK 52999950000000 52999951000000 52999950997504 0x410400000110500114000114100000414410014410514104004414114504014504104010514404510404514100400404410110414104104414514500104514410110510514514514514104504514514505515515545015141501555554504554515555555555155504555514555554155554555154155504555514544115554545114155514515515555515155515515155555554545155514555155511155515555551554555514154544555555505455555514545554555555555555515551554555554515515554515515515515154555554554555555515555555554555554555514554554554554515555515555555555554555555555555554555555555555555515555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555545555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999950 * 1000000 ≤ n → n < 52999951 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999950000000 52999949991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999950 <= b) (hhi : b < 52999951) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999950 52999951 RSData.cov b hb hlo hhi
