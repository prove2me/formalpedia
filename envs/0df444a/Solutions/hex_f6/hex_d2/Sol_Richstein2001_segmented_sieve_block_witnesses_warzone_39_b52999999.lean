-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999999
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:24:36.560891+00:00
-- url     : https://prove2.me/submissions/f1962016-4af4-472d-a835-2add80f445f0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999999. Every even n in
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
  0x741cc00360806317000ab0802422f368002408000ef01a5e080360808c81000f9c80863b1e980064080006708000d306ace1005401a898004467fd90001e080322900094c801c080002b14b974800e11686000580811f870033908048083353500006080d216ea7400a2080059900c6d880303417d800961b0c3c000208077350002488024080009501bda080d20802029037dd483240261a40132197e90032208018a700609c8006906d80001e107424001408029e3070c54806a22e828007e080013704bfb4801e2b82700002bf6444000c1800011465c2c802435053400306ad2c40060d59fd4001031d2740002b146d800a60ee0ec0018080160701083c801a05a448000411487000500ac070008207755c001e080f743000750801e0244d40014080336b0019ac801619fd40009c0803865001c9895c8,
  0x8bc7f10000248008081c579000434804e08006f10095b0800c084fdfb0000e883ca05b8cc018e026bd8003c0f27b000180c1f40003ada7bdc00201c2b9c00b808002330080c48042080006d08001b70e200900121ebdcc008408058c100195c80360829501000c00801e0293f40180888d2c007e120978002c0800e2f3826d081060801a7b00324c802413491c00d408004e100d27c80940808dd300074480081a715400484c796c00f01f6c4c017a0b7788019208356c300008c82160875de50000e88010d183c8003214bcac000c095da40114080d53100120480221a178000140800e5d1b510880701080a8001edadd44004208018e501d628801809076f9000018804e0b8d3400c008d5aaf0000848012081c48d0002b8808a5c6dcc006c0ee71c006008040f9026604833e080a5d9001460804e2aea34001e08007790935c88016,
  0x9d8760006c060818000c02ef30000608079ab00035c8016080003b080032b19dce9000608982c005c08000a36bbb7480d208059d1020f3081ce08008bf0fa45484c2080080f006b308028086bba30001e0806e1a62c400189df06400400801e01001b3c805611cd2800782f3f48007e0800af30bfb1c80346e78ac000601ea98005c0802867083f90801608000df08000e50297250006080199719675880a20834fc90004ec803608171610003a8803c08005db0fde908012b21184002008045e30008cc8040045d74001e3e0f10002008000e508003b9054291000a01feb4004a9ee208001e08000e3125d8c80720b921800280810c8100028880200801e2500593881f208113570003bc804008a17d300006c801a0800a6f20e8a08016d79b14003c08001c901ac3480b4196cd40152080019108002c503de1102b808000c50c07c080d81b1750001608002cf080032902b11d00300800bb9001eb480360800c2f017d48801e,
  0x80009d08000a31aff95002a0800f470205f8802604669c00f6031070008208004fd0032f4802633362005bc080cb59000168806608004a9174c3c801235f1d8000e48fb3c00060816bcb000730801627939c005cd744b4000608014b7008b6080401000017080007f09efa100ae1951ec00c8040c34008208013d5012f30819203cb7c0018acd3c40008370a74000a091ebd70000188020083f6c50002d880220813633000624802418d4c400920810cd30003988052084d5130003cc800c083ce5f00015c800e080031d09f170807e0515ec005808110930001148026080052f473fd88096080045d006dc480121f98f80592101f7c023a57c5d0000608004e16c1614800808001f340a8fc805a0361c0002e408d44000e2170d800280dc7b80096080091d007bb480021b05a80064157200000c08983b1000018811a0abc2d900000c807e0800035080026510f069002c,
  0x8002b3044d78800c080010f017970801891e0c0004a26736403de03de70001208002e300ffdc8658047dcc00181ef96c002008064430002e480360801e13017bc080120803215001904801c08005a7014a3c801808070e501b174809213d7b0000a080035901bf6c801e08003474e2dc0801e04923c0026c6e858002402bbd0001e08003e54096f48022024e7000180804e19005940802608006470505dc8016031de8003e08089d1002d34801208045d9008b5880340800bc300e040812008018fd12df80804414efd801060801855064cec81701b87bc030601c40001a4dc41b8019e0805219000e8c8010080266f00312c8072080705101edf880240a5390001a059e3400180807b350016548028058a1c00300800b5108b8cc80300cca74003c08001610267b4801430c334007208002f502a11880180c86d8002e080008b0d133480128f19780006,
  0x8057e50004e480ea1954300060080009708001e709d511020e0402cc03ce0801a6b006b68807608000a308005e703ef4d006608001b724a6e080aa030b0c001208009d900405880160832dd100009c8006d2a2300020080121d0010d0801223828c0034080206900087c82060800e7d0020f8805e4fbf0c001ec9ea60001e0800527023d6c80360288780078035b68000e03c65c00060800bdd001de0800608dbd400461e89880090080a1530076c8809c08205090005d0804e0484d4006216e59000b808007cf1309e0815229a0140154973764009208051170233908066707524012c080040f00781482dc3c52ac015a08010c9017ee080a40a78f89000008801cbbb660003c0807fcd000258802a052c14002013079c0006081673f0025a88036083c671000214801208ba9800a082aaa800240934b0003808002331d9240800a1482fc0012,
  0x813adb0010108064088d3e900004880380802a250a868880360801e07003964803c03f7fc010e080c8ed003e18815c0806c5f0005c0816008003590127808248037430019c0807e2900133880bc080962f001e4080040801183012b58802608003551fc8048016080ae2b0015c080780801b25052470806608000a3080021d10553500300801f9900cf3c8014093cdc003c0c08ce900000480a0943fbc004809f6840096080005308000a704d98900503ccb0800240294a0001c0825bd30000a8807a080082308009a3001c35002a038aa001c80800ed100955085c406c4d8001e04b22c001008001cd039ef480540cfe34004208008dd0ad7008002269894004607401000060889557000144808401d9ac001e0801c8d01c7a0805a080025901566c801e08019cf01ea50803c4afcb8006c080009d0800377096f61007a0801ec7025ea4800436bcdc0060080564d000ce4808a080085300bb50801e0803a0300b0ac80029780b00036,
  0x1c56c0060082ca910000b4808008014d503692c8244220014018808049df00c5bc8040039804001208efc80026254b6c00302a0f14007c0848a9d0000e480420800083080008b032221007e0811bd5001df4801a080195101a77080a0038e500018080006b0800095096901019a080335f00337480308021bc00120800db700282880040276c000420804faf014f6480442b9a3c000608017770029088054080016f026d808048080046929e910800c031e28004c02a3c00294bb540801bc080038b322c20803e080007f08000b302a495006c0c5ffc00966ea0e0003a080161b015d74800c24bd9c0056766b0800540837ce10001c080c605a94c008e0843aef0000d8808c080016704e280801c0a7e68001408004b1034b20803c7ee9d800300d517800ac08000a31a937080620288bc000662e960001e0af61c00100800b1500ad3480200800a4900e584802a,
  0x8023dd028158800c080110513c0e080f8080048b08005e7003c11007c080007f0b3a48855808000610416b882b20852ff700038480183bd534000e09d138002809d6a0d000018802c0800161c9a970806c080bd800780347d8001e080810501659480580800e270013d4803208011a54591e8800c1dca40004e0808d5f00e51c8004c93b4c00380800067b8cb348018911df40034080314b000714806c0804ed70138cc80440800301007364801208003f1118b708010032bb000380800fbb03fe8081cebb721c00b2161e80031a53b2bc00c4080336b022e0c806207130001080805b2b02dbb080b2084aa5f00003c806208090df00e82881123c552c00660800989027648802608002950ee834801c080010d080032b01da2500a804b3e4001a08001cd080058f00a8d100300800133080014b27b17100a208001eb007d8480040802f4d0008c48018080005308000953d5f85000608003c73b1c188050084c23b00026880340803daf002b20828808207530001508006,
  0x8009ad00dd7c80501ac41c0018080027708008f900708500360802c23000748807008021fb00df98800c0561f0004802a5a0000640d3dc003025437c000214e51001240808a23000948809e080f535000a3c800a090a38001e080002f080015b159a15008c0b56e400160800d8b41adf8804e3140ac002a0805461010cc88024084d98f0002a0800608193f10007748030080006119ed74800c56733c013a081604f000448811408006fb00560082e808e896900007083a20813d330001ac80a00816c390001d48002089e18002207ac64001215a1400012a3bf9c000c0eac24000c08140090005ac80560800277072c4080160804eaf01128c802a0800d79004d40801a036164000a0823c0500034880540800287506fd080540800dc900da888014080023900b000805e50c694000c080152b036f0c801e1b687000c808003e5018460802408013ff020788804804d908005208632390000548036,
  0x80109105d88c81cc0810f57000fe481da08003fd012fd88092081bf130000ec802208103f9001f20809c05da38000c0801bd1000ff0802031c730001c0802f51079ba880260803d790063d4802a083e0570004d8805a05c06c003608076330049888010ccce2804d608010bb0d952c81001eb8d4015c081cfe50000cc80301488cc002a08005650130208098080243d000650801e0b21e4001c08003cb00dbfc801abee77800480873d4b000028800a08016af001be480680801e8f00859480060805c0b00746880540303200054049c18001e08012bf08cad48070081c8830001a4800e08002d700ce808082161d0c005008007bb0160f4806008024bb0226dc821405799c005c124fac01e009120401b6652490023a01bb9c000a16da180012857e74001e080008303fb888066088d3cd00009c807e0801c270de7e0802008001390800167034121006c025dd80034907c20001e,
  0x18c7d40012080259d029598801a08000c101743480360800e4b00378880360c3c07b000004806a08989bf000018807e08012fd001e0c80445b853c004e020968003c08006d905a8208030778b4000240805e450191d88030080d489000248800c080051b00338080c6337d14000c08716c001e080046926cce080762924ac01280805fcf0006ac825c55668c009824284c016208f33800220283a4007e0832f800844cc4d0003c12667800122d375c00d409f147d000014807c0800af136d7f48096aa64a800620842ad900005c803c5ab68c0058a2c63c00202cc854004c08013ed0012e480560df47800220801ea1000894812e070a08004808043cf0096b88084080b5ff00b260816608035410051b482123821900078086e093000080812a08449a500003c80e608050530114e0803a858774000608001cd3c0f60805608006230047548030,
  0x8015370a6eb480021f1000000a0b3fac00780802ec303c2dc800610000610687f0801408ab6bb00005880520805b1f01bfe4802a083d3000601b6ab0004a546fd400e206ed1800b00800d8d00a1f880280811aef002118804e08017bf006bc4810a081fe8065408335d70000708006084a67b0003f4804c08046d303f3cc801e0fa9b0001e0803653004e8480020800e7d003af080fa0800bcb42e07c80081d90840016730020001a38603c0072126f28015a080013702577c8006080092f054438803208007eb1f89bc803a08000ef080010d01e151004e081564f00182480140801d9f002314804e081ef890001d080b804e5a0017a0f5c1c000e080035508003d7007911001209646c002804f97400600803a3100071480ae080048124594083540286f801da084db810000fc80200806f2f0041b480deb43fb8004608021dd0024fc81b008000e90c395480140802af1012a54803011ce64001c,
  0xfbf30006410ea3800a20e26d40074380a0404320801e4f0052788060090ad8003a6d353c00600805399000e9480120213c0000c080103f00217880180233880068080100f0517d8806a080041b051da4802a08037c9000780802008010a5008a40800a0800bcf00ac7480960806251001b0080a85a0c30005008470bf0001908016081a2f3000144804e08016e510f6f8804e080080f08a654801e080032b0131d0803c4264f8000608305210002ac803c0420e40062080009503f850800c0adc9a70000088022ad83d4002401e8c4000e0c3010002e841c440096080069d0bb428801e2358b4000e080c101000850805e05dc6c00aa080002f555d00802e0803dc10007d4800c081365b003cb480360826ad300102080140800aab0a442883960809ab7001aec81c807b194005402749c0006559e080082060eac007e081d8270000d880360800269021c6c800c,
  0x80170908de1480220858a80060080ec21005c588048080026b00d12880200ad36df0000088010080b2d30012488012490ac4001a08002ef16d650803cb3c8780036038344002a0241a8003a0a7617b00000c80601736dc008a3b487000f008b9f47000030821c0f6d68003c080003b0b5200801a082bc7f0001c4802e04c53001320e667c030002b28401dc08004c1012d34802808003d1128dcc800e08e5e800180800e6b01fef8803008001cd5d56d8800c05e1c00016080624b000a4480420809805002df0803608006553e55cc80060800043036ee880500800a97716768801e08020a1002f6c8018081a42b00010c80121c74f8000c58b1d0001e0fcd840018088cca5000034801e01d8b80022080d261000684820001fb64003c7e8bf401f20d9a98000c081503d0001d0800a0800517011424804a080624101fa78806424750000200803db503c6408048,
  0x80061102745c800c109ac40066080aba7000318806e16aaac001808001c10129c4801608011150f32a080c00700e001a6086ae310001e4805e422b6801aa29cba400440820155000374801c080022d11db04800e56fee8001208311330005fc800a10e2700080111bb0012408003f103cc78827ea418d401d40815b33000bbc80780b07a4000a080006d0c9e408006085eb85000114804e0801b4f000948806c08000fb08001eb0aadc1006e3403dc002211f5e0003207b53c010e03a2e0004604307402a80848cd900016480126791e0000c080370101ba888022080058104362c807e0804b0d01066880060800a9f6857f480120801aa7023328800e0800bb9019aa4800a080043fc12b2880062c5c74007846cb2401940abe84022c08000ef07fb2481d6080045d0985c080de450cf400f00808f8d000a6480ea08021dd04ff308076115584003c5ae85c0008,
  0x8002c553be9c80600800a8500374480060811939001da0803c082d7070008588026080c065001bc480481ab1cc07bc27a93c0082080178d030f90801e0825a75000a5c8026331b2800100808963000f18809008065b90005b880140a2520003a08000351ee844802c08006470850548046080625300088880a48b9e4000341000017cefec8803e07b2a40006123370001e0bb58b3000004802a0800067080039706374100400805cbf00054080ba08261730000b4804808739b700018c801a080d3fd00062880160800f4d001914802c08157a50005248036080585b00dcd880280816b8300046880ae08008270881dc80740800a7b2bcd448016080247d06ef28808008008f967df488534045650016808022a30015e08234080017f3e42a8809c0800a3100a000801809a992d000010801c080752500085880480814cff00064880140af2e000226445bc000c084d9e30001a4800c08086d1005afc80fc080013d1c068c806810d87c0028084f0eb0003cc800c,
  0x1f7ac001234326002d209c0f40052080cb170002b880740b4010002808002512c0760803c1354f800c8080470503e90881ba07fa9403c2a6b5e0002ea6455c001a0800755025ff080067a579c0034080026b00bab4805a080275f001a88801a08000ad080025f01ec3500060495680006dc3f0c003c0801319001cac8040080041b0a2cfc801e0fd2a8004215471c00aa0809bc5000230800a080146b0b74bc80ae08c5273000060803c085938035015a598001c76de500062bf2bf4004221d558004c080045510e2d08032080445300139c819e083110036c1f8cb8009008005b31441b8803a080b119000eac8030884d0c0012080011b08002bd0421e100542cbc38001208000e5134fac80320800d2b01ff90806608026d5004e04800c0808eeb0048148006080025f011f80805e080c1ff00237c80080801b73000a8480100813b1d00141c801a08010e71917a0803a,
  0x800fd306b27c80300800107017c3c80181eb164001c08004eb48c00c800c08054d10048cc804e333198003c081e9ef0018c080080800355146d108078197e40005a071804001cb3a92400480800b5d06ed0c814046756c00dea5c20803aeb465740046238560001a080093502056c80dc0800b47031bb480c80801ee300fb2c8084081756d00025c803a32c6e8003e0803f3b01e03480d808001fd046b64811aafa7f8001e07ee8c001c08006c500680480180aca040078085ae99000174803ea674680058b11e48000c02e8900024080205109bb68800c08001c137ab5080420804045021e64800e08020110cddf0804c080052903ee98805408001912fc4f0806038ce50000c33d30800cc14ae40004a69556c0018237e1400a8082d5e7000ba480403bdf3c001806a2b4000c062dcc001e080244d0009d880ae0801e4d0025748024,
  0x813e0d0007988038080067f013b08800a0d8d8c0006a7d6d80056c3a24400040800a7b03dc7480720b9e5000ae080351d06b4e480120294f000cc08029c300400880260874df7000194804277d4a800820801147027b1c800e080036d00498883a809f7a8002414cc300064257c5800061876bc000c08045c702a9248006080009d031728801804a23800620800e1700c13480d0080118300fe7c80aa080019908001b100f6d100400802beb03d71080303bff10000e082367d0003948030164abc001208002810243108004080080f00a5d880120358ec0024b3be8400360800a610138908098080002b0e674080220801ac920ddbc80669db39002ca0e4684027c0809311000c6c80443665840006080160910867080dc032fe80044083c62f0005b082b00800061190410c0a4080739f0058d880041f11600066080b79100021c80960803fe905b6f8805408003d11f26008026,
  0x3153c002004fa8c000a06784800080802605058538802801d47800080806839006f68803c08001e7025990801207b85c0006080089b002c20801008025f700c300801e49beac00029b0240006a080007f025944824e080395b01631086641e9ac8003c08016d90729908050080082320c750800ac1cfd400060312900012080062fae73148002080470f0203c880520800eb903597c800220c980001e0802d650008748012080fa5b0005608024081248b000998800c08003b9006f4080ee210834002a08009eb26421080120808f9f0005ac804208009a900b05880240691e0000217b33c0048080864d001474800408000c10719c480180812247002afc80bc4cd90c0120080585d00aa84821470e6e4001e20956800a8127d58003c08004eb0034508006080420500081c8006080052f03bf88808a0e187c0230080083f2afab481da088591f00007080480800ac10028608094,
  0x44638000a20934c003c0800d1f001194801e080003b052800c02008f7ee300004080bea4654403aa9f0470001e0801ddb0113b480468892a80066081610b0003e480020802fa502b9788024080100f00f91080280802921003fc080300827d4f000ae0800e74c35c003009912e1000014801608232a5000a688014020dd0003c0809af30017f8803408032b700381080b00853f0f000050804608000b308001750813e50018028c2c008c0803e570047bc8004080015d043dac800208003fb015950803c1ae8980046080002f08000590f209500543df5fc00445c261c008a080177b02744883060800e3b04f5ac812070939403d6084d59300003080060800dd312b2a4800c080006b04395c8042080009508003b905c17900381aad18007c0800053c36ba08006153f0c001a08203db0004608028080029504e390816263f4bc00ba8b03f8000e08082b100064c80049191c400200800e2100cae4801204c9900022,
  0xa6f6c300000881620a50f40058080257300468c8608117a640040d5d07400606a749c00380805a7f000e24801634fc98000c3e7840006c721ab80044080017f05df20801e0808021002bfc802a0802429002f50806a0802c17023574809020e1ac009e10efa0002208000b508002090392f5001a0812c490002f88076080efc3000eac802a080b0b1001518801808004cf02188880442bb4d00024d6338800403184f8003e080253d05635c815c08006df00745c810608005a736703881c8080b9dd0037c880c805430800221026e4001202f160000c29f2f8003201e094009a0a227001641ecbd801c008047fb015258805607373c00d801a3fc0030076c540136080099b6a1b80807a0802e0302d83c80d80809cc1006cac810c0800af3192ccc80a411951c00fa039bb801d608cac5700004c802e6b47800042080bea900081c801a,
  0x800eb927e8b0804808000b31b3960801e08015cd13b29480a456ce64024a080018d0145c88018354408006e08000e308000e913b0f5004048ae6c001e07d040003e04685c009684f50800de08130450000c48082080079d050ef8806c08032cb01068080f808001071baf7080460818f110003cc8002460f0000640a85e800300800191080025100b899018c080023b26e5c0837808019ab179b508044080277701493880220d7f34002448df8c0002080071f002318807808018eb009ec8802a080136900af0c806c123f640012087e66b000028810ca20d20025a080142101d204801c080759100051c81042655a4002202a79800063b277c002c6cf8d40024080492b0325fc800402246400300547a4004e08019450b011880e6080c0b3000e0c80040802e250175bc8074aa0dec0016084c0f30000f08086080c029001364801c1823ac003275ac48000605aac400d2,
  0x800bfb0021c0804e09c36c001e25243800060a652400721f9698010e082cd6d00027c82be08039e50472208246080004708000970c3e1d00440801b4700adfc8046080151100564080080800209032db080ae08107e7000b3c80c60386a8005e08006f702666480d2080d58b0034c8800e08045f5047c9c801808059d1000314807808037df0047ec802808075eb0018b480304155b40050539fe400040800f31446a6c807808034bb0014948062216260003a0330cc002018967c0012030e08002aa817bc0042c922d0003c0944c801240802a6d012ed0808004dbd000220802a9d0063cc80503aeb7403720800089021058819e08044bf00196c829808033ad00239480080e6834001e0ae1f0001e0802fe709a2f4806c070c84002a0807673000c588004080800f00054080804700c0000a0829c4500060c80240813e910004a48036104e08001e0a9d6e900000c8006,
  0x84bcef000224804c080045d0056dc8018080c24b0012b4802a0804db10016f88044080095f028040802e2ad70400ba0800167080017b19acd100cc08136fd0014588050081d107000e9881bc1dfa400052022efc00842bf7f400380adc4400180800af1001804802a08008330036a08102080836f0009a4804c08038e102591481402e460c03ae12ba88002a0a4974000c0818b530014a4804643317000187de080004216719c0024080004309405c801e0803e29004308805a08001df12da0480300800f25056ab480c0916eb4000e080026503e3f880b408009354dcb608046379adc00780803f0b0016ec806803f194027c090952b00004480960247300006080401b04e994803c080489700597480c00801a87000b6c80469d57e0001208000c508006cd024c0d0012080b1f1001308800622d6040006080004308001191a6d01004814d9f0000c08d9f91000048808c08004497232c0806a080cf4d003b4c8096,
  0x696e04000c08365b30005dc8096080009508000e5021661001e080003d0e14748018080f48b001f5c80380808851001504802a08005111ed7b0802e080b6b1007914800e0800185dc5b7880d202f87c000a08000fb08001c102a78100921d9be4014e080090508f640805608018b3001844814e080023327d8188384084828100009080140804b6d000598802a05854c00825f6d90003619316400e00801b4f015f74802425420400286c2e5c0002080174103c57880d040618800600e6688007408008831f68a0804602ae04006e080016f009cb8806c08007cd0b3de0800a0801ddb04079480068c7d80002c59f45800de08079cf00305c80720804b070024c880f606679c002211fda8006801aa28006a5f258400c606223800440800cb9003f20828e090a87f00001c81d403d834007008044a101f8e4801a080442903f9f8805a08029830071d4816608027c10225a8801808000d30a5408801a,
  0x80008308000df2f481d00120beaa0008c0419d800be08007c91a6184800e06cb900024217e38002a14a5ec000c02e36400060811213000910803c080334700228881a267ffa4004808117df000dd481d6080007112be488030080017b0c25e8802a08d5535000014809657d7a800ccdb6340001c0672a8005c0996ca3000010803012f4f00042057824000408058ff0101dc8014080010d080050b0130dd003a081620700016880780b4618007208012b50d11e4800e084b70700042880107ba3c8015c08dc00060208008510da80480480802cb302c354801c0804c9900227480126420900092080177b00322c801c08003d73accd480020800abd0063d080102cbb9000022ca50c003c080b22d00719c804c08000ad0fb10c802a08006a100f438800208016d3000e8c800a10a7900002080193100091c801c090d14004e2082a8003e08013191ea2a4803a0800049733db88012,
  0x804b3b02c1a0805808141f5000bd082c68e9aec019c0800a13002e2c803cc404dc003e0801ddb0032d880f608002cf02230c8018245864002a08002410107088018080184302ed788046081916900087c803208255eb000068802241007c000c02f4240074189fd40136080364f003048819a080028100aab480303068d4007e08005270e1698803c080786d00abb08094380c280074418f60002e083e48300048c80360808fc900838881ec08006fd0b9a008144080179500e2f88164044cf00012b875c4000406036c00da080043f051e50805a0801a8902d3d48022080eec1003e2881280813bbf000118802a271894003a08013812970c0800c080078b500e0880620801d3502998c82562185f800e608a337f0000bc80180804f3f0003bc802809078c00020800eb7010f58800608031c3000adc802adb27f8002408066f5002740806408060d90083e880965303dc03ea7ae338011a,
  0x29dc280324080976f0005308018080079d03df60806c08026f50006688004080048123ee00813a080010141a1c480a217dc98001c08118b5002b5080181b99600006080663b0177cc804a0722c0001c080038b00bec8806e7a76dc002808009f727ef348008080085d25fad480220805777004848809c0800359007a70813250ad8c00082ea29401d2042d08004208031a900c8c4802c1828fc000cb0f4dc003a1fbe70004a084597900003480a608004cf011cd0805408011a12013a883d44863a001a2081b7db000dd4801408081a7015d2480520800e8f6d65908060278610007e088dff1000054814409a411b00000c802a0800b299a21f88080080011911e198801e0803e11006424800c44ba24000c029ccc0066080340104d2c0811808001a334e8d0804e080013701356c806e0810525000178806a095a37b00000c805a62d6900054021b5800207fee4800040337e00020,
  0x8000e50800191062a41000c0814e61000128800a080c623000324803608008f92846b8801e141bdc00600477e400080fab9400160800e09037830806808000e308003fd01a12100ac022d580048dd5a280014275c500012080059f230a648036080007f0ae400801c0476280056080146b01ecf4802202734803b411d870002692378c0036206878004c08001a31390e08032080428300344c80f01b933400b83dd1cc0456080727f0048c080c008007577eb7c0802c087f88f0000e880400804f2500379880020b8ac7300000480060938e9b0000288030057388002a0800a6100355c80186c1924004e080676f004168801c080040917d720802c081f963001058801010001c900a39880440800cbb006ce0803608002390198bc80300829935000244801c3d7574003e08001330613a08028080259d01167080265b5fbc001802f0ec002e08304330000d881560800c417157dc83ea0804ad50017b88110,
  0x8000b308003f503eca10024019ff800180807e01016d88802a08000f1086a24806208012c107f1f0802a26f0fc0064080006749a214808c0800f29087154808e12bb80004e06032401ec029db4053408001afac1ed480260800853326528800c0b9ec00006227af400340801d9f01290c80200ba2ec0060095ac4006608002c5373d00804208012af0a50348054080010f02d694801008390110005f481ce0800b9b0071e8806e0803a670003d4800a080997d000618804a0809b9500938c80100803637004efc804e1a46a8005608191ff00009480460800c2f005ee0802c08000c508001c904a24900040f1440002435df78006e447284001608008290069f0811607b5b4003c080319f06551c80f4080d369000c3c823c08104bd0017a4818a04eee8000c08011d7107340801809f870001a080be6f00097480360803a6d004b7080be0801d230018cc81220806217004d5083300800115061fd0803a391134000e,
  0x8127150005288012080326b001a34800c080064100a6a4800c0813c390001bc800c03855c00060800dfd0ec7c0800e086ea1100011c80400809931001a94803e73502800180802add000698801c086ac000a80811ea3001b30804a080025109fdcc8024170264001e0801c2d0160a8806408005fb020df08068080009d5eaa4080068013bc007204aa70005e08003a1b7fc0c803601b7f802b408013eb004cc084b006dde00030080057700f68080160801ac900c534801808a8b390000248054080151700627c8236080683f0043108036080052708005fb004b95002e08001d3010968802408014750d5600801208040b7003ef480081002ac003042001c002a4c74f8004608052eb009024803208164a10000c88054080258d01b980801cd921f80024b4ab0000680801bbf0152908012089521500008c802203d69800243a0980005408007c3020868806c08006110c0c0080840800455004fc8801208149ef00282c80ba,
  0x80007f023af081d0080040f01b4d0801c0803d3f003618801a080b01b00affc80900800313015eec833a0800a1fa7dab082840800e3511bf8880460839f3d0000cc804e08003052dff00803e0800b5d00847c800c06784c0004080c9eb002dfc807839a41c003e08002cf1db02881181548480030081d5e50015d8800ec4103c000c0912d400224558b0001804d34000c8381a90003c08002870110388058365088006208412f100007c8046080ce8f0001c880320826b7f000394801e08000fb08005030222e902ca2b250c049c09f86bf00000c801208018f5039a08801edadf5400c208027af000658805e08069c10017c48006080ab5b001020804208017e104412480020c1c58002a080142115b4948022038580000608066070128c480328c0450005a0800ac10611548078080741b00eddc8012080ff49000128808807d298003c08003555ac8408018080954b010410800c0801ff30057788050080dd230001888010,
  0x866bf90001cc801c081ffe10000cc801e02e788003e024a54001208001611925d88016080033d0e6c1c80d208007e1013308804e52d22c00fe08003a108003d7006dd104ba08003fb00cf9c8012080067f073cf8803003d0c800020249dc001e366848003408016bd041a9080020800cc702ff5c806a0800a61499e18806e08004fd0081c480ae0800a1364d0008010080016f01f0e0803202ca7400281f782c00a208008511ba398802a0801c330db1bc80180800aa93e90c480149a8fdc002a08157030002a88102310a5400a00946fff00000c80c20856f6500022082aa0f0b6400ae08029e9001170808c30ad48020808d0eb9000018800608005cb14b254805608000c508002f5017ed100a002ed1000c20803455000994808a080045d00ed688028044208000680a414003c080014b7b3024800608030bf0071b880269dd1740006371480004208009eb023e1c80a8071ef4002a08063c100383880c4,
  0xc2156400320801025001b08803c08002a50c3e608018170e100076951b4c01c8081cb490010ec81be1f9ec8008808043bd0244c8806c88f0b000560c9afc007e08003590209188244080006124522081da080723b00075c8032080728f0007e88058304db8000624081c003831637c003008080a5002a74801c0801ce102e6bc8020080022d023114801c080463d018a748018080157f003324801a169b58003cb21e70001e080079d045ac4801cd2afd400420803611014e68801a0253b4001244ee200010a2c0c0024812e8d00270168a9003481927400078080a26b004e50808a0295cc004015e0ac00080800e3b004d8c8030080179f0f4f4c809608805190000a080ac0800833bbfd88804e0800e7d0a01048036080152b00aa40803820c47000581145a0000202669c000a1f1b98005408038d7001260801808018d1003c308002,
  0x80538f0004a8802e4ad63c00425829d801e00801c130009d882c008022bd003028813e33887c0210080079f0089bc81c00653dc000608002e71ea290803c321468004a08005f300259c800406b9ac00300801253018c54803004dba4003234589800286efec8001408062d5003d60801e02bc9c0024080ade7000314801c0809f7d000d2c801a080010f00ee30805a080022d06685c80880e7e34000e080018500b390802e082b35d00060c803207e790005e0800779046524847432235c003808005650328c48094080128f00510c8006081d3770000d8801a8a28dc000608027b9004a38801608020ed00122480d208012bf0044b8823a0800fa71ab1dc81380800397128fc480da030760008a327ddc00160801d75098e20801a08021b3004154805e0803347013d70803808001a307e800801e0cd70c0054080055d01ba34802a083c0b5000428802e17370c005406f8940024,
  0x26c3c006403744c003e0599000028080094d08bf50800208eb1e70000448024354bfc000c3302cc008a14bc48003a08001f3080025100f0250048080d2890060cc80440662540054030ac40070080ed370007a4801a076250000a3f47c400140800ef9007cc4808a0afae000040800463060c18806c0218400012080a715000984801808005ab13dd84825e080215f07fe30814607a204015a080006d08004d5055b91033601b1ec01c208070ed009780801417de48002408342df0002f0800c080860f014ca880180800427006358805e0800265227c64801e0800d8d08d87080028d9c1c0004081abc30004d48080080055704363c801c08001fd00981c806202aef8000c0802d8908b01080966076c400165c239800120800e2f05832c800c080080f16f8e480381aa53c000c08003b32bb484803c054b3c001e08002c5752ce08034c07cc8007a0800d131d85ac8036,
  0x3676a801d4080195b0670a0802e6f4854006c025bcc003008036ad07ef54803008010030ccec4800608004190262e080120800c0701716c801207f2d800bc05bbe0001e1db04c00de0802507011648807009d5d80134085579f0000a080b817979000b408006ad004068801e771114000e8d1910005e270da4009208009f71d149082980aa6a001d6080177b001b4c8058cc2e14000ecf4e880030057cb8000c080059300d6d0802204f854007808d2a0700005480ec01b3d40102086f4f1000020806a191934013a03ca88015a08023270236ac80e60af6d800520802195023dfc802608004e10d15488004080055d26b620806c08012370730c8805499f120015e571604038a05d430000a08003e503e454804a080059508169880220801091005cf4800e19fcb8005844ad6800b4080005908ceb0801e03026401b8,
  0x801795000c308032080038b0071d480662e6b4000162d960c005a079da0000e4fde6400480801d6902af44800c449cbc0016198c90005008002c50440f08090079750000c08000bf08000c52613090004080007f2f0bb0801a6f0c5c001e048da0003603354400400ab59bb00000c80600e9b14001408002cf1341bc806a08000a37021c8828e02b4c4003008006f13409d480de04194004aa086ba79000054802009f9595000014801606ac8000b658d83c0030771b8400480801e49003874801205f200003a0991ec00325831f800180a94e17000008801e0d5cc40036293cb0001008004eb4788f0801a100001f080004710a89d000c7e27ec0030080148d00d0fc8028080025f3f71f481102ba32402d053233c002e01d56800200800133080017b013ee9001207b22c008e0fe6280036714bf4001a08002ef08003470066590078,
  0x2b6c000760800d0107f854801a088a4a900002080427c6cf400049ae5f400ae61d238001e080d2a300027c80125ab0b8003203d9dc0064080025700ee5c80a208000e308000e90d1b9900740801f7500130080040800119044dd88014047a10002e04062c01c4081fde300071c80846f68ec0070193e24002408002595df534800e08c2a0001008043eb035e80800803ee100016081a26f0006cc801808002957b40d480140802f8106310c8076082c79700030080240803c53002ce8813a0cc3af3000004803a080000d1d9bb0804808024b50006c080566e245c00245d8ee4002208011ef015f7881da08019fd0fe73c841a66912002220814add000114806e0800167044b0080c00805a9500a28080120801bc5011384803c060d3c0016080109d0674588014080028317903080480803dbb00080080060800083080060d02decd00480833e9300008c803008119390003048036a0cf880070080243d0610688024,
  0x800115017474813009276c0024119fc4002a24ced0000eabb4dc00300807a2300dc34801608024dd053bc88038080b6b100660880580800fb51b6be8819a0459bc001602d34800c208000c708e2dc80120802527007d20802a099ac4d00001c802e08000efacef9080aa08321a70000648016305cd0000c289ff8010208006a107d75481fe0b9928004e081cfd3000e4c8030080015b08001a502d33d03f2080f7eb00014881000804b3b023ad88042080016708001c902be6d000813efbc0022080063d0df0e0803e0e9ec400a80f2c14011e5353f8000e0868fbd0000f4801e080061f003400802a08005812233c4802e080009508001190bfe5100020297640048ce6ce400ee08003d701a0a08026080100f02f314803c0804a5d0028b480780800f0d0010f4801c09b63400660800199d98348800202bc2400160808e79000498801e080038b00d434807e08002390efc4080ea0bd26400c808107ef0057ac84ce,
  0x809a9d006abc800208121b70028008012080142108938480546b7d7c00942f9004011c0801e4d0b9a4c80e408006f7004e94812033c764001c0801271090ad4801aa83f20002e5d1ca400140ae2cc004608001a50b5ef0800e3b22f4001c240e1c00420804357000e58807e08022b70103bc801e0818c7d0000c080301ca9a0005a08046d5001e24800c08015430180e4801a082141f0000a0815c10a30801ba977bec012e02477802dc0c5860000a050d6c001e01a55000d8080002908000710702610122243934001c0800c7700159c80720801ec505484080b008003b902b4e0801e080007f08001b10921ad00049ce904005a637bd8001e04f73400240ced3c005410e72c00b4080393d0062dc800208002870087b0806c0fba08001e09dcfc0016080008902edd0801a08c25610000148022099b5800860802eb705d4548082080cac30001f8842e,
  0x42f880007e7795ac000a080004f49a610800208046c7003194806c126fc4007208074a7003bf08088080a5530001e08110080011b2709808082082ef870002ac803013464c00de08006470029a0805a080017f0800281039d2d04f80cb7fc011c5ac34400dc08045770027b4804208017b3072ca88024080046934ad008050080041b005320801e080089f05e90c80120801981022000807e08018670060ac802e080674500205880082babb800180803cf7022a1880106b6148002c08349a3000170803008009c70117b081ce08070f900c034800a0867ee5000120801408062270077f88006080472300343c80342cf4fc001e061a58000268161400060808d850008d88064132750001a03d9f4004e01e52000760c132c00da0800fd90721c084f25a4bec00760a7d90005c0800e710047d88006080060d0038cc803ad8fe88000c025da0000e08073df016054803a0884be10000308006,
  0x6df08007e09933a500000c8044144c74019208003557bf0d0804c080007f06fe288116025c3c0088040c8c01b20805a7f001a7880c480a1500344080266f01b7888078080df7300228880fa08007e1029004802c08039c00302623e40012319fe8002205756400300801bc500b01c801a0e9a50000a085129f0002348096080032b008550801802eaa000321ab9dc001208006cd010d3880f008014593183c8806654811c00280803aa90019ec802a0809c4900088880740800ae72789e08052080094f008874829a0808893011b08808c08182b10000b083d808135cd001880806608001b700da54808a9d636000a63227dc002a080002f08000951c4d01000e0bebac005e1e7128004808001b147eed8800c080160f0ae78080125151e4002008016eb04ac9c802a080149f005648800a08001eb03b73c809e696e6800100fe6880068080155f0076d8806a0ef214001a,
  0x474cbc0016080120d037fe080a80804fa501a8b0803e660e0c0046080926b0014e880b008006f100329880284b7ed800e00ad25800be447aa40218080c83f00063480a608000d30157e080380848ca900023080123c395c001608013eb00672080320803127001a2c800436039c00ba080001d080009d0bff41028a080051b073564800a0800a571060f88002080bd190003448030a3855400900800b8924a4fc801c080006d02d57c80f85805d40016080030502bbc080440809f2300179880a8080041b005018800ac2bdc4004a0804159002cc080b2080018503762c80c60866ba100015082040bbd5801d008007450046a8800c17ac500016080004f167f04802a394ad000080800313005b008070080038f36b9a080124ffcd400501fa354002e188100001e0800089080036d0c0d4500921849a0004e1c60f4004e080006708001eb02357900840814141000160803c08031db011308804c705870003c,
  0x81ac690000f0805c261118000679487c009a0815ed10017288008660e68001e0fed9400a805e8140016080089f896bb0802a08006b9003f9c81ce8a37e0005a08002950800371012ef5022e081762d000150830e08025010c0c04803a38d9000002c68b9c001e08002090916c0801e080015b01297c800a9ea6300038080631d026c0080fc05792800fa1bb07c016e0800b894ed218803c071f4000140830799000598800c08028f700758080462e9d3400021bfd70004e1cdeb40004082e02b0003cc8026085c87f00010080a6080075103a0148110080337900f94c8012081886b000770802a082956100008c81540802b55008cdc806807d7ac00300804bbf000eb4802a080b875000250801c08000b593cf1880a808000b321bcb8811c9603d0015a0800b4705c1fc8188873cbc00a808004a902df1480b208139bd000a98800c0800133080016110f0e1001413efe8001c0af740007a,
  0x87bbf900005080960ba16c00521c3aa000b6279e7401e04536bc00300808131001024808e578838005631705400fa034f080012080008901fdf480aa79066000160800059080023329f9dd00300805f3300027c80420802cff0084908042080061f0c08648002dbddf800520378cc004208003f500c8a0803c441858002022ac380046154734017c080524500052c802e0800a7538d558800608015970596c480f008027550448ec80060f6450003e09bf5402b047214c00a41734c40262025458005008116c3004c5880d20800cfb0784048042084661b0000a0814225c794006c01c764018008268ab00027c80aa084a311000070801808016c30254008010080118d053b20801208008db01158c80980800d850034648046022200002c107b4800187d43c80012b7befc000c08006d900b99c802a0256b8000a2f75940042,
  0x8005c904745c802208005ad0089708002080827b00dffc802a0800c9d173938801c0801a8701a220803202330c00760800b47034470802a0803f4003c080982f0059c4800217ef00006a0fd68c0038080040f0e426c802230eb0800361ccfbc007e0801ea101fcb0801a071e4c001213e118004e0992b402d0618f1400280803a510004748026080003508003fb0ec2a1002208003f500c9b48056080009701dad080361851340048301744007608008f90042a8801a0670dc0022080079f00813080240236880042028f2c04ec08016d900d31480e408000c10380dc804e08000b5870ca88036080f781000f9c801a0817185000118803008013930044388028080006b02ec08802c080bc23002ce0802808020c501d13080300800241014cd0804e62390400020dceb0004e08156fb0021948042336f1000726eaf7c003c34ff5400243e375c025c49b5f402d2,
  0x8008830269e880323cdf04008808010854065fc804426b69c00249db284001608023ef01d53880180807879003df8800808030bf0015f880100802c39004ba88018040728000208a8c9500005c800608b0fe1000028813e4aff84002e4cb33000120800137042ffc8012080010f0f985883321ad91c0172188a00058e89565c003e08000a729b688801608031730061ec800e0965851000020803c08042610005088072082eff3000094806a0e2cb0002064f0f0001c0c39a8002c0639e0000a0a8b640078666e7c00080800d8d27671c80361e6820012a08003f103b79c8002080051500c92880220800aed14a7a4803c0801efd0068ac806819129c0030080016708b22c8036094370001c08003fb00772880aa080d40f0001c4803a08000255de67081220800283008f5c823e0825bf5000f308008080013302902084a8a6b4b0001808000d30800329037c21002c0808927002ca8802a,
  0x8014590050e8802c06a55000580ac80000620801a8701d08c811808b27b100008480ae082ab5f0004508020080aa170022d0802408000f1027da8800a499a1c003008511a90002dc800c08000616c56c4803608012b90014d0801a080015d0174948054024e54002e0800713167808803c080546101ab808062081e30d000f74816037ca94011c08092e70005fc829a08009430b4050819e132cc400640800059169884804221c168004e0801367003204803608006072c400080780800a675c4ab0803008001df1538d080e00c3df0001e6bb57c00220800bb90017d0803e080009701ba94801264747000ba080094f002efc80e40800c2f0023fc808409965c002202e218000c4a2590012c668988003613401c001a080060d07758880ac0800577171960801e03a4ac000629c11801e20801d23001874845629dcb8000a08012bf028f14800c1de4dc00061cbdb0003c,
  0x8d976800b608366e30000748112080060d0045a881a608000832b5fd4800c0800c419c4a0c8138029d7c001802172400c445cb0400380278440004081bc91000d74801208000d30a84e0800c01b6a800b4080279d03012080d20803979003e04806e0806b5f0002e081180800eed002190802401a56800660809d5b00312c8146731cb0000a08031390059048336080049d0031b080304a8a10000e0800cf104b1fc803019d53400c6255ea800964030b4030604ebf0001205dee400700fc4d4006208002513fbf38800a05553c001801f7c4001e0800257080083f0074e900180800241078df8802a08008c30104dc800e144b1800a8080098501397880460802419007524c0c60880e0004808035a1004770802a08004bd01fadc801e080047f04c380802635b784019805288c0028082575300038481b27644b00256080567500465c80920800dfd005d8082bc,
  0x8018f502d9b0800c9964a8002e08011150038c4800e08011052a5f60800a0809efb000264807408001df74981c80340478ec028e04ab20018008016450613e080aa0800a9f025d2c800a01fa8800b0081ab37000998829e080021d00f444806e051280008208009fd003f3c80f63bd210003e5d27f400240804937003efc803c04cfc40054080160f09721c8016080044900d68080080800827036430805aced6ec001e0803d8500248080660800d6900250c807c080080f00492c800c080233300102c802009f92c0016c7c75800cc08002d702136080240835d0500010880720901bc042e988b28000a05b434005640d978012008607800e408005ad003bb083c002c65000180802717003ce0801c024be8005a08000f10142ec802a08054530013e0800808005095a3050801205155400340801d3f0009b4803008023b100209480120807d3b0009c08024080582d0004088030,
  0x8005c9003c648016080357703a48880c00802e37055e7880cc1910a000e6155f6c01b4081f9510003b482763381c001dc0801241011be8804e0805345000fac80220da718000656237400f6241830004e02df6c004e08002810116e8800c0886e2d00006080740804d410012c8802408c2900004200fb8000208002e31a5edc801e08014b70075f88036080457f00034c8166080020b031350807e5bd6940002081ea1f00037080480800f5325a0e080123ed2e400465ca2100080080268f003190800c01cd68012404e8d0004e0800f4d176e5c809e08000a301a588814409a4d99000010814a08005e701ada4803a0b9f2803f2080002b080077907f86500220800e2711dd8080380816d7500037080520800b990de99c800c17a324003640717801507e0498001201dafc0006094758007a1b9ff4000a08000b50c99f0801801ec6000300dde800008,
  0x6a7dc001234e108006608adb2700002480620823e990006b880c00803143014e48811812652800f208391850002b480301bfab400ba7a54f0002409804800a008e4b4b000048803007d5f8006208003b301cc3c802a635b100010077af0000c38fb08005c08017d50030e0800c04aae8001c0806d27000210802a08023f3001f8c80380800fef01e35c802a083398500038880d2080848b0002d480100806fd300054c80c2063910001009b3d0003c03a518017603670c002e1856d00168080050bdc74c0819e0802e6f0010bc807408001cf007dcc84b008051710016dc800408003fd034fa4802413989c003608091d900c48080788a2bb00002124e8c005a57e5a8006a0809c11001cd4800c09449bf00000c8042080219700d9388038080c69700153880186765f8005401cbe000a208003591bfd94806a089bc5f00007880140802f4b008b60801e,
  0x91050700001880240802b99022950805001e6100058080001f080004923940100f8080007f08001df181af1024c08008c3011e58800408005f30029d080c60800241551e1481ee0654680190080729500d9c88006080008b080010f2100fd00140800265021c8c801e080085d1201d8800c080403f0010608058081500b003570801243b39c002c07706c00460801d2100b4a8816a937064001c0cebec003008052a5000474800811af74002a0801ee300836881680800853001ce8815c2e25900052080042d1381d4806602b860019a39f964005a080105130159880640859b0030808009eb15cfa0802e08005278e3524801e08018eb001e48800840e308001608004275075ac800e08058b50146b0806008035c30129b08010080047f0604508008080b26300aac080820800f7f08c79c80660806dc1000c30815c0623e8000c080db430014a0808c0801231264e188018635c38004c081ac95000b40813e53e2cc034a08004273ff6108142,
  0x633004004808017232a11ec80460500a000080800c95002c90800608003c7006f3480ae08007c90de248805ea2f9b4006e01a870004808007bb0053008040140e8000200800043080011504d44100360cb7603000004803a0800ce301cc2080f8456910002a080005308372c8028174dd4001a082a0e3000238811808003b9003ca880927ce78401a80801f9d0017c4802408782f90000fc8006020ee00168080079d08a930808c0818d9d001568813e060f6402bea3d2c0023a067a840034080115902daa48062191fe000166eda8c001e0800bcf0a3698801a6af5ec000408003715b1dcc801a0ba938000c080259304a830805404df18000408016bd01d5808006083121100009c802c0815a1f00089c802e080127d1a19c0801acff5bc009a1888f800a87331e801c401c780001c01f488000c092cd00050310e50000608006a10bcc8c8076,
  0x1f95300008083da21000040801208008c3021d54800a39e298003607824c006e0857c3b00004080884031700014d05fe80072080467b0008e480220800ae7005ee081262a386401740819d8f000b948158045094042617ae300030b9ec70002822c200005c08037d503a86880407eb178005a44cbbc0014061cf400125858980028080060d004fc8808a6cd8240012990b400050081160001e040ea4001822f9c4013608034af00394880201082c80018aee558003c080038b17f4a0806008038e10014e0803a080112d0d697481380802221018c6c8006089a0750000f0800c543bb80038081c637000268802a350c8c0036080099b3aded8801e02792c006c080501d0005d481c00801ec102b05c80e43e622c00022fece800900803d2d00446882fe080c30700012c81f2081368500337880cc093874f000030801a,
  0x1800007b75ce8846e08023090e6c648360b5005c000803aa84003658c7e00018083066100047080040800259048ca88002649454001008204970000b4803e1f04f800ba01fce4004808007bb001d24803652ce88000a094cdb500000c8008281b4c001201a770003a082f09b00033c8020080023bac6ffc80040800b112f32148006785d48005a25aea4002c189dc4003608029d500211080606162b00012ccf6ac00060800d8d00fc20801e08001cf0eb1bc805e0800eed006e58809e0805453000a648030080cf6100879482c80800fa700164480aa88f38800a073bd380078174cd8027e247f2402dc08027b30020bc80340830ae70000548060081b1b50000cc802a0800b7b0042188054080009d0f7f20800801bc70004602e77c002008042dd0043fc801c02ecec0032053e28006401a8e0002408007bb013a588114082e7c90001b080f0,
  0x8001391f6af8803c185ce000e808004a3658770801a080161500172c8022047a4800fc01d16000140801b3706f02880761cac3400a2048d38000608004432003dc804402b1d4004801fc34006608006230047d880ba080041b65dea48010489d5c003008001d3027e7c80080e35940058080738500fa2c801898418c001a0800d8b04b74080160800d8d3d6bfc809608d4c80080585ab8000ab9bdac00cc3b661c018202e088045c3e3480023403ed98000c05500000589f7c5000383f0c20001008000a308005bf0245410002085d17500010c805209902f1000018804e01c2e4000601d370000c08bf38002a8fa9cc000c058734001a2300c8000cb8cba0000a08028db04c8cc80fc1c91f4010e08014a10033a88008080042dbaf4a880760801021005e74802c080044300e924806a0400b000cc,
  0xd0bb7000181b8d0000080805b010007d0800a080c005000fb4822496c9c4058c08013491d526c804803b8bc005a08003fd198f48805a1a8fec0032429fa000700800097091d40802608029e3010c84805a0800aa9020e40808208009a328a76c80621c7db80018080078d04ce888034580920007e080191b005eec800e3f98a800240800c11003e8080580809b1700093081a608038d502b8a4800c890cfc002e08a1971000030806808cec004b6d2569c006058d21c000a0808153002400801204896c004e08000a70549c0807a959e240046080299b002f4080803f73c0007c08019b1005c88801e08037df000a5c802401f2fc00300b3364014c0800685a5a154806605b780003a0802ccb00198c8032080b4c1001f188012a5239c004048e364006602008800ba08008213e394c803003494400020802e85003b6080b40803ebd00039882d0,
  0x187104002c0807063000374833029a67401e408003e500510c82f008007cda1a16c81ae6c6b28003c0e7ea000322e174c006c080028704505c800a0805fe70006f0801408000ef1c2748805e02c91c00120ce47800080fbf08002408009890333d0801c0f544800140802c570922308006080017f02c644800a01e210000c08107ef00214880689e18c800180801511002cc88006234f9400a00802a5f00060c81d608021f500b4208078080048b004870827a05523c0086088c30041a36c1540016060a50001e080179f001044803c080279b01b654807891ba7400600558fc00127657680014095c049000020801e0e5c6c0052080139d00b040800208007cf02d004807e0fa24000700800f59522f608026080f79f0005ec80400800925008ff4800202d1d000400801931007230803803a7600046080164f07e2f4800e108c880064,
  0x800959006e2080100f228000b408010e7021fa8800e293b34001e0800335009bc080120805fe300049c805245637802300810ca90014d881eac5514c00b40467c4011428d15400f608005b3005598801a082e1b9000244801209e990001608004936c11dc8014080115f30316c80120af151700000880640629100020aadbb0004e46d3140180080082100725c8048153adc001e03087800220800d8703e07c8006080044901525880140965ad9000010801c102ac8001208015f72692ec8372080a9fd000150825abdc64c00ba210fe8005e0595a400ce0801307010630805e0807b77005c4c800e08025cf112898800c083c9a700032080e87b8eb0001a5f267c005a2ce3e8005e081e649000174802a0806493004098801a0804ea1001d74805a0804b070408d0800c0fe9c8001c08035dd00aaa080300800419bb3080801408013f9005a0880ac08008530285008036,
  0x8003f10800599007a050056080035b77a260801c9c1de800120800af3009f9c80180815da90000cc801405fe94002e065c7000480800083097bc0806c0800727006c488014039bc0000cdcc5380024082e067000920800429db580012277e3c004e080004708000b31211e9005a15ed6c001418055c00220807b5f004c0880440a2850001e0800329d956ac800a080008908001c10234610012085b2d700009c800608022390578d08024084f6bd000078803eba3c1400960812ec5000f8087ba01ffa4002008039a70012ec804213cf78000a445f14002a080058f06e82080146f4a780028080157d156dc880180809a7f001398802698e6ac001c0802fa50007bc80a402c20c01860802ed300362080820baf84002c08d2afd000044801004d3340014080172700721c804603d05000126ea6b40038080050300855480100845c7f0000848072041d18011a080002f04c37481e2,
  0xbc12401d60800d8d001a688078080015d6d7b58836403dda000180800c958301f0803008062a50011d080188cf8e000140800b8d5d5378830a0376bc00145f5f940016796890004a08002ef2f3b3c800a1e96a8000e080f48500011c803c0b5c0400240c5192d000004800a08016c303940880180800ad904042880a808002b3b49fd880780823dfd0000788080520f8801862dfcdc008e0ddd60001202774400b0080098f00697483304050c40066080931f000dd08010037530002a9864e40020080040700448c8058080c9b50001a4804a5ecd98001c08000fb21f000805a078a2c003005f7e400120808ca7008ce880361c11cc000608000830614d08002b10454000c0801fbb0153bc80820801bd10274b08002080063d00799c801c16764c002a132060008c0802e7900b7c8801c0800281176130802009b7fff000010861e071e1c0364,
  0x3c2f4000e57c5f8006608003c701db0480188932b400220800b2300cdf880020bead0d00000480640808fb900018c8012149388005077aed8004c08002d7060b1080480802965000d2080146b36680012639364007e0a6170100000880060be8ac00a25d611800120805e2100e1dc8054080e1e5003704801e8ddf000064080abd700c52880e004ee98001e0bb8d770000048330080011900dec4832408340b50002ec816e0e8948000608b2181000014805e38de1000120240fc00120804a8f0009d88012073c74005a02caf00024080143b1b6fa88044d23e00003a94d70c006c08002f5008cc4809c0842a5700009c8044a0d734003a080114717c28080c60801085005544800c08017cb00128480661cd5b0003c08353030002288032029f8400be080328d0066788092084af7b0000348072b433d0001c08031a9036df880145b39700046,
  0x80085f0a962c800c080a70f004eb4806e053870002891d4c0000602aabc00660ce418001208065570025bc80f270e76000700de6000042080005308001cd40bbf5000c080089b13ff8c801208019c7006cc08018080babf0022508062082bab900072486a2080108500ed08801e229ffc000a080003508005170844690018037ff800080804453001048801e0807e79000344804c0acf2c004863fb64002a0800329012b40805a0803469010d948114080ecdd000bc4801a089a3730000708004080156500271880960802b99002cf480720801a17006c188038db6968000a0807efb0020dc80660779e8002a08079c90045b4804207c3500032080630500074c8022080003504ca2880060800f470414b4800c08047bf000a1480444aeacc003408ac4e300003c802c8cdf8c00902e40cc017870b84c05ee0800cc72172f0800608019ed010ecc81080801d870064448056275608002adcd44400d0,
  0x8504e30000e080580b23b000300fc990002c5a40a8004c08009eb02efe0800c08015f7006b88809e0fa7bc01ae062430032a0801073005d8480680c1f1d9000004808808011d1002634800c08000c70a64c4809e11573800480802bbd0012588042081f8cd000124801608000e501d8088080080092b028f48803c0804a23009230801e81071c00340800e8f0077c4800e3a687000540858c39000038811e08003ad08499c8248082c071000694802a6468880058080575f0033a8809670df7c002a0800c25177708802a0aa4cc0020080279d00218c80400836bef0000fc803608005c90c05b8800608007bb01a124800e080009d022cd080060814d310001648064088fd4300002480b4080a8550028ec81ee051da802820a7344005a08bb195000040804c07ca880008080f859003488800ca36600003a0c07a4000c080263b00099c80120800a810032708068550480002808008e9b6b5308096,
  0x800d1f00124880661fa7b40002427d78001801cbe801b4080048b00fea081aa080183b00fdd4800e0bf870004e08a41e300001c80a008002f906ddac80060800b1b0f2268802c0808a5f0004d080a00819ecd000330800808078790015e0801808021af017150805e0800c31324054801a080234502948080ae080060d4af41c802a0800f07002cb0803c08069df001fb8808e1c926c0042089a5110000d880381738b8009008002091a5d08809a080c1cd001b8480c8084e77b000044810e111c98001c02175000140801d1b16ccb88004080564b0035a08008084afe3000310816e080059900934c8384081e5830010dc800a0e6d180020218518008277c3c40090082fbc02e4080097700d43c806a3f5fe8001408007c9cedf10801e080405d000604800a08009ad0079e08014089828005229eca40026081bd450002a8804008003f5028db8807203846c014c08000e59815fc801c01b3cc001a,
  0x4d36c80046080098500183c803e0805f950017f08060083c37300005080dc080561700c5588090080032b005a1880140803e2f0023b0801201baf400300266ec00908743fc003619cba000420800fef0033c48006160c10000c0801ae30130b880480213f8003a08067df01c1f480422d1cb000c8028ae003160800b99001d1c802a25dfa000080802ea50016f081180800373153a208014080a28b000538802208011d7052be48048029f940018080020b0123b4801a02bd80005a0802d7100ce3c80280800b8d016194808001a3d4033c08046d301b79c823a08001bb0126b080360804db100541c8064081e05300048c803c8b595400440872c050000ec8078157c5400ac08008ad020124804e9e7ee8005602e90c00e87c7a54000c080146f03b2bc80381071a400640801ad503da1c8014a78e04004c0800a2107389c801e0800515143010827008028db0023708264,
  0xad1c8005408048cd016eb0800a054fcc002a0d2f4800560803d1900c56c8022069f48004a04bcf4002a02b39000580800301086dc08108080163d0152d08008080011b5d142080180800aa919d6f080180893c0002a0802fdb0037b4801208010bb000e188042080bef9002a7480102940b40522d2b760022e10dc1c00020329000058156db000020484e40006080004f0800377054741007217c4d400101889f4003e08007cf0065c0809408000250e6b688044080204d0030b0804635301c010a08003c70e513080a6662574004a3692b0001c080003d070428801a0249c4002a080013300c4908036080006d02f3d4804c0a440c008c01c2dc007805f8fc01982ec864014e0800b65038ef883b408005c97f017081920800c8322f41c806e030dd00042080014b01d584800441244c009c1ad594002a01ace80020,
  0x159c740046209cb801ec0b490001d608c835300002c807604ed980012482de400a808707b100002480200800cb904a5c4804e0806647000968804808066730002a8804e07a17c0022404898024022d028001808046c7012fd8801ec36eac004e08071c300b5e0802609f4b400822dc0f00254772ef8001e11e15c001210000e5014e288094080004f08f160800e0bccfc003642e018001603e01c00c808038a7034f1c80280801ad700218480209adffc00242473b40016b69ce8002609bfd405b60800b2304d3a08068080022daa4850801c10972800200205480004080136d000cf080842bd5680008080a427004e68800a65076c00c0237bac003080e71c017608005290036088030081208b0036388022082a16f00006c80560800dc9561a588046080ccd10001a480f002565c00320778a80030,
  0xb9c38006008214d30003e880040800c83002a90800e0222d4000a0323a0004a0e0cbc001c080028d041c1c803c1fe30c003cbbef5400486268d401fa06fb2001320800503080064900378500be080778100b94080060805dd300297c800c08009d900993c800c061194005a08000f10cfe70800806814001005748c002d604b09c010a080009d2b688080280802753013fb08158a64d80009a0800cf7002034800e08000712518f0805a0b94caf0000048064082072f00024c801408000c5017efc80583a6ca400020807f6300777880100807fb50018488074081950100011080222cc574003e0800a6f0048d080ac1eab4800ce08a16401a813caac007a080183706eee881860800c910a33fc80060802e9d000640800c0800a7fca9b88801c08009a3016cb0805acd9bb4005c082afbf0002fc823849ca640020570d84001c056f040048080133727a6448014,
  0x84246f0000e48048430efc007829064c001408dbded00002c805e0811b67002a6081c2080056501745482c645f35000420803ad50061cc808808006a303062480a4080e6e90065fc838a08669430000a080460802221009d4480204e6bec001217e030000418d8a8001e0801ca500720c80560800b29046000801eda02dc00ac67524c005cc1e6dc000456db1c00240806d31000954801a0800529007a30801c08010b10dab68800608004bd002f0480600802c0908abc4804802a5ac0372080008308001eb02038900120821b9f000a44806c05427c000803cafc002a08011e7000ed880120f1e0400520800a930cc330808a03066c01c20800067092a78834a081680d0003d4803611f228002e080735b0003fc8080087c9c3000194802808002930117cc804808005d104a2a4800e08169ff000f20801801c310005408000bf073ec880b4080d37b000b20802e0805e73014d6c801a08014d5002a70803c,
  0x8026290c5714805408162d10000c4801e080030501553080720869fbb000094801e08005f30083508034081b97d0002b880560800be91c8a5480521059d80020080e1fd000908809405cc7000566d2d6c00180421dc0012080063d02fe90801808269bf000100802208176d5000354800208042c503b7b88018155768009a74a9540032082ad9f0000d08024080833f0003f880c4043da002820b97b4029a3d6e48021671cacc01400920103000044803021de140052055ae80012080029302bc14800208210a10002b0800608568400a273c6c000520a57b6f00000c80427d11c8013805f988002c119ed0000a05bc2c001a08001fd0f3b38801c08005953c9870801a0863ce90000bc801247a03800a8080035f01b6e880120b9b8400600802b4b00deec80a80800bf50024ac801e127fd8001208003d104ec64805a08006c5003ca0801202bd3c007c,
  0x80011508003a102058d00608af6cc005a08010691a8c088024081077d0000f081e208f98a1000044800c08dab9100001c802e080015d1caef8804e03471c0024511e84008a636480010408001eb00a49880664fddac00280811ba90000fc80740800257021c1481a20803eff0113d080a4080667d011d98813608000df37191c807e080014b08fb80800e3a6dcc01060637f800f0047028009e31146400a823fa64003c0828a0300058c8138080568900083c80fc0baf5c00cc08003df641fbc80526b3370002c0800f53016c28801c080026500e640806c080007f248448806e71744c0046080006103cf00812008005e7aac040803e663d0c001e0fd8b8003a080024109d734800e601d0800420813c150002cc803639300800be08006ad03288c83a2080cec90002b882e216f1ac000e0e748800400fb8c800060800b5709fa2c8050080406702fc14806c0ac03c0048,
  0x48e18001e0800fd92ac7f480cc0cd954004608dc8a90000188012080081500213c80303f85a4002cb8a9ec00180802719014c2c801008000ef756a74802408038b702b76480680350ec004008048cd000d44809c0800c6100185480f608002570111c081d601ff54007201ba9000e2080004708003d70ead45000e080df1f0033b08046081681100015c803605ebd8002a0846fc000c03f9840006de05a000140373a8008462741000180800e6b0d7b00802804bbd00060080007f0c23d0804aa8350c01480801273009ce481c4080677900313481d408279cb00007c806c0800ce30704a48048080267b0015c481b6c7116801c2248254000a0a4f1000aa4fea84003a0800971015258801a0458140064080a2470066cc801808014710063e480722ee6a8006c0800c070b4780801213d5a4002a080050b147378800c08cd685000030802033a7f00022,
  0x80044900705c804e0800959118e30806608001a3021c6c803c08003c700a32c80621f1218004c080061f01449080563febcc00220816ec1000ae08086196afc004c0546cc00020515680016322884002a0800ceb00cac8802608006bb536f6c8012080059f004fd880720d37b400240752ec01ec14559400520809401000720808cccd9d8024c113ad003e409e420b00000880f672b1bc0018080708d0084a48034080006d06f66c801e117858004a080040f08006d3006b0d006a080dab3001e00802a0800301080052700687d001408504c00060800a6fab6628802408006f7040690800608002ef0078148034080071f0027e48032080118d0368988010336ca8001e08001330ccdd4801e080b26d002c40802a08009f7008d54805a0800f470074b8806632bb0c00e48be084007a0823671001330812410ff98024c01ad30000604b7a4015e37905800d204dd1c03ae,
  0x814ac10002a0812c03d368048e1dd21400121b76d8005a08004930d4c548030080398b00751c804e029728002a08026690042a48022080038f080059f00714100060b1f6c007805a03c0002080015d00fa40802e1bf834000672d30800a8917358002057d9e80004080a673001740807e08145630033fc805a5b70d0003c080007f080010119a9b90140298a080046132e94001a0923d8006cd31b0000160fb874002004afe4004e08036b90548a880700425880014080022308004cf00be7100be080119b037be48062059dd0001e90c52c0156080079f008c98807015dc38003202b0f400760801741001b48801462d110004c05a0180048d4848806a40c0d00003003152000a076bde0000608001cd03ee14802c7021fc004c08002810e217c80129753c0008c082533d0010d88006080080f38792c8088,
  0x23c560002a024a3c00d80801e2b00b6e480660802eb1028810802e227b1401d00d306c01020c977002804f2f90000c1b5da8000c08009d9002fa080329eaeec0018b9966c00100801b6503321c807e08001eb0a5e108020021dd0000c080025104f8b8805408071d1018350824604379c01983a1df40022080008908000a70268b100b0080c0d90004d08028116c4000720800af325c584806e0800355090b808016081b22d000084808a08005950651c08060177480000e08e65e500004c85101c600400421487c00004035a18004208006a100480c800805f5040010080920300498c8024544d9400127fbaf8003e0801a4d216cc4801c080ba2500018c803086bb5400d20800ef9034260800eb6f504002210b7800002a6492400661158b000760800065058c8c83020800cf118c2c0807203f6dc00460812d87000f908018,
  0x8405e900004c8010c75bf4003c2bd334005a0803d1f005fe880080546e8007e08067e50007dc806a08002d71b6eb88054080006d080007f262bc100360800bb901106480023005b000541b5e28004866b7c802ee082452f00008c804802e9f4002425b0dc002e1b1008001e0810753002c7c80184e3e3400368a393000120800e59002274800e08172d50011f0802806ee2000aa0924bc01863f02c001debeee7c00f2080380504b0e080400800061080017503d921000c08021c70d39c8801e08169e7000a8c8020080015d08003c70130ad001611ade000121eba24001e975a8000240493c8001810c93800140800f0d004220804e182a0400163781c8006608005090106ec801808008c31139ac800608000fb0800295013a7100080310000082052c5c01aa080566b01ce4880962d52a400a2080fe8006c16a8200086082ffa70008bc805a,
  0x139d4400280808023008f0482a8707974025004c4f402846badac024a4bb97000303640500002080131906d7fc802e1f1c10000e080008b066ba48018ad1794000c080babf005bcc80360881b63000020808a7621dc000a08e26c7000018800609b346700000c80240800241008094805a69e8b0000e080653f004064807c081027d00078c80440dabc4003cc28f6c00340802ba5048714821806fee401bc081c93300022c8016705ae0007808000e3aa943080140800be10068a88058080098900d2d880da08216310006a481bc8a2f4402340800bb7984eec800c0812d6100193c814a150f68000408000710536d08038080f805000460801c080002b067a58804206b6f4004a07f57000220ce3ac002084efd4001c01a19c0006257898000c02be300018536f400042080076d0030fc835a0647b80356027d840024,
  0x801597022e48800c083250003003129000c2081911700032c82081c3f5c0104082136b000404803c0800d55497644811e081042900474082d8cde490001808020b1000d6080f60803ffd0046ac80c40800b7b089e4480120813c790015a8801208027d107bcb4803208001df007e4080ca08000e9010ddc81220803ff104a0f880fa401d9c0002127570001c0802a730580f880440465500022080636d0133a48014150a3c01360cc5e8001a0815911000b2c8016c765d80008030f98001c08034af002430801e08005bf1401b484ce76c4e800721e8c3400aa06e120006c0800a8b0034a880f00801c7301b8c8805a0808eb10005b4800a0800259099a2080440808837000b988064089f01d00003080f6094fbc003008030d700171c8002095000001e747c34002808012af0096cc8032ca99100036d35314005a080b5a3000a3080400800da3020f108026080a475000c1c800c,
  0x80005303b180807e27c30402686270b4006208002d7015730802208024b50d05548066080003d080006b06cc610050407fc000220838ce9000084802c68062400a2082eaa700026080101b2c40003e164b3c006a08000d35531d0802a0800eb9001554800c0802359001b24802a08018b300cff0800e0806a370003148004080083300f81c803c05301c004408010c10f62fc8018081b6af0000c4808208023ef00dde880922121f4007808054b300b7ac81203f5e4c02460874cdb0000c880e44365d004080f1ae0000414cbf800240800281080044f01d971000806d1c0002e0804c9302d3e48026036e380084080015b0799d0806413ae3800ae080010dc8ea04805a7bfb58000208003fb0441c4800a4853a0000c96a338002a0800e7d019344805a168300004254e73c000c021e6400480802881007884800808104e7002d4c816835ae5c002808006bb05a7d4804e,
  0x80349d00e754802c0802027003cc48046080022d045570801e08002871fdab4808a03fe4000020a8cf40018598edc001808092c006a08067cd0020b880f0080c46f000cd8801aa5757c026a080a1c300aea0810008003d709bd60801e08000d302ae4c80060802479001d58801e08014e707764c806821e00c006608015cd012e80809a0803b2d0488ac801e1a87100008084f5d900010080060800611074434800608030790446488226081351d0017f483f2114e38003a0489fc0042100002508000c71356c10006080a3e700a34480441e605c00480805b790005ec8060532294001608006d30068d08048081714f0002a080300800bcf065ac0808cbcaaa8009608037070034cc801048888c000c5ab5a400260818cc500012880fc08000fb010400804e718f0c002a069410000a0801db7021b4c800298e8c8009608090c1002824814208df480194080164f17f560826e6c2ba40062,
  0x800a31002e98801408013570045d080780800dc703e3c0800608013f9041854807c080b4650009e48060c5fd84046a0e94280036080610f000854801e4b8180001e37390c0012080055d00cb20810221838c009a097b4470000188042b5536c002a081a0c5000c30804e38000039c63bcc092080906d004fd080780800ae70054e0802e080001d0a026c808a05dd5000182393400104080064d0033e88084afe110007c0804813000ee8802c0801d9901b16080104a9640003c88531800540d0260001e08a55bd0000248008091d8400ca0e07c000120f6e64003e5c75e0031e6a00f4001e08094e10068388016080aac5000864801e8475c000c608038c9006b9480620834ad70001d08270463d3000c60a7bac002808001250d6164801e080325d0052f880120800bfb0191c4804208015111cd730801e080782b003b64809cbb0e5400a22698080012,
  0x8010390031ec8026ad6aa000282acf90006e082c4a10000ec809c0800fd30986cc8030080099b30efd480940800347059f4c80dace3f80025e080181303ca6c80ee0802e7f0008288318084d3f30000d880140800071080019905879100541958a80042082ef0700005c802e3f4c38002a08000a308003ad030385005c08002770138a4804c08001f7254d9c807269a080013a083c175000434813608005c9026ee0802c080068502ec5880960281fc0012080007105886880341cc5300096049284001a757ed00174560b5800844943c0015a080127102f844820c16d05400421cb3700190064350000608078bf0086f4801a08004450800a390036b100460635c4003e08193df00041880127500bc0046080094f3983e88168080015bcb5bd8806c031950012828a7e0004c080022d03bda8800201e3ec00280c7134002608000b5022da8800a0801a5117fdcc8008034cf400d6,
  0x800107038f408044256a1800162c2dc4006e1ad3d0004e080532300074c80180800a9f8b36dc8006d4b2e800542947f000ba05a0bc0306384130004608000d308003e5011a85003c08287f5000084801408babdb0000748012080049d17ce60802203d79402d80802ec3000b1480960872881000040806a114684007e080c853004d108006053f34003208000b508c780804e080bbc90011fc802408139b500029c811808fed9d0000248006081189d0001e080304c5300002408011a503cf188060085638004a093b0c700002c818cc5263c003c080254f0340e481860805411013a3881b08fb50800820800139763164825808054f70217ec800c0807cdb000b4c809c0224ac001e080021d0209b88030111558007408002e7008e6080b20806c5501767c803808188a70002d48018080013308001eb04735500f6229f3000ac08008e10e71f8800e0813ba90028cc80540800d2101a2cc80280459b4000c,
  0x8007130210cc814608000c164db48805202ecd40120081479d00041480420800fbb004080801a08001150800277020c7500180547ac001c08006f102b37480660800cbb003678801e080004305c964806e08000e5d8dd008018080013d00b41084d2038fc4001a0801871000c38809c08059f50004c0804608071d10098648068080300d035824801803863c00300800125018b8c803c080ba5f00026c803444fb2c0044084f5e500010480a8028804004c01bc54004e122688002a080269b01808480380a2ba13000014805a0a2350001e0800779013574802208000650800095039f9100a4b680d800c40800d2b00f420803608005b3d3ed448020080341b031484800c04a30c008808046c7021a2c8090081165f0000fc8110082e3ff00019481c0080094f1ae0a4820a08b9e550000488306080061788d10c800c917184001e08000fb080039705c7d900360850953000354801a08205090002f8801e080165500346c801e080004f08e3008082080819b0039e4801e,
  0x8011690019f08012ba07c400540800c9517ef04803431a7fc00080c2674001c0805b3d001a7c8044080118d00416c801808044bf0007c48006ab787000220800f3100b5448044080026b0620d48076dcf8d8000e02a764003a036d08003e036674013c081d7bf000174802c0489c4000c083c3b50000948046080db3100019880145628b00046af53cc003c2160b4001a08007cd1e1b08804062adc8017059fe78009608067030034ac80ee602bb0007a025dcc0052080064d035c58803c388620001855c230013a0829e9f0002ec801608073c9000e708042030d2c004a086457700018880d2045104001808068d701300c8010c68f940038024cd4000408057a90003e4806e13c7300060080597500145080220862de90001ec803809e75610000148022020cb8000608000fb0ee3a4812068d0cc004aa813780352,
  0x6edb4004410c27400340b102400240803841004e8481a608034190010f080284c0ec000805f8ac00022080085d006d2c800e2ba1e0003c0800bdd01d48880540801d3504c9c080340804a1d00f9788014322c70006402fda8011608322b500019c80940fe1b40002080020908002570088f1001003a59000980a154000d2080009708001fd0334dd0028080392f0021fc811019c894009608009492d17008076080279500209480180801e4d003fb4801a0800e5d40a8d0803c294668009a06bf3401dc04020402e8080380b0050cc80c4020634002a0819697000ae0802608057e5001c848034b79bdc000208000fb62fca8800602e3c4007c02cd3c0032080161b005980800408d5f3d0000188042096cc1f00000c8006080c7ff000d98803008003370053b880320653fc000c091a485000014803608441410000e082fe51dd9406d814523c0006080075701a238805c,
  0x800cbb3c972c806e080002b08001a50eba010012089e0c002e08002f901a280803c0802531000c78801e0c47f40012080018d1688b8802408000650532e080180800fa7038c108014097fa80028080035900a8a88014080004f4883308034086758300013880860b0c44000439ad4c0026134e58004e94416402980805df100243c80a8080010703440480f208001cf018de8858c025770000c080063d2fb66880360803ec905ba4c805c081068b0002e480720802735004e108054c43ef8000c6284f0003a0800b8d0267cc8032082282f000548800a4c2894003608a12210000a8801412d4b00058ad53e0000e751a5400c408022db01728c80082a00d400100800a610c2d54809208007550854f88004a5396000260cc0b9b000004802a4b7900012a080441700f894829608095cf004e80820231398c02720806811000a88803a13b6e4000608005d10ea2288006112974003c,
  0x6b678003c0244600070146a00002cd7f3f800102c12e8004a080472900efbc8040080063d1635fc800285eaf00010080010709cbd0800c080049d080075100631900440225b00022080c64f001fec80f60223800104037168051408007c900429081400800de56ac430811a07e05c001608284b7000090803608000d301241480140858b8b000034807201f89800104796580020080290300e308801ca3dfa00072027aa4003208062e9002248801603f4ec002c2357b400283b7bf400182f2eb400f24597700058080009508002ab12f1810114a4b21800c8080232f00af48802a080e6ad0006a480160800265016db8803208010213f11cc800a08003a100b97080620801ee3003034802808001df139aac8054080028d684744801a0800a210dd860801e0804b6500060486fc0808dd3000b9c80229d0458005c0b79b0000a08030bf022c74803c03099c0024,
  0x8016691af8a0800c5054d80082080e0b7001464800c08ac39d00005480f20807eb900063880dc256e9001520801085003b5c80b4080023301306480de86b1d8001008111df000348802a08df6ff000054804819ba14013408021fb023e3c823802547c00da402f080040036798000663099c007a624e1800123163e400fc06c9bc009a0800d0f00fe5880a40800f17002ae081000419a0008c3627f803240a0a80002203d94400240231b400480801c73001914804e20be780036026244001ad26f08002408065ff003860801c0990da1000018805a080ef6b0019d4803c174e94002ad929a80008019ef80010080610f016c98801a08009a9007a9c802e08001eb08002dd0307c9020c08007b52a221083fa087f50b00015c800c03702c004208003c70120c0802011b280004c02cf58003208087bb004234809c0800a9f001c7c817a,
  0xbde38041e0801c8d0046ec831a08004814ab978801208085db0062d480701a86a401160801afb00147880cc0800d850024708046083b74d0002c4802c2bea6400227e1f380014068bc0001008000df15c420800c08001d31c31588012157b0c0050080258d01a03c805a080b6630002908036034f5400a0080274d00479480060ac7b8001e08022030010bc8002080016f016418800a118b54000c07dff400780800cb30018e4805aad28a80012023fdc00c01279d4003c0804bd90006e480420272880164080103d0014e081c008002e700576082cc131588024a082028100081c804e08d58800300cc1c800325220740034080817d001ca4801201c458000208001bb08002c50082f50076059088008c955240001c30c048006e387cac0036081131d005240802a08072d70104a480d617b5c000240800ae7004428801e08f058d000054800e,
  0xc92ad8002001f9e8004608033cb004d4c82b274f6b800680a7d6802583eab380136197214000c0802f4500102c80268ef978000619daec002e08007ed032190803e08051df001ba4801006f63c00020800ae710b0d08004345c4800ba080007f6aa5a48050393b2c0090080042d004ce4802e08004fda74018800809bd0800a60800b2d1731fc804e080560b020220800c110988010e09faca100000c82d60800293138e4084da080055d004dc4801a02f16800220a3ff3f00000c80e611a448002401d000002408001d30a7c98801c1ab680006e08005db01e1ac80100bc634001e08487250000a88038d2899800060801f85014ec480180fc5a4001003375c000202ed18000c56cc2000240a809800481c4cc800ee080103f06a20c80e0100045d004b948076080006d031800800608009fd3a3d94801a0804d6b000340803c,
  0x8001c10556e080186d9ef00044859948000c261710003608024dd062b7c8064339d14002a0803acd0018d880082f37b8004605fafc00c802ac9400521fafb8003c1836c000500800dcd087aa08004082187b000138801e0802e970061148038081cf990019dc80a897ba4c001e0801f39000ca08054046bf8006c080468b0031608012080ca7f0002a480340800059080015d08e4050086040d98016c08019ed0bbb9080aa080e92d0003c48082306138030e080064901bb8480045213c40024081202b00021c802c1a0854001812c914001ec6f8c800720800a7b9e84a4819608003b30bb7b88264080017b23271080200803ec903559080060805cdd000aac802e02443800080aebf8000608012b919f4cc8006082ab51000ac080a80800241006bf0801208001c100a56480282d2ea4001e0800dab00ce40806c080048134aef882c00801b4713ee788042080c0470036dc80d6,
  0x802c0905a6988046ad9f7c003808646af000134811e080019903bf10804a89689c00220802905004de8801804dcb8005c0830fdf0003d080403b3b500014081a6d70006888042080015b080030100e93d004208001fd22e98080480800305037f90800a05fbd4003801cf7c00220800bf51db428804208024a1000d448006be29d800060a2f6c002c080028308003b90259b500220891e8b0000308042080031301cc5c8036085159900030080064b99e4003019cc5c0074081a5970005cc80220ad118005015e828001092a0780060080170f0010f8803c0475b0000e6a1f0c009acc9ae000060800f25007b3c800e05dde8003a08000e3037e24815c0806e93002c34805c0824fdd0001cc801608007131f4ad880380dcd0800dc0a4dc00336080020900f3fc85760500e80014083c53b000040800610a764001c08004550377f480202d649c00120ab1b8001c,
  0x8013eb001d7880526e2b8400120800a9f01cbf0805402f4d800600c08b8001834a2c8006e0800347005a34801007b65400062522d0000808002932d250080068b8a0c00a20c35f00070080069d0ac0508002052ec400240f4894003a041d3002cc0202b80064353b50060e48a50400607a57240066085268000a0947b0500000c80060801421001ff8802c0800905001c30802872edc00008080065b0027b0805e24ef7c00300802d8900f4bc80129a78b000120801871053844801408000b308001071a6885008e70ba98001204692c0032080045d050200808e08001330177b4802607953800182c8d48005208002a1006f0c80ea0ea5d0000c08001f77c486880200800755009778803c01e9e0006615cc2c002402290c008e36d83001be022ab4031808052eb00303480040807a9b00042c840a,
  0x849cd90001d4807a030ac0004608015112f2614803e1064a8008a0871cdb00017c811205f580009c0651a80072080022300d5e481220977e000ee0805a8500e03481380800815974bbc802c080131900e41c809a2b7ce800b424a0200204504e5801e008002d7006e88804201a10c00804feadc001208005db978650804e6492c400100800fd3018294802c01da2c002a3933e8000c08017950016f0800a08080d7000e34803019b6e4005c12c824001e30e6d80060064dc8003c84041000420813ec008a0817ee10009c88064084d0a700009081fa49481c002a0803f7d03a958800a080052705033480720ad190001a081210f00454c8066565c3000a6364eb403380800061080006b056f8d004e065018003411e0b0002a084f2730000fc821203eab8007808630d7000088808212e85c004a0802b13000770803c,
  0x8004eb00ed3c80060965e800ae74c4cc004408000254ec53c8016080552700916880da0b494c0160080022d01173c841008051f70007ac803a08000710785a0801422b578000c06af6000ca080183500168c801e1ac670006e080121f017284803a082f1f1000180800602aeac00020803413000d7080700800a3d0212d08044cff9b802c4136a8000160800db702358c809e0812037002c48800c1bc10000460801bd9000ec4809e081b7bb000998803408000670d8f90801e08004d507902c800e0bb11800040801d3f001c5080183dbcc000ce08012df02162c800466887400480a5b5d700000c80367679a000361ff9bc018c08158b10010d481880981e5900001480e804e36c02004a848c01f00801b6b001b6c8008ab619c007e080052f0053f0804e08037a901bc2c801c0804327004344801e0800017080006d64dac1000869b470001e0b4944005a081948f0007c08046,
  0x800503007b0c8608314cec007e080563f0002f880368637a4003a07450800083175180012080033b006a3c80461196e80036026004007ebba82000aa88ecdc000c4247e4017a037040004814c030003cc5dc5800526edd74004e08184f90014288012080023300aaac809c0820bc0018234654003e083c9c10003708106025794008a987330028808006110cdec080320807d3b00b5b4807e0800fad003e60806008008ad02b660801601dbec006e080346d000aa8801c08002410a24e080783248d004280800517009be0809aa32e04001808007550036fc803e080006d08001392e8641001e08001af00a88c80420800bfb020300801823f3f000426c66dc00040f90e4001208006170029a080200845d6f0000e0803c3c69b8003a080c61300861c801a080064917bb4080400224400002047164000604ebb00016,
  0x24fe00048083a3250002b080063a6f3c002806101400200808dcb000ab4800a08002a5970c208012024354008633307000a008bc9a5000030801208024dd071bec80080461ec019208022bd0007a880b808006a11273388122081aaf7001eec80220809e2300dce0802c152518002e080085f529a94802008723d700008c80120ec9d800168cdf840002028358008e047cf400cc0b7fb4011a1a03100032d83a9c02440d0ee4014008005bf70f88c821a14385000662a8eec008408306cd000324801e080002f0800199c8d001000c086df49000108801ed0a874000e0806fe301ac5080d608002a51e7584801a08015c506bdd0800c0800089080020b056e2901020801c8100cc7c8006b6f7280006080070901cf84802aaa71a8004c0770d0016e31512c00080c0994002a080952d0117d08094080011b49b28880560814db30004f480347c581c00f0,
  0x1dce80003008001b113aa608066dbf954006e0803611001b88805a7b133c001008064670039b48048080033501af7c80fc0803e8701bf3c80144695dc004e5a6b080004080b82d001c5080ce08013d929534c87d80ad4db900000c803ec82be800281ab69800845602b00002080007f08001671d3efd00600a193d9000014804802b3e4000608003054d88b080100835aa10001b0801e080f485004a7c801a256fc0007008039950082208038149f30001e08032cf005ca480060800e9502d30880180805701000458800c0f28a000040801afb009b58806ed42454001c0800c9d0045cc8002d313c00010166b60000ebff9d400120821ee1000760804c032ce8010a03a9cc0166080ac8b000af880740d4680003c023468001e0518fc006a08010790a9068805a222a440006080011b04021881440801b3100093080aa0354c4042a0800c91183a088014,
  0x80103d08dd80801e08170bf00018c8008083652f0003d4800a04a2e00002cf76f400121220780046080013700c594800808072e300df9480c0100015b0a4f2481b626e310016008002692b40d08012300864003c0802a8b00987c80380801525136e94813c080006d1fc7dc8012080019902e2d880f003979800660231cc00ea1498980014102fa000640800ae54f79b8805008e4a4f000068803a08040bd01212c803e260eb800540804e3700c1a08042082ce4900021480e408016af00a724814821438c0050090901300001480a8af71f40018153b240078082a1990000a4806c0800a21022b8c810208005b303c18882460800f2907501c80040ac644002603f6b8000c0800595007ae080400801f910a45208108080d1d5000270806c080483d0041288014080b80f00695080be09c8c400a201e1b0005a080503f0036e4801401f594005806309c006608000ef080061f01d059003c,
  0x393840030083d44500003c804a080371b004b20800408000c502d5888014024f50001808004b108005510043c1003c08000f11d4a78801e72a58c01c808003f501540481320292280046086051b000234808c6b269c004c5ce284001e0c53a0001e08075e50024cc803e0822ed700015880840800ed1151720801c080377500577880080809aeb0002f8801c0800bb905f6a081da0f177c02a6774a20010805bf50015e0800185011f54801c08001b7080052f018ffd0002080010f461b4880242287100034100048b047208808c0800017137a50801608021b30040a4832408003fd054f548024b6b92c000e080157f262d1880040af290000c59bf98001808004c70669d88086a0572400240ae9c4003c18a10c0006092091d0000108024184e08001e0c41bc00d6021ae0010208000b30a998c85c608010f321a250808403de68004208c113b00004480160432d8000c,
  0x30288037808000f1052e1883a40dc34001f208003d745b1a48004080109d002c7c8038080031d010f7c80400822d4100108c800e155b2800180c4118003aa6a2d40012080199911ac00807a080193301c19c801e080412100aaf0803614740c000407e36c00b60fe15000043f20880012071cc4006005064c004a0800083024c1080f0b86d5004980800d691e7e2080c42dcb88001a080023308002770454fd0094082379b0002dc8002083514d0000c8808e6eb9bc006e0821d55000980802e2b4a3c001a763ff0005e0800515046b84800e175238001c08002a1952c208054356d4800a408017230024d08004a05048008c2054f00012d6027c002808002b300b8ec817acf74b802cc096a3001b49c2fe800020fd36400100eb02c003608004bd019e48824008005db0d8dc88140081c6a3000a8880160800b1121d734800c,
  0x80179f1a485080040af008000608cf3a700006c803098775c0060125e5c002c08009a303c52c800a080034702c55080604d7210001e03255c001e458cb80002080692901000480160848cd90002888096035fc4006208041ab007eb8807004e078000c1d3f40001a08011ab00a424801c9b6184001a0812e23001420816e080215b0050148232c72ba001c20802b55001b9c8044075b0c000a080006508000a3053ac1007a5a4f7c006a09115801a428a49002f408002cf020658802408004ffa98a8080084a0930000c08002b303cb18806c08002dd04018080100390600060080023325c920802c026018003c09ee7000062243a4002a3672b0004e08003b303eddc8082d559d0003c081e049000348809e080d7ad004a5c8016088590003e14537c000604c868005e080774b0002048038080321d0062a480180351d4000a,
  0x800833034da080081351d0004252cb0400100826fb300012c80c81913ec00400803a5b048744805608001611231d082140800b9b147f18802a041e8c04dc089320300001c80225667780066080b40b0076a48032446ea8010274c044002415a00c001017886c001408021af03b1ac8010894e64002a080010107230080060807f8d009e4c805c080144502a6ac80ca6293e800060800f5901faac802409c5dc000e08046f900260880180da4280012085da8b000104803608000b3080033d054f2900b208005cb04946483da0802b33019ee080d80800a85465a70801c0803e0900ee68800c08189bf000a20810a08001bb0a2c74808e020d30002a7b9b0400c60800eb9006a50806e4bf50c003c06344c0132080115f0dc3d880b8080046930d998804e080003d08000e3041b2d0032082f1c10000c8803ad4a384004208039bb03a470803c080468b0062b880740809f05000190803c0801d530012988054,
  0x8064c100dcd080840802849062048816c08003d1005c70849a08026d501321c8012045bc800040801f4b0037b080260810da500266c8058080021d02d924803201c930000a080041b035e44801e04ae2000860801ab100361c819008004d50c0f54800e6bebe80046139a0400600802e2d008424800e080017f6efef08006218764004c1d6c94001208004cf01b318807a901384003c08001070386e480040d3f140042080085100b1308014080078b003278810808055e7000ba880a00806f2f004ea880120801b8300a1c480c608056ad008ef880320804229000514811a080599f02d290819008002657001d082a8080005908000970746010034080009504e468805608042cb01e0dc805a08006df056a6880460421bc008442549c0002080044f18c320810014b0e00048b271f000240803059000fd88054082e60f0001208032080090505029c80840800a21001f0c809a041e80012c08019b1003ee8802c08125d70020508058,
  0x344d00050abdbd0004808044bd0255a0818a08004c700d704830c080031302a66c800e081c2250005a880300d5b38002208028bb001f8c80380601e400be08078e500052880ae0e8a7c00180805347000bdc800e08008410058a08016080188f0097ec8036adb75800020801583029aa4811a080012518e5d080100809b1d0001b080aa080944f0002d48088080220f014ed48036080026b0181e0c01e45b034005c282ea4003c0803e57005e9c80e408003d70099f4805208004a30f340881f808000fb01603880320209ec001e080314503a498803c080b65f000b8080582e5d50004408035a10198e8801801c8f8001005b51802c00bf5e802e008025cf023118800e0800373004cac809c0456640004080016141397c80122b01b800bc08025970017c0801205d13c0004080bb69000864804e0820c77000ac8800c02682000480803263001fb0802402d7f8009808023830010588024,
  0x1f5640028080e68d0036fc8032093f9bd000010807808000491f64c080160ce93400360800c316c370882960806781001a5482ac5395cc007c87f9b4000e04a11000480800f5b147400804c080026b2a1bd8802608523b700013c805208001cdb6eab8800c18a6e001320804df900b0ac81c40800133085214801e08004fd0508e8803c08050350097408004080033721e3b880800800fa301d2788010025488002a08008530d148480126f6060001e08007c300a734800e050dc80094080a129002760806603b25c004e0810f370036d8804e035f7c006813740402745155a400cc021c8400680800b150b512c80227fc48801321a150400a408004930047848006080e363000880802a080028d04fa2480340834d090001bc8092098aa0009c297608034608034d301aa848050186df4000c0800a8114f33c8010080f42b000ec480628ecf4000880270f00030,
  0x46c818002c1086e0007008006a3097a4081620780fc0036080163d0a3d1080200a4fb00030719390004602db3400f2352f00008281863402060fe41000a608040910009e48032080036d0800581005841003c0800e9b01a4388292044f7c02300801349001f64800a080073703dad080080801549015d6080640800b7b1c57c88054080049d06783080144b7708003c01a0300018381be00154080103d007db880c8b2a7f800220802bf3063fe4803008000b50170ac801808017f3001c8c808a08025b1033fc0800c59548800140636800078080017f080022d010e1101de08014bd04530c805c0801e130021ec813208050830017988072080268308bd2c80903e736400ae124478001008117ad000fd880541094d002a608015650068c48188081dfd700037c80100e90c4004a0801ca507c180800a09bdd5900000c807422975c00409624b4004e08cbec70000788002,
  0x8001a300d414825608eea800140254f0006c02e1a80058028c680050081f8a3000f5880548b1c2000520273cc0006080011937d610807265fdfc003014f1fc00c6601da002460800095082c1480ce074d6800960481dc003c49c1d400e808003137ea2fc80bc08032a705497481140f8a64002802b4dc002408246f7000a8c803e2e6f7001982a2f600040080632f0008a0808a0800059031a94803e08039fb01d990805808045bb00eee080300800d55792c00803208052730003d4803608000b3050dd08076080134f0310a480c0cbc8440006456f78008a2905ec00144f46b4002a08255f500084882dc01e290001c7f15980084081066d00027080060802cb7004cd4802a035430004e306ffc001408013d9001cdc801e03d010009a529bfc001e513ae000260242fc00d00804339004554807e,
  0x80fa3f004668805008c3007000068800408303a3000090806608028670067d4801408003970abcd48028dd7cb400480c0c54003846dcbc0028154f2c009c0875ed7000024807e3cfd9802b4080020b03310081cc08024af10de0880780d6b4800380b70fa9000008801616a6ac0062097228008e08015f7042a2c802a2150b8000861cd08006608046df0053cc801c13923c00c23916d001e60817bbd00042482f20811a3d000120804e1fed140006abb6580020080036d006a188036cf07540004d0dfdc001a08023590c97108012176974000a1a30e80020082ae110000b8806024a92800b2c30b64003208000bf080014b2954b1028204298c00ca080dcbd000108801e0841f3f0001d480600800bdd03f66c802045ce3c003a71f088005008001e7007bc8806410000171879e0816407ac7800b20800dff001c44806e0800301050d08802a,
  0x8055b10025bc80121032a80024080a223001bf0870816dac001aa08025bd087fb480982ddf6c00249a35f40016c8b158001408011e7039da0802a06da6c006a029718002c08000611215a0804808140dd000430801e08018d90037c4801e08016a9001028800608004e127400c80041c77cc0012080035900d320805c08001cd08001cf015b99001208003ad080056500b92500100835e550006b4803c131acc00246b5494017c30107c0036080017b08002f506044100400800223025a4080240a1448005c28a3c002345202c801980854c49000058833608266d1000fec803a0800d3f00feb88002089c8c0042080085d012d40807008967d9000060801208000a7080028d0704f5003079c8e40024020a9c01824b041000c0069f70008208019ab0bdb7c803029412c001208002bdc07c38807813ab3800065c77bc00180a22a0d00000c800e080247d000bc0800a0800295047a84802a,
  0x1ba13802d680fa34000c0801fe1001de48046080c6970002b88044080351d0150e08054080862f00eff8800a080952100032480240801ecb14ad5c805a08005510061f8803208006cd098a44803a08003350084f08078080078d01c0e08006080121d195dbc80302095bc000c01d64c004208007bb02f9b880cc079bc0001e08003290487a4803208ca2e300002080040801bc50362e88042053814006c08639cb00006c803220634800283bd8880024080009514c4c0802a01fbe40054081e76f00084c8422080024b28dd8080120802d4d001874810c0d9ac401a082ea1c0256bcc148001a082634b0006d480480804c2d0008d4801c2b533c0074080094f0140e4808804caf4008006113c002ebfdeb8005a5d8de4004e030d08001a08005a7014b3c80400327540012080003b080018d09ff61002008034ff00bb60802a9133940018248464006608003f500f550800a,
  0xb6b1dc04200a06c4500000c80324d9320002e0800c910041dc800e080016f080026b0292b9002ea5495c0014080181d001694805a1968b0001c033408002c0803afd0126e0802a08003d708b56480180800aab00ecd4809608077f90156b08046086b0f900006c80420b0ee0007208000a70bca3cc0140b7ff4900000480062ed338005e10289400060bcb800042080115f007e54803e0800a4904b68080b408004ff0790588024107150001e080c14900013485a4037bfc008a3d5b58002a080279d0094a48056180a48000a08028db002ebc80029d9ea0005a02dd34000c080292307415c843808001a30775b4801cb9715c002a0800d87023748800c08000e53f4d40801808003d1049950801477231800344d1480000ca976b800663a9bcc00e608004690dab70804608012b90028a4801e0c9ca8004a04aeb40018065f7400fcb674e4014a,
  0xafca8000c08561950000e08034618588005a02b1dc00120373e0009803d910000a0800cb332811c801e03f9600038080044308dd10800a5d19d40108080727700066c80a8080477d002b7480620fed58002a03a3dc000615d618001808026ef005c7880580801a4d0038b880f0190a280008080006b08007cf028139004c3bc55000a408012b90013e882fa05e09c0190080102b003624815203bcb00048a54e20004802813000120808095006f2c80303f658c001821d33c00580800dd5503bec806608000c71ff92080086a7ed000660592c400e808165f700054c8044080580301451c804208063eb018c88807c080203303d0b0801e071e8c001247cf7000080800097055900806408017f30d0c388222080206510b264808a0800b7b0666608042152eec000e28dbc0004603e8740014080951700061c804e080011b08001f300ea110076,
  0xa02ffc006217ee4000360801835005bac80300800ac1418154803a17a4800008083bfdb0000b0807865758000601ee840000608647bf00010480309fd1bc00660805cbf005ac88082080098938f5a4806e08026c9005348805801d388003206b23c00a0080352d05f5a4859c990b8c017a06aca8003a0800373021714800c08009f5003d5c806edb94c0001e089b5c100001c802a08050ef009a70803c0802b1300ace8801c082824f000180805a024e04002403b64c001a08022670cc370805e08056b1011ff480380801807001264806a080028311175080ae2c1354009e08004090039c88016050f04000804626400300803b530214948064180000b6be98c801299eeb0001a065704005e84a140008c5ce508006a1ab23c0024080031d06156c87440229d400020800fef07ee80801c0ad0e8009808036e306fc088012d8cee4001e,
  0x800a9301fa1c805c080427d041e6c80040800e9b0162b4802a08001616e1d3880180803bd70023b8805a36609c0054c307740036080855d0045908012210f0c001ec2763000621434d400ca08005cb0b065883000800107080028d01ab6903fe0834dcb00024481843f2d24002a080048b018ba0800c02ebd8001a32696c003c0d0e0400220800101090fa880380afdf80024c839e000580ec610001e27fc0c00080802e01000884800c0800dfd0cb6a48046080045d54a500804e080062b0083f4800c08004a303b9f4802a19f3c800320759d400d20804b4300ca1080300a477000340ad9b8005a080047f01a6ac82ca033ba000062e2474001abad6a00096080033b0188bc81e40802fd10008c4802408090430001a484320804459015f00809e0668bc0012099020001608003d1005a6c8006080254f004ab8801408020e300fd408022084fb67000114803c,
  0x8031990031c881d609a84c001c0800a670030fc805cd1a6a4008e084a7250000c08008082ff4d0000b0804808022db0030a0801006c480002c055b3800be21068400320805437012dd8809a1a3ff400fcd6ba14000e0807b1d000b00801e03a34c005a0a0a30002845714000860adfe401140800bcb664d14832408008330030f48022080059302100080240721380078080042700d2a88018080021d58387880922333fc00160800e2f005c588020d30958035a09580ef000014803408003a9029a6c80800801aad01d07480521000017080008b173a4900d4148ea0006c094fa800167aaa5c001a080004f080006b0304a9002808051c10007f8800c35e50000140802b3f00405880060cb72ef000004802208010b10fe2388024081503d002c4080487ffe900048b5e7e0005608008db001c9c8010065c94002408001070770c48020051a94001c08043eb00de6c800c,
  0x87579d00002c815401a3ac0020080b48b00be3c8040022d04002c0c8dc400420806c830002788046b7e0f4005003716c002e1000011080003ba466410068084d300226cab7a40164082e0150001048214081e1af0003b4809c087804700005480c01056e4008c0800d3d007c9c8046084bf85000078800e081a940012080c0bb00018880120823f5d00035c80161003f8002002e8080072061f64006008010f11530dc80467177c80150080771d0059888098151d180178080016100b8c880f603918c01c8080013701539c809008067030025d4803801dccc004e0801aab004550800408037a9000a0880028b64bc0006080035f046ca88018081ab4b000548806a08003d70759cc80140800685007954803032a8240052d08e28000e04dfb4000608012cd00488084ae0a3a24100000c802c978b5400280587f4010e50b02000425611a40072,
  0xa5eefc00589946a401fa0fd510027a08290ad00018c811a4f0f380030080015d0a5d6880501c3438000c0838c4b00005080f00800ab58a18d0801c09a0b2d000018802035013800400278e800680801d3f1521c880880800edb0af9f880245aab900054080049d041bf8809c3e841000260802cad0040ac820e09338b500001880540829123000c00800e487874004e080009d08003f101d0d9000408007db5c7540805008001bb9e75e08006033f2c000c080050b00c44c8028083bf9500042c8024080178d00dfa4809c080011b1fa81480080b71b4001c10b3b400840808a5f002f7c80fc0804c01003d148158c4253c03d01767b402220809d310002d0806e0804e370003d480341d904c00800808351000cbc80700800cf1005db4802014fda4002e0def30000e64f4d4000633f6f800940801ec100bac0801402b268006a305b140024080c5ef0004ec80f8,
  0x45040c001e08012af05294084800801bd9035240806c0801b83003c288034089e800038d0dbf0021c03b22800840815aeb000d7080fc02d9b8003c1200a0002e080432500bed4800c080101f03d284802605bde000281c37100018080065b0136208044080025f0216888028080b1730018d8800c0b1ed000200928e5700001081ccafea680024acf1700002081a9510000a480100800dc9012ce4821610524004f40803a270011a880a0080079f001f6880020c1064000a08013af0bef80806c86aa38001208100790008dc801e080006d02f1d8800e028954001006dc14000c08007ed00594c80aa080275f0434e08030807bc00054255368005a0c539c00e8094379d00000c800e535cd800221aaf9c0060080003508003550f9a4500069a36c8003841edf8003404aa30003c08035bd02f5c8801a06cfdc000a0800445012210803e,
  0x3c3c8001e02125c023e08000c70a8540808a080011900db24800e08001d35616d080760813fb70004a4801e08020c502f538805008000fb38eb38801008023030079c8801e2619cc000e08018350039b0804e080002f08001851b772d0070080050990d86c80fc0c8c0400500800d2d0654348064080d9250011048008055de4001208006df180c40803c58cb68006c08136b100053080340808ecf001ba8806e0805a7700080c800c08fe19d00004483ea080015100c2c080c608014cb02189c8016baf2280024080023908b7408014080178d01d5d880660801777000ca4803008000e90c128c81f2084eb2d000158801008474b5000108815c0800869041790809e08013d5006644803609cf9800040b50800072080013345f5dc8042080f5b7000b28805a0804963004b0c8006c0bda8002c4800002b4a166c01806997000580803f5f02b7a0801e14c904010e62680800262e8f44005e0806f85006840800c0805da3001b788056,
  0x8db15d000054800e0800f430ed3f8800408000e3019770800208122b3001afc802e080bc8f00a9b080d2360894012008000ad0800449030c0d00020c6bd8005a0801e7100107c8064792174013808754c300002481201322ac002c041d640508080122b089a0c804434e07c00662f4560001602073c00065fa9d800440276e0002202dbdc006e0801b7f01ac8080780a8370000c238528003c041300000443f248000208006f106154480ca0808edb004b6080f602f70c003808040b10003bc822c08035dd0006cc805c080481d007c0c8016080534500c1c8802c08008ad592b508028a48f200068044450000a08b23c003c08036b9026724803e027db80004080224b0018c0801a04efc4004c1f5144005c08032f9000464816e3ac2a000220802f41001d64807e0400e002fa021da4000c08001cd023d548008080050b1c582c80c6,
  0xd91f8015a08002811e6fcc80120a2810001e3a5eac005022411c000c2d7c4c00120803c6b0008f880422c21ec0076108f1804f80818f550001f8802c1042a00040080beb7007f2080080809167008c5080520800241007fd48032080017b019ce881fc0926d000b68d7bdc00e4097e6400fa08006ad9950e8800c080004708002930664b1005617417c000a28a070002408017cb002ce88008396fb80058080010d05638880087822e800be08041bd02d8dc8020217b7c003c08004e10078dc80b208008270166e0803e08003e501ea3c83100805cbf02d33c81d607fa980090188428009a08008410038c480ba58c590002413309800080a9318006608350e70002548012080087133c1e880700867a210000a880360844aef0000e4813825740c008095116400404db56c00320829971000058803c07c21001140800a6f2109b8806a,
  0x8000590608c4813a02bce800ee0a587c700000c85de0502f000ee14b704000c06f4bc001e08fa60f0000608008086ddb30001f08006081f34b000a0c802408360110003ec80040801ca31323e4805a0800167012a80800e08002810291c4804c021e7c000c03555c000e09cd5800120800119426844800c0802cef005e04801208071ef0021c8808a322a440096376978004608bfec0066080130708b9e0802a08148c3001fd48026088bf5d000100801008059890004e08002080be5b0055dc80040391a40062c82d3000d245d87400d22feca800e20a95cc02580a0b87f00000c81f46477dc022808060370059ec809a092aaa1000018807808000a70198d88194080083f03247080040800683011ce880080800377005ca8801809e52800240802c930008c080280800bc304c1d080b408019c706d6c88032080099b0208b4814e08e0680086bdaf7c0004080059301341c80b6,
  0x800a9301b5c080404dc64000d808003fb0047708542044cfc00d60806e330011a0820a08005cf026dcc805026c3fc00667e87a00012051f7c000a08005952c0da8800208006cd002dc4800a28fa10000c02fce8002408009e310ac7080180b5200001a1206ec00660800b3f0fcb0080520800241030f3c803008032a70023f4808a0804739028de880720808ed3000b4c80a80edb640008080061f012b24800c102064007e087430300013081aa02323c001e08002f908003fd0130010234d41c9804bc080043f01b3a0801c11713800061404b400686281240036080002b08000b5437ea1002e08029c3002d6c80025e5c4000580801db3001710805416e1c800800804a5d0039088022080091d06504c8024080e983005dfc80840afca4008a40e0c0008008013df00494080de213eb4000a0801a03001770800e06878c00280bd00c007e352cf80096,
  0x80075701050480be10b3f0000801b4a000601b8620003c080a680054080017508c800825002e0e000deac12d400ce08007c9096b48809608003350178dc802e08000f1312d808006080024100daac80860800f6700c9e8801c52cb9000300676b000900919d61000030803808001b103d5408030080044507442080480806d2b000b9080940817e8b000378801a080b6ed00025c8004080059f00cb1c802c611504002405e7b40082080475d01f218842834af780336036104001c046ee40042080023302aed0802a082caef000474800c64b894001a0834b00018080064d015100802e08005992588dc800e0dfd48000a080d8400060802669030be8802a051d740050040d6c001cbc3cc400067d74b0000e0800fa70ecb84800a08013ed027f0080b608006c51fd77c8012a8e57001a801caa0002008577630000e0801c0804df90054a88074,
  0x8009c70b043c80143d3c040076080aaab0005d0807409fa8f9000008801c08006a30108308042925164003808002a50065bc8022080055104b67880cc1aeb6000025261cc025c08014cb00b09482e4081b27d0004b48022081562500022880300800bf50d5a98809e0232b4006a02152800120801e3d0014048020080142f00211480240800df300a3348078080280d04c4b4805808001b105ffc480a20804be903fb888014089023500005080b23e127c00680801c8b000bbc801604f8f0001ac2a164001e8a1060007808c230004610dfc4017a0802e6f000930809208017f300203c80040291b400e6b6063801b03081580070081f3630001f880ba0803857015bdc80fe9435380024080079db9330080101ac82000902ce8c000a40803f4101ee78813e01e1f4017e02f700003c4e5a18005a0800175069b34807408000e3080027701309500700800de503bb148050,
  0xa7e4c035a0804679028a9080460804fcf00207c810e0801d8905d7f88002a84b2c001c19548c00240800233527154803e0bd21800ca0c021c001a0800269012b80825c0919e5d000018804e606bac007a088a9b90000588154080d40f0012f0801a1f388c00160a7850001e0801459056d9c8014080383500562c80960801e490285a0804e02c1ec0010080094d02b26c80122c55c0001a08000a31280b480523850680078080043fbf0928805c08000fb03a4c083be68d68400184a5c5c00ce080247d06c0e8800c10862000120833d3900008c802201d47800420800ef94c6e548078080151f000a8c80e60805563008638807808020ab00377882dc9bd490001c08000c5080013707d4d9001204659c00480800b11051aa48012263e8000180800be90088b0805cbb88d80006080844f0051048004080095f0d59fc80324d6ce0004e048bcc00b488b16c01fc,
  0x747cb8003c080050b00ad6080e2068a0c0132080009d08002dd046b19003e08021f5000944802408012d101022c802e38401800380800301007738829e02333400bc0801981009e24800c07df1400540c1e667000004816c080872f00366c8024080b15b0001d4803c053e5c0038083ed4700008c8066081fbaf0003e0804c0470e8002c08005bf02e430816e0803f6500ee54811e05a1f801d602034400060920e0001c0800fad28e19880540800443003d8080a808149e100195080960802a6b003f0c800e09c1d4d00000880be19f20c00260801ae300116081900c0f0000bc0807121002008800c654530004c0804789016908800e144b44019c08897401941544cc005e0802ba5000ae0808402308800b002fc38001c08002e3088500802c0800cbb0c1748800c081186d00107081003a2a500020080a2af006a10801e080089f002aec80280806d610020f480ec83573c0024,
  0x80161900426c80a825065c001805afe400aa080026b08002e30081a100280801d230bc97080260801ab1000fbc800648ae280010080007f0800595030e29000e44786c001e0808587000a408018020b90002a080013d014bb480b40800d3d001f6480d8584a44019208001eb417680824c081be99001e2880480819067001238801c0863a8b0001e0801e0806d9900684c80cc08fb791000054805608000e5017020800a0cb3f4001e18000070800047a5a051002612d274000a2e86900024080f1b700145880b424aec000fe076094007e09a0a8004c08008e901bd5080080802983000b60804c46b0d80024111fc0006c0801613296118804208000c51c8eac803c0608dc0152080a5c1001f58814a08008a50de34c81a206c930004e092c0402340800557018c84813408018d70528dc801c0800829007b54805608320470001a0802408358e1000398803a080430701322480420800115037620804e429b340056,
  0x83b03f00006c801a080224f064420802e0807f190004ec81341baa5c008808a024004e08084f70001b08044080008b0b5b08800408000a708004ff04bde1001408018f5029678801008004490058988014080157f00a19080be3d4c94000c12bf94000208011d700fd18804c24edc00234bce428013e1045d4001a08066010005d8802a093b84005aaa2ee0003008050450069408082080a4ad00375c801a08113cf0005a8809c08c06370000508028280c80002a08003598f3a6c8008427084001c02cebc002a0e5fb0001e0e97b40020022ae4004e0805c290276c8807206a864003640dc78002409320fb0000208054080259f0f0688800c080006708002bd04c9a1003408007c303b1a880a808000e503bad88366080056500369c812202c588004e0812e05003c4c80cc080015d00a57c81a208096a10001e08080080010d1f9ea0800a02589c007a080085d0c555880040e7b70004e,
  0x80061f64c508802a0800d210fbf6c8034080119b000e04801a08000e500fde8803a0fde5400540808dd3013194808c3cfd6c000c0f48a400e208014cb00124880e008002a10a53f880f408015c506f84080960800a31001944803e18fda8000c0b348000fa08032b304e1448026081466b001f40800c7a8af8002a02cabc0090025354002208006539a25d0800608002d7211584805c65b0940348c51aac000a080007f08000e302b549002a0cbc4c006208076b5014e1080e4069e08030608029d70b1c5c804609417000129b4d44002a0c6e28001206f5f400267ed77800ac0800dd30c9270829c084c8a300042880104a8ab8000858b238000a0421d4000633472800060f6bc400421c7118000e09c5be300001c80c408024b504608c801e04a448000872948800e20802531001f1480300a9629f00000c81ac0802abb03ed64801c,
  0x75132c02060a2c6802140849b670001e0824e080385f00885480cc08001bb5447a4800408045f7003744800c08007cf10e834800c085bb9b00024c8044080059f199bdc80e4aa80e400522f79c0006607ea8c0032080170f01ccd080160805f33004044804e09bfb800481f192800120802cad00669c804208001b1080044301aaf1001a1800011bbccfc801c0be4ac00560807027006d4880180a84d8001255a88400360800af100b398811403d810071e5ff8a4002a080000d396d80800808000e503a0f08084080958f003b08801c080399b04ce9080bc0fe3f800280503e800443eff2000041e6f780026080001d080046309fca5005a08123bf0005c8803404b9f0002002fb10003c080187f17d038802e3cabcc004808000613986c4805608005290063a0802831b6f0002a7b573c0246080a3490005708336080251300668480260800a63118048807e08027e30010c4802a,
  0xc1a00006c081715f000758800a0805fe3005ab48096080003d06de488002142214003001facc0036c1ad2800100800611795f18800e06c4fc00280800eb70359ac8018058344008c20d754003408008bd106bfc8008d9ea6c004208003730052e88006080029504b1f48028058df400aa18995800a2080340f0861d48060b609fc0016b980980018080c457001878806e1ed694003a281a480042729294036208001eb01282083d80800623002a7082340803299019dd880640801543004d408012084c8f500003c801e084336d0001e0800c1daa98004e6f840c003e56e97000160806e0300bd6c800e0baaa800ea08004494c867c802a2e99c0001808548db0000b0808e03654c000c06b37c002a080009d33b028800608008330233ac804e08000470b7ba0803c4351c80014080ce210082c08054029d68010617b32c009c,
  0x808b930001a4801e08013eb08ecb08050176830005208002ab00aca48012080120d11c088803cc643500018075a2000303d2180004e080021d09f09c80140b70d40012080fc370013b8801808000c7080038b043589000c081a3cb000170800a08027b3000c24809e449f00000a0800dbd00342c8006d741200078081e9170003f0823046f03005a00800f25125d5080a61e7434003805adfc003a080015b1af6a0801a080102501670c8004080159710d73c801a7489d00058080010f02a90080120576fc002044c7d40012080099b00e6c8801221224c00221d72d000240b9718002a080107b05ce2c8018080018d08001d303243d00420800af1183e40802a08027d1000b1c81463980200006080046369271c80cc0ac504000c0800b9900169480401268c4003608014e71094e8814a0808b090007a4800e50bee805b62edf04012c03eba400080800a61112aa4805a,
  0x801835002a30800c192528003c14382000140800bfb3462b8804c049260001ad91b04001e0801ab900d310801808000c101318080220d0c2c008cc3c9ac00520836c6700048080380a95b0006c080d74d002228802e04b8c401820817053000d4880ea3bce840402033e00019e6439b401bc0800c7300e2848010135abc00361877400014030c58000a02331c003c08004e14366bc8018082aba5000c3c8008425554000a02a468001808002f50138d8802402bd4000727acebc003c0800e4b00c744803808000e90489f48064055e2400180801f0d01770c801808001cd02cf34803e22d170000408016b50368b8800608c0b3f00003c803034677c000c080019105e6148002da99c0007ecf68d402ac029ddc04a2098b0801a60800c3100871480b2c67158003caf8180000e2e6fdc001c,
  0x6e3080012a16fa4006cc77374000a293628005ac609e400440803f590005ec802a08003d10f453880fa71e38c0140099c1ef00001482820803a790076a08006082206700073484aaab5b00001220e57c002208003ad08004e100acc9003208015cd2b0b14801e0233d8004c08353930005a0800808040b1005d10807c080159b012468800608000c501c0ec804208119a5000138801424d720002810dfd000b00800d1f02dd70802205ba1c003c08021f10016d480184df3f4002c2a378400240829f230001b4807c0800aab007f2c802608010910019a080040802527012ac8805408006fd0033f0803c080033b009648802a08002cf052224806c02b95c003c07311c016e08004a348958882c602e4fc002e03b5b001bc1af058004a082de050008148054066aac0048080202d085ed4807208011390019b8802a08b93400d60811827001c0881f803d5a80084,
  0xb761802600809c4900480882e60803173002c3484100807853003a048078ac291c001c080336700074480b4156b34001e057b70002c05ac6800220800b11024e048006034ea8006c080c197000150801a080016f02624c802802657400022c8508001c08018df003e70800c3e90b80054089970003206158c0022080844f006198803c0857700020041d70004e40f16c0066049f48003408016bd002ac080380691100022082dd0d00014480aa080018508c5b8808a08001fd0189d480ae426e38013655a66402343b193c01c26084300518080028d007cc0801c0815133001e78806c080031d005e50800e0514840042194bd00016083febf00021c802a7f7430000608047fb00f624800c048f6c000208351550006f88012026bc400341a6dfc000808baee900006480161aaba000c608005d1012804800e,
  0x802113005c6c823465b3ac045c0800199080079d00b3ed017a08023290706908048080033d301100805408469db0001588094033ab0003c1e0408002656889400160821d330000c080300bcca0000201befc00160409b0004e080835100d2fc800c08009ad0022448006279ed0008a0800e2700540c800e08c470500004080782f8f9000100802813017eb0809808065ad024b8080c0080025f007a00801c04954801100800c77042e0880583aa598023a08005db0026ac802a080068300def0831e0800d3d021354806818000291c83dc80220806faf000de08054080428500148880140800be10cc950806c082277b000668800c080015d20e4e0807e0800b1b025d5c812c0800265040b34809c1faee400220800971008af0803c7d1858001e524c04001e08001c90275a0802c078c980016073cec001a08068170003988054085406700020080601f66c000468dadc4004e044f580018,
  0x80094f05b56880de0804fb70327d480700800fbb3509648018080133702a05480740284e401e4080108700312c803807e074000402663400200631b40004080749b000b94803c0801ec102ed1c800e081bc73000a48800c0801639066e9080280806d3f001fe08090080019900a2c0800e0800c41002c84803c08057a90320cc80240843d8100004c81200800a67970ccc80d0080042d0303cc81ce41ed8802be08007cd39bb8c81b6021600012c0684a800b00ec918000a08002bd009684808c08011fb01e78480960800269058630801608013ff002184802602a8d8001603dd4c009e0803d2d0038308036222a1c001608f287f0000488014080280700067080122c3534000608006cd003c20802a0800b6f00e54c801edc505000340801a3f02f8088030080e43b00016880200801ff304a068806627589c00880800e21002db480082bc0fc000c27b3fc0054037d8c001208b4d2d000058808a,
  0x801eef00a3d481d003b4ec0004080a2af0019bc8048080018508002d700bd2500e6037c30008408c218002e0804c1500039c802c080bd95000344802eb6b758004208c2a40212136610001c08747770000a880300800ae50614b880548555d000301ac0d0002011e85001b4081280b000e888122217384005238000037e4540818e35c5dc01bc24826c006c0800593184a4480100809c65000bc4807e098928900001880626e9af4002a01ce20002e0800c950411548104679bd40034019fa40050179aec001c0801ad500981c806e08002dd72dc60809a08080e700f90c804a433fb8003607e5bc006a0894a81000048821c08077b30058e08236110554040c3d7b74001e080031d0100e08048100002f935a9080120faadc003e0800a57002e708010080026b064ef08014960b980010213ca8000801f6e8001e01ed4c0012,
  0x269af402b608225bb000b28835c0800b6f027e008100080002f080006d04e0010008080d597000d1080c0676c30001008004276c0b10802a080279500095480420516480014083d8f70003b0801808004cf0134e0803a08011591e6c8480500865aeb000064801e08004c100a87080049dd088004e0805c6f008514801e08018c704e2d0800c08014bd00c0188036082214500045c807a0800581ab902880e812466801ca0803541005dac800401a30400260d22c0021c7445380172080092b003d74816408011d10333348040d35da4002021c7f4000408087b3011c1c80b4082584000c080edc50004ec80b40cf33c004e112d70000e080033700efb48028286aac00060812b8100022880420c1be4008608020c5017f08807e69a2a400360474e002d006ff8000280804a87000630803c080800300c948802408065110011108014080004f08000e50a1d69005a024bb4007802a1040178,
  0x6bdb5803fc0800269014340816e082ec4b00009c803008b1e030000848024080047f00348c80207ec19c00044bfedc001a68d1c0003002bba000520802ac50320dc806e0317e0002a01ecf400340f8f94009208002a10ce9008016096804900000c805a9ad220005608686d50001fc805a0813951004040801808045af00c5b082046af738014e0803b21046a7c823c1b8aa401c6080629b001cf8803803dc5803d207c124003a0800e570036608018d219b0003829f2c000120802b6f01772c800419b1d400080800a5706331c8022052140002603f1b400120c62f000160800d790557dc803027656400a208003b336a800805a02f52c000208e3e80010080259f002aa8801808002cf2119c880240808be10040b0800e0e926c00c60459c800520807de900162c802608000bf01e178803a09c324003608008e90a2f48828a,
  0x171e0c001e08bf100004039498001e0abb4c022e027930022408004cf002eb8803608e7d91000074800608144130007d0804608128d50033cc8008089c50b00005c80400844e1f00027c806c01c32c0072114a38003208111e50001ac801c487b54006c08004fd27978c8012080033b00642080500805a29001100805a09d7bc020a1e7eb800fa0d596c000c08968bf00006c80200801a7b005c748010077b8c00b60665e000ca901a0400aa080c895001318805a0802a6500077c84660800281064cf880d208007371192d4801808002b305a5c48090036da400020804f8500050080480801eef00c5508034080037108006bb008119008607a54c000a5d91c800141954c0004603e2a400180801c2b006744806e080f463001df880424f9684009c01c09402881571b40124080005905f2d480360a4dd8002c0aa29000104eb370003c,
  0x8070f9012e5c8004083cb2d00051c801e080249b085ce0803e08069c100025c8022080150501dee0802a080ed370003fc80540804e530002dc804408025190007fc812a08058a3001c98802a080026b00b934808c0b4124008e08a6c0001254fcb405f031b65c00ee055aa0006851c3b00006080045501947480461e85980044043e50003c81fc28004c08030bf005760803008028f700300080020b7f94006425415400120803d85003d50802a6a7b5c003003ad3400202e04fc0006061490001e02c20400f00800b118e0e7c80127239b000180800b2d7505e08046142a4c002a080041b080068300684100aa0822e79000094801008001f3247e6c804a0281a8001c0800ac101728080120801c8b1ac4e480660eba10019208003c700c534804208f778034a0830c310003748024048c9400820805b4901c2a880b008001911d910880280416280056,
  0x1012c8002c0d0c6000acb8dce8001a08023f302489c80d610c518023a1b78b402a6087c0b700004881d408002c500f7808080080074f01538080480810001000410801e3c79cc001c6f771c000c2603f400a40805c2f0003dc803008009f5004354802a14c6f800240800f17654e60801c040788001e0800551080089f003abd0068dab924003008943990000dc805405fc140112268110006001b87000260559b40196080082101963880d403557000540222f800c40808df7001c20809e8fa574007c08001d300fe348002035758002e080c5a7002d3c8030080069d1462748290096e22300001c823e02b3b000ce096cc400120800e170a62b08030080223907733080a00503700002080006162ec94804607fce0000c1e06480038391778004608044fb000a8c801202077800c8c641f8003408017a50c18908026,
  0x9dfcb70000148012080388f009778800608009c7001cf4801008009a37c25f4806c0800fa1103b0c8006080074f06a188805a0801b3b01305c808c3d9e1c00100c5cc400722f09e800181f83d8001a1cba340012081a43d0000e0802808515e7000030804408094a5001658801e02d8840012c10eb8002a028514009008006790b56dc80a008113650021e480bc52febc00ca0813f19001278819808023ef05a37880a8080b81900142880723083dc01fa08011a50011308234236c1801000803e81002f58803e0800cfb031da4802ed22910003209a9bc300001c800a08204110000d880aaab999401380a164af0000148046080008308000c1121b7900021aac1c001001fb54002a082f50003204d13400585456c4003208000f106054880286bea8801140800a75cfb2e08038080061f02afd08058046bc001562d26ac000855f90400420800115080024b038c810004,
  0x2519600168443a50003c408578000c05b180000401f3c8001a0801b41006d4c801607d6580080363f5801c2035624000a080022d060180803c025c38000c081c4db001650800c39df68000808015c10490d8808203f2040084081be1b00057c8018080010d03dcec801e032f100060080016f09a8f081080727800480080667301d88081b0080026931296080560803e3303fde48018080136901a2dc800a080028325173080141da568002a0802a830066a4803608208c9000a18801e0f8b3c00662687c000340814b3900013880b02ce258002a0818311002864803c5ab3ec001c08030a900162c80060802069003948804e0825c6700107480480c98f4001e0800ed1057f008006080f0a300021c805c0801ea1018f1c810e39f460000a08003e5096f5480261096400048039dd000280803d79013c20837a08021d700c58c80e2baae4803fe,
  0x3271c400120801b3b044e10800a08000c7080020911b52500260261b00012082d5c5000a248040085fadf00006c803073422c008c1d22340030081d4d100101c8004024dd4001408011a70299bc80ca472dd00236c757f401c00802a2f01ea5c826c02ef4c002e0800623854f7080ce02b4e400360bc1e8000601b0bc00a80800be914f77c801e29f1100070135e70005c080201d0057b880764246a4000e1edc9001780800c250495c080020d027c004e08011590125208070080078b100ec0803c17ae8801500bcce800c2080378d0037f48010080082900879c8042080042d0a608080300800455080057700b0a10014080af6d00086881660541140230080023316b6c482a627ea8000a2081910b0010548046042bd00018080f6df00288080380806dc3000d70803408046810027a880660803cf100c69c808c08018c104fe74801c080015b22569c801e78f3900038,
  0x64c9d400329eff80006c08111e90014c88108130be8003a08010e700231c800641cf880018080017f090a6880440805bf301dce0805408002ab01668880540800f530065f08006075f74006acc3b70033e043c9c00ea08003b901102084420800071080009d3fcc9d011669da300034127bd8001a09921400462e73b8000208002a10197b4800acde6900008084608b0000a080180b2150001c097a9bb000018802a08012370060e4803c0aa5f2300000c80560800469022600804008002d70379808018949ef000180801597000ae0804e0800c5b20d0b4800808002811a14248046080d09f0011b88038080048109dd0880ae0889591000094802408002c526b0ac805a3a97200054028f18005e143094007a04f208007c080089b005250830c09d27800500dd3a8016e0800949067aa48064080c4990024b48104032a94015a0801ff303d248819208107a1000fe48020,
  0x800b47003b70801a08750d100005c801e55808000b4120c980010080a46900cdc8805008001bb0480f88034372cf00020024af000780383c00040a78bc0000e081c003000c7c804c01e9cc002a08001d3039af8802a,
]

theorem S0 : RSFrame.seg 52999999000000 52999999998076 0x410400104110504154140155105045554411155514105144141145111045154415505105555544155145515145545515555555455155545155555555144551555555155555154155515555554555555554555555545155555455555555555515555555155155555555555515555555555555555555515555555555555555545555555555555555555555555555555555555555555555555555555555555555555555515555555555555515555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555515555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999998991808 0x0 D0 7609 = true := by decide +kernel

theorem F : RSFrame.finOK 52999999000000 53000000000000 52999999998076 0x410400104110504154140155105045554411155514105144141145111045154415505105555544155145515145545515555555455155545155555555144551555555155555154155515555554555555554555555545155555455555555555515555555155155555555555515555555555555555555515555555555555555545555555555555555555555555555555555555555555555555555555555555555555555515555555555555515555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555515555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999999 * 1000000 ≤ n → n < 53000000 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999999000000 52999998991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999999 <= b) (hhi : b < 53000000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999999 53000000 RSData.cov b hb hlo hhi
