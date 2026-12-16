-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999688
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:38:11.40054+00:00
-- url     : https://prove2.me/submissions/f0ffd1c2-cba9-441a-98a0-0eb8d16d5757

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999688. Every even n in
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
  0xf68c8001801fd180030182248003608669e300005c80580803749027e7c80600800b111fd36480de0800a310031b0808c0a55780034080285b04b330801208017410c0c9c8002080f911004738801692d42c001e03a9200014082e20d0007e880762905440020080050387a814800a07f7e80062083809900074c85fa12f44003842bdd98000c01e6a000060800977008f84805814511c0054080134908fc7c801e290580002008086d10007408004080871d00991880380808a490022e8804008004b1067d88802c08125b9003850802808008410721e0803031c2c0001808008c300f5d0802476027800120d077c00420835ff30002a08042080128f000e4c801402bbc4005208001b103fbd0801216a6ac001e080020b0df2f08008080007f0405e080460372fc005640587800280819e890001f8800608003c71ca82c80860802c59000c408028083576d000090963c,
  0x8007c30463cc801e06e94800280801df9002988800c1d1f30002620afec00287e684c022408006a30042048058317ba400960c8df0000220d94c002a10595800b20804723015c8480e0083f1b70002fc846808157c10009a480a6080da7d002cb88066682d4c003e0a5b50001c080011508002090ac969002a08003ad044d3c807e0889dad00004880149c49c00052080079f0029f4800e13c2800058096a2f3000030800608030e5014d548006083997d000048808c08006fd02392080305f024000100801597036720801a080006d08001611ee2dd001c0d47fc001e08019cf172ab8802401b09002120274dc022c080015b022104804a0807d59000920801073440000080801bf704ec70852005dbd00006045bdc00324b3340005474aaa8004e080baa1008d1c80100820cc300108c80ae08003a109528080120808cab004524802008029f300097c80340801c99038d6c800e,
  0x8004cd043cc8807408000ef9de2c0805419df68033408029c3044a30816e08453a10004ec8014036164000a0800ae525825881080802b6f00088880143ea2e000540800551007228800c08b1ab10000a08048084d1830000b0801c08018d900c468801208000470435fc801808003cb007a048050249d9c014a08016690033d0802e0800013203814800608006f1003f788062021dac0024a5c59c0042ccf388004e080486d00589c80460805f47002f7080563b192c0034080762100e7cc81f4080063d05332c809408009fd005f4c86180544bc0002dd4cf800300800e710060588028112ba800020800f430161fc80700828205000aec8074026c6c000408000c724d554808c080049d337dfc80480877ef300002c802408010fd00cddc809005b6ac003c021164005e168db0000223b054000c0805585018b9c801c9092dc00900fe67c00060814d55003570811a08000ad080018d06b22d0014,
  0x80038b2c1bcc800a08002a57de1a0801e0800371007ecc80500804d6500cbfc801825f7b4002e074478000c0800655108ae08002095d77d00001c8088080017b009c548002081d18f000478801e0800fe901a80c80600755fc005208005273757f88062084b9c01361ee4a8013a6f44840016083d6510002e88008527428007670614c003e332ae0029ac7844c003c0bb8bc008208003a91726b080740829ef300005880060800cb50015f480282ae7fc003c08002870774848050026854023a080022d634ca0828ca05af8005008e3a8002809e83800060800359715bcc80320a8758004c08c221900009080420800f3100f7bc80ae049a10009004587000b60801d5d00512c812a08049970003f080140800d4f00135880d80c30b800461e596400543f5ba4003c3680ac0002485ff800ca0806c8f006f9c8038080c86b0002ec802e,
  0x7ab8800a60808d290001d4802009cbe40004080078d006714809c032a3c00440503240040080cb9f00053480300800eb7029d24804a0802ae3000700801ed096c40060080125300238c81080801b411062648054704ee400160800a97009ba0837e01c0bc02e8196a1c00745a4e64001846c7cc0022080028d1deb48806e035ac4004231f078002e01a73c000e0879b3d0001a0806408011a700d248817408001cf00e01080180800209014c40806c0800b57001d58801208017c902718c8008715f540042080030591e7308024287b48000c04ac3000de2f35e4003c0808261001bac8042166e5800160800133080095500e99500269a82600058302df001220feb6c03b808001393e010c846e08005ab58afa080143302d800040802b6d042e108002094d4750000148076233c40002408000831f09088162083f7a9000084800e096db80012,
  0x800089a913348030080023b04f40480e6b0e79001000800ac1a5a2f080140a0de1d0000088004092ee00002869cb40012083d80d0000588018080af57004d1880100801367008a78804808023d50620e8802a080028758e414801e094886100001880060804705009bac80383d1c84006c08001df02af64808804df64005401d99402e40343f4003c80aa2403e80801a210011f4802a135dc8002474be90007807ba20002c08172e7000658805a0821803000344801c0800e9b001f8c802421bb440002080007f038ef0801cb92a28006e08033d30008a4800a08007bb1ea008800e08042610003dc802e080057710c7d0801e08016970146dc80020804735000410802a08002dd040c6c804e0800e21004d80810eab250c00d008001a50cf26480b60800fad000e38806608004c7005aec827c09b81c010e080014b022af88090084c8fd00032882800802221000b288096080079d014d2480240351cc000e,
  0x8010bb1670908046081834004e0c14580054080546d0037e080380c3af0007804fc400012080249b002c2c801e0c33e0000608074e10003748046080c1db004fc8816e10e03c003c022ac4003208002cf062c50805e068d840036080692f00ec88805c0221f0001604503c0024080346900a9a48014a77b0c01e40805a2901a79c84a6c4690001aa0801d7500efe480240803659008324803c0801ba70ab71c8022b872080020d8dda8000a08006d922941c8020080434f03d064804207eeb0006a08a2c6700002480f00a81140018843a74003c3c6354000608001b7021888803217c9d400060cf6e8001e0e2d9c005e8742c0001258adfc006009b425900000c802a0802fe7000ca8806e037eec02100e3adc040206e3a8012c08001f7080025f00b8f1002e084b38b00012c8018b321ac00cc9938340048,
  0x5c0828002a5c089c00ba080025100bfc0831008011692f1c6080140803b710510c8806a08002390d2bac8024a177a4002c83f434001608082b10009d8800208001cf0415e4803c0c9544007e080149f2637a0820e770c940080080bfad00610c802e08207e9000108803208002f508006fb0056bd003413ac7c00f2080826f000a48824c08005fb0102208036080042513c7b4801c0801e0b00fc0c807e080024b18cc0080380a03b4300001080285a2f400054b786b8003c0800a13ce80e0801e08017270084248024d4ff4c0018080035f08003b300d86d0096080403f01f8c08066080017b0227f480302d34d4003c0598d400200802ba301ef64805e280000308000616477a1401208fd9c003c156a7400261f59c8001c08079a3004c80800607ad6c001a0804fff00244080700c3ae0009c0b9cb8000c0f51900002080143b000f04825e08017f5003c708196b1dfd4003208003ad0464c080a8,
  0x872eff00002080100de2400036080092fb60d24800e030b9800483e83180054080008b080077301f481000402f9880038b7981806d808002c55d2f78832408004ffbc7e308064080d0bd0001f8801e080b5fd001494805039e9bc0010080591b0004ec800e068b30002e08005d500c4a4802a08000e330f7808006059724005618c5d8001c2ee3f0000c08000951da078800e08006a102e5dc801036bcac001203ad88001a0302fc000408147a1000bc48044080289f0782e480124df7d0001608000f102259c800c08001cd0a41e4805adbebc800308ae9b8001408000590aa5f08016080690b01088480ba080c7e100777081ce0666fc04100cf10c0078069bcc003a08167930001508042080062f0037ec8012080014b080015b08eb190006080664d00066c8086080028303edd0805808009eb1c098080300e14e000740b8fe8001201decc004e086645d0000288078,
  0x80006105122c802a0801acf070118801018c2e8002c19b82000420800097080009d017c15003a304818006e080055d37a5fc801e424750001e68a18400ae04e5c8017a076a8402707b8794006002c81c03000800bf574fac480480801d1b019ba4803a0422a00006778a4c00720800907005310802c08403250002d8801e46aef4003408046c9004b6c80cc080db170001d48006037a1000600800cfb08fd90803c01e258002c0e8c40004e080672700065c8016454248000e080150b003dac80462c577000140811989000328805e080223912b9c4810e048750001208000a708002ab102b4d003e16951000820800bc30015b48032080e4310014a8843608000490fac4480ae080009702520080862300cc008808007eb0d764c800e1b5d0800220dc9140008080a80b0003d4800a0758a000147bab38000a0233ac0044089eb6100004c801e,
  0x800b2306e4888102080774b000434823a080004308003550fa09104f8080001d0bf720801c080290300103880547eaf80001e01a0c40042098f40000c508ea8000c13e6f000020bb3e4002208001cfbb71188084080079dc6ad408012079704001e2e7e20001408051e3009788802208016070d8b0480029083b0006008003e5216d3080040a933800ae08000e9019644804808016330f97a48048075894001a08022e5001df8802e0800125039234806e08008ef77cec0801008001330286e0802c1c47e8008808001e718ec28806c0800049059820801a080028701962480060803347026660803a6920f40048073cbc003c5c22cc002a9533d0003e0829e090004cc81ae0803edb001638842c08014e301f9e082100800aa9050a0081b0080a585008460802401a5c800140814b0f000170801610000e50123cc805c08003c70800443012dad00161fa3a0004210746c005c09b9d4003c,
  0x80032b004ad8801624d73400a208004279f6048801a12bb3c00b8080c1e7001ee4804e188448008c05f390001c08005b302c0888020260ab8009408293930002d08014022b28001c027090003c0d9ea8001a01c25c00940a3ca4004e080001139ada0806801ecb00018080044f353f608018118df000a0834cf0003208003f5008f3c80ac04212c038c02e18403d608060bb0008d0802c0a14a5700000880162a3c6c0032086498003c080107b041230803a082296700015c802a08000130decd8805a0800e21008bec80de1921c800b0080298301eb48800a0800d85011514800e039398002a8c365400d8081fc990002448028080037714364c803c08001cf08002b30556a5006610b270000c094cb0d000018804208004553c8a0c80142fe324001c07638c000239517000120801f990040cc803402646c002026ea9c004e,
  0x4b3e44025002a1a400508fc7f4001e08015d7003068800c082153f0005e08064221658000628d0ac006c04d8a400545a18e4003c02cd8401a60800773014458801c8a59100024080087100f378800e73a354005808016a9012804804408116db00195480520800397080071f005551024c080481d003528800c08007e146d52081ec0a4c28002a0800f4f11ed7c800e593938005a080431f0005d4810e0808cab00498880340800047172320800c08004cdc847f880420800c830483fc80380901f400061c81580078d38f38002223b80c0008090dfc00d02d9d4400720843c0014032abc000b4129118006c08030d701cd00802a0805ae5001d0c803608008050048408010083f90b00006080f802bdb001a22c1924013a081c58500074882ca1d533c000a0801949000db08032049dec0016bb92c0000c0803413001f388008,
  0xc4fe001220c77a400cc0c8344000608198e5000208800a0801e8f004ca4803c0801a7d0021fc801246d0b800060ab114000e03ece0002a044d7c0004afc7940012527b2000c0080005308000e3038fa10014081d3dd00015884ec0800761008aa0803a26add40012094188001859098800060802ccf03555c806cb4332400fe1e297801840802dd3000690800c080016111905880300800f5b059538801e08012df3deb7c805003befc0004080010f080058f011b1500860800a8b01415880d2081b2c011802accc003c3d13ac00020865bf90000288028a436e8000e0bbf34008a13ca9800600801ce100fae8800408001eb08003f5027cf1001ad6d29401ce46e1a0037e08095810023fc804299f5200004032928006c08002e708003d700f301004e0800a63008124802a08d4371000030801a094bf40004104a0c010e08016f70e73a88062,
  0x76f5400880800277044544801408001cf00bbc4800a0803e2904d700808a08001390cf2ac81be08003b9022930848c08006530ea2a8836c01fa8000422401b4000405d39c000c0dcf14000c080481903bc4c800c08000ad08000b599462d009e06a37000460800097080012501a04d00381f2d84001e0bbb88000c35f2a0001c1b5b380060080b17f000d38803c76acd00012976d940026080018501004080040268f800060b51940018080460100054c8024774b4c0030080036d0089ac803c080040f01652480187c90a4004e08054eb0002d0804e08378cd00005480180801e2b03abfc80f208002ef0741a0802808002cf080031d024ed1000602ec5c002a080007108003290374d100d8080c02f00120083a20a29e40002080832d000398802208014b1000c0c800808000fbb3fb84802a0861b950000b0812656a8e4018008038b701dcec804608000b5235308804808006fb01e9a8809e05e9e40166,
  0x569d8001e787fac000a025c68001a347d94001610a0e8001407be20002a080b34500022c8154080069d2d177c810806b85c00ea070d40012809104b900001080360802665001bc48034083670100018c8032080277f000ab88018021b78027a080011903e1e482b4764f0c00060803f670348a080160769ec000c080bbdb000f9c803608009e302b590803608004cf0764f480020be900000a01c8b4001236574800320806e7b009a8480425155a00036034924000cb0ec54003a08001c9041f888032082841d0000ec804619df580140082bd7d00036881541827300084080146b243f1881a03bef48003608de9df00001c801c08011c5000e1c806c0eff4c0086080011b08001510ebc01003008005c9029b60800a0809f8f00077480060868e4b000180802008004eb35c14080d223bfcc000a28e768000c080002923e59080740e1d18001e,
  0x5017c80044080052f08ac50808e52523405880a3d34006e19bc08002e080102507a4fc800e037090004008006230d01d08050080356f04ed30801c0800095080017b2082a9002a08141ad00261c8008080bcab0001f480460805f95002238804eaa3ff4006e0805e5700ca708072c891bc00129e5958002a02e094002e08024cb04e588801a08266d10000a480c619997800ba73ce74005a346e70001608001b108febc80481c6bcc0014080188f005eac8070081810100252c8006169a4000140811953000208800c31e38000760800e5d0b0874814008035e7085da481ea028140026a02e9a402ea10bc5800e4d9a330000a03b0dc003e214840006c430b2800281bfac8001e4927ec000c0313140014080368b077f3c801802527c000608b9b03000020801841f1d000225a3ce400080805705000fdc8072,
  0x801849002050800a084ff270002f4803c08008db2d98f4802a081b7bd0000f08030605850002acf939c004edb04e0001e04ed5c00961ab2a8004a080015b015b8c800c0a4a5c00541ffabc0046080059f017f2880562ee9ac0042da1c68004008002330202c8802c080309102bcd0801608001e707209c805c08aebb300001c82b008092a10093e4859001e134001c32ba4c00147ab40c002405de54000408005d53c432c80205c6314000a1c8318009c0cce70001e0800c0707c7f48020040dcc00100818d310011ac803c080031300c084800c01a5a4005a087074b0000f080261a688400f0084cf8500020c80a2080009572f1a0800443b1080018080f0e3001188801a05317c00644480bc008a0801eef002c58802604eee400e8326d6c016a080a9eb000178802e0800f95002f1c800808030370074d4800a3aa3280018,
  0x8000a7c4f810807206be9400f6040d8003ae08009c700548c8034080230900f36c804a080260f01e5d8802e080d5910004d480360802b31000660800c08003cb09373880500806bef011cd8803c10000670ac670802232ef2c00266e13e00016083f45700051c805a08009070c8940807212a9140006084075d000090800e0856c330000948004080040f00c5dc805608690c70002008090105be0004608002870785f4806e08236230000888010080413b00c2288074080022d05075083ba08008f902d6148060080266f00230c8006085939b000050803408018df01a6888014080316d01f2a0800a0801f0100510c8050080a33100037c800a080097700f0a88030080026b00b298805a02dec400fc080041b006e1c831e123810015e082cfd100006480160d30f8004808008ef0064688072080028105c0ac803c0800655002f4c801a080008bd500b880062ecf34006c1617bc007c0806b890007a480b008018350242a4800c0ad71401f2,
  0x4867cc005402ad7c00e20800a7f001ce0823a0802d4901b11482f401b66c0080081421900011c802a06e8f0004c080028d05e7b880f8d20ff8005e173274005a1b967800b6060a24000a05ca480032d904bc00ea0b84800078080044308004b1003f11000a080eac70002c480320bfcd800043c0450003e0800ef9473e3c804c2cbadc002c0802ab900cd94807808047a5018794801208585fb0001f08094689ef801c40800a9301b2e0820a07f0b40294080064d012fec80d00586d4002655cb98000c080ac390093a080120803979006e14801608042730511b0808408cced5000018802c08471e3000110800a6a5444001e080004f08000ad0a01a1403c0800dd3236e68802a0fb5a4009e08075fb0051c880d8b59568014e08001fd00969c809801bc7401360806ebd00069080de098996500002480602faaec003e09887800ac08017b90019208008,
  0x8006410041808070086832f00006080b00804c01023b4080180800dc7040ed080ee0863031000024810e0803037041838817008077f3004858807802c308003a08004a3058614803e080a1750006b880848ef750017a08141b9000adc807606ba9000380801d71001a008012080083300835c800a08006470053b880480801faf00253880060800097bca69c803054fd2c005c182fcc002a086140000a141804008a081001b00016880a208000130d467c803e0842c5f00045884de0ac044015eaeb32000840a09f03000008800a080534b0002f4801a08006df248ad0801608003b3004074802a0802e2d006ed08008047180003002f42000401d4ba002d83cdd9000361da7dc001001bfe4001e518da8000239e26c0028069a7401381d0f6400260801591008f1880e408001750c5cb080120802ec300055480241cc1e40036081616900017880460c07440050,
  0x7efc2c01da042250000635d9d4005e0800c5f002628803c0774900006080214112453c800e1fb3f80046099b085000024805a140bf8004e021264001408004c7004fc4805a08011c30148708022c7ab74001e2b38f0001e2a98ac0024071b74002a0b3c58035c080011b03db208120042fe0015608020770036d480161cad78004a0c0acc00de085db2100002882340800745006f50801c0801e8f0013c880065e3fec000c0aa58c005008010210d735c801c8e44cc000c9ac46400180802c9f011934800e14db08007c0800043992400808a080db1d001914806639642000480a515000240802807087348813a07efec0088080c7670005dc803c8b68fc01162def20018601fb4c01cc08006bb4b64bc800202523800520800925902664801e080100f01426880060fb9f40072020fb80014,
  0x80dca9000fcc800c065664001e08003b32a78f0800e03d2dc006a08194f5000660803808010fd009bf080520800a5707569c80de330e1000080804d650013c08024c1eec80046080036d029a8483a2080305503ed488278081618f000b6882ec0298e00092098e94001808058ff00b2dc805408014330919f4804608015b5001008803c0885c6f0000608012063c540054080035f0043ec808009a33c004608002d702eea880080803775002198801e08061910275ec80040efba400120806ac900a2f080200800ae5010cf0801208a0b230000c4802e06b730000e0800ad90369a4802408002830079948006080063d007ea0807e409cb400340800aed0093fc80480801b7f00276c80500862a010001b480040806dc007a01cf7004540800a1f003288801e0800bdd0020f4807e0800427007ef0804e0b8b2400121b8190003e0b68c400160815bb9001ae880501cf258003006af580222,
  0x4987000340255a8005408032b3004e60805640d594005a08000ad080018d04678100f0056ea000c074672003c008007730021a080240344c80064087d00b000030800c0800cf76c766880989a35c8006c080138b00ff50804608019791ca19c803208010bb051b80803c14dc28000408000b30165008006080013d7180a4802a0808b570004e080080809c97000af08036080146b00167c807c0869f5b0000e4821c080b6ed001434815008042430015e4803004b08400124cac70007ac0157c001608016db0b127080801582300024054e3800480800347021a488070080038ba6ccf8830267777c00e40800f53005794812645fee0004e136f2400100801afb00249c80600803be102856c8014029ddc006a08004a90251e880020326bc00421b58600004080010f080023b011a7900981b11c800040802f0906ed608014080184d09d388805e0604bc00e408007ed39a29c8048,
  0x8000b501b83c831008003a100d10480120ffea0008008270130000a0808a0800a630d2874809c2d5cfc02a63aead800700803ee700e688802c08097250027d0801e025034001e08034c9033c38c0280823b49000408803c0422100018029ca000320f02ec003a08082450019c880480804801000888803c11eb00008a0e34cc00a80558e400720d6158003e080999100a804816608005c9089af08230080021d041c5080c6080017b011b848046065ce800180802b4b01546880e09c07b800fa04652400902b074c021e08000ad08002a50c73d900180b2a380034080009711ac60803008013c3003cc0806e08608a50002a480845c2d44003678ad300046080144d31f6a48038599df400b80811171000abc801808003970334d480c819b4940004057084001408e5d40058526b9c006c08128e1001524811a0e7f18009e08005a700b18c8096,
  0x80187f006b7080e4080c5ef007f0880f2080aa17005554803408003c701353c80240800a75007134806c0c38c4004808086b7003d2c820c042dac019e0280e8015608006f1015a04803408061f100e16c81e2075aa000240800eed4fd288800c06afc000ca08d89400060800a7b030de080200803ae5057e2080ee080066583c19c80f0c573e40012080006d08000ad0297010020083e9e3000140801c3112380014094dc2f000020800a0800115029c4c805c058ad4003c0800593c3b98c8004595014002608092e70101d880120801ebb03488c8028080bb27000b0480c608bce5b0000a8811a11ae0402e40800c910326a4801808151ed0003dc800ac1ee880164084b9cb000140818a08004092ec83c802602b7e000109a31400056376424001c096eac000208003f1013f48801e16dedc007608530c9000030808c0af239f0000088058080354101312880f008003fb00ba1880b40806dcd014820815e,
  0x56b35801780807603007188802c027940001e302aa4009c08c1ee5000094811e080fc37002d30816e08001070c9e6481161aa8a8000621960402c40ced6400060986f800b8283428000c080184d00c2a0805008000830c17c08022765f9c011410000530d5b1c80780332f4004e3641e800c004b04801260800c89007674803e0806641000500803608005db53888c809a08033fd002460800c163fc800020800e8f0096bc801e03ce98006c08022750135b082d40801b3b00f018801a080178d0035d4810e0801bd1133468821661d83c001c083be150001d48096101e0800300fb47800f030bbc800140813c43000dc080c612207400348fa2dc005a0f5988000803bff800040800293015a8080ba08010f107a61c803608002e30a2060804808c323b000030808015ab7000b208008dd75e1e48026080050b08007b50034a101000852aed00006080a8,
  0x4d85b803a00804cf100043881bc1a86200038080edf5001630801208001a518fd24802a286a68005407a4b00256080003d10a04c80087209d4002a080026901d50080280801ab900291080300d89f000c60834ed30001bc8006216b580030080474d028ea8801e08036530088bc808ad8dd5800d46deaa000e8080017f114330807408011270023c8806c082065900007080360c71e401326ce50000be0801597021504803803c4dc00e2080d12f005370800c5e7e98008cab5ba001500801ddb0009808054044258010c1e5dc001ee0805d190040048004084cd5300039c801808006d312969c800608009eb011220803630c62400120802479016170806e2d97cc00520671d0009641f13c0242080244d022ba080220280ec0006080017b2a5c10800270b344000a080bc23009d6880128e92fc00660b44c800b02876680090,
  0x80bc41000254844aa17c50005802a540002a28196400267ad020003403a36800140976d000460800b890013ec8014081f9f7000244807202156800a61abcec0014dae954001c168dbc00ae8abf70001e080026903b55c81040800c6d02a644805808169f1001d4c801e805d40006e09894f10000148096083c8470002a880460429b400120803a13034a288032080121d413bfc80460800377b37e5882d008003c700a6c882ac08100610007e0801401d518004c0801619003ea0800208008e12427dc80ac08001e70ccdd48062085da27000140801e1bab3400540309f4005e7e4260001a08025cf0097b48082081f8c700010880320804639000dc4802e08753cb000168800e083b04001c0d602c001a08017cb05b4608042069c14000a08000430420a880140802b9703236080826b8a34001e0805e390188a080142c5dd8003c2d800001d4,
  0x3f43c80062081d07500034c81180801fa500825c815e23b8580082080015b0aec3c82c608015cd03114881802f2f18017a52ad140040095287900002480f005fb5c005608813e5000028808a0a0bbc000a080074f03ace080180a53f000200eb510004c38bf08002a0805705006c24800c08000e30aefe4801a07bdb8000408001d3080027701e811007e01b51c004a0801915002560804c0404e800360800259080065b00f93d00ea040f980074087d7b900002080ae0809715009df4839c0830d4300076481a408001f700fa34801c627a8c0008b2f84c008208001751e5fe88006080048b00c27c8018082d8650009cc809cae689401640324c4000408007272372f480600ab7d40032134cf000161d64e4021833df04002208002bd007590800621d3bc001a080076d095450800a0800c9100171c8006080ca9d00159080aa0857095000104804881765400b4,
  0x80095f1083508018033740008e0204cc000e08f528009a533a24003c0807aed00324c801a080c72d008e78809c261830009408004cd006fa88006080085d0050f4801a08005151bbea8801828703800120803b9f00040480a808da0400580800c110054e4800c44a69c00ae0800923031440801208000f12422d480120800133080031d04a539001808002ef0b53f880381c9cd8004608000bf01faf48044080a21300121c800408014210254ac80260fc6700016195e64066008059ff0008dc8090080d5490055ec800207ed600004081191b00040880c602a9b400a808ba7fd00003c800e080110b14a0e0800408000e31cb648800208009e3057e2c801801bd0c0088080545f00137480ea08006cd02994080443bcc08000a0306b40026080c7cf003a48807808067c10002a880182d5b780028072c78001a18b12c0012080031d0297b0803c06168800240839b6300011080c4,
  0x80317f00e850800c080028306d9f8800608115270009248032080006b02fc38800403aec000180803c65004b90800208089ff00143c802a02e7f8000c08057af00052080460f702c00444a1484002e08003f12151f08084080002508003012c71f9004a48a6dc0022102b7000186230a000020c00740082d717080680091b28002e1b96fc001202b0f800021bd63c001e086469700003880221f439401143a8174008a0801993001ae880140c05b0001208009ad002c24809a08003470e97d880303c46f8002a080aea70003cc806208002ab035860800c080014b0171e8802e08645a100012c813a0818c230000f8801e0808f9900091c810c01ab8c006c03474c00180801f3903ceac810a08032cf006068803008000b3362d9880221069d40002080b4650002608004080061f0941e88086080751f0002d4819208001d300ad0884b008098f500023881180484980014,
  0xa08d00003408022e5019ed8805c449e60002a05ee8c00220367380014034420001808053b900157080de080909b0009ac801e08020a100440880100594480008080e88001608031c7001dc480024c9a080042080230b00caf48010c6e5a4006235fff0000c0801ea1040e588010901fc8002c08004c101ec2080120df5f4030a0809b2f006d3881a408000e5262aa082a644c3f4001808019a30013d4801a0809c9d000170802a2610ec00361a107000a6521d54000c08002091773e480743457e4000a08139db00399080660848d6700003c80120800829c9ff60807808001cf016650800c08011ef000d98804a080fd2b000df4801e7bfd7800242793400022050f7c0056c8041000660837d810004cc82b8259354023e080060d01342880e4080002f4944908032080f18d005d3481c208a368022804ecb8001025b3780054,
  0x86f100002c346c40012080759d0115a8800c03d870002a0411d400220e1a98000208004ff00e164800c07e76c0024080013908002a1017c6d000a1099e0001408009a300cc2880c002e4c801f608015292af7bc810a2f5b5801960b019c0050525064016817fe3c00a60ef5b0000c87cd980074084dfdd0001108018070f6000240fcda8004208001330aa9cc80be0800c5f002d4880380834d6f000578802208140db00014480188c9ab400a201eff000200836749000070807605cea4002a0803ebf05229082a0080bf6b00ac508014080127d0010e8803a03f9840014058c94006608008590106a0818a0803e33006d14849e4d1cf0006e288afc001e01c77800480800e27046d78800c081bacf000670800608235c70011e480040800a97056afc801a109528004619e4d400320358180022080871d00fe64804a,
  0x800fa7003774803042ad7c016a157df00072083d86d0002b4814e4eec70015608007090648e4801403991c004e40b4000030d4e5e00066272a640076089aa8017a0a421403b608058d5002e48804008006a3060168802408005db00cfc08048080035508003fb004831003e080a05b0004f4805808001f7838d94800e0855fed000178802401e6e0004e4b66040016436638004428a930000630dbdc001008011a744082c803c01e6cc00480802e1907f79480080802b3d0005b4801208035ef0006e8806445b6a0003808000c56a9630801895b880000c05d868002808001a30233e88048198ac80480cd891802f408008cb4ea3e080660800185080035904a005006e080df010004a8801c1548c00032d27954001e12fca00012b6907400060495b0003c12faa80006080534101d52480544f9f9c003001f64c003a,
  0xba56800764664340036080138b000f9080560802c2300088c800698d9f80024080343702189080ae0800fa30a5134804008001eb081714801a1286c000a60391d4004a0803637009320833c08029a700a588854606adfc0070080034700ecdc80081076a400a206c838004c091230000e0810d1100092c804608007bb0037f880307c8438003e02188400220803923000798805408059b3000ba080060bb7ac002a0800a8b3708c08044082d2c30003b8805e080704f0005ac800208002ab00c93880400801d1b015d988024080016100a17080e4081d5b7000108804808682f300022880680804a8f030f6880040801fe7067500802a1ab794001e0b0d9000140808fef0007888010082f51500061880ae0804717002acc80da0b444801a208020c30047f480ae0800eed519378800e44828c016009e19c0048ab558c00f2190f18004606e4b400326848d8000a,
  0x5f7dbc001a09cdca1000010802408001eb0ca08881c007ecd8047c027bf000fa08001b10800257028f15000207fa68003a0802f05011db4803c0800c1100ea24805408018b915d734800608003cb3036a8801e0804859000dd4800e081ea39000a40805a8d338c00a0072edc000e08135e5001510800c08042290007a8802801afb8003c0802c17000a50800208019c70011248034080f47f00098480720c540000380a3135f00001080ba0843aa5000104873014aa8c00120800dc7002da8801802b2a80002080fbe30004b4803c32fd64000a08006f12bbd98802ca0d18000541d8c4800520fa2cc013a0801de1041e40803604e67c006002fcbc00242493f40058080149f26e2fc80060f92d000ae080281f01365c80120802755005190800808000a3062900801e3697240004dafab40002061768005a0801c450052fc800608005cb007af8812a0363fc003e,
  0x20748c000c08005b300f27c81140802507002814812208004438bc478806631ee2c043809772400120800449008d68801c085f8000663e62140120085a3fd0000fc801a0569c0001e28adec00820800089b064008096467bec000e43fe28001e08018c7001e2c80100805cc300347480260800b1100ef50800a080028308002e701f41d00c6080442301c11080c80a3520023808004a300dcb080180800c070af2c0800601d304001e01d7d8002c08007557eda2080b20802eb700146480081ba7fc0052080029303d158800c087f9b7000030803801c300002408021f1001408801c1c0c8000384674b00034254ce8014c0545f002aa08398e700009c80381797c400824df6e8003604f8cc004a0804c21008438801008015f72dd3388006a96f8c000e8e4f00001e08002e701811c807e074d38002204fcec00060802e0d005b68802a,
  0x8008210097b08018080067f01830080182f33d00002033f94004c08025e10006cc801218a05000720800c89003fb480660804327000420802408000fb094548800808721e700005880340800029801f608050080003504f1008082a3c62c004809dfd400320802bcd07e548801c1000043667290801810001071e40208030634a400020958a0000c60819e1d0002b4801c0675fc009808001cf0246ac8184080026b1ff19487d008039bb00d084809008e61ad00001c801ca991f4001a437728000408016af0422d08002080036d1636c4804e1f4f90003a0800f2521726c8036080560b00a530809e08268cd000cc4800c0813f610007fc800408011a5008fdc8054296ebc0002066f280004080188f0c1140801e03aadc001a080016f15ab5080244e1e9800940800805005ee08032033df400220805e13000c18800208005fb002894803c025c6c000a08004d5006468808008127fd0001288046,
  0x1d7a3800260800829003d7c8016081495f0000c082b4089428000a0fb6ac0014657b54010e0803d33005d80800a080010d017b44800e08002cf032c50804622bad4006e0850fab00008881e408045310011a0814c08011a50030588268020328001e080179b003bc4802612e630007c08002ef01093880303d5888003c080005908f160801808e179f000030803c79657800380df408001c0673b0002013ebb000042eda480060bfc0e800023226c400420800239d2c380800abf229c0018080624100800480200801ad5000cec800a080002f08000b55a10c9000e08003c701f79c811a0800287080062300b3390054090f843000010815c0a1bd802d608030df00112c859a080085307d828800c03a9c0005a08f660100005c801010a784007208011274b0918801208032b700e0dc8002080db1d0003a080180800f590256d0800a080061f003d7480540801f8500087c801404ab6c008e,
  0x8017c9010690801694f41c015e097b09f00002881ba08017d5025c14807e08144410007388018081961b000198803259a404000a0800fb3003330813208042e304122c80c803682c02500800eb713d54480200991dc004e02378002fa080937300387480945a93e4002c0800cb5001a8c809a0ba6780006094d42d000024800e08216b30000b08004080003b08001c1391d59000c09a230001e0800fb5003684801e622c38005035fa3801840801aab009630807e09ca1400a4080064d00cd5481ae034b30006e08001190b31bc80d00536c400321af27000408089b00056080091d08beac80462ab9580054080224f024390800808000c708000df01be81019c0532f8001816edf8002a0800f31005e748054096292900002481f8045c6c011008000df0800851019515004809eabc0124cefc04003218000250c52f0800409e18f70000188042081386b0024fc806e20d7e80058,
  0x80008301ea8084080800199009c9080020803481016474801201da380052080023b006f848002080135d0aa120808a0800e5d00416c80240800eb1070b4c8006080385f000548804608cf4eb00006c805608005cf09650080340800a130e07a880440a8bb000220bd03c001e08053ef0153308018080015b060960802a08109330003fc80500803fad00076c85760803ee1009c80800610f7b400121326500058080162509bbe0803e080092b00238481600802ccb001614802c2dc04c01d20802e330009a88032103fb4001c0be6bc006c01edd4001e080013910402880200dea88004c08000e3080023b0787e100320be0587000004802e0804919000420805a08d03c0018081867900197480cc0eafcc000c0800259025cd4800e080274d0007f080c08692f00052a0356c00a808badc700003c806608008dd0598b080500813c1b00205080580376e000320e9c8c00340800c77007e2480620a12700030,
  0x80013d47685080a4080074f03b9d8803c8c107000120812143000284800a49e3a8001208001af013ca4c00e18fa48009a080032b033bdc803e08017d50023788052042c54001e0802867002e3880060800101080013301cb6d00cc02424c0008080015108002bd01e975001c080094f00525c800208012d10012e880ee17af24004801a2d4014c01d1d4060421a4f40006080001d15d500800608015cd01ee1c8008021244007e08018b3054d4880181c61a8015c0801537059b00800401bdf800300980280056045d04001604fec0003c42178800da0c6424003405d9e40036085440000e080368b000584801e080a3f1003f38800a080300100264c803808019fd002a4c80760801645007b18803203610400c40800097444c54801803fabc0024080229f02802c800e912908000c097cbfd00002080640800e4b456d3880fe080610f00076480dc3eb4f402b2,
  0x6eb9300048080006d08e8a08036089730900001c80220306f0000609be8c006e0d8178003a08220270000cc80200800bb900241c808208002f518c5d0801408000c50f9c8880720801d630065d4801808001b7089b3c805a08003350e2f6080280803c4f0074d080bc0a0208016c11280005f0080015b11c8a0803608002ef0542ec80105d4e84000eb1d6e800900800bcb001ef88060d456d8004201b034007c04bffc0002080010108002e303702900220802aeb000dec8072312c9000929291640022029ef8000297e884000a8db670002a796674009c19050c00180800647006fe48044083743f000104801c08018a7000c9c803608116800e608009d900531485f811ea0400b4c996cc0026026768001e080098501789480100806a4b021b94800e0338e0001e0bbf04005e080359b004f6880020c149c001e1a6548004c,
  0x8057b50185fc806c08a3a400160851193000030804e04f95c006c0237fc002a0c997800540e070000a8c96c30005a9e66f4004e0815749000d208018080229100117080921d743c00120800bc31a8d488022080895100398480060800683015e58801446a450002467d1c8004625afac005608124b50012708012464dec00106255b4001e080031d067ef0805403e778000ca92810000c0d12c800240800119080017b01a191006008319cd0001b08054707148005c3e5c100016043b3c0080080018d14baa480340802c9300474c804e080058f00c30084740800e6b044868806608fc4c048008014b7061c14800808079c9019bac8064081357d00419480060fe1a8001408052ff011240800a080095f00b574800e08013693ce030805a0800d3f1a848c802a08049550209a880540922a000061348c4003c0800b57084e84800a29ec98002c,
  0x80044300423c8392080637f00042880480800593c73be8802808001996ea078802a089574002a080062f022c808012117cfc0030884fdc00024496c80052dd8b54000608001bb0215e88026038da4003c03d2c4008208001b7008b808068081ca21001b5080487159a0007e1b470c0018358c54003004a2fc0016081a2730002888012080017f0dc11c8030104b2c0084b14dac001408000d30189c484cc01b2c4017a0b0688020a94569c000c08039a70020348080080e1310028b4807c0800ac1004044803c08033b900f2648036463260001a08043a900034c803a0eb5a8000cc9b160001a0801d35000dac803608000e90a5f40803644df440034080519700594c803608005170082808014080136d00284880a808005db003d48803c0800cc70088f080288b3ec000620828991000514802a88b808001e08001eb9a87f486240800083041c9c8198,
  0x800133080015b0b1b55013804592c025ed4f26000a2080049d0b477c80ca080112d00c3a8807291f20c01080801acf079104803e2259580004107a30000c082e8730005288014088ba23000050803c3aee1800040801871000c90800809494000460a7a58b00000c80a8b33094000e080260b0eb2c880e20803e0f03a584803e082503900035880d04d1d6801b809896590000288694080009708005270178b100365cd63c0006026e380038203848005e080003d080013312d86d00503f2ecc002eaa091000480800bcf028920808c08000670810f8801e080215b001afc80a201be980022571fec001801f5b400140800de70052fc80060372a000040800af34fd268803c08003fb5d35a0805c08002e3009aa8803a119c9400b008082fd0008248004083abcb0000fc800c0803e2300248480a815c9540014080be9f0003c480ee0800f4d04452080c20251b402405dacdc0298,
  0x818be30001a4806e0801147016fa8803c0801459007210817e0da7fc00923272300072080059f0417ec813202f2a800cc0401b001f22eec1c00040801c090089ac80060a1bf80008080543b008f38800a5364cc001e0800115038718802a0801a5100d41c802608003fd2fdf68802e080017f82a6ac80720800eb103e83880240810b890002108024080786d0006188192080d3a5006ad484bc080fa4300018c80420e9a48003e08007c90191fc80061138600024083bc6b000368807e0822b4700015480480800bc3095b348064080308500180c804e0802605000ac88030154e4800a408001eb08001f3078701006a5cf6f4012e0800a850078508012088b6fd000124805a06bbd8001eaedeac000c08009890021348018080022d08005b30078c500a60800139026778806c31fb90000c983208005a112bb400140d339c008422f48c007e08066cd0058a8801801e698005803cbb800b6,
  0x80207d025b18800c0800cc70d2600801a08d621100001481180308f4003c08001b100920480622563a0007c08004190049c88174077e80038c080b7910030288064590b200008084cfb10002308300308fb0004c0374280032d32e9c001c25bb1c00480800f7f01d19c806241d75800526e1ef400320a2100000a0800a6f97461c80440801dc500086c80c011806c0006080037308005b300732900160800f0d001e6c801208012410db3a880800804423002ee880180800a7fa9b478802e114b3402040802335004fbc80e60800089239a28808808001d308003df00f9d90140083ba8f00011880b8081b3fb00019880f008005cf266ce8806208005810173d4806a080015b1856d080a2061c74002010169c001e0436f00046613bb4003c080305b00075c803c080388f01029c830e08020b113bd28802408001f7050230808a01a8f4000408016130023c48038046e8c0060080fd7b00398c8010,
  0x8000470546c8800a08009a91cc71c805a08083650004b0816a03a5bc00100300b40042081407700028880b47731f00050080332f000d3083e208001eb0089048110478a240270080675100027480a60808b09001860805a035fac0018080205f004d348026246410001e0560fc003a050dc0000c080f60b004428802a0803413020e5c803608007cd004068802c080617900bdd080602adab0001e080062300416c8034083d9f90001a48098080cd310058248016080026b008d308024080002fc973688036080794b000b1c80120811d0d00418880a8a6aec8007205b9d4000e0836a0f0003f8802222f56c003e0247a80100032b6800f83ff1e802a0083de290002a882460a50bc000603cfe0002808000670adfd0807e08131290000fc80a40800c9500d3b480be7d9730002c080094300e8e880282c0148004e08008c30086c480320801981048b488054025cc00094,
  0x80014b1370d0814a10794c007208000c702db888054080001f07be10809eb3d2740238080001778e45480960812505001ae8800e026f8c0076080035900537081581fb640032a08824c002e9c7c50000805f200004608005c90c10ec802008b7ca900008c800c01f1840006d15a5001ae0800be90209648090080033700f1ec806c08333c50001a4801410958c0034082b9450001ec801a080179f22cbb880ba022a8400221de8c0005c682ec802b602442c0204080189d00ed6c829412c5dc004e080031d0073b0800e080b8270002ec805a69ef8000060a6db400281792bc002008f6f91000014803c080a2d70003ac8016234e400050081d3ab0009a08244090b1ab00001881100800f43007ee8804c0800a31885720804408cf2f5000088802a69a5140016039e5800800802881020fa880120840a230001c480880800b030dd1b4801a080055d003430803c,
  0x802287015c0c8008050114001808015170cb06c8016080029344f5c8802601dc74003003302c009408006a304d51481b81abcf40088080067900840c806025112404640800c2f01f03c803c4b3974007e08d652f000028801c080026b01fce080780946863000030803c0804fd9005f888050080006b0b61088040050e6800260809d2d000ab48070080010d42981c80240808c6f0013d480060808d9b0002b8801a08411b500008c801e08e4707000028803608a83f500001c809c080023b09ce3c833c08610eb00005c828e080010108007cf01109100fa038a6c003c1080b40032a593e0001c1003380014080359b05f7808012080022314232480a0789d2c000608004eb006ab08008080003522ff0080160826c810003cc80185c2464002a08069b50087f080020800d8703f04c807e0807d3f000430807c08279e500019880420806295005fac8024bea634004e0800a490570908002083984700004c802e08003b30066308090,
  0x803e3300052480761e7ef000140801c4f04db58801c08000bf080015d3c8251003c080004f080008913468901ac080982f00dbe083b847c25000200b39f00006afcf4c000a080049d12afb080380d34e000bec7e3e40038028fdc01f203781000fc08035a103ea58801c3f9960004234ffa400124d89c8004808009230098b880f6080401b05814c809e080025116c7808016092956b00003c801408003a9080048b00b91500364282c0001e1465dc00288caedc003c08003fb08b47c80620803b5f0004e880162736540012bfb21800240800a3d7b97e0808608018ad04aee480a6080267b021558802c03523004480835ee500006081c419a398002826a228004a388d3c008a080002b0834e0802808009a90087908318080621d000a20801a0805e73006f7c803008dd31b00003480040801727031b0c812c080020900de5480380804faf00469480180800c1100137c80104d2fd4000c,
  0x1c91c00582ba3ac00360800d3d1260c083e040fa00001801c030002201f9bc006084bed4003c65cf4c0006d2e9b80008081a7970002d8800605afd401627204d8001e0809d5b000c648228084250300038c827c09b0b4003c08012b90606bc8070080c1db0002f4801263c2e800080803ae500a71880102a478800184450c800140cc860002802c8b00006107d3c001805d4ec001e06a0080032039d840028080a49b00027c8006080137b002628831a04819c00d6087fd801ec28326000860800713002e1c80ba0800e270018e0804008020470008a0807a0804e790007e48012266bb800a20801c3301f66c809603b8a80184080052f008310801839bee000bc08002ab012c2880362238ec000408012c1209a84800c080086909a164800206e2e801060e762400425612880086,
  0x2af9000200800a7504cf90803002fcf0002a0800d8d001dec804e08033ad04b160807008003f515888081c208000a30aeaec802c08001f3014ca4801009621c000c3c64bc004e080048100591080b4081dd230007f881200800f4300e5f8805601dffc00180826dd90003f480042a378c002a0802b8d0c14108024080384b001d8880140801ce10f11808030392e600024080011b080022303474900040800dfd031ad0805c0800167016be8801e08108c70008d480be08032c9036f608072705d2c004225b9a800320aa21c0030080251301024c80be0801fff002ad8802a193f5c002608251830002388234386bd001180801b3700a980810e0bfbd4004806170400087080940012510d600012081f2f5000b0c8178ba17ac034e426f30005407204800860800d690924348084080013321b77c8018080289700293c8012080038b01e56080d0493a40001e75d1f40014,
  0x8e100b00001081c80803b45000460800a0c068400120801c2d057a688006353b74001808004090fcbf4806016b41400388fb18c001808004fd0181048040085acd9000084800e08008bf001a50800a19c3a400b408009efd717bc802a6cfae00062080029538e6c480240800fbb1673148040080a56100a074800c04968c0024c25c2c001408006cd00fb2c805203d2a800620800833b1ac4c8040035eec003675949801089ad4d800e4049f200230143d40036a028344002c05be7c0028080006d1bd314804862046c004a0a6660004e2ee584001606e1480024dca19000087bbe00000a080100f00defc80c2ac61180010300a0801f409cfa00004028098006e08002232bfb2c806c08005d5052f6c800a08001df15b2b0801808001e7026820803c0837d630005888050080091d0237b880d22cc764045a,
  0x2fb83c0012555c00005c3b8ee800a0629a78003064a928002008079b1000518806a080002f06e0648002026f3000120802c23000e248018068b2400f60805d79000910811a1c4a34002e08019db001740806008005db18db00804201eec40020080c8dd00032c803a0803a27010248872608023f307d15480541978ec0014dc0574000653f2a00022080018506e5bc801208176d700013880ba321c24001e97d0e8003824bd08001e08381d70001348010081c54002c0773ec00940803d370178d4801204b348000208082070009448042082600500077080600817b85000c50802e0802e1900111c80a4234674002208003b3016038802c08080e70001f08006080753b00f23c809a415b30001453af88006c0800427979870800c08010f3001408800c821260005e03bc9400ae08003fd0bb9c8827808d6dff000038835a100954011a,
  0x3596d40070080064702aaec8116080529700e330805808000e3013320828e03372c00c6080189b0831a880083ebe680006080031d02dff480726fe9080054022190000a032214002a679758000808010af002fc8802a5b2724010c08041b7000624832a08a5d51000018807a0850f8f00016c801e0804c7f00d928800408046df000420805c080371b0007a8809a310fa400120802a5f0006308006569bd4000e5d9ae8002a080cb3b000c04800686fc18003c08002b36cc370800c080003b08000c52394b9009c080f787003500800a080029300776480380ddb340054072f7c0024080228700b5648130080312109591c80f20800b1587633880040809e530005408036080667d00108c802009158c00040800c0717b6748068246c340004209d3c00120b06d0008a0807cc00aa0815bab0001d882ca522a640364080062b03852c800808208b700013480480800e9b06ac848004,
  0x802ee7079e2c802e059400000614ace400143555ac0070080dfc01289f9b8c01bc26a7e4000608002b320cf988018966f5800123d99c400643c6144001ea62840001804c05000385f6c200016080024b0149ac8024081b9fd000084800205930800040ee260001e080067f0088ec80440829c990003ec8256080089f02d4b084d60803ea10026cc8082080078b10d5808038080550d0002b0803a066d7400080801ee306db1480ee08005f38c751080a208029690a215c800e02e9300088325140000c066948005a0a577b500000c807a08011a746318080121c68f4004e080098901cfc0801c080556f000b28802014ba18001689e29c001ab60f4800660803b21001acc801c08085d300207c819208003fd0738c0803e01d75c00480800c5f018f7c815077bc1c007036390c0192080139d002b50800e080158f01ea1c800c,
  0x80179f092ba4803c7de4c4001e080044f004cb0800c08094c3003138800204c3f400161ffcc800300800841014e6880260801ec105576c80720804a7d033aa8804608000ad06294c803052dae4005a0800a5706ffd8809c08006830e9a00800e080189b0ea154805a0e545000a613f3740032080363b0006808010035fa0005a56a54c008a080026b00727880f8080a28300057880041984e000720b2c5c0038080e9030023d482f80800aab003fe4821c0815fd9002b8c802c081aa55000694800a6098b80036052d4c00aa0802d49010b2880d2a67114000a08005a7020f408002080013301051480284a8f8c004408004250c733c806a10000a30b9fd0801a081c8c5000164804e087182d000040806a080624b02406c800e08115390003d080280928800026b4a15401a208003010ae9908038af1380002408001c908001e70696b900be080226300210c84fa08005510bd328800608000a3037ba48030,
  0x80a6f1002bac8106080509300030080320803f67013f84808a0801e17005578800c05819000640816343000d38807a09cf23100001c8118080fbe900318c80180735cc0032080a745000790804815cf20006c0f3218007249c6940084036724001205744802a604e41c014e12ed90004206abe40014080481900035c8058080076d0a29248048077d6c008006772c000c0a5e24000c0c7b565000004804e0800139100fb8804808012d106f7d8811808c63eb00001880bc0833c830008208070080027708007b500774100240866cef0000d881b8080147119ab4881420800df307704c803c0804409010e3c80480800d8b0016d4806008d3787000024802c4ae03c009c081ee890004e4816206ca1800120bee4c00127c2e60001008003cb00c00081f408008bf3ef99882b24046840120080319f03904c800a4fe720000208a554002808010390e1edc803c0c8a0c0018,
  0xb0e998000c08003f11de4d0800c02e03800740800371056dd0804608003472031e480e6140ae800100803a5100049880424559ac00aa08010e70019a08238080012501e090829a051f8400560806df7008c5080646647e8035408005570073e080322db62c003a08000f10b3e98803c0804d510004b08026189fec00060801337004d6880b4086a70001e9baa9c00063f545800182ecaa80004ddad5000060803e1d040824804a2553b000840800fb50016a880303a94c800360a138c006a0afd28007808013eb07846881e60afd040152116af80096080005308000c703319d00120803d37000fc880dc1a496002e8080036d0042f080260800c41001f34810208021af0058c0812a28f6d4010e08001eb290790804208006f10023f4806e109630001808012b31d40408036b126fc001c0800bcb00263480aa471d78000a6556440014,
  0x2ec780094987510003e0d655c002408018eb03e7dc80160f8ac0002a04431c00e40800c9502342480120807f6100738080680adc9001f0080241700603080b4080288100c768804808058d502b548800e0800095080024b063a8500061c85900048039a600016080277709272480d8262bcc0156080310300a698804e080768b000b04804e080002b1406a0806e080107b002ccc812408000b5080010f02e7ad004a080003d0cc148800428f020001a71e9c4007c080181300cdbc80020800871559150805416dc68008a5fb06402a0989bc400060800a6f00eb7884800800d2b024578801c0805aa30026708012041904000c283b9c00080827e410001b480220800c91148c20800206b00c00280800abd0267cc803008066c501baec805c038fd40010bb44b4010e0800a9f07b048802a0800665012e7c8024086a2490001d4801e08001f7010920800e0550f400de088fd350000f88040,
  0x43dac0038081654300139c805e080013701324880600801459000d98802c08021e502ba6080780800a9f009250800a08004fd07fb24803c085abf3000084801208029870707408002080fb4d00028c800408177a7000d2c80420800dcd01599080f6b1f2c4001208000b50674a0831208009c701ae448024083cb8f0005648062080025100797080182fe0c00046033d5c002408092750011c480420800df3001908801a08017230051a480cc1e3f8c001e08159110000e0807e08004c100d4bc808e08035e7004ab8805006a2080048080471700a448805e08003f50171b4800608012d10125d0800e084531300037c800a3802e001880b149001f608000c5080027701a545012208e0a3b000020808a08002dd2294bc8022080181d002838801ed04afc0080078cc40066080008b16310080d8033e5002ee22f63c003a2e0b00001808021590008d0800c91fb78001285d664001a08000b30800175015be1013c08f03370000188008,
  0x804739031678800c770360001c08000a708001fd099d69001e0800a9930834c800c0aef8400320802629003a10801c22e8b8003c08000610468c0801808cce270000308018564720001a080dd23001ec4806a08004433b698880440804807045ad08016080205f000b0480aa080a4cb000190809a01e57c01aa0dd65802f61000059bbd9e483e8302304003208004a9018598800a01e9cc0048080015d048774800808257a70006d48024080d549000c5c800a2b7cb8008c08010f300610080582adb3000264265e400340805b2b00ac5c810e08001bb6f7c8080020326240054093584d00002c801008000a308000b30162b500bc114434003c0803ebd02d41c829451f6ac00600801a2105c3ec80660800c5b0018108012081b6e90008548040c6f6e4008a69ecb8002c100001f0e1800c03caf49d8000a08005cb0170648078de288c003208010a540b2e0801009ba00020008000ef080600826e,
  0x1e4174013008005a7020d2481d6080137b0352d880e808fab2b000018804208367550001a480120324c0002a02277c00080812bc004601be1000a2907644004e0801faf004d7082cc1726e80154daf13000a4080143308823880de080241700d804800a080715100f0788030cf115800360800257007bb4803e527f30004208006a30047cc8016080096b010f2080240809faf0099d880982c8d78007208063c5000a2482866c99180012080892d0027fc80200805363002d64805a036e2000360875c8500005c801c08079f300069c803e080028dd9dd80807e0800043080006b3b7b450046023a780002080428300746c809403b22c001408002650aa9248082334320006c0803b4502a858820a60389400e408094090040bc80e01b2464002809721fb00000c81040a1dd400c614b79801982a0908018c366b00016c08017770582d8801408089ff00ce008084,
  0xac4c40006001f6800116080065b13b55c81a408019810016dc80060801459001a00803001f760003a0814a01000b7c806601d8e0001a080132701f78c80461678e001b2083c4c30004f4829e080089f10fb00802a0526bc004275bef8012e03dce4006c81194c00820803fad000870802a080016f0103d48008080e2bb007ae4801208069650033c8809a5a3204002a4ce720007408002090133a8801c0801c7302f340803e0943e15000014802a08000e308fe708138080c17b000b808358080040935c37080680800133040000804208000ad035c148076120db0002a99b8bc003c338cf400022101c0007077c520006e080060d5550ac824c107a8c01f21413380066080078b033cf4801c08003b90049d4801808006859a6374801203c210002a08013eb3ad154804a0805077000328800c08009ad08b6f08058080042d1345808060080011907af40804e080051103d9ec80b0,
  0x8010250019ac80421d9cc8000a080d069002b5c802a080006b05e5c08020080023b010300805e080141b0059dc80920813561002360801e0528f400244ae4bc003608026ef003af0802e02817c001e0825caf000168809608000d308002e709b94d00a2080189d0a8d088026d43bf400fc0a246c001c863364001e0dbab000020801acf014f0c80520802b4f0ce5c880540a76a000060880e090000e4801808073570020dc800c08001a524140480c20802fe7024cf88240081365b00296880ee0807c8b00e274801e2075d000b00814b7b0004d0809a081104d00039c802a08004cd048648801e425d240008080089f2ecb948006093cba100001080361ea364000c0877940078027a2402acc9e714039605b9a80006080244303bfb4800a076e780072113544000c08010c102e5e4800608000ef2712308044085ec7300005880340801d87000d20801896e4f0007208025d908ce148006,
  0x2ba9404200809d010002c4801408059b100302c8010085646d0001a4800c089b173000024803e180b200006020684000a6b6e80006e08007db0085ac801c08143d70017c4802a08008a50078788014080112704bd70801608066b50208448006080003b110dd88042080083f026e2c80080824143000364805a88861000b408120e9000158801e3544dc005a1564e80012080794b00544c8012029b9000462d678c000e622c180024080034700ed20803c4b4d380046252d2c00480a8c3c0126da1c0000320207dc0030080501b0003a4884608032f9037e1080c60a843c001e081e8b3000a488010080238f002d1880382119e8003408075a70147908056598c3c00040807fc90001ec801e08078950033008006066cb4002a08260b90005a0800c02a258001e0802b99003f9c803e08002dd0639b0805e4b19d400200269440046081685b000528800e,
  0x8050530048fc80565084d8001806b7980048080183508db08804008004fd0670c8800608007f7038bbc802002719c00667667f0040e022864000c08045490004fc80540829e8b00005c8016c4759800322394ac0082080047f02fb20801261fd0400240803ec3001014801a299500003c08944690000c88016080069d1bd7ac80060800259304c50811a0800d850014dc8194080125f000f94837e2517b800040801e010bc310800c08004692928a8802c574e80000c38ca98003408125c9003900801a080509f001124802aced088002a0a78cc003404773c0062097178000601bd9c0022d151e80024080079f2a9ba0800c08019db1076888078159438003619a4e4006cba40a4000608000b3080016f015139000605efa4007e0800853033900802c28edd8009408017d519a580803808640d900011080d60741cc04bc08001bb0929ac8018,
  0xcc96c0026080f863002588801208020e30072ec801e12d6a8002a0800bfb001454800a080010f017b5080500819de10004708042083b2ed0003bc80040800b030501b480d8044274001808718b500006c804408012370682f480540800b9313a234800a10000a7015ba08194080d08100063881f6080489703f174853015522400460c0720000e08041f901fe748060080462700b26c80240831ee5000224802203c7c80060080099b2c6148801240376400020800b51001d30801e596e6c00f408258770003248018096ee150000248026038db0005e21965400aa0810fb50000e0800408586ed000048802a080046900d1c4805c07ea1c017e080a79500567081e6080c011001eb480a208006530cd80080bc080034701a60880a2090e8e9000044802e0de9a803ba0aa5abb00000c80a2080cac3001ad0815008dbd0006201c8bc000611ccc0000602a224003601e598001c0801349045ff0807e,
  0x810993000330801a08006f10ad7f4804008ed1c00063c8490001a08033fd029dc4802808001fd024cfc808a442c680072110d0c0002021410005e255b4c012c0800c5f00f6b48002233458000c080071300b9608064166968002a04d9dc01ac0db85c0058059a2400fe08036590005c081f80807c0700025084b4165678003e04ff7c009a0910f8001a4fe59c0012080085d009760802e080286700a3a4803e08007790248d880760801b2f00a7dc800c080031341355c8080080083356e724800c0803e1d02e61c8070080644900aaf4802a192a68001e0801d41001f44804206691800683e4e480036080063d167adc802e080564d026ee0808618c4cc01f60800dbd6b398884fe094eb40024240aec007440cb44006c3ed1c4004808017d50b1cc4803a08192b30002a0807e178ca40080713884000c9d8bb40064,
  0x34ebc8003a08002bd1b7fec81380800565c058a481fe0800259007668803802db380010062a1800ae462da4005021777401320801807008dc8801c085f51300003080126b1f84002c0bdcdc0024080113903325c801617154000740325e800640807439002e50807e080bb910002dc800e0a0f893000008812c080122901fba080420806c970004b48046084a60b00015080e608001d308002230533e500042f919c002a03f408002c080a1c30013d0809a01f6a400900800107080037701509d002008009f50320548022081415b001b188014c7df50001e3b291c00360889b80096080268f0068e480d2259cb8002e088e9c00840860ceb00021c804e08018a7004ab8801a080130729d5fc80a80c4889500000482e20808563001450840e022aa4003408038650204548048099da9700000c803e0b6840001c4843f8006e081f34b0000f4800a0aa328000c080032b0048008018,
  0x8d15df00004882f408001cf080041b0110d100da04cf4c00460abcf0001a59965c001e0808d910003408024086df800721532bc0028080b5ed001404803869dc64001e2c8378003408019ab01995080560804a390084ac800a08003a90800955004111003c0b5fc800020802363007db4800c031ec4003a08009a30055c8809e0803c6b000f4480b440ee2401720800ed1016aa080a408190d30002c8800c08006cd015800804cbbf69800a8081de150001c8817613a92400283b1abc002a080007f01db98800e7cc3f4005e080a373002b5081e80861a890000a0805208123410003b482b40800269007fc4801e0803eb9003a28803603922c000c2adf3c000a0f4b00002a0805b0100402c80121698d80026080be930011cc80a00800a21003294801808008bf007b3c801a080016149e60883d60827e9900099c820002a0dc001c08008ad01a70c802a4c5d200008030890000c,
  0x800d8101360080126c4b040018080095902dd7c806a0809257003c48802a080013715147c80a208090730060c0804208027d10393cc80561ef3d000782d32600088080195120ab7080627ba83402a420955c0092267fa0000a09162c000e080321500481080d6a5893400783223a403a41c2f8c02d40800af302799c801e03a788001e05f63400088d77840048277474004c0807e7900f384801847a8f400ba6c84f0000e37207400600801bbf03daa4800a080912700c4e0800e08005c949e05c80180d47d40016080db250008e880a4080006d0676a0804204c34c0016080393d00ac50802a0800a3d0473ac8024080079d2dbd9c80f0080094d01188c80202a1694004e089113300002880040800923a74ff080ce0800b0320d44c80fa080003d0dea8080f27efa2400a619e7b000363971f40390184344009008009f505226c81e6,
  0x804ded000370802a081e2870006ec806a071a7800600802c930006788186080017f07922482c010c54c001e56ea800010080035504fc208008080f4250063d080163a3944001882ba44002c08498a300041c80846ff22400400f7614001e63c94800cc44ed4000140e9d28001608010852008d4801a080021d0800595007329001c0dde80003c4c0f08001a04598c006401e09c00420800a2104d9b8802a0800b991146fc804808001e7063714801808021b30944648018adf10c0006104c88001e05241c001e08026dd015b408002082a34d000064809a0800dc746a62880447a3b00038e3060540062035a2001b015b0c0010208c48e90000148022084ff4b000108801e0806dc300bdfc801e080bae3006f008060080253100ec40802a080ba6100039c801e080016f07551081b60803c6502fb5c803e082100d0003288060914468004c0220500038,
  0x80001f080007117a049002608564310001948036080146b003dd08042080038b0485848028095c1c00201d8ea402d40802a4f06ce3480b008168ef0008d4810208057770170f080f008004091146b0800a08000a32ff5d480780a6b9c0056023a20000408000a711f028802408007090035108006080007f021b4c801e0807633000258805c0fc0100058083744b0001e0831e0826a3d00033c810e2371f8000e01da94000a4a6748002a049d4c000808004b11fb78480fc081150100301c8046080079f2df27081200806c7d0119d081ec08371f30000a88068081110b001ad8800a0837fc900027c801e0801d2100118880064c63d40014080281b000944806c081b81700012480121196080012088d8c005a0d495000901b5e10002e100007f129834803e08adea500002880721508a4005808006d30244ec808008077e100b75c80ac080098f338bec8074d9bd1c013235f6c0016e321464005a,
  0xa368b0001008007730145b08056080059907b7648046162858009ed9ad440268080134f036aa4805623e10002c808155f30001b0808007df500004083c493000378802494ce60001408003f100d408809010cb980028080019108002090277c9009c08046d3010770802008f4b0004808003ad00728080248ed398006c0800f952c22a0800c021f98005a08040bd001e8c80e41f1d5c000603ae40003c161588001c3ee290007a0805411015094806008026c90061e4804608000610800097055b91003e366bfc000a082ae210000c080a8cec070006c08446bd0000d883ce0898aa700005c80e808041770006e482401f40dc019408003550109ac800a0801a93019c508026080e1ef002ee480583af4940012788a300002080258d003a0c80720f8e88009a080166d000a44800608263e10001c8808c01ba9000400c07500002081545d000b54807c09c93db00000c8006,
  0x80000d08002b3c684010020181e40004c0320580014327b000016080332504fb3c8120080214900167480a4080018d17e61c800c0875faf00004c80060800a67001e28800c06c8b000165a816c015e080c7bd007f7880420817035002e048046084f89500007880540803901009f9080240616980054828d80037e080eb6f006534802c01ef9401de2ac15001b622debc0036078a38003e6ed4840024080eedf00017c801e0800449058fe880301f16a8000415ae30002008007bb00e9f0806c0312880064545190001a0e5c2400400800cf17c92e4805608000b5043ff0800c041168001608052c900b304823c220bd4007e02c768006c0def2000040c7908007e323814003c1bee74000e0adc3800d008031d5050d4880480f0558005a274074023c97c34c000a355e48008a025524001a,
  0x87a08d000064801e080032b202880803008f28c70000208022088ecd5000024803208011a101929880f0082c3d100053882280801fbb14b3488222080612d00319c8078080055701a11c80040428ac0018080e791001f7480066ce1f0002c0ecd9800160803d19000b7c80300800af3005bd4802008001cd057ea480820800925007ff8802a0271bc0026a6b4b801ae0805d9500b70c832c03d2ec006c477c8c01da0919ad900003880369074a40004089f64001e088848000608cf14900002480660800233125ac080120ac8cc001e16c320003808261eb0000b08018085c1ef0000408028080002b0a4250c12829876000e40a3ad8000a08002a5011e1480380804d59022fb4810e08010bb05f27880a0204af800145dedd0006a080063d00a68c80241dcf7c010803531c015c21219c04f425fea4001608000253e563880480aa44800140802303015e608010,
  0xb18b40058080363b000b348132897a9801b26e112401c6080094d002ef881b893879803542d583001440808105000f58800c080061105aeb080180803b5f003be080046646680054025fb00020024a10003ab504ac00260d3bd000120a015c0004080037705fdcc803008e4e4100003c80a80897f3f000024807a080023b01bee0803ab8a8a4006608016ed0023a080440692380016080007114463c833c324bac01f804e2f401ec0807e2f0141e48012080127d188fe88014453fe0001c092478002624e45c002413a41400543981c400a60800241059fa080c2080035b00be24800404131c0006080534100100880200802ccb0b2f4880164410b4004405ddcc001e051158000a115c74008a02277000140271b80016080007f05454c8054084f3f100009c835c080094906353c80242afbd4003c,
  0xbdfc400048db8d400aa056c000018375bf00064058fc8007a0f2cec000420d534000e0aecd0006402d6d8000c0800d8d01ee108026028024002408d8f53000034800601c57000520800e0900365480060815aab0000c0803c080029505830880504f43c800341c5fc00072080434f00ec9480920800abd764ff883c4080c56b0090f0800e24c8240414154f6c00460800061080008b02da2100d408003c71fd3c88096a37bc40058d8d3ec0006080c149000270802ab143ec00080804fa501be5c808208001cd51ffd88032080026b0190f48084aaf62c000a08019a9003138801208020e312462c805008003b301150c802219dfa0005c08009a911c6a8800a08001010ee044802c2d2a14001e165700000444c2c8001e1947fc00300dfb240014142d8c0016084df8003eb99e3c0042080817f0007a8801e,
  0x8000130e01f0811a057ad401020804e67000438801408003a900c530800c01adf80016080019900a5cc800e084c597000130804008075eb0009f0803208016af1f0c3c848009526ef00002c80100801ecb00524480080800d4f022b94801e080103d02f2408006081855f00013c80d057dd64004208008e10b9a30801a08002a101bdc48468065f0c00460807e2b000600807495e5680034020850000c024498001e02829c0012080032b2705888012061adc0060080017500be748006080ac2700043880360759fc006c080692f0004a4803c0808b090001ec8026132f4000e8080048b05745080f808003b903a480803a03dd64001a76e26800120803bb90020a480a660d5a8001e0800c77002994800c083c03d00003c80480712a4001a03c2500006d84eac0076081b415000918800c0809c9d0039c080621adcbc0316500df0033e1c55bc032808011470c74348014,
  0x1311b800302ac7e80016c4334401341229b4017e08000290bfbf8804409a76000160800b89194d6c80306bd2640024ab17ac0008080094f84bf24802a0800773d03cb8807e08000b50512d480360806fb500458080545e86680064108e10007a08f19f700001481726f2688002c41b2a000a80801dc50aed90800c080021d0296c8802408164e9001270805806468000420805395000fcc807e080079f003c0080120801f850b583c80201472ec00404a5c8c01be02a260046e194e1c00220801625004080807a0800925001b9480400804bdf001df480121c6cc8001208018df097a7c800c08001b108005cb0127ed001a09f6f800720800d8700214482fa3371e0003606b8540072080011902f3b0800a1f27bc001a08148d50002c8800408030a900cc008042082ccb70002ac80c808471b90003a4802e3102f000060268a4003c0906b4001e,
  0x86578b00002c804c080a14100bc9480200809575005adc800a15e190001e080004f22ceb4803208002d70267508030125db000220814b5b0007ec8030080035f14dda481340b7ac4b000004800c08066b5001784803ace1138002c080ed79001160800621a07c00ba1061e00012045a3c038e080188f01c1a081e2d551440280080010d044bd48092080293f0084f8804825eda8000a110124004e080011500d458802ab02e24000c080dcd300045c80743d3b6400340801b9d001e6c801208005030612d8804ac16c0c0006067c28000c0819ad50009a0802e02acfc002a08007c368f0108002080062b01a2e480ca0216780086081f8a900173c80ac0800265200814814c0801169044ddc803c3914fc005808004bd0156e480e065a31c042a1609e0000c2c0868000c4f0a700032dcda1c002408001cd08001e7008fd5005414c8fc00100fb2d40032,
  0x800b8d010ab88012c09f9c00d80810b9500071480180c68c400185d390c04ac0861b850000f4804808007612429bc81800800151080037103a61d002e080065b03d770805414d1f8002c0803f0b00f6708096080fccd0001dc802a1258900058069e40006003ae00003608006fb001fd4800e60878801d2d010f4001a08008e1004be0801803a67000160825d2f000654800c0e34e4001e0861f9d000030807e080ea40066025b48008008ab48004808b628001cc96060003c080059928ec48802a021ffc008a0800a7b003a80802c0c45c8001008038650206b8812e0803d910030ac812a0cae4802e8080e819007158814a022b84003e0800679077e58802203e1b400140ecb6400de08007d30e1f50803a0a39a401d6020a7000d60800779175464800208000d383ea808046084afcb00009c803875e98c005a8a4d50002a,
  0x4f9bc001a080358d00697080580810a8f000120802608120950002bc80769017880014080013700bc80800608016db00564480a0100004f1265ac80240800ec303ecc4806857683c003004b40402ee02042004900801c8d04f740800c0e3988003c08001f7080020b018271000c8d38e80012080036d0d170c80127972500012ace51c003c0830dc003808803c500005c807e080071f2a4888800a0801ef7000834800e310c78001c08006854ac8208014064dc8002a088e037000094801c08ec4a300002480080800943d5c76c803c33744400ae09f147f000008800408012230024c0802c3fb2a80016161f7c010a13adf8009a08004a908fc04803c08010fd151944802c087d44f00005c80822933a000b00801d1b001340801217414c002a20ff68003a080235103789c80380820879000d64808208b320003e08023c900391c803a05cd900036074724004e,
  0x8010a5083a08800c0807f3d00023081540f67980026080274d0ae9c484805d947c0016080c6a100027080120818f610008ac808026e1ec001e082199700095080520801af3000a8c8048081e64d000894807a0803c2904ff1880361a2e64005208001eb21b9e88012080133723507480b68ecee800400810e89000288802c020890004808126410008c0813e03f24401503d169c000608008f500ea88800434fb300012251154001401ce04001608008dd10a59880120800cb91b91a480560223d8002e080431f00096c81b808007e1004f1c80062a62f005020826e6900053480020800e27002e288046080082100cdbc8012077568003208058b5001b4c8070920afc007e08001b700fe88807208742af0000548042080933d002fd0800808002c5009800801608001cd2b6d9480120803bd70019b08054353208005008058d3001828807604e96c000c0b7b3400a2080050360ba6080ae,
  0xcd590001e080c487000b4c800e080279d00b3c88042aa117c0006080412100647881020800511003bfc80060b7988001e8bf77400d008021730192cc8026080044900fb908066dc13fc002a04d5700006082188f0014b480180cbd1c034608021f5014598802a08009ad06c6e48006080814300bec88050216628005e3036cc009013e504010e0700b00372080003d08001c90b2e6d002c02702c000608052c30033b8802a07361c00420800241158ff08036db9af4001e21d6480046080371b00a9a4801e0814a130020a0803c08e0273000018804e0854a2b0001a48002081825d0001a88060080174123bc58803c0f689000b8083cdc70000608012080008908000e922077d012e0801fa50008e080460809b45002a24816a03eb40005e0804c1b00aefc810a0803c5b002750801ecdac24006c044e3c005801e744008055057c00600806c35000214805e1e1e900014,
  0x8014b1000ba48012080022d009e6880340802f110005a080023d41dc002e08029ab059340805a08075f5000624802c0f7e4c017abb9f40031809030f3000010804c153b8800480800115045ee8802c0de89000361c4a7c00ca6bda50005c56ebe8004c08011ab0036c0802a294924002a045e880024a8d5f0002a0659dc00f2025d9802080801319122fb881ca0517fc009027f80c001c07089c000c09f12eb00000c8036080139101bd088098080055108006a30039f9007008005e7002d4881c4080d7d100248080781df2f0009404f278005c08046f9016c708090d636300078058ee0014e0e8a4c0012080002f08001cd1f5361007a0c51fc90000048042814d3800520801c5502c39480b408024c50066e4802c32cd7c00ee08018370337c8805008003f108008330046a900c408000f1135c00815608012c10052bc80da080017b080080500dba100a0d8726002b8,
  0x803f67016904810e08019451c4ff8824c080046900a430800608001cd0230d480b8080031d0175bc8042ad277001aa080009765151c8210080167500507c832408003353299f480140801f7b0010dc800608022e1034360803608267e30001dc802a080157f001b20801e0874e130000ac800a0808c8f006ed0804e16a7e40132222570015ea1663c00180738c40006083b359000158804008000df0ff9188050086cc430001e8804625d01c005c2b4e3c000a0ecbe0001a0804613000d3480ae08000e508002d70a925100062892f4003c0805bf300e86c8028289d1c001e080009d024180819a31ba6400c6087ec002520292e401ea031bd8000608000ef03d68c8006085466500003080680803611004ee08090080432501c3c0801c0804a1d0019c88012081f51100015c802a0800dcd0accb0805a08000c507209c800c159bdc002a0829a3d000bd0819a1b15ec014804065c006c0800aed38205c8014,
  0x385c800241d7e10000c080009d2cfad880622d50e400240342f40046080180703af80807e0802e0d0014dc8002031580000ca78688000408057a100eee0803e1a091400960806b110071988012080c07f000484802a080059f01054081c0083eaaf0000c080ce080142f000cd4803c06b1640022080032b004b48800e1acf44004608049b5003cc080120d3c5c00d4020d4c00dc080112d149b44803002b23c00120544c8007e0804e8b00659480bad18698002c08116f3003190804e077f5400961e626800a8080421f00624880dc08003fb042ae08248080038b56c5d0804c1d57b8011608006fb07c94c8192049d6800480812715003058800619860400880804c73005ea48024082487d000654800e1370d8004c095100006273b7b4001e0804087003a008046100c14001808001d300915c8006080033706e6e880060801a3f231b348074,
  0x1cb88001c08053db001fb0805419bbb8017c1d0530005808000650800095a2990102063066f40040081410d0001ec804e0803577000ac8800e0c67ba9000004807816ff5401080c043c009c154034003a1222b000120813f690003fc800e080023353da3080060a2b3ef000014801c4a1b64000e0800b03004fd082d62b9ba400100c17c400ba08002a500d4d08012081857d00027c800608009710453008036233ea400023adbd00108080da0b00338081d40802ee70058b8812a0275c4000c0802a2f00720c8084080e9b90020ac8042080875b005460802a0801efd0149dc806c0fa1f4001e080003b6592f8825a0805fd500b62c801ea8b288002482c040000a0817f51001674803e080045505005080660cdad4001608004bd0101e88036080064d0a8f3c80600523bc00140810d230001e48072bd398000100809ded000ba0804204176c00da0800b6503bd288658,
  0x8001cf0c3640800c08004a309a108804c38481000660804dcf00cfe480140805a01010cfc805408014cb024e4480cc7f4ad40070082537b000e4c84be0803bcb000e80812008000b3080010d0358c100340800b9b03b1d88038be53980018080127102c198803a09912a300000c800c9bae040026087869b000020803a08004b10a80fc80ea3acd88010e38c3ac003c08005e716baec801a080b813004d30800c088151b000038805808005b3251e0880080ccc58000c0801c4f020c6080044b4ab800900802501001ff8801a080141b07bf7480120801cf30011e0808203978c02ee0800191303600803008004eb020ee08014080006d08000b30953f900040813f00024022a88055808003a11274e88084060270004487af18000c0b90f0002a0803635059c84800c080052702534c80220826db9000060802a08009ad684264806e037190003c0800dbd074a688036020bc4000a8cce38000e16c534002a,
  0x80011502767882c008026ad003f3885040802a01000c5081e02653d0002209c4b6900000c800c2d22d400320800ddb009410802208005cb090bf4800608001a30894c0804208026cb096b0480140809b2f00150480820802e5b015810800208137f50012a4800608020e300250080340808e730057a8806e56624c001608044590050708066083a811000204801e51de1800180803c0d000888802a080007140149c801e080075502a6488050080210d09acb880a0080001f080025f0c361900080838a8006a08000b3678f3c803c03bc9400060800fd900168080805fc68000241208f8002894df28001e08121d5002bbc801ec3bdf00006080136702eb6c801408039ef00620c817e08147c7000840803c08033670021d88006080018508002cf0111cd003604f6b000149e91880028d8b808003c94f92000483a18500026080187f000ae4808e4fd5c8010270b9cc00bc1fb7c4005e3262500038,
  0x800d2b001698805c01c93000dc08079b1000528800814c9c800100805315000a68801802d5b8002008059d1002ff880ca13d43c006608e7d1300004880324870b401b608016f9052358800a199be401520815e990018b082460d81dc000a0800a39028fb0844c1a7a88003408064670050d0805a0aea44004a0a9b86b000008800a080070900e82c801e080020909f438803cda4b40001a25e43400100800d3d00111c80320216380040ca1988004e9be584001407b514019609542f5000018805a8c7a14001402429c00100e706c006c080aee900066c801e0801223026028808c08001a398e5b08030080317f02e63080400803a4b021510805408067910176588056118e440004094af4007a027c40000a08013d901548c808a08001f70800251016849000c080007108001990e7181002c14f7e8000408263a1000de0801478ea5800040800655047730806c,
  0x8006b97c0908809613157400180800065080052f062f7d002a0800e4b04cc98803008a804900001880326489f400424aa55000180801d7d000d60843208009350322f48064080009701ec84800616180800420d4b740060080199702259c8012baa8c0002424d518000608017bf000d5c80302091b40014489fbc00820803f67004da08068809750006408250a50004988012080074b223b84803e081c7cf000608802a08004eb14c2e48054197e340004080003d166014801a080cb03004e10800c867b0800160316ec001e34fb90005a08005817258a480060809eb3000390812c0e7cd800503ac5080004080025109f7b08048080008b08000c182c86103f20892ff30000c48090080059f02bb1c80340809bb7007e54804a0934227000020805e0800a93026f1c801e080091d00baa8800e0803ae500589480780809a7f001eac807041e044007e0800dd57e48c080020279040048065ee40022,
  0x8034630376b883667b032c0270cccb24002408000a70800259029465004008006850555fc80060800053191388803608932f30000248036080285103f3608018080b311002f70801e080fd310006e480601e24fc000e0aeb98001c0299a0000e0819cc3000584813608077410022c8807408005ad1a31508016080122900489c8032324b20009408025ab004b78803c080016103ed0080800800c8305060080400802c39000a80809c03a7b800321455bc000a035eb000ae1740cc005c0696440094080024101aed480fc080062f0eedac85ea080f72d00215880360800fd102125c8012085b24f00002880180807a6900c4a8807c080b501003ff0801a69a814007203585800d2080204d001d3c8072cbd43000100f4e90002a08021b502628c800c08008510021cc80fc423e7c01342d824c007e0805e270013788004080af430001808026576df4003a0801231029c40807408047bf003e688028,
  0xef2f40016080a1ad003300800808006416e09b0803608021fb08d364806a026070000e082a3ad0002d4803012029c000c0800b9300295c808249a088001853569800860806899006064806626ad10001012741000c8a0d7a000ae01c2a4002208019ab00774080e6080109100b1ac828c0800c416b702480d4080063d0179ec80846e7b8c035a080280d0009e8802a08017e9012b3c8028080119b0015fc8030083e3d100018c805a096e40004809e3d0000e08001cf0475c480ca042180003c3b86980030d344a8003c0800083024b10803e01c00c008a080704f00fda080640801433002718803c08001f30462608002297e4400340849fc0060080a64b0005ac81086a62cc014c07f2a40012080c6eb002678803408000ad026a00800802e3d0001c06790800fe0802831000ca481900301a4004a6ea8c80028080e83d0002b88020,
  0xe70f801900bd55802602a417800060800d3d01513c800403407400388ad7ec000a08012d1011d30802a08029210008ac80128cf29800380547a8004608016a9122004809c034b0c003c084549f00003c80267ce140003401ccc8006e219d3c011a0823d3d000068804c0938fbb0000308042080970d003e04801208027530008b883200800e7100bd08812a084aacb0000b4804e08013810019f8800e60ced4001c08040eb0233ac80022184800006059b4c0072080d4ab000770814248e42400d801f37400142de7040016422dd80074b58fa0003c081c2800060805633011204801c08021e500cb4c812e273b78008804fd58022808004690058c8804408021951014e080185c6cb00046080302900104484280e4e54001e10af480006080363b0028ac807c080329f00cf54802419b0b4006803a1e40048,
  0x800851009c3c8096048a5000367825d40054094387b00002480021969b800100800a7b001d88803e036644004e08008410f73008022081176700147c8090094442700000c80560a4530001e080682d001d6c80760872a9100010880c8082af95000068802e9b70b4002008006f701c3f4816c025f8c00500800eed068aa480600851a430001cc80fc080ffd900041c800608824d70000208022080b2a9008dfc80e408074a7002c4c843a01dd2001a208000e3080030101665d006c080357d00087c801eb7454800aa089d7b900002c803c02e1fc006008030b9023f5c807e08114f5001900807c0226f800960800be1005b5c804e109d400012080b69f006c0c8012248838007a0213f40016080d94f000108803e08b88c009c14738c002a0804d0f001690802a01cf24004e08025b101ea60805208000950a21148276116df002baac801c007e0803c85002720801808005cb5b71708084,
  0xd6071400300802add01b4cc805808109e7000a74803e77cae0000408006230476b8803c08000b5080013705952100061a511c00d2da2f50000c0248b80096083f0eb000114800634e2a0000c511f08001e01c85401ce1cea500020080022d088e708004035448002c0803577011270804808000e30800191044b0100580808105002910803e538f1c0010080006d08001157a06ad04ee09e8d8002a08004cf005df48018983e64006a1147800018080051b08005fb003091001e224cc400180804d05037b3c809c0831a770002f4801a0802051000e0881e4579210005c0803f5f001298800a080293f0223bc8026080b2fd002438801805828800120807a9b01025c8030048d0c00ca02ad5000140d6178000404806000c808001c90471b0801e080426100a39c8102086b70058e080013d0344848042080539900037080281e8160000c336108001208010a34758248054,
  0x80026500a460804608002e756e08c805403e6f40026080810d01232084080804705000350801008004e1046230803604227c00560801e950007a880340236d0002a0712d400240813381001fa4802a080025fbd3540800608004930033fcc02008119cb00166c806401f98c00480a6794003820fbc4002a0800233080068300cf0900b80215280036080cc2300054c83080800c412ba57c80040206c400020800551005960801c0805d95000858808c038830000c08001a3d6f80880460e040c00365a8b800014b9f308007e080010d00f7e4809a08221db0005b8806206830c00700b556c001a0803bc301031080d2083ab5f0002448078080438b0029a4800a0814fab0035e8800808009430028e880289810d8002c080015108002f500e771001201e76c057013ba7c00f608118bb00170080220801a17003b048002081b155000bc880103b47c8001e17433c0012417b280086,
  0x807edf000a5c80181402d40032050fe00048080001f07e8b0800a47c7b400083be5ec002a030ef800460a44fc019208012fd122748819a1671bc000699d078002405c6e00268088c6ed0000f081ee080022300a15c809c0818c17000f14803a037bd8003e080141b0a247c801608014e706e6a080206c70600030032bc0000a0806fd700023480986b3d7c006c9c43240010086f54d00002480d202cbe00002080006d031aec809a379e78001a03b6b4000a0801e07147c60801e4d9d9c00180800f2500cd44809c080010f01782c8426080142100105080b685a98c003c0800d8700a42c82bc063e4c0092ca14d0002810000254b10e080141b9b0800780cdc580022081a005000edc80060803bff00fd98802002a518000c035e600022080003d041f1c8078141f0c001a03927800cc6e506000c0,
  0x44000801140809ba10024e081360801f4b016cec81f4771c1c000a05971800024697e4005a080a4ad009200801c080082103c8e88104afa3c0004008073bd00024080120800aa917eaac80ce29668000780801835000d9082140623b800b40806bef000f00800e08773750000bc802208006f7604f20806005e8600008846b5000340561d8009e0863a4017246a95800c00800c91005ec88074084c32b0000a081b60801bd706a56480c40800af11fb56480b0080230305ae2481540804d5902d744800c08000890218348002157af800060b15e4003c080051b0c2614805e080002f08000bf2df97900da08001670800371013e75021a05352000d408003d101ae888058082ab8f000078800c08005f30035d0804439d438001e080041900b0a48036517900001e08006f70085c4807c0804e5f0002dc801a09f1b802980802285001a88802a080003d0f515481a40800737011ae48098a3cc840034,
  0x3006c01440800649019e84816814e6bc0122082e2000ae8cdde40442512b80002017fec0004cc0cee801f8080aceb0005b88008070568002408011470249e0800c08002d72df5c8801620bd1c001e080619d000720801208091130002948014084f28f00017c802a08012d1016cc080780719f000421cd6fc002403d79c002808032ed06ad1c80b00801b7f001cac805808000ad08002e706504d000608008c3006e58801a2301a4008204f560003008020ff000d808090080229d0007e0808401b4980036117fcc004208005a7016068813ed3899c020a0455b803bc0802905068920817a0823d0d000bfc804008007e100638480081b2164000a045768001e0801c4f000bf4805a13fa88004a080244100124480229c570000e6027fd4001608024430082c8805c0801efd001ab0801c0800e3b0016f8803e045cdc001608109330001508014,
  0x1ae40400509b0bac001608030e5000d20801e08003f500bb4480481880ac00080802287007fe480e808ca0c05c60890f800e40ce9200036082c4230002a4801273ca3000a00aa910003c080d531001f68801e083a56500012c808a08047fb02b668807437f4e0012c08ca05100005880a0083c277000048802c04ad10004008001d30b3e5080b460ef88000c080066501995080306a4c70001a08007eb1696fc808e0800a9772ccc080720800a8503819c83ce08001bb080055d0083c1006608007db24a9dc800a2c8260001e01ac3400180808a5b00681c810a080026919226082320807fcd00129c80320659d80028080029302a1388062322c24005208009a31358a0800201f274001010b42c00660809e510001b080140800265a377c8802e30cc3c00420806e95001938802619f51c00ac084453700033c80540c852c00382d967c00e4082548d0004ac8034,
  0x800737004090804808003a900d9408018080227f00103080180801bc50200208006b1b7ac0010080651100036c80300800d554df4fc8062020cb0002a67f1cc001e0809805001000804805033000060335540018080232f036b74800a08039eb0019e0803c080e01d001cc880560800d01004bdc80160801b7f00ec108012020f940008081828300212c8034080059f32ba7c800e0800097080017f1fe3b900181a00f8002a1836ac00040815f53001a1c802408057c500b2d4808a080009d11289080920800599c7bbe4806035c30c00f01f7f840282080dc390049a88294079fc0031e051acc003a08004458528d0803e08073930001f48022080023b080065500cb11000698c0c4003008a424300002480183a90d400304f356c009608005994ed068802013a7880006080033b074024802e0800c41003f00801214db1c00020800b23011d98802e22f3bc004e040c20001e14eb84003c,
  0x3a0c38001e080193301f94480840800a3d0bf52c802c365b1c0040229524007e840e1000267e40c400ac080392504b1ec808008179ed00050c808e080f0e9006390806c233ad80030080358f02e428801208002f901d60480021e0eb0009a57deb400561899d0005408104210002688244080121f0139e0842e08000f1470bfc80c4080041b003714801467cec4002a9b1bc0002a080224f00241c809a0915cd9000018808c08001990d2ce0811a0a5dac000a0803ab7003b888012040cbc00189912b400b031a78c0018574f6c000a3b5620000203436c004c081a2db0000b4801e080772d00d098807801f518001808086d1000588800e080110511857480426346480006081dfd7000334801e080a723002800804603f69c007a4ad980005808014b700663080180802a01000ea086f019f140021008080cb006f60803c0807eb900ac98802c,
  0x32314002e08002090a7be0812e08005151670ec80340981ffd00000c82f419b81c002c080152b00aa9c80100a01ac000e0800a99008960801248d29400300c8969b000004802a08011fb001d38801e064a3c00525205780074080003d05a580802801e63002820804e050034bc809049473c018c0af35c01a408001b11c974c8008080131900236c8054046394000c0fd36c0024316fdc002a318ac00010080214f0156608032080019107a7ac800c0846ac000408004bd02472c80624087e8001202024c002a08029e3000d60811808013d90047108042258d44001815f5dc009e055b40001c0817aef001578805c080036d07ba708030197930009604114c0052080109d24996080bc08008590106d882ee03b9bc025006327c002c08030790012dc804212f07002263bce8c003226fa200018722b900004,
  0x41f668007c082cf93000120800816cfd0000a13bbac00a20804a41000318801208018710672cc803841eff4003401a7fc000811c56c01743405bc003a897ff0004805334001920801acf00569482b40801bd900a28c801c080c3ad0058a4805a0825991000b5880120800eef0143348018b0bfec003c01bf3c00264145900010052f5000b41c9fc801d008003cb076e98802a1a49ac004c0801a51232a9480aa0800af144969880280801d8008408014e3008b5080264699840036080a829006f88807c08000830c3fc0807a01c3cc00a2087f63100005880165b8bac002604b07000300800cb500e470802a080092307aadc80ac02285404526acca0004608156a9000744800e082f16d000608801808004276506d88016067674001202158800842e47300018080177b04d8808042080f35b002ea4801e1800005080002bcc90c10002,
  0x3ad4f0029c0800bdd01e8a8803408003f500681080300925ebb000030816e08000290800871068a6d03fc064d940030045b1c0014080018508002410152ed01000800a854e02ac80fc01e0b4000e08187070001c0804208024df05981c8004042eac00360801ca5094c98800e0801d95019e8c801e182ff0000a04bc840042a603f80006080bea9006894802c0971c9700001c80720802c87006a70804808003e5098600806c08001cd017f088048080088304d13880e4019e700030080051701abd080c6095584000c0809bdd00067c803608004bd1256208022340164001a080015b06575880d001f7b80024080006b071a0080060806f1f00159c83f808011a507bee481b60856b010000b8802452aa1000b40292d8003a08018fd00d56c80020800b2d43ae30802e3db7ec002c9e2904003c11fcbc002808031db04869c8006084ac2100007880307c8d08001a0801fa50043fc824c0818be30005d48012,
  0x8009eb00bbb08012080cd51002f7c808008eabc0046080031d022380810e087ffe500003c80140b9e4c001e0805b25000500801608430c002084ab94000408013af054b94803c080467900036c80180383dc004e29704800480802f11002da88254b19d90029a0800acf00695c8018107fbc00480800ab5001f548018080280301c6cc801c08009e305d18c80486dfcbc008c3fcd4c007c080004f18b10c8024cec7840008ad5e14001c080947b004d1c800e08048190236c880040ed420010808000e5215b50800c0800493ac6ab880384a2838007cbf6430015212d2bc000a424b7800d8080954b001128830e0db31c005a080026941c558807608005d585ed5c802408056390078cc804a0df6300004c439f800b6080169f000f34805a0800445018a4880282ecf08000621b574002c0a807c00240f12ac008a08007e100e2888034,
  0x7962a8001808008c303d668801e08013c3001ca4803808003ad1de0f480421a14a80082457adc00382b55840034080094f0e6c4c808c08012470015ec84420800305141300806c08004cd003c788620030d880006080af33000b9c802e08006d96664808020c062c0000c080029500a1f8800a0e19b40050033014001808186130000ec8004080277f05736c800608080ff000390800201f874003a09a4b800180800b57004e7880440800065029900801e0d7744006c08147a10021f4804608826c3000060800c080006d9638b8805a16d94c000808d8b400820631800014057428000c0800cfb3dcac08046084557700003c800e09f58c5000008800a079d64005a0800fad258d50823608004c709194c835a083ed00154066048014c0801a03048a30804608065ff0065f4802c08154d900133c807802a934004c0801ab10033cc8026080472f001228803c7e17c00088,
  0x80103f0bc154801a14d590000a0801e8900b754804a0864739000038800c080158f03a810803a081646b0015fc806c0a3aac007a06b9300094024b58003618dbcc0164081f37b0001f482ec80d0b40024080044f0e8d4c805014c3840054285f2c00ac1232ac00320809413002e908030087d3e900013080460800239213ccc809601bd98018804d0a8026a0c2088100000480100808f45003144800861e2ec0052c9492000180800a5700a89080a20842c4002c766dd40004080137b05acfc80600cd6740042080024b01fc98800c080011501e7b0802007d1d000040800c9d001638802a07650c003e0801279052258800c0819acf0014c0844805ded000300800833002010808c08018d916517880be02f064000c62e40400020800463009ca0803c083632f0005d8800601c66c00409ff3cc000c080184d086724819408f7fab00001c8082,
  0x80009708001070216fd003c06617400a40800509016f7c80c40aa6ea500000c806e03dc58009a8cd06c006e08350770000b8805e0298140084094dbf300002480600800d1316b87c80620800f43005a808042080ab0500018480100800a994fa0c4800e08013d90b68c08076080352d07b21c80600800ddb00abb4802a0d14c0005c073b880048185d38003c0800529007400803a023f0400980800985b02fb483b451aa4401aa080543500bda080ac081f11d000bb8800837f6d800640802bbd0009f0800c080d73f000168808a0cc30c001a97d770002203f7bc002a080096bbe3458801408000970289108012080563f00945480d6060480010e08123bf000bdc81100800be900173c81a21a6a00003c080a475000b88800201fe5c00221233c0001a261044009c076f8400f4082f92f00009c80fe0976c8f00001080a2080041b004e3480b408356e100015482460801b471a35e8800a,
  0xa4c18000c4435d0002e0800577002e14802a08023a700f780800e2f0974005a0807a570024d080780d1140004c080049d074ec88020047368001e29c06c006008033ad04eb148018379994004e08000e335ab6080d008093e5001380833626ff34021e0baed8004e08001b707a60c8054080014b1c8c748040080739f00026480020810d2700023080344e3168003008000df12559880620f112c000c08001fd007d3c801208000bf08001a50b418903e408308f5000080802207d184001e080006703db00801a297a9c002405f12c002808038ff01d8bc800c1f482c001e567ea0007802c73000a80801c2b018ba08080080188f01e22080b80b9f10003205c7a4003c081c4bf00171480d064440c004e0805083012dc8800c08008f93d68008048080258d01acd08134181a78008a042ddc01800823cab0002b4803014acbc023e080704f000588810e,
  0xb81c4000421e4a7c002402a7ec0032925c7000163b98440032080077911ed80803c06f7a800307b5188003c03b8d0010e2314b4003a08011c30043e0802a497ba4005c4d921c006a080017f0ff9c0809212025c001808001990192a480342dfdd40048080033d080037301655501ec0838aad0001bc851808013490140ec822024297c000c5d88440030027ad400269445a8002a029c44005809ea84003608449800680807bc7000298800a850a1c0050b78e1c00de02d98800300821b4b0005a8804208286f1000d6c801e4e624800223240e400480a2e04000e0805921009698805a03574c0078093e140030080477103d8a4801612a3f803d4080608500cdd08238080059f5563e080f608000c702e494816e0c883800b4036e100042080109100128480020b60ec30000088030,
  0x8005cb00c0f88004100020009c44dc4800500807dd500bd38800c0800eb70d201081020815ef90000dc8094081015900027c80b48233d4005c08012c1003aac8016027978000c08a67ab000060803807b110001208003fd00fddc801e170f500016ccdb8400660800407098f288026071aac00340800101013e3c8038114cf4003408000b3080035904ecb500c60801e2513248084a60800ae702c26480de080009508000c10ed41901c20801319025d14808a081a4c10001a080480800b5d003430802a0bd1de3000004800c09b8cc001008003471fcee48008080fb1b0000f480d23d4fb000040358c80078080029308002c501bca9004848f228003648f7a40042215478003c08005c94ca52080180800e590342f0801a08039a700259c8102131608002a0800061025fb4805808006c500ab9c824e057628034824680801f60803e77000984801838cd9c003e140c300028b171a00030,
  0x808eff010304802a08002a5005c08801c01f620001413eda800400f4368004408001cf007c1080ee08008c30022bc801a080d7fb000b608004070bd8006e08002950073c480360800ab5196e7080a00813c93000210811029e850009c1aaa18031e0677d4004608006d9048c30848e08006a32b513c806a080013d0bf040808c0800257113758804008013ff00a1e8801a1b380c001c523674000c080556f0030fc800e08005e70217a8804608005f3002a0c801a12f098000408017b3136d408006081b5510012fc802608029d70047488088080138727ffa8805608d7ac004e49e290004608d1ec0054d8c45c000c360c84002608016c3004cd880acae40e0007e041a3c001884b96400300b319c000808000b314a6f4804608220c3000168804e080002583fb5c8054080201b073d94810a3c9fe0025e19141c03d0c5f544000c080332f001b848062,
  0x860004000e08010f30031b880220885bb300014481e8167434002a08000bf080072701fa31001e08c249b0000a4804609049e100004880780507180008040448004613c2fc004804ffd40084080d18100015c801a08971000300801e2f081d1080100801f1b000d5080440800b150019b88010048e58009c250290019e08005297b50948366598518007e04308c00aa0813b490001e8804008007612fce0880320800cbb0026a4801859d424000a0879a51000030801a0bd29c002a0979c9b00002880480800295009d18808a080145900328c805407534c006a082afb5000078820c080300d02b3f0808808005e708afc080e6082be43000884807c30a5e4002c03d0c401a80803cc700060c83a8083d6db0000fc807208053410004208020080263b00676080820802501018e4c800e08004a9005540806a1d168400180debc400060d5450009208002ab0e25a480163a73a0001a,
  0x1ff7ec00280803ab7036d8c8042080003b085818808a88a7cc000606e29800141e1a600012080113903e804801c080391d00e40c802008d4d2f000044804e08001b10800223036a89003c0805c1d0007d0800c0ce0c8007008002f90083e881e0137f2801bc08000a7080017b030e41015608000ef5f8df483ea080015b080024b012b41011a08025cd00075c80322950d8000a60d854006e0800b8973b958804208035bf01e51480340807f150020f4803808c3a09000034806408011051b1d4c80020802d650018108030080ed1f002f90800cbfa7e8001c080044f0a2ae0801408013ed01da6880f00a3a7800361bb5b4001208005770735288018984c3800f00ae398014808796ed000108813ece53ec005098ea54008401e0d4002401bd94014208008bf0811c8821e0801337009fac831cdcdf64000e0833de50000688034080002f08004270d98c1001a06af54001e080017f08001bb0bc89100342b0698002a,
  0x80008b01d77880360656dc000e01d860001008001673435c080de0733d400a409782c012a0800e270485b880f80c14a8002208013c300110480686783940132128c80006a0801a0304acf4807a09de3801cc019f20023002074000d2191e4c00609690d400100763d40036dc0cb00024422898005064c498000602501c005808018fd02ea1c802a08001391dc748802c08000a70d6580805e13359c002c080022d3eae4480b20802a2f0017e880f0081023b000348810808024bb001f388012085b74b00018c801a5bad400028080186704c71080c208004fd00ef5480160b2440008c0804a03001eb8801c08c8fb30000908024020778004a080244d0007ac844808012af0dbaa4807e08086b7004728801408002870649a0821c0802ecd00b9a8802405a820003c0801b83005ca88046080146f1431248018080010f08001b1114b65016208048070028f88056,
  0x706f80050080268101064880b80761e800363af02c006e351800003a080028100920480142984fc0028080032b0165e480440804a8f007a5480dc0daed40110080011b00f604819c08008833e019c800603db9000326dffac01b4d68cfc02c013d44c000a080d8fb0001b0802003a7500016962a84001e029d48010e0802b3f00d71c80240800cb900d6a4805c08000a702df1480c009404c00460804ac302eec0801a0800d1f11eccc80660801115247ac0803659268400180eecac009a06bf10002a080ac27003f9c80f6080058f062bb0833802f840001cdb1ea8001a03c8bc002a08000a3529400806c0b6768004608064a3002b8c804208003cba27668820c080019902b60081c808012d11da370805e080040900ee44803201e13000c021ccd0004066ef1000380802813079ae08058095c2930000308018080009d3f7e00800c,
  0x37b900296030874029208024cd0c40e0806608300830001d4804415e1f4001c0804ed70151d481bc16127400782125d4006208000a308003ad03b5890034080045d0480008080070300009a0801d21010a4c8044091116700002c8010083672b000714801e080010f07b3d880c208116b90000f4806c08016390031c480183ecdac004c1057d4001e243498002640b98c000c0800e4b071b4c802808038210762b480721af7300030080122b018b70803e63136c059a0a8fa0015008012fd003bc080366cd294000a13a1c0004808017bf005af0809008009f701bb108042080e16d000a8c802c85732c007c0395f400ae176220018e037a14001e080064700c8788022080bc830077048032080083f2cf620802408083b100a9d8801c097aa000420822cfd00015c807214a6a8000e4dd1b400344cf8e4004208016bd0f62708012034c4400ba,
  0x8004cd6fba708088080da0f0006008596087aac00241cab2400a808045c700e98c8016033450001801a3a000d206d9a4001e073b00002408000bf042108806e081be5d0000dc805a0800af3004a38801c0805f270036908002168d84006608023c5002b60800c080690d001148800409f000000e08018e500be7c80340979d40036080042d21cb10805c080079d05778880040800c951f1d30807e08001912f1e94802008013bb0d5464805a01de60001c08008054ff998809066a7b802600801f1b002068847e69fc8401d610d3e000480800ed101799080300e0b10001c046398002a113934000c2580540006080159706180080128fb464001e080051b3685e080020c092c00400801345000c5480240806ae1008e44804424f40400c4117294008c0ede1400363ce3c00024080427d001a488024254950003601b764006a,
  0x805a670002ec80881899b4009c0312cc001e08a140d000078802c0263c00028080102b17a450801a08009252be5e4803a479e68000209e7a270000148016083493f0000a8801e08011a700a02c803c02157c000c44ddbc0036210d20006607b3cc0044344dd4000a08000c54bf558804220e71c003008022bd00e30480080806b2d0015f48012080008902f860802e20946c021c0856ae900009c82600bf51c040c030924005008001a3490024811a80fde0001c0800de7003a08802408014990346e080240242e8003e189544002e0801b83012600809203c65c000a083cef9000048801260249c0006942f1800b6080073700328c80360800e87470d40803c0e3bb80028080491f0395b880bc6da080011808012b3087bd080a2bbc5b400369490e000020805f35001dec803c06dc540052080018d02178080260811b6700355c8012,
  0x24da401ee080854b0002f0800c086412100002880464e39b4005c0801cf3032eac801c08021af03bde480d208000c178fe88805a08022ed001c5c802a085f5b50000308012080521300074480080203440090c85f24001e080375d026c20801c076cc8000c08013eb0053d0800c080016f08003370482e900d26dcfbc001e08003a90bde58800829702800e41ba94000ee01b30c002c5cfaac0096022660004c01f098015808006d305f8d880d07ccc9800dac76b4c0046080eb39000678806e0346f4002a081d3930000c881244164c0007a0c5dc4038e08000e501f9b0800806abe000240f33c8007c0822f0700042080141613c8004c08001cf3c756080180802beb0005108012c8634c00300665f400360805f5700a800816401a8a800d808003fd046f58801008004ff4ad0a882de5090d400f6080646700dac08004685cc8000e,
  0x276b900022080d0ff0001148068081a177000f1c80180d4744000a0800133080033d011629004e080009d49e1d480a4081300f00055c80104cce6c006608003e5051ca88044041f0000b8037830014608002d70a774c80160931b79000018804216f5b4004a08025070079c0804208000c109cc4c80540800a1f05845c803c62bf6c012c080023308004eb00efb5003404b3cc004e08021f100a2c080ba0800c9500f87c80aa09fd4fd000008840c0b436000baad77bc00bc022ec4008208001cd0e11b0807408190bb00240880460a850401200808f83006aec801e7e2400000808006fd009b508052080136900354c800878f08c0034084e18b000354807408015651b35cc8028089a7a7000024801e268ce0003e087415b000064814815876c000e080060d100e588048024b48007631cd040110080101f01af1480f00810f61000454843e080070908944080043d009800428ff8a40054,
  0x800653378f60800c080a43b003288808c0c60d000901dfcf00028dadf00005c50b9280018080220907784880ee08014cb00108c8212080017f00bac8822e01a4dc007208266f50010a8800a08052970023c480300801f5100743480de083c9c1000378801a4aa164005e080132d014ec8807e5713a40078080345500a53c8410080046900599c80760801f9d065dc0801a080011b0380fc803a086f5ad000048801a08b0cf300001c80220807a5900f360806c032f280062b46bd4006a0969f0009e0800b110528ec8012080020902e45080700801b2f135b70805a080d0130016748038086824005a109868000408003f1180db0815c0800f071acef8810408016eb001a90812641776402080801343003c0c81be0806b0500291881900801795005028802a0810a1100093c80b408007cd003024802a083109d0009a880da08021590a43d4805802d5dc00980800ce50ad22480a0080007f02ffac80060933db3000018805c,
  0x8336400620827d6d00043080d0082c797000870826c280a7804080afdba100000880782b2c38002e0800b2d0016a4802a0800377046578800e60fc0400281493c4001e0d326000060816e41001eb48078080018527eebc80a80800503671ab4808c0800419005e64803c4c8184007cb74b24005608003470250a080360801223002ca4801c1aff7c00c6085df050000308056891b14007e7e98980016080162500a50c800c65550c001e080079f236e0880fe087d7c040c0800373005bbc80ce0801b730de4b882a001c0d8004856318800420801bd70209cc801c0800cbb69cc0c80d21d4cd8009618c8ac000e5f27e00016160cbc0006080091d003f48805c0800517201370803a05d3cc00200ac6940076070350000208125cb0002148076103560004a02da34000403a2e400560c693800102b59a8000c,
  0x8093970017f080cc08006070025d88088080048bc959e8801208006fb00414c801e0805b0f005fb88002501014007807f4b4004c0800851035f3481a608086ef00c290841a0801c090325cc80d00800b6f12a674803e085fa0002408000e908002ab0190d9004608051f700197480180800ac10bc3dc802a080052700f768809e16adc4001c14d80400840801807001ac4809c7d961c010a0806ae7007d808054a3fcb8003c4b572000040831480038a5d2e800160804b6503465c802605c77000a008000adb09c70803808177e900164080ee02a26400ec0a6bc4016c043bcc00620afaf00036081b82f000ac480120800257045be0801ca864980002080115900e26c805208005bf02700080a40804f090023988048080098f50eee8801c1e5df0006e0e6264007015705c003c08003cb00648c803204c56800164f8a14004202ac78005a080105155ea5c8060,
  0xa2e784005444430c001e3315f0007809d50000060c579c003008153550004bc8018087c0a900005480120800281058d40801808001c108001f302a931403c58e498002433117000480806695010140801a08170150000bc80220236e8008a143a0c000808001af012a5480f6080c7d5000638803a080d2790003b4803208219b50000e080d00d944002b4080b963000c9880523a8264001a08001fd0917808052bc18f400020802d07016688800a080cd8100020480060b3628000c08016e5003c60802a6e72340054080074501077c802a08004b100b1308152081959d00130c82ee080232f010d90807865b360004c08091d900208880e6388afc00c626cd50000c01e6e8003632d2440010080835700066c807ed50750004e0976d4009c08000710ae77480060800065119130801808003cb10a1c0800e0800b51001714805a08019a3001a30802e7bcbdc0122,
  0x8016b5000ba08032080027703b03c80b808000c701305c804e089d26b0000f080080802bf900fca08046a47354005a08005ab00c96080200800d21007ee0800a278e2c007a611ab8001209824c005a1151c0008e0806e890002ac805a08155570001b08020080112705cab0806c09ebdb3000008804e05998402ac08066b5000aac83de0800f5926b198802e74133c007a04ebf8001e0dee9c003478db5400120800a57364f50809c080f3730014e88086082320700029c804e08002591d9c50803a861264007a5d1f88000a08002b30e41ec802c10000530786dc8130848b5c003cd7202c0006022db8005a08217b7000264802ca882b4000c55c68400587b15fc0020083607f00033485160801b6b006ad8836c080018d0309e0802208263f3000b94800808000c7087cbc8018028ebc001208024a10051988028080d5f5000408800c080013308003fb016291000e13bcd40070,
  0x545f74001e920e78002808101890008e8800208007cf00862c8190083861d0001bc8008080477d0429dc805a087d74f000050807c080efe9001f3880ec316fa0004e0ba63c7000004809a0319b0003084b0700032080025f115c4c801808018ad000a0c802208114bb0003d88048080187d0072d8800c08000b30800295024e71003eb1c0ac0252a08c70043e07e584001c08219eb00017480603956940078081afbf001a348006308760007227ba84001e024fc0006808000a70d963080160859c1500006c800678ead8000c08002dd007f20804e1096a400ea081814300015080800849f9f000170800a45024c001e08013070070e080120807b2b00828c80080829b39000ae4801e66fa70005408008ad41b538803a057bac005008008e1021dcc8052092cbf300003080060800fa1100d7c801a0a1930016208010790244c4801608001cf05b86080360a8d29300000c804e3726d8009c,
  0x807f1300bd5c81a208021af0b2650811408030df03c88880d80814db3000b58800807ab5800120800c25001e64800c04b614002a080017f0cda38801e0803bff00168480545a2114001655de08008c218ef00058080061700888080988f363000be080136d001dc481100800a7f02f90c82863ea618001408001b100b080802808034570212d080845af618000e0800b6f01ef74800601db0000400801a7b001080805008020ef00c4608544273bb8003c082d60d0002a080020710e4000a08029bf06a938800608002f906336c8050cb771c00a05ef074001808042dd005c64801a08012bf0a9538800c0803acd0081a0802a03ae74005a0801223032698809c0801ebb014aa080224fc9a4002c08001910752cc8048685a9c00b2cce31002e4514a3800a012e868008c0c41f0000c0791080030b3dc5800880800301a2c1388158067888002a,
  0x800c9102c07c8044ab313c000c0818c7d00164c803a179508000c3cc960009e08004bd05909c807c080146b00f1ec808c0ba0bc0036080742d0026c8803c0655d00034080022d00f7f88054081f9d9000ea0807e16b78c0008080383500074c8088080026512234c807e091cf800f808020c50083f880d60800d8d04d0c4838c0801933004894804e062fa80054ce71700042080172700211480180801669000acc80765082f0000206588400dc02d69c00240914f4005408092c3000abc804e0801273133b4880440802af1015ca080340800e2701cf98804a08013190ebcfc80720800fa30925c0812413b258012e03158c001c0800223021e94807208000a3a4400080ae92fd54017c080051500a10c81d808015d70061bc81860590100014459868005e080079d00e9dc80747b4e7c0004584514000808008210091c480064af500008808000a709a3b0806e,
  0xfece800020ddedc00700400140030080b54b0013ec803e9c7498001e0800c8906bb6c802e0804cf100156080420824b9b00059481142c4e1c00120800f290c1ad0806808018550e1d40817208028970177fc80bc0e7af4025608004eb847ba8832008012cd003d58801e0800a9305023c801821fab4002805ec7400a80899c610000b4806608078d9003f60801a080109104fe4480660800cb3047ae080a25ce6fc004c09a4640056080164f001168801cb83e6000c87cecb0001608000e3173c1c80f60840255000078803c080dfc30003c0802c7b0da8004e08001b7621ee480700800a6700360c806e080020902edf0800608021e900105480527b6d20000c0829eb10002e880ba11574c00181f37940056087b8bf0001188064080201100fc308140045dd0032202ffdc009807f8a4000ac36c180024065220007808003f1080610802c28bc380346,
  0x1e57800161e7a4c008409630a900000c802c084ef8f000284801e0803d1f02b2e0804608bb27700008480ba14a36002de02605400ac08003fd03f8048008092515300002c801608024fb000a508008081b39500158080a2086333700006480b208000e502629881dc08033350008e080a616c524005a144420001808000d3bb683080180801f0d0009c080025de92c00180800af1006f1c8006ba6f800058085790d000090800c0219a8000e1a3144005408018b903ab44804897a48c0034083a9a900053480d2080006b023808804201c44c01a608000e5070b98810e1a8f24022e90251002940df8f8021c5b99d000100807bfd000e70801a09a4d400546cc5fc001e08001bb04bba880100810c4b000168802a080500301cf8c8042080050b003180801e585564002a080075710fef080b408046cf0004388012080317f00ec1c80360806c830048d8802a0a24740036,
  0x45554001e7746f800341f953000a80249c0001208002b300a71c8012059418005002d088002257a6440020087d399000074801208005d5099230802814c5e0000c080a0e50001c880504e91a8010209c604003408861d300005480120ec9b80006080018d4738d480900801cc00b65fb7800030080025f0edce082fa080142f011bdc81b699a9c0038a13e7940048080026500d4bc8064080022d00a80c801e0800fe924de4880fc087e0fd000060803845c190004c08004b1003e288006577fec002c0800a6f1569d48022085950007808036b90019808018080050302c370801207ae2c00480802069046b24802a0801b7314eb48801a08010a506593c80160800aed0139f88048080004306b958808a0863d1900023480d2080082103afe0830008003b301536080020800251025d5c808e08000f106d980806202cfcc0012080023b4bed58803007fbb80048,
  0x8010f30013548084080006b0373fc8016021f180060027ca800143a9e70001608008bd52227c8012100002b39ff0080060801d4108409c800e08005813f3ff8804c0c234000726fe4fc001a080692f002d3880540800503010a8080063df18c03e2080016f2b0650802a1ea2e403020802803003638817a022054001e0802bf3015908802e0812faf0015e4802c08892fd000074804001c9ec002a0800f7f06c4208018081d4cb000090800c08000ef0616988030031e1800920802d89008d64801c08000b301812c806205cbe8001608005172c6a9c805c8767e4008810e3fc009008013af003384801e08001eb068028801a080006d0273448054d911d40064080560b000a5c803c080037103290480268b2160004e08166990012d4815408003d700a5b48294080856d001e3c8512081df1d0003d080160d454400080806b93006e24800c0801a35008e1c801e080000b5fb400802808000f155aaf0803e,
  0x800305053460803e05eb7c0030ae02bc0034081c24006808000c708000ef0e4e8d002a080013900bb588028080033b0226c880200800dd300ce088016027c3c002c01eaac000a08004c708961081322301fc0042d2e1780008080629f002db8805a0a768c0054080a5cb00043c819086c8a4002608006f7053e308058080771b0002a0808c08005e7005128808e084aafd00003c82160812ccb001200803808000c101fe50804e080052fcbc9bc8040518d5400980bfe5400c643d198000a08071c900138c8050036284009409a95c005c01cb44000a022b900080082d58900005080ac087bfbf000048807a862eec01720827109000060814499e2c8001425619000280359a000b608002414490bc80400300b4006815c52c018c081636d000b0c815a080283d0740b881e20b492c0042090219d000010804c0816fff00082880684df3f8001e,
  0x801777011940808a0800cc70074648048aeda940020082009f000ac4804c0803899005a0c806603c4380054028e30009608001f70357e480260a5ea800700f8dd80038080135d03f0e880160800d790f0a2c81460eb070016c0c57a80062080b0510011bc827a5631c0006208000fb08008230173fd003c080038b01aeac805a0806b110060d0801008001a3bf5110806008009492cc97080260a1b8400880a3539900000c808c0800d810e18a4806453bb9c003816712c000608413b30002a8803c0801231033f40812c080077904323881840800059ab2760809002a9c001b002a6600008bdd45000700808dd90046b0803008006117c5390827808003a91647a0804008007d3285420800e0807ba100a8c4804c08003cb00ffcc803c04fdc400200788d400520803857024210825a40f66c00062cb870002a0808e010037cc805a21a16802e20bc50c000405037c004e,
  0x305a40052d8d62000240803a2b0353b8809622c7ac001e6760b0008a08aa029000054800e14804000300a83e00012083f8dd000044807e035e40006432cf280006027b6400a8080062f015e948588567c5400ba080089b01f8d88228080722500085880080ccc680016080132d42ca8c8038081a64d001e4480060800c73167170801222a7bc009608003370b77408006322b4c0070068934001209596c1000030802001b850002a080acf7003cc4802a312a48002414f000001884de50004c080125300b1a88026140fcc0054088dc4100007c803401b1bc00380801ec705008c80c608010730097608018876610000a08005ad080075100291d004e080008908000e52f2b01030208005570278bc8442085d1d9000168808604d564000a080075507e67880aa8877440006258fc8001c08013d50125408096062d6c000e1895f8001c,
  0x7201000ea08003d7004f6c81ea0fd00802e40818000370080144d019ce080145c8b080018c0459800040803001006b40800681c90c00244db7c40038481ebc002a09ad18001c1a3f1000aa2b352c0036080ab07001430805e0844329000054802c1bcf4400120803c290119688022b11b0c000e0800f47005368802408007d303b4b08004080359b034db8803e080392500292c801c1385f4001e08052c70005b8805001ded8002e0e7e9400da6262e800120800449010504805881efc4004a021640008205c394010e04abe000de1e510c03aa0826b3f00011083c6080042716cfcc8126048628005208cd3c000608001bb1761788008959938000a40599c003c0865c77000054803e080564b00b3b0802a080b6630007b4802408148a9001a24806408185b700072c8032080044512da08804008322c30001088032,
  0x47c94000c02673c00840848817000354803c08005d10523ec801408631fd00003480160826a9700012080923fa71402760d75f00250080026b00fed0813403d4c8005208000d30beaf4805c08918c001031f4ac003e080107900e450801608009050064bc801e0800f53006a0880d20a8a8f100000c808c081814f00070c805e13fb300014080534b02e80880540800455502ca081aa09dc64000a077bf80156080485b00d854808c0800abd921b0c821608000e3080060d01c1f9004c066b70003601a4cc02f606aa38004e088643100008c80900802c810087ac801008003730e220c80185e94f4003c08007c3034d1c8024080dd39005064800208439570000e880460805eb70004d48078080004f0800071a52995402408006cd0196d4805c20d0140040d32c6c0008262714010c081e36d00102c80960e4228002a39c30c00200d823c002828e42c001a0383600078,
  0xe9fb0051608210c700028480102fdfb4004805fc7c00020800e711375f080460802905037cec804a0801357004db08024080085d105b98815c080749b00fef08186092247100001c804c080ecc3003504800c275b8c002a0800e9512dec0801a0d5bfc001001a85c0008080249b058a6c801c0801051006c0c806e09a178000a080079d00cb34805a080003d0800043061081000c384c48004808075d900a818815c0813405000a20804e08001af411c0c802c080033b00bda480962da600006408010b14c93c8859608001e700f92c800499900c003e01c868001e030c1400c6528f40004008000ad0207c0808c08009ef02f2e88042381e5c003c0800eb101c4ec8096080201d0040008016ab3eac003608013c30af248802618bb0c0094080017f0303cc806619c24800246a15e0001808005290035d0805a08472c00265acfd0013e697c6c014408016c31641048010,
  0x800ad9020a0c800c0884d610000b480bc08011fb12bf5c825223745800e2025074004808094450004ec801e4efb880018082fa1100067880148766e0000a0eb29c001807d9ac00480802ff901b06c803c0800bb902cfc480660800dab012ee88012080008b0800175022d95000808050830011b4801608005b31ba788804802c028012c08033c1000cc08044080006508000ad02da79001c06f480001e2fe8cc0032080069d066fa0805287cc24001271e668001a0549f40004d11edc000c080015b0758dc801810f43400a8a21e0c000616e19800020852cd9000064801608006b9028a58802603fd54003c080767300071c8036080169721632880100812763000348802a080065503576c803c02f5ec000c958be4030608cba9700004880660800f0702ad1480a20801f4900b80880561ed1b4001610001a31546e0805008023b1000dc08058080001f225870809804b4600048,
  0x85dc7100007882ca080050b050acc8062083f20008a1509dc00120314d80024081ab43000ee0800a080452b002a84801808005cf1bdb3c805a0800679013248802401aee0009208001b701381c805415a92400100c24fc001e2ba0e8000e54e6b400a81bddbc00b40808ba9000de4838e0800d3d0015a8801a08012bf1ad08c80160fddb8031808001e789c4d8820a080048b058164801a458170001e0810c9f0003ac80409eed04000808016252ce8d4804c0d67640020325a3c0046082d3cb00078080128998d400ba0800aab0056e88018055f680054565bf0001252e0cc000808000e308000fb37c54d003608064c1009310803c083464f000538802a0b2a2400d6362718003c2e398001101f0720006c2606a802f4272260026a21d8ac001c08005fb00b3c4802cc7c6b40006080047f0d09d080281a3a600012,
  0x6df1000580802467033a8080240801d53003618803808039a1007558801e02a22400360806ac1000e20805a0e350400f630ef8004bc0d9a38031202b8dc002e0801ba7001788805a07d93400780803b3900bf648072080028d042000805426e3680002057dcc00100800de700a53c8036080cd5b007428801a2e3a9c009402fcac002a081481300016880140800047a28d70800ccf41d80094080037300ef10800e0352ac008a080051516898080b20be17c002c075b8c001ecf2a080004080004708004a9054781001808000592d723080081403c000460801c2b0033cc80549100a400300800a1316f104806c33ce1c004e01b5e8002a0800347008cdc803e08012530198c882f408003a900f58080d80801915001ed081300800cf190bd3080a44c0b6800120de10c002239dec0004268cf04001e08006479678008018084415f000150818c,
  0x44ec74005a080006b0800089bf39710012272fdc0020080282100067c80460800623009f6081341616480042122ad4004e08002f50075e880c008013ff060fe8813c0804c15001860803e23371c005a1a4470002e080dac900129c80e03a0b8c02aa08090170006c0800e08000bf043a74800a08000590450f0800e08000c10b0d9480161310e8007e0366b400a208031610004988026293e340004913c2c01680800fbb584afc800e1abd18024008071c9000bc8807e02759c00300878085000074813604e90000364c33d40026025cd80082080b791000b04807808060cd00099c8020080020b018ebc808208003a908006a100729100b0b64d7004de08001b1a4f7fc811cbe169c00160802a6d000ff08066080025f0079ec804207d340000e039fc4003c20261c002808050e3019c74802612bfb0005e0800e570010d48006c01368004e080008b022be4803e,
  0x800ffd001ec8803c080055d47f770805a080034709f524804e0800191016d20809008048790023c0803c2259f8000a0361a40012070cb000181d5f20005618c554005461e97c02700826f030001c4803c04f67c0004cff3540048041ebc0036064fb000063b2a34003c0803e33003f2480240801c27019e24804e0802ecd012e28800207691c02dc02227401e608028670182c08004043c0800060545ac004812878400206fa9f40276aa74d00010d0acd0002409b9df7000018805a08000f1080028d011ed5000e28f798005208013ed369a5c802a08011c31b5c40804803771000180516000092081045d00065c80240800e8f0024a48034080050b0076148024115f2c00180499a400844f7b7400ae0803be1003030801e08003cb07a0ac803608008590030d8808408b33b300006082520807db70076ec80d4080017f01048c8028,
  0xc7a40c000e1ccac000120803aa500287c8006558cb0000a134724000c080008308003fb0371f5008cc13aa4001c059f1c000608012df023fb880b00805945030458808408f217300002080423a9dcc003cc004c40028023e8c00020eddf0001808007e1002aa0801c08055a90003d88224080346d001ea0834808079cd00e150803608c7c2b00004480363813980024080463d00859080d808001a308002d703e6c10018080010103f29080040800da314443880ae08055f300c2ac817c0801a3500113c80b4080ea43001fb481200800665a47b448004080006b099bf480260eb748002e026c7c00500801f9700df1c80244c5cdc003a08039bf002280800c02f688004e40215c001e0803b2301ccb0809c08001df139998803c080013701182080326ee2dc004c0a5dbc003608018fd00e778800c9868e000360b265c00ea20fe200462081c14b0000b480bc106e4c00de,
  0x89948100008480204615f40028bbd67c001e185880000e0803bb702cfbc80d608006b9c6fca88048089c69d0000788002084fb430000c4804c0575f4000c0b6b5c00488f52fc005a0809ba100f750806e0db55400100a9df4001a22c600001c08006fd002d18803c08000bf050f70802608bdaa50000148084080521300259c80480801d8700a6dc8204a8c9ec006698c28806c408001619314108008080122b001700804204961c000a5a127800361c48bc0026081b2170007d0803a0800053036f54800608002d70de51080500800191788e90800a47909400060833b690000f08032080cb870075bc805806549c00660800af10eaab0801e08001b10e211c804aa390c00096080b5fd007654801208234610000b08016080b53f000ffc800e0802bfd0155a8801008055d9001f3880120272c400020c5fe0001018000072bfd4082fa0800cb5006ad487320816147000b288006,
  0xaa848002e2b11c1c00ba0804bbf006538801c0802ae3001d7080b008004c13ae07080100c4650005403d938005608093f70009148022b4e5f80042a91724004a0803cf100c2e081a40809bf900891880400800d551748b880480d210800442c3000001c0806f9b00dbd880b608054130022e4802808003770aeb7c802a080050bd58a78804e076134001439c454002a0802a8b019720816e03661400b809c007900000c80f6080038b01cf9881bc0b097000ae0814d850001ec811a1040a0016a1961fc004eaba63000040807853010ae8803250e3b400b4211e94007c080374f004e6c815608009590080e8802097d4c8006608010e735caa48058080232700699c80020d1ae8001208103390002ec800a034380002408613a90000a880560f76cc0018080361100d2f4814e1d334003680803cdf00731082980800c25018fc0820025e7c0003a,
  0x281dd4036408011c30021fc8054080022301e27c80440803901057c9480ee080c09b00016881020b4cb4002018c96400040809f53003e64809601c6200012080316d000e9480d42e1e3c00180801cf3000f44800c0810d21000dac80227019b80008218948001c025bc000481193d00008032320001e03f7b4010e080059514700880be080001d42606c80e6,
]

theorem S0 : RSFrame.seg 52999688000000 52999688997722 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000141140104011454115400451450410151451411551411514510545555001555110410414454415510505555414454150405451404555541545455455455550411451455055551515551011450551515555455451111555555055551551555551555555551555455415555555555455411555455555555555451555555455455555551555455415555455555555555555555515555555555555455555555555554555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999687991808 0x0 D0 7617 = true := by decide +kernel

theorem F : RSFrame.finOK 52999688000000 52999689000000 52999688997722 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000141140104011454115400451450410151451411551411514510545555001555110410414454415510505555414454150405451404555541545455455455550411451455055551515551011450551515555455451111555555055551551555551555555551555455415555555555455411555455555555555451555555455455555551555455415555455555555555555555515555555555555455555555555554555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999688 * 1000000 ≤ n → n < 52999689 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999688000000 52999687991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999688 <= b) (hhi : b < 52999689) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999688 52999689 RSData.cov b hb hlo hhi
