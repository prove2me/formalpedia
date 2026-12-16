-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999589
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:24:22.905527+00:00
-- url     : https://prove2.me/submissions/bab4c72d-3344-47ad-a6a8-c4e603c8a844

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999589. Every even n in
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
  0x1c9a8003a09fcfc003e0801aa709693881e40897541000060808a0801297006d8c8260080c10300017c8316080052f3876608008080025f169ab0c072080361100925c803c080264b000ed4802e0816fd9000108805c04a1a0000408012cd043fc8806e49360c001c0e0784003208137b9001d20809408cffa9000078800804d1b8000408008c34927e080668d83340018080723b00720c80fc0800137080022302268d0026080a8290036e08028080044505cd308104080074b0e7178819608032b7000b94851e0801159003920807808a6d5d0000d0802408032f905cc3880640800b510050a0800e67945c00283ad9340042080036d0af9b0802a0800191134574805a0212580042609954008c08023e30086bc80540818397000c3480060800665032d38801e08024b5003fa480220800b3f136bd880441ff6d0008e8d510c0020348184002e0800e2160c4f8802002b4d8001008b117b0000488054c24990160c,
  0x80150b000e1080b608025070d4f0c825805acdc040c08356db00057c809c03201c0014043f640012080337f05b62880129833d400040802b130404f48008080775901ab34800a081037f001998803c0800eb702a750801e01b2f4003201a0f00006116774003493dcbc00aa5798d8001e32407400820800065080033507ab9900080808e7900311880a223b1e4000c091e9402ec08000e381f18c80541c5204015c180000708000956c033d0480080442900141c80140800443095a5c80180800bc324cf64804208001a3020608801e444e3c0042080161501010880702d8658006010eb88009012190800080ecd38003c08016f7004a60802251cd140014088237300007c801208280d90006d08024080d70b0008788024080033501028080064fa9fc00181a8c84004c83769c00a8080078d080097100230500e6100cd0000a0801343000d74807aa13a380078,
  0x8002bd00876c8056080006d08000df02618901181a6e68011a080233501a2ec807a08001df08002f5009e5100100818829000c30806c020718000608008bd0bc96481263f1da0001a0800d4f5018cc81cc081533500066c80c20eb9f0004c081886b00076880060801723047cac8002af0508008a08005db388de4807c0800565002f7c80180800119021ccc800e1015900006080095500efbc801e1e2e78007c52b330009c01ee28000c02f580001e081c0c30008348080080319101f4bc804608002a5220db88320085805d00005880280910980032082f3ab000acc80180801e8f1015fc805a0803bad0008e080280800cf700621081340802af104f5888184080195b0101a0800c6f3ee8006e080543500053c806408956e700003c802c0b15a4011408000c108007db01edad0142bded60009e08006cd002b84801808027ef001ccc800402985c00c220cf68002a329084000a08000a7080010d05a901001e08477c700008480ba,
  0x801a21010f6880140807d75003520800a0356c4001209c42af00001880140807a9b000940801e0803b5f001f2480640802b270012b480020801d39006518801808028810be9e880046b898000cc083a7390000488020080279d0819f880880c77b8000208063170003ec80241539740016080067f18a9208020080003d08001d319b9e1004e080040f1f2c1483720800e8700b060844401b92800a858c138001e0e1e1400460809f0500594080b40f730800786e3e98001a08008f90019cc805208000594ba41080183145e0004a51d57c002e03c93000180824d3f0000c080960949e1f00000c800c08017c902448c8020080460304b2cc801c08002f500882c8030089253f00009c80320803b1b00b0c0805a080ff4d00050c8046080263b002880801808001a3011370804808007d30162c080182455b0000602d144006e0800d3d87ee788010d1cfb80054083604d0004e0801808001d308007f700bfd1005608001150800407016fb50028,
  0x8002e30230e08202262d1c007a958a98004e0801ce10048148012080011508001251efe3900180808867005a5880460222fc00260894b37000020804208000e513eac4803c01c09c000a1afcd000541e1de8004e08012b901cd04839008005c9015c9c802a080238f0e1648801e66810c00aa2f92d800a01495f8010437b8c0000473ba980014696fd000660800c610092a481a867f2cc0306080006b02dfa8800c080002506ddd080200802897006e30800a20223c00440acf6c0022081514f001dd080380800167062d40801e292d5400181938bc00362ab87800b4080004f08000c7264a01006a0623c4001a360b7800b2af2ec4001a080024b018ca0801808097cd0008b081e4d5b1a8038a08034690006848068080010f00e50c800a227af0006608265b5000114827008037ab003ce481c4a727540066991c70001c17bb780078,
  0x764180010037188000e08011050013ac8088077b44016408323d700012480a8081490500089c80788d6fd402da03675000260805f4700baf4801c0800251297ec480540800f4f03c864801474284c01c208004a32c244880ca081572d0000e480ba297ed000360a7c6400060802225004e488008c6dd08005e08035b7018dd4801e080004f293cd08012027894008008acf4001008332e700008480421bb1d800aa04e14c007808009231cf87c80d608006d9010cc880b0080b71d00048880220801e01083cf48042628590005c0332d800dc08005fba8d7a0806608010870d2d8c800808000df02bcfc8006038618000a783eac027608006b9009dc8803208c828d000074803408002e3423984804a0802bf9000cb880100800a9300aed88030083d57f00022881bc080227301d0a08282116c1c000e08001510f2180806008050e30005c0801208031ff03acf4803008028d9001004804e,
  0x1df0f8007e1b51ec000a864fd80012080629b01ff44800204d840003673c9b4033408020110009fc81223179180016179094003e6d4380002aa51ed40046045ae000080803091087fb080a808191110008c0801e6f403c0012080029504f5208018080def1000c50800c08001010108e8804c075300007a2cb8bc002e08000b3066330802a0800d5500f924803e979160013ca82688031a731e04000c08002f5336e7480280c276c0012083dce70002b8802a0800b9b0f081c80242ef73401440843e3700054c832a6fb79000d8080037313a88080320272a400f0080756b001c34805a0573280018081181f000428800605e13c0078082c5a500008c801802dc4c00460830efb000060809c5b123800d22b17cc004a020a7000cc0808d0b00023881540810edd000bd0800ea154540010126d5c000e,
  0x6ffcfc004e032ac0051808008ad0e5b70800a0a8999f00000c80120800281018d08800e08008cb601964800494407c00062c48e8001408001c1054e80801208007ebc2f3a480ac08000c526c7cc818e91e39800be080020908002ef01fa9500bc0801cb7000884803c080037301895c80124791f8000628905400cc0800fad079084802a096be0002a0800f1701ff64801201ca48000422aca0001808000d323bad08048080035f2e8f60806e089d27700008c804605e21800360813ba900057c8024640b54004e08000830c0a68806808029d50104d88184084eb810000f083201ca2f000cc0804285018208802408004550e0c9080700e96d00060972a5000b0080050b136670835808002dd4950c0801808198bf000570800e080780700088c802e080a5dd00da8880ae08041ef006f0c803603d6500024407f88000213685c0028080094d10acac80084b253c002208986710000608074,
  0x429a34010e0800e3b0b9068800c0db320001008001010ca800800c08004bd0d3c6880240362a0002450ff58000608041bd00038480de321a500042080019905c5d4805408055850002c4808a080076148657080a4080002f0dd0f8809a08018df04479c80480727a4002608002c5008888801e0ad92400040809f91000264804807224c0062048a60008416317800780801f510054f88018082d59500038880c4080065b0283508024848118000804307800b8091158005c53f270014e080293f0019748066080036d08004ff0043090026080044900fa4c814e0800199142c2080aa08033ad04f0ac80160628200006650784010208069c100147081100804db1000370803069511001cea24144000408004e137cbcc8078084623b0000fc8014080036d51d17480a6be2cd800deb8104c00625899b8004e08016b5000f448054031c3c000608181430027c8808e,
  0x8004b1725a30806e02c2b400a60801fb503934880120933c6100000c805a080dcdf0030308084050328000e08016e50023a4800a08005097668d88042081912d000174805608000f1cf21c885b808023b103a2f88022088e24001405a95c003410ae8c00020800709007780808208008db06dc44801208003b33c9b28801e0800a7556cbec80360609900006081ecb30006548012081aa5500048080140de21800ac0800d2b603600808a0801aff051d8c801e08002e71ceb1080f0080c509000b10802c679b08001208005cb03bfec818a087eacf0000c0811c0801003000ef8801603bed4001e08000e5063ba08014255238002808001d308002a101d8090002080285d01b67480422ae620002a02806400840801aab000c7c803c1b66340034080016f016fa480243d359c004403e41c008209186d5000030810407b7e8007208101f9000704801203e080000ac7ab8c001e08008c303345084ee,
  0x800dd300fb9082160805411019d3c842c0800df30041d4801208009f5087208801603999c006008117df000684800e695200003a0800649451f1480620800ffb1d13b8803405ffa00036034a7c001e931998001e179d24007e080002908000490dea81006e0800463013dbc8046080b66f00034880140809e6f000190813e17d45400160442c80048057b88005a0b36ac001e08928fd0000d88026081674100026c800c080164f002dd48168083027100007c8100245754000602ba2800060dd07c004e0801e2b001e60800c8f0d180026080e90b000bb4807c08002c51e0d14802a0804c33003e708006080016105337c804e3c9be80060a9285800720802a6d018864839e085c48f00003880c608020ef0a9f34804616f9b00026c08e9c0004022be400500533fc00ae08008cb016040801665d7a400e0080105136262c809c115d8c0036ad8b100040,
  0x8003a1595588804e037afc00c0080025f00eefc805e034d70004a080006d0296b480361becf000100c327000360802359004554803008004eb3df824803e08004630df8888012080368b00071c801e2c7bf8003c084905b0000508040080083fb9a6f08006080067f015c0c804a0801fe10022f080120800a9700365c801c080025905c6348026061718001808009e303b09880340802fa5048630800804af00003c035a28001e0801c2b02a494806c08004c70067fc807c0a94b2300000c8008021d3c0006080062b005ae080ea0b443402920833c71000078831a168b74023827b21400660800edb00b3288036080602f000c848024087936700006c8038081941b0000dc807c08051df00069c80720800335022ab8801a1851d4005e397488003e080018d035bc480842e42c4004e09a538000abdd404003208337ff000050801c167238001e08003052f918480560b9db00150,
  0x8116510006fc80300c79d4008c7686bc003c080022d023d34800a080ece9000b40800808004815294908022080025700d19480f202768800ee0803b390361d4802608002cf00b0e080300802665009e8080480803c6b04beb0800a01a1e4000c31b6fc008a08613cf0000f080de080010f0287dc803208014b700155080760b1c9c00fe082282f0000f8802e0d81440008080092f16acb486180769cc0046080059f191580800c0416b8005008000c702ad788004082b225000540802c03ffc800180805b0f00e24880168ea4e4004e080029312ccf080502b2490006a08021d70410348002080010d023fc880460866e2900021c8018080051102bfa480a8b80554005621c74000a004110000380fa9700022080194500a9d4800208008ad02816880546d7e6000722bbf640018081e7e10001b4800a08005d56f7158818c082640b00006086a8080089b00beb0803c082b3750001088008,
  0x800257006f848006080010d080029500f7f9001e08020c3002c4c800c0800c910383ac80060802b3f000d38800608053870239948042246198006c08002f9035040804a03076c00160817f51000a80801a08003714f3ef480820803d4301d9e8808a0801615002eec8018080047f08f0f480a802961c005a33180000d40deda800c0080d6c3000818802e22d1fc01040afc1c035e0382f8002a14ec8c001226c4c0006217861c0022080029308872881fa073f64005408129d90025c480425f26e80018081415b001fe8800a080154300ecdc800608004fd00cbe8800e0821c8300037480f408996950000e4804242e040006e080a24300133c806a080135d0af410805c080139300b0f88052084f66d0000e481020eaf3000de08015110039248008105b3c003c080006b02a08c82440800c770382ec800c02e974002c05121400e8080014b0807b482760804283015f1881a608013190278d48154,
  0x52234c0048080001708004190c09a500760801391008670808c8df6880018080006b08002830c977900701e2748001808afa8000e17ab3c00940800bc3012ffc80cc08016e1003e04803cb36cac001a02d5500016080352d011b14803208003f500a900801008000fb01c1a0805408006c500775880420801fe7064614800c08259390001a4801e08005c9ba2520800203d204001c0800ce30762b4806808e591f000074804e30ff380048080211300cd48806a08002abaa355c80c20818e330009708012081b679000394806a0800137016548804a08000890800251062e55003a080025900ab90814c0804423001b288238080ef27000ca8804a08150e9000704800a6e05e000080800fef03b410801e3cc37c020a0a1d40001808008f9004ff08024139658036601a8f40090186784005e7417e000de08012b90c72b48018080011585c5e480320802737020590800a080644f0003b4802a08005290bc8688008080db9100051880e2,
  0x38ccc00060813c3900113080040807fb50051d8801208005ad0a319480261933b800c092a98800520857f1f000114807ecd77d8000c077ac000a8dbc9f0005008008e12c8df0801e0827b750002bc804608fc28004a081b5650002a4800a031b60002c08283630000988004080130d001800812ca5b0e8023c08002930652d080220a4f6400ec080def50025f4805e08003f1003c4884022032d402cc054e5c000a01dad80008045068000a11850c00200919f21000014800a0d04d0001808000951bc00080140344a8003008021fb0ee3d880be080010f08002b3017695005c0243040030023c8400060801e2f0e34288040080004908002ab2739d9007804453800201c2bd8001e03e8fc004001bc840074080107310a77480240c542c00466ed930034a0800e17001b6483e80a0e3c0030083ec9900012c8032088798004e,
  0x800be156b90880060801d71043ddc800208001f31d2168809c08000ad06c82080fa0800301674f34800c08085ff0035ac802a02ac0000200989c00078080123105605080f0080006702491085be0800c613f28b4815025579c0072080038b011090801008043a900339080120a864cb00000c8104318f2c003408000670abedc80a40cc5b6f00000480542a6d34000c119cd4009a0803d85009c00801e592ac4000e7971580004080118d1307a08024490c38003609e158500000c801aae9ff8000408011690f21f080249e89380066081d2430005dc8026116c300010080037300c630809609d4c4006c0800593168d14807a080d96d0001e881de0801edd00117c8026080b54b000af080340800a7f1d9e68816405bd00018c7bbca800580800617006b28803008057ef000ac881440a3a100006080040906453c80cc08013d9001a3480b0b3824c02c4088cb25000034800c3ef92c0018,
  0x8001c91056ac802433ddb400220322e0000808fed7f0000508018080046300c6a08030317140004e080003d15e08c801e0d66780082196cd400440800515d37774818a8e66f801ac08001eb02f71081c00800d81010290816e0c78cc009e083413b000068800a080021d00cf24806e084ab79000038803c082a6af0001d08034289ba80068080229d00810880040801dd70a5b7080080d5520005a08001a304507480540800ddb023b34804e08000130e3bd8806a0800db707f64480660be938001e63207c00180977dc007455be8c00283c2b5c005c2db9d40184029694003c0802f7505c814815e03151000c00a7750014a034eac030c080e55700488c81ea0802507100530805a02124c0066080042d0140d0805010b250004e08063e9010304804c0374040036054bd00012080285100963c80263b23400006080377f0008b48046,
  0x805761007a50803408006a1002b3880320903d4041a081ef1f0004f0819e080830b002b2481740800bcf551a2c820a080041b080063d007b89005208000a7015f6c8054080098f0265ec8006080205f016ec0802408008a5003138801437e6500034396c180042025a7c001408013ff0152e480b8080028d006444801294fdb80012080245f00579c801e01bb58003608000713a4f6480146f1a0c002808024170b30f4806e08021f501e26880de080004f080032908a56d00dc0803ca7007734805a0805047000420809e083b07500004c803c038aac03220800c2500130883ec2713d0003408001a3080045d0225d9000ca4a63000600800755017a90803c44fa18002a0802b4f0521ac8030080028117aa7480020800259009920805e05e404003808003c7100784801808066f500092c801c0801b6b00333c806008a323d000024821e08001a5048df0803cbfa298000c024580003a0cb91c00c26235d8001208d869b00007c803c,
  0x5bfe400520800b1b700e90800228e61c00b40800a93bbd51c801012fdec001a0809103000a3080180801d1b05d100807808a5647000070803c659d28000c08074e1000280801e0224fc001808010390050d4802e180a38008008e9e6f00006882020800eb7001fec8026081b9c50006b8856208018d701e84c802c08009590054bc805a082be190004e880300800329080033d004bc900180986d80018037e98001e080398300a8ec8064cb06ac00200800dcd0c7844800c0864d630000a4800c080385f0658fc800408f75d300002480060800a390020708050080891b00f6d0804602e044001a0802e5701b170805409818800360e71f4000418747c0008081813d000c948022205980000e08002a1449edc80ba0800649005cb080120802fab012734801c08046e500dd7c800c0806fcb006984802a0804e53036288807e0a4c04008c0801697002bfc80040800b150070a480620822b9d000a58801272fb3c002a,
  0x272250000c445f98027e08002a513193c800c09a0713000014803605aab8011408044bf044a70801e08001e701007c80040801a6b0033b48024669c8400443ce8dc001608002e74a8710831a0821cd300104c818a0800dc90eecf8800c0816c870013b0800e300c34027c080539900058c800c080065b3ae1e48034035ff40068265684001608000c7041a00801408000a71a20e8800c080015103a94080160d3e240062075970001c0825b2900052880120800cb904c65c8018080061f020fc480d8080824301353c801e084b1e7000408809808007730031d8800a08009230025bc800c080224f0025a4801e0800f29006e40802a08340ed000054806821e2b40034080518f000654808c19ea9c00702a1e24023a08016e1021d98805a55401c040e08003df07b6d88210080899500feb8809c0805d470226e0800808001390c47b0801e05dba4002863f30c001e080099b0f97f880021b5f240018,
  0x815607000948802c0882a3f000160801008001a5b6bec0808c035e88003a0593dc00b4baf69c0006023f4002d208063d900060480280800d8d005c1c80440801aad001654800497ebac000247769800041cfdd0000e1943d4005808033eb0007bc805a72e2500008c519e000060800aed04e02c808808414e50003fc804e08b17eb000018800c080010d03e85080082b9240002e0803ee1000b9480242abc64003008990e900002480aa4c60d80040615f78001e32aa7400923ad348004c100001308000652194b1022e0800c41103a7c803208182c5000d1080de01d5b400a801e7240064ad886c0030b840ac00e6ccbd7000c02ea03001ce15257c0100080281f00443480960800779022d58806e1000067cb017480300802e9d001c4c806a103c9800cc0803dbb00c54080780393300020023d700052080012500dc2c807e,
  0x2343400180aa8f4000ca4690c003a66bcb800840231f000bc07edb800a008070c701c0c881142504d0035601d1740046080ddc50008b88044086d813000190801208019db00d0cc800c0815fa3002b0c800401f41c00422cb9380008196408004c08000ad0800139561481006ecd487c00760803833002778801e528f9c0080080758b018d1c80a809e5c4001619d700002608100c10001fc809008041f901d7bc814808020110008ac82280575f40056743d38010803938800c6080026b3678c480280676ec004e08010031c878080240800095018fa880900801c4f001cf8802c08004fd00484081fe080d65500419c80a20809199001a808024a39468001c374a00003e0800acf0041b4801808002a501799c803a08001370eb260803008011ab01ab8081d60800d21651ecc83ea02e30000100800b930a29608060080332b00be2080120800a6f04500c80a2,
  0x39678000c08000c1014cd080c0379230003e0803feb0307f480b4130c2402026d4dd8017621303400300801c3300233c8106080078b005970802a02f12402a8082ede90000a4809008003fb080059300af05003c0800a6f0bb294801808aec010000bc801c08017e1024504803c01cd04001e080e983000258803219fbf4003c5bdf740054048824001ec5ab78007c1628a0000208004fd0c3f8c806c09d26400ba0ce390001eb5c25c001c01b3e40080080026500d78c80d672d9b0011408007bb0842888354285ae0000c08350800188c5728002c0802a8b0595c0801e0830ff10004ac801202486000ca023bbc0006080d06f0087c0801a541c3c0024080224b00e254820808000c108003b30192e5003c080024b0800a2100639d00020807dad00da7880060431b40004a7a3cc008008006d30ad1c4808a084cbbb0000708018080279d05c8608006,
  0x738e4016208001010101e8821e0d3e64034c080c8270002f480c60c7098000c14ce20006808095ad00277080340324d8002a0a9f36900000c8008480ae400661be588000c02d6a0006a21cdd40008080421f026c0c803c0801cf9002884807e0802329099268805a0800bcf01e6ec803008091c100066480ee401c58002c080002508000470a9781005408001f300ef7880060698bc003a4144f8004e08002dd04f52480e008020c3000a348094080a231003eac8140080065301ffdc80fc0802a2f009ee4802e08023c9002d008098080003508001a30887910250081d8910019b080bc08009efbf66d8804c14f7600060080d58b004c20809e758084007e080475d00041880c0266128005e08005ad01c89c80060809a750001e080b4061698000e081acef001da480100f2e2c00260800833005110802201e66c000608333bb000060809008052190049808026080963d000e9c80f49f786c0162,
  0x80001708000350c300100fc08143450007688060346248002a0801c8b005e7480080800af135c54c807e3fbdb8001cca2a50003e0b469400600802ab90804bc8048080863f009d0c801c087741900012c80620cdc8800ca1acfac0020080134900840481600558cc005605d548000a6f11ac0012082cbdb000630806808006f7004160827c174f98034c08001bb5c03d0806c6673f8003206dde4000408091d900732c804408176e3001454801c03cfb4000808011810014ec80a2080236b04c5b8804806eee8002a02d9bc006a08000470800377032a01001401ae78006408000d30e5fb0808c1ffd3801c00304c800063dfac400623a4a28001eb4f1e4003a080036d13927880020ac33400340c903c00440c0e1400160de3d80036080275f005f348002080015d080025100a899002209687c0014080568d001844802e1b79200162,
  0x800e27195398816807190801f64053540044043bd400a8082c8e700005c805206f900005408016071bca6880d20c822c01da6639000032080538f01d93c807c082b3e700045c80140844fe70000bc803a08099490027d8802a0804f7b018474805614cbb8002a080619d0120348082130fb001a608045e3000404830c3e2cfc00a20805639003e68803c10e83000dc080035b1194a88030080022d050a1880481444c8005408093b3003b40801408004ff0038088004080833f0091b08062180000d8aab4c80961bfb20019808145490000b0801e0805b1900e78c80286852fc002a0d6650000808016cf00ca00803c081808b0002c8801602826c004802e32c001a0800509008338800c01b080007c0803bb7014388806008008590020588020d4310801601989d8001808006df009cd880560bd62170000048154085434018608000a70495a8801a080005908000713c87650082,
  0x1e768000608006df6d16c480180806d25000e94802c10dcb4001ec369f80024080019100b500805a08014b702b36c800c080014b0e791480ea099b33b00002080dc3336a8000e080183700304c800a0b9658007e076f14002c0800427007a0c80b402836c002e2968e000140800407007528802806f198004e0800a7b00186c802a03f94800240808c8100a050802cb71838002e0801139014424800c073824000c0806a9300063c80900ffd8c000608000df06a32080241356780036130c8c003c080142f000f0c8044cf11d402e61e102000e0080571f021560819002d0c0018822ce500064041d4800443ddfe0001608006d9029004808a08046c700daa080a401b7e8004c0cffc000060800ce3001efc8024d197b4004408071c900479c80060815faf0000e88012080059502404c801c08000c70800161022255003037308c00f2,
  0x80305502cae4802408000bf01cc74803e0825e23000208803a082f05900005480ea080096b01d4f080925d5e3c02dc0805b4901174c80ae149f08056a080095f0c6bec80122aca40003639077c00107b2814000c0802027000b7c802a08015f7317b9880805ef2b8001849b89800760800295012ef48006080033d572ca080200800107086ce0800a695fdc0012c707e80054080146b1af280800608008c300476480180800139012dd480200819d870005e4802404eebc005e01fb00003c0800805009b8880120801475367ac480244ae02c003e080170f00136080220800fbb002e5c807808224870002ac82d608018a7043bc0802a0810213000b34806008770e30000fc800e080008908004bd05f211000c5d458800300800af30ef638800608022e500356c810052788c010e080017f021e708266037fcc0336080aa81007aa8802a0b08fc001c0800e6b55f08c801408073ab0123a4800c0316fc006a,
  0x49610008202d83401ac18c10c04b6ae17d801d490e360008e08010af02340c80ba083064f0000f08018093d20001a080930100116c803a144648001e474324000e0589a0011a080123707b1e480d00815eb3000fe4801a05b8f800465f6a9c0002089a76b00002880040800bcf9cc3c0800615f84c002c080103d0020b480042f5794005008006a103cd54802802b2fc004a0805cd7002950800ca81a08000643bd54002818f09c004803948c000c608d2402ae080217300c87882ec059700005413e43801d413551002f0091db1b000010803c08003b90089188024c2a410000408042850005e8805a0801795007f8c802008344f30005a4802e080025102ef688002088a2b10000f4800c0b4d4c000603935000162420dc0012080007f080045d0218410050b6f26000360b2e640004081f2c10001748018,
  0x4093a4006208090b9001d00801808003ad02e3d0800c0802b3d00c398805a02c684017a17e37000100752d00050080018500c7d0801026f2b0009c086488300016880a20755340050cb8e740010089ec3300009c800608001d30119e8801e08004d515a4ac801a080a3210098f880700800da309e80880444a38f00016614a84001208000ad036240806808096a90010f0806c080116901c288815a0800b5100fbdc835408045bb01451483ba3c96d80144083f3cb000540801808059d10003308002080cb53000394802401c174003c080090703f0d4803a0817d490009a88002a4d56c00121390d0007e082a5750003f48040080243d00600c80380802ac502f8f48030080ca4b00829480420ed82000100814d370000c080441ecdb8000c08000c7080025704e761001e099212d00001c803a08077ad000210801e08005570392ac807a08003f55f9d4080220813caf00350480500800337134f8c80280aedec003e,
  0x1cf3bc00240800727011a54801808efa400060800f4f004f50800e080352d0004cc800c08084f100206c80ea080035b15ae8880360800827004a8c80060804c6701c130816c080159b0032e882b203c06c04880802ec103869c8006cccb4800640827ebd00045080780809bdd000540803659d6b4000cd84794003e0efe40000c0800065080013711c63900722302b4000401a034008a13f6c8005c04b3b0000608001b100ecbc8010080844f00ea848042080c6cb0003c080900800b570119a08026080093501130c800c0802069001394808a3f2d380058080074b029ce8807a08016390011cc80240f85cc00ac08bad390000b4801405d2b40036030350000408079c9004278801e08000a70557dc803e0800a6f00901080de1b761c003008000a305ee5c8040080022d1082c480f808ab767000034808808006bb0c9c3c812208064930002f080ae0806f65001094801e0800d031b27c881e6262d740304,
  0x8024bb02b314801e02266800080810f51000b78801c0800c7301b6c080080727d0005e09c032100000c803c16fd940012777018005a0800cb906edfc80080697b40202080002b08000fb079531019a081f5470002cc806c01f34c015c080088303f04c80fc080027700682480c6080947b0024888070080004f06c138808c1e0d70003a062fc4009c81d52400a803593400260802e9d002878800408001510ea180801801ccb0005a080771b0026f4805408000ad014ea4812e080429700b408800a08016c300431480800824313000344801008406b70000fc801408001bb0b7f7c80a0631e840194026d4c011e0cd248003809630800a63bfa9c024e08385b10001408016cf0e1c004e15ae7800260fbf74004808010b106d3e4806c25c60c002e080094d001b188150080b633000528800e080205f000f9480a808ad73b00007c805208001670119888068082a0bb000c98800a,
  0x80410b000c84802cccfd5400a6503af0000e42829401420ab93002840801a871e24f881c608066eb000d2c801e111ba000620800427375e24810c0dedbc01be08001fd174ea88022080015b080031d022915000e08018d70068f880104819c8006001eb5800b41f61a0006008000c508000f1105ae100503c2f8000043d87f8005608010f136a894800c08003b900ee1c811408006ad07aadcc06608039830008c08034024918000208057af0292dc80461550e8000e0801e950f336481247c29b4002001adbc011808024d900e4b4839e02148800340a4b50002c080010f1d4a18800a027e94005408000b3022284804860e334009808031db0011ec8058080002f06dd1c804a080089f002ab8801e095adc000a02155800428e128c002008000835b3dd4807e0811923000ad8803408174070012c0805c08bc2f100005881b0080193115a8f880f605878c007c,
  0x32eb00001403455800900800b8d006cb8801c0af38000840eb9f8002608033a3005eac80a2080e83d001598804608014e304b714809e08011a53269608106081b99b000174802c0800d2d001184802e08001390406208012083cf8900008480080807b4f00094c801e08ceac100005080580811b55000e4080fc02e428002608098cf00061c8186080ffd9000310827608082b1004ff48018bd86e4049e064978006a08003df096924801208004d5d3d0a0801a1621c4004c08011d1006cfc80a20c207000080800b2d0039808004619bd80026619f2400b260358800121d0db40054080232f00392480060837e250002108048072060002a05fcac00121ff6f8000824636800240839ca30000b080043bca4800180800dc903a5788020080155f002168802e08023450dc5b4801e080051704a8808018080043f02949080245d6b28004e312dd400140801915005f748028,
  0x810645000e34804eaad04800506fb4680082080215f01c58480e60502a801da12d894026a31057000480800d3d152bc0802227438c0020591e2400120604a80114026b70000402dd08000c040470001e08004938d372c800c02db34003c0957f790000248078040e54002002eab4016e0805fe300084880043c6570008a65f76c000c08017e90031448042080085300d5c0813833f6f00012083e95d00003c805c06622c002ea4c598003236a38400662e7908003a0803d1901e06c800616bb580018db4f08000c080010f08002dd05c76100180d01d00006080003d03cbf480300800a81002484803c080dd6f00123c823c080036d17607481c0028a04007e02e7880036080c1e100042c801e1f3d1000060252cc001204d04000a20800b9b1089e48062081f93d000e98800c3ba4a00010,
  0x8ac6c01e807db0400b403ceec00760804c21020538801e080a931003b1c8092080903b008008805e0800a57024f0c8006080013dba7050809208060650005b480480ffca4000a08000b308002770a858900440801b4f0053208028080006ba52df0802a3cac5c002008004c100925c80b808002f50159fc80b00806f0d00055481b408004b111c5748014aa53ac000c897f040046089ebf3000048801e081023b00015c8014167474004e20c2b80142088c0810000248020080020baf9ffc81c218971001f20ecbdc004e8ec6f0001c0800d55031ea8803c08006fd63ffc0803636170400669c50e800189a7238018c15cb4000780800f1717f010802608004550a606c80421c0580003608a541b00003480a64d55d800182fedb8003c01a3a0007808015250a7550810208024d70c204c80f20800133080015b18c4a9009608774a90000bc800a0740580008080006502a00880ca,
  0x80a03900bb708030030250051c331cb800340800137a02f3080680800ab522b9a0801e08011470507ac801013e354001808018b30343d480120801127004230802a0307a4001e4e8be0002408032b7001338807208003d71c40dc80ba08026c30ce040800218907400162bc4d00014080036d04ce88801c56c490002084adb000180804d6500074080360808ad70004848184a96d3400e004866400ee0800bfb01221080c80c5fe001ba08ebde100002482ae08002c532a050824cccb40800360a2f7c000608013d9027340805e4400c4000601ec48000202a6d400820801867000e10801e53370c00661c9de800080803c0d0020a88004080151f0146d0800e062054004c080116f0633848054212034000c563a24028e08012b90024c08114080e46d0047b8802008012df001378800c9db94000060801fbb0ca7ec80c008afec02bc,
  0x8ac54700003c80900392f4006803ab2c02c808064a3000294802c01f2440006728878003a022af4007408004a302dfac80460555c0002c25f2980070080103f014e38803c08037a90035708036128ba4003c247dc4003208004eb011c0880060801c4f0e7af4800a080ff5b0009d880020804bf70009d480243ea764004201b868001c080136d120720803c078cd8002408009c703a9e0855a0800a63002d3481ec08001c9085a5c800a6741c0002c0a1bb8001c0879f00050046bb000160814ebb002874801a0804f190063108046080004914b284803e51ad68003c0899901000070803a039abc0012bc1bb800600802975041dd880a8080b39b000768800608045e300426c80020824d69000758803c080b311000a00802812e490005a080047f004524804a2abdc801021cd45c018408040a90274d4805423b8b4001217e8900050,
  0xdc224001a1fdf6000ac082166b0001c880020816a0b0005548112080006d637920800c06c9a8003008000ad019d28803608892a500002480e40803f7d01a43c80320846601000230830002e8d000040808dd300046880601eeb080020031d08001c0800709146a3080060802cdb000e6480060802d610a88b880020800f0702fc5c806437e77400080800751008a5c803a08007cf0c3228803608287230006e4802a7f16e801940800989016b80807e083232300068c8234080062300b9248174080121d0044d4802208092f300d7d0806c08000df0800269034ab900120850e2500003c80200806df70198ec801c0800aa917901c803c02556c001808036ad00159c807812d32c008a0298500006080248501b234800c080010f79b9cc80020800e87002188803008022870015b8807001d7a804c4080474d012e2080060be2d40034080008b11e6448096080006d08000a3189fc1000e0801655000e5c8004080b1650038c4802c0808a77000494801c,
  0x801f9d018e208030238c40000a01fdac006018c264002c08015291110948060a2491c0298082f893000abc80200805fbd000cbc800408020650798cc80305aa3a4002a0819eeb0003d8803c08003b90041d0809e09be22700001c80a00a27fe100000c85640d8e9400d854d86c003e080042d0051408066081c45100043c80120870f9300005080363fa7840006080138101a3d88054083a95b0004f080040801cb50488e8802c081e67d000dd0800a081d8cf00066c80486788f400186cecf400200851fcd0002bc805e081a02d000480800608010bb0269948098c0b9a4006c0382fc00180ac72c002e02c6a0005c0327980046080c18b0015e4829c4ab29400125a3ec000728a5d5c003c83527400480851ea700011c84501cd11400540802b55003724802a08098c900038880460a7d54007e08000251d3490803c0800c5f1508888014167e70005e,
  0x28ff4000a0800a970414c0800c08047a5001c6880240cf120000808001b105939080540801a3f0e37c880300806b93001ec8808a0800655010394806408000a308000bf016af503ae08235f70000f0826c0814155000118808e0889ec00380802975000b6c80180819097001bc4802e08015c50037e080600800a130017a080560973c40054302d6401da0800e8f45cde880420850d85000304800a0801a7d017c408026081209b0002b480a2081682b001550802e080b6a50001a4804808017630ccf6c802a0803cdf018930800e080020901a884804803311c001608001150d3d58804e50aec4011c0800139308ad480be515b9800369eee3c00480800c950194c4807808008e100263480841c002c02a8431e3403ca08cbeb500003080269d885c000407809c006c08011c301008c80080800c2f00dbec801804b7ac00b208035990011a080204baae00004be7358004208000fbbb970480126d54500008,
  0x8004630cd03c85020807f430013088012080acf9000744800e08b81e90000988010ab448800120835e6f000714802a25da00003c07ba98001206cfe4000c1ed6ec002a163218001208004bd013d1c804a08008ef0554c0801eb836c4001c064e6c005a08007c93c7c98801a28fc6400160800515003c788008dc0b28001e01ae34000a0800503095208803208030910005bc804c0804451004c8c803c3c554400140c9cbb5000004800408001a5051c2480c8080112d00202c8016080b43d000348801808057470007988090a36608002a0800295026a848096a5c378002c08012531ef9d0801008007bb59e6b080800801f970008f081ce083ebd50000dc81a2080001f08000ef0eb831004252b30c01fe083104b000750839804fd60005804c2f000f0748890000206565400303beccc0048080b90300028480420cfaa8005e0802a1d083a6c803632c370000e,
  0x80119b32b1dc80060803b810086a08014080214f03f66880840800b030176b0801e0803c5b00d084845a080134300ffc0810e080586d0126cc838465f9f4006844138c000655f04000100800025221820802007a420009403d24800020804a1d02618c801208018df0dc370801695de1c00080374ec002208603ef00009080381432a00012059c9c0016080210d075210801e0800be104266c80860800a9306d7d880062d50b4005a89be58001807ee380010080d0ab0001688012c1bb3400fc080050902d4ec801408016ed2d150480289b3034005a0c9bd0008008038cf02cdb0800c0800ffd002a088016166c44000266c7480036081093d0001ac80060a0ab00018159ec000240f9418004008019451969688066080094f28f80c80260800829b42f6080a618891c00440817fa50002b480c608000a30f6e00807208000830aa2ac81b6a47230026a,
  0x800301080045d00c971004605bcec002c827444004c10a64c001808015f700150c823cc0892400640800a7f004ca48230046654009403561c016ec221a0000e08001010820cc8034080c91700012c805a080041b0126d8801808064f9002bf8803c080042773a100802c0de57800c00537c8004e0803ec3000394801834802c00068f017000102cf55000960818c350004bc802608003290047388058a4c3880008080016f00b46880160c1ee4009001acc4001a276e38001e01c35401200cc2569000004825c04fe54012001fbe4005a08081a70022b082660867d5d00002c81c201d8000030081517f00022080f60808617007d5c8036082468003042dfd8003408004d500d080805a0e5a34000608030a90057c0802a0801c7300c95480080800779161374802208017330e87b8801e9cb49c005608005e711c750801008000b30e93108012,
  0x304440002931be0002a23eebc0046044f40002608017770012f4803a080005302d00080480800833006b70806009090bb000030803208014a1002e4c818a1bc528007e02283c00f00b4d44008c082b51300005c80960b1358001e045ecc0004080006508005950370d50002796bd0002408000970a25a880a80f113800060805c770003a480464b70e000080824cfb0000708084082ba45000088816c080128f076710803808011ab001840840660153c0042080026b3d9410802608022bd000c2c806a08001c108005ad009991006e080194900301c803660ae98003c0800f7f01585080340800c0b00dae8803e0802485108b5c813c08132400f20803a79037a50803a08005d5019ac4802441514c018c0819ecb0004ec80aa08026ef00f93881b00bb208003a080051b00ab5480080a8f640004080006d02dc0c801aaa9d3800ac0809d000444a43580096602ccc0006,
  0x54b1cc0014090e62f0000148040080020910461c801218a5f00026036de400542988dc00fa0897a8015ece4f9401d4088315500007480480caebc003a08002dd00cf608030080015d08001a3068881000c08724a9000048805a08001c10183fc803c08018a713398c807e080002908000bf0c144100500c0c20000a07c9bc003e080079d001db080300800139026f3082a0764210003003c71000960804c2d0011b48016a63a8800180805a770002e88072080025f00f41480540809d3d0012cc800c612684007e0800139080020902fe69002c0809ce3000df0801c08003a10800407004609001e080161b04fa1c80484b084c001e040230004e08058550023f4800208010f1000d908060080008908000e90ec27101c208079d90094348244566c4c0230959ffc0034c954fc002020c2ac00220802d71033738807808005c93ece088114080065300b88080c2080a65100040c802a08008157348a88072080eb810001b48010,
  0x8004e109b7d880d408060d900391080be376a4c02a60802911000fd880203c0d5800400800b89024618800ea79ccc0042080c27d0034e8803c080fa130012d0807011de10004a181f9400066abfd0003008010af002e30801e0802923002bf48034081244f0001a4803e085b5bb000110806a080d12d000a2c80664254f0015803a7e000ae080017b515aac80520b5860001e08006530e417480320800067596000801c0800065190ab88084080108517c640832c080993d004b9880b40800e1d04d900831e08001c108001c9016275003a0783f0007e08261df000084806010854c0008080115900257c802e0804f7500f228809c35b8300018081bb9f0018c0800e08088d30007b48022080955d011220802404e3a800360802e1f00051c80a208075fb018d3880180515580038088cd13000038802808000d308000fb0118090006d5d7ac014c0801b73012ff4807e08008bf16c5e881d21a4abc006008003770cac74803c,
  0x802b3d00123c815801d35c004c08028bb0594e4802608024d90009e880e20928d4001814b6d40050080224f00451480766d819800b6081b1810000bc80ac080125f05ce5c821c52fa7c02400800b03011ae48002080178d02eb888006b1190400420e09380012080c29300412c8034a83ef4008a0801d7d04066880380adc980024081531d002200800608092ad000c1c80180801543026e048058080b64700018c802627f808004608000ad080028701faf500981b2d14003a08001e73e26c8800c0801c0903cd80801e0802a8300d1ac80aa08019a3000970810008000c555daf0801a0801f4b001a9c803612bbd00018080071f16a7a0804e093544001808a4c2300004c801806a36c002404e574004e08001f70c64c0802a080063d00990480540800a97007a2c80060846535000358801202021c04241554e400600831cd50000e48018080268102ad7480141038c4000c08020770609a480b2,
  0x3c564000c0810079002964805008450b90002148012052b98005a08325b7000334801608aa32d000018806208015910022248072cc63a000cc020b7801aa080adff001c2487200877dc00480391fc00043d308c003c081c439001bfc80120803ab70018c08002072f2c0010223404009608006f100a9b080300801a17237e10801808bf8a3000060800c080220f003258802408002f90697808014b793c8000408001af0aa610808a08003b900c27c800c080276d0405b4800804a9bc00241d5774005a01ed78005201ffa400720903f0003222b22c002413a524000411777400260630d0001c0812b8002a080015d0363cc8096081d9ab0006d88002080045501328c802840c23c00080654ec00341cee9400126165a8003e08187d9000cec806a4ffa8800020874ff500002c802e08001fd513378814a08258950000cc8114,
  0x23330002a11837c00be0800f292596e0806808000b302bb70812601f19c00340a07c4008603f0d0007c080c317008238804e08003596094ec805c311534001c4b5fdc000c08001910753248008080055100616c802a08009eb0268d0803a0805921009f24806e0800115090c40801608007e128002c8006025428005a080263b00a86c821c3e26ec04560800397019b3080020348140030514bd40004080092b5164448062080348b0008c080040800833009eb8815008068c5000ac880980800a310021588028080b04b003528800c039000004408001190800151020cf9002a1c552c005a08003f50544f0801e080ebab0005fc80281091dc003202f38000580800a8b0711f0803e246c0400ae027c38000c0800755017b6080040801807006ee8806808002c5009e08800401da000020919cc0004208d1e3100006480160800949002910803808005bf2060608036082c0230002a48058,
  0x63d5c003c08032cb00093c8018b1cffc003208019ed19b9b88114080389904ee50816e02105c03823855f0008408036350035e88048080254b00328880ce080f0f7000c6480700a125c0104080013356efdc800a08002810113a08020081bdf7001660800a08003d7a66b6c801e080043f0075908074080028701d0c88034159b40000c0808c6f0005e8807a51ad2c00103bd0e400087c26c4006035f524005e080a6910004988180020fe8000608011a53f02048032390bd8005e39cf0c005c0657bc00301c9624001e0a19f0b00000880fa02361c013e08550f100007880200800a970ae598801608004cd6bd894803c0817ed9000c248062080430700da50803c276d7800a2080631d01691c808a08020ef046de0806408079250087a88008029108001c06b1300060188cd0001a02554402aca27e7c023469c5cc002208003f501b8888014,
  0x800fef0078b48030712f2c0024351fe4004208000e996591080540b2f38001a64003c00220838669000510806008001c1323bb0801208029210be47c804a13d0c80210036b7802f20a78a400060800463007d28802608010fd05fc148022080046939a848800816c6780022241494001e080013d07aec8801a02d0dc0046082cf870000788012031854002a3266d0000c080003d080004f3b5f69002008054410281088022224f4c04e8080236b0012648078081f8c001208372c50002508016ab0f24006208004bd0100c0801c0801d3900bec8803c07bed00048080496d034980806e080794b00cd0c8016080ba79000b58800e086774700005c8034052a94005a01cd40000c0e5b48003e070b14003612ea4000280800a130aad90809c0ec5f800c2080271900737c81260803cdf0003c880760800c253b4264800c9e8bcc00120db9c000ae,
  0x38b034001e03a928000a18228c000c0800517031f748066aef660002610000354a4494801c080179f005a54800608096a70003908062080006131542480ac09ebe0300000c820693b108002a07fc64063608b08d500003880062fecfc01200804cfd00fddc801e080ed790002e0802e64290c003608a4909000018803820fd68001c2502900024bc66e8005a237c6c000c08014a10215ac80021fcc180006087e8f300007c80480800b6f10b5448064081b2570004ec800c084d74004e08013eb01fa40800808020b9006c10807c08126ad000a08805a0802f4b0009e48006093629d000018801e08745f30000848020080074b005cbc803417d78c01829b33b0020a6bcaec00340806cf50051e4801a56962000100324c000320800167080018d0acc3d00361a8090001012dcb0001808008f515f1e0804245f8c4005407c5b400060800ae701fa588006,
  0x800511390cb0801e6fcc14001c0800a3d033a5c80980801b31169f54801c08052db0023ac800e080105118e668808a080011509f43480d208002dd232b20801c084e74f00031881ee080d70b0001b4818c0800337356f44801601c54804b008000a7033e28802a08001f707c80c80b446185c000808010c15248c480300810a8f0023a4804808001e71082cc8022080011909f918801477f78000b86c2c700006080266502bdc4805a0814c8d000330801408168530014488024080371b0325a0803a08039dd05fa0c8038178a3c003a0804b31006d6880385cb798002408251810000d080100e2ef0002a080392500054c800c08029f30005c4804234a1c0003603a52400f656ffb801da084ce4016e0800a813bbfc8818888280801b6ac1ee4010e084a45f00014080ca69a9bc00bc0813db3000ba480a8080041900af2480a00802dd30043a480180443dc00320359f0001c08012c12014f88062,
  0x80004f08005fb0485bd002a086e689000038801c08053990020d0803e1043a4001604a1d8001e04f37400a40f96ac002808028db0344ac8038526ef4003c0ab3bc00222b7088002408232e7000a8080140351580024080032b01f4f0801208081a7000d9c804827176c00043a010400120800db75265308050080fa25002b90808408a5dc90000b880240802443004c408012081895b0000c4800c089d5d9000064801e08003370326188028080345700061880020800259017bdc80760800f4f02cbc8803e2e0bf401ec18add4008a099c2005da226d340014082317f0001f4802208001a5048f00800e408d0c0070080786d0002948078033234002c02504c0042855c2800360800fbb3938ec80361317a00022a1460c002a080058100529880060800137022ac48012109a88007a08099fb0081ec802208002e313a4608072b208fc000608000fb210ab080b0,
  0x24fb800640808b9300a320805c082e5cd0003f880120800dff0010f480528c7720001208003970044ac808c273ddc0078261344006c02170c00542608fc000c8b6d6c00060802ff90016d08154080002908000d357bc29011c08002f900adf08006080092b219a1c8046b6e338000816dab802be0807187005dd484960868d25000060800608018b90bb92c8020080062b0071a4800a080008927e4c080387ec49000042234580056185d4c0018080003d07684c80ba076b980066050014000c0e26b4002463e44c001e080993b00bad08018ab1f60006408001a3047d48806609b8bc001e081debd00009080140803f67001ac880103f8478002a5f181c00f00803d1f00492c800c085866d0000cc800808048790007dc80160285c0007e080cd670004ec805a08008db0370508020080a421001b1080c40801c81015198832408005d577b800858e080009702becc8074,
  0x80f425001044800645c0f000300800c3100c2708024080187f01b2588066080085900b61c803c0aa67c001ea2b95800300811eed0002b88020d56cb800361d620c0010086f41500003c80fe0800e7542ef80829e046194008c081a8e10005ec8058080346300d7f4804201b1f800c89e682800a60aadcc0300080ce93008d9c8114080207d05c25c800e04cd78004cc8b8c000180997b0002a080027707200c805019e9dc00180254bc008408005650029a4801c03f3b4004a0802b31007528806c07bd400108080083300bab0806419a148002c080080f02bff0800a080029502a5ac800e08001151eb3e08058080b069000690802007a230017408073ab015d7880d008009f5005b0880c80823ff9000ff8833a11f55c020a080055d035250812235ad54000408004c105f364804e499a88000c3101700054b58b88001e08084830006848002,
  0x8001f308002650318110034080013900c198801808000f10251288018338ef8006068e488002c024f700034083fd99000438802608002e7701ca4808eda6880008403fd08003c065a00003027d260036e0a2e9c032e0656e800660808be10019bc80e6080f60700331080f00808d0d000650801002ffd0002055cf10006ada00f4000e0672e0003cc48cf8001c0800071080021d1f88d10002130a6c006008005c93492dc8004058d9400e60abb780016035de4011408002570113dc804402cf5c002e080a04f006a20801808006650042f080360289d400d40800d13003a4c82340456d4021602cf18043e9cdb2c000c0801acf163b2c807809484e7000014801c086daef00006c8074080079f151024805e5a4bd8002402f6a0001e0800a3900723c801a0841f1100023080a0080037330fb10800c4f2648003201ad1c004c,
  0x80188f00120c808c34c22c00d6080094f0dfc988404097fd4300001080162449140060087f8a900003c803c08046cf00038480080805fe30042d48018080069d00c0148006029a200042bd4fb400040800599003d7480780bf214007e082642f000108801208496cd0004448048028d1c00540800259080026b006e4d00c008522d700021c804408014e30014848084837304005e080098f047ac0802c08000fb159bf8801008a6780044080d0210001c0805a06bee402c2051eb8002c35e57000b2080103f4a4264804a0803c5b005e48806008b562500002880300801fe1072f68804c0806731004500806c08000c17f3b7880380834327000568806a32046c001805c55c00320808785001610806a07430400aa0800dd313b268812671770c028e0807d530004c080e40800119080013302d759002808001b11c4418800c0801ca50430b0806608008cb0105848014314c44000608ce10002808013190b87408008,
  0x804997044518816e2a25b404320802a0100533880be33ccfc0092080290305e64880e2080003508001bb28980d008a08000ad080011517b801000608f11950000248068080d489000c34801c080010f08004a3018985000204a2e80006080116f02a49c82280803079000f6480160788a0006012666000380804b1f000b30801e041d1400100aaab4000c086d3c004e0807bd300cc60800e43c864002812488400b00805ad3002594807c072edc001e08000a707b1e0805a0800dab05415c8024080009508001391426d500783c459c013a902440050401edb800ea59733400342c9ab4004e05dae0008a08005b301827c801e0803c890089d0800c08006bb052c0880300800043dbd878803e0801849000ac4800a0c34c8002008003f5033578800408016d90c48c0801e143574000c18000135f95ec800e7cacf000723876bc00b408006070c9f4480480b61d401ba080e9a10013808012,
  0x4884f4003c0aab64004653e6e0006013e720003c088d2800ae08004fd01403480260a910000a21cec94003008005a7483d8481f24236b80004080067f3686d080440ca32800047801200036b06d9c000e0806ffd000a1880480803b9f004c28800a0800b1100366c810a08639230000a082f80f31b0009646dcdc00442f94c401180809e87000984803808001eb00b344802e05af0000a22d0864001a08003f1270b088022c0acd400ba0835f9f00009081b001e690003e08029a7001564801e08146f50001a880483bd74801480800d4f026da880780800065080007133b3e900bc081dd000d0099630000e754204001c0826beb00029480aa546028000a080658f000f3c81380809da900168c801290d44000b6532bac004e080218500da48801c080033d01aa0080680800527038290800a0801b830018e4801219bc480020,
  0x90fce400500803d2d00eb5480120803143001bd081f602b29c00f63b38f801fa0803263057c44808208001d3117fc08176080416b00388c800605c318006c0b0330002e82f554000c0916a8f00003c800849eeec0010081639900318c802c0802a83050a74801608038dd0621d8803c080017b02e590800c027fa8001208009893d04dc807208016b5294cf0801a08004bd00349480fc08018e50e6f848256082462900052880440800d0f02d590819208003a914792c84681d2a0c00900844deb00004480285c69640002080127d001da880063a226c0016103110004208000fb080041b00e4b500140800527044284801855d1f400c40802cdb009dec801805fc34000608058f9001fb0807e049bcc0006080079f0090d88012061e24000c08009770030fc802a11b69800de11ada400081ab3ac00ee080794b0002d081fe08003ad04ffec81b2148cd0008809bbe0003e,
  0x804337004e48800280bb2c001e0804fcf001bc8803c0802fe7000860800c0801297000e188012080521300031c80a2080060d00c160805a0804327038c7480220bbb780032084ef5b00005c802a02ce70039a093a74900000c804416c1b4034208009d945287080587e738000480ae810001a0801b4712479c800a080273500061880bc075d10000a051c9c001e0803e090017a08092089523300004c80126323f800881bff4800600800aa9117798803814b298003a270e1c007e4bd6c8003205c89c002251f0c0000627d8fc000e0fab88002a13e944002a02bfd0002ece4264000e0cccc8003c0809a1b00b480803c08062e9016588800a10617c0030b4cc9c00ae0806fbb001818809608020a100303c806808005f30c15c480340800095080024b030e1d002a0801247275b808050aacfe0002a2534e40006080029502788083d6,
  0x42ae800161218540090177b94002c0e65f4003402397c0078080010f04c08c837e08003f17afeb0806e082021b0007dc800a1e1d400020081cd41000a00802a1e66a40028080006590639c8026082ff0006c0819b800060800ad9383c5c80280a881c0018021f9c005019e9f4003c0800eef00298c846c01e834000c08039bb0366548032080c2530013c0804c0805b1902281880181d1ee8008ccb43e0001224bbac001810000891ec40c801e8f6c500018081595b0001a0807008000df08002a5010a4100780bb530007a085431f0001dc802a080380b000f8880823a506c010208000d3156d8081102bcba0004e080a52b007d2c803c02753c005a49b7780082072f3c003e08008210398a880b2d8a3a4000c2738340012a15a58001e0800347013c5c8066080730d00e25080b4087f1800b4082a7b70000608024,
  0x2dabd8000608001d300b3c480720804a23001548804e5e989c0222080161900dfc883cc0811db50001e080680ac1f0002840aa0000240800c5b0df9f8802c080042d0bee2080d6518ea4003e0800b5100b4c880b208003a1080051b0089ad008633b818002408015972e7180802e05ab1c006e01eff8001c54c1b000260366dc006608019790013b880240912bcb000010800608080a500061480542e208c0070080006b1a016c802611ced002161b195402a0081289b0004b48042081e7570019a08162082686700016c801e08002870266208028068190001208065a500138c805608008330176c08040080157d238a40800603ecf400c00800511003e1c800c080021d02c7b480300ec9dc002a080271705182880f2180000da7a8ec807e140348026438704001b608203c001608021410014888048080471700928880180802dc70b09e880180801d7b00c228801e0f651c00aa,
  0x8002830e406080aa080645d00055c800c0425d4001c0800d13004f448012291be8003c080002b22f560804a0805e31000afc808209c8e800600800e7d00250880f20801df907c7ec81b008005db0a58148018080038f0250c4805e080016f08004cd0248590024371970003e01f964002808004bd57482480300800f4f132d5c803e02ebf80036080b6d700430c8018019eac000a0800095041c888006019f5c007206f1c800182ee3a8004e0819b9700099c828a0d3d38035a08035e701e70c80ac080001f0800025144f9d002a0225a800085691b800580801675010638800c0800a6f0020d0806c08150b9000648802a3623c4002c04166c0024256034008402d254001c3855cc0008087b70700002c800a080045513e3c0801e05a87c000c081dd2300012c8096353f400020080033b198880822e05558c00a00800923010c5c809e0801ad70051f880060801475000ca4800a,
  0x86bcad0001d880c60805f99000a04800c6b0eb400040fb67c000602a0f0005411fa780068080078b0034e88010080023b01de68803e219184000407e3540026066bf8003c0818e210002b0806a2b7e8c00480800083b8250480c005c3ac02f48c034c01860816ef500049880d4080544902d05080280ade8000fc08005170067088294080024100c2a0802612de64003008009c70018bc80060804e3d024898801203e8ac0066080049300a498804e5d2a1c003043b8a400460800eb10ab9f0802c0f0058009a03b97c0018d66cd401c4080f635000cf4801208013d9007f488042a7cdc400180802593000cc4800a080017b01e9008014bbd4b800160803a51001bb480440801fe106d6cc803c125c9c01d8082425f000b4c824e0717200010080000b17124080628de894000c080808d01778c801ed0abd8009608006dfb7f05c808e,
  0x80881f0006d88044cb8840000a02abc400065df1200068080315d0089b08082080046906eed480060803f5f027e40800c086e98004e0801c8b0108fc800e0804289000b30859408004bd080051b00363900041580400078082262700045080060804b4300bf04803c2fc84400e4930eac000e032108003c1909d0007e0800eb101234480c44f9104009e08055a9001af081320b4bec002e0801d350041d08024080b65f00bb08800c049d1000060804a1d00072c802a080073700933080485b3b600012af13c400327e4bb8001c08006fb014ee08006088164f00006c8018dcea5c00740511b4003a08039af0103988002059534002e0261d800e60806c5b004ed482500800b89010a1c814608144c10022f0833a0800d790cbb5c81dc95e7b4000a0496b0000c08011154e583880240800a1f0077d0802a90d83c0014080183b21c334801e0824d070001188018,
  0x802665026558801e08000e301d8ac81806a80f4000c080048115b8dc85ac08a8fc00300800a63404b2480340a71e4005657b0d8005208000b508002d705f0dd002a0210f0000c08028bd020bf8801208003295fa9fc808009a0519000014805e080a7b90022c880381000101040538800c080059300d6f0806a0b34e4007a3afe08003c0801669095ab0802804efc0000c08001cd0c5478800263715400060800371054e98809a080051515998480722cb68000024cb5bc003408006fd01599c80320800dc71fdff080b208003f59671ac808008057e50006d4805e10677000bc0a09d8003a080800f01410c81f80800f6724b34c8026081495f0001b880a808083ed009ab884b09515d801327b4b2c0010080096b020bd48008080100300d09c803c193bdc0022582408000c454fb00054344d780066080015d032e74805008041330079f481a41533bc00a0080380b02574c8036,
  0x80024b06e794803a080064d014ac0801e080678100885c801e0803ec300f3a8804826c208011c1a890000300802bf9001ba0804804fdb0001e080677900e20c802e0800f59002058803e0806d73001afc802808011ab01785c803808000bf08002cf014cd5000608000a305ce10804e78be240030080084110c034805414ef6c003607352000f62c9eb400224b7470010a0805f65006a8480600800a6f008d7c806c0800053080014b10bd550036080166d006a4886460800071759d8c801ace172800762c943c006662a1e0006008006111d0a60801e08040a301a8ec807a0801eef158f908042080062300a55c8036b28f80002808007eb095730800c576828003c08049e7002e20804e0800f170013a48008727874005208008bd008eb0800c1afe08009c08007c966b700806e01c37c00400812f8f000eac804e025a8800480bb8d8001408018850e06b0801c08000954845d880380f56380060,
  0x80011b058398803808001c91196f88004080570b003c90801e4c92b40006080179b08815880083a4c0800041c7f10003c0834e010000a8805a08092d50003b4805a0801da5000b70805c0333f8003c080013d061b80807801b41000d0038490076a080013901f5048046080007108001b10485d1407808000f108003e5011ee1000c07c008001a5bc064001e14825800240801c450019908078080a649002320806a1e5f640062243fe80046082b20b0001148024081d18b0002c4804e0818d7300217880420800d03432b4c801e08020e7002b388002084b8d100008c803c08001af080026501dac500360803ebd0090508018138a00000614656c004008004bd0244ec800c080075500300c8030080c577000504808c081713100196c803608c88808aa08002c5007cec80e40801f75002a9c8002081898b001888801c084261f000060802c0801cf301fad880120801b4f024644800c084a5990001c4802801c7c400262462b0001e,
  0x23c2b000020826f0300097c808a08009fd015658807c473280002c064b8800647871a001440800d850b32f8800808007f7ba402880640800259090600800e01b104003661d798009c0808eb10119c0803c0802a730b72488006289b6400300800aab04e13481240aaeec0278080bf8d000254807e0a12a800480804e17001388805a02aa1c019808114b900034481c2080160906fc1080100800f4704b750802408000bf077628800e0808d2900025c800a08004a92434688008baffe80058080051700b2988008080d375000278802201b03c00300fe4fc0018080137b0209ac8012096a02d000030807809c4e000b6118d54003a0805989013e00800635b8cc00a27eb850019e0866bbf00024c80c8055f1c0526080285b009d388186080616f00363c80080a828c00cc08554cb0000ac80120448c0001ed2cacc00245c8714003c01da34002e,
  0x28150003008002f90068b080400535b000062cc0f400480785c4009c08001010e92a48024080735b00033c802408036b900297c80c0c2ed9400ce20533001d2045b4c000e1d4350000608003130a669c803002359c00e4081ac5f0001cc800a07e4c80030b19918006e0b7dafd00000480a6381c00012811bed0023411f4e8004c080132d000e10805a08019fd002814800c05a2dc000c4a988c003c0800c7300413480260806157001378815c08100fd004e7080580be560001a294584000a08006d94ca05880860806d31008924801008002590083ac80e044a694000c08097b100067c80342c30c400060800c41003420803c02d048002a080b1f1000474804a080fe4b000380807c03b4d800ae080003d080031304bb3501040801f7b005324828c080205101008c822e07101000b40800251080028301c8d9002408eb000126080b90300018c8012,
  0x806dcf01c11c8032161e700052080029505c01c802014725c0066080041900c280801e080068318d934800a62f37000320801c99109d6c8010080194915606c80120495a80072516a5c0002052960000a081978300138c805008001df02cc5c80948be42c007409382400ea080563301cb588088096a92d000018814008013450432b8800601e1b4010007911c002c08504bb00004480940803b5902c3dc803e081633300029080400b3730000c0800829013b788014089cb0001eda44540022aa9a300024080326b005b68805a063b6400e611ffa802ca080008b08001910355f5025e080136d0014c881de45444c00660814f450000f0801408006b90544e880460680c4003eab4b2000b2080151f039ef48126080013303dc508006098db4003e0801c13014ff88030080004908000c710f1a9002208001d3984fe4804e17d198007a084dc7500013480dc08003351be1cc8026,
  0x1113a8009286faec000a080017f4c50908014080009508000e93e0919007601b534002408003c708003fb004c5d000608000534ea728808c08293bd000550806408001f39ef95880200804d0500cc98801c0800d87439ef0800c02d8880062080074f694eac8112080e66f0003308542080152b07745c8046080011501a5e08008bca9700070084e30b0000f0802a086035900006c806208023f9005578800c07d300003a8869a4003c0800b7b025b0c801402e5f400460823bab0001e08018801db0002c0803745004328800a0833f400480810607001464800e09e1f8000608077a700044c801c093096700000c80a292c61000082ee680004c05d82800e008561250001e880f408002dd1431c080604b228000600803139006e4080e00800925d02b0080100801a050886e08042100574d00065480020801e2b0522088064b8bf3000ce080c029002be48060080314300110c803a08003d70150c082420800af11adfc48454,
  0x80883d0006d0801e495dc4011a0801d6913e4a080040801aad0836288032790c04005e08009e349246880244f21b00006052f2c0056032a2800480a9688001e0534a4003c0804859003254806c0803e0f048bfc801808848d50000348012084042d000058802408388af00008080641b4e4803f8080bd670018c881f809d85801f0c3b688000ea2377c00361399f00012159ba401ec080110b04a80c80a60bbcf80002220b640046163ed800086040d8001627c9b4002652b2300004085a22d0002e880780806b9f000eb8800c080e851001b00805408019db00ea1880aa0801b65000a0480049e6ebc00425d83b800380f47f8037e08001af00847c819e04f070033629b1240042080333504a7e080400811c170008a080060800b030f4074807a08001d300932080060812f7900375480ca080178d003fc0808a080d8f50004148042,
  0x8008bf003dd4809c0800eb723c27481ec082bbe5000114808a0543a806180b1a0800080a3988005a3b255c00340b3484004ea2f090007404197800241351a0002208015830a4304801a0fabb800a20800295033304805a0857401000250808a222fa400520808bbb0006a8800c0800fd9574b6081f808007c90f51f0804a391abc000c01fad400360882abd0000b8802e14aa5c000e080003b080062305312100060807c69005804802409d1fc0070173c9400e6080599f0093a0804e0801d8701ad4c8028080de7d00030c802c080354100cb8c80282f109c021619662003a8068d9000080800f0b006100803001d1a0000c08011d10082e88006083097d00013c810608002a5016350803c080007f024f1882be050a0c00560801a21010d90802852d580001a083f3470005848018a5a44400040481ec00380839d6d00005c805208000a332dc008098,
  0xc4515000380844321000080804c0800061074748801e08888ef00003c804808004ff049cec8006086b13d000090805c080048b00471880040802e5b002f7080260812c770001dc82040b42fc003c08004bd014ad4808e01b738001408059bd02fbc08690031f60000a0e8e5400c80bda4c003c0ba2d400040800287024d148006035d90000e021d3c001cacfbe4000803b5c40064070c74000c0da40c0042080010d1b3378801e0b88540060080002512d86c80121eb9b80038080019108002dd01bad900343923d0001811340000a8080082900a7708048080011902fd60803c79f0c8008608008f5671c0c802402a59c00720800cb902baf0805409e7dc50000088030080013da2b72880360c994ad0000048064451e3c00240801bd700452480840fc7bc010208000a72d186080f0080002b08e800808c0cadc8000408c8bcd000060802601f5bc0034,
  0x80141b01dfe0803c0809efb000188801c2b24b0002c0801aa700396880105cc538006e08266f300015480fa037938037408009eb005a4080240936e800700316f80014080121d002330804e4b52940082080610005008006414dd0508004080a58b001998801808130af002f28804a0683a402e6080050902d3d8806c1d06400008172e10001808000e308002690161810006a29b44001c08006fd002b44804a0808c5d006418800a08000ad080026b022915003e32c0c8001e080183b006c2c80a808001150800185074fbd00103e8914005408015c50185f48032080b1dd0001a0804c04ef1800904d08680006080259f00bd3c808c080033b08004930097ad01120340e001dcb85f6804f6b77b9c012809c794004202feb8003c0950b0008e05c16c000c8cf5d4000808d1f9b000074803a0800049229188807a0800623042e848030272734003447bdf40006,
  0x2e3b00026080aef500417480a60c6b580050080316704f798809079e3c800ca08019310a6dc4817c58b2a40136080004f0800095135421001821c270000e4e0e8c0004080058f00bd548006080013901368080961f26cc0036080065b14b878800c08030cb063e10823608012b500547483a6080811d001458801808012d10b677880240800bdd0047a0802c080754d0016d8802208051cb03042c8002033a000090080622701cae0800a3fd83c005608447bb0004a080545ac68800c4068bb0002608001b7009794800c08076030063ac801cb54de400240994d5900000c80680806a75008dc4805a18e648029ebce41c003c026244016e3dd748002a033dec004a08555000d821bce0003a080433700149481b008030ef0075e4833608051110006608038080139f01217080060d15340042084320d0004608058038790004286a9cc00146b08340012,
  0x80013d0325e08006081acdd00018c80a489488400fa0800059374d488042080392500237c801209a7700038080033d00f340802a842ccc0018d4485c00880816fa5000924807808e04402d8080b6570001dc80068c3600004e1650c400062dc2a800463f87b40036bbb8a0002608000ef09f4fc801c08000890c0f548018083f6130005348066080015d0229e0805008005b351a6c0800a08076f1013ee48054080bd6b00464480ae15d278056a03885c000e08000f121848880660278b4004203095800e40810e49000220806aa5eae4002409ee4400360805a9d01db38804408035d5041a70801c055848003c064aa002d2080159700ae14801e08001a3080024b0afa81002a24fc7c00044e065400020cca60001c08c33ad000018800e02bcac009411736c00140800aed00436c802a15df18013e08039b30017d4803c2b71f40082,
  0x8001f718543c839817b46c006627138800aeb148ac000c0801c8d01a48c8076293a18002408033cb003c60803004f500005a080184d28cbcc80140808843006c0480243e61a400ca08017b90f66a8808c0725b0000a8c26d400e005654c00060856ab5000050800a0800035052d6480720800abd7ee29880722265540006080013308004cf028729003608dabc001e0800971039240803e0800e0900cbd4804808501bf0003c480de08006832d623881c8080151f00b7e8835a027e2c01860812811000658802e0a1358300000c8018080e84f0002f4802a0ac0f801d0080121f0013b8804e0803001000844800a08019ab142e48800c03ee2000540800d8b0019f8800c6f1260004805c2500048080181d0055808006085cd9700012c800c0802cb300f7a480260800a63049bb080760db444003c4477a4003c0801aa70012e4800610cb4800540800823018a8080e66d358c000a,
  0x807dcb00125c8028056874001e084638d0000f0802cac10f8004cc2e7a000120cb2740002086de59000028801c0800b030018c0807e080023331e3248014db1664002402c95c017a9fc1a00034080002908002ab096bb900960802a1d002b5c8018134bd4004e6f3c0003bc2ff108016e05af34001206ff980058081719d002aa8802c09ae800024080a8290002f880340811bc9003f30802a0801ec700a0bc806c080305b006abc802a716d90001a0802051057f1c807c0800c110058a4806003dbe400120804613000fc0805a569b5c001a08007cf7669a88064a335f0003c0808369000858800608011e700b0f4806e0804ffd01b350800408a1c801022f0d6c00201341a40144d98efc00400800f0b056db4804e080127d0021c080840801a2f02392880120800b1122fc2c81fe087794100007880a8871488004a021af4001008000df027bc48108,
  0x81dc510005c480b65356b8003c08030fd0074808030080b7ef002aa0805a08009a3102e3c8006080e92d0001a0806a08020690024848006cf0a80005008020b9020c6080160801a2d0126fc8122080252705a49082f810f080018808000a747a55080880802dc50005a080147f889803ac084ec590001e080c2033a64002811f75400560aee2000527ba34400420830503000378801e080cf610001d480140807ef1000a248006052b280010747a9800140800e35071980801808007cd35ef10803003a810001c0a1fb8002a9ae92400d20800133080015d13d641000608001b7015954805a080092f06330080c0080005357fa808062080032916cbec823a081c6f7000278845664e0dc016e0dc1c0013e1779a4004e1427d8001c1b6870003c080427301405880241508d0001e023484003c080341900354c80180a00d4008404232400020c2cc00012,
  0x80e2d30004e081f2080286700425480668ef5f000082685e0003c08001b7017728800c0805917000350801e184d24000c265384000408667a9000024804a1be260006c0800dd508a0e880400800f4d03c64880303725b8002a58ad2400b008225550001f4801e25dca8000c080aca90001608048080110500193080ee08004d53fb7848282080b5df003b70801e08008ad03117c803201cb700054080f115000bf8800608028d900065c80cc01bed400780800cb501873c808208fa14100003080c284242c011a0862e8018a0eb2cc0104080082302ac9480600943e4003a08008e9462f78807e0f0f24001a2fe588001008010390ba6a8800c089a16300006080aa08852a90000c48070080010f09b6dc80ec212014030a0809e3b001380809615294c005408000fb080019101f1dd001e08001070100b0805a080cd3f0067bc805625aa700006080483d0014fc804c52dc1c0084,
  0x70e960001a1d437c00e4198914002806fb34007208054110033f0816a0858c2b000034826a0802c870281c8838a1e1bd40042080038b161f30802e151b0c005009bd5c0046080010d08002090720d900020926d2d00001c803a0801efd1823108036080026b08002f900a46500720839839000060803208010250751548010080006b04902c804a2ff798001608105cd001284805a08003cb12b8f8801e0813f2b0023dc802a90b778007a3ecabc002e0807b2b002148802a0b79cc006c0805bc90004ec80180808a85000c0c801e08324c50000908006299d840026045e780004080253101f4d080f05033d000143a80e80358346ba800180800665010a588264082c23f000a20801801d850002408ce57b000018802c8269d000ac165828004a08017f50046048046080050b07b0a8805ad0244400088a6b54002a0800d6921500080127f6f5400069fcfb000b8,
  0xfbbd40008080023302261c801c080006554f7a4800208e1847000070800610795c01007d097c001208011e733a620801439a6b8001608d3b3b000054800e08164a70027d080540801999000d5880280803e63000948800801baa800222df27c008a080058f01803080840806c73012c48833e0237a4001c067af4001209c9f000180de600005a0801e4d051abc80062dce4000b608260f5000a4c80061da028002e08b64400060800223043da0803203307c000c02dd040006255e4800340800a1f07d190807a08003773a3804801e090977d00004080fa2d5bd4023a1b4ed800c8260ca8005a0900c6f00004c808a0801ba7005780806408003970352c88008addb4801260800985009e8c813608025d901ff508044041708001c080543b006210802a080040f05d3cc80960800de5366ff0807a0807f63000f74801c0801229000f3c806206c4c00010,
  0x10d69400120800313080043f0049210032080013d01fb94803008025f70321948034080006b0ba504800e0516380064afa1f000080ea440009408366e3000078801477d67001ec080a3790007e8802a08005770381f48762080a057000b8080120809e53002eac803a02488800364d6ed4000807d7d400c408003594ff0a4801e08b6de3000018801e08006a300a854800e59c650000a1c506c0012080108525e6a8803c080070903eb20800c080004308003fb046069003c08001377e43b080060e0724003208005cf028ae0801626bd9400181c5414001208376790002a0804204d31c001e08004255974e08014049c88000aaf6d7c000c12adf40002080bcff004168808e0800455006c24807801ba2c002c01e1dc0024081f511000a2482fe08006a1051ae0805c080067f0928b8800608070c700e92c802837860c01f401e2fc0042204ce00364a8ec2800de,
  0x8448b70005288068080044901698880e20807a0500a26c823c0800eb100178c80520801885003dc880b00801af30379d8806447d51001560d59cc00e6080089b0019d8800a0800f4d007efc806210982000ae076b5c012608019b100152881860892395000094802a0800985007c88806c0802ec100fa40807e0801a7b00282480041e651c005a5f8a2800420802e0107913480ae08077ad01633880601b286800420841ff300021c808c081e9670006a480360800b6f00a2208046080047f451c5c82700800371a32cfc819a5a9440001e0878c1900003480884df78400060821d670000788014080011b02f44080a0080013324cc00802a086ea3d0001d4802a082b9310003d8839e0801dd702209c80460804e9b025e90808625b0bc00040804e4f000b4c807a2b581800462b4724001204f0c8005008011ef0585c8802e31838400080804bad00d22c802a05aae8001c1551c000063ce55c0018,
  0x9a606c000608006fb11ad40800420d228005601af2400542d2074003a08000c5080035f051451000c8002680080080064903ac7880401aaaf80072040dac002415d5fc01ac92e6940076d88448008c0e7130019004e750000c0af698001e698e74005c08003cb00820480100801997000b7c801208000e502a960812803d7b0019e782654000c69bf540016080030109345080840801bef00c4c881205314c8026c31caf0008408098410109b8802e07b69c003001e09c002011164c002a62681800e4080006d059290801c08016091a2ff88024c74790000608000b501836c807808004c7020184802c1a42540166cee6b001ca76a1ec004e080042d0070008018081f0690003508010245df0000c1ed098001808002e3062e9880ba080109d0107348048916fec001406571c003a,
  0xd450bc01b808005e7004b1483ca1a8dd000de4c8ffc006208004c10091f0805e4bea84002c0810349002b5480040459b4006c01e3840054299dcc00742dcf44009a0801ba7001a588008180158001c01f95000f20816f690002ec80160e112000140800097080038f0239f900060498a400c608321370003e080280e409001a6071264019808025cd018a84823a08006ad4716e080ea08001d300d97c803408003b9009cfc8036080128f081a68804821a458003c031dd00054080041900ad5880e6d2f4fc01aa5b13c800220805f2700048c80121a5f800048283b90001e0805999010bb4802447636400027197f80034080101f0342008012080062b02a98480661038f000500d579000b801fb00009808011a70d56b0805208b3e1300009c800c97baec0056080085d04b7a88058080f94f001128838008081bb002e5881b6,
  0x80012505d624800c759a5c00300801b4f087b0480360558f00072080849100036c802a08786a10001688002080098f012a4c8076080011908005cb010249001808006530031c88032077d7400460801d4b00b088804408007ed00fd40826252a934000c01fd34001401eb44000608001c137b1d0801c080925700bc28800ea0d39c004e081c7b100104080220802e1f091d1c801a372b9801620836f550000d48006154f2800220852405000084801a0800355015e00803c080061f00f668805a039bd4033608009550138e8821c11d1d0000a08007c30192cc805a0802753044478801e32fb8c00060801c4f0008a080060800469033ad48038d74fc4002808001f3330b94801808008290a0e0c807208021490228c0801e0809ea1000d74807450872c019e0959169000020801605076c005c08075d10042d480ac08000f10227c4800e081b551000f98804008001d300b6888006035c4c005c03a5ac0028,
  0x8025010014708044496e58006a56e404037e0851c910000d8809c0800277499200800e08023330068bc808e0817e370000a8805a08002b3008484808a12ab0000ec04d52800ba080020904724c800a0e2560001a08097f70103c48130858c6c005a9d59a80026080083f054944802a08074b100b3f8802408001eb08003a9024ef10018d760c0002e01dfc40014108f7401ea08002cf015018803c080029309c270806e08011d7007d3c8018717fec01fe0300b802b2038314004608554db000138806255c7e4005208010391fda30806077b410002a08000b50315e4804408007570024a480180823da900118480240a567c002801aff4005c0222d4005808083ff010b6c8012080007102226080aa0801529001684803608e077d00002080460e742c0042080d159000150806803aa8000280f3c9000320803167002d94853205305800b6048df400c4,
  0x11cdb4000e08000c7261ef8808e0800bdd0894fc80e65034a0003a08000710af284810e080006104a25082ba094cb1f0000148208127adc0144080025700716481f26fcc60000cbd2e68006286189c0028081872100042c804e0801e2f0a4cb88014088f66b000050803c080029501d9988018043fb80012080457d000364807e0800665174d1880060801c4f0d53ac80ae08149a700010080280800905007590802008005d10036b080a808121eb0023e0800c34ebf800840bd200004c08079d5013c388032145a2c00400800d811534bc81ec452fdc004a0781e802ac387bc0001c080abdd0022388080080b08700017880160800cf101e30c812001a4e4001a09dcb8100000880780801aad0799e880040800257085410800c080018500e268804a080dda10002ec80ea080bb6d0012d0816c0806695003fa8803e0807a9f00745c8006d5dbd00004081ffe100013880080804eb3000928801c18c5400018,
  0x8013370058208044852958007008000df04a08880b40801aff003cf08144080137b004f68838c0805381001190802a0254fc002e0ae600001232d03c001808016cf001cec804202cce800020800a6f03cdfc80ca02c130007e15df5c0042080e61500171080a80dc440006094f80001620801f39002f348038086f54700007c808408009231beb9480122d766000ba13bb8400948f92a4000208008e90077008006564adc0012232130002a080801d00076c8034080050901afdc80604d9f1c02b4023104014a83213802ac798a00005803e9d0003e0675f40024023a14000a504858000c0802345138de080480802fb302a1b0800810004c7007240803401e888001808004450174d8800211c9fc00340800acf02e49480b60801f9900d190801008152ff0011d0804808014d5001f20805002140000280804c7300e6108006,
  0xcfae3401b008007272fdc2c805a08049970010608006084864700017c8012021fd00010158670003c0801997003e288024080000742bdf0802c02e8f800648b5930004208002f9004d1c801e027510003608019a3053874803608018c7010e18805a06339c00020801b4700c9e0802a0800a7b11dbb4802802639400240801c0900a8e48020080319f0021d480d609eb9800420c006c0050080007f6c320c807008348e900033c80623d004007aa0731fc00460803b110263a080060dcbe4002a080002585ae80801808003d12482b08056d4dc94001c080e621003684801a0801b65006a4880040800f7f1b9c3080140901580064282cc00006c7907400cc080004f06f36c80060eca30005405a228005408009ad31df40806c0806179000618802c6127d0001808004936ca5a080283330f0002a08009f7019974806608c42970000308002076e3400a6,
  0x442b6c017a0f6648003008001332ff6e8801e08000a308002f501629d000ed9d2a000f00800c8300308080220802e9d0009548014083a2e90002a48022100001f1213508024080aec5000b58801a0800a610453c480045b3a04007402bdb4001227e6c0001e04042c004e080548f0008488034b97600003c08014b700481881b81f2f88015c0800d87001ea082520cadd401aa080032908d8d88012080035b00fe54803c0802a130d43a4803c080303702b6f4804c083a391000534809c08001078040e4807224a7a0004a080146b026884802a03270800904fb6f800c4080008908004190368d10026080142122e11c8004080481d001fd480845ba40c005481fcfc0024075dbc00060802cef086628803c08000a708000c704c2c1005a084e25300003c800c080055d40188c808c08096c100032c810e04f3c000f6081799b000164802221933000240947ceb0000188024080043f00b58081ac10000590b4e48841a,
  0x8040eb007200808a080135703daf4803c08016d900396c803008009c702bfa4801408002570800269019cf5000408004eb0a2d2c809c15458400060800b8901632080120800107034a4c803e080006d06a600802208005b33853d480aa0800ad9009728807008000a7a4689880502e4d98001e0a0ec40004108f6c003c0776c40036080004708000670480c1007a08001510a832c809ab9524801d004089801f608000e508001a500fe4d00f28e4698037c2cd330002c080006b859d9880100852d590002b88014531250003046d2d0001c0a00c80002065d64000a10d8e0002a0800dd3004fbc801808008ad06caa480180807eb9000504804e02d870001801d2200030080003d080004f0414010020080c091002b4080d808002d73386f0801e080009d080080f01999d00a80801105104c54805460979c01685eba9c01721000025137d18c07a0aa25400d808023c9000dfc82da252e70008c080023338475880d6,
  0x80016110ba4880300802fd10363f88004614a60001a080698300071c80580800c6128c68c80ae080386500306080140801c2d001648800a080325d00048c804e080332f0007088050dad658000c08121d50003108156c7634c03280a6044000838363c004033fa5c00080596540058057fe4000c1ddda4015e0a1e7003b8783cc00044610618001208538bb0001cc800a080033b018d80808c1feed8001c031e30001a0806a6901681c807834b434009401dd0c003e71fb580028080003b080010f0add4900e0c84388002e0802c690020348054080003dc043d480c2081d311000470807e08497fb00020c804c0801b6b004adc8024ad6fc400d21194f0000c02d4c8004408002590066d0800c2b51e800d20803edb000a248648080083300231480a80809ba700747480420834fed00053080a0505950003208018e5000a1c806a08012d117cd48800c,
  0x80771b000e3080041097b8002cb05b700048086622f0000e080900801b31065a80806a0e2d34000608118c70001e080440801d53000ec8802a0800c2f00be64800a0298b00078100009d8db94080120800d813af29c805406eb14001e01a95800020805c7500a8c48006080048b01d6c88028080030500aa2880a2724adc002a0800283080035b01b9c1021cd2d2d8041090f86800ae0806109000c34801011bfa4002c033ab400040801d7b1a7b348030080010d040d1c800c01b0cc002605e178005814cad80038091401f00003880d022fed8001e0800bb7027ce481e2080222b007bc8801c6173100014767378004e080009501aa7c8012185278002a01ebcc00a00800251047964815208006bb17b37082aa080b327000b7c8026080037302d47081420fa08c0018080047f11640c800e08006c5095fc0800a05e73401400c21ec024a081d50d0002288008,
  0x8046250091fc8106052f080012080079d01cd4c803cbbb8dc00020800f5301bb48804808005ad8af428808a4d5864003aceb4d000320333440024155b84003c04627c0042080207d019d9880660804337006d64817408260a10000ac84e65cbc880016081a4dd000dd4800824ed64000a01f038003c080007108002f90b59e100ba0800581002ab480180801b23006e9480360801181017490802408001b13c6828801a0cbc98f000004801c1304f4008a0800d13001338803232268400460d2528002c08002e3017b4080600800017080032b55f001007634737c011a05d2a0008a2281bc0020080d0c100259480165836e0001a080040f018f5c80060e96e0004e046ea4002e08535c3000108800205880400be080006b08002330bfdd900b62285fc031e081b59f0005008036024c7403d803530c01060801a9300b748804e0328bc001e9162000038,
  0x8a4c8000e08010c148175480347860b40044a328b40046232110009808072ef002540802e081591100012c8008080b38700040c8042081e70700049081547c4268019a5b6324006c0805a7f00334c822c08018d100d1dc823608104ad002ae880047a8e9000207be3500018022c60001c3c8238001a08096d10002cc819208000710800185149151000a0420cc0050b882ec00043b0154000608188a70017e88044080010f761200804608007eb5412b4803e1574a8004608018c7045204835408001010bccf4801e0807f8d00e4a8800808011270d973880a808008bd002108800608009f7034b7c8040080d50d00024c803e1c0520000c393da8001017e81802460598440228080d873002d0c80ba080448f0307f8807e047f4c00540800d85004374803e2fb86800ea0e8214001c081fa6900042c8002a5a408005e08000ad08003cb0407c5007803b7240014,
  0x8136db00153c80060800083080011527e779000c086f700294d6ddd8003e08040eb0295c48012080042d004b088088083d249000378807417171000a00800a931a84d080380851a5b000320800409161430000188018024e88000e08101c0120080010d080016f04d595022e080017b0124908310080040f280ef0804e080e1ad00012c8020087409300004c803004ec14004609bb6800861cb28c00640804bbb002b148014021704001e080010f018230805408345b90000588028080834d000a388014072a90000a080234500e82c800c08063d902097c80300acf8c015e0801c8d00ad6881f84a25c800100809a57001968800603228c00a4078ddc00a0d8ed3c00541d24c4010ad056c800ba080156501b37c816808003b90db20c8298031cbc000608233a10005588026084bb41000214808e0833335000360801a0809743000604803a0de5b80036575574000c027c6c0036,
  0x80158f01bd3080580bff40000c0800223075f4880300800a813b7d3880860800b291ab67c80120841a2b0001e8806c0801021006a40801c01b34800068a9414002408004cd108e348008080b79500259c805208009d9113280800cba8c2800600820ce30000a88002155dc4002808002f5008ebc804a0e80c0000a08008ef41c514801a0807cd5000a7880220803b7105fd3c8036080083f001fc8807e08001df028b3c868c0626ec026a0806475010060801e053a7c00040bf8d4001203eb98002c0800d2b001460807c096cf7b000018803e08085a900024480160800269007c8080380809ca30037108006080033b096d54805808339530001ec803e0aa882d00000880100800c0b056bf88072080092fafa31c801809c36c001a082af5b0006508078080136900128080280800bc30fab30809c080138100e4488008080013301d97880be1add14004202d2b800ce0295f401260800db703440080400aba800006,
  0x80015115d25480480383dc000c0801567000e1c8006748dd000e60812f4f000ab480280802ccf005514801208002235b60b080020802921000ba480523d8168002604f8440078080033b01dccc8030080010d02ebd4804c2fee2400720a2c30011008006492d6d1080940806f8f010ff8802c08065710015b08046081816700009c800c06a29c001e02ea10005408113ab0007c880861ac404002a0803ad500aa6885da04be64005a1b4d40007a0801c8b006704806408466250001148044085aa3100002c801e10ab40000a0818017000594808408028670b489480a40a29940016084832f0000f08030202a700024572c58000e081b98f000d6c8046080078b00822080b608028d908c9ec80be08004e129a6a88002055f34004208002651409508072c2443c006a472c98007e08006f1004c8c800e080b82d0020e080040800dff0c2298806e0800bc300f89c80100a4cac0716,
  0x2b958030c080dd5f000a00811a0811fa500159480a60d0c80002c047008001e284e6c004e0814219000230802208045e300060c8062029908001c0806803007e908012503c1c0090080051101245c80600cec4c0006037e000006080059300d50c8012384f3000f0055590007221ae5400a2853848008002a8f8000a189594004208004a30239d080320800af10bae6c81b010000b523f53c824639c76001680e0b70002808016f706fe4080140808d29000328800a48a194000808001990e603c8046080058f0091c8803c080013386673080c6402c9c0032080a58b000b80823a46cdd40028080295d01239c805a08004c1980b688038a46e28002e0811bc3003ffc801201b8b80036039354000ccee4f40012076770014c0801cb5003b48824008018b9052aa8808e28a8a400140204ac003a062520001e,
  0x80051700465c80660883b000022d97ac000c0800097024d048028080377f0010bc8096024a38004e0883e2b00009c82c6033b50000a08172490012cc8008082b50d00010480180809a91005bfc800a0803a6d000798800808004c11386288094081ada30004b0802c080018539f988800a081e701000aa480060810a75000438802c08d760013008000130d1040807a080017f0685c48018087665700004480460800b6f00b5508096233f64001a0800167404cf080ae080051100a6dc812a0800133080017503510101f208006a300486c800e36f500009606175c010806f64c00400833a0100020480080802d9d083d4c8034087e5110000cc821e08151e50002b080ee080033d40844480300264e400441bb29400040816e83000c24802a0800b1b007a108062020b940034085e23d000114803c0831b8b0000548060080035501755c803037aa0c007ad35ab800d2a2b4bc0144b545ac009c7810cc001e,
  0xce39240010507a8c00180804fcf000444802050dc64004608027c104191080300828b170002108024080089b0285a8849a1d2c54001612d81800fe0800ffb000f5c80de2320d000a008013d9021cf082121bb0d4001c5902d4003203103000060800c9173ed24805a0804c8d0071b08004080010f014cb880503cab38009a08000b508001b110dfdd00960dcd88001a09a79c005427e75c005262704800420800761019a64801497884400164072b0003202a44c0016c8b080006e0803af300379c8072080871f0001c080d20887cb300001c800c08030cb027f7483b8080012522db2c8084080bc4100192c8026080696b000c4080100814363000ea0801a080004308002f50364c5004608014a123142080180c26d0002a080134f0596dc80320800b9b0169b880ae15283c000a08006230e33b880260805deb00a594804879cfe400cc080cf9b000b9c82b6033df80006,
  0xff48c004288873800380801b470a8ff880060e3c24000a080020b02a468802cd7a9d0004c0806a3d0054d8802008004bd0087688034087390900003080a80800a7518ea008030034da00020668ba000c402c5080020080161500110880120807de90020ec805a08002770452c080040800e3500b5f8807e7790dc004808002599c2f34808c0800175011e7c8078080dcb7001414806608010850018c8802a0804ed1003424805408356570000ec807e078520001ecd7324003c02f6a40042080690b000488800c0812c71000110804e14be1400480804d95000544804608002e3019a8880080842ae700011880ae38edb4003c48939400ee81c31801280807a2700bae8829a022afc022c0838ad900012c801e7b9a80003e08030fb001bd480301d4afc005408019a9044cd4804204ba780016092ad39000024800c082253b0000848014080164f007c7c8058080018dd1c73c8128,
  0x80ed790002bc80841fe1940058080120d01ff2c80205de344006408139270008f4808016b55c00d2080096b0230c882a62ebd9400100279240014080800f00272c802806cd14004e129d98003006c318000c08001bb02b3b0800c800508003680493c000278d40800d2080067900e20480280800c5b0609b480200800f471c430c803a1ce30000367b138c008c01eeb4004c080042d09432c8078080071f01faf481701e09ac00782cfbe40048061a6c00ac50edf40128080047f0038b48022080011b080074b00eb6900020856ac100013480820e18a0002606335c000a0803d7b002640809e080972b001acc8220080008b02b9a48014080664100241c801808014e300f43c802804269c0084080007f0d7e74803008cbfe100008480060800dab015f4880b401c8c0000608825d100003c80080805c870040dc80040802c9301f4c480620803979005618862e,
  0x8002d70762a080360817f35000724800a0bade00038104b900124bd9af8003c081f63300033081460822aed000124827008019db0b410c8214896de400f80801e2b017a648030080460900251c807c0892ef90000fc80bc5ebb14004c04785c001e15de780018080151100b0288056159b3c0066734060000a08013070016bc80120800397004428802008020e30115a880220802ba90171e480321d2c00002415042800220a48ec00c2cfd97000e207dea400a408002090dc3e4819e0807415000478800a0800a8587ca5c803008004e14dab34805a0800b5101338081800808800056090633f000014803a0800805013320803c115ea8013a08004cd200f0c800a08340570000608042129894000c08004630587dc804408529eb000094804808002934f0aec803008002ab060a6482b80837e7d000164809408003591b3ffc804e0801da70030488122080005308000c5054bb5012c0800fd144dc5c8078,
  0x80035502e6b0801409b4b800be081babd0001ec8036886ce00002860d1c00160284d000062739e40098190334044a0502a002160806f79008b3480ee1093980050bc7668003a08001c9028944802402a56400720800469004368802a0800371009d4480682dacac000a049560000608004071685dc805c088fc4001c45f6b4002636fc88002e080d59100473480262cdf50001201ecbc000a10c63800480898767000108801e08002831de194802023b7cc0064083de6700042c8096094dd79000018810a08015b500328c823808162070016ec8066646c9800c8080003b08001190aa2a9007608055f30002c480480800a970044ac800e0529c0004008011d7405b40819219c13401f204dc280014bed330000c0812211000578801c32e140001e0424a4004a023d10003c0800d3f0052b880060769240066,
  0x80c5a70001fc800a08011a71059308014087581500005880b4045a00006608002e7006ea4802e691518005401adf0000e0800c5f001dcc802a08029e9029540805a1c6a2400e43b9c2c000a9c6c90002c260b1800527957bc009008147dd000114805c08003fb039634805e1254600126081672300081c802c089b73b00007482f80210e4006e08000d354cc50817e41f70c003804ea3400300806c6701d0d48010080031300e28c80120800ed5007aa08056b64d3c002a080949f00b4a080dc0800edb0702d880b40800d1f4a4c008036080011b080034700d56d00861eeb88005408002810800469016d21000c6fc4d8008a08c804700001c8150083178f0005cc82a00800e1d55945c802208002830126f08008ba3280000a3b3f7c004e080001723b1d080da08009a3018f94803605da300048414be000400d36200018080006b080050b023f7100807ab570000c7034080034,
  0x804f6d02c90c800a41e0b0002a0801a2f01bfcc806c0802e1f0140dc801e0800101057288800208c9f0700004c804608000a301a4d8802403a230003e528e74001c098124002a3701b80086092e8010000448040080164500320480500b288c000c080804100242c805208000fb0732608014180058018436597000fe08831cd0001348060080110500754483d2092add500001080220813ddb0015b4807410d3fc00900807a5701139c80ee28de0800320802659007c4c822e2a6028001608001b10b0a548012082221900130880540b65b000200814f570001d0801c0800425219fd8801a080637f00bd2c80100806f1f000a7480140804297051e2c81f01d757c000c082ec850006e48002080112d088d00801219bf3400160e8e3000180800517009780814405308801020a0cbc028e08bec8d0000a8826c080017f038c008102080544100070c8006080ceb7006e90811838c040000e,
  0x13e3600020038e60000a081dbfd00114c802602144000a608013eb0047ac81228ec0f000906063b001360800ce30049ec8024080045d3d2d5c80a2037938003608007e100ed0c8030235dc402d208131cb0000e8814a379fe40042035b10002a08000710f95a4801008018400061cae5000240801e89021a98807a735a7c00c60e832800340803d730070208084080092f34c54880e00807b71012d5880debd2054001c080162500471c80600250ec00302952b400063e1df800022cd31400700800a6700c3e480560800199098068808e85f7dc0110091771b00002c802e081141f0018f082960805aa1000e2484240803be300ac44801e08043b5001fe08002070ba4001604a6d0006e2e036c006c0802e6f000664804201bf280040080039700a5d8805c1c2580000ac4fe84000e08000c704ceb080d6080864d0033248080,
  0x805b2b00f6ec827008577b700028486d81d55ec00120800b93021290802209b91c000c0800d210028a48006021e580026042bfc001608000471275f0803e08003ad017104802a0a11a00004022098009c080085d0028e0800e08004252446ac800c0e275c000a08001c12d6798807208033f1001944804208002bd00c3f0802c0817803000aa88004080867d009750802a08e7fdf00003c800c087ff150000fc80420801efd11c1608006022d4c001e08007790800821002269001e0802b310007d480122a6a68002a0802987011ab48032a06e4002380801a87014b5082f40800de700d0f8801e068f040006199b60000818a990002a0d81ac002e0800125019e60800808009a91da37083ea507f4400a0080007f45c7d4803c0818e8f00012c8008081f44007014ca6c0002080b629009170801027df500020637630001e01e26c009608003134731c8801801ee0801fc,
  0x800061080009527ecb90006109aac002a080c181002f588104080020901a360803c2096f800a2927704000c01ff4c0028080947b005f7c801411e1b400429ecb9000120800ffd1814548078080819b001b74801e080004908001eb0cc5c1002e0a7a66d00000c8044057b3c002a386fd800281067e8008632d94c00100b1144001e0804223000bd080380800071058de08070584400000c067578001a08b55eb000064806c5351d4003608000973b91d0804e081f72d000104811a08001f355dea08096080322901ef2c82920802afb06ecd0820c0807877002188824a5a7f44001408008290027c4809a0d8768003c08001b108005e7008e5100120802b970365348044080011b011b84801208003fd01be00802a0250e40034080014b080060d01d4b50014085cf23000034804c03240c001e080806500b958801a241dbc000a165c00001811ef5000b001a050005e4a571c0038,
  0x305828002e0818a310009b480860470b0000608011ab0025cc8036080031308005150079d903b40801e2f016850805408005cb06680883060810c5b0006ac803c031694007004572c002a08018eb06f0f0805a10be640080026354000c18b7a4000608019b50059188036102ecc0010081173700069c80a249324800681aa2180004080473501803080600206d000f00255900060080305b05ca30800c0920d39000018801e5f72640050080732b007b7c805802e82403780808c2700107480a40815197002d74804621d5a8003c023b5001040b95b8001c0800ab5073f50804425c118001801cc18003c0801147038ce0802a0800fb536689c8054c2548c0070081d45300065480200801ec7002bb480940802d3b00362480c2bcdf5800245c995000ea0c4b2c0004082c53100014480240801da704c59c846e046a1002e8adf940003c,
  0x8129e5003e70806ea7b15c01722b8ff003aa01eb540166080002508001194ed8f1001a080326f00098c801c0800fd915018c80800801cf3094da480660804b85010be88016080017b00a8b480065a43800032083bccb000334809a0801b5500c228800808679930000e8801c080006708000c705e1a100202cb8a002462eb46c00060810b13004f888004080007108000e30d59c1002682b404008402e90c004208006fd7814c88030053768002208010f10011f4804e082a96b000438801808003cb0092588062080156b08df6480de0800d0f4a1a88839c08001610e6d40808e13d5bc001208196d5000180802a0800e7d1938548054080187111a87c800616f3c8006c0800407010da0809608020b90d6b9c803c765c6c00b452b2c400960880c8000c080017f08002b3058a71004a080189d00095c801cba9bdc001a2c3a100054231d180010228fd800200802ce300935880700803aa5013098808408135890013e08134,
  0x812e6b0013988066081437d00050480360ba840005425a86801e208f5f1500004c804208009d9018a10800a080031d080037101ee4d005471cc34000801bfdc0012223b2000840803ec9008e1880466567e4008a08008cb18706880d404a7d0007e06a28c0046080046301ca88803e080158f02fa1c803a08002e3015dc880d2081c6450000fc80ae09304ab00001880120800c2f02d474800e0801517031558801209acee700001c803a0300c0058408003fb0060e8810009b2f410000188032080059f00a1e481000800f5b00291c81dc88070c001208000d30136b8807e0800251dd3a5c80060800049107c50803c08009430219f8800a0858ba70000b4800c01b7d40062811d98000408021d70222008006080e2bb0020948018080110505bf1480ce0802507000758801c03d8f000320a4b0c0006080503f023f8080040798a8000e02b6e4001c0800949049764800e08032ad08fca8800a17b38c0012,
  0x8013af000bb8800e08001b10126a480180db874000a0800be101660880561c3ba400100800a937c73c48014d0adf4003c0de5e400960800223008d4080640f6b58011a08016c3001c1481a01512ac025e0801241002cf883e4127a00001c0800d8700aba8803e01b314002201b5880018084cacf0000d880140802309002a50805e04ad54000c0802923017244805608006850817908022951f240060080052fa63704801808003c753ff04801e0801fff00f0c0807415ddf80046039c24000e07e41000c408012712a82f8804e03cc3c00840b0d9c0014080b50f00332c810205dd8800d8192e9800060801367003d04803408002e70439bc810208104bd0000f080540804b1f0005b8805408036af0121208060ac24e000e00800dff71cae083a8dc5670000607dcbc0046080013303d42880844de7d00024036f18000c0800c61005190800c,
  0x801acf004aec80180802975002e94800a15f67800320320840072d8b41000280dd520001a08b9c45000044804ea51070004e077efc004608001cf0551b8802008016bd0044c880780801ae30008d881b601c4e402ac08018df0072f4805e080009d02ce6880ae082ed2f000264800845eb9c00b20f5e08003808002e304cbc880361d1aac000abbde98003608018b3020e14803e080039700abb0801c0801f91001758803005e99800020806d3f0096bc80120801a930392b0807cbe6ed80042122fdc00c6091a54d00001884820800af34cdda481ea0800ce5002970801a08016e505dd4c805442128c020ea0a418000624d914004e0802ba90282908012083b7110001a4802c0816cf3001364800a46aac0007208006f706c774800608051f70024f0803208000df74e90c805a01cfb8000a11361c00b0080904100139c8012080146b31eee08010080001f0bdc008024,
  0x80e219006e94807a082a4eb00055080584a0b20000c08e4ac700007880d408006cd005a2081980808f4500037080180803833000d40802408ea1b50000288414080af2b0083b080280812f9b001080803c08dcd81000048801808004c701393880d24a975400cc9eaabc000808079b70006048084028094001608001196b2008803608000ef08002f50190bd011a080004308000b50530e900720805675000354806e6f536800101bbe08002681322c005408002a5123d3c803034a2c4001c085c0090000cc80141249e400d60849b7d0000a880842abdf0004a0b872b300000481e40d20e40470080f17b0016ac803609fb6800426a3c6c001e080ecf3004378800a45ad64000e01cd98003c0805efd00026080122553dc0022082467700019880c608003f500708c800c0807b77001d9480da23d0a000d008099cb00b4008008abc9b000cc080015d00bde8801c0801d630b1120800c1301e80026,
  0xcefa2400064288e0002c1000017436e38802a209cec0036199ef80084d24880000c05fb88001608023f900150c8006080037302193080541b3738000803bcf8005a806c9c0010025d1c0056083d0b50000b88370503ce8000802031800106955f8002c1bfa100078085b4ef0002608012080102128dc14813812dfe40094080075590c054801e080092f1350d880de08020ab0be2848008b909240022080028700d578804a05167400180818a4f000094801e273398006457cff0008a4383fc001201d238003e0801f49000bcc82a0074834001636945000300802047001290809c08b36ef0000188006080008308003cb01c735007e577bf000080801807104b0082220802a730089d480f60807a9b002170800408016af0074588006021b4c00120800f5b004c38803808008bf2d53d8808224d05c003005d6b40060,
  0x8005e7082ba8807e080587302fc948062080568f000838804208003c711c99c8006083aafb000128803c08000e5719b0080540801ec7110bb88010043908003c08005db014c40803c080605300067880606ba828003e0b122c00060801f99004a00803cc691b800060805fa10055e480220810123001cc8803e1c7cbc00ae83d5e0006c080cdf1000f0881c00800c5b00331880aa080040765b0e480d051dd6400de080004737363881bc5d13e000ea08218030002dc80aa0803f59002d88819c08056390016808170984b60001e080092f64d4c4809c080098f0020a4806c08018d7012c74806412f7d4002a08083ff0009788026043f0c0028080e1290019bc80423b8638001a08774ef0001b4803603c0e8009008016f7001988802808000c106ab188236121f6c02fe080c1db000660807410c228002208112250002c48018080017bacfaf4800c08000a7080044907380d005c08298610000d48028222cb4003c,
  0x573d74003c0803ebd00c714812e080e97b00173080a80802821096100816e266f3c003c033134007c080560f0004bc807a178940010242f7b4000a027b58004801bd38001e080092f06c9cc8006080038f92c43080a8080df0100018083f87f999001b6173b4c001208006c50046008004080037309baa8809208111e9000334804601f15800180809f3700292880060800f5906129c802a052848000c9885600030088136b0000c0801208024df002ea4803c0438b4003208006a304bdc080525b7c04002602797000640802f4d0009d880f21c88a40006055ef800107a8f3800aa08f3840004080510d01e60c812e0733c0001e0800335007c24801c0800b1b10f56c8042080ed070037f8805a080262705badc80560800139080017b0fcc8900ea0808461002f5c81c008005bf2694e4806c0800647008f34849e3063000032084f621000124804820d6340022,
  0x1e1c5c000c0803ea1000bc480143b99140174082b289000b5c801c08010a300141c80320594b0001608007d3053934805a0334b0005a081005d00080480920800503086218809002f278000a08025e100681c8146080002b08002870ebe8900524aaa8c01100298fc011e4e928802940894900012080acf9002b74801e8768d0002c080b3ed002a9880429ba40c0018303ab400100829d4003616d3880386158df4001c06474c00aa23c4a0000c9ced08003608000fbbd2fe4801e69cce0001e0800c770290148016080430700868880180802ab90023e8819a08003fb02482c801e71b6e80010080463d000f78801e02ae0400622c37980082080815f0037bc81a608000e5080018d012a49015c02ea30007808002dd01dfc08046080199900291c802408010870032048032080e22d0003f880040800049141a808048056130001e02c31c0048,
  0x8944a8007e080a1ed003a4c81d23569e802f01af4e802880808413001ec8814202c88c003809aa5c0046080009d30f1f8800c4d32800032087c00d00006480309a9a3c004608004ff080050300a4d1003801b4c0002e08000ef03000c800c065eec0048081e865000714803c559674008c025114000608001cd00eba0801c0e2d28009c323370008a8ec53c002a89860800320801e17001514800a24d4d001080953400078080034701cd708014cb9a28005208000fb06f05480780b502c006242c1f0001008001a30246908158370b8004606a104000860803e7700bc74805808006d900486c8050080229d09e7dc8090080393d054df48150081581d0001f4800a08021a101b7b0803c080651100043880720800a81ddb55480145f8d6c001c0b1f3c002408002bd19167c8014080187d0048dc8072782980005a04f264001c,
  0x1760c4006608001cf126c488002080189b001e948022af3da0002c100010f0f696881182dbb9800060805383003b04810408019a303a33480d80a6394005e6fbbf8000601cd94001208021350c5f888026080028d08005d100d5ad0070080735b00171c806e0806c05004c6080fa18c36c000c080706300024c80120b0fd000443918b8003418cd80001a25351c0066080007f09e9808066080b269000ecc830007489c008a08011c3002ae082e608000ad12dfa48072a52b5000240ed738007a0507c4001608004cf005b388042080368f04059c80540800c7701025480ce0803a27059740811243b684001a0801f75070418801c080031d083af0800e080793f00fc5c807e10e05800a0081e22f000cd8803242e58400464518180066139674002608020c30033d080ba09f58c004608002e700a29080862898f4001001f2b40036080026901207880c8,
  0x80085d0d1ab4803eb31da800580e4fd8000223e1d4009a380dc0000e3165ac002a441a70003c2f9788002e08000df03438c803c08113510004ec803e309f28001c0800c5f00d2f080140205a800480800107080032b028d690006105f4c0024a81f64007c038634002002f7ec007249161801480800f2502f53884ec0332400062080161301a1bc801c14d474000208000ef0f1f4080040808cf3000a68806e080038fb298d4835a063b98001c25e63000180801183017f4080720d467c00180800b2900cd44801209e59800023e0b7c004208002233f7700808808005bf3258f0802c05c6a80084052df0004083811000540800a97009888802c08023bf000770800c0801da70357b8804e05f3540012093b665000028801808018b9129d48803c084c40b0000d081000800e5d003b10835608006f74f9f3c807c08000f1080026b02dbc540fc,
  0x64660005a08bf7dd00002c80880808119000444803004d82c0084080bcd100a5e480da03344000e40a2f0801202fc4f80010083a48004e08003fb00bf4c80020802197043f788004038d300036082bb6b000c9c80306bad8c0018083604300008480420805c29000a50800e0875fb30000d480460802965002ef88096078894008a0c076800029f6cec001e0f8288018a083259d00015c80f208005b300edd080ca0800f0d003ccc803c08017c90fe82c806c5ab2d4025208002830a18c8800e262cf4000a08003d1006858802008fd6db0000288030084fc5500021880400345d8007e087024002c11485c000a2d30f0035408001f7019cc8800e0808c6f00047c803679aa2000243435e800d8084dda10000e88054080496901afc0801e08004d50207dc802e21d6c800320812dc1003434804009bd32d00000c8092080002b08000ad0ce1a1004c0a1dd80372,
  0x800241080052f00ea0100081be09000120e3d7c00ac08005ad166fd4802c080766f0002fc808a01cb28005801ed9800360a1f94000e76ae1000480c72400034926c5800440816735000410802a05fef400fa080708d0002e882dc23fc7004aa09855c011a08000530800071196e7900080806113000658800603e02c00420850453000398800c08033a100b210801e36d624002e0d8528003e306394000408008f9001b0c801a0803b21002bc080480516100012090d527000014800a104e3800260812017002c8c80520813099000ca8805c1e69d00042080568900476c8046a4004000060801a7b0d833c800e0ac3180018084892f0000588012080169f12d504800408001250800139174c3d00500b623c00f608008bd00e150800c081317b002a88804806f008001208015c10011ec806a0803263011af0804a0803a31004dec83c001b07c00e4083238700071c808a,
  0x801b47051d44807a080118d004ad8809a3a04c405cc080bd0d004e64809608001150d8170809a0803a870023948008080097100247c808ebe551001320800581049e0c810e080051b16ba5080061de29c00620800b6f0045e08094083da0f000348803e0800e1d0ce4ac8012260ea8001608001a516e714800c3c9b7c000eaaa338003c080139d176000801831f7f000106b73f0005a74ef4400200800fb506002c81260a5ad000760808bf700ff54822e080240503d06880684d64980114086970900005080ca0cb1b400aa040f4800d89abf58004c080008b080035f0a8f01004a3ce41c00520801139002418801e0803cd101e30c8036080002b080006d1816210080080025f39e660801077ac00000c080189d002f5880323a5304003c0800f2918c2d481a8139bcc01760b1fb0016e080260b0005ec8238845e44013e0841cd7000078801808024d90016388026030a040046,
  0x80035902d8fc8004080ff2f001efc802c081dd3d00010c80a60800c9d0b0c2880540801bc50531c0802a0840b9d00003c801e080881f000e108026080010f08001391b985500243dce8c00760802a6b002af080501822f0001608001cf08005b3011ed5000808005cf002fcc8012080085f12467080160d0bb4004817cc4c00440808003000d9c80600802a6500ca5480220801ce100df088606040f440050080006d8962f4804c0801525146d9c81fe91b1080084080021d17d2a080b0084b8410000408072080a40f0004b4803409849c00261837b8003c0a5c829000010801e08001250800277020fd5001208029ab015ef0804611405400660800de50066d880087227e8002a02af3400120a3430000a080a3ff0004ec80260805aa9006850801e03722c000408002dd011d9c800808022db00274c80480801529000cdc802a08b657500005880a0080cb17000138801a081c529000104804806c48400068048d8002416f1800022,
  0x8003d13d686c80ba08376c3000360802408002090163c880540805cc9005e50809c080006d130128800c60966000140e67c800945fe29000266ef9d40046044208003e03eb0c001801e304000a0807f3900e598803c080015115d08080420804e190110948090116244010408081530014ec800a2b62c000f6108a7400f008008bd0e6e74802c080a4f3006f34828eaf1f8000c050000027373f0c1ae0808d5b0092f480e6080047f05183881f20451f400220356d0000613d43c003626b908008a080224b0008348012080074f00330080a41541d8000a3a0194002004db7c001245d540000a080154100a11c805608001af05a680801ec8a89c009c0807bef008fec800408244d30000cc8018094e0c002a086c8ad000180800605d174004e082317100079882d202829402020fa2f0024e4f72c4020e046b180032,
  0x8390910006208010328b000038080303b007a30803a08000a7080022d0379bd010823340c001e080634f0012f0804808002ab0d92c0803208005fb00866c8006080611b00037080160800b5d05bd0481aa16a3d0007a121e5c02a00d345402b29131780012b57f5c00124fddb0004608030fd00098480066cbe6800060800fd10830f480300e2b2400380809feb007f54803008013ff01c3ac8058080142f1076c48050080010103578c800a0833497000258804e0f29640144080378d02b71c806c080049300a97480120800347012dc8805c0800c7707e4a080480802e7f003350851481d4e800240800b1500dc20802426e8d8001408008a501aed0800a080b25b001c8c804a6dbc98000602d3c4001e01fd00006008047230006408162080055100c95c8004080098f00cec48024081825d0002dc801e08019311478d08042080031d004ac480180808f65000d148030c85404001a1601d8000a,
  0x9207ab00001483340800cfb02c2a480540804c7f00440480180800cb3231a5c805a100003dc24f9080202a87d000ee08178c0014081e9df0002a4801608008832756a0803e04781c000c1efdf400720801e0b000ef880041cc0e0001a08077ad000344802408000e544e85c801e0a15e8007608042dd00156c814608011d101cc308358a7d90000120809ded0068f480200800529015a8480dc08372250001748182095ce0012003062001080870d330000b081660800313080047f00d8550030027474001a27a670000408008e9017d78801e08017b3004f448038080311900635c80460808a5b00b1f0808a08060bb02514c801a0807af900ad38800a0805fe30179dc800c396444004a080007158913880180800ffd1cccd880461b4b3c0074057b9c02520522e00276080179501367c8006080013300d0d8802e0e1c6c00180a84ca700000c802402f88c00862417c8003c0800d872a31f08018,
  0x84ff270000848002881e90005a036efc004e0803a67003080803416fd28008a083704900005480680824b6f0007cc8028035f64000c324d5c000e080bbcf005990800c0800035080015d0fd229051413ad3001e80834b650003e082be3b8c4c003a0802b4b00093080480800eb12f8e608032080203304ca548058080001d0800029366fcd0002080230b028a788004d78e000044080867d009ba8806c08002951d8c60802a04d5cc003cada9dc0028987bac004808002dd34179c80360e491800746449e0000409c61ad000018807a080692f00427c800a478dd00086080183b00178c80e40800e5d08f07482a60f81100118080f6070012c0805408013ff0020e880060801ae3018024801217d438005c08007510055f080300825f910002b08028080004944940080067c33d40078080048b608814809c082089f00065480180d37c400140802467002d5c800a08000470571e0807e4080e40050,
  0x80002b05d840803c08000890215e8801e41c72400de04791001f2080017b0cf4a4806208006ad076c888004080158f0751e080022207740036080125f01a8f08024849ed80096aec14c006a858b5801f40800e6b34760081f202250402fe026e20013408001df285c3880120800dc70150a480222df39000a808028ed000c008014290cc80034080032b0093908012080994900048c802a033378004e0801d870008048048081cf85000264805a0800577006618804246fd34010203cdb000201c9210001890ce600022042fb4002c080510d03b384806619c2c800280804bf1000df8803c080340f00927080141cf0b800b401cfa0001ecbf83404de08383930000788120081d1fb0014e88090527748004231665c00e68ddf5800b40818ce30003b08090093310001c08007cf5be9d8800243ab54000a08000a70565208006,
  0x8002952304848186080038b004578844a2c2044033c080eb0700021c80080543ec004208025970049d8804208088850111ac8016050508001a17d29c000c080fd990001cc802a26eac8000a0690e4000c0880fb90001748092080009556c6d8801e1cbc2c001c08159ad0002ac808401b684001e2198a00086063d54002808002c5008b8c8014080b9cb0001ac80420800841c839a88070082a763000cd8829008000df080065b01f769000c1cb74000040800a9700553880600802011005a7880180801b65004788801e0b1ce4004a036508006008001754e5a2882b0100002b422c8883180801223002178802608035bf00b9cc80c427a4c4000208055e7001130801e085d04900008c808e080d493005e0880601f85e8000e08043ed004a4480120800bcb00b2e8801c0823b8d0000c0800c083a73f000438801e05580c00020b4181b000008801c1144500012080065500249c801e0800511080055d0041d10048,
  0xd8af0001e044e0400340813d47000cfc8060080cf9b000ec4802008007d30075dc803408008bf013aac801803a9d4000208004b10870508028080017b00e4c080300800295cb376080a208657e50000b4803c02952c012608005b302a5e88036279b1c002008027e300067c802a089ea97000088807e0b9d7c000a08002875a20b881040800f9502be4084ba080229f002a0c800608024dd0932408036025e6c011c045a040016285ab0001401de78000a08079070002ac8012a34910006c08001e7080023900b569009008567cb0000488008164af8003caddcd0001c0253c80014032c300004b13498001a04066400040b1624001808009350020dc800e09a36000581554f000900b23b000aeb10444002c080238f00262c807e01a4e000a6080529700042c80120ef0d00008080006107b020801607ea14001407c66c0034,
  0x25f50002415112800c8080e567007708800408043eb01ecf0801408001fd0a0a48804603c54c003c08112eb0032c4800208000a33ae8008064a3e2880036080011b0800293015cb5003808027350797fc806c48944c00ae080028d010f5881c808007ed6e8be885880800b51002e88816e0800b15007ae4805ed3983000262cd07c006c08038c900100480281d5e0c000c08003731cce84801e0800329011898800805b6a8000408653e3000030803608016f904296c804a01f3d000060800653469b7c802e080009d080019901d3e9003859b9d8002204b8c40014022f34001c0bdd140066054048006c0b4f9000300800c8302cf10800c6f184800380807027004e28807202c6bc0016082ec1f000468810a01d2f401e40e601c01c802bc8c0500082dbf300085c80120454b8001e1652e4002803f23400060820d47000090803808006df00d2a08048,
  0x23fb0010ebe2a3c00660800d1300ab688036083761b00028c80220802b3d02a9488056784604009a08009fd81dc08843408002a188b6d0808808014330023a081d61efd8400ee0805c7700e11880ae0808e63006474810a0824a3d000068801603d6bc000c04d70c00022297e0001c080062b0026b8801e08001990744fc808a021d68009e029ce4000c080112d050e9c805e080006702f1d88072080341b007d04801a0d8a30001201e2240066084ef35000100802e0318e40014022a9c00120800cf10062188004039e700014080b8eb0003f8804e0800283080095f0063750066080079d00a9c080ba0ca7bc01e60800049496780833a0428c401d0080e53f00374c8046080a9d9003060806c0817f35000558803c01cad0002a04d1cc008a0805e8b0018488050095d28000a08002830f7a34805c08090250086a4801cc5f2a40050022ffc002408081c70005d48046,
  0x80153d0289d880d608015250032948006081d25d0002d0800c080029300bc58806038a2b800540815b41002a90800208016db08d244800609ce00000c08037c900216880160802d4901779c800e8a7420002808003359188108056080060d0041748006080142f021868802a0800059029854800a0800449d635908098aa0900009c68bd4800042769c0008c202d6800cc6502d001f00800641021ff0826a2174dc001a8ea99800c00808d0b00494880125da49c008865df0c0018081e72d000f24802c08001a500e50c801e080179b1bb45080100803191018570805008000c1049c7082bc0800493236c28802c08002bd0165e0806409b88bd00001880bac0ce64003206d280004208016d30099f4803a080cea5000138801e254a24001e08006d3006390806008006df07ee70802a2988e4002a0800a490068588050081c4fb0000b8802e080092b07df048002059998000c08030cb0750108060,
  0x84f643000068800a092b19500000c80b0854494008e0800b9b01222881260800257098c94806e08001fd00953080120867bc7000044800a080074b039ca88002080e6830030dc809c08008cb00463c802205986800240800265c985b080620801813204eec808406d2040082080006508000e937d52100aa08053e9000ba48472b38608000e081dd130000d4802a06ce78005e08148fd00114c805005f204034008002e704b99c8068094e74001019530c000c08798cd000024802004a654003c083bd250000d4800608002413ad770801608002bd014b448002092dd0500002080b2633b94009c0803119000d2c803e0800167015338802a08005ab094f3c80160c8bc80078080040f0068e8800808006df009e78804610bb64008408003470a84a480740800aab008bc480403c462c010e0840f2700015084980800d8504ec00814c74d1d800301a2868001e8175a400940829705000b1c80f60252a80038,
  0x84e30d000180818894a11000a87a42e0001e08006f100319480160802c090016f8807a080688700031c811a6b5f700022b5206c005004f124004c08009250039b48092080017500d93080220800bcb03bc4c808a0805803001c08817c2957600060372220052e080051b1c013c8078082ebc006008072e30007e48016080bc2300085880240829a89000060802a257e5c006c080017b07e33c803c09cdfe900000c800c08019a30015cc805008056150002bc80dc05e7f40018080655f00849c80061619d0006608001bb02105480c80b90a400dc03441c000c082f0ff0000fc8038c303ac003a08020b10027008060080010d0a9a408050a42fa0053294feb40018145164001a08331e5000458806c182c00003a0801ab100254480320800313051dd8801618d46400265cb43000522daefc011ad859880012080240b00d89c80de080022d014e988008,
  0xfc6c400660814e5d000268800a088150900015c8014080074502cd3480120bb5e8012a0231cc00aa080020b061490802808006a3006ea0802a0882be3000144805c0c1ffb700000481440801b250373b4850e0800359009090805a082ee7900018c80260810b5b0036b080180804453007ac0803a24fc540006083f1670002408042036bc4006e0800469007820804008035330024608036486aa40056080062b0035f880040803d0d0050408056087384f00014c802814aaa4008608001332243788084054590001c08007f705e008800808003d153eb9880648637600044069878000c435d00001801ba90002e100000b0800043254ff50108080010111aa8c800e08015410311f88072080006b1c20c481d8100003b289adc806299871000786a0000028c58975800f00955a4d0000188038080149f12ff98800a08730ed00003c803c08004550c8514801e08001fd008d90801e080020b01458c803208077f9001c708058,
  0x67644007808019fd00192c802c080e1ef000de4804c0b56d40026328f9000420801acf1aa9ac80840a0c1c002808001c908001f300a3d5004a08046d500dae0807e080006b055a14822e01c47801f608b9d401340804a8700093481f8080b5bb00023c80fa0481b0002a080121d001164801e257e80003c074a48004408002870a8680804203266c01320425a8007610f23c000208025f9035a88805803cb8800200414f8000a7164b4005a97809000960921aed00002480241078a4000e7d8d20002207c85400380802965040d9c82c408036f70019e48016080268f006af88090080912700f9a8809c08042430298e080c2621ff4037e0804fdb00d42081980815205000410801c080cedd003df8800608d49bf000024801e0803a8700efd08024080035f01510880180802c81001368806c0800b030d6860802408012cd045cd8800e080b3a50009ac80340804f190025a48008,
  0x47cdc000e08015cd1299a0801e282e1400280801723019efc80064847580024688a400054139c98001e080046947454c80020801bd9022ee880520801a89001a64803214bab002e60808a490007d48032080295d0d74e0805805bdd00024b3731800b008016ed00bd688396083753d00047c800608199030000b08006081b29500014c8064081216d0014ac80060800bcb043cb080862babfc002e08008dd002c88805408001e70269a0801804fd1000380802bf3003b80805e81a53c004838ac84015208038e300ca90801e0800cc715a1a4804098c7fc00a208c0ff1000030801a081212b00076c81cc0800fa7040b3c815203382000b80825fbd000330844a08006f7532794805c1f559c000c080151f0358dc801070e14400300f10ec002001becc001c080079f64a55c804a032740001e0c0fb31000004807e08076f100b81880460800eef0089ac8006080007f05fd30805a,
  0x80804b00186c8006080375d00366080b604ee8c007608000f1037ed881ec13b270018608032e900a6bc813e080051b01f60881f408010390035c0807808005d125ec7080d0080061f011e5081f4087c1cb0000588006918b84005408008a5017984805a081e07900026080101008c00008082f0a50002b0806a2304b400684a1524002a0800265080051100a3b9002e1b059400320800bb900953880a00b3cb800c05f6778025a08003df01c5c4803c08c976900005c804c080035b01296c80120808baf0064b08024080001f14bdb8800608006851f971c803c080c3ef003f84805c269df4030408127a900017480180801849002d6c80500803d73000fec801e080c203000188802a0800dbd0033f480a008ff86300003c81ac08032cf02c15c805a4c6678004c256b000024160788001408005cf0147d080280800049dd8ec080323e330c001e080097701efa081ba164fac0152080007f01f5b880a816b75800be,
  0x150628003aa8ad1c010408015372014dc833a08011d10054a8800c080c1490003c0806808036590038f080280802eb10509a08054051a3800fc0818e29000780804814b710004e0800955001c5c80320800a9300efb08030080040711e67080720880ee100001c8060d1bd3c0016080a543007bc08008080035969cef0803c0e1e08003408102fd000690808a0802e3f0010d480600800fd100a764800e080022d05f6208042080c25d000254804e6e2cc0002e06cf9c00ce076d980240c593d804320800b5d007c6480940a2ee6300000c800c0807bc7001104805a416910000e080026b005e8481ae0800d85001f0880b008ed4af0000388030020758008aabce4400640801bef011d3c800e053ec000282bef90000e0456f40028106fd40018113d5400140613cc006a0800517013458803e08003a9020b3480468f34f000140804d65019528801e080009508003770729350040,
  0x8022a301f2e4803216b47800040800683028d4080020802a97032cbc801e0802975003200801202aa04001e0821cd3000b20806a090f205000024801a08000e30768b880280801625020058808626c7c40024028ab40018080373f0070fc805409cccbb00001c804608007c900c8d0803e08001a5049e44801208012b90016f0811408c99800dc019fb0005408f3085000018809688c224002c0800dc70cc634808e080077901486881b20b14fc00423d1a2000d83a5f7000be43ef54009e0800119013018813c0800265792f0081140800025a8ce8880c80866f9700002880e8047028009cbd144000860802bbd01090480f00801541008464802e01f99800360802d4d00e61c80240af41c002c0800647058114800c08003050c3b9c80060804e9b0004888034080016102a2a080a80800259006270804a084e32f000034806a0a6608005c2ec670002e08006df003fcc812808272b90002d481fe,
  0x180000508000656c7a59004404d630001608003a9005514800279724000521107e4001e0808bff012960801a0792d4001e0800b7b005230807608c1a7700006c8006daaa38007418000073f04d0801205854c011e088767300003081801af790009808035ef00230080d0080962f001320800e0806073001abc8010080a47500024c800608004a300e5c8801a081fc7b0001cc810c08006a103ed24811408000bf0166ec81ee081bda30007b8818c080dca900011081900801d99044af080060800043080058f06363d000208000c5058b80802e080025700978c801a4e0530001e2fd374006c08027b3003b84805a08049e70004a88010255ca800504af4b8000408000830800551033d21002608006f15176c4807809f8e4000a04371000440a634c10000088040c815e8005a0f4b5400566a82780090080024b0deb18808e0804561000d448024080364d000f3c82ac07ac340126080006707de8082fa34d6040270,
  0x8034bb000edc8008080751f01318c801608010871b9e88804802dd080072081fd4b000bc480020a4740001810000133c6a10803c6db568004008015c106e0e8801408056e700335080220f22140026952720005216cd4c0132032b08029402e230001a0800a49002df4801c221cdc001208000710b856080260cd4253000004800c18e4bc001ecc8f8000580867c63000030803219ce940036080042d01cf00801e080bbf7002bdc800c3b26ac00302a6d240042080a9eb000a48805e0807e3501323c80140813621000164800c0801f49005d4c801c080059500915c802008002ef0d9eac84541008b40042080260b0102a883b67804dc0090080e1f7000344800618127000180a77a0001608184490021248090602bbc003607f5d800320808d9100607480460a67280030251ef800b60b524c001e0a2ce85000010801008002950453f0800c,
  0x800dc7022268800a0805fb3010af4808a03b4f00140080433900c8b08004080018d027c7884fe07be1c00261166c000360801b6500430c8010a31724000c08005cb01a8ec808c080298f006cd48036080112d006328808a11d73400e40800a7f01165c807008000a3080023901cfa5006e08018ad06118080700800871004620801e2d7a34001407f09c004c08001cf00b5a480e015fe2c0060082a2630001cc827024166c002208014b100de00803c0800dc909a2d880060bd71400c80803aa9022cc48064080b713005a24818e0f9ba8000c029410000408080db0010088020431228001608000890b028c803e073900009408073c100022880600802d9d0ae37881a00800e8f0021f8801c080059f08c160803c0801b410020e8809e02abd4004e042e90001e0804165023c848004080061f005e14804208025e107dd188018080926b002a788038080b39b000c9880e817ae5800624371bc04f0,
  0x296a4000ac044100018176460013425fb98014208088f30025d480da08003550dffc08190080076d002b20812e525b9c00420524c000103263a00018080017f624c9080140801bbf0009c880a65ec77c003208ac8010000b8801e0fb56400d819157c00460806a370100e08012080d495001e54800206c2c8002808019ab1be928803008002330800515019d89019e01cb84000208043c70067b8803684412c00d801fa24001c0809caf00066c801a09fe800118087c96700015080980852ec5000320849e13dd44002a424c7000280805ea500894080240800aa9b3a7688066080050904a37c80c60ee7a00050083097900050080e80800c4100987080201e5650000a05e41c000831b14c00060807f390003408078080166923e6908178080457d000720808c0292b8006408007d3072300800e11cfbc00f4080402500d404801208015b527b1188050,
  0xba4ed300000480960800bb7014db881c808d512100002881020801ec5051224814a080008924565080164555ec001408001b1080050901453d007008032290086048024080010708001fd0678b50042399cf000860c914c006402265c000e080094d00b920802a08000d3100c9c800a08b3419000018804202484c0030398994002cc3ebe40028080072701cd4c8024080529302cd8480360800295042b88806c30d0e0004405145800ca03582c001405dbec0478080139f00177c831408227cf0008e4801e080082700df18803a0800bfb65796c803c093c9c00542ad824002601c208000a0b4714000808b2975000014801e080028dcd31d8807c08678fb00003080143b23480072080018d014abc801e0801aa70062d880660ff2bc00be08021b502ea4080a209eb2c008012bdbc01c079275c0068494d4c004624ee200074080025901c558805e17832c00ec,
  0x83b5430000688114bff0e0003c08e2c010000288036080060d01b9648064038ed400060804285007c38806e0a25ebd000014801c0804dc90067ec80200803c1702a13480de0348e8009c083ed1f0006208168098b3000d208013f9008bcc80220359e800485281c8010a08000a330d054815c0fa16c032a0808e730012288022080003b08000b3076cbd0044080d387006dc4800a080356f02e8d880120800251100f44801808000fb01b21c801e08003d73dc7b88012096a8c0014082f3a100017c80041bec640056080eb310001b881240830cc5000480817a1fad240020080c7750008b480700804859044bd480ce100f900028080273500348080020801dc500368c804e084ac53000320802203fd14006e37aa40004c172de8003008004250292f880060434dc00929c6e680022159174001a08012af22be6080ca01d5d4006608009f5019d4082cc08139bd0008988162,
]

theorem S0 : RSFrame.seg 52999589000000 52999589997800 0x410400000110500114000114100000414410014410104104000000110004010004104410504004110504514400514514510514414114514114514514515551154514555554555514555414515551545555555514555504554455554551515555545555550514515455515555154555555514515514555555555555555555414554555555555555155551555515554555555514554455555554555515455555455515555514515555514514554515551555555515554555555554555555554514555555554555514555555554555555554514555555555555555514551555555555555555555555555555555555555554515555555555554555515555555555555555515554155555555555555555515555555555555555555554555555555555555555555515555555555554555555555515555555555555555555555555555555555515555555555555555555555515555555555555555555555555555555554515555555555555555555514555555555555515555555555555555555515555515555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999588991808 0x0 D0 7790 = true := by decide +kernel

theorem F : RSFrame.finOK 52999589000000 52999590000000 52999589997800 0x410400000110500114000114100000414410014410104104000000110004010004104410504004110504514400514514510514414114514114514514515551154514555554555514555414515551545555555514555504554455554551515555545555550514515455515555154555555514515514555555555555555555414554555555555555155551555515554555555514554455555554555515455555455515555514515555514514554515551555555515554555555554555555554514555555554555514555555554555555554514555555555555555514551555555555555555555555555555555555555554515555555555554555515555555555555555515554155555555555555555515555555555555555555554555555555555555555555515555555555554555555555515555555555555555555555555555555555515555555555555555555555515555555555555555555555555555555554515555555555555555555514555555555555515555555555555555555515555515555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999589 * 1000000 ≤ n → n < 52999590 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999589000000 52999588991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999589 <= b) (hhi : b < 52999590) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999589 52999590 RSData.cov b hb hlo hhi
