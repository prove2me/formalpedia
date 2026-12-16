-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999806
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:02:04.714172+00:00
-- url     : https://prove2.me/submissions/6b132df2-3872-46c7-86b0-699dbe88a8cb

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999806. Every even n in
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
  0x207f00020080006102aad0800c4e3b18001e08033fd000b14800a01d3b80002245e8400d0971ebc017a01a6d0001808000bf080015b03f901006e08005295c49ec8010080345700b784802c9adadc00060839f310000a08028170f70001427300800ca0801c131b83f48044073d5c001e08004c1115d50802807ff80001e08000e30fbf7c8036799d2800680807e7300ad1880ca01b3b402121d2090046e05573c00d8080032b07bebc802808083a700396c804a2c8720004c03cca80008210578006a30395400f008011a700251480440800d69015494804c6bdbc4001a9126500004030d080050080172300d3a88010080116f02ab8880142807c000240673b8003408002a50df5f08012080260b0005dc800c0801f7503ad3480240b225400320867235000238801001fff8006c080003d068f70807825a34015e4,
  0x717c000140489980016080158f027cb480540d03d4003246bee00046080038f00dcbc803e08002d702e748807c0800bf575156080ea47a984005c0800f312e005480a20804f870005b0800a0804d2f00e58c805c06379c0136acbaf800868ba35c02280800409077e3481541daeac029cbb0ce400ca080146f007e1880780808423000438801808a791b000018807202a084007a0757100012097bec00280806c5b000eac801a0802b2704f568800a46c07400da098567b000020804c08003375ff268805a082ec3f00053480380caf24003a0893c370000308044080ded10002f8805e85a4b400aa207a78007c96936000f208016f90184fc811a040d48011808005b302e698800c08007b51eeb80801a6d3b5c001c08016970016a4802c08096d1001bf4807008002bd0e23bc82700225cc028a09a5f8015453fdc00162b18b440006,
  0x801ec100dc08807e031d1c002a351e8800f608000df01d8d48006290bb000680801f9d13c82080040800d8b2bfb78805008033eb000e08800c0810f75000260801c080038b3a0ff880020841a0d0000448058080234503cad4809e08d43c500002885c20595bc02480805c77002074800607cc78003009dd7bb00000880644a82f0001a08017ff005774809a0385f80030281fb8002a0684cc00204f9aa400460849efb0000a8807408b060004e0c597cf000004802208003a9010f8080600284400018080098f032bb0804e0800b150b7c3c809e78db08001005b878006e08035bd0005d4801e08000c5063580803c08401590003088010080fd7b0012488062080025101ff6c811a0802f570046f085ca08004fd0045dc8064080029300bae480203b6a4400dc080c8dd0002ac8042080f21b004128805494e630003209550401020a477e9000008803408005ad2be1e08024055fc8000c,
  0x217e54006c4c7f4c002008015b500730c801003f5ac001408209750000dc807208308cb0000f8803c19576000540837ceb00033884f6080137b18b4fc812e0829100018080800b0002008022080099b00ed9c801808001070d80fc802a080011501627880302f2ae8008c208fc0002a09ac1c004e01f2d000583fa3e000200803161015f20807e080276d002f9c800626d1b8006408005172763f0801813bba00054881f2800fc6d2fc0000e0800151080037300c07d0084080010d08002330975a5017440ec2c00f60812d91000128845008a41a7000098826401eb200054d21ef8001008019b1037d28800e09c85c00a0080095f1903a480244c17cc0060088cfe900003c800c095516d00002480080281cc003a08006a300613880180800a4901513880120810843001194801201ce60005c080179f0607e8801c08001912180d0807208108c7000e7c801208570650001688018,
  0x80009d08001c9041425001e08001c1010ef0805a083c90700003c803609bf7000120805d1701c6d48006dbe5e000cc5e7178002408000a30804c08002080022304798c80cc083343300004c804603e208004e07136400020800a9f006ad8804008007b56d7e68801a4c8dc4003c08b340d00005c801c080336b0507248050080f0cb00011c80b410000c10cbeb4800a0805ed900a638802a1e0c84006808007f708434c8082080006b02e89081a40806fcd0047e8803212a85c00d6094d8802a008002e3020868825e0809c01006c0c80501cbf4c0028080094f003bc4801e08004cfa978b0803c08011a703a18880140801feb00f0508022643b6c012808027ef00107c803a02bc68001408001fd104300800608097d300019c801e38dc9800120f6e4400762e43e803008344980014082c06b0000808042080d60f0007dc801808322570000a48090a39394000c022aa400581bb25c0084,
  0x396d400281eda3400a8d260e4012e08019a30151d08192080071f15014c824602e0c0000a0800c83021b7c801e12ecd0000e0801229001a8c8016087d549000168800c080048b00bd30808a080cd5100030c800c0800095080010d695cdd001208022ed0ee5c08080083ae1f00044080161031dc00d416829c024cb5d09c010c08001f3558c5480b01aff5c002208004b1038bc88036a75f5c003c04a3c400320821a8b000070802808000670d788080b00804ecd009b60817408000ad0b62d88022dc5a2c00120800fa108c4f080780acb60003008003550223808170080450500e620803603a10c004802110c003a0226b0008cc07c88000ab3172c000c03bf340032c7a3c80064080e5370015c08026c5747c05b20800dd5220b50801601a28c006608348dd0001388008a51ee800582d700800120f399c0048034044003c,
  0x800ffd00db7c80280811abb001e8480720804ee901f6388020095ee8000425be700008080006d104bc0800a07a9340014020ad4001c4954bc001219fe180006c8591400562ca0b000180800aed0907c0801c39c73800140800d03002360c03c0808d4100a148805808002b39248e8800e08025e1040cfc80a60d4490006208057770243dc807c080033701bcb480e408033c102b2b481d002360c02f8080b4170007d48008080253d00df3c803004b1f400580835851000114805410edec0080089f5530000648160081454500098480de080038b01ef48800608068ff0014dc80b6952100008a080003b0e2edc80481a0b4c00280ab91bd00000c80240845c1900015c800e1650e80012080a6e70073648018046954000a070a4000180800e950eded080201fa1d0005a08684eb0001cc8054081770d0023a4823423c354010008003cb0a086c818208108cd003c28810e,
  0x8054490210c0801e08031a901fb6c8048080230b088704801e0644b8000c0802e9d00a56080f8080a2790033b080100800fe9018d50800c08722ab000078806c080132738bfe080ae08001c108ee6c8032025160005214cbbc00060800eb10069f08014048e18002808003356565f8802c259be002a4052b480656069554004e0cd6900040080004f08000f10b7691001408859310000588028023298000602b9bc002a080010706331880087cac18004e0b96fc0018277b74003086b2bc002207c6380024191e500012080013302058c80200813553001acc8012080040f020458803408000df080059901554100306e2aa000420803119009504802608006653c5c50800c08002d7080064900d059001e021ac4002408137e7003b74805a080010d1ce940802a1edd1401020fa9d8005e0d89fc00a8974f7c0002080096b09d3e8836c726a0003dc1da6a801be,
  0x8002f5019894801e08020b90026f080a01144b000060800a750fdd7c82066c01a804a8080011b0151f881c261a3dc000e080004f06914880280800dcd03a87880300806cf500283880b406093000500800e17083e108046080020b080022301ee7d006030e154003608096fb010cc8805c080078b678ca0803a08039af00408c80263596200048030230000c20ba7800123725fc0024080134941e0dc800602c200002e07335c0012080106906d980807208006f1014664805c08020fb00a87c80cc0805fd50002b480604233f4001c077094004402a47c00300276ec003633080000300806e150006e08058cb1570004a08d80c001e08000610800623046ca10016086a0b1000054801a4324c0019e08016970605bc856402a5cc01802b2f5c000a1e91980036027264003808003ad00febc8028081a2c006808021730009348042086b68d0001888034,
  0x4f36e0002408043930019c8803e01bcf4000608053ab0004308018025ca0005ad0b24400460800b29071820800826a6100028080014b107ac080665e875c01ce28ba98000e0801a93005c148046080026b03a1d080aacc3a3400463e979000180816c610002a080020800713003b14801c02b3d4000c07104c005408013ff00c72c8474421af403560e7a70002a02163400066f4e10001e08000830b1d64804808001cd080079f00c86d002e12ded8000608003c700422480440c986c001e080e197000608801203a084001e08649b10000288028080d7cb000168802c62b81000403b3130000208000c5080017b0922fd00040834efd00081c806008004817a970c8018168f9c000e0801e4902a0e8802a08008a5a008ac803c74764c00a803142c00a608000c108001cd078571009608289d50008c4801e080020b030378806231edb400a80801b6b194c2c8054,
  0x8001d301265482e2035e080020081b4fd000ab8800ca48b10001208020ff00f7548016080002b08002bd0d1dc1010a0f1edc001e080002506be90801c080028d0c6a08813a087b9d700002c81244e2c64015e178dc0000a08008f90056ac801e084a500018080006b08000970da7c100380808f6500a0d0800616e91400280800d0101d39480624aeff00006241214024a08001257e83d0802c08001cd0149c880b20800761056c7c8056023cd80144c4e7a001ba10000615e4bd4801823cb2c00200558d401180a6a04013e08040b7020c7080d2089ecd1000024805c2baee400280ae90c000e286da8006c0df6700016878d24007419fab40034080073700e5448024080006b08000a308310d00d40800e750e2b94807c08008270029ac8014040bec00f67e52e8001c08015971b75c082ae32bdb4020404ce8c00a20811e9900038880240801c99000a108178,
  0x13f5b801b40292e0005655822c00ba3bf60000281992900050d3bc10001c187bd800e6116864027019bd84030c080971500022c80060806e75006ea88016082ca250000b48090080036d08006830092ad002c0874a71000034800402dc9c0006bf65b0001a0ad7bc00780801dd702a70c807c0801e9505655c801a08027c50de40080040803c85004fc8800c48cf6000780e6cd0003c04ada800e00800061087098813e11fc6c00c4082e8730002dc80aa4bb9e0007ca62a08007808007ed3e2cf880240a4af00072081011100024c809621162000481d877000244d299800260801273001804816c080139d0c906c81f4080016f89369c805204e288006c08327310000c0807808009ef018b108002080044500fc148004035ed400180583bc001a08000b50f57e080040807d09003108801408004274dcb3080460c1eb4003c,
  0x1d43000060800ad901c824800e1b4bb8004c080211309543080ba8ae25c047a0800fa12c3e6883a40236600010080000b22bd80801a3786d4000601a540002a08003a9016504809608086cf0001c08006d2fc640028c9fa7400960800119106de880180806a870013688042080d8f50013a4803c080051b2994e48020a2196c005a080f8d10002a8805808011ab34a47880d40440c000f49bbed8006e34750c00240803bd1002bac806c15f08c00a208008e10467a880640b2a70003608b528f000054802601c1080006a3f31c005e0877e8d0000308012066c240066080028300e2208062080098f327bd4832402242c00d00807a4b000d8c80f63dd68801880803e87010f18800a080018d08003a9049ee5002a0ba4b00066c5f7cc001408e27c004c08002f91e722480480bc96400965b39f800381430d800a6080a88f0010448062,
  0x29211c001e08002e306efd0801808004a30d9c8080320804e3d00bfb4800a2296c801280806cb3002a98802e01a31c004e0801433002f4080f00831ced000060843e0272ac04b008001e711ed34804a080860f00e350803c08046f9002c68802808417eb0000d8800208019310024dc8058080285b00069c8002080e2ff001a5080040aedc80042080260506a71c800801cfdc0048080075772547c802e058818004a080074f020524802434bebc000a0800de7004b78802c08001b71bfce0801208001cd313ccc8060344b3400160800067164130804401fe3805700816af90016a881cc4c9f50000e08001190510dc801e4e6ea8003a088c6e3000024809c1f6dac003608001d32089e080380a29ae700001080240803995001e98803603914c00a2a5db380046080133700407480ea04df88000608094b5001cd480128bb768002008003d70ce3d8803c0809ce9004330803008023a70400908040,
  0x806c7301ee28803008047e1001548801a080041900394c80280e8e9c0048883704000cad778c0074080040912f53c808203e4600734080445100045880420804df900050c803608021f50094188058200058000e028ef40022080033d03d578805a0800e35007af4800e132e9800b20800017120534803c080074f03528c806caf940400480807e05002f948002080c27b000220803c08068ff000308804e080009d08001b10b96cd001e02779000120804555000bd4800c0803a03001c34800a08020ef004ec08084080017f1525f88074187e7000400803109051e708038080373f004ee080480904d1700005080780800a7f00532080fa1fd75404aa08013ff00c9488026cd5b84008a0800851017ae880ca01f254017a038e5001700800df30faf1080a25ada0c0004080cf9b005874800e08005174500f880060d1eb40024080040f0409ac805239ab900008209360001801ac300022,
  0xb444c40008032e9c0040026ae400180808e7500b514801e08295010000d8805a0801aab00096c80662521c8000c031080002a08023a70d0884803c080019900af5c81220800265038fb081b6461d7c008808007c9034efc80cc084302700011480380800607003fdc8052073398005c082474b000170803c0804e790320f880420811269000ac4802e253c3800180801bc5014b08803238b25c0052029400007204b5c4000e1f8500015008013930014e080fa080401b000d14802405b734000c027324003208d168d000068800a080038f0043ec800c0963cc00ba080071f04a44880548608200452368774001e1790800040080035b016e00808c082b96900062880820800a6f91ab8c80360800c89001ed880540c51f000200ea5f0001e8b7ad4000605f1b800120840f6d0000a4800c080d661000a648018080a79300052c806aba23b80018,
  0x88e30009e0810e770001f48138080023301174487b008174a100085c8052c0b040008a030b4c001e080085d022a10801295daa4006808020b90234f4801008004e10058ec800e080041b1501c0801008cd9b700006080484bbe500008080061700a700800c0801565001568800a08086b7000384806609d5a57000018807a3a7e3c007629ca780012080022343ce0c8044142e1c00ba08058d500041880461a3cac01647498ac003a03f240001a0805507003e9c801c08d7ec00f6b4b7d8012c8ffeb0016208030fb03576c81dc260b8400107391c400620227f0006cafd2280040136f6800080802ff500b948802808807a90000488092121654016034d67c019a143660003c080096b2b400882162a568c002e075120005a5a210c002c08001250cd12480120747b0003081e1b0021c080004908001b70346490142,
  0xdad358002808000fb4988e8801a0800d8d0f604c804635b90800060802a4f00875480443e453c00dc02b89c01a003413c00220800e4b00346880620800ae70134d486d0080163301e8648026bba8b800e8070d58001202585400600803e0f00075c802408004cd01b00c80260c868000240802a6b00c74880423e2cc400120803db504e65080107cee10000208003130151e4803008009a313d14c800a085b8cb000138807e29931c00089b6c8c003409338f700000c80080ec2e4000a0806caf00126080300801f9111b2008036080101f00186c80189136440042080008917ee608030080b8f7000d808002080125f02a104804e283b200016151194005a127b00000e0c83e4001e04eed80004080016f011460802a08003ad00735c80420800e8f2b83d8801205637c002c083931300011c80b40f808c005a0709f0002ea9578c0072,
  0x75f648006608001cf01e23480d8083a78100006c807ed0e570003c05c26800420810e530003848078080c3d1009c548054033f0c002601ec50051601a944030c1381e4002208011f500457880240800293027720803008028ed07f2c0803808969000160800463004ca4801457e734000a08006a14ec34880900257b8001e08005cf00b91c8012080aca90042d880240841c4b00006080ce3296fc001e0aac7cf00000880880800aa912b44880481727e8001a080326b09a264801e0378c800182cd568001610ac0400c60801843032d90803eb9c86c004e0834f9f0000b8805252dfac04320800053080052906fcf100f2080cf07001f0483ea34de28004808008830782988058092808004806253800920d04440016262db8009606a79400080cf314001602e5f0000208000c50aeff480282ea97c005a080375d0075188008,
  0x13129801b6084abc017408017d5004494840806ca440012080017b009990805004807000480800c771a16a0803608a92e90000448006a332b8004e0d2a94007e3383b0005e093169900000c80060c1ff800fe08011a7017e0c8006294b000034080099b004218803262a124000422b7ec010a080072700a988811a080b50f0003748150081d3950001e4802e2150880096215bbc0032389308005e31fb0c03fe05f5a001620851ba700002c806a041e38006e539864000451ff9c00240801b2512249c808a024258003c0288f0001a08005e71c6174804c2fa9cc000c0800ac101c07480060803a030004e080505119c000160802665018eac8030083ac250001bc80900a59c8100000c804e49c7580002069f2c0076037848001e100734006208c1e5b000038802a080062f0105f48058080031d2b10dc80de,
  0x2dce5800f8507628003c069ca0008808000c7080059f026a31000c0800b2d1b82f8821c0800053043bc08372bab1e4004e080055163f9c08020080040f09be0080060801ff306481c801e34c9280046080eac5004df48036048cc0002402d108003e0800a612114fc806c063c3400280b799c011a02d5a0014a08024df00396c80020845a630004a8804808006a10b99a8807c080046904a5808032496ef40082978f78000207e82400700c794400440802e19025e7c80d203b8a803660801369007544821602e0f0008808001a532dc00801210ce840050652e4c0048080ae8b0029548016bb2180007a0822031000194802208003d1186a38800c0803c170071708020080150b0075b0802a343274001c080201b034854808c080033527226c81b60800943003b60800a36018c0044080139300460480284d5f2c00241c2024005409631fb00000c8036,
  0x8022e50a40d4803c01f51c009a0802659000720801abd1a240004260d24001408001d335eaa4800408474250004448012080348b000ff0801e026bec00140d5764001c6a08b4002c0816cf3000284800a080015b080072700c7f9001e0804a6b003684807e04bdb0005408013bb000d688030081001b000168809830a20801ce04460c00461c9d7005dc48bec8003008009ad074d7880260d9d140016057720002008131570002e08040a583a000d4080017b08001cf09882900640ed210002629e6fc00040484440050080065b03218c803a080010d04585880d40802fcf034220800c0870d33000188804c0800a75952590800c08021b3001f0880242d6d5000603ef6100026084b2c0012032e60000a0801e13002e2c80780800cf780244c802a08037a3002e9880f8c0b90800480800e871427f880a008008216a5e5881221a7af4007e01ac180100,
  0xea31c003008006f75fd22c801008021c7005f048006080006d053250800802a2800016080098901827c8014156a1c00460804ec1002b208122080871f0002bc804608001a308a390801808002d701f26080560ec93c001e08013810195c8800c09000d900002080fc1e222800ae0eeb5c001603516000660810d11001d9481d60b6521f0000088382080058f08006850047f5006806e7ac036c7529fc00cc08053ff000644806c02dd4c002ec6beb0000609cf9c00121cfb00005c0800edb07abd88046a7bf440024550e9c00086c26b4002801ac7c005408009f50b7e6480140828bbf000a4c801c179364008008030c7001d8c800a08050c90048d8800e085a5ab0000c4803479f50c00260cabf800060800ddb002524801e0af9a0008e081be2d00012c83c2bbd0c0060a082a4cf00006c80146ab49c001085e65400748980dc0018,
  0xa1424002445531c000c080038f00faec80084cc264007201c3e80154080017f027f0082600809a7500844080160800b2d069b4c800e9e9bd80010080033b7945f8802c080035bba3980802e08004e100af2c8032242e40001c080d5b5002c28801a081bdf1000cf480240805f99000a4c801008004d522455c803c0802ab909a0ec80088f9f24005a08000ad161e10800a461a840038d04e3c00901ef37c0400080017f05ffac8276084ed2100006080300801ff300e4c08018080026505c730800e1f1fa40036080835d002278801e080003d8bed4c800a0800f7f0a21c8801208085a50032dc807a2052a0003008003e52bd2c08028241e90001e080008908007c30223bd004a05102000120ca754003a0dfea8004a543674002e080149f00340880b4029a90000e0800a395f8a24817206e670000601fbe4002a080095f31e4b080600b8a70005608005cf063fdc8024,
  0xe6614000c0829e13000ab4800c06ce2400a8025fe40090080433300604c800a77f478001208006f15bdfdc809e080015b014f788090080607900519880d60802f4100062480de080038bbb4c70804e1b97bc000e4587c8006a61dae400362467980008080025908002a503bd5900346283200236033df402160800b2d0024f881b008008cb0052d882d0080071f002d68800a0d6b24002638f25800a203c0c4004c08006d303251480320800b150f23c8818ad735440014080169f001f2480220803feb00058880180800ceb1a7288801208010c90a017c801e1fb828004e080024b247ac4807e080003d83c880c0300802f27039a208038081d3690010d0804208559d500004480040fd71c00200800fe9061f1c83160803ee102b728836608056b100c95480020794d800240802da9000ee0806608493f100015480a8d1b7d4001804b224005a08002770995e08046b3f64c000c,
  0x535bc002a08100070011288050356eb8000614f3d4002a0801d41054568803c08188c30000d08016148f4400380849a3b00010480040800409046134802c0817e7f00263c800c01cad400960800191014f508048036d000118ca6a10007e080654d00197481ee0bfee805e2081c39300068c806a1fa2e000060803e110008ac8014083febf000244803408073ab00312c80488e9a340060080015b01575c80300801f1b1493c4805c088d9c00283668ac00140f931c0012081cbd90002c080160800013080006b15c87d40180800cc70092348012472440009c0800e57173d48802c024d30000a15ede4000c08002f56221c4801208028f70163e080d409d618008808000350ccdf88066c2fa3c000c080010f0162e4801a0b2f70000405f388001a08033350104b4806608025b103e27880ee0800eb10d578c810e3d815004c2080040f16be4c803e080016f4450708012,
  0x6b4e4007a080a651000b188012062cec001e6cc5d8000c080e18900113080460eeaac0026080312d005d5880180ea5f8003a08201350003fc80fc7835c401160800295051b3081f808002930083808088080170f00429081ac08034ff002f48835402a53000520412ec004802a81c00140801ca313064c800608021e503810880040801d5d002400807813c8f0001e085045300009c802c08a363900007c800a01bc48000608000a308000c5028efd001a02069801600800407726b28802606845c000408520c0054080c03b008904819410daac00a6463ab800420804eb50027cc804a2e0a2000c0080006b0272e080160801f0d00447c800630b208000e080236b02aa4c803a129fa8005a0804eaf000744806e08082bd002c38830c1400f00154080026903bcb880181ef04800060809041000b048020081b8930000a480b208012b3001518802a0800281c04f14803c,
  0x2f29000240800977012ab880661561fc00c60801d3f000e9082e808009d91a3f80826e0800d130d11fc8024351b64000c080568302f13c8006080575f009a98802008001bb081448800406f990000e06de44008810722c0036080166f01162880140800eb9005e308042080089f46874c805405acd400d208008a5017060801e7081ac033008e15a7000074800ac0ce10001a0800107080013301e85d003c053534000a08052730013b0805008003fb04b910800a0800101080045501da9d006c085623300006c802c245f44041808514c017a079818002c039cd0008e0965df7000024804e165498003808024c5007f88800a080003d7ed7dc8032080d355000430808808011f50caf208096c1a04c00ae1be598008602c32c003a0ec568000c03ef4000960800e870685a4803208023f912be108012080f45500689c80a20800fef14c88880120800a7f001aa48018731b04007c,
  0x80073705e83082a20683b40006080091d032c8080820800b3f00954c802608ed737000010801044a450000e0c94340022087f3000f8027ec0005e0802b4b012fe480cebed18801fe0800b6502a2ec81267c5fe000460800641009a448036080042506c9d8802c0e9630002a08000492d1f1c8058be5f84000208026050018088064080085f00390080240807f61000348800c0800047055b608008080002f11111080340803f0d0057d88026082c4d30004c48534050b9c00100802309003a8c80020253f00016ab4fd4002a08002dd02feb0802c080085300a7c880a60800f31002b1480729899e8008c0208300010d64490003202b6fc004205f348002a361f3400280bccf40032080028306862080120800199550bf480640800e351f5e648048d28814005c8496ac0118180000708000bf5920ed422e0800653016aa0819aab9e2c001cb6f3dc0002,
  0x80a1ed001ccc8022080061f00c2d080020883d11000064804e08001af03797080100843d3500021080620810d9b000934801c080075701764c8002081603d0000d081f608007bb0161948026bcef78000c0801cf9087e80801e06d05400f60802275001ce8800a080014b0474b4801e62e4b8000e085e4b300004c80b408003d100446c80289cff0c008a025020003852ad1000040800293d13868807803ac08004808030ef044cb88030627648002a08013870018b480380db70400520800167023520802a0b037c002c466b640052080002b3d9230808c1fdb780070080a13500889885ca0800061080a5481bc08d5340048081a3b1000fb48014073ce4001c0a1c04001820aedc003e08003a99dccd080360804c6700084480160b58d800120941caf00000c800e0800641002ac8805208011a51dd27c800e08018c10071f880540800e4b0019d0807e080009720d75480b4dba7d4017e,
  0x8001b7281aec8084061a0c001c085ddfd00009c80140801bc500094488aa24144000180521d000140800095679448800401d82000380350900006080083f010f7c8004061ca40006d3509000080384400018080033d03f1d0801e08a082b0000ac808a18efc0001c080025701e2b8807808013d50af068803e0800823133d148066751db00030080cf9b001310809a0810e4d00011480320800c830446c8802e08044ad03f8f481ac08008152b06b4801677413801d07c289800180800709015db880340802b970099c082840a8823b00000882ec08000e5019620803c51fdc8005c0832485000130804008049030173d0803e0807c1b000ab4801e055d9800220800aab00582c80243b856c000208016eb01c50880461b3c54002008021410008bc803a0800035080003d065e69005a080025701113c8048080136d00e55c8056080137b006f6881ec080385f000c2081021a6cec00ee0861b6d0001808056,
  0x802329002fbc801203f7a8004299d3ac00f008003b33c63448040080397d076d64800e169c88005a08007550041d480481aa59c001808003a91125a4808e0801e2b0028c8802008008a50cf03880c608006a105792c804608004a300474080720801bd703a9d4803208000b301cf18815a99960c00d4080116900177480243f6dfc00041814dc00560815e3b0017608004bc75e8005c0800b8d0d9be0810e06d84c00460801bd10019988290080061100d688801c03df2000740a932800ea08068e101aec482da0807bfd002b50800e080028326a82480340238bc00540f4cbc00064e3f48001808001510d0488803208116770003a480dc080027702c4e48066187c20000888823000280819501000e40802c1dcc08003c27e0b000ca08018c100aac4806208043f9002ab88046d39a1c00140801f99006704801c0801ca3002184803c08003e5004e84804a080fd31000d608012,
  0x8006110738ec800c0d01a4001808013bb07c2ac8016080556f000e108032100000b4ad7c481302724e4005a0804e8b0092e8803608055f300453c801e0ffbd0000e0985f4001e1054d8006c201ca0001c01ff38033876e7e801540800a6f15ff30848e1bc8ec0016080020bad6178801e087a5e700003c8012080008908002091e7f99001a08001c9cefbfc80540800779327334803655396000b408000d321d6b8800a080568d00081c801e0801ec1005a48806647f9c400189c2ea4002ac7eb880008d269b8003c240050000625978c000408007b514118c805c08031c7000fdc80180cd0f4000a080b8bd006840800608001eb04077c805a080016708003cb00b4010026080015d092c9c82980802203120dec81200800af10204cc81ce070ea8000608072d900a584801a1e37e8004009d8d802280354a8002c0803b590004c0800608016bd0036c4809006e5ac0024,
  0x2795c00cc080017fd88e2482fe080017f08002dd0626110002082a3dd00079c803a080009508ef08800c70ec60006608005cb02d894802c0625dc01c60834e5500033082060804c7f00fb2c80180c72c4001803e444007c080003b08000f1073b9d007e0ccff0002c08012471c90e8801c080888500f7808018036b100068080062b00c98080a00bc94001040803299004a4881240803b39020a30808a08015f700140480681c3064002a0bddd8004006aed8006e08000df08000e9765c5d00360c95f00010080125f0034508014080df69001408802203657c00120800053080009d15d7410080080015b03e2c080dc6216a8002a08245390005dc8066123d68000208005e7051904808a080159b1e06d0803c01f53802bc08290cf0004e08348060a50000c0816abd0002288032cef9d400060802c8704701880165cfcdc0276027c30009e08008bf06223c801e02654800280801afb0057a88002,
  0x8004a30031d4804e047f70005c081ff1b0007e8836a3f2004005008047170056b4809008028ed010bac804855720c006a1220a00176ca903c028808716e90000ac804c08000e50923948060080f2b9000204803c0d4ba4002c080079fb5865c800a02dcd8002c06ba7000a0080130d06fe70803004ba50001e08002d7020814802c01b8540018527f6c001008001cf0090b4804404dd34007e0800e210056c881a82b3f0802cc08023d5002320805a0814a6d0000bc800a0803c71027d68802a08000e30d3284800c0ccad400564da4000034080006d03b9e88018080098f0d7388801e0b04e401340800a212164dc812a10000138fb0b081b8080011b886d00806610fb8c002e082931b000408800c08011472c3940804a0800b1138a514801c081156f003984803208003c700fe30802a08001cd0087bc801008029f300486c8072802d58008c0800751022960804c08009770c59b88122,
  0x80c455004d7c8012025b480018080139f00226880240801c4b002670808a0801393040df4801e08001b103ae00807a08c85d3000014809415ba84002008007c303767c803a1cb7b0002c0b95e8000c669bc00028080025908005e700a951001a080dfb5000424804008c8413000024800eb13220001608008db16173c8030022c5c001a06a8a0001c973b1800060800d3f16122c801e080191b038820805a0800abd00507c805a08d52b3000018801806f7f803c20e81e4010e08059b100077882ca0800acf68bcdc81ae599328001804858800307448e8008c0a235000361036fc001205c60000b2080045d0094d4801e08000c513092080021923740046083c58f00021080124be8bc0002652948001c0803215000e108066050d6c0012080259d000780806e080098f00f0648016033468000c082057500066080300801951034b00800208008cb03c52c8028,
  0x3e324008208001370410408090080014b080033506c9614008080005913a510802a08002a50c60448070226a7c000ecc8d40003c29436800100800821002658803c02769001140800b4732f6b880b6086646900003480660800a210c48d0807613e51c029c0659140036080035b009d40800a080069d0255b480120805ae5019bd88014027fe00070084f84d000180816e080146b006fcc811008f59c01c8080071f0207f4811408000c105ac2c809c090ed73000014805e0203e8001e0805f0900839480066fddd0003c080151705200880080800bb92e27e880220840bcb00009c80b673bb68004008018df00d338802c088119f0000808028080288101c470805002155001020837d810000dc801c080224b00b394803608007d3002ef88230080b46b00063884740805999013ae0802e02d96c001a0800b7b1fd2f0809c100001f10b7d8803a0801b730994d4804208004c7227760802408001e7008598807a08023530070b480dc,
  0x26dc00024080c1cd000918807255d3dc015622e7c800800376a8007c0807f43001fb080600f6e7000fe0808fad0002b480a0080065500d8fc8012021390001e232a9400120822f87000570806e080d94f00539c8010080071300252c801255ebd0004205ba1c00ae080035b02e170851095271000060803e65002b4480602122bc003e08001670241188042080387d000bbc800601f318001e089b02f000034800633b1700028470d600084586f980080317978001c0979e0002408021e5007f388032080040f0070dc8036af58c8004204ac3c0010080d5df0017ac800e527c38002e18a68c00860319a0017a5b342c01684141ac0058080077900506483b008bdf41000074800653f480000412a9680060080088320d348803618bb8c00867e0440006635c9ec01180803e870012848080,
  0x80008b028c44803e080139f0014b0801c08004a900a398806c03ee80000608028bd000d1480440ca0ee700000480120214a8009a0800e71002afc80300804b0b0099b4806001cdc400240803029027ad4832409851c700002480680800e7d01cf64803a1c7fa00012086bd7100006c803c080041b00bcf4809008024430030b481e6803da8025a0800fef00224c803008007b5005e048028080035b02c16c80240592740056039440003608001cd1faf84816c081f5b500020480420800125035da88026257df400c00804a1d00271c802e08313ed0004b08014080122b34a2888048897958002a911134007e08176e30006b8805e06053400060800419007800805406eda80042080ff9d000d5c800209da500114150ff80036080006b0dfce480ee08000251a05e082300800a7524fe0080487028b00294080bc03000a1880240d7800001808001150800841011e11003008033fd084490801e0da714003a,
  0x145d18033a080069d234e7c802a08000f1080025101ae51000208057050013fc8082084d0cf0002b880660a9ddc00ba08000e3080019102bcc900780903a8002c080059306548080d20805873001d6c816e7be300001608018b900113480841bfcfc02540800313015be4805e0ac578001223121c0030080002b0e1384800e08d60af000068801810000c1073948800c575a800022874b9c0018080201d000e34805a080071328ab0882cc080125f0325c082260840c610000848072089ed29000030802c085df35000188802808006cd9455b8803008005b353455880180800e57012e88803609669c00140803215000bfc801e08b3d80016080004f1169948036080302301a73080680802aeb045be0801808259550005b080300a6f9000e4081bf79000638804866d02800de0807e71003e8c803a0802da1002d78801eb0f9dc00260800f9500178080460803307000b1c805608006a31bb07880360bb49c00d8080509300f8148010,
  0x80079f013aac80fe0843680012512444003404a90400b00800aed47740c801e08aa8670000d080780ef900002a413b2400300801bd7002e3c80be96fb1000181ac2e0007808043570027f08012080008308abc4803e107810000a129c3c0026080497300037080fa08260170000b480200dce0400dc080010782de5c802ac71c70003001a6700044080630d0054388018d837e8006406723000080801e4f00e180804601b8940014631c3c008a01c13805f81c5858009014710801ca787364009a08001c192fa608032080035500db64806c207e2c000a0309f0004808008ef04ad00802c10c0b80016ce6ea4002a21d998001208001df153eac804a080d21f006e30801c080044903aab8802408800a5000030803894888000540490180060080132d0026c8800a0aad97b00000c808c084c6f900005c808a,
  0x65115401a2080022302fc588012080028314bc5c8012071be0001464fec8002408005158517b0803a086e36f00018c80320800305018bd880fa08000a75a47c48038080094d5a39a48010080483d03d704803c0b7f2400aa04d9a8016c080fb470005d08138080062b04ca40804a080546d0003c484ce16ccd000220f5cf4001808003d122e7448024085fa40048243f9c0080080040f94133c8064096d65100000c8020962774006c0805b870084c480160b0fb8002c06bea0002408070510009388030c2e26800a67012ec00680677e4009a08000952a96188008921238004608000ad08003550407f5000cdb927c002052c00c00100800709475f2c800208007512c7370804e082b3d50002bc806408109db0005dc80de264090002608800350000dc804001bce400060803979000ca8805a030354003608000a325c87881140800dfd0017708384c366a8017a,
  0x8008594963c0818c0c53d8014a08006f1014e948162aa92d0004c055428000e06e044008e08003294c3380806608006110234fc802a080055d0029a0804408003cb2868e8801c3193e000020832ecf0004ac802e080006b03d740c084080352d001608800c0811999000360802a0802aeb000624804a2628b8004c08035b7003d2082d60b71ec00c0080dfa300510c8038080023301632480062968a8010269655c002810173c0024080019100d65c800c08dae7900003c803608014bd09dc988090080062f087d688272c0c73400280800a7b00275480a80cfb4c000833d8bc005a1e50f0000c9e7e48001608009f700651c80240a0014019a04d03001ea08003b9048a4480b60300d0020e09224400180800e3501fa9480240813991000444802c080016f04e79c804208001bb00830080a208001c900c90480041970c4009608007550023888026057e8c0048,
  0xd79b6c003008511f1000334803a05d240002a080062f174abc802008004a9013da4806c09b17c0118080051700a104804808010030014ac8038a7b07c007008001f311ae7c802a0801387001110802606b24c001e0800b030179a880640800095342420802a1c07c4010a08013933f4d38813007de98013807a1a8026a0814c23000234824e080582b00b9d88006bd5e3c004804b2bc00c61d24b0002a01f0040018080fa51000c2c800601fcc0000a083caa30005648014080402500051480540800ac1003284804c0805e85000b0480e40300cc012c0800883002fdc800e08001250ba57880582cc1a80030080009d03b1d8806e0f1e0400107b1c74001808042cb0312b4811c0959a4000c080dd390001dc8058080472901f83c8110271f4c0012102b6800122e1d8c005e01f21801e83deb78007005134800ec08002773bcea08030,
  0x802bc00da060fb00034084f6bb00028880080806415000d18800608023c903f5e480360fe3e00058cd72b00084149b6800b60807861009a0c805803fccc002a08056f3001ed8802604d174004e79a590002a0808b91007b04801e081e5830017808088100006513cad0803208001fd00e2ac807e0b4d10007808018f5005560811e036aec004808001e70101648170080930b00bbe4844208001330ee4d0803e35ea9c0024254da4007c032c64003808041bd00070c8072080715f004fa08010080489b00204080420b5e84002cbf810c001e08035c30006e880be082f8f90003b4807208002cf0067c8815c080035b15aef08002084fe5f000344803c08000711e5504800a0bf7000044178bf800ac0800427007b608066084e37900009c80241220dc000e08005cf00ac9083ee05cc4c005049102400ae2f8228009aa0938c003e080076d012bd8802a,
  0x150d8000200800d8102cec080400231c0005a37dc7c00060800029073500811008008ef1cb8e08088080029300bbb0801808004d502b620803e11311401f80806efb00029c8174080c17300503c802208046a901300880120801d21009414801238784000e097460000580800859a00c508002080045508a67c801c04c434003808015b5159e8c81060809a250011588270497e98010a0c029c004e5041a800181098680046b6c28c006c793c2c00326c877000340801367005688803c080025f080038b03399100603a5b70001a5006fc003a08000e5060168804e080075160480c806213c23800b41d00000028080509f0259b0801e04341c001a0806a7b008e408004078eb8002008059ff00534880120800b65112acc800408509d700006c801a04e02800400804eaf000c1886ce082ef5700019480040801c2d1e966c805c080024b4c025c803a0874680042,
  0x8035b7026c0c802e3fb3a000840800aed28fde8803c080014b08001991a9be10072082d439000204801e265f80017c08165650000b8800a026d84002c18d744008e0a8c0000200a454000124a8b34001c08000df2d2a2480020800fd300f46080d6a6f4ac008c081183d000eb48394080000b080055d1bcf250188083a6f30000a4813c2271fc019a029fa80022080015ba86ffc80480800cf1002424802640b628001eae924400160825ea70009908038691f4000220d98e400363314700020080048b112790801c049698000207789400222f7ff00030285ed00008aba360002808012b905d75080260800d8549660c80ae17409801980800071049c2880dc1a9a0000e0080283d00c14080d60800ceb001d34806608024dd0b8f3880140800dcd0f64a0801209057d500001c805405917c01ce08057d100e81881e618a75400220808eeb0045488054,
  0x253990027405656800c20806f9b00020c804c08b018b00003c8192a9bee805280800b4700190880086a17880030080f937000878800c27691000127d8c54006a0801ab9003678805a0802f41000aec801a08149a70005f080180802f570086c0800a27ae9c00420d7b6800361fa64c00140805a4d00f23c801208061ff00adb08048080827b000760802e080006b022a4c8008070c9400340803d1b0003fc81bc0a0dbcb00000c829c06482c01f20803ae5054e48802a078454002410efac002a0fc9b800180800fb34c34c880047ded1000b69ba4240246044758007608020a10094d480480537fc0020080e01d0009a4800408004457519d480060801f0f11c958804e080004303a04480800801d4104a54c80360802add000700801c3c172800300800097018c18800c084a33b000090805c084d1800040a6a1002a80802029142f4080d8033a30008a,
  0x80118d0133d08004025ab8002c0817c750002f08034b6f7d8000e08004634f745c8060081f12d000dfc800c0802c57072694801c0329c4000e08758000244dab98001608c46c0006080038f03690080060800b5703963c8006080025f05c9b8800226860c005208000a308000e92ef441008a6a023c003008b68c00120803173026c8880541e9c0000a80800a3911c01080680800f5b009fa0800412430800246b64f0001e08101bf0007d4804e0807f310001c8827c080010f080016700f9c1030e13f11403d214c200007e028ea400120800053127a60801001e540001e0324540024080029512f8948012dd0b98005a0a4de2300000c802608035d5009218800a080025108002f5010645002c4d347c00283d8714000e080f121004940803c0801a7b0016e8800c0800cb30144b0801808062d7003b80806408da491000018802408004274b24908054518e08007e01a964003e,
  0x24b414010c080045d0711fc805c01e6bc001008135e9001cd4803c0bccdc000808203630000bc80ca08059b1000e1081220801931017e1c80c64256e001620804fbb010804827c080030108003c7008055017e299e3801bc58c8f0006c080021d0ef4188024080078b045a508054161ad80030c131580086080027700d75c805a03d6e800761d844c001e0800685021f60806e34de04004e0601a800340c9b4000240800e71071118805a0d09d4001e037128005406c4e00026b8a86c00180800d4f0a44ec800a584130008a082f12b000114807a4975b80006271c94001611e0b0003c5f9f28001a0d8b0c01500a2c94001c080110b00333c80aa080042d01c9b887fe0bf4ba1000004808820be0c001e0ed33000089d6ae00024080671f000328803408267830000f08026021e740016080008b01b0a88014,
  0x8001e7080021d09f3250090555b9400660800137080025107da01002008165b90004408010080904300daa080746fc8c800280340c8008c01ea70001008613df0000f080866cddcc006a08042c5002490815208000a3080010d6d75b5028c032244007a080aea700026080be0d8b34017a08002e74159b0807212414c006e080052f00349080a80800a9f06f3a0800c08bbe97000088801c08ee80d000030809e96247c009006983c023a20d2000036035864000c02d2e4001c0800bfb039e948018080023b033ad480241243440024067d4c00601cf584000c0817dfb0001bc8062d79f3803a60800b5d9a2594836e427f40002a0800aa9010d5480360800fef00700080480271f000160630fc0024029904002a0800223cd7f58806c228cf0002a1fd4fc003c3ca0140018080092f1b02948014080037108004690107a5000a080275f0a726880362d0fe40038,
  0x8003290f199c8018068f4401a4080855d0040fc8088149e7400440dbeb40070a33d0400360831cf700022880cc08003b9004bc08026887f8400781700fc0046080207701cdb88084056910044c2de8e8004608078d3010ee4802a361c68002c08ed2000161f287c000c54f75c0002080260b015ad880ba0801f51008d2c801e376388007604d7e400fc085b9c0324080061102211c8042ad21b800622e6dbc0022098370000c02d0180050081b3310000e880180412b800240844bdb000040801808f6155000010805a080015b080025907228d001608000bf08001bb0130b100a40815e59000e98804e080115f03574c802e92f19000e6080035f0b5204828208005d1040060811a080491f0014248192166d78001e2c0b34000abaf4f8003008000b308001b708cad9003802ab380046080079d4f641c804a64a9a8004601c1940048,
  0xd3334076e080003b055d20803a092c341000024802009f4ac00042d285c0024080000d08001391e47f5009e1539e0001005bc80003c080023300c1c8801888ef180018756678001a081e137000efc801008412c300014480620804cf3014e30803a0800f950022ec806202bac800160802c77063aec810208022e501651880060804fdb002b748018064aac007808009a900ed3c8020080154914a85c801803b03c0088081e3ef00012c80120800cb935a55880500449380100287ad800300800e090218e882d80801e3d13bb6881120803637000f6c81bc17814c02481cb1540148912e7c0080034f54002a0800dfd0021e88054083f92f00031080100800e8f1fa6d0801808001cd5e0b60802408114f5000618800c080076d0435c0800808001d3080073700faf100ac08001fd01108880440800d0f097130802a059764000617f4b000060c5b9c0148028dc40078080068302f5ec8098,
  0x54803006401f58100284080f01d002578808808117ef0003488012080063d05e32c800228cfd0001636eb2c004408005cf006c34802a216c280016093ecdf00002480243dcfd4002a0800305080035b00d741003e88256c001c08108a70039b4800c0801931000b6480268bcc28003c0802e19000dd0802408184e70009e880ae4e319c00be622dd000320802f0b006fdc8066215ae00006080d6850001f480281d13840084585d14007808063410069fc80f208002dd00bb48861808062e901ea58804eb353ac000a1b5988002608003370b7bec8004108bc4005a1956c0006c124338006c080d2f100087080308905b0000c2acb28001e0801f49003a5c800c081c91f0004bc804201cbc0002c0e3bb8001c080268f03aa70819a08005e70524a4800c0803a6d020974801208013eb000dc080400800067080008ba6df41001a0800de51a06e480760307e00032,
  0x8016af2a6348814c080091d06287082100809af300835085640434a8004e084b34900024480160886c4100006080120949bc00120807133002358800c08000bf017ac0802a080f1930003b480080be514007008002e3080030101e80500020812943001228800a080062b002c94801808c34c000e080b5730019a8803c05fb60002e029e5c003c08001af08008cb00a04501040b546c000c08000430800139048e2d002a08001f3080023903ab0900ba08051c10058b481240802a6b001d4c822e08004a965de4085ac08046cf042b5880303ebff8000602742c005019db7c0012d184a8002a034124001e4aa748000608009551ebc84803c0801dd700b66c800c4041040066bca4400024837db80052080508300651c809e05e44800306294e80016080116f004d1c80020810b130000e8801008d534d00001880980d0a9800340878d5b0001b0800616a334005072737c00041000065206e5c8026,
  0x805381000608806608006070ee424801209fa1800069185ec005e1641f001aa32f6dc000e0802c3905dc408006080029500b56480180801979000a248034080101f1ec3cc80380aaa1400640802e2d0013ec803247248000903f2ba0002e080445302a2c4804a08011f50311b080c61a2e040016383e08006e01e64400d201cec8004c080448f0010e0807a082d80b0006dc855205a47801b631c1b40046203e50003c0807de9000948804208007f7a8aaf4802a5049c0003c05647800080809cd9001708802e08001fd00cb04805408035b706fbc4802a08007eb2477a0802015b02000123fa8a40016190ef0001e02ab4c0008026854001204616001c6027e1c003e19d7880120159778001608001df0442ec8054080055101844480060bc178001809817b3000018802408001b10bf4c0803c0800133058a588030,
  0x7686b4007a0800c3101e9888018087b48013c41d480018e68bb740060080d7a70008448088080051100675c8002080125f00187080100800acf0157b08018080050302afc0805a08063050004d4801208002e300949880120469bc0084080007119161c800ecb1be0005a0c8ff8900000480f03329fc01803fd40c005e08020890027908026080871d00364c80160804db300c8e880240978300098082702300082080121b999400880ed72c015c081341d002d6c807a080008b07430080820800a6303e7fc801895a87c00360fc96000080800e4b00b3b081567ea89400a60907389000048807e0807277000774822e0800011080002f103e0100420800061080031d02cb2d000e08086410014608048080759d012f1080125ccb1c004e080033503c9b081480efe80036c0316f8001408017d505d38080580c9c9000b608042c5001fb48040080222b083e2c802a080aa3900483080540cead80080,
  0x1db50000c08000e5080013d088039001e14f00400200f1a5c0042081507f00174880540825f910000b0811247f1fc001a081f49f0001d8801201ecd4001608017ff0c4f08804204c3ec00140800ffb00259480ac16773c00b006632c00d60802737022fc88494152cb0000a08057d30019bc80124611d8000808004a301934880181634a8005a02b9fc0012520900001c08015bb25e97880500803d73003098800c080067f10bf70803408b53450000a881b80836a69000178813c05a3c001e0080001f25f8008036080076d003edc8018080044901247480380804831005894800615d088004803ca58002408001010f4f90802a080e3c500724c80180e9adc00060b15800070199da0003c34ebe8003201fb2c002ac9ee90008a089799d000074803008080a50025e4823a08911230001188288035ac800c40208b0008a02b7ac0060,
  0x80283f0aa180800a4a4ec400060820add000ba0803808000fb04c09080302442b0002203fa44001a08067030002d886c606a30c00060800b65a2bf80801e080c42d00016480220800949008a0080020854b530000c480041a13e400020f1a9000360bdc44000a08004c702abd08014043b280024080068302530080ea0803c29009d548046080058f003f60809608050030077f4806006c354000809d30c009a08003ad008a308002a3fb1c001008006ad00495c800e085ca9d000130802840b66000ce080004906926c80ca080774b00051081e8080059506f4a080e40830cd10000e8804c08003a9030a808164070418010807e7a80012082519f000464801c08005a7bf4d5c80ae08000d3042a50802408004450046c88026144974003402243400180813f1900222c80622fa500006043c9400088080006d9bdd50801208354400305a5c1c00023d82a803dc,
  0x80f4630002f48026080059901dbe88012080075501177480040337bc00260871e730000e0803c082dc290006f88010080157d00cb8880860802abb03289c806041105c016e0800c41059da082a677a6a4000a0fa2c0006e08003e56d4bfc802e18dc98002c0803d03006850800a080348b00822c802408002ab00f81c81800802627004cec8120080266908ec74803c2ee7bc010208f7a59000018825e0801db7000aa480140801f0f02452480120c5290004682269c00b01fb464001e08137b9003488803608d2ec000a1e961800320e33240006db447800240800c9d001fd0801e03520c01c0080467b00239481ca0810cd5003160801e0da9e40040080013902382c800e0800115027818801e080103d00a5ec805e08002c5336e1080c0082d563000510808c0835e1b000068804e080026b006d7c800a08101330002e88008080f7d30013888028058f9800ea13878c0036bdddb80014,
  0x80238f00a6f4800a7a3118006c04bea0000e32db44006a080016108001c900ad11007a1033e4005208234c10000a8805662c0fc013005370c003808003ad027b2c80160800e7d038a90803c08011810034088014080015b3217708028125ac003240801d75016cc8857611cba4000685080000020805f5d0008fc800c080158f0e69cc801c0802fb304fca4804a3d4968000a530d3c00060783480008241d4800066ab26c007e02fc600054055f1800360801c5502a6048006053bc000580587d000080801aa70424008018080013d3579d0809a080160f214524802c28b50c008a2543b0003408007cf01dd7880500803623011cc880060800aa944af4c8028344b8c0020080276d00071c800c08358e1000194800c0800be10050248024080102b0059ec810c0832bb5000504807413430c012c106d9c016e5150e00028080166f1969508036,
  0x80e95f0001b88078080f0a9004e9885640800bc30046f083700801813001d1080684dc7a0000408001a309fac880141549d0002408004cd0086f8804c08000df023cd080186a84e0002c0540b8001009de87d00001880361221b4001e9b2740002008009f5131000800408002870800653007c090026494054005a080069d03ed888010b4fc48005408003d7160590803001ce300020049db000c618ee1c008a083b6c9000070819c0802ccb006d38805408000bf030c908036155cf40018048204004203c630005a08010c1000fcc80d20801d7b000b88810a080033b05e0f480d20800071ab57e08012088051f00004483fc03f3c4007008013f3008d3c801e448d28000866a6a8004c080163d062a008024132d6800920801723036de4803c08003fbb8f984800408009ef0019ec80c260d810000c081bc550001b8802a08099d700713c8046080610900028880122d95c40014,
  0x3d55402a60bd4b000201d6a50004008149f300309080ce081cb430000dc802a196520011a31570c004601a820006072f420001408000bf4c4528807203d654003608016090032d88036080204d083ca4800c081916900043c8012089addb000040808a08023e3078c1c80700800b7b1274ac80060800aed09684080544a19a80026080072701dc2c80eac447e80012080139f0e374480100803d1f0006b480600434dc004408005150cb5cc81860803143021fa083d60800a93814cec801a08000c1087c80801c08014bd00cf78804aa9ebd403220834667000570801a18d72400280801c3d178644804e28d790005c08016e10186c88064080003b080051705a2d100080c764000520db6b4000c1210a400ce0800305987958803408000b5080047f051901002a2546040044080059f004c04803408c54f1000024800673b1b00078054cc00014b2182800184adb780030,
  0x18217400700800ae500891c80862dcc400030060ca00012080090505803480122cf228001808044f9001378819805e948008208002690b4b7c80500cfd3c00280800101042234808a0802185003c9080240800d2b022de88074080004708003d1070d0100a20867c8d000034801e0a76800034069eb800080a0641900000880100659e80024639c600044c3ebb8039621230c02a0917e240076080730d0003c0808a0d7cac000e0fc830001c080094d0080e88032080115900277480160929aa90000188008abd1c8001e0802b33002a1c807008006b9007914807e08017951afa60800e080035b3d757c800a0d7df0014c08006cd0506a8802408000b5016490800408032cf00a6c8801a08094e70070948046080236b0142f880d47c3160001e3ca0f4002809876c0006042558003c08003df00651081620435fc00262cfb0000660bd88c02ec,
  0x803c6500511480a60806241009c30826442b508000e080035b48d93c8012080ac15000f8880d01614a8001408009491785e080160801a93000a4480a208028f7001830813e03ffb4009808fbcb300001c801c0800043080006704020d009e087e6f100005081680802bfd00dac0823e0800c0700a7ac80260bf1b8001c08002e7015cc0805c090e68008e348a5c0044080363b00787480f0566b7c0118a39e9c015e084954f00005880060800cc7002efc8214080b7ef001fa4804a0800a1303239080040802b3d01be8880960808a5b00050480420800503cd9ed8801a080035f014e4c8004080009708000c704bdbd009605115000e40800a63067ba881325d3714034e75a128000e0800dc90722b48006080011b080018d06584100420800d3d59e55c8004080006d08002c510035d000e08003fd00c08880ba0810e1700119c8028971844003201c510007e051d4c00a005f3ac000ea4ff4800060b629c001841faac0018,
  0x8001af008bfc8006084e6170001b8803c0807bb3000280801e07457c00341494b4001408010f314d24480282774f4008a080009dd964d08026738a4c00700810d530015cc806e0800503022ad8810c18e13003b00800e2f00ea50804e0800b51202d6c8028080757700021c80783ef814003208098fb000cd0811208289c00060801ca30d29608030080006508000d3b523010038052eb000300800e710039b080d2040cac01b4092ef1d00000c815608002d7014f2880300a12c800200802b970007a880300800edb0014a88040094068001452a7d0000605ae8c002e080952d000318807408000591af180803c080259d0a43f8800a081352f001d4c80264ae9e802340800aab0455c0808a0800397004d44800c03d83400480811999001c3c809a080247d002d3080ce08008ef07f78481008b0ac40002123a10001608004276ef964801a0800ed100127080221f092c01220801dc502174880c6,
  0x4c278c002a083c5db000150808002d7d0001608260d500051c803008000df080015d0191050116084edbb000038801e0838d6b0000d4802e624420004a732b2c002e0800067080024b02b3b1002c6d2148006408008f5006570801a3ce8fc002e0430800020020740000604875402a015818c009601a60800220809b95000234806e0802d07031fb8802892d7f8007e03951c00960800823005cd0813808008a5aaa54080983e36f0002204fcd4003e04b7d000640dcc08000e0656b4000401a6640038080017f09befc804e08002ef00ee78813c0807973002fa080ea080279b00decc830c08053870026f48002103750001e22b12400827ebb50002612560c001e080332b024bd8806011cf680088080b3cb0005b8825201bc54007430b21c00a008a890100002480b4080009508001a302b0a5001408014b102aadc801208067190009b8802a,
  0x8000ef080037301b935000a0816ed90004988056080673700085c80580800dbd1fa2bc80201436ec072008152050001dc80043c12cc002c082b2490000ec80340801051001e9c801a08021dd043f308058080051b01200080540802735005d788030052788003c0801d6900348080deb751cc0066080b9e7000d088008081fc97000a88801202e61c0028080139d1b3924806208000610be33080540801cf3009d88802808001b7122bf8800804fad80022da283c000602bbd8008a1d94cc001a085774f0002b0814e080060d10dfdc80660800871514668820c0a11d2900001081120ddab4001e080529701a3d0800c08085f9003e5880aa0800bcb293074823408007cf218e24829209a1dc1000018800c75b6a00026080076d046ad480ba0802ba503c7a0800c08017950024b8801611112c0038080364d084e3c805a928528005e0800359010524808a4bf618015608058ff0007a480ec08040eb032c54804280d920002e,
  0x8002bd062c84804c08075eb001d4c804e24a92000a20800df30f4efc808a0821e9300022881a608e1b6b0000648022070f68002c0801253126b60800c041fc8008a50906c00be3e82d8000e0890d4001037f20c003208001b7118ce88048080124102bef8802a08001853f985480fa0802fc3064bc0808408005770143b8809608021130010ec80e4183ec4005c23e594002e080015d1a31f085fc08029e304e488801cd6a880005a146694000c080007108002510376ed000c08001c900c5f4809e0800a610cb12080282d513000122dd14c001808167390012b48044080090500b2f48078080690d0025ac804e4dd93800fa08088670024cc800c0809cd9000a74804e3e4900003608002f5009e64803801ed840004236f4c0012047aa8001e796554002005890400280dc854000608013192effe0805a0894bcb0000b480120800b6508a378804213575c0014,
  0xb731bc0026883f18000c038f900078080990d000280802202fe14003808005510044d48022082bf15000228803608007e10209648002196b580058080f3d70003d880c0080869900d458805c808d5001e0cfeb9003f0080003b0800251324dd1001c184218002c8e3c00008209002fb000024808a08032cb01dad8804e86819400f699b5e000ae08a110b000084801406f46c01261331f0004c0823e8b00112880240800bc3007c5080240800dff002e688068030e98002408002b35557d0803a080021d008cc4801a080dd9b0007b880d008189ef000af88008080258d034f5880361b21bc005818eea400060801181008fd0805a08001c101194c800648fff000066eef74003c0801b41012ffc8018045b940036d0ac1000ce01d92c003aba85e0003e40756c00420830bd500046080280a4b50015808013f3003fa0841e2cf2bc0128,
  0x801271281f4080ae086b2090000cc804231182000320801a2d0f2b0c80525a3588000809abc80040021fd800f627090c0002189b78000c73e04000ae24e95400f40800815029ed4850c0d1014003a080333501cd10808a079af40072080082301a328807208008415eb954806e080058f00d2088018a10498006c0800b291c43f0806608103cd002c14800c0809c110001fc800637dd40000a080060d8320d480c608011e7001620802a3180e4000e083649f00017080280f2520000e0a1ad4000c612f4c01601b1b84000c080332b00cec4807808005bf04dcf480128d954000bc080cdd90002a8800a08009711410548318081199b000f0c801a05b9700084080325904229881440804eb300094081b408095cf006c488012084e20b00006c803803322c001e081cb190004a88004080070900828080ce53e784006a0ce4f00018080091d0024608006,
  0x800a6f008374813059cebc02ba047e0001f86fab1002ee9c8ffc011858b2340012080227f0b9ca0803c0e0a480080080263500b7e8803a27471c00600801381014ea4801a080538f0023008004080307107126880142d3b30000408b55370000a880a41f5e8000340801697001b788012078b64005a0801069002040802616f454000c0800f17008b54808208739fd0000a8802008020c5002a688024080b9ad0016d080306d8f5000184472c000d0080be27000960807231f01400807b64dc069c0800c0b00182c81fe1600d800280802f4b0006488008025928001ec17084002808019970166bc803c01a814000c08008bd003a1480309d7c4c002a0801ac90022088006080008902bc14803008001f3080052f00f48d001e3de8d000240801a51000888806808e4079000068803c08b191f0000208004080007f4d2878803008002e3430a58800c10b7e00030,
  0x801b0504051880b008024b50103b88046128994004e0807591011790808a1ce77400080806e03000f74803674cda0000612080c0082084f1f9000150803608026cb03851480480dedbc004a029f000016080060701b8dc802a08007bb0af68080560801949011704804c98bfec00ae08005090887a08156a2d4c4000e0801b7f0154d880060803cf700053c801805897c028e08114bb00454083ee623154002608000830323c880460808e7900d014803810d9cc00b8ae3f3c003e18d6d0006a88af7c0002051b78000c0800eef003c40802211ac0c0006080283f0041108012072354008c08004bd005f44801002a71400b007e56c001c16e774003e0b9e00006a080373f0006cc80027f96180010085dccb0000a8803c080012501e7b0800608091d900027c803808006fb007e04806408000bf08002830c015d004a080747b0072f8800a0a4b43d00000c8068,
  0x80269b05d748810601c94400b4648c3c0332144590007208008290111ec80160f55e0000808084650130f08006080c88f00066480040805453000624814a08028c1002e388044080099b062f208028055b90000209a244003c0800053080033d05462d001601d928000e080958900a8c480360705e0008a080009d08000e306719d004648210000a81f3410002c08002bd04160880a008b33bf000018845e33e5b403c4080319f0008dc804a08249950004c080220802159024ad4801208000d31ca59880440804937006230800408006a3003648800867f4f800300807e6700a1d8804008a41890000188038037b8800060c12c310000048018a9eadc007c0825e8500071480200803dc1015dac800a06a9e000080800a970174b0803a080138b01b15c805a14b7e8000c0801039003f9080260800bb900f80c80847b52340070080672700a0a480ae080c919006a80844602837c008406dbd4009a,
  0x137eec005006c10c004c08bf5b700003c8258442c4400440800e590681ac800c0804255001ff4804e0800b9b12e900802408001bb6167f880600577d8000c0807603008d20803478f5b8003c100000b3e1f00805008483e5000220806008005a7016c60805a2da67c002208044db000378801e083c67d00008480a408006c50302fc803c08043ed0008bc846008000e30a932c801a080904300317880120b9044002a0719c000781d4dd0004c1e46c8000801ae4800280803d1904ba68805a0cd074000c08008217b63e4800e01b290002e08007ed2380d480c2160910004e8f8c3c00306d8bfc0030080031d008c748078080179b0efe6480221a88000002021544002e08015c52a2a6080020f757c001008004072d462c800e0962d6300002080306757000004200fe8008008e9d49000058806ac06c9c000c266fc4003e08003d701f0708024,
  0x434dec0214080015b53781c804414b0cc00f423133c02ea08044170004d88148080067f021618800c21fcf0008646c624003a067b900026bf7fd4003408032cf032de4803e078ec0003608085a30004cc801ead3ae8004002c4780024080bacb003450800e09a804000adc0da0008a06faa4000e548ff0002e0802f4500380482fa08030fb0194a080143887a800d21208ec0520080006702cdfc802c0802e390164e480540808fab00047c803a08001b72693a08144080253d0044888032080121d00205c8010080146f07b8f48026080c4570018088006039604002e01ed20000840b6d0005e0800d2d2778548048082fc930009fc803804117c00780800bb7a7a5bc809605ca58008e052fa40168081a65f0000fc807e080015b0185d08092080248500734c811e08bbf000fc5f19d8017a45b6040054021504003c,
  0x830c9700019c80040801ecb001e0c803c080008b3467ac802c037bc40016090a479000018800e076b1c005e022530002406f738003c08009432741d08036a028ac0012100003b8bd3a08066039ec4000c083f79700045c801e08004e1115140803815dc9000b208174a10001bc800c08094010001a4801e08000ef4ef6d8802c14fcc000220805c7700bbec80500800ec30d349c804c097d65f000024808034ffdc007e16e808007008000a708001c10e29c9006c1877d0036008a9c21000030851c0866a73000168800e0803b2300b6cc801e039340000a82235400380800949048364805a0802e1903365880121b404c001808006bb00245c806064714c00280d9a4c00680800c5f08a47c801c04473c000208074890024c880600a253dd000008802a0800bc301b544803a0800269007d10803608c083900009c807a08000130bb8d0804c080e2ab0008e88158080151f016b58806c08009ad01735080c6,
  0x1defc0012bfa9f800240801541006d4080f60867b35000154802a080124700ad008048080e2c1003ad080044442580014a513c0002408027b3090b48800a09502a100000c800e029b48002e080004927927c8012809b68000214de2c0090089acaf000044802240eba0003c080e68f000fd883c63873e4016e082c23f000300824c080eac50047288042080049d039f9c802c54e98c00580801159086de4803e0843b0d0003e0807007e78000b408003c738e9c880d80800449007c3880080c3d7800a2049bc4001c08003df0292bc80321d2358000c3062e00048080019908002c500e7b1000604615c00242d5bdc00060800065080008b049611003a08032b7000894800c0800f4f19fa64803e90ea68009608421ab0001e48024250edc00460801b9d106c988038084e59f0000388090027fe8010608088930053ac807a081d55d001268844a2c941c03487314640054,
  0x90d2bb00001080220800f2507afac81828b3d0803760808ce3000234804a0f0db80022080061f04c344801a080006108001af113f91006a0800eb90fca1480060800ed5091b908032251264004e0b2a50000c275678033c065f20007009ab0000080803611001ab080280806899000ba080660285b4000c2f217c0014080258d00167c804e5ad408000c080021d0b73a0801028000030800059aa5bc10072033f6c00800800a670ab5a48084832b44007e587818000604f60c0028080189d00510c806201d1b8000a058f2c00f2cf7dc000220802627000864803c0800be900177c801e0943a65000018802a080003d09caa4804873d45400fc086f5050000fc854608025d90022e081080f59d000420800407010d648014080016f03e48c807c7c1304014c08023330010f480120802089083c3080189ee34000100802c9f0029a0804a08005ad002dac801208001af08001eb009039001e,
  0x115c20005002ce40004c10b10800080852b5900023880ba284d74000c4679cc0016263be00066080631d000d44803c55c71c017a08002094e4158810a0800665004cac813602af48000c6c9030003c0801069053b3880508326d800660800b470e923480064c3ca000100bcb8000da0b806d1000004812008005d50162ec803607c5e002402ebda0019c080134f2f1a08800c16f0500042080959b004d1c802c080263b0032bc80820fc510000808009050023e0805a8ad244004603cc60003008003f52a7ec080300803383001f2080b608016af00cecc81920800175024e308102090ca400040804333025f74802671beb8001608003cb13d66480c60801693004a4080121c3194000c0802b690008f480480803c43000e04805a0801d89079740803802c15000042a2478002c0800eed0025f0800aaf0bb4001808003b301224c80ce,
  0x802cb3023a8c8052080795d002790805a33509401be5a778002d00827d4b0001608028286050005a08016d300dd94802a024e28000802a388001024ab4800321e057401a808001b713014c800e3a736800483014c8004c0212a00014080083f7dca5880340797d0003c080ea850024a88050092ee5d0000388106080082300336c8012080651100145883cc080042702949080780800a7b031e00801aab0f2c0030081d2790001c4800c0c88fc001651aa580008080eabb0066f8804608002cf00998480ae29547001b60804ec101c71c805608ea635000058802a08105bb0011bc80280304bc000c08011470e4c2480da080741500066880a0081e6e300007880c60807aa50040a4801408002ef096cac8028080183700192c802c0802405000d2480d80800371007eac8048080024102d8fc8090080013d3a996480960804f070003808018025b1001aa02fcd400c437d7b4008a,
  0x843d8004e0ba6fc0038080cedd0001dc8064200c7c00180803761004ddc801a1355300046174cb4004208655c300006080f8023a70032217c3640014080771d0001e48004080022351e3648020080007f8940f4801608003f1009990809c080005305cda8801e0801b370008f480063821d0008003bb3000940800a85005b68811c0af6d0006a0800dbd00279c808c03dedc026e4633080182058b1c000c080123738f73480400a5a87b00000c8090080035f030954804a109df80010a323d80086080014b00fddc80102f4bf400240800d8502496c8068081cd23000124800491f3a4006e08053b90002f08010080238f019e908018b049c0003256cb64027608037f1005a1081b6081d13b00008c80340ea15c004e080a805000f0080141eaf2800160203f4002603e9e0002a0803feb00052480c605ca800058080715f000810803e,
  0x8174890000c080ce080006b02bcfc8060080abb90002b480ee080042d042f788294080000b08003fd647fa1007e0804a5d0016a48068080b9e700281c803c0819c250001ac8066089431b000070808a02e1fc003c4794bc00a6080276d0005e881ce0800841005064801808000c101c73481ac326efc009408004c108e56c800e83e010001e0803995001f9c8042080a6cd003070801209cdcc900001c8004080036d0eac6c806201efa0000c3df59801424938b400b0080644301ec44814a0801051534170801e080908b0002e480961a64b80052097494002008005d5013da4806a08009ad0022b080a80800139031260801408004eb495f8882bc08080f500534080489ab2d0008c08001b701d948801c0801565036de0804219299c02c00c5d040114080da7b000b24802862d60c00148deddc00240800089024e1480a008001372ee5648014b44c54002808001cf0de24c807802db7c001808000650800071080c4d005a,
  0x2d21800101e26e800500800d0f00782880be08005f300b8ec800e0800b1b0034c0802e7e999c005008da0404c608a5bcb0000188030080a0e500142880268d79f4005408025cf07c5d4801c080026b525a448036146c40003c08621cb0001f8800e08001c101521480ca0800fef014a78801208019b1020004800e95b8f8002408006b9014c50800a083652f000054819ada7ba803ee0801c8b0ae93c801e08006bb003810801408014e7003fb8803cadadd00030623fb000340800b112166a8811603f6ac002e080062301ee4080ce08032ad005aac800a9e6e500012080157f21428480302fbaac004e0800653017b508038100002b3b1e0080120803c170039ac804e08004690053c0803a08012230019ec8056080a80b00116080280801d87184e9080505e40f000760804c7f00ba24802008093b50013b4805411653c002e08085fd00270080d208045ad00651c80320800c61001b38800a08004bd0064bc8012,
  0x8004cd0158c881c601dd3c001808036050004bc819a08008f907adf882b00815d57000bb8802ca5ee10004e09448ff00001c802e08000c508002f50b37490014080f2ef0060d080220800f4f4fb09c802608011c50154008058081212b000ab0806e081fc030009f48010080050b080061f007e6d00720814545000270802408026290603a88072453b04028a0385f000702dde30016201ffd40008885a6c000ac93af8000608052c70048b480b00801d6900315480360a3e10001605ee0c0026b464b800b4a0907004c008780c70000308030c667500044033608000c08000f12b69d0800c0801609001918801c04ff20001e100009501b8ac804408004b109f754803a08017a501eb88803c0823b7900051080480800cc7004920806808005090355f080303933d0006c08003a991052881c204388c020a17dd00008a080356f016a44803a084c945000378803c08000a708000c1092701005a0802b31001254801a,
  0x1b085001380431e000580800061029e50800808001d308002a100b1a1002a01c8a4003a83e24800607617780018bbb58800200805179000e38800408008ad002520801487ec9800880833d130000788012080384b01f9bc805c08000950afba481f608071c3005520806e0a98d4000a0809815002550804e2c97b4000c160d3400600802ab909228c800c0882f9f00012c80623660e00070ad19c0012002208001c80864bad0001508482080817d001bd4801885e1f400420800ffb0a89c8800c39f9e0005a58ef94008e0833287000090800208055b7000484800618e0c00004049b78004e02ee84000808084610003ac8078120b9c007c0800199047de480080c88b4002404ac8c006ac18d0800360801e95005214800c08f7b4003c453e0400bc0802c93000c34809a1f48b0006e26579c002e0800d6903b6e881a0,
  0x800ce52a6b3c803608000b50d4308801e05ba24003a6ad26800120809e2300519c800e3af65800840b111000600802965009290800a6d293c0152080cb99000e68809a0c2c64003202fb60004e0802cad068c2c80540bfd64000402c37c0054046224004e280b9000120804e95005a6c8018ac733402ee0805bf100c960840201ca4c007a080314301b0f88030081ddd700015880841bf1c0005e08035e708399481140b3934004a080848b004328801e081cbfd0002a480044538ac0032080006d096e2080100801181078600802c0e7ed80016086dced00003c80480e369400260800b9315eaa0801202d704002a08001bb0461188054080d537002d808022080305500188480141f51fc003c3b66e4002408b1f5900005c80dc080c43300090c829a08006a3002418801e080010d552864800814b7a4019208007571fd49881d40800241020f9082a0,
  0x1d6100024080275f004518800e085d427000034808e826230001a0e563c00160a0a700042080163d04182c803823007400181ae90c00160800bdd001680809e081650500172c802e0233b800062efbe400300802273106eb48090031854017c88d1ac042008001c13fa79c82d0d7ac74006a08018d905ba7080a801f9e0001e080007108001331319ad007809c1e6900000c80420800551018d50803c3dbd9800143674b000660806c9b000514805e031d28002408122390030c080320803daf00580c806418306c00540800b651ed2cc8008d7b7bc009408018b9115d64802a8451600044080094901619880d208977400168b08480168042588003e0800511002da480c6080332f0060b080108bcb90005c080bae3007a08809a0803ac009c07ec840068082ef4040008011d149fcbc821201f40800c40807b5500edf0800e,
  0x8032b306f3f880180855fed0002388012370c6c0012964ac000280800a8b01cd70802c080144d003d58800a0800eb14c133480202d131c00060800cf7621cb8803a0801d6900171c802a080a7e3005cd0801408017230aba18800a19c4f4001e08000df06e118803c08000672580008084107cb80024080061f4a40908234b1d9c8002014e20801da7c57e402be1f52480208080108703c2588050080008307d8e880160803af3000e3480a2080015b0a6f98808c49f7e0002e080052f003f0c806222c2800022080c31700051c800208001e708002cf011e89007808e99e700006880040800065049ec0803c080023900fdf8802001ede800188193e8007c0800b117108208048080032908b0b0802090c290003a08305150000b48116046d30004008005cb52c4d0801e25c23c00500802173023344826a08017b900f8c084c808002870134b0810208065a10013fc801608001b177d000802608004e115a88c8082,
  0x801c81016a2c805e080bd8f00ab60801e08458a10001148056080135d019f1881ce2bb40c021407ade4000c0800f4d3eeac480680807835000d4c80420807255013a4880cc0800bcf051910802a95626c000a0baa68003008004eb41b3f880180800fd300118880748e0790000a01d514005a0800a6127e4d88018ca9ea80026080049d03715484fe59b3f00004080016f031a288032020df4006402fd84004808000c1177dbc813408007d3002b7c80960803d7b016e28816e0a22b40156080026507585080040800cb9008b98802c084b7630002f0806a1234bc0042080261500d368800e0839b2900004c805e0800e3b5ee36080204ac720001608085b7005fac8006080077900eec88020080ab19006928804608145b700012c81e208011a1019f48802803f5b8001208003fd080050b00c33d001e2bd0b800183318d800380436e80126509b1c0580080f7c0074080663b001aec810e,
  0x3705d4000a080093506021080e67c8eb40030507184002a08035bf07523080240804273001678802a0801b41027c2c80be080329f000f78802a08023030cb07c80060800095080014b5e82b9002c083d37f00008080061423f4000c08497990000dc80cc08e515300004c801e023c3800280803a870009a88014080669b0179b0803c73fa48008a01ccfc031e0de32801660221f403243cdcec019a03da000048546df0001e0844f47000044800a0807cd5001aa080ba08002f900650480360801f9700aa40800e081512700098c8016183eb8005c08011d7027bc0804208105f500056c801608137c90000f0807a04508c00c408030d70007ec800606742800621526b4001008003b9031a648038568fb4001c7e396c001e0800067163440809e01e60402f80800dab1f7b74800e0283b801a408000e5023b308088080520000e08005e700a6b4804008027a70609248014,
  0x80005909218080043e1c48007e0800239026dcc800208001a3043448803c0852499000100804e0800b3f01c214801ea1cb8806cc08004c10c2e70801c4c1f880086080acab00016c805208146290010988054057000000608006851dee84800824c5ec003a12f1b0001808090070018c0801808006d3004b90806008016e5016830806008007570cf99080200dc0d0002e312cb40024080021d08004a900816d000e0800f6b00e59080460df9a40048294474004e17dfa8001a08c68ff00005c80a6ba826800a20801223000c84800806fc3400ca21d65000300800f67151e9080081eb200003412e7d8002c0860c0003608000fb02657c8034080042506318c805008f27d90000148076080002f080005305a7e100366ce1b4002a5f4ea00042080128f0012fc86c60801307017c70800609ba3c0026022568001608001c10184d480143504940090022e740030,
  0x3698c004608004bd0037e0822405dcc800cc08001a30182c080a82d281000289466e0000608000df08000e5017bd500180b17440066050fb800362d2ff400360800c83006e4080440e4688001c0800035628380801408005ab79ff88813201c3dc010008dc29500003c80080648940036086589d0000b8802805f9e8002a0800a7b0aead4823038da0c04ba2889000036652014009877a86c002a4e69500046080499700662480300800cbb08334c809608002771a0ec88012080323500066c807808036ad000eac800e6b9648001e0804831001a24800c080c20300041c80e208004eb019d7080a80253e000146dde8800367d9a0400060694c000160807b19011cc4800c151d4c001e080cd81007140800cd1f0580018080142f026388802c036be0002a0800851005bc480060857e9b00014080ac080024b01ae08802008001c1080032b00c3590114,
  0x8001514df730800c0800b2300b6e8800e1c1314001e0839faf0000e080340800a8b0d8a6880da068e04001603298800a2824a8400140802e330044b4802a33606800d608e0d400183a605c0006a82fd0011a080d2fb00567c83b408126530000cc802cbd13dc0024dacd4c00242994f400420803d1904e63880b408002dd0057808012042f740022080099b1e62b8804208000c11cd634805c080145905fbcc80ae597c80004e08016e501da5c801e080021d33a708836c76a0b000d808005930170e0801c080391d047f888020033088001c54e4f0001202286c00140809a610003ac802808000ef080013705184d002a907f80005a087b9b30000cc807a0cc8680088080035500d27880020800829177c04802a293ff000c408005db40a358803e08042890004ac83b40800e8f0018748118080177700387c8072080078b0025b080421e585c001208059b1003198800e,
  0xa7282400c879a3b4006a082580700025880cc03a830045e193c34003008011d7012cdc80525102d000443e9248001208140350012648054026014002a572788000408000b504260080a4081dc6b0001e880a66d45a4025e4d3d900014080033d00bac880240812565000dc080940800481010cc8809c17c760009001d1c000140803b9f0379b8803c08034370009a0800608d1a3100007c8004954744005c080114500bc848018080071300acb4805815ae8402e40805aa10029ec80121605f8004008124910001f8801208002bd00fe64803e0805bc9001088803c3d7e9000547ffc28011a080010f015d4c82f20d0ef0002671dcec0010080694f0205a4802408004bd1501ec8026082265d0001f0813865984000422cb384007c080005308000970c23ad000e0615b80064028560000e303e2c006a04b9f00072080102b001794801e,
  0x803eb900069c80063b6bc8002608009a90207dc802a080009d08002810cde2900c40800013080002f2aa80103d4421dc802dc0806cf501c420804c08053ef0007988018080854b00db488008080001108000e5236159004863267800580801d53049f98803c927570001208003df1ff71c8006763b6000cc01b858001a40f28c00f0080004f068794810201f010000c93968800a80823911000e188010050fe80038625768000a1230b40018045144003201f7b00028081849f0000c082be0d659c019457ae7400460800d2b00ba3080d25b413c005a89c5c8003c0801021337ec0806e082f1c008a05141000a2092344000608003f10140008012083091f0003648048081cc7b00107c80460800025082140814008010fd04aec080640801051220f388080a4ffc801ba2bfdf4002a07f9b0004e0f01a4001806b9640008080187d0210bc8034,
  0x819e7700064080161d3d0c0002ccb030004e0eb07c004e30d478001c080004712c120805675e164000409d0cad00000c8024080014b07c4c48036088a8804461217ec03fa080044f4af8f8802c6b91a0001e080015d01a72c80120815a69001a00801e080a699000c3480160290e8001840c008000e4dc9b400480804c8d0027048082083fa69000048801e08005a7003c8480a8080804700bcdc800208007730090b88082080262700312c800601f15800020a9fac007edb13280060a10cd800d20a9c6c00040800fb5067dc4803205e2f80022283194000caec2c4001e038490003059d2d0002a08000fb050f94803c0800ffd00822c802404275c012e08021f5001760817a0253b4019e0800ae5019390809419f9f8005c0d3ab0006017683000400804e19017d30804218e304004808013df1e312c8024,
  0x296c800160800175388d0480187d4abc01d008000b3080038b01ca7502fa08b18e300005880124f6b6402a07891f4000a505350012008001990275708002081306d0003448058be1724006c08000f10800209055e9d00087ba30c004c09fc8b900000c8038080364f012afc81b61126400018080139d007330802e08005db07c05c80180eeb5400064c1268005a08357d90005048048db504c0014080079d35a23c80d60806d3f003120801808067cd00d6508014081f99f0014988064bcf640002408016ed001458803c243a8000068ef0440012080066501ca1080180827a000662467bc01e0090ba9f00002481fa02d820029e1ba1340032384a00005409b638001208286d50000bc80420818c9b000130801e50caec002808000df1011e480020817627000460800a08061c7018204801e08013931ebe50801408021b3000fc8806408001c90800469021de100320821b9f00008c801e,
  0x80409100612080126404c4007808022750042cc8048080080f00207c805087358c01660800101011850802c0800b5711a188800a0801bd7000bc4804e1f9698004e0854cb500021c80680802be70009d4802e080017facfbc0828e0800061028a34816e7d34a8008008011a500c9e8801e01eb24007c4d166c011a086a6eb00006080080edd90007001e210003003c570002008026f5002c50802e08000e3017f34802c0806c8f0007dc80049e86a4008c01c5ec0018baddec000c080f0e30067b4807808003f500f92c80960800c070220e881540826437000390827208019a3095f2480480806b0f000bbc801008007db00261c80028739f8001c0801f75003420805008001c900d00080b4cdc80800fc080010f202e208058080004f2d80d0807ea05894008609b0f800d804ceb800100850c2900007880121870bc0002080035b06f4f0809a0800d3d21477c801e0c58800044,
  0x808a790003fc804e0810259003540800c5fabb8000208012470020cc80060814b1900128880a6489d1400240801e95001cd4801e0805afb02d7f8800e0bc84f5000004801208093dd0082e8800c080448300077080040530280068080023b0e1088802a08008410023ec80420802627000dc0801c0538080138080006708000b310c549005c08003010189a0802809d5900060aff3b000fc0800bf501dbc8804408df6c30000108060d12790027c080008b08000fb01eb6900180801a3f00ce08812606f93400220708a8005c0800581003c2080403017a0004a170c9c03ea0800b15036e38803a08126d70003e4801208002a5007260800e08152b7003244801c080004708000711969a50066080009701e30080aa08008bda8941c80180802cff0b4fd4804c080344504263c80362001d80032080a00100031480040265ec0044515d4c000406491400e404494c002a5a0de000d8083a51f0000f0803208085d3001b948016,
  0x3927800100267a8001a080b76d002b84806c022064003c086bdef0000748054240a34000c26a4dc00180a33dc006a1ed77005ee0ebc140114319ecc02b20800abd0036a880783ac7b8000612fa1400080207d4001008490a300048c803216ac18000c25c880000c088220700014880420800ac10108f4802a3e12f0001606bd9c0006279f7800680816bdf001168803c35c930002801ddc0001a08001c1060b9c8016080475100852080200800fad036520803c2aaec8002e0800b5193bd84801406181c00420801543000f208006116cb40046080184d09e7788014080191b000be080960800527021df480540800611003fc4803008244f30002a4806608965cb000020812008047a50045e08198080045d006c7080340890179000048829408004fd080075100432101ce0aea440140080f13d000b9c8114087215d00017c808e0800377122b808012,
  0xc9048001808000e959e038818808005c914ab68864c08021f11271708002080341900e78c800a080335f04e0788012080055101380c800c8fdf9c003c080ab71004c5c80240800e6b13f4348002080de610002188064080023b808710801404335800120526ac001e053cc80016080597b0002c482c6087f50b0000d0800c08006f10052e8802203639c000e080125f00198880120e9674000a5b8f600008080bed900031080480800449013c408034080206500085880480412c800ba25119c002608000c10b50e880c4080254b00540080180800443230fd080a408008bd7f3a3881fc084391f0000f0806c080ea6d0030d8832408000b506939080480803b0300666080180801727016ef0805c0804681019f788018085f1170000388028096a980014084579d000350807c080285b097548802caacc0000460c009c006208022910dc910809408000ef080044f0199c9000266063400660800905002138804c080281300b0a08014,
  0x5de58004e01ec54000e08082f100161080523248c400360800167080049300e1c100740bef180040664698000c0804787000b40801e0802e7f0005dc801e08370f900034880140801777002260806608007551600cc800608233a10006e880404cc57800800817ca10024b8802269485400360807925000288800e080089f62e36c80b4080062f017744800a080025f05e680817ac253bc00c6083b4df000300805408029d5000af880ec0800ce5003080848008005037d938081380f6fb0015c081ecf7000898805e08636df000024800e29db80003c08009c7107a388010080364f0013f8801e0800b6f42ae6c80140807f8d0003ec803a0806f1f0033308050504730004c078948000c08000c5032dc080300473a00104cf9d78010e0b3b0400060b4e30001c08004a900346880142b229000280801997000a80806008032a701f140801e23bb240018049fa4001e0800d2b4bf4688048,
  0x7abf880192950aec007c080074b01362c8012020628009ea308a400d208004090073788004057240005008000bf083c60807c0804a57000768808c0800265010d30807c080a5770084d88012855714003c01c5fc00180801a931bd47c805a035f2800c208145150000d4806a080782b0027c080260804813000b44808a08001c1077f6080464987d4000c082e49900045c80420845e9f0003788078080010701087880180332880012157d0400300800c910216fc800c080042714d534806c0800aa9001c8c80aa080241700719080165efb3c003c0800c9d05670c801e0800dff03075080189408c00038080d181000410801c0c5568000209b014001c08001c11a50bc803808011831aba2c809a08000292cc02880660dbd4400c00a0b84017c16bbd402c40802fd1006e3c8216080c7cf000340803a8eac940060083312500033c800e022e1000a808019db001ae081cc,
  0x8003b3017580805a081fff700026482e23b15e80002030b6c00240800a7b0111d4800a53fd1800780800935011058808008116f500033881180801981057c4881d00434f80094080009d01fa4080660801d5d0744fc800808ee933000014807015060c00202aea64004290a9c000300800b570089e080040852d17000138803001e6180048b27628005008001800a24f65ac0030080d3fd00031480240811aaf00013c80520806d7f00070880d43530f001740800bb90fc458808a080891b0005bc835206e4f0001208009a3007ecc803208069e50002f88054082e8cb0002c080888c73f0005094bb50003a080c6eb00045c800c08001510137f4805a01c6b0008a08e5db3000054818024807c013408832db0001048012080363b000a308022083fe8100009c800209c8b1b0000088018080009712c8c8802208005930039cc808c05877400520800623006408810a18bb54031e,
  0x7942800320a23d4500001480cc01f59402b608001af1acf1084261a985c004a0801b3700ead08054080048b0129988010081459d001d28801e0800821288f24800809df54001c09aefc000c08ed12d00002480b017ecb40006082d817000080801c0800f5b06aa888084080002f7a9940c068236c50004888eaa0005a096d0c0028080e54b0015cc802608036d100251080520653c4006805707c043e080358d0654a08004280f38002c0db2c000100801ab10067e0802408005930e4228801e080976f000ec4806808000f105767c80060463c000a856ddf00108beba60026a0800425dcf6f4819e06d2b0002820880000141e8ff8000a0800cb9017424800858e6a4004c0806c9b00122480780800b3f0069fc80c00800985009984803035b314002a0800377004e488012028a94001a04a0e00046080045501488c80da08008db008da08070,
  0x384ecc0042080a88f000410801216d054000c080030502248480540ac424000a08008ad004368800808001fd747a8880060c236fb000004802a7b2ac800166506c400a208129830003a880443934f0005808018eb10a9a0809e664834005e0804a23001308801226f6c4005c0863a690000ac80300808189000884803408586c001a061910000c08016af02d2a8801e081bd7b000154804e08004fd2c97e0802808004d514d6f0805608017ff003f7c802415e71c001e61b1600094080675b0002b880200800dc7135bc8800c08008f90021a080820d65b403fe1bbce001e40857580188174a580078911ab8000a0fecf4000c080028308004fd00c69d00060bd720000206d484007c91c2e4000e0a1b70d000008805436e0e0002808001b1507c30821e0831a990000ac8010080081500e0c4800e0800fbb0235e880060809c490009748096830c200064,
  0x800b47591c9080480825b9b00078080440796b8002e0800aed0175a4804258e378012c08042830407408030083c4bb00012080aa08f3bc00a6080029500b94082c40814d530006788168080187f1b5928804254663c001e091f9800ec45337000be08009591c446c80a813a424013e080786d0177788002082c437000a94801e01a1e800300800133011468807c080062b903630800e080050908006c5003dc5005a0801ebb007720800c08026cb0007a880660802ddf00136c8006100031301a650806a08000610d05548050080267b003f8c801803f464004202f618000608002e3022de4803a42a878000e08032f300104c804287b438005a0801e0100f55c8024acc594001e0800427032db08006080025f08008db005e4d004608001255ad9f8803e08010f3000f94800608003a90386b0801e080546102baa48028080541301371c84ec0803b21000504802002e57c00d608280070000c0804a0214fc007e08000a7232610801e,
  0xe9670000808021e50173e080360814c450000f480100808735004344801e0800871003f488096169be4003e08205ff000170803a30429c00084b638c000a0805f990049f8801e0803fbf00fd7480369d827000080808c470019a08040b18760006e0820c4500082c80240477d400de08696fd00004083b408005150cfff8811a080005908000652e942d000a080074f199f50803c02851800a80803c010037c8803e0c9884001208003ad01853880040b1060003008003470203408030027f6000720d860c0030080e90f003c6c80260870663000050804009903001a0040b5001b608006b9bbd9cc80ea03e6b000240a508800180806f7d003c88806a08013f9027594802a0800a672274f08026024cc40064080092f1effe480181ecad4003c08003ad0800649005c4d001208000e909033080305f51700002c63c5c002808000a30374c480549057fc00380801b23001e8c803a,
  0x806d0d0064b4803612784000180e0ad0001603c30c010208002a50469e082b208004490935dc8056081da0d000890805408007270035f880b80801625020c588048080044f00cb8881d652117c000408001cd09570c8006080268f001038800e080020b4a41dc80b404645c00b4081f47100037c801e081284d000340802a039f940030080024b0c059c803408369401ce08024171133b8805c066e50001c080006713c998809e08075b900332c800c01db9c006090dfdc014212de0000f0080493d0010e081a421cbb8000c4b1ec00044080009508006f7026189001208017b30108d480d24ede700088080001d1a61608030080080f031500801e08003f50176f4801a13c430007eb862d400b40800fe901092480242d427c001c08012df09f5948020123a7c00de02ad1001980800175040880834c0408780008085b73b000058829a05cb6c007e4d4b48001c,
  0x802141000a9c803a1c3b60001a08008c3003f1c804c0c3d8c00380808d29009164800a2748900002080b65f001b1480300800c4161c7cc801621f9c00048082570f00081081b808060730019c0804e2a8c24003008000ad08000b5057a1d003a080089f008f10800c080040f0317b8805c0800c31006880808a0800bfb00dc3c803a0a99c8001808008270b2ba8811608003d700b1bc805202c148001e0802965004dc480620801da5106fa8802a0490e40034081d0f30001ec807245d488007208000e901785c83d401c754001009a0d7300000c805076436c002254eaa800602126e8000c0802c0f01ec3080622bc39c009c08006f102aed4802409d0e8b000014803c0830f410002bc805a080e3690066808424080065502f9b8800c08001010cb460807e0800fa701a064804808024df054dbc804408019990bd6ac800a08012b9004d28800e0840a530000f4802a080011504d10880100883ad30000788090080a5df00529880ce,
  0x3c1a1c002c0878a4002410361c006676b178007c0800e1d00f360806e03eb3c0004080060d0dbd2c802a1f5018006e042f7c00120207b800c4080c2bd0059a0802c299b880006080b46700043c802e0800059108f6080200823e670002e080b42f918800428f81b4002408015f70024c48082080696500394881980801069021a0883200803e3301e9c8806c080006708002f9038ea100c005a1600244127728009e080035515e6a4801215f718002e08004fd0234fc800e08000251211808034080bd8b009498805a762474001e100000dc38778800cc23d30000604e24c003eb3b528006c5e603000180824c2b00008080ee08021b30050dc80721e8c4001f40801c2d1df1388054080013d08001df0806f100280d9e60002c08007cf0def28802e08002efa01d3c80480b2a34003608016bd0015f08068080b82b00256080f4548988049404d750001e,
  0x80079fc3f0c0803608017a518f3b4802c0c0bb4002e08aa425000060800e433a5c0042081c09f000b0080340f6108002a080062f009774803c082ef5b0009cc8078080565d00246c817a08001d3d85ec8810e08010f3344d9c8026080017f031a80801e08000350f2ad4802860d584004a08038cf04aaa080ee04d2ec064208003ad028200801e39aaf400920800ed5002c20804c8d658800147276600012020fd400286395dc00023e153800280810b8b000678802c0800281a7df40800c725a88004e0841b3d0000a4806408000c108001070df83d0002444bc0005808003c70eca30803e08020470359e480de5111a800fc080036d089a20824403e08800eab57cf4001a5e25b0002e080c8db002c4c834808023bf1327d481bc0bec74002c58867400d6080164f00aae8800c08001a33397b0802c0800fd10f44f8807237ddec004608326800080801edd0022d8803a,
  0x80004903608080462ab76c0056080c06500020880b20c234c00020801d7b0015e080520800e3b0712a482a80805ad300091c800a032058001e02d63c0050062f6c003a0801c4f0cb1d880080809c5f0002388016120f84000e3f98900040080422300e4f08006080153d036d8c808c08014591a975c804e09d7a4b00001084360809299004e84803604b3d800740823edb000230809608035d500042480400804db3000aa4801a0b18f0000408037df002c5880360800db704413c80b40debf400d42013f400400877f450000e4805a0800f7f03646880440800dfd0f66b0804808096a9002380800602470c004008002bd044b2c802408223bd00074481b804c4b4009408ebe59000024801a080551b00286080c60903183000034804c841fbc000e075aa0011808015d70053d0800608044ab0007a48024430ee4012208000a3bab2e8835a0e1c2c01f206fa40003602af04000a,
  0x8035a10031f88248080044fc35608820408a1a0d000020829a083a6e10000dc803004c54c00360ad620001c0800b030056b8801808000651683a8800608c331300003c80ae08002f508003fb0184b10024080253107e4c8800e148894003a080399100256880d80979380084080035f1d6280804a07c84c004e16c370002a0852fe700013c8006080001d08003f1151f31001c1d254802d208a5d40070080c49d0002c4810a080a85f0003e0802e0ad25c01f4080484700056c802208e336b000018800c0802a55009d80802618388400402768c40044080763d001edc83420800cf10053688018525bd800040800f170f58b080060d305c002c0800a570031e480280802e5b09263480ec0684f4002809ec58d00000c801e0801537001ae880140800b6500f6d080182c6b0000b2080048b0ed51c8156080040702c850800808003290123e080040425e80044228190003a08072ef00029483e6080811d0024d081c8,
  0x8138230001dc802a04c62800f00800ec3002f188196043e54018825e71c00d241ce48000c21e950000a0800907026ab480066d8b70001e72e21400260800cb3001378802a080055d004114807608029e9001cc88036080402500087c803802db7400063d7d2000040800fb519ab0880061bfdbc0044080a5e900ac9c803a5fc2b000cc0800e8f0cd5d88134080654d01ff7084a4080193301a4c880b40800d0f49516080580826599000bd080600820a4f0008d0806e0808fe100b60c809a080006503d3e0802a4f0d94005c08007132258b4802808121e100255c80e4080040f00acbc810475ddd40028080001f119a5480440800eb100ed34801e6e70a0000408007c3161b6880080854a610000c88016080094d002dcc80063279f0001405954800b408002656a8d40809608001cd08003cb00d895000a0811d83000180800c08008ad0fb8388044269720002e0800b1bb249948030082ec2b0008f48156,
  0x32fb8001e0800f7f002f34802001c18c001c080074f0055d4805c08001372048b480423752a8000a10000470454d4803677b548001a081cdc5000d84808e2a0a68001408008270ef0e0800a08032350005c480241a328c008408001cf13f77c82ac1885740522080008903ac208050137b4000725f8204001c08005030a91648014080017f0a68748030af94cc0054080081539bfa480a23ab2b00006030cdc000cc7cf6c000a0b34d8000808001cd01d3088022066ffc0042066c60001201fdf400a4050134020808088d300075c8006080014b06bf28802408000f1080013301b751001a7d4f4c00b4081af8f00071c802a0803cbf00d120801e539f54004601c0f8008009864800b20354cc011c03f724012003e47c002a3798e8012a08000b5134fac81c21e4a100002080aee30005a48070053d3c0008,
  0x800065080008306b2b1028410f8b8005e08001b70b556c80200801f4b00c1fc80160810c330015c0802a22a34c003201eb78001c08008ef0d1d90800808166db000140806602f0b40058080e189000ec48062085000000c7acee8001208037df0004ac803c0802a1300a50480361803200070080002b08001e70a9201005008a03130000e080120801979010a848006108050002e0858b890000fc81b829383401ae08010c9002b3881da0873f6700005481d028ae6c010608024dd005778825408005b36fb80080040272280014187b10003a085f74f0000e4805c031c3c001e0805fbd025e98801808fff800226319d4001a0af540003c45f1b800181f9e68002e080036d1cf734801e0812d55002880802a13afc4005a49ecd800aada762c03f68e5c58009a35edc40038087d9d70000ec8076425a78005608003054ca5c4804608004a32f0cd08054,
  0x2c08c800140818625000ca0805e01a39401560307c80030080753d0181088042273504003c080022300ca14801e024d2000420cc54c000c0800049080006b09c54d001e0911a5100001880420802ce9006984807e08006d9009fa8803c0801de102f31080420800a9301bd8c80362c96a0006c08004eb0179e88024080061f021cc0807226865c0032170f08007e0914ddf00002c8016080018d0800469012b11041a08015f700470480320801459016aa8803609cdcc001e08006791beb908024195e38004608024fb00074480b6a2f230002802118000240800a6f043908807809480a500001881080800fa1043458802a08b2e4000808007c301f7cc80520813d47000330801e08003d705b10480e698859800a00800b2d00652880e4080be5b0002a0802a08009a9005c34805608002d71b2ba0807c08006cd17eb7880142aa600003008005090a6d2080160d16940008080061701501c807e0802bbd003de8837c,
  0x80a8b50002bc80340605c400144294b4015a0200a0010e063564001808028df000bac8008741814000c2b59ec000c063184009c0800de7191fa4801e08005170146e080cc08000431e63688018c7af980048080d5c1003ef8803c4e8450004608018d100092483de08019a919ca5880620e7904006608003a901b328803a080009708000bf16ce6d006808075e50030f480a80ff8d40012293a4000222ec74c00080227cc003c08001150315748018080f4db00016c801c080016f03908480500806943000a1c80160807f390009c0802c324608000a71c87400420814db3000b10815c08016d3069f4880120803c0d004344825a08001c9022ac08114080152b0065788066081356100094c803c0805585015784821c0817e25000a3c80f00830cfb0003d480de0801115001300805a08407bf0000a4800c080045500a39c80120a09eab00001080ba080016f53602c80040800407004e6c801401c4cc0052,
  0x4d9f5400121ed268000c08001cd510b8080840827ccb0000b880580efbc8002605c8240040026514007e7fd100010a01ed24054c0803b1101679c801c10eb1c003872882400728bcd68001608002dd0597cc800c47e224006208001c1080051100c44101800873061000040809027dba0005e085c4d700009c801a08001b10c3dd080100998d0002c4069a800100802b6f057d6880180981b9d000018800c05ebf000180804faf0037e080186e40f000cc080004308191880120800dff001194802c08905c0018080b0bf00964c802e171270000e081dacb0003ec80284d1abc003224e800002e08990950000e4804209042000b40843f8d00007881343e37b002442ddb48024008002ab0ec59880240800565018600806e335dc4003a08c983b000090801e9a8c54014008000d30227b480043d473c004208016ed0195a88002,
  0x80016701332080a40c10d800183dd9f800880892a370000d880321b18dc001608003772bb2b8801808297d1000c78801e8dd104007e0804bf7005fa0801e08120370020948002093ce0007808068ed0005b081140324f800e21d73b401700802ea3001a6c83dc080016101dc7c8012023f88001a08070c700028c8010032c1c013a080a80002408002bd084f58800a06615c00080d3ce400360fee58000c6800f0009008104e7000a9080220469a400124b7b4800fc04d07000060305c4000c0849135000384800c8cac9c0008937b6400160817c8f0001388080092bc87000028801689c67c016e158fd001146b116802160800c8901f31482fa080009d080010102758900840b94c00056969cc40036081b9fb001c2880b4ae36400078080867d0052f080603c2dd0000c0800dc9319b888004052770001a,
  0x801ec500d52880640cde30001a081e7ed00170c80be08004cd0030c08102096a17300002480fe08009ad027040810c080177b073668801415fe00010c08008dd0054a8807a22301c00dc082422d000a8c838c08a0a270000d4809a0800409b79f9080560800dd3007fb48018080094f014edc804208000a308005770206f1007008000611d2b30800e4033f400280808ed3000c3c807208040db001b60800c0812605000168800e0804bcb03739c8042204ce800fc6e8ab000340800557002da880f015bbc8023a080148d0250ec80629876b0001c9a837800200804423001d98801e18a964000a0800a850fef58805c45d5b000041adf7800b6185d1c0148080058f010404836801f39c0022c40488006e22b824007e50c440006408005b3024d38802608002cf006c0480060811b670004a0809c081178001605a2c4006e03c8e001000b9ee000022730bc005e,
  0x8045af012cd88014165c8000280e5ef0004a0800e1d00464c819208006fd021278800a0800449211bb48026219f68005208071e1014eec802c074a1400f6082487d00023080a00807a5f002c1087460269b4003408017d500f594802c3a66c4000c0800cf1143ffc800445fe0400240800dab64088480120ae6d8001808acca30000a880740802267030b0080b41800c8002408266b3000fd08024080df3700377880340800883426f60806c080024b05926880840801565025d40801a0801ee301996480882cb11c03741efbb400063ad6d80022074fac005a178a70008cb37b780066080483d03a3cc8016080509f005e8080020805b2b0003a48054080353b00043c8090080980b000ae4827408911e300003c81940a130c001c08015170072fc80742668dc00ac05bd4c00a20801945001728801e0800649289824800c08088190018e4800808003fd023cd4800c01e88c005a,
  0x7d1700012082874d0000c4801e080075710459081b40801459010d5881104ec3980018084c8e300033880460884d85000024800e06c8f0003c0801a8710d548807203689c034e1c2d7802140800623cfb250801e04194c0012163290000608023b1004f2c80560809f8f0001b880a80a5d2a90000088048588478004e2b498c008e340080002008020690074c0804e080309100977c805e08d46770000188012afb06c001e08031c709a0c880482268a8001a08005ad21f3048066080302300e7e880160804d5103cc3c83d208028f7007ae8847408035dd04f44080320800fe91a315c803c08017f5001b3480460810bf50014b88080080cce50063388084073390002e080238f068f04800ca2bcdc004808000bf08001eb02d96d00440800e2f1154a480161d55a8005c080008302fa20800408018d71d194880021abe7c00180804dd70014448012080166d0bf80080305e7ae000360416bc0046,
  0x800685051f98835a0806e03001d2c83180e4b6c0060024cac003a72aad0000c49fcc8000c080d811000540801a081adef0003a480284f47e40006a44030012808008410073a0801608017410020648030474c6c0008071834004608001c9017a1880665a9f9c000e080b7f5002a50809408002cf007b78801408019cf00328080d208007bb006b9c80280800581007524801a4f7f78001091b738001808013d92669b8803c051750000c080293f01fd88804808026ef000738805a043cbc00ec184b8c016c149e140006735468004248ac8c016409caf400ca03e74802f0023ff8018a53f514001a1bec5000424dec0c000abbc218019a080008b08001a301a39d005492f92c0012080a129000268805234f2540006a0fde8002a3e66dc005a08001f7d15c2081380803a4b0009308042036e34000e,
  0x8001a50391888004080089f01e8d0802ac429fc003c08006d9003b0480366b84e8003202aaf40040ab261c003e0316e800280268980026020c5400fc100007f1f772c806a08006df5028f08090118bf00056080127300139c804008000e5080013d3a2c9d0068b73c4c00400800233018c0c800238b8b0003a340ac40030b870040090080228703b34c8096d055100012180000bd01dfc859403186c0258bc2f140014081eb15000a3c802a0cf2c800240b7a90000c08037010338388018086253f00006880220f4f2c00560645680090023978004006bbc8000c0800bc3019680801839ba9000200801d9500c530801e363e5400760418c80018042bb8001408003a108006a10046d100b204ab8c0044045b8400640804c57000624805008137c30004ac800c4a72fc009a01d8b0002c0800a6700198881c8,
  0xd2074001608a498d000018804e0801f4b0127a4803e08008a522b160804208006a100975480460800c73001770803c080d939001248802a0800bb70468b48006080010f06fa98807e08240bf000bdc806e6516e0005a3d507403c01dbf7c0030081e5b100022480280800151026f1c800608023a7007dd0800608063d9000e948012028740000209951400e20802f4100f7088090085daf100010880140952f0001c1ea9f800f60809fb30011f4801809f0e4002408072430008dc80500800989001ad4802a081be6900136080181c1cb00030080015d080024b01d1d10046753ef40006087a36b0000d8805408044fb0007b0804239ad4c016e08001a308002f9021f9100380826c1b0002808012092f24000a02ad980248269d980618b35058001c025170000c097265700001880601a1018000c0802b7b0862e0800c08674830001988032204f1c0030024c3400be08000df60cc788008,
  0x8002a11abf9080360801c55007cfc8016081e4f3000258804409e5d00096163cc400240803577000a94807804639c00c406e6f400020800095030800804e08003f16cd16c805802822400020c9b30003408002f902d198805c266090010808094a50038808028080121f0d8c90800c080001f7764d8803c08006bb306ba0803008000e5158ac0802008005d51b9e0080520824d69000b9480321923f80166080db230004ec8138080336b0007a480960235b001b608003cb004f7482e21055a0000c641ec8000208007270074b4805202be60000e0cb529700000480662e69b8001e24e44c00166b3670000813934000040804de1001b18807408004bd00f7308124080080f003e2880e612bfcc004e0cd0a0007c08006d3003b58815e0a65d40030533d1c0094080c1150008ac80aa7c71d000a0080044f00393080b6082e2470000d481980ea8bc0228,
  0x803df3004604801c0812a7300021c80080800e870016b4808407673c00be080a4e1003cf080b6b8fbf40010082ddc0006082f0470002b8803c0801115032d60806214bb2c00343a2e7c0072080015101afd080560800fa702072c840c0800c2501cc8c8018041e2c00060800107167970800c1871b8001208000f1279ad4805002cca400d00850f3900024c836008042230098c4806626b0c80132026304003008048010005f480380c9b84009c0803d790011bc80340800805004fa4801a6ef980000c080fe05002be8800c08be50003402d5e80032083988d00040c80422d5000003c08048b90007a8804808005db196208802a08001eb0903c48054081068b0001c480b4080014b08003d104567d005e081d0ff0004c8812e0803d210066f4800a337b7800060813ba300012c80900803ea10006248008031ff4008e10000b3076ef0807e02e4640450084caa50000848026080079d403f28800c,
  0x80004903e1b48038080931900d09c800408000df0136a4800c493d4c000c53790c00802ce9e4001608009d91c36688030100000b080006b640579004808003fd090378803c1b47a000780650d000f80800d1f3a1b00810617436c00480803ae1024eac801e08935a10000a880560800b5d02cfec802a22772800c408053f300c1e080540861a8049408000951ea9f0801c081411f001b1880060810c5b0017c480860891199000080804e0800aed00b144804002562c00380802e2d00e9848004080b0fb000204805608000df76a0c08012080055710ad1c802e08007557f6a40803801f09000905ca4d0004608001f34ff2b480440a76e400280805e450278f4837804680c00ae0800c11002880803805af50001c214938001a081b55700013c8004aee6f4007e080021d00e9a08044086398013217ebc400d839eec4024051e30c00220803e5701adc080301182600032,
  0x8c55b5000054803e17c0c800961822fc0012080184d001f88802a080011b06c764804608003ad0048a8805c08000950202f0802a080d37b000bec805e62cee000480800f6b001770810410b4b8000a0800047080006d19dcdd0018064ddc000608107a1000708806e08002f508003cb0105a50054757654004208063ef004ab0803c0db998000a0800f5b1c203c8090080856f00483c80ce080004708002e3175ef9001208007cfc564d4867823fecc0022080076d148e90803604e11400bc08029c302338480702c526c001a0852e7f000038804825361800160804633000894804805fa24004a51eab8002408025271117d08004080e9a100130880027552c400041d12c40036080be8d001f508054adf38800d205d594001e23f838003001bcd8009808058c1002df8800a0b9ff4000c080163d003ce4801808004bd00473480ae0834343000360801208032cb00648c802c0800883012c448004,
  0x9831000a461a548007808005d11235c880ca08000b308001394d655d00140807c1900035c8016089376d0000308008068ba0000a0800dd525317c846a038d3800ac0800a3d022fe081c49ee768001e2f31dc00585704ec005002aafc0010020bec00423c43c800380803c43035cc880460815cad0001a480020800167039028806408000971256a080563890d400c4080664d00815480500800119027d64806c08b74cd000074801c080560f0010a4803003326400c008000df05498480ae055e000008080e5a50034108088080a331006c60800608691c000e04d4f800481c0ef8005e02519400360804d0f001b00815e07694c05320800313080033d007c21014003f5e0008e0c74ac000e0fae680010021048002a04f2e400301f9884005a0358e0001e08003f501a5a48072205680001a062e1c00182f33240004,
  0x8010af0030fc8002025fb8002408003d12d4730803408305b900007880c008901b7000048805c0801ddb0013f080040811cb9002b688006023afc0056083f23500005080960807dbd003a8482d405021406960c6930000808084110011608006080289f005d8c804e098348002e1216d4001e080060d1391a0800c370cf8001408002cf1f67608034080a8b5000be88024086c9e50000308038312e80004e080833300eddc808a0800233009d308052d05bac000c0802a9d04e5f4804a08103cd00128080240806f4d00b07880b8472008004a08010211b80bc80b215d650000c5998c800560b8212100000480b4100a24000a085abcf00027082d20800329024f2c80b4056cd403640800481080079f00507d012c1dde64003e08003770715e8800a0800acf003264802a058f800020081857d0013c080180a8a300006080902300050c8010080a597003ffc807204bc000062ce1be40016,
  0x8000e316e5e081980801eef0013d0801819bc400046046e3c002a58d16000240801cb70017e8801e08212cf001284806e0a028000045047c80072413004000c08003e5005d84803c0802333000c6c800e08012df001468802401e0a0001608030fb000d2c803c31830c00060c579000de08039bf006aa4803608007f7032838800808601a500021880d008003d12c1168806e080085d009844804006d89c000e050ba0007003d2c0008608bc4c00281a60040078097db0f00000c804e0803ed7003af88186093fc3d00000c816a08002e3006e08859423bbb000840801e8f03704880ba0b809c00220896779000030802c032128000c080103d28f8208034080062b1eb4d8805a08010730031448026027b78000a080119b021444801808074b70006b4803c531354001e080004905ebc080240434b800148aead000cc45cb9800180803aeb0024c88016,
  0xb37ee000dc0800b51001d5881989b629802840800a3d09ca7082c2c3396c011c080086912ffc4800608000a308001910e3699008e17f67c001a080057703b48880beb4671400501b87ec00d2080939500b5a880220abfe4001a080b2fd001be0802e0374f4002608003f100aef88012084370500008c803a080215b001920802408013910039d8801208017bf001d348128494f14007066d2e4009e2baca804263993c40072560ee801200808ac7005978804c3c4500003c081268b0009a8802008008bd102bd8810802e9a800580800d81244cc88008154208000a080716300021c805408021c1000864801406b104001c0c7b0c001e080018d080059f0103e1002627ba14000408004fd259b8480968f81a0001e0821e450003e48072081a975000a80802a08001df21654c800c0811baf00248480060800ab5040008801e0b71bc00420803df3018b5882120895ac0402,
  0x8012b902b2008008080694f000250800606a3540010b4210c0068080038f79ae3480a80476240256546ac8000c08000df01a160803e3db3c4000608036e30124a880362a392c00120bb9780052080180700276c804a07b79000340cf4680066a5b1fc001a08005bf0036088034080092f0030c0804a080c7f9000c5c803a0801f97002ec8802a06674400781b4fec00180800529672d2c800c082a673000744807a09732800c0080052700bd58844a06155c01b00803d9d03978480060801163001ec880cc56e52000220800a814ebd84801a564428004c042810004e0802afb0085ec802c02908c003008066070186dc80760800067080023b051331008422ce7800c00802beb001db880e608001c100f32c800c0801e01000b6c8010080022d013e0c80305278140024556d1c0008080032b009d0c80342247e4003c080aceb00600c800e37c1f00018,
  0xdc06400300850d0500034c80420802e0d002b18801c080a0df0002a080661a4f9c000ed79e7800180396f8002a160a54001e08cdaf9000058800a0802ccf06a2e4801e080392304c008809008007c3007608800e080560b02160480302433bc0064080019908003970259a5002c03bc44003c99c964002808011c500a9448080067474000c9e2b1c002e080010f31e390816802d5a00212080010101a1448118526c1404561c8720008a0396e4007808035dd0334d4807408079c900055c800608002e7005c0880180aecbc50000088004153750003e0367f4001e0800241041f7880180800427004ce880a81824b8002e080006b03bb2c800c080a0390094d480140c704c00180fc40c006c08072670021f4800a0800cf1001c808030356a60002c33548800060808e7f00867480762a2a9000fe08014b700139482bc0804a89003d5c8224080134f0117c4800a,
  0x37ebf000d00800ce300c6f08002080044308beac803408012b51b74c480920800c9114db20801632f7e4002c0695ec00240800a632066ec80b823aa2c005a08052c901e810802401c278006e06d81c009004900400120805da3000c8886ae08242350004048078080581500182c805208002ef00dba880060801c4b060504800e081b29500121080e208069c100201c80e60300200052086caa9000024801e01cc80002a0801b2300180c802402c13c001804eedc000e32100800540a200630000108016087533b000024806c080247f00096c8092080314504f61880a0086cdf10000d8800e0803d190106248064080375d00be2c802a0855123000330801a08024f706f7fc801e0800b99b0b3a0807008006d3b93400811652d6cc000a0801ab9004ec080f0ceb620033608221a100014482be08000710277f8803808035b700057880540b3de0010e191c2c000a080254f019ad0800e092bf4000c,
  0x802195003ca8805c080003b08000fb8f8541003608a50bf000094802407e11c00d60232e000680808a0b00187081c80800233009c8080a8057f1002f40800a2105a56880b8080002f30d3c8800808016f91c4c3880526bc214000c0452dc0060080387103e0948030080062f02da4480500810ae900059c80a60800049080017f08b201002c0800ad90c7898800c038bd00004080050b023fb88044080078b1819008024080ad8100c21880840730f000b401bd280004080014b0753c082123e174c003a0811be7000a688002cc995c0006080016f0570088082672f3c00620801da700607080460801ce100d86c8024080068500fe1c80240826df7000bf4855a23500001ec396a88000a06201c0012080373f015450805c319388007e200464001e080008908001a5020601000a0805e1b00a3ec8002045448003a0801edd16ac3480680836e3f00004480280c02ac001a08060530016608004080132d0251888044,
  0x81bacd0000f0818e08003ad080044300e235002a0d89a00018080652f0017b0804c3b8e1800480811fa50028f880320817a7d001c1c801c0800ef90afdac823cb28ba4003c080082301344480f034c38400160206d000721233b400e60811fc900034080ac08015c10090d8814c080085d1070908060a9c490000650a8e4000a0800af101071080360aaccdf00000c80366a93f800d408001a50256d0805a0802717000cdc8058081663f00024c80260874b8700014081fc08004e1b28b28809c08088cf0002108342649f2c00325cd3f80072082136b0001c4800a080026b006330800c0e9aa8000e080006708001a3036f7d007008001fd0236048002080430f005a98803a08224b9000a14806e093d28003a0804109005544803801f2f4003601bc2801f608013d903609c806ec48d3000ac0802f81006498803808001f700bac8802e1196ac004a08002e707d2e8809a08012290c791481c8094dc4001e,
  0x8003010118788004a6bc30003008017b90148b0806608006550724148032080221b009b8080641be7d8005ad251e400ec0801cc90effec80d608020ef006a80831a080b705000b7480100804061015894801e08005db002730802619754c000a080006d080051106e13100d801fb6000140806ff50018f8804601e9cc0018080020b00d5b4803e08024f50a2980805408014d531739880600800bcf044be8803008034bb00506880f00811a910000e8819608016f900276c8252d15ff800140599e000160802359005214802c0b90cc005202c448001403403000660c6c28b000004805208004070296a0815c080028d1e3e28804e08000b308001d31c5445006808011e7017d4c80c6273d3000480216e0000608001f35e3774801e080ca090067e880360800d8b003e14802e080002921c87081e01d49300008080010d01f100803c36dfb80054087c0b7000020809c08007b5cbdfe8802e0808bbb006e4c807408001af01c8a4800a,
  0x83ddff000074800436021c000609d5351000018839e667bbc00c6c74cb0004c0801253001e18803c080019900b4c0800c0800649071d18801208008f5006abc805608123df0001a8802e0800377004074802026d41c003401ad0c00800bf27b5000004801608004a90030d880260c0e6c0016488bb0007e0240cc0048081d0230000e480560808f4b00383882a40802777086f708026bc0b1c008e0806c8f003be8806c039e7000149d1f38004c039c900014d6a458001ea5ffa400840801df500763480467daf78001208136ab001404804ab6228000ee08076b5004efc8188081f26d00061480de44def80168039e4800ee08272350004a4807e326cd0003208058f9000344801838adfc0024080635f00c3348004081069100098480606303b400020807b190039f880340807d75005760810201bd14005c577edc00ca080a3550008d081dc,
  0x800a99005b2c8194084518100023c800406ac74001a0800e21003658801005abb8009808014e729ead8807005320800420bb2240072080027728515082245c90c800d00822c370001688122087fcc7000154812404e81c006c1b80dc00f208000610b5d80c0c6081883300157c80483f1084004608000e3080011501eb89005002010800c408018c7221a90808c06a2b800ba082cd8b00016c8004081563d0009cc80180804859001fd48012128928000822a1080004154950000c01f21800aa080031d04b0c481ea08002f5b9f8b0801e08000a708000e32a1e5500600801163010c5c80080892dc0250080023b6039fc8002080969d002b40816608000a30800119040fed011c021454017213fff8003008000df1c0b78800808127c90043588252823d24002e3d4988002a08000c511b83c8002085c98d000110801ec7f47400240800115080035b043185000a2f02380012467b440014,
  0x1149180072089f3f7000024802009665ef000014801208001b119c7808004089ef8001212ed3c004813530c010208072d70003c080aa02bda40004080203313280480080235e4001e080f6790001888058c370f8003e08e144000a080008936f738806c080038b043800805c6211e8001c08002f9005eb08048080147100d680800608000bf08003350ad2bd006808006d9016ce480840808fab00265480dc080022308004cf00e155013479703c017e19bd80003cbc005800080800d2b001538806c96b0e0003a0802e1f002de4860608022f7000d20806e0801e6d0008fc806402fae400480d32cc002a9f5988004a207f14001808022b70964fc8010080356f00edb48078080025999cf84808c0b8f8fd000004800c0840cc9000064801208018d708d7308036094e7c00520804255000f6080860803d9700e144800c081a7a900044c80dc080010f021ffc803e1d18f8004e04101400a0,
  0x82684b0000c880343f39c000483a99b000b00801223034d50801e7216cc000c4b005c00120246f800460801db700882c804411fc0c0090021a64001002112c001a08008690078d080280801675011100806e0800e6b007844825208301c7000080800ad7c78400b40942b2300000c814a08010b101c47081a0080810019803f500011e35238c00740842f25000134802ebbc3800018265d7001220800df3008024802e4dda50004808014b7001620806208004cf22117c800a080120d005d48802c080020b02df7080420803a5b024a0480a808051e3008aa480ca080010f12c5288066081cb23000f24803208037d500c6688006080280d00d9dc8022b50368000c03201000a44a65b8006a080006708001b705d2ad011c02686c00de08000ef0127a086300800a97272a8080060800b1505cf6c80760802185034ab8800c5949300002d6291c00340800151015114801e,
  0x2739c01260811c3b0020b8807ac1d6e4003c0821ea50002448048091ea3f00002c806a1175b800907f64880084080006d08000b50c3841004e7ecc5400bc08001bb00efec802a03cb48002e53e2cc001e21c2400020a8ca00006c12d3a800520802903000b7c805a08008052abd90822a081c7cf00052481b608004bd005210815c0aaca8004659fe5c0098080132d14ac8c8096080004309e650816008002d701287080805fa83000120733fc0030045bec002208008590616c8803208026690016b481002f130c000208000a3080089f01798100042584f8001208003fb7f419c806608000c504e4c8805003f028000608005950172dc80160805d41004e9080d208048cd007e0c8224042e1401020322400028086e539000030824608033a101c494802a08020c3001cb0836c0817e430015d88036080037708004810117cd005008ecb1f00002c80240270440024076d0c00ba,
  0x15703400540807ced000554803c081a4c700018480ea07e128000607eb74007608004b10c708080f0080ce8f001020802637bbe40054033104020e080010f2d4a1080620803aa90493c48208154134000e0c4ca0001c0804a6b0025088062080018d3466fc807208000670388c081a208009d9a2b6c482280b229c0008080302900ca1c8022032358008a10df04000208005935c84c0803601eb1400600d7e640012184ff0002802e62000500800655002380801e080683b00ee54800c0ae19c001c18a5fc00120837ceb0002d0816a08065a5001f9c801e080007f080079d028fc1000a4d6d9c00309374ac013e35e3b0032a08007c90fb94c8056080042708004c1008651003c080ca93003ed88028080026900d068801e08015bb00627c8056b8eb60000c27051800246ae740002a2c7f040054080e6e30001b4801208121570021a0801eb6e0dc0070,
  0xf7468001e0801f7b006c5c8082123f1800080802c35019c2880781d65180016085217700012c804e1e1da001260800a9f19ad5480c62579e8003608026650009848012080063d528c7880480ceb68039608018eb02a0fc80c03f165c008c0800d690029fc801e18c008000604b9c4016c08005db5f98d481be0b30380028af88b800800800a8b14df58806066e1b80036080064109410c800c080055719ae4c8012081dcf30004d0804608011a501a8448006080032b004ed8806c28482000242e3578003ec3b7d4003608001a316b19080420802159044da48076063900000c0800373018678803c080006508005f30456f1015215c16c00280800347042f6c82129e1ea800ba08c35ed000034812034e13c018408009f705d80481740eab1c00c0080021d0469bc803c0800295008574802c081b20f0000a4803408002dd080030500936d0066d803f0002a080121d000c9c8038,
  0x80046308006230037bd002008008cb0049fc807007824c00080380cc004e080654b022b5880780eeac8000c98b0c00070938760003001b3000032761efc00220258a801280811ea3000668801e080352d00071c80367f00a0000608004a98c1a04802a335b0000480802969008410808a08002b3cd207c800608070ab0016908006065d34001208000b30527208016c9c474002c554cb4002e08007b514f4c0803808134bf00019080360bed19700000481980810ca300376c800603a3480016523c4400e0049e2c034808005cf0579ec85100800133036844803a084cf2d0002b8800e08005ab009a94807009282c00360832567000150800c0809cf1003f4880320800071080017514f53d000408001a305e944800808156a90000ec80100e916c00180824ac1000084801e0825ef10007b080840acae800061aa39c004803dd04000caaef5c0026123c680030,
  0x7e00f400582a34d403120820135000ab0803808001751ecda0802a0804d2901335480600bcc9c004c153dd400ae2675e804dc08d7f5d0000208012080207d016ef4801e26f980000a5931fc002005e1e4000a08447b300013880200803139020318801c080105105b6e080120d8e640026080118d0084b0807c0800f170755888044079f90007208001d3007ccc8018080006b05cbcc80480baacc0112069e2800e04558e801ce080011b08002650b3f25004e0800067a84bb0805e10067400325b1f9000100800199022e30802a0814ac1000384803606c2d0001808015910078c080542371f8001408001cd009bb0802a08048550012dc80fa29a918006e1a51ec0004080403f001794802a080058fd1fb5080080839abb0000e080600800095080013d0b98a1001c96736800b40801db308f400806665cb5c05ee0d555800300800b1b015b5881ce0800aed932e2c8024,
  0x8002c501fab8800e09551c00180f6e6c003c258fd4006674ee8800181c8de8006020e978001e092ad5d00001480040ef4cc000e4b02d8002a5c6aac0046100001d080003d28c969003c08000e91167f08044130048002802eed800500800cf17fb3c8800c041aa0004008000bfc87ba0804e0801f75000864804e6d72980014a0474000a008010a500a50080c80313d0028e05e70c04140802eb7076d3c80785c46ec000a080047f085c6880060800359011b8c804e0800ce3022080805a03bc64002a0803c7100307880f00800b9b22309880600821329000ca8801808003df08007bb003df9003c036210005608013f3037ce4806c0857fc004c08000fb38c154801401caec002808000a7277dac801232b008000608052db00042c80180a538d300000c802a0802605052248804208182530003fc809809640c006a0800641073860801a08030a309c2b48024,
  0x76a6400140b4464001e132308002a0801f3913e6348012618d90001e28071400642a7b6c006e080102126a0b080b208019cf0507e48018371cc4003c0807c190036cc80380800c0b758ce48046058cc80012046f2c00de0dafe8015e080120d1b77a4855204011800e82e7e6800421821e40030080340100072c801e0899991000018801808000830bd5e8801e1191b4000c0cef1c005408001990341c48014a7ea8c00b416f144001e58fe40002202d684001a9b4d48000a0801169128dcc805acae48000329d883c00060dacb000ba08007c91956f48018134c74001e035c90001208149b10002ec800608024cb0026008010024de000ba2b122c02ca080abb900022885642c6c10001e080028108003b900750d006e0808eab0003c88012083621b0007c4801e08064f102345880240801b2f0008b08034,
  0x2e4d58002a08000f101cc64802a08008691f2d008034397338008c08007c3004280805e08439930003b480f008000952f9eec802a0840ab90000f0800c7ce948003c0800185015000801a1be68c00660d1b0000ac43b5b800380807ce501799881120801c09005ed480ce057bd804fc08003770289808030058da0005a1fc0bc00bcd3052c00180774740006278fa800c02f1c58001e01d02c003a1bc498000c0b10f0004884fea000aa15a13c013c0803d03007e54800e080259702517880420800ffd4c27b4803a09db00005a22f1340168918e34007e02808002a60802f83040b2481e808003b92f5bd480a008015c5007ddc802c0801253005d7c80402721b4005404e2ac00060805c29001008802008006ad1e377880de0800e710032a4805a0645f8013e0803481008d7c8072080b807000aa880940340e0005a,
  0x7d280001208009430576cc80060809085001f50803605211c001a08006472b2d3080180801a05000980801008005d503f7e0808c080580f021e4880300832e390000b880f608192890005cc812c0958c4011208fb8006182ef050011608001df02aecc80dc080105103cce4801808043570040148008114f1400840800f251a34ec804c0806fb501d1b4806c080035f014c7c80020801a0300c2b0801858198000580806da50072308042080042d0e8d7c8084036b6400081c2b7400183c04fc000a08078dd0062d080320801b6b02951c80ca983748002c0800089080008b01a1210028080524b000510801a2f71fc003003f74c006008093b5001934800c080df8700080c804603c8e802581998a80050080044303bc18818a0c887403ba080120d45d98080380800cc70678d080600d47b0003c08004d50a3d6880b809145800180329280014081d1fb00013080060800d2b2fa6dc80ae,
  0x928d0006008003d100a2d080162b6cbc0006080044901ad788002a5e9fc015c04c3cc001808024dd0018d480420e1f580088a1cf58025408054a900e15080120800dd301fb04804008001c113f194800201ad68004c5dfcf000201f087000a8081f9ed000c80817a139814019e0800241014bf082e0b6a2700006026184000e01f898000c02a71000520b169c006e0800b0303cfd0802ea1b6bc00c201cbd000960ebf7c00060800dab04de888052b1489c00187ab43400140801db71bd57c800408002d7067e24807e0b6778003008009f763f558805a0ac2e3d00000c80440802353013de4837e080010d2ebbe0804608000650424d4809c0810753001a7c80a208000fb08002390a44790012080030100954c808a08005ad4bf7e0806608002c503519c80508b8b5c003c08050d50011bc800a2134c8003c187590003c0801537090858803c,
  0x85e1dd00010483c008074b100643c802808002950074f4802a080109d221490801e0801afb08559c80066be008000c0800373048d508012080098f00e6048006080041b08005fb00a621006c0331c8006c01a1300012116e5c008c080e2570004cc81ec4ff13c002a0a805800522778840054046aac0018080030106e91c8032083d2d7000068805808001d30fab18804a080854f005b1c8030080747b00191c80066cdb280004a88370002a0801445037464803c09ca9a700000c8042080026b0e6fa0802c08017bf003718804676803c00720804135003c48801a083353900004c800a0800ce5026790801e08024cd0017dc81fa965320007c09fff3300001884320802a1d005e14829a080009d08002bd134fd10008048140002ac5b21c002208002f526b2a88084199920000e1416f4001061ee64012c01f64400080800685018cec8006,
]

theorem S0 : RSFrame.seg 52999806000000 52999806997934 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400410410100151540514011155511445455451555551555555455455550455451455555451555455454555550555455455455551455551451455451555555451451551555455455551551555555555555551555551455555555555455451555555555555554555555555555455551551555455455555555551451451555551555555451555551555555555555555551555555555551555555554555555555551455555555555555555555555555455555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999805991808 0x0 D0 7690 = true := by decide +kernel

theorem F : RSFrame.finOK 52999806000000 52999807000000 52999806997934 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400410410100151540514011155511445455451555551555555455455550455451455555451555455454555550555455455455551455551451455451555555451451551555455455551551555555555555551555551455555555555455451555555555555554555555555555455551551555455455555555551451451555551555555451555551555555555555555551555555555551555555554555555555551455555555555555555555555555455555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999806 * 1000000 ≤ n → n < 52999807 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999806000000 52999805991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999806 <= b) (hhi : b < 52999807) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999806 52999807 RSData.cov b hb hlo hhi
