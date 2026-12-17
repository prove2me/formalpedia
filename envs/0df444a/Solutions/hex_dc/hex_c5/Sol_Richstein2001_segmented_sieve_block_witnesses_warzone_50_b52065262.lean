-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065262
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:45:50.880486+00:00
-- url     : https://prove2.me/submissions/01a503c6-8ca7-4ae7-9cec-00e917a00a53

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065262. Every even n in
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
  0xb02e4008a351ad8000c080009d0c75a08064b0d1f8002a08037df04d5ec8042080024109204080360d98840032080051b06fb90800a0809ef500d35c801e0807efb001620808cab30e8001c128f700002035c2c001202b238001001d328008c0815f230000d0801e11b8c4002a74cf20001e6f0b4400340800295018414800c09945c00ce080136905edf8807c04bbd007ce08006d301b6b48002080763f000f708036288a7c001008004cd053c1c8008087d5c70000348016082c52d0000d8800898f7e8012c080063d003bc080100800eef0068a0803808005a7002db08018080202d0db280804003d5000008080009d08000d3896ed1001e06c82c00180677740036c6ff2800180bac38000a081650500171c800802f56c001c0800c6d017ba4801808120d3000954804840386c00e00800455003a048060080c811005b9c80940b439c1616,
  0x80014b1ad24c807a03e5c0018c08a5a850000c880340801db301cec0800c0800cf71206188006085539700003c800c2fdcfc0056ad20e8002e081bea70001ec80142d3e3c001e06d958000a08018c7018abc801a0829e9f0007d08066038d5c0070a4b34400500843a1d00007c80be0709c80050081104d000418800460b16000ba080123738631c8128026fd4026a0813379000ea8806406438000a40a155800ac08107b7001020806c08c28f9000018819a0800cb3001304805808000b301647c81400800cbb21c53c80f40805383008ff480da03fc580028033138001a0801bc5042f1c800c127bf400360800f5b334d00805a0802c6900416c805e080170f017730805c08030c70011f88022080665b00ee1480304acd84000c455a6c0060080ef9f00120c811c279c3400b208001df0d4f40828816d55004042b8998012c08000c1021b90808e02aabc00d4,
  0xa48e8400320800119097000800c081593b0003e8800a0874bdb00003c806ecd7c38005a06fa0400486ec36c013208035e7004cd0801808664ab000160802a0801f1b001bf4801006983400b4080015d0588cc800c2fb77c003c08e4dc002a08af60001a0801a4d07f4a4802a08094e700131881d4080016701fbd08064b823d8013e08a21b70000cc809c0872d3d000024821c08010a300239480ba0c055801f208705c700006c803c0803ba7001fd4800e080014b040570806003613000240cf3380094050e20010e080045d27912c8006080071302e1b880060861bb9000084804a0807b370003888078080100338d008801e5c0a14006608104bf0013608018064ab0004e0ac57c004c03b6040002c3fc0800c0080061151593881fe0818afd000824806c08001d34563ac80460800935b33d7880cc0282c000aa0800377233a74837625d280006208009a92a7d9c8004,
  0x86c46d0001bc80241d019c000e08016e5000ca0802e086d58b0000cc800e080f6670008788066080050b09c82480b4080021d15322c803a080006b6c3d8080540800be1009b888044a716b000be08001070374c481e00f5b2c0050488b040022041a90003869bcc0003686c21c00e208159c10002d084620806011019d1c8198080006d0cae54800208000fb080016f016029004209490c00360802b6f00b04880280800a750169f8801409edd6f000010801e0bcb94004c13029c001e89e3e000560814863000134802e037758005c0802b270030a0811e080139f0324cc80023b22200022080092300e0dc801a0f8318003c0d79b0001ebe5e9c000c7e112c001e08188c3000c20802a08028d900c0ac803608006410175a08150085ca290001c0838e0811d4f0017f481da0800ec316e8d0803e080042500d78c806c31df74003c0bcc2f9000004800c0802e25009e84803a08003736418c8805a,
  0x8004a9009280800a2b62fc0024080024b79f7ac800e028648000602fcec0012bfd1d800040800a673b9fd080140807877000238829e0801499003774873a1696780066080095900c20c800a466de800260d0dfc004c081270d001974804208053f501ba50800e0802da1003544802802fb44001e0800101a4f1188014080f88d0002e0803601ad8c002a5821a0001808072170049f0800420d19800481c5a68001a17d5540016080035533f0a88074080b4130003d0802a024e3c000ad39938006808045d9004f28809c4278e0005a31789c0004022134005046dbb4014a56b33002104af4b004260815a2100036480580235740026080024b00b24880300800049b06c48802e5b3ddc00120803ec301bc48801208ddd2500003c802c0800e7d183a9c800a0801511089808802408133e70000f0802c07664800641330b00036,
  0x61e98c003408018850018548024080052936096c804a087b7b500013082080d848000387a5f90011e08004ebb2d5bc804e173088001405969003a808004d5005ec08270081e335001a60801c080782b007698802a080286700744c800c080206906d5b480b4080503500174c804a08003ad00a7c0801eb785e4000c0803edb000424801e08002090bbd5080549260680012080659300120480586c04bc006c0650dc004816a724008a08001d30145688006120954006e0825ef70000708004387c48000c08001bb05bb30801e081d6e70000b480180804a8f0121bc80300804fff00141c803e51cde8003a080570100078c822208002c52c57d08552321e64024616338000084a227000340819e890017888002080286101fec4806a080127100b310806602fe8c0008080015d0f7f1c80185cf17400360f48b8007001f068000251c89c000608118a90004a88024,
  0xbe6580028bbdaa800129bb6d400020747a0000608005cb002fbc807008008690039b48014221b9400302638c40012080014b010f788042036e24000408006070849fc80560801dd7000ad0800a0800a21d440248006080356f005730804e1161540024030654006017505c00683a55e4005e972cc0006605e1dc003008000470800049516175009074ccac00240801e6d02948480600805d650005048074080c8e3000154800a434130004a08bf29100003480a608009a300483082b2060cfc0284028b5c01c208006070462e08178080051503a4d080180802f4b0a1700800e080512300840480040ec0c4001e080a6e7000660801a0802e3300236c80180343f4005a0809d150083c8804608036370009cc817408004d501bdec803c080094f048cfc800e08290cf000080800c0800463009128801608029690033e4803203a588006c4800002b25796c00a0aac94008c,
  0x82556b00036c844c0803eef0009bc8036080051501d0808016b6a72c00060814ea300016880985272a80046a76f040006080014b10fc80803c01b0d8007408ed78b000020803a08aeb6500009c800208022bd058c58805408002e3586000807e08002cf010c4c80766c08280012080035948dbcc80960827f910005288026080295d007024800c01e85c00180ea98c038e0806ee9002f8880ce0800e3b0057948334022c2c000c08021af0027e4801243cc68000e081e0490003148036065330000c082a90b0000c8802a0800ffb0054d4804c024ffc0006080002556244080866b9bac001e021f08004604308c00420384a8002608001a308005d500e82500a603771000cc080922f001d588114082cbcf000150833833b060003a0291e403e00806d39018a7c800c080b8eb00169c803a08509f5000060801a080464304c7a481060803dab01fc2080543622f80042080002b080006b1426d5000e,
  0x818653001e10801e080026906c5bc804c04124400320808baf002eb880220f6984001a0801b7f01888080160805471000d44809c0b346c002a0800d010311288032417ecc00400831ff90000fc801808009a36765cc802a6743a0002a08542b100018c80da088657b00002881800222f800c41284f0020c081992700014883d80800593397378800617d6d4003a0823b1b0000a880300878f49000078803c64c350002c08136c700059880581d2d28002608005b3003f34805a0800e8f175b3880a02e6c38009e08031d500d9fc80221e11b8002a04ea2c003c60194400962c6df00030080243d0010b08012068c7c00b66c5900004e028dd40070178cbc0048080619d0009fc80300801733008a6c8008080085f013394801c16ba740036100ce000200805413000b6080b84bd050009606b064003c3810fc01260817311000cc0825e,
  0x33eea4006c0800167080020b04d81501520821ecf0006e88006191fb40006080195b000cd0803c08002a501a978802808009eb25dc58811a081cb730008dc80500b1d4c017a0c87800334052b48004808013670fe058804e4f419c0014d59c74006cdbcc44003408004250c024c80a8082775b000084804a08080cb0096e08010021180000634842c00060a0a2800200828bcd0001a8804e0ebab400d003027c005ac48888009662f63400740806ae701c54c81f8083b58500045481720800cb51a3550800272248c003c85979c00360807c490157a8800a080056505b1c4805a027a2000b090a9c0001cc7cde80032218ffc0096cb4da8003c08001a591df00845c080132d07da8880a8080308501bcb880100804681004b48800e0326b4008808292090000cc801e678210000cdba218005a0800e0910692c807208001390183c080c8,
  0x834b1900041c82140f02f40018082595d00011480b008003fd0652b4842008002bd02867c819808000b5036b5480520802239010518801208006f708199c8036080008b4f8978801e0800a1310994480c82a799c0030080055d041d5c803a08002f901159880060811ae50000e480066a40a000140800407198908807c223140004a080023301a5e48022d6a4d800b008010870035a8803c0800f2900817080540800dcd001088801008027c1002778805a1b7cd40024080db91000174801e4acc1000120804fd901068c802483354400240831e9b00069c8074096d84009008052b10271f481480957ded00000c845c080f4550044648254080075502a4fc802e0800cf1002418801e834744000e080503f000d1080ba08cccb5000014800c1e05bc001608003590ba34880362f1dd4005608017330013a0805812bbb000a26b8d040006180000b2d97e0800ec0bfec00a808003b900fca48012080007f024d108016,
  0x8141550009cc80321797800012d6a86c00a808001151c1134804608030010193808384181ba80156613f1400e608001cf1d8d00801e2cfe0c0022080045d053280802c0809e170053c88034ab2ac0000e08006a33ff67c80ae166888000c08013c301d650819c19b078004e0800f250be014803e932ea0019c1bd908015c084c6ab000090803208006df204274804e080086900a690801208760e5000094801e08005d503a970800c03e5a8001899bbe800104788a80050cecf98016805c28801720803cd10345e482ee0800dc918373880260809a91000694807246457800240806d5d0023808022104304004806a974009e080035b0128b080060c5438d000004803c086d12100004480040800cf70017dc80020298a00004020958000c08000df0819c0804401a318000608001c130008c8042080006107f14880460800067541d34803608002f5057810809e,
  0x8027d1018fc4801e080172703db8085340d175800460803605004044803e0807057000a70800a08013af23568c80e0081468d00016480b43b1a4c027c080bf4d0001b4805405df7c005a2b6e8000166ba684001206fa5000ae08001750314648012caa85000ae01a91c001802aaa4002c0802f45003694801e66659000ac080033b0494888068080490d01fa388022442d04000c082924b0002dc801e08001f7134130804423e918000a0828a57000234853008b6d070000648004080051104aea4805a9696d8001465dd70002803b5e0001808002b32d063080d8080003d08001251056c1004a02780c00b85249ac006e0e7820012408003d7023a48805a0208d4008608003c7005278800c080121d002e408046089880300003c802c02f76400040804bad02424c80ea080007f08000fb2ddb0100629b387c000a080b5fd0002588032080010780d02c8064080075100fbf4800c,
  0x900a8001e775c8c001a08002c501ab48801c2f0610002411782800200656080018577f78001e04217c00e27ee118001e08006df0c858c8054080406d000b94803614bb1800ae080085d555f0c827e080018d00f730801208006a1004dcc8006049760002e080885100155480120801327012ae08078080044529c3d0800cb57a48000e08033eb000eb4802206d0c80024550470000652461c00c8b54f3c02340e3adc003a08002ef302e08804e3908640036027b100018080015100a800802a08011150177b4807208029e9004608801e023ea4007208000c7080018d02bc9900e60812a510001248016028f50002a1e08dc002a0818a2b0011e88060cf055800a2080016f0bb4dc8014036db4003a08003fd1e0078804a0a924c00720802773002a108016080093504b4748018080011b07ee048026080028d0080a8801c08008e1aea0b080aa,
  0x28dbd001aa1b6a4c009a1ba248001208000430800283112165003c3e0f94001e03e67000300808d2300081080021cf4e400120800ec30129c880400818c9b0002e88044080033508003a101eaa1027a2a078c036e07531000c4020898009008010a300bef8800202689c009a01d55001f80800175262d4080200802263002900804e0803c1f00548c803c0809faf000224803402c1cc0096080037101762880300800955019818802608018070356ec80461e90600008026bd0005e080014b06e91c8060083bfcf0000fc8006080606b002b388032cc2bcc0006080041b00840880c04cb1b800c608002e74ae804804e080059f007f90800c08021a100cff88072081bacd0000bc801008012d1027e34832c04249c000a080ff7f004968800208989c00125e25c0003c08016eb16ecf882ee4f7c7401500e827c00360801d09011920821c0804ab10006f880280265f80060,
  0x169efc004232dd9800540806295000c9080089ade400030138ca0007c0880f80096081abe50016a4808aa77d0803420807c9300110481322646c000980800e590067f080a60800dfd026fc480ba0819b9d00225080540803db50382c88270080041b34efa8809e2540540052139cf800200801a170015c880100801ab1026a48800808007bb08008530024f900b401bd3000060639dc00880800557002f94800e08004e10415d8807c5dbbe0004807b750003e11df2c00a6080013900f468808602690c002a0800137047c78830a08000c10162cc80f80810c670001f48382080100313716080608f00a000560c045400360802acd00ecf880180800dd5013868800c080024117020080120800ed1003b2c800c07581400040803f8b004a04801e08011810127808006080451100981c802646f94800ca0800f170c015c800c0800a570aa2d480f2080258100597880a80800fa72a6a18803c,
  0x8000fb08003710164010024080055d010a68809a29628c0012080326b0007e0804808004fd005df080ce01ec9400e808000e30800277064e6d04d00802cb3001cb4803020059c005208002e765c0408008080061102ef108028080138b013aa080443df6a8015c080006d08000bf1bf22100ac0802923001428802a085af2b0000e4800c0802a6500915c8062113a38000a080038b00e9648030080018d4e2a3c801e0802c1700061880720800c5f00126c801a50e15000961540dc00540800ac17ce5ec801001cc14007208012cd00c10880800602a800f60418cc000a08004ebd9549880422a9a5c01260803d1b0003a8825a9aa02403dc0801813001b3c805663c2b0009c086bdf10000c8804811e528007e0800fef03070480880801c19007aac801e0c7200000808095350005908006058fb400100802f57006d5c803c083008f000a448012080be9f0011b88012080033507955480020804c99013d008030137ae00052,
  0x17b080003c080f731002bf8803c877fb00014081147f0000f8801208e274003408708fb00006c827608be85f000090801208002dd113eec8020130514000c04e154000a0800551009ea0802c08fe61d000038800c0800f0d167bf0800cc37408004c08000671c6a408002080024132b84c808a0e06d800fc080122916acb080fc08010030068788010080011b1dc4d8801808033eb0015a880620e53e4003c1f156c003608003df0050c0800a3c6bdc00060801b6501b4e0801401b8780070767bf8000208014a100c43480a81b11cc013c08035c300d35c80c2080f67900588881a24684bc023c08000e500fe8480dc14199c0008022e34024c086a1a50001b4803408018e510ab4480900884f9b00002480540800f5b000edc800699d65000560800f07003214804e0802ed302b7a8802e08389770002dc801e0800151162db0803c3b3658003219d2c4002408000a7106a448036,
  0x8020ff00199c8006049318000408002830697e080e0080260f000ee080660800977cdc2c4814e5fad0800720fd62c0032080164f1969108028080044f6723608014080017f162bf880d20800da30ad4f4806608416390003e881ba080047f00e6ac80480800409006d148032080a351001d208004080033bb2e85880aa157a8c0010080031dbf325c801e80fe9800260801445004a8481ae080003d07d1008380d594000054a3e27800300dfb38003a0a29240066080079f345eb8800808001150c55788060080075105a1788064080008308000f10c9de100da0cc98c00700805d17001b54800e52a810007c080056500e6e880423db8940122080a32b0024b080be0e2d04005c0800e2f02923480280ad7b400020800c61002348804e3b340400720800209006fc88010080d4e1000bb881201ffb48032031ef3803340202e00018080169722c650801a08aefbb00001c803c02d6c40022,
  0x80098f0ce4dc8066080051b02aa90803408744cb00010881807576f80320080a24700056880de2e54b4000c081890500089c801c2f73e4002033329c0016b8863000500808143000f108004164e08015e029bf4001e08026d50042508132103364003608041bd004ae08052080684501dc7c8050296a1c000a08005b30029b8804808000ad02fa48802a080701f000c9c813e08001b700c43880ec080c3d3000430836c0805b4b01e8a880be54b96401460ed4900016031c14006001ddcc0006080199902e84880321cffcc001208000710f7c308058080179f001e0080c60803f410012e480180c56f400560800a990050f8802808016db0197b88054080831b0004e0801a080006108000bf04f5bd00640822315000d8c80b6300cc8003c081199b0017c08154080587300b92884da7af19c001a080137b0d0c30801808ff00000a087180d00006c80240807303009dec802c08273d3000274800c,
  0x8013c300411880480805e0d005a68803a0213e40060351864009ca4403c008c08024cb0007c482bc18000116d2624806c08007cd650f648246080089baa8c38802408166db0003c0803e08002f915acc480483bbd6c00c40802669013a4c80260800cfb06082080280fb970005a28023c0006080335f0063f08056019dfc003c09a5b6b00001480286df2cc00180272ac001a07e29801fe08007610073dc81980800f470020fc81260800925064600822808005994f979080cc0858c63000088814a042254004c0917dc00060800115019aa080ae080015b08004bd017c05001e0f6e58001808063b3000f18800c08001d3101d008036080188f001b84801e019db8001208000a7030c0c801e0800a7f057b8880a20b001c00120804b0d00057080260826ba900006480527847a0003c2b477800200ce3f8002452bca0003a08001eb020a0c803844408c00220800bf50644e8803e,
  0x80056507d5bc836008039bb01ff748188080e6e3002c9c8076081b2db001d7080920825d8100034c804c0800b031163f4803208007eb4b2d50801208031ed06fd0c8052290fb8015622a51402762b48b000300555f000020800a1f403bdc803089eb44002a08035c30187288024c54fb0000608057b500064480062556e8003a0a6f1af00000c800e044888004608000df2a24b48020034b740012080081500b3f880160f43a40006080069d2e2840805c081ab550005088010992d780066080038b13914c812c087c9090000b4827e08007cd00ba58817e0807f6d000294829608007c962cda080fa0820a5b00009c803e57e0f000101ccd70003c0807d9f000438803c9bb4a0003c08025430c622880980b3bb800420b2ccc001008f934000e080047f08005950034b90004086c14f000030806e0578a400a2034cf0001c08003f54e9438809608004b100309c8134adf1c40066,
  0x800ae50118b8800408005bf0b8bc08020081352b002000800a0802519023d3c809c080bfe100099c801e080008902eab8801e4f806c0012080063d1819f8801e559d34009008008bfa9e504801a08001c9023b2880901ec598000a02dabc003e0acb513000008804e08001a33d519c8006873a30007c08002810800359014e9900060519e400a4080100f050524809408003ad9eb61480c8061f940112c295c800cc080166f000f90804a085d62f00002c840247bb68003418dad0001408000ad08002a50320c90288149e2800363e170c001c0800301010fa48018083b0ef000054800e080025101271880220803173005fac801210000298044e0806c0802113084c78802482a7c000140800b8d026848806a7fefcc00300801ff315ec7c825a154190002808002e700c8a08086080894500f9f4801c0800f4d1d6afc80020801c81001618804c08001011d4480802a0800137048b9480420803d73000af880180800e3b09f7988066,
  0x99e5800900804b3b0005e88026731ca4003c9b11c4007008006f70951cc801e06f0480060080098f01dbc8800c084887b000390801a08008212041848022612ac80008103bc8000a082d697000564802018b3e400b2117330000c080b999003be880780727f80014080092b01bbe0800a830f1c0002249278004208d5611000014802a0a634e5000010804e08056890046b480de237f2807180501a80048080035500ead8805c080025101d5a0802406f7b800485a6338003c478e7000940800611008178805a87cdec002008009ef48e1bc8018c7681c003a080b119005070801214607c006c0806f4d00072c801a05fae000640800175080035b040249006e0802bcd00073c801e027a40002208002870cb2ec8092372db8001c49c620004e575634034a08005d137f5b080300834e7f000050847408000b5080010105318900160817e5700009c801a,
  0x8012df00b308837e0334f4003a0802f810453a88050376018003408001af04134080ba08002a108007cd0080f500020802ba301dc188016083680f000084800204e718007695682c000608002950b292080241d194800aa0838bc7000074800608002e703f958807c080349707ed80809e0865b6f000214802e0802d1f000588801808009490033d8802606460400cccba20c0018a8ec5c00040935ac0006080022308003590119d100201f211000223bff040006080011b2b6b00800c080e6ef002988802ac66834003c34a07c0054080049d08004c7008acd003e21f3b80004353a3000300800ddb00ec70804e0800515060edc80120909f00006080051100abb48036080060d4cbd08800c080037325ddc080440c6178006408001c91410308290088de7500007083e21686240020097c8400222769a8006208023b10143448006080201b0789f8802409b6b000240a7c3800a0,
  0x80153700a1508030080006d08000c79ee5d100180800949008e0080eed3425c055a080080f0053f0800a0bcf64004201fb180158491938002e08000c1060f0c80060800ae701adc080680806c8f00de50800608484250000748018081f4c9000a9c802a2171e0007c95002800140800ed10028c080100c012000840396d80006862adc001e0818d15000090801a080046900b4bc803608143cb0015b0811422b448000608039290051f4819c080018d209844803060defc002c07bd3403d258b8c802dc0800d4f001af0800a0801ddb00a0ec8054080329901dbec803c83997c00323f2798001e08047c302561c802a080253d000a288012080033b06b7a480a002b97400140363ec00dc080028d006024803c02d2640006083073d0000c080300801021017460801237f62c001409307c9000014803a145fe0000e08f2f9300001c80d0084862900012c81860806629002d788350,
  0xa67b8000201b22400160805c8900b11880740800a8517c840802a08386a700008c83d80399c4019e31a000025c0800449006af88146187bdc00060824c790003b0803a15afbc001208001a34a13488044055490003c636f38000605d00400640801ead000e7c80b005362400227c58a0005a2f5b9c002c05078c002a080007fc97840800a07998c0066387360003e081618f001b3480a60802485000618810409817000160c8d6c000c80481c00ba02ce98048032a94800f60807211001764801e10e210001401a5d8007e080dee3000374804608021c7084000801a0280b40028080403f02916c8044b4137c007e025f7800460800503292efc81e608001c903b2e08008023dd0000c0800a6362fb88803415a050008442efb80050082fd8000608121570020bc804e08441610001c08018,
  0x8014b1000eec80164824000008080722f000230801214160400520c0be8000e080060709826c804e08017410ce230802e0801b2300174c800c0808233000294803024db8400020804205020a08800c0804a1d00148080a8080116300c8f080b8080006d02b44080380803167014b90802808000df6c6600801408006a1036f3880040aa0d0003c1bd6f8000e039194011a0882865000028808a05e45400340800cb30060cc82ba01d8d80040080009d1caf58804e080079f0022748012080289f04b1388038080135717d3b8808a01db54031208127f70020b0819608dea15000024800601eca8000839aef8001e18544c00880801fe70052d4801a0374d8018a08003fb080050b00b63500da5084e0002e08018a70e89ec801809948c003e08196bb0001a88010257bc800300800bcb0f9b88800e661b0400a2038e18005e0e778c0096417270001e223fa4001e,
  0x74b58001c63ae6000d408007cd0753c88070080ee670005e880de0a78ec00da0800eb70a073880c0080279d000bf880820800e3500375c8014827674002e0803b4500492082f65dc7fc00360813fbd002498802e025f8c003208c44bf000038813224b9bc01120804ed100234082a8081170007c08026c90206b880020800f25003c7c801e38ca28001c080269f026a00804e023e7400a4510b2c0022d90158000208014cb043a448082a66cb0001e95b974000c0253ec005a027dc8004217453400240800409004a7c809e08003c7a1bdc0801e02e8d4000c811cc40042080002508b1c8c0542eab40002808358eb0001b084200807edf001590832a1ac0ac00a2080079d0085c8805c56eba0006c02e718001c0296d000aa08000c506cb74807248f298006c08015bb00fa40803c74ebf8002408002230bac80802a,
  0xe1894002c0801105000f74808808e4d0d00006c801e080008908002ef0ca09900e608042190012f48160080944f000d5c81c4080490d000404833a080006b1006508024080031d0070c88050080550d0005f8806008024cb046a78801e0802b99001054800440c17c00140800313015eec822e08307ab0000e0813e080067f15746c805806423c001a19aa40004e201f74001cc93114000c0805a4004e081125500052880320804f4900634c800411a9fc00120813b6b00184880500aad76b000008804c048c90003623040c01640800869004d2c81cc37f89c001401b064007090315c01ee39014000060992545000014801895efdc001008013490354e4849408573e900016c80109c513c0024268314000808000c7075c14808a08006a30045b0805e0823e27000084803008036e3052cd48002081bfa7000170807e03b59c0058084ac4d00018c809c08157030000e480060803cc704b9608104,
  0x80377f001e988010546708000c08002d7311100807801d4f000740801e2f0073d8808408000656f5ea08040080041920f2e0802c0a35c800360801025063bcc80ac080336b05eb9c84aa08008db85d55082580800eed00eb808086080470f006424803a080004365f40081e80801c8d067f308118080417b0006008018041250000808000ad2a3640801e0800ceb002b84801608001b108002690123490002080a7bf00022c8010020b5c002c02d83c00940800cb500500480080800199080029500cd3d0034161fc400260809300048080e4b500626080a0080510d000ae0802a080214f05ffac80260813df9003b8081c0080001f0cb700800e0299fc00361c659800362415340030859a6c0454080cb290007a4809c3ec76c00126fafc800023e57bc0012042f80001e080153d005eb4800a080d34b001e30800c080bd61001188801e08001a347fe74800e0800283080037100d3c100181d54b0006408017bf0ac7288006,
  0xd5608000a08022f7006f84806608003fd013e4880ae080121f040f8c8180082941f000b4c81aa09e9e800c6146cf403680701ec00228a1c0800500800b9b1479c8801e0f789400040800449012894806e69c8080070080044516c6f8801e328b0c006201bef80034080015d0660c080800802d4904f6c080580a749000142b9af800ae0800c6d0a8acc80362ee56000186740b000480801a11149d2080d808008c301b17080b208013af001f74807875ad1c0056080099b0278b080541f2b1800240800779003940801c05a828003234f05400289e89ec00025f08f00030080065b006370875a5ae9c4010a0c96080022080024b01392c80384e06ec001808008f9882404800a0890cd700009080aa33c6ac0012b2be38002804570800120800269022344800c0800119037494803c08014b12d0864801453d58c002a,
  0x562a3402b249702804b0318378002001a8a8001e0801369401e948088080058102e3a480242dd4f400140a2664001e3bb4c0005a080d825001384803a01b7c800661113240026047080003c2a64e8000c08004fd00c9b0800a081d2ff00014480740f7274007208d3700060084bf9d00023080180d9ba00078082dd91000130809408007791099c880320804553022004805a0804bf7000490802e080cd670008648054938a84010a0800ed1001f7886782c0bb800460801e2b0110648074081c26700123480400800377312aec80180800e3b001b3c8002737bc000582c967000ba028a4c0018080543700c8f48036080049300cf00803016e720008601b3c4001008001bb209c348030d0b0e40032045ad0000c08e0363000028802808008dd0057a880b408004a329e32080b6080076d08b52c8012a343f0005a4a072c0012,
  0x800c2500ac7c807008000a301e7448014080021d286a2c801611e69800f2084216d0004648064083482f00009c804e080010f26db70813830f5a0002642acf400d008eec5100003c804ab05520005e621fb4001e080027700ece8800605d114003c08015b5001e24800608000df07ab98808c080013308003e502af81001c0c913800fc1990b0004a74284c00240540c4005e9e701801340800a1f01495080a80cc10000a0081df270003c082120804bcb023b7c82b00816f2d0002c4801e080184d0fe40080320d5424002a0959980166080f36700045c813a09b3a8006a5a510c001807a25c0020080443f005864801c0800373047a3c801a0239f8001642057c003608003a9009e4080680e0f30000c2751c800180801931000ec8802408002ef08003470209e100c09738a0006008035410004a0804623543400720806fbb01afd08074080c03b0019488106,
  0x422e400062d21680010080f1d50003488080080739f006b7880182fc018003a08037ab00b61c800c296d240006731340002a020db400a805a444000603ba90006208013ed00175480e408004c702489c80481f8b240016080062f009198810a01ed0c01180715d4006655366801647fba3001780814d0b001b0083c808001b7017dd080840d1648001e08029c301da5c800a081d3b9000138800608002a10094d4804e08266a5000cf0809c0810c03001e48800e0eaf5c004608087c500a1108048080006708000ef02df01003e0409f4000a0813ed3002e5080263b851c00520cb580003e45eccc00a608027b30e3d788030080010d080017500e599002408362c3000150800ea81a5c0048bf1f9400e408642c007c1a7c6c001e01c338001203a41c00ae080391d029d18812226b25c00cc6221e4037c0b967c0044,
  0x1071e00042080fbc3001514800402937c001e0349c800020800115088004805e081a0800180803a3101c6688006083658900006c800e080045508004cf009581001639885c003208021b5001810801e080470502411c80a82aea1400400807b1700023480a21b2d600018080064912ba90803c020a48012608014d50535a4824c03be5c059a0c1ce000ae02ee0c0042080001108001cd132001001a01e2bc00122e5fc8004208005153ee2a480100738840008444b9c00180552d40048394bc40030095b1c0030080518f024ff4805e74f0580008807808002e0801df90042b480180801b6b1d102480080840a7d0002bc805408335e700028480607e0b6c0016082c875000a0880620621ec002208380530006f0808c05082800f6c16fc400342b66ec015e08007731bb5288052080002f08001df0637bd00aa080b087001190836404612802ea,
  0xcf5844000624835800140849be50000a080b85aa1d00008025360002e0816c6300129c804a556190007608001b708006f7008d5500f008000e308003b901ea8d02c6080081501899880c6080013302974482702aebf4003c080dd89000724822208045c70009508006081442500011c80400b8284003c08000e9080082101491d00180800acf7cc08c80260d1a100118080280d00078080120800265062a24802a0af0c8002a08000c116bce480560802b1301298880285b89780014906e90000a080051b01ef9c803e08003550b9500807606bc1c000208012bf05df70801c01ed3800360666cc001208db58005a080775d0069b48030080078b002d6c80cc08006a10d84d48014083052700010c8058538914011a0eba7000440802b4f00462883d8c61f48045021edb8004608ab04003e082277b0007d0802203b2d4004233cf48002a08005f366c684800208005572170908018,
  0x33b48006a0b193c0020082387b0001cc807c01d06400780d833c000e8206a0000626eec4005e08003291b4cf88456080078d0028a483bc080210d00657480360800d2b04a2e88016087a20d00003c800e0256400010080001708002bd0b8921005a0801eef030354802008003fb006c7c802e0800043044fd0802a0804f2d00a8fc800208011d1052258800c08006000648a76c80026c3a4b4003008043a5002bac800a97ab080068065af800886bdd9800a80801229029a48801a08134c3003154800a144360000e552cdc001e080036d018d18801607b35400620848ba1000128800a3e3a840018080c45500699c803208438710000d0815a0f8ab40338080050b002c1483ac080035f059cc481ac08e3ad7000064801608005d5006030800819a960001c08000b508000bfc8b3994014080cc4d001e808022093f35b000024800201fa98010801d5480040067ed8002a,
  0x800017288600809808008ad0024d0809a081449100399c802a08d6a800c8080011903347880ac08086390016e080125205e4003c08006ad005d84802c0e39e40028083c6cd00039c800608008f902a030800e080042d00d31c800a08002a10107a0800e0863ecb00002c803410000539b8674804ea9fbc0003e080166d0543bc8064041ba4001808001d301e414800601b6c00032080c71b00148c80720a4c2ab00000880041074f00018096fc0002408000df186858806808010bb1e8d08803a0800089296814801e2e5978002c08018e500fda0804e0242140382080002514eb008438080034700c7b08282080733d00338480560801ee300a060801e08005656d90c4801e084c6b1000058800a082b2d9000abc801a0807f13000ee0800401a6b8000266263c004e0302380006083ffd70001c48060040eac001c081239d00023480360800f0b582e28800208023d5001e4480940800d8d2cef8c801e1a47e00014,
  0x800d85026e4480180f2dfc001e08004cd0572b8800ec98d04001808014b700838481ba08497090003d88006080035b0362f480360804e91001b0080d208004a900d71c8008080035f0135bc80b407d7f400fa080017b21baf0800c0801093015cd8801a08303f50001cc8012080003b0800049096b81004608072b300bc04801808128ff00086480ba0800647029c10813a01daa4013201e088006a05accc001a0801db701d8d082da082c8f70000b480e6080033b2b9b70800c0802f81057bc8802e0802d07098f4c80380803ec5000854801c89f694006212e1700190a423b000e40800cb50a9548800208070570004248022086bfdd0001208030080eb01001080802a02847c001e080033d08003d7007291005408965bd00001880320805fbd003f8c809a08024f7004d70801e08054910017dc802008057d30003bc800a08002390800727009de1001a456ab40048080c88100070480489f3fec00220de3d801e20804807000d84826a196cf00478,
  0x80050b1e0608803694fabc002823741403028ecdd8007805b4a800060809d9700c77c80043f80ac0042041f7000240802ba9005c58804aa8a514001805ba84006008012b302dbe4805a2d17f0000a0806193000e7c801408008bf00a724803c04ed240010080222100a4c4800ebaad20007c04a83800ec663670015c08022bd0667588078080050316a1b8827c2053100052080174100443480140800b9900a94c801608003e54c4ce8803c023c40003005b4a00018080007122fd70802435fd18009008094c3003bb8819a08003df1b8b2480b808002ef21f564800e581d980058395328009019ef4800ae080084105ca9c8054026f7c005c0560b4001e0800bc302bcc0800a1469340012024558008008000a302fc388450080ca55000878801c0800b031d04f080120802ccf011e2c80849ac524002a08bf8bd0000308006,
  0x802e6f003a50811408000ef0a759880624cb6c400a06c261c001408002c50883ac802408005111b8764807c08020ef000f0c80380800065080015144f42d0390b07d540094091452d000024803608000a30213d8805065b6780042375ed40022027d50000832e7e000a2077294000a068778000c082bf1f0005d080b412ac080056bd1c6c00721c9a3800060802203124f1c8004080de41004584803008012b501ebc4801e019d88009c0801f0f001230800e080732b000f5c80a64927c800ea08d095b00005485ee080003d3ee8d88270080c197001308802c08002f90d3ac080100805eb700a9208044027bf800345f32b0000804d1a00024237d580006badc6400423dda8800040803e0f001d408012080026b02c0f4806208009fd011dc8800404c350009210b88c000a0850980072080029309000c801a0800e3514d200803408276610003a88020,
  0x8040df0007208090921cc0001a0800bdd94409c800a0805179000b28804808042d300d098815c0800305dc25708048a028a00032029a7c004e143e60002a0803b0300832c8030080359b001bf4805408237f7000944802a08005ad00dc30803008007519610d08048080843b0017808036082794700009480180344b4002a0800d3f007190807e0e8ae4001208058f10307d0800c08003d10b3948808e08000473853d4806c080ab0500486c803208003c7009b008090080052f0032e0802401ac48000c0802e0101fd80803c0b0698003008046a900048880640801d23007620802c0801bbf08c27880ba022b8c0018b5e1fc004e033da8001e54e65c011e2118f00222080044f005f4c812023fa9c00d4460214001804201c002a0800139080017f0915a10022079404002c042ae4005408045a300280c80b208089510016f8801816bfd8005a2f364c01fa01ebe00148,
  0x804d1b00031c803c100001d08000b33205cd0042417098003c0801327062c30801e0332bc00e808016b50151bc8020080dde9001574804c01ffec004a080560b00086880240268700010081bec90006f0824e1f867c0036080014b03e3a8857c0800869047530804c08029ed00e958800c3039000014103768000a0807d09000924802c080090706844c80182183bc0022881da800de03300c00620829b8003408007790023d0804e61e12c007a087680001e06d0f4002e0800b5d437da880180fdf3800600800089080013d04a089002089ddb800101e0eb8001808002773dc60880a26a09a40024083cb5100003c8008080321500056c8046086179f0000c0800608001d303549c813a08039fb011b40804019eb40000c081c1b30004f8801208053150176048030080100f002454810eae139801b0082de710000a883a208003a9007b5480083786ec002a080392f0209808010,
  0x82a7b70002b0801208069a3000454807e0595d0003c0d1d9800180802fcf002848801c080004f0a29908066a089fc00800904a85000014803c08044ab003e44814803bb5c01c41414dc001e871928003a0398c400ec0801da500226c807e6a9550000a03fad40110081e557000bd483de066820000a4d634c00023ead18001808001a505d0f8806606753400b8080014b0f1b0c801e0800e7101b420805a4f53b4000e3a28f0001602dfb4003608008290042d8808c0363e000180738d000240805a11000bc8805e74b704014a07dc880492087ab3f000114803606eda8000294efdc001808003e507889c8006019978002e08053ff0005dc80181063440060080004308001e715c4bd006c08021c100116482fa0a43d0000c0808e25000be8801a19c1240040023ff400246d7064000e2ef0c0001e,
  0x8025f90020d4800a08021dd05409080720c7b0c000c081f8cd00117c8024081c7390006cc80e0080dd6f0005548024ab6cc402ac08d4fb1000044807e080058f4afbf082be0800c41001f34825808021b3005324804608000df030378801e75c5f400ec303adc00043c85a4002ad044a800060809d550005dc802c52dc14003a0b7510000c08039dd05155880060853dc100003c802602ec400052cf5094003008032cb001044800c11c40c00320319c0001208007c90097c4805e497ca0001a3d46bc006a03094800860774dc002a0434180040088fa1700004885b80d60f801f8080121f02a1f8800208007550794cc801e0d0a38001e08037df0073f4804605f250003008001bb00a890800208003970639ec8010080d4830005dc80c045f9cc0038170ef4001e0319a0004c0991f800681c0708000c080e7fb0006e08018,
  0x66f9780044081dcb10000a0802a08000e908001011989d500420ae578009001b268002408006f7015aa08010278ac000440a59c8004e07e6bc000c08095cf003d9c808a08017f500b590802a788464003a08006110711d880360955140038025f94002a0805b2b000a4880880800dab024948803e1ed5d400340651240014080041b0185d4803a0801ddb033018802008024dd0228b8804e9e5f34002808000c102f274802001ab040012081d5750010b8803c03fb60000c0808ca70003688006242e7c00fc595a74067c08004630053348108bce884000e0b82a0004c078498001a0800cf10030ac80660800bc3001fe8804228c0f400b403218c0046c285f0001a0be4cc000a0801f39001a8880121687a40008080835100024480160802cef0007c880740803dab0027808082080060d008a3c8038081574f000f9480301dc5b40024,
  0x521d8004608025ab0008c480a208429790000a881940801387081e0087320800d4f0037648034080661d000354804408082310002bc80b28c0d78008c071e100084a950880028a3f2780018080061700e1a8800802634800420802383003d2480226c74d0002402e39800061daa2c00080809fa300f164806c4aa52400124061f0000a08003e5007cbc801808016091c8024801401af14003a0496b00012080ac4500090c80240802a97000edc803c08040a900744c8056080159b0b4a00801c072828004208001334171148042080012502a6c0804e08034bb04f0a48084500ab401ce0801bbf0418808294161f2800a80228a800a2401c34031803f6e4001a08016eb00a5a0803a08018f5006fe4801a085a067000298803a44ea4c003008023b10ad8a480140800c0b007a6c801e080021d007a80801e0800815046e7480460801639006a68802c6dbe20001c,
  0x803f5901b5808022060d4400f6080026b01833080269d6bac0172417ae0014017f4e0054c01b9c800c60801d0902e8f4800a0801a89001c68801e080011b28389c80020809e870003b8806408038050106e080180572d0000c08015650532c880268b54c4000a080035935aeb88066080112d00909c8066080005319b0608050080763d00ec80806c08c0e2f000028802a795db4001608006230095288014081e71f000100802e08ceec008c0800049049124801c072bac04940811e87000e748534080015d01f78c802401db9c00060912b01000010803008000fb14df50801004ac10005624d4e400360807e010008688004812670003c0448f8003208019c700104c800a0604200012c047ac000c08003d700f6e480120a668000182ad170006edbe9fc002e0f29b8000c4f8900008c080013703f418802405ffe0004c934c680008,
  0xaaef4c000a022998004a0303dc005490b764001e042140000c20d7a8006c084875d00011080060d273c000a0f37b000800801c8b0e89d08046094e84000c02591400380a6cfc010c080024108002ab006805023401e1bc02be1efde0000821db50001208054b30149748022083f8a70000488012025b6c001a08013c3002c5080a224d18c0256080234500336080de18522c00ae080007f01f5d88018080056570480880020801e4f0b219c805a022a60001801aff000184b1f00000c0800e950bc54880120282340064080a45700bf1c807a776f78003a0d0344009208000e90800745015b910252080396b00130480660800013080044f134c0100d694cfd40090ae477c00200802353003df4803ad26780002408000df0f1758807469875000c0080011528bf50800a192084003e0800653010ac0802e03276c0032,
  0x80164f000ad8800a080016701260c800c0800053080009d04c255001a08024a1004ad88048047a0800a60813a810005f48200083386b00024480c008001fd02163480280800043080028d0836f5003c0bd4a4006229536001ec20f978035a0800047273b8480fc0d41f4002a10b628000a080035f119dcc8006080014b08e968800c08064c900399080020801d9f001f0c803a08002f904eb5880061c539c00eca6cd8c003a88ddc0005025d7a00010082504f000c008060080650b0006c080420f0ce40090030324001e03b160008a081139500423c80080c461c001601a070004e0800d3f007c7480021671b00010775050001e0800029080004920912500420800239009ed0815057bf70022e0841c7500026480d817493c02104d1b04015219ae6000a81ef25000660800097114d9c80ee08006550ba43880c2081878d00022c804808002e3080084100598d0004a2f9b40020,
  0x974e800480800c2f003d68801e02c13c00a80207fc01b006f6e400020810a330021b886ae08135b3003c4c805a0801a690008a880309f48680028055fc80054080a463002010801a58701400760875515000090800608005d1002844804e0801dc50028f88008081836d00011880185fd87800b803ed4800242cd6900044080016f0788c880340292e0008a063144000c0258fc00502f593c0022080202d01677080020808477000dac80340800655024fe4802a0a7af000260801e3d03c5448006bb8268002403d3d000ee1a9d6c0092061a9000f0080008b05c650861208075fb000284807608044090003c08026080128f0042ec814a0252a0000a83c16c00600801c55007d7c8008085bc7b00004480940440ac00140ab284002208111790002e88018031c08001408003df069950802e0801b4100093c80120800a810170d08014,
  0x80065b0681b8800a080401b0033b48042080161903291080200807b9b001b508048080045500d6c080b810deb00050028250046e081eea700023c801648e898000805dc38003a0800061080008b05ee85003203854000660804eaf0143e4802a0804255000c2080060d4fbc003a0233a0003608da99b00006c802408000df0d04f4803e0800b5d89afd0806408011e700124880661b73d400da0804bdf00d4a8801837f13800a008000bf073a588224549370017e080224f0039fc80500800a9901379c80880e838c001408051df0121248028080038f00ac44807208004a308005ab00664900ce0809215000ab481a20806ebf000288826408001c1011940800e96c704000a08001af00b9708050047330008a08033b901285c80100849429000084800e0800419184d6080160800b5706cf6c801a081ab79001040806c08047a502f438802a08000a308000fb03f55d0004080224b0030b48042080085901a748802008018eb019dd88024080022d04dc008064,
  0x801b5902f4f08024080107b0335b8800c154fb00120830e50002a08008a501959c800208098e3000188803a038b8c005608042e3000c9881241ec7b0004e08115c002c2ff23400ca08004270cc6d88194080d37b0012e0809c0801d53000e48804008000b3722c28813a08395e1000044801e0ce1e801aa23551c004c08014b7095f0480a808051a7000624801e0801a35006840805c500548004632db0401dc01e514005e3051180026080181d000e3c802e0e36a0001e05a084000e059528002454104000780805aa9010610814e080116f00d1dc81b60805bf1000d9880624d4d6400e237c5c0009608006bb00323480720a40d000740800b1b18e9d8804c6aa4f0000e084604010c08058c100525c81e2298b3801c60810e1f0000e4801a1367180010678a6800d40804db3005ef080600a105cb000010801608018b300f03c800e,
  0x8088d3000930800e0802bfd003704801e0844e6d0000b880040990900038080e2fd000200814208013bb23ab7c80a80865d400741fa924001e0fed28003c1d5490001223da3c00340380ac01ca01ecb00046401de405ca6f1a10000e08089110106cc801e27cb98003c843980009c080d5f500060880280800de55ddd28802408009550d0a70803203c9c4002a043f28008a0420a4006c088ba8900002c800402016c003c08097a500534c803c0abe4c00062c68f8007a08021a108479c800c065a7400060399b0008804ec600006080008901bb34800e0819fc1000b38804c0800347014460802a08003f50a33d480240800d2d019b9c813a08006fb00ec50841a0802a9706cca48246026810000a31c80c00540828ecb00024c801408046010015d4805a01bc280070080011500e358803c04a2e000121971540006,
  0x8003050619c8812c01dcd0005008000f1080036d03db7100900fe6b00084acf82800481515c8001608006c504f3d4805408bf44000c0804d6b00a80c8048080009502994c802a0802467036c48801a0801a511b466c8054084d35100004c816c08003c70078fc803808007db0038148118080c5fb00257482f605ed9800120800ab5026e94800a08001e70078f08026172cc401322391400028141690001e080006708000b3081c0d00564b318800de08003f1006094803a0800d8b0129a8810e0417e4008607849000900804283003470801618d92c001e0801b6b073de880180802e19004848803c11448000060804e2b000b048086080156501041880100800f67061a588120595398010a11ce540040080017fae8d54845c08021b5000e1c809c0846ea70000b4805409e4c2500000c80240800209080072700c60d001e0803e87000ac8804855eb88005608137d50017b4801e089a20003601f8440052,
  0x84bf88000601e29400260ba280000c0874fe900002880547abf400028080184d1a7c90800608016e500ec04802ab64990001a08291470007fc8022082418d000d688012048f6c002a08fb8d90000608026bca764000c080ea2f00091c8222080121f00134880400807ef1001f9880080823a65000a28803002a938007e2f723c003c0805a9d00322c826a1286c000d0080b6a50001e0803c044a48016a198e7401ec080801d0007f4810e0803b5302c4e080400818c07000c608006084b44500009c804e08023f304eaf8801408017cb003830803408007cd02b0088030080df1f006678803008005db1dd288804e2dc174002a01ff68000855dab8006a472bcc00ce0827f3b0000c88154080013700be5080b4365358006e080096b0575e48234096a47f00001c810005c10c00c6ce6e98001808006b9d997b8800c080009d172dd0802c08007c3004eb8803c1b3980004c,
  0x13992000080800cfb0054d0807e04ca5c004c0804e6700d0ec8014080a729000254803608002a522ef688042080026b0a75f480361046a80048034f580046360f9c03540c5ff401744786ec00f608004bd0fdf20803e0c1a2c004208183f50000e0804209253d700004480720b9a5800041e1e30002a0b529c000e08000d3019300814e080061f33ff0c824273096000f4021288004a03c034000a306e100038096742900002080780801307001af0801e08024bb01175c8012080355100071080121186040018080d7450001248054a2a9b400540818f11000934812c1b89d4014a0814e1b000100804e41eb8c001c08064270002648002259658003414d6c0002a03189c0074713e3c0004080118306384c80181d7da4005a0f9e5800c815c1780052080001d08001bb2c1fb50138046e8401f408000ef03227c839a,
  0x800cb30661408010080102b0028208072080a493004734802a08001cd4bb658804aad59fc00067e263800d26ce5e40192196480000c180000b1b38d880b2080470501a844802a05cf100018080689f003d8080ea0800a13006b64810e085d22900021083a289ccdc01e008017bf0391a4805c08011a504e04c800a981e4000060802c350026ac80501641940022033d500080080002f1c1d70802a080654b004474804e2547a0006c24e398001e08092870006a480be0698700044080135d26f158800c0800265188f30807008011fb05a0908026125c1400fa08002a500f4b080c8066d00021408ba86b0000a8802a0800f1700e55c803c080016701760480320d4d58004cd9e6300008081bfd9000100805216af940030080017b080028107f26d002a0800257080033500f25900f00f39a8014017b9e801cc08000832a3870800208019ab001114802808020ab00078c809c01ee940042,
  0x8000a305e590806e0801a7b000de4802a08fd4000f00a0460005808006ad7b5af080a40ed7a8002a080fdb7000ee480e2080038b017250808408090370106c8807a969a04005e08002e710537880501bc778006479695000380d954000300801b9d01a8a080422291d40010044cf4006c0800b9390311480de2f9328005608024fb0006048162087ae8024c02852000b40803d1f0014f883b408001a3021e30801c0800cc70dd3e88056080017f103d3c802812f7bc00120806371000fd8802a0b3c34001a5c6570000a109a64011a0408d8003004cf6800b4125160005c3539a800300a0988001c09559bf000030807a01faa4001677abd00084031e780072186f0c003c2b24bc002c01a0bc001603c948002c037d50002e080022d08005f300cbf5001802508c000c1500540026,
  0x16509800100800067045cd88024af7820003803bab0004e54d9fc005208131cb0002d0863008073610003f082760805afb0080f48014080a3d50036d4800a341d7800120a3c4b500000c8014080029303c52c801208048ef01e668800a08008bf008304803e1ef44800781df258001e03ca7c0010092a159000024800c0311dc007a084c483000350802e08005db34935c804801b06c000808099e5003bb48034080758b010464800808008e1013fb48018080058f00cf6480123a2938008408bb40002408006f1018988826e19c6d4017a205d58001408077e101700080540801e0b002fd880120216c4002a2bd120001e03e78c002a2c3dd000460ffdbc003608003c70043c880720babf401100cead400120800043092cf0803a4255a4001e07e180003ea040e4007602d258051202e67c000408228a9000714807e,
  0x8089b90025c88024568830001808234b90007e0801a0cbf0c00164d1e4000660e8614015008010f301e474800202bc900052080385f0025ec807e081656b0000f0803c0801aa70cf55880360ef9dc003c0870cc006008005950e426480f20808b13000c70803a084594008608039b3001570801208023f900360480c00800115013c6c80a8164794000a25db38006c08017e1000a5080360ac08af00000c8024021264012009d9e6f00000c806e0800133037400809c0217d8000a8997cc003c0800e7506dfa4800815fd340294080079d014264805808025d9000a8c8248087abaf00009482940825e9b000ea480940730bc0008a4225c000a08059b10179d080861063fc00a803ccdc001208057ef003250800a0812c950018248026856d5000280801f3908c22080240804115039258803008007eb007e7880a8080017500c378806e08344c30001548016080187d1e91e0808c,
  0x8058150061bc803003f86400a4080d01500022480a6097e90006810c6a001740801979005e2881980cfcf80024cf5ec000160800175996114805a08123470001e0804408032f3073688802408001616af19080a027273000a8c421800024097c24b00001880725366c4003008034f1004074833806369400d815214c00120800503010df0803409ac680054059b2000500803fd3000400802e082dfad000294801208001cf6faf80805408278800020801b230a969c800a3ab84000a82da77000300800a2101d01080a20802a1308880c810a080368f0181b880b8883488012208052eb00091c804208001bb3b4680802e0801ca500aa1c80c618000110e6958808a080002b0e36ac805008093f7000974802a138d900034403818001a0800cbb6ee18c801e08030df035ae8810c083c8e90004208164100e9803120e56dc00e40803b450129c4802e080092b030ff0803c,
  0x808bd90094d8808a0801d99002c14803408010fd04e30c8030080a4f3000534802a0800cb50411a8804405ba8000820e2d9402a80a1d4400760b70c0000808002f50e6a7080be08bb145000084802a0800059080006520d961009857a790002a08011c50016fc80a0080010108001cd1cf73501461e57d002fa08006ad4802b4801608000df06ea908072080033509201c801e08001991cea508056080193100145c808854c9b4002a080033b03c540804808014e7002250801a0807ef700026c80ac3c489c00ec0876e2300002c801008010af0016ec80300800a8100312c8048111c2400900805f3b0004d480f00311f4008603c3d0000c080276b0046d88004080b0cb000ed0804808001cd08005f300c301002c0800b159e8628808819efd800b60d6f3c015008006d90b04bc80d21043d8035408001670800199027ec1003405ffe80006080024b01941c802009338e500001480be080002906a3b0803c0803d7901cbd8802a095556f00000c8030,
  0x80d36900015c80081b68cc003c8c9b3c006c02a89c000a0800259667fe0801808075d100add080120e78c40078cea414005401e45c00ce080033d00a7a88094397a7001c4084725b0002f880940be08000208131c00058080043f0957308060b10090001e0805c8700084c80d838eadc032a0810f0300465080cc039858000e0800dd50aa9a480242cd0d4001e08a4f8100003880762669dc0078261a2c003e8899000006208f3c002a01d3e000840800407032038822208000b5486994813e0805a85010aa880dc08005770a0c2080420800337037ac480080b41b400a00801bd10139a4801274146800bc0800dc70011b0802abf0c0c003c8ac80c00ae08509f300005882a4080aba7000b40805c08e988003408b6e0003c20fce8001e080095914295c80d8083f6fd0000b4806835d85c000a9207a80050,
  0x802f09000c00802408006cd003ee88086080443f005444803a0800d3f006e28800e08005030c3f4c8040080139d0420e4800e0801da5003b80804608007b500a7ac80145589640142080046900b80880860804b3b0009bc82400802353024f8c806001dc54005a25230801fc080116f00fb10801e04788c005c0801f7b000e9c800a06f1f802c0027e08009408003a10e5da080200814bf10002e080103528c0006c20c41800206dd55800660802c3500fdb4806412bdcc002a082ff6b000240801213e8ac00260809cbf002170805408110c50029a88108099218008208002650e0364840a08000e3025400805a034d4400ee080016700c3f08120093a3db000030805a0800151461664800208022390cd078808424b090017408d98800421b3f14005408000e308002410284b5007803d57400040796d400180752f4005a0800233073080806208006f7079bbc801e080032910c4808016,
  0x12e45c0094080207d006054801e08059ff0072d8800e126fa4001e08004cd0882d0800a5f726400320e0de8002205886c001e0800407037008806878c668002808c1c7900004880bc080044955da20801e1b47d40322080b6b3005ca0806205017c006c024c7c03f683ebc80024080049d00469080284d6640000e1ed04c00480904de50000448040082b53b00018c802a08012bf0111c080de5363640002081c14b000200806a0800101abe9c4803009630c100000c803c080008b1f218c807208000ad08000c1719311007e080002f06f624800c15fe64004a0801093019718801008002cf0234d880c20800d8d00437c823406a954005e08005ad03330080d2082f42900005480120b01a8004eae677400360b14b00030080299b03d77080260cc914003c091d0d3000044848c08013af00745c801c08008e1a4219480184489d4001405c41c00220e65e00090,
  0x3799c800d263b574003008000b330690c803c080a87d0001a48002080fd0f000e68802a0a394c00046744240032bfbdf8004c35bb30006e080a1a50054d4801008011050010a4803c682af4002a0803be30009488062511e2c00ac08014e3016b3c81b008010730085bc835008027a7001f2480b406992c034e23bd780054080002b05e400803002d6e0001608002330cb1e480260bb378004e080d74d0046c48034ae162c00a204abe0000208017f30395cc802808002090b7eac8008421994001608003ad026b5080188c06a00020084384d0000a08078136370001208009fd002df4800a62f148005408031db00f03080660a929ff00000c836007e444006e0814fef000608801024aa58000e0800c91004a0c835267336801c85b387801bc08060cd000540800e8baa5c00061dc1c80004080001f088a70801e0b02bc0014,
  0x80631700099c802c0f95fc003a080016719b4e080b608006fb53072c801209078a5000010804c0207a8004808671930000788020080585d002ac880d0382db8001e0dc53c002c08016bd000c1480ee0805461004518851080f538001e08439d90000fc80380808df70076048072080263f0083a8802a080100f00175c803612eca8001c0800c0b0131d080620ccb3c005426c45c0082080bfe10036c0808001c4c0004c0801499232608822a0802f4100059c805881cc840072027840001a23779c001e08006bb3fe0308004401bf8007e0f9894001e082ebb50002d080083224000010106fe0004a080258d10a59c80b80803c8900105c80b60810e07000fb08300090a3a5000010820404949800340800595005a00803008010250201608054046908001a080313902078c8004080227f0011dc8038080025f029c14803cc395bc0048080115924e564818608085d50006b880e8,
  0x8005db189570801e080f58300038480ea080041958d28080680806a070039108024101df8046e081c1c01fe081af8f001e10801ed9ef14004691e9d800780800713084d9880ae0635340042047da800200f0ed800763222b4002a08025f70038b880121a12dc001e08001071978388002752e84000a2da5000036210774002608017b9004288810208012c121988c81423468c0001e09d81d700000c804427a72c000c0802c7700461c802e3b3ec8000c08008050107708008080020908003f5027b61002202481c009e07102001265f650c01140806fe3015eb4827a01e5e8000608002c500981c801e20a210010e0a161c0078080673700f99c811c08000b3614a94801c08014210030b4804408000e92a77548058019ddc003216434801240804d510110d0801204d75400489090fc000209c448000c08006c5727300806a,
  0x848f1900014080e402909800222393640002345d7000822541540036a775400042081116700051c8006080368f0154508018080006b080078b031e01001e04f17c00ec080001308001df41f4c5000c0800da342a60c805802b6ec000e083472100009881200817f9f0001a88012081d6b700008c806640b098006c08019b5002300800c530d0800061591e4003408000836acd0480a8080c72d0015fc809c08388cf00033c807e080095918e250800c072258001e4981ec00245425440110081f5e30001f481da08000c1080011560cf810018080181d028b10813674112c008453d8c400de0ba420017a080014b899cac80500803dbb000b2c80a2084ad290003388016086b9b100005480d201e1080014081434b0001308046621774005408008a52f6d248024a6103400684a20640046080364f0010c880420a0e0c0032080020b0099d0807e083aa8f00067c805a082119d0000a08028,
  0x8007c95785c8802601a86c00e22460180056083054500026c800c083953b000094804801c744004e1791c8003a4cc5fc000806ab7c0016080d933003048832c0801c45000da080480a72d0000a3ebca40012080017b01e88880329a86a402d00800be92b883c804c30bf34002008040f9007814810c08046c70005ac80b609c928012c0b6da0022601faf4003008ce44001a0800b9322cac08060661e80002808001bb0800427011a31008a87c9b4005608955db00007080420800b2d002d14806409145dd00003c804805fc0400060807fc90007c8803808012230032688028080035b212bc88014081604b00176080300800727003bc080ac0d2d3800180738d80024080059f006ab080560585d40070086e6ad00009c802408089f50013bc809808033ad0012d480b2080047f2826d881a408001b703eac08090665e2000da080008307966c81600803bb90094a482f6,
  0x17e578014008003b9009458803ab4d1f400060800d21003c18800e076294000a080026b00a9f88056149d4c005e34f4100012019e9c004a08001cf023f388042080159b00f94c822e08009890189f8849e080368b00323c80180802e1f0058c48004080078bc11c1c800661246800240800e2700c210802608074410145fc8016035778004e021384003215f5480004814710002a758844008a1a5998006e8da3b40060442c4c00460801ebb00396083a2081d95100093c806008000a3080028106b3c5000e7a950001081dfc30000c021178000a5faf24004e0802ccf060588809c34be7000f0449af0037e0800c2f021fe4800288ded000100800685003cf0801408017770049e8803a08041ef005994801a05912000120818377000ee4804605b3500050324d700012a3e1fc0016020e80002608003359b9c548046,
  0x64f68800ee01d7cc005a180b28004e20220c0002080085d001b08804608000a702450480082cb634005a0a5b0eb00000880ba0833ecb0000ac833a08000b306e9108066080100f003d5c802a08043e7000bd0805408022f70013088002080006508000e306a52d047808001fd008094802402dfb400200800e0901e47c801279a1f8003004988800d808a298016208002871cf364800a15dbc000240218e800060800f670f2f1c80861fc4e0000408e4280048028b18003608019ed067af480501729b40036d49330023a4a01d4006401ec24002a0210c0002c274fd8004c0800f59001b30803c08003350044e88110080844f0152a8827c08017f30034c0802202c97c000c0800bc30ee314805635bdf800404b8f280036080701f00276c8066093a80000c0869a5100019880480802ce1001c38803c08001f308004ff01bea10212145a6c000a,
  0x800923009900801e08003d17022dc801e08895b50000a88002262a84005821d5e4008a080009d017340802c08011e701a728800a0803a8702c454846a0802d6502d980818c8b9f480274080006d08000e9218281000ea8b6fc006c08010bb05a8fc804e080a6ab001e70804213e154007c9a638c005c08032f300619480ac08003590089f48002080137b000ce080220800449006eac802c08012470045dc801649b7c8009c0a28a0004809dc50001e08026c900339c800c0831b850009cc808a080887b0014e8802608074b900044c80365f83f000ae0fa98400be080035b011568812634e72c01500ce6f4000e080038f03443080e408000b30800139040769003c02887002c80801511004800803c9b7d6800080800ffd006a18801201d7940010317ae400c85d44ec001e08004eb010208808226c6ac00ea0800af1001f50819a93bb3400186a9ccc0030047e3c002a,
  0x8000fb06dc4480f208d19c3000088801802010800480800151013588809603280c00ca0800b570474a881b0081e2e30000a880e6080807700badc8418081f589000504800808013670ee28c8004080084121b5bc8050610c04003a0c01e0018608012b9003684800c080076d005a6c802608008db002c90801c53fd18006c08000f10e86e0800c080ba6100034880620800dc9049fc480481c438c00121d41f000789a1ea0001008007c9043680801a01aa04006405d534002008017c901727c802a0800565011ed080dca609680018083158f00055880660800dfd00e934807a01c018034846f10803e40801343005ef0802a080c4d30002bc801c01d2ec001401b934005e08001910238808008080049d06be90801c08023c501f4888020d10e480084080058100481080dc2740c80032080535d01b07c803a080062b004920801e081d479000834806e08007d33e7268809a01ac1c008a,
  0x46424001c08000df01e1ec821c080138b01c464806e1942880016089e70b00003c80f8a8236c01080803ab700041c839a08000fb08003a9011a1901149a0290002a3d308c001a38b388006a08000e303d9a4801e3b335800680804de10003f880a02973a8007a32062c003c080009d08002dd0a9ccd001e0802363001720802a057284001c080069d080091d0026ad003208000e90217f080180801c8b020a4080180804937003fb081188de2e0000c08004a932737881521c769c0024080163900403480460801edd08a630801451f0c8002e080016f03e9f48030479124002a08006c555fc0881585b20f801b403a200035a084960d00006c800c32afb400263340e8001e0969ac006008093b3000b14802234bc18002a77b44c006e08001cf8ea0a8801c08003b30174c08002080033d00e074803a082439d00067880aa3c8be4001603fc7800200804c7f00875880be,
  0x70b0001da0800713040dac8156080017b0448e0811008007bb00d780801001e720002c0482080082080214f00789c80320800577137da0806002ae20002a02f4a4001c081429f000aec802008000e306a694816291b53000cc08001b71485888010331bd800060805b2500029480200809b9f00c3bc801c080019101efb4804e0812adb00427880202dd04800300800eb91c6ec88006414cd4007865cdac000403e7fc001e05d198000699eeec0126027e40011008277e10000a08544080076d298e78801a0816bcd000374804e057c680268080202901dbf88036080491f002244801e08016d30147f080300808c8900a9b080440803a6d03ab08802e081a5ed001e84802c081421f0001ac8066080258d03306880188cbf7800b4ab4330003c0802ff5000ec88046080417b0172ec80620800d8759fba8800a080044f01cc5c80380828bbb00047c805208001a3756a20803604ffa40038,
  0x80035f01568080c608034e1002ca4800c0801ef700d354882e0257800006bb9e140034080041b044c34806221f1d80022ce9034001a08000f1028370800a0800eb904d364805401e89400380800d4f001cfc801808009ad002bf48022156e10001e0225cc000c08005570d0674801830a914003605bbc0002a2e9cbc002008005b30e1e1480645e6734001a08018d1074f30800c0e02b8001e082074100008c803608075fb000430802808004a9048720805408047870091f881740807255000ff0809808019cf0192a0833c37df980442a5ce7c00660463f8000c0800043063000806ea8448400100800b1b009ccc80b608019c7234a18801602cb2c000e42c7d000480bdc40002a080074501fa14803a03a818000e04ce4c0012109598005808009e30060188026082008d000cdc802208002d70e9ec880b0081037f001948802261785c03ea,
  0x800ec3058db8800220408c002e06cf1800060fd77c00180802fd1010a648162080501d0030188002080bf3300014c820401a7340192080058f01f8088226040fbc003c080143b01a91c800c335754000642a1d0002c3fc2d800100818c01000348801208004cf00735c800609e9041000018802608807970000748028080070923b47c80024bc27800040816813001ec0804208001f3080023b04494d002615c170001608002ab007c4480860803533054208800608254930000948100080154900120c84a6cebc6003c408056e700aab88008c5f9c8002404d380000c65c5e80052211ee400248feee400420807b77000888801208008f900ed54809208eff00042da4034008208014cb0154f880140808d7900220080100808a0b0001e0801e080030563180c801208001df0d57808078098070002c0227d80016284bec002c7e714400c40800337072bf48056,
  0x83034c009608802b700016880f0080849500142881449a43d0003608036e3004eb480f60801b6b005fe8802602de8c007e0434f000040800977015f78800808001152109f8803604817c00060957e0001608025cd00432c81340800167020774800401f6a400c8080178d1686ec816820054c02f81d46e4000826ee94003c1332140028765b3400320cdce80184080033500f69080da0801d870008a4827a0805e0d0035588024251c40001e95244c00360517c800149c1d90001608147070001ec80542ace04001a1877c800220a6884002c0c2f6c007604362000260804a1d00451480367ee278026808021e5004e788014082e8a900011080483df9a0003a03e484000c807744000805cb9c002407564c00b204a3e8001e0b0fc400a2080205f02bc0880321afe6c0376,
  0x73a640030028044007a08298f30000a08004080025700dba8815e0812d61002f0c807618a350002a08183cd001c74809c12a584022a019970012a0a893c001a23be88000c080a69300d07080d208013c300556480b4080017b078d0c81de372e8800980800b99005078801808044650062c880243ca280001201a5b4005208018b30e35f8806c172560003c5dd2d8001e080862f007764800c0847b8700003c80f0089bfad0000b480c209916b90000108168081562300016080d01761c0029409622800740802d9d0010108040053130004e0a50b400020800c77060f10807e042d3c000a080110b001200802c0d70d80028080064144f8f8800808005e70881f8800a042cfc014c05a49400240806629007ff48024212da40130080cfb50006e4807e080071f01dc7080740802a730037288280080006708002090b092900c20801f0d02c9148006080011b0d1588800a,
  0x37bcc000808017d505cd1c80be0d7e20000c32a9d8003008007ebd8f558803e0af6f400b4080035f14f794800c14f5c4003c0800ffb06b674808a08006f1003020801c276738002a54ef34005409b6dc04340801391031fc4805a08000490d859081241413a800121a9eec0026081a5df0002988042083147700031c80463ce568000608001a3086a9c80260805a2f0051d080c40800be100eb9880bc05a07000e47091a801f215c0dc006a088beb30000908014502868003a08006854a6d9c80240809d2700135c80b4564444000c0d60ec004e08194db000390822a0803c11000c6480f60803eef0007f0827618fc8c0070080088370a6ac801831ae1400080bd3685000004806a080068300d710801e0801e8901853480540800eb100165c802619456000468bef8400540802263000bdc804408359b90000c4802a1fd390000a08001c914394c8024,
  0xc393800ea2d87a4001208000ad09db80809c08018ad086398800408008a5006b4080300800f6b35cfa0803e3bb664001008005d100c45c800c83ea6400780807a5f0005dc80a8037a040204146cc402f603e7b80012081b149000adc801605e728002608005fb006a0480404a5b84002608002dd00c4308058081a93f000d2080a4080be5b0017f88006029c84016018347400da08025070016a881a2040b2400ce080062f0229788040080003d0b3478805a0806f65000a44812e0827fc50001188048080093527b2d8802409498690000108034a152480426c3c5f40002526c180018090568003c15dbb000040806d73004ff88012080a7bf00a5b4802610c28800340800a8502ba7080440818d3d00017880a6081d71f0001748024080844f001c5c802608052c301f6188046044ba4005a080041904ffc881fa080041b01c7fc81b604c3a8009408001fd0b41e0805a,
  0x80013d08001511e8a7101a80802291003d808044bc0c380024051cb0000c080043f08f6d8804e0c5f55700000480100c5d0c00540a43c40032080302902b1f080480346c000940cbcb8009234a7f40042081ed85000550800c080170f0107c8800a04b06c0014080442900092c802e117540002a11f094004a05849800a6080ef45000654803034de5c00480205bc010208001e710c0c882ee6ec934005608001eb014dd08096080013900d904805816cdac026408001f71ee94c80265b5460004e571f34000a0801b3100fc30805a06219c0080943b64000a08008e146e738800c080541900195080080806ee3000580802a01f61c004e0902f00048080079f0ae100810c08000970a37e8801e080a3b700b4e480200801dd700076c826a08131530013b880222b91c400560801073000d88811e0840cff00048c80e003af9c0052080018507e5b880c8,
  0x31f54000c05d5bc000608002939d83e8804e03194c00dc08028bd08f4cc8084080071f46689c82e81076dc015808006659a62a48138ca8cbc00b2067e1800de0b778c002c09ec2c002e08019970a00c88086200000d2f8214801e0800d85003d00800646f0dc0030151edc001608021f50207d88080878078005ebd4104000c3f7674009c056874017601e77000580e46c0004408001673ee978803044bfe8000c1403c000a801a33001300e51d003141596680030d70858004c0b09100038080065b708c80801608000df0197ac801408008ef17c98c80520246180042082110900056480300815c730005c4811a08126ad0000f0803608008330042b4801e0800c0b0da748806e44f24c001e08a6d0009450c838003819c988000c080092f0280008054080060d002938812a0844393000054849a,
  0x800b6f1af9f08004297f18000630906c006c049c74009208006a10846e080946572b8028a08006a302558c80ac0800107080014b0211d501441993d4000e080673f002668801008008bf029d18801808031a90010c8800208064c7001bd480be0802159047598801e0800a130dacc4804a080760f001988800a3841bc00aa031d60000c0bf9c801260814e7b00016c817808005bf008afc811a0802e070b6a48808c08006ad009bc080520753fc0074029194002a080465d0040a080247f4558000a0806fe301554c802a080007f03e85080ea68c634040e1bda4001327c72bc00e00c73953000004803c127bdc000608005d101e158803c080095500c2e0800409d49290000188006d4334c000208000ad3c17988022513c9c000e33a288000c188350000a0800175080024b02f10d002c081b89300031c80a80815e4006c19adac005a0800a1f00354880cc08246050003508012,
  0x8001af08007cf009b4100120800209aa0154801e01cf20003c080103f084198800c1ba110001a77a404009008004bd038f5c805808001610157d480c208141c5000178806a06084c037e08008e94a9298812602d05401461e8860002208002cf01a19c800e469640001cacd2080014080154901d1a08012080183b028774808217d31800f60801139005f7c817001b9740024080ff07000bd48010427e2400120800035147ae080780800d8108643080080371e000ae0800bfb1eaf84801e08150b50003b88006080129705a76c801cdb4e3c004202e08001940a292801c208006f70bf5e4820a08001f70139c0801c08035d500196880840800e7d06018080326bcbb4009008008c3d97ef48012118a48004608df35d00005480620cd258000c09d78350000108058080092b038040802a0802ccb025d4c804e0800b891855b0801808237f7001020813ea59354021e1fa828009c,
  0x80500301027880180467e803260800a850333ac80a00801ca300840c801a1842b8001295a364004c01d70c004a080120d0019a88064080048100669080480800425380700802608014b7000ddc8042080281f007090827634bc74002208000592a8100800208030550022ac8018c099f400100800b510018cc806008000bf12b5ec808c09a54c000408016e50097ec801a082bfd30000c8803a08008ad02f844807e080cf55000c78809c04e930003c08001df08004c10080e9005c0873f1b0001c0803a08015cd1281e48036080017500cf60807e080034703503480260805171008438801808000c7013a18801601d634005028b4e400ee13fa4000080800a8b1efb9082aa0863d1900024c81dcc48ddc01ce08000a303f188800c036eb000e2080022d0079bc801837e6fc003e080007f0800239022b81005ecde2dc002a0800bcb0bf130800e08076550008ec8252022f30007c08003d101ffc8800c0a09e00030,
  0x80122b1f5e288008080127d001af8802a139ad400460704b8000208014330705dc803c08012b9001dd4802408002cf0093f4804208107d10003108072a22fe4003608a094f0000e0809c069f5800b808000f14a4df88056080271900236c8066081ee5300104080ea08799402a608a4e5b00002081ea086f9f100006c800c080377505484c8006080030501e7f88012080049d005f34800e12dc1801866c0424000c02ed8400420817c95000140813601a25c000c0a4cbb900000c80ba08001b108003550086290020081ddeb0015b8805808005d51030f8801802b9380008080022d0a6748801c0806f7d00f420809003b7c0005c07bc6800e4083eb030002c0806c087165f0000c88004080555b000360801a080683900350c80580800ceb06a854805c2414a4001c081b7c006002aa5c00320800a9971a7a881ea08723401dc9bdc64014808009ad09219c801801dd54003c080f4450009cc8006,
  0x43c98400363635f00064080038b0ad628801e04b2640042912828000e080100f4e310c80a808c73af00001c80340800b651de6a4808004e5a401560815da90011d8804c08019a9000ff0846808143c3000240802a0801093018aec80180800c89357cfc803612a470000e0321740048080452b00739c80100800bcf13536c8012080db85000ae08050080349700ac4080600d8c800006094682d000014800c03c2b400c607a210009608000a30800167021b25005208000c50f0300807a08007f7010dbc801c080058f019bfc80080335a4003a080023b01c3b080420801bd90468b4804a070718007808019cf1ee0188048082411f00020880340812509000270803c0800d3f0024a8801a9cb32400480802ba5003b24813682b4c800a20800cb50ffe7c83a808081af006dbc800e0800a49174f38806602dfc400a00805b1f00042c81f834233c0132080051102761880ae082575d0003b4800208009a31af4c88028,
  0x80d04f006ec48048080132d00b06482040808eb100cc2481a6b9c2a0002a1368c4006a08003d707cb78813a0dfc7c0018084c1ef0001dc800657cf980030021088002e08767e300015c80320258b8005eb387640164086fcaf00003480b81651a401e8080071f6b752481e43199a401020808a790002b88300080015d28e0d8801e857424003c689e440020080819b00164c80120800ec301090080180202d000d60ff02400560784280006026c8c000c03829c002e080df130044b880240cc570000e16b9c4001e05e5e8005235af84002cc4d2dc023808097390006b480f208014b10ac7f880420801c19042fa4802ac73e7000120800425199eac80a80e4ff4006408004fd00b30481a61083f8000c08f9b00060080026b0957d080280805c51001c80800e0802c57008c84803a08033ad00f2d0803c0a7148006e,
  0x80228500fdec806e0800c775f306080242c0f18000a099d7c100000c807808e2e4005a0554a0008a08013490033fc8140080524b004384806004bb8c00060828ca9000100800a0800b9b002fc4801808116c3000f54805605b070000682e75400fa1169d0000e0204d4001c080ca7500027c8002080004f0dc2988036c41d7c021c03cd6403a8080cd570026248010076fd400120801541141480809008181a90004208042080012501686c8024c0b9040050080747b00688c82d008000a3080024b03a415009405640c004e08001fd080042d00b13100306578100050080021d3497f08054078ff80028080443f000dc88042382ecc000e080485b000638800a03b28c00320800223018b808012080078b25222c803608228c50002b08028080dd5f0007e080800e37a0008808b37c1000030818609bc76f00000c805c0800427181fb4802808003ad0059c4802a03faf8000c080056500501080c6,
  0x2ccdc002c080045d004ba4801e08068b10004f080880800cf70da280800809bd47700001080303fad900064080000d31d9b8802c3f883001bc080eb9d001f58816214eedc002811a30c00b40800c410025d48056082b3c3000350800c3bf3f8000c0c81a0002e02bb84004208037010078c0803c0804a8f000978806c06d2f0001a08240d700007c8004080156500759c806e03c638003a08000a7080011b0780b50086082702b0001a8801c088614900006080120800aa909810c80180802683000c84807808017b900216c8030080147503e0dc802a0800fb33842e880309cdbd80048080e3750001388018080335f0022c881aa0804e170008f480320202f0009a08002ab00dc2c82c656a7f003d67c4afc0030085e5430001748056aa3f08007608050d500036c803803e4dc00282827440006080028d023d608018080052f03d2908002066ea4000c0717c4001e15fae8002e,
  0x801fd3172a58800c0cbe80007808062fb002850802a0805227007a34803c080215900cf5480200803edb005e6c805e0809017006498800e0802f6f00741480a6081032b002220803c21e6580024073c20001e0803c350095f4805608abac1000028801258753400060821149000238801008000e5179f58800c0801093003e70805a0350f40014025c64000696486800700800517009fd880a808009490059288200078f28012606364c010c08009590019d4806e29622800e80800fa32dffd8805682a5640084080040f0bcf2c804658b3780012087792100003c800c0800a49003abc807e08006551ec450800c08004cf00502880320826fb70000dc8154102c3c02a2080aa3b003d28801208ac3d3000034809c0c747400f60c050003100807d6300b2e08072349a94004408020fb0ff064807008092d700081c80800458e400342a102c000605ee60002c0802b7b00f7488052,
  0xa366f8002a708ec400d40886fc000608008cb005110802808138b3000300809c0801fb50091f881d40c8e20000602ecec00380bd3c99000004800408551890000e481e0072c3c000e08001df013e4081ba027abc0044b662f4001e72c2a8004e1e071c001e082edd1000230801e080534500184c82ac0800151080025903116d00060800b5702341080525c7cb40078260d24004e031560011604f534021c0809c2f00db7c802e7cc92000500805029037a80801c1477c8001e086a0870000548020080071f14f33c807c0baa74002a9e688000da01b9dc0294080d04b000194802208595cf000120800219955c002e08000e908002510e2e0100720d2354005418aadc005464aa54002a9e2ba80072080281b01e54c80020b9690010c0808bf70003a8805408003ad00e0d08042080095f0469bc80369cace0001e08001cf02d96c8006,
  0x2bc780052080074b3f0b9480780809a0f00069c80da0803067002ad080a80837bf50002c080f005dfe0004c0867169000048807e0800a31009ccc803c080090500495c800803239c003c0801c8b12f4dc801824adb40016080033b123b70801e08054df0009e4800e0804e3500501880b409dcf0b0000108088080026b0325e0804201d1b4006c04a5bc005c080002b1a5cfc854608037f1009100810e0bf3740070080760f00546c801286c9a0002a08000e502bddc802a080077902f898800e59785400960802e030062b0803408011630146b88018027a08002408009fd033090800828f900007c08003fd00a63880384ee2b80048081763900020881200a5f5bb00000882040909937000040801c08001cdd1f1a880021f90cc00300802b4b000f5c80600800d13001e2c805220000051000007a6d3410012080026b00980480060b799000f0bb3bf0001401ed1800ee08006551d21c481a0119e84000a,
  0x2cf61c002001b17c006a081556b002f58802c143740019e03100c00340800c9d2d9bdc80540808837003b1c8044061c64014219b19800c60800d85001df482420803b89003b3880280280c800020810445000d9483f4080002fbdda4c8062081fca30011d8803a080566b0118148066080eb8500079880240802fdd005850802a0672b400900803e570422dc801a3e9b58003c0806e29006c70800c0805e57028dd88012d03b4400fa3b3580006e080052902722c801c0801afb000d74802c270dc4001e080c5ef0008a8801e058334007808003df06c3bc803429ff940062047980000a08012bf2496b48062080059915ba5880941d1480003c0e8d58000c0852f0005cc7f6b800c6080161b041384800c0a5284002453e91c00184e09740006055130006a6f4b6c006e8e29a001c83eb570023809f4e001c4,
  0x80012508784080300800e7100d860805a0806f790058148704080055108005bf004125005208008cb041a0080c608002f964b6fc802c03670c00343bfd3c00060802e19000bb8805a0801a87000c6c802008bd9f500004c801c084799500012c804e10a8e000d40801ad71af2e8801e04be9c007c025704000608002c5080043f0064c900028ec864007e04271800042299b00008080023b080038b009e21005e03705c0042a57da0004a080073701d08480a008039af0011c4804208001253d46b8800811d928003c05f0c0000a08007cd005c7c8056119b0000400800b89002b80821e09df94023e08092b900ae48838c0801c19001490813e08009f70174948090080335b074d1c800a2fe5000030559320010408061550011c880302fbc28001208077f3001f9480160523c80014098e4000340802597003078801e1fe7a400140801f0f05038c800a08c28930000608030080023300bb80802a,
  0x8001a50bbf9481900802e03014d0c825a535448001e4ff5d4002808069e3000ad480560cd970000a080645d0005f480328acb38019e9d557402260804bf1000330801e214a7c00082efd9c006408a8a0100003c802c031154001810cbdc001e0803c350015e8802408001b102321080905181b000b8080c3490030608042036aa4000e029b40005201a604001e088377100006080540802b6f001b78800c08007e1079fe0802a30426c00e4080909d00ac44809e64e7e8001e0c2314f0000048004080144d093eac8254024a6c04920801d9f009e08803c083e6a10000408090030aa0002e0e625c0038122c2400042b2b9400721628b800f2087d7830000ac80120802dc70007a0806654373c00a00803e87000684803208028bb00f8f08010081fa470002d0805008000590789b0801602b04400060822003000318800e03196c008e,
  0x1e8c000ae96ba64040219c3a00120058ee0001609267f300003c80300decb4001401e694002e081531d003510801408dad4300005880b8080055116e4f880140c07f0000408005990136f880085ff758007c0800083080068302c7c10050080050bb7aae080760803a790003e4807a2a55c0001c0802c2f077b98807e0800043080025903ae0d00140ed7dc005e082a5a1000378802a08000bf04dd6c809c5959d4005026c1f4015608006850021d080e40800ac1527c68804608b765500003c85f008122270018ec80d009906d300000c804a08023bf000998804c08a5733000030801a02962c00781d4344004617df60000859297000120800e2706e26c80040b0fac00e4080026508002ef008b15001208031b100ceb8802c0806d0f0165a080043b8248000e0800e7d0029ec80280801051003b1c805008fa22f00001c80d20801345001d18801097c6c8003c19c23001561200fc0104,
  0x800269574ad880520804723001194802c04598c005806618c000c080017b0afcec80120803e1d0018308032af5994005a08020fb11a47880660800a3d00dd5c800419a0340084026cdc000c04a8d4004802ad5c0042083b1350000f0801e08000ef8fb59c80087b8884002e08005bf003be8810a0801d210831bc800a08027a70079e0803e1807e4008401a134044a0abbc803ac2ef110005608029f30023d48046080015b02551880ccc72420008c0f5d580034080b4bf008820801e0806113003fe48006084d82b000168807a08491630001dc800c0809ac30005fc8024579a04000a08012b3010b30807a0ba5f1300000480060dfb7000160822f9f00012c80d2019aa00014080011928dae880480408380060080bd8b00317880881000017080006d1da979006c5c7cc0004e08013bb2b0d04801e0d3608021e298f8401600ab00df00000c80085bc54c004e,
  0x80052f08dc908008080a463000280801208001f3010c4c80421a7178009601cf4c00880819c370007bc802a472998004e080015d0800167021265003c08003f1dbf72c805008013af1ce79c801207261000180801c99036dc080060800b890108dc8024081405d0022fc802e08091c900069080980b01e000ca0d4fac00e00277fc02142c7324021e08051f500582880e222f3d402c00826fb900007c804e0b9528005a0806ddb000f64802a1dd740000a03f7a4000c03eb14001201da3000143a7cd800160868c9b00009c801809b4e40138080038f0fcbac8008081f7d5000d94806a098bff900001880080800c5b003c988028a7d2e80002081073f000bec801c0800be10511148026026ed000180805675000e80810e3a00b40114084d5eb0000dc8112041e9800920524a4061808002835c92fc800408024050018fc8012080015d0b29988050080137b17bf288060,
  0x800827016a2c8024c3b5e4005e080468b01a208800282db240004080ce6500180c801a2a6db8012c0806d99007d00808e0801ac900872480ba0327f00050090183100001082e621627c00e463645c031a08083350002188204029c000034099d68002a0800d8748d14c80200822237000854804e20f228001002ffe800142370a000700800c9126fac08014041438007008004cf01180880260b8cf4003008007571397cc80be0800047080035f11d8d100360bff4c003e08005930203d8800a08006c5018f54800e080038b08fa6880342939700032080b467000d0c8276080052932fb40801c17ca180254062060003a08193a50000fc805a08ecc4500004881860805afb000504827c080205f0008948002081abe1000b90801608003550044dc8060633f54006e0804b0d000568801e15ef9c001608001cf059100801e080004708001af15381d00980800b3f002b0480061ea468007c,
  0xa1664001410072c003c0828d350005e480ae6989200010082f0690005408074080071376acc8802802e6080036169bcc012608001390f729080ba22d4e404680488ac0014052a2400b20800107048300800208026c9004514804e0800233347060800a2d846c0014080ced700535c801c28b5ac000e0802405007270800608060cd019f54805a080ba610023b08228080012508001eb089bc10036080644f0005cc8058080032915b1b4806008008f9004464812e0808243003d18806408002e708004c701284100cc18b7d8001a3c49fc00180242b400060813ea10010188052080029510cfec803e11dd18005e183624037e08016eb04b2a081400800f43009260802418a298004c0a5180006e080edd700648480100802f83071c64801819a3dc0120080bd4000c0800871009774829c9db69400060f54b800fa09d6ec0006080013d138a3880080800e9500fad88006,
  0x26502c007408019ab000b44802e1bb7f0000e52973c003a032220007a080146b0037f48012320dc8008808009e37f42c8805c08000fb00e600806c0499b8028e2e9afc028c4f6b2400122baa90006012a530001e0800f0b041274801a080582d000b20800608001fd0093448030080c8db000cc480c00800ab547ae3c80ca0821f7d0004e0808008003d14f24a0808e0801d8900c654802602ad28000408028510046b080f0080052700d9b080aa05e4e4009a0801319001bd880c02ccce801d058391800f07890e8005a13ac3c001c3ff6e4008c0826cef000ddc8052080051b173fa08038080050b017390803a08010390ad934810e08000971514a0808c5b2cf801262913ec001c0a2abc00260800e1d1318b8808e08061f1000b7c80180b7e04005608804000280800fef00cd50802c0803a790058d8803a049314024e080843b00b7088016,
  0x3eea3803780801d3903482880b20807a0f000204807e071718001a0825e230001f48016080180701e82880200828bb9000068803c097690005e08077e10020dc80500adcfc00520807211001590803c023118002008221330000b88060ccbeb8017e085d01700029480660800083aa373080120804cf100713480b6081140700038082f403c8d8012c3998c000de18412400160809161006498801274430c00200678bc0028083c31d0000cc8084080044900bd0c811c080016702b27c81000266dc0062081826f000760809402a5580020080065b0a161880120c48ec01180d18440030082774b00009c801e080023b7b4908802008592f100002880283c25080548080391d00092881602259a800300802a9d06f9d88024022140000c08012c1054a38804a180000d177964801c0616ec00560802c0f0103f0800c0221c8001e2c7c34001e0800053071b608076,
  0x2ecd4001e08006c5019488800e080db250010dc80220800481c48048801a152284009c35d7ac00160450900008080e071000140802208c001100006c8030023c4c002a0807e610159a8806c08047ed0003f0800c0800d0f442e788006247e6c003e1cc930004e01dd9403d6081ec47000a3881e20802b13022a5c82ac41860400ae7809d0002408017b301bdd88004080061f012b4080c8123890006a0802965000b64801407684c0010197a0c003808e33c0040a3a94c007e1e5d4800121118c4005a08044bd01a3d0800e49b1e400120861cd9000230809a0801db701b024801801a1fc00cc1286c400a808001851cfee4806208013931c08808142dbe46c014c0806571004edc8034080232f0013a48054080035f3f306c801e08007b56f8e68803c0800509003120829a086ff40056747ac00022081981900126c802608044c9000770803c,
  0xcfa884000e59ff68003408002dd100d108066356e8c006c080058f7961ac805a2502d803c8080260f0cbb58804c020f70000e08055c902be5c801615637800860886d3100002c804004d7cc0032123088000c080068303e080801e03c53c000c0be21400120800281052be8806c100033d01c6f0801008000a3018b1080120803dbb00c714802a035b6800ce080115906d22c805a5c76c80016020ff400120800175080029501a839004808004bd08c44880660800199219a2c802416d94c0008081a69b00023c801e066a28004866294800181e33c800724083f4000602432800a8415a4803488cf73802040a18b93000010830c1e68a8002203d40400248b668c000c0532140062cbdbb0006692a824003a082dfbf000090802a0800aab007fbc808608052b1003a908022a1bb9c0018080007108001bb03ef05006c,
  0xa99b0001a080220f0036ec801603f99000620800923003c648022080020b0258a8802408000df2001c080680610f000042b2888001801e04800480317e800380801db7014cf88184080067f007770800c08002090160f8800c080b8af00660080301735e0007202a5340014beceac0058025c140060734ebc002408013d500776481582523a4013221570805b0047748002a08003710f417c800c080089f02175c805608004bd176c90804e0802d43000a8480be08000b308004eb048a39005607a324007e0800ffb01f8b080960800d2b0019648040062a6c003808005d50e0eac801608003f1033258802a0801c09028aac803809be4c008e080a42300055880420800355021edc80023c9560002a0888fbb00001c8042080094913e1788004080000b0800035ad40010030080005904506080320832ea900008c8046082e48f0006908386203f0c000a08bff410000908098036be00046,
  0x26be78004e07bef400f60436b00212081babd000c048190100002954c7bc805608107470004a0801c0801c5500c1f8801a1a2de4000a0800cbb0012608014086357b00005880160800191741b34804a0800943002df880280208f8001a08472400228feef000b08ff930034c04a4a80198034f68001208005112c919c803c01da240002513728001c6b9130000e76cf04008a0800ae5100b40803404c1e800626cc3f4003012bb6400fc1e1c54002a08062fb000478801008012bf037de880500804f19011fa880581e643800420810ed900024c80680800bfb001a0c802a081f0b5000370826408082090055e880c63fb72c0078b9b874003c0c4d9c001608005d10774d8801e080359b001b84803c1106f4008a0a82a0019a080043f0256fc813e59c8f0001e021cbc00181b4d54001255e6a000b8,
  0x8012293cc80880a00806a870059b881e80809073000e38801804c148002e3963cc00140801db300a1cc804008e0b5b00005481280800a6301642c819203484002620802a4f00132c8030237a44000e080017507898080220ec1fc0006db6ab0001e0800649003dd4809c0801b590056f4819808023d500ef7c8056ce53a000240d3b080046080718700029480320d1d58000403492000140800b116579c88060087028012a3dc02c00aa08002393c75b080b4090fc801060bb8b40260d2286c005a08357df000328800606948400060604f000160ff144002a0800bfb00ef708042080027782e5c4801e080c12b0002d080360800d554ef23480140479e4005402a3c4002208001eb0207f08134075e1801e0d8add801ae07056c006e080aeb9000190807008007b5012d5080140a116800a60801a8702fcdc801e08001f70283e08024,
  0x80eed5002a908006080073704d2ec80026c8920004e0800ac171032c80d60ef65800bc08005299e9e60804608010390045fc801a08053b900f26080840c60e800c00801a2d004e088010386088001408e009b00001080540a87d670000088240080610900399880f408007130c3c0081e80800af3020990814e122a84007e080006508000bf8ebf4901684738f8002c080015b53dcd08030080f931000c708010080804700e490802408003b321afc8801a08004190132a4811808110410003fc800208002ab90bcc080fa080539900117c8024b1f804000601ebe8000601ffa4008602f4a00024200000b1e49e880540802029115c3080a85b2c2002640a5f0800120241b40250445cd40032099759d00001080b8074ac000180801da5001dd080089b0f00006c08fb0210000588054080035500bd8080d0567a2000a408003c700bfd881a4084cfd500007080280818b9900030080120800329341b2c8032,
  0x80cb3b0001e0809039d5c00038033e5000723c5bc4003cbfd4cc000457267c00360800599039480802664a4ec000408003cb005484808a08011c3000df8801208011ef001d4c804a04aea0004c08001c10cefb8804e03804c00240800cbb0632dc8078080035f004cec80084efdc40102080050900e420800440fb18002408007272427f0801808001c923ec20806c09eb94700001880b6080358f0014fc811204edc80006051ec4006010000491386fc805001e80c001c040c5c000202ce7000400bce50000808004ff03e3c081e6083a2470000f485560819a89000f4880ec0f27b000481a6de0000a08006d3558d5c80620828a39000118803a0803871018c84803c080483d000fe4800e06e80000820809ded00057c800808b36d50000648022081342d002778803c04383000680801a2101a9e080be056514009067877400025da4c00028,
  0x8000950189a480ca08400bb000318804421cd10002a0800283005a94807c08000b51376c480aa1ca470007008006d30130b080b4080049d005a78814c0ce0f0000602b0b4000608880670000f88096081d84001c28d97c000c08080410014c481280800f310019dc804e08033fd03b870815a3096cc037802ef440168080055101151480022f90480010b6c448001849f3c80068083010900005880060803e09044cbc806c0801541001d8c800c0800137935fcc80220807af9003858802ca1d4000012665f6c000c01f42c0028080ae6b000e7c807e08a7f830000d8806e0800e9503fcf4801801da14004cac7f0400060805e2700538880080800283296cf8803c0bfb4000486a2650004201d90c004808194db0001ac80120802f4d09152880c00815a0f001ad880960800199057d6c815c0e941c0444168ac4014a1e55e800d202cc8c003a,
  0x8030cb007008805c080056503b090816008057ef0032d0803208123df000584802201eeb8012e4617d400640d346400080cc972700000480d65928a802180805261020f688048080042500cd28803622684c006c107c0c01d4080088342020c80de0800161c9ed4080ac0814491000e2880180801e07082f68803c080002b08000ef0abb4100682c68d0003a080686b006fcc82a208044230230a88006128a04001608002e70f8100800c0801a51010968808008043cf001378801c100002912bd3080840802f83016b78801a0429bc001808a5fd300001c801c01c9bc0030052434000c080049300369c802a0afbc0001e09c7a4002008000a7016ba4804203a340009a036abc007830f60c01282094dc00ac080a4d5001df4806e01a54800fa08000e573773c847c351ed40028080e6d5003624812208019cf038e78804601b774000201c298001627768c0008,
  0x177d4802c40800b11002650812c035338007208043f10027dc800a0801c2d13eb408060446a00001e08007cd06854480b4080024b0a3434802a025878004808007d3073e48801e0803b530003e480244634c400363bf3e800d809b5191000018802012dd38000c08027d100098080100800137022620802416c96800ae0801ac91a9cf4801808009590be38c80c606db00002a080a9df00606c8002080431f0099b8801208134050000d480102c4aa40060137db4000804e16c005a05752000642ef128002a088a13100002480600800565010dc4805cbe955c006406d5840024082c0110006e48018080262902478c805a0800445004d8880b6083d09d00004c803c0803bd103a2d480d024c3fc035008001af0edfbc807602f68800840801a930128408032080f30500107c800c0800bb70b4ac480580800709059c04800810a3d400b808017f300186c807a0812275000220813c,
  0x1b9f840008b810cc00161d4af80026039b14000a0817cdb000468807808003590069a8801e08020ff00261c802a3ed4980042080007f35208c81700801139000f74802409dc64001c020f7c0012249b400020a8fd00008e25b6cc002624e3f8001e176b54002a080177b008f68804e0839c9d0005e4804c080287500123c804205acf000300802285000d50804209fd37d00000c80a4080309500281c808e1d2638004a080403100868480dc08003f5008a2482d6221850025837ad600008b0bb500030080e161000370806c06167800160801003153b6480020800955005228803c046df00280080bfa1002070801a0810cd5000134800a02cb9800067fe1140056080085f004d308036522c5c00286235ec0042080026b035070802058af30004c0360a800ce1c85d401002f55e4008c08fc5810000148186,
  0x4e47540108095f5c025205c3d80012037e7400340a32fe700000c80320f9478000c330e90003a0493bc001408154430003448094080014b0800449010825003637ca40003c0827517000828801201a49c003210c4c0008a5e165400900e67f4004008025ab00b3dc80740803ebd001bac801c0815f530002f48030080002f08002bd0ff3fd030e0801bd108fe7080c404105804521edf3c00a6080b8f9000bb8814408135a9000f9080064542b4000e0803ab7001408802e08000f1010b6c8036080e2430018008086221594005a7afd40003c05e6a80024029080001c080bf4d0040c8805608413b3000044804c081186100095480141454e4004208013450050c8800a08002f908005ad00891d003c126c5400500801f8510313c80281cd1e400360215d0010a0897f1f00006482ee287a800492080058f2b1704801c08287a70006e48014082204b000184804c,
  0x8036230020848016080064700895880c0047cb8000c01fbf0003603eba4005a0800e2f4b6f30801a0f64c4000408016090af56c803c0495cc00840805383004614808c0a8c1400a208012410c6238811a080100300c68c801e026a68003a1590fc0008080bd59000974803cac5db4008a09bd380312080035908005990067cd04fe0edb180030262438003c07d3c0001c074da8002a08000ef080041b021535001878b5ec001e08001f7007248801208098410001ec8012080d70b005280800e08684230000348022080035f13ef60800c02014800501d52b800227a91b400560800151091f28803008006558696688004080275f04a250800607d19c000c0801697039864801e080082104d0d0804e0889ca70000248084172e9c0078080187700524480142a6afc00ac0803bcb00fa44802a080095f111fd880780222a800ae04b2ac028a6d6bf8025e,
  0x8001cf0800359023da90054223560001e081db210008dc801808012d100501c800606bad800a4616420001c9b782801040805b6700e56082ca6c469c04500802c590031e48016080002507a58080020800b470266cc803a080033d080065b004c69004e3aa76c0006082f87f00012080120800cb500fd8c8042034638001a04fa54003c119bcc0010776a3c00860800aed956020803608000d301161480360823de9000d288010091fe0d0000188006080146f011f4c80300803c6b0007d480660ef9d0001e0800c89146d6c804208001990566d080080211a000a605fbec017608136ab00375881ec022f10000a080232712e904801e08019ab0ade80806c0a61b8002c5f7430033408000b501b6d88012080151f02a15c804830c27c0066080052f039d388060080ab9d00034880fc08026c900ae9080300800067045ab0807a0811c5d000164806a080413f001758802008082cf0005788054049e200036,
  0x8000c707e2e8805008003970446d88046080f2930004ec803c080002b08000590ab32500085de02c00220805fcf0009f08044177ed80154080121f35dcc0803c0800d79006e28803c0800be14aac90819477027801a80ba2280392081428b001dbc80060800443012928818a022e240002056410009018bb700004080020b0104e88066020cac00c80de71c002208000a77c8e2880a4080103f095c00803c093c68000a027a5c004408187d90000dc801c0800d8d009b9480aa2442a000160802221068e5c812c08079f30008ac819422799c05c8022cd4002c08042b500673c806408002cf005f4c802a0ab9f00018080021d035280804a038204004c0800b5d006084801208005fb007f50801ea407e4005019d074001e01ad68004608000e9016554801a08033790012f8810e46672c0066081b6a300041080a20800dc90c1b5c8034731afc001208007793376e0800c,
  0x813711000fa480dc0801ebb000ef482b2064c6800447a7910000608006b93ae25c8078080a8b50004e4806608044bf010b5880123621dc000661f8f8001c7c9c20001a18406400185242240012053a980004080160f0074d080aa0801aab0018148036080008b04ceb08006babdac004e10000291bd94880120803707000dfc80a2029800001608006f70ee9ec80122687d0001e0800c410131348006080229f007ba880380259a8003008000f10116f880b21050cc013e08011812c9b9880365954040080080658f0008d480d0080068500584482ea02588802b80802273043328803a0837f0700053482120804c210060b0815aabfda4008601cc90008e080078b03116480200891e2f0000948010a0e834000659bc380008033f28002808002a10cb6b8806608008ef00660c80121b247800381632280034080028d00df20800e0800337004f84802e,
  0x800e7d076a00807e37227401068b2cd8015e02fcd40016080753d016c50805a041bec001a080002508000491e5b1900c608024f70409cc80460800053036ff080500803f6702f770806a0801525005e1481c80805873001be48096482a60011a08006a36d1634801a0801945006208805a080291100386c801e0840c800600800e75107a88803c08162230010d0801208051e30011b48016080002f854a0080a4053af8000c1997e00016051f3c010a08001070178a081686b489002be0801e1700634c80520800089080013d01d4f1009c080363b010de880380e6d58000a08004250094a4809008004bd01932c800203ed5000581c0aa0001808019fd0097b080600809fc700033080c0082d70008cc48308003a08118270009cc800e02a39800120a3624002a8d881000a031ccb003d277c34c004a18261800220fcb04003208000ef07fff0801808568f90001008066,
  0x8027730069a080960800905028c1c801c082309f0009e480f2405e98001802b058002208007c90020048018088d151000054801408131630013e48016032b20003608003fb188eec810a06776002522b6c0c00363d2c700100080045502d3f0815ea6a4a4033011dbb4007e7f9ce80040080332f002388803016aa78002a0800125014bec801e3dfcf8000e37928c001004b87c00120389b80024b482200020080006d08000890ecae10066068dac012007349c003a08005990059a08024083f18500058882100811ca5002da881460828d8f000cec802442f97c0006080085110c1d880ae080036d00e1ac80100808621000474812c08004e100576c801402fe540028059b8c00f0080ded10007bc801808c6dc00a802c16c00b60803a150005808024087b0470000c880ac0238e00048080630500039080386f3e2000fa16fe540176,
  0x80011913f898804208a417f0000dc8070050d9c009c083a93d00005480380812e0b00040c801e080d013005cb080d60812adf00042c804208000531b7e0080500894df300002081260800dfd002c5c81a408013df01ca24811a5ab9c8001c08000b50800281029821000603b2ec00bc0633ac00480895de500001c809a027e88001e080438b01a154802a0811e15001c98808a080025f07ff2c81dc11be74015405286c0006080285b0a3638802a0801a230bf3f480420805bb1010110800c08000c101c45880300800b11bded78804a2d098c001e2e2b980016c36f0c002408004459acc5c80320801ff3023b90800c890138017e08017bf035b5c80380810399001acc801e08049e70018b0802808000491761008044080374f002158809a1b5fdc039608063670008e8822a08001670498c4803c080694300037c81de0801d230cb970801205616c006260a7d8000408001df637920800608004cf17e59c804a080013736a0008030,
  0x165fd00022081b27b00009c8086d9f8200082080116f004c7483440829c2700079c80100806e9f000474809e514138001e080931900296c80420b7538004208048e50032b480ee039d68004a5211bc004208004070070408046825f9c0018080658d0002c4802408000b3383d24801a022528009c1f0f9000644c588801b25912ec008a080808f0147b080e20800e8f029e4480182cace4001e01faa000744327e800220d671c006c326b44000e1747400148080044502343082cc02dad8000c0800095080021d04f101002a0b617c00100800a9f00e7fc805a0805cf900a5d88006080006706d89c801a0809bb7001888800a0546b40018080069d0800761002335007408165290000dc80d61ff5c000bc080348100b818802e03612c00180825dcb00026483aa469da8019805fdc800160800ae70034bc800c021744003008005f300bb44800e,
  0x8000651a7020800c6acad80066c9d034002e3730200026044894002e09fe5800140842c710002508030080008324f0b0801009b6d000200805747002d50807008000f1080011b09c8d1002608000c50593bc802a0802429011c30801c227b08000c08001514c614080240297a800660801b2f003da480da08029a1000c288064974310003c08070e5004bd881a6080015b080038b00b5f5000c08008db135dc4824007130c00720800d2d00c3108066082b0af0002fc80760800527186b5880420a7970900000c80f2331df0021664d98c000a226590001a080119b42c82c801c4df604000c080c6a100021c80200379fc00480a1a5c00a80832855000824811808127a900152480a8164cac003608000e508bc80803c9620b800181694e8000c105cc0002c26f96801ea05280c008a080127100b580814a0800f0b10abd4803c0c0a2c000201ac300060,
  0x80d5ef008390800a080475d01f11c801e080474b034260810e333aec003e731408001208004ff5bc55c8246081548d00083880be06489c00420802c390355c8801406a870006a0800d0101299c853c0801e490108d480900800139080063d00d1e5002e0805a67002a48802c0806ff50067d08004080682d0084488014082fba5000260809c332b580006153e9c0010080008908002e702aa4500861b9e90000a08003c7007434809c08000c70627b4802a080576101ddf080300d8630002c080244100678880040801a3f02c2508054be30f800382c2498000a53ad44008c0c2408500000480240db0f4005e9516780024080033712f54080a807a010005608416c009c0a2be4015435b53c003608f4d8000c080013308001bb0668a1001808003970079b0800e0cc334028c080251900288c800c080055d04401c855801e21c003c1a54640032080fabd0001b8801e31de54001e,
  0x8062d50003fc803e6ed490002e080010d031b6c802008056d5018e0c801e08000e5017bd88070cc7038041c0232a0013001b600010e0801a8912495c81b0130e84004814ba1c00020826099000bb080100800a3902319080300e7870003e0800fa700413c80400802b6d0017dc80e0227c3c000696ee1800405c9f88000e07d23c00120801237076778801e08004a900321480960801505004d80801e44436400480800503a4f85480be08079f7000768800801bff8000a080007f21933c80366b09880014081b88300148081a4134c6802d00815661000298826a089842500002c81c808000f10359cc8022960f3000120800bb7008f3480120803775007848803e07141c005804a3040020cb6fec005208049ab00046880081adda800400832abb000408801416c8a0001c0eab88000808009ef0111e8801c099ea0000636a8fc0092,
  0x80037700aaf0800a08003f10ed15c8002087cc8001c0800517234ba080080802a2f000830800c25e658004624f7d4004e0282f000020252ec0004080529d00183c810a044ed0008208007cf2888f4801e08013ed00a0508066080315d07e3b480600805d6702b71c80688725f400be07df88008a080026500e04c81ce200000b1764d880486fc49800c68a6fb400381b6b3c01f065487c03a20bc7d8002401db50006201cacc001e08002ab0bf1b080040805b87000978800818ec78003a1e7734001a08000c508001f701e9710024080c349006ba8800c0258d00048080146b0bfb008018086e10004008004fd08005b3006c91003c02b84800384da1a800660801ad7001d7480723d1c680042080071372b3fc801e1ded1800280817131000ca880440dce20000c086ce8100002880ac020070009e08014e300b89c8066c0edc800ee,
  0x41b76801a2d67d3c01700801fa5067ad481c0c67f74000e0839a800a675264c004208006b9067938805a851034004a13cd200022080016f03345c802408006530040bc80d2080003b2baf10806e0801c8d007cfc814202247000a4080aac90003b88028080ac39003f7880386789c800b802e78800e403cd5000380800029080049d0747e100180803a5b0155b083a20a2b4400ba01c258003c08009350067408010080058f0284a080aa0e6ccc00a62c5b00000e08087f700a3c4807e022a38005809fd98004a0810b2f00124c8010080246b0805748002080000d30e080805e1203e40054086cfe90001ec80180376d400f6080010d08001eb045901001408002a108005a7008cf9002e08018370031a4812c08177df000bdc80440bfe7c00c40221040048c846b4024e0800f53023de882aa08003130055a4825a0802eb7012c2080300801e0b04f280806601f1840042,
  0x80103f13c2d48040019df400068b7310000e0b2fe4007e158c68000a084b77300003c815e02c858026e08001f701440c800c0333b4000e1433c8006a082ffc500020480f0032f34006243912000a20be09dd000004829e08008ef131e2080ce08016550cc4ac805e0800ef9010bd8803202de4400220800029080003d05c2e10042080689f01374c800e08044ad00b6c080184a6fb000fa9de2c400140808aa3001834802e01afe8000e0c2276d00000480820d1f580084080193100207080180197400032716f8c00468b93500104080ce7d0006e882f2325a1c006e0a6c88000a0fbe440014062e34002e08010b1000d5080680824a87000560801636dc440026c4532800160961fd100000c810208004091f27f8805cb5034000be0806d6100554482600806a4b016514802e08040910105d8800e0803e770004b4800c0815c23000484801e,
  0x8003ad008bd4807a032db800120cfac4001c42adc40026080f6790018e0800c08007610395a8805207fd7c01a673a4f80006080c88d002314800a01bfa8005c080047f17a440803408e08f700001880a80800ae701e7688416086eb4b00014c816e0817a7d000680802262d92400244b85bc000e3895b800103d99f8006208026590483bc800c08041cb001f2480c4080043f08006ad003e954198c8919c0086080a76b0041d8800a08019a90231fc808c080b839006ab4802e0432f000360803f5900a41c80020785e0003008024dd0023c0802a2611cc015c0807ead015dfc8034080833f000444801208077e90003788096080064700935480260800cc7010310817e083f1df0002f4825a08000a7080024b02c301001c08001c9a56dc881c29e289c0048205bcc001a085e8000120c3f30900000480240800d135737b4801208428c50002b0805208009230b190c800838b154001e0803001015d008012,
  0x807aa10005a0800e081396700196c80182d2d74007c08027ef0464948210080eaeb00120c8002087a5a5000068808a080010f0d4b348028084e23900003c8098025d740034092902f00000c8176047870003c0804a870006f881e454d890015e01e70c00c4080074b110bbc802a0ba018020c080e84f0005e080040801d5d013b1880562307a4000681a420000c08071c300cbc880600806689006778803408001c100b2208002175e6400520944b800b02dd7c801cc335b800032084840d000244801c0803edb03a47c805c0802cdb0017fc801c0a78ec001a0f5240001824197000821703640090022c1400141dfc24048408018b304014c8036080094900867080a808034bb02f58080140800a1f04ff88806608003e5012ff480520800b9b0e24e8804a080137b00598c8004080055700fa748044100006d1b1f0c803008851c02620cb820005424e538001e,
  0x80086900c420803808063e900a39083d82b9640017408037ab005b78805e3fbff4001442dbec0096080606b00143880b80800427005e088030c9781800c6080850900a9d480020801cc901fa6880640801933166f20801e29da74000808006110399c48004080179b0581dc80b077cdac0232080014b08004bd02dd9900020801f97012dc4804c222bf4004a25fb6800100803c43030cd8802402439000080804a230010a0804c080006118388880240806e33000a80822213455c00a412eec400100800c250329c4801e08003f1048648800c47aa800012080142131806c808a08000f118697880140800f0b0025608016080017b14a12c801408068c50039bc803608032350004a0804e0c34e4500000483f00ed2ec002a080038b1203108010080032930ea90801882b840001409191800c60801f5100420481c6080136d00570080780802011042690801e08005d58f2d6480380802051000d84807008004254490f48012,
  0xda11bc0072080119b019a708014082c909000068804ed530a4003c0800167021c148058095fc0500002483da0802173004990814839bfa0004808021950f56d080ba01babc00960609f0003208001e7038284804808000e9012ae4805251301800261fddac001208006fd3d8b7881360650f4014007059400220801c4b0035b880684032c80090116f78003c0803f7d002bf0801608014e3001014803c52b954001408127d3000d548040080179f0575dc808c08002cf1f4a1c8024028354000425a07c005608006df042010824a0802cb30017ac821e082004700092081600800371011e2080d229cf1c001208027c50011288006080010101b6cc80a40833abb00037c8244048ffc002001d1ac000a08000e3041448806e58146400240800199039fbc800a08002dd07f8f0806e080366b00a334808e4d68c8007e080087106717c8074081e2570000a48018083d8fd00016c8022,
  0x8046c700d11c813808008ad275ff480505317ac024a080732100a410803e08019491d447c80ac26a6e40042080100f016698800c2c72a0001a0eb9040070080078d00558c80a40804df900118c830608016a9000c3881927f27540004080035f034efc800e0800e7d05ff90803608af09f00001c804c3a8e34004a0a4428001c08004cd1cec608012080048b6670148018080263f002dfc8032020158002808066010003188056030514000a2206680056043a14000a26bfc800061bc3e400aa080cc430006b88226080af4f00102c80aa16aaf80046091c2d500003c800c08015c5003f24811438709c001808115a9000114801a080021dbb6a3880280800097391788800e895ebc00b40826ffb00041c80d8040a6c00520800ed500834080b408000d308005270126d90014080058156b9908246082dd8b000644808408001f700974c8040c1f254003e03caa000640804bdd000f788012,
  0x84642d00006884c80803841000448801e5aa70c01020ba60800160800eb70f43ec800820dadc0034080074f02b0ec801e08071db00dc68806c080002f080005933e2810054131ef8000e08ac2ad00001c8046080049d62bad080481069e0004a0800107103f3c804c03ca14002c1339c4006c080637f00fd9c80e4080035f45883c805e1931400072842a84000608047b1000c9080420fbf0400500801475038464805e1997100012080006b0501e4803208002a107f808807611af6c00480800e6b02d6e4802408013572253cc873e0597d8000c03c09000080800d4f0d37008016070df400380800bb700148c8016a9a058000c0803b59000ae0800e0c7814009c080057703017c806c019e4400161085b8004a0bd94c0046080002f08005b30d8ee90144080032900642080120800c8916065c809e0802c35005740809c026ff8001207179400c61e14780052,
  0xbabbac0336c052b8005a484abc001208001cf0800551010f910040cdc410009c276ac8002a0800eed00759c802a08001150b92b08030088c50001208287470006cc8036196b60003001c2c0006003108000845034a8000e080c3110038b48082048f78009208004a3063d9480460812983000708809e0801675007e4c8022547a8800b00728d801441a2540008e77f8d4013a169fd0003c21f8380066105eb400b408006177e7714808e08042530043988042080075563fa5c84140a5e1c00b62d7d30001001b0300018080103d002b808054080849100076880f2a43bfc004e02cb8800a6193a1c0012080166f063a9880080801d410012e8801602031c0056085ba6f00010080420212a4004205ef88003c08011d7229480804e080a71500601c80040b54f4002a02851800140800e8f01be2082ac,
  0x656880032080025100e834804208718b70000b08004034758002008007cf003398804e023344001208aae8003a02999400680806859007a54813c08229cd00093c814008a78400427a6158001248f3bc003a3be2f0007808007bb036ba080780557d001ca13e1e40066025c10002a08025130066f481fc0882fc02780803f3d000664806408000b30710f4800220a1b8000402eb00005c080263f001b58802208008e9069eac805418fef401500801f970049148030019efc001a08006cd014498804808392ff0000c88054080035500a1b0806a49794c006c084e15500006c824e06b158001e0806085000b9c800a086ba4f000048805c215b60000408000d307f068801a080c3710006a481085dae2c00040197dc000e080b11d0005b08070080050b00db30806204b41c000a080576d010e1880260810bb300341c815c5c602402a0,
  0x80970d0003fc807a0358700058080428502ae40801208618df0000fc800e08004071c9d80800c0216c8004c080061704f65080d2080010108001b118beed00545d9354000808001d3cecb0c802e080033d3c6258811c0813f6d00016082561214ac017c02ab5c0036080783d0004f08082069a5c004208000ad2180b880980806b5700042881ea08008db01823480620803983005780802a08001f338fddc8060462d0c0072082040d000ab88052083f5cb0000cc80060800dc90155b880180815c310007388026049ba4001c080092b011e2c8012080003b0a5600800e038444001001ce0c001a08001d308002e3011331001802d5e000048af7f8001a081fd270008b4801602497800140d6f10006408005cb00313880900800989036168800e11df5c007808060e90014ec80ae0801f990c1a8080a605af2404e6cd060800c6080003d080013d4743fd0002080cd570002d8800c8cf2c000820808fe10027cc8012,
  0x81c1ef000440801809ce6ef00001080700800fbb06e910800208f530f00002c821a082042900016881562987ac00a205f808001408032a700b260800408005570197e8801a90763c0028c0962400080bc81c00240626d4000c0800355118514802808022a3026a8480d40804f7500837482dc080246b08b0fc803c0989ec0166b184f000085beaa000040801a69006168807e0801bd11b2e5c805c0720940096080141b0461a88424080026500cb10804e0a0c44004e19ab3800240870a81000030800608017630362f48014080010f1598fc80168d933000960861cdf00024c801a339e90000c080064d016cd8808e02f7b4015208029d70439b8812608027a7004b5c820408089cf012d048090084be6900004c8046025d58002408840eb0000f080540800527021bb88006b62a4c001e63bbe0004e0ca014006608017cb001248801e080b993000b048036080254f01659080f6,
  0x2224400240811a4f00013480100800c5b00296480084cb40c005808009ad174864802a073f3800200a57c8700000880220800053080006508cdcd40740987d400b80800a13005664800e0a81a00336080efdb00507481da0801115013a8080a00803cc7002dc0800c080001d080003b080959002c092390002e01a6940012083070005a080006b027594806e0800fd1001340801e04010c0010ba7efc007213a2800086039be4033ca68c2c000a08064670066a8802a0800377005f4c800205c2d0000408001f301b58881440821a79000c00818e5c033c00fc08016f90c8404804e08edec9000050802808072cb01860080b408458e1000078810e080384101352480a8080401b03ff3c81461512e0000a0802e030782dc8062080132736b6a8803c42b510002a0800c5f0021f4816c0802969000b3480a2080dac90001e080a20801b2300183c802a08026f50ae4088080025d48005a08004ff0136e4802a,
  0x6b2b800c608006a100a0dc826a0a13b6b000008802806e538009603dbfc0006080080f007980803c2a9ac8000e164ccc005402239c02886c382400d67be89800960627fc003608002831076d08006032a9c0042080001709b0a0c030080a7d700030080786abcf00050584950009a0a2195300000c80569f1c10004801c70000ee08001a5026c7c80065f4168001233275400200800869c1246480040800af32bc3448018080035b02b7f4801408116f300052c80286b0f340048080058195c754801402307400061903c00034312b8800a808000a38c4fd88224081a915000340823a0800be90b2594807008000613de5dc81e80803c8903d4e4823e03efa0013408001c109aad8805408009050056b0804e0800977024b8c803a17b380000c08000fb080025f026f59001e08001850155dc800608003d1011d60805a06846c002a08001fd00b1a88002,
  0xbe0ca4004208024790060c0805608000657589ec80ee080087105518881e23106b4001e0806f85004538813801df98023808001a5013308802608044510006348054080e54b00034480243deee4005e080654b00552080780d0dd00006080074f0466ec803208045f7017b0080060817b310000ac80ea18cb60000a0282840042081b6a9000d0880900801d9f002748800c08001cf1a04f08014263018001813ba18003608024a105a1ac8004153a2c00a8025fbc015c080b08d0076bc80fc080dd230006cc804e25d298024665726401c208c3e80008022388001006dc08000e4431a400180801bef00de148066080164f0064d08060080006710c1b0800c363ea80084080337902fe30803a080016f26313c8014080036d1c3684809408000bf08002810ace55002a08008ef024d088074080072704d4508090080011b127f1081d401f798001c0807d39009030805008006f7048af08054,
  0x80546b000458802a080009708004cd0194ed00b40802b5504496c803a1441f8000c3b7cc000020801cf300089c8016d570b0007e04dd3c000e0800f3101fd78804c080010f08003b904a2e100ae080bde3002de4809c08088670001a4800e041ed000300e2790001c08000fb0af0c880ea17571c00cc080031310c5cc811a1bb598001e08001610a17fc803e04dcc0003408013370856088050a410b8001c080026b007b00802008001bb1a3a408046b711ac02ea0818c9700136083de02e39c001638aaf802420800b890361b4802208c595d000030804a02129c00e26b12880006a3f2b40044080033710d99c801001a4cc003608172a9000cd8801e080afbb0009fc800e0be3a0000c17b20800b4ada2e0003a0bf91c000807b584003408115ff00018c8060083815500051c805a02820000382e1a5001360801343086274815e08017e900c3988112,
  0x80215f0d8d98800c080001f0943e080c208005cf01b89c803a9f7cf800080804c7f003278810660579c00260800fd3480f808022c511440006684750005a083fb0f00056480780bd114005c0268dc017408c0240180040c24000a08133010011b8807a08001612bf53480760806899002fb883600854e9900010880da0800c3100b91480ca080005305d150802450c6280032081675d00013480426bb6400006080002b08339c802808005b30945fc80900800f2500c9fc802c0801fbb08974480340803fe90007bc80a401c4240076393750000c06fe880042380e1400620a1e30001606d3bc00960800cb50bb788801870eb88000807ba8802a070b6f8012008000c10564f8854cb779c0007008000b5025da0800e08013c300188c801008004a3036dbc802a1d76f0001e080222b001d7c807e0ef05800242f091000300804c2d0025b08074,
  0x1cade000221fc284002cbc8724000a080c665000750801e0884ae7000114802caff04c001c083a69f0001a480d202aa80002a3fe8a4023c130b5c006a08034ff01f860803c0815edb001e78807814d4f801b00855a8007e08000a307a844807e6ae8a0001a0800a810a832c805a030d1800e488fb7003ea0801c3d049b4c801c08001c90800287031375003635c2c8000856ccc80004202aa000265a737c00d2080085d00a6d0806c0800a4934e248801208023ef00313c8042199a500046080d6a50001bc8038080032b07cbdc801c261624007a081818100197880481aa9f8003a08030d100495c800e0f5cd8006a0800065025d64803e050b8800de080274d02c7ac80400800907cee74c8036080c51b001e90813814b1400170382d2003d208007c9006af48094080223908fd8480e00800071080009702db0d0012080119b003f7080182138000004,
  0x80c6350006e080580c8b5000542d583800a808003970074b8813a2acd7c017a08006cd00653081b60319ac02bc0800529006c0c80083bd97400040800e71021fb4802a0802dd3033d808014080169f1cfe9880360811b6300019480340802467010824801411c89400160802267037dd0803c116b68001e15c36c001a28d67800dc0800e3b2d4950800608000c16f02c48086080562f0002d88192167b64019e3c4568000aab8364008a0800a8126adb0802a080010f017ae4800e064a8000100810c870007e0803808000431c1ab08030080fabb003a90807008001a5080025100de31003ca0a118003c08000bf11bd4080180827d97000090800e921acc030c4da82c03302b90cc002e08005270d61a0804408010bb00b9a88036610b1400e40ea3bc002808033790058d4808407a16c00080826fdb000cbc81da08ab805000068805e08006b90952d480ae2b4a900008,
  0xe6e90000a59457c001e08001bb086dc0801e0800151198c24801a08c09eb000070805e03e394001208000610cbd908018309240004e08340d9000774807e0807a23005538802a02d99c001808005cb004734806c0809ef500950480200806f7d0072f4805e080e9030024f081fa0b9ae670000048046054ff000081e50c0004c08002cf010e1880360807ca300267c80063722700020b2c0f0000c0c5bb80052082996f00027c8018080254f00c8f480ba16bb70014a45cf2401d6061070014808fdc0009e0800a6100fd3480de080094f094c4880160e3d5400080766b4003c219f5c00c601ae78036a08003d10719c4807208003adcd7130801a54646c006408009fd00207c8014b22bec000a08039eb0100f8800805a728001e2260c4001e13b4d000464d016c0020034ebc001c0803cb5011a2480841c566c0092,
  0x80013d1cc61c82140ef334041002bd9c0024080551b0006f4802a0806db700ec98802a07aa34004208066000900800851d54b4080ba1a07ac000c36ce9c006a08000e908001b70145e100240695e8004204160400ea14cf40002402d5280036087d76b0000e48006080042508005ad00960100263d8ff400420a435000100ce13000123b1aec0048080329f0062ac8032337a480028a16148003c08036d1004830801e080715100387c806203e6b0000408008e1001bd880066a4754012606aa70000270a704027c01dbdc007889f7ec0034080642700071480660801d7b0018f080500cee10002e0847ae30001a4802c4bbc8c034208000df08001df01f1d9017410000353c8e30803a0213fc00240800b7b0502a480120801d4b00b7f080424746b4001e08016cf003ab080189833a000020555c400b80be614000e,
  0x800da3169350840a08014591c88148030917d14001e08002ab019dc080f45b234800080801337005818803008007eb00dc78804608009f7236e8c80300800a7b00fb34800e080af9900112080b2c5dc6c0048080f59500599481ec0811aaf004bfc80d2088a70001a215a5c0058081e61f0001bc800e123e30002401ff48001e08004e101a3e4800413cbfc00263c5d98002a02be140012c05c6000d266cb3c018a080035908003a100e2f9025802fb68006e03466c0132080013d5d7e8881841599f00020395cb0003608009c701c5048004043c5c000e01eee000780a424dd0000108006025064001805bc3c000c0800e7100a63480dc04e99c00ba0c7fb00012080038b34f08c800e0ad710004608006d900b034806e5aa3b800069db5a40010ae0dec0074081bd0d00088480be0949080120c10a58000e,
  0x804dc90005c8801c080023b250fb080e6a2a84c00ac0801327241fbc80183f72cc002c1a65c4007c0d8924000208004b11856488018a3f978000c0804459001f40809004d6e000ee0805ea501379480fc04bcfc002c3c9cdc00160360d8006808340bd00005880be019f2c00320331480036c292e40048d25d340054051ba400060800d876069688084873b20002408015f7033ae880280800b15002898800e40ca8c0042028b580024471fe0029eda636401400800abd0018a48010080035500918c806e0a33b80012080280d00086c80060809a1b0055b8806a0800043066d8c8054080003d08000ef09eea5010e168ea0004401e088002401a7b0004845e20000300805afb00d6a08064081d95d0000d880b40c5310009808003a90c4cc0802808005cf00be50806208e1a1f00001c807c0801b3b00474c80b008004bd71fe4c8172,
  0xd07484024c0802fcf00218480c6087c48f0001088020,
]

theorem S0 : RSFrame.seg 52065262000000 52065262997482 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414500410114500114410114104100414410014414504504510410110104514414554144545514055554514515504515514551555504504554515514515555510145115415155155555514505554554555555455544514551555554514555555515555554515555554514555554555555555555554555555555555555555555555555555555555155555555555555555555555545555555555555555555555555555555555555155555155555555555555555555555555515555555555555555555555555555555555515555555555555554555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065261991808 0x0 D0 7550 = true := by decide +kernel

theorem F : RSFrame.finOK 52065262000000 52065263000000 52065262997482 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414500410114500114410114104100414410014414504504510410110104514414554144545514055554514515504515514551555504504554515514515555510145115415155155555514505554554555555455544514551555554514555555515555554515555554514555554555555555555554555555555555555555555555555555555555155555555555555555555555545555555555555555555555555555555555555155555155555555555555555555555555515555555555555555555555555555555555515555555555555554555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065262 * 1000000 ≤ n → n < 52065263 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065262000000 52065261991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065262 <= b) (hhi : b < 52065263) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065262 52065263 RSData.cov b hb hlo hhi
