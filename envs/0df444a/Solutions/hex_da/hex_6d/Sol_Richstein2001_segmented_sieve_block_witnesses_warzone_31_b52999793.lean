-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999793
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:57:16.111737+00:00
-- url     : https://prove2.me/submissions/c4880744-76e9-403c-9e35-6ff05e6c91d3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999793. Every even n in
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
  0x8002d700a8a0812017fc200012aabc0c000a0802ee700aed880121e7f74000c08011e70787bc807a080307d000aa8800a0806ae700036c803c08001eb08001fd067dc500480803847000534800808008ad02ee1c8084671684021a077cd000380801aff173020802a0800287011fbc8048080015d038684800a0830725000408861a0800119265474801c0805347000894804808001c90140348012094698005c080214f0da53080240820c45000668801c05817000427d1804009e08035e700fe50802a02b52c00100400ec0018102c8400900813c97000174803608006fd004860800851185000829b5e9c002a08221e9000108802a6813cc003c080f44500027c8060080018d02e914801e0800e27043710800c08021fb000828803e233e64000ac5cd18001208010030136ec807808020ab0d3a4c80080c349c000c08032cb0009d4800635ba000064235218007808003d108007bb005a1915e8,
  0x81aaf100012c801208161a5000738803c088461d000030801ea51d1c0014603214003602cf0000f60b47f400100801cb5001f5c80ae0803eef0003d8800e08052930032fc804c440cf4003299aa8000a208166bd0000dc81540861d0b00003c836ebedab80006889aa400040802fab001cbc801e0370f8002a17997c00300832aa10000cc802c0800493012c5c8010080139100f1d48144133b3c01fa0828dd5000bc0804608065110062f480022d5f50001c080015b00d2d8804a618824007e64a4080066080d021006644800a08001cf08003a100f9d90014080014b075b2080120e642c00281a78dc00989f8774011a9606f800342a1ce003920815ba50008e4806408004cf003144803891ce1c00ba0a7d50000a08002d74fe4bc805a6566e800d41ef860015a5896a4024002238c002c15d2c4002a1856000090,
  0x1f88c000a0800abd038d308066084561f00005480561a8bc8000406c6f00062a66eac001608000672530e0801e080187d0073a480b00801c9900080c8396b00d68028e8fb6cc000c2ace44002401adec0076080d9d3005970804a05a6c4001603d4d0004a0800377005f0c802e0800061c060008018080cad9001110809c08028df00d7b880800223b8015c080f08f0062208046037cbc007207b090001a01ee74000a831eb8000cb09c70005c0bc878002208009230fe18480ba08020650253e080124b5994004e08001cdbd402080125c168400de0800095396c00812608267ef00024c80180a2b1c0476081ddeb000758806c080153d04a440801808018710036d0801008002390268b0801a0248cc004e1618a0005a080040f008edc804e0802a73008930802808003fb06db0080480810b79003d508006080065b00968480060808fb900493880f6,
  0x803e290080f4829c9fe5fc01060e08e0002608000ef1768948048080501b000a7c80420802ba50375808054080017b9f7bb8803a0a8534002c0648140040066ec4002a08007ed01b0a8801208165f70001ec803202bb5000cc01e90800fa1f37ac003284c7c000b23da964003c01e4ec054e080f7b10000f8802e308094001244a978006c0800511025530808c032618003408037f3001890801238f43c00620643a8004c0802a89043bf0803830ea80000408002d7075348807206ac4400660801b83010ab88002080340101e3dc808a080020b0093d0800a0800043059e5c800c080577d0028bc801208014450320a0800e0a19bc0004080033b00635480c0080a43b000ec4800e1047a0001e087998500005c800a1cb1b0004a08041bf00aa5c807265caf80010059058003c0802173001ec0813808002a1043ad080980803b89000560801e,
  0x800e6b021c00803c416a18004e12c0fc002c0800047d86fdc802804ad0c0002080efe1004ac0806a082abd50006cc803c6a04640066ddf17800260946525000014800a0f46c8000e0e005c008808012412f5e54806c0800e5d0153cc8036080022d98ba5880f608006170077ac819208008f500868884da0800aed01c0a481e008000ad02fed4801a04eaa0002a03d0cc001608006a1028020808c080ab05000c88801c080006b08499080140800409015748803008369c10003c880106e26f800060840a410002948002080062f1c416880300800d8710d12880700800d01019608808c0665c000426a7b1c00420c93b8000608223ed00044c804608208a30001e0814008001af105fe0800a7f4a54004e08011d7194c70803231d254001e0924631000010803608001bb080024b02fc6d00ac080108504283480ec283c3c01ea0808a5b0001e0800808002a50074308016080045d0c8eec800e0732e800b2,
  0x1217d000060802fe701215c8068080079d00f58480480803373053b4c810608195a100031880c60801de101b8dc80da08031c306f32880a20800fd10033f48276085cb0f000118801c080315d000930801408016d900f838803408001390230a0801e08091c1000474800c08000532a6b34804208001330428e8804a0800b15008ecc802e01d9b801a04c65e8012008038c900a5b8804e0613b4019e08016f713108080ee0845ac00800a553c00040a3cec000605cc10004e0800139051ccc80e601deb8007805b7d80034080003b053430801808004fd04c1a0803c5a1fc8007e1c8324003608000df01dac080240803eb9004218804404e4f000f40da808004806e388009c080001163f9c08030057360002a77a204014c080055d0195bc82c4209a040048be847c004e7f01c0005e08005f300dd1c801a01d650001e085308f000104800488c6440006,
  0x8000290f7338809c038e50002c2b8718001e493bc400d003d04400841a8e54001e4b9558002412fcf0005043eef0015408032f3001428838401c3e000264397b4040c0801af300420c800606e730000202cd640012080097700606880220825f45000edc8038a58fd4002a028700002e04da9c000c1cf5840002095b18008a8b0aec00660807a050002c8807e0292cc001828518400a0083295700072c8014924364004c1b88a4000c05049c00aa08013af0cbe308034080cf89001c08800252693c00040dcbe40036dc48b0001a080139d002d2c80180801271076604802a04f388007e08026830f6e8c803c0e77fc0018020f9c00cc0807a9300057480180837e7d00032c800c43a21c024008018d9075e2c82020801a6b0b1bd0801206d1f40050020d74002e,
  0x21e18005a2e075400a202e330017a080107b47e2c4824c0800841196d9c81120817e7f0001208104372e780076085506d00018c805a08019a9001488800c37b960001e0804c0701bcfc80a40cb86c00b80800d1300156c802408001eb08003fd00f81d00540801a2300f6b48008094d4f7000014801cb2176c0042469d10006808029bf0030a0800a0803c4f0009e4801a9214d80076086807700023480380803af3014da4806a08003550800655005dd9009e086aac00943410ac00bc08000b5420df4804c059fdc009e023038035a081a0cf0001048304023db40012080002f19999880ae08046f90156b48018080028d005724800608027c5026a00802c080ae9d007b08802408009a30397a08030080fcb5001300809463a1280048a79d780008b6c678003c054c40002a03f94c001c080006b08000bf0487ed003c023e7400500806869000fdc80300823c57000a4c80180803d370085e48052,
  0xd5b2c000a2b5ca80012625764000e080146b00c2088018081f1bf00060880246c5870004c080013916c998805408931b70000908008080254b0e1c20800a08005bf0047dc80500cceb400c6080018d08003b9011121004e16b39400340801a2d04c3748072331c98005608008530180ec8052027ca80030080013d121128806c3445500060043b900026080013300bce4802e104ce80086080fb2d002f8c80ba08024a1006aa881300801741014928801408039bf01078080520800fd1002c7c80385fde44028e0805eb700097081f809702cf00002081b0080004708003f104970100040b6f8800420da6c4006c0800a9302517c803c09bdb40090080005308002770359650084080003d05c3f48086035f3000100313b000260514ac00126b5ee0003a146ed4000c08004631174d4802a080020b010080804808019db0ef610802408001b106f8888072187254003608012c1008da88068,
  0x80061701388c800c0804bdd00166c805208001c92e4298803002cad8001408302db00014080901d1560001008000a308000bf0bec81007808034a500f87080120805219019fbc801843076400802b1254002808005116d095c81340add1c00e23632400294923d18024c18000038cc400800608005a7028584803808019b501a944801c080908b0002ac800608030cb076bc0802008000350b8100801809d75e9000010801c04d38800660804dcf000354801a0800607c2cd88802a27a1bc00060806bdb0111b88024080098f001ab08072080797300f964805e44631001e208006471ca6b4814e080033503105080f0d48fb0005c095308000c0801ad50070c0801203cf140066080151f1dbb708030020cb000900802069007930801808f1151000020800a0801db70260c48086080023305a580806c08026c3001bf884b470e6c0003008044bd0022e0803c0810327000378804e578c94011053a4640078,
  0x80540d000a0080040ef65800380577880048547048010028fba8003cab3780010e72a8b400cc08024190449dc80080801d090178f480a208006850082e882820800cb35b4ddc80be0804bb3030a6881fa08000b506244480d615ee68006e294c5c00d202c5a80024080037700b77080300fae5000520800641039ef480b4080246b01c5fc804402079400040612fc0038080022d03867480180802573029434805a080c4cf0014c0806a1746b4000e0800419153b30800a05df3c008a08017c902bdb8800209fc1c008202a7200056025d84040604f758008c0222d00252a75aa400280800449c30da480063377d0003c08082cf001bd8803208046d500740c800408003350646ec806c3800003933c44801408007b575f88c802808003550ce07c8026080087102ef30800a0801d2300b5d4804a08016e5046c78807e080013d24103c80d645bb8001be,
  0x1e1b48020aa30e3c001208085ff0004e081ce58d4e4010403d024000a06a30802e808004250350b88002081426300017c805a194420001208004691e1ed4803605c47000062923dc001e08009430032a8803c0814059000350802a08005d50378d4800a080007f080019109355900680447f800300809f8f0011d88088080050b017178800208136e5000cbc80520800115d5090080960a6f40b00000c80c680257800c8080005311b0e8800408224a10000908018080214f00588080200f08c000c038a5c0022ebcf4bc00fc083d18d00016c803a24781800961eb1e4002c07b814032e179478026c084878b000040800a08015b5001adc8018cd550400320812c1f000158801c08005cf6d5420805411827800080969f8002808000a708002e70dc3c900140801609035e1080100806917001a70802408001d305b2d8806e08003cb014f848046080250102f520808a08007db08bb6c8026,
  0x8000a3080013703c4b100445a357800780806e810164a8802408032cb000d908010080079d21f390808608012b90023d480044d2194001a076cd80004080044f283aa0800e0812b8100099480340abd2c001a0ab158003c0802e07001c70802a0e01a400280cb3dc0048080d2a700140480ae340aa00090202a4000080804db30351b0800a08001f302f79c80c2080016f59efb88100085939f00007880186d81c8002c15299001420812a730004ec850a0802467002c88813e033aec0086080099b04b950805a2219a4005a0a84d8011e0800c6102d7ec8020080002b080003d1f74bd001802b7d4005e08050ef000c608006ab10d4001e080346d0005e8802c0804847002480809c0f4298005a080bc9900183480220cbdf00038082347f0005e0809008051d301db40800a080ba250052a4801833d9bc002408004490aa6948024080016f08001a3101b8d019802b1940032478e6800a0,
  0x24655800140616c000220800e3b0024e4808c0801e6d01e0c480640e058c002408020c5000ce4832c3a86640226048a5002f6080fa6d000884803a2f3850014c0803835000fc88004080411104a4308008080103f013be0803c114fc8002a07ecf4004e0b603cd000008802e0801979002e1480540800209093a5c804203b8b0005a0805a4d02988c802a080195114737880141800005c09680c03008007610140e0800acf954c00a20800dcd0119b8800c080036d057810802405e188002a0224ac004a02ee80000401efa800960801b911f7844805608049e1022a20812604c40c00fa15a26000600803fbf007b6080bc0802e5b00dad880d80832f3b000788833408046e50008108050b83330005e0324cc004e298128003c0801af30009608048438b70002408008272fe3c880ce01ed4c0012b286980052227f94006e0c2f08031c,
  0x4b348003e8ca18400b267ab3801a60c7a840186080c20006a0d976400203fb6b400045f727c060e078548003a8eacac004e39a008006e8c297c001c0234e4005a08029d700c690802403c228000e0535cc001008023b100204c804408f0ec000c08036530030a4800a080002506ae188006080438b0042cc8002348388001c032550002608016ed002a348016968d18005408b0345000030800e0800e8f718454802202c190011a13140c006e0800b51035f008058089138500009084b203209c02c407486c000607e308000a0801039005f7c8144080263f004554803808009a30b26f4802808000ef013b54803c08268cd00008480481e4434000c08168ef0000e4801e0820767000120800c58cf98001a4186c400580808ce3000fe4807a0807dfb00343080040800bb71fa3288038080175d0399b88028,
  0x423dbc002a081378003c07f2c000ba08001b1078da4806e080543b0002b080043548e8005c0d8e90002401f108001e08062a500076c80160b91000012082058b0000b4805008001a301070c810e4a25e0014808003590094b082282e9140046a1e6cac00a208373800940800025080004712de01002c111dd8000aaa5464004e5cb878006008087a1001ea8802c0285e00016080b28b005ed480180800dff00423c801e0813f69000138801a080122901f1748046080026508002ef00c5b9003c080063d47ea70801408f428000a0de834004208000b3058a70800e0b76bc002e0803d3303c8e8804a0eeacc000604daf80012081292f0002fc80420800dc71dff90808a0483ac0012b2bad80070080044902fdd8801e080d82300093c8042080fee9004d8880920800dd507ce7c8028070ac40012084a5310000608084106998000e049ea40052,
  0x805449002850803008006d90093f080a201a52c0098080206900370c815009bfbc015a263e68001e026154004a5793f80028080082303b47880c80281c8004008000dfa62ac88002080090715bdd4800a08007570148e0801a08131cb000bcc838808048ef00939c836208003d107d7588046042b94001e05a2d0000c0805e9f00c618803808002a1019fa8801e0496dc001808006ad0064f4800a08006f7c5551880240800265080040f01800100560db64c000a4faac0000808000c1024910803aba95dc005492cacc007e0806c770047b8802cb807c0001c080928300a368808a09b1cc00860d40d8000408012af002d6080b00f8300009c0801efd000d4880a2080ed5b001c54819c080033501155c81ee61de700090080095f89e73081a4080031d112f4882b808116950000f88018080011505f1c880340803a8700b700806e0800061080038b045b850006095fd8001c187e60002a,
  0x80002506c09880fa0c31a40374578234005a0802e7f002ab88046682c7400065eb0f0002a0802f83000a74802a0802fed035e688078080fe9b001e48807408003e51bb1b0811a3c9a6c01140be35ed0000048150080326b08006c80221dde70005408003ad00b7a880d40800c77008cc08076c15b3400aa049b800006042aac000c081d2d90000dc803408018fd06bafc80480d3c740018080cc43000144800e02c6d80010083b38001a328eec004c01f644012c4dc6640078080485500a35c84ce0800a670614b880f208066c500566c80060808b5d000cb880520800ddb020724803c08006b901467c830c0801a2101458c80542e19dc000856b5f4000c0809037000644800a0800d3d001bc0801e0800b930016a4800e080239500096880180326380012080136d26efe48018363afc0004080566b0119dc80380557140018083a33d00004c8010080060d5fb77c8006,
  0x724a000060080016f08003fd011841000a6837e4004208071830028f8811619487c004608003551152f0800608012d100261c8036079698000621014400240805671011c04802c092d2c003c080f079006c14802a08000490c1c00801c206418004a03939400822444d000609863d0024004ef300006153bdc00e4c575f401fe080d02100012081a408000df887748802026bdf8003408036cd004f508038072d400052080a943000a14800e080eb390002008018039b90008e080e6810003fc8054163efc006e70f8100010859170002c08408a7000568809608000fb4dbf4c80300800fb302098c8082082688700055882c608001671abf0480600fd3e40010542154001a0baab8003608020290020548012527e7800a6025d9400383e1e0c00460803b7b0305d080064a606400b60ddc18007e0770cc00a2,
  0x8008291997c0802808032b3000930805a1040c4007808035ef005b8c803c04e9cc003008047dd0034bc808c08007bb084bfc80649b2e5401fe36fa3801920804291039474802a0800683005160802626b964009c08678a70001b4800408045f700054c803802b69400546ccf7c00480814aa9000b84806008043ed00413c801e08002a501a81080a8080ba0d0039e0800c0817b800a22e547c0094081bae5000294805a0800dbd050d4880f81c1cd800fc08000bf22060081d43fd228002223c7e40038081df5f0004e4800603ccb80004d08750003c08007ed0894d8805468e830052a0806553025da4804603e1f0000608004c7002ea4812601f1280012071844004208f6ebf000030801e0b507400860e9438000cc0a190001808770000a204f31c003a08316c9000108801a0b9c0c002208001d324d77080061f6c440062,
  0x26458005808000bf08001bb036eb9004a89ce3c001609ca56d000018801e52bc24013a0ac7505000008817e53514c002c080029507a824802e0800c9107771880180b9ef8001205e05c0062085ac190000a080582ed8b000540f9e28009608141a300144c82460801619003210802c0b7478000c0801147001d608048080076100559080a008149e1002130808c0800b1b002b5880fc080169f01fd0081840802db3003a6880027ecea4002e0800251080062f00e80900546c375000b008005570a6a90806c0829e3f00023880660800071080011903e83d001c080162501766480c0084d9cf00003c80fc080051b04550482600806c19009a4c800c11323c00fc17045c004613fc20002608045e304523c80960800409009d888024081ce050000e080a00f1f20002a08002410170ac802a08003b980ccb8838078492800340800161294a508002080d537001184801008070c301710c804a0801093532d38804e0802813010e1480de,
  0x6c2910005c08925c30000988016080040720688c80360806c7d00072080540832d0b000048800801b418006608003cb00ecd482b811b90c0016080037101ab808090084c2dd000120804e0800a7b0042e480620800b6f00320080280802581044610802008006c50053b080581a61c000020800eef00514c800654e530002a035ffc005e0800239046b608164100003d4aee58819c08005510065a080b03165400142070a1c003e08003e500854080300800083080024b01f5e1003402c6b800620802fe702ab0c80fa3c7bc0001408016cf085ef8800c0800097686380802808003010add30800c0800107013878809c0800133012de080de3f4aac015c08003c704572c80080adfa4002803003c0002a16288002208003590047948014080080f009e8c804e08004d504ea0080a8080010f08002cf04db71016618858c01a0080361100067480100fb5a400620800923016240801e08056ff009a6c8414080024b02b294808a,
  0x22e1e8000608106430051f480be1ff9500036082a94026a08000df0534908150331050001a0801997102d1c80f6029090000ac2ba640026080612d0040f080ae366bbc001e0243680096246b74002e452cd000501daef00124084eb8003e087c52b00016480a20801de1008ff8829408000e30127c08060056900007c0848b800429f79140050081ecc700080c803a080074b9efcd0800c0800469117df8800c034d40006213a25400d2082b0ff0005788022080364d00048c804e079c6800265d604c007277c76800301eb8a8020408011a7067760804602454c005c0801349005d34804e21508002200800139019bc080b60649940010358a04004808009f7a4d0248020080555100fb6c801c0aab54f00000c804207423801882936c800d0080049d0ea378818258ae54026808010f1006324805a,
  0x80076d006cf0801808000b301f6e0802407f368002a080266506d434807a0800815672c508010080011902d3f0807e080636700795c8326080173300fd48800a08174d100209480320800d8d02f710801c05e758000c080b9ad003a208068083426d00013080a808111b30005c0801e081193f000b6c802e08037a3009b58801808002ef015408800c080446f008e20801808006a11c58d08050080fc97000590802e08002e300ae3c800610000119a25b8803008794800842cfc40005a9f089400e408009ef059c348248071f54015402784c001408007bbb9e01c8042080022d007220803c0804b1f0029a8804c080707900b190808a08009d901119c80320801aad17ab08803408d0300054080009d03f0a880e62e405c00f454ccb4000c0800833010dac808c080092307c08480c466419400ea0514f800c808000b30251a88042081f069000b2c801808062ff000eb4801cbdd50c0020022ba40012080098f002cc88048,
  0x80030134c8b4807a581818007601edbc004e177e10001408005294f7068814408663e3000040812a0800071072324842e08010c91e6830825608026c300f8ac803c08001f700ff3c801e080014b1209308014383b780004080004905e800801408000e5011b88806c08007cf00290080ac080325d003738801225f074005c21950c0046081854d0000c0802c0801d3f002fd8800c0800dcd0333b0801c08021dd02098880684248b800300801f1b002788801e0800c41008624808ac5beb80016227acc003265e5c8001c0801ebb031350802c0807685008eb880060800d3d6fbe6480047bd1f40008080023304987c805a08001eb10bee08528080040739779080a8080789700a580804208112990004cc804208068c5003ea88144204d300180162530002a0850c470001048036022630000a08011a1003b64804208003372ceae8802a080a75700071480240801871001ca48024d60e3c005a0462000018,
  0x277210003c3068d8001c08140210017a0801e045d14016e16156802f008039ef005cf880220844b090000cc801a08145ed00037080700805a01027270807a08029f300220480dc5c78040012080020902afc0801a0802ccb0005ec836a08031a900aff8809c08f280000e08169490004ac802a08021d700197080120800bfb0056e4801208001e739ee288030084c98000a0800e9b04e6fc8050524f0c003c473dec001608024f702d690803201cfac000a10ace800360818dcf0001bc806e0245f0001c813d3802a60800b470015cc808608515e30002c080060805bfd01787c80be080085300214880261a3e64001808127390009ac801c06651c002c1f763c00ae080038f009e5084c69ac374000c021bdc003008164ad00012c800e0763f000420edecc001e0f3f7000180803aa90385c080280fe1900032a606040018019ea400b8,
  0x21560004e0e216c0030d7609c006a080064100a350822a0800209008864837008000e901b0b4802a936228003646bc54002408001f301d13c804e0800dcd3c8c588038081d48013203d3240004080006d08000ef025195001a02c6c8000490de6000081920700034317bc80038080ec5d0003988004080078d0b27708032080035f0051dc805408006c50072a48016080002f08000a305bd89005c04acc0000c1424d8006408005f3083820801a0f3124003408009710840cc800c031fd40006080031300d7a080500532000126081556b00293c81aa08001cf1514e082620805419005d8484d6080138702dd9080780809941000700802808037df028a10807e191f64001e080193304c938801e044d3c00380ceb6c0072080d247005ee8801c0804603006c908002051484000a84bf88001a7651c4001e08677210002088048080014b01098880646a11300020,
  0x80aa3b003f20801e097b93300001480340556ec007408189d70009d48046d22ec800845f3340003087882000680812c010001f08096c3697c0028082db4b0008c4800803e9cc0012080161900116080ac0b94d8006608c1b40050025d0c0016080b7290001508012117f6c00560804bbb013ae0802e0800ec30167dc8042080edf70003c080082c66b00036080eabb00050c808e08000611ac92883300800373005d48835408030a9057960800c06cd08001e080746b019efc804e034dd00008080003b08aca0805e117fe400140804b7700335c800a053e98002c080006d14713080340800be1006c48806e08017091fa39c809408000650b9e8c808608000c70800191171c89004213330c005e1ff098003208001cd0a92448012a2d370000a080001f08000970cbf35003e15db80000a0808ba300f0548026080037700e56080900802ac501af0080780a47d0016808016550811408030,
  0x8021a103c860815a0218040012080004f032568801808259390000d8801a08013bb0146b48018082a5e3000d64803ca91234003008e590d000014803605015000c62729440016080047f1f72388074a7d550006c67481800901023c8025627ff24007a08003a90333c88082769c5c00b6080007104fb8880a60d9ecc002a3a59180212278f5402460800c11004568801c3510c0000c5f1bb8003808041650097b88052034d94004208177c70003308066080384700c33c80480862c75000174800208067e5000b308028080281f001920801e0233dc001a0800dab7d3cf0801e08625400523b95500026153d1c0054068e9c03100c2154004a0806fd30005a8801c1fd970000c0b8488003c0c0960006c08000d3040998803e0802ea5004fb48034077a3c001a01a630003003e65002520800e9b01c8d482a6,
  0x2a72d0001806a1c0002a0a47d4002808003b910335c808008006c5031b9481320800cf7004118805e080113924533480068e9f50006896d06000a00815871000ae08048080c7670007b08036080050b49ba2c807851ce340192080010106cb1080bc02d2d8009008017e915534880300802fc30273f8805e081a9bf0021e481f217041800da0db664003a1afd30001e0801795002f04805a08016af02196080509f8200002ad8cafc000c083f6d9000094802a0807e7301114080a60804bdf005fdc804402792c01d8093bac04320800f5b4171f8800611646c001e2b179000260eb8ec00700800be900a884800201d6e0000c97fbb80004068ac0000e080091d03916480b4cc904c001e08006a312280080060801b23000ecc81e0c6e89c025c54435c004808310c001a080006703db5880549756b000580803dbb0004208020,
  0x8000ad075bc082f29c4e8400c22100f80024036c100082084c0c0080080da5f0007cc835e57b5b000301b0b10005c08016b50026d880240805abb000f50800c01b3980046056c640024080005309498c805c18473c003a080310300f6d8802c933d0000dc3a8048002015c7a8004c080023b093d50802024a2b0000608873130000ac80520800cc7002580813a08003730117f480420232a804da081082f000d1c804608064030069488012028dac003c080110500b07c8012661f08002a0800a9701467c801e083acc9000438800c07fce0001a0a556c000c01d984007208375c1000130809c08001cd027b78800408149990001b0800608024d906857480482482bc00660802f09000b88802405eec000ea0b49fc01b8d59d04008a404c18008869bf88011c490760000a07c884008a0800eb1312a688044,
  0x8264d700007c80340800a390414248036080042d1b65408038082727500037081180802b3108e9e0838406d4e8012608000494e3534801401c1b400300800b110016fc801644d0a8001a08000b30290a4800c0cd8027000004804e1d5b50006c26d778000a0801b6b01829480720801945001b6080aa080042d08005db0053ed000608001df3c998080a0c5a840002a080022d00846c803e4c529001aa08009ef07bd3c811a080015d0ed5f8802a080a3e1000a24824608372b9000098829406f820001e0843bfb0001ac8072080062f005540800a44cb740036098dc00012080832d001e3c80782800005080003d42cf550030080e71f0019a4809c08006f15d003c80240803ad500210c802a0801f75008f58803c081344700228081e82bfb10000a0802ce104f344804808207bb000204801e080022d2fe1708050084cbf7000350804c08010af05bdb880422b4b74001a3143e0010c09525c9000018811c01a8f0000c08a2281000038809c,
  0x800ffb0468f0819e080033dbb9e9c80e608014d518bb5880120aab7c000a05ac30007808008e900c4e080980800593006bf080061c526c004c0595bc004a08003ad06c4b88084080026b67d77080160808927008e14807a062530004208003cb0a085c80120a1663d000008806408001255f57a0801e1e507c006e08016db05429880400871033000048801a08000ef08003c70186ed001008000a708004c70190bd005a023ac0003c0800a97a30de8824e42c98c02b8118c94007c08000c509021c805a08002650108f0801408001150352a88024382520005a348adc014809416fb00000c806e080019100e000818608004cf6d9c848004080443f028d04801e08021410399f0807e080058f0161f48048080260f01c854812e0ff598004c0801ad7014b5080381685c0001c08001fd0dc5d8800808029650095d88082084294f00003c805a08001cf08002d7034441004a08006b901666c810e0800b2307b730809415dc38029a080049300bd3c8050,
  0x8004430065408050080bc8f0004608066080f8f90006dc80066ae3c8005e08008a53716f48012080004f03fa9880ae08010c90092dc80e4080082110d72480060dd958003808002ef299a88809c56dbf000960800125224b4c803a0803ee1062370805420fbc8004e16e84c003626a240006208057c5011f3c80d0164694028408001cf123e0c821008006cd1ea43c81ea081949f000120800208005ad00595c80421cc2f8003a0629ac000204f060003c642ff8000a05d354003c080ef2f001d4c80a408007c319957c811e2dfca80140080c4570002f880540800d1f004c10801808001d3008180802e0800599016f5c8006087bb4b0001688002065b4c00a60a3398001809b33a1000018800c085da2d00018080c208000df02699c80fc0807e010004c4801646ecd8012c0805639008b80801e0809e5f000324803e6fdd7800302b50f802387d7648029c0803e870004c08118,
  0xdddf400062c8238000c450550003408000f1080068301c2a9001e0800295149db4802c18832c00700800083080011560b01d009803b3cc003c08064150167cc806a080204d0014e8803805aaa800881000025815cb880c0b746f8002a0805e450015e480d208000470944a080240804a0302c628802a05d60c0024ddd87c0050080090502593c805a08000fb217228809009cdeb1000008831218e654030605c7e8012a06075c001404801c001e080002f080042d1b42210004085ae410000488072210fe400600a1715f00000c801a0235000018053d50008a08004c1644fbc80242ff674002208005953c6d508102080099ba450ec807808004256e9e5c80128244a80036080763f001dac80aa0803d430012288226073a7c0222d86f48000c0800e2101d010808c2e3588015c080074b0105a0805a0270ac003401af04004a36d090001208083570002a48166,
  0x80071f1c237080280800b7b03af2080bc080070900a298804c080430f03207081700800751004e5080d8104bc000840801ff315510880280306d80030046518000e75a42400340801b3701a544800ea6cac8009008004b1229a08808208008290065dc832a080003b079b9080c0080002b054690807408005fb0f4bc8801c0822a27000090804208b569d0000548044130cfc0084120a9c006c080183b00b7a480a6090438010a0255d4025802dfec006c0804b650061cc805a09ba88001226807c000a08241570000f08032080227502416c8022080032b0160c8803c036c3000180801ab1023940800662a75c0068080202d11d89c801808006f100eabc802809ef93100000c8006080004907705880380805fa1014818865a080402103fd7c82b20804faf000370801cc9c2e800180800469003dc8801208016070a20e4802a2b3fb0002408004550800511009d39001e0958a2500000c806008003cb0249fc808c,
  0x55b02c0126051e6001540800301008358806e08118b5000aac8006178c70005e0801ba70015248006021a98004463d00000340887dbd000078800e07a71400a009129c0074080440900a30c80de080152b22479880340809f8f0014d08024042b58006c715f50003c0208f8004208092e7005f7c80a8080041b26b26c801e03d8a8032a080154120a264833c0800cfb0050dc806c04d3f4002008042550007e4804e05a998006608000df08001250bffcd00721eeb58001269464c00340f1fd40032748288003a0293f4001a45e9c0002a081f163000974801e01af9000d02c8950003e08004a314f5b48036084cb2f00003880960801b2f00614c80300800eed05d2cc802808020ff00f5c4807456eccc0036a15fd8008e080857b001bfc825404c84c00ae08010e704e47880060800cbb02060c809a080514700040880549c50100020,
  0x800949001f74806cb620bc00f6080033b0067b0811c04c13801aa080061100b62c8402b2b3a0003c088fbc1000068800a0815daf00078c80060800049080013904dc89002a08789230000e480ba04a94000020200bc000c080138b08ca4480122fa58000466e59ec00140803383000b5480e4080356f0012a480046028ec003c07fd4c00480801c1300188480ccd0a52c00480a169400360801993017220801a0802bfd0035fc803c0800c6100ba0481ba080097114c7c0814608016cf00f78480480803e33000974800a080121f107d90801e082f1400360800bcf047d4882c041cf38027a0dee1c00300802ce90005dc800c080089f01551c802416ef9c004205dc30006808032e9000560802e03ec9400180801a5116050c803e0806241012fe88028080441700ddb8808c0e489000545ac0680012080064900509c80880e340c0074080095919293480a80805a67004dfc8198,
  0x7719e8000a57fccc003008021b30a9074803e08007ed028ad88006081caff00020c800c08b9bed000064803a0800d85130500808c3562a8019e6f1234003c0ace7403c002d40400ac08006bb00e16c800e08001c9cec44083400800d8b2d0b40800e4ddb8c0018080b579000a6c8088a7073c006008026f5015aa4803e1d1ba80046080083300497480240800b8d05414480180802717000c0c80b408008711d888480089f356c001633f4800074080b989009d8883900266d801c208001190d780c800a0800c95030de08030080004706ac8080a2082577d0007448014080110b0f9d6c817e161208003e08009ad18c8a48094193d34007a0800fb5047480802403522800540d53d0005e080470f02fa848054080283100f8c4808a08000a7019758809802dd28003c0797300076080c697001734802a102c30000c08004c70a3a2880320b251c00940802f0501257c800c,
  0x1c2510009c08023dd009018808c0a28c00118080002f0800059199f510012a683cc008008420d90003348444080864d002d7481747dd604019e039dc0002a0802635009434800a0811813000bb8804808033f10168a8800615cbf400140800e59002cfc802205d870009611e134006e08031270005d881540800013146520801a08c6e0b000034807c0c3864004244ff10005a05e47c002a0c451800360458f4001471a9c4001e42e3380040880f38002008001390fd7c880121f039400165e6cf80072080187f01bc3c8104080078b59143c823803ccfc004808058270005c482b80871a400c808a67cb0000dc80760800a2100a47082cc0801a510fe09880604e0778001e0a067c007c08002930463bc805a08da50000608001397db0a4803e08002570d5ed880660800be100c914800608003a10075d080160800e9b6aa04c805a4443300014,
  0x7a98d4006c0801625030c548012080030101d880800208070c70034fc801008838610000248006082407f0002708078080491f0186608024080002b080005311a3790008028cb80004080022d0fe700805a0801843002f7c818cd3e6fc02d208023c9016490800a06e94c003e08004e100d100809604596400300854a570000dc82ca1926a0002209d2b4018808e3321000014800403912c003c080264b00f78c8006080002f07bc00800e9cd84c00120802eb701864080280800c4194a130802008125db0006d0800401fc380084085d9b90001e0808c08064c102325880583e326800d414d61000a2080030508a1dc8078110884046808003290a8d048036043240009008008ad003b2080040812f770001388014452350000c073a18002e0801021011544801e166d40004e2ee0e4000206e1e0001c0800f53042948802a88217400ae03fd9800500d30d80004,
  0x91ae1100001880200801b25192ff8805e0801b4f0f5964803208ecacd00003880827cb66c00a808092ad0003cc8152082d0ef000500800a080037100aa64802608003590d612080400800d3d0a356080b0080040f0c0d40800a0515940002144e48001c0827ebd000090807408390d300005880b8027af80476080052700655480040800dff06f0fc8008c2dc34001608e95f3000048800e84667c004c353c640006079428000c1259700014501f080028080075101096880ce03da7400467c3dd0001a0801b2300130c805804be9400025343b8002808019ab008da883442a977000cc03e4c800120800095296c8c80060dbb08004227f3dc006a0800d1f0e50b081b814bd60019e081d9ab0001c4805e083628300040880b00803c0d011a98810e080041b017bdc80a60466e0000c080a723005b0880324d4ac400162f6ce800121d0e2c000c,
  0x802519002a6c80360800e71003ca88026081801100025c801c206124003015b6dc001a0800829007ed0806a0800a3d056e1480260801bbf01d8f080280805fb300dce080b00449000012081104d00416c809c0b168c002420bb1400282408dc007208446ef00010880500801a2300924880282452680128084e56300008880100a921800aa0802327042bbc81020800623080074500329101440803f0d001df88148021f4800b608a2a1f00002c8034081689d0007a4801e0800167031e788018085a22d0000a8804815baa8001203c59402c0080de6d000ebc815408003a108005b30058450026080020b0a82f080220a4791300000c80aa0626480010954b88006e7828dc00fa0ca87800540888b230000c080240800d3f0115f8804a0803631008d3480281b77c4002c08002dd2425e480285930340002080009d08000bf07f149004808acc2b00009880100800883530508805c05a280004608002cf0122dc804e,
  0x7f7790002008a856500007080602e529000600c9b9000a897cd000088080249b0224108014af85c8002a080a0b500024481f205473002f808005b303afe0850c09d6e80004080017504c3808018713d30003808003e53d65a0802e08016ed00918c80504602bc00464aafd8001e0a90ec0026c4a4d00004080205f0010f880260c07c4007222a6f8001824b81800247fe560001c080064d02191880060804a810037d48018d5f684000808028bd0183bc800c08453c002e485da8002a2e30ec003c08005151947cc802a0803bf5000948806c100002f0af9b0806e0800eed5dcba48532080003d08000657633b1000c019f08000c0800cbb02f4c0800e0806a690061c4802208188ef0003608032080037101bd1c80765d95d00026084c77b000344807c080094300c45c82006bc50400940475bc002404b98400360803f37006030804e,
  0x80b345005c5c80340800407696fcc80140674e4002a080051707c5d080060808b0d0001c480100cc00c003808001eb00feec801608007bb06f43880ba2d7c8c007408086990005cc801208034af003578808a0803f5f001aa4803a080008b323e20800e0e1aac000c76490c002408001f7025454804808012b51e8314804c08004fd0558e4801a1d4ab80010108498002a02f574001a08006fb00736080166778d40026054f080052c2f13c003e0806b39008f78803408068d100dfe085b8263370001e0800185020a24846208bfb0001808000c5080010d047881004a0898c2100007c802a0803761000988805e329cac002c14d484000c080308500ab2c800c080706300227c80240223fc00220813b3d000e58802008039010010a88012080841300022c800c0801c9900e0e480103a974c001212d308002a64a67c001e03bf8800860805297002f2c800609f2e00028,
  0x800fd1004ecc802644f0f8040808023f30c038882346a4350003c3614f80016082135b000654800c0800b290050ac80060ff37800480817e45002058806c1921e000380801d9f0a7a5080a60803d7902ef2c802a049230004808004074277408038092b3000222243ac00440801ba7069f74802450dbe4002204ffc803e0080026903065880120cae44003401aa0c007e13c770022abdb00c036608011e7072c1080f0080038b12fd1080060cb96c0022080037317dba0802408001fd0090d880083daee8000c05249000168261f4001a2fec30004808010911f10808004034428001e0801d690bc8ec801e080179b002a008012094177900000c802608021b505d610806408098f9000ca8806e193a0c001c58dd3c0018213ccc005a0800071258810804e0918def00003c801e080aa39000168837a084135900010484f648cfd80062,
  0xc945c002c0802417001e7c80de32b4c0000a0800493029d84807e08178070002d0803625cc4400ea08003f10499508002088504001233d7f800a008021f5001878805665d8b4000607e6d00096055dfc00b4082a24b00008c80a018c234000e0b1ce00040502ce0039c0354780048080127944dbe882e204053c001e736f98001408002830b3a70800603f01400222861a000440ec79800123600a4000a080162500c66080981de1b0004808000a30177e08010080177706918080aa01aabc01e606af6000c40809c2b0082c8806e080046300592480b216909801620ad79c0006145878006814a058003035c39800461b33fc004e08002a511ae1080020800a8126175480460800dcd0547e080122a36fc001a01a918001c08001fd7df3d081ca713b6c002ac978f800ca,
  0x8001d300a92086240805eaf0105d880685fe6a80024080006708001a52dfe01001c1940b80006080064d0154a48018080094d016af480b0086b4df0000f4800abfb2a8005408029ed001dd0801a08000951173ac804207646800180810111001868801e8eb10400363b2de0003001d380001808114070003d0802408003a10851d880a0080115916a8c8801e71abc400de08090e9005f10820a081c0490002ac8050080017f08002dd01c8c5027c08016090033a480460800db7001428811008003f1020728805808000a7254fb8c0300805bd500dc98803e09839f50000148172080103d074bf88258080005908000d303cca90008080116301afd8800a13b234001a6000002b05d36c018080055d07eaf080040806367013c088008086d6390001b8801261fb6400040802d890257ac800605cb80001e537f0c00d208002832c0520806e42643c0306a369d802a40800f07002bb080660800565018f248032521fc00054086f780022,
  0x8000b3194d00801a080f91d000604800a080011500f168803c08004250800611004ec1002638716400480a26f2100001480520800dd54ee040809c019f98003e0804e5f0107fc8046080268f0052808054104268008a0746040012080079d68376080440802197006358801e0821c4f000644800a080061f1093388018080254300127880b6080315d058cf480ae08074dd0004f083a80801d530fe180845c0802d1d001a68800c081013b0002f080ac08012fd04df888060085f4cb000258800e08000b524dd74804608005290068d0801208049b5007d3480de080006508003a10ed271001204263c000c5778cc000e08049e1001048800c080010733266080220845cfd0000e4801a8b94f800220826c5300057c804e08001753031688024bf9400005408006c503c4f8810e08002510313ec801a52ca7800340802e97001860800808017630033b0804808000b5019000800408031b1005268802c31d860004601b90c005c080312102830c816601a7f00018,
  0x21095800fc082e9c90000d0845408001cd00b478805423a9c000500804eaf001a60804e080780700199c800a0800fad132390804209894c0114083e92d0005ac807e01dda8002a2712cc0012078c300078042360001808000ef1a901080920812b3b0006f481a8080033d03851480080805d6500f6d4800c04c3f400421227d000480805363000e00801c0800acf0630d88020081d6f3000128801659c484008cc89a7c001204fd6000280818f2f0003f0806c085d3f700016880080821bad0000b8805e080082302fb8c813402d49c003c08021d70019dc81080cb5f4012a0818253001b78806e0801c73006fec80c00716a4004c08082f10005dc8078080a9070004ec800e08001750cd648802e080069d002bd4805c71edbc00b4358ec404840800a5702f76c800208001c90641e0805205b7640078080d60f005d3c80300820dc100047480080800e8f01249c802a08003730336f88004,
  0x14db1000500804771003bb0801c555b88002c1ff30001ce02e4bc0342155d200016565a7c00500800dc9118654803c0802cef00913c80540802c0f002b1c80ba08006a1004d8080dc05020800620807ed3014f84805e1c633800600b46d80020596fc80036080102b09a454800a0800fb500aae8804a6ef61400103008c4004e08067bd0004c88066080013d55050c80180801aad032124809046e60c000c08006fb33b19c82c60875f9500009880640800869004c508128080039752d5a080d0082975900030081440801369020b08811a082f0770001bc811c0402c4002208008830669a88012080027700c2c480500e62e400ae09d432b000008809a0a182c000c100003d9c86dc808035b7bc001808001516ecf2c800c08007b52365dc804c31b564000208102bf00053880e8080419300439880540816d77002a00807eb9f6ac0080393c14003c08715870000948102,
  0x802f4b00ebd08084080009708000d3223b39001208343270000748012082b4000fc080061701d5a8802a080077927ab94800a08286000140800925019cb8803c08017c9006c40806c16ad98053208005e710e7ec801a0801b83000850800c08002ab018da880364778e400040800be9003c0c800208012fd00794080280800059078ff080020801163015484801c094ee4009808059450118548012080010d0280a0801e1f09dc0082080139d001fe0808408009a30bd378803237b17c000a0674a0001a08002e31da62c802a08097b1000758801c08000e903d020802a08000b5019e9c800c025c2c001a080bbc90001c0804c08000ad027648806e0819b350005a4801e08008cb03c9d0800a0801b6500441c803c08015f7003bf4800608c898001210000252ea8d4801a671de0004608038e105073c81e8080580f01167480b401eb3c00e8063abc0072080017501b8888006080026b345f9c80360db7b0003e08677c0082,
  0x800b930041288068049b68001c1b6e7000262cabb40012091497f00002080540800a6f002708803008001a32cb028803007c6a8001002d6480014080ce650011b0809a7a52b400e0021cec00e2063e8803fc080788b01584080240e71980068080ca4b008ba8801608001fd09d044800808004270040048048080281b04e4e4806c019e440034080018500f744802605dd30003c0801ba7002168804608095090010d4832a02e3c8002c34fe20009408003cb0065b88036080480100048c800601fe0000680577d0003ca2c5780010080014b065fb88020376fe800a60f81840006022500002408002dd006978800e0ca661b00000480ae0806475018ac08034042798009e3c64fc00eab71a78002a812e1c0078d2032c003008000c7275b24801608005b37f255880140802beb059f90807e08000f1015eb480220af0b00080,
  0x8005950ab0e08030080060d00bfc08016082a815000c6c80a2080035901a2b080b4080063d01762880bc08002b315cd9080300800a817254d0802e040be4010208013d5002070805c1bd40800dc0f75c000080800b5d058af0800a1cfd34010e080612d01bd808030abe0a0010e2d43bc002c13f15c0042cdf5c8003608027370c3d6c807e3c44c0039032b5a000ca9a521c009209599e3000028801808ee6bb0000588012c3c3a4006c0902d01000014800c080006d080010d03b955000a082a0e30001508030033810006e713a7c008a10c04000fc0800313080067f00782900ac427d10000c0807a23000318801e09e2e6900000c804e080038b042f0081322455ec01b008002f901647c8206080183b0190d0804c0810f1b000798838c081412900188080100826f35000060802c0a2147f000008804c9056100074087c6800060800047080026b271c1d0028041154006808002a503f8fc80e2,
  0x807a93001e188126080051700932480aa02ad1800100830b9f0000a8805a0808fb3001d7c800e01f558001c08072b30159f0806e0810aa5000dfc800a080004908001c96063010212026ad400946b7834003c081c6f7001c14805a024198006e0804223027184805a0817aeb0015c8827c03880001d408003350066e880c608bc7c00ae080011913edf080460800fbb013b8480860fdfa8001609aefc002a66d2d8000c089323f0000c080060a620c0072030d5000680800107080010f156381000c08000c7028d48803a714b04000c086fab500003c809e1b3ce000040800f2900682880a8d5694800f8d230c8004608ad25b00005480740803a51066acc807c08205090009cc82ea0800971098d8882ee080006b0538ac80dc39c8c4001e2c6f88007e08028210293c4804a08006f701e3f880280f7728001460754000820800095080048101b48d009c08000e902b764802029b8740012,
  0x8017bf00db10804808011d100b3c082aa0802203011e7480e60aa9e00036088930b000034810608000b5033e2880020802d0709808480105ae5bc00ae0800ffb55e46880060804eb50008c48032080bd19000a88808e19986c000e511880000608000d30178f4809a770f400008080016f022550804808000a70247a0805408010bb015e388018110ab800a0024c1800500800ed10244e8802439ec60002216b144004e080254f047f4082522053bc039e0aae60002813ffb0000208353bf00016c8082080470f0058f8806008022a3025ab8802c0804db101c4508010028fb000144e75b8001077ae58002c0803d6f03d0d0803c0803a0302f1f880a64073dc038c0800fe90030a4802a08000a30800503039e810004082dbd500040880b626b484001608003b308004ff00516100603b5b6000061a14d400143c230c000a0c4548004408000a703d4b0802408001d33552e88028,
  0x8090c500053480da02ad48024c0808c1d00028083f4080025f526d58802a08044d70011ac807808004550f32f4801208000290800251064291000208605b1000044802e082df9d0000f08050049bb00054057e98003c02c3f0001c1237c8000623e17c00b608005f303c32080124919ec00540800f59017b3c81541448c400c8955fe400060b1470001008565d30000908068080432500056080060354c40028b36f3400721547a0003668079c01ce1e31f8008a0800a2100c62483009c44c401ec080952d000f9c8092819388001008018550f2a1880500803e110060288024c1ca0000160810933005934800208002f901bfb08018a4b4e0004208012fd04462c802419bff4002209105b50000308056080011b4075f4800c49058c005a66d948002808009ad08c32880380800a9700c158806654b8ac01cc080037360839481fe1554780014,
  0x11d85c001208004d51c078080fc1d30080004080013705538080ce080085d008cb4804808017e9000f7c801608013ed002d18812809a498006632c924001005a3540036080181d0013808006430e3c0042080352d00d95080b4083302300040882360d76cc00641994ac004809ef4c0006080b8cd0004c880920825a29000074803c6b21a404fcd4cc7c000c37380c00020805cd10013a8801e06e3540046699b4000c8080aefd006d30803009a09000162f142c001208171b90015008030080b2490001e080a808fc59f0000308014027c0800a248720400045f4e4c00060810a41001b30802062b8500190080085d13629080500379300148080050b01cd40802c0c360800960805e7301690c818008d709900003480460455d000360a6bcc00420805bb100e1c0802a6b11ec003c02db04005008000a302a7c48004,
  0xdb780002419f0c8003017a678002a026f3400860aea580004081d27900099080fc08073c1009948801e080146b06e0dc805c080307d003014802a09a62b7000010806a1d48040030081576d0002dc80842560d401b20815d130001f081f8080e22d006e20843808012410829f08192814b74003408041210004bc8024080cd3d000d74803e083a6f30000a0801c0800517002fb8802a01b51c001808099ad00072c80260800a1f49542880820edf84004e0da868001eb3e0d400081614ec000408007cf0f129c80204d7134001c52e384009c25ca9400901c97f400f89c0874011a881db0000a08080ad0002f480020800f6b012298803a7677b400de0802b8d00d78880c80800377103d98823403a010000408024850a52b8804208004bd01de8c807e0800283010b78809c4a5a1001da080004f108504826c024ddc001002439c0050,
  0x8145450001cc8022080014b012000800608002f901098c8054080011b08f184801a080188f022b28804607c77c00e00c22cf900000482800802dc70007ec81da029b38001802c238002a02e2e4000e08010a5052da880660e888c013e69ccd000400800035057db0811035761000940800a49a7e27880aa083b717000544801008021e50b0c7c802c0801bef00089c807e080016f08001a30b1b61003416ae6800020810bd70000f4800a080033b1985a08002024d0c006a08005c90270d8802a08011d706c6e4808c080622100af24802ac561c8000408000c1146280800676011c0024c1a6c401b208d7b7b00003885a4080011b12f780801808002e703e910800c2a2a18004a0802c590466ac80d20810f0d00070080d2021d4c0114085080100023c8130550be4000e506ed8001208303dd000064800a590880006603185400740807fc90011d4805a06eff800180800419024ea88034,
  0x8004a9013a6080302a0500000c080179524f838802808004451307b88044199130005e0e8a4c00261ec4b80082080215b023ba4800e1bf6380042080491900175c801609da28002008011c3176758801c08003710207c080f8080046903ecb0803c08000e30446d8803a412b2402964c0a18000c3aa720003a08001610b778c804e080eaad004d70806048e1f0007208006f1004bcc83fe0801a2d00d43080ee0800727b1d854815e08b95bd000038801008022730db4c880563683140022434e3800500802717002368801c080017f7c75b080080800257009920801c0301c8009c08001f702b710800e6c6044004201a650001c080b39b002fb8803005f4d800260802c3901647480ae027350004c080027703a428800202f6840028051234002a08018ad025830819a061604009c059c9c01442d02cc021408a54c003208015f70014908006,
  0x30ffc000c0887ed10000e4807a7521b8002e912a44006c01ddb4014608005ab01d648805a7a4c1400240801c4500148c8166080004908000a304686104b2263be4009602b4300046080b40b00783c802c02a16c001e0801db300fdf0801c0804c79008c88800c13ad60005608b2553000014803c08005bf02326c805e2b0b000176059cbc006408002ab08002f9017905000215fce8002a080028302bb7c800cc1f1cc0028082016d0000cc801e08011d12d0510806008001990395d080681623400030080028123bb208010080048b028740800c083fb800200801afb000ab88066082e8c100005c804c0804c01001464812e193898023805ae8803a418fe3000162dfccc00360800a990dd0e8802c43b080002e0a04ac0038045884002208638c3000030802caf45e8001e67fedc004c08027770df614807a08012bf001270801e08001b10edc74805a,
  0x80006708001250274e100240806f2f00cc788020492b18006c08fcc001ba080016700a8fc807a41fe2802b208004a346ebec800a080002f060420809c0563b8002a0805c470276b4808c0800355006b6c802a087e0bb00006880300806cb30003988096083ed1100008c821402e49400b60803a2b007e388036080f7f10001c48016042450006c0801079370548801a08062a500047c80d6080032b04a418800203efbc00220900e2b000030800e080e1b5002f74804642832800ae08076c300eebc80d408000fb021fbc815c03abbc00ca080abf10003a8832001d48800060811b1300134c8046080006b03dfe080088cdb9000220810c87004f2c804e0807897015270803008010c102c31080aa081ba7f00029c80ca0806fe90019c88032080f137002a9480820a62c00012081bb6900039c804a080ea71004388804258cb1400520c8be0004e01d79c004a08003350088d080ac68815800560800c8900240480dc,
  0x803ff10052f88084240c0000d413cfe80040029208000e0800853007dfc80160800283011250810e937be402cc8c83f401ae02f58000c017cd0000481c21b0029c05bcb800760801d5d023c1c80120800b93886f38804a3d4dec0010146094000e0b55c8001c080049d09d2608032049ebc00160281d000140800371048e3880420b3384001e14de480048080109d0075f8804e0af7fc0066078af000540801837001dc88006080a56d005884807003876c00021c69d8007c080af0900552083ae080018d46457481b0080017b0096e484020800dc702e56080420299f4005a1eaae8000e37f9f4001e084e2d50000b08024080011508002f9013eb900060801ab90195148036080153d18f13080180832c830000e0811e58de5c003c0822b710003cc800e07e010004808001330800277032781001e11b96c001e080ac390002088034,
  0x3af1740004082c3db00009c806c13c5b400500801bd9003ba4814827f4d400960813c430016f881100800347043ec880e8060828008c08006fd021fd08216312d6c023a81b03000de57ce0c0046081b7bb0001688054069a20002405bba8001e086dc8700003c804e0c390000189cf870000803e44000ee198b04000e56ad480052080a7150067ec803208004c7003a408166080623b006bc4820408005f30052ec800c0802e3707d3348020b2a59400a208006fb185b9080400800971105ff0805a5924f4000208018c10ce3d8801c25de200006343af400324523f0045401cc980024274f8000868320e400a0080ffef002c94806c080089b0092f480083e1f0400d816bd64004e0802d4904910080480871d610000b080720812c250011548054af4aac00420800083048ca08036080199916a024803a0800623451c80803c,
  0x800eb900b6c0807609ebe8500000c80140801e7100e1ac80960800f29014200805a0b905c005a0806929000688801208000ef01471c81601dfcc4011a9b4780000866f610009c08003fd56c518835802fc280356080232f0db2d4802208128d50004688020080009701e7288006c75c7c00305614dc000c0804be5001f048034098c67300000c803e4c0670008a4718d40034673b9c0030080625f007aac80660865f710000d880c6080038b4f50fc803808020e3005044802818429c007208014d500451880060805a0d00c4bc803808049450039ac80f00705f4004c05c4cc033201ab40002a080654b00062c801e08000353d58b0801e080335f08dbe4803a50088000360856add0000fc80507d47dc0376080013799fd98805662ecfc00f622885000120800a9910324c80880802077000cfc80120fa518005a047e5c00322db48000462cba940080,
  0x80010d05603483800806f830008b4813c33e81403a80a7ea4001e08057a901d5388014031100000c63a5080010179688002008001b126b62880160804879028d9480063e097000020802fed005bf4803619612000300801f67001480801e42ae1c003001d68c00940804f6700045c820c08000c52ef6c4813c080092f002484817c0803a8700a394800608095170006e8803a042774001208000e508002ef0433510098080004f1b136080580801981003390802008007b5031fd0800607e5bc00600800101b30d34856e893dd800500d1af80018081604f002578800a2e4a6c003c0825e8500033c802a08001a551e2088012080003b0800047210e050002080010d02fe908004025668013257a8b4000ebc2418004c08001df008bb0803e027f8c007e0800bc30206188018981b4800660818d090005ec806010061c001e08013f9085ca08040142e600030080023b0064808020,
  0x80015d014da0801c080005902a94880241196a00002ac84c4007871ff5c00182dbdf4001c0b259c002a1127d0000e428e9c00104d7f0c0108080215f00b15480fe08036bb041e4881720802ff9036ce4813410000bf0894a4800401a64c001e08076210034c8803808008e9040b288052087c53700005480c008013f902a48c80503dd6e4010002907c02c6c47638007610c08c000204ab7800485e3a68000cc9f280004c08099910027d880a20801cc90b270480020813f3f0002608028080071f025a70808022e6700070084870006203b00c003a99112801e845009800521ca3f400540802f6f04c6ec802c3539a400040320040074dd05b4005408019db009c4480340807dcb013cd480081136d40006080147500707880a2117b140076b70a6800600800bcb006a38808670b4540040,
  0x8023530aa1c080322532c4001c0807dad0051fc80620800bcf0092e08040080d6ed00012080ce075f44001808004635054fc801e2433b8009c080613900046082d035b60006a808002d7248590800a0811ce9000234804a1dd24800700800ae50230288008080c6590005a8801608367990004748018080a3f100843c801e0802e39027780801204e15c003227d5e8002a237bb4000a03bbb0003040e4b000560a3b1c001e0809151000f38800408043a5000e40803e09264df000044802e086a6ed00007880dad129840034080e09f00012c802024ff1c004c0a1a66d00000c80146dd66c0004080102b00cd4480560496b8005a08029d500a54c811805ffc4060808006f10b1eb4825e08a4ed5000098809a87bb2c00081b0274001606037800840800bc300ce70801a0a0c6c0004080752500270c805408003d700d2fc800e080046300f1f0801e04516c002a,
  0x2d4e4002407ccac002824717c0008195c4c00b208003970b29f88014080028d140e6081300804b2500084080e4080b99900079881340805a1302e27083f40eb4b80174080044900b1c08080080042507ba408030080aea7000fa08012080035b00482c8052030318000e09b84e500001c8088588dec00260485600060080398306f16080100801f8501fa40807a0460cc002ace5078002801b5b801320800511876aa4803e3bbcd800e20b9e2c000c0800641d94e8c800c01c314001208722b90000f080cc08000fb080037301ab3900420800c6d01c3a480a4082684016c0802d7101f2cc87320800e752c03d0802c02e7080018080079d007bc880ae115a2c004669c1e0001a04da7c0004081f8a9000e648012080077326d54080144bf2080016080127d0ff1bc8084080007108000e9029cf5001a0a66300018557200005a08015c50233e4801008004430931d48036,
  0x824c2b0000f08084080004f02e1b8800c0801c81101af080b00ee43001f6084f55500027c825e082068003e1f0694000c08002ab00e03c802408112690044548010028f740018065d0c005c0800a810652fc80760804b0b0049688086080042d3c1d5c80341a9754001a080689f00041080b2080114701baa480060883c2700012080ae07ece40158080208900614c801233bad0002208027e30098f4800802ee940012081fb7d000e38801c71880000140804193016528804c080246b00f0c080d208035ef051d2c81d008135610005cc80287fd75404147f179c012e04ebc8003a25d96400266f1918002208014712ccd0c80620230600076080172701a2d480140800c5b1c12048036080079f00b1a080104c20c000de07bd8c00027c820000f02573e000423ad11c0028163104000808004c10130e4800609d385100001080400801583040890806e,
  0x8016db000bd080260800137120a548276da9c68025e07d954002808001bb08001c9030c55003c08138430000cc804208007e1012bd080c2080801d00df54802415937c00220802fd104cbc08032083e91700012480280d272c003801be84002801f8fc00180a16a1300000c807808163c7001614801e1dfbb0005a0801307012ef4800c0800dd50121ec801e2fdca800300800481de1128805a046d64005c080429704478c801e080aa590006e0801cc77538002aab1f44004e08001af00f4c880187b907800320802e930019ac810608207e9000738817c13762002ca02567c003684a420010008a93a5000060805c080021d033068801608833b70000848006d85df0002a081b7cd00191480140ee9e400c00573bc02882482cc00ea080074fcb42f0805a0800f5b003e0c802e68a9c0004e2eaba400480800fa300891c8078042f54002a08036b907b4b08030,
  0x3cfcec000a080062f007038803808c2401000038802e0858eef00009c8068928064000a08073df00028881b20ba5b400660804ab1000478801808021e50a6cb8805a080238300844c846e0802c09005d08808e08030fb001e84801808371e70000e48066b67e700012287ba400068f370000140803a63020ba880ee1ff944007408010910348a4803608023f9012518800a080cabb0029ac804821d9a4003c01d9c4007814d1bc0050050e64000a2f371800500818aa300171880640ae780001a08199f3000e74801c080016f080020b043dad002a0801db701734080180801505009030802c1968f8014e1b9d2c001208000470405d880180800a85003f7880a8089f379000048802008245bf00053880100800ce3361ed8801408026dd0181f0800a066abc009608001330b0310802a08006c50031a48012083604d000168814a080015b080033501b2c5004402d6dc00161d4930005018e1100220,
  0x6b1f003c67ad0b4012003b334004208010bb001ce080ea0801ef7002fdc80b017d2ec008803b934006c0800943099294802c080088302bdbc80602a449c006604bbe00036082742700007c803a08001e718090080420801fe1004a1c800609514150000308026030064004808001b105806c801c080038f01751480744552e4009c08783c0024080102b001acc808e08002b304951881ca04cb44007c080118d058614800e0800043080006505d2b1003c01ad680064576210005c619748002208001cf0178bc846808001a31af1fc80c80a14ec00d20800c5f007690803002071000a208018b91aed24801c08003b301154480020809bcb000830802e08221a10000e48024506304013208000b343636881c208007cf23f58c802c5988d40004080204d0089ac800e08043930046b880760f84e4000e0800be964d50080900929f29000020803608038c9013994800608086e90003f88036,
  0xb01ec0002408016f90043a880340c8e50001ac6530c002a08089d10004888078098994f000028802208003370800649006ad5003c0b325c000808012b9002014802a0d1b18002e080112d06327c80800802b690007248106051630005a08000b510bd8c802613c730002a0641cc0096080109333db50801208039cd0008a4800c17cf8c003c080059900a2448052620508007ab811c4050408011f500998c83720800223008368805211d63c004e080098f0c75d88002080116f0ac7a4800a080006739c30080142c86b800a601a10c001a08008dd004dd8801c08029e902aba08006080a60d0082d480fc086806b00003c801408011ef03703c801e0264f800160809a6100042c810a08029030047c8800c080013d18f920802203f72c000e0808329001600802a080c8570009c4800a08000e901e61880960f29f4000c021fb4004208011c50019b080020800b1509b7448084080928300c35c80ca,
  0x80b983007084800a08056e7006768800208045f503901480220623d0001402c0a8007e080006708000832af305006a08002418f2488808a04254c037402549c0030180000d4a7dc480460801e3d001d1080e40791b802d60800f4700a9a4800e080038f00a1008028035cd0003e08005b301cda4801e080004305ccd8805407bdf0000a081037f0027cc800813a8cc01d2260238003808002c51234e88088080134915493880cc08032b706339080ec0802ee7008638800408008db023c7080680804903041e4080720da1d40070080004f08005d105d93d01260802197003db0802c0abf88000c080044f0040c0801e082eb6d00011c807c889fd4007e1d451000060802d6508bbb4862a0808189001290803c046068007e024c9c003810000a72bb43480120805f470063e880900825079000d5880ba080298f002924803408304130001a4808408002bd012f9c803806b36c002a0805c1d01306080365296fc005a,
  0x1f27800b40806d4f0028e0825e33cc8402640800b8d05eb3c80080800c07004d2c800a080051b0e9aa8800e1e275c00340801e0701745482c63f273800360808dc500460480180800cb3001864805a1dc3c80042adfecc004203a1f0001e08234c700016c8060182dc4016008005270075cc80300806a69001a0480121a5c50004a08012af25daf480280800fb50017dc8206c4a860008a1d4c4400100398c40006024360000e081ee7700007c804e1886f8004608ea34000c8a3ad400e623b258002842811800ce025ef401ea0800293366528801e062a84002c03286400040800ae50043d4802401c3ec004a1d938000240803109030d78813c1791c0027e05f8540196080021d1832e8807263d89c00ae0805123003078823a080110b01dd248002c981e0002408000c508000ef092249003c080023b0fda20802a,
  0x8002f50e36ac802a0801f990c90c08014228b08000c08004e1006580801c080307d0455b8802628fd0c001c08025bd010bfc808c02dacc002208e31290000488024080004908000650706e100b60684ac0016080275f0377288026085df9700008c80ca08017d500ee08829034d18800280800e8f0237188086b6dfa4001e09b79c100001080060854c4900002c800624d1d800460495cc002408017a5006cfc8072897a2001f417862802b208011ab000fbc807c08006cd00669c81a002ab44001e0802dc5063e60803608001eb015364801001ab14008a0800713017f40803ca34838001e21557400060802287015600801e0806bff00270c800606c4c800422afd8c000c081342900063c803808019450175f48006080489b000560804e2d86e4008802b77c00d4572bb40012080029366fd888040080022d08c9b880386d6dd8004808067e5014168803604745c003a,
  0x84656d0000548066080056513dd00802a08002950285cc80600802275001a34802a08002e3042b58811610489c000a80d5e8002c775d0000240c21b801da19c7bc00a6083a357000048800c24dce000d21110fc004a45d10800241652600076080062b00717c8036408e880044082060b0008c082a6080170f06532c8318080144d09de04801c0800959028ca480201386d4000a0801d9f003e5880481714f8001a08003b924524c8090080698300115480161ff4b8000608002c508007cd007ced00480800a93022584800608002e7c50e808072082574d0000fc81160805093001a908030890410028e57cb2400ac28a544006c080169309102c808409689c500000c808a19fd8800024858fc00220623a000144fc118004c080007102ffa080120800053080018524cec50002039178007e035df401ba0800e3b036af8808404b90000d2c74f640024,
  0x103ab800120818af7000954809c080145903ce94805c0800df3001acc814208000f104c200819ad50f1400ca046f3800123bc574000271b070000408000670800463036d99005402f820003203f524002e68c160007e12d41c04a00df8140024adb994010008005bf17eb0c8012080b6ed001308806617e56c000c0801d410029c4806008003f1d2ba0c807413880c00240808dd3002224801e1782e800900802fd1000728801c08004e100e2b08030161bb000a808000b30196208056072f44004e101338006008010fd0012c880ea08014b7063e14803c0279ec008802562c021849fc1c0118500b5c00bc080316100776c801e2636d800164aa0e4000815274400fc0936ec700001c815a08000c5043f8081e2080f781000904804e7b80e0004608000ad4853dc80200801af30035448028082279900027c8038080440b00352c8064,
  0x80017f253a648242081a453001f8880ae9e7ed4001e0813bb30030d0800617024c00460932b80042c67a7c00ec15d27c012008375df00019c83723e726800ae0800301039dcc809040cd440028080309500381c806601b8a0000c080011522e888802a081360700027c80320800a85003910801c29f1d80024080890b000510801808001f7013da0806c10948801920800f5900144c81ca01eb900046a4cc34004e2b7f58005608016a90084a4803c8eb274000a9e75d0001408082fd00a65880a008000c1070ba8809c080094f00c030803e085f7770000348064369b94008c1f135c021423ef440146080fa7b0001408180080084100ed4081080806f4d000cb0813808005932df140800c5bc648017a0803d9101e17c8004031f8c0036080064149ca40805008007bb00cbe080461aa36c00200802a250120ac80403d87d4001a084cd9b0000a08004,
  0x47e4f400180805215021b1c801a579e60002808030e50119708072080b6e30009cc806e0800ad906bb90803c093793500003880480800f5913ec3880360d2e8c001094ea7400440c165400580810f33002e2c807206f4e00024082434f0009d8801e08001cd1b15fc804e32a90000026089fc002808005a7007044801201e108001a080089b004924801c0831f4500075c800608006d901323080680845aed0004c080be09ecf400b608001370103588634080026b006e1081380800bf503a680800605643c001808048130215c48008083f64900011c80c4144b940066d5d860002005d460007e095e54000a080031d2e9170800c0f4b780068080017f0209c880cc1dd0700078034960004c080025f8a41b8801e0800bcb04479c801a080f5630003e8801e26186c000c04102400123c08200034080d1e3001218800c226f20004208001cf00d0d48078,
  0x80bbcf000d2880540800aa90701b0805208028d5002ae4800c0273cc002410b384000208001b10257d8802a0801ec10008ec801e080132d1190d8800a25f464003817155c002a32410000180803f37050cb0806c0801aa7004778802813d2c800062942dc005408040eb004464802612699800125c0ccc006a08043eb000930810e0f8c94016405a62c009a70f518060c023880010236e55c00c017ed4c001a6736b800063b471c002e080006505b0e0802c082338300008880040800139080026901c501001a080019916b9ac801808000c708001df057e3d000c08002b300959c803c0802f6f00777480520800a7f2922d880140807861000f4080280827c9d0003908080080246b0009b080164b32c4001a089e82d0000d080461295c40078080cef50003b48092080d8f50010d080cc5bab7800c0dda74805e80806631000278806608018c1015074802807770c0054,
  0x800bcb4c3dd0807802fee00014080004f08004ff0b100900d02d7938013a02bfb4006c0800fd31218bc810c080015b93ec0480e0080127d14641c85320800c07146d3080080ad98000120800565027094809a032d78001e08052bb00507c803008004810e1ec4802a033948007a04460c002808095f900237c805a08018ad002dc0803008003d70dd6a0801a6a4c9c0060b03ee4003a08018850087d88012081b623001194801408008290065a48040082e0cd000234804e0823323000090804408002e326009880fc135710017e080016f00e16c802c08000ad1448b480161b05d000143e1fe8006408001cf01f0e08030080ce7d000240802a395c4c002608002f50663e08042d0a3e4004017d024004a14d9b8001c080007f12e49082a60801ec505430c804a0801867000a90844412a438005e325f2c000e1cb9500070493170003808003f10080c0802a080d9a9000a34802a,
  0x475e0c00061db770003e0260fc00a20597d001960804d2700108c800221bba000180811e91001b5080a608208e70001a4808c1d4c6401e0039bfc029e080402b004650800c0800a312b1598811412c33000421481dc000e294c500126080360500230c802e1872d8001e08009f50048fc8006080014b4920c080380800097559d30801c0802abb0032588068113308000a080013908004ff0121a50006080fff10002b88074071bc00046617ff40032025b10038e96c27c0008087667b00012480301ddb5c0076080021d080044f01db990090081764b0020e88026083fbc3000064802a121238001c0fc120000c080ea2f002bf88006a767e4000c0800fb506e6048002030c20003c0314080024080041901f52080b87ad030000673188c003c0803d1b001584800e02ad10000a0d341c009caa54dc00721f2c6000a8,
  0x80184d000c3881f0086530300007880180800ffb00211880440803e57053b40803402f0b8000601c23c00840804db1000c3c81d406b88c0002267ce8005a08002cf080059f00d4fd01421c596001be5503ac00160800107011fb880800800449011878805e1da69c004e080c0bb001b6080120803e2f006dec804a0516e800180c5228002e080030500c57c800808070790024d480de479db0001c080009d061c0880141286b000ba081de190001fc8016d3ec30003c5947c803ea021a14002008249d10000a484ec0801f0d000f948040086184005a0dd5380002459a0c000caf2c94002a0808da700cb08804208403ab0000648012087620000a080b963001704800c08002c52ea52c801e621858000c47e0e000ba073314000e051910003c080162512600880280800709002838803c080092500a65080140800139080016100cce90024097b7f30000208022,
  0xcff828006e1813ac00180950d4004e0800aed00c02080422c472401f80804ac5000724804e08008db0023f0804083ed1000860800fa7001f6c802a0800e954ec37080820802c2f0047048048020004000898308c00280803991005e748030cc215400180a364400a23a44480006d9eaa4004a08008c300d0d880100800283047ce880b60800eb11cc59481562743f0008815f54000660801105003d8c80d80804b0d001494812644d0d800da080035531964c83a0080017f00a1c480d40811da10008fc80160806ca10017d0803c025db8001235163c00682fa5cc003a080ec4d002a90803808ae8db000020802e0800e1735ea4c802606d8c8002801f99800560bea9f700000480de02e18000820800e1d1d2a7c80440892f710000748024082a2a500025c80460a026000448b1eb8003a08048070006cc800c0800125012dd48014080175d0016fc8246,
  0x80a74d00018c8006083329f000138803808000a306da38801e15df4c004003c45c00260801b4103032080120f4484006408185e90008ac809e0800f4d0011d88354056f90003008077350191f080040833c1d0000a880120800b570017ac80aa080005308f4d0808a18b83c000c07392400460809509004d58803606125400c608001010315c0807a080a1a50014cc8180035ecc001607f62000480bfdf0001e08000e900f8c4800c0413c40006080008908000b50278d1004e1d2fbc00a46af8a40268080275f002c3481aa034338001e0801843007eb4801845f60c002a26d2e8001e028c44000ea2985000280803fe900054080120805209001674804e08000f1022380808c0805c51001ce881de0803161003c0c8020080026b02fa9480a01a7e1c003c0800119013614800209cc879000010808208015410012cc802021cd4c004e08005270032b0831803e3e0004c,
  0x27d08400280803fbf02438480a40801bd10e842480160800ad9200490804a08204cb000c64806008159e3000b5485aa08000590e9a48800e08001674b5824800a080020b061578800808007db002338810c0800049162330802608055970018ac80a219b22000220800a931128fc801e0808ba90002a0800e095ab3d00001c800a737b500084080023bbd6258803c08739250000f080909dd670003cb659080014047fb0002e098db400c0037d040030331404002c81f5cc005a08005e7028808802e18e3040008b9711c00c40800815013c5c80305eafac0012023af0000e063fd4002e08000c5080021d180d09000808459b900006882d61e70cc002408024d900f15480ea080033b8799e080100486c0000c08008db00e3b88006080016103324c805a0806ee9001488802c080041903b87081de08003470800757005eed028408000ad08000d39c91fd020e9bc6700018080c30700060080120800c310f1bcc809c,
  0x3b9f5c001e0825ec5001040800cd9ab88000a08001cd2b8c3c80060391c8002c02a830007e080115f17605480ba08019510013c081300fb6a000a408029a100798880100800c0b002b68801a147e24002408021e900da84800a080029506a518803c081288900195080ae082b0010003b4802cb0431c001608016bd001b3080a208198670000cc801a0895c4b0000f8801e5132740034080124700f4ec80020801c810007f08094156eb807d008125b9001838801e1c8374001e080041b0073f0805e08033cb004e248024675c3c00020801607006958800c08aee650000b080300245b0000a05b0ec00a839321c000e1d8430002e0a8b4c00120281d0003e08c5a6b00001480220803455005a30801403c99800100807091003d68800e18081400060800167080038b03d901001e01d4ac00220d6080004e080811d0127a4807e08001190580f8800c082ed9f0002d0800e,
  0x8db3bf0000188182095319900001481361929180026cc7d8c00040d9a6400140800d2103446c800608001cd31cd008046080029302fff4802a028e6000541c4178001a08cafe500001480820800a6f0120c0804a08812c9000034806c02fa7400340801a870052a48008100db400d80800277080028104d5dd00c408014e302d60c82183091340220080334700a5cc810408050d50002cc80ea0b6049f000008802e08000e302886c801404f1d4023e1414f80014080107b00871080460824d7500033c80980802ddf01241c803a080042719f98080cc0801b6b007ae8800808b9f0b000028801c080010d0377a0804a02da2400100800a850a97ac800eac28900006080a295000394800a080024100a6b0808c08004fd0030c8801e3579f4002e0842b8100030080620df234009402259c00020802159004d50801c0802f750117d8804a0800a3d0017748004081673f000174814608017cb001030864624b3640014,
  0x230ce8001e052a7c0132080031d0a3728806e09edf4004e1dc92000de0cbb2400460817929000ca880ae081d84b000084800602a5d0003c16dc58008608001b70093c4810e0801ba7003010805e08007458ac51c800e038ea8002e0800577006ce48048081be17000c6c80180970e3700000c804a0bfa880016080164f00189c80440800fd30050e480100b1d2c00a463c64c007010dde40026080085d0ba80080fc080b6a5003db883482ad8e8046e080109d013474804e025a00000a029574002401ab74000e08006530cc518803408003dfc304e0804403da08001201ebcc00360800295026678800a09d2ec100000c80720800b93006930800208004d50aacbc80520818e8f0004688084082f635000120805a080020b7160948006092220000208001cd011fcc80c006b00c00287de6ec012605c2800180b09b800422623dc40022,
  0xe11ac001608001cd08002bd0417a9000244bb44002e01cb78006e031acc01cc0d63ec003c5d0bf4013aa0a90800580309a800020e212c0058080013d19f26c800e0a6be95000008802e08172c00320801d7b00d8b8817208001e708003a100d1c500300458640032a89790002a0800301008b2480780807c49003f5c800c41105c02f866645c00f208148af00170080420801c3307a8dc80180278b4002e081869700087080440b5672f000008821c0800a1f00289080462ada1c00ba08000e92923b0804e0814e490002dc808008018a700d444801208063c1019c708088080161b315ae0801a0804819000334806408004b103348c805a080e593000e10800e0800137298154800639f238001c08000610ed930801808001e704f86080241cfc380036080109303846c80480801b911a09348006080a993005eb0801408007ed005ed8808e032784000c1559ac001a08657e50001408004,
  0x80033b04962480120808f9f0038f8807e0804e1d00b6a48022080281b0065e88018098e38004e08091ed0049d48002275a6800460800233035a3c806608003cb055dd080140abd6c9000008807203568c00060800c6104e03880040801b05005670802408130d9001278801e0804d8101254c80360807d330004e0807a08025cd10ff7c80340804eaf0109a4805011477c035a0800f7f1ac6b0806404fd5800360801d39001d7c80da08005f300c45881f0036e28000e2ac82c002a10dff800240800869001f908052080254301c4ac80440803455001784805808002ab0300b480501137ec00280800985001cbc805a0817c5900147080980801e4f146a408064080035500598880aa3f1114015408ed97900003c802c080141b005f74802801ae440086080692f0027c882aa08234170001a4815608028d502b7e880b40ba06000f6035c1c005608016d92d03f8804c0f6630004401b98800c0082f6230007a88012,
  0x806b87002c7c8422080034701adb08184239838000cb33490003007a910000e08003df06a774804208000c71b32508066101d8c0172b313c0022408005c9005b48803403f9300030042d5000147122880004080002524de008002156f64000635fb10001c08068d100d668803c021cc0000c071ef80020080c55f0007d88094080006d1e29408002daa3940084214a0c01200814db300118c800c0800cf700217c822208020890076e8817a0b32e4004208032c9002ba080040800cb3471048805a6d8a5c000c08045ef00468c800c4abb9c005a080468b000900801a080a231009f34806408000e30800101028e550006080d69d00481880121f3b6c0012080009508000df048b710072036f8400a808005950374ac802608007cd012c508328081b9fd000120810a09e8fc000408b7dc00240802e1f042dbc800663399000aa8ad57c0048029e840468,
  0x802051005c5880a80815a9100028880d2103e9c0174080036d17dc84802cd0d08c014e2518c800c804d5e8002850b2d8001a0803e2f001384801e083744d0006e8807208c1dc0022080020b080040700beb10012080bfd50007bc802a08004eb244f6880321323bc006a32e6e0005634c42400300f92240096614a28004601da84007a07b9c8016c0802141089af0803e295054002808001df00fbf4800e086888005e080698300066c8470080094d032c8c8028080253d0006848036080010d037650800e080e2c10005748118080006d06fdbc8228058a64004208005cb3c5550800e084fe2900004480a6082a16f00007880140393a0006cc422f800040803ebd05e440801216b714001408007130232e4804808015bb02bcfc806cb5c1ec0016080004708001a30e1c6100306fea0000aa4acf540028080049304bd5c803e6de8600010080685d001ec08036,
  0x2da54c000c04ce64007c35b1ac0038080019109e76480a0080018d5b2da4801e0862e0001e08008690085d4800c080422300c6b4808a08001b108003d70091c9000208046d302af64804cb3691c002005c40400286f1314011aadb96800e60800a21001d8c804e08103450059b08036ae0a94005a0e7530006a08006550744b48296db53f003003e55d0007c05170800a842c498000608049c003e44b240009408003733cc7c8802408df57d000030800ea6799c008e080017b080022d0158890096391b240008038a1c002808425fb00057c801e080ae6b0072f0806e20432c002408000ef1abb948004053bbc0018082ca370003b4800608001afa1b15880180800259030378804808222250001f880e6083343f000184802e080007181c180c07808000290ab63080ae096968100000c80aa9f4a60002e0800d4f00585c80b608a03f900006881b44e2790000c,
  0x823c5700086480a204ca1000688c12e000520802b55015cfc801808003d15ee8c4808a1bd30800242847f0000c080c2930008e88234082a40300093080f008005290800821004411001a08031ed046604802808000bf08002b301802500540801d4b005de4801208005bf0ce580829003d6a003700800859001c80801a817d3c00100864baf00021c804a0800d5513a818803c162be000062b3bbc001e080009703cc58800c6eda400102082f3bd0001548186080538f0037f0805408009fd030b18800401b0000024080019900b32880060800b0303ad048018080009d05bca480b40800fa1009d2c807e026598015e08074fb00b3ec80ae051500005e080127102766c801e08068ff0014e8804808000710f7b48802633896c005e0800e7531edb0805a56f04c001eaaf58002b4046408004608b6740128a6276401983bd7340112168eb801220807e55000e2c80060b6996d000008801e,
  0x8002abb796e08066080153d000e74801e0802f5102b138807808005cf051b088034021d80002008655ed0001c080a808003cb00865080a65d4fec002c080015d16fcb480300800e5d00139c800c390a9c001c44523c001e03a7a0000e0800d0100130c801cbf723400440810a750001548096977228005e04200c051234b93801aa0804847000704819e08037f107c418806c145eb00034248e0800240d19a00020080013d00cb20806655a1ec000c2d3a4c0022085ac8b0000d8801808150f7000c78800208012790023d4801c69ddac00240800df3008b148038082833700034c802e08003ad029a18806c0800d81006de08018080619d003e70800c08005e70103c8804208344ad000834800c5f92ec00068667f0000c029ec8000c0818d09000a80809c024138000c080052f4b4a108018273900005469bf28004a08021d7000bec8010024d5c0018,
  0x2aef9800ee08009a3003e1c8090080808f0001bc803001e90c003c01c59c00200f01e400420809ce300019082f2080959b0086dc818606ab6003b603bf3c010209d4e7d000010801c08000971ecbe880022b3b6400308e3744003c08001f306ca8480302dae940036080017b58267080280800fe90b82c08020080160f116e00802e08002239a7f0480120800617292380800203302c00520818d750000a8801e080546100b4fc80123bfda80140086226700020880a2037594002e0802807000fd880541a2bf0002011527000be206de400420800119a4b230802a393c5400500a2cac00240801da5035ce4819c0803df3000474844008003d70086b4820e03d9e000620800f25001844802a0815fd7000128805e080d44b0002dc80660808777000b40801208001850482ac804808007c303c12c80360800e3b003720801a080024150a67c80280d2a8c002a08003e50105488074,
  0x8000e5327d40807e083d9a30004e480d8080cfc5001ffc820e0f19c8017c08009071081008274080006d080008308e399002a7b3fcc003e0746d800c60804337014744805808008273340d4801a0813f2b00018880360a7bb4001608002ab00b04080120633b4005c0818d6d0006f4800c07a204001608028df005e208024081b2d5001e78803e080129700dedc804e0341c0009a081467b00105c801a1f02e800580802e03000948801a08f1140088030e94013a0801231003190829a08006fd00445c81382cc34402c4080657d020a9480160802bf909e568804e065694000c0641c400140b7ffc700000480341c4d54001e080033d015768800e0804aef0004348078048004008208000a308000a75849e9001e080100301d454803608057070002a0801ec6a974003c08562310001148020080062308786c802e08000950c2d30804802f280003808082c7011ff0802808000b32e14c08002060554002a,
  0x827cbb0000b8801e08024fb05a4f4801e0be670007c080007f01f21880de08005bf177d2c806e080062f006080805402d3380316080013901b96c82ea69e24801480a1d18008a08201970010a4802003afcc0084b0a1dc006c9d611400c667a8b80102080833f000a24805e080015b048ca880140b1f20009408874e1000078807a5ebf34000a0800e6b39ba308006080038b0bb3bc801808002230800593009dd5000c0800833030e04800e08016af006800802a1541cc00be08000fb06531080f2082a80b000554822c08c779900006c80ba039d80029a3945cc019e080045dc5c9d0802c0800b23007a48808e08820c001e055aa00026ddd8a4001e080046934f0b8802a0822bc001c055ee402161c1460002608011e728486c801e0955880004b7171000241515a800444560400048080327b001c70805e17b494008c080191b00920c804e,
  0x80006508001cf096ab100c008004cd2656b0805008184c9000370800408051a102daf8802608081530008b4802e02acc0006e08018c70a3b3480064321d800a808000ad0f3e18800c07b230004201e2e4002208008050f95e8800802fc18007e08124bd0030748048107ffc0070a0e474001e275e50008c030aa8000a080003d21192c809e0800f6b003cc88048050318001c3e9040006208071c9014ddc80160800071095b50805439e2c800440ea6e0001e080100300124480100805507021f24802c08000d307a084803a18000055156e8804e2295cc020c0801df5000ca481cc080039700749482a008001334049648186080010719c3e0829aae94bc0008080388f00be2480242652ac001e08004eb10b458801e08c72c100002c8012042958002e080fa5b00480c80065778f000240800161065ce880020706dc00120801f7b020120800c0825c63000f88802e0800c110072548032,
  0xd089c0020a81324006074a6440036070a780046080ff2f001bb4813401eee4020808d5c6d00006c8198dbf09c003e45ab68004c03909000545349d8000806a1f8001c08098c300090080422d2a840050065444007208332330008f8800408005db1d3d9080440801e07011af8807821d888021c1b7c400342081619b000ff4806a0bcc2800689881f8002206acbc0014082982d00014c805a14b1d8000c08006f1244820800423e1e800b42008b000264c5b8c005806d77c009e0801c3d01892881182490a8005a0fc99c003e1917e8002808008ef0066a880620802969001ba4800a08001c100aef0800608071db001e0c800608001d32b027880fc720a200104035f38053a01c82c0046080094303e5f881f8093d96b000018803608627650000e4800e08bb6bd0000208046081a5c3000f9c8042,
  0x23ea00042283ebc000a0801ae3003048803608003a101070480060800ab503f570806e0800529909b9c80220801639001ad0801a6d066400160424b0000c34e168003807226800040806cf5000a8080741b3668000a080006b080009525ba5d000c0403d400480801c13000ad4809c0803c170013ec8044683474007e026720022008039b3003ea0800e1c3eec00281f65840048059db4028802e1ac04ce080013d0148c8806ed30024001c08000c53a2dd4802c3fad24000408021f1006d5c8018080204d0015fc801a08008dd0099a080061d5a54000a080010f014ac0809008026d501b5a0801408017630019888018056b7800160810a7b003eac800e080118303218080c0acdf00005e0802345002874800e08002872abff880540807879000b80803409f06d3000018806c25a34004200800a4903f600801a0800fa35c65b480361f89a000060ef3d40058,
  0x800e8700d0bc80b007af8c00281d1c9c00140807b8b013d5480400804e0500e094800c02ba4c00500806fd700dfcc80604d2984000c5361d4007001df34010401a83c006c08009eb4f850c803c0808c270004cc821c1d1a0c009c1cac6c00160805f47011d78803608001a309ffcc809208009c701641883e20807b71000cb4806044d054002a2ab1f00062d8b42c00783f6a4c00340800097021834809e260138001c0801fe715d7a0807e02960400380803bd7005a64804008015910013d48006081e7630008e880540801d09041880806c080534b000a6880bc08002b308004b10064f1404e0816e07000b9c802e081999300010880800802185005a988006080786d000394801008008f505a93c80e401caf4014608001f701e8788060642d18001e076fe40058085c05f000174817c08004e1015ecc857401fca400240803599001224809e08003015897c88066819064001e,
  0x80071f17979c80a408076690026e4801c286bb4003830572c004008244630001448074080009d94bd0c800c08437ed00026c8004a98654000892eccc0046639198004e14553c003e0803c8900ed5083be3f3fcc000e20a7a8001251544400160810957000b2880c80766a8002808006c50157f8804e0432b40026080035549c5a082dc0c7d9801740809a570007408010080091d011b20805a08000e508001390891fd00440303ac000412a88400120804b2501dad88050081c0d5000118807007cba8002a0ea42c008c039e84001e08006410048b080360807cf70017bc8004080818900597c808408010c1002ab4825e0805cbf02d528836601bb34006e0800fa1005e108028080013d0c53a0806e2c68ac0030080827b00728c801008004490093b4801e080043f0248e880d2080020b0630b4800855cf34001057981c00320f6d90005a0dfbd40004,
  0x802cef003ef4818e35b7c0031c08047870006a880de080218507abd4803608008290b7ba080800800b5d6abd6080e43285e8000a08000e36c672c802c08004eb05ba3c803a080164f003e2880d4031f700022196314001a0800f0b0279c880240877d6b000050805206bd2400500800737009e148012197cd802320827c4900090c80260801b2f00129880ac080025fda772081ce163b9c0114100dc401020800107080028d0b635901f81e271801e655a7fc001a05abd8003c0805d3d002db080300311b000060fe284000c02c434001276a398000631051c002e108f60000e361b5c0030044f14003408045ad044a24801e08004cd154200802608e6c3b00001c80e208002f510f890827808005951abd008054284788006a08000970bef1480320811d0d0003208190080000d080006124ea01020c08000d3075bf880220959827000024800e0e17e80012080413b0008848154,
  0x804a39034378801c08024d90db8708054080006d080007f06796900b0082cab900006880ac080017500f690803603a194006c081e26b000084804208087cb00031880680809203000308808a08005d500c83c805816842c004a0804ab10084e0801c08000df083658800c7a81700012080fed7000294801204bb880020080089b002f0880b8bddc68007408001c90086b0807862c7800048080184309f190804ec5ab8400a006fc0c011c43267c01260808423000490839a0801307000dd481d002ac640036229c700010081b13d0001b08006081091b00012c803c080ce930014dc806c08012d1009294803802b5140040080acbd0017dc8060042f3c00080293d4001008205570000fc801e0cb1a80038082298b000148802408005110041008102475c6c00ba0841b550002788004080018d08001af0196810002027c7c00460800295143bb080440444c800cc2053d001900808d0b0001b0802a,
  0x8338810003d0802408169d3000bf8807c080058103b67081380800515009d80804a080b8f700193480dc08178bb002afc82425a1690000607ef6400400b66dc010208015d71a50e0800886d1300018080015d0c7c60805a4f17dc01183abd74007408023270c0a0c80880806db700072c8248080281b00500c816c0b531400f208031ed009328804008035ef009258801e051ef4001e153e40002c312cf80016081392d000444804408035510028348012080d3b100037080041a5cf80042030f0c00620800257030ec080b808008db0790b0815c06f6a800da0c7453500000480ae05ac9801e00802d070006f88114081820002e080af57000714800608064390017e8802a08003356deb1c802426439c00060505b0006e43654c005e4bc978009608005cf015e34800e08043bd0047f080de25e4cc0460080ffd9000c248044053a64008208092c30031f88080,
  0x8000fb08007570166c900140800335aef230800408143210003188024076c200018080032932517080600801ef70007b08002080fe4d00247c80040804283057e6481dc08015c501cbc481de278130003608000d30f1c2c80780801acf0617048006080279b001cf880065de07c00a40264c4003c0ac92400b80803c8502175c808c0f589c002a04a2a0000a080020b162b94803602ef20005a2da8b4002a0803577020f5883f00800b6f0094c8801a080e04500469c804008001c900bcdc8006080060d00a068801a0804b590024a4802a0805aa9022f90801008063f50020108038d8632000541757a800780802a25027ce88004080023908002ab013081028209643a700000c8140396604031028a904001469ad2c000c2d3e44003008008db00679c80060802ed3009c708058086adb1000180801a06a39400640800347059a6c80360800d2b446aa8802a0806db1005cdc8036080555100d0c8800208037610075948012,
  0x3837a8000c08051f700e5e0801e22376400420800509095e2080480806dcf00a890802417899800140800d790063e0801e08001f703ad1480360e05480070080b9ad001cc88024080d5b90004b0808c08003a903455880a80800a4900216883b20212c400b0088363300008c81ea115ad002dc08003df106c6880080af0280016059ea4003801bed40004080223902502c80480806a070010748008080179500589480242d62cc00220819b7900013880840800dfd0128d0803208000fb260dac803c080abf50007b4803c08005d5271d2c805808001070134f4801a0800a61016d38800a4bd29c00d804f7ac000808010c10d954c818608234cd00006882680fe1d8005c04975000340801fa5177408802a8de3c40050080006d17327c801e05cfd800100802221035ef8807a02eb6404bc080094f676b1c804c4bfa8c00080800e3b0038b480a6080134300c8e8808a0800b65056e448006,
  0x6aea0000a08006b900cabc8066080668b00054081b00949e0001e080010709b784800e21ed08000c1b193000640800db713e1388048081348d0000d8801a080d7b1001b7480220800679012d2080a80a005000500800ec365a3b08046080132707641c80d208000716d920082be3dd36401220800377005cc08084080060717894880240800427554dd080360862d6500022480cc080077300335c802a5233e8005e0800577003864801e08001013ea1e0808a02f5ec00085b0504006408018fd000fb480f091b05401864dacd8002c07d270000605a76c00d60bd318001e0804f75000a5c80ec082a7a9000adc800408004930388a4801e08174d1000ae0803241ab840046ac239000060837fe700012c800c1549d4001406dcdc0124a623b401be08aaaad0000a08342080718700b77c8024a74f2c007002847c000608089f500fc1880140802c5901b2808004,
  0xe6d9000f208052190005e480c60ef9e0011e41529c005c1135dc00361144c000460812c1d0000cc80b401be94001808017ff00ae8480066369f000740800bfb04fee8809a0834b370004bc80600dac640030081d8730000e4806802ecdc00280803be10019ec8014080074509f0bc800a18e448002a085a1c001a072fb000fc08001154eb158804803726800100801241012138801e080174102180480e00800641004234847208000a78f8878803208002e700c5ec817a080006b0cf85081b0057590004e3aabc4010c080af8b0013448002b33788005e3c40a40006080039700fc30806c628cc8001e080015b05ac9c800e08000c11cf880802e0800e170066248006080838f012828804e7592dc0044ba9c1c002a080bc41002ce08096be08a4006a28416000f2080035f0b0a0480d618eeb0001208000e50b646c802408049690201248002,
  0x80a3210064a48146080637f001790805e08012973134c4801e026658000c086aa69000060803244b504001c2e610401d6028ec800a60800dfd00b0c480722f1ac8002a0809e81008d3c801e0976980032085504f000134800a0f3420000808008ad289870800a039714006208042d3000578819c080050b3b220081040801ecb01bbd8822edb43f40012080962f00b6c880520800641098e2c80c250477002ca08036f700f91c8004267e640062b8f6f000d68b5e640030235ee400060802ccb021b28800ea1b70c000a08007d30063188014070780004e08035090824248012491b400072117a5400064144f000a209cb205000014805e0816a95000b108042080095901f374804a0aaa08006401a0d0004e08017bf028b6c802abe1a0000b0080046308002080280870f00054d7d0a80026081381d001a5c84da0804c1b005948810c,
  0x80001f08001610f2211024c2eb89803900807a4b000b18800a08dda9700003c806608006f713f818801a0800c89191cbc80040d889400240845749000144803606b8680066080201104cadc802607a770001c0bc68800ae35be540018024e0400140803c11025934806a0800de52f45d0801e080003b1d18c4805636d9180018030c5800240801e1317b150804008001b7009ed08014082317f0000b8836c08173570002308126080008b02c69c801016bda4000808df4c0004080159100414c8026080a5e9004d80804e08014cb02d0948022a74420003c080d4a50005e880260800e1702033c802213f96800c2080398b017fcc808e0824f3d00007880660800d550012e4803c0917ac004e0801da7015e2882661b93ac00464ac940000e0800851001c4c8286036c4800060d06ec0018cf87cc003801d59c003c02402c00401032240086cfca5800d6,
  0x2763000240d95d80036080023b080033501a4cd003e0be9c0001008005ab00f1e08020244360002a199f6c0082021528001808025f70089e8802c0805abb002780801008000590439208018065550008c0810be50038d8809419e6f0005a0800b3f00738c808a22fbd8002a08000ef3656dc80020307d0001205b66c00820800c410018d880142e4c800040080039701aa0080ba0800067080048b03951d013e2273d0021c08000d30364f884b0536ef8001a0db50c003008027a7012244807079af4c00a40800a810091cc80046dce54003208013810b05f0803c4a07f800521dfbd4001e081876f0007988018457b4800380803bb901265880d6085707300011480200230b400182d880c00b40a1efc00d008011a7000fe48044080004308000a3037a3d004e21707000180801eef002060802e08004cf0460a4801437707400104ef0cc0056,
  0x507b38002208028bb0342cc800e08013f30726f880fa05088c00480c0d740042738a20004e227f64000e0822967000ef8800a080092500f35480420800119069c908054157218007808016eb077a18805a080121d096f24847a080011517bef08368b95b4000b405aa78003608021b5000b8c800a08d7923000048801447f9b00082080316708610c80328ed4e8012a0875259000054801e08129dd000138802408000ef74ba10802cd522d8003a0812157002274802c0801223005b34801208007cf02df08805210fc8c0006182ec80018080004703c6788086c29ca4000c04946c004808062ff00c64c80306abd3c0084081b2e90001ac856435d7cc029a080a7ed0005b0801e706b7c0046080386f003a38801e0808f8300696c802a1778e8000e06889c008808052ab007e548002080634f001738806607ce14004026ab34000602d5100030,
  0x8741e300005c80a0080043f008f4c80840801c810008ac807a12f0b00028276060011001d140003a080bf6b0005f4815626b320006e14857c01907a3ff403aa0800935005ab0804608010f12c2bcc803e1117b8007e08008db12037c8036081b6230000e0804283f324000a14eb7800442b6540000a0800295332f04802a7892b8006c0247800014081012f0005d880c408cad1500003080f8577c6000461af1cc0038080af7500b80c80160800cb30026e8805a080d48300029480726c1b60004418e2e802220b9342700000485fe0853c290000488044080766f007490800a0842c4000c08192470002ac802a080015d00d7108008080474b002a4080a8046cd0004608004ff00b1e4805a080738d0002d080081cd62000540800cbb002038802ab5c4840006080305500e9988036084f4e7000164801e1ebad0002e082b441000924802c5815e4005a,
  0x535b60000c080d77b0013088038080480b0025d88022962afc00301c6e0c000e037b9800302c8a18009c038480007e9ba8a400220819bb50002408006080008b08000b506b22d005668d3c8002808038dd02d8e880720667bc023008075fb00073c80ee4d317800de081ef250001bc804e900cc0005c08000b308001e708aa89007e7410bc00528431080038dc9c58000cb23d60000a2c496c007808003370240cc808a080028d1c53788038089df9d0000e880106ab198005004d008001e04f1b400a0080058f08316c814a0a4bc80512080071f005bfc802a080738100023080b404b3980054080033b004f008054097fe80028025398007e0932dc001208018ad01a4a880920800bdd03526c802208000e9505f80804408003050da9f880220800c1100450c801e08043b5000b58800808497c50002c880124714cc004608000a72650988026,
  0x733014003e080240b011548802808000e5055d88805408304c70001508036031644003245faa0004670166400c008619ab00015c806c18fe6400064cffb00014081bc430001588064085654b0000c0808c69107801c8080ac801d447efd0029a0831cab0000bc81b00811a950000dc80520801bd9004368800c08016b501f020801202efec0002080139f001d0880220805171037b6c80060f3b28008c1d903000400800ffd003e1080360349bc005c11727400b43d29ec00820800f4f003180801a08007ed01db648028080005308003f50c46bd002a063a6800420800a1f32e14c805649229800180f47f8008e5da2b401160802d4305d80080a00800095080010d038ac1002c0632d800240512e00016080002b1f917c804e0800419aecbb880360a9e6c00080ca36400f4359304017c089acdf0000c485a40803b5302d90c800204f9700028,
  0x4be08003a2396dc02a808037ab005294806c0800a6700301482bc0801faf000dec81dc29b484001e1282400012026a1c004e483c80000a0701ac000c0a2fb400085eb8d400300803dbb000ac48022084abab000060804e08189550007bc801816c9bc005408002a108003cb01b415003e107a70005e0810e2b000ffc804209f33000020800ae50038fc837807b32c00ac0803b8900075c80663345a8002c0805e9f00040080c422e918001207485c01160800a6100705881f80800347005288800a0800d4f00231c8012080017507a40080260eca0400302eca9c0082226470007e5208e400121fb870003808005d5007c40803408001150156a8803008007db0037f880601caad80134081447700031081320800eef01ea248282080c203000cf8806608000ad10f87c800a08000c1080025706efb900121f449c005a0800e4b003ed080543bad380012,
  0x1df6fc000a08002c525c9508002080cff10023fc80d0080350900c6cc81ce1ad5700152080033d02030c801c0800061080008902a8dd00020821505000d10803407351800920800305009efc8072084e43300004080063b93a4003abe5540000208005d503ada4807c08003472fbbb4805408000f1080022301356d001a5d2608001e0801c4b00755c800608005770636a0805408030b907e1e880b2468c2400a208050d501137082a80800fa30094008088310a10005002bbb0001e8b4ee4000c3fedf4003c080481d00067480760800359423948800c0802d3b00318080da08160b1003124805408369bf0002a480a8083426b00031c802a088fc95000080802e08073e70023dc802a0ebe900080080243d03f6b0802808000e501f680820611e2f400a216d87000340802627002bc8802430af8000200814c5f000140800a080b0fb001be48036080006702a240803008001671ccfe0800c01e018001208002b30800905005a25006e,
  0x80846500de548008080128f06fe6c803a25dcd001e8039220026804fc5002408d45f00018d9d6a0001401cc4800244ca090001808b560100004080305e13e0013c83dd9802960806265006004809008004d52115ac801e0800097092a20804e0800c4100babc800a677f10002408800db0000a8802008030fb015a1880180511d800223509f40138087843900003c80540800a8b16b18c804208003470d3ba8800e0fee240004024534001eba89880036a7e68c0074199e0400361b52b800e45692d0005e08052bb01f08c82e808121af00024c80f04d5cbc001a0800c61001d508010080028d03327080020800ac1335e9c804808001d3034064803c02210c011e080006504b618c4aa02241c000808025430151dc804208015f7022f4080060800469019aa4801c0801b6b032c4c8008096196f0000148012080024b00ec08802a52a4f40048,
  0x8071d10017888452080206900320c819008000fb014ebc8012080013d6899a0802606f554001c0801c450019bc80147c19bc000c08006790479b4808262fe080008080b747000178800c080004f080026b1315f100907d32d0008808000b53f4bc0800215e0e4001608017950d8f3080d8080b1b90010e0820c0802d61011978804c080009d08002410a857100ae11f0ac00ceb8c018008e078cfc00f001f6ec025408007db031b9481ea08006b908d9c0800208001610927348054027f3400120a08b0003a08192890000b48032080082700f028800c0dce80004e42262400b80905e7b000024800601b0a800720bc67c00740f85ac00365314f000120807c9300268c8058080c9df002db480bc06d6cc00de0cbea8008a080014b058abc80642eb72c006608001330ecb80801808000b508002b30e4211006008002f5171e7080320800d850583f48058055c140020080337f00071c8004,
  0x1002e8002a080804100289c803a8a6060007a08001af00bf5c8076080023b1e1a4080080800949002f50807008008ad03e490808473ba98018278f0c4000a08005db93de90807a0801c2b175cb48028080224f02ac24800e08058ff00b0508060c6bbf0021c3aeaa804cc3e19c0003608009e3004a7c8050085ea400060453c8006a0a6d7c00cc51d20c002a0253c800268499f400060806745017150801282ee4400ca099916b000018801e0806fcb00033c80600800c910056048012b0743800c20801db300563c800a04e960002a080d6610006e4806c080033d0344dc803c140ed4009e080de4f0001408064027df800b40800fd11b34b0800e080d4b10002b4803a10cb00001a0806c5b014224805e08009ad72e6708026c33fac00e81219a4010a1ddbe0016c08e1919000018800202dae400187ab27c0010b03a840036,
  0x8754c00262a58000066407b34008a0801f67036920803c06e0780048080005306d34881b40d8d5001921133ac01445ee12c02ca241fb0004201c71c004438a77c001e08300050003b880a608033f1007f8c800218000074158e8800c0f1340001008012bf0022208068080091d00a010802409fdd8007202a3ac00240801a2f063bbc8034080038f548a6c807802a59400020821b5d00100080240821e45000158800610fba4000a080eec1000978800e08009c71837ac807870a9ec005409345c700002c8016080002f6805f880180808b090003a8803c080067f043830825a01e62c0274198a740348080068501a04c82585c3904001808b86c90000248012070da0003e0c7954002a0806a370006d0806008038d5016490806601bac4000a08026c303e6d08014081aa55001f58800604804c0024080160701fc04800408038210021548002,
  0x994690000612451400ea08007eb04ccf080040800137080045d00bfe9001e0cad1c003008008c30882fc80780818a9d00012c8036080014b10ac10806c08017b305a5b880262cff24004007e714027608006d9043860803208082150112b4806a080008b095da880de2616240236080050b04dc80800a52853400185cbb3c0026083c3b5000050800c0800bdd001a38801e3f838c0286bb52d0017c080006d0216f8800c3356800072aaf67400242c9df4001215e150000c034418004801c73800a0080142f018888804204206c002a08012b3336b70822e08008590023c480840bfd2400ae4ded70032a080dc85000114806208264970001d88024247630002808000650a5c008036080900d00bea4805608000ef08001cf0182990016159d5c000e200360000608743b9000104807c2346fc005008111e500014c801e2ff9c0003008006831694e0800a,
  0x80066548fd0081020800dd33ccca48052080032b1cccf880a408054eb003d70801e08378670004048166080033b1140488092026f4400a60800be100ec8880ba080d67b001f2c82a008008692491bc809c08324df0008c48018bb8ad4001e08004cf00e1c080569b50e4001e0803d03002f48809c02e420001c0812ddf003eb881dc080009701add080240861273000188800a1bf5ac0072190c5000b00802011007c708018080064908007cf003da100720806887000304802408042730026a4800c0804d6500940c803a08042f10286c8800c100004321075080785654a002e40802ae3012ae8849604484400300805cbf000804800caa44ec002c0faf940006080046901d93080b80800dd509186080663d6b0c00020800c6d130810803c1392b80070080337f07d7d880086f3ec8000a0a7c64001a93ea20003608717ad00014c80460803f3d008178807808001333607988030088f80d00007880206c76280204,
  0x804bb50005ac809c0801039025344800cd08d7400444f792c0046080003b0510c0809c180000d8419c8801e0800d69122b44808008127790002fc80c4183dbc02fa035f700138080089f2a28e0807e81b52c000ea42d98001208001bb080025100a99d000c5e82fc00ca082ae0f0000d88032080f48b0000ec80a008001a534a5d4808c03fb54003c12392c001c0c26f400ba208ab80006080195b1456ec800808a3c400060800fad040f30803c02f04800640803d97006ab081c2080803f010854803884ae3401ae080011908002a5011e2100260800a310a8e24842c08004690a65a4803a0800e5700de48800c080050b003b1080c808008db003160803a18a0bc005c03f55c000a32c76000847249c8003c1123200026080238f0009c48016080038b0176e8804e08003c70aa94c800c39e0ac00623f0110001873e640002416d66800303c2638000c,
  0x585c64005408082c700d9fc813604fe18008a0802f8300cdbc812c0cb45400260818b93000140803609160e700001c80183a2efc006a0e313000380483a0000a0356c40020080bc6f000ac4801608058c10006608006080062f54db0c801408001cd023b5480180802fab0176bc80ee57a02001160801af3001ff480b807feb4003c022c5c01c20800f4701288881980290e800300815625000438800e034c3c0024037bf40130080050b1b1b548128354ecc007615bcb8009cc21e4000da2fdafc002a03f5080010ab8da80032080032b17b93480842b3664002401ad4400c0080d04b00107c81920800955046f4080940285780002083fb4d0005e4801c622adc0066035c700032023ca4002408ce6c000c08007bb01336c80ea0256d800ba79840c0004a3f0bc001808c3fe300009c8054,
  0x800bfb00651c804208012af1995d8802606a9c4000a660588007e344034004a08021dd0006e8801603fbc400a4028904000629b8280072139a74012a0801e4f184b00805a08001612c96648024735f0c002c080057729a92c807808069f70005cc82a017260c02560801a1702e8f081a0080dc93004070804c01b9d8002c8bc1e00022080139f00a5fc802008067df004d9c80640a166e500000c8032dcb0b000dc0802737002a4880ba08018a704752c80680803ec3000c14801208085d500ea70802e080397d01c6bc80180fe99400500802e39001e94801608da72b00001880141b2ad000400803b7b0005108024b7ded8001404a1e0001808035b700ef9080ac02a46800c80371180246778f84043801b824001c080483d013d1c8014082e32d00026c80522d7a280026073294000a154b18000c45a8f0005a08000c1c602f48008,
  0x8156910003288054080968f0004f081d20e835c005a0801a891b89288014055930005a087cff7000184804208781610000388064080a81d005bb08072042bf400380801ca517f38c800a08001f312e538801ade119c000408082fd00027c807e080003b0800047177871008009b6b000ca0627b404d008572ef00011c81b651e2d001f80802dd300268080040d7238005406db30001e14ff34002a081b14b0000c080440800c950b7a18801c0804a5d025f8080440598b8003408021e5036e70803008127a90007b0805008890cf00007080041a0178000c01b570002408000bf08001253adce90026939bec0028080485b002dfc805c2ef784001c0ba8dc0068080411100b44c80ca119e38010405a470000a0217d4002c47fc54008e0800481091758800808100a5001598806408111290003f0815ea7518c009a032b2000f203fe2c01f208616fd00008881f6,
  0x6e04c00072081d1fb0002dc800e0800ad90014c080460804c0100f33c804455607c000a079ab8004a191fe4006c0807b1900020c80665787a0001293c8b402e60815bef00111080a4080022316ffe880420809e5f00428c804c080018d01acac8032249ed8000408014590026a0807e080564b02c4fc8008080065b01063c8060085dbc50000a4803c095307d000034804c5259cc000208000657648408010080011903b220800208003e5067f34800a021048002c08024850657b08154082247b0000d882c408271d9000a80808a08016750057e481b00801bbf004e9c8020081b3a100112c801224e558003a13338c002008005cb0100e4801608a9bf1000048801a308be400480800551003f94801e5baee80184080514900744080440802d4d005eb8803c59494000880801b37020e5082f4080008308001193f964900140800dc903232080120808d85010c0480240545b4009608002dd9bd7d88012ac61140006,
  0x3773d001d673e6ec02880e14b40204bc4014015a08009f5017388801aca8f8c001c035acc005c080139f010d7480e8977a9c00300801d1b0a3ee480de12c91800020c824c002408001fd1eccc480480801b0501bfac802e0804c07014670800e080166904b13c803a080187100366080680802c81002db0802808009ad2b7e80806c08ace2b00001880380800e090018f880a6080143b06d5cc807808191e100081c80080ef534000a0800223016c68800806029800040800481080078d0039c100140223480166149c940014090a64065e080008304bb5881c808041bf009ac8801a07711c00100800b5d004a4c8014189034001c2e30d4000608f328001e0801fa512099c801ad55b880016080071f0fc9b4801208002dd07c0388026080040f00562480060803af3034e80800a036924004a1e9418001009da8800140802429001b508010080016f3c37508018,
  0x201eac00060700f80030c5d408000c08000953e850081440928f8016e080276d00927c824c0800b990068f4810e0652c8012c08002570374d0801a177d1c002e080001f08006c50a3201000c0800a6fd2556880380a9cd800340800e27006bd0800255bd0c0012068df80018080016f048fe8802e0800935001914801e080013301cf2080624f7764006008008a5005a94801e08000df08001cd021c21000656032401240803707019c1481a008001d30586dc80fc9e8aa40436084a311000198811c0800e3500d4f0801208099bf000604803c0800cf1266eac80521ccdd001140801f97086a4880061d5fd4001418bfbc004c080092b02808c801e080132d02184080261505240034039954002603184000040801a87013ea8801e1a36ac003e262600000651908c00540803551001c2480222dc2e800020f5dd400180c7f1c00823cb61000f0,
  0xa8d4dc004e0588f0000e08496cd00038c805a080e3ff0003a08286080c07d006e948002080010d0109f0801606396c00801e9ca4007209f080005e08004d500672c80d40b4d34000c0cd9a6b000004802401ca3c0070080041b0b61848014a8fcdc01a40800ad9005f8c812a1154e800b6080111507484c831606a680001220721c002a0801b650075a8804e08052ff016e0c805601b2c00036218f3c00a21a9ff000540846b8001c080040f73bb7080301cbe700062154a7400164a4de0000c080078b00cc788074d5a7600070080008960cc00810e2966ac00a408025cf0128bc800a08175130004f880321ac4f4005ed2d7e8000e08001b1012b5c80106dbb64001a795b18001e0803b7b00098c803a01fa5800960800a13007bb4818e0820801000a0081f8711b3000040800d850085088032045c8c0010,
  0xaafe0000c3cdbe8006a45036c0048082b29500053480de081695b002628808c0602f000640801d6315922881e60805a7f01190481765b267000c60800185013064807608032d10015188200200768019241365400182a301c004001a30400aa024df000340481f80074089e91b0000a0800c08410f9000038800a0800b7b0920ac800801f9b4003446572c0012185448006c05f7c000020801ec50009c4804009f36e500000c800e6fb0200016080699700cabc8048080c547001254815630cdc8039204172c025c08647330001d48120080035500dee4803c0802b3f003b4c80320822e13000140801e117b8c004808007c302a1dc803011ed24001c02735400145f194c003c14f77c0066041690000408023ad0c7968804208005571c2ec480083524d4005404bdf4002a080001d08004bd0940d900221164240084,
  0x9d820021c08059210009b880c40803143009d2082160213fc036201c3700024328e08000408006f1022020804425f978000a028d640048aadf24004e080189b07daa8803c08ef5cf00006080264b439400700804ab1000ef4803c54c5ac00020825efb0000b8801e08000e5017c8480041befc40050a101dc000ab5560000a2080035b1db5b4805008098cf000a64800c04ce740006063e0800162fc6640062ba54b800cc031cd0047a0800cb502e094823e08002dd014400809cc91ea8008609109d700001c800608019b5000b508022083119300027c80b42d0984018238390000489a15f0005a084e04f000154800408017e10340a48038080011905d674800a68e4d000200efcb0001602f49c00560535e8001ec73c4c003a7c0668001e080229100600c80720879337000198800c3c99300008,
  0x80015b014690802a025cfc005201cb4800064b33cc000c08000ad02fcdc803c56b86c000608006ad0023d0802a0805dfd001fa4802c037354003a0800061080009d16ba51014c78d23802c4a6b7d001c00802c2f001d10800c080a83b0059288026080591b022eac814408015910198bc8012088164300002082ec51a068001206ba5400200e043400401c380c000e54c71800540800a8b022960800c088799b0000f8809a082a2590000cc803e08006470026988096080464500d3cc80040807edf00483c8024029784001e34986002a80802f6f0009b082b6096b64001808004e101a01c80180800d8507f68c803c0998c3d00000c801e09f69000aa080013708001990ee8350030c6686c009a0d3968010408005950054e08004048df80032080a331002734802408008830609ac80cc080b3c50001dc80721b85d0003a080abf500477c8122040df8004608000c10738fc8026,
  0x351e7c004208006cd0154208008038c90000c08021350073d88042080051b01a284808a205720026808012af065fd08014020ea8009c08001af1d9570805208009f7002de48104080599f01aecc80d208139190002208118265dd0003c075d680080080149f1d6258801e081941b00044c80348888340002081d33b0002f080360deaac00822d0f6000a20bff7c001408028bd00391c80520e2dd00074074db801e42637600030080010f4b258080780800049155a9080f80828a5700016081002d35a0004a080061701cabc807008189c10012fc81860804d27002ee080a8080006508000b5385171003812262000ee57d31401ac080041942df4c80900803b590108948058080026500840c800610a9d0006808000f1345c80800c0805e270055188012080045d0cb644806c0800527944b84805e033390003839bfc00388080a74500969080180800017080007f0ae90100920806443009cac8006,
  0x80276d000b248072080031d009b20801651618c007e089baa7000078802a0800fa14bf1ec8006a9e9d80048080468d03e238808ac0804c002008002dd0bc8f4800a0807c490005a0802c0802d4304745880720800b9301cfe4809a166bf000f2080061f080069d003a9d00be0eb2f004ac08143230001b880840d3b50001001a550019408003f1005af8809c10be3000360801b3100650c803a080030103b790802a6ff954003008001af01926c80da739228002e0800ed100f0548006093e4000181140f00024080174106b41880506f0388001e04f754003a8e08d8002cdd66e000c0bbf7e0005a08095bd0001c4803a08011fb01a1488026080016f050c6c85865a20a0019e0800649011334805008061c7018c1c803c023a94001608001b12e40a0800c0832f590003d8801208024af002184804437781c0022cfa7b800320bbdfc005a179180002e,
  0x1d5ebc00ee0804e1700a530817c0800bb9001f48807041dfa8003015e71800620802903004de4801c080ea890049bc805a673ea8000c080022d01a8b0800e105a3c001858eb2c000a20c73000720848b4500018c826408004273e2c5c801a08000c108001c9016211008a0801d75031ba482020239e8005012dbb80100080025f619bd881ce080a0c900021c8054081836d000174801a08017c9001400801808017d50c89f0805a0801a6b02464c80240817a0100094c80761394b8001a2e808c007e0c857800a87dd51800d20808a5f0027dc80720800c9102aa60802802bd70005608157490000ac802a4d3230000410048800060810967000744802c02708c006401ab7400e008579290002548088024114003608007090937e080a43b673803be0802a130123cc800208000e3015808806a6a34040032907a2000960e2d0c00700802e01009aec8008,
  0x4fcfc006402739c006e1e6b9000c4429498001808044a1000f1880a8080002908002ef05728900480947569000018801e08000951d94b48002020a68006c0801e2f007040801c6385080018042dc8001e0801c2b009c84802608000e90419f080166c231c008a080005961347080121fcc1400660800e590151e080140811da70019488060080214f000d5880820800b65437274802a08021d70c7ce080780e41b00084115758016408e557f00002080ca080067f02790c81c47391cc004c088ca2900006c8002156698000c081a7850002b0801c0800eb7250968803620c37c00320808e730016b8801c081e27d000b10800606b37c00240819f7b0009b4810407261c001208009256abcd080460800cbb02390480420800c310bb980812e390db4003008128d7001574824a61abb000420bf43c01e207c4780174d4a100000408008a500a1e8805008004490280a88006,
  0x58a0400260807183000950808808000df080017b08f041000c0800dcd002c88802a0812c2f002d2480080800d69339064844a0800083080055104f9f101ce11662400300800463011d04801604d6e800120805047000ad4800e080025908002e7007a49004c0212700006c5a3fc00a808000b301ef8480060801a6b001e18805a231e0400140801505063ae48052080014b00fca8802a080034767bd7480aa08016af0318a0802808068d100261080ec080555b012008820a08005150439cc8064ce32a4000803c3740046080043f004200801a08090b90016648004190e84001e07aa48002a08001d36f6594801808217ab000b34819435365c00ae080378d004780800a08001f70ecc1c807e0217b000920305ec0432ba4eb8001808003132bb06880101f51c8005408252f7000090801e717e7c001208001cf0df4d0808a0801337005034805c24e47400400809e2300072c82900802ba900bc0c8012087b000036,
  0x56c5400c40828b7d00006c800e080386504f13081446264880024d2dbe0000c496e98003008011830f8cf882460364ac005e2ed820001808005092413b08036080156b00a8548012080042700f1e0822a0800b8900165480c4080097704518c823c09e95c00460820e8500030080500552a0006a020574001808002ab04328480e610e310000c0805713000428812a021d4400140611bc001c0803f5f000f3c80320809e33000320814e0800d8b1c503c823a0800f310b457080141bbaf80060080f3d10017988036dd83fc00820629b8001a7c95d400ee0f9cd8008c08017410aae30807208001a301b6a4804608007134d7ae0800231c96c003003865c00be080067fa9698080e604bf9401a208001f33376b08020adb07000289893a00008da3270001806ece000042d760800201983b80018080050903a6588046,
  0x80df01001170806e08009a9009124818a08000e9137580810e0814c6f0009b48110ce84d4002208001f3076b00802603982c000c4cc16c0022080cf7d0001c8800c08000ef08001b701d4c102a229dc44006426d54c01d608002a110e478800a080067f13920c81e6215958003e08295d300030480a8080006534a1348016080031301521080080804109058de0801c072cd800840801d7d001fe0800cd1d4380060397e78001a4d1e14001e0cab28001283bcfc00b404613c005208007c9a5fee8809c0811603004a10806808009775b2e20823a146d340012080059f02a7788006037f0c002a0a0e3803fa09ee7a100000c8038340d9c006a0808c8f004290805408b9d1f000048803008326bf000198801e080813b00078c805608133d90004c0808216f34400ec0829b5b00010c8010205ddc0008033ac40022081071500021080302af99000360800611080075500267d0068,
  0x2f55c000c08013ed3a46ac80c608003c708007d30051f1004298c82c004208002e314bd88802c08004e101ae7080be097f40100000c83b603bbd801bc98ce3000880801b8303a1a082f4080008908003b90246a90050154708001608002690269dc8038080059f4cb5148022080110505bdb880141d3d70002e080007f08000ad1f8ded0038080fabd0000f480b2080dcb50001208048080074b16bf90801a080106900add48046080028d080039700ed31002c08011f50a5e1880180bac68006601a02c001e0800da300424080a808040450029b080d6177624009804679c005a542420004e08c63eb00002c801608016ed04ffc881940802cef000ad081a808005d500cf60801209f6b40248c83d8c0012081672f000338800a0804325001014803edbef18018401b45000c653721c00b602b6b80006157814003408000a308003d701ea15004e08075eb01423880140e0980000c08001c9050398801c080007f08000b5058b914060,
  0x6bcd80004081670500060080140f5b5800100226c80008bb3e98000c08147d1003a70800a0fbf04005008259f100026c804e080327b00df408018081e92f0005b0806408036cd03feb8802408010690f3f0080fc02d8e801520800a8501d44c807201bc80004c08002090537188024080001f0922e0803c082b721000a38802408b1a0003e082b44700005c806a08001f30079b0805c0e4278003c03f3e0007803f2f00034048258001e6f909c000208002411153e880d00800617015378802024ad48006a14b82400dec00ac801fa0845b9f000134842608001bb080023907131900120b1cd4013608be8eb000018808406888000140457b80168081fac50004d8801c0811d4d000270802008e249f00005080360849e0100047c80120820c2f00068080100800fb560c36080421a820c00aa0800eb7001cb8800a0803ee7000594804208007eb05c850800e080043f0059e48040,
  0x80003d0dbc9080180825f6d00006080540284b8002008007cd009d58807c0800071028380801a08000a70f1e8c8012080041b0a1cc8802e52095c004e080164502c85081641585b8003408003a9010e00805c206d5800ac12b9d0001a0811b2d000dfc80b8080098f005cc4801a080735701583883dc5c78a002d241b1e40030080067901d7dc805e08efe5d000060802408005818266c8800208022e1000884806c081e1f10009dc804c080749b003f2480c21f38e0003409454800780807ced002d78802a22683c001408039a705483c801c08bac40020080373f04426c800a0b8e000002135be400120803b71003ce8802a085d05b000184805e08013490aa56880740800199741a60819070554000540800599004db880140413f0000c0808bd90002f8804602e824006c080016702487c84020817fcb00045083561eea34000a3fa9b000aa0828c7f0001dc800a1a20080020,
  0x50d94004245896001a4ba3608012a080071f6955a4815e080025f6e943880060d61d400520800e87007e18808a0808f9f00108c83fed1468800a2080146f009df48006083721d0001288034157c50005c03ce4800880add480018397068001a081307f000bd480189062d4001608004932d1578801408007eb13fae0807c08046d503889880020800943029d74801608006fd003288801208002a106c3548030082c13b0000848006080191b1043b8807e08000d308001c90617c5001e0801525015db080aa11858c007c076eb4001e08017b3015618806c0801a93001ad0802a080037708007c3005a0d001a080efc50021e8802a08000a305ac2c808e08003550ae4f882c001cd98067c0480600054080010f07a598808a08009a9224a84800e4a6f380004080098501a700800e0800335015f64804208054550027a0803612e1c4002a08003ad006760800a080019124f354801a0d1588001e08092990115e48046,
  0x154ffc00160800737046d28806208011f5083a1c85ca080007f03f92082a60802ce9002adc802a08010b10074c0800a080043f0223d4801201ea0800d22022fc0024033d4400140b986ed000004801608055ed0060188020080aa170085a8803a083ba4f00003c806c095e8c0002d107b800300d6dd8005208bba1d00003c801808001cf00ba0c800e08024cb015c08800a0a2cd8100000c8014046c9c00040864c2d000084802a0806e750009908038080049304eb608030080009d01700080160810c4b00021c80660806449004cf8801208002c5142e5480124d46c00036081f2b50002dc801e08018d7002f28802a0807d0900ef04800617950800123b5dc40084081d9b7000dd4807811b50c008a08051f70019f8802003ac78009637cea400824213c80036a55b14008a0800a390a1f588012ba90b4006608003fd24c9788008ca75880102082090b0003dc80460810cff004c388032,
  0x800a3d3e70d8858208d60af00003c8044080999b00040c8004080269f0061ec801408f0dc7000034801008281150000e48024081790f00009c80140a732c00780bc04400242a6fac00221a2920000e0b9684002a56a1d0001827764000904e14e0006a082d7ab00005480c60802239105e40803c0801e010cf9a88060088f3e300004880482888b80026081acc001008001a308002dd0146ad00140801f0f01516480120800199022ac08048bd7d30002808000350710a0803c6124380068032a6805400800a6f008dc882ec0804c010012c0800808009f5353390803408002e7d353d8803e0800239085894801208000ef022da88018043e58001c080035b0042c0805c0603e8001c080010726d51081160919deb000014800a080018501ec30802a080003b2a599480060802ff5004170807a0a6bbc003c08196b10003ac80780800aa911506c801803f554000ab2c770006c2f31d800aa,
  0x80003508000ad108001002a0801ad70ded2c8030080073796cd2c80080803b03006f7c821c08008270037dc82ca0a4ed0007604977c00201a2054000a039870002c0800de500ef18800a06d98c0032080186700346080160805bf10016448012ad3910004208019b10028ec803c02daa4001a33c3e0008a082bb4d00009480460800265028d40805417ba28003080d1080048b2f69800066312fc00326ed008000a51a0d401d680f608007e06f6dc000a025bd8001a080257301d344800c0851ddb00004c802a080494501f8e880b20c20f400240807f8d00413480180826ab90001ec803c098ac33000024805a08015cd1125c0802a0810123000cfc801a08ce6db00002881e4aa27d0006c082c99f0000a880560803853005594802808000d301317c801e0803f0d03a0e0800209f08c5000014801c1a8bfc00d20805cdd018180802c080c911007cb8804608760eb00006c817a,
  0x8001e73652048040080023304da9c80a406619c002e086d180018088f0870001088042080618b001524800801af44006c20470c004e064cf0001e08026cb085d8c805208018ad001b30803006f0f000c80800481004de0809c091408021c0800e57003130827a08992990000fc841c039364002a0d65700016082527d00006c8006080c85700061880440802a65005710806430e568000c0800089080018d01d1f1001202c9dc0002044408000a0800ec3093c9c80540800f95026724804a14fd580040100001d3a1748c12808013430037a880dc13ef9000665935bc00020800071080048b031e41007e1093540022a68f00001eac2324000237b4c00010085dbe10001e0804e0754d4002a0800101017070807808001e704d94080960800469008ebc80f208040f9014b70810c568f380200080064d03f11881140895f93000110805a25672c003c08000c5018bbc8022,
  0xa1774019602193001fe08098f500b69480260804dd700a6d880c0080033508a9f880180807c070005f8803608020fb0c61848054032ecc01f007b024008c17bbbc00360844dc50000e0801c080100f007ff8803e08087a100555480960868f9300004080100297600068080f0f7000350801004ff50005608014cb005aac80a008005db3a455c8014080252700304c8024039314001617fdd800060881640006080033b0fb9d080440801b59000a18804c508830011408096fb0003d8800e082802b0004ac815039e014031e097ab000be0c13d4025a09c6e001720811abf000234810808063710074ac802a080217d00a66880960800089080013d0f41dd005a0817ef900043880142dd430004608030a9000bf4802a0825a45000ed0801a080031d1c7bac800a2a06d8000208003fd005b5480040578f4001a07b45800520806731003abc800208013670756408088080b7f50077108032,
  0x1d13c053c081a5ed00008c8022080025703f36080180808ddf000210802008005d100cc10805840d640002c17fe28003a046dac00480800ce3141e04801e080649f0002b8804808060df001398800e08003010074bc80160827e51000690804a,
]

theorem S0 : RSFrame.seg 52999793000000 52999793998354 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014114100411515411554415145514014554544555511455550414515514145504455545555554555555555515555515555555555555554554515515515555515555515554555545555514555555555555555555114555555545555555555555555555554555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545515555555554555555555555555515555555555555555555555555555555515555555554515555555555555555555555555555514555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999792991808 0x0 D0 7658 = true := by decide +kernel

theorem F : RSFrame.finOK 52999793000000 52999794000000 52999793998354 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014114100411515411554415145514014554544555511455550414515514145504455545555554555555555515555515555555555555554554515515515555515555515554555545555514555555555555555555114555555545555555555555555555554555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545515555555554555555555555555515555555555555555555555555555555515555555554515555555555555555555555555555514555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999793 * 1000000 ≤ n → n < 52999794 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999793000000 52999792991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999793 <= b) (hhi : b < 52999794) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999793 52999794 RSData.cov b hb hlo hhi
