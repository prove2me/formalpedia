-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065051
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:17:56.990814+00:00
-- url     : https://prove2.me/submissions/241c5279-a56c-4391-bb90-08791d47be58

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065051. Every even n in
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
  0x832de000120800239080038b02558d0066080357b00073080120809007000964801e0802717000650805a40a9e40034027e34001e0803ca7039dc88008042ff80078062878001e20cd74000416aafc00325c86d0001e0493fc001208007bb0022108058080032b00498080600800115026f40800e55c9dc002a0802c590007d0806677f8b40058080222104b654819a01fd6006d0080092f00ed0080f8080023907fab0800c1095080030080460300a738802a2ea744001e0a59ee50000088006c53a64001c08043c703c57c80386e984c001c08000e5080013322ee7d002027fe74003a0800985068d18801a080120d00187c80045e7ab4000601f260003208002c50a28fc80400ac68c000c1ce5dc003c28fcec001809b9b0f00000c801ec53940000e08088d3012c0480c0081731b0001e48010b8716c002c0813f25000d0480220803afd003e289638,
  0x9138c300003080d40811f7d000c08805808067c101513881742706f0008008000492225b08006081f79b000344801291f10000460800679005b44803e080139d02448880720800d03002d34805e044c88007e08015671e12cc801a19da08007206a90c007e0805b1f0223888022a278b400f60800e1707264883e60807ef7000a4c811408002d7080040900691d007c080071300273c8116080037100dc0080180804d33004bd080180e8360005208006df002f94806c19824c00b6080020b08003a100d4f90048080bef9000ef880580326b80020080623b0005388024080051501195080060849de700014c800a1229700042080d40f00102c803c0f0bf4004404f7b4005e081d3b9000d5080260800d55033d4c804608005930081d8800e080a24700e974800a080549d0058f88018080319903cd68834e04d1b4050a115ab80006080028d0800515016e55003c08004a313877480720800557007ec0807e7b0c3c000808005090585bc802a,
  0x801223005740803c4d283800045379c00002bc9404000c0810c670007ac806a8878500096080102b002124800c080247900459c800202ae380084080610f0004008004080028101cde880f00803ec901a508832408472eb00033080440803109002d28800c0411b00010080045d005df0804a75109c0246080b7d100103080f405c9e800680337d8011e080fc37001b84800e40ad20000a0805455004fbc803ed170d00012034a74002485d33c007208004d507a90080662d421c0088a1a93c00080521b40022044b50006c14b068002602091400520843d3500016880c60811c77002d6c80a2081549300070881680dcb18032c08004b10ffb5080c608104530000dc8070081066100062480d8083de0700011480329ad1d000405de970009c0817c2f0000a8802abe9d1c000c080038b0056ac803208004ff085988802e08065ff0191ac801e,
  0xcb1c4000408022670014ac807408135530016e483a208003fd003cc880b80809e8f001de880089bfd280006d873c40052264738002a08039e5011f0480120800ce5498540803e0384bc001c75984c002a037c9800300bb788000e08010030121fc8040300e34006e08003a90439a0837e0371d402be0800a310405c88024180000b2e1c60801e080121f019dfc8034bb7cac001e046440003c040338002a086d6f900002480b42100e4000608001a34f3800801277e17c001e08d1e00054080011908001e7043c69017c02840000882fc6d0006808f0049000020809407f0f8002608050e300038c804208083ff000298800a08021fb03201c803c081a6d70004a48060080011b06ea3c814008028210a1fcc81d4080c1ff0001b48268025704000635d4c80020a670c800fc08011c50a0d60802213c68c004208000e90e866880540800d2b1a6cd08038,
  0x8b74ac002404776400700800eb708343c802a7385a0026008009f7abeaa080fc08038cf0254c88088080417701a0e881fe0800d8b079b3c80b0241c940030080013d080021d04627d001e02b0a000480a30da900001080fa0800025080004329d6fd001808002e332b674807405590c004208000890800175066581001608007730034ec80320800139037850809c08027d104f41880ca7825bc0018ba222c004208910ed0000f0805c0a6348010e01e3dc02b0a2d5b4001e0a4100000e08000efa13b9c83e40805dd7001d9c80362a90d0001008045c701c2f0801e08000e517f3f4803008026050006b4801eb849880006a367340006ad7960002a080308505151c80486c15e40032168fe800280c1a580024819fc0000c20eb1800a8184f980018080047f5d8868800ed0dd04002e08000e3c0b970801e01bfcc003c08000df0203ac8012100004347c808809e,
  0x80b33f006d34802a02405800d0026ad800260497b40064080016f08e83c801ec903d8003e080392f001984801cc6834c006e080152501d6c8805a0800a6f05be14803a08040df0258c0809c080019900c978802629de74017202eb180026080568d000794818692fe0000cc125eb800240f8de000400803cdd002520807876bed000380800ffd006040805a0804e37007724801c0802f51002b14805a0a3fe0003e080215900b7ac8052080016f082f80821e05d16c01d208312c50001e081760db50c001208009490c5e10800c093e3800a017848800120451d4000853f1ec000c01b3c40058044b7403c008023f9059844803608014a10196b080921c2014001c043c8c0068091dcc002e08006a1075c18801a0800295006d6c80060871783000028803a03ff5400de3cfe880002080d5c700025c80164d5e480026,
  0x80016f00a95080120808e51001c448008284a4c00b8057384001219bca800240d7c40008408000171405c8808a355f1400380803fbf05bc04801c0806a93002dcc80240810b9500093c80965caca800fc045ab005702db010010e0e427c0026084ff8001c0433b000020800c5b004114809008001f345b06c806a080067f005a78800e08008bd00531480780801ab9003fbc803064a584007e3d0850005a08007bb192e9c802415682c0028180cfc000608002b30253c8802601ae4c003c1376a4003408000e5019e9c800808155d5000ed4800608007090a51f0802e077664005408050d5021f2480362f4d20000e08029d700a42c801e08005d18abed8809402fb2001587d147001f20800c9126c254804e0800e210014f0801c083044f0008b880380808c7b00c5988210080a6bb009c2881b00802ddf0041d8806408010c11f0f80801208024cb000f548050,
  0x800d87007a70803809a4d99000020807e080230901d24c801219d2c0003a08092d700021c800802c32c0004054b94003208001cf040a5080301913b000340801645001368800608083510037a480fe0800269165e0080c6051fa4028208c930002aae6b5c0036080035b0196d0802408021c10644c88028508a58004213cbe4000c08025930137c4801208000e50182b8805408000830245d0803608010f1017a54803e0800e750a002882640804dc900130084b6080253d00164c80242b9cfc001206b8a80016083ee0300009c8054d7a66c0020b1b5fc00520bae700002081c71b000214800a083d50700028880780acb180036080113900866480720ba7c80002080026900c0f480884822a40012786d20002a0800c3101cdf4800808087cb000b4480100263c4001e08001b700cde0801808001fd12e1f08084080119b016b488078080d4f5000348800e080534700182c8046,
  0xcd8f280028080080f001bd8800e08008bf5b760c803014619400be038c70000e219a3400be3753a8004e08005f3002d9c80020b59e8003c09241e900004080587faaf003e40800a999b78b8800208009ad001784809003b4ec001e54f0280040024378000e080017b170d1c803c08047510005d480060803db5002a2880220806cfd000e7c80200de7f40088bd3bac04aa2050e00012080040f04b5ac80240800e6b0011c4805c404674001e080015d01928080360800dfd003fdc800608010a3005de8802a08000f108260c802408051f50006d48004080064100a434802a04bbd0006202b2ac0052080402b019e1880804abef800be07da5401b608000890468c081b00ab660001a080ff2f000664807e0801bd7001910801208000bf08007e101abfd00060800f6b053800800c05a2f8004608016bd000d5c80540303fc004247dab00080671e9004f0,
  0x80103f0c8a1880180800fa300fb88805a9e31cc0002080002b0c80508052081fb0b00042c810e08028d907fbf0834a08011d1012e5c84187e2364002a0b3e6800420c1c8c0012051690005c0803c17012818801c081ccc7000a20802a0800455089724800208007612242b8802a080076d658564801073bc0c002a0802a6500ccc0801a13c67c00480806c65003b9c801e08000e3080010701edc100460299dc005c0800db7019acc804e080052fbcf2a080480800c5b03f8f0830a19df34013408000c514dcac8066484b08000c026270000a0f0ad4000c088a8570000e4802408011c30a18ec801e3dbe4002660800823033254807c08cddc900002480860808fb30021508058080011501f2c0806e02c164002a0800053065290801c080463d0005288008080115939b738800a03c4a400f203f2f000a835eb80004c0804adb0041e88038731108004008009e34fa2f880ba2b3c5c03e6,
  0x86d783000024811c080033b8aa16c8712080624b016ae88042080759700663c802c0406540010077f34001e08005c911d6f0802a779a0c0002080b2010033f8802a046d6c0022080047f0052e08002035ffc001c0635ac001a4995b00030043b1000340801d870675d8801abe0564003c10d81c00220dd7780012080038b08005db006abd0024022a7c001e0a5630003c07330800500817ec30004a8801608cc940068218ad4009002ce1c0046080955f0113d0800e0a21e4004e247318007c08000c108000e507c7a10168019a7004fa080c04700299c819003945c000e0beae0001c0808c5300bec8804401a8a0000608021350c926c807805203c005416dc14007c2ceb0c001e063eb8006210000c508c2e48072080d26500026080a83f4c3000520802eeb00702c8006025260004a0567ec000a,
  0x750bc0064080c137002724816a16b9e8015c079ea0025008000e30431408014080035f080078b0052290016080388f0346ec8024080082300cd14803608001510402a880140808c5d0008f0806a41bcd4009826b87c00ca08183110010988038855778005208007791c4f4c8020080c5d7004b4c807608000435d73f880500806c5500024881140800dfd00ca70805408003fdae35c88052082db510000fc80ce0800dab033e788054080008301e5e080640800071064158815808030ef000e688016081326700189c805a08028ed0874388018080189d0014e88012080cd57000e0484747b210c0230080125305f02480580800c9d002634800c080041b009d2c801408055b70003dc800601ebf000480800065091be0805408007570232d8807e08017e10adf0c8004080d97300015c800e02ccf80070bf731800780800685002d788036080332b01c8b4801e084918100036080aa0e60cc000608000bf08000e520ef410054296228000a3bad5c0090,
  0x21e2802d233bb0c01d4081003f0005a480780f6b8400a0080385700114c80a2028de800080a946b900000880284491d800241046a000367448dc0020080a37900053c801c22349400360806e81001830807a0800b7b4100a48046055110001e23693400186927cc005a7ab7d0004808013af0023a0804e0805fc500771c80060800971005a18800e080a985000184804205d608009c08006f7004ba082aa0261fc0014093d240006080050b0b1748840008012d1000c78800601e42c0014761dc400ca0800aab3c0c30800e06a624001e37500800282819e80072045ec4002a080dd17000a50801808034c901638080080301d000880800047080009d1192e100741636880040080493d000b88809808001b7080028d055d99001c5fbcb0004808000c504bf0080d4082eaa70009e8804e080058100977c81600804d1b000f24809808006170fb954818c,
  0x802f4b00f8a0801a270fa400e80800029080023305ca6d001224fd0800029f6f14002808002f9029f04800c0802f5700ea3c80240813613000e94804a5071f0002e08015d7003a14800614e0680006080047f0927fc802c8e84fc006407a334001a08001e7067b3881a40806d5d004a6084c60359dc012802440c00cc0801e1318e75c8058080793f0007bc801e08001cd0800373012841003c038298000e08008a5001f94804608017b900282080089d3a30004c080801d000228802a080541300fce4801e0800713028ed88054080006706e1c0812c5d1d28000e0834fab00082480969db3a000421c8ecc000608012df2d7f30804e0800cb9491b54805a8c4ac000880800161080091d00d051008a082d6f700009c80380510d4027603424001e4a0bca800080821c53000a7880160cd20c000808005fb254cfc803c085756500006480160e3a78003c080685901cd70800c080a0b5000dc88018,
  0x800949001a7c800e07b4880004080f0d900444080840800fd31f18c88014080022302f3f080160805d6d00243c804405cc74003623cf90002401b1e80094110e800042205794002c0802e5701100c800404dd54003c631d640050080146f025b8c80160804a7d000498801e080049d15cc9c81f20942a801aa080007f08007b5028f5d045619b3a8015008006170042a880920801327006cac806601bdd8003c080052f04147080604d9bf00042080025901f49c80300dabcc001208022210077d880180964a8002e08078fb0059c4801e0a7ee000300ea6c0000c0802dc7029dd8800e08028df003f1480600aaa8c003a0d2918005408000a308000df027cf1003208023b10590b4806430c00c001a08240f7000110824608004cfa29f7c8228084b70f00014c82640806ee9001094828e09db657000010800a0b45040048080007109b2448018082f3e300009c80060478b00048,
  0x7c6d2800020800db70388c4800c0806ceb000224800c0338cc005e0804ffd01c87880180d98d800320808e0100740c819608001d30800377033f79025e0fdb0c00b0d628ec001e20b1600048080134f002ef0816010c71003b40832d4f0001f8800c6e4810001408079af00afd880180801ead002a3880062b75fc005808010854bcb7c80560804a87004d9080846eb2e8001e08001b100c814800c0803121000fd48028081386b0001d48062080127100172080460d410c007a08036f7005c60800c08025f90008a8803a0800095080011b1f107d0002085ee550000708042328ebc001208032e9006008808e4cfb6c000e08000e3016a50806a080043f00c4a480020805e21000388808e22490400a467f83402b81a149c05ee6b07e80012080c59500508c8082080063d0fd980800c08014a10ddd48800c0444f0003808008238aaa20801602b38c005c080101f1e9514803a080243d000cd88012,
  0x8003f50955c880421ffb2400780801c33001ddc801a20ec10003008128e1002cf081de080a4f30028148360083929300006c8032080909d009e308022080563f00162c8018080410b011d9c809808f3c1d00002c805a0810f0d0001d8807208685d50001c4807e021c080220080028700a7e8802a0805b25000dd4802c1241a4017808009c71f1b5c800209eed80016080481d005e14800e080635f005db080668609d400522a6ba0006e08f38c0084226cf400280809deb00f15c80260800335111920801243f3b4007293d8f800600834eaf0002f88034080015d15e4f08200099310032467613800c4080044503a1a0803008005ad0d3ec0802461fcf8003e080049308004bd0098e500341ca54400022a01f000e2080016f08001c900e4850014084e5402080804b130412bc805c39b434000a09910800260c0ddc00760803aa90072f0801a08005d101bdc4806a08033a306a8d88030,
  0x2818e8020a03d64c00180800f1700296c805e07e4f80066092a05b00000c818208073df00020880160800eb9011604816a0a5e08500000880ba080a7b90003d483ba5986900036080a9870003648022860b20000c08080c9000c18801808003474778e8803c12bb20000c082668001e080003d04428c802621bfc0000408057a1002b68805a080073707304480501d3014004208005f3054320805401a4b800d04788a8011cb0e4e0007c080091d0c3f4880ba0809e51003a7481760c3d58033a080095f0f135c801e080257302b788806ea8c8140012501b48000a03bc340042080206902ebc080660802af1000654807a0800c89004e80801e080016100c2cc804608004430f3eb8808a08028130963fc801e08000e302794881400818d9d0001b8804608012c100bf04802c29201c002e02d618004e4fbffc001e08009490035d080e604e8fc00840801b7300184c8052,
  0x8004cd08006f700553100a2080ed1f0069dc8214075a140078080220f002c3481ce1e3c48002c0803139015620802a08006a3047f2c800403c09c0026080277700c90880420bef24027c0800e09001024810018da1c011c0800eb1003454802e080250104102880140801471003200801808000c10255b08012440a64001608018f5026b808012074eec00261902d0005252e6b400060808ba9009960806e377eb40130423924047c37fe7400160802e5701ec00800820000050800035cdddb1000a5e37c400320886bf700002880fc374480011ed6ccbc0264080078b00648c806223ed780034080046900a23080080802fd10020c0802a0800133080031d0146cd00542642440004080019102109c802a08001c900fca88048260298000c0b22c0000e08003b9007b4480960819cc3000dd880041fd7f000263a613c00180c3fc4004e13bea8004c07aac0011c,
  0x803c7100155482581f359c020c873e1400c427aca4008608070190002e0803a0e43b4006605e3200008599950004e25ee14009408028db006c9c810e5f17b000f6034cbc001a41b31000700800151080033b00e25100140d5008000c080067f0026f0800608038050012d4808a04cbb00036080021d01829c801c08195070000b480324b129800660800e9521dd2c803414621400260800b6500fa188178340038037430341000587c5600001e080491f0438b4802001ed2400be0803565000fd880086bf0f800840800fa10040f0802ec09ef4000e080223108cea88118407fe800b43f73e0027e0909afb000014800a08000e32c763080cc08008db011fe8804a080011b0242b4803caa42840016080004f080034715f901400e08058d300524c801e08010c1000d588058080babf001038800273da1c004c4f8c24004e3b82c000c8,
  0x2944d4000608000b30e0e20800c033dc8003c080164f0cab308038080011908001af06812100040966a8005a08814e500006c8146b5aed800520cf15c000e2e7b480082080264b007ca4804208466d30000f08012080b0e10003b480780800509048da4802008000651c406c802a0de208018402256000aa08a6187000064822e02e97003ea145c94001606a35000020813c93000e548010034f44001e024270000e0221cc00721ff430001608002a500b61c8012080017b1704c080062cb1c400784dc424001a0801567283750809a080009d08000c7198475010a08005575b11e8819208010af054dcc800c02e72c000408000950800679018cb50006081de85000588803601ddcc007832169c000c5ef9d4002a025ef0002a0486b4005408002573752c4802408c1d0b000024801e081621100057080080348e0001c0823e0900106880aa08bab1100001481cc,
  0x83b6c90001e0800c213948004205ff1c001a0800fbb15bf50801008001fd0548d0803c022218006208f4d1500005c8010080d32100104480240800133026994800e08216410008b08054498b180024082d3dd0001c0802803d89000440801d090024088048204ef8003084f748019004b1c8045e086afcf0001cc82340803fd3007214802208005b300b0d080060800a67005e8c80360820095001788809601a40c00e6d0c600004c08012c10be5188060019de80012b1174c001a0800ceb00abb0801008005ad08005c9007531000c0800ed15dfcd88096124a0400568656c000780801f010141b08006080eacb0017ec802e6de9a8000e268c7c0028080846100261c800e080016133e7a080be080549d00240c809802a544031807ba4c02a6039f5802e208001b101271c803608016a900648880060804e1900122c801808044fb000ddc802806876c004202f2080006,
  0x9008a400b8a2e9ac007a1fb67001540e7f1801c41a5c40000a808fec00020801bf7000f68803a083673d00041480780933fc001408123dd0043fc8048d7b4cc00304a224c0160172ecc008c08000a70939bc80540801ef70050d4840c0802f75083994803608001cd2140988048080020908002bd01e25900900802a2f028c38809c100002973adc08026080163d009874801608000b316a8c8802608086b3000b74808803b3dc00380a12ed50000148040080061f0056ac8006680f1000440806b5900065880460ea0e400a40ba1cc0016099df8003202c3a4001c60b25c0078972c5400249b62ec00ce0b4da8001808009eb00185880ae2c28dc010008047b101035c805c080b141000eec813e080024121231881e60808a19012a54852602d8a0005a0551340030259a7c003c0813c01000564800808005a70ffbd4804269ae800010,
  0x801a4d08cc70808c0821c80384080032b14abb08018dbc1a0004008004eb0303608024080031d320808808c06d7c00034085ae8001808016190f49f881d4049e00000208033470539fc8018044dd4006a0800d3f01c6988036080065b00dd948002080015103c6b8800c0b5d300046080022d00761480120801fd30030c080080f6650008e032d0c017aab9ae002f409debc5000018809c0800359007f80821c08002f500ff78811a080004f08001f7180b4d001ab8102000060804c99000cdc80186e4a6400420800f47120c20805408f4a410000588024151a9000360439ac0018037b64001208000b508002330244f100127444b4002a08001cd3dab5880300839d610004e880360800cb30014a4801203f3b8005204ce6c0038cb36a4008408114010028dc801e08004490b3fb080462a1b240012024300001e080087107ce2480147c6b44001808123df0001dc800c,
  0x14ae300010280c50000208bb64006c1bdb5c015608041f3001c488012060a6400660aecb80004080564d028170801808004ff668220801e09f77d900000c801ac51bf0022e031cfc00580800125080020b03cbf5002a08091030026d0801e01c9ec003e08005770800665002bd900d6080004904203c80200800ec3012afc800c0575d4002e0800c0b00f858805404dd30002408003f14f9fc8850c18f3d000e8080b639006a20806e0bbea0b00000480ee08000bf0f04388068077ac8016609b501b00000c800601f5000024082f1410001988006080003d080042507e57d01220e1e3800124a362c002e0800b5d0064388038069a7800040800e0900a8308008024f20001c080002b0aa11880540804207002e8080a408351d700018881e0080fabb0050a882fa028dd400a0092694001803ec7c001208016bd25dfd0804212ab54003c08003b9045f84800208001070542908040,
  0x6b12dc00de080708701c9b080ba08750430000fc81620800617ae8bf880380ab3cdb000008808e080327700558c80c018942c00e4080fe630009248066080028dbef248803008000d308003d101f6f90002080047f0067e4804e080d0990029688030080b1f1001c88805a02fcbc001e080c98001e1b936400040800241018d8c803e019b88002e08134ff0004ec80020316480048a37278006a0804e3500065485a209b380003a37431c0066026f40000808010fd314c50801e546d0c001e02e838001c01c08000500284200036c434a4003a080015d0b9a0080800f6500000a08051a10052148024020acc001e08004250615788018080959b004368803217d99400040801f9701e2ac80147f96b4004602332800b63d4c84002e041cd0011c349a08005e080385300302481ce0805cd7000b4080bc037948014e3eeb54015e,
  0x801c2b1458048076080433904624881c4170420020208ace4002c1ad1f400789771bc007608001f30307c88026080e2c9000a9c8028081574900018c802aa5c0a8011c27cd4000040801c8100b26880360801b830b98448084c260ac0032cabce000b808000c105655080500fe89000903a68b001c8080065367bb60807e29dff400469fa2a8006c082349d0000c0807a8b25ec0054701af400280814615000dec8042080179b000e70804a50221c046e345860001c0801885036fd880180808f99001c3880ea0800abd0031bc804202082000361f233c00481d784c00440806871000fc4800a0613f8003c080051700fed0802c07bc6800a6080085920fb74801497d2940042085b400060683080005a080240500562c8012080568d0163e8801e080063d0054bc804804c324013008005fb195aa4836e30a820003a,
  0xbef5c001408034bb004334800a0800407039900802408097d3000f18801208000e501182c80560a4b1800d2a5f74c01e427399c0080080393d03d1e4806c0803703001d1480160807b8b00214880080808eeb010a38800c0800821003a7080540b63efb0000088072080ee7b000134803608004eb028108802408021f5004a3080223a9014004e10b990003208000fb07c09c8012132d58006a01b234004e08059ed0097c88038080a7150008a8800a0b576400d4080819b002ef4815c02fdc40366080010702e1188010073128001802ad6800a2080ae8b000d5c807208033cb002730805603aafc000c0ec4d4003a08020ef149268800208017d502b34c800a0802af10c444080320800e1727696484ae0800c7309d800804a0811b3700097c805ec9baf0000262dbe400160812c2500018080060fe10c00540800b29906a4480020609b8004c169ef00002080e3290006dc800c,
  0x918b4d00002080120a78b4003c080385f0034e4803004add400362219c8035e0806b750002dc80141c313c004c0879fb10000b48008080010702cfa4800a729fa8003c083dc15000060804813e390000c6028f80048c949c8002406b3a000140802867001a18803608e42c50000448004068d0c003e058048003c08000bf045d3080120f56e4000c2155ac0028080631d0015cc80a4a68b5400e4080031d00b7648456086d3a900003880520811509000f5480c6080004726c47880120199ec000808013f30011a4805aab0f7000362798ec031e0802ff90043588052080909d000c24801e08004b1217e7880420800755002994801e54eb9800c00800107080038b0160f90018080274d00370880c20571b400100807a110004a4808608061e1011f388018037328006482a070002408019c70113888038083395b000278809a0210e4000c12413400a8,
  0x2a14e802541c41b000100800305028dd0802608030d7000e3c804808003e5098714804c0800fa700b004802027c05c000a0231a80002ab0ee400040801e710878648072074028001e0ab789900000c80320847b1b000038800a0446dc000627415800569ae094009a08eddf9000018805c172dc00022cbb31400320805f95005218800608034d300ace48106399600002a0802c9f0a6fec8284080115910b164809a085dc1d0001508050026cb001c82701c0016c080d2fd005b98822e08085d3003da4810e0800043080048b05d7510036a591440030081e92300050480ba0801ae306ea90802a080016708001f3039865004a083649f0006f8801e0802f11000cec8004095dcb5000024802c0c530c00129d24e8001c080184900fdb080b004b3d00102080032b0737548024c33194009a0805461000450803e0800c41002c5c806c08001913882ac828c0801697027c8482d62d53e8005c,
  0x800b5739bdc8805a080025922c00c81260801b23034958801667e1d4019abf3b7800b204ea140032080161b001420800c01bb48005a080a59d0003ac80280801ecb04d094817a4b1530006e080572300108480220800757007d70801413b7d8005802aa08000211d9d4000612c418006608015bb04c1e480766c9e70032411665800f008001e7666888801a08128ff0004ac80241153ac00cc08209750001dc8018080035b01a984820808009c702501481b6080003d080040f0c3619005433c3c00024087750700007880300a4508001a0800bb91c4b24803c2f27bc0040084042d0001bc800c47160c00020801885001990800c5a1c78000609ef16100001480c6080013d024ca08006080074f003574806a080017f023640807a08003130532fc8006084edb700004080228795dc003808027190027bc800c037e74005a08000a7148840813e080042701a7f482040800047832ba48292,
  0x2b044001e08166c1000108802a15795c006e18537801a8080044f13a388816207979400a2183b40006210732401ecbb5fd402d0a2a12c016c080232900072c801808031ed021024804203b928000c18c720000808007eb047930801e080092f02ee1c80c008007b50069dc800a338100000c01a7a800660800755077b448030b24d0c00ce0fdc60006a082438f0000cc80081cbbec003008003a1003df4804e07a140003403d518003c08001851582e0819e08001010136a4827608018671464488150092928000c080dbaf004f80801406c208008a0803e2f000c94808a08108c70001708048080001d298ba08054090e8210000388058a3c038004208002ef011c7c834e3b96b8001408013ff006700802eaee8a4000215c2e000520801d7d003b94807e0801cb704fb008008080187f00fad080421d3f1400b20800ae70247c88020,
  0x8024a1000d4480360813ab7000138804801ae68013a05744c015407b7bc0174081e583000294805a080025f08003a100ad71053a8afe6400cc08003df10cd94803e080467f0014f880540800ae7001940800607e7e40024080364f0108c4804008010bb0035dc8008021a7c003c080199900c5ec803c3d89ec000c080058f1260bc8006121628000a02234400a80e65a400ae081232300064881c80223980050035858003c0802239005360808208825e900006c800e08003d707f0c0804e055ce4022e063778021608004fd080051100abdd001e01fa60016804d450000c0f91d800c408000b5388650802a0800cb51cf01480bc334e74009a0421b000080309e000580804121001590801e03fb4c00300802c41056364800208001af137950800a0801723015414802015533c00420815c1f000c9880044833f0001e0802eeb0021548042093ef730000308036,
  0x82fb63000444801a0800371009a608030bae380001e080006503c43c802404c8040072080234507a33881e00c066801541291b002a81abde0007e08032770569bc800a080023b40d1f0803658f68c000e0808eff004978801c13d850002c080007f83df08801c08001cd00a80080120800bdd001914800e0801d87002cc081e60807f4b000604801c7303a400020430a8007c080006560c6c080d80831b470002d0805c1820d8001008000bf02b0c881381b5b9800b408203b30001e084940802429000d58801e0c973e100000481ae165f6000205760a00040080025123dea080380800b5d0b6dd080181e64c000420bd9b47000004803a0ca0c800080800c617e63c8807010363800142bc450001e08003a117e78481187d9124000608000f1041f88803608001df9b982c801e74fcd000060800ffb0d208480560802d65004d9880240804ed103043080180945eb9000020805e,
  0x8003d7027720802c0800b6f00b3188016971274002c06743c007c082b1050000fc80060803d430051c0804a0204dc00104c57bc001202287800380f243800700801ead001f68804e0800821028e54802001d7f402160800d0f005bd0803c02d26800cc02f780002e6b6d6c00361e4878002a0813ae30006548002dbf9a0004e08000fb080030105b8750076a36f980048080189d03a458800c132690006008093d70059708150085245d00003082885e6a40013808008f901a0d080240800c0724b5f88002026fbc00243a7fbc004202f068009408060ad018a5080f00805d470007b080c0c7b750009c0a7aa8025801f8d8007a13f1d400600c8cb4003c08042e3018e3c8018080685d003c748006095dde3000020800c0800823456398801c08094e10018f080020802983049a0c800c06291400120800d2d00b3b0805412cef8000a,
  0x8014b103bd3c801808001af05a15c82fa08005a73792a88420daeff80186080003b06426c806c123bc400680801fff000e14805208ea4c1000030810408004a90bdc58803a1524cc00023ec6b000060808923000e9c8016b3fd480002ad60cc001805d8d4000c0801f51001bbc802a08004b1023e4880663a420c007c080e7fb00156c800202e9f0000406d008009201a824001e082528000c0823765000e30802a026c840076030150003c08295430001c88026080d4e3001c34800c68f564003003f5fc004629d4980036089e44003208007ebda2a48803c03602000040734e8006808008050b0e88802a1212ec012c40730c02520a84f4b0000088010274ff8002c0800647080bc0866c08064c101af38803037787800401c93980024022740002a08850c0006080614b0016e0805c080008325a9688004,
  0x80e1350003b080520506f4001e080015b058e30800e080b8930001b480221ed8f000060800a7f00be5c81040bf34930000048082028f98066207836400ba0821b9f0000e0808208c7cab0000848006080195b003ed0803eaffdb4000c17f09c00b8080023308004eb008fdd00180802c5700d7c48032080110b00f3c880a017bea8002408000e50adeb080180800727003d808008404570003001d3f0005230294c005008001256274c480be92a27000020800137012f048088207414000c08000610459fc80aa05acd00310073dd0051e01b17c00f608030a9034b98802a0b73b530000048010080ae5900069c800c08012b900db24802c15fc6400249e82ac000c965a0400103a83e400f208001cd00c1c080160566f4001e235278000c080047f009540802c08026590047f8800a08052ff005b5c80ae0800b990047e880500899f8003a0d7064006c,
  0x804d8d03dce0804206170400060ee890007a17a60400ee0dd7c0002c1837a80126083555500007c84aa33ccb800069c2dbc0016080010d08001b704119100784acd60001e08a78c004408043250012ec800a02fe08000e01beb4008e080035f005610807e41f85c00022ed23001a24e46d4003e08029d500107080280806227005100807e08584cf0001d480020800d8500be0080220806859000b64803008002bd124e3c8020a91f5c00760800ec333e6d0807e0e4d74059c03e20c01720800337005868801a0811471002fe4801808065a101048480a60800c2f572f88803008003b90e1d3880541ba0200056052e3400360801a6b16ceb8802408021a100610080180802605101c50800a08005a70ccffc8008051b6c023a08077b3000e38800abd6294003e0831cab0005d8802808040b1038508802a06068400360786d8000602436c000e,
  0x8715550000d8805056f9f8028608149a70012e4801e298c500042084487f00008480420812b3f0019c8806208007b5067f6480fa89871000540805171000d0880ba08022db0c504c8098149164012c09eab17000014830c0801a9301de8480180fb3540012080040fa05100805a28786c00281ba71c00961d0df00030080013916ac10800cb3d438004e080d6ed00029480440fa2c40034080060d00576c820608003a933a3408252080f7bd0010ac807e0802eb10048208048064c300034040fc800243fdb600018080254b00d5f0800c08047ed031f08800608000f108003c7019a65002a0802ea3000768808408007b50093f0800608018d101217480260803d7b00ebb880460800161019e0c800e17e450006a08018c70a77e48182081bd3f0002688010bbc218004408006790026f08004080047f00ae4880060800455069f2480663ec790001e080b7d3006b948080080146b001c6480de094ef8001c,
  0x813b8b0002ac803c0829c29000324802a0ff420003206d6ac0046033570003602b86c001e02cc58000c080320900eb5080080803bb90011e0803409c888002a0737c4002a08000e902fe508018922ce00056083d24100025c800a0db5a0001e080181306fdbc80320800cf7709000802e08009c7003cb48020080738d002a5c80340800ad9219a7480380bee4c001803d13c000a08f3fd1000048803c08006a102cfd0801808005270148e0804a084f6430000a481428bb468019a033e44001c080010f01d19c83147cbc44038e154de800bc0800185d174608006080076100a9fc800a08021e500d440801e03b73c00060801a2f000ac880308f5ab8007e2b9cd4000e080033b08004d5009b81004808008690fefb0801204ea6400180802c4100bd8c80663035b000a0d87e90001e02a5c400120800d21259cb0801e0389040014036604000a,
  0x80269b084bd08074077678000c595f7000100fec10003851f940010008004a90d9440801e080062b00a794800807b274000c0827f3b00017c804008003a1044b2c8006080ff710000f08014083d1230001b8802a0b431c000a022d4000741e8488012c93178004500812f2b0000e0817208035990228fc80c8080a10500022c804e080b07b009a10804e10eaac0052080047f08004cd00357100720e5b9c0006080069d314ca080080800d136f19308010080399100a95080ea080358f008c34801e080050b0a65608138d97f10003208009851ae29481443b40bc00100afdac001e080042d0e28d8802a066c84002a0dad0000420800dd5009c54801408006a1016ae4802a080bb2d00080080a00802f290450c081fa023264002203fca800d4021aa0002809edf002de0800a8100d7fc802408008510059fc81f80800c1104b404807c28f0bc00260800f07001e288016,
  0x8016330528bc818019be5c007c2a62c4001e144f0000440805125004da88018700ee80438079b980132582cbc003c8bb2e40046080019145e7f0800caf0e48003cd19d60000c080095514c838805a02f55c0044080cff1001424800c080178d2570bc80400284dc00780800281080089b0066fd000c08018ad01728c80440844c770001dc8004041c04001e080008901d160801a09fa6c0022080c4f100031882426519f400904764dc01ae08002a101e648802c0eb270000c194e480004080275503987080440801e070181e8807008018eb00fa68801e0801e2502d14480b475960c000e5a72c8005208000673b66f480500684d4000a12d590001808001af11298080426c6f2400860806cf501d890800a3afe8400f60456f002a201eb8c003a29e128029c79c70002140806629002598803808010f1001828804c,
  0x8020b907f040801008010af053b208006080195b004ee4802c0b2bd4003c0c4f215000004800c0806e1700062c8238be4154003e04f24000d008015252319608048080006d0800071875cd1001e2356a40002080107900239080d89f45a000280daeb0007a08d15cf0000648028ad6d6c0116081403500106080a20804e1d02559480ea08067510019b8801c0226b0002a01a28c00381d29dc004e04a4b0004c08003fb0ef778805408018f5003510801808010a32232c080240800bb91fa05880063cd17c004e08009fd0167d0805602e18c01420800907106da0831e08013ff015b4c80320800d3d25ce80809aa32bac00e408005c934ca4c803c0800a7f65b9a480a86c9e4c00aa66e8e80052080033503017480540308ac0026036c10003008003a91739f0801c08fd51900001880320215e400900800427058ab480063a2c68004001de68006e1fe224000c,
  0x80037700b9a080120800a6f001f5c80142ada24001e08024cb007e388006109acc001c08002f5ad73b4801208020fb001770800e3620b4001e08029a7001438807208008bd05cda4801006c294000e080052700a558802e1ba05c00c808010a3019b64804c080013d0fd9bc808a5f6ee00038080175d25871081ea0800139a0653c805011b1d406a8080dee3001f94807008002c508003cb0056050014097da9d000014801c080477102739c800e0830c070000d0803a08001fd009894801203ece8005c6133c0001e01b83c003c080024108e97c801608043f90040e08174091eb970000488024412350000e5c5f3400300897c3f00005c800608013eb0c68c88004080124100fae0801e081cb3b0000e48006cc65b8003e080029306fe8c80040e0a54004a763b4000820800e8f00a65c8338080046900493c80e80800f31191db48006025710013a0800c0b0019fc80460800b9b2ea370805606958c0282,
  0x2cb24002a08005d10075588016b0a96c00740802abb003fc48072150260000a08016eb00123c8066080e2c9000240804e080cedd000edc80060bb758000c09a38000e60804c7300076c80906c177401ae02f68800ea3862bc019a5af83000540b526a300000880760cc09c000c08002c583766c803e1b0b7800041f7d00003e05f03c001c0801ac900c2f4814a0800821073e7883ae34b714001e08079b70001e0802c08017d5006f5880125c262400244df41c002e480f000032081e4a3000d1c80b8080004f08000612ee685000608004c7090ea0801e0810bd70004d480080804d8d0025f480ba080a46900bb6080340800427556d88801408c3e9f0000508040080003d03fbd0803608005810e4b7c80560802b6d0077a8809c08010a502e400807c08000ad030c4881b625818c00da082266100066880b407c88000d2080022d20e0048424080a355003c3c80de08002a10800623009079015c,
  0x120940002408023ef009ea8802802d9a8005008279a10004488024050bc0005e0800c2f0153cc801e080021d00fb2880d4080619d00226080cc08129af00018880900926d8005e7793c4024c3546840242503090000608139c9000ecc80100808c270096b4802a0801475242a9080800802d4307229080040800af12951888014080c39d00076080460802507003ce480da4aaca002580803661006910804e08008cb001c348018bec4e4003c08005b30893e480a81b476c0100080013d48f294802a0800f172cc568801e1d05ec000c07c0d400260800593024568801e48e234000408097f700183c803c0801a3500612c807e702e7000a40804969000538847a07a3140046080040700ef8880120808eff000bdc800606f258000e08086e9000a94805a05474800400885d80042cd10dc002a0801499001d1080c20800d03043144843c080970f00051c800208001df02e3108012,
  0x8001514ab464805011c6bc00160b0478001e09fbdc00f20801e891355988402080bef90003f483069b6d080016779a9c00188a91ec00366ec700000676e6e400484828bc000e0804897022b988028080758901b4f8800e131a4c000c22ef5c000a080023b010950803e0800ed5000f748016769548006e268dfc0058034b9c000608025ab025890800c9190380032090cf40022080003d08003130509710008080184d000da0808e07adcc0012074ee0007808018a7000b1080480249600036081a7fd00011480200678f4061008421f100024c800c09059400c6045cf0000c0acf38003c0802141000ba080600800463303ea0809e675154004c0800943114da4802608000431abc008006b707840022080006549ca708006080158300642c80ba30ea90003c29d5b8000804bce8008239b9640032,
  0x206b80018080028103aa88803c08106930007b0811a8d8b44001a0800cfb176e4880ca0bb86c006e080020b082fd8807e12a5740354080729b0015f482ce376728001e388194001a24ccb8000a0a4d0ff00000c8006055b18001e01c1c400265a5a20003c0803d0d00baf8802e055a34006c0ac5b4002a080020b52d5208042406cbc000808029d501f15c807805f18c006008004eb080066500697d00c64070b001f00648f000ae0d98240066116238003203b11c01c29be5e000cc0800c5f0155a882f408003710800641006a61011e40fb3c00020800d0f16c16080a008034a506c7e08008080178d125750800a080062f51bae4808a076218000204fcf400460811c17000348802a12c2c40066136158006005c5f800c60ffd74005008000716afabc80a05ab1fc007a080d1770023c88126269cbc0004,
  0x8000b30cca9c8094ca215c00240800ed50028a4802408011d7000ec48026a27558006408000f1010c80800c04f4e8002a0ab6b40024080520900810c802a080004708000594e29890026046e1c004c0803c7101fe6c805a49afa0003209df7c007e5c46800004021be80054080024b027d5080aa080720700027480460c711000480803b7b000d2080620409b4008e710e80007ad14d0c005208346ff0004c8802cbbf510007e08079d5003014803a2b81e001b681c8c40080089983300007480544164ec05da01fba8004e082d91900024c803e08016e501694080160807d770080f4807e08000710e53c8803c0864f93000060803e0b76c4002a5f8d30006a0800a814eec04800201d3f80034071970000208017ff0ce0148028124dac0024080035f37d82c80200808d5b00277c80660335c800420eb76c004620000058b8d988210,
  0x803b0301e36c8074080977f000c5c803c08061c900118c8018bb63c4005e0dcea8003c52614000980a5babd000010803a080430700078c80d8080204d009e0480c00800f2501098c84e6080008901e2a0802c080089f066a1880d664db5c00560819d5900065080280803a2b000660800e080346d004604801640318800423320ac01f8083a71700018c803618feb800062525040024350f34000808012290015dc80040cac14003208109930027f8806c1a29d0002a08012d100126480300800b6500df84801c080143300552c8038c0fc44002401cdcc005e0859b0001a442d840012b9ff0800600921380012080595d00309480283a755c00140800c31002df480f0032eb400c60812c1300299080e408034010007b88046080ecf50002c480e010d4ec054608012df007750813e5b4a64000a08005c90104a08066081245b00045c80126a9f500032,
  0x8005775af428804c084f30000e11b7bc000a0b4ea000240344b8002ac39ec40020080d1e3006164801c0808b910008c4804871cebc005002992400280800409003abc80360801ea1059520800c08022e1010158804a08268870000c480100800fa30042cc80983c3dc400ca080332f009030816408019ab14fde8801c08a03db000090805409dfb9300001880300839313000078802c33107002ac08055510009c885700a02f800168d795c00420800167043cc880180671b800203990f8002e01d40c00780c8064000205783800a61d9db4001e01b3c000140808af50003588016d6e084001e2c7450001808007377cb180801a01ab9400160800ceb008fa08024080009701d118802cc00c80022e18e264001c020fdc001e08002bd3857108014040988000a019b8400180801ff301bb64805c0802a6d000cc48004,
  0x346ac00700800737452b5c801e08071830007c8808c075ac00030080251902b160806408001cd012a98803e7a33ec001c0d866c001408043e100c97c801e080022d014c8080902e4260001e04585c007e08033c1002be8802202ab4c000e4cc468019c0800d81589350871008003a10152f080462aedfc007e210f18003803a7c80016080625f0017f4802a08015b500b0888036080d5b9000edc807208115190040f8802003bb180010049548003e1af5fc002a08304ab0000b88030080790700450880060806d390014d480061b4d0000042c863800320b1a540066080028102a7d88070a24ae8008c08018e50289d0808e04dc04003601ec480188080008b05be288660080cb09000f08809c4fe44000180800ad9019270803408044bf001d5880600801bd90db7688096cc43a4002a2bc188000c0808a0b00e4908008080289f06ae40800c,
  0x2211806ae08414890002ec8024083901100008c805208042b500a3e080064cefe400540800b7b008754801e08020b1001cb0801483c0180052670164005403306c00ea0817dfd0005888014219880003a08008cb021bc48026080290303d4c08006162cec00240284240040080017b134a2480060803f7d0010e080080800097350d1080340800089080028d033e2900140800e2f506540810605a2f4004e02faa8020c080172302048080100800d031130a08068096b3b5000010804608058b500840c803008c8da3000084817a08013270022b0801208001a501e63c84444475dc005008008bd02e7fc803c9cddbc000a08005a7706728800c5a75c000ce080d96f0002a4803c080547101035480ea08bc880024d63310006008099fb003af0802e0800035080099b045bdd007a08024050ae980804808002dd3caa90801c8b1b3800080802231002eb88016081779d00161480080b68dc00180805f350005848024,
  0x11f4a4000c0816789000184806608001751e786880102be28800480f4ab800a808008a5095358801e08000670a63ec835c3a8a54001224cb90000cd2b6a8000c080599f029300802e0802b5500312c804a1f93d0000a2d23f4005c08078d300392c800419f8cc000e09346000302dc94000161096ec006032dd8c003e0804bb500674880be0801763000f3c804a08001e700a77880d6080c51d000174832a1c0488036c25c2f0001209e5bcf00000c80500803c530031b4802408069d300352c80063221c800220800067080010f353fc5005a08000df02f2e0809c0db1f8008a2c6814002403303c00185ab7b4002607bd90001e080560f02e32480724e8b100042055d5c001c032a6c000e0800827001cb8809c0393e00010080b9a7002a00801a2d08fc000c080003d0800371065945001c081c919000924803208cd8c100002881f8,
  0x51618000c080001708000471d0101002c0800a9f00f0f880100801639248ad880480800f470909188060429a08006608001251ce4a48072080394100e958805a3060e401162ddaf8005808000491243c8801e03e9040026080122314c1b0802402b0580100082302900016881ee07aaf402200800b51003d8c83a86dffd40026060650000a024d8c001a0800209009aa8800c073370000c16281800460815ee90019bc80065ce020002c08054eb0002c8801008ef9800600800251022398801407eb00001004b960004812f6f000261d25a400a0080034701415480de08000131c39f88168090a6c30000188020080011b08004070379a90072080351d0017e480f00819067000fec802a030160000a080078bd6ac0480628cc978005e08ab0d9000084801e1e1bf000141f58a800d80a769f5000008857a0800c9515e064800c0397a40012080c763000348806e,
  0xc9eea800400801f0100c70880244c2e40007e08000df08002930190bd000808048790095cc80100800139080038f00f325000c02d99c06de08041330501c080183ffe70001e0800d4f0024848002141410004608145cf000504801208042830025e0802008009a983e720809008002e7009340804208003df013684805808048e50006fc80140800a8b0556ac80666ba6c8004608004eb00cc6c80bc083b4830003a48006837158004627d8cc00740805fd500097c801e0acc9ef0000088028ad029800320a5f2c00820800e21010e6083440801e2b01aa6881bc1984a003600807f63001f60800a690b4c002a0801127012f48803202182c004008005db0800655004735001805df6c001408007c9003de480cc0b9c9c00460500e8007a349bd4000a0800c6130e6d0801201fb5400d80802ac5032724801408602e900004c803608001cf00bb88800c42d2b0000a08000671e91ec804a36f2480028,
  0x80bc8f001478804608001af5f68ec800c040b84009c17c0340278081f74037808109790000ec8016170d90002a24717c002408000ad0a9be480360802f750198a8802a080ceed005e4480080bb46c001c9d48ec0012625248000e1cf724003a08000c101e0788036080e37700159c80cc05fe8c02d2080052905de30804808231d9000380801005b020000e912964002808035e700251480260800047084a588040080013d14c928800e0804de100059c80108e2dd400bc224cec00060804efb00707880dc3e1f90000c05fd48003e01cfcc00d208c63801c8080f79d00320882dc0299f0005208001f700767480bc0800f47000f8c80040801f0f0be77c80060802a6b000f00805c080bf33000d88803a0800ed500279c8002080127d05f2f080120802afb004fc4803a08038b700fc4880b0c40dc800300840e770002c8812c166c6001860806b2d006cbc8006,
  0x801ca5002d80806005bac0005a087e66100014c804e082a3a90001708016080078d6a6efc80240801ec700f7bc80480801fbb0060fc804408176a70002bc81da0858cfd0000d0807e08000d3034e7c80040800b234a6ae4803c0806dcd00027c8042080a5d90002d0803c08dc68500007880323ad464001c080429d02b35c800e020600015c08051e3014de883be0221c4001a0808ff9005ff8801202f1a40078087434001c0809e5300882c80360894c09000060802c0801607026de8803408000e360b3a0804808006470ee9b08048080002b08007bb07e001000e01b05c012408997c006808150730035bc80302fe514002e080028301ccb0800c235a2801084892b8000e943864023a054b380016080016f02a24c800c0b4bdc000c08058bd001fbc803c080bc330082448044089379f000094805a080cde7000238800a09b97c001e319c08000c1bfba00044080beb5000cc8801c080041b0067208014,
  0x80e419000164802834cc44004808036590110c48050080017f00d4fc808a0e4c5804ba0801eef10f704802a08021a1021ae0806c055188009808018df04acc8809cb0432000be0800b650297fc805408007ed00cda481c208d442500001881dc0800259080048100b1810058080008916dc10804a139eac0006256b5000641ae3680014237ec0002408008bd008df8802e0800083050eec80268f3fb000700582f000020800679045d04802e62db100024080201d000888806e07d9a401f8d3d8dc00a083b59c005a081da8f0017b881ee08097b700502c80ac0bd7d4005407fdf40014081f2c00820805435002a0080a41407980396080c1bd009d1c80945d5c04001e7f3278002a08021c7009bdc804a080511702854080284115d0004e0803aa900dd4c802a0802cff000600804e08000e51483ec81a0081439500040c802e0999cab0000188008340e38009c,
  0x8003470d467480300807e7900eeb4801201cc78013008004551cc6f88182034ae400beb580d8000808000610b040880180800f53003a78803413faa0006e1203bc034e086982700020880400800083348378803280875400220810f0d00228080784b21f001280368c001f801f2d0005208a439b00003c803004443c003c080094d0138b4800202279000040802173004158800808004c1103b988052ca59b4007208001150d55d080d80f588000440d60a8006a0809883006f2480a20b32e000624e239c014e15e58002a6080011508001c10c833500726acef0001a043d14002a08031c30019e880b208004c7470b44c098081a1070000a480fc082f0590009ac81f84c12f400480806f53000dfc802808008051626b48026132da00004080098f246c7880d8080e77f002ad8801808036f7011da88050038c68004603846c0038093ab40090,
  0x8012290fb8bc80180399240014080703300088c80a206c63801a23a1f640132084269d000510807e08002e332e7048002083945b000250805a03941c00c459637c013808002e7039bac836eccafb8013008001cf0c1338803e086a8af0000d4802408003d108004c100448500180804fdb00592c800a45f480001a08166c10001cc8076080102b0055208042a312140014110984006c4555b4008a84f058000408000c101b240805408007270c4f08800208038b700042480ee07abf80032080010108001070266e50016080022d064758810208003fb009684803c01c35c0002081297d003f988030080241700e1b8804252559c007e2b4e18002208007f701b3cc82940800ed104de8c810818ac5c00b41637340180080010718b0c4821cd6c47c00120d5e58003e089fe5f0000348012080c4a5000c58801e080832100088480a0080065b0da6c480620f5f48000a080020904560c8074,
  0x33f424006a080010f016830800e077e7c0034080029305106c800e0801d87003790802a0803eff0003d4800c02953c001c0eefd4004e08005510a28d081a008024f504b350809c080008908001f7022e99013671f19c01e84c2a7c00be080013d021360800c0808785002328801462fb60001808082090003d0804c6072780152080266506ee8481181b6d4402a808007bb013a3c8022aa1870002410954800060b2be4000e080563300a7c080340804f8500f43880086a3d4800400cdf38000208039eb0023cc80240340e400280b502c003e08004ff003910839003001000d808000a719dde0803c08047ed043c88800a0801693057d8c808a0800949599dc080320b47ac01120803cc700e1a8806609844a500000c800e879ad000460941f4007a3e99f0006408000d3080015d06100900182ec4e800120800a49011b2c802a7343a000740933280022,
  0x80882100091080300a28a1b000010811a0af064002211eea8004e0808b930033fc800808010c10011e4801808286430004e48132080035f1173f88198080514700ae08807e08009a3006e8480fa2162580338281fa80040080055d0093d880300800853205c3880140804bdf00820080d02e2420000c080031302ef68802a080181300270c809821452c0204080991f002bfc80340641c4002a080011508003550426010042082422d00111c80aa08000530a9f8880408e552800360800e710023f480cc0802ec10214d480021fd66000300800a810212c080060800397007c8480220bf250001e09285f700000c814008011a1004c4c80100800ddb08a51c81fe0823887000138827604c5240042083d7f90000a8801e0801b051cfa64802c607e5c020808006850caa4c800e08016cf17b8e8800c0800eb722bc5080240804f3f00228880583a2f1801920801625058b9c803c61713c00086703dc0042081de8d0013188012,
  0x364638008a52b29400c805383c0070196c5c04560232f80044080110516b620805405b7f8002410421000700804aed0040b0803e0800175080017f01792d003c04f184004c0832dfb0001d481a6080635f00bd38800cd39a20001005f7c0000203dedc00160801ac90058b080020f511c007208001f7021e48803415144000fe071f5400300802fab0026b480a0080a9df009c6c80067f6038007296b4e4003008020e7015c84806208021b5002230814208782f90000b480c6080098f0db18081560800bb72e99ec82be0803c11000ee88008021b3800300288c8007c0500d0004408003b900d8b88018058e680012053a64009636ff2800a8080083312f54882088fbf3800720886005000024801208026dd000d808008080010701a63080c00bc8d0007e954184000a08001f308002bd007561000c4a9e08008a080042703d5b48002,
  0x8017410019f8806865625800900936a3b000038802e1fb744002a03595800c609766db00000c8020082b37500085c801608003df003e40804e01f2fc02a005895c038051d43c00ac0888e2b00012c800201a848007608205570000b4801e546960000c06d2a80008080ac37004678801c598380005c080fe5700093880820800f31008994806c08000ad0d689c8056080094d020ec080183a591000542f8bf8009c070ed000700805f5d00267082780801163011720801c280000531597880a4a0f2200018080172702455080340800c83032c58805435832000b008041110157c080480800bb700665080c40800277087858800604ac94031e0800257008220802608020ed00580c8004280a7c00361b5be0002c031558008408025e10014c0800408811210000a88060080037310eaf8800862d038002403a060000c0a6bf800a0080632f0004388078,
  0x8018f5007ce0804e01ae8c003c0800a670193d48002b19b18002a68228c003a080241701c380806c38ad38002c4748f00060084d0e10000508102080018d08001f70824e501d85c8cbc019408001392009fc83a60899e8014c297110000a0ddf7c001201ebe800247070d0003ca0d5c8005a0803d750006848012080075701e900805606839c002208028d500711080a808000e3080022d01d4c100180800133080015d13f59100140802501007ac8802466d4600012245ffc0018080782500c80c800c5d917c002808fcc0d000024805a0253b0019a09db4c020408013df000c44822e240d1801d2080b3c50009cc8134031724000a01be58000808001915e3eb8801808433450002c880cc100033500f7a0800c08001cf02bd68803c4c153000b8080040900d1a0801e0880eab0000248012080003b08001010da1c1006c06367800780ca008000c0863cc10000608084,
  0x6dab8c0044226b14000608355910003c8807e4888ac004e08015050039b0803408000bf0fd4588002054ab40048080065b2ced5c806c0b00bc02e20804e7900156882fa5dec0c0024081d70b000164800a0510a8001803d3080042082bb400366f7428000608001250886a480320800935003a7880400345780002061da4002211fc7000747e5db8004608016eb03497480e43b796c007e173bc80006042c3c003621cf60003e0844a4f0003ac81ea0800137010770804e0819c5500015c805a05a54000c208049ab035aec8010080a6f700405c8218080b1bf0011fc80a002094c03f82aa6340054089804700002c80120802afb0052908082064e0c001a07f1a800220d11fc00082a6df4003a134af0001a08023bf03e62c809ad567380024afa0400018026670000c080020b047298800c,
  0x80019102a9f880642fb38000600800b8904a640800e080069ddba3348030cdaf1401180357b4021e08039830062a880340831ffd0000908632080025f0708dc801243a5b8000a02076c0018082901100006c80024a782000585d0c30002a0801565002e74801e2a11a0000602b8540012080006d0c9e1080720805855011a9c805c11404c0012aa6330008a7b51c4003a08001af16cea88036315c9c004e20d960004408151bd00033880ae08015cd000a54809c0e1c04005208000490800067068a61003c0800b5d06f5b8803c082ea5f0004b0803208010f32970348030080c895001f3480a208001996fcdb8814808058f1005148808c022a8001ae08050e300135c8228080102501c23c819208001b70969908060080001d080002b0f657100180267c000c80803cf104df50802a0801aab0013cc805a066e48001c388d70010e02670c002a58de80001208007510058448030,
  0x10a0e400a0080ab19000cb480cc080016f0fa1c480200800eb90355ac80960950b0052006cf3000740a7a91500000881c803e6d80064087d2c7000030804ec984cc003c021834001a0302680034063f60000e08016e100451c80282db1cc006208080a50006d0802e080007f0297cc80d483424400580802903000fe4800c232ecc00261fe778002808001c14db7e8807e33353400060800bc3331440800e08001bb1cf6fc806ab213d0004e080003d0ec7248086104308003408462070000c0818c080a99300034881ee09124c034e08045410005f081622d27140046080002b080017b08b9e1004408003fd67f67880600809557001c28800408059e302e830801a080416500a91c80400800a1f03f1d480200a895c0046080667d001ad08050080051700cf50800a27a83c000808f66c000611e34000642b5af8002408001c900963080602841f000d4,
  0x80024b165ef4800c0801f91001314805a08005ad00a1a0801e57c5f4007417341c0040104d3c003e0800167390e00800a4950240072cb272801aace36940074024b44004e08014e7001fd080360800ae500e044803c0818775000a84800c09c184001c146a84001e080090575c540801208005d50282e4804a08d3e2f000038803608007cf06164c8064034d94006010a2740006080044308da68800e0800617010fdc80100800223095f4c800806167c0028023184007201c968006c021b10001e0805f7b000d5c854e172838039a08004b15c1264813a0832acb0002f0801c3eabb8001e08057610005ac806e0d8a6000165bdc1c000e0b4ce800100eab580008080bdbb00abc88094080002f08004cf07b0c1000c8669b800060831e9500006c8002080071310821880ac01a34000560804e050122ec802e6997c8001a1de00c0018,
  0x8005fb527a5080400800dcd001c50802a0802fab012cb4801e4074000044603b98006608034ff01ae64801e080c9410040108034080100f02830880080526e801ba1bf4140014161f140024097d8c002a02e7c0003a08000ad08000ef094fbd00863293c0003008001d3137ae080280406500030110b50003e0803847006a7c814ea22d4802de080f88100456481f60800737007cb081b8b29d00005208006f10056dc804e031ec000de02544c002429f10c003637029000ec08018fd000ce8802e0805a4d000534808632b990007206247c00c0b8189c002208145ed001db8803c08205bd000210800e0825da700007c815c08006f7164b6c801c08000b5a9c0d480ae2c3bf80002070d54002208007c90084c0800c080120d00d098805c4e6d10003008003f100389086a808002395d53c08022080d2590002ac802c0199540016519d080006,
  0x587dc00200806d2500046c802808177b3001b84800c0826ba90006e4801a080da0f0007d08004080157f000d688008080067f66fd8880a81f21d8004008001750399a880420945fc009e080aa6b0001e880f6083724300007c80220800fb30088f88024081def3000750803808003b906e6e0803c081147f001838821c08030df002030862a1b0f140040084abed000054802601a81000340832e6900010880240800053179d60801e08004d529793c800e1a74d8001c080159b000c308018080009708005810355e100060807a5900eed480680802eb1003784805e0994bc100001880d808386810002b88086cf583400ea3f2ba8001c976080000e0801fd3006524807808002a50175dc803005863c001211585000224b261c01202135ac007808003732424248020381df4046e080ab010003a082aa1b588c002009565400a00823b7300008480060800463004080800c0237a8001808013d50046f88014,
  0x8115190006c48028640fbc003c04abec001408008f5192bcc800408001df08002a5046b0d00020800ce516b65080540331480004082a497000120806cbd3eb80096081c36100074480663b067000980493a0007c080440b0168a881be812fec01b40800f0d12a1c482fc080546b0002cc81900818e450012b4804408001a500e0b480820802063001e60801e08034550010ec80448e23940016080065300bc10801e30f0e400020807d09000310801808008ef271180805e236f9400980793f40072228fb000180802051064a80802e0807973002ab4803c033294000608daae9000060800e08005090079dc801874a0c4001c0824be70000b480080800115179554812c0844f7d00011c805a66b60000e808002f515dfb0854e0800d4f0257cc81800838f170001ac804644c6280002084f72d0000a480286b985c0018027f84007e0800a210357188006081182100030c8012081aa37001a588066,
  0x90d1dd000024802a08050770118c8805c1f14d000120737bc001c0c66e4002a080063d014fa08008080beb70001308010a82610001e0245dc0096080d355001cc880300a8018037a082f471000074813c336f3c004a0b7d7800b2080064d12618c81b20800a6100296081200800b8d01936080e408001cf0b6e18807008005c91522088062d245ec001c0a4a04900000c801e05f100000c490368008a0a75bdb00000c800c080028d16f9a4800c0807f1500051c80080800ceb56368c80160800779019e18801e080048101389c80245a3aa40024081362100045c8006080002fa5e970804a08019810016dc801e08005ad023240805e4263fc011008000e505d67483602d1bec001208001155c38008016b991e4008601a3a8002e0814ad900255c8072026b08002a08008cb007a948134039ab4017e080074501e2d08002080fe690024d4801c080151100666c801ebb28580026,
  0x81176700042080260828aa100049c803a08bd7ed000060807e08016d301841480680397ac000a080007f611c40808c080655f0002788022080003d08000710412a500b4080019901104c803828087c004c0822f9100057c815808003cb0093a4838a08019ed01bf108574080001f091488801808012230069d8802408064f10004b08050082815f000370800401ed08002672448c0010110a54001805e7ac00143197bc001c080180711a864802008192c001006f18c00485a6edc0044287f2400223db8d00008060fe000480803445014cf08034080e68d00010880540bebc000321ce6bc006a0800ab5448308802c08023bf0012d08282080015d01b65c80ae20cb1003280800359028080805a7b5e74007806f9fc001e02c3a00050080035b124900800c12b9f8010e0810ff7001714811e0800e8f00357080500801183000eb080d616e5dc004a489110000a,
  0xaae254000c01d694003c496dc40006080032b00837080240bbde800420669cc0018099368100000c801a074fe0004e080234500154c80780dd4d40028088790d00002480240805b190002ac804e0800b9b0271e080240800359009e8880380805455012938805e09c70d100000c80f0080050302e4f4809240fc8800c60682240016048690003608000e9080025701d64d00060800427008268803c08019a9003f0080c80830dc30000d080723b6d1c00220ca368001e1e2c6400301a0b4400b4080364f00b694860e3680f8001201c6fc00282d9f54007202ac30001a08008150068cc80181889d4001608174a90000c0802405d4f800d440a570000c080fcfb004a9880760643740006080b791001740807e080b7d1009aa4800e038bd8004604fe54002c0df874002e58f968008672010c0082644958003c,
  0x43d07c018e0801459002af88070064428001e03dbfc003808002dd005f0c804c01fc2c0032080e4530047c080180807b0100025080243586d8003a080dcd500033c826408792d700006c84140800ae5002a0c8014080419300b8fc807e3437c000720807d45000ed4805204af8800440ddad0000a03d50c002a080028d122898802c081b133000170802e080017507af94800e0c6d780040080015100b058809207b43c001808019cf000e2c80ba080266f016750806a080329f002184803208bbe2b000028806c080baa1000620800a080029301c77c8086028d8000b2080a5610001a4802a95af18007e0802fa5011154803e085b1000362671c40072080166f006d008282095bda300001482e2677fa8025214794400a2310bd000060802f090007e4805a080004908001c906d79100a0047a90001e080002509c234803c080187d03771c804808061790049bc802a4333680006,
  0x10000110800097335aa9000208002330337fc807c080899b006bf4805a08005ad0032b8800808001eb021358800608705b900005c802e080005903fe108026103bd400d090e30401200800e1d0e5b6c80987b037c02b6084e32f000228813e08013d902ad74805608046a9014fe0801008000490800083354541003008003a100f06080920225ac0016080247d02f490802ab14b0c00381dddf4019e05ebd00264081a951000a48803c091b2dd00001080100811ed90000f0801208079d9017454803e080187f081fb0801605e32c00202278b40010036ccc00500803a3100797c8180743fe402c40802531000aac801608001070109b080080895f090000e08042238b2c0142089ab9d000078801e08005cf01020c801208007f700b3b8802408001d3080045d00e191007e0800c077de524801208009a3003330812808cf0d70000808010053ca001581bee3000280800985026d6080122803bc00382fa87400460802a5501944080ae,
  0x541a000ac6a7028006e0fa574000608002d7080033d0151a100100802f75004e00801a0879d2100010480300390ac001e080017b016310802e08006cd28d8bc812208023290948d0809c776d9800a00800287032d4880a2020dfc00a82ad10400c608cfe33000048802022b5c8000a084f7a500030c801e27be38005a0862c090000b4805a0800373010e00803208000b30810c480120317a8005e0802a8301511480ba3cf10803720800407179a6c82120800c414a204080400284400014080072700a2e8801c1283a000141f72e8001e09151d7000034804610179000200800955002b3080760927baf00002480600b342400020800655058e8080a2080c3470097e4804e0800e5936fce082640857a8003408003d1354ab0809e66acac003a1791c0000c22def8003c08003fb0252f080aa1145bc00ac23f10c0104083d8c016821011c009a,
  0x2b4ac0000e0802267002fcc800c0809bdd0041a48058080425300dcec822e05898001ca01d824007e0800827009cb0800612c9ec007c085512d000054804a080003d089c78801008005299f5fe8800808000b5736208801c0803e33000690801e08431b300003c804a0800ffb0015a080540a71d1d00000880cc0835d710000e080e208003fd01eedc801e1f70a00018080052f136d10801208000b308001c109c0cd005008002ab02722c80340801b9d013f8c805c0804e8500037c81e4352d6400d882a364038a06aa40009e082373d00059c80540c0844000a092238013e7ffbfc0216080139d04ef60800e027fa4002a038b30001c36d278002080423800480695f8004608009850020ac80020805aa9007808801211ebac002a080b1050010608006080007f02e66c801c080bd0d002a848056029bf000307ca750012016945000de08025ab000d2480820802615000b1084b8,
  0x80067903ec80808a22a9fc00de082fd8500047080060606ec001e237ba8000a79c6d4000208008ef1e2f308040080317302d750802c0806209000298806a08002090d15bc804e0803b45000888863e08064f70006f4800a08016690f6018803c0c3f00001e0beadc008c26c12c0076c963c00006080a5e30007a4802c08002090095448006080002506cdd082bc09f52800380800623b1a7d880540800b7b004dc0801e8f66d4000408016151d6db480740e7154005a081e10700076080720802db3007b7c800ab53cc800201ca368001c7409d0001a0800119154594803c080aae900325c809c080ad0500035c804002ec2c000e96fef0010e01efa4004602209800900807c67004c08806e080984100034c8010080457d007af480320bff0800460802e3300df74808c01cde400a608000bf013098807808011a102554880380d338803ca08004cdb33cc48012,
  0x800cf100191081780826e730001e080720800d1f13fd7c800808009230047848060080393d0049dc803c0802ddf0008a4801844eccc005a080033d0537d08016080413b0006b4806c04a1fc001a01b538017208000ef03e61c807a0800c070075808022c72c9c0008612cbc007004fa34003cba45e402880800fad025cbc80aa0955e5b00001080582ce5c0004a081400900064c803a0800a21041dd880e4080003d0a8570c02a086e03900006c807408032770746b4817424a8ec002a08034810013e880ca0800bcb0061ec8026037da8030a080026b1a223c800818fd0c0064d8141c002a08005fb122c5880200800f4d001b8880129394dc00300817e39000e84828c6ffdec00b60e7af0003a08002e78174dc806208011d7033fc8801008042050030788132037a6400261ff2c800100802717030af880360800c6100264c8024080013d037efc8012143cd0003c080064931d388808c,
  0xa77b800420800e2110073c80124766e0003008000e9011f808124320748000203611c001cd6122c00120826fd100007880081ab7f8001608057c500288c80480802afb00444c805001f1a4017e08003970377108012080d6c300528c801e03eb50005c0434a8002208001f705981480ecbfbdbc019e04090003e4082655b0005f8813e02c7740028080036d242c048014080035500823480165906e80006080009708000e5a98e7d0050d2364c001e0370f00052043194001e0835ebb00009080300825f0006815f3200216082853d00064c800a01a6a0000c08040310007f8800808016f90076d880840800107015c708004080636d00d5d8803c287a900090080110b007950802a1030ec00300817ad30004bc801e0804c2100846080247baab8001e081d1770000fc815c08001e75f31fc801a08004bd920bf0807008002230d42b081ec039a9802b4,
  0x83365b0007bc8008080018500abbc8028067b6c002c080cd15000184804e1cfd1800580804159053028801a0809f37004b2c80960818c7f00021881e41eae3003f60802ce9001b9c80304537740054080ef2f003954803008001af08001f70112d500080804cf1038dc480d22fab9800400801da50073988038080082703b498800c0818fad00248080780804e17019a90801eab2d8c002a080030101b500802e080137b00102c801e1c9008003e0807525000a6c81720808fb900277882b40800551035860801008001cf085980800866ac70006a0802089000b94804e100000d0800059126001000208065f300b0148064080b269000174801437e19c00066185000028080015d00b130801e080220f015dec800208054d1001210800c080028301bc288042042e8c00040aa1d1b00000c803807600c0046080082935bdd080865658dc0240080a8e50011448190080074f02f97c82d0080139f21d5cc82660800eef0013a88004080019100db308014,
  0x5d70040018d26094008447ceac0042810290004e3c488c0022150e10004808011050cb3a081520800a7f20c6e4815c026da402141cd154003e08010210114a080f4080003b08001d324cd09002008ce8800220f5454007e080f7e7001e78801e351bdc0014080bcd10009c48102087f40f00017080d602a54c0050066844001e080403f00e578801003f6a8000c0805323030cf0803c08001bb010248802c08a37ab000080834808011ab0026b08006080fbc500107c801608090430001c8808a08001af06d8e48036089fc550000d88078236c2800420806305000564803003d014019a3dc850030408011c5027df880f01038a80032080023b2053dc805408003970056bc800a08034f1063288803c08007db174810805685fcb40078080dc3100169480940c741c000e05bf10008ec371dc003cd2f14400e408008db06fd44811a0803eef01e6c08042,
  0x509100050027790001e244ab400a80a487c016e080a5fb002d8882fe39f24c000e09be539000010801c1dd678006203c9ec000ab19540000c18160800245e67a00032080169305743c8040a5e91c00da0800e2f099bd8811a08ac61300002c80880b1e4c004808000c1080011906ed8500480370ec013216998001b208001611a0f8c80120806817000668804e18c514007e8ef360001c138b88000808017e90032c8805408210c7000950802808016330026a080300809b6f001140814a0807a23005394803228e5c8008e2b38b4001e08000bf0cc93080620801f3900106c803444148c008c085cd2f00003480e2b0a2e800d208001df0277a480a803d80c00c003573c00cc4474bc001a0934f2900002880669f927400069b1ad000de0800fbb000f8c80a004446c01bc20b26c003c2aa554002c,
  0x80102b01449c810808067bd01620c817c08074fb005134800a08024670d4fa0802c09018e700003881bc0774b003522d762c00320802be70c4a48802e0811ccb0036e4801808018b92143d4806008002a50363b480540800223007a7c803209e723500001080160812f350008dc805608170ef0000c8800a2eabbc001208003df080044900b3a1005c080e17f0011a88012080bed900091480481e2c7400120800d8d1111d0805291125c0080065534005a09ea03900000883ae01ed34001e5475e00030080065302d7c0801008c35f30000608006567cb400300800e3548f84c803208001c1020f90804c080fc6d00166880541354b000180800043080018d0413a1001a0603bc004208001df00ba28802e080963b0005648054104964007e241e1800ae0801f0d001764805608020a1028460839036940000120801ee301264c8034167d9c002a055ce0000e08002e7080059300be3500340800a990065f4804e081d9450006008048,
  0x80be07002364805a083f3c1000078802a2e452c002484eba4008408003cb798b64800208000c508003c7023fb1000608022b70038b4802455c84c010ed491e0013c41a078003e82628c0078080036d007534801c08029030005648054080031d12a20c8042080040f02f5f880b60b89e4006666f2e0004c01cbd800da0800aa90510148046091c555000048802408288850006c08104bf42480054082e075000250805a08029c300097c809c696254014808005b35d1674813408001f30280b4806608019db007ba083122db72c011e080d415003900806c084715f0000a8803c08043a502c7f0801e0800e090df35c807a05998000408fb200000e1aaa9c001e087d58001e0800c9500b5ac80ac0800a3d005ff4805403a98c0038080142100e50c8088c47bec006c08080bd000354801808062410016ec81164e13580018080135d005828801c07b210006e048c2c01fc,
  0x6bc8c00b4716ec400c409705c0230081abcf001174814408012df01e9dc808e2a69a8000252d7040010025df40098c2bb0400460843fa5000078802c0f6bf0013021d530002a032c1c00121168f801aa230ebc001208005172e9560801a4663ac002a5f17e80066988a9c0034080348b0028a4821208000c5080015b06b7410012080028308005bf007985004c0808df50003e48050a74ddc000c0f1d24007c01cddc03aa0800557003400810c080116f105e2880ae2cbfa4008c08002870080e4800a091020000eb26214008e0a3f9800440327200016042dec002a0548a0005c0901b8002408198fd0000a0805208006fb00420c80380806c550002ec808208008dd01fb48806819ffa8004ec7741400f4171954023608002a501f0b88030080afcf00021880160bfacc007208003fd09406882d6,
  0x246df000fc06cff8000c0800aa9003c80801862ced00066080363b00139c808e01a32800fcd7b470039608186d10000e4827e080042700b01880a8080034700d628800408010212508908032028de4002a024868002816c09800bc0800c41002930804e0a20373000014800414ac54002639de80006c04440800a208009890614848046078228007e08003cb03c264807401ed5400b8080403f04407c801815d854000809826050000148076080577d0037388024043a7000240327a800080870679000068802a080b0050002e481120801cb50054c0828408000fb5599d8810808006f10459f88076080078d002ea4802cd79b240094080094900a524801212f408001284ca1401460800f95001138821c08041ef02ffb080c4080772d0056b8815e08020e707bcdc80400801d1b0011f4800804fafc000a0800bfb2d78d8803c0800ce50c6c30800c0816bd3000108800e,
  0x80075529f668804e23be8c00840801a210671e48192080163d000ee0800a080438b02d3e4803808006fd132acc800408005810082ec801e083bc800180800eb900c76880206c4508000403d1a00014789098005a01988c005e3d9a58005a5ac3cc000e0581080042052934003442c96c003c08000ad080038b066595003c0800bb700ed6c801208011f518ab4880540cd35000d208aa3ef000084813e49197001bc025bd803c8059bb80024ad48e000467c776c006808015b500babc802a4828f000401810b0003206443c00461a4e40002408025f70005e8801201b45c004208001f30344108020074450004808010c146418080a680b41c001a1ffc00004e0903a4004c0800fb300108c800c02081400120800c25077670802c01ccd80030080001d0800061c9a83900b45b2bb000be8ff4e40032,
  0xc11ef000120e6104000403d314001a08000bf030d90800c6a27880006080038f6152b4802a1754a80012a9094c00820802b6d03027080aa054be4008e0803ec90005a080c2088731d0000ac80181b3bec009a080052f190368801404b6d0002a08fbd37000034803609a496b000010802a10000471394bcc23a08001af021958815c0800e59002150827608002b3098af480a02f9c4c00182e644c004e080074b003f48800c08003731329c0801e0cd734001208009f503c9608072995274010a08a4f8100002880ac03ee500024196bd80048080015b00c91880cc08023dd000ae0800822f430001008037a90740708050083c4190000b08024035288004208005bfd0294c803404f0d4001a48a1780046081c70b001dac80240d4cac00420c20100020080d891002c508046cc5f0400780938b7700002481fa080080f012fa0847a04715c0102,
  0x5e21240138080103f017e3c8238080518f005c34803c080259700d434814a080128f00be9880060f2c1c000202f55800161930a40002080016700fc9880820808ac100c4ec80cc080747b00039c81943d32dc004e067e580004129f90003c1000011262308802c08009eb27e9c0804801e050012c0d97d800762979fc0024080006d0a209c809e08039bb0009688046080007108000a72c26ed009c8eea8c01586f916400307eaff4003c081fd5f00017c8040cd6314006008043ed02a0e480302a9bf400aa080107b2d6998803408008dd457a4080180801f0f132a50800e0689e4011a4211c000181e1850002e08001af08cfdc8080085fbdf0000f4806423013c00de08005ab04b4b081c2080006508000a30779ad02e20801cc9005b38803e080254f0556cc80360800481004a00804008002a101b78080f60645fc012c28089c006008006f7006c0c80a20804e9b033af88014,
  0xb1b04c000c08018d70a50b480300800607188afc800c08004190062ac801208004cf0286388020080032904800880041e7d7000180705c000b605e9ac003a080510b00312081d0080040708004d5006741019608009490b954480020800ed10e4430809a080dd69000504808a080021d241f388012080006108003ad05dffd00860800455006a5880280e191800f68b8b3401d004d764030609975c7000010806608008830326a4800a0518100008080036d0e21c08048a917d0001208007b501352c800408005db006b4c801e01de3800de0817df10000fc800e0810f190021b0808e2874cc004808033d30373bc804e0cd66800a80800e6b009eb8800608719110001748018b64e34004a08012cd02ebb8819009b46c3000018801408000ef010dc0802a080139301166c800a0803e0f00c43880e0080006d08002650543b9025208013d905e19c8016080295d06c6788080056ea8005806cb88000c080567500030080300806443001fe0803e,
  0x801ab10e8aa0803008009ef7dbe00804408185b10004288036071dbc000c21c6740040041f0400240c35c4006017c9c400d22a94c80012080015bb297f48042080016f0124e0800e080020902a82480e8080069dc244bc802a276f6000a8776cd001e201c66c0114080862f006ee4839a077b50001e0801c55000f3c800c025284003206e4f800100800f0b244a8880e6c7546c008808053410020ac803275b8d8011e0801993001b6c802608005770172d0800408008db002b68804406bbc0005a08018b90018ec817e080006508e0b0817c040c580012080128f02df14800a0659a00020080064100392080e8080076100219081d0080009d03385080f008228b900007082e88a0b00002e080013701182c809020ef140002711f800010b9bfe000125f4abc006e0836fef00016080280800a7f0052b0809c08002e302290880264496e40010,
  0x8099bf01044c80501af92c00180272b4001808407cb000554801c2f475c002632a06800281eec58004208021970022d480248536bc000c08000b5038d0c80aa0801d9f0031a0813c08000ef1b9a0883cc08135fd000ff0844a072c0c000608002d70062108072183f0c00240800cf703978c80149d318c000a08197870000a8801808064ab001c68805017f618003cd051c00048963d90002808283790005a0803e0804a8f00168480de0801b3b00654880126f8c6c000a080019900eaf0808a91dfac0062029348011a0801db709accc8058080002909d79480563cd918004203ae94013e08050830004b8806408000ad603e40802a083c1970004ec804a19eea8007c0365a005ca05c2ec009608030d700186080022d799c000608008272c2f10801e653edc00700701ac006608013432ee588814c03fb50004e0801b310f66a4800a,
  0x80009501a1b480020803a03050140800a080296900198c808c08006a3031a24801e124828014407141000c408001611e8d1882a008001a30272588024081b4d30002408024375fd8001a08007d3003a0c800408ae2330000cc800e08134090012a0804008001b1068d608026080662901601c80e82a2d0c0128080a18700074c81560800259006ce8802208008f503fb34829005b93c003a024750001e8198dc0074137f44003a080025f080026900f0a9006e0354040078081c8f500022c801c080368b011db480a408137a100112c8012057248004e09f5ec002222744800ae080022d0746ac809c08011ef000ef4800eaab7c8004638229c00020867ed100011880280800e95001f6882169cf72c008c0b123c0130080358d0076ec8144384324013408003d1021494815c439664010e08002a11a12f0809c3fe5d8002e08022bd003e1c80de0825eb5000180800808008f50da1b08022,
  0x81202b00031c80420828d00084080089f8cce18806c0802dc50076908064080c99d001b4880ce087598300002c80d045d77c00d207c338048e08009559505e4808e08f070000c08000a70800139211399006e0800059080015107075d001608005c9023b50807808018490046e0802c0806bef0003f880480e2a1800360377a401e4b5a0c4004808006ad0062ac803e080576d0171b8803005c788003c0803f8b0015e0801c2ada88001a4348dc004c02e02c0026080ad65001730808e080427d00ecf4801e080715900331880a808080230013688420080090702188880188d8c880074023ab0001e0802ee7000d94806a0803707012480806220255c002a0803d91003d1880a80231e800f63f04b402ec0c219c00420807663001290801a080013908b52c800a080a5770003a8801801ad18001451a390002e30f8940024080016f080025f048a45003e07dd50004201eb440064,
  0x623ff4001e080036d0209b88018029868002cc8f110019c385338013408001a5080049301f1f1030c135d880264035930000a080017f08003e500bf7d000c0800a31001cbc8030080072700af1480ae080c51b0039d8803637f8e4003e81c4a0017a18b444007e024a700024027b78008a177824000408003a139780c800208052db00bb88803a071964002a2d48c0003c10ac8800ae080039708ba94810a0747c800100800419004128805a08004d50052bc83f6af92780194082d6fb00007080d6080c71b00872480420801a4d0024c08072080881f0001d4800c0800c6100680480120266a0001e0c323400960845c0d0001c8814c4d34a0001008006d3144d80802008059ed0004c0800a0801147085fa480447d41dc003618e6a8005408060f501cff08016080008901da9c800c080046900f81c80020803217000728805a0ab3dc001008018350014dc8020,
  0x4724400ce0816c91000988823408b562500007080601800013471fd0801608000a701905c80440803ff1000adc82a608060850008908090080015b01339081020240a4004008b511d00005480d884e70c006c08002b300b13c8048085f21f00003c802a0800be109b6a0800c08067c10002e881040803821014a40801220ad54002e02a840002a0800061080058f0345e50078080002f2846dc804a1d5a78003a01c0a4005c6f7d44004c08005950ec4b4802608013910d2268800420ed70007809cde0003c98173800c80800bc3021248822e080403f001a2c800a080006d080010d3ecad900ea082508700006c804a080006508ff00806408009a300637880b608f6ec0198083d3a90002cc8040080790100b304818e8cc80001060800761002124802a09912000c608002f5549aa4802615245800cc098650009619fcac003c0801345003acc80280aa011300000c8006080198100e1f0801808000258e50008006,
  0x800107218280801a08007bb5c9d74800408021b300a644801208006794d2020803e06f9ac000408002839939cc8192080011b0701e8803e08017e100e6248016762ab000b00832e3900037080a84281e0004c08000c13169688072022b84005a0806a8d00057081b014d390001e08003d700d1c480505ee764005201d7300014085a7ff00008880421592a4001e080a0ab0033e8801002d46800740a04600078a1a8b000222e77fc00428ac16800e6d99b1c000c080c0470004fc803c080082781fc94803008000b5b35894803c03d43c005804262404e80ff78400b2080051500a8f0825e16cb6c00380800265034aa4800a0823bb7000750801808017270359a0801e080165500cc5480500800c8301cf6c805e14434800500802947003658802840213800421209b4003e0800d2b02ef18801642152400aa08043eb0004b8801c08001cf027f608036,
  0x4fda000080800683035110802a022b440058080010f013fec806c080146b00192c809208001cd00a430803c708b480346037734012c237cb401880800223007c0c8024069794001c089148100006c80060800fd9001cc8802cb37100000c0800943003638803a02499c00a20d5cf0003e0208e4020808007d30337ec81389d1c34005a0800557080078d003d8100380802a830318d0800a0801b25006a2c8090080468d00a614802c3993340066090feb5000028800a02d744000e0805633001b98804e080008b01bf6481a40ea28402fa0322100060080032b0f16d0804e125d340042084bc7d00007080a60802267002544800c1ca4fc00060544e0008c08009d90390e880103e599800b008002d71483b880120239d402e0024c9c00f0145b84009008001cd00dac480660801ac90018d8802603e4940040100003db1fe94801e08537bf0002708048,
  0xb5165400ea0801ab1000a708016080036d02621480688d55b4007c1b8b14000c03f87c004a33089000fa08003fb0075cc8150af55dc00c6080062b23b47081040804adb005a888006080682d01928c806006908c00180817aef0009d480040810c8d0000fc80380208840046080042d0438d88044089856f000020817808003550050d08050589630002a0802831029b94807608003975d3ff081a608010a503028c80b808046010053dc8036080031312a0f880d4020f8000ea03eedc000608022ed009ce0800a08008dd6c3fcc8026430040005e07d79c0014022dd4004609b85000080800f4d00244080f40acae8013a0eda6400880823081000a2c819804a004012ecf0a4800cc3d94500010282a50003808002e30988a0814ec8898c01e80801393127aa4802e24f648003e0800971001d748070080a5350002dc80c81b26540046,
  0x80108703b004835608b76d900003882fe506d5402180805435001324807208ea8c500005880a80808cdd002608800a08038e3000fe4805c0800713004f0480040dece4005408003cb01196480aa043448004608179950011c480060933a89000030800e4c6fc4001cba38940044080d41500235c802a0800dfd020300800ccfc0e800462f2a0400306f3dbc002003f344008808006bb00324c8068085525b0000ac801c07e57c001e084539500034880122b5edc00320800c316cce2080ba0811f510008e480c60273a001064eecf4002608030ef00330880e208000ef08000fb0281ad000c2064e4001208006df080089f002bf9001e08001b7011fac801e05f4f000981d9a20005808846a300003080065fe4640012b2b9000050059620006a0859a9b00006c8018022dc4043408009a300a2a480660800c830032c8801c08001cd080028100a7710032105a3400046ea5340020,
  0x80017b018ca081f008009eb34f0808018080279b003d508008080ef930001c080300801d1b003520805801d13000180803d3300060080260811fc90014b480b40800f59321e3c806c03701c01aa02176000600271a00034080ecf500346880140801bc503a190805808000c708001bb25026100300800d3f76b6c0800c08005b3016e18800e080137b00273480b2083468b0005b880de0806b39000c548116081b101000ac080280800871068c1082a00800b5d00165082e80380a0011a089aa2700003c802608008f523afe08028026490001a02456c001208041e7031c78801e0b32c400164fe7b000c8080002f6d3b40804602b74c007e0804417000348802008007cf003d288048226ce800220801f670b3724803208001a30590c0800608004090364048004080269b00ce1c804829da7400020800ef9013108803c336920003c058be800480819fd3000808804e032854001c0800107015504805008000c5017a348040,
  0x27858002008003053d19d8801204b5b4001e0393280052080aeb9009c9c807a08005bf008e00802e278a6c007202fac0001a105c34003008039bb02e7cc800a2882e8001a0821fb30002fc803c0800f6b001ebc800601afe001b60820ec3000074805e381c78002a0573cc010a2ce9d001da084ec17000044805e080715d00b52082780803e110005f08238080045d023d00813a0fd904001e08059890069b0806a180da4000c0821b4b0005dc800e080033529e418803a0ebd94000c08068690144b48024081745f0015cc808408002e70241748002773a98004c1f99b0006206d7b400348690340020080077903ac6c805a4f9550003ac86ff4003e0800bdd0099408142080629b0109d48030090483d00002481880a45ac00720801a1100222883940498c0005a5b0c74006c080027708005d500bc4d00922c107000481286800090,
  0x40bad00028ad2da000441a6288001c0802429039720800c027588002ca5b030004665e2b40038081f0a300015481c208008e1089f30837c0801f0f031a58800608003fb0800463004045003608000d3080024b10db81004808002ab0428d0801e0800f2904017c81a4080683900737481b2080b609000278805208326cf000474800803e89c004201da50001815be60009a0bccac00600800f25442df481f460c44c000605b918001c07f980005c0800355016e888010080059904cd88802011ffc8001c08016c30040b080080a3d20000608012df02a52c8024089bfc00400cb274002408009ef00288c802008013d5004aa4806608009ad00fb48837608001eb06e58c805a02695800180925c8001a08005d105a9ec804608014e3010d8882c6aea5ec01a8080010f169b9c81443eb2240024081ab330006fc8006030570000e03a5c4000608a21550000288028,
  0x9ae68400060800f07001290802c0800e876e15a8802a02b484000608c8c47000028800a026a8400300800eb91e17c480cc086cf37000054800608001f73016e0801808007610061b0801a0803a63021a04800a08004bd213d08802c0809809006a30800608b0f400180d6b940106080039727f4c8819a0803b8100254c806cab00ec00780f3efc009c080b9cb0048d481b062497c0106080025f08006fd00892900200804223001c78801008da365000078801408002ab0334a0805466903800100801229025878808a081cb23000cb48020026e1c004e4718f8004602d75c002a08004b1296418817a08018130779c48138083d6270001a4800c0801d9f00077481640f3cbc005e08021fb00199881dc080008308e450c1c60fffe4003e0800119038048808a08000c1058ec480240800fd1094b5c81ce968a7000ae0800b47033d1c800a08003d7005a60803c0800d550bfb988006080010f0d9b84807808001df01b774803e,
  0x80114502b68c80f808081590001f4811a0801fb502711880a005512800380c47f8009c0800e3b36f3a081a2080003d103224802008027af0012ec800a080026b813408805408008dd00996080067bacec003c080013308003a1030aed004e080063d1ff380802601d984049c080243d0d21a480b608018d900157080a0080ba7d002250803031047000cc065958000e0800eb11533648036100001f5a2590801c0803d750589f880087a87d8005408013eb002a20802e08147b3001dac809008008ad01b84c8008185aec0012080061f025db0801e0cce9c0018052eac000a20000031000017cf2891401a082083100056c80060801e4d0125f0800a0802795001e0c80060813bd1000c3080da080038f080042d0101fd004c6846b40096200000744d73880361611cc00aa898178066a080176304e5ac80140800bdd00157c80460804291002fd080b608024f70084c482140821d670000cc803c080062f00b03480360593e8005a08083cb012f9c8054,
  0x979a80124080649f000330803804d4e0007008198830002408272021f6400be082e2530004e080660743c4022a0796c00024080109d00642881240857b270001b081460803f6500b34480720688c000c6d76d4c005e08031f70008888012a7fc7c00240843c630000cc805c08004fd00508c803c08000c108000df0538f500228526a800a8078b880008302398002a081ae51000a5480107fbb6400362c14080032328b7c0016081e29b00112880cc08002f9004c50801a0bdb84012c1b0d0c02feadcc58025a080078b0093a4830008c3fe9000014800c1bfd0400420831880040040878008a0800dfd010e3c80021efa40004c08005d50a672880540800133036a80803075d32000181056f0001a1dea84001608004a300bc10805c0816b83000b988004c87150002c2494b8001c093e40000c080392300a158801e,
  0x8000490c582083b408014330323e8814c080043f3ce720807e1015040004080023b00b184810a0800269253658802e0234fc001e0802ccf07f77080740801ec1000b18801c1c93b00032088ad4003608c3a150000408048080abc1001d9080107fcdd000140801d690052a880300aa78bf00000880de36392c00160816699001920801e08001010800607014d25001432addc0006082763b0003b0810080cdf00038047a400076083ab3500008480e60800c110049d882c80822ca500007881261a3cac00ae0827509000570800219a08c009608000d30a56e08012bddacc01060803e0500069080de082642f0002ac818c136aac002c3f6c44004238e540000617353c006c03da0c001202d4d800160807bfd000f6c8002080163901635880360803e57020e34800c09e178f000014801c9cbe5c000208000a31731f880220c2ab400147e9a6c004c080164f00855c80b6,
  0x800d03001954801e0800c77892228814208002d700f594805a0808551001f50806273538c01560800713044a40835a60d5bc024c0806dc100238c801c08082b50038c4800608002b300759080b0080024b02297080340ad8f80038031d48000a93161400780800649016f2c800c08227c9000b04806808131b3000164808a0800fd93cb5e880120805003000d848058080042d00a4f480ae313c08004e08001f303cf3c80080970b8100002c80480803fd3016e2c80c003c40c0028080321d02a984813e08011d700924085d608007519545dc804408005f3838294801e080a5a3008bd0809632046400340a31f4003807100c003a08004a30097988020081a6810002a8808a4cfd54003408006d9013164803c8608bc000e7c7378001c0819ecb000090805c08315eb0001288072080069d15fdb4809c08018fd00923c801808175e10000a4801008017cb00372c800e1210f0002201b3cc0056080187100ab208220,
  0x80018d05bbd8827e08246410005ec8030081b5570013c4807cb9b1dc009e0802b69014158801c0800bcf01b7b0802c03f0080004029070005c518c68003a0800d8d00f8f4801a1598b00028a210e00006081fc2700012c80981b2f2c002a081e25700139080dc8c00b8001a0805c75000dfc8166080032b0f4608806808004a39923788016080009d160ca4801e0e8920002605cdbc001c08ec7400020803a8700653881360806109002bec8060073bb403725d79380014080036d006c20815472fc18028e080152931b0848008080143b0010b48006022700002e054c240038020c74000a080062f00fd208012080029329d504808c08008dd00bfbc802a08000c1080044f0424f10066093a0c006a28f29000b007fe5000f408059ed0003a880020800335005294800a0ba6300014915b68000c081984f000310806608041f900fafc800a08000d30188708026,
  0xc05f2800b40776d0000e6effa4007e08002770d703880422541a4002885c8e40060080562f0212dc802c08002cf114a6c803608001f70c5ec080428f2dcc01780807de9001cd48020c01a2c005a080e08f00245880d2080352d00877c804c5f32ec015e0538a000ac08000c7071e0880e019db58001207067c0028080142f0581dc802a08017ff013e00800e080005308001bb52f14500ae19da2801183665e802283523f8005608003ad0a0474800a0800185103d58801212b01c000208aca0004606f1bc015c08007797d7bf483260805d0003a2aa1c400fc08005270051b4806c080bf6b0009fc8012080a1ed007ff88048080102b004b18801a08f774001e0d2e080018080109336bd6880f0469b880066480a54001c0800aed00921c80446902e4022e08001cf098c5081aea1a24c00b003ca0400462480b80078,
  0xcb284000a08062e9005c70800e0800515076d8c80220801c09007b30806e25264400700c654c00740807c930009ec833408002ab1d10b4801208005d1089100806e08010e7003c4480040beeb4002a01e768006e5e271c007c69ee8c000e1f6ac800d240735400b40805a9501f30c840e08007c307cd308018b14280001c0356280038080468b0009e8800603d244003a065358004808044bd036b58802608062dd01445c802808003df080049d00579d001e0800449015870802a03beec005408012af0027fc800c0800a6700468c806c049524001402516c005299b178000c08000d308001df08baa10048080aced00015080740800b1102c58880760801f9700237c80668987d0011a029c1c00de0801d9f005400801a0228940046329c400086199124002e9ed4c800842f42d0004804a64001c808033eb0195f0818e0b96e2d00000480be,
  0x801237013e90808c0486880094611eb00042030b7c01c408092cb00215c84002b263c00180a8153f00000c802c01c6ac002e08ee48900006080720806e3b00ab3c8014081bce3001a0c8012080012508002e3036f11000c1b9ea8000c0a8740008a5d755c00580800f530311dc804a022d78037e05bbac00040800bcf0109d48012080a0610003c0802a0805e6900aa94803e080d6c7001670803a080082925eef4800c0add3c008027808c002a0bc5300040a544100086d502bc006016c2c40036020ca800dc035be0021857b0300040067170009c076338002a02ac9c024e080064d00cc888046080c4550001a4826c019c1c000c6923440106046740007208001c900858c80060826677000b1080180cc8a0000e0525c40066687368004e0802f81000e8c80d8080049305093c80040838c410005348020,
  0x9f8b000e210a2d4002c7ad07c006a08001cf51edc08050a92220022808fbd53000010807899d42000160808fb90009e4804e08008530021d8801ebd843c00068f5290005c08006c501e028800a0233ac004a4275100148118860002a0217ec0042a36308008c082c3000040802aeb004ff88008089d5b3000038808243842c0056bca0f80178080048b018cd880420fb1e4017c08002570c130480dc01c2b4003e78e608000a082b4950002f48030081b11f000564800c378e4c01b80804f81012544839004091c00f6080007108003fb0c5a81005401f3a8001c08001c90685e08050020c0000426cc614002e08018d900dfe0800835b31000160805a5b00051c801808003d11b63b4801808006ad0d5a8c809264b6a0008e08002830059c4802aadb41002fa0681fc000608062db000ff080860cc09f3000004800a,
  0x8030bf001428812c080010f01860080f008000c108003a1023be1004808006110521d08134080006d184c288052044f9400444ae17400400e44ec000801efec00063e6c60001e08057a900b3bc8042080166f0417a080c45df138000ed515f4006a069ca8001446780000b208043cf00068480ae0800fb50018c0813e01ea8c066c50dcfc015ccaccbc001e034ae80008080071f792bd88018080060d014498801c7c4580006c080063d01b6488054292b00008c081707b0000f8800403d3e00002081403500085c801e02aee00054080f67f002728801e080148d012cf4800a1c87f800060da5d4000e32e1800036080096b43994c803402b14c0068bea2dc0018080236300c41c802a0806a8d0082288018164308002e1bf95400140800aa9002d8c80d608006f101cb4881d00801ec5001ac8837008018e5002ad8802c080048100f2e08138,
  0x1abcc00240802b1303050c801c080ff850008948054083027100086480301b38340036080317f00b7d881820827b030008fc804e01d13800400806ff5017bc880600800ed1142f68802408191cb000120800602790c0054080096b002d24808041885c002a4bf368002808002930f22688252080074504659c8092080017b00fe00806008000ad08000df02a1c1003a08008bd1f24a482ac080094f001fd481c21525b00044080051530c988803008011f50691e88024162440001008049e500f5a080801fcb200016080010704cf2c802c01a87c000608021c1019c30808208067e5000384800e080c9000580c144000660800a6304cf8c80140813d4001016704c000e08019cf0016908024549688002808000a71f58888002080d5310004048030096d0c000c08000b50895fc805a08005c9003bf8801c08024cb106530805c0805dd30029f881ae022c8c025816086c00e65643800094,
  0x849db4025e08055b103093881e60800da30655f4804801ab4c0052080013d080017b00e2c9006c08000970a22a0803c2c8368000203025c004c08074b700099c802c03f1cc003c0803ba50060c4805808001a53fbdfc804408f1c7900001480120809539000da08016d731240090080009d18c45c803c08013372f1b64804e080e17700234080445c4298000abdde54024c29982c0104080387106eca481b0082a4ed00010481b608001250325e8818a01a3dc001e080106900d84880620330a40016080011515a8a8802a0c64a4000608000df01b1988036c631d40026bc6360003a0802351003714800c6e2ca4000201b83000ba05835400121910c800166852cc000edc18f0002239582c00687d95f403a801f93402e6080007131524080540800137080015b022bd9001a30d0040012080050b02b2408004353a48001207c3bc002c,
  0x80033d08005db008ec1004c080d7ad005d4880020802359004ae480460808ce30082f8803208228950001848066080374f000cc8801e0807133011bcc803c0817585000344801c029f1c02884b57e402f008060f500061480460800071c91380800c03e0e800500800b6f173a288018865fe8000611d72400580805b0f006bac8020c27754004608003c72535908054080023b08002d703c19900ec080085fd3e6508060082fb19000190801c080082103f558800c18d08000020800f5b03551c8028020ab4004208f63b300001880201f3a38002a080629b00476c830014bc0c006602b498002808006d30f2da8803c066780002408002bd0331c880200801b59008908807808003595830b880160800ddb0188f48014539f5c007608001d300a488805016b18801fc080006736c4b0820a0800773bd7dc4806e69b540001608002330085bc80120803bad000e108008080136d0b99e080e20800e95008e74807e908ee00116,
  0x2aba38004e0345bc00d00800241009834801e080003508001a3156091000c01f24800140801ee30096508030080106920e5b0855e080134915eb3c808e051d9800744ec7d00004080083301f4b8801208000f103345c803e0802a73000b4880246e5f00000a4b6fcc00200c953c003a380dd8026603ecfc00220800a1300c6a8803808013450077f880423d0bbc01060813801002598800c080febd000150801e07e4a40012080006d0838508012021cb4004e081a1a9000210812209453c900001c804c11f03400ba08000df0b23e080bc28f978033a0271d400440823ced0000c4800a080653f0258d88006080085f39f72c801a0259580004084de9700003080b00a82b0002208145b7000a74803e039fd0002a082e2710003a4803a080d94f0007f8831808006c512367881220801db30019ac80342af0240012112c080012080eb31001914802010518400a2,
  0x1e4a80010080138b017958803c01d3d0000808752870000208048080022d25e130800408005d1029088803808004d5089288801808000c7020d388076085588f00020480660803f3700d1d080622e477401480802afb00198c814a08008f948271880200807f150024f8809c039d70002e08156d700258c82e4b4316c00f608098f500280080be2aa4f400180bdfb4000e08019ab08523880d608005ab003bac807408609a700002c80340802e79006d74804a080585d00d4788018022fe8017408017d5000af08076023a0c003c023c6400185dfbf400c001b99c004408005930189dc80060802a6500e078802a0800e21002d1480de964fb80262032a84001e080004f06b2c8803c08004c126dba0803007bc000066080269b07ce9c80604d0c3402180ec8fc00360d2b98000a8dcef4003e179eb8000c1813f000660e264c00460800d790095588008,
  0x2b702c005407c724015408043ed0040a480420800a21051510806607119c0134887564022808000670e4afc84082b9234002e08000613415e080c208000bf1607a48034064d64001208149c50038d0801e080524501784480380800f0b00136480520803ee700564080a808032d1087d50800c07915800480846780032080061700b0ec800608030cb002ac88048080011924c2c88040080033d007c08802c08006470c4970807c1c5438005a02dd8c0044146d74010c08b920100006c800c51a7ac000e062830002808000b3020e2081580c281006b22b1c64001a024148004c0800f170068408008769bd000060806cb3000cc48052080035f080036d01950100262b6f640048020c240058088d0cb00002480140805399000854800408005cf00aa1c804e0253c8009001a4a8000608002dd02c40c805013c6e4000a0e0e9800c8080122b0f0e388018,
  0x8120a9000270807e8178cc00685c1664005408083a7002f3c80600800dff0f6c44801608002e300dc50806c08162ef000f18808c1da16000f0023680009c4b0538001008027ef04ed68803210ef1400040be65c001809fb1c00486bcde40018080f9370006248078080135d0d2e7c80782fd89400300a53c1f00000c804e08000490375f0802a2073cc000c01b654003804b58c030a3936000038081eab1000830830001d2f0000a080f865004884801e025a400048080016702079080507837100010080133700b310800c0801b2300184880bc085d1310000a0800a201bc4008a080112d0bb27880a408000b596e9b0803403e988000e0801381004714805a080001d08005b314997900700820695001518800c01c740003c08056ad002d48803e0825d9300014c8028bd7854001808039bf006f3c80380806f0d000674815a460758005a0802ba30014dc8008,
  0x802eb1005f8080c4080013700f7088134093ff7f000010804808023a702d50080460323340122080006b08001c90b5f910052060eac00060801c8b001080806e0806c83005e048040080064102d144804808220c100006c8024334974001808000f10fe49c803208022bd0674d880c6071954000601c420005e03d41c01640802a1d00214482c8082c3dd000bf4826408000fb0206c4800246ffc0006c0805e07017938801008018c7135b58808c080b4130003108054080002bd4579882c81bd7b80006147c2400a2083f973000108802408521bd000060801859919000380801231003c4080100802dd309a6e08018045a50000c64165800629afcac0046530ec8000208003a1018c7c80180812af9000734800a0800239080028d017c410012080065b00339c805a080092bb6ebd8807a085b27100004c80f0080017f2b1c0c834e080042d00377880a80c4918025208002a107148c801c03e454003c0800295080045d01737d0012,
  0x800d8b0033a0827a0801ca504eaa480e608010e70013a0811e01a634005c4aa4fc005a08038b7001a18801e0800dd500cdb4801e0800f2500d4808076080ae9b001b84802a08004550800527006cc1000811de9000240800065080067f0326f900100800c0b05d408800c0800aa903c750801208210c700012c8014080250701d894802a022210003a142044001206a6c8006e322ff40066080013901c9d08462080a9c1002adc80460de48000842271d800441886f000060800b89035e04802e0802d3b01e738802408001b7156e40802665fa4c002e080006b2ab0888122245b3402e80808a0b00cc9480160805a110008e880625694dc0016ace4c8003608047e101236c803808b30f900006480040800e3511eca4809608021d7002b08805410c1700006a4ed6400501c33f4001c080017503a62c8012033f180096027e340026080be5d008db0804c08017c90014e8807e080103d002a6c800e,
  0x89f8cc002e0818d3d000eb8800690db8400321600580166081126900051c8060080024b02e974819a4e39e8001e08051a1025fc4801017acb40032023168003008015bb000a888078083d28300033880ac0800be9005a0080120800c070342e4802a080ef27004038802008004d5026588803408002e32bbd2080e007e92000e8080065535a7508050041870007801c0c0005e080aabf00024c81e61e967803cc080ced7000420810e08052eb00090c803c91cfa4005614e9600046059cac000e0800607042cf880301907a8007204a87c0004082830f00009c803c0e411400920804e67001ed080541dd0c800661f8f74004ea8acc000781f77d0003c182ac8000cd936400058080bc23000330800c080008308000c172e3b9008aa836cc000e314e1800484b3c58004e080078b26ba2c80fc0800449cee2a480220802027001aa08140,
  0x8dcb2800025b1b84001601d0e80078032aa802f4080636d002d60829a0801bc50027fc801269553800260f09ec0004020f7c002cc1bc140018080023901020480280800b510032c480080800af165a43c800a080125f393bb880aabefbf400402f2cbc0008086066d000044803c100004709e39c80347c6674009208351ad000050805484b758001202f45c00ee080146f001ba8815e080160f08e2ec83ea0c8c98006a6c46a4003e08007bb014bb88012097251300001c80360800125015c58805a0828337000094805208000e5b4d320806c01dd7800306aed980002121cb4002aab2c300040032c700006454134005a0800139080043f02e531007e08002832809ec80120b5a100050080055100a8d080b4080206300258880044c96200030080020b039a80806e08000df18fc7c84ae0834d6500076880600800d1f0f9a08800e0c2ef57000004803c,
  0x140480001807ea10000408009e30038e88050081497b0006c8804608012cd0d35fc83980809d5b00c42481b44025c4000c04403400aa0fbe2800d008011a11c70e8804803bcb800120802c59000714800e081c93300030880280804eaf000c78800c6086400012080585d00093c806e08008052603c0805205b8e400aa8a1558003c0802275000df0801ed0eebc007808019330015c48012080262902e880801ea2bbb4000c88f9c400f6039bc000120802ae302d6dc8096783af001a808005ab54c66082a80802e9300fc5080160552cc00aa08007c31052b080300939d8f000010803c065878001c0783c00168080116f000e1080680959e0003002ccc0001c080010d3333a880680803d97002de8803a0800f0d01d73c801e0803a67003348803e0800455075a34806a0800d8b003408826c0805e490082a080180d9330002408089ef000e3880300501c80190,
  0x4599c02d6023a900042080051b028704800885bfbc003015591400580879b40020116bc4001e069eb000040802f4d00f948803c0800455019110809608018fd00968482660802fd103b4c880461f5b34001a786868009c0800515006f40802a0800049080010f09b685004cb0d9cc002a08e80000800802e3f00e900807c407bc800326d9eec003a0800133099b10802618e924002409163c00121180a8006c0800d6900fbe0804801c2d003ac132eb8006c080303b002ee0800802ee7000400800c31002310804817c4c0003808001070194b081a802460000420808441000ec48306082a96b000090810a12c8840076080017f080033505bc51001411985800040cc840005c022238001008031ff000e88802c086870001ca2d00800080800e170111e88036474aac016608500bf0001b081321656cc0056,
  0x80153d01333880140801ec50060d08010080002905c2b0803e039304000a08000f101a4608024bc3bc8002c08047e101b68080165da5e4009008006d3367d94800c0800d8705f8d4803c0804799005244802090638c001608006a39182b88030080041b0a2a38806206827c004008012c102e8848026080741500083880481ca7b8008a08010910946cc81c2d86920001008007c307b600805a039b4c000e0812bd10001d0843e47db74006602528802ee08016cf01cbc480124af8d8000408019ed00a0e080a808005d154e610805a0805dc700099c8030030c0c000c08007bb7193dc802a08001750d30b080c60d59e4002cce528c006ab20bd8002a08002f90518f4806c0804a39027ccc8050082b9b50004c4801603306000aa02aa7c008a7183d80130840258006c0882b370000c0803e0d0f3c008a080413f008ef08066080ea89005fec80120615400262,
  0x20130000540805975000dc881c26aa36400ce075d5800b40809f6100439080bea5c87c00300aabd400388ad40c006a089f10001a08b9ac010809a8dc016c22263c000203e8f000400804b0d0359708006051c84000821c73400424bcb5000580800de72a3fc08078080ca4b00027080a8080136d1cbd8080140389c800660802b3300840480a08f9de400c008004c11185e4801e08000e5034fb08062709ea40088148794009c0802a1d0017948032080135d00f620800603d004000a080058f61da0081b808001c10b5a90805e080003d471a14829008000b508000df0aa5dd004e2112c80016080026b073f8c802a081fd5f000498806008032630196c8800e080055707838c801605f7f00042080674500657c80da0801ef704d01881189f9cd8025408008e12105808076b1beec00da6339e000160859179000144809e0803e2305d7788040,
  0x82e1150001b8804008002ef013cc880d20930397000024806002a9cc01380800940044095f1cf000014800c08077f9003a7c802839a95c00a8100006792b04480aa0800cb30164e080401678e0002601cd9c0024082b4b900016c8006080018d015c8080d20800905281a74810805a7840064028b840110d7d7dc01a804665c02d843f004004e0af168002a081067500106c801008053410073a48024080094d00627c805aaef25800cc080009d043a40c15008003710067e0804e08002690576cc81be08571550000b880160800e0912555c8008080092b023fa4802a04c388000a08016c30024cc804e0fdd28002c0b735000b4910fd80048080ba2b0004a880120800481111cec802a02a880004c06cc78015c080002b08000ef05acf10002080a17500017c826a0e394800600800139033868812a0801619001ee4801a0800d0f005e90804c08008bf0032e880060396840036,
  0xa6a0b8001808000b3080014b21a5d9002408049df001ef0807808202570003c08030a636200038160db0002e03b5ec01f4238bec039c3f4ffc01b60803e11000f88800a08010510bf6f4809c401cac003208037a9035cd8804637a544002aca7da8009e295afc0010080021d00ed0c800608021e5012b10805408001f7080038b01e2b9002c0800a5705a590801608004c1093f6c80a46d78dc0030020dd400602ea494000a0803e5700de18801e0800d030f38c4818087c9fc007a081196f002108805e095190700000c8392080061f00a91880f008085e1000878825e17e0f40028086bbc0002338678000ad46ebc00180822a2f0000e48006080008b2a6f48809610f374003c0800aa99094bc811a2f04c0014c08000678b9a388054081ba01000100808ed55bec001801b174004a08014710235608042082f9e300016c8022032e0801ee078704017a,
  0x80009d2725b0805404c7b8005008076330004b884206c76a8004c080831b001a1082ba090539b000044812002303c005a088eaff0000c880704bef58002008007e1016868807c0800427006930806052b4b0006e02398400360f6a580028080480100988880060832d590002648032080ab190001788010080015b0800161235849004e07d2a40024cd09d4006c08741400b60801ebb0455c08088123bd0000cb118d8029a082501b0007d4802a98d6900014280d48002a08003a1033c4480882b8b6402e82a225c0258080016701c86c80e4080020ba101e4800e01da2000280801c990d9050802603d6c4001e08000e93a6e588096080e1890003f480480800e59002e1c801e038150004c0804f630004388032080016108003cb01f8c5001e080151702df28800c080152501dc0080ba080ab71003d6c800c0de04400540428d400be2221b000080ceb40010c,
  0x8001eb007be880700814aad0003d8802602ac740012432908000408027c1090f9080200801f99106cd081006eac3000ea080e94b00024c811601c67000e401a5b8001e019b04000a08000b508001011eccd90036046e6c0006080064942efa08018080a855000e70801808297050006c0800e0806efb01226c8034089ab8b0000e4800e080010d025d6080ba0803b1100041c80c4080042700380480120800a1f445f8081aa2ee63c011c08051f70014d480f60669e8011e5191a400c6083e3f30000c0801e0801c27000c2480e0080474d00f164806008008db0068cc81f011687401940800ce5001924800a08026650050888002069dac007c084007500009c800828e2740016080025702e2f080420802159007c74806608002a10800347006121003e080163901c6cc80120325c0005a578c14007e387c10003601d554001e1158f8003a14321400181370ac0036082ef070005b880b4,
  0x54d63001060464ac00d80810c9f000294800809346c00707b645c003008021dd03d9ec803e27224800d208001fd042fa4820203a680004208011fb009c548032080016f012d18810c0803e33000480801a12a894000a081714d0001f880620800ac1004ff480060806d6100059881180800fbb391ff880320800b110b288c800608022e100e4888256080ce99002a2480440800d010019b48142080062b054930803804fca002020239ac00920800c25038b7880283b4bb801280801d9f06c3f880400277c800380801163005ab880120800233007604801c0803aeb0004ec8018082bad1000b948096080103d3ea6308024076548003604a7240068024eec00100209340042080091d5993b880983cf5d8003402e8f000fe1963cc007e0e3fc80148b5486801ca08be5c04e008000ef08002dd0189bd00040805551010e9c80240800a310027b4801e08007eb1a2a288020,
  0x8009850109b082ee107ae400ec078a7c001e0802969001300805e08001150833ac8156080108701b828806204c7bc003c9eddf4005a0bc678003603b26c00280800679071ea480200809d3100331c807802b87401f20800065028658807e08084af000c7c81247d4aec0032c8eb50003408340d90003a8800858e5a8000a08181b10003848054080038b004cd480ea09a230300001880ea2ae57402d80800bfb0172dc803469890400a803195c0014c6adcc0022080d6d9000180804a0807195007c94816e0800d130459d0804220a90400120800727094478802e399594000607170000082ec33000060800f0d01a08c806a080006d02e950808c0801b55017408810808135a90000b880066bdfdc00e408001df2b19a480d208000650af5b0808e0803b53000d5c80780800a1300201c801e080ab9d000ac8801202a08400b6037028005e022c140116,
  0x3cbd000720d91940020091c9402ac0ae4f40096080013708001cd071289003a080009701b90c801a81908000400966000002081638b0005a480760801343081f90800c0b2a280182192cc40028094f5c004a1c9c900262183dd4006225a1880034062be000127c4c94006c080d3c90006cc803016f3ec00020346c0006c3f21e803ba08137e7000d9c80ba82a80000de080d837000e74804e080d62d0003f8802e0803e11000e7c804e080a4b90002108012080063d34397480800827b290000d480160cbca0000208166850015bc802a080675b0013b880e4080018d00d940800a080017f080046900a0d5004e081fc99000a50808a11b374006808013d90044ec82aa05b128003008001d300d398801228c6d400025ac59000160bb68c00c608022b70105d8805a080ba79000144802408002dd03fccc801a081cded00068880120856663000124806a,
  0x8000bf025ddc80020a828cf000008806a0a7430100000c8078081fb310000fc805601e3f800403f769800140841a00004098ef8007a1f2a1c000a69c8700086091cf7100003480362457c8003091df48001c08001eb0537c080240802e9d0325f880060acd6400120800029080010d6ebc09002c0800f2552c6d080784d6f800088ae56d000500805449000970803c04d318009608037f705dd4c800408002f508005d1007a3501a4050cdc006608002ef080046300edf1016208003370224f48330080eac5000a4480b00816d27000104800c1dec9c00161dbcc8005010ac08003a3aca4c00e408001cf00ce048276069780004408005db079148800664efac00100800ce515e1cc8008080070909ed74802a08005b301d94880340803bff05a300806260953c008a080cd49000188805219f4c4000216b580007e081245b002f5c80de08000710488c88048080388f0008188034,
  0x611ad4001c6cfaec00248223fc001261105800140804e350164808066019f6c00b408198830001b4824003082c017e0801a7b00a890800608006c5003a4480360800b51001ed88020051d180022082db050001ec81c20801525002cd08492080055d02eefc8014080febd00070c801608016bd2b7c58803608004d5049a64801a59b9880052a79a9c006208008715d51b080340800ec300a7e8805601e544000649b1d0001e08ac0400220800191040f50800c08001af00dea880320b264c00483d943c0024080033b01460c800a08455930002b8805c06f1d000280808d0b0038408246083a8400146be024000c0800313aa884480424e5750001608005fb340e0c8002586640003c08054f70066b8802e767d84060e08005955d89f0800a080177701f89c8014350d7c002a080826f010ac0803a0801d350077c4808a080900d000ee880c808099850014f88016,
  0x804db302a1fc808a0800bb90049908036d0cf9c0028080006d48fad480083b2bbc00340801f4b069bc4805008083d7001bf4803028099c004008008bf0117cc80080d718c03ca08001070228788398080e135000ec8804c089250007e08ebb2f000024801a0800527c324e0804e44905c00100802c930006248006039be800ae0800ae5013d7c8206080038f1c0b70800c0800b9b005a08800a08143470026dc80240812c470030fc803c0800851b492f4800e08011a506aeb8804008002dd3c7f38808642100c0016b41dd0003808004810229c0806c080f6df0001d8800a0807c190019a4801a080f5170002608022080021d080ae4808c080e8e5002c8c80523b51a001f8080002f0bc97083e60800cfb00163c83d20801b6b0017c0800a08002cf007044808c020864009a08008dd01eba080060818e9b0010a4801e083f337000438800e5e5554000accbc280050080011b042e1880540801db30072e0802808c9f5b0000308002,
  0x6ae018001e08000830b0634804208026350008e8800808128dd0032088046357b1c001e0809ded001f50806808015cd0a35e08010063c00001a033de40058a5ec9400960801a03000cf08038061d8001c60800883032f94803808036110046e480060800a13070ec88018080152900245880360802e2500989c8052080ebed00010880cc8114a000420fbeec00923165c800160801f91009384807e152f10002408000890d01288038b86988027a730f5c026a174a5000600803aa504f59082d60816da70000cc806e6917d80006593abc000c07bba4005a3d363000a8d96ca00018090b653000010804c248da800145ee11000540b87f8005ed5354c001a080247f0a0ce8803c0e296000240538b8004e0ea43c0024082c68f000b5c8004082cf450002c4801a08027c1003ad880467857fc000608328bd0001e0806e,
  0x807939000bd0805a062574002408027170104dc804a08031ed0008e08042338a740012b16d28000c082ce490000a0800c0800599477bf8801e07b3c4001e39973000b2080006d066d8c80440802a2f005f5c804c0a71d3500000c800608005290861008104080064d048ff8804e15146c00a003fdbc03120805b1f000558840208001751f926c804831e1bc0014019a6c000a866e68003008005110810d8805c08013490172908088058e0000b64a25f4003008008bf095fa480280800d8501c1dc80423b2020002608008cb00271480062f7008000426a9000044080005908003fb0b1879001e08003734f225c8004086357b00002480682bbe2c012c01d6cc0036419ae000a6080074ba6e774800210ddd0003c02c7b8006c080085f01580080902bb260020a0677fc05c40803f3d00607c80161c0338000808003010800355007cd9002893e1a80018,
  0x8062d7000640801216dc5400420804483001eb8805408001010250f080ae6d46cc00ba0801ad50008e0806a3deeac0074107d7c054008018df0b3384800608000ad08002390655190066095944300001c800c2b3c04007c0800ffb1932e480c808000b508000c11a65f50088081e9110008648080d3564c00100801697001164800c08dedc000e0f8a0800d0196de8002a031dc4001244bcb00012083dbdd0000b4800c028a4c004248b85000060800419096f2480780801a51072ce4800e083c68018c03550000ee0800a933a0d34808a1800007a30c5080b4080754d0007088072080f06700024c8036584718000e301d5400240800e87002e3c80fa080002f08002a51d6d0100d408002f90287f8819c1066e0026c0800527085108804608009c70298bc80260987b000360800fd908bd84804c08089b30061448044080020b00f7848028225504024e2d20d8008208066310022448042,
  0xd912800021db744005e08695f30000a880360e95ec0048080079d014334809008003050091ec801805f184003c08c5f0500006c800c02358c00540805a8500066c801208002ab0189f0803c0a3c98000208005cf008f3c808a0c0be000be080161b0ed1a48006059a780002080c0ef002ddc80300800a5702020c803468121c000208003cb0229b880161c3e2400260411d008e608070790007bc810e08007130063d8802608002650de9c480880804be3000a5c801408063710104fc802808014e70024b4801201e9f00074cbfe28008e04a31c001209a0c8002408143cb0009c0801208002e74b321c801408188cf00059c80061929c8001006ec88001e07f644001e60c870005008128e30004d0807c083e3ef000198802c511ca000c629c5fc00541b1a8c000a15e238003608000c520ccdc807e0801039003210802c0fee58000c,
  0x80477d001404801808059990016ec802a027ab00020080036d104650800c03bab8000468325000540800c5f0058f88020882b08002e080005923ab7c8020081604b00047c80640ba1a4006008042d3000a2c803609cc3ff000018805a5ad6140026080009d068858801218f14c0034073c4401622cfec800b4a78560002408011a70018d8814c080028d026c808052170b2c007e0804d59004ce082c654946c039a03c6600006080188503d704800c27df44002c0377d4001c08002dd01c77c8032123f28002408634d300004080240803a67021668805e25fb3c001e08001070415808002039cc400360ba6b0000608044d700733c8036080011b198fb8801e0800b3f01450c80644392cc003c080009d2f7dec81a0080138700745480c00804997023f0c82f40834447000814834808000b3029e0c801008285c10001d48006080348105caa880188d71b80018,
  0x800b8900187880785c3e68006808003d1069628801009bec8000603101400260800fd9001490801e325f940064442b2400060676200020081741d0015e0809608006d301294480820808b91000690819819d580001a08001a502dd94801e08031f7001a30800a080037307305c804e4306e002ee08001a3080028d01265503fcda2cd4002a1fc068003208013ff0011a4809408000132188bc80480801f6705b38c803808011c3013aec8012211af80042080219707589c80360b0618000a0802e970008f4802c085139b0002d4800608002bd65aee0804c068328002c4f3450000c0801421001838806608017630b6444800608017330115408016028b54003c0802275046cbc81b8028c1c00b801dea400b008014590014148654080dd7d00085c80a20800043080051b0364110096132b3c00285dc174001eb3d258000808005810067e8802808004bd14bba8800886c318006a,
  0x1e7a4003602329800ae0804d0502a00c80920802e0700b3a880540a326c1000010844808003550042c080140f6b48002a0800265053584802210938002c6033434001c0533dc008cbd334c0052080952d000c0080125f3d9c001a0a7548007e090bcc0036029ec0002e4d2af40044080c31100124480100809b2f00339c802408001c90747b4803052563c003c084d4250002ac805a3686280038080013d08002410b91290048080024b080056500d31900520800f2913d5a4800801dfec00b2081d003000090801a080819b0121f482b20915580166080b3c50012cc80080810d630000dc804008001cd08002a10113f5001416ab24001c3a20540308021b3c02500800e750d99a480120802db5029bc8800c09cf900026278a8c00900b71e4000a0800c91001650800608004a900366c80200804a7d001a54801e01cb88008ed5fa2c0012080069d27a6c88030,
  0xa49ed80064080136d015c90800208044fb0057bc80c044f34400060803dc90036a0804008038710056a08014229bc8003008062510004d88058798348001a09d3eb700001c80760800445027a6880084509e8002a01feac0006081a8e10002388016080098f009894806208006a108007e1002489000a087c8a9000024804a08007ed00b980804260a75400640829729000084808616da98017e09493a500002480a401c13c02f40801597001094804e080006d08002830abaa102d603d01c00d209b1a95000010804c04ed08005a5f5c8c003802641c001c22e3fc008418dcec0032082d56f000370803a127c5c000c39c9fc003e0a2d48002e0d214400ae080002f0800059095a91006608007ebbba9ac800e2cc30800280c847800180801855015f4880120803ff100362480661e54a80024bacdb0002c08007bb0d0828802e080146b295d0480420800409007d58805a,
  0x878b8700012c8018080055d02f6f480e002b58c005a5e6648002a081102d003bec80960910aef00002880040802c810055b0804e05ddd4003808367030007c480040800cb500e87481ce0226e0001e24c51c00088030fc000a08018ad1bed0080140800eb7103988808e04295400380800871009efc8028080e8eb000564808a026ad800140801d9f00e440808408002ab1b1a98801ed67324001e08096cb0085c080940de7080038082a347000058808808004c10061088044080329f00e27080a294960c014a05e088026203f0fc00aa01ca200144080027700924880642052f0008a50c58c007a264de80064080005908000c525ef01003601a4540042085661500003080920e3b84000c0766b4001e3a2e48002ebb206c00742f490400120807ef7006970800626914c00be17c95801ec08019cf04d490837e02ed1c000e,
  0x1f6440014080079d0028dc81200c29e4007ed9805800a00800a750021d881b208059d10069bc803c869d8c000a080f8f90002b8801863ceb8006e0804f4901822481c008014b10381e4811008012af0027dc80060805c0f000400813c08043e1032ec88014080025f00cfa0801c0800d1f0110b8803c080048114b6b080240806485002568801e0800fd3001314802a27fc1800a40be25002bc08002a101ec78806208036af011104804c080e6f3000dbc812c3ec214001e180000d6fba4880ae08000d3080016101fdf5001a08547c3000328805408642050000b080469c1e6c002a02d510000e06b4c40082080071f05c7f08066080059308005cb003c3d002613cbe8000408372b90000908038091ca000900349c00132026ccc001614c4900020113c50001e080365906bf2c80d808014bd192d6c80160801597092dd880c2247fe4014a01b140022c0816009001d88833201a7440124,
  0x80032901038080c8080684b0008f080180785c00034080f079002238800c08038e10039c080960804e2b00132c80f208aef000040800c61047178801e080ceed000a44800e07c4f000280800af1065880805c0da008045a01fe9c003608011831689488008cda078006408000c51012b08108080249b00084080f608033830006cc809808014211f68c4801c28008c0026c320e000062f54440006080653f007648803c02837000906d0550004204d1ac007804fb64001c0805d3d00b63480ce0368c8000a080a9c100206481440803653018a5c802c08013af0d0474804e08058730021e8808e32439c005008ed3010000348148,
]

theorem S0 : RSFrame.seg 52065051000000 52065051998020 0x410400000110500114000114100000414410014410104104004104114105115005145411555405155554514154515555151555455514455514555544555554555154555114155514554515544555514541504515115555505555515515555555555551155555555555515555555544555555555554555555555555555555555555555554555555115155555555554555555554515555515555554555555511555555555555555555555555555555555554555554555555514555555555555555555555555555515555555555555555555515515555555555555555555555545555554555555555555545555154555555555555554555555515555555555555545554555555555555555555555555555554554555555555555555555555555555554555555555555555555515555555555555555555555555555555555555555555555555555554555555515555555555554555555555555555555515555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065050991808 0x0 D0 7533 = true := by decide +kernel

theorem F : RSFrame.finOK 52065051000000 52065052000000 52065051998020 0x410400000110500114000114100000414410014410104104004104114105115005145411555405155554514154515555151555455514455514555544555554555154555114155514554515544555514541504515115555505555515515555555555551155555555555515555555544555555555554555555555555555555555555555554555555115155555555554555555554515555515555554555555511555555555555555555555555555555555554555554555555514555555555555555555555555555515555555555555555555515515555555555555555555555545555554555555555555545555154555555555555554555555515555555555555545554555555555555555555555555555554554555555555555555555555555555554555555555555555555515555555555555555555555555555555555555555555555555555554555555515555555555554555555555555555555515555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065051 * 1000000 ≤ n → n < 52065052 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065051000000 52065050991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065051 <= b) (hhi : b < 52065052) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065051 52065052 RSData.cov b hb hlo hhi
