-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999666
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:35:54.942249+00:00
-- url     : https://prove2.me/submissions/dd7b8320-1150-4e15-adcb-122b61a04367

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999666. Every even n in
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
  0x18f7e000020dfd6c006062716c000a290d4800020dd284001c0835f950000cc801e06c090000270af44000a07f1e8003c0800025080013708f701002c0242d800600682b8000c01e610000a082caef000804802408d3cdb000024800e4f5428001c0b09a00068083b075000610800408011f502b06880560800925089c5480ea082d7cd00092881f0081da3b000b5883120802c39033234828408530870003448006080085d0046f08004351738009008000c503cc78801a0bc45c00188f2a5c00040b87640014080011b3d2c74802e0832cc30000a88090166cf800988b01380018053f08004c0802b6f01b1808042080016f038e8c804a02684800184f70f80046089a3ed000054804830ab24000c200001312c6b4801a0dea1000240803d03002498800a081707700138c800e215b7800b408003df0d373080a0b5b0f0155c,
  0x800503181348803ccf2dd0004e08001750800191051f5d007803b8cc001808029a1000584801e04d458002a5d0d3400c6080808f000958800c213a60002208000a7015c3c800217ba38003606bf0c004c6ebaf4014c080f82100554c802e42d02000d2347ebc001a031118009a086d2d90000548054080015d01245c83685d1cac011e080009d08003df039c6100aa080064103f2b4805274cdd800387c86080004394890005a0802d890061ec80062062b0001a08ccec00240804ab1004754800a4336e0008a08006bbaa0724800608001af06f60080181f3a700006080045d0118bc80ce0803d0d004a38804e167a9400100d887c00140801f7500670480065991380090080006b08001335052b9007e7d201c000c1a93540048080152b00820c8012080f21d0004f0803008003d7005d70802208004cd0163a4851203c968044808000df08004cf0337c9000c,
  0x3f02800240800199015500801008071fb0010208062080076102ef0c800a080013900d428800808001f300ad98801c08a6c0011063cd60001808af50001c1d317800740a600d700001080280800d87007e0080660803e87001af4808c177f8c037c025b6c046a08007514854708078081f141000260801016e3c000206e8700001c07fb18004a080116f3487c4801208112ed0001908022084131d000114804e0e3910000c0e434800420a9bb4000808db540024afb68c000608001250ff73080460eb80c003e08cceb9000058803a0800e8f0f24cc802608017d5002bb881ae055134027c0e55e4000808003d718049480420803d37002380800409fa777000018802008002f90daa28809a0800ef90aa34c807a0816a95000730817208001cf0103748228080e017000b3480080f5adc001201bad80028080078b85bd38807a080800f009c7c80e8080c3710001448026,
  0x168838037e621e74001008013c3001a94801ab94cb800762dc8ac002c0909f6700002c828805a85c0096b76f880022080443b00894c808a0800dcd028a108002082df830000948028080026907a2bc804208023d50197588012080612d00939c802a0803c1100096080b610f24c001e0800463298598808208401e30001ec802623bce800580800985a2f31880364912bc000c0800071080015b1f15a50012778a1000780802c59004da08012080045d0053ac802a0807e9b00073880140804f7500520080b201b3b40096299730002c076a18013608002f900b214804a0840cd30004e880c0023fc800280b5158004a084f525000034800a080a4e10007e08060081452b0014a0801e080061701d39483660610f800860800bb7009cec8226080048105dd80819a92f1a4002208017ff01c12880200800d01004088803408003ad08003d100a921001e0c54b4000619645800028fd5cc0066,
  0x424840048080019100e1dc801e08192010005c88036446c140046080a2230007e080680a343ef00001080d81c6b20007e03139400522e59c000ba083316100005480fcb08074032003b4ac000c0569e400420a27b8001e0800e871ac23480f6080023b054b90806ca5600801a201dd6c01a60803841004fa8806a08091330045b480180805c0b000eac80442ad4ec002208006d912796880065a10a400020497d8006a03f7d4000c3e943c000e08004c7005480804e0f5cb4002a0800f6721841080d8080cfb3000e6080160992ac015008322a50007a4808c08068690069a480e80801e8f01217480e6080017f0986208148080349d000450805a0825b290001ec80de080015100df20800c1c20a8002008024cb00911880640802329012e40805a0800593279024800e051e9000180800a9f009d40803c29d058009c0801d3f0772708078361ea00024,
  0xcdee340066ad3370001a08000b301a0bc801807ef8c0006081640300016080180800e1d0075b0802e0c95c4001402a96400a2080170f003ef8803a08407930003cc808c0805e130004e481d8288da40126082a4c1000060807206cf2400480800125031d1c802608027af002d20803c100e08005a090aac002ea5d33800a8080124700349880c6080047f1c4f1c80a803728400020801ad5012fe880cc08001d3021fd08004091b537000048805640b1c400305a142c003c093ee4001204fba000220802e5b00093c801408019cf000b9c804c0308f4006c030aec0074080637701357c810c09a1ac00f20a60a001500574400304080024108004c700edd900420831cdf0002f4804a0800a9300fda0828c0455e8003c080048b00a59080245f61a8004e08000a72d1fec800c9db3cc001e0800c07003a988062173c54000a6e2b00006e,
  0x804c7f00b8d08198380b60003075094001a208004cfcbbd04802a03220800260802665063f64802e080238f09c780804e8c2af40002080013936c0a0801c080059f0ea1388006080618b00042c805c080001d165d3c8034080ee7b000d44801e27cfc0005c080ac570009f880420800de70bbd3c810c080116902af3c819e034fb000800801e4f00325080b8080385f00114080500815661001c60806a08d523900003c80500956b40054cd55e4008a075a90001c080011b11302880b408002572b8f908030663b100032083474500025c8036080300d017ea0800ab1a05c0098081034900041c807c08009557721dc86ec0512fc003a0800a7fa89078801a1786c4001cd058ac00260800bb7a7062080460fa2e4001208bc9b9000090800e14168c001e3e18d800160811be7000714800e0952d0000a08066b500447c802a0800925004998804a21e7d400be081ab010005e8807e,
  0x185b8001280d679002da08013d906b904805408006c50029ac801a080008908003ad0614e1000c835b98001c06c750002c04e178005a485ec4007c0851a3300035480367550a0000c8043a80074080025173bc2080540805fcf0045088118080119b0079f880fe198cc4001608046cf03cd20800c0801b4f007a88803808040f90037e880040800509622d1081405ebfb0001c082808d000078804401dcf000543f43e8010208001f7015554808a08015c100df90816c0b3c580060080ada1001d288006292f2c0210081daf70000fc8026d7b7c00012080013d080017b02848d001008005cf0119648042c57fd800e42977b00020080010f015950800c0cc4b8008804b0480068080dc490004a880c4080c6970025b08398035140007e9fde8c0010081985f00065480800986ec0016205008009e08f88400160800fa30e5290802a08005571a5bfc80b6,
  0x80121d06aaac800c08016e100a9bc80180803275003954801e080460302af18805601a3d4001e086de1700011080100803e23008070806e080803f0001f4800a0800011080007f37fc81002cb1fef8000a0e358c0006815cb80002081f99f000584804c7ebb8c000208031090476f8801c0800b7b0163b08038041bc0002e0810c4f003e94801808000491c533c806008001c90bd7a48012080040f065670804808002390828c0803e02bc4c008847e5e4002a0837e110005a081f20801a7b07b65481460810b13000350811e045984000e0800833083938806a080127d00279c80720800a57a277a0812601f23c003216caf000a6080092508eefc822202c2e00014641b58003a0800101013b0c80189b406c0098b9036c001e0a647e5000008803c650b7000240439b8001e3ece34005e4d235000da080503f00083c808859f4e40036080003b046e00801a081895f0002b480a6,
  0x809025006284804e0804a81003740800608026c3037d14807e1f41b8001c08000a302dd80804202deac001a08065570006b8800c5a6550000608036b9000f5c8090669b2400460805aa900109880780805435000498825a0ea88c009a08019fd246ea086624f07240016028110009c0800427041e3880322eb79c000a080070900d980802c0800a9f0044a8801c6edc9000084eaca0001cb6cb080042080013908005a700c26500082db014001c08001af07fb0c80263f0c100034081fef7000078803c1fb990003008006a306b1908002719a4400040802735000abc800608003f13377288018084e88f0003d880c20f1d3c009c19d5e4000608000430800139093bc100160aee1c001208076030098d0805a08021af00d1c483aa8c8bf8004012376800620800a671b202480960800fd356bd7884a405e610002a5b516c0034080013d1eae54802a0800257019c208012,
  0x80d4b10054e0804c1417f800f8080059902ebb8802808b15800d804b7980086082603b0000c480c430105c0228541c44021003c804038a01ecc0000e08002693b146c80040800b93001fec803208396310002c880a00805f470010c8800c0813c790002a0801a248a74000c023944002e0800d8b140c88801409d7e6500001080180806c8f009b60801c080005305e7b8806e13c7840036080b1190031a080460809e5100953480bc0814ac100039480100805d5500108c8014765a54000c080109300cbd4801e080038f06b6c0803008010a344c9208042084125500016c80880821da50005dc81100b88b4f00000481a2080395b00ceb8806801edd8002430ccd000a8080174110840080480800b510025d080dc08002f90061f880cc08001df07b060811408004690177788044081e90005a08051970002ec802a0801d7d13e45880b208047390306fc80a456d6ac00100802c5702f8ec800c9923ac0014,
  0x800295216edc80b008024f700105480122fb618002408fdd000a808091990022a08028084516f000270801e0270cc0008360664003a132b700096083af2d000144808c0c946a100000480dc08027c10008948122080267b07f75082040802b7b0013788018023d6800041000097116a908066080079d01af94801809b43c00180829f4b00042c8012080189b0120c0801408066d1007c88800a08000e9044bec800c23c5a4003813e1fc00460f1e9001dc248e5800100e1e88001e0801a51000a8c802a5efb48000808005f312a31885be080b7c100260c800c0800af10d538c8166080855100acf88008080028100b968803602011c00300806e17007e2c806408033730005dc800e3bf2a800100828d51000ac880440804dd7020bf0804006a890002008001f74b8990802e1122cc000808039dd000e54802e080259d0023b8804e0a539f900000c802401e71400240803599058344800e,
  0x80051500610880204da7b800460800a390537fc80b008012fd00d234800638f140000a057f0c002cae9b4400520800dd309cdb0801e41bbe4005a080004306b940802a0817eff000234800801eba4003c0802f7d007b3480d0584ff400b6343618002816b9a8000e178844001e080654d0087d08088080006b08000e930e3a1020c080067904b2688094080e8db007020803008029f301ab80803222561400761fd910018608009fd001ecc81942df4b400ee080bb6900aaa0815c1067e8001aa0f694007e08005c91faf18801601af1c003e0812323000a30812a0800cc7006fe4805003cb8c00060a49907000010800c0804357000578809a0805135000594801408002f506274480900801f39002b04802ec91c20021208068bd0034cc807c080158f0a9044807e1031b8004288ca34001203a9e0005c080481d020d28806c30835000840da13801c6,
  0x2548400f40804937000f8480141b7334002459ec9c0012029260000c0805d6d00d8c8802e08037f7003ad4802a08398cb000048800208003710d133c8030080fabd000cc4801e07f298001e08015650196dc80586a1ea4001208001b708001fd03b5c900200b11e800529ee68c002a08003350061b0801208009351ac3c4804e0800c25263310801e08000c586c964809002c8ec00780803b11002b8c80621a9f20007008052bb00990080d20805b7900a9148026081b4cd0001d082740813c97001f68821e0ffd2401fc0800409bab01c80181153ec00500808447005954804201e3200054081cfd30018c8801c02f7c0004e0801b2300713480360801039037b488008080325d004c48802e080016f039dbc80060801529002340800e0800509003ab4801808212cf00018480123ca73000d008023e3026a308348120420028a1d86c400461cda00001407aa38006a08041590003b48006,
  0xa7232c001a8ed3480016153d2c004ed7d840003c4829e80086099e2c003a0886dcd0000a8801a588854001e08015b513a008803c0a7720002408002690800305024969003003330800420800cbb01089480180801645004294807003420c002609e80210000088052054abc006c080047f0038c480600809c01000b64806e08d08c5000040845a089fcad000024802a822108028e45f4140038082c41d00055c800608032630134208004081f23d00040880080e1b4800760800371014514800e920600012008d79b1000040800a08001a308001b101b8ad00420803ea100058880020800119040a9c8022080d811000660808c0b02fe7000008803a056a0c005a080676f015660803208006d900ea5c800cc86074000a027f3000620521ec000608000a34f444080060803835007f64801205c930001208008e100242c801208440a10000b8802a05c3b4001208c2129000070883a,
  0x8000a3080035b042451001203d5fc001e080268f046d10800c08007730056b8801208008e10ffabc801e0801499051678806608026530094d4801208006f7007098802408004253580808044039cc801b608003f516709c802a0801da5042aa8812c080359900566080660800bf50635e480360747f8002a1225b40054080204d02b90c800a0806faf0003a880300cb35800420803703000aa4800208014bd02acb080480800175014da080162656d4005008001990227b480040292ec001808124b100066c806e0295c00028080ae130015f08050080155f009eb0801c19fcf8000c08020c500b7008002079f1c006008032150016e481c00947ee3000024800601b4b007041b1c78004e08015f700112c801e08038a7002b90800a49d13c008697d630006008010b100a7f0801808006a1c685c0802a025894008206e628001408184eb0002c0800a08006bb071ea480121c9ed8001402a4a00052,
  0x80317302fcd08020080064d1639708022605e4400980a0f1f5000014809608fc50007cda6028017a080336700465c85a010ed2c00120800445028e60800e5aecb4005e1775e80054080078d8f0220800c100016700a36880140800c6d002660801c080462500373880120800c610b03c480da08003050ab65080280219c000200800025080049306590100180642b00036710894002e164c5800929975140012080031d05374080183bb8d00030080763300a190803a06b76c007a080c9410012988066080010100ed34804e080023900ad20803c080028100c508817e08210b9001134807a047858007e093e4bd000014803a09a2297000018802c0804e95004c308066080992900055480040800a4906ff3c802c08061f101c9ac807e479768056408003a162894080781504700034100006d68f62880544107c000380845bbf000230800c0800265007168801e082b57d00055c800629e9d00070,
  0xb48270003c0801feb0338788010087248d000078800e0811f51001c4c802408106eb00503c8138080b0e900349c81b42ac8dc02160801b05004950808008010f10176b08018083d2000401769a00078260310000610c10400060800647124f0880440801795004bb0807ca6dfb801280800b11014d28831622cd040032080081511237880101245480032080014b010c64801008357430006cc8054080438b00053480080815ed10002cc802e0888c0002408000e558aad8804438867000162a3d140092080664d0029e082460ff01c028002cebc00780807e4100660c800208004e1004ee0809a6b4e7c010404547c003c191e0c00520bb698003c052cb0006c4252c80002051dc400de080195b01cbf88016080011b08001c906a7dd0006080002b080006d778801008011bf000042035adc005802210400060aa040000c080031d59b668800c,
  0x800cc7208884802a091c98f00003080240800abd001668800e06216400060a77a0001e600304002e0926c8500001880a403484000160802443000ec48012861e7000542b53d80080080145900c058800a084127300012c804a845ea00042080065b9676ac8078082ea7b000a3c808e2c0af0004e08204970000b4808aaa62e00006060bdc0014080355100adbc805e08a304f000030807401b0680286080098f1f011c80fe037e80000408036f700fa988014b30a50003c08006a100b188802e0801843186c0c80240800419166b9c80080803ba501669c807c698a9c03f0472f5c0030080006b0a03bc8096084af410000c08014080538700a748802408008c30c58d08006719864009a0801741100e908008080138701000080e84f33b0004a0807a0f00d57c80780800e9b0018148048080176301839480940f6ef4002054400c013002042400d816b2dc004a,
  0x920635000040800608184c300023c803c0816c8b0002b480243fe33c00340344940032122678002a08004c14c7b54800a0800751178140800e082a42b000344801081ad4c000608013eb04738880442dffb0002a080097176abc48052086d5610000a8806005c628001441b0f000180801c3307a560800c352948003608b74ed0000ac800408441a30002f4801a082da090006a0804802e130003629116401b60844e80336080033b0072ac83fc087e661000034802408048a1006d9c80400833977000174800e0f87d000060800829074e7c806a0818431000ff0804e03d8840024075b1c001208001af067e78801e08010af00237c800808007dbbc39b4804608000ef0800137188851001808624b500018080300800047080028113ffe1008c080b999002ee8802420f54000be4ea3440054080043f1cc92c803847f5c400fc080393d03d9dc8022080071f00f3908758080242900284080100dc320001e,
  0x8011831900448020080029374de5c803008113b7000934802458223c0022572e380098080281b007738802804c60800c8032c08001e1746ac003008023f303854c80340800067080031d03366d008a15006000ded49e14007a0813feb00065084300801e1303963081d608008210033bc802e05683801940800ac105a160803a0801459001bb480060824ddf000de0800e08011270f709c801005f28c007208002873a1e80800609b961300000c80201a3d1c0018080434f001f0c803c1231b4002208017b30ad718801a82794400120bd05000c608293930000dc801c08000c102d45c805015d774000c080004305524480042f44bc001e0806f850006308024b326080030025e78006e081dd130006bc805e0801c4b01bcf085ee081d0ff001374820a080016108001b701350100080207b000944ccb1800200800d690cabe8803a0800047080021d19b90d005408038a701f71c801e08001191c9b908038,
  0x8094090012cc803c031b9c002609763d7000010800605a5fc004008053b902d2c4809e08001b705a84880120800aed056c1481380967940096081fc1f00011880180868789000058803c080051108005bf0054e1008a068e0401ce0800e9b322190862208001c1078cfc801203fe280030080021d0f9858802a61929c0012080055d025530801454e2280016080017b06f36c80020810a8300012880280ce9880014025e2000400800eb703ae608048080007f080014b0dbc9100261840240022080092b3201c08030081254b002b20810e1331ac004808011e744f154801a080010f082d00800408009f5017b6880060810efb00015c808c1119d4002a08007ed0bba80802ac16e04002a3c1a48009c080032b0800337008b610070081004900024080ec080424300117882f808255ef0000a880e00270f801182cc6b800c00804b6d0003a8802c081039f0012508054041d08002408023ad000f40801802dd10002e,
  0x80302300093c801a0804337000640814e08e0fad000054805a0864f6100003080a405fae805c808005ab004068802a08113db0002948068090ebc01201879cc001e08465e3000038804809c69c7000008800408001610800265012ea1002008024790019a08004080017f080025902c6b9001a08cfca9000014802a06a550002e080004f12081c801a0800ce303b8008010100003b97cb6080cc0cb2f800b0245a680046b6e3ec007208001d301f84880360e5fbc0038080038b08004fd007cf500103ba9fc00360809373004890803006a05000660eca3c00061cb8580020080122304d158816e080017b06cf44825008003f511277c80fc0208a4038a14259001503f36f000920800283075ea48054080032b012e2c801e0803c9700068880760378b4000c12b0ac003090579c00263d650800160805beb018e4c800810412c0030132ee4006008595c3000094801c042bdc0048,
  0x801529001d8881222cd6d4001e16f0a800f402b1d002d6083e24900003c800801ee6c000a080d2830025e0801a103c6c00540800e4b0137fc804c2ee5940012066408001221dcd4000e081538b002ab88018d29338009c19bfa0002e0abe64006e08029d7011c38807008000e50174d880960816f510000fc807a16d288038e08002a522088480680be5bc0018a16efc007037edd4013a2926a800e80800067080011b044779004a08079af000a0c804208005db04ef708064034b48002008014e3001808807608003d14746548012080051b0f60d8809603f9b400320805bb10007b8804810c0e8001602e14c0020080020b080028105805500302b3b640012080008b080092f01d309002a08002e7033cf4803c08040b100352c8030911d7400120801c2d0cee58806423af3000720800745042dd4808c01e5a4001e2f44e8003c0800b1100ab208016,
  0x80051b0ecb18808e431a24000e080c3070004308088080094f00f42080e0080041918bfe080880806c770086708042080360503825c80b6cf97a000a0080cdc1001aa0803c08002830f2a18801a08056d500b264809c06c7f40024080289703baec80408ada64002c02b454001602067000020800d0f4c849c800c8044ac002e08025bd004e4880d40804bbb00065080ca591ef402b2080121f0104b880f8193268017208078970004d4802a0892e93000030824008002954384b080a24814c4000208d118006a080f485000e4c800e08047dd002d688006080244d0051a4802801c9bc00b60801a7b041a70800603ccdc003c0806d5d0016c4801e080065504d7d0800409ed480008080c23f0001b880120800409003934802a2885200124b545380074107ff002860800ffd01e8f4801a03c55000280268e0002c061a38009608005e7503f8c80be0800371004b608024,
  0x1540a0003c080082304f768800408015491fe120808a0253ec009c080027700bdfc802008612bb00017c800a08096a700834080260801e1702455c806a060de00006646914000805668400404480d40150dbb5bc003208000950cce8086c408cdf5d000078808a0800c41001e84800c14e254005c06c4340052081600f0005d0802408002ab008a488014080a0b5000a00802a08284c300022c807e08005e700425080240818e71001028807208af63300001c801008001b1196074801807398c001e081ec070005e8800c044ca00002080011b01379c80c0080ecc3001754805e1d78a00104091731900003880220801e4d0054cc803817f36c00f60800623003ec880060801edd052904802a0809167004508808808028d50113e88048080b2010074b88014080235900343080461b8fdc0252323760033c080388f0024d8805008050fb000b9880965dded4000682e67000480855015000140800c,
  0x8006fb0069a082880bf21000066921f40004915264002a06dd5800121491e40048080ecdd001dc4806608018f502638880981109a8042c080020900f2e0806a0800acf004a64800208000c73057c880820800bdd12bb148084080120d000d2c801e0800239041040800c0812e41000d38800e0802cb7000a54802a0800a85002a08809a0289a4007e080d7db00061880260bd8b4002e1009e00030082235b000d8080082dae10005e0805ced0023f480e0067934000a080d2e90004e080fc08024f50cfcd8800208013ed185fb4806426cd3c005c081f69d00086c823a387a3005b2080184d00730c815008089ff0061f4801002ad74000650fdc0001208003d71acb44801e08aa35d000060802009be60001c08070190027188036080a6d5007524808a0d91e8002c0805d0501213080220801fb500242480323547b8002801ff980006a1427c004208002b30800305006c490014,
  0x8000ad0d3e58802e521c34004208dcccf000018803cbf424002d0082e82b000a2080b0080011b1edac08054799a08005a83491c00fa0805d6500057080240802b55058ea88014055780002a0802429000fbc8010080685d01850480980812c250005b4802208002390162a8809e059e7c0364a04c7c00124b021000c801cee00022c118ec000601c8f0000203c53c006c0a9594007808002a14c5ed48060081c1b3000b3c836008025190060dc802201bf0000243b6fb80020099a4800580849069000288800602b3140060080281f0088a48018025614001208000e3080023313618900080b1b4800284f666800080800b51423c98802a080c5410007e4809a2eeb10001223cf7c0006072480012e08000a315755c80640426e4002a080e375001878801a08032e900ddec80a008003fb080042500c21d013208011c30060f0802c0805fbd0003c880fc,
  0x80428900ef5480d0080044301341c804808000c70930cc81d01df3fc006a081569500066080802a5320002ac39e8c00f408046a9002dcc82fc0810f070008a481840805491000474801e0802a1d09d008808a131d9c00020b72f00036080eb0700547c8024080c8f90001cc808e02154000200800d1300a580800a084f4cb000114802407e39c0012081cf2b000c0080320b53b400160801e8900c3f0803e5de5dc00282a659400ce0801537004ca88252080057700934c811e0800313015558812e0805a3b00033480de0800a31005cf0804607a8ec004208085eb006300809208005c906b96c803a080009d125cb881e00800133164da88116091caa7000014805e0802cff00084080060804adb0276b480300802ea50012cc800608007cd0994c8800e286d84002e02b530001401f7f800bed1ae1c001210528800380801231018398809a080ecc900011480927a62c000420805a1f01b6748012,
  0x8005650f0574805a3051d0005408005ad007028801621468c0026259d900012084cf91000064805e369270001a031ccc004608000c11e11d08002080062b479ddc801cdcdd540054208af400240881cd300003c80fc04db74001418baac001236e7a000400803a6703e820809e0fed8c0016080014b10ff3881aa080a243005c94800e0813f2b000238805a081230b0007648054082d4b70001b4811e08003e58418f081a408040f902a6d880561b18a4000a08000b366e928802a08000110fe27480740c5263300000481f6080001708003732ee00100d208001cf0a55dc8122080006d033068801c115020002a080049d39f33c807208373970000a88014080153d000f80801205e43c0006087ed4b00013080280800a57007e0080021dc504003c0749b401ba08001b100999080d808000a308000b3355aa1000c67ddd800320802f830010cc803aaceff00014080134309f5488024396500001e,
  0x80d82b0051a8802408003d7004500802c081aa5b000a8880300800139091c58801e0800e4b009e0c8052bfb2780074388580002802b3b00098080e447000500802815a5900516080321d001b8480080802b4b003bec8016080d0150001c880380800c8900ecd8801e243d84002a08933fb0001188004082090b0000c0814a082f07700033c801a0800af1006bf880300800e8f006638800ccbb600001206153400220806e80008085939b0002f8800c04ffd0002401c6a8002205874c00504591fc005808157c10000b4809e08005bf1969188024172cf000d2080055758c13c811e3543f00066080065b007c2c803c0806a9100063c82ba08c1b80030292cb8002ac8e54c00b8080de9700363c81a4080975b0007d4815008a264003c080084103438c8014081050500049c805208633af0000a8800c08cad090000908008081be5d00160080520279cc00260800665068b308006,
  0x81262b0004b881ae1b816c0404080aed1005f3c8012080017b09f7a08004a99518012e0818ceb000364801c2d13d4001e511cc8004e1f85c400022d2f78001c083c70000806a6600024032768002e0803cbf06093c804408010a50e6d94802e0793c8000649f2b400200806f65012cbc80340809e47000e3480c606505800600803229014808800c0803d3300f78080202b51c0006408032e9001188802a08019ed0010ec80aa0708b0014408532a90000988234080f4550027e0822208069b500511481fe0801fbb00e5a0800a08000e308004cf0193a50072079728000c3c64b000120800c5f018b7c80080853f40016290df0004808063430008a080300809eb30060c08012076584023c08089b9006a34802e080843b0010c8800e0804a5d00046c800a050448000c02e800001203d8fc004e08001b1056040801877c0d000ce0807e470015f48016,
  0x789860001e02b0c4004e03054800540845fa90000e080284d03700006080016f94f49480440807a4b00043480821cf2180122085968900005c80040a7a31f00000c803e01d1b0001c98f9e800060d068c001a08030cb00c8d880422a96bc019e09c7880120083b7a70002d880820bb44c0080080a1ad0047cc80040800de70025a4800e66ee70009603604400be5ac1380344029de00064d116a80024080010f02e3b080360800d79075804804e080062f012588810a07f264007002b6ec003e080026b08002a1022139001640319400080809caf0002d48042080146f008e2880780800c5f3b8438825e0800c6d0025f4809a080013708002c5027be900367f5d2c00140800d1301783c800a08001510124b0802a08002d7006954801e0801675001140801a1736e400120299f800ae080004f080022d1774fd00162621a0003046a880002408036af0021a88068,
  0x8000e545315080c0080274d0aa5508008340ac00048045fb001b60800ed13c947c82e62ada28000c08001610332a0800c08001a308001df0193f900380511a8001824ce98002808078e500a638800606efdc003c043a94012203acf003880803ae101200080320801b050029fc802413ae340054080151107476480124da278002408007450205c0804008000b31c1940800260b09c00064c35b0004808068d1000b608034063198008c0800b15004d6080468dfb7c0030080275f00e46c808a0800647021a2080500800fa30131008022080fa9900035480420800f3105b6088066054ffc001208000ad0800199036949012e0800c9521574c803008000df08003e50157ad00e8d7829c00b606de50004c080b8cd00412881d6dcb464018a417df8010e0314dc00600ffb7c00aa08a688017e424674016e081f07f000090800208024bb016cc4803a08000ef080010f1a5ea9002c,
  0x809b590008f080160859440080080078d0a78e48022027780004e080074b86cb4480180800c5b013b0c806c18057c00440806aa3000e9c801e0800959001ec88052269f4c000608c743f000018801808003a1031c388078080005308003130436390014080010701dc608006162ee4002a07094000120802c8700068c80e273f99800bcc34a2002aa0800f4f060ce4804a0810dd100236880ba02260c0022080018d367ec080540801387002b688230031958002e5bb9b4003c0800151080040f0399b5002a080982f0048308062080085f25aec482200ad724003008027370042cc806c0800ae70016a480203e68cc003638f788006408029c3012f608014080074b00825880180824d870000b8805ad649fc009c0b5c64010c3d473c000c080101f015b7c809201af1800400bbba8007e0d9e540020080261506dc6c807e082480f000530804808007c3061d0080401390800018,
  0x66440800a6080094dd3afdc804a085b9d300003880060810f7b0002ec805e0802173000b70805608022ed000ea482c2083163100030080722c14140024082301b000624803208008bf3a6250807e060c3400040a67ea700000c80080a7f540006a305d00096080563f02fc6c800608002a504fc58801c1b4aa0006208001cdc31f7c801c080314b0635ac80a20800883144060802c088f43d000068813608014e30027e4815c08032ad0006fc8024223df400ce09acc000a60801a690282e480d2080003d2cb9b08008048ac0003c0805aa300180880540800449005ea08070080089b014340800e0316cc001eae6f0800060fb0ec007608002efc240f0801208002694865ac81100801849018c8c81f62dbac0000e084f93700031c800a6edf9000240801d41002bf8801a0806ddb00035c801e0800295014fc8805a08040a3000c1c830a0804a5701887080ec65c3a802f408005090c78d0802808001fd845d008008,
  0x802f4d00f018801220c9ac000e1c3fe8005e290094006e08001070c3c408084086964d0001b8801c0226800096390324000c08042f104b0b4802c070d6c00122b6840004e399f2c000a1d295000320a3afc002a080017f0d9f88801e05731c005208001513e93b88036102eac00561c4c200274080136716e5e88330080009d079578801e0803bcb016e6c80028b87d8004e04115c00420803feb0061d88022099162300000c800e027bf8001c08001cd008ca08002080091d004bd4807e0841600006080431f00e37480ba08000470438a081c00801f67001260803e1c6b8c000a08013190d2ff08002b129cc00e8082a8450006b48056080017b01045080280801b7f0012c0808a344814000208051710078c880484276280066080144d00168480a0080e93300435c80420800371261768804e085e4ab0000fc81222f9d08028c0800745006450805c,
  0x80074f574fb0805608008bf02923480be0801cc9004b78800c0229b00104080dac900027880c002f9d80108080093500321880463e04fc001a190958004c082af010001e08050213040001e01e71c004e0802903000b08804c4d3a9002e2041a6c0152c1419800661c0e3400340801d230015fc803c0804c550005c4807e082c111000b4080a8080156703f450800c01e5280072082bdcb0000848032aae7f00046dbcf3c00360801795009288805c15ee6000c608006df0025b4815608003df00444880580f2118000c08003f501e5a0807a03f6d4007e0802527001df0800608027e3001e74800a08037d50056d080320a6aec0234080bef9003d3c84060800d5500568880860cc224003a08111e9000348804461b19000040996193000018803c0f5c100024162a98000c08015c1001770809008002811ef150802408021410038b8800e08043070025dc803a,
  0x83295700026480360920bc30000488032107bb401d8080022d093594840e08008bd74aca8803808002ef00cce8805808a0c0100001881020c3834024c0a08bf700000c80240800ed50015e4805008667070000448060080059501237c803698f138001e1e0f4c001206ea880046080008305c5d4800c0802c93000684801a080470f004a6080666ef8dc006c08000a30800125038285002204a7d800380e23d8002a0805abb000a0c80429f9850001017817001041ae40801e001bd8800e408008230de740802e08077b300033c805c0800065059bb4801c08002ab00696c81500ae684001a3ec7e00016080121f3977c4803c33e574001a2610f8005401f0a001742f95a8011208c3c5b000054826c226f04007082b66c00481ac7540024180954000c2adf8c000208140fb001f48801c01b7b000200800e7104c9108010156e100060,
  0x831b470004c4801807c5f4000608003b300b900801c026b98001408008dd001d20804606546c00506836a400480800c951a237c800405934c00140cc734000408007091a4a748020080183700213480460aef60000c08000bf06afc88002a96aec00188b0a5c005e0839973000678803e132014006c08039eb0006ac8192080067f389360821c05030801e608000e5080026505754501bc19c664001c44de9400240810c030026f48078140934009c2000007226644801e034e00002608000ad03a4148028098e0e900000c80060579480072080003d60afd4800c08047fb03decc806e08008e919da80804605424c0044049cfc001608ea4000143f07480006080089f06ef3c805208061c900748880320803611002e34801008004077939ec8098080279d00b75c800a02f3a00026281ddc0004b0b7f400120800581007e1880180800c8907a808805a,
  0x8000d301745481d6080015d01637081e60845e5100006480528b6b00006c03fc7800bc080c9d900013080040853ae50000488024080071f5baa60800210000254053448016080345500fd50800208096310002cc80280a12bc000e1ee440000a0819b6b000a448072052938001e23fcc4000225020800b2080b91d000414803815b21c013c0806a7500050481ca0803d9700c5788184080001d08000953b24a141080288f000566960f400120800fb5045f40802404d4f8005e19a64c001808011050e13b4800804cff40084910094006402cf04010208000ad01a65881020801709025efc800c17a78c00020807a9f006f0880240383c00034c689280014081f73300019080ee08037a3000aec808608054550015e880a80821db7000c588580bc7eb8000c080aee50014a0806208015d7000fbc807208008f9003608804809d120900000880b208017a5000dec803c08250eb00027c8008,
  0x80006d080008902d2a100620839bad000104804e05480000242b96b8004210f8ec0004080007f1d3c048038900f74001e08006a1aff2808022438f5400bc03aae4004c0264cc00ba0800241014cb8800608001b13459cc80320d06d8003608029e900b3148004082c2c002408005cb02430c801208004eb86ad68801408076b7007b40801c0800d8d00aa2880140803457025c60804e08091bd00046c808408000ad080039702c075005203bdd8024e5abecc0012055168009604b10400a20805c8900984881d80800d2d05d67882f6080c1e1000bfc804650c6400044080d0ff000988800a334adc000c05433c003c0800c730041f4801208021a10429f080021081040066080108701d6e08040080051508592080c009ff60001266f924002c080050301a44c802a08000c103427080b40898580028084ce9d00004881949d0190030c02a60800fc0812e6b000be08022,
  0x6afdd4000406fdd4006e062168002a0800a2102399c80484448fc03760800233080042501af5901227c3a9c003420745c00480800095051d448032080045d87bf088174080038f0057b0810808693ad00010080060fe7bc007650c0e8007a080412100a8bc80825c2a7000380820b690000a0806408096fd00b298804e08052a501b8f480020800f7f1db708800408114a70005d0801e08940c006c063fb4010eb22900021e080064106905c8292d8eb20023a080bac100048c8024035784001408051a300dbac80660cadf00036081057f00269c80100800c8908c064800808008db02f3d480220801025004cb0804208002cf038fc48006080049d04db80801a084b293000064801e0800abd035b1080483a5f80001696f59400920809f37002350801245ec0c0016622aa0001408009890056188040232a88000e04174c00780902fc075a080062300d188800c,
  0x4be32000100800949d72080801808001f7427a10803c080072709c64881ca081dff5000194823a98197001b01017700046084a94500006c802441418c0048080080f009c84815cc4c7dc0002089dfa9000070803401a808004e080017b01242c803e083f5350000b0827c08fa5c5000028801208123eb002e4c800a58f0e0000c08078dd00034880183e0178001802ea58001808007f70049388062082734f00035c80480805e49000a5480340800c5f0141e480380802a6d0127dc803a0804c8d03efe880180646080012080fb2f0003fc8036080001d207ca8805a06dddc0102080031d2a2ee08290086ad95000040807e78a61c009a0311d0001409c11800b84d6298021c47cdc00146075164006a0346e000720a8e14f00000c803e092e0000360802c23006d04801003d0a4001808003fd03315c8062080109103ad80802808001a5080047f00f15100c615c87c002c,
  0x2ffdc000203004000fa08008691d430c80441371ec02e208003ad850c0080460802d9d0026ac802a08f2e0003c080c5ef000a388078ab2f28000c0800a67001e6080184c53f00024ab7f080170080346d000d88802e080120d02d42c802c36a8f4006a32a0c00014945d2800160801591001194801409d3975000014808a085c05f00007080d8080038b2dd28080d808035bd0096508316150f54000e04a0a8006a0803b21004c2c804e080007f08001990ee7e9000602b0a40032058b6800820801c810075b4806c08015f715027c80e40802a6b001644803208027a70028a08210080043f08005c90096810004080060d039a38801e0804d270085ec806208026ad00a7a8800a0800be100288c800808052810029b480220800d3f006930809e49834c03fa23ee60008cc94448000a0818e210012548002bc2af000820242ac006213e5c8000a059454000c60dc2c000e,
  0x802a730019d48036080ebd5002970817c0800c5b075ed880060525640030081267f00031480fa08000e508000f12682d9011003f4d802680802b6d00f7f8800e088e0b100003480180217cc000a080166f1abe48802a080028d01ed5c80e63e816803ba0255ac004e0804fb70003b8804c0800abd010620800c08400cd000258803601c2cc00560800761016fd080163c0414006e08024d905ec488012080013301a374805e4461d8002408000e501248080b4119b0800c808039e5002af8815c724130006a285b6400360800e9500db90800e08020e7003fdc8076109668000c08008590139b080b402f1180008080040700809881ba08720b300005480fc086fea100005480500801e8f0030dc805e0275700032080014b42f674809008012d100164c800a28b9d80044189610001c080f3410006a8807e024834013a18d3b80084080010d01b3a08064080026b069bb8800c080027783f880801e,
  0xd00f80014c356f0001802a2c0006c2aaaf80048bd70d8001c08089fb0001e08026030b1400426dfdb0000a0806ceb001d94800ea307200024082b8ad00042880361185f4014e08080f50037b082960817acd001864801008011fb00c3b4804a080076d010d908018c29b40000c5027d8000408001fd0800449017fa1000e0c57ac000c0804a0f03ad5480160801b2f0dc440805a047d3c013208019cf066a988020386be8000a08074dd00189c82d8174a24006456a92400020e3a58006478e970018e081dec10002cc8046081876f000228804a232474003c0817cb300039480940812c490001a480b4080075704f86c81ec02ce44011025f5c40012299c50003a0804e350057e480480800b23022e248002bbaf980024080038f00c3a08030052d80000a32b32c00060805e8b00ada0802636742c003c1245040070,
  0x258230003c576fe8001e0800c413e09a48064959c6401e80800779007fc481c60984fb50000188044080889301379083d60804483003aa4801a026b700048058ca0000c985c280012080096b00a8ac803008025e10605748022082ab450000c08006024fe4001e08001bb088d58803e08063410008fc807003423c001e080d393003ba081c808000fb0800277014c1100140494c8001608001cf02bc8c801e08017c9003fc0805408624a1000048801816432800060817e4f000204800e4d8cc00048080006d0226f08036080101f08b2ec80184aff5c0018406cf4002405f23c000c1741ac000c0802ec30696ac80461801200014081715f0000e880426cc8b4006a08007db01c320800e08001eb008bf480781175b4014e034ed80098080030108005ab00669902ce2648ac008a083c3290004388090c7c90801341f9090023808006f1639de080c00803d2d001aa08024,
  0x80049d3e25a8810878cb5800840800b11082a10804aa466840042080b639008be88004080092b0018f080420806f7900f50480620bb7c801ea0804f91015bc48200077554027c06f5a4001608009eb00201080080786e000220800eb9133dc4802c4b5174002408000a73dff848004080074547c634808c0801c8b0983448064080f2bd000114803c10d97c002c033aac00160816fff0006d8800e0c18d57000004817808f988300002481322083980098080017501a048804c0800359013b6080240641e800145d1db000b2080036d19af04801a8da04801360e6e4401ec43f92c0030113034001e080686b000d3880fc080010f03d2c080b644f3bc004c20721c00140904f4001023f5a4000e59a508003c9aa120003608000b5015f348006083dc37000158802ad91444008418f7e4001233c908000a0805c7d0009248032,
  0x87ac6c001c08021970048fc80b4080e08f0024fc81880801369001c8482e60814b850008b8804e03afd400c00803bb7000414803208006170b8798800608053ef00fb8c80600c64fcf00000480540805e210006bc809a0800c830019b080380801c130031c0805e08162d10000fc80420801da7070b00807408033d30167688022020124001a080a1c5007e20803a040bcc005c080011502603c8088080013304ec3c812c6d34f4000208368e7000068807e05f86c005408017c9000a048006156398004229704c00b21312b00138587d00006208014e3005d44835a117da8010217fc5400162352a80096080384b00092480a208000b3080018d07be89003e09f29c000a8c9478002c080009504900080280aad90000ed382b40064118d1c0078025d94002a0de6a8003691df6400140811c030007dc80340800b9b91d5d4800208537bb00003880ac0802fdb00bdf08144,
  0x122d7800d408001af016580800a087f5c500012c819a08050e30002f88198056308000a080ae2300063c801808001af3006b4808001fa2c00160800e6b002c58807e2366ac004a299af800f668f19401143635d4000425da24004208001cf02e788804413612000100800043080007f043ec1002a0800841025a1c802c08710ff0000f48036080a86d0002d88088c0b088001e0c57b4001ac9efc80016080074f028584803e327c800112080055101761c8174124314008c08010f301555480fa082c8b500007882e808002b300b7a880600c6d680068080075156a3f88058045228000604100400541c631400245a48fc0006080299b002d308068035c800096080121f0067cc80820237f0004808000250800185152ac10134080c88f003b18800c08002a503d04080360800b7b01ab64804e12b15800660801e0102184480d20ee498007e02ce0c003c,
  0x803991001a88809808005e70c537880180a3c56d00000881d4080103f0097c081e008002a104f40080de0809949007354807608013d5043cf88024080253101d85080c0106e9000f804df20001018a980000e1fcd4400220800151119fa0800c08080e7002268807417b2e0001c080085f01cf088006080417b002574808609ff7e9000010800a1f035c02660806f8f0184108148032fa0000c0801369017dd88096a7cb2c006208001192bc9d880220800af11fddb48012d4bf5000022cfce400220800c89052c08804820c808001498143000fc04d8e8010c7454a0018e080034708003ad006d6d000c345bd40022080392503cf1880804f3988006043e9680064039de0000e0eb78c00a808002a136aa9c80ac1323b400080808a35002fe4801608000ad08001a501dd61008a022efc004405c90c035808054b30194ac801a0802bcd0015e0800c347a280010,
  0x80118104532c800a1a1570001a025fcc005408049e5000c5c802201fe3000d8906420003e0d4cec0022a013a00006080003d080004f09fe3500a8081cf9f000e3480205193340022080f605000600807e0809ce3000294802c080010f2bda5c8036081328f000340801e0806bdb0006ac811a08000fb03d310832e08033f10010ec80a40800c2f45f91c8258080c1c3001384809c0800445697b44801e0804061045a788024044fc0009a99246c00540e7f9c000e08028610403d8803c08d59cd000070801c080028301a0b88012080062300252c8018080013d03ebbc806608043390006a880788e97b80080080da23006f58800a8c3f04007801b87c008409e4ee500000c802602a37000343159180008218218002e08091c1000444807e8d9de0006208003a90149fc80280802485001ee482e406700400ac08006071d735480440c6b53900000480061bac58001608001850364d48012,
  0x85f3b30000d4807c0a2e77500000c80320801069016948807008282610007f8804e028efc001e08028df011a9086960800eed00261c80860c4ac8002a28846c00540f775c00460801837159c90800803a5a000de08007eb21f58c80b8028f44002a080114500f960805408009eb03d7b880ba092004000e08007792d489880100800cfb009588802001af38002a084f54300005c800608087cb000ed8800cbf41f000648ddcf80044080017506e780801c6819a8002a080036d005a3c803e340e980012028d0c001c02bf14003e0e65a0003c05d45800540b9a80022614202c00d80800f9500bf7c82d20237a002c40811cb90015b88028080247902bcc8800c08000c72c20b08006082b6c0024080275f0adf7c80383e2a9c001c08006b90b95ec800e080136d0cb038802a08009f741092c80180c4bac5000004806a0800161080020b010c81001e080038f04b50480e0,
  0x8268b5000110867c0557b8001e08065f301e06c8032022918003006e39800120800d852abaa4806a08000c10d5540801e0802b6f05079c80240802fe7020e2c809e040a000042081574f00023c80600817761000f148022100000d972ac88008130778008e0802eb1010c8c80240c9b1c0036926538007208000b508002950678b540e006d26400300805cd7005e4c8018082c3cf00098c801e0803139006058807c080008b0444f0801a31835c0006c71b90003c08062d700b6088022b27c4c00120c8b50001a2794c4008808225490002f480c80360f40286a5f87001940300b8003a080121d042c3c81ca3ec6000190081df1d0018608030080010d292f8080de02da14003e080b15b00023880429720f40046af888800980295b80070080017f08002a1023509001408008ef1bcd00807e08005cb014bdc80183cfb9c000a0817afd0006c08020105c80001e,
  0x8006ad7a8b7c80280800ae724174c80ae022ed800fe830f44002408064f1009afc803c08007cf03806c806431f3740114080cee700198c8194080015b072eec8090375b0c006a080006d079e9080082075c000067071c400040807e0500066c80960800ad91f728080240800f4d003378801abe5fc4001021a2b400c0080238301ad5480ec2f026c016c08015832c037c830e39303800300c4e9800060874b87000034800408019fd0008dc80480cae0c001257eb5000440382e8023a0800029080013d06b7ed001e0804897011698805807e708000c075d50000ed1992c00100803dc1000e4c80180800da319470c804e081ebc90008b880426d48bc002420b17c00143bec54004e952778002e3b36dc00f6029d90001208026dd04320c801a0664e8002e5d311400240800a13108204805402cb5c00780802a650086f48026,
  0x1a85c001e08001750392d0803c0801ecb00dc6880504bebb8001c080000b08006171ba261003031f200000c08001eb0422e8800c0802fed029f70805c080cf800b81bfb28000e055bdc00160757e0003808001f3a73e108004080089b00adb8805008393530000b8800408033070018c0802a4cd664008601f06000a80800449003970800c387a280004087a9410000908024080006546ce48c06e0babb4040c080017514f24481d42767ec002c08034130006ec800a08002dd0146a0806208034c9030a84808e0815151002ac08030b27fa0022808004190189f0800231205c004242a798001801d82800220a8f24007a7c6460008e080059f146034801a02bbd000280802069000c00800204de7c004e3ab52000220802ba5045d8c800c08001a3090fb48026029f48002a0803001038a3480822744a00170080100f48488082b0080146f1b4fe0806e,
  0x80116f4191fc8032080391d000e48804008024d9010e1880140801b550238108024084dda10000688018080076d09dc18800c08025f703c280805a08ffa43000014803c0948f400040829daf000ad48018080063d00f7d4806801de94003a080067fa84c38800e08a5335000034801e08031b102978081260800f4300415c8022080ca4b00711080920813f690002ec80603377ec002e0808891000e10802a9f8d24008a084b157000168800c31e330047003b53000465a1134007808003ad82ffa4802a080295d0a398080f01c7460001408003fb00d40880300ce488002212414c001408028df00138480120807243010568803408003772c74e0801208015bb07119c80a408081df00596c80400801bd9007854800c6c79ec007202bc68001e03c7ec0014080092b267e4480120801ab101663080f608097930085248048154fdc033c1a2c6c050a040648002e080078b157d648006024cc0002a,
  0x812acd001c308006b809f400420800a31047ce0801047dd800072080009514412c80140820fc00a808010f30048d4801636b6280014acf0900042080a56d00260c805408020690007ac84c823dcf400ae080034720e9a881420a0c0e300000c801e08000a703e118801a027a4c001c1000125036804807a08064c10054388004080a90700099080a40800175023ea8814408000a70da540800c47c4980076035a5400300802ce10138e4801408016e519d00c801c6394d4009608009a303ad10803808022870009a08006196f040046d50e58000c080044f00a71080420a2a5c0002080031d067ef8805e5b9fd400380800eb93ff6ec80c6080010f02083080820c8afc005027cc6400ea082a5b3000238818408032b7022bf0803c3f53b800905fca18005408002575c32b081e6081824d000504817a080144d17aa50832c1f3e080006080019902be4480181ecaf400a0,
  0x18db8001fe08014e3057d5480fca67f5c000a08033cb01795880020808eff00236c801202ac10007008062410153908026139b74000a08003df67c050800c0801ba70113e8801232643c002639d468002e0461dc001e080128f04737080420800c730230648054094e2401020808ad70006c0813e08000b56f59dc80020800295071bc0801008083b9010da0815608023f903ca8c80320a1f900064063948003e08293210000ec801608021e9002a6087a47793b80036080445303d4c4800e0ae43000040892f5d0001088026080d4150027ec803c08006537cfccc809407d0f4003208069b30006f880360ba4ac001c046adc000c08024df00795c800208000fb04b96880463da6c4002c080526100296c80060c890800a80802c9f0466a8804c08008f90052e0803602b4f4006202e8b0000a0ea114000e0da380001e251ca4007c08097cd00b82c800e,
  0x80704f0053cc8148090124b00003c80205672d400480800df3005254801c08001b1080048b00c0850146080ded1003cb8802e0804963000dbc80560986c00250080187d00fba0801ea653b4014c2e43e4004c08449ed00030c801805fcf40008083c1e100011c802a087672f0000208030152b40006a081dc1b00027c8086098ea0006a080154102e32c81fa080b713002728819606bc4c01524501a80016080013d0698ac8020080151f0265b48088031d4c000e56c170005a080095904486c800a0275b8001a08009252cd3948046aacef80054080001d0d578080d80a06b000cc08bcf80104059590001602082c001a08007bb09b690801c080118100553880061be40c00260304400012038cd4004008006530750fc80261318f000760805245024d7480480800083020574801a080283d03b4a081181e6ed001b208051df009e5480a2364df80324,
  0x1c1fc005a080074f0024108022080085f0377dc808614c3200046080017b67caac806608033470383e880420e723400c8085ea2f00010480c608001bb2751b883b208179f50022bc809208008150046a08112a0956c0006080037102d0f0800e0b7c9a5000004801c27d374000608027b90754508020036470000c08012370083f8800c0841f3f00022080d2080b2fd0025ac81d40c553400de09e018003a046d640060080009d02ae1c801e08073930005b8802408003c703672080a8108d50001e13200c0030a90bb4007a04670004741f331800ee087f0eb00003c80540367140068081a25b000f1c801e073598000a0688a400ae08042e3000b8880120b151c006e072218000a08209b70001a480200296d4001c08060bf00102c806808009ef00df648022080002b44dfa88050065be8002e02a27c01be08000a71c700080fa3475740110,
  0x9a1e000d808005cf02dbb08030be26b000de01dfb4001008017a50a15a480500802027002d6484e008039fb002ad4818632ed48000c149ab0000c08072b3000ba8800a8641a4006c26d8c400360800035069fc080500aba600022080c4a50002ac80361af670001e1c6764003c058e24009e0807e2900028080dc0800035092568805c080146f00a790803001c2500058756f0000140800a8b017248807e080b5ab00953c80280ae4bc001a12e788007c60c1e0005405b99803020828c8b00045483d0080474d01b0fc80327839b0001c0cffd8001a01c8740040c77454013208098c9005ee080aa080024b08006d900d9dd00600802e33006f14801e0801777000f70800a080033d00789c80420ff7f8001e03d6bc001e0802573004b00803621317400380800061033b6c800c08b6e7300007c80580801537282f6c808a0466c80092,
  0x801f91001a2c80040800fa1063b1c804208003370758a080204aef60001208001a300bb94803c05cb0c006408169a50008ac81400800e6b0164a48018080191b002f24809c01a8240040080643900552c804a08023c507498081d818cbd002e808059210003008092020f44001c08005d10098dc800c08008ef00ec7c8036080025900eee0806e08014e7017e3c80cc08007cfb34914802a08000e92a3668809a087c28f00002480380800c0b01cc3c80700815a91001f448020080a6990002d4809a4d4c60001e02e1ac004a4ab750006a0800d030cd5cc8156080150501e4b0800e062a7c001c08010e713e9548008080997d00107c810208aac89000058800a08000fb03399c808c086cb0300005c80b482753400100810b250037bc80141279cc0010035e4400260800137032c2080100ac140008a3f831c00022a4a08007c050f10002c09d8a77000008800c080cca3000a408058082fb8d0006f08038,
  0x101b8c000e0809133000310809c138118006c08010b112038087b09b186000941182d80002080015d072e8480040fab8400085d355c00280809bf900725480140418c4000a08000d303eeb0801edd13e40032080179500fe90800a0979a7f00000c800601d91000060802a4f00104480383c8084002a0825831000f40807608a88e700003c801208016eb0028b080c208005d1182d94800c08000e5080025906ae5d005e080b807000d38805a047e74000c08bab0b00003c800808004b1003014804008009e319635c801e080008309b34080de08808c00240216240020872eb400820b9c2804ec080836f0002a0801402760802ec0fb220006820c2d0000a0801a510009848006080378d03d590806c0800593009318803637581c000c09f6fc001e08000c11a40a8815e01f1540060080103f0039bc804e080096b0020008006080a4cb0003148004aae6d40020,
  0x8039b302b47080182ee6c0000e192e74009c08184df0005bc801008009eb043b6c800808954e500005c803a07a05800147b3fe0004608356c300029480260801f5110cd78801008047ed0007688026080058f422014806419275c00b4080032b3a67ac80c0082c93300009c80fe0801feb02269080f63e7d24006c32e874000a56bcf800200802cff000548805e090a551000024805c0303f404c208000fb04ada080960bc12950000048016022c680014082834b0003208082080038f0286a4804e080018d37bd80800e08005ad00572c80c40808f3f006804803c080010705307c800e080065500a49880420800dff0a633c800608229c90000f88058bf6fb800d8080161b00ad28800c080399506dec0800208135b30018a48028d0455c001e0268b000120448a40066080017f0180c08030139b60014008043c701c2a08022213b34001a034648002208050ef0078e4802c7423fc0010,
  0x8018fd002208806c0802d1d001b90801e098b21900000c802005e954000608000c108000df1e6159001c080025f1a5410801a400db400542d0f44000a37fb60002a08001c9008f34822e080b0b1000210816a080154900553c803c055514000a080016f080017f161611002c0825631000178801e080abd700065c806c09d70c003c5f59cc03180800da315f35c8288219c1400880813ea1000444805a08002e70528d88024081a951001ce080141715a80022031f8c000c080006dadeecc800825125400240298fc00761573f8002408005150050708014080040f4658d8800a081aa5b00063c802c080166f118a248052173a48001886809800060860d5d00023480ba0800aab960ca880b6080050b0120148046080013d0304b08074187268026291e084035447c30400d408005030ea13480524c33500026025ad400120c8aa0005e03bb44004a08069f70025708010,
  0x802fab027f6080180b187000060804e17003bc4806c08021e90006e4803e257fb0003c0804fd90002f8804e08009f711144c8036c3a85000580800065075c6080de01e57c008c09ae74009c082db2300007480662e5f680012080014b0263bc80a002214c002a0801af3000a50805c0ac2b80010080395b029448800c04f92000e40800f0d0030a8805c08007570059608108cc1ab001540801d3f002e98801a08002b303837480ac1f51ec005606c710019c0800e7d304c38813401e4f0001014b41000060800bf50151448044032ffc000a0800101524178802c080248500f8f0802808095bd00d86080600800eb100b760801e01df7c005408053f30006b4817cb407ac00c611eb0800902d431800400800acf00295880b6d0c8d4017a0808441001228808802eff801200803a2b00fdc8817c5d7010003c46146800ac08005930a2420803c,
  0x67d180028080496901bcd880a20fcc0c00260800be100e3f8808a0804e910040cc804c08009ad04ea448006083fc830000f0804e080029324e43c801e0f5628000c080071f004560801805eb900068080007102d7608078020570005eccd8cc01ce081b59300028883920a2a7c01429d3b90014a08040db02d38480b418d4f400440800a6100172c807e08f165b000010807e17c4ec00040807bf1002a54800e066830000c080020909792880a801cc1800060801bd10036a48046081a0cb0000908038080766f003160800a0800065080024b08b255004a0f0818006c0801dd712cd608010048f000050080d6430045a080464697dc001e024a08003608027350a0464800204d6c8004c08007557f73d08036d2c99c001a08000950216b083224ea254006608005db002d6080a4080048b604048831c08007d3043b60801e0b12640008083336b0000c480340d79640006,
  0x9a6fc005a08011390a54c0800c080696b004f58803a0801bbf0086ac80080248ec00a80804d950057dc80840817fdd000adc80520df428005019b4180424080032b144540816808004b1892ef0808a0800cfb0076d4805408035b7001fbc80241346c400260cc260007008022090189c080300481e0007e49e99c001808044c90197ac803606250800500800463007748801e0804dd7003d1c80e808000b3015a148014c316f4002e0800ae70334c880080806fe900092880ac03def000140802ce9003f98801803717800b429525000181037c000540801381018bd8804e083416f000064808a080183b001e988060074e18028827ed080582035a7c000a260280005a5a426c0042229b18002c0894c6f000070800a0315e400060800a811d5410800e01c894000c15970c0028882a8c00547d0d9c00240804ded002dcc801a,
  0x803d7b00125880484897e800700800a3110b6188066038b140006080285b007080801201a4540060080161b00dbe4805a0800a67019bd88014239b4000180802e19001790800a080452b000abc802a08002410242e880b408004cf4464c08012a46964005601d270008a080e85100029c80160801a6b027bd0808a080024b01afdc807e0800dc70e62208074080b93b00050880041da570000c14692800fc08003f11145a0813e080036d00c42c834208029a7047be08024080003d08000ad0e5e49009e08023dd00073c80400805047006594806e1342c00048093148b000010803603ae740004080edbb0000fc803c081193f0027e4803e01abe8007664a1b4003211cf08005a080741b00aa7480122c48e0006caafd5800cc0803865000710806a045624016a79c3b800d2080fd2b00611c807c04aa0c002608027370067a0803a08001391261148048080010f080033b020035001255c0080002,
  0x801da7000dd4801e71ebc000300800b2d007f2080503246400018aee510004c024c18000e03bc240016746d3000440802ba904a3c8803008008590043a8804e6a8d84002205c778005608994e70000ac808802340c002608f379f00002080125ee91c0066083cd0f0000d080a00800d811a3af0805a08000831276bc804460e384004803763c00c6095d58014a08043a500d73c812008023f900099481c8080007111d0d4801208106450030d0807808202370002e0804e50017c001c08008bd7b31ec8036372de0000c0815d7300169880a808009ad002388801e73065c016444bff4001608010870697f8802abf4054004e08003053cac08803c044ca0001e08008410fae2480140801625003d7c801c0a49db700000c80540800bcf063ffc809608dad07000030800808000c54ef02081388c725000d208009ef05313483f003221c00fc080184300d43c80f6,
  0x8004ff01cdf480445061c400180bfdd4005a053d2000a00800dcd0ef8e080120805f270199ec800802c49400060800dd32bb8e080c60802813008f44807e8e232800280816cbb0004c880a40811bfd000100802e2f7dd4037e9b7f78010ea3a7e40276080013d2b37a080b00805053006dc0801e08002cf051b2480062d3bc8004c262e6000020314ec003c0803d2d003644803a080164507fcb0805a0800a8b8083ec801e19a280003e080ad8100b54c80161544e8000e080e5210020b4807e702bc0001e620d9400b408022f7018e3c80043ce10c003208002b30056f0800c081494b002af880be08001c10087b480301487ac00f208021b50070a88172933fb4028a0aece00066799c7c0012080260b000b908016026fc4004808030c700a0a48036272c28002c02335000480801367002de0809c08001af080036d02ac390154080005906180081c2,
  0xb18a70001008003fb00a050802a080c0d70003e4808c0850411000044800c08005ad0ff16c80540832f1b00065c804602170800200800c2f02d758801208138eb0021648024a1221c00a04b143401f40803071008be484fc64977c00b401f7ac0002075ca0000a04890c001e0810e49000bd08048287dc000321775cc00060800355007f30801863586000300807b77000340802a09e10400100800d5503fbc4804a072c2800040814959000930803e0800e2700404c800a080007f08008530230a10020081cb070005e0804612ed9c0020083e2eb0000ec8114b4eaec007011445c00a208036f7000b288050bf9048003c59cff0071a08005930259b4801604c8f0000e08000970214cc800a1347600002c07d6c0046080492b0040b0800c080aa3b0006d8803cdc5300009e0800f4300175c806418dddc00202ba8ac0052080e07b0059e88006,
  0x800dc952dd48802a8f1054002a29d4b000065e671c001208003351ba680803c1ccba8001e0b7f6c002c025a5c000c0801f3902fc8480580bbb9c00600801ea1068a3c80860dd020002a020fd4037808003051dd6c48172086a18003057f8280002acf6dc002a080b6b1002e00800a10f2cc000608003a900db60807a0800161041c9c80120d2a2800b4116b600298a88fd0000608024fb02808c800e240ef8008805a7f800027ea96c0030ccbe4c000408070870196bc804a26b7c8006408003cb0054f0807208006a33d6e24802a01b108000608053ab000d5c80180fcaa400680800d8d2d2194807e3e1050021a08038470089f4829c0800373004e34803a2352f0001e153a2c002a08000fb01e78080082a5410000408001f300862880082b4b4800043bf310001e63078c0032,
  0x80025901187880540953b0001e9a3694034609bdb11000018801a5548dc000a0d9ce0001a0804bb50007f4802208168d9000138800619c5fc00c822ee7402d608033d3025ee08018080d10006c082ec03000088803008008f9a3de78800a0801f1b0080ac800208002dd0111e080a60811a5f0032ac80f6023aa801b20803b59006e6c80181bb024001009f384000e08010c100c8f8800c0235c0000a5599ec000e05c8d0000c01b2d800dc0e04c0005a08190bb0000b4802a08009ef6b4f788006c60a74003e022330006608020ef0039a4801c03744c001e08000ef7741b080fe41ddc40010080019900b07c80f808005810066148174301bdc000a080096b006978805c0801db70162d081b00416b000100803c43019d708048080e37d0058e08066030eac019a08f1723000020809c03f908019e080cfd100061c80042be8ac0066,
  0xcf18a000240d68380036080071f2dadec80160802149057840802625e1fc001608000a3080049d0198d9001208176a7001f44800c08002e302d6b4801a080180711276880040800125080015b08e471000e1d521c000c28c9f40012087715900012880a0113b98002041e678002808043eb015f1880b4080006d08000e90b6941022e09ad9af00000c80020804fdb000e60800caeea28009c08010850015508006080025903e8cc80640f94140038021f5c005433c844015408043e100a59c8008941494010c0241bc01c42d79e4001608322690001208044080af8002408013eb004d90801001cd10000e065f74000c08b2145000014803c080503500094c8052083a26500036081560d0adc01da081405d00018081380800ffd054c9080120ec9ac001410db4c00a208001c10237808030079f60017e0803ec3002094800c20d1bc002a080305500616880ae08009eb08c7cc8002,
  0x32d00003c08152630008b8801a01c7540058733e540042080009d027de0800646c70400cc0802e3302b4ac803e0800191d36300818004180000642e59a801fa080034701df74800a0801e4900159081200650700042080096b00186c800e1c2350001e080037300ca2480063d746800b20861fff0001d48032080015d358840807008000c1a4aae0809608002331d04e4807808015f7191364816808000f11d4414800640bac8000c032970007e0800b6f002a0c8038b1739c00360f0d8800de04d8dc0030028544000a0802f29016518802a080033500c6fc80360800517132438809c08000bf19bf9080440238180022080050905a15c801a080036d067490807008212b3000870801e08002650f5eec804401c094002208004c700da2880e40389a004380800257bc34f0826a034434021c6058bc000e0b71555000008800c0800f29535e1080241799180084,
  0x80097100228880727b1cdc006438f58c0044080244d0115c4803a080001d080004f07d821002c08012b5006268829a0804087000c4480d2409430005e2decc4008c08650ab00004c827c0813e7d001c848076028968003815387800220fc18c002c0800db75f5b8c801c5fbe3c003c0800239007cec802c67c62400a608034910174a880122728bc00f24a56f00030cb1a900088082626d000ae080300807f6d0009c080c00801b6b002f40804418fed8002408005fb00a070805a548e34002a094868006408000b508001d3021a2100300800593008640802a0a04c400360a650004a008001390800241023ec1002e43fa3400120273c00030080008b23dde0803e0800edb005dc4801e08024cb00f388800c5b1d70001c080d17d000d38807e4e6c0c013a608f9800c60feefc003c0800779029be4800a783570002a081a8a5000174804808009ef00453c8036,
  0x80286706cf848002080145905889880700a1f280008080089b00975880f008a45c700003881b408043bd00642080cc1a00880042080183b001f148014b2ab04004c0828135000174801410003fd0053ec8010030534000e0800185025a60801c01de08002001b088009c0821857000cd080962886c4003c0800f5900e8948054846d0c00940fd134020034762c030c0a811c001c054fb400662571600090084e54700018081882a0ad000300811381000f10807c020da800440fc670004801ab000030030520007008a402f0000c08006080186701de44801a042980005e08003cb043614803e01d1c8003a038fdc003c083db40042081ee950000a8806206d61c01ea0a0740003e080013900c79480220805fe70013808024115d5800420803217000a8c80980800a990031548058080184d17f03480369df36800b0,
  0x802ce101a63482cc02e8ac01c231b4a80084080247f043850803c05fb1800520801a03148c2c80500800581021cf4801c08bbdb300003c80140b433400820800067080008b37bbd10062c6bd64000a452f28001808363d300064880b6aa9f5402760804ccd0049d080f008035e700803080109ceeb0000c080008901b8588002065974002408085a300a4ec801c08006ad0133d4801807647c004e080c27b0065b8808c08000e32ca5b0844e0800a3d0ff714801208005817426b080360b29d400363a5018000608408d300006c802c0399ac0064587e8c000c0807d630093e4800207f550002e080db55001a1c800e30c818002408001f30800281018e310052080075140f8e4804414fd7c001e08030ef000568809a45f9e401ec023d5400380800f5300391c8030080125f2e1e9480dc080080f001d1c807a86aec00124080001d08000ad10189900d40812f010006b08268080002908000650c210100d2,
  0x80279d0008588012080add5001674809e0800101080015b04e68900480bd39800700811939001d28802408000c70b9280800210bff400460801b3b0019b08006080148d00555c80360800f6b004068805008017bf082d6881380800161029b7880462a6e64001e292260000e0208cc0070080015106363c804e0802fa5000be8801e042b64001e7599900060172b300152082a2b1000404802e080266900705083ec07896801b60eefac00180d7414002e08000e527f600803c0803d970366788032080013900fbcc819208007cf10ca0080a6192c54000667981800249654600030080001d080045d1f440140140af838001eb86fe4002e08004c1006840804408011fb00cba880100801d35006be8804808073e7008ef880360808c3b00213c81320216d8008a0800049054354809204d9000036080625301e344811408011c500e4dc80be0823a1d000090807808000b308001e7202801006008000950210c08066,
  0x1ef1c004608041330104588012080082101cfd4800201ba700094080a47500598880442296a00568080026b0b2b9080600804e19032490803e080730d003674803c0820ee70000dc80167d313000300744f0002608033c1000cec8016080a79300ade8805a04e264003c0800185603b6480f808bc0bf00002c8042080085f3fc03880180c0cb80048082a96b000118805a080017b054f4c802a0ca7f00066080201100070c805e08001df03f798802008000a7232468803408047bf0009c08014083f3af0000588030080094f002008801c08003131bca80803802def0001c0800517004ab880265cefcc012c0800ac1010f7c86360805f5d008f48800a05715c004ec91bd8001808004fd06aed8803c080bc8300423080380801ae3078d00803608cc28900007c801e0ca948001e694c0c0028142a3400240800053041ae4803202e42000701ded4000300806ebf0121e0800c08003fd18fee88018,
  0x220c8001a080043f065044800a4e8cd0004406f3c800060820cc30000ac800608040a30003b080181e54a00016054984002038ec5400c0080384700d0948028080465d03c4bc808008006bb0bba74803008000b3080020b025c25006c0802c090007dc801e0748900118080008908003370273010032080059f01e11c804c085a2950002348006164bf800180803ae50035588074049de000660800eb16af38480100801085031df48050080008b08000951316e5008208000c502a6f0861a0616ac000a080058f250f0880082fca080010694ae8001207afdc00266d1ac8005e041f1c00088f50f400060800e17024830802208054c50020f4803e4cb79000060801139000f14800a0801e710095108014080017f08ea0880300800841a2123880844c856000a8051290011a139f840096080e833000230805e0800107050cac80a40ea3dc0004080908b00180c801e54a3980032,
  0x800373093f00810a0801a35053384803c080c8b700036480820bf07000ce6f8c2c005e0802ce90a4688802c080059501cf40802a0809fdf000334801c08023d5001c14800c0805b67026304806822e3dc001c023ff400201057e400221708b00060080078d00219081c8080229f006cc084080800f4f168090803c4d01d800080826245000848801e080100f0b68dc805e080684b008370807808047dd0356408068db4790007008000f184a71080c00800029080005312f0310110080a04f0071b0803023a650001608000fb03dcbc80081c7c8c00300e491c008a097142d00002080485cf7b00036b5531c0018080050b3a866480220804087001830805608003a10a450c805408015c50014e4801c08003df24479480b608015c1008c38807e168cec001e080012508001df00fbc100a602d774003c082e8fd00009c82e208f448025875a33800bc0225b0003a3783e4007402cf3c005e,
  0x7509800de0805215031724804623a2100018081c4a5000540806808007b5030f1080660807877000484843201d5400082080543b0036e4800e08002952bd2a0804257fd6c0186c79330009a065904001e08008c306c3608024080074f017bf8802a08002c5005064801e1b0288002a0a3a7c006e40aac8011a0809539000614803602ace800526c429c00120bb890002ac5a42c00201965ec00ca080078b01927880440800c91001d8080e2bc52fc000e0803cc700aae0807008002ef5d1bc081465857b400160836ec900076880120800097044cdc805a0808bff004fb0806c382ab8001e08007b5169254805a07f3980006038a840056082d86f00005082aa08003fd00b4cc80061ad9f00068057280001e21e3bc0028080314b000b4c80380801459001154809008a944b00004c808a08005c9009b5080120319e400ea08002a10800a1f0057b9022c,
  0xc611f400d80803ba7061d64800208020e7005e18801c08002f50800871007261006e59b99c004e1d0c98001608000ad080016f020905003e2d394000a61dcfc4002c080aae90011b48052080052700676880a403857002a04164500058028a400006ba980400aa08095050003e080e2080002f074d24807805535c007a028958027c036640005e080170901c4c48102080010100ff00802608380ff0000c480286d51a4001e15cac8003627783c002a033b28003078af680002b7d174004208005f300ed80801c022428000c552f30000c27dfc80080082998f0001188034080065b023b5080260811fd100026c817e01ca8800480a32a80036080ab8900861c8066080052902346080300800bcb40d64080fc0800071080009715d8a900080937a80054080073700d1908012151bd4001e080040900d750802a03f42400be0800053c425a08014,
  0x2229800300800509c1f828801c197df000140802afb04e1d8802a080624b02732c804c8da7f400380800ac1328e5c80123dc618001c02481001b2080121d003f1c80ea08003df07db78801eb9564c002e0800061048ea0815021138002fc483b48009a0278340068085c827000184819208e2f15000020801c7929d80030080025131666880440f0ec000900804451027ca0801256aa0400700800641020e14803c08006ad0073d4804408007cf002fe48076080069d57bc708018afb60000a80801d5315333080980801d7b001480807008001150348608014082ebe50006f8801c080283d01f74080b408007c3006678802008027e3001be8802408012cd02fb708028080031dccd800830e0d10b4001608151ed001218812608a1515000084807202d048030e0803bc30355cc803a08004810117a88012a484f400120a8bd00002080099b0282bc8090085783b0002d480783fe4440028,
  0x81a309000a30804e0b533c001e08000d3080044901278900a008029a1008088813407ee50016c0857b80236517ffc001608001f324426083260801dc500197c805a27aca000ca076c8c001e0804fa501f950802c664508003608000ef01348c8010064a04006e6e5d5000103615f0000c08030a3018a688080aa0d98000c08024d7000c4080821364ac0044080010701d1dc814e31519800260335d4001e080a97f00043080640800133019cc8815c34c290003e0810e470004ac81c00802681021cb480cc080009501c04481be0800cc7029e00801808006a10031d08018231820001603bb8c004e02ad38003208116b900039480242810b40004080273500816c80960448f8003264e76c0046081b8930000a8801808004d50278b8813e0800e75011ea480e434ccbc01f808000530a48ec81a4080158f00299480120dad18004a16147c001e,
  0x81378d00154c80ba0996280390080010f146108809a07b21c006008002931e6234808c08023f91172548022303558003c097e60001e08aee6f000084803c080489b00036c801a080e9030014c8801ca1e380007a3c229c0018142da400dc0894a7700006c801210ae800012572c7c002c10ce2c00ae0804c1b016a18801627629400120818427000df88024080085f0c01b08018b831a0005c0800301379f888018080032b0d25d8801c08018f5008640803e080020900703480be0800071099198821c081b7d90007b0810808001f7019f80817405aca8018008090c100076881da08001c10b712c8002080c8a1003f20804809d51000160922ccf000024803208005b305b9c080065c2c54004e03f7880084080762100f1908012177be4000a08095cf002598803208018c70014248070240b94003e080cf6500117880100814731000738800208006b91ccf64802808002ab01539c804a,
  0x88c440012081aa71001200804808061e1021270805a02f9340206027f50026e11ef5c002c0805e4900082c80240800b0319e0f48004d60a64005403dadc010208012fd020580811a080150b0012e4802a08be04f0000488062080122306b4ac800c0800ae70512e48018088def900004c80240800a6300200c805ad898f000be080808d00a46480420800949001d108008080071307baa0807e0800de73eb5c480fab3b650010a01ccdc01741048f400dc6c90cc0050278914001e080d2a30003a08024080179f0013588048079108002a08d147300001c8118080040900621c80e40800191080025f0655a500c604f890018c105be800cc08019ab001800814adb2124002058f82c0036200000780a1c0804c080044300610880840c07e000300dee40000202f354003008000e90190b4800c08022f71357248042080011b34ad4080180801da5002dd0806c039d7800de,
  0x80327b004e7c804605a0d8000c2d3a500018080004f0607808042027b4c00260800053abe630807819f4c0001c0800a67017fe880c0214e4800b008f968020408676030001a0804e080009d018d8480100276cc000c050604000228a8a8001294e134005e09914fd00001880120853611000234801e080b92f000558802608000c50419748058081357f00033c80020800377817fb8802a0803e7700266c806a08072cb004c20803e077704006c0803cd1001e3482dc0800373006c5c819c02865c00060569d0008408015c10017e8803e1a49a4001204184800780800e5924fec880040cdcb000860801d71001dbc8016080017501fe7880360805df1008c7c804208008bd16e798804a07ea34026a83eb2000b40dba48003ac3e484003c087de6100003c8078081428100012c800c081d2790012248080080018d08005d100dd2d002a080281f0129508024080048b078f8880e2,
  0x5c21c00f6075b3003fc0a08b802c4177d9000a80802f090591a0803a01f1ac000c50dc3c000e08039af0604b8806c080364f03aae0807e0811e5d00190c8070080229104329c802a1a19f0000602b224004204c6e0003608002510ed4bc800605731800306c48d8004e080689901262480360800cbb003780806c153a68002608000d3080017f0aaf8d01180800d8d021e1c8080088d44008e08000a308133080020800b110156348028c782f4008c08012d105c9b48052020400017a08009710aaae480247e990c006e03df7800a061b918033e08017d5015f348036022cc0003c116948000c0abe900072c30d040048092b1c00d20800a6103ebe88028020418001e087119d00003c806801ae7c00cc0be75350000048072080101f5303c080be8585c400663e2638004408001e700e990810c08004ff0606a88002,
  0x800b5d04ef14868a080b4350019a880a209516400ae080019908005c90129990022080051b9ba444802a0d2b40002c08164fb0007d8803a1b543c003237dd700030080127d05843080520615b400081000097261e0c803a592278000e10d5b400666bcd20007c084d8d3000048802ca435100034151ae80042b8688400660800029080016f0c9d69000c080326f012780803001a3a00006098a2400840afe24008a259a880038028dd803a2080017f174df481320800061cc6be08022083fe0900006c80543f7ca400780e187c00420ab4800006080004fb7e1fc803601d4a80042080424301bfe4802c01a45c002401fe1400160dcd880008083c2590000c8802808058d5009498803c0800b1b0e1960801e1c5804001808011e700225c801a08002ef007e408138080813b000850801c100008b189228806c0800053152c40800220579c0030,
  0x8005b30202308028376b0000500808f23004be0809a0ce46c00560b4e80016e54349402ee03ef180010027df8003c0249f0002c0800397005d388046714aec00303e6d2400127fa5f80044080544900f1c081240d5c7800480805a290007688074080036d1b5980800a080b8a50001bc8024080260b0cc42c803c08000c508000d305976d004e08010f305b8f08140080cc61004930806a0800a85039114804a0800a491e68a8808809f9f750000188090080175d239fe880928b89dc005e08013450024d881fa0a7324005208000c1245b80800c0800199080084100dfc9002a64c4dc001806aa340002080013d011620801608025810cbc0480060803c1103e3b88006095531b00002480bc080bdcd001424803008027a70b8c048040080103f0017dc800eda96c80048080f47f000fc88078033b0800580200b80006080023300fc9c80320808095011df880d608003130439d4807e080012501236080aa,
  0x412d5000160802ce9003c848006080006508032880540b1e10000c02d1c800620804289000d2485aa07182002e220000075051f4801e0818af30005a0810e0c13a40014080319f03cb2c8036129ef0006c8118b8004c08007f7043b00801e08000bf6d410c801a1cd4700024080aa15001c48801236330400160801181002d788030082b41500013880200800b517ac948800c0800727010fc0804808005ad00475080540800709005f98807201fdbc00700804e91002c048018080042d64428c803808004450064948060635e840064115d6400fe04dd20014e086566f00002484dc0811a23001dbc800608dc03100004080400801df500b64080020800f5900230c804c074b44008a08104ed001290802c102f38004808080e100adf8805a08071db005e9480280801bef0930b4801203288000422fd48c00421ccc68006e08009c70059e480f0080d9510003ec80280a1409700000c800e,
  0x8855950000d0802e0802f27001404809e3071c8001c10cb60023c081ea1f0006f8807e15e3ec01ec068e84012605807800240804f2d022100802241d0b4000e0529600016080007fa481ac808c793c04002a08286b1000098806608005f30c914c801c0800455ddf3dc80620806b2d0017c0801604938c005a08000b32db760800c080eb5b00184880d8080708d0002588012041484001e0800355226ff88002080043f02df8c8022747330003c022c38017c080003d080022304438104e60826c8f00068c82220f3790002e15e85c0032080637f00041080460804d95006b94801808021c7000a2c800e08002f5026a688046254b7400021de5e8001e080e5070012ac805e081005d0003f080127c01f4006208063d900a16880700626e800143fc760004e0805d0500364c801e080d6af00561880129fa73c00840800a75005d348004b7318c008a084ef0d0002408008,
  0x1b1f0800926f2e9c01c8082261b0004ac800a08001cd554d008062080a30900c9bc80660800713160ab0802208319c00481b597c000c08019490169d48050080a53b00077c804e513a88000c0808d0b0002908028080071f0055e0815c080004308001f305f5c900120800f590230ac80021fcc0000180ae77000e206140400320801ead001478815c05903000640501d8000608378ef00006c804e080013300df808078088b6fd000090815c85243802c436a590002c38ca58000c080078da6fb2080120803e23000f4480340800251b7e82c80063f928800f055f578025205640c0074239f9c003a5fe2a80014080040f014cc080246b71b8000a629eec0042180000508000493f8221404e080a87d000a5c80c0081a0e7000b7c80261f3e8800480800cfb00f118808acb9f8c003c08115cf000524800a080032b077d48801408084f100b26080180827ee90007108060,
  0x3fdd2c00c0c61cdc001806c6ac004009782fb000024801a835df0000a08013f323298c808420a51c00722d97b000687ee92000640800c1108f1a8803e505ec400460801cf300285080140800a6f005078803a08009890029ac8020bb02c4002808016cf2458ec800c0800c3101be948048080e1ad0009e4817c08b6f5900007481c21c4e00002213821c00fe08268c90001c081d8080bd1d002550803808561b30000a0807008017330033c0806c035e08003008025b1003af8803808043af01ed1880760805d310236648006392be00162080760300078c805a0802755008b0880083a7168001e0802351007094805213d568000208001bb080042d00b255010809aa2c001e080c6f10097a8800408332bd00006080840345480012080293f00069c800c08015d70a86e4806e0800409008440803a0800067049a4c815632aea00038080139d002d50834c08136c70000d8800608009ef01c7dc80a2,
  0x83f46f00033c80061c7760001e1ccd6400305668440012a0866000300799800038080043f0042b0800a0805ed9000a448024080b54b001e3c80082ecacc001004533c00060807bf10007f8802a080329901ff74801408323ff00004c80463639f000c608002a16f79bc8030080028d080072700615d016a02f8f002020801279007d7c80e001a9fc011871733c024602f2b0003e03734c00ac08058a900ed9c80240474b4000e566c08008a93265c002a0811a5f002f9080c45122c8006c161730001a3e4a240012030cb8002a0800859001ef4801208000c5063c20800a0800dc9001fd4805608002c51583e0811208004a9025aac8396082ae53000a50803008000e34f7610802021fbb00058080006d0e3400802c329d98003422314000083a4a500034157c980044080011b0dcf40802a24bc1400600809f43001c0c81ec,
  0x80c0910008ac8072064170006003fed000140804165038b5880160804c61000504805608002590099508154255678026408021b5000960845e081497d000fec8018122be4008a85fa200016170bbc00320801cc904ff90806607a77c00be0479b8000627897c0020080160f00119c801c08006b900ea9c803008a03c00380801951048e8c800608000590c32f880280b77c80054056af000080800bb71312a0800a1022c400200b3cb40168080010d028c34800405fdb4005ca116ac00220801a3f13b01880781961b8004a081fd5f00076482e644833803b6080279502eedc802a0801999013eb880840801525028ba08004080014b22b228803c080112d00fea0805a081d0590003548066021660001e080109101584c802008305cb000a04800c0803bd104659480281b13bc004a444f9800281593a8003e27d3dc0034047a3c0024,
  0x6358b8003408003554ad4e080660800b9b001584800208002dd9b29d08022b53bfc000c08000d305904c80780846caf00003c80c00893eb700002480060424f8001404bad000100800f59024a508012040e9c0038c084dc000408007ed0269dc802008018350032e480642aa5fc0030081816700009c801a080a4f3001da880e8080cb3b0047b88002080faed0003dc86ea0481300094080417b00d278801820bb48003c10fc800030080098936e2208066022bfc0026090758006a0b4594005c03526400220603a8001802eea800240814395001440804a08000c13284d48022080457d003378801a0813feb0007b4800c3327640036071b9000900388d000221b5b8c00789c867c000c02ff4c001208018850074a0803c1c0d88004e0802dd30007bc8018083e35300044480c221936800061a9584001008064c100b7fc803c,
  0x88d8c00a6039030000e01fabc00220ad3d0000638448c003835a3a400360800a8132afb8805402d5c001ae08006d9400adc81e604e01800240800b9909f3308048080011919284080800807a7d003d4080120805cd1014eac804008047dd0077f4801408168f1000c04806c08f624009a5990b8012601a64c02ea39ad98001808007f7018838800a03498c0068152374002e0807d030002b880c861fb88002a08013f31816f48030033754005419c3f4001208000dfce98e8802801de9800722d66cc00420800295039f30802a0800c0b001a4c806208071ef001108803c40000029f84c2c0163a3a64003c2ac7440026084f217000230831008000534b59d083d4080028106a3e8827c0806b2700a37080307487300036d75a0c0016048b28001808001cf0bd1f88014085bc2100010080160801c7300083480202dcb540006,
  0xcc5dac000c08062ff008a34803c55191400120800ffb0a76c880d2080a7b9009d04804c080986f00a40480240240cc0012080040900fd80801808007f7003990804e08002f90b8434809617fc280110080021d19ecc8813c654ab00042080253d00087c803c08090230002ac804223ca30002a082998100018c803004b65400203736e4000a0ca338002a2ee75c000e02a5680060080103d00b5d8800a0e00f400ae08127bd00022880d408037f100f0a080ee0b505c00920803b5f02a6e0808a080c0370003c4801c21627c005008003c709e264801e47d1780034af6c500060080fd7b000db0807e08003fd02322c8198080262902094c80f20817c590002c0801e03745c001808006ad0a3bdc807c08010af0010ec802a08125ad000108812c08038b70067508042081773b0004ec8410080606b01f70c802803cdd4003c2398bc000eb3874800541910800042,
  0x64ff00018080067f0071808060080002913a740c052080315d048e94804808491cf00005480182785ec002a0d9008001808002b32afe588008022d9800281b01f8004808003df0111a880267313bc008e0800b1106b280803208002235bdc44805a149d680028146208006c0813f6d0018c0801245647401f20cbcb805700801279003c788048080028d006618812008003fba49a48802a08be04300008480140807d5900237480123e2da80018080055700ff88800408003fd00759080500800821007c308006080df0100169c809c16c6dc005e08009857d4bd08008080e0000485b78d00012637a9c000c2783fc00364de17800220801a51001efc800c080144d0037a4803608001d30f6c00809808a1645000050808a030434004806cafc008a076d4800400f32b8027e08024f5003034848c08013f900223c803a08022db001710800c08002691b1938800e,
  0x1d1f40004c0800277006a9880e40ec1600084ab1488021c190260044a0d386c01b00e85b4002c2d1bdc00040800757011e448026b3f3800004080028700b058804a0843d830001dc800608006530027f8803010ea88000c080dcb70006a0803a055c14003e10549000363eaadc009c082729300011c809c0a5f64000c0803d1f00065c80280808477008c9480320801c99058a1880104338180014197d80004011af0000620806305000794800c15a13c00244ca704001008002334af1e4808c08006416358c4800a08000c508006850127b10038082b583000aa0806451f3d8005404b15000501647b0003a08006cd7adeac802a0ad028001a06fbbc01e01e0974044e080004708000953af669024e196a14002a080010f032948809008012bf001d4880160819d59000834804a07ea28005e080179b19e714800c08007db002d3c8032,
  0x8002e700c1f0808289694c012c3a15d404260867a0300004882f6086eea900010c802e082620000245bb5400040778ec001a08003e50cefe080d6082d32b000114800808001370c8b9c802a04a6b0001c080f1d5006948809c0800a490fada080507f5280001e08bfe6f00002c807c1082ac00740700540088459474010a1d72c000a8af20500004083683300073880aa0802c81035c6c801c08002a1005f6480b60269b000c4303ee800a40802ec3007d608466080365301a3dc8078080c8a1000e7c8020080e2d90004c4800a080024b01c89080147e8858004816a398008a083e3dd0003ac801841db2c002e0800293009ee88032080033708006fb00907500a273e1d000ca5b887c00c2183458007e08001fd0eafa48004080e831002a54808408051a1000b04800e0801a11000fd0800608001b7030afc8004080076d73be34801a080b88008e080385f000a448056,
  0x40d64003c0800371188e8c8080082306b00134c800a052e1800144b0d70007608019fd012ef4800208024af0014008070020d60001e0807dbf00a50c80662237b800380db4e800160802ccb00075c80080802c6902bb4c805202df48006201a464002804e80400543d928400b408002dd8478b480122ecf800060355440001e080f7ff001df4802a0eea7000aa0847d67000064802208000b301a3b8809e0ce68c008abbf55802dc0800be90912508016081bd99000c3c837808046e501305c81fa080018d08001b70092810034080c6970007f88090036138000e7b47cc0016080007113a970808a0805bfd000b1c801a08043f10017188040024288000201b0bc001c0805471006f0c809808018070064dc801e0800a3d0620c08016033bdc00120800dab556590806808057af0167e0803c080051b00cba880121823bc003492da440018085dde70000cc800e,
  0x1c558c00822d7830005c080038f0e40e880ac080006708003cb051b41002008bea17000080806c08191110003b8800a0570fc00c00800511786804804e080f87b000888833608039e500311480ba9d834801a408070ab007cb0804a080843b0041cc805a307f58011808000e30225a8800611ac2400c0080392901d6c480140c91aef000004803008dae3d00001480ea080151f00ad30804c8e6f98003c1dc22000200801b731d5ae080345f6f28002604b4e4004e08016cf05f2d08070080094d009f3080060869bc5000174800208006a10aa5a0802a096282f00001c802a0857b270002d8805808029e90011288212586ae401500249d4031221b8a000220e6f4c00182ab3c400963db480004e0542040012080cee700594080a4313888004e08077a7000f14803a081a95700022880b03368a80018086a24900009880160800251084e7c805aba9ca800261b34b40004,
  0x12b2e000b68b45b4000a0800ddb743ca08042022af40038078d7c00180801549069944800c03343c0004080616f0054548194085ad3700007c809004b86c00a804081c0210080205f03aa9c80480826ef100008c80720802afb0006b080420800ac103f0d4801e0800119101b70803adaf06400240801709009c24804215b0d000440a574e5000008802a0800e5900193c80b208588d3000150809c029a48001a01b3dc00960818895002288810208002411984cc80d6928f9800780800fa304b978803c08000950df2c08002090435900002c80043e4da40056080004954df18800401b180003c0801b4100ac38802a0800d814dd5dc804e080044914d018803c08002bd099420829a081f36900027c8240080085d02d6cc81080801693275ea4801e080a6e70056a0800e564ebc003606c1e8006a15272400380802b330439e4809018682c0018ce4964009601b1880042,
  0x13e7c400400468b400ce080afd500346080280800989003150800218743c005a0831e950002a8803c0800509007c60801608008a5009144806c08014210a001480c0082402f0011c483c0080f17b0002ac80ba497e08000c1bf030005a36abb4003e0800e714d2c60818408010e704ea98803c7094a0008c03dc48001e080033b0300d4811a0382d800ee0800047080006504950d002608082f1003b30804808011813b29a080300809185000bc080240801c4b0014688012041df400283facec001a0857dbd000170807c08003fd004188803e076dbc003a080193301dce8800260cc2c00281fb27c000608000a351a608802008001cf01bcb8807e08001eb3c640c80d2550cd8013808005ab2ab278801c0800bcf00d5008006080243d00072c8092080002b080005918f651000a08016130151448144080201b00135c82100884767000024804208012d1014d308018085f1d7000120803862b190000408214ff00010880e4,
  0x46ed00034080033b16fe18802c080829300143080dc08007511704788006081f7ff0010a48014158ccc008a182230004808013ed02e040801c084f4800060ac584001408000670800071061d550096890678007e0800f4300a8d4800a0803bd7001518804e0800d850010ec80680d567c033002635c004044b5cc00120228a800080afb93d000008804668412c005a081afa50002b8803e39d1a4005e038be000680808c5d002f9080240c0778002208009850ca02c800c080064d012ffc815e0802735069050832408001d3881a88801008000e90ce298803e01eaac00122dad4800b42e1f80005801acd0002a0800301061c7480d2033a68000c080425b0005408006080121f001aac81140801afb0135cc8026080039703de4081980801d3907fd5080dc5847d8001801e828000e01b70c003608038e10125e0807008043c7000e40806e66beac0054,
  0x4179c8001608001d314f0dc809602274000a408009d915de2880220667d400d208026290a99b0810808000bf080037302fe81004408001bb01934880280822d51000bb88062bffb3c00c4080146f069edc82e80800a9327f96c80660808dc50003c082a0592380000299f27400300245240058338ed40026080022d0800455008da10042060dcc004063498c003808169f100016c803608000c70733408072553c6c005808f82c000e0940801000010805a0dad74005a032f68001e0805b190005fc8030080477d016e64804608000c508130080260529f400780ab0040082029f400014080eb6f0006b8801c087ba310001208014519f5800727a9d5c002a081b7cd001f008010081ad4f00096080860c94fc00760ba6480336081241300176481140800295025ddc80140802fdd0a98bc804e080018500ba10804808000e30b590082ce0807c190002ac80320800463013d008078,
  0xc45d84000a021e28006801e628024c08000a70800223023f0102be366e14001016ba1400c83e909c003408004b10963fc8084c070440002080002f1c6120807c0805c4b0228788036080ba41006354802a0800b8d58c0988078034ba800920800e09071f848156a5f6080058081183d000d98801208012df12b94c80427cce9000920805ea500526c801208047e100b9188016514014003008001eb2a1b54804208015c1000be8802c0803c9700d1208064080188522c4e881c4082d0c500019084122272a40002b38d4800040802ecd0019e0805408086990020b8801408015b5000c708042088601d00007c800408009c7021ce4802ac23b5000969caf5c003c0802f290167348038080748900097480040803c01002a5480d20711f002241493c8002e351cfc00b6080001f08000a30807a100365beecc001c3b4d44003817b1e40036090d497000020801c080001335d6a88008,
  0xadccec0060080187704d9fc8042b85b0800b408124b5000250810c05c718001a085d39d00010c809a0800757297a508044021ae800340b7540000206526c00fa080e58b0004f88074080008b08000e507c2e1001c08053db010e18801e3015b4002c080321d08da0c805a11a0e0001008270310005408782080e6ab0041b48046290c700008182b600066080091d0067fc800a01a040005c057d58000a0818ed700009c80020547100018592240001008000bf08005f30355e100420800a8100fa14800865a6ec0022080024b02f178801219251c007808031ff02d744802a0338a0003c08064c9000888801208002cf00704480020803fcd0005c080dc0800c3100505880320881cd900002c80060817a8b0000b8805408006c50577308028080ca37004c2080481e0270016e0dacdc00500817d29000a64801c08084830051b480500800c2f12df1c807e0802f57035140804204d0bc0120,
  0x8028d904376c80d217a0e000060801f9d013a9c803002690c00220800b111831508062080003b5f990c803a0d2fa8002a7c4e4404bc08005773a0f148152072cb800181686f8002801d41800247b1ec0008008055970038c0800c08ec880030238658006a08000df08000f109fec5002c09e62c009a080038b00e2c8805a08001a50805a48012080023b49269080802253500010c2091000320800119084644800408013bb01e06c802c2335dc00060ea4a0002e080094d11e134802c09963400100805d41001704811c0800ae515b4d480e2cb463001ac1c9c58002e9086dc005028036c0106080099b03bf10813e62eaac004a08006d30441a084480dc830003604983c000802173c004608001eb08002f904c069003c08002e74dbe30800c080004f02da68801e04062c000210000bf086608800a082f5bb000054802c080eac5000d548018,
  0xb95c69000004800c5f18b4009a0803be30049b080020803dc900427c80dc055f1401620865fc90000908150085fe850000f083f057cf90001a0263740006071ed000121d4c2c002ad842580018cbb97800723e12a400101b6ce40030019fd400248c09f400205f9dbc00548ffb94003003ad6c00d20800ef90012b0818c496c88008e01ce6c00c65eb930001a10031c004e42a580001607eb4c00080814bff0002ec8030080274d05d9948028080034738a5f48002a9a4d000063d3184000608003290060288028080032b019788813a08054610079ac80363581380370340818006c020490026a07f5fc00f008003770800565005e1500320800b03002c488006c5a03400100801e49001a04800808044fb00097c800c08057d300193c80220800517496fe0802c22bab800240802be70cc8c0801e,
  0x80007f0db2c88006295eec005e041f70000c393ac800260850abb00004c816c2e70c400120800f29592ef0809e2309a40036080bd190057e880120801e6d00319c80580859cad0000cc800e08005fb01fda880700c0858008c1e0ce000b2a53dd4017415fc5400440397dc00ba0800f95034618802a08129dd0038a480be080060700e9e881ec0ee0b002064fa95c008e082248004202b704003e22cb58004633903c00980444c400060800dc71c88008028d2f210000c353ce800080a9828000a080c14500497480380806037005714804e080003d08000bfb76299006c1224b0003c08029a1004fd8805405549000040a52e800605e4628002cd2bb90001e08148f3000464807e068888002217d06c008cac98dc006a08113e30000d881200803fad021588803806eba8002a0801c090059248084,
  0x1d660c000608033830183708090080125300d150800c080b947003c38801008000173e8a28803e08040df0296fc8012662768000a2b9b84003003ff2400720a93e0007e0808c530012248018c3788400fc08090530084cc8168080119b0308c482e4081b3a10014d481000b14a4002c0801795004da480120c1418004c0814e61000330803c42c498003635c7cc001e028cb00026149d1c005a0810f51003a70804008091001fa0268540052097cd1f000018804808001f70800287007579004a01d80c0072080018d0800265023d11000a098cac004202ed2800560814e2d00243480540b5b1400720807151005d4080dc08018df00127880f0082e52f0000a8844a03195c0050d82624004e0802fb300056880067739240088080017f08001bb00dfd5000c02cbec001208000ef080035f013b01005a0803d4300065480502ab5fc00480eb4e4001e08001333faf608024,
  0x37f578003008f0bf5000018803ea4dd3c0022230688000e080222113f24c8088d6bdec07704eef84001e3020e0002a889e4c00820800e090119b8807223681400185721840024080024b030c0c801e2fa3300006d269b40032024f40003c087fddd000028800a080092f016bfc80780ebb54006208035c3000d00803c059bb800720359240012874d80000a7e71c40020080015b0a5e3c801e1adf50002808000ad4a6ca0801a15bdc4002e080044f094950806c083fca10000a8800608011ab0024b48020080172300d26481980802e37043d2c8006080268f004850805e0c95dc01448471ac033e08002dd1c7dd0807e6358f400c4b9e8b4003c0d413c000608005a724a338803208d2a31000014800aa64cd0001808023b1001bc0802c2e4678007208004e100357480a8635e3402441dfb140098,
  0x80fadf000108815808003ad01b15886220800b0300320480a4027af4001c01e99c0014080010d010f548054080059f0530bc80104af394002a0800943012270804408019ab000a2880160800a630019a4800c080a4ef00dcec805a0800607013170804e08001bb01a3f480325dcd30001e08b5bc0030607e940028043d640002080009d026c808010074fa000540861cdf0000a8803c0441c000440805527012fe880521e5d9c02603c44d401da08030790130a08478080073701e6f080aa08010b100165480280472440002080030104a038801ea9aeac001e0800d0f024e50803608145e7000704801006212400120899e51000060800608049ab0171b480560800493005168801e0222a400223148380008190fe8000a0802b97000aa4801a084018f00007080288c2200001a0800e5d063184803a043db8003c080358d006d20802a0a00ad100000c803c082556b0002048006,
  0x8f49400341cabd4009e08e2dd70000508018080015104f300800406d368007e0805fe300504c801e0808e8d0008408060d1b50000686435d000e208158710003fc80660800083080014b0f9d21001e085fff90001bc802407157400b0c0a96c0012813398001c0abea0000e080089f0097fc804008002e708003f100ab0d0006031938007e1f12ec0018081188d000a448068081244b000a0480400800bc30013a48012080d26500061883f00800db7004518828e939ccc00e4039954005a0fa6e0000208331cf00022c804e080008908001b7213e0100300800175080017b0ba3a100420800641009d9c80040800a8500159c800e7f9ca800340808ddf005a90801402463800b429ff0000960801d410088648004043be40098080006d08ef6c804e08005098a6400801e8891bc00480822c4300094c8052091330f000030801a067594002a01c3180058080025f00d3f8803e080e653005bf4809a,
  0x804f09002cf0804e080daf50015348058080085106defc8170db7ea4054c08031ff001e4480d6033a80000273238c001e1c3540003008a6ddb0000208028092250007e01cb6c003c08011ef08b6ec803c685014003228bdc000060800a750099d48016080824f000318804808079a30005e8806e03e2ac00c601ce7000280800047074340803e5eaa14005e08007cd73afe8800621fc84002419ec5400f2037b1001685f948000580801f490b3f10802c08070bb00024880a008004ff0064f8828a08025730642c482526dac8000101916a00030080028708a000802a100001d0fd53c805a08211bd001128804e08cc04001e0812c49000ea080d8084f00d0000908002080134509d88c802a080009d474e088082080a15300e6f48038082baf30001c4800c01f07c00640850183000384801e0813b95000ac880140802fd108f2a08492159064005a0813b3d0001b8805a,
  0x8718a500018882284eea98027c037730003c7c3eb8005207c37400d208112e50001508038861b800010080283f00072080321461dc000a069cd80060080dfab007e1880140a46000034080006b0484088024080003d08000e9058ad1000ca04088005a6b9e8c000c24885c009605d3c0000208001af0a6294800a080062b0d0c088038130a3800840bebb0001c043ff8009e0809faf00101c81560805f570034d0803c0800617005de8876e09ac9b300001c80100805cbf002334801a688b68000aafb5c400720803899035970803c0807b5500ed18800e127edc0024085743d00019c801e0669e8002e0807993019efc8018091704001e0a2ab0001808001751101608048080025941e1d080240800d13013b78800c080119b006390800608062db002a24808408112eb0018248012080a7bf003ee880ea7cb33c00201caefc0042080c395000be08018,
  0x86d05400064b18a8008c0805cd7006f5081da056c74006608028db004c90806408000f109e0e8804802b2d80044080153704ec50800a08008f933c96c8002c4bcc8006c080146f31a3808004076698003c08000c5080015b02fa01006c34a568016e080398b000b6482ae0f3830000a01fdac00da18f2f8004c3f14d000380807eb9000920804c0801297006b5880320299b400ac09870f300000c81ac08e5f4f0000148066080750700137880882ce12800200824cf10007a880820801ca5058944806c08fd24002008016930011bc800a467b98003c10d970001e080efb3001cd48008085c41f0001dc80280808c6f0084cc80ae086b3ef000138801402a9d0003c42e548004824a628006a6175ec00fe0801a1700ad6882d60805fa10057bc804e08001af0093b0801008005d10f2190812008001610b1c308042080b5ab0004a4802008008ef015b448022039f180008,
  0x2a834006e0802a83001078800408003370e7e10804808000950800167056881007209c9cd900000c8006296070006008001990881d0801208007f766caa48036080017f07af4080020c41a40088080009d08000e3022525004a1f5b78007c0800c734fcf20809811cbf000788e0a80008a91c2dc010e08031990006d081a8144f0000620800de501659481fea91b40022e7fc16c00460800029091908809208a53c0076083d9990002b88012080486b00765c808a080a5a3003870800cb1f3780002080013d015604801c089b5c001e748380000c0800e590011b8801201c41c0018080024b209bd4806e0811be7001d78800408046e5000390800c30f9a800181184e800c808021af000ff8803a080285d001f5c802a08002b32c3b50801208129070007ec8032080118300401880ca0800b9b002cac8008033a1c02b80801b9115056c807e0805a29000a8880880a76e8014c09789ab000010802e,
  0x800eb10061208014065308005a08014b136e38c80ba080122b00b6b080100888e4f00003080380800035d34000c016080185500c81c80060803a1302bde88042080161b0306b48054100002b10c38c804808052ab00657c8072082fcb10003a8801a08128e3000104806408063eb007c74800e080927100679082c4031dd8051c0615d0002808000b34b3c008018085b3310000308024080035f01b648800e0810271000e84807826cfbc0046080c27d001650802622c3dc000a074190000c0800305007ed880d8082c053000168802a46e86400020807e4700ac708028034e60001208004fd00f5c4800c080e80100183c804a469730002a52dd34001e080011915a0408028839eb0004e2aeb7400ea061500000c043ed8009c05523000121315d400480800b03001af4801208027d1001f08804808007b51599d8802c080035b6bbc90813c0800089042a6880980806113000538820a78506c0220,
  0xf9be40024080013900edbc801608000c108000c5050941003c8e9db800740daea000341e6b580096218f7c01a4080206501073481c40800dc703913c82a4080479902129480064a19480018080759d014748808c79456000106a794000140801a210055588010080092b003b888068138268000a08001bb1443fc80145df58c00541ac5dc00180b6ac400880ad09c500000c80e615f8a800c4080b1a9009750800e087b083000094801e08062d5013658806a0802383005e2c8012080078b014ca0804e080064d080099b0024cd01d003e98c018c080092f07178c800c1284c400880c306c007817ad8c01e20c64d001b605ee4400040854fc100009c802a951dc800745ab180003408025cd0020b880240810c87000150800e080164502291c805a0800bf554fe0080ac0815bb9000408801e080334707f8248038885b44004608025310ac530801e027114002a,
  0x9050d9000038802e0800f5b000f24805c84925c0040081c67500008480e60843b80286077a9c024208840eb000128801808004c1004ef8800a08011d709362480020800ac1006b00804008002f5028f80805c080002f0800043085a49005808005b30dcc68803e08007bb0053fc801e0800e7d0d14208070046080008008010690011808084081854d00108880280804b49005e6880b60805fcf000f4c80b21b265800600809f8900d0688032080529d00037c8052022bf000141704f8000a080038f05eca48018069dec004408103cd000d3c8070080011908001910126fd009004c92c0122081d3b90006c8825208020270163348292080009d08001191c2e11002008fd73f000010801c5cfc88002a08007b50040148056080b66f000518811a080316d0078dc819c08010c900a1dc801a08d24fd0000588054088e7000160806d0d003ef4801401a264005a0801b470008c8802e08006a100c9cc8036080002f08003712a0c01003c0603180044574f000066,
  0x5b5a6c00040800e7d1f81a4803e082245d0000b88060080116f1cee1880c608019fd005b9c8060272f5c0150082819b000064807216f9480024080002b8ac50080546e060800220804f090003e4806002cdfc001a348fa0000a1b8d8400207fa464002847c9f4001e14bd40003c08011470339d880b4080221b0280e08042d6cb840060252fb4007e08652330001e0802a08006d300423c80ec20b57401b4080051504bfcc8392059e780082071b2c005410c95c004402e0f400220802d3b040230805a0801b55002e74801a08000470800053119d89001ec9be040016081a75b00012080300800fef02ea408008080313905c1508048080056526b6a0803c0800aed051518808e0800617186e1c807a080013705e988803a0421d400aa080092b001a30804203e36c002e04d190012808016d3000be0807808029d70c9a9080220800295032b8c80ba0387480020,
  0x8093550002108024080bc3b00208880d227534c00061f0c0800242640300008070fc00034db9f48002c200000009c0806d0f01916885fa754e640022d241100008933580000c371e18001e0800b29012664804007d004000cbbd33400780976bc006e08000e5032b18815cdbb3b0009ad92b34001e080766900192080420800c950062dc800623745000241344a8002008016eb013018801e081d3950000a480de0801f01030a1081b6389b240142a379a000cc080071f0f97f8801808d078003008001e7080040900bce9004e08022db00ebd480140827e17000ee4803608dcc45000038803a2813c400020803a6d031a9080a26521cc002e080015108003a9021931000e08006ad15400480b80808eab00072c84ce0804cf301d1d8800e0a666400a611766000384230d000360381f4008e5160a800120245640014,
  0x8003b3c81044c01082afc4002ccdebec000a05f5200030080011b0ea240801402af08002a0801d4b0bcb0c801e0ff368001e08000d302d64c802a081b569000358803c080195b015500806c04c94802d61db3dc01920805dd301f56881bc0ca5a00028080282101a43080420459fc003608b3e000360e08ec005453624400aa26b4c8004c080011930d3e080060873b4900009c8006080199702a288805c080486b0165508280080801d01683080200800d4f0037d0802e080708700a5b48020422f3c000c04e59c00602e9d5c008e080023b006f008120080139d024cc08008080163d0b02f0801605e59c00480800097287a848080080030558a084801c080060729cea481b2bc47e800de41228c006402795401be080064907c588802a080435701c604802e0802507000cd8801a081f47100145c8004086b71d0001d480846c4bfc000e08003b30451b8801c,
  0x801ec1002bd480cc08007370032348504080d4690004d4803e080035508005d5008819000c080011b07dba0802e082f42500006c8098080eb61005bf4801e04be38000c0ea04000100801c8b07c0e08038080044300373080060a2184003c2f2ed40018080329f005864801e0767c0004c080127100985880180800035080003b10381900560803079000bcc802a10b128002a1464ac001ebabb28013c08009230658b080208497d0004e080052f0056548046080161b010ba8804e195da400144cefa4001e080d5c70008c8801e5ef2bc00040802b4b0015b4803e08015bb006da88024080018d034a80801e08008f900cf1c80b208000d315792081bc08003970998e88222081012300186c82d652bf7800ea080496d0031a480c00ee854001e08001910291a880780831e170004388002100014b03775c800c08047b1006e9c804c088eb190000b48014082207b0001cc8054080e177000874803c0800ae5036b548090a5da240018,
  0x296430006608018f5000b64802409d74c007a0810765001228807e04621401140802e0108554480b22032e0000808020ef003f7080220811fff00054c8060ad10240072080230300db1880240800f7f13d76080de0424a40134420c34007865714c00164997a0001a087fe11000044802808284ef000e34800e0901400084080011912e24880941acd300050080003d08000496d6fd1004c08371f30000d88002035c3c003c0567ac001c2889fc00b4083284b00006c809c022e3c02480803481010e7c8106ca7718011c33f7f001009914700014ae3d28003a0584dc0048080041b009894807a8e6850001e68eedc0010080260b0064bc809208081a700665080580f756000b0080169702de00809c059b58003003dc28008e080064700bb5c81980801093029d84801e1052a00008080226300fd70801e08002f58d0a5480a0,
  0x54bd8800702b1bc800080800d0303f5788090080086900e618801c3fea30001807d04000aa080059f00fa54801c18125400422d3c90002c0800c310efa08812c0801d750036808028080a111000990803008172030000f0805007dc3000400804eaf018090807e08006ad0f146480f21944d0059437d3680018080580d000508803a0801b9103bcac80200b221c000a08002ab8d45308024d8aba800180802ac500ba48800e0800ec30373f4800a039018004a08035d5021a548016084766b0000a880a4a71e00001008016eb1a502080cc080e77f0002e8807a0a29ced00001480640805b4b0095c48036024120004e0800dc90275f48024080028317757c80320800a610045b880280800ef9002f2881680f50b801100a6108007c0800bcf1af760801410cdc800580802e5b00f9a8805a05f7fc001a082ca000ac0800a6f31972883924158140030080028742b194800a,
  0x8c64f9000094800a12402000e008058f9003ee0840008000c508000d301ae21023c080bf5f0059f8800a0baa8c00600605f400480803f0b02697c8020080baaf0001ac8036080153700b0f8800601b34c00d8080035b08cd3480361cf8d00010080005308004cd0991b1008a08294850009e4803804210400cc0810c8d0032d4800c4fb17c0018c6b26400600801a6b002404802208c95800240802851002b20803c0805d0500034881a6082bf67000cac802408010fd000e6c80340688bc00a80804e9100117c801a08146030009b8804c7c6b90000242a79c003c080a29b00728c80520800133045a50801e06528c001a121d80009008003fd080047f0057a1001e0801aad01058c80ee080019111e27882722bb0ac016208b8ea9000020815c3284f800ee74a1ec004801b774000c09a794000c30774c000e0838611000170801008021b5012bd0801e06501c000603a1880008,
  0x800223080043f00863500f80a93e40076168108003c031da000504d4c80000a04b27c001a6953780012080728f000914808e08003710050e880c2080230301a76480340885b110000b4804e08018d1032010803608041f900e61c80240804b3100b82c807e2643c0000e038b04017e057288020ccf09700036021c0400360800f67034ac880165777340006052f8000360800907026b2c807e08005db013128800c0800409035100800608005fb00840c8054361a34002a08014cb0049f880680802a250a19988168d3d9c8037e08003cb33c20c8034080089f0148748056755b4800525090f400380809c650001dc802a2f756000281198b000e00800bb70073d0801c8dd9f8001e080aeb90006e4800c081207700066c8014113f44002201ed680018080005308001a33f73090042080191b0081fc81080bf7b400600800779002f7c803e080621700da488072,
  0x8000955c126480080552dc007c03246c005007bcac0010080042d19449c80420e8dd000c2080dabd0005d4839c40f924001007fd7c00544bb1840006080758b000ae0809c0806b9f0085c8801408001f3186d00806aab05f4002aab4f680014081fa390001308024c2da48000c08002690133d080402b6950002c800168009c08150430028c081d20732e4003e0802ed300346080a008002a50082e0810208021d70016bc80bc08003e5312dfc80880326ac01440801bc50857c4800c08270bb0006cc803e185fc8006c0800065080007f4fa7e1000c081a609001628802e08001bb07383c806608013ff030a2081020815e1b000774801e0800709d1aea080b408e54dd00001880b0a3cf58011408100c1003430801606b6dc00080f3ebc004608002e73fa1888080080083f3efe48819e027e6c017e9fe310005608111a3001144802208000111b1800806208121db0002748064,
  0x826167000744807a9d784801fc08016f709ef708032080279d003c648076080060703d1a080560804d83000d4c82da19c20001f40801a2f023908805e40a904006608000fb0348f0806808002c500bfc0801e028ff400b8080028d05f9348006080064d04e8e880241e8ac0001808003fb041bb0802ccb42a8000c6e64a000040800fd1002a18804e3d401c0014080006d0455b4802a5158000012884cd4005a0800a93002f4881e0083f5530000588082413bd40062031f6000164a74bc0120080134510fcd4804a046a6002b80802ba900631081c008fcac7000030800c080006d08000e55b64b9002a0ace9c0056231f88003c0480e00010642c000032086b4a30000a4805808006ad0049ec807e0883500032045fd4002a0804549000488802a08042430015ec80d208000bf01ad4082ec080043f0047b8805c0a4f389000010800a0800565012c6c800c0fdbcc0024,
  0x80006d08000d3047fed00223eece0001839fdb00012080062f58eabc8026080e8a9000c4080700801369000d2080622b44140006080009d36e5108028081d2030000c08006080122301d934805a1a5e00004e48a494003e276668005808007c94821a880240832e73000150803865a68000822df6cc003608018c100d530819a04bde400241326bc0046527448000e22c2a4003604c2800064384558007445bd50004204027c02e208004fd705ae883b81fe61800860827b2900065c800a03d6680030080148d0c5f88802408001f7019830805405140800022afe3c002e08002f508004e10150190180080a2af000228809e08010c1007a74800cc1509400760c70f8003e0801b91000d1c8046074100001403221800062800005379664801608019b5002d60801a080ad3f001ce480405e5e4c00242748e400320336400052,
  0x800ffd2235f0800c08006fb0c8328801a7fe8ec006408000132f95a4802a343f080006b45c34005a08003a10456d8803e08000e9c0f2ec80221c98a8001e0ac50c001e080031d00abf0839c0819fb10000a881be1f6264007e08009e38c8ac08090858820015a080184d03d8248134030a3c0004712df4000823cecc00221597c8006c08d718500003080bc08004d599293880640811f2d0000f080080802395073100802266bf4c003216cce8001061e52800020815be10009ec805e0800595268c08801a08001150488b4804040e954003c714624008003d49c004809441f300001c8064080027700d37481d6638488041409046001da13ac44002e08cf6c1000030809808003470123e0801e084868b000064803608011690b2798801c08016f9046800800c08196490016c8807408314b7000500800ac591e40020031624003008016bd0525948054,
  0x80736100209c8042080009d0c7e20800a081c2790000b4802608043f1000b00802a02a10c00ac08001cf009f0c800608003cb1bf7f880020808ad7004ccc80a008efbc00120802f45009ae08014025ee80054080bd6700797080420802231001bdc801e0375b0001808001f308005d50165e1002a0a294400720801693000a58801e71bf34002808024d70073ec8042050358000808017b9002ba880b2092e21900003c803207b200001e3ca4ec0046050a7803e6db0eec00ea0852aff00014882dc0829e9f000220800a0800b6f001f8c803c1b6144001208001fd02e9b080b639dc24004c167c7c0120083ce5d00018c8042080715f00b268803c0801fe70387f0800e08004a300dcc480248a6ba4000a080025946e6d8804a08001670da12c800c6b920c0082081c1800260800445036794802a29f7980046631d3400320800293bf9ca8800a08020330e8c748012080007f080036d0288010018,
  0x80b819000990802a0800455007a0480b0081198900067c80e418e8ac0028080b4670087248078276bdc0092082243f000250803c085bb730001d8806408647c500003080440807489000788802a0800829660604807203d730004c0d2af80024080075501c6b080b4080c8dd0007f881680219a8000c08116a5002520806208403610001f480b82639940450084ff4b00018c80660800185320a008018c3f450002c62e53800244559b0008208008bf002bec807e080001f0d179080320eef0c004e07e0d0000604df54003a0800db7018990802008023d5031e50806c819bf80012080438b00170c8046cc652800140820969000dc080b20807b17009534803208176d7000d88800662f7ac007202f2780138080069d013df880cc02410000120b4c5c001c0800059080008b058675001e081f0670000788014a6b940012a7bf54c04b6080092301bd8081e0081c0370000c0806e,
  0x8009a9ca8ca880840813b6d0000c0818204511c03580807ce5000504809208ccfd100002880367539f4003008192e5001544806c07eaf40316080035f08004690147a9004eda9304002c080007108000e546778d0034095a79b00000c8026298b10006a11a9e40006080c8e30038d08030428bb00008021f200018054ef0002e08000d303f69c803008001d30310148002080016708005bf01f091002808000491609e0802c08005030938f88028080017b1f7058801222fa7c000c0802a6d0612fc805408029690102e4802c1d258c0034085f1190000e4832a0e1e4002240802b7b022748805a52924c002408007e103e62c800408032cb057dd4803c080013d42afd480e40801b551c389c806c39a23c00c00da55c002005e99400243296fc0006c1134800cc080ff0d00103080d27ffb6401b089600c00040868f6900018c802c5c84e400240c6ca9500000480d204d7200058,
  0x57c40006a04f1ac00e062b51400be2d3ab000420fbd0c014407401c004208006cd00432083d2080038fa975d48084051eac01ac08000bf33add480166affb0006c0800b2302e78880028f693c0012081607f000a3080841f36a80004080063d048a208050317140000cca9dd800400993475000018804405a760001208daaf1000014801601afd0008c0abb4800280800c8300d1b880bc0802513001db0804608027e30007bc80260806155018c28824008015d701070881e408124870001b080180801d4b14ac608084080002f080003b051eb901dc080025702b8e08172080004f030e1c80a409301d100001c80d02187cc001e080094301741880507d68e8004ed206f4000ccc758c00785ea0e4001c08003138cd53480202a82b4004608031c70410d0805a0ab294003208007db7a8c78800602072c00060ae760004008002930094e0800c,
  0x2582c0016080074501cb6080300800d0316f740809801adb000b20f4e2400840a69140032080020900fdc0800a080026b0805d480082193d4009c08000f1583664809a093539d00003080ba27c44400182cfc4c007a0e4548001e0812fcd0010cc80460801ae3016350802c0816c610019d8805a08002bdb6441c8132081a083000be0840e08012df00641c80e203090000420808e6300adac802a03dcc80038a6b688008e548094001408003b9021f5c818a0801afb0172e080141c5e6800120804e7900046c80123dbfd0001831654000400815c41000e40809002b260006e0801d2303971c80060c335800ea02099c001008026ad000aa4805c118bf40070499efc0032092a08001e0800a13025a24802e080060d0ee1d0802008011fb008570801808007550043c0804c7c03f8003606e45400367e9210007208044bd0019ec8056,
  0xc06fb4004409233c001006cd5c004a039578000a080abf100c14480a80800b6f0104dc80963e52d8004e1960d400b43818f4004a088674d0000b080281da66000b018f6400162361894001202c1c800040801f75057f9080300801087023fd0800808003d149ade082640800a49003178828c180000d4beb808038080848b00b590801c080a715001ed8802a080004303fad4808c0800b2d0badc4800a08512dd000078801208059f500b6c4803e0800c610084f88058c044e800d29ad51400180a6a34015014c394006e08237800b82010a800321f8d3c00521cd64000148bc86800547263100028025560005608001eb01f15c80180801f0f00277c802e08002e31d3fe8805608000c1027bb4812008162a900013480dcdba14c0068046afc00340802e7900bde483e608f8c00010080050b002fa0803801c6f00072,
  0xd0bd80012080266f031944802c086fed10000d480700d6bfc007e03b2e0001408001bb0800233012c2902520800d21002af480ba080022d0be0a080480539f000282ab7c0000c08000a73cb508803657711c00140800fa3015304807c351b3400fc08004091e753c823a08006fd04aa9081765452e400040800c6102b79480060800829004890802a080020b0d72bc801208005f3005178805c01c7000036038344001c085be40012195f78000e5713e4006a080025f80c4d8c02c03c0d0005408000fb04344880100803605016ed8803808020fb00e03880366d758400a606ae0002c476dd780084080183b06fbd0800e6d5e6c003c11edb4009c0802e0d0015f480120803457000e80805208a78c003e289b200058080001f080002fd6d851002a08036e306371483800802d4301a95c80060a66a050000108028080002b08001b18508010060081b6af0003c0803208012fd0df00c8004,
  0x8eb3cc00e4086316f0000cc80321f9840002a08005e7005b7c804ed5d73001800801e3d0047f083941596d801dc08011c50173b080c62ef82c00061abef80010029cb8001208013930017dc800c1ce1bc0008080025121721480120802141011b48803408018350523e0805c08031670005a88028080378d00094880b00b3ee800186495080042080477d00058c807c0802f7d06351c80ba0800f4d12fa98804e08065a1005a0c80360800f29011b50805057e410003008015411813708004080032b1c71788056080002fb18f1480760800f5b18d5f080a2080a0e500be8c815c29cb140104bb5d4c018a035bf800020800d4f01089480580a5762f00000c80e60807603000c2882d00806f1101b51880100801ac90922c88002158074000a080002f0800067090241008c082310d0002f8806c080668900da90800c0255f80030080a301007b0880b89da388007e066e64005c08001f302dbcc80be,
  0x87a2910000b88028080045d147c18804204c5cc0014080c14500305c801e082334b0000a080e808000b303e1f0803e0800425005f6c8064082b03f00006c8024080055704d364800e07da88001008015f7002c88801237c494002a6823b0006c080c371000b88803c08000c5a68c008098080010700dbb080400872c890000308132474e4c005c08011fb00370c81a2080120d001d10800803046000d60f44f4015c080094901cc1484c20801613002718807808023270bc178804a0290bc00160803bff0059b8804208176f500120c80204633ac00460f40f8002604df6c001208005cb053528800c080019108002d70246d1001c08001c108002ef01912900500a6e380010080c293001998803c0806dc1000300803208082d501553c80361a43d0016808000a3080017f03db2100165e0f74003e322d98005a1cd434002411c644004c0804bb301a91c802c0800551006db48004080008908001e702f7e500021b08c0006a,
  0x23f4c006e031c30001627e46c0002081068d0009a0801c080098f055848801e05436c00440800829012dc4804cb5d694007474c584001e080e3270002a881080a3afc5000008801208078d9000a9c80580802225127dac80d40800329080051100db1d0088080810d00027c87a4092a0a500000c80c6080bf33001ae8803c08316790009c080066c6b04000e4e95480006030fdc0040230ebc00140801505000d54802a0801105070f708028c9f0c00014146ac8001c08000497b6960803e088a85d00007480125af7c0004e08003a108c4c480720e74c00006660e54000c08024670007f4800c081b8db0005cc8042167600003c139048001e0fdf34005404e22400100802d4d004b3c8002080064d003f808052082818700015c80863e2a300342086827300005c844a033658004608001d3014ab4800802b574000643b3100010080dea1003b10802c,
  0xd564c01bc01eb44001c080737f009bf4800c03e4b4000e043f18006a081825300009c801a080a26b008200801c0801dc50d2678803c501510003ca68048002a083f96500003c801208000fb04eea08002080575f004c54800a080049d7f2678801246f14c002a041550001e0a1964000c0800ab50058a480240800355b6571c804a03f0e0002871de7000121dd33c00024da3f800c4062a60004208046df0004448030185514000608023030155108006082580b00060c807862cc7c000e0a3f88046c08005db00f3c08014080211300b1f8800408000e3017af080620807aa1001364804e9fa970007208c7140004080db4005a05b290003c06820802c0876cc800302f84380046080044566db54803008b9927000084803e08000890de8f0800a01db1400500801ebb002e54801c08005cf311cf4800e10dc48002e,
  0x5e9d0002808002f598a600802c0b6728001046df580012038064003093f4a4005a0672f0000c0802363004a28809e088c4c10000648048080057700772c806c04ad9400de0803bad0219e8803405b2f000180bfac0002408003f13d2978800601f73400ea48958803f808ed7801ce0800f1700203c8076080006108001d302f7610012a4ef1400183206ac003c08089b300678c804e080004708001390fe17900542556f0003c050868004e0a370400060839ba1000210805008006b9006c10800a163b9c004843f31400081ff0b4001808095b700ec9c800a0276d8002a0804c0700081c80141ebd1400f60816145000550802206012c008a081157f0003d880d408003fbc46b5080180802921039a40855208009232cdd64805e08017b3001ce080682685700040246ff000420805597019e84800e080f70f000590803a081064300056480c8,
  0x8012b90633788138084122d0000788054168030002c2c987800a008009a9006048806e43b104008405fdd4000a0807243001e008012080079d19a34c8060080008908002810300cd0054081910b000e1c804a0895b3d00002080160802abb044e5c809e18a68801000800b7b013ea8806685dcac05640801aff03a1c48032325280007c08a141700004880620801e8f10d2fc80161246f80014080083301019080720800b89002ca4804c080f7d3005544801a080485900adc0801ea8102400640401dc000e080082303ed2080040800815166ff880480801d4104a178800c080011b015030800208011f54710a480100800c5b00882c809e04c87000541374f80078080269f06c3e8801e08001c904678c800c065c8c00289ac62c005a57582000e0080d04f0007a080f0080055d009700842a08005d500e2ec82c624f2e000e46de7e8000c08009a3004040802236918c005009881c0006,
  0x8024f7000e1c806e0804243000d18804035aa3800d208065570002dc807808000b50171cc8002080003d08d1d080d208077f3000b2c80180f1c040004080067f01a0c48002657a70007808000b506482080040841a13000108807e080410b00515480c6242af00048080021d00a50081704bbba0009c0800233081ba882b20805ad300028c806a0800ad9001ef0801e0807b5500e9ac80a22e4df000244b1e18001e1c6be40048080023301046480506fff04001232f3a8007802e498000c026110002208050fb02f784801aa8504800d6080d21f0011ac81520800449468e48815410cce001ce097bc3300000c809e081016b00018880960800ae5090b4481c812d7a400fc0823615000adc8034080096b03c7a48050080044508007db003ab50082080ea6d000888800208018df06238c80580803cf1004ecc80200802513003254804008007571f7f4c801acd89e0005e3bc5bc000c08010af00c3b48012,
  0x800e710154a480ec080142f0022248112080079d08f6b8800808001d3007c28800c42ba5000880800007a4100080300800a3d072c60812c020ad8003608003f1102c2480120802ba5001d88801808000e902b878800808005f39b834880061a659c001808144130005a4801c10ae14000e0349d800c4080030503dfe0800c0dd50800dad17bbc009a080061743716083b00800239008000807c080003b15769880560804393029474800c2361bc00360468f8003008009f5001c888058082b2b300052880140c27e000360815113000214806c0820f230000bc803a2db6580048080091d427d288006441da4000c03f00c003e0c9a28005a080b39b007994834801c43c004608079cf000858805c2539f0009a158124002a08067c100787880140c4b80001208000e30d750c80040801f850d66d4802411dd44000608003d7089700803c080017500b9b88042083064d00012c8090,
  0x801ec701b2f48032080139319c97083ae9d5adc03780803df30013b480f02d8f2c0066080164f08c4b88114137590004008004e1009810800e0800265037e44800a035640001e080a321005184801808df3bb000054800c080103926355c80720800eb90020288048096ac8004a84377c0040048204000608002572391d880060801e25002f1c80080806863001664804078815400740cff5c02bc24171c000609f5a000180801f0d032df08090080896300129080242d0dc8000c0c41d0006204122400d6080017f04ba80804206135c02cc0ebb44000608003e5426e18801c077d60001403593800402fdd38001e08004494d730c80080aa6cc0016080033b00e70080266d63840112080103f001f50801a022bdc0048379e74003a1e958800261bb51c001e121e500168077e000144022ac80322,
  0xd986c008007e2d400347ff0a4025e08004250164a080fc0800175080025106f8890090651c4800080802897012328802a0801e4d01c2f480f00374e40024080191500125c834c0800095046134815e3043a8003608010a5156e0c80227019b8000661a91c001808006bb11da2c804e0f6ea0007a0fa50400820800827168fa8801e023d9c002a683628001e08019cf002304801a44edc800120895cb70000948006080758b00a088801e0800455397afc82340800bb908bdfc81420793b00030080f607001f508054197dd80048093e280068d7c04800060801a1704d8f48460080541300105c804208001370225d88066277794003206b6c8000609f1fc002418556c00100800a130022ec802607d128000408003d1004b6080240801b23162be8803c1adde000a208004eb0f3cb4805c0404bc004c01f88400380705740094,
  0x193c5000840810e65000e28822205fed4002a080083317f610802c2233e800120800cf10987a4813245ec90006008b0447000070803008a363f0000d080240800923a6442880b808001d30dd4d8813208002876bf1b4809208127df003a10802858eb40001408016db00167880060802b3d052094809608323230000a0801608000830434c4801a0800f07048b80808e0802cdb00c06c800e0803ed70066c88060090899100002880360255d4006c08026ef06f55c810c100006123ce2c81100801421000bd480120800c5b0020f88048116bb80100080166d000d68804a0802fd104165c812a0f5190035a13682400c0080f971001374803c080015b1c3e3c805008001b708004cf0198350016080032b103cf8803058d9280012080002951bb8c802c0817821000d94806605b6f000060a15b4b000014800c2b04fc0006080024b0bc320800c08013af045a88803c08000470365b0805a2375440034080082313ccbc80620800a2105ba908016,
  0x80550700381c8042283878003c205c80003064a6a0003032fdc00078060db0002a09fad40098081e4f9000094802808001fd00bed4804e03efa000065a1494003608035dd064f08806208001b100a1548064280000543b8048096080187106a5908008080463d000520803c6a28f800e8d9ec4800a278381c0074083114d00014c8018080ae9b005d8c80a059364c0032080565f01ad98800cc952400076080a60d001044810e1d0d7801880e147800121d00840088080238f000954804a08001eb009be08160080045507956080f008006bb1b174082d00b56e000606aa220001411f55800541483d0004c03a458006e080044f00bb94800c94823c000613a2d8001e323b3400540800a3901539480665ca09800e457cd00003c0afe3eb000008801c080100f0195f08032081546d00355c801c080031d00a89c80a2,
  0x8000590800185106ec10020080028d06b300800a084e1690003848002080067f93c9b8807e3b23f4001608000c735fac08078080023b0b757080200a0a6050000108016bb5ccc002c0804db1001b04800409f7b0700000c800808001d309766c80400f8c3403c0080021d0ec30484340951e5b00001480360804a810291e0801e2dba44002e09b4d8005008001eb007cd8803c24d8d000480c6460001c08011fb2d16f8801e0800469035ebc803c08041770010a480300816d39000dec800e03f9c8001c08009c7003fc0804408001198b2d58803c08034ff042140804c1df6b8001408000893816808004083c5db0000d880140800b5712a79080d804c3a0018008019ed01b860800a3607bc00320800d8d0a65f880dc6db990003e05891c000407895400a80291b4008c0801e0b01820c817408000c10800427016acd01b608150df000bb080a00803161000f90806c0800d871a0ce88020b39d28001608085a50036848018,
  0x803611003790800403c768005008007d3002338801c080005908000617505d10044046a180024089b789000080811e0faf1400d2080036d303ae0811a08a344b000054803808002ab08d58c8006080451101025081d2080059311637c80148c01f400be08020ef02aaf880500800e2104a5d880342a60600038144c70004608003f100683483ba3035d0004209a674000c0801a9302934c802a2ac84000146e1a5800064be264008402aa1c00120279a0003c080928d000368805408001f30800277032841004e702e5c00c001e4dc001213fd80028c08073bd0012a8801e18a044001e03b730003230db040058d460ac000c080020900d2e480e408003b9151b84804e080011b08001af03a561004a34fec4005a145738005808008c309454880020b9227f000004811a2e925000ae06091c00c0c751dc004e081aee70011c8827a080135d01968c8042,
  0x86b9b9000134802a081d7fd00038080fa08014cb0bdaa480240bcf34006c0235440074c6b354005e0801f7501e4988018082fccb0006d880200619d8002e180000b492c6c803008006531c4acc807e19c7a0001e1aa6b400e00800ae73da1748052b23e0000b4080275f00205880140abd1000e838000038e866080060812713003324807e08000e308004b101129900a401ac30005203e5bc000e06f2300024080438d0419d8809a055a7c0036a0e34800a202054400120aee400006c31e5400a848a26c00d258af40003c0889bdf000048802a23ffc400aa0800a490c26e080b8080015123d27082120804d1b002f148118599f6400fe0800283017060800629aed4005a4924a0010822d6900030080207d0848f081c025de50001e08514670000e4802a0800107014fa0801e08001c90364d4805433d80c00741aa8240012,
  0x1ed72800480813753002d18829a080110b0442ec80b001e9a40006080a72d0033b88036080580f000304800608001f702198080045dcee800ce23521c000a1f7a4800e4080002f080010f129001004808073570002d0808008002f501c370807e0331ac0046080134f0100c880b0b90708009a0810a4100039c8072089a90000e08080ff00100c80240267bc025e547690045c046618000a080106901278c807803c654000e21ed08005a2ff9b4001c0800c0b3d31f4803c080042d02681480487503cc007e080f535000ca8801e08010a501c67480c673ecc0005c2e02e8004e0804229004c648084c3ca1c00162af108001a057eb4001632863800a259b77c0024ba342c001e66b2b0001408047ed041bd880fa0800b8900cce4800c081dda7000dd48048080384b0013a480f80800773215c8c819206afd8013e74a0f40174,
  0x8002691a5520824c0820491000a2881380801c550055b880240202900186816eb402e80804ec103075480060803daf0153c8806408004d50040208078090f5a100003080780804d0502610080600800115080038b01a341004e0800e8f0de00c803c08037d500066c801403e1a4002422049c00040809caf0058ec801e048768000c28f1a00018080f6eb000db08084,
]

theorem S0 : RSFrame.seg 52999666000000 52999666997492 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414500410114500114410114104100414410014414504504510000110104014414104100504104410414514510500514510514114500514510514514514514410104114414014114514114504514504514514410404514110510504114514414514514114510514504514514514510514514514514104514514514504114510514114114514514514514514514514414514104104514514514514114414514514510504514514514414514514004514414514114514514514514514414514514514514514514555154514515554515514515514414551555515555554515514515515514555555515555554515514115455554555555555555555555514515555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999665991808 0x0 D0 8056 = true := by decide +kernel

theorem F : RSFrame.finOK 52999666000000 52999667000000 52999666997492 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414500410114500114410114104100414410014414504504510000110104014414104100504104410414514510500514510514114500514510514514514514410104114414014114514114504514504514514410404514110510504114514414514514114510514504514514514510514514514514104514514514504114510514114114514514514514514514514414514104104514514514514114414514514510504514514514414514514004514414514114514514514514514414514514514514514514555154514515554515514515514414551555515555554515514515515514555555515555554515514115455554555555555555555555514515555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999666 * 1000000 ≤ n → n < 52999667 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999666000000 52999665991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999666 <= b) (hhi : b < 52999667) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999666 52999667 RSData.cov b hb hlo hhi
