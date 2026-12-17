-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065312
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:54:57.772482+00:00
-- url     : https://prove2.me/submissions/dfb8edb8-e4ab-4e59-8b40-66cc27c45677

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065312. Every even n in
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
  0x2cafc00180321b400320befd00040424890000808002ab007c60802a084f8af000124810ec11cf000a20802fcf00189480363a1e00000a03a254003e08015170415f0801e037ec4006c08035dd00a63480160800265146c7080180cfc00006e0801a350c58e480b2080007f17ba40840824525003b41cdbc8001a1a860c00480809a61001f0480a830a6e40060024efc001e0746c800040c82b000780800ae7001d40809608005092a94a4800608012b30040988024080008301be40802a08000f101f31480200813c1500079c800a62daf8001a366884000c0800c910014d4813c1f0df40002a919b000782c01a000280802b6d0b1030800808006b905800080ae0853671000044801020a264000e88b98800121295bc005a0e263000220fc93c0042081d3f50007f88014252ce0005408003df00b8e89600,
  0x8000a36d0f6080285d79b0000c1f933800024dad4c009402e4c4002408898d900011480c80811953000824802e080010722fe788026a6630c002e0800a67180270800e043424004208178a30017f080240802e37001ac88072080091d01ceec811e7ab06804140805437000600838008000bf03ef00800a97626c001a9baf28001e11dd0c0028080dded0056f480800abe0c00160807057000f00801808027ef01557080241d6a78002c76acb0001e080b44900a4fc8064081afc500075c80320800a6335de3880360801d9f09760c801604d0d00066081919b00090c8026080062f044f48800a258f3c009e5cd15800066a5ed400e2080006b08001150b2369415c08007d3019bc0807402b2f800880873fdf0001688002080314503acf4800614e618004c649fe0008a08010b10d81ec81d6230c200358d12fb000de09798c001408134510011448004,
  0x8002a5007630800a08020fb0011dc806e0833c3d000200803004fb200024527f68004607593c009223ce88003614bbdc012410827c000e0804b3100294880046f4e900054080015b02fc58801e38544c001e0804c070106b0822208005570a9f14800e110570004c04e8280072083fd0300024c802a42d0800062080405d00ca3c8066080010728edf0813c080bb97000bb8800e0b699c04689346b4004e0804a5700f730801c08003a915670880024a9f84001c08045550011f4802406f89400300ab35400a80801b3b09e8a4800e086309b000088803608296110000c480180801cb5033bec8034ac9bfc000860f37c003c0cd4c130000048042099f580004039150005c080006702865880400804e370262088204081f85900123081080802eeb000c0081620815b89000144835c20c374003a0289b001020800cfb2da3748074080333500e4c48042,
  0x80031d0307bc8062080375d027f1084b40805ffb00325880080801537005098801c0800053080006d10ad610012041544004a0801ec7004168804c080c4f10005d080380912a0005408f77e1000058805a085088b0000d480044cfb24005c084fe5f00019c80220809b93000840802a0802e9707d6f4808a08002d70cec28810a081ebbf000364800a0dc290002c0805f57000bc8800c0801639001540801608090310011dc82460bb8d801167e671c00a8080161301250c8030029cb4000c08003fd00517c802a04d8c0003a1b7524001e08000e9136230801e080002f122d84809e304ef8000a08025bd0946d4803e08000a3039878819e0802cad00096482e2081dc0b000088813208000c508000e30141ad008e04acb800446d5200000401ad7800b008a2d800040800d870c8d90811401fea8010e08019fd0057cc802a01f9c8002a0800e210094ec804e0878cfb000078805412f8a0017008000a70527808048,
  0x802b7b007628803404c4700012095b58700000c80021c1f980030080f04f00012880100804223015eb88068080065300b2188024032bf0004608008cb020ebc834a0802a8b000af080360a0d8c01967cd7d802301ec14800300c7d38001608001fd08da2c804a0c4438001e0803d6f0004f48010080004f2b5b4c803c0800eef01890c805ada81d00138080033b055b00801a08017cb000ee4807208019b10044f8800c6427f000a007d7f000cec4b9f40034090d3ff00002480260800dab0049c080220804db300df2c8038082cd130002448130110bbc0074083528b00062c80400eb1dc014a9fad100006103704003608008e1003dc880320661cc003601ef88000c6c8bd0000c2d6578000c08111fb000a60806c02d72800c4080017f04fd40836c08001e70dfd28801a08002ab034184800c08105e9002bcc80100801e0b0009fc804a0801607001b98800a,
  0xa45db00010080279d0006f08050ba96d00186087c4c01e608f338006a0ce2d4007a08001a3204fd0803c38b8e8001c150cc000480e3eb0002008009d90509908040080055d807bd0807a0816fff000dac822008268490002c481460462d000344626d8004e0800071d02b04803008012af0450fc80680ac13c008e4ffc20037e0deaa4014c87e11400700800dab003d5c80920b41480034080cbb90014a0800ebe36cc003c13294c0006080064931bdc0801c3ce478001e0efc1c004a0a5db070000088078080e1b50004e88060281bd800106356e8003c0222f0008c0660e80210083bf7500024880d0080006b11aeb88162272c7c032402544c009808000c101d3e480460800cfb22ad308072c3a764004402273c009c080801500c574802803693c0050127394001008323f900018c8062,
  0x5643c0018080cf6d000cb480cc07346400180801ac900717c800245a760004c080026b080030100d639004408009ad1a0b008046080370700e0dc804a022ae0006a08001390dccec801e08001a305265080240800d0f06055880a8083496100004880484b7248000e080b69b0002fc807201c4980142048c840030768c540026080457f000fc8809a01b74402e2080187d0022808020251b40007e08142610012d48070082464d00009c801201c5c0002008005c9006500808408007ed00e728805e21b34c01b27a5fe8017e08027b30b6784806007e054001408022e50313e4804630d608000e0e8204003c0800c9506f32c805404fcfc001008004c7009b1c801a0249c800340801d9900b550819208752d500008481ee0801c9900515082147188d8006e080480700b5cc808e042cf00060444b1000480800577802500803208000e3024784805a08003375a7738800c,
  0x368254001c17c06400840ff6e400207061e4001e08066d101f498804602b7ac00240801c2d00146480122115900072121bcc000208018b30d09d880420800581003b9c800a080906d0004b080901591b000fe08020e7000c74804210b89000300d23d00006ad69cc00060801b470054f880b203c78c0030082de2f00012c813e0802629005c8881be8bf97c0072b6e34801380800529183e6882e8081041b0007b880180a446ff000008801e080121f09940c80fc09da4c90000148036130868009640dd5c00c60803d210051d0803a080a3d5005c94803c08011270024cc8066083d73b000108803c08002cf8dd500801e093577900000c807e08001b11c2b588050028288004c0833d03000750806c6ca878000c02202000600809283001c2080d208024b503d1948176080100f002410827c02726801fe080e4190020bc80160800a5704b0908038393a400052,
  0x4619c001003c3e4003802c9840084177224012a080001108000674cb301418008018c700c00080ae0f1f7400560241b800ae04bcd40124081c4dd00021c802c0847bab00005c8022080d9a5000108802a02628c001e09c108006208030bf0007548052083fbd50003c08014081eb750005c8801631484400320802f0b01602880240763c0000a0814ed5002c948038446c0c05d6087c9f100011080d80800a13970a60803008004432b5c8080d0142260002608003e5050914803c0b93ad500000480040800cc714630480140803b71008974801c0801bd7000a1480a880ce2c001a083761b0001108064080a6d50095e880300875e2d000108805a75da7c00242ea6ac0018141564002a547ff80038080cd15000118825c08001510412e080242858e8002c0801307001ac08010023460002a08006fd0e5df480666e2c80005a08008bd036e4c822a0b8dc802ca,
  0x53208001208000ef1e3a74804e6a91b8001201dacc00020804e17000640802a0802ce9002aec802e0803d4300057080380cd5e00046082b6db0007ec803808d24850000148022077fa00014081a771000db8801e08007370041d480120800a610112b8801c08000a3030a2080260bc234006008011f503b9e480240800c250d4fbc804e02a6b00034080089f13c8d8800c08012373abd5080bc07e06800540859c750002b081ea0dcddc05a808008050543ec813601f8000050080213500626080160801433075f3c8006060f18002c080e3c90002508024080201b155248801c044cd0001a19bf1c005e08001df9e7ea0805408002f50c5a788012080063d187d4c801e0d60380044080577700c95080280800955047280802a695ab4003208024411012d8805e082899f000204805008025bd0059b4802488dc2c00ca196dd00134021fe802b0080095f06ae188032726d9c003c,
  0x9e3dc003201c5100046080074f08544c80620813379000c80807c080b947005b9881aa1babfc02760cdc08001208010f300d82480680807cdb008104800608029ab013378800608014cb004384807e0801fb5001cc0801e0800b2d4743d4803c0802fd100062c806c0c7d840054080033b016fb4806a08001a312bef880681b98a80010409248001819e1f800bc099020001c08000e94bf7988098080599f008458807c081918d0000c083ce086439100019c80901593dc000602634800180807e6b004ec8805a02b9cc004c0273fc001e2b95c0001a080138b001f34801011720400303f5d3c0050082327f0000c480488ed08c00640f650400080469ac00662c0d0800280802d71005208804a08668cf00013c800673b0b8002a0803aa90036dc8066080095900933880100800425ca9068802a9a65540498081188100444c84a00801b6b005d74808e,
  0x8004450ba624800e08007eb1ecdd8807808001bb080028303fcb9028c08000e908001513010b101920304a40050303bfc002408199390001dc802a0808b91000230801e2ca344003c065194000a052f0801ca36940c011e06dcf8004e03261c002a0fe2f80014aa60600024067a4800904de2b8004005d198003c17d48001ce951c6c00660b311800380800e7d03eed88042080003d1774cc80ea080036d15fb5080849699e8001e0862ea50000dc8048272c5400240802773002f248412080014b08001eb04f0b100186e1d20000e080329f01c5ec801eb6232800360bb03c008808016930483848002080fef3002cd8802208004250468cc8042080021d006cc0803602b35c0006080098f893118803e0800b6f1ee15c81720292f8023001f2b8001e7f39e40066080099b035e008082178df400068aa2f000c2080016f0310e4801c,
  0xb9ef400460801fd3001cc88126080316702f66480200288340106831ed000c8065b40001c08005950052f880200c8008003c0807beb014350803c08037a3045aa8804e08c3383000064801c082171f00027c801408002ef0d589c805e073fe00006aff7ac00140800377080bac804662b4a0016e0803c1f001d3480ea233c100068504be0002a080178d001a3c801299da78004e0800c2f7f42fc8052416b38000c08000b5a69a7080321d407c00240803c5300222480120808a790004408040978540015206f20c04ae1e1bc00090059760000202035c007c6717b4005c0805707001d248028083edc10000b480020824d2b0005f880420804771005a74809c3705ec0010084da2300030c8072080214f0d6d88800608001c101d664801e08caf0020615a1fc002a0800125020f30800c081b1210001788066082665f0001848082021f78005a,
  0x800e170038cc803008013eb04075c80480ab2fc04600800095080025103de3d049a10f67800ba40aaa4000a080faed00051080140affd800280800f5b002f28802620179c0016b6bc20000608007730057e4800e08204850005f8804003eb68005a080012508002d705d75d00ea08a092b00003080268c512c002a91a29000246587480004b445c000240800b030032e8801a47608c013008071630018b480321abb8001da0bc89c008a02cdf80058080e035002ef880d808011d10a2048815248b01400a00801d53001674807e0800ceb0414788060043f98017c0801f5101db40831c08002690ac1e8801811491800140800e9508ee50802e01be0400120803b71002610801a19ac540006080142f015a9080180801ff30628c080100818c170023a080ea86925c0038884dd4015c080b66f002554806608016551ae2f88064080564b0002d080020801d7b00145c800c,
  0x154fd8007209137c00100800a853ff1bc80180831c8500078c802c080210d0692a48024081f381000074805e08388db0000488060080048100748880500802f11024e6880dc080082905bd4080b008820d3000020807e67348c005a0800f3100d9308232080ecc900110481b60800d2b009f60802c2ba3d8000611c7f40018a96bdc004008040f904c3a4806e1279f000100801e6d007230802c4794b80070080082300d3688008080166d000b48805e083507100011480f60805f770007e0807208009f700540c80c6081bea7000a50806c080023b184de8802008003a100660880cc1cb04001d2477a5c00cc082619d00075c8054cb97cc0180080361100948c803816a18c00402067cc0012182928008044ca5800040bde40000608052810044c480aa0a4720005a139c1c001608077710034808020089516b000040800a08000890dec6c80b60269c00022086c19100006c8020,
  0x8000c727dd28806c08019c7013320803e083a54700006480902f5f54000a0811cdb0001b0803601ec54025408a80e500002c84b6053cf0025008005c9002eb0800819b2c00016470d5400a802592c005c0800a130f8cec8006080004706cc80804c08227d5000648801e88f1dc0062080e2c1000508803428f6800024080a321005988801e0940e9300003c8018081a47f001134803259bdf8002e08024d9000ec480020810e710014a880344b0de000600802d4900d3e080d40eebc8000c05ada00024041de800760801127136fd480aa08087a1006ae880540d87d001c0080020b04e1b0805c151498006a0803923000f6c805408000fb1f57a4802a31c66800069f476404e6080d94300093080382b1560005e08005cb49a1b481f2080001f21ab008006c9357c002008400570003d4801208041650003d08048080007f03ac008012123764003c3d4c5c007e,
  0x80142102ed8080a20838fc900053c83e2080136d0387788032306cec009c04a344000c04ba94003c03007400280803e7704f4dc80145ac68c001608004e1006318801408000c1039e80807cc8e1e80042080003d135864805402895c00600800d3d3072fc800608011e701671080020806403000b5c80f608036cd0009a0812cc850b800ca080071f0ce3c4806208000ad04ef50809c3e5ec8012c080d82b000160807606a8b4001488aee4007602ca6000300800713002700801e44f3dc000c080856f00021c80443641a400e2033c60045e08000b309443c80603bfb94007c44ff9400b60821035000080804001bc0000ea20bca400a8080cdd90001a4802605e73000a0080015b080040703ef11000e6945d4009c08008ad05e2c48040da409c0014080546d00b3bc8034973734001808002510cd37480140a25240060c5999c002e,
  0x52c3000016019b540080080021d00b7f4852e01b21802940800eed0b15f080242ed12800220800b51003b1c801e08016db0815b8808608004c10a9244800c3b153c00d2243c4000160e736c000608002f54ea698806677999400081497d40082080038f007d58804a08036ad0331fc803044690c002208008056240f0806c080064d008f88801e0800137080018d01302d000c08018b304bcb4801a024770000a0800989009eac80120975a80068080160902de1881006066a803c068c0580156081c7b700065480120a819800240800e594c8630805a028314000809800c0016080040f00378080140802ccf000538815c2777600136c3224400de08302890008588060080044340549880145b85b0006ca815280028bad818008c0801c2b001ff0803c08a480900008880240809467010d908028080044500e04080800859c0001e0801a3f000efc8042,
  0x8006d3142660804e0924dc00820802c590afc80800e0611ec001008712c003c08008ad01c14c804e1ee190016208008f5a76ab480380806c6500ea6480060800e71001d30802e7db6bc002608010930076288168080158f0021c8809601d4dc0036b83a60001c080251900f348800e08018c70b18e4802408006a1002fbc800a08016bd0447f080c63aeaa4003202b64000f601acb402ee07412802040805da30009b0800a72db0c00a2222498000c0800fa7006000808a02000400122442a8003008020e3000d6880060807967006eac807e0802bf303a020801e0cf6fc002044fe3c00642e55dc001208003b33ee9c8806c081d10700012080600800d8501bd2080540808a1900be6880b4080531d01f890810e0803feb0023048036080af8b003d98801405ed2000420800d0f003ea480180801795199ebc80666824e0000a1c7ed4007e08215f3000a508008,
  0x3627c013a34aa400006080625300975480c00b0b0c006014311c0114080008b028f04801808018eb00328480520cc768002c08054410003a0802e08008710df584801808005c907c0a48032052bd000300800b232a88908016188acc0024080015108001f701ca350080201fdc00e817e92c002c7bd49c009608035bd005308803a07d28c00aa0800a810061c0830a084e84b00029480020836ed10000f880ee0800107085aac803008006d357873c80320808c0b000728818c08071510110b08010182310004ec6e9340068080011b080048b01022d00d8080204d0c8b1c803c07140400822c06b8001e0f5874003e080006b08000c5027881005208072cb0176ac804202845802b40801c8b003e30806608028c101abac802a080065500485080820800b891d4b94802408008330025bc803008085a9000abc80060557e80306080e3fb003f9c80c0065b440020081ac29001774803408004490800853004a650062,
  0xb42b38003c163fb0012808002e3015f8080241a5b5803ae080acf10004f4802808000e30d52ac804e0800209022470800802b3a0001e080018d00b044804c08011470107c4802c08000ef0771a4806403b5bc00020800a21005758801c080007f053490804203d4c40006080049d003de0802a068e44005c0800be100927480b80806079002e1480cc153fcc03c6080120d0019808084b2ced800806a451800420807169000284813e0ae894900000880160818df10000e48072216b580006024dbc008c0904c401440800139064d2c82507abc8c004e0806ff5001c8080200810543000640801c0227280020093cbd90000288012029b24002208017e10025e0801a19d2f40018080143b005c84801c9bf76c003e08075eb002e78802e080051500aca4805a080222b11c4d881fe3dbb0402e808004cd116cac803008000bf08004ff02f27500020de9080076672b0400b4,
  0x1b77c0016080001d116700801408000e508002930a9fd900340804a5d028ad08008080052701fea0803c021db80034034c8000203a9c4000040800047080007f228ee9006e080090702c224802a033d88004008004fd2210588038051838004e041d2c00180824be1000c7c803a08007e1571cc8804a088434300007c809a080205f04d0108384049338007809f978054c3fb580010208061cd0126848026d1e7f000540802fab000d588012080762d00061c80241b73dc00040804603000f848012082c83d0000f08012053acc0002080448f041d988066053b34007e080038b008800803c09fe26f000008805a0800b513a24b480720802231017d10801e081774f000e3c801c02b584004a08031f7000a5880060803a63004de4807c040aac004e09073e10000488008026ae80054080123708ec9080540800c2f0045e8813608000e502b404803c0803e65002604820c234644010007644c00d2,
  0x800407a39e98812608014b706814480f0441ea400600da7c4001c080510b01bf9c805a0801b9d0ed96080d80800e7d022230805ca66eb8008e01c65c005a9ee9f800aa0331cc00580800af38d417c81402af5e4000408259ab00093c85b4034bdc001c07167c002a2642280018080215901edf8800e6edb5c000a08017a505383880420830a1900015c803c1f06a400740836b390003ec805408010e74ae4fc80284668fc000c5ebe4c004a0800a75009940804698649c003008001f7026a3c802a2c8200002c61854800460513b40006648870004a0804e79001664800a477b28000c1936b0002c085c6210001d8802e0814227000d5c8080080b9ad0002a4807c0800b5d001614800803fb24013e0801fff04872880b80801e4f000918808a0803f5f00c9cc83060800d870589c8839808007d340cdc8806c027680019c0803335051708800e,
  0x811fff00265c8018d6ab9400420800c2502e0b8806408066d1002a30800c080011b04a74882b2080049d231a5c801a1a5300002a0873bdd00015480220810ccd000198805002b29801000b10a80078080022301f8d8800208b9af100001c80c408009f71cd9c480020800c890017988012080065b0a985c802407fc5400460801dd70203d080560332d4016049a09403860cb5d8023a0805e270053a4802e02f4180018030fd8003608043cf001df48014082ecc90004548082082f965000540805401da780006d71804000e0802e370075708042080524b002144801e0800fef0078b080de065b94000a08001df0493e0808a5d758400500815f43000a9480664bc9e00064080031306ec5881a671d74c026e0856a1f000030808c0800f5916c98880b4610910003005e9300010649590003608001f3085c2c8012aae1a000d4105e4800a202590c001e,
  0x877e790000f0803c08053830039a8803c06144000181a835000084f580000d22cd20c004e07ea40002a28ae1c0024080083f002dc48004109eb4002a0802f4b006618800e093478f00003480160801c2702b980820608c24b500004c808826c004007408002c5081e8482560f7bf00336080095502bb24802a0379500174151ab8001e1ab074000e0800a491f19f080240803f3d0027c8801c080665b0061b0805c15398800ae0800af301148c805a083ab77000148801e0b671c000608084af00ee40806cc515c800580e6a78000e080238310c244802e0800f0700c6c080080801d39001690800663cf740058080023306c81c809c080020b1cdf1c80c20e9a3800b42072f000ac02a6d8002c62ef600070080000d84ef408476088b417000044805208017f306f21080180801b05197100809208238670008cc807e0803aa9025ee08046080007f0324248014,
  0x108e64023408011fb0baabc805c854314000408036ad0005f4801e0817383000240803008009f701f9e0807808107f900141080382ae98003e8080136d020070825a0400c4000a080006508000c103a9f9000c080014b00bc108026081a0230010f4802a317cb00156080683f000254800a80cd90002c0800d2d008008809ca638e000ba080b9630004c480120802c590c2438800c085549f000190806659138c00d2911140004608001a302d144806c080027754dddc802a01bb28004e4fc2840030080026b01d72480d818dcbc00380800061080077902795d00480452d400ee08045d9014280805023bd60003a047094006e08023e3003f508220081a61d00015080d854336000b46860e8001ab7e1ec005408006cd002074803c08146c500208c80543fad9c001c0800f4f06093c800c080024117c8ec806c080366d06848481160802f8100312883e408016ed0842e0814808017bf018ed08030,
  0x8000bf0226e08006080017501836c80620802ff900b87080162d4ac40026141b4800281706b800a208002c5090b64803c0806ebf002634802c0812ccb0007b4803a080074504140080243eea58001e0a5247900000c80ec08261c003c08005d50419bc8096080018d02d800808203201c00380817ba300088480be080723b008bb080200801d4b085f30801e0a57cc00100800cf700420c8068082c90900013c80120828ae3000280807013ff20024e0801ab9005f2485dc0802f7d07ac5c80163318600036057294000c0b9c9400500820c450012d4801208002f9011308809a0f122400500803fe9007a14802a0804aef0240d0807c03feb800026f5a7c005812471c00200829b0700008c805e706cf8000608018c70a9f74800c0808d37001d34809c080a6bb00c30c80020815ef90000c880a008010c90e54e8806c0805107007d70801a02f5c4004c083bb8b00003c806c047fc40024,
  0x6232f0000a0805633007fa4805a3e57e8008a0802737000924801401f144000407c224001e1271e80050245c3800220804ffd000354804208000170acc20803024cd8000421000053a047e481c80800af320721c801408001cf07db0c80ba23c030003c0801f510a8b388040473fe80068028dc801c8025f8801a40808d0b00067082d602f9a4004695da080048064a88000608dd4400480808e79000d5c8002080ce7b000d5880280800061251f888030080015d0a87c8809608001b1080032900d05d003e08005d102491080300fedd000be14445c004a01de0000720800a990026ec802a0801b37005bb880220800b1b0076a48038027484005e1ad4f8002c040f0000460802867006da4801e2f8f9800e6080a60d0049c4809011648c00820883c410000d8808a11709c0356671e780220404628011008000ad0ecab88004,
  0x32b18802b8d30c3804920800a57022b848162083d0c9000120803e1f471c001608006df0053b8801a1edeec000c0800dbd165d3c80120803979001c7880060805c75001114809001c63c0090148d9c00282cc154000c0838a470000fc80261609d800340802da100c720804e01e00c002008045ad00241480280800841269ba4800e1e7178000c0800337296440801208117df0000f4801e08008ef007e20807831421000900805d5500043080066c3794002e080dfc30040f880720800a4902a024807408012230016b4801216a1f8007608000df08001910fe845006e858c7000905df31003e408000bf259ce88444c500c0003c080016f052ca880580251e8000c08000e90d080080d40cd958000408001f30851708018082af190002a08002080489b001dfc802e08001371278c080360333e4001a48742000040800ac10accf8802408031450013b0800c2141580014,
  0x8006c5103218800e0771ac006a080102b01b82880444b51b0006408018fd010cf880180839a7900019880380c0ba801a8080060da28928819a080010d01027c803437515c00680267c4018008008e125ec4c80167bb760003c7d0478024208000e3080035b02c17500dc17ac84003802987c00280258240056085b6d3000080803ab47d34009203fde80016081603d000b04804408005cf36907480100805bf1013b8480aa0806fcb0019c080ee080263b001b248302080ef630003a0808850199001f4080fd0f0012b88004080017f03786080501a4ec0002a0801a3f003f2c8006089e29d0000a0801c09100800380407980088080028108002830223f90054080038f080061f007381000eb2300c0028080006504067480320c601000240802b6f04d6c8802e0800ddb1bd17c80da051a78005a08009770242a4814e08005c9080075700487900025748a4003a0456300098229fa000f4,
  0x8007b501f14080a235b8240452080166f001568800402b6500036080022d08002e700b01d0086d90d48002a08c43a500005c8012020aa00078080013d08001991785b100060b99d73000004813c3ac98c001e6f0f30006c0800059030a6880a80e0358023008013490dfc78801e6e4d94008a1a91c80010080205101d47880180800c9160b658803828974800124ca70400a008020b1002004801e080ae9d0010388084080020b037e90802c086dab90001a8802a083b0f30002e48016082a3530000a8802a688c2c01c208003590ec1c0844c70e308001055e858002a08138cd000354801402dc140016084432100006081200232e0009e08002830a3f0c812a3a27b000d408159b30022888082077664006886c56400300839c610006d4801e3b853800961e2734001009ef36700000c80020cc80800221def74001208002f5007a40803c4f48080030,
  0x29fd800c48051a00240080788b0014a08246052764010216edb000203a22f0001608e21b3000024800e0800bf50b1ea880be0801fa50011ac80142883dc0006083d5bb0005488024080287500271080724446f40004055bfc004201bea0000608002dd0a6644802a4c014000020800859002894800a0de528007408000a308002e30373c100c008023090692c0804803349004920805a950007b4800a080042d0375a88078054af800681dbeb800360800c9d001da4809c080108700271480460623e800380244b8015a486bc4001e0800d0f001d88809e0356d400cc082b1f50008cc801008016cf156bf4802c0801d3903f6348024262e8c004631a478002c1fe3d0011a0801cb7080bdc8042021548001c080006b02e5c080384c46b0001c53a708000608165470029dc8036bf7360002629d0c400ac0caa34001e,
  0x76db0001c84b268007808032630637988048080741b006cd8800808018d7005ba88010082df970004688020080141b053818800a080062f005c94800e152e18000a080009706909c801a080fe750055f0800a1807a4003e7b15e000460848a81000204808403695400320e7c6800760e1ccc001e0678c0004209fe4c003608778c9000150802a0802d6101d0f4809209d508000a080380b0033cc802a08367550005d08008080052f0056e0801603aa4c00ec080863900880c802a0288e800785f9c68012091ddc8019e18834401a40a45ac00fc082277b000df480720801a7b1cb86880460801ead0a8c24800c08011f5045f9c800c042ec4002608000673ea350805a420fa401ba0811545003fd8808a08310bb00012c80180800a93002e44809208061130033e0802a07eb9c000a13a598000c34e660000602ff1c00de08005d101fff88038,
  0x2227c001208008530334188060bef4680010064b18004a080c72d00046c8054080067f02089c806a0efa480044080038f4570c082940ae298026a0834e01000604801c0806b2301b0cc809608011e72e7e2080f20f8624002a08000b301aeb88046080006b0272648030081972900021c806e71f66000160814bf1000f84802489e4340042d03c68002c22be3001b0081c6d50005f080040800a21082ff880060804c55000bf480320819ab1000848800a080028d68c25c80480a1677300000c8006123ee8001441d920007e42be9c003a29acf0000c080c25d001938805605a244004e0b34500028081626b00024080c0080289f0666c08012083ad47000084805a55a7d800900803a13003708800687926400545acc6c00241cdf94003201d1b801bc080993d00647084ec5c55b8004e08c6a4f000064838e3abba0005a08029a10100a4800e,
  0x800aed0024fc802c080c2210002748094080157d0021fc808c07b854000c0eadb40142080421f0007988074080b98300023080dc1731a8003c080001d080002551d38102a608000c1053d3c8150080094fc99f8480300800409017f7c80387fd684003c08012790f95b482dc0836bfb000154802a0e2e40001608495c1000054801e1a7be80024396390000803268000240804dc90004b8802e0800a3900477c803c08002ef0800905005d0d00500a15bed000014806c080b06900180480103fa26c0038080044903c88480823fd24800260c03bc0006080065b031f00800ac75d5c033e0812253000a70831c08003df015a68801e0800653005ba4809e080005308002870a114100640800d8d00c3d8800e0800f591179648010080648d00044480600c453c00d808000bf01278c80300804d0f000354802a354648005408005ab00d830800e083e2370005748010080b8cd000c84803c08031a9009084807807f974002463207c0014,
  0x8016750118c48022080e8e500561080c87183400012080064d040a2480300832abb0001e4808406e44c00de53241802440800b5d00ced0825a0a27ac0082068298001ab46464000c0801ff30016cc801608003fd003b4080120830aa9000054807a080ae4d00078882227559cc0084070fb4016016572c003608c0451000030800e08214ed000e14805208223f90003f0807201d454001801d91c000608000835f3490806edbce5400520800b1b0fde30802008000e901e83080640803ca702d3188032080025102bb04817e080220300a99882a20800b0305671480ea88acb0020823afc0001434b148004c0802f83017400809007d76000440803307011ff8801e05cfe400dc080ce8f000c6c800e21c5680004080149f001ec0802008001392170008058461f1000980b2660001c0800067080009d7f1c59402c0801a690520f0803001f6d0004008005d108005f30040510072,
  0x801ddb17f574800c34bffc0048913824006001ad8400203ef314004608001df009768800c0800047080005903f361002a080335f0015e4806c0c28d4006e08001c905ddd88006080b9150074d480160809fe50005a0800223fb9400c60801e2b093cb0802ab1c23c0096389630001c0800be103cca880660800da327e2ec8080080c17900017c804608000110e8080803620000073ca9a4800608020630029b88008080045d066f68805408005270058d08028233400000c08007730113b88042080016f01c14c801208005950177c0801408001cd20f3f88034072c900102080302905561480f629f34004ce080436900255c8024144984005a4d41f8004a08023f90180048012084aea5000110802a0465440018080017b02593c803408000f185212c80d202fb2002340240d80030412f38000c08000593a2c008008080661d0002b0808a829d6c003c41e5740036080ac390001e88072,
  0x800841012f5c8048035c5c019c0826a9700008480560804627000a2881f63f4ca400e40801f99059ed481380800dab00222c803e08530e9000098839408003b90af0508026337ae400460532f80032080092b0056248004080e4af0018cc801208003f50ead0880140249a0005e08001251cf77c8056080002b0800035964a39001c08006bb54bc40802c08003d10800595006b7901020800cb90af42480120801bef000ec0807808006fd15433080ae106324006a0801c550a01a08024083b02f0000488042080003d25e84c807207347000360808ff90002f4805403ee5c002a125b68001a09bd60d000014802808c064001408011d100148c802a0803055020318802808208510000a8800208add830000bc81686bef9c037e0803e2f00639880845776a0048c0fe558001e080969d010bf4800408cd079000024801808000e50842348030119a54003c0213cc00329bafc800160ac3beb00000c804208025ab0967c8801e,
  0x802c9f01ede080bc08002e302979881a808a085900004881140739b0006804a0e00036d443f4001e08043bd035e788006080b8f70011cc811408014e3027fc4800a1952d0002002285000461b143400140802ff900083c801c0802bcd000f3c801e080009d023118809060a4b8001808000ad080031d08b939003c0814707000e40807a08002a5061094801e08034910005f080780800053080007f05866100ac080011908001af04c3f90056c442b4004808eb70b00001485aa021f48020c08007790170e080300866665000040801c08037ab066eb880122b58dc002ab022f00054080405d032928802c04a7b00028080586d00054080060800c73002394801a062200009608002bd080354805403ce6c00120804c0d00324880280802bf90019f8800c01eae000064762740008080022d1cec5c801808004c10064fc809c2df434004c08001f306287480a40800503003bd4801e0200000028080115f0077708002,
  0x42073402ec080051109c6b481d608002778d8960802a080962f00080c8018ced9dc003008207a9000fec8016080933b0003308026d20854001c116dcc000208050a1000a18801684efdc003c0895b9300002480120800d2b14e20080660d665c004208003fd924690803e08029a101de3c801e464a9800b40800b1101637080940805a13010ab8820a08011c30022d480080801655000ab484ba0800dc90674d0800808010b10016408078082d6a70001d080243534f800226209ac0002080003b05c6c08018039b50002e05f76c00020800fd3001eb0801c05557800546d8f90001a0800b4700166c801e0800503b53e208066080e54b000164807e43eff80024080cd3f000a1080640f2bc8014611a1ac0046080c3650002d08012c3eff4005a1798f8003c08009c70a85a080140800eed0075c880486e39a8018a08412f1000114800e08016c3013c48816c0773a001e0,
  0x2a2a0005008010a3001280800a080050910c7c480300804e170035ac82c424ad9401da0800859004770802a08a3b1700009c803805f3fc002a084b527000278800c0536e000941477980014401ed0002a080a49300abac80240809409000244800408e2b310000548026024e6000be25635c001a09485000ac080156500697884da37770c0002269a20004c08101ab000618804a0805deb00311c8018083a51d00004480180c613400121c38100012064354000408bf8c00240800e7d068694800e080c7cf000ca080e4080065500a168800c08002697ade80804c6875e800381994c800063fbbb40012417ec8002408001010f0400804e09d5ac000a0756300050d9f0f000169b4cb4006808048550038d4801e0802f4b0077988028047e3800243bbf20035608002f53910f48016080025708003d1011aa9015608021f10097bc80bc,
  0x802cdb014360802208023f902e584803e07b8e000708d120000c608113950003fc820c17475400589011c4017a080016109a4e8806e08053ab0182a481a2080109d010ae88246080089b2101ec80986d71ac006a0afe48001a4eeaac00100804e9b001a04800208001610a0510800603e95c004202ba6000940800a8b3b2c088014526b7000521015a400a80b409c018e080023306d9c08066080817f0082cc80ee0801bd7012c7880fe0800ef9187bd480a815f9a400d0080174101011c817028439c027c083aadd00007481bc02075c00600803749001c54800a0805d470248e88014080064909b4a08018080403f00167080044aa138002a0800ac10116c480180800083361ecc801a09a776100001080900800097894010802e0804d5901202480240800b8937c38c800c08061c9002a24805a35e4a000240800dab094d28803c0800a4900f42083bcbbfb6801720bbc8c0012,
  0x801c27000c2080880800bcb0063f0804e0814225000e04800cc23064001e57d0e000422beabc00320947c4300002880ac0800aed1151a0811408a3b710000188032020cb40036080074f00459881ce08222cd00019c801c081196b0002c4804e0800f17009588801208196c009c08032c9002a24806e08000c5080052f03ec8101140801391006518800a77255400980800eed032c3c80280801549007254806e082db35000188811e08de013000024805409bc07700000c80c095f85c02c07b5e6400225673c00002047c8c005e081181b000c0080720b17a4005c34a75c000a66fb1000960800f2522ba74810238d1e000ce08045e3000f3480600801b7f1eef3c80a80803821064ae4802e01fcc8001808006551539a88012080189d00855c806c087808500009c8098080402b00058c80960855733000050800c0800bfb09eca880fa03176400120800241080037700ea610078080006d05aa5080200801de10144708048,
  0x805347024600807e01e9b400302e668c018615616800a20440dc00740800e5712e51c805a08005ab005258802208067cd006534801e08008a55343a88198080262901a4d883d20807aed002274826a078390000c08011c30293888026032674003c027fbc003408000b304c0a4801804655400140800c0b017b1c80300803e29001b64800c04471c00180965bc007208008f5045388811e11d4a40006080279d004da080c2081510f00050c8066080032b1f3b5080180804a390061a080b8040ef00092082c52100034480760806fd301b1e080b61d84740058038fdc00960a0e4803d40803571032510818402b278003208053f50003d4801e8f60d8000c05fad0001c08008830037c88072368a3c00260801b3b01e458801657a464000601d3d0000e0ff13c007256e9f0004606833400aa1000a9f008350828ea5a62400ba,
  0x82fb1f00068880c4312570024003e0d0012c9601680002ae670400e2080004706d590800e080166901f2a480481a4cdc003608ad275000038809008000ef080017f0f8a390096080a1c017e091ee6700003081b2080194500208c801e097b89d000010803440a538009623d8f400140aa44c003408024670ac68c81020805b970017e8808c0800125080028d04d351000a080556300f8ac800e08000fb012260806008001eb080021d016b210012080f42b0000f480180800655050074805201a9b802de43340c024a50aaf8006c0800623cc9cc080842d56580032080059302e1fc807201c5b0001e0802eb7000aac80dc087358900002480b617129001b60804729000be4805e8de6e80024066f60000e051854015603c808002e080316100e04c800e08017d5028ae0803c063b48002808163d90006488006b03f4c004e0809509000630800e1b4cb4004236a4300028,
  0x22f880028185ad8006806fcf8015c080121f009220840e08007ed00409c800c0de2cc000a18b4180008841b8800a00bd948007808079f7000d9880184e14b8001808034ff059bf8801e080017503501c800e08004090755e080480822bd9000070812a08013bb001794807e08194e90000c08006080019101158c80120592b00074080033d0cb6f88088080094f0c3ee880baa90f74005a0809bb100fa5082001d10d00034080102b028e48802c4b7ff0003c295e680004492e700002080e7910001b48024080009703064c80aca7586c00080800287121dbc86b8668dfc00f8043334001008104ad00024c802615313000060d007c0010080010103adc4c008080629b0154c480064b46a800460519e40054080f5210003e4800c0348cc00260800a9994fc7080760805c3900387c8036c792a80024080006706045080a40386d80018,
  0x8243130006708042080232905c7c480160801e01008b20800c081cce7000c48802c91f130000408010f300514880021809dc00280800e4b01329c8036123a08000209174fd000014809a0f92700024081949500043880e6084fb2900017c805208069170002e8809e0808c9f001a2c800412a95c00060804ed10022388138068a48003802940800c4082ef75000240836c080097734be58842c9736b0002c81ae680024082fc7d000310800c135ad8001e08001cd154654803028f0e4002206a698002099ed38001008014e71f8678802a085210f0000cc801a081731700013080180801e2503e6e0803c028718001e0817891000afc80067f1420002209dac400b402a39c000c10112400e6215d100028080041905124080aa08254bf000554801c04ea2c000808052150005b48012080041b00a4008040080155f000d8081ca030e6c0036080dc390045808024,
  0x93dedf00002880520b58e400065b2ac8000617e914003c088a89b00006c80c6396c18012c08001850c61e080620800c9500b20c801e08000d313d9e0801608003d156f6c4809208001b73f7210807c0803167001a288012080963b0004ec81d0080177701c814840c08030ef03573c80720800cc7002928819e0806ceb0018b4806e080016708003590433c1001e08101bf000d24802e08003710835388012080346300a9bc806e08005c9009758807e081ca7d0011fc800608eb3ab000020804208098150002e48018080f22300013c81000845d3100003c806808155d7000164804e0801bbf03b0808012105694001c08001cf0b358c8050080281b000bbc80900aa5cc00c408005d1053004805a080df3d000198807eb7489c0080ce5cb402fe0418b0001a9b009c05b25295f80096080089b07ed848034022f8c004e61d1d8000208056ff00650c80404e25bc003e060f6800340847231000300801408002e3012e388084,
  0x80ece7004424801089be6c00780802b4b02e3748032081bc8001e080385300588480843333040016080048b030678801202f9ac005c01b674037e0381b002bc9b2098016e0817d2b000d8c800e2e17e00010080107b015b40804e080317f001944801e0800209058698801208016ed044034807801c9bc003e0801e070027b8803026aef8003c0800683003200804e080040902e87c8064165dbc001a047fc800040800fef0017a0800c08009e36ca188802c07e4d000c6088870f00005c8058080161b00d674808608010f10031a8842c080874700ea70858877cfc000ba0806d27004fcc8006080035b0f9c40801c03c138000e38014c0012080eb8500020880040807a7d00084080540841a130001c880020803cf101dac480160814b87000198800c08162350004508030a9a1900042080483101050c801808001a500ab6c802a080b8210071b8800808011ef2a0448800a0800779107cc48026,
  0x80383301f548805c08090fd002920833a08001f302153480960804d5103f48080020801f7b009f64801e08011d12014c0802a3765740042080092300fb68803408054f700d50080f20801931008c4481841ffa4c00326a16b0000c44be68001e0c7a84002e080011505af00804e0948e1300000c80681c444400be080002908000b58070a9015c06ac2000020805b3d000584807e1cb220002a08006470bd9348058080015100b6dc8002082b9870004d8800a077754007a08018a7015f7080e208010a501dd9c8524080094f02a4ac807208001cd2460a0804808001613ad810800c51c3f800701f3b18000603447c00200c367400306fc32c003a0878f35000048812e0800b99200a4480d6080129700741080500350f0002e0800f53001eb4804808069e500147c801e08031ed0498d880081bd7f8001e080023353fdf48018d05f1c007e0804625001130800408000351cb4c88024100002f2da320804a,
  0x2621f4000c08007d37227b4806208002d7097b5880f4189ae002181e1a9002dc0591b8012c08000c708001b101a121007617d48c000c035cac0002098d980024080026b04ebb0801c08031270013688042025914002601cfd8001c080826100e1f08080080061f003d308016080004306893480661c2198000c08018b9000fc08068080d523000250811208010211e0aec80d4080385f0012bc8036b9c248004608505b700005484d485b33c015c520fa4001a08043cf00081880900285b8001610431c004e087debb00003080140801d9f0018c880840800f0d0015808022086ea1700002480f20801ba7150ab8800a04d63400200801a350014e4801208008f97892e080180800b5d002c308022042864006e08021e500f0b08078831e6000480850ba500023080300800d138364d0800659534c0108c61bf4000a0800287080094f006781000e080493d001894802a080041b003d10801c,
  0x8003710a9ce8801630ea3c004a0a761800361401dc000a050c880032082761700037c804c080aa17009e1c80060803cf70439208120081398700036080aa0829bcd0001348268080009d08002e707cbfd01ce08016330090608066080010d02b95c8008083624d0000dc801c080721900045c802c08033a300197c805208105850037b08006a93a1c00a40230540010080020b04025480328cc918001854110802800803ee100112880fed004cc0016080055d003a20802c08315670002d88010080d8ad005c5880900d5018001408000950defe0801e0805e57019cac800608017bf001568802a1857bc001614a37800560802f2701b2ec803c79b54401203782fc0022080102500dd70802a07c3a4006208168f1000b0883520ac59c006c080010d4febc48080080008b080037103a54d005a1496f8000c081758d0005f0800a74d2f40050039cec000a6939a800a208021730444548030,
  0x1a4e1800241f8550000a0400bc007e76572000186b1090005a0376d400fe7a32000046081883b0020ac800c3312e4008c02863401c823201c00ca1aeda0024217d5a4020208019c70668888080a55788000c0801d53003380806408bc08000608005bf17f0ac8014081355300017c80120d1ae001c8080019108005fb00cd31000a0842d9d0000cc8006080001d781d10804802cee0004e84cc54001e08003dfb74d28801e08005991f6044801808003b90534b48080080010d0355e480343dd76c00241c3cd400680800cbb07298c806a0800d55009df882063366dc01c808011f5036914816208005a700299880346f3240003c0620e800545e03e00008412910000a0800c770bd7ec80f60802ba3000bd0803625dff400140801279037f94811a0800d01007e0880880865209000078806c0b66a0001a08010fd3ad2b482e2,
  0xa2ffc00d40801bbf007b94827660a5c8016808025bd0010d8801008018fd003c7880180816e43000228804ed8b91c000c0a6254005408000bf01d8ec80a2086358011a08831400f002aeac0008033bbc00182f80fc00180b981fb00000480160453a8005a0274d400200316fc0094080025702e0a4801e08011f51c8540802019d080024408522f70000d88008153e9800124f3ff4006602f3c8003a08050830013bc800208000e9080037102698100ee0c3f0c00de080049d02afa881ec5b8f900030080032b02463080d405aad8001e768104008a08003c732426880160807c67000684802608004bd2ffbc080283a935004dc0fcf380028073d2800b00800af31871f8801e3d5f04000c102e8c004603c7c80042080028702933480140800a8513402c80540802659008cec80120800c11005230803c0800061030bd880c0,
  0x8d5b4000a081888d0017a080260806d73010414826a05ae00014e09719a3000024801e062418006019849800cc08134c3000b70800c080020b0800347012c19000802a86801060b33340042520698002c08149a70003408180080032927d04082a4a20b8800740c2e700016081e7b5000bc48032454400001c0f16f8005008002e7007058804604635c0258081b89f001be4802602bae0004205e3540006080503f00a910807c0801c2d002a48802c261a4001e4080229100dba8803008001df1061e8805408015411ff5f0814a08001370a3cec804a0800dc944c558803c04471000660800ab5002bfc80480804f09010f648024080064900a234805abfa0980276080029308003c701039500d8080f35b000acc800408006a13eb79480021fa95000d0037a1000180d5780004403b498004608000c518270c801228c6f8003c0800d0105f070811008072b300055080ca,
  0x782e40003651ed94003016ce14000a038160001e080065b0034d48006081719d0009a8804208002c5004fd48018080676f01aafc80060d747800062088fc002a0800dd30025c8803c0801ab1001f808170080079d0b37e0808a09e4f4005e080392301a910803e2dc8e400420e28b00028080005303a980800e08027c10071b4804c04e35401d41423a401500a66b7900000c80e60a825dd000008823e01ae7401320e8ed80014af27900012081df9900019480160800a75270d20801e08004d5006204803053c394001a080004f1e3eb080189065e000281d90d0004e08002878c427c80721a9a9000380800cbb1d83a080b20b22fc002c080023b08002f90384f501aa0a00c35000010820829d000000621c81c004410fc4c0048080107b00c914801cb9a18c004408003ad2f8d5c8070080ca7500624c8012080329f02f5f8806e12bc2c0084,
  0x10b988000c080080f5163d080240800065024428809a080033b08008270046ed01082656a400860801835004ec880480ca2680088547518015c08000670239a081440c3dc804620807759000b3480c209a5b910000108048080002f080028d04f101002a5544c4007e08013bb000df080102df8d000240803df3002418800e0acff4003c080138b008d5c815a1800007080004324ea01403e0808f1d00e33c8058a0bc0c000807b58c001006d7940014112334002816394400240601bc002608020ab0017d88042373b1400127a2730000c0816bd3000b08801008000a308000df015f19002a0800e871236548038203494001e18cc08004602c9940020080023b08fdf4805a080026b20b1d88004080006d0345f080326286b4000608009e30196408126032b9c00f608001b10d0b8882a609870400cc03448c04800db3c4009a08007db4eb43080480367e00050,
  0x2cc88011c0952c00010081123f0004e0803c0813a410001988090cb0bf8006608089db000294801210039803d4085df91000070802808007ed1f07a080b0132dc00022082674f0000e480020800191046e388022ca376400440800a9900160c80060810d1b003260802a081d5a900017c801c2300f4002008028c100166c801805a41c004c08003b32f225480020ac3d8001c1b34b0001e080d01f00326480300804c6700045c8032a68df0000c0a5988005a08001f305828c8058211dc4001e08023c90b80f8815040339800ec080c4870064a08012080063d0299a4806a01a418000602063400ea0800b2d00d698829499d32004280801795019bd0801e08031c700362c800a080033748f780802a04f4340036080e54b002c4080320312340022080035b0510488056058d8c001806a87c000a0804a5d000be8801a020a7400600800cb50a3fac8066,
  0x29ebc013456406401129d1568022a314a44002a080006b09e0c080184adeb0001e2a105400a008058ff00a584800603568800801d51480004082345f00030080080802d1f0007d0804608007375aa3d4807808033d30040ec80020800e09007630802e6d03a400320801acf0c8330806008ecdeb000010802e0800a3900567c8014065a2c01de74295002401a66d00024085e109000078800808034a5051e0880160931d4006e08000bf07139083e8080018d080024b00b40101880802e0303b630801057beb0001408004936ebd18801015340800d20803bad00c18c800e4591e80006a55a0400100580d4000e0803e29004b80800402e54800660800175015d74804408062210003c480220aa9a0006068ffa0005008068d100f08080540807de900243880240a6cb9100001080060871d6100014c802408042b5004de4802a0800dbd01188881740803e810007008244,
  0x802a6b00fcac806018c34400b40803bb7005af4810c1a1c3c0014080064d0db3f4802408008c300262c801008011ab0257dc801a080398300fdc0803048e42000528d534c0036080048b1dba10806c3c8388001a0d99c40016081ebcb00115880a404391000046ae28800020800d4f24a93c8054081429f00019c800a180be80044080ceb70085008100080003d080009d03bd01034808005cf86b1d0803e0800191080025108a4e5010657c828042c098490004881e100004422d878001808003290109e8803c08021f50095508018080018d023c60802a0805e2b00305c804e4b31900004994e78002608378ad00008c802a080007108000d328b5790034080282109c66080561fbbfc002295bef0001401d108001008000b3220218801e080e6d50025bc800e0a7cf000903a0150007208006bb0233e48118080d7090001148120080017b071ebc800e081557d000380804c0800599758b6882fa,
  0x800d8515ef80801c081e6710007c880264571e400047706c4002c0800b290096ec807e0a892000429c4e4c003039276400040813fed00096c807e0805cbd015d9880f0082cd130001c881868d0c6c078208016c311fff8805a43a0bc0016080008b08003b901d299000c08001fd016fb08006b81b2c00025da3c000160c5d6c000e0800c5f3761d88006821764008a019738001602481c000e0812fc10001308046a6a85c001436755c000c0800907507ae480341336bc00660759f0003c26e3380038080100f0228f880ca94239c000c080080fb6091c80140801139000fec80240825f910000dc801601c9e0001a0eeb3400642e46ac00180affa4009e0b1238001601c11c002a3e9c880068062ac80010082e3cf0002e8803207040c002e08026c300bbf8812c0802b330022b0848c2572f8004a,
  0x315e58001405fbd000240812e1b0035488016180000ba9e21c800808012b507167480280878e7500003c803208017e10020f8800c0801b7f006ca0802e2736540050136784000a9fd89000360800eb700240c800808093f700044c80480af364004208043e7011000800408be78006014e0c8003e080029300607c80460805395026bb0806e080ca9f005b7c8046080b62f0019c880204e5668000608038350007f4809c9d3e7c0030022afc001c2bb72c000c08003050588fc8056080059304f88880060802b8d009ea4801c080136921e07c80440817abf00242c80ea4eff28013007d32802540804e9500224081fe14104c02860801e0100994880a2080335f0017c480bc212e4c01660817d0d000270811a08008270049d480140800f0d00292c800a0de6c0000208005ad00bfec804201c348002803124800140801d09000940804214ff740010da901c000e,
  0x805f65000c948064020a6c000e0832b67000220801e23a5d40028127344004a08009eb09df408024080d6e10006c880548b05500028080139304b900806e0384d400240c5bf4002801e3e40062080568302603880c008ae680030881c6800100803d190009788050080038f006998802a08004cf3f2384805267779001b608066070069b480141094ec005a24f92800fa08003d100468c8320082f3030001cc826a156ca0000a273edc0018080cf7900072c804e08018f5022b0080320c1354000408039bf00054c807e080b567000258800e07db94001c0800eb10013148008080032b02b7b480400800923086274801808314630006e4805612a378001808d5c80048195938003621ba1400ae1c1530005ec92f7c004208006a1118890823608002ab8a381480fa080051b27a2f0802c08013c30019d8864008048f70012a880420801147017d3c801e,
  0x13987800241ad8d000140800259056ba880581dee4800360d0b84001e0800fef005490803201c834002e051d5000182b20c00006321aec006809f8d400100800f53085b0c800e08d805b000038805808029d5076db8813a0800b650384ac809008a43e700001c80d6080076d0051d881341dbcd0034008003d7008b5081e20801ca5001594803c0836e650000bc804c136f14002a0ec0580012080004908007cd0379750078080144d339e4c814a069780006808004eb2c9f30802208015d700204c803202cb580048605ba8000c0899d0700002080060399ac002e03b1d8001a08000ad082b04801e2b8ab8001c0837c4500021080920800cb526fdc480602137840094194814000608000df080018501e7c906d202c04c002a08003290717c081101ce8e000240f287800902a20a80006bd383c003c01e42400580a8dec0020,
  0x1587300054080038f0d70b8809808231c50000b880a62c6ba40170080067f0f181c802e096030001a08024cd0069dc802a0800e9b184e888046080160707a664801a02d0580034a22e2000aa0800acf0dc3ac8016080179500b8e08330028a40034e0213fc00b0029824001eabb698001608013eb07a4fc804e1d394000261278ec0006a834e8004e0e64a4000a1a10d8001408046a901baf0802e4489a4002408005950065ac803208006ad016a388096058b94003c0800e570fb5c4805a080044500ed70804ed1a25c001608002e30800949005ad9002c0800ceb0196708010080047f097b9081d61d493400d6081fcaf0000a88192195a140014ad3f2c0018081063900061c80823ca698003832237800121e5fa400180800503d0867480160a71d8017603349c02ac07d734011a6fbf5000d80812fb30005008004,
  0x37fb54002a080158302d300802656b3b4002208000e50150308078080d21f0001808006a1a6e4013a34cf0000422097ac000a08000e908000ef034009001202b35c004208007eb02a9c0801408013930449d880c60c0acc007848a4fc016660e7300582080430f04428c80a402c2b400281003d4004a200000d772060c004080100f0141a8800c0303000038080094302017080c608069f70005d4806a080b141000330803208005cb030ac48036080115f340420804802b07000a20df874002e0800dc900c87080181d490000200814fab0007c08010b931600050b8ba00001808002870200b080640810601003918801855d118004a0833b230006ac808ab18a50000408006a1203fe88456080191501233c81160789700196080004908000651401fd003616453800480800fa119b73880680803b5f00602880480801f970015b8808a0800a5703242c80220804faf0005d08060,
  0x116278009a080050914565c804a03cca000be6125dc001e086aa870000a8804234bbdc00180927e400140812f7900013c807e08004bd01b070809c0813823000118805a0801a3f004b8c846e0803fad003da882d06ef9c8019e3dd4ec007c084743d0002ac80080236a40028080a4930043bc8002208210004e16dc44007c0801f670800c4800608001bb08003a9019b91004808002653475e080067a955c0096088b48005410000c162f88080f20804465046724800a080008301d928802608047dd0003f4801001f61400240346140024207f9c00122f4228000664949400920809cf1001c48809a08008dd00b1b485b405249c0024080016f026ee480463689b8005a08000b501665c803c080a141000a8c800e080074b00b4808012089387500001c800a080a5970015488038080a3970005f88022099759700000c801a08137e30023e0809ac2ca24005a185e080012,
  0x8016150080d484320805d6700ec5082e008022b70a20308020151e500042d16734002808012b50233c48006080715900351080ec080017f080065b00f0c9003c01df60007027b580001a839e7c00220804df9000be88030080f23b00043880485b2d38000c080a7d700060080245a3a98000e0800c9d00153480060804739001130803a08002ab0686c4801e080016f02b0e08042080e8eb001314803c092e24300000c8086704638000435a630008408000c1080015101fc69002c0807b550119308016080214f00a79480120317a00020027a60000a08055b1001eb4802a080582d0012d8805002c5b8003008017630935a88712080010101acac800e08dc381000068807c080024b03d5c0801a978f34002408002ab08eabc801c082d5930001bc8068031dfc00300833df30000dc80b208002e30c79f880180802333020ec8804e02d564004808028db08bd4c805a020f280008080b3f900b06880402e30f80038,
  0x800b57003a088066140eec00260806a37011e6080180802b690013908088081649b000360801e02841c001a3950f00024081dd590000c880a80b22e8000655e794002409f59b3000014809008648b90000348012080023900d3c0803c0802e01001da8804808019b509908880242cb2d00004084048000e08003a102e5ec8040081058f00048c8056080007f05de60801004b480002601b24401860a7cc350000088042032af40712080018500a980803208010fd005aec803408013453d811480200b0a14002429447c00060475a0000a08000a3259b8480180800bc3029754807208000f108004090528d9002a0ca41c007401aeb4001c13e3fc003c02831400320805efd001688801e08f15c000406c95400d2080587b0008408020081b8cb000e8080100800151080058f023821000c08002090c45a8802a08655550001d480680800f0b09f6a4800c080128f02964480340801d87013dc482d8,
  0x800bb71a86c48054082068d000914802806189c00780b982c025208038dd002400805681695c001e08a36e5000098807220eb6400420800b930233f08180327f500138095cc0013c08007eb099d6881040a67c00046080019100f8348020085b4dd00005c802e0c3d08002a036aec003c0800125021e1c80a428270c005804cbcc003c08005d57510a4813408000c501cf34802a02752000060bd21af00000481ba08016452fbb6080de08ee0a300002480e6080094fd845b880de08003ad00f79c808202392800360804bd9003f9c802c0827cf7000af480789e743c000a08013bb02e5f08024080a7ab000828805033365800c4080065509b5e0801e08009c701b3cc803608000c7231768802002aaa80048080016f0504288012092a825000014803c080aa8100071c803c08599f9000064805a08028670c2420800a020bd4067e080a35500033080f008029bf007890803001a130006c,
  0x46134002a0899b8001e08007c300297c80181dfea4003875335c041e01e9f002ba08009c700c6f480580800c3100a4c4802c0ace44002e080230904d8c8801404105000120836a0900052c80160800493cbf340801e08003cb30e0948078a4db34006608089570001f88014080023308002950195e1002a0ab37c00a0080041901256480780800035080018d377c1d009e6581e0000a08002cf065cf480b646e220001808003b909db508034080006108001670d3ab900206fd2c800fc081ccc7000c10829a0800c2f00b8c48072080521b008ba881fe0cf49c03520801693032fb8800608058df0029f4803608928e10000608018181a1000960814aad0003b4800e080038b096158806a04872c000e0a7ae13000008801c030fc0002a02a45c001e080c917001bf080080800449032960800c0800503083968802e2f3964000c08005170df3a480f834f8d400640e43e400f63a1e500032,
  0x9f171c008608005810034f080300fe5f0002a353eac000408007bb003a2c803c080002907fe848068b189b400840837dc000608553990001b88030c12128004264da7401fc080463d01439480560824acf000fb08010080016f00eaf080260806c2900029c803a08002bd05ca308002256e74001208073e700890880220800dfd003c9c803c080011b00d104802608078d30002e0810c26af48003606c48c000e85bdc0001008001e70c2b20802408017271c513880542084d0010a06438402fa080bd7100024884d85dbb38001a02988400f0081ee93000afc80180800305005edc806008011a500970c801e590248001012b6b800181fb528001a5de0b40024080c5a10093bc80400800223080028d05fcad003824df9c00460800281112650802a080062f00ec94803e08011a12e616080283c8f100024080031d00eda8803c0800b0324d2908080082a7030001f0800a,
  0x99ab8c001617be60003c1c06c801221770bc001c08e32c001208000a708005290309a90030080010701a178800cb8443000a8080044902e74080483455d0008c5f5c58008a083befd00005c8258265694048c080aa830014848114080051508005a700874d00720800565028450803c080085f0036f88042047c240016029bf8001208096fd0002f480180617dc0030080059501d4fc80660c4a88004e080006508000830249b5003038940c0084080396b00891c80320800cb572af6080b408d1a80016486b9400142df14c00883d1c040066080089b0095888054080260b01dbe08096080007f01cc5c800e299498002e080010f080015102d7a50018080178d009a8c800c0806dc1002bd48002080006db141f080c00809e0b00a750805808007cf07dac0808008003e5008fc0800408012b507819880240ff870015602958c036202ca800142918da40018080285b03cf8480d8,
  0xaee6c400180805f9900093c80383aba4c007c9b9bbc00420801f670590108062136fcc002e095effb00003080560803661000e24805a0801bbf0081b08078024fe000040805fe7006588802408001b10bd510823c08025b10a104882a42f0550006e080050300447480fc080a1ed000424808e08000c14ae1a081340acc88005808232bd0002b8800635f7e400240827d63000f3c813808022f7000ccc802608064f10003e8803a0800af19a869c80020802c410008c08054080033d097408804c080199701338080f20806d61000dcc803008010910015a4801608003cb080057700aad1001e01ffec001a0809c2b0004a0809c08037ab004468814808060230037388320a23f38007608002c50282e4803cb90604002c8257f4004e08007450384408060080123702218082261f60d40290089324000409b25c000ed531f0000caaf128000447f670005a048c3c005a0800829002718800e,
  0x800bc3249e308024080017f0d93788034080001f24ca80801a599a4c001e2e5eb000220800d1f06249c806608004e10fc60080324dfdac00240801a93001c84801c080060d06d9748002b369d8000c08010e7009500805803b010002c0839b3300033880880702d800e0087b5bd00003880040801e890143a0803e0501a4002a0801619000fd0801208009f5001cfc8070080364d0244748080146324027019669c03a011cff4000c080be2700068480741113f4000431980c00442d308c0096081e547000cb0800a588f9c02540804417000404803603d2f80016da8e0c00140df34c006027cf0400040801b650008648042080103f013e488044315b6000a002772000020803ed701e0dc80ac1c725c00122ca7e0008c08007d308bee88028036df800680c9d78000a081d0b70002f480c246b1900004102108004e,
  0x8088cf0004bc808aa3c140002602168c00780a93ac002a08043af00b81080460800d01016c7482780800f4348532484c00e4864002c47a404003008006f1002c74801e0800071080020908a5c1000a0461f4009608002770800773006181000c6726780008081881b0024b8800c0800ffb34b4c0801c029928001206593400380250b4006cc098fc011e080020bd41c6080d40ae35800180802335052dd88010080136900124880180b19a800600dae08007a0800db7194444808a328750000a08003b30c149480f0080568d000d5c801e080074b0c4a40800e027b74009408016eb073b6c80064a8bf001f4051788002a0800083024784805a11b700005e08b0140050086172d00002c807c1000bc00b60816abf001f408082080206300675c822e08010fd01aee084fa082805700007c800657bae00016080232905652c8008026614008208078770003608038,
  0x53c88005a080014bb3079c8002080028108e5a08028081188100075080140800607a37a8880100800bc316db6880181528f8003604a2d4004a0800ce31e9ce880102b8d68000c1cb7e0007a0806d7f00349c803a080007f0ddec8801ed797540072022ed8004a0804e53000764817e0820c8f0010688002662f6c05765cd1b8001e1749a4002a66197800b40db760017a0254a40034080c89500018c8030080016104ce3c806c0803e77000684800c08004930440ac8084080d5650017dc801a080bf39000ea88088080022d8f35f880080da8d8004c05ebc000183b7e7000600801ec5065eb080ea0800049040c8c803c08005f3009a5c801e6677e80024021780000c084da0500007880140819991000140805e24b9c4000e08000ad033958800408029c304eae080c001a6a0005609f4377000014800a08052ab0005a0801e035a0c00360801d530162488012,
  0x215810002809d740002c08000df34d7b8804c0800599115a10801a0a5bd401122942b8003e106fe400dc099b4c000e10adc8010808041bf03f8d8806629eab4000a08004c7102d68803621024c008c0afd24001c0801df90a884c803c0800f0b004a7c803008077f300030c809808001a3596e5480480497cc046808002d700e7c4814830069c0030098122300000c802ac610b0001220073c00d40800a7f003f5c80be08000df080013710c279010e548c4c0158021dfc004011c604000208008270b5e2880a218e60c0006080077901cfa8805208007d32eb6fc802606c6080028083da5d0003a8803202b934004008006653370a480200800be1031fac80288089bc00360801843047d18804887fd98017664d22401f83bc614067208001850110688004080094f0b5dd080740800d690065788048082c96f0001b8805808007c90316f88018,
  0x800f6705ad98800c151d10004808000fb572dc0802c080011570916880045d73e000081d7d100028080014b0800257011581001e080035b00713480200801bc50011cc80883e1f3c00ae0802141000af880d80802405001bd8807e080b2bd00041480320803497001c888582082742d0000ac81440cb4740060020534000a0829147000c1880083c1a98001c080062b141ae08078080b8eb000690812c0801e3d04abc880f20802fe701a96c80480f56b4002403203c000a08001a504b618800c08001a3018db08012080dc6100021c80da08269d1000aa8802808036610097f88072080114702840480480800859014484806801b14c004016b8ac000c08320b30000cc803002de94000673d7c00018095a9000320805e0700b6548028af0df4018208012d10022e8811e01b7a4008004552c000a0353e800263ce3e4000c080a24300034c81ea42ca5001985a50a00008,
  0x503a00048080668b00087080081000ae501dfc0802485fd0800281b64c80036080181d1b2bec8048080006508002510c46bd00c2060a5800ea48c3d4016e0294f805aa080011b080015b03b335013e08002f5080045d0095e9004e0804bbb00218480120a81f8000c5cde100054463ba8009008029e302c9b8802c08013ff163930801008001510b89b0800c190938000808003b9004238802a7983440016805ba8007a01e05c00120824f000060805b790008b48006080062b331d18801c080329f0174008030083a6610001e0803e02f4bc00a22ae020004c08000b3080047f0252d9010408404f3000140805413589802880801cb70063f8841ac8560c001c080011b0a21d480803d7f140070166ee4002608003df0072d080360a8c34011e0579d800f25eb97400120800bcf001640803c08001370a2928800a08017330067bc80320800617006290802208004c70584348012,
  0x800fa30529e080aa0800233012b2480460800c9d1105808036080235305e38c80120801dd70055b0806e0801ec100219480524fcd70004e28e69c0066080120d018d68801e080074b002334804e3a2570008a0805d5500029480020800329026af88168428d6801320800eb735e04c8444082be89000604800a41e3f80050ad42380034080085900aec0801a0800ac1002f5c806408693d70001148020049bc4001608021f1001c388006080c19700a1ac8042080008b05bf08807408005930a7c60800a48afbc001808018b901f77c800608001f3c785d0801408018d7035e58c0400804f75033d08805a0f93cc00060804fb70055c88018080586d0065e8803c08006a316b000800e080f9c000a08016550018308048080001d080003b4536c1012c08000e5080035901b64900200d0c48000a0803d9d0017c4806001ac4c001e06436800cc0801807012600803c0854eef000138809273bdac002e07e49800144dc1200040,
  0xd9cd004201c5ad0002405d358003a080b4e50005948026031df8005a08008bd021b74808270035000d20804a6b03c7bc8084080fb9300015c82961a7a5800367fe9040006840980006a080020962990480202b04ec004e080a3e10054b080c608658db00016c800a08037f7031d708090080023b0087308026080112d04a63c803a15e0100002080b47700373c8076073da0001a30c4fc001022ac7c001410a6440022392ca0005608000ef02ef54800a080004708000bf1852e10054080357d020178801e0c1f8c001e0800acf0795c080260835d6100020c83460d5138046455c220006c080b915000188806cb0f3b0001812ed40002808082b5000210801e080031d0192cc8014a9f94c002409910f50000148016459dc80044080141b242930807808094e1003f2080460619a4004e32edb8000255b89c00040869df30001bc8006,
  0x8015c109fd84802208c36a3000048811408007b50043b080ce081cafb00009481a2020cd00084128f88022a05470c001e1a70f8016e0815a9100016c809a022fc800902fe18800140803a03002780801230657400b2081c1db000a38802c08002510a1320802a9bb0b4004e09139f5000010804695d45c006c71c334000e13bd30002e0801a7d0168b4807a29e3a0015c080006d0d6fd8800408001070124e083c072c2a002fc080f0470034e880ac0802ddf00c03080020314740060ca679c001e0805e2b00a5b080fa67e54c00d818f0e40032084ad8000402afc0003e080073700869c80ac080cde500291c80140605fc00280b60c40062080a3c7000230803001f3f000040801cb50180188002080003d04f684801e02d4b8003a6f863400780e1414003e08028d904f528801010ab08000c0a7a900050,
  0x1ba1c002803339c003e0802ecd0328188058080009508000ef0217c9001211e5b4000e0802bcd00722880643050a003c8080094904dcb080d6088b71b000024801ab2403000820800c6d0c9c84800829d3ec0004044f1c00da08260630000a08016038dcc00661f1da8008625b91403880809caf008694808008068d1000a64801c080096b00270c802a080083f036240800e2362c4000a64b0f00032080c83900331c806c0805c4d01fffc80b44d4b1402ce026d9000e00809793001af0806c0817c03000098801c020580004853feb000449bb0b800540802c170142c080280810d9b000270802c04ca0800040800175031170801e080c70700141c80c6a6b64801160801f85000b14806a0800ef912e7488060080050319633881bc52e510005408012411b42a880cc0800d0000215c5ec006c045c140024084919900045480241248ec0054,
  0x808ad7010a2082ce219b4c0032085fa00042080cb87000e44804608088510086d08230792ef003e80800059080007f06186100020805a3b00dc64800a4ddf780020080044901c0a8806417c1c000380826f030002b08004080078d347c8880121aa2ac00140800e590e07048046b3b5f0006c17dd680002afbdc40012080122904aa50801008025311084b0806e5443c4001e080ab11001bb8800a0802bbd00603c80780333cc004212f390005a1ae17c000e01e4a0002e0800335080059f005c95003c2d6c0c003205912802aa080673700027c80b0230a7401964945c800b00807121004588803c08019a3068290801c08001990d0b78809c080001d0800443261301006e084389d0000f483120810a0f00140080d0025f200078885e7000481a90a00002080d17d000b0c80280b022c000208001d312c15880600800665066ff8802a08dca7b00003480700800a7b00e64c8038,
  0x537a000300800059422000803408050ef003e58801e6bd99c001208006bb02be4880203f20c8002208022090009cc8116094b67300003880d8045a78002408001cd00df90801e0800283007d54800a080001f15c3c0803018606000025d326c003c07312400040d5234002c0e54cc0028081ea5700044480300806ff1001464800c083ec9300050480481639a400062d54600012163af4009c080017b08002cf0399fd015208007d3bb0be080a22dccac00ee080618701ed8080964420bc05600800293093284807e08010c9004b0880460802e9303de9c80360d0ce000020d415c000475eba4001808047cb016164800c08cc5c300003c802a083e15b00004880240803259001830800c041898002c08d3ec7000040804c0801a51192af8805c080782500d310804c0807baf003798802408009eb003a508068080043f003a408006080228700fc04801e080bdef00a65880120800b8d01d99c811a,
  0x8031ff002db4804e080037303f25880e00914c802e6080e675000144804a080f4750002d8818a082776900018c806008005cb008f64800c50eac4002ac4633800120803c9703285c804a08011590761f080e42d7688008208003a10c4674801e0801ddb0023b88050a00408007608004094adfe481d0d53e2400780801549000b0c802e08002f9a30110802c01da6800ae08126a7000394804808047230003d480300e053c026e026bb0000c0801b3b04c218814608013f3138a0c828608009430115e0803c08090b9001968808a080380b00f75c80aa4a87000094080016f08002a1011059006808076550002c880060801367006d4c8052032058007452f7500054589ad8003408034af002a60803c0312d8004a24724c00b8087ced7000024800c0600fc0026080072780e280804608000430b7bac80b60800a1f099fc8800408000c77411808018144c3001fa0800a4904ba0c801808484390000748666,
  0x80120d0048f4800a0aa9e80024100004708000ad082b91003208014990028b4801c0801a2100183c80780ca0140042080061f00f66080b0080ed3d0001408210080015d134920804008005db002ca0804408008cb079b088016240b7c001235de2800181df20800128381340012080022dd96890805a080004308000e5046015003008000df080017f010165003c08011454fbe1c801e080c3cb003df880a45948c000880710d0004a080745d005a74802e0bcdc0000c080427d02ccb8807214d14400320800e7100256080ee081be5d000b6482b23e11e000f21ba6b4004603c63000380800a390323c08096081dcab000cbc807c25ece4013a46469802340806227000d4080a808000970b5e50803a3df83c000e08097eb0007608010080015bd725c080360801d75001adc80120800e950b1b708026080d5130010b4805a0803ba703b23080480800f310a8ca0810e05d82c000a08143cb0004b0805c080358d076468803a,
  0x255d80012081e4c1000084800887add4000c08016d310cdbc801208001b10101088076164ba4005c0286f4000c261764003004d65c00160bfd0000607e29400050080490d01ae6080364f68f4000a08000ef39c2a0863c08091670001f88150cdd6e80014cebbe0005408008db0038f88078285bc800c00800a49001bf880840809fa30013c0801027102000140800edb001ef88046284514000608003012eb1e0800e37ad2c00dc021894000e081e6e300197080581800017388ec0803c080020b0d58b880080800b5d013828800408196bb00009080260abd24000a256a70004e080013d091b24803e062e58006c081ad050002e08070081b54d000780800e080010d026a1c806c0493c400660814f470002c080603800002ac916cc05a0808e6301255c83cc081e0f70004dc82f408001c100863c802809a47c000c0812a730003fc802008161f9000bd4800c,
  0x81551100229080420801c331bfa4c804c6b09ac00420806f9d001950803619830c00300805fb3000324806c080014b00e22c802a0800ac1005ad8805c01fa80007808002e302609080363d8f0400820802773001e608272084600100022c8046d7e710003c08000e50292f881620632c4020a028e6000e0084663d000160805804917002a63d5b94008a4f401000026797ec00120800cfb003a188006041f6c007e100001d95b820804809e3b5d000010800a1e42b4006e082ae05000a60804e08002570800259022a2500a208004cf07e700808a080243d004a2480480826753000b4480529ce2c800380800fd9004e988022080015d044bd480680c4420300000481600baaa4000c08016bd01cd6480240802ed301db2c80364dede800980806f1f00da18817208021b500072c8086080055101cce8809005b76800d09c1c3800a81a52d8003803c4a80018080ecf30053088010,
  0x810b5b001d78802403e0e000462f004c001a671aa00042080038f0705948048080075500c05c801c08018550f378c8054080279d020604802403bde4004e080118300e5f880860c31ca100000481fe38740001682042b00028080397d0011a08152080031300517c801e080007f303e008036166bac0258080063d01e8e481a40800e3b00ebfc806008000e308001f30ae1dd001608e520b0000308080085409d0000508016082494000608012730ef38880780842a4b0000a8801808009c7068fe8805a08de761000024800803a304002208001191f173080180199e0005608001a3016084801808001cd198bb480340800e2100828c800c08001eb009e4c8084288b0400065b5f900008a5a420034008000c50800223061da10302224534028822d834002809530400180800aa940578c80140803ea100130c8016034218001801e978003e12c35c00a208000c7994ef8800a0843ec10000cc8032,
  0x8005d51b2d0c80061b4770009665a84c003e04b6e80012085829700015480640811227000744806e4ba5a0009687422c00940800dfd49604480fc0800059080006710460500540802b3101212c8044024f7404b60837bd70001e881500801ec701fe0880582b1148002024e33800280808a49001cf8806008004092b67b8804808a1101000018800c40b09000c8073e20006408000ad0f91f881f408378cb0001308012083dd3f0004fc802451f2a400160d1da80044081140b0003b080100446d0004208002b3009894800e0850a010000708046080047f011dcc805070825c00220807b350020a08036359154007e0810d890001f8807a50db7400460879e95000078802a080521300165c872601d5c800147538f0001202a88c003c05152c002808000a70202ec801401ed0c0012031b9800220804bcb000bdc802402d2dc00a4086054001e,
  0x1b00400b40800f5900c14c80604d71340006030bb0000a082a5750006548008083c41300020c806608005770245e0847202265c00c226907800280805deb000498801a32c4c4000c0804c0d001f04801202a26800280800a1f006558805c076250005a08064a300085c808208020c30263b8800223087c003a057a800008080103f028d308034035fe800f0429d98004e050afc005c091924001214a53002ee080013d01c97c801e080092b0040188010080006d91f5a880120808c1700027c8078080683f01bd4480443546ac001c230f7c00020807d1b000460805e08001e700d35c807806ba0c001a056cc0011808004c10b8470803c0801c33000ca8800c70aa00001e080025f01a8bc809246c660002e080069d00687c80f0080065504971c8078080075544edc4801a5d0d40005e01d91c0032080035f0423a0801008000c70800373099c010072,
  0x800b6509bd28807e08005dbd77c8c801e0808e1500f220805e01a3ac000c08056230004a4808008002934746ec833608004c12950a0805a080fe7500010c801208032290049a88016084c2c70002f483203eb15400a84a1f1c016e08031730008b08040080015d08001a50337b1000208b21c000608085a900226080340833ec50000d8801235424c00ae0ab078000608001cf017f348002080175d0046b8807e201f8c000406d56c00c0096a24f0000248042084139f0001e0809614e1dc042c08025bd011c04802008c52d5000014801801eb0c00040800ce50273cc800608034bb00bb98801a05bdec00700587940276080c9b5005478800208009552a73ac80220801e3d00c810800e192f7c004c0814ee50012cc805035747c0004099cd7100000c8042080003d08fc1080ba0800f470218dc814a08095170001c880a40811fff000b60801808013d5007190802e080279b03912c801402857c000605da6000ae,
  0x8005510120c083de28986c02a2ba38c0009a056544000205ab6800181b35d8000a09ace7500000c801208001330d4e2080080802351066710801e080017f0109dc80a008024b50d8e6480080b890510000048096033398002e22ff44003c080074f37a3c480122be5a00044174a58008a01c24402f42af21400767d6af000420216b4000e0805a9d00b0f0801208000d309d33c8016080280700138080ba080bd9d0043ec81be81661001c828460001b6084d64b00009480660753c8006c080139300d2b0801645b94c0026080b9ef000508805e0818ead00075c804e08162070010e080480749d00012026304001208030290011b880020801387000b548028262d340048080187d1c62b480424ef060027c03f1080042083f6370004ec814438e194001208001d30e5f088008080047fd7cc38801c25f1d00018080014b02c3408014,
  0x96a3ad0000248014080b7f50006c4807e08043370194d880160800623047d8480020800ae539cc088046080d3930015fc802c0801727001354800c080b7a9001acc801c151b3c0002cda5f000720800241042a6c807c0800665050ea4809c080010108008f50111cd002c0801b4100485c80540800a21075cd480ee0800a57ad700080500800161cf4d60801e325154005a020e90012a08002870d5eac8036019a1000b0080078b03643080060800ab50844fc80120810a00016520c8c0062048050007003795000860804d0f005644813008fbfab00005480ba08003cb0879f08018026640005a080045d18e27485b408010e748df8480760805ffb00025880123fec7c000608013ed001908800851c4480030868eb800540218b00046087eac00fe04fd48000408003771a89e080b00800d4f579d0080480b1530003c08d428003001f7d8004c196b00003608001c101a064802a,
  0x800d1f3036d880080243e800062fbf1c006a0800011184b488006081183d0010a4808608018a7041990809a0a2b04007a080139d08fd688148083a33d00040880741452b0019e0800d85087e0c849e0806ee300741880be0800dab0aaba4802a08519610000a8800c1ceb10000e6c1cac006a2aba00000832ca100028080142f013f2080660ff78c0042081f66d0000f0803e1da154001611be48006808220ed0000688016138f6c00084442b4002a087507d0000c8808223dad40050038d4c001c2d8544002004da440030080124729112480400800239d4357480da08539650000c8805208003cb047de4800c08008db2297c4803801ff5400040a515c00e6078db8000a08033790023f4805461d7fc00320800209185788807008000430800067125779003c08001c90203a08002040d14026208601a50000a881b60800059bd2964813a08000c508cdf8847e,
  0x55a3400060800925049818801e08011a10a11e4808a089448007a080d5f5000f8c8154080128f128784802a0831f7b00004880e602e24c00a8080ef2f000bcc80a214b7f800e8568f680240378a98004468bc700018080065503e90080c00ef680001068736000120800bb9133f2c81220801c8d000c38808e08019cf001f2c81e28e34a800ba08000bf04b2b48004075f0c00623cbba8001e08002e30146a4803421e4fc004802301c001e083b0b7000138808c0804409011450809a0623c4021e08000e902a3a08078b897f0003624dd84005e08001190a8738802a0801e01004344802c080023b01a08c803aa6b0180078073998003808e8555000058808e080009501f46480c20803263044f6882b608023e305ddbc803608016f906765080268421dc00d00802467000fcc803804223c0004080274d06a884802408009eb011bec8090080493d0282cc8006,
  0x80114700af3880120a28dc013e04f48800560b680c00580338dc0132278b680354080029572ccc08008080059506e570802a06656c000a08002a1021a988020126988003008007f708f048808a0466e4001e68dcf8000c080089f00604080543adbb8009601af84012c081230b0016c4806a133440028a0816f93000424801e0812ac1001130802a0903bf100004c801e0818053000e20802e08003b3d3131c803c080015b015ad4800c06b09400840a1648d00000c808c081b953000a24808848921c000608009a3044d48809046ef48011c0800ac104b860805a022cb4015c080007f08000fb026c8d02e20800199022cf0818608018d7001e1c808208019b10f1920801808932cf000030803eb620e40022080a153007c508006080552702dcfc804208012b30010e08020c678e0002e05b164032c087ec590001048052508758000218478400120816025000c208016,
  0x62f6e8003e08029ab00832c804e39ecb0000408000e30998588128a5a92804d80800823021738803c08008ef2455b0800c08001cf0539588014080a2d1004970801808038b70516e080640844ced000048803809393d3000028801e1ca674001e08f16b100005080300801dd701b13080520801c8d08b0ec8002c93ba800600b3803f000008829808021a100dd58808c04b5e000120802dd3001f7c805408008f924727c8172716a9000603c87f0001808001c90d0c80803008000d302976080120e53bc007208001c1014088806808d756f00006880720808f3f0052548084080334700f96481b4019c440116084678d00024880cc0800287acfb108084082a2cf0004b8801c45c75000260492dc005a44417000a80802ee70492e0800a097fd4300002482e80208a4005a08083cb001d5880300333d8001e080090500774c808408010930036fc803208002096a00008076cfbafc0032145a500034,
  0xdb530400249244740002141778000c08009431ae4908090026ab0001808079c90152808028322e300012080004904950c803608317e90000608068090d5f90000108042398af400543959bc00b40b65fc008e0806fcb000d20807225d46c0074b63f3c00769a2828004809ce280030b032f8048229545c00120800b89070b70850a1ca32c00220f48d80024080269b000a5080020717ec0034912e4c001a7d09b00034081228d002c58802a0838cd700072c802c0802e7f0008bc80100800955008244800e5fd8c0005208001eb080031301cd7d003608082f9002cd0804a0216f4002e0803e110009c0808c076a780054080a937001d008016080c0b5003354804e21d278000eb31acc003008007bb445f0c819008060d900102c820a07567800422f9b2c004a08037ab0016f0808e9f9a4400060cb1d80030,
  0x8006df0780a080de01ec7c02ec08015bb01647c8026080092fb2d78080060806d250004dc80060801183003818806481dda0000c0be878002408003711ad5408074118b38001c08001a3200820805c380a28007608031c30042fc8104080016f017b8480de08008330029f881c0858b2800026515b4002202e41000322194e4000a1a73d8005a08005fb0f9d7480fc08024bb002a6c808608008591cb44080184fda5000720ca4ec002408210a10000bc803c0801b3b000d9c8022c7fc38003c104d9000a20804f3f00039c80c2257938023e081409900026481b808001b102281480520800fbb0016c8801e3c6c3c002608002d700dc1080340802089033528802c09119970000108006287b3c007c08000c1069bc480a20802a2f001e788002063eec00063d09a800a008002a1a6be88803204b3f4057408000bf955c14803026a45c000808000a30c088c8004,
  0x1af64007803eebc00920816147001400831e02467c003408043af01197c802c0811f4b000754802208526af0000c080420802ee7007c14801a0821109000118810c1e7f500050034af000047adf18001208035ef02810482fc0c6cf400ea86b58800fc973ba0008408041ef000908800a0800c610011f4808a080169301cc50803008001b708001f303a1d10072080175d000b94802a0800a85042a9880eab2a9ac000608003590043388024080043f003b10800eccb3a401d42591d400de0a00b9100001080220684cc000e023ad000e80801d410a05c0801802997000b60810f7500238c801e607d68003449b780001208bac4006c080198111a2dc80780800a970bc244806002145c002c0bdd5401544264ec016e08004cf05590880f60800251893064802a08016750fc6a8808c098b2450000208024080513500c9e880049fd1d00026080b573005e9c80d2,
  0x800c9500125480389760240168080df730013fc80d80822807000cbc802808003770bbb848018087f813000024807e080033dd827f08036081ca210004148062066820007008001010b77808018031770003c5d796800020806dcd00f104836008002f9005eb4814a2eaf80004008041b700060080e60805f63002a34809a082c5cf0003008024080ca75003ee8802c8831e0000a4683fc002aa95708012608000e3080010705f07d01324a03e8006040a268001e08019b503d02c806208000d308002650a66d9000437e18001920eeb0c0026a8d25000124d303c000c0d34d400ba0805f110191608018080080f002db0815008e3fb10000108388080336b0037808020080acf7001240801e08007cd00b83c80a0080002b09543c80aa0429b00018090e49d000040800a080002f06d6bc805408c874000c3b0c94000837f0840070080031d81c8ac804e0800dc7016f20800803d9f0005e,
  0x8000d308004b102ed0500240801da500d83c801a0929709000028800c08042dd017d2080100804e35004bc0801408016d3007c58800a6193d40108081db09000144800834e16c008208001d30256208152080b2d300058480905aa68401ec1ded5c025240f82001120800053171bac80e60800c9100a270801003351000540eeb48001456bc40001008d6db9000060800c1f37b8006802b58800b801b438002a080122b00b3c4804e079308018c080505302c64080720d0c44001e0800fd308af6080020a5c1c0028120da40020080f78700054480060f5980004c0806df70004f88044080001f3e68a080a8080c7bb000f5080fa0800e951dde04810e02ee0000cc08010e70012788056080aac004e0848e530001a0821c0800259007888832472a9600028049d10008c0bb7c8006a25e24c001a6c4730003c08085090074988010080003d0800167092569004e,
  0x6ec7c004408044f900d8ac8114b7e6a40082080051101db2080ba08006c5004674817a08333c10000d8812c5660a0015e1082ec0016684c180026096552f00001c801c08001df04dd3c8096084995b000078801408006ad002c6080460358a4009608006230043f8801407cd80004e764b3c011a08018b90018108058171300002a0802b2701377c80860d6960003a66f9e40026082a42b0000a080dc08003fb0800683004219013e07bf6c00180800f4f00423c8030b1ca74001e56c8e0004a0ea5540090080020b0d3e4c800c1088e40048139d14001c080cc8b0001a4801e080f21b001b3081580624e0031e7d1f64001c08092d7002bd481bc2b7c04018ec1fd7800ba080036d9febf480fc1d5664000a0814f9500070880c608015050c881480720c016800240808dcb001920803c2bdd18000208039cd01a504802a0804205018370802e,
  0x8008db00c9f4820808021490cc72c80183a4ff4021208095b700edc8838208006f7013b248062080007f0455b0805208017a50010bc80440801db700adfc801cc172d4000c08018df086844800e2323e800c455695000a40800a570351f8807c18dfb00024080015d08006ad00f679002c0800649009530805a08006df47754480700529a40012081f279000108800635b0a400265798e000e207f35c0162080013d08004090123a90110cb7aa800a81e3f5801480804d650048a880e0067448024a09ed5400e0372284007649c818003208a66cd00001c805a0807d750002c080be080090700246c80b467c11c001a0c6c0800160802e0707713c80020341c8003424af500008080b23f004700805acf70e4006402910c0006288dc8004a08000c15bea9c809633e3680042080062300a2d4813813658c00c608028df00afd8805ad0b79c0178,
  0xc06414006e081320b0000d080340803b9b0569b881d408000173ddee08066081d87300081c80cc0800709005634834a097929f000028801c7aae700002080030107fef4801854fbd4006a156a08000202a784002a071e700196082382b0005dc80c0081fab700009c801e08019fd018078801408000f108008dd013dc10012080139304720c80280800277012d2c8020512e24004814bd0c00281152fc00420800d8b0d90088080085121d000038817819207801dc0800cfb001400838e0832d4009804247c000608013ed000f08802e08002811545848006080d8110030c080541665180086441fd4002e08f0329000030803c0802669048a38805a1b1044000608000670447788002252d7c0006080016f080033d05e349007c08000bf02667080b006dbd000843e4c9800ea795514002e080305b006978800c5268c00008080075703e170803a0800527018a8c8024024e1c00ec,
  0x800133174570832431fe7800140800445995c8080300800329080043f005d210072080201100083c8040080b6d70053048020aec96400300996d40034597fcc001408035bd00067c8004033f84008c58bbe4001c080102507995c8062080085d4648d0804608030a900a08c800808000ad027514800608006bb120158800a06e34c006e0801bd9000ae880dc080b92f0040e0806c5beaf803360802afb0063fc801a080059f1b07d880e45319e0016802009004140804dc9000518801cced330000205fc2c00240801e4900605c80061000029720148806c08000ad08e780803a08000e342c1ec8018080011b0219cc80120aa0e80042080008b080013905718d00380811a9500032c801008006cd0029f48002076ee000642098f80038b3fc7800220b05140008094da73000014800a08000df080013d092401010e080235104b1a48044080758b004544807e0ff220013c080276b0f9768812e48514c00a0,
  0x80229f015038808a08077b900995c80481e4b04001008001af0146ac80507b18c4007c08016db006654806208021a100a078809a6c2b140038080058f08006df00292d06a8081a35d0005bc80066330080016061c14000608343430001b0806050fa30001206852c001e8ef050000ca611d8000e0805e3101f73c8060080c9bf0086cc8064080010d080011913cfd500503913b40006221ca800de03e59c005208057890169f88054080006d0805808092036724006c085277500016c808e08004e1a33de8801204098c000601c248002a08013ff0b4b7c80320803c4f004880804e093f340022027a20009241faa40006071a10005e06a01400f0a29abc001e080010d15f9d8800208001e716696c802a0809d15000940838e0325ec00067b403800980807e9100714880700e8938003c0353d0006e0807ea7002b2480d04b4ac40012,
  0x102b4c005a08008230da520804e08007cf01077c80fc0800e0902259c82880808e250092c484206a88ac01c208032150149e8801e08006f10b751c808a464e68005c09a476100001080367b9ebc0036080075700347880422c103400060800a990381288022298f2c0020a9da94000c080121f02447c801e0802a25004130802a082264004c2f441400663ddf580008232fa80030080463d000dd8801802bc88000c0878667000080814e08034c9000e648606080468d008e08810213a70c000e1736980012080622700094c801e54fad800186fbdf80036082db2d0002cc80540800a7b0019cc80120266b0001c080011b052f9880720a1517300000c802608017f50338d880120800c6105fbdc80b81f2c9c0062084a69500005080b808ae40004e06fe94001406db340024080017b11f08c807e039d18009608017e9000ed48010a0dc640002,
  0x179ef80062080b5870001b4806a0dddf000544bb17801f208028750ddff4844a022ad001b0080011b0644108084038988008408002f900da40805002c120009a08082b500072c803e080038f0f16d0802208043c70019a4802c0804ad500089c804808c5a6b00008c802a0803e0f04837080060ed34c0004097a26500000c8014019e2c000a08018430065a0807408a03800280800edb0140e8800234cf9c000ad0f4d0004a080871d0043ac805403b02c036c41b1840168080f72d00045480ee15cf90008c0e8c1803308812180010080004f060f78802c08103490000e08006080083f137ad48006050398007c7c66b0001408421cd000128801c080007f042210804454909800c60805aef0003dc800492aeac000c3d221c0042080187d0316c8801208003c706c5f4800c08002ef00b34c80440800199080033d0166dd000a01a46000500803335001e808016,
  0xabba8c020408009230b977c801008016f701703480bc080048102cb84804008004c702154c803c04935c0066080166f0031e080440323f80016080514900b5ec800866242c00309034f400360cd270006a0801f990012848014080052f09e76480cc79ad940024080109107d6a4800408005f3a253ac8078353b14001e08002d73b0a00802408374800f84a3578073e08091510061dc800a08000e30159488024080112d0099f0804aacaa64004817315c002208001eb00d2d880c025ab98001808057ef001a88808608004fd1965c480180ada74008e08007510121808036080189d050d2480420800eed013950806218e0a400060493c000040800a3d01405880240bcc10000208000b3080011b01ba9500824e7fc80068203368002802e218001203c8f40030b10abc002a0800d0f5084708038ad960000400806a69001f8080060817d190001148006,
  0x8010bb0019b08038035cc0007e02f47c005808286670000e4809c1d65d4001408016bd0052fc81e408777400500800059033ba4806005525c0006081c451001b8080a808005115b71708034080004f033e28802c0801bf70013f0801c0307380096d22b14001e04f53000b4210d38008a527754001218e6d002be08018d12552c4808c1974a400fc08010390aa0bc847e08f9b95000018801e0aaea400120800b6f1f38a88008085eecd000158800c080393d003ca0800c0800751776e7880843cd100000608003b317672c812a08031c3036ae0802401df28004a080262908c444800a08001c10275708038080134938f3c0801208012470359d48028021bac0030080098f27ca2c800e0800d3f022b108022080c3d1004b5480f20800bdd380888804625d154003608003df0065d0802408489cd00016880ae0806ae100420c815008949f700003c802069ca64028008190970002dc8254,
  0x1d284002408012af0175dc80105f63c400440826d110000a4800a0802f4b001548800e34d42c0016080026908004b100cf61001e080438d004d4c80740806781001fcc80a2225988007008000e508001b10129490012080064d05f79c801e9e599800265137cc002808001f30966cc800e0b4940001e3c2f9c00040813d1d000684803e0800295011f808226080684b0005dc820a0801fa5001620848008010a3008460824008013df002ee0800827a3f0000a1a27c4000e04b560001204135c003003a99c00281a0214005008012df014b9c80240800f59007bec801207e980000c080509f024a28800a08291c70002ac80080802ec30063bc802e08007ed045a08800e0806a3d000704800a08221b10004f880140800fef192f50800cc98008018c75d5a001b61478d4000a021f60002008002e30091a0800a08019db0794dc819a01cc28002a21847c00640800593008f048006,
  0x80391d001368801e080153701b4bc803e0800c070109f08030080316d034cf08028080006108000f106588100740801813002798801e080ff9d0004dc800a0809cf10015d88062080044f0c6adc80103b091c000c024504000c056a9c0134080006d08ebd480ac26df0c0002ca4ff0003a08006170286448008082cd8b000514807208d320d000038803c08004c10462b08088080026b3f5e8083380800371007a5085fe06ca4400c208090df000590800a0818e9b00174c800c049b6c0056131168001201fe2c00280ad85c000c0801c091762a4803e08349cf00035080301a65d00078ac31e00040194160003052ed800020080018d026e4080420225c4000a08000971c6c6880180800737047e08805408017bf00939080aa222b0c000c24967c0016080022d76822880380802fb3000628803408005570b0d6083ea0800a8101c3bc81aa080363500211882ac8eb96001e808017ff164db08012,
  0x5dee0004208005774299d4802808003f110fbfc804424b08400c408957790000e480a2042f18002601e6c400dc44319c0036080042717b36880c6843a8c0014067c3c001e08002f95e9e08800c080ae8f0007c082c4080994900c7d8812677fc3c024c57fc1c0174084a39500031480420800eef00138880540d6640000a4722e4001e0800b11002b50801e08008f5028e6c801208040b7000c90804e080003d43c59c80360af728001a080f7eb001694801c0815b57001224800e0c6400004c080127d250ed8805c080a0ab00203080161a541c004208002650d4a0080181a03d00026080050302d6a4801602b848003c0800fd9016b60800603051c00a20c21f00030082245d000090803c08003f5579ca8804a0802ce9001424803a080006108004e1078871026c6b5eb8029208003290214748018027e94004e08000a702c80881e802184800de0801efd0949e4803a,
  0x8142b5001434802c080127d00facc80340801e490009fc803008000e908002870b0f4d001a08008690201a08054080139f28fda88006047a44001602aa8000200807f63000440801c20c538001e06f9b4006208006fb002fd88006080008908000c1a76385002808069c10007ec809e079df000de0800b6533242c810c0802c5700efdc81a05bb934006608020c515cc50801e1f29bc00460800fa306b8c880260805a95007d24800409ff3c003c0805d5b01ef54808a7c34b80174019b00043e04386c001a080103903b0f0801c0800407065688806e08005d1b23c54801601cd1000321834ac0042080d2e9008228800a080121d0039e4802c08083d70123948028c6b274000e06ef3000420808461000ee4806a0800779019a288050080082101ec08805ea98bc40062469dc8012a0800ce500837c805a08000c105f73080de08306cb00005480384f23dc00ea094364500001082a40803c010005e88014,
  0x800209012bd88046080051b00db24802a0e4918001a090f5fb000044801008004cf010b8480301423bc000208bd46900002080120801a030d367c801c08004eb0058d4807208001f300efa0805665e99c002a080065b003c20804608003590800713006cb50026037d480016081ef2500009c801208040b10351d8801e01e8ac00aa082bb8b0001b8804808000f114874883720dcae4051c9a3a5c00460a14300006537bac00364347a8002a080037700759c800810000670f859480660800d13685bb88018094d38004c2ad080002c01c6b8000a01b8ac000608032cf0021a88054080069d0038a08020326ae0001c045be8006608008bf01bc9c8002385f88005219ebac003054b0ac003008005171f557c80680817c570001e48046025998007808000fb08bb48803c08f31000ce0800aa900823c810c080a105007c5c82160803d1f000510824e3d549c02e0,
  0x1ee50006608105cd0034e4802808000650d7e7480142f39240106082fb190009c080300252600008080458f0004f0806a0801115000e1c809e08a37e3000040803004006000660800e272a866c806003e98400400514d4004e03a72800683250b80042138f1c000a0806539010590802c0846bfd000038800407c770001a028eac007c08037a904166480b619dc7803820801afb00c66c80fe0805c8700036881860b97c400163d0da000f0085fa790000c0805a080bc23002acc80e6080060700644080c40805fc50036d8801403a7f0008e080148d000c3c802408002ef08003a900b305009208005990116188010080be2700016880362d64d4002c3688cc000c242a34002230b898004ac0fb44000abac7200084080003508001b70abd390008084853300006880e8ac5a0800680aba681000008806c02b3d001143ed7b804841c87e00254,
  0x8001a508001df0368d100a40802ee700062880580800277085d58817c033ee0008201d304000c0a15f2900000c8096153fa80038080013d6707c88004080026508002bd02f5e100140804e17020ac880400804ac3001cf880ae0803f7d00d7ac80800803f0b029324800408007e11e7a4c806204b670001610bc0c002c0800a670869cc807c03c63c042208007db0126108018080023303c1a0805408082f90006c880f0080152b0c6d88800c05cf8000180800b51659630802e080abb90001a480447bcd3c00480801237027c0481440817b670001e4806a08000b5022380802c4451080064107fa0007e02ccf4004401a8e40028035874002c0d61a4000608026ad0048e8804001b6a8007e08003593df8fc8038080398b00074c809008006a31221d480340800f0b0040ec805a080016706bd0080260811aaf00200c80ac080095906084c8032080036d007fa88058080008908003470d075902e808041f30385c88426081d80f0010d4800e,
  0xbcf3fb000004801c0801583017a848032080153d002af880340802ed305874080240800c5b0015a88006080161b02fafc801811e4c4003c08005d5004824800601b528004e0a094e300000c80080d3e14009008218390002a480d83bcd4c0102080018d00e66880fa0265ec001e08011ef060348c00c080034701df1080182c964000060800161037e9c805c24bb6c007e67a500002e1b072c001201fc8000c60800283007c7480ea081212b000120839808e63002340598b80004066d80003008001336c76e0800214b7ec000c199f0c00827b240000180801bd1006e10801a0a83ac00221bd72800963d87ec0066080009d36b0a0800e08009fd1777ac80045c804400b468790c004808003df220704817007d3b4000608104e70000f8801008062fb001e7880480801bef000cd880089ea1d800ea08011a501324480420e59c004d8,
  0xa1afd800060800c770118bc8020081afed00008c800c2a68ec004c991df4001808000a31203248026080087100d39080d608033a10021cc80421a52c00002080af4f000184800c0800d2185f604801e08002bd39d9a880040809d5b00c360805408046c90301f88002b3a94c023808c279b00002487b8081581d000e5480180800737025a148016080011b04a92880240e97f0000808006f70bb9a080460dd01c003608039b3002598804e0800be9001e3c803e081c7cf0000b0801007aaf0000e033814002a0802e790008808024b2e698001808165890009f8803008023f30191388016bae124000608004550b04f0804e058b840042083df00044089f2a7000068800c08005db0eef90811841c28000240ba97800209cf9e8000608001a5776e3c819601a1c0006e0811b810002fc806a08000430f2fd0808a096909900000c834406fc94019e080020b02970880de0805bfd002e0482dc,
  0x80059911fafc80180800043080008b66395500120800ae7238200803c0c2178000e0802a2f0044a48042080051555b60880520802ec100a05c801a080064d377650805e0c513c00b403afbc00060800af300162080b60800647013f248012089c7e10000b080dc3d3e180050081f5d900143884a8082a64f00034880020406840016080201d0437588008028d18001e172504004295f9f800c051bbe8003a0800871414b0480ec0804919000b24804008c90400a210000059476b88012089a6f100002480180852a1d000054807408150b900121c80a007b4140068080e275000e84805208011831a1408806e0800ed149b644801c51ccfc00745cb31c003c02259400ac08003591d93f480da1a3758008e082924f000a8c82d22cbfb804900800463022038800e11b7a40012b94f58002a0801cc900155c8094926fdc002a080010d34bfd8801808001157bf2588038080582d030cb88058,
  0xda3a4003a1133a0000690909c009c0800b5707d85c803e08fd4810000208024a83398000432823000500307900024080377500bcc8805e17426400240332f4001e0b1ac80054067a40005020b060008e2a096c004447b4ec023a08f258031208051b9009274805e080028d069138807a0a9d74000a080a12900036080180800ec30122708036080121f00aefc80420801159014880807a080358d000adc818408037df0086f480660824c4f000ca88090082b9ab000318801408006bb002650801e5ca3040042080842300e47080220801c5500309c8044040bac002a080741b007af08100080003d050370800ea13df4009603b7c8002808089cf000af8808a04e8940336c6b6e801f4062990001802e42000721a7af4006c503ad4027a6d5f900006469fec002a0803feb0095d0801a08241a900007c8064,
  0x80035b0b84a880340801d3900366081862f49b403b00801f7500568c800a080214103c420803605a4a4005c081dd5b000884802208000251b8478800608003e51ec8dc8002321a88004e08016eb006694826e080c29f006e10801a0809037006244803408fb6fb00003c80360811abf000138801408044d70010c0804e05bfac001033b214000e0802e57060a8881207bfa48007c08002f90051f0801e77fba4009008676390001bc8042080010d080012502505100180800aed0290a080742b3168010ec6c7cc00182c6f74047a0838e6d0001a8800a9290c40012080e243002c40801e080061100ef7c803c08040eb0059f48024024f24001eab3be800862562a4001c08001b7028e9c800208218e3000440801e0827b6f000d6c805208004ff02082080180800241037fb0805c706a48000c01c120001c0282a8006c302850001e0805bb1000e948018354324008a0800067112fb0815e,
  0x852c8c00d6087946b000030820c5fded8002808000b52e0c38800202938400a689ed880026984b1400180827fbb0004ac80d20805f990005d8800605377c006a082819b0002288012166c440042080276b002c70802a08002bd0caf448050080630d00026c815c479b2401c6080a9370008588042b0925c005409f1d400380801b311035dc80880800b15a95b94807e082411f0004b0802c32bd98005808066730009188014023da0010cc91ff8008008001c90091e880280800905710358809c08000c1173c4081620305c401a602017000d6020844003c05f4cc0056080010f0470e0804e0800eb909f76c802e08003c7005748802608007db1818c480422da7d80004230e5000065ccba4000e5610e800160800185035d0c805a0388c80038476558003408032d10254d0800808001075c35a0801c080001f078e28803c0800e59024c908014,
  0x875b17000058828e33230c007e395b000046088b933000024801e080001d6430388018096cd8000804bc58008408002e7035a50801221424c003a08108eb001758801a47333c0028b35b24001e1d02c8003008001674b4ed8800c01d22000ae0805f77014184800608076b7000228806c6e05200002080076d00c304810008d8c40030080010719e564803c08001bb011a84800c08c57e900003c808408993d300006c80780801f0d009cb4808c0ebd9c001c081c58b000d5c806e0800d690120e8812c080c10100037080820800a6700972c80c80255440018098564019e032650038e08000c7086ebc803608001f3a6f278805686c9bc00720800065c21b48800c080044f05aac080280800a850939f080060804c79015c848036231fa800380a6478001677e0140014080eec9004c6c8012049070007803aca000282d1d1000b40895b390000788176,
  0x89e16b0000c881c00802add000df8800602397c00740708dc0082519c3000260246a4000c0e4584000c363b6c006a0a9140005606b7340114080303702182c8004933bdc004251fea0007808027b3000c30801e08039fb04ee1c80302205cc0032039bb00006080009d080064d01975d003a0802a6501155082ae03628c009008154510000bc848608141a3001838800a080a83700297c802a0800133080028301e481006e0803379021ca480a6080810d00157880060802531001bfc801808011452653ec807e0bcd60000e081fdb300016c8010a20d5c00384fcacc00b8d0713c00060804e6700052880301927f8000c0800d4f009d808014022bc8004608048a100632480320800fad0139e880540800511056bc0804c08004258c20f88008080222b000ea8800c080079d00aa00810201d24c000a053b68000c441e70003c08007cd0621d881ac08013f902b0008474,
  0x8066c500e41882ae08738e900004c81a817367c00328ace7800468d861c007e0800943002f1080321f91b40064080230b000f6c803c083fe290001d4802662ccc0003c020f38000626acec002a7cd69800644aaba000081f5eb00018080944f004ea0809406925800bc0808b57001fc08042035e24009c01f004001c080042d2376e48006080006b2c1e40803c080033d033dc880c698c10c0032293558009417a930063e0801511000f2c80fc03122c005407e3dc002e0830bff000078800c087374b00006080a24c77cc0036065070001e0804d2903bafc801a63c10000121221c4013e3f106000340800373594e8880a208002a50a4f1c801203d35000080800065157e808004180b8800260c08bb7000004800608005810250a08010080065500a2008024135768006202864c00b408725c0642,
  0x5430c01fe0800599024e7080200800aa90059b08028080f72d0018608032d3023400340804681008f4c8012080019111f670805a0814b4900210c802c080135d2a76048076089caff00004880927c36cc002e08002a102b218800e08043cf01979c80661cdbd00018080787900c2e0801048a800002a32a6fc000c080024b00f02480420710700170023dd005040a98be5000008801e083878300016c805802a6fc00180802e0100116480181b2c4c000218e22800ae08047a502f0fc80100802cb70019148044c2d574002a3d388000301d8d20000a0816e410020c4802a08004a3292548802a0ef15400120800d210a79408008042d3000162ef914001e2e2e5800e408005bf012300818601eccc0002080b5e70010908040058a10003808000df0a7300800cae7c58002a1a5754006420ebfc0012262bd80278020e2800b8,
  0x773c5c002e068d7800120804e37036c0c801240ec00002c01f8280022c150540002080041b005aa0800a080085d118d3480020b57a8003008005273dad8880dc080009503741080440801d1b0172a88186193ae4065a08012d100639880760b9a24003c0809e2300039c80260827bb3000398801606054c00a208018e50042d8801a0801aab0ab98c800a4f3f8000300826eaf000060800c04e7c800c00801a890034c8809e0aa26c002a370f8800ac0800493007b60801e082736b00033c809e08001e70109d8802446436000d66b7e6400300801b3b002634803c0ce004001404045c000a08006a100b220802630b0e4002e0812f4f0000d880860804fbb03ba1c80ea186d5803e8080f1fd00082880440800af3396d40803c0801e950c9ba881920809a7f0029b4801034fc2c003c093be5d00000c801a05e9880088080458f0007f8800e0fb4340040,
  0x80975d00402880ee16be1c000833d834005a08005e7007df8809c083ead10000b080780800a970c83e080220801da500141c855a18075800189bb828001208f1799000014801c03dd94002a080faed0006188002056bfc00340842841000054801e02e7a00018080010f0b0d308056b45ddc004c080123102001c8008087ce67000134808408020e707ad64800403eff40050a25a040024080018d00bdc48022061b6000263d2e0c002a0d240000104709a00026230a2c005408002e303920c816804bf04010c080250100b694800e08122d10004b88082063294001e4cda7800068e56fc0086080157f0edcd0806402176802ca0fce94030608001197059a88020081c91f000d58800609d305700001480a804b6dc005a2bad880024080438b00d9f081540808ab50095b88074080071f002300801e08040870189ac8016084a1d30000d881fa,
  0x801ca302a37c802a080033b06761080528feb6c01b8021cf4013e67a0c0002854f8d0001808005e71461c0803c09103800067e70d4001802658c001a0f354800820800509009f24801e08001c900b388826c8be34003f6080005308000950d000501020801021002630803401a2080012080063d00402c807a080817f004e50804c3d48980014081cf37000190801e080762d0026d480040800d210076ec809226aa48000408001af00a020c01811a9f0001823d6c0007808007eb803af080a8080089b07cb00807a1e1cc4015a0316380132080358d0112bc804405758c00422f6a5800163986f402464fad90000608003b300f4a4805c08010c13c035c8046080048b05e560806604c56c01c2977e50006c08013270018d88032206aac00300800c770339bc8024097f0c0018080141b2351248066080010d06b5d08030081000f0001f08054,
  0xd9c2380060080043f007c78802808006d91b1128800c05a7800062081503d0028fc8010080481901113c80120800ed523434880ce28057400ba0afde5d00000881f20e6b0c03ea080014b021650813c080017b01ee88803008000ad080042d0776e90036082d17f000114800835b75400220807bb3007908801273515c004404e3a400160800199cfbc4080442a6818005806559800480800dfd02e068804401c1500048532be000bea9e5ac004a04c1900004037b4800182f9f280030235c08002610f22c00c00853f0f00017c801e08014b1009fb080180806971001d8082381413f00048367c80011c1ff0d800c40846d2300024081d008070bb0036208136080f4030043ec81dc080657100ced4805408004810646648052035610002c5852a800b8081014b000108805459604000443e77b8000c0805c890003e08064080008902caa8801a,
  0x8054b3003a148006c0055801400800713020198802208008a5002d2480680801fd300073c81926d2310002203b67c00060800061565e0080080800685c22b50801008045e3000810810205a53400c6080008302c4c0813a1973a4000464551c007a12a9d00184080619d028188801a0800cb3030c2c800a0816cdf000d8081680808f1d005f1082a80800c5b0c676080c625a16401140412fc005a702ff800c0080106905561880341c8cf0000208003a907375c802203a5a8001408759d9000020801808007db01ccd0808a080206503820c8016080099b02019080120d0b24005c08036e900070c80dc0807dd50028bc807e080055700b460800c09d0f800c608009e3003594828e081815100042084a4080041b00fca8808c2d98800034bfb93800aa1c5cf400062bdb480016080003d042aa480140800329016db4802808d414004e0800335028ab8805c0801f85010cc0800c,
  0x84931f00012480220800a8523b7a080500802195046fc08012282db4000cc88364000c08021af038d0480040f1f5c00143a146400160801dd700af5080142e605800cc5178d0019008008bf095d908234080143b01a5c88024033000000e08004c705eebc8010080cf65000ef4800e2c2048006408002f502f160800e0806d4005a0274d0032808071fb0111c0804406dc5800180805921009898803008003e5caf0a8805807d7d8003e08002ab08003df016f1d010c080c6b3001944800ed01638000ab1348c00420801da71180b081045b4e180160020058024c0803f3b003c308138098b20000eb7943c00280800e590105e480c20816700024081414100021880780814363001fa880427f59f40018080235304075c802e047298009808c8dd700006880d2d10bf4000610ea88005e01a84400ded3da30000e080002b08000b5097b8d0010,
  0x438d2000020309a4000c080f9e9000344807808eb6d500003480460805d0b018618800808370130004788024080047f01bb3080180800ab5008c80800a0808b07001cec800ca73c0400cc14de64000208000bf01772880542c73d0002e08000dfbf50a483f0080c0370090cc80a40cd124000c0800da3009bec8024080d9f1000104800a0811fff0001688354080083f4ece70816808009e3674520815e028a5400160801fe707a53880260e1404000608539f90001a0801617802c002a080e7490007e080200801c8d0fa2e080400d40a0001a0804b250017548006024d600054380fd8002408426bb0004108070d43130006604410c005015487c00722279c000d208003fd1ee7148226080074b091d10826c055a180016080043f00b2d4800e08008e134e19080062464f40022080033d00c420802406d308004e0809a8b00039c83440933c6100002c817208005953b3a908176,
  0x2042400e60807b4f0015f88246080189d0c899c82329ecf8800c008001250199988038083f1eb0004d8803633514c0096096380006a0800025080018533da4d01340523ac014e080006d08003550316f9006008d653b00004880ba08001eb080044f00915d001a8050c0007008000950382e0800201b52c0082080c307002778800e083bcc001008016750032c480080800be1006db480ba6ec8e8002a0800b3f714d648148080547100050482e80805d950052a480bc18fa24003615e300001208003731bdd3c806c08001c989bbec80040802fa500363c80920800d4f002be88004087fa3b00003080c80819d59000d408078024b90005eb3940c01bc305c04017a12b268000e0382e400300804b0b002284805808000a70267b4807a0860780024024640000408005bf033c18809e0849eef00008c80300baa6400600228c4007ca90734017612b408022608001330a61c480c6,
  0x42a44030c080ae710091bc80201c180c00b808008a5527604807e1431c000e60807271009a3c806c08017d5002194801217e50800360804a410005ec80424fe0e80012087239d00019c801602bea80002080a89700089c801c0817f4b0000b480200800449008f6c8066242410008a081c201000a248024023cd40046076c680174026ca00020082a1970001a081061da51c02ea08002c502af80801c08078830029e8803e0805701000cbc8018cef56c002e08005d10201c0800c080026b050d788044080085f015d6080ae08064a3000664801c0e241c009c9434040068040cac02281ba44400a823d92c0198086f20300017c80040996cc001e080017b080033700ce710024a31088006c345bd000188608200012080019900f744803c1fe03c0084080188f003504800808005c900add4801808038e1003c34802888aba40012080004f080025f16cde90042,
  0x462f940022191eb00186080499700240c801a0800ae70068b081089d66a0010e04450400dc02fd840018088dfb50000248084080006b03681c802008017b905667480241b23d4004666de0000680801499301cd0801c74a3d8008a08002e70315e4801a08008f500665080463f711c00e4080a0fd005e5c8096cdf2f003b608246a1000134802e0816e2b00157880020a11f9300001480180800e17001e5c806a0556e0000208275090008cc84360800b1b0d04d080cc080649f0005b8807e13caf40026bfc350001ed5c0ec000a1620c0002008000c70ec6808106080013908571c802677198800161db8b4001408003ad004a2c801c279bc400620800a99002d5880060dec8c00a6080037101d880801407875800780800cc702bf48800c4fbd1000c6080132703721c823e08000c53b65f8822234227c002a08000df069930807e0800d810206c48018,
  0x632a003200233e001544ab6f803ec08206ff000920800c49ad88001c080067f020a9080480808bf7001d408060863d0000028353dc001e08006170028408088080013d032c10800604e3fc001a08079f7000f50801808395cf000040807608284630006848048169fd4014a0801db3001230801408002f900a7688010027b28000808001330102c880187729480084788920011808006cd07e0f081400800fa73803f0807e0800107025904800a1fad60008c081410d0001b8800a10000bf13365c80b472269401bc080033504acac81f810053c000e081b6010002d8803a0801297000ce4805c08016f7043bc4800a08250db0002b880ce0800d2100367c801801d56c004808000f107db4c8010607d7c00b608bbe7f000020802e08051f7007bcc806e08078250004a883669a745c001808001af008e0480162fd0c00038562d90003a08002d70d293c80b41df97c0020,
  0x83eea40016080657d002940802a0813b6d00027c80068984a00036080011b06c8dc801e1987080044a59fb000c0b0963000d208292c30001b4878608007db002d80802208116f3001b0c80240a1364000606a1e80042a1c19c0032026c000016098124002614a84800280848d810001688084080164f0149d08024044a7800140811c000340800c3104c7e880120804253048444804208001a50146d080961f04340014080035b08005270098b500040800d8b03dc14805a08001b7186ae0805a08026dd064524805613a8c000281b6c30001a08032ad0150a48004201cfc00080800199a3045c8046083d5410000a880ba08053470232a4802a080006b58a9d08078080555b001c2080d249587c00200805f77000854801672edf0005404f1880068080025700bd6880460803437000f0c80560acba000524badac000cb6e1dc001e176d480024,
  0x988570000a0802fdb00ce34800c08019c711958c800e094bc8002a08000fb08001b71812bd002a23d040000c056e180024145460005208003b9080049d00bd8503a808000e503ab0c80e0081207700019c806c080f8f9000154813608011e71271b8802a080582b00429c80480810e8b000504803c0801c45013b24800808028ed00112c800c01a50c00121a7740003cac2c580016080b40b00aee480e403b27401a008017e9006e248006228458003608115a9000184801806f59c003c84823c000c649274003a01dc880098a98f28005808c688004e9a851c04b86350a4004c080114713ad3c807208006532a5a008086224dc400b412ccc4006c080031d4630ac812ca03cdc0058080e2790002c480680800eb102953c80700ac527100000c8008080015b0c813480463031e00020702e6000dc080023b008628802c08007eb0ed9d080a0080103f0281108032,
  0x1f3b00014a8fa48001c0816d59000330803808001a50273408100027240009e0ba25cf0000048040093088b00002481a60800bcb19da8880820802849000eac805a02fb8001280801f9d0016d080d00804c790010b0807a08007b5001e8c801c080014b011334804aab0230005801bc60006c0800e4b00592881d60813d05000164801e50a9a000661e18c40174080023918f4dc824c08274870005b4809a08001a32b272080061875cc0036397b180026028dcc00a277e4d8003a08007c902183480f608003d10127f8801e03a6a4000e080002f11aa6080160800a311fee348018080215f02c00480664d5878002c08003d74dad6080820800e5d05787c84a0080052f218fb480e8080003508007c3058c8d00300800191009c6c8050081095b0013648018083e7c003c3c83bc006a0801fa510935080f0080972b003ab0802c08012290428c8819805ff7800ac0800493056430804e088f2c0002,
  0x2ae600138080025f4fe07080be0aff1404c40344a4022008003d700471c809c58643400120bb3b00054038c28001a0b7f6400ca08002095d3720802002d6200006059c8c004007b72c003c08e77c0062080079d004718800c087146500008080780818be30001d0800a08008f50e49cc80440800425009ac480d0080161903837c804808007ed04af4c8030080074b0129b4800e434b280046096567d00000c806608c80db000030804a01c6ac000408204bf00156c80020812a51000ad080b2080082703494480600800745015b7c801a0801fb5000cb8801e0799ac00900800557003cf4806a02833800b008000671b3938835a0803d1b00551c8088080008308000b515789d00180a8c54001a08009d900c5c0807c0800ce30e2458805408004691396e0803c1db8d80114030f0002ae825544005408003f1026b048060098e9400462c31900092083ad7500015480be,
  0x800b65002c08808e3cfc2400320801475115408804608001af011dcc80a8058fbc002a080085909778880929de43c00520808e69005490801e2285c400060263e800240b7e400030080e8a9000720804808214cf00015080305ca6f0007e5eb27c005a627240000c05d5e80014080031d0b798080282cd5d00014343528003408004fd00efa08002080b45b000374809405cb8c000cbe05fc035a08020b101d7d88092080428500229480ae0f5a98053e08a391300002480063c6360007208000df073cd480082f0494005208001a50628388032086e4d100002c804c137bbc002c46abfc007208252af000d90801e02764400361b7eb800280801e2f0b62f88038127fa8000608bd5d100007c801c379e3c0026c97e5800460802513014d0c802a0fe6b8001223f67c005c0c5df8d000004800c50699c0072,
  0xed56400de080067f0b496083fe4eaacc00ba072230008225ec9c0038080dc99003e14803603ae70000c01e398004e2a832c00663fa250000a08124bd000b04803c080012507461c806828223c002e0801d090c63188008080521b034208805ebb7dcc00f20800aed00869880e2c695940008080438b0048f480280801b31004374803c0800ac10014c4804270045800300803307011358806e08238e100070c806a08022f70093188200088fc51000028801e0f1b94002a0411280006080aac90002d480220804a0f032c28803890ecd8005a0e9d4c005e0803a1f0008b8802408015bb006a50806008005f307c41080900800301080074f007a710048080fc970003c0815201f7a4030608ff36500001083960806fbb001edc801c08009a902e08c801e080bbdb000d5080660801f85019014802c29d62c002403578c002a08003b3007430804c08003a10091f880140814300054,
  0xe49fc0024098db1300000c802401e564001808073bd0033848018080015b080017501d5d5005008007c30614fc804208001b1ae9928813e08003ad1464a486b401da440024080004903c14c800a08088510030d8804ac96194000a080550d004680804a080014b3a363c8042081f7d50009e8805e1a36f400d2080914f00b7a8800c080026908004ff00ab3100a40804a39006bd8800a0802c1700af44801e2905980024dbca500014084c8ad000338801c080289f0689d0800608002870075b480021fc8e0002208007130196d4807e0801f1b158e20817aa90c5c001a0800a63002a98874a081fef70002bc803006334c001608024170009d8801e080142f0a75bc802003ab2c000c9d3864004009d647300000c800e08016930009f8803a0801999026a84800c08019450456fc80660725d0004a0303140016af8570000e081f9430000c480902682c4005e08011d1009e28801e0fd65c00260cf8f0003a,
  0x80024100a19480360801b910342788024080043f005bb080620804bcb002a5c8010080020b1f824c80740c7c2bd000004808870461c013a3b69e0013077bf800018087a45f0000908030422d9000f810000a30bd700816e080083f0075dc80be08002e702383880300802635000af880fc0800e2f0404d08026071bb400600c24379000004816208000df08001df047f81008281794400260803ba5048530801c224aa8000c4237e00030080071f054480800c08015cd044a48808c0803275082550812013f2b000780800be90021a0800a423fcc004203058800560cfa9402ee080815900050083c09ea980005e08003b9287d84800e0560c800040801cb5006ba08030080112700f3c08008080c24d001ff08070080010d06135080ae0823e5700027c802401cd04002004095400420806a8d00bfd8802a0800ae5a186dc805859709c002404c9bc00361a1510003208006792be2448028,
  0x800fa128da4080240809cbf00e2b8804620952c000e3676f0001c0e87e800060800b3f1422b48002c379b80012034654000a08010f30033f080060800f0d22a52c80801cdc2c01fe04d0c805b00800869006d6881461e85e40004083f0e500005480063c0dc8009208066410011bc8004305f94003608026ad06c090800e08005cf116bfc801208014710013108018067940000a080166d009f3c800e0f4730007209323c005208001376a0ae8801e08000df041db480247658f4003008b9bc000c083802f0005dc8008080062b0111748016080020b020df0802c180000d1644688054064b5000841865c8000ab712cc001e12c348044008037d505d41882f40804de101ce7080880800223979500809e08005cb0743b48036048e48004e080ce6500125c80400b90ac00502f639c004c0b13b4000c0800dbd0083948050080078b00fe8c8034,
  0x81539b0000d8804e06057c00547e045c003803a44400540302ec005e081869500099080180800d1f599b2080c80fecf000be080274d02b01480260800e2f14dfe8800a080303b00452480082ef69c002208006bb055fe0807a0ee51401da27c77802dc080001f08000830889010036025f64005e08579f5000288804a0fa57404020800e090074c0802e082d08f000084801815672c0042817c500018100004307f200800202455400460801a6912d770801408005cb253d4880225f98d400740800a7f03ebac800a093648000c0800617d4d1508012080076131fb3c80eaa6456800a4141c50009608030e5006814805e080dc490025388030022b7800a208002a50183fc804808002cf02d57c812257851003fa0801c5503f1bc800830f91c00b802292c0012080485b002a48803c0803f0d00624081ce080048b12bba48008081c63100136480100805df100042c801a,
  0xba704c00221bbf580066080006d642774802608000c507ba008034080164f0074b8800c08005f300b28083aa080050b0031c4800c4798e4000c083d6d900027480e408436730001dc805208cc653000030817c0809463000f8881f80578a8001e22f92400040800ac17ce5f4806c080008908190c8026cd88c000222a906c00a246a958000e08023d501c5148028ace0e400420859380014080188f0ad42080600e52e0000a08598810000b4802a1f5c7800061309bc007eccfb70001e085b9d3000054805a5e6f8000080eaa300304048888023005df2803c4080013751a98080200800209080025700cbc100a00801b23010e00802a0807ce5000d8c810a0a17dbf0000088022080b92f00327c809e01c9a800282361a8002a08021b500d3d4802608000979ccfe880760a6c1400147c5604000603b61800a6080378d000ce480261ab5700004,
  0x8005ad00438c829a08000d33e5b48800ca3d5b0018808082bd00076080ee08036590283ec801208008291793a08020ad4a60003008000c101dd8080120800185199064802a051fb80052aef2c400060208f8000e0f621400340a0bb4002401c50c0020c64a5c009c0801a691937ec819001a33401d60b1dd800520815b29000b04806e0635380018087373300014880240803b210068b0804608017270a4d6c8102080051103bf408380974440000a864864001a51038800be0804ee9005c94801e0b9640001408072f5000898800a080093520cd6c805c082ac7d000af4800a0805ad3001f9880260841b5500006480460806b2701da60801e3a2b04005a0800959001b30803e0801fb5006ae4800c,
]

theorem S0 : RSFrame.seg 52065312000000 52065312997570 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410414414104414414514504504504510510510510514514104100104504510514514104514114510100114514510010114514504514104144550455414155154504505114505514555451514514554515514415455514545515014555554555514555555555515545155555555155555554555555555555555555555555555555555555555555555555555555515554555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555515555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065311991808 0x0 D0 7537 = true := by decide +kernel

theorem F : RSFrame.finOK 52065312000000 52065313000000 52065312997570 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410414414104414414514504504504510510510510514514104100104504510514514104514114510100114514510010114514504514104144550455414155154504505114505514555451514514554515514415455514545515014555554555514555555555515545155555555155555554555555555555555555555555555555555555555555555555555555515554555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555515555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065312 * 1000000 ≤ n → n < 52065313 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065312000000 52065311991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065312 <= b) (hhi : b < 52065313) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065312 52065313 RSData.cov b hb hlo hhi
