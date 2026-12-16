-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065180
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:36:39.816748+00:00
-- url     : https://prove2.me/submissions/a75fbc09-a6a5-42b0-8dac-0abd19d158b8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065180. Every even n in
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
  0x6d9c80074d9c15000040810ba90004c88042186dd4002a0dc0b0004408019810013d8802208008150044f48018860b740092080076d003050801c16b798000c041ee0009c080f859000ca8801e0800425262d3480500800463175f0c801608016450685e0804208001b10088d480140234dc0018080175d0072ac80d008c94c00660800f4d0d0f088044b49290001c08000e35436a8805014f2780052080a11100c42c84a00800f31001c4c8148080009d08002f502492500020800167066e8081c8080279b057c108234080044f01b3b88010080004309b028801e080468b00819c800202ec28006408068e1000c60803e587464005e08020ff002a18802a08000c11afacc80085f950c002a04c270000408002bd00823880085d1e880006080e9c002802cb5c0086129bb00016080135d023394801e08118510001388062cafa5c000a169650007e0809fc10071f495de,
  0x8e4b5d000018806c08022e1001ce0815008000c109e7c08068334510000a080328d0004d4800c080387d000ad480b4080b44900122480ec147c4c026208004cd0902408048080092501c290802609d41f3000014801c7ff77c00b008b59401542cba9400c63574680050245378000608110b1000734801803b03c000c1ce8fc005801c38c002608023ef104b188058081a7e5001098810e0802a970073bc803208021f5002b1882b817bc5800182adb3800040807e610015f080300800e6b0ec4f0803c080637d01a1a88026080018500a4a480160810e770025808030081da3b000360838008014cb002660835a0823d1f000724804c02b77c00020808d23000230800408004a300cd088054080020908002a100a3e10002083b0930004c4800a0805c2f000d9880501a0338001e08149b100373c80182f263400065f9470004608279f50000b4800c080102b00231c803008071f500a794805a0802da106ca988090,
  0x80a463000a9880741d67b0000a2a714c000c080011b015aa4805a330db0002c08025b10008788024532730001c080035b53d67880a2080049d01e744801408009592f3014807808e274000a0801ca30007f8801e51a02c0002080286700600880ac79fbf000080802cff086d4080beb06a3c016408008e103676c8016726e10003008007450023d0803217d9bc008409f27d3000014803c420784021608018670138e080a6080017b08006530183e50090a5ab0c003208d5419000070808208004ff031a9480cc5c24040182080283100137081d2080003507146c8080080125f00203c802e080021d08ec50801e080232f0023ac8036090df5f000018800e13c9cc01c80a0324001608003b3004bf080320801945075d3c80a228faa8005a080015100e3cc815c08007450ab98c800a045d08000c0800bb7012c308030667290001408052ab000a7880480800923105f5880167a1edc005a,
  0x8000531620f8801004a568000203387400220800b4728257080140804561004cd880280801a4d000888804a0802b55001b34802ac226d0012c582d48004829a11800d804130800223683f40012080610f000690801e08009d9b298b4800c08008a515636c808a371b08019808002a52e0ed8816e01a46c023a0802627001098831e08000c715b3c4801a892468004219aefc00580255b400021d03600036080098501760c80100966edd00000c807208004e10d72b080542b09c800060805a7f006a5c80380817b4f00068c802e4d2470003e0a298c002a0800e7d2cda60801e08479d10000348010080669b0005dc80987b6acc004608cec95000048800808016d300b1f880540802b6d016270805a0864a8100020c80a8089c40700005c80a80573dc003008192a7001a7480180f4b5c0166080006b08000fb0cf8a100540836e9900049883f0101208008c0800dab07d2008244,
  0x1d82c006c0537b4015e080042d01586080840f8428006008001d30080d8807c080135d000ba08048082421d00015080140800d81001a388004383760001e034df40038696f5c00649a071c00420800e09013b78829608003a100556c807e2d5ec004082917100012087f7cf00016c80220804d510017b8806608041ef003a8c801e1c224000b00369200004080a62500b448806c08009ef07938080240800133039f48801e501b4c0018679854003e0800a93762c10801c7efd68000c08018350966008032080236b00d834802401a464003a0804eb300c5a0800c046de8005aaecc84002c04714c007c034c5c02a208003c7080078b005f8102d008008590051208132214994023a38e23800462a29940024080035900ba3c8006080184d1ee8f8803064855800140800047080016f37ca21017e0805761000ec480180f791400780803023003d748026,
  0x87cf99000054801e08003ad029e98802037764800900808ce90006f8800408016d908b350800c01bdc800360829e13000264800e04e910004227b17400400806c6500a85480420801afb0779b8809c084c0210000f081440d3998011603016400a208009e3041768826201c71c00741177540036128e40003c267d880082080005908004bd0484d50012080178d009ae08096082779300045c806c080364d0050dc800c41c2bc023a063030000208029ab0b3e24801c080d55f00053480501e23bc0028080222b0064a480bc0800fd9017b2480c00802f57023f0c801c11781c002c080e40b000c5c80302d87bc002809198c006208012b301a79880460800340002080029501049880880b3ec80024080af7f00210080ba0809d3100189c83f0080017501149c814c080058f00c40480161098780026048a1c000c38d55c00840802113002af480be0e640000c6,
  0x539e8c004a0800e5d0023b080400b6250003e677fec006411affc01168bb940008a10de34007c07827c0044029f8404ae08005d5025e90822a0801d7b008d34816c01a994000279aae0001608055a90085a480240a5b6400020800cb90322a8802a23ce34004620cb0800082d7f5800040800d2d005310803808000e908001af035d41007008355b5000360802a0821f7d0000cc80140328c40046107e380026080005908003cb0c6a2501000cf78c007a08051c100377880962a36a400480800419049b7c8070500814003634cc5003d43b40f802c80806e890009d8806e0800df36b803c8078080085900bc0c80fc08030cb00d2ac805208070c7008850805628f12c002208002a100c180801413f958002204548c00184ee244002012547c001e08060850036f880d208000a31a3134802e8cce6800020801933003f948088,
  0x17f7ac005e083d71d000150809824c98000840802a5f037328804c080064101302080e008003e5103de0804c08000bf03a8a88020080a5fb0026988054071860036429fd18007e080b8c700467480420434280024080064d016350803009f750000e0351d400103b6874005017833c0010080ee63002e74808c080380b00101c806419af04008a227dc000aa107e9c015013b2ec018646b8c00010bbf56000062b7d84008c08025010288d4801864e1cc054ccc2f5400b419936c00180801b2f02a6648004a2bfc4005408008f5025074804804026c008c02c66c000a080e09f00093080141eb5e8008808001c9080051b00a1b9002a02a9fc000c06ecdc00a80807b190175bc801e08031c3005580801e0803d4301dbec8024281de400360802b97004a7080120808ba90001a48012052728000c02b4d00036,
  0x4946400020800185048ad880600806779001298803001c28800060800503091a6c804c1c230c002a08018430094808024084b56b00004880483f54a8005a082cedf0007bc80620971ae100001081180800061080009d2d6c01020c080d0c10009f8803a08003a112071480180826dcb0002c4800e0806697012a58802247217c0048080102b0487148102372a5000bc08001f34d7308801e08000df068d94803403f834004856370c001a02acb000a80800ed100746080362693d400d008017e1076584808608402e30000e8821a080738500b0648030d1c25c0090bf406c01ee08035e70098188214080380506e9108008b527400048080307d000d708016080bb6d00270c803c86e9ec0006b3d600005a08018e5035b448056080391d0008e0803a2a9bf400385ecdbc003408000ad57abfc81863f05e80080030a780066a430bc001608004190536d0801409773800de,
  0x35b58004e08135af001b5c8042101df8000408031b10054c0801204ffec004e0fcd800078080df2b000b7082fc0b633ad00000883a01bc3a80066080025f00b4cc80069d09800038084b151000110803c0241280006a00654001e080010d0333b0801e080017f00c83c800a0806fcd00ff008026687b0c0064c439a400e6080092f3d97608082a71f9c004a0802a6b01f91881d80882b5b000138805a0801ab900de3c82220804bf10050a081eec5536c011408009c71484e481060802405004890817408008f5005b9880240800c910a82a08020080056502d220800617f4ac00400801307058e5480380499fc005208031190021c0802a0816b3b000d2c80420535f8001408004c102a7408018034330000603524c00600800f4d00833c801c080517903303c800808005f3010bbc8118aa849400320227680202bf742c03b608003d70878788054135730009a,
  0x800d011d10e080e40addb800220808b070070ec800e0800f5b0020688070080052f020f588020080266f00b6d8809608007510023ec81660800061080015d05352102d008001a527a380801208040a900203480140802ba90b6adc80100b6c94002c08433df0004948036089a039000070800a05604c00060803feb014e508002080387d001c0c80480802ea302f5cc80829a2198000208000c121a004803c080106905714c802e08002c50666c080081af83000429cc484000a0803fad028e1881400b634ab000008801c0800a4913122082820809581000fcc814693d910008a080759d009fdc819c08039bf003a5c80e008201d70000f4802e15e11800021287dc001ea9cbb8002a05d314001c2764bc006c08ed64009802f5c400f6365758005a0b7a6400520851bfb0000f0819e08d744f0000848086287018002a08086a7008c14801c0801d99027444803c080048b0237b480c2081fd3b000380800c,
  0x858c1c00d208000e9082fd8800604522400ac0af88403966d9c380054282600002402c7d800380ada9bd000008803604a824002a08001190354f8807270973c005a080150b000b3080245888d800666dd36c012a06ac98006c080174100345080020800e17009ed48078080283100141480160db69000421b86ac00245bf884004a080010d034b10801e085ffe300014c802a0800065103f60801624114c00560839be70000b8807e08044170027dc81ea080468d0008b8808c0412a000e4080080501958880d008005f3003138806c080f80b000c6082e8080ef6b002bb080a85836800116aa3a14005e0e88d8006207b4e4001627466800920803df3009f2c802a0832503000190805e159144001a0800095080010f024a41000ad4bc14003e095e0b1000010800c22766800ee055164024c08023c9018b6480300866f401b2,
  0x8061930044e0802229478c002c0800c95052ed4802828b2dc007473c93c0028082aae500024c809613bb1000140800cc7009b988018080371b0073d880125a2fbc000c20e8d4002e5ea3a0000e028664000cc0e41c0036080298309eec0805a190904002208021e9005f88804e150234005c08add4700001c8382080015101bf3081340a9cbed0000088016080d5f50006cc8026019d30005a1b3c2c003c08795c007208002a100790082be0804897011a5c807e08024af0a3c78800a8dadc4000c0802627030024806e0800067029080807007a9a0007e01ce6c000c08106c70005ac8048112b0c00243ad25c0054084de970001d48074080187110b88c803a110f1000200802063011ad0801c01c1b8008c08005db01ac6080b8080001d080004330f871000c0920635000018804e08251d100060c812817fc840196080029502a780812c08007cfd885688026,
  0x362a400016080050920f04c802a0306c0005008083210007a0809408017d50787688096080ed2f00348c8030080033d156bac8002ae2668001c080022d265c50800809cda0001e080a42100794c802208003550f4da080120800b89008c64802c2e5ab400720804e19037e4080900bea2001ba0800061a1532c84140800a7b0045548006082b11d0001088008080074b125c98803c123f10003c0800035080006b60b6c9008e0816e07000c9c8038160a6c00367e8c0000b802ded001286dd840007608018130c52bc80d808015430013bc805005f90c000c0809cd70016948016035940000808004b13af4308058080015d04bc00807a109f6400480801a1102dfc480420805dad00533880662ba76400185eceec000a042af80024080025900aaa0829408011a1057cd881ec16cc20001a5eeb2c01e60800be900b7a0807c7caaa803360801c73000fb48008080030524b4148006,
  0x5bc780028020ad8001208008f913fc14806c0832ff900021c80020804609000658803008001cf0b26d8803c08002c5967f30800404cfc80054080045d0095a08068686510002408188a5000b9880420802a8b049fe4805a6efbd0006a73d82c00e41b0534003619b228018c080007f08000f11805d102000807b1d000730835e08098fb003b94824608022b7008b98802401fc2000200805f950089e0800601ab4c001611a918000ebf1104001e2f3570002e081ebbf0000b48002471910001e0858fe10000ac80160bc6280018080970d000198806803eb58004e08005cb8aa87c80724348e8011e080110b00c3b4803e4cd3500046304524026a3462f000080804f7b0005e0805207308c00480812af90003b48258080179f0011f4800208038990054e8802407643000287e7f20002c081814f000188806c01c21000c4080494502380882b4,
  0x800dd3014230804008010f300405080500804339000d10800608010e7001694807208004ff00568080242ef928003a08089ff0006e4800608013870148f88006080013d026bec80a80800cbb00d82480680801f0f004604821008000890373348096030d400480080c6130001c0800c08036e30197388006081f16f0015f4801c080049d01e0cc802c91c61c0034082c5eb0000e4803602f4a8003c0808edb000e4080480800419279cf080081af6e000040800e9500c4c8804e1940c400365ca510028808000df08001f30bc58100025574bc00bea7b800001208005c9003f5480024f0a7800903559b800043a6a7000022d85f4004c080059f00a97480080801feb04a42c804cd12f74002408015c503636c80b60800ed10447f8804e104ce4012408049690118ec81ca080002f080003d32014100760a9ecc02221f311000c80800257bad78081fcb20698008c08008dd01b0b0805204cb9c00aa,
  0x8018c70394a485be08005cfd7d228812c0fa0500014062e5800123250cc002201ad00002408003f1056a78801a96d3dc00780efcd400120810d3f000110800c0c7288001e0851ea700002c80420800cfb0dd2e8803a065b2c004208011470011a081d6080365300fa6c806a5560e000361ef114007208003d7922fb080140803a87000548803605d3dc001e091d00005a01aa94001205e448001c4080900056905924007e08050e3001d38802803e8c802d80586a800dc2cfe5001440800a7500469880aa0802cb700572c80480801afb0a75f4808a08007c9038cb080422faff400dc04845c003e08027b3053d688004080170900675080aa08023ad02237c801c0b691c0156080002908000537ac6590158cb6db8003408002b35d1b00802a0801871016944801414ed5c00c401c194000e0b4b20007808017c90103708030,
  0x80145901da3080120803d37000bf48032bceeb8000408003d1010ce0806c080003d080006b2d16c900020800bb900dc7c82800800c913c854483e4080002b32bcd480261c1f5000222d7d04009e08002ef0b6ad080280801dc509bbe0800e08019a310e7248042028780001e08040bd01daec803c05da84006659db00001e080019903d88c80a60800de719a80880720800ddb087eac806e08016091cf9b8802a02d49400941331940096853410034a084a9c00180804a8f00b7bc801094faf400c80690ec001c086d0f9000024810208043af00636084b812f8b0002208427810000cc802a0af5180036d3ec3c00846309fc0002cc446000240ac4d8000c081a4650002808048080667300aab0800c08051a700bae8807808cc3d900006880362575340004080d84d004f1480ce0285980022095e8c00dab63d20001e080015b05fa8c804008006c5110c948060,
  0x3f2dc00780e2c5c015206c9c80006080b31d000a54801e080321702fcc08082a50d8c00f89edde40196575fa000020800f17053bc480180803623000c4c8076086696100018080620ca274001e08008f502dc8080542f985800fa03102c022a0800b5103ded0823208019ed23d804803e0800829002e10802e0800c6d0192cc80140800dc9130dfc801008042e30006fc80140825a7500020c80760800035051ca8805c3c0c4000641a4e2800b03ee3d8003c09cfe000344644d8000643548c0150d81764026008079f3000344813e0824b00004089f8bd00001880f834e0e8000c087b833000040806008000c5080013d05078100a00800755b589c08086084d9150000a480ba08003c7baa7c0803402afd8003008003fd016a58801203b334007e0811f6f002478804a0d3b4c0042080da3f00034080460802239001bfc80082eed6c026e151a88006c,
  0x80044f020ea48018033ad400080800fd90154c48010587874002a9a576800c22f727400280802b6d02e85480121bf8100014c77ac8000c0801e070203b080880800f0705a1e080c80b72f0013021213000620e4d4c00fa05a88803c20d1f3c00180801e2b00d61c800408006070164ac8050080472302a2fc808808005b303dc14804208011ef00c5e8802624955c0012031588000c080006508000f1063dc102920825181000b7c80b605cff0001008003a10e8dd080fc080106900b0b8800c080005903a68080380800b57004910806058c5700004167d78006001cd580222080266900747c8062080041b03f38080f469eb38027c19266000742930480040080faab001e1880022dc404001c080f0430006fc80241311fc0050c0927400367beb580006040d3c000608038410048d080a808009fd0077c0800c0801529000c588046,
  0xe6bf8000208011c3002854800a2487c000743f0e0800040800607003a508054080019132ede880fe0800dcd1b5e1c802808376610000e48200187d6c001c04730400780826b85000144818c0800509036f5483fe08441d90000a080040b1bb8000614cdb4000e0800dc70013f080300806d3f01f1f08010130d100180064830002a0cee5c00800f7d9c002a080115f01a04880ba080405d0057448034274374004409abc9300001480280800871026034800202cbd00030080085daa54b08048080380b00d3608028083730005608032ad001684805208025cd000780805c103eb800c4080035f0e304080020800ce3013b8c80120803275027ea8800608001d3009cec847e08069d300039081ee04744c00de019e8801600653b8004408000bf012bb080280800095213ea08002084f5c70002148028096ad4009e08014e7182db080480281c000700800047080015b040fe10042,
  0x80040f0c1d7c80780800b47001af480e00802203004e94813e08039ef013ea08168080148d004b1085ce1dabac00140800c25007514808ec005d0003c08008a5007f08802a0800517020c648008080173302f1348058440fc4000c080018d0338c48044081e8350002ec800605abf800a60800dff37c9a480448cc6b400b40633d40034080194500891c802a080004f080005335c401001208008bd1fa25c801208003e504c3f8803c01efc0008408004fd02afa880020acd9c00460801ff30022088002425d1c0010082afb30000b4800c08043eb00993c803c0846b6500006c802a080dd5700042080246ddd78002c080640901880080a80272f0063c080031d006cb8808e0203dc001e08000fb0166208072080478900e814801413cf34003c021014000a0803059000858801a083af40070080a5d3008cf480c8647114003a23c490017c832c28005e16467c00060800bdd0b1f30800c,
  0x14e030007e08008e1002734800c0beec40016080dc39000390809866ae8000220813c93000da4800c08017b3006dec87827d35600006080091d91be248024044f9c0006023140008e708c84000833d7cc00e42cf7ec0082200000727bf88c0ce5640ec0010080562f006504802a06f7f800023f23540042080184d0275b08016080139100717c8026226c58001c933480002a080031309bf648036080017b088440801e06756c00120fc660003e0bd26c006a080007166567080261846cc001e19b9b802ee08b084020e081216d000570847c0800f0700689880d008000654f2f18800e08003fb03e03c80040804f81025734800641d1080054080010f2cdd2080200801669026f20801e080038f023f3c80400836c6b00018c80360202f8000e53e654003c09171bb00001c804608041330040f880200807d090097d8803a269b8c006c,
  0x5c4f0000208001c901061c801608006d9025e60815042384000668710a4000c53b49401462a4f1002281f65800048080002908002e71a1e510088080120d00ebe0801e846744006e0800a6f002518805a0e378c04b6080529d00f778803004655800340808777006de0807442b5a8001245079c004c4e1554005a0800eb7682c38800ea3d8b4001607ecc000360801d99002d54805a08003fd10686080060807d4500549c802a25e3c000320235e40082080010f062508806c081ddd100168080c67819d400fe11501800426473bc016008009ad00ddf4820a0397e0001a080039700406c848c0d061c0012084e19d0000508046080011b00de6c804e0801e8f0ac398804a764ad4001c108b6400081e671c002e0802593008fd08062be6f1c0010080107b0076a480320816f1f0000b8806601b6d4006453c9c40002,
  0x80018d031d94806208002bd019ea080e80800e2f0f753080b608001191f39e4800c491e64001e08004696ddf50802e38232c003608001850098b88032038a7400a0080042701fac483ba02727000020802b6f00da848046080044f7d6220803208013690c088c81d8080a7e3002cac8222088b5e30000488138028668003e073984000c083515f000274803a03fff0005a96a074000227a32800180c8068002a080521b0037dc801e080623b0002a8805a27d9cc000a08000e908001510da9d1002034a4100006080158f0014248024080060d00478480420817383002878802808022030712c8800e0804513000464809c08029ab00580c83d6082d275000468804808003a1005688847a080006102529c805002c024000c585f640010a19994004821e88c0002080580f00bed8801e17d4c400420d9f880004081f64f0000908060080dc9f0002108086168674002a98ef100040,
  0x772e4c0010083018b00030c802c039bcc000a0801d7101f098800808084110014f8804cbea1f0001a08006650224bc80183ad15c001006c93c003608022390f65a080fc42d6c8018e190dbc0048bc24240076033690010e0805f5d0030e4800e0800161080016701e879003408008dd041a30806c01d568001459b0d000820f3b34009808988404186274a4018c0801f9d00690c802c02689c001e080040f111320808410d648004c0ac80000140198980012083aa510004b4801818902c00ac08002337c2dbc801a0808ac7001978808e44a4140060137dfc0032081da050002988042080a04f0007dc802808011a500c7d48054080006b08000d3279abd000e0800c6109e1a080580802ed300429081d40800ec3001668802c0800377023cf0807008002dd4e49508006080041b67d34c8002db5a80004e08020c30026d48034ab344400567863700016,
  0x818b9f000870800ea95bd4004c0800e350065f480e608013f9002f30801e53d89c001804a5ac000608007b500c2d8806c0800641020380802849a370000c0800b89387138801e0800101019f148050080089b03d234800a095f880296025214001c4c791c005407620c00082cc8e400300e12bc001c5e5bf4007a08000e303db80804e0a4314046e0809e530013e8820a13985c001c080092318d974800c0801da502f60480e00537ec000c025f940082047748003608004630800751003b7d004a0800d8b398d8880460a1d54002a08000e501ba08800e0822bbf000d24802808204eb00009c80d2088f1a300004881820800ec30b29e48048a447ac000a30da10001e06e4cc00300804ded004bb480360e812800180964bbb00001880fc080260b04dd0080661314fc022474d7f4045a080161529929880bc080586f00304080dc03f3480002,
  0x1a2600042080268300100c80544dca8c006a0801ab10031208146080118303df7c80e40283cc00f00806cc7000a24820e080154300873082180a83e0000a0812b8100189c800269a648001e01a96c00280800067107a548032019e280046314a9c000606cb40002a09513c000c5b0b0c00a8082d63d000b7c81e20801a7b00094081840a6c980032080578900bc0c809608bdb170000288028080007f06f888806c08000f1017a0080ae08003d100f024803c9519b400200800dfd00158c8060b3efac00120ecfd8006608014b11275dc8022025de800600cfdc8002008001a5483ff880880816bdf001db880325ee454002208000530482408038080023b08003970152f1002e080fe41000c24831a080477d0022c0811e0f89f4024e08005d50e71b88028080025914ad08823a0687fc01080800e872671ec800e0eaa48002a08004190110b4800426736c0066,
  0x8224f50002f8868a01a0d4007e1159b8001e0823ecf000064800c08031b1000524803a087d2000660800095018c3c8060098afdb00000c807208013d52eb090800858eb20005206e5d400080803cc7043bd4804019815c0012080202d0b629880b01b01a8004c3213f001c808000e91a43c08098080060d007e50802ac77ca4001245aca8000c08004e1006080807c08031730700c880b00711f8004608004b10532d4800607503000e41a9b38008c3c2330003c0806f110012c880340800779026f70808008099cb002d7082589fcb20024a0b6d5400ae080933b0001b0804203c2640060080027771aad480020c9a5800ca080a4b90007a48024187644010e6f4410000c0809c6700109880080806d99014b1880480515a8008a08176e30001cc808208021e9000d20803e03ee3400a008051250165cc80e4080059f044d5480982f67ec0006,
  0x80033d013b0c805a029a6000420806ff7004884800c0802a1d02f97c801208005ad01e7208060080009d08001eb092821001a081c43900044c802a080248500087880120801f0f001b4481a40800137080016f00f6f50016080059901b780809e0805bf100ba7c804811b5f40268072534000c1c72bc00540e02140044080341b06a594800608026b3005f90806a065b74000e0803e110143e080240800e2706300880b408010390031f082861132bc02600804bdd0015348072080e8db0001c0806407d3b800028d685c004019a994005a028ec0003e2b47740012080585d000620800c0802077006068808e38990400740805b1f00081482ee0806227002c08805408075250086008016080026b011f0480084340d400c61b582800280602e8000c0800455134f10801231284c005416926c001e08001b1260b088044083840000a08001191d7ffc8002080023907ec0880d0080b8670002288008,
  0xa3498401300801bd91540bc80fc080587b0185c48050080baa10018c4800c1455440028081075100014480443c7bd4007207c3e800b807432804100801cf3006fe880600817cb70014f88012920ec400460800aed074778804406955000301d1a9000100378f00006110c4c00149e22bc00be08001fd0574e080ea54303c00c2080246704740880f654378401fe4cb6e0008a150cc4002e08005f300bbb080480800b1b036060806c0ab078007e0805873005bec801208033ad00ad5880320b2a74000a08149d500099080080801b65010ae080121e0c4c006a0800e870127688078080082705d49880060800e21013efc805408003ad01844480c20800655a23440803408009850aa2f88068619288014a08029d500a1b4813c080215b00819c823008001a50e5dbc800479263c0018080061102eb24809824917c000422308c005408000a3119d0c8018,
  0x146784003008005d54d8d1c805c95764402161b45200010096f0000686c12d0008808011a704722080180803109000750802c08064db000ce881f60d7c1c01b6080010f00f240808c746b880040156c18005c4bea70003a08046df0005ac814639ad9000ac02587800c03bd678014a05a5c4000808001af009d6c80b80806641003eac80720800b65007aa080c2080222b0008a4801c08008a586e23c804a080096b0516b0804e15a67c004e08418f30000c88040080017f08008ad00a4b900140804d1b0014b0804c08000f1355818800208017630212cc80c60801ec1029b58804008065f30174d883080800083416ba8807c08025ab0039c081a4100000779b768801a8efcc4001e08406e700057880a0ce7b88002a08004c711a444808c0800dc94ba1fc802a408f8800300801543008ab8800c081041b00071080a04e4bf0019e02f94c002c572cec00063798100006,
  0x39fe58018e4e41fc00180814741000c4c803c080261500074c8042080047f195dc0801607db8c002a08032ed00dec08024080006bc4bcd88036080181d0040448038bea8ac000408079250104f4800e030b780022080035b666d1480620b68f000ae0f1fdc001e080006d07ba58801c0800bc301a0a0801208687dd00003c804e0800c6d0049e0803805f470019008003a1058b30802c0800d2d050e588072084c940142089bb21000030809e082e4270000748046080446f01e82880240803c65059e8081b2080099b003f8c840202ed7801302afdf8000608fe8c0014426c7c00040855bf700006c801208001f30255a8802608002a102f20480289e97e40194044f2c001c0833c400360800b89a02f908030080007113e8d0800810928000ae080075701550c814a3a4590001808237650007a080a008016c3004aa08072080020b00ed3c8002080353b039fc880120800a1f0c61848058,
  0x801f010203a08062228c34002809d443d00000c805008021d700127c800a08027b9026148804a2a81d4000a08467ef00009080504b3d10001208b8af3000014803008095e3011024800a08008f5148518802a08172630000b48048081dd59000ccc8026080822500d6888022080612d00768c80321f33600058080c3e9006510801208000b32bc80c803e062a50006a0800d01010e6c84c8083e2a3000414842c08002a501af7c80661b928800260801bef01b72480183c46fc00040800a8100708c8056031a1800286fb17800740803af3027e20802834edb0000e080efc5000c7c80100800b5101944c804809f24c000808131c50003d4801e080078d0417f8806c07a420002a08031ff0036c4800c16c724001e97abb8004c08081df0022e080021cfffc003c87baa400be9ff76800e0081f5d90004b880220fcedc009c7a88cc0056080112d0166c080de0825c2d000074847e,
  0xcb277c004a08032f300691081f008c174d0000308168021a80004e1bb66401aa40e3f0002001cbb0001e08043c7007ae4804008000fb06f0fc806e0800fb500d7488060080134f00453880180804dcf01adb8801e548e84000608002dd01d38080363a646c00948b0cbc003c509c4c002011c084004e080048100cf98812a08557cf00003c8104080219700fc4482740800e4b06cbac81640802513000f4c80dc02f1540102353eb0004829fdc0018c080492b0019c880e008003a9016b688024028460000a080170f1076c4801e28000058915d0c044151bc800107db908000e080048b015b8c8052054498001208000bf06e66480022b6240003008001af48d160803c080165500107880100800611093f4880a408000c102d80080220800ae7439ecc80600800eef0480548002080346900048880300800c890b7ab881320ec864068408001c9038a5c809c67af3c00ca,
  0x20850001e08003970757ec80ae2d9ac800500800097077578801008011c3010d8880123a5aec003223bf3000220299ac001201bcd8001208018d101cc5c800608015670d057880680803e33010f888028089e38024e044404025e2152c0007c0800577003918820c09a084f00001080de080127300203c8040080265300f3b4800272bb900012080094f019c34801608004eb0d0b6080320995fc012c08003e5008ee480284f167c002a08041cb0282c080120c80dc001208003a91cee588036047d3c001208029d706a3388018080118d0776b880da08059b3000434801c085756b00029480620800335006d7882da082830f000b9480fc0800d856f2fac812e080016110528080b225d6f400360736b000066ecbd4006e08125f50003e880520822b4700006c803208c6c71000040803c08001cd06e12880584043b8000ed308f400060800ce30f75d0804008039e5044eb08096,
  0x8071870034988044080071f0ac75080424e63c40004033e7c00020800a7b0f1840803a0800d0f008694802a08001e7008208806e08545ed0001fc80100806a3700b874801806f56400300adcac004ea4db7000684189000078080040f08008270044b1016208005d5010cc4804c67a4fc00060806fe301bfa8804e0818eab0005ac801804587c003c04d5d4003008033d3001734801e0803d2d038ec880500802ccf08c9d8808ac16a8400400d1d84006c6f58ec000201ca18001c080002f08002a51c6381000c0801c811badb8803c072b70006c084cc9100016880e40802a55002310812608012b9005484808c16a98c02040c48f40216d512c80016073074001a080061100d228800cbe1740007008002e3008e208104080fe630003f882a6374134001008358e10001bc80aa1821b8000a080147109ecc4801808000970c267c800808032c904d47c8004080268104ad9c8006,
  0x1d9a0002a0800c9500d5fc80b653e0a0000c325e280042037a14003608018c7000c988012083114d000914802a080001d1f9ea0801c08018350259c88012cbdb1c000e0801fbb008b7880c40801c131a5c20804e7ef92400aa080068300697080340dd9280018080e2d30002b88042080016f05114480f80bb9383000004804c0809ac3007fd4802608007b5af2f4080de08089b900649c80a008034af0039fc849a10237001b009116cb000010806a08010c104c464803e080146f0a17a0803a3f519c003e080444504ab7080a20926a400ee0800f5901305080960800e9b0d200c8056083af3700015880520804bad0014dc801821414c000e75f218000408012c1169f8080120516e400840805d6d0031bc80060827bdb000138801e0803a6303497480b6268220013e22cb4c000a0234f000241476a800f60802ec30807b480b6082ebd7000070817a08027b909ee6c848c0804e1701e9148046,
  0x27a44400285be39c001e5d538800201d1898006c407ba0002e02fbbc009e034478003421276001140803f5900fe8880c0086632500013882f40801181033510800e40e374000623da58001e08091d900397c802a0375c800129ace44007e0808617000da884320a6bac00ae080033b0d2778804608005a7075d5c801e080007f08001850321f1002608099f100aa3c80580802b4b0073d48018080fe05002b2c8012029d60001e0801fff12a7648048063c2400447342f4000a08003fb0f1428802c080468b00cbe0806001e0a0003004da40002228f19400240802e850abdd4808608073210009c881786947280050dc0148007c14ec200006080198106162c807a080010107a12080040800f7f0065e8803241978c006409812402ae4a0fb002b60800175025ac480545a94ec007a6acd180034080a1110028e08060,
  0xd265400b408015b519b84c808064151c000a18c9180018022ab8002096a198001201bf5c00ca0875055000030810a344dec00760f0930026608ebec006c0802b3100079481981c1bac0022658ae803bc080002f131d4080400800067190bc0803e03d484000408181a90000fc800e479c20003a48f24c000807c724001094ba44008004d63c002e08002f5046ce0805a096b94000207f648002209636c00240806439003a5c804a152a680010081498001e019a6400c808004c703373481ea080298700124880f00808fb700052880623f48a40084080681701bf44802a0800a3903cc38802a080615500ab74802817bf1400c29dcfa000ae0800ab500c0c480e40539bc00a008004190350ac82a281cf08005a0805c8900c4b4804e0802b330093c880be0804357022554805a0805e2100adb8801a,
  0x80008304c840801608001f700c33c80180cecf40038526174001c0800a9f001b9c802408040df0003e480684ecc74001e0fbeb80154029640003208016c30202cc80881ed25402fc080628300c1b483400800cb9144eac804e0628f8002a03d6bc01e20801a170035e0806608372a900043c80224a7150000e0800c9d0044ec801e080b1f5002d38807e07e314005e08006b9002a00802608071e100a51480580800049033d2c804218078000920800dfd008e1c8016060e700042226194007e0800191030e708068080040f0197e0813608015cd00791480c008000fb0258b483f608718af00004882ba97d914002ad59a400022027f6c0018080546d0091a480c0080348103ca2c800841feb4002403178c006008016d301841c80360800e5d00a6d8801604374c0068080133727eeb4801e081c5490000b0809a07f53c0078343b3c002040b01400dc,
  0x1c4070000c08149db0000d880080800a99010468802408005810cd3a0801639b30400a808095570011048024083e0650001448086046850002a0800251165d3c807608005bf0058b080180806e330120608050080848b00044080165379e40522080022d0159908282080a6cd00021c80c008078e500ed9c802408024290702e480920813873000a6080b418eb780018ba5b1800180800aab005a68800a08001cf031ee48032080059f1c4ba0805825d19000080fd12000060c95fc004e08002bd0530f8808a080010f08001a50f2775007c0d8d4400e4081700b000e3480020801fa502e2a0802408002ddbfd8a8817a08012df009f9480220d8a20004e08000290c1494802008012af001ab480a80896821000064870c041a6c000808030c0046028800002008008290104c08012080023901022c809402cde4002c08039a10065d4801c08063430002f480124e9e40004453dc38002808007090411788014,
  0x800a2100277880600800371100d88809825182800ca080cc2b00095483fc05787c029008015d703639480ea0687f80054041350000408011e7005b08806c124e9000e40822f070000d8801a0b26cc00a614188800120c4344003c08005170a6d34803e0801cb7018a10801231253c003c23b46c00b4080575f000d9480427bf808003a0800709287e5c8066025cc80042104334006e080009d386af880580800191019c9880020a5c1c004ed4e088000a660c0c005008221ef000c3480360800b290bbc58818673489c0178080023901df6480a4ce6c8c00c488403404b608000d3037f8080120801ea10242f4801a080052726d7b8803c419e1000180800503052780802e08002e30246848036080906d000468800205f93c00360829599000c98800c3697f000040799380038080269f017f9881da08116db001a9c8024080153700e2548016,
  0x801181047c208120083d921000260802e08032b302b8b4801804edd4000e08096e500a0a880ee1394940068080ed3d000724801c353bec00440c178c006428aeec0080403c540046080159b015ca8805435ab700044ce8538003408057050007e08020080134f00736080540802dc50015f8801008000e501d9b8804408011ab00bab08052798d2c001e7301100024082ed0500007880301b094800380810d930016d8821c05b1e0043c02b608005c88f4f0000408003973bd2b8801202c4b4001209bfa0000e080634100025c80720800511171b60808413a678001c0289e002000800d2104736080700a2540003c0801ec70010f8803842e408001e1d2dcc01789587dc0026080cd670003a080101efcc00068065fb00012080016f00a604800a021e58000c080042707d22080aa080039700753480060802141000f40804c,
  0x4470c005a0dedb0000621198c000e529f78000c08002b32d8930800409eb68001e53e7dc001207d448001e71595c003c0800dc7001b0c802a080356f049320802c0a71f670000088160ad07780084080013908002f5082b01004e1257b4004a08007c9437d1080940c787800c60802965037c4481920334080080080009708002510beac90118098aa8026a08069d3000d4481e0d3254c000208d81b10000508048068120001e080227500a1ec801208000a30bd740804e09445b300001c801808e4bc002a8f3b600006080023b0062d4801c08001c92bca4c8054793b5400c00801bd1094e54818c08001513897e480f20803e1d01bab880be08008cb006b4c8092082187b0007888042080026b00b60c8058436f74006c08001e743c95c803c840abc00260235b80046080055700c1a480ce0800b1b003860818cc11588001e27c20c0112080032906e6e88164,
  0x127a00003ca90cb80004080873500f18081bc08001b705b0088014080230b0a5f2080521355c40242cb06a8007c020640003c08016f916558880080249280070418cf8003e0803085016f048078080224f0020b4802208041e701c9c880360a316b300000c801a1021b80078074f98007e0800c3100c58c814408008cb039bec83346778a4006e289c100022080089b53a45c80960800f1705f3a080080802395000af08028080006b0800241043081002a0828f4f000864801a0c8918004008000df08000e50104e90044413b10001e0801f0d0053d480220800ffb031e30800ea945f4002208015cd1b7d10803c03679800fc0810f7b000ea080120800161019644801208001cf021d6880360802a6b0014f48008bf62640138080144502f2b482101e3b5c01b0cb51cc03a838d574002808001d3007e5480140529540018080008b1eb45c806a0479a0001e16fd640030,
  0x80285d00197082380a71c000d40800fbb00cba880e4023410004e20a7ac00648f2a94000208038a7003548801823301802bc0805e27017c408054796578009008005cb01b768815c100002f5d354080e00800e5d003b80801e08013910b216c80360837ad10002d880646c2df000540803b590096d8800802db18001c71292000180c735000060805179000da48090cbe11c00200d82b4011208000c7022f2082de080047f0784f480280800bc300165c80380803469003c1c801605548800080800859012b68805404310000120805d67009a4c80760815ddf00063080600911d004461d74c4002e08008dd70e438804421de40002a0801e7104c3e4803004cde4000a2bcf68000824f60800521cce3c0012080083f576de0800e0801cf90031048078081538f002cfc803a080296909ebe08140a11860018408007c30160f880301aabb8005c,
  0x80023900c0f883842d41f000120804ee9003a64801008003970c054c800e06a790002208006df00216c80066fcd20000608000c101c044802c0830305000964808408018d7148bec80ee14830800e03bfa28001c08003fb004ce080780800355045150802609d3840028080009d01be6480060db468001a1edf34001247b630001604af4c002658a888004c617ca000085fc650001c08015bb019848806c2bb6c0005408116a500010880243e80b0009c08013370037688024080006b7a8d708008080007f080008b16654100160800eb7004efc800c0802285074e4480baa2eaa800600801f9d0896888068a264d80034082889b000690806831a8c0006a080130d0025bc82600326e40034080427d000384809012eb8c00960807993005448805401a1f000901c9a10006609f41d700000c8086258c98000c0800557052e40803c080095506a838800c,
  0x8069c1000884801206be3000ba080037300a88c800408005bf00d194801a0c3620004608262c1000144802608707590000b8800c047890000409f198003e4f24dc00840653d4004c080009508003df02a00d002c08006f700a9848082080004f207630809e080115f0231a4800a8be660030208014990062848040037ac40104097cb401d42944f401d806e8ec000e08005ab080065b003aa1000608006a31e75a480061fcd68000c05957001480800ab5025da0800c418ba8004808ba6cd000048801808001fd01b6d8800208002a101bdb4803a94ee10007802322000ba9a311c00ba080187d00bdd8804e1be37c000e080017b030a40802e0800dab39adac80740800c5b4a471c80cc09ac20d00001c800c37ec2c00ca029208000608030a300090c812e080264b01d0b0801808015d7008ce080040804735001b4880b408000590d7e508054080011518b688812e1c891c01aa,
  0x800c2f005e50807a08050d501dc2c801e96eba0002208027b305871c803c0804451004194807e37c3c8012c1af8b0006c20f9280032080029300c734800a0800b0333de00806e4bc0f4003617d898003c052dc00046080187700147c817c029524052605ae10008c0804e5f0003e88036080079d06feec80543a03c4005220b7a00026c4c474000408b38c000c0813ee50006e48038080006b05524480540850a2f000364802808002e774ed9480781fe69c00260800f67139c30800a0802593072ce4803c0800c615439848002b85800003a08030ef002fac80c0047b2c003608000df42fd208002081258d000154801c0c6e6400600800a930027b48012084f96f00018080600800043080005305d3c100320800f43015ba480e816e41400440808e6900058487180220bc001e080009706aed88014b244d0005403da7800180808a19006a58800a0815b330001bc8008,
  0x801d7112dc848052080004908000c708c7c103e00ac28001b4057dc8013ea3c6140032080c395000aa8803c1eae4002e00800b3f00a200808008120b3000b0080240800265008618808e0802f6f012804800e100001f325b80801c080096b002a4880324e7a0c003a080062f020c10800c15f8280042080079d02ff348054088384900015c802608000a3a0d66080a808084770038b080340805b2b0019c88008081e2a10012c8810e086c2403720800097093f5880300309c8000a08747a300009c80567a31e8009a0800f25025cbc802a080013708133080300911a9100003080601baef0000646bf5400682dc59c00880802bbd00c06c80140801da7003a0c81200c1322b00000481960800a75005b5082ea0800d01009d6c80342ebaa4000c08486290001bc80720a63f800840800b8d0310b0800208004cf1b3de4802a08279f500062881140800065080006709d3f101120800eed049e8480800829f9900007480101342bc001e,
  0xfc388005a0a03cc000a080036d01a7f0800609dbfc0012080109d0443a0805c4c2b3800fc152c900268665ca00156080025700837c804a0805a010006208028080587b00e43082ba080ae61000aac80a00808dad00e3f4804809c1140062144d78006c08001754bc8f0802204d8ec004a081136b0000e8803408001078d74d0801208006c501841480a208007373cccd880080803d3300afd880220a2834008acfe9a0003c0806ac9010ab88014349400001c025ba8002408122d10010808024080024b0065b88072080e40100048c803609613800aa1c630c015003317c007e0287f8003609446a700001c8082081fca30000d881be299a8c0016080061f01e4e0807808130cf0019b0806c080010f033e2880020804289001f348058080085905b6bc80320800757002300801c0800223007c08800c0800061080f708044082a4d30002788064080006b03f5a0801e5c5a640020,
  0x8001f7034cdc80242e90b400409b547c001a0800b9b0111988004080cd630001208008080169f06643080700802a9d008b5080140800cfb0012c8803c080035f013db080242ec0e8002a0801e17006d7c8006080038f920ff8800c08e1e21000050802808039dd003fc0803208059e3001a5480041649c4004a70b140028621fd44008c02ecb400dc24afd400f60800c3101222881620809497003234801a0d04800016080db2500015c837a9c8a2000060e7704007c080fa070006b480b408663e30001bc80122436f00026027e9c0066da86a800183dcac800400397f8009205db44001808016e10048d482160846471000038801008019790016c880b008265af00044880541f94e0002e0800d010cbb44801a08006fd1caa7080587fcf20001a080534103473c80b8123f24007a6813e8008e94db7400a808001c1045d4480367a5770008c,
  0x1d8b1000040800c89022818801e7ae29c0032080195b0271d88034080144d0036608066b5e7d4006e0800eb152d21881f208a18310000648262101fd002780dcba0017a14a08c001208055c90028a8811824a8480038080e8e500021880226e7a8c002c080e4f500496480120800ae500a07881840800301507660800c080058107cb788014bcaca00034bb0218003008000c501bcd8803604ded4000809578c004c2ea28c00840801e6d16a3648030158c6400b434a7b4007403040c0132088ce91000028837008006c573930880980804e9500df78804e083758900035c802a08015970103788052254bec009608001b10159d880500800773021ed880460fc3cc0018080556700a254800c019e2400500536ec0028080188f0013ec81d47e9c9c01920801cc90009d8801801e5e800180555d800180801ab919a38880485bc1b80032,
  0x67c3340064080257300ee5c802c68e61c002802fc640114080002508001914abb55042e08001df3e4608807896f118026e0819fab00023480260804b0d000b908036316db40058082c9150004bc8006080042d01aaa88014080113908fb00800a08001df034fa4808422c914003036a6d4003c0808a410006e4807e0801d35000bd0814621aa0c00a20800dd30056c0801007c86000540800e9b001ae8801a080088304885480f008077ad005b1c81da08017b300ca10800c082c99900005880783ad16800400802cb7019458801e080069d0030e4802a08010210237a8803c0e592000f0739740003c080023b00f2588072080115f1d60348254082c8b50008fc80ea080cc1d0040a88040043c08001e439cbc005a0807ea700046880360800f43004dac819208002954093f8803002c8c800241080c0001401e818007204b70400066bafc8002a1ff50400580800b15008cf4801a,
  0xa1fe4800be0803b210004d4807e0800cf152eea0806239a75c003c08003ad029d1c80160800c2f042108805a0c54cc000e0800c5f0011d8801804bb48009c08000ef0c6f40809cc41788000408021e5003a8080120800a1300aecc805c08007d32b5254804c09251e300003c802c3cb52400cc08049970005bc81c8080ade7001c1c806008015110ed9048180037664004e08079ff000d10801c0cb1d800540801c8b005a3080120800f59243384806008001a5069444800c084285d00056480848532e4000608000e5041c40804808029e3042270800e0800089056d4482760800dbd0043888010080012508002a50bba59028404558000766cc33c005a10b7e000065073e400020e6ff0004008000df08001331996b100380807a7d0038e0801e09237eb0000148004050ae4003c093e38300000c80900845fe900024c8018022be40020728e9c00040e73fc0006d78380000634ae2c008c,
  0x21940800240cbee00006080146b0031ec803c080aa39004ac480140804ce1001d24801808000ef033a34801e0800a49001a088036184ae4034e03938000780800f59061af082c455545801e01727380034080094d0499e080060801003002d3c801204b150000212b8e4001e10d15000280819eb300096080b61bfa5401d40805b2501ee2480340f4c5c003801db8400160e1618000c080059900d29080300800d87002fd080023ee54c002e053550002028c0300004050148007e08000e308001cf063d4500140828d2d00010480340b62a400061b1170002a080161908ff3480323486b801a2150eac010a0804f67010ac080d008005810175e0821894495000f6a647c4002808005e7080074f004105009c080109d002c4c802c247834001c08008710032c4807808046390056ac80304919340008757f0c002a08012b50d96488270,
  0x688ec001e0812e870009788050921158003a7720a4013410001d302adf4804608000890f4c2080c844a830000a080011b0882e484ce0800e1d05a12083740a29ce50000088012084b5c000408005951d9a3c800e0800239133370804208005cb004bc4800a0658f800600ffbb8000e08044590017bc800a080009d080049d063dc90008024958001c080139f003de0800e0803437000a0c80880ce004004a0800557485ea080f608067850008fc802802d83400c6080076d55e018807816a7a80036080051700701480260801541000af080fc04a408002ab0380c048608006f701e748800a6d9d1c00e60801885002ca8803a082671100083480660800e35002838808c08035990041608148080003d046d70806c1daf180018292ed8001e080008b10000c501f35d00320815f3d0009e88030a01068000c080183509adf0808808023950199e08138080006d08d2708018080011518e28080140241d800b8,
  0x7b1998019422b2f004140801933026e28802401bce00108080006102f59080beaa44ec0006043fc80018080050b0083e8802c0803e0500098081600814033001d408038080044f080051b00a2d10016080061f16a28c803808013430023d480220806f9b002070800c0800125967b18802c080af5d00020080240317c8001c0800977024480800870cb5000160803e0f000d7480200319dc004c080009d080041902e825004817c094001208d922f00007880da17d55c04d20800dc906b2e082ea08024d700068c800c080051714e72c800a023820004a37f0cc007235b7380040080327700f3d8809e09a2f4002a080130d003ec880300802d7100c058805e080698900896480080800463008e7c80c60800d69005960803cb9525800360800df300151c800a2d03d8000608065b900030c80080801aab0230a48022080028d018a98802003fcb8002e08000a303f1ec803c0e4c3c001208077ef0005708036,
  0x99dbc04920806dcd0031e080362b7634000208217ed000230800c08062d700d80880300803e4100372880300801c270088e88024158cb0004288d2cc001c220224000c0800e5d0170348066194430005c394aa800180423080054080009d0568a08012080026b064f6480ae338020002e0440ac004a0806bbd000d30802493b04800480544d800060de4e40070044c64008c08012af002ecc802a05af80007624471c0018080082704a42480500820f0b000274802e0af5780044039aa000ca0801ef700416480c016bfe4001e08003fb060210802629bc9c003a08001250f99f0802c0801a69018aa880420f6cdc00de0803e1100084880221f57140008080260b00fa7c800601d8e800780805a110003388006b6a8740012080669b010d78800608001b70800259008fa5004808000a3334c1c8058276a44001a082be790005988100,
  0x100001d6c7980813a02561c00a20bbb28000a021b9400560800a3d00bb58800a5bfbe4003609235800300804219000678807a0801b9d006e5c803a318b40006c1213f80108082277d00022880140800d0f00cdd08108044da00186083fa45000254818a019980002a115dc4001e0807eb90037b0804223472c00141c3c84000a08002bd011a308062080e8010002848028080913300041483a4102b9c006c080a0c900101c8060080d2b30008a4800a14c7a8003808002c514fca8800a080497300ef4c803208000d32d7e408034080f69b00418880a80842d3700052880aa4c336c00a808000c730035c8258080075501fb048024023be40118080037319371c803082401c0030080062b00dc8c802a0800151048ac8800c0802803051c90801a1710c4001c080039700ffe4801a0843717000110801e08000c11acefc803a17d9c00062075bfc002a0a26f80412,
  0x88de3300005080786a2ca0002a08001f31087b48016170b200006139584000e171508002e080067f00567c804a01e358002e0cb91c002624b36000461af58c00180800c0b88d034801e0800ce37a260880b674b1a4000611a8f0000a5d717c01200804fb700063c8272080076102cc38848c088f06f00002081da03c50c00a2080263b005f38803a08016970983948024057624000207c678011a2253040016165168001208097cd005d5480620848fbf0000a0803a080065b073fec800c080293f0dcd3480028527700016081b30d0004bc80362f0cb8000615ce7c0032019c78002408082cf0014008064080672700043880b40197d0004e082103500093c820c4c538c01021815c8004609711c001e0285f000fc08288af0001c88012080021d03db6c802a0800025478b6080020f407c00426f0dd802ec,
  0x1000053671a9c80120803f650233588054080058f005ac080420e939400420e5e78001872cfd8002a0800191011904800e08004d5088aa8800491a5b000184db56000ba084e3af00009c800c64c38c00300631a400d208058c1007e3080506baf70001606c69c003e080036d00528880121e4b1400300740b400f4081b97d000b34800208096d30002188028081152d0004c8805a08002d72d06e4800ea019f8006401bb10007e02c9c4054e4e06080060080b26d0001e88022080040f1ac484803c0830b1d00015c800c08000e5022e6c80327140e0001e080068518eecc80ea746330002a30ce9c00300801a1100cb6c802e080030502ef8082306d9ee000580800d3d1bdbf080320808351000a6c801008044ad00195c808cb37a9c00c00800419011224800a08fac0000813ccd0001643911c0096080155f027df8804a080069d006b1480ba,
  0x80332f002718802aae1f1400120804b07000420800e08069c500e56c801c58f05c005c08049b5031fdc804601f8a800440809ba7003340801c08006830035b8800618ce94001408005bf009e2480420800727057fd083880811b630024c08306080375d028d1c80b408001cd099e64804a1644e80058086f2b9000078809e2912540042d196a80072050b4c00480804d29000a64803c17c53c00fa08055e7001608806c080009d0167d08002020fbc000a080833f0082c8801e080020b01aa5480148ef8dc003408132a1002ba4808ac77748000e0c2234001e081fa870001c080a008006bb731d00808a0802abb0011f4807a08d9e1700003880120872c3d000094813e080113911ec48807208068870087a48012080f0cb000710800c0ac2529000008803a447a2c002a080010f3109b0806208009550a3774801c06039c009e6222e803cca2382001b655766c00c0080002f08008cb069e750154,
  0xd6b08003cb8f1c0003a0bee0c002a0801b5500b5f8803608094e1003dbc801808018c10179ac800c08030d7000dec80ae09cee801041292200318081c14d000cd080b208249d300072c82301a37d4001008024170303e48026070000001c080026b6dd50880020bc224001608017c90011288032cb7934006a74cca0005a45e0ac006c033f240042173d3000060910c7d00003c80a804dab40048080010d3821c4802608002e308003710073b900540804ed7000310805808006170030c080020801a21079ffc80340a4d8bb00000c80080801c1904192c801608077ad0003d88086080e2fd0001ac80ac0802d3b0070bc8446080246b000c38806408142b500192080086507b0002a068ecc00301980bc0028080005308001259fbed501a60800089035800801204c27c0030082b2c00d00800089030c9c816855c3a40038c1b4b400041459a4000205f2d0001c,
  0x1137280010083101b000288803208448eb000224800408043270014ac804a0800683374a5880880802a010ac4e8800e08013f30067cc827c0800ce51240ac8018080275f001e9480240802fdb0215e48082adf5c800b608002dd0110e4817a0802e0d001bc88118080016f00c2e88048080038f0147a8802a0805a8501f614800c0e430c0116080062b12112080f002258001b6072704007c080125f1a55b48042080009d080015b01b0a9001e08017f3020184806684f6900044092fa0f00002880d008000830800101037a89001408006c500f040803403f408002601c3fc00540691c400120ab040003a0800d3d15ee14805408000a311db94803816577c0010081ce40036080ca69000e5880420800ed1114a1480740dab24021c1a903c02463dee78021a7cfb3c00c8085b7ff0000dc807026d99c00e40abb9401885fc7f40070084f7a5000234800e0801c8b0016008006ae9194001e,
  0x68fa00038080046902087081721e8b44012608013bb2676008048080064d078c3080c60800de7002e8c805c1835bc000c5320f4001008013eb004f14804a08012b3009f20804c16b0a80122084405300022c80041bcf84017a50dc78028a0800acf0035d48058121ddc001a080a9fd00205080a80daec000063bea24001808007cf1daf1c800601d16800100601980062062c5c006c423efc00160802221000db0801414f6d800467b111c0032098858001608002ab03a7f4801e08000ef034410803009d0b0004e080033778a80c808c8d5c5c0322082688d0002b8809c0801ca500180081da026574045808006bb02702c802e2800003b74e4080360809bbd0018e480140be7ec003a080065b0504a880060801a05000cb48006080113936c2a0800e02459c001e0b28ed900000880221380cc00200b030c00240e473c0012,
  0xc44c8009a07772402fc03b50403ea080017f47222880820806f85000924802aa1a000001a080078d0d4e0c801e0484d0000a127914000c080033b0536c4804803731400120800cfb00159080e408044a500bd78800e084c975000394802a4e50d8003c08069b300040080120800f25046d3c81fe08030710008e080122307bc000a0abf180014080dd87003980801220e564005e0bbaa000240800fbb4d42588092032a7c01620c851000100801bc50046b0805401c338001e0800e0903c954803c081188d0019d480540ad1e4010a08023c5033ae880e8025968062c08002c500a910800a4ba1f4001e08001c1080051b008341003e083724f0000a4803c0800b110c46648010080100f05100c801e0800449a98b10803c144d9800561eaaec006050fa8c00220cdf98001e481adc00080896bab0000ac80129190d8000408006830198308018,
  0x826ac7000588802c0804c07000e00801e082906b000b9c801247e1e000185a4d900058080013900c9c0801a08014990503e4800a4bbf88000c03ba60000813bf70000c081dab30000c880520800fa310c17c8002082278f000170802208000b30158ac80ce08288c10000b080240a1f1800300801c0900080880240258400042058e1c001e08001df4a24008022081073f0000e480180ffcb4007a08000e924aa18801e67fa5c002a09f4fc900000880a80818eab0005c8811208007d31062fc82e208194e9000090808005a230025c08047e100901881c80a57f8002c08003f506247080b429b258000608007c3001f04804e034e20000404243800320800f671a88a4801008156050012b480020806ff1017e308028b598c0003c028398000e0f98cc0024080001f3956fc80360800abd035308806a080060700c3b48002653f20003c0842ded000278801010a3280098,
  0x21768005c4d82d0002a0800a75015bb4801e01d0e0003a7a82e4000888862c00249ed91c004606d578000e4cdfcc00182fcb6c002a2716780018082403d00008880f6080138701580c846e086d6390001f080a2080044900f6a4801c08012bf332e5c815e0215f8004c34992000067e08c40014081f2af0011e480220808ac700292880320817ca1000e3c800a08001a342a290801a84f92c005808010c90054cc805008011d700df4c80840804c93005b7c8028080ebb7003bc4805c0822237000184807004c26c002c2acd34000617e9a8006405f2500090084e68b000030807e449e5c00120410d00030292890000c080295d007c988044716fb0000a08002e700693c800e080059905f42080fa0800f4d0105fc84b6080006704d58080d41023f800520802b9900f39c836c03062400cc0878467000054800e08000c708000d3121d490028,
  0x8a28c00362e02b000180c55c0005a3055e400240436f400069acc48001c08244f1000300802c0882d9500008880420800b99069f2c800a080f10700075081320831ffd00018c80aa04acd8032e73e954010808000e5355f1480b6a41e800006027ac400ca15fc6000780856cf500003081326263f401144573a4000e0800ac19f4d78804808098290014c880300804a7d0058b8805404a810001608010790dd03480727282e00048037410000e08001af08005ad0176cd00a80d4d5c00d8080146b160b8c801e6632c800540676d00048a15780003a082436b0001748062080061f5c6818803c36871000dc0f4308009008011c3003b2881a452fb90029a08008f94038b48110080103d00290c805208008e918925880080380780028080183b00f2b88014150110001c07b048006c0227a000ae05dd5c016e,
  0x2c2e0003e061bc40006048b6800060797bc002e08009710020d0803e2b41c4002a16d0200012092496f000044804815dcac00e4816d0400ba0876a690000d0813c0800bfb00853880e008001cd0d3a78811e08090310002ac80301bbb5c001e08013450dda60802a49b62405a608012b516da00811a0f5a2400260802659001b80807201c4d4007c08019cf008c7c800e1d2f58000c0801c19031070800608020e3001e8c802208005db0052e0801a08000830653ec801608003010183c0805a0f386400120800137062a48802c367ed0008846de80011c082fa3b000058807839dbe8005808001250526688026066724006c032efc00060c54e800100813c750009d8807a56a29c00100801093006c54807e2939b800740801f1b00f6e080d2030d04000c67b6040042079fa0008e08001eb08002d701f5550008081ce9700011c800c,
  0x7bd740038a1021c00060a14cf300000880ae080221b003cac82aa724db8000e20977c006008129d3000e9c809402a564002443398c00060801b3b0655e08054080152502a9788092080164500ed948072138470013202899c005a180f3800360809deb000efc80dc0805b970003e4802401a4b400d4080322900924481960800bc3083778808c0800b51001d80806605dfd4000a0800191051ea080188172300032082422d00019c800413d70c003608c838000c032580010e080100302ed1c801408054f7001334800602a2b0004008003d1017f10803008001c1044b50806201d54c002a135338005a0801a170f6bb4813c13427400a203f8b80108025ed800c604a88c02720801543000e0880fa080006d08000e505bd05001a0808369003ce080220804ed100b28c802a08001cf087708808608150f100207480a00889b2d0000848150073cbc001e,
  0x80187118c474805001bfac010205f50000820e3184003c08003130128f48018c8a51c001ed0cd2800c8028ec800d6082341d000b4c84a008004cf0040dc8082c928c800140801087001190804c0801e71007938807a0800c910020e48004039edc00120805975005d18805a01fb8400320810391005ba08006081ba7f00013c809c080a7ed002ac4804227c1a80016080a493003c6c800c081ce7f000ef4802c091732500002c81f803ac24013e0800557003250803c080094d0022d8803428c110000c080015d076c98808c66f640001c0841fcf000198801a08024f7002efc80181ab09c000a08004a30fbd30804827ac80018203c80c0030062d64001808356c0030080668b01eb2c80160803b2d024960832a0c3da4015203d0b80004371fa0009601cc5c000601b82800300fba48001e24719400fc097dc40138,
  0x8001f708006550125a1006c080a60d001518800ea7fe1c00100801087012e948002020f1800280800167425bc88024048e10007808000df483c0080540f9dc800380806ff7003f588034a075800036446d9c00621e12b000c408004b100d938811a080009708002570ccb65011c39abdc00900800f0d010e7480160801ad5004fb08180082f0a5000450813e08010b102648481ce081eb29001758823a0e48dc003808009250084bc803c03be340052031d880002080ff5b00046480120698b000240803d3f001a48800c080033b00ccb0804676aa0c00260d1f180036080016719b68c803aae8aa8010808007ed003f18826a08003470e01fc8098661ae401720810c8700234080180b8f5000020916f4008a022748005401e7f0002e7934c4001a08008150182c081300f31e000860803401025034801e082071d0010a88030028988005a0800133a273e48070,
  0x52fddc00025261c800240804a4101372080180d2d10000a06186c0330c098dc0060080099b0737ac8068086197b00011c802e8f2830004202457c003203842800285696b8005c28c1e0002a03b3a4001c04230c00260821419000988808a0914fc002a08000a308cd208036080094d007a7480cc080143325feec801603aa70002a0809e2d0006e4803e080045d08004e1005fe10036203ccc00185abd2c0052051ba0002c08055b700711880060bd019b000004805408005510984bc801815cb4400c0085a2d100005c804004a904006e08097eb00045880720bac64051c01ee9c01f80b635c0022022848003e080050900e95c801823618c003602d3e00070029f40002a0800065080013704a005002413d91c009c0806a2b00039c80f0c34284004208003fd7db6f8805a0801c2d0d1f4c80f805af040022,
  0x8000a301ad30809808000299ec48080f4165a9800501e032801b008066e3000488829804f3c80042b05c5c00120e5140005a080327b000b1c800e0816a2300049080c00461f000040800b03027288801458b640003c1de0b80042292234001c065514002ab237b8002c087284d000020802a09e804018409e4cc01dc6a6ebc003a08031db0124988098b0e17800ba07441401183839ac002a0975f0008a08001251537a481a409089b900003c81626dc05001820800083076e94800c08001b1038f0c800607e7d800220fc54c00380e5e140004080127937821c801a080020b00f338807e0800c413e5ab4804e02b12000060800d3d00af84805a19882001920802b99000dac8022080007f02845882c408697ab000150815c0273a8002001c6280042147b14004008002cfa7948480b00ce42c0034,
  0x19272c049808053e9001614815e080009502039080040800a6300ac38800e080b7ef00098c80f608044fb022820804208003df2236f4803a036168004808008333249a8802c08010931ed6c0800c080004f04e688807c080080fd65bd080300800a2106e3d0805608012af2c40748034080455303438c801e0803145008700803208001d30086ec802a080ddc500021881360800e3b2e83548096091a1000c8080012509fbe081360886a4017a86c7c0005008029e90060e0805803375000a40828a5700024880fa0805b19004d6483da08011c5000f808024080795700a268806a43adb4003608001cf00e0b880180803c5b005d7880720a90bc003e082b35d000b08804035ce08004a089bc4002a27c50000220811ba50024b480b00800e8f0143e4804e08810070000408006296914000a0800f0703c8a0801e5d01d4001a0800d0312073080420802ff9000974801e0833edd00005080cc2e53c800760fe4cc001e,
  0x847c68037433a58000a0080017b08003e503a7410206080bb9d00084480160836df700013880540235200068057e30024a08001d30bcfc4800e08001192e1f20802e188e1400c808383890001b4803c08000c108003d702c62d00520800d8d00df98800c8775c00032081b6dd0001c48064080013d02d89480620803761000eb0801c0800071023bc880ba080305909093c800e08023bf000bc880069fc0dc001c080491f00153c8024080017b08002a1009f55002a261a3800aa080477d02cf7485a4080010763fabc811c2110f40156690b6800780820b910004d880160c8c34003012c3fc00360800125018b408018086492b00003080360800a7527f75c803807aedc00060801f99057b188028080032b00a608805a02f8bc0012021a80004ed5d7ac0030266ba4002c086340300025c804c083e7cb00006c802c08005e7403da480be01c8c00002080068501c774800408009d9002de481bc55ffd40150,
  0x4789dc001c08007ed64f41c800c0809acf003ce4801208000e30ad640804e120174001856dd8c006e42b618000601d0ec003a080611b000408800c08000e508003df034081003e0803aa90022348070080c88d000cb4801a082d865000230803a0800745004104809c08036e90004a480080875fc016608002e744e5a882521394f402c41cc49401920249d802160895d730000cc80920800517017de8807e68f7f400169a8f60000803a7f000840800bdd003ed8800c0805f77000fb0801087ad700002080f19300011c804e080155f0229708012459dfc0016080007108002230880e100140805eaf00db8880400800b9b002118800808006074b09c880fc0800d3d6454708006080f8cb0004c480461800005554c58801e080017f0800397015d7500260805213006bf0800603bad4006a0e2b3000140d0ef8002a0c4c851000004803c080aa6b00893c802e0e1ae0000602dbac0074080091d003b248082,
  0x800859d89494804e083b839000098800a242394001208005bf10be40800c38ea58001e9138fc01fe08028bd0bbd10803c023e08005670324c0042025f78000a08f57d70000248080080e45500103480ee08008f9036498821208012292712bc831647be1800a4213340006a080541900b70c806e0802a9d003a70806c089576100003880180802abb021ec880660802f09000914801003663c00660826f51000210801a085817b00007c80280b8f2c002c08007eb6e141c80520800101053130c02c080e6950018e8809a080028300bdb4806208000f1328700802208000e900f2ac8008041a74002a175978000a04ef9c0056057d280028282198011a0808aa3000bdc8008081533500017c825c0800a6300167480a8027e1c019abd7e6801500e5c2803c608034af00164c8012083307d000338804e17a32c001e080017b5bd1a0801610a28c001e08011a12212988002,
  0x8005152646d4801615e58000a8080f425001ef08230080faed0007d080b808001b110ede0801408002a50800655006b1901a203c33c00de08007db00835882d608001910b564482160800f5907dca08024080058f022308805c0279a0001e08079070056fc800a7482f0000808001c9032f00802a0801ba700bbdc8006d79960006404ae68000208022e112e47c80120800d21005cb0800a083c3d30001148006080103901ef90800e075a9c00722a0a10009c2b56e8004802375800360803607001154808a462b18001c83bcb0000e0800f4d000efc80220801faf00189080d2080015108003590192850146d59b80004607752c005608017410017488012d52bc4000c0800c830027ec8048082bccf0002d480b41cab6403280804e5f0003fc801811e9a4004408aba9100002c806c412724014e357858011c080f74f0027e081968e89b400380805a9d00853480160fea780002,
  0x80a6c9004110806c080151f022a88802608003138a598481682e5a0c004c16203c0294080111501baa48108212d6c0386062f20000c025718002423e6c0001e085bc190002cc802208027950249c080020ecd2c00549275ec00285a2b14000208011a10017c0802208002930306848024ab0d7400141168f4000448f444002c09f91401082e1dbc00120804c5703ad6880820888f2d00003c805c0800577002d34807008098290032ac8108080021d0a15148270080236b01b2f480f843b3f4017e08016e500678080140802f81062e488016080010f063ffc800883e95403c008009590044ec8012080017f01b78880160800f47003d1480380804e8b02fbb480220802fcf00064880b02ebea80082083773b00024c802a08020ab000d20801405f0c80036080f5350001fc80100849ab300003c80180800a9f0028a4804208000a3080010f0270d9001e309c2400a808016090840cc8020,
  0x341294004608002e70800611008461003007bc00004808005d500b5b0802a3caf5c001a05dcc8003a08000b30800259057e1d003c23598c000e08001071358208024bfcd9800282be078011c08043c70006b0828c0800dd3002bf88056080416b00904c801e08003b300bbd0800a080221b00a5b4806e0800abd68b0a0801c04ab980092123514022201ce8002e8080042530829081200828c6f0000708034082642f000768800e04e22c00220818abb0003d880420800c8367a0c4802a0800c9515dbf0803619bad4003008135d700033c801e1c6f6800b608002bd08006b90086b500424bf398001c08006f113986080180801c4503e25080480800943001aa080380505f00016080064101d004803808060bb01073c80400be7f4005608000c102f498801608026ef00f4ec802a080f07900529880200801e7101a198801c0800277007a10804832016000ba080032900495c802a080215f0023e8805c08036230010a08058,
  0x8000e3080010f015ff501f608036f706a5c080120c9b1c00260808dcb000fd0804c2d082800ce37148c005808016eb031adc8032819f080064367440002c0803a150046a8804c08002a5016ef0802a08016f9005f64802a369a68020608056ff01048c8052cae3780044080cec90007d080a801972003ca02bbb400420816c490003188008080016f00b9688084507d9001780800af3547e00809e0cf2b4001808018f5002584800cb6d2cc0010081a61d00120c80020252f8001c08003fd04db20802a081e7930002dc80c81ead2c000a080fcc5000558801213b654000c085b909000114808a0800277096438807a080365900091c8030049b4c002a0800c8301c6d0815008011150010f080f408040bd0058c881ca01c9e40028080ae7100378c80320224200090080017508005b3012dc102ee0f5c54025608b36ef00001880420700ec000e219a880064080031d028fb08032,
  0x8083ed002814809808051f7009094815017a2a4006a3a831802e208004433e96ac80300402cc00120802197002af0808408002830800337015019002c0800ae7b3c2308024086194b000028804e0c7fcfb0000048036022460001e30a5f40052080269f0e418080e008005d5006140802a08f2e33000014803a04894800322747d4003603af1800100800bb903f888804a04b1dc003a0808003010e008014b88aa8003c080023908002d70437610034737a48006e14e18400840fb8f400364efc9800060802d6500604c807c0a1ba4003240034000a208004b104c3c48202080018d09415880603bb0c80048080af33000a088050043b28001e0351bc0010080024b00d4648096080046916338080aa2b4b4c02340806d2500077c83ac0803c2904551c802608009e30024e0800c05e138001201a0a4001c07448400c048a7c40116080011907ab00802a,
  0x8001d3009678803c21f93000140800fd333b96880b408005d100b36080300800e3500548082c80824fd30000f0804893822000061facdc000208005ab114950800408003cb3d549880600800d0103d8d8801e019dac0086d0ab400022080460902084480060976b00050321b50001c087a929000048802608000df024004800c0806a3d001714801208006230800757002d51007227fcc400126acdd8005a6e3edc00640a549a700000c802a080fc9b000558815c080310302af0081220bcdd23000004808a0803c4300066881ae0828ec700021c822a01a588016201fc24029a048200001c089d2230000488024dbac80000e08082df000fd48034080a0ab0014c4803c0810e6500138c800808001013dc2ec80120804dc9000370803405cfb800800801cf30098a8800408a3993000060807e0801f6712e88c8096070698005c024800001c08199af0007f880140800443005e6082aa0bb8fc00a8,
  0xb7468001225b54c003c08000e5cb0cf4803c0460ec00022c0db0004602fb7400560801ac9004da8800a085468500003c8018080234502b074803608004cf00adb8800201b13400220800a93027c00820614e4cc000c08039250298fc801c037524003c08002393bef748020022634001e6ecb30002208015c5005574802065a0a4000aabd8a80002c54e2400480811fdd00220c812a08052a500f7b080e601e10c003a0800a1300e5b080120329f40006080056510704080060265d40036072cd8008a027ec400e40803ed7000f3c801e08006d303b3d0802605460400420801ff301f520807601cb54000271a5b0006c0800b7b004ef880a008038dd0210d8807a08051350004fc81440d841c0112089f97d000018802018fed800101232e800621a2474000c100002942007c803c08fa4f300001480a808007e14352e482e6,
  0x80102b054c1881220801bbf0105f480f4027474001408107650057ec8150080819b01241c803003004c00220800bdd0068d08026080017b08001e70de83d005208024dd0affe0800208298df00028c804606d950004e081a53f0010148116080a22f003818803a080010708001a308b3a50066080025700d0988026798e2c00224934b800240847a1700015080962b7fac001e0671e8002c0d15f00232080029500c89481b6080032921126082d8223a30007c0345d800262844ec00580879c030000b4802a4e8cb8003e0803b810005fc803c0800b471cdc9c801c080025f0665ac80060816f37000f3080060802b31000954803c02922c004a02a998018c40ae400102107324006c08001af00cb5c801253a2c00010348de0001e23fcf400d212dd400074080c9af002fa880580801f9702cd48868c080042d068770801e5abb540022a923f0001808019fd0031e0800c,
  0x80017b04c644805408002a100aa4c801803cbac008c0212a4000608005db079600806008002dd0445c080305045200034066fa8006291ee8c01d8080edf5000d5c81b80801fff010f54800a08000a391cf808014118d4800300e0e7800f408000c51d4b708044080065316145880360800be10b4f44805e20f8200002080297509e3a48004080007f080021d05e6a500080c499c0016022638001417e19000220428dc004215f31802304aa6e80060055f280058291d980048b634d8000c100001d498150801a0801b650068bc81f828939c01c227a47802044163000016155d24009806230c0088080011572b97c8006080051b03dcc8805a080824300023480066c54a8003649effc006e0801693008f80801e1576fc0094021c240012080021d1308a880140f45b0003408252950004c883a408b0dd9000020813c,
  0x213450001e1b240c004808008510061d4801a080efc5000310807e2cc9e40172154710020cd1a3c800046509d000080803029002120803c02f3c8005a081c1710008d4800c5fe8f40024385bac001e0801b73032d88807226faf4004808001b1455cfc80220801a7d04d8e0800eae929c003a0f1b30002c0800bdd1de178801e9563b4047a080058fa83c98803a06e27401080806c55000984801208166850001e080021cec8c0028080051b004a64801408254e900009480660802333001e6880100804c67008c28800c080543702b2608012080631d0008ac801e080028711cc40800c0809215005478808430612000060800ad906eab480d401ab7c043002139c000e01c630003608296ed0009448006063608000c5db420001ca42308005a071a6c0024024bac001e216270004401a90800100910f330000188426,
  0x833ebf00010480782e2aac002a48dbe800fc080044f05b550826813dd0001d608004a92abe6c81b00800a63002494819808191d700071c8012081c9c7000160804808019450455b0801605d15c001e81feb800783438d80042080022d78b994803c02973c008408000df080011b297a5d001e01dad801b23aff54002805eb24004e0803d73002448808c07e2900034653208002408001370947a080020801ca5166d9c800a029b9800986d51e8002e03609c03926f5ea801dab8b3bc0010d3457400260be148000c08015110a4f2080120809eb30001ac80340801763026e8c80720cc2d0001e080501b0004a4801a0803661006580808a28e28400242bab0c0060081963d0002fc80be29bfc800b408046f9003a808144080263f00850880240800685175ad081140800269a4c568800e02896400120800409b5a9d880580a9b780294,
  0x8043f903c4108070073fb0013402cd0803c00800dc704adf88052081452b0005c4806008000c7080011b07311d0006075888003807ed88005208011a5055e6c80d80d5dec0020073b2c00180f50a4001e04c3b8001e11251c001008006850086c4800ed99930006a0801d4102448c80140801da50806ec800a0800065090240801e0211ec001e08096e50038b8802608056e7003cd4801608046c700b8b0803c080066502cbc88248080107b001c888040080020905680880b4116a60007ea756bc0006084620100007880182c23f800e0081313b0022588400084f51d000288800c0800053080006504c5f1001e08036370015b4801833270c001a08044170004308018080014b08002a100c101002e0b4e7c000808000df0800233056cb500b40dff6400ac08766f9000024802418036c00540800581007fa4800e0925a530000388018a5a388001c0800347b3d4e0801e08046e504a0c480621498a0002a,
  0x294528002c01d4e00088080006d08000c70b26b1005008016f9000d7085ac01d81801928dd8c400100801e07001af4800c080006d02994c8012080064103b808803008009ef0e3658803c080002f080008305dcc100020800cfb09bbf48018080080f09d49c803008356c3000044803c38371c002a019a20002e02bc8c001208008f900f36080728ecaac00060800edb00b490800608001df04908c803832e0c400180800ceb0038fc80420f80c0000a189cb4022a08001a5077428823e08008e9bcb97481dc080092b0070c48136080eee10002b880440865099000070801208002dd0286cc80a0080181300459c80200dab3c010003ea3c002a5b240800c00b28a800261d8e2c00641280040012669d8000ba3fa614003601f6e0002a01babc000808002d701af3c80160811989001ef080080800065080064d0284010006cb9a340006080af27000cf8803662624c03c6,
  0x4f8f0003c0811d770009188102080147106ff0c801e0800ab51099c883720809de700348c801a08003f50391c080047c0f08003227517400600801db30c38d4804eacc6e801c60bada40198081d0f90001a480360800125016fb08030080075100acb080560ed8ec006005653c00360477c8000c08000bf08000e3028781000c08016a90724588012091d56f000014802a2bb3b00096080903100290c805807ef54004e08088fd000df8810e0800347c4644c84320818467001c688020080634f000428802e08006df1f59b480680803d1f008dc4801805dae400781561e4000c09eb537000014801c083e30900009c800230e3c800b408048ef011030802a083434900020c80120815f7f0000c8806c08786002140802abb009768800e65bed4001e0b7ce0002e043a940044161594006a654048005008401fb000518804047c658000e080509f00055c801c0800199009204801e,
  0x8003d1017a7880a208017b903cfe4803c1934dc00261bb4e0000609ec2c0028080f67f00305480200801f010033f481480b9acc0110080017b00a21c8046019de8007208050b7000ad480260644680006084e60700023c80361386e0001c272ec8006e0feca4016c080028d03012c800806d93c0066087f880012080026b0148e4801e1ef6380064178890005008019b10096108042039d2401000800c41029a6c81e049c23c0150080089b005d0c8338041b1c00540818a4900257c80600802beb092b4c803a08021fb0146a0801208051170003fc802a08003f10057d8803c09d2f000380801997005d40800a0800fd1007ee4800e3857b0004617e1940044080a88f000b2c806c08011fb02110c80ba08026350015b0806c03023801c0082b939000348803e080112705ad648042109f1800cc125140003a783444017c31b1f40022,
  0x800c5b0334c8800c08553ab00009080500204b000a8080015d00d660808a08001df080051b01266502d6cf6c200006084e1df0000dc80660506c8003c0209b0002a080a13500298c803a4521d8002a0814ac10001448056081c6bb00057880f40ca0e00242080188f1a9c84811e0800313080033700876100181eddd000a80802027001c2080ccb593f800060800527a8447c8012080bb970058f88050a3a198007c08006f7c3204080260803d7300062c8046021228003201df9c001c254634000c6dce3c00662d90180050080101f0046b880100800161015c788048080314300a1b880080df9780004176b80005a077ab4003e08000ef48edd081000810bf5000c3081a608051d3023a1c81020800ae701900080c609eaf400100800e2f6db33c80140800a21d2113c8114082e2590001cc800a08021d714505080123862bc007208165b9002b688044080030100a0a080cc080ed55000da882b0,
  0x8020e7051948804a7ec1fc001008006230d926c867a74acb0001c08a11fb0000788032081add700026c801204c3f0006a3662640026038e70000a0c9aec009e080149f1c0700813e082137900031c804c08133cd0000cc801a080028100980880760805cbd015b4c802a3ee15800140800a1f4754f0801c081016b00085880360800347d980fc80200800a5700facc80c4080001f080006d35361d00480805683007c4480a20389d0004e58511400420800773008490804aa70fa4005a0a08ec5000008801e0d8ddc009c080007108003fd033eed00660801aad008138815612372400e413b60400520800ed1015990801e088fdaf00005481a608001cf00c11880280d83180072080a099002c1c802415ac7400144b3404007e092f13f000028800408022750189608090080003511130083ae08000e302f10c819a179b70003a080709100069c800608145c9000210801245479400080805e7500049c800a,
  0x80093501cbc080744e41f800ae19ec440016080085f00339080121ae7c400180b5d64004e2fa120007a393394003a08033d30124f8808a206b8c00427057e0006008008297cea20810408a43bf000028807c080058100ada0802c75732800ba0252f400ba08001c900a5a08004052398001208016d300c87c800243ecd0006404d598012008000c108001cd01b7f9017c0800419080050b00bf3101aa08000954d837c83e261630800420f4224000c93eb44000e0804357015ee08006080004303bdbc800a02a6c000c8080142f02f530800a0238d4002002557400820800493781698804807d5980078647688007808007b51021c8804408005cb0057e080100207c000b611ebbc000a12bc400032080650b00709480dc08002d7005a3c8014038d4c008a2d4ca8000c085b613000050803a839fac001e0800ffd4f99208024,
  0x800137047000804c028de80054aa9dc00042021e94003013b69c006e0801ee30c7d0081361be2bc068008ca8cb00004c80be0800557062148803e01977400460800e174bdb90809e4edf9c001227871000223c59ac0024080230b0caf44802c081e4250002d480062227c0002a049cc4008e58e570001eb7fe34007e08005cf168f78806c2325c0008c0800a930061188144322de00082080085d31eb0480082100d400b4078dac000405c43c00060800595031650806e0800f4f01223c8052080136d0096908044225f38002a08077a7000d3c806c2aee3c03840362cc0264080336b01a4448034080dbad0071f4800617e6980054080fe7b001890808a06bb2c002406011400540800bb76e144480300800a39090dbc80020afc07500000880283514080096080008b12a704802608000fb2f7ec0819e0531dc0022,
  0xd72f400e2c2d7f801d60800d87032ddc817a140978028808015b52677a881c208003290066bc80de5009c8000a0800c2501c5cc8006080040707aa78803e06011c007608019c7002340802a0800305045f9c804811700c0012468a98000e021e74001e080e7550001a0803a080020b00a50c801408017c9003434800c0800cc70294948022081a681000ee880066a25dc00720800125080041b00e239002c0f24a001cc0818edb0002b880a8081719d00043880f008127f7002c8880de089e68900009c813265f598002a3ec75400360d38480152089dd8f00005c80fa08004e100afe0834a08153e50019048054080138b016dfc80480803b9b00139c80220800c6100bb508030080109d01f23080020805d5b001dbc80180800025074c3c802808136f900093c80980860fe30001048004080011b09435c8014080959f0002fc805a08053150022b8807e61277c002a930598003a0443040020080396b00124c802a,
  0x80921500074c80542c79ec014802fb5c006c127f2c00369e5e0001d411dd98005008007db03a2c8801208134270020cc808808009f5022d7c803cc473340026036940001208019b11d1dfc8034080013300dadc802a0807fb50007e080ea08001cf06efac803808128cb00070480cc0817b0f00068c80d23a636000360865cdd0000a48088345cfc00200803f0d00e3e4802810000430c1e6c80120800b9300141081e2080abfb0026848322080006b0800305048799009209c32c000408025cd00224480247281e4000670c7e8001889daf8001a0932e40040080cdc100096c80540800d8d02ffc4801403e9ec0010081426100042c803e03243800ac08016f9033000804408001bb080037301d0d9006c080037708004a3006fa100ba51b09c014e1577d000140818c7f000e48809a08234b30003cc802a08aa88b00006080683c60b0003c02fe48000cc0698000220a137c00e0,
  0x803c1101aacc801401c91c0046080004f0570308188068000009ca1b3a800ca207ccc008a08002810065a0801884fc90004842ed600006051b1c0014080c6f1000154801624e700001a0404cc007e49987000a6080003d1e1dc4809642f3d8003c0800ec30569a0804e13dd240090080020901245c8048080025104be048012081646b00213081a003c070005292511c0068a95eb401f008000ad08000b5d28cdd006808130af00031c807c019a04003861e244000a0849ff900003080920867adb0000dc801c097aefb000024805a0803ed7000480807e01d2bc00c8080012502c8cc8118080a76b000f6c828808047cb0003e480080dec4c007c080038b5b17fc802601a5a000169462b4001408004556e9c3c800a08c5bbd000048802c89ec6000fa08455d50000e48078080538f030f24804a080084100edc880d21caaf40132080026b03fe2080d2,
  0x37a0803640f552000f00806ae700a800803e13a6e4000a0800f5311c9d080540a08a8003808154090028b880640922b0004482397800100bbcc8001408001f7012bc0800a8419a400981cdbe400a008008c3003f84801218cfd800d2080009515de248020080e89300026c80341c9f5c0014080187f00721c804e1d2018001808002a102999880542f5c9002160c9c24700000481380a0b64037e1957e8011a084805f0000648012099f400070080fa6d0014a080141a4a7800220800e27002bec80240e72ac006e08007bb01c430801c0806dcf000eb8803e05a3ac000a08001a3009df8806207b2a400820804f1901a4c080487b0390002a022aac005a0808bfd0001988042080976f005afc800c090730300003c80480a85f5900000c80b40802f4d0012e4801a084be0000408df43b000018803c1bfea0002a08040f700447c8024,
  0x8007577f689c80620804ee9008e3080125a3e2c003608ca93d000020803a08002d70070bc800c1ba5cc000808035650006a4800a08001af04083080324b268400c00800f59001c24811e085017f00003080600817207000e70801405f85800c408001b7080047f009f610018080183b082890805408000c502d19880560deaf4004c08f28c004a08ca32700007081968fc76c00180800bb700228c80261c652800060802db3004f94829445319c01c6475b7800840c0c000146271ab403dc160374002410941c001817d18c00020874e9f00014080180c68300012080d4a500079c8010081fbeb0001d480020800871003db880340801b5500ed608098496b7000180800abd00c700806a0801e1300ff2480080840a2700004480c4080c9af000f0c80fc08000a7080017b1b8e75002008168cb0014d4800a09a0c800328d9844007e384268015a0921b40290081eeef00008c8036,
  0x80009d0800287032fb9002a4ac52c006c08143230002ac800e7cb88000840805cbf0120288058080894500244880500806cc70005388070038e08015e08036bb00298481ae08005e700beb0816402e388001c01a610001e05e23c0014690e6c00480800b1b0cfb5c8022081b0250000d880140800209080049d0145d1001008002b373bdb0801e08da2d900003c80120803acd0079b0808c1ed88800240801231006eb0801e083334f00009480180476ec004608001bb00a6f8809c080024b0732c0859a08067810133148098080060d12ed8c800a374e9800180834231000288805008292330000588130086b08027008088930004c88084080033d005b50801a01d27c008a0801ad71248e880060800e17002cb4801817e11400340f2454000208f5eff000040801c080121f2fa82880020958cc0058da505c003010794c003e0867535000028800a56facc005c56862403ae57835002ce,
  0xcf2e4800540800119080036d026bd1006008054c5001f9082b2080050b00ae74808408ea07100002c80a0080013701641c803e033bc80088032a7800122ab75400180720b40012080363500a5008030b935e0002008009430173e0806407348800c004edc8004e08016eb00fd5c847c081e8bd001754803408001611c82ac804a063958004008001df02da68801e03a404001a08670fd0000388012a061cc00160707e800920800049a801c4800a103a1001100802a83012cd0805a7e33ec002e0839c730007208038080ab01000f10805e08001190800481020d8502222cb1700032082b189000574803008180e5000374806606aa6000940b1d98000819a57800521737e40032084cf6f0001a080660803a67000754801c08000171ef9cc8002080063d0261b8801208003f1344264800a080b7a9002a60803c08019a9003a08800812810804c60803581029ab480320a88fc70000088010,
  0x8006850a6b6c8032080043f00ece0803023b4800060080035b0ce24080600802d1f0578008018080050b0ccad0802e0800a850f945c81b002da5c05b403f7f40154080089b002ebc80300c2754001209e58000b650233c000c0800c110112dc80a6099e10002c2f1718003408000530800517068fd100f80800071383000801634cf14001a088318b0000a080360806cb3009104801808af2b3000044800c08007ed1c3cac803019b05c007e0806bdb00e1d080300a7450000a0ce55c0002080006506dc58806c0916ccf0000408016080510b00a61480d208033c100f75080564815d4025008046c9000a74809608019ab0c1d28810434cbb00012192e5400220746b80012084042d0002f4800c080007f04a16c80d8080163d08837482004b6d0401b60800a7b05249081de08007552081c4803801ed6c0010080044900459c802ab20830003802cc200040457da00044,
  0x80051b03df848006081a305000218802208025270070ec80d4335be400fc8b8fa401ae034848013408002ab011f8080340a6ff8001a2a6fa4004808460450001f4802a080378d072400808a1cea94004e05c7d0017208005f3033564800259db48001eb1de74006c2631d4001692c868006c080127d009990802ad5f0fc006297e928002208016d90042fc8012081f745000a508002080057701a0848076080009508000e306c2a1001e0801c3300a10480306cbe1400660910c800b607c0cc007e0a01f0037e080015b0516c4835808000650538d48056036938006015c72800166c0d14003e0801459001b508010080026907c65080300805b4b01d910802438f9e800300820197000d688024020e2000060cf3cc003008001390800427015535004e0801f011173a8805a0f828c00860801a2f0008a8803009e888000a080002b5f6f648030,
  0x1aeb9401004b75e400440800d8d04b4048040080565f003834804408000ef080017b02966d0072080258d00a570803015ef30001c089e680062aa04a4004c0802f27008ae480121fdf28001208030290052bc80265349c8011e08d28590000848036080083f42d6e080140801645005e18801e080045d3bddac855e0801c73049b8082fa0800b115a811c801c08005fbc8db0480080800e6b029644802208049e10063008012151af4001ea66560004e0800d8b1b3b7c805a08037f10121b080bc184ce8002a0806443000bcc8034379c5c0048b02eb4001815405c00360807a9b00f5d080260804f19002b0c80360801ce1008d9880360804d59001a9c8046081909f000240801e0865fb90000cc80a20801091151bc0802a0800a6f10c7f483e4082458900044480140802287002a7c8004aa25fc003e08123dd0026a8801c0802273036e40802a08126ef0001d480360800029080002b05a901000696a41c0086080259d01e9c8805a,
  0x8180bb0009e0804e51e23c002416854400060800095080011b02dc110060087e041000050805208004bd00bbec805008001150811cc804608001750098a0800608052eb02477480ea08024af001f808084080d5df007998810a080253104919c819e01d378019804c89801ae08043c70063cc80ecb9f02c00780800f4d08d83c809a0800821721ce080300bacc0006c0800b290025388066080e22b00012c80a403858400d88c899400549eedcc0012080050b4432788124c692700036080696500ff6c800608dd395000018805008079070002d880220bd7bc0018084df39000084806030ecdc000208027b30440c0805808000a708002f50355b100369e44ec02400802e790060b4800cc0ecac00320801807000a2880540804223008680800611f314002808005d50039e483f205c440029e08028bd03071480262311e8004c0800a610706e0802603ca0c001e19f838002808000670905588002,
  0x8270bb00010880240801ec5019c20802c08001fd2e3d1880280800283c15708801a08a89110000748064518a5400bc527c2402f87d21f40008080652100053c8022080090700df80801806b730002013bd70000412e688003608107db00105c800c08011590114cc802c080038f046f4c8022080fb7d00091880c20c82840034081b21100087c806e0876a0001e0800be908f7bc80a008082d500045c80440903cff00004c81367ab05002400800aab00add0805a06585c01b23bd8d801960839d5d0001ec81ec08000490a3f5c800220cd10004e082b5550001548018080002b20bd248012a12960004604d91c00120801bef13d0d0800e08542dd0000c4801c082dac90008dc80200805399000fac801808011270192d480040800acf02694c80780800e75516b04802004431402bc0800eb7014ebc829a0802b6f001158810e36ac2c002a080244301a358804408401c5000410808e0801c09001404816a,
  0x5ebd80102080e72f0056048102100001f7acf408056570c1c002e2702b800b40800dfd3b8cb082b4042d58039a080904300053480b003aa0c0052033330003c08005a710af88808c080279b000620807608000470688bc801228fc50005408023450230e88008080035b4ca248802a080a10f00058480060802a650005d8807ebb5e0c00040243cc0002191f90003a083f3d90002048054d2a044003e08327d3000068814408007f700be70811218644401220801139277c1880ac5e3110003c0813ccd00157881020800ae702388c81ac0b75d402d006070c00540a8094002e08000a3a14618801808001a30ae3d8802408091f1004ce08072081df1d000bc4801a0912a77000028801c08064db00543080a208c6a8b00003c806e037cd00018081000100458080240803ed7000758801c080048b074a00800e0800a5700699480de080009705d08881da08298730004fc819e08b1080088,
  0x18ecac00260800c83141b78801c08a2a000a40340b800066e1fa4003034c364006a083816b0000d8803047a348004239e0dc0054080c1ff000c848012ceab5800083e6b180034080470f01833080aa0803c170021d480041e167400ec07e3ec006c3a8f44000a0807a4b009d5081ce08007ed010f2c802a08006650040e08050085467f00010080e40801feb0078c88064085a0070000f080c23775ac0006031420006c0800ed13732e88054080408701bfe08024ad0e480006091f45f0000348006080005905a500800c6ad2880024d2cfa0001e080114700c49481320801327001a0084a2080004903e5bc802608005d504af50804894e9e00052576c84001a080040700ec08800608058d3000e0c801c62f5bc0026080a7ed006ec8802a0800aed02668480e20309600006080755f000fcc80080649f4001608000672822588056081013b0020448052,
  0x8005cb005f6480180b529c002c0808c270004b4802a0800ceb0150e08004080285b002f28801808219790011b8806e0800de54107ec803c085c0e300002c805208000b50a89308020185bd0004c0d5e88000208173f3000adc800421cd74001a0e0b28001c0800c73040260810a08007cd003544872008003b901bc1c81860e6f8000c40805db900220880720801df9006aec8006216dc800125fbe9c001e080512301a8088002080074f004f348088080017b013614801446678400220342780032463fe40004080ddfb004c5c800208033670193488048d93ec8000a8453c4005a0808351000660800c080169f002028809c0800a8b8abf10800c027a98001208000c115354c804e080060d2d05e88072071cc40012345b70003001af700066bd30e4003e0abf8c50000088046080074b02a29480240800bc3015594802c08028030355cc83ee080082971fb8082fa080a3310029f48054,
  0x80060d015ec4800e06f4d8006408003d10ce1f08048080109d1cb7e0801e0800e9504167c805a0800685006450805c0807d77000bd8801605868c011415e85c00200891bc001e10cc58001e17b84c003a7665d8011c080194500110080060800329072d94804008001fd0ceeec800e054ed800160800905009d44801839d89c008c0950b4001ed37a68000a04eccc018008007eb3a51bc8002080065b0046f0800a4f3d6401b020e6a403840804799000b4c83e4080003d4797cc802408000470337ec802c080099b2b6004801e080189b1149b0801802824000480800305089a70801208fddc005a0801b23044d2880160824ddf00087c8032080280d0031a8801e02de14000a080bd610028688014080b281002870806409c198004a0d49fc005410a58400660547000060080025f01edc0803008001071debe0802a080187f11786c800a0803bff001068801e,
  0x8004270323e8802a0241d400c80800b9b018c4c8358051dd400540608f400320802fa50022588064080010f2be7808032481c1c000602d290003c08075d900059880180edec8007808065e3000308807608b63ed00003c8066b064c00042092aec5000024800e080179f0014e081380e03900076085fc4b00009c801e040068002003032800240830547000500801e08001d354dc9c80640800493003264802a0802f7d02074880b6085a4fd00002c8028080908b003c0c826a080035501627880447f5cb000460800265193e6c823aa6f1d0001e088c8c900003c804e0801bf7000b588020080032b722018801c0804de100da4080b60f076c00ca77dcc000d40816c990007788184080796900093080bc08010e7008ea88016551dcc00560910400054c216e8000c080043f15ea8080b4080004f06a64880100800fe904c15880f2080b7d30014bc807e08016a9069e78847ea5651c0024,
  0x9e21700140080017b09d6d081ba0c56ac004e047340001e080086923361c804808001a504c374802a0c5e2000f60800ab50dac3480323fe110001608701f90001a4802009796c002803f7a400440804ac302eb94801e0803ebd00073081980f0d600414057f68004e0800823021e6c803408215f5000084801e1362d800060638ac000608095e300d920801a69c56c0090080d1d7000ebc81980f9cd4003008000ad267c94801273572800820800e57004044806016d7cc003604b678000c080049d0062708026a4da3400100c01140012db234000380be9900028026100002c08361a300009880240804645007ea081680800745a82b10800c169fb8001c1659c0005676c2d401e40800751051aec80600802303008844805a0f130800080514480012215bc4000a08005d50d31d080360801505000f0c825e,
  0x55359c002a08006a100ad10804a081a9a70000a480042d78e400200809f050007cc800a080010f080035900e46100420807a1b000c6c80120802ff900073880de01c14c00320211d8000a0810dd10014dc80a815a9bc02040801ef707c80c827c080382104734c80782ccd9c001e080030503a188800e0801cb70a1c3c80121000035d28338802a20e81c005408013930ea58480ba080ecf5000128836c7603400016080250102681480d20801aa7000d50802408000df052ae8803c08000ad9e9430803e08030550065a48046d01f880026b61a54001e038d20007e0800f2509538c8022a888e001080800115080021d0f2011006e080007f9e3dd480f006ed74019c03ccfc00aa24c2080024080169f005140807c080015108003c700c4f900240800eed000f00801e08000c101e744801224bbe000060800d0f06579c800e080063d01fef8801008012c105a3a880600804b0b001f6880180800a57004a58804e436efc007e,
  0x9e2ea8002004bce8000a087c0c0042080737f008ca0801e08021f1001554802a0800025685410800c1168c8001e080658d00174c81681bb2ec007208008ef0040c8858408000e50157c0819023c76000a4046f880004082a70002c080164f0063b8800a2d0b9400aa080279d000bb0801c0801a51002d78800cb4e940001e0b56a4006208089230017c0800a080010716dc1c804a14cf68003608008bf01d914801e108350001808052ab002840801c080018d1cedc880e00563a80054047ce00006733d0c0018080475d001afc807010296c03c208004070067008060042bc0019242cf5c004e0800191010d8080540809b59000818810609b911900000c80e608007e1059000806a04fc2c00780804613005dfc801e080008308000c137aa0100c8080031301b0d08016c6f8ac00420803f3d00c2408002550fb4009a270be80008044608000a,
  0x28d8140014080ed1f000afc801e08009adb18b00808a061c4c008422de1c003a08000ad9ec550804408281710003388114080113902e0c0811e08007d3010fa480443a853c00961e8710037e0800a610240ac83b20229b0004264ec84000e01d0f0001608016e5050d8480125a1c80001408005f30dd468801802b708001c08010a302dc30805c082140f000128801208000530706ac805203849000660800f31002c3480780802141009bc4800e081826f000b0880ac0800373387fc0800c2058a800446e51e000400807c930025e080c2080476f00f1dc805e080ae9d000f6080985d4270001e0800b290089a484b601a51801c208000a7bb05bc81084a417c000a081bdf1000360801208000670d3164805a0801aab0129d880060802d710042b4800208d928007c0800b2302e38080089fca30001208000df08002f9081ed5005808002cf00b0dc800e053c80001e1b22ac0046,
  0x2af224008401e634003479662c00140804f3f00405480a608174a10008e8802c06ded0021a0800869001f5c8062080018d11771880b808077810002b881dc08160c90009b082c40800397a866088016080c8cf00120c80660800a6fb077b080080316a00016082920100018c800624ff78003c0332d0004208020650071f4806e8b1e90009c0734d800160812ab70000e4801208012b900b748803c08077ad0006908044147cc80004031bc00074c27e1800ae08006ad0050a4801608022910fc6308008b5db4001240802da90005b88144082a9c50001508384080348b00b6e882d60802a73034884800e6d56e0000408024a105ac18800608017a50245948024080410b00554480c83c5c3c0024691c340078cdd264001208019c7000c38802a0294dc002a2f7c70003c2f34e800a01fa7a80044080d1ff000370808e080075515a95c803c081c0c30011dc803c,
  0x4d62a400200804a89001bbc801c080428301d0948006080003b0800095d16f410018080025101c4708054080004704fff880f208513cd00007c837e069ce801420204cc000c0b3784007808032a70774e480660860d7b000090812c648288004e03ae9c001e0648000020080011908002c50590c1005e25bdd40002715700007604d6640032080154301187080700812deb0020d080de34a784014a14f88000142e620800120801085005dac801202365000180819289001660806c05796802749b05e0011004d80001843fdf0801c8cb53f80014073ac0001223f34400340584c40006080022d0740b88032080149f1c4fe4805aa59970006c08da32f0000388010080228513492880080800ad938b358804e080069d31edcc80222cc268001401f880001208018ad0011fc802e080657100b100815611207400a4108b740060,
  0x59d024000e086828003c08003050abc80804c3444a8002c306a3000a201cebc0016051d20000c0801fb5087ee88050080bde300987880460fd014001a02b4a800ae25771400220820a3b000138809224362c00121139c0001c0517980116080018500f2748046080037306add0802c080b89300803880e4080055d08006c500587100b208045310003e48060080016113dfc4808c080005908000a30403b5003008a2a5b000034801e0806cf50003f8801c04452000c239884c0040080b13100017484dc090948f00003480640810dff00011480060803f3b000570800e1e619c001c0281f400500cd9c40066081523b001870803c4e91d800520c7df4015204d690000c038948001e08065b9002c84800a08030d7000978800808216410008c88028085e561000138809e0801e13009fc4817a08006ad009e7880f608012b9001c1c800608053db015fe080160690fc00d8,
  0x800dcd0069a880601294980060022668002631438c002811e41c0030019b5400ea08005d10d77d8808c0a2ef0008a08006fb049dd4802808018350733ec802021739c03f6083730f0002008016080008908000c5024c8500960861bc1000078801e0de954017a0800833034db883f2840f14000a2392800078243030000e5e9eec001e21b8e8002e50bcbc00380800ed10033ac80603c314c00043028740032081708d00034080061c84dc003403d17c00660800805d1af00801807dc10002a0811eff0001a480122a39a80002062b9c00160800277080092f00631900141000013d14800801c0804b3b00a848802a1b6a1401b02025e400ae0c8b3802a0080135d007c388014082bdb10005f0801e088cf53000064802a07894000060272fc0034080002908002410be80d032a0803e1d007a58800e05bdfc00307eb11c0034,
  0x9a59a400241b09c4001002187c005401b0cc05180278b4008e0202b001f4080328d038f18803626e9dc00222a634800020806485002ef4808201b990000e0818e0300091c802e080004308001f303c7f9000ca9da60000812c910007007971000260802287001a54803a0800ed10254d0800e075d9c003a08000e318b820805a03a94400020818ce300137880f0d756e8002e021b9400a20800281017fe88054080312700054081ca0800ef90050e4803c080193300197c842c08ba9c02320e1af8009e08001c1040e3480cc3e42a4004008009d95f388c800c01d48400080800bb7005b9c80340800e3b14e95c80182b9b3c001e092ae6b000018800e080fc4100040480720809cd700be88801008005ad4baea880422b9b6c000608026cb0ab5b88008870e08004008031c3001a58803c080025fc46a70801e2d4be4001a08002f90107008004,
  0x7e9718000a0dcbfc000c081ae510000b4801863e664003c082dc730000e4828a2cf3f00004080a3b700ab488054080222b07cda080661232f403a8080043f0067d4815c084cd45000054810e100000b0800107a2a2f10002080059f00c6348016042f0000c802c95000483e50600030cd0a80001c0819961000e888048034f38006208000c1080015b062445003c0bc584002a0800eb700413880280801a6b0041e88002081dec10000bc8036a4ba48005208013433a5d2c8096085a12b00007880680aa038015c3630b0001c08002511a5d888194105cb0022208087b300ad8481f60800025080011b13248100741072b8002e164fc40006080047f4f4250803276672c00b43f0d5400ea0801d7d00cbf08004091fc53000018800204f3940028183e04000208514df000350806c0800a49004718805808009597ec9488054080bb69000300802401dc88007e44220c0068,
  0xc0ac040012080658d000550805420ce580040080358f020e38800e59fa04006a2d2898001a08210b300039480280565bc0042080d32b0002d08018080399b02cfa08074080031d006ab880e41c03f002ca08014990139248336048550000a08145bd000324803cc9dee40012276a8000303a1a6000ea2471dc00ba0800407003d6881260806a69003e4c8024080003b3663fc800208003470178c080120801e8f021a848018080013701cf1c801e1d8370000a03d2cc004208400f7000078804a080017f032da483fa08000830800239037cb100129154740026080035b007d6080180964300210080004908000b32b697102580800095080015101dce10076793974009037cbe4007408005bf023ad480480805cbd01b9f4801c1df1cc0050495194006a100008b08000bf01d911003208071fb0007fc800a08261cd000228803008029110cb6e8800208001cd00fcac809603aa3800046a76a00014,
  0x803dab05f45080c4a8850800060800ed1021ffc801e08007e1021fc0800c080443f001a28804e08b9cdb00003c801e080089f01ae50805c080dfa30002688330056ea8038e01e78c001a2c3228003a272a3c002408034ff0018b480985bb0bc000a4bef8801227e127400960800c250015b88028080037300b9288012080446502f844803c080095505d9b480d40801b6501b01c806602fdb8004c47ef80003c0801693003798802a0826db90007bc803e0803059040a688048080085300a6e8801c0800779096db080ce11761c001808329cb000824830a08004fd003b10802a080091d9f0384801e130500002408405410000d880180833bdd00040880421b4e9c00560804283000c9880067a4554001e428ab0027008296110007108058082c635000180803c1569a801dc087484b000070802a08007b504dc24801e0801697021d40801c080b50d0017b882c02dbe880058136fc80002,
  0xb8c904003c09738cd00002c804802c054015a0802c170057a8801e05553c0018080023b006bf4809603c5d0000e2d9ae4001e081203700014880700801391001158803e084ae0d000034832a0801d87000e18802805a468007a51d3fc000a76b030003891744000162c7264007e3d3938000c08026ef000780800296c884001006d11c003608006f100309080300803b5301365080120800f29003bdc80060802cad00a62080500800359148b408040219b400368072bf002a6755f14003c0802ab9000a3480280801e9500282c8072a19f58002608ab740016968a0000f608001e700e97c812c0805617002214801408012bf049dec8018095322900003480463fc288001e0800f59063ef4803081270c000e080b2a90039a08012080580f00676c80160820d0100009080a87a6b800014088808d000068801008079c9010848800625d37c000e,
  0x737840004082a5e300057c807e085ea9f000120805407a298004209bca4900000c80b065282c0214080134900de2480f80fda0c001c0800b51010494800609dbf5b00001880327ca2840088a7d8340030080008b0c0444c11c02a034000a0805d1900172880561862cc04a2081ec3d0002b88008080011b017fd8800a417264004206c900000214954c006607c270002808021850017a080065ad26c0032058e50002808007db070aa0801ad926ac0180080044508f54c807e080014bb2b23081440b67c800a208013ff00959c800406a7c4002608013870077f0810e0800eb915e3bc804e0800c890034a8800a08015d710415480200826eed00038c8010296afc005434398c00480802c8100c29480e4a2f6e401fe08016c30178f88078080051503175880980be0e802f40800b3f0056e0802838adb0005a0800dfd03564c803c080150b1f746c8020,
  0x8012bf06924c80020800f4f144fb8807e1b74840028080118d006dec805408000674dd0cc80d80800199274d048116081c91f0017c880fc080137b03b24082ee37dd0400165b783801a0080065301e128807e0800737006bd4821c080673700101c804c5b06bc00b61bfa40003c062f6800706a76e8001227e67c002a081fd69001350803c08001c102f208804208008e900387c806650452800b4080f2f90009c0801408533390000f8808e08009eb010b248006021570005a12e72400260800e4b00adb0802226121c003c08001391612bc8314024be4010608004d508370080bc08000470800107229a9900ea0801ae303dc94831c0802e01066c9c80f85d167c004c35cafc0008080b9dd0003dc801604b198005a098dae100000c80246ab2c4002c0808ba30034cc80b80806c5f00167480140801c8d00bb64804073533c0048431424002693fa700028050e20003e,
  0x80d74d00015c8018080010701173c8038d028b40072188db800c0081ca3b0002c8809a6101c400740da5cc004e08009fd03c380800a253ee400f220e058002201a37c000e2c5a0800b2083788300030c8048081c4a50015fc801e05ecf8006249000c0400031884001856a0fc002a08004e165cbb0840808799250000608002080615b002f9c80280ed114000817c1ac0042080226308f2888004afb870005a022bcc002a24211800060ba05400020800377012aa8803046584800ca087adbb000024803205e3c0002a091779700004c807e01ddd0017a01afd40006812b1001da85040c002a6084e8014e080700f0088bc80cc445c5c014608044bf000c68803c0801471031d908012c884d4011404f7ec0022080154102dba080248e3d58003c06c5a000d8080070901b7508012,
  0x4e390002a158a84008c080397d02ea9c801208063f5005780802a0812b6b000d04803a08054130080e8801e080b11100666c806e01aea0001e08001d308007610083550040080fbe900042c8062080027716772080c65eabdc00221f8f300050080e879006f70800a0803f3d000e34804408003c7009c8c800605ee6800242528c0023e0813e77002d24822a0800ce302179080c6080f91d000b2c80ea8246b0003c11eeb800a80800e7d003b78802a52c6c4001c081125500050480120815eef000528803c08001cd0b05e0800c0803acd0003d880a81fb198003c02f1c0016a0800407011ee4801c08000ef08002e3010195003c0ee3a40008038a34004608011c5008d6080360800d8d01a4cc8050086187900004c81c024497400c80814ce70009c4814813593c0476080095f852ed8801603cf0c0026080c575003250800410c3980062dbdba4004c02a5c400061e38a00072,
  0x2b3ac0006080144d2d3868803a0801337012684834402fbf401e4121b5400f00800f4d035c34802a08005c9174f3080620800bcb0c3fbc8016080004903e3a080080809a250004d0800a0805c1d00e904802c0a0bec0016074c2800080813531002e288006080015b080023902a575005a0e730800de02c95c01ce0801e8f0101f080120819dab00008c81560803199074b008030210b600022080079d2b070480d808174f7000384803c656e2c004808026c30011ac800208042190586a080220803d0d0095dc804820081400c693e1c0027c080112d29e818810801a3b8000e20824c0048ab1d8400040816efd0000e48042216f0000087a3450003a08001cf05858480981f63ac0030080285d02a40480ee07ce90003612651c01b00802bbd048264801a8908f0001808004cf0075a0801c0801ee300625881f208000e5014f6480081f0e440006075ea8004c,
  0x53aac0022080050b005aa8800e0801999007cdc809a08001af0089888122080010d025b8c800c7833d4029a08039fb0004d8809a26856c001a3deb90001615198c001a8ed510000402b218004e0800eed0b52fc80362204a003aa608e24013c0807f8d001434806e0a122800240800c2f1d237080640813e9b000b28804208000c70d86e480080be4d40024085fe4005808d9fc00020a67d8001e08006d3003b8c804601dd9000080800e093f6200804208eda090000448004080232f00858c80209cc634013c08005170039e4801e08001a505f28082e4080016701fb58800c08196f7000560800a0804d95031e3c803e08001f737865080783c34a000040800061031ba880204aab780018080b7a9001cb8806c0808aa3000290817e0803cc7000cb4826a0800655024600803e08001df0122a48010080022d01b4a480200bdbe2d0000048012080006549b100802808001fd08003df01ca71000e,
  0xca6194001e06ed00013272f47401a008048b900445481200800cc7001a5c802808d54c7000084802408001f70800853009e95026c022ef400660804813018e2080480756d000940800a9992d1c88026080bd67000694803602bd30005201d94c00aa0800a9f02531881c634aab400d44bc6d4001208493690001a0800a08031c30189cc80240b5164004a1b2e1000d6086b74000c080016104bc548206a1ede000a80801c730023f081da0800dc90d6684807608001d308002b30270f1006e080380500e834802a419e40001c0ad9e80066080422300125480143bf2ac002406101c000a080007f08002650a78c900840802f45001f5080a20781d401220c1a0801ae080122300615c820408071db000dd4814c080d50b0002148028082148d00057c80bc08002330270ec800c0800bb71dadfc80280802a010354cc8084080cdd3000eac8030080507700a74c8014d3b85c00760808bdb0070808032,
  0x1ce040028080007104f3d48006ae8538001453b96000880d8450001e561d14000c080097700e64c805a08000bf049ff8800608008bd00609c800608000c5080020901a19100260817deb0000ac803a08036b9000690802c03eca8001008001cd00c648801e881ea400300f5994000e07420000280a65f000260abacc001608011c34c03c8803c08002d702d6c0804408001f39948c886120802d4900109482bc080020b057bdc800e03ff8000100f22e00038082ac25000190801e08000f108006a301b63500462f23f8000808007510b2bb88018080032b03d1d8802ea3dc7c000e0853263000310806408f96bb00004880422a540c005408009550029dc801e0816105002f408044061148002aaa3e3c006408003ad5fd05480660800713002730802c04b6380018080059574c8a880480800e3b032d58811408117ad000af080040249a80144055200015808005cf0d54f0800a,
  0x80092b0918288196080007138763c81c4441b8c0018234884005802d33c004e0858dbf000078801e080164f01226480909457ec003207b4d80474091927b000020813e08001df0b2abc8064b6c9dc000c080035b6ab75c804a03a190000a0805683000444800207a198001808002e70c3c98800608011e708ce4c800a080009d20b908800208005290540dc801c2377ec003c0801b7f05508c802a08015b50036c0800c9a7d1800aa080023b1dd494800a205140001a027c04004608000b56dec008156080fbf300170480426c80d00042086c2f300009c8650160f6c001e082e30f00019080c03e6bf00124056fe800d2d776cc001a0800dd5004d30804e089b9b9000034800a08011d10c14a0806e08032cb0005248022080014b4314008060080e71700114080de080152500d32c805c0c5920b000004802e6af6b0003e080017b08002950623cd002808ae94002a08123230002708056,
  0x7d48c400e408002510800277006c0d037a08052a500b9f082560804261006e0480061dae5800560867faf00017c8034080111515791481e202ce40000a03faa400269c65e0001008000590a3140803e0239ec005a94b29000160800b890226a48062080094d01c66080700802ea30153c080140800581005c38806408000fb0800293030511002604cb940016259e48000c0d80c0000e6cd8940036048e98001e02ac44019009804c00120800a8b84433880aa080064d005654843608012b9001f98828427f7f000102bb2d000380aeca00018080148d0d62108070080002f080003d5fe6510014c46b98002202e4ac004e08008ad001a88802a081eaf700015c801a6f3c40000a026dcc003c029f7c00440c13b19000004802e081a8ff0002708008080175d00f340801c038658009e1b37c4001008116170007748008102f74001213deb800c0,
  0x828d1d00029480020df8b00012080279b00de448016080015b01ca4083d408001378047b8829208014a1146f7c823a0806cf500078080300807c370034e0801e080107b00b37c80200474dc00360282b8006c080037707c2a0801c07dc580014080007f08001e7060e0100360a939c00460800175086988808c080281b081c50808808045f5006720804a069eb4003a080026b007cc8800208115f9000d1c8006080e8db001a68804838ce48001c080116f06f90080181a83b0000e08005bf0027a480345cc31c003015717c02360800e7d00d78083284ad93000e4176cb80216080065b00bb748068027e2c00fa080017b01bb28815e06f30400840802861003afc8012031130000411f1d800260819ac003c3ec7a4003a2df1b0004a0d1284000c08020b100476c8012080161300158080280801f1b039c90803c08003e50ea37880088e72b8001270945c007c,
  0x800ac127609881180b38c800063e718c00140807115001054803008ae54000408897400208c155c000a0ad628001401cdf000ba08003ad00d64c803c0801091285e24830c0c6d04017422e01c015602c2a800821aced4000e08082330065d880047ea470007808018551163a0809208181ab00013c80ea083ba430000888070080092f003468804a08097d30017cc800a080108726fe20809208009ad02c4bc802e01b4e000de4f179c00120972c000da08023350369148040c25e6c00060805701000d808038080074b02e870801e08d742f00001c802e080009d08000e502983902de019afc03520a11d80006080019106974480360478e0001e080091d00213c8078082fa830001d480380801e0709c734819c28f7f400020434780054051a6000221f704c006208246b50003e8802a0800a63592c9c804608012b30f44b8800cd84fe00006,
  0x8dc295000018806c0a6860000e0be8640028080119b0127ec801404b9d40076133aa0008c05cc9800e40801f910008c081ce0932fb500001c8082080ddab004e608056777c4c0022080aa710017d0802a1f3f1400540801625003e7c80240802cef000cb48006152520004e1c1064003c080452b00b28c80067c26c0004e07ea44004208291370000608086080033b1866bc805a038ba000c4b373a800a20803ebd0084e483780824adf000084803e9264b800540cb300006068aec0001c0800d13004548801408082fd004120803c0827545000158802208000c1045774800608004a90030a8803207ac5c001e0800ec3169ef881000b8248022e07590c021c01cbcc002a080017f038a30802408033fd0317b88014332de0001809d370001c3a7fb800206f2608005408012cd03fa3080420800a930a985c8030080b5ed00118c802a,
  0x67af6400140b1c8c002e02ba40006e080049d00b2c480a0080015b0ff7a48414080092f00942c83c003950400180fd59c001e02c430005c085c537000068802e08003050b304c80f08ddbb4004808005e709486c802a0239e80050da80a8003a0adb2c002608001cd02d988800c01a0c00006800c2400220800ffd27b07080500433900030bdf9700012a05724001e08196550004f08016080e7fb0015cc8008080177b00f1e480060818377000148803c096debb0000108096052bbc040e0803df3000ab8833c08001a397d33081c208614ad000064802a28d49800700848eab000228804ea7d0cc004e09bfa000201192a0004617a5c400080800cc7030b7480160a32180024063690005a0809f2300e37c802a734e98003c08521230000f0801284a7340018794814001a08003df00cb38810e78932c009a,
  0x800737028bc08074080109d0029a88018081bb83000218801208000a70916cc80540800cbb0395a48102080259d0258b8802e080006b028b0c800607df70003c0801e4d053bc880240800653131cd08030080181300dd10801e15eea4003e0802a6d0c7bc88048795cc8002e0802a9d09cbac802c08007db00b6ec80646b5ee40062080438d0006b88046080023900945c8012080ada1000798803838dae80010080e833000168802050f4b800121554dc003c080083304f2a480640800aab02b584806234b760010057fae0083c08217210006e8807e0b4e5c007008010bb4e159c8032080051b01d1c8800a080011b18b49c80a80800bcb01173c8002080041b05f780801c0849a09000288800e75c7e4004608660a1000060802608023c5017264803a0800cc7006660803c11f718000ea60304000a100001daa5098800c1231200014320b7800180c4dc8002808044ad00526880061ee3f40054,
  0x80570700e1e8802808078d3000558807208023ad130a64804a0803af300a5408096083fb1d0001b4800c0c7c340022080024101f788807a080118d0e13d4828008002f900b70c81ca053c90007201c7fc000a0800f4d00b958802a08506510000cc800e08973d5000058800ad6d7e400a208000c7a48cb08014301178003008052db005d88806014d8980010034878008644581c00d608085b7000990849404aee800400800aed0ba558801a08287e1000334801210d1d00028080fe9f000a80802c9e366800f6080078b00d33c80780800fd102890480ae08001df8d511081063afb3c00681e5bac00160800557293088803208b9fc0028080ffc7001dc4800e5beec80010080026b074478801e080032b00ae9c8066080614b000270812e050cb4000409f744004214aa080026252994006a0b431803800801e89001948823808005fbcfdae882060814c9b00044c8016,
  0x3b2690001c080ea2f0008e880087418980022080132d0057b480080800167020d1480f0080cfef00166c80520e52f000200643d0004e0858f690001c480ca08004452a2340800ec781cc000a4220d0002c080183b17a6588268914a4800180801c8d00682886200800823046438806c080202d0014e0801603c99c00029adab0001008024f70b93d080140d5238000a08397e1000714800608025d9002f88803008335e30001c880446fa22000e803b55000426920ac0024089c9bb0000fc80140800065080010d026a9500580ec9340006080f485000ae0800203ffd4005a08002d708003ad006dd900480811501002de8803c080b80f008aa0801e34fe34003a0826bc70000f081d608b70ef00008c817e08025cd0008b8803e08000a31dfdd4801008008bd002364806e1470d000762f29a402f00807225003c6480e801f71c002008000e904e5b4801825b9ac00360794980048,
  0x8256e700017080289d34a0002608001250cbd048028a97f04000c03981c000608000d301f620800c080061f0044e8804a08006fb00bb84801c0806737000684802408004a9002fdc8006080745d0062b880140801795061880800408019ed002fe880ec08000170d0ea080540801aa701c8c8814e0abdd401f2080091d00601881923a2d440002080022301e350801c254b380056022d3c002a059948017208006f130861c8144080064904b39c80b412450c00085c970400a69d243800660af01400260c0a7000240815ad500251880060814329001aa480a2b06b78004e08015d700d6c480780806415003fac80762976c0001471c4f8005e080201d003ef48032095488005a23458c02260800f59005d18821e081482b001ae4829808008bf83e16480c208009a919bad880760255e4014a0800329594318800808092cb001718803601bff4000c08081df0006ac8012,
  0x75c48002a08001e70273e4800e084f2cb000088805808091c1005088801208000b3080028d03f5ad0020025a5c003c08004c774d7fc8006080227f022bb0800c023f7801300333a8021608b0140018a8a92c071a08005c90183a8800808007790a3fa8802404f49000060667c4001c0800e7d02f0c4804275c618005a09285d500000c801a082277d000640801e072a4c001808148990008e48018103d2c0004019944000808010250ba52c805a08055390004d880be025e54002626f4b0000408f666b000048801204185c0012080013d01f140802c305d38000c02a5f00030080024101151080660800529004f84800408025cf006da4809244bfb80054080135701447080b808001c9080021d0559e100440807321000b18814808008bd49d77881a63700b4031e08003e5006ec080f0080089f0095e0805e080373f00057c800228bca0009688ef04002205c19000e0,
  0x1d8cc00289ae95400141a3bac001820c47c004e08013270037a08564080161b02aff88054070bd001d414a878018608079b7003404807e0ee280001608010e7029a54803007ff74004210c7d0002c08026350bf9488034080013d09abf0806e03da5400580fadf4003808003350d63b48012080d5370001f0803a091627900003c80500811c0300319c8016c541b00024080fd51000198803202845c00286ddcac002a0c5d00002ac53a2400021012480040080047f29bd5880d208000890259448024080230b000a2c801a0800133080028305642900b801de680780b710980008084443d000058801c0609f0000e08121af00029c80ba080a9390008c0802a080153d0396a4801e080018d0fbbf0806a080669b000c9c802c08da3c0076080016f080064900c2890080080455301c718800673a72c0004080d94f00027c800c080037344ecec806808e63b700004c8022,
  0x77884800060800abd03984c802a02faa8008a3b00dc0032096244900002080243d1bd8005855cde8002008023830008188004080153d000c60801e0a94c0b00000c802007187c001e08014b109099880400812347000918800e23bcf4001852d05400a23c1f4800540800185024910802e5cc604001408203e70001e48040080011914b58480020814687000898810c35a6f00098026a2000400266a000780806cb3007d10817c073a48001c080001f0eb200802608018d90276dc80dc0800e9500c4a4837e08006a1335d0084aa085c651000054809212cd18000a08396eb00006c80087075ac00300801d3500224c800a0800a7f00e010800e0805c4d00974c8024080134f051cd4800495b0ec000608075bb00205880120806db1000da480500843a5f00011c802a0800251010d60801c04bc48002c080266900afd08060c647f00072080135d068dd4801c0825bf5000d5c8008,
  0x800751aa1b34800e080090708b96080420e90cc005e08830c300006080262097d400400800f0b1676c4800e0806aa3014d08805e7fd37c0002083601300047880540803cf100355080460681fc000e080d8ad0002c880b4193f00003a0212dc008446fd94060e0407c8025e367f4c000406d3ec003008170db00021c8054035094000e0801c19028d8080246ef2b8001c0800ae700bd00805a080059f00293480120800047080005904ed690072ab69840102080025900ef408026080120d005294800a08007eb0800935001fe1002619ff4c000c048094002a0782d8005a08007570d5424801c080119b15e1cc800e7541e00010022b000030022b6000421ad9e4001208b1ad3000048806c080052985a8e08026080c7f90028f4805e0800509113058818e0692e401cc080001319d4e4806608000a303e388803c08000d3020460830820a4100312080707500fdb4803a,
  0x801a050534b480120800035452f708042062b8c00140800e95145ccc8010080080505640c806c0800a9f007d7c8002080103f08b058801e2930d400ee59ecb0004209a9c9b00000c812e32c9900166a6ca1c001a08015d724d390804eb60e34004808009250e37d48028080dfb70002ac80180804f85002874801a1219100094034548009c29ec50010a08001390447d4800a4a8218003c100001f70299080540800a973a64b88002082d62500044c801602d4f8002008087cb0003b8802808169fd0006a8820c0800043080d5080340800e9b04d508802a703b9c0056055dc8052c0801ea1002c70817008095ad001c70809a080007f080008bcb2d65001a08016eb0b3c688012492e54004808003cb04478c807c09e669100000c8018080a5fb0027e48048081fe130001a480140800481111764802a088dc95000020804c0783180014069d6000a04e38a0003e08000a30366dc800c08020ed00aa848088,
  0x8000a702bea081186f1b30001e0805c2f002fac80c6019c08000e0bbc54001010980c003c01b33c0002151610005201a544027008007f70041c482de034d90009c11e378015608002ef00a21c837082f7940012080607900046880320801e9501501c805218f600001205ce8c001e0f0a200060080259702e9e0801a79c69c00220805a7f01b6d8801208005bf05f7b480140324dc002a08020770216b880463f9444002c0360bc000a13d8b0001808000b514dc60800604836c000c097a7c002c0808687010e948042080038f0828208270069040030608013bb2dfbbc823409ea44010e0802ecd0031d0800608005fb0089a4802208775f3000060802608001a3032b54805208027ef08d390804e080139100279c80300ca62c00062129b8006008000c5327648801e0800ed50bbfbc80960803fe90003c0805408064270039d880d2,
  0x8e7a805820d243c00780800f4d0439b4800a5aa1700018080189b0bb920801e08006cd003594800e01ec8800520803805002cac80080433340010032ff4002c0802ce9012ea4801c080016f00b2d480a465558c0072080a301005ab8807c0800f5b2baa0080325c64ec003401d82c0026086e47300012880341843800026080b11900061c803c0807e6b008c9c80b208006fb13846880022fa0ac001c0620340048a8dc14000c08638c30000e480c6080534b007ba8803808064f1006448803408004cf01dd308090d66c500008,
]

theorem S0 : RSFrame.seg 52065180000000 52065180997520 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014410104504414014500104504414010551544555455155551454515455515551555555555515551455555455514555545555455555555554555555514555555455555555555515455555555555554555555511551555555555555551555555555555555554555555555555555555555555555555555555555555555555555555555555515555551555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065179991808 0x0 D0 7577 = true := by decide +kernel

theorem F : RSFrame.finOK 52065180000000 52065181000000 52065180997520 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014410104504414014500104504414010551544555455155551454515455515551555555555515551455555455514555545555455555555554555555514555555455555555555515455555555555554555555511551555555555555551555555555555555554555555555555555555555555555555555555555555555555555555555555515555551555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065180 * 1000000 ≤ n → n < 52065181 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065180000000 52065179991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065180 <= b) (hhi : b < 52065181) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065180 52065181 RSData.cov b hb hlo hhi
