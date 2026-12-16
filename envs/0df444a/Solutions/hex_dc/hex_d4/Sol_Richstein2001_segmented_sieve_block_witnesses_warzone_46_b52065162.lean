-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065162
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:33:55.298487+00:00
-- url     : https://prove2.me/submissions/a6f5905d-d81c-4130-8eee-608d2501dd82

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065162. Every even n in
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
  0x8172f1000208801608104cb004df4805a0986fc10000188002661784002e08006d9183fa8802606fe74002e0940b000d20a242c700000c80240816f1b000c6c8026195508009a0800ec3003d1480e6128a0800160800815beb3b480c8080015119a42c8024036e8400166d2e880084083742100012080fe2a59d4023a728dd0049c08173ff0001388018080166d040e788048084e9a9000198801a0801a7b0079048028080028d1f23cc802608008cb0255c8802e0800059065544801885d8a4002008006ad02ad3c805a08005ad00d2288030034c58000c1f08b000be080472f000384802a08009230f94e080aa0800d1f375ecc800c080059500b4f4802202dc9000d408079ff0004d8801c13a7f0001e03d0d4002a080004f090600802a60f6fc001a020ab8001e084ce4900040c800c081ac5f0000dc8040080260b0562bc803c0967ccf00000c802c08a14b5000044814a083c6a70003409624,
  0x49204022c08789cd00005480de080215b03fed080320801bf70018ec803608013430020e0814a080025913984c801e0804553019bb08018080025f06c1a08046080179b0395348006080041b09f7c8816e08036ad001c5c800e0d5fb000180800aa9023b6080040808d290003788060080060702f838801e2e5384005c08002f9006dc480b81b852c0054108294001e080025109e1f0806e083556f0005cc805404d4ec011e080363b040ef082302907d00406080016f067a04800e08043bd0286d88006080329f05331480240802ddf0080bc801c0887eff0000fc802608000b5080017b014d71003005329000100d99b0008c08003b3055a38815a1b9054005008001b7011b848016080080555de9880302172a8001805806800120801bd10756cc8026080007108001672d62990022080112d00e784809e081b4690000988438080015177bf88829408003fb1076c080940802443021d6880185649780018d231f800180675780008,
  0x80080500629481c82226e403c8063c5c000407ad9c0032080037708006bb006fc9003009b9d8003008003050068a8802a63ac54001c0973f9300000c800e59f7200048080793f0019d0801e087e6c030c04aa1c003601ff100048181b40005a080075748155c80302842e4001608000e32f05808036080011501140c801e04840800060be26c01f80a1b1400d21ca178007217e11c010e086736100004881d010b218004207b4240018a2b95c00e4088344f00008c806c08015b5020efc802e0d4fe80006080036d0364d480440801567006d8481240807a1b00056481a40801445000e4c80aa412850003608007bb008c84803a0800cc7157b30804e0800dc700eb14800208049e7000a10805a08003b3113a7c80280802fed00060c80801c703c021409dfc6f00000c8060093419500002480380805585027b2c804008005290df8fc8048080238306606c8020,
  0x8004c7013bc88004081fff300015080380800059114b808034080cb29002658800608002413317ac805062f11c011e02af90002408010210789d8808608007f700f54480b26c7ab800029696d400c408002810159b480a2080013900fd3880060800ad9009b1c80060800ae70058b080260806f83000464803008002ef00e11480fc067bdc015408520070001d484a406048c000e08008a50062e08012080025f0084ec81023d05b8002a4ebc3c0010667e54001a07507000040800115019b78802c080276b0046d08070080062f3631b08222081a66b0000b4802c085932d000074806a977ca0003c08f0e8009608002330c777c80440844d1f000044802a080016f00b0e0805a1839a4001208117ef000338800c080098500f370804808006d305dc2080120800fd900206c80160801ad500a4d080062e2bdc00320b5a2000ea09ebcc003c2092b4004e080004908003e5040b290094080226303b2b0807e,
  0x8073c90027c0805008001390166a081180802e85071e508032080210d00db04800408054a900c41480b05bc4d4007e01bbc800300806179002438806a02d68400a2080047f003cf08008080fbe30013a0805e8c0ae400245f8e54034a0813363000758802a083f87500005c8048088e12100001c80646bb11c001e080025f02a060808a188a5400960acaa00008081f3b1000cd082520805c090010c48300105dfc007608000d32001c0806e0800d85006bbc803a16af10000e2f10f4003a14e1a0006e080326b044174800408001fd7164cc805a080085103a4e8803009fbcfd0000188060123d08005408084cd0006008042a53384005a08000c74b30d88036053bd40132080029307129880baa95fcc001808014710010bc80380f9034001208003050bf8c0800a0800bb97b720c80443b405c00a808001d3101bb480a23872f001920800a97005c2c85340800517097c6c8006,
  0x3c68800042080260b00a1e4806a080803f0003188014080003b0c2c00801e08010af07decc805808011d10294fc8002953090007e0800b2d0d60248040080006508000899552e50060080071f7b1f74802c080f79d003d94802208039dd016d588114083492100039083bc0802011000b688274080033b0637b080380325c0001c080098983d888805003e15800b4025900000c7eedf800061862e4001802eb7c001c0884b3f0000cc801eaa94d8003e0800eb70018a4808a08149cf002d38801008004bd00bd48806e08011a702a28c8034080052f0053ac800e0a5868015a0800517037dac803cc82cec0002080082702c9f8802e529404002408000a3040c8c81160800d8b00e60880281427e8005a080030505c13c8056489f3801f8083d085000158803a08ba81700003c80cc0800e5d08552481860805cc900039080740800c11005e8882aa0bd33c006e08044d7025a9880340802b99008310800e0800259057794800a,
  0x80c27700065880120824dcf000064801c0202140036080c3d10010b0800c08175510007388044094f2cf00001080b4086cbf30001d883ca080001f080063d0a005d00ec01ab4c00d60e68500024081d855000288803e0800175017e1c80048f46b400320801105016880805e0801a2d01fdf48006080044f01f96880da08027730050ec8030080139f00107c801613b8b8001208007550022748036019db8007408001eb0800251009b010018069bf0001e08cb65d00001c800608545ad0000c88028080035508006490066a9002c05e9a0021a080157f255dec80a20800de5239a18801a08f4a05000014805e080751f002178800e0800095117d7c800c18fb140004968a3c004e0801d41154620809e0802849012b24858c080445900990c803608012c11382a080e008002dd2ce5a0805401a7080034080008b080009502d5d10038080059f01b9e0803408e645f0000188048180001741b908813a153eec005e0cb8f800f008016af167ef8801a081c6ed0001348072,
  0x80025109cf6080442b89c801c208030fd02397481d408c68c004682eae000d80803ba7000990800e01edb4006441c30400200800641008b248082092a18013808182b1000138801a533e0c0024080063d0b98cc802e080014b738fc08030191e200020080023b6ee06080307755400004080c6970027a88096080061f099fb480022d23d8007c0272d0007808001b714fe208264080002514a348c1100800359060a7880ac0800241175c208080080f0f1001ee08048080089f2ccab0819e148d4402a448a7dc00140801fe7020c8c80720800a6f0031c08066489d4c00341d802c00200811ea30003dc807e081c05d00037080be080076d1903d4801e080179b015978801e080051b01f11c801203ddb8005abd8d9c000e236f98002e080017f172a34801402cf0c00fa73ac1002a82b5e6000ba129e8c001ea4f71000240573280048,
  0x800065080040f05b2d900620806113005224812a08001af00ab9081e208006650111dc8154080095f00270c800c081057f000204801408898400247b72bc009013259c0040080529300089480140805551009064800a0800337080039700b8e10006b1bf94009608035e700439880fe080020b7fd39c801658200000321523a4005e5caa200006080187f035214818e01bf68007208001a5115edc81720825ca300009081b60805c5100236480020800293065780816008002f505b8c081c208075a100192c8056042c7000340801f9d006ee8803808027b30045c88028314c8800b08224e8027a088b2c1000024801e0801345095fb8801a080886100064c80060804b07007f588118080002b340f0880320972a77000014806c3ab7fc004208013d9381cc8802e0c90cc009643a3a00002a49f6c000c0b86c4000a080143b0012f08090a753b00038175b2000cc023b4802b6081428b0017dc801e,
  0x800977049b90800c0805dd3007098802477aab000a8080215900402080980801df90f0d70801808006531742008330745ea00048053cb000ca2098bc00745b7d04002a19aec000460800af3887e5c805a0804045036900804e0811c03001be4801808009f700e58c80080803c650099bc803a9132f000507247f000280801fe7004ec0801805dab000c82f8d0001a2080e1bb00027c810e4a886000a86a239000aa080fbf30013c4800a0444a800802345a8011a7d927c005e08365890001f88006735a14000e0cdc9001fc080036d8507e8815e0800e6b040514802421b8cc000c08010c1003f348036025c30001808030c7001fa0801e040e74004c0805dfd0004d48042ac6818008c080020b2ea590807008005bf02ddb081a00808143002630803c080157d04ae18802e080071f30b76c80a4314dc400c408016f919bbc480540803469001e84807e,
  0x7c3f38005c172e10006c080020900a7c8803608010870111048030025c24006c08e00c000a11244005340812b8004e0af0d400140803e1d007eec803c080083f9c41248088051ec4001e082303b000150800e08029e300a88c8088080d74500053480560f58e800123dd834000a0826c7b0000c0803862b2b0005408000df035bb8801e08037ab006ecc800658402000180251f00046080c1370026048002080038b74afe0801845827000122376a4005a1f4018013608377930005c4805608000c12f390081240d630802520801e3d034efc8026080151f2553388006080219705ea5480180800fbb00434c803a0800287025b488050080032b0140788036081dabb0000bc807e08f75000841087d800e208024af04a64c826c08026b300079c800a26cb9800b008510c500003880c41239f00018053dc0008c080564d01488880e408082f1005da08028,
  0x800551136c98808a0817a59001e2480aa0f70c003d208000a30276dc803c0a71ac04ec26c65400040800b038598848024264d8c0036080096b002cd0801e6babf4003c037ac4003808191d70000dc800a019de8000e037a5c001c0817b9900023480240800a63058fa48014379acc00400816dbd0023ac80060800acf2dc9d8802c081708f0019d0802a080159701292c803002e8d40052081f9e5000138806c55308000e60800db700fdb48292024090001881e9a000aa0807ead00076480940813f270009b4804e026e080098080c8f9003ba88028060df8002408037a300048080020810a6f0014b4804608000434bd6b084ec5b3c6800c6080c2e30008dc8014c869cc00240813cbb00052480182fd3940066c55ee0011a01cd1400e8080673f002694804e080085fb93880801e08069b500204c81ce6767e800780801ea1000dc8800e08139eb0001dc800a,
  0x5d536c002a01dd200036080010d0695bc811406b744032810d3340024052e3c00960803e8700574880020800cc700a74480a203d480005a265024017a1890980120327e08009a080062302850c8014081599500019480609f47fc0010080ec7b00540c80240801345000dd4808c02ec8400b808168890010d4804e023fd0006e01cd44000a20000078217008044080264b009cb880640806073004830801e0802a9701002c80c8080059f0ab73483d208021dd000a4083e408082930013b8800a0800a390057cc800e1eff5800b41bd8a00036121f64002a0643a000046fcc48002c080052f0378408028031b3000487cbea0004408004c10d5118802e080856f0001d4800c08000470800595041fdd001e0800fd15cbf98805410a10000080800a1300a5d08034080205f002e0880063f55d4000e0584e0000a16cb840072080059f24d1b88060,
  0x2d0ec0166476f88002008006ad0057c88018954ec800820882f79000114827208047ed00100080c4085c183000258813a0ba72400a008008510c1bb4802408009f5061e548008126df400f4047424013e0223f801e017383800aa041b7c000c0358340006080049d2ad9d080903ca670000a0801feb024a8c80240802c090009b4807208001250b98b0801408475910001e880280800d0f0041e881fa08039bf00c59c807202b0a001785005b000060732fc0030080548f00126c80084ef304001608004fd04fde880c813a6a80012082eaff0001cc81200291ac0060080421900239c80040803a67004a048066080003508003b90e100100bc01b5980084080011b08005ad01658103a65e66bc004208023e3024db080300afe30002c18f518000a08002410f3b1c8066684288001458c8d0004c080058f095ad8803c08625eb0001e0804e080811d00024c8068,
  0x8163000060969e4007804c17c027e233168002a080ba0700176c82b662cec8001801f2d8006e036064002e0e86b00078083a600032081b9c10000bc802203a2d8008c182ba00024119948001608008c3400e0c803cb1a8b4003e080486d0068a8804c108ae000c03abba002e8027f3000d8437e200180085c8270000608056080025178da5c801241d530000a08000e508001a3189b05000208007c9567598806608003cb3dc664804208434dd0000588060031f18002e0765fc0302111868010c0800305021030803808064f700b5c0803c755e58002e792e940012080234501cc68807a3ef1ac00360800409005158803008000c101a308801e4b2bcc00de0800161584510801c0800269009d3880781603080006a2b6ac016a08e98c900002880161efb940002c78ba8001208074b70096a48048,
  0x800ef96b4ef480420225a80002080031d0ce3748004847a1c002605c410001e41de740010081b89f0002dc802a08013672c7900802a08038d700050480800a35d400340819d9b00024c8006080247f00c0788074027070004608000f108001b70e4a15003808045af01354c8034116f04005058e67400de080edf10008508088d66c8002a690c1a400200222a400844f71dc002a080016f4cfb98806a0f35ac051c0800b1b002c94802a04738800303a52b800980803121016418803c190690000c08117d100107880247f741000400801877001830800c080116300b6e880d20800a8b44bfd480060a1bf800020800419006ebc80661114d800040800a85153d508032417f4c001e0805e2b0007f0806008000c10af3f080a858f30000de028d74009c0ab11c01e009c880f00001480481fb424000c24a0ac007c08030cb00069c801e,
  0x304cec01c4080122b003cac80460f5f7000c84801a00070080025901500080147b1c2800040800e6b001a708020080025796a37080f4232398000808003df0043288010080016108d528800208027c50a55b48052464cd0002a056e74001808004cd005c648014a4da5400063e7d4800460b1ce400a408001cd00a8a480a008a80d3000084806e080229f027fb8872a0801d690019d4811a03636000a8a2b1f0002001d2700028080044f009840802c1e434800480801951023668805208001150d0a1c80a89df38c003208091d90089808054081170d00021880244422d0000c080826f00380880160800dc900330c8008d6de4c0028ca6974000c07de5c007e081919b0003488072080d03d00015c80a406209c006608005110046a080b4080083f00264880960317cc0084080063d1e15ac825e080014b038cf88022080de830018b48594080281f08a3548048,
  0x77fdf800220800551006e4c80140806e9f0032d481540851c910003248176573598005208038e302b6ec8014068d1c003c0df714005423eb4c00044613ac007e08004fd029a48802408c73000480890521000120806e1ef9bc001608173a7000198802c1f88c000461985f4009c419cdc02b866df8c00b603bea002046c7dd800e8022d58019408005c9004460807225c504004c130a9400260b47d8014813e408002a02858400240800b290287f4802003d41400e813a2ec000c0fcc0c002c3360640010080141b001854801832a54c001e01e7200006084d32100009c8008080810d016fac80460802afb00ae488026080feb300457480fa031c68000e02459c00f41c1d54003208004eb0966708318a62b60029208474f1000084802a1e5b680036803e44009c,
  0x80138b0e2600803a080176300540c8006023b80005a0808495000e3480060802573000e40801e0802417025fec806e0863cf10000588012080020b15c22480704c0e9c00a412a81c00cc0819007000cf4816003222c0018045da4001808005ad0097bc8032080377f005ec0802e053634001808042730020ac8116080013708001b702f6490022d862dc005408019ab00924c8306a912500060081bcf50000908090667ef00020080070900527080060238ac001c11e3d40020081394f000ba48040086c2c500014480380800727010964804e07fbe00064080003b080009517f149002408001f70bac90821608028df014fc4801a8e57d000ae0800dc90558ec80280802615002c04801a080037301aa50804e7e7c7c006a08021a105bf20805c048a5800fa09f6b401100814db50005a480de0806e2900455881fc03ace00122d3273401180800c9d0016a4800208003b3005ea88012546eb4004e,
  0x721f38000e0800517002df480060800ffd007f70806a080009708005fb01dbed00260e96f00058080002b08003a10639c1017c733408007c08018c101b810803202197c01120801afb1d326886a8120a38009c08018d101344080029160f4001806b66c0058080775d010794801a094448002408139510001a080109f3e400026080bf7b000cd48042023dd0006c1ddcc8006a033b7c0018081a5c300081c80120814ae9000a508020080169315c1d0803c08029050006e880e2560ed40066080023b0074b88026080074b9173fc801802ba8c001e3256d0001637e24c00d202e56000140807159000878801022b348016a26997401981e643c02e60a8a080140085a08004e0800bdd0015f4808e0800b5d0091b080500994ec10000108006ce17ac002e0309780006a2dadc003ccac59c00501b1c3c008a0800665b7083081c8,
  0x7a2c18001e080031300481c80a0082e41b00012c80680869ac10000bc80120eb55800c40800061643cb0803e080055d04351c815408001d302f90480a4080044900e05c82c224a2c0008cab0568024c0801b47000bb080160845cfd000294803059b314000c0859ad900012c80180901a230000248090b2f77c01ee08015c10c64c0803a08ebf7900003c802c081c43900046480764c2438002a08014450d4a24804a08003d7005da0801e080071300c46c80460800a7b00208880541622700038081ad5f0002c0801026a4e0001a254af4002a0814057003488806a0812931002034804a57ff5000e202bd1c0072024318018801eda80442081064300011481be6f218800520800b1197f3bc80560a9928009a01b21c004408024dd00184c80be028230003e01b3bc00120c5e9000580835d610000608018041250001a080015b183f5c802a080bb610012988058,
  0x65ea801f80a5134b000008840c08073810007508012080cbb90008dc801406b75c001208000e9080010d013c410004030c48006c08012af226da0803e079c9c001c080928700027c80b608a6d89000040822e4ea1b400120807edf00064080788565b00022080368f02a9e48024080a1b700308480121bc96000185b9650002008361a30003b080540a411ff00000880243cbb400042080043f0053fc8046080011b3633f08096080426104fd1c801e26ae5800780571980048058f68003024547800b60803b2d00469c83ea03578800d808004b100ad98800a0803e630131dc804e02f1d8001e080050b27fbf4802a0808c6f000258806e53305400820800199080022d00ade900120802c2f0005ac8036112c98004201dd8400fc02e98c002c0803be300151c8006080076d004448802208097b700e0048060023b2c003eb46f5800820809e3300033c80441520d4005a,
  0x8045ef029f1080780800cb905d30080064b1c5c005a0800283026ac0800e07677400360e47d80016082892700021c8002d2041800280808fb300451880ce080214100a9dc80280950d4f000024811c043c6c00420809fb3000bf08282080065b0de09480a24ae808019802fdc8000a080e5a30005dc80e0495f94001208912dd000020822c5e88e80002080035b01ba9480a008125a1001a7c804ac6e2f000d00800871146af08102080020b09dd64808408047c3003e4c80083e96bc004001ade4002404f2540036080009d62c100804408001850fcb688052080017b03e7cc809c2be774000e0b0080003c089158002208005950800607002ff502b2081f471000de08114080045d01c308801408002837e2f50801e0801f97039a9c802e039be800020868b9700019c80123a9b700040080010701e3f0804a04051c0006080062f011570800608004635c8dd4801e08018fd001fb88018,
  0x808ff90052648010096114004a080061f01c88080c4080075139e4d881c20b664c00c0080049d0049d48018085231f00020480300b4f9c000c01b6b4004a08004e1003148807e0eadb40010080ea110005dc8030080356f0024848020b5becc000c02cdd4000608002590800871006d790024080034702ef3080b20801ecb00134480c80800e5947a80c83ae08005a70218c08204081c3910002a8812008370f9000128809c083f2b10000408028bdd650008628eba400fca1a25c00460811c230014a08044088e380088080821f000228805408000c56808e080140800a850090b880520812d9d000384801e08011d7006798800c1a1480002410fb1800540800a610064b0801e0825def0001ec80063855a800a408003b3cbcb0080881ffb90002401cf08002446a0a0006614a84c000c0801d95099dec83146c3574019002e6a4003008012970db4d4801e1c3e780054,
  0x84d124007210d890022c052c98020608088fd0001ac804e18ca900004080006108001fd20bcf90006042b1c006803f4dc0004330fe40024088c6ff00009c8006304170002a08141d900018c809608000d30a5ab0806208023a7000e248324080155f0449d480642a84cc001208052e50008b8802608000f10409ac804608005ab072420802a1654bc00240800335229bb4804ab0d8900028080629500312080c802e5b0000a080a72300c2dc80429059b8003c082ad7900018080f208011830079cc805a056d8800e8021be80020080187d22f1d881de2322cc008c08003f1007a1480520800ab500daa0802c082e4e7000058808e0800dd5002f94812608005511e8be081280800fd11399308270048430000608024d70049fc8016080546b00058880320800c4129a49c80a008215990003548012080010737587080a81db4a0001a08002d700ebe48004080184900237c814c08008ad130d6c800c,
  0x8001b72792dc801237dad8009203d63c009004066c008e080002f061b48850c0800e6b0ae550827641c8540156b518a80024080025f00b3b0800c0811f33000c6880160800bb9005cf480120cf1f800240800eb90137a0801e0800b9b0aa04c80ba6bd150003c87e1a80012080e2f30018b4802403d9d4005c08005b38e900480221b95d0001e08002e392928c805008022f70387ec8004085baed00015c806e275950013208008c30e7dcc80a602ec200102080663b000ffc81680802335003dd48066080003d08002dd22ce01002001abc000760d0494003208823cd0000508310096ab000ae080632f01281c8086033e48005a08011fb002ad48042090f70001e08007ed028f7c800a1a3520003e031394000c082b6e5000134805202ef980068082134d000728804097036800020a966c0028c6972c00600800a9706acd48020080fb75005a748138,
  0x800043080009d14f281010808003d13d13d0827208009556c44a480720801fd300f278807e080a3210087dc8040080232f04ee7c80ae31b090002c0800679249638802a02657c006c679984001c080141b002e2c800202b0100010080020b07e690806e27b89400160403f8004a11f1c400064ec84800480c1c4800286116b801040802975006ee083a00806ff500aaa0800c08029e9002a1880a80800107072678804a26c9a4001c080005908001bb0300b500442cd314006405dcb4000e0812739002380809c08001cd00e128802a0804a6b002cb483700375fc00c8080006d0bc62cc08408055fd0065ec8004a2ed840048022d940030038d84000208618fd000280803a081cde90000fc80ba08001a30ce20880180855fe50000a880740803fbf006f808006083f49d00026c80041a2b5400180801d091128fc80020378e8004808072550036e8809c5919700018080048112e5c0803a,
  0x40954000a09c2cef000018800808007575c96a8801c080990d001500803808000c542c130800a1ba11c007208020a1032328802008059b3003278801c08023290022e0802a0816d8d00099c800e080335f00d45080042f8c68000e080cdfd000c7c800c14cda4002226397000720801867057e1c84d608016550b87e080d02ec8000056084f59b0000bc8018080a5df000674802e08e87d500004880ce080161500cae480ac180000b20e314810a080035f28d6c081bc391ad8000a08a951700006c809e082eff3000118800a08039eb000c6c80260a8a9c5000008802408010bb3a64f0804c081e26f000078803c080001d3170408078164310003232eb6400ee08181f10005d080600801541003d5080120800071053db4802608002ab7bc3208096b62c7c000c24cbfc005240bbe80042080020b07245c80c6175488007e05c0f400380800551048a1c80d60800251036b1082245cc4c8003408026ef0021608150,
  0x802239002aa8804401cf90001e0800bc301066480d208000e313813080340803dcf000bb88090080283f05bff881162b966c031c080229d01b7d4802406a1ac001a0545d80012084405100007c80283f0f9c000c08000c7047b44808621afd0005a080062329e8c4802e084598f0001e0810208001851b705c83bc080fa430003bc8024080032b005f3c806c5b11a4001807700c00d2171cd0001c08005d1006888802608004cf4818ac800608004273daaa08010080010d104280805408009eb77a1f8809638c52c0018055df400a204de68000c0206a0004430c208003401e03000020800a130292c4802e081d7710004b08048080219700234080261ddae40046407dd802c01369e803f60800c9500f3ec81ba24f1f8006208018fd000db480d6082050f0001c88020080489b00e4288064080032904e4b0804208198e5001d4c802a02bc98006008009ad016cf8800e,
  0x8e75b000aa118564051608014591a1f5081ecad56180054080fb2d0005b082222207d40006123a40007608003d15ffcac802c0800a7b0029e4800c08018c1000b6c801c18594c001e0817387000150801e0233c4007e371118000c080035f07bde080120800e3501ecb4802a2cd738003073402800060d79ac000808011590575848012080001d09b848801c0800359016e30802a0bc5d40044080157f0013848046081db3d0003a8802408023f3000a20804202907c001808012bf2b011c80320886be70000b880280800b3f16e34880c608002bd010a34806e02e330040c08000c70d339880480805cdd001c988386081bd4500029c811e08000f1080014b0232e1005602225c004c08001f712ee2c80120698b8001a08001b1008a948028760cd4005a1dfdc000300800841005d60802a05556c00140c3642900000480040c825c00380800c6d0780d4804e0800ec30051d0801c,
  0x69a10c014a0800755005fb08016080030101f734800c3598a40002083d9df000088800a4923540012080425b030c90801a081103b0001fc801002a90c003c083f33700051c80321c4d40011201e144002a081704100052880b6080146b0018f480840802273024adc800a12aec0001a0e8ae4001c7e198c00660800709116d18805008005818280e88040033d98043403160002e808002cf448570805e0803a1501bf84800e44b55800660808ad700ab44802208002b30056e8800609761400420800e7d019398800c080074b0acfe0801a06dfdc000a080453101c8a880200834213000208814208003ad08e1f481c8039ec400141e5d74006a080b49d0003d88018ca8af8002008000f103e91880180800d4f004d38800603cfdc005e4a6220002692053c000c0807f8d00f3bc80b808034810869c480060800133080031d062dc100420800a4904af4c802aaf84c8006c,
  0x666080078064a38015455a07001649eeb38000a022a7c04f23c339000082b3960004c080008308b9f8804435f240001686e29c00260b4dd8000c0801db700f6d080580800eb7001080802423b09800480800595005d48800c095080f000030803c08044fb007578815e37fb4c00de4b4fa0001c083a27f000048800851ef7800040801343003ff08012080028110520480500803a13000ed4801e09e02ff000010801208004c700835480c002405c004c06450c00061519f8007408051f5013f608084080674500f238814a072514049808005952103bc806408001c1096f84803801e43c000424e37c000608021850007c8804e08006fd097c2c80121b83e8001e5c6f3400540a2c2b500000c804e0393a8000c3f82b000180800a7fa3f08080482f2290008043fe70000a081490f00059481280819c3700014c8144,
  0x800869001f1880180800ab501f918800408000e9034860801801c770000c08009e39cd398801e0802875000594811608001b1539bf080164d0b2c008c082b88300011c802e081ab000a4036f68021c01b6d0001e080179f00bbfc8028080341b047394804a1d7d70004c080b40b006228800e06d7d400040801f51056cf480920803457010e7080de14099c000a080009508000bf789601000c081b451000108801e082c009000054802008096a700031480780801073004bec81f80503b403f408001bb00bd24802a06d230006c080161308d7988014083dabf00005080340d6cc8006008012c1001578801e2000007c898a48014384544009a080037700b7f08014080205f0dcaf8804628d43c005a0801499011bc8800c076650009c08001370413e88050083576b00011880b208005a70166ec813a1d276000660801b31002f54807c233184005c08e8dc0028116ebc001402c3bc0012,
  0x8001b125094c818607a608005e065f640020090188500001c818a080039707789880665150f403ea08003cb035c58804403be70003c0800a9f00458880041ff89000861e7f8400a6080096b7913b8821815d80800340803b390146a0800608018eb18f9cc80780cd2cc0006857568002c08000bf01ffc080347b496800b6101d740016070d40008c080b50f0006e8800408000d313ad60809c080189d07f818807e0800b7b00c60c8008080016f080058f0120950024aa3b04001e080c2cf001238801846c77800720801271398aa4802a08023f9010b108040080a3730088b0801e080050b03855c80a444e27c00960800f4d4eb840804c080690d0006d8842608004eb11306482dc08003972274fc800c07aa54000e720af000540802f570004e880be08057130002dc80320800557ad74b88048082465f0001e8808802e7e801082223a800080801615004658807e080092f00d10c802a,
  0x81070b000e04803019476c001a08000ad0800259064e99000a0800577080064d005c6500660800517013e4881400249c8009008003cb178b88829e08001c908001f709dc4502e408108c700069480300805ba301011480280801ff30f114c80422b9b300002035b24001204a15800280dd2380150403ed800568a99a400dc08066b500b2d480480c8a84009608025f90050e880660855d3f0001bc801a080b1190019288022081e743000684812008004431bf9fc800208098290002f0800a0805a7f000864800850eb7c000608356db0001a0810e59c0b4015a06cf900014080156b00896880240800e1d3bd760800c08004c1027148801e0800f6702359c803a08006cd006c4883aa0802d89003bd480362c9348005808013690147a881443bd960001808ae10001e2b73dc010a0800ed50a3360801e7e61c400463ec23800082afd48002a080122901312480100806faf0004ec802a080007f08004b103bb810056,
  0x800a97002450825c08529a50000d8802c080491900c560800a0d880400800800283081b3c8016d83ae0001e08025bd00234c8098088f23d00007c804c08000ef0299648242312268037e0829ff50009ac806c08000c7080010d087ba5001c080a17d000ccc8002083805d0000c8800a773364000c024684003e0be72000a608002cf00dd7c80c008011a700420c80f0080028382568480800801381002d64802a08003d13673a08010086d69f0000c0805c08001c10c21c880cc5e6610003a0800c770024b4801201bdc8006c08011ab013200800e08047fb00133c80345403b4002608030bf00d6f0801e0812515000de480ca08005d500606080f808000df080045d0197f10258080243d037e4082d008006b9003da0802e33c0e401280815605000d4c805a0800eb9003ec0800a8908d40026080092f0258e0801604d4fc000e0802ea3003398803403aa700036080142f06d6d4801a1797100034080e8e100010880060800db70073bc8060,
  0x835ee10007a88012d11bd4002a08003df0b6f3080180800083047ce080b8d9b6300176080ac39001984802a57c7f0002408023d5051298801609001b3000054804208024f5050fb88038080128f040c58801c08004a320c550803c1000049088368801a305c8400407b963c000608000e3016278802a04db5c0084080033d799b6c811a080357702d4f8806243e83c0046543c48006e0801ab100a8a4800c28da740240409a5c00fc3a23bc003408237f7000d748012080016722ad00801a0369f400420802db5001aa88082080977f0009fc80180800f5300333c803e0292480108080030503ec188004caae8000b4080da15000228804808029d7097ba8828e02f5d4029c08554170000348010081cf5b0000fc803e0801025043288817208008e90057e480681aac44004c372fe40080080e4eb000b748028a00d040020080004f02de74803a034ea800181579c800d4,
  0x8004a300fb04800e0803191085738805e08685d500006c800e08002f5014cc0802a019f1c002e080003d080062b055b9100184b97200006080109d02d3fc806e080007f067d68807c0800af303ff008008a0fb10003c0801da70154d8801c08009d926bec08020504800006c091307700002880ca08006b902bbfc802608005d11f4168800408004253a5e408042069d5c000c080b8d5003b94814623f0d8007208254e900013c806a5a7b6005c4076ff800960800b030c3a748006a3bf6000960803e6500f474802001edc4000611511800061c00940024c3957400120663d000360801517007f64801c080056516b71480c209e5777000008800a0800209080024b05856d004a08034ff0011e0800ab6ae4c0024080cb090064bc809c0d29240020066f8c005ad339d8002a27f694011e0835873000258806213e1040064081739b0005f480200801f9700d304854a0801fe10ba8b880b0,
  0x813c0f0031ac80280805c4701b744800e082a79d000328806c080290500bb308028081b8330001e08002080124705d04c80d034e144006e0f6c200018ca025000220800d8d00213c808608003b900dae0801e1ab0fc00d80800aa900ce248016080019104e8b8803e0997f40012082ea5f00020880340801f39085740806e0800463007304806a08009350106b0804803b100004a1c31b4006c0822e5b000134849008001eb2306f48192080c5510005708038036620003643af8400100a7304002a0e2e00002622bb14008408019cf01c96c806c08008f90068e480d65641380006081bf2300086480b608fcf0009a080903b00057c80740800125613244800a08028bd07d280801808a3445000030804a019ef40004080031d004734809e08006b900c4188036080768500344c80a6060cc0043a080307d0023d481f6035220024e080211314568480720801df9024920800413c4880012,
  0x8093d7001194807809108c0144043e6c0236081d44900014080fa037dac026609c10000dc081c3c9000108801208005f300b634801e0449b800960800eed12c41480260812a63001630809446c7e800d80802db30197e8800e594a540042080094f9466a8802208919c000e0827a99000db880100801615081288803e0800c895ea7a480665ff3f0002e080028108003a10150fd000c080122b07d60480988ba37404020803139002098805e242c34010a142528007013fe4800620f1b3400240800f470129dc80309c5c9c018c08000c50415f4800418507c00425c5428000208003590216ec8238080435701a81480c00800481301164803008001b10baa8c80240800f59006f24801415a024004c0219e4006e080021d1a72f08028080013305a3c080440807faf0017a880700800d03031b7880a8470538025a082c1950000648364080461300581480724591f8001a,
  0x805d3d00108c8002406078000cced7a0003a192c9c00720804e850005e880420800059cd026c804a07ab10001e38c42c00ba08000670bcfc08106095693500000c830eced908019608006b900da34800e080026900f8f0804608000e5077c94819a0cfe3001180317a000865730d4001608052c9007d2880205c3fd8001e1aa53c001e13e4100010080364d03303080240800a31003498802408021f100a8c0803e3170ec011e0800355333d68802008117710004d88082080019105229c801809858c0062056750000c08011c3007678805e081357f000ccc8036081165f001050818c0801ad5002b0881400800f4d0022588258080468b000a5880840599c0001c0801c2b0240488002c66de400366a6b8801980802c3500abc880a622be1c0006080010f0bd570806287583c002a0858fa300005880060268cc000408005ad0484d4804e0800e0900c2e88012,
  0x3dd7c0252080ece700084081a40800a5700361883e01bca4800100f9d0800360801b4107532480240704f40020080ff8b000efc801c08000df02b5fc80c866a7ec007c01ffbc00ba08018fd0069f080a412be88000a0800a3d3b8b54800808042070016cc803c08006170260cc80581d4b4c0020089f03b00003480060234500004080affd0001f8801a08017411da734800608003597183a880360276bc009a317d18002ab5f884006008004b100362480144cb1fc01200800527013c6c805403d684002a081cc0d0017308058080003d08000f1195d81006c2f695805a2030b840012720740003601fd2c003608002412880f88022738edc0006ce77f8003c080116f000de0800e081a8e10000bc802a0cefb0001ecb2b4c0042020f30019c100002908000c1059599003c08198f50000c0807449f348015a080031d037734803208006d301eac08022,
  0x8001510272648006019d2800146858100024084d68f000058801c080c6cd00039084c203546c003e080037757d07080b40d78580066617aac01b608079d500191080780d292000060edcbc01e6080127d00aad8801c03e6d0001e08002590139bc80320802851000970801cb592a8000208000b3080064d033e2d001e267a88001008254bf0000d88032028954000a08428db00006080840824313000078800e080aceb005cec80b825404c002a080078d6bdbb8804a0807a2d00057485e008014a100269480060ee068001e170bbc00420800065080038f062a49000215eac40078636a5401c21caf600102081b1f300017c801e0abc20006608349af000784809408001b70b7bc48014434d74002a0800b230b14f0806a080011518c4bc8006094af35000030808c0b2148003a01bd74000c081f4ad00042c8068082daf3000554800a037788008c08036cd0013708046,
  0x817a7d000f0480280800089023de4802a08003fd127b9081b63f88140318080017fa67b7482a008004490038ac802408197330004a480500ad8e4001e0800455356f308024345b68003c4dc9f000420833b45000064800c1921640048080027700a5ac80040801ca319bb4c802cbb261c005a074e30001099afb00014080b50d000608805a4f4d14000a119be00092080058f009e2c803a08016090333a8803c05d5d00006080095f006f84807e08129fb000288800808001510e8868807e07ffb40018d31624006c081ad89000f648066253f180082080006d09db6c802608083dd000c08838e0800035241cec84aa09a63d500001880360804d950003b4804208286b1000138801412f67000101da5100026083a085000074800a08035bd001170806e02d1dc001004df7c001a08001fd0800359022f61001e20efcc0072032180003cd9a818003a080299b0270848078,
  0x318d800660802e790007148012080042d07822880f88c85e801ce43e3dc0012080e8eb0007a8802208000c1080013d05ea1d00780cff840014080028d08004c7006bb5004e13c8800034049ab800ba080002f3556ec836831003c03c60800b890222e88040080083f002688806027ad88000e08002091915ac801001d07c00060800827018b4080ce0fbdec00280b205c00d202e77000120c50dc00429c18a8001405d560003a1cfd6400300800a5701764c800e165dd0002e4c6b84002a0802417001d4080025bfcb4005e15930000363d21d4001e0807aa10015a88050081f8a30017f8801095764800028a2294000a01ab8000300683a0001a01f6cc00220ee8d8000c080329f00a7d08050046af0001c01cd58003e080029514c6fc800408064db0002348096100003b4107d881b608003358434148164,
  0x800685002e08804a08016930979ac802e0ae738021e0c619c0118080385f001b6c804a08018351d822881a8080006b080009528e5290074085c6470001f082020800bfb00b37c802022dfe4000c08009ef017d3480d0b8275c003e24bd58001208003fd04fb8c80540316fc001c0835a230000e481680808fef003c6c8084080013303237c80141248c400100800fe900e6648008b315bc00522682c00020245300003c21bf98008207c83c002406ad9404260800b3f598cb0845e1a5da4002e3151f80032080d34300012480542578dc00060801ef70145c0801008000650c7ce08008080028700f65080220830bb30004d480209bf8f40024080083fb4f9c4809a080148d01b75080080801ddb066e80809c2f5bc80034767fa0006c449988006019fe78000608000470d16dc805a1c7d48004a0d4a34000a146ee0001a01a37400ca,
  0x80002526e6c88078080474b02437880d20800bf52a897c8042080042d00a0e080300800f4f006f0080d4023108000a0800029080015d4afa55030005cf340024080036d6de3b481140ceba4009c63d29c000c0802b69011c1c804232a900003c0802867000a388002080187f00b374801e100009d081b7880042397c000140701d8002403f11000cc0c6b780028583548003c082296300057082ba3f5164001e9ff140001234051c008e0865fc90001808060081752b002640807a08004c10696f4805e080033548fed0806e0374bc000a0658200032080a28b00199c82520802e5b05c7288294084ef370000b0819e0c8d04001c0800dab0c3b7c803008002870089048002224b88000a08001330d4ea48066b41cc800060895c5f00006c80ce0803611000590801c08000fb080028103fca90044082d5a70002308022082959d000084803c0805ed9000a448006080033b03c43880624986c40046,
  0x8029d500460880180801079037cc88036083633b0001bc80420801e8f011b38800608006ad036cb4807808000c7172464801208002ab006a988020080bd71000ab8800401ee7000380800119121400800a0800db70029ac80f8080cf65000df4802e0800259897960801a02b3c401200800b7b0b977c8258080065504d23c821441cb2c00180bb4c4004a0801af3002510800a080099b01c08c802a08000e3035b08801ea8b34c001ebde4f000feace94c012608005c903d8f882880a0f78001c0800ce30040208032253e04000c080014b08f53480526cc600000c08d1c2d000018805406a140001e45f0cc000608003972f88a8806c088920001a0801a05027c74802a198db800904d8a48004e08005d1003a9c802826d3fc00b002b48c014a067dc8005a61e634000a122790000c0804787000708804e09bb4400a25bbbe8000e08059db0005248022,
  0x8007c302c894800a2337780062080a40f00056c811e0802dd301a32880380806305000398807808015c5000a2880a008006b90063d8801e0800b8d0de1d480142bcf6400041e9e940030080065b006bc4820001a33c00640803277001434813208020b9039030802c082f12b0001e880d0056aa802a00809929000dc880b408002f92bcfb08008080011b0b55a08016080003b080015b0d9d05001a484cc000360800dab07c6e480060800c0b84ee788018557e78002e034bfc008004214c00d21864780064b0f550002a1649dc001809b4b0100000c80360f3f600020080b26d0013608438424190012c08f785b000028802a08010510e7f94802e090e029000018801a080026b00890c801e13d308017a62f9cc016e0814e610017c8800a080016f0252e480181b146400bc036524005208fd7800120511440002129160000a08252400200800821687e24800a,
  0x80042d00825c814c090ab5100001c8366184ff0022008355150003f0801808000a308007c901ec61005a8e929c007a08155c3000b08807c0801b2f0e79c0801808000b3049fb0804e02a8dc001444b5ec00221f3638003c08008c3017f10801a5a53840090084a72900009480422b6df800481981b8003494f74000384bca30001608080ff00105c803e0812235000c8880c6080009d080016f134c25005208013910192d8801e08005e7019494809e08040b7047000804e03df540262175b6000b61dc53c056e09e89b3000018803212175c00160394380080080003526fb28802e08021b307602c80060800c0700342080140801c3313b958801e08040a90016f48036a551700028297cc0001a08062d70085b480360811975000a608024080100f0aec88808808000df0800347027949003008007eb6c6f1880420801741008c9481da65115000f002d93000c80892ce70000408006886624009c,
  0x87a6a100003c80b6080402501445080a202659402d60800b93268f4081bc08052e5008d388108089e48b0000e8800c080259d002260800a02d8ac0014a2529c000a1aaf90000c08035a103f528804e1a9f64006c57e73c0036083c88000c082fb490000c0801a0800a85050834804808002a10f127c82445c24640042142a10001e080826100879c803c080076100555c803608283b5000090803e2b0abc00e40800ab501d2b480f0738be401c808008c302be7482fa0921f800042ffca0001a0d3ff40048080230300542c803001cc3c0040080009508001910cc4450024080194908abc4800e275318002214d8c4003e08002dd02a6e8801e08005810031c4805a0ae7b8004008276fb0000a880140800c4105e3c08004a1656800cc07f5600084306528001e08006c50096e480240850d3700021c802a0804bf100174080300aa8200002c4e16c0154,
  0x7629c017604dfe00426044ffc00400881dc00601d174400266e6f48000608127b70000f4801c0833acf000084805c080ae8f0017b48012270668004608001850104ac802a0803d7500ec5880188d97c8006e0f2d04007041c10c001208001b70276a8804808001b123089881260800397be2eac8036249c90002c08019fd003f588052212304004a080ee670003e0807c08003cb180888802a01af4c00441ffec4000a080538301b888807e01db440056229910001c9369780386080011b0275d481840805cdd000d7480120592e00030080032b00480080141fd4280070b1dc0800360800fa3000e1c8050080af5d00136c801808004cf068e6480be080051104b24080140804b31000b48805402d470000605ac4c000c0522ec00be08000df01bf308008082be5f0003408172080043f097f44803e08011e7000fa0810c080045d12e1a88156,
  0x526134002608005e702f080800c0974a8000c080018d00ac70802227279c001e0804021012450807a080065b03e83c804801988c001009e3dc001a087ae800120805323002edc80f6089cc800de082eb6d0000dc803ccda7bc001c01e84c0056080010d47773080720801db7056164801608000830fb040803c080028300b928800c080052f02ea7080c80af2e0000c0c2cc8001e3adb84004008e4dc0036080166d0233a080de4a3dcc00e6081f11d00090880e4385910069a81f6cc001208065210029b880260800cfb04d2948028085f7610000fc807a0ed058003408010031ab2c0804e080497301bfe48054178ca40038080033700dfac8034080486b003e64809208007db009580800c08000fb025aa8803c17f1b0002203f03c002408017632a9b1c80262c708800225f1b7c003e2b68980178081495d000168805c0816897000f108052,
  0x8001e74891b0800e080277700064c80640956f4004402b78c000c080143b006794807099423c0090346adc01c2037638001404b700001e08000fb3b7254800a08016450229b080243a8be8001e086420700006c8006680e200014080038f35b85880220802d6100b79c80141ce46400a85fea84028008016250411b480021618a8013e080109308d1f4801c08024c502196c801208000ad040260800c0832923000528801e080032b48455480ae058b900134088710d0000f882041a8dc0005e0800751025ac480f208037010227608088382a70003c031a8800140800509013330805a05977c006c08030cb01466c8064b80fbc002a080035502a738800e08000590ab3f4801008015c102ae7c80020816501001a38804618ba24004e08084e30005a080a80956577000030803808003ad0351e0803a08004a31d01cc813e1e78f00404100003b2a8b2882aa3f4ddc0084,
  0xc4640004205b564003c08059d1004cc4805e0810133002388804e0803983008a0c808408019ed0600e48008041e240016094fc8002608016330e4e6c802208006a30036188038075418008a2e14bc005408356e10003f4800a44e8a800ec080ac7f003380807e080013d5a18948012080036d0e7320813e2d1f7c053a0af03000040818e4b0000d88042951d2c011408001b1020f34803cae9d5c001a080375d05357080183d3820003a08035c304836c8002080010f08007c301388900100803a670480a8809e080c51d0008b48016080060d013ce080500805b1900604080a008001ebd1c400804e200000789d6e480540800e7d015c248218080149f1e50548010077c1c00620800b6f12ea988006059ffc003c025ff4003c0818f6b0000d4800a08c1a8d00001880420954f31000024809008467a700006c80c20801c7314cdb0801c08198bf002418843a08007db8dc61c82280b49440010081d0ff0007bc8012,
  0x206b9801020998640038d48f8400781cb1840046080266907a988803c01b6f003e4063828000e10000c507e3dc800c080652f0251fc802ab33b000264c461c8027a0800aa90bc88c80e60801e4f0008a8801608001d3d0b894801810000a701c47c800e0801ab106eb0080100800e5d0505e0802408000590f2238804a08e2a2100001c80300800b230279a480940db54c00800cb04c3000004801e052f4000284eff90002c0b0648003008026ad002a58800408000ef59ba10801208002bd00bf948006080004f1056008048080f6970000f083f00800c2f0068708312080243d048f2480c2080077300a5f880f408000bf1c0800800608005cb003c9c8002b78d10005208109db0007a4805c4365a40006080083f077998808208200e70001a4806606dbd8001a539c6c000c08018130090ec802839635400660809d01008790801a080155f00326c804204ce38005a0800b9b00524c8012,
  0x80083f001b7480586ada0c003e04099003dc08008590aff68812005e99800361ad924005a155688002c150ca0000602b054009c0806c5b0155548016049350000c08000e57cd11880aa77e29400cc08003738b493c8018082527700023c806c97d614000c5226ec013e080006b12e03080840ab77410000088016080026546962c80180814b85001314802c042134002e0f49f8002c095960009c0cc118000a5a8f4c01d0087970300011c801c08006a300981c801e080007144bb0080960802bf9008c6481ee0832e190000b882c20808ce300210c804408006cd0244fc8018081df270002d4803455ed8c002608005957b8ed880ca0801b2f000a5c810a08040df0118a0804e080629f003c5c8064080017f01f8fc807e08028c107a100809008000670d3920803e080c3e3000334800a465870004ab59b6400221f3968000c0800047080009d08f8e10014080410b01c7c88040,
  0x800c73007cac802888212c00265a651800ee87177c00c00800f4f0022ec8122148c7802bc08001610835e0805008037750088408078a33c700016081ea010000fc807a0814e7b0000d0801c08038350069488152c4e17c03ac0800305080035f02af6d001e06a2c0001208001eb02f22c8018080017508004bd01dbed002a1be3e8002c0802795019c40805e080149f00786c80620801835082b40800a083af3700003c80680199dc00180800335268c04800602126000305941400006081121300077c803608103bb004e88806408022e5066000807e08000ef012d74814a47c790005008000f1080024107b471006a08022250006e480e6084f93f0003508162023ffc0160080019900c42c801e080017504e57081a60802f1100883c8010080050b431a9c800208000a70410008018076f10001e9c3a3c000a069a80001e06d05c002408000b50139d4807a308498001234153400b87be25c017c,
  0x239fd400640cda1c003c09eb2c0038078eec001801dcfc0058080549d000da4800601d508000e2527c4001e03f4a00028080099b0e4690824208002bd03db1c841e080823300135080140954b80096c4b44c002ec41ee00002080010f09b41c8016080a001001290804201a43c003c080015d080029500d23d007a0801c8d01064080f0080582b0003a080a0080061702f0a0801e08001cf00d68c806208013f92c25e080300ea7c0000a39fc0c003e130d30004001ba5000960800bcb01329c80f801b374000a34f680009808013ff00b7508172080158314d18c84b008006f104929c80a401dabc002808012970ea6e4800e2dbca801f0378378009008298d5000138801a025564000c023014001202ed08003607ef1c000c0801d7b001ec480100801a5108c51480020802db5000a40802e080096bd824cc80540986a2500000c8014,
  0x103e3c00140879bd700004c805a0a38391000008802208001b100a3ec800809d8eb5000014804608000171641a8813e0800f6b0574bc80e6092000004808008a5006b30801cd5e628008412b5b000b408000e91bb3b8812c081adc10000f082b208015d7013fec818009b88c014a080072702cd48805a08076b70135fc80142c524c001c080c065000a7480440a0b9d9000014804e08000a72a4ac0807208025190037f4800a08270370002e880020818c9b0009ac803608002c556b9788036052e64000a08004430049f8809205dbb4003c0801b6b08086480229b7b2800200801f9700648880040802a5f00e8b0800e7f0b1c00300f8d0400300802e0d00208480a00820f6b000fcc803219847001da08130cf000304810008076df01a1548020080004f0f36ec85d00835ff50005cc8028025a64001e080016108003fb00c0f100c00800cb901c6b0800208004cd05434c80820800fef012dc88048080007f09e808801e0809ce90025a48014,
  0xbdaa600030080055100ec0080243a899800b808005b3095aa8800e946da40012094edab0000288022123ccc00ce0800ddb08bd0881740803c6b00bec0825e08010b101459484121d3ee000180ed870003008b1d0001e31d1e40042072d500006080644900168c80d21a5e60002c03ba2800d808057c5001ef88004080018d0800313033ed1001408008290070888078052d6800068e9f9c001c0813cbb000dbc800c082f597000324804e08011fb0042c0800c08028f700baa8801e08002bd2ed30480080e1314006c08000d306719c80cc080ce93001754802e09de90015c0801d0901615880740803bd7013c7080600dbfb00064080007f0560b880c8087809d000028835e08000830337ec8002c025b8008a08031d50025848172932820007a080c491000814805808007db01056c8030d51b3c0054081076900561c810a05c8a0006606abf4007808370db0007b48010,
  0x8394fd0003e4800e234d600022120f3c000c0809f37001584804a080022d0147b0801e08015cd0f3ddc8034021da4001e08000f16f54f0801433141800340f414002580800ad9010a708488057e80011e0800dfd123f2480021cda400012261334001e08011831624608024080755f000e188028080026900d218801a0831f7b0000dc807c08009850017f4801807d034007a0825fd9000b68814e0803a51004a1c8006069c3000080801ad5002fc0801e01f7cc00040a1399500000c80503e83f4002e4569000038200dd0004c08008ad1b8c58802608009fd0018bc819c080160f052d64855808008e9036d1482960800151023f7880520f46740012080122b413bb080a4080472f0006f8800408001f708003a10319810024080800f000498801e08187610026dc8036080470f027750801e0a94dc00380685f4000a0697b0000e061aec00100309fc0014080824900149c8006,
  0x8000b3014c80803c0800b990124a880a8081bc91000688804608052a5007b5480367413c0002401bca800aa0cbfbc01600801a89017afc823a08000b50800107044d910180086a29700009082e8075de000860da09c003008036e9015e1480520800c9d004890805c1624880010ad725800120803d7905dc0c805608029d701f0a8804e01bb740006084cdcb000340800c08297370000c8800c0b4470003c09c3715000008803007eec8004e08017b300167c800a08017e1001c38808c0800ceb2b68108004080224b011718802a080078b00bc94802408038d500adac806e750530000a080029307aae480c208001d30112a8800608b2be5000064816805c24c021c0800355022b1482dc35510c00d00242ac024e070df0005e080524b013a0480140803e57001364801808019db0085e480160d5570000208065f3000bfc802a726d580036adf74c00241a08e4003a08005ab0062d0802a,
  0x80227f0027b880360804e3d000824805a63cef800583db0a800180800f290041b8807809079e7000018801801b85800145b36d000409f61b000bcaf395800409758580030bb21080024080144500a170805a1c11cc000e0260000024817b68001008001bb022f988044080317f0010308028caa7c000080803259004e7080160804a7d00063c80300bd18c003cc9cad40090618dec005a080001d0fff1880420199ec00180e9ed4005a01ec900006086caff00003c802a0800d8705b8308024081e5cb00094880fc1ccb9001e2081b4330004cc83f0060964004002a66c004208188330009d88090049cf801b80ca7c800060800a8b162254801c0800e35003fcc802a080152b0d7a008044186ba800100805d3d0066d8803c08011a500966080244995a8002a0308ac001a8a3d7000225028e40026,
  0x816fa500135c80a80800ef9012f84814402adbc0600086ba6d0000b4804e0315f000920d79fc00f442ff0c00c0268914008002a8fc001004659c0018080048101d58c801411cb340006081adf500074080300263600006080033b080037300770d001804c864006003c02c00360ff7d800780baf88001c0800a81007ad08068080016708a100803a08003f100ee4482365e9ae0004cad92f805ea0814f1500088c8018022954001c080052703186c804a09a95800400800a1f509d7880fc0800d2b6c0840800c08007cf003558802008f970f000038802e1393a4002c091e8c000a2504a0003c08013f301c7588060080350904003880260800e1d054d0480ba421ca80028080184928d898803808085f9010dd8803a0800cf7140574800c084b87b0000b480320802aeb0115a8805e3959ac00e61a53d006f00800223009bf080640806c970036d88008,
  0x4a9a60001a2d7dec004c02325c002408007eb06c96c802012df64003a0ad0e8001208072170014f4803221b5f00034166458000c080059305e3b080440820c950002a880180484d8000408bb71d0000308038080008308000bf17c661001c0801ad515b178808408042730062a0800e080006508006f10240d500166c8dd8002a1243a4009e04a2b801fe0805a9d00058c82c42058ac0358080122b024bf4806c20cb2c005a0232c800060800eb1207d74802a176f88000807c558004c08006110faec080260811bf1000b1480341d5e6c004a09ba98003444ecb0000e080124102c0cc8004050b7400360800233047100807808008a5c6b91080b4350cb80032a3501c0010a63f8c00b6185858006c037760000408191690000d8802a0ea5040026080fcc50000e8802e0806e1700fc24803e08030fd009a60802a44977c0064,
  0x2ebb1c003c0811b13000a748062097c29f000010809686d394004203eb4000063eeb7400a608000a302659880480805aa1000c48804e081eebd000744804a18000079ec1c8802e093c93100003c801e0645f000200323f000dca5cbb8003c1d292002b47be6c8042a080005305ad5c800c0811f7d000174801e08082d50012f08078080736100036080381ac6900010089910003c0d1bf800da1b511400660801a23005548802e0f0bf4004a1997f80006587adc001817db0c004e080031d0dcfd0804c08001a36f8b08800c080061f127320801e61eb94003203908000300801edd0084a0805a023f84002a5d86a8000c02110000a608e2e4001a23d68001d4132b9800163eb5b4001e01a7f0006e053f6c030044135c02e6060ca800903b4a68007201f61400d2,
  0x1f8b28001201cf2c003608002f5012f188050080c149000308809c424090009602e46c04600215f400061e7ba8002408048f702b2f080548994180092080065b056edc80040987b3d00000c802608002dd08003d700e991005208000fb01731c80060800107018d80c04e0c30cc00c26711e00136034a4c006201b350018008016a9001a50810008001cd080022d02cf11004e080175d001f14806e0800c8308b838802e44d68400320803d79022388800a08036110005348086296798000a02f8ec000e0803f7d0003b885b2c3ba04004608032f30804a880540801183205ef080420801cc9001cd4800e080dc27000250809a08003a91bfccc80060f2970000e2804a4006002449c002801ef240036080061700b5f8806e0801517097084803408003a102295c80860800655434eb8805e06b2d4000608004551ad780804208025f7008afc80022601580288bfc458005e,
  0x8003df00505880061de46402300801bc5000a3482d601bc10016808000650de8008054081b1630001e880243fad900034080222b02ea28803c12969000062de0ac001801bda4004408019c7004d6c8022080f35f0004f88032080ae4f000cdc801ca6a93400421139580048080125f017ef8800e0946a37000034806c0800b8d0056e4808202ce80003c080d3970031c881cad9da8c01da01ebc000d008882eb000060808a0758dc00141f74940040080045d3736bc800e01d3c801b408014bd00c360839e08002e30073648012022280000a08001a302e5e480060832281000120802424cc7800620802d3b0124248042080011b0977308006084441f000514801e05cbe800460e60dc00301f7b2c00142522d400be080074b3643f880aa02d25400cc0800dbd00367c82d60be2e00010080153d0054c080081248d000120806983001c84800a,
  0x6ea3e400e0025a5c02bc0801b050cf4ec808c059da4003a08000d301db50804a48850c002285e168006e080b9a7001b748028085071f000084801a0800cbb00284880180803a630013288084081068b000320802801ee1000b60eb024015679c438019608112f9000744807a1e7928002e06c3fc00360802359005fd080202360f0009a54ad3400d8c4175400240803cb5003354803e3769d803e4080b03f006aa0807809cc9c300001080600800f59355490806c0800e21006628801c080e951000d20801e0800067302ab4803208000a70800133124e41007603543c005608005cf108608800a08010c9006e9480120801bf7033cf0801e59d66c007801a844001208165b50005a0802a0aa696d00000c815e080cb530004f080703a3650004403831800e40285a000040802b6d001e48800664530c003c28152c01161f97c800481602880058,
  0x8016a91a1558804803b47800560c43cbd000004824a08246dd0003d88062080bdeb00019481980806a9300597482ca082663b000b20815c2c9c3800420803a5101621c809a06d4d000060803edb002ebc800c080a5a9000a8c801e08344110000f08014087fba90000c8803c4e895000225720ac001201c1b80096192b7c000626925001c43f9788000c1987d00034162a68008008051230009088160985308024008006a1107688800e029bac000a08010931836188008080d0130007188034863a60005008006fb00ba808010080001f52e72080360804639000a4483a87b3c84013e080325d02cc28806054cdf80032082ea2d0000a4801c0802bbd0b2d1c80080289c4003608001390800233089871003006e29000161ba7640062cd8a00003097a720002a080aec5001024800a08ae28d000018802005dd58001e03cfec002873cfec00cc,
  0x8004690050208052080075501c9a4800808000d32a973c801608008dd202980802c08003f1611158802a080092f002044808a08055ed0018408066827bfc001861582c00043dc134004a01b088000619946c001e081d203000b60806408006410033a8803c10d16000920806409003bfc803c080406100050c802ed22c8800300467280060979ba800d80800dfd1b4e7881b00801e9504ea0881aa08002c500672c8306354a38005608003ad1c387c80100ba8f4000e28b850003c1194e800060889c030000a4804e0806155016eb0800c39878800cc906160003c0807c37001228803408001011cdb80804808003010855f080660800b7b0048b4800e08271210000f88070080011b5e747880c80802a1303e5a8805a1315b4000c0814d55001f248006080032b13714080240803ec5019cb8804c080b8930001e0802a0be3a4001a08001850d4c6880460cf45c00140ca2dc0016,
  0xb52cc000c08002c59d470c8048080055701ddb480aa0803a67060c88800649e46c003660ee40000608287930007b4802a1e24e00112080037101155c817c08000ef0dfa5480ae0800097031388802892539800320808d5b010f8481900802eeb001d7c80fc08005bf00300c8086080010d010570808201e9b402300800551004c948004052d4c001408bb7c00be081434b000a80802016db4000540804717005b5880966218d4004c0800059080017f0833c5002608003e5b27be8802807fae800840a07d000300c6d50003208042d30449b480280af0a4002a01b55801207e81a8002c100003b7806108042a6b01400821f6ba800200e7928003a0805e21007e0c80d80305c4004a01b050001e0809c9d00a02481ce08014e7003688806c081391900310083a60950fdd00000c80020f4af00022026d84001410000b51da094801008046d30015e48062,
  0x8d8c1f00001880060707ac007a080004308000490705090052593c1c00148d446c00420d8238005a279814007008212cf0009248008049fc40448080068301ae44801808001250692f48036029ef800b42423a0007a5477a40004020d24000208009430258a0803c0809c7f00048880d294f91c000454a08c00080f0664002a08032630012288010aea03803ba08018df000bdc8014020614001e513e60006008028310885e08022d716840050307b5c004c080047f305b748086080a8d700036880ba0800eb907ad8c8058029fc4002008023530302b4806608d3e800b2224fac0138089da11000054802008020e301ee148024070ef400120ed39800640851a6f000120833608000113daf0481020800425005df0800608019c700fd2c802c054e54005a0807dbd00078880880875dab00013880560db4840036269bd0005e,
  0x801bd1021224801c080033d39945c800608507110001c880b608000e342abbc804e08023f301ada080a6434f4c03a808000c705c5bc801801fbfc001a14bd60001e096e773000014805e5f8b7802060800c7700187c80c40800a9f00480c80b00801d35002f8c804e1744a800060b653c003408001df00b34c80140807a7d00026c8208081cfe5000ec4800c0a11540012080968f0098d0809e080b8b7005344802a13be60002a08058a3000644802a0810421001588800a4589dc0008029534002a08008f90034c08004080004308004fd0387a9001441db900084082b69f0001b88304080035f01110081a0080003b080004349dfc1001008073850064e081dc0667d80048082147f0003b8800a080b4e500951c80242a702c002c030d1c001c20ccf4008458821c00601b210c00a40800aa9013244802a49c1780040032d1800c8091dc802805aa45800746db4900094,
  0x35c9b4001c080ae050005dc804408107b700112c80100805bf1029754800e2ebf68000c01f0900918080026504f700801e6759dc004208000df080038f033441004603513c002411f5bc003e0f7870007808002cf7e5800800a02b7340012123f18003004114800420800f59001bb4801201c440001a041a1c001e08006470052f0808e0801f0d02c13c800e0805e6902b2e88022143094007a08000a3038720800409fa7af000018801265625c0030047cac00180803b39058614800e08004a3008b28802426cbc0001001c3e0002a08012d100167480121b55f803c2080e83d0063f481b0045854024c0f9d4c0094add84c00140810c8d000c44800408018551abdac80120800a7b34545080d808000a3080015b35b681009008000df0800191013da100200800745004d20819e08019cf1915b48040080521f00588c8012100002509d440803c560478000c080def10007b08002,
  0x8006ad002c6881000834d83000078833c053a0000f205896c0012080cab5001688804c08002d739d920801404ff580022148b0c0048020db40030080242909ecf4801abdf6b0004c0806cf5008c2880120803995009594801a04f120000a4fbbac001a081f42f001798802201d304002c082274b00016480220802527003078810a0800a7f26dc1c802a08003f5039cb08078c39ce0004e08018c10087f4809c0807bc7000cdc810056610c06c012b0dc009208002a1008918805e0878a9d00005480020800be105e26880045f7d2000141f886800127b49fc00280365dc001a100fd0002e1794fc004a08129e50016a08046080035507bc54803e033388001e0802f2900724c8028020f1c0044d766a4003c0809271000364800a032628000208003290a5e24800c6992bc0064080bdef00017480560800167027a2880065f002c006c,
  0x839edd000070801e05135c00360800a670a3d488034080029301356080a4080033b00aa38801c02fca0002408b48b70000a8806e0801813003d8480280800fb300e3ac802a05953800140800d5501ddd0816252dbfc01d410208c008e17adc800540800139018f00805a0dbb1c000c13e44400a82d7c44000c06fcfc001e0803f7d000e108030080089f0060f080c8032260009c0b0cfc100000880e203159c008008129c00160823153000348800c0800b3f079020802a080098f00537c803c084534012246b0b000943fc37800ce08059f50043c481cc04d75401e66564d8002c083d7d10003d08010081de4b000150804a044b34000c08001f700eaec8016080f0a30001c88032064eac00300805f570066bc803a03c420013a2a8614010c132b9402520800335008010801acf94b4003c04ae340058087dd2900002480ce,
  0xb47734006c08084ef000b7c802602200009880800107015690804229cb14000e0800c2521e230800a080c0310058bc802005c5940030c61834001802057c000c080202d002d4480063428f80016032904007407ad940042081a6d70001108018101980000a2f5614000204553800160800c83001a34800208dd18003a6555fc00320cb920000a16ca1c0014080958f00f5748058080052f020094800266bdd00034080017f02bed880440805b0f01078080a008222e90000c0801e080877f0002c4809e08016450043a8805edae50c004408001b70e3b94806c08000b501b83c80b808044a101f32c801e08000c708000fb04800103c80800fa100d450804693f5dc001a08070c300995080180802bcd00818081d2080152534abbc80c2043b88021c024ee0000a0800fef00630c802432c6040038080a2a90008a4804c0829c23000bf4804a190418003c,
  0x802b3f000f2480900800095089ab4807464e094009401b57c00142c9474002808002570a87bc807408003d701eefc802a01d060006c06fc88000408020b904e900802030ea40000605f12c017aa295c001500805d550002e0819e08000c5035134802a08069f70014f08048080075522610080160800923665a0c80547e14dc002a08001fd08002bd01141900909bec38008633cc74039a1344a80054080144d00975080120800907ce67fc800c08007730155ac801a080046303e4e0808e08020ab000804800c07b33c00364b53400084d9f698006208002337375f480f408038e10004a4803c0800dbd002a84806e0535b80060070fd8004808002651a6f08802808018f51e34f8802008008e10107088064087e55f000030808a08000df016044800807586c0004080002f080013d18f835003e3802880024225560000a357fb400b608123410001a080781c61300046,
  0x800095076a2480102da65c00020c7448005a08004bd003944801608040b101dd18800c0bdb4000060802ccb055b54804e4160880014080479900dc7080480800d2d352960800a0800b290044ac802a08000290af1e88186080075700e21480ecd458d4000406a97404861e3c00004a085890100004c8064476ab4001a06a6d0000c090b1370000388084080002b4493b0804608088d3000b1c809e0802f8300a568812a1690a4004a08072550012e0803608003350800548004086364000c08077e10022a4803808b27c009698c0d8006c080099b08bfa08024178288001010f068002a08a152100006c80b608943490000b88028080017b03823881ac0a58bf30000108100cc189000ce0808ddf00040481f00800d2b03f00c82d0083cb0b00030c800205b6f0006482ca8800062ffb14005a080037300712880e64d765c00162067f0002c068548000a,
  0x822840008072cac000a081e2230001f8809e4e6c2c008e08001b7080023b055e010066337ac4002c080f763005efc81a4093bcb300002c843e080051700965881da1e8f9c00526ce9400018080007f3d7850803c08002cf0800397017149006e08bb7cf00001c800a0be7880038226ac8009402b7d0000c456078000e1ba4fc002e0802f27019500801408001396744b8807c0802309000c60806c08020c500148880965b695c00020d6f5800220fd1ac001e4772880048080003d107ef880020cab26100000480b20802ea5001c2080021b883c01b0a8bc840022080006d136c388060106f9800360800b2d0034d48054080085d00636c806c08000f102ee3c80da074b48015a0801ec50113f48050082916500025c80b272a9e0006008006790223e0810a9636dc00cc0fe77400820800b1b00d470803ca25bc800180805e4500136881ac0813ee5003bb0802a,
  0x80007f030c00802a08000e5080023906b06500f608000670800293065dc10018080001708007370dcbf1005a2eb18c0006080135d012330801e0800f4d00b8148014081ef0d0000ec800a08005090147d880540e41500066a741ec000e118718000a0801979002fc4806e08dfad100003881cc0c39c0008c080201b002ed88268055338020608001b706d724801ea84bb0002a080b7a90074b4804c08025070082148008035f1400064c3d680040365688005607258c009a0800101017358800c2359b0003c7aef68000c08002e3d01400801e086b5d3000024801e7af088007e02442c00ba08011a10016c8818e33f2ec02be080007120078083ac080565f01378880120808e8d003b0480f208002b36731208028080008908000e9173a3100247badb8005a08033250033548030b86d640014c1054400900805209000674813643e0c000600800047080037111cd01000251181400182ef67c0028,
  0x8001855dce44870e08002cf2cb810809a28f3440018093028900002480260968c000182d97d0001008368150000f0801e25c4ac000c080566b00471c800c08eca4015c080150b04a0dc8042080143300934880ba08048130458ac8074080230302731c801c082f1df0003548014081961f0001ac80101d3eec0032818108000603c9ec004608901490000f0800c0806fcd01900880264544bc000a0e5a88002009e068002e33ca2c00ae10000bfa0b78080800834adb0002808016019b6c00323d86100076223314003053690400cc04a9f400620800107023668805a296c9c07240983aa500000c8032081ce73000178802a0802a5f0963ac800a08174e5000780805c081c4db000098800a2efee40012278a30001808027af0145e08014026d8800900ecdc800040aa850005008016f900a570804204cf6400de086c8470001908118,
  0x8003cb07e144818e087198d000020818008000c7034de080821dfa8400800800b2d001a548054080572301708c801c0801fd300330c8002080356500090880b43493f000280813edd00054080440809b17000bf8801c08005ad04ce00803c080061702eab880120849f8d00018c807e08053ff000a68803208018c707b8bc8010331b8400020802eb1000ce0803008043cf001b808058080009d1e65d0802008001910d6f10806c084af4b0002d8808e03b1b4011c9b59dc00fa08007db36e91087760804d6b0039f48054081632500014c8040027fb4000c03f504001a080a765003f70800a0800b1501a16c80309c5d84008c031fe4002aa51f90001e5a7954001841ccbc004c08000c7080047f045115003c08a31690000b4805a080000b546000800808001b192f990802ec3addc00360800bb901b5e8802c0802e03016ab0802e080150500110480020b04500034080110508c77880d408029ed051e2080423a4a9400a8,
  0x80006d0372c080060250bc000208004b1018e90800c082538d0004e8803c08201670006a0800a080149900d974807e12255000c60802eb708268c800c0800655022b3c8080104554002a080014b014078802a0d963c003a0800259c695d080503eee50000c0805b8700038880e210d25c0002080cbe9000af0803c052738001c0800e2708346080b0080096b685340809c0800fa103e00883cc08006d9131d5082fe08068bd0225fc807e51e658006c4210200030080262700474080082b7930000452c1e8001e08009a31c901480480803071000804814008000970b493480541c61bc001001998c00440805093003a648006080402b001300803c080e9830006c880280802965000af8808c0779e0019004da000020080e77f0010408034083a3730001388062080b07d00049c8040080049d0701dc801e080bf5d000228803c0b9520000608005ab16bd2c800e0810e8007803d9180466,
  0x8001d3c2fd28802409845000c4080006b0294a8800e391b8c0066024400004001b480000601a70c00443e0144003608b97cd000080802a59f08403241eb14c02b8080078b144ba4826a04c160000a0f5d5400140899d970000348034071d6c0074a99f3400340800f070047dc80302dd8cc002a32a948005a08084250028a4807e080125f0751f88024080099b38910080240800377277d88803c08006a10111c08018479bb00006cf1b240018081979b00050480081409fc000aaca0700006163464003c5d2754000c0328d400aa2bbec0007c080059f003d08800e080161300112c808202278800c20202f401380c922ed00000481660802b33000dc8824e0816a9500019c815a082e3cd00055880f208242bd000064804608007571106e8806c0801d990fa2f0801e14859c005a136da0014a08022390019ec8006,
  0x819c5b00013880c008005d51b0cd88002080125f0228ac803a08004e1145d708002abcdac00340806fe900024c8038b90794004808013d50017e4802414df44001e08016af00ede08016077b8c023a0800095080028707cec1030665b344023a01a4c0003208001331afbdc804204eb3800840800f310016708028080006b029100809e082341d00008c8004080011918497480540fc7140014caa03c0018155d7c000a0800ec3012d9880020800c110015ec8042080ac4f000460800c3f5f180028084a38001414a5b0002a0801a7b004b74806008003df6aab1c800c712c4c00a608000e50800971010e4901f408008bf00443081183fdb0005a014f7c0005408003050068e8802a081f421000b4c8008080678500097c808208003ad02769080021085d4008808004096d5024803cc2c61c0002080396b00baa080060804555008b1c80401c206c000c02c8a40044080260f000c04801e,
  0x80095901eae080420800049420ffc8008bff0b40010025884003e08084f70081b0801e0800095080023909f95d0064030bc4024e0fb1d000fa08002ef69a1f4814a080000bb43408808c08aa239000050805408020b10480e8801808030fd0332a8800a0aa752500000c805022c40c00600c8b34009c0801d35019334801c49af64008608007379bdf68800a08025010077dc80020808365002930801c080007108000f103e749000808021950011f880e40800c0b00800082f43922d8001c0801ec50772208038b4ef900034080035913ce78802a0820c53000b1c80ba915540005004ce2000b86d4010046279206c0044080199706748c8034029c1c001e092dc0007e080156503fd2c800c0802aeb00b49c80321febf800b408002ab6693e0804e0df9e4001e020288001e8c5924006408004c1162a748062080010102674081cc01d3e8000c08000711cc5f080e00392500004,
  0x3108c001243b9a8002608060f5004ab4802e039cf00056082a45500026c80122054c0000408001eb20e5a8804408021f50127f0802823fbe001b20d5ddc027a3b803800d42c27200004083b3c90000d8802403c4b00096050f6401ce53197800da157cdc013e030f58000a086c0a3000114805c086cfbf0001cc804e080089b002bd0801008017b90da73081260800eed0b2d948038080033d0f317c80300cc55c004e0802335048f0880460816ecd0004ec800c04e39c0048082608100039c803608013d5056bc880483448380050080e10100534880222c613c029c081b331000ac480100800df301d19c803619110000120800251006054802633e3300154080033b006588800e080ebb100046c8012080277f00110881cc07fad000a40816e800820801e2b0399e481bc01f85401be081f13b001330802485dd8800520801c1900f6fc8042,
  0x8000e901f7c0800c080092b0116c8802808006d900b808801a08045490109e480600caeec00f00b7394001e4b10280012080d6c3001ae480b415ad8c0028080283d00c9fc800c1af8bc00ae08026c30008b8820a0800287853a7c8138ba6e1c00b406bbbc015224add8025008003b30043388084dbb940001201bb4c006e080210d0025c0806008abccb000080802a0801d0901156c802a059c48004e080cd490003ac800a9f346800aa080014b0bbd3c806687b168005a01db9c002e0803c650302e8802c2f49e0001e08064ab0003dc8024080017502848c80184422a4000a080183b000c18803e08224830007b480060800f2906fc70838e08032a7020e2c8002085680d000110801c0802ba50025f8803e080078b028354824048b89c01620b7508003a08012c103528c800c0800335052344806008000e91f7ea4801e08023ad0216f08006080baf100048c80540804511008d9c8090,
  0x46f350007217f40c0006080021d028a408090080510d000a20801221e97c0012108378001e2fe79400540809d2700149480b49567b4011a080032b230c28805408e5f000020801b47065e3c80180801ecb070414804008000c10159fc8056449ff0004604c2e401f20801e4d00b52085120801f99047c8480be08000430800083070bc1001e0809f61001af4801408001c107ed9c80cc0805d0b00caf480460806193002bc88060131988006e0ec8c4000c53ff74001e0800bb90f58d880244a2a0000400800de5027180805c6765b8006a081e33b0000b4804484346c00460803a03064020801818e6d0000205c704003618af4000c4080031301de6880e008005bf526f78805e0768b4010a24a3a804a88102b8028403cdd000304f7b100016080a4630001bc805a025410002648f95c001c08000830fdc8c80de0b83b00008,
  0x8032e9000500815402aeb800fc0598e0013403fe0801d808006f100bfe881dc0801f9d001670803c0845c800461583c4005408000df00ff84803cc76494009e0800713192e90801c08006a301fb48800e27ace40030080009d08000c74e9a6d00841b193400ac840fcc00120244380012080038b12b934804a086b9650001c0808806d650005c083c2110001d88088091f9800fe08171e500025c81742362dc0054080281304d4d48064080134f00e1e480780801e4908e7648086064bf80012543a94054008f91b100003480f62051980012080006508000b502cd75001613ec78003c080c1db001a40800c0871a37000048804e085cb4f00003c8012080a649001cc8804a080041b947e0c801008027530008f480020265700064070698003603236400308beccc00060241b000660f4704005c0805e0d001864801204aa880016080069d2aa7648006,
  0x7ebd900038185380001659c424003c08c8a400920806b41000838803401bb70004a0822a270011fc80360aa09000244ff7c800640800061027b40800e20567c014408000890c3b9c811a0810279000dd8820408048cd00172081c064566000500803b9b004640804c67048800b00800ab500fc5880a05d9738011008068bd00342880dc0829f6900009080200800283b05df080249440f800cc080013908001f3030491001008000d30800151054e7100fc116748003c06a380006c080022d1364888036032f1c000e08006fd02a5e08010180000708000a7578101032408005d5d02498801a08022e50a949c800a080384b006cf080ec5d53180072395834000404bf540054080ce93001224805a081962b000ab0814c080221b039838804cc586e000680852d0b0002b0806c68afb8004208074a7001a84801e09d43801000800bdd004338815e08001750147148040080098900b58c803e,
  0x69254003002c25400160804717003948800c08257b3000090804e1e8cf40026038f1800fc0800779004910815608062170005ec8108081a9400ae4666b8002e08007370062c48018080044905981480421dfb6800b40809283011e80800e08054710004f48070a135bc00680806fbb000bbc80400803901013cbc806c0804cfd00b96480144f24b4001c08196d300035480b4080064d074f648038085839d0000bc8166080cad9002fb880741dddd00088080045d158460805404d0b8003c0801f97000cc080020801c270043e4800a080079f0430f880960800e17003f0c84800801aad07e44480ba08aedd9000018800208453b50003ac8012080b303000f20806a09afc8d00000c80624119f8004e0acbd4000c286bec00a8081a9f90000dc803c11caec007208034630024e8801008007eb00a1b880480801bef0123a88182255eb4001e7be2a800a2080615b002134800a0860fa70001e08018,
  0x41bec021223cc68000c3028c0004697c6ec0050cad6a40054080022300e06c801c08001e717241c802a0adee0003008004070112808042080294706abb48020029374000a08000b3171948800825a1b8003c792ce0009617bb5c005208001b108001bb015631001808020650e5da080261ee32c00300800eef0fa3fc800a08002a1080057700c12100120808d0b00bba48002069488006411fc1000840800c2f3f9b58800852b9f803480800943329498827a2bb234002608001d30d205881a2080006b08001613fa41d00ae08054d100d6c88068224fd80036271e7c00e408011ab007b34802804c7ac004e08001856c736880563bd8cc0058259dac00a20815bfb0002288078085dfad000048809c0800043080010104a1f100080800035048e60801e08058270002cc81000800cbb0163a4804e0dfa8800066a6a34008608012df0060b080a80821d3f000460841e4de35c0008,
  0x80c3bf001bd0801250be1c004c0802d3b0b98bc803608001af047aa880320b7d0210000048042081c3610000e08046039714001a0800bb900b4a080cc0801b4f004f288060c9173800b2082f501000a2c813a23a010024c08006fd010a1880fc82baa0002412d4980004080006d03e070804207716c01dc08042dd007d7481da068260003c081353700366881740a21c00102080011b032abc801e080003d0800107163101000c0800647020468800a9a27d4000c0874d11000024802a29abe800300800859002208809c0804fff005250802a0215ac00481397f4001208000e3012048801408000b3080013701e821404608078bf000bf480d204da3000320801a11035714802a024598000a31202400420de4200054af5fd8009ccfffc001b2080050b00d12c815a08006175a0eb8834a0800fe903ca3c80540cdffc005e0800a57392c70800c08051a1003c78804a0812a990001348004,
  0x8005fb003cd88068080183b009f588066080033710534c800a08000bf080868802009f7cb7000008802a080f34100176c800a080044f1aca00817c190228002e08007bb002184818e080020b028e7080ae08003b305aa1c809c080e1e50048ec8106080006708003e50a6ef1014c06954800f60d556c01b051769c000a807f780062083aeaf00011c802e0801d87160218803208013450026b4804008019c7020c94800c080014b05ae4c8048630d74001e13299000260a657c001246a660001608014450060cc808c0f5b7c00d608007c379bb10813e0fd7f400260800b51ad126880ca33ba84006607bac8003802b4f800765f04cc002a09fa3800840802659000750800822fc40001e3276d400e404933400886f573c018609936000f60803215000c6c803001b29400380804f7b000a5480240ab3ec003608000b32bdc50801c0800a6107a6588044,
  0x80028d09c57881ec0801471001580800a080201104521c80064475a00014080025f024338801c0800f0d0228008020081d2cf000640803c080fc95003d188040444c7800261c996c00760803457015db0803608003730062c4800652a7d80012080dd7d00018c802426349c00063b24a0018e0801f75028bec801018a8540044084672f000034800a1a0868007808001010800107010d590024683730004a08007eb003b14816e1829e00180095b575000020807008018eb0188408012080606500fe04803208007ed01e71886e8080007f0800097032a79002a080a5dd00024c805a08000a3080036d04bc61000608012b90254ac806055704c0026080a057000ad8803007dac8001c080062300315080204d5990000408039230393188018080089f003768801a9eb87c0090054544005e082b9c30000a8803e0d15b400f408013070018cc802a4096b000020bc1ac003408009fd0bac6c802c020aa4006a,
  0xd7371400360800125022978810808011f5008f18806608058ff010e6480901629c4003a080015d00c22880060800649110e448006080024b40c1408030080e2750034e0808008001c92cf7e08078271cd000460802f0b006c0c80f008018370049d48020097d0c00060f53a8008807e6d8004e080027701380c807a0ae5a8012c100004f2462c0802808287c5000150805a55aa6c001222b378003c0800115080026900f421000c0c54480054c0d920003605b16401e6095d0e5000018806009d79ef0000188360080397d001308807a18793c01ba08050530393c0804829c13000180800239023880801e086c29f00002480061ac08800740803335003f708012112304001e08003f50228b08054080be750080c88024080004308001b71f9c01000c080741b001568800c0801697007010804809318f90000408010080015dc4d2e0817c0800949041ac880360198bc004c08011fb003ad482c608000a709d82882a0,
  0x129f20001008020ed00138080560ba6dc005e080c18b0009a880b0081ac1d0019e8807808278b3000718806a30000055cb2b480e6a2d118005408596f900008080289fd650004e0800cb372eacc80ce080b98d000458819e0805f6500086c800a0bf53800ba21225c003e81f538003484d350005c0de6f800040f975000485c580000180824d0d00009081e8080001d08003132b7c0102880802c9f0025308004a9a3b8007ea17354001e100002508000710d9171003625851c0068019da400226c4b9000200992f9d000010804008290830003f0802a080016f080049d015a2d000e0803e1104e50080b207368c02fa0802e79002fb88090080201d006d08814a08dce4900005480200f283c000c0815adf000e0c803408000df08002a1031fbd00141a44cc001ec98f500024081717700011880344e22e0001299d0a400800800a57316edc80a6080147505f3d0817c021a780402,
  0x80091d0068d8801605a234001e2795d0002605918c0016080540d0034c8800202fccc006a08010e70241808096042edc03320800301004990848a9d2f24000208002c5051f98804e0f788c0016029790001a065bb4001e0f79600004080277f00148880fc0812eb3000a2080121301c400489c1d3400605c29d4000276be7800100800641cf7e788002081656b0000dc80781fddbc00220800c2f0f8a90802625dbfc00100802669012414800c7a3ab400500800cfb08332480ca08008f9017d7880440808d23000d70814a08006cd00454c80728935e800040a3710007e0dcb840072082d1fd00081080c0039d5001e0080040900807081100804e2b0002f081aa0b8cfc03760465300008080075706e080803a066abc000e08024f5000710803a080085d00249c80140cbd75d000004800a3f0b40002408003b34c3848802c,
  0x80062b028a1884ec075ac003f408000c107ee2880500dec38002217865c00121aea70004802c640000e653bcc0040086ff0500018c80060800283082d28800c77b500004e1cfe24001e08001cd2e37e8809836b0c800480814ef7000878803c08fef00016080467b018a2c804208182930003c080860807be900985c8082021090004208002ef56ce4480c60800dc74bdaa0803808012cd0010d08046242d6c00fe080ff8b001eb880220800175681144803e0808dd30004a8839c0829209000c50831808018c710b80080226a1fac001a01a518005466d9a000601a91e00064084c31300034880140800137012d90801c080045500820880181bdd28001a0c4ccc000a08000b308000e505cb810084080115f0155b8804e03ba3c003808309f100007c800430ce0401640803497008f6c80180800517422774800408c0ce300002480ba080021d056790801e0872daf000024803e,
  0xf454c000a070620001e080015b080016f0a82dd000808028810009d480101679c40036089aa77000018800654384c001a080055700f1b8800c1e17b00016080cdf1002d6c804201ba800078023eb000c808016d908570083f6080298700055481263b98e8002e0493ec004a080006723aad8800405df90004208072d70197dc800e08012fd239450809c08126ad00014881920803eff00fbcc8016b84cb800200807cdb00023880040800c5b0022208054080189d1b544880303436680090827ce800ae5c3274003c1966ec002a0800d3d00e010803002b59000060800be9066384804208001850113a0801808002a10460b0805074f0b000285e1400006204e85c001019590c0032084660100003880540800b115959d08046617c340084081eabb000f0c800608000530ab4508090080035f009270801a0808e51001cfc80041a48c400a808001cd058e9c8056,
  0x800d4f02bc14802a08068ef002f88802423c3d000e0080085100f97080640801b23009b88824c080037192c250803e080063d0af10c80b20804111038c70846e0a70dc00aa08390dd000040801c0cc468000202b0cc005817ced4005606987800520800c2f0206ac80320801c19076ca0809403a038003e01cdcc003633c050002408036b9005488803001ae8800360802e3901d9ec800c8b7ec4004c080013d0800595025b0d000c86be54007a2faf40003a1ea47c03a808000fb01bc3c802c10dabc05940534bc00220800449121ba880b45d8430001e084a95900009c804e080838f00088880060800a39006dd4800e08086b7003290805207b144000808009e35d2ef48006080015d1ae3f0800ab850b4003e08003e5cc80808004080002f056b9880720aa634001a080a6cf000920803008000830205008028062310001a0802ce109359c80485ce07c003c,
  0x80015b08002d700d705000e080016f0f4a2080063e279c0042080644301a470803cd619f80088073de80090057b58000e9346ac009a10000c1159eb8827608e74b700006c80b619bec00088a6db50006e053e1c003a08007eb00a560802008098b1001ae0808a141f9400480654dc0016086c55300003080e408001b708001cf01e169002624550c002e080079f07c62080787492b0005609c3b9b000014800c080139d08443c801e24aab0005203ce7c003c080336b0019ec804a0802975004fc080241691980064081df4d00093081281320e00190080014b0119408014040a38033607ff84007e08002b30198d08064081c1350004988014420340000c080102101074880344e12c0005608007f717d22c80180805afd00029c802808001c9af011c80b6370bf80054080026b080031d0230810082045414002c3c6adc003408063ef00170480060807d3f007e9080d2,
  0x825807000a90802e07d40c000e0805035001c888036080153d007de4800a0800b7b0d12f88164080bf3900a310800c080101f147c88809032f098007c0426600018d809900084080ac9d005fb880d20800e5d0acb6c80cc08056b1028d6481a6163be001a8080028d00d950800e14abd40018080013d01cf6c80060801f85001d78800601d5cc005804b864009e0800065080d40833603c67401b4080115f020394800c0805a4d00f74480620800bdd00923080463eea9400420807ba90042008030080010d117a20800205a2ec000429bfd40054080112d00984c80382699e40022034ed800a208051d3000f0c804e08006832b09988110080030106cf08804e263624007e080ba53000220818a080772d002ebc82ae08059ed006bf08024211ef8001008082070008e8801e080cb71002cc480140801e4f000a3c8126cd9d6800180804c93000ba8802e7f8864009c08002c5080038f01caad024c,
  0x80177b00254480864a7758004008224810000d880360800e170024b4800c04032c0090019b3c001a080812f000220807613f9740032081727f001b50810c0802d3b0034f880260bf22e1000004828c0801981002cc481980802849004764803808031d50359cc805435120c004602c9400492d0812c00240a5edc007408000595bcd54803608d887d000080801c0800a3d051708801e0800cf74148c4803e08006bb007970801222e4c4009c0844c8900007480540801ca30020cc800a08003f5024828801e08caabf000054801a94cd1800460800445003aec80201341ec0054214dd4002404dd14007005bcbc005c0800dff00821c8148085b9d500026481a00808c890001948046080008908001cf1d293900060967d400a826cbd4003808003d708006ad0060bd001e08e6f00028800400006801ce1000841bf988005812895801e20800e2700697c81308a6b940122,
  0x801241162e6c8004388764003e2d4a38003a31425c007e094280d000018801277d54c002408b704900009c809c080064900b4fc802c2c611c001e0359c0009003e6e0002e9a5bf400f00803307000da480c8080033703f9ac80100802a6b0815dc800e1b99f8005425829000ca0bfebc00c608024d70032d0815202213c008a08014710017088016180000d1b5cc4812608006cd004f20808a01e24c010a40e128032e09bf49d00000c80260800fa714a41080540896a33000098800401ec60000c0639480098185ea8003c0803db500ad6080ca4089e4003233e8a800606b1fe8001e02e3c4001c080031300ffe48024080547100174c80a807698c015008000bf0e2e0c81a605f5f0001609f05400147bed04002a16ce68007808020c30d1348801808018550261c880220274ec002409b754000c,
  0xb1abcf000008801804967800044eafe0002a083575300008480188dab54000c09a95c00360801faf1090388096080065516fcbc8030028e8400800837e1300008c802209507a900001880cca64850007e280000308000a7a3d2dd00e008fa05700001c80220800527889830803c4b08b801d4d2c2100374080b6b30043d880ea5c126c00660803c6506849880180a77e8017813a17800020801b3100289480100a23540048080007f01dc7c80320fc8f0002208010c905079c8044080aa3500177480120814603000320808401fef802c80802d9d017c88803c9b32b0009c3afae80002081f34002815d7c4000c080006b05e50c801808004430780e480a4084622500011c80960804fff01cfd884ec0205f0004208006a109e8e4805208817b70001688048087d54900004880ec0806f4d0013a0805a08011ef003dac8016080b14d00078080300802507071460801808002a5053a908002,
  0x80051100fa548028021a8c00140e63740010083819500009c802c0825740006080da7100614880060805a85021f648004080055d35dbac8122080900701208080f60c620c000412c72c001e080d825005d9080140864a2900006880d22e423400540271fc001c0967440174c25c5c0188080c7630013fc80240954fd3000014836a53c7f000300800101023c10801401cd380084080d6ed007f00806016cc400082627d5c006c08003710147cc82b4080bf7b000154808a080b015000e18802808001075da5a8801e03f1440050080629500293c801811fb3c000a79b34800381eae98000c080178d001bd08028823f20006e08008f5d765f480347614cc025a02ad18034e18291400b8081f6c000e080607900548080229c6aec00500f91540006180b9000220d905c005608017bf00cca0802a12945401da,
  0x80078d018398805e3202a4001ea02ab0005a09df5c00e6100190005408106750005388034080018508001a50330c100120807621005f348008389e2400724458f8008a09d7a4002e08031db0005e8803821bc78001208005990149e4806a29df900020080006102ae9084780843ab90004e080240e5c6800120808923001e2480a2085a4a50000f0802a01a97c026a08031d5001ab880fc83541000fcd7e548006c080745d00c600807e8e90d40002080775f000500802208002cf01527c808608045ef01bf10802a08137d500017c800c16dfa4000ccb15fc000608458410000a08018b69150008a0801069007f34804608005db79ef30808c0800fd9012c5883de0800e3b0024bc8076433b90002c08004bd004bf8823e0813e6d0002ac805008006a3002744823e0800b9b004c20802a08001d30354248050083d249000124800a08008f508e2488014632710004c70c2180002,
  0x8001f700e6f8805e08003c708568c806608000d303a200808c0800a8500179880780800115075d2881200394d8006a15bf34018c080002910f2fc80665fd30000d2080017b03e66480203bc314004e0859d9d000080800c02f03800180809a4f0001e8808e08009a900f7bc8012044ce8001a131ecc003a080026512e61081a4080142100118885000800dd30040b8803008072d7002918801e4467f4000a08ad68001408036e30379108052b4c234003e04019000d80800dcd074ea08078507df0001c14ef08000604a1e4000e03cc70003c08005ad01aa38807808027b9000b9880100803fd3002c5880240800e71361140802008008ad13cc00816008008bd1716c0802c02c16800beac34ac000c0800cb5001284827008010f1002e5c804e080127300676880240906a39000030805c08000c508001330446d900a80800af335a4e881aa08075b900b764822601f008004a08000958fae0c8006,
  0x10cae0006c060d4805527592cc00ae08164390011d8802a03c2440034080068308010c807e0828189000090800c309dc800a40800d8b0394f08022087f1b70000cc809c6bf124002601b5480028c44dd800a8591528001e276834002a08184510011b88060b1a21800244b0bd000ba0808f1d00099c80f845c3a4005e16eb10000c163908001a08007db00413c80523dcfe0001238e08c00660800829742d10808408001f30da3588014080cd15001780807802c95003a0084a8b1000150804438d5d800720826711000214807e08007c3a72f88804843ae280012a16d64000a085da790001e0801e0800445005ab48018c9f99c001e0813447000288801a0a553c001e0804ed7007f5882ee0811f590010cc816638be6000063dbb9400120800047236430801e8e30740048080b327001d048054080006108003d705bd7d001a,
  0x8021e50183dc81f208005ad3f36b0803c08063f50003c8808a084c49500006480180804eaf00b62c856a2aa940004801beb0001204d2c4002239ee68001e4f103400060800067080032908e80100020b78d0d00000480340aca0ad00000c804e0802a250037f88066080132d001d3480541232640072080018505f3a081a408000a305f65880da0230b4000a080476f0004b080440634a80006080142f01396c8012027cc8001201a1bc01420802597004710837a2fca04006498b71c009c080038b025b5481c20800d01001a8880140804b07001a3080484ec500003c08000ad60bf088018080d99f003298809a47a7bc00140800cb5046574800a0800049279fa8800c0806fe9000e108008080b387006bc080180b017000be01beac008c08231b500014c803008080c9005f14809a0805ba3008838806004030800300801b2f0356e8801808d259f0000188096082d6f700006c80800396340126,
  0x800a6f5c3e14808c1e51dc00160807b8b0085f8800e9d6f24005401a1dc02e20801db700f820833c024e380042080089b0318dc80041dea7c000e08010c13ad000800a08076b7002a54801e08005ab2d2970808a081d3870001a480d23ecad800141ee8d0001224c02c00160802db500258081040800049080009703f459007c0800d3d002e808050a149a000240800d8500264880580801a3500cc7880a4080014b340d6080d0080033d039300869008075770005a0804e437904000e07ce0800060a487c000408001df007e9c8096046c98008c0709f0001007929000721f31f4004e061ad00030085d67d00009080021a4e240018090a97500001c805a080049306a3a8807824df48001e0dc27c00403058ec000e08083530008e0804e0800119014384801e0a56b8004e09deac005e08003b900d050800258b4cc006a0808d0100a39881b2,
  0x3b61c004208004c71c0e00800650e26c0078222c2400064de9c8004a02860c0022080314b00b6a08038181d30006408022850037f8808611f74400100221ac001a082cfc30000c880642a8dc000c63ba39c00fe080078b0db24881420800c3103006c8014080247900304c803c080e0c00600800cb35530fc80cc15904c00788850dc01780806e93011cc48188204b2c004609e9400104192818007e34c78401260a6150005808000ef0d85408078080010f03ca5080020ffca4007008010690028d4801234acb800205c6618001c08001cf0521d0802a0800095069a2c808a021ca8003c0807255006030817008005570121108124080077300a72880420800161080025706761500020809ea1000dc0801c0802665010b7880020801b2f003304801c6e9db400a4080ddbf007a9c807007e4ec007e7f3cf8003e080521b00094480a0,
  0x25d640003e042c2c000c080b82d00287c80060812d870033e08030080015b00fac0802e0a8804100000c80780b973c013e080364d01ff08806c080166f001c20803008778cf0000c080ba054864001a08092830114b880120807fc300257c80ae0f7c58000608019c70015d4803408001b109a59c804a0915fd9000010802e6ca854000895b3cc0036080181307ab88804e72f40c00d608020ef000b70844008003df036770817e080250701a4cc8068081661900181c800c185e3400360cd7e000280801ec50d245080120800b3f1669ec801a02940800702f5968003c1366e0006e089982f00008c801e04bb180034023b20001e2e61dc007a090a963000010803c081a0e10003b8803a08003ad03e31c8012080014b080032b01ad61006e080052700602c8018100001d73ac84806c036b440150498e0c002218b808014a080122b1ab554802008032c900dd0c805408246dd000d3c834c,
  0x800b9b6ac4c48144080b567000a7483200ad0ec00040806cb300516c80020800dcd001498805a606b14004c080060d10674c802008072b30025f4803c08086e9002f14805a08000e3029a20802e080246700f324803e0806a3d0009888012080083305c174800a081fdb30001b0800c0b3448000c08028f70308a0805c080c56b0020c8804c080075501b03081080800c615b71c086321e422c018601cb10001e032adc0064080120d06705c80360801b4f0013e080aa0803d7b0042dc80e408015d7001124801c8ec68c003c154f14000c2f7f6c008c08002b300d0b4800c055204001208028df0011488012080084101cfac800c089d15d00002c803c08002f506ea2c801c080009710c494802a0800c6d001e488074095900002e08d8640018092d540054103ecc0048028cd40234047eec000c08005ad0328d48002080051b00468880d0080015b01e2588002080107300824c824a08000c508001a50f378102a0,
  0x129dbc000c1c0344001408a754003a4e03f0002608059f5004aec80360806a75000ef8800608042b50006a4805a064208001208019ab1372dc800608333df000068804c081bbd70000f0809e08011451378e480fa080063d0214e0819402268800780800067067d3884920806179000524806c05c9a40190c37134000c080544900372c80322eea70002408002cf00a568804c080048b00b1f0801e080fe750002ac801a0804d410402e08016080f6df00168c80780802329001b0c806011bb54001e0800fef00adb880060807357000624803608024f7004a70807230336c006033126c0056d82d80002202793c0054196f8c012e901cb800ee080042d01143c802608000c7080021d1699f1003408004c78b0de8804e08222a30000b4800208037f100e4b880300808ecf001978800474f16000ea28203c00320808d9b002888800a08004ff43d64c806604c3380026080100300f5448268,
  0x84880900015c8006080187d005b808072080026b080029500afed00b60803e87003890807c098988000e08548c00400a4d4ff00000c80500846993000344807038a9e400145b1ca400cc08001f72d21dc805210000170eecc88134080163900667081242768e8012202f13400cc6e478401d402b31c002e08ee780038088c39b00006883968e3534002e0801cf9151650804817e2600032080036d0623cc800481b3f4000608017cb000ac8801208135070001ec805a08008211bc930802c080a2310033988084ba0070000a2261c4005405d29400660807c1b00d4588014080078b071840800a080327700099c806e0801f0f001450801c0817b39000198804a0800dff001e4c80520815d49000c6080802147e0004c2d517800ae0800b7b794c6480060801e8f001b60805008034a504ce4080640800151080042d03ffa901440923c1f00003082d608060bf026a6c82ac03dbfc00487b00cc006c,
  0x1590a4000c580dec001e08000c153acb080400804bf1005a90805a0800b89087f9c800608006b903ed908038081f6250001408108a4e5d000e2084f23700003c80801716bc003c08002f90300748028042d8c005408006df02391c803208024cd003538801c080038b038d60802a3500dc0024355dc405a00800c0b01350c81be0800c31004d38800608cadc00a80802a550005bc802849c6bc000c329de400180801ee311b4048006476418001e02ef2c002a080097700dcf880e602bab40016080732b00720080540805fb3000468802008054b30004d8805a037eec007802452c00c616fb5801180803d330085c8813a2a8b840034b1e37c000e067940003c08169b1000128800a28e384002a08000df0283208044080074f12854880780803263000958802a025ae40138080098f09f79482e0080ca4b0007a480fc08aad4000c0695340024,
  0x6aeb3000289503a000bc03eeb80180019958002e08001a500a4c4803e080034709cc50803c0800ed1020ab880240e9bf00016a510a4002a0802a970006f0804834c8c000420c473400320801d35023528825036a7e80416083ff4700013c80ea026e8800340821d00012b0a38400120cbfe80032080cb4001e080420500ec1880220802d07006da4808a9daeb0003258d434024008022030072d4809602cf80000c0802f57094f488004080019100cba0802635ad1c00b408035650007cc80160800335080065b008581002406a068001e080955f000924802a0800a930028f8802408043250004e0803e08005bf0c0b5c803a0e823000680c926001fc08001cf00f61880146e758000a00486c000908b836003b62ef66401300f09fc007e080052903fd9880083459c80084080017f02e94080ee080138702fd0c8050,
  0x800119080015b2204f5002608020330156f88040022a58000808014bd2286088006ade99c002e5eaca0005608068d10060f4800a0800c6d1186e083e6039824035e0bdc18002c08000e3436cc0807e080177705297c80040800065034d34804e08020770083a0805608037f700109c808e081dbbb00034880a415bf90003c03aa38004c02f580000c081e0070000d8802408085d5000c60807801e75000420253bc001e0800737004e30804e08246cd000d8c803208007d3005b10804e08001f708003cb0079f50084080a7650002fc80065678c000d2080399b05f24c806010dd74004008079070050ac8018083ca330000fc803e080598902a2f080180d63000054424fb80034741db0008a063f54010e080003508000ef3ef04101a60d4f3c038a08020c3000aa0821c01dd0800280804d9b0174a88008080629b00194880284dc7d8001808006d902869880420800f4f1fc80c80367875d80014,
  0x80d92500035880640800e21006a2080c6d50624002608349d300005880420586040004080009508000df4bc8ad00ba0800aed00373880742c22200070080004908000c129064102360807633003de483604207640052080a2f7004cb080380801edd0a0f0080821bf60c0050083456500058c81ae08002bd005a008018443850004e0803eb90153cc800608000c10800191019d29005008013f9094468801e050074002e08094e100381080360800a2100243c80561756a80018045fc800660c673c003a08001c902284882180800d2b001a3883100801241007e4880660800d87009bdc800c06b94c00300b6ae400a84406640098054b3c01f2034d90008e77fcf4000e08030a3000d18818c080024bc729a0800c08004c1008768802e080657d00999c803608009f5665f40802a7e1a34003c08041ef003594806008023dd04437c8014080623b00035c800a0800463011508800e0800b0300aebc800608012290034d08016,
  0x804fa500b86080220821bb30000848032054548003a43a52c000202db800036d7659c0024080d4e10001ac805e0547b0004a080735b000be480240800dab0bbc6c802e3bcd18002c080010f09818080240801a0307af3880ee080094912fa8c825e01ce6001d615b75c000c080107308ddc4801e0801d3f000820803608906950000ac81542b8cb4033c0800f6b0011ac80081cbca400048d782400140829f8d000c14802e08042f1056748802008016eb00f14880f00e4d78008e0935c4700000c80260354b0001c08038c5019a28801808005090d1e388006080102b075774803c0f47f4000806324400180800e590424048030080029308004bd011d650502080049d034ce0812e0802d610193548024080038f43d1f48028158ed40018560d3c00080818d1f0001dc802a01cdc8001c081e5350002a080200800049065de0806a12017400026634780030080028d00f5c880c0,
  0x8005b3005844806008012231d88cc802c080552700040c800a023f40003e08098b90082c480c4080042d01cc8c808a35d5e8000c0800a211f1c1080e4080349d014b08839e0800f5b001ad48094843dbc0146249448011a03b36c0034080391d002124800c0a929c00360804d6b005808805c0800b03001b80803a080022300d26c80860800be101d500812c08027af0082b8803c7c75f000a808018a7017b608016080207d0008648042080115f00a95080020607fc00360c25c0000a1ba82400188e9ca4001a8bd888004c01b210004e084e78500018c823a0806b8701faa0833021ef4000080815c730024b08076080008b03cf3c801e08004fd008c288474035ca0003208001b703898c800a9ed3d800080259e8001807a018001209e44d1000014802a881830000a0800ad908e9ec80420836f410002e8800201fb44000c112fac0042080291100a658800c,
  0x533cd4003008012c10218d4801e080f5fb000f7081060800c3100227480a40289f402b008016c30e058c80f008001b12a7b0c829408038210009cc820408005930092ac8014151124000a1cdd3000b408001eb00dfc8800e042dcc003a0802c090008e8804a0801e0704e374801208002b39ad540803a1ce6fc006e0808945000eb0805408010f315dfb880420821535000884804e080c4bb000ab880a0214278006607f04400080804a0300268c805278d638007a0800fa30010ac80d804fbac00d86855d40006080763f000208800a0800853023ba481b808016192e7aac83f63a98b8016ea869ac008217f2c800180509e800720800c2f00579c800c0800925013e0c801202bb48000c080009701b7b08012080044501e95480c262a12800700800a8b0d5fd880c8080a80b0071c88040081027d00217880140474d0002e0d9c2c0056bf916800361c0e140058,
  0xda2af4001408038330011a4800a0803413003900806ca714f80026080095912a7e48112083059f00019883022aa25c011408016cf030754801658b420001e255c24001e06727801b67b420c0002080be27000de8832402b850001e0819a40012077e300010080801500acb0801a081d3b9001384805a080422f00d7a88004080051501014080d40801f99005a28801616fb6c0024c05874000c08011d702925c800c159d2c000208fc109000010800418fbb8002a69c864000c0805c6f000edc8164080085f0628b4849e0a8db801ea08002691e37148026080083300243880e205a4bc0042080153d019f5080480810a33003000804808d570002c01ed580042080076d006ee4803603c6580006a6e21400043b0214005a08000fb5500e0800608011390e48c4809204259000222aa08c003608001cf32e680806608000350800059049f5d4014,
  0x5e2168001a080039703aa84833c4fc9c40306080010f0221c080520800611021dbc80060b013000a20d3e84001e08038a70095d0801e08003f1009f54805025b43c001c0800b9b07a1fc803008023bf00f534803c2b368c002a080d76b001590806608004a300b0348050080440b00081480823250e000200cc0e0006008061c7000be08034080050b021018801a4bb80c0118080173300228c80b6227c9801b6097c56d00001c81f00802a5f00299480620800a610027b8800a01d28c007864953c00060af24800180801ce100ac68800c03e64000540deee8002c0801981009dc080640881ee10000a880e403e0d000d40803ba7007c58808a08001a58dee9c828e10d36800280843d8001a0800a9901edac806604b0b80012088902700010480f404ec0c00260801e2b00e350802e08018e5093c84801e049e18003e08001370bf6bc80220e0418004e,
  0x2065b000620800bdd0b089c801ca610dc0264080013703492c817602dda00030050c0000640800503002fe8802604ff4c00b20805cf90017b880b60c20240016080add50038708026080217308b45c800a0821b9f0000f080360c80ac001411e63c00be79218000060810bb300012c8014097097d00001481440800d132d874480240cd564001c5914bc000c08014e30289748032039d78000c08027a700601081a21d310c00260b11a004f20c4015500000480b2257dd801ac080003d080018d82708100fa04680c000c09b8a40024080cb5900806480140f3814004208005a702b78080040e52a800020b7854002a0800d2d032de0806408000590452288032080156b000efc8034b6eb9c004e08004c701f2f080da08004430137cc80ae01e62000dc6ee368007408003b901bbc08120080046901fa00802ea49cac001a37fa50007c,
  0x82a1990005788054089c90005808000b303f120803e080025700b54c8058b6eefc028a08004e1039fa080a208000df080011923c3750004aca7e40042d00bf0006e0b2acc0222066170001c08039410347b8800c52116001041d21f8004808047dd014968802e08006d3014394802a08000b305bba8805073d1380066093d25500002c80062e33a0001008000830daa00806c029238006c13ffb0018e03c28402bc6d602c020437ed1400440807e610028ac801020dd74004808002f50800359008bed008c08008f901f14481304360bc01e008011c335856c801801b204002a080009518d440800201ba34007e0223c0000c0800b1b00b5b8801c08000f15c3490800c0800c5f0f4f38803e12287c00160e88300050080ac1b000250805e29cb440128081c5490000d480062e14b8008408008bd02ab3080ba086ee401320800fa30019e88184,
  0x8000170b2330804c0a1fb8000e080d71100824c802e0800e592aeb80817408ebe0500004881ec08018c7014c4080060801df500f30c80621fd81000060276ec0018145ffc0004081284d003fb4803209c1e5b000008801e0eb964013844dd6c001808086b3001a24800ad96b4800c81f5638009a115f14001a14d860003c0800fd326de6880340800e7d00ca80825a1f295c019c05d38400fe08031430018c8803607d20c0024094de4010004e72c00c2080024b299620804204d14c00180a829c02c809e28c00020cbe180034080089b0025b0801205b2b4004208001c1080074f0082f900724ded34003e03c3880042bc66b400967c1ed800fa01bc9c000208005cf052900805808042530004b080540805c0500028880ae39a194003e090b50008e36ca14020a08001b10ba66080180803fdd000f90805c,
  0x806bef00047c80420999a1700001080460803a8701c1ac8020082a4d900008c8136dc14780032080ae8f00152c803a05ff40002ca57d18000c0466300006080440903893c801608008db001cf880b00801a1718bb58802e02c814001236ddb8005a0815ea700011480d808001a3010c8c80140830df7000074845080a8bc000a082b3cd0001c88038100004f37182880d2028c3c004c1cd9f4003608006cd22a3a080180af8f0001e0801b0500135c800611d558003e09aa34100001481c208b85800f4080037100cc0080a808001a3080077300b371001a0ccdcc00166ab3f0000e17b00c0024034d8c001c0802683049a04801a08015d70555808040080009d1cb900803602c7fc002407ff5c0002cb8108008403db4000520de8340006080c13300339080a80633c00060040f80012612755402761d20f8019a08e4ec0042,
  0x872347000048803804ee9801e60822bd900016c82520e9bb80018299558012004ba28011808001850469388144d3623000aa08e204001c081421f0008dc822e784b78003c0800059080028d028d710020080b3c500251080a80835c8d00014080040800373013d28803008e1f2f000018801e081292f002424800c36a32c000e0c49b801540801b6b000e4081040802231003218823408001c914b57082c4080133706d9e8801c0835ae900009080f22f2fc4001c0970ddd000024802008025cf0580ac802a082085d0014e0802a6ad654004e08117ef001730801065dc300024081c06f001d5880120801d89010974801408b4440102080cfb500174880cc081eb29001160807802d79000b2023f94004e08000a30ef790801e0800425086b14803e0a73cc500000880d0087576d000168804819c8a800240801db700c60080a208001076174fc82160802ba90005d08440080f0010052f0800c0444880012,
  0x800269154c908010077fd000240801613001ab8801e0801021359e2c807208005b34dba2883b0088328007c89c610000808028970015408004033a0800540234f0000e538604001e024868002802710800e40ccf600008cbfab0000a081357d00138c80060878095000030800e050a04004608c84d90000488096098631300000c803c080080f29db1c800c0801fa5106cec803e08025e100845080e40993b800c01d4f3803e8080221b001db8810a02947c00240a480c006c080042506625c8016a8f9d800300e8ea80024b25a500126086e5ed00009c830c080050b0197ac8044080291101903c801c080467b001b54805042ab3400100800a6f981a2c8018080101f00126c803e08024f5000aa0801e428eac005e08004fd002da8803802c4980048139118004c0803c5b003f308086762ac400100812ac1002ff4802401f8fc0012,
  0x4995f800ea01e5cc0028c24c84028a292e4000640295c800140800bc301b610812602764404d80801e070c1efc8006080240b10ef1880243ec880003c080055768d6488002085a6c001c08004d500ca44801808008ef08b3a4800e08000b3136d80801808040870181d0805a080a6030004cc80be08065390052e0804e080259300e484803e08ae18000a08008e90e5d7c806e2d94b8001c01da6000368e93d4000e01eda800340800cfb70bed080360801a3f002ebc8008d6b4b4002a080076d0543e08042080002f065af4839c0808bbb0007c4801c08850c003098f634002008317b700007480160806d61000660801808018d1000930808413030800ea0801b73001344803250c0f0002e0800c250332ac8044081ac95000b5c80ae0950abb0000108358156f00003208b7d7b00001c80de0818af30000a080ae082d031000454807e087b06700002880400817ee1000108802c,
  0x811dad0007a4814008016bd0063a482ac15ad1400e2080146b2b91a08006080654b0034bc8018031fd400240834b40050080f59500017c84263afe50013c29554800141ac2300052080021d9402b48078080152b00c0e480120800139080018502e3990014255e30002a0952f4009a08145df0028688038059a88001884a4f8001c197bb000660cab240026088858003c08006cd80ec008118080051b009810823050d6d0000a08002651a1e4c804803fb6400c6080035f08003e5004a410026aa9c540046144948000217da3404ae553db8003c0806ee9013dd0803c14b8d800089ede380082080c1db0050948014086bfab0000bc80182ac3340084080587b00068c8078081d95d00034c801c0800a7f0132b4801408054a900202c801c083acdb00003c802a0358f8000808129fb0005c8808a0803a790065fc806026c59c003a0886e4f00003080bc,
  0x837ee500044481b20800841d40018829252103400180802bf9003d14802408004e10059c4806801f954007208ef9cb000058807208227170001dc811a08007ed02ae2080e4080134f009328802e0805a29005484803e069c80001e2a702400a809323c000c0daf5c003a080305900fc788092638bf4006a04fdd00032080067f006fa480a0080056509a614800c08004b100606c80480805e1b000e64814401b6cc00ae31a34002d60800f290027fc8054080289f0473f4805608009a307cac080361547d401f0080549d000d44816e081f66d0003a8801808002bd99de18802c0804d6b001a3080340800b8d0b4138801a0800cf10017fc801c400b84000e073220001208000ad08001d302590500121dcfd8000645edac0006880cc000ea03ee640076080041b07068080aa0806e7b00031c802a082296f000e78807e08014bd001d9c80540802ae300d27c807e816b180034080010100dbf0802a,
  0xc4f20005617b624002e08293410002b881949773b00088080074b021120806c08be20b00001881c82f66b8003e083472f00006480cc0800269080037101196d007c080274d00ecdc805c6343cc00c058d0e4012408033a1000594806c080169f04be1c800279427001fc0801a35002628808a0800fb504fe0c803608002230160c880140802d07013250800608ec90300001480a2080a2bb00d1e0802a17e4fc011e08000e30aa550814c080045529a54880de0813d2d00389c818469231c00300c86f40050100002966709cc004034f2c004408000d301bb6c802a08011150286f0807c07fc080042406e3c0012080008b03c3f0802008008331d881080300802d6500bed0816608163250017ac8350061c6400040801229010764801459cd7c003a02a6c0004e06d20c00060661c8009201c82c005e07cba800501640f80004d8dad0009845e2a0003a,
  0x81db3d000084805c04918c005a080954b0003f880780e01f8005e040cec0042a2502800f6080205f0dcf8c815e080002b067e80810e096443d000014857608009c7071a288190046e48001e0804d9b000684802c02dc7c00420801e1702e840802a0800097d63774800a0812373000618800c125f40008a01bbac000e08011c50571d0800a080618b01148480440805623000484802a080cf610009208022033ffc003617c8b000ba0637ec000c081c0370006cc803c0802851032d0c80d241287800260804417000c14801008377150000e4804e0816c0001a01af8c040201e568022608010910228b48122b2d7b8001e39199c0040081507f0035dc8020080003d08000439f4445000c0800ce500140c804608015290a1808803008006650811c8823c080067f212900800a064d94003002f81400140e7a04009a872070003003f030004480f6d80034,
  0x800b2d011d5c8028080130d002b8c809c08004bd00969c80746256c4001c08005d100ab6c802a0804e17021e58801e0800fd1002814800c08009e3081cfc80140855f400f008125db00280c801e0827c9d0000708064058578000208004d500bc8c805e08005f300bda8801808004930238688002c80fcc0090078584006a10000b502dd80801e0803c850025748036cf049800380800a75176a2881a81883b8074ac5a03c002c0cc91c0022080145909ba4880a8dbd5a8003e080368f003ecc8016033e10001ac2a9340030d2eb040034080165500db24803007f80c002c08069bb000b9c802a02520800123e497c00420800133011ec08018080263f00391080284feb4000740800805003178800c0229c0001e08001851877fc801e082b5ef000208802a08006d981a6ac806a084c40b0002a08018047550004806f2a000080800abd12c85080122d29a40034,
  0x8293bd000acc80480806a4b000ebc8040080943f00069c803608008f9002a7880140de46000282d02700092080138b11813c802208008cb07d928803c0dfcb000a80800f0b2198a08020080015d9e0ae080820802ba300053480022a3178002808088fd004d288014104360001808020ff071e70800c080033d0cf87880660196c406dc04cb54000ec28c4800760800647102cb4808608905b9000040802e85beac0008080134910dc8c8084080e1c100049c80f409b8d5300000c801a0802d3b000f508072080305903be1c807c080c22f001c8c800cc48eac002c080c3bf0009f4805808004690801e4804808008bd0ea21c803202c840001e08051e3001f6c801c08024cb019a34801e35d7b00042180000b4cc3bc80060801d75002e8080180abf30001e0bb14c007a0805e13011c608070080074f0212408128080e951000290812408000a7025f08804a0802fcf01a7c485d608031d500114880420802e25001ad48090,
  0x11546400620800223450b50802a08105730018a4801c080741b00459c80621646c0000a084225900006c8006359ca00018080142f006cf0800e0fc0c4009c0f638c001006d65c03a80800dff291a4480aa08001f700ad988030098ca8000662272c001e0863751000170806c066f68006c081b27b0002808066080ba7d0051ec804602cd4801e212f16c0040285ef400fc080028701ac34802601df200016080028d00a2e480bc08031b1006c1c8046080082904d8b080140810a7b000458800c080023b02c290800c022f78001c08001cd022560802a0801105002b748008080db8f000bcc80dc0850b4900012c803c69ae24005c63b414003c080f52100020c804208000f103d198802e080e70500188480ae77cfa000b0080163304228087360885d9300003c8096081740100016880300800aa90193c88014bda5200048080388f0014f080160809f7700126c801408019fd0156ec803c,
  0x80011b093c9c8012149658000c3098a0002c2025980076080035b026ab4803203ccc80028099dc5900001880240860373000060800e086224900002c80343c2e14003c416904008631590800520800fef072024814008002516db7e4800a08001e70691e080c008000d315c360816a2c029c016e080035b007a308534155a880034659b2000aa08002ab1312dc8010080149f07f134805c0802b9900089c80102944a40018080cc9b0079d4802a080038b004410801401e2d8000408001b10fa9e0800c08005ab1bc1c8803e6e8aa400102d91a40032080058102574880041a3700008ca6d27800243636a003e23844d4003e0800f5b27f9e0809a0800c6122f284804a7d30d8004c080092f02e500803808000e92937108108080070901b28080ca08005ad01110c804e0806a8d000cf080840800463183198812010b678005c0811f0008e08034450317c480f0,
  0x8002f5d3fe50801661fa0400260810d53000a78806c484a00010e080102500b44c80f008c8ecd00007c8462080378d000640801c08343f7000858800e08000830800107199b5d007608087c5003c00800c2ce698001e084958b0001448044080dc7b00053c800a939bd0008408000ad17e368801201b8640036080bedb000b28824e136db4017808000ad08001cd01b2c5004408030fd000dcc801e080170f006e08800a08062d500252c8024095979d00000c804e02d6f000020aa044004208018d70d2de8805e372d2c00300800cb90155c4800c107d6c00560800377008cc8805408018b3011360841e3210fc0072080005908002a519d401008008010390163008090ba2ea0002e0800d550049d4846208006a3009540802437a058004a085ea7b00016c802a082742d0000708022565e6c001a0845b2100015880400329e80014080275f0242b0801e08057e500181c80160800161080039701add9000208025730ee7d4801c040ac40078,
  0x80010701586481aac6ebe000923e989c003a3a01b800322a4aec00108b5ec4000e0804339008858802408021e9064a208004081ad31000c7880500f38d80042327c1c000a08008e100246080c208002e70133ac80040814435000234800c06c2ac004403290c00126af8b000ae66c9dc0042080358100217081f208210b30000c4801001a85c00743c55b4005a08004eb01793080be4da7ec0188080715100a7fc80a00803e1d0012cc8002080063d01a5c0806c0801fd300405880ac7b5eb0001813cda0015008000d304a640829408c2c8010208000b5056ea48098080075500e9cc803c08008e90540a4800408011453d8d2c801ea8e868005608015170078a48004095544001e080cfef0012a8803208bc64004ca3d7b4006e07642000940800185217908803e080095901b7fc805a86c9f800180bc4980018080149f001058806c,
  0x800a3900343480a02ba9f4006e0800223006d70812c0800f25030bf880721000175033c7481fe22eaa800168b428c004e1669b0001e08000ad23e32c8018080019908003f1039f3d001e331db800b02ad3b801ae08003fb026b14802a08001cd00acf880360a0c2c0038080125f0062fc802208000710ac36880f8021cb800120840571000334802220fb8000740804e9500ad4880280801a2d03d5188030080029531cc3880380805e39007708809a0b463c02b803a7c40132080067901905080200e917000100a27500042081b10f0002c480380803661001964800c1baf9c001205e6a00034204d68004808018fd0076088054080011b00d14080de080064d005064806208000df06a6c080d802063002a4080010722b528808c08003b900613080ae117f8c0036081d5ff00096880641b64e0000c24e028002089fbb80006080f209000d6c817408022910184fc82b0,
  0x80059f8268a8817a02117402b4080150b005d9481a4701c2401ea31dcd000020533ec004679de80005008008db4e4d60801c0800065090558800608005f31b8c4c802408bc66b000054801208e0bdb00003080da0806c7d004fc4805a0814545000398801e0800871048db480be0719d0007a080518900344c80820800301082f688132039b64007208015f7026a30801408003597377288006083282700010c8036065ad0002a080094900480480043734ac005608001c9681638806a045984004a0801bbf052240802e0801f7b00c1d48188768df4011e08001b14b415882a808008bf0328188070125d1800680800565014a9880040800c5f0f55b0800c0ba5b8004a080236300091c800a19d2b000aa19eebc000408c007700002480aa0802e0700692080b40806475000d1883360800f1700e984802884849c003c081434b0006cc804801ac1c001e034068009e080130700233c8018,
  0x8094e700083c80b40bc95401ae080035f0427808042b44f7400900800fa11b996c80ba06fc480212082d61100017c8030043a5c003408002dd5ec7348012131bf800f621e19c0090080076d00d8fc80660804c67005280800828f9f000360a345c005a081d9b7000470807608020fb012e1c805009de36100001480120801ea1000760802408003fd00b858824c0f994002b8809f90000a080008317e434802a086c1430000788080c85738006a02f5ec005a08000f1080011b03a9e100740800e2700f988818605c0bc013804f864003a080396b02e7e88012085f53100014480383bab0c001e08028030033f8804c080a17d0032a0808408013c3000be8802016e1e8006408005b3050df080180731a000200800599d9f760807c043398003c0818a75000090803281ce240040099921900000c8018d6e48c00620804bb50011f880347886d00066080481d033b7c804e,
  0x8000ef0f173c80ba0b625df000008800c5cbed0001e294d340022310530004a27e66c003c2012fc000608010b1002ac880121af92c005a080341b01e0808042080332f002b9c802e02586000080801feb025c308088040c8000420800517003b1c803208075970006c8812c3ebe4000043b8548003c15ccc00002660ae40016085570b00003080482c5800010a0801e8f02fd6481360802cb300348082480d0cd0002e080007f08000e9031525009e05970800720801e4d042c6483000809fc1001964801c024e340014080e2fd0022b4801808163c700054480b20800029080004f0dea81001208248b900011480b4087007f0000cc80480edd8c0008080f319001b74802208008210117f08008080019108001eb030201000a19bdec000e1ef9500022c168b4007e222750006c080220900af0880140803be101fc9083520801d7d002ba4801e0800737014bb0802641c1340090,
  0x80cd6300036c8006080119b493f68802c080071302cd40807c05cdd80024069c00004e08052bb001794809208011e7000ec080180800d6915deb0801c21c618000e1f47ac0046080017f051750811c0800ad90bb8f88228080276d000988841204c29c000208001011d4280801008000970479a0803c091ed8001808a84e70000d8801421ba700046080a40f000774807808355b50001ec80860391b8000401d700001ebf7d74000c4a87ac000e0ef7d000180809b8d00c6a08034afae98011c17fcc0007008001cf136e608014081af030001b8800416fa1000144b76d80088085606f000078803e4bd4b4001e056fc0007808073930060b0800a0800ed1002c9480e408006b902817c8162ade9b0001a03e92c00ac088f43d0001148696027f48002c0809d3d00586080062ee0a400461b3f1800360a03c1500000c804e0800f591cbd808002,
  0x54440c01300800a750064d4801a08000714bf1d8802208218e30000e4802608006a300fc58804eca7ddc00341a7f84007a02d3500198080004f08a34082322061cc035008026ef03140c813e287b40003c08051790003b8808e4081d400363798c000420800eed0f6234801808064030002dc8030080358d01650c80020811861000508800408002330283e0805008184c7000e008010abfa20001e,
]

theorem S0 : RSFrame.seg 52065162000000 52065162997706 0x410400000110500114000114100000414410014410104104000000110004010004104000504045040014511050455454015511454555445415555510555545115551551555514515555155515415514551555555545455555514554554515451555514454515555554515455555555554551555515455514555455555554550555115514450555555515555554554555514555514555555555515554554515455555555555555555115551555555514515555555555515514555555545554515455554515555555551555555555515555555515555515550555555545515551514554555555555551415555514551554555515555555554555555555555514555554511555555555554515555515555555515555554555555555551515555555555551550555555555551550555555555554515555555555554555515555515555554555455515555555554555555555554555554554555555555515455555554445555555515554554555515554555515555515551555554555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065161991808 0x0 D0 7471 = true := by decide +kernel

theorem F : RSFrame.finOK 52065162000000 52065163000000 52065162997706 0x410400000110500114000114100000414410014410104104000000110004010004104000504045040014511050455454015511454555445415555510555545115551551555514515555155515415514551555555545455555514554554515451555514454515555554515455555555554551555515455514555455555554550555115514450555555515555554554555514555514555555555515554554515455555555555555555115551555555514515555555555515514555555545554515455554515555555551555555555515555555515555515550555555545515551514554555555555551415555514551554555515555555554555555555555514555554511555555555554515555515555555515555554555555555551515555555555551550555555555551550555555555554515555555555554555515555515555554555455515555555554555555555554555554554555555555515455555554445555555515554554555515554555515555515551555554555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065162 * 1000000 ≤ n → n < 52065163 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065162000000 52065161991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065162 <= b) (hhi : b < 52065163) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065162 52065163 RSData.cov b hb hlo hhi
