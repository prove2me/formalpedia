-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065138
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:31:48.088002+00:00
-- url     : https://prove2.me/submissions/83de7b28-7d86-4a10-8ce6-5524fd06b083

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065138. Every even n in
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
  0x800061080006d0f5ae1002ea686fc0054080763300044480060803a0304e450800608006b91b5634801e0800191080028d04fc69001eb3d774002a03af6800080818b4d0000c8803c08002ab00c710801c08006ad01c2d8800208b4623000014800c2dcd54005208021f5000a38801a02e4b40262af26c001f8128910001a0801159083464848609e3d390000108004080142100a7b8805c06c490003001d5d0010c081bc9b00061880260802b6f022bbc80220bdd98001a3e1e140052039b70000208033ad03e72c801645ec400074080006111541880047d3910001201c01400065c082000180802e3700e6108056095c96100001c80640801697005f4c80241eac2c0026080031d01f0a880280805345001398803e0e58040018080ac57009d54801606aa400062d86a7c00100800a1f006c24803c01989c00121589400002080a2230014fc80762000003da7bb0956c,
  0xacca4003c080016f019404801408072f500b0e48010080c2b30034bc801402b3540004025eb400260b5e98009403d950006c32191800e608016af000c2c83c010ce7c00600c4dc4700000482f408005175a2c74801c0542ac001e08017cb00261080426f4644008c0802b2707adc48126080033d16c4a880100800871003b58806209027c1000034801e080163905c308801e102ab4001006d824000e0538f000460800c11647bbc8006099954d000018802ab5fdc40002da50600046080296905c73c804e02050800ae139d94004e160500000808003730b3c90810e080025f0240a480d0029d6c03d811b044029a025a70009008000610258308002080890900025c80a8be5854000608002419e405080063a6f640028081767d00036c8008080019903249480ca080065b01251080080800017080006b7075c100704c67a0004a08135230013cc8096,
  0x152ecc009a0803ca7010410801a112f9400700844a4000e08002d711d9808006080215b00170c80361c2878001206572c002a1093d0017a08044fb0005bc84bc036884019e0b30c80028110b38002cc497c0001c0803901000618801219716c006608000590af578806c9701400020080006b080009d38e00100581377f000540800c7700d6f8807a090aa4300001c804608040eb04b2e88006212154000c1a5e2400060802659017f28808c03cf2000182c3050000a0b4ccc001ad88c4800e2080083f008d0c803805a71c00280a6a04005002150c026a0800edb05605084a80800833036f6081080802f7d0804908014093a18006079aa68000cdb7210004c082487b0002e88066080078b00b784803c06d68c000e021518007c0800ce523c8e0802008709b70000a080340802d430046f8808008262430001188022,
  0x660fc009c0809c490042cc85700b11a400380805747000e2c8004080385301a3ac8014751e640016080667d0015a8804a026a2c015a0800097068430810a0801e0701697c801c088536f000054801a082068d000e50801e20000075ab0b48006080170f0010b8803c32e790001855da80004e080008b08004c1040085002e03d878004808059ff0019c880182f18e800540801f51009720801a080065b0067cc805a081907b00009880300800f47001778800cabddc00012b5a2b4000a0802ed3000678805c08008590029b0819608005db00585c82ac09e931d00000c8258083267d0000fc816e267b4000200825939000e8080520e274c00320425c800580801b910b91788066080201102bd9480440803929000d94804208021130021b080481a4fa0000c0208d8002e08063c50076bc80420d70b8003808003a939b318801e0801e4f010e8c80126aeec80006080b6390002a4803c06b7a40018,
  0x80041b10c62c802608076730158b080780800269010360815c080063d01020880640800f07002d60804830b1f00020080079d010e10802e08002bd09714c80c80543c4004652be88001406337000e203900c01ac0802f6f0028ac801603811800180806ee9005688804a0801c8b00baec80c608e92f7000028801808007090023088040080166d017c58802a33c804003e0294e8011828c8d803b621715c00b2acd6b80032080069d006f04800a243ba0010201e96c005008308710004fc808e01cb60001e3c0fb400620804dc90012a0806002efa000540308c800040803a150405f080d82d5100002c7cf83800660f5e3c0108080023b0fcefc80040229ec00261b4e2800d090b2c8001a080975100676c801e05238800540806d73009ac0804008000e3011dc0800c080249b02fce8807229c4fc001405326c0100,
  0x2a4ec0020080179500c82c80060d3f18009a9d2594002608007cf02a778806009dda43000008800c08005270258a0801808053db012190804c0822967000078804808518750001c88038090517500005880040bfd90005c2cbe08009c99aca0012a80a15c00f2080007f08001eb03b6790034080030500a740802a3bc30400080800959183a04804608016a919c3b080140800e6b003478803408002dd3510c08018b00a30000e4cbadc00be08005cf89b6f8803808000b30f063880f42cc160005008005f301f7008078080062399145080c009626f700001082a4067cc8019e0282cc006008004e18b043480320801169034558800c08011c5001910800611bc04001808002233e2b7480fc0802ba50045d4801c0803341023c7c8038081c5c009a08001af2c0340800808000430800065155ef100d00a40d0000609752400a408002d7034624805412169c015417708401340a1eb40034,
  0x800cb31fc8b480f80802f09002204800a0800c5b01207880085a7b98007c0807dbf000b70801a0805f65003b9c800c0354640058080251901d1b4813e2321b80090082b987000a0880020811dad003fec80a60803ebd0019c880480b4b58002a79826400060802263006d38801479f810003401c848006e080064922851480820800e35024228831489eae003b8080003d08001b106963100020479cc00180801c1911b5bc8052062a4800020800eed01870c802e08013ff1449d8803e0805ced000c4480840e75fc004208606d3000070800415db4800241157a0001a08151cd0001c4806a0a7148002c3e8f4000781aeb10006c08003f10794d88088049ed8001808010f1005148802a67e26400264c0fd8002a08171bb000194809a600d5001cebade84033c28fa7c02be080004f168000803246bf7c001c0802add002a3c801401f574007c,
  0x8020ab021070803007a0b0013606edb4013a08000ad7e99708076080006b04b30c8062080844100d4e0816e08047c300089c80784f51840018080799300275c801608000250f6888800e3c9a7c008808040f900a2e4800e631c9000be4d53740006080a40f007d2880900735d8000623607c001804a4e4003c03198c00560807c370002a8816c080ea4d000cf0807e08015970d10c4832a0e04c000aa08014e303a084802a1e8de8003408006d900f570802c0802e3900bf78802808008ad1df598803e081a3f300026c80e408003fb280cdc805a01bef0002e075e340090aa483401740809c7f006d74806830da8c000603fe3000661cd534002a024830002208872ab0000e480b603a700001612600c0008cf100c0058050d3c001403effc018c025a54043804ed3c0012069740001c43a5f80036,
  0x802a7307e4fc819cae969c03e6080016f0800223010ff1015008008ad004af08078080a63d004280803c0efab800100822d690008e8804a2b2b8c000a0801ca30117c08042081916b0012fc8002a10d68001c1ff680008408007c900e148801408160550000b080280459000030080003b096d208054a4c268000e080139103b47480460800083038cd0803c0800e5d038e0880180808015002718800c0803ec3047070810a08001fd665bac802a021cb800ee0804f2502376c805ab8f8a80120078138019e08079b100033c8156078f9001c208e8d2f00002481bc8cdf5400022fcbf000761bc3fc000e080560b008798801002ff880002080004f08000710406dd000c03f334002401bb3c000601e688001e25be84004c085854f0000b480c82a54f40016080615500253880080804639002698808e0f52140060456d2c002c08021c700628c804c0559bc030e,
  0x350cc01ba080010d01e9d880980802159112f18806408ece13000060803e08000a7058784809c03f46c003604c0c0003608019a3002d4c80400806e750118a48012080013d2a03f0801e107fac004405432c00646be47c001e1023d8000e096f68b00002c8070081b74b000f0c805a08001c957aae8807e0469ec0030d9584c007404333405560e44080062080ac4003c080b5fd00655c805e080095900e85080480809e95000240801208000e508520c80080803037005e9c805a08010c90286188022080022d458c048030080ce150001d480440800a6f36617c804004944c00d20800b570ce868805045a208001205ba14006c6f593c00520442f8006c08023f903ec1080481459e000020312c40042078ed80054248090008a08008270615748046080148d0015f080da080314b004ed4807c0800e2100197480320acd8000120203740024,
  0x80220f0047ac80140555a4004276da4000d2105af40022168198001a16054400ee08002930800443013c99001a080544100533c804658db98002c08004a30800611006011031202019401c019473c001e08ffb4d00003080380932d2b000020800a0826033000b1c800e81cb50001c0800065080010727e779007a08021b3006b8c803a08001c901905080fc08000c52239988026080a20700058c8064023e7400800976f7500001c80b8096229b00000c823c5313dc00360800083080008b0a36d100100800709023310801e08000e309318c800e080040f016528801e1a6bf40070080158f006f54800e3b168000221354bc0084080c3b50010a480860738b80024080016f37df20805a04ee4400300ef2fc0024080a42700214c80820803f0b046380803c08022a3005538815208631070000d4829e080ca9d0029e880600800bb90022688182081c83d00118480220801acf05f9a0804294028400561265b00012,
  0x5f6d540042080002f080008938bd7100380800529026020800c0806f53004f28801c020c10001402d5c800844d0020007608001b700ae9c8050080246b00cbd480ee0801aad20a3188006cfb16c002604bda0001e0808c9900117481a408067cd005d7c82c8080079d41a24c81bc081857d00036c80960b2a580036080048b02d06c80fc080398b00045c806808001a537d6d4802a08014593995e0803417c0e8001a0492ec003608338cf0005a8803c0808ba9001760802a1b7174006c08012b300697c800a080f82100336080800801fff0015e0803408018df151c688042587124000c0281f4003208044590004d8802a08035d5005f5c8190080059f008d3c84ec01b98400380800337080038f010475000c080059300de44801c08002cf2406fc801a0801c33000d2880be080568d006864800607a2b0002a080092b01f29c80560a20500034080062f12cd9880200e0cf800a207e434002208000e30800101011ac101aa,
  0x80963d000444800202bc280052080293f0054fc8006080253d0049c8804208035c300d71c80446bfa7403040800fa3002b2c814008076b7000284800a03e4f0003206cc34004c080050903b7cc805a08000c719a640819a616c6401b6170720008208350e100063c80c20862603000058809408000a32b7cd0803208000e5018704805a0802f5700c6988030a3ae8800400811291000be88006080025f02b4dc805406842400c6080110b2421d88002080b59900a0f4828c074e2c008c08018d9005b64804008005290329ac807e081328f0001088054339ae0003809af30f000010800a080305b00078c80140808551002104800a08007450d0ce0807803b7300078080006d22b6c081d00807603005c60829808077b900315080440c6a48003a2feca4005c080017b080020902b8a500760813a590001b080480803841004ec08030063720006e28f4b400ca08003c7196950800e080037141047c801c080017502a6248024,
  0x80127109dcac803a08006d90053a080440330b8001810d7f8012c08004c10551508082d9f854058a080baa3002ac881a40801fa50803b0802a08002dd7d597c8022128c28001e9ec484007205f1a8001e1fd184007e080003b21000080247c225800361e876c005a0823c570001c8800e02a61c006001981400040800b2900264c803802caf4001e0803ae50233088040080413300391880200693f80046080023b4fb06c801a08e8c8006c0800d3f026230807008001251d3490803c0800377005c58802a0801e1302d2f480740800de7009bfc82dc1926ac03de0463e8002808032a7000528805c08d46000a0034320006c03dba8003e01e10c00660800b999ea9408030080a6cf0027e080c408004690af458801a02569c001208015c10f040080760801b4100c5948012080015d228f90804814532000662885dc00120626100012,
  0x807f7900b63c80a20806f4d002c60800409980790000188036084789d00005480020ad5e80036023ccc00b21147f800025073ec00240800923009b14804008006490102e480547719b400380bef9c00ba6bf80003e23e823c0078080042503471c804a1d68d8002408066b9016450802e03951c0018080187704173c80a426d01c034c0800463029f34800222ee00002208007c9559fa4801461fa5c002a9b384000be07301400080805efd00d0b4803c09c5fc0028080037701cbb4803808025130221e480580eb464002408019c7002ff4808408000ef07e7d480b40abcfc00f06a1724000208079730028108070080008b080011b169a7100380800c41003ca080043c9d380086ab076c007004d79c003634f68000261c88a4007e04136800400cbbc800440800cb3016b708052081a5cd001bfc8002036bf8005a,
  0x1c1ed400c808001154d8e4c811808013bb0d2834803e02b5b000344041a8002604ad6400ca0806571000a6880420800b890029048012029d000018080017b40665080849323b8007e0800119080023b0390e50026080bcab000980801e0414d4002408a26c0072080035b028dd880c408008f5bc739080ec0812b6b002e1882a00800a13012ab8801605b8e4000e0800209032ef0800a0ac644003c080143b0d527c81404ae18400ea08000e908001072758910048bf51c0003a141f0c00f001d73c007a1785280100080139d329358812e08012cd00f1648034079c440018ab837c003802f03c00b2083f2cb00009080080800d130060e0800a0802b4b000924804e0876f000ea02c994001e099c60003001e780000c227da8006209aed4000a337a7000e0230c9000040800ae5228ac8807802cdd80270178368010a,
  0x800125016ce08018080332501eab080060803f5f005004800808006d9002b4c80580800ce31b9a2c8002046160002a08014e7268c4c80240800e5d143e1c800a080017f049110803212bdbc008e0df8f0007e041a0c00a408002b302d0948124080015d210f9c804e081544f00013880263ccdb4007c081888d0013148302080f881000b008078095e0a7000010804c080102500fac88032780d3400ac0800ab500606c82f40824e0b0011ac802a055c800014054718003c080159702b8e0800a08f37c002c7a27e400dc045aa401340c1654003c0624a40028b3bfd400020802f6f0237888006080223900463c80547332a4002408041bf03d52cc01c0801d870e75ac803e2247c8004008001eb009708809c01a9a0038cb26ca800c00db5d800120816a750000f4804642f7c800560809ba700839c80040abb99700000c80480800f0b002724800e0c440800a6,
  0x81c50d000634807e0801a171f45f0801c08000a3080077902614900020eee44000a0800d3f17c0a0802a08022730006fc8024661fa4001e08004cd00ae18801a0704bc004606c498000608053fb01bb3481c404c1d4025624754801524cdaa4000636cda80010493518004a2933b400c608217f1000148828c0825087000cc080aa022bf40004098326900002480180833475000054804208006836da55080922f591c000408281890001ec80540802c17004cec80260800829080089f002031000a081933f00012c800c6b345400080dc1a4007812d87400040803bd1005c0480360560d000200abb30008a44501c003c03d3340052b95c8003380804fa901fb5080780835cd500086080423caa8c00580800ec3002424801e31b6f0014a136d7c006e01d140028602d534009608021d7007d88801a09068c00660800761001fa88034,
  0x800d2b0165bc8016080b8d50047e88012bac5ac00080800b5d3f57ac80700cb7b4013407560402ac0800bf5014404817a1f9870031e0804bcb00082c801008030df01c014809c2cabdc000c07059c000208006d900338080220804f750009fc8036285b70004808005039a9740802408008e106b23880120800fb5004674802a080095900d980806228916c00660827f25000230803a2608440024082827700009c804ea433e80024080035b006c90803c501bb8006e080108524a4fc800a0847b1b000048804a66feec008a2cd440003a0801f970110ac8038081d1c10007c4805e08004a3019fe080a40a4878012c05bf00001608005518954c482ba0800047080009d04ada101fe96db9402ec0813c0d0000b4806e08016d9005e10802208357bf0005c4800e08553c10001f0800608007e1003ea4801c081af530015e4805a0802185055ea8802a177abc0014034e340042080059303da688036,
  0x90770d00003c80260b291800045f778000060805411007464802cbe199c004e080013d08001c1019781001808010e7004f70804e294ddc00880808dad001314846a6a78d0023e0804ac301b5348060087b00b000054802c080e453000f7c800c0865ed30000c4809a08015431f15b080140800fad006cc880f6054dac000a08003355447b88012022b840048038afc000e46e1a8000a1b212400020800397006d60800a08037f30031748002169178008e08484b50000548056aca300003a0800d8501187480aa0800a311aec188052080205103852c80320bcc5001ecc2c768026492a2900046080b6b100066c809208493850000a0811808001990197d080360801a03017eec8018080052f14bbb4801808234430000e480200800047080006749216d003a038190002a7e84540006782490008602d98c001c0811da10040bc8078100001d485b44803c18ecf40026080191501dc68805a,
  0x802a250783d483cc6791bc00289ed4ec009c080065320fa84c002080018d6ed6b0800a0800d130184d4802a08032ad007188805a0800097440b44809612e0e800120800359b6dc6c800809f224003648272800840284c0002202fde4009208007550279c880280800d8b0055f8806008006ad286f688008cb9bd80016182e140096080118d0d1e20804e08064db000c5480143daf140010b1fc3c00240802395000fb48008355b1400520800eb100e8808014054bc8001c4e3c60001e08015670100bc80500800dd50c2eb4813c0813f3f001c1483f804d51c02b0080123700144c8032085d731000268803c080c8d5000e208042080890b00055c801e07c3a00018054050008e080288104fac48048080c42d000144803c21234c002608df40000a03456c0014675b9c000c1198840010937044001807437c00d20800bc3380f888012,
  0x80721901821c801e08018c70bed88804204194c00ae181b48005408006f705a63080908c09d0003808052ff0039e080041a7e8800840802659001ad080740800bcf00237880c00ddbd8003408159cb002280800604b47400180832599000444802c1f9b64000a1909c80066ca0ecc002a0ee1e800021b5f7400ae3dd7080010072f1800060800e8f0ff7bc805a41b5180062abebfc006608005bf990f9881020800a39465c748034080166d059c04801e24a2c0001408007cf007af8800a126eac00cc763fd4005a0433f80006399a2c0068082e3a500029c804608003474c6bf0806c023b98000275cf34002e0800bcb59f35880a208006a3006b4c80480231840050022624000423e3a40036936a500002080935500aafc80360613c00022081193f00093c803c03081c007e0ae528025a,
  0xac175800240800b3f03988080060808047001e04804246b310004021a9b0013a08086c00600ad7d4031c0800133080023304025500780800f530bb9a480b40800503033e64807a01f988000a3d8fcc0020076bf401a8085d42500008482360819bb9000098800401d5e000aa031474001e0c88900016080026b554f4c8048108f0c004408024bb00afdc800c16d8c4000608b2c8004802609800c6557e2400040568d40024d381a40050c5c284005a0800b9b017d3880280a32a80098426d7800043fbbe001b2080031300675481240800ab524066c80c00817d730000fc805008018eb006fc480161323480008045248001008023ef002d4880200931e93000028804608008db421d6480080800d69002fec804808118cf0003d4806608099bf006800824608009ef0022fc82da073d4000f80809bf9002ff080580801105012de08036,
  0x1e48dc001c03513c001208a570004a04141400420803b390006688078093b98013808016091df97881740800dd3059f9080400801367020cd080540802c410006a88078d788d800147cfd5000ca08001b102b26c80140810e1f001f2480060823b0f0002088094213a80001801a2b001a4080010d39d3088038080023b2ed738822008c3b150000188170080120d0a3a488136c92c640026080114729f3c08006029f44002808038c5021dec8036081320b000648800c13bd20002c4050980012080073701186c802a0819c8d00029080420804c670007e4800a02f41800ae1627d4013408090c100361c81480a242c00b60800da35c30a8805808001372e21388026739aa4013008011a100105c813221cc4800ec08028d50036e0810c0d2ee800a20800f1732b5e48108480b64003e69aac8003608012d100112c80a63bbc8000360808d410002048026,
  0x80008b0b228c81920800c25002a98818c19b260008e665544008a084e103000210819a080017508002ef0171950180080ef7100010c80d80bd61c000c16644400340e85b40030080035b113b2c802a9d66f8000c22284000780820221000570805a0800737036c0c803c3d527c009e03e0c8001607eef4008074035c0052080243d003738803003064800080a5c08007c0be2f0002c0800e090a25c88004080015b26889080505ead50008a0802011007814800a08001fd08003d7014989000c080421f0097b08026080022303c0dc803c080c45700440c81cc3f0e940050171524051403bb8c004a0802665007348803a0cb2ec002a69aef00042080063d64ea74800810653400603a196c004602ba1000080800089031280806654d94c0064080ea2f001bcc8054080005309df1480062cf8c8009002a9d8000c02ee00004a,
  0x8005c90720e4801263094800680c0ef8003a026a54000204d390001202d614003a0899d6f00007880320800f5b022574809408000bf01baa4803808070bb002824808a9650a8002e081d02300017480fe0802f110821b080760803e41021264819ad764500012131c2c0022047118004808000bfc5fce8800803c51800340825429000060806c080cb35000a088164503000044e0803703003cb4801e080013d0ba108807a7b29bc002e2c95c8008c08388370005c0802a08e198b0000148052080f5510001f880024442b4003608001c908002e702d059007e076e5c0088031e8400c60821bff000cc0811a0801aff00f474807a0545a8000a07410c00060851ecf0000d8802c278ae0000608086d10002a480a210dbf0003a07d37c000c0802ec1000b7c800c08021e9009cfc806210a518008e080013d06a2b480d408056e70024bc801802b36c000c,
  0x8023e3003eb8800208022b7001d24803c08349930000dc801c08008273fa974806008248ff00044480120891133000030800cd0d0e800420ff654001208021350f97b0802c2d6da8001e549884004e8706e000b80c06f0002c08150f70010a884504d1088001008009e302be4885165f7e04003608001f7080030100d50100382cc3b0000a080062318a95c800c084cb2f00020480200ca7cc0010083a7b700012c80200800d551cf06c80240800515043f84800408196f700015c800c51411c001a080179f09cbf880346819c0000808034e100631080b80808ad1000240801a6d5d6c00287fbbc4002c04f60c0042081c8370004608046080004f08001c904f77d0062080055d0097d081300808d290080d08224080581500efd8807cdab3b00008080042d003620800a08004c70495b4802a10039800180800dd301162880aa08042050004fc806a55ad600126c54d5c01c432ef9c01d8,
  0x87733404b0080366d006d0c805408027730005cc80040800c8900444c80de080089f05d498803c080023b3253e08038036f10005208001f30e2dac801408022e507234c80060800a6f008de88064085aba10001b0801e08008ef00627c80de0800665003c78801e0c806400260801ebb0009708078087052f000020801808184150014b0802e0800b89006ad4804808001a326f124804e4810680054082e5d900030080240801d4b03ecb88018080149900289881380801723002568800e080069d00e0fc804c080887b0011dc801a08011a5001a90803a0c480c0066448d1000da01b1240048081e58f000e74807608000d35d5940825a1b04f404ba080187f0512e8802a080f13700138c80143d067c000608001190ae730802e081cdc50004a4803003936c009e0583b8004012ebf8005a3d3e6c0026083749f000128802e0828bd30007d48054080095f18cffc804808008ad002a3c80509adbf40010080098f0e62bc804e,
  0x8fed7f00001c802e16a1c0013a08004eb02f98c83520815dfd0014b8804a1cbebc019e07df48008808002bd080808802008a94f5000028800a08005f3097dc4800c080147531babc80026d22f800100804f4902b908806e30041c000a185f88005039c628008a080012500f28c8046080079f0b938880780737280020080b885000b68809a089393d00006c8144080015d080033503ab8504e608003591d1ab080e4080017f3a243880fe080ea350031cc804e080412100cbb080482a64a000280839d4f00009080080803ba501c4008028936e7000420802ccb00a1c4801a01c6a8005a2d61ac004208253790008c0801207a144003477ed04000203c250007e0508cc0040045b04005c08038e102f414809c082135b000334800c0804a6b036bcc806a0800e950012a88048084496b000348814c08023ef00511080640801b3700616880140832b030007408010bf89e0002092cb60019e,
  0x80d979001f08806040c6c8001297401c0056068b58000c3fc410004008137050001b08062081d4af00096481380811fcf000d4c801e08021b500f2208022037c5c007880607c00aa082b5910000588004060870000608bebbb0000248048081604b0000b48084082d4c300027c8026346ca00052220c1400e646b17000ac0800841619ea88036080349d007f74802008025d910c96c80580831f2b00006c80a2080004908001a312928902100d645803d8139668000c080033b279510800877ca800024080004f29e978805208005ab00f8ac80029c7130002e0807bfd0044dc8002ae32b00084080341b000aa8805a0801a7d145ebc808a031e20000aca76dc0044317d5c00182a6b3c002e13a688004208002330c7c74805012aeac001e08088a5009cc88024080041b08006790081b10108026a8001a808005ad0c9390807247889c00243ffa2c0074,
  0x844c2900008c806468a2f4005c08791050000d4807804d204015a0800c8992cb8080aa080015d156cac812408000294566548072080267b00510080180800a8500e7f080140809a6100d118804c0dfcb000500821b0f0001308030080993b00305080a008006832789d0800808144c100014080220494ac001a0800b99001748803c8e7510030602faec013608001911252688090080038f01954880180804393005088808422c200004e01cd1c001a0800f294e2cf0800a0812f35001dac8054038eec005003bfb4003c31dc6c00060801727017dd08048080010f02a1c081607cc80002784e8350000670a60c001608005f3030258810a51fd0c0022847980003c0803daf00b3288020080c5fb001d788040530a1800d20800bcb029b8c80200800c950684ac808a0801357148c10802a1363fc009a03d90800aa082e7690007ac81e609e2280036a8625c0022,
  0x8028210359e8800808007e12cc2e88058080080fa78ab880500c7318002408002f53ad780804008b200003e12217c010609a762300001882be21c48c00e602fb100010177c30006e08678470000dc801e08000e50c4478801208107b7001ba480de0274e8010208020fb00997c80160fa6680072022f5c0240080029500803480841730ac002008009f503087480225319d8003208005bf00b884801808007c9032b1c80063d86f800466238a4000c08007cd00f7bc808c08003730a614481a43b752c02d40df284000e080177b004190803c064958000a14d5640002044c00000402ad9800320628c40004090c8b9000054812c081c71b0011c480ce09c290500000882ac185440004c08004eb0044588042080552b022e8480903d239c0036131538001412b270000408006230b20c880265dc6a4001608255050002108026,
  0x8fd907000038801c080016700fea0801a08e6945000044805473471400d00da3f4003c08000e308003cb06741d0026bdef60007e08001af0094b483dc92c514001408b7b41000034803c0801d7b0e7c9480fa080568d003ac880d852093801bc6b529001a4080026b04c2a8800c022cb0000802aa00000696820c00660eed6800dc080222500d110800c0466f80030049db80044080096b0044b08006c3f86c004c080088302268c8032023618005e080dfc0008081d1c500010c801c28d28c003e080098f00b468800c0800f0b0021b0800608298ff00006480040d2e7c00920ba92800a808024c5006d78833a01c074006e08006f100c9088060167d0800043a9fb0009e0310f4001207d05003720839011000164813602c5800030307aa0001848e670001808001af0876c0803e46df0c0082080089f008ac0800c,
  0x8076b5005a00805a080110b00b34c803c02745c0062264cd0002e06329400621922f000480803af3001ba0801c09e1a800064dc91c00600800e5d450fcc80541a7834003e08004698c30488036080476f00200c8006209a40003c0bb3780064080018d07b480816a08029030015bc821c080199701bc9482460827601000238816e0803275004114800a0801d71003228800e066c5c004608029d709bbb0802408003a909d78880a2080326f028cd4807e08025810038e8805a080063d19b08480380800da300b7bc8076080092f86df188006481cbc005423a0cc001e098ead3000018801a08003df03017c800a08001fd01db80806003e4c000300800b930035a0801aa8e2f400820d99f8006e0805d5b002d0481ea080c8f9000cd88036083833b00078c802a830d78001e08010791772ac8086081c70004608009f505ac3c808c0847dad00007480780b39b400160800133732210802c,
  0x52c768025c30777002100f4d70003008066eb000c3080140963e80016330e4c004e08001cf20850080020801bbf03d3e4800c080214f00a0948010c2e1c400120800e270d8d20800e090f8e30000348034080020b0261fc8012081278b001a8880b608003ad02c20c8040080051500aecc80023adc98000c6df3f0004ecc8134006608032b30243f882460800aab00961c8186022130003c078f08002e0805d3d022344824205b0a80168080052f653d68804208d2b47000044800a08000e9080014b1b1291001a17e18400c008212a10003bc8088080112d00a05c8084080079f015c0c80840800a6303b9648006066150002401c6f800420804ffd01953c802a0bb9b000140c75c800061076e40016081ad43000a508030080011b190ad080b00800c2f0b6ab0868a13db6c009a08006650069a880260ef2cc00042cce4400680199b400400808425001a948012,
  0xe9160006c061818005a080060d3780e485100803a51055284803c052524001208b67eb00001880204c73080006083337d0000dc804608002f5054240803c08a55d50000788014080187107bb608012080048b0ae1fc801608008e900951080200800dfd01d030802a01c7fc003c08928990000bc802405585c00d60807ded0109b080180800b119469e0833804e7100058080003d42a680812608018b90f5364801408006a3015b2c804c08008ad001b6c804a073160004208030cb02bb4c83e8080433900be14803e08013070895f080160807a27001104800608003fd0a2eb880120804be500621c8006081497b0006a88014115780002ec547d400440804087000e548042080064700bfc880060800f53022e34800402997c006806c86c001021e934000e0cde2800340800199307410801808012470061e08008b141f0000c4f8428006408001a3daae10817c080030504af7883520801dd70522fc8056,
  0x2959b40030080189b0b11dc823e8c7f60019808007db03b1f080981000071684dc08028116fd0007e020ff4001a0801fd30294408012028fe40012080fb4d002468801c304ec0004a0c61640024504a0401240986ac00eaa54638004a08950c5000044800a0802063000de0802409d364b000018803208eb21f00001c80580805e2701272c871c441bbc000c080fe69003ac4802e0803b1b035d1880260809cc100646c800a0800d85012a688048877788002c18cbf0006c03005800060800cb300dcac800608003d17686e0802e3daf0400306de06c005aad6af00056b1b6a40006375ed8002891e948008008011fb004508800608161230002fc805808001d314793c8024080138b1c9014802a080a3db000c30803c01c188010219d76c003e08002a101682880700e90b80002663c7400d0030a2c005608eb3a30000388304,
  0x8002f9044d2480124bcd08001e0bf55c003808003012a49f4803c1c1804001008019ab152b148056080132d050398802a53c80400be080063d004638803809245c5000038800a29ca9c00420800fad604fe0801a08016b500611c80b20806fb50111a88072080a26b00017483260875af10000f881965328e40032163e68004e0801feb05ffd4805a0802c2f006f88802a02f1940006080226700363880640800089080015d19bdb1001e080059906a55480180801d7b004824801e080812f007a88803201bb74013c09abb400c008011d104bda481dc080042d03c3f4800408053e9001944800209e31af00000880100800fe9001e78800c61c1100020080083300b69080400800257d6e810801e080230b03c87c80380804a81000634804208058f1015d6080a208064db000c34802e08027350009c0823a08132af00018c824608002510a5b4080840695b8000801b698001e08006794c6cc4800c0f1b640010298a04005c,
  0x80125f005c708042080047f005e748032081889f000488803408002e30814e0803201fd5c011a08024850061d88040232f9800320828def00066482d008006cd18551c803419d82c020c08005a70d88d4836c3d9dfc0004048174003c50e83c00380801b9d00c4548034063a8c00200800f6740d12c802802c37c000608024cb010e78800e504f7c000a080535d000b28801e08005d1003dd480420800f590042188084d92f00004e0816a410003fc800c06b5a4001408012c10b948c8060083f9eb0001348066029108000a080328d0004ec80660772f80048080f01d0001088030080010f01ec18802a081e2bd001794804408005cb14fd1c80ca0800595003df880da0802fdb0245e483dc250044006c080079d1eea0c80180336cc006c0800949001cd480682ae1ac005a05948800cc080032b01bf50818a08185270002f4816e21060000980818daf000af0801e08000e908001c90b6abd0004,
  0x80035900733c80a03393fc006e070d00006c0297c80016080006b12ae6c85c0080010707e904822608b0e7900003080200965853000010800a044364003608092bf00d9b0800208013d900fc94805e08318b50005d0801208060bb000324800808002bd0061e4803008012df0096bc8004080017f3a9c148030080124701f734810409d97c005e0801e6d01803080120805671008e2c80026ed4e8002e27abb4001e08011ab000ff0803608022870e43fc801a50c210001e0800f9504c3248048056444000c1ef37c000a08459df0001988044b4d1f0007008ea92300003080a40801f75012dd880062ecce4019e0801f4b03f86083ea736b1c01080497d40118493c8c00a83fa044003001f3ec001e080032b06fea08068080044f028850806a48a8b4002001af9c002e70f7a0000c08001993423a8800808013ed0019b88040084d19b0000a8800c0804a030022e08078,
  0x800241080037101e2e90026025ae40012080015108003d7012449000c08000590585208004080d7cb001bd8800602e644003c0800e5d00120c8012080103f12cb708036080215f0126b4800808004090111348030320fec00820e6a9000140800e1d0042c880040801025047e20802a08011590bea1c800e080268f0018708036080b39b0064f480120801d9f00a96080760801c3d0d77fc804808009252818ec8072080014b082980802c15284801bc0f0890003a08007ed05f76c8018080026900933c8012691308009875513800220803bb900147c80b0080273501d44c83ac3c7e84028424cb0c000408028810be29c80060800761267ae080e0080755f0108a0801057e1c0001a080b28100019c8006084c325000280800c137288004c0803c970050d080141cdd58001e080730d007e8c80043140c4001408015c1002c3c80760801933020a3080a40bea3800c6080315d000754800a08483bf00004880060274440020,
  0x166a440006579478005408010211ff570800a080a6cd000234801a082473d0000c880543d1200004e120a7c000c0801b910045f4801804724c00400a232400121cc938000c9f9d20003c04a418002a080f0400920819379000550804e080029301966c800c098a1c001808008f507bc04804202582802ce01c28405a608006d9002be0802c5d4598000c080392f010090801801ca800028059070007e08002411c472480084006f4005e95db88000802cb78001819c138004241358400361a0fa8002e080002508000472a498d00840800fe9023cdc8014080046909aba4801c06ae3c0012082950007808007450046e080143642e8003c303d40015a080033b167ab4812217c8d8029a08045bb00c88c85468d885800280805d5b0044e880260801d8700eecc80040226ec0012080023b08002bd00c6c1000c,
  0x8005d1003510802420b4b80006080335b0006fc80080804d51001d44801623baa0001e08021f5058a7c802c18380c001003e82c000e0780700060b68250003a082b00100042c801e1b552000240227e80048084b86f0000788044080188f011d4082e60818a430025bc83cc08000e3034fa4816a053998001c08123fb000750800601f0ec001e0806b95000318808c09041af0000108028080064714a66080740992a80022080004308000c72ab2bd0020cd380400160800527006be880263045bc008e309f60001a036a3c000408026dd007a34803eb54128001e1789fc0012080013933a86880526f4434003806799400ac0802d9d044c0483960800c2f00591083ea0880993000024804412b984006c080083f80a40c80541ca464002808011c5031eb480600802291000b6480060802bf900667880440801ab1000cb0802a08104bf000a9c8006080008301ecd08036,
  0x1a6a8001c021270003262c9cc0142205d2800987418a803dc08002ef08bec0801244a2ac001408001cdd6f8c48004d2983400060701a000140885bb3000128800a08061390021cc80480802f2700cfe480620802903049c10801e080307d001a748048085083d0000dc803c0800a1f0f7bac801c14f0f4005c2b8e8c004601b21000261ff63c01cc1278cc006e07921001ba066abc000e080629b0007c08042047324001e46b400005e01e66c00e609258800424d87bc003408000df060ce4805c080091d00ee4c803a080028132c5e0802408003e5008298802c0804505000ec0801e080155f000b8480760800dab01ccc8820c08026f500068081a405cb28009a08011a71d58cc803c08009ef00183c80240804f190358bc800608000d3045b28801206c14400f20800713952f90810e0803c8500b02c840801feac00061bd5e80004,
  0xd0cf3c00220f3798003008002650167e8805aae1bfc003c1cc61401340801a3f1fb65c81bc8f1d0c002e080013302481080bc1b88d8003c08003a901d660819633ddc4001421d4e40058080094f00a434800608003f10b6eb0806010d7f0005008016930072d0805808047890183c080140859b25000088808808075d101900880cc142ef000f20861f3900013c804008886130000cc805420b44c00b423fa0c002a080811900aa888038080b8c1000a28801c0e0d000032080079d004cfc80729bfe2801c006f3d8039008000ad0f73388170019ac8000a42a82400200f3cc40048116e840028103014002408001850438b4804e08003012fc9a0800c080355100a1b8802c080496d000ad080240bb5f800183ff158012a07b6540044082f54500026c802216cf08005408029c300ccf0802c083bfff00012880960802b4b0018148012,
  0x80856d008c308028080d217000c0080960802c0901b99c8090080033700cf9c806e080085d117b68800608149530001c4805810b2dc007e0800fa10c4aa0803e08000950a4ac480160805da302af78804e0801619006cfc800c0273fc002a0d095000262ba8e4006a3be9b0003c0801d9f18fbb882400feb68024c080032b005c4080480816a15000bd0800e155f0c006008000c537b0948024080f551004bdc80300801b8300a9f48078080305908995c806616bbb0000a0e0e5c008c081970f001694803005041400660dc6b8003415fc900008081bfef0000a0804e189b3c007008000a7aec23480364dca480014b7e39000060b93d4000a08050e3006bd0800e5a4f5400060800029080006510524900a82ab6c80010081c1390001f880920801c73006b6c80460803599032028800c08591dd00003082a008009490026d08086904814009c0801b050009bc801e02e0f000ba,
  0x8a993f0000288016a994ac00e608425c3000290800c65c4e800420800da3018ed480583950c4003c053664005a8856d8001e03a68c002008060ad000514811a0802fdd000fe8801e085b46500003480d00806b4100030c80080800fa30cdbc48004317d0c0114067074001e08000b3026a30803e02c5c401b00801fbb002f848286472668003e0803199003d04803c082905d00006480460800107080023b00d729000c292230006605edac001e0770e8003c08017d50b0b5080240807a4b001338804413a780004008002511aac0080f808002cf00cdf08264024ad8011408004a904046080460800eb102d75c800ecc9298005211ed94003005e9ec001a51c04000524bdb2400321725c800540801bd7000f70838a08010210a7abc805201e64800ec0802b69099a008028089573500003080240800ce306b7a88014080037304784080043730680074,
  0xa8a3c402642ca94c01de1000013156000800c080016750b758803c0800d1f00cc3080082ee6a0002e05cbbc00500197cc0024029ef4001c080074f09f6cc805004bd640024081678100022c80100808f9900a05c800e08012fd00ddc080100802875006660803615159c00480803a1502b5fc801822d5ec007402092c002809dfbc000e4cf1e000648d7c68000608015c10023648408194acc0024086964001e080189b01b138800e08056390121cc801008044db03caec80fc0802bf300fe4c801e01b5580008080b21f0026c8805408007d33750708048080699700130080c408007cf06880881da103f1400320800935006460805a1ed1bc001230e58801142fd52000f00800ae716a980800c08000a302be58803c080062f0066d080765a4d04001408049e700253480a60800443046e30802c70628800280fab4800865d99ac008a,
  0x80005908000b572d321002c34121800400800d8d193ed88020080d4e1001e08804c0683d000020800ae5012404803408002833bb074800e08eb88009c2a0cd0006a0863d6f00003c8062127c78002406e4d0001e0bb4e40036229c88002a183b8400720803cf10028d080280404a00032363b8c003a0800059034368839e027e14003c84c6f40036080060700e4f8802809e8413000018807a080378d002a64802e10cf98000c08010f1005fd080c01ad2700012bbe38400382ecdec0048b43bec001e135b5001ec0816a0b00236880e4082c1fb0000508168029720000c13ef28004c032c10003c08008f9004cc8800602343c005a082ec03000228801a080031301c4e4800a08136490004b0800e6eb3fc00120806e4500c5f0806a0800aa903003c803601b1b0001204be4c001852da24005408004430173648518,
  0x88a9d100001c80280800a632667e48006080743f00040880140802afb028300805a0801f910378dc801c0840cff00027c80380b9a2c00c0080fb170001f48234080047f035d94816e080041b005960839008197770007c08114090bd8005207a88c001e0815511001248803c1179c0008a08000b308001f7020b8d002408fd9c001a081fa330004108046022704001208051a1002a0080020802b3d0202c4808208004090270d8804e091df4003cc2b98c000e0618080028153af8000202140c006027025400c0080092b14f524803a20000050800035b250c1001e23fb2c002a0823bc1000270803c0800b9b111258800c08002f908004cd00f361001808378d10003f080540800133033648808408001371b4ec080080804445002c308070bba6d000a80801d5d0ee38080960800f0d00959480020800e570bcc90804c080c6dd0002588086080010f080018d13e07d01d208016f70bf29880b4080849500276083240544c8002624590c0016,
  0x63c8000100802029042ae08080085e5f50000e0804c9845280158080022d0c15588456080108700d3ac818a181638006e4c222c008a9e50480034b52900005a0822085000da4801408008e146d11c802e08013bb091e48803c32457000060804fa902280c805a080c145000330801a9af27c0054080f99d002c148010052c74003c033b1c001408027a700f1cc801208006a309157080fc080eb6f00327880040802f4d02df30808c7091480030033a5800240837561000130802a0800751066f1c8094080062b2b9dc4801803372c006c3656640014080012500d444805a1ae0f00040080010d04aa30850652c6640012080affd000700801017382000240834b6500025880d408057d10002f081780800b1b069c00818073830000480800a61267ab0802408009490026e8801e08322730004ec806608006650350a0801a08ea24003c08010f101b5548034080003b105d748044,
  0x80652101cf2883961010bc008208061c7011b98801e04fb3c000208f1a87000068800a088687300002480320a2890000a0802d0700867c80a21583e8001a0807393010bbc832401aa1c007e0800e350161c0802808008a500429080a808037d5037560802a50a924004e2a7050005a080e0450002c4803203adf8002e08006cd0090b4800e2cd560000c080c7fd00732880400800ab540a1a880140cdea000540e2d68000c01f22000184ca0500028050ca000f00971400012080628d00027c80bc2508dc04cc11affc016e0800b030645308012080030114bfec80300e2e3c00142041940004083ebeb00054c809e0800509008440805a026dec0012392b280058080013708003df01ebe900180801feb144888800c0801e070afe30801a08013430977d4801608004a300c5108050396550003c181408007e3649dc005a0428980024,
  0x329230000608003a104621c8030080283d0011ec802808026cb00b2148182031570026208003c714322c8056083604d0000a08004080d1d70001c880260804bad00335c80160a5de0001e9d485c0072080033d59e7408032044ac4000c0800a9f001c34800a080075713c95080120800503004c5c8038080c94100136c804208000e303ea08805a080357d002a9481f2c1c880001608090e9001f2c801e0800511077628804e0816f1b000c0c8138080072708532c814c0e3aa401741678340040080039700932480749ca1ec030c626e1c0060952b1c003408017ff00117c8084085a4a50001d480360803139048870800e08003b3010e7480100855b53000084803e11c5d8001c0851f49000180800617319c001203d4700042043df400200801c4500b0a480640d4d3c00780a54ec004a080006502c8408010080bcb90001e0800c020b08001e0802a130024fc801208008711476488098,
  0x80810d0009bc800608022e5013be88016080001f1972ec802a08001e70bf2c8801209f98400080879ebf00007480a00800511097cbc8002115c600046024f5400a20800fad002b50801a05633c037222daf803d27fc2d4001601f8d8002a08001cf0b8ecc80600801b470009cc801e08005ab006f48808408107ef0000f0809608000591dd60c80f8081cc310007cc8036080303b033808801e0de37c000aa5481800662d6ec4002408008333e4edc804808168430004d4801a08181030002208010c5550000060752c40032087af3b00005080ae080b04b000544806a08003d70050a0800c318528001e0800b6f5d62648006395a00001e343fd400180d521c01200e2c5c00da081fe7f0002e0836c08b16800046e5bc000b608082b500968c802808024bb000834801201b96000780891f000142bfb980010218208004208002411c8b94804a,
  0x809ef9001b68801c18f0c0000c198b58000e0892b3300004c804c080006d08002a514e26d001a0801723006040801e08b245700001480120260e00018a5c9d0001008005d501af10801808024b5003c60800c08057af000f48801e03d95c002c07fedc0004080976f00566480420801fb500c618800cca071000020800b1502941c803a08003a109355880aed9bdec006c08020ed0d16f48008388c54005e080064903f858809c08001df0f636080aa08013ed027574837e0803dcf020570801e080075137d06c80720943ce900001080104016d000060811e730005dc801408000e91c5494807c2ad644007e080bedb000348805a08004692fa9cc803c02ee3c003c0be01400842a258c008a08028df0080e8801805c3e8008008011273d5cc880820800ad900c8ac80301c63bc0080080052f043ab4808e516af800d401ea10000a1b28a4006208002414cc598800408008cb02f4f08026,
  0x8002f50800397024e01007808001b72afad080460800e4b00378c800808086a5013444800c086e5c100006480ca080021d0e5818806008003c7032e6880200804f810034a8800c0801c1901537080a60f8e74004a08003f13917308024080175d18647880220802cb301fd1c80380800d1f03c43480280800a3901c4c4803c080148d05daec801808195a30001bc80980a7c2c003a0b43a8056a082db8d00006c800e080031307bd58800c05e8700022080222105c2d48020222c34009ad7b12800420808a23000dd483560836be9000328805a99c6d4002226ff10000e41023400100bec740074032c24000a0802a970013c88014080011b0800175040091002e080028d00ea24800821fb8c003c01c16c00280802e9d00258c8002350ae8005a080050902149480040805e1b025254801e0800043121440808608010f30e78e4819201e19000900800427c864b080ee63d62c00600365ac064408098510002ec802a,
  0xa0e5800ea08038e1006cf4812008029690c853c82581e1694023408017c9001b14803a08086ef003168801a080156707dbdc80b83d857c006047c7240032085efe1000080804cbabfe8003c0253b0005a0801369000bac80060804273008610802c080017b33cd8880360ee5a400060801393025460800a08024f5001e9c80a808001e7080022d09486d00240a748400500800989026d4c807e080566b013688805e03e0c40006080002f184ef08036a61154001428492c009a080549d0210a880240802065007140802a083b54300021c804e0c5d9000e6080336700094480340800bcf001a0481948813cc038808195e9000234807e046ba80036320364005a0727f80002057d64002a10a8d00016081280b000dbc8024080093506b79c801208f1e5900001881ec08000c1026e80805c6b873800120800b571f151c804808006fd008aec8028080164f00ba9c805a08011830020108008,
  0x802c59040374800e0756b0002e08007730cad1c8042484a70004a081c4510004f484321213e803540801bd11a00b0801008000a30b3f10805c0808fef000188801c0800097080010129112100180807ca30016b0801808023590afb00801408000670708e880062f42ec005a06a408001c080067901f3e0800208022030029fc803a08002ef04b6d8803e029204020e69f2d0000c089e080002080af4300055c800a0800df3005b208012080085f01bbf480260802db3002d5080404868d00486119f640272080a4f3000a4080a008000350937808024080061f0030d8800808761bd00005880520926dc700000c807408026590207ec805e086914b000060801a06485c00300805d7900068c806008005ab0b9b348006080016100b180803c0800acf0446d8801e0839a250002448082218ce8003c080009d08001e70509110054d14b580008080024b00867880303883a80018041f380004066f00001e0ba5dc006e,
  0x806f53014274801a08012b507c0d0803405ad98002607144c0064080c997000534803208002bd00673081780b91c00134735f580048477f280004040d40007a0805171001aa480660841ed500040080301a19e0000408943b5000108802435b470000c08025f7027918801208006f700b1e481b208008ef0cc6d080100ecc7005b21b474c006808016eb24ee84801608019db05dd508006080097700369c802a0800517005250800605becc003e08003a9360268801c0800d3f080c70801e08003771ea5848024080085d01d6c4801a1a5ec800280803bff030048802a080311901f4f48008086a5c500017c802ac47590006608006bb005a0480a6080059f053a48801e0e17bc0014365f240034567c6c009808a3b9b00001c800a0826d670000d88014a1e400009c0813c7f000208809426c5e0001e01f1c4000c026d5400de0803e29000570802a0b325c0018,
  0x394070002841af600006058b8400480801475018ccc8036080028d750b5880a40801d690024d08010080175d0a37d080060d904400181021bc0096080079d116f88803808013670247e8804608298df00012c803608008210065a0804e08004eb01e7a48050030ecc006cb0d59c007008005bf00fb348102c3f168004408847210000e08064080011b6459a8837e080064902b74c8164579f74005a01f5a0001008005153ddf40801a35e7ec001c0801b6500fd148020a67fd4013008001990800269011335021608049d3005358801a080cca3007aa48036080f2bd004a68809c08005bf005e90801c08003f100c94880080806e1700c9b8801608007cdb2469480060800e5717a330800e1a191c00060807eeb006da8804804b66800221de08c01040800fd900393480060800aab002620846c08017d50483188042113664003e080900d00093880400198d8000e08004eb03116c80de08002770076708016,
  0x80094f002f9c805a0800647010b28802a080dccf00023c801c08007130050048060ad9a9c00cc081523b00017480bc0802f83031e34804802621c00840806817001e0480e40817e7f000364805208000e308001f30511c9001a0dfebc00a00804f9101269c80e0117584000a0809ac7004d1080063179dc000cd51c740048200000b39f0fc80060a81b000a808008831c8de0823a201ef401b808002412e7fcc806a141be800080800137052dd880c40800923013ef08038c5ffe00058080b65900291080060801dc500bbd4803857e11400100cd1f400480fb67c00263ae698005a7da5b4003c08189f5000f8c80180805afd00809c814e8ae640004808033cb004a1081948ce7a8023408022bd0122e0837e08b288300002c80a808008e10021d4805e080040705b788801a03e1d40046080e663000438801e080229100425480300599c4005c01cbc400280807c3701683c8002,
  0x800503025818804808011e7146aa881040800d8500443080060805cbf001dec8028440a0c037a0800509005e60821608019a30055c4805808d81c003c08001a3056e44800608000e5ba4d40803608011a700bf6480502093bc00280638f400c8080078b887aec80100d0f74004208007b500fab0801a080049d003f34801e1999c0000a0821c2b0012fc80202769bc008208001cd12fe88804e083de4300003c803e0800bfb0067f0801cbf0298000e086fa4001837c3f4008e08003a9202470814078bb30003608659f900007c80820800bdd002c408050080094900da60801008035d506900080ae05e14c009e081fe590000f88012396fd4003a0800071080018502a0f1003c080033d004bd8802408003f1019ad08038080089f0222e0801e0802c090043e480b2081fc27000600804808005570af23082e441bc48010c0800685005fd080380800e17004de0801c0800c950015a8801e080dfc70001bc804807152c0008,
  0x2de4c008c07b82c01663055c8020008002b30084f880168778cc004e165f3000360800f4d001a64802629d2480028021fd8002a0800649004c5c80447c084c00580d9e54002c01ed0400280801073013d4c801a0800355304c6080640800257029a1880540800ddb00a9508056080132d002bac8036080009701ac1880960805efd0008ec804c04ceb400c60800265016818806e0426140106080076d04a2e0800e0803f3700dc1c81089863d400c0080091d09282484060800b2d33be688044152ea000160731f4003073bd8c00fe2e81e800c4080024b149850801a0802905000784801208001190800685018e09002408001bb009b90801002ee300032080016f01fa3c801c08003134ebea480b419d3ac01320800e8f001b1881760868d31000044800c037624004c0800709005dfc800e761750002408001f7170908800403306000060802629006f548066,
  0x8007f703112c801217c668023828e318008c08d94000520283d400540248ac003c08008293be77c802602bbd00010212df0000608007272b116c80b003adcc00221e82200056081598f0002e4802a0206600418080079f011c108012080009d0359648066080049d029f40800e0803a6d003a248094080151100fffc802012af0400100801a05005e7480840c47940002760030003c3bf0c800100800a81012e58800e09cf7400d0022d3401221fd158004e080021d3981f4803008127d30009dc8078ab28fc008819bad4001208006a3002778806041014800ec08709f100004080180317b0006a080214f01df7c83d4028b64002833e304001a080241901c1b0802808020ab0c684080c2080058f0506748036916970001669cf6c0008091f6c00480800ceb00143c802a028fd0003010da10000a,
  0x80b6b30003a88036041e8c005043d22400220800df30038588092080020902134480060800b47002d68804e08093c700e5fc8042cad4e800368648bc002808f610f0000248074247eec012cb4fc2c0004081df4d000114800208002a135f3f08040080c27d006c908006081af7b0006848060113f6400180808c0b00057c804a080061f010700866008005290bd740802208211b1000bdc800608001df378390806c086b43d0000488024166b30003808016eb05afa080d0080246b001140802a08004bd01bbac805a08000f104639880141328b0003a021234000c084987d00021c80320800e570019a080ea03513400ae080c119005210802e056c1c00186e15dc001e0820f800380805c390002d880462cf64c0006057120003e03a4540060084c6c70000348016da89c8003015307800066ae684010e0800d1346371080300804369000510801e18f4440014,
  0x806cb300ad4c804a1f7300004008f28000501121e0002420dce801360811b150010ec800e08125c9002390806c0802f41006fb880ac080146f009a2080780802905002190816405e738015a0800ab50187bc846808002f500cda4801409503c001243c498001c080032bcd6320803c08001b1667f68802408065a1001260806208028db024fd4807019425c001e1edc80008c8ae9d8007e0826ba900024480161128c0005c080351d0264e8807c08059b3000c908032080116f19be848022095c37300001880320800137603c1c802e0800b1534d9e8802a0807577013fec80140800083536b3c803408045bb000dec8026a409980030085628000a080108700e01c804a08168d1002810809c0b9e480046080001f190ee4834209667803c80827545000758803608000430800329061bbd001008008bf00f6cc803c080024167ed1480503670cc00280800755044994800c080247f0007d48014030ca40016,
  0x80072701bbb0801008000430941108054080585500049880540803b1b0017a0801a0806c2b001c24802208004cd05b9f880500896c6b00003880600800821005b48801c047250000c3e9538001401e9d0003a08043ed00087c80140800097080059501c8c500580801ce101a5a4807a097d3e900001081d80802149000ba084c243cbfc00f8080486d0009ec800c3b4934008a082738b00014080304d07a000522cfe5c002608039a10065308046080016f37254c801e0817aeb0000a8803e026fd4000a51d9980062067424002a2000005080001d505a01001803adb0001008008270fb6d0801408003c72f61888022080632f0143f4800e52eff8005a65ebd4005a06c14000400df44001a66e778403b2458c10013a7091a4000a1bed7800180204a80006080232f015774800804c574008a03c2a8004e08039eb00188c804c0800c0700ab6c809e082b1210004288052,
  0x80015d044a208004678288005a031e9c0038413a3400b808030d70041348072a5f060005a4bf36c0018081a4c5000264872e1e51e001d808004930b68b0804208e0ca7000024802a110d78002a0800a9f1199948012179760000e082d2450000ac801008007b548597c800c086d58b00018c801a084120f00003880541d887000c0142cd0001008018d70afb9080083fa400002e42752400060800b1b018b2880200ac8980012080103900a1a4803c024be400ae080078b00362080ee08002c533c45c80380800dc902c3248022080335f00063080206d2850004608014e30031bc87e20801e01004cc0800a08000250800053229b0d00628782780028080025107c8a8800203251c00480c25e4001c08026f500108c800208152050006e8800a08004fd017a5480260d83280070080a6ab0052c880080ce4880096582dcc000a08109c900055880260800985029a7c80ae,
  0x8004090f7dd880128a8fd4001c0290f4000225bf8800ee08002590d247480c6080006d08f790802c080036d3b6b4880660800823004dd4805408365b70000ac810635e87801207abc3801d66ff7f40114080049d00e284801e918dd800040802f570881a080740801609170968805808011f50967c881c40800b3f323440810c77b5480164080580301a260800408016d900112880244f185000c0080069d02445080440800a9328cc4880fc080188f001090802208006c50166ec80566129200022048c3c001a0cb9f800161d0064004e14316000265464f400600800773030c7c80ae080edc5000d88820428df3000a808008510048e0808208005f326ed3480203d239400420642f800120801e4d0094cc80ca045f6000362f2f44002c0801d89000ca4800c269ddc00180800065080077904087d004c087d7d900003c800c08056ff0019ec802a711b100038,
  0x9f138002a0803a87002a0c801ad8a13000486e0ec000886317100020c10f700124130d2801ce06ef0405060816dc5000280804e0bf601700000480223c4f2000026f51f400781f7c7400220801a93059ce8800c0800b230022b0801e080008b04167c804459e4b400346c53f40044080013703e8f4800401d97c00560809e6f00045880166c177c007a0809041000308807808026d500ffb880129ae6ec000c080023b0736e4800c0242ec009a08003fb69e850800c0801c1313792880540257700258080118100a7a080262fa8fc0058080a3e1004f7480900800f5307cd4c84e00800a213e820c809c38a90c000e08034570020f080100821fe9001230800e080098f0045f4801c0989f40008083ac9d0000c480608e5554002e0755d00044081dc21000ea880180c0868006c399b80002802dc30001408007c30080988018,
  0x80003508003130778810018080064901cf50806e03b23c001e3251f8000623cabc004e09b3b0002e7ac4e400060802335006e28800e0800745082a5c806c87a724002887282c006208001990fb7208034080003b08003010a96f9002a0801c33077d3c80062b6d58003e5bd9cc002a8b12d80028413898001464b2b0000408002f5016ba880c20801a35002fa4803008005cf637ff48004082a991000054809e029b60000c080157d0053188028080158300a6088026026204010c0805e0d000c6c80620845361000130805408005ad0174c8826e080051b3547a4846a086f7a50000388004b6127000140802aeb0007188042080201b0014bc80060831e970005c8801c08003ad0cd200807808000b5121350803e09b8fc0048080161b0800ec808e080003d08005cf03ae49007e08001b1152cdc80180800985007884802c08016eb022f3c809a0804723000bd080200818017000130801c19d56800b4093608d000030803c,
  0x80683f01fbe0800a68ee0c001808015c531debc800c0cdf8c00842860740134080042d008b2482020800a219b67f0806e080092f0126bc807884e1c4001c03c9cc004e08000b5aef330803c0817dc1001248804808007cfd64d7882900800e5712d0e8807208098b90001e48006685e28012c05db80003637ac8c000a080138b008d00801e08020ab0020c4803c08616c001a0391b8003406bfd0002a082bebb000144804e080064d155f40803608055b100834c803808001c111be94805208037f105b8c0801e02b794001a0a973000100804ad50277b080b002891000040434e8000e08004491e7dfc80100801f1b016464807202cce80060287b08003c0800c0b088650804e01df64005a080019102c3a080f80800bcb049ed0808a08027a700cd8481a80800b990016148026598d0000ac08000b30189a880300807a57003048805c080e045000e9081c0083a7ab0000f08348,
  0x3fe068006008004eb13d7f8803c0803db50054e080760801aad083514800c080094d9fc30c80a404ffcc00480503fc001e75faa8000c044050000a3b00dc006e02e4c00016023a84020408005ab01b51c815e08090c50052d080340805f570005588134080026b01dd8080d2080f5cf00015480b408d58e9000064803c5b1864020a08008ef004028803a08002090258b4806c080f463000354801e0804a6b000ea0805409ddab100001880246e1e10000e4d84fc001e0800d8d28b038802a08a11e50000c480a8080462704505c81480818b15000924804424fc04000a02c4180038cbcf98004608b05c003008b86850000248024ac13c4003c04352401c211c508001a080041b07250c82e208052db00031080cabcc754000608051d30004b0803208002cf44ee7c8096080013307f580801e02397400180803bc300e6e4802210dbb0001813fe600020,
  0x829c7b000118801c138c90001a476a6400224f07e800d801cf08003ca0a490002c0951b800880810efb000138802c318b9000ac76b498006809f8a19000008814a08001611c8484800a08040430031e0801a0817a59000e2481e4080005902c10c80d2039780001a0854e9900026c809608001c10550a08118080044305ded0801208ac10b0000cc8192080006d6b6598813812aba800240805bf3000b1080b4080015b0138d8807e098f64002614fa40004e0802ab900652c801202068000221a169c00060805897015c30800e3e9f74002e105768004208000e5080011908da75002412582c001e08001157debf080a8080010d01aca08014083cc3700044880ae0800971afd194811e352c20005008008c301ee008186a1cb6c00be080080f9b0fb8808608013c300220c81960800a8b044f4082ee0800107080029303c175000608016f72848c8803c0802c7700c360809c6dc0680008,
  0x810dc50003a8801413be500066080026904d47c80a808038a700970c80183ef69c007602cbc800084b4b68000a11b08c007801fd94007408125c034e10f72002fa3354040024ac66f4007e0813267000368800a08004430064d4801801c62c002c2278fc0052080136d000fa880243b8260002c119de8003a0800bcf001e84806c06c264000e880ee0005808087f7007770801208c338500003c800869d15c001e08003731a17c080660800a139d0bd480ee08007bb0060d8809608004ffa19c4c802a080010f0a5168808a08033b90077ac80540800f9531b8c4809e080006ba038e08046082344d00012c800c8c52cc0668080735701bc1c803a0361c8001407dd700040080015b08005ab00ba3100240c2808000808144910001488046080357100402c80c803dea400ae087f9b1000040800c08003c7023b2880882873280026026b1c00a2,
  0x80033700a17c803c0824c4006608001eb080026b04a7c10012d51fec00f8ac5644003c0800d8d02ab6c805a081857b000200805a6e5bbc0066083c27700028080820800185ca326c8134080b8850007b4808e072948000208047890009f48006080143b006088804608934c000c0800151019104800c237aa4004808039fb000aa4821002133c008405b104020408004cd0052bc831808006c58b515c803008bba9f00003c8002029818006617dd7c0042080003575fd78804e739c1c00460800bcb026e2080840c9d380030080094d017c88800208004e10ec48c803aa8a380004a08020c50007f480121e179800540806e75001820804e080184d00ea14802a080af75007f9080185aac000018094c6bf000010802408011590806988010080024b0af24880142a1cc00012080531d00593c80480cba049000004801803a904000c08031190382ac8012080bd710020e080281d7ed0003c,
  0x8008f900616c84aa224a3800b4080246b000ef0801e0800059080008b0544b5007c1965b4000208010a5001928800408009ef02e7108018080003d080006713da01002c0800f5b01f8f8803a75de9c0054080a553008e5c802602bdc000702348a0001203e214002403d3bc000e063ba80010080023b0c03d88042080049d00537c8014662b6c00464f188000540c75a801222fb97c00b4330b1400e80800c91002544800c08709c001a0800071080009d02545100fa0800b9b010b9c806059e6a4027c0317f400c00800dbd0025a480124de2c00012080483d00ecc4805c29485c00188a26ec0004080028308003a1024f9d00ae080008b080017b362611007808009078ade6080260804c1b02858c836a60bdc0002c08086d70026a88054082885f0004c0802a0801ac00b8d5aa040042080046900c0d880440800ce5003410800c0800e2702fed8803c353a200012081df450000f4801c,
  0x809ff5000184800c0802a010906ec80b807b27c00b6c53a500028080009505eb00801e0648fc000228cdc0002a0800223007fdc80042d1adc002c1f2de4006c31e764001c080008b02e1dc8018080325900e0348006088576f0000c0806008001c900ea008038080380b006770808208012bf0105cc805c080317f01811c81b40800da303ac2c8734020fd40058080006530cb04806c0800773008604803208007c91903588016098e2c000c0801ebb0096fc802a075d80002c0801df5004b088006080010d02c80c80220802479006c78801a0801ab90315f4800408064f9003f54801e0800653244020802c986708002a390ab400460307980042086d6c000e08007611481c880363335540052080298301a83880bc08005d15dfe00805e06e094009803b75c002e0800e8f0065b8807a080725501a74c803a080125f000c30804408007cf00c0c880e20c4d6400ba080085f0084308032,
  0x80ddab0014f8801608001c17bb84480f20897453000058802861f218002008016f92a6f0880b207674c001e080e72f001e1880080d662800b808012d13bae28801a08096d3000334800ca1a39400480814129002a04807c0808a3500213c845801c87c00fc0801a8900487c800c08024170013cc800a090ff0003808001eb0eb000812c0822f800340f6240006208002ab08078c8004ae47ac00780830229000a5c801e0800a31122fb880860800aab002174807863f1c4001808097d3006bb4803c1a0a14004207c1e000100e2800001408004cd0198f880640d275000420800e9b08b86c80480ae86400060cb670002a0adbec006801c54c00b80ed44400fc0bca0c005a0801c811209308698080ec4d00128080460801f0f019854801a119e4000040800133028698803e08004b1443a04801e0800b03004600801c01bd98002a0a49340098,
  0x2b7d000ba4dd24c00321e4e6801aebbd91c0026bb8b30021c1a1b0800a00801f91061c08803e0801e13038e6c80c4080017f014ba480c20800f6b6060108088081b57d0001e0806e3675f4000a08000fb0cf2108012246ffc00244ff554001a09ec500018081642f0007a0802205dedc002c080443b00541c844208021c7081cc0800607a91c0014081d27b000784801e22ed70005a080e16100176c802808003135a9edc837a0800f43072508802e0806fe300101480f0332ae4001205a378003e49e8ec0006082b469000370800a08010af0970a4804a09c9ab3000008800a1717d4003c080021d3ab6fc80060801edd001b30806808026dd0221e080ba08023c9017ee48226080009d080032901f4a102b20228e400022e62e800585eb1680020082626d0003f880c422f8c000a4c8ba78000c15bea00010080013d0acbc0804a16be0c00ea,
  0x236a8001608b69f500009c80f0080808d002b748038080027701221480a8086fbc50000ec80d808284b9000a1c8006089e5b50000a082342962b8005808064750003188056043f9c0022a678c8001a6eb7e40046a2d9f8000608002d70b789480601455b4000c124b6c001e1b862800120800293041b2c80480802303007be480ec48ca3c00c029741c00ca0803a5100c1c8802a020214003608190bb001038803e0a6edc0102080002f0f969880728766d4031672afc801d6048994008a34f1980040cfb6b800c803b368000a4c5c54005408005f3024a4480500951d4d000034805208007270b3bc8800813ee38001608c3d8d00003c806849bd64007c0805c8700048c8006080d28b004ed8802408003a90943e080660814cc900024c8020127c4c004e0800c5f035b58804c01c86001408859e000de080183b01700c803a,
  0x806b7500217880480800dcd1f213880d408011ab1b0100800a0800ad9007dac800c2782bc00360800e59006a088054539040008408000ad08001cf1ea8d9001e080cce50002dc8006080014b0aa550803c0800c5b002aa8800c081f00d000120803c4c648800a208004a9440d6c804a083470005408029ab003de8813e08005930030d48136080095f087000806809c1c87000010800608129610001548004080224f002124807e08005f301cb60802008009eb031c6080103bf34000b60802ba300493482dc1092f4029a3504b8005e0802629002e44800c89e2e40144535314000e07e4d0004608005a701ee7c801408005290d617480a60815c8f002e50801e0955440014081858700181480220d71d8001408004b10076a0801208000ad2d3c1480dc08005770030fc80a231080000c00821d97000a80808c080121d048fe8802214619c012c3d068c001a16a9a8003a0476ac003005aec4030e,
  0x80090775fdec809608004b10f94508032056dd40118080025101d784826c020764004c080040f17136c804e083f4cd0001b0800c05fd480098b9bbb8001208001d30408448036037ef8001e0800e5d0255ac80640e0ab4001404817c00040815a4b0001ec804a080c12b0010108024d7cb58001e1355440024223294004c080aae9000744803603d32000680801ad502179082d0344a10012c062068002808008830fd4b8800c080002f08d810802c034268007c080ebab0002a0805a409a04000c080016f050ba4804819866c0014019e04022208001150366b8834e69115c003a09a728001204518c001203bb8000021ceddc000408001eb6b1d74802408006c5200cc48036138540009c08002e3098c888018acf21800080800337016f1880060569a4001014c0dc00242d693c001208003f500b0d0803c,
  0x8024d70dbff48004080039700cdec8042678990000c0235c8005a8d86dc0014080207d003c6480ea58d278002e080006d0337d4800c2bec840006170a7800060451d4001209883800089551c8000a080035f00576c805c08001cd1a7cec8034052af4001808017b30032c480241efd14005a29a3180290119f68023e09e1c6300000c80180800ce5079d64804808c879700003c80660803ae500a2608012080322908979c800269e7c800100b8878000e0824acf000284808a360128008e44a36c003c22349400aa1d414001920bc22c100000480ea0804e3d00389880043e0f4000aa0345ac00460251a000241b3288003215d234007e0801ab10ffb08809401d730020408303670004c880aa080067f3ebf24802a25ec20008e093154500000c80da08002411f8f1080340804ccd004938803c08180a90001b0802a,
  0x8105bb00044480120801ebb001c98800e067ec400420300e800dc08000a708005d1044341005408020fb07702880e408000ef01125080fc166848015008050ef001d88800c36f5a006602d192000501b71c00012095464003c034fb4005a0829dd1000710803408053450124c88030080108504f1b88030083e4ad0000788008319f58002212419400020323900006081f2a900026c800cb15534001226cbb80054080006d239e008004059b08003c0800a85087d8080ae0801efd00df14800808004bd004c0480340802b31005124803c01cefc000c03f89400300e2b540038080390106cf148064085f4df000084803208123370000e08004071aa800260debfc009608003e50ad2a08228114df000485935c0006008001cf00e600809009a378f00002083780800295066110802e08013d90e7804801a0807f3100142080a003f360019a08023a707232c8018,
  0x800443009e3881600f9d380006080007f08002e310638d004a080079d334018801c1bda70000208138c70014ec802408003010800329017e95001608006110364388048080363b022818801a0800b110031c4803024dec40040080059508006230040a50044080233500b644804e08003470874f08052417fe401761b06a000a02ccfa00078051c90002c08061390002488048bb1048006cad05d0001e08f6b4007e0815f97000298804208003ad015554808a4ef5e0005a08620b30000bc801691de80003006e520000e6966ac00460819cb10005b88024080443b00bd3085001d80f0025e04c4fc0012080c203003830800a080139f01bccc807e0800259077640803e08449dd0001f48046080009501f9c8808c05c8a0005a0800b57158a7480347e7b0c001a0a57efd000010801e05b9f4007c03d404000c208af4001e242a180024a8de0000300837d690001208072,
  0x8034a504c1f0804013ac700012080151f08ed64805011fc74009408039e500bd6c800c08337f10006cc80a8073eb4000208005f31204a8801808009eb01f988801008000ad04819880206988e8006a080002908001917dac5500aa08010fd093d60805e081c93100048c801a080016100c1f0803c2fc4c800520dfe6c000808049e50007ac850e080410b021b5880060db1d4007a04dff8006408008e10032a0800e080062b08006a3005045026222b48000e6444ff400280800607004494801e7e3cd800860859569000044800402967c00b64064c800040800eb7014b2080020801b7f02ed2480286ddcc40032102098000c347db000460809fb30042848026059c68001c082740000e0808c8900322c80120800151080029301388100460803ebd00209480025165f000de1494740136a10d4801e848132800100978a8005c08008ef09cd60817208001b711439c825a,
  0x800a97029c40805c7c5808003a2259cc005c081095d00044c800a080064105a43880360803be30110ac80125ee978000c088fae5000060802c2d2c4800ca0916ddd00003c8008081052f00064c8084419a4c005e064860004e08057d101c524805018ac0c01684d1ac400a80803a5b009844809408043a500039c83600800943042b04806282949800ae080009708006d3019955002e0800edb002b208288089e31b00003080200804a23017a708036080269b048a04801e161c9800460813409000d74803c088990b000144800833e314007e100618000608f80f5000034804091997400729409c80084080021d0dbde08042080493702c754803208453b30000c88018085c8450000888040080467b000c78801a056a74007e100001391a16880460d553400680cb5b4007e080810d010b808078080132d002350803a08003f502486480680800083080017f02159d0186180000d96434081060804de100116482a2,
  0x80665b017f5c805a8b06f00022080121d00a8e48056380000286d076c004039018001a0801cf3008c1480340832e810000cc80020271d80036ac9b74004601f620006608000c70fb0f48032080015d02071080040800e4b054c78805a0802abb0036b48060080fdc90031748018081406f002124802cb7779c0070058c14006c52b56400e62a2c9800c4279ba001da1080e401a608378bf0000a08018080ab9d00d27080100800e570e079080200916a2900001080ac080049308005ab005569007808060df01b8b88092997654009a0800fa716575080065f1dec002608d2c80024084b6bb0001108060080e2ff00037080460272f400f80800b8d007e1c819208008710b4f50801c08002a106bb38802a0802db502934c825a08006550087d0822895eba001840a5b58000601ef54006007d30400080853c7b00002c80300803c1f001b1c804814467c006408000b32091248042,
  0x80c15b000a3c80ca080c313002af080060800c9544fb8c809608022e1027a688320080011b0108e88010080012508006bb0136f900367d18040038081152d00052480280801ec7111edc80541929fc000e0802755066818810e085afd1000034806689b2e000940e5668000c088888b000120801e08001fd38e13480120800cf1003b40803e08132af001f4c809408200f50006b4808a080919d0047b8803c080091d0cd9b080ae08006df07707c80aa08243cd0000e0801008000957aae408018127bf0006208011050fb7dc804e79de70009a08bfad3000024800e1f50a0007c26e278006e080119b1dcb0480f6657260041e13bccc0030057d1402d22b0060006004aaa00024080b91500a688802e413a0c00180a221c00360801d53090ea08050080b14100a9c0805a04daf40004080ae1300090c80a208029ab0009c08032080295d03a364800403092400420800a7f0748508036047c640020,
  0x8085f90078f8803a396f0c026a0802a8302fcd0801e0800a930170dc802a0813969003a20804a08040bd002564800a01d8c8007e393dd4001408139510003ac801208013ff004f70802e080224b0038dc80ce082303b000938806608009c7002f54800c2f0024001e08020c3001c588030083f155000448801e1475a4009c08006f10469ac801030a8fc003208018d1005ec0804e076ff404f80800685023734806406885c0014083ce4001c08c1b4001e0804dd7008c70801a69746c000c03730c006408000890dc974801e08001f703b1008018236d9001c8080183b1055408134080f0c5000878802a0824337000064802a08199630000b0800a0762fc00c608000252dfa50810e08031390063248050080094d033004800a08001fd014640804e01b23400506173d4005e08000f105a5e8802002aba8007292ae2c00480e261c00904ac49401262c8c2800a2,
  0x1e2b740038080006d0800167020aa5002406beac001009dddc00320800287080029500bcc105640800925004718805a0802501002d1480160c3858004201ee1c000e08002f901a75880060806d310007ac802808001e79ffce4801e1f6c20002c0832cb10006e8800a08a3c93000054804259811000200800a97089ad08064080016f0273a88008080245f001b88802a05c6fc00760832e310008b8800e0b254c008816da84005a0806c770058688014bf8c10002409e2dd9000008808808004634c8ee8802009ec08000c2dfe2000b40800a6f0422f8801c08005ab008dc08030080141b004ce0803051fa80001a080028d080058f009a85027c0800de700f7e4800a0fa8c0001208007db043254807e2b4e200086080107b1ddbcc81420cc6f0031868e6e0002408033470043388020080009d079a1880480a64f800ca36b8ec0054082e4ad0000848014027374000c0996ec002a,
  0x80360500062c82ca08002cf080030101b95100783fc020007e08009ef00c88c803c5d17a40186080038b83bee0803408008c3002358806210c4e40022081750004e32744400066bb038003c672ab0001459dad8001008028bb0008888030843468000c080028d008670804e08034c904cd94801e025c68002a080416502dcb480120fe7000030080019908f160805a0800a3907c5248048265194004808000c5029cf48006080201101a7c080980803a79000e30801c0800c910161e883ec08001bb08003e5026181001c86d2e800b008000971536e8801e08014e30cf8ec8054080081500416c800a084e077000270805a0807beb000324800608001af08001cf0c621100326748c4002a0806371001a18801c0802a8b023ac0806808001eb1509d08010641c10005408010f1001818802a08042c5003dbc8038090e5c02f88d0edc0048271df40042080008931bde0801408006d9007168802808012bf1dc6e88036,
  0x8008e125bd1881c00800043173a488110083464b0002a8846c08003a10463b0805008018070bb8d0806408b163d0000188096080036d08eca48066035970002cb205c8007008008ef36e1d8800208fa51700002c8006065e88001607164c000811f44400340800125015c0c802a46a9d0002053af100028532da0007402ea68006402b2f0000e11654c009a08000b308be6080aa15cbcc03ae0801c1300aeb083e80800359005fa0801e07713c012e0434980094055320004a41705c00420837a210005c88022093b95f00000c80561d33c80070080016f24cf188020a992080028081af17000fd880121969ec00081885940034019a1c001210c728001808089ef002718800804e358001c08000e30791d080307c57b0002004dcb0004808e9c0006a091d7c0056bf674000361b700c0318,
  0x3650b800140804021004a8080421ef2bc00a80845a6300004c82160800a6720e88080e2080026b034d34802c080037700fe0c80e813bb940152082661700077081e6045854007e1adae80082049af4003006e55c003e0a2f5af00000880820801cb7001d64800e080ea710017c88028080fd0f0001f8801a028dec001e01a048000a08018550609fc80120800e17044d30800c021d08000608016550547a480de080496d019b30806c080483d0174a8802c081f0670000e081cc080016fa48f9880620d847c01b0063d7c00d80803f65001edc81cc081c6130004ec81c20801a89005e388026080004f0d241c800409be66300000c8020080032b189a4c8094032784003ca70124001e0800fad34ed088030080385701a47880680254c80010080094d15592880081a4508003c08004811b829080280800af3023100803225258c000a086497300004880240814503000fc0814008000c502f140809c,
  0x801e8f0049fc80a20c26180060080d4c500704880044f38c000f20801445001c7c807c081516300057c80a41ff30c0016068af0001a074aa4002208000ad01d658806208be44001019ae5c000c0a0f140096081767d001ef08018080017b0102608044c597f800ba0f10fc0054080341b0005e480c65a77b002340503f801e408245c3000cc080c22a82ac004840091c002808131e30008c4804408002f90c788c805203a830001204bd8c001208007c30046c880320825def00008c801c080045d0f9b94800e08000df0184f0803008008691071b0804608009d900bc34803208002ab0343a081f8080007105c65081b4100002b1c8a68805408087cb005d60802405d9a80014080067974545080121ea6fc002408001250e5c3480284514ac00060803ca7004c68801e08000d3022ca4809e0bc470005e02fe140024080170f05892c802a0801f1b0f3d688018,
  0x381f48001e08001010e8e6c804208005f30061f880024356ec003c0800e6b02721480420800853003d78801e08090c100145c802e08000c1306e10806e0800eef0db2bc809408001af2d09e48048080beb100024c80560848685000050805208016db00453c8098092a74005408000b30af22c800c08023b102d2e480400ad78400801496bc034e08000ef051380814a084e9bf0003dc81922d0488000a0440ac004a0800f310185e080100800af1050a00802a0752dc0048080051b0b2c5c8054071b14005469221400a2103c08004a08434c016e0a184df0000088040080008b083c888020080003d04ac68808450ca50000a0b06f40006080109300c450800e08017e100238482b043281c001205a750000608007bb006114806c08319a5000324807805eaf4017a06583800140804f4903502080b408002dd080041900e4e90022092d54d000024813a0803eff000680802a0800ceb00ac9480f0,
  0xb0c6f400e008035dd00473c8012081a5c30000c8827a02fd9c00140801733051ed4804c080006d0627b4800208013eb001fc0806a080206504127480a408011a13587e4847e080033d004f08803c392a3000260800dd31c8c348072840e80001e08022b70061dc803c08002a545868c8004080006708b8fc803c0299c4000c08014bd000d5c803e08000df32a268801c0610800026080402500e78c803405a3840002080134f02d8188058c913c80020324ce8008a0800e2f019a3c809a0800641006150804208007cf2d7ecc80de0801697029cd08174085bb470001c880ba1056e405ee09dd23900001880d40804cf301e910806c0802543000ea88006080043f021f8c803c05c624000a08078250003008012300ef400020255c8001203a12c002408231b500043c804208019cf0a20888012080254f002834803c0d4e0c001008000ef0800943010b25002c8d85ac002a0803e87004e8080885001900054,
  0x803cf701b1b8805408003c7003d30807e0481f40126083db80318023e18002808000c10617b8808a07386c00740805671002da48034aa7c24000e281738001e0801669003bcc8046080002f107be08060080010fc1e120804e08012b5000c9c801e2aacc801b2025d8402dc02584400040290c4002401bf3c000608184450000f08012158064004278de78001a080b9dd0002448064a2f8dc00327ccfb800d008006a1c9d518801e0d5a140018215d9c004808066d1004bfc800808599210001948006be05700040673f500012215fac0030a77e7c01080b3ea40096080006708000df032791010290872400c23f1ca8002e08012cd00b87481ca2c556800f05de6d80016cdf88400026f201800300800065588298809608265330002bc80360c8510006a03a9bc000c830e2c0024,
  0x80b7290044708014086e01b000028809a080134907d31c81ac0802a55038e4c801672e4f0001a084ccff00035c803a0800ce5004188804a01b07400c6080195b001388807823bb5800120b02e40034173f7c00de0800737036f30817a0d2ce400863dc4f0000605ce7c00ca08002571baef080b0087130004848fbc00012080014b00e4c4803c020e34003c1b258401bc0478640076112e48006c080082700fcf082580800f0d54594080020307dc002803cce40044080cc5900011c8072084bd73000380804c080ceb7003438801a08016a9000d94804c5c001c00e6311230000c116c1800060d79e401a808014e30ab27c83a40800295028894800a08008cb001f8080066e9d6c000c12f8c4008c4a6864000607afc80054114610004608009c753b6a48002550c000010082697d000d20803008199030022808014,
  0x243480006080091d02c2a480c808ba637000064805e08005090126f084b80dd7e0013e0773bc0034182e740074080ca8d0001e4801001cac4004208058150013b0801e080031d00639c802c0801fff0190f4801808410f90001dc80360800d4f13700080943f4ff8022808ecc800080456c8001c08010f10143408014084d86300005880409789a8004e27fbdc00e008001e7024a94803001d44c004e08003b30580c080b8080035b1dc430827209d83f7000014809008032cb02e91c801e0ae5500040035c10002c17ca3800285a1b7800024264fc001c086574700005480ec0804c150211cc802e080006509766880da0bffe40082080015b08001610a1c4100f268005c00d00921fc003c0810cd50008c480060807969003be8805a285a2c000e0800a9900a4a8801e080642b00046c806c0802353001e6480664793d8022608025f9024e04806c08004070800445003f85005a,
  0x399bdc00240f55740044080019900e0b4803a3142c8003c080259f00195081ac035ed8002a08008bf0dcc94804808002cf005c14803416ca1c00240800eef20dce4800e080565d00d9b88040020958001a09682c00c60802975009d7880ca0801d7d00b4fc8078afdf1c00d208006a13b0a00809c080a75700d7288008081f80d0002d88006054c340036082be19000440804202864c00ba05dd18045005aea800b2088602100002481fa08003ad007e70800608005c904c084802408034c903e1ac808208a384300007880180800b1b2285b8800e4264c4003c0f97b40028080279b00b604801e08005ad1ab068801e6e04b400240803079000a2c800e457898002eb33a24002408000bf07e57c806e080003b080046913fe99001e13e91c003c509f74008e9e9628001e049bcc00bc08017f314d82c80ca08006112c00d0800808378cd0000a0803a0208bc0042,
  0x97214005a0803071000d28803a076adc003806ee64002a0800dbd4f5b50809608093b30003ac80040802b6f009a8c801a0800277080044900b9c901600827dbb0001f883a802110800060804c0d009324801a2d8318005e080161525e54c804e068f400066108e040008080060701c4fc80521b2ac0002c0800df30a9eb88010080183b09868880320800bcf0402448018080a913000d4c81bc08001f7080023906bedd00dc23bbfc007a0801d63000a9080040800115311bf8801a080042510c66480360ebc88000c082904d00055080580800665006ba0804808230810000f080080802e25007a008016080bd19000924800c080e76b00081c8026083626f000050803c08004bd09e548804e08092bf001dcc86580a97dc000208002814e9598806a08023f301b7ec803004cb24002a0800313613320805a149934002c02673400460802f2903790880060cd104000e635360002e082330b000744803c08002dd02ad8c8030,
  0x806fd3016d94805a02d300006e08010210147a4808208022f70bf0a08012080074f0035948092281ea8002408065210009508018089520d00002080160802d1d0164048054150ccc001e089c9e9000090807e087d3990000b4800c080048b08007270030e5001208001670331f8808c08000975e600080b208000e50add8482f0053b9c005e08006830588008044a71b18001608002a108003b9006085003008056d5013b6c803e08002d7261550809406ade800480800c61003c48803204b79c009a080007f04f3e0814068336000ba16a8ac004e0d40b0015608016130555ec805e08007cf005d78806608043070066e4801808f4b4001480969c0076a678080182080446f000d248160080009d8f9724809004f8540032080d1870002b080420801fe70010f4802808001e708004250087b500e6080e0f900055081a2092314b000024817408cf94700003c800e5943c8000a12c354000e0800f4f004708802e080121f001ee48050,
  0x226b28009a06dd7c004a091dbdd00004081d8080007f02211080b044cd7000ae0802afb00e30c8010036a740066089a4330000488032080d099000224808e0802af1026d7880300800a7f7dbc0880960800d813139bc8056080792b007010800608e804b00004c807e080f5830001b88030082db2d000338808e3b660401161c02800304021e58006c080050b007b60803c08000ad03f3a8817408000fb49764081100800cb3166ba0804608024cb0d284c800c02bbb4004208005116022c8805c0203c0000a052be4003c080854f00347480080818c7f002044800c4853cc00a80807e73006d4c80360800407ba48b08006080127902f38c803c0801aad00c40480a2080b4650057b8801ca8e85000aa080246b04e32c8058080f265002f6480668499000050080243d00c760815cb662e8017408002393352c081020a480c004c080217d0013a4803036a29c0122080011901a48082e0b75f400006,
  0xc3873c005a02d348002c0573b00012083108b00078480480909ec00d001fcbc01ca92e6b80034037e0000420800fad04773c8014031d5400180801a4d00f82c804604ac5800021196b40024021e4400400800dfd15c30c801e08097eb000cf0803c08003c7115fc8807408020290915508096ce8aec014a08002411141d081681728200264080016729c828805808003ad1d49a8801208008f9016074803206cfa000d20803b030320cc81c208034ff0675f880840801cc9030f708034074e98005c08000f105d970802208044bd0071c4804a02e80800460496140030116dcc000208008830605f8805808003cb16c8a8800c081434b0036c0801e08d6a0900002480240820bc9000144804a08000d3345688807e062a7400523f26b8018e080048b0031e4810015cd8c00e40800683103e5481ce0f358800f8190e08000a01a6ac003e,
  0xa73780070080c97d000138800c080c691001290801e64bc6c00063400f800080973a8002a62aa0c001620710800622031a40028080042d00bd9c80660823b250004988242080cb17000424817208136210008708030021510006e1aec0c00600c6b93500000480600940340054087515d0000348004080245f000984803807135c007e0803a310026488028649c6800360805747007164845c04ce3c0008bcbf9400a6080300107d3b880140803afd004ee0801e08005cb0619ac80040801f750026dc80144c1a2c00c40800dcd4d05a4805408000f100fe1c81be080139303111882a408004bd04c680801ebada4c000e1bf8980024080002f19f5a0801c080079d013668800e1f2244008a1a8ad800307f6b08000c0801e3d002800801e1a903c001608169df000318807808017e100e6b88030025a580198080103d2ba0b880ae0805a40030,
  0x2bb078002a0256d4002a08004cd2069a08042520cd4002034204c003c0806f7d003fac80ae1de55800784e1e08001e0302e4003c0800089080016704780d001e08013c3008d28806408000976b0520801e01d64c009c082ee2500012c809608005e71aa90081ca8d777400060804f91007660805e0801ab1011ed483fc31fa6402480836481000124800c6841b4005408844a30000d480423e20a80042664aa4006cac00ac00420280880078121e88001c01ce90003248ee1c00164ddfc00038712870000c5ec8080034080eadf0032108006080d5b9000564803cbc0bec002a1223b80048082171f0000d8813408003050c8180813e16e82401c6080033d004608836e0824dc3001034801e3c182000d80800a6f0696d080be9a6044000c1fcfd400261cb4d0002e1e9ef400246870cc0032,
  0x800577b7fc3c800205b870002a08004d50800515009bed002e080183701bc60805a08023e3036894800c0feeec0050080094d001a84801e021838000c36e86000104ee94000020800ceb5bd98c803a019de80032080e52100026c80221925a0003808002ef24fc70800c08000ad017648804608000c710de74801a0803e05010c28807008037a3058188800e08088ed00ce74806a080364f04d5f880780800265016c38800c0806371000300808c04cad8002e2709cc019e362eb0004e0800679295a04870a0810f790023e0803c02cf68000c0a9fd0001801baa00070102c000014061058004608001eb080048b010be5000208000c108004190508b9004c08002950055b0800e26d73c001008004270a7c64800e0ec7b8001008e416d00001880020800175018d1c803608002930a6528801c0806a670164d0801a0f80e400540802309034b64809c07090c007208008f50035188084408dd00004,
  0x2d028006625d494001e085af3b0001608042332f3c000405dd740002505fd0000a2ec5e4003208008e903ff588054164750002e2f2bfc005a0817ae5000420800814a1f000dcb21e68002642b86400a008002ab13cc5c8626080275503b140805ad111b4003c1e48d4002e0800c8309d5a8801e01b51c003e64e400003c5474f8006495e8c0002a477bf40038080062304dc74800a5baec800c82d12e8003a0ca2cc00181dd5f40050110ad40006c7b56800400bf268000202f374000a087037f000030802405e6c80014080002508a200801808411bb0000b0802408005d101a2e8801e080018d08003c700ee0d00520260580026080028d1dab3c804608004d5004bf080a802bc8001220803ebf004da4829e080017501350083802fb400011e080179b078dd4805436303c0024,
  0x8e378001c08018f500fbd08104146228008e029e140014110d6401601460dc008a080c011001d108012045bc4001a2dbbb8008a09934c007003b46c00da05de5001d808000bf08550081c801fb30012208009552058148034080109d1a0a3c800c0801c19043bcc801a080273503c938803008057c5000718807001ee8800a8080033d2e5ca8806e4c636c02acdb3914000c06ecd4006408001a501616480267e89c8001008003df006588801e080006d08fb2c801401abf40004080305b0183fc8080371eb400ac080285d000e94827667a8f800020209bc0046080f4af004818807e0807aa501827c80c6040da00014080051502c438802a081ab6f0003ac80f403af8c001408039a100073c80460b143800742c9f2000fa0800065080040707290d000e0808ab3009ef0819008310550000908150032370000e0828e1300007c8006,
  0x1a2b000c003c15000260814327000fec81b046d47c0130080187d00969c8038080017f080055d021d4d03d2b3113000060817c1500241c8052080098f039c608020080289f042be0802801e810002a26649c002c083a14d0000ec8088081f79b000714804e08004450037f880122c95d4006208001b702df70804808162ef00028080642c58a8000cc775200020080fe75001f608040080019906bca0809008000e301854081045423f803f43b81d000a446e6b800486a9c580034ae117000240810e8f002478801e080094fc6804c8036080010f080013d02a9610014080456100864880340801c2704f8908078080033b249360800e4ac024004808004d5467c9c803403360c00b00708d4023e7580700014d8f688009c0bfa7000d20811db50007c48022080037100e8c8800c08003ad0070b0802602435c002e0956e8001e080010f05318480869651a0006c,
  0x19ff78001c08000c7a8be50800c3b5998000e11cc44002808185e100090c801208018550ca9388030080260b037de880180804859001578809c08003710412808018824fd0001e08053ff023034801e0f39d8002408003d1006db080e60801529006af4805a03679000120800d21062054802aa0da98002a079bdc00120810337000fa08064080017b2cbde881ca0801ca3004fdc808e08001cd21b808818e02251c0022183768000808008dd138f58801e7d03fc001e080771d002bc0822008001a502358082940803c89000dc880725808e4006e95d1a8001e0800ffd00214480362ba630005a0800a9f0047e480420807a5700128880160876ae70000b480121100e8000e0800e3b23078c802e080027752197080560801b9101a32c80420800683cbf840800c0800095080011964215900ac164f10001a45379c0096080102536c59081360dd2d4001408004e100611c800a43c308000c,
  0x827dab00076c8040080030101623c8014031c1c001cbf367c00380887e5f0000f4801e080108700398880180806f170003f88016050b5c0042080a85f0037c88002080013d00ea5c8078080455300c61c80660813627000d5880900800727007408801006b8f8009e04f47400120894e0b0001188034080ac7f00231086240809f770001f882e40802225005720803026a7c0001602163c000808001bb06d96c800a08006bb00711080320d562c000a50f148008a064c44001e0800f6b0108d880320b03240046080808d000348801e019b5400080fdfb400220a3788002008034a5006c68802408000ef974320801e98437400582b1454000c84df8c00443576ac010008127d300036c801aa9d9e000280656d00002080005905311c809c07a3fc002e0549780080080004308001cd06d349055c080221b001bc0818e387b8c011a08130d90007108024,
  0x5287bc007808008e900828c8008080433900446c805408068450046048034080da8d004494804a33062001f00801f01010080813408007b50191388012080148d06efb48004037044006208003a10048c88006051524013803f9bc010808025cd0065fc802e08003ad096b40805419e078006e08008db0804dc81e636bb9000b208001f3020e4480b40800883008514802a0800119012b108026080b2c300a8c480520230a0002a080446f00b1b480c6080014b16f800804a5fb1cc004c5f0334001408ab83b000064801e66a3f00034310ff8000608c226700006c805a087ab6700004880ec08004b1018c5080722dfa0c00220801b2f00664880ecdae43001360aa8bc029a080103d0029708308080009d02f44080be0800e5d1f7994800c080118d11d2dc802008003fd006f74803c0813b61000c2c80280802d49000684809c0801c811892dc806c2921dc000208001a30149b080540801a050b2fd88042,
  0x815115001ab88036425de4007e1f0c20004e080041900e37c809208091bd000220802408006070229e880040803103003db0811632e9b401480802303059664804e5703a80158080102100891880e808032a707615881760804f490008cc80160842efb0001e0800e3afab40006036178003a0804801000c3c80380c428af00000480469b7fd804102ccfd800040e8f2000240800529181818805602ea2c0052080007f08000c701f4b900122b5b4c000c22c29c004e7a9a90002008016bd2af730802e2570ac000c03c384001e10d4c00062081223500064c8006080152b04efd080ae0800de502812483720806e93001db080367b296c0216081d923000418805208000a706c6248020080316100271c800a317ee00134083ad39000118801c3a9c800054c44328008c0587c00010080018505f220805404edc80078bf410800420802f4500180c80c0,
  0x800bcf051a58800a0802e930a560c803830b1140016080886700058881385eb76800543790200042093fc3300000c841a08cb749000018846a0661e4001208024b5004cf0800c0801aa71433d8801c0800aab0052e08050785a80003c08004b11ef3b8800a912924000208006c500afd0803c0801d990071a880400800d8b060198803c08001612fce808018d886d0001eb2e324005034d3540046414138003c226950001a08007eb34b7e48022638b080008080368f0681c8803a08007c3003b7c804808d054000e08074fb015fc8802408001f747a680808408b42b100005880b42d9670010e081794b000bfc84f80e4f64021a8267100092021184002408004eb1aff44801c0801e8f0253a4801e35ed70006206ed5c00940805aa3002ab4800c080033d005c9480260491e00046083aa9f00005480140ad65c002e08742210001b0801e08021fb036dd48006,
  0x800b570dd4008302034094000c0bc68c001e04a9d80042be3ae4018a096ab002f0080188f0035f0802808046090026a080320800259080032b006705001c02a0cc0062a3e080003001cfa0002e08d5139000054807208062ad006960810802e2f0006e35e4bc001e0800af300f9988052663084001e12f3a8001e0295ec0012080017f05734880140800a6311f1b0803c614ac800781393a80024081e9770001a08016087098700003c803c08034a5015fcc837401a56400180808e79000754801e66f7e802dc01f9f00090080138b0eb970811e0869e2700003c80260828cc9000088804c0985b0001805c8800074082db8d0003288010080015d19066880360800761003cfc802c0b0bcc007008001e70a8174809080f2bc000e09b558005a08053fb00f01c804809c2a51000014800a025bc00014080130d2849488016080089f02298c8002,
  0x82ead50000ec801e080204d0d2b5080a6094072f00000c80440c3e140058037c44001824252c00c208012b901b4d8804825b77800d608003df02924480140304dc001208017f300a8b080ac0803bff0030d8800e081b5c300045480064a9a50004c0804c99000ca882842f8150010808004bd02b9008066080245f12172c801c12132c002a080076d04dc88807a06fa64018c1c71c4001806be4c00b25ded78000c029910003c08023830205c880480800281037368801e5cb53c0030a633d4005002035c00120234380016041db400fc2b4064008c081e535000a6c8454080ae9b0001bc813e026688000e08024a100229480405cb974000e081d327000170801008003fd0b49908002080a27900094c801c08004a34932e48006080927d000e58804a0804273013d7480420800a8102fbd08058080285b0c26408024a14318002c082fb010006a080d0,
  0x9ff6a8001e1d3dcc002008007f705ab5480be080003d49926080140801d090083188018080446f00f35880a6081d6330001a48026041b3000b811874000ec080129702c008838e08029f3003294814a0801877000a088174b83170000208a3ce700001c80060800d2d15cf40800a4cd34c000c2bb36c00a407fbdc000408024b5013b54804a080352d001150809406b5f8001e08004fd2736fc801417f78c008a39bf5000423633a400d00803775039e1c801a01d2880022082b295000174809803935c00600452cc0052cd31a000a80800427c7e930811c088988032e080023314655c81e60e8d100038081a64d00014080660800c9521275c802e0207a8017408000592580f0803c08006410119b880183aea9800360800a570144fc80200803191000514800c09534f100001c805a080014b080024107a751003c09fc58006c081f7cb000dc0803c080365900ea38804e,
  0x7a199400220800bdd002a908078036f00003008000e57142a08014080139d395158802a080015b011374802e2026c8005c0802b2702a770800c0b8d6800240403300018080314b001780803c9142e800300804ecd006c5880d8026d58016e080384100268c837e0801183008d208186269a7c002808518cf0000fc80a4080175d000b1480ee8baa60005a084620500012c80d485c2ec000a0d9a1000842aaf68000e064cb400163110a00030786780001499b2d800600801915007da8800a0801105001f44800608004c128eb28802c13d5a000540811bc30002688018154dd80016080549d00519c80420803f6500a0c8800c080017508001c9011281005a080061f0298bc82360973de900002080881cc4d004040897b8016e0a0fe4005208002f93b5d588014100004936e660801e08032d104b5b4809a0436b000180804997000300805c1abd780058,
  0xe4dac00520800655003bd0803608001c11349f48072080be7f000a2080120801387049584800e080a4ef0009e080423b9584003a0807eb900df388006080377f0029c4802408000e5080015104f525001e0953580050224bd8003ccec48000760800d3d0812c4800c2b5f84003031dd9c006008003550faaac804a0800409005138801656e08c000e0c5d8000040a9f680002036efc00403cf1440024080071faadda480080800bf50407148010080048b4bd884801e0800265482dc080c2080727f00138481ea0801f67016ea886c6b273dc001408021af02341c801c0803cdf010f2c8012ae8f28003cd6bf6000600248a0003208020e30dad4c801c080f70f001764801a0855d4b000130801803242000520988dbb000024804a73fe28000408000c70222608038080b1b90028d08006bfaab4001e08008dd006548801235ddf4001605daf8007408017410009b0801e,
  0x8002a100915c81340814def0004b481020822cff0006b880ac0800407091a108006090b7c0054bcd96c0056b62b10005a080060d03830c80160800683002c108050134930000c0804a41001948804e080614b00463c808208016c3043f08803c0d9620000c6a5e580024103980001a08035a100eb04801e12deb000224b348c000c0722f4003c080b8af0004ec80aa1593e804aa081018700028c828e08005f300cc688010083398b000048801808966730000a88084080384b00096080cc01a358003631e6cc002a080015b02f9b8803608018ad00402c809007dc6400b6512b100004030cd8001e0803f3b01b93c80120223c80038081638b000e18801e0a983400240807267014714803035d4ac0070080405d0329948012051e100008afdc0000784763f0006430b35801080caea80194081231f001cf0854c0922a80012,
  0x8267c5000d4c80102b8f24002c12090400060833395000148801e01d5540004656c640044080176300bd74802a0ade88000c08001015c72208004088114300010880140548f0000a1b99e4007e08004c70065a08032071864007e059b0000669b2d9c0034628944009608e860000817cb3000600d5050000402989806b408001759a0b6080181aa1b00002036b5c002408000fb05790480180816c99000ae480a6b6f14800981513b80012081b473001fcc80940c6b1c001826c784004e53b92000623a141c000a039678003e0927a6b00001480160806a00008080704f0005f08046080f6050006cc80260ce528001e088bacb00013c8034080282100bf7c80800800191095b34809c08ca86b00002c8004109b9c006608001c90722b880a8aa5f9800ce083302500014c82a6c85bd0008e,
  0x8010c93f32a0811667910c000c0811a2300070480160800d3d0146108012080035508003a901aeed003008000950baa2c8144080134500435c80d208000ef08003350125410050080012500cbe081800883657000020802408005db19bcf88012081505f000be480a60c80b80018081435d0003a880da08009c700dbc4809a3256b0005a2233a400e015c59c00a226f6d800beb1ae54011c051a6c02fe0800581080066500313900fc0c98d0004408062dd0278f880360e168c0022062cb800180e9f28001201fdc4000c0801615202b9c801aa6770800240800f7f003290803009c5f000a8080006d080007f3891e1004e095c740070034e5401627dfb20013e080006b080008902391d00504b4cc4004e0800223024b08806c0800f0d0037d0805e0ba4d4038c08001eb3fa3f4802a08077b30060e881f6080024b08f0dc80360893e1700003080240801d950e6bc8805608001b10800397029f2d003c080254b03b9848084,
  0x3b21fc038808007d30293f4802a08008331bec70803c806ad8001208100b5000d8c800c2982cc009802110c00421fe2680088080ac5b0064f88062020e9c00c0080063d6f806c81ea08004ff057000806c0800f670a8fd8801a1f261c00720803ff1000bb08010a7f970000621351c001202ab400066022e24001208087c500f390800c0801a800561aadc40030106a7401180803a670047c4817652f390017808005cf3d42208042b69124000e42cd00000a08002ab0052a480324a5fb8007e0802309003524804e0800e27209ab083c60800971023344801e08000b304538880040800b111b6f6080de1a3544003803931400c072785c005a087081d00004080280800f2550b8f0800c0405a8000608000bfa1124c80fc08021490069248008080118300166c8004080075717e98c806c08115570006e4804201c26000b008027b3001a8080d0,
  0x3fa500588080118d003f008018029490005003f190004e0800c610505b4801c0807591000c2480180800b2d42fbf4800608170ab000420802c1bc5c800160bc6dc00c6313bf001be0e8024007e17df88003064b27800420325fc00705ea31c000c0800d790efa6c805a080954b00ad8880140801a05087560801e080bfcf00662c801c62c49c008c6ec6fc00be080003b18ce28800e0f54dc00221543380036393ad4000601f20000481d0790008c1a420803dc0bc46001640819f2700014881fe0a9afc004e080f373001c408028d11390000c0834f8d0000a880122693c4002a080025105862080600800bb710f4a0801208001fd013884800608002a100b0d08056080194900094c8036172f4800041d5e30000c080021d1a49d8804a0802ccb001534803009548c0012028be000a077baa00176,
  0x8c0ac006650e48800f8080107b001b988082270e64009203c65000482a544000346a255800660f489c00aa08011690bb76882a608a579700005c81f61e7680000e08002f9080038f011355001e0800bfb04e8c880167a637c004e87b0a000141675a80016163b54000269a748000a06800400560acb080064a71a8000980800a6fa7b610807008015cd0a4250806c0800c41002328802c080730d01454084c02cb140002672e5cc00040784d4002408119a50000e480360cd8d8001a2b1cb400284d1e34002a080006b223da0808a080365307190481560803d1b00a32081bc19159800142553800076080026b022e54806608000bf08000ef0283c9001430c1a0001c0800959003108800884bdb8000c6e4a40001e08021fb00d3dc803a100000b08000a77aab71403206f43c004e023dd0000c080110b002c388034,
  0x1e00c004a02e70800d20802b3f0026148034203ab401ce080009508000c7025681003eb4988400040960cb700000c8024240ce4001a08040a900de80802808001611b8eb08018046200000e019d2c000a799710000e0d09dc00060800d21019a1880ba0f0854006a08000d3484860800201e964007e08001c90a4620806a0800acf180ec480320800115027cc8804c08029c30179d080080a1380003c0802c23009608807217124400820aa52000320800409018f94807608000fb03219081ac08008050585388022063f3c003808007cd009be480161022280260372ec801120803ea100447c83c8272fcc004e08029a10cd108802208016ed01f8b48024080009d070674801a0ec4e800300803835000638803a7c851c0018080c2cf0085a480320d2f200022a13bec002c0800f7f01ec2c801e08000bf0800449015c590016080032b3f77c4808c080036d011ee48148,
  0x24a78000a080183500d434808408016e5037a1c802c6f80e4003605a298001c29fe50006e2d8ad400181d119c000608cb6e3000028800a080089f003ad4808408002c50079ec805c35fbcc01e00832d8500005c8432080bd410002c0802e080081504311c80560802063154348801c3caf80002a080af7f000f3c80300841ae5000174805a08084f1006d08807808020e7001878802c0867500016080bfdd00090c801a13beb0002a086caa90001e480100802291003dec800c04da6c0054082c2930001bc80240800d5578837c800c24c4a4001208010691cda18801e08000c708001b1012ad5007a080035f06f86880120800a7500404c8028080006d073f8c809608064c9025ff8806608000fb04107c806e3ee1c000520830f2300036c8014080047f03feb4800483cdb400060800167080021d0172e100e6080028300741480b808007f70c8de48098080044901e67c80e8080494500cb64827ebbc858029e08035d50412448018,
  0x4678f00022080036d2ec53c80a40800191af2994807c08009fd0cad3480b07890d4000c080013d02146c80040805ffb00249c808608011e70122808022081673500258c804403fb9c0018095922f00001c813230f8e004000802a4f003720810a080043f00977c80b2031398003208011d100e3ec800608008830089d880127dceac000c0dcb8c002204ef78002c091f6cb00002080760827a270006cc804a0804f3f004220806403ba48004401c990008e094720300000c802c0350ec00a608038d702b8308008024ac0001202524c0090452224002e08000c71c21e0806c08009c7028ab8802a08784af00003c804e080052f98f088803673f38c07e20800a490019288004186360008a081392d00273c80020fcb380022080640101b53480200803029014e2480540812547000134804c08008510e34548020080cfef00043c802e080177b0015a88002081157f00017c80960821f470002088048,
  0x8092ad00042080f60801f39019ddc848e0807a5f00377880180e3098002e0823d4001e1b5fd000021a4dc4002408096e50001dc807e080289f00114880720803bc300568c80a217ec60000a0801a7d003714804e080017f0129f0803802dd40000a080b5fd006da48024709c5c001e080010d010c9880b6080b1110034c4801c081b6eb00201c800c081e72d000eac804e636e10005a0ca13400140804429005ec480348375c4002a0800a8502671880cc08084230002a080480e3df000a49d7878008a080103d02368480b208002a1c4239080f20804c6100a214801e080058f0165108562080f86500029480180800fa3001a94803029cba400141821c4002e08006a12b68d880020815593001694800c4063b4001009b304005008005950c8c74800a08153b90024d881f4081b10f00010080340800b655de5f8808ca10180001c08017ff00766880240800dc72edd008012080027702a63c8026,
  0x637b0000c0804c55011088801a07943c003a0bc910001404dd0800d6080163301c13480de0bb50002ea08009f70023b4800a0b4168003e085dc8f00005c80422197b8005408071c3001ab0800a0975eeb00000c8056975e30009a1078d4009c07e98401501df154003808075a1002d64808aca94e000820843c2d00045c803c7414ec002008005fb02ab84806609042ab00003880580803a1301a65880260488cc002207c96800140801949009250803c080042700563880de08007cd040084804c0800b2d119f04828408024dd004fac805408042b5001ab481320804f7501f430805e080512500843c800c080003508001a50ae81d002c5bad5c009a08006d30081f0801e08007cf050c4c80500803e2300168480ac0802011101274800805426c002a08000673b0948802253b2b400264c59b800a60835b430007ec8038cf77740202081c8fd0003d88036103dc4007e,
  0x8382af0003488014080e9a1000cd080a043bcf000c603485401145b4b7400c808005150084ac8058099352b0000248084080122304c9bc802c080279b0377fc8004080016f872e448038080521500039480400800eb70010d48048080388f011a2482f40704f4000e1b6a3000600801e8f010f908046083115900030c819888f344001a084d9e1000260801808318c50000b0805aabc6040006080020b080023301fd9100180807e9d00bec0800c100001714fb18807208015c507112c82acc5f21c00d61b6cc0007e0e9d6c001e1b0348005c0800445006e50804608c05c300003c800e09b15800a6083d12300003c8008085aa400ae0802fb30253308376084eb690000548056783398002e080050b00fc6c803c082519f000474802c15f37c0006080d0130040608030080014b0fc140808e02cfc4006e09788800340800685003420803c08004a3366df8804e05de1c00980b10a40226,
  0xc1210000a033ccc001e08005c90bb2c0801e32b1ac000c08011692df234807203a488006083a04800ec0802b55002b70806607d41401b41e9a1401be08004e1022ac0803c658bf800b20237fc03080808c5d0038e480ae034688010c0234600054080018d0cfe88801e08002392df4d4800e08003470d11e0802e025284001208f2e000241e91f80054088c4df000090803e1d83e40030080345701b97480160800b031436e8801408002b33b3b408018080010d085e50800c1e7238006434c47000e65c0b84003a0675300038080145900790081e0080035f080058100b3c1019e08006d9024ac482ac49a4ec024cc3a2bc003a08e02c100006080b0068b40003a080006507794c804204ed0800180812713003e88802a081e6e30001d48006192828001408199f90004108018c606e000885aa7d0003061e3f0000c,
  0x8039af004534800c698f6c0030a27ce4003a08111790001e080d208000b50a4ed4801403ccbc0022131c10006008000e5080011906a3b101700803e6500671084f808500390001408078080043f053e3080820803b4500120c80e0080006d0700fc803a08925df0000d88048080005919f368c06c080008b08000b3084a5100500807f330001f0804608275d100048c800608065fb00d488802a09e124001847c49c00068db058000203c02c00660804f7b01cca88024085b7e10000508018026aa0002e080002b08001c10657fd00264f4df80066080055d08f714803428eabc00a83f04440002021c700064022a58003059daf800900801a21032298817c0806ac1012d30809a082151700027c839202a688010658598400cc695e4401a60d0958001202db6c007208065710018a0800a080d4dd001b3c803e0864d00054080051501a858805e2a59ac00440800c8322d06c802a,
  0x80672700037c825e02667800ba1c5b74000a0800e7d016260802a8383ec0002106df8000a080ca75000c3c80121ba5f00024080032b080040700970900725e7ae4002a0440d0001a127604001c1a0844003c08063e90090b4801e0800a8501d8b080900f9d50000808000fb08001e7036b010036080139102b30c8046080074b007b78801e036294003006f0fc00081b614c001c0805a67000e1c8072063e4000b4730d28057e097124000623ef70007e0801aa7016544801c07b864006860abac000c081f471000b74801011bc1400780822b8900012c8012022680000c4afe98009e0839ccd0005548072081093d0006f8801c08ccd0003c9491e8000e09378400220801387005a4880480800a6f018df8800edaeec400760800a8b01b72080500802051003d00800c059fc8001c082d4550001b0800c08069970024a88026,
  0x8008e10bd088803601e07c000485dd84000605a97800321b8ad4004018573c005a019860002c094dd801067cee7c00081eb444002a04f658002e1c866c002c0227fc0072080068301990080161f091402b2778350030202d9c4007c080062b00d2fc82d0071c9400360818f6b002388800208483bf00026c800a080003b080045d03f751003604aff400623b2960009608434b9000074802a080195b0dbf20801e08237c500039480c41eb3c4000208018b901e728803c0d7de0001008093f70096c0803c08000d30aa6e880062b836c0060100000d080018d192abd004423ea14002808698090000248032080becf0014c08018080eb9d0005b0804c0803e3300aba8801408054f700151080542897f8003a0800de705c2ec80140807a9b0013c4801c27e5bc005a08002f508004cf00c06100d40718b80048453bf80330080e6630001e882b2,
  0x7fd30400360e9d78000e081a5010001e48006a618d0000a080051702b53c80666816900018087630f0000c0804e0804f750152c4801a080059300c4f08022080ee7b0018fc800601d22001440800bdd002a18804886f1d800240800ed1001a408030027a20007408001eb00a1c8817a1b1dd400a80815cad000334808e0800bc30a6b18804401ef500030a2bff0007808012b300f9408010083660b00012080120e80ec0024055dc4003c08000ef04cecc801e851e80001e92604c002a0804c330046508026080303b0623d480063825080058081de9f0012a8807a08040eb004b3480580803b8901461c80662ca73800900809ac70029288002080011900ce548004245484000e79a99000640802ff50110b88072080319900194487d0080009d08000c51951b5007e08005950d17f880040338a0006608012710010d480620a4f7ab0000108016108924003c1ff74c001a,
  0x802f5700286880cc08000ef08002e7039cc1008c6aa5e800ac0820cc50000f0820601cea4002808003a10f5de4803e08119ed0048f88028080085f01e528803008040a9004428803208017e9001ed4802202ef20003c0804229000738803c08000837c0e30808a0689340012080cdf7000fd88018080004f5c0ec880020801e07006904800608019ab001b08801e0811e1b00148c80be08162a3000f00800c08009eb3083e880080fa5c8003008234370000e8802212a35c0026080346d0144388066080c4b70005e481b60800047198a7081a40800d2d0db80880b203fc0c00027ffd000046086154d00003c80a887e67c00aa0802ec302767080d84efe6004321cb6f4000a2ccf88000608022e5000da480543387b4000627cb280024080003d080004312642100500802d0707ee00802a0d0144001c080139d140a3c80205dd39400281f496400209e8f64007e1df948000a0819871001dc48018,
  0xa28dc00080d5464000a040e18000e081fd690001b4803a0800101087708862c08008e9003e8081540801ad50251e8800e057fc400040cafec0054019a94000c080c72d000774804e10bb8800c82945d80042080252700863c80340800c6d02b494800c0479c40030b86adc003e44bf28002e0800f4700162c8032039fb80010ca6938001e0800a67014de480a408010f3000e8c80065a4b38001821c9080048043058008ab2c2a40384080110500f584802e0800481009e408056080004f03d0f4822063b0f400c608729050001c88170160148006407c920004e051b64000208002d712ef8080124253d4007208bf2800280c82c800080804625006d88804808165410002d8802e0825573000684801811568c00f208006a117a998809408046d50006f082e408011e7016798802e05ba640038b9f1340082,
  0x9bedf700000c806608003fd003f9080181b6240000c080398b01204880a80803cb50489a88014022e50042abb46f4001801bdec018c0800a6107761c828414401400420aca98000408000a32aa2008050080023b0077e0800c080092305a5c88040089bbf300001880120800281080056500759d00260b97f8001208025970ffb84800408017b9003eac80120800cf73cf618805008034010576e8803a0217bc001e0806b27018a9880780805135006b8880de08003a1008214808642fd000060081b4f70001408070146be000200802eeb05f92080d232a734000608047a5003110803009810c10000108036081d9dd00010c81b4080393d018dec825408bb3df00004c802e022d58012e59663c001654351000145a71f80076139cbc00080801cc900152c800410014c00560800c9500aa788034160bf00044081eeef0000c8806609786eb00001c80061b289000c008011c30a52308082,
  0x802063002ea480ea1871a0002c2a7508039a08016d900ffb4826a080024b74a0c081ec0290b8000eadb66c000a09b418001223da440012c91350000e0b0b24007e08003fd015748803c0803df3001d608066081ff990000c4804c2e734c000c080037101dc04805cb281f40012080065b002468800408001a3035a0080320e9bdc002208087f701444880383d2c6800d26ea8bc0040457224000e16b4d80066081773500014c801c6784bc00f8080009728210c825202f45002e23653d4004e08001b7273170807808099d7001540808a084f85b00004c801608001851ed980802a08030010896dc80c008016db067a1c801a080161b01b4b880b40802ff906db5080b408013df0674a8803c0804dd70014f0802a4b9874001e0805e1b000b20804c0803929036f78802a0800a9f00bc34803c25b9e40008080d03d000ea4800408fd24005a080aced000450805a,
  0xa808c8000a2017bc0020080a1e30019dc807630d698000c033540005c0804be5002b28800cd52630000a0d2fe4000e080b25b000440806458d7a8002008011ab1105588018086adf9000038807e01f23400b4049f3400120800cbb00bd80800c0876b8000c084786d0000b080580800115229020809808002ef08006cd006dd100100803ae103aef0801e080080f0117fc803e1d2ce800be080002f21d73480aa08003df007f58805e080227f13dc7c80740802b8d05f2e4823403951406120804fcf002578803408007f7037d70800808004436e16e0800a0802f05014f94802a080031d080042d0128b9001e088f83900003c805c0811b2100050c800a08039cd0009f0800c0c63a80012bdcb34003e08d7a8000a02a2dc000e1531d8009a080ade70002c48032080033d00b750803c081e185000c88802a0851f4100003480a80fb344002abc134000307e7ea0005808003590289b0801e,
  0x8016eb077e8881f022c48800021d17e40018041e6c0096080080500c818800a17b0a4001808021e9001bfc801a451060004e080224f004d24801c080022300fbf4802a08000b301cb188032021adc00520800c89008310800843bb20000602cc44005e08000e308004cf02abb9002408080cb000bd081380c9ae000180d04700038080059303368080aea21a2c002801aa0c001a0800c9101eaa080e4081c96d000278807c0800f4702376080381a7310005e01f31405b2080201d00087080320873dd7000104805a08007ed021bd880660408040024080069d32230c8028080045506ecc4802c08025d90009f4802e080a6c10004208024080c34f007cf8803c08001f301e4e080560804a390009c4803a08000c10800161068341007417d3580040080079d11164880f608080ad005db480440801e71175a2c801e080265901058880700800f6b00370880920763f40036080259d004b68808a2599fc0006,
  0x80026b02dab0830e14e574036085e0dc009a0805209010500803608feed500002480420806b9300eaf0800c1833780084a17ff0004808002e701f320815c5d6708001a16a164002e0804e050023b88050038fc8002e0800e71003e948066516f9000120834b370001a48020215744001e32c87000122e8344000a080016700b748803c254400000208032d108c85480120802cad0b1c8880d0080636d0033d8813a0804b590028c483369985a801320800f6b2a6a34800a071520005c1eaef8003408001f7219cc08006080a05b00030c802a05f6a000307035000032700cc40034083e3fb00008480320801fb5001330801208001bb0b311480342a534c01640c9869100000481900a302c0084cefd24000801ebec0004080095f097e6c8006d824f00018100004fa0d40080440808c47001fb8802208021d7000abc80920800d1f00113084bc,
  0x3c73c001e0800d4f00d748804008ddc800600801b3b03ade8802c0800083080008903bcc100361011c40142080d1990004508068039280000608001375c534c804e08007130a83e8807691aab401a4091d13300003c829c080c7a5001fc4804c202d64002608018e501f6e8800615a9f40060078dcc00940893abb00002480480801d090764f4812608023590394c88084080003506ced080080822769000620800c065d38009429c760003e080205f065edc835e08005ad03cb58802617b5ec03720800347014128800c0888e00010080068502ae40800c0806bbf0081488066080078b043584802608009232b76f08060080002f0a16f0805a1c513c00422a0038000601f66c0028cad67c00266719f000880fc420009008000530843c0801828fa10009c041a18000c08005091073408054082411b0000d88054040530004808000c7080015b168961004408975910000888064,
  0x81574f0031fc801c080002b0f4c2c800e0801b7f002290805808006fb6c2e80805c12a8880004080022d3e9dc08066089b23900003c804a080ea7d0001608010080065b0927c0815e08014cb00170c801608003a900d21880445dd6d000ea04285400d608000d308005a703111103f283c03c0016404ac0004a0825da700100c804c080017b4b6054804a43e88000100801223123ea080020897b7300002c803a101238007a0800e3b02523480280820c1100039c80841612bc010808002dd00879c80a408008e9003c7c802a0abf700022076fec007a01e7a800d609b198d00000c8014d152140012053cc0000c0802e01000658801c080015b05b4d080380c470000100355e0001e104f34006c080348b00078c822e61c29001e0080035b0863d08270080082309a3b0804a048584000c086d6b10001cc803006fbd400223a2480003e2ed6a4006a2e01d0000e,
  0x804be3031d4c8030080130705ee0c8002080012581bb10802803ca80002a1b249c0086c99b6000462d3d74003c1746cc000e0822997000d008006080035f38383c802e395f280006080792500029480360800f6709cf6080a8ab86d00002037934002208003df0054488018bf7be8001a04777c00b408025730015bc8096089354b0000b0811212b304033e0800d2100a6f0800c583dc8007c08064930002a0800e5634ec002e01ef480060080014b0abcd88024080203300096080c603d92c000c2b320c015208004450156b880be0220bc00ea08196550002b881e80800fa7000e38803c08002390084808016080201100ad64802a0805d47022800802c0800083093c08801835ace800069af75c00a203581800040802629017760806002d5a000200811ccb0002e080dc073818027e08003f103855480220bf3e8010a07bf5c0048,
  0x800b650c4d38801201c7a4030c0800de556629480465284e0006e080d76b0008e480cc085e08100010c806c90838c002206f3300060081a1c50000f080180764a000900802975059ac08006799c8c001e080287502afd8808033b1b8001c08024c5001a4080fe08001f301a4ac81c208001af064ac0830a072c9c00302cec8c00320c87580004080003d22b4e0803208000e3018fdc803a083f31f0001088030080151702f32880aa93c40c00dc08004a90bd27c801e0822ced0001e0806c080107300d3f880c0080042501e7f880b67d2a1400160803cdd005130801865e740003c0810dd1000318805c06f590002a36c8cc00301c39b4006c04d984002e080020900a0f8801408016c32e76008004080d42f0001f880420a4c66100000c801218000076790b0804406a2e8002a3a25a402288f6f3c002409ab7e3000014856e080340f000f00800c228708005a,
  0x801ec1047d50801e0817c17000a34800a080565f00648080788e05f0007808001b1739260805a08068e10096e4804e080031d0a2d50811615b96c005a807e300022080183703222c82ee369d50007a08001eb0e938c801e0bd5e0000a18177c001208002690ce0e880620e4afc049cc48204005c08005650084ac8012025b70002a90c74c001e48b680001606d3ec0012110cd0004258d94c00061dbda000f808045ad001390802a0800a314526848010080011502a33c8026085310002e080124700c90c8026091b87f000038803c081012d00029080968051cc006014728c00a20800269080071300956100a81bd2b0004608001c91e024c809208006c50030e0803a08022bd03243c8138080101f015294813406a894004c080557900306c816426f6d400100917d1f00003c803eb6fee800a008005f3039b2880480801039026508809c08004930cce708014,
  0x810f7500012c80ae08000e301c4a0824e727ba4029a7326700046080064703f804801408008e9139264805408046e5017bcc81b60800a9f00f3b88012324574007c4f1124004e3d3d10001407e78800160e8584003808003771b4874809408216ef000144805a080acf9001830801a0815163002e3480420800fef1cf5988028080004908004a3061c39002c084a7d900017080301729f0001c08015bb1e75a8805c08000df0cc400804e0804a7d023a64800c576d0c00161d78a00108206970005608bd0910000448030080293f00cefc84ecd9c004000c3ae164002e080164f0024188018080b15b000a68803077245800a802dca8018638af5401a421d1940018c9864c0030d89dec001e08008bd002358800808f638007009859b3000018803e8e8fac0036080c1ff000220803c0ac256700000880060938bc004e080366d000bc080580800869049e308020,
  0x766814012419ddcc01e210f9d8008e09d10401fe0801ad70f0de0801e03cc3c00562b45a8001c08024f7016e0080200801f0f006a4080160ce93400060800907002a78802a08001a512da0480120800a210048f08074080271905c45880ea081d3c3000afc8004261c240020d8f4fc001e0b6ed00024031268030c08003fd08005d10061310054119be8005808004634f4298803008003b304e7c880180da0b8007208008330730bc800e080136902dae88366080021d017a74816807796c007e3e69b00034080230b0e37d8802a3cec94004ea574b80012080102b00633c80380acd5c004c083fe4100003c802a08000a70add4880081c99b800ac08046b1004ad0800272eecc000414adbc002aadf9d0000e087c7fb00002c80760806899003be880ec0808159009a30811e08092f300327c801808004bd002f04802a080003d0800283065e51001e08001c90c4c5c803c,
  0x7dabac00e401aa5400d2180000549324880a808035a1000be8806008006070bbc6880c6081af0300023480020eac8800220c0894001a0801acf001fa0805ebc3844003c0bb23c004202152800080801843011528801206368c0054080042530def48006460280001208044230044cc801818976c009609d70000660c5a0406ca9d4ca00006794c6400060b7f18002608082f10025ac8070080002b0ef694802608000fb00ec508024b7cc98009019b4a8000a08003b96fadf480a87a01fc000e0802fe700e9a88012088dbd100001c801c08000535a3a5c8018c5e92c0056036dd0009a0801f010e6b74806008001250813e4804a080017b0d4c688096025484004c080387100693c804405effc00ac0800355137e1481880813e650006d4808a080115940f7e0803a03e43c0078080005907140c80060824d870004508050081bbd50012d08126,
  0x8000b304eb94801808001f300f62480a8080010f00e13c801209b8f6f00001880182cdc4800fc30aec0001226970c01c80a83e1300000c81880800b1500fadc807207715800dc082ad9f000060809e0804b7703e98480580801b73001c5c803204745000720780c400120812f91001e088078048a28006402a63001e62fc274004214df00003888a27000cc084379500006881d2b39994006608002410498a8804808000fb02f538800e0bfcec001e081037f0002e080be0809f7300225c836c080105100f4d480680800a9f010e7480360cdd90003c082998f000428800638b9ac0070080b82100acbc806608021c1051960801208001b700e0c4809008c743f000084807821786c008c0f9854003a022f20003c1d05980002080103f0021ec80d274120000ae2f890c01962001d8013a1588240022080015b080031d06bc4100c80801c81114bf08046,
  0x80e6ef0002b0800c08008bf7283c8801e080011bd7062c8082889b18009e044ef400a2506338000c031940000a080522700f96c806013a2ec003c08ffd19000054800c1bfef400a808006a101067481620800293009d38822427880000ea3ffddc000a0802e2502347880720288e400020800af31c0930800a08002870aa49c8078080083f00dc8c8080080beb5001c9480160800139013b00801e055c44005408485a10002dc800801da140042080e72f001ee880900214d8008e89a7bc01ee080087101535080640fe898007a46aa1400960484b80012022724000a0f8190008c0802b6900ae0880e8057dc8007a4f16bc008a248ce0000408001d301594880aa0810d21002a6480360416f8002a080016706cfd4823a0811cc500203080a0087b2cb0000f0802c08052190005a88058081b3850006788026148dcc000c081486300038c804c,
  0x86cd49000034802208180bb0025b0801e081e9250001ec80060800d8b026f8880262715a40012297c28003c0801d71061e40807c02de2800a808017cb0d18988008cc689800665b88ec00ba95cb8802fa14a1540054080013309ed9480042664e4001e0819d21000558802408000d36625808006080018d16e57c80126c67b0000c08009236603788020080207d000d28808e740b5c004208020e30007f8800808049630033e88016080a5350092f48018019fbc0006149a6000c00801645018ea080320c49e400e817f754008a0977f79000018817a0800035080003d0b39350008080090705d67c8040052d34004e235398035c080032b0139c0824c3b79b8005e08007b501299c8002080019901ae5880100801edd090768801e092d9c000e7daa900018068bc0007c026d7800021b9aac0094080491f000d2c80840801cf30adc9481766138f8003c,
  0x80266901b430805e01f8e4006c08021590008ac80b40838a8f000474800e2f8aa800220800c9100489c8032080a86d000a70804008002f500b43080321743d40016024960001406e698001216cb34004601b7f80038026518019e03746c019c087a2eb00015c8096080008b01aaa882ae080a3790015f48018080073708633c807e08093000160296dc004e08001375793d88014080049304d4408066080044f05d62c802e0800b57030558811a29744400140800ce30b875480160801d87000c90806208170ab0004c4801c03957c00681e1f64003c36d054000c08016551579f4805e9107e80038080284904bd78825210441401424187a0006c1b133800683dc018043e41e8c4001608004c70130b08036080015ba55c04803826a41c003ab4bac000060480cc005a080153d023e8080300801b7f19c3e08014425c6800a2,
  0x8008a500c400801e441584004e6fb4b8009431c200002c072f68002e0804c93019584803e0807a7d001270805e0bbf8c018ecc209800246cca700070469dd0000e0342d4001e527fa8001205f96c0148033324002a080224f021f908050080156708459080d00800cfb03fed080e6080046306b83c806c0499f401c80bbcdc02ca53735800049031e000062e69740072b78d9000060801297091ac48042080188f02ad20801208404c900018c801e08003ad06ca80804e08009ef350b748030462edc01040800b7b007c94803601c7b0003a0800d81056d9c802c1395140004d05c9c0042080006113ea08803206ffbc0210035d94000cccadfc00284ddf8400ba080343703d9c880180801bbf19b708809c08001eb00a5f0802ca721d8002208c1af5000084807208047ed0087308296081e41b00031480ea,
  0x80184d00106480540800869123584802a48b050003a1058ac009e080438b03b1a080d608026dd0014ac808a5a8b2000e403be9800360808687000d74808c0804d51006b84801e091e280036080538100277c81560800925005f0080b40800af1090178836008013ed0c8948800408028bd00d1d080066d7ba400500817aef0008148028056fc400320800fb50eb7b0800408007db0164e88098080476f0005788046080035b3f1b3c80183dedbc008c080d597000aac80b279b90000149e3828003a080015d05ea4c8030081cc03000b34800c02c2a4000e035770003a0800db71c29b4808c080146f01b3748042703040029e080159b000d748144080008317f34c8120088f3d700003c83ba01dc88001a072f4c008ea563a800080800503005ed8802a080015d00e1d4800c08000a7025fb4801c56670c00020804fd903b8408018432110006a08853d500009c8092081d93f0000c8800c,
  0x80085d772428801419c300023208054c50121bc828a5dd0e80034080036d011be080500802593007280801c367968001e08003770090b480a808002cf08002f9006ded003008009fd00408c80428490d8004a56cc9c002a04b73000365c801c00d20817eaf002360806a08000b30800241021ad501580822e310010c4802e0804bad004b008008063a90001008005e70032d0801408155890015c8808a17f60c002a16c6c000180806403000bb0800606bcd400300801d35061e7480ee3fd9c800540800dab0b9d60800e3c4334000a085548100015080500d5290001603645c01da08059750009f0808609980c00a202e72001c63b03c403420f7470003208043af00095c80660802add000820800c0804d0f016d18804c080b71d005b508018080008b0800241039f010024035f28003202c384001ed075b8003608342f70000a480ee0801a890179d0800814f0c0005a,
  0x8000e30800233010705002c0801cb50037e481140806c190003148102080011b0466708024080085f34d5d88016080074f010fa48008275be40028080417b00948c804a032df800341073a00018080179502d930801a120e540046553650000e0800db700210480880873b83000054801201a760006c080006b22d3288012080f1b7000354801808109d50015fc8038095bf2f00001c80a008088d30030b480320800029060da0802e080513500033c839c029b7402fa03e9b8003c08000c71112a08012229314005a97e948001e0800dfd52fb5480060800515626b8080449ade28000c08002650111e080180df5d0007e0827a87000184803c08135e50008a4801203eab80006098ec400420800b57005698818008010c90082d880040db480000c06265800420800d3d12431480cc08008053b10e4800e0800b2d00c59080780803aeb0029c080fa0800823047ab4811c08002410277dc8010080120d004fd48066,
  0x6e7dc000408002bd04bd4482ae08023dd007a00809003f260025e089885100001c818c0801b3b02c114801e08005a7003e3080300802f05001b708040086b71d000090806c41c7d8004808006650546d8801e08059450244bc802414a27c003c08016e1004a64805408008a500348c80260a4f38001c0253e00038296050000408087cb002b38800c0800f2900b8b0800c0800eed009b88800c08b0e000620f30a4015c0562fc00ea057b9000f408491410000d8802a0802665000e4c80720800241058050802c0518a800280253380048083152500052880120805e390050348006085e18006e13d1a40022b697d800cc01af70007e1551cc004a45548000068eafcc00164512a8000e8bc96c00a00a1aba300000c806c0913a4015e080269f0007e8821008012b50012e8838805f8380044082e8a900076080060800a570044748010,
  0xb6ea00054109d180004338a90000c0393a8001a08d908100001480660bfb8800c40800abd03fe70803c386298002a03e63401880802d1d03574c81fe159928018c0800611b56fa0801803b7d0001c0291a800542fd510001402d308002e08007c90326f4805414a8f400300ccdd40024089e6b900006c803608030590361b080a82f9f40006c082ae11000b28801e0809ca300018c8042081f205000b58805421498000483565b00002081bc130003a4802e22d8b0003e08002cf1f9d84803a0808dd3008b2080688f68f000280804c61014e80803008000a303dc20802a0a9b65100000c80e408000671893cc81160b40980022080c5d7002c7c803e7276d8005a,
]

theorem S0 : RSFrame.seg 52065138000000 52065138997460 0x410400000110500114000555541040515551155415515515510455555455451555514510514115115515515514510554554514514551551550555551555555511515555555555555451455555551515555555451555554551555555550555555554554550551555515454555551551555515454555455554515555555555555551451555555555455555554555555455555415555554555555555555554551515511555555555555515555554555555555415555555555551545555455554551555555555555550555555511555555515554515555511555555515555555554555555555515555554554555555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555515555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555551555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065137991808 0x0 D0 8027 = true := by decide +kernel

theorem F : RSFrame.finOK 52065138000000 52065139000000 52065138997460 0x410400000110500114000555541040515551155415515515510455555455451555514510514115115515515514510554554514514551551550555551555555511515555555555555451455555551515555555451555554551555555550555555554554550551555515454555551551555515454555455554515555555555555551451555555555455555554555555455555415555554555555555555554551515511555555555555515555554555555555415555555555551545555455554551555555555555550555555511555555515554515555511555555515555555554555555555515555554554555555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555515555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555551555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065138 * 1000000 ≤ n → n < 52065139 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065138000000 52065137991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065138 <= b) (hhi : b < 52065139) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065138 52065139 RSData.cov b hb hlo hhi
