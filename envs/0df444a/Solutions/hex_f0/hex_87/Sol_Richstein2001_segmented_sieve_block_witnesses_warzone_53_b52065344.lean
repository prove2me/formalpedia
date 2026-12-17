-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065344
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:58:48.996485+00:00
-- url     : https://prove2.me/submissions/03313d5b-c912-4b1c-8e1c-60289bb3a10b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065344. Every even n in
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
  0x80345500457483b8aa802c00480809b9500033c80720806f2f004548801e08034e105aa448042080286100400880184f435800020805fa100060480703a7ff40006098688000c0800f430bb440805c05d9e8002a0807db70015d480cc0d20440024080015108a2cc8004721a1c00385f4dc4004e3c2a4001320805029004624802e08009d9008880813224453c01e20807d330024c880700802ee7024348845e3e585c00e40d0da4000a418f20000c08a45df0000a8802608d194007208043b50007488010ca45680002085d3f100002c80780b358400480808d79008f14801008011050456b480260801edd003508805a08046a9002b4c807008000e902f0948078235dac002a0800295007d1080060426b4003c47fa2400a4080dfa30047848042082f600048245bd0001204178c0028397e6c00723e467800b4186f30160c,
  0x28c33c00160800cb900bb68801a989f6c000608b28970000b8806c0c592000780800df30313f0800a09bba7d00000c80262161f0008408001f700af48805a080b48b002144802a08009c7024b00801e08036070011b4804608003fb1ddee88012080e37500018c8032025f90003008e8b5b000050801c08004a332d258804808018670541c880360224dc000e18a000002a08020270062d4800411d144002c08009a300b54c800c0fa924012a08012fd016b60818002a7200092080085f001d44806008ec25d00001c80a8095977f00001c83fc080b58d003eec82c808008e103c414803008cf739000024804e6e69280050ce6c38001c16fa70001405042800601f14c8004c08000e3013dd080120800f1700b2bc803e114b30001208000959a7bac806a01d9b80026124ebc000a44c9e800786ab2e8000610c914007e080215902af60804e08001f35001b48314,
  0x94fd4002c0808b910013b4801008001336e687480020790a8008a080621d00d64c80aea496980120085e2230000f8800c0c712000102682c00036080a079000324801e08059bd00a158801e0804333000a4480240b2b9c0002617e90003c019ec8004c42390001b20ee31c003a080258d001d888584162ca0004c038fe80068268988000a06bb14000c0852cc002c02cee400360800e8706e008804e0d80a4016c0800f590264cc8024080254b000ce48018080008b08000c51ee9f5004a08007d30122388004080041b306840801206255c00e0080050902bf64800aa2df380014037420007c32e9c80002080283d00206c800c0807b3b00dbbc807e08021e90034f0804208045c700136c804c080006d0efcf480d4080c8530002d480960805ddd000b6085ce0807133010a648090080227500edb48032067400012a080077300254480b608001f308002c50077c1004e,
  0x8012df11cbec8030080004908001155da7dd002a455d60000c10b8e8002c08002d700661082440800955008cb8821601b8c404b808008bf0046dc80c608000bf01a480803408430f7000348803c080078d5fe1a08048080a18d0017d08024aa158800560802be7012dac803c080703300066480d251af0000060800a930021d480120b9ef0002a080dc51002d8c801c4ffa7c000c63f81c00020808ebd0072f8801c080883d0002d080620880e19000044800c08003e5007594803669eed800220802531000804800e8576a8002a08093110003c481180803e570172a481c80800a9707b714800208870d3000070807e080080f29a014804203c490001005e470049e0801bd1014a2481c80859a9d0001ec802408175a30003548038080b63900067c80a80800c413896248016080002b0dd130800e0801c2d0012ec803c082d59900013c804e08a7d2b000020801e080059f005e64803010acd4000408014d5004e24812234ccd8006a,
  0x80b477005da8843a08017c900127c83a01711a4000c0807ebb00132c80260800abd6388c0801c6271680020080ed6b003998801e080036d1954648024080020b70d374801608003d100b9288102094cec009208098fb0082708040ad46f000240d6908001a0802e07034ef480460800029080015b3abfd90078080048108004d500679900080806c770017a88004b914e0006208001bb26956c8136080015d0800191016ad1011a080144d262c8c801a33bcf800ba02bedc047a080194913aba0800a08acc5700003c8008d8853400f4080823100489c818812c86c021056a314007808001f307c30480120818e210014508022048edc0024080138b001eb4808010b8fc0016078ca80054082fdc7000930801a08052a5000cbc801c080179b00255c8006080083f63f8888036080b4dd003a8c8050ab6a4c00220800aab56974880300343c8001208030e501fb9c808c08006d90033bc80340802e8503762c80080850ae500013c8040,
  0x10a4f000501bedb0000c1c1188001008010c90062b88018908dd80042080426100b3dc806608007f74aef98801818dfc80038057508008e1f06ec005608070bb000c1080ac08002ab00e628803208003fb011774800c0725e4016002b0bc005653be700058081824700090082d67aa78c04f405da3c0006832e200018024b90000a70d70c0080080025f1b43248070080078d03bcdc800c0ca2cc001208000290f81008056091d85300002c807e02c0480010040e480008080c575001718802a089a92d00006480588430e4003804e53c001019161c00261392e800220800067080014b0a2b4d00e4080006d0223bc80080801ddb00c1048054080a27d0013b4800a0800337051210802608000b30a7d8c80781408ac009602fa580004044a0000063072e4001e06bd78004a0804d65000fd480a6080009d0800125092a1900c0,
  0x46f82000e807af7000b6034dcc023e080042d00f8b880aa080317f006c14800a0800cb305b500802a0800a6f003ad4804408049ab001664800a0801fa50638708024080010708004bd01684900600324d8005a42c3540134080051703d91c84202b7c3c00760800373020dc080a87703d00044084f1750000388042080268301252c80f6bb3bb80018082ce45000968809a0805e490145d48054080044500b0dc809c113ebc000c080009510ab44806641283000241afb6800020801c1300ba7c8058086b38f000084804208000290e44b08050080089b0093b0801020f490006202357c00fc0805d4100062c817a08312dd0002608004080031d35fb68800c08acc0000e080138702569c809a0837f0000602157c00ea01acd000b62e937c028e04d0680070022c6800620800139080015b00be7d030601b26800520800d87022cd4803608021c70010f8800201cbec000a,
  0x3c9cd0002e096f76b00000c805c01d0ec005a080061f39e97880180909b11000038802e064f8c00300567cc003e08152a10006408070b68fe0006008035a101386080d408006d301902881ec08028ed00df6080e208003770174cc8122080163d0026a88028020088001809f408001e0460d400e60803307000470804e55d23c000407fefc002409377402b4080047f3121c480d2881a38001e11d9f4001641937000fe01f15400ac080065574df24800e08fcc0000a08011390076748012082043d000468800608017d50269c4800e1570a00034021ee8023608787390001048246080016f08004cd01e20101d410b508003008042cb0083f880240800551138790801277ad54000a01ad1800060816735001d64801a0360c8000a08013d500134480600302dc0068080a87d0005e480460d573800421e396c00300d23cc0002,
  0xe4afc004808000b308000c13d3ded00063c5ab0003408419b1000078800e58f3640088080049d056bbc801e0808d37000d2080500800313008d40802a0800bdd00a664803c107e3400120817c03000550801c030378000c080017511df00800e0805f6500ec3c807c3f1f2c001e01ef90002c0802a5f00bc788028821538000c084946900015080ba11b5fc0032080095900db8880280802851001ba8800208658c10000a4841808000ad1ee84482fa08077cf00192082c4081db090008e8802c09d3c0007c1ae548008c8e1d500006052004001850b5dc0046d80648002a08007c303b0c480120800713892710802c1111b8001095be18000e159d54000608001a5241c908052363bac011a080bac1001e4881040800595019250800c01f1c8003608002bdb793d4801008000bf05d924800e08020b1000f1080e208004d501658481800ae1a4005c91a5dc00a2,
  0x8031f7000b48806a08034c001a1721e000520b7c9c014c080335f03f424802e08003cb007d2880780801b730c6a98802008002a10110c8800608059bd0186ec80340806faf0006cc803208003710d96c0803c102778002219461c001a0800dd50014f08034326538002a08023ef04dde482d00a6efc01760800a3900465882aa083435700021c813a09154000060800b1508fc8c8012080008b08004c103ea51000c081a0a70002f8803c431c0000820800017d7436c8062081ddbb00030880d626412c00140800ab501b2d4802e080a6b50049688042080529d002994803608216b30000a8800e18e1ac006c0801279017ad4803cc0808c00340800bf500e424811ac00c90000e081fe79000734809a08032b3000cc080021b1bf4007c08009a30cbbbc80540670a4014a0274f8003e080b37700111480060802615004100804e080626500098c81ec0e82ec0138039b540466080722500bd908002,
  0x43237c0036649e08009008020c5001648802808012790037f8807e0a9494028208032090016f881e0080006b07e018806201dcbc000606d10800460b71a400084d84a400340800a3d0136bc8068081f2cb00068c8018080028d07b16c800c4198040072267308004801efc800360836ec0028080b609003f54801a08003d7009cb8801c08005d100c9c080989868900048080d6d900710080520806ac1006f24803808016e50a06548064080671f00137480207b6e3c000c0936ec700001c803608004630455e080b8080033d11169081225365b400ee0801993000a508002080194900095c8060080460100449c80820800e3b002d4880d4080266f0006e080be0da124002c080148d107e64800402c214006e0801229000ea880961ab2ac00480800f4f0116848012692bb8016e080201b001eac806a0800eb700949881040800905ce95f0815c11862800280bf1d80050,
  0x8013d52abfa08056a57b8c05d4070ddc000808027b3001f4c80180818bad001da4800c4eafdc008a0d9820003a08180af000a148036080022d01b180800e0800b5d155864802e08012b5004cc8802c0927d000e80860da90001e0804e08023c50013bc802a020850002c080267b00e0188024080006d08001250cfad10184080028304d0b88042080357b0143f48024080d4ab000b7c802c080074b0717d4800a080adc30003908024080b45b004c68800ed2e57c0042134368000409b22000240808d79008d18801408001a5052850800a0e22fc0044084a3b100016c80184408b4000a65ff70006c0800757003b888300080004f08000ef173a49001e1c245c003608008a577ecb0823a08209a50001bc80b002df34004c08042dd000fcc80500c67040088398a3c00505f585c00cc085147900002c807e021700004608014b10a413c818008023d50e271c804a08002570644e08036081d71f0000c48048,
  0xb7025900000880060801a11000a7c803a04ef1800068d75cc0042080159700c888801408055510024b0803608a6f93000074803402100c001808002a101ebac801e5a03f00014085c311000058802e08460c0030033f9c008c08490b700007c802e080481d00a5d88072849174007e090d34d00004880c2080243d0007dc80480d69fc003a0800b7b001b90819a0800bb9002f9c81ea03265802fc79b3700028036c00000808007f718fdd080224a6ed4004208024d9001428800e08005fb1960648060080d715000d34800a08002b3080035b0065b9003e080006508000892d3a0500060800b15008c90802a0801ce1064c1c80160800eb90eb47080380800c890d48c080a00804eaf001080801a08026ef05883481bc084a20100004c81920825ef7000550805208005cb0665ac800608000c716380080b6cd5e2400280801c2d000e4c802a09002830000308024372c48005c02cab000340911bb30000188042080651100f1148072,
  0xa2902c00649d9a04008608007eb51c398801e07aee4006001fd9c00ee08027730105c0802a62424c01440807ba900a85484aa4f36500002080049344634480540803037009794802e080d0cd000258800848d1d800060c1640700000480120801d6902786880706f7668000e080df69000b4482aa0bb968005a0806cf5002bd480a80a76f40002b50f9000180b68c0009606797c001808074fb0078448004d6eb6400a20800c730131b880180800329016308802c080cf5f00115080120801003003fac805e080016f0425708042080d73f00191480120811abf000408800e08036e9005d94802a0804043002f38801e0801c2b000b6c80548289d40054082deef00005c800a6d7a7801160800d7900247c847e0807e4300f2d08020020d10030ca6982800840813f0d000dd08054db4bb80034120de0005c5eee38007e214ff4000a1a158800c8,
  0xdfb60003c08000a708007b5020f5900a20d5dd400301d94e4002a08002770280b0802a295a94009e080071f011020803008000ef0251c08004ad4ca800c60801f7504c8b4801e0806f7d014970812c0800b99016278838c08005d5025a80800c0d961800940800c610012c0809008004fd05382080301293c0001a081f8a90004dc8016079fe0004a01cc04000a08006d9061f98801a0872ab7000064812008001c9223ad4804c01b744014a080149f00f018806e1fde7c00240967a19000014801203329000ac083de6700007880020800199a37f548016080115900130880e00800a9f02135881240800e75022ec08198080030502d0908402cf570c0036080091d0298e0801e05cab4000608004d500526880386d4ae8008e080142f0482f4801a029138001e0c5de7100000480060b5df000605b0270001c0800493761a48800208006d9035b4c800c03f2cc00120365380096,
  0x2eb8280188848858000a460ddc005a08289f90003008044080160700494881060802f81032c4c802a0800bdd04cf08802c15e0c0005a9f0b84008e0800481b6be30801408051f702ac888058083668f0002b88054080064703f090801a7d9ec4005a7863280024602240002217e5cc0042080228504ec488032080077901ffe480300801609000cc480340800c25001b0c804a5c95a801000807b17009468819408002ef04559082642c8c88034808019512309d880960800cb942fbe4800415675c005408061e10002f4804208503ab00019880681b819800288c3ad8000652e4bc0030142dc4000c080016f00f3e4800e08075b900078880224d9214000c08139bd00063c800e627b600018505fd0004634f05c012c04773c00ce9047b0000c0890a800220808bf700027c8042081157f0002d0801405c2d800363dfe5c002e,
  0xd2279c0032080c8ed005c308052081aa07000174801e080013710065080da080341b0010f480300535e400a604c4100062565ebc00300816ef500015480ca082149f00013880260531ec00900800b6f43202c802408078250027c4802a080061116fb5080c0627b5000d00803c85000cf0827e0805da900682483a009709e1000024800e0804a810012f880340805b87004710804e0b163c005c0800da343058c807c0802ae3001a4c8072080006b08001bb1dd96100024fad6400120810b890012c88052080a1e300a38c80f61b92e8001e91d7b40054033dd40038080462504cf04808a080003b08002331c300101ce0353a400400801b25001bfc803c0809bb100519c8006080949f00d3e08078084602b0000f08008080013d08001670463a1001e0301b400540805d19001754803c08029f300301c83725eb0e0001c310d8800060800eb9008db480600b1f24003001b03c004e08016f90320a080360801709000d8c816e,
  0x8471650001588016080006d08001c9033fcd00200802a2500077c800c080373f0273ac8024081dd6b0000dc800a081181b0004388026096194007e5e582000420802ce1041e4c801e0808ee7004a608028080030157bd9080320800f25185984806608002f50a4ea0804208004090082cc8154bc4aec02b80801723019c5c80b40bf9f4005608228c70005f0800a70ef54004408341510000c480ca0806c8300744084560800b3f02934c801401a89c00c0080006b072ddc801ed53a70000a0296ac00242e3aac002a080023916620080aa080281f0038cc800c097a9c001e08047fb0085b880244fc0d0007e086fa7b00016c80181f2f7c0042abe0e000761945bc005a08086f50006c0801e417d440098080dd870016c4809608014e3206ff8802e080003b769404812e2e15900012080dd39000ba48004080145903cd448032080b9a7006f20801c103ea8003808008f90426e88004098910004e,
  0xd44980058080007f068bc880200826fc3000d288048080ac7f0007b8801c08002a557726080300800d7904bb4080a40d7f980004080a0330001b0802c08015911e9b48802a080c12b00130c8060145eec016001a15401700954ac059a1287100004317358000caa6a90001e821964000803babc000ca0b694008a08050930053f8802e080135701115480960803491001dd0801410cb68004008001f70a3848801e246ad400560800cbb04d38080040800e4b005958800c08001010135608012080029508002e30162cd0014029ac4002a0e8940008408000670800089070ca9002808092030024d881382abd48000e080de290008248090080ad4500061c809c08003d10617b4806a08016330244b0800e08510df00005c809a4cd220054608647b900014482281a90ac000801d41c00520875973000030804a0800d1f001ef4801008002e70138fc80120812c95001c088032274c340006,
  0xaeb8800200801583053548807c023a9001fa080076d07f51c801e0804f63004c40801208000df080012501a86500401ba5fc008413dfac009e3f510801e6080025701995481ae4d0250024608043bd00f29480140800e210033048048a3d9e401b00800bb702486c801013e1ec0008d585e4000403141c004e034d2800140800283096190803ac951fc003268a878000488edb000080800e8f001360802289913c0078080594500237c804e08029230157508024a7245800480beed8011621a81c0028080765500054c803e080001308004930f5c81010808131950004d08060043df002460825f910001948030570e2c00160800577022ff880606027a80216080006d04529481386447fc000608005ab09afb08032080066598c81c8048080e47100360480760800e871c2870801431553800400801df500085881da197e8c00021a81f0000c,
  0x801aad0c762c80c004998c00d232aea000d8080128f0c567080c608131ed0002f48192264300002c3e7a78002e01f644006e08022210338b0803005605002aa3d6a9400020abed8000c08032c902af2080120d3064002808006c50028ec803e3516d0004c0e91d80036083c059000054801e080003d33aad08026030e14003c081260d0024bc801c0506f4004a08060f50005208076080087102024480482249ac0224080eee1002ec4810ea85000022e026aac004608000f13402d8801e0295a400360571500030038f1000387eb02000340f90d8002a18654c0030080009708002ef10b33d00a22d1740001201a34c001e0803d190014a08012080358f007dc4801a080003b080007104dc094012080336b00ef5480160801237007158803008055f3025d58809c0bb0e0000c080ce150017e8800e2c541400100801bd701ec6c8012,
  0x8001df0104048024125afc00c801ecbc00ac0801b3b00f8f4804e0822e17000168819a080135d122104802a01c820001201c1ec0016081297d00459083c20812b990013fc81f204002800a0129df8002a08006df6ff27c800e0805e130017c88004080042d00405080620824b8d0003d480180800b890b47ac802e042720003c080015d0800287030229003004bfd800ba0800071024474803008018b300177c80320249d0003407fe48002408001f701ad6080320800649004ed4814e080df7300036081143556380032802564000a1cfd4000183babd00014045c58002230c90c0006080c27b003dc8806208006ad060f4c810c057bac00fe1000049ce0e40803a08002b3066e4c8198080033d00533480da0a73cd100000880a0080158f0011888110080001d080059f1448f9004e0823917000934801e081bc730002f080160807bc70004ec80120824f5500012080020813aed0009c4804e08097b1006740805e,
  0x800b3f04c7948042080e43b0049388074080017503faf08090080013308006ad00d6f100f60800e7d0707b482c406229c001208024670049e8801c080033b0062a080d808021c7003c9080fe081f9210003bc800a080022300a020800c08003555cce98804808013450187c8800c0807bf1001da0813a20878c01320824dcf000748810c0806d0d006b708080080014b08002e701b711014aa09de40022080051112a668c07401e2300004080011b080024b02e63900800318e800640c19e0006c0801619077268802608035c30069ec8034aa498400660800d8500bd188002d0dbf400e2080006b1b1200802a08044bf00d2fc801e0801a690123f082d22c155400cc0801b5500120480d809622c004e0802fdd01359880dc080606b00a170800c0800e710013c880366be104002008005d53075dc808a44b8e800040805afd0005d080c6d1d42c003601f788003c083f5f90000608030080010f1a3b80802408005ab44ddc88036084448900015c800c,
  0x1d418006608f7b40026c07cc000520800e57015a2c8014092fcc001608005653f93a8802a08000c107e44480140802b4b0075148024020c7400900fb4c4037e12044800600800a6716485880420b129c0082080159708aa208014ac27b80012080074f0143cc800a08001cd7d6dc080682afd30005808015670369c081d608007d300332c82d00801df9045a2480161bfdf8006c022470004a0800bf50c29bc800403e1e4003c08025810008648024081ac95001b54801a080351d01d7e0802a4e0244002e08001f70281d08038023fc0000a0b74a400240808a0b00030c80543476c4015c08121f7000cb4824608002b30195d8807208009f7001d048056080122b0411e8805a3675940054080ca9f0001c4800c080c5470001cc80344a1894001e081a25d0007508210127050000e0809ca300a4e48022080157d1869f080503645b0004204c94c0058,
  0x2e22a8003a2ca98400980800fad1854c4804c0800b230c77dc800e041900013c2d1fc8003c0801fe7000c9081a640969c03a2080003d0cf0808246489dcc0024782c5400220cb178009235afc40022025500000c83f868001410eac0006a08117a90001a4808011ef34000a08133d3001cf880240801391382230807e4d3424004a11f9000046506a840024080b91d001fa48014142cc400460801a21002b988062037b6400400337a4000604ab3800d409f88000f4085a4e50001c88216401cdc0618080121f003594803e080e695000140800a080003b08000b54f44e5001835b89c0072080021d08002a100d0c90060691d28009201f43c000aa61ee0000208137e700086c8048080028301161480100800aa9001c5c800208013ff01a0a880060802d9d0004f4801e08054b301f3a080360803e5700b9ec802a8a0ce00004,
  0x80247f0017d4807208029a10062f8808a24772c0652080c6350005a0802a4a15c400140a13e4008e0800455008388809218142402e208089d10017e08006032ca40004258444000e080010d7141f080700800dcd049ef0801808096a1005e20800201c214004608002ab38e230800e4920f40028038f9400306817740014080005908000e30ac2a50046d0a0d000240803acd000e5880180800d79001c3880064009bc00320807ba10006c88172080e44900033c806e084278d000248855608001eb080022d039a1501ac031b1c002a0801f4b004450802e080214f0006cc80122255d00038080cfef00682081b40801849000f78801e08000c7080014b0159b50048080033b084c0c800c26e08c001a0800dbd02b52080280800067080007f0375f1006208142b50001dc804c211c4400860804307000508800a101394001e0800a6f03d2a880027d8e940082022290001e03e97c00202b822c001e,
  0x5f1230003c0835a65000088801c0800be10203a080c6d1913c005613cd18000a23d51c0008081351d000634807e02544800460311c4009c08002f500b93480140809f6d004b34802e0809247003fc08032093ddc00129add980046028614001e08002a50e7c9080180800b65011c4080240805761001d58800c08004a9d5d0e0805c081fc19001738802408004eb04b0e080043da5f80008037528012404b600054c0800083080080f01d92900b4080055d03d20082be080024b1e1a0480d407eed40034217b3c003008009350020048044080077301a05480c00409240030080dbc70053fc8054566b9400062942f80004080b0e90003f08014194e780006534b5c000c0802519003a6c80061c259800480a72d800b8d31658001208005170035f48026053728000404206000060846fc003208018eb001270802a080166d0107548030,
  0x80b413003a8480b43694e40028091eac500003c80680856f05000044838a08031ff004b28804e08006851a5fac8040a9038c00442db05400be08139eb002b98802a0800053080016f3b12dd002004688c00b20800fb52cb4a08146081092b00039481720b86b0000c080062f33aab8800c08042dd01a4c08024080094d31cde880680447e800160800565484674806e020020007e08026cb00067c805e0807f3d009258810a08212d50002bc812c81c4b402f8080341300c42c80e40821b1700039c817c10d3ec000a0801ca3001db88078cbfbf8006e5f60d4004259ddb80010080006b0270d880725b10ac00c608000c102f838806c08000df02e680800208085d3007b04801c080207700201c802a3aa010005008019cf033610800a04788c00200b93bc00181437d4003c26036c0052080011b080026b027e71014a07eedc013a08043eb000518829a0c829400d208080db006d1082a0,
  0x80b9f900057c80380801025002674804230a750003c080950900165881a808086b300166880ae08001fd01d364802a08009c77069f8800c0598e0003208037a9011cfc801e0e2c0000120801b4117f1c4804e0ccd400006315fd4001208005cb00bd70801c0800047080006d3255790020080c22f000128802a1a4ea400221a8200002008000c50d8040802a065a14000c3607dc005a0801cb70008e0804c023f28000e080096b02e33c86dc064e24000e080f47f0004e88036081a74700197c809663e780002e13d46c005a0801d1b000ab081fe080332f05f40c805a0815e470000c0800603f35400120804111024570800205a17c00180802fb3002504808a23094800060c8c2c002e0a0260004e025f5c00260800d8b00c418803c03368000660801aa700688c80240c3b740064081684300063c80f202c9c0000a0806b39000834800e03edd0007e,
  0x8003fb00389480020814e0d000a7880649dc1a0000e121fcc00180800d85011e4c801804367c002e0800427005cb8800231def4003a909db0002c08441d900014880600d26c80082081125d0035c4800208005570032f0802a08025cf001064804e64eec000180ffcb0001e084c38700005c80c60ec66802fa57156403b208001191495b08050b91c700012084eb7d0001dc802803e1cc002a08200f5000078808a157464005c18d184001c080154902f43c800c080041b00cd8c801e08000a70159f0809808002a1006a008048d0117000780fb3800054080421f00591880ac080445900e88080320807aa10001cc8022081b72d000d388012081ce40024020cac000c08024b50047f4802c1f5184001c50e1ac00d408006bb305c24813608003a9041c10817c08005db072c3882b65f19e401bc2a3d14000806fe8c004e0e8c180082,
  0x80035f9353b4810801b68c0006088a059000050800408003d1005268804408004bd01f2e0832a080023303ac6c8174080224f001db4802408008ad0302b480841857d4035e30ff1800185147b800020223940064083f57d00003c80680239b400240807115000adc801c080134323c67c800c02001c003210000431a5f908046080021d22d1fc80320869c770000a0800a0801faf00882c8018148e0c004202c9e8008401e330000203f6ac002e0ed03000360ab314100000c806c059dcc0074080108700fcd4804241b30000e408566d1000278803a080090701cd7c827608013f33cc73884500802b13001e18807211aeac00780802113044e14801a08002a5080031300bed10004080595d005748800208001f7021a848018086fea100002c805457acac0072080abf500026880280800d4f23ebd8801489303000460800d810014948002288920011208072c70019ec80ea97b798007e,
  0x8010851348cc810e6e0ca803a01b9a38002c080bbc9000560802e8c400c0018552b6402be02b5a80102056fc400060802a6d0010388032080280d013bbc80060800067080015b0688e90024022ab0003692afdc006c08035ef00f9448046099e40010208017e9001dc480e0138cdc000a080871d00247880080811173000f08805a01bc04007808004a9045b2c80240811a25000734800ac3db78000207fc4c00e808001d30322748396080065b0156a880ea75471c023a08001e700aef080060bbb84004a08001910661108006080184d0a317480a20800d2168e4608006083215500089c807e23097800361e025c00e2084b81d0002b88008080205f0055e8801c080094300bd60801808000ef18c2d0802c036148001e0e85f40108185a34006a09f4c270000188032081e41b00043c800c0818b290018c4800a0800a750037c8803c1e3ed0001e52abd40014,
  0xb2afa0003c08007c301e948806e08025d902d4dc84cc0372540230080c2a700300480700822ed70000fc8072302fd0001e08007eb2bf1048092080144d162f7080060800dfd08ac6480040813951001134800e169dc0006a0800dc95f5ecc80120800445414018800258489c009a02d1b0001a0d430c004201ed48001208af14004c031374009c0814c6500021c80440c3490b000004800a120858005408080d7002be080148bec98001e0329b408280801597001cac8004361e84003c080116901f56c801e1fd73000146bc758010807fd9800c0044b88000c5317a00058080001150faf0802a07cdf4001e5e152000427100040078080aa6b0002dc8006086584f000060800e0805dd700275c80040a128c001a08195bb0018b8800a3f86ac002c082e177000094802e0800259333300803602c274001e080021d0bb2188062,
  0x80086908f280802c08058d5010eb880420c74b400880807663000b0480120e5b90033e52c42c03361d4fe8006408084f1003840801e080170f0a7454800c0801c73000f84805c082303b0005fc8012038650000a080079f008f4c80780807a23000a748024168abc001408058150155448022081bd930001c8801e080f8b30034d4801208063b3000e88802c3012a0003c080d427001f78803c08001eb0075b0800a08008c300563480420800f6700133881fe080004310a5a4808c035d7c009008008bf0869cc81e4080977f00ff548164c368fc00a808009d901bd04805208005f300e9a08014463a18005808004a3163788808c08006410d33f080f00813ecb002bf0812c0517b800d801c43800843caf00001c01e2e80018097cf800080886cbf000028803408023dd000720803cc798a8003e02f77c002e0801ecb00195080f8a2a36000ca41472c002a0800f47002748800c,
  0x666318001e03d28400260818ba70000e080043bd258004208097eb00024c803e0820b4b0005c8815c023fe000400824373000120802a1d9934001e04f7d0009e0849f37000034803a0800119018f60820c0801537009ef8803a08020b91018ec800608006d9016c088098c84c68000c027080001008022b706d8608176c28114017a028780024c1235c800520718a400301d868c000e0c3b4800be0830ac0084037bfc0030080619d006a14804e0801393000f7880180803ae50008888014080265301e1f0804608026c900156c8158022804016203ca7000d8079640001608021b30121ec800808203e70000f480400800f43000ef480b00800a3d05ed24802ebcd7680006067674003c08000830759cc801208000c108007d301ec61005623f05c002e080022d44c5c880128b22f4002aa330e00018a50ed0003c05a858003c,
  0x8e99b1000024807e0802ce1002fd0803008002f503dad0805ab64e040018080010f997f44801208002413117a8801408000252c93e080dc0805623000d98804e14ac5402b4080008b10fd9c805a711fb0005a1135b400220802333001758804208010871a8d9480c00287ac001a832cc00070080004f43d46081700800761001e8081c60802063000714814a0801993000ea08002097e5c001208922730000e8804c080028d0075608056085fc4d000034807c080016f013104806e0803491040b20804601aa3c0006080059f002bc880180800277023f58801808012470010988074080006d043dc081240800ed50dc0c883b006fb78001202b9cc0010030ce4003e041ac8000a25a01c003e1254b8001238979401e01dc91401b6080161b0ffa48802a247e9400d00c7d4c0054125ea40042083e98002a0816e73000a8c804a17317000601ec0d00064,
  0x80a85500043080280801c3d00426080300802359022ec08090363660008c025028009a0800eef06d92c817631c9a801140b2f40005a080ea19002bf4800c08248ff0001cc800a22ede0000c08001671518d8801e080722500105c80c8d86b9c019c4285bc02cc08000470d3b1cc096067e80002a080030508004bd01508d01420377e80012080b65900072c807a6ef9f0002e08009ad01656c8030080410b01e66c804208027530534f0804403e5880094080b8d50001e080ae9b1da4005004433c003a08003d104f350812008014b12b6dd08066080359b06f60c801e08d6bdd00001880200800e5d00797880123098d4002a080049d003b30806c18726800061035ac00e204a5c800aa08029bf01891c837e0813c210012288138080139f01d21880362aaafc000a85dd4801a4cb370000aa089ea1700001c800a36991800260dea4c006008006110bbe748010,
  0x80c9af001b6c85340806571002034801e128070001208003adb0ca84802a081a5f7000318803c08000f1048840803c0886680026025274000c01cacc00760804729006f18800c0800fa700bee0804e0800de516adb480200800bdd0015c480340800ce305802c82a208004cd01587881a80801237004758800208001b7025a148010080018d0800313024a2d00080801edd00755c804208f2bc9000010801208134ef0000c48012088ce800d22b154c00461f1aa8013a086392300007483ba080013900d330800c04bd48001e08111350000dc803c04fccc002a0ebd9000481a1dc0002201b63c00540807d770007ec802a080493d00d08080ba0670d4000c05a66c00060804ccd027b58800c2b8bd000369a3ee4003808000c101ab1c846c0285cc0012113208003c0800053182b80803e0c9eb27000004802e0802897084df8800c0802c87010d10808013ddd0007c0801da50190f88014,
  0x18904c002a080007f0683f8805808001d3028f08802417376000360641dc004834aa6c0030080094d0146dc80de1d701800540808759001620800836a450002401f2b8000a080015d018ffc803e24da38000a129c24015e21fc2800280ceec8001408a607b00005080940804643001ae8813208097c300c75c829a13c770022a080264b005a748006050690008a0800097037e7c800608021b510f430804608000e30800449057c8500189986dc000c07e75c008608e0700006080ac390039bc80360801c33005df88024080bb6d001db0824634711c00c40994a5500000c8048107bec0018094ca400540800ddb0794f4802cc861f4002a09bc95b000008802202a4bc007e0800e3b001ff8802c09edb0000408492b30000d8800c60ff30006e13267400600d807c004e17a48800060801e49002374801c08020270a2e948030,
  0x1398fc0002063e48001e13220c00660246a000304fa9c0000408221110000d880141e5e3000a00801ec5035c1080420802e9d005a3c802004e77c00163c00600072083528b0006e4809207c8e801e00801b910357e8810c08033eb02fa0081f2086740b00003c812008004cd0236ac84982a2274000608006bb0081608008080082100317080060800115242cfc803c039cd40006080020900be00801c192e8800020801d870020bc801608122e70002b8804808000ad165c7880129aaafc0008080006503ec74805405185c00067a27e0003008087c50005c08072085047d000184801008009ef00c14480660806f17000a5080c208113e300040486a2080e91500047880ac0804429002010800e062074001e080064704a43880660803ae50145dc800a01d268006e07853c00dc080017f00a6a48032080017b02c92080522977740014080234500458c80e26a98900032,
  0x800599430250806008016550439f080121c3ce4002808008dd0306e4801e080004f0800281040201006e082d3310006dc806c0767b400300465740022062b68002408000efcfee20807a0800125016ef4805874835c001810c77c001e193ef0000cd49628004a0466b4007008001eb04d184800ccbb2b400420801f9104672880240809581007920844c09ce98009c08009e30a93d082940285c8007208058c700037c800602d6b80028080051b45e9588072083aae100054c807808005f301ef6c80082ac5a40058080004f080063d035fad00da0813e000363d9cf4006a04002000060fccfc00e011629c00042456040012080045d004e48800c0801b3700213080ec080fc97000ce8837c1ad24002420e97440022315a680012080008b04581c801208006d304f5308084080022300d9f8805408000a71cb78080180800fa1001dd080500803bf5004ed08082,
  0x8008590051908012021cfc0098115ea4007609c8d000783448e0000e125d44000a08000250939f0806c093378006e0800fa300b75c80707beb440056100003b6adf50800c01fbf8003a68bfec000e0800ec302336880242339c0005405067800340375900030080016179d730808a080022dd687ec81b208003770309388108089a15100005880d60316a400c6080082703363084be0800355025afc8088bb4f7c002c08008a5173a4480600800dbd194074804014958c00c60800347072c6080621ac1c4005e080d6c70013e0801a03cbcc001e1a72f00036081d5b700119c800408132d9000504800e0c04a00042080adf3000de4800a0ba288001808658870000d88060049ff8000c080003d05ab4080120804a8f00041480140be4ab50000048084080601100dad480f0080337f04d9cc82345f5a0c01aa080028d0184708388080003b08000713c71410068,
  0x8000ef080023902059500fa02a7b0009008000a77afd9082220ced240026080044f8b168080100801475000f60807409fc68000a080051101e2948012a1b2c00054080431f041a18802016bf28001208000fb03be24810201d2900012080203300196c800c4e2ec4001c1fa63400020ca5f8000c0803481019760804208201bf0000c48046080143b2f92b0803808021490eeee083fa0801741002d5482dc08004b123349c801a0aec4000780803a13004d3080180800511011420800a023814002c0800c7304207480d219a590006405b3f801441025400002630364000408086c3000204800e082bc3d0004e880820801df900bab480020465d0000a0801849010ddc804e438720000c08003f10dc96880080800c5b082fb880780801cb703a118804e124d140036080037300464080d2042b0c002e080417b017ac081a607b10401ec08b3edb00004c84320336680034,
  0x8015d71dcfac804a0800c2558e59080340800fef154098805a0800f47069504801e08146a50005e88006080b141003f8480080801223067c34800a5ddea8000664e95400180a6d34002a08004255708288012080521b0003b4808c08018eb006f1c806a40aaa800066f345c00720590e80068048d18000a47d0e400540847fd5000174823028492c002e080634100231080240de7f8002c490370000a0801c3d00081c805c080277f02716480160efc2802ae0800d0103422c80340f6324004a080094f37e040816c0202f80014080091d00a34080421f8a04004c18a3bc015608016190012d88006080a1fb00a764803c080a111000f6c80e008005930cfa7c801e0800f6700d738804646f3bc006e0816df30026f080c0080008b043f70806c080303b0006888052080496900caec81bc080029508005a701173d0014368104001610000350c57d881100805f5d0002988046080261500089480bc,
  0x8018b3001f2c800e0800e7100cf98801e0b8f0e3000004806c08001af6ca12c802401e5ec00fc084495f000244804008837d3000054801e080005302dee8801804fe18003603df7400246dea74021e0800265006a18813608eecc032c0d0a6c000c10f84400880401dc005408001c108002a10162e500080904c75000044813c7e108c0072080375d022d288098080810d012c38801008007f70024188026090ba400340a3764005012a64c00160802a4f0020e88038080232f002528802205628c000c574cec00120803d91001f0880b008001a304f6888024142ab00022080038f0114848002080f7d3000118800c02d13000be05022c0038028594031c080110b00c8ac8026ae2000005a1e56b4002408000ad03ed4480184f288c001e302f68025e0805c8900c9c48258089b2400ae0829dd10000b08102040bdc007608072a300b820801e,
  0x9c18fc00060393000012250d1c000c08009d9011f94800c08152030000cc803e94faf0000a08313150003b4807808024af018ce4801851d0bc002a0815593000168801213e50400547d24dc004e080a72d004ec08212080091d006004801eaeea20005801bab000560800df300118c802e08032cb012d6880861e2f0c001c3c84b4003008000470457a48026084841900005880820801faf024dbc80200c98ec000a081d2cf0001e080ea08004a900392480303410f4003c0804061001ca4808c430ff40082bc938800780800577208f08806e02477c00761685a0007208005db08786481e848f13c01908db1b40278930bb4003608006cd0059f080400807ba1000b7080080801a211014e0800a1f92e4006c088b42300009c816a85e260009408011394fda788060032658002c2a3b20006a08001390800265011ab5000608002b30387c0801e,
  0x8018b3049c70803008001bb01d93085a00802975006430800a03ea3c00080243ec001c089f9c1000024803608130c1000558800c080087104eab0805609df04100001480180328b40010080006b0d4c4c801e08d4665000078800c238f800062081c33900008c80b254ac0800ba08007b5008e14842e03f668007801f288000408007cd028770800c1e6108000c080179508cee0800608002f505e224805a080b087008e2080842d3c78003208017411d2acc801208000b301abf080280800d2b3ef04080ec04263801260801acf00286c81aa020c9800240800049030700802a080080f86b844801002aec400363e69a000447510e800f00800e95005d98804603627c00020921c8001008002ef022098802ac54f54000c39e5140026036650001c085a0f10000d8803c08000e921b460804241c91c05727428580186285194000a3636180006,
  0x8cee0d00001c80122979a00238a005f0000c0800853b985d880200807879001ca8805804b6a803fe04330401440c169d1000004801608038e3039a08800e08038cf0008a4801e080a41d002b608090080e54b00058080a20811ecd00143c80e40d868c007c080283d001d94800c0800641003abc80180800407a00d1c801808001af21ff248014080296900a31c803004310c00701047b40042507078000c08003471cc5008090080008308000d305796100780800eef07b03080e608001f300b4d4834c0292a4030698e380005c1171a8000a080232f043f14801e08005d1467ef880a40801aa7003a10802a08000a3078f14802808001f3992ab480201e4ebc0006080b8c10031c0800c080114500179880280813c990008e8802611500c006a34eeb802b208087a900110480082afba400061154a8005a01e454003c080224f004a2c802839804c00980801afb01354c811a200000d3823288084,
  0xaae1f40150086d1ab0001a480a8080653f00116480380807a0f002d2c80360800ae50ddb1082b2080572300078481680bd7c950000048010082dc4001a020b4800220800ac10787a4808a0804d650032108134783458008206ca5c005408016eb04afac805a080052f006618801408daed3000040802208008cb8ff76c807208119e7000198808c03650001f6067044005008020470daa748024048274007208044fb01a648802e08000c1080028708cb2d002a01fea8000c28f380006039a44000440800aed5878b8800a0801d23005dcc811c03a85c002e0907059000030822a08069e50058cc82b097b9cc002a83473800bc1270f0000a080079d3b9034800e081dcb1000260802e08000610f33cc806c06d22401ec22e084003e7d6f780034080036d08004b1009931006208076b5000724800c139fc4007e0beac800186c6ba800280241c8003808008270d04f88072,
  0x8003d10046bc8038024e440016d5b448000e08002d711fec4800a080115f02dc48800e2ad2ec00063c5d10002806fba00018088f4bb000030802408028d90182e880800800fd9007778800608a9f5500002c8046019950005c06579800288620680086d33bac002e081b3ad001c2080f80803fad000b50806408133e7000c7880e02fa7e8007008097cd0005e8803c08022730008108108d642800050080074f03c22080722ce30c0184159924001e08007eb63a3f883b60800c6100bcd4801c5735ac000638d3480018993c7800ae82f4f401e808f9c050000148028958f44002c0800fa301853c801808041bf0260b480700e5704002c0801ead0702148010087aab300003c807a01e8a800127631bc003a0811fdd002e50815801d440010208006d3005dac8028019f8c002a080c8ed0001c880480271f8003208a4b8d0000348064,
  0x81babd0000c4804c08026dd000abc80303159e400980845d610000ac80a802b3fc009435046c023c080103d003a3c837008003290690fc819a08003a1008e60804c1419480014081d9e10003a0803c0801ee302c848805e01bcb400243452dc000208d220002216476c001a1000025788908801e426904001834edb40022080127300394880200804061001888802aabbd74001c100042700387c801201e7980038080623b0003b88042023a1400a8080bacb0006d4809c08002390434e48076080c6b3002160804208009d90019ec80d20800053530898806602c04c002a078c78000c473640004e3334a4000608023e300cee880ec107ec00006025fe400284bcd8c0716080f941000368820e6c4b84003c617a240018080891100147c80362bf848000208006cd4b97f480180800a13098a5c804002eb0c000e073ef8000a,
  0x803bc300328080280445b0001e070794003e08272a7000238801c080040f005c40801e08376c0030230ab4000ebb5868005a141454007e67158800700310c8007808002511f6f688038033ed8000608291c002408010fd001d24804e08001f30f0f38800c08009250c0490801810cae000c608015b5026b3480c608003770547b88028080ee190001688032081a0c50011e48058075c6c006896cd4c0030100003b11f6d480540474c4001e11249000107f93b0006c2b4c28012e0803f0d00042481d808027e30007ec81c408433fd0000f481960da3b8002a0260f400920785200124052c38001408082bd0007308072080010701c7a48046202440002608001cd00886480607517cc004c0e11ec0078080150b00f93c800608001750139208048081016b002e50803208128bf000134805a11dff800760242ac0080,
  0x802a89000b10800808219b500112080960e9f8c006a0380a0003203157c00ae495d6000b20804e5300111c8242081bd0d0000b881300801f7500a9c88026080faed000b54801c08be2a1000024801e080061100a5d880384f59b8009a08000e3024564803e08028610005c8809a6cb3ac024c5e67ac00320a4d6b5000008805a08048e500181c80160803275000c1880240800455019aa080800397a0000c08013c300197880040474c001ca0e2a14002aa8b1880082071484002497bef40002081868005a0826c9300069480604fd6440286399b280210075d680002081e9df00019c807202888000400800377039000804e080503500038480140b395c00900234ac00240ee4e4000a08005d50030c080e00f440000220357fc000c08d14dd00003c802c42ed14006a080002b0800035059e9902ac08002930800737008ee1032605ba54002a,
  0x16627c00c00800f25009344830a0828b7d000d50801408003590083a8800a0253d400200802fc308c014801e08059f300048880900802f4500339880be0804d59001df480e40800067080009d0233650092080319f0049d080d8311e40005808014e700f330829c080c7750003e88046088d4c000208001850581688028122178008a0800eed07ce0c80124893c0002a080006b08001a350baf500a4088d540040081b6470000e48006080091d0062b8807401cd9000121f49140016080009508001cf30156100b4080010704d5f8805a08004e11b399c80b602a218008a5b41f400540800eef004ce4810201e00800e8804df8020c5c18b000220803c110003e481980800709200cc48084082832d000a5c813206cf90039c16cd8800d403811000060803605053f84800c88607c00340800c6d053c1c80140849dab00022c801c080015d080023907557d0002456d00001008017b900b9a0800e76eee4000a,
  0x516cc00140801fbb003dac8016321d380078ae6bb80014049ac0001608000590621cc8062089cb0000a080160f02be6c80b4080247f0335f4805401d0f4007e080047f63141080020802c9f05dbe48198080074f030b7482b00801a930bae048014080df0900022c807006fedc002c080155f00b29c8076039450012e0453a400180d79d40054080bdef0043c4801208002d70dd018801c0802c93030e408018080ddcf006330807801b06000787971f000320801b23001eac83fa081fd99000078803c08006f700a6e080260202cc000a14928000d8085486f000030805008007db002450807c01ad4805000587480040080149f01cf08800801b1e800168e761c004209f11310000188014080b963001df0800a095a3c00062a1050003008046cf0371d0803008026ad001950800c047e6800140806d31003eb0804202054c002408024dd0bb7b48090,
  0xb353000060800a7f7271a480360b355800d208001910121f480d00801b4f01b594812c08011ab09d04482120ee4a8000c01a320003c08011270255b8800a080486d0006e480f0359b14006e0c377803f008033fd0101088180083c7a50000e88004104c1000142547f800540b27e00012934b1c000408001510cbe5c80301798bc004809959a900000c803879417c009a082e0cd000420800e0801ab900176c80180882f2100001c80580800e5906122480360cfb28001205b4c4007808004cd00c5dc80423709e000540800aab15973880e60807d3f0179fc83e408000df0cb77c80fa0800f0d0056d080240c9ee80018083b5fd0002e880b608031c3013b1480760800a63c1d2e0800c323ef8003c080010f08bdd0805408000c55a8a18808c081950009a447b6400c008011d100594c805a06772800860828da10003bc803c09443b300001c803a0800e9b034a108042,
  0x80102b01a12080c6b5a7ac0048080059f3ade0c838e080122906ade880980e49e800ea515b4c00d85a819401f20800683014350804c7dfda800380801223000ef8804e0800581aedcac80c40241d400720800551084480800c1e0408001208046d3001614804208001c907bb40804a038fe401243165fc000e021d580064080003d08001c12f3401000c080102100a1b8800e5169dc0040782d6c00320809af700443880343ce880005408003014f75c880620970ac700001c80ee080003b0ad4a8808c080005315b8a0840e06211401920803d3f057760801c0e0ec800cc0807195006ed080a80841eeb0003c0802605472400240a08ec000a0801c5500bf8880e0add77800160800977095664800e0868e0d000070801008000df7604d08036217b9c0072488e20000cc6a188001818778800680808c8f002138804805aa28007c340b000008,
  0x8016f700bdf0801e08f49c00d20a3fb0009608202930004a480740800511016e4c8028080d8fb001e54826c0886f4008e08087f700151882fc8167c0016c084b1d500010880862f7334006a08003fd03d6688054759f6000260d2d84003a080022d080030502ee610002035264003c0800851008ad4805e0800f59001ae880120804e7900c264801a0801237000dd080cc080dc27003388801c08002e303e940800256a8b40024080099b001fac801608005999734e880144a9de0007c0802b4f055c988468080358d0004c8801e8071bc0026080045d02d7d0800a04967400321366b8001e0800d2d00710c802a08008ad001e88807e584ccc0096080e5370041e080f601ac2c03762e64b800d2ab3aec002a082a0a70009f08014141278001e5a4ab4001c08000df078c6c801e08104090011588014483910003a080298f01d2ec803c0802903029ab480b40800407b88024800e,
  0x807d1d0013b0802c081c58500009880ee08022b701ef84807408125db001724802a03fca0004008065a50007e0802c1553f803a80b42780366080b795005c2c80240553840016080084102fef88006235f2c002c08047bf01317480280800b51031d7c804208010910674408084080018508002a104f0390036080512300663c80500e2abc001c080013303a35c801a087f51300004080c4080033d0358c88096080050947bcd480680800355089704800c8823a40186093621d000028813008023f9007488809c080927d003480803e6db54400e80bc48401080b400c048e1e0ae800cc793ed0001e0824ecb0002fc80040dc7c400b4082c4fb000054800c383fdc0056780a00001808007f7b8ca30800402a888000c080144d14e290800e02113c0012035d1000640a21c8000c08003350ef850809e06bf0c00245faa0c005e0800665002eb080aa0801763002d948046,
  0x16ed0400280803a7900060c8006080018d03f9f08042080591b015114803201d458000a099034b00000c8006044c2800120802d9d01eccc80782f910c0038080c96b00047c80b2026ee00084d4bd5800ba17c58c000835dd3c00180800b891fdbe48048099d34005a5f3aa00030080181d012940801c08004a919a898802a080118d02c67c80320808d0d000350802808015cd062a00800c05c29800120708fc001e0ceda800ce4a5924071e2c1a5000440802da10700d8801e081557d000ac4800c08a13990000648012027b30003c0810655000f688016595c2c008605d500003a0800e75010a1c80060800f4300558080380d4330001c47fb68000603a98c001a0813b2b0012b880400407e80002a0346c00360807a1b00dbc88030aad5f8002a080185502197480425bfe50004008006fb823d70806213a6ec00ee,
  0x800e950078e4804e08011690014a080c018dfe0001408089510086a8801208004550042f480ac02d72c003e0800e6b01f8408072080017b27e01480420803a51015208801211b2a4007e0800cbb1dc3488180070e980118d869d800264bdad4003a08009e3008dd8801e46b084001a08034570019a88010082728300007880c8029ab8012a083c1390000548042245970006c03238800300626880032080b4e50005b4804e0dc5980136081ee5700033c826c0300dc00060802f510008c8804e0fb8f4007e08003d700d730803408000a3a01928802c08000b508001c1017ab1000a080a4d10014ac803808032a7087eec80343f2bbc000608000fb19c908803c0800dab3b1300802a0fe4fc00080803703003fc4800608018df002ef08118080963b004e6080780832b00056080247900148c8126a717d800d602d33c002a08010af140d4880201b3b0804d4080e53f0004d08252,
  0x801f9704823c80100800a6f057654807a08011d101bfd0800408bd77900001880c80fdec8003c037ae0001013380000a8a278f0000e0b9aac002a080128f056e408036171e3c006608096fd0019288030080010d0122a880f60cdbdc01cc2e4cac02e40800e8701b2d4807e0800d790051e0807808005cb01cbb080d201ef8c005222e76800241dd060007408008e102c1088010046ed8002c08001bb03c380804e080164f0011fc803a02d87000680815ddf0002e080e408a781300005880f00801f0106a2b880a00dcd280006080358101d9c4804201c5d800060800c8315758480320804ccd011828804608000891415048252512a1800304873c8001e0b51dc00201010a400040374f40006081c4450006a880080803ebd0010d8811a080251902acdc801e99a8f800d01491a8002602aa9402ce080074f00273081e620634c00e4,
  0x849e010000ec805e08009252bdd9080b00800c73002fb08006080dbad0001048094080013759e7ac814c0800bf5011fe482bc3128c400124ff6680038080109301e3388036080d2c70003a4800423e74c0096059118001e0800083080076102f25d001a085033f00008884c809f248004e0800a9700d304804005679c00180806fd30052a48042047238003208043bd02929480040800ab50018e4803e060040005401e638000406e430000c08006fb009c1880321cfc64001c0803d2d005b5c8020ab769c00b40801bd90479b48048080737f00bc6c80be3f0ac8002008003b30371c8808208008bd02d1bc804208010e71d95208012080016f00d0bc80e661d8f0026e08019790083f484f882f77c006208003fd3afa20809008057c502b240803a080166f0f8d84800c0801db70b59ec80060810337001518800833b018000a080114500d98c800c654744002c080015b6d4d4c809a0ef5e0000e,
  0x4872002a8080b449000d908070080064915b670801402e0b80070080325d03d2a880120805c7d009eac805485782c008c08007db1baa7480240a79cc003403ae0c007408003a9006d34800c4630fc000a08000470b3c40801e082c0230001a4804a0822700036d86b2c006a0804789000390803c083434900073880c6080d48900228c824008e02c002c08000ef01ffdc801c080be09000f3c80320802acd0818a880a008023030057a8808c08005f30060e0800a080020b200db4802008024fb008ce48024080a2d10004b4801e01aa380028080122b074328800e08e46a900001c801cc967ec002a08002dd0052b080bc5960c8001208010850374cc8018084000300052c800637ce8800700820bc1000078802c0802881006200800605710c00186e9a4400541000151018764802a174d2800666dfd24006608b5d000300550100066067594003008731cf000094800c,
  0x8003050466c881800800101199f68837808000c70855488020083998f000098800c083b63f0000708006080033d0270c480360800649002d88804c01d2e0003008195ef0017408056b9ce9401a40808a6d0047fc801e7e3c700024080064d1aaa18812a2be6e401a65a9998000a104334001e117588005ab64e6401701480240006080685d011708800a080017f94103480540802753007824805c080071f086a4c804608d36d9000078806208006bb027adc80400837f130001bc80fc087629700009c803221d8f8008a0802831004e14804e08010a300908880fa08001cf02961c8212243d30009002b130016808003cb004de080e406fe9800100800bf5147c488006080045d0179f480240819bfb000c6c80cc0c9bc40068086be150000a480162924d0003603b6340032032440002408009e307d938802a337654002e1d8e4800242b4e80010408000b33cd768816c,
  0x3cac0001c080044900d278801e08000a708001f70afdad000e080045d67da70813025d6d0000e0c10e400703c8ab400140803f6500493c803c0b80ac0042080031d00f9b0800c0801d890179c8802a080602301a5348030aba8bc000c0cee1c001808158ed000914804208000f108001df0e3bd9005a08005cf0c70dc80127b614000ee2191d40084080232700107480200667b40064033ccc0108080022d080083f0072e500320800b150b73a080900e054001a4080044f15ba28842a15a7c4002009ff79f000014802206a3e0001408029230054688046082fc5d00069c80320800b93001738805a080035b00a724805a9a2fa0001eb73e24003608005ad0029a8801608116410029f4809832bdd4002808005150676148030080033501647c805a08001fd354a08816238d71401b20815d9d0000b080d613b15c005a161df0001492a908001c02dc300026a06f840046,
  0x52450002208001cd00ac7480300f9b640002386c68001c08000b5022470802a04f74c00420800907b684588090080089f02a6a8800c0c4da0004e080011901bf0c80141da3dc01e608002230099508216521c7400282057dc021c08003e5080042500bdb5004e08002571a8ec0806c2b357800024a3abc0054080d5fb00070c80247e83bc007849186c01020821361000080807008050d50023a0806810025001200817acd0011908066080009509286c81120c41a0001808001b100c390800c081314d0000d8801e01c134000e2c9900003414dc78009008015c11ae6088092080024b0d1bdc80040609840464080007f08000e5078ebd017806d65c00d80802897045bdc80ae0cd63800380823bcf0011f88076080045500a164801820ac0c005c0804061001384800a0ec670000e0807f13008224801805fb9c008e501dc8001abf4ab4002a,
  0x804d8d000580801e080275f00a1e481080bcb5fd00000482b80800c4102d0ac81cc0307d4003822c054003a080067f0c3af8803e080b281000154807647f76000aa0800683225e748028425cc4006008151c00380ee37c001c109c5c00b608008c327aee88046bacf0c00720835a6d00013880240800da33336f08030d5fd500014082361500006882ca01f20401660805c6f012228805a381c9c000e02624800360653a400460800a8b297000801a06ed1400226e2758002415ccc0001485250802ee27082c02b85299dc003a08002511b3a6880900de498004401d650001e08001bb0dd6bc803408111e9000aec8012024c48006c87ae3000662320bc0072021c6000aa140b0c00ea1aeeb801d80e2e780012080143b00bafc805408273af00069c80240800449da3ba4800208004250036108030,
  0x25160008841f010006c08007ed0345d8804e03447c00320bfba800661256a4003a2cedb8000e0800f5b0c57a48094080095500f3b4809e08008cb00354880b20528fc01040802291002ee482e60809bc50003c08180081e1ed0000c080c80805803001fd0824a08000b308004d5049ee5002c0793b4001e0824f2b0000888018084236b000188800a08000ef32e5b4800608004c719b678807ec4c2b400020b53d4100000880e83e2758000808012b30029f8807e08468cd0000348024b8ad74014e0aa83800fe080033703c29c800a0800bc3015e58802a08044c9008dfc805608005fb53018880720800751003cec809a01a7f0030208002ef04250c802e0800071d48770801402de7800301a61c800c40818b270024608042080b73500ab6c8056041c300034a57338001208000bf1d624480d2080003b120c00811697d20c0028039edc00480220ec006e10fce800cc,
  0x85b0c000020805b250007b4805e08001f71f11008020080edf700014080a20548ec00f6080010f7fd71080ea01fb64000c089a040022086a4cb000060800603c2ac003c06cb64004408011fb3f8f2482b0080004903fad4800208122d5000290804e179ddc000a080064711184080844be95800fc080220f0075c081a42ed0b80252080008320ef5c801e0811197000228805c20000076504a0c0120e9ddc00280800f310193a4802a0802b7b00f348802009bb8430000088012080296f001f0480d209425000ac250f680014080091d2022d080a8080247f000dc08078082c58700023080300808b09009ad08004080130d001e188038081621100120880820806ca900024c82ea0800a7b00a5e0801008000251000035159001009e0825dc900088c80ca080042d2c9070820616f2040064024ad4000208024850006688030022cd80048080509f0007a880ac08002935a6870800808016d3029e0080160a22f4001a,
  0x80629b000870804408079cd0026f88126038954003a08388cf000258800e080123702e96c8004c9cdec002c080aa3b0048c480100801d9501e1bc802a08005cf006108806c04f8600024080160f22d1a8802c0800053080035504ea0100280805d5b002190802a2c7c84008008004930e86cc80820436f80060080071f564df8800608015f706c53480360808a49007aa080301bd7400002080a6030021a48022080259f04d4d880180401b8006c02e3b000a4080f4850012b8812c09682db00001083880800c9d01ecc0802a0818ead002634800c0819021000144802a0801ab90d5900802636e5b4005a0803749023800807608027e3015edc800c022d64000608d4b000248e9968013a173e6c02e60800f5301ff68800c082d20b0001508080082e1a10005508016080768b011b7480080eade40028080109d16326c804a02cb90011e59ce8c000208000c701913080b40313d800249b00c00040,
  0x155cc4002a086e68f000078806601a1cc00740855ccd000044804caaa2ac001a08000e908d478801e0e629400222a6168005408000ef03477080e008023bf01eef0800a01c47c00ce09d5a000f4080603700b118808c0800c5b00706080881268700246026e44000c1f023c005c0525d4004c0f14dc050a4df238009e38e6fc00060837cf9000100803624ac6c00220806e77000270807e030ef4001a0825c4b000a6080360661b4003c11997400161d67300030047bb000f6080102b02a83480620802d1d02a700801e7fb5240010340aac00147e2f540024080059500c0f48018080015b08002e30242b5002a1da470007608003d7004f4480c207e640004ea15a2c001e080059338718880b20f15fc00061a7108004a14049401da2a5b300462080169f000a9480ba0878980064,
  0x8017ff01ddd8801453f330002e083cc4006e05b348004c08024b5000b4080129dcb84000e080010724fe8080160804c7f007014804e7ffc68002008023dd0040588010080871f000f78802c0806857001600803608002830800445012e8d013207bfb0030a2fe86c01fa54ed8801c8053378007c08004cf0044a080721c20e4001a5f4b48000c0800fa761bd908028080016f3ab4208050080066500b1808058071f10002ada66dc00980c1995f000004801008060530027b480ce9c4b10004c05a5280002080092b00e3cc80161213c8003608035a100b3348018080059908d9548008080079d002b348022081bfd90019f8802424f090001e02f81400ea08000970220808044ad93f8010e081c58300047c85625f16a800a402ccf00010080050900c0308048100003b5e7be0c024040ae8002a0a38cc00aa044cf000480f76a0006a,
  0x80b8670016c8806e171a34003a3f72a800360800f4f51ca7480060800f4301bb708030080232700bc10804803eb20002c08097d9000d1880600800493027628818a0828ca900033c83380800b9b021bcc80469d6c6803fc31a700006e041e0c007c0800d790df92c806079734c0024080116903138c800e0562180016313224001e08000e3012de080485ed2500002325d2c005a353998001208007270020ec803c0802d1f005204802809ff84001a08000e516af98801e08001a500aed4800c080050300f58c80040805aa30104048006085fe250000f0811c0803dc9016f4880600800565598418804616b2640080080ddab0022e4824a080085d68fbf882de08001cf12787481d81ac82c023c0c343c001e08019451b7898800a0800595d07ea480c8af92ac0010027e94001a01b4a00076617c94001a045f80000a0af86c0036ba42000024,
  0x6da10000c469f9800080801d4b00f578809454c7e0000e0801e2502ae0c806a4493d00140080120d0022d084c80808105000c2082f401ed780028792078001808071ef004d288078030dc800065b34c4001802811c0020083e50700007c801808026270c3c04800a08005930800949002f29010e4b944400c264dd58002a047bc4001087f7bc00080a450c0066069028000a080121d0a599c801e0803dc100610880ea2b047c021202b270025c0812689000b88828a3e9fe401b40800d2d31f02c802607dc50002a507dfc001219f32800a008004eb04a2f880ba40728c001e0808d41004ae880360245dc000c080037100ab9c801a080f877001130800408036bb004968800e080043f022124813808002dd066364800a08027b909dff880209c5f98002e93d1340020080158f00759480ae01ff300006080204d0112c48016,
  0x80904100286080280fe370002a080371b000c24803c0828def00015c800608000c70836588002080aceb00b3a48118c56e8c0002032c00000408001eb485928802c0801dc5000fe0800c080316d00c658807202eed4000c53463400180800b290067cc80b405fc9c0076c73ab8000c080214100a8f0806016afd000de080055105f2ec81e0080007f01f5e4803c0802fd105c2d4850c16ebd400124a9f00008a084132900026c800c080065501053480420285d000820800b93001bcc803c0802983055e84802008b1451000014801608046d5007d88802408005c9019020801a080100f007034804c08013bb023c1c80aa021700001e0c4d74001c08003a900e364803e375eb000760800f0b216d74800cac8e4c000e0801115001e10804e08002cf851a0480160800a3102b39880801c15a8004c0803551005250800e4d749c008831efe400b6080782b0002f88016117c84004e,
  0x800fd3012b94804a08018d70378e080100800f25002340804a0ee414000a57841800a208d3240036080032b0175c8800602010c003208015d7003fe880120932d4001e080926b000368800c0e9c00000a0751d4002c04138c00880800f310079a4819208004ff003360802068c6e0009008160a9000e0081140a64a7900000883240801c73022c3080ea6c3fd40024545dc4002402742400221174c80084020ee0000c01e5b8003e08057a901790c8042255e68004e17705c00600800b891b262480720806d9900230880460800ce5004e9c808408006ad009eac806e080010702bfe880160314dc006c0804f6d007e5480140800f6702867c801c080134301989c8006d8a3c8004e08002e302094c81e0080adf900027c83e608002e30800371014c810108080010f018190806a0800581003b4c80140b917c005408001cd080038f008dd500a008c65bd00008480f608001016a69e08020,
  0xfb460006008415430005a080980bdcb0003008000890228d0802208020e300084c80083896ec006608004b101bd30802e186294008419d184001227e868003242861400280800e35321b1c804a06dc600018080079d16ce5080de0803659000c9480705271fc01d45a23dc00a208089ef0015a880f008004a9005ce8801a0e5d1400ae10b80802ec0810957003de081a6080003b08245c8070080018d080047f00a7ad005019504c0004b35ecc0014081208b00070c80661671280004080059314ba70806208eccc900001c803408051790002c48018080035550aedc803c0818daf00009c80500e5d8c00460229b000982440a0005a02ed24010c01c8e4004808001eb2fc6dc80140a0a3c002202a618000e535e6400a20232a80094080042d195cf0844619f3dc0078080675b0006bc8118031e9c012c253fd4000c,
  0x10efa800240805d13001140802408003cb080041b00ae4900540800e21076cb081322a91740026022de001000804ed10025e081b00801ab1008340818e08019c7207d5480fa08003ad0043b0801808013ed080a0080c85acdd000160865b1300006c80120800043d6a220c0c8080a88f0025f0802a021cac00940803c65007bb4802604f0880066092b43b00001c804617fd30023c080443f0105c880cc021c2000a20801459028294801e08009ad53836080640804bbb03a548802a080285d07a94c80300a0bcc02420800d4f06caa081aa2bb184012018124c005a0802ac507319880460d60d40006d4c7000002081c46f00008c80d608199e5000270800608002390800259011cc50012257fa000560804bb5007264801009decc00144efebc005808001150350dc8006080575f0009908038080045d031100803c080c88d0003e880ac0800125080014b0307b1033c080007f020f58807a02efe400d8032e7c033a,
  0x800d690015cc8012019f20002006cf20000402fb08004208000ef188f1cc0200955b6f000034813c08039bf055e5482be08000c10135608282081270d000d2c806e0235c00096d2bca4003a080017f0320a080447a44e8000c08001af7a2600801ecd9e340028089be2500003c802a318a2000483e3850004a0ec3b4001e08003137a2540800c1a6738001e080022d0068ec800a0801f4b0016f88002164a74001208000ad03bab0805e47f454004a0802e3f00d420802a0900f9d000014804607ad00003e08069e300039482dc0812f1700022480e408002090800265007ba5004e0800257011288801e080007f10142c804608003c70ee02080360800293248a8480a8082674f00039c80660800e5900d4e88092080026901688c8040dae20c00e60add3801c8080467b001838804e081fedf000c2c80280804e850023ac804808003290825b4806e1ba9400072023a5c00cc0801eef000bd4805e,
  0x8006492704ac802a0800a6f070e3880c4080007f04788080602d3240008c0c9b7800c608003b3292a2c844a080074f004f8880280800c5f003228800c0800bb9029ca08008160b7000120800e4b57f524804c08130b70001d480680800a31af8ed48054080723b0015ec8006aa4a90019208000ef15744480589d4ab4000208000c758dd888058084782d000048800602535c00240a2954005a08000f108002330288c102643f427801040b80300006080538f0005548040028d64007e08016090010f880367dc1e4000cafab5c0044080016102657c819c168c8402480800ec30c854c802e0421c8004408033fd041390804608005093b6a0c80420800abd417360808c2b4078014e080074b004b0c8032080009d111d48800c78293000940802221004ea8809e08ad04001813b4cc002e10000257b3900800e08001cd4d3d4c82b602f1d800aa8e6ae4001010dbd40060,
  0x800053080017f3dc89d0072cea1c800200a25f800344005c000080807d63002f30801c08023f300385880e0080732b004e6880ee08001bb074e1480ae0805b0f00318082ee39f63c00320802e0709184080060800509bc479c80900810ec1000a9c821a080e9830049e0805c0804bcb004558801208008412df044800c285074007217a78800f0027758003c01ba1000700800377172f50801808025ab005220800608e1f8900003c801e08005779aec78801e082b541000a1480540800b3f016d9480f80832cb100046c8028041a8400120220b000a41b768800420c85b403de0901aa7000028807c0808f99002b50800608040eb00dc8c805a1021b00020080179b00139080a2d7472401960802e3306fea0824608b2ab3000024803801e36400600802f09035b34807c01ec84001a025df8001e097c6cf00001c80040a5efe300000c809c081d4b90009548006080207d08f610802a08d866d0000248080,
  0x80029373e0f8801e020e4c00940801ead002f9480e01f522c02920811aef00015084341e0508008203a89c002c0c658dd000004802a08d7887000058800a01b414000606196800082a8ae800720bf92c001e955c4800160803e330487bc801a08008f502307880541c2ee0000a08022db00066c801808028bd03275481ee080378d00220080e855761000360c17f4005a0802ba5031e9080500934d0005208db7ab00003c8066080d4a5000900802008022090433c080300800529039fa080160341f401c8080068500675c809608002ab00b0b8847c08014a1004480805e93681c00380808acb00844c800c080062306c494802a07bfb8000a09b97c001a082d2a100016080be08013f32c468480b6080137b0313a8807642bd5400780805777005bbc80740804db1000b84804608005950a7598800608000ef07b714806208000fb1a3608802a086959900006480540d02340028,
  0x8003fb00dc7c804c03f3fc008c0812d25003554800608001190c8cc080281af0d0002c0d0e9800a60800761034584802436b49c001e059f880048080015b00a8a8801e080187101a13c80126908e800f2080e22d001c94807e0800977002d08804808729d1000028803a59e4640068081387f0013ac804e0805035014fc881a80800dff001db880a425fa90047808000c708002f5068a0100f80800287ba5ef0800405dfd8002465ff400008ab22700010328bf00054198648003c08012b93ecc108006080044f065a6c807255338000480800e75012750800c064ba800560fd12c004608003d10c11a0800208007792640bc8028047e1400440864a7100002c8054d9a89c003a0786180090080422900451880560870e5500006480180800a570f5204802808033b9002afc801a8f7488007c08006b900603080a408025e10088a880ac0800f7f006bd0803004d1f0002c,
  0x6fd04c033c08068390032bc800a0227e800360386c4001e0800283024030801e02708400240800397011a3c803c01c71c00065d44e800180801ca500b95880600803cf102c418805a09ac5f100000c80260802c2f0009f8801c02db4000180801471012ff0802c083d24900018880360800b23001564806a600258022a08002f502ee348030081aa070000dc808a3466f000100ce610001803b460007e2a16d400240801bd9001b6c80200800c61004034804808a9ec05b8030e84000a08001e700e6b8801a161dd4004c4abadc005a07d2f8000808000710320f880406b1a08000c080107901eba0803602e3440014082313d00022c8004056b5c021c080030512792c80440806bdb00242c825c0800959002994800696348000020807115000e0c8030056dc40054080819d005494802408034bb003e44802867c3d4012e08c7ae300008081c2,
  0x800463014f8080880800e590159308066080a39f009ccc817c05a9ec00a8081c14b001454807c03c02400140564bc000a0802851039258802a080107322d16c80e4080042d0240fc83bc3799f4012c080f07100029c80fa081245b002a18800c0395d000020c0a7b9000004801c08000bf04d1fc808a02d8a0000ed0e28c006625d518010225ac5400060801c19001ac8802805ee78001e4bc18c000e0650c00094080016100ab1880361ffc44003208243af000148805abc13f400c401cfd402060800c3112f800818a04a2bc003c080010708001a3175e8501160800011272608803c938d7002e20804e9b01085c8028599c7c00d81de134004208000c19a76588026059b0400060804b590037d08028644b20001e2c68ec000e35448800240800175082040809a08028970b16e4800208006850b94388040094ab8007e084173b00003c81f4,
  0x8118270032c4804a080109d001da8801c080033b00c030801e080359b08244c801e0800aa90244c880ea080194903bd3c807208034d30008408074059e18032a02275c01de080184d01705880500a0c88015434d100003c080001308001a515e86900ce06b1140016080001f080011927ccc1019a03f214005206ac08003808177e90002c8801008017f503c6a880268a377c002e0827b3f000150800c08000a708002bd016e19002a080118100ed0c80800801cb5013a74805a9ddff00130080eb01002190802408063d90029b880120c63fc004a08040eb012f10800c0802a89000aa8804202d62c00cc0847d6b00004c81f0080014b02e5cc811a080019100f8b880de080164f00717c814a08003713a861880320801d7d00d75c803608000a31ce568802a0804ded0049fc80760805a110164e8804808016db000f788014080c347003e30801e08084f1006bbc80ee9fa93800681fbe38000608892fd0000bc800c080017f08001990ce375005408021850025cc804e,
  0x8070f9000c7880440809f910058c082f20823f77000f0c8182080006d5a06b880ee4b6474001e39ad40001811d2100012523e9c008663ee60005a29dc1c004208016cf1f5158803a08007f700744c80186f1644007408024f7001f24807008000c108001390632f5002c0801ba7007d0c8234080384b005aec81620800071080035f125e79009c08004fd0032808004080022daa5608802a080d42f001cec8050083a23d00041c801c09264c001a0ca318008e02f544000c080012502a0fc8084735894006e0804ad5000400806c24087802d04bdee800ee01df4c0044667d240136080006502df48801a08005f304355c807c0458f4004801b51c00301e185400384d2b440022080127d247e7880c2d67a94003a0400b000a2022c440188080c25d008c6c80245f882c0028080862f00666c8008081a6a1000394806a0cb82000365e5b34003c,
  0x2d1ec0004806e0d00012080395b0008c4805c080a373005c2481300800ae70358748050b7c2fc00043d914c06ec0801da706c46480288d909c002c08000e91cc10c800a4e1ff8002423be30005a081a05f000804810e080041b027de0807408023630006688028780ca8004408014bd0010a0806608001671290bc802a080a349000940806a07b7bc0066c25920001808003354c13d0802c0f55e80022082aa8100075c801a02c4e0000a02c5140006080006502eb00804a720214005a39e8a8009072cd7805ac0800167036a4081984f5ad0009640cf3400a00800bb700b91c80066e01480078080107b000f48805c0800125080016f021c51001e027c2c00040801de10071048008077d74000a2e6998002008000bf6216f8804c080035f6d71308014080b1b900b5b8803a39ff54009808001a52c149c801e05f7f8003a3ec9640036,
  0x800071765120803611597403900818ca100077484d408005d1003b4c8012288018001808008e90271388012354684006208109b70019d0800a0fa7ac0002035db8000c1d32c000820800029172cd48092c00bf8009a08002d72a05dc806cafec540044b1e99c002a080a9870002308076080024107fe6c80320803103002ae080060591bc0012023dd000844db7a80024153ce000120800685195094801e0800e17018c808072d454b4000c08009e30524bc80040805d0500dfa480b4076a7c059c0803bcb003c4c843e0800709028d208012116d6400162249d000140f47180004719fa0001a176984003a08003b900fa08803c0800133032ac0800e08009a30bca14800608009490bb8388022084745300009c800210ae10000a08002871ddf9c803c2cd144003608493f7000378805c08adef10000a08012087f82b00001c805208017230017e8800c,
  0x806f3d000294803208002ef010b8080120801c8100b53c8042036ff800be08019a30120cc801a08129c70002a88058080b9e70031f8808c17c2a0002a39ac24000403c00c0012120ea0006c080512500eda8801e087eddb00012c800c0424a400da2fbc0008828b2f1c003c080dccf00109c8004080ee0f004d3480120801d7b17653880200801885007ce8803c0803659041560807008002bdc16a4080600801c3d0078008018080281f0076b08006bfccdc00781476fc001208000bf080049302f2510048080127900816080480800abd499a10801a45069400249c0b84004c08007570234248002265078006a084024003c19fcd40036080092b0872408042021aa40036080038b5eca70805a084e2290000e480120287580020080c18d0005f880580806d73000348802c019d5000604baa50002a03be3c0082acf158002a244fbc006c08003fb04281c8006,
  0xbae9180220081cec700058880f80941b4100002880e808404870000a8801e080006d0800071353d85005c080835100d844801c44ea04004e080003b0fb5e080966d6dac016a08095e9008720807608008a50195b4800c197a8400380be137d000004802408082df00227c802408010fd058084800a08002e30d29d880bc0412f0017e08060e9003bc4801e12f9a8002008000df06c788811a501934013e0801159026678829e080038f1519d480b40803c1f040dac80060800665007bd8802c0800c2f03cd60802407c8b80024bceeb000280e9040000e0c7f7c00100c6dbc019e08057d302d7c88050080215901e698800a08efa400780800301101844802a0802573000690809e08005090031e48036155968010601e78c03da080013901e93881bc086334d00007080300909fd900001080600a0f300024082c0110000888004080011b0559808060080021d91fec0800608a5fc700003c806208486290001108106,
  0x804c0703861c803e49744000700808699005a60802606d334002a3e824000f41936c8002a08082c70007bc806c43f2e400020801faf0926a88018043a68002e08005c900eb8c804e070500007e09a8f4f00000c809e080016f02f7b8811a0800a9f098dac80280801d75029094801206c7e00008084891f000050807608087c50008048054083ed650001ec80bc4318f4000a0800dd30cacb080a20348fc00441800043064bf481f20801d1b0103c085b8080065b02bc70800c0802d1d003f28802e0f102c000c081f5dd000d74803001e30c0036080026b0062b8801a08001b150001480041e1f1400601908fc00503226fc00280fa53c00ae084bf0100003080060819f4f001d4c80e0270bfc0004080253100708c806e4aeb80002eb8b504009e5afce800a0972708007e0647dc00740ca34c0178040e84007a842aa0009c,
  0x12c58001a826721000ec080218501ca78804808e238001617cf7c0048080058f06bcf4801a0800989072da880781c02280058080169f06bdd8817608026dd00569c80660804f19006880808814e0b0005a0803e81013524802c0803eef002584809c023d5c01f2b815b800d6103134016e0800dd500d8c080ec080d1bd000188807c01dc10002a06fb94002008022210026e48042c51a28002a2c98cc0052080007105982082180802c09001d508138368bc0004008002392d7a408068035a1000342976d8006613dd6c00306327fc000202d538002808000a717d1c880b60825ad100031c82d02a8efc004208bf88008e0801d3500078c80aa062918000a24b004001e08000b501a9e8801e191dcc002a0800cf10b5188804e080636d0003e48006080006109af80804210e86400082423fc001c5ee0fc003c,
  0xec194001e0804a03006838806408000a301e5a0801435c8480052080115f000fe4801e0811f390002b8801204f86c004e08a7f80084a55730004ea06a640068154324001c08000c70e25cc80320801307158ee880ea081c13500016c805808002bd04e59480440820c4b00010480ea08265f900006880a808007615df8a8808204cb3c06aa07a2c00060081bf8b000400804eb64cdc00288f45dc002a080fe8f000240800608d63db00003c8014735c44000a080008b2231e88048080001d1d0418803e080191b05c72c804601f320001205394c003e06a4c00004ac0b7800988bc978006408003b900654081162052d401442086fc01c808c848900001c80c401fa4c00181a5254001ea51e18002008109e7000398801608b88400780810391003bf480060808eeb00066080e608006fd002be4811208013df003510816e08002b300d55480aa,
  0x83cc1d000140803c08016a9029108800408005d50063c0809e080af9f00184480f6257068000408a4725000090807e0c1a1c009c0800fd90089dc806c0800e7d022adc802a08027c50091b080ea0800b1500153c817418072c002a080127d061ce085a2038d2c0042080061f0eb7f8801e080bcb90009ec8016080038f024b708008b18aa0003605eb04001008021c102f6ac802603a3a80064048cc000320800209012104802a0826df70005c8803022d9f800780353a8006603beac000cb5a17c008a08016330850c08034080034719f368802408054610003f0801408045ad015a588004663c60001e0802267013a948098080708d0176e481c84f612c007c33984c00b0c8599c00c608000dfa5da008022080007f0976ec803013b65400fc08004690d7ebc810208002c5741c60838c0f8528001e01c1cc007c08071ad001fd4803e08e2ad7000068806c0923a55000040804e,
  0x39f2e800560cbc9a100000480cca11c9400d608017bf004ed88218083aa8f00017880d605523c002a0800aa912a218800e08b0a250000ac80ca08033070034f88020081a6bf0021f8804e08058d500f9ec805408043f900b7dc807eab3808010e0800bc300242c81181420bc000e5ab3900040083d5430006308002037d0c01b04df9fc01380458cc00b2080011b080079f011da90024080e695001fb0807a080364d00970480460807d1b0040b080a40828e13000718802813b2b800f617bd1c00360802dd307dee0802402e518004e08005a704728c801408005d50a75ac8048080158301e76c819808293210001dc826408012413ad6448190019c4400260b0ce00070080043f0120c080180801ef70007508170b9def000d8080485b00e300818c0814d79001358800408022210070e0803801c150000a08000ef239334804e0847a410000c0804203e67c000e08005a7198760801e9eec7c0012,
  0x800af10ffbbc807c026ea400203b3a8c0018080014b031714800a53f8f80020080004f08c488804602144401920800b0300181881fe096574300000c833c08030ef000b7c8050080a6ff009f4c802a8a36e0001608044ab01d3ac802c0823d4f000a7c80540802737000e84804204ccd0002808001e700e9a08060080005303876080800800b47043a60803abc15c400720842e8002c050e70001808002e300dd0080480801d71012c70802808025b10143a080440803e570162988082aa091c043e0800ceb010278800204487c0084080660100136480660801e891236408006668adc004e0800f950010a8803c0800e5d1ba0a08010080048b19470081088192d0002c1c79980016080917b0003e4800e08018130f4810804208052b103533c801802c49400160800599011490805a08000ad748ca48020081d34b0005ec800c8a2fd400240803bff012fac801c0806e77000c0c80ba1a4f900054,
  0xb977c010208015250010188078032758002808000e9080015d0167890018080db73001818803c08000293c9e408012080aee300528c80148354cc00520800e9501b8108038260de00030052600002e0cbcac000e59988800463ed15c000c6cf69c00443bf744000a2ea53800d26afb84002a0802755000c3080660805227013a6480de0806b800e6080d1410019c4833a373db8018e0ee72c004608cbce30000608024385848008c08004ff00598080361293a400700814ef7001af48026081a7d10006588034080023b06a680811c1f3cd801fc0af2900014766f7800160800047167034801ad5f958003a05865c002c081d075001684805808004a9004ac4803e1167d000e80800821169200804208001bb08003fd01494d001803acec009005ce8c00780cfaec026c19dd9400180801f01000b44802a0312a00036,
  0x80029301161c801a0806ee3000e788018080051b19c708805a080136d0021dc8006080e5250017f880600815335000488801808058bd00d6488076082f94b00081c80140c7fcc00300803be3010f7c80120801c8d09d4f0802808001a510d580802004fc400018105af0001c0807ce50157088204087090002a08026ad000ce4802c0805aa9000f4c80240804e5f00274c800c0812235001e7c8028080cdfd0005ac80260472e800de0802c3901ed2480d808020ed0c05d480185eccc4000c0800265009c1c81de0df338004808001a30222a8c036080a7ab00051c800e080006702ff20815c0801777004f8881621251ac011801a64c00180822bbf000cb4803801fdd40012c66cd0002834ae2000620802e33002c9c80484d2eec001e082e3a90000d0801c0800313667d58801202b3ec007e081a1730003d880a8081d2190010c8836238162c0252080103f001fc08102033734004050efa40008,
  0x8f149f00004881a408054fd00279081f8080003514fc40842c08b128024e309d64008408961400240803c1f0007f4805a0800e3b002548800a08000e95f739c801a088a59900008080420800c83034bd4800a08001d34b56b880020d1a7c001208056e702404080160813dbf003054800659e6c8001e0808f45000a5c807e08027370070b0806e080025701f304806a08005f31341608020052be000b4084978300009880fa712e84002608003f155dbd8857008009a30083a8820a08030c7064004802e2e82b8004e08000e5080013901689d001e080065b01f650802c1a5138001c080003522ce00801e08003d1008fac800c089f03b0000e4802608006852a8960805a0856b0100026c801649c98000ced6189c003c08c40ab00001c808e019f5000f0080009d0800209169d1100c608726bb00017480c808030d1005894802a080e6c500140080d68dc6e40258b207f4021608010b1193b78800e08548db0000c480ee08050b7009d808102,
  0x384e10001e080067900ec04800208000e301ae908058043bc000300803b230043e0803c08014b7004fc8800601c0bc010808027b9000624805a055e4800380810a4b00236880100801e010449588044029a800114080082703f518806a22bb7c009808083b90014ec8094080199303e364800e0800fa70379d080109e7ff0002008019db147cd080240800c89721d38802a0802e19008d048072080049300f110839c08003fd9ec0088504081466500061080f610ce5c00068096f8001c088d7f10000c08006c0f654000e0801bd700b9d8808208000d304d8bc800808089390026d4805a08042b5001db08022080268101695c804a080074f1772c8800a080062b0fb4e4806e08763cf00009880100802beb03d0c8801a080317f00dcdc800a080005308000df05bc21001208006bb2d3aa48054080336b01761c802608006a10b55688004028380001208002bd035b5c8042096729d000018800203f23c0064260fac00543342b40036,
  0x802a89010f44800e0413b00034080e507000348802ca25f90005801f140000c08003d1b28a08807262e0ec00141cd704001ed0a9e0000a852864000608cf4000a4092188011e0801f0101a1fc84140806c73009624825404820c00d608007c300e040803c0370080090083b5a5000048800268bccc001808002ef0a8e248048080bc4100049c8034080f58300039c801a02b508001008616810000a880aa080cd67000664806a02b980001443a738003a080072703dd7c801e0803d910003a8803804eb98000608061b501c6c480120813b290003c8811a08007eb897f4c823e08004ff208c9880560295cc00ac0800e27115464801e080420700b058809e08015d702fbac803608048cd02f8d0801207defc0064082b1ad000084814608012cd01395881aa65242c027a0afb30002a04cd4c00080810e7700349c805a0800d130012f88022080be790024b48012,
  0x80011508004a301282d000a040380004806fc90005a08044a1024b7c80020a03c15000008801e08005bf04a7dc800a0804eb3009468804a08007e1011854800408959c9000024800c08001f7018a5c8032080091d1130b080060812f310004248016041f88003c08000bf01eae0801e157d640024081f41500018c800608004070043508026038f74001c86757c002a080107b3418c8804e271f1400780800095091b54803c090f2400180807589000ad480564df3c8001610305c001e08044bf00d950800c71d8e80030080006508003a9070ba90020157468002408003df00f730810eba924405040890a401d408044bd0019f4808412c88c0046034d1000121ea85400122000005080006dce66e9000c0266d00042052e9c0038bcb00c01861673f000281925a000120800bdd15b964809291f678003c082ad790003e0803408033f101a1a8801808033ad000fa8801e,
  0x804a810003148016646f380036082d11f000aa4811c01c7a4003c08011e702efc480781483dc000a2b67580008080134313e81880368722f40042097586b0000288028080004f033d38800e08aa01700003480460804409003690805a080775f000414807439209c007c081556f000f2480d803b13c007a1640a8062a048bd400360e5d680004102ff0002434018800060fdaac00f00579cc0012081bd9d0003d880840810ed90002d081ee080204d007204801c180000d530fc4805015bcd4000a080051700d4e880080810c79004268807608000ad08001cf02bcbd001a08030df00aa18802e093594006c26070c000e083256f0003388024081c0910007c0802a095c1c7000014808483e91c0016022908001e11739c0024083c9890001a480540800565002a548042080064d24f79880300275e8017c020890021c08029d703606880460a4024100000c86ec,
  0x542c48004008058d3006948806c081ade3001aa080023ed52400360800067252ef080e8080048b004560800808006836f4f908064056c28007a5cd154002808005275951648018080363b05bf5c8050073fcc004008002dd282dbc80b408058c1023b5c815e070f9003f408b03801f20802429000bc480180768b4006261ed10004e2673dc004c08105cd003d14806e0826ccf0003408018080375d0004d0800414f268006c080018505b770800208002f50090dc801008663fb000204803e08000a7299870803c08005f3045a8880d20802c7700f6a480360802f83005218810c1acc7000620801381002044805a0800469014488801208000490420dc800426d9cc008a080007104e7c881940b75f0043c05a37801a64243ac002808009ad6e940c80120808225000228800631fdf4003608004190086a08090080008b0800199150fc10062080504500143c80460800067059d308020019a30001e,
  0x2595c0018080006d0c471c803c080033d0e1c0c801e080038bcdc860800808201e9000af0801e080276b005ce4800c0801639008554803a0700f8002c08082f10007108088080005908005bf02ec2100c0080055100af2082240801a21000c58807202c6d4000a0826bc70001208054a8fe8800ba367d9400b40978b55000024804e0804a03000300815c29bc38003e0801d7b0012bc8066080b81300310080065148d40034080247f0028a4808c080c0c003a8a570000360803ab706816c801a0800f290038e0801c700ab80098084b37d0000c8803a38667c0110158b64001c15a17c006e0802d7100487080be0808b21001d64809209312e500001082741e265804f40ba22000460800aed003b4c8030240bf4002a080014b080017501ad61000208003cb0058c480640c0c54003c0f683400143ef99c007008005770035c4800ebeb9080024025c70002e4f7ff4006e,
  0x107bc4000c04be2c000c080017fd3e9448022b3209800ded962b4000c0803d9d004f1480802ac66400ac8efdac0008080681100071c805e0f4b6000c86b2c1000180803d3700f9a080160ede7c005c08082310017a4803008023d50041b4804e08008e112bc00804608110410004d4859a0339c001ec0801acf0039d880320876d4001203f760003008084e3008980803c4609d80036100ae400220844ca7000048802c08000e915aa00804e080005302ecac801e0871b850000c8805e1bd524006e08028970006d0809640f504000a080010705eb90809c0834231000078802c08029210217c0802e1d822400020801ba7022160800c60b7f8004008002830aef18800261dd5c000a08010930a16d080a208002dd0055448074080077353033c809c0800c73005cb4817a35a298027608009a900e41480de8050d000640803d19000fd8804408024fb000620802e,
  0x5b520c0076080a30900490881a6080493703396480d222e81800360abc4c00880800971147e7c801e08000b304d8508020081165f0024b0801608001f30333b4802c080107900bd1c80ba0805461000ae880961d17ac007c0800bdd0021e4832c6ca99400360824e830000d0805a0800ceb003394805459b3b4000a020ac000a213653c000c08022f70935dc807e0800acf02c508801a0293fc00a6080025106d4e8805404a7c000060210fc005c080e65300127c80fa725478003e0801c8b00947c8054201e9c004208000fb011fe0805459e678003c083c1b100004080d8042350020e1adc54000c0e35a4001a080015103cb0880820810123004284805c08c0187000014803626c480001208018a70022ac805808025ab061b0c805433b5d4006008005fb0ae984860c023184002c08e42a100002c803a080a03f005be0804808034ff005430801e19e8340044,
  0x8002ab096468803e080a44d00017c80b2096a3c500001880060f11dc003c08072b300045c800e245ee8000c0800295369c508018088ab2100002080420805381007fe4834c1cef3c01a0201ebc024413e69c007208001070129488198080e02700013880a8c9d038004a0802f4503f07c8012080059986e8208024107068000608c9cc000a08000c501540880742968f00094080b11d000cd88002083cb6b000424801c08000b5154bb4804208000ad08d58880aa08be0a9000044808a0deec0007804db900078080fc410008e0815c27e7c800a80afaa2700000880700800c91027df8801e080089f080cdc806c080010f0112a4800e080047f00ccf880d20fec8401500abbd400a0080134f001bfc82ae26f8580088080051700e718801808002d7083e3880ec0bb8500142072cfc006c0b2764000c29b254006c080025f0228e48026080164f004958800a09283f300000c8020,
  0xa58cbf00001080460801d7b012dec811c01fc6c00700801849187f2c80c808068630031c4801808537cb00002c808213bb28008c081da05001570803c0b0c08009408441610001b0800c0800089080079f0285a90654305010009e03c524002e08002e30c052880aa5cae5c000a08001af6794d080200800bc30bc4d08034080101f004db880ba0870d21000024805c080051b7c031c80705a20dc00a23e491800260800f4d03b2dc803005dc8c00041afd6c00ae13b828007853d0a8003808026c90051f880780817eaf0019488024088a283000050800c080577d02b91880704852080032081232300486480b83b4c2402c60820659000b78830477ec50023a08001b704329c803c072b6400a202b0e0003c0800161080031d02161900200834681000068800ad1c8a4001a08004191ed8e080363825c400100800125022f7480540800ddb00a7ac81342a7b7c00060801aa7204ff88028,
  0x8001850095dc800650da98005a02484c000c1bb244001e08009230154b0803208051a100073c85980800f59000ffc800808003fd00f61c802e08001d3bd387080145d54e8002201bfcc00026ba460001cc4b168001e020afc00240cf0fc0018111eac03802ef4d4005a08004a906b60080060800c7700568c8096080013908006110128d9006c1745f0008808051710004e08018080015108001df10995100080802db3000e60800402d91800120801f97000abc802a0807621002a60808a74990400780822b5900033c80a8080017b080033701aff5000e0803533001a50801008005cf021ed0869228cf9c003451b6dc006c281fdc0042021bb8005408000b5016b0080021fb5540022080412104b1f8804a0b223400f003790c00280800c07434a3c806e080012508002330242f9003c08044ad01a7e080a83f3e500016080435700186c80263112a80028480cd8002c,
  0x8003df08004fd00a67500aa5d766000040800259221bf8803e0800ad9146a3480540800aed401c14801e0800eb7001fd8800614b44400a8080fb9300302c8010146d840056a550b000e4539318001e080020902feac801cbf589c005a0367e000300800b6500bdc08042080010f0bf124806e0be2e0001219d30c010e558da0000608003f108007f70047750010127a94001e08024fb00af08802c0889ce1000020802a080138b00597482e208011d71c64d8845c08004cd040850816e0800f67273bd480161aa948002403f540000608c40e1000024803c77c274001208170ef0000a88026080970f009fc4803008059c0024080039700aad480403eee84004208003133973e08012084f85b0000848092b15848000a0800c910063fc80140800f4f0235fc8010080025100c1ec801808016e5000e048024900edc00260800517165268802e0e12f4000e0247400034815b08005a,
  0x47e918016208006170c34cc80640801da5006d2c80a20800e17002148801408047510139c0804608017bf00d8cc80a8080027726466c819208002ab2a24c0802a02dc0c04d608000251129c0c01608037df01bb4c8038080236300a73c809a08003d7c722d0801250922c00320800a7b008408804e031a6c0024080011908498c807e08001cd095a388036080141b028bbc803c0800bcb22f69c803a08006f7007950808a89f01c000e02e780003608032cb022e94800c08028db00f884801e558d40005e0dba4400060800f5b099e58803208063430002e48034082ff950000cc80b00a26a4005a08025d900080880781112d80004080017f05b02080300800d03751d408048080006108000f1132991004e1192d400c02ac69c00740960f7900002c8052083b261000168802a08004e100be74807e01ea6800fc080049d3681c083fc08005ab75fcd880d40bd82000340643380072086bd71000024805406e88c009c,
  0xbf1298005a08068710005d4802a133df00306080127d0315f481b6080222b05b9b8804e08004a300bfcc80162e5870005c40736800601b7268006c0800b9b5fd380801808247d30000d0801008011a700291080540809f6d0001c8804808002410f6ca88042080ae5900029480020220900010080490d0009308006081456300017480060805d5b010c98804439edd00004080010f068b68804208001a360fa748336080015b159ca882de080181300540480fa0821385000c1880180801fd3050d18805a080011901ee1c801e0809b8d0005e8802ac5a684003002d9fc002425593c005408129c70015fc800206b44000ee088fa9500002481500803dab06042c8072081bf79000120802c08026ef0e2438800601c15c000c08006cd004c7c8048813f74002e09f6a8002a0801139115e54800c080060727cf3c801433212c001608001cf00925880741397500030080aec5000a7080186445400084,
  0x5fcce8002a273c24009008249fb00006c80300800f2510992c8024110eec0042080033b2aa3388026083cabd0000a481600800db705c4fc8038039184028e13ea3002b80800ac100208080dc0874ccb00007881ac14197000063115e4000408308710000cc802a0f6018003030c2e80020080065500d958800a083c1c90000b480662cf4d8001204f074005a080033708004cd00eb51005c08001a308003c7027f09008218d80c0006080063d00784880660801885021f84804e0800e87093d808002596b04003408004a30f1f1480800804111002b84803604eec800a80e1d7800100800e5739cb88827c0d9d40003808ba6370000508630080ac57000c10801c080017528c66880062bd84400a208008e90028c880020460fc001e8f70b8000c08004eb004e50808206504c000809242c00100806f0d000ccc805a08012310a45f8801808020c500ec2880780803bd1032f588038,
  0x80028101439c8094080060d008afc8014096aa650000148016801108005a0dd2440006080d1c30004f8802a0800ddb18d47c801e19c968003e0c0c5c001013f44c001802028c003208086c3001eb8801c08023bf011df080260800c8900901c800a0806e29001170800c31e5e800441a515000720d848401de080e159000c30800c0803fbf007818806204004c002a08002330a09008420083fb9500004082a0080020903db808022080dfb50015b4801208071fb0002e880660803a5b0077dc80061b594000900d596000800800e170089e080460811e9100294c80080807211015f7c8016031d28005008010031341e8800c41fa20004208009a9035b4c803a0800d810115c8801e8727cc00d208005c9d6df88806008093f7000af88032080243d005ddc81181f31340012080b1b9002a90803e080043f00e564803a9cb4600026625bc40022080006b1ad5d0801208015430104948042,
  0x810127000ae8800608005290200cc80780605d400701c06ec000e88b7d0003a0800971030b648168080127d0375fc801a27b51800180ad9a7300000880108b7328000232baa401681ea5dc001208000e505c110800a0805f4700a6ec80504196a400820800bfb005ce8814608003350053e480a610e5a000c208424030000d48210080bc8f000194811418070c0208080044306540c80181b1644001e08148d50004f88008080184d08afe880840802b7b05d880803408006f1ce2b18800e01c414001608000c575c8d0807a0800d01001bf48012dbfc68003008005d52268288010080629b002fe8805a081ac0f000a74808a165ff0000c0803367001938801a0842f0b00008c823a0f2170023e02c58c02300de1c400308c332400101db73400060801727001788803803af480034045bd0009201f834025e0815be10000d08046080f3af0045fc8080,
  0x7525e80144080b5990011f080700800281ad92b081ca051754021406237c004ecdc578003608078850011f480020815d4500027880720eba240088080511100048c801a020440001c08001c1014628807e0803c4006e083b12b00013080040800581069e58803c327810000e03520c000c0800989079a1480360808af10002b08078439a60005e423d14014c200834005e0804bf1029df082ae0ba6cd900000480220801df50c5790803602e41c0038d09acc000a08008712be780839008000e90547e0801208129e50001bc80540801367043a64800808016af01d63c800c08349eb0005ec804e793b500046063204004808000400080805171000604800a0d11f000fe0a00c4002e975798004a0f5be40036081127f0011c8807248ce5400060b550c3000008808e0802911000b7c867e02d1b000c608ae94002c3880840012,
  0x80007f042e34803e172a380004081720002c01d638002809667801382c3928008008072d701a348811424aba000cc71c01800100ed9d8000c95f5b0004e080bd670024848356085fee10001288084082f62d00010080181c747000160800d1330294c8030080142f004584803c4d1e7c005c0800f5b491434800a080089f0be500800c08000e9015438806e08048cd01c66c80660d09400004083524300064880420800d1f5f6d3c80127875f0001e09ef78d00000c805a0d82a0002a08001bb00872480a80858ced0000cc80620764f8013608000713d1ea4823408001df080032903bcdd01260815913000108809608001b1610ca480140b573c008466e6bc004e095cf77000020800aca20b4001e179790019429a3c8001613ee3401f26a3f0800323dc3b4000c07f63c00960800bdd00b170803c08005fb0158788040080031d00577880b0,
  0x800d2b1a00a0801e0815e3b000594807e08a04802060811ce30007fc813871d5a4005e2b63b0000608027b903474c81226375e0001215e51c000407f824019a2e9100006008010af007cc080ac08000c108000ef02c71900a42b38e000fa9f941400380801837000e9c803a17bf68005c080177b005b90822e081b13d00190480060802db50013a88022080005308000a306441d001e0800bf52288b880500800a61001a788010020388003228eeb400400198240018080f50b00039c807e08003550276a8800e08012c101666c8010080018d00c444802a0800761618bb880aa0800101532f3c800a080038b0596a08458072ad0028081f870004ea13844005a080009727c36080a40800b7b00f698804613a16c0038080006b13a2cc80220265c8002c173c8000880800241276b70800e08017ff004f94800443f67400380ec2c4000c208d84005a080316103d2708016,
  0x546c4004618e298000e42f10c01ea080002b08006fb0ab55901d608010f3133dec80ae08005fb33c500805a6debb4002808016af03b55c805a0801f1b0c6558804e080cc41002e2c8054c4ba2c00260372e800a00800d3f028458808408114c1000270844c08059e300074880240800a31017cf080a8080007f9f674080180800f0d0951d080160803b81004b6c800e01f048001604680c00084b5fbc000402685c00d4080648500169c8042080429d02492880640800089080015d198b11004e080198102c3f4820a080277f0c0c60817c6c7d480034080006508000e5031f81008c08002a505ebe8801c0800017080005348b611002008231d900047081c008015c5000ff08138080072726ee00803e2ad324001e24764800180831cc10000f88022dbc7140008080038f00607c80665545b8000a024e0401a40800119011de480b608010e7000e508114052cd8005476b7a0005a080103909297480400c49d40006,
  0x80280d0034c8800608008053cfe4c800e08001b13473e0806a0e6fdc003c0800029094944804ad4dc40038808a3f0013807ecc001f20c2154005005e7d400400802dc706de6c807a947f48009601f55c000608534f100005080520801f9104a06482180813f99000f348064048aa400384f9b2c0012080b58700076080280845f13000090801e0810a3300275480260802519001bf8800a080030509c6e4812008010a5240114801a080276d084100819e082e5250000d480ca080276b008f7082b40854437000128801c0800683013290802c0823123000098804c080003b08001250526210068bb9370043c080836f000a38800e03eaac002a0aa8a8000a6bea4c008a0261c0002008000a7080022d1160810022514b0c00380779b400280cd32c000808746570000ac80460362a000084398b0003008002810099d0809a08074b1000f54801e08001b10d35008020084a3a1000040801e,
  0x86e55100003080f26652240120053024001e3fbe300034080756b00250880660d368c002a0802ec3000d6880960807361012d5c80322dd05800240808cab000af0800408007cd041058801408010033f0500801c0802d4d0006488042080062384548480069fd668012002f028009e39e504006695ad90002814dba00006080f02b000abc802a08010b144f340808c08000590d24d88318500d880094080202900087082de092cec004c08002ab4a72348044081061f0001b4802e10e228004e080133700824480260802c57000550805e080d823000c3c801443a824001c0801bf7127c14802408005a761494c806008000c508001c102931d005a048ee800720825e5300050480603bde1c001461d614002808005930fb3348006350610004e086e14005a0800f312870a0807414c4080024080013d032d70803023bed000240800d69005d0880060800955a6bb5c809a,
  0x839d0d00008480323424600004080076d004ab8800807cda80048a15b880058029658003c080398b0006908036c2294400567f7a3800a0b83f08000c3118e000080810b000be080003b06b79c80780806c290160bc8072084bdfd0000c08008280b5000167e117c004206c48000122e36a4005c03aebc01de080358100088883920d81b402d046ee14001c0a871400662b5d2000300198c000445e5fe800521f91f40062096fbdd00001080de08005ab5067d4808a0800305010c008004081bee70002e880128d75fc0018022cec0050085b0210000bc806a08001330392108008a14c20000a082d7ab0009b480140814be1002914800a08079000b4080246b000f4880242e3020001e080048b003924803c0cef34019a080007f0c878882da080044f003dbc805635c25800ee115a340186,
  0x1c11c002401c40400900801cb7000c548456cd27c8002446c860001a030d0400540bfd51f000004804e08b5c8002828ce4800a8080002b0e7978803608010a301493480260800509003d7080242fab3800283b8cc80128080a9bb00d1a8815c080c0d900293081d808011831699808042080c773000384800e080009d026060805a089fb8d00005c803608199bb0001c0807c08003cb0258d880f0080161b00f22880260295f400ca3025f8000808032e9013da8836666ad140028db888c00ea0800a13088c38801aa620ac003008039bf00af7c8088080ba7f00327c801402dc14001e08004fd028400800a080032b015e3480120804751024768804837b52800262227f4004c611694027208000bf069cb0825204ffac005408018e501f6c48034b6d0fc001aa036880070169cc8006c080034717e350802c0881fdf000058801c0839c410000c0807e,
  0x804c7f003570800e4323dc003c24cc2c001c08065e3001c2c807e0800f170234a880540800d551cf8c08008047810003c080015d0e5268808408005bf0071b080300800281018d30800a08006bb088a7c802a1b07980080697b98000a08341950003fc808c0eb83400161ebd90002a5d77c4028e07452001f808002d70153f0814604511c0018089104300001c807e0478b80072aac884002410fa8400102dc27c007e0800e95002a30804a09082c001c6765e4002004313c03c4080da8d001974800e08016eb00ca00803a043b8400360800c6d0ff2a0806e048d6c00282d4e3c001a080001f247fc080360801c09092c1480789a639c021a08016c3000b708062030fd400660837a090000e0806414f29800321269640030080ec5d00053c80480806ef9006cc480161883e800600336a8004a02611c0004,
  0x8008dd00da6080940804e9500fac881040802ab9021f70824c0e3ab8005408001b708007e1009b9100160800277051d8c802c03d12401320817aeb00018880e4080e2c90011c080de0809557003fdc807208004090048208168080035b00b050800a08d26fb00006c802a080163d0be0c88012080085f215acc802a03d1d0005a025f4400180804859004ee4806008002510411cc80485cd75c0008080148d0831bc800a02ff58004e8b913401e008004bd1f224c83de0594000132080006b05a7ec80300db42c008a0817c75001428803209efea50000148004080013702408480624291480012080ba790091b4801e0820b4f000208802a0800251049754800c02b16c000601e82000040802a010098e88006080079f4ebd6c803c44f28c009608002330bbe18804a086a6270001c482e808008a521f56c80100b8194000608004091073b8801810000115dcd08802c0b1f50012653935c021408182a500188482d6,
  0x832fed00015c80541b3c9c02160cb8b0037208010210076bc82c62ee340001c08185b70004988030080109d014988806c0800463074fd080ea02a23400d40800ae5003154802e2405b8001418a3d000040bf9580038080139f12e378801e080044302ce84800c0292c4001e08001b100ecd8802408002870349008024c1f73800181244a8002808000970187f8800208318b500008c803c44f2b40028080135d0014dc80b608028f7005600800c080075101edb88006080335b000bcc81560800949019d9083e80804fdb00426081e808002d730b650804808005e704ed0080340800d210de58880b40800233007110801e0900c630000548042080fa0d005910802a01aafc0002ba25a8001e02681c0042ad60d80030132038000408001e7164f1080780800419624600801e08029bf038634808ccbd9d400120800185080052700f9390070080119b0295f88156080e01700702c815c0800409045e048032,
  0x8000c7022eb480845525340014080bd9d00028c80220e3fb801b0080b1e50072d885e878b4d800021a9504000a4921b00038082467900028080660800853001bc4800c0804c8d023284803c08061790008b481320800449bc08408004080427d008748805a07f614000e0805381037948804009688870000188006b684dc012e58e800000a082b73b00038480260ba8e00016080f49900030c80120801639009b1080480800b5d803f40806e18d3b4013608000a308000a7053fe90072080000d08003fb160b6d016807248c00320fbe6000280815871001a70824808004bd110380800608d224b00003480727be0f000cc61559802ce4f1334006e080125f10c4808016d42e9c0030400f740008080f3590008248034080024b026bec80142d6b6c00780801a4d04dddc800c0801843000aac801e3b2e70008a53a7b4003406ca1400120800b2910b210800e09c2440028,
  0xbd4308001808000436e8f6880020800c6d0023a4801e08001a50121b8808808006c5939e2880263f86d4005e08001f7019a708222080b5ab008d3c82a832f464000a1bf8e8003e080009d040d44801608002dd01ad008048086928300003080682efb20002a05c9a40072097b68009408044db000540812c080263f00d0688288080b9a100043880200325a8000608003c708e72c800ad26588000205fe24002804617c00326b5940002a0801f5100b3d4803008c06cd000014805408022e50aa7c4806a080001fad421080c605a54c00686ab55400a80804819021b7484bc0819be900038c801e0800a63039c70802e2bc29c00140800dab005d648004080010d105744803c083879b0002c4802608468dd00046080361b329c004c08007790deef4804802f73c01ca019f28000c08065f3019de0802a0bd7c4007608238b5000360800c08009f509b7488014084c97f0003a0803a,
  0x19bfc00322b7fb000340803b1b018cd8800848b248002407f630006403af0800f01abbd8010e082dff7000684803601d820003008008f5007bc0803e0829341000b74821c08025ab00421c804801c10c0198080009503ebf4822c08004e1b3f60481ee080a18d009028800c080782b004a008010080022d2111a0809008001610e7e40801e0803c290216548014d8f53c001c1f7a24000c08008ef02f03480420234d80078082e8af000348801806f28800380803c6b063a888034021ab0002a08000df021c24800ebf91a00046c25c44010e0800a8551d248801416e97000243d7d38011e19f17c014c081ebed0000a481ba08002e7730440800e08005cf052e9480600388940010080010f0245f480204ec9d4002a08017e9000a70801808024f7004c0080520807c490010a4830c08002c50204cc806e080063d8e50f8803608000e302462c80ee0641a00024,
  0x800199024a4080280801c8b00159080664f3f8c0044080446f02fbfc8028080042d04b8ac8036034f2001040699f8023a08013d50335bc818008cbc210000348180027a1c00760e37d8004e02f75400561e4d5000040807f15000c4880b4080d481001ec0802c4984b80114080008901b04080340801021004308802008018770c7bb8801c080033b012de0801e080015d494a6c8066053f8800061f2d5c0048080017b4d036480de227100025e04148400aa63c470000602306c000a08969ef000030803cc4a4a8003c08000ef00eee0805a2ace4c00a4080031d00d0b48384c63244007e02f5a0000a080012501a5748038080081501e8fc808e08054110153c08006755e8c007ed62f7800561485ac0078084cb010000648004080041b006abc8012080031d6187b0817aa3e6fc00140800e9500274c80542a8aac000a1422180012,
  0x8011150358e08044080726700620886ba09f7e25000014805849a54400b07634e4001e08004ff05da28801c080220f0791a0801e01fa94000c037464001e08008230194d0801a33d27c00160802d3b000b108014035c18008208000e30efdb4806e081d1c10001788016082a7990003cc8044321334002a082d4bb0001a08030084d51f000080804e02fcec0018080047f03110c80d6080017b0156788092080cff700074c804e080169300ed6880ba4179d4000440758c012207d15802f8080035b0074e8842003cc180018019c38000c0826bb70005d080380801093003ca080220800647136a04800e18f7c000482e9690003c06fce800280eeea8004a0800e8f4c4074801008009eb00b70c806208001a3014830800c080017b07154880360820ad30009ac8040476a9c002c0b5c7c001c0802239003444807208439c10000a881760a7d5c005a08025130414b8800c,
  0x9e988013a080033d08005ab00d09d008a080cc2300046080040802f510004c88024080276d012cf0800208005f31848c4800a216bb8003808275630001a88006080022d0154fc806008034e10017848028080204700111c803cbc7ec4005c27362c007e0800af31d2000800608085d50002548010080ae4f002cc4800c0800955014c0480567772f00028080024100a440800c027948008408000a7b6af60803c08053ab005958802676d89c00be0815c41002760808a0802ddf0039b482fa08103db0036d88440988ef8014208013f9012f8480c8080028d030f34805a08004cf00e650801228fd54004c4a5b0c0012088da2500003080126904ec00540f5bec001a08001391b93b0809008018350009708028151a40000e0fb4f40046825af80018bb67e800020b48240040436e3c002001d254002242af200032164d0400429605c800820800a7b050334814a,
  0x99528000b056a82001121a6e14005c0800fbb1a011c80a06e0d0c002608000e308001eb0ef57900102ebc78005408013eb005d90803e2d0ba40096139d18004e066424003408006fd0069b48066080690d0005e8800c2abd60008a08052e50003e480202fd124002e0807c81000a5080a20208d4003e080028701ba9083660802a7301fe2c82d60c52d8012602842c0120080e90b000574800c08000c10c5af4800a78f0c0001207d43c00120c78a8001e3cb69400480879dbd000024800c0ba3cc001810a1b400320800755016600803c596558003408000e908001fd023821006c9edeb800180912e3500001880141d1cb0001c08002a502aa08801e080adc3000294803c01a52c004e0824a5b000198802a020cc400803301dc00400806b4100024c806ecc87b8019c035580048218311c0066080079d368ad08184,
  0xd3c40002a0a2c5c00240800b510159dc80940900d870000248326031ed0011878978000cc08000970b1a3880c003b9e8003c08003350eca90802008134470004708030155bd0001608015cd00842480080801ad700ca94801c039c84002c080020b00d75c804c04a30400900d590c00740801d5d001a5c819608003fd64cc68800e08002a137983480180a79d40396080a2bb007e4082160800f0b040e2c8094080011905e8fc80ba0807133008838808c0810a8f005120804c08009250044888014080dd7d000260800a1c4a9c00240806d9900021c800803d68400220800a85001e908074080860f00bd28808e080125f005d0c800208afa1100003880460804bf100510c802a15c978005a0805a2900462c8038082147f001004800a02c5b0006c081d7bb00022880680803c2900ff688076a1f52c00b60939700114081f7ab00038883de0801ead00419c802a0233980046080008b0b591480c6,
  0x9b5500002081b865000364801c0803c11056a5481020801afb00a11080180800101045c00814c6563380072080427300a934831008003471096ec802607ffa8000a080094905f67c804e2a6c48002a570c9c000c08001f700cdec80020c86a80018069bf80046080052f0262d4801e08003cb08400080cc0690180020190fe8000408015c1009ae08002080c1e70013c4808ecfc3000008252650004801bd6003e40800cb30018f8807c0802717001ce0801a08e3f403f41631f4007808001b100d2b48102081e5bf0000908096083dfc0084080562300e22c802c03ab7c0004080005908002411c347d00320805e21014c98800c100002b7d9d80800a08007c30880a4803e17bd900030055910004e080b4170002a4804c084bb9900006c804a08008bd2561a880520800097019d3482d002b50c0026066cc800480880159000028800ccdb730005208003a90358d48116,
  0x80004308003130dd43d013e019c6800180800fb500c5b8804e08011d101316480364b882000a408001330800239057839000c50000029f4282c0a00800be10c2c40804808646610000908042087bf6d0000cc800208066cd01cc28801e08010210a58fc80220803d6f001b78803008000e3116e988008b9e498002a085446900003480ba0e5bb0001058d0d0002c083cd130002c8804c08064f90175e083bc08039bf003958801e0ea39402580800cfb0041b4810e38c3e00090080042d00a840801808015b5005dd080c4120168003623eb9c00420800f4305df78807e06e3ac000220b5680052080074b019fbc807e08025810d4aa8801e080026b83ed34808a1bde18000e60718c002a0315e800044b86d00050080089f001f1080060301640022087a65f0000c0803c080003b080013db8489900960800ef900105c80022603180228080955f00396882380c37080014080481d00055080400e5ef00060,
  0x5dc75c01b863d8a4012a0b130000681b4f1000780331400054034a68001008009ef004458801ebaf5ac001a01d8580004066c00007408005ad003868806c14e1c0001608216170004ec803608001670655f8802c08007610154d0802808005cb88f50080060805189008de48050029e240018033e9c006ad2beb001260aeb7c012e080071f6128088304080890b003c60818e35e5bc01544b9e34003002c634005407e33c0062080b50100091080c608131cb0008748018749b9c003c0d7b4c001e01a6e000a8080267b01f450804e09b1b7300001c807c12a5540032083389900029880946da3d0003c080458f005118803208008e900404c801608c0e050000188024667260000608004492250b48044063d0c038208202fd000258806c08010b105d630802c080175d001058801e01a74c02ee0805e8b000e008076,
  0x8023f3023c3480020914d0300001080a08fca90029c0436a80028137118002404f320007408085ff0001d8804008018a7009e88803e44294c005a08000ef088bf8801e080127901f784800a0807a4b013128802a0b640c000605eae8001408003fb02b8b0801e08021dd13d69c808e0ca4b800e4d05f9000381f2da002ee053794002208037ab05a60080180804dfb037290810a0b5a8c013808010a505551481ce08402430004308070084f93f00009080386b2a6000e40816d390006388004a48770003808002efa0eda080b8080025900d8f0807e0802479000864802408004810052a4800608016eb0ad8e0802a02ebfc0024080520900089480140c94d4f000004803608001b1459850803c27ef78008808001850221588072080139300903c806c02f2ec00aa023578003c08104530029e0807c08000c16329588198081607f0002288318cc1ab800c8080033d2025b8803a,
  0x9b4060000e0802ec3001354801223de2000660800de761c15480181a0884005ab43bf0000c080038f786068801e08019930359e4800c644474002a0800bfb33c290803c080f017000308804e080219707195480d001b594010e0801433076f20821e0d7c8403640862a4002608300050006b08004080077352786880260800d01005834800c080049300cc64804e08069970041788054080011b012e60802208006df0046bc801e0802e190829e080c0080149f001860802aa3a61c00200804f0700e684800408884ef00009c807a080048b623270807c04f1b80026439eac00120800a670061a880520a3f1401a6080a6ab000f088094082a1e50006f081e84f1000003a0802dc503a74c805cb6033c001818f5e40004030abc00180800da300cd2c809c08299170000cc801e03d008003c116580002a0882fc004ed83cf0002c0800133019918802e09e60a700000c8054,
  0x61a6d405fe308430000e09710e300001c800c01b29c00160801c19090cf0803e04e61c007204bfd00022084ae0f00009c80140c9e7bb000004801c0d5d2c00863fc8000030080252711072080584e48f0000e08007f700c6ec80100803e7700594c803608000d308003ad02e1b900a80802beb0a414880320cfd9c003a0800233435c6080685f6c90006c080052712d118804c0cd4a000182577f0003201ae6c002e08001bb16bf90803e06b42c0034145b3c01f42a316401720874ce10000c08570228720002c080139d001258800408000490800053a12e0100380db9100082080124100f8c480320848f19000038802e080cd15000174801a0800f2902a4b8800a080090500b43c801408013d500e8948052082b23b000558800808047890030988046180000b08000537f47fd004a080003b1334d8804c08010e72c2ef08008080070903376080a008228bb0003608192067d0401088cea640006,
  0x80051b02f28081da0806f61002b74801a4a05b8007008002d71b7a88801e08012c10389dc802c6c510400060cbdb8000c0800b5d08ba00801c0802f09000ac8800e0817d890012f48018022f5400d60800805312e10803e08022a300f56c80421d6d7000840809a91001078800a2e30a401b6080061f01b19880f00e38c80008020fd800180836f5f0004e880780804d0f00092880168f7504050a9f5fb8001419c010006c0805a2901c3a88012571d2c001608073f30043988012b9fdfc00080803ab70007b48022a8f330002608028130010f480661b6008002401f4b000fc0803c1f0006b880e4079d500190021690002401b1080014080552b00788080108264a00002adab14002802526c000c0800d79015804808c052d6c011208009770087a8800e2234d400f0040ec400160801f9d05dc30803008178030007b08062,
  0x9234000440812bd5000178801c080366b0124808012080062b003f6c80060801f91008b50802c080c853001e688010534b28001a04bd8400360284f8009c0801aad02bc00800c080bf71009de88030038b580036091354004001b054002028909c000c070d5c050a10003770781f0811a081a0cf001abc807e025d0001ec2600f800248c1da00112080653f003504800601f5f0002a0805815000c6c805472675c001e0d7b38001208005e7017ea4801e08092d7006828805c2a84200022062ed4004225f0c80078a59408000e56e75c00340b499c0162077ca00018080f8ef002430803c08acdfb0000488090080024101e64880020efe64037005bdac001408447f10003ec801208084cd000e7880340802d4902e20080300807597000420809c080c6b300478880140801b2f052ac0800a350dfc014a094a6f7000018830c,
  0x8003773abce4804208090c5000588800c0800ce500f960801232eb240018085b79b000054804208098b9000858811c0433d0001008018c11139708294081ba250013c884c80800cb38083f8807e707c64007a080183518e40880220a0b7a700000c8014080303b039f4c80062c37b0000a108f9c007a0802a7300bf7880247697c00034080004308008bf0390a9004a0810e8f00041c80a80802c870020d4801c08003f100daac800e0a9de0001e080229d001ffc801e0815bb10002d8808897bdc8004808001d30347b8802a080048b1f13948012080017b53c310803808cc60000a58eaec0032080467b0021c880d808000f1014db880cc034460003c080b2a9001138802a3b69ec02aa088ffd70000c083cc080259d0167e8827c0800517094a708018080001312f300805a17c78400089c9a6c003c06a954000c080038b0a71c4800ac544f80036080173305991c80c0080c7ff0003fc802608042190008e08010,
  0x800c25029080800c542e7800ea0275b4035a0dc7600174080057703c518800408010af02ed70805a1459140042080152b009a988038a8fb380004080078b0051c0802408001f7140f288054080fc59003db080062d93e4004e0800a9705bea8806e080094f1d461480be080732101b690801a08111ad00013c803a1d3da801340df340002839b250001e019794004a08002e300c6e080100800b57af5f00801409440c700002880ea61a90c044a1c00d00222c27d6c000a4de5d800c201bb1400d008051a3003f84802c56f80c006402a7bc004e1bee3800427e678c002a100001738b620801237c734002a08540a7000078801408002ef004c40801e0801d7110de84808a10dbd000c00822d000280800eef00e2e0804a01cfdc001c1a5e8400660381780018080035b12bf2880500838d950000588034081643f0004b0802a,
  0x801a050026a4803408013f300515480b6019f100444082edff0002788004080023900a4a0800248ddd4003a08003710c52988048a32bb800440833ae10005b080dc046a88002a5e0e84003e4518f800480801999001168804208000890f53d4800a064aa000140800bfb00ffc880360a0954003a080015b018cd88042080251300314480c21ed630002e16f1c40014080644f00131c80d608001bb063a2080060b55e40066080add5000168803053c178001a39ea4c0054411254048c08054a9003cbc80840301dc01e608000b301ee60803c08021e9003ea8801802969800d0080067f0afba8804e080014b9ed48c800c08013c30019748056141088005208000e908988c80bc50cdac00401d9ae40030019f8c001e0801871003fc0801e081514f0001a48018055764001e084acf30002b88072080968f008e14801402dde401328471d80054,
  0x800fef007d88804e08000136b394c8116085667700029080a60284ac027e0801f7b0097e880160807a23000b34813204cab80050081dba300188880ae58f424001e08001b703758080ee038fdc00de08005c90806e8801e0537240054080026b52b2f4804a68daf0000a07032c005a08009a905de88805007436800a801e938015c081d13100070080042a84a80050089dceb0000388028080125305b458802003eb2800421a9b04008208025e10353408186519d5c026c084bffd0000dc80a008002abc2874c81ce080de83000d80804224e91c0014080018d044824802201d07000260800d1f0a6f7c8072021aa000b20ac2b400e40e480400480801ac905f40c804ea8be98000213607c002a0800ddb001ab08018040480008202fcdc0002180ad8001202efdc00540205640156081281500020082da08017b90419ac80a4,
  0x807db7001208801e1fa56c002808002690300e4802402475c003008069970014f4801a028330000a08002a1bd9e348056137db00066082d5f9000074800a080009d08efb08002080082700e954808208006f100919880500cdb28009a6062f402cc4b08cc000608010b1008c5080be05076c00c20800d8b2c7b5080040638280006d444a4000ebeb7a0000608533cb00002c803a0802cff0a9fe080300803e2900078080bc26a388014206a2fc002c080a82b000a7c8024080127d01ad4c8022367ce000061675ec009e030f3804009583080272059294001e08030b90056f880285e39c80002080077302f29c805208009890660c0804408018c700237880d20800265165f94803a0c0720004a159a9c0030470324001607e480008408000fb016818803c0800071477300811408007bb016698805008007eb008b88805a0801a6903b2f48016,
  0x6339dc003a0801b7f0017e8803e0e39b401a20824db7000078814c080c3010013a08238081027900069080480800c912b63e0802419d568003e07b214000c02e814000c1c1a64005a0802419005228802808005b30a3d2880180962b8008c080031d19b1a0800c04ffd8003a080031305a9848090081b59f00008481380dedd4011c025ce4002e169ad001a0057670001204bfec0028080430f00042c801a0587d8001e674b0400120801b230008d880580327a8001207e084000208008330a5370805a05053c0072c6c06800be10b66c00620801a170036e8803a08004631f8d448036080355102200880600443b80228080078b03eb08810a0800e9b00115c81240804b1f00452484b208000e50b50e880280805bd5000a088030020418003249069c003a08041b7003f00803801f5d0002e0329c4000808752090000448006,
  0x802185005a3080540802aeb054e2880328a7a5c00400820969000d8c801a0577d0003408026dd00dbd8803608009ef82a1fc80d208458e1000228801a094eb29000014801e0691b8003a083677f000054801808000430407c4813e042798002a0800f1700138c800c180354003005b9d4005c0235040088080035b253dac80480801a7b00eafc806c0803565003084801208023dd0dcd58801e17e524003e0800c610014f0801662d0fc052e771228007e080047f08007790041f5007403a264000a0809f610013b080127d03dc004806a4dc0020080020b009c8c80940800a131037f48036080578900271880380b8588002808017a501dbc880ea13be9400fe39ef98001e85cbc4003c02572c0036083d8eb0006288064080003b080014b04e27100a243b23400140800737253e1480f40804f670135b4800e09dd80001c13a358003204a89400de080b579000178801e,
  0x8007ed3e4dd480482f05a4004208006f70022b08068080c9170002c08078082b6af00013081f80801f0d001be0806008120d70014e080100800107245400801e08000a330959480120800611007ce0801e49b75c00420800329004e60837407c9580474082af770000b0801808003a9004d2080120336bc001c02409c0018080045d3ae63c804284e3d00060080492b00e070802604ccc40034080051b008e7480360265b00048072f600012080dea1000894802421aeb40014073874001207607800340801709011040806c08065930004c880980813d8d0004b8809c080eb07001900809a08034c9031cbc8038388b8c00e808e584000602a780005a62e68c0048097a7c000ea91020005408002231ae0588010113838006008062ff003e5881b84ffdf804bc080e311001030818c081b6a30000b8800a800cac006803a63c002a080008908000a30f4c610028,
  0x3fdf800a408004c10077508006081d4790001ac804c7edc14003008099cb000354817403c624042c08033a10123b4807a0800b110617c8804e1182a400600b63fc00040802f290012e480380804bad002f9c80fc0cb8f401a20801c33019a88802c1daf700030085144900005080300801c2b009c5080240800a2116f6188010080017f015f1880960803199039d8c8066080013388b33080440b9ca8008411f740000a0800ab50b2d9480063976200090307800005c080cad90012f880100806601001e78808468cca0010a08082df003bfc806008007bb22b13c8292083190f0002e8803c301b300084080085f032da8801808d5e800381c23b8003a0800d030044dc804e080ab7300124882f60802f11009cbc81800801633000b2481cc080be09003d74805005f11400280810321001c1480140800f290607f480304d3b7c004818504400245370040016a347d8002a,
  0x800ddb01556881bc0800d6926e240802e080018d05e86c80264d5078002208da74000208003df0506b080822cda8c001a08049df003ea8805e9d776c0024080141b0065f4800e8bd4c80028147d0800626bbd0c002a0800773008d70803a0801a7d11c634803008001d3070ddc802a080049dd9f2a8800c9372f000720800c0b0e92ec806608331730001e0820008006a1bce2a08226080b73500039c813e02b368002a080ac5b0018b48008080ba5300076c805208004a98d5f10811408017f5020ad88326080af0900ae14804c0814077001a04805a0801f01143f70803008015290059d0800e0801edd00076480060809e0b003fc8800c08347d1000230801808006df3191c0805a2aeac4002810b324005002932c0006080004310027080189a09600004,
]

theorem S0 : RSFrame.seg 52065344000000 52065344998304 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000410410500115541114100555514455555550514551555554551554510415455555555450555514554515554514555555554555555514550555555555515555555551555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555554551555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555455555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065343991808 0x0 D0 7587 = true := by decide +kernel

theorem F : RSFrame.finOK 52065344000000 52065345000000 52065344998304 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000410410500115541114100555514455555550514551555554551554510415455555555450555514554515554514555555554555555514550555555555515555555551555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555554551555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555455555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065344 * 1000000 ≤ n → n < 52065345 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065344000000 52065343991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065344 <= b) (hhi : b < 52065345) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065344 52065345 RSData.cov b hb hlo hhi
