-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999968
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:21:01.656206+00:00
-- url     : https://prove2.me/submissions/bd8bba33-7ef2-4ed3-a8c5-30288acb53f6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999968. Every even n in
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
  0x7737ac024c08007270257ec80b808006c502bd64801a0803899011c608082022d94002a08001a308002d706271900300800c9119b6a8805a08034010063248020080167510ccac80840800e8f00181c802e08012730bc25080cc3571f80086080024b00718c800a02293801c208009ef9e41a4807808003fd00678c8018c43134001a08021c702f3c0803608086d700ab94810e08c8e27000098843e183eec014e23862000a82f3910001e3bd684002011808400843afcac00460817f830000c080242d29b80048028788003001d448003208007cd0020e480044bfd1400500805cbf0291c4803c23ccbc00d2090219d0000208010080011903b4c08072089627700005480fe0804faf0002e08066080240b002ecc80220804dd70036f0801e08000a31c14e48012080277300747080aa08052b100133c8030099fd4003c080010f1ace94808208001a354bdc0806608010a32257148020080931f0008a4961e,
  0x8020c300adac80840815bab00132c803008000651211dc802008012d1009eb484e0081251d0002e4803a03e178002408003f5003ab0803050e7d0003008004c102c9708008080059901064080a20f841c00840800a3d001cdc80a022b3cc00260801549014488804008282eb0001f8801408026dd001ac0802208003d100504c807e08000a7020100801e0805c0b00059480143d291400820800251961ed880cc9dce00017c080296f0079e880042f430000080833d39000050807c91cbd80054091635300003080ce088cb2b00002c804c089a15d00003c801e01a5e000140800a21004178800403a95000800812ea70003b08030080e161000190803c0800da300a2f8800414553000440234b8029e080d1c3004734807e08000a33b2650803e0229340090080644f00bf0c808208107b70045908290088125f000050801208198eb0011b48004080085d005afc801a08008bd01b290804c08ae8db0000188096080011b1dea048008,
  0x800335080035901c5bd007e2fdf100036080141b02c1ac804c08038d500a2fc8050080452b000ae480b408585c02b208030bf007460803c056a28005e08029ed000c2480140b0f8c005208010910010e0814c057f38026e02e58400080265b40082037788004401cbb000ac0804ffd002ef8804e57860400c2080119b000ec88186ced74c001008038ff00963c801408004cf54fb8c8028048774001808000fb04f2fc8030080076d0b0124806005a09c001a080095f38873080061c4ddc003c0b131400f412342c01b233542003c00804ccd0004a0809008154d30013408030080a985001d60800a097c5c00120801c130445688054051300000c080014b08c778801a255bfc00181bba6400300f03dc0046080611b008ec8800819b06800280d1f88008c035b600034080a46300076880060809c0100165c80020808ac7002f0880fa,
  0x91e2ef000014809a34a70003740229d8025208020330021f4808408037a3000d248012080371b00b398801e0fba5c002e9fc21000ccae8388003c08016a90083a080842288b8007ec0c5c40032080092300318880dc2b4580002a080017f217d94808408001f705817c80326f2540003a080213501af9480128f79d800545c2c80001a7028e40072028328004c770b50000808002b31535c0802a0807b4f00058c8066080d117000ca080940800ad92124d880720800515002dcc8126080166d007db881920807fed00846c81740296340366026550016e1bc2dc003608004d5034a288008080468d004358801899b3c8002e0801ac900648c804403bb34001e08009356846088006039a64001e0455800006167d440054146cb400301a006c001008005bf007914807a080076d01394880ac273600000c080004303dae8800e,
  0xcac2c006c08032cf05433c8056074f38000c08058f90014f08096042c34000a15b0d00012080021d354354801a080064100243880067dc13400040e166c006e1b867800e408006c5721c608016369e04004203c0f000300800515042570804a1af2c4001608002dd075330803813c3600016080061f23d18c806e080017b441bd881d808010c10581e88014054f80001c05b5480014c4ace00034081912d000c4880240800cb93c6bd08054080033d6bab288072c4694400980800a315f119482ac0b9164013201ae78012a122694024e0540f800960803611001cb4804008018130320ac80300d0f5c0012080010708002bd074e090036085e2370000fc801208013270803b8800201cc84000a08027950012f080f6080860900035480149a72c4005408195130000ac800a0800869537660804e1dcd9c006808044ab02259480283f80640038,
  0x8002331c9ff8804e08343a90000e4800e0800137259840803408008270035b88036080164500a224808417ea9400bc37be84001e080092f006050802802712000020800955002ecc8048048014002808014590348cc80061702b0009262e7bc00102000005b82da480260491e0000a082418d00006c81040805e13003eb480340804e91003cb4802a0800a61006d98800204524400460800de76edf18801e080032b18aaf4820c0805a9d00c9dc85e8080a39700085c805a08000fb08001a317566100b808020a1013b308006080033d027984804805fd3c00780801b0500384c801208000650f0000802c08008bd190dd880044d7c60002a05733c001e113af00026ab059c002e0801c99000af8801408b682b000040801c0801343001668802683e564009408001a30cf264801a0800e4b02f6e08030080011b0d4c0080e8080007103d7d082ae081fd3b00035c8472954bd0007e172ee400120772b000a2,
  0x808ba30080bc805a080049d0141a08034080103f308ec8800e9b0d94006c12e6cc0010391a4c000c362ff400d408183410006ac801208007ed0550008076258c3c000e08007db03f47880f008035330005f8801c03192000021b58fc000aa5a30800064de3a40048080003508000b318aefd0008d5f59c001609cdb000c0080364d0036f080025fa2ec01960804bdd000b40811a080059965d74481aa0801a230fe92880840806305001770800ca907e8007408008cb00655080ba0800fd9000f4481e60800b7b0039d0805e6cbd84007801a0ac0128036a24005808008e1d790f48060083acc900063c802c0800277034f4c804205bd18009408004c1064b0080140802e3301d828800c33a94000400800dd513f8c0813a0801a8900471483cc0ba5bc0042d135d0003a0800985003774805a08002dd0121c880180888861000048808a080026900af8c834a08136ab000250801c,
  0x62e17000180801b830342c0800606e604000e0819a930001d8805a081b55700010c80600803413022d6c80223f4ce000aa1d00fc00546d48fc00d808027770fbe4c81c60685f801c408002513c30208018080046900ba10801008001b7009ab0801e2fe6bc0012224730008602e744017808003e5012f9c84e2d7e6100022080bfd500027c802a0812173000198800608d8c4008a080023931f728801a080187d00628c802e1e3408000e19b7b4004208017cb121a3880300800101080019104385900ea2ab234000a1000047b0010080240800e4b007488800e879ea4001c0934a4008408a35a300006c80120804219007788800e137efc00f00800949001e7c804e108b6000a808006cd080cf082440802353075af88044a460c00046081909f0001ec823a1b1a4000e601a9ec001608cf2802c008017e10017f881900800a495dd3f8800608128d50003848044,
  0x805a6700147880dc080562f0012c0837e08000c12dc5ac80e00d0a3c015608365450005c8801608002590092ac801e0f65d0001a080d469006a34800608018f50a30f0803c0a4c5690000088042036b14005202073000060bd42c00180cb25c014a01a94000980989f550000108118957d20002c4f40d800820229440086080125f057b3881d40859d00180082accd0001d080067bcfdc004008005cf00c0548006081b54d000618800201e4e40016416718005a080a56d00366c8056080183502f73880181651280004977a900042080458f004a1c80360800c2504ad0080540803e2f012be8801e44cde402ba095a3801fc22db50000c081002b000438801e28797c00324df28800220800a850023f480ae080013908001cd09a369005c080ffd90033e080766f126c002a080094902f760802a0be29c000208002d7024de8800608473a70000648046,
  0x80038b05cc00801e06b374009608c97c3000088808408053ff00065080c606d064004608005cf002da88020024cc8004c08000e52747a0803c0802065055de880660800059080010119482d0002080108500492886c6402a3401e00b0a5c002a0c3b68001c080cbb9000a80801e022d64006e039998000a08002dd0a2924803c272c7c000c0800119098cc4806e0806c5b012ae8800a08000c508003f10269950066080004f1fa5088006019fec002432412c0072addf30000208000612345748072080cf4d000a18800408030b90008a0808408004250e19d8804409aed0003c0800d8700da1880463b90f40048080250700b8ec80966b0df0003e0fa73c008864f95c0054032a240044080574d027e5c80128e6b5000100801bd71e5a308030080015b026850807eab081c005c0801ef711b37c800a051d38008c0800fe9009b50801c0804b85028908806603267c00aa,
  0x4aac1c005405ab9c0096080259d006a3080e81acac0005c08040a9006de881f00800d550068e88386b28be400160801ea10021f08030038c70009008ae9f1000090807408008e900fa2881600803071092208819808022a30116e880260aa704004c0800985001bfc801e080582b0036a88008cb48f8001209af9c004044b884004208008ef01af40809e0805903004354803c081471900086c807e097bb0007e08361b700008c801208005b3004cf0802225f4940062080594d003818803a0800509005cf4803e08001b107f238822e080035b02325483720800a490d07c8801c026d0000d4080035907cad881480800fd3010d2881c80800da303a428802cc597e0000a08000671b0084801803d38c000c6d41fc001808021a100e96480145151d400460644a0000e1efb6c0052080183b220020800808033ad03c8f0801e01b1c4002e08002650360a880c0080006508005d10245b9005c,
  0x80017b080021d033b4d000e15ecd800407aa4f8002a080044500525c801e037f98003cbdefd000260805dc700046c8064083d90900009c8032265a68000c4e12a0003a0c30e400c843bfbc001c080fe09000e4c800e0b0b789000008800408006a1035400804a0800cfb0197d4804602dde0007e0802f81000f8480d8165c0c001a5000002c878f0c00c08006792607b8842a6de474007408080db0049f484900214ec002008137c50000c4807e0800cf709e750806c080bfe1000448800a08e3d400180c65c400120800aab004650803e0800779002e3c8058022a4c00020803a670144e080100832e6d0000c0803e0815e4500139c801208000b3086620807c08014a135b908800c0806343000f90801a0804cf102d8d48004ccad4c00060801e8f084288801814b968002c1189c000160830f950006cc8086872bb800240800095206fc08018080110500187080301000061380c908066,
  0x80056501f7d8802a06a4140016375918005a080183728e7148006240348001414d65000060803cdf00092c809c08000ad8e99b4806408000bf0770c4807a08069c5015890823808109b70001e081162aff14002e52a838007440e110001801ef80000a76a85c0018080998500b5d4805ad50588001e04d6dc0050080178d009adc820a0800223115eb883d208002330b3bc480400e8efc002467cc14001a550af80006db4534004e096fcf90000108034196ab8007231305c00360db10800380800d2101e9c880461a0dcc0006435f3000184537e0000e01b62c003608025070d3a78804c08001a50624c0805018000172269a08160080035f436f20815e048fbc0016080066500ce5880120802653008994802c024b8c00360819dab000130864008425c3000090804249b87c0012080b9a70001388020084c82b000388800a,
  0x16d7b40050121bbc006a336720002c0880c33000158822e08023d5005fb4800a08001af1035d8801808059f301ec188032080085f80a4b480360808fb3006448805208876fb00003c80020ca4f0001e045c64000a0803ab7000a208026080108544681c80280800cfb006c0c8224081d9650002cc819608007c345d47080e40804717007278805a089384d00006c8122080015b0696d08084117a7800180803fbf0130b88010080229100373880180802e1f003888807409b1a000600e56a0002a0930c40046b94f00007429000800a07e85c800327eda0c00480800905a86d6c80041c06bc004e08001670800481035641005c09d01800040800503026880803cb7313800960800da3096dbc8290088b5e300001c80120a03a800b42779300208080004908001df0bc5e104b00d104000060810c81001854807e0800b23782b688006217f14008c080048b0bc23c803cca72540012,
  0x8003550102fc803e08003c70099408010080003d080023b1021210020080283f045ce080160827f4d0003e4806ec6ad780034080ec2900147080600806f1700249083560801e2b03a67c82020800c5b007e00800e0801159000d3c80061251e8000a028254002a0800065080048b04a5b1006e5dc974002208037d5011430806c020d1800ec08021dd0230e0821603b71c0142080360502e9b0808c6ea41800280b07d80014080610f021c20803608007c93724e4800c3f25dc000a9ef1d8001e082a331000b7c800ed384f0006406235801da1aa36c0372080002b08002230647d100aa181514000a08053450091c880021e5e7c004c080064d04f7dc801808002950163a4804e080083f0fec40804a1a95340010080a7230005dc8054080625f0002ac802608b19010000988012162e0c006c080088313185481b003102400dc0801a211de0d4809e08006d9005c78801808043ed002458802eb0bf5c0054,
  0x800c9d897fa880680801a21001c7880608e38c800067760fc002e08001b702a1208012080b9cb005a54800e0801039005ce0804208052150014d4802e08012b3163440804a08101bf00055c802e3b8c5001dc2ef97802b008000d3034998806608285e5000ce481ce08008237bd290840e080457f000f3c80326029300040080016f035e50800e0803dab00086c801e134e88000a08000fb01e3e4801ec2d8e8001402228000062a47bc005808145d90001d48078080e9630020ac803e0c3958004645237c006e0804c790075b0803a2858dc003827b0bc00360800dab0696208012223684029208000ad1359a88668080d69d002978802408004cf00a9c0801c080202907fed8807e0800dc70015fc803e080900d0012708028080011b00ce40802c031648005841413800020b87c9d00000480720802065004130808e0616d4001812129c0006080094f0046c880081b48b80016,
  0x108e0400180800e7d0927e480029aec400090080ae2300016080520800c73003e94802a080827b0002288012080127900111c808c0945abd00001480be080346907f8f0801e080b041002b5c800808a0ed70000bc801608005292d0ca8804e08145150010d482ee080013908008dd01008100b429e60801fa541e6402100235fc01680866aa900007481020804193032f5080180818ba1001c0080040a2bb80024080394d037d10802408338950007f88018936d080086896f8c006408004810091a480360804751001278802008003590e7d58802808096ef0007c8801408149e10002c0800a08002bdb1c5f4808a0842fb500028880141775b0004206688400060231200028034d1000420837c1f0004ec80a808000c10c018c8194ba398c00f60bfc780124247020031a0808861000754824a107e08005408004ff648c90804a080280d005bb4802808013d5020f4c801e080011b08001511481d1002a080ca7f00012c8012,
  0x2c75b4019608006dfb1348080240802fd1067f98802a080838f00024c8042087f9df000120803842565000222b93a4007e32a75000120cdb9c003808001b108002e703421d0106996e7001c22b2fb402fc0814e67000bbc805401eecc00100371ac002608003b92a56808066021e9c0184081a33b000e34805c08001cd0c005c8030081538b0004fc801207c8d00018082b0f1000440801c025038009c3e9c10003c080093549d7d880b0086182b000058817a08008e10fff2c802e06c6780014036280000a094a7c0066988aa0001820d750003808004632abc0080580812e9f004170820c02cbe8028208026ad008504802e08000d3080024114b9c9001e080010d13572c8020080047f00e57c833008e363b00005c805e08002590060c08030080fdf300456080540801cb70299588014109fd00030080433300cf50803a0df9bc000c095ea400bc080001d08001cf50af15001c,
  0x80050b1a7c54809e0802ce3002368803c0800eb700c310806c7965f8011208039e501cbb4802c0fa3cc0108080362302825c807643134004be080c64f00164c802e080cad900025880680382b8001c081d07b00012080240806dcf00d8d88020da06d8001e0836a09000104800417a68400120222f0000c080025f006f78800e0804e170007048036080116300277082d6084618d00021480641f556400740633ec000402768400cc084d15b000414804890b81400244c58c4002a080085f1326d880422995bc0006080e3c50001c8800e080017504724c8018089301f00004c804c08010e7001b9c801e080062fd41d0880380d65e80024026d40003613df2c01da08482b10003a0800a08572ef0001ec800c0a28dc00020800095080009d3991f100940b6508000c080f1550005108030080154106e7308014080048b5b8088807008180d70004c880241182000018314e500092,
  0x800047072db0803208011f50040e4802e0860ba70000f0802c089eafd0000b880f00c660801545bf530004203870c002a080046906a038805c0440800028081d34b000330801e158784002c0803a130039ec803c0238540016080075500313883020ab46404780805a4d01155c8074080009708002690c2615001209c9621000008804c080094f182a6080080563f0000c0803c350389a8800418651000241efd68002c08000c508002bd014ab1001e07c4bc0016080006508001672d03490014080028103b600803404c548007a0802eb7027e9c80400800e2f003864801e080290500cee880060933b3500002480360599d0007808001b7114a80805408091850001c8803008001a5080022302f32900f205f3ec00640800dc900555c801a030008001008001eb080026900e869003c347a00003601dd84001a08c6c11000020805808000650f231081140800edb001ff881ec66f03000140823461000b188012172d440010,
  0x80ea8500248080ba0812ec90000d4804205ae38006603b47c00ac080045d18f0848210081d6f30002c4800272acc0004e08026f500478480783cde4c00160dcb480068c0c188005e09d22c100000c803808da1af000034803c080680901d00c80040258840026888740005802199001740827c7900070880c65cb17c036c0895233000054800e0273980010143b9800540a54e000180800251006570800208011c3002eb480420759b8000a08002dd00963c80b60801c270009b8800605095c000c080016100e8e480480f8d44046cdaba04005001e1dc005a07cf18004c084c1870000f08026265e340018470dac00244a07d4000608002950fc1a0801e080006b4e59a4830028039c00300f8494002a082f9ed0000b0803a080405d00ae24804808000e3080031d05c1b5003c0801475001584804e027b28004e08052eb00156c8006,
  0xb34d90001208047cb00448c811e08010b1002a90803005ddb00048080035b03d8c0803803fa700078532460001c05a5b8001a07bcc40004080003507a4b4801e2bd0d0001ab21a3400ea0802f410041a8807008013ff019fc880c6080305908f934801e1ada8002d20802635000d3480720800c11593758819e083f3a700059c80fa08433f70002e8808c2f2eb000a0080188f20a6f0800e08005cf01dffc80460803577001368815e080355100081480840808e690004fc8028081c8610000fc8056080008372a448801606786c0024080009d080013902112d004204ed50001410ab1800600800347007238805e4d8944001208e75ff000018800c0826b670001b0800e3c755c0052082a5bd00069080de04890c0032080094310f43080ee080025900e22c8252080285d00cdb0812c08a93a5000018822a1b9c7c002401a27c00284895ac002495bb54005a0800083125d908008,
  0xd3b540014081556f0000ac801e0803d0d000470800ccda788000a0803df3000aa484fa0800593402f7080240800f6b0017d8801e08017c901c6cc8010080135d1168a48054ac491c0024305c64008409957ab00000c80440d249c003a3c1d58002a080035b01aacc800815c334002431a944000a10fe18000ec8b2140016080009d268d10803008152d70006f081144f8c7802a80a3058011231683c002acd48800080115880000c3f3c9800fa942474010208b4b4b00003080aa1713d40004080032b0980f480020975500004080249b079368804808000e3011418800833258801ec15cc5001440801d8700d378804e03e58400640632ac0084070014003206ef4800e4136c9002b010bb7000ae080d42f0001ec800826aaf4002881c69c00240a734eb00000c802408000c5080021d081a45001a,
  0x8f1008006610391c004e3a7f20003a080089b00650480a8080017b00cdec801e17ec2002300805cd100cb00802a1060e4003035b42400180801b910008bc803a03cbb80014cf50800030082874b00016080100800115080014b01bf01013275392402343ca05c03b428d42401680818ebd0005048002080002b08001b1233679003008bb75300005880062562bc00f003d64c0042080663b005368801005cc88006e0b845c002209d0971000018805609594b10000148096081dcc300023080120eb1d40016414240000808226b7000290803608042dd003ea480240ea4cc00046fb58c004803192c008c08024fb008644800a080d2830011b8802c0800167020ba0802a08009770b6b84803c080127100aba4803c080061f109c1c801c0949ce300002480020802849001d6080d008385c10000c081c408003130967588064080553d01a6d0827e0855a1500002c803408001cf09621c800c,
  0x800251021614808aa981c00052978cfc003e0548600036789fbc005a79bb00036a0802fb3009abc8030080016f088b6c801e7e0f9000080eea800048bb0c10001e080076100f42480280800c890087b480860808bd5000368800608016eb017ee4803a066768002c0800dc9029a80801606684c01d405ca3c007aa28d88023834969801560806da5000c3c82a20f6668016c0802f4b00c4808030123ea0005c0800833056918806a080398b001cbc80b01410c4002408030cb02a364801e1709300028080001d09b0a080360826ee7000f9c8008055db4000a0802405017cd0800c081288001a3a945400360800ffb00bb488018211c880046080008908000ad01e51d00741060fc0130080de1900336c8290039cd401320d85900016096984014c077f3c0040080002f080008b3a2175000608021e50027c080a4178be80018,
  0x821a8b000460801c08000430a07e8805035a338000408007e10e8500800c0811fdd000108801408007c3001fc0809c080011508001cd03f459015c09e5100108642dc0000c0804be50003b8804c0892b00008080026b1b2e00805408114b900026880761938cc004a080065324e8d8805e08d186f000084811c5b054c004802e6b402520ecc90018001ae70001208029f300808480ee080803f0009308066080011508001a30133bd004e08021fb033918800c08007d31fb3f0802058c510005208088fd009864809c08000e305ccc4801804614c01c8080149f00783c81d409eb8c000e080159b016a50800a054abc006c0801a2300111c800e080730d00c658801e19f88c0042080081505a4d880c01dc0c8008208002870204248014594ab4007608023450ce8b0805a08001a52737ec801e0804ac50003c080080800b5d018a308108095ce4700002080240803a2b00e78881cc08005d5005040816a289894000c,
  0x442ce0005649127c001c08013eb000c0c803cd5d584001e021168006008047e1000af8802c1752d000f408a2580282080afd50076ec80f6cb1588000242a9c400100860f4700005480ce08079a3007c48802e080774b00468c807a0800cb9002348807e142514021606f16001780247b00050026ad00042080161b0c9bb480128cc40800ba0802d65009464803405751c00140801b41000e24803608000710a9bb88058057bb80038080028d01859880100808bfd0055388056080636d0006f480360806371006ce080dc0800aab8ba5f8809c0800493073410800c080486d0074e88030080085f31f5d8813409660b700001082f234b51c002608002390167608058080095f0b1390806058527000ea5106b4004801d75402520804043001a88822e0800ceb06300c800216a3a800640823cab000240800e0800dc704f33c8042080240b001760802e080008903ad7c8032,
  0x319f80044080be21000e208006dd2c54002a1bdf0000343c1a2800062bb06c0054129b04003e08008db09188880240800c77014aa0804e05ef0c016028e81c003e05d8d800a69768cc002401fbfc006008003c73152f480b660c8a8009608013df016d448336080051b0f5ed08088370e6000fe08003b903c18481aa0817e25000730804e080094f0a235c800a0800053149fa0801e0c8f040032064c400070080cee3002ee0804e137fc4004808028810042cc80123131d0003e04e50c00304f5bfc00880801e1702b6a4804408015bb000cf480161b5d9000ae48384c01400c1d5c00be022c38006808439550000f88006080943f001d5480a617db100224529b9800de08319f100013480c603ab20000a08006f7002dcc801e0800425021b70800c094d44f00001880360800a57045bc480c8081192f000a9c802e,
  0x801d091050cc80a48f387c000427fc6c00243cf9b400185e4004000c3cc51c0320082b30300008c802208024cb02a4f886960800fef3096848030080e189001434800e08055070208c0801e02ed440034082e9270001748036080015102b6508054080055d00e508800205d52c003648819800280804a8900be0880141509e0002808005b3030c30801a080023b0800283008f2d003c08040870122cc80100abaa4000e08135fd000f98806a080095900506480260800647152fa8800a0805b3d000c84803e0696b800460800871006d7480080ed884000487e16c0032080388f0008b0804e080015d0252c48022b7dc5000300fbdf000060ced54002a0814dbf000ff080da080158f10990480d60800259dbe3d0853c0fa328001c63c900026a0802e37000864805c1edf840046080045d02b098803c023550006c080013d02f178801a0800ceb22913c8060080172701412c805e,
  0xf692c001c13d0f40026080011b02db68801c08000c102c7c080ce26d35c01a8081b9bb000954805406a32c00bc1ed00c007808023dd00832c800c08009e300749c80425dc098003c8fec90000a08016f70b9d24806e2f4dc0006a0800d87001b0c808a09b5f8003e0800f2515ea1c804008bc05100006c806008027b304121480540800b5d005cac821802a49c03300b69a4000a8a72300008100004f0c95c0802801ffb000540ab8b8008a081196b00029480204874cc001c0800551012264808a1394e8006608017a50022ec803c080c95f0033cc804a08004931a213080be080017508006d300fa45015e080183b0257a881e6117e5c000a08006d9014e38803e8b93dc001e144280001e0800fd908c38c80340a33d40008203a94003c08078dd0053e4804608fec8001208012af00b874802a080010700e2b0808a0800eb101dcf4800e0803e63002660806a,
  0x874125000034801005bc44007e08001a520148080540800b3f00ec5880ba08374950000b4804408020e3000efc800c2bfe1c0046080e135000d98803008e33d5000048805606959c0024089b84b00008c842408021b50013ec821e0d7920014294f8e400ea517b18002018ad08002839b688001e02e374003e080044900f5c0803a080728f007134802c080bc7700079c8012082552f000fb0802e080003d0800089bdeeed000e564e1801fc08040a300c4e08018055b3000300270f000800518b0003408005f300fdf8805a0803fd3013e3c805014f20400dc08010bb2457cc8006080b94700105080020aaec40012083a325000088809c0804ce7021f108108080036d4b0f2080820809c9700a7ac80540800047b8569c809c026f640054080042d02bf7481e60e92f80068080022d02f708800a02168403320802593084bc080180af6d001320bfb6c0004021cfc0014,
  0x802cb30017c0801c0800ce300a728800c0814503000870801408b85c7000028805404ba60000a03d59c008608000f1017300808e081acef0005dc80022be32000280802e970174f0807a0800af1006614816e08008e900604084cc5ea8680248021da800d80553b800100669480036025374004808088f3000834801208a052b00001880140800b290a2b80802e085f13d000054801a080015b083f908028080006508001010448e100969377f400262c0d6800040818c07000ae0802009aa22d00002080240483c8009a080c0d3000c8480240800a93065bbc811c409594003a960db0001a05005c009601db300220288510003809c560001602c0c400486c15fc002608041b70016a88232133c5c0206034aa8001c08017f50b0df080a208026b30012fc80aa08004cf08144880a008069d300c288803e02f3cc001e080042721ad60801008004250039008032,
  0x8695ad000050800c0804b4900081880c408001bb03dc5082dc9c6648031a0800b110128bc801c08019791ff9bc802008069830021a4800a112ed800380814d31000118803a08000610281ac8032af4cb0004c0800ae505f6e8805608e59d5000014803408503ef00024c80140846d410001c4806a0800d4f15f618800c080110501a4f08032347e0c002808011ef0148d4802c78ee04002208016e5002e8080320811fff0007f480cc46484c00060cc0c80282088569d000064804e08002ef0d3e5884fc47172000126cbfac00260804645015770808e451134001a081bfa9001b20806008012c107e0a08046083bf8700015c8012c2da5000243938b800ae086ff400f82017640036080366d005b308004047688000ca106d0002c0805f6500210880100800067051e288044033df0000a080015d4a820c807408062db024ebc809a0812eed001ce080922c4f1c007c16a6940002,
  0x20ff400303167ac002a1d06700044050eb800d00800a8b071e08803603ca4400507ed834004608a9f0001e0801d8700168c803203f7100006080011908003c704e41d0004080035f0cb5ec80b40a5114002608004d588631882447e76e0008a0800b3f00e7548050080421900521c80180807a6500130c801208023950410688030260818003602084c000a08049e101c5a880186458b8006e0802e7900b08c803408003a900a8fc8294080335b001464803208000e3074338813003ab4801400b08f870000088102080151700e56480c41ef36c009c42114c003608002dd00d0c8800e082508100046480100800f31008064800e048770000608121e10000ec803608010c90079288042080021d080023300b12d002a08001251aeb4080300808785003820842a082b05d000264801828356c0036080183b00c390803c0961f8002606e80c0004080348100222c800e702d28000c,
  0x804b1f025128800e2f3d64000c080188f008f0c808e083570700019880620821ab700017c80e80795b4001a709bb0028e6dba040250080e6390004d4804e0800d85005e98801e080008b080031d025435004408001910184fc803c3ae044022001c91401b808000d34c01d480220803e23061b788066080044300bb448002020d58002a0802aeb0264dc8028028464007208008f5013f50803e0c06ac000a07bfc0001208163150002dc80a44b96ac004e09d91800766639fc001a080003b0935c8805e5c66dc000e080d247001dc0824c4e216800e4080006b48f4a080f608012cd005d2c809a0832da30000c08024080229d009a0880240800089b849d0809873478000103fa560007208085db00ffe4801e0802d070474c080960802eb700357c800c08002ef2987ac800e099b20003608317c500004c8448080534500843c802a08133330013b080fe3d613c000a704880001e,
  0x1c32000002080038b08007790042a5002832e074001801b78c01b6080060d00345080300808609008d908104c8b56800e408005db809f208088035a900032236774009a1a26c8000e0804601001814801c1742c400540ce0dc004e080009508005810370e1022e1f3164026a0800463067cb080f20801d2103a8f480160801efd000ea0805689573c0022122c10001a080028d005d7c802408005fb00836c805408029050041fc8072098308004e08014210164a4811808b8e310000b480080dacfc001010cca40012080098501519885a2841cf4002e4008a80030080026908003fb007729001e0802531002cac801e0864cbb000090803c080405d01084880200800ed10776c881988c78a801ba080f8cb00029480140cb624001c08306b300006c801802e4040008093158d000014805808003b33eb3d4807e24aff8000e8f5a3c00540301640066bf95b80028,
  0x27694011e032fa0001808014e700405081fa3150ec00040800151080078d00e4e5008c86471c002e0729c00080080745d004ac080a60801ae3000dbc807808005510038ac813a080181d007870800a14b1c40032080946300eab88196080002b08003b30648250014afb8540004029bec00020800347bf9ca8803c080002b7f06c080fa080004f08003fd08f0ad02fa0804b13008f58803e080d187002dc4806a080024b0407b8800e080048b161c84802e08009a90348f0802c08010fd32e5c8807c080028d008c40801e0ea534006e08011830337b8803c69b210008408061c9000a78819e080007101fabc81080836dab0006ec80b808038e100318c8060080062304f44c806e080286700161080e20805363000e0480b40d7544002608051b9033ff8802855a8c8002408260290006c0804a08003f1164f8c820a12d0d8019e170a4400220480d8000808052c3001fb8805e241f2c0096080086913aee080540838cfb000108803c,
  0x80079f002cf080160802f4d0a4d0c80b4080020b01d3f4805408129e30000e4879a08009ad00ae80800608006a304f9fc803005c36c00040983c4100000c806608048070267c0802408054d100133880080801aab0080c880a61ca8d400320802b330166a8802203264c0056083f86f000088807208a342900001c80340800b29020544807a080215f0007b88006080039731a6bc800c0863823000154800a08031990019508018080024107722080802437a0011808000b5094d108006080281b000bdc80660800f0d284268803026c5680114ad0a900008438700012c100f4803e4080ef9f000c2080160800a8102286c805a0812a2d003c00800202f8ac002408001fd0093c48028737304000c080cca3005ba4801e7e29d0001208058b50028bc80320801229005a988022080048b007cbc806608002650b11c88006080156700119480200800f170c2eb4802801fcec01ca080635f003cc880be173d2401080800737005a0c8050,
  0x919683000048809e4eee0c000c0800c9d97be84801e5f2988002e080336b008fac8002084e2ef0000588012080144500ac94803a081d2c100009080722610fc00209f5774003008001b1080028100e03d0016173be000084a5df000600abeb0015008047cb011fb080423ca58c00dc08073e700d4948036080060d0061c88062081caa500171480880801ecb000bc4833e087949500003884b40803cdd0618908012088617f00003c801e165b70000e080017508005a700e46500042ddd34001e059df0003c08010e7000d388002080004708002dd07b7b50076079f38003e4501dc001808008db01f1d480301b3bec00520800581008e38804e080817f00543c80507ecdfc0070080801500066c80626cfde8002a084a0e90000a48054856c1c001640e1b000300803cb500075080508070d000b848294000300b8560002c0fbdc800c4081b965000f00817c6e46c8000c,
  0x99e348000c0800043080007104ad71002e08000f1579e64801e080f1750064c8816208008dd003d8c80325296f0001c0800ce5081438801e081116d00027c801a07f08800063632b4001206c6e8003a080055d155e8c80500805f630038a480121e1a0000700805147012a20806e0802051000c94806c0f3784005aa459280442080281f0034d48192080002b85c7d0803c100248008a080006708000b312eb45002c0801223001bac801e071c90002a08039af002a2c80ea158098002a099f0cf00001480300782140078037b3400be08001f7029ef880cc5e6470006e0493fc000c356e24001e8fbbe00012115ed4001e92d680003a08059ff0017ac80140817fcb0000dc8082080079d0758a08002560524004603e070001a080570500646c8040c221c400ba080a1ad00199883380809cd9000dd8816608003e5004bb4822a088bdab000038818402e71000fc,
  0x30a4c01e65cb2280012081284d00250c80be0800515002c288038084a683000088800a08008c3052be48060091974003696ac980008034ce8006c23fc80003419b0d8004e9a347c0008938e04000a080235302b8488006080cc2b00018c80241ea08c00480800161bd084c802a061fe0006e08000ef04cb4c801c02a05400127c918801e2080f8c90004cc826e0800c11006ca8843e080179f0021fc810e0802abb006f908014080025f17b3588036080028d02659c8010087fda100003c800e08003591782e0808808002ef00a050800e08006ad008abc80183c156400400850440042806580001e072a2c000e01a8e80010080043f1f4dd8805a08012731884e480321881b0003408009d9005d48807aca505c002e08ea0ad000018805613873c0024281fa4004e083008f0008a8802408000610540e08018201eb00064080226301249882c0,
  0x5c0f800f408000a701e2708024091938000c021c300020080273501ce7080222a5e8c005c1a5acc009a0823207000a80803c0896f1f00004883c80807ebb000218800c080122b1c2a60817a692984004608015171defe08008109e10003a08100fd0002f4800c04fa4c00440828045000aac80342101ec003e10af380064638250000c08000952853d88044080017508001fd016b11001c080615b000bb8803c0800dfd001a40805a0478ec01700800d13018bcc8034080a301005ab4806c11f0f4000208009854f74c88036089aba70000d480b402e264002e0800dbd41854880ae4b110400c60800b4700afb080080800dab020e40800a08007ed12186c802a03a6680032080ebd50002fc80e4080348100094c82d40608f402fc11b8ec00100ae6cc0036080036d006f008024080568d0002e8806208001190155d480640293dc0026080230b000fa080663450dc0048,
  0x82520001e0865fd700011c80280d6494001402302400580800239012da48014453a1c00d20354d001740814d370011d880340800277049da0802602d0a40028080010d080011916bd45001408225730000ac806a0803fdd005dd8810e4a57dc00781a67cc00240803bd10007d48012025b300030080108700e3d084a4864c4800602cb9c800382cdf08007203af94001c0dd22c0042080358d0112c8804a03b38400122711e000b8207c30006869e6e0002808013f32e4bb0801e080229d033714803208136fd000130800a02b02c002a038a1800b408001f703f2a0802a1f04f4001a0803d1b01fb988090224578001c080189d0ecf40809e4615e401e0c67ccc00cc08029750072dc80e8032f0402f608004552c36908010022a70000c31be88003c0801aab041dc0808619c6540024312e3c005a,
  0x46f6c0028e08017f300483484087db0ac01a4080079f004e64806a08027370151f880020809bcf000454801010a66400060818569001a58801428b2e000280804c330346b08012091499500002480c0080094d49194c801808ffe3b0000248014047c9c006a08021c707740080124c8fe40012080c99d00016880080801dd70019e880280800a1300172880840a9a10005c0800955002048801c25bde00018083addd000090802408000f10d7f28801e080010759766c80363d4c400018024cf00006080507700bcc480120806421000ba0803208002f50e0914801c08086d700120c806e08028750008988208080015b0110588002080b11900429480dc08004d50779c4800208010251055d8800408015b5094a108660667830000c031cf8004218b12400183d9a7c00023fc100001005f82000303e298000860801f67027b5480ee080080f077718803608000c108005a703bab5000e3e07d00018,
  0x8001990ffbb8800c02310000080800313021f70801c08118c7003dc880682ff27800100800061028f9881500801d3f003bb88044081a863000ce08012081b4150001548016080b1110006f0803003183000200800c5f0020f080dc024c7800267ff09400cc08002bd00655c85440800871005ff4810408ef1cb00002c80520818d690004e0804402a3b8000c080002b0aedc0802204308c002a080cff10073c8801e01d6640054b187b4000e08014b701cb08803c080a29b003f50800a219084000e0f5800004e02fbfc03e8060cfc004a0804783001100803a0807207000f8480560327a000342d5898006c0806f85007f208050080e81b004c00806a08006170046d4805ad164a8001808082b10039788020168cf8001e0d64fc0046080008b03a5c080a82f727000cca3dfe8002a1bfa2c00e002629c001008018fd074a0c80561309e8015c,
  0x80000dbc6a60800c081fe47000198805c080110b00d5b0802415fd88000a080665b00e6dc8072089485300003080085b684000d00824d2b0001e0802608001af01c83484a808003c713b0b4807808004090051cc803208278a50009b0801e08058a90044848034081304b000144806eacb9b0002e0abe62b00000c802408003972d3834804e080019900ea908026102c8c007009addc0002174ec001180800c6d013b9081c8080103f0bce8080b40a4358002c080179b024ec080a00800f430c5e8080366874740018047454001e080048101630880020800097b5d17c806c0807aa1000d6c8046a9a0400044040a380016344cf40026080405d003d408090080b0cb000d60843e510d9c00040802f6f0015b48012080062b8fafa88014080341305959080e2abfc2400660800761003fc080020812e1b00339480b4087d6bf0000d48030a54e5c037208022250006b081b608004a308bb14800401f7940042,
  0xad22c00684ff15c007c08038b7000504802408005cf05a15c809c0c9cb4000e08020b90015208010100000708000ad9b4001002c08247850000e8804608002a1412e8480a208001610138a8805a0805b4b0035ac801217c70001400800053080009702ee8100de08004450039bc8186080010d1f88f881f8032378042406bb8000720856bc001a08037ab00120880820578c4004a080f73100049080100806be1014fd0802408000950244c8801e02385c008c0819c4500035c80160803cdf0147d8803e01b4e400b43c4f7c0060080016111289480049538d40012171138002408000ef0950d080c809af4000180803b5f031070803c0b7b0803d2083d3f7000424803a08000df727c80809c02cdd8008a0804a89004fa4816408047a5009e3c827c069d6c003cb4827c0030080061700be1c8016a398300042082379b00030c80360802287000a8080300803a27007aa0808a0803f3b03069c8096,
  0x167190005008004a31db4f0803a3a737c00d20812faf000c7880969d25040012080690b01f60880260250ac002e40c38000360815557000bc4829a08015830fd4a08030040c800092021a4c000a080057722d868846e1000059a37cac81e0041fc4000808001fd02c614802a08004c70062c8800c0800a6f004ff080100c8eb0000e55986400a80b95ac005a0802965002050804c0800d792ddf68802c0800e6b001f00804e3a7294002a0205100012363ae4001614fc40002601aa04000408004b1c05d0c800e1a855000b808006c558a4608030080017503d680805c08001010293a880b2083bfa700012c808608010bb001f5882400213b800d608004cf031ee480e00c1024003c0800af32e323482b825396c012a088425300009080207dd65000464657ec00320818e33000d00801c0800fbb348d0880240807b35003180802c0800a8b122b488052,
  0x2afa8800b8080366b01a05882720800c5b142d74800a08008330025b0800608001c10157ec8012067f800012080df3d0005dc80320816d7b0000c8800a3684cc001808011d7000f9c8008080029502ab9c80482ded5c00060ccf380022daa0cc001e080492b0393d880bc08056ff000b50802e08051a1001884801e03f4c8000c0801e1701d6a08012080314b031f8c8066081187f0000f0801e080010f0ae984800ecf4f58006a0dfaac004e079f08003c111ff000ea080061108008050027b500ce0802b9705864081500801885001ba0838a0805071000e7481f202580800040800f67001f20806e08005dbb9cfb4806a1ff2f0002008020fb020210800a048774003e0800aab0016608052080392f011694801e08018f50093c0811c32a7d800961a83dc00040801ee30079ec801451398c006001dee400340809caf0006cc80128fe0e0007e092f35f00000c80120800af36978c08048,
  0x5540b800060800089080028105df0d0012080022d0076c8802c080298f000c5080280801337006660800608008699908c480a2035bb0004a06373c013c0804f670026ac803008d0fc003208078250017808036080427d0008cc83fa09786001401789a000c60263ec015a0800053080032906c5a102840841d8000a08001c9080040900cd45005c039db4005a17c66800282108b8002008f95690000388010050ef8000c094e30001208002512c15948018080157f02f3ac801219af280002189b5c002a0800185080028d054d41009008023b10008e0804206b59c001208352df000328801633270c00ae08001bb084630804858b060001e08001011b96e480a40801271001e1c816e08000c5018b0081b0138ce001c80971ba7000010805e080305b0080f4807a8c8e20001008000ef080020904e841001208006df0be284802a080011b080041902f32900781ef618003e08093ef00037c801c025b0c0206,
  0x804ded025fd8802220a5dc0060086e2c0014699854001e43d980005e08018a70482ac80660c9e880128080c4a5000b68879e65a5a400b24b30a80006026634000e03dc60000614ee14001c0dbb4c00064f0c5000140ad0a27000008807008001a309c88880a408046e50014c0805a0802ab900395c800a01a4a800140876d0002e0800683113fdc803c080c9d9001554802a08000251fb528801208000df08001b710e92500180807fc900c48c802c01a7dc00520800c6100ef88800e08007f767d77c80060833e1b0001908082065d9c0002080280705696880a8080006d861c088016081e58f000084809694620004340800a9900d2388408093c3801680e0678001c051a80006e04516c00360d9fb8004e08016f9145fb480300915feb000044807e0cc8c0000a048c3c0006c7fce0004833249000067dd1440006,
  0x7245c002c08008ef020f8c809608229510003b880728c848c00642c83d400500c6434009a082c7a10001f8805a080040714438480602e1f7c008606c80800f6080101f0010fc839c088fc89000044810603ea4800b421e79000ce08008210a803480a0084318f00003c809e2b2c680060046a08011e08027770006cc803069513c001ad37a38002e08022a3007a94808608023f304fb40803a07eccc001408076b500122c80525821800014c0d86800540800dcd08da10802a041bcc00400216b400066c3270002a0805c3900327c803008774b300003c851e2800a000a2c88b5c024c080032b02d62c80ee0800f310045488014080056563140080660800ce5143a5c8028080035901c0d4802079013c00700a59b4004e06ee98003046fc08002c0d3c30003a0800a9900e79c8024080061f006b4c80a41d1b0c0042,
  0x805a1700867c803008002c5080059f0096b5003212f638001c0dcc50002408ef3800080801c4500b368802e4118ac000e558f80001c080009d642558805a080092b943c5c802a493740006e081237f000284801c3201cc004a08001859d7488801c4b47a0001403159801540fbeb0020a0802c77000e04803209f7bf70000088006085ef9f00006480161e732000021c2274005e1ceea0004201d6f4004a0f21c80088880458022a08256c70000c4827c0802b13000eb480300800d8d0016c4801e08000a70154d08082a1937c004e02b4d000142987180034080004f26766081b86245b0015c0800595288b3880181bef98004619e47400c602e8f00098046fc0002e080003d08001a5094585004e0553c8001e35f514002a080006108000e9205699002008052a5000548800a080a7b10021248002080128f005b60825c021bb800de,
  0x8000650800241041ae5005a08003df10c620803c01a208001495cfc0002866de3000560800c0b031034807c08007273821f4804208000a302caa88060080015100d398801408148d50002e080780802e190198b08022422904000e68fdb0004c0801d41072d6880025c77f4004e08c9887000058807823f5a8003408000b36fe280816208325c900005485d80627dc01ea071778005a08396310000b4805408047bf02eca48044080b9510039d4802a37df000024080071f00fc58800402f010001410aa980004791b80002487a218000e080015d00ce74805408954df000034803440f7ac001a08001df51cc2880040b32b0008008014cb002390800a0800e09001e84805631ff3000180803b7102f4a0806a085014005c08001250871cc81a4080312d006cd48234080040701328c81f2080015d08001610137c100760803857000654840a09269ad000040802408154ab000208800a0803925008d54800c,
  0x800c95004f5c8030080076d00de548024ba93b400240807759000ccc81a4080067f2879dc853c07cf1c02920800a6103823880060800b3f08b134802a0801c730db1c88066080591b00b7548006080045d0683408002080020b008c8c800a5c8ed8001e267b0400080801a870420c48066ae4070005805fa60000602387400260801a7b099ad88024080152b000f408072063cec004c098db3d00000c806808223d900081480241c597400061b78e0001201c4b400b4081bd7900019c80c6080021d33579880040802ac501b600800608251a10000b48026056e580066080091d33f964803a068148007408afa57000080809c08006a100a7f8816c4671f000d80800b570387c0810e0b1e7c017008018c10031cc837e0801fe704bef8803cb0519000240801aad002f7880540800b03020de0801c11b9f8001807d058005408a49c9000090801e0382a400e012b42c00a0,
  0x8002c507552c8088080011b027e4c80f6080013346fed8812c292c500026080030106f2bc802462ef240030140fa4009c1bb9140022080305901b9c080300801ae3060360800217e7d400420800137ac97c8800c08007cf098bc084bc081461500035880240800191062a808010080e4cd00012080601b04e000840bc6e8000c080bb5b0091808018074bb0004207241400c808005150221e482ac080473500515c80f408001cdcc78b4812e134ba00006081106b0018ec800a0800d810034808012080042504c0bc800e368cc0008a08006f100274c803c01f70c00283d3fec00300800c5f903a8c80140405f400647b60cc004808000e508b164803023ba4c002408001f3190b9c8054080477d00c45c8078c7101c0074019fc4008a0dd4980010080011b013ea8808c085d4250001d0802a08004551537cc8018080008301e46c8012024c5800883bbb480006,
  0x11610c006603bd4800060340bc004a0800b6f00527880100800757080e0880a808026ad006a988674080052f020e90805e08334ed00006c8006039dc8005a080121d01c944807a080457702aa00802e8a8afc0002080047f01c16080160806065006294801408d6ae30000448006080f4af0004c080520801945009ccc800808000b3080025106e77d00400801a170046bc816a1ca4e8001cc71100004808001c900ad1080264ac44c006c0801d1b001fcc8034080033b0cd5cc80e408015170053348168359094000c057324005c10a1c400060800bfb105950805a23e81c003c01c55c0012091ba000b428e4d8000408022630b2b30803008d9f0003e083c733000124811808000fb0800293087edd024e0a4cac3000008800c080056501c0d081e4344e08003602b2e4003009162c0008080473903b1f48118084764b00015c802a15fa680048a004e8001408018f500ba508006,
  0x802c2300f840801a08082850002fc80348681ac004a080069d004df08004080458f005778800c0c0990008408006cd00fd68803008001750232088036bb9614003c0803fdd040dac803809720970000148022021db000121f9a9400484815cc003cba0d2c00060813a2d0027d8801e08037f1001f2c8002cd4d2800240801b9d0c61708004124908003c08155fb00183080c638ae6400660800257021948801206606c010e5eff38014a08006410800649002db5011083fb0c00faafe390006c08004b100b568803208003df00cd6480d008000b5080033d03e1b503624d99b0010c0816c61000108802a4b951c0008080acab006b9c80608c8414003c0800de703e17480840937899000014800a0800c6d0160808044991d9800881b8ce800300eef68002a14c574001a080037704a6008018caddb000f629d164019e0803f0d04f92880041dcbe00036,
  0x80024114838080780801381008970801402b34800060eb8d4000a0fa1b8000201e07c002862d3b400322ee0b0002a0ef174000608001f3027fb0800c1e3758008e136c5c008a0802f0500ec58808c080c7070004f0808e081f10f0010d480140856af10000bc80100801bef04e35483ae5e5cf000fc08024cd002088808c0800acf06ce00805e080164500123c83020872dbd000040806008005a700b080801808005cf22843080220ea69c0014080ecdd00068c800c080042d014f44801206f23800880800cb3002868805a08137b90000cc802c25390c0076cdc26000cc08038cf016638801e08000e56883d4804e4872f0001e0802225009564801a4c21c0005408550f1000038802a080ae2300a0ac80220800371010f80803e083686b0002e48058113c64001a080051702282084d408049b5000de882a02a8fa801ec088afe90000208030197600004e01ba1c0052,
  0xa0820001860fa10000aaaf5ec00d808581c500003c809804df5c007e08125db00374080180818d8b0003508006072cc400b8080195b0016a4800608021970e8578807408000e90800551028061000408003f500646880922071ac0262080051b0c51f081ee080a29500985483d00b02ec005a080047f01548080861e2d7c00280a13ac00023fb1a0005408000df6cea8880040813fff0005d0800e2a6464001e08003f1015e98801c100002b0800047069961000e14ac3400dc19e35400080803e29003b8c80160800f2501d370807e03c294004808001390526ec803e080098500ba3880d60804bd9011f7c801a08161f9000508800403e5e0002a08257f500056480020803833003268806a0800295038d3c800208000430800805057cb100de0800c5f015f348136080218505db5883a84097880074671b9001c8084fb290001408172080e2ab001eb4800e83b9c0004c0c91f800140800b1b1ae0008040,
  0x221958001a080bb97001934803a08005b30b625080b406c708005c08002bd0ed7f08012527a14002808005e72005ec807ed45f20000c0812c49000168800808019b100738880a6080076100ed0c81823ebf480216032bc4000608002770dac50800a0802e6f02ea7c800c0800281012c24801208000b30f8160803c0806e4500f70880660800649117c0c808008001911ecea480300860440064080006724513c828e0be518017a0800107026e44801e11c178006e0800239006824800a08ab88000808169a5002f9880180a992b1000008802a0800fa7055fcc8004d3d7b4005c04f894000c3f8f3c007886c404004e0800727507580801c08002dd10d9888042038f4c003c6d6c5c02d69bbc20003e06498400b40803307000a24802e080074f01b1e080501afd40006601fedc00ae0801b2f0072088004080432701485080489d71000008080d4890026b08048,
  0x7514a000963d464c001208029f3006390801208003ad0079a48030023a6c016e20b0500398080025f649040815a0800abdae89f4803e9a355000280803173012b40801a0818edb0000d4802a11e6a8004801c26800100801d9f02dc48800c0802531087c308026083829f0000ec800a0802da901803080140803e5703b518804c15f8d0000e080b91d00025c80400804c33003a44802a6692a0004e01c35c0030028a64007208003df00930080a40800083080024105952900900804ce10096b880ee080adf90001a480d4324d04002a08007cd006bc084b408007f70054788132080003dbcefec806cdbd164006608004550972f08006465744000c0807aed0030b48044094e613000014810c995b44000608523f7000180802c0801bef001b88800402f0a0000806a27000120815a9100028482f408816d900001c801c371b14001e082c4970008d0801e08088a500306c80623b0c90001c,
  0x31ad780074080018d07bd60811e0aab440042027f60000e0276ac005a0800ec3007c30807c080a4e100dde8800e08002f904909480a00837d450000e4813e080899b0003c08002081348100032c800608003592e051080062ea164003c0327ac00120819ce5002048805a11d31c0010834054009246a83001f808002830800305005fe1000a1b48fc059008005db0d5ed480640ad0640050080363100248c802e0805e2b004e18802a39b28c00120822981000090809615a5b400023ac780001808eb1b10000108046080045d01a3f48036077418005608015b5003364802e080013907d550805008039790032f0801e0801c4b09dbd4808408091db00838c80060800281080035b00b621002a495d04007c12551400260801d89000e48803008004190190288016080109d010fd4801a0301a80084080195b195a0080160808af10042848006080030101e8b8801e24102c00aa0800fe9001df8804c,
  0xb89e1c004e08004071ca74080400807e9100024080600c0c0000cc08004eb087a9880120801a7d017304801804695c00b0044a5c0022080013d016830800836922000c008036f70006a081da69b654031084ae84028a0e687800600875b4500005880ae028b740078068c240070080bdcd0004bc8024048684001e080843b003e58801e081ea9d000a8c80d4074b3c00300800737095dbc80761000025080002b61c789001a080f7b10050d4801c5f04e4000608002b3080035f00d861003c08bd923000018803808008a51ddd588088080fd510026e88068080220f00857880e208002a127e82c806608008e113d538801a08016cf0bb91c8034080004708000973f780d006e081564f00109080d2080006517e2c480d20800dbd0cfb98819e0824e810000ec825207d2e802da082cf87000864807e42bb38002403ea30004e0801f67098844801808138c700264c80320827ded000940801c192828002c01d9b00094,
  0x80017b00f0f0800e143dbc001006fb1c00441438840088080d4f5002e14804a102f88004008009250049c8814c4e00d000dc093fd80396d5f504002405667c000e09eff25000008801c0546f00012080e5250001bc800e080026900847080100816325001830805c0dc61800120c9d9750000048048607bec002867104c0162080021d05dd5082ea2ffa94006c08e29e700005c80280803659012eac8002084009f0000508030b942f000d60802b6f023bd48042363cc0001a0801bd7000a0c80300464a4001c08001a30596648026080052f5e0e288054069d000066b20594002808114f500078c802c088008d0000f4800a08022e100b80882541b6d1001da90e47c003417802c001e080122315a428805ccbdbc0004e021ebc001657b62800480809ef500646880260815805002ccc800a0800869978d6880e4080001d0f4ec08032,
  0x571c140026080026b04061880d6081d49b0002dc80960800923040a40800c08002dd15946880060808ee7000b04802a2af4080092080008304906480e208006bb067c20819809297000ce36565c008e077628004ea9df4c005407e00c000849cdfc005a080ab71001bd080760801d3f1783d4806e576bf801ce136d0c02e26b952801560808785011a4480580e56ec003807d854000a082acdf0000d88008080247f003a28800c055040000a0800f6b460fa480440806c7700028c8024080125f00317c8040743ab400420801c330068b8800e11fb24003a0f53e800ae0fc114011407bc3c015208004430054a0802e01fb3c006c2f24dc01280800833414c14809a08000a30257e88038589b880142080022d0431ac822a0802ecd001f608028080003d17e89080740800a631ea7a880721d1fbc000408166850001d4802a080667d00bec8803c,
  0x8c45dd00002c8004080083f0055bc80660802b7b06b6708188080121d0243a083c01d2e20006008058a90003e0802e081c73500114c8024080ebab0004ec806c08260d70001d480f20800053c3fc8081b0080166f0027a0804608013bb007ee4800609ab3e700001880420802335038754804a0800097080033d01c9110052349af4008a0888d6b0000a8800c0800251007da080b40801003003048802006e1980012080093500f2bc802208000fb08001b7041011003c2643d80012b5f4ac003e01a9d80010085db93000078801ea6cfd400680a1f74002208001fd012c18803e0805d5b00042481a201d4a8005008718b5000128808eace66c001ed43190013e56b7dc013a02fde0015c02217803600809f61000998801e410e6c006411f5d40008bd937400c6080143b01bb98803a0800251060c6c8014485e9c006a119e68003c0bc0a00026096da3b00001c80281724040030,
  0x80006b073668802c021eb001d4035a5802767ecdc402d60835b49000130805e0800805c884c48006080c6cb0053288002084f39700008c80542362c4005402a754000408001b702fb2c8042081ca3b000498808402db40003208002330800355007595007cdced5c0036080d247000a0880060802d8900057c806008059d10060cc80121f5b88008408000ad080022d050a010102cc3f5400ec0801a9309872c802e0805f110162d8805c09c7d9500001080123f299c000a081ac47000ac8808c7aa44000ee7a8f2c00320800c83042f8083400800151017700803c082b35d000078800208005cb0035cc815a529470005608032ad001e1c804208001f708003d100ece1009a08005932c37e480ec082719f00006482020800985011d90804e256704001a08044db00dcc08010080041b23d12080680800be90a3cd08040031cb0001a080045d034324802458b5cc010208020c50137308006892b04005e080018d02a3488002,
  0x802b4f003c388370020b38019a9f67fc00340808c5d00273c803852a1340058080b2c70002648036420c3000304ac4f0000208ab76700007c8006080121f000d00801606dca4008408017bf000f84812808113510010948060080041b0088b481660801f9100423080780ce70000500801855006560802e0800ab50039cc804208017a50712808026246c1400060898ed50000e88016084ef5b00003c80620800c91030cf880f411c49001ec08051d302c328800e0802c59096bfc80a6080015b080034700c81100aa1c1b9c00ba080013d08002510e094903640d9c8000025ba48c007c2670e400323ee2a0007e2d1694002a0804549021530801045d7d000320818aff00104c802a42c1d80012080fe7500304c80161b5f58001e17003400fe588d30005808135d70000c08008b2aa7000349610c800120800b570149c4802012e26c00300387ac00be,
  0x80025708f790806ed8b44401960800223084eb880846a81800132080263500077480ba0431b80120383ec802c60c9254002e08002d70f4c80802c080895100e0688066081f07f000164803642389000540800ffb00180880880825ca50000a880140800b1b0047f0806603d61c0016082c8b5000198801e03498c00bc6659cc014e6b01180236080028d016c24803a033fa800140805f27000940800a0fc09c00060801607014e20803208063b3004054804e0800c5b074de080880731d000060589ec00720406e0006e0801079008edc80c078cf1c012c08004d5003cdc809608003ad010f408172080260b0e1a1480260818e1d000470800401def800fc1a9a30000e0d7efc005e0817deb000a688024080006108001390454b100500800b6507aef0800a0ab0fc00561c8ad0002208228550000cc802a0edeb800a832ed880014080016101d8008144,
  0x803c43005e0080fa663f9c001a10e788000485e2d000241f92d8001a0800337615f948046080de59000bb8802c08015d721c8b080540808bfd0004b8800c02e8100048080e537000d6080160819eeb00117c808c0492bc00041262c4001894932c0032080267b001340800a1d7864009601aa0000600707400042080007108005d5039b05005a0803c110134b8833e0800b93001d14823402179c02d0080878f0143148004080063d037c8c8012180000508000c1d37e9900180801f670024a880260807d75003224806a080aed1002e98802a0801a4d014d0c801409193890000148078080dcf90054c480d008009f70c1f74800c088c05700003c80b60800647b91e68801c08368c50003c0801808a9927000030800612c7440032040f6000220802c9f004bfc801a01ef28001c0febb0001e08067cd00159c80900800829ab8ff480b60ae968002e064dac013882e77400381e2f24002e,
  0x4655e800480802c1700055880060800bdd7e4adc8044729574002a0220100016080529300ab84803c1ebc1c00200e4ecc0094080009d0cfd5c805a0819c81000cf080327ad2fc006608010731f79c0801008002a500f5a080080800101012d3080483800002be77a6c06c062ee80054084098500008081660807589000294801e08005993e4978800c080326b05616080562fc6bc008407ecac00a0084b88f00003c812208008bd01614881d80acea80114d5a65002fc0800a811b7978809c080be2700476080a608027d1001ddc80a41be6d4001e08002bd103ff080160804945027894800e0558c800060507bc00840801faf000ecc801008344dd00033c8054080148d003024805a19e7f80012080c77500344480a814e854000e08015250037d8817a08016d31bdfb480520a353000b40806dcd020208801a0807393000dcc800a08001fd0425a0803802b0d0013c081e3530009d8865c,
  0x8012fd00850c8066080770501a800807001b2a00012080fcfb004e6c806c064884001e0800d0f04dc88800c7ea470000808001010544c0800c0811fd1001d78800c0800a6706047080060804e9b0014b480462ef15800080800ce3026fa88004080848b0026a080081092d000161108ec000808005cb016cc480540804bbb00ac0c809c08207610001048106081ada300010882f4109d40003808003710047b0803608002f9030de48018a6f24c00a608016250ca728800e510a6c0046086fc3d0000c080240db228002a09234c00680c02e0b0000048094080103f065304801a2e6dd8007e08206470002b480720806d390105088004080477d000750808a080014b02259c82c602c150001608003b9349fec80380800a6300279480c463c2940006080015b76674080020802ce300727c8006059a500006080116301a9bc8012080008b080075702ae010064080d27f004608867e0801c330137ac8030b96364005a,
  0xc16bf4001602b440002408199270002588014369d90001c0c9378000c0807967011d00802602027c04500207bc00c60939b80034030960002a1fb5ac0036080036d02f1608072080043f00cec4806223f7f800523b4774001a08005bf05fae080100800137243cc0811c080786d016268802a08003f516295c80f40800b5701a5448054080317300b63480e60805d650014d880c0080b39b0001b880de020804001008006f70050948048080033700c9cc800c080933b0084fc80120800f0d079950803608039eb00414c80300a9ef9900000c800c0800c41004aac802c08009053cc4fc807023f0dc061a08065c500b8a080300812e3900050080ca08005274f2624805a0800955003618804e08009077b0624800e08075e500fe00801ca0a808005c1f6af0001205633c001cbb6b9c003c080002508000531e657d001e0800115029400802a0801ec101c6148032034f48000a0814a2b0033248134,
  0x7bc2400420801ce100b2c880e4146c40016e1c440c001408014bd03fc4c85c43eec94006a0544200030080e2cd0030008002080029501b6d4800a08000432007d8806e0f143c0064be23b400140805d4f00134c800462ee6c004a0fd180001808051790013908096551b0400344814dc00120801d990088c8802608072cb015784803a08065b900055880501f7ee8023e080465d0093fc802025f73c00ea115d3800420808c27001bd480d20801af303928080f40803805001908800e08016130019cc8094041154001417f3a40048581d34003408006f107124480bc7b206c03460809a57002a30802c081285d0002388022a6d97c001a2061e0008208008cb08379c805a0800223010d2880541ae200000c081b28001e0800503041b2c823c08030a30014ec8102080038b00e8308012081196b002f24805208183b9000528801e080dbad0001a48020,
  0x493b940016081b42b0003a88056540c940036174380000c5cd218001008000e508001850a291900320806ebd00431c802a09c41000be0801297128f948014039a04003c0801d7d010714813e01f018000c085dbf3000260805208005ab08007d300399d007202314800140806ae1012cb080428e0b1c02880837a890000448438c685b40010c2781c00d808001d308006df0094bd006c08007cf005784807e0803e81050388807a2ae5f4003c02989c006408019b100b8ec800c081b72d0001bc800209f9b53000008800a1c293c003c2a4b3c005008075eb0022ac800408023dd00aa1c8042080003d0da880801ab1529c00940803325000504802a08003ad008f70800c500da800020804f6700098c802e233e08003008000350835c880023b707c007c08da71d000024801208efc51000048800c0800313011f4080240836bef000618804e080021d19e69c8104080008b080023311f4ed00104517340054,
  0x804a5d00714c801a080108719dc088006080a8fd00a364802284bc88005acc3aa40024080152b04e594802c0209d40052080003b080004f09768100480800cb3093bd0800c0848eb7000048801208000d301b57c801a080010108002e7066981009a0d259400140805e85000664802a0808e91009bb0809a02df9c00140c402400a208001f708002bd012431043c2a36a800145fefd001022293c4000a08086f50021d881020805c2900030c81101531240034080063db8b714801208010a5069af8800203661c006c0804fd9000b5c802e037bf0007808170ff0007e08156080370700daac800e08007eb02acf8801283dbd4003aaf4c40003024456000e60801511009fa480060a62a7b00000880b8082c2ab0000d880ce080139d003f1c85ce08001e7cb44e080c60f105c0014032a2c0016082166b000780807209500ad00000c800e0dac8000360800dff24107c8028917a0c0024081681d002f04805c,
  0x8003d10a3df4801402caec00183f5684002807941c00240801f67000a14803603aef0006e08020e30cbe0c80a6080169f0009d880842acae0013e0807edf0068c480724b990000ae080004f2c64e4800e0805eb701c1c8804e08047c30385f48018087b3f10000c48022080a243000858801a0807a27004f3c803a084ed0002680203c007802867c0058080137b085284815e8cb40804e408035bf001fe0801804bd5000740811fed0001b8803c04fe700048080085da5a240805822d850002c080012521396880400465a8002008008dd010978800c0801bc5008420801c08000c7080023909d4b9000c084206500057080aa3d69ac01983d98ac001803632c00ee0800223035b80800608004cf2c1024801419430c0046080092b00cfc080180800cb900123080447a7c6800d00804bf7028e7883ce1dc7f40292060b580080081afbf00009880840816a00052,
  0x80138701ba8880360807f190028048016065a900030080004f0444f0802408001b7682fc8801208036ad05949c80120801c330113a080140854e830001b8805808002e3375018801e3b24340006080008308003fb03e28100360814899001adc80020800b51032c30802201a9ac000601c5c000360800647147294807e01c18800d4033fd001363dfd7c0192253620000e083747b00047c801e1c962800820801d8906150c805a0e3d300284080044502180880a604f0d40042080006108000f126ce09000602f904002cac0f64007608b0041000018800c080031d049ef0801a0845e400cc0801b4113aa1480ee08004cf0176e881820c413c000602b718002202fc6400020a39d0007609ad1f700000c80687bf67c0060080033d01fdcc806042f63405c2080007f03135080b6121c54003a1276b000060801625001b0c801e11d4f8004408c6c01000020803a,
  0x64167000368d519c003c0800757024354800e3a87900012082fb6300006480700f40a4007e08001071f33b0800609f45a900000c80f81d8c640154a276bc01521925a8001e080033db76344800c0a5af4000a0801fe7072ae0800c955818003008015c50960a88006080250700b88c805008009350f866c80420272d803060800bdd0030a4824408003b908007cd00612d01800994fb700000c80300804aef0007bc803e7da5d8004ec7a024006c0801e07016a9c802808007d3020fc4803e091faa1000028805e0823e430005048006080037742d740802c080006d0360b8804c08015cd037410807a0801cf306d30480100800a21012204800c080063d002814800828fad4002e0800e71009f78801208112ed00018c80840913ec00720819c45000378808610003f50269ec81fc082afa900012c80900309fc004a04117002642a78f8015c08010a500259082162091c4013e08056d50144888090,
  0x27113001aa1e39c4000a080052f0540a8801808024d701d118801408042190006b0802e081996300018c80242cd6cc005408000a3080015d03b49d004207662000540802429007158807e824514003008001a301eeac802a08001f72afd98801a08006d9010fcc80180a04d4005472064400048a018c001208003cb00915080720f9a2c010a08029a100101880a2080279d0005cc81380800a751fad948180080132d099b5480f08cd5a401da046f90003407c398000806de88001006d3c8002a5bb24c0018080006b05991c807ec2170800120822dcf00077480de080010f0f5e38803e08000c5058ec4800c0810b5f00010c801008021e513c0a4808a080b8bd00051080182edee0001a0801a9304961c802e57711000366fc81c00420800a7f002be080064d0db4004a020e00019004d9a00134080458f0010d88160057d9801dc080021d01720080b8,
  0x80006503327085b4080010f3690e881c2ad86e400700c55ec002a037ad0011607e394003a2436f000b60803d7b00490480100ff96c007422f2ac000a0800f4304eca880060801d2119c0448008080164f0041bc80540829f4b000214800c038a4400cc080384b00b86c8004088270b000024805c080829300623c803a081cf99000840807e36ec34001809c200700000c806e08483c700003880fc0d67c005406010c00034083df5b00061880843acef000240801223009b58804a0a2944004808041ab00cd0c802e08009a3007b488026a6b7f4000c29a20c00220f31200090080008b251dc080480801f4901329080e40800d8b004ae8801e0253bc003e0800c5b007d5080d208003a10eb47480820800685039a08802c0800d4f2a569080640800557007f988042080148d0f1af4801e08000c1015b58801847d79800da154fe4012c0805cdd003284816e17df700450,
  0x814e2d00036481e05bfb8c080a2b07c8001608060df01e774801e21ee20000608011d7013d348024080044500a31480140c6bb4007609a1b800060834921000204800c080033500e5ec8036132c18000e5821c4000a08011a100a3c8800e080101f003db4804839649c004c020724001460719c000a0800cb3450858804408008230061f08010080043f079d7080141511080004080041b014e2080200803457059920805e0d4c64008c0805b0f00c2e480a6080016708001d301d881025208005c92754e4821c0bfc4c056a08051110013b080180800419003ea0807208011c328cc2c8038080fc410054648012081dd5b001468801208011c500440c800c0b68c4001008046250139448018cfe01c001e08040eb000720802a08002930476f4802c552d8400600806fa3000a9480060800e1d001f18801208044bf000b0c804208020770028c080060800a1f01fd9c802a08000890252a0800c08047bf004478804c,
  0x3784f8004e09eebd900000c8036169020000c082edd10001f880ba0801d5300bacc802608060e900c898800a75219c002408d9540072030798000e0861f4002808008bd004224801408001df08004450289dd0016080038b00a1e880600838659000708801208a50400060800c25003df8802456be90000c12c408007a0cbb0c000a080050900a4708008083be45000160801608008f503aaf480125920b0000c0850b7f0000a880540802e19003db0800c0805a3b015e28802a0803e630243fc801278a500005c0209f80012081e05b0003d4800c080260f085dbc802e08009ef01c410801a08109c90004b4803a01b3d8001e021954004223c208002a0800e352247b4800c08003cb01da848062080d8110010b8801c0800935025020802015b26000520800bdd17e9d4809c080189d007d34801e0d98a80024084c3a50000c0801e08005a702730c803c082dc790001748060a24e3c0098,
  0x333f8006a08006c5043734800205f1400034106d58002a03d2e400320800b89042ca08006080bd9b001f048082779430001809996000060800151384ec480269d6f2800340f01e000660801a030d407c81ce08e7280006060c0c003208007730088b880dc0800059039f30805c097f8805461e0bec00420801bd7002998803c08008bd0044f0802e080257301bb4c8050080562f01ef74804c08038c5004f74809e04f28000161f3434000c08a71cd0000cc803208081b300a588806a0806caf010e0c8036090677d000018805c57a4200036076754000a08099bf0017a0802c0218a800240800a97014d40808808397db00051080ae080003b0d0cbc8002080bc03000230803c08005031364d8800a0801f75000b7c800e0800e276616b8803604bc040070080032b04707c80d20800a8b0019c88068115c1800360800679006c0483c60801e13012470843e0801ebb0059ec8046,
  0x80149f1118c0818c080067f00a168809608000a308001e701e62d002202af48000608012232586cc802a08003b90102d880200809de70030f880361a7314006003967c001246c3a8007087a6f8001a080136d00e2f480580800067080007f0b5c8d000c0800841babea48012080015d08003df00e6b900cc0801d8902331080800802159008b10816c16081800aa0879fa500016481cc0c2dfc027e02a3d000c6023d3401ba085c4e9000030810e133e0c00380544c4000408000c508e194801204ff380054080080f0165f0801e08096d300060c800e07d3a8005208013f3019c44801e080359b00d72880201c29f800104f9878000608033a100057c806e08003b91d57f080121d1484001222dff8004620fbd400f80239b40168082ecc900016484b01d23540178082a8c90002048032033ef80046080ed4003809b44c001e283f7000160800e21001c8c80e6,
  0x800e4b00cac08004082946d00019880020d94e4001e23cba80088363648003e03557c0016080033b00c540806c08149cf000108829018c45801ba08004c100585c802021e4dc008e08001c9123c18801a0809fdf00233c805408039cd007384801c0800241036bac811a08475003b41be358004808013930d1d788018043428002c08001390800593018951008a0834ea7000104801e7a0120001e08040210293ec801605e66800020811bf100073480547bccac0010080015b01bbf4800e08009230026f0805247d45c004a0aec475000008800a0eb7c4006e28e638004e08009ad92d604804c0801159124f5c80660800d790065b8800e0b8c4c00042a8bbc006e0801b2f0018c882d6080037305e3f4833a16c6c800360805eaf007344800e0a7b40000c92bb9800760e5d04002a0800287025e1880a80804409000408800e0806cc7005e1c80700a1ea4006e,
  0x80ef93004e2480086f7bc4008208001df6ef64080c608001fd019efc805a080060d014400800e08071d100c0c4801008b3681000054800208002e71e1f40801804ec100024c8c0a800c0081c1ad0003588106081758d0000cc82a20803ec901a278812401d0100098080051702f900802a0800851004ef482bcc2e83c012249bad000280801a3f059ee0806208157d3000aac8006067b5000344dd9d800200a99b800163f4eb4004408113570000f48010081b3b30006b4805a083868d00006080f208048190261c4801e020f8000720805d47008e9c812608010af045230804604857c00020802573021ac080283d5270001ea2fd8c020a0726600198080024106a770803c4502b8004a0800175080026900fd4d0088080be09000294837a271d20000a54ecdc008c70565c0018b6d55c004e080a5e900659880063697fc00463f36f0003c3283f8008c,
  0x800a81a5a8148274c946ec01dc08e5ac00364419e002aa103944002603850000b436219800340335700024094908000280764c002a08019b500289080ba08006f10e31d48004080024108007370095f5001808023ef015e04807806aa1c00020840c1f000410806c081948f0000e8810008012b50669a880bc08021410305e080600872dd900002080840b772800a208014e72daaa48046389928003893c0f800704de248003205201c005e0800d3f28d56880d20800293080039701a64d006e084bf53000058827a04bfe400d20843cc700048080181260f0002a08010a505475c8012517de8005c05c7200040d76460003e0800ffd00795481ba08015250132f083d22094b4002002479c004221ca88002a06e7bc003672bae8008a0800fb5002a7c802a092f30d00002080d0080024b30b5808032364c1c0016036090004e,
  0xa21080086081058300120480e40dfc640160080832100d4c4824c08000b3024b9482e29f0b88000c082090f0014a08050081d7fd00050080582577f000b01d7010001008005db023cd080200801c550a5c70800609830c00d6321258000818b758000408004eb038640803218c40c0030042afc000608004b1012fb08046082296700042c808c3734fc01c801c69400c4080013d080018d02621503f20801393005410802810000113435008002081e60b00040480600362e40028ae7d04001e062cd0005008353e700007080600805dd300047080942bbd38021835f2180088080612d003e88803208045310024dc8046082ea390000a8800608003fb007ecc803008000e50aeef4800e080c9df004c1080063e099c008e075cd8000c46281001820cd1cfd00000481360800b9b39b040802a080076100f12c80120809cd9003a3880062ce59c00141ecfac00b4,
  0x8005fb0a7530805808001610397208024080017b046818c06c69ae000074487a98000608009a91c4adc83a808046cf02966c80300958ac0004080095f01a1b4802a0800035080009d5b4d01001e08002f50122048024083e8db00003c801e6a6bc0002c080113900d708802208008e11c6d048014080417b006e74808e0800a6f021a208108055830013a312fdc03d6069c3000960800eed00927c80180807d8d00045c80380801849006694800c0834a89000224804208023d5006ad88024132080004208021e901186480162934300042081564f0000fc8042083e08003017e8a8023a0800fb3040df480740879d77000094819e08002870800427007911003a0930e4000c220ddc00120800d13330360800e080004308000ad0f1a85001c0d0374006e0800dc91cd870801c0808d5f003d68800c080060702e560808008001c900ad20805a0a0dd6f000014801e3b56f00094344988000c080051155c8f080c8080e071000320801c,
  0x22a9d8008e39402c005a080110b0076988072080eaf50002dc804e3d5708000caae4d00018080062f0181e0800e01ec14000a08040a3030bd080a20805219020694801a123dd80016184f140014d5ae340012080353b021200806c09e51f10000088028080119b036eb880d2080010d08001b11dbc2d00920bc47000d0080127902fe50817a32ebb400620800eed001178831cc93480001e080041b0b71148038032924003434cc74003c08122d50010ec806c21896400020802975017cf8800c08018370e0000801e0ad77c000a081b1630005d08068080f8e7001a20801808004090aa290820808003d700e76080623f2d3400ac21b8140042220800013208475870002f4801a0751e8004638c46c002c089e6c00720802717002fe080cc03dfe803ac64593000b4d33878002001ad680030d9cef8002e5d126c003e,
  0x169fc80014043f4002204acd000020080565d0032c08010080020b00b9a08044080045d00b4088022035c4c005c1d5364004c080041901cdf480620800c5b32494080ba053134004e08002e301313080d008032b700177080c20804e1700c8ec800a080ab710003a88006080051592d4d480200295ac000c0c080c00b2020910001e02370c069203c970005a09c4e4005e0800c07052c20805414068800a21f73dc002c080373f0010fc8192090a837000028802208272b90000848008080015b0bcf6c80160803ad50016388036080b34500234c8032080028308003a100e979000c08000a708000df0262f1005e13dfc4004e08000a3080022301af2900560801871000ff48066080059501aa40803601cd1400640800b4700dd34800808003970447d4800a080254f00a0988042081c8370001148024081402f0023c480361f7130005c080745d0006b880dc0800095ab2ac0823c080242902fba8857008002f57423e88018,
  0x816ebf0025c08034412548014008026dd00609882340806341014b1081c816b6a0000a082382b000414802408035090104dc805408003df003abc807e08002e30090608020082b6af0001a080d008001850492008002431f8c007601b210006c08001cd02d9a8801a08030cb001d2c807e051c980054083b84b000160800613298c009408068ff0009cc80420800e950015a880424e3d740020060a3c00ac080b2d3000264806024dd94013e080017f1c6410807e4ad21c00c60805b3d0005e8830e0d4444004c01d9ac000208d610000c34fd3800300803f65000748807808000a3108b98801c0800e1d02175083d4090f92700002880720804bcb003044802e65b698005008009f70181288054086535f00004080187cf8b0000a43b054000e082a20002e02aa740002080191b0165808048ad5e50003c0800665006cf8803a080079f001dc4801e42f8880030,
  0x4a46400b42057bc000a08005110936608050080127d3c2200802408011c50b751880244ce07000060807d09001ff480be0c7b7800500839f61000578802208002b31f788c802408039ef008ebc80020808447013708807e0805047032984803408000c7080028704293d011018ca4c000c0802d0700154c80120802e0100d8e880062dc5fc00040bae4c007829b464042c22932c011607799002c20823a1d0001448044083c17300004c80280800b5d002664804802a564002c0801bef00505c8096088f00008208fed3700002480481eabcc000c10c0bc002608001cd08005db011fa9001c08004eb1a0f70800203dedc013808023ef003a6c801608002f5435a50801a0801d7b01c19c804e0291e00070080003b163c80802a23ef5c005a7ca5f8003e0800af319cc6c800a0800d695348e880380800a1f05052880480803607011b2880dc01b39001460800f5b00d57c8040080b9150089048032,
  0x80c41f001c0880080808621007958802e16a3ac001e0800ed501f5c0800c63f67800180226f8005612fd7c001e08002f902f71080fa08005bf10467c80840a950a300000c800c0802ccf045da4806e0800959003e20805849f830006e20659c002808006d900660c8012083a00d0001e0808002392000c4037188008c01e98004b408006b942163880a408000e9080051b01cc71000a07b4d4001e08013930073808062071084002a080009d1027e8810216948c0316080089b0c4e78804a0283dc001c05658c004e080124703ac5080860800f7f02468c8022043380000e028bbc000a0800259108930801a0840a3500046c801892351c005a0ae728003408000ad0470d0808c0404d8002814fcb8015e0af59401a2080682d0006a880307790e8000808016e1096a18801601d0c4006c05f63403660295f800500816997000f888036,
  0x80159b0013b880060818ccd0000ec8042080029325e83880367f58ec005e0803e2f0005708192080317300443481ec12777c039e035f780036080004f080061102d14d0048081ce5900020c80a045582c00320c49b80006053e1c0058beb3fc001aca09e80012abab7c008a080299b00c0d08048082643d000800803a09da1c000c258c9c009c0840c6100048c80380809f910003c480240801ba71518648052058ce0004809f3900036d2008401800801afb1c0044804208017b30f2a60800c080327b001158800e080006b0567c4801e08004bd4844908054080812f00440881e6080402b0003ec812c08003ad7ba18c8046080041b03a8a880ccb6970000aa0817b6700037c81fe0e7bf000280800a750028e083cea01044003a08001750667b080aa083294100008c800ab75b380032080014b07f4a480220803cb500084080320801459010fdc800a108eb80042080023b27cd7480ae,
  0x8000a70980608048081363f000190804008010213726308024080100f0360d8805c758c90004c082556b000e2880421564ec003c080eec900027c801812633c00180820eb700033c8084952e0c000e02756800185f768800661c9acc00186f14140022048d680024080069d8e9200801e8e8aa400f20803e410017208106080973700717c808008007373617bc81bc056f2401ae0806593007200801808008210066f080a204185c00020811381004988805208112b7001d3480126b42400026080096b00698c803608001af0416c8801008009ef002aa8801e08003df0826a4802c08008e90076b480b430499c022c4f142403e0040b4c000a2c28c0001a287444020802ec2c001808243b300006c803c08010b1001b0c80088afa0c000a01d9700008080051702b3a08040080089f05a060802004cee0006c87fec8005a69fbbc0006,
  0x3e80b0000e08001b701849c8088080006b0b0db4802c73a174001008000290800115058c75000c0800f5b11439c80544de77c000e080074b009190804608c525700002480a2499bc0002008003fb9fd48080060424c40072043b100186080006d086af4806004fa54001e08010f1008fc88004080019900d6808030080149f005fa0803e08027b300280c800a196cb00048080033509a20080e402b0f800125d258c003008068170003e4804212d530015208a133500001c801c0804177001f2c806206ad50011a08150df00105482bc0800df3002ea48096080184d0821b8804808237290000a880f208344cb000044801e0801591000b38802e080554f0008ac80a20410b8001e08019a900350480f208011d7007898811e234dbc007a08027ef0412d8804e080060701133c80220801e8f128b6880380954d9f00002880040837d7d0000c08026080094f00a4cc80300922f0b00001482fa0cb120031808002efdb62908108,
  0x49de80066080085300ddf48036080075102c52080c62aadf4008c994edc010c18cb1c006208020e7009fe0801806fd90001c06d7b8000c08018e50046e080140802c17004058802a08380ab000094805e08005776d2eb880900801ef7073c38801410d8a00010057f00008cb57ba800ac08003a1004bf0869211f234000c01e64c003a6ce520009e08013eb0068ec806c0e177c0016105ae00050080010f138800800448e9b800b475a290001a080011b08007510187f500300803c2900056c80a6080022300ed9080542bc818002a084c9c0020080298f03452c80a0080040900de548008080bfa10001f48016a1e12800a808007cf057a08802a06be1400620802b33000910807008472a3000090800208086a700d7cc801808006536f5cbc80d62e5510077c0e86a8002a0800883004c54801c081a3b1001f7480028bd5580004ab80400018,
  0x8012470fa2408004080c39d007368803e08000f11dfe6c801044b0ec01860801da5005910800e036b6c013e64d46801c808036310045c8801002e2d801620800067022b6c800c085dc3d00003c810207af88003c08000e508005db01bcf1000c080189d05fa788020080089b0029f8801e5a11cc00240f0b14008e0800043080007f04f5d9003e07dbac03fa667c68000212c004000c6ecdbc000a6b386800066dacf400180828de10002f4803808515e700008c803c08056830312a4805e08066070008888018ab70c8016e08009054ac034807e082b9310004b080145a88b8005a037a8c00783b85bc013e080259d00096884b0080032969ad38801608011810c4af4804e0800d2d03ba00802430c58800300804d41015cd8804e0800dff1b0bac80300e43fc009c074814005408001a5021c6c800208002590082788028080033708006ad00a0c9003e0309640012080b76d00a2088058,
  0xabda6000d0028a4000ce080786d0133b4806408003e502ae1c81d4080114705bfec80140800bdd0015bc80300ccb140318074d7c01cc08100e10011ac80306f8c04000201b6800048090d02f0000108028080035fdbcba081200254a00008080214904fd3080460800925015b1c803c2dbbbc008c080222500bdec80540801b3705993c8012158ae8006407f56000a80800ab5088b308152080416500d25c80061836a0001e068534006a08019330ec130804e06fd44013208017e102c19083b0080402102e73080240802ab9005408800408003fb011820803208033a100059c80243123a4006c0804ab1002dd480ee0800029080016f95808100fe080004f144b9c80280800f07037c2c8060088de6b00012c8098080d715000124801e0807ca300023880600801e17000a588046080258d003f6c805632ed90001c080df850001988002aa83ac008201d4f0006c08005811da82881a61e8b7c0036,
  0x8005b308007610039fd002a07d6b8003c0800175114900801e080074b01296c80c2058e400010050be0008a2ddc2c001808104f90000e480420537d800209ac388000a04241400360800407110b68806c0228c00048080175d006750801a0802263004664802a36a1f800340817ee10009c0806c3d879800623f785c00120804bdd001a80805208005fb3180e480c02a863402360531700342080013702fe64800a0800f53003b28831e0802ba300df5c808c081b2710002e4801808056e70078bc801803e0140046c631c8002a0800cf1001824800e08009a91c5628802e0800517003444803c26e38c004e277d2800540808351002eb08014081224700254880640803127044ee0801e080080f00858c80121a07c000089c9f70004c080ca75000288801a0800ad9002224800c2a2d64001e934eb0001e080283d0032e480b401e754007e01ee500048,
  0x800425071268806042c5e800500800161010748800408008590053d0804e500d3c004e08079a300214880140616700022189d5c006c09aa6f500000c80064094b8004808033cb020f58800e0803455000f1c804c0201fc003c0fb70c002a0800f4f01dc88804e080055d836ea480e00ba9bcb0000048100080a81d0029048018080d2f100197480900c6c840066080013701da60803622127400420ea8d0004e72aa04008c0800b930d918c802808145b70000e480060b96a000961d36c40014042bfc008a0a868b9000008801008077f3017e38801a0808a7700f83c806a080154300a9b0805c08014b7000ef8802a0807bef001c6c806a08028df028b90803c080430700df98807205235c00da080024100af60838a0c83f5b00000480100889ec0036080015bcec4c08036083a295000054808c0f1f1c0058080014b0610bc80800942bc02b208004e1011ba88072084b37100007c813c,
  0x80f04300099c805c080052f0199e4800a080050900a21880481730280042080004f03267c8012556fb0008c024e080060080050b0066288012080083f0078ec829201ee100044082dbfb000088800c08000e50fb270854008003df151ff08088080ab050003c0804a4b9304000601ac2000344d1bb8005c08104e7000400804c08004490b68c8802606b66c000408017e901b8f480600ce3f400180805dc10007748026080031d05a578803c0802275004060804008009f503096080541971d8000c316320006608001b7009ad480de08021e503139880247889d000e608005f3040f4c80300e94f400100807c370031d4803808079cd0195dc81800801115002da48108080a7590003748348061dcc020a0800df3003f2080180800a852ef49080400d0a100018464a00000c64333800300803ebf0003a880f28daf0c01322f47c0001608006c50032f480c808341f30000ac8016,
  0x73bbc04a4080036d14aacc800c02ebf40022167f700018080013708001a30184810042080043f02870480148b8d0400340802531001b6c800c0ab07f900000c80920800335b1fb30802e084f4350000848050048b44008a0712600214080fa0d000dc8809002a618003e1c10ec01900800c5b00f0b48026084d09f00007080ac08000b30800199052c39005c0303a000100800419319bc0800c07c30800620806485003fdc80ae057a2800060f98cc004608022f70302d0800e08029e90039c480120800115080022d069f51012a08010f104fdf4812809c8e4020ea50ff0002a992de40074557e64000a08015373154e08090191280016a081d1c500094481bc080031d0313cc8054081393f001abc819009cccc0030080055100c2c480980819b0b0004e480420800da300cea880d60807d8f00096c804808400c005a0802080078080061f075b2880ae0377dc0014b1202c0070,
  0x8020ff003144807e080017f0b0f2880ae0824943000324806008043f90114248092081c019001a68802a0262fc000c0931d8f00001c804c6b027400c2284a4002f2043614000ccec034007a037df0000a08005bf31d06480080ef90c001e08011d71e39d0806c0979180010051fd80026101894000a290a78001a08004cd97eaac8006837dd801309fcdc8006e037d5400cc01a29c0102080013d4100008294080676f00c968810208021e9005a4480460a5108002a0511440012080141b005850807e080037700462c81c2080008903e1f08104080157d00914880a60805213017bec8078134c640026080010d0151c0800a01c074002c080134f2ad004801603ffa8011c03df30007808016150b0f00804c080982f0028f8804208001b107128c81345f1f640036080c23f00025080281b9e40001e62664c008c8e98d4000c,
  0x8830c50000cc805449359c000c4542b400300a95e400200cddd4010e08002a1051a90833c0d1b180052280adc002a08003970633c0804e0632040072182dc0002621fd3c002e0800f59003fa8803c08002391af8208048080427d053d9080cc080008b080036d082f690042bc05d4003e0800a7501f378801e0dd704001615dcb0008a0be02c00200801279002cbc8054080de3d007d74805409ae1fb00001c812a08039790164b8802c086a837000040814e0800bc305bb5480320800059160fc0807e080c88d00064482b0254a24004808039250050f48026136238029e3589bc003e0801723004570800a05895c002c2989c4002a0800e5d541730801e080060d27fca480484902340024207cec00289b493c000605aa20007e06b72400320802513008fc0800a2a3564003208302b300011880ac0897b3b00003084ac08011390196d8800a,
  0x80413f027ce481b60800f0d03685881520847ac00880824ba700009c8018080109104adb480b0083448300007c80605c89c4035402ca7c0070080b88500117c80420819937000618804a02ac1c000408000bf01dab480c80989b40004080273706828c801407052c00b20802fdb0506b881a40801c19000a50802c074ae8001e09929c007c0801877058fa480025678e0001c08004cd4999c880500805a7f0163188028080019903f73880980800101ab4d98806408003e501a400802c022438002e080072701179c800ec9ca10007615738c001e080149f001c38815e050a4c00644cb444023a0800df30019b080b603b0a4026a0800665002a7080461b2604001a08091f90069d080166a101c006c08128d70000cc80020866c71000028801e01f39c001c01fbfc00ce4b68f80042036524008262a57000360d2f6c00260312980106,
  0x80036d00ce34800e91b25000d2080060d92e18c810010577402a0080c011000294802c0e3b94000608001d304bb18804035fec80056080078b00698c80ae0329e00012080032b020c44802a0800ad90033c88076031cec01920800409054cd8823608006a100844480dc08000891103dc802a0801139001ce08014080380500bd28800a02a48c006208003b9004f60803408d0685000018803e0e361400725818b800d66256d400320816c03000458800a0801d9901134c80120803a1f002670807a1ed81c010223f3980180086a4c90001a880a815b1c800c408068d7016380800e0b37440010081b27b00174c803c08002a129eb84804203e778013e05d45c0002080947b001d6881000800c6152ae68817604b874026a08043e70025d880960801fbb026ecc802e0800a61722580800655bc54002408001f33046d4803008000c508001150253a500060802e850006c0800808010fd4da8b080be,
  0x1cd52c008a0709f800ba19b8ac03f283c440043208003c739a294804608005935cb350808c0a2458001808010af04bd58801c42081000320802033008b4c801c387e4c001e4015f800188eb3d8002417fa000006037674004401da5c001c01d04c001803111c000e070018000a0805e450003548066174eb8002aab2754001e0869e71000048808a08010a304b3fc800e15f9b80054080122b063d6080100800371013f8080125e25dc006627a71000422f86a40086096d0000902e2e2003f4266448010402deb000e808432d7000060821c080085d0a31e88066082088d0001d48060080654b000dd4800e080b6590073c080120801d4b011c848012091078001c080091d0243c0802a08190fd0000b4800208013ff03db68801c0357f0006e080116f069c1c805a022e20000c08028f7005e48811e,
  0x47a6c02ee08003b91cc0808038179a50009c082ba6900012880240800e75078f5081d808004c7938d6080060e640c006808043b503a774801c073b5400320817c2f0012e8801c08053b902d150800c0804eaf02dca8803e080e8010001ac80581db3d400620805a3b001118800c0803491010090803a43d73c004a8840180166080023b0d032c8356080020b0076308190080496d001a10806208003d13ef6bc80a20415b800ea037f54011478c514004e080d4e1000e50802416aba8003408001f30169e08090080026bc76b00801e0800f59053664806208018b9003a00802e0800db70fc9b480ba1000089156e70805408002ef006228802c08051350006d0801c080782b000438800e081cd110005bc80287c0e5400cc08031d5003dec80c2080dae700835080a2186c7c0018080031303f2fc80660804973012250801658d99400140800c25002914803408005fb07f05c80080803c7100ead48010ae465c000c,
  0x800f43059ce080285ea3d000180272a0001e2b8b64003002d09c002a032010003c0806ffd0003a8801208001df0d1db4800c08003375bdfdc806e04c420001c08165130004f880ba08007c901230c802a08003c700762080e005de6004b0080044f00680080220763440018111c6c00060808dd3001c8080b00895b63000020805a3ef2ac0072080030508005cb00bd69007808005d50a4758800a07c5fc002c08000f10ae7b4800c29fddc001008004256edc3c805a19f8c000443b13c8000a08008710ccf6c80242fcbbc00061aeb9001442fce6800420c2b140054b79a5c0096356eb0010a08007c3002a44820a044c38006a0fc894001891cfd4009e080025102f28880b208012df0ea38480de08055f3000ac8809e2d00bc007e1a1d100004660c4800504fba58000408005ad706e008030756de000a2,
  0x1311540098094077d00001c812c0800fd322001c8034ceb584007e0e107801c40a29800510080083301f3a08070080004306c4808018088564500003080120803a6300e214800208007eb00299880280801ec5046ab8805a0800b9b0032ac804e07f1b8000603e82c002a4611a8003c50efb0001e08019a30164f4803008082c70102b4805c486f5c008a440a38002205f124007408009ad1b65ec80be75c960003608004493b8a7c800205a970001c6c05b800740b8e100016080018500927c802a01eab00030080006d31fdd080080881ed7000020804801dab0000c40ee7802a4058fb0023c080526d011918811804c7e8005a0802ba90a91dc805c0804eb500a57c8058081bc9b000564800808005e700cc2c804c090aa4d000024800e028bc8002a080022d01b274804e08009eb4a151881560350fc026a08005d100f6c880061fa0740006,
  0x800af305ad0c8018081d36500014c80182121940036080064700f6108030462fd0001c0578e800180800f173301388008080006708003770d9b99005227e6ac00320575f0001c0208c800982df7d8004608005930032c480ec10bdc400403cca2c013e08028030b45288054080032b018c00801a080335b016e2c803a075b5800740ec4d00046098af3f000024801208000650303c080c81d2490011a0b459c02100cae340312275e88029a0800cb90058dc807e08040df0003988022187efc004208015290f47408026080028d0800371017f7500101ce57c0030081889f000f5480320806aa3015e30804e10d3440004080d181002a24805408009430758948020083d4c0004036ec400060800bdd2ce4d08026084a8550000ec804c245f94004e031890002408002592a8d1880366b115c003c50898c004208063f5002ac0803e0804fd90043e48028,
  0x800bdd0519b8800c0801583077cc0807e0802d0700993482820801db311fcc082be0801b3b0094b4800608007790053488016995acc000c08014e301bb1c80a83aeb64002008020b10067cc809a083489d000150802c08283df0001d880580801c4500124880c009f2e5f000018806e0805eaf002bdc812a080b5ed0038b8800204acfc00420310f00048745ae0005a080fe050007e4817e08024af0b607080de083ef4d0002dc80d808c58d900003c80a406102400062442d0005e06deb4001e087e14f000048806c0800035080004789b861015c04e408038408012370b9820805001f7c0001e08adf4002208018c1025740801a06483400280800191029b448018080582b000d2c8008080391d04cc24807808000a306022480520800097422b688006b3301c00260801b6b04af30800c0800ffb01b058800c01ae600006085718100004480422acb3000780d86e004f676020c00da2b22c00012,
  0x80018508c58c8048082e6b10000cc803e080101f2a37f08394902298000e0800f4f01b034800a15a3f8004e08005e72d5a0c808a06e0280048080972500049880e4080b713004650813e080011532bf74837235b470001808017cb19524080740800371080b88803c080004f080009d0b95a100540800e95031d388036106c04001805a2a400120801a1701f298800c080035908003a900e0e100069fbd4c0022081dca5001530806ec1837c011e03da280050081cbe3000358800602b7e4024a79c188003604aff4000608002950099c0800803281000ae0800727003bfc810208001b702503080ae08006bb00f28c80be08001d3021bb8801208002830ed1ec809609b92bd00001880b00630e8004605d39c017408006b903e09480620e9c3000340800eb10700f8804e13f9a400029dd1680036080025108002bd00b045004608024cb003c9080303facb002280c94200018080d8fb007fb0802c,
  0x2f8710004e080b66f00837c803c0800f6701b2c4803012c6fc002a02dac80014080013308002510b4a0100040800edb00dc9880380805a0d008c7880160a296c006c080386f009024804e908fe80002080380b00a94c8028080a8c10001a480840805623001584805a080b579002c2880327cb6bc016608001af0fd458809e0800ad94a651c8006213be000180bf4100084080059f08006a10050c901a45f32a004380801d69001c70803a0801039000f9c80240718bc0090080197900f90c802c0d15ac001c080013313f164805c08010e701838c803a080013d09d878802a0800a1f0d7d24806008001c9832cd480660800139080047f00fca9005a598e54005a082b3eb0004b080800806e290004d080368698dc0016081095d0002888008081ed630013e880342cdd80007203327c000e08000ad08001eb021581002417d688005e07c3a4004e08000f19a2360802008013af018fe080300ca1c0007c09fc3430000188006,
  0x5f71b400340493d4049a022f580042024c94001608001df116d18800208000830f8284800c08049190023d48042080110b3a4c3880a8051cc8007225df6c00488cadc4004c45c75c0014080058f1b92fc8064023ab4000c08420400560e1b78031c42aad000720651b4005603a18000040803c430173e8805408000e9034fb08008080083f003340801e048134000a279ed000120800cfb006ccc80b604b0a00478080149f0051f080380801297005c8080163aeffc00200803aa5000f34802208052eb01e270800c08007d30066a880260801b2f002e0c8064029ba40036080246b013f98802608155dd00268480a8b81644004c4b3aec003608002930b0e6880200ea268001808000ad08001cd02aea9009c12089000480349a0004601b0fc01140f20dc01640800e09002a7c839609de5800482c2738001c,
  0x45621000549b1e58002a1baa94003c0800665530214800c09579c000230e000007638a15c009608033f1000af88140031388001c082b2d10000f08054080049303a608802408002b30d23c080480801a2f0081f083121c271400f008003590416ac80502193ac00100801ca30015248032080177710f238802e507c9c00c2080b04b001558807ca2e7f0000208000358045e4804870151c0012080018d01038880a83e19e8000601ac14002e08001cf44cdc0804803e610007e05855400f208001513c16d08190adee9000ea0802a250009e4844c08022630394c4801e7fb1a8002e06ba6c00021d6518002a06a7ec001008000954527fc808c0808837000c94801c027654000608017d50168a8801a030d540034a4e4f40048386ff400362577c000200800d2b10d60080a00800241014dc0802008105f1000380801e,
  0x8000290800065168cd10004114ee8002c0800557232f1080540813e970012b880280803d8500f6a88014080d9d3003130803a555ce4005c08006f7004804801208007cd05dd4080900ac5200010080007f080018d03cf010002080e53f002eac8024043b04000402d68400740806b590015ac80160702d800660800f53024a8c81220b8aa80030080a5cb00101880b2d03f44000e080aca900866880282253d8008a080125f002ea480cc08002bd024564818e080909d000f108066af169c00400b6a0c010a080c10300805080d608006f12f5fd48050084ef37000164808e144ee8003008001254074d8800c05e8300050080016709eb1080169e7d8c00bc0813dc900026c8492434428001c08021d7000990800e08126ad0003ec80886a010400c208002d72a070080341eee08000808029a1002c78800a0800dff0112a48056080015d034b388270080affd00030880241ae760008408001cd08006490092190004,
  0x8006a3013c2c800c02271c002aab57a800140804fa5000e20800402a888002a6b11ec001208000ef08a7208014ab53c800460800a93c9a74c800e0801b9100725080d2cec4f4001008ab06b00008480560804f19000ee081a803e3d001d0080243d003fd0835e0800b1b288d8c800e08009f71470b88064112350002c4c5ed80070023dd8000808008bd01b44880f00800595098588818408135b30001e080120860b570000548006080038f04071080240309a8006e0324c4001c0801a05008874800208000b503575080b208016550014c4802408016ed02affc801439c05c0012821f7800120aadac005a022d8000a0105cc000c06db0c001c8080201d0128d081803ab9f0051c081045d0008e8802608073bd002fcc801e1ceb50002403f338004c0800a9701239080800800c4100a3d080241efda800540802c1702f3e08006081baaf00079c8042,
  0x800c0745f9e0800a08053ff0313ec800208161fb0000f8806410003fd089280800e02d1c40042064a60005a02a05c005eb81e50004a080110b0015ec816014a5f4056a08002a104cba882000e0af8001e07aa4c0030071d7c00160800067054a8080480d93b000085b5460002405b318001e0800a39009b8480420803d2102f4c880600808a2300129880dc08017c9000960802a080075502387480121415b80002080009d27134c804608117ad000be8800c08000df0800529019ec1006c080928004e080e791000dd4806808003f100616480580917640056824c600492080ac3900023c83e4080bcd10003ec802408035bd004d6c8046081424b0001e080180801349001a108072c5c82c001e24bf70002408000a307d3888006080251303d7ac803eb3ec4000640800c0b45f5b88014a40a70004c0813b8f0021a8802c0800043052f60802e06d8fc000c04fc2c003c,
  0x311a1c000a2fd0c0001208001d304a40c800803b2340028051294001a0666680022080c5c300351c8002080c8ed0058c08018053a5000220801d99000f0c800c08001af0148d48014310b64004e0332b000720a720c004e0c0170018a02ada400503c37fc010e080a10b0026e080240801b4103824880045195d0004408007ed191738806408002c50f18008048085fc47000210802401b0a8001208025310513b4809008027e301a54480020800b470034608024080011503540880720800d8d7a061480360801b9d002c68811402042008b208f14a1000014804808056330108d4803a0800035061008804437c610002e38df6c000e080047f024a8880041fe5700014080099b00252880100818d8b001ed880183a7598008408005db00cbd0801e0800371c3c9b480181f212c00380803f37018af4807608c1baf000048804208082930101ac80660828c61000078805c,
  0x80035b00a9a4800e1abb280034080008b80c7008012080644900636c8006080465d02d39080840800de7008fe8805408005bf0368a0801207c53c000c0801a2301302c805008129d9000ff4801208108ad0000e08048414b30005e0800b99022e9c803c0802f81006abc80fc08008e105bcd480086f16cc00340800ef91fb24c809e08013bb0023b0804c0504180042085da870000b4804a08031730403008196080026509a7f480e40800f95012eac812608017e100d440819248f63c009008079b1003b7c805a077ef800aa0801a7b0bec54801805cccc0016080f50b00082880ce0bdefc000c7e865c003cccd09c000c0855df300032c802208059f5022590807411ac98014808095ad000d68833608377110006fc807802e6a400140d204c0006029c98004815ed28001292eb2c00482e23ac001208093dd000320802a080049301c274800c0815b15002e0c801ed682680012,
  0x8010bb356c04806e02a6200108b49b90009402728802180866f6b0000b88066255a1c002a0228c8000a080107b10a904800633f4f8003218b354002a042680022808076df012a30821c72707802563a05fc00ae0806e17008e50804a0800a750034dc801e093dec10000208042085a62900016c801c107424007e45505800aa0aef5c00160245b8008008001cd017c38800c02afd000040d2b28000e3dc2ec003408003df2e1d3c80120801b470700e080420617f400083dd32c0042086990700003880460800049080020903243d00ba1f31b80030080020b02c47880140803bc300788080120804a1d02ef04860c53236401da925df0001c0800a815985a880c208039bb002f2c802e08003350351d8801401a7700040077d90001e08d12eb0000848012080698300e67080420801e2b17a294800e080028d762df080340800d850153788072,
  0x4c60001260334c401ba0800047080046904fbc100600803f410061808066080023302dc3c803202911003940980557000018806608006c505580c8050080006108001cd1e1ded001608002a100a4d0804808000e90800295018301008c03a538000408004936eaf60807208027c10e09dc807a17af880072398c5c0028080e545007674805408023dd01707c801202faa8000808007db003c38811e01ef54006830d454015608004cd0035c081c20800ffd0f3b748034080045508831480200c2608b000004809408000c107fd94801408013d900ade4806a1a0df000b0080c0050009708348080431f022400803608032ed0009a4801608004fd08006df0042190036080096b34cf8c800605c2b0002a057da4000c0853e09000054800608009eb097068805c08726bb0001c0802e080039700a05c80360800239025278802a080240b00bf948042080004908001eb150ea1004e72a53c015e142e58003439cf600018497fd00044080004f0487b88076,
  0x201cd4000c080d837000194804c0b9dfc019a0800d010039588082085899f00003c80ea08a5755000030801808003c72740e08056068c84002448d424003cdcec04005e080001d0976688056087a13d00008c801e0ee75000180811f0b0009e0801e080067f080044800490657c001a08085eb005458804208003773cf17c802886c43c0002055090008e08017f30be89c803c080021dd4526c81f80801fd30076bc81f40807dd5014644829408d7c330000348036095450005208002ab010ca4808c1d011c006008016250014b4804608007570073c88020020b780034038be0001e0800ce340f6a4804e158838008a074874003e030208003a085531500003c800208012370efa40801008000a708001df02fd6100200c6b60000c562be8007008001330b70a8801ec6549c006008062d50007bc806208000670656388036d77554004e1f81a000780800f250019f08198,
  0x8004e10822d0809a08aed6f00002480a417725402342ca69402040939dad000034811408018d9192d948036d721500040d56b10001402237800e408004490c3140803c0532780016080081502991c801e22e7e0002402f83800485eed68001e080642701da24801e0851fc10000f080080800d3f05bf00801013faa000240801d3f04cab8803009ad253000018801e0800043036d1480ea0800e7501eb58803c0800527003870816a6cf1ac001c0802f4d000774802a0803e0f02aab08006080028d08004cd005b2d004e080003b116e98810ecb700c01b0198d2c01980cc57c0056086ef650001f080c40805c7700223882f00800b1b12b668802a0801a350528ec8072019ed0000c08000350800829067d69000a08107c3005ab48048080442301ebc48002030dd00004062538005408034130006c0800808a4b2b000050805a2618bc0018089169d0000c481080e0a8c01e40800761002e5c8014,
  0x80064900273c80c84ce9bc00d20806b2d002b10802a080463904e9bc800a4af538003e064a9c002802289c00200801639008b3c80fa08f0967000048800e080ec1b0007b4800408008bf228f24800c041f940030020a9c001a08331c3000058802408004cf003fd0800658078c00940a378cb00000c800601fcb00060080008b28b450802ab35f5c0078082403d00072c801e08009d901713080fc07ab3800fe080201b0031548600898b64002e08002a108002f901f2c1003c0cc858005008000c1080017f04076900120e667400281841340018080008b08001b71807ed00440800083080015d4c68dd00766af9b0003625d2a400bc0805b67000d0c801c0d19dc000e08016070f9cf8806c08260870002808058080115f001a70801a080296900082c80a003c234001e183a20000608012230075e48044080101f008ecc800c080013d3c7634828801e01c0010080138100329480cc0c471c003e,
  0x3218800107f411800080ea0c800300801aad000f2880160800425047ebc80120322f80030080010d013d2880426b83ec00382efff4000a08008c3ae38a08020a545a0000608005039803ec8036085db5d000158834e080d549000d64838a080700f01c9288006062354000a088608000e08004456654bc800a1b2148007208001cd280e8480d4080585b0002bc80125085f801862cd82400520800ce3061d28801e08001df02cfc48086036dc00040020ac000860804e170010dc802e09fd980054080618b008fd0800c032538005a01a49c000603919801168d841c004c08007b5018b0480c8080c91900018480465f1288001a1cfc64002208006bb0169808006508944001e04bf78002a12d05c003e1938c8006a0c10d400da08016f7002ce08282180bb40238081352f00132c80e0071f1401b4,
  0x664a4026001f244001009426c007401cbc40066080319103ede080520802c2300447c802608000b3104e30803408009353ee78881ca08019b50034fc8030514ab4006649698800480b5e58019808009f50017a8826204ca340020310c3400220801763008040801e080413300606c807e080079f172f08804e0808281000264800844715400280474b4002c0801cf911916480060801529001bf880461b5b5c00b6168670013e080d34b00026c811a0802db30006808010080013d080042704602100140223b8004008035a1002a48806c0800095080010d0230a1001e723d14000e3069f80022080606b0054b48188080214f00076c84f6080033704e4f88008042598000a4cab2c00240807a7d007e248024084a8d90000b480120d8870005426ab58004808000c5012a0880080d370800e4d066a000fa08004d500f7bc820a08381bb00058880324e97fc0006,
  0x68d4c00042080028d04f124805a08060f5005878802208008c3002214802a0819ecd0003908072512b2c000603e88000444fdf180006080161500518c80700854c5b00030c81260800a6379704080380336d0001608006470a9e9c804208002ef0591608020080399b00bea0801caafd18053c01ed10003cad75f8025826bca8006a02322c0006080152b0054d8804e08005c90266ac805608133d30020208004080091d003498806e70fc54004c080165500168c809e08007e101be98801208002f506278c80226f15c0003caa0fb8003c08001f327fed080740800c9d00b9c8805208020c513041c808008007db0067848018080157d000c5c807c083476b0004a4801e172f200006082e8eb00045c80ba080006d080008bcc1e61015e08006c501d614823e0804ac5000fd88054080094909f0008048080083f003cf08036087599d0000cc8080059494000666dfe800400359e8003c0800053046b0080c6,
  0x80050b03cf2880400802fc3000d08817c0803bad028520802e080ab71000474804e04aa18005004b95800c41bab0000bc089f8bd0000b8805a081032700020c801c0481d400360877f450001b08036080002b1f4004801a097a12b0000108060080069d03205084a80fd6800242043d14001804a5b400060535c0004603daf4003208009fd002030801c08028750048488138085077d00007880e42a52e000ae0816c8b002f4c80984e8fe40018080290500058480064ab658003c030e20001008002bd0ae60080081092b00016081c73b001824800e516de8001c03bbb00044080303702cee88022080080f038b5c805046a27c003601f118013008004930777a8824c080413b000d2083b6382624003a023c4000202e1a80008a218b0c00cc081e5cf00046c8024aa056c00061a7680003a0b40fc004409355ad00001480a2,
  0x8003f502c290800a08e4f4001808028ed000d8c80140800a6714ee7c80ee6e6c28001203dbe4002a0a977000a8046320002c08002770118e880060b58ec005a535408003a08006a3231804801a0803ae10011e08010042cc0002c08202d500024880040801511000f60802008000e50d0a20801e04e28c00b803b37c02a683c83803980797d8037c08223af000300815201c30c00060805243017b308042083ac01000074803c76ef5c003c08003fd0072148022080252702e4888020096f7ed000028801c0800cfb09df208002080042d462e54803a080a597000888803c08000610e8fb0801805d3000030032fa00054080038b005cb88014091c3bd0000108006d481a4001808005ab59f5e4818a081183d002e80833e0f2eb40052665ee0000e0801ff3045b5c817208075f500b6a08068080c623006bf0802a080dd0f0001cc804030d56c006c08006f100a0bc8026,
  0x128dd800080801b050824f880a2080d709000514806c0803e57003c44831c07e18c0090465e7c001a1d86400012080025f10d4148030080229d0020bc80580b93f400aa080096b0cf568800c288520001c08012310966788002080c1cd000cbc804e0804c21001468802446a680004608022b7000c848096080017f08041880061b53dc000c082258500050483c8080253100260c8118080296903f00c80a846128c04d01c76cc00120d4db000160808a49009114800edb507800401b8478000204211c0054163c340082443058000601b42c0026080023b6a0600800c088b08000c0e7290000a6a9eb4001204eb88000c0800049035280807a10e9dc0022080a18002c0800be905f3f081c0308c7005a8238220005a08dda230000748040085abab00018c80140804be900227c804208062d50235c0802eb37ffc001a,
  0x1b04140018cf3a44000c0805c0f0003848036041c7000562e61fc011a034790000a214e3c0012080217d003138800e0801b4f070214805801bfb400600c3444007e186e70017c081b47500008882380810777001938801a1cf22c002a0805ca7010540800a0800655003bc4804a081cbc50001788046080022d109944800e080016700bbf0804608484510001bc81580821ac70006948028080010f22ef5483020800e350bd820802e01a0c4000608012c1013ed880120800851083274805c957a2400e2080aa35000e8880d208006a1098f9480120214b00050138550017e08003d701c1c48108a6f1f4022208001190268e0800e08004d50084ac801c08000b502aa2c8042083624d00010880200800059150658803008003a900599880420800c8900b1d480240814dc70008d4802a67c3580078080a1e30021f88006d6ddd4004608005d500a200802c0800e1d004f2880243a3b200034,
  0x80002531f8d480c44274f4000632da50001a0813ceb0018c4802209517f9000018801441887000040834e01000318808608007cd00541c8028057f9c000808017e100319c801808002770a1b3480100806d3f00d584804e081d1590008d0803608026590124d4802a08000530800067a416f100140f8978003c0837ddd000170807609e754012008000c53a60ec81b6080059f91a6e880544e4290003008004c1051db081ce0800b03c93fb480260806c5900f398804608005d50041dc80847964c4027c0800dc936de9c802c080041900ebc4801201ec80000a080179b0031ec803210ed4800360885a9b00004480220802ba50347e8800e0818449001894800a080063d4f7a78801408004d52500008012080038b2a475c80040869ac100009c80a8080051101224c82546e8edc002a080006b08000951cb7190012022a8c009c08001eb09ae948054080b8cd00038c812c0800b65002bf482b20941a800cc080051502c4d0801008017230013508006,
  0x803b1100990884ba07bf3c00680406fc0010080b3110001bc800208012311ca8908036080f2bf00427480180802c2300496480540bbcdc001c08002ab0d7d84801402eacc000a0800eb904acb8803608006490b082c805a0ba348007e1495ec000e08000e348c200800a2d665400560803dcf0026c080a20809007000a0c82f40d6eec010e08003d74cf2f881ae3b87f400ae080a70f0015c0802a08e63e100002480540806d990002dc80060ab8b800120802fb301fcec805608089f50004a88034080013d080015d037501006810ba70003008098830001f0803c85d708001c08047ed002760802a29a12c007a0809c0100036880060c3dfc00520800c5b002958801e09c44400560e80c000fada99ac05ac08030a90100a4808c080618b0108ec80360807169000350802e080074b5110448012bd98d00056080260f001fe480120b4b600076c990b400020812f2b0015d08096,
  0x80bd6b0001d4807e332b38015e15ab4404722ba208002001b788001801b93800360809947010c64800c08010b10f4b648004074dfc00720800a2100bc2880024da2ec00222375a0000e08000e505820480b808015f700651c80029c7210006404e438007419e56001d40810c790001e8802a03221c00ac16c35c000c099f3c001896b6dc00ba030a50004a0364940052080007105179881ce0800f950272dc80fc2746a401f808003290136d480180a8abc00780801e2b0c0b94805c0820a250001dc80060800dff002710804008020330d5090804a092bfc0006080a6c10003d08010034350002c084a1c1000268809a080002908961c800e0817d23002a38809c036d70001608001cf061a1c80260f7bb8039a865d94003e2618c8000a0800515109af48008080e1ef000604801c1830b400540db9e40146,
  0x8000e96855ec8130678fe403780716f40056080078b0203808060434e40005e0800595066a7480a208214e10012c08008938ab000840278f80046590b8c008403ce94000608057ef00e2f88002080152b009fc48004042d140012080341900088880140226700006080051b00b0ec80480802ee7003a8480a008004a304bec480bc0802135108a5480cc0800257d71afc8376333228000e10f904029a1ca9980130080038f010098806c0800f4d0a32f0804ed2e67c000e080040f0d8f28800a08000a3b1681c809e032168001c0800b2d1df610800c08003c70255a880860801cc9006ed48006080025107d6e0805808029ab000f908074389ff8000408010c1004440802a25ff44002608029a10005608066080952100071c8154083c49100003c800e341dd000a0080a7290001b0802408225ad00016880140bed20012a080c203001404804871c7e40002080057702c66880ca,
  0x8008c30035e080240800f5b4ff0d880040808dad00fbd08018080169707afa08002180002f2c21e4802a08077f30028e8803a20b1c4007a1b07a00046080006b2ff91c800808053f5004b8c80520809509007920801a080198100a43c803408002ef011904802013756c00102b53fc000208008a5061b208058044af0005c0808e79001568804e0800481111cec86b403a72c01a215d770001e08415490002648038486524001608009fd333b288018081826f0011888026080109300328480708647a400380802bfd08ea44803408002b321755480440802c4100687480281b222c0008084bcbf0002ec800a0e2a280020033b0800783b52b80022080881f003a7480c808104b3000a7c80180c739950000048022080d1b10008108012080060d009a74800808010c9003274801e7a3cc000281bd1d0000209436230000148030027454002208004d5006558825e0808c3b00098480fe0c0c50008a,
  0x80016701d0108014085c5f9000028800c0801ba70f4f9080280801c3d004800803c3fd638005002d4a80028085cf2900004880b00a5a4800220807aa100ccb4804207be100024080080f3642d880120930a1700000c802a080def100567080087b9220002e776a8400384623940078080469d0006ec801808009d929969c80340266c4003c0b63dc00680801b730115ac826208000bf0dbb4080bc11f0d802c808251e70006d883260800827004c7c807044669400c6180000d69ca80801204032c001e08002f502b560804a080be15002be4800c808bc400280801319005c4c8032080005902dac0802408000970800119036359001c080079f0aaf4080507b4ca0004208003a90daccc80060acdf0003008021e5008e90800c3ef0f8000a03c564004e08007e10021a8818005bb1801fa08a6e5300001c80b4412bec017e080139f0a023082dc08002f90d8738820008558a9000188803c,
  0xb5de440038082a9eb0003bc801e08208d90009e8800a080085f010434804aafa92000427015c4002e08004a300aec080180a0350000e0807c3700032c800a080f0c50004e0802a080f1e70008648078080044504abec80960800065058830801808005990060c0807e2f78f4012808012530109b480cc08093a7001624802e08032ad040380805c4a72c8003408008593f3c60807e0800683022f74804a08006ad0f4b70841480fd580244a16460000c08035d50877f88168055758000c22f7a000260803bb7030bec803c4a55c400220f0888002615743c006403aa1c00200800fbb02052480221b1080007e19226400740802443003ee4800429fb5c00aa2578c00078080118d002fb080b80800aab0024608024080094d0095b880620800d2d02035481201306b400841058d4058e08004ff00f7708010148a7001d44162680006164a840006,
  0x801f99005a5080280801127076f20800204259c002e906c0000540800c610b87e880a8080005908005170433c90086080663b011b64805e5e05c0000e30d8940066b44f180006a5b3ec02100820a4d00056c84982b057400400800649035004800608000830800259076cb10012a76d84008402643c0032313460000a080010108b17c802408005810f2544803cc1f8cc000e0801c190011f0804208f97b7000014812a5d2388004808002650800329008869005c069110001c081039f002c8880780c0468002605987c0052080002f0dcb188002091584d00001c802a0802531000b60801e05edd40018106b040046046998005408000e506bdc08024080671f00082880ae086687700015c8206080078d02143086d608000a70236f48036058b4800180d4ad8001408061f10009e0800447d1f8001e0803199055ee48014082201b00009480060dd308002a080166d0c92848070,
  0xd4544006805aa1c006008049b5005014801e0800b112d935880045665e0007803081000febfa10405fa080008308005170459410052080003508000fb5ec3ed00720800eef0073f8802c7cd0e00016080013701cc8c800e361e280082080065517e8248032080092f099a308114061198014208ce4dd00006c80669ccb580014080446502c0f0800a074cdc000608005db786270802c08017b3000d2880220398f4002c6206e4000a3a3f980002080566b02e5dc802e0800ed50073c88008080e02d00087880787c703800701ddaf8006c1ac730010e08000ef08001a306c89500a403e02403700cbfc402ee082cd910003308006080738d00fa748002a3f16000280801ead003ed0804a0800853001afc8018080194504bdcc8006081b5bd000400803608000bf14336c81900801e4f06042c803208009e3038b9080340b7f4800a408c1cf3000020801804aa7000ba2be6140006,
  0x8005ad00526c80520cf780008408013450531a881341283300226a093d403e00800a5703fd6481480800d1f0dda9c803202b8d0004e3c9a9c0022082cbf9000270806802ed20000a0801b05031c5c8056080e1290006a08072bdacdc00540c3ddc002808896d100002480086bbcdc003a1047c0001408008bd004468806a080824900d5cc80380971f5f0000148016080010d080032b031729004e08105730001a480123fa668000635a8c4001e0807a2d0028e0802c080026b03fce88022080139f000cb480620f94c000fc0800ce30015f8826e080556700d1348108080cbdd00066c841a0df0f80306080051701487480060800a7536e970800e6e0c540006080a9df006458804c0800805625830802c080031d1c2688800c06a360000a082bcc002602d9800006b599e4006067ef1c000a08000e50800209019321006839f77000100abbd00002160ffc001c,
  0x98bd800e2088eaed000024842e1121a8000a0c52a4012272a940014408136bd0014d8800a05f22c0006080649f00a2d88026080143b0352cc8046080d3970006c0802008095ad000880802e05175c00140801fb5001004800a080003512a368803c6a653000b681bcfc000c1bc65c00a8082c040088080abbb000f0c814408942b3000024805c0775b40004085eac50000cc80fe0d3d48002a0800d8704b7fc80585d5b44016e6b9328008c20603000e80800199601f80856c080976f000188811808000fb03046880140803f0d0005308018080059f03e7a0807e4d1b5c00180800df3002f2c80129b8d9000360802c5700124480120802e5b000ec0802a09064c005a0775b80064083786700009080800838d0003a08d8e3500003c804e080137b0283e08054080016f02b3c8811408006550c7f508006080017508002f50101c5004e08031d50031f88012081d04d0007448050,
  0x82cbd4009450be9c002c0800ffd00190480780801183001394803c20e24c000c6e4a0400c40ffe4c00fe88d720001c0d2a68005c08001194b3910800608016bd0070e480160802ae302a25880b60801f75103994803008418030004dc801ea1c690004603f8c4004e080002509580881c208263f30000b4855a08024b50466908004080644901531880d2080220901ef6c801e08219eb0001088008080016100eab880480801a030538e880240858c0900028080340804f49001cf8804e080013708002f501467d0002220ca8003c08069d3011e0080120800ab5041f8c801e0804c67005aa0806406baa8002038bb28001608008411131b4805a080040924a00880300250c8002a055fbc010a08139190027108058d9c5c0000e22515400420d4ba000180451700148039120009809a630010008000c108001bb1027b1001e185544000222759000f408004eb021d388068,
  0x800a7f01c9b0808c5227d8011addf2340028022efc005a02fd0000023ff3740016080035f0063f0801a080251900175c8054080036d00f3a48004080025f0800641006c9d00c20800d8b00e6f8813c130d70030608000fb1c3974827e0802333000898803008324df00090880220817f21000264805c080addb000e6c80060b9780000a083bf590000b4809e0b8c10006008001af09c370802245e814000c08006f70d46ac800c0800329018e4c80120800acf04819880083fd4d800ba0805dfd00028c8028071e8c012201f24000c60801f0d1147048048026c5400180301940004083f00d00018c8066059d60001a0c4acc00ca080214f005598833c061da0000c4befb8004e2c93f4005c081948100084482bc0801cc912c2f481a60803ffd0012d0805e080aa4d00afec8002078050002808018eb1a5c20801808063eb0005d0809e084c7db000404802e04de38007a,
  0x1ac53c001c18cc84001e080c221009b2880b6bdeb3c002a0ab098003c032240001002a4e0000804cf3000280800445b0a6c080960800059ad478c802a08000e396a140801e07b5340008080438b0007f4808208004270081f0821207ba040006087d4e900004080280800c6100c9f0807e7fc61400fe0896c8003008407cb0000e8804c08024af00af80803808011ef00f7f0801c08d3e1f000018800c0802bcd05c340801208005f3197ab4802608000c7076cf080041e82f8004e0804db1034374801a08008e181ec18801834775800306e1a1802ca0800427013ec480f48525c4007808006a30024e481460800059080044303c491009a080003b080004f0a2b6500d408000b3020774801608ed7ff000048801a1a4fc40022080014b019bf081dc0864549000058824626dcd4003408eca3700006c8014028a24000c0bed5400642c9acc0012080f17b0005b8800c08064ab005e808018,
  0x8001d300960080a2b76624003e08004eb0097c080120800371009dc48034081e9910003248090146484005020990c00600814855000524803a080063d112d40806e045db4008432d26c00120800a6f560738806c485c600022080409100278480aa0800dab0541188004037ec0000c08006f1009df880200aa501b00000880580805e2b009ee880c034a8680774080007f08001751a9cd1017c1073680012034f04004059168400505d6ebc000a080013300eb80800c081386b00256880260800239008c6c801e084bd630003a08048532310002808001eb08c10080b0080028d047ae0803608974bf0000ec800a12a6e000440401d8004c08000f100f600800608016e1052704803008003f50227c480a80800b470321cc804a08023b10011b0812604f1ec00cc081437b000134816e2fe3d00310080060d0469508366176ae4000c05994c00240800e351e675c803e0b3aec7000008801e,
  0xb339a000140d3cd80072195f7c000a080109d0b0880802a08004a9015d7480180a4ab400320802f09001f788028080cec90087188096080001f0d85dc80080802c09003d64804e2fff3001ae083b8db00003c821c080179f00e84480f8080125f00a57c80462d8ee0000c0801a110014288014080090516de6080ae080110505f2f4803c4fe81400963503600018080526d0027508042509a44001208013bb0029088060d9fb8800a60282fc022409bbb40178546e7c00c003708c002008004fd939a84801604411800bc080836500106081680314500006d538e4004825d35c000408083210001bc80a80942d570000248030905c04015c0f2574001480813c000608480c70000d080043f1cc800980800f4d03f188801ea97dec00340800cb300cf8481502c241c000e36aa98004e080020b05ce7c8190080006b04ea5c801e,
  0x8001a5420504804801b804005a120510002608126490026fc818a8c2b9001be104924003c02d514000a0800db70034f8831acedf8c0028080139d002d6c800807fc34006a0803ee1020f4080480803cb500069080a843f92000180802e2d02bd70807a1e846401c6092370001408019c70fa0e88018080041b09621881b60820c11000b2c80a008011e70285b4802608000e90f68e080240800fa758802880361c7d94002424bb6c0040be6a9400540868d400d4082885f00030480040b5a4c002a08000ef080010d011419003208003d125213c80640807633001c5c812e0804453019f70802e0800347080038b0043ed01fa0800e9b03c8e0803a026c1c001a0311d8002808fd7800980800097080009d073ac9001c02448001e011dfc001b008000f181dda0801e080b65f00201c822408000a70344fc8084087cfd900006480400715bc002c082697d000f04800c0806caf01e80c8022,
  0xa9f758020408000890232e080b0189ac00030080175d02356080520800e3b00c8dc800e037a60001e0802e5701ab7c80280846d230001bc80140382dc002e080002b080003d0aa5510008400000208000bfa7e9e940640d1ef80024080279500441080080800c2502c620806ccba59800040807e9b0006008056db1dd400ac080d24001208003f1275628802c184180004208006f1c0cc7c80a28763980096174104028289b9e80400504cd800180800e8f012a08800602226c00240832bc00361b1c380048080011b018ee8803c1736d000260800f47031b1c8054080e74900089c800608009d90035f08028080009508002e303e64100180efc10001e080109300fc54801a080fbc50002208060022760004203109c0040183204006e0801bef00170080e40801c270814a8801008001eb48e26880067cf044003c08008bd02a2f4804a0b96000016,
]

theorem S0 : RSFrame.seg 52999968000000 52999968997336 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010510500014114510514004514510104514510414414104104400001115105550505555001554155555554515555545545155555155114555554555545555555555555555515555555555555555555155555555555155555555555555555555555555555555155555555555555555555555555555555555555515555555555555555555555555555515555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555515555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999967991808 0x0 D0 7594 = true := by decide +kernel

theorem F : RSFrame.finOK 52999968000000 52999969000000 52999968997336 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010510500014114510514004514510104514510414414104104400001115105550505555001554155555554515555545545155555155114555554555545555555555555555515555555555555555555155555555555155555555555555555555555555555555155555555555555555555555555555555555555515555555555555555555555555555515555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555515555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999968 * 1000000 ≤ n → n < 52999969 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999968000000 52999967991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999968 <= b) (hhi : b < 52999969) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999968 52999969 RSData.cov b hb hlo hhi
