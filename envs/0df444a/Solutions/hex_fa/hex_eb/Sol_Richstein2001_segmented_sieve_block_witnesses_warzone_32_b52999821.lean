-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999821
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:03:48.781109+00:00
-- url     : https://prove2.me/submissions/6aa60ca9-3551-4c6a-849e-adce44344a83

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999821. Every even n in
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
  0x80021d0114d0806a0800d8d0021fc804e08030c700bbe080387638d0004c080064902b188801e22c64400083c4e8c00240800c5f287f54800a080095f06657080080800685003fa0803a0800c2558389c805c080018503664c802eca1928000605b3bc000604b3c000720a2fc0100000c8024bd789c003208022870069508054113a88000a02346c00a80807f3d001aac8024080229d003cfc80741afa440030080bfe1004a2c801c080005918b244810e080222b003fc082de07e1c4061c080015b36690c802443e00c0014d5940c0072046498000c08006412be26080ac02deb800483ae0d8003279249c000608041f300bc48800c08020ef003730800c08002930e6af880120803d6f0007b4800a01a6a0001a0578d400040801bd700669c8012021fc00018080079f005f7080120e5a940024080cb3500059480025622a000464d0274160e,
  0x801a210ba9f48160080b7cb000144801e08000b527d8c080380805f63001c708072ae37b4003c0a277c001c1621a4002408000d375a10480200c9f2c002808017c902da8c800e080ab89005fa88018b1ea880040872118006c37cbc002f0072620003cb12a6801ea080026908002a50174cd010e0800eed27f1f881e608bafa1000024802008b4caf00001480825d71b80068025c78001083164800260877adf0000c4803c33389c0010080144500242480a40c3c8c00480800859003494802a080775d000e1880420214fc00360a5c88008408001df1390308010053f700012bca5f4000e080f79f001750801c08a228005a08004491d6fdc8002080003508005510c23e1001608006851b1fa4802c081e313000214805a02f5e8003618035c00fa02df4800240801a7d024e40834a0800e2700625c85760800ce3276bc08042080177b028484808808010fd0d3dc4800e,
  0x1fb48c00420800f0b2f5de88066b4ecf4002c04e9ac000a1202d000422698140048d34d9c000603303000068665d4007408045770240f4804602be30011a021894001a080011b080036d0428a9004203d27400120802fb3000700806602135c001c0800a3104fc44815c08017bf0080ac815c084ec4700039c801a083b66f00009880720803d0d007ec4803c0d54840048131564000a08004cd0034088126a66d7c00860803ec900130080040807621000dc880840ea270004e080343704373483b408125a10003fc806c25449c000e0801b910e3f4880060800f172cedec805a08058c1018418801e08002cf04e8bc800c0800655cb4224806406ce1c004e0800fd359c880802c0800067080024112baf9007eafc6b4002a080008308003b9044a9900040801d21020d308008080107902fcc0800c5665b800060827235000e9c8130081bd790016a4840202b278002659f6fc0018,
  0x80660700e5e0808a0cac740030084880b00006c80ae08094e10021f0802616e25c0016c672780020080139d003428801eb4b8e4002e080004f080035b0eb8c100a208004251f3d348014081604f0000a48204080259f04f9e482a40803e410022d483da08006df003430810642531c0042080188f076ec08042a8c414003c071424000e3451580016d1ffc400781d9dcc002c13f054002208f850000e0803103072ab4802e099978d00001880723ab8ac000232c65000ba088edc00180a2ab4000435bc14000e04a97800240e6800005e0800eb701e3548002080016f028540808a0843e4700036480a008498a30000cc80600804f9103c17480cc12296400c8084802300018482920808e01003de0804858b4b00008025940000c080110b123998804804a4b800e454dbd0035a0899d01000104804008014211bed84807e08002ab0f88e0811a,
  0x80078b00361880420e8fd4005008004d56bf1f4805e08d664300001881dc080044301943087600800119031d108026080578900350c8022b45e80001208004551a45f4803e080195b130220805e0815d570001bc80fe0320d8000a057804002066b48c001c01d8d400205defa400104b50dc0032081f2bf0005788012080bd9d000254800a0804a2300126080020803ec30012ac801801ab4c00100806079000ec480200804d2f000bd480b2080004324ed488012088d9f10000848068077d2c000683d0e8006608f300b000014802208035510022688054080080512d4108104323fc800dc090ff00248080085d010c608102080ab19001bbc83ea023cd800fc08004bd4332b0807c1c63c8004215630c0006078d98002c08001a308001b101d2d1000618accc0034080ae9d00023480500801fe100181c80520b98f8000620ae7c00020805aa302ca68800c080b98d0003b08058,
  0x800209023ce880501f0bb8001e039e5c00cc2c7b3c007008002ab025b0c80665a2bc8017c0801e4900197083a0080026b017bb080f20801777001934801c0dfb9c0036080074f006cd8800807a8d8003a08010f300506480aa02963000640bf3880014d3a7200156021e3c008a08000ef0366a0803c08000e9636c08801808161e7001688802e091014006c080067900a3bc8014080022d01d8ac800a080085d423438811408003fd0404a0802c37ea580004080063d02e800802a08007510020ac806c042384004853088c026a02649003f8080016100b4808090020b6000c004472000ba199aec008e1005f0006c03a09800303ef2c8003204135400349128640026080112d00e20080cc065218002ad1d8bc0010080246b002a6c8020084450f00004c800c134f2400187cdc14003408004a901944c804e,
  0x809025000334803a0812aaf000228802a17361c00140805fc003a080127308b008801e080cff100072c806608099f100ff008050080106912656080b41af6a80018431608000a02708400e4080078b00360c804802e59c00380957a0f00001480220359e8000608005ab003a5c80e4080fe1d0005948054080041b2eb7d480c0080040904d12480680846a750000ac8016080049d791490831a039ac4008a83f308037c46bf300014790b380028084960d000108800e0ce09d10000048036452e10003c1353880096078c74008a08000e5037d98814e1f391400244aa9fc0008080ee49000b448052080003d08000611708e1002c0800eed52b118807209570f300002c801839f59c001c08003ad00dee4803608030230038d080060801e0b00344480961a6b980036424df400420800b23019fc8803e081f9b500043c811e08001b10409b0807808033b90243c0807431cd180028,
  0x801db71408c4801823f80400106a12a40014080582d02215480040f02f40012058638000e0f05bc001e8f7cb0000a0804787001ac4809c0803d2d03b93480140809947003a34804e08014cb0055c080280802f810439b0801ab6bd6c00642e2bf40008080038b0f529c80581bc45c00020d88f0001608225eb00081c80a808005931b297c8020080f8650007b4805acfdf40001c09098b9000018807808003fd00b0e8800808026c9000cf8805202e3d4006e0e948800282962980060085295b00010880f208003b3053174801c0800a850095f4802c08022090033dc807e08009f516f9e8830c080691700071082520800e21118ebc8114058ce40018929da4001c08019810141cc804e04bba000020894b4d0000dc809408032a700708c809803e4a4005a083798700019080344c35a8003c08001bb00b5b0800817dc20002808000bf017d908018080152b003060801a,
  0x800a9f02abfc80760800a1f2a9a20801e0808851003f3c800e210428001c1b6cf0000207e01c00647f9224007e0800b7b0400f880ea08019b10a09bc802408006f7003e64800e0805fe7000f10805a17459c00a827941c00280a134c001801a18400260800481868900810c0803095012318802c08020c50156b0800664dc3c0012082c94100076080040806d3f00055880da0715fc02aa32e1d0024208002bd0182a481a2080047f00844880d40804193023d20813008000fb01368080240800d2b01c908800c08286c1000060801a080518f00047c80a00800a67003ce4808c08003e502764c805e08002bd114198805008006b9037738806008000b30800335058179003c080023308002a504280100ae080045500cf74800602d2c80024083fb0000409eb98002a0805e1b003b4c80500d0174003408098dd00018c80800bfcfc010c08696bf00018c803203c130053808067bd00630082c608009d90f980c8054,
  0x66cb4005a080018d0a5738801808172670005e88048081497b000558800e1b3c74002e080058fb2b000801a080074f03d6e4800c080315d00892480489887b4010208032c9046f6081001000013131a60832c215ae804f80dfd48003a08005cb0835a48020414d04000aa85550002004723000060adb4c0004027a44006008008ad23cd3c802a0807aa10002b8801a08017c9004d0c802a08012b906a22080340800061080011b10c0c900322a5e9c0028080204702859c800c082be5f0008c4805430b37c000609231e1000018801a056eb400661657e800100800083080010f044569009002584800b00d6b6801c8482ac801c0080087164b1c88170081c06d0001b88426080166921161c80b405764400281f10ac002a080441700255080120822b6d00039c805a1be628000609cbc40006080074b002160801e08299570004a480142007ac00d6080399103e7908002,
  0x161d00004209975c01265ac330000e080051b45acfc803a08091030005a0806e0427ac003a6be5f000aa19d20400060817cad000130805a762cc4003608004451addf08394291b8800e00836d7900053880340800a6707e180806e0800b233712fc820a0856d850001d080d20229dc00480800a391d1db480420800e2100f938800a2592840012141c60001e08022b7003504800c0801ad50526d4800e08000ad08000f105a711002e0ce0f4005a2198a0000e051c1c00602e052c00ac0a81a400e407b3cc003205f3c0019c08183cd0004c8809853594800fa085927b00005481c20800f6700102080da76b304021080dd4c014e08003131e1b9080541b47b80014c142a00048080323505b4f0803a0426cc005a08015670111d8801a081260d0014a480180544b4002a08003d1016030806c3c71c8013008000d308002e70208390006,
  0x35d90001e08012c10c696c80360910080006087f0e700003c802008021e9065714815ace5578005408016e500ed60802ad2d04400723e38f802540801615019100806008005cb0062c0800411bb48017a06b07c000608004cd122778802408004fd6a31d0801a08012d108ddc4800c080607300196c801c08025810030fc82240800eef1b392c81785ef41c00ba1bfe400014565a68001808010a3003358808a0803d75001b04801e0801c19012998802a0e93ec00c405b19400780804a030093e480c86c2d340186080056500307081cc1c83d800080804c57005c68800a080009d0800727028ca5000608025cf0065e8805a0800c5b09105c80240805c4b011c4c80200805c7700059c803c0827d8b0000c48048cffbec01fc080ede50002c48050bb2134001008000ad01ce3c802a17dc48002c08008270061c080a008058a3008400801e08011c500660c805418ce34007208007bb9408a8809c,
  0x80031d1c1eec801e8b74a8003e083aebf00037480060813391001720803a08012af01b0cc8048080002b08002bd0893650048c7595400080801517003034801608000df018810805022811001cc08086750001f8801208017231014cc80500800595077bb48022055290004e01b75c02b42cfdec0180081224700018483840800427009a94801008021e503c864805492a5ac002a08063c50062e8803e080051700ab9480305eb4c4003a0d35d80098080c4c9003818800a08013810bac84802c01c2f4002e1b2a6000480802065029b508012080013d02934c803008001e70df3ec800c1f16ac003e0802a550014a8813e080020901bddc8004081169f002bec8012080007f08000c5038bb100f608028df017ea4800e34ff2800be0807a65008cac80141dd4c400341216d40012091ec4b0000188030027a38000e5d862400460806fbb0021f080780800277006960801808388af00015080840800265050f28803c,
  0x8003a900a71c800802aab40082d6492801142721f0001408011590de63887380806f8500a198812c0802ec100b120804e08065e300feec807008051c100f89480fc080013907f3ec802c01b494000a02cd00008c08019ed001198803408008a587ac8080722d26dc002609a4b0000a03441c0006080292300255080021705ac000411eb9c007ea4bed80030080a0ab0038e8801808010c90023b8800601e6e4000236d418000a08049190031ec801404e0d4009a1033c80044080139d0d4450807e0c161c02ca0804fcf001c00804c080952d00b59883803a02e80024080062f0064a0800a088bf4f00003c8054080147101266c80ba080003b08002090582f100480fd86000420dd4fc00480813faf00120c80a408006cd00eb04807208ac1d7000020806008028810379a0803c08003b90046a8801c0800ffd0081f08006080064d005544803c0768fc00ae9374100096,
  0x114c9800280802add0432d8811a081b8a70000fc80c85a39c4002832b71c004408004b102b714808e21e130002a07aacc010a01a1580130ddd2e8003c2b8ed0003208101a500020c80822b7e98008008064f9009dd88048039a88005408034f100c1308010080025f02c31080068f9454002c6295f4002e01e2d0000e080014b08002f500f70d000608002f9bb3e38803a05f46c009002f51400028cdb9000609db4d0001e080003d08003a106901500760800833005ce8801408182b10002e08040152fa0005003b0000412080444501d52c84920dd6280036022974001a08164170021588018cc86a8000c08c8197000050801808060530006a0800611042c00d008009eb042354800e0800449004d78803a0802d3b00210c800e0859bab0001488012080012500c5ec8042909c20007c0801ec50007c8800208000f1176dd48010080019101a5a4803c,
  0x211de8001e277164006c058aac004a0d08d0007608000b306fdbc806c080042500dc14824e0853a9100005081ce03494c01a2081a131000ff0806e0800dff5e42dc803603ca88005809264e10000188098080017f44b3b881d40822d69000080806a08fc7c000c064e9c00840804f25010494802a14d6180032083ad4003c0810b2f0005bc801e0803a2b010ee0801c986b08001a080110b000fbc80343000003bb8834800c100008b07122c8012080050900f2d0815633ede40066160ba8006c08278810000c0803e0803d03000a8480e20800185016f80808a0802c35018b048066736fe00020080028d0414a08006080103d07a10480360456e8001c04c590013a08005b3049ae4801802108c058c08000971537ec805c10003d700b64480704becdc0002083028900026880301669b8000a0344ac00380821d850004348048081f67500187480360813ccd000f088060,
  0x156828004e08013f9001014802a080009708000f1288409002acca17c00200800641cc0d3c8036080049301fc188088080903b001728826c04fe5000c40803cf102b638800c04161000480810f57003360800e1f5e9c0034081068d00021c804e080b0410051c080200808447000c808078080e01d000410801c181908003608159b3000174803808b43c0048080ee73001c3480360809ef5001780801c080b2d3000c1882ea328a4402f414725400ba08132830000c880480809bdd0010888052080ff2f0039b480120808f9f00054080b40800d3f03f10880480822fbb0000a8803c0800dd511cd90801e080017f124e848236a98e18000c080933b0025f0806408000c7080010705f4a9001408070510018208010080035500b880807a080085101b1fc801608004930d19a08012080035b080083f0053ad0044260bac003608006d3006d7880a00801ac90020b88012c3972c00680c3a0c00820800233015ab080420801a7b0ba2348014080044f0fbbe48016,
  0x40934002ad1feb800160802479002de4800e1d4950000a30d14c000208678a7000028800c080022d01b4a080520800e7102e4ac801abbda28000a9dbbc40032080018d08001cf0d79b14048080e2bb001b408058040a10004a080014b00d54c801e4687400028d86f90002608ed55900004c80120800f4f40e700803c08005cf1bcf3880360cbc06d00000480d80803ec9000a3c82c408372250000f4810808018e504087c801c080148d022434806204e71800040800e6b00111080480800fa163d7408026063904003008001670623cc8142030330003008657d10000f080480fb0a001d610944400880335dc003c9ea36c0050080214100199c8078086016900019480169ada3001b2083433d00077c83c60828cc9000640807609726c000e080d355007df8829208016750b787c803e0811461000128800a3b9424002a075510000e124d0c000c080279b0144ec800a,
  0x80055100495c803008056e700312c801e08020e300be6880026ad18c000a060450000e080370301dfb4806ad331a0000e0808a5f001b5c8006080059f015518808a04d39c00345ccc7c00c0080cb87003c8483260845a9f000070800a0bfc94002408004a917e16480c6080341b0006788042080150b00c6cc816e1f9ea800680aa5180048678ec80028069078000808093c700353881bc080595701cbd080460800b47004bcc80563ee268005204d9f4001808190930001ec802c03eac4002e0c3d50009cab178800780827ccb000168803e08058a3000644802a08063eb0008c880f00804eaf01c568808835dd38004808017b9000be8800808c36bf00002880660802965001514803c08038cf03797c8052080038b3221408032080041901576c81cc25e1a40198080080507f6bc832a0800e5d023ac082c4080d1d5002058805c08000ad080024b029b01001caf6068005408066b5005e20801a,
  0x76cf4006439723c000c080c39d006d8c800e080101f00b8b8801608004cd51c1ec80500802b4b00493480460802c2301fb30801e080011b022d94801408024a10007e4807808021a1006554802808000c5260f34803608001a50732c080d2080017f2307fc82a60800ae71682108458083693b000220801e08003e51b725c808208003f1009ea080083c205000120802851094214803aaed7b8003208107f900028c8016080040900403880141be900001e080046306b15c80660fb0a8001e0f5f2c00940800017168d5c802a0804603029ac080260801fe105071c80160971b800b602b3e4005a4f640800040803dab00a560805a080058f00612c8032089140f000038804827ed68000a0801e3d015f54808a04bb1002360810d810051ac863c0800bc3012f5c803c45ad44005e080004908000bf79b949004208000df2c9a84803220cab000900ac51000120800eef0337b481240800a390aaa6c801e1433e80042,
  0x80d01f0006fc80780ac3a40038080292100bd7c8006080019105cc60805e080119b10c6d480181b50640020080001f08e5bc8036080153d007438801203cebc0024db630400784157d4005e0803e11003330808008003b30081b0835e04af6401a6080035b00c2f880c60978f4000a08013f30023b8800808028130075f8803a06aa4c00c008005ab0cdbcc81940800853049f5481720800529bb0428803808008a500bba880044602c0000e1a4bd4002a270d3000120555c4003c67d4f40040a6a40c00020b0ab00004080543b004ba880fc240090000208162b30008b485140ac4db700000c825a080aed10001f0802408000ad0537c88064081b91f001a40801808015490056d0804211c0c40032080138b114ec8801805765800905ccff8000c050140003a8c30040066080032b080033d010e01004e0801b9d004c44800c09f4d40090082490b0000fc8044,
  0x812f79000140803651f9f40012080065500245080ba0a430c001008013912429dc80780804625004b24803608075bb000e40809002eda000b00dae400090691960000608000b501d7dc86fa0301200092361fb4001608000e90c0330800608012b500615c804a1437d0001c08013f9034d2880780b3178000e0803edb018acc805e0800ce307fe30801e60f90c00c805a88c000c1b5fbc0046080009d03354080a4b071e8000604d83c0040080f2b90012b4801e0801f97008970806e26e0cc000608cfc8005e080078b50fbbc800e68a53000660a9a9c00540860c0b000034804008000592d4cec807e08000c108001371a160103660809f6100741c801a080052903f70080360cd8a4002e08001bb85e198800808005770288f880be042bdc000ea5ba1000de20944c015ab2ff2002e80800083419190813202f6ac001404ea0c001c,
  0x85907d0000d8803e0803d1900193c80460800bf5007800808a08001390163a4803c0271bc000c08001b108004d500be8d000870ca84000a08002d7030be8800e081999300009481661b873002b4226648002e095a00300000c8018023d9c007aab2108003a03ae0c001208133790002d0807208064f90025a480ec080141b00a4ec800c43c324006a081853b0000d88002046b0400721170400010081a4650001e0800810ec100048080006d298d8080a00800d3f030fc080360802b27001764800e0f6908007e21e62c000408901f3000084805ac14700001a084ef0d0001ac803c080001f7193ec8054080fc430013948028080035b01070482520e2d28022e1a46540126080524b000f908204663168017c0e62d000160ae1bc00020812b810005208012080d021001264801608002810122d080240247980026082c04004c07af4c00862e9678000c,
  0xc762e4000e08011052192e0807808011690463f08022080d48d0002ac8018191f64009e020e40001250f53400108f0784004a074a08021601c95400100819dff00009c803c021a2c00f21b0940028208040b101b5148076301a1000a808001e708004190129010014031058003403165000660853b7300009c81564670b801f408284870002508054082dccd0000588024811120009a0802f4500a5e480380801979020adc805e491940003208355e7000404800a2d56280036744ad4004208008f5c4de0880688acbf8005211799c002401fa7c03a408081df0013b4800c8710b4000608045d9000b908004380118001a080018d0800287019a15002225c4100018039180006804cf70008a08001af080028301f6e5005a08000e90da638807808000c519070880f0081241b003b3880780a48a8019208060bb0008ec82fa0812515000a308004,
  0x306a5c00787900740032d3686800300802141024e78801232ab8c00280800c6d0057b480145dd27400460d3050002c0804483000cb8812008007e100494880a808074b1010d4881ec08005d187a0f080820800b930936fc80360800d852a42008006058df4017a0801951012f0082280801b050edd50811a0800c110af3bc8014028acc0078b40304006a08025f700ab30809c0807e7901294880929b927c00b20804e1d004e30806e080f0d9005614800c07c934000c0800a210112cc8048556304008208044bf0017d0808a72729c00f838273c005ec0e49000ec05c5580030087d180004080065b22e8d080980f31000060080007f07e2c0823e082f21b0001d481ca092801500001081661b3b040012080f233002dc0801e0649bc005a080028d1e0d508068080058f088880801e590f1402441f998c007e5496c0006e0820429000ebc8034,
  0x12cdfc002a0804819000d88808208035d500162c80248385e400382a4f84008808001b70d4cc48066080000d08001df4e2a61003cd5244800020c58def000004804c0800b29218a54802a08b94670000488006080241700a74c80140801a93000c7c802208001c9080020b041581009c08018550768788024092d0000a8267db0004e49742400780800bcb06ccb4801e0ab798002602d454001e0801b2f041060800c08001991e7508808e081040b00338480200804e350275b480300ba750300000485200fde9c00262ad100000a7aef8c00200803c29001624800a0802f11002928801a5b7c14000a01c89000320800029202b64805a080038b29c908800c5ac6a0003008007cd00d0c080300f5de0002e026d6c000608013c3052698827e0800355056f8c821c113eb400b8080e6630034748062045f1000340804c99018048800808011ef3c561880a008090730008e8804e08268d30002648018,
  0x803afd0010ac803c3b1ac4006454753c000c0800ed12101ec804a0b23a0004c1e37c8005a01ba4400020837f7f00007080340de6a8002608111d300191c802e080035906b40080a402f9c8005208014e301761c80ae0723d801a00860179000058815a085986900003c802a080210d000c90801e516b1c027c0ebf4400062cb2f00402080002b08003df113ab5000813933c00063864b0004014e9b0002008018c1122050800c1c42a8006c0f51e000360803373002b64800a0800dc726c2e080061a83bc0014080010727f7cc805408529eb00019c802808b60e300008480da1138000030c63220003c074ab800180a355800940802861004b308050075e30021401c06800b00ea218001c0800347101010833e082ed7500013c804208009ef010df081140800d2d03419880ae021d6c00404e867c005a02daf800b6,
  0x80048b00418883b6020b6c00ac097873500000c83380519a40024025bc400ba0871843000028800a08001e704eb4c80020766d0001c080005908001cf092a190048080080f013e78800808094e100dc78800408011593e80b0803607aa54002c379d3c00b202a288002a0801fa50048fc807e107298003221be7c00189e2c0c0102110080014e08bb3db00002480bc506a4c002e08011a527ba90802002689004e004807001fe04187c0010080035b2b4c64808a0800d81043b608002bb5d34001eb6bba0003ac8b884000608006ad064fe080a29275ac005a0c5328001208010e7029fac800c0774fc004a0a815390000088024080023309f2908034bc1eb8008c1adb30002e0232d40068277d8400880827e230003b4800c04e4bc0018080183509ff5480623769d80058080015101b28880026d3c840024,
  0xa64e0002a088004005204dcb8009c0e865000020d17a40012080046301206880041711800030080127103eb20802008023c9001d20800636476c00100273b4000e1aae08005e08006f700ae6c844a8a2a78012208000df086984801c08357bf00006c80860307c0003c6e438800469ec64c000608000d3080018d02f25100200806b5700055080180809d2700224083847d0a680024801010000c07e4e8001c7359600080086b84f0000e0801e080229d01334c80be04ed98003c030f900018044dc0003201eaac004618081000440650680016480b1c0084080011b94dcdc802c08040f7000574801e5a8b00000a080006108002a5109045000eab7f3000124cae3c00580223d400fe0808ef70002008064080074501f4b8802a22d61c002603fa2800c008024df0125d8801c0490e000b4,
  0x80b269000f18808c03409000100800f1700663083c8200aa0002a345c4c01f20803e6300062880a20298c40066084b7070000688070270c78002415dfb000480537600024236e08002a0801fff000b7c800c081da6d00138c803c080028706873c823c042dcc010201bb78003401b6f000ea09dcc8f00000c8056080009d081f7081b6080009708002d706e50500de0f9d2800360800ed1017cbc802e08029ab001da0804e080035907aba48012133260007a080296f00994c8330479bfc0010080095903e9dc800608000a308001a506b3a1002617e21c002a144740001608004630b0cc480f0080038f0fc14480120800493111b10801803b5200018080122b001fb0803e28948401ae37f2a802528837c40006080006708000e908b039001e0dfa3400120802a9d024708809601e69c004a21534800c620ff6c000a2f82a8001204c9d40032,
  0x8000650f36008014255ab800105873e800120ce46c001a0801c1304df608064080098f00865880181b23b8003e02dab4000c0806863003c74826408ce1a700001c810808018df0a4bfc802a080055d01bc8880282205d800841ee730000c0805e1b002808801808eedfb000018801e083ccf700020480240706a40092080036d0a1c20813809e466d00001080c601d434009a0683700024208fc8001208009c73fa884801a08003d71e25f08004a9e948001a08b924045c03703c002aba14a8007026bf68005408001c10e2ec080b408005930028f8802a08034690362f48012648f60003c0801183003d3880060806593006354805a0800617bfe06880240800a2100a6e0801e50ebb40032080fd6f00014080a2080930b00021480960800029080006755d1510030211f1001bc08040db0296688154080a64b000d5080360801bd90bc7cc805a6379b0001a0aa7a4000a,
  0x89e158000c1c9c5000741e0418004c0801d390085b0801225e12c00021b71380018b47448002a100000b564014c05208001bb00cde08078aef930004405cfa80106166ddc015c0891fc02ee0800e75717bb880b40800029113460c0ae08000a708001b7038ab5015e08099f100a58880b20801b470728348020081bf8b0007ac80cc080b92f0019e48118080132709d17c8002080060700c508807808050c9000578804803639800100800293009ac8801808038ff001458809e080493700134c80300906dbf00004480040803d33000444806208003cbcba8e0801e0801afb030a848036080017501dae880042532f0000e7e992c00068d5af80142080006b080007f02385d01c40803059004ab480c008027c01d24ad0a80036090a5c001e08417250003f0811c08046a90423c8811a080013d15a84c82140806e8100330c8134080394100044c801201bc70002e4fba5c001e4f3d88003c,
  0x80394d0149c4801203a38000140803f0b00de98804808001e700d4088040080004f161e9880080800337039538803c0803a13009d40805a08000b506034480781ef4cc00de03a6a000100d8540006808020650056f080100800b23013dd0804e09b5740108087af6500014483da8eadd001ae0800c7700264c81800801471114d8c8012080051b2384d0800e0803cc70498dc807c08011c305d0b480380dae84001c0803b2d0546e480060804fb703772880680803ec90018f8803a1786bc000203d0600016080061f007884803801ffcc007808098dd0029548022080064d0328b0804ec6a26c00028a57d0003c433e5800ae080010d20da34800c0806917005b5481860803e0503c7a8818649ee54005809a9bc00c81e98a4022c08068c500c3e48248082aee30000ec814a4d7ef0006a769d7c00323d6e08007c08039a702550080d4080c6970001b880120801e4f0f2f0c8016,
  0x23e47c00500802abb000fbc80d60c4578002008001a507bf08819606659400440a2bec020a131f500082081aec0012246df800022e241c001e051ab80274080028701c2c083b60800a6100dd0c805208018d900cd50800c080010f8855e880120b45dc00203c4c3c00340805bc001a2a05f8001608049e50017c48012023c58000e2d6fac004208035410061a880e803c9480050080a8a90003088154080150b08c3108020112d90003604429c0016080072700f9d88048080a213004ff8803c343590001a0837ca50000c48006081f3fd000290803c78b55800b87d83380056080044914ddfc81a226b0f804220674e401cc031e84005c02e604000c249b84000a581d1800780802a8b004a28804408011a50041208052080010d048f9c80680800d8b001f4c800a0de8b8009008d6805000018808a,
  0x2aecd00062081e79300010480120808225000c38808208001dfcb6094801a0357b0001205c1ec001008223e70011ac807a080101f00359882b20801fbb002b0c857aa1d360018e3f67f4000cc983fc003408000c118d104800e081dfc300017880545f47c000a608008e94217348002080c8cf0034308004080d829002448803c0803d9d00f570803c080c2050004688014077a7000040867d8000c0888ab70000f0803e04b434002412e4ec0004080377502af5480120808b910003c0806219a39c00900800f0700194c80ca08000475b97888104080a27d00034081f0cb502003ec0800949026e8880540806bdb00aa6082140800ae59e7e88800e05dc1c000412acd400200800a9f54c00480340804d810013bc800208038d50176c8807c08028db0141f0800e5f6e2400120a57d0008212eb5c000e648670000608172030006f480522c7de0006001b1e0001e,
  0x8001fd00db60801e1b402c00080801f01000c5c8022080047f00bfd08032080358104e634803c08000ef096ae4807003b58c00cc1b8cac01d0790264003a0807859000ac881160800049040084823a0800cc700185883b808002ef1bcb28802604cce4000408000b3029afc80140bc300d000004803c100012501bc14803c080283100097c802e08000a30e253080540800827013908800c0262b00068080cd5b004580800a0800bfb003c0c801a0836b4500005880823f25ec0056021548002803b8f801040802303038b3080300818af9000dd0800422e948000869b6a8005a082242100015480220800907a368c0815c08001074eff788210178428057008222190008588020041ea8000a0804045000edc80060803d3f010f68803e01eb74001e08050930003b0800c080022d0161f8807603770400481db614000e08119e700164080180811ccb004670802a6665cc00721c12880004,
  0x8006410226988012080399b0096b4824c082734300060c802426fff400bc08dbf8f00002c802801e2f4006e080004708005cf0371210042393e14002414a4b400d2080094f03a7b0802406aa18002806bc88001e080028d046f8c80024d6158007e08008dd006b84800a04b94800a2083c51d0005dc801e041988001434936000728c923c001c083a849000054801a080d70900071082a0024310029408007eb1beba88252905474007608000f1080030502b969000229d4cc0010093f07f00003c80a80de9fc00241a928c004e0811b21000240804808003e5031d1080061b5724003e7e8938006411c8200024367de80036080021d0074ac801e08000a708000c103d47100603d83f0009c0813e770001f8804a60934c000c09317eb0000148016028920003c080030104d3b88026080541300035c801c08016af0bab4c802008001014c025c80542da46c002e,
  0x8059b10187cc80760800b2303382882820804e3500a26c823a0dc320002c08005950877e88076d895040030d2ba5400120449e8000e4f7fbc002ebccca0000e04f34c000c0fdb64001805d15400220801bd10de1f8805608013f3017a0480ba08063f500083880180282b8006608031f709bd5c8126080051744e9708352265e8400120800283006d688038d9b6680004140fd0001a080606b00078480a2223f58000408007799b81d08090080022308002a500e8510036080006b08002bd0df9a500320800e9503cca0804608000f101e51c82b4b8e824024c080b49d00721c801c0e2914000824d39c001608010c900276080807b0620000a0c75540020d017f401180800e3b09342c801208000a308002ab0894d900780803067009258802a37466400140802c23099214803608017ff064420802202a71404080800223a45f748044080149f0011b48042080006d080036d063dc1001c,
  0x1fa1c8002e8b266c00320800f53001b08803469b340001a04f65402f40857c5500007c813e2a2db80006082aaa900028c8040080016f3251dc800608006a101e57080500800cbb0022f0800c0804255013c188004c91b30009c08002d75893c8807a45d98400580e0b8c003c080001326e22481a60a61e9f00001082400800f310f5e70805a081e30d000a1c80960800481003770800c08055ed0007a8801e253dfc000a080bcf300a2a880900815dfd001548803608025e1000f6c804a082b1a5000058802808000bf0316088042ccde9c00360803eff000df88012080032b0d24ec80de08006f118b62880fc0800347020cd084520803f91000cbc80120800bc3003b6880160842b6500003c80a80800ad900bed4802a080e017001158800e0c3a3b3000004800a0800427058de880620807ba900de04802a080397d0198d08196080064901a52c826408040a90004a4805608113e3001610801808000177d200080120786f4002208001af05deb8810a,
  0x801229410478814c089a0730000b0803c5491e80030779a88003c08015d7019120803ab1498c0044080010f1bbfa480220805d4100a7a0802a080236b003ec4804a04afc8007e0802903000f4480fa83ee48036c4d445000680800ed10090a0801808004eb54bc90801808000970215808016080125f31cac4801e080f605000be88008094c0d7000038804c0800c6d788490805c0802f83059e48801c08000651d3e80801e080139d00adc480ba9ae2d00038354ee00076080b32d00333c84560805fcf00a2d880320803d9d007f64801e080f02f000698802a02040400361116980054080074f8cf440804c087df80114080011b05a00080120800199019b0c800c0800c6110d934806e080e2570001b8802a08be3d500007c80640d0d4c01100803cd100083c801c08091330006fc825808ed1c00320802875003ce080640802c810334f8800208020fb04fec4806008007c3371414800a08001190a6a40801408127850008988018,
  0x800301022644806c7fd3040026195898003c0816ef5000fa0801c03fc18003e080085914e5ec8058080062b005bbc80322bfad800b83296e80026081b6a90008fc802a01ab4800100800779008298805a08013bb1a5ee48006082d35f0004c88030307818024c08005771268d0803608000e5bbf35c8320156014010c0825877000084824c08019451605e4803208001c10259908048080d48d004220802a081189d00106c806a0801aa7015978800802b5f80028080006702fef880200808a4f00f2f8805e27f654002ca7a41c003648aee801e69c271c00a208433010002a88004080b2f900210080a8661f500002dc29dc007c080286700060c802a08002650c9360802084d36000b2151cec02e8399714013a0891b670000688034080073715a950806c0d97280074080064700df90801c0800a9900631880060800a6f0cb1fc80a2051d380054899e20024c,
  0x15eed400240800abd0cf3b4800c0802f290201cc80e4ddd81c005013e32c00222263c8002608014cb002f2480e2080028d007ed8803c650e200122080b65f00016480100612840030080157d00122480e40804cf3002f948030263634004a08025ab011320800a08016bd006a74800c0801d870df92c807e0811d77001e7880a23fc2f40128080055d0051ec802ad601f0023e0800aab00de2481e8080d58b0001fc8076080187107069880fe3a568c002408006d916f54480360ce728002408004fd5457e080545f9a98001808000a70599c8802a2035dc004005ba94013e08ffda3000018803c08002a1080038f0141c100320808e510021048052080119b01c4b882040801a3502b11080fe282334009a055980010a74ff8401f808004192a00ac802e1256a0002408001f30309a8800c08011a700edc0801aa64ac40004080001d40c47c80e6080051b080092b00302901e008001c90800373009369017e,
  0x80cfcd0031e08030180000d800e80801408041cb023758802a5689dc004e080078b009f38801812773800600800115080018d22ef99007c01a580008a0817dfd000804803c05295c0060081adc100195c80560801efd000f8880d0081234d00376880301a03880018080025708002c501ee2901341359d004a20800d7900705c81d0080207705f60c805a08002bd007b688088080080f002bf880840800dcd1a2d40802a196974006c08007795b836c8002a4efd000c408077c5000948802a08001b1080028d0766750030080064d004a648038080b80f006d6c802427e3a400ae0801597000f40802e2988e40044080f35b00022c80220e200800300895aeb000078800e080b70d003fbc802e198840001e026124002c0803983002254803602e640001608001a5019d34807a09a928b000020806c0800233010fb880b803c768008a01b84c007a0b8db002400807e01001c70842c0800b9b008668809cc797c00046,
  0x804b430085d08012080045d113e9c804008005fb037fd480142705a40004080aa5900039c801824a92c00320865039000148801008004e1004668800c08001b708003b3008251004823a120003e080139300226c802e0880fb900007880440802803072140803408005810039a8800222b2b4006a080189d029a0080684f01b0000608001750a17bc8054749224000601af300016221c94006c024e4c00d413b6f4002808005514f7cac80367d29c80006052c740008060eec001e08353fb000070803408005cb022f38802c080277302dfd0803a080d631000444801a1175f801da0801d5300543484d82b2e1c0030046e9c0026285d58001608005959722dc802aafc278001277d7ec00f00822e400f808e8f4002a1e46f0003c3f6128000a0da91c004e08010bb022c0880b60801ac9001e6481120801df509ef88802c1e10600040,
  0x82ef57000280804003210000360800fef031824802a08006a13d11c080180a64700050675170002e2e719c001e189048002c081e92300088080180800665006c108186080091d01af3c878412b5140026080085f0066d0802a311a94002e2a84c0003e05030c001e0809ba70011f8801c9421b0004808002cf0083408012080ac3700075c806e0804a39043cc080340800d3d101b9880444162f0003c0806085007b2880a0080c0f1000918800c14be00000e08036e3012b8480f403fb9400060800e6b0e54d0805091453000120764b4004e0814e1b002210802a08053990060bc8076080011b02dc30806e080102b08dbe480046be23c00180809cc10002f48050307c5400480809b3500026c8030088325100005c800608000c5065de0804614280c01220803f3b048bf0824408098dd0008588038091958d00002887920a81ac001e080021d00e318802abde87c002a,
  0x80011b013cc88008244b68000c08005d50f7c40808432d9e800640542700008088a1430000e0801e3154f40016080529d0003d880140800089080037302c8f100f00800aab679810802808007e132ade0800e080009505d9a480c008013d500454c8064d7abf40170b276140568158f7c00440803bc302006c801e08bb6bd000028800c03ce500070107130003c09d15db0000188018080099b160338801408c033d00008080902535e001c008002d70187e08030080b7cb0001808020080bc23001040807008010c100342080300800751170700801226f58c003814c9440010080202709a344805c08025f7007934804e0804f19003818802a08001b7018e14809408001c1697e54802a0801cf90d41788098bc08e8003a026544049a05e3d000121522240016155400003c080083f1c897880182b573800300616f8002008004d5034798807212f2ec000402fcac0026,
  0x8014cb0274608024090268000c590f80002823b2f0001418654800160803aeb03daac80560f2e90001e08014330011bc80700801d9f011d0c809638eff80066061374008c2e6844009a0807027004110801408036af0211b8807014287800140813c7f0006e0800a0858f6900003c806e08009050104f080340808f8d00019882d20806fe900032c809a08009f56728d08074429ad80088080020908003c7011d79015e0bb9cc000a0801237000ca88008084470700008880280800d13012768805c080036d032c3080ae1ed0cc00580636cc00f8084fe4f0000dc80480803923004b2c80462f79a80122080675100158c80a608b8a63000018801a7526e4002e08000255638f8802a08008bdc9cbac81aa08029110036f084564432bc0002080115f00e60080300800c0701486080349383e8009008008f90023e880320803d9700d5f480a00547ec00301e0624000821acb4008e,
  0x800257010e28819201d1ec000a080061f85a670804e06776402f0a6514c00dc19bad40066080721100c750803c259698001a080015d00b89c8030024b14001e080202717b1f880420800053080018d02db0d009a08076c3001410813808003131b1d408018080135d005490800e085131700007480188f515c00301b49640028123b1c002c02962c0064209094006805492c01ea01f830006008ab2a100003082540895cdd00002881bc081870d00245080d0080f79d0014d08038080a11b000560806a0829f330001d480783e6ea4005002beac0040081518d00042c80a4081756d001634803a080015d0146408002035c84001e29c000002e080877701254c802c08001c900956c801608011d107902080240800251181c08803c0802485015ae08068c72d70013e08104cb0036f482e01e4a9400560801a6b2253c8806a0802c170005dc81c41c1c8c031c211ee4001a,
  0x982890001208011c30719948002035578000608798c001e1d3660007e085dc1100016480220eefe000420802ee7001944800e08250630001c0800c0557a800a0082035d000708820608013ff011bc4801620c01000aa030a34001c0800869023de48608080014b02a9dc801608007ed01c248803c68e5f00044080042700c7b8806c0808fef0010908004081997b0000a8800e600154004822c48c003a2252e800240eeaa0004408006c54018b8804208002bd085e5c802a080033b00c1c0804008005d1011640808a080775d0015e4800621fc600006062844001e08032b3012d0880380808cc5000d48812008ce06900005880780803c010003b880100802e25008808801a0802a1d04487c801e08b0e21000028805e080063d00a05c803004773c00320c89c8001c083d9090004b0803608041cb0283bc807e080f2db000618804e0800de702229c830c1ecf24003805a59c007e,
  0x800251021c3c803254bc3000ac08e15804680822d6b000258800e08774370001ac805408253790000bc805e080063d0fae18800608013eb00534c8032080096b013be880400800e1d01c2d8800c4efb40009008002a52476e081860a5a4400b435f7cc005a3fdc680048081bb6900025881040800053080016129da61009a08006a300680480140801069001ec4803608293630009b880240800827003fd0802408024f5096f28806652c88c003a0800335037c08801408000970f69a0801e130024008208002f5630f6080800803ae50153a08048080015d029b30801208341210001c4801e036310000a080041b019a1c808c080152923ad64806a080463d00a8f0809236f13c007c033d2c00c6455a48026408010390f2880818608003c72f112c8312080405d008bb080b4080004308000ef1b19f9004e01db2c00503f8ddc000608007b5106fa0803002dac000a8a5e6f00030861310000c0800101080045d037e390034,
  0x8007e1043b40802808009ef16a3108006085f3230001d48036168af8009c0801ab903fe40803808010a325d63081c0232950008a3ba4d4006e080002f08001334c3421002254ffb4001208018491dcc28802a08008f50117cc806c080b6ed0002048038026adc00180801613000c7c842c911dec00940800e3b02076c800c0802f0b0021fc80b408008adb603dc803c053c640084080bf7b004b84800c08036370018cc801a0955600004021be8004e08003719e71d4800608001e7accef08032171764002268407800080805bd5002cd88028306d0800325b930c00280819f390002948002080183b291bb08082081165d001e6c810a081d9ef00107880ae080050b22ef2c813e041000003c11aa5800460d7604000c0865099000054800c08000f1080020b0acf8d001a01d498000408133bd0003f0801e0be05c0044080006d0368b4800a080003d36e89880c60802507009e348102080442900c2b8802a,
  0x80006dabf5408050081f69d0000a080540807ced001118803cc8e18001da090a3c000c08000a31388b480f491868401da03df98020c08000c108003f1030e010016080061700e01c8026080e753001fe88010023928000c080024b080035f025351002a07e00c008c081aa3700164c8034080024148b3ac804403dce4012c080321702f8cc807608002090db510800c080025f18ecb8800c08002a108002f900eb81003c080043f01576880500802ea5008fc8802808000470364f880ae08011fb43d91c801e08012df000d80808c08021d70007188142085468500003c80500806791000a64813e55a15805340803455001720802208381770002c480620b45a8000aa890b40012080013722d760805c08015cd0031788058c3e628004a0809e8100772c80300803481000eb4805258ea20000808009770f3f10800a28f68c002a0800119020c5880800870a630000b8801e081c2890004fc804601b36000485550300006080028701c23c8002,
  0x1370e0000a4078ec0054085ca40006080006d08000c109b119008c0800223015f408030081603d000160804608001c10dfc74800608211f7000198802c08000df24c0b080660801e890101bc80b4080017500cae4830603e810019805d280005a0800d3f055594801611d06000060800241063eac800c342d7400561be5f0011a080417b00b0a4820a6fa8c8000a0804b1f00b4cc80a80df6ec003c08005f303645c80180800a9f01d43c801488ad94009a08285a70003608054080265901b01880b40808d23002a9080f605c8bc013208000ef080016701ca410056080e329000e748058080230b01b96c800e080017f01563880963bc80c0006032cf0006408033f100f97880ec146e7001140801e070725d8831e08000d3030cd4801e0946983000010803c037eb800520212640036080391d057ee8801e08066e30077ac80420800a1f1736588066080033500867c801e080042709a68080b652b22c006a,
  0x8005d500396c804a0801ea1022cc080402b17c000b610697c01b60c0d88002e080016f019d048006039300001208064c90015e4801a08002950c4c788064080031301d8e0806e08b4f7100001c800408123e9000ef4804808002934a676c803c0801241207a74807208048470052508006030264007a474dd00106080039700612c80185812bc0006080c88d000138810a081910b001bbc80a23943700282092a7400180c106c00ac37628400d40377140288613154000a080e2bb000e88805a080258d002ea4801e080120d001d88815c51baf0003808008f9004300813608007cf01b6b4800e08090850023a88046c07e24000c08007bb15b63480fc08000e502f34c80060801e8f0009f0817c09e0c1d0000088004747270002a0802077001974805a084b6bf000048804e04e6e40026080504502d4608106080df4b00018c80a8080110b0017ac8002024580002a080cc610053cc8006,
  0x4468b0000e0800d010035ec800648dcd8008408476a5000140801c080004f08000f103b56900240802be70a4dc080964eeebc00f80807f790005d480701994f4001a08140210004108018022b20005a080c109000164807c127cec007433a8a4007e08010b10da110800401b5e8013e08020b100318c801a0867dff0000e8809001e7b8020408395270000708142251cdc01f8137a8400501e967400e21ff8d8003edd1d04001608008ef014df080124ac22c00480a067400140e47ac007654d428000808c07f3000028810c0804969030780812c08119ed0000d881224048ac0034103c2c00320800d210acc888102080460100279481bc08bb8c1000034815c0800239421f9480941d277c0056080be09000a10801c08000f1019cc8803002a288000e16056400d0a4c8a4015c2e19f40062084bbab000340811a0802afb0084bc80dc,
  0x11ad94006a088278003608026cb0b651480a80800823017ebc800e180001d2460e0802e0808ee7006b94812e08004eb023498802e08003130529d4800608004cf04fc808042499d64000e0465e000be0801d9505c4e480680801fd3001d8480064160480024032140005808003f50212d0802405ce980554055c6000e2080013d05bf14801a0800ac1018a888064080b0ed001c20801e144bdc00440401240024080135d054b6c802e08204070001688002080047f06d73c80e446a4ec00be362e5000e4080052710e558802c080c575006050815c0ae6280082b72eec002a080028d021000802608ef94002a080078d00c3208046080004303b49c800c0800269bc4edc803c05601c0038081aa710009ec800c028304002e08004c18cd4e080540344880210081d0800441f0690043c08070c301d0e88078080823300ed78806e08002770285ac801c0800de70df50c8012,
  0x80060d27517880a408213000f0091850b000010803a0a82940260080119b0c4f54803c020d8c0036242de8004c5bb4e000360802d3b006bac806cb8c7f4001a0801e130b3bd8800696e9a4005e08012b90c85e080320802c6900126480280801ca5143ae4802a599778004830a03801ac0800107a121b0800408060bf0002e88026cca8ec001e08047cb00e8a080a20802b4f00fd1c8064080009da931c480f60c7b7800180842b80012022f44003010bd1400da14984000f4074c8800f2d3d47c04788d82bc0006091add30000188068080263b00b13880100c3408000818abb80016080004308006df060c6d005008025bd111964801e01ee50007c1d01d8007408000890662f080060b01bc005a0842ea100005080ae78fb740028080064112bacc80540800b2d001884806e0800d2b065020800442094800da08027ef006be4800c,
  0x167828001e0800d8505344c801e03b7b0001012927000028bb6f400a0080045d0339b4808a081618f0004c8801402d7f0002e01fdac00620805ad3000e5080167ec48c001408002bd01207c805e0d67a0002a080156b026304801e444990002a0800151075d5c801a0806f53000d7880cc080ad0037825864001180804e9b000c30809e13497400040447cc01220801733001468805808011c500115880080805e13000e9880220800a39161d6c807a0801b251bcfd080040800065080065b02a5890006084ce670001748038071674001c0800e350a6a6480720810c3d0010b0801e0801a8722050c800c080033d06300c802c080ef27001b7c803c08039ef0363c4818001da140204d127540084b8621c0250080522700588c807e109620001e0804a7d0102cc80480800509002f948012095430002a0802c35009984802a080110b002dd8802408001a500c840806602010c001e,
  0x80106912a20080540801f4b008028802408000c5018330801216c17c00b001ee3c0022080363b013848800c6ca4d0005003fbb0009a0811225000c84810e0801223005340801a080038f015fa480b421104c0046066828000808049730008c8800c0804aef021f70806c0823d9b000428800c080025f01f400803014a160001e080070925af5c806a081257d00015080ea0b51f403f80268dc00060751c00012080009508006530192d5002208058c1005f58804208008530218ac800c08229130001a480202a986c005208001cf0265388038090c90900002880c011b4c8000c14b7f0005808004c700a56080c81ee230008e0806b050020c4804a0340a0002201ee9400a82db2d4002a5490780020028568005408006fb002110800a2d453c005c09e87c005403fd4c03a60800cb500a110808408004a3a5fd9883ce0b31ec00b208d6480050,
  0x8000610d7e74808c08004e10091b4802aa81478001e1ef4fc00ca080013301e91880429a04ac001806711c00080811baf00432480120aa6e0002a0ba310b00000480160831ee5000120801408009551924a8805a08014e32494dc809408a122100009c802a0800e2100451880620364e4000a119bb000a208026c9019dc4803807c4fc001cac04ac00060939915000018804a2ff55401440802e9701c004810003858c02840803f3b0241fc8246080431f01500880d20804c55001c4c806a0800755015270800ca97238000c08171950017a0801a080094d00184c80160800493006f00800808000a70e8d50800408974e900010881320800eb707c70480020800043933080807008083ed00ace0806808171b900013080040833fbb0007388006080019100daf4805c03a69c00760643c8007a08014bd002e04811a2e4c9003be0818cc50024548050464f24007c0800295007f5c80627b8438010c,
  0x80035900bed4801a080058f133e10801608ee75100003c803c08014590100a4802c1c9b1c0030080107952b704801608000970423a8801404fe8000300cb42000123a145c00be08011a100348080180801025032bb0802c0801445001268800c08000591fee60800404c93800380800a8b013358805a08f2e610000148046080266f054c188014080010f0c490080b808051890009308092080a5c1000d8480f4c67b3c0284572f14051a043518002408000fb0800259011d0100300800167288ba0800e466cf40012080606b013ba08058023c10014406a7880008080031d1557e8c02a0804c7900166480069abe48000c02a760004ebd423400d2942160002a08001cd00968c803a1b7ab8003801de78004c080146f14ac308002034cb400100803d330022d4802401b78c00c608004070d9b18801e4f26b400800800e2f00e72c80822251c8002a043b3c06c0,
  0xbbafbc007206244000289841b0005408d9363000018801808000ad023b98803c0ac32000c605940c008408004ff24f6fc8198378b4c008002d7c4002a0800061080044f0298d90054080051721226080042725080006299dcc000e0800337130a5080a60822ae90007a480540892e9300009c802cb5919c02a405198401881c898c03420800407016018801e57f49c00223069d800480800ad919b6a880140801acf0025d080661435dc00a608004093178f88020080058116235880222ddc2c0054031eb4006608039dd004ec08018084aee1000030803270a50400280770f40086147410004607f98c0002195dc00040952bc00044080059f9ff418806a081443500018c80cc080b16500017486c0081ad190003fc80360801bf701a2e080260800e71006c748076023f28000e08122f90020d480060803463000c808040080009501ec00804e,
  0x371d94006a0802af109a470805c843ff800a0093ee800fc074760002c0801279007768804008c9d31000018803808198910025488018080003b157f78806c080038f005a50801c08c7cd9000018806608018d9000a1480080801127065df4819c08050e300128483f20803f0b0029e0822e080291100217c806003ca0c00ee0800851001c38801e94907400500800c3100203c80be0808ff90041d080129686c40014080044505c6d4800cc0e794004c176ab400de0846477000078803602444400545c496c003c080157d01a8bc80060800a8bc9b4c0800e08201ad0008b480062f9b1800601615e8002a089eac10000a481a401fb5c02c40801a2f0090c4803a08646150000c0800c08017950034088050080112d013b288046624fe4002001c41400760804d510098d080960803ff1007f4480f2081b34f00034080e41744b80036083398b0000ac81200800611022cb481d28890380002,
  0x80a9b100072881600804a03000a0880a408e416d000070807007ebd0005408016ed13ff68802c080aa3b00905080180b062000460c70a400e61cb1a8007609090c055805fa9c003e08010c9002f30808208010a503474c80260809941000860801e071ef4003409bdfc0012927eb8000202c18c000a0800a97003fc080143b3fa8001c01bae00084141d38003c08017410475e080500b39c00054080026b080039701850900061f5acc001808047bf01eee48006080279b01b2b0804e080022308486c808e058638024c080004908000d387d8010054384fd8001a959dac00840801a93014bcc80d20801d9f043e68801609b56c300000c800208000ad03620880d20803347000de480607f5c4c016c57c78c01d63274a0010208009fd001bec811e54e3a000320842f5f0001fc800401ad0c004e08469e500007880502e5f68009a08064f7024b4c8050,
  0x800955009f548042080028300d680807e10836c002a1b6030007e08013ff247914800c08034af0016448068080058f006584800a080a31f00055885b408001b7239230805e0c7f4400140809b1d00019c802e2e1af0000e33176c003608010bb017108801c08032ed00cb70801e08000bf22e0fc80ea08007f70033c0800e050194000402c724001e12d1a0004e095b8c008408005110106ec8030080017b1e5d0c80540804bf10013bc80a80db39c012ea934080024910dc0001619d2a400140800d81001e348016080046913b84080443a8c580016080654d0046d4806008007cf001eb48002080bdeb0009c880ee0362f400a80e5b9c0066314610003c93d5780008080325d01397880340daca0000899a5d0005a7a78840082d3978800140800161011b30c0ac08012cd1632a8804e0800c0b00179480720800f0725ef7880200803ea100b0a88030,
  0x8015373588e4800c982a94004408003f18b294c800a029fa0002a03210c00240804285032fdc800208049b50290c0800a080175d001b2480800806e81004eac801c08ec5c002c01dc6c000a080422900c2b88048080d9430002b880083c47a8003c03799000240800869016fe880540c1900001c080036d053598802a2169cc0008082cec7000064800a10000290800097106171008404d4d801201000137029a18802a0804ab100bd54801e080163309be98822e08036110025bc820c0820e1b0016c48324089acf70000a481da1b2518008406cb0000640920bef000018801e20de0400180803b030007d48024039eac0038099e86f00001480b8040dc40036080607300ce888054141d500002342e8c0010076a340036038a0000080943167000010805a0336ec008208002e70064f8802608002870097f48084073e2c004e080035b004678801c0800de707b9908186,
  0x8002ef4e1614806e0805f7b0004608022966abc01800800cf703beec81ec02c664001e08002c500eda880a431528000d0860ee0003203dabc00300800175290edc805808001c908003e50251950278080098936313480d2559cb8007208019cf0d826c80940804679003fcc8012080082702e6f8800c080003514595080c04302300068081802b0022c08018080051112e590803008024fb02afd0801677319c004eb366b8016a08005b300419c8106081908b0000a880680dc1f800a0c1f06801d00800515079cd880fa080317305c8a48044085c5370001f4801608068bd002010800c65f2f8006e04a5ac0154063c6c0038080a0f100de1c801608004fd092208803c0cb4000024d853e800140800cc70125b0805e6f342c002a080782b0004808044071b7801020800713002684803a08000530d6c8080fe05cb4c00300802717001964827609773e900002883a20827e59000b2c8070,
  0x77b40c001009a928700000c800e0819e67000ec8801608005290fd764801e08006473d99b0802008003d18d8210802836fae001e808044bf000af08072529afc05dc15dc34004208004456751108046080001f080004325e84d001e076908004a0806085001e44801c080d603000204802a080095f008478809602865c00420800065093648801450e010000a25f56c00120a07b8001401fb5000400a5ed00056080332b00136c8282080004f08000591bd1e1007c2fa888004a47fc3c007c07b72c002a0ebd880030080a9df005c2880086239780028c3340801e008007275c7d08807a0805f470004f481c801b17c009009535400880a6618f00000c8072080037711ea10801a08e272900005c802a080285103aa98803a0f19ec00660801073001ba8804e08010e700330c80920800355146c08801e2de5e400604fac5400780800dbd001cac80760800a13016b30802a,
  0x84acc90002108008747ac0001808016b5001ab0804c0218b800080804c0d001df8800c080051500aff080c6080144d0eb84c8048080005908001a5032565009604df080012090b0c0088359de4001e080109d000f1881261ed8fc000e08098dd0106f0808e09ea3c004e08181a90001c8800803a6d8001e08000a30509ec80160800053b8140080260b840c006605ba48007e08009d9153f1c8010a75d4c006202fc980118276cd800c60800059163f1480860801a7d010fc08060080001d08000e90e1c81003c08009050049488004080003d0800133059701000e08512bd00002c80c0082ab400340801ef7003cfc8006556f5000560814281000d1c80c6080026b1dc7f8844214dd140050088e56b00001c804208128110008308034080010d2231e880304b6a08001e080240b03a974803cb34aec00020d6d30000410000132135e880f00802beb00f6d8800e0233a4002a0800c9108a6388012,
  0xd8bdac00340d956c004a082bb91000128803a0800a6140f5cc8006080197900b8c8809c120540003c0800e9b005bf88026080c88d00019c80062ca0d0008e0801c0900cd14806208002ef02d1708018080191b000a60806408021dd0164888056d7253403221f8678001408000356a9000801880db90002208239d7000504801e08000bf08005650185d100740801f0d0064a8807c08c0d0001e0875f8900006c805608199450000b8801c02295000240800d553f9a388048041898014a58794c0192080164f135cc0815004fc200020080139d3e3320805a47acd4001c0984e4001a22bf40003c3703d80022cc56c4002015e3d4009a08006c50091b0810810a280001a080b795005a7c80823f8688002c0802527000650800c06eac8001eab2e6c00d6100003b7dae70804a4fdefc00f608002830858d080060801c5500114480640803c530005648426,
  0x148f2c00cc080026b28511480024d7a10000a1b687c001e083646d0001e0803c080ae05000ca8800e087a04b00002c806c1ce1b40010bfbe8400ba080044f7178a080380802e97019190800c11f0c800ac08036ad0249c0800e08000ef197a8c8016080dab30065b88002080132715a7ec800c08cdab100001c807608000df017fd080422ea484009c07a70c024008059890220ec809e080e7cd002f38838e3a7a6c00900800a8100a9a4829c0485e40016080024b020cb8803e0417f40040166c44005608031730238908012080121f1b035c8076080001d2932e0800210000bf1f2824802408052270003048046080151f002b08801aa90b040012080017f014f90801c080038b0044e88084080023305f6d0812008016130020d0806e0900ec012408001a308001e702efd5009e080001f080025f0c247101480800397004f8080140802af1002188805208001370a72ec803004230c016a080024b01b58082d40822a2f00010881b2,
  0xb940b0003a0863be90000fc800e080014b080019914b4c1000c08018df003938802e080183700bd2480547d91cc00120800301058b00809e75e02c001208001190707e0822208024df000de481f805d9ac0034080306707b624804e070de8016a080038b03113c838408005f31596a4800408000977b114c804e049f68000c091a9b50000308018123c60002008002512207e080126786040034080004304c3748012506d90000c080013708002a5052e19005409d590015c45be0800500a8984d000008800c080022d00c880821c08065a5001d6880060807ba10018ec800a0801615001248800c297bd00032080819b000d7c82280801fd30019c4828e081b0770001c082d0080293f00efe0800a01a76c001811f93400840557ac0018080017b7381a480660825bdd0007f8801e080a0df0021fc800c080312d00393c801e0802231021ee8803c5fd450002412d7b800060892023000084805a0808ddf0134b8801e,
  0x801bc51136cc803c08000f137873c804608001b100f9d88126251d3c0008be498c007008002650269dc823a12df9800e4080052709ae00803e080862f00023c809403dca401c4080f60b00253484180351b400080208b4003a0ebce000200801d870eb820801e08000b3048ea4800c1dac6400160807dbd0057608014080060d17159880420800bcf02074c8040080115f00b7cc80140802e1f0af634801008001bb08009a30084e5000c0800af16a8f3c809e0800e8f010d38800cafce800028c7221000660214d4004a9affd0013c08091c1001458820435499000204b0bb00034080036d02b938808c080caed0042d0804c05c5f800260811bd5003154800a3565c8019210908c014c08029ab0085cc82740e874c000c01d34c003e082ae0009c08054d1027538805e1b9204001ebc2d10001e0816cf3000324800e080085d875c9880662a8294001e,
  0xf94d402e408002773c5e2482d4080317f06b0c480bc0820f270002fc800a080316d0019688048080aceb000c78809601b7d400e00800d016e327c808208004490588d8801e08002dd00609c8072080051b06b20880240800407006e70801e32682c00181ed89c005c0c835c90000048054080077933de14800c080048b09a574800c02809c000621cd580016053fac00540902bef00005480620282b00210082481b0009b0805802d9c001da36c834015608008ad001aa08350080023b3f5e408150080832d0060a0802408000ad080011b6b9c39005e1c0cd400420810f51001218809023f3b800204bb60800040800445006ab08008080a6f10002e08010080079d84d8008020080082700ab40801e01d18c002208182a50006c0806c042138001ad3468400a002f91c003802ad4c001c08006ad4fc764807e08005110a2e1080321e39a4011a10119800040800c070e8ef0801a,
  0x5e8b140010080032900dcd4802c0802bfd07f5348106080017f1edc6880560800191009434802a0802ce10051288046080003b08de4c8002409e2800043d1ac0008c0803bff006b78802e03a74c008c3a513400f6080103f136f28800acc50c4005a08002bd0f078080500510e0003a13cb54002c080263f010f6c8046080010705a0d8803c0800287006d508008080571f000500809408024bb023fb880925c72ec009401c1f405d208002590f4dc8801c05ea10006c0800e7d126dc8802008003f5214e68800c08007c3d66180800a51159c0002334538004c080116f00cd50806c0804bf7000b8880720334bc003008013490231cc803c080094d0387fc80022e3a6800340801c81003990806e3843dc00180818d09000854800a08008bf6bcd908078080202d1473c0801e08040bd00171c800605893800140804ee900ec30806c34ee68002408000ef08beb0805a0800f170593148034,
  0xb804dc023608149a5000bc080120fe50400240800377015c44801604b7f800260849a590001dc801808013f31858648006d39a2000720bd9667000004800c08021d70c3a4c801c314454008a080009508002f904099901ee0800503002df4813e0808819000e00845402e158006e77d1ac0004080cfa9000e7c804e08044510286388048080074f0c7de880302c3b6800a8060888001808010bb01396880360803ae103acbc80a4158744002a0838d2500076080f4074f88000208008511aedfc800c08016070011cc8048772d4400060800b93949e4080160800d815a06e480440dad7c001620c9a0001408002691305e8800a08006a100294c802002dfec006c7ab274012a08005b3029bf8819a0802ac5017264804002799c003808000890800209084db50022084e28d00021080125f81f4037a0803865008d2881200211d80142116784003c26fbbc001e0801c8b0ed5408032,
  0x10000890578c8813e080018d01b4848082080269b00cb888060040578003c0804be300075082600805363008dd083160f977400440804bf10004248040080a4b9001104801e756180003c0c80e8002609e66c0058080472f009024804a08006494d48c880361464bc0034080376100a26c801e080cde7005d488044080043f0e4a60808e4a78c4002a08002ab722a30806208041770039bc80708a140400020804e8b00aa98801c11c850005a028e0c005c08009254551ec81ea0800b6f2a663080fe0801421049f64806a08001510f3780801a080063d33b7c4815c081692d0001fc80a2080025703ef3080540800a3d0051888036190844008803201c028a0bec28009673c45c0004080d6a500018c8060ad6964004e08016a9001e48805c08011c3005b30810cdc135800d8081a0230004688162a9d28c00620814e49000c8080187a4d900064b8aa480060080022d4d45b8804e,
  0x9b187401380804f2500437c80ba0800565012da0812c162278008e08000fb080036d03a49500302e400400d4085a0950000dc80527d5a4000441111d80016049884002a0840d4b0000d88014080751f0003d0800a08001cf00cd5c804e0e39a001acc306680418bce818000605f19c0006100002b2ed4c0808408008417e75d880380813a6b0000f880460788f4001a05d5d8009caaa9b0002a12443c012408002cf00b76c8006080006108002330ddbf900840800d030013e0807871793002a0080080f007a7080080b6d200006082308f0000f4802203c03000080800035080004909088100a80980b0000c083402500048883600e7118001c08004450922e0807e02730c0056080cd6300041881080801e95000ce8804608f004000c080adc3001464802c08022e100835c801008000ef080041b04059d00de080184d019ad0801a080007108001d30b65f500ae1573000076232ecc01d6,
  0x1b9e60004809115a1000010806007de100048a52200004e08002f506188c804008018431933bc812c080dc51005cc4809008570ef000084800e0f50b0004602424c001272dda0000e027b840076080061110c2d8803c1009200134cdf70800be08001c1057d1483f608004091a54708170104d100006083bbd30000a480226229e0007e0800751052a34800e0800511a61e5880420800a3d0057d480100801723003aec80ba0865b001e808029230006a080b80801acf002790807a08024cd0131d480be080014b079ec080544490280032714f2c0070080022d06a5cc803e125678001c0800d81038d60802008209a70000e0803c1587e8001c08000c70530708008081c17100016080041055e8006e08003fb0fae6483f412f60c00cc18adac00b4080380b001704c0500beaf1f00000480160800287cb6cb8802ca8adf0007808043af004640801c08000ad060df88062,
  0x80035501f554806e080150b08bba080b408618a700020880040ecdf0001a01f00400960839dd30000508018080756b0075a080180800de5026ff080160800259162f24802609c79ff000008801808000c72986588012737224008a0800d557e01108016080def50016448002080017bb69e60807e08b00e900001c828230836001080a597000e42641a8004cbba25000b60800407a580848076080045d0957d8804808004b1003e58804806be38007e0220bc0002081be990013d88064120cf0003c0871087000078802c0580a0003620c65c002a0b2ca00066080071300b1148088080a26b001a34839236a8200052190e3c008a08004070048788024046fe00054080329f0079c8805c041080002208000670328bc82de080c367002180804808036f70072d08004080019900d218803605cd6c007e0ea480009203319c00ee082ef33000180802008089390007c08030,
  0x41dc000180bc01000800800827004750800604860400fa08002e3176850804252f53c001a08026dd0802788016080a7b10006b480960675000288afb2700050bf83d000182be32000062bea94005a53d4a0000a0dc3d4000e080dcb5002bd08030080275f01b7d080102ee0300002aeee94003a08016130964f8802c025720007e0806ff500e29480286f548400360919ff50000188038081c03d001b9883f40c7dd0019e05c3940012080079d01dd90802626bfc40018082a1090000a480100c83ac0002055ab000102703f000b001d990001808039bb00106080240807d53002258800a9da6f40038080092f007274804e0ee9b800180800cf110d0c8803c39fc70004c08001bb02b7b880020823e55000f148012116a50003c09f5acd000008805a080033b0061648154085980100009c81e051731400c0,
  0x1add400b40803daf0004cc821a1863c0005c080c047004bf8800a90341400060801625003d98802a08612e500012c8054080023b04b354800898ede40030326e64012c0308540034080110524e5bc802a08000a70800137514f990218080b5a3008098801808008693cafd8800a08002bd08003a901431d00081a5c6c003a0800f7f025ad08084419fb800320802a89004364812a080169f000e10828808004a93ab96083860bc5ac0004723714008008114b900066480060802773002c8080100670e0000e08001d301f304802208001e709f90080300800067080013d110761000808022e5010250807c6c7e18003c08014e30c1c208080080025f080061f009e2100c6086813d00002c812cd24f34001608004450b3f108044099c98000408001150800337014b8100081f8a1000660801d63003c5c8118080025103e934801e3516d8004211a45c0056291d88001c30e310001a1fec3400be1e67e00570,
  0x571b60006801d410009a0800fd94d7534803239ec6800d619515c008008088cf00346c80120709e800060800acf051ebc801001bef4001e080dc3f00078080a808153430005d08014023ae80004840c00002a04b5c40044784bf400480802a65032d74808aac6a800010081660002008045f5009a6081d4080059f64622881ea081304b0003548426034698009e0802ea300055c800a08000e3080015b17f5c9002a0800b7b8df2ac80300480240038083b0db0003ec80822f4060000841aa10002808008bf03b58080200800c0b475e40809a082a8750000e4800e0cc5500064080b8bd0001c880801ae4d8003419ca40008c08002a5377ab88042080c8cf0083d4807808011150f074c80160811be10009d8800e076d0c003a10825800c01c3ae800b008016d900138882562f3304002c08606d7000094813e0804e7900a5288004080050b01557080da,
  0x801ec700161480120800011080045d10f519003608e149d00006c800612cff000540811129001098808a3caa04001ebe6758004e175fd40020081c055001214803408862c00f00801c9904560c80260a6757700000880480b40e8001e07bea4001e080094d0030e0801012f0c0006e050e4c003c0800c5b02353c806c3c2fcc04f80bdbb4000408002ab028d9480080800a31008edc8016080119b004020805ad47954005a0375a80038b67628010cb71f50001808010af0b06408024080ce8f000138802a08002c5008afc80020800b7b12fda080480802c930288d080460825e5300024c803c080025915bc1c801807baec001a091798007c080037300d5908002083dc4002a080524300036880160800ae50045cc8006080156b0045608014088b21f000028802808008e9010c9880260803a6300c55c82c808364e50002948054505a04035c0850cf500007c807813bf2c002e,
  0x8051cb000de0801202688c001e080ec29002100808008003a9017c00808a01fce400e8087422b0000b480e4080078d01413c800e3ec91806040803f3b0003f08002083dc0900019c801e2e3fd00022067e840020be5a640070089dceb00005480200801cf9000cc4800a0800959d96698810808003b3427308805c080007108000a30340d10148d63aa0001a08048cd000dc4803a5af498003055d598002640501c00d26e2438000c0830ff10003708072080e3ff0066ec8018089b2af000034808208003a9033b88802a08006fb0d7a3c800c3408cc0030030ad401040e35e40036081afe300054880f0083269900005880e40804a410031908010080158f00207080060812d2d0004148018093b46900000c84e2080013308006d30141d1020a10000291688fc8058080206300bd3c802c0801159003364800a3f6480002a0802f7d001f1480600800b110060cc808aa98408001a080417b007dbc800a08013df214dd08012,
  0x800ceb004308801805c92800f81bdf48006410f4d000da0868c1b00017c80d009d57c900000c84da5f5fc8009013eee800440800d690040008034b6539800aa21ba64002806d22400141597dc0006080006b08000ef80d041001e08143cb0001f4800408000c708000e503be8d002c28f3dc005e01da78007a03d754004c080c839001a04803c02f88c00140f0c44000402511c009e0801e13002458805a591acc000611ba180096081eaf30005248172080076d060c78800c0808d71001d10805c080025900d83880e4d3a7700028080009708001150f474106d40802d8000608012b902f90c80066beb80001c080051100b59880060802a2f012ec4808c40724c001c0fe09400084508e4001c0a109400b088cd14001082f9ec0032080b9a10060408046080006508000df51831d008a080017566dc20800c080021d0aefd88008081d873000278804c,
  0x8000ad0e12d08014024158003c0fc670003005acb000a2083a247000104800a399108004a082b2a70000748004080854b0090b4802a0800443042a68805a08000c7143c64810206ca50001410a8e8004208044d7004964804c1a1ef400200816513000db4811a080017511b088822e585fa400760800a7531e570851e02b73c0054097bc4002260379800240507000050035420001c2ba808000608006d945cc54800e02ce00007046d460001408009ad44c198803a0800aed02d2c48102020580003208001a308001bb04aead003c080122300319c800a7d2170001208000d35622e480786f7cec003636297000660800985006abc80083b9f9c000601fca800be08089cf0029ac80d2080001f101898802a05607c00440801cb5094504804808001cd01ce1c803a0b20080020024748000c3bd910001608004c10049448006,
  0xcc1fd00168080058f004dc080640632e8000608083d5012d74801e085f76d000030802c08032170006c880180817627000638801608059bd002a3c80243f55d4008a08007510ad9a0802008002570aa5a08004081066d0003a8800808018550b25c880120204f4001848427400041adabc00420800a6f008c88803c08007c9093c30801208000c102b2e480087d9efc00540802c2f0023fc8004080293f00225c802402c94c004e08019db00760880423b6d5400540800bcb10ca7c800c48228c003805ae24007c167ae4001e01ddc0001e08001f303d1c48042028500000e35ae0c0010080235100083480d408121430003dc80340800161080017f02e0bd0140080042d0042ac81bc080800b00284c82f808024790b57f480d80801e8916dd9c8024080618b0029f4805a0974a00054027d6801080829ba90001f8801408989d500004080186053900088468600003e07619c000a,
  0x308098002e088ca2900003c805c08009ad03010c801016c104002c080068300e834804c080047f1a05bc80060802b130132a88044080134516dcf0801e281e540024080136d00162480360801003015e80800a080074500b4cc80200809185002924804e0925a5b000010806008002dd0237108016080033b008a0c83560821019000908826a07ec4c001608041f9000738806c07bea000b002bcc000400810c00242080017b02e9b480400800dab01b9e4807e080b1e50003c0808c0800fb55a20f8801604da3c0024080d9eb0004bc801a166a8000120800be10cdc4c801c0800017080011b151405000202c4e000122a6aac00400474e4004208002330443b880089dc61800cc080016102f9f08094081f60900007880120801a4d0cc69c807208b6e000782b3170007e15936c0036672fa8001a080931f0007648052b022f0000e08501c009a04d460004a38d55c07fe,
  0x804613010290802c080035f0995d8802a0877b7f000064805e0804c55006ac8820c0806f1700025082320a1c34000e080b76d0003b0804e08087c500055c802e080033502e1e881f40810d63000d9082a40800223099f78805a084039f00006c806205551000340816781000be8804a0801cb7008c7480161b3bb8004e0801e950136ec80240803e65005124808a0800623074d90803204a564001608000470c46e0801a0805d3100080c80d205e9e80076942bac002a0801f0d001e7880bc137210008895ce8000740802e3303f638801606a10400320800ed1672ce880840800b2d010700804c5dfc78004e087cfa5000024801e08010211dcbb081e231162c0036381320002e808c5c00200818f9d000a54804c4ab2540036106d4000200801951000980831c0800ce3088ab8826c0800bc3006d1082200802ea5003030803208004a90048ec806a5ab47800301329d8000e0803d3f0062e4802a,
  0x80cce5005684807609f7500030080004969d4d0803011e2f0004803dfe0003008043f90282c080560800de7004cac80222678d00066025e5400122f1360005a08004452c04548018080026b10c83c8056080e0270001308040080684b0004508024080011b053c88802408057770039c080aa0813d2d0000ec8046649c2000ba08001250176c480180686940126088147b000030801a080582b0022e4802e08008e1262e6080140805aa30160588004030f9000680369a0006a08000b508000c1084805052e05c2b0004a2413f4001e080015dc0f320804e2f44c4003a8a79b001b808009052de060804e97fb5c00ae08007cf0b2198802a080085d005624800a0800013080011b70f50100720800a6f00348c80480811e4b00030c80960802dc703f2a080200803c89002f208016170cf400060800281006f1880300801a3f00091880480800bfb00a39880da0807eeb0004348024273d1c000486e17c0042,
  0x88c50c02960800359127510803c03d1380442bf208c008012208c00040815c7d000b3480324f55a80018080335f0038388022080055d62466c800c05b83c01be08086a7004420800ad2e664000e4d1af0001008000590c20108054081c5c70001f8800e081306d0001dc80360800577009d60806008842000d604869c001e04a148008a41fa3c0116080a3c7000298834008355e7000168803208001150a26ac803a09d0200042080097700cfcc82a8084d6c003605bc6000100800abd003b4080ea0800287005ae4800c08089db00065480fe2e28a8002212e2d4003e084d8d30002a8802a080b9ef008f44803c080179f037f6c800c027d54005e08015490056588020080043f029c48805e0a0b0c000e1fe62000060810f73000694800a0c56400008080999b0068f082100c23300120a42bb0002e0800cfb77f97c806802257c0024,
  0x92c5650000248012080038f0bdbd0800608000fb34a0c4801408005570172cc800c324344007608000b301e558801a080018d1582b481300800949d14dec80fe02bf78001e681e5c000c0b86b01000004802e080033b0aa3e880480c4b7800260800e592d94ac802a2896d8005208014b708e05c802408bb2d70000b482b4080056535f0a480600805a010060d48022030990006008000491668f0802a0cd97400e00801e6d02884484ce43d980007e0801a3f00c97c801e0f13d800d6081fe130000cc800e08002330800257013181001807ed900058917ee0002612f9ac004c13aebc000808002a5a4bb64800a08005ab155e98807e16323c00546eb5e4001eac9848000208040210007c48028c0ca8c001e33d9f80006080246b0610bc800c0806e7b00093c801e083f9eb00004880240800277005e80805408006c5008e6880480895651000108807808001d308003df02419900e40802063003330808a,
  0x8006493729c080060804955002fac80240802ba502cfdc80542da944000e072758000a080d0690010bc801a653f2000400f966000e417284803de07e75c013801b5340002120b78004e27e9cc005204a8c80008133b2800240800e8f01715080d627d0d402b8080bd17001854801a0801d7d01948080180801ce1002290800c10eed8000408e3b0007208170350005c4807a08031b1000578800caf8ec0004e080ff8500312480460803c65010e7880502a311804a40801bc5004bb0804c23e45800182111b8000e0a3cac002a284528000a0e6f94002408003770ac1ac8014040de4001e29d08800280803be104daa880681226d8001c5229600006b13bac004a01a24000340806bbd0059b88218466c48005e08023b1051024807406d574014408005d120977c828808007d3005c7480ac,
  0x8021950012888024080af6d0007308048050e00006601b6bc00e4369e0c00ee080001d13f0b0824202e72c002e02cdf0001810000170ba7808048033810004408013ed20295881121caacc025a08004bd07a83080a0671f7000bc0800905019198808802f2f80092082e7b700034c80a6080038f004c68801e0802ccf00099c803e080035502a5e0804c08003d1080044900be6900b0092c78004002fda80018080008308002950e137900380801349003758801008038e3037cc8801a1d707c00360825a83000098801008016b501a7488140022358003c0808cab0014f0814a082d9eb00024480660800c0b02b030864604adcc00c001bd1400140994f870000148012d60fa8001e6488740016379fb000304e9bd0007208307c700045c802608068ed02170080040800c2f0b8ed880240800b93852c30802a623934006e0833b59000080804e13775c002a24f0500028,
  0x119ed4002a1a0aa8002608012af046e8c80700800fbb00101480120819649000648800227d844020e0800b03001d888320867658000a0c059400fea725e8003a2a8de4037a387a30002408002dd04596880700552a800548ca660005a08006177119e4805a01a8c80012ca050c006c081c6690008ac804408055f3010664800c080143300512c8004080e2fd0007a48018020784001a0216d0005e080085d005d9c807453f384007231b6c8000605267c005404a944000c081ca4008e0cab0002106f3420033207857401c808012234a42cc80e236373800e4080018d009ea0806e080319f036cac80840800283022a9c8016080d7d1001a10801403ce78000608589af000044800a08020510093d8803cdbf09000c20da35c000a6117a8009c08013450018c080480861f0000e64e2d4001e,
  0x88563f000038800a08032cf00e7e4801e4567380060080118316ae6880120801f4904e12c80380819229000fa4809a08001fd08002a1049fe101b8080023b0dcbb0818c099c3802b215b73400600827f5f0001cc800471f1b40044080763d007984802e83a6d8003e0fa85c00180235fc007c0800199d9647c80540485ac0014045cdc007003822c001407a7f4002e08338cf0000f080b408013f306e2f8801eab8e5c002a082060b000eb880bc080003d0c9e00805208010870039fc81ac0801c45019fb480ca1b741001b801e100004608043bd00c78c8042080021d04053085ae0802b970005ec801608005ad1637e8804e5741dc000236fe18001c080004f08000ad174ab10030b87a9000360805107000a74800e080028700a0a8801e1ca80c000611906000060450c400a00800827993144806802c42c004e08001d32d4078801c0800071080008b020df1005a0800407003d2c8048,
  0x35928016e2c754c002c0805e0d019e7c8012080164f003980801c080063d4ecc488014457ee00040080024b00a62080080832a8900041080180800bcb010760801808005db002ef0805a38f6fc001e11534000180803aa9006350804608003b900d254821008001a501055480481c69a401c20802d1d0016508062088306f00008c800a08016cf074838809edcb544018a08000c7080094f0138d9000c08009430e51d08056080067f016c2480963b4688002a084de9900023c8024450d9c00180829e850000a4804808051f700325c806a03aea8020698a49c0010691a94000e0811a3b002140800c98f968000c08028ed0148d080fc0804e37016e3880bab1432400fc08009c71adeb480820801f85068a488096c6e76c008a0804997044d188242080078d030004812472abb4002a08329a50000a8801a0810e53000194804811e4140064080269f017a8480aa203cf8000c0800dd3005ad0800c,
  0x208d50001007407000d4100000bafb248800a9992c4003e080032b0048b880a60809e3b00270c80ea0b4cd800661000029c5885480600800c73012174804e10000c59e7750806e01d71c005a08133cd002020804602cff4000208012b9001a90802a08002cf00c2848030080ce2100260c80f005657c006c080f9a90022fc80ac0808a77001dc4800c09e17b300000c8032082abff0001708412081563d00089480360800047080008306204100383047500028331b00002608025cf001d84806c0806c6500026c802a080029505c7e88024268fc000ba08000e901e3dc8042080082301cc7880220d4304001a0812c77002d5080402b4130001410e218004e0800a391fcf7c800c080036d005f9c80120550300178089b30500006083840842580018034278001e0815faf00024c80020846c3d00024880b27cc65c003e08032f3001ef880a008001df04723880aa172d54013c09b2bc0192,
  0x30e81401ce0800199015d50805a2edff4047680a6d0026208026d50774cc80244d3d0c003e08003590265a8804c080006d031d10803e022d6c000c30b4dc003a0841f11000078808023cfd800180802a0102bb5880520801c27002de4801e98f86800420800071080010d0d7b2d00080800aab01fafc80100811fff00411c805008007f7040a54803c6226b400300d68dc0012a8ddd8004e08057e50002fc80420800d3d004ce8802825ad1801081466b801b0313b48041c0de37001c004dfd000080800ae742aa20802a080294700dd2c803c0803c4f03c884809a0801525001ce0803008000e303960080c80809887002650802a05a99400c40800ae514ef748008080dd6f0070f48024080163d0021148046080606501cad0802436b2f80012051834001e0913080002080119b007364802a0ac750002808007c300642084745fb9f8000608011a107ff8c800e,
  0x1109c4004a08013671117c0805e408d5c001e0800a1303e6b8806e080283f0303dc80060800517014560800c07df780052ce5aac0024081c7ef00017481740800e572bcadc815c01dbec001a0800305028588804c0800fb500c5d08030081e1ab0017108002a509ec00de29345000a8080321d00c800807028f8600002080276d00158c8042be8ef80018073d1800060807b55000244801c08023bf0bf9c4800c08044a1000ce48012080d5c100130880a4080022d01d8a08238080e8af0004b080f808000d308001eb0edac1032e095b39500000c80620b072000180816699000f10802e08001eb42992480c80802ccb0b656c804e08000492f3008808e54db0c006e080fc01001c7080180801433060ac0800a08be78d00002480260891e130000208024082cccf0003c880343c1b30000c05f1a800380a6e58000608391f10005e480dc3d0ecc008a048510003eba9eb4009060f68c0034,
  0x80085d01285c804608005c90058b080ae086c90500006c80b60812aaf000998805408089db00c34080280449700048203be000262d989c006641304801d8080036d00d2a8802a080002f08001150548dd009208004490181a0803c080019908003d700c509023223007c012e0805e730098688088035a480018080817f01465880fe0981a8300001c807e08002393ece9080100800b470e2b3080480800f31004200805c0800557726548806a0800e8f1381d48008052144002e069d380056080b3110097f4805e1e11a0045c082a2270000788008081bec9000088805e0d2cb40062169a680016020cf400da0808341000ed8802208024df04c04480260a3e43f000008801c080394d0004b0829c52c7c8001096df68005008049b5001df8803c0892c710000408018085ad99000070802849fa400002080022d00a7e480ae08212950002e080247606d800180802fc30083a8802e1fded4002c0806367005b948370,
  0x9e22c003c0802b3100333c80420845ef50000a8800c080038f75e22080b40803463019c08801208006d9002664805a081048d00012080e662af7c02340818c5b00064c801c1db53c00320801139050ff08016080163d008ab480240254c400060835833000510800604f86c00140800be93c26d480586af23c00240409ec001a05b8100028080031d011ee0808c22ad08010c0207900020080102b089e90803c08042b5005758804617073c0018cd8ce400380803dab0003ac805408aa540058d38edc000807b49400520806a4b0123008084074f28004208018431406f480260802b1305d8c881d808003a101015880bc08002dd00740081963c129c0080080018508001c101586d006602b808038208027c10007a4804e0209b8000e4b62740036080b7550027a0803c50e11800100804c070027a8804408011ef2536c0800c0807d8f0004288022081d4a30007148014,
  0x8060f501fca4803e0800ce50be8e880220800a9300cda48042030de0006c0800515032f5880364a7474003001dcf4005065c9e40168368f6c041a044408000c8d29000034080017f07084880240d26900012080127100153c8018080364d00bd54800c08dc03900006c8056103498003401d430000627ff0c000e024b180010080074f0028f8801ea22874000623dcc000124410e40060080009d05bbb480d2080337f000738817c0299c00060bd1c000006080202900538483cc0808c27000304809c606f5c03060dc2280016083e8310002dc80240fe6dc00840800a7f003e64801a0a8140b000008800a0809a7f0045cc80060801bd917f9b8801e8ecd6400545357ac00020708a000040ced18006e0801093000f94804c08005cf2548ec80120800295108cc080020800305024c5c8004080134f000b9480060a10b8011a,
  0x801d35000c6c82d2082c603000058808801da7800200b1c38001608003a901392c803e0deeb000367dce64002e03d4b80014a0d680001c6a41d800ba080023908008150077ad007a0800b03004e2080820800d55040074800e080539900a4c080040805047001908808c0805c4d007e2080407777e00026096ace900001480a0080582b007fbc81ca08008272b450080be0639540218080bdcd000a2480be0802eeb045dc880600804903000f78808c15040000c0c09e8000be09543c02ae0808ab30003288006080043f047fec80040801bc50009e4804a08001850179008016c9279c005608010c900a8e8803c52eb30001661b7440002044380008a98dafc003a2d79680048081516d000d0880b01de538001001c2d800380467a8011a279ca40048080baaf0015d4830c0aa23c00040800cb53ec97c8024686cc4001408009071a113c8040,
  0x80008908000b509594d0078080062b00804c801a08012d100483880820d761c00b6080016702c588825802d2f80028080049d01ace88012080775d002ff4801808506cb0000cc80020812037000850806408025f900ba7880240800649135ba080cc08007371393f880420800251082bcc8018228f0c004e0248e800800804b6d008e5880ea9460b400fa7afaf00198484440014c054c2800360cfd04009adbfe88003c0800fa7014430801a091259b000034801e080157d00d12080cac6cb7c000e080014b03df10800a0800185080061f00c44500ce080002f08001af62b24103726371fc00ca53df78008608000e506bedc80042476a4000204037000b20893c3100005480423a87c8005c080f043004f10800a08004a912ab24806809bbc400040802b4f02f4248032080a2830025c080f408003590311b8802008035090875d88010080003508000fb073399000c080026b006120801208044230189fc807a080011906b488859e,
  0xe4db0044c54d49803b80231d8004e08004270b838c804422388c0036056f98000a08058270021e480901066ec002008016cf00977c80a8030724001e08070cf002e48800c080001f080014b2e7c01000a0800761002ae4800e080109100df108010080015b012b108078d050c0008a0a38e4002a0803a8700679880080878fa7000058802a05e54c014e080df4b0060a880e006648801380800bb70321b881fe0801b83193a5c800408989cf000024812208029a7000f2081e608016ed00565481380800bfb08f92480f6075518001e080049d04c00c802e2b3e600006d4ea040078080014b0140dc8050080043f004fc4805208000611879e0801e0800821007eb4801e0801c4f00fd38801e628ac4001408003c7009034807008001f3019674801a0958d000340804d650003a8808408003cb8d708080120813991001b84807819b20400120b092800361b2a540054a8f21c00cc,
  0x804859002d48803c08bf3a500003080ec1317080120080023300b9d8800a02804400180800a1f0025a4801a0800061039dc0802a08001e7008084802832517c005a080866300052880140da5c0001808609f70000b080400800b1501c23080062da164005404ba2c005a6be368003e0818293000dfc800a082b1d700034880801e2248001808c4e807780805585000b888006080374f058c1480080800065055e8c800408003fd024d5c8066080040f003fa8809e14318c012415632400428f3b80003c080863f00025880da081a20d001fdc801008091f900054c80141cb19c003602d860001e04318c002a0801dc5016670802a1cb274004c08021c10021b48020080049303aafc800c1b028c00121428c80054080061124010080040800fbb0096a8806008001b70ce62880540800bfb0a7370805c0801e490c4388801e080025703684480346637d40020087097300016c81a2,
  0x80690b01052080840b68f1d000008802e210e1c009808005d5003374808e0800e2f0166b080f6081c40f0004ec837e08009f500c34880aa08008210025f4800a02f22000260ed17c0028080248500177c801eccb9280032d05e140060029e540046db451804020800dc70520ec802c109084004c6f3234003203dc400030080017b0108e0801e52dfd4001608007cd01f278801a08002a5141c34803030bb94001e01d398001edc2244002e080021d02b9b0801e6304bc005011cfd4003c080050b03337c800604f510000c1d74a800f60a82ec0022080556f0038e880200c7bb800063f0e44001691eb100014227c380070080024103ea78806c033e1000620a2d30300001480407e9e1c0006021fc0008a0295d4006e08309bf0001708162030ba4021c082be6500016484ae2e60080018,
  0x800ceb0018ac800c0800c9d0da534806c08195a300047c832408127850000d482680a4c87d00000c801806c4ec0026050618004e0804ded00fefc80e80818ee90001a4809e0cdc60004c4ce5580006869994000c0f59f4001a7c9490000c0800c0700fc08803c0800b3f17ce608052080124700432c80e60801b250048708028672ea000240274c8005408475ab0001b0802408000831b50b880541797c0000823e8d000d2044444001e08013df299f5080ae08021350b5c6c802e90940801ce4ac0c4024208113510001188034080025708002f500f99100201381300046080030502fcdc80303707dc010e091c38003e30e21c00780731e40078080019909efe4805a0813339001e5880042dd7100050080ed8b00013080240804393007808802208004cd08247c80020974000012136b5c00ba0800425c635d8802e0b5e3c003e0800e6b1453f08078,
  0x8008db003d1880b80800ceb1054f880ea08080e101248c81d0080241900142c8012080130d00122081080800fb533db108082080101f00176480687fab24003c080e68d0070c4804614b87800ae0800c9578cbdc800c294a740038523e74002a0801ddb08410080780820a4f0012b083220a92b7300000c804a0803f8b03030880b40800a31c3ff70802208016070019a480080399f4001620a2d0000608004fd06a0d480240c16440044027f5c01360800b93191238802a16b45c04c80f21b40048023eec00141315b4000c053dc400061fe7880052080b705001be4801408002f91b506c8052080014b20ed58802608011a10024a4804808714730001c480640a5008700000c8080055334001209a64d300001081380645a00036534fec00ee0800aa9069ee88008ac091800760801c0914bfec800c3ad2d4001808388390000cc81e80e0aa40088080963b0002f48014,
  0x20f1a000100efb800042080949f0013d48104038044004e036c38001008061cd000c48806e7e2e84003424ce1c02d008001cf0ffbf48030082b14d000084801408029c301eb24801007fc5c017ace962800320294bc0006080357b0024e8807c085dcad00021080446c2528002ad04584001e08011a70036b881b4091d683000030825208210290004d480f008000df08006230113f500d40803a630013ac806008083dd0002bc801208007e10d4540804224d474005423e0fc00640800a391ca4cc8054081c3df000234800261d4a0014e08000e30769748182080491f000880806a43f74c001401a3240016332d48006008017f3001bd88020699038005804498800140ea080002e08051df0207fc8050486f04005408002870406548154080079f0778d481a0089acaf000034809caaf654002208f7d80026752b4c004608051c100036080bc,
  0x20070003e080010d080017b072b3d003406bab4055a083554f00015881aa714ba4002e08002e38063e8803008023510293e8801e08008f915d44c801a46739800240229f003d80700c0000433ccd8001408001754f81f080120803383000d848004d97bec0042080011907ba20801208000c708000f135727d002c02119400100800aa903dc14800c114aa4001816017c0012024528000c081f5110005408036268584008c210adc00100800223ab021c8006464f10003e40398400760cc67802ca08005f308cb8c821603208800540800095028bc0801406bcf8000c080094307ba008100747c00000ed6a734001096d584004a080006d66c610800625419401a80803dbb0022bc825e08007550a01b8802a08005b31bfa7480742a188c00404e5d6c006201a3380036084620500037c801803815c001e080003d06db408090,
  0xa834b000d252a31c00180a0a16300000c804a080ab4d000158803a0800a9906b18480960804c0f0103388012080003d0def9c80020800407bedfc0808208072d901b3b48008080004f08000590602b5000a083196d0000a8806009223350000488078080067f004a5880b40801fff00cd808006085d0fd00021c806808023f30230a4810c08583fd000084803041a0b4003c082b1530001a4802c080660100ee4c8012050018000a0800869aed464802a0800443011d308018086ee9900006080720801d7107ca04801e85848000260a1a58b000014803a080a0fd000540800c13918800c8021958004e0835d9d0000448358c5705400060800373080040f00e4c100140411b800840802a55003e50800c1da908004208036b9000c1c800a02652000180804177000ed0801208038d70009e4803c0802681060114803c080264b04fcbc80020360e8001208003f501c504801c080119b31cb6c80900808ce9001c1480a80604d400088b15b40076,
  0x81497b0008a880480800f5b06b8788070c7bfa800301fde9800540800f07004e308008cf07a001065d5f4c0018020bbc001a05da9000100801a2f0022b080320e54fc00d608019a300450083d208019ed1e1cbc806608003d101359080360a60d8900000c800208004cf0eb0a0802a080b1b900bdf48006080059339a640801608009c77760dc805c900404002e08000b3013f8081dc056c180298080004308000bfa84c0901dc02a3e0000a080146f317eec80240800eb1020b5c803011174400201bcf740004080023b4bdcbc802c0801b9105d2bc80700801777000e4c80120800bf569f48080140c9d780016082f3a70000b48020081021300019c80100800e710a9aac800e0853300006269cd4001608002950341e8807808001150226c880e00b6d380090080e6d500015880720374cc033c080345500373c80820800ef9027df8825a080121f01082c800a08019ab000a80803008054a9010fe08018,
  0x803307003f7080480800cf7164b40803c080029303c7e8803c0801fa5006e30803cc15a18002a0242b4004608002f9080042501dfb9006c0f6c6000840818ffd0023b880420800cfb2a01d4802a0d3ec0001204d4cc007208027a70609d880540800cf10e979080d808010af0eb560804e0800e8f014c3484a408193b5001d4c80022a0ef8001e0810505000644802e08065c5000f60802015ed2000586afe30009808000b308000e503a3410120080068302650080224525d400aa0b338dd0000088042da2264015620000055edc38807008006b98bdfe880062efc74003e080163d00587080285fb68000c008001df35a90080022aac0c000608020b90a62708012080abfb00388480400aa7db100000c80240b60f400842f6cdc005c04a32c042c080040f026534801c6dbf54001a0800377059780802ed17504005a0a6770019208ab94001a25e2d80064093afbd0000308014,
  0x353c0003a080047f0047dc80500a1cec00061cace000720800fd151792480f60a5348900001080f490eaa8000211ac1c012c0e972c00542d343c00600786440018052ccc00a602cb680036080244d078fcc80ea08012370040c8800677d2ac015608004e150a0f08020080353b00103080a808016bd1aa4a080180800151022c70816808026001d208070ff003da480c00638dc001a0800757dc18488040698bf80002098ca0f00001c8042327940001255af440082c25698002a080341903800480301d994c003e08001373f0458810c080006b527d9080f008001c992a7b081b86a7f8002e6040ca4001e047fb80026081045d0006c480544128f4001e03eab800c43926400084084318d00007880140253f00016081ede10009fc800808000df01246c8012080bdb30020508016080276b006edc80680bad4310000048132,
  0x84ad4f0001c48034080334100893480560b1df0001c22123800381242e800060801607027a4c80520800a6f009ac880981fb4280054080792b0078808046080755f0061ec8018080059f0035dc800208001df01bac0803c01ed8800240d70000048025b50007e0807bfd00032c80640801a03004824808c3347b4000a080119b00eb8080020ea70400c66dff90009c40650800280800133056bc880f0a12ff8008a080063d0c03248044080048b112d6c82aa0800c2f006618805618aa0c00700800061080065304617d000e0307d000720801b0500104c8004080035f0057248024032454008c087737700002c807208151cd0001c080ac0800a6109136882d6080009508fe4482820260580002a7a1cc00640236c4001476a8dc00180e7ba4005e3f1d28004e0ca9a4002c080a4ff00145c8012080020b01a9c0806a080015b14fd6c8054080029301c6d48002,
  0x80c3d100278480620800d3d0037f08004080429d0247f8801a13af74005202c070000c0309d80056080767300f51480de0807027003fd080acd3630801460847e6300044c801e161750060c302dc8001008004ff056c58806c0800445007680801e0803f0b04349480140801357003ae4802e0802f7d0080408006a6dbec00180804bcb00753c802c0fdf9c000c080016108002ef00c86d000405c61c001e08003e500705080b00dad1000d808001f70a0b408102080013908004d500d365008e08007bb040920800c080ab0b0069488002083c5db00034c800417715c00360805761004050801e05529c005c087178900002c804031ae8c002a5765e800540804bad00036080080822e190000b0803a978bdc001e08002830376e0801e080637d00729c804402c594007c080828501100481a05b54ac021434ba5c00180804c6703dcec80da049448010c7a01c0039608023ef0061148068,
  0x3ed0ac004c0803b1100c8348006102ca8002c08a95730000d0807c080041b0076f88074827b90002eda534400603d45140122026110001c08058b50032588014b587d00006080021d03cfd4802e0801241005898800e1e784c001e09878d70000108334082b87d0000d8808c09c61db00001084d216ea140006031aa0004e080058100aa04806272b8c00016083177d00027c804208020ed0156f08002499d8c00c05852540012080035f323a9880280800ec30018d880020802b4f097d5c800c5f608400a806e77c0016b5d58000121551b4006235f72800640804807036150802008010b10b7410802408002ef858bc8802208023a700527480ba382cb001a00801051008f5080ae1a22ac01600970a4004803efdc001e081590700292880020d3484001208001b101eac0805808004bd0aa37080120809ded00627c80840936fc0048,
  0x31788000202ab8400482e9a84001c4ebe5c00260824dcd00011080164eb22c005a080026501fb308012080e39f0009848050080011925994c8016074f4000d2080158f006b9480b4082e3c10007bc801e080a2f70043f88014ae5dd00040095a30005a0800b2d05e38c807e0800035080019106d921006c08071d10014e88020068e4803184e46b80454081fbeb000ff080e0080095f01ed30803c08054e90042e88058080df69007578800207057c003a08003b9056af080064464cc0032138ca0005a08006ad44acec802e080664d00ed9080680df10000e808024d901275080260806fcd00bb3c80420812d91000fe0802203d5e4000c2828dc003008000c503f1d48042080100f0a2f60810899141000aa07283c016c08f6dc01fa08000df246650807214f864006603d4c000baa6668402bc08005151efb0480720212d00008083032b000920805a,
  0x43104000608024a10012488026131e7c00c002cb3c003a080065303ae7880600320e8001a08020ed00e524801e7510e80004088c80000808006df0162d0804c080038f9b27b8802a07c07400f808014d5073b348186068318035808026290cfe288050178fd800760817e5b00009c821e0801327036fd08030080136d0ff010805a4a213c0016080008908003ad0ac9b1000808000bf04ce40803c081cf91000358803aacd244000e2d23a8004c08023d50193208098080385f001c1080d29e741c001204ddc8003a08300310002ac800c081b67d00083480120fb89800240f2a900060081047b000e1080ea18de84001413990402f44ee95402b075c714024e02e01000ac080004308001e705e12900544025d00026080c63500493c803a73e6f0000208016d9003844808a0875d810000288048709d68007e04bd94007c46edd40006,
  0x80333502e7f48032303880002826e7d0000611f70c00362dd938005c080683f000d008136080b0bf001a4c80060801b73000ac880de071b1400c801f9c4022e0804a7d038720804ed7839c01860402f8024008001bb118e58802e0bdaec006e08005cb9b8480801c08056e7002d48807a0bca5c003a0800047080004f03d3e1001e04893c011a080044506ced0806208cd2c006408035e7000bdc8042025e600012080133701542c80daab19b8001608000fb08003a900e42500060f86700014345e08001011518800366f843c004284cfa8004208039ef03591c808c080033b127384800a760458012e08040eb00091482fe088bf45000030802a080006b02781c805001deac003602b6d001de0801db3011a3c803c08007db061e848026080017f20017082e2164b9c009a0800a753b734880b40800dd5156cf08014081ef6b000158803c0341f00016,
  0x3ef69c007e080033d0164b08046098604001a08c0dc7000070801c0800ad901af28806c0801e6d08d540804e08034e10009e48042080cc890007e080600800b11406aa080e00456e00286136cbc016874f004002608062d70203d88036049f9c00960801543000ee0803a057c9c002c0803217003f7c80760806fcb001038801408018d10c4a00806cd202a800e4289460000c1cb4e8008e08135b300027c825409b81c0082080010700dc80805a080013d00e5a480fc0800c910012fc800ca65a44002a08042f1000af8801e0802d6500b33480920803551032578830007a5780066081d2d900008c8192080a5e3000ba8805a0782240046114648001e0801e71034e6c80020800f6b05459880064749ec0028087144d00003c80e609d030002a080202d001c94813201d378009008002e3006c888120054bc8016c01b4800012027e4c002a04cdb80012,
  0x80013708001bb065b2d001a08017b309dbb0800c6cf958009409174870000308006050d3c0014020624008808185d10006cc804a08034ff04df48800a0abf0c001e0800347080052700b869001e08c3fad00008480120800eb1002e088030080243d023c58802c080612d0004d0805e080042d05a50480660801a210e5e488054cbe380004a080539900cfa4802817ff1c00480844e8100012c8188080261500a6e480340800377278e44801e0347b801340e2870002a080021dbaf614802e08a0c00032080096b002a1c80043e6b8c00360815fc50010f880200819b91000b1881560b81f6d000004803008022870228bc84ea0800083144438816a080028d0079f4801e08033790016a880040815aa5000630806008000b508b290800e01da340060080009d08000e90a7c25000c080023b01906c80640cd89c00620801997017e308034021618004e2229b4001879a7b4016208011d706e478802431563001500800061080088302b1110002,
  0x8005bf07e264800e0276b80048c387280012080215b0200cc803608012b92d000880880805a1f02e0c8800e085bcc1000164804e08025cf0af2d0807808006a3019960801203268400600800a970017bc805806ec7c02a6080006d168000815e08000c701fa2c800a082b47500087080200a1facd000010804e0813bdf0006a4802a08015970c1400809c1b9ed800042253c0003c08044d70194e880560804253003c34806608018fd087730803603d36c000a5b5e10004a0813a81000164800c0840f8500006480b8062a6c001adb2e0003d2080107b1b136c80a60802911058dd0801a865844001601e390000c080014b0100c8804a27dcfc003408014e704d79c806e0800c9d1c8a40805e081ec0b000084802c080075700c0ac8040049cbc004e0802ce10006908014080007f0aa2a8807608089810003b4801e080cabb002f40801408982df000058801608017cb044cdc808c0843a470003d482100808dc5004acc81a8,
  0x20e14003808029e3019f6482080cd17c018e0d44e80246080cd630058fc805e0800191080023900fea1009604e68400800801b550021ec804c0c89f4001a08134830000e88046085bb110000cc8036080024b1e7d70801e7936a4001e08022210020e8805608018f500403c80dc080017b011fdc803c10c74c00129e9d48007a0800509015ae4809a080238f079d7081765e28e4000c08124b50046548006b30ec0005eaa0afc00600802d9d025d64801e080062f1a92f880020800407d97ecc801c08177df0002948168080ab9d0001a4806c0b7f3c00380ab47c00304dccb4000a08024dd003540805c0800bcb0065f883fa080219700dd6480b408044ad000f6c801e022c50001a054674000a02e5a8000e0804b0700c19c80062034800018120a30002e41ba3400fc080018501631483ba08001a5080045500fa9900181cf1b800140801231452bf0800608490bd0000f48028,
  0x56540c002408002f503d8ac803c21d274004c1c7f640018080013300f0248018080d49500041480780238ec002a09dda0001405a8980004199230003221f4ac002473f8ac00340802add057cb48012134c280018080180700328880189e623800060804327012e7c801e0d167000ae0839089000174803c027c3c000c0322bc004e080e54b001698820c0800239030f50822e095d4dd000014836010f024000aa9fbc0006208016f90033c480a6080018575183080540800ddb001848801a074d34003c08043af015304800c08004090105f48022080015112d8008012170a3c00300811821000474803c86400c00080443e4000408011630c12e480060817c95000120805a080246b0b3bec800c58d4b40066080025937c7b8801415632000940343c8000c119820004202396400f20800de519e038806c01f420002e,
  0x203c2800720829ff500075c803c1148f40002031df8001608023c905dd74804e08001190e1ff08020080220f0020f080422d9fd40138081acdd0014b480180b58040046080661d004440808a2eb26400120803b59005b6880720a866c004204272000480808ca7000ab080120800083080065501c85500120801e0b106098820c021490004803a9a002b6145fd4000edaba6800a008002c5080031d0150490024471150003650925c004e50b51800a2061fa4018608000c50e2818802408025190510f0805a1764b400063afcb0001a02e61c000c2e31cc00120857b8300014080b8080810500bfd0800801e340005208002bd0f9174801405e1cc00403344dc0018080217d003c54805a08024df0243f0800c0803199002748802c088df97000020800c04bed8019e08119a500023c818006a33c02b29fb18803301557880036,
  0x80048100be1480180800e8f0099b4800e1b264800340802875001b30800c0803e77008b98807a080b96300038c800a59dcf0007208007db005a6c800208e9b8000402ce80010a2e4ec40264080022d58c00c82a43b1f24023002bde40024080bd59008e04804008cf2cf000084801e0ddda800560c27bc001806d954002e0820ec30000c0808009377bf00004080ee080149f006e64800c08019b50009e4801e7695f00024080df09002ec880600828bbf0001088074074360001e08006bb00222480d61546980086bdcaac00467ed4a000a408005c90048c88016081be1b0012e480cc08292e100020480cc0800455004a64803205a7e8001208015d70f7454800cc4b8a4000c08096d300119c804c0fe04c0044dc916c005e259a88006e069b240606080076111480080ba08b26a5000014800a2307a8001e08003fd05ca6c802c080026500b7648046,
  0x625f6800303c7d280012080071f685e3c80fc08005178b1d0c81d00803259000e848094080024105004c818e0809535005bb8855c9ec8800012080131907b1748008080074b007e1c80180294c4000621de10005e081126900144c8030083c1ff00038480a20801e4d06bd3080321ca884002a08051710003c8803008840050000888010082248009c080070947e5c080560342ec00a2081df5f0003d0802e45d944002002033c000c08033c1058a2c801603eb5000781fd58000120800a6f0024fc80480801c190fe34c80f004dde4000e195b3000360aecbc00a208001fd027320807e080033b0056cc8246080009d1dda7884480800a1f00b1188056080f341001e348028080022d0d56fc80080838eb50000ec81784c51d400740803173041d64801008024f7001b6c8062267ec0000cca4e2800fa080364d05b734800e08368e70002388010080157d042a68803c08041ab001680801e,
  0x75e4c0014087d63900004c801e08070c70072a0800a11f58c0006081061f00048080362923d4008a0802b6f07440080620eb18c008208001b10102d880c008000290bf298c04808017b9009798801221fbc4002c713d3400220810223001038805a08003f10039248032091d59500001080360806a8d012c5c8012736cc0007628593c004208210df000b708008082e4170007c080700800b6f00b760827e08d38d700004484b615243800d20816d330029d48004080059f236154805abc94a8002a080207700ed0c8008200f5c00c65f4268007008006a101801880d20524ac0024080004308000590dc55500144779c40028081023d000a5c80845c072400080810159000dc480403bf49c00240800dbd0d5a8c8006080074b010a58806005c4180008066cb800781b737800de08029d508f2b480ac2525ac0044080632f001e6480305a811c00f4020064001e,
  0x36094800b608026ef01da0481420ebb4801d601e5fc001201d338005a08004e112f22c800a081b1c30000c08048100001308000297f8331001801a2800014080028715a178806008e265b000038804c0801ca5000f00805a08000b30a619480983678ac001e080d2a30008e0803016af80005408097d900024880220800989050cc4803c0808b13000594800608005d1006330800802ed0000120801d710bb15c801c0800b5700291c83c00f95f400380813b7900154480120bab90004608011450254ac800c042384009c080204d0175d480620a1f22f000010800c0800347005438805a08001cf02a74c803416ae5c0056080424300dfd08034bcc2f800b608003f105ac2c801e3406000034080226301fd2880e6471a9c00dc876b640290b31884016209b63bf0000108082081fb010004a480062cc9a000f208002f501711480fc76239403123ef620000c084bf710003c88082,
  0xa7b72800de1310f400c608007f74d7150806221ea4c00360800a2100616080300801cf9023500802a0815adf0004e4800a080208900ab4880501861a8001c0801bef006540802a02c634000808f8a6d00001480fc29600c00300809c5f0001cc843008012531b3ffc815c08019a300245481200808ac70008f48014126734000c0800dbd01c0fc80640800a7b12573c80080803ba50021648096033218003601a74c0034080267b06c6cc804a0800d2d52fa0080b48a8bb8008e1cf764000e08004cf2c48608018068b30006692e7e40028087384700003c804e03de18002a0848a6d0000b4804ac76d3000720801e71033d04801861d3bc0006094bb7d000010801e0e6ee4004663b2c8004a0806e7501717c8084141244001808001370c97cc8004077994007433a72c007808000ad080028d017bdd009a08015670022c880ec02159001ba080399102dec4805a,
  0x801e2f06ae00805a05c54400a808013ed0042fc800c0802f83003bc4806c05d66c02ea088d7ab000058805e0804679002d848018a106f40002a78a6800362c354c001608000df01851080140805b1900d408807208008dd00d07c81300673740018080846100e12480142ee0c4002e080332f0354f08032081d843000b44803606f64000640728e8007a080094929ddb483a0054a2c00c811f99c00161539a800081a4bf80082161eec00560800aa9001d7881c208020fb002744805208005e7007260800808007570050b080c4080021d0ab0488024080001f080008313fec100020800ffd0c421c8012080817d000b1881ea41a8ac002a080042d419d90806049761001220800101080019901682d0034034ddc005c028c240084108ea400462d2c58000608018df005604806c01fd040086c11c3800c408032cf00414080ce080d0ab000ae4804608060d9003f188060,
  0x8005d5a4eac080b202331c003c08000b508003d10445a5000e0898e0f000038801e0800b1b0020248042328bc80040083f00d0002e881d60809311004034815403183c00441006e400660802ee70066a0806009b8da100002080700801c8d13d9408072067cec008a080e05300037880c60800e570013ec81c408073f300368c82680800be922b954809c0216b4000e028d90005a080b7c100676c803608021b50011508010086ab790000308002165fbc00b26e413800ce085c39500019c829a70cee8008a0801da50023ec8046549468000208060f50004248012409ab00016080590300a9ec804e5ac7f8000201f8c400b8080031d04ded4803c05d84c00540705b400540801efd0136a4800606a140002408098410001c881e6080cdf1000c6c83383f166c00300c983c00060800529004190800c09313bd000028801c4039800018193f50001a08005935a988c808e,
  0x1922b8001a43e244000a080d03d0001b080240803daf0547688018086688001a1552ac003c0266ec00a808f22e500002c80700802dc5003264803c08000a3080039702a95502ee08052bb00034880181e2d18005463783000140536a8001e0802abb02e13c809a2ef2a800560800d01001cb480ac0800b990d70dc802c01c2a40072081e5950010d880040252f0001a05193400e8cd3aac002ac5e8a80056081bceb001db4800408002ef049f14824608000592446f8809007dcb800b60dbac40084bb6a9c002408020a103e104800a0801aab0278b880023d249400125636c0003629d37c001e203c68002e0323c4001a08020b10291b880240800d0300244080360803e0f0005ec809c0810ec500035c803a0e96b800fe01cdbc01c008005fb3dc8cc816208023b1002bc881c8080006b02bae8800e0840b010001dc80460800407965e508038,
  0x8000e50228a8801e0802267013b3c803601e750000e54529c00180853c6500002c802823f91c00320a2eb00094080028d20785881e00800cb5002508807a0821107000a4c8058080f2b9000564820611351801bccaa74000fa080fed70003b480240a8504001a7e3610001e03f824000601db7800400dc038002c08011a7232b508004080d4330003d88006081b27d0002dc810e08000e5080062b028b01009808002a518fdd080f00250d003c40801b6b001bd880120801549002034809803e024001008d5c7f00003c804a0801a0000a8d61ec003c080003b08005cb06672d004202c790002c081c09f0009f8807208043b500c87480060818be3000218809ac46914003205b8d0001606d9d400a406b9b402b01035b400980ce87c01c84ffd6c00b2080022d340bd88048780ca8002c08024c50014308022080125f077fac80420800167080018500c4f90018,
  0x5670ac00340d112400740800cfb070b04802e0800a81a8708080b00800c0700bc20802a08afa3500001c802a68831800585a3f180006081013b00096c80185799fc006607a340022409d245100000884bca2980000d620151c007e01d418001424d8b0003c0801f0f0092a8801c36bb80004e08000ad08003590b97e50012080a03900024080060805399005724803c080009701ec8480420fa1b8001405cb70001e08016f906af0480346b58cc00a8080002b0b598c803004857c006e0e50a00040080413f004f2081105c3fc0011412905801620469cc038a080004908000959833c1007006c720006230c15400484ebdf400160800c730083a08012bba28c000c08006bb02e01481168ffe780034a00890007e080020b039594803208004cf24b350800a27d5e4004e0e8c800006463eb4004e08048550060a88030,
  0x8009a36229808020080463301ef40804608125150006e4802c01a36c01ba2dd9f8028a1fe26c001237729000281b6120001e3e61cc000c0800a3d087b0480020858a330001a88012029374002a08001e710c510804c0801d9f00400880860805fbd0088c4828c1b528c001a08002930074e0803a13e05400360929400038080887b003b90803c0860641000178806a0801105103d048072086bc050000608108100001d67017081100d9bb0000a0800f6700399c803208b8517000068801208001990148e4801057cc9c003205a53000640de5b8005636594400ae080033705420080345c63b8011614b9e4000a1c9c98005a08023630453b484260800511046c08807208006df004224805053fe4c0030083b4c70005ec81c0080176307f04480d401f90400060800f43000ec0802a0800209036e84805a08005e70071988022080071300d4dc810a53d220005a,
  0x814cdd0000c080240800f470b7618803c0800d1302bb0080680377f0008408009f500270880242883e00090080010d080017f014741027a081ee110001d4823c0800a131d2dec804e0ce258002e080b66300078c8038025f94001c3bb3bc001e28a3b8000c080023b0d9620802c0312980012234994006ab418300084039dc8003208036e904bb54800409766cb00000c805a0557e8000e0c5bb400d6049560000c08012470436c880542acd20009c08000e94f9e7882a20814183000184803608013ff001ca88088080df3d00028882ea09b0bc02160df348003615931c00480801d69000f7c802467ddec001608000430fff1880060a3b70900000c8002032668004008100070002288030080f2330004c880240222c000140800be901a7288016080d06f000ce480c0080059515d6d4837a0800bc30052188166080576d0020948096080004f02df00802c2ccf380094,
  0x80234500767c801c5b4fdc0020a9f784000c184fc400121541c00042024ddc0004080057703723c802a060d200086080f4990045f48016080da8d0019c8805c051ad000a80800cfb0e222083fc080062300aa788064080e9a1005be080183de8100014153d48005e020c64001e05f130006e0533bc00a608085630081a8800608ae6f100003c8054080033b040df480ec4150b401262a21b001fe02d67400ee0dfa58001a03737c00180804a0300055c800a0801e8f00234080060801d9500ca2c802ccabe24006a08001393c67688006070b540042081095b0009d880840805a3b02acf08290773c50013c1068d8006208004630800599004bed001e0818a9d00018880ac07ed8000060852b4008609ce94900000880e29ed48c000808011ef0cc01480040800527080076d00327d001a72eca800160810567000474803e0b7d3002f8,
  0x80058f3154b08078080123700bee08050086555d0001c0803a0834cc3000324809c080619100072c800e08691a30000f88016dd8be4001e0801cf9177750801e6b9de4003c08004491d006480120804b1f02a408805009ba880670085a9e900007880f2041d7400d8080834d0056ec802405beac005e232ce00002080007f463ebc80160807d63002f108002080c3710001dc80e20407b8004e0890433000084802008036d1006cd4801e01c9d0000c8063d8003a08069df0007bc8032083cd5d0000a0802275477c004208012b501ba08805a2b9d64002a0803d730515d08050080222b0c23908010028ad00066020e2c00a208000470800133035d010020a0784005be080c64f0008b482440b28e40024053ebc002a08009230055208006083002300060c803c0b0cc4002c1019fc0034082494d0000cc800e080c02f00034080520801ecb034c7480501880e4006c0817d0b0001248018,
  0x8059f5015fcc806608029a1002e20800c0812e47000c78803608077e100c3cc804a3e5c48003c08007f75417b080424eef8400400d4b74003c01bb4c031491105400ca08001b700acc8803e0fb5dc004e0800011160000801e6f7ab40052080008b080094d020161002408000650800647038ec900d4cd2a7001f604c074001a0838fcf000050801c2554c80090a98e8800de0bcf7c00080d0a9c00100800095129d5c80020805c510016a8802a0816c610000a4801201ff9000780801231012520855c080b94700a608800628c2fc004205164800360803bf5001ddc800c080002f0800161070315003e496c28001e08000e90ee8ec80129faa38006609596c100001c807008002d7077c94802c1b09ec00400829a0700006c807a080064d00994080ae08000fb080033700ecbd002808002090aaf7c80d8080052f01a754808a4298100014085705b0002c88030297cc80078039aa80004,
  0x80dc85001b30806602124c001a080c86b0008508046252aa4000208018c1021d40804806425000600277d0008e08001b702a1d4804e0800067080023909ae1900aa0808d0b0096d4800a08000b308001fd056191000619767c0062038c00004608006110bb7348042080cc0d00027080e008015d7005bf0813c127bd800ba211c44016808020fb000d44824808006f100304c813005996401500800b5d001f8c800c0800a9f0169a480020800c0765aa8880a81f7cc8003c0497000012080b2150001fc8004080019100dac4800608009a300415880200802149048f588090080033d007e588006080038f00b2fc804608072fd00393080ea0801bc501c17c80aa08000e5daa5f88348080565f019558804c64a280001208001cf080050b00c0cd00240802d71016ca4809219bd10000aa54d1c006e3ef80003be414c3c006808051c1003eec81140c18ec0024080ebd500352480180e1644001803b804001c,
  0x80080f2c5f58802e50f16c001a08006a100ed088012090713b00002c80420800883326390807c1d9a18005a08007eb0b33ac81be0815ccd000268812c080690100035084840803eb9001d88800c061050002a082ed7500006c808008037d500b45c80100800337008b14802a0806065001e7880480808c990002e88032492c04001e3337a8000a08024b50113ac802614732800dc0801d3f121ce0801208026ad001e6c800e0844f7100022080580665d00002081609700059c80703905ac0006080003d08001d30a3201002ab4f54c001a08002a103f0b880d6080326300a28480144b178c002a0805cc300029080303b01b0000c081300f001078801c1a1ba0001e73c704009608006ad85e1f8814c046ba0033408368950004c883d408001a3080025104e7d1019808007c90b79e0804e08001fd0110e4801c0800e5d051654802a174a08001e04158c000e538760001002634000442461780034,
  0x7d6bb800060801bd1004544800a905f5800360800655aac484801a0b4cb83000008801008013ff0315d8804a0a4084003a0830211000060801a080480104c10c803c34cb4c002408fa0cf00001c8036080048101210080220800b3f1b522c807a039fb8004c080250100393080540812c77001e18805408054f700b1608024081533b002bf8801ed250040018cec52c002a091fc8012c08034d3018d8082520a3e06700000c805013505c00280804e4f00af748030a2921c001206f5b8001408000531c4e40805208003776b4ec484c208675350000788008080181d0009588060028a98001e080160913193c80542151a400040aa1b7300000c8042141ca8002a19e11400320800b6f0c47208066080127d320324801608007cd003cd880080800cc70015288024080071392a0d08040080bd41000150809e1e6c5c007008c5bc000608957d30000188042081103b0040bc81b80800ddb04151c8036,
  0x6bf2c004c0801597002ae4801239bda8000e0800281012e9c80ba07697800400823081000b28806e08009f587442484d8080204d00240c80500801933005894803c040f54002a02218000224ac8bc001e0800191abf000800c0800047080050b0a95d9004e08018c703888c80de07ef9000084b6c80001e093618700001c8022032d00006e023b9c006a048a50000208257a50003d480b40a198c00540807f43000b5c80a60870f00192081231f0004a4811008055d902152480c60800409720c20807009fcc001f408037c9019658829204c65c027608001cf37210880140804207000920800c08002690385e880061053ec001c0b2f74000c2c3bd4004e080044501113080060529ec002c080d5370006448018027eec006a2aa1b800503c25e8000a0801d3503416480cc08086a500bba481700888e7f00008c80de18724000b401b2080588,
  0x801ec50d327c800a0841eeb00006080f20800d85001394807603f8100026080800b00292c803c080766f0007948016083e5970002a0801a08019ab0025dc802208004d5059e68800815a478001608019930013a480141d76a401a20a2300032c08126190033e88010056e080006080f8b30004a4800674739000180fa4400008081b6dd001d50801e043984000c03f0c40042057c88005408026b3001930803c081c8fd0003b8803608010c9001eec802e08006ad0035108050080215f008a50804008033a301a070802408002cf012018808c03be90007c08003014d374881380802ff9000d988360080c4bb00058880d808354a7000258819208005a704cd7c8050220abc00340800f2500150c80c2080aa710001d88034080274d013b0080361a6574003040146c003e0b1d489000008801e0804f3f00d7a480461f0470007e08005cb002d3c80202dabac0024080b6d7000434806608186a300046080ae,
  0x974ed801ae080089b010a7c800c080aee300015c80a20800287023f4080300800e2f05d360800614e4040090080178d00702c810e99da58008c0801ba7131b0081ae36b79c003e08009350198f8802e080161304e80480f273af4800f608015f702106480340800a4908c8d480080746cc004c08002a5080037701542d00249e820c00140802a1d0084bc805a220fd80046080371b07830c80720800527446ce882484b522801001b5da802ae08011fb136ce480dc29ca8400489b763c000809cfa4005a0993e000121221d4002e080a355000720803cab4f38029008fa57f000028804808006490060e8803408005b3013050801208001390bbb54801e0800089033690801e16844400020800bcf03fc70803c0819dd7000158803a245c1c0024080cdc1002b74803e08014a1010900803a0803c9705cc1c80d841e4c401e8083428500019c82622c1ee80002080a1350072f480a8,
  0x81dfe1000234803608f3c8b000030800608008270382ec80180806b23013974803c08011150e0ae4800e02278000ba08fd07b00001c800a080326f004e788024086d561000090801e080673f0007ec804403ef9c0064046a7c0012080008bcf6c008066049af4001a12850000360cc50c0030086c5e9000104800a08006b9ca11608008080babf000bf080229eb3a402c408006bb038d2483a2779700000c89a4c8006613a91c004a08001a3192568802408090950004c0806433ce28003c0800095029a0080860800b895d5324818c080085d0054bc80540800503013f94802a0801f51045920805207e0fc00b6080444500d97080106315f0002634e5fc0004080051701928480c6080219700cf3080320ce5040048045cd400fa8b84c8018e035e1c010804ae1c0126080bc3300059080460803f91053154800c2f6afc007236d2a800080207680030,
  0x15a79401644b4634006005c69c005e080062b08008e9002a490056080c3d30008a48010185ed4000c035424001a7e0bf0008408001910099e8807801d12800700c98580002244954001004f0740078254a54001408009850238ac8012961948002e08c1abf00008481ac0fca2400281079f40062080044304a6f080340800f252aecb884c21e1be4003c320e74008603d3a0005808007eb005d3081fe080ec6f000aa4801425b3dc004e9d9db0003c08013c3004b288034307e30005015dff0009408003ad03a188803e190c04004608011c501698080200800bb904f340804608004c7008694800e080797300cbc880ac080016102e2c08032adac14000a08051a7001068806208006b9007e8c809a08012b50a5f30801a0806c2b005d0482ca18dfb804e00805093000c088144149a4000102de6a0001e3c1f2c0054,
  0x801f0f00242080103186000042080184d10cf4480b408004490147cc8056080c3bf0001b8803a080011b0411e4800c3a229400362907f0000e03124c013001bcb400261933b8000c04373000a808129e30044c0854682e68c001676744800240edb40010e41e374000c1ad54c00bc0a552c00220453f0002a0803e4101698c8014080163d00370c806c081061f0043b480de40c9c0003c827b1800040804f7b002ac080060f1dac007e0801ad70958f8803e125a1c001608000a7035550803808000df03692080281d10f0004a0800125080060d01181d00d66fa35000fcb1307801d40800503d95150834edb9924001809684c009838296c002a6926600066a26b3c0030081022300028c806a177de0000e19a50400820800a49043200801408611b9000068801e080130d2968ac803a080008b093dc880de,
  0x244b8005a07ee2400280206c402b20800c0703b820800c17e7280114099de0008a080008908000a3a74625045c080310907b6cc800e080a2910002188016080021d1ed1c480260801669012f40800408006f70022c880620800025080009d0c22cd001c02f9940006b1c570000e60c3dc00822aa5f000f038000038b9e90c00208004e1004c04805a08008db008548800c0ebea00078080f863000430801e080007f01d714801e2e5a2800120800115016544802a2a0680001c08000ad0d81088008418ac80084080c34f0003708040080015d018db08074080036d01a6088036080763d0035a4806408003fd0066cc800e064408001608004431b7524808a2b6158023619381c019608013d90e4a2081e808003130bd4d080040789a80024080002f080045d06a081000208024410119a480c00802b2702ae44801e0ae940002808006fd067cb08020afd5f000ae080023b3e395481a4080eab300077c8036,
  0x2774002aa097f63500000c82ba09666800720812c25001cdc8394080082702e91480305e524c0024326f34001e0811a3d00367880684a727800220802519000b4c803802c554000607e9f800361c20a4001608001df18b820c01808000c1080010f019cb10018080092f021a80801e02df6c000e08025cd000ad8804208016bd01459c805e01b048003e0801efd010e5c80180819f3f001ed4807c0a3077d00000c804e08081c7000438800805dde800a2112f24014a080380b0422c087389f955000101cdd30002c08c2dc7000098803413ddf0000208002e300c55480100805fcf01d70c802a1a75e8005408699c100003080060573b4003208011050028a0800c081ad070004b8804e0803a4b0069648082080f6970009d880b408003d70eb8c0803e0bb5379000004804c098ba3b00000c8054080041b00cbf4803e08000c1012b4880040801073002880806803ce9000100800a1f003db080a4,
  0x6adac0015c0959880192d6a2d4001801d1fc00320cb0f0006410b408001a3f9fec002208023d5000ab0802c58cf8800064b36ac000c080795700224c8004080e5250058a48014080aa8100b524809a080254b00baf082300c1e10000c312d88005a0837b1f0000648058081216d00057c814a082af7700054081220805261007d0c80400b9b8c001e0c3cc00020085f15500008081aa4f2ff4002a1229a800c60800a21025ea4819e29ef30001e05527c000a1cca4000060801d8700648c801e06f6a800aa0800f2900404c8022080005903f120800808002f9206290800a3197c40024683b2c001408535d50002ec8096266960002e21396c00367188a8002a192e040122,
]

theorem S0 : RSFrame.seg 52999821000000 52999821997540 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410400404110510114100114110410514514414410104104014014110414014504514104504104410004514100400404010114414514514414414514104514015515511554515555514504544514554555551555514555554555155555555555555555554555555555515555555555555155555515555545555555555555555555555515555555155555555155555555555555555555555554155555555555555555555555555555555555551555555555554555515555555555555155555555555555155555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555515555555155555555555555555555555555555555555545555555545555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999820991808 0x0 D0 7637 = true := by decide +kernel

theorem F : RSFrame.finOK 52999821000000 52999822000000 52999821997540 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410400404110510114100114110410514514414410104104014014110414014504514104504104410004514100400404010114414514514414414514104514015515511554515555514504544514554555551555514555554555155555555555555555554555555555515555555555555155555515555545555555555555555555555515555555155555555155555555555555555555555554155555555555555555555555555555555555551555555555554555515555555555555155555555555555155555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555515555555155555555555555555555555555555555555545555555545555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999821 * 1000000 ≤ n → n < 52999822 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999821000000 52999820991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999821 <= b) (hhi : b < 52999822) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999821 52999822 RSData.cov b hb hlo hhi
