-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999629
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:30:28.441587+00:00
-- url     : https://prove2.me/submissions/6a89465e-c1a3-4c2f-b4f8-76f4144bc499

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999629. Every even n in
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
  0x80d73f000950823208014bd19238480140800e5d0052b48022a4af00007208011450517a4806e0882865000040802808223af000ab0804e080a04f004fec802c35ca1c00761e6b70000c01e2e8000628b5f4006e0803a8702d410808e0800eed006c5480ce08002b303a078803c080307d013660801e0801f4b0a22d480400800ed1358cec80f22170c00150031060000408006d90084d885f60d56c400ca0709980032084a02300004c8058bd67bc00180800419154f7480180802fab02ccc4801a080013308001990455f1001c08084770150a88006083a0df000174802405cebc002ca7ce4c001602706000180222f000c2082f0630000ec800cd85dc40028080008b08f0ac801212c720001481407800d2080024110081c803c080db3b0002848004080236b001704807e08044230392b88056080b69b00203c802e0805219000a50808608411670004848022080009708001e71a9881009c28504814e8,
  0x8a24c0050080055d003e3c806c30b59c002aa14860006608ee24300001c805e08008f905b00881dc080bc450008608030040a00006c8aa7c8015c080c4550032b08004080017f6829688030087547b000078805008263f300039880360822ecd0004b481000e478c001e02b5c0008a094c52d00000c80480649ec0036080098f254850802408003fd1730b8800e053dc4006008c515b00001480645b7c6400f257ece001c008000c7054f6080c62e9cd4008c080074f053ef4805e128a0000c0083dedd000480808c08760800540801231002b40802a0801f7b0021ac81ce85bc1000b206093c00300825c390003cc8032235d1800be5466b4006008000f11fb21c808c7848dc003008039bb00415c800a080008b21a9e0805608032cb076f7c804808018d7000dfc806c01d89c000a01f7b8002a04473c0026081a85d0008c8829e45ce1c0086,
  0x8000e31c5fc0800c98f38800240830781000060807e01dd840012080013306bf40800c08003d708004c700ef5900aa084576f00047c80ea0859063000080826221965400980450c4017a08032b30073a880a208123dd0008d480ea03c68000dc08003cb024678811c08001a30800419022c7100042c75e8006c080c4cf0002d080680802a970584e08004080026b0ce2c88090080010103aa8880060809c3500051c804a08002f502fd88801c0f23a0003c08007c9035d18803008001f30800359008aa9003608059b100045c803208009f50e6f188442564abc00f80ce824002a0801cf306b2f0801008009ad093bd08056080295d00133480640801c4f0154a4805a0807b37000768804a0808609000a9c801e08021d7000bf8803c0800517003a6080222c0874001e08fe20000c28630800bc5f7d3000e20801e4d0011dc806018aadc00240b27dc003e9dc3e8004c08002ef0800397005f1101560819ad50000b4806e08012b502d2f8817e,
  0x803b590014648018084931f0000cc8036c47658003c3901500002080269f00f514866c1fb40c02040800bcf0057bc802a0b462c1000008806401c470001273826400120fa878001a1c291c0046080489700cd98805a08cda9900006c8080022e74009499f8f40008080102b127864805e0222c0005a08007eb00d8248032026e88002a158a2c0022444c30000c08000890bb3c8806c0803983017ee0803e0805ebb004a24804ebb973800221d92a4001e08021e50170b8803e06b2cc005e91a850002a080063d50ae4c86e425647c00d80806209003a5c80f02a36cc000e08006f10913588004063780000208000c50800283048e2d00b4408134002a08008c30a7240802472b6080048042ec800366442ac003a0800e21052cf88044080006108000a70a7f81001c2075e8000e08010a50f7b8c802404052c0024092fdbb00001c802e,
  0x2d0380054c084d3cb0000c88120080025f56495880040810a4b0037208012cb12f400360821e6f0000908134080004708008f9037d09002e08121c000e0800251080046301bc71001c08005f313d32880362d83c400c663cf0000260bd6dc004008001154983cc809e080129713e058801c08000436a20c0801e0800827045e3480022102800094081a251000168800c12dbc0002008000ef5b3f008088080ae590002d0805a0801cf3191e1480189c1c8c001a3267e800a00807b8b006b5880e4061f5000060802d4301d45480120832e0006c0801a890092b88374b34da0010c02e038000290262c0030269c84010e08000e5052d6882b8081e62b000d78802203e3c400b6080019908002c50117990004080030531fb6080060800dfd09426c804a080005308005ad08a881002a02d064003c08014d500161c803406e3f400561dc560000c087c08003c080243d0340d08022706b0c0024,
  0x80457f00cf98805208044a501476c805a0800f254d4540808431ff68004808001b73fbb98813408019c700ff4084a408002b300c0f880dc08013430099c080082800007c3ff70c052080020904e804803e0283d000d008001b1008bb08032080896300233c80dc32cea4012e08004cd00db688010332bc8003606f2c400c8080006d0268dc800a0800943255f788060ca8798001e0801d69007674801aaf8f680036361c84000a08090c500e4d8801a16807c0046080071f4f7e68805406489000d84e9d8005a85587d00024080544900477880220853f8f0001d4801212b88000080832b250005b0803c0dad58005e0803ae1049464808a0aeb28016a0803c43003d0c80463ec238002024f8a8002202ca0c00503ceedc007c12678c00b409cf27f00000c803208003290777a0806606635c00be0902c070000188044076f10000c0802531039998803c,
  0x5b428003e080db6b0042bc80ca080152533b478800e080103914716480a20800d6900ff288066080028728cff4801c1ac6c400c8088b75f00008c8012084ec0d00029080460800dc900494480180751ec00120801fd3006bd0806808004c708005270088c10030080207712ffe080420816ec50009d4800c0808ca70001cc8054033c9400423f5638000404a070000608029bf07263c803608000c55c1bb88006080008b5fd53480c8088a5d1000064802a344f98000619c154003c46189402200824adf0000e485ac0803a13000444810208012d10093d8803208004400100446dc0038cadb9c00105dbc7c0062080020b04009080060c52ac00180806db100050c802a0244a00012080021d0074bc8016080742d0002d080140822e170002a8801e066a6c00482c489c000a1c50d800840802b1305d6c0808a08006fd01f65c803e71bdb0005a1fb35c0024080033dad12a4804e,
  0x8005cb005ec880ec080049d04e92080a00806745001560803c080161b2f8c6880180816ab10006a88050122df8003c8035a000280b2170008414551800140801af3014ea0803a08006230a2a5c813807b9cc004e36b52001a408b4c23000018846203522c002c08453c001e0806bdb00074080162b9cec003208000d3080028701cb110004080021d4060f88038080af090006b8801804e628004284b0fc0018080187700bc5480ba943360003607667c00582f4a1400d408791ff0000f4800408007eb008514807e648768001808000fb08002510130990006156ffc00bc08029a70191b480d20214c0000a024da4002a0800a5702f89880262f6464003c080a7bf00047c803408003010d2024803882364c00ac01b36c023c08335b700004c82ce1737f0001a08004eb00985c802e3bea40000608016af1ebf0480da0805dd3000400801608e7cc100003c801e,
  0x1cf70004608000f11e76d48020dd450c00280800e4b300834801a08000c5080010f0493c1002808009a309dbf0806e0808fb7000574802a079cc00028080010117ba10805c01c64801f0ada948009c08008c30022e080440a092af000008803c08006650072a0807e07d05c011a080164f009f1082580eccc001bc0729880024080e1bb0002808052080025fc21624803c08005e700333c8030083141d0006cc80305d60b4001e0ca398000c0809bc5000a508050080cc59000af0800c0c3c28003c2fc62000dc08088510088f8807403f08000160803121008f348054639e4c000ec215b0007e08492cb00013c802408028bb015a548304097732b000024804e080028302b458803e46fdb400e808018eb002eec80f02764a4017c0bf41c0078057dfc00063a5458000c080cea50002f080160802c390601748038021c8c001608000590331c880081d38780070,
  0x8075eb015c648006076dd8006a080011508005b3023d55002401b60c002a080353b0004988050080158f013f48806c0830f95000050802209cf62b00000c804a082b50d0001788268080871d0013f8808c08049690096d081a208004430bc33482dcd6a1cc016e080f79f0036d8805a0802ce9010644800e066668003c2011f0001e080496d002944804c08053810168b4800208005b30027e8802408028f7049ff080360805053006bd4800a0800301010a70803e02a17c00245e4ffc00040800c7753375480808b120c003c08022e1007474802a0258980024080999b00037080a808c4beb000020807e9c4c3400d808007ed0020bc80ee0804a8100307881580e75a800161161cc004e080524300066080660805fbd0028a48006b00928007a07549c004eb1f14802e63d2aa4029a04267800489c5658001208051a300048c80200800fef002bac80185bfd5c00180805615018ae4802a,
  0x80750700527480866bc4b0005408008f500af88801e7a1e5c00664d2720000408003350800371015769002408028c1001b90801e05697c003608020ab0d9428800e030db402f84777a4029001d37402be080327707148080340806a07008bc8801a61bdc4001e08011450060088042182e24000a080298f091a1080241d7108001e0685ec00480801b7310e69c808c0c70d19000004804e080015b0485a88028080227500b0b88002084f2c00584accac001e0805999012e58800e095c6c005e7af070002a08000fb08001150aed45007208078e50006d8804408028d5016730803c0800469005d2881ba04c76406aa080131905fa50800a739bb40012080011bb090e880540803581013b30801e06edb400bc0802ba300995c80180801c1911b88c801e080650b0002b0801239afc4003c08030bf0016c4800a0a0680005a0829d07000cb4806608003058c10008008080078d3f27b08096,
  0x8041bd002450802208104b30018e485f0080026b01306480c60800cbb0a1fe0803c0800e0900183880164b2f7c00300bddbc000c04212c003818c86c000a0800011b0c1c0804808000fb09fc90804a6e2e44007605ea70001e5d30fc00121378b000a803df80002a3aa19c000e14db30001c499098003e627f74004e1f4fc0014874f4f0004e0ae5f400140820135000664801e7fdfb0005408985800584e022801f808000d3156c18837408000890a7e00802402bb280064080baaf0016508030c24ab0007a080af8b0002ec80240804639000f8c800428000072cb2b48060080669b0003fc800c0440c4007a5820800060080afa30017c0804e2bb97c00640802d65000594803c68ae64000c0802ba5003b4c800220f0d8001c08021e9002fd0800e2b32f400be841cf80032080098921cfc480dc,
  0x393ec4000820b7a4004608000e501c680804208001b11495d480060800a99105630800c080bab5002a48805a08042070009e480260742e800160800ce54d90ac8012444eb80020080341901cf8880341cc620001e0800f6705b314806002dfb400b6080610f0160788166081eb5d00012c80ae08035dd083370802c088099300006880f407da90009808000b508002f502e8e100102925c001e20803c1f00155c845408000359e6cf4802c226ff40006b139b0004e08a5cf100001c800a36dd400038c057d00004080310301cab88042080de4d0020f4804a0800107090ad08010068a300038080254f0ad7a08090081156300020080040801af300dba8803e32d55c0016659250002a0801039000fe48014771b1400a6080003d08002f91236a9006e0acbac007c250704004aaf436000ac08006f1059e98813423f02000ae35c3440042430e80005208001df15147c8026,
  0x81b01f000d7c809a080021d08003cb02c1a90102081c7c900047480320800097080019106aa91001608025ab004e6c802a080015d0bc970805a0abd14d00000c8018080050996384c802c08020ab15005c806a0800e3b0b7900809c0807a110001f880060800dc91939bc802008029bf06cb84805805fab40018bb3c8c009e08032d1000620810208decc5000014807c08009c7050b448144b84f04000c0f585c000c1529c40008054a4c001e080399b054a60804008d0a410000608008081994500149080460804f6d03daac80c6080156b001c98800e335fec005e08000c1049ce0803808b3f000060aa03c005408065ff0234f4806c080a56100119c803c5a3a6402ee080b7ef0017908426029744002478ab7c00720f53c800220800c910dbe4c80380841cc009a01b450002a0800125011454807208057ef005dd8803003dc08003c9cb2e0001e36cd2c001a1274f000c408071590118088006,
  0x800e59021778807008000ef080016f0ada790006095d91300000c801e28bde0005043e280000c080003506d088809a083afb500039c808c088203300001c804c08002871b02c481b81f462c008e4830a8007e04869c00b4080762d00060c83d4083006d0006bc802e13cdd0008004be3000a6086c19d00009c80020800239ae6140804608000df361a64803e0abd28012a11fd3c00722b9200002c080073700887880180803ffd04c238801e0803d1f00052c8016086e63f00003080729fef4c0032042188002216f2cc00ba0804f7b0021f080f010000251dffd0804841e560003202b4e4000c08007e100bddc8012081603300050080e8080101f080e508020080010133cfb0803008f6d850000108058032be00026cdc244007c2603c400bc08003cb00a9c4835a080026567b850827c52af48003c0802eb7001300801001e1e0004e21c504007a05c7100012,
  0x93cb00082082d0a90008ac805a08515d5000078838408008ad06e5508026b5e344004264eb60004602b6140026b66498000a02391c000c048edc00a4081e67f000f74800c10ac84011a26792800ba603ddc04481aecec001a08005770090b080280800c9d89b9808002082cd91000634800c080491f018e8c80220807393003ae0800c0803925004b78804408005f3004b80808208048ef0007d48018080087130d38c803c0800407c16a3480c0a4f124004a086e93b000040800c0b745800c6082393b00009480163fb79000180817a8b001d40818e57085c0028044424005aaa11e0008a08001f7080067900dd7d00aa0801acf013768854041e1a80054080fceb001df08028080028d0c7d40804a2e9b340042c94b98003408024af0cc240802a080079d01b84c805c279f2c0022a8e37000320803a2b01907c804c4f5a44003c08077b3003abc801a,
  0x85b06f00006c816e0800823002a00806c090bcd700001880200805597002258801c08000df01a7f0808058d270003408b878004808058a3007ea88056080071f00265c800c0802cb3037174819c07b0e402ea0800fe9003548800408083e9004c208054080564b008928801e04b6fc0036080007108000a307563100300800f53106530801408005a705232880160be92c001a08091f10006088006080002b0e7934804e03260000300812839004420816822b73000d2081f2770018ec80120830ebf0009088004080089f00e700805a080fe030055d4808a08000610270d8817608002f500aabc81967661a000020819a1b0000ec801e080156713bca080280822b6d000570800c080006505e75881527c06fc00340815ddb0018e4806e08000c1080017f015eb1000a08015c100276c801a080013701416880a28bd6ec00161320a800360800985039534811015cb74002a0800b5d005948803c0803c3506bd80803a0800089080035f01b9cd00660804643003cc08008,
  0x8001af14f9ec80640805eaf0032648018100000bbe4db4c31e08016330a41a8800c080025108003d1024b410038086866300005080a0080014b0bb350805c0c7bf8001c1062600008081e797000350806a080003d3ae5ac809208013df003cc880160ef2ec000c55a07c001adc1c2000941875a800860d21ac0376080152507ef00800e2756e4002a0800223181e50801208021e501841c802a02cd680006081929b00114480220800425cd16e8802419ed80004808002cf007230806608001f31773cc800e0800b9b02c3c8c01601f1940098046264000a6c5e68006236a754006c080009d58b5e4830605213000de081203700070c800a08023950007e0803c08008ef02f0888014081302b000880802e28512c000e080903b0024f8808208684e50001d4803043421400b0080581500586c8046080009d0800239023cb9001e8d33cc005c095bdc0066080210d000e48800c08031db03f2208202,
  0x800e8f5eb12c804a080259f0721a8802e08004a3a873d4801216bcd8003808021c1002638809ad2ad7c00324e0c10001e3ece3c0028080024100afbc800c08016cf0014dc8008082ef97000824804c1b285c00120800dab007e0080848c5ab800380804109002fa88076080c75700110480560800065080014b02a23100120831c870000d4808e0800db71ff2f0807e0801ba700c954813a08267c7000440806408045af03b59882f6080043f18bad4821064b5cc00125b1f38016211c174004208000d308000e329080100040681a80020126b18007e080096bb978b48040080016f00c6b4802408153c50007bc80320801faf06653080220803ebd0047c48024069744000c08002ab7fdc64802a08000fb1913e8804e951ccc000c0803f6701224c807e47dee8003003463801040d9e80010e080727f00086c80fc045c2c00040800d3d00bed4803008014cb019194801e08021fb00bd78800c080b4e5001cb08092,
  0x190ccc000c0802755000604800a081b385000ff0800e3722a400223ebad0003208008db3a26d4806a0848667000198802c0807dbf00170080ea0803259007e7480be0814017003bd0806209a5ec01260273a00088080247f001ef08030080092b1eb370821c08145bd0001388038080bf0b00027880dc08002ef0444f080420c42fc000e1875b0003607a6b400426b624001f2080f367000134818c0800e7100d864804046f8b4002a080033705643080066ba6fc0032c62500003628d08c0018080a55300089c802e023418005408ab5a70000608018080238f0183f080a2238f2c003c0800047080032b032f350006996d08003c0806295004830802c0805bf300cde880282ac2e8002c0825b5b000130844409334d500002883827ec564007a02927000280803c11031ce0808636616c000a0cb4000012080160f0298a4806e080015d08002e700bb010016080057705e6448024,
  0x8003590e8274804003f9cc00541000025134c3480fc02a42c009e02468800fa08326bf00018c81c80801df9001e0c801408001391342e4803c06e6fc0010a7ce5c007a57cc20002e080448f000b64801a080024108003b9008871001008001e701527080082e03a000602873e000a808016eb167b1081600801d3f06d710803201a56400b21b7578044c08000e909aa90800a08001fd02946c80c8b13ae4001c0800b1b72e8a4804e81b5f8005c081510f002a80803c0805675009358800a08088370021fc801469a56400f41b40d4005008006d90028ac80060801aa700089880a8080a5d300069880100814485002568805008011e7004eb88076cf25d4004e080002b08003a90b1c610422080004907dd2c82e80801db316e454802e366db0003c080092504c008803c08004a3c65040800608000e9016af480420c1110000c0e65f800da08004458b6ec480be08000470800151044779000c0801bef001890801a,
  0x2d0b08000a6183e40098081064006c08003a11bc9dc8030080d39300053c8004098d1fb00000c80420d020000184894b00024702b28006205e3ac0010081018900042c80540823bc1000084801e080014b04dc40804a065b3400a6085b957000060803c080017b15d878803c23b65000780801cf90a0800801a080a111004c1c807c080025f758b5c800e080411505cae8803431f17000127564a4004201f6680024053ee0003808000670800185071a7100162bc2fc00620d3400004602036401046bd3d400c00cb99c01742cb3b4002208022390032408060207c00002c8e9ca802e80412e8002aa99f3c000a080042d0235b080d208039a7000f6c803caea914002406b10c0008096b2400280806ae700d20c801a080a44d00069880a604dd3c008a693a08004a0810f1b0003148088020bec0020,
  0x827bbd0001a8801c0800a579ed5d0800c081ff99000288801e080980b003d148054080052f0473f4801a0807b1d0018a0800608562490001f4801e026d6800de07f63c0070080357b001c7480fe08003a9006ec081c208001eb080070900b49505165061d00012144034002202e84800ba08061c9001a948048080507700adac800c08120d700078c80420804e850223388002080285b005f8c809a080088301af7080142d5b28005ec9e9dc00060800335012ba080a4083543b0000b88016081755d0000b480b6068800004c08004e1015438805c435850004e0801c2d000b8c80060a075ed000008803a01ed14000c0883339000024802c0805df100194c805a08000a3159ef08042138ff4039c080167500a23483ba0804e2b005ec0801c228378000809e9ab7000008804c0a896000120800751035664802a025d880018bda42800860c5e34002a124a38001c080cb99006a2080624c11d4002a,
  0x800c251caca0802c73b328014848c46800aa08bf3c0076080010d016788807ab48b6c06d8104b6c00220960e250000308018031fe00008080136d00cfd0800acbfc640014080229d002d8c800408155f30001ec806c080c9d9001254801a08009f700914080341d1d98002c436180005856d45000440f6068010e080051b3095bc8040080028d05facc80540800e5900504c802a1bee50000c081003f001098803008002950fc468800e496a5c0040080049306d2fc80560803857000b5080240b66480126091988100004480d819076c0066080801500256080340716b800245a4dd00030080022d01cb3080ae08038d50027cc80480a2ccc020c0387ec012402810401680800cb502ad148192116b50000c080003b25f128802604802c0064142014001408078850024ec8046080009708007370236710026080038b00724c800a08000b558a43080a4,
  0x1da780036080236304818c80141ff28c00602ca424001608000d3030048804a080220f0006ac806c038624007044817c002c0800955001a0c80360622b8005808000b5449c8880ae093edc00140800ae5003c04809c1a917c000412ba54000608096fd000258800e25e4f40030023e3c00880a9ef4300000c802a0823135000078800808004fd0051388040a54f9800026a13d40036080bc6f000188800c08025d9006fe0811a08002f904e24482aa0844401000048818e080016708003d702ecc500240f6334038e033918005608020270d5b1480100428c4003638fee00054080033b06f378800e02661400a67ab71000200802b6d002530802808000c1080018502b98100624167440090080035f161c84801c0719940012080011b07e2408006470bd400381289140090023804000409d826700000c802a08013670066a880840800a8b002c408030,
  0x80004336b7e88060a37bb80040625398001a08fc281000014802a0939a53000020807e1d36cc008807671c0026197ee800de0802345020dc480060800943002a8080d208d703b00006480401b5b2c00a80db4a401020801b410036d880260f991c00160800dbd037f508030201f30003216f0640066080001708000253e35010052081ecaf0004148060082ecb500008483847c6ac402e8080013700d56c800232ca40004c08003cb284ad8803c080005908000ad2580f1000e01cde4003a08022db13d8e0800808004453fd090801e08012b50013c48012080beb70001f0800c080f8f9005cf8803608060f5001e7480a6080051501fc20805008003130fd8408028080137b008f7080023e019400b40c0b14004208001af08003f102920100c008010f10a5c80800408033d300073880060800f2561e84c800e08f15000460800ce30104ac803226e660001008002dd116ac0807a0230740364080503f00030c840e,
  0x80014b9e4c00806c04ada8001e0800925034bfc8026080010d0c4e2080780800dcd0be99080d6082225500077481460592e80132024de400540801ab100a8dc803608c600003a080364d04c11c80e4173a3c018c0329f4009201f9780082080f529001cd480c8080083300e4d480a20800f0d08c15080280805afd01a0a080a8638df0001e08017bf00120c800e0802c2f0707a88010080032b2f0f5880181dd6a800080aa8d8006aac33ec009c08003350095dc804e08004eb650d9082b208057610308ac80380464b4000429784c00320425300052095b89700000c80380800f470eaa24809a0b10180026192d54001c02100c005c2c014c0006085c5330002e0806a0820ce3001404801a0807b710020f8800c1f87c0001e01fb7c007808a75e100004c800a036180006608056d50132b48086089d12d00003882144585800018160f5001f4,
  0x8012c100606c803e204830017a3785e400463e6af0000c0809127000f18803c081b433001560802608004bd0139cc80820802f4d0055b080422dd2cc008408027ef042cfc800e080017f00adf8800a5d057c002407092c00180800185011064803208098b10006c88022080047f00c9e480360800685002da880807f23f800de0d75fc00a2b9975800220808233004284801808004a9008e148012c8a0f000680809f910017e080a80800595002810824c7b270803ae082503900032c800a08057e5005148800209233c005808015bb025e84809c0712bc001e030ea00036021e7c003008005f300297c806608059ff00b08880422a008400060800fbb004ff880380802cad00a078801e0802443028e4c8016080c937005ca080f008002870246c080d2093e1c00141d588c00165eccc8002c08009eb00a8d08028080096b0700e08056080006b0365548010080251908b3bc802a,
  0x19ef700148080cc91000f60806008000c13a19a0801e0f513c000c182bbc001e0805f2700e970803c0cebf800b408000ef01aa908050080613900cdf080180ae620000a080b7a9000234801a080007103b678801c08002f501a6a0802008007d3a3192080400aa5e00080bdcbe00076080b215000744806212ca10002a08002bd02e0548022085f3800860800e17023a4c80f4080049d329634833e8f598800d008000470800191803ce9000e9f73f4001e072490005439297800a6080ed8b001fd4803c0804f2d0370a4807e56fce800260cb39c00b8089f640128080065b0075dc8064080007f04019480323a2350001e0801279002a648078080399b007504800402e5e400960802285002070805008011f512b7d082ec0f86880048080015b08002570498a900060a485c001aa24e98006408001b129232080144e1b8801da020e3c01261e0aa80046,
  0x5ce380014020860007237ebd4001c080295d00300c800c0801ca500c1bc805a035dd8002a1aad8c002664c2e8009608034d3016dbc801003bd8400b4034a7c0098080ffa700071c83520aa73001ce0804be900054c821c080387d0189b4800205fd5800600804cfd008818801808000e502675880180a2c4ed000008804c139ec000606ebe0000fe0cc21a500000480100800e87001734803e0a132c3000008804e092cfc001c0800d4f0059ac800e084fb800344ee370009e5a8abc00280d4c1c005c08021a10019cc80122b14b8001089b5d800480425b8000e702f6400be080f5b7000720804a0800265026b04800c0800313006874801e08011d7000de8803a0801625010494814c08002cf1eed1c809008027a7036ab4805401acbc03c60709e80028080266f00850880f8080019108002e3009459004e080419300b11c805e75618000c8,
  0x4b578003608004cfc7a6d4807607e4b001100348d001de689d3c001442c01c00ee081adc10000f081fe038bbc011603291801ec11ea9000be04aa24000e0805cdd009698802804f458002408008712396a0801208010bb09d77c804208003354b2ad8801a08193e1000514801c0805a5b00045c80c80800773013e648006080015b6d96d0800405e638000208001510eafec8030080645d00dcf4807e024da8007c0800eb90409b08018082ffe70000608006370efc00680800c6102bb34825608002cf005e3880260206bc038a0804ce70003c8836c081770d000be0800c0805441006c28801c2926b00036856494000e080149903bff8800c08037ab009b508018104d40002408390950001b8804698826c00180712ec00300805c2f014274804208018c7000978803c26ec20007e02d6e400080a2d6c0064085b4dd000144803208004cd007f288010,
  0x800409009ae0802a0800e5d02fae4806c85209c000208016b5002170805408002c508002ef038949022008903010000d880c838eb98000a12477c036008000e3033b7c803e080d27f0022b8804008028c1003708801a081715300221c804019991400140800abd0ff7c4802a08051350015b8804803d258001c0800a3900eb50801494a1880012080b13100458c80340801faf0f1f2c80142d8bc4009a026460000e5a5b1c005201f0e0000e01a29c006c08071fb01030c81fc01c5fc01da02958000901009200414080075100898880da779944005a06d7900004072918001275d32c005ace1cf0000264e0dc0004080011b00e58c8024037e6c0014081621700020c804e0239a800120c4e1400040809ca3009d748024080024b078b048018081b14f00036c80140805e1b000a248060046ec400de0a6091d00001080780807d450006a0806c,
  0x101a9c020a080247d0016088012080098f41dabc800604048800500800acf0055a88064080cc19000120805a08008711e4a7c80080990a4002a080285b006ad8801e080033b0304fc8004080259300a4348002080413f046f00802208787c001a58e8c80028080328d046578806213669c000c0801567001ff48058080edd90023ac805c101d64002208014e704b090802416be58000208006470068cc800c0c2daef000004801e08100e1004310804e938c24019c02190c06da0b45eed000008802a6a97e400180838a9100056c800425d91c001e227ac0001408040a902c228801eb240b400d6080142f0099f0806c0801381003048801e08008bf08604c80260800f43006e90807e20bbdc001c0dfeb400080801d3901b364801e1c4990001c02ec38003c08004690034e0802a0801da51b2e5c80f844061400420380c80040425418002abcc8d40012,
  0x80210d029f90803a080f58d0003b4800206d858001e42106c002a080a331001a38808401cbe00046080151100264c80440b106400a8080160f1880e4801e0804d33002f80802261958400540800b57576c9c809c08007cd005c7c8012083911f000228809e03c0dc0028197094006803e30c020404ca2c001208f9421000010802e0803e57000abc80240800347004524817c080079f005104844a080426103b18080f4080003d0e89f8800c26b980002604b194001c080109103069c807203da5800060800b8d1470e4803c022074004a080033511d4008004080f107003ac8806e08009fd0084dc8028663edc000e469ed00052316854002c08012df01498c803c080028100862c801007b8ac000808013d5000fa4800a1977780012024cfc000e080062301247880760800a6f003fe4801a0813c69000218805e08006d9004b24816a08441190002c8816ebc717c0490,
  0x118dac001208005fb00dc388060081b475000408802408002f90779708020082fb1f00007080100c7ef0003638f19c00260ba158009415993000a40dd788026a023ce40064080006720565c8008080357d044014801e08010910277c0800c2fa1480028080069d098148806c080090525410081763298ac008e0800653002c28806c080050b031b608056080134905f9a4800408009f70088448006086c6f700006080744b5408009a080025700761481220800355240700808e08000a704c644800c0813ea100060c80240804091059ba48032080080f08008dd0025a100840273f800300803c7103b228800c5587a0004e4e197c00060f870800dc8559c001c817b650001239f09c00a410638401ae16e138044008031c7011a08801804b968001c08007d3355e0080620579f4009a0ea1f8004e080122907e9e480260800d03061ee0800a08017c9006324806e,
  0x2efb4028c7a35a402f404f2cc0054080024b01314c801a059a10000c02a218005808001850371b880302c1cd8001a26162c0012083d19b000070802e09410bf00000c800e081825d000098808a0910b4003608ae38b000038803c0810777001060816605792401c209e910002a23a0e4000e160ae000340800e0903a5488008080c4cf00045880540e228000420c248c00360a48f0001c0801bf7025c388008081123700492880d8038618001e02a9bc042a10000a708716880120287dc00600803a3100426c8006080003d080009716c1290002238924007808000d311327c804c02fab4000c42b274003c02394c006e08006f70433a080480800dc7023bd0808a080247f06700c8012198a78002e6acc2c003205e138003c0807ba90022a080a808019db0022d08024087b08000c0800fa3026ed0837208deeff00002c8058,
  0x8047c300e6fc808e0d4148000e40dbf400360800d01001190801808001bb010c40807e080336b00cf7482040b76f400a826443c01fe0801079006e30833c102cc80144c0d2b0001008004eb003cf0800c0800bb9012948801e0800a2105538c803c08002c51f860c8012080076d005fa0800e0843cfd0004e4808208018d7002f40807e8537ac000ca702d400329f0c08002808f97c9000018804e0801a6b1133ac800c080220f0011c4801205e56000123a84bc002a08000f10152e88032292264001c73181400060800101569100801a01f32400640801bd901cfd480a20fc840003e080138b000fc480640b436c001a08000ad01c048806408012fd01ba8080c2036674009c025954010608008591c3818805008094090009c88028080570701e1f8808c08090df004db0807605c4540066031d28005008054eb000868803a130c2c002a080602300b5508032,
  0x800f4700a0888094b4b130003c05d7c8000c08010a54403a0806008002950ac020800e080015d01abcc80280835ab500009c8050080a4d5006994801608093550048d8803c51e7900044082147f0000f88096082035700061c810e080ee190001a08192080024b00b85480e40f572c01d8b10dbc00680c99f40160023d0c00da080017500ce8080100806e9500b2e0806e080129701826c80060802ee700c418800c08000f102c8608088080013708005b301c2310036071814000c08000a7027b0480240800955102084800c0800b1b01cb6c8020380e8400900df834009a064ff800922459fc00dc0803acd02daec80fe8d1f00006408284b7000648842608042730324e480ea052b78003e0800709003d7c801c528804001a02f8d0001e08004c707c1e4806c0def340006080026b485cf080c408071cb005e68804e0801e8f01b924804e0800841d43730806c01d1d8002a08054e900030c8008,
  0x441db4002a173090006c2141c8003608053f50032a480520800a21001d5880a8b2c5a8004e6f1e5400660800599009a5080261027b4000a03b010006e1e1b1c00a816e8cc03c6126118031001b708007a08000a308001f302074d0054080071f0210f480300806371007064806001ee440046080017f00c630803804b6a000101a4b4000020ec344013e080023300c940800a081c343000474800805bebc0010b78c4c00180800bc3009cfc802404cac40030081563d0008948008080006703cdac80040801b73001014803008002f51924bc80780801c8b0c1dc4801e08000ad080064d03900100780eab7001880800a8b230c0081800802d07020f0081900801ab901a2e081dc5c4278007208073bd00073c81740801e950019dc80fa080006b033c4880182f6aa800ae02a99c001a0800e8700de9880100800985041118800c080736100bd90808061f210000c,
  0xbcf6e400460808293000510802608044ab00c25c800a08001bb01341080240954d8003608011d70085ec80c6080009708002dd0a27b100020800d0f00d07c801608006b900ad408006080230908334c803c0c8eec00180876afb000024802408001fd149754800c0581940024049be4005a08007cd726990802c080aac9004a9880e20891e130000cc8086087b73f00015880100803a2b0265f880240808d790118208026080161b00cc14803a02d960000e080232f0026a4807608120a9000978802408edd0003809bae00022081a501000d4480920801d39001bb88010080201b0191b8802c0805815003dc0801c0dbaf8012c0800d4f0036f0801202d8ac006214b5580442022ecc014c081bc7300044c804617d360002c2e5d4801b408001072fefe0801e307f140008080396b0739f48018087525f000124800a0376b0001e080116f00a4f480325d137000b408017272714488010080fabd0006a88032,
  0x80048100d35c80560805bc90091f08012085e7a1000044801e0800233027a90802a1ba8dc00160800cb90049b080260cd154003634ff88012624aae4000408023830073a4807a080024b00793080b40844a800220800d81001704800c38924400320807e61000b18802a24ac7c004c23f48401820357b80078085ff8f000098845caac530000a0801cb500470480180801acf060da4801205bae8018e643bc400e40820179000bbc800a0802fed003150806008000492af570801e08013bb25512c801a09c680005208045770112bc803203f87800340800727b05a7080120ea48c002a9e0c88000608006d900be8c802a08297a30002e8800c022860005a08055b700339c8018427e54002c08009c76aeeb480060801d89007088803c0800053080006b1013610016b6ac9c003008171b900009c80562b391801d4080074f005a80831893d31000100800445006270804a,
  0x1c8878001e082f54f0002848028080d4dd0028d480780805ba301662c800808178e70005cc82e6080067f50f9a082600802d4900af6082c8367230007801d820000608001cd00daac802a080877f001c80808a08014a101647c800c2ab424001e027ca8006c080112d007440809e023e7c004203bc80001044a66000020802ce3000574800a080127300d6f8802013f5080028bd55f8001a08018a70252c4801608002d70199c88008080072708fe5880b465c7a0000438dfa8000e0801e010010dc80c00809113000244805478c8d4001e08000e30c434880ee1229dc012818cfdc028e6429d0030a085c8c900003c80440800305093c2c80881de77c000e10f358000c08000d306031080520565ec00300811aef00099c80860808b0700e7a0800661cf4c001610b43800f2042c44001013a6dc006e080bb09009178801c08011fb008c7080ba,
  0x4d8980018080a6f7003738802a0801a17000ce4800820e31c004032249400560c10b80136080d0c00680800abd00485c808e081ea00554080562f027058800c080bd9b0006e080be19599c000e03650800100800043040c68800801c718006608005992c086c800a63f498002a029eec0006066e58000c679f8000200860f7f0001c0805801dd30000808027190068808048080013d02cfb080c612cddc005208000c55256c08014080325d02e798800a0825f0700012c801e080023b007a5880308f683800320802e250010fc8084a5eac400160f9ed0009608007f706308480a86fabe400c80805cd700332c80d208005fb07e860803408000832ca9d8810a07facc007208000fb02cd40805808007d3004dd0801808017331f6fe0807808001cd09f2108038080191b00dc00805a0800ad90065cc801c9ccd4400a20802eb101329080141efa280018,
  0x3d60bc0036080008905ed10815008002bd0a0b90840808001af012000801208035bd0762b48002063e78000608026c3079d3c801e15c650005a08864b900005c801008d331300002480181fd21400380808321000e6c801e0909e000c6081193300019480d02372c4003012ca74000608347170004688026080028102e3cc806a04d568005058d3c8002e096d74000e080028702b190801608014212ba304804408006f10579d480600800a2100f31481f21994f8004e099385f00001480de080b14d00a2e0804e080221b006a04856408004d503a0fc8028081cc9d0013ec806c0801e25000d2c80320807be90034f080280801dd71a2ce080020800e1700f35c8030081f9b10001fc802205e33800920801ec70d6b04800a072840001802c550004e080769f00030c805408001a351f83482248e89d400167f8d08004208018d7000a1480080800c078f90d4800a080025f008f10804a08021950009648052,
  0x51ad4001e95e59000303b1b100024c84eb8001e0717e400cc08016f911cf1c80240801511001254801e080b6290054f0806808000b3080040704e621001608071db010d04801434325c004002ce140020084319f00015480b81544f4009e080d6610051a0806a0803d7300734480cc0800335006b64812208001cd774ad0807002e05000366c02ac00249f4a0400428dde48000c0801223166f808020d49140001e085ee7700013c808208001fd624c008158477f50011225ab2c003e0287b0006c07233802ce684ad400e608116170005f0804e02743c0054084aee10001648034082003900039c800e08016a9061ee8800a3fbafc004a0800d550b0c00800608252df000ae4801801ad94020408019fd00d72480341129d4008406aca4000c13e42c007477ffec00b8080022d182364801a4ee19800280801df9029298801e,
  0x8022850c7cc881920801597093e7c824208004c7003a4082c808103a30020d08012b114ac00060800175031f808032084f14002410005400282a20c400540800409003f3c8062080aba7001f5880160349ec00540274ec001a7db510000a0801f850010d4803208085a9007f78804e1710d4008e08006cd004aa080ce0800b0300157c803608bb38000608001bb03b68c806427beec002a3b379000a822aa60003e080154311570c804c08006235cfebc80c207fb5804260cf374002208173710000d88006082077d0006b48056080755f00848080cc075d180004a968600024142128000e0801b9d0062cc80160827d0004e080058f05c0348066080064720f7d8804acef984003a08013432542e0811687b32402646d62dc003008009eb011d14808208002ab92d76880080800ad9004408805e28be9400080816aff0019dc80220800859087fa8801e,
  0xb0efe0000c080040f068718806c080a057003090802a08003550049d48020081a4dd0009d4819008017410010748288930e0400620802149000c88803c080021d089f90800408008510113e8800208290ad000d7c801208c21c50000408060080065309fe80802a02515c000c0800a3903bcfc80c40804e35000684800c08000e54a4c3c8008334624000c0800a97029464808e080112708f1f080b60b8bbc00d0080317f001b0c83120c7500003608002a10092c480380801ecb0deb3c800a0d527000680800b510202c080240ed35800040800b6500ecd0808008114d300113080c04fe3d001f0081bddf00123080ec0321f8001e04d98c001c0809043002c7c8008080250706be7c8030038e0400040800c5b0d092c80aa081d7bb0000f8805823386800020839b090003c480280800c2f003e64800208013070a817080400800e9b002310805c08012cd1344088004d6d91000564bfc1c0072428d20025c,
  0x15057c000e08006790024e8807612207c00aa1d6c7805100801b910053c88034081023b0000f08080080074f77495082b608166a300041480140800af30014fc802a08007450027c8806408023f90007e0801208024d700c78c80061127d00020081222f000af080580803c17000480802408304510000d8808008001b70800241008b5900120805f7700611c804620bea8002608de7bb00001c800c5f9d44000408019450a6fbc8042080570b00061880200393f800244e899000be080655300180c80a408126a70007fc808808006d900cec480d808039830050c485ae080028300e77080060801f7500205c803c14fbfc0006080c2ff000aa080660804be5006fd4800607b9e8000408020b1001140801216ec0c003208018c700d778808a080c17b00298c8070080c92f00030c80085825cc003c080390100c3bc80ca4aaa38006608308b100033c800c0b1804001839dbe4000c080032b080067f00738d00326dbb18001c,
  0x27a94000a0c3318007a04d74c000a080035b080038b01c20100440ad63e300000880ea1a84cc003c0cf3d4001608002c5041700800e173a14001e14da28001ea84934000c0303a4012c080bd35000424804e08001152204e08114080bfd5000b3880ea146a1400220ba96000bc0946b69000028800a08712ab0001a480fe0aaa2cd00000884ea0800035080008909d0750056081c3930000b8806408001e70461d080140829bc9000998800a028d9400140800ef9002d74801003c11400140814033000ea480186d5ab4002a082820007c0238f800503ad6c8006a08001c131680c801e2ee528001408001070800281016f310022080689900663c8018981b940006080035f08009430054910008163cc00060087f0ab0001008010083f9730002a0812c0643f80014080cfc500016080cc09c908002e7545e4003c08004eb3782c48030033c24001a080244d0556a08016,
  0x19eb80072097bf6900001c8004228eac00300800cf707c0ec803c080586f007e5480440803ca70004cc80dedda9a0012c08052730078c8806431c2c0001e029acc00680a0d3c0010080099b5b442480440283b40154080110b2a0924817c0800751ca17ec827c0822e83000b9c800608004d516e74880a80815d2b002d88802e026ba400268adeb0001c086c26f000168802a09d734006604c9f800600a3818003e01f5d4001607cb30004e05c0ac00202409d401842e9d7c010240981800020fa624004208254f300074080ac08006d900ecb880080805e2d000b98809a380bec001406671c002e0800e4b004da084323ee5840030080037102afe4805c083044003013d864001e08007d3101eb88048080232f00b9d880520800241015e1c80268374e8004c08004cf047850800cbf6d78002025fc78007e,
  0x80d2610001c0802217a384001a0805ddd00795880280800409004d88800e5fba44009a08006fd082c38800c080045536c2d0805403d7b8001a08003df02e444831e0800b3f00d3a881c01f867800026c00940030029dc4001205e630000403b2f80012066e04006c08024fb00df74808c468014011a0808af50003208174117788007e08001a33d5e0c811a08005b301cb88803008060f5001be880a00800e710023e8801808011390025c8800609675c0006080025f006de0804208006f7283d7c805a02041800e0080dc6f0035d880180801c4516323880b80802fb30361f88006adb104001408009890d0ce4801008001d3068304809c080406100567c80f2062be803c01babb8000a7fdacc00300818905000d5c801241400000209347c0001c23c3580126080023b08002870099e5001e08000d3080038f021f01006008000a703d5c080c20802eb70007cc8012503f980018,
  0x8081530007bc801201ba2000240c5fb800302a92880084033930004a08045550003448018080112d00b60c80161e0300006c1a08f8002608006555ba20c806448ab0c005407cb5402187fff94037811bbdc009c083699500043480065fbe2800780802195097e2880580d0788006008001af13b5e880c220b52c002a67d270008a080045d17214480ac0800d1f009bdc800c0806e33000e34801e080009d080012508bb31001a0da24c00047a499c00120801cf9001b30803e08006490d5c4c80821544700062080015d9275d480640801cc9001cd480ea0452700144080096b06bb38801a080031d02c8cc80b20b727000a80800b9b0088e082fc01d608000a132fb400301076dc009852bd9c005407eca4007208328803160806da50024e480de0a803000420803e23001284801409fc8d9000014805a13a6f00018,
  0x80094f002ca0803008002ef0774c0801208006832aaa648038079fc400580807a6500525c8038253bec0028709e24002c0800c0b7c95a480a0071b44001a0809635003af0800c7f19a8006635fefc0006093500001e0349340036084844b0004a880106f0d68002a04c98c00b6033808006408010c1000d508002080271903b84c805a0800f7f0087f880223276e4008c0df45c007209a018002a052a2406721e2680006c056548003a080d19900189c805a08001eb00f780805a080199319aeec803e08007cf11bb508016640074001a080c8ed0034d080161a37b400240c8f34000610000491164f0801a084454003a0800b230028f8805c08002f5004f10801c0805047036af8803c0801ca5113160802c08f94800160804fbb02a714801a2f24480066080098547d20c802a08727d9000188807687888c004207db98002a,
  0x5d87a4003a03a5c0006c083b61b000048800e9897dc003c0807dcb0002d4805808001018a2514801408010a521514c801c09e33df00000c800c080051100af8c804a080e903003628803608131570034048066d916600018080064d073fd0802e0800e090c9234805c080137b002ac4887a0803f910122b8801e0803bc30298d4808008032f900922c800a21e0580002c744ac00160857d5100010880122adc2c005a09d7d000060801c8b0026c4802a082f50008608007f707b7fc809008013d9001a4480180801f1b000824800c080c3c70002cc801804be2c0004036c3c004e084a429000078805a0802c3900201c803684ebc8001a081edfd0010f4800a021fc00012080023332789480665e7e5000867bf484018a0800d3f0eea10816a1ed91c003a0b42e8005408131e7000540801e080a40f004044803c5f83d400300805dfd0007bc80f20805399011ae881d82aacf8033c,
  0x8028bd00e894806c96bccc009a08002b3012f00809e08087bb0003ac800436d1dc00f6053430005408002f974125880546e7480001a21521c007c3a6494015810f6dc01ae08313750001f8803e914df4013c0800d813b14ec818e082890d000a8880a6080081504e92481160800d214f3dc0800a12b4e4003c080dd89000234800208dfa87000010803056d110007e061964005e065e08003e0b8f3c002223044800b404f8f0009608263b9000504802a057f30008007c7f000420ba3dc005e0929acf000030800c72f0d8005c0817dfb000920804836fad001a208008f90210cc86060800295080058100888101140bd858001e0800dfd22787480023122c8000612b174002848e55c000208618e30001b880360802a2f019d74807e7768700078080046309812081200959845000020802e08006f711c54480064403b80002,
  0x180001f13426880260806c67003b2480300cfc64007080c67c001e080238f003c00804884165000440cbf48007c08069c10076b080d20a7b9db00000c804e088800d000090801e0807525008f1c80060805713001128800c2d98d0006e5239c4003a080025701560080360376ec00060803703000b58800608215210001bc803608002830327f0801808003d7039de08060080035b0d3560823a33de3c0038b57bfc0004086d1c90000cc80320803a510017908006080d73f000f04801c080017b02d33c800808496190000dc80280bf9dc001e090e7000122fe40400c008006b900864c808c06f964048a1369e000e6a7fc6c0070080074b002fc480061c1718003c080006d080025902d871009608004c700a0148002080b735000340801e0800b8d0043b48052080006b026a60802c08002dd173ff8801e15a94c00ac147fe40066021fa8014608017bf012574800c01e1f4003c,
  0xd6eb4000624bee000020c2b24002a6cf44800d2081ed6d000d9c802402a9f40012080170f0f0ff880181e897800340803d330004e0807282806c00c208008a50deab880ca080035b00447c80080808c9f004e2c8016036918004208017a5003cb480141cc67c00843899d4000609e42fd00000880223d785c00140800fd10031f4801e080b9dd004f40805a080022300b4bc80062e07000066080202d00170c803008334b100005c80160800e4b00b388800808000971a96d88042080b62f00074c80460852ba3000108801808167ef0000d8822a0801a8900ffd4822208000ad023540800408001850ce77880140a04a0300001080300800db727e1b081f208002390085e483a2080108700e6988088081286b000b88801a08117ef004cf48004081c58300059480440813a5900083c8028080035f007434800803dbbc003a2bbc6000180927300042559d3400361695c0002608003292599dc8016,
  0x802fe70095bc807e081fd3b00007080d66c417c00140800595151a8c801602dc30003e0800e4b00833c803a08009430db7e08054a25388001248327c004e08029ed00ac08800e0801f91000ea4803c0818c9b000d3c807608010f3216f4880600509b800b616178c00ca0803f4101225881743a7df003da0801de1076b7480580800377033dd48018d2b40c0006088525b000030800e0813823001f24802a0802c87000940808a0801ebb0069c4801e09df3f900001080820b8fa400263d306000120806695001eac80880800b8d0077f4800e01fc90001e03d24c0024024fec001c038c040048080850900323481dc073a1400580a37a1f00000c8072926bc80150080475d0005b882d008000bf013068801e08010c14a21c4801a08aa91d000068803c08006f7141a10815cae7048002a31d36c00900809c2f0013f4806a080b609004230806808025cd0560c08028080087101e0908042,
  0x844ced000048802408000890d794080367e8a8400122adb9000b408003a100bb08804408006ad1078c0803608007c30132ec8024484c04001002499c00260801e4f00892080885376f001400e38d001c208005d5003e14860608003f5014c80800c08001a34ebac8803c0800599de23f08048114ca000184e7990009a1e603c002a0401b8001208002230f1134801e0803daf0221b88024080006d080a0080062f30ac002413ab1400a80988ec0006080832900033080180dae20000251c2b4003a74fe68000e0aa64400280691d4006e081ab8b000260804e29642c002220118000180749d000480801d690c9cc0801e08129070002948066d304e800a23dc4ac0524603484012c1091cc008408004550435ec8094874074003e0232b8005a826afc000c020524002e180000d2dd20080da,
  0x843307000088806408297d10005d0800c10e048001e08224f5000234801406a78c00b80bf8140024080263b0045e4800610f590003e03de44002403977c00ca080cabb00016880840800cfb001fb080800abc70067008002f9080076d00867100980803afd015e00807c29e99800720800259008394803e081c6df0003e880040800d690275a0800623feec002a594e400026080457f0339dc8048081b4150009bc8012100040008408053810043488034080e81b0013508078081443b0017a0801408000e908000ef013ef90004081b1cd0016b0806608010a338c64c802c0822f49000c4c800408000c708003fb02250d001a08c350005a08026810013f4805e0953a00084080006508000e50470b90048081a5930000a8800201bf7c004608005031403b8801a0bb68403280a0d4c0476097fb8007208000df08001a501837500220842407000060803e0a25f6b00001480360a70d8001c0800329181b0080087e74300034,
  0x39fe0005a080028702998480180800b8d04390c802808003ad0040d480d404c2d4007601ea6800f220b4bc03ea080cb3b002ba08276080a355008e9c805a088562d00008081d235fb2c001818000113ee92cc0500800745addb84803a0f232800504b2558003401c53000080c3c8000043dc21800321f40ec000407b93c000c0766ec00680804ee90193f4807c080072705febc80960b9100002008002f900e2408046088ad2b00003c811a0b340001ca08177df000adc8576080027701a780802a0b926c000c0805c4700e35c805204017000560825cd90006f480280814cc90000b4801e082d74f0000788030026a180050087de750001888066080ecbf000cbc80160800f4f465840800c0fee3800720800c5f148134803c08040a9002b2c800208008ef04f26880360c68e4009a45b268000e04ff0c0058b1501c00860802173016570806c,
  0x1486e00104080276d02a51880360843c1b000094809a795618004e080af7f0005dc82d06ffa2c04da3f4128001e080009501b8048038567574000a1be448001e196434001401ffe40006072968002408017f3014690802808003010994808032081863d00049c80186863cc001219d8d800060838cad0000448036080be5b000310808a1105e40036414770007e080063d00a58c802208059e90005108032037814001808034c9006cec80160800ce34ba5f08002330b54000a2b0c380062080ba0d0006a4819c08005c90303b4814c414f6402ec080031d080076d0049ed03c20d134800240800e17002080804008001150c9000802601c4b4002e01e5b8000208184df0002e480041f1a3c00240800bfb002e2c80140800b6f00a85c8012d1361800460808a7700ce64804a01cfa80028081df99000108802a02004c001a08004550a49c08090,
  0x5921c800183ae2c80010593fe8002c0800377007dc0804608672e3000084804461fae4002a2cb738001e07f84c000a03c378000208003050067c480060800e95001ec8803c0d0e80000401acb8002608b08d900001c8042a7cd2800460802173000bdc80720b890800320800fb307f45c80120823f1b000190804e11ca640046080006106cfd8800e08f3e40048080b791005d0480d0021abc008c080169300c94c833679ee1801b6080003b0d241c804c08645400320801a7b000950800a48aefc00020802239009a8880ac0805b4b00306080a808836930000f0803252bd04003429088c0024020f7c00480dd0040014751ffc00120801723001760803605d9ac0052330990007e080ca4b000744802a080010d01c440801e24bc64001208232000180800101080029301f411009c08007d301b198808a0801145004b248042,
  0x809ba1004b80800a080013d0474e4801a081a9510005f8801008004fd004b788068081e4a300027880460812445003f6c801208061b50008b885b408001bb01913081840825c1300007881526a4a4c00781d847400340e883c006c080121d001adc800c142ecc0008080135700167c803644434000580805c770046508018080227500c360802c0818cb9001318801e07e1cc0016080028700aaa080261990cc00480d6a9c001c55f86c00240a926c003c08001c102e6d4803c08003fd079434801208002d701be108032080336b003b1480660821800096080a5dd0007dc8010080519700290480447410640100097fec0008080041b0050a481b62596d006940809025003eb8804e0e961c0014082a211000164803a027510003c080fbf3000168804a0800a97cc87ac801208003b920de20801017da800036080325905397c8014026884001e081668500107080100871bdf0001508014,
  0x29c558014a080335b000b0c81f80888fa300001c802208001070800167043321002608016d9001bbc800c85df3c000a0298f8005a02420400262e542800a813cf78001615ef6400540809a13002e8c8012080008308000a7203e21002408127d30023b88024080043f004530803802e220001c0771a8001e04f974003c0800a99273d748014989074001019b59400ba08001a31a3268804e080524b001764805a41c388006007693801ee0803497077aac84ba563418000208012b900427c80280800f2514a21c8032c7c5e0001893bd70000608008ad01f1448046080055703c8e880080804db101b548802a0801471003b9c801e09a718001808019b50061188022284814002c0822e7900098c8016080326f0015008030080050900f660801202b76400e60c44f000cc080dcd5000368801008105d900016880440d2590001e0802c35004c84802208000fb01e3f08038,
  0x8001bb00fdf880f00952e1b000018800c3910200014080164f2c1b688018393338009a02eecc00c2081d56700031081ce080c6b3001b7480120803c71000b508034080355102b998801e08039fb040bfc8078d7b0ec002608040a9001ed080160851d130000fc804477690c00461dc610000c95d8e8009c01bc6000bc090e08003408002ab0f96008002dcf25c004208077d5001348802a080483100521c84900a8144003e080b25b003db880120804ed100334c8004080045517a06c804e08121d50012c080200c2f800016093bf5900000c80961a49a8000632373c0002087ccd9000188800a01bd2c004e0805f5d001518800e0801f97000d1c8078080619100524c8136246ab001280feba002ee080017b2cd6ac80b2cfd560000c0805cc30008e88048080064901cb7880060800c2f0068dc806e14bcd0002e0800b7b058d1c806008001df019a6480080800b290103b4807e,
  0x41872c001c0580a40092081041b0022188096080006105953c800c080062b006f0480121267c0002a08000ad10ec1c80160801bd106ccc080020800ed50ff464801e0801a7d00f4008028127650001a0801093002594830608035c300187081da0800e5d0042d48064d1f42400360277f800d408016db004be080040800f5b03277880420468b4000e1b99b8000408006cd030ff080060800989703fbc80060803a670021d880500803eff0213c880fa05bd94008a08002654817d080d4039f8800240683800052432d14018e080458f000640801c0803cf1000d6880d80800107080014b00fa390008286af800160805171000c3c8096080013d024ff0804a04e6bc03a62a0e70001e08362330003cc8038080653f00037c801606a518001e35a624000e1dd6a000b80801733004ad0803808001b7009680810208000a30800373026c25000c0800a3d0017cc801008016eb00783c8008080048b007bec838e,
  0x4f727400500815af3000b84802e0800f4f20a8b8804e098053900000c801e044730004407ac3800184eea3800040802d4d00da10808c085628d0001d880100805c0b000c18801a0805f570009ec809a080009d01a0d082a6773fac002a041c700006a7fc4c004a0868e130000b080820f791400860813b6d001a208088105ed0028a02bea40148081cec7000264808a08000e9330798802c1e16000022080035505856c80d40800b110041b48046319cc80026080759700065c8018081dff500011c800c0202e400300873f4008a08000254e6880810c0802d1d01d8c88038ab62c8003608032b30487b480220800905285f18800c0800295007d1082e8080051510c8608246080081501af7c8212080ac4f000910807808004cf00334080120808357011a648070d3863c00260c6dd0002e1efcfc007e08142810002588012080116900d10480142941840022080052f003af88002,
  0x85a17f000050802207b234008a08005c9006228808414c5b0003c080006508003df05af19000808c1ed70000388066ae154c00060271f000d2083464004608004631476c0802008073c9011f008012377bac000c5656fc003a080122b0204908078080026511dd208186083340700012c821c544aac02a293f12800f608004b120f7ec805e857a3000a42337b8003cb1835000640a9f68002408005f300ed60801810000471bec10800eb6563c0060081889f000f34805e0800f29011da8801408027c1000ef0801c080015b11311880c8180002f122d98802a746234000a0800fe93ecdc080020806d39004324801cccb6940060081f18d0000e4800e1dcb7802801637e805780800923003c68800c08073bd0002e08198082aa430000d0800c081c05500024880420801b83003df4800a08000f1080017f02cc41000213e044000c028034000acdf4d000300800d8b001f508006,
  0x2d207c0032080017f08001850e1e0100100800551798060800c6fbdd8000207994c002e080028708006cd00a1b9000c31b75000260800ad9076d2c80665447f8004208001b7009d3c8018676b7c004e0800a6f4607a8800408011ef008ee080cc035b68000e30ba34000c3c63dc006a0825aa50003c0800eb6500c00760800427151e7883f0080003d218928c1520808f710003ec817e080079f015018829403c870002c221b2800224600d4002abcb5600014080401b00cc38802208359b90001bc80380806b8900c6ac80182705140046080013d0ddb3880600800aed02c6288002688034001203b06000400cbbe0001ec1be7c004402db24024a5ad75802840806bbf00c340806008010392151808022080753b001884803e0800a6718adc08060064000006c03a498006a0561cc00360800623017cb880140802cb70034c080100411600038,
  0x80184301dfb0802808016b503da408018069e700030080064d0291f0805c0803e77000818802292097c005c082033300071c804608190630020d080840800a61008178802a08006f18a641480066953e8000c047550002a080610f00480c80060d5570008608005170207048010088a0400120809c67004140803630549c001e0a9bd8002a0801537047f4c80500800b3f21d65484960489a800180800ddb006fa8800c1c9bf000628234b4008a067d180048bc4f28006a07ade4009015036c006c0801e2b0014dc801e080006d0a8fc0802004ca00002a0801d3512c784810222b158010c08013270011d0806201d7ac000c08000e308004a3025d3d003c41a604005a0803e2f000de8800a46709401ce355d58005c0800a390b2760801202af3400305f9ccc00d08a120c051e08b87ab000040801008002e3080041b0070e1000e05bf340010,
  0x80363700e318807e0800e17009184801cb0d564006003315c009208018fd002ba0807e18608c01f8042c8c056a9dc6a001080868f4d0000b0805a0396140006061df0000a0803f5f024c0c8030083c40900018c801e0d28a00068265150001c08032b30099488008057388004008000ad0150a8801e080007108001fd19a25d0056080138b01aaa0800a08022630345b48006086f9350000c0800608003fb00387c801e0806a8d0037c8800c080119b20c0a080120801bf7044c648090703554003c09e6ac00420800b2901572080cc080092b5b5048805a09989d100000c801a0801343016ee0802808070ed01653080720800e210015b480ec08002b302b5348264080258d00443c82be02aaf0000a08005ad00447c803808002ab00bc0c800492e0d400302f1684003e0800e2778f38880c44de8600030080015d083a008006306834000604ee580018040518002c0cc7a00228,
  0x8865190000bc80420801bd70b5e4081000804a45033fc08344087488003c080015108007eb00d841000a0528b4005a357bb8004e0816a5100285c804a080095f0dfe6880f64d39140024059c14002208046450008d081080800fa30276c0806c0800593b79cd8808c2896f0003003a01000229a4874001e0800d010128d08020092c30005a080035f0c9d548012081aa7100024880940255300018080bd95001080800635ae940108582ffc002608002810800641006099005a02b39c000c08cd5e500001c80181940a400d22e43d8005a08099f10029b4827008001a500c60483e808045af024b7c80200800b990356cc80420800089023a50805e08000b508001390e15ad008a22668000481eb97000080801d09000860801208007dbb4364c800404d4b40018084e37900006c80480365c40012080010f080061f00e4f1001ac19eac001c1b9ccc001a037c70001e080014b00c1b4801e,
  0x8000c731e8908004080085301963880060224ac000c0a66ec000c38000035bd634c00e08180bb000290803408004930315d8803c081b0b9001ef080667353e400e4080ab73000294803295abc80022087e58700006c80620834cc30008b0804c0ea2e8038a0803f41011f4c802c08013190048f4803426ea1c00140802f7502770480128c4aa8003c430c400100080538101c8c0807408001df080059f00a7a9017208000c108002f5042aa5010e08013ed007ff880440801a35009710800c08019cf015c98801e1d3594002a080bac10004a8806a0b10cc00143c857c00220800d3f03e898800c0806c65006ff0808c082aa1500080880b408005958c723081080804a03003f40812609946400d008586b100003c808c08025d900b14480582ff03400ae048330010407dc480034080b105000240804e28d6f400480800509016c2c80301c341c002a0800ed50d40a080aaa8bce4003c58a08c00a8,
  0x7d718001e0800a1f001ee4800c086ba110000b480080a95dc001608007cf08e0f88002b5db240028081437b00077480560317a800340800da3001fe0804e083e033000414800608025730d20488050a8dad800880814f3b00052880720806695012864804e3257b8012808002cf276a4880ea080cc9b00066481b608024f704e458857004a45800348e92f0007e0800f0d01593c8048086a9330000248002081d405001820802808300310008d0801853a960001e2858f40042080045d0145208014923098000a02076c002c0803c1f00041c801601f0e0001e08072d900021c800c0830f41000084806c08003050800907006145003008005b3013cbc8006080154102cb68802c0804e4f001cd0800a0805a77008b2c802a0800ae50a2288807248fdec0014c5ae4400180801ea1001f3c8004c58a94000208007db02150080942fe7b800380801d75009f5881060801df5003e9481ac02f444002a,
  0x86d6f1000024813803c14402ae08023bf00485881ea082802b000474800e08026c9000788805808001610158e880bc204d6000ac08029a1006b88806c080001731bff08048080208900afe0804202d14400382c45b4003032974c001e0800e1700251080100809b2700081080140800371079d6880240800685c217408042080dc750002e4801834540c00780e00b4002802717400501714c40096679b80003c08003df0269188054081ec590009a08108080178d00d9f083548d9548000652fae4000a080032b0987d8801274ec7400241ad8340042080137b00223880d21a68140026081b27d000f988046d521fc029672f5b0006608060f501bf148010075834001412ae640006080035b31f430802e080019908004c100e0c5003c080033d5d2d848048080e34d00258c802608000ef041aa0816644b41c017608020b100fda883de08014591111b4804208019a90098188028,
  0xa2c424011804b00c001e3fa050011045edb000640800f07000fa880380801c0900791880a80800557029948804c08015650286b08056080154904b4c4801c0800e172735048006080004f080025907bf61001408060d9011d9880060b282c000a080003527cc488062be02ac004202057000a00810bbf000f30801e036864000e0564b801086d4e28001c3ccb700032065504000a080023b0147a8800c0809fb30067e081dc0816bb900017881f01fad780344778d0001e4080017f61c0c8808c0805a4d0019608004080b467001b48801409233b30000108046080038f65082c8054cb88fc0020245bb4004208001af069b18807608008dd00f024800e0802ac5097fd08034080009523ac188008080b807000a18804e0db31c00300800e210041548040080101f007674805601db100018080025f035d2080480825451000070801208024cb000ddc810c01cfd4009802878c0190,
  0xc5eb9c0026080151700262080120803dc101b8fc805e0221400024a51b7800740276b0005808009a301b660802a08011c30c317480a40858d8d0000448064080ed2f0053c4800208000fb52ba48803607a0240004081518d0004a4802008002bd0cdb2c80be080728f000348812256faa402ee083030d000488800a10a7fc004402ca04004008006fd47b0d4801a0803dab01f9a88016080b5870040748108080134906ed3c80f0256efc000611f0d0002a08003d10066fc800208016e500240881da04faa400de16b098003408086d1001b008030080064d06a0e080020a2674001c3310bc00840804bb300075c80060800f593b3d90804251bb8c00500800f310029248010083ba1300021c80540940b6100000c80146d8a84000608b7613000050800a065e14005a0801cb500b748808c080073700a370802212d65c00e09fac8400a0bd5e4402ca04f008015e,
  0x8091f100081c80367eb190001e2a85a40062083668f0001908030081234d0000d0806a080094f3275ac80320e6788003c080dc0d00020080c42ce5480170080003508000952ea4e900520585fc000c08006f711205c8014080044315c1ac8094a6aa54001e0fab900002080b4130006ac80960802527005de081b60800f5900698c809602d578000408022f700dc80803808c690002a05f14c00340af6d40078029994027008179830018848054080028d06d284805608f0900010085dba500009080260806f8f004db4801008017e900fcfc8006080135d004ae88024042090002c1535c8000434335000360800db724b2bc806e53fe1800c00800eb90019d880306f6de800420803085002c14810e0b223a90000088658080082903bdd880061e6744007ad9e7480034080d513002af08060080008905e170802a081ade30004ec801828bc3c0006086c40002a,
  0x8608d00082080393d003a5c80620b68a800408dcdc80002323d3400040869e3b0000848014321b5c0028080e10100123c80020800b930082008012109fc4006001fa8400600802b6d03ba7480820807075001338828e6a25f4000e08001612a0920800c086ba7f00002880400801885003018805a135e940134080092300802c800692902000b8d2bfd0001408035410015f88030080a4ad000758804608025e10483b4852205b818000638aaa4000c09f59d100000c801e180000b080004998b849009208000df2e3e8c804829ae14000c070cb40006080020b02aaa08006080215f0f297480100800c11110d3c800853e74400a2081fc99000460801e0cab5c00342d501c0020080092f01f594801007f38c001e080aced0001e0804a06d354005408033cb0006bc81a808002c500a65c8332080c12b0009b0819c4a95f8000208a348300001c802808021fb086bd48054,
  0x80153d086cb8804e060534002003172c000c36119c00b225c830003e4843f4009c124d24000a080021d036e288024036e40001e0803e8100cc3c8068085acd700004480a6080ea6d0025c8803c0804601040d1080cc08067270005e8800c71cdc0003c080025700aa28827608004eb0038f4801e01da60000208031b100259c80060804ee90004708084080d2c7000848809a0c9c9c03aa0800a810dd08080527e48e40042081b8bf000ac88002080094f00af1c800c080059500f7dc8006080553d002b708054170ca8000a0801faf000e1c803808124790003d48072311020000401a058000e0803f9100662c80581a958c0012049f38008c0800409004bb0814e0e2b0c01a4077f0401b6080a427000b4080b40800ceb1230188048080040fb28ac880ec028010001e08183970000d480480d6de400183463ac00c40800a7b01dd6c819202d19800bc,
  0x80759100054080440e891800ae08002d78667648042080038f4049a88058080204d000a988272080177b13cc5480a8080040f0046fc801208009892e65d0801e080033500efec80460800233480eb8802611474c000cab101c001e080016105d908802a080a7ab00034c804e0805a770004d8800a54ccfc001808144c100249c80a407ee4400c437ca7c024c0800bb905b974804e97bd500032080158f2b555c802a08092e70003b8804c08000bf065ca080543e38680044172870003a0ad285700000c80c2080f96d00032881240805aef000b108144845f2800ea0800ef91c78a481347853d4002808a79d700003c802c08064c900e1348030080030500551c803c08001010800175039b25003c04b95c000a53772000140800751031798807e080011b080031301012d0042083ae1f00027881000da3b8005403c99000ce04b9c401080804429000a0c81e6081357d000a28800408009ad042c30801408a265b0000b88100,
  0x8007c3006a50802c23483801300803db5000cd8801a05618c0024053e04006c0800de5194b5480060607d8001823e7c8010c08478450000f0801e0816f7f0000b480180818ad90002dc804e0af638000608065ff009ec4803c08011e70107c4802a080029502ba70842e08001190f9b8c845a04aac0001808046b100327080021183ac0028081387f00012c800c080007f08000b32aae3d0002080098f023c20801030c000000c0805fbd000948801a0811c3f000364809004783400460800305015618801447a6e0004e6e8e1c00b20658e0002c0807e91000f08803a08034bb030c3c80140610e4008e080152500c510803208023290b247480e40804f2d0178f481ec748fe400a2075e78014e08a52450000848060080477d000f54800e1000167013e50801604806c00660b6a4801146e11500230134b7000ac23ed58009604d79c001208000610605888054,
  0x9dee40116085079d0000c882ee3d339400fa0812017001518804e08392630002048014934664000606e4f8006a101c4c011048013c007e080901700044880f41888b0001a0aeb84000a0800bc3054198802408f370100006080620802fd1001574806a08005950800751004519010a0597ac002402f7ec000408016e1002e7480420802add0009608008080623b022c10807008026dd003b10802a08000bf400044805a023bf800e6080a75700d6fc806618485006ae1bbd7400a05baa2400068960e80018188f28000e75c8fc00106224340054248f1c002c0803bf5002e3c804608002e7031410801a082434f00119c802e08021850019e08006028f8c000e755108000a17f424000618de18000cc223800042080735b000504800c0800199080040f00b07d005a080016f0800611010b3100200831369000310801c080033523abb88044080605f0068308010,
  0x8018c700a13080600802af100a07080460832173000114801e0c1fc800780801bc5063ca880660800d1f0b98d4806c080c455000444800c028974001e080085100ec40802c4a02d8003c080011b59b9d0802404b898005ed35dd4000608004cd677460804e085190d000174805a083fd4b000390807205f04c00f0080051100333c818808c629300003485ee06fe20000c08032cf01fc18802e6cb2a400200825b050002d4808e0803b9b001e908018080585b0006608042081d41700051c80300800985010b9c805a0805ca7002b08809e0867f400b401d54c000476bd14000e0800515da8780803c08f1080004084c43f000300802a08000c5bace048006080004f08000e5099a210032082e9c9000104803c35a37c00820300c0008c8c6c98001e0813c1b0000dc801608001bb00ad408084080010d165018803208024f501ed9c800a08002092daec080240882f9f00007880140800119014f5080f008013eb030f70808e,
  0x802ce901147c804608001d3619608802a08047c300966c806008002f900b6dc80de080094f06a6f88014080008b60bd5080843aa7e8009c0800233bfebb0800c28250800480800a1f1d4a18808208267830001448002080064d0c4f608058b8f11000320801c330b2724803a0804a03021228800808000a307a7c8800c0f5ff00070177450025a0201dc02b6080752500273081740800925001d888014123fe000041e85c8002c0c52400054080014b0118e8801208004450800779003d550058085cce10002c480680c067c001e0318880034c04530013a0801003001ad48028080009d08547c8006321c00000e1316bc000cd53dc4005e080085f01afd08054080025f24b0e8809c080e1bb001fb082c017ec3002a0d75870015c527198000a053db4000c080cc1900111c803c080118d2db07c800c08014e3004734801a03a0d8000423c04000980800239080025100c4710030,
  0x8016e50038c480260806fa300c050804608000971bf03c802a643bf000da08001d308005f301738502da0800c910146e8817408027b9008dc083840803413052098801a08000c7039f44801e041848001c508350007a01e62c0022080abc10005888014080006105c45080b8080002b080002f053041002a0e52cc001e0800a6103bb50800e080023b08003ad00a095004001e98400200801ca3033b6c8030080006d024adc800c63c8ec002808009e33eb1c480980387c4002a6716a800220967f2d000024816208055ed000600804e08005a7023d0c800e1d118800b40800f95001160804204b9ec0030080032901aaec81ba080008b0c7a8881ce584cf4006e08005bf0033d080060806fbf000f7c80280801433388d348002080044306df108018082c72b000080806a27ee44006239f2980046509e74003e0c90e0001e07f864000c06238c03340805cdd00ce9480ce0800f4d2ee83880e208007270036b48038,
  0x81ad31000b948204080051700d59c80260801da7001718804c08004458deb80800e0c9424b000004803a132f900110080335f009eb08394081c27f00022880aa1e73f4006a0800d0f028f8080080813735000490803462269800500802a8b000db8804002980800200804a39001f18800a1204bc0018080daf50001bc80240812b6b00099c8030cfd3bc001a0801f670046a8802808015f7051ca8800e0365fc00061031b0006c1592c8004608000fb489fe4808a1d46d808180336e8001e1c874c001e53e8b0000c08c3a5b000038801808027e3000878800408000e9083be08002080006d073084804e01e100001634e72c0054a2912c004202437800500329080010b41e78002c08018d11f9d5080220819ce500192c805a0c85680032228f7c000405e5e4000608014d5000f6080ba1a7864001a0800a970040d8800a08123df0025bc8054,
  0x231b00016608011150a41b483ae0aad7802be08047dd0067a4801e5fc820007e14c544002608033830462b88018dbf428002e0e33ac002008a974100008c8058080039700dd948024bbc7dc0014080315d07b3948024080033d00ed1c80040806ca1001e9c801a09d288001213eca4005403619c00240807f13013774808e0803cd100796881682d895800b6080317f03353c80160802d61009f3080140800653622058803c9a1810001805ec00001008363c50000608054080046903fbb8802c08066e3013160805a080010d08f6bc829a080137b0a41388330080913d0082b8802201c8e40048082159f0003848032048da0009a0b2b3c003c36d05c007eb68a28004a08018d907621c8046080013d08003ad00c049002c08be3f1000040802a27fa240126080013965c4a080044af29800360800f17008de4800c0800f6b01d64c802601fda80010024618001e,
  0x11d72c00542838e4002c01a30c01986acdcc02c4051bb400701a04b401560c5b3800147dd4700006199814009608001af13d04880040800f5b004d10802a08083d700123c802c0a6de400420800cbb004b40804c4d27b8003047dc78001a079f84000408012bf007914801e03c63000901b8a3000420802fa5002fdc804a12cf3800760800053080041b02fdb5018e14aa30061e54414400f00806f1100257c80281a1b0400563a79d80046080016108002bd02c5ed002a28b2b800480804f8702e4b8802408000890b96408030024660003c08019c70025988018081875d000c18803809287800065d124c001c02b68c0008080045d5c90cc804e0803d97001d18802a08135cd000c94805808004812a5b2c80060681a8000e1d91ac00100800cb30d42d480bc080009d0244c480343d475400ba16a238005c,
  0x232f400060903003000058808a16c774011e75ab18008cb31890020241e3a402001a305c001808016bd002534800608212330006d080a608008a51abe548068080673f0010dc811e056748005a08c064012212ade0000c05ce580010020718003c12285000b408001cd04aa1880ba070794013274b530003631b354000e0800dfd03f0f8807008093b3000708802c034b50001808002ab0f43c080480800bcb0212f080ee0805e75003aec81c408002d71a6cec80040c7a7c044a0b4030000208019450015148046080015d5eec60802608021fb026774801e044c980064080040f4203f0802602029c0076080013705dd38804a080e7cd00020c801208001b71b6520801e080076d595cf4800a81777000620a613c0016080010f080026901cf210044080011908001d3033359000c0803ae1000500807c08013910046388074080062b1af7208174d9cb98008e,
  0xb28f000140804bd901ee1880660809815002b3480c60802383006a10800c06ecf801ae036f24003008d727900006c8020114eb40022030cd8000e0801609000e148046db7890001a0936ec002e080188500d20080140884cdf0000c8814e0a755c004407ce14003a6d8e400032023bcc004e084dced000340821c0a7078007207519401000800b570144cc804a4dd0d0004e030f340022080018d0e47b0806c3c6d0806000ae558000c08000112538c0803608004b1006c24804e1038d80008080321506d71880280804723011508802c08020b100620080466836dc00140801733027634801827d96c0042080016705c7e8800606a39c000a0800b1b3dd178802a0800a8b0cacd480de080089f110448818e082401f00007c80289fcd2c0020b551cc0060047734000a0f304800261646a400100802f09005a24802c,
  0x806db701d79c81220800b030b1f9882100862669000028804e58f88c008808004fd02cacc805ad9ddd80054373380001e0801565046c5c8042080e9a100024080300800cf10872a080420a795ab00000c803e08069d300032080480800ab50ce11081f608007b5aec15c827208001c900af00800a080205100102c803c080ce7d00155480480802d7100051c80980800139949264800408017b923181c801a08007e10030b880b808080db0027488024080036d023ac0800608006d90c1944806e08c0ccd0000288028080024b190ed8802c0800175080017f0795510024080060700273880400802b7b00b898802403a7a00048087b067000150801a0800f3100de2c801e0801d3501bf2080b4080dc9d006e18802241c8740050032ddc0012081415b0034308064080018dd336c886242797e0005c019e58001e025a2c0024080b27b000dac80180c31fc002e08002770851888068020f18001c08002d705e3b080200804fff000350800608c1e4f000014803a,
  0xc6e750003c0802ce1069e78800c080116f00adc0803a0817573001764800c0805213000d5c8012080264b0009908090080113907293080240800a8b0163388104080015d0331a0809008000c104e580805808005bf011490800808001330182c0804608000e567305c815e1de41800ae0e1c14011808004b102a0b4804e030cf0004a0800293008dc4800a08002ab0061c880260293e4004e08005b303d04080a0083904d00078081a40803f3700e53880126bc90401e6080ae4d002f888240ba41b8000c08001cd46d370805008123410004f0800c080086906d708800608455b300026c80540800a1f2aa4848076080078d4e7128802001af78005a0dd2e40004080015d01a3dc80020807e29000758804e08006cd0122a48054080028d00751481a208018b30112b08158080191b03c86080420800aab0033f4802806fa2c00020807ebb001a08802abaf46c005a06c7c0007671568c001a080031d04bfe0805a46433c0040,
  0x66b040012054e88007a2bcd1400100801ef70dc1f4837806c39c00386cb51c004e0463d8003008003b905ceb88072080b4e500761c80641ffbb40072081a77d000198801e080df670003e480d851c7bc00d80801c4b039e7c8054080362302213483440794b400042a93e4000894975c004207da800018198710002417f00800180800b6500c9f880346f89d0006002be30000202c6a4002e080058f0835b08054080132d178938805008000fb057178801c0800b9932217080023009340042a863880048080f7bd0003e88018080014b00dca8802e083bbc00b40e946c02b405de24001602abd00150080096b074e50806808eac00012080f23b000e0c801c548b5c00126072c00054080010108001a31186c9025808011a73b4978810406a7e0007e2e0574000c0221b400a008f85db00003c809e,
  0x9e674000a0306d800b40801d710289b080840aadd800265f9aec00160800653002af0802008006fb26353080c46e8638003007ef780060080650b008418803608115ff0000e480560812ea7001c3080a0080037331e4b080261954540082080010708c4c082240a4998000408000c108000fb083df1002c17bfe8001002a318000608032d1005f6480200800295080047f005e1d00884767b4000e277a000082de24e400122053c800180f1008039eaa896c02a60e24600006080a907000c7c81080390140034087e6e500012c80482ba22c001a0a1eb80004080610f001b90804401f6a8001603c63c0066083917b000210805a08008a5018d2c8044bd533c005a0823545000fe080f6080a4ed0068e4805e2fcf5800425970b4005a08002a10229808006080123102f43c801e0800355006348803c3ed840004e080adff0053dc800c,
  0x13cc500060080127100ee5080140880f27000158801e7d393c002214eae8005c0800f17006c7080280800aed002b208012080016701a274802408004090073d4800e08095b1000188803c0803a1f004660800c0800e170020a880700b6a1800f208015f71f8404809a0800e8f006570827c343818026ab8a16c00020f0e80003c3a8c08004ead9b1c000c08abf8900002c80120804135012350801eb79e5c0016082463d000fa8805408001e746c920803e04bc1c001808011ab0309c480640c2274000e14e3f001620811e730003dc802e08020ed0a3e9080a2081d951000f3c8026080230900bde080600805dad00026080a823ba30006a0bbaf400546e4b1c003e66fa28005a0800be104aad4807801aefc003a0b0dc0003c08008dd57277881162552ec03ea0aed6590000088048cfb218002e06ae3c0020028f84008208001c900a0f88026,
  0x80336b001ee480140802b9700070c80762bffc8003e19b42400640517bc01342a6664007e0fa57001600801a05010d10800c6b518800781d2818001a0806bef005414802207e03000bc080924700228881983dc8e803de05cf9c002816377c006808015c1000a8480160807de9003300801a080006b029f2c80040817b8700024c801a085008f000050807c1fe8880024080016f00d4d0808c30dec8003a0c971400a2024180000e230e54000455029c000c5da854001208bc8b7000060808608ca11d00001c803019c36400840800abd010e1c808e0805bf300a6b0806e0804fa90004848004080166d002c048024087c89500006c80ba08002efa351b08356080006708001cf03f3d500d6135a980006080178d1848e480560a32a000460d42ec004a080006509c74080d6080010d0356f4830e196c4800520adf4c003817cbc4000a,
  0x61308004a0802ae308105c80b41f0b3400a0088164300002480d801b6e401327cd2c8002c08017b3000c70807c0814ec7002808807e0800185072c84823408006f15d0ec482fa080130d0029a0805409b63c1000018802c480020004ed83a4c001808067510006148018159754004804789c003015c97c0006080015100f8f88190081ad19000a088044082e8730002c080300809373012160800a1aa57c010e23db100020080134908f5d08052d1c424001e01d9d000260800ceb0fd964801208009f524482080300800c110046408004856968007e4d82fc006608000a308001e7139c5101b8080046300910084961cfcbc0080080b633003e5480280805b2500717c800209bd8000041d6b38005a0a2441900000c803c2ec374000c0802c69013434801402849c003c0561940028b3c2d400b4cf687c000239c0b8000c2a68c0000a,
  0x588e8c01600ac779100000c8026080066558c3c0800c0806ac100024880e254b8bc001a080349d001b108028080004906132080260802a97004a2c80a008002a1007824802a0800649071a0080327c36f400360803d7b001f30804c08002a50d0488809008197e10001f8810a15874c00040362ac05ca08005d5003318801808001f3058488802c0430c00048083118d0000508034080159101f84880120499bc000201ef20000a5b6adc003c083f76d00006c80de49ff38000e29c654002e0911a0003608016af04b9b480060b41f80006af5e4c00020804f09000688800a0c99cc000c080066503bb74802c03610c00880805a29019a04808602a9c800840879697000050805a080b0e100260c80960804fbb0045b080845066980094080015b0760208012080224f003cfc800e0901957000020802e081ccc7000c54800c080029502c4fc80020829c23000148803c0800097080009d2643b1004c,
  0x8003375a67348030b766bc000a0800577053a3080541924c800020d376c006c082ad490005cc801e068e3000582e158000300272a0006608046cf00099c80020486d000160626dc006832eaa400e215f5d00060080052f1b4b3082d208000fb00f8ec80820800c5f02869880ba0800af12c6a54846e0803263042f78801212e454002a08010f31a1a20801e666fb4001a0800853678110806408097b10018a88002044df4005204068000020271f4001e043ac0001219ac14002a4478f80024080017b08001bb014c81001e1b28e400120803e0f001060804208647c00a63a1d3000140800af3044408807608252110000e4803608004a3019cb081381dc460008c0478b803100805ffb015498817605fc84029a44187800520803565000c6c801208001f700edc0803609f2c4002a080048b018a808018095df00002,
  0x586b78000c08013f300126080064b43ec001802c52c00de08005fb0047888006080035f467b5c8054765c8400360803ba5009a088380080774b000778821008006f1037e08809c080043f03f0108028080009701eae080c008005cf2e0860800ec18544003a0800c893201f0802a0800c83012c6c80620803b7100efa8803c2b9900009c0a9238009a083e93900009c802a080416b000cc0801e0852a870000e48006029838002a025734000609ca18f00001880aa09da54000c09937c000a0800209080080f0093a9001e080071f14b734802a080337f002f88806201e53c005808010f10208a480063ce238006e08003b90e336c8678080102507a65c82740810d2300299480480a5654000e5a24980028080116300a428802408002a500b8b0807a20ea44002a08050c900dfd88040c8bcc80024047a00002475be08003e08017630018ac80424a3b780010616068001a,
  0xd85ea4006c0801ca50060e48008261c7c0040080151f00690c8036030fd8005660b324003a0a7ad800420800f29406224801a0805323000770801808222e90009808022185bec007e0800161b8734081dc080025708002ab027f5900ea080368b00073c81440eae7400120801b830b3c1883cc081d8a9000250802a54802c003a080a7b90049388006080128f00870c808408003d101091480a2082a1e7000ab080068cb8fc000608031a9007fc8800e08040f90003a4800a0276d8002408003a908005d50057c100746e4f38008e0804d8300051c803208473e9000098805832962800b60561f4008e08007cf39bfa0816e080010f0c28448102046a40002a7612a4003203a958000c0801ce10022708006080032b004d2c804c08085a900c234801403ebb40010183fe400020800449004b80806a20dd74002a080004f03d518805a6935ac0012080023908005a7010c81005c1ab3780028,
  0x614ec0054080a3e7000a948018081603300040480460800065080015b15dc990012080c5d70009248390080069d58779c8038098f5c008e979398014c09d057f00001081c03b3fd0011c0807d33000ba880dc08013ed04b6008018080184324d6b0800208008410dca148030080c27d001ec4808209c0d8002c081c100012a4527c000a08180e5000258804808002c50198d8800c080794b008e50801a0801b5913912480a808039dd069394809c02036c01f808141d9000ee4826e080164f00e5388084080065b003360824e080296f000e0c801217606000c6037c4c000a0c48c0000608003df022eb48090080169f007d4c803e0802c9f004178804808001d301d57880100802f09034bd880200801c190b9938803c080002508edf0801c0801a110139088018080166d007de880240e5f80005a08049e50012cc805c48574c0022080024b009930812c12a2d8003808012b3085868802808001f75694d880a8080163923dd988006,
  0x803d6f01d9b4804608382f90001f8800694ece4000606cde000301a3640001e01ad0c002a0814ee50000f0800e0cc9679000004808814f0dc000cc4d094001a08e588002e0800c770084fc800e080015100b6c080400800527b076c08012089184002c080015d0c88048024082b9510008d4806408034af0297fc804e081b5650004c8800e01fa24003c809b64037603142802b808016bd004578831e080254f04385480080800251010b1c8030080112d0099f4801e279f40000c08003adb85d588018080033d84923880223e8df4000608095350076088008072ec80024093a52b0000108006080062b00244480360805149000a188022188cf400261583f8005a039d640028080210d00c954800e08004070556a880a608011c5010b6c803008005bf01f9d4800e080130702c960804e0d8644001c0802333001014801a06e768009046472800460809ab7001dac8038,
  0x89b06300003080180800977002460805c08180550022d8801c0801cb7000b70803209d6c4003676f3a000660800cbb0191ec80d8096ebfb000014804e3de9e800d6080398306489c821c0801e9501faac80780804643002d848012080429702391080440807fcf0013e8807e08007cf2b49fc801e121670006415e68800140763a000063b24b4004e0804e7900030880040800ddb620af0806e0804cf300106480c60803023016e68801811cc7803be0802d89015c3c80c608007bb002c1080980fefe0006a0801e890019d48066080013303480080447d3108000c058660000408007c949f57880c2022c0c011a08007b5006d60816c0262f800560814549000c1c80640e2fa4002a080a37b003900801a080cb050033ac800a080201b015a08801e232e0c003e08000e33bba0080120e5a54001e01e020000c31aa88006402e2c0001401b328050a1ba01c0120,
  0x38fc80012080904100062c801e0805123000938801c01a340003608033eb03072c8008061814003c08000250e5ed480a8080238f008b3c81601aea64018804b4e401b62b46c000ea08046d50008b4806408027d10703ec80600dc6a4003608006a10107288014081c97f0000d0801808000bf08001f71a43a1001e0809283001364807c080110500c444820408019510014ac80140801a351f4c14802447ee7c000431c6a4001a050c48006a080006d0db9fc8018080010700e0dc8030080189d00f1148002085bf7b000070809a080e53700078c80aa0844e37000278803c0800fd3004c30807c080baaf0065888378080008370a7d881bc021a5000081bf2e000847697f8001808009a95d12f8800c372cb000183eca2000222cbc5c002007c024006c01fd44002e08030b9001548800608018d703546c8020080d1d700037c8064034a34006203c730002208014e324807c83de,
  0x217d4001a08011fb015760801c08030e501ac28805cbd01d0004ccf2178008453fdf0003808086a7001f6080481c38b000a803dd80000408001af58eee8836c0d2ea0007a0801ca5093d3c810808005cb0032fc8204082fba90006f4800401a64c002c6ef38c003c08016552abe2480240800a3103a54c8010080017f080023b0339b5003c08037f30107ac80621e52b8009a0801a230b220c80660800a49358d2880800801999018e0880a20802ba50033448022080059902c6d08048c2d300005408019b5043248802604a50c0024080dc85006d8480460806341013ed8823a08002e707f6a4809208005d11271208042081170d000104800a4b36d8003c08003d1044f7081200800a570d5f9082dc1598e800680800e9500243880122c4f4400300801d2302407c800409b8a4005a080006b56ccb880060ad55c00aa08f220700002880f408000950686408024207678007a0801855001b4c8096,
  0x532ca40038515fcc00180813e9700028c80120245c0000a0e765400320800025748648800a2e47b4001e0809023003798800c080014b9e4960801e080b3f90002348014080078b00205c801e4168c0000a0240b4001e080788b000330800608044c9023e7480cc080188f003294809608001bb01f560808036aee0000a0292ec00060801000002080fe4d000a3c802a08013d900158880ca0801639023b8c8060080ec29003da4803c0800139017afc801802a18c001443122400940806c8f01569c8002080cfb30006f8803a241e3c002a08008592cf7f08018080c0b30052e083b0380600002408035b7013be880340800c31030b10801414ba68000c080143300d810806c95738800f4080263b02ca90802472472800d208000590558fc803e1bccc801b621c064017e0805315005580803803a3f0008808025f7000c0080186905d00002025f94001c,
  0x8031b10073f8801a02c73400880a42a40002080159b001870802e0800ae507b3e4800e095348005a0800c4100d834812405735400dad1f8d801c80798f8002408020c300d0f0800a03666c00780800481005cf4801204da48008c0800e7d01b970801c0372a80018497838012c0b45d00078080230b139740806c08001011756988014080990d00044080fa080024101389c82b808056ff005694805044480c003c09ff5c0022080534500108080aa08002cf0142c4800a08108230006488026080485b0256ac80180803a4b00bad4804608a8193000030802c033968004c1216e000aa39d4840036162ca0008e08036d1033d748098582b7400a00d8894007a0805f3b008ae0800408000ef037878809608000c50726fc809c08008c30094a480bc096e8c04fe97720001d40801b6501c618801612b8bc002003fa9c0030080128f01d6b48004,
  0x3ccbf800160a0a640002084cd8900003880061798240022080094971a768816a0a7ee40018080222b005b64808808d42c016e080206300a1b881ca0812079003c7c802208009c712a230800608013d500497480380a1c8c004008003739c54cc80140800551055d4480907e314c00ee086d12f0000f082e204d84400b601c8e0003a18cc3c00681b89d40016080025f0a03508030082036b00021080080802db3002300800c0803401001408800c0802dc700649080063336640018aeabbc00246b2b64008a05aae8000aa05c0c0084080038f012624800c083a76500050480da02bed000a808005d532210083100857e6500006081d4080013900f168802c080275502c4a0804e0800529009514802ac2f750000a0800dff0067ec8074080102110d074801c080540d0088d4807408010fd0088dc8210080016103cd1c807e05108800100800137021888807e260e440012,
  0x80588d00bc7c803c59e134001a3cd0a8009c0800f294d13a080101efb4000320842a5500006480360800db700629080780542800018038e70002a9c47bc001c03aeb400060800ffd005f58800e0800f5b001064800412a4f400242f967c007a08000490bf1088108080610f0005a8836a021b040036080006d030be8806c4c68f0002a8949e4001235f4a8009e080ea110014fc800a080a6ab002e0880020800cf100323c8052080058f0363c081860800ce501731c80482b730400320800623004040803c080000d1867b880122f93bc000c47182c00360810b890000e0809a2ee324001a07edb8017808026cb000b58817c03c53000240801f39001f18812408003d10126c0817c4a3df800e89d99980134080032b009530801c01c818009e0800935196d8480540821d550000d4802808008ad03c0848012080062b763e008026080052f02ad84801e,
  0x27a9c00181d236400220800283d39c98801408007b50038308010521a90003007473000080805a9d000500804e2176dc010827985c0142081bce3000db0803808008510447a0817208013930206ac808c12c76c01ea8078700086214f24024408000df01824c80cc080490d0167ac80560803b390656d88040080052744a5b8805403cf300006021dec00960b7a38000e083b97b00046c801e0801d9f017b00804e13e32c001e055ca8007008000a70800125056d490006080632f0022bc804a56c498002a06422c00ae0805903000388807c01f800000c08020fb00d308801408001153da9c0800608004fd007f948012081c5c70012d08028083618d0000c080860449540078bac44c008e0800989004cf8804e08016c002a080015b013b48806204d07406fc08003290280dc8034bca45c004809c692100000c802408001a502f724803005879400cc,
  0x80017b63f8348084032fdc00845f88fc004e080d7db0002d0800c53b2480020083cf8004c04a6a0014c2d9968017411abe001fc08013c30040f8838c01c6100016080022d09008480a80800bcf002544803c08007619e5b24805c1335ac0084080052f0049dc800a12a21800185fb4e8000270592c0040145dc40008028c3c000c07ad1c00180803491000674800c0801e0b1098d480700800955008ed48006b9be18000c58a1600090870cc0003208033fd00197c806008001a30100f480303079540160080157f066c9c802a08083ed003948855a08000fb01f30c800c081ed1900106c80120ab488000620f37401ba10b73800300801ca3005b988014080914f00ad30808883f52000360841c1d00009c8014081918d00013c804655170000de08017b300218480200864d9f00007c8006105218002e01b8f40038,
  0x36942000320403fc00100f5d54006e08120b3000d0080880801b5902b11082120800b9b7170dc850249e4c8001a080648d001fac801e01b27800281cd2080002448aa4005e2a07080018080340f000be8800c0800dc7001e00801204ff5c000c08000e595e23c80025cf2c0000c09f31fb000008802e0a9a4c005c080049db72a94815a0816e070004e0805408023510475c8800615c504003c08e351900002480ce080d6c70012b880460800d0300ba24802c0800edb19b17c8054080319f00bfbc8034080022301a27480321a5240003a734f6400300802b4f00308480c8b65d3c0144081fac059e1b66a800f008000e3028248808008023090011a88022142cd4001808192b30001748074b3b2ac000608015c125b430800c7437f800284210c8003857cc980054040f70002e263b2c0020043d14000a0800d0f00a3208012,
  0x8000a30ee638804808000c70337f880841d9fd0001a080e7910001f480dc080970d00056483ce0808065006ff880ea08297d1000094814403cb6c003a0801a7d01d358807a0353fc0042210580004c0800d8b0027488008080c6b3004f4880281ada98004e08009f7004524800ebbfe70000a328074001e080006503468080080804b0b03c1d0803048fcb0003a09cb34300000c8006133a70009c080538102b638803e03c304006ca8f19c0048080078d0057a48012080034700cad0802805370000500343a0025608011a519a31c807818246c006808011d70036f4811a0803eb903d4c0846eaafe1c002808002f50157ec80a461d7ec0012695078004e2e684400643d3944000c641694001802b164001208004690800647007249001e08003cb003b3480300726b4000e080058f054fe0807e0801a3f002e048090080624b00028c810c1577f40006,
  0xb78a7c002208026f50c80588012844a4c0024624b940168080266f00c74480920818095000d78818a0248940042080075121b460805605080c0054080be21002234801e085385b0000d0801c166968000808002a1007a088028081a3b9000438800202cb9c003c07069c014a0806dc1000c9880d208006bb0145f4800a08008cb72789080080db920001e0801b4f01043c805819f73400842281d400d21af1a800a208089d10033e480920806e330084e083f40d7d4800029c0ecc004c0a4c1c00060800709507ab0804e08405e30001748008080357d000cbc80341d6cc400e6090ddb500001080be0800bc302ef14804217e230001e08040430008f480780bc88c009808003d700754480300801f1b03dabc803c0801c55010124802e06576000bc297418001e0febf400a608001f31af760801e08035e7000a44808c080007f08001610461d500102260a40042,
  0x80085300aee4800c08005f350a1a48068035dec0028033c24001208002410d2600806208000ad080021d0d7835000a08069e30147a8812008034af041ef881226942140046080263f0029e8800c1d1000005c50b408001c08001f74870b080aa1d74dc012408001df080028105729501b608291f1000078836e0bdb2c002e0800337075c3080540800071209cb8800e1d4754000c03898400600801d410023b480220801471151d10804e0800d5533155480380b87bc5000004805a30193000065b21b400040469140014099a04003c01f574006401f3a40002020ad000340808461003648804e081e2a1000294808008003b301eb9c80060800359590da0800634f97c000a080019902aa8080361fba2c012c11f12402dea5890001e004cac000280802d1f001050802a0808a4f000b04802c08000e5187564805406a27c00880801a6b005ea4800609df800032,
  0x801f7500088080240250d8000a0800841433efc802430849c00120be068008c0810549002ae0801c0800175169f68803607c5e400548d308400844adc9c005a0ad7780030097008000c080332f01b1208030804cc000180800c0b06bd30801a4c6dfc00e2080007f02e1b880da1b9bcc001c03788401ac046ea40034082884000c08011fb00165c8044080025f46daac8064080083f00bf0480a20cbf4001161352a4001c036cfc001408994400660800443717d4882880851e5d0000e88016086188500003c801238c56800320a460c007e08007c944e8e8824c080986f0103908006cf364c002e08046b103bdd8803008135e9000be88024065280003c0807f390039d880740800841024ce0822608004c701a6ac802c05683c005a08004a949931880240abe80000a0a9ca5b00000c801e0800b6f03b91080da080c5090005ec8010,
  0x81823300102c804a0802ce90955588012049dfc000abc5c200032099903f00001c804c0800e273ecc4c8024084d6a1000054800e08000f108002d701538100c403a5d80042080003508004b1073cbd006c080109d000e34805c0810e65000dac800c08005cf32d94c801608002a5014e2080604862a0002c1eca2802c20658ec02881e086400fe081bb9f000b7881486689880068149f0800c419bdb0001e089f9400320800f31003bb080041589b800080800a570162e88084082841d0003b08058086e14d000060806e50938400160d90680054793e90001e083910f0000fc80142e7e5400d6080017f00eb2080e40902b8011c08031670034a08042080637d012b24823a048e68031806a208003a0825a63000384801417ac140084080024101f27c803a6c7320008608099af00075480100800f4300b8ec801808002f9011cdc802c07b1f4002e0883ce90000308008,
  0x2c90b8001436d15000060a5fdc00400396cc004e08000fb0206588006080178d01b48c80180800d790846b480120800287082ed880080b044dd000008805208079b1011c4c803c080010f01674c811a0801bf7007bd880b6025fdc003a08017f503c7c881be020974012608007eb0032e080a80656300034080161902a9a88012080041908004fd00774d0036087f5430000a880aa01bdac007c08068d7000f6c805a10efa800e608003a90b984c808e080008b63d8f081400ab590000c806d280046080085104236c80c89483f4004c0808927001f14810408057d101ba3480180805f3500079c8016080006108003550620410024080045db744b880127717ec0056294598001c1e5d9000a8080043f3e0ee0800e0800bf5081ecc8054080028320654c833a0808a35008f28831ad35d3c00c008027d103ecec801e08018eb000a7880402c731801088b0d28000c08010bb495ed08066080fb2d000414806c,
  0x80801d0001c480640bdc2401c42de2dc00280802573029ab4800e08013270010f080040801a3500553880085ef8f80028080d53100052880cc08003b900d53080e40800067080022d172a590468080023b00d818801808020a1000738800e080085d00bb2480100e384400082f7d64007e080011b5de5008048382bb0001c161238004808000a702c17880020815b15000a0c808a436d90005e0e099400687d1854002e08024410096a880680800853002f98802408458b9000130804602973c00300803ca70005c4801a3b6770001e0de28c001e080062f006e08801e047e0c004022998c002004c13c02b2080215f00d888841808006df828e888042039354009008015cd326904804819dd0c00ae270348001408389a1000110802a02e34c010e08004c1015a408040ac68c0002c17003800189582c8003c09bcc000121228ac0022,
  0x800ddb553794808a080d91b007ad0807208004690081cc813a08001a32823f8834e0800b2d00205481180871da300002480c839835400040802a4f01344c807a080a0ab003200803608011ef114df48018080f931004ff4800a08003d1039e70807a17797400300800905080094f001ed500044b144c007e0853b3900022880246c24f0004208000c78d624c8026080036d3296608046383ff4003c0ac063500000c80860801b6502d17080d0080273500ad70802a0801597003504801208011470071e88036084b4c002c0841b010000748018080760300478c80c608030b909f128804608009ad01b2c480dec7a6700132082b01f00057c82a2050228014a085c92900028c80d8080127911bf04812c13b74c00340802a65002904802c3ec6fc004208169df001568800408000c5d63fe0809016a340008c1bf0c800046dabe00012080b983000b7c80200800edb5360448030080065307e194800a03fd680018080756b000af88026,
  0x80008b8f0034801208001758ab850803c1b80b8004808009e3452b08803c0802f4d000ff0804e0800fa3018d8c80240873f1b000144806205f4c8002e080011900ef7c8074080082300cd5480cc0828bc50001dc807c080227f001cbc843e0344280110709fb80118058ea80048080003505a9a880b427de30000c08029830005b880ba0801d7b00396c800e0944d7f00003880062006fc00300800acf6a42b480240809f95000344804008030290010bc809808005d100508c801e08000df02cc68803608076df01063480547a3bb4001e41a81800043e4d5000080864f61000140802208000c708006f102082d00aa01ca0802b20670cc014a08051cb0272508018080010d080043f023e0100660a19b400c607b3c8002208002e3095094802a70a8b000782c87a0000e081888d001d1480340800a7f01dfc48020086fd45000094806034115c009a080026940192880420804c570012b4807e080074f0325388012,
  0x803c1f01f50c802c3156ac000c32e3fc002e08006531072c8801402b1b000220d23b4001e17c790001e08131c50002648074080107900c38c8066080033518bd40811e08082310004a4806849c73c008a080234501e820807808078dd0050508022080f63500141c806c08005950ce72480960425e800c80805fc5000538824602e4cc03d808001b112d22c801e079fa0000a44e77c00606a9dc400060800167344400802a0800dff157eb48006085a39100012080020ce8c400d0b1e72400140e87d40016080017b2fe7e880301902480018083addd0001f8802a080031300e6ac80120800053035b20800c8f7828001a080003b13360c800a36e34000300805747000720801e080062f079adc80980cd0dc0004080312d002c94804208004eb018a38801808000c508001a3232de9001a080874700d19c80580801ad501f3bc803c111b64000208002571349f8803c08097c3001ae08046,
  0x800dc90056ac809e1800005080001d66440100540800251080035901511902a60553b401840849efb00012c803c08000530800313040efd0018611ea4001208023dd002cb88020497b4800580800ec3064f088060065b98003c9f7830005c3cffc8012a08035bd00e16c803872ea7c00a60800095080010d047bf9005c06e3b000fc08001f70734c88102080e1590002d4804e03cd4800160804dd701f854803c0803d750104f4802a082b16900090081040400180060080016f023fc8814a1d82c4024403a9bc00120800089080026b07d38900840800407020a30800e06589400880801633026304802015d474003c02d0d4003a13d9b8002c0223c0004608015b500f1d4801808041bf0134f4807268292000205a4c60005e083f15500008480141bf1dc0088089dfc0096080097704d6408018022ad001c8080115f00dc8080f8864e900168634cc0015c08002dd0106a880b2,
  0x806ac1001c9c820202bef00002080396b00cd7c8076254ac0012e5768bc01180504cc02a6080055d0149e880087eadd8001c08004c703a4a0801e055074000608080d7000d388032080963d00cc048012080084124a070800a0800ad90035c480445f15a400402a4a64003808007e130d0cc80ca08009a34ae710804408210dd000fc880040805aa1001320808680afdc005208004276a617082a608006470027fc8086114c88003a13a484001e08008ad008b38800801f088001e56f8cc004801cf34003a107bf8002408000e301e750800e73780c00100336840068080183b001f4c84320821a0f0000e0802e14f7840014081096700298c806a080080f089dd88042080019105256c8062187ac00042269344003c080011901a764806c0814e2d00304480160806983002040802401eca8003008004a905dac88054094d235000030801a080099b013c848040,
  0x116a5000ba085f3d50000bc80fc64364c027008000c501b254800404ef24000663903000540800d55004bd8804226862c001208001c90101a080023a34d4002eb33940004e08007370052d4801e88366800140802221001840804858ec10003c08030290005c88016080263f01bc548096080013d080048b00bfa1001a056b4c00067760e0000a080139f045f3c800e340eb0000435f7d800b408029c3004800800c0817071001ed8800e05f92c00040d0a7c00380409dc00ca157d40038602d6c40042080041918a25082e8088e200088080206301d8b08078081c187000720816e827dcc000608001f307c5d8800201f934003a08007cd00a500800808000b508002510186d1002a3c157c0058080001d080004930702d00020800a3900507880160a5023700000c8074ba37dc000a0805d1300f8408018080215f05f7f0805008003d7003d7080660801ad702336c81f8,
  0x395a28003a376914004e0800067080019106250900aa08005fb0f4c1c80f045bc5c0028acbe34001a08004fd049720800602f5e4000a0800d870461408044ab2848000a03693c002008000b3080049d01fd25001e0c10e800940800577002e8080180800dc7001ad0802a55b084003c4fc6ec0026080267b005d3880700804bbb0004f881086770e800a408024a10062008034080042705aeb8806c3419400084080108700154880129b40e4023c08017f301379c8162126e08026408158350025308130080763d008550802c080473900a4788072080219508563c8030084547900015480520800a5700d410800609dfa40092086f6d9000040801808002e70cae10802a080034771384c800cc12a6c001008007eb1390448032080008b490d2080280805135001e90807e0549e4004208025cf0006908002085e543000044802814e6bc000608000e306be5080360800095475b9c80c60858dbf0001688494,
  0x8002810f9828803209ad840048080ce7b007d3c80222e062000141e7f8800360821d850005a480460800083077400802c0804133036968801cd676d0000e08003b900979c808a080e84b003bc08042085cc0500027480242e6de400220431d0005c08000e34642b8804889fcf800244c0fa000400842f250000608174080151f044328804a08009ef027f2c823208001338befc0854603f00c002a023ca00006080033504d22c8032027b30001e08268330000ec800c0f0604000a05b518000828d9c800900802c090155c8804c54a44000320806ccb002614800603475000303d07f0002808002691eefa08002080416b002924806035c21c003a024c78006e0616b400c40800dd5235ca480bc082e8490000bc800a08a78bd00001880320fd4fc00d809219d3000034817804eef401620811db5000210801a028abc0036092dd00234,
  0x822a7100006c800c08010933730a4801e0804fa903295880c8080f6050063b8803c0801aff0010a08072a4c90c0126227c90019808046cf01798080220800823002c04805602a350000c0802fb3025658803a6834cc0054080a2430019a4805a0800283027a6880e005c678050e02922c0006083ce53000240805c3a8068002208022210009b48024080c763000bf4800e08003f52808a0802403ba8800220802e39011d84801208003d13a2270807e07e444002c080101f047e6c80460800641229650800801d9c0001608bad4300009c804e080051706367880fea7d18400120a6b8800a602e2cc002008116dd0002e480a2288e180096080010f02c80c8010084c9f90002dc800e080006b2c97208028080109101119080024497bc004c0862ff900003c80fc8dd8cc032a24b4a8046a691de400060803c5b006728803408022e50e826080a808003590536d0800c0800e751150088030,
  0xcebc4007008041e70004a4803c0e93640024084d7a900003c802c01cb8c004e0a61000016d78c740026981e480084672380001c0619f8001e04ffd401100800cb30b3d2c8030194d34006c082d93700062c839c1d344c00e408031670a0f4c80ac08006650ee38c8042080018d01420882c0175e6800880835c390007f88018194e08001208001d3009f54802405a57c001e0800829002f70800e031744006a0800a99006a80800c0805029004d588008080164527713880244a1a300024080ab0b000e3880540edd6000900804f67002c00801e0801159008734809605ba0800402cdb88000602de34002008001b7080030101032500e4087ae3700010c81547606bc016a0800119215b88814e08018d700b3dc809c089c74f00003c81e008000ad0e0b8c817c08132670002e480be14d480001e15df74003001eb94000e07d5d80046,
  0x8002bd788e1c80340add3c002a080364f00046880a803346800ba08003b3008d3c801a08020e300bad08064257dd8001e08040910078cc807808000ef088fd480bc08003010ee72c80940274d404ee080035b15fb208030080063d0f3980804608006474438ec80a20481b0006e050da4001c08001c10133bc8158085b2fd00029c80286ddcdc0006080275303c2d0800208003a1029f0c807e2bdfb00048080008305e10080122383b4002a08002e70f197880ca33987c002608001673bcf18803414ed40001e23f8bc00241e2f640002022858001c13a580005a0801a8900093c800c08017f30025448050ab366400220800329080096b005251005408001511491d8811012ee1804aa66582400041a9afc001808007133f8fdc80560802a9700ca708010080061100cc9080060800dc705aa8c808408039b3021f548056080201b05da10804208002a5080037700884d002e083b3230000f0803e,
  0x208140026079a60003c01f91800b808007c30973c88104080263b039b50803a02c40c001e048300004a38ed14001810ad04003c080d0130003ec804621e0b803800800fbb0176c8812c416060015008004b10535c080b82f3fd0001e0806e1500044480a80803bf5003f54801e8426e8000c0800053031f508062c9892c0006080003b080006b03c6a1004201d50c00423f2168005208001a34233cc8008d143f4001cad3b8c00026cee1800040800239080035f009a21007412e37800340800e2f022d10805612d274004004d7cc000c0803c35033dbc82040800dab00281482e403212c025868f45c00b40805aa902dbcc806c1c7bc40016080024b088fe0808087caa0004008493430000608066080101f2f0dcc80122253f00038038240001808006adb277b0801c08024670ace18802083fcd800781258e80012,
  0xb714c000c3360a40034080259700207c800e08018c7000d9080600804ffd016790801209a42c00ba5c5bb8007e041374000608039e5000730801203a6f40178080098f018d5c82ba080adf500159880120817693000e24809008000bf013ef4800a03045000320806f8f001ec4802408003fd003cdc800c08b9abf0000ac800a080d2e30003a880ba080a0b7007b2480ce0a07c8001223d01c003a08000172e6ad0805a08011a10017348020086efcb0000c4806c08006d311461c801c042bf4003e04a150000a0800d2b36c41480680803b59001c4c8072080589700059880ac080968f0002d0809e0800b1100235480460802303000738810e0803ad502039480a40808f150078a480fa08044590059d080c808049730028c0804805593000288518e0001a080015d1d842c801205e89800221cee64038a0802e0702e47080201ebf90003009e17000180b7920002a18292c0010,
  0x919f050000348030080264b006464801c02ba64000e080565f000ad88024097660300001080e8c800a0008c0bc5480066061e440064738ef40026080ab9d005d98802a0803d97000d9c800c0814b870012448030080c77f006cf480d00801c090536c484401129b4005a046328000a0806c550098f4802401c0a400a4a46d04002e02fa18008c9346900010035f7000680803037000a408088067c50006808029f301df2080040851935000198803c11a5a0002007a2600072019f9c003601c7b0000608010870034c4801e08002399581a880401903f8005c0800e270f63b0801c082c7970005e8802c080804b0003408010080f79f003420807a0801ab11b9c5c816019679403841083b401b608003f52e0c98804864cab80002081df770006ac8030080800f002f54802a0a9670004008030710139b081140489d8009c4c97d00032,
  0x18719400660300f0003c08046c702afd88008080033b2188d8807c080028d0058b0805a6ddba4001a08039b3000c58808e080048100bb74801a02dc38003608b2ba900001c801e0801f7b0010f08052080008b0605dc803c08e58e300002480568fe3280016081b8750010bc80ec1c7df40180080268f0d8544801e0829f2300033884fe0800a9300597481c00800bdd00354c800218eae8002808151bd00052880504b629800700835f0300004880240832b0006007e39000a82f4e4000020239bc001004895400020954680028b90d78005c08000c5040090802208137f5000f54802408089c3000b1c803202f56000100800dc9075a80802a72ebbc00780796d4000608001b1023430807a04fa2400340a0e84003e084430f0001d88120080079f333a5880fa0801565013f5c81640802d1f0015ac80c446470c022e08348970000a880a80806b2d0009d8803e,
  0x302e80056080004f14240c8070027aec00360273c0003c09a3e2d000018801a08a3b9b00008c80700844d470000fc801e1ef888006001de68005408001f3007770801a08057890051dc8024085702f000074802208004a31abbf0801e1ea32c001408259550000f480888115fc007e08054f7012660800897ae30030c08002390d03a883184f37380004080052f00a3808006080db730004748048021f6c00480801367054e1c807208005ab0049b080500a40dc100001081800807ced003310805202c6ac001e08006475044b0801e096843f00000c8024080521b00c6848044083f77f0000ec8016481ae80066cf954c000811380c00400856c330000848014025cdc0022182eb0002c0800a39002d38801c0810d0f0001e0800c0800be1001ea8802008000b3080015b1577a9007603020400840461ac006e080078b00201884de0b4bf400aa080005922b5c8803a0825dcb000984800c,
  0x802f0b01e3fc8036080cf5f0075c0801e0800abd052e9c803c0810003002064802c972bfc00aec4ca0800c6080f88d005294801808378a90000a480d6055650009008004e10041d080ce0802803025d2c814249575003740800ffd006e48816c0800a1f007050800e2c4bcc002808004450d407c8084289adc0042080013306e11880cc080005303f5a080c608007bb0033e480080820825001414806c05caac0024080151f0022348010604f8c001e4f8eb8003008001b7023cb8800e080183b15d70c80340841b7f0000cc80260800fa30018688084080004315f5b0803005c290007e289cb4000a080160900ed60806e0825f3300011c8042080025f815b40803c082532b000148801ebd1534005815fa1400a80b87040110ada1b404b0080065ba29f6480a2023518000a080252702a744804a080510d011320801608000950800281171a7500206532b4007e0801565002858800c081ccc70000a08034,
  0x8002cf7a7360801a3e950400d06faf8c02c6080b5bb004780800408079f700e5c880021b8fec006a08012290178e080863707cc008808c514000208007d301858080c009bc00002208011c5113cc4817408000710232bc821e3f9938020e24f80400de7cc2c000085148b0001008016b500513080aa4f4554003c15649400640b9f940012080385f0007c880260801d87000f64802a08290bf0000e88016081745500024c80ba082782700007880440550d0002408001b728c1d88006080009d08004b102993d00f008013810020e4802a0446a8005a08043cf004f34802ad71380002e08223af0001a481920800b03006600802608000c10763cc801608001757daf4883ae1219ec00ea28e28802cc08007bb13e8c080100cb8e000c6080821f0020348086757bb8004217b9e4002a0c2150000a086d7c30000b4803297d6c8003008018b30690588016,
  0x2f92ac00480813b2f00058481200800a9f0074a480ee0800b6f0030f0814408001c90f7b1884c413b7c000420432dc001018daac000602dff0006608024d704d46c807ed203d8003208005ad00a4e4816008001fd6f381c805a081db250000f0800c081133b000be88002589b4c001e0809b350008f8804c022380000811cd7000061a37ec001203d0c000067b1cc4002e08741cd000048803c4276200102080701f00095481d60808df7001df0804c0847c800a2083301f000384805004fe34002201c1d0000e08006490047b4801e08005110c7528809a08037df0612fc815602f1a8006e0b936c0286035d9000320636dc000c0800e2110891c802e023808000e094d3c003408001cd00c39c804a0af060003c0802e3f0162b8802a079414000408005b301e08480080379ac00340348fc001e2e2948003c,
  0xa8d2000424df88c0002517a3800700800c950463088008080ac37001a98851c0828e050005f0813608003730228e4802a0797d0002a08009850345b480500809b1d002c54800a0801ca302d94880180800c7303ed18803208007f702203480f682a918009c08002f51222d0801c080024103c73881100814521000938802201b89400060842ded00007880021946ec001c08003fb00783c80542900dc003c08cfff5000024802c72139c000a0800c2f00ccc0807208014b70cc4bc80084a978c002216d8c8011c080071f034c70802e22eec400268cf3f802b2080122900abdc849e39345800b20806251001f148002080068503f620808208016e11e8b5c804e2d0c00008a16b714002a08005ad00937880500800f0d0047c880060816c0f0004848010ddefd4001208011fb131e68801e080161500498c803e08176f500095080040808951000408804202568c003808020e310aaa4803c,
  0x812b990003b480061ab4e8004208002a50249e48036dd9fe800d20d937400ec1e46fc0012021388018611bed40016080024101f110805a03732c000608001a5009c908062081e3a90005d4802e080078d08355080680804fd902d220802e05a2f40006080d76b00769880f8092ed8002e08157d3000324801e18b130006c080397d007d58807a080b4dd0008ec803c080055100a6248072213688004608146cf00036c801e080002508000ad2149810032c3de5c01f803043402d60800de561ef80800a1463dc0036028800004e08000890564b4805c99439400240ec0d401aa08010bb000f70819ebd1ebc003c08024af001ec4804008017cb01586480061d2f500084031e4800200800c5f93bb78808e08000c102c6348012080189b0044288030080139f0028c88030031f68001e10df7c001a0832549000838807607a25c002a0801c27015e88803c,
  0x800ab501ba3c8010080096b0239f4800e029d28000c08001cf0db4708046dbbe740008080033d004e64803c0f0a94002207dbc8000c08092f30024c080d20e5224001208013453c3d08804405d890009a08004cd02fb4480f60800d0308bfb08048080d6af002dc080ec08025930006e8818015a53800ba0809c230084ec80820838611000390800208013df0029a48148081656b0001ec828a0805fe300027880700800a5749108880200d30d8002e615d74003608001df0194a0805008040b101dbc0808a08006490080d480d62a6900001a02015c004004e9cc00240802681001be4802c22006c01002bcf8c009603048001a4ab70980036137a84004ab6a248007270e2740016080c3010081488056081746b00017c8036181d90040208005cf00643c80a208025190028a8803c08080cb003d10802408021e90991e8801e080013d00cc8c8022120ee800d2,
  0xa00ec007a0816c0300059080040804e9b02fc288024022e00000808001a33cf85080600937d0001834190000120851071000104800402accc00540800685004dc48098080cc8b0001cc84e401f0d4001a0814ae900010080100800cf70035a0801e080c6b90003cc8012082c72900048081220800427007b4c80700a2b4c008c0814b7b001b7c8012080027708002f50194e1003a080a4750067d4800208000715846d8805269d92c001a080007f45f010804e0801f7b027adc800a08001b10118e080ec0800407078ad8801e080307900d8ac80220a36c80006040b540072171d68000c08054e900744080320800083755a1c800c081fc8700007c807e08024b5002f48805210cd7c00f00800fe90058d480d4039f8c037608002dd08006bb005491014a082405b00018c801a0805d5b02c6d8815408049190087c0806002940000a4062038000601f7d4004e02a310009002407000d2036d040024,
  0x807cf7001d94800e168c88001c0801763007170802ad40f04003c0801d2300b574804408001af009fc4805850fe2c036008061cd010254803c1d7b6400ec0814687000674800c0396ac007804a614002a353a2000d008000653f7140805c08001c102f338824c964f10001e0800fad0026d4803008006a301673c80340801d7512f3cc8050080160f0040c480a811c3d40016080210d000c3080300594f0005a080cb29004b6c803608023f300495080b60804c2101f1d480e4057f5c004608c09bf000090806c080003b08005cf03c8e901ac080139f0036e08232080013901101c803c083f0b900003c801208020ff020e20801ac62054006a0aa2f800320801ec5012764801c08046130251dc80542b764c0182036fd000660801849004d4481060366d8010a329dc4000c080051707b7b480040e493c00380803af303fa34805e5c04d8001e27f0b4001e08007d33ae720804e,
  0x1a54c004608018c1032e8080b01c3ca000360800c730014ec80a209155a900005081446482380058d837c800aa0814e1300020c801008042070006e4800c08045bb013c2c8012022f08003c3266100006083371900087c802c080258d000b0c80a6080059908a06080380821b9b000910803a0808ba9000984800608014b702f3108092080136d002c24831e080074b0213d0827a9a7b1400ec40762c0006089b40d0000b8802e6538bc00020e22f8003a492b04009008083ed00225c801e0808a79000df880181976b8000c4a8bc0002a08005033895bc80bc080215f04b35c8040080028d01f85480060e81e8003c659af000081d446000700801ab10087008030080c325000720802a08026f500dee48020080a6df000bb4804c2a8364015806ae4c011407bfdc00900802d9d01ed9c803a8573e80066061dac00f20a0485d00000880400859c05000108805a,
  0x1f2b20002a080164501e85c8034080071f01fa948080080121f00148c802a025150002407c328013008007bb1183c8809ebf9bcc00be1a8830015e1c45e400cacdf4a000060815da9000bac803e080014b1a673881800767f802d41132b0003208468530000c4805a0800ae701afc8800a080ed1f00633c804812348c0018030f3c002c0800a7f079a2481540801a2d05e044807a08000a308003df01d6f1003408000ef0119e880020829b310008a4800ad563f000aa0801fa50ca87c804cb88a440216cee218004a08097d900e384806608005db004718800a080139d04d634802047be94003c0834c3f00081480b40801da502ff2c801c0802b55000c6c82ba05c2280196051654005402e7dc000c0805527004ac480860e7740010e0bbfdc001003c0b4001e601e18000c0800455004410801e080030507d0948056b5e60800180804bbf0026188006,
  0x17fd0000080800ce5002a708042089db97000044807ec21f1000220800ef912300c802a0800b3f3ef5f8835001f408036012c8380034080277700243080566ffc5c00160800bfb450918800208bf0f500001c803a4e3b400024044f5800060800f170b820c804208034bb0004388048080038f182bc8802608034af004b6480348f4564006c0800493058b9c800c0847daf0000548012080001d08005ab0f2fd1000208420e300004c80520802dc700b358801e080c92f0005c480a408001251d2f9c81c2080153d04e1a080cc530a68020e06ef34002a08648eb000168806808013d9009b4880040a680000c027c180000c080183b00625880560891b730000348178080513500053481c8080064700d8548050606044002210f9680024080b6ef000690809eddc45c0034026dcc0054027ce4005608003f5080063d0099e9003608062dd001da4800408015d7001d1c80020c9d60005207826400ce,
  0x1670f4007a0800ffb001318801ec106dc007e080002b308b30803480f6b80002081278b00058480220803af3001da080480433500014080010d1754a8807c0800dc91145108026080057700770c806a080b49d00093085d66fc02401740800a8b1dc57480141fe9dc007242a7b000166c519c003008004090b4a5c80020800a937f5ee08066033a34001c08000bf080022d0259a5000e08002770a82c0806408008a5150378803808000df0c3668801802ee9800181c23c8002a0493cc001608006a3d54e48800608001fd08002390080950014083b85700027480420800aab01c5b0806c10ec88017a0800aa9002fbc808401c334016e0800c070065c08352083bc8900024c803e081708d001d60801c080247f000cd88024080db250002a0805613d51c00546559f40010195744001e080217d00cf30803e064aa400304035bc009a0800a750044a080260808423006ecc80b20305700018,
  0x801f0f0027e8805208072e300021c8012080644f0003f0801a09614c005808387670004bc801e080254f00add0803008000e302da50801e0810bd700369c80a80855add0002dc80900800089080010d029065009c0805bfd01a31c80cc08011a500150c80080801607082a3c805808181670002ac80b6848668032e026e5c006e0fbab00012080005308a56c803a08bf5ab0000788012080919d000a5c803891773400220809809003e40811c9151d80016080003d08001a305f3dd007808006411a32ec8056080fccd0001408124080e893005a18816408000e508001a50188b100f008711ef0000b0803601f394002401aefc000c0800ceb001874800a0800a850377d0802cc65878001c08014210070e0801201fd4c018801dfb403280803347004d1c80aa080f961003778807808dda25000028800a0800ce5050d0c80d21ae320002a02c64c003e080040f003f50801e08045490109e4800a0861c610000c08012088516b00005480c00479340030,
  0x33210400585fe08c006008012cd28efe480a208006df34017080507d1a90000c0802141007b38806408003a100ea908020348d10004e0811813000494804e08000650298d880280801faf002148803c08010b101ec3081da080903700071480145e1a7c01860804ccd001028806a0800cb5843384805008084830004c4805224c45001280802a8b0017808354080ae59005398813e0b0e4c002a080078d02d98880342b3260004808010f300255080060a13c4001e0800b578c7288804a2e2db4007808018850c0d7c804c104514001408008ad00328c80040800551003edc8012905c88006c2b5480003005d360007e08006fb1b471c807808000e51cd5ec801408418730005bc8082074b6800aa096237700002c80c4083aea9000384835c08000470ac77480c008005bf01367c807e867ff8019e263a8c00ca0203e80014306800003c08005d102b3d88004149b800014,
  0x802221001c548034080109d00561c80506094e4001216c9880006afb5bc009c1a6344003608576a30000b88042080875900059c80d0080015d0863048002100006d4fa860802e0800425088734803608017800420808f2d000474801808cae5f000024805008002cf010534803c08001b131aaac807c083554f00048c805434ebdc02d6080014b097200812808005290deeb0805a13681c002e0800ffb0041a0804801fc500048145980003608261a70000cc808604ec8801500801933070ef8816e0866a690000ec80302479840010080032b1aa5ac8014080149f000e0c80ca0800013a1ed708008d151c00004040cc8006e1ef8b400100807c49000b4c801a2a1a7800100802ccf061ff8800c9056d000660801ff302c3ac801437c19c003c03a74402560c2f5800c6080015d0c71dc8084041a6c029c08067e5003a84800c080047f008e248024098d040024,
  0x30a940046080018d05f250804e4dab1c00600def9c001898049c0042080025194cf20800608062ff000a748038080043f004b14800abd9b10004408eb080034080034701f4a0808403c9a80188020218008a0805e750017248046066b88000257894400b46797a4000a495f1800c823d4880010080052710c9f8801e180000b24db3c801e0800061080008909c54103c20808e79002494802e0851887000060800c08110e3000348800c0840243000090801e038f34001a08034a5056b4080041685b8005c08008bd0100008030061f60003c03caa8002e0804ce703432c802a0cd848002c080013792c260801ea830ac001e05757800dc01dcd0001e08172390000fc807208000a308000e5016fb100960803ed700054c82e80801f9d000ad48050080357705f0e4802e080af43000dc880d4037c30005408006df005288801008007cf85cde882f60806a4b00ebac80cc,
  0x805fcf0004988002206e940012025f900046081d82700129c801408103450020a480a6080011b5cce5080a82400c0001e08019db08ce5c8062365240009401b25800f20825cf700053c8126242198020e0803d7905661c824e08021c7100bd08168080232700686081080800119055d5081480800b3f060840803008001d3080028d0286e1002002afe0001221e6840004080003b08001853353dd00060800c950384788048080edf5001f98800c080006708003c7029c4100600801931003480803608007450033fc8014080014b012544803a124398007408063f5024cd0807077fd300008d84a60002208509350003b480020800c5f03cf5880a003b7d80026080082101937c827c08394f700059c8450080afcf00761c82108ebc8c00720b3a70000402a1c8003805fdf8001c08003b330eb8080a80867dab0000f0801806c300004e080139100234c80242db85c006e080215b0790c0801008000b3036c608032,
  0xcae9c000e02337800e208002930097d48036081f33f00019880740800a97048680802e08007cd00b9dc84ce02e338004405ef0000c40800329020718802c11f020007c0649c800fc0800a39910bf080ea3b4b04002408062d7000a5c803808029a100256c802a080826f000e5080060379e4002a0807db700091080700828e190000908026080e39f0007948066021758002e055ddc003c08027370ff41480841acafc000e08023530c2300801208008bd08635c80c00b108c0004080013902f99480021c84f000c608024430ab85c80540453ac00422ee6f800544e577000dc080108500cfd88078080034703bf2880020ba32c7000004845c3b7b440012080232f097ee88018080221b003da8807e7cd624002808003d7034854804857c204000209bc780256080115f179db4803c080009d227784805c08045f5006b9c800608000bf080019902b211004c0b28480090,
  0x23acf400c0336be400820803f8b005df08012342444001208000ad9e9d78801e04acf4008c0805afd00152c803641112800f40587400060045480000808001a5010b70802e08042d302cff4812e0801549001a68810608088f300a82482d00805a3b00b94c800608003052e29008014080adc3000178801008020c501f0f8800e0f2ffc001e59d3e0001e01fd2c001808006533a804c81a208838cd0000f083a2080050900de6c808a3578b8003874a9b800187680f80018081d0bd000b08801608002a12bc32c80260810b130001308058080012535fca080203e222000600800fa702f7a080420805897018064809a7434d800320808db50006ec800c0ffd840078052c24004029f1fc009609e01000440875ae5000038809c0f3a100028081a4fd001f8080ea0800139080014b0148a500d498be7c00060805975003cc8800c0800c731238e0800c080010d08002ab015ea9000a,
  0x80013303f458809a08007555fabac819a6052d0007c09d69c300001881d0093f9c300003880580800359035958800808001c901bcc880240801bbf06ab70802408043c7000c088018080154300f23880940d8e70000224f51400a60800e8706bb2080fc08001bb08c9e880326ee74400300813b79001ff480360a64401000008833a083cb1500021c80a20800ac100e58080422d597c002408000290709bc806c0801237004fa480bc0837e250004c4812a0a0650020a0850ff900003c80142af56c0082031650001208e5fc004a0841ac50001888006179dc4000c0802a01036a9c809a14f7c0001a05d05c001209ffbaf000008806024540800540800b653c400080707810e0006c08c1ad10000a8811c07ac3000a0082d65b000090805c084175b0003888060b76f8800780bde4801540800b93071340806607f1c4006243fb70004e07594c00a20212f001ce,
  0x8201d7000a5481625388a00036181eac0070032c7c00600803581000a8c80500bb6fc0016080103f0042788026081ba3900015480040d29cc0036080268f0c1de8800603e3ac006c081b0890002dc800cbc336400240f0c6c006e08f525700002880121a571400180813b1d0018948066080295d035f68823e080004313586484a60866c00064108cd8004a1b5fec0066080039701eb48804e0be0e4005a025e08001c0800a1f00ad7080121135bc001a056188001e799484000a08000c50307f880860818b290000a4800a08001e7015c78801a080c7070002248060080105139c4ac8022a8ecd0003c08001372acdc8806e5700ec000a083a8490000a880140818415001000800a080040f06437480080677cc007086b8b40032d17f88004c08002a1005a00821c080787900c9188108080a493003cd8800e08547210001fc8034080191b002bd4806e,
  0x20ecc006642506000ba05dc1c002a0800cf10b7cc8800408039eb005970804e08002ab04d49c800c098eb1300002480182e0854002c0800ce3038134805a0801bd1008c6080347d2fc800380423880118080074b0f0ac880aa0597f400f408a0b4002c080013702e12480405f8e84002a08020ab034a70806c0c0618001a08027d1016e4c800c2b60c4001e080568d01b35080300802135017ab08028063720001485d038025e02419c0072080049d0fc4588010080024103274880f801be0801060a20b4300000c805a0359e80074082393b000320819c6d5e280006b46fb400364ddb700038092e597000040801608087a9000f3c80664416a8018c0801505011130812e080210d07f90480400808233001a1c80123fd83000500f6710002a25c75c002e080222b01a5e0803e080263f000fac808a080020b020210800a08015f72fa594820c,
  0x8a8c8500002480368be2b802c608001c1026fa48012080016f080044300f489013e080368f005c1480408d378c00200208540024288a840028080135d0645b480a80800db70020c48066080193300160880da0808d91004ab4801e08003552125d8800c08027190752b080580800a85ba76e0802a08009ef74fb44804408001f30a05448016080148d0232f8800e1d253400580803fd30014ac80c022e564004e07bb7000980800af3013b40836601a3b4012c1120dc000425482c00421cb270000608083dd002d3c801e04e318006c065f7000185b56c0011a0800ac1008dfc801a085943b000208801c035d6000920803edb0101a48210b4c424008205710800080b0f1800160809c3500fc0c800c474a5c00420800355043800805c083926300005880120691f400960390f800e80803c6b000c7883300800d8103d2d880d41389e000340800b7b100ea88026,
  0x6a6b002b2080224b007c8c80060aec00002408038c9009fa880181be2f800600809f91003a6880441220c0001e02e0dc0066142bb80036033de400660800059d4f800800c19b7580034080296f01ae8080445f942800784794b8006003033800240af1000024160af800b4080038b08683082440807fcd013a88817601a90c04ae105d800048080a729007d70803202afac000a0801367002268800603ca1400080804ec10004f480240802ea3042fc4803a0f5ca0001208008bd091a64802085cb340034080003b0de44480320819d290003108010080535d017d9080620860fc0010293ae4001a08c7acb000028800c0814783003aa0803c044d58004c3087300048c34380000208002591a3a348138a875ec00460f6a8001342a269802c208336e30000e4801808063c5022314803008051d30062348030,
  0x8003f1003d8c80d208000254a66e880483cfbb800080487a80016200000789c9ac803008337ff00015c8036080138b001980800cd037b8004208001c10157d4804a30221000280800065080038b024c010038080055d00ea10803a08000df08002b30178ed0024ace444004a2a55c000841e75f802144775d0060225cb64005a080158f03a7c88012080059302aefc805ed8a788002a080a04f0023f4802c93fe9c002208000c12a0858802662b8bc002201f84800120b943c00240ced0c001a08b348003c0256a0005e6c7e6c006023f04c0014080156700425c806008018f50dae94800a2cab28001e57f86400f00800101018024805049a58400765613c0001481ede800ca01e12c001e080005318724880d236a77c006e026c780018080024b021e488072082667b00054480be251838003c080008b38214082e8,
  0x800b6500b3c4801407619c000a08082d5008430805a0800d554b981c802008dcd9900005c8016083c803000090801808001a5a80d80800c080006104b258804e020c7c001e08016d30e2a7080c00800df3003390806c08077ad002ad882640800e9b15e3708126024ccc036c080038f0059c4800808050ed0038ec807e080bb69002ec0809c08127d3000848802a080aa5d00b764804c028ddc003e093b2000340801cb5001ae8803e0461e40024080ef9f0047a480340803263050de4804e5c5e90005407ced80030080008304dcb88020080dfc30015388012080491f0092b4800c08083ff00c37c8036189880001e0300ec000408009593ff684802004efec001004d2ec00320fde08003008018df233078800c08004cf0037008012080116301e38c80dc08c409900006c801e048b28002013332807440807415001ea0800c04bad8003c1d72f0003c080903b004b38801208008a5035df4801c,
  0x80006b03372884f808091f10001a8816e0800529cbb114805423e594012601a908003c080033d155ed08048081d701000500800a15bd3c001808005aba24764800608776a70000f0801808000ad0217808026080d757003a2480160800a571a3c28804e08069f700296480060800a4900fae0801808005150112508012,
]

theorem S0 : RSFrame.seg 52999629000000 52999629998312 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000414500500514514114014114500000414414414514504114010500114004414004114504514004000014510110414514110114414504500514514514114514414510504514114510514404510414504500114514504514514514110014514504504514510514510514514510514515555515555555555555554555554555555555555555555555555555555555555555555555515455555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999628991808 0x0 D0 8053 = true := by decide +kernel

theorem F : RSFrame.finOK 52999629000000 52999630000000 52999629998312 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000414500500514514114014114500000414414414514504114010500114004414004114504514004000014510110414514110114414504500514514514114514414510504514114510514404510414504500114514504514514514110014514504504514510514510514514510514515555515555555555555554555554555555555555555555555555555555555555555555555515455555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999629 * 1000000 ≤ n → n < 52999630 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999629000000 52999628991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999629 <= b) (hhi : b < 52999630) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999629 52999630 RSData.cov b hb hlo hhi
