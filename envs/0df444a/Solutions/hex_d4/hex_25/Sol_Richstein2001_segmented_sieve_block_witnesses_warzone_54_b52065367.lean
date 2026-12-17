-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065367
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:00:40.869837+00:00
-- url     : https://prove2.me/submissions/bb361aa0-c342-43ac-a91d-4fbdcc421460

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065367. Every even n in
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
  0x804bf1004300812c08ccc25000088801e5635cc00220d0c38000621099c004402fe94003484f3fc001a0800fb30f05c88030c49c28001808234190000688012080029303064c800a09d8f0003e0816097002144805a086c7f1000100801c11bbd8004e080125f00941480066100e000a80b0b50015cc3bfb803ae1b92dc008a08000f10106f880cc0800e2f19dc7081a408017b90013c881d4083e8d30000608038080e983000490801814548000a80d86d000361035dc002e080006b053688803c0ab810003cdb74280014180f10004e0800e6b43de048010080068505c6f480140802a9d070c8480b808005e7006a1480322891980006044ec4002e0e9f70000808018a70d12a0805201b06c00c20812aff000b988054449630006608003d105b144800a080085104f290802003bf300010189090003e0460b4160e,
  0x829c2d00008c80122b8d3000180800071653840805809597000960806475001be48044080808d0037848150083010f0002fc803a08003fd0f208880800807faf001ce8803a28df6400503a0e34010804f5a401f20206c0035a080085332d454802203e2f800b66834c4000a01dce800360800833001b84806808252cb00110c803408001370b8794801a08001bb034c10803a08008f9004ecc801e08008dd04b24080e008000a7019d0080460613a4002608008a5015bf8800a0800b0315561c802046adc4001e08005091027a880280805d05000288801e078e640006080143303f900802a08006f101163480022ca7e8000c08138b3000bb0800a080082901ce54803607f47000480800277037c8080300800e750034208060080004f080033d05b1a1001a080295d00565480042f09ac00a83a18d402ee2308f804ee20e1b4009a0801ea100bd48804808000ef080024b02fb99000c08007790b3f408020,
  0x8070cf002da88062c0a6f402c40803a1300123480e45ed0d4018c06a68400180820c8f0000c4802e080030108004a90090010042079194001e080002f0936c0801e0b778c00d20801c810f1c20804e41252401c408019db070db4800c025894002e083109d0002b88048080c0b3001428800c0887a0002408022e50030a880320806989000e6c800a080469d00312080480a4f1000141f0dd80012037b4c000c080118149db6c807608084470010808048080b33f0031b0806e080e5930066bc80ee080f8d10042a88174080567100af5080080805a3b015340854a1879bc00740dc3040018081a64001e0800be967bf6880340800059081090804a0807bef01424c8018080d7bd0008a4800a08b0401000018800808112370002a8801808037070079d8805408000bf03db70805a081f80d000a84802ecee56000240208c80026299444004208020c3000f98807e028ec4003a0821ce50002b88002,
  0x14e4200018024bb0002408027950b673880520f4bcc002008024cd025654806401c77c0320090120700002c808a0b237801c00800cb30363a8842207741c00160816c87000708805002a0f8001e125534000a14fb680002080e1310026bc805208008152d3ae0802c3cfcc800240800859032380800439397800060803745012c24804e08045f5005fd080060c054c00680803841001cf480580812bbd0010a4803c080069d0052448036080065b38cee080b408004cf02fc288032a4b114017a0804ffd002720816616083c003208000130e083080040566280050c292d80204080fed7000640806408020e7009d08811c37f94001360812afd00015c8006080008908000fb1f6969006608000a3034c44807a080887b003dd880540e46a00070080143b005a00802c3b561800400800925d2fb88800e082fa7d0003748024080194513e49c805e0800a8502d04881040800397086e008124,
  0x8017e9009b0080460809a13007a948008020e1c003ca45424003c080013308002c50136e500ea08001d30800295008ea1005a080336b0043fc802408000c10148e48060131af4002408a51c900006480120dbe08002e0803517000e1c82cc388894003a030e10001a55f9ac004208006c50034a880460bdeac000e080082900d63080c6099853b00001c801e0800337016088806a0e097c001e080e2ff0006a8801a084e0650000ec8076029d4800c6061cec00720800cb500547880620800713004a2c80deca9d9801bc08d5689000070814ead6f34003208016af021310806a0815205002afc80360f12900380ad7c70008e08001f71b20c4808c0800257012e6c809002a11c001c080722500fd2c80062275c8008408003973a6fb080d215c264000c083c211000054800c01a0ac00142cb7ec001809ab44003c081538f000b8c80880801edd027c3c802c0805a9500056c80a2,
  0x6a3d24002e08001cf0964388096936a5c002605a0d0002802556000b6052c9c001e01df3800e80800fd930ffa880da088667100008c8210269504021c08009850019c483cc08e646d000014813e08065a100189880a229327c0022080062302a18080140a12d35000008801c1120e0005c0c35a800280800053175a2880140363b00004080020902701880065d05f400145331c4002808020b104f8b48018080227f002d248024080026900a4648018080022309999c802a0803afd007008804808374f50005b880065b7e5c002448d1640072080078d00bfa080360800151080017f00e58d003804364c011208005810028e0815607b6e400122fdd5000326c800c01de0da7f000de080016f080033b0107c500380800427003b848024080047f0d59148018092f740028020dcc0162ba9318015c080017f1dd6c082fa0597840014080025f00cc148012,
  0x803c010007a48080279344007008011f500d04480c6121098027201987c02620d86f001800808c530005108012081736f00189c801439e39c0054489f8c003c06f224000602bb8800160801e9504341c8002081adc7000328805a080e1770007dc80cc080e39f0003048052080883d0007f88032080065302d44c817a08005b307136080700810e650003c0800c753d68002acf96b400ea123000002c080028101e33880061dc9fc013814a49c00160801d3918ed00802608005cb002a1c8214da5efc003c09a53c0008080049d4e454482a0080413f0008ec80c6080176300822880220800dfd6798cc80085629fc001c0800eed00120c80120f4608001e08065390011ac803e2b0250008204bce4008a08026ad000f18809651a6ec004a11a5680012080016f1511fc8016080428300db48800608001150a01dc806008020b904821c807408029c3053f848018,
  0x800751004848803808503bd0003288070022998015234d4d402c20801327064860805608000e3058f84800c07f76c0048080786100119c828e0817eaf00011082340806553000268801c534990002a50dd140048080320905d92480261c65e0006407d628000608050ed009504807e0e6d30007e01cc1400680801499000c6481500805a4d00e90c80a001babc0008a2acfc002408b8ec00220800151010668803e03e684009a08026f50007988096080017f7f2ce482b20803c6501729880605a44e80050080103f00f6b8805808003471392a8803c0800083080051503ff01003208127850002848042081098002e08006c5338ed4839808032cb002c7480c00807a1101901c800c08026d50eb54c8040080057700402c802430f12c000e0804f490021508018385960002e13d82c003e08017bf15e7588022080cb2900785481320801163001fe081160591440066bd4e080022,
  0x20290001e080033b2b1d3480043dc47c00f84e3f0401c03f045c007eae3540024208368c002a0b0da99000008825208b446300007480fa0800ac100165081d0076910003a08001f705634c800e1d2b200010080043f01ab808012409014003e0678e000160b40cc008408010850f546c80245a0bf40032080038f10cc00804e0800883003ddc802408048f700037480220489d8001a08001d32384fc809004b304011a11927000040823f53000468803c0801f0d05a030803c7c2d6803ec080234500f980834e01c004001203ecc000b41cfcb8004c08001250624c0804a080bc5d0009f4801c08001750aed4480440805bc90027d480463820e0002a08015cd024c0c80c8080b2bd0003ac807c08003773e8a348090b149a400321f088000400802e3f0051008030080157f06036080200800d850015a0801208029e30020bc801808011591368ec803a,
  0x807c8b00065c8030086aa5f0001048004045dec0018080dc0d0005f480140db724000c0800017159ba4801c0801c1908c754806615d650006c08001bb10b0d8802ac80244003630d0380038080849500197880120431ec00880db96c0030857fc400da08009050164e0803c08032c9015dd880a20807f1300064c800a0801763001e908030107d90002a0801bef0059ac815208000431bd7f8803c0800f6b002a80805e08188ef00174c82c0c3097c02e00803cdf001c2c8206080611b0021f88010080328d08b7e8801a4e74bc000419ed140024103e24006c498b4c0020080029302e27c8058019dc4003003a2b4005408002f500668480428347800044cf2bb80004aac1f0000608164710002ac8002080c3670012208072209abc000a0800bdd002448804e0801a69008c9480240804357022f2c804a0cfc50004615a0ec006e22db78018c,
  0x800a67017868802a7eb85c007a0801e2f0846a082da0806037000e0480360808ecf001c80801e44ca9c001a09b697d0000108010084447f0000f08014080aac5000a78801208013bb0041bc80220800841062fa0802408005b309c3a8802008013f3126308814a04f1b4022806e5e402f40c8a4e10000048018719dc40066a3d2f0009608003471fbe748030092bdc000a0801d1b05b350808a080023900747c803030789c002a0ceb08003208014b70096648058081106900018c81f4066f4c007e02a070002808003c72a23a080120800fa30ec46c802a261eb8001822ac2800380804d8d000dd880be4da44400260de6800028023070002a08030df05c19c801a08c297d00002880640801a7b191220803c0b2098000c0866437000090800801d740005e081a23d000edc805408039e500726c803208e944d0000388324080062b3bdbb0818c7a7de8014203f17403a4,
  0x8002a5007b30801a2c0374001c58fa4c000803299c00220807a4b00e1308030081f00d000090807a082164100064c80f4677fac03d408023ad08a5ec80065c4e60004e050d1c0066080040f06eae8803a0801b9d0b16e4801e08002ef008c58801a1c9834005e41e8d8010a0800a8b001bac80d80803401005644807819644400b20801b55000900804e02628c003208002d700fa00804e0817a130022648016080022d0ad4a8804a236474002818639c0080025234002a080076101a300801ec51094001808033ad0642dc8040080062f0322d480b608011ef3262788268080b807000258801208008233b29ec8018081a9450004d483b4080d085003da48026080022d0d1630800a08089fb0003cc8014080159b00520c8010080754d004f2c806008027d100201c802c0812323000464800699589000de1a4bfc0012431a70000abdafec007a79b658006024c4e80160,
  0x17cc28029c02c6f000e404bea80028080b0fb0098b8801e751b3c001e21ce4000f6081624f0000fc808a01efc001a6230ad401629add100270047510000c0f51980018936e4800344e7aa00050080010123a28080ca165b940006080023b00a4a0803e2a506c001609df98002408043f102127080429649a400e00800d8b30010c802208003f100c258803e0267ec019e080152b067af0836008018ad02c950800a10eb1c00025dfdd8001c01c620000c07ed980024080025105dfc0805a08002bd0d6164803c14a5dc009006a4c400327bc430017a080036d0683a480762b8f90004e080387d02042480360800119040968801e08008710175148096d419c0002005ef0000300801c19001ca08034080085d01c6f8818c0801e0b003a20801802dbd00044081ae31000188802803e5980024,
  0x385de4000a080007102baa0801e59184c003608004490052c8804808001cd0800233029239006c0800b1b002e50803e0800119080020b035c5d001068829c001408007cd87d87c8090080708d000284803601e5c000240b169f900000880240b2f7000fa163794002c08005d500adcc800a08002e3115a10804208469d900003c804a080038f04a488803a0fb9f401b8080671f009a048660be7ce400b80800cc70a488c80060801a3f004878803008000df08002590570d9002403ebb00042170de400389e3c5c003405d3e4000208069c50119508004080160f000c4880240800be1023f40804e57bbbc0084080013d01f8b4801e08024430259208006080025700af14802a0d6f80003c807ee800260981747000014802a06ee5800060801247001f1c8054080014b1778e4804e0800d554c74f880e4103fd000a2c9070c001610dfa0002a080022d03de8480060df980007a080e2d9005df48082,
  0x8000c508001df0cc415003c08003ad0058bc805c0801777000d6c80100805093011e2c80785c0cc40066080ca73002d188024029d90003212637c002a06d448001608003cb08005d5003ef500082e831c003a81178800780800f5926a6a8802c0734c000583bbf500054081c85b0000d882d8034f4803d0181008001e0800d3d03fd74804208040bd00220880ea080017b08001cd0397d50018080047f47f85c8024082200300042c8006031f80004e045cfc00020803fcd0089e08024080064103c988809008004bd2ae4888054bd52d000041e3b280020080d1c3005458801e0803b7b053a4480302ace54002a08042c5016fd880d005e06800380a5e780024038e40001838dc1000f408010e70743e880f8085b1390000c8800c0800089019de082e612afbc0036080014b0117a880360a66d400a808004692f7aec805a08000f1080032b010159000e30a694003608030bf009df0801e,
  0x802e1f0093d080de08003df04ed3480480ed82c003612768800040800a1f001ad08008080006704240080b82c67900062329dc4011817ce4402a00808e63002d9c84ac0800c5f00eac480160800301032d18802a2d0e94002c07aa2c000a038bc80002082cd130003d4805a0800b7b00f4608082033f540002080135701388880240805d65012dd08060085a6290000d0801c08e86bd000018801a050f8400829f6f6000063b055c000e4643380054130a900006080125f0074748078af9ad4007c18b25c004e0802719000780800e080017b020fd4805a080bb5b0009d08040552270002a1006bc002a020988003008056d502d70880da025f6403ea080395b0163a083a2080a63d0018c481200800aa9984c048006080ee490002f0803a0802a130487bc802043dfcc002e08065b900d2008066090d12500002480560810efb0004a8800a0303b40018,
  0x9c3cc00020806c7d01a88880040e8b30006e080050b0173fc803c0802cff014164805a2f84f8027025ef3800280807f3900922880860815901000c048030080157f00ca6c805205974800c0afba0801280801d9f01f01880a20800e1d0010c4800c080683b0018f480c6080eb5b0048708016080009d080019109ecad00360802e85000558803c07a0a0003608000c1080013711cd5500260824209000ed8805408001750259c0806a125124010233c498000208000250a7e54809a050c100014083a549000058800a0354cc005002c4740094080076d10cd3483080810f0d003b5481140803e2303cc8c81ea08081310061e08132085073d0000b4813a94ccd8000608001610756ac800c0802a2f0016348070037b84001e0804ffd005628801208126490001748006080184d0018a88006080080f008e2c801a11d118003602030c00c40800e9547ab1c8054180002b2acb1c801ad27a08000408213a30000c08038,
  0x8000a7062138804008054370262f880060201fc003e0244400028ad1570002008028d90005b08054089c47f000038805e082bfa9000354805a0800283186b2880084ee0f800122b3a3c0028cd72bc013a083cabd0002208046cd79ac000228241000180806f61000da080f6080919901211c82b6080069d01d0e8835c0800463003f508174050a2800280bfec800180747d8001e2d30b4004208006850153d8808003378800160353f400081d1b9c006419971c004839240c000c084b51b0001ec800c414bac005008105490002a480460800b7b0036a8806204684c00a2252550001c1756680042111f6c001a081466b002240807e080036d00800c80761d6328000c3d554000f00800d2b267960804408035770059c880e8080018505da9881c208b1dc012e080cd3f00041883280f82c8000c0802f83014ac08042,
  0x8016eb04caac80720366a80020080092b26efd8800a408da4002436bab4001808069bb00096c801812e0ac00380a6714001c04605c00564d5d68009acbd9fc0038080540d00190c8006080c0370001788012080138b01a2b4803c07863400a027765c0188bdff94004608033a10004e0806c9e227804b80809dc300188882c42757b0001e1b31b400040800095080029304f71d00780802f45005ae48012080013d117a3880443af31000242887a8002208118b50041c480200808f830080fc8040098ed4000601a1a8001828993800120805cc9007e0c8044080c7f900157c806c080016f08007550135a500a0080042712921c803e080039701c408800408095b7000ae080120803701005d54805c12170c007c5e32fc00e00802e7904599481fc080042d71e7c4820a465840002408003df080071f0069a904080802a5502b908803e6d3b4400100811c710001448002,
  0x8012b3002290800a0803401012bac800807c5ec00c00808c8100331481560801d1b00fee0806008009eb001ae08022bdb9f4000e0802b99006800805e08010c100552c8008c90694000c0d6ffc002e2337c000780807fcd0003908066575b5c0062080045d5df94080f435f058010201b0e40012080513502de7084e808004b1c2d0a080780514300024045cb8001e0800d2175a0e480b4d0c244001e081348d00165881422ba22c00a80a1cac00180803afd01f67480120800e950eb7a080200575e0003c08031ed005ea8805814d16800bc89c240001202b6f40022020c28006e08009c704f514801e3c91c00016080269f004e2480cc0c585c00140800ae701ed4c808ed428a8000c080060d016c20800608050fb002604807e3df938007208006f700e67c801a033c800342bd4ed4026893b1b40008b6dee401f0,
  0x8290650005c880040801c0904620080629424540030080b755000424805408003c7011494803609e8e805b813509800e2492aec000608006490099a88030080615b0002e880f6080060d02b0ec801e080004f150000803608002770268bc8014c914fc0048082b0ab000b7480180326ec00160cfa80001e0381e4000c03e3f4003c2bc134003c13b3e400800981bd9000014801c3695c4005a08001cf08002f9010a11007e080007108000830f0f85008c0800d4f00118c80720800dfd6ad6f8800c08000a309ed40801e797c3c0012080130d06c320801023094000241e9ee800689d3778020e08051df00120c8314081b331000e2c82f20a9980010402a3e8002a0800a6300943c8006080bf7b0027388040080023b311bf88032b083fc000a080002b08000610edba1004a024a4c00280802fcf004194802abc293800120817daf000624803c09d67401c802cf1c0026,
  0x74ac080120610a9802b8186e98006a0800115074574858a371170001c0313f80048467b68000cd5b43000a8961560004e080402b0019148002023fc0000a08608170000cc80200824f2b000f34801e0800c07557b10805e3e760c003e0800d3f01e57880180802beb025f7880540800377018fe08010080076d23d0008012032664005c080087103fe54801e08002595e7a588028080009d037a88805457def002cc080398b0006888024080a85f0057d085b80defe00040080077300e160802a1130dc00360800ec304abe0802c0820f930006e8802a0529040076204e880014090d65900002080480dbdd00022080f69b00426c80683c6d640022080834d000558805c09490000068b18fc00480286b400ca350d300054077028003e0805b490036c4803408001bb0104f480060800a67030fd8801816312800440cd280003c,
  0x9655c00f00478e4001c09246c00240850f8300006c806e08001370327e8800c0800509009dd0800c080048b08e798801c080016705136080aa630934006c080064d0055cc8084080df5500206c80700811e3d00053481920800841091ba8803608011c50a0d6480720376980020084032d0000b8804e08011270dc6ac803c08000d308279c80dc03b10c002408010a3049824801a5e3f7000640800acf003dc880740800059028d2080300801ec7014fc08036346d14006008003b3023a1c8036080abdd0099888016081090d00096c803808001e71ea6f481060800eb900b280815c0803e0900acf8806e04e3f4053252915800cc138630008c02f608000a01b8ac000e0800f470833c880220641c4001a054a3000221635840012080004716b318802c080b215000bb0803c0801db7006328801c0806c5b00dec0806c0802a650015188002080232f004f948060080526100d34c806a4d36100014,
  0x80bb9d0029a080244d2cf8003209f7e4003a0b4d800012030084000e9cb9c0006c01cd98006c03eb7000581939e0000c106d2800020864e7300022480840552c40046080013d08001eb00bcd1001e0802113004a7c805a6af74000740800c410fd77881200a95e29000008836608d8b4002208002a5030e28800830ccf8001608001f3032acc804208000e908002e302ab590002081594d00026c80160807895006648808402e5f000080800b89192b0081f611badc000e02f76800a25c1b740004042b4c001a548378000408006076e4990806c0802ba900703880260801b830b4d0c803cce99ec001c0800025080004f38561500200a4344001e080092b0033e0804e0a171c005ea8a158001e01c0ec001e080f635006510805a080b14100446480b40822da5000eac8300052ecc003641f5f800382c9318009008069b3013a08805a,
  0x8052e5006d50801417a0c801c0080010708001bb010d890026081023d000b84805ad2657802fa0800b23008d7c85401139d40018238ea4001608327dd0003488018080033d111bb8800e020cfc000408ad5c1000054801e08b139500001880020801505011054800a0b8d1000180800a930da280800602bf14001208006cd023010800c08005170034c8804e080079f06b8a48080080010708762c807001a45400060805e27001890800c08001a362ed28800c0810b6100018080a808024cd013290802c0800551003f8880a6081880500012c80c0867fb4006608064f1000240804e18abcc003801ecd40088080224b011064804e080134f010878804408021850050008070080019904a5e0800614e7dc002a08031c3007bc08008081b811000e90804808006a19498a08058086e45f000030801a32d13c003a0937f80096c4d3dc01280386a40052080002b08000591264990264022e6002a80801da5009ad08178,
  0x801f9d007f08803c08000116f20708030083370000608010c90017c48006226938001e08164a100021c80120804111024318800e0af28c00703fc78c0032082e88f00033881080ea2d80268080540d02c4d8811602f614000608002dd080031d00bf21003608a664008864ade4000602b008005a0800035158994801a9270700082080178d00c9cc8014080071f0043e484ec056cfc007608000d39c87008036111eac00063cd5a800780800293063e88804a08003b900efa4802808010f100c474806208013bb00a37080520f573c002009b4aed00001c800606ef0000360838baf0000d4806a025440002a03eb74003208013c302def8800608013eb000bfc80d80805c390076f481c6032f4000383bb150002202550c003608003c75a53a0801206cbc40026c6005000065522e4008208048a103f4e080061374b4000c1c0dac0096,
  0x4c6fc0072080016f00f8a8836a270fe4000c1fc8b4002603ce00007827ad500052080a80b0007a4802425f0bc0020080260f00187c80340867a8100002482a211697800107e78d8009e080c6eb002f0c805a08001d30315c88058085190d000168804a9c37dc002e097e7800180802f4d034c08801a49305400ee28d118003608098f500345c80b60800b7b002510803c041f4801aa0806037001f04815408492e500012c8048085db0f0000848096112a4000b602137401e0637d54019802665401866fc7b800101726c8000c080004f8ed0a0801e08089ef0083f4802a08555430000308026080c7fd00305c805e27ccd800da0412cc002e0800a63002bc8809c1b5f40000e08016f90093ac83221013a0008008089570003a0800c0800083036c688028080127d01e8e8806802a9580006080016701113480d646eff00024,
  0x19e8c0010398b8c002a0800a4942f450802ab56d7c034406dab400fc08000e51126dc805a0aa168002202c3ac005608030cb001b58807008677a70000a880c8083f24d00008882140800049080021d2ff40140680800d0f167570805e0385d40006081b10f00037880b0080076d02daa8802e080018d0880a4801e0809e470004b0811c25c23800280801f670082988014084e15500004080ba0a1e0e7000014807008012b30028ec80560801cb500c4c0804c0800c6102b9c8802408076850005a0802a0866a2d0000cc81460802aeb0bcb00808822dd3003a808004630259e08032079cfc000cd6ff34000c6fb0b40030072c8c000c30e96c008892681401b008005ad0f075c820408001b711f664803c080101f191124804aa36070001e04387c0094080010f01b60c80140805f63004d6c807842b42c0052080078d0b97f080300838e9d0002d0802c437f0800cc080023b3f53208042,
  0x843c9801a4080eabb003f408474a21b0802ca064db40040080dfab0001748012080010125c9208072080d29d00041480420b542800020800b5d007de4801e0bf378001e080b8bd00244480ca11fcb80012badb0c002a26c13000180220800018279b70004414cdc80046080098900378c802a080004908005f3052579005001b158002e0386dc0042080094903a338807e0800c410084e480023b4aa80012081bbef000514803408009e301056c806608510e90000308008080003508000f128e80104babb95b400308cf67c003008162c500050480aa2dc308001812af58001208052270328ac80280790a4005a044ca0001e5c0e2c00c208005b3009fa080e2080214f02ec5c81e208391b700012880100806113019d8880ae589b3c011a090be80050081f2f5000158801030f048000e608ecc002402fc24005a839f500066,
  0x6d03300072080cce50001fc816608013df07b60082047746780146080044f00884c802e08006490276f0800e03719c004e41b22800d0080049308004ff007b49000208003b31b37f480120801ec5014410801c0ec3b8002a0800bfb00191480364b9bb80026080a11b000a2480e20800095080026b154b79411a08002950189fc82be080654b013c9880260801acf07b6c4803608008330090e080360ad7340042080048b015fd08054043e28022621687c00f26af3d8000a0800a993b865c80140808e7500076c805408ab895000074804e0533d80184080006505f370806c19cd88000c578460001e086897b00012c8012235f80003808131e7000bb0801c089d16f000018802a0800eb700105c8068d63aa400e8996ccc0026080161320ed98800440de5000140913d80016035e7400920ca1480016031374001208008e9aac5f8800812f2f8004208d886b00001c8096,
  0x2ec4c00ac080c14900039c82ca0864a810000a88272573f04002e0805d41002418804408016190d47e0801608b5240032080025105087080120b76517000004800c0d1b64003c080106901c19c822e05f84000241768b800220450fc005a080007f03af8080725496540012081b5bd000258800e7872a40018bf560c006402f5a4011408003a1062d2481d0080155f0034c4806a066588000652119c00020801f85011bb880121b4b9400480847040012080aef500032084300801e2f025980801e073be40006d140a800322d5a1c006006abdc001022536c008c08032ed0026fc80dc080023b10fdc4804e4f50a8007e0802275001d048074bbb8a400ea421250022c080049d0036d880360805383002fac8018082aaa90004448006080130700a77080b007387000120901e4002469d5c4015c08185170000ac804e,
  0x2bcc0001e4d6dbc00a00892fed000024801407738c00ae31aa40007216300400529e1c48001208028ed0119dc8098bcb4b4024c08072f5000e8483fc67c574006c0a6c84004e08006790810208004d5f2e8009c080011b08002d700dce1005c97eed800580814225003708800c0800059167e20800c0800d1f06b6b880560802e2500575c80160800d2d580890810401b5a8000a0803805000ec4800c02370c004e080a76f0081608036080030500d4c480541f15a400cc0801ad7017f7c80141f8db400280800409020d6c80120bda38000c2ce50000260821d7900008c800404a004005408099cb00840c800c080080f0052bc8170080aa570007b482f20812157001878801a0806871005444800c05d7b400820e080800360824f5f000204801801f17c001e0501000018204930002008001bb0f9ad0808a080b8af004334808a2743b8002a,
  0x380c94008a0816ac30000f0803c17d79800c20811ec9002894801e051308001226cd44003008002dd148a8480de080cbb30001a88102080041900959c855c0aa874004e0800083080029511cc41006c63325800600dc5d8001441ab80004208008e901084c80360f7eb0008a05860c001208067850156f8802808005e712f7c88014080003b2bbe208004080020b0c6a388068645e7800040800115237f00802a080327b0039fc800eca59b0002e2d431401940d6d5c01360ee0e0003608029e9001134800c080440b00105c80421b898805e86db5e8001206e85c0062242aa00016126894000e080296506f028804c0800047080010703c0010080083dfff000100812c0805035009e388018080033508003710045c9002a08001eb00c02c80220463e000061e68ac001405702c00be080a4c50015f0803688d58c004a080092b003bf0804613272c00f2,
  0x20d60c004e087437d0000f0802a05a72c00660464d00012089233900009c8060a8ea0c01380490d405820801d95014e3882dc0383400020082a99b00010080100801ac90d3fe0800206c5440096075650001c067458003e0875e030000448016080443f049a10800e072fa4001e86b918007202ad04004208050e302f050803c0800d2d0579f8803c0241a0000a248dcc000c0800d0300d67480123759f0001a080009d01c94c800a19a4a80024080253d000b408026a77e9c009ca898a4007e081295b000140847e2277fc01d6c9047800840800971003eb08024c2cfc80066087604000a08002b31e412880623f15f400c41f5fb401d0080c51b0014e480100803bd7005d54802c08fa7c00340818f73001f2c802a082e8f50001f88062085ad5b00008c800a0800d8d00e970801808002812a8f40803608000a73701ac8018,
  0x9f96fc00ec080385f001d2480400882531000024803005886c0006083bb0d000480800e08babc001e178d98001e593024003008539b10001548046080005932eb0080123cff0c00b6088c7f1000050800408000fbaeac38807e0a5ce400120802777053208801813219800c843c98800240250c000ac0bdc18015c080dd2300015080140ef10803420802861008f9c8576acd8e80004082dc8b000390801a080015b080024100f6a5001e075b2000120802be7001ce4800470ed440050080610f001d0c801c08001af080035f02b495003602fb5000360804159000894801a08313b5000770801c08002815d56b8804408005ab078550800c08109db0000e8802a0d8f340022080d93300102080180801efd003690807808028df00eb80800c080003d080017f06ae1900f608068ef0007bc80129c49c8002008000e9080038f02762900400800a577f183880502df908001201ff1c001c0800c0722e87c8048,
  0x82714f000cdc802208440ef00004880c00806f2f0016f8804408000610407f08028441f000014807358002a08094130015f4800408008530020dc800e0801931020320800408005fb080083f003709000608016e500432c80200a0ebf5000014803c3708ac01068b3f380168097102300001882cc08059d10002e081600800dbd0144608030080159707c20080026c442c001c03bdcc007e08009e30048d88044268340004c08047230070c880ce0803a6d000754800672a600005808095570006f0819a08049d300086c804601a7f0001834abe0004206be8c00200801faf06377c80180404a400c40800ceb008a0c801801b03c005608001250800683015c9900940a8720005c08014b704eef8800403e16000b0080bd4f00014080286e6c7000327bec2400041beb8c0044080b39b00658c804c08000b34eb3c481f40a442c000a08102fd000df886780261a8002c08002e3006320802e,
  0x9e316c002c0898b450000d4800402648400c20802d490060e880340802c090204608050088731d00004081122681dc001a08070c300bb488046080156b02a564803c08099af000a5c8036082ab9b0000a88090049a58001a080592100115c802808002870208bc800208004693ae7108004068ef800900280080018038aa8003208007db01138480300800d2d02c59c81f82983b403160815fa100031883020801b8310978c80040800335009da48018025374004e080358d024540800808026cb007310802208000a325d07c8008080195102a364802a085950d0002688028086715f0000d88020083643d000098801208009e3066e84801c198f8400542d906c008ad7fd60000c086bce1000108806048d758004408040df03f500802238db94001a0800cf1003008805e1d97e402306ea1c400e824918c00260809635007bb081660800241014dfc81340800fb5033e9c80c40830d57000144817c,
  0xff4a40006080028338b6208012080062f01302c805a08000c51f05a8802408017ff016a40804262e0bc00e608000a706fc7080de08001e7080023b016245013873fe640060084759100017c813e02f038019623415c00c20dc0b8006ad5864c00800810b9500025c83ea081adeb0014908004098103d000018800244717c000a08007d30fcf30802a5b7c040012080481303a368800c0804000030d681200072080011b14a5ac8230c3990400640b02ec0012651f90001a0b3af4006608745f300019080160838d9d0000fc80607cb0cc0098080519700080c80160ba228003208564d10002a480ba2a455003760819e3100027c80323ab500002e01bef4001810569c001e0846b7900013880087e7ee80010c70f68000c0825aa70004b0800e0801fd311c60c80cc02c6a40246085ea5f000190817a08011c300e22482a40800cb3024dbc8024,
  0x802beb003fcc80080d3e5c000c08007ed01ae84801e08de86300004080360800e353259348066176678007647afe40054030e34022e080136d09f0d8824c080009d02130080860904e570000448016080050b622788806e1ce34c00060df1600090239140005a0801fb5000d6c8006b24300012a088f6ad000024818208062e900ff08801255a72c00120800f070280a0804008016f901c9e080141520c80030596858001eb54f5400660292f0002e08005cf13437c8018b88ec40104081656500090480100803bc301a61c8036420c9000300804409016bf08012080015100ea2480666718e00062080f5d10018c48126775db0076c0353e8002408001a504d8508026030ba4005e080feb3000fa8800c08032350022508026099ecc000602169800160800aabc0759c800e0800bb7012d708046080004908000b50d128d001408024410076c480180804db30003ec8010,
  0x803c0d00049c801e08002091a7700814a31be240028080c56b00030c80021b0818006608fa01f000034800abcf9b80008237b68002e0f07740018213ad400128e7cb8000e0ccec6d000004842008002e323c24c80160800e4b001f50805008011f500335080160802e01017ba4801e0893b800420800e5d02169c8020080a55b0029d48016677d18002418d530006e13e5d4000a08000c17202408020080062b037a80805808012c125f53080180802359039d208012086ed4900009c8044025d3c0028080003508000532fec5d000e080079d01587880360803b1100c3ac800c08495d300026c803a0801147006a5080d4080386500089881b08c91e804865b2b9c017e080552b000a8081640b4b03b0000088004021210003c0804d05004e18806c0800371080064100b221001e08006bb06840c8036080009d0e3fb8803c2a9840005a03a53c00300806e930052ec800c085b15100018c8056217ac80022,
  0x80826f00035880160df9bc003e433570001c10c188003e08012b903e62c803c0801c81011f8c802e0804e67002448800e0828dad00029c80dc08003350800409005f7d009e02a238001e0db4840046080080f005910805008623b7000050802808025bd044e80800c08935800a8069e8801a61315ac01540803b2d0004bc84ee0296d80022080131906864c801a0800c2508cb70801c08f0d97000018809c080060705aa20802a2169fc000209cc680006080066519573480ac0d0a34003e08a575500006880240801ead054760800608007c90cee7c80dc0e14bc000810495400120815349000c5880a008001cf019578800e08044bd008104800408040a3007074803810580c00760800ce30039d880120800191080032b00b70d008a08000c10800551020bb102e47a7b48002a02bcb404c80800293080060700881d006408001fd08003cb02ad45006c080483d000f0c807e0800bb7535128801a08006835cd634801c080042d00381c8080,
  0x2610a400b8043e2400180802dc500327c801a8c69e0000c0800a7b02e888801208007d3051e24800a1232d00002c559f40052479c8800b009162800540800d1f484060800c0493a8001008000bf02bcc8800808001c1091dd8800a08d114001e08000e50123a88366080be8d000a2c82c621c6d0005416563800840792400012d10f84006008962470000a4801608028ed05c85080800813b1d00031080040800de5001818809608002b30c0c0c80140b257400280800337290a9c802408327d300023480540800e27013f148024a01a24000c4b102c007a08003590755c08034261a68000e08030df020d7c81c6080ba6100123080aa5b0e04004873eee401a27a57b80026080003d329d1c801208035bd000478806008006df1e4af880fa058f1404b80807c3100bbb4801602356800240800061479a00800808027530097d080220800757019374801a,
  0x8098290008d0805013e7d00030083d8fd00055080b8083a85f00018080d808011ef01c110810401d3a8005803ddb80006080013d044d0c800e01cd500036258374003c0800f4d007e4c805244b908004e30cf6c00240802a2f008f7c82de080368b000518803a080076106ed0c809e27fc2800c4081c30015c080015b020088802023442800243a921000a0080275f0483f081acba83d800e8080ee21000e8881b60dbd74002c0802e8502a5ec805222ff800012080eac70002f48050080c46f00921480462da350003c077e380014c9b330000c080a4e10035a8805a0803661002f7480062ca8a800940801ab9014250803204a05c0042080ae4f00176881b40811435002940800e0c6fb37000004802e08002876ffd38804a0800a970086b480100805deb006324808672d168002208068630007a4802c080749b00127c80e209dcee500001881080e9aa800f2,
  0x35ae800580821745000138809c080018501ec60801a6aa2fc005808036350019ec803c4e7b3c003e08007d30024b88054080043f4ab0608004080100f065988811a080031310ebf48266227eb8006408084e3000450804280e6d4000c85a0dc000808059f500116c80540c41f6b0000048442115ba800b40800f0700db308050096411f000010800a0843a1d000354807e08000c723352080120383ac004a080337f0768c8801208002770334b4801e5d1bc8000a0806b41001464807ab362000016089e2e500006c802608005a7011b88803a292c14001e08285d300016880080873fab00003880060800eef009c44803608059f3003550818a08037610013bc82d2063e68006c408340002a0807207005aa48006080093500226080120800239064234800411e23c009608013810156d880061de52401ec080004708002230b250d000e34c86800420800061080015d5f977d0094b9190c0002036bc80034,
  0x933dc001a80803c0d0052b080500802be7042fd0801e0806f2f001094804e080143b0055e8804ea3d464008e01b9c0008a1255d4001809e52c00240e220c00960800053070968807a08008a5073bec800a1750800020080030589fb4080ba08005c908006ad0026d5005e08003cb0066908012ae66fc008c029f3c0064080017fa3f82480120d603800e660ba9400ae1fd0c0007c0bf2680150028338015241690c0006080bf710013a88042080015d01bdcc800a08009774e5b20809038ebc000a20806f17001554801403e06c001608169870000a8806e4e3d3c003a0800265071d18808008001993114e88034080014b01491080680801d35009da084e00f4de0000c03279800060804fa90006a4805a0800cb30092688096080214100148c806408000430784748026073b38002e0801f9907e1a4801283aa38002a08028df006d8c801829010c003e,
  0x800509080071f0051ed000a080016f011220800e080031300614c8010b5992c00120294c0009e9333ac0034080083fd97994802408031a9003ce4803c1f7a6c0084080006504f2cc806201a4b000180803d9101c0a0800a0802bf904323c80fc0da2bc07e0080144d00cf6c807208067cd005fd080aa7408e4004005b74c003e08001390258a08018024670001201de54002808000b5155304802008c6e33000074803608282d9000530800a6ee3ec000205cc380004038eb0005609b449900001480361b2528001c08038d501c6e080500800277085000800c08013071dac588004084c387000060801a08016db00827c800408006fd00389480380488a400220800137041790802c0801253000dd8801204ffc4002a0800bdd004b20801602625c00261bae28003c08006650065508048080477d0004a0816202808404c60800c911a62b0803208001c1c0506c80041d5ee40092,
  0x800e9b2d38f4806c080417b007494802402aa2c0026081616900218080fc14a36800f648a1fc009a0800eb70ff1088176080316104303481ea478c9801ee08000a33588a4826808005570064448014080011504055c803c080137b0d38d480040a9224005c08058a90007f4801008004d5b17d1c801836fabc007408002f90099ac805201d1c000120803aa5000bf4803208004eb1538f8803a081196f000414801a080285d0189b0802e084954005a080011bdb768080ae08076f1001b84800850992400a81d6654001208009fd003d60804c081dae300019880440aec8000585bd790003e081f5e300007c801e8dc2f800e8080004f034a8884a40808dd301080082ae0569a400d8080049d03f79c8006088f7fd000028800408000c5015060801219827c00561f6af0005a51ecd40054095d5c001e973ac8003c08009a3002e0080060802a6500250c80283a1ae40038,
  0x9a56c001a008000610800089056f81006a851d6c001e08094a50002d08044080334100081880720802417001ab486400b3694002a085f9ed00027080380beb40003608018c7000ebc806a01c9800002132df4001c08032cb088464800c09a158d00000c800c084776d0000e4802c080ded1000694804c60f81c00600808df50013ec8026c4e3c8034c24c780001a080092b003c7c80220f1c38001408002dd0161e080520800e8700a86c803808015431795e4800402a0fc00060c84d8009e040d74002e0800581005160807206c39c00600801fff009a8c80120812f970003a88008068588001208a132f00003480600800b470804dc851a033f90008a08083d70021e4801a83418800300a3b963000008801604d8a4001808052130045b4800208001c1060c98801ed8b15c001e08b56d300005080400389d0005008015b500e03080d20c0374006a2e34e80096,
  0x8013bb07367c800a0800617019050800c093f43500001880060800191807a2c80140586dc000408001e704c59c802a086e68009c0800869022470802a0aa93400420800281131b38802a080e8af002b5c802a1043d00066080025f1bb79c80320801b2f0311e081500801091001b80812c0800137027e9881440836e001c80d02500004d41558000e03ac9c00100807897010df4807233cc18002a0800f0b4aec1480140800cf70065cc800408118cf0003e480240824d63000a14802a05143800423b922c042e080fd7b00488880700800209080026b01f7e9007201efcc0090da676c0006080092b006e88800e080364d00202c8016080006508000c513d4910018080079f2a498080060883a6100003c80120b91f000381c696000c6080b43500239c80f023bf840070080201d003abc801206cc900042121d64001a0209d8003c084e0cb00004080120688840016080005308000df0b55f10018,
  0x8003b908709080540895b5d00001881820812db5001bf4801c94dc4c0008031f9c000a080026935be4880180804e4f0040688012081aff50000fc801e066a68001a080040f069b44814208002f50c26a08138080034703d29084e80815ce50000e080223cd34400325460e8000601b31c005aa496a800280800fd10018188042080007f01e8f4c0c2035060000a020ff4001a081484f000ae880cc820c40001608003d705b91480c24f463000ba02533c001c080cbb3000f9c80367e09d8006211a274005811cb2c000e0e68180016612a44000808000df265dec804c080023300fa74801e32cce8000e0804d9b00659c807017b5fc017088d3fc008e0f4e600644080c4870045c88004029370003e08029bf014efc8040080040901e7a4800c081a8850000b4800c602b8c002a08000a30800449021b71001423858800780802c0f017f0880ba,
  0x532230011c080c2e3001fd8843c44c4000042040674003c0701f4004208010a31321808026080027719df54801801d50c0030d6dcec0016080bc330027a88002217f54000a029e20003003630000ce10f6cc007034dfdc000801c41401120800841002610800c02290800361ee15400320433b8009a08002ef00a0a4805ca8c694009cd5a3540004081c41d00171c8068020534015a0800463038598808a8fe8fc002608003d100fa78800a0801c190241448002271c40001c080891b0006188014878b60003a08014992c1ffc8014048adc00b806ab3c01381d844c036e0822483000ea8809609a06402be323360004c084c903000168802c08007c900589080400829cff0003f08014135478001813b478000c08020fb0077008090160720000c0a4948010c080015b2002508060,
  0x12d7d800a008006831dc718812c16c2f0019211ee84054c0803379001914801856280c007e080394d022e488012080075700450c804833686400022fe250000608005cf042d0c815007c0340006080075502b3b88048a97a38003016992800fa0499bc0008548ee4000608007092efeb88030039ce8002a13a8dc000609dc88003a08012df01ac94801e0800035080017b73d08900ce0313ac0024080280d0005b4819808008f900189480f4c9272403aa24984802460809df1004994804c0803941022cec8032172a90009a0490a4006e080ce8f001580800a0802d65044db48006022c200054ce170800562dfe8c0010080113905763c802408005bf00adac803208005770bfa4080402db340000635666400aa08000a308000b501b3a1004e021bfc00344e285c002a0815c79001d58808c093c4ad00001081c0080046900da7081e0,
  0xbf3a480060080097150ede8800e08006650800757003dc500240c005d9000004802a04934000ee0801ead01ef6c800c08018c104ee948026080399105a20082d00b76e0000c08001a501ba58807808006ad002918802808129fb0019c8802a06258c0080080159b0132f480cc0817585000554818608012312516f083a80804337008fc080280800013234c908066080089b0d0884801e08ad7cb000018800c0804b6d000cf0803609bd24007a0803afd00c5308054570f280004080052923cf40805489d9a80066475c7400ea08003a900df08803208004c7003bfc803408020b1060c84800c07a96400060801025259b1880140804c670005208040248fa0001e08006fb3976ec80b009ee7c0016080002b084468803c0834aab0001e0804e0a608b100000c80200a09201000014805e08000ad080023b0f4de90068080478900069880be080163d0c4014803601a1f0007e0806f8301b144802008009c700580c8012080060d1652f080160898e0d0000b4803e,
  0x8000b33243c08090043fe0003608000972ee93c80a808019fd026ebc80620c0fa0001008045a30046808026080e08f001ebc800608004e1003c8880160baedc005008be6d9000014803a0812271000558806e14520402d00983ec02da08015830052c8815e5dd3e40022080beb1000a688030080314b012c7880081c4fc8000acdc26c0132a0bf3000263863a40042b7c800019edaed54002a1e6ad0004c08003fb15d5d8800eae4bbc00d6080003b1cacd0800608002b3080049d00bb750006080022d0435a8802c0800779089c20801008000b50c2880802a02502c000c080008901ec84801824b46c000e08022e1001138801603c0e400384cc8f4025c0800fd1001ca4804e01e64804941818d000040884b8006808093730009c8802e02792400060800067036870809c02a918003209c69400361751a8002e080071314beb4802a,
  0x79de980032951d84000a08001c90102c080120805f7b0061748020098232d000014807608000df080028101197100a2112614003201a5b800360819007001184802e4cb3000030706fe00020080017b2467608012368b2400a6080071316a9d0807205fd54003808012df015de4801c0c8184006e4fd188005a080188f25021c814208c60f500003080bc08020ed0c43188010080107b0b3c2880489daaa8006e4881f4009425341c025208033c100318080062eef5400360802875044328800c080031d06f7b0800e08001a303bf5480605570cc00ee03ac980240080004319c3f8801a080972b00fb148028090144003801b79c001e0800139012bd8803c08013d900749080780800ddb4a92a081f29d5194008802634c015e0d85f0000608dc68500001480220661e0005a080044930ab0c800853d95c000628045000704fc9500018,
  0x89cd3000440bc938001e080db6b0048a480900861ad70000ac842cb43214014808009ad013fa4802c08067ab00095c803408109db00078c801e0800083020658802408002690800397019aa1002a08000e90a928480306ffc84007208005570800593004db900440804a6b004a0082f451db38004808000a7546de8800c86ec90000a5bf0ec001a029ae80088381fd8002405ded0006608134d700234c807a080005308003371909d10036080040900640c80160d0ea800180968280036055e8400020834b13000208800a080006108000659309cd004a0800b8d007270805808005bf2e9080817408000c50800137024a0901aa2dd32c02820800f4f0906c08026080775d002044802842543c000c08003a1029cf48078cb1abc03f2080017f160438806a080003598478c802c0d5394000c032ef4005428964c0028080152b092124801a0dd8e8005a056084001808159e300022c800c08000d30e0ac4800a,
  0xd3cf20006e02cbdc002808008715cfd3c804408024cd006f1482fe0877aaf00009081d408004c70066188008051ab8000c0821e0b000760800c24d108001008008a51b3078806208006bb3ea91c801ea670d8000408023e301a820803808015110deaf0801684ab84001e0417a80008080065300c4a8800621664c004e083b70002a0235cc000a080e327005da8803c4ab7100006150144004a0800b2d006bf0801e01e64c039408006110030fc82ca08007c926df788362240874000a08010b109df808020c193c00052081855f000ccc80268ab2d00094080022308008ad006889007a0802353009044805808034d30496ec801e036858003008006d9006828801a080232f001a6c800a084ef8b000060800e082ee85000124808208146a50001808014069bc80018032288002808001fd009168808cd949c0003a0a9ac4008c6ec6d4003a0800851d7e2c08048,
  0x800139015e9482b417870c0030bc098c00340800029080010d32da5d002c0800b650864948040081bc4300096c8002044b1000520819def00062482647485fc004473e7fc003a08041e7000d9880440802e3900bd80800a0801795059064800c0c3474002cae1724008a083e5810000588166b15bd4000e08001ebc97600802e0369fc003008149270000cc80200818a5d0001f480ea505e700198080068344a8008024072458000c04a560036079df200012023e6c0024083546500007480400a7137b00000c80060800751002658801808005f3017028809c080243d11dd8080247bd5d800cc45c120005001dc00001008f7379000060811c08009430dcf48804008000610382688096080006508002bd03f84d01c208001391887788092cd4d74001001be340180080327b06dc5c80f00801d9f00429c80180801223028c5c8008020a9400540e0534006c08004270067cc803a,
  0x80258d00567c80cc080d42f000114801a0818a430000c8800a6dd9f4002c096e8c006408000ef08002e3022dc50014b1753400422873c80012da303c00ac08003b306255c801e08008bf00fe10807a02db5c00e2081559300088881ce051edc00020b63080064080011509999080320801f9d0286c4800602a5000016080023972432c810208079f7019650815808027b9009b2083cc09c426d00000880180809355009728801e02122c001e04b3e00060080052f00512080be1f9c2c00060800e1d0a804880440800fbb0021b080b4080022d2cb9a880283f60a8005a080187d005d24806008026cb007efc80bc08072cb00632c804608005c913f7a08020033b60004e7456dc01a22fbd40000206b08400948c8494008a11808001440801727025d5880f00804d9501bee88014080064950f6b0800a3fb60400c09c7434004a075bf80132343d2c00f4,
  0x802abb002d2c8004568974001490b11c002208154b70002708066080add100960c800e11d2480022021ccc0006069cd80084080074f1403708012a2a0d4001e08003b30077d080240803bcb000d38804a08023950339ac80a0080033501f67482f008050c9016c24801e5d0ea8004005bbd80092080313901408c80be0829ef3000258802008001cd07bfb880160800b93005c7c80327fe8c8000a0801945022e248030be626c001202af300080081c1350008b0802e7e08f400c605b7b800b405a420006c080455300160880d408016ed1a9a208034049a28005a0800611017c1c80080800c072f85c4803c080405d015bb480280801fb5009d5c8030080007f042dec8002190948002aacf2d4009403fc2400200830ed1000404825206e0f802e008c2857000048805a4a6bbc0024a2a0bc006208ba680036080283d0013548078080229d002b4c810c,
  0x821073000234809008002a102e3bc81105b92940046105270008a2a6504005c08009590140b48018080044305057c80040806ebd000624803e2bcc3000540802cef002ed8804e08362290000d480a860cb9c004e4d9f80000447f7d8003c08001bb08001cf01c801004e8134a4003004506c011455b90c008008006072d0c4c802a0808af10028188022080173303b24482c60800b93002228805207d49c01b0093f82500002480384ba54c00046b492400f2107528001c0819a470006608030080059506e640804e080285b00071480200b7c8c002208004fd053760801a08061ff005bf4800a08001151b1bd8806808008bf01572880060cf6d4002a02f678000608003f503b3ec800c1cbd9401bc0808f5900089c809c089accd00008c800c0803379025e8c803006d2f4006408001a528710c825a0b10e004920810e8f00032c803a080083f0f0708808008136fd0030888042,
  0x8039bf01b72c8014083fe9f00034c806a08000e9080033503a9f900c2080006703980c8102080015d08001a301390100160801e2b001764803ca4a74400540aaa54007a257740005e0805a9501a8bc835cbd442c011ed7a690004e4bbb2c002c0800a9901a72c80420800ef9001c78802a26014c000a080064700285081880273a0000a576204002a088c5f3000048803623889c01620801c090037388044049c000078080a6f100ccb0802208031ff093624807496d28c004e08004cd00d8c883f613dd7c004608001331dcd308026080077300f80c800c0800f4f06581c8010678bc4000e2d5a70001c0803ebd000438804a56b9e40088080e16d00030c80623abe5000b417a4280042137cbc01180806c6700426c806c0801c2b0105e480302798f400480800905d98ef480fc0801d8901c7c4813408084af002fcc802e0800c4100b970801a14dd8401b607baf002aa,
  0x5a0d740212086a567000170809a38efd4004e080079d6a4dc08002910b64000c2e5164002208032b706c06080c201ce5c0132215768003603b62c00100800a2101c914803e0271f0001608004d50051b48044081667b0004248076042ff00140080cee300679081602607f000fc032238004207f35c0092080051b004490800a41276403aa0800f7f1062e881187384c80026080ea2f0009ec801e0864dd50002308052080080f02496c800808614e90001f4801c08064db000a44803e08023510009888036080077910323480100802fd1000fb4805a039dc8002c080a06100b410804c08001f300eda880320803cbf0003ac832228ebd0006c1b0fa800621017dc000c1e6f7c002a081997f000128800a08004ff004c7480440800d0f04c2348030080089b01d194805a50c0c800340803c1f0075308050080004f08000e306f131033406cd6800020268ac0070,
  0x801583112500800e08068bd00d6b4802208000ef1cd0a080241147c800060806c97006654804229a7980012080529d0005c480a20a4e20040808046a9017d30805655985c005a080b0cb0003508054080d9a9001b28806a0802e070007a48014080406700d2f4846c0ab66c00262ccbe800540800d79003280801c0800551554268808c0d81d000480800aa9006f20801c080008308006ad03c7f9002608019452305fc801822c0dc003405ecd4004e0803191000c1880200801bc501d37880180800805002018805467d8f0001005f0d000ba9932c400a801d51400f6d956000020080026900a640800c0800853248ff8806a0440c400380860a4900004480220818cfb00066080380800bc305185080ba080a1c500a564805e0ca380003208115430002a48030080368f0024d4807662bbf000de093a11300000c82120920b00010080020b09471080981765600030082450b0002c08046,
  0x1a2a840064acc34400a219f200000605bbcc00060841d1d0002b880680800a61004c7880ba080392f00c17c802e08052e5000e88800c0803d1b001050800808000b5014e60802a03a564004e2d3110001e46b52c003408008c300659480421439e80056080069d00a234800633e7d0004e082823d0004b4802a080e18300046080ea024b5c009a0ad98800020993069000014801ed37728016c0801f0f00f6c0828a1c1414034e08000ef03d4f08012080b04b00217c8016042cc0003e3078bc0046065088000c08006230cb460809c08005992a1188806c035c70003c0801ee300b5f8809c198c60023608005030104b4800a0801efd00096080440280d8000a089424006851c04c004608017f30021a8804e080a3d5002c4c800e0b71f0001208070c30075ac8060c5ece4002a0cff580048080c0b3003f6880105dc8b80024,
  0x800c9d005584809c0800281080028301717d0016081d3870001e0805a08421cd00012c8032103858002a080dabd0024ec804e964c18001c080043f014a60803209220e900001c800c01be2c001e0800eb7021f98802a04f07c001208005e7004010c030080013d1a9dd080040800985011ec880500840a590000f880421d33d400600827f3b00019480e20727e0005c04a40801ec0801edd001d9083c00804b0b035e9082100826fdb000350800c163508002408032990019f0802894b240002036cf80001c0800ce30309a8806e080137b173504800c0b62fc00ac804714003c080a4b900132c80360da358001a107ce4007e39e9c80034080016f00d38080a811e950001e08002511da63c808a0800bcb1179608084502968000808030b9002de8808208000490de144806008001df016d7c80d80802ff900adac83c2080002f080026b06aff1001c3390780216080017f605e74807e0805c0f0028508032,
  0x82444500018880f4080028100bbe0800608073850139148008266f2c00120834a00046080a5f700198c80da341ae0004c01b1f8017c10a99000e40b3108029a080958f007aa4825e0800d85006938804c08000fb08002e307da01003e26a2440028085b79b000084802a2110e0001e08067e50172ec800e69d8e8007008003a1057558801408278000641000011080006b73fcf900140228d0000c092b2800a02297880048886c6800421cfc8c001206a800001e2d3594003e023ac800480806415014c48803019cc880022080266f001fec801a053b60001c14617805fa0804e850014ac80d80806d250054cc81a41adb1c0026c7acb00010105330005c08316750001b8801608000bf03f32480307d51040014b3504c00a2080359b02c2a0800c038918004c08006d93f14708020080007f1af930805808000530800089087001003e,
  0x8085a300fc488038a502c800226ac3bc002008017e90ce26c81480905340116123dd8008ac2da7c00182849540006123fc800be1ddedc007808d63c005c08006230033f480760800e35006168802a07cd94002a0800059080056505aae1001230ea6c0012027e88000e460ccc00349b2ac401bc1624ec0212080058f0c135881c8050c1800c6080039704f7ec802e08102bf003a80800c0806863000d98806c241770004a080072701bdc4800a4e6af800020816fff000f34800608031ed007af8800c13dcc0000a080055123d75c8060080033501143c80660800101026520803c08014b12cd828801801fed8004e09d0d40122c21808020a08005e70615dc810019cecc02a61d9b68021208000ad0729148036082337d000098801602a7d400320800e9b00fe0880d003e9880024adab70005c08696370000288018,
  0x800f07180024801e080b3e30010e0804a0804ce701c92480309cb264002a08018b306ebd88010a68948000c0836f5f00042080140800af30018e880461353b400ce038a10002208000df08001cd03387d0168090b70900002483c20800aa9047d0880a608002a504a2a480a89f5154005c08075d100c6d4800a027c90008c0800ae5210c28803a01a27403128bffe0002408233ff0008e8805c20926000060823099000404807c0800e17506db480020800f5b0044d8801e023bb400300801b2f030ddc80120836a0d0000c880161e7014001e0800df3002d90801a0800683030d4c800608004cd2b6670801008002ab09c270804a0ebb34005e0d578000aa19e35c00a0080023908006a100e25d00ce080239500559080600800aab065db080b4886508040e2af5fc002a3ab308000446485000180801e8f00c780802a6ec2ec0062080260b002c6880a602de6400fe25b0a00004,
  0xba4e800010080169305a960802002caa0000a08663cb000024804e2375d0000e0800e3b06de8c8256232308001408044ab003c80801c0800dfd0a00c8802c08004250290b0803608004cf88c66c80100bc874004a6fbc9000a2055a8c01d408000a708002690eac15013201a380033a080d159000744801e080017f03e0d0800c83c508006e080ebc10037ac80282520fc0002080232901c2688082080020b00e97c802c03c854007e0802c93002b9080400800acf3c3c908018081ab9f00018080380816235000a9080ac7785a800ae0803b2d00e6348090b0e704007806ef04005409b912700000c80380800a857e42a480060ba758002e080011543aea4808c2627bc010e08001f781d6e8801c080312700d8608014080004707e2f882fe3c230400b0080107b1ac3cc80360236b0000620f8dc031808146e9000ebc801e0292a800340800257725250802c0800751451378808e,
  0x1539cc05d0193f5c00261d3428001e080d0210007c4803c162f1c008818e9c400682218dc000a08000970800161127b010038113090001e0805ae5000bd4800608016e500570880121ec3c4000a13d910003c32a978004808016cf000bb880967952340014080025f00feec8078080078b3f4a6c801e0800bf502fa5880520803e81005a5480e63a7768002a0805a0d000acc8328080064977ccdc8030a6d39400261ef3280046081301900159c814608112390000d081900810429000150802c05ee380018080184d0914f880a0080107b00c61880080804bb3002fa8804e04ac84001608000b53f309080480863bab000060801eb374a4008c08360e30003bc808a036e980142105294005c04532c00a008008f9142b3c801a0800949230c0880040234c000fecdc93403ca03c930010e03576c00480800185012ad480a8a5c084001a,
  0x800083049878807e08006cd004d7c8054639a2c000808021e500224c807c08078d3005e5c8062ac1c48003c08008ef099eb0800604f0fc001608ad68003c080034700ee2080b408200c3000078800c0800923002ca0802a03fa2c0030070c2c000601b420002001f9a000040f40f8003c0e5fe0005a0803e41001c448086080016f080033d01fee1040008005f3008be080b6080197900e9748046080623b00058880b00800ce5021728802208006a10053f4800e080079f18081880b425f480002e14e56c005a0885fe100003080062fdb04003203bb0000228a94ec00f0175d64006008040eb001b6c80a20813fdb0000d8800c080312d00fcc0809213577c003c0283ac001201d3000046080005309813c803e0866e53000028800a080052f013a4c8008081355300158c80ba0815b1d002b6080400800257805fe0801a0800b2902264c805e0802ec1023c10803e080021d07123c8070,
  0x8040f700246c804808002b301aa84806e08001fd010760810208102830008bc838a0800d3d001c8883d808206f90000b8800c8d5c0001120800ce5003fcc802a1e994800026a253c00a801c78c00220802bfd000990800608015490021fc802c08303910008a4802216972800780d07b8000c26b740004e08088eb000c9c8018080dcd3000174806608000c74dd4c88012081771100009c8006244638000c080024b01cb60801e08000fb03d644801e4a6f28005a0800b65798f248054080b8210035c4801405a454002855f65c00300d2b1c00445a0974001e01e9b0001c04a6e8009608007ed004014807e2812b0002c6c20a80010107178002408014bd00fff080140801a3f00804881bc05083004b00800511393a30802408000fb080063d0255f9002808008e900a938800cbc6b20006632f16c011608001fd08004c701b3e900a20800119242cec806a08003375979f0800c,
  0x8023e30b4018803808021af0468288094790e3000aa020d34001608e574d0000308086080086900dbbc80480462440016272808027c08004630050d0c1e00800f0d0f1d7080381ea4e0004e091b15d00001c805878a2e400080e893c0024080e74700085480243562f40022520b9000320adca400100816e2b000474805c08240f70009d4810ca1c4e4002c080e0050018d48030020c0c00760800043091488801226b88400b601a158004e313edc005e0816ceb0003308146080282100064c802a08000ef041870806c220e580088080006b04efd8808c0962deb0000108202bf22e4025a1b4dd80078080058117847880760800377080041b0131c500de080169f13b5a0801e1a3ed400b40800c5b001914800204f6a80006085a7a500002c800608a5acf00002080040802159007d58805469e85000a8080006508000e90320a10014085e3cd000028800408006f101c3b08012,
  0x1dee0c002c59777c006c08005f300b98c806408001af6267cc839c0800c072113ec80389c7c3c000c57f67c007604e0c0002cb04338000a0859a4001e0801f970b257880500801acf00edc8803c08012d100df0080ee49e3fc0032085354900004084fc33bd18003c08044bf01c1d080360a51d4006e3abae800100804adb01c4e88020080044f04e638802a0fdf6c000c0805855007c0c800a139a5800560800397b665fc804608013910e3df0804a080edf500059c802e080207d0474008002c9628c000c08057d300041c8046080d199004458800609081c00c2081967b00018882b8049fe801bc0802f11014060804004e420002a1d2734002c0805ea500046c80240802bf900229c803a08ab7f30000488098085c0890001b8807208c9b3b00007c801008020ff000b7c80181b516c007e0800bb701b558801408026350d5bb080160335dc0150468b7c01fe,
  0x80a1750041f4801a02554000481b1cf000660818abb000274801c085eb8500003c801808033a300246c80c285fb08002a023e2400ca0484b00042082a2b10006e4803808014d500502c805a0800841003e68806c0805d05000f708024059798002208008290021e4803808441c0042080464300a570803a02283c000203caa80042218fa4005401c88c01180801cb701562480b003131c00dc0804273006054800e080010709ce38821c10c4f00112be767c008608028f7000ce081ba080018d05c9c48042080748d000618822404cfa0004c0802573090cd88038080263f001108804e068c74000c082f64005208000b5080028703d0810056022c8400040807e4100bae480c80e763400a0106b6c02cc050264000a01eed0007a080045500538480be02f3a0001408012fd02703880940335d0000c52cd58003615e0c40054,
  0x80051b080059f007bcd0006080cd310047b8800809d554f00000880d2c73dbc00060c29c8000608000e901642c801c08038990170c480020825a2d000be080d00805b3d000900800e89241400d2083a987000040800c01b9c800400813b7900382880500800fd9001b288046020b8c02960807295007990803a08000b57e5364800208000fb023578803c2d1d600072160bec0004ada3fc001ec93be8008c0f9b20026e080e0d500102c822814b0d400aa080002f080015b33e7a1004801e29000ea0804fa5000b6c802287c2e8001e8319e4000608019310c7ef080060817afd001f44801201f98000300802c870032a0800e08016e500c7cc805a0801bd7005e3080760ddcc4008c099ea40016080152902a5a08036485c7c012808041590007048102081d9650002e0807e08080470004f480ca22cd1000b4080658d005f28819808009f7014b088002afc18404b40865aeb0001d4806c,
  0xbc853000265ddb94001e075f08000c08027a7009c70800a15aa3400da080177b00908880e808368e70004988050060b18009608010033692bc84ea08023f3000d98840e11fd54000c0802a9700ec048008b9d57400a008000e5051d1480ae08020ab0033a8800203c91c003a08006fb003720801aa186f40006080fbc5002f608018080024b0892f08028080789701206080660a5b7c004e04624800420804445010494809001a01c003e080009d08000b30184e9000c080037300bec08012125d2c00307ba36c01540e0d3c052a2d76c0019c080081501363881200811e9300016880260816f2d000ee4805436c274003c0234f40078080994700200c8012080436903446880780802231004588800409459000262d15ac001e08001df08003cb00aad9002e01ba8c00387b4b94001008000c12c6064800c2c0f940002b1f740002808251c3000090801e,
  0x80f26900052880300800c8929395880180801843014e988014592eb00024076f88002408045af0098e0802208043e700183c800e083b94b0005c0807608000c105a12c804418742c006420b77c008c08048f700d33c802408006110139c4802e080015d03b088806e080161901309c801c0300cc000203c7d0002a0800053080033d076d75000a080d67b0012d8804e0802d430194c4800e065c3000b21b342c000c046e54005408016af2c8aac805687db400028085038f000150802c080016108001f304926900180800f5902abd8805208013ff007cd4809e080080f32ac888006080d4a5003c1c80acd63ecc02420802fdb011020825c0a75c803e6080075502cd948004080634300204c8018088f89d000024803612aab8002408010af3355b08020060c70003608005996ddbb4802e05c6e8002a0800f950082bc80240815f85000114800608000a7080010f04140100680edb9000a0447bd000740373a8001c,
  0x1f7940012487b780048088f5c10000d88032080132711df2c8010080064101b354802408102f5002a2480060800851189ed080083cb140005e0a58c4001e0801a05092538804408027af001540804e08011c3004c2480d601f4b8008c5c156004b6080d2e9003be481c20800bdd0024d0803403e238006e08029e900562c808e08000e502a150800c246528002408009852e88d0800c9ca5a800063a05b4005408081c7000bdc805a08046390033f080660836c40140085144001e080d235007ca8800408005b3090d2080421da1d400bc07b8e4009408451c00140801dd70081c4803a080309500a0208020113d20005e41a5940012858fc0003e080007108000fb0525c500580827d7f00039c80f80801ec100187480462bd658007808000a3045b288014080003b0f230081ea679b840014080037734394c86ae0807195000a788064080003508001b10a91a10012086c14300006c802a,
  0x8000e9080021d01dd2501440803b7b022914819a0800eb1058f00806a63bebc015c085056300006c827608007cdd89ee880ce08025e1000e848006080031313c82080060d1efc001e080014b00d1d8c0c61fab34006421d764004808001011a26ec80ae08001cf55090880240800b3fa5af5080080801391008e00800676ef8c009ccbedb400be8dcfc0005445b808001a080051103875c803c09a31c0004a2ef4c003870c90c00120803ee100c4d0801e080385302f2b4806a080048b00f840807408002410313a8801808016af0deab8804e0b05c4001c080010faa3f3482788f5474014a40c190003a08011593b43cc852208095ad0007c8801402ca5000120800fad512f6c804e0810549004c908018080012501e100801c083f18b000558800808000b50800223019119004e021c74000604ffd000600807500070417bd000120802173000a14802608021e50c7000801e322fc400f4,
  0x800ac1697e5c80240804d8300037c801c084d40d000084801e0800dbd0033788024ace9600050063b8000460800abd050754805a080595d008f4080420798fc01ee0479200136080ade700027c80148ee3bc019e020fb0003aa0fdac00e40805bc900bbec8002080a3af00091080306ba0b000a6080061f026e5c80620802e37003ce0803a080464500326480180801f0113abbc8038080214f0b98fc803401bdbc0092022dc001380331d0023e0800e8f17670c8030082192f00009c80f2892c70003c042a48034e08002dd0105a480cc0804e4f00037480d220ee400030244a60006a080013d32358c8024080022d4f179c8018080351700e91c803c0800301007674800c4db05c0012080003b26fa60801a272d94001c4e2ea40038080006108002b304b455005208223e70010e0806e25fb34001c0802849010ca4801406de64000a08053e9002cd080fc0eb57800ae,
  0x695e04010801bf4c003048ce8402f8080035f062bec801e031830000208006790667ac80100394d400b008008bdc7afcc80285c2cd40068080076d82a8cc801019bc5400142c3804004008060df00153c805a0466b0029608154ed00049c8192080ac450014e080280800059552ab0801e0800923076bfc8012080038fa09650806204d30c00160258000086080caed004fe4802203285000b008086d700061080dc055068004a094bbc02ac4099c400824fb2e800f80f3fe8005e08019311495bc80cc093f84003202d800000c080fb9300246883c008952070000288078b890e8005808065fb0024d8804208589970000548036080035f004a5880240899ac90000308036080073700a74c80484ebb8c003e080106958ee38803a0407f4004a0803d190117d0800a100003d4b52ec809e080254f0082c082560800d8d21e5448080080b5bb0063448078,
  0x9c2380054242e400060080d15d00148080180800bcb0027d0805408006bb01ac1880300c8cf80022bc14740044080137b0018948030081008d000cbc801c26ee3c00ba2279d001a00b725004b00800f6b004e70801601c7f400140801cc900b3e48010273ce4000668d8700044041cc8001e080197923de8c803c86839c020a0805b87000700800408002953da598800208015b501435c80340838b190000cc8008687694008e0809247003ba08024082296d000288805423517000420656c4010a0a8308004e08000c708001a3098385001c08002dd3d7b74811c376ab4005408af7f900001c804c30de0c0018093a74d000024801e0800f47005e20801804d070003c0803d030009a8803246e24400be1a0118026008002abcd7dc8815cd53e20008e0203dc004e08010913ea408808408377b30001e08030cc3000001808008710add308092,
  0x81374d0038dc801a08001a506688084f80800c3102323081a2080b87500069c800c0800053090dbc801208029d50035d08002080357d040114805808003d10c3ffc808408001b109996c80140800b990559c481bc080010dd1606c82040809b9300058c800c900dac0016080006108000ad029d4900300a2ee8000291d6e4002ec407e80036020034002c08005ab026be48016100006d506b08804a080030507396c80046a6a6400060814500012080032b01149c801208000a7108fd880ae0802011008e8c8030080994100489c80c859b574002808044bd000aa480aa14b91800f60807aa100dc9c832e0800bfb0312f0807e080c7670001d483a808000470326348050083f5ff0003bc803c0800371004cac80c40807e2b01395c80180800a6f18e424800814b484004c1bc44400a40800ddb0010648024080269b0270dc805a080059303195880060800d8d0031e4806007cb140016061f50006e08115e700014c803a023dc0002c,
  0x811d770000ec803004b26c008e08026350bdfc08080080005902e04080e83b8fb00156080793900026482b8036aec002c080127311db8c80303e3cb400120802fb303a7c8809a9c5c940054080cf5f00114c803c59c4e4000608018670126488014092f09b000010804c0800e87017778803e08016af0033dc80ba080019108002ab0181a900420cd7f6d000004805e08005650bf1d880ec778510019e08014d5003f2c801e05178800a0080585b002478808408986c90000f0803e0d53dc008801b75c021e080038f230d9882d4080013300dfe08164082c72b000668804e09dfb4000c05288c00a040d4540008080c8e70004cc801608007510026e8804808006a35ce5d88002080023b080040700fc15003a080075700a260801a0804e1d01972c801008083570002ac8030020e8c003e08014331eb4b0801c08004a94446a8801e08004c70294e480d808000c7016a4c800e1782d0003408a92e30000d880442943400046,
  0x80003b080040f101bf900060800cf10089dc80ec080552b002a1c801c08004e10094a4805408002b3099aa4805a0344a0006c0803a6d002f58801e08000ef04e804806c02688c0006080c71b00037880d8032d48000c080060707f1a0817c54356803124df90c00ba25f970009617a94c0028080041b02175c80560800b1b07d93880040803c6b001320807e080035b035ebc804408516cd0001e48028acb924000c083fd3900003c800e08059f3017b28801009d4b80014081039f0009b080940800a6f038e38803cab7fb0008c0800e6b0f10e8801608003a944a96c80ae7ecab0002c080490d018458839a080d933006144801e080116f0136c8805a0d19340048080085d5ddb9c80c811a8a4008a080122912e4e08016072cb401281f4c3c01aa085ff00112080644f001a648048080290500b2d480144b094c001c0821ca7001074802408017e10047dc80260805e2d000fb8802a01b664006c,
  0x803103082a108026080167509ae7c80240800ffd0c0ff480660801247015310801e08004a9007c4c800408000fb02f46c803002712c001a084309f000238801e080043f00820480060801c73012dd08028080085102478080a40f9d18000406fc9000ce080017b011d4c800484b0dc00600815247001d34803e4fdb70005a0800e2f011a94805408010a5008abc801c0804a89005214801e334f8000d25a105c00441734140048095d2c022e37fca80282080161302af7c831808012cd08e25c808a099ce0001c48ba48000e343a24005812ca5c0006088ddcd0000308024080457d0057188024080cbc3003480801e0802ccb00210c808c09cd18b00001480d608031910226808012944574001208002e30778f8809e08005fb008f3c8096080033d0155b0802accdef4000443a9dc00180821b7b00024c8018030f6c004e0809749001c98801eaec5f4000e0be8a00004,
  0xf8f7c0026080bf4d009520800c0253b8000408000674117808050ad8160001603b9ac007202bb3000060830aaf00047480a801e60c002038e8ac00907542ec008838a48c00120800233031fe08068d87c7000fa08082f90013148330080357b011694800e0800b2d0348e0801e8024cc000c08001152617c4802e0806fe3008bb08036080096b059904838c0f6c1c00060800347038060800a0bd384003c0809cbb000cb4809608014b7001f08804a080eac500610c80a20804c2100031080280801387003a8080300800bb9014b208056080020b00c89c805a08001c1080025f081bc10072080085f0639ec803428a9f400127d1cf000120803fbf02736c802c065d2c0018164f4400720821ce5000a4080300523a000160801609000bc4801a0810f5b000400802416f6180076080181303b6048098080501d0018d480ee080078b02eec081ce0e001c05dc255f9c010e,
  0x6712f000281fb3600048080102b0020d08116080287500474481c80815a4b00073c822262cb9003f604925c001008156bb0015548012087a4bb000060802c058eb8006a0a64c4003808007db0048148028026cac0102374310003824a640000a080336701230c802a01a0b8000c10adc00084080550d0100f8806001b288003c0805dd3000f00803c26f4a8000e39f8440040b47efc00060800d8b426de0805609ec835000014801e08001df201098800408086ef0030f080d28e4a9c005406950400601a03ac0012087422d0000c0804e85fc8c002008009f503cd2481fe0800503615a7880160801b5900143480f803736c047a0e8b3801c808004456486c88054038a20002e14d56400540800c110026f4801871529c001208051a702758880480801bbf00dcf8801e08001f3080033d04613500304aaf9c00120800bdd1194a88006,
  0xce274000208d487500003880720800a6f07dd4c80045ae0dc003c08005290037ec806209f1f0004601d9ac00660800c89003bb8800c0800a6302da2080120ad0c4005606fb50005a18a1bc000a08062ad00ad288018082d88002034034800782000007299a38801e1792940042080a31f00200882f80800d870067988170080033b0b5a98800608005031e00048022080037100fa38801417dee000041509d8008a08006d97206b4800208005f3002d80803002b520000c35f608006005e6d8023408002594397e083f406b838001208638ef000054803003f87c002a0800eb107db2080080807ba900b5908028af26c0001e9c677400a8080019100d4f480360776b800d208002a5029ab4807e080bef3009a6880020226b40046057fa8002a080224b072b348002080080f0e7dc080120800e6b05852c800c0809acf00120480061759a800e4,
  0x80b201000dbc8060378bdc00ae1247a0004a08005951b1bbc80c60b15800034080060d004d288012080015b18b85c8048081699900023480247c6d04000208000610d5c28806405bd1001585a8c20022608002dd0282cc801e0801c4f002b38806c08008db009e4081340800371005c088364080032b00e2b080f204ea0c001c4c4cac000e2a06f8000a0812eb1000204803e081649b002fc8804c5c9a900078a5a8c0006224f42400220800e750244388042082893f0004d48032696dd0002a080009d080015130fd7d001c0802197047c1c802008e3dc00284d853c0002080e4b50031f080100803eff00de90801a0805273007bf48072086c7930000e880341b52b0003c0800a6103abd880300807e05001008802408003d102adb0803802288000d6080037704992c8474080f6eb00195c849a080065503d91880640decf00030080180701e69080080801b4f08f380800672f034001c,
  0x20ff880006097224002a0ddbf800180800655005358801e8d7dc400723e28780042037cd4000e8c5588002808daab9000048800208006655eb8fc808a080302900e4a08016080082100adac804e089088001e16203c000c0c45cc00a80807d3b001e848048081898500021c811a082ca91000b7082587f5f0000d208021af008c4c80260805ae5004f1080940800515006a0881a008002ef0059c880e408051df000f20805821a2f0000e1bebf4005a9507a000c608040b700893c80240804e79000874802e08b4f85000090800e0b8c2401420aa1900018080066512d6e08054080058104b7c8800c0800aed05da20802cc00028001c0803d79000b1080928d50b403e42046a4001219ac0000be08009eb1e56c4803008014b10388ec810408007e101bbd4803408002e3a33e548056080090519be3881e64707f4001208029a70170d8801c0846a0b0001e08012,
  0x802abb00501c851008005950033cc82e208397db000408800c565680000c08262d3000b8880620800fd3027bb4801c01ca04001408087590031cc805a040cd0002204110c001e08005650165f0803228087400060922600006218ecc00120f3ef00082080f0430004d4800208001bb00a5588004080a3e7003d2080681b4cf0002a0808ee700216480040801fff139eb4805c0804609008fd4800c080047f01139c801e0df1c800120b68b400303cece400060718e8004e050674025e06d0c0057c81cf280084080521300d640800ac02f04009008013c300225c80140800c8302dcf4809a0412500096080ac5700816c802036740c005801995c007808003f10073d4802613b028000acf5454001408e2c4001604707000122349fc002a03c4f8002a34fcbc005a080139f002bb08008080025f046ca08064,
  0x800257006798801e08001df07e6e4801e080029500ad708062080094900d01c80163654c000144df008004e40bb74009008308f500047c8006080099b001f7080405f535000142e53b80042080008904a534808e080017f0f598880080800617081c58804626e95c0108039c84005613f0d0021c086412d00012885200800c6d0a3bd880c8080644f005fc8801c0803c65065df0800c08002cf0986e8803e090554000a08006fb00f7988008080080526e8c880040800761248670802408046b1002328800c0851da900021080ba046d0400360801e710014d080021f385c00040800329030384800c080422902100c801e0803109026610803e0805a4d00bdd480ca08010af03438080e420d408002608014450023b4805e4cbc90008c132818006408000c50a10708014080321d0161a8803c0800b11021790804602c01c0074081dec10003d4800c08a434000601c67800de0435440130,
  0x28e9ac000c080025f0476a4802a05baf0004208020ab028654816c080023301f32c805a9aaf400090081736f0021608020080042708caa0800403f49800260802b31005354802e080044f1ee670803608ca3df0000248060081949500108c800208000ef047e00802a531884005a07cc48016807f29801ae05ac0c017408342130007ec80c208000671b4960804206031400100807039004344803e080025101d0c0801208044c90179bc80782fdd0c019c02c0dc010408581c500004480962c8cc000340806629005178804a080e2ff00047c801e0801693015e18801e080082702cd3480282381940020080060710fd9c81a20c5c58001801c968002005e0e800100800de506e7a8827608020770f4614805008044ad038cfc85020229080038140ae800460220bc001e0803e05001da0801e46a5ec002005ea740072047240000a0ff45c0042,
  0x800f95208a4080240a42f8000e0808da70135348058db9d2c006c6e09dc003603b388003e03036400420802d430274e8801c758bb0021608000d307347c8168095b4cd00000c80e40ed864004a202f480054a18d9000a208002f90cb674803c080085100224c8046080006b080018d030c7900a40800443019520802e73f44c005ca4f1d400c6080090505cf80803a079674002408169330001448090c0a434001a0804e35023590801e01dda40054030b840046039c0000140566c800820800e870722948176068d680030080059f3428f884c20acd2c013c14877c004e0802659000bd0803808040a9013e8080340e5a8800120802897000ad4803e6e5208000408117ad000210805a08781c008a180001710078881dc08044a10004d080340800c7701d8f8804e0b904c001403706c00420802f410004c0801c076ed80026,
  0x8001b7194a9c8018cea83400740800e1d10a75c801c12ab0c00c80803c0d002b9c807808002f5134524804c5cc43c00627218a0001608002d707a93480ae08000975a5d18813a07ad7c00600805ed9001d8c82aa08000f1d5fed080300b8950004a0800eb70e983480120de0080030842438009c092ba0004c080013302afa880323988fc0180085b2650002b4815a032af000320802f0b01fcfc80349718bc002a080033509b85081760800c9504129c802e78ce58001a08019510573dc80220800035080033b05b71100682389c0003c08002b311e328800c0815a0d000190809a72330c0054080080f26ad8c80189458dc009c0800b7b00aa0480fe8221d001e608002510624ec81f60802ae30047b8803223800c0270036df4003cb0120c009a086c865000108800208002d7083b6c801c133f14003e0812d51000910808e74988c003c0fa584001e,
  0x802e01005a14803453c36400320808d710018e8800608996c009022de24000a080082101d56880080382e8003c1445b0008204a22c0026080074b01c18080a2d36f94000a08000b3032a78802c035f90000a08013070084fc801201e948026c08037a30013c082e001b90002e40847995000338809c080a577000e00804204207c002222d7a80062080152902800c803a080016fd94400800e407b9c003a02e290002a9d8c5400543cf0cc002a0800d8d06c660805aa2c72c00541d7f6c001a081b983000190806602d1c40012033d6000b25d6f54003e080b68300104080041ae7b800140800b9b006d70806a0801fe714ef74801e0e71800008a51e700028b6fbe0003808030cb008050804c0801ac91442b8809e02c744016e580f00024a0a0e2400de01bc30000c08004c7004b188006,
  0x22a400050080116901c0a0800608a68c70000bc8024083e31b000244802a89c8d800761d6064003e0800f7f0605b080b208efd4700003c805cd0f0dc0006078aa8003c05abb00018080112d0310c080281a20b001ec08000e9015cd882f4080199300eb5080a807a820003c080026b01ce18802458896000142f14d8000608000e302bbec80c604b9a0000a66fc8400020805d7900039880580801951011e98830808009fd1175988004066480007e0800eed0144e4801208005990977a08006080474b00086480146a735c000c080017b017b9c801c08044f903d0ec800eb8b2c0004e08009f700c38c80be0796f804ee080293f0da57c804e080121f00e150802201bc84000e080bcf300a6d0802e06cc9c004e080102500139880244b6c900002a495fc0048c69194006a0836cf5000198816e080044f005afc801e127e30003808e760001e,
  0x8002834e7980802c0a1c33700000880c06bd2c8022004bd680110080023b01b6e8804e080166f1070a48010081c745001b24803208001cf027908816608002593865ec83c808c9695000014800a0821d85000168804808030290032e88084040da000620e41e400580d45bc00260801697007de080040377e800480804fdb004578808018ee280046029fc4001a8e36a8000408002810a7700802426968800a44235f003be020a6c007208089db0019b08032812224000608026690006e0801e176524001608033cb011ad8800c0811eab003ba080140800f530e92a8804e039f1400de02ca200046080f503001cbc800e0efeb8009a08000a708000df09fc25005a3344d000ba08062ff0200ac819a0402f800ca080017f080060701bb35008a080089b008dc084f8080e7890004b0812c08009ad049188804808084830003d88008180000780a188802a080345502fc6c80604217bc0082,
  0x5dce1000c0514c50000208003b900e6d48060080028706d45c80900875ec011e08025f9009e7081b808001c1136b40815488c098005003ea08010c0553e000140823657000098805e0805cc30056dc802a08001670510d8816420f62000f0080061f06d600808401c808000c0800abd00e360800a4d946c004208004eb01fab8801e60bf94009e080002f57dc7080f6a84a840082054d20000616ecfc001408f796900001480462ccd60004808353d50003f0825802e02001102d6d400484a941d8000802d1580078080004708000710360b900100800d2d1508588026441634001e2bae100060080d0130013308040080628d0006f08038080038b04f8e0801808003550303d0806421eb380198080115901cbd88032088458100008c803608003010800755005d590054080035f0055408010080013d080016f0cd9210018021990001e0806467001ac48038095fd40022,
  0x8002bd009684802a0801b25007b90838a082e4330000b4822e08047dd00132080321b8ffc0036090db93000010803cdb3ab8000c08005db030500801c0800115080013d014d19002a08099e500087c80140804ce1006ee4801e01c8100036028c2400780804c150058c4805a080128f0cf4008022037e84003c743d540006080149f006ca8801a080087100cc1481a219a040023a03dddc00120801a930036d8800808160330005d8801608003052e93d4801408284e100026c8048a47274000c08001df012de4801e080501b009fe0807214e994009608018f50736f0812c0806191007088808208f16c010a0808ecf005360801c08037ab03403880420cf3fc01d02261b4006a0dad30000210f14400dc4b1914004a08012fd00746080c48456e800d208022670e45ac800233acf000420804f490397548022080002b08001251d8729002408003ad0044a0801401f588007008016bd05be7881a4,
  0x8003050174fc80b006fa540016080062b32d7088006080221b057654802c080050b02e93480be080013909eb0880960803cf100b154806c0800d137df49c80ae71ef68003208087cb00039480060800191013ad8804622824c003e080224b0052a0800a02876400140d9e5c000608039a10025b8818a661044008c08000b3061aa483360800fbb0014c082b8083945d000050809a08001d301545c80260801da701b290804e0271dc0046080010100ead880e408010e7027360802c0831fcf0000e8802408622bb000040801e027f940078080063d004f1c8016c7666800ea652e3c001208002ef08003a9005d31000624aa4c0018080040701a934802608041930378e8809a0800869009d5c8030080024108004250065c5009608037f305f1d8810a08000df01015c81081253e400640800151052614802a08001e7d37d488006cdc1ac0066074cd0001230f4bc0048982f5c006c080085f197a6c80c60bf6b800ea,
  0x49e330004a01c9ac00a64d7e10000602fa6c002603cc3800180801df9019c288042080352d008744804009e784042c08012bf0016448246080c82900012080481fc0b000389e2be0004e080597501a87c804208044f9041ec0803011fba0000c1e8518003008113cf0002c880d20c29e400d208000b308002cf016661000c1afc78000606dbdc00ae1556e0000a0662dc00300466ec00600800a8bbff28c805608054c50046c081d40800e87000f58801c08001f300e6a080f21e784c00e4080149f00a3348036aa0e4800040800a398d8f408066082d9a90000b48018080017f00df8c8266080030500b8e880f664565c02200effdc00b65b64e0001228987c002a080062f05afc8802808057e500697880129a9134001e08006fd3197b880241bd6b000629511e40016080440902d180802408001b75d9468802a3f449400c0,
  0x8008e90020b8802c0825d03000760804609b8bc010a080024b12dc00816823fe3001081dc3e004a8080f2410020d0801808002830f7560802603b1a4001c0800cb93b0a24805008024b500097480120909680040080365900130880840803bb9001fb0801a0804e3d001f7c8022080728f0010988038080002f3a6088804637db7400c60800727073590803809af363000020809c080042708004c10070a900042bd82000540241c800600cfb8800560a693c002208064ab0007688074b0482000120b6b4c005e01ce0000ec0afbc09000008808208032a700071482d6080010d080011b0238f90252094dd79000024812e045628009a45f804000e0800b8d01883880960c7e9f300000480660800c9d001c7080ac0b71f80026080201100ba7c801e0802f0003a0801459008ab480322c964800f602081c00a608017231476c08030080062f09d920802a342b64001e058c500090,
  0x8001854cbbc4805a0910df1000048805a02c064013208000250800125065e2140140553a8002e080587300b64c805608002d700e650804011ca9001bc740d780330030648003608148130030cc801a1c988800600800d4f00abb880221127ac00244152e40068080762d00aacc803006f154002e036d20001e2a7224000e08003017c1a88802a081598f0001c4801008019ed05067c80266c9e380090081bee70009e88060080052701ae8880a008965800b60800d2b88587481d88fdb0400f808001670311b481240c2d84044a08006df0087008044082c76b000068805e0800eed00d794801402f4ac00120802a1d001f90803008002950bc6908016399234000860c25c00a01cf1040048080011901278c80143d7e9400a0ae504c000e32f680002e5deea4006c01f344000e073310004206df1c0066080166f0321e080f4,
  0x101efc00101dd90c000208005e700c508806c0803f650424d0814e9838ec0192080f827003630801a1dc7ac00de100000d5a790081cc080006108000bf0c8ef902ae0804541040bac800a1cf128001408007d3003cb0804895fec0000a080285d0032dc80020801d410224f8804608016930d15a4804e08007e1576c008144080759700c79880c601efcc0014b1ec8c0058d3352400021ffa50001e08009073e0924803a081208b0023a080200801f7b0936e0802e08000610467ac80020801609001cc0801e0815ec0076083813d0001c8804ad19024002a352990001e0800be91b811c834e14e80804d2082d2450004a48042080002f08000c513dc11002008553730000d080e84ff860008c08008db03d588806008005c900cd288016080124100eb2c802408007db06e454802008512e10000648048080016700c68c801c0805f090107ac803e07b8f000a009039e700003080500800bb9096a30807e0917d40004,
  0x21730001806d36000fc0804855008f4881d40800617775b4080be6b9a6c014608022bd0011388028080146b0855d8806c1b37b0004e08127d30008ac81ce023e980134759c700190081c9d9000690801808248110004208008d3fe10008ace4dfc007c985164003c04ff44001e08002dd011c708008123ec000521a894400b002551c000a08020ab069e888018102a680062080060d012524801208011f53fda9080e48f1b480024121300000a1492440074080038b0fe89481d805f4fc01100816d7b001724820e0a1478012c04c2c000120a52f40024b10264000608017950d84c8800e08007db4e24bc80dc0906f570000248086080036d00a048837c95727000500a8a70003c08020e700179880226b1564004a080161501dc808036b27024005a023ba0002808004cd00bfd080060807b2b001cec802c,
  0x1e577000184d93e000361a1e0c001e08013bb043da8800a080097700311480da0803eef001130813608000956d4afc810808003b308004a30075fd0096081756d00088880f00800abd8ec00882ea08006c50321a48046927138002655f9b4001e04eb80000a0501fc000c08020630007bc801408003a90461cc80401735ec00da0800295341708802a0801a111826cc814a08076210049f0801e2ea0e4005e0b85a80002083a1b100008c801808168bb00025480466030a8008008004490190d880c408007510116d0843408107fb0000e8800a1e162c002408177b30004ec800e0800067083710801e92981c003a0800119487a40801a0802ea5006fec80f608011c33ebf6080904b010001f610ee4c0120080e3570004bc8024080001f9eb56c801208000d3027108803e08033790080a480c6080ba5f0045a080100803a13014ac08054227b38008c0801aab0026808058371130009810eee00048,
  0x39dd68019e1cd5dc00dc565854000621bf2800560829a6b00040c8022083a3190001388050081f7e1000d1880ba2140ac004e08002cf03b9f8818408001b100e2e0801215bff4001a41bb980010080035f0165a881ce66528c000608006f7191280822201c974004e038ee000740814741000ef8801808015cd02ba7880c06dfbb8001e035104005408023f9007b148010241a4c005408012af09156c80662258d000181000025d424a0803636546c00324022b000040805f6300faf8805617365c00460802f4101dbb080b418f8e80438d3c4b800320bb2a6f00000480067eb93800060800cf700a94c808a92153800fa082f3ab000054807a08004a30190008226080026900bcac806608021f5007b18816a1472b4001e080085f00a5f8801c0804c0f0227a080c6080033b01c23c805c1006c4001008004633de984801a0800943001a78803c,
  0x800a7f09e458800c08001610a6a20806c0ac828006408001fd27eac0803e07d96c001608001df080052f00a5a900360801cf90062948024287574001e49ca88006c08000531623f0808a080115f008b7480180b61cc000610f680007276a42400bc080040f0124b481de115f0800bc078bb0009602a0c4002e14794800440801aa7008ba0800a0801d95005484803c0800e355279c48012bb8e10006c037ff8000c0800815184d40801808011ef00ee508086943774002208ae1bb0000c080aa2a62e400d003fffc005c106f84000609bda350000088024a41f40000a0800c8903b15480300808f710001ec81162b28200054af410800d8029d3804740802e0704a060804005052000a80802d9d0023108062c0ffbc00341b00b4002a08e4100018085d8f50000608018510870000c3071e8004208069e3014ba48026,
  0x80101f005d98806c08007ed0135408264033ab8005408006230fc1d0807c5158c800fe02625401d2080c41f000858805479e390000808031b1014c80808e0925d1f00000c80960802f75011f888008024a18001c22f590002401ac8800140e3180002e08017ff008cdc80e00c94cd5000004823a08007454a4d10815408a3fe5000018801408009850bdfe080283f20d0000e080091d001ebc802e896178002c080016f020200802208002f5006354810201cdb801401c1ee8001eb17c54004e0800071080015b252461007c0999d9f000018804e080877f00198c805017bd6c0046a4baa000e408000610800287039f19014a0800b6f0048b482360806bbf00cd48804c08049e100c6c080f001d2e000140807e47014848805e0801f9701a3ac800e8bcc60002ea9121400620806d99000ac08010079b600042080443b021bac8074370564006601d9d80138080871d002e288240,
  0x801ecb0334c0802241351400123c4d5800080abb180006198b8c0054b27b3c002e08008210222a8809c04c680008c8769c8006c08001191541508006082f1cb00022c807e0800c3105d63880b808003470c4638803608024af0020f4800e08f8aaf000010876cb629c80014093950000a08046cf01c9a480a20cbcb8001808f2c3b00004880ba08000a3080023b0dcd05004a080022301ff00802e0961c29000024806c1e4be40030080002b08000599823450026661120001801f010005a082d92f0006dc8006080089b047f5080820800bb907ae74803c7b828c00140800251009244802a0800119130da880040801337001e308026036b2c003036775c00400800a31cf378c802c08137d50000bc802e0e86b0009602c16c0032080007108002ef062a41004208a3f4005e0813163000d80808c54b76801a801e19801320883f2d00005480620801837003790806008dcfb7000010800c,
  0x99264000e080271903f100801ec0d5a4010c08011fb02fb448012080041b7925e8800cc2f4f0001a080fa6d001b348066080010d3f7910806c0803bb901757880400936180546080032b042924815c080026b73aeec813406657400180800e2f002084801204ed180012080051500b2e4800a40d0a00002083bd89000154804608001df080030100f4b100080800161011ec0800a08045e30021e480240af284006c080031d0c182480d20803f4102b8788024200000b267f6080680800943010eb0805a4be14c006a888a68002008011ef09ecc880300800b9b033fc8802a01dac4002a52838003dc0800067080032907c129008c057e9003be01fb0c0036034bd8000803eb4800520f9234001208002cf01df10806e103c540016081d63f00013880300834a15000078803e1516e40034041f940092080002542d88080c00805e210016008034092988000608010c9074f7c8026,
  0x8019491b6300800c08034af029568805a0801475002cc480a274c5b000140801bd703528880100801655007518802c08038ff00fe308028080169f00ae00807e19f91404267eef2800f8080bc7700249880ca7b3fcc003e12f8f8002408005cb8d4ab080100d72b000180800257023ca0800608005179a38848038100002f08000971d395500cc0800c1100c3c4813602412001320379740002028738005a082ec5b00005c80a608023ef09f5e8801808005a7017628802a69302400740801d0903a99480120392c8000608009052d99648012081f2ef000308802e0576e40054080e53f0018e4803eb00e48032e0f965401f401f72c02e60845121000078804a08002650ae7248010661c8c007a08010af001640801c080019910fab8806e2ca844001e080bd1d0028f0801208003a10774a4802e0805dc70085b0807808017f5021780800e1b89fc004c0367bc0038076bc400a0,
  0x8001fd0933348046362ac0003ccca908001a29fc440022079e90000614f6ac001437c46c0064232dac001e71a468006e080079f682f248010da57ac00080802ea304fa8c802a1969d800042f5bf000480801247014fa08018276d50000e0803059062b54800a9b8140000c0809c4d000258801e1f6d64024e08040f9009b50843c3eb1b8003808033cb0005c8809408007f79a08c0800c0824a73000078802a1b24e40002231490003a28b8f4001208032e90063d8800c0803df30016e0805a08023f900cf84800231b3f8027c088139b00005080540800bf52fdad8802408000fb196400801c2bd7180066081a2c100092480200858d7d00004480a2c176f80004053b50001e0c573c0036763398002405cb80004a0802beb000a1c8010019ca4010a0d3da801980829a2b0000e880241181c000a0,
  0x1408380006859e54001408035c30070e4800c0c826400a60dec900002080bd8b0019b4805e08071150008d0800604d88c002608001f7083af8806a2a4a34004e5d33480014080260502d9e0804e08011fb0134fc8034192474003c084634500039c801a02ce1000a001dfd00036080366b001f1480960800c6d75b928808a0ec61c00a208000e5013d40816a2aa754004608001b71fc26080ba1e3264031e0b19f00270a65d500038149b600036080143b0495748060083196d0004f4803c080071f2cb1d48018103b4c002e080010f9061508002082089d00080c80040814c3900011480620f6aa000c0317a2000543bf5b800480800a757d82c8805206b67c001e0800fd30206b8802a08001af01d364801e0802665009b5880080802543004478805208002ab012dd4815e067be802c407e64005a00a888000420800aa902bc1c8018,
  0x5957ec0040721914003c2d966c000c081e26300038480120802b27000948806001f0c800380833929000118801e08b6dc00700801b4f002244804808031ed000c9c8152084ed930000588184023eb0001e08009257283dc805a080083f025da0802a080127900a37480022fe5f800f40803c35002460803e08002390b0dec80ae08091d90004b8806408001757cd280801a05dc8c008a0806ac901fd0882520806c7300031c81d20800823002910808c1bb8a80022cc99b4001a8437a0002e028c2c001a080078d084e90803413669800a80ca878002a080065513c05c805608024cb000ea880040864837000030801e0801d230049a480080e086c002a084a201000070801c08000e908001cf0c78a9003c080059f36e340c0180800067289c5080260801c8b00173c800a08000c108001bb1b73510098080004f069200807e080175d003d04805a0802135099a7086ac08010c902ca488182080e78900025480360805bc90018088010,
  0x8001e708002f902d661001e080dde700039c805a0236d0006809126210000208024021d8801ce11c09c04d847c21400e6080c18d0001408066704ec400100813edd0008948036498d68001424d040004808047fb000430802808000352b6620806c082aa2d000b58802aa2cb9400f60800be927175880980804429010598806a3b58cc001a36521000762941bc002a080146f0014d080245450880018080aa350017b8806e08014b7017aa4808a18b458006c0800f5b002710805808001670262e0814c080502900174880943a60e000e01f4b6003c608025cf0008cc8042023f90001821dfa00028080044300759081a00d265002a6a2572c00100812701001b3c802a08000717ed0b0806608003d7142af4805a0804b8502ea1080380800a3107cea08016080031d013bb480622034d0000c04440800647d4510005a085128100003c80180800a49008f4c8050,
  0x8011d1010ecc822e080157d006060803c816948006606aee400080803217002ee4809c70c60c00c4080227f0031bc800815df0400060808209002750800c059b28004608002e7032eec800e0219100036809d7400367b2b480042a461dc00660802ba901fec8800c08081a70004308006081270d0000d48022586c20007403d828004808000d3859738804008042c5001b48800e08020b900679c805e08046270053d080da080263f000604803096c6dc06941726d400324a0b1000300814f3b000910805e0807c3100033c80141b38b4003a10000612fda388030c4abf80036087864d000024802c0df18c00be08001c10087d8800208009350061948028080018d01881c80200367b40034080009502d57c801a094f91100002880302ccfd802321bea5400140800371259d7480040806f790006b4801a01c700005a05215c003409891c0042,
  0x519ad0000a38453400c85c1d6c00400803fdd0245ac801407c3fc00120b662000906814400006080467b02b9e480460801b7f093378806808002e3005638805411d8f00016397c2c00540800edb00aaac802c088c7a900002c807c4e6444000608009a900288080b40c8328001408054eb00f83080de24e88400300800bdd039a4c800a080051102e140800c1ecdc8001e01cf5c04440540b40528080092f0ea9248008c7be24004608050030073c88044080a7d70004708036046f3400100800d0105ffc4801a0215500012852494009c084d22d000374800a0800fa1001140807a088593d000064801c08001b7373464801453066c000a0d1f58002a0800089597f5480020801c2d050d80806608002c58cbe4c800a080c6f10007208044081ffc100026880480814d550000e8803a08023b100171c80c0080033d1c679480e6087eb7700015881c608003d119c0ec8420,
  0x35f4c000205f5f0001c3d873800e0080d9570009c8801c024720007a0800b1547233c80300803ad500dad4801808000bf0394e48030080179f001d5c800c082b29700007480d808005ad00bdec804807bbfc00120800043761d8080540804bbf006788801e080e17f0024ec802494f084004e0814a17000e78816c0800047080025f13a461016806ef1003fc51c708001a087187b00016480e2080010d08002ef00eee100740800067080022d0a0259002a0e9d940024080042d04ddec80ac02db040008080080f034244802e15742800420802f11025cec80620801247010ff0802a0800aed76c514801e0806c2900370080840801517015ef8806c080090742aae080183b2bb0000a067c5c004a03fe980034081ba000680808e6900fd10804008004eb002d3080904bf150017408046e5026cb8824039bfe8006208038c9000694837208000ef39fb2081ea0ee14c000c080108700b9948032080191b0314f08060,
  0x80269b026b38801e08002f516524c80b408002877245848014af12ac001601d94000240800239011e38803c28a70000021719d40048033cf40034137f6400860802597002708802201b2ac00060bb9980024599820003008001e709b400803c08007d3aaa1988012080260f0013ec80620953d6d00002080460800fb500b6dc802c0eb3c4003a4a125800621b4ba400e207df40000e0802e9700919c802402e19c004c034b8400126aaca0005c080154300494880a8057608020a080e66300042481060805dd7010f0880e40810f69001ef08054037f6800ea21f7a400420d12b003840801669007188802c0816aff000bf08060080003b103d90800408961ab000018803601b0840020025dfc00187773a4000a529d28002408000c508001a5143af1003211d56c00224d1be8007433fc400004080127919c2a880d2,
  0x81a8f700096880523c4d940044bf270c00181ad2bc003c02bdd4003ada8ef0000e08027b90468c4801c08496c30002c4803e0800a5782fa20802408032ad00dc78801c080094f00192080140800d87020768803467d8b0000259b27c002a4f53280012079c3c000a080085f09be8080260356ec001208030fb007570802a08016f90009c4802a03a49800420db00401320803e5703bc8082800800b5702a48081f408ea7d3000068842a04a75400260800977009f08800a08079b70072cc802408015f70b346c8018080628d0038c48002080032955eb78800c027bb0003a080011b08005e700e9350020023b4c007604c770002c080013303c328805408006c50034f0801e08019ab0031348036080266f0029c8802e082ab1d000b34800c060a2c013408aa89900004c807e0881b0004008005650219f08006acd97c00780965c4017608069b30117f885ca08053ef014f8c80be,
  0x8012b5012de08048915990003c080064110b978802a945e04003c0ca71c00080810f7b0009a480460aaf7000c062adb000960800281030e04801208264f10007e08012080033d810f24807a080bef9000ff8802e0805029014acc801a453c08002ec53c94013e08008590910e086b008008cb046f0080160be7f4001a87092000481ecdf00030426f10000a080139f002f64803608000ad08002c50281d1001a0802b97006e2c80844d0b84002a1be5a000420802c3500104c800c411be4001c0803161002dfc810808009550be04480380836a6100005c80ae0b6d1000581ae140002a53d4bc00120800161037ed8801e08000a30413ac801e0800c7722d670803c0801525000e88800e080050b297ba4801803251c008805dfb4063c080059f01fb6c81923ab2a0010210f644002a080042d13d0888074080827b001760802401a55800462b42a4004a,
  0x6beec010a25cfe800040f5430004e0a3df4002a0282c000025b907c00420804a8f00089880f009404805b60dffec00480809ebd0001bc801a105dd80046034b0c002c0801369001c04800a080004f0800071a9acd10060213f9000360980fd900000c800e0349580022078edc002408580bd00006c802c080044f01dbe4812c08711b300019c801608f1000036078b94002a0802467004740805c080099b002908805a45970c005a0cf92000062b0874004008004e100348c806224b3f0002237743c0012080025100af388006082a1e7000abc806806251c012c0215e401985611ac035a03bcb002e80801279097580801008003c7561f60802c080023b080028104c3e900a608005934d334c8084080244300236480320805281001810801802296000180de79000040800d690dc7b8801408018f5001b40809422a9e8003c,
  0xb49b08003c0810b5500065080a2021764007208000c10482688024080428503a2a0801858f9700006080b6e1000244801c08015c50066848006131d6000fe08018c106169c806002fd74005e0238f800020a166c002808002e7080080f005065000c080041b021a2c80561308700028022e00001488abe800a008000fb027b58800e08006ad0057ec805808004490e1474c33208176d70009b88252080082905f8b4810e0806cc70031788196080094d01c704801e08004a9003240801a55159c009a0bc5680032080737f005284801608093b50081d8800e5bdddc001008001331b957c800e080f0710006b08024087a3f300011880467b3b940066651570003808005a7079fa08024041df80040080062b0fe298800c0801567009600802c08016db026ab8801c04a610006007d1f0009208e93c900002c80e40521b400fc0394ac0168080143b05db3c80040803ec902634c8054,
  0x8008a51b3294804408464bd00029c803661d638003408001393dc740803008000ad04f9e0800c091278005a05835c01e00cba6c02a69320e80062080098550cd64804604e7c8002c080092b090fe080300800cc7003880803cb76928000a1819a4003e0811f4b001a98805408000fb37d650802e90d88400c81cd3e4005a080063d005fb0801c76d53800262cbec400783bce6400040d667400da08168df002e00800c040d48010008001b700ecb8810e0800a61059a24800e081ee1d000fd08024248ee8001801994800880802a9706fb58808c028a500046080021d00f30c80cc0cb5a400626144b8003ac551ac008c08007d300409c801826fef400580800a7b28bfe480260801d3500415080700c4350014a59e80c0276134e5000261c726c007809928c00343dd9f40012080bc830009d88080,
  0x29ab4000321b2fcc00882fc994001a0801e6d0248d8801e080fb2d000b2c8078082765300008c802a0805f470003b880a808001bb1fe938803c0814dcd001450831808004091d79e0804666b90400020ba2f000b2aa4fcc014603f9a00010080160f06b28080360800a8b003234800c080268f01737c801e08012c1156e40805a78837c00dad87f2800281a026800560459c4000a0727c80006080085106f84c804e0800b6500f360801458d09800101342f80006162dbc004a2aec78010c0805cc90115e080ec32d3e800a0ca7d7800ce08b16a90000a482880d317401aa0805a77018ff8812c08000ad51d4b0801608295610000b4800c0841c6500048c802a080030500c5b88072081012f0000e4800c073e24002019c414002e080d7ad00420080320825e49000d7c800c0bf05400e808025f901349482047276ec003208016e12b11588016,
  0x2595780014147070002408000f108003fb015ed900721ac9a4000a01bdb0008a0801b9d1837ec80201668ec010c0abdec00a408033b9001ad480d23e22c8003a0803aa501c53c802a08000c5025770802604d08c00d014f42402700806727001ee4809e08007f701d00881d80800b0307162880301a3e68000c080170f004c808158080468d0004308028041e80003c080035f4492f8800e15bec400120800565313be8801c0800151062c10803c0804c57001ae88014080055d03529081ba08001750adcdc8054630dd4004208010a300177080960806b890013ec8008109174000c080867d001fcc804807cbc400b407288c006602c4280042081b3c003c0a3a5c004802414c002808008bd001d7c81320809e8100910882de084f379000194804c081a3f500015c8032080b579001240802e08044ab0237b48072080017508001c90e250100b008000d339b1a0811e1375a40012,
  0x567780006018fb40001e60c33c009008e242f00002480480800017080009730537d004814d45c00620800455012980800a083426b0000b4842e0820a01000190800404def800240800151080029501554100b608054530020b48006382a1800fa039b7c00020801e2b07db90802208006070d18ec800608005e7074400804e08000e3046dc4806e0853d110001a8808410ce800190080022d1c07a080200800d870236208010080020b23a600801a080d58b000fa480460800529017f40800623ea4c00360800e090c88f88086bac8d4004c081b6a1000b4c803008019ed0027cc804e08022310062e8801808000ef04fb1881320801f0f0600cc824213cfd0009a0803d8501be6480560ff8f000060801aad01294c825e3622e80234080ced700080081984ed0d000660805d19005044800a08007ed00219080680acea0007c3ec89800120802ddf0053ac803008052c3001c2c800646bfa80024080021d00c210800c,
  0x80013d00b9ec801e0810aff004ec8801008008dd03d7e8802a23529c00b40800013080005921b2ed00020803b1b06176880180803d1b0006e88004080072717613080de080d9d300084c802c1ca65400ca08376c300007883e0245f48008208079730043ec800201b1a0003c03c628000630ff5c001c08000bf080010d0487a500060af2780092083d98100042481fe333218018a401acc001e5c5de80012080e4cd00108c8024087af5f00015c800c23add4002608006d901680880240804e9b000430801808007550e07a08064080a855003f7880380b07b83000008819e70ef64020a08042cb019618829e94c3d4002004754c00484f47d400040803dc900204c80180209dc007aa0f220001e0803cb500046c80460800a8bc75b88801804ff0800b40804bf7000c00804a5f069c00d20807bb300761880f05c283800165ff04c002416551c012e028978004c,
  0x813561000458800c0204700040379410001408006858855388018099c98008203795c0024190b9c005c08000670b0a7c801e0810003000578802208004090041ac81f4085bf3f000074805421f2ec005208000e90dd7c080200800ddb039280801608002cf00b0c4803004da84000c080abc100653480440802e030035ec8154080143b1658c480322cb32800fc22c850031208f854011a080007f02b2b8800c0800397005da08004080017505e698800c080973300dd4080083cb0b0002e08011c505fb5c8018080038b00c78c800605f838001208024a100ff6c800608004810274c880020800089024f2c80640800137080021d06f055003cab3f9c0036091a88030008058b5000f48829c053c00008a080170900d58c81540809de700266481f408012d10012c4804c129e34000802e99400b207d9100096080345504b65480623332200024167828004c08000c504e480800e,
  0x814549001884802a51337800380bd9e8003a0816417002c64800e08008f500266880be0474240014080f233000164804e0c785800284aaa38000807cb58003627a534000a0803ab7003708803e0816ba10000f4801809e92c02acb18254042c08719390001cc8072080401b012d7880180800f2508a0b880340800047080006d05ca31008008610cd0000d0802201c0bc000208032770060f88120080098900d628803a0f0ce4004408327bb0001dc800a1ee418001846cdb80008080017500ed5880b80801bf700937880263d760c00163d86900036080085d004554803e01c778002a6fafdc0016084f57300004880360802db304014c8002080bed9000cf8805e0801bd10ae174806008001910800293087b05001208004c703df38817c063d60000c05fca8067c080337f07d3708002081c74002808000d32aa7f4801201cea80048084656d0000d88012085e6c003e,
  0x801253091b00800c080021d042f1880120e0fac001e080199306aea88072080cbc300809480080803659000604801e0af708000c052240001c08000110800607187e790050049a98001cca7f7000960802ce10005f4801495cf8c00ac55e36c010e08004c1051a6880080805ba30002d8800a0800cc700e28c80ce3d8278013208240fd0000dc81a2080002b080018d1080010390080fe690001e0802a080827b001764801408ba3c01000a99ec00960658680014080049db26910803404f998006e08015b5000e9c808208003ad09ad58803602e3a400380804031007864804808021f1004264804808052930003dc8004080075500b3948020397984002a0800337080067f006251000a09b2d402060ce770023408d952f000068822c0804739005eb0803c08000710306d8800803aee8001808041cb00c12880462fbc5c0012080118100115883c0d6ff38000c0800c5b01a070803808a676f0000208022,
  0x8090e9000bb4807c0800805ae099c80541d979c01501639bc01580b9c2c004e048760005a0800683917404800a0860da9000258808a08048f7018a148042080e035000480804a04e74c0036080341b007880801e0802e37001b04801e0b6c68006a08000d314b67480062e3ed8008a0800067080011b58ec55007e02d7c800064358f4003252bce8009c0de17000ea992534020e100000dd5f480812008004630039c0807e080417700b18480420567c0004a0800bb706c65c801e08462010004708090080101f13dd7080543494f800160b75c4003808001df028a3c80540a1efc00220800a495801a080b60801d8902365480160498a800440809cf1005c808156080042700958c836c0802cdb08693c800603d8500060080035b08ae30801c097c7470000188048087a52700007880a8080795700c3d8805008063f500f92881780de8e800920c2344003a112d700078,
  0x803085001678802401f7800006080121d0015348088140d840018183cb401ee0802f2700ac2880280807db7001128807291fb2400baa8aef0009c08004a3006558800805e59800340801ec500e400803c08016d3017808806e08000fb080019103985d01660800065080006b15bd61040208744cb000144800e03614000ba3edff4003c0802eb10005d4801601e708003001ae68001a0801f97004afc803608000495ec9b880ca0800283128694800e080277300e7c8801808071d1005878801808007b500503880160800851008dfc80c2080b4e30055e8804208000f17af6e48154080135700482480b40800b47007a7c8074029c0c000c9111dc0042080a4c5003cd0801008001151bc3f0801e080d5ef0005f48054080309500479480240801ca30009b48036620cb8000208536f500010480303bc35c008471d25c0016080055119f080806c0800bcf16645882b208000b5080023b01451502a849d50400cc0809f2f000f5c8078,
  0x8006b900cc78802652cbdc0064080151f16317c805003e404001c09c2640020083b6bf00008c803a1178e8044c0801bf70bfec080900804e8b0023e0801c0b02980050080134900edf880400801a351dc958801e080025915312c8012080022d02c118803e38d7ac01000800241012a5c810808003370187d480240807fed0002948036028f6800060897ea300003c804408011a1150bb480600800cf101591c80820b1c90010e0b5bb40126055db8000c0800be105a87080087cdec0000c0800e2f0014788012051bcc0048080319100053c803a08001e700e280805c08e1b2f000028800408001674dd24080a4355738017405a550037c0800cb572af68807a0812e690019c480b8080990d000ccc800202341001bac2a7ec004e0800059080007f037e6100020823a2b00010c802e6bdcc0002c01f3780058180000d97f7e880da085374300007c80820801ee300a800807a090a8a500001480a2,
  0x80db1d000f34806408049730055bc806e0800445084200801204d074003a0800761094098803e02715400d20800aa9011db880f60816c370000a480cc080575f00c614804854aa5c01c80805bfd00f08c81600958bd500000c8314084f4401a21958580020080ecf3002b48800a080247f008ebc80120e73000048973470001808001370defc0800e4a11dc000a0facb0002a082b0c100021c802a158388004e0829cf300030c801857fe9400240802b5500837c802c0800b650d07ec811e0801d23021840800842fbf0001e09149b300001c802e4b90a80024080320901b990808a08001cd0800251027c25000e080fdf3000fe08066a95364017a08154010000e0805819695000620c5cceb000004801607a94000020800469b71544800a0d98a80012080035f27441c80500a29a400120800b57028cc0807e03e3a402169cb43802bc1414e00050080060d0076008004,
  0x8039ef00042880460278f400aa9214880454080a651001ef0802c824e88005876258800120ded14003004bb340032021400002808014450039f082a208024b500158c819c6d3824002403e3dc003c0804a0f00614480084791640028153c3c00186d35fc001a08007eb4be030806003b8f0001e1bcddc00420802e7900181080180801ec7017800803a0a092c000c080d957002934801808008e10b6b8c803808c72c005a086339700016080120800df3037114801e080c7e1006d408136080025100b9ac844a02ea40046e06c54c0014080232f017bcc80060805d6d0129d0801c1da37800020253b4000c0800a3d229f9c802a08006df7a2ef88094929ca0008a084119700003c802608079b1005180803c02a4580036080202900a0e480340800c4101f4ac805001a9e40006dc01680022080061f278c6480060800d2107b048804a,
  0x4bc4ec004e08018c1001e00802608008bf313e64806008001cf080037101f7e5002e08002f5035958800e08001fd00ce24804c08016e100738c80080801c2d056624806402b5cc0032019da8001011d4c800080a6436b000008803a0800107bbb00c801e2dc5580020080a22f0003388048c92038002e14a294005a08017ff0017e88002080179b05a0a4802a258df000300830ad3000130802e0819903000444802a08001df031380803087552000d8087a291000030817a0800269029f1c80e408bbfeb00003c804e080155f002778852e2556e4009e0800c9d189b80801e0806ff5000aac803008098b1003304800c1b61cc0070080151708531480080800239167794807e01ad2000047954f800140800ad9029150804c06bda8003c08607270000608074081d18b000728803c0803a5b003dc080100800373165c6080140a77880036080440b0025ac803c096b1400220940500002b48e6c002a,
  0x800bcf001cb0801e1a535c00560801583009ad8801808042f103fde8801203c70c00280800167080028d00bdfd00f80800265045b8c802a03a3c00010080050b0530a0801e083bac700005481f47799b4042a7f7f2802de02168c0156086f93d000140801e080fae700259480120668600024082379b000098802201ad0c002053e2c4000a0800013080009d3cf001001808aefcb0000308054c67ab8002c080121d005b70802e063d8c00020800125ae6b90801c081bcb300100880cc0700e0006e080213504e8e48048080110502ac94800a05c52000e451c858004248b454002a08024a1000780800e080033b00da44802e08000c7019398815c08063ef00039081462f729c0004a1a44400360800c73006ab080022410b4002493a0e400040800139080067f00caed0024691eb4014003d66c005e080103d289488808c08087bb00116083c608049e1004cf480ee0800067080042507513900ae,
  0x285c0000e02ca1c003001e7e4000c080065500416c808e01c05000a4081390d000f9881ec08005d5459bb082ca4198dc000a01fb48004a081f0e700014c8022088573b0000308012080021d1762a4802c0843c8700025c80120803055000e30801611c8140036ade188000c08039b30010e0804e0802d4301878c8032093be000b8045f9000920c34ec1000004809050d69400dc01989c00125bd3d0000208013c3000dc4802a0d83b800040800cbb8825d0801e080872f0070a480860815e1b0014d8805a080acf100343c800c0329d4001008005b376ee04808407c98c0378080146b03701483d22b28a00060844b600056083c53b00008c80220800aab104f70808a082bcb700008480483e6a24000e0801a3500ddf0800c0802afb000fc88078081ee930000c880120802287001b2c805e076248000208002092cda84801208004fd002de08084080431f002fd88064,
  0x8ecfc003a52a73000300800c89185790803e081711300076480462a1e780024080d655007200800e08003970565fc8046337f38005a019b6c000608005d500262880d401e5f000b8080004336978080126177fc00140800b4701e2a48114080ae710004ac8022c0763800927d4b5c0052163500002a0807e2b00a38c80560800095047800801609a34400360372d8003c32d81004a6b81dbc026a098ca1b00001080100800755003ab0801a01f1840010090894005a08006414cf9c8801807dec8003cd131000054080319901fae88048028ed800140802bf30056e08030081003f00074080181ad050001c10000250a6338801209eb44005452f5fc003008ad9dd00003c8050080017f03c62c828211a308003a08001f308003fb00a71d007208004430052b08038080403f03dcc080d608054e9001df480300c378c0020080782b01046c809a,
  0x800a5703318c804208007c90d3338800c0818199000180803208004490113a4801279ffb80028080649f000348800e08ac0eb00001c806c08019510023d4804c441564000c228fe4000c59934c003808028bb00806c802208002c51de5a880960804325003774807a0a7ffa7000008800a081165f00023482c002ad4c04aa08426a70004d0803002a8f0004e082d70700021480040818c9700260480440ea8e400280876d410001a4801202bef000060253bc0008bc0b7c004608001850c133880a840f6c8000c2c77e0003203492400160800e9500321080420800f950dc26c800c057ccc0078081227b0003cc80f20800bf56944e0813008003053b42408018081ea6f0004508008080038f0098808022082b80b0001d48036020bb0003e081ba510000dc80160804e9b020088804208011a508ced485cc3452b4011a01fd48003c01bc2000181acbf000040810b950004688002,
  0x505ec001208003e518ef70802a4948a4001e0800115080019901f7a100d2032f1c00e604a0f0018607b80c010e1dcc78010c08004090f2a308008171e6000345245680066028b0c002448534c00063ed228000808005cb016fd8806a8e9bb4003e20ad7800780801d69000a788052072f840048139efc001408080e7006cbc80880800d5507c614800c0269f400200803b81000b8c80ba08055b1012a70831edbc19c007e1d1bd802ee07aaf402ac0800905042524801608006a1077358801439a5d0001608005990b418c80240472ec001e08001cd00b8e080180800cf102adb0803c5ef2a8001201fa040036026418000608001511595648048075d2c000808027e30209cc800c036d3c0034080065529343c801a358388000c094a9250000108046289e540042c8f160011004ba0002f2,
  0x800d0f07f554802008000d3110ddc8018080d96f00040c804208cd303000050800408000891aa078803624f474002408262c10000848026030968008a63842c0036097a48001e0806b89000214822608da6cb00006081dc0812aaf0002f880965017fc001e54f10000340816c8b001bd880320713140030080756b007c4c805257d3b0005008001f7017ab0800a080276d020e148042080a3010096d8804a737444048608909d1000028801271987c00700800313131154800c080413b029a6c805a2616a80020526738000a01fe240006080834d009fd8803618ae9c0012080005304e4c8805a08009e30019d4807e02e3c8001a080004f08000e9086d65009401f7c4001201de98004aa92944001212215000160800a134f191c8042168f00002c0800101012b6883d808133c7000ef880240800469007310802e08007bb07d1cc803003678c001e0802fb300e3e88072,
  0x807d3f00117c8060080d7cb001734802a080035b02ffb8803008000951a2188800204d5fc001018000078c8efc80480802e0305b2fc806c08e9ae900002480f60e37c0000808002e30079308006081127f00022c80180800137080045d022265001c0801e8f01011c80543868a40012080336b048e10801421057801ce1c754c026a08b714500003880d009076801ac0800e170026e0800a080006708000e5045cfd001e080446f00a5308048100003d3b010080120814d5500051c81442cac84010e08eec97000018802604d56c00723103480022080076d040a04802008037a9000e74801808036f700faac80cc0801e3d01c7fc801e19b280009a21c7ec0012080214f0eb84880327b965c001e080082113ad58809606703401a208170e70004f883da26ef840012084b791000040802e08046cf006ef480a20801bc502d5a08002080038f0b5814806c08079cf00076c801c0800427030c2480424843980056216ac4001c,
  0x68f940000e081ba0f0001fc800c1d6c8400cc0805e730088dc802a03ade0001208158930007fc802e08000e9429de080080816c7b000f7083400805df100fb1080cc080277f01bd38803217f51c0018370b74002a032ad0009c086973d000028800c090bab500004080fc082c8d900044881ea08025ab103f8c82e40c2e6400420800f250114688034080032b072fc0807808002953834f0801e2f580c00122bb6f0006e70042c003a0800a85002820801802e7d000260d019c00167599d800120c420c002605441800240816ac30016c0810c05cd480174080906d00234082c0080092f041bc0802a080dcb7005e9c800c02fb7c0076095448000208031b1000b6c80421dc560000c01b69800b802fb08003808006ad5e6118801c0209d0009c4a8c0800e09eeef8006408005e7016ef080740a5195900000881aa0803f5f0035d48004,
  0x8040f7001530804e9e87ac00480800065080017b068b4500206855d4001e08115e700035880600a0bb800b4b4c260001e0803e810004c4802a088ef810000d0808a08009890e897c8012029b780048b3c0180018080a985000238806a2d155400080238cc003482f2e4007a5be3c8007e08017d50111f480480800773001edc804e095aa3500001080cc08068c50002688160080046994c0f882ae0791440028080004708000490ebbcd00c2080ce8f0044f880122479f40016080020b022848801808010395b126880380802fd10110d880240800c73137db0801c08000b309ec5880664091c4002c0800af34b1c5480ba0240e000583d7790003c036558002a2162f40002ca4aa0012c09abb802623356ac00bc0802eeb006be4810c07071c028203381002a608028ed003a7480180800bb71c9cbc804808942250000248012076f8000440806341001b08801c,
  0x686a600038080ecbf00031080e20801edd18c1d4808a02269800f208021f113caec82e08f9ae400ae08006cd03c1f880260810a4b000914800c88512400fa066d80003c081a65f0000a881fe01a9ac01620802ba3006c78801e0294fc002c080e8db00151c800620bec8002408131dd0009a08006db54ac005a08695510000a0803608a394001c08002812f6ed480140809c6700091c8016080033b0335e880263cf2840078080103f2bd12c802e150a50006e080076100ad4480a6041178008a67c614024e47dfb8013808007bb04fd6882ec08004fd00ec108056080010f1830d4807c74d51c006608008bf7e34808042089f9400080808fb7000ed480528e26780026d5da5c000408167890006fc80200f72a4002e7456f800f2368494003402a38400380802d4300e81c81fc08eb6c0228062124012008016d90093fc8072,
  0x80cac9006e708132163fec000e8699f00006080006106512c800a13a0d000080f4f00002a0a5634027c16c04c02a00802e57000d9c820e0801b6b184ff881b803ec080046023c7c0054080019900de8480020817cb300047080460800bc31b24cc80080800aab08a8d4806603f7d8001008004191d9598801808277c30001f8801221ea9c007e4b3cd8000c080022d4ec3c08096083fb5f0000b4803e0c4808005a0450a40012080122b0580c0813e3a067c02f8080dd1500024c821210939002d01fd03000ca6ad2a4000e644e6000100800aa9047f408080aa2ac0004c0384d8007406acc0004608a307900003c802c08016a900b01480040807825000d14800c080524500d05c800c080060709e49c80480802e0704c44c801e18b7d8004e10ca04003e080635f001fc080425e6ce40046c111f0001e607ee4002a,
  0x8001150f413c80120804c73000478810808003fba58be880fa3fb4cc0206080d4150007a882c8021fa8006e083b30900037c80340800ab52cdb4c804208106430004b0806e2c8ae4006408100f1001824800e08017f501159080cc08034c900ad38814208001191087a480d40813e9b0000ec8076080026511b7a0803025b300005c08000df08000e364ed59000c1f9c10006008003290a5bb08006080085904c8dc8012088d35f000040803a082c0930000b4803001c56c0002080d6af00165880160f5a9c001a08005e70c73b880104a7228002618d91c004e080004312c500810c080282100b62881e211092c029808052ab006a4480ce0803d730012988028080006703fb888012080063d38e89c8096080015d08001a30166c900a2020cc40008080078d0249ec804608001391d7f78801415d2100066104adc006408000b308004c101523500ae080048100cfc0804213e2dc005a0865b6f000078801808002590c4488800808e898004c,
  0x1bfcc003c0800a2154e1fc8036080050b37c8a881b00adfe80086dbdb94036c08004a9bdc02c801c083de29000054802008005cf01fb9480a843702c00fc14e36c014808058b5001a6480181ca064000c08009850a7bec805602a44000ae08043e700fa848064088e42100005480561211f00004060678000e02219c00220880f8000608001e70109d4801a83dba80046054ffc0008d612dc00700803aa90267fc806c21417c003e0a7e88001c08051f501bcc084260dc6d4020601d528001c116f70001208003b90190a4808c0800c25003a4c800c08000f1017a3480946a56fc00c2080032b04f13081ae080106946bc3c80260806e93001ce8804603b8440014080066500b0cc803408099ad0015e480e6080376101c96080880862b43000150807408066c5000298806a0dcbcc002a05d0000012080018d00fce4809e48e1e000a2,
  0x8184fd0024248006087011500006080240800d7902f9288006048864005a081064500025880022e442c0082130350013e080003b0b9d0c8020991e4c007e084908100008885c291050c001e0800029091f38800c08011470357c0802c0800e6b000fe88024080c0110002e0803a0ae0e400fc080052f08e3a4806008ef93500003c806c04986c0006082a3c70006308008080013906a00080340802cb701b978802c08006f7007040801803ce500046041a54006c080005308005db0862a500025d8c0800c60800305077efc80841d5dfc02d00806947004d3c804802a55c0220080074500c9e48032080026b27854080240b084800280f5bc8003608003f108004090165b500382c8e5c0022082d9050001088078080cb71003828804808000d308002590407b90224080b165001dc080d208006df008f9c80480d523c00160797a000120b877c001808005a7005364804e192cf0008008041f90196908022,
  0x80166d0623cc81e03f3be40012088f519000128805e,
]

theorem S0 : RSFrame.seg 52065367000000 52065367997834 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500514410410110504514014514514545555410515551555554555554551445451555555555555555555515554515455455551555554555515555450551555455155555555555455555555554555555554555555455555455151555551555455451555555554555555555455555555555555555555555555555555411555555515555555554455555555555545555555515555555554555555555555551555555555555555555555555555555555555455555555555555555554555555555515455551555555555555555551555555555555555555555551555555555555555555551555555555555551455555555555555555555555555555455155555555555555555555555555555455555555555555555555555555555455555555551515555455551555455555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065366991808 0x0 D0 7648 = true := by decide +kernel

theorem F : RSFrame.finOK 52065367000000 52065368000000 52065367997834 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500514410410110504514014514514545555410515551555554555554551445451555555555555555555515554515455455551555554555515555450551555455155555555555455555555554555555554555555455555455151555551555455451555555554555555555455555555555555555555555555555555411555555515555555554455555555555545555555515555555554555555555555551555555555555555555555555555555555555455555555555555555554555555555515455551555555555555555551555555555555555555555551555555555555555555551555555555555551455555555555555555555555555555455155555555555555555555555555555455555555555555555555555555555455555555551515555455551555455555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065367 * 1000000 ≤ n → n < 52065368 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065367000000 52065366991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065367 <= b) (hhi : b < 52065368) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065367 52065368 RSData.cov b hb hlo hhi
