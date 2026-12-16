-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999636
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:31:15.865689+00:00
-- url     : https://prove2.me/submissions/5aba115c-72b5-4895-a94b-96b1392fca18

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999636. Every even n in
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
  0x8001bb03b01080d40801567001238806c0e1b9000a00806157001d108066080417700b97c806608049d3046ea880260801d95001184800a03b86800080802f4101ed4880183ca178002e0942b40072050e08008c08005030166a0807e194164000a0813cb50000f08008080116300ef0080523945cc0018080051b11b5b4810e080009d0800283045571015c080033703280886ae08002ef1a9db4803269eb18000c08004eb0fec80800609c914007c3c6ad4000608114490002d080320800dff47fc0c802acd90e8000c080a295003d6080061089d4005e164cb800380801de10b1418800c5502b0003c4748a8006a0800199080020b02468500140800815007c1c8052080003b0800095182fb9400c08025cd00c1e0806e28dc24001e08264d7000068802e0664bc0020080013d06a52c800c1561c40024020414002808083290161dc803c08000a704e3248002083328d00064080700800233009de09634,
  0x2a52e00032080d94f0008148042080109d0abda88024311f500034080037300559883c2152ec4001c0808209002de4801e05fdf0006208042dd00085c80300800c5b231e44804208003e506f3988028708048002c08008ad478780811e08007f7012f2480bc0227b402ec080076d05ae4c802608079cf0119c8804008005150cf1688006087023500015c80360295b0001408060d90251d8806a519324002a5ff820002ca4d1780022080db6b0002648054083edd100017482ea0801b7f033598827a08028df0ad94c8008080011507231c800438000038c930480600832c05000744804a0805c0b00eb488006081a7d30000dc8028080061f11c1b48018116d240012348cd800320800a490018948010080152b014cdc8050073ae4006632a48803a008bd7b7000018800203802c0054080037103b44c805a082d32300015880cc08032a70022d0815604db84005e152bf800960801d2100171c8006,
  0x306e9c00041056b4003e0ef4e80016924c3c00240800337065b2c80180203940026080bb3d00039880ac0600c00006037ddc0038086d877000044813e0775b801200bd3f8010e0956a1900001480ac03ff6c01c462c69c02a674c6c001aa98a424000c080108702d1548028026304001e0800883018678803c080018d06f9f0800c081f6570003788042b386bc001a08419d7000080805a0783bc005e080132701cdd0806607443c0012025b60002406b95800800330e800482cb6e8000a08079b700804c808a0800a6fd3f3e0801a909eec00340802051006234804e080154304b978804804b61802840815edb0003d0802408080410003e8812c20f710011a50048c004c086d3e700006c809c08022850fab3c801e0804b4303fe708006acdd84001216e3c000ce0805d13003664801c081ac9900009c8006,
  0x802a55034b50801c082fa83000138807a085651f00002c8060085b3d9000064805a087898f0000508016080071f003b7c80260800fad0911188030594808003647788c02be08006bb01c03081a2080109100cc0c843a04bc880012080032b0100e480304545ac000a93a080005a5b27140012080006b08000894d3659000269e2cc003409053c5000054803c0e4f3c004e273738001e0800599006dec801208024d7018b5880180800cbb084c48801408005c97ae39080be08d9b1f000054807a080572300530080180895700088d85ac0001e080d7cb00393c80541690140002080e7e9000b188028080645d00232880080720e8002a673e14008208013070140a084a066b26000e205445c03c0081de55000f3c80d2080011b1053d88030075ee8002008001850c0698800c08016150032c0800c08050770180e88028035208002c080115f00ae80807c28c3f800080967d0b0000288036,
  0x802f810009dc81740801a870041e48004383bbc00542b943400240800c910456848006037db800180271980024080119b31b63080141c286800900bead8005208675dd0001a480c86dc0f400400870cff00006c80600803551016134803c080085914fd0c803c06c3cc0008afe3ac0150c16814009c080919d00350c80a01b885c000c136c2c00260802cad0167d8801c190a4000180386100030391e30004e08360d900048c802a8109c000260804a3900046480062573c8009a0805f090003b480680a2ee400ee080079d0be668803e0802573000cec87ea3c271800240e00700018080052926ff40800208000ad0a0384803c1028cc0078080819d00a1a48012101c5000a00800065039c30801a09a5dc00400800199022cbc80560335300004080015d00eec880485bcbd800140800d2100e330801cafe5b80074,
  0x3e4f800880805d0b00082880620be545300000480a80801e7105030c81900801d63033fcc805408003cb01077c801a7f2808001c448a7000cc06c438003c0800257106860805c9320a8006a50094c003e08146c50001e880302880e80094154cb005a0037ad0005001a210002e08235f3000624801e08095b7000198802602a1dc000c20aca4002804bef400187596fc00320800c9524179080721100fc00ac0801a69010b3c8026081cdf3000338800c08005811758b0801e5c63fc00186e1074000cc9598c004608068e100096080180802e19002c7080e00802d3b007810808808011ef00396080f608050b70008ac80020802cef00ed5080609a15d0002e080474b001164801a08000a7035b60803a020f4c0050153184015a46d478000e0cbb8400427821f800b201ea4400200800e9502bd84803c124c5404a4,
  0xb3d70000643f244007004851c00f8d29544009ca73e0c031217ff48025005ed88003c08205930002a080b4080015b080017f0beb79012e0955a3d000034806c0301dc0028709434003803cfbc005408054b300683c804c08008cb33c1a480603d3d4c000e08016c31c28f880280232c8005643a9bc00960775400036080f7bd00446c80700802351000a14801e080023b0f92b8805a08004250bde34803205ee2000220809e230021b4803208351110002d881d209412d700003c829c0800551004cac816e08031c30037c080040800581789138806e0a5d9c000a080264b013a58804208005996b5ca4809c08002090a51a4841c021fec000a08321910006c0800808042910032f0800c0805437000ec88016083b311000084801809de46300000c803c0800a8519bbdc80840822f91000b048032397ee800040f01b000146e57180028080017b0c98b88006080832d00021c8062,
  0x80001d71b200c0480802c0900c9f0839683be8404d00800233102514800603e0f8003a738edc0018080070909d3bc8002082439d00017080640800251028f08801a0804831000bcc800c4b98b4001c220fec002c849d3400180ca8e710000048010087fcc003608044ad002970802c08000fb08002570426e9006c0290e0003008006650d9400810e2d14bc0016084381700034880201bb6c8001008231350004f8802a080452b01935c80780801ead05ea4c8030084aea500018c808c117134026208016d90784c8810e086b5d30000e480ea0980b80042080007f08000b30d1605005008143210005a4806a08004a3137a3080383fea8000042e8198014a08050ed00753c83120bff40003e086999b00016480244aa29c00220800d79001b788006080022d311f7c80020802fe700c5f880220814b4b000114801a22f3d000480800d8d20686080300a0640000c080217d0009f880340803b59019a408008,
  0x807967002ab0805a08a2d4002e2b4d0000540802363009528804ab3d824004208006fd0100c0803008010e7005ea0803008d6800034080003d0a2df8804208632e700018c804271b410001808012c10029a080ea03d71c000608049b5002100802c080091d005a6880beaeba5400420800f310013f8804a64f454002804f89c0014598d0c003a080020908006650081d9028a0801a0500f3d4843608cca0900001882f4080ff0d004bc08014088f28000608dbb170000648054086574700005c8004080004f0800377117fe500d8d2b7e4000e09285d3000010803605690c001e2d7ad8000a0800095036c3c80020801d63005cf080786d976000460800d8d1d20bc804a0858091000040801e0216a400220801afb05b5c0805c0801b730325d880240d7b40001e37ae4c003c06f2d4001e670cf00030786df000040832f51000048800808000e32c2658801678933c0096,
  0x8160570001f880b408001750f0420801a0801813005fbc801c2831f40002816130002ea872e40048099e6ef00000c8192080006b1abb60801ea840d400600800e9501ac34802c0909c40024080044f7c220c847e080008b1075988090035838032a1c7e8c000e055d1800280b923800380d48b800240843777000050806610b1e40030080565f001234801c080035f0599c4800c08001df08002bd03d375002c3eba2c0046470f700038336da00004080007f068fb8804e08411b50000fc8002080189d006d78807c080008b07a100800e0800aed0072bc803c751904002a080076d4cf2f8800a07d52c00180eaa5c00180800a6700b4e4806008012372881d480145697f4000608de5bd000010801222538c002e0800a1f0049b0828a02e5bc0054080b105000274840e093a60b0000288040021078028a465c8c0018080b98d002d2c800a0805e7300af808038,
  0x3fec3c00960800355006a7080100800b1b007bf0802402b098000c08ffbff000030802408011a514a31880a40800059080007f11aa010706027eac002608cf74300008880403293e800420246fc00060802773003e28801463d3100040029b50002c2123c80006989a4c008204bc48002c0a3f30000c34d4b8001e9091ac00040800823001c2c80960800ddb07813880e03b33f800ac078450006e120d34000608c5280034080004f080059303bac100200800337369a0080040804bf10007c88018081f90d000eb8803e160d54001008000a306848480de7c39b000800522b0001c02ee1802486266d803e4080222100c560819e20593c001c0801d23004fec80080802c9307120c80060e6290005e08024cd00f11480722ea010006008015cd006ff0802408004c701fb18803c0810f07000150801208008f5005f1c8026080201d0445c0801c,
  0x8000c125d0588036080618b00fcb4803e0800aed033400804091d88000aa080721700119c80b20801c7300b26880024594cc0004202554000201c5980028080004708ed28849402114000481655b0000608001154e77e4802823c54400fe082b567000c68818c0811ecd004c4080160803bd700e5148024d2e37c001e08000ad08000df0abb11001e080470f00b6dc80980802ee700071c8004043674002c080899b002f148016080028307db688084ae09f0009e08a24570000dc80d60800649006af880e4093f60003005e380006897c4b0007808024cb0030408004080a8a9001458821608007c31e7eb4825443408c01260800ad9bceb08804e091e54300001480180838cd700013480360aee6000642b3a58007209e154006c080280d0041dc800238a218002e08753310000248068024154003008005ab00655481b685efa000164ebb1400960801aab000bb88026,
  0x80023b0195488020080017f00b338802a07265c003c0804eaf000524801c080259d007b0c802a0801bc51bed30806e100010f081fac8012080615501d2908130080cb590020708270080064759c2b08014085f243000098804c12f7b0002c080028d530698808433e69000300804f3f004c308040080a4ef0005d080320a048c01c808013450bac74832e080068500aa40801e080e915004224801e080069d004c3880260fe6b4004842704c006a041688001e080806500098480421ff758002cd1bc0000600804e9b0325c080060804f6d000adc804e08007c901472880226c68f4003c08024d70dab2c801a92ee0800466bbbfc01a6150b30026208063eb00747c80020ab9aa7000008802a0801a2f075e3c800a5d95a0005a059814001a080033d08d518804008001e70501d8806c08019cf007c2080a215024c00d8080008303d554831808006a301f26c801410000f1096ae480120801a7d0016d08004,
  0x8017ff1c8dc8809008002bd8b4568806008113bd0031f880362f62a40066080000d080004f16f801006c7c90c800b608021dd0008d4801e0800709937d808016080a5fb001e6c8032d282d000b208000df015aa4803e0815ae70004f08048080095900d280805e156e9400203953b4000a080010707ebd0808c024d88003c081de150008208036031a8c002e08022a3006a68815808019510008f880d00808b930001988470080e4b50059088054081c9c90016c0800a080023b0388d48078080351d0018fc800c080008908000e99fd735004e08b59d30000188012086534b0001a4805008019db0020e48034621f3c003208293bd000188808e06dbe4010858329c007e08000e32f3c108092099afc002a080269f009578805a105f8c004c0802b4b013b84805cb580740054556e44011e1a0a90015e0805b970190b48118114edc026408007c900492c80420802da1037d88802c08001910d2560809c080106900ec0880a0,
  0x83eeb50004b8815a0800191016f2c824e0e588800100805c3300064880f8089059b000038800a0800209449c7c80020a2d6000280806b5901c530801e088a31f00002480b0080008328850c800a3fab60001215ee140018579e94004408000b31405dc801e0804847035db880160817849000b9480782443ec00ec080468d002d1c81300801a3f001dac80de139a880158c3405800060800cbb00647c867c088fd53000024801a0803d2d0046f0801e08043e103e9a4804e03c008007231cd840034080017500bbec800674d420000c080244308b9388006084f643000264805c080029500f0148052026460000808035b70009b08036082ddc30003bc801001af04000834b314000403cbc4001e0c6810004e080035503ea6c806c08055b7013c748068778a2c008a0803c5b0197f88012085bb0b00007c81c6020bc800a2095bbc01e80813c93000b3c800c08003010091cc8352,
  0x800515009948807208174c5000f848018080438d000594800cd0f584001408000970800611021215003403687c00563c3c1000e808003e5150cc08048080298705d3308080043f30001e09c52c002808001f3080029302bfd5008a0bfbb0005a0804a0f000bc480c21df078036c08005a7003c80800402ac7800380801549047308800a08005b3004a1c80420bff700018037d4000d43169d8018008c24b500006880b20825c4300096c801a14ef00006a0a7d10500000c808c0452140022083075b0000908024271e78000608030ef00056481e208011830017788120080a83b0020f8800a46350c001e49b768008c153a10004651fe640066054fa800140801bbf00227080305f0a5000b209527400aa04db1800de08003b304eb74815650635002c8982f80003202842c001008000d30ce9dc800c0898a550000248066a02ac80080,
  0x414e8004008008cb07bb288060678fa8003008e2367000048809c1215000054080194904fcf88006056f4c00241a5c440018080033d225774802a124080064e0829033000bac81520801d5d06cec0802e080032b09c24c8018089c205000084801405f76400100805dc7000e1c805a0814f8f000768802a08c7e4004a08002830091108010042f90000883c7e000521a6184003002fcac001e0ce0a0002008032cb009a608058027b1000140801945001198803604f4e4018c0835c8d00067481ce08012310361288354d9d3800078099f3c70000108012436034005a0c113800040859575000090803608055e7004e9c80020806751000dc08028080021d016cb0804e080cd630015b4800c080094901df4c8084083e7e500017480420805d67004230807808005113866408024605a78000612b04c002008000590a7b9481b6078dc0005808004a30050d0800c,
  0x820810003c0801d53005a0880cc08370db00016080280805a010172b0802a52f4f40050ab674c005e0800eb7059ca08012088789f0001448032a090a8003a08198400cc080095f11184c809202c858003c55253001180803e810003c0806c08029650230e8800c08030e5003b1080480800449016140800c09556800140800097036580800a08013690015e4811408004cd20e02c80120870d1d000060800e0660d4003c16b904003008150f70011bc80720b9918044a2210bc02a671cd98001c140070005c080012506ba08800c5ebd60001c0561a8000c08018c726367080800a429000b8cce6a000a80800b11001bf0800c0810a110011e8800e08005810082cc80061315d00004080010702dfa8800e0c2df40030080341307c18c800aae02b8006202e64c00400804a5d01bce480260803ee7002a5880a209a0540030080062fdaa5fc8036,
  0x800fad002258805a03da9c006608e7f070000288018080fe270041388112020d5400420c1dd0005acd127400080800c9103a0e4803003de8c00360801ca5000ee0808a08004d5103904803a083301f000348802c080a41d00b3c0813e01d4dc00f0080b07d0087f4838e08001af04810880120802285000a148050080028110398480220c2dc000120801db3086f7c805c08c17ef00005c80d82b8f0400042f352c0060583fa400986499dc00a80803229038e6480220d64b800080801fe7000bc8800a0800b4701a2148012067b60001e0a6194002a082874d000090805c0ac80c900000880121a0f6c00760fe268024ccf2e5000380800a7506cc80800a0bc8d400240855a950000b480080801583008ddc80600800c2f002bcc8046153438018e080022d03049c81ea0253f800da08000e9080023b0703dd00ca20019002a8080f7f10004c0802e08009230d0be4801a,
  0x80035b0ba88c8046159fc003ec037be80124080430703606080e00ebd6000640808d9b0006d8809e0804eb3010714800601b550017408062dd006568801608302f90005ac8032208948002808002a102fbf8801201da2400ae080040900bf8880540801eef00b3a08036080090515bed4805c049fdc004eae36e00046c3f0840012080062f0040b080840548280044080002906e32080d00c9b400200080015b0341c0800c0b173d500000880060a9e2c000a0800aab0ec868807e7eba24004ea90d10000c08003cb4921c880c60d167c00600800f5b01d85c86720655080006080285b043d7c801e0801f67001b6080060800a750092f48018080024b08003fd00758500080e7bec002a080024100bb4080181387d00040080136702fb508032080139f0014d48012810718000a08071f50008ac802c01a56c00220532f800a40800061040090808e0802683000eac8176,
  0x83ca25000090804808017090da52080260b6d04000408007270ee734809805fdbc0010080074f004ac480320649d8014e0805a9d00725480500ceefc004208165ef000d48800c0802e25002140801e0829f110003f48012ca3d200058080028108002950596d100780843bfb00024080360909fb10000248060028f44014408001b703575484c495fd340106019e180036085d34001a08003e50094a8803a17010c00202abd94005482f3dc00040800ddb1cebc4805a080064194fbc0806008006df105c00803241e64c00480807f790002e480d2080094300953880760afe3c0110080101f2bdf54800a1800005080007f5d3739001e080a02100029480b61c7a20006022d1a000a60808c17003c8480724ed65000060800281018b94800808016d90016dc801008c91c006608011630071e8800807980800229ad9dc002a02700000440811ea300086880dc0800dc700c240807a,
  0x8399070006b48054494d84004e08056f300a410801e09a434008a180000b08000bf19590101f4079e08060605a154014e080002f134fd080060802e2d00e22c8026181ec8000694cbd4004c0f936c00080cab64002808006a300282cc08c0405f4001608000c50800257060bd1007808003970b2b60804414cc48002a098733100001480049696e400120800e71120fa8803c0801feb006660803003ed00000cbd74e8003e3bae24004c0800139271d34810e080dea10036d880080800af10efb58806408000490cc6608020080595700032080160801505006d448006024738002a082bfa90003fc803616b9d8006c0808f4500c6308048023ac0021808002932769b08004536f580558090bb8002408004a9797910800c18c2e8000e0803bf500092c801e180000d1c31e0800a22da9c003c081dd7700039c8006089058001202d2ac00541d262c0006,
  0x76a424002a0853335000300801a082d00d0002bc805e08001c90263d08074cc0c68000a080275300198c80140925681000014804008213cb00033c806803156400240800257010b5c80cc0829a6b0004f4805a34cd1803a6bb3134003e03a540002202bc44002a08180bb000618806e03046c00041039a4001240fb60003c08036310018488020b28908004e0802135001604800615814000483359f00040080899b002610818c08015bb04003880e61776f400340800a31001854806252e4a001ba82946400740792ec001683f29800480802029003bb88020ad8ee801680800089080026503c329018c08000e522f420814408005cf0383f8818c080055730d0408012050774004c3c21b40006080003d15f798804a2fa41c000a03ef10005618c3ec000c0807183002374801008014bd02ed1c803c08006ad3ed6b4805a080083f2ac8408096,
  0x8004b196ed80803408324a700004880027c909c0022080ddc500063080de0800c1100f5dc806808013d907fb94800a0805281002cd080b00800355310150807c955d88003216255400061fd8a8000c080013d00d73080109926d000980800407012700801814e5d0002e03f08402480bc7a6900000482102a763400100d250400140800509a1c30c801008026050058bc80240800dc700281480321630f0007c0efce8003628488c000e385e70002a05402c013e0d55e0000c028268001008000c5027a3880e02df8a80006084bce500015480048841e4007e089b98019a08018672688c481c00816ec10001bc8006081cd15000678800e080164f0dafb48046084c643000390801e080156700231c800c080277700945c80020247d800285261b8002408050c900030084a0080067f0151c0803002fc60005208031210032ac8078031824003c,
  0x80580f00149c84200801f0d0031348054080023b0800251012a5500064f1f68000a10c37400ce08615230001b880280800049080009d173ce9001208002a52ec7ac8032045340002808072cd0004508084080085db5a478809008de880044085cc59000040800608140fb00010c809a320580004e03861c000c08000e508000ef010c45002a01ed0800180800eef09d158800e0800cf12bbff48010080032b03a044800e08057c502e67080580805b790003c0800c11a3480012080eb85000f3c8068081d8570003dc800476e4d400aa0805045016808800a080e8af00174c802a0801d09020670800e0801d350017bc80e4060724003a12bad800ae1088ac004a08023d5031a6880be08099470001bc804a7fa278022e0801ad500251c827a08a031300004880180841fcf0002b8806608238c1000d5c803c716c7c0054770a6c02d602c100007a483134003a080002506e11880207a42a8006a080229f004dc48002,
  0x82d7bb0000a0804602e2fc002a08000fb121a4081320806e9300020480c008623c30000b4802013f6e4001e0801b410030a0800c0204c80006081087d00044c80e4301e8c006616ce980058081b3e9000738804808376c300061880a80800335008988819208002a108004450074f50170086dfe50000d480280800617042a14802c085410700005c800a167478005c0c8120032a32bd6c00e208007e1d728788014049520001c0801697009eb8803e08203b300017c80222b6de800620800e3b09bad4804803c0d4007c2181fc006608001df031a108068080268100b500804008009e3005e80807a0b18b400a8080027700a1b480dcdbff6c00360804e9b03934880140801645089e7080302c141000400800e09005d9080240800eb70114188026080097708949480420a9395f00000880100801ebb00a2a880ae05b4f4004e0800b3f0222608006080159b01c4c480b4080037704b4a4801e0800a31027a50837a,
  0x14e38000440800c5f011588858e01bddc02c4083753d0001e480600801d090014d48028080025f0092ac8012080036d2f6be080060ad1cc003c080011b084dec800e08003590081808058245c700008084d2490002c080160cb82c006608007f72e18388012080067f0fd5fc803c080015b05a4ec80140803f8b0279ac803c08003c7224354802a08001377805d8813206466c0004080d73f0075b48042080f3fb000df8802051be18003c71c5f001ccbe4ad801b208027730042bc857408000c508000e511e645000e0801543086b908022110f7c000e677a70001c080031d037a28801426de500028081a16b0007808018080102b00a2f08026028d2c0042160e80004008002a1296a008024080b6ed001998801406b39000400800bcb001e30808c05f01800880ca8d8016e0808eeb000cb480e608015f70083c0814873731000202f6d10001c08040b103cfd8805609377c70000348336,
  0x8000c70b787c862a8f0310000208001010403e480360802861007400803a054324000c038cc4001e0805e1b0004c8800808673f300021880582410f80012080128f0038348014099394001e101630000c08717a300002881d40802cb300e4b0805a03eb6c0016080a6d50002d0802a84ab6c01f40809f37002c14803a4295a0000c0800f0d05d6488014080010106d2a080120800c830011e480a002b05c01f208030550004f881a64e5c8c003a0804a8900f4c88294080c881004530800e068a04002408334f900005c804c08035710009fc8204080d0e70015548020085f1fd00004c805208003592bae38801a08005e70096648012b980d0000683ce64002e4b1f68007a1f968400307dc33c00282ca984002c080fc9b00025480420802fdd014668803008071050088d880f6b72ad4001c08006a10b7234800803f46c00760800295014ef8800602df6c007e,
  0x47e48400a8058c6401f2222170003c3482d800420346640094080005352b86481021887d800180805a2f0008288008369e48001c080027706d830804409c998006a081073f000bc480b008001c9050a1480666df748006a080920300077480020829dd1000230803a61968c003608003c7008f10808a06264c00f002ccf4000208011470051f8802e0b4f9c007a08008db00df4880fc08018a718b77082ce080029304284c81c41b03bc001ebe6d30001608085a5000504808a08045770012f080442a465800d2080166d01adec800a1be130000e0802bf3002b9481f20800b57061ed080580800101080015135d181000e2d467c010c0e89d4000608010b10093c08056043e1400040820c3f0000cc80380805047006c4480040801c45022a34807a0805f65003b60800a15057c001422b3ac0054080015108004a901b08d002e08011a114172080c6080fa99003f9c8048,
  0x800d79001f448026207460005204dfdc004a1fbc680016080490d0121ec800842ee54006a208db8003c602d60000608008a500990c803c0f17ac00de080078b057ba08020080205f0034a0801e0ff63401660cf888000206f13c0022360930003607014c003236b6c0002a1cc93400040800445ba2964807208000e30a1e8081e608008e9004f14808c17fca40064080277f001314801e080052f02fa48812c634a4002a26d65bc005a03ace8001008095e9002d188108089608f0000488006080084100faec80200392ec00280802221004fec806209c6f490000088048080127d0077388052a59d8c005c08183650000ec800ab127d80054024690007a0800409006374808a08015c5019778802ab296840004080769f004734809e098ab0000a31740c000627a1100038845d20007e044b2400c0,
  0xb0ff30001208071fb003404804e02927000dc345eb80050401b18003c080004f080006513ef210034321648000c08001510149a0804208001cd85ffd4802a7abb480012080033700524480500802173000a64805e107268001e05d054010a081ff390013d883220e45f4013e080b1b3001608814408007f7005010817608000b51781fc802408392ff0004dc802207567800240803d1f001dd0800808004bd00ec60803c0880e19000148806a32ff94009008000c7021b1c80020808747002b30803a161784001e196800001291d37c004a080f305000268808a0809413000484807e0800cb9081668804608007510032f480900800a8b003564807a0803335002e5880a63210cc0066080033500dc80803808035bf0004d0801e1cd3540016080039730f048800808001cf080089b008979004802a008010208048ef004564860608003f12e394881920800d810132dc80101a0ab4001408066890013b48010,
  0x80043f02b2b880220802089007c8c80a208000c170ee108006d141ec006e01efc800e40804d2f0010a08018080468d009670835e080019125baec82d801b6740178082190500033c8032227990001e0546a400901217740088aabaac002c14389c00340487d4001e6062e8001208008f50070ec8050080266500087480100800d8703e5d4802c0800655341194804e100003b7421b0801208029f300890c8048063f4c00b828ad3c00421043e8000e08030ef0046fc80580a109400267607f000dc0271c801f408004632baed08126080b14100041c84f20829341000be0801e080026b0eb76c803a0805c09000db08060385c50005a0802fdd0115d480ea0809ef90011e880320d658c00644cfb0c000c02367c002c085fa3b00010c80282a933c000e0cc7600010080064700318080540800d81002a188020092526f000028803622eb54001e,
  0x8733c014a08462d90001c8800eb3cbc4027c04ec0403e4080024106a5dc8010081ec4f00120c80180801a0300107480549087cc00204eeb340054129b9c00042c79cc00420802e2d005e808018027b7000ba08002c505de7c80b401a6ac002408003fd007d64803208000b30476f88012028afc005a0805e2b00d6308022450dec002002791c00dc0a0565d00000c801801a544010e37f818003c0827517000630801a27b5840072080088332504880ac080438d00078081d06ccca0033a22c20c03b0667f3c004008d703b00006c8086080206302de808030357e600004080e377000138802c0817aeb001ac0800c08009eb023b1880700bd40800240805bc9006a8080860279f4000a08000a708000bf035fa100020807f8d0059e4801206ca880042080de610001fc802e08025f9001c68803008023e3001698802a1448dc00060976080080,
  0x366b8c00100800065080009703ef4d00380aff24006c0801ab100cd54801c084c09d00003c806e080003d0800097231929006c57d130003c080a4f30003b8801e084ba1300038c80289f9684001a0811e5d00029880300800b2d002458801608008a590b2d4805608010a3005320808e06365400ce1696b800540cba40004649bfe400bc080728f003d7c80b289f808005694946c0028080492b001ddc8056080169f03e99080be0b6904006c07d6c406860800a490017908040100410003211da5400700800c0b00327c804e08009770cdcb0800808000610271a0808442d4c8000a0735e4007e080ecc30002b8802a5437ec0002024350006408004e1003c4880de54f0b4000e08026f50d6390808818384000928d9604005a080eb070003e880a052b408008c0801ec7176e70806c08000590e9878804601ed2c0006045ea00026b52394013c,
  0x8017cb0026f4801a082f69b0002e0803c0f11780018026f78003c77df400070324f60001208005d5010c8c802c08001fd1aeb5c800c0801ea1110d4c80427d5b6800d67c6524000608008591383f0800c0801b470fb4d88044080c5db0007d0802a0800c6101946c801c080724301101c8012091d40002a04194c000e5723f000b80901e000b00800a990323008150721460037e249764002e0801625006c48804808000b5032c88804e040c2c0062a9e9e8002a066e54005a08005032d8e30809001a8f000d0080019900ad1080c688c5fc029c067a9c000a1df23800024584f4002a080089b004de080102fd600000c0800fa70902b8805408009c7512640801a08311930005b4803a08000e381103880ec0817639000340802e054f9c000c36a10405521baf9800362d027c000e08017d51deb20800c0399280012,
  0x806a91022218805c045da00034080959b000cd8801a080080500373c801e080adf50003e8803c186730003008004a90bc870800693f1040028b316fc001a080181d0c2f60800a08107e700297c80140800a75101e7c80ea03475000d8080bf930012208018080011512bb7081365e0d4c00120800223007e60804e08000f1196fa48020053ef403901bb644037801bb9c00460807c49000fd8802a2cfbec005a080e4530019e08104080534b01161880040e193000184c956000200800dab0c6b208024080007f08001d301c6d9001c08003d7037620803c13315800480836b71000078800c080618b028b00801a083490d000044804845446c001e0800089074e00807008024f70ad3a0804408837b9000118800408046390025508054080ab890006a88050083ca1f000188804808085090055288016182d5400300489cc05300800907024394811e08001cf080074b0085b10146080393d0100cc821a0248d0001e,
  0x34cdc0070080040f01c6ec80140804e190007e4803cbe9dbc002208538ab00006080c6082d34900063c808c945fdc00306e34440030082847b000ac4806a08084f1005e6880b40800a67012e4080260800137041bdc805208003f1939e7080080895479000040800c53d84800780824ba7000068803c0803f37001b408078080102539a07082f80800fad0fa860802ca47ff8003c15565000a219d32c006614ab800048080457d0003d0800605963c01de08bbd800143e2c000016484be4006608009490a486880d42766a00018080763f002c508016080013708001b700fbf5002a08072cb001a70803808eaec3000040801e08059e90030a48048085e84f0002bc802a080115f093b60801208055c900b554802808024df021e9480501b03140084080016101830481b404fc8c00ea443bc800ba01abd402f408281e1000174813e9a93b00012080ca75000294803e06b950001c,
  0x8003970051b4800676f1100068040780003a083512b000594801a8cdb9803ba01d7bc001ec4ae88000c0fb35000880800281863d008030560e20001a0800b110081648046080296500612080560801979016684806c0800a67017b0c8010080089f4e7d64803c0803c850071048032080009502066080040a5198009c03cc6000540823d91000c18805c083bd8b00014080580804d05006150800e05e27400345f2eb4009e0817233000ef08034080276d04c5a880babadca400620800e87007630806408fbb27000018801e69f414000e7478b000fa08001516aa364812e46f9c000f0080060d01546080103f5340003c0801a7b0a8318806c121590009c1aa138016e0801381012174845603651000c6080150b0016ec800e15260800160802a5f03194480320379a80006080042d0139ac801608033830039c0808a02f6ac00020807c73002e288042,
  0x8002bd005fa0800e0ebb34002408003fd00e68c802a02df5800c40f552002d0080657d005c4080a4080262903ab28805209ad4c001808190250000fc81b208000957966408064081ee4d0012a8805614bfac00060800773572440810e0deb54003c045dcc0024080ad530001cc802808027e30006cc8002080da59000dd08070111db0012c0808cdd00b538808c082cecd0004c0801e2cb9e40018142c7c0046d8c2e801a00800115080014b041af901d201d7cc00260aa849d0000088174159f500070080201b17e89080840801d090207a8802c4cf970001e0ce9440018c99af4001027c8ac002c6c177400e4080a039001f5480940803b7b06630c80141125ac002202dbd000fc4fb46800ec080017f01e6e0832217f10c0030021da4001808148c30000e480c60840e4f000180801e0872b770000e480842c52b400c86c332c0028,
  0xbb65c006e0802581001658801c080205f0014d080540807db70004f88014080166f013f00802e535254001408082f9000c8c810893530c00e24085e800f0080096b9ca188807209f3a5900000c80ba080082300255080ea03999c000c082192300039c800edb9a88000c08eec9f000050804e0816e07001ccc8156080003b08fcc8817208016e104421481b20b15c0000a0803f7d024b04803608003c703e7c0803823f090003c04d7e8001008002e71adee880262ad5d4001008b974002c26158c007887af940010056c4c01aa050370018e080298700467c8208177a44007a080011b0800161100bd1001801d540021c434d6800122fed1400280807eeb00068480420800527013ad080020822e7900008c803a4f29180060080ce8f0011b881be086b51900017c8046080b885000c308008080074f0029c0805213ffec007a080232900765881485a7b48003c,
  0x8007c309dcec800c021894003208092e70038f0821a081f2a90008ac8284081ba090003c48082080564b010050806c080189d01ed6880480b0688003c08006d90156f0805608055f3028384800a07b930000808029ed002ce08004c9e05800e408076df000a5080e63f454401e40807507016674800e08009a30031a08034080068501fc98803e6a9d14005219537800f808008831760c8804608201a900063c80560825eb500059080480800269075760802808000c107e810800e0d045c001c0800d8101d0dc800208008bf01a1e8802478505001e408003290648d8800808011a700e34880100cee980032079ec4034e0800f5b0075c880e401d7d0004208003590609d4805205c7d8001e08068bd001af48026080366b0491c0802219ab74000608004e10284d080968677bc004208364000420892af700003c803c0810583000474802a0805a77001710843429dcc8000c080016f0162b08046,
  0xebbd8004408037d5000e50808e0a2bd1500000c80ea08000293e4d8080020803d33002bac80360800259080030500d191000a08005ab00cf848056080385300e830808e08004450082ec804808005150f291c800852096400e208145d90015f0811005771000b40803c710030988040080013d06016880260801ef7006074806a087f0630000a880a408013c3003620802e0802e57020964800608002a5012fa88014081d7f70015b0811e290bbc005402631c0122080f293001d1880e4080013d21aae08304080008b08001b1030be9012208075d1017dbc800a0800fb516098080060800067692e2c8036083c2390000d8800e433ae4006a47fda8003008077b3000378801e082ca430002ac803e2dd900000603ae1c0016559ea8001408004c719d420803a0a49ac00300801d69002cdc803298d6580024dbd0a000b8786ab0016ace3f9c016205d838001208006496e049480280800a6302ea4c805c081ec5900074c8010,
  0x80003b96d280803472dc08001a080280d01a054817a2af7f001c80819bfb00202082d046114000180804f9101acb080187276a0000a1492ec00c60803d75060cc08030065b2000368110a4000608023630040c88024074460000ea7e21c003644364800420806c8300802c801603cac8008c11c650000a0801867027d4480f001a0f400f008001190775ec812009a284018c095556f00000c805608050d501ea2881420805fcf0191c4813208004d519f3b0801acf43f400400943ec003c5f3574003e19d7c8002a081fb650001fc8088080023b2bd48480240802ac5004974801e0800989145e00800e3692e400240c564f900000480a60804505002c1080320806037000f8c80120803b9f007b8880340808b5d0005a08080870c20019208026ad001414816202675802b2129d0c01a20c9a50006c0800fd9070e1880b403f39000cc,
  0x8000c108000df1b9cc1008c080259f0048f880a208006c5005a3482220833e000de080ca8d00661c801608003772b1208801215507c00182003f4002c081d351000c5c805a0803e0f0080a8823e083489700072c802a02ac18010808012fd030b58810a0be2e7900000480423107e00048080276d004a50807e0800eed003f2c806a641580004e080013900b67c8032080094d24e480802a087f6fd00002c801008001150491c4801e0800e9b17dbd0806e08043bd004c04801e0878bfb00002880d00801f0f005358807e04349401700419b4006a0c1e7801e2080654b000cbc8208170c6400a20486f000380ee460004cc94a580008080748d0002d88012081ec5f0001cc804e087d2cd000128804094102800a808056230054d8800e8be8840094080155f0113f481c266e46000265199c400120204d000de01e85c005aa8d40000968252bc001c081561f001a4c800e,
  0x1b0f9c003e0800761062c98808a0804459000854800a08007cd8ede8080600800fd300e7c0810e0811e990000fc81dc40ab1c00a8080d567002bdc8066162070001c08001bb0bb428801a06153400720800bcb23af8080161ff56c000808003d708006f70043ad00160800067080006b1f3489009c15f720000e08080e70009ac80120801e0b008720806a0800eb10014ac800e08000ad08008c3018951000604177400660811d830003e880b20801c3d00810c80c010c854003c0800e9500bb44800c09a4bbf00000c80e6274ca801aa080b1b3003c5c80ac0bac0c018e0805e0d001910802a2d61e40016a527300044080170f017638802804e7c80126032034003c08003df03be8c806221bd5001c80d2b60026402ef180058080033d05f328802a08009230477848018080042d86ef44804a080059301fb1080220801b6b0221c48006049c8000923b0534001c5b13340002023f6001f0,
  0x81ec3d00014080700805ad3000360804209e784002485e05400260802983001cb8812c0800de700a2b0815c01b8c8021443fa70001a0800665002b1c805206b6e8000e080046971da6481ea0800d7907a688802c080090700737080100805d79000e70805609ee339000014804008048cd00411c801ed85a78001a08052130023b4808208001cd78267082d002f0d000de080b49d000bc4800c081af9b0001148026b0aa70009c042f380042084f7030000d4803c0800e3b00740c8004b5d5a4000c033054009e08848e7000020807c14b3680282080102b00bbd4817c08007ed05d04c80060801c130091a080120801d1b00e78c800c0801aa702579c8048080075101498c808a0800455217780802208032f3000e7c801a080013908153880ee08006850076bc80b4175ac400c265c8c0015004eee001860800a6108606c802a08002ef069dc0801848adb0001c08008f9008f28804208032cb00390c8018,
  0x80faab002acc8018080011503f4ec802608007ed061418801c02b9b00050606110001608008f93faee480f0083839f00030c816a08009e303a8b080ca0811ec004e2506e000d40a18e800c4080018d0386d0853c08000530800089034c89007c7bf90000140800283008de8805e02cd24003208059890104688016c5fbd4003c2221bc002659f8d80022080295d008e2c808408000bf080026b017f4d000604dc10001e08143c300029480181d4fb400081b21d4002a08002870edce08010080021d1e078080080cc910007c0802c0f00bbc880080883ee700002880ee0d4f6400921c7068013c08016c32f89b083020805ebb004eac819c0800a3d1f062c80c608005950057a880b60800557004ba4805a0800d0101746880480808ebd000b9881e00de478018a08009ef27048c8066080002b0a363880300706f8000208c6119000014802807a79c00080800b1500cc6480103c62dc001a,
  0x800b9300ec00806a080071f004d4c80f00809a4b009bac819408003a9268ce4865801fbfc004e080016f00d728800808085510009e880182bd4b8002a04aecc000a02bcb0004e08000e5080017f258ef5004e0b3da800b408013c30c0030806e08b934001208008ef251470807e4aa2d4001e02d388001052f3c8002a030b1c000217a4a0009a145df400383b01f4004223d27800be0809d9f006f54801e0800905002d00805a080013902376c803225abe80046643aac003e08349af000160803008024b5016a80808408009559ee3b88210155888023407d6f002ac0af88800f00803acd000e788004af0bf0001202df3c0020080980b0011d4802e0800b5d001bf0800e0809a4f0054bc806c080649f00b50480043d18d40030080db1d000d2c805a0800883029160807423ca38000a08055fd00042c80b408fb6d1000054803815bd1c0004,
  0xa59d14053a0801f910015a880b408009350061508038081f5e300068080a008022091434c080980801ef7004d308012022e740018080961f0016ac800a08000b3032ce88002080029500aabc804c32b6bc0108107ba400920801e8900188880303e35d800ac080364f0023a0803e08032b7000b148012080092b01e280805e41f13c00740800fe90020e48046081dd370004b0806c083e767000198803203b1d4003c32a03406300c0b8bf000004805a0800aed05f3388028080028d018d68800c16236000380805d47008e3080a00222900014080c23f000488807202570c001c0811989000a2c8012080240501dda880180219780012080040f0352a4800608a98fb00001880fc0efb500012080013d038214802c080048100aad480343e8dc40068080f635000e6c802a08006d902046880a00800dfd1fb198800809e6f800183d3d980058080a229001f6880140800a7500a73080780388600030,
  0x87bbb9000080820808aa50003e0b3b3c000c02b5a400305a6bbc00dc1ce3b400122e0da0009c08003d10539e8800663162c001e08049e50005a0801e0800e8701154481080810523003ef481b610b70800200860bab000098804e508b44003a08004b1012318802608042c500055480060bf740007e38408c00c0a180f40142531e400170081077d0008e0801c080087104120880a45382e003482a8ab000c6ae5edc0010a4dbdc001e090cd8009608000bf0262d480200810f75000d348018b99ec400040805abb0048fc80b405226c001e01e360000c080005910777880081f77f80040081683b00262880b4984c3000420801b41004fbc80360bc5e000240805a1f0004c8806808f0fb500005880820802a83022b9c806008003f5009dd480140808225000ee4800c179abc019c15e3c40014084d90500039480ac,
  0x82607d00007c806c02667400cc042dcc00a80800a2115d75c808a5cfad000780805003000aa080181ec310008801b4e0000c08008db855528803e18901c022208007bb0020f88202048b4c0014621af400100800623014d84808408003d7077ae4803c08058b5000c54802001c6cc00a60809ebf001770800e08005cb017ca4811808032ad00081c8186049668006c080dc0001e0459540084080050300d0148120100003d04c4f4810241f6b8000e080358d002e348006086330003c0801421015388800c08000d3358300809c0312c8000a080ca090038ac80569e714800121937ec04da05b15000601bca10003a08136b1000984800c080046318ea0c8156083207b000318800808037030011a8802205cc340014080a10f000f5c805e080023b10f8008042031b54000e0474e0002e0a892400323926e000820800e57004cd4800e,
  0x8c1bc100002c80464299f00038080031329ea008016085828300027c8056133b28004808002930070a8800a080036d37b234802008038ff00040c800a080150b0030f08096129edc00a208002dd073d408050306b20004e617cd4001c080023b03215480180801d4108961c806c0801b9100a9bc804208001c9019d40800c3d5e28003e64a51c002e048ed000200800d1f18cb3081a4091465b000028802a05977400460800b3f040e78802408104a1003ae0801e6feed4000e6ec8b80034100000b080014b3a716100303b400000480801bef0325b08042180000749b4d48084cd77e4009208003b30073c0823208003fd0084e481680804c070007bc80960466e000ea08014cb017db4801e08008276b34f080060804a0f00047480c6080bfad00058880560800b15066cac80580800043080006529ced5001a080035b033a4880a609de3c0180080275f00122480500800fd35222e48018734c8400a20801ee3000ad88012,
  0x27a6000a8080aaab0021b0805202001c001e02ffd000441f4a5800160864fbd0000b4862c08014e700157c80180809c2b0001dc8010080ed1100486c801e37ab68003203fb9c002802f90400200dfbf4006c0df37c006605da00000a0a74d8d00000c80500800329da557c804c055d040024b73ad4006c16f10401e008006b9005e1480620bc390002285b6240036083932900072080740a75b80018080c3e90096e880a008010930031c8800e080136d000db4804e40cc7000840802831004688801602f3f400240809581001eb4804e0816a9f0013f8800e662d8c00300800b2d26d1e4807208056ad014e48805a1917a4001e08006fb37e89880b8037ff8001a0800f670013948006080022300dd18802247b494015815916c0736080009d01d3288018080c595000c78801a0801bf7000e3c80120803001000830802408006170033088006,
  0x807dcb006b708002080096b0c2c54804e08009ad007130803434b408000203020c006002432c004839fcc4000a08005ab112ce080a808006a10028b0801e875ff4001e0800257181d28803e080010f08001330372950070040f8c005c0bfe9c050a555670004008000b508003d70279f10054216b88000239feb400040801795002a9c802a08000d3080015d048be900c804620800180801f49010c78805a045a3c00e4080e453002a04808a08000971aaa1880e401fd300048028f000028080010f010b30800c080023b080037102f53900a80808fef0025f880e40583800018085c0b300009080240801a4d0202f880200802f27000578800408001b14a97c0804e0800d690061d48006080061157c34881bc052860002603409400ea876c80021a08025d900221481040802a250ac2dc80e808001fd00fbac801e08011d703fd9880620406fc0012080007f05c210804e08061b5003f1c80220800a7f0044108008,
  0x95a147000028802a03d594003004342c007202e3d001c0080033d023850800202a7dc00241a0c5c00160801aad01aaa8800c080016700daa0800e0780740036080130700161880300805fe30105b880d2080061f002ddc8004080d0cd0004a48008080112700410c804e08000970800191142121009008015d7055d00804208005b30c6fd4806418000076e3ebc80f2080a279005f908358081392700012082ee4fc974001a09c56910000108046080ea2f00600c807408044c9006c5c800403f90c00960810213000b88801a0802777002e7c805a08002954b9380800a0800199080035f029f7d006209fa3b1000008800c08037c9000f50802a63a9cc00760802f5708b650802640e364004009daedd00000c81561aa828002c0800c837ad5808006080063d0026cc81b4080254b003264817c08117370003d480360faa68001003c7f8002c080079d0080b080dc0802c69002a1880aa270ebc00540815e030009f4843c0800e1701ac0480ba,
  0x800c311c5df8801e080491f005cdc80420610c800020800b8d006f7c805208036ad00c090801408224b90000b882040800b11023e0082a008035ef0008c0800a1e6e6400180800371015a7480303b60f400601dc27400cc0800059080008303540d022408005adb94f74805a080128f101a08802208003555f38d48014080036d080062b009fa5004209404ad00002880ee06daac0096059eb0000e0870d8d0000a4801c08205570000b48032081576d0001b8800a0801271086fc4804e08000c50312d8802c08a98590000b080de080f7eb001cc4808808018fd0a32b480f2026720000c4963b801c608018b3075114800c08004a91e5d0c8012080043f09d380806e0802273000e5c800a08053e900093081b00801ff31448d081d40800ed1058068827c0800823084c9080f606e49c0002509c20002a08007c9005ac4803608007c3029920800ca233e8003c08003b30eeb108028311a00006c026ad8004a0c445c00c009112ad00001c8006,
  0x96c5000102ad950001e0801273000d7480124aee90003e081e3ef0001848096080080f07872880f640badc0142be50a8025a08c12c100001c805e08011050134b8800235a674004008016ed000aa4800608000171641a8801e01af7c00484f3e0c006208008830188f880a8080224f12eba881a8031d2802e41b8c2000060800907001eec80460800c7328bd98804a18098c000a08035d5000720807a2f869c009a08985c30000488014a81b1000a0080020b04a2508002080016703ac3c807c088bd950000248006080025100bfb8801e08008ad5b73f4809e080042508004ff0035f10144343448002846c8a8002006d7d8005408006b9a173d0802e080f4a9003f24801e08000890286f8801e27b64c004253563800a81acf2800d81a92680026100001d448bec80780a4324000a08159010001988098054ea8008808007cd009fd8801e0fd674002a,
  0x8011c50528c0814614617c001e0d6b68000c0276a0001c08009ef0832f880360800b8d002e44800609f45000322b8f1c00727472f8001e08ab48b00005c801c0800bb972996c801e560dd8005c3c4e800030080024102b8e081080804bbb000830800a0807f190015fc8038080296f00094c806c96b474001607465800860800737da8afc804e0d4420001608004bd00fa5c804a080258100e3208028080c7670030f08356082e5670004f4822608006f1047088800c057b40007e08000c108352c825a080d4ab0001f0801c08005112a6228800c022d40000c08234c10001f880060801a9304d81480440c5ad3900000481240805f3300855c817403c7ec002006a5c400302d0944002a8ddeb0001891ffc000280802f4502d5d080140802f0901d42880840800ec3001cc0803a0800827056cf485ca2acdf800080800133235a9880240823fbf0000e0801208002f901a8fc8006,
  0x8001af04c1e4801c08087dd000a2c8002080019908004270186290028032a780002080317f0005ec802e05da68003c373f50002008000651ab3f0802808000473b60a08014a66af800fa28152c004e16cf980048035598003015db1801080806401004908807e08002b305a864810808002090800259041a55045c08072b300057c805a0801f49028bf0805408100a3000648801a076bf4008445a3e400d2050c08005408000c506e3008018080120d00e110804008017b901539080320801b230145fc8010050a0c001a08021c10bf9f880100800c5f1a3f88807a080261501024c800a080006508000fb029cd100aa089ed7f00001c802e080032b6975c080140801fe10193888004080094d13581080027aa674007e08002d70fb45080b40805b3d0114b88036080902300022c807208670f9000038800cdcdd40002a2817440046080042701d8e08024048d08003604592400b00803b450021a4813608003fd015d208450,
  0x1b9cfc002602e570003c046748007e480c8c00185187c4000a080f34100271880420330240012804ed0008a080a5c1007e5480200805afd00085480940800259667ac480f262f8300174080863f01280880cc024250027cbd3e48007208003cb01d15c802a146ea00028084b7000480802531019080804e08000ef074d24805451744c00060802363013bf080a8ca28a0002a1000049080008b0af8fd003e08007372fad9080160806da5018e7c801e1be5f800a8370f98001208007c300c60c80f00800ffd27c0548012080028d216d508006c446ac004404396400dc044f4c006608006d300979881520808f2d0012dc80960800293018958808e08264a90008dc807402347401bc08260a10007c482b20801f9103e01880600801e0b00b6f880180ac318006a7e651c009007785c00560803401005f78800c0271c001681dd770004e,
  0x802e3701e5f481ec0814e1300018c802c59e84c01500801e3d12045480d0080064907cfa481220cc050007e0e029c002e10b948007408083dd000370807008a4a9d000090802a063ce4000602a210004a0219dc006a120a98002008001fd0098788028080063d00f288813403ff700090ae199002700802a2f0263b08066081ca030003d4800a0c5850006c02e278002008036b9004768800408075a700c39081f408023c9037ec88082080077907ec24811c081f69300019c802804b69c002001c91c0148080986b0008c4804a261e18011408003d101483080360800bcf05b12c806489fd840006111210005411ac180008081d377000b6881ec29bca0000a080148d0013448006080031d2b69808038206c300130101c7000660fe9340108080022d03e67c808c0800abd00dbf4837802d59c0028082149100018c801e5e9bc00012,
  0x8000df1170b0800c232348002e0451ec000c080007146fd34801e0800e95005e38802608b0fcb00007c80a00807a110198cc8042080008b035da880604be358007203f39c00140808ed300057480764319a0002a37f224004e01a5b0000808000950800305021161002a2dc9640046080010701fd408048080bd0d0009f08050949c3000948e7958028a15df540588587fd40022080089b006f00806c080007108000f102a5590018057108001208012370011048020092cb40012021d7000ee1489440072093270003c081093d000108800e08009a9001c3c801e0800eed00e020803403a7280012541044003e0804ec1001d38806c0ef8000090026ba0004627ae3c002008009c70041bc80a608000a301f7e8805c0806217009190821a39a83c000e081b99100034080060800d13053aac802808006c5005f6480a40288a400580ee6a400b4,
  0x80358101d38080c008036e300070080a008029e90816c080ba080dbeb0002ac800e345d30003a08190a30000b480020821b5d0003b88006080078d08fb1c86f0161344001855348c00a00801e6d002ab4803e8ab560002a41f644000608034a50323808028080af4f000210800211e43c003a080015d0fbe98805a080433300045c800c04bf3c001e01f3b0003c0803335000d988090088dba100010880ba08000f10608c48066de14e8001a08322e10005fc814e4c8408002008002a5045238803024782800a00800be1003e2880060808a5b004eb48002052288004008126ad0005e88044049210025e0816e7100073c846e0800313004f48800a9fc72c00c608009351f91b8801e0801ca50075e480320800161013fd880340801de10012f0805ab78a3c00063889500084081fd8000808000c102d9c880181e8cf8010c082b3070000f0809608ac0370000b480a295dcc00008,
  0x804c0d003a588072a69c3c000cc8215c008e03c9300024293dd800140815eb3000160804c080007f18aba8802608011ef00667c807e080064d7a26c080349e077800120800fd311b074802a0cf8a00044080fbe90027588048080051708702880223a1b5c0012054ae00078216210006c0800035080022d07ce49003e581b9c00160d6050007408020e7018268807c0812f9b003c30805008005cf06e5308030080c64f000f70805205601c002c083021b00092c805e082337d0000a88312080155f2b440c8032080028701a65080be0a0f4a700000c8414082452d00036c81d4080009d192fe4800202df8000300800a9300bae0801e087d3e900008c801e03978800160801297011f3480802bb5740016080221b000ab0807a257954003a0f05880008082f2a50006b8804e080025f011d4c802e1d0520001408094e1005e78802808008e10bafd8801a102df40036091bc80024,
  0x80903b00024480165a34e0000c081eb0f001968801408009eb028060800a3a1fdc000808017f507846480940807c49000ec480301b17ac003c1228a40122085425f000178804643c94400ea0932e80128100fa800160800a1f00387c8044073c84004208007cf09a870807e0a78640004080136d16104c805a0990a801a0021ea803880805eb70013c8832608001a5c0dfb480042ac3b40006092568000208041e7032ac4801008029ab06c774800e080122900fc38800c0801343001eb0806a0418d40066084cc3700009080020800bc300ade4804609d92000f0080004330f3c0801a8a08cc00521b7338009c0b93d000200802d61092ef080040a4e680032063e14001292b2e0005a3e143c004e182090003408015f705c298801e0800bb702a14480d4a446ac00a60800065035fe881f40801fe70025d080ca080257300237c852a,
  0x8007ed0717a080122ca10c009a08001d300e5f8801a081e515000a4c80de08002ef2188d883e8819a980032080024b035c3c801208009ef003b00800656c8c40024082505b00080c80360806c55001fc080100800151090ba0801808f790004ab0024c005e080e7dd0002a0809e17857c005a0805aa30091f0801c04fe780068025ce8004820c0f8010c89d30000b002d0200052387f8400c60801a35023d90802a0803c7101e7448014092914001c17d0b40032080013d4ac54880061ca3fc009008558cb0000ec805a08006fd88d6a8800a0800cb90064748006058c380026080095f00a8c480660815511002d4080760807ef7002f6480da0800fa337c12081ea42a374002608012d100a480842008005ad489bc083100800e09001620804208139bd0000e48026080017f1d69f08046822f3c00380b9958f000004801602d618001202f0040024080774100759c8038,
  0x806d930014748018080136904cd3c801e0802da9000fb080360800b8d062894804e0508e8004008001910383e8816ea574040288168174013a027a18001602832c00a4088f1c002a080098f008c00800c0247b800280800551002b688050080064d0026c880060b7a44d0000048084021d5400be08007510038b8820a08007ed1404b4801a1000067479c2080482307d00018080244d035fe0804608007b5002c948008597364008402077c001e08002092349808090d68e2000220800829820fbc80202d7f3c0010080004f4e168c8152088a491000068805e0802d3b0bf66480e40802a2500e844818008001a308003fb00ae85026c0fd5c40010146874005008010c90113b48004080085d14fd24801808012fd004b9c800e030478002408012b5001fa0807c129ee800e6085bf7b000274818451c264000e3f729800121d291c00ac0803455088ee4805408003770079bc825a,
  0x457d34004a080179f1cfd0080e208251650000cc807e0800be11773c085ea3c383c006a025f08000e0bd08c01b411619c0072114c9000ae19b60c00381a7bfc0012a7564000c608c882100001480704a71a400080c3bcc003a08052ff006e70801a080b747000a1c8004083b483000054804a080184302ba80800a080001d080006d5773a500381b6ea400540c4e1c002e04dc58007e0a3d3403a208008cb61bf188396083814700006c80260800a7b002bc080342297b8002407fa70009208003a902488c801002522400020834eb5000188801e4d92b4000c080048b005144808801aacc01ec097310b00000c803e0806f850115908018080026b017060805408039410092c880120801bef04b94c8022146730002c0b77221000008801620475c00260800061363880806002b6c0007c0572e8000e1af59c002e4d2ef0001a,
  0x800d87748f78800a080424300050480420577e0000e080300d01ce64800a0800161076e908020080298700ebf08052096174001e0800679006e10800c080cdc1004c0880080829cff0000b8804c2fe830004209fd14000e08013ed00f110802882f4a00020081cf0f0000a0802808000a3080017f10ca710068081a2a3000200804c0800959018498804408003a12634e080840802875035d68810e0807a230009c481f2080299b002b88850a02cc2400ea09f9d0002e6a24a400606324240012038910007e1d3acc00920b63b0002e08001c900cd148014c5de2400540805f57002cb4802e08012d10a14788014026a20004808074890002f0804e23990c00460847a170000788090080089f003588801208030d70024e4804213356000182530b00030038c70000e01e6440040080045d01e63c8108080063d4d091c80020f1ba0002408174190002f880160801aab001164800c,
  0x8004690174508006080077900280480821c7340002a0697bc002013c634007e08003a90097d080a0343590000ed10824001208d285900005080cc08a6f8034e14ac44002208008e9024438800e0802f6f07fd24802e479c4000500800a6700c22080d6da5b3c0006030e2800780ee51800f60801843001be4804829b95c0032081df77000298801008001151b859880360850b3d00033c80120244c8003e083c0dd00050c803c0800ffd0032e4801e46d7b8002e072e6400420343f8000601b7740050862edc007c08003f1023274801e3d93c800b40801a8901c3b0807e080024b0112ec803009bb44000c0801319060c0c801201af58000e08008a500f34c80e40812cdf000adc809408000890bd33c80420800d8100328881e8493e580300076138004ebdaf64019c08086210067d483360801ca5001d28800608006a3450a1480aa,
  0xc0ebf401f60806d73017bb0803e0c253e9000004805a20a46000780812ce5001610808e0800a630021e4801859fb44001e08010e7028608807a026ffc000a080040f0af320801408008517cc478803c063ec0007c07f8d80030080d7a100097880201e0b78000608482b100049c8018bd16b400040874ef700006c801809f254700000c8026a6a518001c4da750007250679c002a021eb8006e163814002208cb2d9000018808408001c9035f70804a08079d900c99481da0c2f4800a26cb9fc010696b8f801dc08162c5001a008444a6100800162e68cc002008065a50018d4808a0c4e08001ccc6b40002c080789700c12880100335b8001808003d77d5818804e0801231005e44800608002950247b08048128220002a33c894004202f5c8007408004550072a080100802b1300b400800c08475df0000a8803c08000f108004b10193510050,
  0x2b168000608002cf4fd32480040803f37012c24800c08006fb00b034800e0800841912a908006082edd100019c8028099b0af00000c8030080006b080079d03854500080803a1f00599c80dc081656b000b7c802a0801675005c88803c0800c250698408080080042d0800443003ac1003607d14c00360daa28000a080f79100060c801e3023b8004214f124007e0800a93d122488026d5c874005e08010034701f080420801e4d047fac85f08c692c020a196dd8005a0e287400360800c89024308803c08003d1402a00800a4e387c002c049484000483db940026080015b036ec0801623799c00480244bc008c02fc2c00b409e26c001208007454e9a60801c0804b310093a8802a08002f5138aec801e0806443003ac880b4370470000c080652f0031988030026628006209197fd00001480346d33ec001e041f70008a080808f0004ec80fe0800a97aff0c082da1fcb540248,
  0x800bcb0687c8804c081c69d00057080380841c15000560806c080014b3668d8802e02d27c000212b49800400800b2d082728804408001a313c6a0858cc4b708023a080352d00642c805a0806521012d208030080f751000b40802640792400841ff874002a1c3c8800060803eff00059c80bebde5500002082e5fd0002bc80280a7634001e100000b0800011506401000e05504c0006091e88007606c05400e604e32000240ef738000601e10400220803e770044b88018599ce800ae0802e39003f3c80325adf8800601a9558005405e370004c098718001e4bb67c005c080010702a0bc8012080293f006e8080b80229b000440d9c88004601cb24003e940580006a0800edb0033b480e60805e390009208162080143b000c2c836c0802ff501abfc8004081b59f000234801e978c0000300abea0032091d3e00084,
  0x8c564400fe0800cb5054a00812620bbf403d00cbab402662d9fb8008a086f74001e08001910683f8801c1fcec00048080235906f9f08008dc39a000060c20d4f000004802e08010c11263a88036088b0c00602327c4007208006bb1907288006b6439c006c06a26c00ea843150000808003a923afa0802a8f93d40076080298f0349e0800e46a204002e1b5418003e08002e3008954803a080385703ef58800c08005652e5d2080c89004d00106080220902087482121c71200010080011503b4c0804a06f2a40054061cb40010dd81c403a808015831dde7c80b60666b800c014fab8001e345dfc000408628c001409161c00cc080159b000df4801c4693bc0048080d8fb008004801a08008830133b880160800da3002364808c080044500634c80b408028df002c24800408348c7000054800608016d907d0288020,
  0x21c0800343d9f20004e346884006208157a5000280803a08031450025a480740800a610633dc809c08009ad2312fc805a080060d2ae798800a1f9f140062086c600060080d535000220807c080edf10001c8806e05d974004c080038f01152c8062080006b08002d7044dd1005a080b9dd00682c804e082cc050000a08004080019112b95880680801a87001178802a08014cb2e331c80721496b0001e0843ed900016480300834c1b000374802414623c00be0875967000150810e37dbd400aa0800233315a40809008022a302a82081fe3748f40012080f15500050081f208004ff12dccc81f006b6f4003c2517e4002609ff56700000881fc08028210c9180803008b0d55000060802a080069d8be5ac806e080a793000230803408ab4a9000048801e049b54000c080018505874c801401c7e40042c91738003c080006708000c102e311007c0800dd5004e188060b9d8b8008a063e94000208075250026c08022,
  0x8002335d2820803c080bc5d0038b88068080cd3d0004588030080015b101e28800c08219410000e0804208064db01f43c801e08001cf00a5a08016642ce4001a0a9fc00034080004308001cd0572890068d67128004e080568d013f0c81420842b890000a88164495b6002b6080092f014fac8266272c18002e03ecf4001e980a9000540839fc5000048806e0a301c010608001bb03264080140800161022b2880840802fd10008f0801c01de98000e6450340058369a740020039614005a1b8f68003a01cbcc003208022210082c080060835a6d0000bc8064080074500d1ac801a2c7db80036080011500f79c80ae0805a010089b081de08006fb01a70c8102080031d07575083e408000ef080020b107119008a0800cb5936894809c0d06d4001a08004197d77a8801008086ef000438805c080033708004c10105d1008a08130450003348094029afc0002080010d080066502297100040416e800380800251d292188048,
  0x5343c00020801543078b98803608275230002fc805e080050b00e9d081ac08050e301e488816808497150000c8834c080373f030510805a080202d0907148062bdbe2800b208211090003fc802008122470005e4802a0800fa7004d608004080277f00b8c8805602a7cc000433a2e4000c080036d009f24803c080004704d1fc800818fcac00ba0802969001f708004178b78004a026bf4005856133c00b472da9400440811da10018ac80425fe3f00058081f7ff000720801e090c987000024803e0804fd900051880280b7af801bcdadd2006f608093d700b3c48072125a30000808002653bfc0080060b8714000c08270eb000adc801208467a7000218803408002393b9430800e01d3fc001208026c90fc3d0802402c64800280801df5000c18800208016e1059dbc8018c1ef14002e0800509017fe8804411a320003c03fa8800520260ac00180801ca50017c480ba,
  0xaff9c004c092bbb700000c803883041c003a0800c9d50cdd8802646a03c00220800c25031ae8804a1cc19c006a080619d00327080260802d1d0024348006080050900beb8807e484654009008007c914923480460803ec9039f90804a080055108005ad0037ad0136381f90001e0a3ecc04380811659000f9c8024080062f17133c810806576c00200805c7501139c804e08005fb6b7b9080060816a950001b480040827e9b00027c8060473214000208011e7038018801c080071f51b460807a06e2e4003601e680003608362330004048066042a18000c032030004c03c5b8003c080e053000360803ebf5c0c001208001b1116380800c083663b0000c880a2028cf4006a08004bd1e2cd0824625236c00aa0ccbf000ac04b5e8002a1c8e940014080cd4900155c80060804609041ff080180800f5b0dcc608018dc9930004608050a1036714800e08070c700b6d88046,
  0x8016ed0ef364801808038410011648012080009d0fb7c0804808011d71bf33080260802b4001808001c1062c84809a08008050a6500801408030790039c8802419c370004c080134500985880c60800a2101722c800603d620001a0801b55000adc8018b21b34009408011d1003c0c80bc080076d01deac846c03435c032c218d2c00644a7594007e24da88000808000a319b9e88052080c221000a8c802cc99454001016641c002c081683b0000d480069b39f80066080035f00a62480100358ec007e027870006008002bd0062708014080c59f00039880120f442c00407279a40032080003d078700806a080457701c6d4805a86ccb8000e08047c300a45c80be08002410797a0803c080136904318885120801ec501a5f48016893da800262d3fac00e408009ef15fcc480544551c4000c08162c7001604804608a452d000018804e70b294024606a8f00026,
  0x8038e3003574800a08002ef05b41084a403dcc800244c42e0009807aad000720617bc00120807159000478808a080001f2963b4802208030a3040350804acfec2c000a166488003e080e72f000ba4805408071cb008d8c80600526ac001208001df1394e080480804ce7025fd0805e082383f00018c80a8787164003c08075bb008a548024adc79c00061da348003c47934000121c1bbc002009d57c00ea072a4800642733c0000c080166f1f6698801e045a74000208000a724bd9880105338f8000c08003c7006f90800c0837e05000588801e109d7c009c080115f03cffc802c08015650011148508de150c030e0840165000220802808101330001508042cec75400680800ce30493e48028048c84003071c064001808008bf0041ac804a0800d4f60d34880420809da500c5cc801c6892d40032048ea8001008702590000d8805a,
  0x297f0003c09bb08000c0800503014580807e080127d001554803e0802ae3018418803008008ad007c88803642bbcc006a0800061080011904837903c802805800400803481013908802008078250063688064080025f1b35d0803241bb74000603a160005e2cb1c4001857642c003e041de800524d7abc0008080efc30008d4805408f4e6700002c80180802bf900a71480040800373040dc4801e0800c7300aa888080080416b01565880041a17e0025401e1b804420851cf100012c801208011e70f99f0803c71b6f800500800e21005d68806059e01801f2080007108001b10579c5019007760400420802a83000ab0804817e260000c5628a8002008001cd0180588006080315d01546480120800aed1afaf8804208052db000554802e08007f73ad0b880081a3a5800640800883006f608042081b155000084808a08004e10043988240123588000c520e90002c10f1c8014a,
  0xae688006008004c14da4b881300537a8001215e40c001a080134500a360803c080002f08002870fe919010e91afec008808006d95e54ec815808584b300007480a208000ef011be88028080025f006798800c080a5c50002a0808006b8a0003608001af39bc9c81da08016e119b70082c80809ab7000a50804a02a7fc003a08004b1261048805c030550010c080011b2a196880480814da3001308803681651c006814104c000608001b705cb40802e0be944003c08039fb003f9c806e16aff0001201bf8c002a16e718000608002b339b5fc801608078d3002a60806c052788027008024fb0010c8803201e92c01c86a36dc00160813dbf001b18803e1b43ac0030a45bac0028080436900141c80740514f4002a08001bb00a460804e074654007c08013c300408c812809021e100001c8376080006d0800083021c31009604632c001208000df08000e9077d01001a0482bc005e,
  0x9b99a4003408019b100219c820c2127f401bc0b38f4044a0801b471635a08030096580000408008050091388024344bb000020805fb30004c4804008018c707b864801a080220f00728881a43c0eb0003004fa50000a721cec0042080446f003a38801a084f40900008c80580800fa1000e6480140801391001dbc8006080058f01276080400634e0001816c8f000140800ae7bb9af8801c9c135000c62c37fc000c080014b18333c80aa08003a934c2b8811801a748006208000ef010f94802e1522f80024a8a9800030080ae4d0004e08192937bb401563a3bf001e62e4fac03ea080cfc500591080020603bc00060800ce31902a0804208b2e2500001c800608003f58ca9b08076080b59900081c80140800e95153b54800a08017950294d8800c080365300ab908068081b1ff00010080362f491c001e0701a80024080038f007e50800611191c0036,
  0x802921008104801208002c5050ff080660862ac00702537f4007e93a00800146c6c40003a160a7c01e6714900018e08009fd21b92484ce4264780114080010f03b02080e234eda4001a080028d0088b8801e5ad804002801e0b40002132988008e160f2c001a02bb8800460867fb700003c8012594fd800140806b5900515080281d1ae00024080002f121fc8801808003a1be0c6880060812ac700054c801a0802cdb00291881a2080bb610060b481f40806bbf000254800c02581400040800bc300695480aa080f7bb000388802e2d99fc0078180000db39a8484800800053080007f242e2d005608040df0015b080060805d7901362480283a31f400aa08081530003a0809405bb1800a283703c0054080023900a50c800e080044f024e30800a60734400020a543230000088060022768003c08016cf0208a08046a4bc44003e0471380096,
  0x3fb8bc0036080039700acc8809e0820a11000374801c081c901000a8c803c07ca4c003007167c001a025c58001c08000a70f05d080781adf00000c2acc480126083240d0001ec801a0d2ff8004c08177610000f0805c0822fbb000188805a07b6f400d2055fc001f00251a0036c0801c8d0a2a988032096ee400120602800016a16424002408002e708002f9006235007a047e18000a254f94004e25d7a8008c08000e90e96b0803c08053810276c8802a0870aa70000448094080363b00c0e480cc087959b000024801233b820006e0f0b6c00060800d69005a6880249ec7b0005e12d7f400f239125001ec1fe358002808001b7080028100a4b900440800f171a8e20812408000530a141883cc080169f1ac940804408020ff00be8880462058e40038049fc4007e0801ce1000c40802208005b30f8d0c8018097419100000c800208003fb148c88808a,
  0x8a89230000a88006d1d27c0030276b94000c0800cbb276c3c8012080118d0103e0801e10065c000c08011ab04ba74801404a414007c080044302040c800602d66000620800805001c94807e0805abb002860802208000c5133a4c806e19184004620859413000254845c0800f59001a5480281c73340012080d9b50045908066258ec4000c0800107ad47bc805c080044500608c805a50dc800004080319900cdf8806008002f98214a8800e0800d870490cc801608000ad6d2f90803008043cf000810802409b6c29000018804e080242900a0d480240800bcb00ca7480069f9a08001408013af3d9ed0807808007450099408012080788501418c801e080470f005b60801e7764f4002e88801800420b8584000e0801b5504983880a00802e1f01f2a8801808008bd0103c880480800c0703823880cc6dd8b000dec2c1e4002a0f2880003cd487b8003026cd480134080009d0cc8c08016,
  0x8016f70916d0802208017b90e0c34804e080029302049080080800125010700804808035bd0025d08066080082143c19c80061c1888000c08038c9001180801e2c149c00580ba09c007a0800943049de0828008004ffb5b8a0857202bff4002e080edc5000960801e080091d06aa7c806808001b100cf74801c08016d3084e34801a0808095000568800c08005511bba70802a8b10cc0010080100f06531c801a0817e330002d88036080296903818c8024423e6c002e057558011a08023ad063a2c809e08008f500ad9880b80913765000018804edbf17400ec1be90c004608000c141e728809c080005325a100803c08073930004f880080fd268004808024df027de8806a080062f05d0848026ba6ef8000c03c050049e8def8400280803497000954807a84c4f0020408003b9080055700d409000c1eac9000e4081b8650001188064036d80001e44f7b40032109fa000660804c7f00162480a6,
  0x45ed4801e0080464501e6a88012b405f4051608000a3401b388026080016f125cbc801c59219400a810d2ec00180801421018d14803e10000599acf4880180800aab12b3c8804808003e57d2fa8801ccc88800042176454005a080802100bf2880244d76000008080003d045fd0803c182d680004454530003e0805441000ed480120805deb010a50803c08018a7001f48803c01a7a0000a081a8b70000fc803e080bdbb002e1080ba0802203106c4c802a08000fb0225c8801e0878d6f0000348066864280001e06013c008a133450000a080580302f5ec8032080018501d978802408346e70000708066080088321091c80c60800c3100609880dc080008b088e608498080163d0a7790817c08022090f21588036027bfc00045bea44008a260250008c080040f00f938803a8f9994014609c231f0000088004bd20d0000205aa3c000a0800029080017fca5be900140b1fd00030,
  0x301f0c00d21f3ee0002208012bf0013bc804e0800a99001e00804e63e43c000e0206c80142260d240014080011b03ceb4801e09183ff000020801c080031d3b773880120805a0d00119480120800aed56d7208038422ab0002e2afe7c00a4cff194002e1acf70000c2d35b80044331fd0001c8a45780036085232b00009c80081297c40018b2caa40082a0d388004e08fbdb900005480420802a4f02f38885d608004c101d3c4813e42c66001b22d253c0054387884000c28f76c0052d879c8001a08004cd00356c809a094530003e08004bd017294806001f8c4000a0800509004ce080721fcadc001e592b00005a0800e4b03330c809204cce8003a08010b1001fd48006082388700079880a40bde6000180801327044950802a0801567000f1c804008135af0001ec800e08013f300644080520fd1ac014a,
  0x9ec22f0000188014080078b00599080100809d550023d08014080af09004f78804808041ab004b2880720812d55000a9c801801a954001808005ab004c24801c23fdfc004e044be0004a030dfc000c0801a69005fe480a82aeb3400820807895006420802001a660001e1f493c00ae07671800540800f4f0414a084ec25e05802760c6ecc004e0846e41000280807208034bb02156c8028080c46f0028d4802c080792b0008a4802e08001b7080046300d5a9001840000039fc458808c08bf900088080002f080055d0c2641004a080d45f006e5c805a09bff01000008800c080001f811820805214775c0024080095900ed54802a080030105d2a0801204eef4003e0800c771efa008034089a480012080092b00b5a4802a0397e00078080229d01f6b0801e0a269c00440800067080008b0bbae5000a080d2a30034f88066080074b99699c806009442ff00000c801e080051108006830042f10072080275f013a1c80da080002f1658c8853a,
  0x23f8d4000c0804c79005a9c803008187b7000744802c0801bd706beac801208016070685288048027728001e080582d02936c808808013ff0ee3a4800814528c00be080227501f5c0805629240c00286780b4010a029950007089061000246eed88022a08010510140cc8466447948005a0aad4e100000c80c20800c830019908046162a1400260d5868006c08001390f9580801e1921dc00340810f610001a4808004609c007208de38000c166c60002e08018df0a896c8014080338300116c807008001fd443cf48024103ecc005014203c00100c65c4002c0f36ac00784e6944000c08054f703229480040802ba50017c480860f6800002e19d60400e434482c001a051a8800660801459001054805a08cf7a5000028800408013df239be08438051870024c08233c300022882100d57c8009608016ed012444802a,
  0x33eac00b008020ff0067fc802808006fb15d3bc802c040f6c010c02706c00660802615004fe083aa08003011880148132084a3c5000068813208a844033c07d944000a0801639082c98802408143e1000450800e08004810237f4806008002e308003b300d01d000a080283f004440801408010691418f8800a080406d00069c801808018d70089c480440817437000d84804608007edcb82c080f008000c50800209176a61001e0800be9489414801e63b028001e2c955c00620b3d535000008805e083e84f0002f480440800cfb165c74807c0ab9d0900000c800e217d90004809f880007c0800f29088d5881200801d3f0023588186080eb5b00057c804408001e7007594807608ed88003808f33800360803745002a4c85b0a21884009208002b3057b9880a209edec001cbeb6e4000e081066100455080221943dc002c08116ab000844801e43c5b800b40800d690f7150801608064f9000fe480060800527009858801e,
  0x1bb40015802bf10008401e11800fc08002ef16d1d0814a3c560c000a0884c2b000138803c08006df00309080124b59c4002a080260f0030a8808ab7d734008c7a289401f208081bb0018e8802228db44003c0631bc00084ea64c000a02d07800080a405ad000008800a0836b2f000054801e0fc70800fc843e1000126e232c003208c3a7b000038809c0aff300072027f5c034823ecb40336668c30002a0b6524002e08021dd0623a080480456f0001808a8eb3000060801808010930062d0802c080b633002c68812c080042508007db0056c10058171150003c0800829162fd8801e082a353000b0480a40800df3047ac4805808004d500e6f48008080013d0115948004080299b001b3c801805684400240e3eec00b406d9140018068124002a080121d00d63880120820c8f00132c8072074be000083ba7900022,
  0x23df804a80801d0903c348801408cc80001802581000d80802ce1012b608040085ce0001808003c70437d0802a906ce4000e32e180001e54d5f400362ebc680048080dc31000398802a080a97f00073c806a029e2002d6089eec004e1b6588000614919c007a08001e7008c7880460800a9f44cb2c800e1d7f500018080262905e70080900801087004b20804e4b463c0018080eb31000304801e072e18012ad970dc03ea05409000060800ce307a36480080800f4f018ff480720651500006ba9fac006008003010084c4802e08059db00697880200803ae50005f88034080179500246080260af5ac00ac5a062400b00c0cec01560bc17001f208208c700008c80461fe3c0001808090c50030f0800e0802ec1000c7c803c0800bfb002194809a0801fb5012fd8800228ec340004080044f0075fc804a0800125014a988034,
  0xd45c8005619589c0030063d4c00f00800b8d06f814802a080833f00477880eecef66400d4080094d00b6fc80c4080108703186c82780b12a400340fabe4000608005abd67ce8805c080014b208ea080122b47ec0036080071300fc70810c5c101800242a82500024cfe7a800c208040f9027a9482be634fe802522922a40042080036d010b80803412d308002608001910e266c80220815d490002b8804e080155f0619148006080128f05fe208018080055d773250803c0807dfb00754880261e53fc00360807f3101528080d6027c0c002c08018df001fc481740f13b40186080016f02a9f88004054a80009c534978002408000df08001150b0401001e0800355004bb480081eeb9c00ac080032900774c80020451d80012024b4400d06478bc002a08000c7363e40803620ab4c001e08001df03f9d88036080007f9bde7c80547707840146,
  0x8516e30001f8804808001371d83c88062081f951000184808e0800125018a388018062268007401b0d001124ca84400624c5db8001209a27c002a08009fd339fb08094325ed80294080c4b70032a08008862430008209b74ef00000c800201d7b8002801c6380008080e339001178801e0ba584003608e1f3d00004080162578ec008a08004076d87808032080229f08116c80c408ea040228080c4eb004ac4808c4957b400d60809b1d001f80833008006830592e0800208078070004cc802a0a69bc70000088030080030500e9388060080a3ff002d688010123a08001a5e2d9c00340801d950042848014033df400120809a25002da0810e0800b7b04270c823a08008c301a450801c09f3741000018801a028534000a959490000608018370047f480c208014d508ff00805e08015d70074c4814c09748c000c14dc34003a08005511a6ee0804e1d3304001e,
  0x821adb00009480d834d4dc000a0860b4700003080061684a400145230fc001e1318400294080f78022608002d707e0248054af2dec0002028960006608118c900076480160801fa50288a8801a21b024006c098c2c001008003a95c18c480a40800f6700eb0480100f3ec40072080006b027750803e081cc0d0000dc801808002c503913c807c5c10e400660800cfb0cc2408068026710016c0664c8006608125f5001be4801808004eb028cd48074097edc001808be70f00007481a401d224004205ad48015c08004d52a3f80803619880c006a03bf400006077bbc0024068a24011a08029a70032b8800808002dd213338802a41b92402bc1df64c0114080114700a254806604a808000c080010f018270802608003d1074504801208004c70374208006090748b00004c804c08000c502e7ac81940801ebb001da481aa08009a30196408094,
  0x8024670086a08030080002b08f700805a0801b59012f0c801402fb84010c06b06401943b9254000a0800f6702b7d0805008081df00dcd0802409cd78007e19ed84000a0801d9f0008b880440815073001e10803408008f500a218818c08000c708d0908176614b3400a003776400c2080bed9000ce0818a06a29c002608001bb026840804008018770075c0801208001b1a9134c802a08004bd007428802c080059300bff08064081afc5000558800208058f9000ba4817a109ed002620801bd109dee48192081b89f000258801408001af00afa0800c080154301e5d880de14db2c003a080010d157c088002080939500272c8040099781500000c80020801a230223308030080dd870001d0800c03a68800040571500042081461500344480c603d140027c063318013e08075a10003e4810e166770000808b25eb0000a0805ea8df74006e07e008004e0808077003dac801c100008903a8548020,
  0x1031d0001a0800d1f0191a480120b9c980010026dd8007408c9e8f0000508052080006b04da248006747a80003808008151df3f08040115b30002c0b1e44300000880a60800eb700168c82a2a3c1d8002e0affd4002015755c003a0ba048000c0800737003480805008003cb004e20803c080002512f09880fa0801327008bec801270fc50002a123fcc000c01b02400b40802a4f0063fc808a08005c907348880483ad9e800c60800971badefc83ba08083d700b6e8800e081da95000b8c80364fee50003008316f10003708012080105100ec74804008001eb009a1481282540e400c08526a400e8084a3db00009c800808000e33ab3bc81f222b358000c080002f373de080160cd92c003008000b50380f48072949a10001e0806d0d00decc804a0802f4d0445a080c0082ab1d000460807008004270b3d0080c002ef800158080079d0c0f5080700837ad10004b08048,
  0x223a80002a0800f4d0032ec8078166414004e088c80f0000a086f608003d108007d300505d008a0800469404f20800a07b084000208096cb0018f880280b7e2800d40807baf009770802203ec04000208b69f50000288016080227f0008dc803e0718a0000410eb580038080682d0142d88024082674f0000a0801c0a9e780002024bbc004e080010d0837b8801007396800c83784b8003c080015d0d7f2080a00800905025c208054080645d0186d880486b41f8001e0804c4b009c54800c1313c4000608031a903c9a880c008002c50063d88392080f1b700040480240808c89000244801c0a2204001801fa4c002a080188f00372081940810957004bf88024bb361000280800dc700c3608060486660000808004eb04a6908016684f0c000e0801cc90118e8801c024e10006e080013d9c10f480a208032990030b082a60802345035864821c0b74c4001ccacc2c0072,
  0xc5888c001208001f39a7d10807011c730002614998400301bee34002a08081b300073080400813d5700015080420a15a4008c0803a87039f448018085cdcb0001c480120479e000164b581400602aff6c007a080013d022dc080300800107544ca080180805a2f02713080a808008a5045d6081b6029554009608000590e3fa8861604d1cc0068080011b0289dc8016032ca0001a080060702dd84804008040f70008f48068080157f0082fc808e214f80000c0809221001b7880380800565430d48803c0803db500368080180802653003550802837f200002a08002b3056514802c080afbb00767c800a0d3140004a5ba494001e025c9000100a8e10002a0802f6f004434800ebd6ca00076048234003c2872bc003294cb380064373830003e07ffc4000608046d30005c88064080109d1ba80081260802ba901661480080809e2d0018bc8012,
  0x8048f7026a50804e080025901120480580802ea500102c801244e6e0003808005bf434110804608000e52a630c807408004fd009ca4806408000e3015c0c840486fce4022c0b1fcc00c6807378005c9fecb0016c080658d023ef880e008031ed038fc88076080164f003c3c8044080455300985c802a020f30003c0800377006fb88054080160700623080460d8eac0006035a48004a07675c000408000591b41ac8038086e53f00005c800a0a31e8001a0801f0100b554800408015111c8f6c80aadceab80028032ad80050080094f6337288060080029303c208801e080188f0010cc80be08028750005a08120080b6db0007e088340806947003bb88054080f6ad000150800604101c002018a7540004125f04003c1310ac00141c592c000620c290006408012372a58c8800c080009508000ad09d231001a08040a9005e648006052730001215a394003a08003590597188002,
  0x82bd1b0000bc82aa080079d3342f082d6080037700864c815608030a3000af8802408000531a20b08162023754000c23b5fc00746fda74001208004070c8f38802a0800b5d0435bc80300804ed1002be48066135218004810a1b80010a1f178000e03650c00280850eed0000cc801a08029c30006f88042080107b00961c80545fc23c000408001070251c480a808009f5013704803c0800043080006b055e9d00b608093b300061086f008005d5002f50802a0a0f64008a08031d5002e58800a2bd22c0056080017500afa88018080762d000548802e527bd400ae0801e171626c0802a963f0c007808002e30ab8c4800c05603400020800a210020608088080042700519080122daf5c006601ad6000c622788c001a089121100002080760810993002ab4809209c13b30000108040080ba4100147080660202d40036080015d03049880c84d7cc8007808005ab01530880040805f990003f08020,
  0x30390001209c09c0014080bafd0020d480240809f370002d48030082ce6d000ac4800a187668004e7b1254005a26b038004a0808911004c0c816e3eab980016080782b00c3cc801208009a3005a788066098b2cd00000c803e08029650013308004031de8002c083ff5f00013080100b6790014a0800119027d8c802a0806ee3006c48803008187610002e88122bc4cd400cc024ac400ee03ac50008425c0f8000803c2a800ac0800a7f0e1180845844383000820a8f54001206d0f80014037b80000a4ef45c000262e8b800065d04e4007008ba64002a080146b001f988024bed160000c0802c9f045618801a08004a30dba54809c0eca4c00280804e5f0258cc800608000a701fe0080ea0da3ac004e084157f000090803208016930b61648006223ba0000a5b0c44003e0479f0004004ce900026,
  0x2f82000680956b0000c08005d1003cc8803408001b7080029502c9d1002a083534d0001bc8060731964006868e874001e08016cf0103f0811808001618a36c0814a0800a9300b58c846408053810089d48016cacc68002608075eb015544800608188b900026080121a1994002e18642001be0804b2500135481f008000ef0a422c8008a1a5d4000a08003b9126d20800e0801633024394800c08047390061f480100291e40096080006708001190a28a1004e08abe030000248048080031d00648c805a01c2000102080061105946c80180800a7500357c8002a27c2800122aa574004c08001c100bc4c807e080024b0b30d080720803a67002afc80c00800827006a2c809002fcdc0074097f26f000014805a08744590000508012267a3402fe08002cf538ad0801e080529d0061a4809e080aa4d0071c8822e08026690d7c6c8210082213300121c80240835045000764801e0800b1100a0a8807e17ae6c00160739500030,
  0x804b4900064c800612c338003008038a7004b5880160803cc700cd2c8006439590002c0797f80036080417b0019c480700801b3b014c94849292065802dc0801c3d02a1b080964040c400d408456d9000214801c0802fdb00de2480061b4938005c0380e0000c08040f70271188016080152500a29c80380c1ffc005a211df80046080009508000a70515f500080801b6b002dbc802408000b50fe15c801814b42c0024082e0010007b48024081acfb000424801e0806ebf0007a8806c028540004c038da8008c0801a6b00101080d2102fbc01a20800b7b0040f8835c01cff00190213510000208004250056248042035f48000c08394fd0001f0803408adf800182c65f800560804d05000db4800a6d1aa8001408000f104ba30803c080043f030508809a08271a300033c8218080207700cdf4808a646840001c081a4a7000168801e080be7f00396c8026080035f08e7008010,
  0x2f68ac001e084c25900013080460802a25072264804e09629ef0000188030080614b00ebc8802a080166d044cc4856c02a47c03b40820f830000d480400b1d440014080024b028d3c8066080023900ce808012476b54000a3c2ad8000c35a0f0001e0800eef18b544800686f8f8000e3e4a0c0154671a84000e080a9d90069e880181ff138004c035940002002a80000040800f530012d8801a080f3770008fc8034134de400020800b231d318880d0080006b023ce880068ec89c000604fda0007861cf50004a3778c4007e08da81f000020812a0800e59004bcc826a408be803d4085fad300005080a24972f4002e080179f004d7081a6080509f00715c80166f8568004e08030fb000564804e080013901b600800e08003fb009244800609c5f8b00000880100802047051eb8809e6258dc00c610adb00036080189b247544800a0a0470000e,
  0x8089d1008790802408002cf39fdc8802c7521d0002e0802ddf0026ac8014023ce4003c080094f009e0c804608100a5001068801405870004c60800fad142df482cc0382c40028164f1c001e0422100020080e3c5000730803a08003d10067ec800e0800e27053d80803a020094000e1e0170000408004c101ff98806663e7b400c6041bb000748ad718006a07533c000c080215f008db4808401b96c00800846bbf00007c8012080060762d31080040803e81000b28803803770800121a50b4001e080083f00e6a8805a0808aa3002fb486f4080e92d00207c802a61e97800440800a6103f140808e080619100ac44809e080763300eba8802808005030a3fc880240806fcb00fed080860805c4b02e18c8070a6da9c004e3ac9f800240801fbb13a280800e4ce11c0024080076d002dd4801c0c6bdc00149654340076080007108001f30f4831002001d95000a2,
  0x808f4b001db88078027bb8002c081708d000310801e2b57ac022e0800ae5002648805208012d11544dc8092080011b080015b05fdd1002808009c70f5940803851877003a80800049080018d43d00101b6080004908000536c8ef5008406089c0046100000b473100801829061000600f9ab00072080012504b354804e5af510003c08006f7432168808008005950126888016084317b0000fc817c16a584001608005150379f8802408001bb026e80807a3b8d7400b233d1280050080395b00462880b2073fbc000e17bef8001c0801eef0022b08072083703d00006c80263e032004a41ed6880040081fc03000a38800e08004cf0184c4813004116c010a081d521000c88808208011a10082bc800608099cd0067f8801a09d1d400481648f4007e08d77c7000088803c11a400007008004634624e0803c0803e6300124880fc080aaef000ab080bc08008f93805b88070044d780014125ab00070,
  0x9e11f90000108018080df4b000f408048935390003cac814802566ce52c00c6177f00003c0c5f5800c205ed5400301c65a400a8080026508007130060f500220801aff022770800e08001990095d480961482b800a20803a27028e4c807c068f94000e08007cf1591f0800c0803925000d48801c0c9c60004a0800371008d9480460bca00004408003d101d2b8806c50dbe0001e6b3bdc009c0814b0f00011c81bc05e1fc004608025bd006858800c080011509abf080320751ac002808017b9090f248002080dd8900105880a80803a630122c8802a0807d63015f5c80960800b572aea088016a2d8b400180803af300d37480140800185030cec802808001c906e3f484c4513fd4006a08001010979f88060533dd8008003f7480066081698d00026c80f40bed1c001208032350018c0807403a438008e20556c004808000c1080026b01ca65008c0852c0f00016c802e,
  0x428fb8002008076b7003f588012084c5b50000ac8030080074b00b89c8064087a7e30001a4805a080aa5d000528818001fb1801d4080031d0198f0805c0b5915f00000880040800e9538fcd08060c83130005608030910022c48012080038b02ebe0811208003050054fc80c8080b59900046c82faa1ca08016c08003b300af2080021a68b40072080170f0436a88012080074f005aec805a080a4b9000220802e0800337054834800c0ff1a4000c1b9954003eb091f801080800907005048805208004d5003f0c81048512f4003c08050ed011a94801c08002b308007eb00537d005a0512280018088cea9000048810e080a41d0002ac808a08007ed283bd8821e20eb3400240802c590ace8c8016080013d080022300c649001e0e4f84006c327dec0056080675b000bf880060efe0c006c08039af000d3c812c08009eb09e77c804c08001fd080025106b93500720800061080035f0e325100540800ceb02b5a881e61e0804002c0543c400ba,
  0x81a1010001888006080037708004eb005315001808028df00079c801601c020002a08006550030cc805c0e040401c80802e33000b54803c08033eb00229c80fa080028d0800427015f19003c0805f95024360802c086a88500015881b6067e4c0156080baaf000670800a080493d003b94800e08042e3000e808028080094d017a30802a41f334001808015051b7b9c8060029d9c003008008cb01071c80a2080124106d128800c0801ad500f45080f60a155c700000c804808193f1000564806e080262900c058805e080cbd50001bc803c080357d00bc4c809c08000c708000e51d8d65003e0801ce10066508010757c5000b4080046900bcb8800e84fe84007e4a61d002d00805c1d0019308048080023b0213e0802208020ed0014c4804293f378008439b310010a0808b130001e4813008341db00087c810a0b399ef000008815a08039b300233480b00803565001c3480dc06921c00e00800d87001a9c80400800d6958829480180ca7340020331334003a,
  0x80015b080040701118d002e0800cbb0012d8800208266f300049c808203d4a0005008008dd02dc808012044c2400340800c7301638c8084080063d8c694c8044080247900f6f4800408179950000fc809e73f72002860802b3d00726c80061e1728025e072dbc02e2091ae8000208129b50002bc801e8f72f8003a0801d5d001044803e083441b0000c880700808ec7003dc8805a0803cf70005f48002085138f0002c08076301c14002022cbd4005e0801ca3001fc8800e08049d300f58480100802aeb013eb480920a249ab0000088028085675b0000488038080be79002a0880640803929017d908014028028006cd8da5000180c94c0002e62177401580800509029adc80e408015cd00233c822808eafc700003481720803ae100334883de081abe10000e48030554de4009608007cd078ff0805acb70b400120800e5d0b17688086d7a284001e1c33d0000a0ee53c000c074574000e,
  0x8cd3002b8080f72d000180800e0801d7501337c856a03bc50004c08ce64500001880240803be10060908030038eb0001a08273890000a480400801003209ba480b63a9b7000160ebaf4001a028490002e0808b9300c53480380729ac003a080010d04c290800c3e3a7800680d9b580036081b2ed0006448016080019902e770804a0801a3501df0c80644471bc0006080b569000528801408073df000280802a0803a6d022dd4800c03fdac000a0800be101a700801816ecf000203efb70001808000e302636080a00814b39001020806e27e774009c054664001c4a1c3c00740801d6304d26c802e084c9790000f08066080b87500015c809e08000470800049091f2905623a233c00c8080247f00070c81aa080302907eda0802e080ddcf00038480080919cc00a622a598001208179b9001434806c0800fb3001af4800e08161f90001108058044a6000020816399000724806c,
  0x8115eb00168c806614b890004208271f300021c80482bcac4000c11e35c0026080f7eb000278802a4c94540024080017b00f1f4806637fc70066017ef9000f608002e74076bc8028211e0c00180800f0700156c8038080d1e30084bc80940818dcf0016a4803610c2c00002108df4001090699c0018080e8790046a4802c72ad74000a0802063014100807808000b52b551080b00521900004080008b6316c88018170b6800a8080fc4100223880ae0e7fb40026080020b0161808028080013d00ca50800c081a99f0001c8805608004e119003c801608003293288c080740800551005858802a0800281613b7c802208008bd001d4080260fd5bc005838bb0c001805340c00360800871002088801808004638c8e18800608067e500057c8048080078b015d7480d20272b80054081b62300015080060b3fc40084081b005001a4c8066080154908c0d08018a692000108,
  0x800257020cac8014123cec00060811d11002cb0801c08016af01fd58802a21690c00020a544000b40800821017bb882d005fff8044408008711b7070804001d070000c025698001e0701ac008608001cf08e070800a080103d0122ac801208003df0188e8800808000c79c3d5880340563a0000608000a7cadc34805c14f014006c084f0b70000a480ca0b80b000d4c4995800280800db70032e88020651868003a0af59c00d208021d7000de0807e08021b500cbf480b60800e7d1ca098825213fa6c028605bba800ae82a04c00300800049080012549341d00b08830cc000a08019a3007578806e0801079054334804c07806c0092187540001208f5b4000c02218c003a8dbeb0000e05c90c004c080166900237c8090081bdf100008480800261ec018001b34c004c080028d2f844c803c10b86400140800067080022d1bd49d0034,
  0x800eef02a7b0802ab7734400c608000c501db50801e0804d9b000b7c80e4080223100336c805a04057800483d72c801ce01a76c008a0801433000e8883566b493400763446a000200837a00040080001708000294e2a61016e096cc8700000c80240808f8d006c0c807a0806ca90002388024080021d0a330080060c0c7350000048030053ec400d806487c000c1f7aac001e080017f025030805208001eb0a1e7480660806a6901d2208062023a5c024a088db800b02e7b78001008002f9004b78801e081b5c30000b480800800851001f1c803443ecfc019a1a4730043808000df08000e5140f0100220cd1ac00600b63dc00148ff23c001806e6b4005807f11c008a0800ce50f88e080200fdee0001e08ba3c006a080682d008730807e08006cd4deb0c80c6393f4800ec0465b0007c080020b129b5880fc0800fa1010ec08006c1dc340018,
  0x6990402d408012d10062c48146081b2270004c080060802ff50394f48012080222b022270801e08381a70000a480100804d3301d64c801409541c002e080546b010d1080120b1e34017cca003401740800af344582c800c08069c101900c802808639e90001d4801408006a3143234800a08016eb006918801e08005fb12ef64805a08a66c900001880a2067b54001e4f543800ba080ee73004a4c80441ec75401780800377421bcc8356d4c0800144080017509417882b80800257015118804808003a9006dd8801c245ac0000c08001b1009a38804a307324001e9c8158002205ed7c0006c943680018080205f011838805401b27000300801bd1001950800e084a24000a08043e103f7208036080e2ff00063c801808001e798b1048012040ce0000c08000c10174788008becaa8005a08014a12a790c8016080006108002831061b900081141a8006403c7800066080f1e70018cc8012,
  0x80046903c03c801e0801a5100672080080803071033df080640800fad004bd88038b08f2800dc0805c09000ba0801e0800427004b24803003d0140042080222111da8080240800101323628801206e844001a0800ae703f1a080065d0d4c000a7866c0000e0ca334002a1c309000b408005e70f40d88064080002b370320c53008002ab45cac0834c373d58002a06f12c00247b9864003e1d11300010080d3b1001a7080380800329052d808042d78d54000408003df0800623003edd0036080021d009a68802c080009d151eb0802803f8a0006008001010446a08048071bb000180800047264660807408007cd040498800c06ce20002a0853a970001dc807e1d5150003a0800e2f006714801ed166a0000e08008ef30d84480300e8e7c019008029f300576c80484f39440026080268f03ea5880d208001cd00805c8028244e2400120803bc3045870803e080dcd3006af48270,
  0x8279b5000230800a0800047080017b06d7f500080801a7d003b6c8060080079f01edcc806c402b3c001208000c5080058f027fb1003608000a7879094800608037610102e8801206166c0004a868ac003808009715cda2480520806689000258802c080013db399c08006080048b031aec800408091c100e49c8012081b0dd0007388012088dfad00003c8032670c0000a00639c000143dad88000a1899e4007a3505d001f20800b650058ac802a08caf801f2083a95b00015485d6080bf33001378803a0bbfa400120802669000c308054054618004a08007cf007f04800a0331e0000608010730016d4801e18a9c8000e08001cd08002c501c4ed00340800bcb2a1d7c8012037350001808000c131044080240ac1b8000c08003376d6e60802a0d833c002608044db00064080228089d40032085bde90000e8801008002dd1eb298800c286260003e080224b058e4c801c27f78c002aaeb088007e,
  0x2b6f240046080909d0003c0804a0820fb1000c5c8022087768005c080004f08000a776ae3100b2111f3c001e0800fd300def08056080052f00311c800a0800463006e708072080a97f0002ac8036032e80001207bf8400e05327fc000a08003371926a8818208003ad00634c859a08d530000605d37c000a0803127069ff0800ea757d40012080526d0003d0808876e5a000022000005a9658c80520801a2d025bd880301b5aa800440a0ba4b000010800a3e412c003868837c00a014421c001808628df0000548054a1127c0012272a9000320800e3500364c80f4184b54001a08052bb00037080f008012b5000eb080b2080010d50529c806608026f5000f00805a4fd634006650838000142ecfa8005a0862f990000f4804c01f41c03a201bb2803e4080177b017d0080bc081b2e90000988016111e3400142d32240024084a2f300026c801e,
  0x8003a10054188026080031d08ca1480660823a0002aa622ec000a0802291001a588068081d29700014880820801e0115768c80e00802c6901828c807008281ab0000cc814a08001cf00b1f0809cd9d3e8001409ff10001808003ad1cf5e0805880af3000320800923385c94806440d784009e080012507131881cc6879f0002ccfd7d8005a0c856c003a59091000660800fbb01aa0c8032080109d0010c0802e022c2c006217506000221341b400500900d9f00004c810e0806ee30003a082760813b1f000be482e20a39d000040adf8800740802c59011f8080344755a8000608012c102241c80360800607004320803ccd3ff80002403fac00d6043188001808fb179000018800c08006471dab70804208011470047f480a2080a2bb00ac3880260809199000c94805a080823f0005c8802a0b6e6c00a60800943005aa8802a082cba300030c800c04317c0008,
  0x8033250886a8800c08001152637d0800a086be51000024801e08002bd0172e0802ad8261c003607122001ce1e6fcc0386031c4803c601a03c001e16a27000285f9fa000a406a8f800460800e091456bc805c085786300030480b21e92d000560861967000094802808019ab0683c4803c6eb50c001a02e8b8001e0d5adc00223292080072080010708001df050c7d003e6210e80082059b2c00240801c55001374802ac2b90800020803ee100079c807809314c100001c801c083425f00039c800208000fb0800101022109002e08004d54cf20c813410198c00e833507c010e067728002c4669900096046b6400280800d8701284c801e08017e9001de8804a08020c5004a2c80360800e6b03b9c8802a08013c3170bac803a0fb73000fc02a3a8046a42e82400a6080002b31aad88072081761d00009c8032314d50001256be14000a,
  0x81651f00141c8048100003b080008317cdfd00300800a7b00305480060c6a680042080103d09f72c8018257a6c006c08002e70b44a4800c08016bd031cd4803068ab940024084775f0004d4814a08007cd02fce8801ada49ac000a08003a11665f0801a0c2a4c0028587d0c000e0800d81004ff0806c9b8a38003c2d03e0000a64b8940030320c1c00480802af1004a94804e080002907b0c08054080065b833388809207f6fc0034080dded0009e480f64339e001380800ddb03831080e00800335004f3081f0080027702ed108482044ecc00764a71200014d2cbd8001008082df011ef8806e080490d000404802e023ee000183b9850002408007130092e880260d85d4006608459d30000b08046932ea4004401d44c003a080d44b00043880080dade800780800f6b057f2880040436800014080ae490001a88066082736b000a948012081cfa30005188030,
  0x8008dd1152c0804e08005cf008994800e9999f8001846b1e8002408033eb021fd080100c21f0001e08024df097eb48080080a3490001ac822c08012cd019fd482ea080a309000b1881b6780c7400ae32e3c0000a408204001e7559d00042082255300009c801e01d370002a0802467002bd4800e1411c00010080004308000530389a140a808157c7000e70800208002690c15d481360803923001fe0800c08012530177a88032086821f00002c80340803cf101bccc80081a56dc003c18e6140048671b9c004008000f10224f480540800d8b0a7484802a060ac800bc082aa9d000650800c3aeea800460693cc006e02485000240802a65003458809a08000530980f480080819f390004dc800a080254f0203d080c806ee4002280817e150000d0850408000c10e7998802213da0c001a887810004002bd70004220000077c0974c02a01cea800022e1e840010,
  0x800599017df0804408006cd0e9368802a05a38c005812ac8c0002080008901d90080a008496b100024080500801e4f00266080ba1219b400400800dfd221c7c803e21e57000a858a7e000a80800b8d00703081e004367001540433c8021602aaa4003667143000360ad33f100000c804408027c10083cc80300805aef00649c8034024c840026084998005a0bf4f400be03e9e8046418d130001208001d315688c801c0803feb0035c48074080263b01948c80100811519000654801e0d1970002a08000a708008a501731d00060ec9d000380800fd10026e0804e091aa4f00001c8048d2f7c400780c4e2c5000004809008074a70046fc809c0dc37c003c080074f2fca2c800a1aade0002408000fb516cd8804a4aff5c008806c084001209537000508e61f001d80d7640006e08107b7002954801c03039c002c8e6cf4000a,
  0x28a04003c6e4b1c005006156404c2080009525e398800a08b167700009c8012080bc41000690800c0548b8000c1d25000068741e300004038ef80020080135d10d5e881aa035d2c001608000d30800397017f2900320a993c001c88917c00a25d4278001201b06c000e080a6df004af8803c0319d0005805c2e000661f97f4006224d9d0004608002cf18e1e4803c080008b1a4c54800608012b51aa780802caba6d8010c0801b47003b10820c030088016c08006d9002d608032b6b2d4000a050ef8003207b6ac037ec1bf6801c008000ad8ee7988032080017f01b38c800a08002839afa108086080015101fffc808808008f52337b4806232af10001039f81000122cfb74009608006df025b00808c082888f0000f880a852e658005808003a9421e78805008004cf00771880460800ef9001cbc81c804e234004e,
  0x2134800d2066fcc040e0843649000108803e0322f40006058610001c0800d690011e8802c08000e9021500800c080020b007c28809c08002a51b23308058027300012808071ad005cb083a013b45000c8bca9e0000c01d9d80018331c18002e080222500a14c801e440d00003806e870002808000a308000f1990fc10036060d8c001a04e7a0001c0808a770005e8800c0609f00030a49b50003e08013f902ac4c8058080010109272480e60805beb001e38833603ba7400280820d2b0001a480021d4878000c080155f001b2080100800017948900808a082ef9700078c807a9c2908001c080c2bd0006c0800e06338c00120815d13001180801c062f880048080102b00787880080b25f8009c09ceb0003008df8e300001080161574c4007e031e48001201c68c00380800f470100e4800a080095506eac080060805a7f0066e48018,
  0x4dd0c00140f4b2c0054080173300f5748186080020b02b730802208003a90294cc805008013d90211cc8012297e08003008337e10006e88070bdf1c8000c0ce550000683097c000c08000ad08000b302b5fd00142845c4005801c2fc003c08000bf4614e480149309dc007c1bbf040078399594006008004631483bc8090b84acc003008033fd0026ac802020e0ac014231e288005005166800760f2fc401341316cc00e89c6b4c0114367b0c0296076ed0009a029214006008005b32af774806201f648002208009eb011a3c81ce81f648009c04e2a0002c086bb9f000188804606b31c00140803a1f001354804e08058c7006f58803c135800002808d3bf7000030805611e7ec0054061dfc00240347fc001e01ac18005208009430f1cd4802c080100f002cbc8064080abc5000324801e,
  0x3963c003208009c7243a48801008013d501b6188020080e3d100048880182d0fb8005a089ff0700002c80060800445009e4880520800a750076148026080227506ff68811808000713247688008080150b0554f880de16529c02bc7d067c021269f14001e408003fd08005db00aea9002c07a86001500801021413600802e080039731b0b4805408000d3080017f0f80c5004a087df5300008880060800125017bfc801008009550032dc800e99a9600028080078d0ed81080ae2db9ac00148c0534000a080022314b5488090048438005008001af00897880160833edd00005481a40af67400560ffed8003aa5d68c006e0801d3f0bb078801e3a943c008407b23c0004080092b008d6c800e080654d01f3a08004091fd5b000018800202c2b40024080129721ac64803645e8a0001c086f96100004880240800da3007f208066080016f0a862482a2080019100991083e411f968004608017bf094fd48018,
  0x1c1fb8000c1bfa800002080038b0897a4804815506c001ca506840042080025f00831080b60e176c001208049d3003fa080a6080061109267c809c08000b5080015d0fcbad002608000ef0495b083240322b800c0080012508002ab0b8799022c080260b000ff0801408a80130000c8829e08018c703c30c82420b517800280800b9b00e7788018080ddc500265880140288e0000608012b3020444802208145c7000d50801e08ad4d30000848056811678005208043af0378fc801e08027a70019c880080802aeb089cc8802e0477cc006e08020c501bdc080543880e800dc083f62b000060803608216f7000a5c801e081d8f9000a68803c0b13c0008c0802273033a78807e0710440034b50644006e01ac48006608000ad05432c82a608000710800593025f3101181dc5e000ea09771c0224080a5110030a480e208009ef4a46c0802404f9c8003608002f500663c803c080074f09839480960ffdc80036,
  0x8001eb06caa8800c03ac000090ac8da0015408017c904afb8807208010e70c834c80663221e8006c080008b0221d08032191fb4003c01ff9c004c7d142c02240800a6f001d5c86820800b990a8ff080c06690900044184588004c0800a7b00783080082aa040001e3e2e8c001c0d1b14000c080022d0af434804e0802c0f001f68803202e84c00180615c4003c0801b5500334c8042b47dc8001e0641a40058080d1b100801c801808003770ef73c80021152b800180800971bac4488064a224f0001a06db1c001e0db700007e04892c0216080050b058d388208080152500c13881fa084405100006481ba1d03a0004808008590560d08014083367d000088802e08001070ee76480260800823073900804c0a3068000eba6f74005a0281f800280806ee9000e2880f008049190272588156086f4670000b480080ebe14000a,
  0x800c5f04688480bc62b3fc00d80803001001c3c803c18790401b6080092300cd4081740aa3fb3000008804c0b34c000300883e6d00006080240806ae70018a880060800503003e94800c1cea2c0096030d08004208004c7072e04804205e4400044a0a7680028080156b128b6881dc19e670005208084f1000ce4802c080b2630097c480400800f5301adb4800608dc17d000018807809bbbed0000188006081ad1900030c802c0800a670017148012ccb6300178081d1bb0006c081d0080564d0016a0809408010f31778e8800844dde800b40811da7000980804808000d30324b080825527740438080051538ebcc8036cfbaf0001402b1c80018080035b0a27e88010084b0d10001f8803601c89c002c08fdcf700001c8006080988100d738800a93269400543842ac001208020e300d45880da01d3cc007e080293f01c738802e040524005008001390ca3dc800a65a4c80008,
  0x7c22840036080036d0800397010e41004c364728006c08000b3080021d08709100ea019eb401ac16bbec042ccede2c000a6840780006085bcab00006c8024462c24000233d4e0001e73721c001c080028d10d93480680c0c2c004208001cd134408808208011a50527c482420a8ef000ae0d91ec00fa080477d000540803808010bb065870800c26e378009a0823ac500006c801213ba20003c08034e10039d8803008005513787c8824c11079004200802f0b0734d0801478bb78001208004a953c18c80342e06740012080009508002230d07b9003e08060bf000dc4805e080961f000ea0800c0800cb505101880721086fc000e029738000c0e9ed000341a27e80032085ff3500004c806c08035a1020fbc80300800a3909b9548372080d7b3002918807c3dd4f000b0080009d0237d080b80dadc00030845d60002618c3740036d12268002e,
  0x80c8e70033f08042080091d00c14480bc04c42c00300800049080007f099fd5005a080002b080009518128100281194f00032080375d02de9c80663c670000120800a8b003f3480483fcacc00880800aab00b88c807e052140004408004e147e418802e0874bff00018c80484e32ac00140f3ebc003c0800dff2335848028080002f0714e4806e79a90000f002fda005c2089d01b0000248032080285d0010e8801008052eb024b58800221edc4004609cdf8007e0803209012b04800c080011b080036d04016500547deb54000608361070003c08044279658002812c5e8000c0800d3d0089d0800c0800c2f2a5268809c022c80002c0abaa800240880b1300016080340c82f800660af58400ce1792f001e40801de111b0c880147b82600078080184d02a770800a0949e5100002480140c044c001c024fcc000e9a8560006a080041b8b07f4803e08104e70025108012,
  0x93dd6700001480400b3f64006819e3640070c582e400020403e8004214a8bc002a08019ed00677080820802665001f2c802608003fb02a02080ba0805d3d001e4c8030080316d008b1c8138080033d080069d0092b5004c080008901e654815e141ba805040bcb00015008043b5000aa080220817b850018b4800e0805e4900920080162095a4001e081c919000348806c08007b5002dc080c808016d9021010800417a8e8002a03e25c0018080073700878480503a1fbc00a0082b0ff00009c802a022fb00096080e525000294800808001e7069c4c8024087e037000134804605c5e0001a03221c000c129cac0016080079f0099d88036087a3e9000024800c080107315a7ac80362374f8002c0800c5b03632080dc0c3dc80638080db250002a880300802cb3004dc88006080455304a11c801c685cbc006c08155150001a48050080199701d45c80340810631002d0c80f2027cb00040,
  0x401524001608001c1166cc8802008067cd00038883a80809cd700c6688084080038f06ec30802208144670014c4804e14ac900066080074f23fdb480ea080045d11ae108020457c700228d973000016080015103a4ac805a082be25000060800833eed000104005f00006020b8c0072023d0000b6080006108ef6c80120cbfb00004d941d80056b3e774000408002a10056dc800c1816bc0024080976f0006cc8012107d30000e0801d3500b4448034080358d042aec808a080463901435880a80800407007d2880a80802afb003708816408006fb0087d080184e2900005208092f3002544820a0800371216e2883980281d8001018034801aa8ac15c0026a30b080010080bc6f0002b8800c08016d30a19a080620811cff0018d4805a08023a7001808802212cd14001a099e31f000010801628d4e40032080135d000e608064a8cac8002c039b800042,
  0x80017b0dd43c805a080058f01d5b0803e080065502488c80c002f43401f20805b1902bdb082460e66b4003a08009350b82308050080109d002150802e0811f390014c480180550a4000239bba0001c933e58007e0800355007a6480420546d80018054e88000608006df0303b4809c28305c0054080684b003e04804212c8e80008117bf801681ac0d802220801a6b02fb5480120800b931b178080162cdb7c003c0802b4f06402c804e0800400008059ab0003a250d4c0078080be5b00318c801e08001d306183080f203bf74001c4892dc00420c3930003c0445680042081ebc900021c809608011f547ac4880480805c890004988026080022308005b30136dd019203323800fc0802ce1004e10801c080004f080041b04606901320d437c009608000b5046ea88096217164004a08000c108000c7a01fc9000615b9fc00880802bf9000774800805b3ac0024,
  0x2c79b8000c0cc10006909e782001cc03220800120801e170d8c9c8060080854b00087c800e08062410061488016348f3c006608089950003308032080300d01d044801c08022a30c5d3c800c0dc2b4000c080006503db54802619563800460801c09001b2480320306580046059784001e0ac380001a080010f01975c800a08921af0000a880ec05b760001e08003970d714480720800b5d0082c0800c0887f83000118801c0800407623a3080660417e40048081392d0002dc810a080753d000e80805e1025c400660865629000048806215f8bc00f608008f5008848802808053810258d880f00800649010b18803e6c657402b20c7c18005e0c2e8c007808008e14de9bc803c0b1144006e0802f570006f8800a0b49840060080469d008304809e0806727013828825e0833d40042080002512cfc8800a230eec001e0808d0d002e68801208004251034dc8048,
  0x25f1c4001a080247900096882260826167000c9c803608001b108001eb013531002c07392800340800acf00309080620800e6b0aa69c802e080038b105c9080180bc8200002080305500146c80360813f07000310800c0f2468001e080075517d004802a268508007e08097d90104a4804c68373c011608001cf080026500ef99007e66449c0052a9e8b800a409a565500002080ae0a6dd400280f6f6c02161a1318040808026f5006858802c080357b00e4a081240810f570010688030328cf8000c08001a50772e0800801e9500052080057700a53c80680815343000124802e080003508000c7cc3301005c492ae800062e11c400901d320c000624bc5000180802e9d004ea080c608000efc84614800c081f979000f1c807008030d701b00c80061b9810001408449c9000208802a08001e7022da480dc07fa340042640a58001a40fe040046080118306e35880d80800a3900f2588008,
  0x71ed8001c0289b0001805946000d2aaeddc000608d63003e6d00484000c2a10fc00340854bdb00005480120801d75005280801e08000e3ce69f480080802e9700d21c805e0800c7300f88880087d64c80018671788004605b86c000e924290001008000712cee90805608008f500a12c803603951801a80800a81002a188020cace980004023c40004a08002e30051948016080026b1d79008054084b143000138806808007bb1f2988805403f56001065ce0ec0060080011903a14c802c086324003a532f9800560c1d71300000480242734dc00d008015432777dc807a9a66c0004e080096b0098cc80c405352c002a934f68004a81af540436088e6fd00004881d40801f67020b2080085831f000220804e37012bdc80080800185020a1c803a08003f584eef8804a083556f00031c80060810747000478802e0c672c0018,
  0x8278cf000060802a0806e89002cdc80242991cc006803effc0172080690b00939080720adcac001e09435001260a3883700000c803c059184001e08024a10010b08200685a900100080011908003cb00eb51005c0818f6b000a58804c2c7960005010000c5294e00800c0fb978008408129c7000520808408005cb0de0888004ce0cd0005008003fd05545080c4080723b012dc8829478dc80003208043bd01cc7c80940804ffd0003548008499ef4003401d5d4003208074b1000ad8804c08000df018780820c08044f90176f880a60393cc00ae080007f0800107054cc1011621a3cc0070080326f018474806063303c002a039c60000e0801a170101a4803a0802fed0084f080aa044d44003c1c3684007e0351e80024786b0000100805ddd0005a08044023cc801140800e1d0090d080a6087ee0300012c80e4080e83d0004148182080159b006d7881300563e80158,
  0x800c61026f7080020803095017e348064080a7590003cc8006080b22d0074888002080015d00adfc80541116d4001e18ff50003c083c3b5000058807207d194000a080aa6b0034e0838a241e9c00e408002f5075f9c8032080591b01e2e0802a08012d101577c801e5e373000100807bc70006908026081520b000dcc809c08002d710dcbc803a080617900a8a88014080368b008a50813c0ab13802fabb83fc00e0142414006003d414003608006f1238ce88042071ffc00041539240042080006503af98800220a49400486066c402ac080366d00262c81866f76f00022080041b030834803208038330175a8801e3d00e400100807af500e9dc80180800b9309bb8c803c206bbc00783dc4f40050db119c002a080405d028520811e080013d04f68c808005ca5c014408002331cb2848046463b30001e0d6a94001a0b37a00028080235902a6908018,
  0x80702700a5dc802803816c00200802b69002f2c80420840e3500003880c00800c2500c5a8808e08013d5002d0c83e4a16e5c01768112b800240e7fb00010062eb0000e7c1b640006080069d058058802e080001f080015b1a7535004e1a2cb0036008011c5000d50804e0800e5d02a8dc800e03b0c80006086e473000104800a08006414025b880080808c170019a8803c080b6e10005b08006124d74005e0805d13014c8880a208024fb00099c817a080004f26d33084380803df30175e080480828aa1000690800208014e7014ef4802a33d5f800580269e800200b0508f000008805408007c943f6a080183b2c30003c833db801ae080413b00abb48246086832f0001508060100004713a010c02c46e7a8000605797c00122c8c780042c9cd4c00300846bc009c0ef20c002209d6bcd000018840403ce60002208012412e90bc81b220eac8001602d834001e,
  0x85f1b90000e0812c37ab280016080204700bdfc801ed823a0001e79a63400620d26a00094080085d8396b8802a03e154004e081ec43000078805408000c5015120c08a080e7c50001d480263fd90000340807967000288801208000a708001cf023605000e958c1800dc124020005428504801e208009ad098cec80d08476bc018808001c10c5bac80181ef254006a4369800044a021a8003c033e8000667f2e0c00641c7f64003c080ea4300030c800c625fec007a07fda801c0080012503bb68822414f5a0008e08429130000548110d02554001804052c002ec62538003c0b3b2000a85687d00008080003d04150080cc0549380348080bf89000d288004289410002c2c5c280016080448f002c7c8038080227f040f248004080a10b00054c80380800eed0423c480645a5dfc012c082b61b0003848014,
  0x800c070ca13480141bbee40004080179f03855c8006053d90012c0280c8002a08005992c0db4801a08043ed01ed308070b19450002c080011bc86a88800608050c901156c80780808eff00fd0c80640a6374006e080775d000de8800c1b4c00006608f7ac0012080006d028450800c0804f6d01c2b8802e08ac3c0014038cfc000427b3dc0096080002f10efc080740ce5b800f0080089b088e28809408251db0001b0812603d53c034a0800049080006b35be110358853a40002008000ad9bc980801c080015d080020900b569001802fe3800321555e4004603b77800420809851007a94803c33e2bc003c049b9c0018080010f080031302073d004a0816bcb000cb08018080efdb000bc0800a0809ef900363c80080413fc000a2feba80002080a2890001b4807608013af00d27881020800da30107c4803e0806073008e5880cc08006a3009f80812608017c9019f5482a0080aa4d007274820a,
  0x454ec00740801763000e5c80d80985c5700001480b40800d8d08005c800a0800fa70012c0860e14d5fc0052080004f08002390ad401001a01cb5c002808052150006b480680801ce1002254801ccb1e34007808002951d06dc802a080015b08005ab0134d100020803401044554807608010870042c0806201f0f4002802ce5c004808005a700ed0c8006080204d0a26f08020043f300064081604b0017e8800e04b5ec001e0800469007910801c08003c7008988814a0823837000114804e0802e9d010e78803203fd04001c0801fb506b9ac802a0800043078ca8c0122fb974001e130938000605d564007808017d5010e6c800e08b83510000208052080017f1d82248030080015d010e2480200803f0b01d7f480ee0800c739d8fc080060233f4000608001df07483880488d622801c4081196b002470855008894a10000308054080017f05b87880320873c400343672fc000e66c860000a080c71b0043a48060,
  0x5fae4400640267e400681b233c00223974a0000c6eba5800ae080076d00597c801a08000830542d8803c08004ff029140801008052ff00ee208110080067f00260081d2642d74001808002f9056b14801411372c00280804a8701353c807a17edc00010080179b05cb208026080392f02a124802a58000028f1902c05405a098002e08d9b4022e08274f90000608126080130d004f5c834e23b54800ae20c8d40002352b8800243e46d0000a2c49e4002091ec140006084b90000c080048bd03978801227a06c000cbe0c94007008096a900c45c801208225910000788008080121f00450880a219d0d400ca166dd000200801a0301a710801240ffcc00a203d178004c080027700b8b080320f213400120803871000538802ab3c20c003612a2b800ee735f84006c71df54002a02f9a00006,
  0x38cf4000069928ec001e4e7908001429e5b0001008001af1a53b08018080005302b08080500803079002560810253b26400a00807655008ff48024d3acc4000c04734c00020d0bc800060801fe7000a7c801601ef0000080800d8516f450804008007792f7b1080a8643b6000680800de51b72708028027c0000321140ec00a608245c50000f0803c08005b32e62d884380801bf717af488072080028301b9b481aa0800a63123db081620825efb000f6c802c1047ac001093173400602d0ec40018080338300912c801e08009f50083e88092074dec003601c718000608bdf5f000014805a08000a308002830bcea9000a04860c00121a3340003231bf94001808012790037c480241c5f440036080024b09ef78802ad7ac74007822e8bc00c40c518400500800737142d8c8258080aec500215c806414328c03c808003b961fc048024,
  0x8016551971b8808a082beeb0000648028036aec00020800c25017b00808e2f478c004a080029308006fb008fb1007c08001335e8d0880480953fa900001884c408097d3008e408154080011b02aca880a8225e88001208000ef05391c801808019b5002b2c806c0803ff100084c80921283c8004823c828001c080e0d700093080480800053030a20802c08046b1002c788018033728005e080151f0b25e4803802110400240800d130a799c803a8f5350002002dcb0003c0810429003ad880c4043ad0002a07ffd4003c21918c00327589c000100800e3b0a6320804a4ab66c0006092c00006647c44400460806377000348808c08011691b445082a6080e0b700020c83c008b6f1b00001c8216080280d0007d88010080563300274880480800abd00f7f8800cafaa90002409633690000188054360a20001a0828c3d000c4c800a08005cb404b9880540515d000260817879001a5480b2,
  0x8c141100003c801e080000d08002a56a0ba900621b0f8c00a206cac0000a080021d6b178c80f2a2ff88007608505790000b48032080098900c698809a22e8c40006080016108002bd01d6290032080118103afac801608adab90000a88114080235102520082f038536001b007b640001c080044347830880c225d614000a02f730003c081e9770008b88056493b44002819c13400cc0848eb70000e4813a0812785000a30800c08031d5001fb8800a0871c590000b4803e081e1210005688042080433900037480103691440030081552900023480740c39a400180ffe14001c01a69400b4080068398637c804e08b889500003082b408006b9686f788034075f6003fe5e6534006408000ad01527c802608005030072d0801004527000900285300038093348f00002080160804c01002e2c805a028500000205b5740006080010f080019103de71001e08ea9dd00001c81180578c4000e,
  0x801ec5001a54807230da98000a0800355015924801408786af0000ec80540805c05000e84804608000c502a22880420809a8b0036e480085ae83c006a0800cb30056a08020080360500802081980801df9022130827604bebc03ee08009c7656538805002cf78005e5b968c00f2806678003c301c900052080b6d7006fb4804e0800cf7784bf080180808233000d8080140816f9f00227880220800b6f00a19480540a2443700000c804e08008c3279570800c01fb78005008009f5001ad8806002568800a00d24f8009605bfbc0050aed9240028093ad4005a0270480038081381d000f08802e0800bc3001734806c0800d8d014c04823a0803367020eb083562631ec01c808044bf00287c8016080038f05ee48800e99a8dc009614bd80022e08020e701b7e4801008000590319bc801808001bb0cf92480300b9604000c08007f700545480380801069278434800c080028108005b30122b50028,
  0x80010d7f88008034082643d000078800e044d34001e318d40001e91deb40004080160f000da4800219e8a80018a03f18006c5efc30002868f16000420800cf10d253481807c184402047e9d4400d4083e31b00026c803a08007bbc4cba88060080061f0197e8800e082d3490001e48072080007f07be18802e080721900b99480ce08001af0277c080580f4d700002044fa4004008050d50164ac80689e231c000a08020fb009fa8802036474800240843993000460805a0800a630642bc807c0800b8d02b314800e0830e95000908802abcb0240064679ecc005c50bf1c063408006a30097a4823c0803bc30003c4800608011a511c5e880400b9388007e080008b047a3c80cc0425c400080808687000eec80286051e40008080024b1a5d3c800608001a501757880240800b030049c08078080012508003590288710004ae8a48000601b4a40036080002b0800049095df1001a,
  0x800935002758800608008ad6b6d0480163481b0002a081e8d500087c808a06ab48016405ae20002409aef8001e080808f0017cc80220d4478000e0801f4b00e8b48024080076d00c8848006186328004008004b114fb3880960645e4006008001f308002590102e5001e0806629001140805002ed2002d008005c917ef00807660c5940024080aef5007b3c806e08029d50ce35080c401c0f800b4174c0001506affe000120800c41175e848056297e5001480800059080033505ee0100e4080062f1770788008080f67f0000e8803c021ef0000630635c0024082f6470003d4805a2d0e3800400826c1d0000a8809001e94800c0080006d651dc8805008000830dbf88801613bbac0014083145100007c802408066cd012f94800a0805d470220088014080cd8100161080d20804bad000ac480880806db70009fc83c661887000900a1910000e0800ceb053e84809646b3c800b4,
  0x8071ad00269c802e0977d0001a023104000c080549d006c64801e80a238001e29f61400060809bbd0072e080100805afd001380802c080024b011218802814ac78002c0802cad006c80804602d2dc000c08026b3015ef48006080321506b850800c072708009c080a9fd000d80810a0b317c004e08289af000dd0801c0808db500e44880e0083de801720800cc705c5a482fc7d211402dc7dbc0c001e1000101012a48805a05ea74000a063240001802ac300008094000003c080107b00360880640213c0004e08000a7030a5c801e056748002033b278004e0832b9300058c800a029478000c149b20001a080458f001574805410b5d40016080296f016db88078080065b0102788030180918001208008a505463c81e204aaa0034604fefc004e081e4130010f8805634840c0012080009702a2188370080028300b0588020,
  0x22b5b400a20e6ae0026a0800a7b18a2048004080263b03ea9c875e08804b5000118800a1a8a4c0018044d24001808552f70000e4800c08000c5080022d019f15018608127b70002d0800e0801bbf019f24801204d4500028080002f080007fa00da1001a057adc000c08006d901f93c8040331cd4004208015b51a955080200800d21030130801c079f680036080ea71001ca4800823e6fc00e2080087102a948801e0dbe7c001853784c00120802ce900dbd8801e080038f00c51c80320459e80034080006508000c51c0081002008000d3026ec080221185fc001843ccec001a08002a100cbd8801608000530d5804801e5c0a3000c80281e00004080315d00049880120802acd00132c8006080229100a8788056080813b0009ac8012080aa59000bf880520b7ef40030080096b08e71c80b078b6b400521b5fd003e608115f9000224837622f4880060080f6dd0029b8800cb12700001a,
  0x821979000ca0804634db14005001dddc002808024b5086cac801208015cd039300801208166a300048c8006080068518d29080c808dfdc500004080180800ae5791890801001fe9000140802353000c9880048b404000480804b850004b08054841a2800bc02a59001ec080006d023158804202f1ac04ce08116b900011880120801da5116e4c807c01fa1c004e08000710aabe0805a08000df0f3cb4805421d10400422d348000d408000e908005cf014159003408000c508001f312a231000608004cd1b86f480a205fe20004208049e7000e04808c08023590795ec800a0820c1b000f90801e0242dc0050080052f00bd1c8018129df4002e7720980056d05314000a4600f8001a088aaab0000dc801c01a4e4005c,
]

theorem S0 : RSFrame.seg 52999636000000 52999636997972 0x410400000110500115041114100441414450014450504105455045551445555454555550555515455555551051455455551511554511455551550551554555551555551555515555555555555555555555551555555455555515555455555555555555555455555555555551555551555555555555555551555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555455455555551555555555555555555555555555555555555555551555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999635991808 0x0 D0 7684 = true := by decide +kernel

theorem F : RSFrame.finOK 52999636000000 52999637000000 52999636997972 0x410400000110500115041114100441414450014450504105455045551445555454555550555515455555551051455455551511554511455551550551554555551555551555515555555555555555555555551555555455555515555455555555555555555455555555555551555551555555555555555551555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555455455555551555555555555555555555555555555555555555551555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999636 * 1000000 ≤ n → n < 52999637 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999636000000 52999635991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999636 <= b) (hhi : b < 52999637) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999636 52999637 RSData.cov b hb hlo hhi
