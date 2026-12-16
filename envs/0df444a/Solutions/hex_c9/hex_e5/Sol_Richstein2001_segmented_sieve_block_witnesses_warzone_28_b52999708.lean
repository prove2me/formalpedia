-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999708
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:40:10.406521+00:00
-- url     : https://prove2.me/submissions/fe95b676-0875-4447-bc70-4af4ea61f387

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999708. Every even n in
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
  0x805281001fbc80060280f8005a032f34002a0366f0003028fb300090259350008408016eb01f7888036589bb400140814a2900091c8040080017f13539c807803b07c01aa0bb5f00042080001fcac314864a08004a300e9d8802805b4e8004404e46000240512d80060acef9800280800bfb00fdf8804aa9ae24005201ee10004a3c02d4006a08001cf0486488044080004f09d2e08006a44fa4003a05be60001a0816d7500022c80160800151064c80801408016e1001658806c0808e7500038080344a66b80018049998003c5288d000240807a59008ef8805008008db003368800a0803c11017fac8030058d94001e08a569b0000188096b5e7d4002a080e42b0037c8800204747c000a01d1c0001e0800e9b184af480022a4c00001e55a14c002408033c1057044803a52ebb800500202581638,
  0x1a0cc003408035bd000534807e08235b1000288800691e8dc000671e9e00062031cdc004608ab4bb000090808c080025101455881ba08000e9080026906bdb501c40886c9b0000a481de08002a500f78080860801de1000bfc802e080002596d098800c080038b005400804401d3a8003a63ab540020080035900f064801cdd0bec0042ae99d800262d7834001008038330232748054ce844c001a159d4000780819bbf0002f080407ef6f000083b6b400270080028d0198a084b00854c9700010080ae0801349003de4802a08007e10a69f0802806270000360800c6100d4c480c217e8b0009a0a6a18500000c8006087b70000e7b561400820803199006d50802608023a708b4fc80340809dc300597c800c6a9fec007801c65c004e080017b08001e70b65390012080031300d32c802c02c404004e6502400028088cad3000030802a07068c00380810b950008848034,
  0x523494001e16b360006e9fd4b4000a0a5570001808242e90000c0800c08003cb4ea6688042d30a7c003e2080e8002808100ab0007388014153af000460800be1117a5c803c08013810342fc80243f410400246e38ec00fe0800d690785e0800a080041988ebdc86b4105eac004e08007eb1109e880063f00e4001a08003f501cbb8802808253d30001f8803611601c003803f0ec0004093020b00000c802a080091d0acbc0803c0801ce1012e5880148dd060000c0bdb68005a080858700046480940800ae59386f480c0196404000605d96000540386e800800caf58001201f364000c081361300097480120808cc500036880060803ffd0008ec845408008590e7984808a04cd1000c8086cef5000140801e27982c000a08000d30190508048080007f080037302df61001208003970203dc805c091a97f00001c80461e74e800020806e29002e9c836c,
  0x6835200078080003d3d05f0803c08001915bb048802a234894003e1a2bb80082080025100849c862408008290dcbb480cc04269c002c0cf824000a08003770082088138af951800140800e71463c40802804acd00032080bd6b001afc80280800d8b00117c80380826fb9000064801ea51c700034bf09b8001a270a1c000c3252940004068724002c08013bb0e899c80c0079acc00461a8a1000781e5280004a0e96bc003c083a68b0000c4805408000f1080079d00edad0004a72554000c0800eef0b7fb4806e08000430800199042791002e080169701a34c8494080cc9b00040c8378080006d2b4d8c80400a5a4400440800fa30102ec804e0803215000758813e2e37e4002e080006b080015102a6610006080003d08003c70833c5001404b76c001684b580008406c168003632b7c4001e0800c25153c30800c080035900ecb8800808003a900cab880240804d95003ee08022,
  0x10ec3c003c18ecac000208012b5000cd0801c01cfc800848cc0d00030080722f0030f0808c0afa68000c082b64b000320800c14e20800a0aeeaa803cc080047f0077d083663dbad402220800d3d04902080200800c0b005720804c08fb57b000018804a3002cc000a1a7d2000300800049080036d06cfc10086081066d003914803c03b8540012080051bb89eb8803001fc480022083352100042c80260a835800100803d430028088014081e0790001a080225a897c0044080017b08002330a41dd0004080136d1791e4804422a584018c080b821000304820a080143b18e81882340829ce1000890809a08002ef072324801e0803367009a8080ec7b44c8007256413c01b00517ac003cbeb6440046312ae000aa56dfec00be0b2a70003c080048b01d538801459be10004691c04400082ea14c004602da680092d7eebc0022,
  0x805453003e048006033690000c0ac5a800500802e3300359880b808434c90002b88012080080501e5ac80660804c210010f88006080c365000ce4802a0c9378003c080033b142c2080600800409005ee080720b14d400260800a21824dd08072080013714af4480f6080035908006410046a10070083d2370000c0801238d90c005cc10054001c082c2df0000b48086080080fad91e08010080014b01c9808030080065b0039608032080010d00f9ac800a048498000c039d50002a0802239004f14802a039ca8001e3e1f9c001e080028d3be6508224186ff80384080010d081fa0813e2d49fc000a0801d630eec508026080296f0317b480d21d2ca000a674d5dc005a080540d00e0a080da080340f0222bc800a0801ab1004c088008411518000a19620c003c08032b700120c801408393bf000154800408010e700e9dc80060852000012376d94002a080002f09d2d8800802cf080046,
  0x183dc00100080004908000df0a9a41001a07e5540078272fcc00302014cc006608627590000508040081447f0007b0803808001f7254e0080a222069c006a0800f4f0044888054080062b002ac0801207e414006e0802a970008c080a001ef000012083074f0003cc8018162774003e12ff10000608089f500044c80b208001cfae0cc081eca3e288033818000800ee0804bbf00135c804408002810800293006c350016080214f0504a8800c0804b25000cf08036a9b0540078080493d0193a4801e0416e801d64a379400b40801b31071f748006d213b8012a08009f7006fe4801e45c828000c0800f5b482c1080123627e4000608099cd0018c0801406cbf8002a09fa240040822dbc008c08276bf000cdc8012074b78006408025010009c0800806e4100016082f0e7000144823c8fb85c03fc080a1e30011d4801205da1000063154040004,
  0x417d0002208007cd07a55c802409a1dc005a080283f02c1f0805408016e100487880e00800e1d050b5885fe089d4a10000548014caca540016080015b177d38804267418400300bf10c0074851f84004c0800c9d0ead44804408004b100f284820e08011050017d080140246680082080019100b42480440ef6cc004e2a0800004e08005fb2de60c802e0808ab50053888014023ce00012049f1c001008008bd002fac801e0adb20003809570a9000010800a0801ee30224f4803608004fd01857080920c5b42f00000480103638dc000cdc1934002a080233500b9408030021ae00066dc8f6c013408001f30791248060bf545c02d608081530005c080c408004a900331882a8080062300f4d880760c86dc000608033a1002010801e13ca340026080006d0331788028080080f83b36880060804ad500abe4801e100015b041fd080360802beb000774801a08067ab0002f08078,
  0x5a4cbc00420801bd9000a088066344694066207d4980004080122300f03080062ab5ec009e0808e69002a9880060800185010fdc8028080055d01b8ac801408012790fa93c800c0809d0100ea4c80180801fd314cffc8046043590003c08000f1080017f01d0e9000e08030a3007a8c802420ede4009408011450269c480660383400068080259f000610800c10907800120201dc001e0800d4f0093b88028080762d014718800c0802327122730804ec3cf9c003214a4f000960819c370004b4837c0800f67092cac805c080eb0700011c804608041b7002388805008000f1080021d0afce9005203624c004a0ccc1001140661b8031c0823f930000f080180cccc00030080028d00bca080020485840012089b18004c01a2e001a00835e6f0002e0801c081a94500013880603d6f98001441b0c0002e080544900039c800e179d98003608001bb17a9dc801e080024100d82080a8,
  0x80075700230880040a8810003c081482b002fe8800623b9bc013208016d901b648802a080033b1f178480024b69b0002e08016ed0497dc800e0804fcf001358801e080010d08003ad022695001c0ea3fc00240813ecb00249c808608006fd092cf080060801e0103838480060525c8009a084ae9f0000e48362087fc45000160800608ef58b000014801816d59c002208003df111ba0806008b620001a028d84000408007d3b725ec808a08123370023d08012080b4f700030c803c0807b0100021c85722d8830000a080024108006170090b5002c19e76c00ba081c40f0004f080044936c8005cd0db30003008001a30af810804c091496d00004880240591f0004a0800655004ea480040800295010b84802c4142e4001c08ce01500003c805c58100c0028080ba0d00048c803808112550002a4800c3e400400640b6f1c026c51ad74007c08006830130d4800e04ef800010080022d036ea0808a,
  0x801945004ff0810202388401120805d55003f188014080038b01c58080069cf70c00ac0810c3d00054c800c080364d0011c4802408001fd007224804e0cdfe0001808026530085508074080addb006508805a0808639000fec800c085faf10000dc800a1fdf8800540802be70a4e80806c0802f5101ab9880786abb2801e60275dc00740801cf90020d480ee2edfb804560a03a400ce7994e000a208007b5039bd4804008305270002dc800608163150000f0806208410ed00004c801e0839ab10000b080186305e0001008000b30a14c0806008013c32a5a0080441900d8003a08000674d9b4480020802c6900fd00803008008dd1f6760800408007eb0242288062ae89fc00120509b00072084ca6900025c8022c502080024108840004208034bb0021848032080b1dd00395880d202e87403e802789401520800aa902554083483e6ab0006a080f107000e34801ed1aea00014,
  0x8005b30333e0801808038e30278b08024c67e28001e0805a7f000b3c803c0e6284005e15e4780012080063d4010648012080e791002b50803e990674002206bd90001e080048b00bc048044044bdc0024080dd9b0001ac809608009d9014648828c0801f490d25a081ac080189b0169a880ea078d6c00ca08339a90000608050080283103f7c0810ec3392c00f60800aed0fd22880700806157004248801e02399400260803bcb01cf70808e081694900078c8042080091d0027f080381b49c00090100de0007c080035f0b6298801e08007c96b9e5c80060800a97bb33e080200231e0001c0e6ef800060800727639f6c804e01ecc0002a07ee94004e121350004e08000974048a4804830236400141a772400b208008cb115d28806c08012b50018c0805408009a302602880b40800083d66110805a40eb9401fa37646801b008097870003988192bf194c005a,
  0x8005030579048076034920003cbc5c38001a0cfdac002808019450131c4800e0a184e50000088066080049d07ea54801608088850107d0801a080078d4140d4804c4e954c0018080011b04b1ec81fa0800427011f60800a0c7674064401bfdc0022022800002a8fe3740092080038b04a85880340800053080033d11322100500e4580002a080028308003b300f92d004208000e9020b4880a21ac4ac003a3c98d0001202e44c0084080980b00146480140800a67008e6c8030080281b001454804208147650008a88022dc452c0048a814ac00f00340bc00020802681001a0080ca0804f7b0028a4801808008a50029dc800608030fb000b708008a7bea0002e081314d0023f4806608006a3005f2880b6080463d010c4c815a0800c6d01801880d2086f113000174825e08041f90021788072080307d0006b48480080116f4d8dac8032080044301dab080047dac18001408003c7044600806c0add4890000088024,
  0x80b07b0003488012054fcc004208018eb04ba20803008001af09f0c0802a08284d70006248030081563d000f5480308acb7c001821948c001a08617450000288136420dec000e080040f0e054080d01d59e0003c7174080032080f971000a4c80161466e8000e0800dc7002aac80720854c4900008882640afc7001c80801d7500334081380803b7b002c3080d814d5e0004608000a7080045504ca65007ec1e2b8004e0800115044ae480300803fcd00297c808a180e28008c0800ad900985080b40806f9d000218803681871c0052080b3e10023b8804e080011b30ebbc805a47329800787d0cb8000c431fa0000650b2840032080035b0f0f5080520801ab90028bc82f608300830000a0800a08004631fc7dc806e080df01002b7081ea08000e5080015b019a6500aa080477d0012988226054d4400bc15e3cc000a080072703e5b0806804cfa00016106494001a082b7cf000280805a,
  0x8ca76000d0080048b977ac080201caf00000c0816a1b000458804c084469f0000f0805c08086e9002f38813c0800bc3022b6080982ef8100084081453900159880429d3b5c007c02f96400421419a8001408008291876c0800a6a51d40018081f04b0000e4808a24f9780030080e1f700040880386dfdd8003a044754016a6ffcb0013012c570020c065858010c1809c000d20a4b8c00260800b11002650800c0e9728009a08035dd0723fc80e40ec7e400560804e19011dd0800c4a9ae8004603e2ec005c08112a900335c81ce08012c110c148807c03a9e00020349ea0000c9c8578004c206670000208001cf080022d04009d00160800e17002a0080380840f9900007080040800bb93d1d18804408000c5068b0081da083dbe300032c807292d84802d6080011b34b934809c03a64c01200811c3f0001e4813c21156c0042,
  0x8446870003c080660804fcf002514807e0809b27000498801a081cf9f00072480760802ae30051a88038080d65d000148803608005fb178dfc802807e78c003046f4c4006802a7b400641bbcf4006c4bdf74000608005e70060308024798a68001e02ed7c00603edc6c008007195c02a41f7274040208000b3189840803c0801105005028803c79ca70000e0800af3043cac806c08024790178dc80342b13ac00ae0bd9a8011a0800829001be4801e0819cff000708800c0810691003db0800272728c002432dbec00700802bf3003f248020080055700365c8096080006b1370388072081bd51000c2c8016080118d38eed880080800c410225b8805404e730001e080792500022c801e08059e3000448801e120a9c004601d0d0003c03bf58002601cdcc0030b94674005408006ad006bb4804e0803307059c68821024a44803f41743000110,
  0xcf9dc40004080144d0016ec809607f2a8008a0808c530001d4805a022590001e08197cf0003b480060800647017c888020080014b080016f00b6a9006617860c043e180001f1038a080160800d6925883480121abd10002408020e7000e588072080686300081c809010ebdc000604fea800f20425cc00ca080006b20820080f208027530005ec80420819961000de8804608008ef866d84806608000437e024080260800287080062f00bf55007272b65000e20bc64c000808676870000a4806a085334b000378801801fb48000208221c002a080be8d002a20801c3f63a8003232ea740058080205f001fd4807280469000c6177bf400080b062400a20800ed100f5508070080a8e50071d0808a080028115228c80e602f350042c08077b90055888072d006fc000a0800cf7024fc080302af1200068067f3000cc080169701eb38814401ea9000523665340006,
  0x8bac770000308290858ef0003a08000e908001e7013d65002a318468002008004c1022c28806608000830a1f6c804c08027af0b6db48066163d28002a734724004a080250100c9b0800a1234a4000eabd0a0001c08000c104c3388002080038f005f9c808a080025f00979080040801d870baa98807408525bb0000a0801865def000a808002e7dd62a0803403c22801685fab88004a0800e572030d480824101300138081e9250001e08044080e2d90067588106080446f039b3483420c2478006e029b9c002208013d5005b08800e080036d0142ac80300a10a4002a03cbc8010e09f914011e0801c55010740801e080010f05237480020801bf700b680806c0338f8002213b234012e1fcc1800c4415c8000e629a4dc007087e5d4006c0801f7501edd480120800e2f00dd8880aa08136210009d481260804b65000998820a0823fd1000ae4804e09dca8004e,
  0x262ac4008c60e4a400600806e030004f480f02fb4d400d80800ddb01e67c828c0286ec01dc47f05c006a080614b00bd00803808001330b98708034081de190016c88006092978100000c801e0800de5037c208060080032b1e5b20803c029f8800060800a97045eac800c08006532d4e24806c04a6dc01e8019ed401f85a64340016080025f26e8c0803c0800df3001788804e9de45c0030611b74008609dfc0003c0800ad90ed2a8809a080006d0e9eec807402ad84006c01abfc003a080136d0b90a0801e087959b0000b48096080371b002418800e08006ad08007570039a50010080035f02c40c802a0800dd5006768800208038710028048010575cc4000e0821f710000b8809a080016f08651480b008003ad004654803a3bade000120ca134001802418c000e01a4d00064082ad9f0002b8802c7721f000c41fe0180110080036d1681b88220081c50b001638830c,
  0x800de50029bc80243335ec001808040db0009a4802e074d60002a08115cf003c9c8066080162503bb8080140cbf080022080977f00042c800e0814425000778806a04a3c4006e281c78006401e180006e418f9c0046021468000e08377a100022480d2c787b800be12cc0c00560eb750007208524870000ac80100be61400421d9b08001a080352d0009ec807868d74c000408004557df4e4801408f369d00003480780800a85003b8c8040051ef400fe076c1800780803551007268844e053c3400260804aef00d9f0806a08000b32139548050266ad400100802419001e5480321d6018003008020330009b880a6080035546470c801839c23400149fad9c001c0800d7900c60c803c08011810d256480663a1ec80012112d1c00e488a9ac003e080139f021d9081bc0800e27291c98802e080083f0518c4805c120b3c004c,
  0x801ec505e0808048043a70006e080adf3009374804008009250b14bc802a08000ef017ac0804a0425fc002e7c533002460f65c40002080024105c5c080600800013080003d1e3701001c042bb8002a081aad3000ec48036022db8002c0878b00186b1401c042a08007f7153b1080680801b25024e8080160801669253a64803008101bf00014480143d4ef4001e9388f0000408007c90643f8800c0801c4500d1708008505ae0004c04cc08019ed574ac001e08000e3011d3080081cebc000180e65300046080164f00123c807462f32c002a081c3730006e8806a083a6e1000054801a076b4000040805ebb00cd9880720837823000084806e08070a50109b881060821265000414817004fb94013608526000f0080010f4884c083ea4a9d24000e9f06b0001e080096b37700c800a08002d708be00803201e364004608009f501ebd080b00841597000070801e,
  0x8001df2cb62c800808904d50000bc800c0a882c003a08003c70a024880240a0650001208018f50056dc802a080159b042af88078080a5a9009468805408004ff006420801e0804f6d0002dc80e60800e3b03b5e88406435f0c02ea08032b3001b288058080006b080051504252900d4068e600024191978000accb0dc0036094af7f000018801408006df019c10801295c62c000a08021e905a948811a0800833af7cf4803c08000c5020a248008080c953007334805828e81c0014080017f0c06ac800a68e890007a08081050112fc80160cf870006c71b758002608016971c5fd4801eb6c470003a080c07d00080480903f273c003208045ef00081885821b2be401904c31c400420281d0002c08000950191c8800c30c2c000300471e0022608b7ac00380801b47000c0480240808dc5002ce4800a081056b0001f88092080c4f100503c8004080db6b0031d4803c03f24c0012,
  0x800295010ab88048080213500397880a223004c00e60802615013a1882ac0800b03069b00822c0803b7b00d668800e02fbdc00040801253008e5c806202bfc0001648c39c00064dc41800680801393002848801c0810631002580802636dd5400a208af7000d6d26f6c003809e9bc00bea8e6e8012e0930ec00fa1b4188009274c95c015410f344002a16393801b008fbb8d00001880140960d7500002080460988a4004e080044f70c5d8801e1e5d84003208002b308003290075090052080486b029a0c8062124df000125b1ad4003c0819f7500103c8042022bb0005e0808c27003b948074a6e45403de08068090002f0829a03ed8c00040800115012f9c806208013af00cbf0802455b4b8008e249a14003c020274007a0d1aa00082080554f00917480744272c400d208260d70000708162049094001c,
  0x7a87cc001633d380002c34fd3800303a16f800a2255f640024030494001201cd3800160802a8905e59c800e0800a1f037b70804208009a900b1bc80660204800070080118d12cea0808602afec00e809a2540086087fc5d000038800a48d2540008b7e9ec000c01c8940010080adff000294806208b968900006880340800161080039700fff100481a616000328209540012a1bbe800461ffc5c000235a488003c9ecab0006c0800dcd005de8801ecc08bc000a0801db3005f288014080006b2c5c408034085b48005c08709870000208024080468b041348808a1310540016083b333000618803c0e196000367fa8a40068087830b0000f4807cb2905c008a0804c07001d88806802994800a601c14c00440f232c003cde055c011ea18200015e14c9bc004e08005170135c88058,
  0x854c3d0000308006031e0c000811c93c000425acf400143d4d8c00520800e9b13152080385061d00012047c3c0070cae504003e06edd000160800e27005f1c8122080285d01d18080100818cfb0001e0800c038f88000699e58c000c19eccc007a0800b65009530803005e9700130ba5bb000262e445c001606cac80042080043f0ecd9c805cd0cdcc0016080ba2500039080cc080295d0079c8834208003a100537c81be11996800600800287059a0880fa082e3a9000054806cc19a64006c08001e7116124806e057788000a080001308000a37a90f500544f1ae400380802ba300aa1480667958c000940801a3500e088808097ccb8001808000bf01508880963085b4002e080076101f920804a08027c500430c80100800047067bcc805c0ccfc400940da70c04e60800059dccc8081c8080730d000f908114080605300fc78800e,
  0x80856d00bea48038081340900388c804208011a7006b98800608002a501f4b4803c15539c0028081cb3b0000b4805a08005c900708080120806341000ccc800208005fb283f48800405b65000da04644400e40d4bac000c080534100d4d48028080631d006d4480422690e8027203b3fc00460805815013ff88018082588f000228802408001a53fae008008080323500133080840800a93004688801007f9680084105e4005f616d72c002208001b126d33080a25bce24009c08000470800977037f150032080015d080046302acb1000c0801d3f16790880120cb1c400340ad1b9700000c800c080015b08002b30140350008080269f000fbc8028080065b3187a480660803aa902d1c8806e2d631c000a17ecc800500521f8005ad3640c0018080f12100624480f01873dc002807611c003820a3bc00120a5869b000010801608009f7001ee480aa5ec150009c080035f09ea9881860982a8900001485fe,
  0x80033781864c815c080dae9002454805a6874c8003c08001b101fa40800808032150004d08036080435700113c80fc9dd77c00121393280016025be4001408019ab04cd5c804e0800d0f0af0e8803c5ecb4000ac0842aa500004880729de06c00ce08007f7077c48807c0800be9a312b083ae080006b03d20c82d82d9964000c0d7c440064520a940018041a5400e608089cf0015e8802408005770a1540803ac5be54002a78e538004a08007510038e4808208018b9000de0804e28f3740056080246b001ac880183e92b8005861c5d80054247ef000085d6b800034080dda1000318804a08cea7900001c800c0210ac00360800ae75b7300803c091eb8009c0801ddb021430809489254801aa09a8b3b00000c827e083ee801ae080006b080031312467501400827e6900009480a80804d2f002d8c80460800f0d0032a08014080030105a7a88130080348b04ef18804e,
  0x800bb712fcf88034080177b1a1750805008001c1349070801208553ab0000c4804669e9a000660800a1304e92480380801b590175fc801601d7a8009e88a20c016608004a31766708246080da1d004ca480182bfd94002626bf58001e0801391003f4c807801bf2c0060265f24001808002cf08002dd03cb250084089be401322565200172080044f007d648086059810000a9e07840012a40058001a080023309ac8480780808425004304800a080122921f3c0804a080c25d0006d4801e08036110008b080a80f56e001120e514c00320a2538001c08000b3043c2081340801b470fdf4880ae01a51c014e088b0002225f6934001a0800295c30578807208000d3080019101505d0010084530500021c805a08001fd082f50802a08552f70001ec80086bc70400b40803d75010504803a08008db004530828e542ed4003202a890007e0d9fcc008407060c0034,
  0x81a9f900102c802a01cbc0001e08002a108002bd0398f50006080dde9000a98800603188400060807be900ae60800c1cd6280020080df85001c78801e0800137080028d0280f5004c080163300b694821c08001bb07d514806608003a1031410801e08344c30000cc80383a3ffc000c081568b0006a481060253200008080003d04fb508030bb53d000520a008c000c08003052d4a7c801a08002a11e22008042021544005a0b1a32300000880400806a9300028880c816eb1801540801d4100201080b60eca2c039a0800ffb002f10800c0cca0800140800ffd020930808808000b5080030101da6100201d2be0006c0b7098000a08003fb00c59480720801a8900bbb0803c08007cf0093d8802c0800089080020b1c52c100820800823005c04822289a0d800a40800ce300599080520807243000744807a0800b15001688801c080028300df2080480237f000441d3eb800220800cb90011f4804a068590005a1f85440072,
  0x100002550bd5880060800f290fee2c803608038e3005160800c080af330090d8800c08008e9008190806c0804bdd002238800e1c9924004c4556dc0054092454003297a04800129c8f540006088c5bb00005880160bac0c0008080a80b00066480066b1260000a0487bc005008002391a99e48046087c591000060817c63cc28021c792e90024008000b55e2c7083540819bb5000878801c026bb00012080813b000864800c02dd5c002a08016f72375408096080076d3255fc8006d2c34800720807ced0040bc802a08095270046b08044080059301368880581604b8003608003f10373ec8042080001108004a910f519003008042230007c8800e0595cc000c0800985103ef480281a592c00860800d8d5290e880160800d2113635c802a13498800c08044c80116080e14f0022cc816e080305b004e50831c08064c900028880b0027218003408012b5004350802614d9bc0028,
  0x816a890005ac800808066eb00076c800c08004cd011c6c80523cf648000e0fc674000a0aa928006608000f1090e34800c01b1ec003e0bcba8006c0801d6904f37080e4086c6d10001b8801e0803bd7026c3c800a71356800201617f8004c9cc8a0000c08006ad8a81a8802c080e01d0001708064080217d002fe883bc060b30051454b028004e081dd25001b9c802a08171bb00061880480800ce301a9b8803c19b4b0003227607c00461cfaa0001408076b7008018803a08000832d0a8c806c080092b05145c8014400174000c080618b00661c80221f9f680024080006b0800161022921000c0802e2502f028800208217d90014cc801802dfc400420817c650012508040080eedf00063080240800551d4f02880380228f80012080cca30002ec8016080060716dc58802c7b5830000408000d304bbe8800c08000c599039080d2080051506327c80c008402dd00018c82360b32c00334,
  0x1f77800460234e4001408005d5062edc80280c2214003c11b83c006cd223dc0090317eec001a5b649001ae080006508002410404ad0194080282101b524803c6c7bec0042080970d000190804008000e908007c90147f10170080434f0242f083b808001990540c0801e080562f00498c801208063d9010f208032080445300841480126588f8000a180894003245e7a000280801639021b108036080065b0127a4806e08092b900116880041569c0007e080303700894c802402772c00204e658c005a0800bcb496b98804c37cd7000060800397004cec80560f3bd8000a0800b2904c5cc811608008e9009f08804809323710000288064100005938fd6081400800ef903d220800a06c5ac001213aef800b0080e36900044882b0705888045604e654001e01bb400050116da000b4643148000608c147d000034806002f32c004e07ed300046,
  0x2a1890017a85f79401a408002571d3694800c05742c003e8417200046080161500f24c80080800269016bac800c1529ec005a080080f00320880423c1e7c000c9fed2c00845704ac000a080224b04c740803e364d440012080ac5b0006a082620db2dc0038080035fcffd1c8016080003b08004a30416410008080289f000c1080460b3d24001a0837c1f00017081da04a3d405041fb5fc004c0803c4300090c800c89c04c0002532d8000e2042f6c003608000a30f0db08006051dbc0054080038f008c7c8008089954002802b41c002cd0fdb4002208068e1000c608074080089b0066288022080134900ce348006080033b0136f8800e0518d40010080005908003e503ebbd004a08063710015c880480668c8012003ae280046080232902a4ec80360802bcd00c870801e0f5e8c0012080004f110a3080260bb924001e0800c6d0333588018,
  0x2bee1800160e4edc0048080112d04d70c800e08d458d000080801e0804955009adc802a08015cd0813d080b20801c8118a194802008077710111ac8166080064100648082e45b5e98009a31f134007808026050ffe1c802a08003597f26c0805a080012510f1dc80300c762c00086e1e3c0022b877d80036722b14006003e55c000608019fd1273208036086bbc00fe024128020e0f8cf4003837132400302894cc0018080007f08000c70401d5001c08000c108002c50863950030031d4c000c080032b00a80c8008109bdc00520800cc701aa1880327ccdec004608003fb042f18805c08008710858d080ac080029501da18801208026690131f4802a0805dd300084080b008008bd00f0a080720865c41000044806c080730d007474804e043b98001c24ca50000c3ed70801560803a5b013e2482880800c7704a8bc80900805d0b00606c81d6080141b003970804c08087bb000d9880b4,
  0x8001518cecbc80240800577063f3c81c203b0d000147409d800180815893000188800c081b9d7000860806a0814a4f00012c800c08004fd00d3ec8044080279d00986c804e080003b080005973aad10042630ea402c208012230482888008080023900d768843e080a11b003e7480420800ce301a608801229a2ec007c0800425004d4c8060080094d003b9480244797b4001803576c004a089d5070000d0811808036050290a080f808004cd17b1f0801c080017f273e8880660d43dc0002065b880012584b0c000a08030fd07c830804408000c13635d88016088706b00003c80cc080008b08002bd052eb5023a91fc5001220801619003eec8010687144001e02e95000020801b4700a8ec80c408d5ec5000024829a08003a93f9870804a0308fc01080b238402880802f570a486c805a081fbaf0002f880b2086151d000234801401d0fc001e08047fb00d820801e08184df000bd4801608007d313f8a880260a4804002a,
  0x81a69b000388806c118af0000a0a63ec000806533c0010adad74003808567a1000064809a0801a6b003e288086230b0c004802c7a4023e080b2150002708060080023b01d1f080180803b2d008040806208062fb00099480484383a4007808003f100c22c805a0804555009c2885e2080149f0846ac800c09b42c00060803f65000920801608706310000b48002080017b0262d0804608006170099248042080009d16d520802c08f8509000058800650082400167080f000300802e3f0036f080780d08c0005a1000013322bb4802c080366b0620b4803a0396c0000c080006708000e30641590012080024bd49ff480d438c41401d808002ef005ae480ce039a300192082542f00009481f208011f50126388124550440000604145400180807e35002eec80620801f0d0008c0807608016f701d28c816208018070009f080060821c400021d24000028072c9000180529800012,
  0x80529d00051c80140800fad009244809c5deb2400280d64f401d62b25a8007603ce7c00240800dc9037914800c05aec4005406b0340180265bfc03c2125930004e05b6ac0006080041934ade8801c08313550008d08006080076d078ffc8038093a54001e515bd800100803f8b0008e880080801ff3000d18801008cdbfb0000488090081a69f0000d8800eb3092c0058081b4730006cc80146d73ec001608000c52157a880500804109001cd88058175908000808000e3037cb8800a93f0cc008410000950fb61c80a40c0424005824ecc400620800347337b108082085a44b00003c803e08005a70222d0855272c9a402fe0845d00002080430703e9fc81029abcf800300813e800225299ec0024080003b08000535b6aad0036081cd1b001cb08066081c7710005948014080085f0128d4803c081178b001184800a0800c776e9910803608050290057cc800e,
  0x830a79000188807002b6f8003c0807f310083708006080507702853c8002081746b001e20804608049e1001b848012080337f001590802a0800295008ba48024081c69300018c8002036a10003a080002b08000df148c2d000208010870032c8801c07926000021de62400b4080011518577c801e0800d2d001478800a081714d00290480145414ec005e080a5fb00270080b0037be0054601d2f4003c08003a90d127c803067d63c00ca405ee80072080077326414480ae037458001e9bc55c001a089da0f0000e880040800151045ed08036080074574154c803c4d654401104e3d0400040800035131cac803e08010fd025d78800a0802b13019adc80122c7b700066055adc004802091c0060080d81100015c801473f18c00045070b4005a08004c10189308002080013306ada4804c084643900003c802a63fb40003e327ab400120800a61008da0800a0e98740024,
  0x81f1ff000f6c802a1c15e00060026160000802f29000ae148f9405ee186c58012c08024c502710080041f2ca8001e08045c700312c8012125838000c080026501638080149d8908000408023a70170d0804a3a9a54005a0808bbb000718800608036590004fc802e0800b230ed1e0803c0809953001218803008005cb00ec28801e08063ef018b04808a08013f929d6788048081036300013880803cdef8014e082a7490001748026080006b47f800804608012cd000c248038080025100fe148540080325d03e104804621664800aa0800425008e64808a08007730036b0800a0ce8ec003208003050675988028080061112d9c88036513a44000608000df08000e50310b1004e01a4fc006002939400300800053080035b16c105003008000e3080017b01145500f8080051b00d7e4802208001d3320400800608000e90101348024a6b47400360802eeb01d1c0809674b1040018046ecc003805d8140036,
  0x80003d080064107c77100b0080021d1862308214080115900163881884cc0b8014a08000b303c02c801804b5ec00280221ac00d808000e97bfcfc806808011f50fe0cc8022085b0610000c0816408016db086ab8825c08007c901ca40801201d13c00720802027019278801408087a9003050803058591000420803103083104801e46a95000100374d0007e0a71fc006c08001cf40ca94800c08006bb1e6cfc802a2958900008080005908000df36ce0100dc2549280210080049d89683880920214b4004086bfd4000e080016f2eb9988070080023b6342d8800e0811cbd0000f481120e7ac8007a6ddd0402e84eff4401a4049e5c000a08000b3091698802408018fd0013e0803208022310d9ec4812a0801a03006bb88044080044525e5e0806408013c300b748800c080e90f00024080080800a13d0fb10803c2d9308002a03c184000a2183700048d8b34000920959840034,
  0x97ed5c011a080118d00387080bc0800101014f78823e083478100006c8018084f0c0024106dc4000e0802b6d000bc8800648f94400ba080561501376881da08a861d00002c809408001a501761c803091152c02a0080064d02424c80921a79980004c208e0002608018c7011c748012080062b06e39080220381cc000c0c9384001e08bb18000e08000bf080018d0c613d001808013370056748100080545500c6e4816263a36801020816d290010a4814a0800d8103ea30816808001a3023fa0800e07f4840006080004908000595751e9003034f2c8006a5469e400560a2e6800c00413080012081a7f50002bc803c08001191f5e3c80360eeab0000a080413b00cb4c80080399ac004e08085e1000230804820ea0000c608033d301250c81c608025d9003198801219d2bc00663a7b9800fe08011390010b4804601daf000380846abd0001008006a601e40022,
  0x80015d461a68800a3c96b4003c0801433032d8480d243bb88003608113cf0016d480300804c070006b4813e0800ae508a570817a08036e9007f8c83ae081a90300186080780800a670b0a9080e0080d217002090801e89a55c009a084ab6d0000c080740d03d80024040e700018080003508002ab0f0ca1001cbf509800c80af5380048080312101c2e8805e815b2c007403ef8400181e73fc0036165d58005aa7f89c001208cb39b000050803ab1444c007e09eb80002c08144130017d881000814801002ef8810208012b904b9b4808008e0a55000064809a0807151000ab0822e080085d00ecac844a0800eb7002d00800c021ac8002090a778004612d92c00560800acf0131f080960494e40028040164000e0801ddb00e8188010080038b1d06288002020924002a10c0a00060083fe4b0000a080900d618000300581e0008408004450559a8806a,
  0x8012cd000cf080420800fef0201848030080035b038fc4800c1b8064003208018e50265708022020d9c000802afc400941cd9dc00508ca24400460889c8002c080033d00cf50801e10e32c0006134f9800640ca9e0009808035a101b3d081c2080df67000a9c803a12cbb8004a0845b4007e0825a9b0000c8803408002a51df2808080080052905f780850464326800062801a4000a0800f4d24ae78806c080075507ba80800c320898002008008cb064b88800c05899000e23c1194000c08001071cd1548030080112d00201c8072080178d131f708012267d7401288a5414006006a5140064116cac001e080011943642880680805a11007d0880400800089614fe8808c08013f30088f0801c08322ab00034880302b6158004208005ab09366c801801c0a40086b9aec8003405061000380800089080008b1ad1a10036238f9c0006,
  0xa48b6c004e18d0f8002a08023ef02a99c80444b8f0c00343154bc003202e52000dc08001c908003730167e90002080050900618480288d5d6c004e081a1070002b880c041fdd8028e97380c0110080025955f65481422d097800aa03d49c000c3d91fc027615902000be080014b018c24800e0b5ef8000408005092f30408026080046947ba44802a3fc4a0004205ddc4006a042d080006080e1bf00029480320800647192b48800a0b3a24000e0878d55000178803a081fed10006b480b008002c5012f04800a3363c001380438f00008080006108000f10388c1001808021130115f0837c08e91e90000188546080047f00372c801e31e690004a080096b00218c807eb1fd4000301b0aa0001c080030503973880320803c65014384800a12129000021396b4000a0893e800026f45f4002e082c39500061880320808e8d00661c8022,
  0x65cf003ea0b652400600801445110b0c8102043ec8000a085046d00005480180801fbb0031bc804204b510007854594001dc080279d008ed8801808000b308002e70329490034080dc270044708066129564012208865cf000020801c63af380020080c46f000148800604e17c000c080e23d000fdc805e08189d7001ea880560808bdb0001cc821a03727800841ebd60004808006478823f080380800c31007f60800408006850088988038080534702bdd8809608021d705bf9c85643266ec000c03c5b4004e08014750058008024080b4bf003e98808a12b15c00600800ce300b63c807208004eb004f008028647730001219debc001208005030043c88006081df1d0001148012080017b059a7880ba0800a49cb796c800e05c97800f6030c4c0022082fa7900028880080801e2b04bb18802a837c5c00280808f1d000414800c995e74003034f434005a061608005a,
  0x231740190080a60d00414c80120801da502491880380800fbb441c28807c08002bd040e00802a0d3764001a080024b036e4880363954bc001008004090abf54800c0801025005f9480b0083507700007c800c08034a50067ac81a2ba93780020ce52980040070038001e056fac0012092648100001880a808c4ab7000078806c05c8b0007a080551b000cbc83f608277f70000b08072080017500e75c804601a2800042230d9c00540b8df4000c080042d0049d480b608326470004d080ba08028df0ec134807e4d732000642cc14800680802753001cb88016085b9c00206b907400100803bff006a1480a205b338008408000351cbcf080840800b65007cc8801808022db009258802a080006b080017507d335008a079e90003c08006830078a88066128cac00846d4f1c000208006a1b2b8008006080431f007c9c81301a349c00ba080982f00a6e080fc08042530387d8808c,
  0x8001af0c3350822608009fd20a09c86b6645bf8001206be04000a8b3f80000e03c14c004602a1f8001408002d73309b0803001ae30006a37221c00ae0800eb10ef82080140a59c80042063244008208040f900b73080560802c23051b8480400807ba9001c8c80a42731dc0006173ab00040034c50002601fa2c00280800305010a04801849b0e4008c08000c57f2fbc803a08620f300013880260800ac10092a480e815d11c007a08004eb09eaf882400205a800ca0366cc003833db4400104cdd0c00560800139064d48814e0b445c005608007cd29851083be0800f4d005a6c802a0801ef7002b20804408003a1005878801e0826b9d0000a4800a08037f70381d8805c4a0330005808111ad0002a0800608010e70098f480140811d770010c480100800265011f1c809e0800ef90d7930802408001bb0138e8806a081e04900012c811660e248016e,
  0x8067cd00150880460b952c03120800607144a9882ba0882c40046688b78000243f0fc00d20d537000aea1f24c005a0801d9f005c0080cc0d8cc8005808089db002418804808000df08000f1014ce900de0800f7f01e35481d0c14efc000c0cb674000a8eab20003c080179f0037c8803001d3b800200802b3f02af58800408000c134c98080180800e8f0043b0801e8dbde4005610cf780018122998006a08004ff0de5ac8044080244d01a44482bc08000e3080049302a6250258288a44003c0807f15001e24804221bce8000c0800139011760803c0804ed7001518800e08023b108f504810003521400080800b1514f3a480820805a1f003ee8801408004b102b2b0800601ba840012080002f1a52e0806608052c70009dc801eb5bb7800c40803857004a1080d208028bb003e94801408124ab000cbc8054080ee730002d4801c0628bc001a080028329b910800408001e704c7b8805c,
  0x19ae28005a510ee400480800a7b199ccc801291a860003c080067901eef8807e1c2b44043c08000170bb1dc819e08af180026080068301dac4801c73f77c006e08008dd0bf4f8802a0c718c000a08005cf0f159080080800bcb09dba0800c03ec38005e0801acf003a44801208004c165f1488032a23c7c004208055c9000740802a8334ac0016080009d08000a722104100e40417a8007a08ae4e500001c80820800089080052f05f581003871ff50006a0800ae70227648032437c080436080026b005bec82a80800c0b0bcd44806c834ba400220800bf5001800801a08069c5013ed4807208343b7000128801c0800af305cbb0805c0801ad7008d2880100807e55000618803e020714015a1032d80002080033b0062d480123eb880001606bc4c003607c848010208001b101b5c480147ced34005808004cd078474803c3ef1fc00a8080253100267c806815dc6c0006,
  0x800cb9077bc8800c08012732ab7608008080078b002b70801208723fb0000748004080094f0cdbe4806c0815c7900021c802a080238f00a6f88020080058102f638801808038c50058d8801e0872edd0000a480600809739008bf48096080025901f120803c10000c7052858828e01f3b40216080654b0009a0808213d5a4006c080001d08000430e00c50002095180007e0df1b4000408200e700009c808442fc3c00b4080067955db8c80ba080c27b0003488324080254f00a7108014084c9800040804dd70004e08072093612300000c802a01d058002c080bd6b002ab0800c07e568004622545c001409cfbe900001480120818a3f0000e0801e4c1f5c002e08049df03f7688060173ec8021695a95401aa13fa88000e0801387002fa4804c08025d90e4bc480140800377022a9c800423e47c001a08327eb000190805208004550721a4803e056d7000784803e0004e02a4ac00420804bbf02db80803c,
  0x8018fd002058800c134b80001a0800167190a5c800a080065300865880200800bb705f168810e0800aed00233c80160800107085ad0802a0802c5901c80c8056080060d53b6f080041c31b80036080421f0228848042739758004e0800065194fdc801a08013af0016e8806a0800af310d61c804468f17c01200801cb5000dfc83fa9759a800f2294e24024c05f584000608013ff01f6f0801e086f86b00010c8028023d5400240804fd90119f4801808011fb00621c8080086f8c000a080047f01d838800c371e2000ba03537c0018031f44001408068630066a4801e4902b8004c08002dd58d400803c080030100d54880503bfdf800b80a36f800c28284ac0280080021d07efb4801808c5a4002008085a900c9d48094497484008a03d0680048572d1800f20c596c006c1afe34017e0822f8b00060081500800bcf36a56080e0080004908000e33c49a101b4,
  0x8030bf001e6c806e216098003c0948211000020807c11e578003c01af7002d20592cc02880800139012a54802a02c858002808000e3093828806c080061715c900803208000ef0fb3d4804008012b50bad8c8164028004028e4a1fb8004e08035d5003c14801608001e7098b50801ed8432c006e08006df002f18804c081667b0015c0800e08642c003a0800c89002850803c08020650117d880540802593056250803c02fc2800c2203e3c000a080124107b6008020080f38b001cc08070080025100a860800c08002a50212b8801e8af7ec00260800acf102740804808003d100f7108082085f7fb00006c807408030910008848004080011906761480260800e35015a7080e408022bd0500c883d602c7fc010e08024b5056fa0829007484000100800757008be0801a08010934bebb4807208000e508003b90366b9000a08089f5001b84800e01b668007c0800b6f05dae0802a0a5d8c0068080040702bdbc8052,
  0x802ecd01031880ac080285b067e9080ae089aead000024801e4eefe80018083ba9b0004c880140802867005fe080120800a970075bc8070116244038c081b9c10010cc80180801675012f4c800432bb9c00c03bc61c003e08026d5001990804c08aa55100001881644bc97000240802ce30075f8803a02e1f4002ca53f8c006608025f9002b30804e0800955155dbc80100366e400500802af10a343c8070afd46c000208002872670b0803a0800b8d0654b4802008002c504c85c802e08000e52ae4c080540280f80038084c6870002c8806a01b84c0116081c38d000ae8810e07b22401c008005572890ec81c4080074f06ba5c80760843903000168806e080085f060374805e872280017a024d44015e0800c77241eb0803009fbf0000c08017d5068c48800c04b1c000a008005b301a1008024046de800300b34d8005c0997a00064080002f0800049137ec900201f73480052,
  0x37a74001608017f3003750802c0800f7f4ae838808a06f5e40024172184007c0ff324005c0800dab0063bc806408008bd06638482d601b7380198b38398003e08028c10008fc80223203880050080023b080038b0067790018056be8002a1ec0bc001208008210023e08034080f4df000258803e080075504bbe4808a080009d133f58800c128ff0000c08009f70016b8801808006fd0033988022083a027000084801408250a500061c800a0808d9b0025688012080096b001a0480481086fc001a08065fb000b208042a4290c0030080074b00435480241f2e14000406b964001a2d8c6800d268e90c00960f20d8000c0ed53001ba080769f00195c8290066a64005e35bd4000068f39c400860800ef9002048807e6d5c8c001e0804e8502fc5080180864129000040803012e620003408000b308001010b6779001e972b64008a0802f5705c5f88020,
  0xd1e8c002a082f1f50000c0800e237bbc0018091454003a08000bf080e8080181c6770000608006c50148d4808a0802a89000cf0803607b3b40044548fe400220806f0d000a388030091aa09000018806208002812ae3ec800a080090542fcc080cc080112d004e18833e06b09c002208090c1004fc8800e08008f90e2174801208019fd0d1a88804619bb1c003e83186002fe0811aef0011f4810ec8f59800c208032c9005a5c80767d4fd80014631c30005408007450167c880284a3b08001e08002cf0178ec803208024bb0ceca8807e08637190000dc8034421434018802c6cc005a13dcf0007208465b500016c808e080aaab000e1080080800cfb011e60800408011c304a5c8806c44b740001e080b22d004524812e0b2258000a2a5fdc004408000250b95b480720a36780040080074b08b6f881aa08011ef0032c482d630d2480020080b1730030688006,
  0xc14ac0001a15652c009608046090015a080660cb0fc00d00f4ee4000208033ad051e508046080015b08002e3010825006e26f368000c080228505cc508016085ce8d0000848056643ef800d64f10c4019e226e90003808077590002c0804001df400014081d4d10000e8807c08001d300ed60800814203000a808206950007c08114087da4f00005881021f86d4017a01afe000120802dc70011ec8040351aa40006080017501b4b0803c0802a1d000a088042080033700dac480c2080055109a070828208251c300024480220314b80054080022d145e00800258f2640070083d50700015c8006080028301521080240332b80140194a6801bc0377b0004811a1c0003a080103f000e648018068c64001e0802027003ea0800c051e880014ba61a000589af7d0002408012b900508880780800a7b199e78812e08546830001cc80fc08000f10150148028,
  0x427b5400c8080335f0033bc8034cd80fc004808010a50014c4801e0800137080052900c2e900120800e1d001e3c80182456040026178bb8003c0800259139d30800a080577d00048c8030080002908002570596dd0012080163d033d68800608023e300b0ac803c164394001208040db001470802408002a53b5a28802016aaf800180800419003ad8809a0802fb309ac5c800e054ea8003c042af002b8639d00046e08e0cb100001c811e0800301006bb8800c1d05b0002a08005db1012d4807808012af07fee480620801cb701f108804e0c87bc7000004806608005bf5f6360800a088f92f00012c80140800a5703337480166cb20800420800fd3101a9c802a0f7da00020437120001c08008a5006a68803c155130000e10cb8c005808046cf0023c480140800c5b5a5c9c8030080112d01502c80d64045b0015c18e388003c080300d001800811a0c3c540030364d3403f808017f306f164805e,
  0x8011e700405c800e0271a80046080022d044364803c0800d3f38f04c80146bfeb400160da340008a0afe84001e080012506819080740e3c1800d0080016f08008ef00c7f9000c080031d06d2f0801e0803ca700125481320800337a985d0802a0c43d400d408010030016f480cc0801a23000a84808208005a706019880c0080009708002ab16b22900841e9c30003c36451801dc0801231000ce080a608471230004148044082ad8500043480820802f4d00a2d881040800b9b02fb008150080022302e8a0802e08026290fd6d480063fe418005028d31800e4bf2a90004008007732e071080f0ccd8300012080993b003e94801e0269d0006608010f308aa4480024c10000028dbc690001e039c840008d9bfec000c196564003c0807a6900e4ec803c48bf3c05a0080062b0026ec82b80dacb4001e08011a5057e90800c04d90800662c4284001c0877140024,
  0xb81ee0003e080013d235b2c805208004c72f5500800c080043f00cf1880600802573009b28802c26d05002c408040b104572882b8081406f003c6880700fcfa8000e08046250161a4801c0803c11011bbc80480af614000e080e2870002388022080619301e1d4803c0800049bcefec80060800fbb003e708020080038f006c70800a3901d4000c8bb1ec011419aff400488ee48c00a208006234fda7880209fab680010080089f00b838802a08070ab0002348060080092f2f9ed4800602a8e8000e218eac002a391a98016c083a9f1000300808c0802a5f00cd5880ba0e9c8c0012080b69f005630802a0c8884008e0822ca50013e080804795a0001c0981ea300001880720801afb01bfcc81dc02389c04200aa20c00064badc0001608001f772da7c807808ddcd7000024805c0808bf70004b4801206db68006a08001fd08002f50091d5000e0801147188138802808081a700a5a8802a,
  0x8012b90734c480180355bc0068080074f001eac804c0800e35001584800808001f70b6d1c803009e3a4004608010b10297c0800205f23c006408012d1287d24807408d93e500002c80be089203f000030803808014b1022b20801208001eb05b6248012080833f000208800c0803ec904ad408064080092300ebf88008bbf328005a08207f50002e4803421185400c0080775d00933c800e080b31d000a90803c0801625000bd880480915a6f000028802a1f5224008e1381f800743ac91005400805e1300061080b808003a90059a080d2191604009c080250700c3e4801401ef4c000a080d4f50005b8803604686c0006051870010a76e634005e92fd00001208311f300014480380806b8900a714800c080062300a85c8036080135700e78880180800cf10057e8804c0d01a00036135f54001e08030b9024ee880420802987009b3480a40350140016080006b08004bd063d8100260ad294000a,
  0x26b29c00320ea608002e088609b00003c800c080175d00428480421a7960001a73c9c40004081549300078c802a0a96500066080a1350019a480080d09e4003a08013270246c0806005aa8000120804f6d0007d480e408001190743c480e40820717000624802008005cf0038548102060ea80006082171b00151480ae080e4eb00022080ca08076df00972c80f208011a74231e882aa08058ab000c0c828a08010a31afd40809608ab14f0000348004080277f00327c80a431fa840012245c200016055bb4003e718868000a28ca34001e311e680074080017b855340805e080006708003ad08e19500540802c350009848002046708000408005cf0b5fb0804e080024b146dfc801201b990001e0854c4100003c800c080011906801c8008b3b42400ae080345701df3080d8080033b01e3208070080006103b94084bc0803cd10078a883ec08000e90cce30800408d4f800449042a00046,
  0x108db4001608002577bbe5080060a718400020800a8b1acae080844c5778002e08168f1000b7c801808065fb01d55c800e080374f012bf0809c5290d800400800f31007bd881ee140354030aa36128015e080026536a1148016145c2000740800c7300c2c880421aead4007601ad18017a08001e701584c81400801c19046f3c808a08000fb0800107028941000a085457500009c8056080139108f780801008008536d4160804827c8d0002008002590acdb080b208122350004148044085ca3b00008c8030052f34007e9f1238001c08027c1004e30806208e9a0d0000148016066360002a08034bb029a6c804a01c89801d80800025af67e8800c75681000322bc27402dc2533b400ae2d85a804140878300010353190000c87cfa800aa08004bd05198c80901dd2cc003a08008710221d0806c0623b800a8083222d0000a8800204612c0004,
  0x9473cc013c080285b015d8c810408000c7080015d024add006604f8800004080018508001c90b14f9001a08003b908122c8054081ba3d001c0480042fe9ec0036082e28b0000a8801e198aa40032086a5801d8080337f00cc78806e082f10d000a84802208cd67500004880a207b1740026080260b00ad0880c018ca18017e0a68b4041a0820e0d000b288014080263f00241081060800515002cdc80746e9984003c02ff6c001e08009230085e8801e0d0534006c03359c000a080028d42df808042041d54004208000a702aa08800c739e60002056bea001fe028c4c00fa0800b6fba7ef0800e084dfed0000bc801608006d9002148804e0808d23000534800c0a6e3c000e196fa800be26205c00f611a5d000f839a640010003a2c0000829ae30006c0804dd700089880ca080389900e8d482d806214c00b266cf30003e0801ea1065a7c800c,
  0x8033ad0034988044ca4930006414761801401ee96802eea0235c024c0807a6500b02c801804ad04002e088d62f00007880720802be70251c4800676ff9800020802ee7032d4480424715900040393f900006080013300c21c803c08333910001d4805a0806e7b000a688060035928026c08028750016c081720c91d400320800b650202488018080472f016e98801e08003d1018cac802e15fc30006c0e4ca800d8127b4801560801ad701e384826a0801607001368811008005571f899880540803d3f03fb20809a082853d00009c801e08007370119d0800610df34001a0801727002e908078029a40000c3708c800521e70a4018608000d3080025902095902e401ce1000240800e7d01fb08801edb250400520805bf30002b880500800a6f01e958801e08006fb08007130040650010379044000201d038000c6e4ad0003a5cfb5c0066d1c7300032,
  0x9ceef800aa0802a01000614817a082f93300050084d857201000bc08001e702f4c880362b937c0010534b64002a4954f8002a1c54ec0026080166f087ed8809a0801241001f8c801e08248d50005e8803c08204a10002108092080032900a92480160803f910019208024081531d000138802c080031d0ac280802a08006d3086be480dc080357100f2c4803c080008b01cdac803021f2ac009e08000df08003cb01df61002a0b2a54001608002090164a0803808006fb08b5b0807808008db002a80802862bbf000ea08001996b3cac81b208106c700032882dc09d1c000a00800cc7001e0081440804283003f78802c8152a0000c0800a3106bdc8801c1dd390011a08180130000b481560431d00062805bc4000c083745d0002548012084a429000230803a0835dc50002dc803c0b588400c2079880002a08030d7013aa48120086c38900020c804808007e126132c801c01f074000c080387100273c805a,
  0x80232900a9bc802c16534c0160080082779fd4c803c08021d700128480807896ec0276080c5a7000f1081f608027d1006234800e0296d80030080560b00b00881c80806c8f01f0288054082c671000350800a08389630000548012080059f10a74880860805d6d00031c810004dbd40032080e203002a088048080c8dd0014f88082080009d2f148c80600805a9500098480180934e8100000c803c021a7400307be1fc000c948f6c00de0de258003c3a218000780800ab5008c7081a0080055101243080a8083669d00010081e408137800bc08000e3022240819c08003551375088026081b271001d9c803a0803ea101c578802a8c7c24002a01c620009808343f7000790804608225070003248012080075713e240802a20e3140036080009d021780800208041ef00042480129dc258000c35e1c0002a08094c30113e4801c4813a4001e0ffe8802de080007f01c024803008de1c7000034800a,
  0x808f3f000b5881460800dab03496c80b4080201d00091c8024023c7400045c17bc00483ecd6c005a049b60000c0807b3b002fb8805c0817a53000130801e080191b002804801e06f698003c1d8960001808010690162d080100827fe300027081040a7db8003c08001bb0de550804c0800a67292f98808602313400dc0800c950014f4802670ae78014a08000430c670c831c163344046e252a80001408000593739188006b00c6c000608002a5080036d00574100105f1720001e080939700972c80120273c0006621a6ec00c6549c1800200807a9b000d488004027660000808006d3007a508010a19490002408007cf046ff8801a080ca37008d7c80d608000ad288348801a0bef6400123482b00042137624006008000350a7c24801e080dccf000230803ab10984012e080045503dea08012792484002e08004eb0bbf208032080402b0004cc8028,
  0x8022bd00076080880800e6b0199b08090bb5ed00030a24bf0000608018eb0100bc80240801a5101f83c8056080187f002530803604ae0400d6b74c98025a01c96c002a023ad00028cd84e0000c0804be3000b5880320b04bc003c0801b5900b6b48010080025701c764804e01a4300024069b2800060803e2900b87480c2089b4e500005880540a379cd0000108016080215901c41c819e42af980036080008b025bb48192080815f0037c8828ac9124c00c008024f701145c811a08114490017f0804c0233e800f2079b3400b4089847f00009480060fef8000481b69d0003002a6d000be01b0b4002a0800241034440802a0801253239604804e0ab090002c0b2d9800040b20500018386f400060069a8000d40830c4900048881e43f4f5004fa1def64002a0a2238000a0800d87070224804e100002f07be888018,
  0x80303b0010f880f008033d300172880a8080017f0163c8808a08d6fc010810000c11e83ac81e8076a0c001e44e288000a08004c700d32c805c35e894007608078950004b0801243334400840248c400500821d3f00139c802a09abbb900001080100800977035a90802c0893f590000b880160d54d40036080ba17000ea08098038f9000960a059b100001483f608009d9018e7880280d62d80018099fe3700001880660811ba900030c802602b9c000605ba980009608016ed000de4817a083e1a90000e081c20800e35002c54803a081903d0006188048041ec800060d85dc00060d284000180bbef0002008000b30942508084082cb33000458805808014d50223f8800c194b8000240800d2b027eb881104cac480048038d58003a0801c4512c92482a80802cef0006a4811a1362700198080109d0150e080ee5f42940006080e705000678807e0835b250000b4800e,
  0x356b7800160803497006924803808740c002a1bd528001808483a7000068800a524124008008245c00a6080013dc2ad38801a137d14003c080016700ba4480360246400048080162518fa10805802af0001e605999400060800bb7004d5880080840429000038800c080028107990080220809841009a44806803146c002e0801ad70410d0801e08003050077ac806eb98ce8001008022a300a488822403a150028201f144004002fc6400500800fb507ba1c803c08662230000ac804608076850185588014c215c002f402eec8006c0818cdf000400801008023c50d0860803008037c9003180807805a270003e081b14b00041c8090440fa40046080023b062088802a495e1c00120803ffd05e950803c267a98000c08003b31559a0802a0800b29120aa4804e0db8d000140870381000028803a1b660c000e09f1a8001c2c9e80000c,
  0x1cba000480894ff1000070801273acec004e103330001e58ab2400186231f40024080503f000b54800a08007c31fd358802cc0fd1000040800db7001de8805c4f411000720a19cc00120800287069e08801208387d300044c812c08051170008fc80964724800016cf717c00380820d71000a2480d608ecc95000048833e08028210273ec8012acd0c800520800125d8e0f4839e080c42d000cc88016080005908000df2a99b5009e080085f4dfa5080180801d75001c608012080804b000c44802808005950132cc800e019e50001809c46000100803e2f003540806208020ef0096ec806a0397f8014c8e98b0001c080376102a858801804b288001a0805a2900c434807008152210000b4800e080ab01006f2880540801025002930801624d34400e0080006d031bd4830a758850001e080136d003c0c8042a68a5000540801855025818817c080824300251081a2027b6400aa,
  0x8018eb0009dc80c40cde8402c026be040138da3cb400e208000831eee2080d208018710fcabc80680804b6502236480ae095be3f000010807e08096350026cc80100812a01003804804e08112690001f88084080c0d30093308008080078b581140802a0817233000a648084021a9c00a20bb160008208022390012cc800630651000200800223080035b032ab1000a0800d2b00170480c8081016b00040c800a08004c109a48880083eea68001e1ba0e4004e080094f17cd10802e0800e6b05de0480440863b5d00004c8028088d22d0000fc8014030fdc00060c71d8007c080008b025a1084b0080017f097e90851c0ea588002cb30960001e0d42840012021500002ec82944002a33cb100020a3369000644f7a78002603468400220812c1d000c1880300289c800208ff348001c08020ab0007e08014087d88002a081d3950001fc80c408010af018984803e,
  0x3519c005c18f82400160801f91059a18801a5ae36c002208000e307f1a0804208000d30215ac808608055fd0143b08024a7a7d800300805a9d00dbb880220802f4b01c344800c01b09c000878605c0034041274001402110400881d65140048081d7f100011480261e0280000a2a761400180800a9300716480120800511031d88805a1dd29400440800d3f0026d4805802981400420dfd280014bbef8000880805585028b9082b2086227b0000b48318034f8c006e18f500000c0801a03008ab8804c0800119026d90815c0802ce900dd288036048b04001a08015970a20288016080102b003d2c800816a12c000c08003f52905f48112937080008c4524b8000a08b94bb000054802c8926fc001e08c3dcd0000408078080004308002870661110024080b8a50008c880f40800905002520800e3342c40016083baef0003a88030108708006e,
  0x82a9eb0001a480122abf5800060801fe1021e04801808005d1013c4480200800e6b00213480ac0801d9f010e0c80c64fc2480116080012501e8cc806408026ad000a5c80cc08971510000cc80d4085d8c02a61a2df802fa0226f4013e0527f8000611c7c400160800049115260800e078c7c007608009fd12d0f8802403e790004ace2a2c00345945640036080da59000e588006061ee4000808078ad00abc48064bad1c400a808cc26b00003c803c1f9adc007884de24000e0800e710da470804608337c0006056478006c0816a1b0000c080322695fc00d6024b10001a134d94000a989d78003c05775000500946db3000010804c080085309bad8802c230ba0014a6246c406540804f6701a10481380800905924514801c08089fb0008dc80480807133001cd4800c080546b00a7ac8014082bee300041c805206b4d80006,
  0x8003c72109c08122080035f029864804208013bb005f488022390a2c00a209174c1000030801808001a308002d701adc1000e0803af30255dc803c475ce4002a0800097080029501ce89001c0814fad000120806225086400400801271044f7c806814bae4003403e4cc00b6081a88500051882806d8168020004829801141e32f0001685896c003e01a1e80040af696800486f90780086082771b00038c820202440800a408004a301d0008010082f6db0002a0803604998c000608dbadf0000188036080601100501c804e0803df30010e080626c3de40066069af00036080ac5b0050fc801002225400440a2dac004608080cb00219080902e16d0020608005cb0a3a8480be08005fb0171d8829c0808dcb000fd081084e9f4001ce080d3550055c4800608003a10309f8804e08000c702306c800608082c70008b080ee0346bc0006080b639008358802008008692ba8b880be,
  0x800b230df9f8800c64188000261df4d4003a080222b001140800295978c004008002650308c4805a0807735001968800809c0580028080340100b3b88084a47a20001e081c3cf000dec81d032c84c02980805e2b0033b4803e080ae050002c8801090e1d8003601dbbc00300802c1700c0b4804e04f470002605b40c002a52319000464e1074012615d00800c60808b570004bc80c80807e9b0009ac809472d65c003e6c53a8006a217b9c0002080038f013600807802bb1000160a5e64005008002cf018464802a04f45000ba0800cb900c0bc80520801da700dc3880260905cf5000014803a0390d804e80892a800762ff4e400245fc55c001e079bd8003208006f71fb5d480043211740026250c600004080280d006f4880bc0800337005b60807e6fc84400960a4d229000008821408018b30651308048,
  0x772cc000c080848300052480480801ddb000f4c814a08e25b900005884c254751c002a0806dcf00d64080761a826c009cc8d50400185924c4000604a160003c080e767000768809c080034708e410803803e440012c0801381012d18804008038c9034248800e0800a2101b3ec80041e46ec001a3fef5000702517f0001e08017b920315480200863e950000bc80769ea4f800bc55b7f0002a4fed04003a0803a4b00286880b6080c461001b94805a01e208008408031b1008e608042080486d010f94800a0800061041c288024080176310a58080500802173001960810e05068c012c203d14051c02dbbc004601e7c800661b6e040012040818002008114c1000a4880229d9dac000c080043f004ac4802608010a3018170805e062b5c00141c1abc00161eabc0005408006ad1638d880420819db90003b480180801855049a948066,
  0x4eff8001e52a00c005403088c009c0800097a51a7480166bf2b000440800c6100a408800c0805d130005f080ca0949bc100000c81ca080043f05c8788064a599c0004801ddf0004208b795500006c800e0800049c2f57080580801a4d018ba0804408004c102c9c8806408001df95271080200279700090086ab4f0000b0805e5fea640038ab11b4005e07a688008c06b47000a608023030027b480a409b2540078081d2190000bc80340823ea30004ec810208034e108bbc081460807277000b5c81c60a3c38000e458e1c001cbcde6400b602a86800ba03d03c005a0808e6900c14081ea08011d706ecf4803e0803745018970800a08017090c4fa4804808018490a8a4480420801cf30c7188815e080fa7b0031b4805204cab800020800fb503c194801e0491a800120d30cc002208004c7005c408024080025f16a328804808001191c738881200800eed41a34880aa,
  0x8015c50159788008da7f68004208156fb000c74808a080003d1069c0800a7acd3c00420800f67064a8880140866800028704af0005a080253d00093c801a08e1780004a9c5c0001802b65000de08002772f03ac801214877001b008039950003f082d8554f2002f406f778000c9c20200016202eb4027e081dc6f000e3880120806fd300038c80360801b3107fef8802a082e30300011c802e0800fb50056b88018100002b12ceb880800809feb003398804e08008cb005a64802208007f70057d880180800d690745c88042a7793c005408206f90001d4803213fce80022080014b080015d02fa25000208005bf0040a0800406d51800740cc2b0000433dff8001e08005b305f5bc814a0b8668037202c39401bc0805a85000e94801e081b8930006c080b0080015b0371e0801e6e4754001e0800209016828801e0303f400360806e95013e40802408cc4e70000288030,
  0x80501d0315d8804a08012790455d48036080187f0e8c4880240812b0000a0800a2100afa4801a08005290bc548800a08037a9059b148066080f38f00073881880feb1800221dab34000c080004708000ad09926500b4080047fd8d2cc80fe0800443003ba8824a0800823146f7c81f408025d90181dc8004080042d03de5480320254b0000408003fb1979288042082929900009c803044af9c0042a48aa000200802ce9036a6080040815b0b001db880320646640010080091d024b94801208005570081308014080210d09c81880548c6aa000520c9ef4000e0801ebb000da080060801c99004e7480b8080074500dd348188080319f000adc851c081ad3b000544804c080092b3dfd7c807408092750013c4824c0800d3f001114800c084722d00015480703626040050080b8bd003fc4800608011c500a12080ba3abadc000a1a32c80006041d0c001e1f0b30000c0803d9705bbd8801e08002b304e1d4802a178e480060,
  0x801acf002eb0800615705c000e0800de700b1888036c17bb4002e08074fb0012608014080042500cef880940800fb301b510801edad1ec01460e4d880268080233306a938814691d624001c08010790120cc8038080c2e300037c8010080065b004fec8072080089b0ae3c0803808016551a0db0808e0475bc006c175d7c002c0802bfd03377c802e086f4db000168806cb67690027608001d3011e7481380800b8d02664c805c080254300209c80280aaae4007e08007ed001fb0802c072ea8002412fe5000180486a000961f21fc001c08012470417e4809e080335b00868082641298c801ec41efa0008208024d700066c80780803d9d029664802a080031d00691880540c5370001a1edb5c001e0770800342080463d015e2c81ba0800371080058100c199000e0fe82400460e3e20004413a8480016080305b005904807408151bd00033480340801e4d08fa248012,
  0x4e4d74007e3bede00016080ba610006e4807a3c044000720801e01031b5c805a049bf800dc0800b51005fd0832a06960c000208044f9039c388036080025101633480605e2dc400180a4014008a083b4df000068803a022524001807e90c002c080029500580480dc0806d7b00cbc4811064544c02aa08003a17bdb008050080201107e9208084137a2800460bd32400444ca62c000c080022d00e05480126d0738001c080049d017d90800e02d0940060080166d06688c801e09f718006418ed90003c08004d501c278805a0800503002e2c80b408005fb0025bc80a42370d402d00810ab90021f4801e0800eb70494988054cdfc100022267abc0024d91934004208001a301ed808006080597b010e3c80a8080003b080009704fa7d0194080ac4500130481c2080024b15cff880a006c5b80084080312103b430807e08005b30ad214806c080063d00aee48006,
  0x8c14e70000a8802c039230002e080258d00152480741f73bc00400800f4d01e87c8018b940e4007a18bee8004ea637d4005a02abf800e808002e70082f8805a3bf4e400120801b910011108006058cbc0032080016108007b500ce81004276aa1c003c08011ef0381348004027744003816409c00a6084cb010003c0800c0800b2901c6c8805a08004070052d48024080009508000b502a63d002019efec00548a3d9400c408003b30245f480360831cab00045080600af230005008002dd017570811808001390495c081e20896e2d00002c82d6b0ba500106080009708190c83140800cbb2ffbcc803c071c74001012ffb4002607dd68000c0804e9b000620805e0806751000d4480181563fc008408007b5033cb480bac248b8002a4008b400b60800445400378801e3a0c9c00780cfe7400100800029a5981c802c17224c00240800115038c0c8018,
  0x1b21402ca0d83b80066090c853000014801608021af0015008002476984005e171fc000021305ec0036b875f0011e350304012c29b83c0050080a7b10005b4804e08015050134008010080005908000c106f7e100082b1d1000120eb76c00c00849a4b00013c82da0c89e80056845ee4004c22c8cc0038080004f658b64817a08208cf000c1081ae63c27c000c0802681005a3c80c2551228004c1caac0000e6a1c14005ed6c6980002db8d6400400800a750167348018036834000e0802ab9013fe88016167eec00180aeb340020034abc016c080895100207c80420800e35519d20800e0804b59012a9c80460d5f78011c080074b23efc083e40800b232162a88058081e731000108800808024d70391488034080098f00525080483da640000808ac59d0000d080520800985002f34801a0624f800a208024f500859c8376,
  0x8003b95dd310807c0800641bb8948802c02be400090081097f0003e0801c08001c9080026b052f0901040803e41000460808a023f9c0052080023316b5e880662b1dcc00840b4354001408006a100381483167c87800006088ea5700003c80a80bd2ac003279c640007c0801b7f17857881520906603000014804818df54002e08005c901540880a408011630021d0800c0806b8900056881087a1e6801440f0ac00010080cac90004e0800c084522d0001688008080d4b1000c8880040801eef017af0800c037a8800300800b3f0633188006081714f00042c8056080da230001c081da08019b100273480cc08007cf115444807072422401580800dff00e444804c3be9ec01a003dc8400940801bbf03a4f4805a3e66d000200805b970009b0801c03bd180018080458f024d6880f801e668009408002e7059370804242f5c4001ebb78b0005a08a04db0000e4802401a2d40194,
  0x91f89c01c808000c507df0480e0034dcc02a410bf84003808004a90a196c801014b20c00440801f8502c99c809c328c0401720801c19000c60801a0803f7d01d09c800a08000e3080010104666900180804f3f0002e8802c0800c0b00a3f08022034ca400380e4524016e0805c29013f40813c06b8c800de0802ce1032fc480020801fb5000cb880420800fa70010548028296ea4000e085b80500003880100826029000078804e805bb4005c0800a990042048036063418001809e288001e4aa1f4001e021ad000040809517001a28845c080007104905082168afa7400960809733000dc8818808001070661d8803c0a1aeb3000010804205eb64005a166d68005808003a90a21c88072080194905277c805608042b5000428802a436f34001210e700001e080036d004f3c80ac080024b026bec800204be180094b7c3c000a808008a50065d08176080402501aaec817a,
  0x8550800220c639c000630ed18006e01f5bc004008009250bd7ec81dc0238f401720818929000300805408002813a1058800e0800dd3093f04806c080dfab0018ec8004033954009608002f9013350802456af18001e080023b00b1e4806e080045503da9080a808083e7001880803c2ab4380006080169708152c806420325c001a0805f3501400080340800a3902d3188014645e5000d0083f0350000f082940f2c88028a0277f4001e08006110ae8f8806c08005fb00598080180802d4901b8b081180ac320001a0826ee700009481a808000e90800115019a7d001a08002f903a7f8804c08024b504d13080080802159060bc0806a03a4c400320471b8000a0a0ee4005cb947f400cc037edc0012100002b07e80080580800ce30735f080960a1acc001808009890018b48038080016136badc8012d92ee000880800d2d0fbd308062d282fc017e0800c9101c0b08012,
  0x499f0004621f5640006288f78003208117c0030080013701ea3480242a4c4c03580801b9d01a72480740808f4007080ff94015e086075100008880ac6308400030080094302f8e080202214e00030095a40006a64ce240054080eedf002e5c80f61b2208000691ac040012080298304fb18801a2b96dc0084aa0bf4001eb51b7000d008005d50062d0807a08020ff02722c800a75bfe800a2080c8a100068480a2433080000e0823b930000d480fa0800c61002190818808010390cd0a082ee065f2c019808030d7000494800614c9480046b38164003608078bf00039080180802e33011820805c68505800760805ddd001b8480260812d190001908028080096b01b120800e028d14004c08001bb685f74802a08001510479b8800808001397711b8803ac62ff4001808004a3014844805631ceb8025c080089f156540823c,
  0x80e1bb000cc0800608a9840036080006b043cc8800e63c6ac00a6080235100a0e081c208253c70002f480e00800d1369716c829e664920000803b2900058386e2000840827b1100007880a2085758700015c81b874768c00dc024fe400300800061080011b0d95e5413e080d483005010800c8f0688005401e5d0000ea8d12c003c080b249001f94802a08045ef00ec188048376bc8002a17c90c005a08116b3000170809c080026b4252e8803008cc653000068800c22d620008e080021d088d04808c08fa2f500002c816807d8e40226543e70003e15de2c00880800b57023ab4806801a1c4009c0800a3d0355ac812a2dae4800060800883007a3480b001c69c000a2d4f38008c080118300299080b435eeb8003a0315cc004808f304002c08000b30824d4806a081538b00025880660a27c7100000c805008006550401ec8070035acc02de,
  0xb4e9180052d1cc34004808000c70341c483e6366898001c08068ed00132080060835f8d00054c80180800b1102b26c8014d7ae840016080010d04fa10802008006a313ad10803a08143470007bc806e08000c101d38080300800f5b004220800c231fb8005a0807bb30023b4801c080cfa9000144802a1758180098081897d0000988006080624100278c800a08001b11f0ae8800e0c1b4400300800ae517fb9c800408005fb002fc4803c0a586f700000c801804b864008c779024002a0a0fa000365abe7c00060809d150003e880400829c990001f880804529f8003c3530b0012408b82a100001885a008001750166c88116b4a724001e0800359218d8080960800251009d0c80240c068c000c080410b0004c4801808001af3ee3e4805808002831a14748008b95334003a1c56300018928fe0002008000ad0309e0800a0bf0ac008c1204b4001e0805107004238807c,
  0x8007b50362e8803c0235e0011408b3f8017a26ccac00f0563004001a69635000180801a6b0023c080700810ec10001e080ae533d3c00e41c8684002640c63000e80827a5500012080f208018070072bc810208743030000e880820800ad954f0b48012080b4c70013b080020e374400c662458000720805ffb002834827c080357d003214800c084fb43000044801e099e85900001080b40801b0500a8b8811a525c2c004e2b5f380052b52b94006c080cb8700024c801e0800db70011a08008318c100082080015d010eb4800e08335f5000070800a09f39c0006c38f70007aa04ddc002e080079f00dec080180578d0004e02001c005a08013d91feb40800c04609800aa082043d0004fc807e5b4c1800beb7cedc011c20542400e8080058f0d2084844a08001cf2b4dc0800208018ad00d574802408018f5231b6c8040510ef4000e,
  0x98a1c01c00803d330072fc8032080cac30018b8802e4b4764013a0801003144fb8805eb926bc005c0d9bec0144080e63f00201481260804c730124f08010080243d03a9b0800c0802e37001ba8801e08008dd012e948008085a90500011c800403ee74002ac6dfb00026027644009446fb54003008005cf0039b4801e032340002cd21138000c52a5f000360bcb5a3000004864ec9339800960800943002344811a080468b00e0a8803a0ff354001e046068004e080aabf000654804e080f21b000180802a0805381000f3c804a080763300090880040801d09003330803ea542f4005410a624000a388ff8001808000650d1688807201baa4000c0805639002034802408000c108005150192e5004e083714b0000a880060fa3140044080082900551c8210080283d000dac80b208019150035108038021f40005e8a0edc0032080138710442080ba080c7f90003dc800a,
  0x9be4400140817e8b00013c813607a7a80174080050b1929c0806c080059521ef88805c080002f0800059916af100fa13751403f008001af079e9c808a080499703a098801457d0a00046080095901d8bc803e030568002a08f0a4007e08015970358188040080179f0019088006080138708fe44803601a2500080083d7c30002508012081ad4900010480ead15198009409159f1000030801408181f10021288012050b04001840258c0028080280303dbb48050080d1030003c4806c08053ef0016cc801c49b27c002c0802afb0101ec803001d19402860800e570032d0807e03213c00621de31001d40800c1101bc3880520f840c03aa080795d00cc10803a0800a8504bcfc803243cd1800241160b0000a08018770598d4801e1056600024080fd1900025880d20800337017ebc800e2b6bb800040565b0000c080004f080012504f5d9006c0800233d0eba0805a0800e6b0140c48020,
  0x18442800540800b65024ba080c00286e0000c080065b0072188032088007d000074804e103718003c08006490055f082d408042050014b880060816417000fb480120800d0f06373880d41006d00018080085d222b60804c0827ac300043882c4133740019a067f3c000a08079a300478880f208059e90002e4800a0555000020080041901e5c080106382200054086196f0000d8800808011c301191880ae07e06400a044f7540006035ac000b40815cf1000258805c2308a0004e145eec00dc12f9e40110080033505c9bc808a08003f100bab881180812adb00052880140283c003f6080238305020480e40809aff002d94800a05fc8800d2089b8c003c084eb63000264801ad98608001e088cb5500007480ac080093526dc0c8012059fd0000208f40af0000148054080038f2071fc8004ac74b4003c086326500002480420800eef011ac080549a072800ae,
  0x8496804420803dcf0028148018c1b1440012bca270000c0fbb380008080f2410021c8806608147e300055c800408000a7019e0c80420800971893670801401e4e8001215a80400580802bf9042c0c81d0080036d09a154814a4038800004080215f000738803673e93c000ccacdc4001208003350052b0803e0800a7f83f9ec80040528fc00020804087003ea8803c08032b3015130804808028510707c080100806265000360803c0802a9d0648188074080388f00e8c080e208233dd000a14801e6f66c00018080881f0124b08054080005904a328806608f335b00003c814a05395802f60959a5d00001c802e0800fa314bec0804208002ef04e3cc803e0802cdb0014c0832a0800c9d0b7d4c8150085db5d000074800a03157800200805fc500f208804e05940400d215186800360804a6b000844802ea16eb0009007bab00006080050b012c6c8002046b4000700800b9b006420800c,
  0x3933c002a08051f7000570800202144c0028111ce40050070f540054393d1c000c0326cc004e085f833000040802203930c002608015c5005690804e19487c004c08002a162694c801a1e4448008a0846bc500004c80b80800a13023f0482e408718a50001ac806a05a0d80018100013d0363488006343fa4002402046c0032080175d00b0c080040b1d08008c08006d93e69e0807c08016e1017d78804802a43800420535d40012080188f00e2b08032261764037e08002390093b0812a080393d005d84806808010512748ac800a084974d0001c8801a01a02c0034080963500939c805c2facf400c408003597ef234800c083eaaf000114805608001eb130a98802a0800683002684801c08023ef00bf6480780de4bc019a244a6800a2080310901ccb4809a080089f00dad08038080022d7a94a0800a023f64001808120a9004674805608003c700f7d08294,
  0x800c91002e54802896693c0012037008001a08486850000f480a00802363002cac805097cbbc00060805fa100084880280800fa10c67c8812008029bf0197b8802a0800e870016bc802c080b90300016c80880495fc006608093f70018f080846f92b800b05db30800540800a6119a0c0801e080132d004444802432e3e4002208003df0bd52880360733140090093534f00000c830e0806817002410815008007c92fadf0804008180410002108018084a645000300802a0801d5d089c4c805a08004a904b7f8800808026f5003dd8800a0802c17007ac4802a08001612a558080e45b027800380801e4d0d4218805e02a504041006524c00460802923049c208020080069d0033e080120801d71006e5c800c0801efd0009c48052080003b04ee4080020eb1ec002e08012af01a9a080783d10d0006608004cd1af574806e112c5800d006d30802e2085ecc005c02308c00548912740010,
  0x8001fd092a00804208026cb08a1a4806e083c175000560805a08025f9002294805e080015b080019101a85100240803c01013a58803604efe4006e05132000ea08d737d00007c807813d584006c0801d1b01884480ac0975e400c8080293f0e438c80604d404c01ae08002e70cc300836266fd6c000a0c23b800085c4e08006c02f6c0005a08002c500e36c801c88c8b4002a0800133049200806208533a10002fc80660980300076904c44005c0202c4001c6c507c000c0802e030015cc803228697800520801b4f0048cc821062f8a4000c122d54005a036e28000808002cf5e6348802806b7d800b410000135984408020db2d8000241dae18002208003c708005d500a675000c3204840036157f50001a4632c4005402a44c006a0806caf000cc080081f249004fe0800dd500b6e481ea0800d03022ce0800e056bf40024,
  0xba52400181406840042316480005a0f5f44001cc2cf94002416653c0002080008308001cf041bb90058080564b011658807a08025f700a85c801208086c3000880804006a800008c0811ca5000908803c080042d003bf0802a080993d005764805e080029300e520802008003d14b47e0804608037a301ac34802c120284000408085090095948078080ff650040a480de0800aed14c41880141686e00202054ad401801969d401500841b210000848026080111502e550800c184838002e080027790243c80d20800107094098805a08002cf0466a4800201d1e0001e081b9c00421669a00048c9ac700030b71c30008e08003adaabd4c8014082107300134c80ca0807d7500664882f62f5c9c0112119e6802cc7c6e10005e026a9c00120802c9f0037b0807808006ad99906080384373f0001e5790940024065024007e39c9700058,
  0x804a6b0112388098080023308002dd0443c9003008629470000c88012080189b00160c8018056f44011e0801c8d036528802c258080003408001b716b6a88092067b4c01da0800151015c4082e8081958300049080421c8074002e08000b5080013901a131002c06264801f20819ecb0018bc804e0817a4f001108801c081a2db000180803808001bb050e70803659378c0016d148b800ae3dd364001835135400d239cc7800b407056000f608aec4001a08010030832c0801c3309a8004208552fb0002f4804209858000680800ab5008950801c0807489001488809608006cdbe7d6c800808cb06f0000148120372fa4007c0800fb3013b0c8084a7c814000601ee100072093513100000c8092087e1550000c8801c080016f025770809840da80006c45e498000625d38c007608079d9000570850a08024d90d3fec81e29b1c58005e3efbbc004208005271dbb788032,
  0x1067a800cc0409f0005a083ca5700065c82ee0807f870003e08016080315d05930480309ca85400080b7b74003a0800595010c50800e057afc001cd68a440012027e58002a080047f00387c80180800a610070ec801a08000b50800161074c21001206b1c4001608004c10b13f0801e1ce8dc001208012b50bca90800c0807a7d006f1880cc2f5740009c02122801884d46680150080123106a35881fe0a093401c8159b3c0076084c32b00006080800812943000aa080be7f6fd400360800a4900bf58801408215050001d080100800dab0924f0806e080007107781c800a08000dfabf540802a08000f1080072701115500740802e25005ac480b808012fd19fa04812e0a5248000a02dc54000e0b532800341e852000120800067080011b1152e5009c080d4890064a480e0080dc310008bc80520810c030014a0834222a3f4004e0345c0003e0826f8f0000ec800a080006520dbd0809c,
  0x800d8b00d160800a080949700873c802a080042d00d4e8805a080151f00498c8008083679900076c805454e7ac00040801c8105e974804208005cb0a9080802c08014b701d8b880a0417228018802b1d800520801db300c414807a080a37b000c408028339f3000248973a8005402340000606a02c0015e41eb8c00720800a9300472080226362c400840800b150f32dc802c081e887000194810e08016330d6ee082b814c210002808028970772e0804e080028101f8cc80560801c130011488088080263507ab9880721cbbf40116329bb800c60800649070a4480480eb5ac001c08000e3080063d02187d004813e744000ccbbc74002c0838d6b00041c80ac080599f0039e48032080143b059128800c0802a9d00e7508010336330005a19320c0006023b5000ae07596c00ae0dd62800080e102800b201e15c0002080052f00848085d60819d65001fc48126,
  0x65bb0008c080821f0010788052088cdb50000848008a759c400641116e4006e3618400030442d20001c1ee50803da14de54001c022a0400261f5b30000a084239500021c8018080032900b9ac801a12b67800586bb9980018080074b0078a880060d8a7400542bd1cc000c0ceb2c0060080004304aed4802c358664009c49e97c000c46d83c001ca4af24000208000491586a8808a0801d3f000c94800a41cd0000fc08096fb0050588066080c941000a2c801e0cde00003621ac2c00680804c07001dd48300080207d00eeac807208004c1016d6083600837cab000760800c080099b6735b88052424ac4005c2a0dcc002408a41c0004080044f008bbc80240801ec50041dc80361a431800300800eb9374ef880020801237000cc48022180000d2c7000802a080078d078834803008002230133d48066080048b00d9808050,
  0x8002bd0800761009e7d00680800823002ccc804227cc08009002b8c8003008032cb0006688012d26e9c00048fb5cc0012080a105000528802aa2417c009c14910c009c1b90fc00560465c801240815c190007e0803c0803df30013988050356578032aca3eac00fa080080f00b9408048bce9500006080002922502480500806cfd001e148018080092301987c805e94f6f8005424501000306630f0000e0586b40108d6256c01180316ec00180808f6900050480c8082b0c90006ec807616e5b8004e041364000e7a37b0001c08015c1092298807ab11f3c00120800c9d002800802a0349ac019208002f913a27880c408002a5080049d0177010018088cc0b00003080a814f88000960800d4f0d1e1480442fcc2c001e0800ef9005410805a02470c02e208018a700eab8802a080599901309c803449e54c008c065bac000a,
  0x95cb00034080050b0046f880b00812afd0041c880b208000e3475df481a005644c0012083a25b000340800c95b018004c042270001808001eb01b2a0809009084000fe2a473c000c08040b10006dc80060811225000fa0805e080066505820c8144080144d0186cc82fa08000170a0de8804e087865300005480ba0801cf3000c1880260aa77c002a08079c901a908801808001eb00b5d880480a68880004230490002c4d8ef800960803fd3007b7c80521206d80020218188007e59d9bc000c38381c0022146970017008006fb579c5080460801319000e7c804208001af1161c08074039b380010bba418015809f68801f208169ff0011d482400800c5f0016b4800a088261f000030802408000831932d881ee7f0c94023a0803bc300461880287fc0c8000608005fb030c0c80060804be3001590800e028fc4003c0800509110e34800a1cff080036,
  0x8267490000cc803608000df0d7a48800ca0c6b0001a04fb1400160804681003a50803c08617b10000488002081a20d0008cc8010108dbc00fc080006d5e86e4800612b19000180497400008083010f00019080be08000e3080010f013e0d00080890985000044802208020e3063360805a0808cf3001bb48024286b54002c1218c400a60800c1102f7c080720a68fc02fa080172308b788828808001a503e5c8815008006f70e45b8801a080052930bd64808a0a9850007e08022a30069d480060803139010af88040080038b0510d8803208063410087ec80240803ec504ed34801008002e7009d44801e35eda0000208045ef00288480780800e5900119c8058080b417007ddc8168734c7c00fe0800095080013913da11008808038a70014a08002080017504712c801e08008052c48608012708d0c00125c3a88006a2b36a4013a1165f0022c080035f41401880060804613000d5c80d48ebe14002e08038e1017628802c,
  0x216e40008b4d664001008014b1005b5c802403786c001404a32c00100c8244004e0800025d4f658800c081516d0000f0801e0801df914b4648030080085f4cc1ac807207ea5000920850b0d000044848a08019ed01399882c408000a72f7390807a080030501895c8004118c2c0162028e3001560800281c0a1ac802c0817d4700013c80100818739000474800c355b0c0032588a3000603af510000a0800a7f2e99d4801a08000df466258806c619150001e34b57400120df7f00054080025100c5d8805a080008908003370327a5004c15912c005c0801bd70043f4801e08001c90a8968800a04548c00120800527014eb08026583d5c00249ec51c006a0a3bd8002c0800745005470807e08004eb003b9c801c0804445010ac480ce0801693013700872008332fb0001c080b404da280060044fa8002e08023d50056f480b608016450b2a30800c080043f0115d88022,
  0x4f224003e080048b0189408018afe350001602c754003e0802c810901e880700802329043bd8810414ea8002225d695c0388030dec00440860e4001c080020916b9e48072080346301ab388014080b051005b608018080b0cb001790800a0b6bbc005aa482a800cc08032f9002550800c08029ed01a988801e0800c0700879c809208001cf007fa8804e0d38a4002e069060002cbafa78009a0808ab3004adc80440dfc3c003c0808ee700c1ac800c169de4000a9a861800840806c310047a08050080121d0a510080040809715000c18800c3e86e0000e03c0ec00220aae80013a081dd5f00109485e81f094c015401d364012256e430004e081088b00348480300803ab7000b2c8004045ef4001408029690491bc802e1091b800360446f400e002e76c002a08062fb004718800c08031090037308010080510d0185d08006,
  0xa4db600012080013d018d1c80160800259016e30806c085ae80032080015d02303c800a08002e711f1c0802c080078d907d78801e0800a1f0524248010080416b0006cc807a0a12923000008801002cb38021c08043b5026f40806e308864002208071c3000a208096080015b00fe7c80303485dc00d20807bfd001d10800e01fe34004e2a33b8002e080568f00a59c808c8bd38401420814473000b4083a4084db8b00006880064887a400180801c13000eb4802a1b3fe8000408002c500a9e0801e020fdc006e0801a7b001d4880100802a010beb78801e08005cf02fa24801404786c00d0086fd3f0001448014080020900a3c481920b1da25000008832e23f43c004a03c0680010129b5800180800fb5004608801e0800da30c855c8008080061189ffe480780ce20c0004080b74700aa0480680806ef3000bfc807c08013670019ec80600800ec30bddec800e07f4f000a805b7200052,
  0x8035bf01146c802c08202d50000ec801202b0e8003404d1000012080015d02d92480300800e590017dc80360800a7b5b9a70802066b35000400800f6b1213b0802a42b814008c13f0240036080155f11b6588004080b989000e70801802c1c0008c56a0980114080013301e400802e08005d1003ec4806cc8becc018e083af370000508270087d9003a00a5390006630f564007211c9a000960812dcf0036b4818001f1dc00245e8dd4000208073bd0014c8800a090b640002080038b6dec10801e0804aef00d334802a0c64c0005446c898001e0805dd7015c8c8072a609480118704058008c618610003408000ef0525188038102548003c08076c30037a0801805f9f0000a42678c002617069000521983e4007808001df080042d00f41500fe080049d00de408420d7360000b202d9e400b40800757006c9c80aa,
  0x1fa27c0012080002b080007f067b390004738c90001e0800e87006abc8014184fb4005a0b5c7800780f945800300813c01002a9880240806c7d000260804c08020fb02ca48801a0808b0d00026c800a08000e502ee0080320454340028080038f0074f4803008021b500d974806608001b708001cd0dff21000c08012471b18d8800c03d2f0006c125e980024082c5e1000150800c01c6380066cfc69c003c0e682c002a02b6e000d229d5dc004e080a8370002a0808c29e5f8006c04231000760800815035544808c2e63f400040746f4001213ac400054081929d0021a88078059598004e05754c004e283a7000300800517011bb0802a080f0bb0017ac80e47f33bc0018071de40066080016176b9788152080ba6500014c84200683140072080027701d27080582000003bf7c00c37a239f74004e080377f0023b0804008040b10008108006,
  0x19740c022208001670423188002080a85f007e04806c0500a4000a0366a8005c08024790067c0804e08014e3002f24800c080398b057a1c80720800bb90069388022b7f24c001a08044450009d08078457340002e0813adb00012c802c08019a90015348010080026906a11c806c08015f701580480425f4270001a08031190056cc802a0a0df8000ac487ec038c7179c400d00801cf30037a4831808b4a7500003c8072083148000e080001f07f1e480461f99800002080082701686480a008d8b4100003c8050170bc4001c0800257006534809c080024b015e348014097204005403007c005402488c002a080143301fa208012080184d08842c800645abd0001608003cb02e3ec80185f2104002c351c7400be08005ab003600805a1210bc00fc08005cf2612048020bf4d3c004e0b0158001208040eb004424850a0800c2f096a4083181207f0002a,
  0x87a05900004c800a0800b5700b118835610513c0034547df40044080010100fdc4801002463c000629ebf0006008141b90011d08012080673101986c8108086782900002480a216bfd8001e08051a700039c8006080009d328c508020cad03000160800e9b00555c80a40816e410000c4802e337ce000e60800a9f00415c80044d739c002a08007270031388054086490002c2a920800460e8a34000e08001f3009310801c03cd98001873e198006ed104ec00dc08111e9001f5c806eb5cfd8001c08021c101fb008032080e2cd001174800602e01000100800d2b061bf080244c46b800480219180060080026902f9e8807403cc7000280807f13001da0800e081699900010c801001ff1400060a97b8007a08041f903cb74801c08007730057e480f812ed04016c080ac4f002cdc846a1c487000ee08002cf313fbc806e08199270011088016,
  0x81a5430000b480089227a4000453d6fc00020800905004508801208009590275cc81140283cc0078088b29100004c80243309f4000a0800c6d6fd2f0803602ab64000608003fb00d12880cc0806e890004808006082ec310007ec801e0802273051e5880067c671c000e09d6d0001c080033d0c33a880024b07ac00104bce7c001808007c300500480120be0e0006045b7600006048aa4009677872800800802f5706050883546a36c0008203af440006080074b01707080360800b65008574803c038de4004a0219c8052e0800af101276c809c080b1b9007fe4801210208000340801fbb00ddb8800208095270005bc803aa48da000660412ec0020081079900104c800403cf0c001408017f307577c805e0807969000b88803202593c001c06741c006608000f16774c080080804ecd00d070809a0801e0b00c39c804a275168010e,
  0x8026c9011b08802a080535d011a6c80180822d0f0000fc804a081f93d0003b08048781900000406a3c80026080109302c7dc804208f338001849e0c8001c5e59c0000c080020b007cf8809e5f495c001ea47c70004e080031d00638c8006053e8800a651c4bc008a08029e305c1a8827c08013ff1be3d0801e9ee3bc00422267d00066081fc4f00077480ce0843e8500024880040801df905670081ac05d72800120f5eb4007c080283f00f354806e08008f50150708328c892e0000e08011d7002d7c801e0801f9703e0488006083a1cf0000648018080194513d2ac801c080015100cbc480022ce310001e0b8e64002803d01400720802e37018a20801a02aaf4001c1edcd4009e080013300d3b8801817fe880012b57f6c031c089cb630000cc81be0800b5d004a90803a080167508a84c8084080541100d47c80720801efd0016b0803c0800ed1005e98802a,
  0x1ca340004e080170f27459c800608000a308003470d0a2900621a849c003a066120008c083d380028088e86700007880020ad6e4003c084ca410000a480840b05e400240803fcd0328fc8066080050b026c6080a6372b04002a08003130a1f40805404e1f8001a02ed2400301479ac00361c3d78000c080d1d50005808036090dcc016834e65c006608018d100426881ec224d200550080f835002a008020090c9d3000040803a080183500294c806601d580001e0807225001584804a08024fb01249080042e3c0800202847f8001c2b66b000062750f4002a0805045035610807208103e100023480380909c6f000014805e0df740000e61af2c01ea0804d3302a93080f20800b7b05b52c801877a7ac0042083e335000398807002a318003c08001b127972080f00315000080080020b0d16008540080060d016b80811e08023510da73c804e,
  0x8bba6f00001c800a0800b6f0807c0803808008c3019cd080042f8788001a080089f00eac480280d08cc00840800223049644806e0899ef90000e080ba1c022c0018080fabb0006ac80102d513c00180f8ed400140823bcd0002fc8028bb7ae4007e0af45800861ec49c01b6080010f99bd8080b208170410002dc800e0800bcb04270084e00810229000140801208001c108002c501dc4500880801d9f13aea4808a1e2808001e0e451c0008200c9c001c081b9fd0000cc803c08002a102d8dc8018021b640012a8aea800a20863a990001148026082c3830007a88004080014b5362b0800608003ad023d0c80bc0f93dc007c08000c706dfbc801a08004bd0337a0803c080051504890880100802be70042a8802c74d0500028080092300dce08002025d14002803429c005a03040800300806e0300064880983ae0f801ea0800d3d0be014826a100004904fc208372115224001e,
  0x84e8f30002a480b869e2140066080099b5131c88086080112717551c800695fba000707cc980010a0800fd90037fc80160800f470021c0802c07e118001808001073e74d8806a080092502957480920800281023b4080ac042678038609a994004008063c50002f4800c0bf5a4008a08009e31f6dd08048080038b3c9ba081f808007e11cd790800e0803139008054800c08004690a1c0c80123da858000608001a501fe2c8130087eed100006c81a018a4cc00060a00a0000a0802335023fdc805408000ef6fb1cc801e080116900154880740aec4001c601b2ac000808075f500f56c8012080024b079180800a6100440008080005904567c802a080036d080059900b019000c92b090006408008210321488012080166d0187a4803e08013930021b8805821982800aa03659c06042a4af4000806d2dc001802158c00460801525021a5080120800239358e3c8110080485501c67c800c,
  0x827c0700051480720809bcb000a4884e008017f300f8f880ac4efff0000608012af02aef4803e08046a90019e8801008328d5000468801a072f44003a2952600014ce27a80028080059379a08880260811bfd003fac800abc41980044a93cc00004b73078015e0639bc0052080022d0870d881440800fad002010804208002512b45d4818e50c0b000fc4bf6c8005408006d302c6b0800c121678030408005ad04389081826a67bc002e080413b000750805008021590bfa70802e0842a970000b4803e0801a1701b598801c080051b01f4a0808c08921a700002880b8080036d028cc882c0063aa8000a0800a93011b8c801a0800e17158d10805808000fb023ee080a802067000140ef8a8000a3f11dc00904da144002408001910921e4801e0840d950000f080025fc81c006a080238f00091880a23de74400b60800e090135e8822e08dcaa100001480a0036204002c,
  0x801c8b0186e480320804b8502bc708022080033b312da4801a080b30900035880426445c4000408c97c0042080071303031880d401e8000024268bb800900807d090002d8803493fe1000325ac7fc004228a938007c1ee6d0004408000351c7678801008000e906181880fe130e0400600800ed105cf8480460806fbf0016e0800208016f7020c74800430408c00060803f5f003f488018052cc8006e2665f401f81e45bc00a20859a230000c885d009c050d000008801001d20800380800043080044f0f1019000a0800f67001f2c80188631240018067e84007aaa7530000abd0aec002a07bdf8003008001d37952e88002082ce0f000194801c034d64003c0800089d5d98c80120800f951b3ab0812808003970099808088819930003e080013d01be8480460817cf3000d3880780815c73000648814a08006a303f7bc80260800f43005398800c171080008a,
  0x802a73026960809608009854bd32482880800fa1224a74801228f3c0002a1181fc001008992470000248014022184003408000a301e744801256ab8800720862df5000084808a08000430800083037e61007809cbd0004806a7a000746a82c8027656bb2c0060035a4c013208002f92b3978819808040b100072880043307b0003008029110937b0804805c8800066080008b069fe4805a0800e59021900801485ad580010a37988003245bf3c00660357b80070037d5800b408013eb127a4081b6043bb400560a3827100000880060803b1b00091c807c0818cfb0004bc803c080022d04a42480060802b4b0406e0805408008bf6ec748803c2d1080001808015d70020708060cc471000020801ead06e26c816813ae34004808002230096a4813c08095f900851483d80802263045ec480ce080d58b0029f880060815ae10001c48024080024b0080fc801c08010930a518c8024,
  0x80d91b0001bc845208002f95c2c00806a080055d108354804227d2d801021703340180080477d0019a481d6082445d000298800c0d87a00006083aef10001cc804008003fd110a9c801a0804eb3001d60803c9305f800180a22dbd00000880184c0808001008020e3000738801811ac48001e080013d6db35480e005a88c007608002810101d081a40802291001608818e0800277006994802ebe5bd000805b61f000125fddf4004e083ce21000070802a08082bd0003d481540b8164017c61100c00040800f472ff0048012044010003c0ff46800802780f80096bc9abc00280814bf1002904811a0800a631595b880324393ac001604f398003808db42b000028800c2f55100046928b6c00262fa2d8004808063eb00137885da08012791c2a8c800e0800a131457c8801c080a55300054080060803d7b007c8c80780ec994003608080410002e8805c,
  0x800b9301b1f8804a080045d1c16bc83040987b400680976840040080733d000204800807dcbc0012504a1800101f2b280044080bf87005e00801c06394800260805b01004db480526ba19800323e6f5c00160800af10014e8801408016750016a0801c0800a1f00a848805a81e73c005a08000c5a6248080e0baf440007242901c008e0713400080084c4cf000040800c118e3800225b356c05fa080011504c8f08014084278004e985ad4000a1b3ee8006e082c1fb00010c802a01f148004c08018e50377d080200802ce90005b080124cbfbc00340a2f9c001e08035810011e8801a0858f2d0000c480040818ded0006b4803e045ef00166080031308003f101311d000c0801c27004fa480380808edb0028dc800c1c08dc000a02253000240282480002080017f030994800a08001a509afb080260803e230154c4807e08020e7004af881a2,
  0x80821f0074d0800219b3ec001e5bde700018080fa0d0025a0802ed7c10c00b605126800b20801f9d035a0c805a080109311d3c0800c08005cf0c4b78802aaced4400141212440030080b50f0002748052b33478021208001511adbec8136060eb80014080049302569080182fb6c0000408cf2c300004880a80803b59003318800c603630001e02a5040030dd4dd4004865e6440282080006b97e120822a067b7c001606ebe0008c080e327000118806c080157f058010802267064400260800b65002120803a08002e37f04dc806816ce0400847efd94003a08012fd001260801e04695c0008081082f000cbc801c088cfed000024805a080045d00484880fe10cd84003a0d54080026057104002a08113ab00066881c0080006708000e304f96900cc080036d5062808030695fa00002105d6c015c2ff95400a2133a20022c,
  0x52d82c00180a5c8bb00000c804407b41c008e0800dbd002988819a18d8d4002a01b950001c0801f5102a6a88032080098f01abac803a081eb2f000b40803c080029364a02880183415f8001a080015b0f3ebc804808041bf00380c815608001e77476b880f4080f3d10009c08068080003b080033b1d5c7100c00800223bcf9b08006b9288c015c080149f0149448360080087101945480520801ec5000a08804201b60c001e0b5c98002a026784002408042c50008948018080074503326480da0800425009178808e0800a3d081bf4800c08008c3038a9c801e080146b15ef58803c0231600008485fb0014808010a506bd00800c0802737024a98801a0c87c40036082f2ed00050881a20800af300a3d48086080011b0286288028560f580018080014b080026b061159001a0812037000a0480367344c801a8aad3d8045e080097704bc9480460e4840006808017cb0536f0802205d06c00ea080020901b9788024,
  0x4d3340008080682d000fdc8012080280d0017f88088080f233000498803063c708006e081451b0010ac801c0800c11001a04800e02f0680094080029308004a300ba3101d62eb68c0034a583dc017008123370007b4835a0634e802e608061e1015b4c805606f2500006207cdc001caf2a140026080014b03926080040824c3d000228805408002a10d1fd0801e0806f530018fc80c00de6fc0044086929500016c802a0806f0d013358801c08124750007e08006149724006e0a4458003a0800fa71495bc8084080d217000f54804aa32f88003c22cb5000dc081816d0002288032bfcf3c02da08002233d2ae0801408255430005f8808e08000a70201fc8084081badb000dbc8062028730050808005a705f40080f2080001f0800577077a7500400805d79008d24801401c1cc00120801543002b30802e04505400142d991400160800aed00852080504800002c32260c0cc08016bd000f88805e,
  0x804c7f002240800c0800407324ff8803c080188f19e11080220801cb70037d4800e0c61900006080094f07da1c802e03517800185108280090170fb80042062fc40060084573d00006c804e2e9f9801a00800fa3016768800437377000b692e18c0102080049d0260008214043938001e0802c7700a9d48014084df400960803f6500f6f880f0080275500c538812a1135d40020082d81d0006ec802eb9c328000e080b70d000de480120558c800a6ac983c000c08a534006208010bb059b7080ac080018503004880a20893c401160800047080008b076b39011892b008002608035810017b480ca08136130036d8803e04c0e401b40809d5b00023480181edb0c016a117c10031c0800dc93b1d98800e58f984002e0821bcf0001e0802008009770e5ee0803c2c5838001214ce0400641120740054080a373000bac809c080065b0f88a48048,
  0x4d94e4008a08008dd0849a880301560a8002a080149f007b3c802030b3d4002209336000a2080038f08003d100d32d002c08004450ab64c806401efcc003c0d206c00260801acf02c098801c08000c7015540801287fbac0056053bd0000a080582d00090c802c03d90c009a0f2610000608b782d00006c800e0803ff10005a8800a0805a2902ef748030080abd70009248002199a30004c1492380132d8b60400245b74e4001e9cced0002a4bb0c400de082bbe5000060808a02b11c004e6900f0000e080935500118c806002e66c009408018eb1a4b4c802a3810a8008009f8e95000008823404e8b0001c080010f0ff8e8809e0800bf509668c800617605000223eb4f4052208015b5000be8800c080020b1e29708062080a8b5008e84800c080045500fa4c80900807169001d54802a08000250800265074cc1003a0807efb000d8c807e1d6df00008,
  0x8b7f0100001480160800fd10129188386196cf4001808613f300004c80160f6630002008157970002f08096080095f00443c80240805b67020ce4804608011630011108002080016f032d5c80160c174001a40802b690afc388062078e9c00cc08010c90016b481ae08047bf000540802c3b1d7800a6080118100270c80ce08000a3080019108d4010256080187f014b74800604d2c80012080368b0008f4805609c88c5000008802208df39700006c800801adec001e08096e500ec6880460800de7123c0c8036080007108001a5027c3100360800481418f74801e3798d800b4080715901b420803c08002c50066188068080327b00140880240274f0010808007cd003dc0802401d278004c0804d510134a0801408009a32ddec8801c084600001e08017f300582c805a0802c17001a70815e12adbc03180805315000554803a08030cb016110807401da6800400951ded000018805c08bcbc70000b083060a05a4004686fb980006,
  0x4b7a1c000c0803f3d05bf5c8390080261500123c81040801537012c448036091ee0000a08024fb003b64807a0bef78001c0800c950505e0800ed87984003c01e5bc0046080034705a900803808085cd00715080362acbbc003c080d50b001ec4809608000e308000ef01be8100164982940182daf6b00082090495700003c80080819f6d000b74811e08002bd16c800801e0859339000084803208000612046a080040800b1100193880321b238c01600801c810084e4805a080064d5e7b808020733cc002fe2efe2400cc370bfc00020804e9502ff6880403228a8004a0807e01001084804205bcd0001008003b3538bf080e60897a29000044840026e23c007a08012712a5d50802a0465ec001208027af00b888800c0802dd30060a08016080040f3cdbe4805a08407870000c080060801a21008a84801eae00d800b4080206501bd5080200800407083e10800c19f9b8007e0646cc003c,
  0x8010c10a663880960802897004d7c802602107000780738200018cbd490006c41139800120804205017e94805aaa564000460b82cc038408021950c28bc804401cccc002e027f78005a0805347025d7c803808085870001cc80760800a9331e9788066c087e4000e19c6f0005a0800655077f14803c0805deb00836c809a01ef30000e08493e700005c80420808fe1006730806408004c14b982880200804ded0004888036080012503373c81e0033aac004208007b50112d8825003ab78000801f3d8001c180000736903080480811939004560804808000d322f9b0802ab5f5fc00b008021130278e4804e0800dfd2bab4080d608575950000cc8200080386f001274805a0279a000be0fd5240050080003d5151ac8004080234500066c80505ffa1c002e0b6340014408000bf080037705161900321b622c005e1192680014080648500025080640800463150ac8804e,
  0x80032b00816880a008016f9107ec8801e08075bb000324800c1694ac00140b320c00220800d1361f638800c3158d000261bbb3c00c001f414000a08001c908002d703cff1002a1a406c00a87a772c0032080022d015ba881200ebc2800c40800a3d4d7f00800e7ef3f4001e0892c65000068807e08001c902a1e4821c036aac002e06c6d800ae080095502661c8012131088003e080491f00889481ea098928018c081da670000f082640803001078738804401b760001c578da80006031d640026081d4170003b0802a0800043045994800608001eb02a670803c080089b06c638802a0319c40028b495340038080d1870008a4800a0659d0002a1c8e64000e080cd57000ce080040277f8007a0801eef12cf148012080191500efc0801e080094d001dd4800aab8e50002008023350fdd90817e080047f27633c801402923c006ab1247803d8,
  0x813ed300037c80101000083040b0c804a3a0c40000a08000f108004fd014fc5003608005ab016740803c0801253000c7880060800223018b04809611df9000542c27b8002608002d71437dc80e808001153eeb9c82760806b57001560842c080021d008a48827e080276b0006148006080055d018f808042177014000c08cb4d100002c8016067f68000e90b0e4001e8ddb2000c003142000040800017080001d11635900360801b230bba3480480800a8500bff48012080089f00d968800c16cce0000e0c3ea40042080251903d900801eb94934002808000c70754a4800c0852499000234809c080fd31002d0c802c88bd94002a044438002e08101c9002cc4801e0800aab03ba60820008028f705e3a08070080337900bd00801a251b4c00c608005db0223c080ba322f540024a7731c010c08490ab00005480d208005bf029e0880aa7b7ffc017e20aaf8002a23f5d4003c0803fe9041fc483f2,
  0x80295d00c3248026a83560002e0ac71c00ce6e6b88009a080048b84702c807a0808021006b80835a08147a10000c480f408656b100008480501000095151f848010084afe300009c800c08f759700003c80320801bd902136880460a44fc00180800a57270444809608001610b40c0800e5579b4003c083f6a70000bc803608022630019c0803402a498003c8d8220005a01ec54003008079ab001e9c80080d05ac00160516f0004208000a3248a84801e0801307006f30800203cc1c000a18000058e5e28c0688690780022b1aac400060803c4302b2d8801408023bf00cc708004265788001808004bd0a3d88808c080094d0fc7a0801c0887d6f000078834a08e384053408005d1323fec80184507ac000a08007277c4238802a03708c0032356a100034080e80700349880140805527001060800a01ba5c003ea234f00064148758003808006c50247e88012,
  0x1acbc0042024fd001300800f0b01731080600822625000150818016e93001c8a656c0013ac66c640028080038f00600c803205c0480024176230009a4ab67400260241d000ac47f2c80012100af4002001ba34003a393d20000201cb04005203e568002c0804e2b0002e0805ece013c00120800029080003505f641006208000f102516c803408020fb00e0c4829c0210f4060008001b100b97480d840a77c005a08078250003e880160efa54000208012471a9278803a081f7d50000cc80600300cc000e0800ae571b078801008109930007688018087f5fb000048800803fdb800580a681800320807a2301899480100870b3b000024800825228c001c0800cf10b66ac800e08021dd01ca8080284d295000301fbab00186b82b04004e080001f597e28808c076b10008208008ad314d548084a158cc000c,
  0x800df3379854804408009430025f48010080128f0503dc802c259f340064080010f04df4c801401b214031808008dd004624805402d4b4008408427df0001f4805206bb800038081fcd50000b080460364ec00064aede8006c02f82000b04fbc400016aa427c0102c3da1000841551a8001201b9b400200801b73001874801209908000900818095000620820808003290165f083444b23180066080007f01ca0c805877ebcc000e08002090a99f0811e07ce3c0006225c7800686f54e80070023a78007a08018770f474480760802eb10028c88012089ca0d00002480742e9684008a09a8980046462eac003201b51800ba08020ff000cd480a6080562f000c78801a0803ca7051464801e080026b0507588018b1be78003039df180010080013d0efd4880a208055b101908c803c080040f0c9cfc800e029c90004e,
  0x1d975000361a68840012074bc002bc08008e9006df88066080038b58f44c821812c0140072083b58500012880460831faf00009c8044080d8a100343c807e0b2cb0900000880780a85c6d000008803464488000301e21600054038b68003008000e32858e880300805e5701cf68803808000e508004c1010ef9005a079a14037808e45c025e04c7a800ca0829b930000b4802c0807577000bec809c0812eb100080c800c0806d3100c41c8042082ae210005d8801808003a1809cf880284d0e0800780800cb32551f8800614000400b602b0c0011208000b30b1c0c804e0805e31002e8080126e265c003c080c137002274800e0800b2316c34880600800209041438812a0b5ca400cc02bd9400022aa1f8003a080007f07c4c480028ef0a000282fc730041a0800301085efc82120cbc380024080a4ed000190803c368f08000408001a300c8d080140802383001528800a,
  0x801de102a778803c08e6b4300002080284d4cf0005603a2c400420841ef90000a080120806b9f01e91c80606655b4001082e36c00980817fdd0017b481600800d5501527c8030080176302361c816e080002b08000fb06231100980803a2b002f8080361c5f8c006408049df0009fc803608016c3005220802c0800b931941b880826c0d740024080013933837c80380826e4009c0800f5b0232e4801eab2ae8002207f9bc0086080a44d0010d8810e02776401f0080a80b00311484140804b6d006b0480c0080004308001cf12ae6d00180800ffd2c6f94800e08087cb000628808e0801f01017b748014080010d7411ac80ae0800aed122f6880060828ca900026c80160801a510096c08030428a60001e059394000221b360000cd272280006080368b000514803c05b054001e3c1b08016c080143b132330803808002a50188808034b0d6a801520818293000dac801c08025310006e48060080689f0002348056,
  0x800d3f0014208022081942f0001ec807408002a5871f64800408144770000fc800e08333c50000708012162d9400a808085db00f1ac8106081c80500069081d00a51bc100001080280800dff56dc60864808116ad00051080440801b9d0cdc58801e6450dc003c0374ec002a08069d3004f0080100800b6f24b0a0802c5eacc8005208014e300138c8014080b40d002804800a0f7ed800a84a4288004e77d2c400660d5030001e08027a700f41480380b913c1000004802e083ffa30002b8809e1cc48c00e235a3d8021e080015d1394bc80120b22eaf00000880f007f2b8001071d7f800240800047835a408438080110502733081b6080110b00432c803e0568d8008a11072c00045e4d24000c2288940036080cf8900085880560800a9f018514804c0eb5b400320800515004ba08030086badd00004080160800295031b3c801208000a708000e3019e91002c080049d00bc08802a04f6f40036,
  0x802185000af88044080496900604080700769e0005a08117ad00408c800c1230e402cc080281f000d0c823808014cb09eea4831a0800a670015e880060800d03009a9480165d2be0003c1cccf8000c08002231a1a508014088f7e500008880100800815b960e8801408cb5ff000020807808003fb004f9080c0080170f0505f08040080a0bd000db08012029fac005608071c9000e20802a0800dcd106b348016080153d03d1a0802008000a322396080580800c0b84eaf0800c080031d031908808046d0f8002a08086390018048030080474b00ca348166080020903e058823a0335f4014408006bb00c03c81bc08170ab0009cc81e00802ec100051c8126083afc1000198803808107290002c8800408018d7000a2080081921700018084b70f0003a08078735430001c0800337095928801a0800f7f0dae34800c081bdf100166c80180817ed9001594800a1155d80044080ef1b0004a0802408025cd0008a8804608045130044f48002080141b0149388054,
  0x80d5f5004f2c80320800cfb0f7250806409d82a900001881fa08004d50054c4807005a2c4001e85c218000c080011b023ee081b87f03d00196716b8c0026084e76700015881180800a7500286881dc08046c9006a30800a5861ac000640b2d00008bea3e00046041c64003c080281b00117c8002c1e4b8001c0811a4f001f2080ae05e74c01041332ac004e16a26000222f895c002c0e7c0400420861681000040800a064af4000e051af000400800463a13af080c008006471cdbb0812808001eb012ac0801e34e34c00a80803b21000a3481da08004cd010100841a0800a5714832480a6080425302ce80801e2d8c04002c079c6c001608042dd0579c08026d6d35c008e024c1800540229b000c8190760002e080064d03d1f480060802bfd019848800214f0cc0012080877f000910803a0eb41c00a26303a80048,
  0x1a360004608002bd00990c80f88c3114002208001cf080045d017fa100320746a401fc08002870816b480de0802add08cb988080081d5db0000c880540832b2d0003e08088081f07f0011d080080800d2b004640802808f97330000308014080103904ce98802a0803cdf04897c80469e077800200808ee70002d8801204f6b4004e0810d0f000728820a08098fb00157c823e073ea80008080219700eb188006184ea4004008005810dd99480060800c310119108086085bf9100002c803a080018d025cb08054080024b080025903dcc9000e2f59ac02760802b9900448081b0080189b001360807608003370053f480ba0808587011f40801a852b2c000a080267b001068802a1f8e1c0044081028f003aac803a08001a319c7e8800c0800a671b45908044d73bb8014208018ad1e9dbc80fc04fbe4005c01a38400360803463002ac880660777a4005e080296f012ea080fe0841e8100004c814208289190005a0801826db70001e,
  0x306fc000208002b30b5640801208001c100d24c800a080820900d668800808003f500e038800a0dd25c000e0812ed10002988004027b40003c08071870006788084080075104254080020ab58401b608cff000b242402c019a08000e30173d881d2029d540068080cf650002d4802208006a3594780800602400c00060be7b800320800727002f548094a3f134024e0807b3500254081483e391000441199a8006a08026d500dd64801e0813447001b4880420df9bc000e16bc68003c1a9e00001c08011a1006768805c080299b0011f080180802eb1003fa080420803659025ed480400d6e6c01b0080057700e31c804e0870c99000060810408006230831988162741f8c011e83afd8002008001cf16b0e8813608003df0418d480de08006f7026cd0804208006c5003834812c0318fc012608003a10bb9f8808c01c130000c080202707ae58804273adac005a,
  0x8002d702e9988030080009d75d3f8804430a430001806bd2000780802afb0006d0802e01e30c00200801c2b19162c80285457b4006208041ef05398080b8aee2b000ba091f1402d00800d0300a3d480500804b65009e5c80120801ec7022018801e08000ad08003b30622c500660806187003430801c7b75d8003c093d80005a080028102eb54801a330a8800300848a800240514d0001803fa4000300809a0f00d52080164c33a400600800cf70025ec800208067e5002710808a4d591c01ccd7ced4011a1d0010001408007570e526880e80815ee90014e882d808006a16815c8801608009e303e2a480ec0800bfb1842448006225298003608002dd058d8c80420804a1d004658802208016b527fbac80b4080004f08001cf39348d003c08018c70045cc80420bc04000069897fc006e4134f800a80800e1d1433d8803488392001e8033bb001c2080a5e300040c8004,
  0x1542fc000608014bd0bfd78801a0800f4f35f4dc801e08003730097788024084b20003c7360b8001e1bb76400c0080193302d2b4810215182801b00800d8500a048802808003551b3378800cadbc20006208027950009a4805a0598e80148080068300caf8800e8bd6bc000a18b1d8003623d7d400b4315744006e0864c8005e0807e0500705c803c080013d02b89c806e305ee801500b082802d0d0a438005eb75d3c00300b2764003608687890001208032080114702857c80d8598864019e0809203001f7080e208000252c129480a80822ae100024c8018086dacb00006c802a080006d080009704849900507ac4f8000a2d402c006c0932f2500000c80c86cc56c006a0f6d680002080033d0053d480461b3e88002c1f4560004c09c01800c8080042501cf48804008a79b7000018834e0803f4101197c805401e57c001e,
  0x8148790003b4805425e0e4010a080d3eb0015a08096080019147cbfc8016c1a1d8003e0876440016028860007408003fd10d7688174296bd0015c6025e8011a08011d1011e348082080043f0c9660800c08006a3003a68803c0800a572c90d0801808003fbbfdc60801e2d43d400240800ac10090e4807e08032a700bd608206080d1d70026cc8066087ac4d000118800a08003777b620483360cb718008a080185502fdb4800e20ad88009a502e2400180520d4000c0800f0b00ae54801e080803f0007e0800e0273ec007e020a28008a081365b00088c805ac84980008a0367040034080010739753c8044650b1c0040080195b002acc8044025ccc00941533e4013e10000431b1290819408091450033588028080793900037880a80d6038021c08012bf1e82508392081c1450002148046081819d0002a08060080028d015720801e1590b4005096175c0070,
  0x821713000eb480642648ac036808016391bb0fc803045f424002808000bfa7f67c801e080c3710078d8800c1a6df00002080550700cc5c80100808bf700023480920866a730000888252081fb3d00011c80cc081116700014c829a08002dd010408800c0801f4b019960802802a3f0000e08001f70eb18480a6d97088002a08015112c8b24800651748800061000025576e7c801808001eb01dae4802a03bbc8005401b09000320814fe700013481c205a9f801ea1c611c006c08000c14878cc803e405d40001c1e88c8000608000a708000f1051a15000208068170011a88052549e4c002a081589f000180804e0638f4001e080c6b90001c8801a0f576400ca0497a00030103c80001a08072cb01054c802e08000dfc160b0806c0262f8000c08000ef604500804408459a3000058804808109e70002f88138082082500087881140807dbd00323080780829bcd0006a08040080fc4f0007e08042,
  0x1709c4001e9867c0001acd41a402c8094e6c03d8081c6a300072c803c08529c10001ec8012080878f0065108084080048b08006170049390078c770e8001a0da50c012a8432700098081249700118080960801a690095748064080034707fb0c803e080a1ed000bf0804c08018f5050b98801407f8b000780803b5f0572208018080079d002650800c048ef8001e033a840022134238005c08198f50000a0804e082f19b00032c805408037f3001ef48106081374b0008108014875008001c08068450041d0826c0800a7f0eda2880a80d928802acb0e01000240825fc900020880460800301ac04f4805a29c1d8000e3b17b4003a0800907008658802608bde0f000014802808005f3374664805a0805d7900aa2880c8080277302ff088234b84d50000a08033b903b28c800608001bb00a9b0800e83fb54001cd6e0e4003c080042d0e2614804208009f7014a608042d0c5e40068,
  0x80094f130e74806408011453cae84801a080050b01b19083761a5374002c08058c7002f8484fe082575d00011080940800a9f6c22f88048080089f0033a8804e080010f08001f70821f500144d3d34005a2e0720000408a86ef000018801aa19744002a0805563011bf0801e080c86b0082f4802e1bc2280074cc5530001001ac700012081019f000324800c060b1c0002021a30003c080008b01b06880a8cc12580076080092313abd48060054fb40128080076102ad64800402f43c00720de0c000487930b0040401b18802dc0d4210017402504800340f46e00036080143300150c8006081187f000228801e020c7c00140802627049364805408321830002548054080661d001684800a080312707ed2080304acb800012080015b09594c804a0809c8000a080d76b00759c803e0ace6f90000088064daef5000e6d73ac4003c916ba40058,
  0x4acb3c0024d426c400300800a630c0df4802e34e990002408008e1028ba8800609156eb00003c803601f7100056080552b000e9c805a080044f01b1708118086c40001e083cf670001a4803e080030169977880340805d410004e080ec030548007210f4d40012038740004602d45c00420801777004110802008000e9080024b04d53100580329400048080cd25000a50800801b0e000362e50c400d80800e9b01e4648018217b34008208058f1022410839608009ad00549c83b40faf4400140819d270001c48018080811d003ecc805208011d71731c080360820047000e7c80060800db7007848806001b0a8000ca8f2d0001e0802fab000f0c801ab8108000820800557023544802c21e02c000a1221f0008c0802195001f588066080059f0800751003ab5008a08002f500ca7880482a8f18000a0863a0700015c800805633c006c0800355026f0c807608007db006a2080aa,
  0x803fcd0091688006080011901b90c8042081057f000438803c0805323000a50800808000ef013a0080240c23d800422556d400180801a87001984802202b140000c08038b701795880200800fbb005ff8800a79554c002a080000b080001317a001000e09cbd7900001c807008000653c1eb4800c1016940008080074b05c6d4803c0806f1f00512c80580800ac102076c8020080274d00169480720804df900079080c4245a18030208003fd010cac83f608001f31039888094080157f000d5080fc022728007803a8780036503334000eba5780004e52207400040800fa329448c802c0812cf1000db480064b5d08011e0803d330008ac800877b3dc001608000df0800101019501000208c674001c082b8b90001a4801208240190008a080e6080363701cff48048082a72b0000dc808a0cccd000220804ad50138548492080024b08002cf00cf490224082910500028080903979a0001e08019ab058544803608003a102234880d2,
  0x8000c708002390167d1001ece7d5c00622e17b0002a0800067080007f085ef500420715d8000a0804f8500165c806008005c9016c44809e1bf2a8001c0803367000690802c08002dd00cb18801e080050900a634800a0806e77014a1880f07cb6d8006008002d70830b8806c0801459004890811a08005817f72a487c81c00bc001e0351f0005a5ac4bc0026080554f02585080180800287068a20801248997c000c0afa5c00540801115008edc8046406ef0002409b598006808275230003c880060802fa50009ac801822e40c00060800f47016430806a0444e400309374f400020800241025aa8801c0800fd1078ea0804ac348ec0006080d4e30022408042104764006a01e8e8006e0803a0302b87c8012428fc8002a79ee240070080480b0006248062cfa490013e04c834050e089fe801e208dfc67000034819e085a409000238804c080010d13d3408054,
  0x8a8b4c002e3f43680036080036d080091d004c7500027c850802ac080017f13d45080280800c3104ed20807408c9d3100002880040783f00018093cc0001815c090001a01e79c002a601cd80084080061100f8008070078660002408025b1004f3880a808062090005588158080af6d001b68827c08079cf0081a0811255e66c001e08143fb000180803e08006fb024c14804c08005cf0f747c80aa02604800540801b9101483080548b81280244080017f0800425028a4101be806e6400040800a3911ea3480600ad517f00000c8056056450000a0801607021354801802541c00300800f9500309c8008080067f06eb7c802a08b7a80076080139f1f40dc800e02e64000243ca2080016080006108000955181cd000608697270000c0805a025efc011c52ba1c0498a73a04008e0801e8f091ed8808a08086d70002ac801e0800f674b6408801a0416e4001e08010c1013ef8801c,
  0x80051700d7a080080800fa1261cb0800401aaa80032082d2a7000314802a9f37d000042bae680038080279501985880a608006fd00d6ec80260802e57007e80802a3df69400760800b3f1187408018080155f321510803808083ed000220801e089400f0000c48064080130d005b74807ade14a8001e08003ad01d4ac8022080042d005568829c882a3001000806d002280803ed7000960804e5587bc00060828f630002288012080055103723c801a0800065dbec2084ba0803847000774801a1c457800280801f0f00ca68806e080074f002434802e1012fd70000f0800e08012b304afd48036081070f002458801e194b04009aa4d8e80008ac51e8001241ecdc000c0802eb105c74c800c4c258c002e754638004806943800c20b41e40082951de002ba0805873014b3c8042033e9800f008aa5490000888016026f34000e09d880000608004eb01048c8210,
  0xeaba8065a08005b358c024804c10be9400263b99000046080ceb700117c803842cb6c00420851763000080801001e5a0005430d788003008001af0800313028639000808338ff000118800a0808d79000744801830ca2c0042080010d1cf980804a0e3d04007611ac0000600820b6f0000c081220806c2b003ea482220afafa700000881080a82980246080335f0415b481da0834d6f000418801c0805441002910801e0875ac000201bdd00036080574d00037480160800035080051b09af394008247aa8008808023c50196f880180805a5b02ffe8809049bcd8002a089600d0000e48030dd1a2c0060080a4ad000444803608f26d7000018801e0803c5b00063c80060800a490336c0802a2a45cc000808002510096d4802208029d50020b881160800cf100602c8018080068334a77c8670b39cac0006056bb0006008030710028b080680800edb004940804008011050024c08006081fb0b000b1c802a,
  0x8002bd009e648014061fdc002e08019ed002b38801808009ef002e38801a0802803006adc8096080049308007d30038c9000ac0f9b4001a0806e3b0056e0801e08d70e7000014802208004b100a7a0804406225800761a3c7c000c02750400060801b4f0023e880240800ffd008880803008001eb7b1aa0805c080074b0103a8810e4980bc01ae080010d88035081500734100188082092900134083c608047cb000b448072255a10003c0806a870055a8808208005f301afdc802a080003504500080d80de7b000360800dc953493c8014080f3fb00014c800608044a50009b08016080004984d89c800610df580054a1e47000142aaa98012008007bb007828807801dee801a4078eb0013e32005c0004080bbf900060c80060802735000f60801e8660f400721045800048080032b038d3080300803ee10150f080a80814e730003c08018bc139000140847557000068802e0ca56c007a,
  0xcea52000e208002950fbd9c8030,
]

theorem S0 : RSFrame.seg 52999708000000 52999708997300 0x410400000110500114000114100000414410014410104104000000111045010004545441554414451404555055551455555551454555454555555545555451015551510515555554515545515550555555554555555555555555555551515555555555555555555555555555555555555555555555555555555555155555555555455555555555555555555555555555555555555555555555555555455455555555555555555555555551555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999707991808 0x0 D0 7647 = true := by decide +kernel

theorem F : RSFrame.finOK 52999708000000 52999709000000 52999708997300 0x410400000110500114000114100000414410014410104104000000111045010004545441554414451404555055551455555551454555454555555545555451015551510515555554515545515550555555554555555555555555555551515555555555555555555555555555555555555555555555555555555555155555555555455555555555555555555555555555555555555555555555555555455455555555555555555555555551555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999708 * 1000000 ≤ n → n < 52999709 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999708000000 52999707991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999708 <= b) (hhi : b < 52999709) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999708 52999709 RSData.cov b hb hlo hhi
