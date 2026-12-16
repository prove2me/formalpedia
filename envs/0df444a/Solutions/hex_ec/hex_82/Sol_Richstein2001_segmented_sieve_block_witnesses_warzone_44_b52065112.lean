-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065112
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:29:37.443557+00:00
-- url     : https://prove2.me/submissions/206d953e-a755-454f-9ab5-2a870f26ff34

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065112. Every even n in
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
  0x801ab1001d648176080064d0db7c082500800fd3030420819402210800dc080038fcf1140803601cdc40032ac609000280800f950011a0801408032cb04e758804c0803dab01a2e0801a080018d016e4c8006080221b000be08012080c27d001a8481382800007a7eb1c82d088084c001836a39c005822251c001208009c732aca8800e0805d13015b24805808000e3085fa4800c6aa664001a156fd0001637ee0400240a4db400e60970f002f2080239500e25c824ec34e10005a240fdc001018e694003808337ff0000f48030080326b0084ec800a768ee8000604f71c002a0800d2d410988800e366374005a5db0a8004c0800b6fb04e1080360803023001f4480240801fbb001284805a0315d8005045710800d6041bec001e082457b0006608092080ae67000334803a05a588001e08051cb00492c8002080135d0211d880460800dbd0239c49622,
  0x87f5b900007080b408135f5000788808208008a50081e480c808076b5000f04815a0806811002fa080ce083671f0000dc801617dc180078080042d080049d0048d900c006da580180c936a8018c01fe3000d808046030005a080d2287ea4002a6d3bd8002081cc380036096097500001c802aa2fd78000c287ff000fa0800db7130d64803e080015109dfa0800a12522c011c08008db0044a481680803c6b005cd480ba08005d50037d081a2080001f080006581186d004208010af15bf288020080013d08001d3099bd900dc080023b00b4f08248081a70500020080a60e999400f8080125f00db148004080277f005c04807a08016e508c818804c047130003038000034d0910c0860d1eb4002808011ef003bf480480c384c00ba0257100030051030002408111830045a8803808017090047688012097f06900001c8018080155f050c5c804cc71ed400ec141a6c001e0802fc3001d9880580882ea9000048807e,
  0x966840032081ad230013c08010148aa0004a080016701819c800a08005e701651880ae030b7c005c08286f100005c80f60800241023f788004080050b002d90804208008db00a4c4800e080229f01e8308022d6c35c0038082d1fd000074802406386c0058080008908001390418450110665fbc0318080183700b434806608002f9440fa8800a0a2ad5b00000c809e08003d708008a5004e8900dc080f5c9000180803c0800de50054a88006080139318bb4480240885b4000e08017f3000ce880460437dc00480420cc04aa01b97800060801c990282e480080850b4001804927c012a0b2548000808190630002d883fc0815dfd000980800608012fd085b64807ece4e38004888d37800120f3f340004655c74001422b10c006008011fb0100cc8040080c15b00042c801e08005f300f768801a0809053007ef48016157b48008a1d98a4001e0800eb9222798804e0816ec5000c24815e,
  0x110f6c00900ee90c027a080326b03655881580804bd9000ab88006603974002a8f08b8001c08042f100fb10801a0aa68c001e0806179001be08060080efe90006e080f40800cf10038e88054198f9000a404af4800762b668c010811106c0072080c6970010f8809c080041902c370804a08425ab00004c804c283ddc0012410a60008c141fc8008228269c001e082f5d30003d881e20820a4f0003a4817a08001a308001b100a2b1018608053e9024d1c803404f9bc011c085df79000164802a08eef9700005080c66cdb2c006a08001cf08006650141f100062522f40068080a1e300685c801c07a4fc00080801021001e64801c08000b3046ee4801482e6d400360ef800003a8092ec0084021ef4007808000c701565480a808020650068c4802a0834681000210813e080b477002c4c806602cd1803a8080b5a3001cc880f60804b3100a28482d809997c004c,
  0x8047cb000f7081ce146c0c00de08000610364a882140800191030510801808011e700fae0804208001b7080025700983500240801cb502f45480300809a7500093c801809b0ab500000c803c215ae402d801b56c005208001b103bb68800c080394100fde0804a080163300fea4801608002dd8df720800c08199d500022880e6089ec6b00005c8042080079f003f388006080b345001384806a24c5e8005008058c700f2a880b20801a7d0081fc816408010e700174480041ec654005c0800f5900475482e6080003d03e280812e08734f500005c8010084637b00012c809015e4fc00720800049255600806808003050073d0811408003fb004d388100093adef000018804443c180000a091ee40006201120005c08011a1002be880220801d9f00447c803298b100021a8cd38400b008019970d853c80a005b17c00069d7b20001838d87000060d2fcc003608004b1006c18805c0818d73000140805208015830040d480f8,
  0x1b89a4001c0801b23004044809e081fd3f0001908004080123100283880780803dbb0296b8803608002e30051848060498c2400c80810223000d4c809c08005932c83dc801c080032901b8f4805c0805d4f003ee4809a412740006c08009eb791d48817c065cf000062dbbfc000c08047fb0316b48046da46c00008072b900100032490003c080235309eb68800e046fe400880450cc001e3f4d1000422909dc0062080023b08003c70253890124080062b035ac0828e03b5bc00e008436270001b480520558c000aa0fa154000c0800bf505eb448006a2dc7800400808f4b005838804804fde8001a5ebcbc002a127c90004e0a099c0142441c300092080076d5b46ec80e273645800c805ca88007e080ede500341c801c08003550060e48014102fa4000c027d1c003a67a130009808000a708001a5066d01007008009f52498a08128,
  0x8000ad080031d03c1e1000e0808a85003a94801c0800a9904a79c801a6c701800360807c73000e14805208003a14b6a38803608000e30464648024080151100ceac80600800f6b0e55248044020ffc000c4c0c3400280f684c001e0803d850093a8802608007130c7744804208009770020c880400801625007d58802008004cd0c5ff880a81a17b80070080378d0025088032026c1400f401d03400ea05155804d00400d8025008005fbab0f488008080cf07000f28808207031400020801475002390803a08027d101011c80089860b400fc0802dd3017584800c08008cb190144800c02a464002e0800bf5058cc8806c08038d5050010803e093ff1900001480e8093c0c005024d60c003c03770c001e080fe690002508012086c0950001f480700800283006084800c080c36700078c801a080c9b5002260802a08016d300bdac80ee0800c6d009c90818e361e1c01ba080009701bc6081b8033ef00036,
  0x643824005c08004c1019504822e0a2aa4d00000881020b14f402e2042790005e39f294006c0272f4000e0802735001820804c0803533001c9880da080041b004774803609b9abb00000880d008064c700043880129e925c002008037f3078e24800a080086912e670800c0800d1f5c83c880260441ec001c0816c8b0004448084080010116784480180800139049c5c8026080d5fb001cf0803009c59003c4077d78003c08002e7005610805a080005967362c80320a1cf6d0000088090082c94b000458816c080009d273c00809697ce3c007e03880800de080b747003b4c80361e3c3000744e77f80034cdcce00008080856d0023f0800a08000c5080013d015235004a080ebdf00012880107586b80030080103f54c40880920381c4006c080ac630034f480060839200078080009d029c5080220804a390008c480140778040030080556700b5f4864c09f564032c772a6c006a,
  0x1ae3803d2947904001a080c2ff000220800c0fd958003c0805b3d0036b080120804e790005bc802a0800f290019788070087947b000138802624c32c0012911368002208001514dc7e4802402ce14000201ca98000421d4d00008080f8270014e0801008008ad535ec0807802a150000e082387b000674801e0800bfb00302880be3caac4000206c9c8003602152c00166f64e0008c080006b2438a880480800871082b2880ba08005517f28d4813c08006f112612c821006e844060012da3400062218e0000e080090702594c80a608001f708003df00bef900060806bdb0010a48026c26f20000a080299b07ac648002029e7800540801df503f46080e4b22698001c08001d303e3a08002d1fb0c00240803ee101540c800c1cf1ec000c080f8d70002d4802a01a8700010464010004e080253d004cec800c080069d005dfc800808020650066148040,
  0x17b84800680adc9cb00000880941d32b00098075500003008031ed002620801e080166d065194804e85c04800482424580016080076d04ac94804208012bf005d788054081af5f0013e0802a08073e70061ec81760cf3e0041aca58bc010806653c031e080029501f720801c127d88000c08089ff001ef0804808001eb01a94080128a0bc4001438c854000a080007123e560800c6a97e800a8421008000808f948002402dc2000222181b4001a08006d312b9a880222d8004002a780870002008022f7008b708094080434f038658806c08004d50634508032086bfcf00007c8006a419200046030054004208000a308003a905ea11000c44b4880056024f1c005e56c490003c05932800060801b910085ec8006080120d0555c0801e08d22ab000084803c08012c1000d14804e0962ac7000030804208398510000fc84f80512340162,
  0x3c9940016030f780038067f4800d20801c4b0044fc80ae020f1800a008002a50295c88176144134017e5257b0005002a2b0001808093e5000580833008490a30000a081380810d0f000430801e080064909e6148010021e64000e0800679014e78801c6a3b00001808000df05a9308078080bf890055e08036095d49f00000c804208001a307f83080140800151042b9880b21d12dc00e4080142f001824800c20d1d400260800293387ae8801e08000a704e4e4802a1a5538001c01c4d0001414e49800223039e4005a100000baa9fd080502542d000b201f6d401c4081497b00127c8064081ae8d00084c85be033a80000e411fc4002408120d7000a548018a1f69c002e0800599021ab08008080199700358080286b24100042532a940020080050353866c8052080199314bdb8809e0217b4004e08000c7080049301be5100360bb1cc002e,
  0x80160f001f94803a08003b30064e0801a0864dd500002c80b830c0fc0006be91d000660800c73004d1c8002079d20001008000a70ec700806e0d31ec0046058a88004208001cd0d1b74801e32c26800361401e4002a08001610a552880cc08000b3083880805a204ad40038081246d00024480e8323fc401d4019a64046208114b9002ca08038080006b08000710393b100fc082b71d000118808a0f2d9400602d50d4004212ec600036038344005a8c48c0006c2e7ab8000c0801f9905a6b0804208002a5018a4c80280805db9003a5c8012080ef27002208800e0c1a540070080006508002090630fd0026080245f002c908024080c3cb00240880160803ffd0077c4800e46b9800006200000b1e7e2cc01216c87000823f5064000608001c100dec08024080030104936880180805ba3006be8800e0881d8700010c800605846000129064dc002a08988c70000f8808a,
  0x8002dd03c2708014080db670001a88058081cfbd0001f88012080015b08003b901e4750054080048b00b40c80360800dcd1e04208060080085d013320809e160874003a08024df052cb080e4082368000e080ed2f00019c80961fa9600142462b64015c052e84038ccce05c002a02cde800420803e23000584801e0f50a800424e57d4004c05913c00202dc6bc00760800469ca9590803c0800df315e208806e08045050061e4803c837aac01c6341cb80030c0a4580002080243d00266c80369aebc8004612b6ac00420800d13086838807e08021f5010f2c80082788fc005e0800aa9008cd080020aa074006c08206950000c4801e0a7dd3b000008803411e11000ae080037105288480a2080238f00825080140802239001a68848c08003d10ce5708276b3e65400180800cc70043fc80180818bdd000f4c800609d9f05000008807e08002510544048076196dd0003e,
  0x80228508d634804c08031ed002f4c80e6038ca8000608018371b34f4807204dc980040037e78024016db380038081cbe3000338809c0801e25077ab080280800119027420c050080009d275600808208017e9017304816208000ad0253688302080004709361480400800107089f4c801e080440b000d38802c0e8de0009c021b780078080075506162880460801c73018f548020082df1d0006a4800a08024af05bab8811650c35c0004087ffc70001748032080315d00068080122dcea400341def7400120801183002df0816808000b5144600803208009491fce1c810608000710353d0801a10d56400540c4b8c00063eab0800c008000ef116f9880ee0d6494025a0800af148915880f0021cc8029403bab000b20cde0c00d8080057701fefc8006080040901bd50803e08007f70299bc802808007550033248042250aa00038400b70005808003a907ce00801a0821d49000364802e,
  0x80bbcf001c84801c083003700084c800c2e854c002a0800da35fa360803ece5a5c006a08001fd2d3ed0801e08009436ed264804e08b2fe5000018805c080013700fa0080b8080146b16fa7081eeb632f401ba318e40002608002e76f18ac808808074dd00020480120530400014080a529001d98805203d8cc00380949aa9000014801c57ca5c013a16053801ae19bef4015e24484000be082e06f0002f48074669a2400dc0f59f4007a0800f5b02a6708096080c3470011e480662427080142081f1d700015c81dc0800c95005adc809a06f04800241a6d00000e0b338c001e08474b5000058805833a5a8005a08287c9000954804472d1fc00220804739000a0880380230780018038468002e0822a5300030c80620815bb1001118831c0800655068e80809c166908003e080bd19002b24801c08007c90047f4800e080069d0138e880b4080049d08006230045510012,
  0x801f7b13da54808c5a7a7400d804e16c0040080585d00078c80a42fd16c000a083b02f00051080b608006ad049ae4830608018b900b6d880840842d2d0004108096080d19500535c8004162aa4004e0800119080023b04f801006c06fa68005c08000c10caeb08028026d60001ea8954c003013f164003c0808867007b84802a08002d76187c8805630e03c02140801bd102bb9c8086daac0800180808e8d0004b880460800f5b63a134803608039af0124b080500ac1b002be7fdb9c022e08001b193d6d8802e02841c001808001a5010b0c805a080546100c258803c08065b900a9808038067c100054ae039800341a7000009008009ad8df2a0805a03b43c00660808e1f001860800861fcd00112251fc400560800a8b037b80801608000e90814d4809808cdf400c60800f4f00abb8830651010c000a080075701a898806ca987e0010401e548008a,
  0x80031d02fe388092080061f022124833a5c385000060805117010a7c8032080051500a820800c03ee580042991ea4000a0873c55000030803808595b1000080801008000bf0a122081800802b5502b1a0803204abfc001e08010c117c6c0807e0835dad00017c8016804228000c0c5e80009008034a5000f6080ba04188c02e208001991a80c880ec08103bb00341080600800617025f1081fe26d29c0178080346301386c800208000e308002e301a121004c08ca81100001880060623340032859dd80010082da810008e8801e080229d05607c808001cb5c002a080c42d00039880b40801d35014c80804808077f30022f0810027f090007e0800fad120c848102080130701b8d08084484038005a08009c702265c806c3ac73401e26cfd78029e0721a40006080071f02e3b080a208ecd050000248006077a00005c01ab58004ead3834001808100a5002bdc806c01b79c0058,
  0x17db1c007a0800dbd00143081240268f8018c82b6300018080673f00042080120811f6300174c801433a1d40006081d297000ec88004080141b001c80800237298c00782e861c0078cf979c0012092758001008012d1006f4880921131dc006a08618a70001e080b60801d6906cae4803a080000731d580c03c08025d9000e88805c0801115020b3081aa0807295015124811417959c008805b464004808004e10469a4802008071d100394c80c60800653077d88816008025e1001cc8822a40a9cc01ec06151c0052080574d015498801e085d1ff00015c804e080006192f400803e029924000c080b1f1001ebc80580891b5f00002480382e4b340028080341b0109d4803c1adaa4000c1c355400180800bb90c0384804401ede4002802febc0078080013d0142d4800c080368b018444809c2fe6440032080374904ed408232884fc40038a5973c0022,
  0x800da30028d080d60ecfc400980808335004894804e081c5dd0000b881c6ccb27400420800a3d4724e88018019d58008c080004f080018d149a41000693ba1c005e0803c6500307882229e2a04005c080011b069c1c802870e7d40008089a5c00244ac474000408013812546ac806822977400e2080006b08002951ac6b901d60800287082e04807c70170c002a0805633002340815218f5a400be080015d04ed208008080016f0800191093851001e0800095268d9c801c264cfc00981ae3840030080616f000344809a080156700262881100807b37000368806a2a5b5c00660805705017ad880fc030720004a214a9c00540fc9bc001c380e8c000e8ca4f000180967179000020801e181fe4005a5710f006360801dd702f7f4801008086b7011dcc8006d00bd80054297bd0001804b30000c81554b0007e082386d000664802808a62a30000248060,
  0x552b7800a8080045508008db0039f9000c08006c5c1b6e0800c0816e7300231880220800f0d009a2c802cc57acc005249e5e80086080065b0848d4801e08000e91159c0803c0b6d4890000088070080009d01abf8800e080095900226c8058049d64003c040dc400f00a2294005a08148010017d0806c08003351136b8800c06ea60005c0805c330009f88006080095f1dcb94803609240c70000108022080925700d77c8020210124000c14878400280801b7305b1f482dc08038d505c664810ad503b801c008247850002b882640800f5300ad7080de080016f080029502b405006626e7b800261dc7c4007e08007e1007460804206c31c0022547278002004c018005a02894c0004193cec002c0802c8700c334801893739c008208005110047d08038080beb10002e0800a080006b572ebc801a0748b8004c0802653000780814c080bc230063f8801c0800f67255990802c08004d51836c881a4,
  0x3fd5c0042075648000808001af1b4d48800acd4b2c004208008f9002700801801b4b0001e0800ae75a1efc80480b807400840f833400c808025d9000f4c8058080006508005e70345e50018080428902c0ac80180807d03010e5480540f8c1c00321d719000520824e09000084802c08004e11de1fc80406757bc00fc0802965017ba4800608d090003608002bd01a4cc806c08013c300449480b608007c96c7ba080640800c254a61488062080051539fe6c802a82c8400240375dc0003666b194003a08001fd1890608026085391b00008c8046038ce8001e08040a9023a3c802c08715f300004c806408018c109381c803691a4c0014a0d88f4013a08016750047d8808a093d88500001484d20805d65000480804208022e10025bc80140266ec00ca0800493b5f5c0801e057384001e08027b90933d880320801acf0029ec808266ac200002080268f03b80c803a08f920f0000188050,
  0x2c7e100018431820000c080025707ea68801e0807e910003fc804442b194011408016b508ae2c8010080006708000c505715d000e0a5e20005808007e1014df080440800cb30b763880b8080b713001e4880b0081f8ef00011881d4080175d0028708228083afc10003208004080092b0d1298810a3a4f4400941a8dac001814b47c002608002cf080040f00c7610070085e65b0000c0802402a31800f00846a7500004881940802c6900079080465f8104003c0801837000d74807e078ab0007e661cbc002603def8002a08001eb0ec67480c620589800240804735011d8080460805e2d0003cc801a1f6640004c0800da300f9d8802604844c00160375f0013808002c50087c0808a0800ddb001194802609422000104adfc0005608046d302501c82dc02be2c025e023c200150080abdd00020081620801ec10020b480540801583009194801c080d48300468c801208181a90001388006,
  0x801855055c20807408000b3080025702d9f9007008f5980020144e38007603ca8c0002019c48003a17b7f4000e08008415f70688184080006b1f17f0803002c5b0002c080c49d000368801809659800600800a7b017b48800408004fd009ea08002080d825000b2c8018886dbc00b40800bcb00253c80101afff4001e0341e8002a82a9f4000c080004303a044801ea33080007201c0bc0006081e2650006f0800808038dd0005808010080657d001aa0807808002ab0210f0802c01e05804f83035a800042b272000180805a1f00c8d0805a080108701b18c8012092dd80020407728001c04416000120804fdb00375c8018080011908002e301d24502180805507015074824608a092b0000508036080136d01bac4800434232400720802aeb007ba88078a01e38003e08021af004abc803a09cdc8000208047cb00552480220309900024085488003c,
  0x80017502af5480120800db70126d880324a24b402fa09842d1000010833c20e978001c0808819000ea0805a080156701326c805c08000fb0c2efc80120818a31000350804608001c9080025700a02d007ec612d8000e0bbf54008e328a7000182e8ae00006083f39b00003c80960424c8006208026dd002a5c80de8fbd08014e0812ef5001974803608019510029a080180801aff00ea30800c0801d1b06d878801a080771d001b1c80580764c400ae208ae8006e080ad3f000b74801e01d980001c086aea300007883aa20863c011855293c00062d9a98000611e11c002001d2b4002808022f70041948110283cfc0042cafaf800840800c95033dd0808227fc3c003c0801fe1178fec8006080259f017b0881260800bdd020f3480142354cc002a08007cf003fa0805a0eeaec0030088cc93000034839608259cd0000a0828214494c001608013df1f0b9080a8,
  0x20e3d403c00801609020e5c80b60800a850d45d080fc08045ad0019e8806004ed58002408002e3022990804608002e70050f4804abe1bf0002a080032905d12480280827c25000654802c1546c4007208001f733b5108016080007f2552c48246ca7a48007e01cf4400ec084e1bb0002cc80dc082a2770002c48038080046900eca4800c5b5b84001e0800f4d049168801608f4240008080289f003fc4802a15e738016c0813e8b0002a0839008001fd01a040804408009fd065d08801008a0123000018803c0802011000ea0800839d030001cba4cf800261181ec005a08000d3025c78811a56be2c0022206be000620ba5bc004866ceb400120806c97005918805808008a5002b98806c080020b95f2208036080107b04926c81be02e05800660725740166080d4e30013e0800e0808c990002ec801cd0311c003c0d52dc000e0804bf70003b880540842ead0003108022,
  0x80006508002950612ad033608001fd2e164880c001b26801ec08003010859f0811e643aac00302c74ec000608054110019688018321eb8002c0800c9d0032c0802e10cadc001481bfcc0024b0e42c010c02c5440006080293f037710801a086ad400400e4d7400180804c6703d2cc800c08006f71436948006086e015000078801808085db000738808004bec8002412d37000340804955000ac880b6080467900b6cc80344779cc0150080094f111b4c8488083e5eb00008c800408033fd06edb480446b0a2c0016024dc80134080028102284080a8d9481000960809b2700067c819c0806f8f00e91c8030077484003031230c0014080010f01830480160800e21001ba880140801105049570802a08025f9019784801e1b3ac00048083e8bd0001f0809408001a55a9f18801208003f10ac74c80020800fad3243e0804c08011590318d88020287968009a069aa400cc,
  0x144904000663b4b00034080004708001c103cdc90024100001dc165c08006083186b00006c80960800a312c857880080801e1705b448800a89b4ac00660803b8102713880321fd7d400963190d800464be8d4007e080048b9067808002193774009c19e55402be0805deb012958809a08002a501fdf48410adc3bc002e0800c73078bb8802c08011a7037940802e087a20d00003c8078080048127711c80140800a4919de9480040619d400061a326800362ee93c000e311b10002e080e1430069fc801a080013706482081ce0801c8d00110c801608005030885d880180857f55000048805c0861a750000508022080028d0800515016f750080080179525a5c4800a0804bf1000c78803808150a700018880040ef8e0001e08013190f76a4803805e2440174080e1610002bc80ee081eabb000150800c2c1078005a080015d019d348032080019100dc00813608332fb000834803cb878ec009608001c1019d70809e,
  0x800acf07f5c8803008005034f2b0880720808da7003a54802217fa6000e608781c9000034801e261b0801d80805e490007f8802632fddc002205632800a20809287000b34813a06106000c4a62b2800ae15cc8400740577e40012080c1db000ad0804e242804001c08055d90004bc829a7d27e8009205e13c003a5729d0002a080062b0663b480120414a8000208008e100439480180d4554001208022ed032e0080302904a0003ac9edcc003e0ee9d0005408001a30155a8801caad630001a080585b00074c80ca081f51f000708809e08000f122eb8c82e6080000b5c4900815e02e504003c053f8400343cc0cc0026080055d0105b880220800f310b7894804a6254c00028080008314a390801a080741b005c5c80125af7b8004c0a3500001e0808f8d0062c480e657ace80228080411500093881ea46d4e4002c,
  0x80332b0110f8828e02e74400a047289c00620800b8903f748801c0801a030b220080260815995000214802220aff0004408123730001b880b2370bfc00660801271000ca88036cc29ac0044770444004c08069df006f8480380822f370001248018081429f0001b4800a15e238014a50a09c00c206d0a0001608002d700867c80380804b6d0053d482381ca8d4000681b568004408012df002cc08012080044f085bec800a0812a370007f882fa08019ed03cef4801a02d3a000a6413ea4000e081088b0007788072b5e4fc00062a1b98002a080d6a5003d048030026024002e367e180096080152900ca5c81b6080085f224e2080b008016a904af00808e01f554015c0833ffb00086480ba1ece28000e05f29c0018767f9c0030082ae5d00026c803c120b9c000a035e80006221953c00460801f85005130800c0610080098,
  0x5e568005408097b700137080240800fb5024d18812a0801eef170b448128c4524403520bc280000e04b5d4002a1e2c50000a0330840024080052f0231548018084471100033c80320354a0001008028bd000f00801e08108730001a4803e089e6b700005880120800f0d011b348012023e0000361f5c7c002808009853d77cc80480802c2f005d3c801a08025f700208081ce08049e5020f8c801e080933b00041880300805e730003e880a20802c770008bc803c080046303605c8058080179b25551c825803b484001808774cb00005480a41539640034080040708ddec800c0801247041ae480140801a21003184801e34723000a25dac0400be10002c5024ff081bc080b38700abd8809205572c019609f768000c08000bf1f911082dc0800c11388188800e08019150038ec8018080004f080015d03cea5000a0800101080075700f3a90008047798002208595c000e0bbb8800066936bc0222,
  0x28458002a138c0c01c8080ecb9004fec806e08046f900e12880ac0800373010b0081ca2f5bd4005e01be1002ea0801849002954807008007db03b604801a08008c3004168800408017e9000e40800c08230a70000d8800e08017bf2aa1bc8010080015d15dc8c808694366000b808001cf14ba70801e08012cd0193bc800818d1d4003a080244d0385508002080622700c8b480de08722230001d082220805b3d0030a481c69383a000020801741000e5c8088081829300012c8078080108515dd94801807a19c03420828c7f0000a881c408006a1d3c8e080460455c40026080cf4d00209880907a121800284d5608001208008bf10e38480200818bef00031c80160bacd8000827aac800240838a470006d0802a650be40018080098f001ffc80a6080006721462080ea0a76a6700000c832405ca0c00560828acb000db88028080051b0048488044080023b057d4080300982600016082ea5f000054803e,
  0x8000f163d4c881020807a0f0010cc84ba080163d001590800e26e154005a16a8c00028080c1cd00027080ba094028700003c80b64b78d0006cce5f1800347425f0009c08002a126dac8802c0804f810037408064d2fd0800440800239014690800406ff7800420803bf5000bf480260804ac30023d880780372e800340201c00020c4280000463ec304002003ab8c000a315de0004a08080e1004e44802205da08003c620c70000c1349b800361918d4005c1eca6c00ea031f4001aa080014b00d78c8388086b01d0000cc827e0800269c2a9e08138023170000a08319f10002f480300800067080044f0abbc500a808007cf003d2c800c080c1ff00a3a48002082d70700011080240832cc90001188012080c5db00095c8052857a00006606276c000c08027770011348024080d943000564805c081143d000d4c806a08003010094f8800208060650159dc8016,
  0x80006708b5d8804e080b9ef00015c81560b3970000e080aba70003f4802e0800089080017b0630d9004408010c111f950800c0c7bc80018b21af800780800a610721e8800a01de8c00560964d800d00803ebd004ff881fa0808ba3003d9c80d2084a1e300044084e0989b00001e01f12c001c080094d0c510c80127115b8001819c818006c08018d910e5a080140805047015518805212fd14004e080013308002330a174900320a294b3000014805208012af00231080420804b25002cdc800e082795f0000d08078080098f011320802e0807d9f001854810e5db9280074080009d01ac00800608013193162448040089afc01220801eef005630802202516400600216b4019411018c005e08004071655b880bc02f350002a0876d0b00004c801c591834006e2ccb58003608019db00a2dc803a204528002a05ff94003c0262d4000614cc10005a08000950e202c807a,
  0xc9cf30012608006cd0acf2c81fe080283d021df884b20801ca5007174806a05a0f0001408547330002a88036355a6c00281263b400560bb940000c080e41700473880160c11940054084480d00027c800601edf8001a620aac000a08007d3235c80802008273a9000340802a075bec000608008bf13dc6080180415d000280810aff0016208056080120d035e1c802a0f3fa0005a05249c002a01ad58001e20163400424373a8000a0c2fc400e008003fb28ae6c801008108eb0001a4801432990c004e08005a7ba3520805a37e47c00b47ea4ec00a0082f51300035481ee0215180082042dd4001a0986b00054cdf268059208296db00044480600800af30044c4804e08002ef4625b88008c5901800b4ab4ff000280804be30016808068064790002e08000290bf964800e38783800120800e2117bdcc80ee,
  0x8086cf0027c880dc6de5d0003c080d7a10067388050080368f0013b88064080092b001b9080440800607006ab8803c07337000465a5c1c00862faa4800f60800d2102812c812c080686300bf2c800a0800bf59b46008062065c54006a082b8530000a880e016d0d800fc08000b506293080704145700006692994000c0802027006edc8096d513800036367e0c004403dd2c031e080022d1debb0805e0805a2900cc54803007b6e400562975f8004c117b1000e4c521b800020b06fc006a08006d32020b080180c3060004ec47b2c00080803e110012ac805233e7f0003c3ea348004208001610800295044d3d00c80c3d3c00160800083080028d032a79006624a92c00020822fb7000478803c06d31000462c8ee4001808000a7059afc80060800f0700109880a83b93880074cd3d30006402fec80216084ab6d00018c8006,
  0x80291100c92084f61b729c00ae230928003808006b91d1ae8804c4a1ff0001201f70400060dd0a000d20eb0740126081bacd001c50800c08000711f18c880180f8988001254597c006e0809bcb007c5880e40822e79001360803c08033f1052148801c082bf000020808a1900035c8028080032b099a5c80144a914c002a081254b001d20832a0bb09c00ca08fa1800ce06e794000a080009705ed58803c0800283005eb0802a02304c00120888ae1000078805008001fd02c588800c038620007008000a3060780806254ad2400101c4fc40024097f5c007208c753b00003083260800c6140f8d4802e08004b14f5948814408011d7089f40808c9355e800100801fb505c7d8801404c5e0003c6b9e280034080001f08000430b3701001223a5dc00120800119226638801a0800761004924805810292402ae080009d0845d8815a1349dc009e,
  0x80b04b008028801408016551d8ea0802808001a54009508042133d94001e4207b00098a5b4a0001c080111509bf88802c0838c4b00007082100804219052a3080180834519000340802208016bd000dec8036080010d08002f903a1d1002408008bd023238800608004a308005cf003025001e0800599004800802c080a0b70091e8803c080ce8f0014b080dc2385a8008c080009735a1a080fa26133c05961c05400022ac6bcc006e5171e00016080fe7b002b4480065f9cb8000e08026f50007cc8010080a6030027248020c78694003a08000d30d9a58800c057660007e08003a9336f24800608005e70f6048804a029ffc004092d84c006c081d8910000b480260231200028a7ee9000060800eb700659481a00e359400180be574008a01e4c000ba03470c00180270dc002a51b9780018521e280006087a20f00005c805e0801a4d06cf90803e0800cc7006af481da,
  0x80005902ca94800408b2fc003015b724007a080a39f001c1880a20807f79000d1c8004292134001808283c001e08029f301e9c0803834c8b00022081278500017480ce26425000060834b130000748148093fcc025408005d104087c8444080a6bb00481c805a03ed50000408008330038e8801208005110e59a480321de5a000820808d9b00267c8032058618018608007c90d3b6480e408008ef0b1f94800402bbcc006c08000df080022d019fbd001a08560690000b08006080110500c7f480280800ce502a0248018651cfc00540800a390028bc80300800067064bcc803001b45c000e08001b751c500803a080007115417c8020080144d0017b4801014c4240006043fe000e4081fe590000a8802a01aa3c00189c2c7c0032081fcd50008b08016a18434005c3744640406112f80007408000fb0be288801008009fd005418806c6be62002960806e81002af48076,
  0x29d5d000cc08037f30007c880501218c800280802921004ae8800c84ec70004e18993c003c71ef5c00200800d87018ed48022080181d0c21188032433da400542b792c00180800a970342dc801c0802e3f0064148014080141b000d84802210846802d608004e100cf6c808608007b5c3e50080cc0816c030009b880b80800151bfb6f880e40809b9300339080e61c27e400040800305080059300d645001a0813195001108803a08000e303be7480200c42ac00360800b9900434880ea08f327500002c80040800107066ec4801a08ba029000038804208809c001008016af03276c8014080005308389c806c08154430000c4802e2fde5800a80801183012ac8802608007c300350c80c68351900352031b9c015e080094f00269082ac08010af0297c8805a0979c4001c08007b508f8a480540802fd1000b4c806c0d9ee4000608038050053a0800e8fefc4008808052970010bc8014076d84003c,
  0x7170c002a08003350ead50802404cab800aacf9f7c00340803df3016a04803808022090337e48060bad4440042d665c801fe0d5f5c003408024af026c04805a080014b16c8008032cb722c00160814ffb00075080540810259001ff8808408000e5026ac0801420cb78030c080003d080028307dc8101da131f6c01440800d8b004edc805447857c001c459e1c0066080038f4c51c8800c6d1880004e07dcac002a0801543001dd0805407d418000e14ded400160800dd504a1608018080078b3400b080420ac593d00000c801e0801d4101da9080080801ff300076080460bf244002a0800347033e40807e08031c700f564806e5caf080022080146b023184806c0804bbf012894803e0802f7500bdd0801e08008f545f1ac808208000978f6250801832fe20001e0800a85001cec8096080553d01594883fe080180707b73c80400800ce35967fc80303c9bc400081248dc005e,
  0x8274f10001448032098e2ab0000208006084dda90001cc80648f990400500801b410400c4806408007550105cc802a037cb00044269fa8005274cb1400120805c05006cc080625db80400be08003a900d680800209b9ec00122592580078080146f008b2883c4cbf2e000f20862d730000c482b00c912c0062215138001e6e3ad4003a0ba0d8007e4de9a4001802ec4400360800293035670801a08011e7002984809008025ab01c42c80120773a800183da0a80088081a0ff00052880120803761001b84803817bcb4001e6c6fb800c40800d2b0fe8808002080017500dce480d201c37801900a6f9800bc1efdc000a011d00000fe0802a4f029f7484a2082f8150003c0801409062800360800cfb213c2c802208008f50085688006080cd57000174803c0800b1b03f5c4800e0ac64d10000088018080cd93000718808e019c74006c,
  0x33d65c001863870c0068093c1c00a833e62c003a70a280000c4072980032510e3c007201e860019025d700010a080d99f0001048052056c880056021cc40004080008980d4ec80300800ae741b73480f808657d1000034843019a94c002008063c1000e2c8034045a440018145a04002a08002ef0605b8801e03618c00441800013432a3c810009725df0000248014080329900934c80360896f590000208004361f6800b608a5eb70000c481180241d40044087810d000034803002060c001ed2b3d8000a08e886d00003c80900800827041cac80307b570c00ec0803509086f8c826e0ba27002c4d93a5800d403002000160498b4001a0800bcf0578c080404e0b40000c080d8d70017588014081bd45000100810c41d3a803120800ac1083574800c4d30640026080169702f860800604511c0028,
  0x623f40012080152b00f8b880385f7998001c08006530f0840801408011d104b308802e084f4410001448084080017505de1c809e0802b690032d8806a0c50f40014169e0404fe0804f49000980838e17c88c00060808c53007668800208018d909a13c805e3a6b48001ac7a344002204a3a0007887d4700038525bc000369477c400060805419026f48803a195b1c005a0490e00014058a18010007c84800060801ad513626c806608039eb0011a0801e07224c0002080257300ce20800665fc8400120802fed00d0d0802a0801655027fc48046080017f286770800204b73403b20930093000018800212ff5c000a0803d790294f080660802a6d00135c801208006df06e4608032079e1400588b218c002a08000650721c880120804219000b34800608d63430000488008043c4800302ce228001e080428900071c80ae08011ef016ac080be,
  0x88a14300011c80ae0801b730008c88010d9ebb801940a5680004608005b30030cc82a08a8e14021608001b7008748801a085c351000104801e18981800161a850c002608000d3247520803408020ef006558801ad8bb7c00061fad5800782d8698002208004ff8b397480c8080c3850011a4802e080038b01ca88822a157d6c007c0833c0b0002ac8020175d5c008a0802b3f00c398801c267f00004e080368b001d7c802c08020c50298ac800608000c7016400800c02c2b8001cd9fdd0001804f680003c01f3c80024080408703aec0800e31369c015c272e64029413f20402380800841006d1482fc08f7c5d00001c8006050c50001607e054003e03b24800164bfc3c002658ac30002e166d3400ae29c0b800380397e80060119f3800a0045f48004203afd4000e087c6c1000058802e,
  0x4502400c2080087100545083ac08004ff00bda881be08b2ba9000014801601a610008a080078b201da4800e08003b31a20a08022745a94000608013270d93b0804244f64c000804f99c00241000035b7b60c81860aff5e5000008804c08000612546d080080800679533000805208001b108a354802a73af8800300800edb02668880020806e33001484804608167930012d8800c0a860000b009e6600180067ae00150080b7550091008048819b300118856440044c0874fd70000988010250398004808017f519e3a8801e1d6eec000c08001af29211c802008001371c1c24805e08006d3003078807ea42ca40008748fb40118080a1ab00068480e60807957009ee080a225ae4c0018082857100007c80160800509220b00801e086505300003c8026080026b0082e8802223589c000c08e2e7700006c80544cdb74001e4e6d3800720ed18c00380800b5d1d35048060,
  0x1185c4021a0800065080017f03694902300d937800220803e5701461c8038080082103dd248028080013d080015d0994bd003621fc480024080692f0003c0802004b700002a18f8740018256054005e08047fb003cc080420801d4b00090c80e6080048b05c6b08060080bbc900013080721297cc000a080172322b798802c080035b0ec620817e0808d23000504804208000ad08000bf024361002c0800b23021328802814c958008003f0f800dc080240b001f8082940800de7096a3880260800af300161c80123de08800e208000c1746e148186205f9800c608cfc400300c7e0c002c0936c400123264b0001608099af0006fc80d20800287018d20807e02295c01200802a55000dec8086080819b00eae8808a080524501a39c803c084d95700008c806c080228700291480180808c0b000bfc80821e2a0000200803145008a40806c080018d008e48808e4d6ae4004a120b98003c966d400016,
  0x715d3c0018080707900524c8016b8f5a8006008b1817000078804808000df03f198804801a9b800e60804a570008248006080089b51284080300800ddb0d9a208010081d1770000c080367e425400203302d400360990f8002e0a7f94006c0401c4003ca76e5c0002080253d0007588034080019108005ad01a55100300366f0003208001d315caac805a08005c9005e88801c08006830044a0803615476400020dced000127308c400ac08013df000c2481b208012df04589080c021ead0040e13e52400f6080f791000b08810808006ad0247a88072126554000c0a70d4002808002a1080031d006f0d006208001d301a548803a080085f0ebf8c802a080077300d32080020c48bc004008070bb000d7480b40800599007c448024080586f007a048006c3276000540800883005568808602c87c0004080003d04efcc801e12a8a8004808007556de4c881e608a5d3700003c8200,
  0x4c430031202803c001608001c13c70e080140800653455cc880100800ed1004908803e081023b00010480ae08003fb003a40801802941000040804c7300ac688012377d3c005c0802ccf00127c802e036ed00018080017b08002c5067da100480801093002d90805408000ad035c88804804aad8002c08346c3000080804e080416503606480b40803029000cd4802e3cdc200050184d8000645eec4800740800a7b08a31080d20800dbd009df4876008130d900096c800c08019490040a480180800eb900126c80a4080042700717480121d9e5800180808aa30101d88012384b3c000a0977d00024080289700685880380d9e38004c08004cf0d9800811c088e21d0000b8807208e484001e3d721800460852b970002f480200200bc0028080026901a52c80020a0d629000008801c0fab900032084f9400ac4409f4004208012b5014310811c148dc800ac08068c50004808716,
  0xb836400280cc1a40024080062f002844801ad4f368008808a40e1000078801208020a100240c803c080003b1dafb481da08004a308006d90049690024080005308000b348b40100660e2c5c000e080991f00cd48806c08011fb0131c080240800407025e28806629ec94001c995e8c0024557d24015c08007bb05b854800202993000242abdb8002a1d6e3c03a20800ce500683082f40251c8001608005f31bbdcc80080800fa109236c804208207bb0001488004080032b2098e08020081392700082080f008001eb08002cf04e5c100fa14a30c00300800c310daf94809c08004cf010884801208004430617d080080800167079180802208042e3034104805607df50000c148f1800640800c410c4e3080f802a1c000ae01ea0c002e0800c5f05f118803001f18800b008000e513d3f8800a080697100296480242e1274002a0233b80096048ccc00c027addc01ee2944300330,
  0x80660100387c803e080017bac4330836403a458004897eee8002608000df046fdc80460800061080025f073aa1401e0803dbb0062348018080091d0038ac801a08035ef07ae40801605c75400440813d8d00152c80520804bbb007c08801e04542c00021b13a800220abd52d00000c800208963eb0000a080d008041cb046440800e0800bb700136c82f40822f03000cac8324081d7730006c482c40815eb7000514804810cc0c000608003f5008950807c08030a9031db8806c09b280003008111bf000a208036080079d024fe4801e080114505efc880503688d800120801609240874801e2cb52800b448f170001808007bb1cbc2080102a0e40003608041090008dc801e0757680036080296f0b1f24805408002a508003470064bd000c08012d1003ce4807808092d500252c803c088d3cd00002480123f95a0001294e51c001e0609000086080063d01459c804608002a137399882ae0ca094036a0802cb30017b88062,
  0x80059301253c800c04bd940024080025f012c14802a0801733000f68800a29e73400ce9f43880016080022d2a19bc80320f2558005408002a5148eb0804221bac40066032a40001e080048108007f700406500ac097887300000c8008080080f09b554806408041210008c4803c081a9ed000aa480660837973000270801433e7b8001e0800bcb00569c806a080044f473268802c029c80000a0801da503c00c800808167050017248024849c8c0036080010f080021d0136b90102333a2400de886438010c0800e5d2ad050805008000612b7e1081a80800e3b69a1a0808608001a300db1c8078083a2f1000574802a080716901a95080fc46c1680348080010710c238811a08234c10000bc80040883f5f0000248006081e4130000c0801217457c00300800115070cec80d274d3a80032080aabf00823c804e0800161033488c00408005952ffeb08042080092b03c504803608001bb080045d0168610030080011b14ab408032b7e24c0028,
  0x284d7000040399d800120800a39843f3c805a080033b00753080323c710c023a080153724ce088118080326b0640c881ac080d591001c1080480332c0030a08002570574bc80244c614c005008000bf0789a480ae08008e98f4cc880104b21a8000e08022e5001424806441b83c001a11c530001059f97000a8043d40006004848000060805a13027ccc803e165f2800704d3f8801ac02a5c00094080029300b29880a20800bcf25e03c80c62d55c8008c08011d10025308076058e54003e6713f800300800ae70042e8800a08011c31d3844806e29edf8003c0800071431a8080be038c04034e0800d01004068807408005cf0ad48080300800167025d60802208037d50054cc815204062800900801e0702531880900a1738001e05060c00600dcd240006046c3000820800c8900d9bc801208002d7133548800201df74000c,
  0x8001e7009d28802a080f0bf002384802e8377c8004408001f7c86c0080285c4870000e08b12400482c4134005a025690002228fd6402f439eea4013a08373970001d0801803a780001e080166d0033148042080881f002a40801658947c006234825000d808af94900002080180803497001250819c020058006e01a9b40004080ff650006e4802c51144400a608000c708745080300801871184530804e0808cb10015548014081a1f100053c8016080374900f4208038dbe210004608000c508001c106b9ad000e084bdfd0002d88232090b9fd00002480560802c930061a881360801a931cd4b4832a080009d025b4880480800071323e68807a0e942c0012035810007801ada00028080a27d00033080080800e2f007d00803c080048b4d451880400871fe700004880b0080119b2262588012082c92100005c80820804c2100b880800e02953c01740801393002b6c800408199550002048032,
  0x802ccb000cec80242740240016325230000c053e38004808013c3008148801a08008c300eaec8012080298700595080340801d2300a93880120ec91c0042049920008008001b71e39a080420801f9d00101c80a20800e3509ddc8804e0815d2b0002cc801e080f94f002d808010022620003601b21c0054080006508001250319bd00620857a4b000118836a0465e40014164e04004c157584002a0801591029ee0804e0803eef00326480ae080595702f2c88108635d1802e808005e700b62880aa080059902f054801208b1f00040ab95d00060b39610006e0803d7b00373c80de0803ee10022a88006080103901362480060801d7b04dc20806c08468050000888058964038005a032d0c000e0296680042080158f011c74805402d9d40004080012508001e702a3fd00320801bbf019cf08004080064901da78828808136f900016880d20c1fd4000e2dd258001808005ad0193288018,
  0x965b8c00d20804d95039798808c06e6b0059e02b5fc00980800ac100979c804c08026dd04a5a4806e080279b0024d08024081193f000db8800a080276b000b34801479a1ec00e4080026503bf2c81540cf89400ce1db10000480810be50005f08018080017b01b7408006080015d01a05480040804c150004bc80141303cc0046067c68003c0800b230b730080540c1128002008b4980054035150003c080260f014468805808001bb0170b88024da7600005408002cf08003cb01c789003811aa88001008001eb0190f880260801ce10787548006d849f0006a080ccd1001d6480060800bdd14e650801803f720000803b4d0001608a89650000548140080008903f07c803c0803e290003f4800a28321800060800a8501f73480180801223005ed4809608003fb011d30867a01dfb400a846607c01361f8600002a1925ac000623706000a40802c9f005e18805a,
  0x34f80001405df98000a0801afb002c4c800216b7c0002808182c50001508038080099b066280808408001df08001f700872900700809c2f002c28804e08017a500af8c8062100001db3b5f883fc08002590d31c0809c9484b800d80800c6d063f8880900803f3b00411882d02f08d80114030610002207c1ac006085fb9c00120336d8000c0287d000180801d09002a00801a01f87400707e1c1400560556c00028025bf0002a0806fe300774c803002025c003e080120d1f93c0807007d3a0004803141000cc08002f51e5538800608019cf00224480300a0ce2d00000c81ec9010d400f83e3d14001224d6a0008405ecd800d008032f30022388032086c6d10000dc80360800083020078803611d2cc002e080095f01d22080180800a75007a10802a94f50c0026080089b291f50808208009f50017f48066080005908000a30a6681000803c6100022,
  0x10456c002e0800101080033d041e39002608036370097dc800601aad0001c08001370dda78803e0841c6b00009486582b6ecc003e5bf6300012080ca39001a7480840803bc300620c816010b3cc0014080239500a87c800a078918006e080010d0b131c804802831c002e0801acf0187e0806608006fb00c9e4809608004492501b88012a0a334002002378c001e06aeb8002401c28000480c6bb0008e08000ef099dec80262d5c08001c08618290000308050080178d0089f0801608000e30128f4806c080166d076b0c809c080bab5000264805a01bfc0000e080084104093c8804490c3c001601a0d0003c080040f009528800204466c0036aeed080022511bcc004404c52c002a0e1e68006c1c10b000120800a7f0037ac804c0805db90039248060020364000c0800305a2875480a808028ed00102c8062089c24b0000988018080033d0be048801c,
  0x80299b02bc2080867461bc0390080902300036480180dfa8c00d60805d4f001ae8807e080908b009fcc808c06844c026408032c9001aa481ea080a0fd006e2880a464c42000180db0700048080078d0033e0804e083ca8d000124801608019a300d63880660805747001674801e080643900075080060800bb70020dc8002080001d08005db092181001c353898003e14846c003a4a9d78000c080016708001a501dc4100300800bcb01b5a0802a0800cb3164784800e080033d266d70809a0803bad00372c82a20802e03014c7881ba33cbdc030c0815dc00a808028970018b480240800b6f22566c801a02492000b8080071f1226d0800e080b7350027ac804c0800c6100c93c80022bfd180040080030100cf1880140800067028c70801222625c001231bed80012080013901c67c801608045bb000ca8813a08104290021ec801808034d3000a0c806004a15c0022064cb000140800eef00d2e8801e0850e2500002c8024,
  0x807b71000fa0800a21d11c001e08007ed09c9f080ea080069d37a0f4813e080079d65fe80800209b8dc002e96f5a000028fd254000c9f08ec000a085daa9000030800e0852ccf00002c8010048204000e0800eb750f968802e028a4c00380269e4009a080082906352881640803fdd00bef080a808246cd000980806408111a3003b5884b6176dcc001a043508003a0992c4001a0801c4b0092b080940800a3d2b4f88801208014331d42dc801405ed4400120ac9a800360800185080025100e565004c0821e7500015c804a080073714644080a839841001b0030f100124635fb8003c2426700014080006505e7a8802209cfe4009004fb2400262e20980016083668900006c803806c8b400ba94769800180800959063388801808042890005a8801e0802665000ea48076081e19900186080623e269c0022080079f22ce18804e08000890605f4804e,
  0x32cde800180bb108001e0259ac00280850093000204800c02943c00300b32740002080032b004f10801e08006a30025948016081e50b0000a8801e1d72940032059ff8044e5b6c8c001a0800a1f064c5880360800527693c2c80109e4e7c008c082434f000b548120dbad5c02a03a726c02340803ec9002ce4803a5f5f680006201fb4001e0803e29050850801e0800377047ebc800208011ef014ff080280801147001a40808416a8f8004405eab0003408001c945766880060a68e4000e0800595022760802e0639240024080227f07175480600776dc000c9ba68400120803703017e808008183a10002210c89c005a5c38c801a60800b294802e480e2073de800bc3e0bd0003632de9c003408001cd0840cc803602d210007eab65c4002c4adb44002263cf4803b6070d6c00c6,
  0x8000fb03d80085a0080159b01cec08006080187f002ae4800e080089f002ac8800408006d30536d0802a08000fb0800101381bad000e080e8e100436080120dc6e4002a08271a9000f58803608004a3013bac802437e28c00820800cb319b8d0809c080e58500025880084105480066080387d002044801e0804bf70029e0807c08020ab00646881141f6f800078080a1a50002d080143fe008008e04e6cc0002071c3800120801d7b004004801c08001752bb984801e2d0ff0000c680aa800020801c1301943c803cd5146c001e080106939ede0806a0f477c00a401ad5c00d007716c02300260e4001208002590800509009ce1052c0801a2304bdf8801e0800fef20712c80120801951014448806e06e6ec00163d54e00042080943f000bf4801408000ad0e225c80300801763294b1480a20800fa1001630804e437d14004c0800aed00333c804e080013721b64080e60801d99000fbc801608003d7016cf88050,
  0x80046900d2a08016082100500009c801a09ed80000c08004c102be58800a0847f4b0000b48032adbd3000540894d050000688186025ff4000a04c93800f802e4f8008e081784b00027c800e08009e3009800802e3250a400360800c2f04df8880200801f9d0e31e8801e426404000c07bf740048080a53500019c800a01aa00000819ed7000480812adf003b20802e14085c002a0801fe100c81080741063a800660800c7311038c804816be1403ea0b171800880800409044fe881ec53d8d000380801979014d40806a080d36900036c80242ac90c01f22b404000d84583d00042080214f00873c8008080074b01738480100cf7bc0008080f8ab004694800c1f621c0046107208001a1217cc001e08066eb008048800a080002f126ccc804408099bf00244480601b3cdc00a8080588d00b23c805a08003e50119d880701ed8d8003c,
  0x5b156c00122a5cc00042080051100737c81800a0d8c01e61cabd0001e0ea9a4002ebc2b18004e11d2640024370c8c003c08002b30052a4803808013af000dfc807296dc5800d6b8c794014008001c108007f7008b3d02aa080032b00b0b88134976040002444547800420801e3d0993a4803cbd1d84001e080b14100334080dc0868db9000078800c040110001e0710dc0044080184d002b348022734b680078080183700463880360dfbcc0156081d5db0001e080c62c307c003e303ec800c65fb6840028afacdc0066168ff0000c0805c4d000498803e08003f5455cfc803c0818c2b00014c81960304f8011a58af9400a807f6d402dccf9e1c0048434f9400920803847000758801204e74c004808093f700c83c80123104b0000c143638005e033744008c083d140132,
  0x33a9bc003c08039b3001bb486300801147002fac800c08006cd01722c80420516a8001408005812b95d0800c08001f708002cf013e59001c0800a81006180806808005f300ba1080100e655000080807507000f80804008001251e6f00807a080097715982c80061bf800003635513c000a0803ee1000480809e052d84003a09cf90008c0801345000c5880120804c57000b74803c0806df700b6148006080beb700679080722802c400240fc9ec0060080003d1f4fb4803a027b70002a08036530039e480084e5ce4006a019b7800ae093994500000c807e02aa20018608001c92599bc80320801567005930812008004b10ca45082a4080928700064880480438780002251e9c005808005f3190c4480180800617cd1b8c808a08000a703b76081c27fee7c017a0800d2d01c818803e0800425079684800c4a0384002408010bb009a2480166f5a600044080b07d00930880160233c40044,
  0x8043a500692c814e0808423003a3880020806dc100751c802a1b5c80004e0800cf102a814801208005fb00bfc0804008000f1080014b056ac1003e0b8fcfb000004800a0800f7f0234f0811c4f37c8000c08003df1f306080460801247439af480449763e401240800397005dfc80b6080760f00fff8803a080049d080099b003085003c0802f4500bc3480446eec0c007c0807db700060c80480800cb500207c800e0b2b800028114390001e080028d22e7d4803801a33c0064126264014a08e050300001881f408013810447408024080413b00057880b408004e1094b10801208002cf0cb9ec83fc02a1dc000c080151125ce5c800c02dfac001644d5e8000808005110d6aa8801c081dff30004b0805a08067e50013748048036dd400089b9e340018dacdc400400d35e4007a5741a8000c1402c0001020d7e0002a0d1b14003e08090850023308034080016f08003df00fa9900e4063720029a,
  0x80d4e7003548805827793800b008002bd04abe8804c58c9b0003006f1b0006608022630057e4801208006410149a080420800eb1085434802c302f540028080247d04fbfc804a080033b009b2080a20801a1708c98480285eddfc019a4935f8003c0884757000020834c7713180024027900000e01f894002408417110002548054080064d00e044804808000c70608ec805e2526d800120800419004884803805f3ec0114085ab8300004c825e0801fa5000af0818a080195b000e64800e080147536440080040d4bc8000c0a49a000301ae680005a1f260c001a08070cf000818801e08049e5016ad4806a08004450053b8800608001cf080030102970d004e080009d02976080203bb1e00064080084157d0c8802611299c047e08001852d60f0801a0e2f0c0006080143b0129d0806c0800493073a68800a0800b0300359480780802dd301a7e4804808006a107821c807802394c02c0,
  0x19a05800969689ac004ec8aed00020080118120a13080ae0804955010f8480182dacfc003c0800e09025c0c801c1daccc000c08000d30424a4806008017c9000cb480380820c402920800259037ff8815c080007108002c50e2d1100200af610001e084449b0001fc800c1e310c00d801fe140022080187f01a14881f2d0dab403fe0816aff0005a8801208001bb03bf54802e08052c70019f88056030a4c0004b0b11c002a0802a01000b40800e23609c00100800985072f9c802096e9b4000c12583c004601a160001a080a40f001c8480d6045fc0005008077cf0071e080ee39336c00380800ad9931fb482d6080014b06d5b8804e0800a491346848010975ce4004a0b4eded0000088078080063d4f9d08806c4ff8d0007c080010703cdc8804e08000a3182afc8030062b740020080049300ecbc803a368058007a068f3c00820815f23000270838c,
  0x192b5c001212ee8800060800283b4408480540ee4a400f00374a400de07d8e800ac08000e907cf808084080013900bf8883c80939781000038805a08002ab1038ac801c0f58d400260823cb90000b081300371100012081435d000dd4806608005ab023160803e7368640010632cac004a0801a3f0031d0802833e6a0000e7f0b1c00162041080096081110b00038480e0081259f001f2482520800595711fc880ba206f44002e08001afc8584880320803acd0166348022081a3bd0006308042080817f00407480c277ad7800420307b4032406dfb400ba08003a105c0a88012079ab400340281f4003cb1bafc003008b45ed000024800c080052f0125ac800c035b8c00060859e9100013880600806fcb00f108801808009f50136f88240861fa8012808010b12b086880a820e168001e0804337008ac4805a0a2bd73000008804c630750003c,
  0x81ab2d0000cc8006678900001e0800883017ebc804a08000fb080033b0114d100240800d8b03a3b8809a086cebd00009c8032080035508008c3004af100040800dbd006c1880de080005305f76c801e08008212f0c10803c080095f0f4308806c273900001808001a5028d108008081461500014080220800c6d009084800e4a37e00064081c5d1001308800c080009d28488081200800985009e40809208001b107471c80ae23a94003243ac82801b6381634001c0238a40006566a48008a04d0340008080029501bd3c80220802905000ea0801e745a64003202a8c000040800a3d00d668809cb8278001ee08042c500658c8084080065524cdcc812a108d38002a080059300729c801829a2dc00600fe9ac005001aa7c001609179f10000188024080135702c7f0800299ada4001c08170150008dc801e081447f0003d881f808000530316f88026080815f0001cc804843082c002a0806fe90008f88006,
  0xcf8e640018080083310013c806c035b4c003c339c94007003198c002608034d300386880040742b00128080018d062f20802a0800943001fc480420800607009b18804c082e6b1000090804e027c3c003c080de6d000ef480c60aacd0012008009071557f080ea1a345403aa0809ebf006dd8803403fcc0000c0485880014081d6470001008006d406840054072f3400780800d03001f3481de1025a000202129200040025c20002c04ea28016e08004d50ca48480040897aa1000024806047088c006e08017a50028e8802ec5058c000e360fd0000c080052f0058e8800a08020330038f480020801ead1076e0802e0800c4101142480de252948005408005150541e0801e0809ab7002064803001c80c0032080026525316082e2080078b054efc846e268700002e082e60f0003fc803e08d83e9000068804e080051701113480220802e85080208801e,
  0x8001510c6b40803e0800e35002404802208039af002b808008080044f012d3081020f74cc0048080044500410c80640807cd50035c480120801ab1000a50801205c04c000e0801387022cf0800ac0c75c001e01b060009e0803b59001f7c81da080008b080009d03d0f1016e08027e300a85c80b2195750002a080f38b001284808a08477c70000488018080253d02407880a80800065092ec88018b53ab8019408065f300317081ec0800e210131c881f208000f108001fd116edd0004080031300e2bc803c05b2b40026166d18004608001c107496480260817701000430804c123f78002c08078070027208024083b47d000388804e69f344005808039fb016a1c806208003cb1842e8802e456edc00ae0461d0018626b23c01bc01cdac005a3dfb48002410ef3001622bc074008008007bb00619480d6080c577000420817c0800097080019901fa9902440a11600080120fe00066370d2c0018,
  0x800a9900abe0800a0800c310017ac80d243e5b800122db99400200803e23058da48040086c4c001408007d30f47d48100080d757002c4c801e09006003540534d80020080037105c908806c08122710000e08048a5a1f0003608004a300f0bc80ca0808c7b008f70801401b2d80094082c3d10000c0801a3462bc0030081d75f00118c8064080128f0bfd6c8092081667b00124081ce0709540160082bae900090c80620802803000e60801c080062f290538805c0803127000f508118080004309d800801808020b9001ad0802608382090000bc807827ee84001c0a2ef400140800d0f05db24800a0801a51031ce080e00279e000580801993040d7080c808003a957fc20823808000fb043e9081ce3167f4008a0800f4d129300800c903948007a1e982401c201e950008a085ee7700002c80a8c85474003c0801c3d0061e4802a1e07c00028080063d0123f0802408387790003a880b4,
  0x81a1d100033080080800b512e9220804c02a10800360803b9b0024fc80a8080098f9d560c80a43d3364051a95c6d0008001bf50001e4317a400546d6c9c00760800cb3001680800c0df0f8004ec3c8dc000e29ce70000a080475100231c802c08054e9014374802e08004e1003a08802408006a108aa20803e08012b5001604800a83d870000c690738016808005b303d54881ca080854b00dabc802808001330511a480261c54a8003609b7dc00a8080026b0a51fc80e404192404cc080089b01338c802a254658001408232090000a0800a01bfe4003c08007db0021fc802a582d800014080025100bc78814208058ab00615c80e40807357004e6c807408013f300eb4c801e08013eb04d90880163e2bb400029ff518004e080774100777481de089fa39000060810a95599c00040ad16c000210cac0001e69c0940054080191b03a6dc807e,
  0x827f35000ce4803e28f798004e03724400160802be7000b708038164980000a03a1f400540a363e900000c8038c4d66c00340806faf01e12c805c08001af08007b500b0b5007e0800d3d00e7588024084a4dd0000708004080012507699880980800eb1006f68802a082db890000948012023140000410afe800ce080016708004d500fd8500dc59d77400a42bc69c022e083413b00074080a20800c07050e6c80ae08434dd000260801008001bb01c08080080807577000c10837601f86c002c065fe401000800a310031bc807a08000d3080018d08c709003608003fd003f7c80460f2340002c1208c8005208001e704572c80140801f49002594800a08002cf0363a8805a0802e7900cc9c800e08147e30001a8800601f2d40022081a2af0000d88018080dd230030788098059f38003409a4a0002a08108430018e480420803f8b004e4880360800f6b005ae48096080014b419850801e0543b401406d282c0262,
  0x80161b00201480a608001330113b8800e1581ac00426a48d800ba08d6c55000014800c67e7e4004c1c5ec400500810d0f000704800402be24036c08024af0685d4800c080001f1e6d7481ce08c3d0003208001cf08513c801c06d86c002a74c0a00174080023902e788802c08199270011e0801e08371530000ec80480eecb4000c0815e1b00011c801606e4f0011c0800df324b6f8802a30f0d40028080028301e3fc80020800509003fb080b406c4b800665944cc0216083be2b0000b081b0080005905735080fc080741500e66880a0849618001e786b4c003206c4d8001208309f1000104803408002930ac914804e080055d005550807a01c87400c404d1540048084224b00030c802c080098900be6c800408021d701b18c801a09570cd0000108040080159102181080cc080015d00a81881a008002f532fe58811809c258007a5fb1bc047e083c5c900007880d2,
  0xa0879b000008804608007cf395a3c81fa08000c17fd48880760ac17c007231db68004420684001360800017080014b22e535004a08031b10004c0801e080295d053be480dc0357fc001a080011b02ab9880360808dd9008d14800663902000a0036060003008002dd0da28080fe92e90400f6405248021c080049301c2208132ac15e400101f359c0032080078d0039f880460800191021534802a0802a5500a368806c080023bc588c08012039c5400068d60900074890a58002208613a900015c807e080107b0475688044080018d5f62a0800406016804d00b0588004608432df00045c80fe233d700006021fdc001008070e5000834802a080aa15004050800c08066f5015438804e098b89900000c80260803cdd0126b0804808111ad0009e080760230dc005c0e37a400940800cbb0609b480fe30123800900800a81001ee88088105648004208000bf338a248008,
  0x27153c003208002f549b4e8804608070390134ac801e0801733249d20802008021d7129e608024256238000a08108230000fc803e0801ddb008ea8802808000490e1258804e08015c100114c800c019a640054c21eac004e08041f9022140812e0814cdd0007648004110ebc007a04d558007008003f500bfe8814aaa7924008a08002ef3fcd208264080ca250004988060080160726d948815608007450aad0c803004341c00d801bfb4000e17a580004212615400542e2514000c3ee07c00120803491001688800601ede4001c080c3070007a480620801615002d50801808002391c9420801e08005e70031f4803a05af300528080079f008e20804e0801d0900ad3480c20800f252c80c080600cfd00002802a5d0000e04f9cc003008024b50017cc806a080015d0e4120800c080010100fbb8802047cdc8003008034bb04e778805408001f30800377014601000608364400ae,
  0x8165290000c480062bc95800241bfc80001202978c01cc0666e400ba10d13000e679fab4043021cec4003c08040a301aff4802008fa13f00001c800c0801bd10769248058c79044001e080374f01af58803808d18800480800fad021cc8808408043b50018e0804e08029a10016e4807c080184d00192c821208c038500006881200535d8002e0247bc0014080f20f0008ec80360813c430000b8803408023f3000bd08042080535d00c06c80a2083b1590003788006080227300153c802408009d902fe8c80060800095080014b505759006808018df000cc8801c509fa001f401dbe800a2083f9dd0003a4843e0809343007dc8801c08001c907b60080020800b6f009ed48058080d0130020dc81880801915004fc4804e08012b538c860800419f0380008080db11000ed8801c894c30000602bc2c0008080040f01183481900804e91000d4480620800805426490800a08000b30c1b9c802a082d6f70000d8804e,
  0x81bdf1001bec800a0908a000060801073216e04803e0815d690001b8800408002ab061410801a080016f080022d024acd002201e1c80012087192300002480620869941000050803a08008db2c628c800e019ba0004608049e1000e94809e160468001c08007d3226da0805c15f2480034328140001a74201c001808020ab010124800602335000541d5748002e08011a7003ce480b60844fbf00032080d20803fd3038af481920a13263000008819608072b3011bbc80240199d4001e08134090001c88036080094940b0cc80540800737a872848186080d17d002b688354a77d20010e0801ee30088d4800608000c5073cf88012085907d00009c80064bae1800500801565013fa8805a2f45bc005aa8ecc0003041fea0000a0800ad900200480380805d7900275c80700801b3b00164480680813265000c4c80300805e130003448006080050b02ce4080040813f19000228800809071800180803701012f088012,
  0x1d0ebc003608023270036f0801e08b970700002480240803d1f00315c80600ab085300000c804210f518003eaa1ddc0012d7250800160803173000714806e065660000c08000b50204e88102167f440186072ce8000602284c000466d914000c080f4ed0019d4804e08004cf07bb7080420800269d9ff5c804878828c028208cefab00001883620c478c000c098efb700001480643a221c001804ff8c003808005294500ec800a0b0f40003c043698001208002b3010ac4802003468400160800b99007c98800c0892a5300006080b008022630544c0802a08bd7c9000044801c08004630052bc803e0811f0b0014d8804e08153af000dfc80d0046704000208004fd00eee880280880f77000168805c081e26b000bb081c0080010d1634108008048f20002a207a4c003408001f301b4bc810a0800095080015b1bdc91000603261405321403a0010a1decb4000c,
  0x801e4f004ae88008327c98002e0800aed0d881c8024750cfc001208000e9028c508012423c54003008003cb01dab4803201fd48005201c23c01d0081385f00191c80be08000470dce7882420805e49000fc4802402878c00040806421014874807408005d55699bc80280800b470fe73c80320911d8002e0b75c4000608001f30fa050803c0803a03012048803e0841c7500031480c421b7e400b40b019c017c28450c003401cd7c001e0800049080006b15eaf1001ebb713c0026110a980024080028d082c00804010b1800122045aac003c0804bad007de4802a0800cbb65eeb080482661e0013c09119e5000018819a27acac00040800cf7003d448026a29c20002808010b10040b0800e34c2c4006a4efa2002120562fc021c096e2401268b7cc8010208001f702f624809409d5e40002080b9930002d8803a04437c006c,
  0x800f0b003ebc800401e0cc0024080007f08007c30204cd002c7d5e94001c083c09700053484f402d53c001e0801da5063970802808141550001e0802c08031ed001118801206aeec002408000ad08000b50505c5002e694980001e0808dcb0002ac801208007ed19a6a0803c08136130003d8807e080799301668c80960820489000180820c0ba778003a04671c0014080007f0800095097d250018080136709ba1c80100b5554000289b7d8002e42c63c00b030fa04000a080121d001308801a08004cd053714803610000615dc3c88090080c62300018881aa8a275c000a081370f003a80804e0801ead001ca4804e080048b6485e8800c0800305006690837a08102df0021f4806cd85c84028e9153f801683f8708002e052b0c0002080673700b528806008194f50002c8801008052130003a8801e080137b1063748006136410000c3c5bf80056083bbbd00022c802822434c005c0823d9500049c823e,
  0x818c7d000b90804e0a219c004c020ba4004a173d2800ea0c8d98b000004802e4fb978001e0fdf74000608034f1043e30801e0801931099c0c801408006a112f13c808208003ad01ef48815008008bf007f0882be06231c0002083d90900009880542b592000a208000fb06d45c8084081e2bd000664806001eb5c004c08087770048cc80060cc33000320804f090010cc80041bcabc001e01f9980036080e9e70058448038dbceec010e0801139038b90843e080195100ff14800c0817905000b14800608001fd08002510236f10028080023900666080361c527c001201a8b0005c08030790005388016080059f02c9dc801808001af0173c4801e087a1d10001808024082197d000108801e0d0e84007e080001d0bf40080020800511041bdc825819745c01c0080e1ad00030c80020c5ae8002e087815100018c8006123660006c0800ab50148688006080073702a654812e080067900e9208096,
  0x9b340004229fa2400420800ce50051788030d3def8004813f788001e0803dcf003c9c80500800c2500bbb4801e08351410000708028071a60003802c47000640800137080035f067f99002ad7befc00f225e650019e08001e7015494816c08003c7178c2c803eb77f60005a050be4015a08044a500b0b880c8182a68002a4efcac004608012790020e8800621e2d4007e0801e13009a80800811bfd001980e6140007c0808e1f00ce5880781644a8004e08013450a43c4800c1599cc00140e3c54016e0226a001d408b4c8028e4def0c004c0b1b9400320803ebd000c208016080758b000ec48026080210d0699f8806a0879a7d000024801e0807dfb005058800e080159b04e2fc80161f6710001e08062410043bc802ad3368000980234d000d00e5a7002d60803a8700084c805a080031300fb70801a0238dc0006,
  0x37da4800b4080003d053430806208000a72a8f9c8006080a9fd001ca0805e08029030b95d480503e2784017e080280707c5d8847c080317f029570801e0a0dbc000608aee0b000058800408036ad02d480807e032a24004208005e7003c008008bea6b0004208004c70401d4803c0800239021604806a080009508000ad8521e10108080028d10b33080b00800565004d3080162bbffc002a0801ce10010508014028e58007225f8d4006a0f4b30001a080004f155a2c805404f03400a008001079c3a14801423ba9c000408008a51fb57c802c0800de70015d48066080c02f002720800408364c3000048801eaef30c001404041400240c3df950000048006080035b463a208094060f780140019d1800c4081c0c3000090813a080424302cd5c80360800be9026090813203223401e066685c004207a54801a201cf1401d62c53880052084384d0004bc800e0b8078007c,
  0x67ff4401fe0f5c8801500804c790017e8805c0803857000b20804caa3628000211af94002a048b5000061af8b4002a227590005a080788b003f34805a86c798001e102ee40016133c80000608000470c7e5480503dbcf4002481fb5c000604cb800004083f887000228801ac5f2c4001c0547bc001a080229f0055a8804201e9c4002208000670800101458d9100360813aad000aa4800e8d3de80048080232f004978800a01d784000e08546070002d8802a08004d52b58a48076081b811000e288006080d62d00018c8044906e3c0136080028700a098805cc32810000608004fd032bf480540800c7307355c848408008f526a96c81020808861000450813208021dd00159c800608034910010e08026527734001008001195f7b04803c0a65ab900000c805008007b50048f480060805a29002cb08034080004977b30880325c521c0042080dc9d0007408034,
  0x90ac4001c082ccb700006c80428192b800540a2ae000063969cc00a80790d4003c08166af002e14801e080016f21c3f0801ab356e4000c0859f9300008c80520801c270b8f20800c285c1800260805a7f0075f4812c029e54004e080984100066883840800b9390e480817e03095402ba0626b00016080079d005574807a080696b001750801236e8b400a60800829018a80805a01f71c002c08119990002d480105154840036080e7610012d880aa080007101fdccc0dc08886c002008021b500311c800408005294f230c801e06670800500812c53002398801005bb18002608004ebc00fac801e08042e3030ef0804247ba3c00160805639000960808608003d74f64d480180293fc000a080fd6f000330802a54e64c00986a2904001008208d900027c804a080684b003088800a273d44005c080244d043ab480ba080026b03d5b8811223fe8c03c0,
  0x9800bb0000188020157868004e068cbc0024554aac00546abefc001605631000c2080a82900020c801005a47400e4080f781000fe4811c08009e3058cac803a080a897000168818608008ef0b1e7c841a08001f7046c088062059fb4004608008dd0028088038080013900c7b8801208013ed00af4c8024b38bec000c080298f00346c80760f4818014a08079f3005c6480c8632ce40052081a7a90001e08030023d00000c0c49c80032199574003a01b2d0002aa5a974003008023590eb6ec80020802a730049e8800408bed210000308032080181d0e08ac8030080064100c784802e192870006008007090ef430801408006bb06a958809a08031c703965480568ebd7801d40800599006940816008005cb4c5f00820c1000017bcd27883f40800017116700804a0521b4004c08000c1040e0c8032085a51b000230800c7a7a28001c0c936000623c568c000c,
  0x88e5770000448016079e00003c08076c30172c88030080ebfd000108801a0801c990845a4806a0800de5065d6080024980c400128ef50800180800061080059503acd9003c0742d003a608014b10be20c820c026ca40028080101f005bec80300800ce30c132c80080816b830002a4804808002571c7ce48172ad5cc8008c01e6e00078080534700659081c60802bcd0005c4807e03d6f800aa7a083c002a0800c735a238080100397e0003608018f5000a2c80380801c2d01111c80606b1934006a4b3ed0003c3150d800300800b935a1488804a05cce4000608418f9000338806036e49800d208053410028e48154080082901e4a48054678e3400aa1de810013c08013450a4298821608001a500b55c82c01a09e4003a0477480054080635f0006f0803203022c005402ba74006a080092b853d70803c080a913003ca8800833c518000c0d36100004,
  0x7fe4280084352490001c04f99800180818df70000a880a808018350ef148800c94d4c0005430d908001a3c734c005404fcc401ec05448400cc0805d0b020974804c0804fbb000f3c80bc082e84100011c807c23dd74010a08024af0821b0813208098fb00349c81440814da30000ac81740801fe105a2e4819c080151700555c806e0801f4b0052e880300800b5101ecf8804e0800c9d00223c804608000b3080015d04dc4100180bfd300048023100003c2a7158002408016eb072240804e08004071ebf3480a408000a705bde48100ce7c54037a083f4cd0002788174081d479000c80805e08009071a7e6480b43db39c0006080b215003570800e81002c00d20809f8f00439080580329a0011013ce40001ea2d55c00180806539000284809a08012df034aa0800c19c8d8001e080a29100039c80d808000fb080010706c355002a08b36110000188050081309f002408801cbe5a500062,
  0x803b11003c2880283a14480104065450025608011d70725dc84aa2310f00026021a840040545fac005a0802d71001bf0801201bfcc00260800293223300802a05c1c4003c0892540058081ae9d00029481c2080763f0078008020028e40000c0801445013c88804208103ed000244802a439690005a08005f3035f74802402c8ac001003a1dc001207755000200806b5f00b4708006bbc7cc003c0800eb700562c819e05e750010c4442e8003e08069e300446c8040080020b08002bd053a5500060d5bd0003209661c0028745e0c0006b1f5d00122080332b00053c80220802ba90026588026080d469000524801e0779e0009c080050b01bb7880b808af180078cf634802e4080122b0013c0803004376000ee02075403980800a1300b6fc80100808c0b0031a48090081855f002304802003230c000a0452400014,
  0x802669000b84804601e3f000060800251023dfc80320b1b20001630e754013208940ab000030800c080064d002c8881700801181003d5883ca08602cb0000848074081cc8b000b0c801008018c102cf4c814c4a8ec4005a03dc1000300bd1f0000a08006d303044480362a01b0006c0800301007578800658986c011008f32c00546ad21c001e02ff98001008bba81000078804e2b8ccc01580805d470013b480100801f7b00ecdc804a0816f510005d8801008f6169000018802a07c52400782095a400b601b2f800fa03752402462633e800da510db40028031a34000208000dfd34bd0804208fad40078352f6400c608002090800469010ab1026e0806ebd00fce48086135748002e0829b4b0008ac800814cfcc00420549f8002809360fd0000188056d48d0c00760431d000780801421006000804a0564f40012,
  0x6020e001240b0d7804ca135ed400642addac00440805921003b148004080edf500207c806008003a11475f481d60800373007b8080fa36d2b4001a14d51800420800be905b61c8036083cdc7000608800608001c1163ba480480821085000ae4802403dc54002e0802beb002a488024080841300d7a080541b6108014408018670b9bb080321e4e7c0034080008308000df3a0c150012042240000601d85c001402841400060642800040080001d08000252c16010134080c51b0043b8876e08001fd010c6c8090c07e74004208000a70800565032099000a08024df00ac8c801a080f277000cd0801c0830e9f0000d8803c0229e0004208004c70df884800609dcb000360209640012080045d64890080260800047080005305440d00040269ac00060800407056d60802c080277f002618802837ba9800240800bf500b31080a80a2a20000e02549c00a826d87400b208085870003f0801a,
  0x8012cd3264b480542649b4003c0829057000a5c80367acaf0001e08028030896f4800608066eb0002e880745a2080000a0806fcb0014dc807208030ef000498800e08031c300104c800416e8ac000891981c0004263a0c001a01a2e800228d432c0060080016f244a64802a08004e117f1c0800608006a301b8f480024d8690003c01a9c8003c0825cfd000140800a0806d2b00b8ec8026080013901a620801608000e9010464812e4d520800a608000ef08000f1028b0d020c080085d07351c8592080031d787b3080200b72f0005808006d300966080180bb2900012a46fdc009e0876da500007080460801ebb008c1c8038238f640010069924004a9e55e000540800e7500c93880660813481000884800a08035ef003d688018044448000812de58002e247b6c000208024cd008188802808001151f56a880662d97ec003815ea4c007008008bf04dbd480b6,
  0x802e0702880c80e4081171d00018c800601ab500030080055d02343080aa080002508ff3c80160387900080062f5000fa0438e40288080e00500012c80660807bb30008a080b609b434000608075a101899880120808e1f000fec806408000950800107034d3500a208074e1008958801e0d5cb4006e083053b0000a080280a16d0012e080020b0241c48208080013d080044301952500c8082e3030001c48012080011b35fed080660ba8fa1000004802a090ef7900001080ea14ae140034080153702efa4800825d8dc00465ced58005608001c1053b34802217f53800480800029080007f0c442900e4085b9d3000030809801cac000de081387d000284802e08000610a2ee8800c05091000180e8aa00006ab1404002a0804f75000600807a080135701ad1480128e863806720a8d9c027608131a1000598802808002652a0c78804408006a112df40800c3a6c58001c35f070001208cde40048,
  0x80013701e450807a0805ad30008d4805808013930154ec80ae080058f00993080120801d7d011ae480aa08013df1df49880b80e47f801024e4704013208020c30092a080680802ddf004d50802a148b34000a080095514c3e880080328b8008a0810d350006f480cc1c62ec05760800233017a40806c080049389bd68800402b920001e6b85cc0006080016f027ee8800c080004704b600805a3f467400380339d400280a839c006008001fd08004c100c99d0014080025f66683c828e906ff80042081610b0000bc81000801e0111bee4805a08001a300e3d080180800355301e60803c4ff398001a080055119588480760809ef90009a8800e136fe4000a10ea68011407d490001808001677b9900804808106930009308018180001329afc0c002080732b000244802808011ef000f3c80501a49ec001608012470152a080960801db300087c804e0800071062fe88086498cf4009a08006d97b0018811a,
  0x8004550034708040080010101845080325d15a4001e081727f0000d080341b1098000c083869b0004508030080018d6724b080c2080826f0005cc80460802485012b40806c08005d10067388038080510700db2880c4080260b01da3080140538880004080836f006fc0810408022b70a8ff880340805047000a50802a080013906bd0c81c2025758024e51ef2c00581000053d367c48050080062b014bf4809a052668000e0803fc0010041acc00241d84f4021e0801df914085881fe0b7a5cf00000480f6080023b05a830800c0800f590ff8988016065a6c00320c59f800d008b3f870000788050129b480052023094000c02c3f4000859a154000a0800527025b188048098c7e5000018805608005f3017944800a081bec3000348801223397c00c0128a5402a20993d000360812c1300406c80de080183b001f1880640802d65001a40803608002f90771cc803c08220f700006c8036,
  0x5a95c02f20e5ae800b6082804500007480600800af3006b4480b80235d4003084e8a4000872232400221c069800149d58b0004008179b900063080063abd14004216968000140800527009998800a11c5740048080285d0018cc805c08001b70143cc80820811e1b0015a8802c1d62a0001e08005ab003ab480c00a7b840046080013d019a28859a55d69400620800425093fa080ca2ebccc002c0805e7301a9cc805e0805b0f010bd8801220000073fe5448036287bf8004a50ceb40036094265d000038800608001d301b9648022080022d2e19888062ba9adc001e08006790cbea8808402e390001c0800107080030100d9f900c80800fa10436e880ae57a21c00b808008c308aaec8002034cd8002808008e900dea880440804c1b0080e0842608006cd00422c826e5ac8e8015eb4570400a808000c708001252f3a65003409a427500000c80780568bc0002,
  0x1d45f80006082b28900005c80b8059d2400140803a3100211c803ad9bc00000e0802f110115cc803608005cb002758803c080113901ff008034080006504549880e601b5bc01541359fc0030145d1c0038047f440006080122b007c88800a072bdc000c571b6c00bacf0b88000e02b0040082080048b0709f88014080263b021920804801c5b00060064ff0004883cf8002a0110740024a301fec006e0801ead0368308016080224b045774801a080021d00a15080c4100002f071e38803c08001bb042c90801802dcc0000e0cb59c003c0329e400ee08001e70a45b0803008001a308002770879f100b008038cf0047b080820a2676300000c806c0804e5f0046a4803c0809b35001dac80380800aed0014fc813c0803b810097d480301e16d40008103fc400220802c0f0053a0805a2c145c002c086d0690000f4809a245a6000440485a801b6,
  0x83e1cd00005880cc0800277017870807608005270116ac8054080783500339c806008000475c5134801209bad8005c0802add00122080400848ce5000120806001ed200032309ea400780801db3000d34810606678000e4080325d08eff8806e0252c400160816d7b000f90803208077a700b3bc804208b79a10000b881540804ee9019b60838408bcdeb000018801e59d23400020800425014d98803c028960002a08027b900536c8016509820003808f20b1000050801e04027c00185fa02c01548f808c0092080076d0de8c8800c08005c93482e0800a08005fb308c6480c0025fd4002c16544c0024080230300093480403cd08c005008001c901bcac8112080157d00100884d008046f90091a88094087de00066080010d015c3c802c0834ecd0004f48016080997d00de30803c0b830800020805a5b0016048084080243d01369c806a0827329000078805c08003f56a5c8080a6080013390db3c800e,
  0x15d698001e08073e5000f5481520802923003388824004a918002408000bf04796080b2080102118ecc480561153100070080085d002670808aa63be4004201f5780008933ec8006019e33800280803ae1002f88801e55ead4005c3e885c011808004d505c1fc802a08004a904c8c080248a2358015e24a0640066163c300022080391d00062480307412f400480804ac500711c8044080f74300011c8166080018d0090d8806650e4f402640801b7f05fe8c82c40802309020484813208005c900e388802c458fb0001c0bdee80068080016707d7888010080024b03b088803eab832400309a0f2400182d7e14000602e450003c0804b8503306880280800f47016c388014080380b00082080040800ac1061518809c080019911292081e2d7f64400b40515bc017a0f7580001e1e42a4008e08089f50003d880380801183040e588168,
  0x287330005408133c7002b18802a0802f45000c94805208003ad02c1908024080760f010578804a06166c001e03797801ba38a0fc026006f64c009c0803983000d3c802a080215b113b188058021ca8001a0f877c002e080df5b006b58804e080025f0064bc800e1af600003a08016b50db9fc800e0802ed3002c90816e06a61c0490218544001807248c00120800b110e5920803c08024bb02adc880ae0b4f54005a05f538007e3d4ba4002010aca4002a3567880010100ba80002080044530d96c8058080010108001df00e31d003e080890b000dd880880716e8001e0804b650275ac800e0361d000c0098450d000010805a080125312964c80c6081d87300013080480806c2b0016008054081136b0001e88088022188008a4e17ac001208000350af9b08008080136d0013008016080061f002ea48122082c11f000190810c09c6b59000018815e08888d1000044815a,
  0x259f800078b522d002ee0a3f8c0092080d021003a7080fa08000710aa7e4816a080047f003f3880d001f7e80104080169f0d426080b408002331b4b58804008000d3080010d029959006e080458f0061dc803013aaf400960801343017f90801c08004b106b238808a08002e702c67c803c0802531071e14804a0812f4900051880d008c1cbd00007880020803a5100160c802804f49400260802a5503c668803601ae84001e09d7f0001c03d2a800ba16959c004a48527000d00810751000c3081da08014a1004b9c850a08000c1031ae88114080003508001393744c1003c08005cf0e4c788026080db23000e8c802a082e5b50001188048077f9800120802bcd04c4b48058d84e3c003c08040b70150fc80381ff0c4001c0219cc000609a2991000018804a0665fc00120800067080025102e361003608094670016cc8060432ca4001608c665300001880560822b6d00031c80068561b000900803215001d908060,
  0x800c1102cb5080205352d001061822ec0582080708d015f60800e080157f01e50c80426f06400094081522d0001f8800c0800047373800801e08010c101ee7c80060205f800fc80c340006208034c900501480160464d001b00cbeb00012023c0400620800a7f002dc880640800b9b2718c0802c0a86680004080037302d120805c08057a1007328806c0328f0000c079ce8000c08000650800067b30e61001e08505cf00005c800c080159b006494806c0c244b7000004803008016d9124abc80460800061080013d1b96a901da03ad94004208008bf2e3bf08026080106912e23482dc28acbc00822f81b8004a200000757f73cc16e6b3ed802b0080010701be58803204781c00240801f490030bc80040800fbb01686c805a080017b00acb08048080403f00168080088d75b000660566e4000c1a765c006c081bfb90004c4802214a8d000120a3530f00000c803e0a6c300028,
  0x8008db001e28804e085ac430002ec80040601ec008a0c1b6000780801e2b00c990803c0802b8d0036d8803e08088f300338c8034028914003616bcd800663ff714001208047dd02d8b880061572e40050059a2c004c08002d763aa4c80aa041e60003a5010b4001a08b5b8005e076e9c002005fbcc00220294a800e4080035f00ad10801208037d5011bd48066080004914bb00806c30f9a8002003c2680048080037100d5f880a04a6688006e080e1e50003bc81d20800239292ea8808001bc08011a0287bc033c084f8fb0000d480d80800823001e44804e1218e00006080386504ddf4802e0805aa3005418800808021f1002ea88016080259f03180c800608019b502ab7080120888ad70000fc800e08003370100d0800a0800b3f03a89c8006087f537000030800c17644800c00a6d58001208015f703dd4c802c0d0b64002e080003d05d2a08078,
  0x80016f080023b01284d00f0049e24002a0800c0b030ed0803212c1f4005e08669d300003080148dbb780010084c8f5000348812208079c90013c480c608019c70d3af88010232098003c0803e1d02f9a081a008000b5337de08126070ccc037e0435e80252b0dcac002808012790e0ff480489d299c00d2080003b072db0800808000e902c860805a08005cf0192a48010080640100c8c480666a8600000220e5d4001e5f3b400096084b1570000d4802e080767300bda8802c080cf07000b20801c0806f8f003d68800801cbc8000a08125db001704800caeec64001e080100f006810800e08003a9017384801c08019b1009abc802407c02c004a08003057fbe0080522a11340012080004908004e10332b9000c08020fb0172e0805a0463ec009608001b759acc0808a0800f7f0022a4805a0443e80038085fa8f000058804c07c350014608079a30065cc80ae031c5805760821a790004548102,
  0x80004f08000b383b9910030a7bcd0001e0b223400040802b13010224807e3c26d0001414f9180004d7e2c00012097be4000221fd780006080428300151480280408cc00660800047042090805a0802777001824805a9931f80008d68118024a12738c001a0800be10025d08016b10cfc001201ffe00084080112703dc3880141623b00016bb794c01d6115da8029815a99800ae080015108006d900ab3d000608003df0867c081940801d09000f6880820807969004374801a0803623000e20802a08cf6b3000064802202a4f800140737e0008819c530005c053dc8001608000977d753480ce080052f359710801c02914800020800f5b096ab4802a08003a91751008154177888032002a38800300800427134ae88058085a7ab0000a8802a08003376dd01c8012081a8c300021080320807883000b14803603964000164003ec0018,
  0x21338400d43cf8a40024832264001201b3e800100311e8007e0800599694efc806808096d1000cf4801207b0880030080c919005348801c02e350001401bdb8001009c8e8000e080c3470056bc800c3aa944003a080032909daa080ba1b97a4061e4cd5b0006608360d100009c800c0b5974002c8aa99c00840353540030080d2bf000f74802408037030601648006080085d7e7e08804e42e9b400820e04d800a408003e51c657080240800a99002d6880361d9e0400a013a6f4001208012370ec748802a0802fed0036cc8026080594b0004d8804e08c5e400f61e70f0001008001610296d0802a08014cb01c5cc801a57d92800480955d80090080033b0c68d88204080621d008a70803a0800f171647b4801e1b72c00060080021d0141008038090d30009607df3c0096080044907e51885262ff244012e,
  0xad408005e097056700000c801a16e748005e0802b3f00f1ec8032084feaf00003880362b3e1c003c07225c026801ac6402b80802011080c64810e0800959002148803204e0ac00fc0815e990000f4811a09045800400802309067b788036d1dbc4001e080eae500063080260801c450200bc801e0b9078001808029a7001a088022080179b008844804a080c1ff000d0080ee4513d40096438d9800e608191d70002e4801c0b418c000e05bb380024244b50005e1c1d9c00600805dad01efcc81e204e43000d2080970f00358480be080077923a870815608087c5000ef4803c17e26c0014080275f08d68c804e0800e95004cb8802a5dc79c0066268e380042080045505ce54802a0802fa502c35081660800d2109caa4824808292990001dc802816b09c006e080ada5002a2880f008047cb003a588040080051759f958800c08005b3098a3080c00802351005a9081c2,
  0x800c73009738802463aec000260adbfc004608030a3002fe880d208002bd0092ac805a0a6410001aa6157c01c811937400484eae2c000a0800c31002898806606105c0042080800b00787880cc08062d50018c080860806ac900505480102f093400363297a800980801337068a388144080015d080018d15ed5100100806a4b011a30802601e52c0016080132d00859880da08004c700415c83300fabec00ba0802a130016d0803408015f70d5648800c08002930163b0800605cf940026180a7800b43497300010029250008a98b71c01a60800d7900fc1081440801511001f28804c214290003008003a10aa01080240800b9b06efb880380803ba5000a58801c22aee000f008021dd0a8b40801e08720af000054807a4722d0000a4d7edc00127cf458000239377c009a0804c15002a60806004aca0006c5c5b1800c0080079f0562388038,
  0xc0ba400046b7cc8400380592dc0028080095f08e2548056345d78007008195070003a8808003e69800827b7e24049408014b7009274804608227b1000150803e083aa870001b4804c0800c2500891c8002080037302135880b4080008908b7f080100803199001b9081560806e17003084805408001cd080039701203d0164080055d00c904820a0b28a0000acbe5540014024b84004262f960000a0801c2d0b049c80320198b80052080076106cb4c803608001850cf6a88014bfa010002208004b1021e04803e0800e9b05f0f08028080001308000e39ab9610158080835d0006b082e2024fec015c08163c70029a48186080150502b4a880040804b77027a2080440800a63002408805208001b13b32bc8036080002b25b0d880140800d1300cfe080280f15300002084ba2500017c8028043a94001e04560000120800185016b54804abf0be800644c7280003c08011a50039d88032082a71b0000c4844e,
  0x80024101d88080120dc86c005a08011d701174880740572c000b80800b7b021330800c0802da100106880d4080044f06b47080420856de30002d4800c98aa9400a208050b700427080640800de7001008807808003df01963883c62f0e7401a40e816400a408040eb04153480420280e8000c0d73c000400810c670027c08006080098502063480083e677c0022080062b0052e0802a02741400860800281025000800601ad34003a3f6a8000440cbcc80064080018d008f70839c5dacf80026055bdc00240800fad0c41cc802208000df05736080027a7904002416338400a03b54ac00da03d1e0025e080248512160482b00804f87033e048032080119b417160803c080044912434880340805a0d006d8080080806647000c70800a2ff0f4004e0800bdd05424080080802aeb001390801008008a52937f080080811f6f0003808034aa6268000e0801a890017b4801e,
  0xe327401ce09a87350000188056c6015400360334400228082076700061082ee080017b00bcec81263706a80034080120d47d420804a19691c00240818cfb0001f48004055d640012080c853000e28805a0801a05002574800c0800b47154b0c801eb42af0001a08003010105a4817a0839511000608801e02ca44004c080033503d5b480d20801337017c108018033300000c081dabb000078804e080019902f46c8024080018d27846c80440781e4008e0801ba7130020818008009070020a0800c0808a6d006a68804404d240065a6b5a14003608021f50152e080462c71ec001a39c9a0004c0803db5001e78803203a9e400520818589000cc080a21f8f3c001208005bf0034688026146fa4005a6e372801da0800f07007da4800412ed6c00ae0800833001d40805a8fbd7c001a080a02100351880220800cb30c0b04800c0c9dbc004a080941300bd988034,
  0x2c0ec007663ff90005c080046918111885e6080277f00e6dc82d0080045d0039e4801ec29f70000c690288001a1cc5f4000a080098549c350803628a904000608006550cbec8802c1601e0002a02c02c005aa8c7280018080079f0188d880040800061258ba0802608000e902948c8040080003d080080f051e350018080575f0123e480060800fd3003828800e08000ad080010f0d241d00f608003a1009190804c0291a800269f65ec000c073eec00ac0800ceb34a46c818609b070023621ecd4034e08000b508001fd03078901720851cb500015c810870d874002a0803aa900aaa0801808000a701d2b0801e0805cf9009294800601ba080014080001f141680800a06c00c005c0804c8d00182c800c01a7f40012080403f0319b8801e027f94009420196c00806d735c0006080018d024788802233387c005a02e0b0008602059c00c40eeddc0084,
  0x8016cf006d7c81ea080017f0270c080fe08f17c0174115244022c0829759000294809e14af680066081f49900008c801c08020ab00cc6c801a6499f000469839ac008a08069a30008108048ccafe00030057c0000481087b0000e08001073b1d54806601f10800460e6ba4008c595c7c00b208059e3000480800e0804fbb0031ac802a0800e35173bf081cc08003d702011880060465b402be08068ed000630806e1bf6c400700809b8d00bdcc806802ff8c00240463f4009608017e9000e5083dcb66b6800c008001610800301011629002635e7fc004c08001f306621c8006081a1470011e8800808000c542cd58802e08007c900204c801e3907e00048080017b1626f080142d17480036242fcc00300fc73c00a801acfc00be08005950cbbb08050046cd0004e1bc004000c0817d970000dc8084080010d06391c803408000e50d503c8038,
  0x800611007dcc800a0809acf003a80801218fffc00623e6f9800040553b000120803bd10005048192128aa8007e0800049080009d0b7085000e41c450001c08316fd00073880125402040050cdcf94006608165e5000e98805a08025f90010e480122f7790000408027370e9ad880240e9ac0004a08067df0002d480100805c2f000fb480321b14a8026e081193300080484da080bde30011b8805a080056543235480060802627001f68802004c6780064080ee4f00123080380641600016080017f039c9c8032080045dbaa6d0800c3e9fa8000cdb9b200012081e0f100023c802e08023d5070560801e08092f300129c8038080087103810480721b499000189ae0a00024ad267800360813f870000bc80100801a2f000f54807a47e028001808060df004cd8804208024df0007e4808a5603f0007e1a61bc00c601bec8012c07bd3000580281400116,
  0x8009d9b1b0a0806e080041900991c854c2279a4007808023c900085480100806ff101d67c809e247820001c0800a85015c4880120813c87000e1c80540800611b795ac806e435d40000601c10c00522afb70000e027d64001c080848b0003b480260802a5f070490809a053454001a0837ed9000398808e28f8b4004e79257000a80289800188080d3a5001db083540800c41002ba8816e080494501088c811e173550004e01b69c003208002e7556d50801c073758000c0800089044220809e19f7e40112081acdd001b0080120800301036b1c80020c7e68001e08005ab08021c805a0800c070cd9488022080464300051c803202b1c00022082b6c001e08011a70018c080260800595030a34807008017e903fc2480503b215c004e0800137010a68801c08c21df00006081c82de61003f202ff0c008a419c9800840801091067f30815c08028c103fc9880a2,
  0x20d2c002a045af000ae08018b3120fbc80520f8610001408000970dd4c88018083d64b000098804c1dc7c000a2080ba070011ac806699ad100054080b080038a4a9f800ee080136d06d67480320e5058011e02bd4c000c080018500e0c48578705f44002277025000b005d610003609a144001003ac14006e024428007c086c8470001b0802686c7bc00160800029080071305e4b900541431f0002a0800dab018b64802a6d4358001a389e9400c40800cbb00192c800e0806fe30047308016080033b00bbbc8012080052f00bbe0800e5d8e4c000a08eab3b00003080bc0800af10a15b8800c2dc820004e63fa24000a080078d086f10803c08b021f00007880440805ddd00047080cc048b38004e081b0250013c4805e527640002608ed4f100002c80100812c1f00066c81dc09d91c0154da3a9c003208007e11009d08058,
  0x2078bc0082080004308001b11922890020a4840800a8080cb350001b88016080012515d5e4801e08007ed0035d080260738ac00f0d10d9400520cf780002008037f103934080ee0801f9d00d4f4801e3f9d3800240802b3f017fa0800ed1020c0010080328d013d048038087b81500014c809c01b72400a82aebb401720599b806502f13e80012080fb3f0002a4803408007cd015d2c80240800cb5091f1480a40803bff0013dc806a080321d002e68803ed2752c004e11512000340803445030288800603d01400205256ac00480809b59001dd4808408006fb6fdb2c806c16e32c007e7bf8000052080193101c8cc804e0802fed00a440803608001b70d3fbc80660381180038d30bf80064051f90008a021e64005415ea9c00740833a2d0000ac82682a216c022a08009c705dd7880be6dbabc00ce0c185000d0080467b01593080e6,
  0x3de858003c061b30001e02915400c80800a7b00c704800c01ef34005408012af0068a4800604df7800960cd1dbb000004802e0800281080074f0066310014080026b08004190177c9001808003e523852880a60b8f74002c1afbac001c02847c009c0ec06400ae037b7801b80a39233000008802462d410003c080e93b000358801840ade8002ab11f3c006a08003d1035520814c0809b770017088016080062f0beaf4800808007c308b0e4831808344401e4080050900510c805a0418e0005c0263680018080042d06dd188064081a245001350801a080016f080026505b5a5003a080d1c3000138800c08170710002d0802c038c68004c08000c10223808084069a0800120801609008ebc8002054c7000120800199080090500968d001c08010c1006d5c805c03163c00300800125016204802a540b78000a0801145054e348540080018501d274815008017630483b480f8249cf4000c,
  0x35e51c004802a23c00240c1cb4f000004800408001a505280c800c080479900f39c804aa85ca800c401c2c0006c05bcc80102080881900b7848002019ae00076080002f08000bf0f0385001206c0f0002c0bc3d80010036dc8007e080048b013104804408009d9003b8c804c0800fb5093a5c803e3b344004da5217c4033019caec00960804133000980802e028b24001a62b3d0003a0ab40cf00000c801e08030710060c0804208007db0df794803002846400388ba9a4000c08000c701304c80160336d800560800e9b0163cc800a0196c8002a08003730edb34807a0507e000ca0748440006080102b02b200801e0808fef0007bc806608ecafb000018800808064f70016588034019980002a0800d87028a0480ba080c4910026e88168117858000cbc5ef0065c0804135032f78805e1a39dc00080839005000044806a080062b0026b88018,
  0x8000ef080021d05159100462b4724000e0d4c6800063cc8b4001658b630009264534400160800d8b03e58080fc39b23800420ef6040138111e1c00fc0493bc0092b6874800e808006410b3da8810808005030041b8803824c0e8001e0807a9300143c802a080044f0202b8801e1519c4018408030c703a5fc81ecceccac00140800e270d1a7c801203a070005a08002ddc26d5c800c08007cf0025f4800a080095902145080ba024b04019238c868012c08002330131a0817a0bcb8c0032080074b052ca880060806b1100126480ba6c365800a208001611cc10c808808922f9000084805c04784c00300800269010db4803c080127d2b444c8054081cf01001b74807008018550115ec800e08000c129f20083480800d8101e530806008012794619b0800408003e50207a8800ea4eb8c002a0805aa9002cc88082080051b0075fc80320803feb0012d080540ac2b8002a,
  0x8137400460801b3b001a2880140803fe9013af0804c05416800740800283036d30825c07a29801ac14426000fc4c12b80004080004708000c5034561004a080065b086df4803a04bbb800140f8750002216eda4005605ff00001c0869ee100004880b4080dff3000120800208090c10001f480280823cab0006cc80a401eb6c00c608058a300365882bc08107fb00084081520805a2f000ba4801c08004450176f4801e6213d800201c5ef8001c080ce93000ed0804a0800e59099334804616443000de0800049080007f05801500240800083080010703e5bd02b4595f5400a00810525001bcc80081956f4002a08003f121d10080240810ab700036880660800745005014806c08290400f4080ab9d003894806e0800b5d0029b0802e08001df03cd8c803e06dc18004e8cff2c03d00803929030e4c805091cd0c005805577c000876affc001815df3c0004080132708da44807a,
  0x84a0a70002c8802801b4c8000279105c000a080611b0015008014028178009408002efaee55080600800853009810805a08000b5080025f078f55000c080045d056cac80264c626800100800eb710ed38803c080582d0032408032026a7c00a021581400783827940012364fc8001e0800cf108f4b4806c04329c05280d77e4000208d1f5300002082b8081c08b0000d0803c086818004c0625e0001e080033b009b3480543c513c003e2542c000a80d8910000403f8e80014081b6790014c0803c32b8e800880a62d8001e05c8ec0048080022d00756c804a08047870049d8808208eae95000054801248db30004208087bb00e364803c493314001a0800d0100128080600800aab9c70c0803c08056d502a6e8803a0584c4001a160a2000960803b5f020264805408000836705ec80428d6208003c08014750ac130800a0a62e1300000c802c,
  0x81654001408020330923e48010274bb400f8041b1c004e43c9c0023246f9d400a227c82800380b51f80016083ab850000fc802a080279501cd58802c01d93000d6081284d0013a481820a162002c8367d10005408011a7003828801e7df91c00260e7e60005808000a308001eb1eaf510036080206300609c801e0800ffd017e98800e0654d4005e0804c2103d650803e08002e30800397019c3500360808c99000f8880040507c0003808047c30016708028189600000c0f23280030080dd8002408001c91731c08014054b6800dc023520006c059e380002050624001205cae000060d203400ae53cdc80034020d90049a0c773c03f008005f3037d0c80c6154cf0003403cd9800660e18c4000808184e700010480180801241004624800a0800a31004ab8801808b9b3d00004880600312780008,
  0x8000650b10e4822835241c027e081a4b3000550801807f540003a0f23940032080f82d0012c8806a0ec1fc007e08068630177d8804a0394b4004008007c300d3ec803236dde000301151c0002a08159cb0024ac8196080046927054082520814cff0005f4801208073df002aa8801e0d4364006e05d3e0003c4638b8000a058e6c0014382994006c2def840010080a30100219c80ea081500d0007e080ec87c6c800e40800f6b00f940833c080042782b158806c941db0002e071bbc00546fd764002a08002ef080042500d6390002089255b00004c80421debd0000a19683c004808001331541f4800c4353e4000208008bf30a2d0803a70a8440098080620901069c81aa0891e800a008000595649d8802a197bbc01c20801aa70d59c0807a0800737029d8c812c08020ab0c6d3c801e24fed8001016492800a8080606b000648805a,
  0x2d9dc002a08014330184b88004080004f9a06e0802c3a2098003406f4e00038080115904a470801205ee440178080980b00a5cc804201a0b8000c03ca80002001c7c00012080044f013624805808000ef0cfe7c802c0801b2f017a4480600717dc00720802051005fb080f60802d43000c44805808024df00a25480860602680010085fecf0000488014080152b053080813c08001bb0900a8838ca95c70028c08000e30ddbc880060748ec00502e89ac010c19653c00240800b2da53cfc801208000970820f880020825eb500070c8024080229d005dd48096080153d0070d080be0800a3101d3948012058a10007a0719440004080227300072c802402da8c000801e994005e4de98000b6080385300041c804e08001fd02067883ac08004a3014ee08062080147110f3c4801c0801b7f000bc480200355fc00180828a0300013c8006080035f0050c880280c3618010e,
  0x801e49000a748156299cd0002608274d5000314814208046810012c08246023d9c01ca049de000040800f6b00ad28806e388ad40018081a4ad00124480420803ffd01125880040803e11001f80801e0802755005ff4804aa31bd000300800281086470801201b22c000a080037312778880140818c49000e50800608013af001c3c805e1c4bc801ce0801ec704b56482880834fc3000114806608027b30013b080720803e0902021480ea2615280002080051b003a84802a0800745017920801eac54b4006c3ac83400363755e00018a189f000dc080028336c49881a6b22154014208008ef086b0881b00813c99003dc8801222cdac001411f93c00100801369171294802008006494ce71c801e0dcbe00028589530002c0804e1d000478803007a2a8000c082a5bd000100813c03ff4804f8892a5800120801445004434800e082ce6d0005f88012030bd4003c,
  0x800b93029634800608000496b6208801e04bc9c001e367bf0004408054a9002f688030112ad8009a08e89c003010d8a4005c080263500e75c8064080c4f70002ac80183b6c7c001803ff3c0014080006103211c804808e654004e08007c3022ac0800acbe4dc0026028d20002a0817a3b0029b4806c080069d004cf4801c0802b6900554483a408893c019e614498007c08a000002a0803775000dd48054189aec00381f87cc026408007bb009ea48024055214005e08001b744e6f88032080332f000afc80460e4438001208b8e4003027e3c4000e121078000a08018a700b64c80d207278000020329cc0040080257300627c8054084047d000204809e080074b05ac588012080042d038e04803408003f101cb24804e221c700024d9b0780036742d6400f00807f6100ab8480189fb40c017a080958013e,
  0x8010850038b48058080010d010c5c803202b1d80090080005302f9088042080300d0314fc80666df95801180800d3f156708805a08016c30110f482d608055d90006d88002036f74004e0801021001688801804608800309d3b680004a7dcc0003206da0c003a08d3480038080079d015ae8800a05db1c001484a00400420832e91000268804608043c702562c80560800e5723780080340805d790002888008080dfab0043a882389c91c801940a6d90001e0800d8b3b9e848076180002b29092880360800c1102115c8044143c2c007008ac99d0000cc80c208013ed00e3f0800c080138b040358803a021924002a080002f080014b296671008c072e98001cb39640004a6cbbfc01f2122ed802b6082f731000954807e0840d870001e0800c0812a85000798806e0801ca50014bc806c027e5c00ac0802c0f090084812e080144d0556a080ee0829f4b00008481a008003370ecc2c8028,
  0x6ed1800a20803745000fb4803c080046309ea0c80680d030c02580800943021db4805e01f800004808000c510cc5080542b9e4800785a4158002c01da800004080314500e0b8803808027170f44c8803ca2a5b001262e603c013c0a02fc00840801655001a7c803204d620003604bd5400280b315400c80806e9f005144807e29f5b8012a084491b0002c4814c195d0c007c08008adc575dc815c08008270246548008594ee4014408052bb000d94817228890000904ffc20000c99df68000231f3ac0060059a04003c15c0dc007c08015910ae774806208001b70b30b0805204020c003e31d2f0000408341d50000d881b808000c7080017f0149c9000a080187f1bc2c480740803d3f035914805e08001f3012780803e39e0cc00a008000970800425031ca501fe084c187000078812e08016db000f94802e169d70009811f120002a,
  0x2df76c00c0024fdc005805337c0072080013307b3d880080807d3b0009e88012c8a60400186d7a64001208003b909fc20803a06b01c00360800853004c80803c5f053800f80ddf98001208078dd00977c800408a36bb00009c80f60800eb14e0c00802a0310a40012080634100052880120801a890033b48066cba5e8001205964c002008048cd00f76c800c0f4a2c00705b9e84001e0808b910039008026080026908004a9007a9d00460802ddf0b5548811a1184ac02ae088a6a3000028800429ff70001a080163904d65c803408a63e1000054807e080089f039df8800c0ea060000804b950000639d9fc028608005030044e88048558af8002a1c0dc40032080ac8b002cf0803008360850001108010081981f000210804208096a70019448074080a10b0059ec819c0800a317c361481225d08a800300800511004448801204c97c00160800f250549488030,
  0x396c18016801db0800080260d800d0082795f000438800842ba88008e080421f01edd4801211fec8005004c778015a228f2401460be61800d0075d9802d259798c00180800f430259dc802e08556df000258801209a56c00060801b7f0385f88008085341900006880461720ec003e080161b1bd30082f408013af0023c8821478c51000248fdaf80002080232702a404805810fb9c001a080308500a9c0803a080074b0052d480120800c11053c2880360803ba50005c48014080735b0027ac801e0a5f073000008802457dcd000281b4a4000260800511004c3c8036083715d0000b88010080116300ab488072256fec002a021510006e08004e106095c802e6f673801ca0802ff900055c802802b524001e100010113c45880920467d400d02a0a1401fa0800bcb001ca084f8090044d0000508034080013702bed88020080143b0b1f688006,
  0x784a4002a071f70002c08005f32acb3880228ae844003208152b70004d0801e0800af300a0cc801e08338ff0001d8800601c9b402bc07fa7c007208009a95f9fd0822a40b07400425a90c8002a08021b5000d84801e080051b0e1d488054080103f001660800a08028ed0d4a54802c0816d7500160c803c0809995003a1c80280802a9d001b0c801808001e7059f7c8192023d78002c080060d0df1c081380b7c50004e1443a40040080663b00a6448132964f50002a11691c004e01b720005a08007bb06b9948074041fd400248df004000c0816bd3001e7c802439ee4c00408e569c00480824f5f00018c801e08009e37f42b0803694d46c0128080004308000dfa5638d024a0393000170080007f0282a080420818ded000ca48004080071f0046bc8006081b0890020888008080c0b3000748804213ec5c002a080022300e1a08018033c1000c609f5a4008e,
  0x80a1750001dc805a08014b70023608030961f40000408184df00100880c2081a10700086c85a408008ad00bed4806201dc68004808004cd18381880520801d99000b64814008004eb217bd48006080035902ac38800a0461f4000c0800a3901062c807e080c94100054080200801db3000c80805a17e3dc00400c120c0030080d28900188480120800af102dbb8800207fffc002808001b708002f50197dd001a031e40000c742a4800586ae108006605094c003604bfc000328f073400ae885c8001f608011ab0328d48152079c90005e01cd34010208001df08002ab00ab9103d40288e800160803d2d062ea480204c2ae40064080314b000c84804404bb0c002e080028702e6b080200800527010db0800a367cd40008080b999008c548028080222500417c80980800059330a04801c2d0c54003278e350007209821c00464186800246073a4c0108,
  0x81e60003a080139d00273c801e080243d005d3080620800b895014b480042ba814000e0800925002158802408011ab001ac0804c515838009808004e1064448803a080528100210c80c0080008b02e5e4822429647c000c080028300763c80c43fc09c00600800a8101137c802ca7125400340bdc5400da0800cb5005b58800a05e50c00020800b230432b081540810f6100124880320913ac0066623948000c08000e503e86084d208ea0400540803f370412a480382f1ddc00521ef000003208010fd05c1348106259cb0000c080207d01a3e8804427edb0008e3f29640014080884300991c800608008bd0ad3e08052107ab400200720bc006421de8400120802bfd00129080080800c7364b2c080a2081779d00074c801e01d6c000340981a8003c0801fa500bfa0801208715090000848042080025156e0f88018080058f1b025880960801b23016b248104,
  0x81381100021c8032081458d000370801808020c3040b20805408004bd4d7ea8806408001851aa75080ba9a60ec001a08000e50ce068801c0803d0d014e50800e56dcac00ee08018490d4e688156080201d00f33c8170119554047208000ef044cb8802c08041ab015550800a0840e55000174801204567800140ff0500048080a00d001420803c08010f100cde8801e080008903603480280804219039b1c800c17610c004a08019b50078d08024087fe8006c0f9c10009608021350530a48016d72f9800260836fc50005fc800a08021b5005c28806208035a1007bac814a08033eb00460080040800f4d00aa58802c080157d1eaa608084067e580004080038b08325080b46208f80050020338004c08036ad001b30802c080006d08001e70bbe29003001bef80012a8c17c002208577870000308018293220004808000fb0800419028b9100780801edd001860802c09ce98036a02b31402d608168cb000df88014,
  0x80086970b8f4801408029a702597c8004081e4750000cc802c1eb80c00061c77e8009a08002510161048086080582d0016288006083409d0001948060144af400720c46780114188f50023a283984004c178734047608b3567000088816e0800373011aac802e2b986000320802afb004bf480100800095080025f07f0450036536550001808002c50800329031f8100141a6618002208098050034a4802a0800241267cc0805a2a999c00124e8ad8001e080026b0800823007f5d0020067f5400360800aa91af800801e031da400180823f35000a4c803a08007db03c96080440ba6680064080004f080006b0e74b100420804937007dac813422dedc04023725e00214126d0800360801db30007d480120801fe1000df880320802db50299548066080022d169078803a08003d1003fb4800c044f1c002c08030cb042bec802e03a428001e1c6ddc0038080376104bb2c81ba038ef80012,
  0x8003370531f8803a08178bb0000e4800c6f6354009008000c101a19c80de08039fb003660807a0803c65005d4c80120802ec10011f8800a080022d06dd1c80842cdfb4007408038ff05974c811e080526d000e2884a6155ffc03420520e8004c0800bcf5a04208008080473901ab9080460804061055464800605a9480020080042500683880703ea6d8006e08077ef001214804c7367f4000602bd58001e08018c100b0ac801e03c420001219b90c00501ef4dc00300654dc003a0803c0d03f888800e080adf9000d0480dc09d6a8f00000c80260a9ad800040800f0d00a920800e0490dc001e024e38039a0801091032c9480ae080bb5b001b4881a0aa8b88003a1bb5bc003e6725c800180b6b2ff0000088010080043f00aa2880140800515326b30804001e5d00018080002f08000c11484a10060082112d000720824c08000df08000e5026dd900323a2e54002e080025708009eb005e690066,
  0x80570700076c80d60800a7f00181880120a9fbc004208001af13c050802045ba500022023fac003608003a14686c080065d32dc001a869200013002c220013a0ca37d90000048016080007103b100809e1c498c019036e5a4028a0a585000225020d4005a44a28800420800c5f007aac801a08019b10039a08012192d94006c47dc2c000a4573b00020bf94d00034080047f146a4880a408048310199a0809c0800b6f179278802208004c716c6bc807e08000c7024828821808006c5016e68818a0809cfd000174801a08046e5022510806c1de288001808020650fc098806a21ec7c00e0080013d0879ac82e2b7fbb0006408ae5800da08598f900020c8016080cfd10003488068029e58004c0800c95008e80806e492dfc000414622c000e081101d0003808010080426100162080180439b0001e0800293080036d016015004a08012b938e420800c,
  0x8000255198ac803236dfa8000c01d4e00016082077d0006b4805454b5ec0318080006d080008b03143502fa067d2800144a6200003a080067900a79480cc0800239015e4c80080802b13001e5c80120fe9c0000a085a98f0000b4803e08e2e2b0000108016036c240062080033d087340802e080045d00426c80202bf96c000c2df2fc00120802737030ef8804e19d4140022234528006207e3c4001e080f5f90001b8802a1ac44c000c01982c0054083499700089c8036333e38004808018ad047f388036c1322c000c080405d00044c8048861a84007e3fb7f800460973440014143954009a2e668001869ba71402ae080037718fa18801e08000b309115c80be08031a9001ce080c208035e700195480480808cdd0008a4802e08004cd00591080184089c000ea0800bf503039c80c8080008b03b7ac811a08044fb018bc880d008001bb22dda88002,
  0x8460cf000074803c04a58400120800cb506bae0800623b4fc000a088399f0000c080380801db704fcd0806403640800d808003a1008c28800246e5540024081ddbb000fec8016081315d000d20800201f814000c080039708003b900556d001806878c00180443b400ee083ce800c20c785a90000048022080280702304080020c1a5c0066080be75000e5080c60f4574000c04c82c0094c9956400bcba432400460b5560005096a1800588080065300a330810808015bb1f8760804685f644001a081d9e90005608010603d80000c08001f7070398802a080043f6611ac8008083164001e0b6ea2b000008802408021d7092c80808208cb14002a083ff5f000258808a09510c000e08074e7000cc880100800fe90030a880428c9e44001e080df69000138806c0264c000b0080051b015760814ea517c401861e08b8000c38b1a00042,
  0x80366d00521c80166d36500002029d7c000a08961ed000018801404e05000820803e11001ee48036c72060002a08124cf00021c8032037bb8016c080064713bcf08330080035b02f0d080200346d0003053f2f000300d37b0009c08039830044f8801c0803833001c8080060800b2d0ff9cc803c9739440032179638000a080021d026b5c805a1309b0016421f06802b84eb1c800b4080745d00bd10802a0800b6f2262ac800608002870fcbb080247af8a80004080574d00948080240800c6d318ee8804a84f334000ab7b370005608040eb00043c80240e60b400540b698c001c13d2d40006080565f00183080cc028818000813c928005202c874005608001610143188046b2b8c4037e084f831000270804e0800955012da48030068cdc009c06110401620800101036708835408352e50000f080180352e00032,
  0x1969d800e478974000ca0804de10009fc8002080a2070026d8806008028d5008a9880ea4c392400040802543008a9c8054080a4f3000ef4802446b9cc00060ec850004e0811a1300053480424a1990003c044bf800687fcc280010081883b0002e880360800e1700213c80300800a9f018dbc8072048b58020608a675f00002c833c09662c000a1fc5c0002a0346ec003c32a63c002408036f700059480540ef97c000c0905a2d000024804a509f98004008692e7000108802637472c001c3ffce4006002588400420b8290000e1037fc002e08008510048a8802c0b9e4000a02613000044bd2768008808123d3000378802008071e10060b880040800607035fa0801810eb100024081049900010880a808002f9006a98801e080020908a9b4804408448af000154835401acbc0106080067f016c20801e080044314f7cc8074,
  0xa8aa8500000c800c068bbc003cb9e0a4004208000b5075b708014132d8801020808261000254802250a120014c38dd28016eafd444006408018671b158480260808c2700aa688438b03878003601ed6400060806943017870805210ca3400de6f495000a816bfc00002080130d0056b4801608024a1112530807208055c900a70480fec7a2300028080006b41b7a08002bddd54006408079c900e18480362a5658004a07c2dc000670d7b8002e1071cc0074080149915faf48070080e8bd00072c806c080064d83becc801808011450109d480d20806f0d00e1d8812605d84c00908f694c0002080071f2107e880400800cfb0037f88060085d6770001c8807253a384019e0804bcb0391f881dc053e10007808003f53d064080484686b0008e026eec003e791d9800060f85ac0012080217d14346880be0800cc700579c81b2,
  0x80228500148c8016080229f11598080120803dc90246e4802a642a980080080c6550050c8805e08034f100444c80380800f3101f93c800a080311900ecb8800e3e404c0112310848000c080039702cd308036081dce10003cc803c0db3b400c8091cb4004c08034c90498cc80188199cc003008205c001a0800c910024a0800402cd180012080076103a05c806c9b505c003608016750010b080d2080223901434c80b60803d750060a0848608006fb2e59c480960e3cf800460214ec0006080021d007c5080487614c0008408030e502c2088066080047f00323480602bd70c001408025cf04b974808e080063d2a48188122080d5df0014cc8186080008901f528805204929c008c08028070032d480226c6918003249efdc00162d7f08003c080015d07e81080aa1a46f4001608230d10005708030080065b0591f0802a1684bc00060800cf7004e908014082494f0000e88022,
  0x869cd100003c80260800b1b0d9b10800c07497800f0080044f0800527005849001e0bd52400840800b4701aa94802a0800d0301cc608022080727f00672c80a2080023908005d50064c9000e22e40400060843163000050800c0233a800ba03943c0006480e38000a08a24c00620802b3f0052c0812413b498003808093a70007a8808e22d6f40198080092b04d63480440800bcb001b64802a0800ec3031420836408ebd801e608215c90001bc80720d6cc80006082d8b700045c80500800af115e64480185c2c8400222890f800140804ccd0193a08078083bc17000110803a1de7dc0026097a96500001081c8097b5d1000020802e020b5c0050075ecc0030080443f00185c802406d75c001208009ef0040188084023530004608030b90067148008b75f6c002e0815f29000c18806003d96800a80801b3101582881461808a401869afa30039c980b7800c6,
  0x803cbf003e18800c0800c8904f0f0806008000ad080047f0338b1003a08004fd005dcc81a408014590047c4802008003050132a4800c020a740034080020b044c3480a40b954c00700800b5100945c817422adfc0044593d14001e080121d02a08080460b95140032149bf0002204212c0104042a940006080534100561880a0316848006c08eede3000060814c039418006c08f8315000010803c5e032800160800cfb00201c802608000c701ea4080060805683002734807208079d90118708034688a580210094038000e3dae4c002e6853b00038068620007608049e50056948056059e880046094e86b00002481922abef802f0055838004c080042d4f46a0802008270130000a0805a08009ebae2be4800c29f654003408020ff00e724817a2fb75800320801ee30107ec802a08005db01df8080120a79840006080b07d0055308006080052f03fbbc80c4,
  0x24424004205b558003a08004cd06357c80a208008275e5a5080aa209a1400040801b5503099c801a08012b5002660803c08009fd0038488030081b031000098802e4751f40020b898f40030089bf401720ecd18005a08077ad0185048018080062b08c79c80d808003d11605cc8032580af0000611c4040054080075112e624806604759000a2084b7f90000748082080dc3f001c3880b69c0344004c1d685c00120455400048081a0230002d0801e43704c000e080016f04e1b880e408000c7022490810c1f489803a27e480c000808002b30202048022080016f00a9e080080806227010f9080360804be300066480360801a050358e88004080179b0a2390800c311748001a096cc03000014806c0884f250000348006080b915004fc080060813f3f00170c812c0801e490ee5ac804e0807621003dc0801e08d5d400368926b8004e0803cdd03cb2c801814ffe40012,
  0x8599c900011480080805ba300c46480a233d048002e0803a0300657c800c080030578893480427acf70003c080116900217880f208021d702d884817208008bd044bb0807a36d424000a0b02c8006208009d903f73c84140894fb500010c82b68417700060083089b000210803208001df0373948004080399b000f6c8038080300101a17c804c08289190000b4803208002cf0ed698800423dff0002603400400460bc62800060800481058a4c803e080026b08003f10068b1008203c3fc006e0802e9700253080a80319a000480d2cd0005e0f2a240056871978004608008f57466ac809808a91b700002c801c0803497000a1480bc2ee9d400ca0800dff2f6ef8826a0209ac00140802fc300ae1c80182ca16c00d260297800061ba3fc00162111a003e61e6b5401d807119c002008016ed03edc48042080017f01e220800a2d8784003c0962dc0014,
  0x84af0500016880080800db73f8d28806608000e9019474801e08001390169908004080185502cfb8802c082e57900053081a4afbae80072081900700092c808808002e302e524802c08bb34001c0800a63325f1480680808491011dbc807808010bb0214cc805a08f57f10000108046080027702237480080801c4f002c54806403702c002a062328006c70596000b4080109106f70880ce04316c04f2ca9e880082080107b06db848006080252700e9e8800e1c7b3c001c07dc7c001e08028df054738801208000a708002ef0e615501bc0870c250000548054084954f0002f480140804ed70026b4800695b9a00024080025f177a78807c4c67a0007208003a902f94c807a0800b890124a88186080020b008c8c8058417e4c001e1ae4d00092080045d6373e4802e024f90004e0801da5000bc4803c2bc524023c0418fc02bc081289b00030c8098237a04003c04330c002a1c0e70000a,
  0x192e08008e23add4008608064db007e708018597760001e087ee40024080019909d83480420800251038d38801e8bdfe4002a0818e7d0010e880c4050400005c080179b00f5788036080240b000ebc811202cf28023c0896c00018041350003a0802b3d00bf4c80a808000a3089b5c80020804d2902bb28806602e7bc00b20d2048025a081381f003014833408442b50002c480420800cf700124880084a1c68003c5903b000ea59f3ec0042052538002a0801e95001c84801608008f504c7b880381ad458000a0805827000a2c80060800b5701954880ae4204ec001ebe6110003620e17c000809769bd00001480c0080340f001e44800a881ca000123558cc00546efe1400ce0801cf900417880520801b73008ab481dc175144014a104288000608003b900b2c48042081e42500039880ac0800047080014b0d3921002a08001670800287041a850312,
  0x800b233efafc8006080013904afb8803608189cb000594800c080125f080064800e080067908006d3004739006a0804ce100d8248024080078b1d96c480200b23b4002408012b90105348070080007f080008b0a1f0500c61696380048080098f00205880c60800f07001584801a524ee8008a1834dc0010652f44002001c53401200800443da0d64802a0811939001ea08030080b4dd00404080220816417000234812e02db2001960fe39400200822951000f2c84ae080006102fd788008080e3c50001e88072034b2c00120846e41000140805e01d24400c6057ee800240800a850ab93080146b1cb800480403a8002208007b509224480061017d800a40ff9a0010c08005d1096e58808004be3800e88d2808012e023b9c0006080017b01c250804002ee90009608dd9cf0000548006bd6e8802fa1af9940006d593180084080008915b2b0805a02ee3c0152,
  0x8034c9069ecc804c080577d008f4c802437cbfc0168080033501c9bc828a24669800580800ae50be248807e082967700072c806c080010702b0ec803c08019cf097a64802408035a1006ec4806e08098e30061d880420c4619700000480061191f800360c05d40064080009d08000c755c2cd00c608007e1031b18814a0800a7b08a48c8212080025702df40803a1abe5400262d6500001e0570c40048080009d0a09c4817a080008308005930406c103e8ace930001a082a7ff000cc4804e01d1e0002a39566c00240b561c000a1d5290005c083a64300015880660811eab002f2480d608002f908003d7008c41000614c76c005a0803dbb064200801223a4bc003008023c5000e4c8032080efdb005a2880580804b0b00172880504528e80034080290300c120808608003d100c604810e071d88022608b91fb000084818e080062f0379f082f4319928003403d680001422ae48001c08000c108001a31451a10036,
  0x801e490045b8800a02981400784a9d84001e08000830800107029f89001a9467e400342a98c4000c080123700c0b4802408000e30296dc80fe08001df66829081423d33a40050080184d040bc4813e08005030242f0802aa2c334003698c41001ba081d7cb00030c800c080031d01a4cc80c624a06801b00800a6f448ea881982726580030080a3e100c228801e081f65700087c8060082751700054c8080080b7cb00245c8024080195101af0c808401e4c400e40801f990008b4807e0c7b98003c080804b0010a08058080132709a3b080840f6e88000673fb54000808004270103948016080059900366080320802eb1000974835a07ad3801303148f8027e19317400a8163ad4000c080597b007c9c80721c4660002e04509c00080801085216dfc8010188d24002405256c001201f6680060080035b004428805009e1e61000008805a08016af000aac8054,
  0x5c6f9800a00800db72053c88020,
]

theorem S0 : RSFrame.seg 52065112000000 52065112997864 0x410400000110500114000114100000414410014451144104411451111514551514554155555405455455554451545515451551555555455555554555545455551555551455555555451555555551555554551555555555551555551455455551555555555451555555555415554555555555555555555551555555554555555555455555555555515451555555551455515455555455551555555555555555555555555515555555455555551555555555455555551551555555555555555555555555555555555555555555555555555555555515555555555555555555555551555555555555555455555555555555554555555555555555555455555555555555555555555555555555555555555555555555551555555555455555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555455555551555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065111991808 0x0 D0 7598 = true := by decide +kernel

theorem F : RSFrame.finOK 52065112000000 52065113000000 52065112997864 0x410400000110500114000114100000414410014451144104411451111514551514554155555405455455554451545515451551555555455555554555545455551555551455555555451555555551555554551555555555551555551455455551555555555451555555555415554555555555555555555551555555554555555555455555555555515451555555551455515455555455551555555555555555555555555515555555455555551555555555455555551551555555555555555555555555555555555555555555555555555555555515555555555555555555555551555555555555555455555555555555554555555555555555555455555555555555555555555555555555555555555555555555551555555555455555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555455555551555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065112 * 1000000 ≤ n → n < 52065113 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065112000000 52065111991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065112 <= b) (hhi : b < 52065113) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065112 52065113 RSData.cov b hb hlo hhi
