-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065130
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:31:06.037487+00:00
-- url     : https://prove2.me/submissions/7245ef53-570d-452f-95b2-b355c148cdbc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065130. Every even n in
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
  0x80110b001b44801808020ed000fa480822c7fa800720668ac0066085012f000078806608003b3003f548006a77000001808006bb26cf7080b6c4fc4c003a0754b0004e080bafd000474803e08007512152d880fc093f5fd0000208112025a64017c07e3640108ce3fb401ba0800e1706e4c084280d5dd000040489d8001e080127300b09480845550e40036080017f1de75880a248c81c003e084eb63000068802a099a3c007897914400960801df50f7bc8801208000e50cbbe4804e028c58005a080aa4d000244801605cb3800560975d40024080d27f00086c8042081a023001130805808012b90039c0801e080235104236c801808005d1029814801e08005ad003a68802a1a78c4001801edbc0014088cb250000a481140737cc00100805f27005a3c800e212978004208103db0002e4800a39acb000261d1e44002a084b395000050962c,
  0x2a566401dc9994540004080305901286480aa0801da500a8d08036080406d0016f4821c08008dd01234c8252080728f01266883dc0800b570672f0802a0a0422700000c801208002510116e8802c0803173000da0800401e1380038080762100c71880367b259c00460776d000060959f40006082ed9f000078801227609c000678f0d8004a08037c9013da4800a0837e7d0000c0801a2611840076088b64f00006080380408b0000c08179fb000118800c02b00001020800067123374807c173f4c00120899a0f000060802408172b70000a882900bfdf8006a080184304de2c8012080006d0544808024bbe408005008000a3080023904a249000407209000500803f0d023bd0825808000a70800199031f4103f608130e1000ff480460648180014c879a0003416d3b8003212353c009008078610043cc804608006ad0075d8807808367e7000378802a065ff4001208001b14b11408002,
  0x829f5d000770803c0486380034080002908000f128fd71002006c490004c08007c9041cb8801804777800300802b6f00bdd8804e0804d59000d44802408018350015fc808c08fd16900001c81aa080038b035d6880040800a619da9108014080768b0048b8800a12ba840036080103f50c958804a080f1ed000de481020615d002a60801f8508d6ac80ba0710500010080017f0b103080960806ef3000b7c801e07ed38000204f9f4006a1519b0001e0806b5900116480840f59c40014080061f00283c800c2b94840480080015d51b02c80280801d3f05a96c80a81e341400080810ff700097480a00802795066684800c080296f0381848024261ce40084057b34006c08015f719bccc80060800b650064b08012073134004e08000bf2e347080665b2a8c0002080166d0dbfe0803a080720700633c801441fe0c004c081219f001254807e08cd8a10000308008159da0001e0800841173b248070,
  0x8004cd015c80801e2bcd74002808008bd60a674800609b5f80014026cc000720800883028f04808e0802ab9001a40800c0802cff00094880780800cc700a72880120846cf700003c800819b1ac005a453470002a08ec2400640800295073e24800e4bf7d800300801efd006da88016081acad00008480440646240082080002b080005310b181036208001610edab4807008010c90268a4801e02b7a000200800295187e2081722e08cc0048206cac0014080cee3001a7480182290c4001008011ab01f92c80380801c0906520c80780801bef00a654801832ab8401a8bf5c4400921522300090080163924f05080700800599009330802a0a2dbc00e408002c5022a4c81ee080645d0068c88064080074f01b330808608003377e70cc848487f9e400080325940016104220003c03b928003c08004ff04eab0802c080fe69001778802a4d27a4000c01b9c4007e,
  0x25b08003c080526d000400803a7dd69c018e16b3b004382d0800000419ff98004808007d3003558803208001af00ab1c80b89db774000c51a98c0090069864000e01e74000662c2144000a08001197c93e080860800949a5fddc803c080055d01103c800608013810d3310802a08009adae73dc800c080531d000314816c08046c9000bdc8042057138006c08009f7002d3080f0640bf007a60800c6102c81c801236002000101c17c0005408008f900b7a88018081e2d10010f880a24cd7b4000803fb0c001006425400426c3510002c06b098003c2e97600040080116901e66080120806bbd0017ac805c080015b080090700c935002a08ecffb000010801808000e908005170322c1007c080438d042738805c99e830004c0811a4d0007f8801e0b3fc4000e03ece00028081e535000b10803272d12406ac08001c10c7ecc8066200000b77a6d880a4,
  0x3aa608001e080042704b7f48094061fbc00260210680082081ddbb00018c800e404ff80058080c09b000258802c03955000c6080321700a0e482dc1dffbc0006080015d5fa0a0803c34e158009a080f7790000fc80ae0802bfd038d188054d75ad00006186cb4000c9e4bac004e9d1cd000140800f293f7bc8800608085eb001a1480040800209080030100ee45005a621b40002a073adc009008008ad2d74348008081101d0006dc80fc0c6c8890000048310151a4c004205a42000440b6f48500000880640542d0004408000e930a778812497968001ac0805803001bf880a229384c019008005db690aa481e2084c687000200801008002412a22e0800801c850001008066e3003f30802408019fd03b718802a0bf0c4003c0367d4003e780ee0000a0801c5502b1f4801e080064d0ba030802c08002a5520078802a1d48cc0082080560b00e6a080d4,
  0x60bc58004e1a0c7c000c08c72cd00006c807e298038002c080153d00173080100803995000c30802a080341b01344c8012070b48000c082d1910000c080920802345003b5c803c0801807196ad48004161c04005a08b298b000048803831f208000608177c70004cc80a60801537000d20802a080179503692480600fae840036080016f4c91a0800608003ad2251a480360800d0330082880020805453000814802e0803e630008e8802a18d20c00200801433002cb4801e08003d71d91588004cc25b000a40811b55000cc88046088c66f0000e4801e08044a50103e0818c08007f70059b8840808001010251e88054080041b013ef0803608000830329948020082a0d300080c8036c431380004a1cdf0004208035b700786c804a2c2648002226682c02a6019758002625192c000c4930cc0022080010f1c4e20804208114eb0006cc806e02134000580800ddb007f50806ec241ac0036,
  0x63d9c001e0800b8902408880180886d5b000038804208000bf08002d70e5b75002e080037104e0d8805001c8e8002403958000640804b0b0029b880325d9a6c007c1bc8dc002c080546b008b3c807008005570198848036093528001408002bd080048100791100060257240046080160f001428800208000830b630c802e38b308016a08022910154b4808208000f10b5a408086080036d0382c4806a0c9ea0004a087f00100013c8046080033d020ac080ba12ab240026047000005e08066b500375c80b4092ecd100000c8272114d78035408009770082f080460801a5101f6448002103fc0003479d3280038391778009a3de6e40030222bc400620803ba7000eb0800c02fe48004c084dd1f000120804a18c54400a001b84c002a652968002c08bf53d00002080be029424000c080022d08005f300740500300810c8d000234800c8feecc00840806d2b00291c802a,
  0x8001f708002f900fa91006a0800b2d04a04c801e080011b1568a0804e080629f00024c802a06d830001808005ad1ecfc080620327ac00580801e2b0b1e7c806808128c005e08008333a3740802408020b90012188014079cd0004e032ac4008e080015d08001b100d8d900320810da700010c80460801a230758888006080051b0581c4808c0801e3d003b24803608006f70f47a8801c08003350046208020080003b3cd46080541ce11800285bd328002c0800dab0a7dd0805208068b1008f4c80240800dff1b99b4808c0cbc3c005e3212d00008653e0000123b036c0064080591b0146f4800e0f54b800420800c9d1406cc805202e170002a7fe87c01760802485001a50805e3f3534001e047aa8001e0e5644003e072da000d608efe31000024807801989c04e6082a7ff00019882cc08001850156e080060c838c00060800551003ea8804e0883c270000d4801603c0000026,
  0x8006d3006dc4801817ae8c0042080366d024a1880a2041704008e7f0818014064e7d800d0572ec8009890e1b8002250a9fc003e0b51080102ae034c004608021410087188006d91fc4004e080019123fb8080b008022870006a0800c1b0f0800a260ceb4036408000ef04976480b40801de10035ac8134081fdd1001774800c0417440012080022d02a290806402bf6800a221d19401b20801e4f113680810008005d5043080808a0801d99004314800e099650000a01bbdc002416d1840020080044301381c811a08007b502a98080a8038590001250c974002418fa8400760824b9f000cd88066080900700054c8038080078b02a18480163069f0002a3538bc003801b83c005a080f463001bf880940e8b90005a02fa2403b00957340046019890030808003d76f54208070080de97000b408068,
  0x80aa570023e880120999fb100000c807e7ada6800d234e0b400ba08019ed001d708050080037105bed08004080089f798ca880200800f59006158803408cd0df000060806c0801d710043088014080098f0019a0800c140a08001c49395000260801e010116748028023f1c007e08001671533788008765b0800120813dc900305c8090b0e184011438f73400940805b2500f8048050025984000442159c00483eb86c00a808004bd0ae1d4826a4de428019208095e90002ac803e04ed7802e008228650008e8804e082d2870001bc80022e3d08004002ac78001a19f9c400ae08002ab0071c8801e044e7c0028024e94000e085e6a300004080400800c5f0075c08098a43cf000d80800d13685ba08040a871a0001801fad00020bd9d90003c080139d1a664880480812a4f0002c88088080a09900097880140801d950032308010080b9030007b0801a,
  0x24db24003210509802b206ef54003ac36450002a08299c900009c800608056b10097b0800c0800ed513aad88012039f9c002a08011e708aa20802a0a68b4005a36aea800200803c7101aee8803c08007510a0d60807c080109d0044588048080031308004a9006c4900300800c7302da08802a0800f0d00b784804a0801d990451708010782df0008008004071159f08136080871f000624844675a3b8008a080412100085c800414a48c012c0800685002b448060179f94015808028bd00191c80cc5226ec007813f234002408019b100bfbc8030301c340016080e90f0001f880720811cb90003b48020bda04c002a624500002e0833b9b0005c4807208036cd042e40800c080eb0700136880300803c5b004938801a08086a500ec5c802208028c10b2230810208002390189fc80b67959e0016e391b640090080028d01c52c8460083ab400ce0807fed0002d8800a081061f0007748006,
  0x80006508007db02967900c442af50000e0800337050b94801e0800727007e2880300801327037208800404a6700026080085f00974c80880d20cc000e0820c1b001558804e089a44003008001b7230554800a036bb8000c0805e310013b080d208000b50800449015055008a097e1ff000018804a0800407080040f00ff5d00fa08120b300015083b60801e13001564811e080077902ac48802c08004bd01d0f080120827a6d0003ac804e080026b509870802a0801b7f008174804608075a100ef1080140536380004064bc000b4084e04f000198800e0326bc00640a88dc0060080074f6aceb48036195a680024095580004208008270032dc812269caa80022d2f93c00aa080f475000e2080a8073850026a084ca7d000064802a6eedc80024081c58b00062080287f3530005408005771a8b48807e0a8abc00020800d2115f6f88028054df8017cd19b60001e0800199009de48078089ca910000648034,
  0x81a55b0004488040080097100b53880c00800d554421b8813805191800240800e1d01c6e08018080016f0124b0803e080902300037480f6080025f00a52880ea0803c8502c55481fc080002f100004f062605004408047230094fc8012080045503ad30800a081b4c01ec0800cbb01f464800c35d18c01ce080006d080008902bd71004a153db4000c080049d03c424805a067070003601e20c001e0800d8b0019b8801c0866af10001b0808a080ab89006f54810208be11b00004881102e4e8800c6085fa2500007c8190cc0a5c001a09ef93100000880586d6818003c0599d0001e9b39c400200570f400c6b5e658012c080285103349080be95ab9402ea659200000c0800c83505c588004080700f00fae0800e0808333000374801008005990038348036080014b080044300ab79002a0800a2118a95c82120cecc000d01570e0010808004ff003ab0822e7c65b4000e080091d065438802e08001bb0c0e048002,
  0x7df1c003203f770001202b91c005a70a0f800400800851b58a6880320cc08c00f63ee56800fc0803e410038b080be08023ad067f448042080743f00b850803c0804d65033648804a02f96c0030080092331d9a4800a08000430591f0801208010f308e7f4803e040c90016003a1d004da1081ec00628a53780034080057741a750804a08010c9011af4800a0800aab001cf8824e35649400221c0008001406a1e00046080022d029de480ce1f2fc80006080570100098c801c2a249c005c0ee79c001c08051070003b480443eb0fc005e0800067080021d027b41010e081a0c500048c8072080071f0f75c0802019000000c0080283f03028080de8ef984059e0bd738004403e300006402ce980014535570007001fa10008c09356800060800aed060074801002802c000607d46000440ac3480060,
  0x8000c707cc3880140800fe942f2b08018080016f08005990122e1002e0801df9000dbc802003cdfc003a08a5e71000030800e2bc3e4004608084e3000468802408002a55f84a08020080a29b00046080123a92340042085fcf500026880820800a31183e348060080007f080013d15a64501a4080d99f00012c832c340f840078135ba400be0443880084080d211003420804208016d90ea45c806242c7d800420801a5102c8ac808808000df0c7f74807208000e502bce0801acb3cd400760818f490002408072bd3bf402009f551c002e043f80002a0803d730007d48056080591b02128080040801f9900166880808f32e800303c61d804ba080794b001d7c800e5f1c5800340cac2000600835e0000ca6c2d800320372f4000a10003a104ef9080620806607002774802a0800107820138804c124aa0001a0806b8901be8480d20910e8011e08232e700030c829401f20c0048,
  0x800ceb040480845c0802a6d0014788052122afc0042080128f0010208020080422f053de08016089fb6b00009c802a070c2000a40803463004ef8800c08079f300028080f4081b515000c1880260818c7f0008a4803008000b511b3cc8004188cf401700801cc90009bc80c0aed34c0004396c54001816cf8c00420b338800c0080034703c6188152080035f004f1c81c2228ca00022429774022488e33401ae0236b8002c362920004609e78400366087a800420804639004af4804e08003ad009108801a08013ff02be348006081cbcd000248801808001cf080038b0092c9004608002dd2aed3c800608000fb080010f0b94c100b401f278001e20c5bc0102080bfb9003a0880200d974800dc08011d10038a0806e08be5f1000034806c08006d3c805cc820e0800c89074670800e08005ad0148e482aa033960037a080567100030480100800a3d002db48018108ec40056082eaa10005f0801c,
  0x580f000580809c2f0001e0801808009ad00f5d0804408011d700a7d8810c081d71f0000f0813808022bd009a2080667fdb14001a0800b47020da0805e0800fd3001164800e0803c0d04dc08803408001c958caa0803c08010a51bfaf880020805345004d74801608008270482288026152b04006c08017ff005bcc803408007130069cc8020080b9ef00149c800a042eb800240800815002fd080083178c0007e0800f4728408c82f8770b7401860815a5b00013880440800455006740801c080af99000348800c080145920b7d0805c2e8c5800360bc1d2300000480781346d400f6834e5000c40826825000078802a047de4005a0805a3b000a2080329de424008a0800f0d004ee8808a08005f301b82c819603808800240811eff001860805a0796440020083d4b70000ec805a08001e7007528801c080003b080013d3de001002008002870073c0803c081e58900008880467ddfcc000c0805dd70143f4804e080e1f700055881c4,
  0x800a7b0587dc824c0cca5c0002080035b02bb88800a0800955010d4c801e08003fb0f71e8803608001671122e480860c0ca0000608011a506febc80128f47f0006a9356c4002a0313f800320814e870003ac80340801a2114d11480fc0800d8b006c9c80fe09bd6802a04bb018006605164c001c080006d02e464801408feaad000014808e08001390800283011b810026080010d08001250851ed003c2cf61400120c73e8008408039fb014f50802a08002e735804c803a2d16080014080020b0128e0800c0823bcf0008c8801e93ed3400be08083d50115b080aa080392900886480d208011c5003448825042c498002c0802e25003ce0802808a549d0000908006080b96300081c80300800b931584248024085fa1f00018c802a134e080012bdf3cc00480326f40080139e8c00160800665da4378800c346bf000080801b250020808030080195b1a1f20804873fc300064080004f62a138823c,
  0x801f0d001bdc808208067e5003c6082760833ec5000594800c0800b2300e9ac800217907800060850d2300004c802a0b6be800be080089b00468c8054080032966624c801208013f318219080080d9760001c1378f8002a080006b3063e48008031334011208023b1002ca081ca092b3e700001482100806191000e148126085f39b0001608066080e243001f84803c0800ef922b70c824c191f5c001e0802e5b049168802a30791c000a08f760002455efd8005408000bf080048b036ff1001808002ef08008e10064810060141e4001b2022804016c3d3b840002082ea71000080802e08001e71ff7ac800e0800265193d08804c1e3ed0002c0a8f88001008002ab21d15880c008c538005a022f44010a080139d019d90834224b08c002e0803be1001e90801801c9e001fa080ff0d000134804c0802d650160a480320800eb92a0070804c08005937690f88050449f08002a59696c00d0,
  0x80d5b500038480de1313d0000c10f098009e080ba61003ecc802e080004f080006b14d18100ae08004810ceba48006080010d00d42880065e890c0026ac234000120800067600d4c82347442cc0006817568009a3d6dac01620360300032b8249c03e8032afc0020b4e0740028081c47d0007bc802060ee0c001608001b108002ab030601013e080534100d404800c080035f0bd8c48024080253d057864802c08a462f00001c805e4873500032b5cc9c00640808d0b001aac8032080026500d580802a387f34000a08018130074b880021fc724001048eab4003e1894a800b408052a5004010801808000d3080031d0690e10022080019102b614800cc619d4004802a84c000c0806971000774800e091aee100004080e8080028d032af080b60800ceb1c7a9485440800b7b03b394802c080169311cef48022080b9dd000ea08020080024b007ee080ae081961b001294804e08002811617588042,
  0x9423540050191774001c0f9cb4003808084cd009494800c085466b00008c800c34e6d40046080089b01ad0082be0bae3401b6961698009605459401b0080172700bd6c801438d814004e9236a8001c08000170a45b0800e536b7c00127182b0003c2110b80024080032900e930803684979400ba0802eb10057b0802a080de1900436c800408001d308003fd007e25006210bf5000160c82d4007e0815e3b002418803c08013c3017070803008001df0c18f0800601f43400440811cff000b0c82880436ac016808005db59c66c801e0a41a0019e027ebc01440e0cd402f4beca140022080443b0007b0800663741c005a29a150000862ab2000be0800a67013b84804e0800493055578803008144ad0001088014084b089000080800408293ef0001f8800202276c004030975c003c080045d074184802a303b58001e,
  0x280c74005ca6561c001e0e42f0001c08ca48008c78be4000720800871011bc480126d74280036080007108001bb43f78d00180800e9532bfe4805202afa8005c08005ad07ba4087080802fd109e9f080a808024dd0d502080f023488000e42b51b8000a1cfe0c001e068e68002a0800551232fbc8026054ff8000a8059a400840802f290524f4802a428028001208085fd0029f48018c6075c00b407a73c003023bb0c004408001fd08002f500add5000a080010f09e5208018590d900014044c0800dc0801b91036210804a08018b9036ecc80f6080a7290002b080ee080051514aad480300cd88400260adc99d0000088016080017f031d94804e080007108001fd0c144101bc63b92801ca02ab5c00d008010210026dc811008153490010cc802a17806001423a2f9c0216080c8a100039080020801c2d027d1c800c081e15d00007c80e23bd6300006,
  0x82e21d0005e080cc080107300dd4880481c81a800520803127092cc4800c08005f3b1750c815c5db0f4002001d38c006c080095f04350480a003d6d404fe13be10000209b87c003a08010c90db3a8802c0812b990006a080900801307062780807e080229d000b1480be683d1800d80801b31003a9880080803ed700be1880042120400050080021d1a7aa0800a0807e67008c3480080803b2d02a1ac801608003d10113708020080279d047470810e0800a610050248012a29530003008018df01ccf0802808dea0003e38ca64004208000d3208de0808e0800599043ddc83aa081bfe300011082f20d8f840032078718001c080095f012930802a0fb1840042cd7e0800d8083c7db00019880600d987800c609ac8c000208000d308002a10bf109003a032c7c00200220c4002a08004a30054d0802e080058f0e2344803e08001a500ad9880040802bbd003150803008002ab0073b08006,
  0x5d4158007a74adac016c08006ad0052d48002080154916b548801c0831427000150803e080115f0026fc80300803dab027cd482e6080028704f308813401c5800048918bb00052080091d09f50480020801979062ab880060808f4b001edc800c07de8400761114f8001808013df0023e8832608005950038548034080c02f002ab4806c080013d422304800c0349ec00022145e000900800fd903ecc0802201b69c004e0805dfd00bd6080d208001df06389480d4d808a401480800fef00d0d4806808eebc016e3b5628000c08e9693000040801e080ba7f0067e4801008070870027b4833e08238a90000e8800c394450000409e3e6b0000188006b2184400440801c3d004c4c808406142c003a04bd0800b608008bf0936d481120982f800440800125021a608058080037701c4d0800c5e7448002401a5b000a2c9a64400180698c400620312f800fc,
  0x4ba84001c01ca7c015e13d5780328080085300a5788012026ab4002c0801615001a6c804605fd6000023c164c0060080a10b0008d48022084ee0f000228801401de1001f20803ae10003ec80a004ce54009c092bec0014277bdc0034509f4c000802030c0060b1023c029a0800581043940800c0cb938001c0801c2b0f2850808008021c1004b10800a0200f4002a073a28001e0803c53012174802a678cd8000c080a9bb00822080960820c7100015c8090083b5cd0000cc8366029fe800d4dac5a0004e16c9f4001e08027ef000f68805e08048ef004aac8020c864a4003c08043cf016c84805808037a900abfc80060805cbf0007c880180801877010848801a085e16f0000ec80be0a4ce8021e08122d100238c80e4080025100f7ac805a5e0480000408351350000a8803c080007f04a400801e080485b00054c800c0c1fa4008a,
  0x20fa6400160816f9f000870802c080752500050880584340580032080e83300084480100803cd1040a9482120800511014980814a77f38c01dac8622800280802b6d000cd88038ba6e480018081978300111880101d1918001a5fb04c003c06e3cc00a6080025f0654f0801208024f50010d4800c05baf40048088bde7000114801e0850c800302f3028000c0800745028cb0808c08040eb001648807001c8a8006208006b93312a4851a097ec000660802fd10076d4802c21b4c400880f94d4000c52773c003c57900c00480800f290a851c81fe024330007e38b8b400320a3930000c06b888001e0801607020444800c081a4e300088c80181d620c008e0802063003228803c0801aa703f66080f208001370140448016599790006c081a099001308801a0625dc00482d8e1c000a0800e57009420802a5550cc0110,
  0x800edb041868800e7329c4004608001c901fec0803202699c0076287850004e62160c005c0804f6d00526c800a0803e1101b4688152080773500cc64800a0801fa5001230802c4247c8001cbc5d40001408004bd0032c88012081070b00022c80b80802a6500705c80c60800a6f0a309880fe5118d40012c2a06804d44ad610005a68fe64002a3273280046080033b00e5ec800201a0d8004256aa6400045b4ae4005a190f0800300800083080014b0b9209000252bae4006a31dca0002047cf20002acc7d6c00283b9acc00bc08003d108005cb00913d01020802e7f0019c080a001de8000a432064800760810b8b0023648386ce894000821e857401ac0382ac0004406e840054080132d1070dc80063d2b580038080463d044db880521f8fb4005a08aea0007424366800c00a4df8004e,
  0xc8294000a09eef8004a0807ef7000c2c80cc0800955a930f4800408005fb02384480080803925000f64800a080006d115bc0811c4f89280040080b4130003d88006081ea630008c4802c08001010aa4bc801608001cf04f9988098080096b1a21c8806c05e33001ec0d650801b698b4e402d4080016721648c81bc080cca7000354803e2f39b0005e08035e7019e6c80aa080098f002c00802412f818005e080636d0186e4804e0800d8d08e3e0806c080457d002b98800e080260f000f4c801c553be40002ab18d00012080010144182c800a0800c0b08686880024070b4005a0805da901034080609a53800094080a10f0005b8807e08082250029dc801e08005bf04d9a080060800d4f009aec80780800d0304d01c802608024bb00452880c010000a7028e8880ae2789bc03c608005db038810834c08502970002b8803665dc6c00d40806b870051f480280800f2508325c800201e8f0002e08000a7032a6c8096,
  0x1bca08005a0979bc00300969f5100000c800808070750080d480641e729c002c05eba40028300000378cc5cc05a851fa0006208b06400d002bb9c006c0802fb3000ad480500201ec019208004ff00d2a084ec0260980094081a4530007e08038026db000a0262e90003c0810111000378803c1620c00006080013908002c500c595003603db78004e08127f7000b348062080049d019a78807808936f5000028808415d8b000640800a813307f8808c08287e10005b0801e0805c0f016b1c80bebfc388002a08078d90018cc80120c11a00042080008308000a740548d0002080663b01740880ac0800aab5af300806c08007130485588110020438014a0801bd9005b9480ba080b993007a00816c0800b5d0561d8832a08158c500207c809608001cd008cb88020080bf5f0062388010080008b08001a30352c900540803cf1005760802c071d980064025c80003625bb7c0008081268900026c812c,
  0x802717003034803008076db002f14806608cbf7d00005080462e0e3c0068080065533268c801c065c04000832362400660800a31185900820a0800dab190bac836a0800301074268800608009d9d6730480121ae9c800a2080014b507924802c14a8bc00a25b2f98000a0800a678cb02c8036080004911b6088026080c461000164806cd3b4cc000c37786c0046081b8bf00084080420800fb325ccbc80c2763c2800a2056c7400280804e9b00a68c80422a4c20000e03b464001cbf58cc004212d2180014020560002e75e8a4001861251c023c7d756c01421483f802dc06156002c408a70800140805e1b00c6b0804208020a1019574803c5136ac009a080353303588080327d029c001608001259a809080087b2fe0001ebdb4a4002e26a078009252e64c002416fc4c0012188ee80088,
  0x800ad90e5c78800a06a80c007e080fc01000528802c08001a3009110806a08005cb1023cc800c132834001e0e5728000c0801f9700897080120800fef00621c8002057c5800127098a400a808007cd041d5c800408001510487d480060afe6000d4080047f08b048802a080747b00029c803a080dde700051080122ffc4c00122517480128039f6801181fc3c800b0080443b0006b881023432ec0040080066508c7cc858802cf1c002423967c0006080254f0014a0801208147bf001fbc805c08000430938b4803a081141f004e308002023ec4001c95bf2c0018ba9d44003e0c3998004e2eec7c004808106af0002fc80780fedc4006c064de4002eac4058005a0806b0501dc948020080396b03a084800a05e29000200a0c077000010809c0812afd0009c880d29a700c019c9048cc017c1606ac00524057200062,
  0x80538102c5f8802008000970800209019c59001806e108001c081e3ef000750801e146e2c000245ca3000880803173002580803c100003b0c514880668e9f44002607fd5002ca087229b0001dc807e3fe620037e0d1cb401b6082cc21000998801c0800bdd00ce40801e08011e7028f8c801415386c000a083d9a3000438804e080009d016fd4802a08000610fe8088002515cec003a080010108002830bb62100bc0b13b6d000008803404740000500800cb9012b6080040657a8003c8bf02000247001e8006c0800ed50915c08168074df0003c08003370498a88006b4e5a400d8080010d049b248044141614004204bc70013073e0f00020080004f080007f0e76d1005208000950422f480a808139f10000b4804e0800035080003d08e381002050cbc000400802135000e40809e08003b94c4d2c864006f18c00ec0805bf1000c04800acfdf080020080713300b9c8803c01bee00054,
  0x808c6f00d8d880360801c4f090f0c806208006bb0501b8801e0800b5105d0d4813e080ba2b001ac08258452cb0018002b3f000240832e3100065880a6d9179c008008027af01f42c80581a3664002a08003ad08003b9016189002402df300036057bdc000608018c7008ec880384ebe58001e365294004055cc8c00907ccbfc00980800c5b00df04803a080030100ae48801e08004698e9314800201bde8004632e8fc001208000c501e2e88030080191b11131880201d6c18003c1577c0008202730c01142c3b74005a029a6000320888cb70000348022025d88017aa488b404aa85035000a4046a6800289979080020080038f51ba0880a2083a48700041c81aa083c4370001008022067e0c0026037ff0001c08009d90018a8803e0800eb7029374801e0800acf139e80800a080f59500201c80183d74cc00142574dc014e,
  0x85b30005c0800c6d008378817a04be2c004c1dad5c000c080cea7005eec80180275ac0012080099b045cc08032080030101b7e4803ad244e800183f0c48001808005800d808091f3001488801208032a700eafc803c58aed400240800ae70c0384801a08016eb004ac08040143c4000200802c2f00320081362064e4004a08009d906b5008028080019101eed0802c70a8d80010080063d02a8e8805a08005cb0071c4803c11a2ac003c080621d00159c815e01ac380256046c5c013865a084004e179a6000140800b9b02db78806c0801297003020810808184c3000bb08046a03a1c00242449ec018008010c00b408027350074948024166764009802205400120800443040b2880b22551bc00fc019e9c0062080274d00864880360800823002c14807e08165790004d080100e95b000a408002e706f6c88186583e4c000a,
  0xbb0e64002e0800e09004560800808001b105c45080161f8dbc002a03bc10005c781148003639dfc400240238c400600803c110063ec8018080d6af0013dc809a0803cdf0057c080361bd50c00060804ab1000cd88092221164006c3e32fc011a0800c110191d8829e701ba400f62f1930000c276768000602982c00240800bc300180c808c03c27400dc08009f700303c82a208002570087b08004080336b02557881200801b910172c88002087246f0001948012080050b020800809420e84800183e66e8004e383cf4001e080022d00af50809808002cf0144e0806c0832c51000578800a01a1e40008080177711d8cc80a6084ce83000048801a089646100008c804818e89c0534111b14000a01ea38007216cf140002084b763000050803408000590871088060149d780020af575800120822e85000c1480360a563c90000088064,
  0x800cfb0087a8807402a350000c02b29800120801d530188e480ae08034010007b880580800581010db88006cecfdc000e0ef6800060080f1d5001e4080340699d800500f5078001e080125f008cb480f0082ae890002bc831608005cf013650811c347dc8001e2b3544002208023b10b7e288024061470013427c3b800d008000b301a5688066080164500de2480b608430970004d08006082c3e30002448016080006b08000e9850d5900260806367002864801675e2800056052324000c0800ffd178dec8084081625500011c803a01af40000211a8cc001c08001cd0e040c80720880d8900006080180801b31003a50802c08001b708003470426e900700817e330000a8806208d136b00001c81c0080025901d6dc80e60803b5901dd58809a080013301527c8332080010f08002590105d102be173834007c080008b09318c801ec34e60000c933ca8003608038cf00480c80060801159159690803608280f90002f48014,
  0x32e2800900803a1f01271880346a4e8000501c10e0004c0433c80020080ed110001a8806408087dd002340801e06c21c0032080048b0149e0804c95c44801f472c820005208019b5027e34804881af440120ae8d3c0102080173301129880ea0811557000684814a046740005a081ebbf000264830e08002771ab75080580801b471c284080022bf904001210ad68000608031ed00677c800c080052f004394803c089df0100008c80300803aa901249c80e808063e900e40c801e081cc0d0002d0803c0246a8007808006d9046c08808c17ad90016040599000d408049e500ada88096080d9330001dc802e06b3a00258080035b040bf080a8070860004a471b140046080004f0a3500801a0e5714001e1a3f50003c0817153000328805a080490d00257c80dc08116a500015c800c08011ab00821481d008004cf006fc4827408002e35121b480f00800067080015102dda5002a,
  0x515094001e08bb47500006080320cd18c03ac723e64001208005fb0585c08050030ca0003c0801093076ef8801c08019a300a4d0803856b100000a0800fb500204c80861ad6e0014e081962100009c804401d2cc010c0805a3b00336c8036083635b000138802a093bc7900000c815c02264401e808008c300206c803608003a9042f50802e080121d061ecc800243d090004e080637f0086ec808408004811a1d6c8024080277f058564803c68a8d4002a080002508001a506e66900460e667c000e080325905a970806434a8f800420800b11015504801e08015bb0b23688054080005908000d310a701011c087278015092a8080178145398005c08016b5021f8080700808fd50039608032080017f02b63c801008000d308001070371f5004e080005303d08080601d01c000380807b8b0018b080400d407000ce080086901d63c82da0610800044a97848000c0801bd7119ea08022368cdc004a,
  0x80519700fef8804c081c19b0003008002080644900b8c4801e0800277082b40801c080815f00c978809021b1d800920898a7f00005c800408021d708ecbc802614b310000408095b70069a8801e35688c001e039c900006081f5850000b4801420786c006ccb311401f0087910500011481f401ec140130080191b00284484c42a868c0004030d1400085dadcc000a0801c4b12946880669fc0fc00022f0f68003c083abbb000040803a08097c3001efc802402daa400326a67200126093b3c002808012fd00f7a4800808013570054ec8004080006b080018510322500440e812c02402c7afc001008004b10e4324806c08003d700d2fc804408258d90000dc8016080026b08002bd0180a900320801db30052cc80c406240c000e080002b06541080120802e03000d84800c19a4f40070196e9c0072080049d010d70802a07aae40014080037707c90c803c080240b06ca848070,
  0x8003730e3814802608002f9080035b00ed69000c1d16400030c9ff200060a7b720000a0803b59000e1c8018077a840078164de400780440dc002a01fab80014080060d0e3f80807c08009ad0092e881be0800ed500931c831022dab400c80803f670007cc806c0801efd05c7bc803c08003712e4af4802a080024b010688800a0800f4f02634c801e7e4d88006064660800bc09deb000ea08042890049248136019cb0000608d7e0300006c803e0800061033b08803a0a6473100000c8068c331b400300472ac00120bec600004080052f601ea880f009f258000208001cdcd50ec803c080dc7500729480640826b3700027c801a080028d4bc1c0800a030174004a05a35800100806859011b9885b40825519000d7083343080b8000802cc08005a04eea40006080843b00a0d88022629bbc000c3d046400620801ead0173a88034025710005c,
  0x9286d40036c98f70002a1e3f0c000e17f5000004080052900bc5880a40800649017dd0800a05ac240030080006502cf4c800e0552e000244b516800be0800a7f00f4748014080031339100c800a08000295deee0801206024c003c09e58c052e080015b02599881f20801981000e1c803c81fb1c001e15fb70003008000592058f0802c0b7ed800720bde1b500000480100ce7b4005408000e90915e48050080033701624480060cd88000a0080ab7100aa40801a0806a690004c480120807f8d0006588028087d8090000488014026b30001e080169300bb8480c410cdc401220800aab0ef488813c085c7b90000f081c4080b01b000268808a08006fb0b6b3480220804f07022110803802ada00048084a5850000d0804c0800233010a28806008002cf08f298808c0808e250001a0801c021858008c03a690002438de380106044cdc0110080040700c1dc801c,
  0x800fd308d49c805808030790012b48146a6025802580806fd700aef880fc0257b00028485760002008140d100052080162716440006080011b0f499880860807dfb0004f4806402a834010a080002b08000e37ee001005a08058b50295f4801608000df02cca0803008000a3030fc0800e094b5c0046080059f0038288030080029557b35880305946d8005c08268ed0006a0806a08001012b5eac800cd8e2bc00681168fc006408014d5215a3c808c01dd640022b4e1c0006ecc367400a608000bf08001c9016ed900060806a9300021c8018084fd63000234806c41bc1400aa447790042c0800bc30049e882c476fdf000460801da5004a3480b00816ac002e0801ea1092658802008001378279988012079d24001808000670ebb5c80280800167024924803697e28800540812c6b000b10800608006f700543c8090046fd40006080460101cf08800611fb74004e080013d09ab90802a,
  0x80059f0039e48018080616f00ab6c8014080013307552c804008003e5284b5c811408000a714295c800e08007e11855d0815a01ee04006e0804d290075a0808204410c005a0e3778016408001fd00eba080be08248d5000294808a0520b00002087815b00006480f40802f0b018c6c80fe021898006601c714000c0c9cdab00000480b2081ab430001e0804450112800840800527007030801608013f300420c800608004ff2c0208800e02a1f4019636f7b000f00801bc500207080500802c93000cb0828e0804963014b3480be081386b002b08800806c2c80012024d8400160800a670056b881260804c7300234c814608005650060408034c20ce800120870b40020081bded00041c80240d7114001612cf0000500276a0003c08068e1020a0880540801d7101c9c08076080026959b1ac803002010c01fe08003e50a9038802608765a9000074806a3e70480056082ec400cc,
  0x4a1f840074a8dc94000c08029e300be3c80180801e2501a80c814807826402a808049e100032c805a9976e8000c1560e000361000017bcae0c8028080362305f814805a0800a813b82f08036087ce55000114805c0836b710004ac808208001f3159e5882ea080c17b000334802805204400180295d4005001a92c00727f72d0003c01e7780064be95f000240812b570006d880120806c3500086480080804ccd02743480040802881028aac8026347da000c6080305502d60480ac0800757002c7c81520800043062e58805e385f44011607e5f00052b98e3c00320b7328001c080005973c4708078a40f400030081304b002b20801408010a51dce288054117c70004c08211df000258804408014d50f887080ca080a543003ad4806c0805aa100893481d60802089004d68802e08136ab00246c8060078384000206410800660800e7d00249480f0a1dafc0100,
  0x3dc24003408043f10040ec8008080017b0fc4b4801e0800b9b002158802808036b9000dc8800e025ba40010c7f8540032085070100033881a82f599800420f6bf40048564bf4000818d9b4000a01d0d0007a080441700247c801e15f5e00030a97000000c0de008000c080cb87000790801c084ce6d000258804e03f45c003208003e52162788054080536300061082641c9808003a085509300017480480802d6107725c80787847dc0012080048b080e50802604edcc003a0811641000150802a15f9b40030080181d00da94800e0824800060196340001e0845c3500019480a00343d4017c02324c023e076b3002229de024004208cf1030000188054080085f3538e08020080028108003f5023d21003404fc38005c08015c500bb00801021eee00050080015d08004c101a2c100ac0800f5b0025c880261a444c00640a1874000c,
  0x1206d800081536b80034080018d01e960800e08003b9026fec803c0801777001484809a2be348001a22c19c000a08147a10001508018080357d08346080320bc95bd00000480ca087ca8001e08027af07d94c8078b2ffd4018e5c5d6001780808d5f0059d0804e27c7bc001408002f5004e9480f606184001f60dcb54000c0b4534007e080003b190a408074abc6f8005a54d934001c123ffc009c0801a87001434803652813800fc0800af3002430801e085f7f7000084801a1163e000300801e0107060080420819061000944803a3fd008006e084043b0001e480480808023000c5c80d60803f3b002f70838a0802d43000a2c80800804813003db4803a08079d90082c882d0084fa80026222a6c0016080085324c930800210bb8c0042173fc8005a1c3de4000c0813d57002ef4806c04ed3c0060080125f0032ec800602b6d8004e,
  0x801db701210c80120b49b0000a08026ef0007448018080c40100252c80a405cbdc000a04c83000860800277075d2480420665c0000a7b1a3400603b37e400140f5a5c003608ee837000038808e0800aa9045f24806c86bfa4002c080079f113f2480ca041dd801c80803be103fc7881e80273b801ba0800b7b002f1c80180800397003e64837e0800e1d1d4af881082546e8003c0800d21005df080260802ee70005b48030030e140024083301f00013c8012080139d0052b8800c080013d020ec0804c0836b210000788014080011b2ae90080300a132000a202e16c00460800a9f0069f0806808046c7002600805a08000c5080010f0bc24d001007d8d4004e08046cf010050803e0754cc01120803a2b001cb081ac08005cf00b408802808017b9045cd88020085310d000068803637294c0072027b68006c1884e003d808002e70800409004f9101c80303e00046080081503294c801e,
  0x3374401d4080025f1a5584803838f21c0018245c3c004812d514006a0800be907c308801e24eba4005408001991451c48036089a525000018805c080011506d1f0802808011c32faa80801802e830015e0785fc02d6080b1730002a883ba09cae2500001c8006d360a800180215780010047b08005408025f7001290804208001011c68e4801411fe7c002848e43c000c09a79400da16e298001608001b1671154809c01b00c005a08035810005d080384ea7e0001008019ab03480080124ae62c000c08014bd05e95c8020081fff3000d1c806c324b8c002a027f98001008001af0184c8800202928400540807f610001c480040805e390126cc8042080092b041d0081aad376c40294080a0990001a4833857ea64002208039bf0005108176090b6e900001c8012088866f000140800a08002ab0d80cc806e0803c97000cd080d0080087100dbf0800e,
  0x80aba700246c803814813c000a080d49300022880a80800137584478800202189c02f80baec4001802424c000208000b5080010d065721003008005cf008e0080a63e4774004208012371567b080260800f0d00416c855e0daa6800289f3ca800240800e090054f080020533cc0090043ccc001c085977f0001148042137550001a0802737000a6c802805cbbc00260936427000020823848a350004e9ae594002a0800edb00348080203cf3400198a705300058080073700a6208018082044d000750806208014d500751c8036080dd9b002900801c05adc800080803d85004cb8801c08049630055808002056c84001c080015b0217d4802a080006b0889508044080b705004288808413f7e0008e69b0ac030e0800cf7009458801c18da70004404ac68000a030714006214261000c422c878009002de28005c1e07d000d6,
  0x8006fd0bc2a480f68e4c8800de080094f07a3648014081167d0027c480f00801c4b00ec54837e8f8ac80072080c0b300014c801e0801ec10a2ed8802e4fde5c0054084bcaf0003b48048080803f00030c80c00ceb5c02120805f330012d0804208007c3006fc4806408002dd03984c800c0c15840008278e9400541a221c014a045ee000060804e4f00050c800ab28fc0000c20d6180048022bd8002a0804a6b000594803c8073e4006808093d70001fc81b408802b5000144805a080116301d760803008000a7021d80802a080f269000534800e08000e30d26b0802408044290003588096081452b0020b4802215799800663899c400a8080244d003c9c83ec080012501388c81b608d9433000028817a082513f0001e480060af6e8001e05ddfc003608053f50060108010340650000853b7200010078c00003876cdb0001c085d5ff0001f8806c028c800012,
  0x8001750957d080d008093a700bc7080f008001193a6bf081d433f738020c0801273094e50833408000bf0800269014569008a080085907ecfc80680532f4001893ad9c00160803ebd0044e880120709d4001ad553f0016e1ad164004008018c700e544801e080060d066408800e0801843122af4800c5f2db400040e39ac00240800f4303de3c801e0808ebd00895880020327f4004c01eb4c00f642417000560803a4b00053c801658d538001e0819b67000534808039de4c00c04838bc03340803e6300681c8122b42470015c04ad08021c080014b01888081f81fc1900028080a6c9001d408024080181d0fd63880020d3c1c008e0750d800320800fd900d4d4800a08013930049e080122ea63400300800241007c7480081dd0ac005e0800c07478b3080240800e8f0033d880565b3b5c002e08002ab06b94080440356c80022080035b00606c80f0,
  0x221108001e0826ecd000994802848822c00206d58d4004c5338ec00780802beb0538a4806e086b28005408010030038c0804e5681bc00283dcb6c006608000ad1482a8802c080219700aed0809660729400160801f9101ed98802a10000c70287ac8074080092f02935c80045e713c009e5c2858000c080044300a24080941d521800620818fd7000b148180084a33b000034832a08003b300b98080601ab340002e0804459000b3480360800313007d58806008007db02d6a8800603d6440078086cf400481d2d1c016a080317f013c288298157f68000e051f94002a0bcab800600ba838000c0801777000ee08084087da800241114d000340800acf06b86880ba10c62c006eb5ed8800360804d5900031c802a080254b040b68804608000970292bc80129dddd8000c04ee70000608f7a5700003c80360c44580044,
  0x8026ef00112c802a01f100005808012b9001230801451af88002e540a2c000e07e230001c08062fb00106880180801d63000a6880187effd800060801eef003a748030080157f0071648008080555100d21480be02ac6000c80875529000190809453e0c800aa119efc0016080027700868880120801b730086648068c8a2fc010037f254003802ef84054441721c00f008150b5000cb4810a080083f00a4088016080011508001af11e98d00120f1128004808d79800ea5247e4001a080b5ed00992080465c6b7400e402721c000208009ad00e998800c08013572658d08034080088300fb58802c0802e9d018110809010dff0002a0493dc00120800dc92a3f988016053b5c00083fb24c017e08024d70593a0803c080405d005ef8801a0800a4900ca6c800c28a93c004e0571c0008207b5ac006e08000fb080015b05e7e105fe20eadc0026,
  0x84e4000aa080611b0012d4800a035598000219b454000a0800cb5003b40805a08001fd19dc1c8048080c9cb0001ec805634a7b00238080008b046620864a080650b003e748036053960002e0808563001b248024080109102685c807e08004e100924080140fffc800040859d9d0000308012dac5a400020800da300648880040902a0000e08027d10042148034080132d266d54800e7379c00118080307908dcf080380802f11032de080d00800e17003d808020080011902d2c0801e99e73400120802ff50006a0806632027c00780801b9d004dd4801008016e1000d5c80ae0eb308001e0801d9516226480500813e0100023c801c0c99fc000208091610002b08022031fd4002a0801e0b0026e8806c2c6e20003808011c3000d9080b40d86e8004e31440402ec080052f06e0dc802a08000f10109808060080047f01a1c08018080494500531082ea07d77c020a2816a8002a,
  0xccedc00500828bbb00072480580809cc100546c805008077ad00048480ac0808ac700ea84804208000531d8a5880441ffdc000e20312fc00cc08061c7000bac800c080009540ead4802a080051b0cc4f880140cfbf0002a122b1c04480800bfb00747c811c080275f06100480060800b8d43064880be0800c914b300c803008021a1001c74801e0800293045e1080206ea41000040804bd900af688024ad4a8000260801aad00133c8160080094d02090481ac071134000c0806c190087dc801c0355bc00060edfc00062080083f00d1d4801003005400140800d0102131c800a1213e000e00801cb716b9e0825808000c10745f0808a5fb234031e39b62000100800083080036d01d64100369dafac0092080ea2f0021108004080d0210056288018230fb8000c081d37d0012608030080002b08001850fcd8100b0028a20001e08020e311caf480100270b4000603abd800081c08580034,
  0x800e7506cdd880b49c87100028080011b1f5e40806808012d1032450801e080585b0024c480240826f3500036480640978f2b0000248128687bec009c22568c05fe0800b650167a0800e08005cf002a8c80220c6b4000e402c9e80012083c733000054800c0800bcf03ec4c800208ac8ad000038803aa84a1c000e0800d8d0056f8807e083b621000064800ad0f45800301a455801920809b9500675c80200800acf0036a4800c08001cf00ef5480180bf8a89000004802a0813241003ef8801608000ef01488c80304f545c000e080302301c990811e080085100873c80266fcec800a0080092f047718803c086e0e300009081fa02fccc007c08d447d00002480b00802363012a948256098f2800263b860c01980800053030cec8066714fd0004e03160c000a08a81310000608014080c7390016d880ac6e8b600086083c2e1000044801031f59c004e240eb800360b0c7c000c,
  0x830b8002a01ad8400741bfb2c002a0b56a8029e0801115008e44811a0803cbf018468804e080a37b000294802c080006b03ffdc807c080f977000324800208006c50042b8801e080102b00323c800c1c8b3c004c039b1c00860801faf001c00801008192b50025e0805412d2780026ac1bc4000c0808d9b002e94801008083d700126c801a0b3080001cb361a8003e08000ef08003590164fd00c6080846100a7c083404f0bc0003008002690775e080260800eb900599c805a0416e0004e0331ac001e08018f501a6688010106188000e0ab1dc002808006d3006c9c80b608026f5029f90837e08017e100281c80b808023a701e2ac80e016911400ee080001d16e108c00c69141000148f91280028403248006c080025700ae6080321c096c001c021654002a0802e3f01f590805a2dd6ec002a080269b060cd880a801b1980036081246900117c813a,
  0x80074f57bd3080080801e890a352080227a6d24007206ae1800140809c670006d0816c080109d018a98843408086c50017f0800a0802fe70015b48002081814f0021e880c08eae88001208000a7018c7c803034aa64002a0817b670000a08058047790032c0802ba9001568800408003d71e0f30802c0551980060080004f02f908801008003fd650bf8800c08003fb0135c0807e9fd62c0060493f14006e0800ac10e57a880a80abf2830000088010081779d0021a8801408000b508d3d0801672504c003c086d9ab0000b4802a091a54d000018801e1d4ccc0026080076100ea108004a0ee28004447908002806fdc8001040412780114084d11d0001f080346e9bc800488290c804f20206f400ba08025d9002400801208001f708003350286bd003c080366b003fcc805c02513c00044cd27400320ff5c00018ac3bd00012060464004e09df6ab0000108034,
  0x31ccc003425d16c007481db8c00420c398000122bf34c001e0800cfb00aa60809cbaf6c80016020f1c0002080ba07001228802a02b97c004c08005cb11ae04800e150fb0003c0718e80072083722f0003a4803608000970564b8807e74b30c0046ccfea001800801db70037e0804421dbf8001801f178005a02104c000ac46aa0001a080519700044c8004080144500f51c80c208065a5000f20805a080a4ef00052c805403925c00340800f0b0036cc877408018d10c85a4801a0e4a40000408080ad0012d88006082b2490002c4800201a978001c080028d02e050806e08026cb03694c80240cdc64000a01c1e80056082b3070000dc805a0662d8004008085eb000318800808006530465f8803c098750d000010800c08000bf0204e8803006e798001c07ba20002a56c394005cabf94c005a240da00058,
  0x1e3c0005a080089b0e41ec80a80399240060084ebd700024c80260850f39000110802a5b03b40012081d369000188803049de7800044ed830005601b01c002802916c0026085d1690001d880067439cc008209bebd3000018803c02eb00006808030a3004eb084de0816ec100018c808c0809e3b004fe4814808057af02288480a20843d8f000048806208250630009d4809c047bac00060805111001e808004080013d02fce8804a08000bf08001d32493ed002a0475700012108cc400760813cc900078080480805507006f3080140800b0309e698800c08008292e0b508018080091d1ac38080ca080007102a9548048059d9c0060080f99d00615c800c1c767c003608000e508004930183d9004a01ae6c018ab8aeb000320e25bc00585be0b4015e0800ae74089e0800a080beb10001a48048080059f018e4c80fc0199bc00d20800427034320848c899538005a077d240020,
  0x7bb1c002608052610015d0802a03b2c400220659e8003e080d50d0043948054080a07900d86480d0080183b004b0c805c03def4002408040bd00330481900811f89004704840e08001df0122b8839ed60ad400180800f310092b4800c0c9a54002a287380001e080f3c003a080010d026f70801209783ff00000c800e06b1d00010080059f1e4e90800c08001f3011148802c03860000120e72e4005a086ff470000b880160a9194002608002091da4f0806a0800e4b001164802c0800239022964804e08013873f13a88046b21b8c001208000b306aed8c06608102400a807fadc000c1240bc008c2c6bf4000c0802e03000e548034d613f406a2c51678002608000e9018394820808027d10e757c8020184bdc000c080048b02b324801808005ab008a64804c08002a10159e48054080004308003730429cd001a2c02f000220801d87029574803806a934002e,
  0x80146b001b44801808077710005d4801c08145e70000cc80082be044009a01a208005a0800347025a3481b208000d303c740806008040db036b80806aaf1ff4027808001df042544800a0807969015048806204beec018408016bd065724803c08018a719bd8c83809943e4001202204000060805c2f0013b48036096f5800b258e1d40026061fe8000a90e76c0084081a2a30000b4803c0802abb00639c804e1abb780014080019905f6c0800a12f45c007e0800515030150810a08014710ff014812608024190ccad0801c0823e91000ee8843494e7f000220804613000954809c08024d700264c8054080031302e854806c0800329017afc801e166638001877a8e80006080457f01b7ec800c0800e5d0162cc80440800511520f1c80120801f490242f8801807e968000a0802ec100117c806c091b31f00003c800c0e1b34003e080041b004ca880401a97780002259b940004,
  0x1c6540024080143b06ee3c803c028cb4012c080a7d1002a0483dc080349700c414806208002650e3210805a210fac0016c3b1f0009e08001a3059a74800407ebac00263fed20004c077148004a01981c00700800d012b791c800608003b3445728801202715c0074cc463c02560800ae7024e7081160800101080010d028fdd00a015ac5c001210000076da280801833b250006c080032b07a238800e03f11c002829c5a4006208027e3004118807001ae08002c08015f7036f50807c020b38003206c344008457160c02ac06acf4011808003b900ffcc807e021468001a08072ef0003d480b803f74400a810904400260801fa500f6688064080006b0841208384084122d00007880de02975400aa207b08000604b28c00840800115027d6c80043fd134001437d80c0024080254300ba048016080089b0035d08026,
  0x8030ef000c6c81e00804d0f006414800c080df1f00045c801413df9c003002920c004e080871f007bb08046080422900126c857004446c00120745200014811838004008005110040f8805a08b91b9000024808c0800c950262f480063c87e0001e0801df502dcec80ae080f58d0003c880167a81dc000e0801b73000c40801e0800dbd13aa6480180831ab900013c807e0552b8002202a65400060801a4d0010c8800207d924016208006f187de4082260843fc008678f4b8002208005ab02b86c80ba080775d00cdb0827008003a907db5081d69ec57c00100803c71000f6c800e035fd8007e0802329074b2480b4080044f1c04cc80ae08000b3080025910124900ee08001670800727009f9d001e0800529748a10800e080027700679c809004517c00048c74ec0026080048b093800801229128c014e0b9f4000840810bf5001a58800e05efb4015a08005a727ae18801a0daffc00a8,
  0x7b6b4c004e0800a99001d88806208431dd000284809c2786e400100800e3501253480180800277148adc80e4080010f080022d06975d03de08008e1bc782880560812c71000be48028080cf9b00579c813208003b90fa03880921ccb04004608008ad3d0e788072092574006e192fb80042080153704a11480540804a4101b794800a0800dbd00c9d881f40804a0f0008f08004080009d75478880aa0802fdd006944808e08013ff274908800c0800313ce340080440f61a800e408001af0116b080ae080aa95001c7c807801feac04a8080013d080038f03237d001a1451e0003a0800049080065b082c1500180adcf4008a08018fd0d65d88084149820002408005ad002b388014621bb0002405d3080004abc36000b6200000577dadc802a0803581000b60803c05ae480052089730d00006c8072080008b044a60800e676c6c00160fde7800146306d0008801b12000c0080003b08003471a3ee100620803f370053848118,
  0xbe95c00660800a13007710825a03d18c00460804289001ad08048080421f018a8080240801c8d1c58b88086080078d07816480fa080ddcb0002888260080002b05c678802a019c0c003037988c029a941ef0000c080007f0c78f8805808ed7f90000188014067b20013c08017e10190388006062fac003608011ab0029d0808c069cc8005a0994fc001c0a0fbc002408066310144e48018089e72900002480080800139c4facc801c080325900207c803c08025810107c480140744ec00a208006d3026c7880a2088d97f00007481ce4f0528039611f1c400dc08001e73f666c801208000290866a0803208000b301f57c80220800b893bb2d8801a08014a130299c800a0802195017610803c0804f9100e71880f00605b800360805d4101cf44808a0804919002088812e081202b00391480940803f7d001cbc803808f884000c0800ac100148c804609b64000328d5af400300cb3140004,
  0x84d10000a08004a926f6648020080112d1dd8e4801e08010a50099a0805a0495a400600800293022b8c800a18f94800300296e800ae070fd4003e0402a00024080051101e8988082080229f004d1c800208000831608108042361d140010080006508000c704926d016e272e500108080006708001f720bb01000e080099b2f305c805e080035f007ed880c008050830067f883c6041604003208151c30028788076081b9c1000aec80860800d4f436c40806608fb22700002c805a90a3c001500800cf7307fa0806c0800049053c18801605607c0002498f28001e08057ef000374807e081e77f001820800a0800251013df48038952c9c0204080033d015194803009ca0c004608005030077e8802cadec70005208017ff22af94802c0d1ffc0034080062300b694800c080f6cb000a2c804408349cf0000dc807c0802405001974804e10930800d40225d00040080ac1b000150801a48296c0040,
  0x84a753000258804e03b7fc001a08505cf00005880300805abb000c68801604053c007803d77c001a047c980034058620002402d048001453d850009008040a9004d90806a080664d000f54802a100001f174dc8802a080854f00bcf4801403d6cc002a0209380024080289f00889080960802f570005b480de0802b13000838821a3d34ac013e363438048e0800f43030ab480060854300040359b500026080329f01415c804208000ef02b4c080161c62cc00320801fbb08c87080227ff0ec004e08004e1007110800c18cd680032081297d00025c806445fe4c00620806917001468800c01c9100018539500002208054df002e5c800804abb4007c1bf654002c05b06400400800151024e4c80480801e4d0f9aa4803623dba001b0080648d0007808320080023909ac4081ce02241401e06bcc7400521608c00008,
  0x80ecad005334801208217ed0000a880201c44b8013004810800ce0957a6f000014803a362e68003c0355b00042372f0c0006080049d00f3c0801e0800287520f44806810af44000652ca38000c025d900066021ba40012380020001008005b300b580801a0800dcd0020a482da0801499003c48824228c694008886019c0036100a8800260221b400be20c970004808008f57c8fc080c821f6d00166080158f003cb480960cb1d80080045de800060803b1b001b3480300ada1c004815ebac001e1000059067780801c08004b105cbc8800c0800751005df080560b1c4c003a08001e701047080d4034198001c0801e7101abb080780802267003cc080020802c2306195480ac081b91f00009c809c0810a2d003d8c808c0800c8302d56c81b00800b8d06ec4483e208046f903a3b082540806f0d0129588028080b65f0084a8800e0802abb00524c806a,
  0x8000490539a0813e08026830914c4813a0801951000e90800607e7340036024f380010082261b00061880320839c6100062c8052093ab003622a2d1400ac3654fc0014081b1210005b4805208327e30002888002574fac002e01c458000e0800b89608c5c800a080055d1f4418808602278c000a10d8680020080028d01d58880340802a8b0b18d0802a080815f00494480d208038e10213a8805601ab6c004e0800d0314743080f0080144504199082580845c8300008082d608052eb028ad4803a0c2220005608049550038fc802a095920001c08033fd000c78801e0800cf10030548056080ebed000a40801c0a29a800080704180036cb828c003c0803a670152bc80360802351010628802e080521f005d3c801808033eb01335c800603acb00006031e0c003c106314023a081ef3d000f7880840837fdf000210837a08000f108002a5014b6500d88932cc00281669ec00c0,
  0x407cd000d214f1fc005609b550f00002080060840c210002a4803c737f740022929ec80014080fc010017b0800c080f0bf001e28801e6443e400b8103284004a08000830203f88006726a2400541c311400540800b111490e4800a0800ae5006a08807e080fcc500230481740277a40098080017f00f79c80a6024b28005c0800bcb001310804e081a57900211480ca08001510dd220807a08ff83300001c815a103c980164982f900162091a50f00003480064339a0005825da90004252f46400860801c450009e080c48584680024194fd00038080017f31a56080c6a1e504001863ca340006c3897800220813a03000fcc8092bb915000184bb08001426dd5140044080009d08004cd020c4500460800517004488801e080052f00bed480d4080138b007054801814b78c01420800f59054330809608187ed000dd4803208021dd0071c08250,
  0xc7b7c3000004810208001250688f080060dbb54000a5a6c9000de0800551003714801e9f4ea806bc08033a30010c0801c0800b652683988042c0e574000e081397b00348880280a13e80012053fac003002103c00183cd464002008261a70005e4800608009f7002d28801c0266a0002408008f9002898803604d30400840800427006e64800802b09400480800a3d0018c4803c0344a4000a080024b0b3448809e04a6a4002405836c005e08005cf2057e8801e05b584002a0fe8f8009608044a10008ac80ae21daa0005408e5c67000048800e98dbb4004601a37000067c3a7c000208002830286408094370d58006802ab18007808023290059c882ec08001670b748084ee2110dc000c05afc40006080010701a680809a08066b90011dc8018080b0b100174c80020f363800282114e80012081656500011481da,
  0x802da101cd18803a080005308000a3038f1d005c080124705e7cc80d6080003509414081ee0800e75005edc83c608029830021688414080635f0007708022080067f0e427c802a44ae88000601fa7c001e0803367000690801e0dd5a4009802ad0400102473d4002416ff74005608006c50037f0800c08015f720b388800a0acb81900000c8024081222f00039c800608001673d0cb0800e01fb14004c0800bb7002ab48038080157d01d02480120801d89003c38803667e2a4003a080033d0511f880720801345011a0c8008080e8af0001fc844a0800c31005d2081bc080024b00be888006cebb5c000a42e5c8006e021994001c0800c91017eec801e1a26f8006008f1a800360803d37013e3c805a0d00080048d17e28003c08877000c008028810053d0800c08079ab00118880800c8f08002e08012d100150c80aa0b8e5800f61573dc00e4020d04000a081619b0000c080b6,
  0x8005b3003c3080120800043043fbc80c601aee00020081fbeb0000a081420806a69003bdc82e4054c8c056408055a90002cc801210f3880046082758700012c80120803bd1000be88020d288180022122bbc0012039690003e08131ed0029b4803a0802947062460807a0808c47002b1c8022080cd31000228806002b1b8003608157a9000354801e0800107d1580080060a5aae300000c8026080474b003808804211ea24002808255430000cc80200c088c03520d5cf0003001b57002a808000c108002a50178c103480804b07000d30804008cfd0002a08046a902517c801e01dfa0000e08ba19100002c80160801ff300fca8801e08007b5370cbc80b6085f095000130801209e3b3f0000148046080001f080007110e001003c08000531c1718800206a4a40046084339d0003788048080ada5008298803008005e700484880083671a8000c083614500016080a20ff3c4000608001e706ec30801c08002dd005d188020,
  0x800137d541e8804e200000d3c8904803822247c01a808029230072cc81a08b8a3401c0082c5d9000984802010cbbc000a0804243015c78801e08011810064a4806c08016e100aefc80440800af100da84834c14dd8c00120d563000622193140016080115f174f008048aa6f70006008000a301bb7080981b0380007814c75000240804e35006f088036382384003a085f147000258800202ea0c00102cb4640086080afa30003c8800a08000a7018c3c80b0080d50b0076e4802818839402360800685010858858608001370cd02c808c088a44001001d214012c03c9e4001a0800ae511cee88004080013904bb70805a080036d00b364804e7d89e0001a0291d400061669a0001e3f8dbc002408009f534a6d4800a08001af00b298802c084032d0004f080120805383016004801c3af1c40032909d90005a08028490064648012081fe7f0001e88004,
  0x8000710630c881180800101021108809244cf8400720804ea10004f0807008005e719b090801eb36eec000c0489fc006cb3487c001408015c1003034805208001610187f8807802cb980062d8a69401ce3a3f4802d6080bef300980c808808000d3080020b083de500240805c33006414804808005cf025b3c800c0802afb00eb44801a080aa5d004f88801e08008ef009e0c802866b46c005a0800a3d00b92880c0080380b00607880f8090bc80262080044300a9ec8032080008302341080760c8db4000c7e552c004e08427370001b0803801a7a0009008278bf00038080de0800a9f35c6548028080011509f54c80020802b3301f550806403d12800060b415c004a03c68800580800371004b7880506f51f8001801d7e800ae155a4c0006080059545ed2080b881fc3000180800a1f073080801eb436cc0042021240003808002510d3f1080220802273001cbc802a,
  0x3853c002208210a1001620808008016f90d1920800a08000c771dcfc80123e1cd8001a080a22f0006d480248427f4001c0805a670014348096043e48000c0865b0000e080563f0004cc808804392c009e09c906d000008821c086bde30000b0808208019810b2194821c570c3c00a208506110000f0811a080170f0d8c6c803811c05c02aa53f2c8000c0802e33003f00802008e458700004080063246140094080c96b000b348024080939700032480080796dc001208229cd000370803c081b163000578808a062794002403c5240042080af4f000208803a0802a5503ad1c80840805d7900945c800e08021130008e0801e09215c009c0800a4916b05c845401dcac01085b3f8c000219c870006408048ef003fd880180853f050000a880900803a27000b58810a161f2c00d8408514004008031ed000bc4802a080022308003130210c10044080d2bf0064e8802a080071300850c804e,
  0x4341a00004080393d000468803c080a53b0002a0807a0c79fc009a080a295000c18804a0804fd90025f4802e0803121012b28833810000298d036880b8080e95f0030d8800205335c004e08951a100003880de09f3ec0028080164500c324800e080a693000c2080ac0800251080066500ceb901e88c528800820fd37400cc080037344517c80c0023f1c013e775e6000960c1644000896dda40018d5182c001008019ab000d5c8002033fd0005a83decc002e4a9d000020727040003c987da800040800409151a40802c0321880016080625f00099c801e080003b0e178080f228498c03dcd846a40018081e76f0002648026081baaf00132880ba1af9cc000c2350dc0034080227f102f3c802604a3a8028e0241dc008a08007ed00f3b88006614bc4007e8739b000427026dc00a808001fd080026b041a75001608114490020d08026,
  0xcfa3c005e0803c4300e9a0802c08251290007288024080184902050080160199ec00480800d5561d2ec8008085e1c0034080176302fba4806c080061783f78480546d427400060802ff9002940800201bd7c00d2080037300c3588042019c24010004691400a80804f25000d74829c08004430243ec80d20813bb3003868801608055790098c481acc937f400ae0ae5a80238080501b005bc880600802f83007128807a083019f0000648004080230900c6e4801e080047f0087608008080017500d6708024110548000a0866f400380802ccb000f948072080041908007450036e100160805ba300729c8078080181d02259c81ec723f0c000c2358b40044081551500019480121b89d800480800c950b8e3880e8638dd8025e08047bf00038480de073bf000ec76463800d202129c00901b527c00de0790280018080019102c4388022561ffc006003fec40092,
  0x1306b80034038d9001280822e5b000640803a03aa04002c080021d035e5480423b86f0034808005cb00b12080160801343020454801e080029301e16880802315a8004697cb840162087059500004880320844fc006008722d500004c802a529c70000454295800540800971094500805aa37c4c0066080019108b38080f0080017f0100e0824e072cf4009008016190405d480be080007108004450900a9005a08d764b0000848026217058000c049490004c0876f2d0000788008080354103bb58801e09a1a4008805c214001802576400660800f4f058020801e081dce1000924800c08008dd02382c803e0810c190001f080be0a21bc00ced94c4803ae02800400100234cc002c08002ef01405c80280801fff011ebc801a0ac9a000ca084b71300003c830e080033d0049f081500863b00006080016f014314802264f38000600803d1b001bc08032,
  0x64001c00640827a3700006c80723e9b200006bf3e44017a1b6ba00014094568000a080026b1294d4803809252a900001c807c3613bc00240a6dcd300000c80840800fa719c38c82b21270c800fe2075d402c208027530091c8821608170e700096c8008063b54002410711400ba08013930b4a10803605d9ec00de08000e50800259011b4900b808070c301af88800808000651012188030081afa70002a88004499ec0001a08002ef247084803a01c21800c0787e1800980855f2b000038804608f2a650000548006b21a300078080071f01bba0800c334fc801ec5213d00098019f4001cc030798009c075f300098080059304bec0801208003550179e48022080d523000588808c0808c53000440804208003e50145dc801c0830181000114800c022254004a08208cf000128809c08001fd1126a080d60803a5b0105e4823408000c166ecc48020082db57000424802a,
  0x3e28c005008004c700a54c8022080570b0035b880600b4d680098d053b800b80806e290015a8800608010c90102fc80c0080003d080007f1fb47500320800fbb001088826a080109105e89481080823765000b5c8580080080512668480061682280050110b28000c0800515004240800c080078d075e98801608067c10047c4805a0800815172a58804a08004bd012c5c801802012c001c0801e25006d74800216f168002a080568d0011cc8040081170d0000e4800c07de74003208000c5199538809a15f42c00360a579800428368bc007808000c5134e148012080092b01f440826c080bd4f0002d881380801a2118362880ee031e2400ce0800a7bd76d808052291e040036086064d00003081dc08000e315fce882a651661c001e0801cb7003350800c0800bf50ba748800467413000140800fb5002518800402a060005c080067f08e9b8801c08008db02ca3080720800c2f2e91dc8006080006d08000bf052201001a,
  0x801da5032b14802c08006d300212c806008011050f40b4821a0802fc3038be082540803e810055b8800c080dbeb0042e0800c32a74800840805dfd008f00800408002770535f880063fb874003c09627c000e02d2d8007808023d500c8988004080094d0052e08006081aba9000e9480ba08004c100372080360800e57003e4c806e83a5780498080a939001268804008010bb082218801819a7180012080939500030c80081e2bcc00640810efb00453c803825a524013208009070101a88064080135d0fd7a08030a872c0002402dfa8002c28c4600048053390005204cdac009e080022d012c50800a08002e301e30c80360800053051f3080141cbaa8002e03069c00300e034c000c08004497ea46480142c81d4004e080526d00031080342c3328003008041350016c880720800a311a69c480ce1dd308000a0804b49013f8c8014080f63500046c801687ce400012,
  0x7244c0022085f3b3000198800c08014e326fdf0803c08030cb00e68880420801faf01e2948002090c5590000108064080071f06d87880120800dcd00378c801216650000141b12880006c6c50c007e080477d000910800c3f8dc80048045028001c054630000602fd24017c08009a902b6e480180833bd7000074803a0800821024888802608000ef2b9d54800c08033a3003ebc801c02d69c0086035d2001ea40638c01820805d6d0002d8819c08000df0386d08014080e90f0003988070092eca70000188012056bbc0048080249b0ae3fc803205df1000a60800b1b00522c817c06fee4001608250000320802d1d0490ac801e0801319047fe080480c52f0004c0804d1b00076880d20817440032080033b022070809a114d2c00c6080543b0011d082300800283044cf080c00e507000fa0801c2d01d97c805a080032b228258805a08001b101812c803c08018b300243c8048,
  0x23a7800021280ec001001ea2c000c08000610407f480200568fc003a05cc880090734fe8000e082fac70003f4808453e4a4009608b59a9000028800408024c503cb70801221156c0030080006d05ee84803e080110b002c90803408004ff027be88038022cb800465675ac005a46c1e8020a0800fd9022be4824602d1c8049a081389500131c8006061bb8007e082b7c50000a480468c6bb0001e0800e8702c5148012080749b00a350801408000590822c880100801a35013698802a0813ecb001b6c801e08052a5026598802a08004e1006564809835341c00120938301000010801c03b5380020193738000c05926001087e5ed000100ba5d000080800371080052f00bc6100f6080040f007edc8028080118d00f0cc814c08001cf2fc1648126b4f44001c00807baf012b40863e0800a7b00661c803c0801a2f003a34801c08021e900e76c800c0821d5b0002948008,
  0xb6ff44001208135b30027e88016080327b000b04805008000b513e76480180c509c001c41322c0026b3b16800fc0854b990001f08160875b500162080d973003b7c800e080d60300083080060800d8b109d74817279a16000320b0a8c005e03ff00001408007db00b9d8806408011690331b0803e08242b900025483469ea858003801c3a800fa07454400c015d7f4006204766000ca0803983017214804408004b102c05c805e379008003245476c00a60804643011f88802a0242ac000e21f668004206f87400480802cb300082c800a0197400008c2dfd0007608266050001d480840817a53000564807208001eb0165d88006a30fd400a20890d39000048803c0800bcb0953108128080b8a5000ac081380252b005521c4ee400602ba84c000a4da7c800020a2e54003a080083316812080c002b7a000b4,
  0x5e1fd000420807e55012a2c83420800565008748800208022670171ec802a0801c5503b4d0805a7706d4004e083f2890000a080161db6d400440239ec00340800a1f004b24800209099ed0000408054082ddf90000f8817808002690194e8802603c1fc006c08001df027ed480360376e8029e0a7ad9b00000c80ea4b9a980038083c907000478809c08000490d1ba080a808001a30800293027d710004082ae11000828800c022050006c0e16a8006008003011ecd6880720812d190013bc80621821d001087782e00078080d0210001d0804c08004bd087bb8807a39c0a4011e01c998000e08228b9000374822e05311001e4080131901c848801a0801af3023d348016026388003c0802a89003870803808013ff001420800a03813c0006da4540001808004a30228f080241c903800180828015000858843e080290303165c80cc08004c1720e1c800c0848a0f000294800808001af20f41c8048,
  0x8000a7080025f14470500a0080031d01f194809e0800c0b00e10881500a6693f000008802895bd280042081208b0004ec80260d0768005a08008ef01e4cc801ed498a8001661722c00e008139910022dc817a080236b0061d880a2080735b00030480307ef934008e0215880042080048106b544802065e484003a080013900f87080b45a45d8021e2e490c00ba080f8e7000508804c080098f45744080120804a41002994801204c7e80030054528000c187e0000de080062f0355bc809e0800a9fcafa08807c080813b0024308342080bc33000f9c81ee0b69b0005208000610341c4800e3238d0005a080011b6aa90c804c08000ad09d5548014080042d003a24801c0ead2c00422b35c000020800f2911f774801e1b1e8001c016410001ce0801bbf12e9f48068a453fc000a08036f7003a80801208027b3002b7480aa2def980030087a5a500002880c0080de9d005588804c,
  0x80030500a3f080286ccea00026080013d2dec2c801e080c211001ec8801e080033d0056548016086ec47000090801a081289b00304480821fdf2800380803ee7008b588064067500006c11e2d800208846c800040454e000a408044ad00e278805208083e70006e480140800a7b00275c80362f9060001008008ef07ac4080240344b8001408021fb015ef0804010005fb008f10801e0839d75000084807e0882eb3000078813808043ed000d0880a208003a19c359480ec080006508001e7043f1d00040801d8900084c8024080e90b005ab48078080380b00099c80780800d0f05274c848c046524018c080001d08000250f9a75000c080091d08fcf480200800a8b012ca4802e08006f12d09d8801408021c101b0d0801214deb4007c0800b512d6dd4801452bdb40006080006b1ba900801809bb7df000010804e0841a7900017c80302a214c0024080058101853c803c0808bd5002b54805e082ad79000468805c042fe0002a0824d5500104c806c,
  0x4a6a3c001408030fb00a1a480ee0db9f000cc080f95f0006a8800606177c01a40ef004008608034c9004078801e2387e402ce08002410302a08180343260001202f6c4006c2a2a9c00020ceba0001c08000df1a10a8806ed0de6400f008345b900006480be0a34d000021873dc00580800067569e7480260800fbb00157080360801183000cd4801208007db15c7a0806cb474a8001645315c004e0802c2f02d9c0803e080554f030df48054080bb970002748018080f115000c64808208001cd007d88802a08000610f84e4803c080178d0042cc80ea720fa80024080006b080018d06c48100145e869800180801003196ef8802488e6e000300849933000080802e0800e1d06545480180802203010b9c804a0803871005ae0806cb08c18015c0800dd501b0b0806692acd4066c083c173000544806c0279c4001602f3580060081996300016880140a2bc00048,
  0x7ab47800961743ec0054084d497000034806a080115f032d3080380289600058133590003c029778003e93614c001208002dd0107a88016080f2770002948446080102b002de080a80805b4b00029083ca09f7bc001401bfd4003a18000050800053320821402a026c1c006c26ff34000e744b38004c48eb80003208356f900008c800c080794b0059548010267024005406aa94000c0833f8300033c800ecd490800482c1cf8001c02eec0003c0955ebb0000188032080327707c154802e08065a1003e28809c0bf31000140811333000488816c08245bf00009083f647a99c008c6d0e7c00f60829201000760819008005b33312c080b00387200028080aa5700195080080fe900007208015c500245c804e06388000f408011d700b028800808c639b000038801c0496b0000208013d5001ed480ac0801f67085314802408a87c003c,
  0x574cbc0014083f05300010c8030080221b0371548040080dc510005ac802c085aa4001e0815b410002d8800608009d9001aec80040802f810045b4805a02109000f05c58900408080042d00c4e0803c70b048002a072f6c006e06b678000c080266f057e20803008007c900f980802a4385a4003c544234001c086516100008480300800cf70034bc805001fc8400e40801a93004e048042534a100058077b80002624e35c00520800d8d002cd08030080e0530002d080de0801885005ae482cc08218e70002d4806608e21000b20255b400f008004e1033444805008018e501a534800c09acf8100001481362221f801f808987d10000a88014080002b2770f0800a0800ed5005754804408005d101ba34803a077880006c0497e8002c01ae10002a2dbabc002e0800cfb011b208014028988003a080017b03f03c80c80801d39165d3480360801e07001d188048,
  0x800199013514801e08001852886e080900a180000760846cb500012c804a078f80012a0808c89012b048042080099b0d4fe8800c080025f007530802c08000b501e728803c0801d9f002cc0804e0bf32c0012080160705aa0081cc0801df90172c88248048718000a3d18d4001808001af089a24800e0801fb5007808804e080336703a5ac806c0804261002edc802a080014b0a5190804e58583c00340800de50021fc802a18cd0800a8083c25900016880320800cbb09860c81ec10000831a25bc83dcac48ec000c0802e79009054800c08018430080dc801e34801800380805d5b0059d88028080501d0345a8800804bda800421339c400a6080010d4ded8881440eb980013e080245f005cc4803e080416b0014f8803a0803bc3033cb48038080b9dd0018f480060800679426b78801e2a79e400363ba170006a0836f5500014480322b8bd800a00800e750081788044718eb0013208f314034c,
  0x131fe400c0dbfd9400163b304000c008002410ed0c0808c273728002808004c1933dc8803002671800aa0247dc008e0813b950022c880c20805da900e4bc816214e7c00070080064d265320804a4bb0b400f408023e3011c04810e080019100907882cc08005db0800611005031000c08022e500660880164d2e5400da2548d8009408020a10006f08006080676f011334807ebfe7580018630108001808003775a7758807a080026598487480300c15d030000048082327e700018100002bae4560c00208107990001dc80dc622b84010a021bb00018048a6000040fb328005a08320930001bc802acfff30002c0804025011c088024082d7bd000190801c080102b00f7988348080160902095880cc1c7a30029a2ddb54003e080166f0d9c60804e1155040010080130700afd4801a4a73b0000c080210d000e48801c041be000440806785007898801e,
  0x8012b310afdc803c08056f300c78c8006081320b0027d88068083ef6f00005880580d66f8005c08001612c338080d8080107902c0b082c808008c3003e4080b6080b893009944802203e5b000060a6c1400a4042ebc002e080010701c1a08024062d1800621dd6040034080144d1f4d84805008009eb09ec8c852c0800071080033702c965004a08016e100a8e08018595a9000060800191077504805e080268100067880240800f5b001320802a08003c7003c3c800e080074f0b75f0803653ec640018081bc5f000fa4800a042a800012080029504fac480540801525039cfc804a083091f0005e08040da42a0008a08179290012fc808c02047c0216082f02d00021881da0800cb300193481000801feb0014ac803608006790062b8803e08005a700314c800c58f40c00e408adeed00006482c84964dc002408009a302e3a4800604da180044274760001c080352d036ee88012080011900e82c8014080016108001c106b6ed0078,
  0x3d85e4002e173718000e08456d900014c8010040b84004a08002f901b2f88084063830000c0800fd10bcfc8802e0800337236c1c802a0829de30002588014080206900122081ba7acf040434080509300063482a46d21a4004a0b7c88000a0800295d75fa48018034dc4001a0800443005b7080340800cb5070f0880080805989000518803461b1b00072081497b00090c8036019ec000420801d39001e0c80260805bc9001b1081180800257080064700f5410026019e7400580800a5709a53c803e2ffd280066082e56700083c802a081295b00105880100800a21090b2880a8035a78007a080018514f7948054a479c4010808002f500622480fa08018f5001728813a5897a4001c0826ebd000474801808148af00018c801408108b3000b5c811408af01b00008c80480e8ccc002a562508008808013690540d880d4052a9002b010c89000f808000c708000e3065c0100a208010af001b1c8040,
  0xbcd5e00004578fe8003c08001cf080020b081c6100541d3f28001a03a60c001ea88df8035229904c00740809f6d00736480222e6f68005408038b703fd5083440801b6506929880b813af2800b44a0850002a085657500012c80361557f0000e01ec140088082924b00015c81b60a540800140809a570084b080120801d87193cb480220880d7d0000d88024080009708000d371994100020803a67007844801208006bb007e688012277dfc00060aad28001c08007cd009cf0804417e4180078083b77f0006b8801608031450029dc80440801093055924801808199f900023c800a08027b30042c0812605912404560f4de8003ec6e40400de1aebd000dc06c01802102a4158004803e2080008083018004e0cc431d00000480060814093000170804c080082902df7880024302d401420800a67001a70800806ecc00048b731900036,
  0x808e0100084c8200080dcb700071c8192080074f001fd880d80802b7b005c68800c0806a2b00b9f0800a0805b4b014f64805c080252702839c80760801a2106bb988012027654002a100000d08000472387a1001208009eb003dbc800e285da0000a08c9e81000054804208032d10010088018029b38007806c67800480ffeb8002c2e24400088350c7000aa80377401bc0847965000034800408006491d7d44801e04c020007e0801f9d0009fc800208dd600004227bc80008080247f08a6588046080275f004f44809608001992c6f7080b60800281017894810002c5ec019208007c3010140803c9cc46800240803071012d808038080024101759080a60be5b40110080446f00e02c821c08002cf02269c80300800ae70b1ea48004080696b0002c480c808030e50027dc81980801763000d4c80de01a168005e0800be100615c800c4574dc006c08001d3007fa48014080025f0a712c80040ed63c0026,
  0x801da5001af88118068508012e0d168c00be0803c3500429085a20240ec005815e0dc004a08003df3177388088027b280012c3da7c01500808dd90008dc80720f90f0002a080871d000294802a0596b800082fe9280018085b19f00008880180beaa800240877fc50000d0809c080340f0032c8802a0394fc002802ad2c00b69b199800040d8e40000208001bb74f0cc80a207ea88002a08063770003a4801e08100a300326880b416e500040c08000890d63f88002c7898c00280800ffb00437480a20810f1b001fb080920a2a6c017218ce28003c080006d03633080ae0d4d0c00300800c7758452c800608010a30019f8800e33169400be0b7c90008c314fa8006408011630015f08024080c2e30015a8806801b308000c0824be1000560803608002e70588ec80ba2e268000a002dcc0008c0300b802b6,
  0x69fb0001c03136801520ff974028c31b48c02420364e8000c28526000100820eb700060080cc869fb800260800d2d0077ec800401c6a40018045da4001a080221b01f93080060808a790009ec806c1c4efc0016080163d000d2080440b2468002a08036d1007a448016082f55b0004f880960804963000414800208000a31364c88006080016f080050b0111ad003a089414b000018807408013bb002b0080dc01f39800120812fcd002acc82823000003c0862086f2081605b000134801e279a00000c026d080022034be400240817a3b0002f480720959e9b000018812222daac002208042190016b0801a080684d001744801608013911914f080140800727002468801208013d50317e4800c070a6c0048085b6af0000d4802e081282d0000c08002300854001e080006508001910c94010028219990003008018fd0106b080140802c23004d988010081d11d0000d880300801655016f388038,
  0xb97a8003036ffa800140800eb9003c7080102e5e70001a03938c00de0809b59006ac0815008000e50309e08118cd12b0004203d6ec01b608017c90f810080e41ec378003008003710aff6881ec1ea500002a07e7bc014a080390100040880260800b3f68126c800c0807b0100a8c4800a01d8e0002608004d50b8d6c800c085b05d00004c8024038dd4004c0801763008eec806e0801145028a8080a83382700184081367900052880140804e05005f0080780806fe9008a708076200c7c01400a745c04f804a344001e02b958000402c250009008023270034b080184ef360000ca29198001808003f5036d6880180804ec100220880200801a1703d1988004080009d096f60800e08063c1002adc8030040484008201e5a000c224194c006408001df0092ac804a063200004819a2d001fc771d38012c0471600038,
  0x7c1208004408435e500010082040803277004d1882ca0809e9500142c80a608021130050b8803cb15820001e1eeebc01ac0d606c003a080187d0c65e8800e41bae4003a0800f4714239880060ce754000208006110587c88030080a7d1000bd880a204ff9c012c08000a70800175028ec500540801b7f003d9c80106c3414002a0806e770016e0802a08005bf009f548036c7fda000e0069b20008e094ceaf00000c8044082a28100025480d80da6bc017e080229100069080de080037300e34c827608000c508006f7014e99005a1c9d1c000218a7500012080315d05f56c8016608b200038361af000ea041c8400461041f00050533a70006ac9561c02f60803a8700763080cc10c64800649eaff0004e52b2dc003208000710365b0805e09401400381a7854002267dee001340d6048000a0809e8f005a548002d7566000c4,
  0x80282100edf0806008000fb0d7d9080145e8958000408005bf488e8080d407983800fa08000f10e14748044a8feb4001e05152000720801d7d0071cc8166080addb0002d080020971cc02be0800af147f5d0815a06057c007208049ab035f88801ec3423c000611fa300054080008b3422e8800808002c5091dd8801e02dff40024083aed10003c4802a098a80006423a078003e04be140214a54f14024e0369880046081e2650005c480182fe1f4004a080503f0139188006028aec0078273674002808021d70323c4800c0800fa1008c64808a0800125111e708018080303b01f9808008080144d0aae10801c0814c6f00022880500802405041878855011c0e8002a1d202c00020802ecd0026608010080b1dd000180801a08399c001c082f9e300017480020802c57021e90802408002b3007b98800a94607400500b188c003608010870031e88010,
  0x3046800aa0913dc017a04bfa000cc0805d95000d1882fe080127301854c807808276bf0001a4800c0802b55005b448048080112702cba4822401c93c015c080067f0e7fa481180800e710150548030082e60f0001d480060809f910033a8801207d12400480802fab0101ac800e21a538000c1e8cf0003412ae780002081707700036480120800623002fe080240800dc90016b880480804bf1010bf8800a0800ae50e32ec8032080491f018d3080c04fffd000c40394c803981abb5804a8080013708003050560b90014080235900ad2080a20a9d540058043b84000ed0efb000180570e000060804f2500160c8022081b121000330801408026cb000f988052080035bb4173480500801169000d84801208453ef0001c0805e4513ec000208019db0b2780800401fc3800242489d000301de770001e8a801c004e08002e70056b8807202f6f400060800853094ea8824c,
  0x800017080002f34fe014128080696b01cb1080d0067710009848ca6000e808194e9001410823c0803d9104ab8886d02552b8000c080006707f9e0800e08150b500050c805e085092100028880320355e4000c0801e4d000d0c804e0d12f000423745dc00280d1874000e080041b19520080100801c19003ae080088f33f000342441e8000e829da4002408874df00001c804208112a50002808004080033b1a8f68801e0800557023acc8042080002b080004706817900200802ce3006aa8804602f2a4009c34ef0c00ea0d422002723e60740318022114032a2587a800ac6aa520002051bce0001c0942e67000018801208037d500c684801e3e52d8004408001670800577014e41002a03ae440018029dbc001007deec004e0808423000d8080061d2ee4000602bbd80036081394f001ac48036080c5fb000930801a93d0fc001e3e7be0001c,
  0x81e991000ff08098039dc00010080ebfd0029a080a40800337006ef8800c10084000c408078e50046c8809604860c00cc01d0f401680a9f67700000c807e08194802fc08054c5014fb08006034c9c00780801fe10012ac8028080009d031704800840addc001815ee64004c02469c00922d96980028389478000e08d221d0000448090ad975c0096081ad0500017082560801f1b0b79e480120828bbb000060807408010a501c46880ba44b13c005a080167502b1b08028551b80003003792000e605b174000c080131903460c803c080184d000dac807c08072a3019f44800801bf2c0012080831b001ce8802a0800e5d0201c4800a08045f70005d08098080079f00a90080220568d4003e080004f0cddc0803c0823bc10002088016048f240110080080500a7248012080007f05f3d8802408082f10093b0802882e540001a07bab4003a080b107004668800c,
  0x80023b204d88801231ad6400420800089080031d069b0100ee01d034008401a9040012a68618029614fb6c04360801bd700156080a208001e702597480260fa250011a08114bb00013c80220802acd002a18803e0803103002bac801e080006d08001af02756100160601740038088926700002c80188497b4006059669c0036054548001011f268001812fbb8002aa9aba4002c089140900011c8010080134301023c80120800761022cf880f615dd64000e08005bf00e860806a0f6ffc0014080027766c854809a0800af3005d90809c304c6800020801f0d077a4c803627d7a8030008024df001f288420040988000a04296c009c08001c905c03480900801d35164244818808177610003ac800a08008dd00caf8800e193d9c00460803d6f004f508032083de610000f480069e34a0000408002c513e7988012d8d7ac001e0802417005a4880d208060110060fc8012,
  0x5a8ea40006080009d02a468c04e08024cd036e1c801a0802bf3000958800a080215b050f1c803609fb58004a080827b004bd480163bbb78009e39cdac001e080a9eb0002c0808a080094f019ab4808e08041ef00a65080260800067080032b103e5d00460803023037ed8801e06462c003e713f8000be08c40c00960800851001db886f20800b1b006f7c8018080136708f7c4800407f0740032083dcaf000248804215f6dc0054080136d00119c80340800053080016f1cf67500ae09afe8d000018801e584ff40018080006d0709bc805a05ba88000c08024d90609f080500749f000f00408d0000a165e7c004a0810051000b78809a083d5550001bc80180800061080038f0320ad000c0208ec004a05e7c8002e08013bb051bac801408015bb234acc804c0800251061224802c08005d10026bc800a0800fb30011108044204e6800300801d09018d58804814dfc8002808029d5006d68805c080492b027c108024,
  0x581b00102080789700041c80bec5c61000fe084ed370002a480960800a97109e688012080010f08001250601e5000a08001a301383080180dba200008139030004e3f08a4001e08005950304a8807c0806785004440801e2170bc008a0800ef90052b0807a0435c401d24f39680014080055d08005d50055f1001865b880004008009ef0021008020080cd630008c08076080368b00906c87501d2be4001e7106880002080b8b70056248016080179f197a78801202703c00260ca23800543118f0004208cfb4001e091370001210ebfc000408028610012e48012334aa0003c0800283362748804408016db00182080240801ebb0007b880060808af100033480300501dc0088080009d4abd4c81b2080002b080016105daa900ba0bae0c05c408004fd080051100508d004607dcd0002c0800d7900350881024515ac00060836e5f00008880401725a8004e08071e10040ec80cc,
  0x855e3b00003c8054081ee5300011480329d9c30002208030790019bc80560c93400018081cf37000850808e20844c00aa08000f1067520816013a5e000a208005b30041f4807205b54800720d9c2c005c2ca44c03e41395340004080202d00123c8044936e0c001c0800b0304932c80320807c4900020880040805617002ca0803c0805e49017b688056bfce940036022e50003625bac40064081b8a700156c806e080010d029d8080600403400012080260b00f0ec80c00805e7502275c815408d1a40240084880900030c8030080024b0066cc801e8b99680096080074510b48c80060802f7d0004e080189e66d000a202ae7c002028710400840800b5d013f548024033554010e23f500007c080026981cac883c80502180028081fcdb0001c8801a08008051d97c48006080018500ff888064081fb7f000120800e0999dc000c14990c001e,
  0x231c00001a4e1d9c00040808b93009e048044080009d6dc75c801c08016cf0c972c801808002dd9e18dc802a080032b00b5808030930960007e08024410b7234801a64f39000120801ec701e74c82281ee89c012c44bfe4004215112002d06eb40000160800b9b51afd48006023e980006080e83100471c801808ac259000084804208018fd03fdf880420800035171ccc80660801f91005e08803808075b9002bd882ac08016970075b0818408aeaeb000078801441f140000a08390110000b4800c08018770074c48024027b04000e0801aad000c1080460803263001bcc80a208001a307812080381c6ab000582d50400054080016f07b8e8803281ea14004e0892aaf000028808a929554000408019c7048bf4827e1191800234059c9800305b5db80034080026508002f90185710024080db2300034880180800905130ba880f80800557017d88819c0806997000270804417c8180076,
  0x803161005d08801c080009d042f90815c01eee8001ed4102401ce080109d00960083c214fc2c007608129430000f081700800c830af3d0806a0800a21002e8c8116565bb0001e06db340006080245f0b6c48805e082cb7f00023480080807721004aec8012080011b021b78809a02814c00b4128244007417962c00700807c37004074802008530690000ac8012080a4e1000af0807c08033a3000e58805a085c75900018c8026080048b0341a8802a08004b106879480a005907c011c3d0ea401140803023005c0c811233fa20030e080050b028b04801208000c5080025701e7a100040805c2f00544880140804c33004430802a08a8fc00040800191010ddc80320810c8d0001d080043180d80006080011b080016700dbb5000e0800c610abdc0802a080036d0652c4802e080b1b90002d080c62ad4ac011c083c65500010c8154080161b091554815e08006df005648805201e24c0032080184d07052081504bf1400160,
  0x80007f01e234803e08384a300005880460822a9300020484d60800b99001790819203b3840004061f5c007a0800aed046690800c08013d502b558803c0800293cbf74081a20da82c00680818901000e2c80361f7b400016081d06b0003fc800203409000281932c000240801aa700187880140f91d0009c038c08004c0801ea100708080545195b80024080e177002df08020080271702f5f080f6027b6c002e0800dd500a5d8805003363800220ac41c0270081b0e500011484705c0b6c01380808fb3000d0c811a04b7c000460dc0ec006003885c001e0800ec3191b38802a1b3b7c000808145e70000c4804c0816cdf00032480542709e4004a0800175011b00801c08069b50155b8802c1e50300012080025112a7bc802a7fee68000408064850026d0803e08e50210000148028130344008c45752c003c08041ab000604801c05de7c004a,
  0x17895c000602c1c00042080c02f00057c801a080044504b89880047b5b8000181d7c30000208017f50cdbf48040080170923e4648026080160f00368080587b1dd001520800f4f117994806408000e3021294807e0cb658006c08000490800071059c11000808000654de1808028080068300b310802a084160f00045c80661a93d000260800167086c9c80960801bd100959880160800f67001bcc832a374ec8023a08346f30002f4804a080006d080017f032931000a62388c0084080002908000b3bfc37d01100f22ac0006a0b2a8002a08003f500588480720800af30aec70800605bc0c001e0841f57000118802a02482c002a0801b55013be08018080327b0018708088080006b0800071026a61004a2cfb9c00ac0801bd7000834803c0801d7100bb44800228fcd8004205080400160808b090056b8804a080571300040c80222950500038080308504b800804e080148d007a9c8084080a3a500389c801808005fb00bd948004,
  0x8000e501258480167bae18002008003a91825d880720282dc003c0810a8300466c827c080211300115c81f8b4859c039a08000e50c05d08014084108d000488803c0803b9b000730801608002c500ebd4800c0809b35000ffc8012080723b006dc8800c0672900008080970d0025408016094051300002480500808c89000a94801e08045e3006ad8801e446554002e08004cd27ff608012718314003c084474000c080134f029784803c10629c003c08000b501523480180ff5c4001a146ab800360805cc3005e0c8010068f4c00480818efb001c14808a0848eab00007880b608011d101c27c80be0805eb7003a8080b60800bdd017d448198080028700c95c827c0be58dd00000482222f45d8019e08000ef0800397021e9d000a03cd6800b608008f9062c3c800a08011fb44e2d88054d0acd0004226c334006c0801f39000a4480980805215011bac803a0490b0002a05ee0c000c3a4de4003c,
  0x4055a400b8081666d00140483c801e71c0034024594003c080100f0012e481400802c8100277c829208196d50013b0800e080008b019a44807608007cf0030d8802a081f13b0001ec810832034c000e08004097b79e88030033fb800900805197036a588022bc8aac00060bd5580014019df000b80408000038084c3250001f0802ea3805400500453bc0016080010f08004cf01e3a900260801c9906cd54804e080377f00608080540800119080056501b8f9005a62ab0c004c4324bc033603c96002520800c2f01067480f008003470169d480260588d000240813c790001e8805441c960003a0ad73c000e0d47700024080079d0975b880a008051b90083b8803e075e14006ccf5fe4005e0800653005f888144080136d0016b0800208007cf53924c808a081219f000388801608030b9002724800808046c902352480065ce9700060080c2890091f0801c0804bbf0136388002,
  0x80bd35008aec802e027600003008112e5003d20803ebf7ebc0094046344003e08045f501838080043dc5d8001a089f5cb00008c800c08001a349682c81542ba36400620800a6f04934080342391a80020080fb7d00030880100802327017a48812604418400260800641003560800c0abd98f00000880d8082589d000208805e353d54001201e978007a080042d007e8c80220805b2502688081260805567006a8c808c0acbec0148a14a8c05d21834b800220b4da400240800bb70828fc808408000fb014bec80020800607005e70804608019a303138c801208028db00066080023c214c0060116a340058099d4f500000c803c080035f00687c80502a019c002408051cb0076e4805e19df100032083071b0008ec800a08000d302e638801411b3f00024080134f01f988801c080039700405080d208028d501c134800210aa38004068b6c8005a1e8f640050,
  0x3ac8840032351358004005a5e8000604ce3c005008007556538948022175038007408001990800293009561009a5938ec02c6177860006c0800ac100213880240801d3509ee0083180b6f300198324b600082034b5400240800eb7082944800608005092071c88002080325d016384806409cd2c0002080025f9cff888040118cc800c00327a80014080ceb70001908118080ba0d0010e0802a080f4db0049bc802446e084001803266400aa0801e1311a400803a08168df00137480f2080012509501882fa080175d00146c8366091a18004008004fd004b18803e08001251fe6a4805207dbc800787f8318001208000ad019f1480305167bc00840800527008994800c163be4009208334ed00029080de3aca8c000a080037308006d9005dc100180801421082950808c086be970000e8800609a2a4002207cde8006c08013f900c630800c84eaa8006e,
  0x803029000c30803c05af78004a1afb64002e0621d8002671416c000a0ac21800a20800dfd24561c800201e740007e91a2ac00f60801e950838e88040080010d08710880a4c9625000840800449004d78802408003290076c0808408004fd03f1b880460800355235074805c2653340012492f10017208001b108004e101ad0d005002bea400288aa8e4016867959c0026080003d4a66e0801c138a3800f2326dec00300800463018e5480180906340076758a7800800ad95ff00000881b004265803542971c0000a056604000c08091c900311480240800115080025104f68d00500834f4500008c80fa08007b5003b88800ed7b15400a6080006715ab30800e0bafac00100801871049df480d47fda9400640a04ac00c80811365002a3480ca0808e7f0003008090c533a000420801ac900108c80120c6bb8001e080264b00cedc8030,
  0x8669af00002c8052080177b098670805c38f5780088030c48003c080c6eb005bb0802c08008bf003c5880280d8ac8000c0800e2109db9080861bbcec007205be4000c4084ad190000488038081df4d0015c8804eb578e4001c0808ac7005c1c802009d22c003a080285b0021c0804a08276e3000254802e08127bd0000f0806208010731817d4804608017411a3a0080900800097073ce080c002766000861a524400fc080004f063e84833608092710033b0806a080020b00758480069398d0005607bdf4007608cd53d000018800e02001401e6080208903e8908042081d02f00159481de0bec500038080018d07966080040800dcd052d58800c021cc000180808225000d50804a445f9c002e08032ed00066080d4081a0b90002f880780461180004122d0000864fe064001608000bf080019914287900901906c800bc04ea30010008051a10006f0820408cf5c3000048836c,
  0x80071f15f07c804e08006df00caa0802809fc30002a06ed0c006c1f260c007e080033d28078880620b97a40148620afc00a201ebd00648080002f080006b2c7181000e48a2d4001e183b7800242d42e0002a08014cb0461e4805a0800a7f1c9388804e5293c4005483656400603b05c40016080011503049880060a573fb00000c805c0806fd7002b848058080b6a500051c804a08038c50040a0806c0933f93000028801808022bd0633c880040800b990014d08074082acf500008880360818cc50000ac80060ebbd000780290c0000a7475c4000e080457f00077080042ef7b8006e7201c4001e0ae610002a3d551400e20808d2900025880121da7bc000208000e5042770803a08008e9412e24800e080036d0800599005da1001e608cd4007819288400300904eeb0000148558080b2c7005e9482fa072790002285854c001e540b70000e,
  0x8002a50082b08152080adff0004f48016080c9af0004e0801a0543bc005e080decd000450803808001a300cf80812c08af76f0000288288080de3d002948826208005ab00e5148192a7b11000325d983c00480ceac400587a682c00300841b0d0000cc800e08f580d000010805a080194501d46480060800e4b10beb0805e109cec000608024af0017b8802a0e9304002008152210002a4806608d2bcb000058801c4397d0004e0804f87003ffc810e08010f342d5d88002080b50f000aac8052093a08100003084380665a00050080136d00a18080360547fc000c07b82c001c2aa1040020081b7db000424809a0801a3500fb10803220630c000606c520000c0801fa5001618803c1e53b0009608347b7000134803a08030ef001770807a0801bef000fec80120802b6d008ea880b20803b5f00ba9c80382c12b4007e3bad58010808001cf024e088012080024b115e348046086b3290000a88026,
  0x80233500939c802a08038e1000f7880666ed6fc001201ef7800360d623c001e080fb1b00015080140810f7300033880282da30800b003b30800a0309cd8004e7c14540066080554f00a7d0803608031ed02ff7c8036117f1800025f7ddc000a080040909ee80800208007f7003a9c8016045bd001ac080074501d5a880a603c7d4003e511b70001608001af2ebb64802a0800a1300471080080d432000160800dcd02b9ec81e8cb5bf40154088068900006c804428ea4c00d2044c5001ea036a74011a098267500001881ac081ef8b000b90801226b23400847735e400160800d0f001308801408020c3096b50802808001eb008ee0800608176d7000204800e08039250091d880b2062a84009e0709a800ca0800f43137874803665d04800502e707800400b0c88002a0824dc300012c80d4afeff400168fb6b000f0,
  0x834540038182f2c000a0854761000258800e08058df0003f4800ab63fe800ae080048102382c800e153320005a081f26d00010c802447328400ba0800b2901d7708036080064d00465480345195640020080426100794c801c826fa4000e0804a1d015118807e086657500008c802a1d55e8001e080149f00efcc800c06d1840072026ec0005e8c70cc06fe08a42b70000b880060fd4a4002e09d920001408001f703ff58803008002e70a2cc881f2080a31f0011448016080224b0bc2688008080043f0f5578800c08005cb08fae0801c080006d08002a51eb749005a03bf4c006c08005db028614807e0801d89003c6080302105400026080848b001c0c80640224ac002a7243f8000c0591c000080805921000d10801e08111290001c4800c082737d00034c805e08050ef0025e0839808029e90046d083300a35cc3000010805a094f3c0010080002508001fd08f0ad002c0bc98390000048004,
  0x8900610000948028081619f0003e4803c080001d08d714801a031fa8001236cc44001c089274003c0801c550239c4809e08007cd00a2388006027464009408c58b500009c817008002b3010d9c81c0087e7e10000fc826c483844005208013671684388078080028101bcd88020080206501c73880280803df300a2788078ced1f8000604212c00361469d0001408005f3202d48800a08024f70022a48020025ce4000a5d360000440812d6f000518800abfdec400261195b80058080993b0008288024127ce0002c082cce30006288024080138701c180801008000972437e080360800ed102322c808c66113c007253e9a800101b1e78013e080cb87000144804e080015b00b040804e0f0e34048c99c8c4004408001850093bc80280800161064bcc803c080002f0563c480140801139011d8c802808003f1591fb4807a080008b08000c5024e31001c08000a33013f880ae08bdc40078,
  0x1ea194001e08011ef24ce7080500800a8b01f210805408234f50000988016126e3400ae08002dd170ee08026488894004608003590130988164075ec00048084a9c300023080281fed2000200803b71008120801608087710001d48024081c97f0000b480080ce4ec00220800af1028248800c4b93c00042a9293c001e08005f300d20080020805e0d00140c807e080145900130080100890dc90000608060034da0008a177e340002083e8930000c8801c08071f5000cf0801a43e82c00427d5168005e019c8c001203607801f4052c90004672e07c0042081cf9f0000c0802a01f3ec00904efaa400303d206c00122c5a88003cbb70100012080013304fbe4807210dfe8007e36249c00723bd5880042131f1c011c0812dcd002d2c809c047584000c7f3c6c01029b5ee800ca080259f0038f482d8,
  0x40c680032064c6c01e020920c000c08004cd39bd448046080862f0017a08060080016712702080c804e67000be0ca0d400f00802e390012cc801408061090005848052314fe800206c6418001c0801a8906c930801808004437c464080360bef2c00021f3010003a4c524c00d22d1f080110021ef8038808001070142988042c39984007a08457f30000b0804209feb400540801727001e34815c14b1e40072d9cc28014808022b70456d8802004da28008a5052d400520800a63017040803c08028d50562f8809c67bab0004808018ad068b80802456ee18000665cb140012293ef800024677dc00b8036684002c08687a3000034800c194a04001e080222b004708806408b62000680763d00078b83fa0001002154000867ab004052e08a608008801c54800ae,
  0x6e3d0027884cee0001c23d738008a4ef3cc001e0800191010d888026100004905a7cc809a08006f1b915e88014081af69000130803c056738003409f3f0003208031450058b480e408540a70000a4856a080107b04ff9080c4087da3d0001088036080ea4000c080009508000c1bc9365002c0bc20c00103467dc00500800f7f0154b4802a15ba2801d2076cbc0038053c740072088f5ff000020801602b5fc002a1aefe0000c0800347142278807e0817d89000924801e0800337022dd0801e0801a1701872c80320232d000181000013325b80807e080023901d024801c79a5440060081d413000234803608007cfa70520800201ed0c002203451800380806997002008813008cc2803bc4d7650000408003a90190f8801a0803c850272a4801209d3075000010801018bc10003208049b501e22480c408e224003208002d7020e40819216da04003a,
  0x800a490024908032ab016c0034619efc00500800c119d40bc80e408002a500b73481601bfec4036608543bb0000308318ac00e00162080a37300152480b409195c002a0807115000d208002494d1c003a7540680044080186700dfa080188edcf0001e3ee454008a0519a0003a09696c000c0802cb70097a480140d95bc003001c04c0016080155f017160801401ae2800489813f8006081d3d8001e2ab59400600800a210341cc803c10e29c00103ddb14002608077a7000b08804808556870001188064081165d0000f0805c08004690122d880060e6114000c0800a8b02eedc802a0800283007fc0801c08001a54588c881e00688f8036601a70c00bc087702f000034801099eb8c00963be6f80074032ff0003408009071edcf88020080089b0032188006080f8cb00148c808a070d18007208002570b2dd4800a,
  0x173540033c0803ae50005d882640800a93002a80826a0e882c002a31eea8000c01b2c0001010b420000e507d7c001c128a540066080064d02c700801e08010fd00bd3c802003242c000a080ebb10001b08018050f4000b609d8f3700001480820802c870087f0808408f383f00004880660e50a4000e0801025000fe0806408028810059b880184d3ad8000c08005a7019fb0801e6c204c005ab474a000440dfb980238080091d0106f880a877785803bc65e360014a080cff700013c80a008022f70007d480360ad6a00084080de610052f8804a041a940058023bec000c387144000e0804cf1006ee0800c08000bf01d5d880120800fa35d97cc801008015cd00114c802408018c103942c805009933e1000014805e15a3e000600475e000122924f400c00800f530556a48026080149f054ad0800a08018fd00336c803208000df017a388034,
  0xa36b800600801367000e18815c0901f9300001081e60ff55c032242efa0001808058ab004ef080080800dcd028a208058080076d0ef970800c0818b35000918803208dbd9f00003480d2047dd0002a08009f5013b4c806c15af6400164669380006080025700e31c804e72acb0005a2e74b400540800a31002b2c82ea01ce20006608020c301ba6c8036231e98002eaef4d4000e0809d01001bb080a6080004308001eb066a45000208c1a0f0000208082082e72300018c8020080062b00383c805e08004930061e0803c1c4bf8002c0ca6100262080371b000edc80f23a70a8001c080db1d0003908006080020902d5c480320807b010002c08024022ac8005a08019310dea0c8004088fd070000fc805a0d6d28000e03226400d07d0eec005a79bcd80090053238000e08014330114d4804c0a4658d00000c801aa60f90007c08075b50038288090098ef8005c,
  0x2e01c001c080195103aa4c808ab58948006648902400b6435f200010080010f097e00804a9cf6d4000a0cdd580038081bc550001b8805202fd840006080177b01f0088096080006502886c802a491da8002610fd54003602ba0004d4080640100bcc88006080755f00746c80188404b4006a0800d4f008f8880140a6e2000780806901000e308018080016720ce00800a08b884001815afd400020ad5880022026d3c010a3785600004082d74b0001988048045c1800780803ab70564788012027ec400060800f470f2898803c0801c2b02e710801805b500000cc7e9a8003e3be39c002802a50400140807f1500196c8046080e629000378802abc9154014a08000d308001f301398100ea0800b03008a24800208c6e5f000028807c12c27000d808000e32a6c0080c20924a1d00002c8054081df5f0000a480400b33ac0056,
  0x80065399feb0801ec6becc008e24c67800260816619001c54801e0b37b0003cbb6168007e0c3ac401720321a80222619014000e0cef08002a0802eeb05585c800c0800359043f3c809c1a08b4000c05c0e4005a08000c708002bd017819000408268610002408060080266900ac808336088a4c000c080658d0006fc806205b9b8004e080119b00c18480120614f8004205425c000a08019ed0c1860800e07a08400420807e67004cc08040153840000c0847ae3000078800208000a7056f748078063014006c1d4c8c005427bf2c001c0cae6c00500811aef000be48016080090500e850805a02a3fc006e7bd760001e0814e73000c64805a080fe7500211080240800b15003868803c080b8270037f080ee080c2bd003b9480a408713d50000a481ba4b0d08039e04f1b4014a08003131bc538802205ca3c000e08002dd03a6288042,
  0x80051b38ca08804001c518020007d3080006910c6c007019d9ac00560800647229150800408010af0037f8800808007272897188054080040f0b8e10810085d4f0000e0802d1f00aa44804e0a45c17000008801e082887d000094803a08018130cb3b880aa08001750a911480a88c615c0070080085301a1e4802a0804555034ef080ce02528c005a08004c7076f408064086173b00019882ca01a3f40038080092b09bdec8046080b6db007488800608070e50061ec80240fc9cc002008013d900230c803a08000c7089ee081c2031524028e08042c5003cc0803c7a2ae8008008069c5010688801c0856b0005c08001b70159b8803c0811fab0025a0800c05fb880060038f68000a70f134005c4df7f400c60b68f0003c080399b00fe38806c45bda0004208013ed00273480063b66900028c34380005001a0e0001601bcb4001a082758f0005808018,
  0x2ef4c000c23035c001206ccb800160801d35033d74800e080676f000e50806a0802ce100576c800e08035d50452c0809408011ef00826880744129f00070080db910002d08002441364004e01a590001e080002908001fd098685015c0801df500113c836601b6d0031603099c000c093fe40002210c580082080357d01e7a4803e08003370302088004028c200050080088300430080720b54fc008e080044f1cb90080180819621002310801e08008e101017c80020803e1d0023f080400800ec3034bf080a80800d850e36408014249d18002a100006145b1dc8004080052f90bb4480b0742f7c007e080036d454660800c07c028002e42db6c00a208005cb7936c880180862893000048809c2d30c00072528d8c02e228ccc800c0084bb9900013880740837f0d0000508058080001f08001eb072301003c098d3ab0000188014387fe0006605bb44016c0800af1007674804a,
  0x802e2d0004d8804808004c7003608802a0ab73c00040800e5d00753c805608f86000cc199e58000a4dd78c00141f1da400e8080006dbb8fb4806608000710a8bd080141d6d68001208036cd01573480840743a4021c3d00fc04ae0801609008ef88002085d8ab00020c803008001d301ba94801201a480007008005990580208044080009d3634d8805e080035500ec4c805c276b74006a0800ce3048b70800273dbfc002e0800b930166b080063ab684003c319974000e0800035080006704d231002a08025070066448004084ac210001bc80a413c51c01360801e1703d8c081d60801fbb12214c807e0801b7f0027b8801c2d91e00066080006d036f0c80905d9c5403fc08027ef00104480f60271b0001447eb08000a1a571c0044080e9b9000a0480120800bcf007738800c08000a7015890803a08002875b33bc800c04665c00b6080143b009ab8801c0802e00056,
  0x80bd710001b8813e0817acd00040c803408005c904bf3c805014a2bc000a07a490006c9af78800920804819001abc802208132f1000210869608363c500006c802c08124790012dc8016080052911efe08066133284000205aa900040084ef05000090802a0816b77001eb48012081474f0017b8802008000c701a60880300b534800de03401c001e04c180002a087e5dd00002c81660800dbd0010e080260800089080013903a415002a03304000340a45c80008025af80052082a4c0006080dde7000138803e1e5384003a08065e30014e8801e080dc3f00408c806612cd200066080006b023364807a7304e0001014c940006e080075502ff6c807848f0bc00c008041cb0344d4803a08000c508001070564010054080035560a638847a08022e104c98c80c6029e3801920f3cb4002c08000e927d2148018037c3c002e0302700036129b94008c0800223051d84802a,
  0x8002590492d080340802441001248802a08004c7018e4c800c080a175000534801e23d06000325c8fc4009008ec68100002c80600cae22b000004804089fab40014080011b08001b7016565005408001610b74b4842601cc400130080011903ada080180811a4d0023d08012080406100218480262c20c0000a037e3c00021c13f8009a3337140008080fb4d0005ec803a08000fb014190805a0c8d84000e91486000780802e190005b08352081aadf0009fc80561000029212aa08048632830001e13472c000a080149904770080080804c21003c5080944bb7a800180802755000678810a01bf340040080107b00195c81b80801cf300271c8084080002f1ee93c8036122c60000418f3d800260800f593530a480580aabd40032080f0d30064888028a6126800187597f80060906978003608021950833f4801e0800043038550c01e05b56c008c078ca4008a,
  0x8002b30055188028080007f080015112925900c203f69400180393f40028100001d496584809c08bbcdb000084807e08018c700e76080320359d40054080460301020480060800cfb0020d8806c23f39000e408190090013d883c408001cd38d8a081144b4d58002a0aa7b401642bc9cc010e0800359011180809c0801f75042c58803c0800d3d003b9080d6036594003608c4285000018800624579c002a0800083080009513fc690020065918001e080061f02752c801e02356000468da92c00c621ef580018b81ad800320940d4f00002c80d606433803de0a2fb4032408014cb000f9c80440480440048080362301d11c804e23dc50001cd2a638002a08006411a8fec803295902000641933680096080020b00792c8032074338003c08001b10108b080fc0ba868001204978c000a08006fd2a6660806608003fb57188480020804ce10181d08090,
  0x800bcf05823c801208103a3000930801a02bc0c002e84e5e0004452db88000a0803eef0009e4805c08003011bb7148036c9a8a0003a0800133080033d00bf1d003e08023f3009ad080040802cb70028088038397258007e08006cd0030ac801203681800240800565136d9080641ce1f8009208d36d3000014805a5d2ff00270080018d02a7d0827c7737380048080139d055228834858af680010b8c698000c08007610d05c080ae080ca9d007104801808293e900009c8002080db8f0003708016087c07300018c8024080136d2050d4802408013671eac5c800e329a28004608000fb08001b702582500180dc74c005a15eb3800ec023cb00060025930001e0805d4100032c804c029d24002a022758000602904c003c09265e300000c8018080fdc002a08001a508001c90326a100300306c00096081219f0000fc803c1ede5400060812271000270802a0800e71033b94804a,
  0x2686c0004c0801e7100a45881100808c170001b8801e08e1d40040460e0c01f8080398301446c817c07f8d40006086f8ad0000e88006081ab09001fcc8214083456d000174805a15edf000920aed4c003c080112d0f9a7c800406dadc001a08004a905bee880347bae30002c0800c2f02f048804c080020bce3c40804a56d08c012a0800aa90fbcb880e602f08c0078080263f06a1d4800a0809185000228804208019b108b53c801a08001397ba450800a0802a830712ec80060801c8b087ff0800e6c2fcc00be2e5d9800440804a5d002f508006089555700003480100804b2504431c8012636540003c080c86b003fa88020034a4800a00803c6b003e288050019bc8007c0800aab15ad70801a08006830664ac806c16fb1c01aa01bbb002320800107da50d481800800119027ffc82d60808ab50003c080665ba88c0002080d06f00035081c016ad90000808001af0477208046,
  0x828b8f000e4080c6081b60b00168c801208000a3022290805a080010d8f523c800c02298c00120800d870d52a080081664f0000408017cb017658802a176034002c0cc64c001e03e1e0004008109630017a0814006f020006619a434007e2870a8008a080078d136a5480960816ed900032880100801475006eb8804a0ae41c00040ced6c004e08011830362408012032cf4001e5147a00024080006b0227e88006080308500f834800c06720c002408416990003b4805a08000f1080085d0169c9004207cdf4001815f00c000e5303f800a8030a4800a031ee5800de080060d71f5ec80120800a670887e8803008016c30015d880480800e594e44b8806227976c0322080115f0012c0818635c9c402d8080914f0050d48042116500001c0811ddd000ee880141291a0008e080109d12a1dc8006080201b00ddb8800e081bcf500095c8024080311901052c802a,
  0x800649022f60802a08064c1000454801c15282c004408001af080026901af3d000a05260800063afdac0006080001d080004f0dc6e1003e0202f4001e072fc80006081d5db000d64802a080030509fe98801c0263100086080ba5300ae948288956adc01ae08010fd004038805c0801f390102a0822e04edf402a672bc480004083447d000150801a18b49400460231f0005c0801b4f01c9a88034080008b0800167049051004808000e5073980801e0805fa1000e94806008002e7009b6480542a04740044080c7a500029c801c080c6b900297c800cad925c004208074e101038080023f68bc003008021b303386c800a0800a9f16bc48801e0801f0d02d15c802a0808923001e78804a0800a570133b4806c08009ad005174820857f9e40032080005308000f10574890048080609d025568804c0800b7b7e94b080f2c226c4021c08044a500589c83c00808e25007144801627f918000608032b303c834805a0801127002b988054,
  0x229b74004008088cf0007d4807808030a9000e648270c6600c025e0803cc7008b68802408011ef1374008002080042700730c801208013df01dd08800c081de1f0001c0801c08000974ff1288014024d60001c08010a50286f880420804193009834806e08006d301dae880ee0800c959255b482b808008c31052c4802008002cf0dada4804808029ed050354809c23992c02084861a4000c0806475004bb480080800449027f8c80100801df9022cd4805a0afc9800380857d270002a8801c080340103024080b608000c70800251096c1d004e080010d1257088066082ecdb0005b48064025a9400200803109020fec80120800fb30c8b40805e0800c3105abac802c0800257079bc48136080160f0d6440803e076714002a2ff77000160801afb07997481dc0801efd00166c800a5a16f80030029f28010808002834044d88300080006508002330e053901040801bbf0b2c0081b608410cf00011c80dc02df24002a093be80012070ee40002,
  0x8002ab08002bd019841001621321c006069ef4c013408000830286c484b6583d00034802b03000060fdb4c00660bfe88002a46f274009a0800fd1067f50804808000d3080011b025f81004824beb0002a14be0c000e080032b08007d30065810022146ed4003c04bad4001202d1e0005002210000040801169041568801208025bd03f57c80240800f5301e81c80360819d17000360801e01d1840030080040700c7748014080460900062c80543d90c4001c158094001207c7b8001e080002f0800295050eed4096080244d011df080d4027e1800c401fd4000b6080092300580c815c0801c4b00958c83540805123006374800a080a85f0079e08012080161b000e94803c7d51c40006bb5d98003246c09c0022080043f2d6930800c0800eef00a93880680706d8003a076d9400a808000ef080038b02a3b5002c0801c1304d78c802e080002908002b308679100506c6010001e,
  0x394d4003008e402b00003c85cc0801537000be48006080035b0052a8800c080018d3cf770803408cce87000018804a08024fb0074148024488b0c000408237ef0000fc804a0800acf088c90801eac6904006a080005308001a55320e100e017aee000ca08015252526cc806e201c10000a0800161047ebc800e0800dbd054700814e0aca14500000c8012080e0350003c0804808083290029d08084083a78004a02e30c000c797f0c0028081228900012c8102080107900c52880ec04df5000d2080f60500047c8030080156b028a8484c208386810001b88016080092f1aa95480440804451008b4c807c0805d19005c6480140813f6d0003c48004d012440014080146f0031848016080a187000258805c08007bb002ae080100801271002dc080180807211014a308030080249b015090802c0820c8f000158802208002dd01d3048006080044f554b38808a0800d870048b4804801b57c00540800ce300723c8038709a3c00360305e00090,
  0x697e4002202c280000e087994007008005ad002814802601fcd800900802ee70046e88034080127d0018308072082bdc300005480ae07abb0004e0800167049ee4805408000970474e480062f4720003c080026b0156a8802608003350072ac80d6082204b000ed0807e05127c03841000481006e9480c00800281959f34805a0380b8003c08070000080800eef0184108006080d0810008bc80be258198009604a214019e08fd00000c08007c3003408804a01dbcc008a146840017a0800089080010101f07d001608000e90115e080080893fa100005080041c86780026044a2c0024080199905c90c807201a51000c008005bf002930801c25be28000208004430220cc807e08000953436b880120802c39000a9480060800481042b3880180805bfd005f48800c0420e002806b4ea0020c067aa8004608011270063e4800e076be0002808044bf0019b08072,
  0x36ccc0122c6593000406e4930020c047d9802aa08000b508001f7034e5500c609f5ca9000018802408b86490000308056120b74002202a240000e08343430004ac806a08034910146d0815c08093b5007488815e66967400120916b8008e080014b0494dc80b60800c7700227080240800869003728802808003050412088008080122909839880a60687fc003806070c000c72c1cc0012080809500a6908034a5316801980800185012e5881940306d0029e02807400360803835000be88038036d28000603aad4001e09e6b0002803eee00168080004f06b670803e080b5e7001744803049bfec001e08002572e641881a81ba8d800c81206280030080028305e348804e0805507002b0c801660033000fc080613901a4a880547be730001e08001750b288482900270dc009c65d57401b60adbd0002409fa580042,
  0x80cc4d00366c8066128838003c08000170a61d080620801bef03e36c80f008000611b9c0480525e1118008a59bca400560802d7100558880280802f7500aab880b00805e0d023ed881564d30ec0028081b4af0009b48006080314b024b10800cd44b58001834804800240429000032080210d01b97c8300080017f00cc64814a08006ad50e8b8843815bd08005e08000b301d36480020800abd9b6a88801e0809b1d00f2fc80782c67740022081bd45001d28800c08005cb0d22d08098080008b01dc60c0640802e790015d8802408003f5004170803c08001a302761880667b45e4008a08019970b04a8809c08000351a3b8080425f1e64002abb552800c002ec0800ec258b90011a3ffe0c001caf44fc000c01fadc000201a348004008000590800095032779001a08010bb001064805405093c00c008027c50059248082157908000802e6280046080312d00e10c800c,
  0x805f57000f0c800e0406900060af6430009c081205f000758801c0b9ca000de1b312c000c08012cd0030b4800608000fb0800503027e4100327972540028080356f01d1cc801e080188f00297081a60800ffd05972c80905abb3c030c0800fad0059cc8054080033d03abdc80229a6560008c08024c5038bd8807808024410604a8805808022e5002058808c080040f08004cf0039d1004ecd046c00a20801307022b50835e149b44001274e230004e0812d6f000864800c080229f0f14dc80480297e4001acd6fd800400854949000048804e0d49f4002064406c004208076b7008b2880161089840026080013743900080a60800089045aa4801208022730d5bd0804408019b5018c68806c02d6d0000408d0d0f00001880600814137000f188020037e8804140800b511bd400816608053450005ac8006080050b00cb88805ada1a5c00b0172afc0010080179f1e44ac80140a5974001c,
  0x800eed010b1c803ccb276c004e08002e72b37f0801e59ee8c002a0802d3b00d480801ed0ada4000a08006d901b7b0800280e8ec003c08003fb256784802a464ae0004240e76400186e720c009a081dee50003a880e00800455096c68801c08013bb001680802c16002800280803775015a08808a080026b15c21c848e01edb800900503380010609468002002852800040f59a000a40809113001c588016087515d00003c800208004c1041698804c09438d9000030802a0802d9d03c5648014080019176c76c80640802ac5004c2c8260722bcc01420800d8d00f258805a2056d40044801b0c0028080037357bd24802002f13400460802681003570805a0800a1302879480f0080d62d004614800c029ea4003e754358010c0801bd915b550806208012d1020d64801c08000bf0166ec800c08913e50000b4800c0800161028614807e7be538012601b4140048,
  0x80067f0238f88030c24bb8001a081354d00041c802a083c8f30000a0804e08016bd005504809a85c77000a808003b90e01008062080425b0311e4806aa1b2a80038329308003608002a101d30c80d8080078b1b79fc816608008ad01b09080c208ef149000044846829273c001c32ff340002336f80000c1d1f580024080026908002e3021a610018080681100ebd08030c14530004e309524003408001cd3ff2dc805408515e3000174806c01a154000c02e1c40206036b180034160680006c08005ab041b08803808c4f7f000088802a0a57940034080080f013e24806608004e11811108006080041b00684c80480824de100027c80260c55a8000a08006fb007f4480a804530c023a5f4f9002f415ebc800bc0d6a500046080130d1a54c480440800b8d063b148066080074f0130f0801c0800c830b236880260729dc00220b13180038080961f002a68802a,
  0x801a89024a20801e096984001a0800b11004550804c0800089080018d01a5690234080349d00d5f080ce08040910009c4802208003371efbd0801208000650800089787e3d005c0800059080083303a54d003c2d5b4c009a082d6a30004c880860809deb00034480b40803a13003cf481f206c9d000360800dd500cf8c80100801139012da48054096701d00000c802c01bbec0228ce604400e4086bbc100013c8004080103d566acc80060a4e68001e080d757000984808c0800ac100587c81f80438bc01b00800f251b122c807e0802c410173688076031dc4000c080c6b30043bc808a790980005a0800cc7001b54807808005bf0143dc807e080036d24a320804260b81400540ff0240012080025704eab080420800593003984801e1011f00014080032b018f2880540800e3500f400800a080468d0008dc809c8e0adc002a080137b024360808c08001c11b02388016036774007a080107b04c258802e08c8d4012c080b9dd0026ac8036,
  0x2b92000660633fc01aa0b9a0000a8131f10017c080015d080018d01080900c008eb48700002881fc08115eb0024c0800e080038f01508c800a1e98700030063e70003208002dd01a57c8018080139d01612480c4084effd00003c80fc0800e2f001e9c84260801a93001ad080260e5534002e3f6bb80048473268003c04236000300800959023940802008052ff005500800a01fa7c0026033f20000c080258d004448802a14ef84003c08006df368114800c392224003c08176390002d480dc0800c5f005cac807e18ab7802dc0804a5700edc0806605a48c0008080046300437c803066072400a2080023301f9c08066089447d000044801e2fb56800300829cf50008d8801601c9ec01a00265fc02aa057ee800f6271914007a0811d4d000c588034081e5590010508014080215f00fdb880161b9c9c00561d0fb000300806c830038f08028,
  0x46780028e39907401080da90c00669321c8001c0803f5f008010807808023e30008a08048080002f213270806c080033701efa8802c08eaa750000208082080370704b98480123c1f6800127073c400060806689010b4880082ca0080010052cc8005a767b14000c08005171508c48072080004f08003a107c33900a808002691cdc28803e0f41bc011e0603600050080052f0067c0801613f0d400120801b830c5c108018172bc0003208037a30020ec8010080b3110007bc811c080267b003a54804c0801bbf01cc8c801e25323000200800c3101abf08028,
]

theorem S0 : RSFrame.seg 52065130000000 52065130997444 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500110410004004514404500014504400514510400510504104514000104500104410514514014504514414514414514510510555550514515154515514415514514455555105555554515551155411415555555515455554555551451455455555554515515155555555515555555455555555555555551551555555555555555555555555555555555555555554455515555551555555555555555555555555551555555555555555551555555555551555555555555555555555555555555555555555555555555555555555515555555555555555555555551515555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065129991808 0x0 D0 7627 = true := by decide +kernel

theorem F : RSFrame.finOK 52065130000000 52065131000000 52065130997444 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500110410004004514404500014504400514510400510504104514000104500104410514514014504514414514414514510510555550514515154515514415514514455555105555554515551155411415555555515455554555551451455455555554515515155555555515555555455555555555555551551555555555555555555555555555555555555555554455515555551555555555555555555555555551555555555555555551555555555551555555555555555555555555555555555555555555555555555555555515555555555555555555555551515555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065130 * 1000000 ≤ n → n < 52065131 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065130000000 52065129991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065130 <= b) (hhi : b < 52065131) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065130 52065131 RSData.cov b hb hlo hhi
