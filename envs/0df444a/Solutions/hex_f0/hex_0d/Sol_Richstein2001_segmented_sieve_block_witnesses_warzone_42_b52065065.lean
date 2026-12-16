-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065065
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:19:14.533775+00:00
-- url     : https://prove2.me/submissions/7999a803-6358-4b36-a93d-8149f6952554

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065065. Every even n in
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
  0x381f800280806fcd00ecb88002d5c61c00ee0800aab7d7828815201f24401d808086630050dc80a808100490025ec8038133b4400760800029080002b08cf59011a079c740132421bc000262ca71c00ae6ea478000a0802a970b4e7c80621bcec00036080315d00055c8058072474000866191c009408070ed001fec800c080134500f384801408000a302713c80460800e9b1bb8e0806c08000df02ad988020080b0e900b4c882b60468cc03ba5f7978000e50f69c0042080448300059880240803c11001e40800a080a6c90005348006080092500a6e0803c08001150800119029569005c0806c3100c2f0801e0801d6300811480760801c191aa2e8800253f9b4004c080215901a034803e080071f0072b08030c47650000a08140db000144800e0800709999e60800608079ab00292480de01a10800400803bff02a2b8802c82ca000024032f48005e0806f0d002a3c8018080235902b4dc962a,
  0x8001af8c1ff08036080004304e18c801a0801597000e50802e025eb402e430b11c02a608004bd01094081b430cfd8008c0802cff008240806a0800611095ba4802c0b73987000004803c080908b00019c80f41bd85400140d6454002852f944000c850dac0042034da00078728850003208006df00df0c806608009496a1600802402a2c8004009cd980042080004708c7fc805409eff4005a399bb80050055738000a310cbc000268ef60001c080015b00a36880380800377009aa8806010aca8000433d2f000320802285004bbc80720812e6b00069880fa08038050006fc813e080032b010d88835a08078350002648104080438b00306480060805dd7001f30800a0b13840014197e64004e02cca800700b36b800ba0805fbd000b0480141dcd4c00120bea480022080417702eee480620800259005f508058080e48f006d80823c,
  0x80af33004828800a0805dc1009474800c03d554003c18000058834dc800e957c580054180000779eee080a055f1a0005c0803acd03ddd8801c06771000ba19395c000e0800c770cb5608052127104002a4f0488002055e068008a271bd400c605df9800f4080035fb53b6080722b13f400b608000c5080010d2c49d1003c2a659801f203bc24002808070f9000b4c8032066a000016029784001e08005cf091cf8841c07f2e000b208001f7007bfc815e08002a19aaec08016033834006001c0ec001e081880b0009488032081abeb001e4c801ea90ac80070080026901fab8800c080021d122b808014193418007804fcd80046266ae4008438370c00740ffe24000405241c009208000290bbe40803607225c009c0809809001a54809a080015d0114a8803c1c4f70001208019b5014874806008b4a0700006c801e,
  0x800d210de36c801205ead0000608002d70359c4803c07f3bc0014080015103d8ac80048f84f4007e08002830130e0801e08004e100375c80243c375c003608599f900003082a008008db063510802cc54b38000615bbac006c08000bf02180c8004080141b00612c806208002770e22e8800c081f3130001f080127d7ea400460800827070da080260800fa10a5c8c802e08003592cc8c880ae08002a1007b3c82ae080010d18fe80809c0800617002f08816c080004f045cf081e83f2b600028086a56b000030802017cfb000582fa060001a080154300baac800c08003fd697c24805e027b8800560806b0f00026c82ac642cdc0040042e4c000c369ffc0044080010101c9848028417cb4003608041bf00046880500814ed50001e881540800101080033b01f89100b608000c5080017b0159ed00046e6eec0002067d180118080003b12ec88800c08027b3009ed080ce080497300629c84d2051a500074,
  0x800761053310803c0800d3d02dbe880060318b4000608004b10639c08048080169700189081885b29e002ca1f96240318136514000c080035f89395c804633b4d800480945a8001a069e24005a080014b35e940800c083ddef000358802884d8d8000c0e81400060080062f11b980802a7c9af4002a082a3010005b8802408000d3080017f07f3510032080f3d100670c802208001190800239013b49000eb69294000a080062b0941b8806608004bd1d56148084085b0eb0000848006097c1bf0000188002141d4c004e085dddf000128800608001d303452c801c08012472a05ac80080801e3d00fa3c802208c81d9000060806008144c10001e0806c548b68002403a2c0003608082070027e4802acaad00005a08013c3005eec800e28ae7000820208bc00360804d270045c082ea02861c042a0803ec50030488002080ae050001ac8006cb14880028080017b137e0880020801e2b00544c8040,
  0x803bcb001308806e0809247000be480400b2ac4012e0805213032a4080420c448c00ea6aafd8009a08000c5082b8486e0028f940024081758d0007b4804e08004554f6150806a08036d1004b84802a02f9b800201e3b08001e0800abd001e2c802808009d904d0dc80600810c030010148006414930003801df60000a08039950008ac801206055800060815c0d00066c801e020a6000b40807bef0002288164080264b029d108022080103908cdcc803c323064003658dc88017c086b8b5000070800a080d32b00041480024540e80004afa970002401d62800200801a2f025fe88106060a4402060c3c5001980800d6901d56081800802351020560801c1a1768005a0804c07000e7c804e0800137055488809608001df02edc4802a08000ad080012520e459006c080061f0102c0800229a8e400060802e1f01d270805e08002a115decc810a080016100dd6081ec7eab58001c,
  0x7a42bc012c0811a7300485c8034080044f00369c84fe1edd88000e080161500d7848030080081503460c8004080006518804c8036080d085004188800204081c002808009550040ec80a208018b910848080fc08008f500cca8801e080008b302d3c800608013f30030c0809809ec31f000010802a458b640024080c6cb00907480720812500028376740000608007f70a9ac4803e904ad8006407d9d0000c080f6ad001818800608458570003848048b8c3a400780a230c0452aac348004c08055f302271081020d8b7c020a0800443021828801a4707ac00220d4e800086373d9c005a08025b10199c080ae19f0fc00700800175016a7c801203c36000c808001672478d08078083f3c1000220802a0b7ac4001e08001df080040f00c1d1000603a804001c0800c9124860480240847dd10000fc804205fdc0000807dc90002208005572351c4803802d8140082,
  0x8001370164e4802e08009893be620801a0813bb300026c8066048fe000d206767c034804d7140174080121f1194748058af7e44004e0ffac80012080006d08000a3188c6500eac5040000240807a1b0191e880140800fb30681b0800c036538003a2cbee4003808088ed00199c8060ac2844003c08018c70a346c80b25c75e8001808004a90659e8803e0804ce7000e8480640801edd0378e4837e082f44100019881ec0800641583590802c08020b90a2478808808000970274988048080051102644880bc08000df0dcb4080d6db84e4005a064fe0000878bc90002a07ce0400760802d9d0007b08002030814006a080049d004308802c08012b900436080603be520008402f3480010080332507d5388140083a2bb00012882140800f43002fd0805c4df888002a08004e1896ca48006025b980028080983b00e8088020087621d00006880520809b1d0002dc803008000d3016f7480b0,
  0x8005b30069d8807a0804aef010e1480662b322800a8080055d08005f300309900460800a8104b30c81940801e0703808c801802125400160801b55013f388050080137b000c08801c081e29b0003f0801408033ad006d78800c08002e30318d0803a25d7cc003e084efdd0000a081248ebd380660b930b8000ea8775c0028176a3c00aa304c18002401f2b0004cb7f048003604c50c009010a3ac01080802c35000b4c8056134ad0001808040db008cc0800c19b898001e0db764005405efac00040489fc00080822e7900008c803ca64e24002813f164001e08016eb0143e8803e0569bc007887dc6c001608047390080d080561c17f4002a07adb0004803220000d008004eb0239a0803e0800bcb2da874800ad8f2d0001a080009d048f948054080d5fb0005248010781cd40270080491f00036c80da080030133ab408042,
  0x8178bb001cfc802aaaa620002a0f5d74001024929400e408116fb000114800c0800e7d024b1c806c08009ad003a14805608a0259000098802e08acfaf00003c804e080041b08005f3009c31036209cd8401020812671000148820408fb0b100004080a20804db300b89c80d20388d801ec3c098000104a5f20000c38f478004408056750070c0800a2f2ee4000608000b503d3e0800808009d908d4308028086ea770000c0801a08035bf00142c806445e2ec00060801c8b006cd8800608006f104e354801828098c00680b7824005408410f9000434801c2ab19c003e16bf10006a080ac09000b1c803608002a501fad080480810525001b008042024cfc000c9741e4001408000e301cdec82e608000c7080023b1569f103020800e7500641c8042081574900011880280802ab9000ac8801e08000df01d3948096080229d00753081621db05c004208155f30008e88002087004300009480240800a8b03373c800a,
  0x80004708001670af321005a080efc50002948062084233b0001588066c9a61c000c30b5dc0042080002f080038f05d141011402a458019635a9e4002608004bd24866080063dcc34001c031494001e3bf9a0005a4aecec0020a672f4001c8cea34007e24cee800540800653168570808408042b5007f9880124faf64001a3e8810009a0815583000c5480506d583c0214083ba59000054803006a9d4004204a6d0027008011e70189f0803e08001155f8e348042090b5000480860fc50000e0802808007c3a480b081e00802b99002190800c072648001e05da140032393008003c08003d104582080fa08005b300e994c26a0808dd900145880423221940038c064f400180a702c003c08d134039424414c01400928d6d00001c807e08001c9129b48800c0800b7b409940803c082888b000178800a082e4b1000894807402f434000c,
  0x80089f001d748016038ef8042c0802aeb000a5080360800c914199c4806c080283f07932c81b69f4b60009e0804bd900043c80648eca3400141ffdb4000c0834151000064803009250e7000034800cabdb8c00220804c570022e0806e080c4010008bc801e034b8800c4080005303b4c08086022db4000408001c900ee44801a04b96800947ec210003208001af25894480c60806d7b0017208148080c491005970827c0800ac1009a088240082af4d000078804e0803127003d5c800e08002dd0093e0800c080151102d9088012080a9bb00081480162fb51800680807e6b0006e8802e0813a8f00036c811ca4d4ac005e0310c801b853d3f8001606231c00245fe7f4003e056b78004c084d6a100012081400802a6d00716080ac08010f10cc76880140235a00054080028d014a5880040803e63016950803e0642bc02940800b1526794c82c4c0bc5c00280800d0f82e5f4802a,
  0x6f1fb000020802987001e4c803602d9a0001608008e100bd248054080096b05fe4480300979ba900000c80b60800fd1003a00800423b00800665c58b4002a08004630041588024080008b28b930802001d8d00046196be4002c03635c00be0800907007f508006080012521c99c80680801a23003044803a03b3a0008a0e2af401580806fb5000bbc807c6a27bc02bed4fe6801b023f83801280801da50068f88004af44f0000609287c100000c801e35ffb8005c080319f0237d0802215b55c00320800cbb003c88801e0766b4018c09199c00340802ba300c294805609b2797000020800a06045c0020080033505981c80409129fc008627f04000b4080078005e0803419000a7480140801d2100ce5c801c0800175115bfc805a102c7800840800f4d0010808026080181d07493c802208004bd004350802c0b2eeb5000008819c0805bb1003de080e6,
  0x11ec9400d0038874003c0810fb5000564804a08000651c9e20801c0583c800120801bef0115448012081dcb70008a0800e5aa39c00a668f05800246853b0003c08000ad08000fb042fa9004292be540026080055d2fba38804c0804e190297f080600246300020274010007e3636ec00ac08001df0380f4807808592330000b48410080c037000334803a01b8b80252020cf40012080019902ffd08030080006108000c706963100145231f8009c0836545000310801208011ef04600c807608003290410a080862fb88c005e2480580084080095f5e9a70800c072918008a42462c002c077494010c699bf40020096b7400420807d1d0180b0802a080010f08788c80300801a35000d8480362cc4d0005a06158c01f29ff3880148080021d68e728829c0292d00228bb4ae0006c03ae280034080029327b82080140468980034,
  0x3b3dc00038538310003c080012508002f901c5e9003a086e55d00006c80721aa30000ce06b3fc0018c19414004c08005990dbf3c8072080363703424884ac01fd2003a608897170000248014031b74003c0800c2f0ce8dc800c080001d0981ec80040800d4f05a114807e088ff80042d4817c001808327310005ac800608070390032288002c8366c0024364d1400284d3c4c0024080025982fd4c80680904101000034806a080c895002f70806e080def50030a4801208004070186d08006080467b016e74801e682b28002208004930386dc801a2a7db000240805a4d0010e8802e08024b503f714806c0803ffd000e048054080410b021b6480c60802ea5000d20804a0800aa90149d480c6297c80036c08001d3027a28837c0800b99041550815248c99400100807f610017f48026059aa000300779c00082084547300003c8018081328f0002348026080239508d640802a08080ad0016848030,
  0x804d8d0077b4801e1251f800400802a4f005c88800c32faf0001e08003d70060cc804a0794e0001e05d45400407c137c00060839367000318816241ac8400c0043ddc00e00800f9501b40c806c1e3d340048709984007801ad1c002e0448e0004e08001bb0bf88c803c12495c002a08000970800551029389003c700080004e080364d028fd48006235c98003808017b900278880400801d7b01ad48803653157c00560800e210012508078082ec8b0006a0805e0803199042ad4802408000df017ae4800608012cd001590805c99d9580372414e2c03761c43280014071660003638b3e400363955b8004603e60400b4080007f0fcad4807e39aba80060080008908000ad01b19900140899bb700005080c6049db4002436d7b40060080536301381c80640b9154006e0f3c28001608024d700156c803c080118d032b44802a,
  0x805a1301c36480100801f99003f6c80421e1350001aa27d44001c28518c005c060a54017a080da5d0021b88114533b9000b2080354100a344803c0801d35014e5c8002082758f0007f0800408140fb0014b880143d8f8002ee0801b6b002edc84c60803eff04daa8804a0fd27c00820800c310805808030080144d36dc208026080051100319c800a02ae40000e874abc002408001af13b26c804680f070000201d5e400100b790c001e080038f006690801e275f94007a08029bf0008c0805a02623c000a0807ded0181c8809809244b700003880460804f090373a48030079a7c001208013d5008c888078612228009c080abb90002708170081b77b0018d08198080017f4af600801c815958000c080644f00087080c65a3e04003e08039fb01e0c883d2075b2c00c008b664003a08002ab00d5f0803e080280700175c803413044c007a081898b0005f8805a,
  0x93630d00001c801219e9700018032ea000100800a8b296580804a0b5a74004608001d300a0e0808a02613c001408006b909b114800a05e050002608003df039f94808235dcc0040a0804f6701033482fe0800955006f908080080161900335080040801db7001ea88026080114500a8ac805e080580d00c420803808484a3000050800c875d6800300805c33000668803c0d73c0005208060d900066c809808066010011ec803c080534700099480460800c11009c48803c0802fe702f19080929e5ebc000a505758005c09c80001860800ac100b44480340800977093d7480746f6134000a08140e90013b0800e080022d0107ec804608026c9023b988054395c40009008001c10e6ee0800c09496800ea0804121000414805a2e8780001a083e0bd00007480e2080055d01b28885e408007bb002140800604033c000a081eedb0004e0807e08007618b83b48050080058f00399480461dbc080002,
  0x8044ab0056ac8038080103d0027c480340804625006b64807a08394a300004080360801741006724802e23df780488080177b035618813e08000c505d4fc80ee08023f90d3d10800c080d2fb00037880080908f800a8080377f00c3f880240569b0003c08001cf05e2388012080185505b774822202e33000280800a310026a0800c0800e1709256880480801b730602b8802a03849c00322744c000b802b3b0001409d594b000008800603bb94004c0801d41012ad4808a0804fa5000c90801808001330138c0801e04b87c00380803e09001ebc800a0800c6103ca80843a0800ce50e7fa482d008002a500a7bc81620801c8d045298801c0229b000020805413018c1c803c0815c950005bc80047fb684005408006532816ac802008003a9006574801039a9a400020216a0003a3c8c6400fcbd2304000c08014e700251480060cf99000542d55f80054156c00003808005cf004270804e,
  0x960438003e080006d373f6c801608001b10147f0808cc9ea8800640284700030081d9cb0001b08084080ab0d0002b8813a080af4300019c800c08000c708001df0849f5001608002b3009db080120800061080011908b255001408003290137548012080343700484080400803a1305f94080420c6e7c000e0800cf1019de0801c0800d03199f38802059d21800160800f4f00be5c802c08050ef03760c806401dab400240808423000e9480c8251374001209a057300002080600801ea100eaa080100801cc907e600807803bc10008a0801a510ea924802003b23407ba08325d30001088084080002508000d306abc1000e4da964000408004b101284c803e0d0220002809a5300060080632f000870804808001153e3100802401c878007e08011ef002c94802c08015f700158c802808006d901e1bc803e0800c830da368801808036ad000968804c044d900020069950007e0cf7cc005435dca4006403c864000c,
  0x80012501e6cc801810000951501a4801ab9e9e8005408007cfd5b9e08196080735b0005dc80bc08b5e3500004c801e08030a90040008084080004908005090b5b0900160481a400fc437a0c00782cea7c003c08013f30335dc805005cbe4001e0b2b70001e12fae400c40803d2d017c6484bca1ae7c002409d72c300000c801a0255c8001e41333c009608025970017f0801242ec54002e08012bf003c9080020802cb700c634802811c664003208049730003e8800c080013d08001510679a10028086900b000150803e234cdc00360bb5e800060800c2f01347481f209ae68008871d6180126080024b045c9c806c29c28c009e0801337037f588006216104000a089c001000018802c0800df3008630805e08575270000fc801a081d2cf0002e0800cc79ef800660803871057c4480b2080108500f9d8801408007090022108036080013d00b45c801e0800a971e6b6880a80801e010101188670,
  0x24f77c000a0801a210231d8800c080c04700078080680a469fd0000108078031b40007cc0a398004a063c64000604de280054080d12f00518080060801f8500a1ec8034081fd2d0004ec800e402d700172276d8c01d6028f60002e08032cf001b6c8050080aaef0017848102080011b080015d04a3e10040049fe000142bcf4802c452f67001a4592978015c5e3a50004008001f79cd230800cb1b418001e0808a49000f2480080801e8901a2cc801008019ab001ca4802c0856fbf00004480101aa30c003e08004eb007eb88004229ef0001e032b14005615006800280750a800c003d27800120b09dc00aa080027707f3008046080210d0ca134800c08e3de50000248120d4e6bc005c0800ab51149f480fa0a9b300302080d559002764805a08127390019d880ca7bb7b4001208006fb19a100801227cb94002a080092f6b4258804e,
  0x801237000ca080480800503005a5080a20800049a623ac80840800a390e8c04826208005170342c0801a08008ad00b054800c2cf4a40012519410015408009c70bfdd8801e0800ef900111c80120800d810039d880180802881001bd8802a0578ac0068b77d24000408003ad09f3cc811a0800c4149966880240800653130fb08086085382b0001c4802802fc1c0212080e5750059308162080b92f0018bc8052080d0ff0029b880f815a52801b0080003b8074d8811a3ac31c000a0713700042082ba8f00057c80140824629000094800608635a7000068804008001c908002ab04aa79000c7f512000080813fdb000530801008275f300063080b0081041b001810804608001bb00cd1480a808028130014ac803e93479800520818901000f5483549f5a8402d61ea8c000120800e17462d748002080008905d598801c082f9a50000608038083b6650000d080049222a8001e08000430800359076cbd00381a0d2c0022080818900286880e6,
  0x3dde20006c0828bb900010880b408008832354a0800222b3d401f2080051b01dc98827a0807d53000b9480020a7d40002456eac80052080098914e4f4821e0800e1d042f3881fe08001eb259da480942b9734001a036dc0000c0807991000de8804618de54001e0801e6d0014a080020800f310070fc801008093c7000cfc804a1383f800780800949019da880d20800b7b00b14c808a080032900f28080040801f0d0282d8801e1318a400060852f00020c713f000ca080890b006d5c8182080094f08b8588082038f040152080c685000a9081080808f2d000d6082ec0bb2d8006208017bf0132148018019e5c004e088ec80070033f78007e0803c1f0230c4800608009eb11bd1080143333c800400ca128005a0802ac500081c800c081bb8100164480660812479002b50806608087f700d4ac8054b6b59c013208020690047e8800808021c107a1f88016022b9c000e,
  0x8a744002c0805f11011fec80160800fe900618080980802c23000a30801e08008bf22411c806408010515a554480c6175d4001620933f3d000024800e0801bc5002fe0800607a99c010cd5be7400063046500032add1cc004608001b168c6408056080244d001b34800aa95300002c08009eb006a88802208043c70011c4815e0261f801000800e3b00da2884fa0ff8b4002402a2a4004201ef0800ae0803a13002cfc801608000e5c797a0808008009c70b24e0800c0809d15009808801c0803e2302e830800c58b9480012080e417000e9480240269ac00a80827dbb0009fc815e0827ae100058080be088d6400020807d45000800801c0800647004b48803007d0280044049fa0002e0800bb700453c8056092df0f0000288066080c38300764c804203c3b80048080068500a708802276bc6c000e03f15801140516b0005408011a51b20988018080152b095818801c,
  0x80059556b980807a058e7402ca08443d7000098856e0edc0c000608013430012f080240c55f8008608024fb0029e4801808e78b700004480a208037df02eb58804008082fd00f648801a085764f000064801c1c815c007409303f700001c801c74eb3c00480f45fc00080806db1003d64801208166c10028788004136dd000602b06b0001e062cdc0018080152b02298c8006082b85300016880203cf248002e080069d1b6504823c0800c730202c480e4048af4009a09279f700001880de08026f500357c8038080071f004e34825208020b1036c3882a4215bb0003201d984003008001bb34de0c8006230bc0005801bab0003005ea10003005c310000c083e30b00016880de021b1c008c080025105c2b4806c08005c909955c80342de94c005a08019971571708032083231500004c801cb6261400c80801af302ed9c82a608084050001d882f84937b80042,
  0x805671000dc0807008005a72605e080420800c9d012bac80500800fb500455c80360801ae31dfbd0800608008ad023aa4805e61afe800f008002ef026ec880920807bb3002114800c08041ab004d44805405ecac00600803dc9000b2c80181546ac005408283450002b4800608008e91758a0805a0f11140058080f02b0029ac801e080134901ea808024a7aee800200800029080003b6feac9000419d1f0002c117d78005e2bb774005608020e7021b90805e080089b0082448002080758b005d10803a08004810064d4803263fea8004e1f72b400fa08003778adf6883f20803ee700049c80e80805527002664835c0801e8f0010948006080478900469080163a5264000c09bae40006814440001e08022db007a7c803c0800265005d548056080139d0052a0801e073094008808000ef08001f307cbb500320800e595d2b908090080061f08569080100801115005cd080500800745281db080460800c070014dc806e01d5d80034,
  0x5870a0007239693c002c029f14004c0800d8d004f2c801e080010108003b9021ab10036072264003c702d2c006e01b2f003e8400c8000240819cd3000108801403f730001c04513800560803cc7031fcc80280243e4001a0f9ba800104fd8c800081151f8001608023f30010a48018080005304cbfc80380822dcf000514804826123c0462080a56d0001788126026a740046019f80003809e7b0001233a474001208044d700bf68800a03eb5c005409d26ed00000c800e08002e746135080340803623002d78800c079bf0001ac282dc005e74d480000268ac1c00463dac100012073ecc000207ebd8006aa328ac005a0820a4d0003c0816210f74c03ba08f52f700001881ec08004b103aa708054080909d001458800e06d06c00220800b23008508803e08013ff047e7c80d8080e453001c0c801e,
  0x7eb2800360819f4f00015c807e022ef0002008001d3761150803a023304005c0805215000f8c81cc081e53500012c83ce473ff000060b845c001c0800a810424a48002080051b0cfe688052080b1790002ac802a036a50006207459c002408012c100263c800a3170700066080689901145480264719f800040832ab5000270801a082734300023c8082080010d08003cb00d7b90188097fe0f0000288250081738700022880080801c4f0f809880160800c250809dc806641af60003c094e70f00001880740815ee9000140803a080574701709481640801273001de483ba084a7890001108024080ac6300cdd8802802fb08001a08240d9000154800a592770001236189c0014061edc0042731ce00024081ae9d000208807c08004e1012720802c027058000a02b34400a46f8c240426082ddf90001a0803008020330013c08028081132700015080060809cf1001974800622bdc8009c,
  0xac43c00018026470001608012b301d844802a080224f009810805a0a55dd300000c8002ad726800420803cf1000dac80d20eb910037c94fab800141c8410001008cf419000030801808017e91b80408084821bc8001422f4b0001c0803ea100a90880020813b6d00086c803c87a1ec0042023c08005808086170082388006d202ac004a01fad80006238aec002e08003d701c020802a0cf5dc005001b4fc001608005ad057480801e0800bc30dc59c804a080061700d3108018087c91300008085fa9749a40070080306700399c8060019b54007208003c706f9d880147c906000460807019012594808a080036d005c4080200395000076019944009e4446e800ac080057700f1808020080283100acc080c4273af8000c43c2600008166cf00004080008ba03068805601e104005452285c002e07b1380120,
  0x4321d4004e0801b4100c3a880140fe750005808001012eed20801258cdf4006808bc413000034802a22b5a8003a08023dd05888480c6080019100ead8801e02c934002ac848b800023e486c008a33c79000ee08002b30ec4b48134080d0bd00187c8024561a840030080036d14dba480527cfaa000ea03a89c004a08007730024e8800c1179e00012080038b54809c805a08021d70401a8804c0422d000aa0801c4500557c80a04aeefc019a080032b0086f8802211e674006c0820a41000e4c802a8316d800020803fdd007b4c808a0800b9305c36080960803ca7041c8c80640801543059ae4800208006c502a608804e08001f301fb3481a4482bcc0088176784001808014a118105c807e080900d00c5b880500516b800cac5f6ac013a177ee002e0521ca000b4080078b05d40880480800edb02404880380805383019798802868b8180074,
  0x8119230006e4801e0801ee30592508002080274d0ae84480720e30d800303013d801600800c6d003fa8804a0800481018aac80242edb4c004e077170002a0801025369db480060a61300108080034700a66080060802f4b00067c815c107d8c00340801b31008f34804a08022670fd5e0803a0807b9b000d1480120810073000168803608d05bf000024804201dbc8019240ea1401aa01a460007e7bc4d4001211f400006c08377c300007881eeba739c03060802755026e408034080009d080028105af79003e08030df027b9c8006a9d0f0001808000ad060da0801e136c3c004e033838000a080008308000bf02e4dd002a08000e50296a0809808001010fc6b080ae0e32b4006608027350007a880a04887a8001208097b7005bec802c08054c501004c8214031b9c01ac081f9f90008b48016a5d0e00036235164001e0800107080036d05989900c208003f5038e4c80100232140060,
  0x80015bb12488801e081aff50001fc801801a9cc006008001f7080029301c4a502526953a8002408011c500ef808022080180700239480245db09400720824c4f000150801804e5a000c60800191163e24802008003cb07cef480820ca29000620a337c00820803cc700bfb8805c0800ae7003290835e0802e6f0025a48150bef62c000c0a6d31300000c8030080092335e8b4801e08155290016808014c1923800e40803653001ab080880fa68000745ee0e800480800f2908b64880280801021058b78826427ced000260bf35c0066080166f002858804208018671d6a14800a080078d0021c0800e083b9d10000d4803c0800b15028fcc800a0fa9f8001a08326b700008c800a0b73900008086997f000040800c08005c9050cf880365232c40018adb2440078082ba45000544804608000c1080029502301104700f99b0002ec8652c0026080214f0053f8809a0805b3d0028ec80120753f00012,
  0x8015c50620d8802a7e44b400dc180000b4e2ea480620fd618000a08005a700912c80260800ce5005c08801208005031f586c80660800e6b08e6488066a4869c00a0046ac4003037215c02940805507000f3c807a08122270001c080060567c4003c08075250093dc801e16a480003c08017e9000a1880480802c0f01b968809a080286100a284805008000c776a89c8102295be0016608010b10484a482ba0801bd90139a0800636737c001005c6ac0068080b795001fb4807c08003cb01f6d480420800a31004818803008000610b2788802a080007f08001a534c8b500ba08011f5178a408020388b80000c0806079001828800ac9321c005a0807159000720803c0806b75004de8805a08000a311eb0c8044087e25d00001c802e464a9000060800f67013c748068080033d0602e480040800f95002fdc808a080129707e6a882a8085a73300002880caa4451c012e063de80022081739b0001d481b80800e5d00133c8006,
  0x80ab07000ad4801e080033d21e820801e08bdf400b408000471302b48020080092f099ca4806c12dc1c002a095e49b000010801c0493f80024082bc7f0000908038080009d6fe720800a96b994003c080006502a00c80140638fc02f80d94c4002602bdf002bc025578023a27780c01820805083004580803c1f30480048052a0800280800da3011aa880326a42e4000aab7890008a08000ad016af4802c0844b4b0001dc805808004cf80307c806e3a982800280802acd0423d88020080599900f9c8801c080040f4fba50801e0800bcb6f6ef4805c01b8e400841cbf04000498ab04007a080314500296880164eca2c00d20405a8000c3a041001042820e8022609954c057c269f64016e0c4ed8001a080f44b0002bc8028080143320010c801203ccc0000c6410b8000c0801ec50c8d908002080052701eac48012,
  0x800af102fa288022165bdc00440bbb5c001c0ac5fc004204a9a0005496523800320800851037534804c06bfc400141e1814005e08166e10001f8802c03e780000a27444c006608007091d4d2081da08006f1c89dcc848c084e1b7000324822208009550416d080481800003080004fb9a001005c212bd800a0080175d008d78800c080067f02bf50800e08008f964261c801e08001f301a30880160800e17006edc80443802e4006608005bf113b18800408002690800529005bb100080800617007c00801201ef64001e0805149000820803a0802e3f05843480060888f510000608032080082700ed2c808a81fa5802a60c5a1c01c2c5fa080390080993b000b9880880956e800480800f0d014208805408580a3000030808c02648800be0808ef7000fe4803208012230013e8800408000f103b070804808007f703eee08018080002909b310803801d74000340801cb70114a88008080015100d6d88016,
  0x80006773844480260801871067a0080401486800606087d29f000024822e080103f0bbb788048064ab800141b1360007e0801343208b7c801c1a874c003608008bd00c0c08014a6fac800420865ed50001c48006080046357bba8801e083cbc00065baa400036080023b106f048024080010f08001f700e36d006405c454005a026070007808019ed0032a08014082706d000a288054272e10002808154510031808006060edc000c08098c9001a94801410bd24004c0800a85025a648038189de40036080043f0fc4c0803c01db58003c3a4b3008860800455010c5c8012044820000608058f100147c800806fdf400660810673000868802e0800107182e1480807f02dc009c081215d000ae480060801dd70101f8801202a55c000a0800bfb0eb7a0803c08025b100367880200812e050025a8805203012c000c080326f000c24805401f704003c8690f40032,
  0x800a93004a5480a6333cd805000802a0100852880040a821000789f4e00003808001a315325080540e83e800840800059080009702f9e101b008000bf24d480800c0801ff30fff8880a6080044f02a8dc803008034ff06d58480321541d800661606ac001c080044301bad48006080058100c948806204099c00160807a11007c98800806b6f80058026d180012081d9650016d48018080bc330004d48012080006503c96080fc0801e490086e88014087b337000100829a08033f10022fc852e080085d1465d0802e08000e9013d1c805c080044524f314803c08129e300175480de0805975000478802460cb60001608238c3000894801e370e1800060800d8703714c80020800d55002f08803c080109d0181f0807c0e4a08008a29bf5c009c080210d0f8dfc801839ebec00741d9a740040083823300026480240809fc700018c802c0800959001894802a234d60004608003974b29648018080146f02697c800c,
  0x126510002c0884455000038801c3848a0001e080029500a2b4803c0aac640024252f3c001497b5d4000c24eec4000a0719d000aa14d3a40064080328d003e1c814c080003b3c2b9c8076080003b1b5fd080c842dba000ac082c8750004988062081a64b0003d480362cce480012519f5c0078bac36400c40843ab100009c81ee7364e0001c080033bd9db68802a08002bd10e7a4809208002570114d0836c0800101080017f018599010c0806d93012f00805c14f5a8002208009d90310a48020119d74002a0f9490002a92f0e4002ea8d2c000200800ef9003b8080281054b000b00882b0000a08018350d0a7c806014252400440800e8f338e7c801c0d5f0c004410b73400ae083bbf100054880ac080001708003f509cc01015c080007f0800b88006933e640014792bd40052100002b19d07080c81de8e0001c080024102ea588032,
  0x2f44200416080637700478c80040f16ec006608010e701b66080120cbe2c007a08cc5f3000038801008064c1000ca88002019acc0034c4b1bc000e3131e0000c080ddf5000ed8801609b0940008080446f000c94800a0c08280032a7cf240046080098916a238801e080008314823c806208014e7098db8803608004cf0870f48078080975d000bd4858008076df00a71c81683acc4401b208201e9000248805ea460f40074457ea40064081d3db000bdc80140855aa100016480960256a8005806f0a800200cb6c8000408006a31a0d00801808001df360b10803008001b1323d9080540800a6301ae38802602cf84004e0698200004080002f080006d0974e9001a0800e2151106c80120800dc9003880800c0802b3f0121d8803c08007bb101cb0808408241a90000f8806665fdac001c02a4ec01e61702980380081454900245880f671f44400b40806c9b0005b4800a,
  0x8000970532c4816002901c0038b2003400040409140012437910002008078d30027d0803008001a30a99f08166081f9fd000ec480260800097040838800410935000120801e8900182480a20425e8018608b69390000248288ab0dec000e033530005408127fd001d18800408210190009c0805601a1ac0022219bd0000808014210efec0805208082bd0061d48024298aac000e08a094f00006880d801f2080336b74a6c0126081439f000850800a081993900048c8014404044000a08047050274808006080028302b9bc804e080de61000af880ba080033d015f3c80740e1514007611c9d000140800139660e48800a01f50c000208030710007d0801808152a10003e08010069000003e0802ed30077d480b408009fd01a47c84b60806d4f00059080527074fc001808383a500005480925e3d78005e092faa3000024800e01cb200016082ecc900021c802a,
  0x800dd30bd130800c98dd7800821ddd440030080035f48c084801e01ac8800440862c33000050802811c880000208035a101e47c802a080e6b7000128804601c464005a4eac08005664b64400901d048c0042080022d4715f8800c08153e5002980802a0800ef90013848024080024b013aec850e09025800540804d59007ce083b0080074b0223408012080006708004490708dd00546693bc00420800b9300e510800a20e0a4001208010bb025068804a1974ac003c0851d4500002c803a08005ab003408801201a21400ae08101bd000198802a08005bf129a8c80382156ec000a08059ed003a20801e080480100b2d480260801105002ea8806402dbd000480800065044e80800e081b0a100016c8018a54ebc00429cf410001808000a308002e706358100180f5f3000d808045d900742081bc080085d01b2a880fa08000c702f22c801a0afc0000e80800cb3004dd0816a25bfc40258,
  0x80015b01e984804e87c5100272087a5c7000044802831abd4003e08000c7080051502c7e10018db91f00046098fdc004a01d77000060f0db40004080048b084dbc807e0807a0f000c00804e081dcb900045c8056080149f002ac880220800133080043f00dd9503d40800bb9099ab481201d7dc401980b15140028027fb4003e08005fb8d86f08064080011b3c9b28801809e103d000018800e080ddab00196c800a080489702b69880fc0800827003ed08012035a24004208027b9020cb880320801607003fdc802e0800469007c3880080802285006c38800c08014bd1f14e0807001cb0000a80817639001770803208477e9000064800a042d38007808006a301240880665e89fc00f00863be900009c801407879c002a0813451000160805adaa1dc00f453e50c0474c4bec4016a08006411245f881540800259d95c60805c082f77f0000e8803c08025b1004430806004e490003608021af003014805a,
  0x463ac00280aa94c002c0f66ec001c186bac002a08020890059a08014080f2bd0018688030683168002a3c991400100806d6101197c805a0801e0b00159081263aa85c00ae89c1d8000e080259302a82c801c044124006c08009c716286483a27146a80438085511b000198805002bad80024080f25f00218080420800d011a101c80180805803000d1c8036080025fb90120802a07d8ac003c080959f005f3c8030026aec00480acdb4003001a8dc0052025da00026087425100004c800411316c0012038838000808000df0563a880463e1564004a83eee8006034a5780048080003b086858805e08002510f257480060805c1d006720806608081310003cc8020080da7b0011d4808208035d50037b0801a037834003c083deef000064803642a0d800240800aab203690808203159c01b20801241032b2880dc8b7f1000d2,
  0x80158f1130e0801c67c1880030080143b38f38880544e8be0004e4b6b7c000c83c7e400ce23c9900046083f87100003c8020045634000a556e90003008057d10004b080360801ca501cd4c8168080036d0091748266040568002221cf6c0008305d0401ba2f5ec0028a080af3300014c80340826c8100039c800e5b0b98003c0bb690000a60deb400d825e90c00e4033eac00120276000014080227501e2a88030081444f001328800608074ab00754c805a080c1790005f880100805bf300c918801208009eb02fc04800c0816a950001a4806c1c8e94001408435b900037c84aa019ec8025008031390011288288ba784800200882a5d00015880180801f7b0311f8801e9497d40052230e38001245210c000c080068301ee4c800e45d070003a04e2940038546df400c050c29c003a08086b30003188002,
  0x8d07ef00001480220814053000120805650bd74037e1a4e0804a20ec25c005aadca00001421fb38001e02a7c4008e08002a100d380802008008ad2a9dc080360de46c00240800617004b1c807e281f90001c15ed18000e5fd25c000602bbd0001008000c573cb9080181b6720004a0e20ac002808172810003cc8006080068300b550802a080221b04437c802608003d700a27080040800c89003ac88008092beab000028801608045130018fc803819c474005208aa55b000078801851d488004e2a1404003e0800191008d7080760800cf102642480921a3de001aa52056404200802fd101c8f4803408102fd0001748002081f5850000e0804c3ebea800663b244c01fa01f58801c80804bbf02bfd8804008001c100fb588002390ea4000a08003cb09bbe080120b703c000208425030002a88018080083f69b2b880a608006f70731f4800e,
  0x1dab780036088934028e52735000220530dc002005791c001cc8306400240739a4000202b4080040080049d0675a8805ad70c3400b00800107190064808e0bc26800247906500006080136901ce9c8036100010110e7c880ba01c1dc00fe0efe7800528183640036049ba8000e08015110c575c806a0929d1f000018801a0800e5d1e53848016397ea80012080011b09ae848266080f8ef001bc8821a054bc402ba050f500028080000d080010f1b6c01001201bf0c0024080044909d704804a080246b000b0080728fb94c005a0839ce50002c88016070464012c12d10400120240c0001a08080db007c94805a0801a11006b9880960820a5b00007480340800a7f0365c480cc433ac40024080976f0001a4800e17eef8001c0801241000e70801a524dbc000639299000400802f810025b0803cd507f8007a,
  0x80e5cf00033881d20803745003e94801e080001d07bc78803e0226f400c63aec100058b80680008c0800e570011d8800408001a501a160807a0800ec35b951c833c02eb74003008072a300ab04801606fb28005602e1140004080fd7b0000e48038367f6c001008018d905100c80ae294228002408006a102a180801209a116300000c80060cfed000360f37d400960800265007c988062080008302563480e463a924003ca07cb400b806e40c005c080025f39abc4801209d228026e0800b7b00159c82f604462000461c88f40006081a4e3000978801808008510083e8800c03204000443d8f580010a51b78002a1b83ac009e044d38000a0800b6f023844802a080010701536080b408017b30129a88104080022d023ff082820308bc001cb0df24000c12eb740002023a9800b20813f87000114803e26c9180060,
  0x20b7e80114448290002008017770041f080780802e1f084f808012317a640010080059507863c8036081dae3000150801a3e5cdc00040b772c0020080fbf3000244802808002e30182f48032080013d1956e08040080222100696081040803341001618802ea77ccc00a408007b501b05c8010080bfcf002364804808002b3012474805c080e25b0037fc82f29c3258005611758c019e080085f175640845a08115250017f48060080121d0012cc809c07d3dc00060808df50038b88018080004f0332b8801ab9e9fc000a082b9090002d0800808010f31bd40080180808fad000850801c0802f29062a488020c5a2980078336fe80064080010f106fe0801e01d61c009808a8ec003c11fb040114080008914e72c80c0080009d08007cd018e5502141f1ba4003c0800265016014803870617400120de4a00010080d369000e40805a4d256c00720a8f1802c608004a9016f848042,
  0x8001b71156d4800e734f1800102fd258004808c221900001880660800ac19dbc248042361488001e080b9dd007a1c803e08015d72a68f0802aad971c003c32b3340004080055103954c801408014b100198480820803bb9000930845608008f900e3f4854c028914004e0871857000030802a0802b27085ddc801401d6cc0028080b74700708c801208005cf002b808032080024b07de6480a875dc1c001208011d1001fd880364c55ec000670dbd000228483940008080028d55535c80540800a7f005804803c04be8c001c080067f08009070027fd0042080069d01e900801818b7f0001a02618c0022081acb70008b8806244492c0112264db001640800313020c38802a682ae4000a080298708d240805608003b305992c80d2108e5004a80497a0018808023ef089b10800a0809af700027c802608005d1003a70802808009f70673e0801409eb88001c08004c700d6808054,
  0x388180352163e54000e177818028c6dc950002a080044509a8cc803e08028490b330080880881d0000e02f1c401080833ffb00007480340800da309a5248062080011b5c7db8800c08030550110808030080307900c0e08042397afc0022080b5ed000c188038b9f4f8000a080058f00672c803808006df5dca64800c0800d4f067fb4801207037800be496e0c00860292a000240818307000e38804814b688001e02502400b2080001d08001a30d44190026038c9c001e08116a50005608010080085d1c4280801208001eb689f1c80de105c6000260ca8e65000004801c07dc94002a080016f00fa988066081228f0000e4804402b6dc01241f3494010a08d5180366ba8894026a04824800fc080001d23668080480800eb7003710807e0c28c400163226980072085257d00005480060809da5000438801808075eb0004f8803c0434d00006,
  0xbe80db000004807e3f7048001c08029a10065d080120a89e400963188a0000c72ee68000808002bd00f7a8800a96e7cc006e0be4d80022c9e52c0078ace18c0090080215b00618c81260800b1b0456a880600fb8c8001e045714002a676998002c08064f10004008018b239900048080077925c2408016080141b03156c82965173e803e4080018533d7e0800a080a295000bf4800e0769900030080139f03de7080f60bfe6c0028080428901a51480183e514c003c0800aed79193480d4c2d73c002e0812763000258803602e29c000e080014b00b8a0800a080a55300123c804a081b6850002d88150080a380090028808000c08022e50006a0806413b3d800061c62cc00026e51d8002e653f34003659be00000c0325f800540800d790acd408186087a26100008480a217d270008608001c156bb64801e,
  0x80411103cc788060080028131bb5880260be7d400160502500038080149f1897a0801c080158304b2e880204f08f8000c025d90000a08001853346ec800807060c001608069c5000540800202b41400e4080056528159c80280c9d5c006210cde0003411770800e605aa0c05108ea6e4011a08000c101718882880a7cc8000424fb400012026dcc001e031ce00036080049d0079bc804a080692f001de08016080371b00533480780816789000dd480123f1fe0004258b51c001a0800fa7001bf88034080065b08148080200257c00078081afed000350801c0997f8000c0639000032080b88500715480281c017c002408001c101944c80862e45480042080060769a03c8028a54a4c001e1c1bc800ea08007f7004e5481dc03dc840252d4b8f8005e0aed5c001408057d1000934805208004d5005af08026,
  0x80737f002ae0803c95be58000c065630007294fc5400300806b89001dd480240800d3f001a9c800c14b784000a0800029080010f495f49005a2a72cc00320800d4f03e800800c08098fb00198880fc921310005a0830c110006d4800a69be08001295c154007e02cd7801c402ff800430244f200416351154001003faec004e08003010265688012080006708001cd05feed002c06463c002808015670088bc800608006f735dae08002080446500142480060829a53000530803c080815f0024f8800a08001b70120cc804a080844f000850804c37bd9800680bd338000616ab240024082fbb700043c801e172778005a0844ba500004c80280806d73003d148042030cf0000c0800a67002ef8803e08c533500002c80e204c8d80078080011b025f0888e20801229009264801436b9b40006080063dd5a430801808009850bd1c080180259300034329e980030,
  0x874fc000c30389c011a12f67000880a35000002080004f3be4bc803a080269f001d2880020804b1f00ee0c802a0b31b002ec0d82e801f808b9f0b000018801e20e56c004408085a300082c804206a8e0003c080251900257880cc07aab0004e710174001c06c864000204427800220800fb5000e94806e9377f8001e4a58f40012080a3d500b45880300809acf000208800c3ebf40006008000f1024c80806616b214001c0800d1339f4ec802c4c0e44000608006f706d4d88004689af000620800013ab7c64800c1bdcb40082080675b023010806e0cfe6c00760823f1d000168827034a56803d802d0a801500803df300283880f00803e2300f1c8810e5cf76c003877b564001628602000020685fc0018080031d0062a480481a7f34005e0804e5300222080140807b8b00fcb8806a08033ad03b9348062,
  0x80033b013bac808208010793c9108805c0344b0003008004a926a71080420d4644002a0ad728004e080146b0181fc80360800aed002c90801208bfc40070086600100008481740800d2b20c30481b20802635005c60803c0801db7171a58803c080b4bf0002f080420f97dc001e100009525879080460800a3919cd4c809c14625c001e2d33900012330bf40002080008b0635d8801c744db000602955f0009208025bd04351c83a0bec80c0020080056505c13480120800257015ea8802a080b8390078dc80b8080394d012c9c80ce0800ddb0a0168802ab054fc0010080006508003f102aa2d004a04d660007008012d1083d00800e089444007c0822b97000144800220d9f8002808012b5004278802c02e1c0016c4d89c8000c080110b0116d080740803a31005b18807c080368f06baf080600814629000a5081860735b4009036ea6c0080080328d000b1480a202f5c00072,
  0x1d2fcc01720800b89002e6882c608381a700006480160421e0000208037450202dc808a0c506800646597c0001201d7cc008a0801f4901a1d8800c080033d8ca69080080828c790001a0800a164ebc001819662c003252ceb8004c4c1ca002181b895002340800db7051e988006082b8370000d4801c019bfc00420f0cc0002a08067850006cc805478938400140b2f2400220803611002b38803e080120d0661ac80940817e5b0004148002342d30005802ac00000e339f7c000a0d815000f6092dfc00609d9ee400320803c0d005fc080c673ed0c01360795a801ec1061d0024c5d010801922d282c011408013df01fc5c81d4080406d05277c802001a0a4002208021590523e0800e0800125025dec803c0800851001d14800a0803c35004fc88020080026901ede8800405b530000e09a07c0054,
  0x80e9a1002898801e08001bb9a425c80304fca7c002c17addc002e0800c41007788811c97f210002e19fd340032097f90037208054a900144480d01d9bec02060917c0000c0476f8007c9e4570001e19479c002c080037102790480280800f3106ef7c800208030d70004d88004089dc0010203c714002a0673f8008a080004f762c3c801208002d701ec3080c60285e4011c4e95d4001c3a9f440014080c941001144803c0a193c009a08269f900072081d008024dd00124080ae2e1c3c009c3c46e4004608254e9000060802c101c18002a080080f02abb4801c080783d0058ec802a080006186c268804208009d9250cec80180428ac001a08000df08003cb031101001608026c30063cc801247031000c808c2c0f0000a08102080b4950006d48330137a44001003000c00783b16540036471cc0010a0830ebd0005148078,
  0x21278000a0804bdd005244805a080004308ca00800c08005fb1e45a8801ac06dfc003c01d4f400de25aa8000c6430c8402080226bc000c3d84d4004e085290004808000671d42a080201aeea000780801a1100097081e0080d4330004d08012654d3400640e8fbc003c1d61cc00b604a96001fc08018e5251b388012026bbc006008033a1005b14801a05fd70006c053e18005e0809a550004a48012339e88004e08136130000cc800601cd7000e07b78b0005a080a0390004048010080341b004824807e08024fb001c20827008028670a6500808a387684016412ebc4000c2d42a4002208021b3002b38805a080eec900051c8032b0b0100150080a5970004108004080dbaf0006d880300800989a23408801e03e514002608060cd012520805a3e97d402702adbbc001c080378d05a80480069484f80018,
  0x80006b08001bb058d710030089fa390000f0806225c8a400840c0a6c008a26fff0019e080067f01718c8094080011b0118148260328a8c00720847d4f0000588012082004700026c80340449340066a5b070001416a7080184474720023608085fd0098a480060822a5d0000688064b8ef6000320801d7100523c801c373cbc002ad07e5000320800d690a351480f40800d8b037584803c0929b8100000c802a08027af001158804e07c4dc001a08006a3003148802e9b1a2c003c080469d0021fc80180800761064e6c8024090aec00e00d0454000608054490216b0801208214cd000094808808051970059dc82c0080033757509c806a2108e80008b9c0d80012080007f1b7d44800c08066c501612c80460800b0301e45082fa08033eb022dc48350080017b172094804c080005308001750307bd00200a285f9000014805427b9840010080019108002f9009ccd0032080051100e588801612b3040062,
  0x30410c01ba080013d0b18e8842603ee74000601c110000203e824001c080c7ff00594c8044ae496400220802ae3038418805a080bd170047ac8008080064719049c803c23f474002a043868002e037ac4000c080ab0d00021c800820f4d400ca1e7da0004e081c8710005c480660272b800c80800e591ffd38802808186d1000168801e1c78d400080800a1f01dc9c801e08077410011f08022036954003e387b90008a0b1d0c0102041438037e08000fb095a1c828863f3ec006008c084005e08020c5009810805c08002f508003f50091d90088080993d002b988048080429d0003a8800c08690d10000c0808a174324000c02de34005445f684023c080f0cb00274c80040807489002ba48012042348000c080289f013ad0802c2b94f8002a02f65c00a00801f0f007404807208037750395a08092080016f01f8ec80dc0812f2b0001a4802a,
  0x804333024bfc80242598a400040800577179a0c800802a1840040080230903bd0c814a6491d000060800d85086c7c802c01b91c00280800aed002f7c8014080259300077c826a0e7020002808030bf06783080060807e6b015c6c805cbcb7cc001650d42000b6081140b0004e4801c080003d398f04803c58e384004206354000243504180032080e3510022ac8022080014b395370813a024b2400c408016ed001494828401d1c4016ed6279000229ed7ec0024080457d02fc34800c0800e35001c5c807208010b1004638803c0818aa3000090801808034910039c080061578b4003008002cf080037302abc50030080058f025ecc8086118768008264c7ac0176b48308009008453470002c8813208003550b0404805ed945980024025410001a049064001238ad58017808004c10091f8810a080913d00836c803a08002f905c2e0803008049e50029408032,
  0xf6f580004c1af4000260801639004e5c807c08059ed0011dc802c66dfac005a08007c90048b0800a080065b011e7480c2080194900dd48803c0677e0002ea27f14000608028ed004578807208000d3036294807a097ae00174080044fc84488800657ea8c0318082245d00017c805e08002f50270c080a4080f3d10029d8804c080721900b3a080a80800119013b908060080370303027080660800029635e5c815c28fa1c00c201a278007008008ef8e74788042080002b080002f2714c5007a08006a10b84f08016080090500303c80720800043080075103b761001a589934001c1166f40002a2a93000580802d7103a44080120800e9500558c806667a6d0003e40d764012c05473c005a08083cb0047d880e2080116301962c801413d8dc00120455f806360a12c4002220c568004e0801b6500bacc800e307f900004047d180042039edc001804a3640068,
  0x12d5a4000c0be1b4012a08000650fdd4080da08014e335b9cc81060801e2b02c100840e0881e4100009c82523d0440004408037490006b8803a08000c121d5fc800619a628001e029454001e08002b30207c0802c081a7fd00144880161e76d4001e0800d8d6bb20080120c62340038140efc00cc2cbffc002a02fa80001e037a1400ae04e4d800c4394fe0001e17334c002608047c3003e188078a1f9d8004205a004008a080e0b90029b080fc080011b01ad98801c088d503000060807a0800ce3036ae4803018e16402ec080010101c3a48020087b6d7000034803a08006491dfc40805c080010d08005cb0263a904180800e750039a8803008159e3001f98806608020ed15d86c800c03a794001a0802e370066e080165ae2a4001408004cd01c19c803c0801471003f5c803408a74f1000024806219a70800400802303093ac880d80800fe912cac8806e08001250ab11c808a,
  0x3125b8002a0800d81027bac8026080028d03fea88004041430001a08007c9004eac800c6dc36c01b407488c000c2ffb5c002005a25c000a102a50002a083d63300024c804a039f88002a60ac34006c0803ebf0438bc806664bd10000c1cc3d800280801459000b28802a0801f9100843c8026080766f0019b880480805189001288800408000e5397ef0800c08082b10003488002080262704ab0c804602f4780050cb83a800760800aab00c51c801408355400b20801ad50413d0803c3a291804940833439000050813e8cc2b401440800067091f94806019bc2c00100805aa10039cc801e080026b9fdc5080063da2d4003e3701d8008e21108c0060056e8c000c0875b35000114805c083a4c0012080c3d30006c8800c080047fc4d7808076084e4af00036c800208033250278b080040800445005bf880ba7502dc005a080ded7000420801a,
  0xb851802cc0800d0f35e4e081b026ba00024c080f4a3000b6881f20d5c4c002234e9c0004e086484f00021c8086080628301442880121a06540082080018d08003a9009c310042753e1c005a08014bd003b288050638548005453597000520815b2300018c80060800fef003fc080440801b411be7b8800a12bcc4000605dfd801620801d7d007b6c80b00800407039e84818acdc0e002480926f000a244f3bc005aba311801e008018070da8d8808a08013490038fc80100d386c0002080006508002870316a1000a085a5c90001a4802a02a3480042081165d00087c804a080424303376080580f57300008091c600022081191b00033c80420807dad001458800e0281ec002a2a9b18001c08038ff00111080307a98b0006e085ec8700024480b437c4a4032e09097c9000030802c08032b703b228808804969800720676d40158080127d001f9483be,
  0x80303b0509d88036080015b036314805401c7a400041d420400060800287069e40800e081581d0011ec804e3bea980016035424003008000c7213b1c809855e0bc00340805c0900135c8018019f5c003e082a02f000898801ebe641400180802ec105508481b408080db009eac8008078a84000603c098000a038eec0008914464006c6bf9a402b6043f200276080cca700042c82f40800337005dfc8102080274d001fc8806008414e50000a88026081a4c10002ec802a100858003c08013870d7390801008003010310b080620274c400364108a00012315a9c0054d4d7cc004208001b10315b08048a4e300002a0a888400123bd398001c080017508002b3039b71004419e6680034080062b1ca8e0806608cc31900006c8002080026900b870807e080028100af64807008553ab0002c480a807f6d4000808003dfbe59f4800c0815ba10001f48022,
  0x8de09100005c804c085639b00012c8002085daa300007080100801d63000810800c080058f00c1988002086907100004c80123f4990001c10fa2800186cc5e80008080146f0354f880640893bbd0000f0800c15e59800260217dc0036aa224000d831a290006408079ab00160880a208025d9028b0c813e2f50f80002086548900025c80c62a80c803f40800d3f81549080ce0461b401aa19cf60001c08e158f00001880060800cc75769b4800602097000180eade000322242e4008208008232ca04880020800e7d06c21480580835fa50006fc80860806b75000458808a6bcccc007c7f77b400446adf84001608097b7000cd88050103568003c0cb4a00040080008b08002a504cf21003613c9a4001a0824b4700008080b80bfd3000ba6aba8c04800803d9700047481f2080c6a1002fe88344af26b000062b6f4c000c729c2c0012,
  0x7dee4001059e0d4001408042b501a1948064080006b080015106f4150002083dc99000518802808035d5000b288014080064103d460800a081495900048c802008863450000bc806a01a748002008001cd815f98804837abd807cc080bb2d000690824c039df800180fd3c8000608021e901e234804a081c9750004488030080337f011d2880040802fdb089ac0801205a1d4000645a77000662edd6c00020800f29001fc08024b4bcf80090142ee8001008b11e7000048801a13330c0010083b543000564806e054a8800040801e07002e808032080111500648480120800ddb09aa18801e0d5c040030084388f0001548082049ea800620814b40064080538101d9c482de0800fb5009f5085b21000097678b6c804008403610000cc804208006531d37d8802a0800df3154944808c01d1ec004e92126000663d6eec003a1fd2e000120842ef300015c800c0800acf1326e4802c,
  0x801e130dc97880160814ccf0017ac80bc0ac53400349e49cc00363d86900006084521700003c80480800c5b006d2c826006c8a4026e36a72801d61476ec004c1f0a94002402a2dc000e1316b0003608786c0012080008b11abc0801c653568000c10000115a40b0805c40388800f603d64c006608071fb000500810c080067f526a5881766eaa54000a0800fa1006768801a08136c9003904803408003710d33ec800e0800f7f00d0d080120216dc00340c273c00420800b99016620802a08059bd00267c802408729bf0000e480020800ed5011f80806608008cb029d2c8046111cd806d40800049040880810608e644f00006c801e382ab800a83a65d800080800083046bf88006085f8b70001ac8010080003d0be9ec80260ca9a00010080030101c740803cc10a280042051e64007208105190007e0804a0c8c14011408001b101e194803c,
  0x801d8703b18880900800de700684880a80afc5800460800a7f0d4db48122307bb80214080172300396082280800427005670827008052eb000f9080d2b6d2ac00020800409a2f4b8811a0803401001834801010ebc40056066848006c08100b1000e90802e0801b8302388c803c0806cc7003bac803873bf4c000a08006cd138c4880bc0800e2f0e23a0800608228ef000224802208033a10016b08008080055105a28080280801d9901527080f20f23a4000c0ba3589000004801803f4b400040872f2f00018c80602af2f400b6810830010e389e9c017a080004f1be84082f2080e6290035c481b80802615000f5c80ba0a1ea8005a03496401620801af3025780802e0800cf10cd584800c081abeb000384800e081070f0004f08004150258000c08004e18dd65080120815ae10022d48038a6cea401e60338b0003a0802ff90096e48018370c5c000c10f8e4005a065d00002c,
  0x828aa700078c80020806fcd008518804e02900c001089d9fc002a08064430035e8803c0800e5908c370800208009f70321dc8010080245f0270fc807e081780d001a10805a08711c7000084801203c318000808001e70179f8804608013eb002544803c08039bb00083480c23397c000781d159000941d3358006e080268f0176fc801006f2c4001e080287500a470802c0804963000c68805206ac1400560803feb000fc8804608010f100a794805463a2fc00da080306700fa60802e1461fc019208019cf1301a080d4028588025e040994031c08045f7037044800e08100070003588162169024000608062ad001d98800c0e3bc0008408000fb0211b8801008020ff0008588024080042d054a50805a08082f100068480ce081ed85001180801e398b54000c083b4ef000214800a09425910000188014080008b036cb08082080005917547c802408087350051b48018080015d0ff1d480480866a73000084800e,
  0x80040f004290800e072e140094244494001208017f300160880620528bc00d208004cf007b4080f6080215b03d97c83a6080154901a89882de0801e710bed9c812010447400340827bbd00006c803245bfc0001c0800d87011f5880a20800a610060848084080467f008c4c80060803e87000870801824498000080802a1d007930803c08018c701c76880a6080006b15e2d4809008015250031bc802001af5c006a0801b470025f880260801f5104b5a4802211d6a8003010c638001e080b663001554806e01a810007203fefc007e080141b2a8ff080a80801e8901a5c0800c0802795002198806401cb60006c085986f0002b8801473efe0000c2472c8002214a36c0030025ee4007e0814d710005b8800e0800f5b010c64801e01a39000a8080015b0b360085e8379930015c08022870143988028080a7d7000ca88014080021d080071300d7010028080079d00cb70800c08025b10229c8801e,
  0x8001b7734ac0808a080015b1bc1ec808008002e3053fd4816608044bf0085e087ac0807d1b0134c88010080008b08000a70b4ee900380803055002428800a0acd94001a444850005a080af6d00a29480040804be500ab3c805008120830002d4803608172b70008788016081f7e900092480620804d33007838802a080250710f5f48016080cc890008b8800c18df20000e0803bb90013f4800a080082700f810806808001bb038de0806c08000bf5b9898801c080009508002e701929100242dee68001208007ed7df5d48006080134f0080b880200804d830003e8801c02aae000180800eb92deaf0803c080096b0111d880f01a6988059408000fb080026b0fe791037808001df080033703b1c1001408005511cf028805416c0d00016081037f00444c800822afb4000601ac680010182b98002601f5ac000a0800fef007ae8800c08202390007b0801808000df080015b2f6be1003203ef3c0004080025100cffc8026080019100bf6880180ba53800d86d508800dc,
  0x80028101fac4803e029b180004043ec0000e0802149002894802ab3b63000303519b0007636036c002c080078d005fec800a0800047080012505ebd9001e0802add02f15480444597f400420802dc704651080280803199019200803e067714000a08003a1016e9080360827ae100050480080802e01000b84802a0805e2b00026080643e5c9800380805567000c0880480800d79020b18802808a46750000a88092091db401a808001af0c07d4843e080fb750010f88290960728001208113db00023c80120800119032230805808006fb126a80807a0811cdb00305c800a0829a29000708805a08005bf4cc3a480683a80140030171ecc00240875db700018480340800d550356c4801e143598000208001df01ea34802a0618700018644260005a0801c730145cc801801c184004e542360003a080485b024b34801e080059502a690802008034f101e190801e02d0dc005475d0340046,
  0x1ef3d800180800125038238809646626c000c08080cb00492c808013627c000c080056501253c80061ef6e0002808060e9000e1080180800f590673208018ca1df00014080975d0043d880cc091f1050000108010466a70015e0579bc068a9cbec0001c0800a7b056658802a08242e100009c80240795840018171e4c001e08000b508003b302e381001a5f1ee4000a101298002429a03000ae051e7c00140c669f1000004802e0802a13000b708018080078d141f60800c080006d93c768805006bdc800f40800bdd0017408008080038f006b50801608004a900680480140808ca70010ac80286e5a1c007831f38c0054080043f00a344801e4ab908001a13cfac0006080133702e56880180800971006778804c270e70006872e920010c078df8020a0492cc044a0818805000420818e021fd400e8081cb9b0002c4800206be700076,
  0x8000650601988074060f700022399ad4003803152c002419fb64005a0802ccb01f7808076089c75b00006c8008080121f3b449480901a1494012a7885b0006008026dd001e90805c0822cc1000208847e0bbfbc007808229330000b4801810000672cfd3c804408028bd0924f4803c081caf90019e4801c161e44003e0710c8002e22e33c011a080022d00ac0880da0776bc01c2080175d009e00800449bf78000250b3cc001e100003dd86d1881e008008a50025e880041b47d0001808005650045c08042080023300d92c80240800eef07e594802c08ea8401b00ae59c02d00d339c009001caec001e1b68c000f4080630d009f18800e080041906a0e4802804c014000c08000ad01f704801208001c100b37080c603a7dc006c09397270000248036171a2000060329f4005a084428b000060807e0828c3700009c8024295a040012,
  0x3b634c0014025e74006008007cd3b617c800a084d7d70003c0801e08007eb8acfb48014065dc4000a0803d9100313880840899fb90000c080620817437001144821c2bfffc00de08274d5000dd882400800d03001df8800c081c4b3000370801648ac44008a08168c50000f0802a08030790014f480260a28f0001c0800209009e2881920800b51131334800e167468005e0800a6111b1ac801408857400160800049050b688044080247f017e0080e80800fb32fd870803649b924006c090f903000024813201abc8002a6d43f4008ab1ca20000c1c7118004408000470d208080368a45dc003004c16c0064060dec030c08000c108001c108046d021008000e901ffd480860565e80160080062300922880a82e80180020adbaf80042197f6c000a0802d4d05334080183c3bd0003837b0e000fc069bd800120800049080006712e9cd01d808002c5146bd4801e,
  0x812d870002f8801225822401862fb7f800160800b2d29b74c800c08366dd0001448014083d78f0000f48030a9d1ac004808061f100043c805a1a3b88001601c0bc0180080db17006264845c080904300591c8006477a98002c08010690044b08004da3538001408008ad071e00800408e728001e08027a700302480320a7e59900000880b2080025f04e00c81ac08019db0e6954817e08025810ccf6080b60807489007b8c800a6499e00014462d5800060802f2700a904802e0719100044487be80082040cec000802fabc00cc080bfad00029c803c082abe70000ec815a0801393096ff08126080481d000e6480ce319318022e08013eb01c4b4807c089cf4000808188a700033480540800d1f00f754800408040430016148050080045d0d8b5c800a080098f83268080fe24d80400886fe79c0374080298300068c8046448800002608197e10017fc80644e3e640018,
  0xdbf5402901000013bf6c3c8012244e080034080024b024750800808001a311254080464a29d4001a080018d080031d00da01001602a51c002604e5c800048d6780011008038cf0080e0818608a60df00001c812c8684e4004008004cd1af6c4801e0800043080052907eb41000e01ebd4002e2f7c480050025f1800040800065080009510c1a100a86e84d000de1958c40050080008b08001cd06898d020807fa040032080013d0800167072801000a458b740032174ed80088080cfcd0007688072080285d0029c4833c70f4040054055a94006e28b69800be0801b0518c2dc800e080299b037400800a0a32540048080108504697480140806fd7002134801c26becc00860800f47008710800c08005ad0029a8805422163001380801a3f09934081ae0418d40018146ebc003c039dbc000802a13c002408054fd00294480a60803623001d28803c0810967000ea08074,
  0x1b6f6c0030081497d00012c808608192bb001d0880180466e80016906ec4002c02527c007c597a14002a026c28003008000670800241095b9900860244e4006c0800be125f6ac801e5c028800a208118210013e4806c03b254013008017c9001ac482e40cc9211000004801c080611b009b94800208000a701dc98801e019ff4000616558000dc08b7b77000078801e08be6cd00003c804e0c621000b65b6c4c003c0a82b400fa08000c703f5e8829c0678a0008843695001140d2d98009e080157d02f32480242eb304009c080016f0800371035175000c081956b000b448010080bbed0002ac8078154cec00e008ce02f0000348010be9f440072111000003808076b50147b0839a0800a49005ba4803e08018130090a0800c0251a8007c0486f0001e01a754000e1319f800340d1fd000a8080033b007140803e0763fc01e4,
  0xa8c200040022320001208028c100819c804808021fb0007148042091ff4b00004882f4080024100ee8080ae01ee34002c08009ad002264805a417068004c08021c1103f80812631c6d4038c07ba84010681ef1001322b91c4000e080150b00a8b08012194dbc000a2826480002bdd8c40006080cd930030f880460801e25005814801a09d11800122e9a0c005a08001a508003fb00afd10094642dc800300800f47003c4880320b7e5c006a15237000380801feb042b80800a08000b508000e3042d7500663a8f600014080568d009a28810202123c01fe01fce80130025728053c57682000220751a4002c08021130032bc80a603f198000e1b670c003a12b53800023490e4000a080016f08005d500add10002033cec00a008002236abfcc803c080427d00bab4804a0800e3b22d84080520f7fbc00120361680162,
  0x80049301542080540800d791927f8801a080b56f001bc4805a18a090001008007130026708008524f200070080001d0f0000804a0bbfa6700000480e409466c00a84116bc0472080f4bd00045080d4080cef50060b880128f770c007008000a708005090180250084080f70900018c805611b0d0005210fc5c00c62258a002126e320c00520d51380026298b2c0004089ab4003e08011fb0372b880d208572d70002fc8018080144d048a4c8018022034001208001eb2d78a0805e0f5ebc005608001cd00b6a8801c0800cc75f1d80809008163c7000120800608019ab03996c8014060f140070080085368b4c4801808044a1021c24801a0b9618012608008f9006ea48394080008b08433c81a608022730053a880527a7534001803cabc0002080f425000230802a57efe40028080195100aac480300801d9f0096b480625b7e88005a080431f00bdd4803408007d30021fc8026,
  0x6c50800540ea220000c0591e8002e080091d002814805408087170119948234080fe0500072c82160800c9d064ad0800808003fd6fe6e0806c035de80130080018d080064701789900b4232c800062028d5c003c025c4c000c370d3c003c081ed67000f7480340802dd3014c7c802c0bf0b400ca080b37d004ce080ea0807b01003bdc811c3e3d8c024a08002950800347014341000808009f70972d0802e0800bdd488874809805b05400340800c1103981c8002080078d018568803a020a0c002001aecc00d81d93a4002a813e000006020444025887e73402200802c57019044812e08007cd0032d880046e5fe0000202d76c007608036070025b0801e5bd3f40006378cd80036080cb0300563480327ff9580270084541500036880a005ce38006008011150204d8804a202a3c00343c122400f008000a309138c801808325c10000548006,
  0x67724001208cb47300005080360803c7100208486540800493028dbc801c0c49bc00560800c41001918803c1e0a4000340854607000078807a04bb24009c08312ad00032c800484d254000808001a3043d14802208057a900033080300821a0f000210801208002778f78ac802a0800fb32453b880602b330800601bfe58000e0b45cc001008007510949d4801e08005e702610080540800883238ed880140803f3b003f10800a080d11700165c80540800c770033b4801a112dc000106d49a000183ce85000480809665000d20808008042b50003a080043cc7f803d20800a3902295c80e608041210040d8800a080452b00111c805c0812713000134802805bb9c004e94be7000bc080265300120881c2cdf14400a621b95802a808006a1009658804e1542d4000a06dd2800067fbc24000e080093503fdc0802423ca88002e365e14001e081846f001da0802c,
  0x8002a50d98a480420804e67002788801608002a101b1a4801404c00c00160962ef900001880443eecd0024a080048b065b2c81c2114d6801820800265080057700e3b501980803db500b4f480f013dcbc0052516f600024080090700232880660801597252324802a0807507002838801e557dcc005a090f393000018801a1a89ac000a4f0740004a0801525001dfc802402e3c400e408000a708001b10ab3f5409a080253d00256880a82e3b78000e6fa71400360800233080055100c3d1007c5da218002408000bf15f3f0805c08013f3003a4881d402cc5003040800be9044a48808a09f923b00000c81640800c07002bc4815a084c9250000788018b26bd80036a5e0f4001a09f586b000008801208116450000ec800a0801a8700aef081040800199080022d01a309000a0805a0d0050048026081e29b0000c8803a0802a13001164801e08002930120d880c829c85800040862b85000060803c08014bd012be8804808014b71b96488062,
  0x80abfd0015648064080ae6b00063c80c801e7f40072080430700068083a808000ad080018d0df63101cc08011e70eb3c8801a08005b30c8734822208014590015e08022030dd400266d4f30001008043e70043508036082693900036c800c08004cf080059f00579d007e048990002c9e8708006a08154430008ac805c01c61c016008001df01716c804a08000250fe88880040eab100030080051194269080a2061a34018c081849f00045c805c07a24c00542fc4140072b43b300018093e800006a1797c0036080148d00a7c881ded10664024e080160f01469081606e51d0000608001750e2104803c24c6cc00360803085009300800c08006bb25ab3880080801ef708ae98804e08000e5080031d03b18d0012295e3800a001edf8003e0800b51008ad4813008057c5000bac8270052254001a080014b0116688018019fd800040800a570a6830803e0e5c8400300828e2f0000f4800c,
  0x2793000b0080010f03da9080180800259008b00802e08345e30001a480680802803003c4c80040880ec008473dfac0018d581fc00123e241000080802fa5000fa080cc0803d7301b688801005da98002608029a10034b4803408027b3005b2c802a60b160001208001390951b480a404c744007e08002230941d882323b9f64000204d0b0003a35acfc00bc080035f09c73485020e8e60006c0804e5f00034880180802e6f018708801277889c0056080334702fb8880820824c59000114803e8c6068002a0801c7300092c8048080997d000524807eb369d8008a30766c00f43bcfc40038140824004c08049e701e234803c040ddc001808011ef0764dc80660800493007cb0803e02bfdc00880805cd70101f4805c8adaa4002a0800d1f1b6928800616a0b40024080348b000a0480040800653cc80ac808408011d70df14c80540809d2700036c8068,
  0x806d27002028803c080016f04be7080600aacd0004a025564003608008bd004270804809e66000520800c070dca1c80385357d4003401dd6c001e0800151153948803cae51f0002009f2500058080017b25f080806601f95c00d20800d2d01b1b0807e04980c01b202849004cc08069e500d54880140819c550018b08034080033d0123d88012074e8c0032080016f08002d707ee01008a082677700011c801e080134f10ead0801008fa7f50000308056123644000a08000df01d1f0809e39e96c0046067ed800180800283a9ea38805a059dfc0014081dce1000404807e08006110e440080a0019d400042093444003008000613180b4807e08016ed0044a0800cd39ed8007a080034701fdcc808e0cc6d800aa1ff96c004e03e068034e080045d00e75c80b8aae1ac00080a71ac003a0800bc32a4ea880f00907c802a80803325020458813c,
  0x76367c0006020c3001a46fe038034605a5f40014080be2700a31c803cc1a5dc00660800e87001870802e0801ea101ea8c80361dc0580012082218f000174800c2ca1a4001a0800bb92a32a8804008025f7001fc880186ce8f8007458dce0006c0ae24803c0083d7d5000088802a3f0e74004c0922bc300003c80960800871013830805408008a500c2288024ad55c000de643d1c0044080128f00debc802a8570d8003a25fc74003020d6240006ce0c88001e03b904002608002930311c0803039a3a0000a0803ec9000f3c8066c6900000740825e80040080006706bf28800850d7780136062f34012293e97800d608000e9354f0c80e008005956170d480426c7088018a085e7690000e482fc082662100013c804c0801ecb0155c4801a08003d732fdd08114304af8001c080af43001230801a0269fc000a,
  0x219f0000a81a667000c808083d500046080a83710b0006608078ad00710c801e0802be70005c8814a01eeec001208006cd00223080460544bc0006037c38003c080042d02220080125e2804001450ef94000a080175d0013e0804201a60400360800841046a10801288fdc4007808030c700201c803c080082712c744801208001d308004ff00990100180802bf302aab08048080085f0062408030081447f000360802a0806037018ec48042080092f6f4938808a0844ec70001bc8006080287509c13880380296f8019c0b8a400038083ac010001f081742c11180208085071f00025881eeaa1b2c004e9aece0012a080006508000670349a5009012d50c0032082d3cb0005f8801213c0e4003403567c00084a9c6c007008013ff00b72480125632c8008c08004190131b0805805622000200800f5b3dbce0808808026f50529b0800294465c00520550680236,
  0x8038dd0004b4808e080d4a50002588012080033710e35480a20e9610002a1408ec00800f724c00040800c250070ec801875a95c0018080545f0013a4803201aa70003c0804d0f000f688042083300b00011c800a08007b5003cc0801808018c70029d08002079354005a0800223053c18800a4fcf8c00f04ab5cc0036188358004808001c98d9d98805c0507100016080f3d7001ee481e608002c50291a883740802635004090814851bac001f40a1a4ab000008808408004d500313080100804be50013b080140c4388009a04bb4c000608005512412d8800e1a485400300259c4001c080017f01728c808a0621000090080f99d002a60800608b7a9f00006c801a40b0e000425dce9c002a04f8c8002a081f7330004cc8012080028708002d701361100102808f0003808000a709f2c0839601b14c0300080003b080008325ba350036063f68006008061ff0026488034,
  0x3ed94c003c37e074000c1d31ec002a08001d32125c080300800b2901de60801c0816e73000438803208016bd05aadc80ac08140fb002f348032a4c288000c0802beb0013f08018d387c000840801afb010ce880280802b3104d7d880aa0816c87000f6480720cf9100042080076101c4bc80ca02df48017c082f60002a2d3224000a06f858001e0bd96c0018abc89402d208e6ddd00002883ea084f5a300032c801c0e76e40072080026b008f28801e08001e700ea3c804208007090072d8802c0248e0003a08003ad00ec6480780815e59000eac8008082e8b90006f48022d36668004a0800355006974803c6b677c000a13a74800600800b5700ece880a8080365303a9c88002081a3b9001f3480120a2290004257c9c400160816e05001fe080f808031c30339b0801827ba4001140801ea1002a9880101cbd3803f2080d40500019483c6080016f1447b8808a,
  0x8003550930c480120816a51000b1880b2080006108001a51068fd001e187968000e42cb14001e01d4b00076080195100648c80a41e9064009011af0400540472dc007802e72400340de3e400060807fcd0177f0805c080a8970013788006428f0c006a080017b0148c8832a080030101a01c806e3cfd7804b465802000480800175999990805a1200fc002c028414003c0289b400221d746800560800cfb177d048010080137b00fa14803e266800002808000e90800119048cf10008080042d00abe08028084b55d0000f0800c7a3bf8007aa19cd4001808019a30b7094804208001cd01193080600801a6b001c70801e09054d3000014800c081e5270018d48030080172704e32c803c0800ed101471c8012080003b067780803401ccc800209313e8004802beb8008802bdb8017a080293f0222e483540804639000f3c81380800167080026902841d001e75e0100026,
  0x8002e755b368800a08001fd080037702265d008608000e3080035f014bd900060800b5d01d194804608014bd0037e080ea080375d0134dc805622076001bc08021d701c508802e082e84900009c800670f8000032022a9c0016080015b028110800226748400d8061e04007608099ad000210829031cc900004206658001e0800aab1df514802c080357103eb548028c122f4002008041330011cc80589dc284003018db0c00540af0ec003c17e2b40036080266900a7b885ca27f024006e9904a8000cbd33200052080353b0050c480060801e95001770801e0808b0700030c806e060fb8000c029c80001c08501b900034880680a2775f00000880040803daf0033f0800e08004a900fed4800608002a50800425005469000a05973c017c0865f5100021480ea08010af0079a8802409089b9000020802a0802cb30469248036024e60004e0803ebf058bac801602317800060811e1b0003fc8020,
  0x814b8500089481080801bbf002ba48480080049d03cc0c8018091fec00481a412c006e0802c6904bf2881ea0800ac1024324801e08000a704cba880de080006734728c800208022310047388012029bdc001612b89800125d4d1c000c0803167095d2480aa0853eeb0000b880b20800239080026500843d00020373600042120d7c000c207dcc0030457c0c0058080031d00df8c804a082a81500016080420800d1307c414803c9bbdfc0018080040f0201a4810e081733300009881f20ed65c018408016250079bc81921145b8011008008270d50f880340b610000cc08016eb02f0e880540802f4b041040803e0b4db4009a0802acd002bb0803e33f98c00640800445005d0c808409dca400440a472c01420875817000138803c080b827008dc08026080122b37b3ec807008344dd00017480380800a5745259c8006080018d017308800a62cebc00321181600378080201d0dc150800c,
  0x80013d01823082623b02bc0098763f8400f6080050b0084d0800a0dbbdc000225f8e80058031f38000e06451c0036080179b002d20801e0a45fc000ac6fbd0000c081397b0009d880120800b5d3b322c8042a1961000565fc044000a08006df19df70800c8108b8004e08002e300864c802a17e6c800263299d4019208051d302cc788396149b3c0486137020000a0743f400482a3b7c0036080135701017080180800373004020802408047e10240d8802c08001c101160080160800989462a4480a48026c400a6080166d05ab4080180805989011250802637fe040006057ef8003608003fd30e95c801001eabc001a080539f008c38801008005c9002b9880020cd6f2d000004800c084b4d500016480429aa2b8009a35c90400063fb538001e0681b4001208004b1290238802a0803d43010a04802a100001fbe8c308006,
  0x80013301e430804c5245c800540800b57008670814c080078d2ad988802202bca40006080048b00a3988044080007108006c5030dc100180809e95000bf080160800eb942765c802408002a5028e9c800cc4a4fc005a8c3f1000080878c00078080a49b0028f081b6080492b00090481ce01c68801fc3104d00002082b57d0000dc80280801615001554809e500a40004203f3d400041589c4005009afc9500001c80700ae36c002c0800ffb0026ec8010080092b191e148018080138100564c8056083ef6f0000a080b47b6d5800d095bba801c40800449010810801809654970000208030080e02d00634080940800a970f6018805a0800ceb2f54f48018081ec7300039c80183f6ffc000e08003a900521880340c9480001a0862e51000064800a16e798008a02979c00680813d1d000bfc80e809ddaa500000c858a080a07500ed10800c08006bb006008801808006a30456f8802e078864009e,
  0x26a07c003c07a1640006080018d08001eb00de11003c0800313166a7880060270c4002ad6c08800a0c2f74800021efe2c011e0823ea3000bb88012bb82dc0018080efe100035480380800e57002174804207a6f0006404fae8004e0803c5b00c21c8032062ee8004e08000a7080010d035e6d02160814afb00158081a20800e2f0158dc800675db300036080193100d29c80060826d2900082881bc080010f023f4082e401d28800420806fcd0089ec800c08010bb28274c802810b2c4002a976ba800749e2f700028037e00002416a598005a03666c007808001b10a9c74803c30f864000e18d280003c08012df0129b880180800a3913a108803c0828d5d0000e08052080d3930023ac80360800ad93c48f0805608000c507154c8012847b80001208091670001cc8012312268001042a39800600b9a7800b60dbf04043649ae800008,
  0x2070c000540898075000018802a33f39c007808014b7003cb4800e025958003c08002ef268dc08006080030500a474801e130b280066080326f0028f48010082556d0000848014080051700c55c80480730dc005408074b7003e0c814808094b5006ffc803e4ac5a000cc08001910e0468802a0800c2500c0bc800a080001725fda0806e08000f106110c81860803e41040178851602504c000a085698002a080229d0075b480180f27840042080071fb5ff50802c0800f31394f5880040801ead000db0806c0ac788003e0800ceb02cfd480de081405900010080420312f400d2119d8800f4080091d01353080426a2cb400480bb7f400300800d2b0f61bc800e0805921002c20807605dc0c004808e305900002480080806791000ac4804c0800de500a56c82f05039e401ae0800241023a00825208159b3001efc81340829309000094801008019db00b8448006323ce8001208435d900024c8038,
  0x25858000602b1fc0054080f25f00011c804220a43000b808003f11a6a00808c08036370031a8800608168430025cc801802a934001601a58000082b6c10002a3dd054004208019a903b21880585aa1580024080009d0db8a0802c08004eb006f58830c0e31b004b4080184300e86880080801c81007418802208029e300bd84807208091ed0037b080560801b050029e48060685a9c0072080078bd1bf4080420ca86400040803079000594801e0804a39000318803683a9fc000e0800709185d70802808008dd02aae0800c080dcc7000f48802c8bc67000046f6c78004e164784003e080031d116650802e08026c90040bc80920801369012e90804e08016f703454c800c30d74400400800191080030503c42d000c080049d00378c801483091400180cbafb500000480040802d3b004c8c806e02c48803f4080708d0005a082820bd2dc0276080e8ed0027908132d532040006,
  0x6aaa800460801c8d010884801a05afe800280d9c98002608004c10de4e48006050bd0000a0859fd500024c80680faebc006a0801a2302e788807e22ccec0062080025708002ab037a19003008286510000c880ac080824f0019e081380801da5012c90836e01a6cc017e08405610000a88252045d14001832aa2c0020061f9c00240801e710c44b48084053e4c002e021e280014080044f020e1080b4083ea410002688010080801500037880081fe4580066080065301666c80060802485001b808004d06cc80012472fbc00746c90c4001e08000e3015dd080c0033a90001608fb84b00002483de67a05800d8935988003e08001e71812948084080207702e96c801e0802fe7000c68802402c210003c795cf800c00800dd3001a1880040801f4900d71080320810e650053bc8006080002908003b313d621003c8fc16800640804f91036420804e58a94c000e,
  0x802c8702502c8008194a4c010214cdb8000a080ada500a20c809819adac0070a6362c003e0804831010288808802e7e800eac3a4dc008a080c881000150835c08070ab010e68800a0791640044080002b08000b506be7d0054080aed100bd8c80823dcbf0001808000b30381c083d42494e800541ab9300012100002561196c80ae080266f012b30802e1610ac006206aab000361a13a4002a07efb0001c087c273000138806e087d2eb00004c80160d09500006080658d00e13c8018bb0b24007e0800f0b00133880660800b9b0106a481d4258ce402580801e490fcc24802c080090700cbec801c51b2a4007e08082f1001d588032083db1300004c81261071e800820b882401a607da68016c08bd17b000030803601e69c003e021308015a0800ce304932c8020080832d0005fc8012080446500a910802a156a54000608019fd013190803c,
  0x804eb30045d8854e08008ef28c9e4800604ef50003602e2c40016574338004a0800277024c1c80227c464000240800ffb007188800e024ebc0060080107951db34803a0aafe8002a49c34401020804109000ed0803c08016330120788038087ef5300017880064f20bc001c0928be100000c80320694c00312083178d00063481383b045c05b201a81800100800ad9070f6880063f000c000c080b915000edc801401e3140012080c93d0010b8805e3434f4003c0800ed50348848024080009d080019106dd1d000e0ff3a0007c02a048002408006df00d860807e0800427aa2f44801208517970000c0801e833eec0038025b140010084e9c70001a480140807ca3018e0c80160800f470205208096080005903c36c80620208f00064084264300043880a205214c0110080302300fdcc80ae097e98015a080034705a024800e67124800223bfe74003c,
  0x81ec4f0001a083161f32b400960802b4b00ff18807e0260c400143ce10400220800043a3d520803e1e6514000a29d0f0003208527c00a00816849000624800e170090003c0829339000aa880180891fed0000b8803a080666102466c8014199a9c00220800425069f4881820810765002f6c802a080018d025330800608045a3000f5c802e0815f8500094880e05f49c800160664a400a8d1a954000608000610552c0802c08007eb1180588010062a7800ba104d0c042e08127bd000cf8800417745000f80824539000f80800c041e28001808730db00005880100eae2800cc0800043080014b03ee81008c8685b8001615e94c0002284db800240800f4d0cfa10801008e787d0000308024683f5800f23113bc000a080427302a0f080780801aab004c2081107e0e80015008001f73cc62080d0425640009223db8c0082b445780060,
  0x80062f0124408304080044f25b588803208bd0e9000034822608013931234088030080025f17b428801a0210bc008e08000f108003fd024a69006804145800d8031678021a080e9630006fc81ce08019b506b9b880180223c8000e0800d210c4b4c80040800097080010701d6c500023c7f9000ae53651c006069e6fc000a1c8000008008008f90b4b00801008021dd017be0803699606c009e02d39801920804d1b00d954808e54d99800240818eb70000f0801e0800dcd05f7e4804803576c008c08005110597d481980834d5100024483360d7e3001200800c31006ef0800c054c9800d8bcae78002241bbcc0042021360009c04195800560803af300349480524ddaf80012080bcb7002e2c804807ed44000c080052f00957c80a81ad3cc002a0809037000eb880060817249000bf48008080138b1db4cc808e0c16b0003c08001af99757880e0082dde5000338824c,
  0x8003713cf804801208000c5013f508012693e94004808004cd005f4c804e080001f080016f16b4810030080016702d8a08002084f8290002bc80280802195003b4c800812f244000a02c5f8001e15ec04000c081006f0042cc8036242328004202529c00020695e000242d677800280809c7f0017588182479ccc022e0a0f7b30000088010080377f0004688024080009d0ab300807408bee7f00002881ae03ae6c0020080018db769dc801002a504005a08067270004f8801a2c9bb40004080103d001c4480420808bf7000d08806c0e9970002404108800a40803b7b06868080643f20b8004808018d701d9b880120aa9dc00c00800b9300158481200803121003a14802a8af9f00014081244b0001288018080a5a90018f880f0509d9800162eef3c007808027af002814803004a6040002088a68001287eaf400364573480048bc4e78006c,
  0x4abac0048096d8c90000148004080312d006aec801e0800b2d011310801a0803e2300413c803c0801b25006874800a0803229000ff0809e47ca2c002a0800071048bc0802a08001851f4074802e080206500bf708018080091d018c6080960807ead003ce4800608031ed00c4c880540811999000d80803c37b9a8000804f1780052088bcc00660800b99004188806006100806b0068eb80204084ea2d000220809608000530519f4804008004eb1807ec803c39747c000203a1f80004083f50b0002108018080823f002400803008011151478a0800c01a058006208000e3010004805208009fd01eae08030080036d0102c08012080002b056244804208556d3000108800608000bfbbd06480366d15e000381e52d0005a08117710019dc8012080493700b58880160fcf6c00505daffc001608085a300156081220812b87000fa481ce075e8001b60c53d405ee08000b5206db8801601adcc000c,
  0x8707b1000144803e879e50004e517f4c001208007b50a81108028080337f00276080300804b590054c0803209114400101e2d5400380bb4a400160820cbd000420808008085f900f320801c0823a0d000198806e0803745026a8c800408153d100098480380fcfdc00d877f42c02020602a001fa16a8f40492080737f000368801c216b10003c080a6ab0077b8802a0809e510003e48012080005908000a30cb3a100140a3731f00000880120226640066080059905f908807e0802ccb0177348016080006d13bd20802a08006b903633c801a084608b0002c8803c08001191f0be0800a093d23f00000c80660800ad9005a00803601e93c005a0801c090068a0808a098155300000c80de0819b8f001dd0800870a200011408052bb00d7988034081ef6b0000f0807218a88401e80ec00c02dcb7286c02760602c8011205126400200802e3900076c808e845d180006082c06b00018c8014,
  0xd97c400c608008e91b30188002080079f0800955001d75001608001f7a7ad0880200b95e800180805d95000f08802e080091d633c548018080b6b3000aa4801a4aee98003c080003508000c50b3de1005808000f10604b0801a08000a302350c808e08014cb1cd22080d2080dbaf000654815e08016451d5d808298085138f00003082a80813d5100080080460800c6199486c801808003d127977480200800af30295f4801808046b1005ca4802e17d018002c4a4c20008208036d1000bdc80c6080018d00a2f08048080033711cd008014795008000608211b10009ec801208039ef0069e8806610d52400580815b1500132c80740802db5000754804208786a30001408018080044f012a908030081f79b0001308064080002909ac08808a0836e3f0000b482ee08030850008e883ae0805245017b4481f4982b7c00ee04f8a8004e080160f0427748036c1fcb0005611140c000a780b700002096cbc0012080015d03138880460801d1b000dbc8018,
  0x806a07011d70800a13400400da0694d8000c0802405001010807e10591c005a0be7c000ae0acacc016e0800c310234c8848c34a9b0008401a07800309f9e6800520801475002a24808c080033700727c804625d040001e08002c500906c806803394c0040080c0290062f4801e11e788000c08dee8d00006080b4080048b004a5880320c04c4004008003d70266ac8084085a5f900012c806662fdc000c6080024b855c3c81201b393c00ba08252af000a8080300805ed9000c60802a080d5f500015c8026080098915f08080962d0824000c0800e350017e480240977d4014e080089b11ab58842c080094f03ea0080200801e0b0007c080062a380c004e24fe08003c211360002e081d4af00093c800e083cec5000098805a04df8c000a1687e0005a05f5a401e2080201d001c488030080026b03b2e881e00234980054080e71f001b2080ee,
  0x80067f06bd64801208004bd0127e88024080413b00305080820802a2f000804805003db74003075832400244cf22c002a06a090011a080468b00223c802878033c0012080704f00322880120806ef9002604802a02c010002a080130d001ecc806e08314000240800a750265a8805a08039c0006a95e780030080187f050a88822e080035f01f57c8034020b44007406947c0478080026b00b274823a08064c900d398804224eed400020c134000d008045f50034e0803c080d2b30058f880180804df90011e88042081c08b001704800c0803e77048bac80204851940006080011500fdd0803c2a2638003c08000470327a08004080224f0008b8800c080095f00390080503669e00022d3416c000cd4e20c008a080006d0524708002080015d080035b0159dd001e081a605000410803a095ff8500000c8078089557b0000fc8006080543700324080421000029080004f07eb1d007a0a6b28003c,
  0x80010101b24c800e16b5b000ba081c8910002448120ac3e1c0240085c9b70001fc806a05d8b8058e01dc1c000ca5b2a4003812e224002830d5540014080307d08861c800a0800ceb03cca8803663a7ac009003c45c004a5cbca8000a080052f2aa3bc809c01ab2c001a1bcde8005403de100028080058f006d20802408000ef080010d0edc7900321e2d44002e28d6880014bf54f0008e02046c001e080030500cac880140814bff0000d0803c0957f800662a1f6400044f8fcc007a0800b9b029270801c080189b000b288018082993b0002888006484614000eb379e00042222f74002808364810002ac80200800f0d051cac802202f778003202a40c001c08004bd05cd6c801a0805e1b02a8d8844208e454b000024814a0810d9b001f2082fa080011b00f03c80320801e3d0021988046080591b00030c80020801a4d001088804e,
  0x684090009e080f2ef00141480900800c0700ed74814429df940052080009708ef0880361e28d400120951bdf000018804220256c00560f16780004082b4ab000420805c080009db818e88016bc64b4002a08248cf0000d880260800d4f005344810c0bfe8c01880804d9b0392cc8028191c6400080a31ec003008002e703471480182186d4003a0800e6b05ded080120707ac00240924e400a80800577002ff485880800a2100a3bc818c08006233e5dc48018080010f32976c80540882abd00005480200cb3840006080188500b7e8801608042550136ec800208660a90000b880cc0800aa9024500800c028258003008a54730000688006d66094000a1b40c80092302fb40036081b9e3000088800a9a83e40024d38eac008c64a71c002808062fb000f3c800208e6a5900007080100804e37027930800e08004c111a04c80e408001390100f480300553640070,
  0x3616801d60267d400760800065599670830e0807f6100593c81ea0802c5700114080c80804b49038f50800408015f7008328800c0800d2b00c3f0801e08004d50238d480320800db700aff0801206a2bc00720e85b8022c08006651829d08122ad82ec001e09e3947000010805208010870053348018047ed40026080052f02c630801008014bd001890802c08018df058cd8803402e4d000120919bc003e0801993001790807e080085d00260c803a08002872c610080aa0d675c02be6079d002c8080017b713fa0801a71fa4c000a08008a5c4396880060800b231e6f9c80545669ac01dc080d687004ef4819e109df00024033b78000a2cf6f40042080032b01a13080120802a9d00ad94803c080078b12786c80182ccafc0012080002908000b50848a100181971f0003808000bf3163c0801e055a3c000a0815b570011d080122e6cbc00c20813fbd0023a880d80820c210001a884b4,
  0x2da27000042a0978001403a280007c08000c52f6178806c084ecdf0002d0808c080844f0052a8809abe5e640012080003b0858c080060803b21033c54801a08023f3003500802204ff440068aec5e400f0080c4870004cc813e0814c45000230823408058f900f7b880f0cc8ac8002e7a28e4001e089abcb0000f08008248f20000a094b12d00000c805c0c9a7c004608009c704e318803073eeb80104c344e001bc06f20801f20800e4b021304802808003470052bc8072080187d003db0807214df5400180800503019e84801e080060701b9008026080201100332c800a9b0be000120801421033b7c807e08004cf00378081283bd850004808013c30b6d208258090eb0000c5f1c28005808002e3019b7880424c484400189af4c400308c814c00020800b47001d50802e080763d00a98c8024bdb64c004a080072700a86880400801e011889288048,
  0x8003ad01143c8050080100f54139480180800503014314808406caac0066032a68007608000d308001390c581501e8081e1bb000b8483940802ec30649d480180b441400740803cf100076480601d2ff4001e0800a7b007c60800c080074f131a98800a0801a870419f48026080020908002bd0169b9003c08016f7007490807237e9a4009c0803853001784805e0df248001e120e34001e0d27e000380800a7f02297080482cae60003a0800755032ab4812e3edef00016080e68300069c800608005db38a4c8803c01fc2000860593fc001c080162518bd6c807e0df32000420800be1002c34800608001a3051db0808408000170800175277b490042080856f00039c801a1837f0003c0800469077c48806408131e3001050804208002f5b6907c80aa22d878019e08ad05f00002c813c080ba5500030c800808001cf018034802e0803ec3000408808c08006d90d5e0081a85718f00360080062f05bdd0800cb6d4680014,
  0x80025f0194c480360b4e40008c12ec98001c08006fd003d508008028960001c080fe930004c880140800829003580803404a718001208099410009b4805608fff800600458f8001c09561e7000030808c08002931f8cc8800608006411457a4801e0803bf5054ef08060080044f010270801c0801d8701996880020801591001a54801e0800649043558802a05504c001e0800581078268817a0cd65402c8080b3f90029ac8092080149910408081ba2e2cb40014080123107635480f4080043f0174cc80140800a4901a4d480d8117cf4007602b2a8000243b494001805176c001e080403f003658800408033b905d3c080b408007d30113588018ad66b801e20853d730003448040080026900602480389ae3d4009601d438003aa0a88c008a08005f310a7c080da0219a400c40826f4b0004a480620808a41008bc080100801945003120801a0b5fdc00be08013df005490805a,
  0x8004c10408b0803a080016f59c874800e29a580004e080044f08ce1c801e667b88000a02901c000830d16c00540b8532b000004804c0803ba50014dc800e080013d080058f018a49001e09425d900001c801e06d7f0007808093b500044081300800ddb023d60813a1aa31c006401f3bc001408070c70006dc804e08002694c68a080580800abd003810807aab81dc00120806745001258803401f950004820e3e0000c085038006e080174105bd14804c080112d02ced480260863de7000268805a2b1d7400ea08002e70056c0813e32f53c016c02eefc0254073dfc007031da0c00305e5894001e080001d08000e9254299002671a1e400041956b400260801871015248804808012370261c8808408471e300017080220418740096080004f08001fd032221004208011a70096fc80263464500010080ee810001508018080103d09900081c202438400fc279fb4036c,
  0xc39370001c33619800360801511013aac804a08016750054f88072080887b00d54c80420c5b30002a076da40052080326f01f75880300802b4f0156a88090a2e238005003773807bc080119b003f40800408015910c1b18800c0803b5f06d1a08066195444000c473634004a038db80022045dd4001e562d280006081023b0003cc800608113650005d080c608008230fd0148050bb8f7c0010080497302e17c800c0807901000474800808026b3092e0c801e190ee0002809bf70009608000610269348002080006d080013d1857e100340800be903d03880240818fdf001a70802a08007db002184806608016d9138390803808008c306bfe0803c0800b5d00ac28802a03cdfc001208013273809b0805e5e90bc003c05aedc005c080fae70001b480b8b21e8c017c10704400b817e4c400fc08008bf09567c8036082033b00055885642fab4000c008387010003c08098,
  0x80173300357c8030080831b0011ac8038266384000c105d4c0028080649f002b5c80480800c2f0023ac8008080260502399c802a08027c50006388150080af2b0083a880280816fff0008b880180809829002b68803e084dac00825b98180116080549d0006ac80100d09a40342080620900b80880020b097402ec08003df00606c807e3c43500014082f40d0001288004080d8110002a080569f4cc4004069c894004e0800a31009df8802c1a24c00024080009708000b5025419002213a63400bc18e9ec001e08000c51076008052080067f00c054802408ba1d900003c80f808006b918a084819e8c7ef80006080019101b35c8016080d021000a50817a04f0bc0056080fc6d003df0803a508e540038225e3c002a0267c8010608004a3146cc480d8080089f005a9c82a80be8bc001e081a5010002f0805428d46800121a4d84000408032290004a480063736b00020,
  0x9a7334001e0800acf009dc880840800047044520801860729000120801ad50082bc802008005cf28a3a4803a01cf0800420874e7b00008480201da574001c0800859041fc4800c08129d90001a4800c0803d9102271c80068168a0000c080069d046ed880088cbd78006a23ba940030d390bc002a08a4efd0000308006080083304a2a4806c01c62c0006123f0000083640f00070080103f00f750800e4a590400f6080ca5b000db880ee080115f00d0bc808ac9f4c800720801655007bcc80320569900028080026b1a5c8080da08004ff00943c80e80806e75006e94811c080e16100078483ba1f915000a608009a300309c80240800335015bdc801205bcc80038080f115002608800c0804639008570803008021f500809080ac080253d000bb8808c08017270024408070041b20007a02433400d8b6a4f4007208cefad00003881aecbff9400180810b7d0002348024,
  0x80015d00a280801808dfbf500001080120ba1fc00ac080f277000234808c04a2340076080327500117083a808000fba1e98082c608059d1000844801608061c900c828804408000e3053cc08024080033700a0a8804e080023b0078348064080a5e3000954802008037ab001b7c8012080d32b000df08024147f380016199d1c001e080557901d88080440805e8b009698801605b2fc00143687ec00943a4de400f6080254f07bc9080500822a1d0004708088080c9d90005a080bc0850d8024a0233c400180801ab900087c807425ce1c009608ee7004e66a865c004608003353f6af8801e0ce6ac003c0a516e300000c802a08004c16e93d080301be910005c0967d3d000028802a15248c004e08008210039f8809a080d15d000ccc8054080064100e2bc800202eec8001e12fb240028080037300cc24804a059158015c64d9f0007e03c8cc000a08009f538c6a0801e,
  0x801b37007d3080040805d17000978800808012d100e7b8803c080187f07d3c08048080657d0099b0809c111cb80150040f280096021f7c005eb142f0004a06562400100809cd9003f3c803c080067f00597c802a857910000c080cce50021d880060800b157cee3480060802897034a408018080098f002310802c0347c800340800101080049d01ff51000898aa40000c080199903cf8880400803b2301ef1880180875e800842f22f0004a080052f0ac844800a34ca58050a8a3fe4020a08228d9000960817a3f29dc000215f158003401c740003c080c8030003a88044080092b002e40804e51c2bc012c08090fd000c04800c080044f06d1b4800c081d5eb0002148042080521301b028805408202ff000790801e01e2d4003a080029505a3c0806e080004f1166248028080010d0d45448012080102b4fc290808402c628008a08065530064ec811a0bc8e0000808037a300c7f08048,
  0x4c4b4800dc08049b5003210837a936c2c000414a06c00bc0802cad000ba480a0082b4690000b48036b3049000560800593002fe480160aef48000811e298000c1388b0000a0b351400448e3c1c003a5eb660002c2c3f18002e1f66a4003e08025d901b170801857de40007608054a900033c807808001f3035f64810214cee000e00806e45000220818a148adc01280d60fc004011d42c00480b861402d008094690005dc8342d9642800140557200030124b80006c1cf1d8001607e24c00140800fa362b6ac802408001bb00890c800a319d280002080062304c57c801279769000369487e400060804d1b00056880280800ad97ab3f88002080454100139c80ac0803af30495e4803c0800bcb001e84805a080006d0800083046081019204cc74006008002573c1b6c8668080eaad00080c80be0818f3b001d108080,
  0x3c778000a08022db0941ac805005ef6c00240803b5305d35c802a084d5910002a8809008030fb0103488042082668f00076c80220800a1300dcb080300802975036750803008052a5000ff08002080413300092c80060800ed502084080100801b5501aa60803008003fb272dc0801e080f86f003d5c80200802a73000734808a08008291f34f0803c08218b100035880ba0809c4d00027480540c24cff0000048042080015b080065b00ef49002e9ba15c00e60ef690014a184e5c02e0b4030c0200089114100002c80ee02ae400008641050009008049730004308030081045d000730807009ad10001206f5f4002a09f3a1d000018800c0800053039240801e11c00402100cf8c4000c08154b50002f480120510480008020b4800940800b117c70d0803808001e7197780804e080111501459c808a0801a7b063010801c2b14d80014143a50006a08004270cf624822408005b301150c8160080096b02b98c8086,
  0x8001cd08002a5008ea500f6225288007403d9f0005aa42b44004008ac655000024804e03b940003008005cf0032a08062080125307d1948040080d6af00482480c601c4d0000e64a984000608910f30000288022080585501b69c8044083eac01d2081ce8900130880148146f0001808046b101c0a0806008018df1164e08226080681101cfec815e3cb00800b40a2c50035406afb8001e0807969001054801e080006b080024b03d8110048082ff7d000740800a080108508e6bc802471a6fc00380bbafc002e0801b230065b8800c08134bf000900801e0936e400020635c000583188d000201b781000040802f1100892880180807bf1004c38801275077401220423b00064034c3800b401b300002a0807b1d0001d4800208002830b48f8801c0fd9b00066080024b130c14816e01a838050a080b567000294806c4e7d04001ad573180030,
  0x80110b03b35880140800d0f70a7b08052083622900039c801a048fc800063b02840024081330f0027c4801c03782400020801fff0ff988802876ab380008080095f05f5d88016059ed4002c08008cb0c1054809008003c702f6b48196411fd8022a08001c100938c80c4081ba5100140481be08000fb031d808304d533a800120adfac003e0af148002a080069d0893548042080014b1cc0008076080694f0196d480248e1c1c005008108cd0006ec80880800959004ca4800e08037d5019100801e54e984003c12a204001c0846e0d0001ec800c08003d70177e4802c08383f90001e480a08db5ec004a080083f98947080b40806265001408804c03201001b205282c03e8c9963c00260800cc71766508018080e63f00022080580800665010170814c0adbb800c408014b11e7cb080801741900070035250003614f01c000e03ab9800165ef59c006c,
  0x8091130006b481b8ac5d4c006a083e1cd00061880982d6218038a98b72c000c03ca64033c0803acd01ba9c800c164914001e0832ec1000370800a08004eb0076d4800c2c9874002a4f1a90001a1029bc00040802ccf00159c800e01f4f80028081bb81000498809c08a7753000030809c04fe4800140b2d9000b808021e50016e0804e06daf40074080661d0036d480340801241043cec8054600744005a094c95f000018804e080010d02e2b480660800a8b005c7080b013a150001e08001b18e8e2480040ac0ec001e08012c109d890800608004a926ac3c801808000c70354cc8062086886900007080960a96fc021a08005cb0156308144081c50b000fa884505c3a480002080746b000e24805406621400220802ec300acc880485be618005a2e8f9c013e7bd2d80018080094d00cbb880321a3e6c0006080080f03eae8805a5503dc0016,
  0x64798000408004b1062280800e98db9c00c40808d0d0005f480245e86cc0036026c8800240800cfb0049e080060803b810009248050080010f0690148016080010d32ba88806008030d104c57880060800bcb00240c8018085369b000054805608501ad000260805428ba780034023550002a09c1bd300000c8056080060d0064308004080958900e058804408001cd1a98c080c6177de401ae01ab38020a080062f1742c4832a0800067080011b19041101ec0299e8001e080107b00192c8014105b5c004c373d94007a85ff48005a08051e3024ff4800c03725c001616d070000807d0200084094418001204ffdc002a7e9560008ac5f384007067d124001853db4c0020093d3c006c080044908004cd00cfa5002a080a83b003070806c08001eb1364c880180c0e08000c0802ddf00bc90801808161650013c0802e0b361c0044148d740070,
  0x80d9f700046480a008004632067e4800e0800a99043460803a10f5cc00981f5a9c004e08c5a00016080e09f00060c801a7ad88000040801ddb00f55880b40901ed50000308060202cb0003808163070002e080101b33c00188030a30007e01f58c011a080159b00208080180800cf1001190801c0800f6b37cf6884103ab39800fc0801105077f0080ae080159702c954803c0805d3d02205480be080fd6f000270801e08cd99d000084803603b2980026080215f08c6a48028080195b135894805a080013d3f2e38800202a944001008008050040a4814c0800c7716a47c804629a630006c080c9890003a8803c2a8a60004208002ddab12b48006c502b0008610b44c002409e264001e077b00001808fd8e3000010801008001070168f0825a0aad2c04f81fc514002e0800dab0011d0801e020bd40030080115f03afa4805408033b901d7e4805a080ddfb0001988098,
  0x7b3070005e08011830bffdc806e0800a7b9d2068802e9874a400a2084443700016880363f891c023a06bc28000608008bf3b7fcc805c08052ff00211c80067fe3f80006340b44005e080314b0007e0802c09e3af1000008800c07ea10013e0210f4006608047c3003de880f40801c8b000d80810422f9a8018c11f1e0013217f26400360801b2f01f87081de1a6c34004e08015372bebe8801e01d7cc0002372428005a04cffc000608000c701bf6880ca02a6fc002608014bd001148805e2c65740032084ea7900015880280202f80024d537e00002080e4cd0007e48040164214045629f55002763347ac00140800d8102e6f480968d85f00006d1324c000a080359b020670803c08035410082c88030081616900022880240472500080080055725b790803c0846fcf0003c88042cc258400060800257009b988036,
  0x8002dd08005f300e1e50006080e3630036008014a754c8002e0b1d2c00060815fa10002d0805a080efad00021c803609f93000ba42e9c400301cf70400cc43257c00300800fa700d50c803e08038dd000538803a0c38ac00200807efb0002d4829e0eb0680278425e58023880c32801c408109db000c708036080116901b1048034080b64700846c8012081d8430000a8800c080094d13182080300a5fc0000e66fc9400340802b550ae9548042080045d00c0a88068081e44b000e98801208020fb0034cc80520800277006960802408004a33c1ab8802c4a3980003c08001c102b718806c08000b311f4d08042027e74003c08003470800509007605002aa3f160001c080abdd000dc880fe0bc70d900000481b60812a990006408610078f60003e080064d11cd14802209b760005c1258b800160ab187300000c8014080d39300010c8016089ec80014048e00000a08033fd00051c800e,
  0x83e78f000360802a08009430029f4801408469e1000064828208205ab0002e08042d767bc000a061ea8001808c86800081f88a80076080040fb5a4cc8066152d9000de11573401fa08001eb080025f01d3e1006a080114700168c80bc42e31400e408001512408ec801c0804b13001d7c80a205f910009e03f29c015a3275a0000e100011b01508c801e0b5655700000880480399b80028076638003c0801ca5008610801205c2a4001e080475d0030f0807e551cdc00da0803ec50049a08166080019900fb0480e0080025104949c807e0800a6f8d9a2883002a2de8009a53cbbc0038081b9dd0010c4806a0800107080061f012961006c0800b230a1898800250796400c6043bc80052080033b01203c80ae05d2e8002c0802da1000b2081020e522c00480806901002eac8030080628d0008fc800466e8a400120800125080028d05a54100060800dd34c9a4c80024eb0b00052,
  0x8007cf010800803c2832a8005a295a1c00121277d0002605acec005408084130013ac80780bc79400100800cb90d2f9c802a0d0db8014c0800bfb01eec0810001b540006e081c8df00013480343580a400084d47040070080003d4dbdf4807a4d9cd8061808071db001c788052080696b00d70480440801105000fd4800c01bcd4004605e0c8001a707e840040208ca4001a188990001e0237bc0034730464008a05f5c800180eab580024068880005a02001c004886a4a40002080142f000b98802e078b7c026408000b301770c8006ad44f80074062da003c0993a6000180808f5300deb0802208001c9090fcc802a0800abd0097c880360803ae500081c802c01e4ac002e466ed80020080048b0091788070080085daffc38807e60018c00e608554d700025080c008031430983f08058,
  0x9d3fa8004647fc0400080806fa30002e480343807e4001a0894c9d0000708034080006103c528803c08096a7000690802a080005902a63c802a0faba800388f1268001805cea80004100001f081f00804208019a9020e74802408011c50d9a1c803218f3d0000c08006bb002cf8803a10000670e2c5c800e08442070000e880902dd88800341e8520003c0801e2b070b48802625471c0028085a940150032ed40042a472e8001408003b901f7c0808483aae800a23a2ee401c29c72100604325968002611b60c001c08003f506bdb480302d00e4000c080018501188c80267e4ae0006a28cbcc0032081b9650000f88004741960003608004cf1c890c80c808014d5003a24802a05c1b000408ede50000e26e294003a0800047080006b0a758100261dbcdc00100b42f4004429533c00344286c40012,
  0x80035f005f38801c08000bf0b4870802abe0164002408007cf0748148054080008b0800119081a1500ce08189410000b0801608040df00218482101b1cd40014411d54001808079cd00023c802e08016db0ffe70800c6ca818006293991c00ca08000a305640083b408095ad0008b8811c1cebe00030334a00001c1c47a8001a0ae5d4000a080008b038880804a0800ceb00b8f48010080153700f48c8008228b6c002e0800c6102cca080480800dff004bf08050080142101ba3080a20802065036e8c83b20803109007038801a10858c0054373aa4018a080e609000dc880446f45500028080007108000950648c1004a0801a2f07a18c82f8675894000833f394002a0806c6501950880100803a8704f5d8801408002330ae01080460803c890007bc808408001370b2d34802a080ac370003d88006080c88f001b6c8086bfa290004c0fc19800aa080588d001ff4800432e4f4047c0c32f71000004801e,
  0x80017f08005f301798d00468b1538008c01d8a0004608005278647a4803c080100f22a2bc803803a7fc00283e6e8c000e0800b5124d7808096080028308405c806c08013d50011e4805401e57402b208003d1080041b017291000666fe5400520800d030228c08048085e465000030803c08151330003188012080016f00bdfc802a08394000061f307400180a08cc001e090f18008a3796ec029c08108050005b481b01fb574003009158c02a01f394c000a039a380020082418002e6b68a40012041358004208007512dd8fc8008087585d00016c803401dbec006c0804e9501740c806027cb7c0072038010002411e938004208002516421bc80060800259012b8880020800cfb0025ac803a2f4720006e08069430009ec8040080092b077fac81d65cf588003c08015490126a08004080094d288018803c08039b3000c60801808041f9005d308014,
  0x801885087ad480ae0cbeb000120800dc901bd8c80480de1140006080755f000630801403bab8007e5f135c000472eb44001a1df0f00054080016f00af48802408fd111000020819e03fa6c044e080867d00985883c208009d90021ec800c0800cf70caebc800a026da800180800da33bb8d8803808a51f30000b880587a84e80084081d7890004808014025ec800360a5934009c082a8db000b5c8006bcd7e8000408006d9184aa08030454440003008010852a7560800208005290d3b04803408013eb00a9d48006080ef8001e04a6dc0018334c8c001a09fda80022080ceb700168c806e08395d7000358814a8df2b400120800e2f02ebb081c0054150008a080070908007b50023ad00aad742d8000637f34c02b208026ad07a4388294bfa490011e080013d04a7cc800c266004000cd8de6c00060ef8f8004e08003a1015984802c,
  0x4c4dcc0108080202700240c80922cda40002e080041b9c084c8012080033d803ac08032081cd4100007c8024038cbc000416f77c007a16d168001c0ff66000960800b9303846c806603e9b803540800f53001440804441895800a8080359b00bf38800cb2c4b000c6025a3c008e080062b0b69b88032575594002808003a1005424806808008290da6b480960800815253b0880ae080044908004e10082f5020808016e1033c9c808608043cf0007008096083bfb10001ac80a013ded4002a5fc340001a08df2c003c06197c003a06daa000060801229073fec8038d733cc002208000a71039e0808c0809fa3001178803a08003290c4cec80068a8f8800140803ebf005de08040080166d03b9a08012084261f000564824e197120021c36f6c802b245851c010e0814e9d00110880365434e4000a0815c23000b28801808001d3100ea8804208063c10006fc8054,
  0x301d4000208000e9014d20805407eb68012004c8c8004806ced800880819783000ac88012080b56f001ca4804a180b6000780c7cd0015008009f7003790816e14ae44007c08007510275ac80368338500032080043f40147c800a083f6c50001c8801e0a4b44002a0874080030035ad8009c080038ba169d08426083e8bb0000b48030bc1c3c001e033d08001419c5e000400800a751f5f608062087b2c001e03476000b4080098f01718880160ef37c0098033764002e080000b080015d1a400100200f25c000061feaac00720a36be500001080460803d0d02550c8056038ff803582763a80044084f200006081cc8b00009480520802fd1000a508048081f849000720805c0e439800c6083598300009480a6080006d080010f5d393100021359ac00544dcc9c0004091c48f000024804a06bfc801e001be0800ca,
  0x80062f0ff6e080722ed93c0024080a04f006a048052920af00122195ecc009c7dc35c0060080048b0074448196080051702c17881980fe298002c080394d004d60800a0d6c740012448158005a053a0c0032086f959000050800c0812a4f0043e88048080b40d0002c880220826d2500027c801e080060702b1e8803c041670006e081097f0051448072d655900070568d7000f6080c7d500236484c8a637c4000ea74c08005e080c5fb0012548014080c71b0009a48048083caa300005c80060800b03683e18800c0ac0600066713bc40006d0ce38000c08027af009410801c1c5f48005c08012792264c0801c081c339001608800c08054df000f908032081da23000cc4801e0b0050000c0802b97000e98809a0978b1d000024801e081321f000108801a022c3c01500f8a5c00a819046c03580801f3900fd2c8032231e30006c08066290013a8806a,
  0x800f290028f88050081f90d0001e8831c080091d002be080f00807be900234081a40cf88800da478624010608011d72349d881aa23de1c00feae8f1800240c54e00078080004708002c506347100820b76240012059748001412ac60002418000074af10880b23d3e6c0006185598000208002f500850c802a27fa90000a0c2e2c00b6080753d0005b0851a91bdec002653e5500006085814d00004c8012303f200082083192b00005480bc08003350611848004083876500009c80c608019b1001e9080020c5fd400120808a49000748806408371e900012081c840f6b0001a0802501045014804c01ee4c00a2d3a880004eba0b1c006208014750c8da08004080009503b1d8c0260801549011594800408004bd080071f002fc5004e258558003008009a311c448803ea83e24003c0813369000d9c800a817bc0009e080c103007b5c80fa3bd99001b8,
  0x14252000460800a492bf95c808c0847f8300003480300800a9700e0248112082334b000c18814a0809215000714800e080d4690029a8804608019ab000c84808420a86400a83a434c0056033d580010080079fbff0b8806601a01c001437b4ac0016083235300019880f60fc33c0044080f6ad0011ec80be080580d0002b880482dd81800c00800c5b0092888008446ee800541ec980007ea607fc0018a9b1c4006a3adb800002080059302f014802a080da7d002308801c08004ff016b30800815266004601f6620021e0804a0f0051ac805808036e300783c80201a726c001e979498000cb486e0002e1a6db400541b3b1c00380833d9f0000648016b6bb00004e0693fc00120802e570330c0800208110c500017c801e080002f445c0080c00800cf1093680800a08063430020348030080007106d7f480300800355086eec801a09c942f0000088040,
  0x8018370167a880240881511000040808a08355030000948046419b2000080800aab005c3080580805a67002ca0802a8d2a0c0050088e47d000104817208027a7053b3880860824f850000a4804208000a7041bb8801608009a90762fc81c40800071032b1c8096080057700a59880720800a57187424801808183650001fc80160800b89002538804e082ed7500063c809c8a9dd400480840e3b000474800808001f308002c500cb7503ae5a5398005401a560002810002e300c8d0804a05720c008808027af000984809657a2c0004e08001bb69b484806c080062f00a8fc8194080092f001c9480fa0800277080098900621100180800493004c80800c1d3f58004e081213f00096c80060820f83000e40800625edec001e2b3d88017a0804e1901e3b480b608005ad0027388048080100f0fc118801205792c00180803ea10022ac831608006490289c881b21a546c004208181db000160808808007eb149970801208017092c96648018039564006e,
  0x844a9b0000c4801c01f5b40014674884019c0db1740062055300000c1c54d800420999a8900001480540dfcf4014e03672004ac100003b08000473e6a8940120834f1300016c804c08052a5005a54801408019ed01d99c8024080bcab00088c801803c094001ec85070005408a718003403c8a000360802e3f09e70c808608000e515a178800603010c001608000131936b080080216a0000408032150733c880300804b3100430880fc0804633047d00818c0801b370155e8801e080071f0075fc8066210a2000200716e0001c08006a1925d88805c0800dff006370801c0800c950215e8805a0802ac503c38480aa08a180d000050808e0800043080010f03cd8d010a7d804000720811f3900037480a8c9cd0400b411bdcc011808002a12a0c24828a0801733050320802a0c36f9f00000480460801003001c8082b8ae3db000ba2149ec00080802b1300acb4803a218bf80008,
  0x816f13000178800602192c0024cc02cc005a0804e0500f190804808de88f000020809c180db800060808617000d6c80400810a1100075c8020080005308e06c8040082ccd50000848026080002f080003d2152d1012a63d92c02460852f7300003081101b95f000f608031a9004d44829e0f93a800148cf140003c0800f59002828801208130cf00020c80100800971047844801e8ffe3800180801de102b038807a02e25c001c39ca8c025e241ef000188638800050080116300aae0809008046c700c8c0807e0ff2ec000608001b701f8f88012080794000c0f60bc0018056bc4000a08007cf0107b8807408003b900431081f003f390012e0524d4003a16fda0003e0e2034001601d898001a05eed40090080002515a42c805a081d1c50002b08004af0908001e1a12dc00020800bb900264880d608005b30052ec802c0c7ff9b0000048024,
  0x80788b00061880540883c9500003080060dd8ec00143fb77c001c08011c3006d2c803e3b35a8003c0800bb70171b08048080024107354080100d5d2000ea455d24008acee5780062080ac3900136485b80800133037c84800c08206d10000bc800a0818b4d0000a88006afe4d400080db07c007e0800709d420408046080026b0aa31c801a0800a8500190080280803f79001950805a52bf0c008c019b2c003c0801ddb00152c80be08058bd00483080f208025f706b1c480520811fed0042788044259ba000fa0688d4009c0803afd01b9fc8002080c9af00203080d602199c00b408001cf0148a4810875cabc001a9758c8003c05a7600078081b2530003d08004d98a68001a71d74c005408005e70060948156309b2003220801e070089f4803e080224b135f20802e0800eb71ca214805a0803cb500c7b0810e0815c130000b481da02d9c0008a8d654c001a,
  0x80de7700010880442fe720012a080556f00851481760800049080036d031461001c0830b80014080016701b440801294bc140016082be5f0000f08018080014b00e1c0805a080d96d000624803008000710d257c802403795c006e9afdd805c4080bfe1005e00802e080002b0800551060e65008a0800dc9123ed0803201a92c00340800ddb5d89dc80361b544800500801c2d001a98806c08005e70823a080760807c0700300c805c130b74001245765800341730d0007a08abb9300002c801008062ff01782c804e119a00005c08004c1011a5880e80817bbd00073880841436d000128283e4017a08002f5501a6883980802e7904f0d881ae08001c101692c8008080018d10c2bc81261594900030029ef000a8085b40005e1722cc0002080005303b80080101d91600066081350700027c800c031aac002408042dd003a5c8036083e065000048826a08004e100968480320800527003d70801c,
  0x80021d02d884800c0df81400120819e670006b880400800a130b3328800e08022b700315480360806f0d0012108006080568900073480240801bf7007d5c8064080092300bb5c8012cd2330005001b190000608051970062e480180801b410015ec80107181ac002c1081ac001208924e9000028827607eb6c01921d9918005a24346c00104a25b40074080da8d00022c80d0080468d01c464808a0805efd018d0881340801ad500ebd0807c080539f00adb88062080415900175c803c08a82650000648016387270003868f000004c4f450800b408001e7056a00800607c164002a080011b037260802408002ab0b39b8820408007e11c70108302080a247000184803a0800e1d008a7880300306d80030021558003c08001b72d95a080de0e8a9400c2080259f000d6080786649700006103114003c03670400480b4ebc0030c982f4006c0800b0333f674805e,
  0x46fb80118080078d002688801a031a3c00421072400018080017b03b2f080520813d150004ec80f008000c108002950fa08d000c080011b13118480304c638c004a0802033018d0080400800175080018512fa81009c02266800ae3daa0c00900801fe7060f9c80b0abcac400be0d66b0005408005d5145728805a03330c00480805dc70015e4808009a339300001c8148080044f0457a48066080097705095880081b5c38005a03a1ec003c13e854002202ab88000604a844003202744801a808009495fb99882b8080366d002148800808229a3000268801003c4f8000e0802629001e7c807e0800e210015d080822a4dac000e1748900018032de000420881607000074816c04605c0288080e1d100038480200807b19008dd4805a08001af019900806008010af046f408046da88b4011a08105f5000780803c080e6d5000438806eaa67ac00360713c00006,
  0x8b4f400180801c8b0011dc803c0fc984009e0801855095c18805a08004190475f4801e1a81c800e415b92000100800329006a808072080e0950020dc802a08000a7080015101dcb9006e08f4bbb00001480ca082b2250001c88096080312700048c807a0532180136082de1700017480e0048424012c08003ad0c06c4804c08004ff008d0c809c080014b0800209036bdd00d408084f7004acc808a06a888026e0800373030f9c8030083f75d00003c801e080066503435082d2090c14003a08004e102a0a880142d4d3000940801af3001848800e080e5a300032c808a08000a318edb880124d9ec401080800049069b44802e08004c70066d88108084c963000048801229c5d4001801d49c00381a629c004008047a5010494800e2e32e8008404f8d000dc08b6ad90000788086080028700b86c81542a714c011c08000a702c62c800a081bda900148880380801aab004f2880c60ea64c01aa0804b4900de888270,
  0x8036590005d0800602b494002c080434f00047c80040800c6d00252c80140800d1f01ad94802498dcdc004c0800d874e6aec8068081604f000a048010c927b400ea15cc18001408385070002f08028307200009c037398013808013690028388128086aa030000f8848408050fb002100810e1a37fc011c18795400065c24e0001c0236e80024080059f0c7fe080060801a21005a9c803208033fd0005b08010ab3ab0000c08000e508002bd0105d9002a05d4a40050086b7c50000ac8004080010d16563c802008006f104aefc80a0bacd2c00aa043468008266411c000208011e70018e0801e080067f06ed2c80b208001fd00e100800e0802b3f001f8482b222c28000889d62f000620f47fc0066080335b0042e0808a080dd9b00034c829a08087710075988240080006705b888800a3682ec0018080a75900db6c803605833800325c8d740028b73c3c003c,
  0x8001d30800287024e31004c892d5800200800cb90018f8800a0800277148bcc80380801a0502048c809a07182000120800c7300f30c800e0ebb20011e083d57900047480cc080151706b22c833c080046300a164800208000f10184f0801edb9d4c009a0d1520008cd4a5380192081b979001b44800408970af00009c806ece03c00012b76d0c00a630159000c03f903000d499035800fa086e093000024801e0803eb90194e8801a0837c070003a4802e4bd128001a08000a302308c801208392690000b0802a01a054001c08237970005348042080003d080009d126001002615c59c007e080281f001d08828608007270084848108080138106e91c82340e094c0026020008002a08014e3001774802401970c00062021c000dc347b3800bc3846d002c404cb08000c080f8b30054d080c402a7c8005002cf78002a0821eab00008c800a08008bd013ce08018,
  0x80dbc70011548546080587b000d4080c626de1401261d5828004233c37c001c04359c000c0842c4003c0800347018a748096080e135000690800e080049d02b47480060efe48006c09e8d0007c08022910abbb88014045a300006b8c56400460801a7b003558800608003fd07b6848006080006108000bf02dd21002631e65c001601fc9800ae08032f900d344800e3898d0000408003b3009fa880087da668005209086400de080062f00a218836005d55801e00802d3b0a069881ec03af200158049030006c1316c80006025114006608002230ee48080700800a85046ce0803808005e7019f70802a18b294001e020620000c035ca8000c,
]

theorem S0 : RSFrame.seg 52065065000000 52065065997482 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014510400004414014500104504010010510504510414104110514514404110510114110114114110414514414510514104414400114404110514514014514514404414514504514414555155554515555555555555515515455551545555555514555545515555515511555514555554551514555555454555555515555514554555555555551554555555555555515555555555555555555555555555555555555555555555555555555455555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065064991808 0x0 D0 7585 = true := by decide +kernel

theorem F : RSFrame.finOK 52065065000000 52065066000000 52065065997482 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014510400004414014500104504010010510504510414104110514514404110510114110114114110414514414510514104414400114404110514514014514514404414514504514414555155554515555555555555515515455551545555555514555545515555515511555514555554551514555555454555555515555514554555555555551554555555555555515555555555555555555555555555555555555555555555555555555455555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065065 * 1000000 ≤ n → n < 52065066 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065065000000 52065064991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065065 <= b) (hhi : b < 52065066) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065065 52065066 RSData.cov b hb hlo hhi
