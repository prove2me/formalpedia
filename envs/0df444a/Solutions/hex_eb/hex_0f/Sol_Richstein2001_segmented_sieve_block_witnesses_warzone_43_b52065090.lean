-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065090
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:26:44.552591+00:00
-- url     : https://prove2.me/submissions/f5909a2b-9aad-434a-b120-44a1dcf0a7e4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065090. Every even n in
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
  0x800191203fa0801808049df002010804a6d6f6c002e084b86f000300806201c66c000650711000060812f4f000c148042082e75d0000a0804ed01c0c00a2080030106bbc080de2e85d4031836b02c04fe0823a670009b8800a0812a63000e04802a029f100012473b4400120800151017fe880362a4ecc0024031e0c0026c647780016a29e64003008134bf00033c804208000f102ce388054698a30002a080002508001af0c6ffd00080800295010db480220b9418000222b0440004b3be3c005c04075400480432d4004c0822f990002dc80540dd6f4005c097c3c009a03de4800180c70f8004e080275f000b0480080803d7501f3e480100e9d9c000e1a939000100234f0009c198228001808026cb000b28800eaef724001e0735b0001830f76000100800097024c0080484f8990153c,
  0x11da24003435d9fc00bc080425b00056c808403c164000a080029519285880140229d000300806781000dd0806008b75002f808005ab0308a082de9a859c003a080028d0519f0802c08043bd010118800a398484003c080919d00aeb4808608026ad000b0080c00824d31000280803c080004f08001e70c717900120b663c0072701e000052179d0c000608265550000f080200632b000b20c3c6c00302bd1fc003607e0600008143c50000a081e5170001a4803603c51000d208001cf00ed9c802c5a9c94014e0800923003588820008058d3000d18809a080a141001434835601b1280034080392f009d50812003c7b00038c4abc0003408002390888d8805c347f20001208064a3001a54805a2c50d8003c0800be900299080123701bc000a3757c80006080065300933c805408008bf2a7f14802a080036d0f6f90803c0b7b88003c,
  0x92fde0006008086000067a00b4007e08007c302c3f8805440df9000ba08132970019b481ec0803f3d001424801208001010f2800800c04aae800280800ceb00f1f8807408000b3028e508018177080001c26086800960802e7f02970c804401ff34002a08002f500f140805e16be340014384724002415a2d4001202159000640813f27000828802a019a640066080025f9cd4288048081fba7000c18800608007570e79b48012096a6800988797180004089157700009080380800313057da080187e57b000a0080df5b000390800608005a700803480a40db0ac00d007a0c402cc02558c00e8038e8c00c001db5c002a080189d001b0080bc02ab6800421992c400780800fa3077dec80ac085706500003c803c08057a1001f2c80a81309a4005a08068b1003cc08014096248007e080684500212c80e273f5780002,
  0x19e3000fc087c261000078815e0800101017fd480963eb570009a0801549006bdc81141fc6ec005c0802a6501a744806a02aac80264080079d1ba260802008091f300f220808e30881400e407a304012e0801e49003860803605a56c001e19ac38000a0809f3700ab9c800c1a80ec0054080036d47fa3c801a59cf90006c08007b5055da8803408003df077d3080260d6d5c00900b006c01f20835bed0006e0819214a1940052080db3b000948810801d118018c0801091022ad0817a08015c500204c801a2fdce8001808023270517188012060964000c080032b8fdb5c803a2f3a7800081a0a380024080374f01e8508040080082702fa90802a080025f014334801e08000350549c0804420dab8007e0802b1300223c80540cc6340088080267b001ac4803c080092500f9b481b63bdde0021c08213850000d8806e0ab7f4004e08026050163f08048,
  0x800277bf4c84802c07f27c00360a6250006a08172d50017dc8060028bb4004e01f380003c09658ef0000188002081297f00199c804c0800281010af4804e1ba05000182791e0003c03778800420823efd000444801404174c00220808f4b00de18801e08010f103f8dc801e08001dfb280c080b0080121d0095e080cc0b994800ee73d4e404a00801ff301c3348028080006b08003b902175d004a08004c10068c88034080d0850005a080300800427c7530080189c3a50000c0800f47006438800e32740c001ed011e0000c0df59800220802861003a8c8044094ff1100001c8012074978002208213400a40c6e241000004815a02407801be1d3f44008408492fb000454800a0800191954d80802408000df060d08803c1563c00002080751f00d78c800c08a411300001c803c08046cf004084801c091c6b300003c803265d290001c0800335008dd88038082d833000298807c,
  0x822549000b70801a0241fc056a0807a2d0042e880100807e29000618803c081f5af0002d080141dcc48003a06a4f4002a080118305d48080540930ed1000018820c1bacc00018020450003008002870a51908058081ba090001808054080016f015138802442ba900018080e417003f6080380800e5d00bcb0805a033e6c0028082cb3300042c807808014e70c1ecc805008007510ce96c80100801c090a5ef4802408023950378fc8048138474001e0803cf7009cd880120218f4002c080135700fdcc802e0800b99004fb080200800aa9005710805a101e4c01920846d87000058809c2a8000005e0804eb500d8e4808a0804cf1012bd0800c6eac780024d17810003e2e5de4001608d231d00001885040ec6a0001a4e9a54001006534c004a0800527044be8806402e650008c0809031000e68806c66f880001c0800a9700ead880020796840016a8cd0800d2,
  0x800241007a0c806608e1c0b000050803a080024b034764802a0808261000ac8802a13004400560800ef902eef8800408441df0000c0805a0810e070027fc80080803a4b0037b480481a350c002808190d300015c80f80801a211a7a848046429960000c06af380008080ce210009388018081bd0d000e48801204b31c002a080175d013b10810e080003d20e90486b208007f7004530800e6fe71400824e37500008a848a000224d421c001a08bea99000028800a03cce400aa0803cd10051408012080010f065944805255354800487edb480008052828000c5b4cc0001c08032b30160f8803c0824dc30000f080120a7ba400200638e400120924cfd00003880ac08016db00cf30806c0809883005358800e08346030005cc8052080006b04b9a8807208010fd188a9c80ec0800455016ab4803008041f900079c80460800655002c70800c080023b025e48802c08000530d888080220cd1c40096,
  0x80042d031cd4800c0806be100108c80322379d00010080010d080017504731100020808ad100e78c804c08004fd02b53c804a5c18c0007e0800c25523454802201da00002a0800b9300c324803808001f700b5cc800c080019108f5b4803c104524005a08266a7000338802e0800fa71afa0c80b4212cf404800818d3100012c800c4d3f1c00566db0d00040085d14500003080d83a0a400002b3be4c0274080a8b5002b44800c831a4400120800d0100a3f8805c44d9a0002208000df07100480240800a39014dfc80440896e450000348006080227f007f40809c090f38001cd80a50002c08013370b41888030a9cbf80028080010108002cf046849000203ea5c001008008f5259794804a1000119706ab0801e3df12c0066080d63100054880e408443650001c0800601f6540034019b54023cb6cb54019c0804f2d002acc807808013c3004b248026198c20002e0ccb040014,
  0x75fe4006c081a8e1000144805c080022d01976c800a21c7f80008142fe800460800277067434801e0803ebd033e7080142e5d78003c2dfef0001e080e17100092c804608005d585d95880546bb9e0004e0800493005e748044089d4c00ac0800fbb25f8b481f401ee2404fe08030a3001dc0802e08007f7002dcc802c0805e570016c4801608001390fd7a080029dafa40064080006d080026b1c9d350056086a83b0001d8802a080017508323480940803c4f02d774803c0341f4001e0800905002c28802008003ad00ec68803002f81800b808004e118b9e880320801e8f001fe480a80804a41001f0480400800c610138848090390144002a080021d058200804808002e7019a70817415340800c2083a2fb00007c82d40271bc00b6551870009051fa10029a0801f01000dcc80244e45440022284fd000802ee1f000100515d000242715480030cdc278001e,
  0x80585b016030822606345c003008009a305d75c80e608044c900a7788072086bd670001fc805a080e915000bc0804c0800cbb19fe1881081e2a18010a08012790028cc807c08098e3008e8c806038289c004829951400200803df300097c806a110028005608d685500007c80243303740046080274d000f7880660576b4012e080166d08e4808172080026b0064d483063b4330006608001071e57e48014a68ed4001608000d308000e3207db100084c8e20003c0800e9b6f3718801c0803e87028b308020259310001883bac0006c0b13fe100000880760800dbd001b6c80ea080121f014cb8811601e10c00700800097080015b0e15ad014014e43c009608018c7011bd0800408006791c12c8805408004490267c080480800c2f00471080c80801a870009e08088080019100dc5080200715900016080183b000cfc804a08764f50000708036081d5ff0001b48492046880002a080008b0e0a1c809a08b47ff0000188066,
  0x8007bbaea73483a4080003b080024b1f9e4d0028db1adc00204c0a14000a080397d001ec080140a94e09000008800c08002b312a100804608006c5004d04802408004bd00774c80c0080f0e300053483a8510d1400ae378000003e066fdc001e080d8d70005f8806008005d100c0f8805408041ef01b6a0805e080035f01a724801401ff24004008053870036848012080092b375078802638ce0c008eac161000c252a4c400ba02712801a8080c4d30002e880383e7b78001628f9d400840980f400142f8d2c005a0801981002c988094080074b03b70081400830661000980800a080100f008874806204f088003c08045110061d08102246a3c011406dc4c02080800db7013a0481aa16ab2000080800a81002a70800a5e8474000608000bf0800425048cf1001a05909c00181f2604002204c878000e0800c5b0014ec805808008dd6c8d2480900802d4d0018b48146,
  0x635a28000c9ef8300010080009514aa508032080065500ab2c80a809b5c9500001c8046714f900006ccc36c000808fa09700001c800c08010f303af9c80100800067938c1c802608072670118d0805a812654002e28e30000e0852ec001c808008cb010c3080ee080025f04d94c8020080d199007d0c801c023034003209a028007e08001fd0484b4806a106518002634c48c035a080022d01439880e422ab600090c607c0003a41ee0c000c0800f7f03d2248006080085d6e2848805a0801e25007b6c8056080b4c10003b88010149088003203021400160aa658002a13ee3400c67ed36800504323880028080189b062e38801e0805f63017e14806c55053c000cb3f94c00f6be7f700002c292dc0066080444501fee0802e0804223005ae4803c080187727ff0c80060815c79000300807e08004190fb0048068080136d0015dc8004,
  0x800295009bc08006080d96f005f8c80960823480004466380003832203000dc080373f002e68801e04fca4005034c114003a12be08021213589c02d6080e453002048801c080db17004200801203f4bc005c086d47b00002c807608d1e310000788048080229f02a0d8807a080360700938c8028080aefd0008c4801a080662901ff90801642f0b4002a080163d00741080240261d80032080042701b04480543da9cc009a10b01800240800065080009524e76100d20800c892ea76c80540800527007c5c8146080144d002038806408017ff04dac0808a701e8c007e0800335085350800e336c94002a08b18e9000040817801f1d0019206a3a4006e08234b900017080300814281003890802a0314cc001c08001cd08004b100eb8d00b4062bec008a4e9d98008408106c7005460824cd08a38001ac08464001808001c1080031d009b85009c081767d001474805e09efd000a4,
  0x800a97c634a0801c08069d3002b68801808023f309f6d880309b22d800c203854c00420802d4d08e99080300806ceb0003d0802a39128c029824e88c003225f028004c0c30f0002c02e40801f83bb838005408001d3056bc081140811e730004a880cc021c800060466240000408001cd0097088024080614b013710801808000df06ccc08008082e30f00005080404bc87000600800e5700933081fe080022300b4b4804808005170074dc80060655080024034b90006e043aa40004271ecc04f80847873000294804808005cf00267c8042082b9b500028880240800fad044b20802c17f0180006204344002401a89c007022e4ec00440804d2f005dac80580803085067fec806e0800a8b16dec080060807dbf000dc4804208000675d44908058082265b000c0080140a541a70000088078080107b003fb88054080327500224080240825bcd00030880480cbea80054,
  0x6bd24001a9d67f000c0071dd0002e080013700fef4809004b54c004e08002dd00bec88014083a9af0001908076080b3f90094148018aad30c00320802c810012d0802e080d5b50007a4801a092bd43000020802808006d300db30805a02297400300800061028e54800808092cb0010cc80220800dd3002538801e5f0ebc000e0829d77000070804653e0d4000ec9b1f800b208ee67500003c802008b23ff00001c802a08e9f95000070802e082159b0000b480960e36e80054080008919494080c808016bd0cb330801c06f61800c008001f704e0d88042080332f0215ac80aa080258105eba080d00800107080044300d80103de0e403c0192774660000e0801069232c648012081861f0010608030080919d0002808016cb0064004208df6d500003080380800e1d33bb60801808516b9000110800c08008ef003e08807202c7dc00100800ec352a7248020163234001e08052090005d88024082aec30005b08138,
  0x4c2a20001808001bb00abf0801a6c02b400b4081b3e9000104818a15e94000140800f6700672882860805c2f006a2c80660734400080081714d0006408012027df400a6057db000c21c450c000408060650005c48012080000d08003f54a28610008080552b0053908034080317f05e03880023cca24002a08393000240ed968000c08004fd0076f080286a42200060080001f1ba7a08038081d491001490805e080004705c64c82fa1737c0021e080700f0003dc81de3134b8023a057954006c03ceac003208014a1003988802a0804c0f004e3480300adce4002a29941000220801dd7014b74802416a544000e08013c300f54880060824ec500067c80360801cb5000f70807808000831f12008028085bcc10000908018080010d05178080245967180008080a421002db88006b62db4009a3bff28027256e87c01a40fece40408a389dc0004,
  0x80017501287c803009558c0048336abc02840ff00400360b81f80010080036d007818805401db2000060812db70004a48044080575f003224802a08012df05ec48800605a0dc00462c15a0004e3041dc000608043ed037368804e08003f501a94c809c2ad07400360251b80008100001d97aa68803a080095500429c800c2d5f64002a035d4800600804bb3000ee8803e2ab944001c96dd64008608005d51ac2a881000bdf1800f00811a1f0008288150080860f004c0880e00a4e4a300000880182bf1f800c6081d1970002bc80d2024d88011809166800d20808fe100396c80140800be90e0c2c8058080017b08001a30416c50014080546d00b85480240d601c00060800a1305bf40803602221c009008000e30b2024808e0801d8000e022c84008208163430017b8806c08012d11a33a0823c3ffb08009c057710000a08014452b8054801e,
  0x805d7900034c836c28b1dc00ba0539c000221000125cff4bc80780800c2546b24c80f679bd20009e0904a25000044800a080016103b730803096fe1000680805e2d000260804e0fcba4001c7fedec01860801a2101464081b6153654001a8786e000284878f00086080510d0023cc80640800f31515eec800e02306000060815151000fbc80d801f97c000403759c02641c596c01bc08000c72abacc808a238f68000808036f7001bf8801e082a4d900008c805425e4cc000608003470800829006ce9000c46e9d0000c3f2468005e080bc33000eac806eba1400001608000b5080038f05f1cd000208000c1197b3080a20806db10023fc801e08054d1003f1080280800b9904c200801208003ad008a54807a0ab2f8001268fa2c006408003a17ed04481e80802b7b0029a482da877c3801340196d001080b7e00000636c29c002401a18c0010,
  0x19950016aa1d83c001c08000d303cb94802a0800be1a3bd5080ba03c0b40018082329f000ccc805a080026b08f0888042080034700585c80020800b570083508016080064d03dc74806001ce6c004e081d1310001c8804208006bb01491c82240837f8d00007480603c766c003c083a20d000454805a0abeb0005a03c3f40040a29f0c00b05c8fe4000a06b808003808000fbbacb6880180836d4300032880400f2cb8003e174f7c00427841780004ce79c0000e080300d0015ec809a1000b0003c083f49d0000a880381c0e38000a33cbf4002a2693a000800889ff900002081600800c9d00276080182dfd500026c86bcc002e0811d3b000318828e363b0400423920b8004808000d31a67d8802c08005270170808024b2d978000408536ef000030802c4919a8004008162d10000a88026080dcb50001cc804e140ad00072,
  0x81267d00049c803408002f9c03d44800c0817dfb000eac802cce5ba400040801fe102f2a480c815901c0070204d5c00243c981c008c080094d0131b4801c08002690186cc80ce084d7e300006880a00373c8001201a6c4002a31e1800030080017b27816080120805c7d0070bc80206b0a4c000c080b0b1000164804e0822ddb0002488240c88f7800f0080051501f7d8841a4ada4c011408012b50028e480045e812c00a214af00003c08000ad02c178801265f094000c0803eef003174805408018eb0c4f8c806c5a7644001e080a8a90001508020b7edb00006080048b0bd95c803c0800b2d13ba64803a0948a8004a03dd4400300876f5d0000dc801c091be4003e08017950113f0803a483a74000c0801ab10d6d94807a08003592aa250804c0994c8000c080008b0fac80803627a26c001a0830479000460805208007bb014b4482e41f1f240172,
  0x812ea7002794805808019a314f67c802a080010f1908f0802a080067f2bf46480260807bfd000b50803408055f30161888092080037701104480460800281008b3880680804847006b38807e08003fb7ca1dc800ab1a2d8003e08011a1003bb481aa080328d005728839c026470001c0800b151303f8806608020e7000dec800805c3b4001662d7500120019b9000cc1db0380060082d17f00007880d40800a57001af080f608006850091cc801008011f50ab714801a0815ed100023080e441cc980052043ddc002014b6cc002a154f7000460802fc300e42480060821a09000078800cb22fc00042080135d07c8cc80b408a40b100006c8084080685d0006cc80300308640002d40698005e080025f1bc2dc80545eb624001423d65c015608001f7032c3080fa080119b187af481e0080a3510001a481983eafcc0002033388004008021a1015138804408011270592c080a00802615002e808062,
  0x8b52000280801ba700d35080440782f8000408000970d1dc08036080281b0705cc801e0804e53025638801e20316c002a068da8003e02a98c010208003c744f5e880a8080cb050086c880360657740042473ed8002a1cd46400c060f13c005808583c100003c801e0305e8020008016970b144880420809c7f0014cc82dc3cf06402a0023e8400846e68840028081a663000b648096aa203800540801dc5003ba080180801fa503105080120867f3700003c80440be4ce900000480221e5940002a080260b007944800608001330800209015ea100660822ed7000f2480423f9ab00066080acab005d0c80201e604c002a855130009c01de4801b608014d5005404828608000b504e6008018080060d0307b0800e554adc00460ed078000258648c00b4094a8ff00001c827a0802e2d0204a880140801da5000920802208000ef080014b01013500fc130c740008,
  0x807a57000234804a03f320001205fe9c00520800295011da8805c02fae00024080006121f548805e66a3d4005014518400580bb20c000cc0542400bc100002b08000354346ed02ee035c2000fc033aa8000a01d12400240801ec701dc7c800c0385d4001e73c48800da0821cc100049c80460800161023b68801e0800cb31693ec806608538b50000908084d0a148003802d39800f00802ac500f7588220b669e8003c08009a90239a080140802be706cce8802e0543e400960800ceb6b3910802002abf0001e2bb1cc004c08001f3022f8c805403b10c00380802e97008504817402491400520802441000828803c08007cd026b808026080403f000d84803c1cab9c00ea08026050047c880403d0908002c0802735034ed081841c6e4800f0305958051c0800139014bb080241e96180014080068500ba80802407ffa8000c,
  0x801ead001170802a081c3c006202b16800640800e7d2c36d0804ed8912c0066080009503ca38802008000c50f39288054080d6bd004e4080340806e950046c88026b11564002e242f10011c36ff0801b00806c970002088156080079d06e674815a0f91f8019e082a90b00005480200ea38c00940800e3500312c800c1ba14c004a08005770028e8805a080a1e30004cc8060020804004c25b5ac00140840d2700026c803a080038f015840801e0800653860dcc800c08001cf57015c800e086d1270000b0800603e4a400340800cf124657c808c0681a401cc08fc940290038c3c007888cc94004c08035410683ac803802d6040046080148d05a9d8802008011630155a8803406dfe00012080d1b1004cd480240804b4303a2e480b608037f3006e78823a6b8a8c01ea0801343008ac080180806283003d5080060d8234004a08229810002f08018083d7f50000408046,
  0x6d70640008080004308002a104a45d00665174c0001c0274980084303a80005602ec6401260800ad9016478801c0803a87023550800cd5e598008c08005f337a4e080e8080309102ccd080cc029d4800200e6de8006c0826045000260812601ba84005208011d1004e9081500e1e10003005ff70002c01a6380094080179f003930814a0804f3f000fb482a00810b5b00126c803810942c00ea0802d1d0009c8800c080045d00700080280800761013170804a0800e7105474c802a0802ce302c94880180802c090028a880042d7590001e08005f3019fec800664f8d80090080010f08003f100f229002c1c9d90004e08003e503253c807208005e700509080580b0fa0048808013ff041fb0806c0800c5f00db88800a29106c004e02a9d8002008046030131c880764db47c022808040f900056480cc08074390009cc80082d15c4001e08009a90018588084087a5cd0000208058,
  0x10d4d8000c0800161019d708044093668005a1d3edc0052d60fb0000e01f9940040082a45d00086480320819f03000130803417e7880002d419c4000c080422f002ac480360800125030da080040c187800a80801a170075a8804808032a7034458808a0802c770986ac823a080244301b99082ee02ad14000e0825aa7000068803601e3140006068a40003c0804e05004be8803a72281400660823f93000798803251ea5c001218b600002408017b3064b38801e101d4c001859c5ac004208cd88000c08023a70007d08052084f3eb00009c8048080028d02910c80083b3e6400d20438f80178080d48d005838805603e3bc00640800f950e6a6c8248082d0ef000304802e0b4c1800560883e930000648388080040f0ec22c800807019c002825e1d4005008038530004ac806a08003df0042a8805c08006410459708030a696d0009a,
  0xbb6690001c0cce88044c02f200004c08000b302305880540800eed04aac080080744500004031ea800364e4d940002080031d00543880280800335027d0880800808aa3000ce88034080006d04d580802c0802a25003b78807208025ab01b2fc804857911c003608040b700ba288004080041b01dac0802a08004d55ce20c805a080357b05b9c8802c0471e0001e080036d09e30c809a1ce69000fc08002510e6b68801e08703c024e08005956c3c20801c0802ae301fb1880380383f8001c08005ad05c0408030080044f128d6080140800c9500b2e8807208000a38110848024080060d02272c802a0807d3300047880520ca20c0120c1a0f400b6081abcd000b3883700803d1b040b1880500804ea1007d68802205e0d4001a08017cb11f1d080cc069548003c415220000c28e178003008b25bf000088800a03bdcc001e03d09800204e8518009408066eb006cf08294,
  0x8ef5c02121f418002e0080017f146f40802608015430040e4802402a9dc00400c85a4001e0801d3f1b26108020080033d36ab50800a0800241011ae4802a0800af3012f78802408028bd001f80803e0841b790001f480160800277024df8809e0800ab500512c80180810d0f000b44806008002870ffe248076080023305ff4080240d67e8009c29f04001c4081b4a30000b8825805fa8801740818df70001a08018b080d00246080082901a48c8022080a2b3000a2080d808009ad1e177080660a8b5fb00000c80380871f2d000034801808b6fe70000a4801210252000040804289014928801202bd1c00264d3ca8001802f138002e080020b009d44808438a6fc00120803199001d10800c0800815001c3880806d2068003a7a23a40092082826100010080460804c01014f94833008006df100dc4808408158ad0023ac803c7b5cac00aa0b714000126fca0c0018080ae4f00079c810e,
  0x1b88c000405f034002c08013ff004064800c0807f1900517c808208005cf072df880720231240042080027700e100804a0883940028441aa40104080bbcf0029ec803608072110037d880ac026f7000d40833a7300029880ba0801cb70015748006080235907f7c8801008002dd00e8f8808a0973fb100000c810802d60c026c0801ce1000e5480ca080236b0006488006034f4400360800083157b00806208002e700bbf4801e01e4000118055a7000f008004190edf9080ce13e37400f00448c400108318f4006e6014480064080df3300015080300f8190007a0a84340036080083302e4b080f022661000a60800161a89354802c08016f900b44480360803c65000700803008019511e6220809008007d313be808010080055148a260803c0800fd1073fc88012431d840084081880500021c800c03e07c0042028ce00066080636d00038482780f50440160,
  0x171cfc005c08000c7092a44803a080050905a04880aa080169f00476c80060809da5003bf8804c080004f1700d0802408008e900205880660807dbd010d1c81d608007c911e69080a00807a1b00021080621bf65c001e080074502d9b080a808024670e530081fe08000ef06f07483b8080189b0f452480540800595037d1c800e02e0300024080348b000688801e080697101cec48028d55a6c0006067890002c85ebc8004c0f0f0000321c3054000a065b08005408f074f0000608026084ac1100027480c608005cbbff97881cc0a3c50000c0800fd3000ee8803c08005a78468a080020824adf0007b4807c084a13d000054801a0d2f70001035dbd0002c08010b10035f880280594a8003008000c7049ab880600832dbf00013880fe491b94006a0462d800200802a1d01641880226a8504008c0820d2b0000948022080843b00091881bc08068ed017ee08104080089b0a4ab88118b5f3080242,
  0x80004f08000e3074185002c07230400362d5fd800480803bff00a86880dc6bbfb00078080015b291d20810e080575f00d3bc80c8080010f01f93483fa08000c1080060702ed41028a08177a700059c8082041928003057d758001e080002f08001fd0d9e5500360800425003ea0801a08046c7005564800a08011a10561a8800c080a1c5000cc08002b4640c000601dbf0005a08e72b900006480f005dbec00826dd7d8001e276d5c0002909988005807af5800180801549000b28804203c12c00d4080e27500677c80f608015670027e08034080dfd50008e8801e0288fc000810816c0052080004f08000a3d81879010e0822045000ec4801408006d92a83fc807c03c5f401b80756a402b608005ab13e8d0815008089f5001a1080f0023790002608016932845e4804e080dc9d0021988004d00800001a0808957003994802a08009f7001f78800c0800653325f60800a06c564004e0800083270570801e,
  0x8000fb00e8b0805a623454000608007cf0098d0800e7c1e1c001c080201d0331748012080010101a1a8805c0801bd9004b4080ac080279d002c58800e0804faf000574804808000df0800259012afd004e0802285003fe080d63a26e400e60800265009698820a080004708a56c809c707614027a234b5800120802ed30017dc80661d13d800740801163007f3080be080004f0bf61c8068096bb4009a0800f25006b10802402cec80030134298001a082ca1300025c8040080ec5d00161480560853e9d0001a8806a08000352d88bcc04a080083f006a608048611930000c2a3c680078080affd0005f881140802fed000ee083cc080103d001838801c080c93d0014d0802408000e913f8d8802608001a306aeac80883a8c24000e0196f0004c09b1411000018800c08001c90088e080088fb4900006080059325b26c80109ae1ec0014b3d88c003a3c1638005a5289fc003e1c04a8005e,
  0x817f9f00021c8032248b28001c01f9e0006e08951a1000034800a080ff7f0003f0809c0a8d980018080111501fcc8800c0ad430002a019c2c002a41527800c803f96800587a9448003207fcdc029401a33c00b208cf80b00007880180800049080012506f3790006065c34004e08027770deb4080361ec0fc00b00751cc00ca08003d7219c60814a2f727c01e0100008920592c80c608083b9003300801808041ef0003f0806603caa40056080223102c1c8803630589c0054094a3c000698ce88001e080146b003e2c8004026874001a03fc40001c057e58003e028e340024087138900008c813811d9dc017405b58c043c226bb400540804091000cfc804408001d32de114805808287230008c48018022a1c0032092f8000061fe394006a08052810004e080081fb610006c2d51680004,
  0x100001f080009d3a2ed1007443bcb8006a080165516eedc8084053274010e080022304c65088040800943919668801405f840005e080687100f59480320801087018820800438b6380030080626500c3788008080021d0231f8802a08001b71e355c8028081237f000a8c800835effc000c0a38f40016080055d002970808008001f3020f3080040800a6711e968800618f27c00020804705012518800c08005b300b200801e0800277ab7ed4802e080028d0071e880200bc2b80154081a9d5000180803208078dd00c53c801c025a94003022a9c40048080495500099c800e080e56d004658802e17631c01522f372804f20c6e80f000004810e01d0680018cd7db8002e080152b01df64801a17ced8001c0816f2d0013208006031854000622e228005aa8035400b408005f302e0a480265505e0002e08010390017f480362e9098012e08050a10142e480300802c770018a48070,
  0x804b6d000450800808009f7014d2080469bfd84001e0800d850a69c8806c0801093002700802aa77f24006c0469d401a4080083f062c3481744f0524005a08030950004b0806603b3dc017a0825f810000f0800202264c0048d3e3ec00181435240018086c30b00016480820809445008b68801e0801da7005d3c80321d23a800705fe9f800240802cb30040b0803c01a56800620800d3d002aa48022080096b008fd08044080010d1e4df8806c312f10002a080baa3000eec8030082fd1d00072480a208004ff003098847801c7e800300801d21088d2880b00802eb7033b3880ea531f8c003a080048100b5e0804e4ece340024087ae3700006c80c802fbb40010061b0c00300801c2d06b3ac801408023a700095c80706dfca400140801085034c4c80dc080127900369c811a0800043080013397c351000662fd84000e027728001249f994001808011450209b48022,
  0x800191014810815008006472d7b7080220803079002604812808034bb0013248012058928001e080061107ca8c802e0800683003ba080140800f07005b58807c94f2c00018080006b08a51080a815fcc00066085707300005481ca08271510000a0821c08030b904bb188054089c69b000080811e080c9af00012c8090080047f0eca3c80307964dc021e080229f000da880b2579c6c0006080bd6700022880060802327000f24807408009a30e851c80300965a40006c5f038001c08011a500138080380ed7d0002e172b9c00869442e80054080002f978200833c09ef98001e080007f06764c809a0804739007ab8802c08001375e6f40804008001751599c0800801c750000a0801b91003cb4801e1b40e0001e08492670000b4800c08000b30ddf1c80b6098c017000020819008000610828008012080098f0b15f48014a8fa64001208161d700037080160801645091704803008110d7000654800e04dd88001c,
  0x816bb9001e64800c0826fc3000afc803496c3cc003003d23c00147e9d54002e02fb38003804244800ae08000a7080015b1578ad00c0074c84005e080026b01b1b080080800c830037c0801608030a30019ec801819e924000e080016f00cdb880340802c6900af20800608016eb0014648002080955f0060b080107279b000de080012505fdfc800e08062a500a288801c038ee0000c0801139015ee8806e0204140022545328001e0a9914005a75b8c800683125a8005808002579f18488020084f3970000688016084644500020480441081240010022e3c00d208026650aecc08060036c0000d2c81b4c0018089439700008483f80801d4b007c7c8082151a88001240341c00120db33000301bd8f000860803f3700f59c8028040374001e0820a890003a880146e02f000161b77dc0038ba5e3c003003aff40042,
  0x7f620c000e0800eb714fbd8803c1ced70002401d51800f601d254007c080247d0022d480267bc008000a08009490addfc800608005d5004a58801e080cea700467480920b6fb5900000880120800a9f00219480280677ac003e303e08003004c768001208006b900c22480ae0802b3f03bcf88202083b9ad00051c816e08007570fa9c880180800ab52f37788020061148000c03a7e000b40806809001f48808221ed6c01be14f4b802da080013d23cd6c80420a4640001208029c30009b4804208000bfc42f7880500800ec3001ac8802e0801bc50058ec80380800dab043184803a080023b008f28801a04051c003008184f3000d548030022aec001c05115c008608004ff019180806c08004a9003e0880280809c2300a7588156080017528aed480e60805aa900d220804c0800d2d0024d88006080143310e24c80560c2fb00070080aca90032708024081a2db00172880c80800e8f2f3788858e,
  0x2af5d800760ad19c002a0808ab30022f8808a080023b058e6c80020800f31008f00801c0833ba700025880a41a0a800090d7eca00024080b0150048c88004080019908002dd04e031002c080dabd0016b8804208000bf0b76d48142d244700488080042d790720828c5bdb38000c08001190e2f5080180800cf70216c0801a70489400180479e4001808098090059fc80160800c5f0c408080d80800841529b3080800a442cd00001080100801af302b5908068080028d25c8a0807008002d7224700801e080187d15318c803604f7e8001e0ce7e4001a04c1080016080010d02e7c4803208056e7007888802a8858bc00060803419047798802208004a30041c4804e0807b19000df8803008000e50701e883f00800259080058f00f409027608001df0105e4829a09be0800081fb368001008c1c9d00001880480802b690081d880140800851011350804808002dd012140800c08005c900af58805408002ef007e80801e080191500626c8010,
  0x801f0f0a126880140803e33003eb08022086ac2d0000cc80660800101080031d0718e1005075274000580800d0189aab0801a06d30c000433024c0072090a50002a081f49f00009c806c03333c00620800c91019780801c0800e9500ae48805009dfa73000008801625dd8400260fba1000405450d0001e081aadf00009c801e0b4eb800300ec838003e080360704e7e4801008b6ec002c08099ad00101c801e04ce98002408006d3023ba0801608002b30c759c800e0803a7900abe882440806e930061b08086083e2eb000094807c08062950119ac861a3dc9480004033390000e0bb14d9000004803a2ba3400078059f1000080800329008740800a39a074002007cf9c00280809eb3000b04801e10c7a0008608041f903fb44804c08033cb01566c800801a0d4000a50dcd8000208021b3107cb4801e2f64f800840a7e70002e081428100213c800e,
  0x3ff344002a17db3000ae024334001e08005ab0032188010081eebd00016880c004edc8001a6417ec01300f770400420844800018080023b00d650809c0800281080036d0194e9000e0ec72c007608000e516d190805c08000a308001c91769f9000a11244c003c0801b050506948012494b9800620806b9f00025c80a208004490078a082140800959032da882c4080e005004dd0814a08000490594fc8002727ac8004e146a04002a01a168001e080b58d00a69c80060571a0001e098dec004c028c8c00c808012df0a858c80ba719968000c5c2eb00034047538001e08025bd00aecc800e0909b89000010800c033338004608000b5080011b02817d002cb49f94001cb87f1c003c080f1d500123c8042080022db4a5c0811c07d3d8004e08025010010f4805a081a0a10002f88046080006d080026902cc05002613052002ca0800db70010e4838e085a097000030800c,
  0x8001d304fe88800a080068516311c80b403b43c012e6045a0005e080002f080007f136a1d01dc7489ac001808fdac003c019b94019608005510ad4a8815e080095f00808480d0083e7730005f48110080169f000f148094080001d082c14802096143c000a039120000e51f79c00042dc564007406157c00360decb80078080089f012ad880f476a8b0000c08001b10113b880744ca770001808052130008e08058aadbd000840800a991be328819e08065ad0002c4806608009d9045060802608086170006d48024093d6ad00001c80120811c5d0029388034080017501650081e85b14b0014212f6540108031cec02520800de506aff8800208005b301663c801850b42c0060080963100c0c480466091c8003204750c004610aef8004408007f705c900800c1852a8002e6d6104005a0807f5b00025880082c1bc8009608041330005ec803c,
  0x79691000640801c8d112c38801a1a4f640022158f7002240af858001c0800fa700a9b0825a6b96d4006a0803dc900088880545d22e0007a0809ebf00ee948058079a1c033e4633c00006084efef000194801e0b324c50000088046080048b353a6c803e080078b0046f0800a080021d50139c800e12344000a00800bb72e53008012c31c140102172758008c0472c0004608006535ec20c821e0ae7f83000008815c583540003c0a0d980036044aec002e08003e598c100803c47b7880008080085309e248800402cc10004ec9084c000208002096f4450801e0d7d04007e080d279008be880b80f970803d408021f1001480800a06699c000208001fd00c71880240941600084cb01b80094080025f303270803035c31000020800709017ee480342402040012cc06000018080585d005a90800608081df004efc8026,
  0x63910c0006080051101b520805a08065a100212c801012d89c007808550c000c73f14c00260814c1d000118809602bbec0016019da000021661b4002e082c31b0003c080620800fb500196c801808d495700002c8006081500b00034080e808005cf154b9080fc886c68032c059960008a080f2bd0034dc81500601f401600802f090008ac800c0808fab0046bc80300801db70ff3fc803c0800641007134802a08023dd004e18802a080010701077c80063000003cb7cf8809008045490086b8808c12cf7000300a1e100078b00780002401cdd8000c080006708000bf028d210016782484002a08001af334620809008000d301c380801a1faa14000408001a525017c83e40803db5000c0c8018206e8c00420eb548001408072c70006a0806c08006fb00f3b880460800a392dae5480200bb9119000004801e080008911174080180806c31000310802a080d343001e14801c08010f3003c0c801a,
  0xbb548003002e15800140800a8b0081b08036100003bae6ac4804008003c7044d9c802a0802f450163508026152ef40028080dfb70003cc803208080ff004db0802a6942f40012027a18004201bba400e20800083055b9081b00810d1b004b908038080074b002360803c5a614800600801345027328803a080435701079482c4084926100012c802a14884800aa083ca030004e4801e080277f0366688012c9007c001c08003f500a944800e78d370000c080023900af88801816c148007892ab18000605569c00240302b4005a056630001e083f3a70003d4800c080f2b9001fb480460800fd9218a30802031247000240806d93001018803a08073930009e4809c081268f00063c81ee033ce000160830cc500038480025f4ef0000c080cab50062d880100803607004b78822805800804b0080191b01b67880663627540042080163914f028801e01d6640008,
  0x83b92300006c800e08007610f40a8801208009d991a8ac8004085c2d900018c801a08edad90000288064080002508241080180800dab001260802c08014e30017788064080040701e540801e25f3a4000608001fd2e9ea8805ad4b95c002408001251b669c8032053ae800046e72700024080aa81000258802a0805c33002c34804208003a142e970802a0800dc7009bdc800cba737400240801e2f00d3d480182b71fc00ba14e008000c5b6f800014097410100002880180530d80018080136d00123880040803a2b063f908006076194006002e6d4001e080c81d001fc8800619f9ec002c0865d6d00007480a6994c38003e13dbcc004e087a2bd0000a080a0080089b019e60803c0800cf73db73880c03e91d8005a100dac00480a3cbb500000c81280801d3f010f7c812008026c90046fc82160801ba7008cd8806612a77400420800125080015d010c4900d00800cb302d7c880de081a0e70015cc80a2,
  0x89afed000078807a9e422c011a12779000ea081758d00047c805e08133c700174080c8c5b190010c080269b01a298800e0802eb700b3bc800a0752580038743d580016088a71300002480660803167043500810a080003b080014b03f1c501260809b450009e0833a0800bf500b16c806205a2680022019efc00480800d4f002e8c80360cb0b8000c03def000a80e94c000020800449003b74801808011a5000c8c8144303404000c5b39fc000c0832def0000ac801c363d14000e08000e9627f80803a057414005608028130006208022087c3c00060b8b30009c0bca18008a080392505c25c80622bd9000064080364f00106880300801df9002868801a804adc009c0801e890ebfdc80a2c940a802880801337000f28837e281efc006a57da28007a1e3b3c000a649d400024a61d18000e0921a4008e0800097075b408036,
  0x800377005bd4806c0803fd304c3ec80a80801ddb0087cc8006080010701da00800602eb6c000e39fa180004080049d01ccb080541d692800204cf11800c4080477d0018608018087994f000150801a08279d70003ac8070096ead500000c8006bd29700006080b7ef00014480380805261000334800a48378000660800241b03184800808008dd0615448022025020005463e298001e09a02c000203284800f40434700068080139f0244c081600800f250762008014080080f01290880343ac2f0032c1b23d800100290b8002c08039a701a6e08006080130d0d170480701aafb400440807e6700224c80dc08000a71c9ddc82060549380130080038f0064988024080100f002040803c4eed48002c370790001601f7c400320dbee0000a100002523fcc480181eb814001408c0e400880800ce30107f480081b6614003008025bd00643c80be,
  0xd67e5000ae08007f726be6c8054063bc4000c39f0e40066080015101a6b8801409a940005808000b39e09d08020086aa6900017080dc039b58001408027af000c508228080191b08966083e4039e6800460802c6901188c803c71c2440002ac85b0003c07d5e8004c14d6c00066080070940e264800c0a3a49300000c809c87f7ec00ce080356f0043d8808a0817cad001c5480fa0803623001200801e0801c09000d748006080108702d8b8805a36740400781ba0a4001a10af600028b76f90001a1dcd74000408004fd3a5a2c80429ec190001e10926c005408000970c0114805612e440002a25bd9c0132080058f0381e8800a06c63c002408f1e40018080095900435c800c080986f002f94803608003ad005a1880140454f0056a02667400ae019ee00010080009d028500801e080066500a26c80260800e6b00dbb88022,
  0x9e4b61000018802408000ef253110800e28b8e4003a0a7ee000de0809bcb000204800c08018d7014f7c8018426d74000c097f2c00b60803aeb020668806c080042705f500801661152c003c4046ac003003f1740030818b14000e080009d14b880802e080b4f7000ef4803e0915c800780800aed045038802260d74c006208015c5290a50829455f838004c0800dc703bdf0802a1a68140008080038b22117480b80213fc004e01e780002008006ad00f340806009a18000643be698002a08021490a1e8c801426e864005e0803a6300408080ce084e5403fc982de400ae25a4b0002e31d4cc002a08007550035a080b02f1280001008006d90137a080601a18a000484c13d000260800de703ae1c800c48ba2c000a0800edb2f76188014080033b01a150802e0865da30000cc80020901f000520351cc004e,
  0x17cf0c001c03c7bc0002a09550004c086182b000228800e0801181000df480820800089020718807e080d17d007dac801a08035e7007408801c2130f0003c0800aa914d678801a0991e400220801f5110f020801208010af08f034809e08005cb133ac0809a339aa4001a9164380010080045d003d08802c0801ac9151720803c03d68802e008015d7000f1880aa037b3401de0801faf0136f88254093b30001e0bd01c000a026be000180f7c50004e08017f301467c803608032e9000a388080080f8770003b88058074928008a01989c006e08412a9000038806408001b7078a80801a02d3bc002e08008c3081e70802a08001b102015480020802285006a48801806d028006a0b7fcc006208001bb080025100cd710088b736c0002089468004440b8e8803360823987000f04804c08006b90068c48078080155f1da984802604c5e8000c0820c3f0004608034,
  0x803cf1003e58802c0800f291c9570802e1363d400140803161001964801c08022ed040794809007f0d402220360300024042cd800080831369000058802a08001af00b444804c0802507085c8c856c14aa34000c5e8fbc0004082db2900063c80448530dc001091a874003608028d5010da080b4080655f00ae7880080800115b89fe88030080064d01df788010a0beb80038022268000c0930a000dc08082b100559880420e4744001ebbb378004207938c00260806439023b8880420800e5700113c800604f1480022080b04b000c9c805a0da3d0002c08039830005d8803a080010701988480120814f5d000360806806989000300800419ce0d1082342ff45802682feab80386085436d00002c80660cc7600010080075101dc40801802e83000420800805786b94803c0802159003ffc80540802923028d4c806802c48c000a6ff048000e,
  0x270d8007808000e505764880180ca3f80012080815f0006b480240800511026244802c08250370010848012024770001608000f108001cd104ea5000c27672c000601c020000e04381c0004157e0c005422104c0074039694015608000650800095b20c0100780812649002170803c1ea7a8001879b9f800be080063d01f44c801808037f70646d4800c080002b2cbf14804e0800287020e988020080044f51957880403ac188002405190000de1e6c6c00b0890aec000a082362d00015082908ce91003240625d800182228f800125193d40046059bc800720803ae1045f6c80300802467000b1c81022088c00054081980b0003a8802642e83c001208002ef00cf0880ae08036b9000b6c80302bf63c001008039410035c4801e08cc99700009080900800071657d50803e0802fdb0027ac801208044db00a610802e21ff240048086de4001e,
  0x193888001c08000fb0d4d00801408001d356b8c880041000011080003b478411002c08007f75e4e78801808026270313d884800803ae50008088036080037101f03c802208f077300001880080826eaf0007a880580801f97017b088018080149f321288800c04b3f0009e3edd6c002a0800f59002600801c2b26d800260dc654016608028750085b0800608054d100723c80064b45d80078080492b000bb88032080007108000e308d0a5025608011ab0cb6b8800c080006b423d808018483030008602bec401122788200080241c60001808004ff01b5b080042771b800660800ed50c22a4801808000c7015f6c804408129310012dc80300994e403720274a0002408007cd00f9f88052a7f90400200800d0f05ffbc800c0854de500007c800408234cd00008480188f8ecc003c01edec002402724c00480805d5500cef480e0025004004c3405e4012e0800bdd4bb3e0823802c3d0003c,
  0x21bcbc001008001992015ac801410840c00121ea4e00010275d00000e081fcc100091c807e0b1153300000880b809c6fd500001880ec329620055e8e051400340800095037f148032d419f8003c080003b0800125125f2100a8077f5000100812475001ad080503a7c50000408000fb09e808801e02bcd40036080010707c7a08104d26868001215c41c00043007a400260c0e20001208003590075bc801e183d00001c3a97b8002008007730100b8801c080245f000750803c9f29e8008486ac9000120cff3c004a165d58004c6d7e800086080289f011af4802e0800a31004de88098084e72b0003e880280825aa500034880c6080e50700015c8002080033b020b4880be080044982439481b608016e111eb6080363608c400440800da314959c812429c634008c8e414c004608001e70a3ec0806201b8b4006c01da340036,
  0x801a0500355080ae08171bb001d0c8070080011901b4a4800c088e54001e0fe340000808012c12e47d08036045ee400460800209019f988006080094307dfdc805a080cad900151880260295b400f6080033705d2c080460a9ee4900000c80085d15dc005a08005f30185f0804c089f28003e09fa9c04f8593d7400340800e9b08e7dc825e0fdbd8004408078070013408004331038000208012cd33f6c4803c0802bfd003f14801208005cf0c5d8880300800067082f288016080016701077c807e6ab5100060081fef7000c90802408009350289388008080959f0057b8804201d8c400423164b0005e04a0ac006008016d32cf84480300a4008500000c853ca3dad4013608039ef002d3080c00800d810013b080260801c8b0b515c8054086548900005c8016080134f005f10809c0305e8005032507800640818f3b0004b080d40800119023338805202b7ac00308bcd04005c,
  0x801115007e98801203b90c00764f88e8001808001a500aa88803001d8f8007808005ab413b38801e0738fc007208821d500004880601f28b801260cf8f40026080653900224081740809f4300e288827008008f5005f68802a06541401382c55ac006a01c26001ee04dd040114080fe9f002554804c019c14000e18f2f8000a08ec40d000024801a080f2410048e080300801df5031180801608002dd00507c802408000ad021624800cb0277c003c5deed4009608023ef006870804e0801b3b0f46148032080b8550077b0803ab963f40060928f5c001e083f0b900012080302e968000620314d4008e01f020010a0d198c01d2639df800cea89904000a05a618005a09c1bc002a08002b301e7b0807a080106900394c825c97410c03200a1e9c004620eff8004a0846e410003148012080a3e7006e008018,
  0x80416505a9cc80c2491f20019c0e4f48000810000830721a8807e08bade1000074804e0800d550041c080344c624800b408ad0c300003080563cfeec003c08fcfeb000014804e0882b000520802e7905f6f48086038f00000a081bdc1000c248012cae52800020800b9b00a2d480a808052b100133480240823a83000d04808208012af002a18802a083b26100056480a40808e1f00705482ac08019cf000fac82c2121050001808005c908005d1007381002a080010d0c69e48036080023b4be1c0801408042b501bfb882b843c1c800ae080042700cf8c800408007f7a404e4802408001070615cc8030080048b924264802a080127d0487c88032c9fdcc0060080703300035c800a080116900de30802c50d5f8006406b7900008135620001095604000360800cfb00951c802a0801b9100be80800808001e73af3f08088080031300eee0803608000fb0af65c80f208007cd06b0b080600805f3b01dab0802abe55cc005a,
  0x80026b0800445006d2d00c808164a10000ac801c08015c50044c4809e08faf2b0000288004100003585c11080740807303014d98804808000b30366b88028080083f0033d8801e082b8af00075c815c59999403601d409c021801c0fc010c080017f0764c48032166d98004808009890085e8803c08001b72b502080520a4154006e080025908003fb009be1005a08089d1000ae480164aebc00090807ea0005c1c4468007806150800465d4c7400260807e2b004360804256bafc0012ccbbd8000c08125090008608064080016f08001c900b329001219661400323b8510002822f8c0001208000c508008830184d50048110d2400120800e090034088062a0522400220820e0012804da10002a02141c003c0800b6510fd9c800a0800b890013b0820c02c7c8004608002c500ab6c813e0d785002ba8d9ab4000a08004d50320288008038528002408001fd0d6cf08046,
  0x800359029b448012080078b0b8338801808004eb233748803c08025b100f6c0801208046130014dc807a08268d30003b8805a082e00f00007c803c54014c02283eeeec020801dbd40056afc2100030080b1e5003310801008019cf0035d0800e0800b4000a080392f0057c0807208145e700036c80b69d4e10003a080041b7a2554801e081cf5b0000c080c608059f3002364802699d558000a08009d90c401480740800971061bbc82200800371929d9c803e459610002a0f254c001c080021d03a944801e096258003e02b8ac001208004630187b8808a0800065080026b05c9b500640807063007e0c822a02a95801c239695c01fc0802077000744800c042ffc00023f1e80006a10854c004e080c0b5005250807e80d30c002408043c7007a94800e28fd30001c0f5418005a0802e9300332480489f60fc009e08318b5000548803c080049d364a8080300802ddf0233208022,
  0x8080e1000c60802c081aa8f0005d88024080059500e8c0800a080ba550003cc8038080975d0076348004080010d01356c804a080098f1eaea080a629f1540216087a08d00010880868b204c00a80801543001504807011ee5400a2081963700127880da0800407080060d00679501ea080002b060a2081c40410a8013209c96400041f139400060c882000020521b4005a4a0c48007e0943ffb0000348082080001f2947c88014084504f0002c0802a080023b00e61480e408003e54e533c80fa06c810005a39d854001e1713c0006601b06c00ea0888d9f000120813408002416b42f880ba080f911000304800a0800e6b00171080540806ae7002fb880b00801069024d4881c808035dd000ff880d008c0bf300001880440803d3f061df080ea412ab400040800cc70689f48066165738001401bda0003c080006b03c4d8808403256000640803b3900b26880e608008c3001f3c803a2971380186,
  0x81649300032480741d77fc0004683c6400e60bc88800a663513c005c0801fd30e75e4806a4dbc80000c08002ab1dd28880484550e8007e080314500d31480921bfbf8037e0c860c01000a956c00bc0fe7dc001e0804d6b01a7b8815c155090003c0800e1702e3d880b408005ab0ce090803408016b50012a8803c08155890003f0801e080556f033f6c8078080164f1771d4801e0800337005ad8807e884cdc000608110150053a080080812fb3002ab0801611595c00320800061085a80805e08017d50d9b24805a080532301bbd080560807cf7006f1480220b0e200002647b8400280802c0f03a6748030080038b466b548078080163917aabc8218096b56900001c80b408019db01934c819802a914000a08bdc1f00006080d80b067000b60498a4030454bde401100800aab06fd3c802e080007f04ec00801e080474b00326480120ac020003e0977fc0022,
  0x80068333cf608030cd9ec0000e3853cc008a06a150002a895c3c006c08005f30132ac81000311f4017c086830900002c803408f0ac004a081362100017080c4293f88003024b4a8014a08007c9020e14801abc20c000b85b4430009608024dd000ccc81e6040fc80018023da800860e27ec00c0080139f115a5480420504880058021b2800140800a312b07c0802a08005d1021c8c80180c0194001008001330e946c80180b730c004208203e7000ac8802602a3bc00720800a630134c880a09ca458003e0808e730005ec832e02cfa000680806209000710838a0801c2b1c4a048034080035b15a6448096080006505fb688002a1adcc0030179b0c004e08012b5020948804caba2f00054aff5d8006e3c9d4c001002697c004468b43c000a100006b59f1308044081def10000c8804006c018005a,
  0xdcff000040934c8004a97f5bc009a019ec000060801ff301afc4807e0a5af800260805db900992c8094027c5402a00a19c401fa2d9310004608bf44001a44a3d000040c7368005408019b10586e0809208000c5080022301ec35011401d60c0012080521f0067d0809407a058015e08033a1000dac804608006f18e38c0801804ce300008041900000a0809aff00eb4480620800283013588810e1580240072029a9800b2b42bec00200800949006044807c080041b02145c801a11a8a800044ff050006e509fe40340080074f04e2648020080019102ea0c804601fde8006e0800b9b0f9c14842a080024101a208807a08000c108000fb015cd500120801edd1251208034080f0e9005e38804e2033f400420801bf71d6688807e08000bf08001613c94d5002a0806c91004f68803008000c70e19d8805a080eb610006548002085a5930000708006b4ee640022,
  0x82d493000230800408010870069488038080068500c5a88076080024b0189b4803e08013ff0019f08058655380000e031c1c000a082245d000090802a081e9c700188480720802669006138802c080d1990007c0802e0e85840068039764002a0804c79003a4081084da6b00150d554b000e208004a30745a4814006908c008a08001fd01473882940249d00036080368b008adc80700800907012144801401f21400220816ab90008b8800e08006a31c952c80b2080062f0030488084080041b00c4508104086a56700005880940802b4f000d20808a0d824c003c08003c744961c801e14cf880056097ed401aa08006d31e7c88805206b9940012260430006808612e5000040802e377b5c000e0800abd00fec880820890331000054806c02b62c000608003a1005d608218033f50009a08007eb0044f4802008551470001f4801208d69f100003880040800779014bb08078080092f0078608008,
  0x2648c00b2129528002008007270049d8802233bcdc003208037df006980803408019971443a8801e0801a2d000ce480120801db319e64880140a9670002e1a2a4c00440809cbb001a5c801cadb1dc003608004c73a486880602d7ff8006c08004a32ed91080ec0fec78017808000bf675a98849408018ad05d280813209f20c00460819c2d0001b08002080201b002cec8066087f969000040807808012bf1cef108010122f10002a08006550133bc802a08008bf0232c8800608001af08001fd08ee3d003ea1d380006407b138004e4a8fec000e0801835006b008042025cdc0010087cd0b000024804408013272acadc803a083224f0005a0801e0475a400320802795003d408072ca1294014e3783c0009808008cb0313308228080033b934dc0809408005930083b881ce93bb1402ae086db9d000160801008000c101ae8080061dccac0014202a9c00040802275000f0c801a,
  0x800b7b02bb64805a03b5c000720810c33000fac806060635c000a080033d063138800608457f300030c801e0800af313d9408008019e5000decb2b2c001e09a498008a0854ff50000d48010080f34100024c84a6080210d025a3880a808694e1000038802e0802737000abc802a08079670034f88036778344009e080094f002050802e021dd402406f861c001e080c51d002fe880061486740008363d0c005404b79c0006038ac800540f5d80002a1440940012213688004810002e700fc98806a0698ac0032080002f0701c0806408000a308003cb0543a9003208006f10859e48066197068004610b90c004202ef98002008046f901f3d880ae0742e401000800eb103f5ac815608016f70017d08218080351702c440807008081b3001860813a16ae3c0132080100f309f58800408007db199800803808014b10af6908066080a70f000304806c0809e1700ebb48090,
  0x1698400004080022d0071588038080416b013fa8808202525400320c82a00042080094901b4f48022042708004e1000029161d2480a8709824002a08005ab003bb8838a35b82401381d9d5400c20822471000110811e080016f03483c80083b6fa40048080015d26fad4802a084f2000ba08259870002fc802a085dc8f0000c880342007300030080166f27d35080c20801a4d0059a4804e08006cd004430816e08009ef4272c480060804717006c28800a8a659400360848bcb0000a8800606e72400429f60780036080a943000c248012049578001a4ef35c002e0559c804ca020a440058080139d00924c80c008000b308005d102dd5d0002080944b006f70802a12e894001008003d706903c802608382db0007708006080055d036f5c80a6b36f28005a0f71ac009e08003a1138478808808016af1043b880ae08050ef024d5c81ec0610bc005a0a0050000e,
  0x56a15c005428d004001208008bd006db08048ce9e20008a080039700a62c8012080373f05434880029036ac00161298b80024080cbb30006308018100001f2f7480803c25dfe8002408005171b1bc08126d3833c018e4618d80022080037701f59c80b033269c0054a0facc000a08013ed051948805a10641c004e0800fa100964880426198fc002a07fad00012082dcb5000054805a01bac8003c01b780002008020270094c08018bd0170009008000bf080013d1c8e3102e8056f20026412161801980808be100c278806c08000170beeb080c0083561b00043080760801e13021cb480f225600000123c7b5c00121fbae8004032bb48004204c6ec002c71a2d400420800ce5001ee8800408000ad02b590800c030af80006110ae4003c1e47040012081b09d00015080180800d810e0520802458942800ec,
  0x3bee8400240801bf705d5ac801e5e4f700030086c1000325794040018080045d0477ec801c081381d000474800e080032b0a2988811e0807de90040ec8032972d18005408004c716a36080c4091de80048080229105da6880ba0800e9b0036b4802009121c002a07c9000042080a795000704824a08018ad004398820c08001fdacd650806008008690180d0803a0800a810881dc82280bc0dc0068b78efc00422b91d8001008004eb00d188805c5e7e600010193e00005c1a14b800180800bfb02685880240832f210000508004080048b0aabf8801a081d25d0000dc80820800cc70031b080aa080218500503c80be080153d0012c08012080229d0066fc801808006c5023b7480144a52d4006c0db31c00720800a670029f881da100004f0d13a482d06f72a401080803aa900068c801e1185f800a8819cc800a8b210c800224a63f40008080edf70037dc801c,
  0x8014bd0017c4800c9f5de4003c080004708002691c5bc5000c080096b09c654800668e6e0005a45aeb4001e058ef000600a10d000560801e9500611c80120d96a0002a08003a90cc0ec805e08000ad01c7d080da0801fb500306483284a0b1401e008001f708ae94811c0dedcc00b80804db10037448060080016108003b901a94d00140800233335c44809a080030106c798802c89a89000162dc48c00a8046c74007e0801c2d002ef880020803085021994800a042ea000120800239013aac80187327a400428eea3800328c5b1c000c080922f00161c8030081e36d0002a480540d5c5c00420ccdc001380802b99066cb080b24c1e5c019408006110241c4805208004070098a08042080009d02441480b418cc8400181843140014196b8c00060813b11000b90803c0802f290601a88372066644009c2b885c004c080020b366d4480540800a7b01a1fc8024,
  0x8da1c5000048802a2f39dc00565ccb2800123e1b6c008e080066524f978801401f360001e0803bad00cf44800a080335f01f59080780578a000bc02a9e80316082a3df0009e48074080026900bbc4827402ff04001a01f19800ac0806a3d003660807a057d7c00483922c40030081f8490003dc808e8d8b2000382b90300004b96088001e08039a705bf5c801a1805d80040c0ddb80008080062301f3e88028498258001a08080e100c17c804c08008f9005de4801208030d10008588014194c8000280800a7f00c63080380801df901c540802e02289c00920800071022240804008004a96c72c0807829a8d0002c0822c6100042880d60c332401a008005ab009a54811e081189d0001b0846401b0c80168080050b081ae8802a088fb6100006480842a0bbc00160213f0003c0808335000b58801401d1d00042140564001c,
  0x16a74803e40807895000450826c0d9178016c08012b30c2f40800c080132d04c0f880b0080acaf0016a880784f7428000a08187210000b48032080103d0031608004080017b026448802608017950276f4801c0803d1b0552e4808608001b773506880400809b450001c8800c03bb500020b11e10004608046d50012b4803e0b1278002e080007104833c8062368368001697e03c003617691002066b7e44029208005770dcc80819a080154100b11c80360b5a60004c081d4f1000168802c0806965001210802835fd60001208564c10000548038080e83d000bb480040800c77329ba48078080002b164c0480067727880024080c4910018c080f0080f6070002a080b4077c880116627554000608031390674c08024025498001008019cf001ab8803c080059f0079e0806e0888d1b00008c807206046002e80800ac1004cf080f408010a54fb1f880bc539030001c080015b1ac8c88018,
  0x6197c802b808239ef0005a8846005dfd8000801dae800062030e4005208020b90bb87880140e5a60006408001eb08001fd0136c9002a0824db7000174803c0f1674001e0793500062080a05b000334800cd5aff4003cc3a4cc00125433c8004608000e542b5bc800815b8fc002a8a8d8800520801db703081c8012105ea0000c080089f00274880600802e3f00268881220849f8100014c83100800445048714819a0a5b3002140279a800080699280030082ab1d0002a880b22c98ec0048080002f069834800c1d262c00aa08075a7000508802a099f66f00001c802e0800655b51508802c656a700022481cec000e0800de700e0308016080d67b000b94803c8cbb9c0014115b1c006408006a3047bd4801808069b300024c801ad2faa8003c023ea0001e0829bc90000a4805a080058f75cbb0806a0cf8dc015815bb1c003a,
  0x8093b3000408800608000c1159f3c8012058128000e0be8d8700000481720808143000678800c0800af100504080060805aef003d2c80080814dcd000394806a07623000540800fa30310f88014080011900f200802e01baa400e408005e70166ec801e0801de1022aa0800601ec3c002a0801ad70a7940803e3b45bc002880286c000c080246b00285c80421774380018020fe800240a9ce00096081e43100030c81b8080017508001a502c0750124080006708000b352f1f501d408000b5030a5c80bc08008f90065fc80be20496000ce0228a4001e08021c100e438803608051a100082c8052052a5800120803e2300cf9c80240805c8700027c804a08000e9080023303d319000a7e546c0086028a4800ba223c7c0010063774003808003350d226c8022080928d000630804419aaf800105015880132080cdf700051c802c081962b000404800c04568c003a08002770231608002080008b12aafc8012,
  0xdcba8001a024bbc0030094878f00002c802e0d663800720829f110009fc80500858b3100010c802208013eb13b60080c00800ab58da080801808003d70071d080020803aa50009ec800c02cc9c006a0f4e60007e02a324001a080a7ed00a910830615097401f00800551003bc48002141740001207afe4003a091d37300001880180f2268006002d67800c0088036b00007883240237f000129ed7a400ba054828000203cf64003608829a50000688030080045d05bcb8803408080ad00c1e0808004e0a0002a01d55400060800347179440803002e8e0002808000a702d3f08018083d057000060803e08002ab9d8994809408082cf0001d4806608027d10006f081220802069042b1480120ac52d70000088228292678030c08009496661a0804e7b3cc400a2080285b00c5c0803008179ed00056080120800fbb02b304803a08015c5006a088048080097708ce388018,
  0x7dc2400362f969800520859ad10002f480d83fb7cc008c0aa4ec002a12d5f800160a584c0062080019119e7d8804c85860002280801c19115710803c01df880008081e2ef00131880243e942000a8080316d010c9080a2b79e4400241a908c00342ffdcc017ada662800d20800bf50240cc82e204bfc0002008001af009100801c0802ecd00b898807408039b30015a080120b9ef40006082261b0003b0800c08005a7011918800a51f7d4006612133800260802777000ba4802a080dcdf000f0880660800e8700f0bc8036080096b09392080040657d80044599390002a02e22c000c080affd000cf4810c08008bf027c3c804494c49c0046082282900016880e4081013300033082e85e85a000b60e7cf4006a0800047b59aa080320802f75000e7480360800d13004430806c08444590000388150080058f013048811e0855a1500009c80d2,
  0x2a6294000c080594d0009cc800e080370301235880162467740018081708700009c800808011f5002f24802a20363800360802417000ac4802a080004716a698803a080014b08003a10574d5000601ba38008638f5fc002a28ddb8002a080473900036480640fcf0c00240d6a340018080094d01c7048008080102104b80c80b846677c004e08003ad0051a880200800dbd02f048803002495800787a984800121725dc01200815f29001094802a08007c9b07f7080220800d3d0024e480440800c6d00467c82920800a810102c0800e08055d90005fc80240802d61032294803a04a958002408006f1176d6080f60808ddf0001a4802608001af00932883a60800647040644803e9852200004b9ddc8016e19d424002c0668a400400a01ac0042080052f0194a0801808000670df5308006037c8c0020080bc8f00017c806425a79c00020801f4b000e48805a69ee3c00d8,
  0x19b7400a8070cfc01380802b69004dfc8012080028100aa60804269326c002808013af1f50e480f0081732d00039c803c0800a930b385c805a08003c7012300805a02889c0048080019900bb4480620e53e800fc061d0000160fda640048078bac00621000097624980800c08022f70e71d880060802351011fbc800a08013370a5e88801e4d66c40048080065b01ef6c800c3149c40008080549d000b3c803a080008943e36080300817b91000d80801a10cb7c008a0804dc900bb78801e124b4c000a3c5a48002008003b9932ae8800a0803bf502a8f480240ca56c00080808d2300182c8046080011502c0d0802c0801343002218800a08027b900060c8024a8cad4000c08095b7001a7c8048080616f0003b4808c12facc02ce080018d0b9be0803036384006000800e3b09cfc0801a0800ce50be384802a082b3eb000088802e0843de9000054802a0800fd3069348800c7e69f0005a,
  0x80082744a1bc80e408004490046a480120740b8000e0b5774007608002cf12f18080442f1cc80018080143b26b3e88006082b2c00123cac88002e1c275c000e081c9f900152080060806f610161748094080657d000c3c8002180f28004c01b5d0000e08016131000fc803008035170078f48058080696b01a5a480208dc10c01ba0808fd5000f3081160224b40456b759d800420280f400243b07bc00240800c6100673480547ba10c00280a27d4004e080123717af30800216b734002e0800727745ef0800e3e3594001c0933b95000024807e0804025003cc0803c08191dd000888803890b1980076219b0400060bb6e0000e08003b3008cec80301f71ec00be3c93a800c20f1b7c006c080181300165480ca1b5748001e0827dc01080957bfd00000c80ae9b83b000bc0801fb50a48588252091b2d100004c8078,
  0x8194db001048803c04805000040687d800a2074ea4002c02306c000c259f04007c4ce78c00680800d81002c0c805a080112701292883e4082aea50000d0802e080040929843480123ae63000180804b430038a0800c08003f10159d8800e080004936ff148036627f40004c2c89f8000e04aa1c03900870d170000348166b94c6000d408003fb03ddf8801808000e301a558801637b144003c0804cfd00030c801e08001850125e8801e080571f028b5480021650e8001c052ad0005c438248002e3e7924000608078bf00027080120441e4009e080049303bbf0802831a6a0002a0801181051d2c80660812dcf0022808038035930025008077ef0007b080320be82c00844079ec0036080183711e538800608da49100004480100b2df4006608068ff0222608060080001d0b8e60823c0202d801ba080949f005a24806002d6fc0060,
  0x800823004cec802a26bc68008c1c3540000a050eec005408001f70ac6bc801a0801181003430801208001d3036e9c800c08020e7003994805a089da0012017b9a0001608f2e9300003c82120806845006c7080b2030c9c0002080483d0003e8802861807800a8080045da87ab88020080017b09deb880640807d59000b40802008014210d0d80808e081244f001044800803455c006a080004785ff80816203fc9c004402560c00520800119be46d0802008007e1022bb080220f1344003825eb1400d208006070077f8800a08011830115748092096dc00028558390004808f66dd000060801a0800fb31f6f24802e02abd000060800139691284805a259770000c0816a81000198805a08004a300912c80240803e2f01ac4c80961ed5f000de02727c008a0815409000180805408018850012a8806c0800107029400834a0e7e54006c0dfa0c003a48ca20008c,
  0x7361b80018157ba800505e6c7800486d706800360803d910013dc801e08000c705ef7080605f0a50004e080012503e17c83b20801391008490821208002a503313c801c080281f003a44800808000bf01bb0c8078080386502768c803402ab64007808008e94ef7ec80240802bf3000eac807801cd1c00e610ac3800e20800287015444804208020ff00cd508012048894000e080215f000850800c996008002208028d5008bbc808608031f70013b88024022f00005e080003b1acf7c80020865f2900004080600800f95060680804e24b49400fc0c9824003a082c05d0002888056080080f00c8ec8030080c6b300041c800608003470cc1608036080163d0341cc804256e5d0036a08011c5132ad480f2253778033a02a774003c0801093001a7c80146c578c00760800265051228806804bf38002e08001250219cc8002080df6900282880a2083dae10001c48034080360500e1e48018,
  0x80006b12cd8880300cc78800f608069df0016b4800a0adc8804328c9064000601ea68001a080332f017b6c8126cce338000603f244003011471c0012081d1110000c880048bf2f00068080499700c700800c0b47a80016080023b080062b00a14d005601a89000400801ae3000e708066320ebc01c8080124126102482a808011a100a1cc8016080028d012be88014080aa4d00017080940800607a0f93880200802329003b0880240e456000100c72c00050080b587005420804e096134001e0800529005468804208029d5003a54802a2235d00012080461300091c801608000253110a0806c0802195034ed881265d0eac00920bbf4800dc0859071000060836c08012d118d15880180721f8000e08006a100ad8c8028080033b00843c8038231244001e56e7000024080051b066c68802e3c4fec002c08014e300b78c809604506800a004a50800f0,
  0x80b9ef00876c8024080040903b3ac807e688ae8005404f5c0007a080004908001bb05317500b806897c001e2d6ba0004e080b5af00633c80c819321c016808002930073f4801c06ffcc001ea0f5f000ea08b8240006086832f0000f0800c0801a7d0677b8802a04353c002c0800097018d84802a2d0d48003408033ad000630801e08018df12981c800c0a2e5a500000c803002589c002a038c88001a05035c000a0800a1300d98080367722cc008608003fb009de8807c08000bf69d41081a00801ee30011b0831c08000ef0391c880d808004930636788048a98a38002a0b7f3c001a5c61b000280f6180001e239de4000e08010a3139528808a080b01500430c804c09548cb00000c8078080031337a0f480380cd07c002e221dc00018083cde50003f0800e0905e4002a0415a00090345b00013e1aa8e400420817bd90002008024,
  0x458f100014080babf0048c8803a11a3fc005a080010d00f36080200fcfe00096080a5e90001ac801808680f50000a4801e251578005a0804d4100250480340803dcf012e1c805c0802755010e7c800a08874210001208066080f42b00024c804a0855da5000340803602692400120270b000a00804d1b0004b082de080142f013d2c81989e0cbc033608001990109d8800408128a1000cf0804215bf6400120800b51021d088006080010f080025103f33d005c03e6d400160800f2904ff088042080092f0ae03c805608011ef0012388010080010d08002a50437890048024498000808004a9aa610880a09cd308000208c98c00303b257c001c08001752962bc8048082c053000474806608118bb002eb080080800a853cd840800408000953de7c880360805855000abc8048080c6230001a4804412411400160801421032c588012080058101e87c807e08011a10477a8804a0800f7f09202482280808837013c7c8082219a80002a,
  0x73b840001a080142100480480a083f04c003003567c001e2227b0004201c1dc001e74b110000e08001a5008a4c802e096738002a08030a300279c806e08000d3017ae8803a0804c57011e448042cfc4b000387615600004c4d20800300cb4480038080201100143882b6067dc405a6080463902f790803e2f9c84003c0809b450008fc800c0dc2d4004e0801741017048801e080022d06629c80120800133040bb8801608012710017348014098b5b7000014801801a17c001c08001cf00c3e48014080026b2fdd1c8094080016f08001af04329d00180823f5900008480060800cf10f8e80800e08050ed00037c807e0800925329c188004087fc8b00012080180bbdd0000c08000b3051d388020082b0e10000688030081f74500039880222e563c001208bd68f000030806c080045d059808830205b9dc016616909802941590c000020800665008c8c813608000ef1871d08090,
  0x80fe93005cf08046080094d760c4480243a0434001a08000650269a88090059f7800760a4195b00000c804407caec00820e1ff000aa0800b8d04eee4803a0800bb9003738801e3cff6c003632df0000440800bc30020a88012057494000c0809145001504802a024698007e07d6fc005e08270bb000bd082960801609026b6c832a080feb30002b0805834b00000120818659000294805a1f3e480008070dd800102a7728001a0b7304001c06df5c0078080666100066c80b608031d500401080640802485026d18806c0800acf00a59080421f15d400d816c434003e08cc81b000020803c08068d10085a8810008e038000202740c000c07681c00160ded2000120a73f400265eebb0003c080128f001b08801c0800641018c00806e08018eb13003c804c03264c006c4c5bf40002305a100076080028d08002b302082d0042,
  0x8001df02a480801a08016cf005704802408043af01a57c800c0c8e0ed0000048066082fdcb000160801c0800c7700e05881c8171828015ec34e7c014e08000470774008030079c2000080804e530010f08066102afc00c008084f10053b4805a0e4470001e08006170035bc804203125000340801b6b0040388098100016f0112b882b008000ef02a37880b6077a8c00520801f4b01324880a85adf3800200a9378003c08001fd026e4080280800a6f003630801808077e1001440800243e0f4000a09a308007a97187c00067ac668002a045e0c00160804b850102d8801408022db002c8080b4934b280006080569b00e38c80640802a8b016d1c805408900f700006c800606c2700024cba7f8008a0d06a401989765e40084080132d0cfec4838404595400960805615006c1880bc080d0bd001450800a0803ec30006cc8002023738003c081241b0002c080d8,
  0xa474ec0042be5b1000180800c5f00abc0800ccf2c280054044400004a08004b1009cc4803004101400405a4aac00800804bbf02a7e4804280b4680070738138002002fca8008a29f824000a0803037004ec0802a080caed0021cc800c0fb9ac000601b918000e0809d31000a6c808a08042610066c8803a08003a101f98c828e08629803300800d81003a9881ec5e917002460802b8d00b6c48054080a6ab0079148038042dcc000a0828c370002e880143448f00036080012504fa54800c28238c001c02ddec00200326cc000c197be400120800a570029688048080af2b007b08801c6e2350004a1f0afc001c0810ab700035480200fa3e40006080025f0b7cc88030080e4e9002948809a098b6dd000024801a03e95000400dd07000da081245b00076c805408005510796b4803a080136d2c1cc0803eab574c0022,
  0x80427d00b520803058b180005c080599900afa8800408001390b8a408006041f340072080d5c70020708006098eedb000024806ca84f14002a08008273b914882400806d0d008a4880080869139000178809c0de5b0002208002d712cc2485a0464c1c001e0801d71110370806008019b1035190801a08006850099ac8022080169316c6f88008080010f014c48802a0800815002f5c8018080281b064c64807211f360001c0810c33000ac8801e02e3ec003c92df24000e0800071401eb88010080007f027858808c0812bd1000fa08076739a7c009c0b7f9c002c48e8fc0018080297500787c803a08005173f9300802637b07400481804ac001e0800a6f206188805a43f6fc00120802a6b01d2f0802a080075700493480124d3d080124100002b4751d080f2085805d00003485820800bcf00fbf88030080166d003778805e0802f0b016e8480121fc668003e03080c0010086cd3300003c800c,
  0x83ddf30002f4804275b820004a08023c900cb8c802e0834411000390820c0809b6f00f0e882c20802e3308c97c80600804bdd0008dc800e0900f8000c056fe0008e06eb8c00120802b4b00186080082961b00048105f40001e08007510a030c8034080a9df001314806e08001c908003290126410058067c50000eb3b25c002e0849ba7000258800806483800240ab4c000360c6754000c028eec004801b14c004605b26000aa022b5c001c0cfc9c005cb37ebc005a0808acd0008a880940a7580008a0800f0b0059f480b60809c9d007d00889a0804337000fd480120802c17000f288016080d4f9002124800208008ddab2c08801023f4d8000c329040001a0263bc000c08013ff0538cc803c4043cc001c0800ad9001c44804808091f30007bc800e08001072dc4a8805e0a5504002a0800e7d10ee88800e5f8c4c002208000890211088024,
  0x268a400261e02c0022c0ed528001a0b04dc0058654cb400fe434768016e0802a4f02b8ec805208005997a6598800208016af002a7c804c0804e0b00dd6483740805f63000614800c0805597000f5c803a080046959fa78800c08000b30800287056521003c371b68005a1398e4000808000a30319f4801c01c67400b61e17800042087cd81000034820e786ba00026080727f00315480e2019e300036080098500d2fc802a080021d080064700fd51003808033eb0159a08004019db800420d389c00506eb70c0012080011902a230808438b50800540351e0006a1af96401560800ae70eefe08260080050307a9e0801e080164f09e494802a0800281008650800c464258004c080025101ed20804e082c143000774801e0659880020c0717800280806c9b00025880c008008ad001f088032080b2a90015bc803c021314004e08007270706c0809a0832d3d00027c83b4,
  0x32d6c800061c63c4000608001cf014d708034080116f0e3838800c0815fa30005d0803c2b3038000801e928002e0801237003a14801408000f1017ec480040da1fc003e0e180000c4031e4800260800f5b00881c800608006a3881ba080284cc830000e2fd0d4001e48fef8018a08005d508fc0481460ceca800820800ddb1236fc800e08013eb040d18802a03b234025808027a700918482160abad8019608030230361ec803608005db2a58b0803808026b3016b808004080038b0a88e8800e0411ec004e0251c0001e28e66400480800083080042703d72d008e03b748000e02e6ac00160395d0002a092e3e900002480f601c410003e08008dd017534807608012fd008ec8811c08f2e25000010804e08005ad0141048070035b5c001e0805d6d0005b880240800eb100ee508042083685700009c804e8f7f900012080af4f00ae9c802614ebe000ca,
  0x814521002d3c8018080030100bebc85900298540046093d4b5000030802c0801aa710cd98802a4f990c00540810bbb0002a48034080000d7f2e34c06208000c511f4d0803608008293d4b648082722be0005c175f58001208002690157c4804c08005d109222c8078080632f013f4480c806dbbc004c496d7c00140c86bc003a04afb80096080027700c87c800608011a1017580801408020ef038a588054080170903f55080ee080014b08003ad0173f5003008315400323e34d0001e0800c070235cc803c0dd3e400be0830f7900012080020800107065c0c805a02cee8007008009890067f881a408063c1005d0083f0080181300096080140813ecb0005c88144082ee6700007080280800fb501476080680dc61000100811f75002550817605faac003c0c311c0006080c7bb0003408006081618f0006a4800a08000474c7160804408006ad0024c880480801069089be8800a080060d411504800e080d7270011688018,
  0x4c978001c080d2bf001980801e080356500f324800208010254d5e40802a02bb2c00100c1e24007e09f1b0003208084910002fc80281a169c004283d1c8003008015250293588002042694005e0900c8500004880ba080177b234e348002637c00012008025bd0503c080e40252c8000408004e1086130801e0816a230025d4802a1e6de0001802f4300054c1b3d800020801231118b5c800a080bd610003f080ba54630c051844878c00ee087630000c0800679009408801a60f6440004a3568400141abb8c001c1f3e5400122dc0a8008a3abef4009608002f95e9758808409c630000e2c80c4002e15cc7800082acf2800c4080006d4c3a4080c202bf24008e0fbd600050080007f95948080160801087015b4c80800805f1101e884803c03433c004e08010af1173408048080871f0067708082,
  0x8fbbf00026dbda54007208001c1018940801e154cac00480c2d591000004804e080067f49eef8806c080049d18a60080460800f1700c954802607efe80028080034701eb888020083f6c7000208802202def40080080463d000a0c805a0808dc500272080a808025cf02891084cc01d298014008141c50002388024093fa1b000010807608069890003b4807e08027d1000cd880540800c2f218460808402ab58001a0803f590155a480d60808821003948801a0824d0d001144800a08017f5118230800e08111c001e0731f8003601f93400427cc9880010241d28003c08011c52fcd30802a0301bc004e08000d3678ae08002d5afb400240805b1900dbac800a42d800001e08019c7000f0c80188cc3ac00ce038ae8003c01e680003ca0bef80042080050b004d5482b2080021d00aea0833c031298033008002dd027068802e0800bf54df39480121a7b280008,
  0xa55e8000c05bc200048080373f00183080064f88340072b9ca60000208003a901a65480040800c7307beac802002d884001807f03c00d249dc000180080e22d0001008016080008b080016f03a32d003040e6b400020c3eb00030319ff000f608000fb080015d068e25006005125c003c597b44009608004a90080c080400803ba702b2c0802438000034f8c88800c0703e0004e08008590165e480a201b900002008007450b31408072080061f062fec82020800b0303646882400800e6b0892f881ce14a4ec0078047f04000e0800dd3051af0804c3676f800260805323001084807e08013df39a390801805a520003c113b8800060802239052514800a0802e9d024a3880ea240f6c009209ef2ab0000108022224e1400180ad6ac00500800d8b0104bc80de08007cd0040c080104fc0e000c808024d700235080160ab18c00f00800679006a14808a,
  0x80c55f002798801c08006f7029040800e08f3bc0022058aa0001a0956fc00b80d560c0032629098002202511c004208003c7cb2170801e081248b0007ec805a0803b9b008be0803c06d248000c080e7f1003390805408009eb0af638805408011ab044c408048080067918d710805448df38001808276b5000c18807408d4e390000708328098d6000a2080116f067e2483320d9e58001c080022353ebc0804a1925ec001808122b300221c801e08006c500b9c080240807d4d002b5880305dcc8800be080062f0b7d5c8032080008b0531588010081177f0041e88032080094f0864648024086c7b50000bc8088100000b51552c801e0803cdf0587a0806c10b16800ae08083ed001b2480960800373044940802008001e749a9008094108c48001409e690004e1601d402a601ea58011edaeb9c0014080580d0024648028080029508005f30062c50036085a3fb0002e88054080064d0030008024,
  0x2a804800e202aec40122080692900e6b08030080016fc3d270803c08014a10115d8817806775800a408017cb00f7a08594080947b000e38801c080035b01d340801e0804e9b000f54800208031ed00fa00800a087716d0001a4801e05a690000e03becc00280387540006080011900fac88012080bf8900987c80140820ee70007248004080134f070ca48060d9c5fc007210000b50785408020476b00003a08005fb6a902c8014081543f00052c8034080079d025c14801286b42800a8081cbd9000708804404e400001e08000ad080017501b965002403524c00643c1cbc001e023f5800e00803d9101dfc88528080777100099882a02732380016080020b78777c80b6d155d0007c0800cb91d96e8802c7b68c00012c8a71c001c0804679004cec800c080166901d2a4808a80c958008c091f60000408758fb000138800608014cb0679ec8014120eec0004080035f17694c8032,
  0x33c10007e04f024005a1578e0000c0805dc1003568808e27525c00a801e024034a0848a9100047881c6074bd4001a0800755002cc8802208033070004bc8024080050b024b4c801e09d200000e5888a400060804cf301e7788028406e18001a096b2c000c080121f001cdc806604fc70004664cbe40060080008b4c34ac80120801b37015300800e1ad364000608017f5002d3880728b1824001e081685b0003b880c62cacf4008e0bca900416ac1a1c029e080007f2c30b880900805c750003a8800c0801d230d9a10800e0814bf100016c80a608001af080065500cd39001237cd04004208002c50df0e080a202e20c001406a5f40048161d5c0012080e4310001408016080701f00762c803208005cf78c05080520801297019efc802601cc40007008000a3049fe0803008000ad5d49808014080046300b9d8806a08001150d18ec807403257c0072,
  0x13c350004208112690007bc801208000b50265f8802016163800120800265008f9c80040801a8702823c80420212e8000c080007f039300805a08000b308003f504b5650008080654b000b8c80240b93d7b0000048046080812f015198803016d71802301365380292050334015852507c00c4196194006c080095f002d6c800e0802ee70135e88060080402b047ca881a83833b801342b3220003a2dd824000e080a5c5001cf0800c06dfe800280b12e800541ab2c0001e353094001408217df0000a4802e080077304638080380800209082910808202f54400de2f055003fc1e0408000258c10c00460199c8000801f9d800be6bc7e4000c08685c007486f25400300f523c00ba0aaa08700000880880800649039af88144080472f0180908026083671f0000ac80163e539800080ad970f000008801c08005271369b080e0,
  0x2f6e08005408013d9002d90801201fbcc001e01dcd0001a2d50cc0004080477d00042c80780800b1502e92c800201c400001008006c5037e608018871c50000e028e640070081ac150001a480440805a7700a844805462036c01000804bbf00084c81c41d14c40180080da590050a4808a080205f0071a8808e02e7c4003002829c00da10e48801560801b830568048120082d5d500076c8046080178d164f40801e08011e72054f4803001b924005a03c030000608038650008c480420800115129c608012069324000c6def0c001e03c2580008058fa801da22ac5c000aa84c50000808006a11f0900801c01ac880072081f60700096c8026034c8800f408c9d000a427fd48011a080224f015004803608007e1013208807c080fb170046b08200080024b01fe5080584f1ca001ee0801d090103fc80c60743d80004,
  0x1ec7f000a608003f50b13fc800e1251c800340800617017ac0801208004c100b184802c86ee040052040260001a0801c4f0014b4802808005a7008a0c801e080933d0005a0804a7274d4018408044a1000f84804e391728031a0801b47031034801252fe70034e080fe410039ac811a080001712cc80805a080650b008d7c8012a2a86800400b14c80006087b7270000cc807e8c8fe000066b5b0c00080591f4001688b0a800a80808ca7000d38800615855c003c08047bf015ccc803c54bb8c00061de980000ec99f740006082740d0001b8801e069e74003a081c06d000d68800608497ef000354805a080311909eb98801808089630001f88048061788004408005d501a4e0804c081bda9000c18803608002090293f4800208025f7001dd8800418297000e4080004f08006bb054c7902600c70d803d203eee400069c8578000a2205e40006,
  0x5f3b68001aa25a4c00940467f4003c04746c01a00803df3025c0c80f408019a91793c48278be8eb4006a021d6801f808002a500ab48801432cd10004019d5b0005a0ac62c001a080c3110005d8823a0801da50029748006996ad8000a0800eb1022704803c0800a990308f48014080fd6f004de4800c05f234002e0a2180000275a15c00160800371267c9080081c6240007809b7d0000c080cb53002ed8801c54330000300800a7f006de08078086d24d00003080f2080116f3214648720d9267c000a9738d80018080011505131880560f3adc0004080136d05dc54800e0801bd9000808800a082dcf7000a5c80300803c430042cc800c0807e9b00b8d48048080244d0007d480540b72ac001808011a50068048014cf219400820808c9f00d0688012080069d24eeec803c70bf0c000cc2ee0c00320d6ac000100801ab9069ba080c8,
  0x32c0b00006080017b07d14c802a028a50001c8de86801d00a5748004e0801b0501eba4827a0f54a8030008097cd003cd88042080a4f3001104806e0816949000e18805e075f8400a2135228002c4a0e100048080010108001850f1f41001608001eb08004a300d82500020c6d1000364c3c34000c0800265007774801c08011ef001e9c8002080187f025a30801c046158003208008bf00845c801808012b500178c802a08161fb00017080e48773a8004c084b8e700003081aa081849f0001d4808a0803653002ce880b608229a30000948262080146f02b00880686ddfd802340800829287380802e17c724003208003c72441c0802a02312c008417fcec001660b748000802d6c8008e0801073067224802c07b25c005e8cdb58005c08a1e6d0000408046ad1f3c00301202c40008080056525b3a4801608003016b683880920c935c002e080100f005bf88018,
  0x80044334cdac800208004490246d0809a0867a7d0001448068081b425000ebc80e2052cc80366025eb40114080010f0199ec82a604f84800500ad9380004080015b08001990be5c1001a0283e40046080002507ab8080145c4278003c4cfa200084089738000c0923c0008808026b300327080900829d35000150803e080246b017a64803c08135af00180480120803ad5007e38803a0ac6d4002c7ba70c001c0dea1400260e81480058081a53f0001c880a408036e90005b0838e08003fd047b74807e051e8801f8c8f41800600a207800f0027018001e047514002c0ea78400240804645000434804804b6f400529e4708001a4f97d4007208001a501096080946829c8005006a2e8007801f298003435ae400020391600001227d16c00a0759b34003812721400704766ac003e,
  0x723270005a08013c3356c4c804208000897b3c48800c0800035503d608024080026b0079c8800212337400120809faf000bb080160800283041e7480321e65e0006408000713c26e88050080024b028d98825c0800c07019d40802c0801ec10468f8804c08017cb0319508026081d3db0000ac801608005c9003df880308bc788004e12c0b4005c08049690035cc800a027750002010fc10007eb671b4000a1800017164040801e08003df019a64804a024c5000587527c001aa23e56c03ae933c3000b406493800142000005807100c01c343a580014080be6f001520806008000350800071057021010c080033d41a2e881c2031cbc00260805437003c288018023e58002408004cf034a808084080001f0dcb3880fc046180000630631c0034089c64006008008e1380b2c802c080d82b00025c8052986190003007ed50004402a50800360ee7e40004,
  0x81ff01000080803c0897f8003c248ed00070080003d08000f16ab1b10026080016f1ff594804c08001cf091c8c802a0800c5f002f58800e0802cff07bbb48006045d30004008001a30362d0806201a114004c0803d7900c7a4801ebc5b480002023cbc00700800b655578748024086297500008480a28eb04800020801c19004d9c800a0800e271a5290802a080102102da2c80120800be900a45880327082ec00a6080e02d0006488072c5e2e4010e080976f0004c8845e18914c00a80801c8100092c8124080f96d00506480020800cb30022d0801c02e158003c9da58000680809f910001f080c602a40c00ba0a296cd0000108028458460003c08016b50504a8800c08001b78a9d508048080142f024240802a0801391000e64800e0819c130001d0802e06425400c8080015100e8348046080035f1983a880060846e8f0000b4800e0e59d0005ad5268c052c156624003c080224f0c6594807e,
  0x80474d000ba4804e0807c810003a0807008002ab014280801e08000d3022efc80020800c0b003640800a08154d50007d4804208032b3023cb8803670fd7c000802e16c002a01d27800120801a7d002c24806c132a9400160edb70009e0801349006c4480ba082600007609099610000248156d5d098016e55c7c405180800943001a3c803a08002875352d8803802fc4800240801b8300911080a8619a600010025140001415b728000409d3b0002a01d034000e08000a311aa60800408003f131bbe8806e063a3c002a212558001c1038f0009c08259e70000a8801a0802fab0009d4801e079aa800120800239085ef4800601cf280034081efe50002d0804e290ae4009c08010910aef6c809c0815d45000474815e080011b08002bd071819054007cc780028080027701a7d880240635100054058a88001408002dd0c23c0807e8127d400a2,
  0xb9c6f1000004840e0801807030458841408329990000e0800408a547b000018800608006d301736480421993080018199e7800120800b5700e9dc800c0638f4002c080194503f1548046cf2dd800541de410001208003cb03db6c801e0863c7d0000f0800c08385490000488006080fe9b00440480242fd51c00240800047080036d03bd6d00260800223008d50803c1f0288000a08002c5d644fc80180971a3100000c801e08000c15d367880120e03940002a7cc50006009361000040800f7f025cf880600800b8da5487880e601a96c001026fc04001a08004cd009218804808000e9031b08815608030c7004fdc804601a8e00042032c1c0062ccaeb800661881d400be08001e70da07080bc0807721000db880fc08010f1004f608514080446f04fa88800c6a18e0002a080a76b00024c809e080114509305080060816e9b00194c8040556f8c001e01fc6800146295600012,
  0x8000ef06d8c0803242899c001608018b323c2b080480235e00078027870005003b590012a459624008608a13000cc035858002205e7c4007e0802c5700feb880240800ae52331f081263e427c00d89e9b440248080179f001b74808e0800bdd0034088072080092b0028bc80a8a44aec0030081a1070006cc801256a690003e0801cc902d17c806c44a54400544475fc003a0803e810012c081ac0805a2900945881cc3120f0000e01dffc002a0809da5008aa0800410d6e80002080ac9300b8c4801c08cd8c700002480200800ad900512c80b20600d800980817aef0021e880700800dbd003678801a0865f510001e4807c57701400260257b000542f3c68008825da78003208005c9da8c84801608003a9017f588078080125f006c1880480802db300088880500800139080031300e6a9005e08039cd047fac8020080035b6048ac80a204899800d2,
  0x82324b0005f480061370280072096466300000c812c080453102418c803e080ed37000c10801208020fb0219ac807802c4dc008e080007fdba26081400800af102752082880806c29000e9080fa08042230006fc801a961dc8005a08f194000c38be0400a0081454300030c805a01d3580096080068500605480020ff058007608018c700b25c803010038c004808001b1080022d00b2d500440801aab00bcec80640800e570054548002080263b009038803626ff6c00545c4e5c010e0a721800d20841c0f00029c809a08002bd034200804e080009504860c802a08012d10017d08044036da8001c01d19002a22b3dd4001e09db10002a08001a308003d701a5dd00ea080327700f27882140a2a80003008001cd00e52082000801b6b0236e0803c5d0868011808026350016f880980801fb514c06880100800a8b047bc8800e08000df01c984803c9ac67c002a1e6dc0001008003d77969e08030,
  0xa2b6ec0012c05ac8000604627c00460800d691f3500805a04cb0c00a8067d3400380801613001e44804608002b3080033b009001000207c98401480ae83404aa08024c5042288816a1769b401cc06df8c0006081ce050014a080260300c4002a0800ddb16c1008058b0f0700024080010704d7788026080357b0072a4801608006f10c3cf0802c081ec07000478805e59058c003e08000a708000d3056201007e01b0bc000c123adc003c364bdc001c08001010cfe7c806e08947bf0000a080480809fc700bdd0800a06d944004402e2d4000a080008b04cfe08048080015b018b7080c6cb50d400c208001eb17248081f00385e001d0486d000178080065b0121b080c613083c00500800b9909659c80540800c250056fc80280811b2d002cf480bc53247401860c21c80018186278001c080000d080032924c00100605070c000200800bf5005f008016,
  0x80094302b89080481bb820000808000711bcf108016080195b0279b48008082c8f700094c80360378f8001c1fdc1000560f5d04004206460000a0080115900354080a408025bd008708815608007d31aa784807608001f3164be0803809b7361000010801801b7c000400453c0001a16a39c00642f049c00d2080139f0017a080200801ec70ebbe0800a1baddc005a0803e33006e2881080a2b88022a08003a906c0f481da2bd30000c601fff40052059850001e0800551002f4c8030080045d0fc774804e269e980056c145dc001c01a6f4009e2c6668002a0801e1700a7148028238734004408003e5075bfc808e07aaf00074d13678000c841ed0000a092f040054516e1c0030315bf4004408136c70000dc80a25918f800280801d090022f88048080025f4f3458802c0805e2d0147b080280800a850015c08002,
  0x3812400012ce5c8c001a028f480018084548000c08148130002e0802201d3ac001a0803f3d000b4880240800d4f038fe0803a080707500104480605d1f5c000810c50400a8c1756400f008008ddb5becc82f2080033b05b548815214bb740016080069d0026b8807408008a5006e508094c44cb8017c0b2a3000040800821078108803201a3a4007012c00c0056384a2800461de8cc001e0807edf007e9080d423e5f8002408003fb13f700804c0807e79003018805408052bb001bc0803e08412f70000dc8076076b180002081444f00017c8016937fc8003e080040f00d2f480222b98a8008c080c18d0015b080ea01b01401480841809000564800c01fe9c002a01e4800006080013d02a33c80080bd944009a08012790462f0806c227bf800a4083ed9d0002f084fc0802d9d009df8803e0fa9ac0006080856f0001f08070,
  0x8003f18694a4802a08000b508001c908b4210012080014b01150c8010080100300264c806c7e3e6400080800be1001a2c807809b12c00120e3b6001080801ab10ae910800a10d184001a44ec1800166125c40032080025703ac7881240213f0024626d0fc002c0810693000434803c08017b300122c8048080387d03c10483720827dab00092080baa55c0c005208008510aeee8800c080016100e9d08038081cd410000808016a4dabc0096080051500d9f8800836c18800660803979004c04803c084656d0000dc80280800287be1784802c0804ec100898c8088688b8400547fe3fc0012080026b02241080322d09440052080024100a0f8800613f2cc00180800b7b2ea244807e086d7750000f0800e08042c50065bc83dc087eb1500002480deb13180001e6651cc02360809fdf004bc88232080011b172a3480420801edd044b50807808000470800125920a01000c080b0ed000528802c080392903c1d08028,
  0x81bda3000b1480be08e39803c0080003527caf8810231176c001433f16c001c109d64000e06b9a80048090ef8009608017cb00c89c80040ca2fc003e080025106876880a8682ac8000a33da9400249c5e740006024f90005008032f3000550801e076804002a0ab640000608858670000948060768d1c001819c52c005408159ad000de480101fab8c0002080d939003f98808a0983cc003c01c5ec003c14fa1c00c00d055c0066036598003a081186d00012c800e07f4380024080017f00bd108058080d265006f60807888bff002b80800469150fc084f20468fc0102080028708003010068e90014080035525309080160805639004254808608000c70d20b880240e3170000408001af028f08808693d454001e0806629002ae0801e9555a40016080cb59000f78802c205160003008010c10144408006,
  0x80259f0560348008065624004c083c4930001d4801828acac00420800c9503b85080140801c2d0091a880060805c890004048042080540d005f78802a093835300002c8012080c881007940802a08004cd112f948016099b40001808382ff000150813a0ff5cc002a043b2800b40813c7f001de0806c08096a7001228807608000670bfc348078080021d4ef2dc80d2129288024e323624026408001d30237f482be08085b7000268800a01f17c00fe16df1800720604c4003003ae94001c4f5774000e019a8000601e3940001008057d300e8e08036080163900258c80600804c4b000b9480c8080181d00261480280837d0b000204804e0802bf9001488801208009a301c14c807208008330095d080240836f8f000078803c220a1000082bc16000be08005ad08817c80e60a85f5900000880c006b828000c080a27d00afc080100800dbd001b608252236034006608003050080108026,
  0x1db0a8007e04df8400220656b800120802b4f0006cc8096576b880008082b12300006880f4094e00000c0807507000a38804e8cba6400060803aeb009b4080020602fc003a04b198021e394b440138796b2c00ee080006508000e9053ac100b4080264b00232881100802011002df880160810c81000dbc80440800d0f14b06c817a080366101c57081380800067052f60801c08018d70009d8802619c8d400a005b224000c08009fd10a7fc801208019330011a0807a1fac84000c0ad59c002a098140006408163c90005e8804a0804919008104802818c78c0048080063d0e72ac800e18e6f8003a08017e922245c802a084f2f50000608042081a0f300012c800c054b7c00600450840132afcaa006da3923ec003c02d4f4002a08198410000a0806402df78003c080037304c860803c0835413000348806e2ca614001c080102512252c8024,
  0x3212dc000601b57000c00802ff9001770806e08018b903028c82a60f5a0800be0801139002ba480740812e4019002625c00ba08002bd12fb108008080e54b000ec0801e0898cc000615a5f800469a083c00300800bb900480c800208008f5125348804c085b22b0002d0803e080341300061c8010080055d002e14810e08b13c100001880ba082ad670002dc8012080033b1444e0800203db64001c080081527750c80561b22d800360888d403f004ed5402201863b40122080018d08002ab085bf900968ac13c00100800119066c24800c0803a2b01b3fc8042313c800090129a20006008025f90031e0802008000bf024220801c08060ad000be8801408039af04c600800a09d354300000c800c080085302aabc800c382794002a02185800180800623006498807e5a32940008081caa50019cc803c01c9c4005808002f902187c8012080008b065520802408013f30565c88008,
  0xa0ce0001a08016e101564c80340800b5716b3cc800c086d3c30000248012080e4170009d8802601c1bc013c02667c032442227401380ae024005a080861700052883680807c3700b578800a08011fb00513c80ce080470f0012b8802a01a89c004e35e4f8000608078a10048ec8004092214003609ef99d000018801a48e23c00180889e4001208008290046a080043429d800440807151001370801c08282e5000078808a08046df00252c8002cea400003008005930048e0804008002f500ebe0801a03610400dc080098500719482c0b0c9a4005208004630052b080800762b0003a080033524615c804403f62c0160c2e6ec0026080079f004e888084080064100d700831e080e3110009ac805aabe6b0006408029f3009798804a08093c7002aac803a0801003021840803c09fd08000e02a25c000a080014b08008dd00e5c9002408004fd1d2590800c0800329021f78801e,
  0x800eef0250f480100a46d4500000c8024080043f037d7c801e74d6180032080dd8900090480240397c4001c4fc85400d4080018d3750dc811825c164016208101230002b8801408b1ad30000b0823808008e1175da0804e01cc1400080bfaac009ad820400002080f547000214818a02a7f8002a0802225004254801202f97000cc080444b00a368801a0d0f1c000c07f10c0012063068002833bef8003c0307e000243b443800380800ed500732880340803e2300aa40802008001a306f88080645da2a8002401d0100096080bb5b0094d481582580f400780319c4038a0800e5915149081ae0805c87007fbc8126180000b7bf9d8800e080263b000b148024080db4300121c80a8d8392c001608004070e5728803204479400784dcb1c005816a87400500809053000bec80460b6658000c080024101f740802c08004ff09a7388004,
  0x175164000e921aa0007041e8c0004a084d49b0001fc81a81d4d4405d0080065386462481c20802cdb008c2880080292a8001e02758c0004d982ac0060080003b136b3c800e463d98002a08174fb000af48028323a6c0038040eac008a45aea0000408006b90e473880a2a63f4400080810d23004bac803433cc6c00260820eb700029080780800241017da08006084d1c004c26a29400720800463205128802a08011270016bc800e0801039000dd88082080028d080029301ee1d002624a34800a20808b5d001a5c803008adcdb00002c830a08004cf0547e0818e08261110000ac82fa0807ea7000410803a0800407006024803862b61c002208013ff026118800613587c000e05bd800070080080f001fe0804a080009d0445648028956fc400360883e6f000090800c0dff9800143c0af0004608050830074f4804a0803139069c70801c024fd8006e,
  0x2b38c02b20800fa1326730804808040eb000b40806e080036d228db4801e0817b990025588036080327700047c803c029e0400060800ad91bdd98820219773c02360818fdf0001b8805208008cb02b44c80202c9e24006c0800d2b021e8c805a03fe180028080009708000a33816190060080327500292880364c3f44002a09833a9000018800621edb400020805fc50034d8802a0800977001afc801c044874006edc2950016e080a65d00166481da4f91000052080008908031c80120832a11000108806c792660009e114cbc005e080292303cfd8800204cafc001e79bb6803780ca498002a0f74fc004e0d5ed8004287cc1400520a24e0002a081db6f000174800c080215b00a98c80088b9a8c003a08019a913e57080180800223ad730080260801a8700089c80160968bff00001880121b5d6c00b60b2b5800040965d0002a08002bd1676648030,
  0x80103f0128d880289ac5d800068e14b400300822d0900009c800208006b90446f880220803a1f00050480f0080017b0357e4804a446270002e080048101134c8018080059f070d1c80f0080094d4cdf34803207402000a608007730590ac809c080431f00a254800808001c1080059300c2cd0048080038f13021480364aec70002e0802d4d0009e4806846f44400106545ac00f60800071080007f0cc58900e003bfc8037e780cdc039008032a7033e3c80040703a4000605eb78003202f06c0012080cd51001b20800c080268f0f30988046d53a2c001e356c40007299c24c00120227280060080a331000b88800633e4e4004a080006111261880282d60d800245f4540005018ec60001e1a0d2c0022084f945000060801808003ad26bc50803c073a88006208049b500049c801c080095f303e04803c083c1eb00024c80600801d8700153c80246dc46400e4,
  0x10fc48005e0a015f900000c80b008000f145ad6c80e408070cf0038e482ee12519800161bacec002a081023b000948803003e4180002019814004c08005a70037d480b08e2d7c012c3ef2b400128b6d8000060800407005f5c802a0816ab9002120805808000df012090805004985000040806da50002e88050080309501cb08803a02c7cc002a08034d300a8608024021528002408023f90009f080120833413000114801e08923e100003080c808068d70030e080f0080684d004700821008011c50524e080280801085014cd0800c04c8480078044478000c48d3b00036666c24005a080043f00621080420817701000a4480260805a01006f80803a080003d31923c802a837d08002a0800f4f00342c804201b8a0020c08038650014d8830a110b7400140801cc9000f4c804808015430607cc80220807d5300c5b8800eabf4c4008208144350011b88014085ccd50000d08024,
  0xe8ce0003ca470d8001a080011b0684448088087f17b00012c813a080026b09bfb080240800a4909e7288084080008902a5e0801608010a500249c80608a09e4004a087920001c0803ba700dfc883800803d1f01d5a8816e5ee95c007e0978b00004393288004408046df012580802a081dfc30002a4800a08077c500280880180f88f8005c0daed001e408001a51c8c78806eb63344005e0344700066080565f000744804e0800aab560d7880320848adb0001ac80100800f6710bda4803007eb4c00202a9c7c00640800fa30088ec8150080132d0259a480080807a57007f54804229cb28009c080045d00631080760800a63001ca482fa08006b91a71b0800208006f195592480342d744c0060481e6c00200253cc00c01be1f400600800ceb0524a480228c8bc001c291875c00323e3f3800060742340030d2a63c000a02b7b80020,
  0xa3da8007caf0f2000026f622400302a357400222102b80014085a50002438d56800640805f09000300816a0802c930008d4804e08104e70001d0809a08017ff0087cc805c08910f3000044803c0800a6101bfec8054081180d00401c808e080004fca5be8826008021130008c880f0329cf80088080374904e16880740800185020b70822e11228c00480801c3d008a34801801a47c0010080038b40392c8054b88aa40006080002908000c1167a610014c4565800520817879000984803c08004091d1684800608031c702f190804808007c3017700808008000e902d80081e688af44004008001f700bc9481141a85e4012c0828bc500041480a410c3dc00100801e0105430c80c20801b3b00213881900226f8020a02fae40048080064901e4bc8002080661d0006808072042ba4001608000ad133350802a080119b10a7548002066458002408007db12eb70801e080100f005ec4803a,
  0x80dff30004e080200a95e000ae0800c5b01c54c80a608001df018a98802c0803f7900562080780806fe90012d080f401d2c8016a08003df0093f480421f2e300022974bd40006090ba0001214547c009c080337f01067480ec080026500abf4828e0800fd301c6d082a60c7c94001608003fd6af308801a080188500d30480040806c2b000444805402a054000c0572c40020080346d00130480520801dd70560288038083775f00011880de0470fc0006080df1f005e40801008004d56942608006081ac330000b4809e50a3c8006a0813913000e04801206b22000125ea8440026227c50001003213000780800a970184e0801e080006b2dfd4480920854bab000280803a09f995d00000c80780807b1d005b8c8066105db0011a080a3a90002c483ea9b4318016e15075c00023e94e80028080f47500103880020800bcb2717a480060800b7b002698800a3719dc000e,
  0x2b6448003a08016eb001fd4800e0802f4109bae88058082a2b1000438801e07137c00900800a751b9f8481040807f870001e4801e1da2a8004e3d4594001c08000d31b13a4802a08000f108005d501f8010026023bf40064080375d0422ac803c080012522734c80f80817bcf0004f48178030774011c0818c010007c480066466f0001c3c4398000c0818f9b000900806e254adc0010172974002608032cb034c28805a080da7b0066f48042324080000a0ab5ac00aa82a4e800360805a1f00068c8060a06154005808001bb013a0480b6c24a100022080477100138c80c80824faf0002cc80ac08014cb03e3dc804a0804d270098508088080002b055500813408259c90004288324080040908005c9004f71012c077558006a074e4400360be698001a049d140034080214100a974803008011c3191db4800c07be94000203902000060f683c00703800003be238c802a,
  0x435f60003606bc7c02d808085d500058c80300291c4003408000bf02f274800e0363a0000a0822c5500009c840a27983801560800d79046334804659f10000260801849000d24802820ed34000208000df080011504ff61000402d4f8004a1006f4002439f8e4000a0538c801220800815008c84801008e56c0090078bc400380a03e0f00001480484cd584004814ca74002ecc8e6800840801acf03de90804208033c103b9f4803208012290034d88090bd470801ba1659e406200eb714001e01cbc800603ae8a8000a4f092c000608a91800240b9cd0001208005f3613d04801408314d1000074804208000e3072500804008000df2d91808036089124006602b038004e5f61cc00120808909001068803c081f0690011d080023be754007e0e8130000a080065b422b2c80424682580038,
  0x4ca1ec001c080ed37005244800c08006f148b0648092080bf5f0009d080040848d9f00028880a2080161500ef34808ac32190000c0a342800c61ae944001a038df800f424a6b00012080080502547c805a0c6408012e0805e490004ac82105d127c000a08252cb000438805a668c94002c080803f00919c80280825001000684807201aaa800361ec294006c080732b01bfe480840800e3500284480c80805cbf00839c80300803fbf000dfc839cca855c00ea08004cd0643608010081ec5f000a8080540800ad913e52880201000011b00a6880843b9770000a08062e9000864803c08002a1537c9c80380800ffd09cb9c838e0803a6d0138d880020308cc001c08065f300093c807809298db000024804a0801c27002ba8807008005db004d8880060844a4f00003c80185c5b6c00060ce13000480800029a47c00801a6cb69c0018b22164003c080625100b7bc805a01db300088,
  0x7dcbc8006c092a60d000030806c08035bd0007f88044082a71b0007708018080138b022d2080bed96704008a080101f06879081ac062938010e08a224004c0805683002964800608037a3000ca8803c080595d0003c0802c080215f000b788240036718000a039e7c000e126cf8000a081f5af0001ec80ae1ce8e802fc08e8079000010801e064c4c00421034500016080b0bf00030c8018080166d02ebcc801a082307b000a008036080358f01529c805e8c038800ae08c94d300002480aa0800191025b88800a0801e0b00080480c0080044f050cac809e06f038021a080080f7f7394801808024cd0029dc80080800d6902bce480b2039a80011608762970000c4802808000e501329c8024080016f041964801a08045d90004d880c61cfba4003c1000095041854801808003fd12df84838a080159b11bf4080600800a49048680809a080067900b4248092370d3800ba08003cb15bbfc804008000a308000bf0682450008,
  0xc55e400be080ee670061088002040084004623eff8007a081b833001bf48094080044300f17480020800043080007f0740a9030a0800745005ae480421f6e0000022fb73c0004080abd70003b480c8080008b02699c8024624ea40028080b17900137480080a040c00ac1185b4005001c0ac00400217d400b408004272df2ac83300800139437844801e08052970003c0807208085a90001d4806c051fe4004208007ed2ac3008002145154000c01b884005a080041b5c6710802a08db27100002c800a841008000e0800b9b0015c4805a0800c7301a87880663f3f2c00960834b65000500807808000a30de2b080b808030ef004fe081580a3f83100001080c0089ff7300005080de080ca9f00019c800a080010f01a6a0800c0210d8002c0c1f3000040801cb7025128803201e18401ec0800fa13e7374809c0548e401f608000530800595032e69003003b3580036080062302df84805a,
  0x8007cf00498080300803127022ce080a8080a90052a10fd2400a2140fd801060802af10082748134080100300296c801c08010af3e7e348002686738001084a9c80014080015b0275c080160c6ffc00366406c80132080034700936c800e51ffc8001008000350800281093649001880bd88005628549c00360810c330001c0800404a148000608237ef000d8c8024052404000e042a2800d0080159100754880620493cc02aca27904001c080222b00ae3c80120800209009ab0802c084b65b000058802e08023f90012fc80540824e110000e48126082705f0000d881680801795001908803e046c1c008a080050311a928801608051470005dc8014080179f2125b4804608001f3009b28804a08008ad09c9ac8090080062b009f3480d208045a30004f080160801a030051cc81ee0817d2b00104880a6080063d6cb9348020080271700870481660800c83103bf080120dd91c004208008710110e88092,
  0x5770b801de076b6c00d208019a900121881380800119113928801e024a74002c08390d90003048024080142f000efc802e080d1690014a080143a35b800540801feb043510816c3f2fb803d8080046302bc38801481dae0003c108238001e58669c00760800a9f2c844080083b2eb0001008005ad1b9930803808006fd003020800a08034f105fd84800803def4006408045f70033e480369cf0d800080827c410000c8803c0800199080024b0114410082314f3400ccb204f4031a080288100233080c00800b8902a350828e74270c007c080031d0071dc801a08005cb02196880223cd35c003e0800c910072888012080b63300197c8028089abc70000cc806e08036bb0021c880343cbc70002a07c104000601e8d0006e08029bf00dff480340804b59006e648012088584d000048802a08005ab007bfc8014081bcb3000b2c80164fd3400096080be9f00768c805c05968400ee,
  0x800fad00165880040801d7d0045f08056540d6c0022080015d010200804e09bd93700000c800c0800a9300678c806e08015c500b2f0800a09a6a4003c317754006220aa6000b235a3cc00840800c83145d6483f0aac094009e0803b71000728837ed6ced400b2027948000e080534101bd7c801ed2e860003aa1dc6c00da85a9a8001604935c007a08017f3055478805403dcd0001608009e3010a7c800208000654e4f40802e03c60c009c080079d0daab4809208013430012e88078080138004838b11800ca08009a3669b4c805a080002f08000fb06bc410006080033b00495c80fc0801d9f004b9c800201db4801f2080010707ec1481680894cdf0000ec81d20820047000420805c08008a50df778800a179b5c001e08013490227b8801207014c00380c3b44006408004fd301a048060080038b03690c819a04c3d800282dcdc800620801433000fac8006,
  0x800c11006fa8805c080156b000ac0804673746c013a080bd6b00704086f6d6838c0022080051100c93080060806b9500a17c8030081d18500186c807808006fb0854dc800e46db7800580800fa305b6f8800e2f045c0028140c3400065ce3b0002008013d500647080061255e400100801b4f001614800e085e69900029881140800827084740801c080042500c43880060a686c002408124bd00207c80060803a510007f881340800f6b0179c0800408006076740e8801403ef50000a583bb4000803343c003c0812fb3000a3c80349fe42400240fd89c03740800209007c1c84b008b2c3900004c80de08017770c4940804c080a65d000258802635d8bc003609355000100800a8b0085b0802a0800083080071f03933d000808092b900335c8022102738007808c1a8003e08030e5008234807c0800469281d6c8020611d7c00d0080032b00d71c802c08007cd1ec07c8046080002f080003d3421810044,
  0x80048104cbf0801e0802bbd00f894804e020d1803a869b8f80284080009508001671e37c10012081c17100008c801806e324001c081b0e5000cfc801443147400700800067024ccc80261175e0009408003a1185538808c080007f058160800405f2c800bc08006113bc5a0803a5214e4001e3b5470007a0819b23000634807e08001d3da0080810004d88000740800599066c88801608152b7002a24800c0f9834006e0801871025798810e08004930063bc830c08003b30353b482880338fc01c20802d1d000ad08094080079d06c138802c5ad27000460f735c00124d778000080802a8302b570806608012711317ec8046083eba30003188030080118304c9c880302ae358000c08039a1004ec08012080035f03501c809c032de40006080049d05a438803008009350058c8801a086c31700005c800a080594b00d3b080387c6b4000400306c000080803e05037f90807e11de2c005e,
  0x1d5f8001808002cf26f74880a20801bf7000fb482fa0803707005ac080840801bd90897a8800e025cb4001808e572f00001c804208023dd000a58802403d2a000100800bdd10068080cc256de80044642b60004c0800cc70180788140080179f16cb88816e08095170001c4812c8d9b44000a0856b63000300800603c0b400301a68bc002418f9e400ec05c6fc0012080013702aaf0803402bf98000201bde4007611ec980002080413300278c800ac3cd20002a8588ac001e080416503d530816e103ac402d201b89002dc0b2d9800a061e4980012080077300708c819a08214a900008080101c97a0003c7065180002096064007608530870002b8800c3370200026082298d00059c8024080417b00b77c800a23b99800560801597000c1c804808194570000bc802a0a3ab9300000880a80800293064328802a3dbd6c000a,
  0x1700c0000c06a088003c080ae130051108042034174003608065ff0029c0802e0c0384003e2b59f8001c0800cb34a4f90801a080502900064480300825e530000bc800a080faed0001c88032b984b400a8080378d06be7c804628c5a80002084fc4002e08ef813000048801423f2c0009a77c904020a379638002c080c6a100016081bc0825ca300042880ee6e9b8c0012080002f054528801803f34800800820897001478804e080ff7f000ea480100800425028f5c804a193ee800ac1fae50039208009ad0c021480104b3e1c006e08000fb17a430801e76451c002a39da60005828cad0006c0800b03005268800e0595540190b2710c000608067c1009a5080787a15a000780800185af19d0817616d624002412aa6c0042beb77800d8080207d0a8ae8807c0804219007c50806c155358000208080470078f48046,
  0x80279d001d648066080008b5914b080500800313006130803406814800a8052788000c078720002a080541100cbf4801a174aa8001e080027703e29c800a4ec9d8006628458c007808089c30052ec80060804d65002280800208001af041294804608106bd0000f0803e02caf406c0080746b011a94803442908400f090b0f400120800ad91958e88090484c68000608048cd03ddc48012080127902995880363092ac001a080f3670014188016aecd74006608314650007e0800240ba54009a01ab9800180837757000048802012999800600c4888003609c5d400064aeac0001c346488008439288000c0080425b00090081560809feb00ecac802408008e1009f9c8026080109d08eac080483e1110003408016550015a8803e08190d300073c80126cd7f800ee1c8b1c021601cda0044a06b754000808303830000dc801e,
  0x8061e1004bc88012148aec00e208001010800233013201003811b1b0005808004431a00a0803c68191800c20801d5d085f4c8010080063d1fbaa4800e6486c8007008002a50a7fe8803c02fbb0003208121f70000ec800a05df78004408016f70a47708024080a1ed000868866c0ac09000520818f2f002694803c1800011125db4800e080422f001e68802a0810dcb0002bc805e0807075001c68803c9d185000180802e5b001ec080020c61c40016080478301e210808408b662d00001880b4023d6000245014c800c03c11e8002006ea38002802cc58001a08020470047a480180801b8302e564802229c6a000c0d92f6000020882bcb00001c80120256e8003a1ecb7c0032442a2000840800acf022e98801638ce2c024010e72c00748cdd6c01080389ec03a2383d1001260814c23000184806c080081508d19480546742b40004,
  0x8012d100780c803c08002930114e4801e0800a67005e5080ce03acf4000a0802c59020dc0802c02cca8006476cfe00018080354100b7f0804e0801ae3024054807808001c100b8ec80140328fc00ca082cbdf0001988006080079dce8be4805c080652f0035848102158c2000100800119013440800e08029ed0b995c800c3f06c4005e08039a70005d080360829c7b000714802a08027b305db10807209b8b9300000c81160517000030215f2000940803fe900a5d8803c0800c3107a10080140800aab027fb880280291180014080e5370001a0846edaa08c0286103338003c0822000042b93fc4002408000e501ec6c80083a531c003c081268f00415c8016081267d00258080143b4db800180c99e8001c4f4730000c5dae7800f0043a28003617c64c01a60e86c0000c0800469031e8880767bfbc4001e0800191080028d01b30100360815a510004bc8056,
  0x803b8101a90480021bb138000a0800655008a84800203e57000529cce04001a08655d50001188018075d18005e0804289003c8480b608009ef00d52080308a7900007801de10007c0940f800802f6e580012350eac00340808465002f1c809051f51c011c049c7c01540809ca3006474801808012fd0d7c3480140800d4f006b0c808a01f220006c080cfa9000b98804c08009ad0058508042080a4ed009c5480360800133048840802c180f6804b62d63a4001811ef3c008208002331df0b8801a084da310002a48024080056500959c800a08002e31ae5788090029e680042080dd150006cc80900809b270007a480300800cb3015a148066501cd800080804fa9008848803a088507300003c80360813ad70014588026091ea400100800e751b37ec800c08006650138e4809043a61c003ca860b400180800f5b0023c48042670ed8004e080e9950050c48024,
  0x3533780004080984100c81080980801645061900802808006bb98c0d080060825b400180805567004dc480300807e7900204c806017a33c000208000a30f19f0801c0800bb90b0aa8802ad22a6c000c0ffdec006213e278006c282a9000065117e4000602064800780de7d800700800bf5190638828838a79802c0080c325000428801208029a70de9748030043c4c0058047634007a08002831342f0801e080e2c9000514801e0a0b68001e080341300233c8016080023303c330800202fa64000408043e100948c80ecd0d744000418218400020c1a2000e80800043069150808a080976f00dfd4809e0800e21070880813c0800f670014888074080166d0d50208130080539f000e408008080a5dd000890801c08028c10051188068055838009c08018a706af9080469ea44402a208000a702bea08130080adf3001d40801e21ba6c00d4081d11d00008c8058,
  0x8089ef007d04802c0b0cb4006608136250028a08018759cb000ba05542401d80801a031051d4826c081e9c70003a4804c080253d004d6481b020c9ac02485bfc94003005885c0016080026b10a6a0803c48700800861b6784001008000b508000e523dc0d0038429334003c08033a300404c807008016d302d054803003959400320d7230001c080130700bb688014080050317dd708004081002d0057d8800808002c5009178808408000bf08002d7015d31001608005b3009744803c35bc1402120d709800ea0801d1b04e914801602b908005a0366b4000e26e04801a208151db002f7c833633bb680030080025f805248800808017c916cbc8800a080009508004a3047c35003c0813379000474803e02a5f000c41beaa8001408427ff000100805e29a3cc00021004c0006408000b308000d30288a90024985170004412ca4800724949ec01fe07269801c8,
  0x127094013c0802a6d01782c80960810ed900106880bc080328d028300814a082d4d500016c828e080abd700035082a60815c1300044c800421f564001a080139d310df880181b0dd8001c0800a8b00bfa0801a08011450021a4804071445c005a08003f1004488800c054a20001209b43c00120801e2b01f518804e0800107b7725480660802b6900825080960802e9701c50c804a095a75900001080b410d4b8001008005d12224c88108080229d0018488014080153d007190802808035ef0031208320527960000a0806cfd00d7c48018080124105f9dc8002127618000408064ab001fb08068080085363fd00804808001cf08002f900d61102321682340080284254001c0800e570d23e4802a8e0f800108211590006263afb400120801e4d0ba6f880cc02651000240800ddb0aca08801c08b1ae10000308018080091d0054c0802408008e901fa5880188851c8002a02fcac006e026438000a,
  0x801b4f0008b0824008069f700055081480800115080032b043ce1000e05095c007e1b7d48000a03705c00de0cc858004a98bbd400780873940040080558500de8480247e6ffc000802bb44001608002831870b080380811a95002bc08084096148002420d5b0004c096498003c08000df12b5208096081cf3d00027c80060839ba1000078804e0800f1710c40480240808ecf00ae3c802609d07803b46b8a5000041e0eb80072429d8c01e208000c5080010f074ea1030a68b404002a08000df038748802c0c6920001e080363b00b76480880a062c002c10ef4c0054081526500013480360d92080016080102b001c14805408033470007d4803c080c06d003e6480485993f400080224b4001608004810a2d50803c01a838000c0800e87103d4080780806e1700d4108020104810002e0805ca700b9dc802a08006470151e0803e361c8401a4,
  0x47b9bc00666cb628004a054ecc002e05af7800021fd89c0006080285d003cb880280800883009a9880860fe83c008e08004c700510080121d9eec0024080193300114c8002080749b000370804615bd3c003006d824002a0800b8d029a90811a08036af00b49c80120850b9d0000788012082b87100024c800c08009ebafef2480867ae9100028080a5cb004fe08224bb9178018608f6a402740800f29032d8480c008136db0000cc80aa2edcb000820800ceb67f974800608003130a68c0801e01ee64002a0801a2100375081a409c018000e0802eb1001ec4803c1f8104003c1f25b4007e08286eb0000a080120810e4d0030a4802a0240b8001808000e5018e688040046ab8000c08044d70023a080300a734000180801ac918ba3080020803cb500061c801c0805e6902811c8060a2dfd400067d2c680036227eec0192080250101e25880a4,
  0x8002bd15bad8800808001612a734880a80d2c080036062d9400305d5b64000a44fda80012030bc4000208002950b74f08052080a10b00375c801e01bb100092117d6c003c45aa740090806fb4001c3d3854008a019c0800862f1dac00a8080d21f00028c803c080080f50e4cc801e0271e800b208035a10814d4800c080154107d31c818e080a49b00b4a081da2aabdc03d84cfcb4000404164c004808006a143095c801a0813b2f00073080a0533e50000c10000a71387f8801a080079d01f594802844067c000e128758002e085deef00005480384ca4ac004608bf20001814c43000140b030670000088004055b000012080160f09351c8048081cb710005f481100805e8b001a74861e0a40b0001e0808eb10034e4805e08035d5004a28805489b470000608002097966a480360800a1f04cf38806e0803d8506661480dc,
  0x80087125d8f0800a08001f3011e7480202e3094001c7cb9b4003806346400160802c3506538880f0074478000201fae400160d02a8000602b58400cc032e5c00180484440038a966ac0036bf4748002208004630294e480480801069001aac8068044014009a040c5000ce045d7c016808025270041e48046080006147149882642b6dd0008c0802d430a8c2880843f95f000303f8090007229e7a4002e07edb000780569a0002c08098b1008cd8828008013d91edc688008080023b0117e880822470ec00140811e91000cdc8066082f5310007c08082076ecc009008c12400ae72e940014c08004b10093288148a0810800c608003010077c480360b6820002c080634f000ea8800a080137b07f0a4800e08103210008d880705c2e78008608051f70030ec823e080a53b00021081ac3dce080040,
  0x80a8fd0002d881140351b0019c08017b3003df8805c08070ab006800801009a1a0003e0857763000034801c04e6240032080a10f00020880220800a6f15d65c804404e004007e08001cd11c900808808003290068d0824008062a5020670811a080017f01e33c8002080dae70031b880a004e67800260901e4021c096b8d500001c8354c7b55c00120438b8000c08004eb021fd080580a6ce0003002b980001208035bf01245c801e0800a6100bb20806008002651006e080300800b7b004e008044103358001e024d9c000c22cb8c002a0977f6700001080b208002d72bab8c802008019fd05e4748018080790700adcc803408001bb08001df03251500a41648fc0078241fc40010080037113b99c802a046278000c0828999000150810e083ee9700020480f89e242c04f201f06000040801ef7019c98803001de98001808008ad00457880720827e5100063c80060e03880044,
  0x1000035086570807013e090003c03052800240811f6f000870803208001df02dcbc802a650b28000a1f842c0098228644001e080a423007e2881d208a375700003c81b808000c104084481cc08002ef0189fc802609340c90000208018020630006a301e9c0024100b3c0024080038b75bcdc802018708400284f68540026080025f00f41081487caca0009c1cc008008608855050000bc801edbb260001e080ee67001a74801808094e10031f480e408006f10147bc80520806c7d0032888330080220f0076088006500e44001208019c721c8b880620819cff00008c801c0801edd0243cc804a14e16800102df588002408005e7002f4080120808e690055ec8098203954004e54e810002a02008c005808009fd003e0480486f0084004e15ace000241b80b8001a0820bab000ed4803620dff800186ccdb8011e079e9c001a,
  0x3cd2800240683c000060800c730027f4805806a53c01460802b69036cf8805e080002907c6d4801e08003b3009780800808024df0028f0800a0f17340048080d37b005ff48014081895b00109c800670f708000403e730003008005770478b0800e080329f00524c8006960a28002a7e9f4c00060cdb3800960801777009d04802e4744e0004236ff2400c008bb09d00002480da040ad8012638a64c019e021ee0014e080321504992c815e088b88000c0800a31002a70801e06b17c002408002770ae844803a080170f0218e8805c08016af197e40809a0803aa503f8c48012080038f0076388014080307903cac0809408105cd000168801452ce70000c1c98080010883788000c0802fa5005be0808a02823c00680bc9cc013c082c20f0000e4800c080055d2036f481ce080452b001410821c080069d0b935881d6100724000c080b309000bd48012,
  0x8017270fa4ac80d80881e41000084800608000a37fd7a8800e083c7d90002a4801008007797920fc801e030fc0005408016db2b516880126bf6dc011002037405dc0e3fcc00be083ec7500012080065f175c002a0c264000500adf60001c08020ed02a0a8807a0853f150001848034b1021c00080819f85001634803a0800a93007a5880320800655086f74804020b64400061042080020080221b027ef8800a0809c2300080480ba914310002c0263f8002808004bdae41e88020a899f8009409804000020803cc700f5fc801c08015f71b159c8044080311903dd74801e080008908000a30373c1003408dab0d000048801e083010700009c803002d74400260802a550011f080100e4db0002408017f51e17e880660800db700c1ec802a0808477000738803c160470009c257358012036b658065a5683ec003208003e506e2a0802408002ef3356088034080013900d3508014,
  0x8000251c54008114226a7800120a2d6c0052028d70001e030b4c001808002dd016fec805a1061100008080042d3c95e0802a03058c001001a43c005a019cf800c0080455300f22880140803383001e108030080295d00bb308028080014b0140a08090cb16c0001e08006a30038dc806e0811b6f0003b8804c4d1cf0006e08033eb0212b4807c08001cf0c64ec802c0803eef00b8b48190081bfb500036c80b40806dc10002c4807e5aa1a0015808005090b891080480802e33044020857008457070002c08012136bf400700805b0f0030b480123d34e8005a510fcc0020a3c18c002e671238002a0810583000654800cb56f5c003e87e6600004080147500f8b88066087fa690000b4800ea2a790007e08034d3000b5480180802033001f9c800a0800c310109b0807e0800f43004bb480301f03bc005001c99c007e94df98001e0802b27027c748004,
  0x80d3c00f612d15800d20800137026304809610c0980096081fad500074480aa080011b00db38802a4ccf3c00b40800125080020908749500100801d990015e480141e4e2c001e0820cbd00053880242ae93000280802f8300312081281d2e5000b802e56000f8080b33f0013f0804c098118023c080098502a76080480806dc30015b08048038e4002a44490580062445edc001608009490074b8800e0231ec006a080110b001158800c08023c500e2808002155a1c003a01eb88003e3f924400420e4098000a08003370102fc803655861800a4080022d015140800c0455380052080962f003024807e039318009006b778003e6a49a4010e0801c8100167082403d211000160419dc0008575f6c00160803899027018802a080042d7ade64800608019b5000ac8803008003135da1288054a3e18000807cc1800540,
  0x80006708be70804878b42002d0157d00011e020ed4002408018d100c57c809c08319cd000834801e080011908002e307c8a90048080050b0a89788002080a41d0085f48088072e3400800805e7500245c80060bcc08005a08004eb0048d480041d2bb4000c3906fc001e4a530800144a1aa0003655ce5c000a027c60000608005cb03d28480480802975001fd48420080103f0072cc80e60bc3c8008208021e9029274817c080de97001b64801e08010a50010c080240ec12800d80811705004ee880c0046688015408002f9006de08014058118000c9f09e0002e0803fdd040e848018080028701362c80060801c8d0007f8800e047c9c005808315d90000cc804e180ba0004a6c17840346096cc000380dd230000a0f46a400060800c9d14f9d08018080cc0d000a8080d20803f3b000444801a080199900d4788006d4572400a8089aba7000044804c,
  0x8009fd002e5480ae0820a650000d0807ccb07a8000e080046904c7cc80c408045f5012504800e1ef4a8003c14fa20000a471c0c0006080024bd01ac0802a0800f59330414806c0684b404da080136902a4e0800808009a3037790805e08002dd014cc4801a0800f0b0048a0804608004550175bc801a4071e000060802acd0cfa94804661a5f800260807357003154804208001c908001f700a29901667d42dc007808005cf054e7c822808004cf00f45c80500318a400280806b2700258c804e2642a00008ce32900012131c14005a1fd2d8007008029bf00205880260e5c84004004035c002a08003b9022d28802c0a45a00016080247f011a6c80080af4fc007262e64000300805107000820802a242fb4003c0800463004c6c806608028ed010dc8803c01bf10006a041c1c01a6476b300190081da6d000150808cb87b78002e05f40c00b6,
  0x11ab3000a0080004f080006b16aeb1016408d0b71000028800a08007e1a1b92c800e080052706c218804c0800049080008303ed01005c080863f00da18800a0801afb025df480f801e1f401080207f40144080060d003dc480a208014a10bb82880e4b947600070d17540001808000290987f0801830afe00002081bfa70001048036219250006a080454100065480503b6294002a08011810010d880420803e5700c524808e080782500b1a880140800c2f0024e080d05820c0000208013431f2c148094d02234007808025130cb7e480380800101018c1c80465cb1e800380802113143188808206a11c00202b91bc001c0801421007e54803c16eb94005001e514009a08002dd0e1ab083e47bd60800121dced40042081494b002400800808229c70002b0802a0274540030080d3a500232c813208001070e9878804289265402080803af301338c804e080732b0011888062080004f03604c803c,
  0x800cb50bb7f4802c3e924c016e080033700a070800a080d43b00132c80140f9e14000a08000433cd8c08048080b6db0002d0819a080122903bac4801608000a753691081380800de701b06080da08036b90005448012080010f091168801c02e5f0000c025f0800141dfe7000b40808c1d0032c8808e080bf0b0042e483500807195000a64801c0d8b4c00020802875001090808208000b52902d4806c64e534005c08093b300364c80fc0800925001a44800a3359700032021d84000c3ea61400120800dd52921f0802a080556f00915480be080007f4dd42081981bf9f002d606be8c00140812a85000ebc80666da6f0000a080052904877480020c91b8005a09025c900002c80761687f8008c082725700028080a212ebdc0030080c0110001f4803608cae5b000070804603263400680800dc9016afc803c0816a2d000194816c3fe64c003056ea64003c08072ef0048e4800e,
  0x80f1070007dc802a080a8b50023f080ea6845a4009016a35c000a080016108001c1012259022208003550504fc80320820e0d0001c0802e1d72340032080009d3bec008046080023b04f2cc80080802c23003ab4802a0230f000be0802027115c74804a0808587001100820808003730864308038d5b380007c080085300850880561034d4016c0800107080017f0c37ed00781078bc012204e710001c08e2763000018805a6c80dc0032080015d0744808078080004909c3d0800a0c53940044080a60300017c800c0535b40024080266f07837c825c22647c008c080021d01672c802408289070001dc800a7a872800ea08058c7006ce4800818d79c0082080001f10d880807808005b302b6b0808432f958001a516b6c0028080025f0dc11c800e08002f500f92881a208029ab00119481106c9df401cc05bcec007a0801337409058800608131c500341c805296b71800260803a510074a4801c,
  0x251540022080032900490880b0088228005e0800679026f7c80600f20dc0006080128f00ab9080c00268b0006e0ef0bc0010793374012208011fb000dd0816c20ce6802e40f5f90004e08002691f92bc803a08024190022808066918534006c0a4d0c001a25a3a8007e0807a7d00472c800ca0aa4c006008186430006ac801e082dd15000058802808015bb005358805a0809199000f24800c0805789001a7c81100baee6900000480343b081400249de41402480800139080092300d9cd013608630110001b080240800067bce1e8800c0b0250003205e8f40012080011b080019903158900709ad118000202828c0046b906e800565b285400ac0801e17006d8c80c60806f7d00043881ce0811c7100075c81aad6ba68000c0800347187a408026080bcd1002d74808e0f92b800180fcd9800263f9034006c08013d9010964806408085db00308480bc,
  0x129eb0000a080ea89004194806e4b23e001500800239010c40801008f54c700006080320c3d9c5000004812645427002b8080a8000dc08008dd06ffa8802408022250331808032080031d01421c801c08006d9024e4c80484e9fe4003609d8a8001e3233c4005009a57c0078,
]

theorem S0 : RSFrame.seg 52065090000000 52065090997292 0x411441000110541514450114550400415451054551544514410114110444414454114410505514010004511444411405114150544114400014551541544515511154515514155554455555555515555515510415554515514505504414544555505515554455550544455555515514514514555555554415454551554514555511515155551554555550554514455514554514550414115555554550451414515514515545514554154154515155415514551515555514555551554514515455414555514554515554545514554554554555555515505511555154554555555515515555515555555555515555555555555551555555555555555555554555555555555554555555555555555555555515455555515555555555555555555555555555555555555555555555555555455555555555555555555555555555555554555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065089991808 0x0 D0 8102 = true := by decide +kernel

theorem F : RSFrame.finOK 52065090000000 52065091000000 52065090997292 0x411441000110541514450114550400415451054551544514410114110444414454114410505514010004511444411405114150544114400014551541544515511154515514155554455555555515555515510415554515514505504414544555505515554455550544455555515514514514555555554415454551554514555511515155551554555550554514455514554514550414115555554550451414515514515545514554154154515155415514551515555514555551554514515455414555514554515554545514554554554555555515505511555154554555555515515555515555555555515555555555555551555555555555555555554555555555555554555555555555555555555515455555515555555555555555555555555555555555555555555555555555455555555555555555555555555555555554555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065090 * 1000000 ≤ n → n < 52065091 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065090000000 52065089991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065090 <= b) (hhi : b < 52065091) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065090 52065091 RSData.cov b hb hlo hhi
