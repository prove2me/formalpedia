-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999671
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:36:25.58357+00:00
-- url     : https://prove2.me/submissions/cb48c491-998f-42df-b819-41fb1ef68ce9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999671. Every even n in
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
  0x5e44a0007e0bb9c330000048004080052f14889c805c460ffc000603eb48008452b0b0002a082fac70001ac80d0081443500078c8026257dd00040126ff000268f99ec00061c48b80066080089f242bc48012080074503fce8804c090ed000240800f590d789880e0080202d008848802846f87800621262ec0016095b67d00001880360800b8d62e4c4805a0285a800d80801723008c88816e08001d308002f50376a5031e081b905001ec0830208078d9011d2c8142080d343003c7880140803f7d001a90802208018d70168fc806054ad94004803fc0c00260ad930004e10049c003c080018d2e675c805a0802b8d00812880240807b77000da08058080032b078570801ec43e54005643860800360800833006ba480160ce370003808003f13e2600801813c910004002fa90004808003d7071ac0803c18d2d800180804ed703889880260800f9502041c962a,
  0xa5433c00660802b7b0408d081f6081858900033c8032430e20005829dc90000e08004e113f814800409c601900000c806e09423fd000010800a0801bf7000e04803286eb280004080012511aff0808008000a3ad7f50805405b2b8001c01cbf00012a641cc000c0800653002d9c802a4e1800003c080061f005fe8802408005770bbbc081081e66900026645ebc002408000ad8799c4807008001610184d482ac080206302edac861208a25650000c0801a7da1c400540800ae704868c806a080358d0009f0801a0800a6700169480480808cab001c94800608acdfb000040800602db6c00ba10000296bc24080048fa2e80030326058000c080015d05304080260c86d4000a0920a000320810d3f000e54800a0810693000198805c080079f1d62f080540203a800e80800dff185f88855a0803847036b1480be09f0d8001415d6a000700809c2f00678080020802add000a4c804e,
  0x3ebfc001808021a10e43ac805808005fb00b6f480f6080001d2961a8815010c5a8000601d574002008020890142348070862efc003608006cd005b50805408013810206b8809226b79c00060dff2800362a7bec00540800821032554802e081f5370003a8801a08006bb006424813208008cb01045080640800b3f0c95b88138045eb802ae8e6c5400d6080698900ab30807e263634000e240218002408000bf0c9a7082862de43c00900802b69001584802c0800751022d8480822b9fc8001e1d02140024034df4000e080e4230012f880163d28ac001a08000d317bf8880360841f9f0002fc804233fd88000c24226000c6b9170c000c0829f69000d1c801004f794003e605c20005a877c2400be080024b0177f080b4080148d03b17884c40803191002f8080160732cc0060080006526580c803808da79700002c80ea08009f504f690814a,
  0x802b4f01ac2c80109544bc0008080b0bf00037480460800095107df0805c080035b08199880580800a8b21af088054080006506f60080060998c4004a0800e09002fe0802406e518006008006cd10efe880300806b9f00578880880d480800140800c5b0018408028861cf000020962e40066080150b001820810008000c516626081aa01f59c046e08000c7023f70829a06bd9c001a0372f8000c055090001608e164002608007ed0a00e8800603bcd4003608009f707b5008006a4272400063a3a08002e0800d8125e7d48030080b23f0012e480020801ddb00750880903150580030095908003a080204d000e4c801e0806475008d18809e08023bf02a9dc80280816ab9000b4c804208030d7006a0880140f4940014a1d2a6c008a94d758003a080224f0f4b3c802008013c30038bc800c083cd1300040c82f204a3e80228081ea5700025881e80822bbf000308802a,
  0x8404800960800c11111fcc80aa6a3be801480800427111d6883e6a59d24000606eb3000360e35cc005ab3f1d0002a247624001c539514000e0801a4d001ef88010204fa80066031344003622dbb000e0087d93900007080040800233053178802a0810cd300090c809c04f52400120c6678003c065100006e08092f300dd8c801002991c00686293bc00423602300004080038f0fe6888024080f4850046e0803008000d30df800828808356030000f0803c08016af001d88802c2b6be0006a2439fc006c0339cc007a080025100a28080c612d03400b808027950449f481880b8c9c00b202cf7003f876a1e0007808017e103f730800c0816e410003e8800c080007118a30080101cb720000c054498002a080051b00564c806c080260f0f65f4800201c8c8002e08024dd01ec9c80361365300002,
  0x2a390001205984400020d7158000a3f201c017c0804723007e8c80f008018d100159480ba08009357548588028be0f9800500385780046080003b05d744802a0702d8002a090ec83000054800c08005f315a014805408017b3000f9c804808034130004ec8012080008b021270803608e8b5b0000248002080019100a7e080760d395c011a080055101794080c83cab5000dc0890ad9000108803c08000a302d900804a724f3c000401ff1400240b991c052a080089b616958800ad3476c00140805c47002134805a0801b8300af7880940851d750003308036080f751001f8c8002080a0bd00254080d00862a9b00006080300800aa9090240803c0800e21063a388050088388001874d1a8003a08003f501f9a4805030e0ec008408285c500016480182653e4033a08018c1037d5880443db550002a08026dd06cddc800608188c3001130804608003df18ccfc8002080f0cb0009408064,
  0x302eb00002145de4001c7d670c002c024dcc006c082834500013c80b20916e0007208c75400420800089051e28803008010fd162fa8800e0fa07c006012381400060804cfd000a30802809372000062020ec007851327c0008080368f0019cc806a08016eb03144080080802c090391f0802883c760003ed463b402e2080023312d7e08150090280003c08601800b80806d0f000d68801a0211f400ae02de78021094194802ac043e70000a0803b9f0015fc800608080f5000e1080902356b00006080c8b7005334803625189800360728f400240801b4701161c80260800fe904d948800a09269fd000024801208001390800151027061005c2d3848008e080179f0011dc80721a935800020801d9f004eac80520cbc400012080017f562b2480080805efd000e5c802808759400c0080184900f7448012af4e080054,
  0x8009d9009d5c801e080029502dde0802c0800b7b05e31880040803b590681c08006129c6c000c08001510160bc805a01b3780078080001f0e7f1880140800a9f9155f0800414c0e800120806db1000594802008000c5056e6c800a08005a71a43f080ae080076d0803ac8050080336701f724800a08000df0171c0800c08107c3000168802650707401260802d3b000c10819054d89000ba0800373005cac812601daf000420801cb50372fc809202edf8006a0921e4018e03273800160801faf000b7c803601f0800014162a7800780800ceb1af2d8817859d4680020021f28003a02808c00180802e1f02d2048014083bdc001e8425f000240819ecb00011880121e39ac011808221db0001ec8086998de800a20bfe86d00000482d68e8fc8000a03537c003c15084c003621afe000b484b418023a081758100018c817a0c10b00030,
  0x8008bd00bc3480207bef2c00601bd63400363fe74000120800b030061e480520800fb5093f488024080009d0417f080e01058f0000c3e6ee8007c08003372bd160801a0806fd3000fa480124bbe48002a0800c7743f8ec80100800ceb1e5f64800e081ad5f0005a8800605c65c00280416f4005c0830fbf0000bc80de1b77d8000a0aab5c0038080759d008764800c08010931c13a48024080095fbf27e4803608024af016e88800c080144d03bd4080600800083124300803a0202d4000206015805e8cc8b28001c080004f080026516b481000e9a2d6c000a0834b650000908012080031300daf4808c471d84000a084fb4f000300801402c188001e37d954003004e3a402ca09b6980078084d07d000308800a081188d000204801a08016b504295080348160d8001e082f38f0000e4801208000c7013a8880480802273004c08802a26c454005a08009eb008790805a,
  0x80101f01a304801a080a2d7000b78800408003a12cb80080960801aa700546c8060ceee0c0068085176f00002c801c0801b73030a5c801208012b3254c288014080029501afc080060806dc3002dc4800a0818df70017a0806c080065302c748802608212d50001cc804088beac005a994398027008520150000a8820a109c4401bc0802753004fbc805408badc013a33aac0000c08065fb0003888018080017501db58803cd6c600005a080422900347c8078347a1400848cd8a4003c0800c1128463c803c038dec00a0080011b1214ac81024c9f20002c08030df01f2688060080a3e50074488034081460f0010e0800c081794b000df880080800c830b8d08800a1e7c7400024ddfe0002428d858004c121f8000080811baf0000d0802408004250215c880ea086c82d00013481020807271001310849608076b700138c81d4080341b00408c803c086523d000054800208219fb0001008036081db6f0000c48034,
  0x202c4001e21a2c80078080007f08000c143f559000495ed10001e08063c1015d5c803c649cbc00120811641000a68800803540800360801af3019bdc807808001cf08095480dc093c7cb00000c80fe080763d0001e8802a0e4c8c004607e5b8002ca0de00002e063a74002a080003d3d1970801201faf4001e20d4b000260801e8f0366ec80480803ae50126c48180080172301ae0c8450081510f00052c805aa46a40001e0a3acc002e080154900af0880422def4c002c10000df02b04c80a01422cc008a0266b800421ec5f400b43cda4c001408075f500d4ec800a120ff000360801d23001aac801a0426500016080149f03852c800808003d11e72bc801627cf18005001bc3800168a3c3c00560829981000350801e05ca5c0066081bb2d001ce8800a08238fd0001a4801e0818ead000168802608b90400160ab18000a2,
  0x310ec00326e3020001c08008c30103f8801a0800241316d54803a08008bf1fcf80804e02342400120800fd107f7408164080122b0026a880420501a400723d44d000300800aab004570800a22c794008a163668000c0802abb0cdc50801e0801afb000c24801203c8700084080279b0b78888038080a29b002d0880f47e99f00354080028759473881ee2bc3c401360800cf1003540805408004c1119808802010a768004e090f2c021a079158003e080138b0107a4800a0956ee900001880383e9a2800162445b4006e0a0280004808011a5097ff080064f2f1c0010aca964000608001b70fcfa8805405d9f000140802c8700062880066f7cb400780806fe9007e048012039cc80064080025119f800800c08000432a6d688066080007f032f3480140300bc03ca0733e00210030fc0003204c3c4003608015171790908006,
  0x98b1bf000024805a2e981800268ba3fc003c1301a4009c087e5530000ec808409f7040012083409d0000708028080de3b000660806e0802d07000cac802a01c9d0000a080e819000e4c801808490c0108056274029608b7900424080031d078ca8802608008a5010b7c805456c3b4002a09aea0003a8d34bc001e03e6d000140800dd303a078807e0bf7beb00000480ea08023b1008a68801e045ab4000c08023090032848010080983b002184806e080e279004678801eb31fdc001808016f9039fd480b8324234002a08005155c0058807851727800780801bbf01cf98804808031ff0622f8801408000e30800623028121001e82019c000a01d7f000081b8000003408009f701852880fc084068b0002a08062080017500d1e4800a080026b0800425006559007e0803bb700d20c802a080083f3f50e881524844fc00cc081032b00091c838a0804409000e9881740a654000be,
  0x80421900cf6c80480882b5f0000248032080aee300bb78802808c51fb0000488012071dcc002a080b989006b4080c69b2e54050408074a70004448006080011b085f20803269f6a4002239bf28000808091c9003d78800a434d6c00380864a400183267a4000a0eaae0007417c0f800ac03642002d2b461fc0076080045d311550803c0237a8000e212a74003a0e4a68001e066204003e08041bd0008308006080833f00710c80ac080055d00f4a48008210dcc0036039410001c8a607801e201d3ec002222c530000e7e1214007e01f11802b606c36c008457b574006205b420008408007cf038698804008016e102b2a8804202b56c002408014a1007b0c80c6c8bbc000020800d03018bb4803a079bd800060800161165f9c800e03e7a0006a0a40d7b00000c811608020e7000b2080ca,
  0x812e9f000114815008099c70007ec814a09261310000308020080037330de50803c08057230159c8804eca8214000c0801f0f00dda48018027b6c004202071000182e85c00022a84df4007808002cf00c4d4803e046cd00030080ff8f003c10800408001b1573b88807a08003b3080040f00dcad003a080018d55e54080320c8a5c000c05daf4005a0803cdd008dd080420801aa7004dbc8018082a7c300019c805408009fd1b42ec801013a4e4001a082faef0003208012080179f0138a4802a21e5a8002a3da54c000c0c8508d000004801e08004270148408046080afd5007f7480260818f730006f881d808ce0801f2082a5db00087c821e08037d5002618803c0ca720001202a67c002a080022308003f100e369035a03713c00ba08000df080033d01fc01001608005ad02d5648036080351d02ae2880140818b1d0004c0801204816c000a0c6828000808004bd00741880229ee44c006e093166b000038802e,
  0x8009eb0c309c80060802c9302df90802008005f30f5690803c9c58d800540800b1b10e9d080102fc790000c080808d003f18800608004eb00b274807808057d10019d48192295608000c08002dd008c408014048308000a057b640026080033d017138801e074be4001c080b6e1000b4c8278082e4fb00071c81ce3d17f80384848bf0012c080036d0041a880160802a6b008bbc80240801aab0189fc806e0800161079888803408003cb0124e08008080169306ee10801c08001af060c18802008005031c7a2880180b22f80030080074ba59ce8801c08001a500b4f0800e02707c00280803ec3000aec801a080a0b5004010812a0802f830060fc800601ff50008608043cf00037c80280811eff0008c4801808006f7003c0c802a0801709000e70800e08092bf0005cc800a0801c2b0b5140802a08002a100efc48026081685b000220804008045d90070e080260802065038dc4807608072fd0005b8807448000028982aac17801cc500426,
  0x802a97004cc8800637d7b4002608069c5009260800a08403bd000144800e08046270020908016080580d00060c804e11deb8002a1b216c02240c16be7000004808e05d6900270356c70001a08344dd000074800a0805347010d5880b4080a7590011a080060592a4001401e8fc00120800bfb004d78811208009f52113ec8102d87b6002c011e420001c184698000257e42c0058080c2770002dc802002950c00580835140002380000208000c7d8b7814030080387100112080100811bfd000180805c0805fe7000c0880b808000ef011a18813201a25c020c0b90fb900000480240800dab6c8914803a08332170004e08036055ddc001408747eb00010c802e087510004a01b794000608038c904a95080040800e3b006dc8803e024134001c080028101026c8344062d8c0006080dea70002c080f60face400ac0816619001e6c80602639ac0014080fd2b00088c807c,
  0x44e218024e4e994c002406869c000a08096d10009f08024154248001a08048b901b27480300810bf5001bec807805c93c00a60803e87001a58800608018b3001914800c3ca5e4003c64469400382a136c002204b468002012bf980006123be4001c2d01ec003e075e1800280800257011aa8800804163800220800209008ab481d408027b302e98c83ea082c0c3000798817a446e5c0014032cbc00041de86c005008089db0015448004080012508001a31e915d001a080100300b13880067fe96400481dd8bc006003718c009a0526f801aa095ebc0048080119b0022ec8026082a72500050880660805bd500ec5480960c58f000ac080010f080013d364219007e0802f8100a8e480020803775015568812608047990007ac82d608016e100ffa0804e2058d400cc10d414004608007bb0121e08044074e78010602fa3c002a,
  0x5a66c014c080037303fdcc80360800c891196988004208fb0004810000c129cac0802a08002330260dc806c080015d1b5e2c865c08001b12f2bf4803c0838aad0000a480040caf8c0032036028000a080013d013b5480124c464000184e6570001e0807d63014d54803c080033b00536480140bbbc1f00000480122412d0001208005d105e5c4814a08af98005e04472404640800be153da0c804c1088040074080011903cdac800a080033d005dc08030080a18d008a60803e080009709374c8048028d9c002a080061100d780806a51866400140817357000e74807802f22400661764380034c661e0005408000170c07c8805408014cb00fd50804808000c50cdf8080320802c09000554806c0280ac0006077b8800661fe35c00120821bd5000358803408000e90d4b20809e080085113cbc480be081391900202882f00800e1d0092188046081eb750012fc809e08000ef013e80816c,
  0x623dc00440971d4008e029f10009608004a301a94c801208011d100cae080260800abd0029cc80d67ac3e8008a0440dc0084239a8400d20797b80420080024b102408811608003591f4854802a08002ef16ded88018d1d9c8000a03b3c40018d8d65c00de08000a708001eb065839006c0298e0003e3815bc000c1817fc002a81929800061cf91c00160d59c000140b5bb0d000008802a0800d8100482c80360283b8001e082f9ad0008cc834c0800f6b6120e4803c1f844401fa0449d8020808026f5006eb882220e2c2c000808006558f5724801c080008308000e91624d500121456f800c20802b5504189480120801945063970804e080ecf50030dc8016083b537000438805408009430204c0803208015490010848064080504700ec1c80120800517002eb0808a1b7bb400081764ec003604e9a0001c06763800e00802b6f0418b881c6,
  0x3000003c17c0080120c501c00860804739028790816c0811a3d000138816a08001b10088548364080142112d35c8032584db8002a8809dc000a080010da93710806208002e300bd1c805206e988000808005bf175d78807c058620006c0aba68004a0a4fe4001c6059f4009c0a80dff00000c80180ca3bc015c0c7a4c000208020e3056b78804808027b300cf38802808019db028248807402b430002a11080c002e080163d026a6080ba0800fb5015984803808026cb037d0c80e4083b03f00019c836cd0259c031e08010870022a0805a0859c690001e4801e4f61b000288e2720007808018c7001a10807808000ef06ff0080124079dc005a08002810106f880960b8524011038e41400300ecb9400840ed6a400340800e570018fc801e4ffef0009c0be66800fe03f1ac00060801f85029770801201e6d400280830ac0024,
  0x3afd4000203609800661bd984006a40d5080116080855d000644803406ba6c0032051f40000a0800053080015d0c015d00b6080038f0fe6c0810e08014d52be26c8258080625100079c83120809fc10053f080540801d7d1686f88016080f94f0002f4801a1f6e68000c1e043000100ab990003c2ca31800380806b5f008be880280801af304a868809c08000c71310a0803208080e1001b1c80041fe9fc00ea08011053118e0807e0fc47400380d7e4c0202080e3830001b080120804ab10009fc802a13d118000808046090005688006080bf7b0025fc8004080e01d000c2480b60878abb000038801c04c890005a08000f1080013d121465061e080023b04ee40800e0800e1d00196c80160800dc71484e8808c0720a000068c05dc00220801fa51110f08030080019101af1080200800dc91f075080581c83c0008c4b3a2801201727a8000c1d765000240248980004,
  0x192894001a08027a702daa080760802485101e74800e367fd8051427999000ce0267740018080069d003b5c80782cdc6400160a66c8004e08545770002048044080094970b674801c08198d3001f1480140800da301b95c80040836fc10000548084080050b0106a48014d1ab9c00460c3a80000661e6e4001e40cba8001808001fd053f8882a80421b800dc0800089037b008050081351d0005208028080006508000df451dd10068a7aac000060800bcf00640c80e20d197000140801b5502339881a808008210d77d883500f52480010291798003e08000a709a18c801c081a533000264801408077590061248018080a5350007c4802808002090800241011755000608001c101eb108360080df870052b0800c0802b4f0192d88038205148004e330524002e0d869000261daf2c002a0575b0003602ed1400220800175051fc0817008003fd13cea0805804f710002a,
  0x808ac7001710806c0803e090601088104080004f080061702e9f1008a0801da5003be480100801d7d00617483d2080ac63008388803808064f10089d8808e080d96d001be4802c095794004e037738001008029a10030a8800c0800517062340800808002570a2250805a0265cc001e0800ffd010b4080a208002410162c480a003a764002c081efc1001634800408018c10047648188372314014208002c513bd38819808003c70e0538806808000ef05a9e8801c08006bb01c29080e408000e30ac1e8804a16839400d8549214003c082a2d700006480181a79c4005a080655f003b988018095728000c08005fb45272080b4080dc51000208802a093514001208003b90b590081180800d010bd15080360a0bd0f00000c803803274400940801fbb03cd2c819e0800097080017b04941100e62fd7c4007008020e308232c806e250d98000a06b07c006e54dc5800040800a990fba308002c209fc002a0414c80052,
  0x8002ef0306088016080014b08001e70213b500500802969048334806a23494800200804633000448803008006f10377a88106029ae4032621fd7001e608002e308005fb0050fd001008162230000b480720e77e000aa06945400600804adb00071c800a435eb80018080011b688c08803c081141f00147080144741a8005e056cc4003c9f8484016e080065b018d388212275bc40012080045d005ed080240801b371b7f2880181213180016053b8c00420800ceb016c38801e17f73c002aadc2380038348f980066080078d00544c805808366e300036c8128080038f00b3d482c208047dd01fab880c0080023b01bee880b40805bd50039f0805c0800c6100333880060801391002fbc8078080251303a2dc801c0803dbb016d9480860800fa336fb08802a08005a70536448010bf80ec00b60800b6f19b5c8804605f9340080080036d04504c80fa080042503a27880ea030c2400743ebd540016,
  0x804783000b84805408021f5004604804285d0b0007202711c0354062674000a0800c77038e5080320803b9f0076848022080044f00b688800e767eb401d208001c908d8b8800e31af8c00460800bfb7311c080180801a2f00423080480800a31004200803006d3e000ec0800071080011502b7190088450cd8022e0800f9534c9ec817008015370871cc8022080af57003f188030cf7a58002008026c9001408801008001990800427021f49005c2fce40004e08035650007e4802208007611607a080080801eef0012b0804e100002956c8cc8066141b78006401e4e00134059948023808008830f25c881d0048c980010081809b0003d8808c337630000a0315cc002a080092302e2488030080017b0c4c68808608123dd0022ac80580800e8f00aadc817c08000e30ee4e48070038eec0146464eb80046db7a640014a9339c006a0b4a800096080035f080042501067500060406c80020,
  0x8029c300a640800a08024b505ab04801e05c850004e11334c000c2ebe04001e9d0f80003c080017509355880200800c2f0157a8800c080481d00f950803a080213501a454803c0a6d9401502803440230080090502572c80420800b2903e74080180800101182290801005a990001a0805dad0215848004086341f000054803c04065c00ce0f4ba0000a0800b03001464805a0255a8000c08015050024c0802a080363500246c80740d2c1c000c08004690035cc80f608007c35d6c8080c008008bdaeb000819008001df08003b300df210216081773500105c80326d4050001c109db8000819c198000c080094f003dd0803a0804cf301604480804305dc0034080163900c2c4842c0315b4005c7899d4003a0809bc5000210800e08008053abecc8064086a8eb00006c80060524a0001e08a65bb000024803e0801c45000c58803008282f700023880ae0d5b140024159ea40024,
  0x8003550164b8803c081198d0021c0808c08007f70104c880ea084c93d00010c81780801c81000c6c8072080013901cb00803c08005f300841880422e0644000806f754000a06e7600036229a640056081d7eb0003c880340cb16001529f39c4002a0200f800220f74ac00120804f6d016b00802a075ad4002608003d7011e60800a081104100066c81f40498dc008a08004b1158510805ab580ec00280800119022f74812206cf980174091ee00042028cdc03a8080c3e3002ee48036080157d01a0208010080758b011c4080060b28cc001e0805761001f6880780800095862f68803608000b507068c804a247b0800cc1a6c5000100801fe702f3d0802cbdf7d8008a02aea400520805ebb0081c0805008014b704e1a080940e08f80018080c6590009788054a48020002408006f10173888212080174127d22c81e4085b48f000114828a0800f172c32e8800c,
  0x8001f3018b8c81f817e12c00409781d4003e0889a00012336b14002802469c0060094d16900000c80080658e4001c74fe8c001e04a1780012080276d00126c80660224e800680801a3f00123880585497380080a4328800280a7d780018b09ce800060800c110bd54c8032080e053000a28816c0800e5d50e77083080801e3d0114e0828002ec20000e3c1744001c08001b101173c803c8151240050080016108003b30500e5010208000e508002a1032691000c08014710025b8802403c9d0004c0802ba90892c880060803d3f03bd6c80c60f67e0003c0709f8005c08011590864708120491f90009c0800cb5002248801c080011b08001b70ec70100200800f59002540801c07bac800120800a7b04950c802a0800c9d2c01308014a8a148030c234c7003ca5060dc001256e758007a3187340016081a981000b2880501232780010,
  0x8002ef08003a9023655003c0267dc001c082c5730005ac80061e11e8005a0497f4001408064db0058e4802e15f180000c606d9800061ad8ac005608e0aa900001080944a9838007a0801c33001594809a08664ed000060803c08082b10019988038080e557000188800408001b18a0150801a08011d70010ac800a081a80d00121880121d696400a8208adc00de1f37280012394914001e301128002a080279d0014f48098080314300df9c809a08000a7d1f0a080b60a7b34021a4d004000ce066c34010808005090a106c805e833388006c080b8c1000f0080121a0bd400540800a49aef60c800204a3500012c0c64400ba0802d71000f088016053124001e1378b0009e3aaa9402da083679d000840804808005e731cef0803004ff50000c08000e5080019101df8900327eb15c00660809fdf009278819008059bd007ba880563841940138,
  0x383ac00110080357d00352082f80800a675059b0813e080115f39ffb4802c2df7fc0030083819100058c8022db16380006080697100111c8098078844001e829e40001008005fb00b6a0800c0f6a68000e0800d85039f8c806c062b0c00a808002bd0203b4801211bb2000fc081128019008002870631c8822808009ad0060a8804208030bf07572c8038081122500040c800645dc880022aa07b4004e080074f00961882960cba8c02442fcd3c006e08014b101397880461039bc0042080024b695b68806c0803f5f03ca20804a0803059001574800a0802b3f0010088030b16228001e08000d384ceac8044084a653000044805a01f0a00022080147505f28c802028f8f400060fce90000a083e28100003c804a0611080024b62060009a07274400261bf6a000060953a4007231a81003a8080ac39000220840808063d9001630810e,
  0x18faf00052080017500b9dc801e1461300030080a46900027083380833ecb0005c0822208055b700d634800a024df801080802683001098801a41384c004008d3b40026080708d000c08806c080003b2ac800800a08003fd070e6c800c080017f08001d30241bd006e0b4c08003c08cc80005e1ac9dc008a0800233097ad0816404a728016846ecc8002a0800c0b0bf054800a2274f0005c0953d8003408000ef080052701071100240811015002c8880960cc6b40054823d4c006208035410029b0801c0800aa9047bf880840a1f10000608034370135cc802c239804002828bf3c01161efb90007c08000ad08002c50834a9026a0a668db00000c8114082b54900093c801e0801583001ce0802a0800be10d1b1480020802507004e08803a448914000824e14400b4080061f04aa8c80900811aaf000a9c801085c98c002c24d37c001013986c001a09f6a5700001080b8,
  0x804a890017d08056112d540016155298003e080059f005fbc8028056364030c0802c81000abc801e080006708000a306193900022db20400425a4e700030080040f10fa50801808000591acea080420802e330011b4803c2dc22c00100801b4f00117c80b401bd44001a080004303897880580801979022ed880a401d1b000e80800097098ca0805a3c759c00144e446c008a0806bef0003d0808a07f1d4001e0802777024220800a0802c6909ea84802c0800779015d3c802808002bd338e7480540800137334ecc833805089400a80807d3f00026c816608c478f0000908006080082707b8dc8068083bfd7000074800c08019b5003ee48180080a00d0004f4817a0678580060083224f0000e8800c0d9d50000a2dec040072082667b000dc88042080099b05571c80480800493003b948084494b74005a036af8009c0aa190000c462f480008080164f0a9e988040080045d0f6b28802c,
  0x5fa1b000020800cbb422e6c80b40800805ba4b048012080810d0047c0800608018490068cc808803a50c0002080007f0278e0804c080028d0072488014087738d0000208036c775640030162434000c1ea9e4001e131fc000300800f07140e6080220809da500110480b408011c310596c803808000a3023014801e7da4d8001e07ea04007634afa000b610ef640052080011b084bd0801e08011051189448014080386f03d63c801c080008904a4fc803e01c208005a0884b4100004c8214080026b0233c482ba08063e90002d8801233ebf4001c081cf4b00087c80420677b8001a1c11dc004875c014004203974000060d3654001e0800f7f01755880542e9df0005408001df02e20880b219c1ac000c0805b870002ac8066084339d0000608054080f931005f88802405775001983c36c0003002b02001f2080055125f5b482820c22680084,
  0x2e23c066e08004a9038bf08030618710001c080066591c008802a122754004808220250001bc800e0800e2f180668800408095f90044d080482581200080080138b009860801c01f8d8000c0801d53180450806072495000500804243000d10801608010e73eca9c80500800b5d1173bc800408042d3004eb481bcae13ec005c08007eb002d14802208001cd102348801808666d100013880242e17300042c430ec002004909c006002791c0064080023b14601c819a04f55000162cd06c001e0825f07000078800e09256c0012080102b0040e88034080109103dce0804408021c1002668800c08000e30a3f00801007a7600026080919900406c80ca41730001fe033324050a0800425018330813808001f31b04808006080e6b7004ecc802c08114c5000aac8006080006d0584f08022080153d081a5c802608000df01f180800c06302800301b9fb800120803d1b00dd44800a,
  0x249b4019a019eb002a006fd30002808004bd022440804e080023925c164807224b640003808032b3007b708004161aa8006e080353b00047c802e1ab53001f40c41f8018a18528c01460cb9a800122630e4001e08020ed02fa28809a217f7400120817f09000e1080081ff9c00006081912d00010c800402823c0018081509100363c803252ea58001e0ae45400c4080072700d92c84e608007510086e880080800607004088803608000bf18a58cc02e08001c9011850801e0d67f400360800449061818803808a14310000288028b40bb8009604e8f4002c01b3d400d208064a30003a0809031eb000034d97e98001e01f7ac0140113014010cb94ffc0020080056502542c8016042ac8004808231bf000dc88068020ae800f65dfae400420800815373c28804006643800800801f8500af18802e,
  0x80738d00548c80de04ec98022e043f2400120e5358007608022b700d68c800c04241400500802011000c948058080224f06d2e48038080349700076480180805d4f007e1c818a08003013ebec0802a083228d0004d4842208d23d3000058803a08002f508004430062ad000808f096700002c802a08008210041f0804608000610800067197545006608065ad005298804e0396fc000208020c3000f08802e0acd940090080195b006fe4808c080149f02b58c808e0454c800f801a7c8001c080012562fe80817c08107b700011880720800a1f003a04805e08000973706c881d66751fc0078061b140004081113500206480aa080def100049080120810b610001cc83b822e8ac00480215c4003208017ff0084e88054080239500e6c080160fcf6c00c61a6cb8001e080011902e2b48050080279d0103fc803c04c634002a01fd6000401939200012080156b04f2b4805c6e407c00423d1a8000be,
  0x80009508001af023a090042047f5400deb388f801660800a1f0043bc8008051cdc001608000430800115056221002c08019310460d8805408021c70014e080a2097ad0700001480400800463231e7c803868c374000a4c9c08019a509114011208364002ba08034bb000d9480e408008dd00bdc4802208002510108c080140801247001168801e080080500648480e20306d8002c8ba2c0001008001f305ad20806c04ddd800d408001cd080044f022e21000a08002b300a8fc802c026dc4001004dea4004e1c8168006e08219eb00007481140800aa9001afc80c4080243d000f3c8096905c40002a0802735016f5c814a0803b7b02f538821e0482fc0054062bcc022610d2c8001e737d84000e08010fd017b70801c0803623000ca8808004523800820802fc3000a5c804886f664003269b36000481c3970000c06eeb8008805782800784a8c38007a,
  0x6b61dc007010d01c000e0231c8005e058d9400020805e0d000b98802e0800a573c31ec801808011a70016a4803005affc000c0803e09041b5c80300801db305b38c8024355ddc0042037548001e03f99c007e080077301b8a0801eb5d394001e08000df010608804a01e16c00300e48d400d00816a41002274800e082089d0009688096080004704087c80be0800f5b0055b080cc080025900fa98801e080007f080048b0718d500fc558ffc008a7dfa30001e18ddf40522080175d22ef3080203a86700078080648d00d180806c1b1bf8002408007276182e0801803bbd0000a0800fa109cbac80265f311000d20800233010c0c80480d0e040006080017b080046900c131004c86c718003c0818013000480805a0bd06c00c201b56800882c4dc8003c08004b10ccb4080060801d39003a5c800e0350d80012c29f8c001c0800a3d2ad9ec804a,
  0x4f6c600072dbe35c00460800be10021908002042d540006243560009a08af9c005008032290008748024319e44004608001fd00bb08800e08ba27b00001c800a0de138002c08013f30a96108024080094f002e5883ee19ca1c03b607d1e0003c0802fdb0873e88046a8b7cc002a0800d13003e2880b40825baf000360805c1e0bf8000602e7d4000a0800d8d211b788018c5d79800260808617004a6c806008457eb00005c8042084137d000038818408011a500318080140741380046083e7f500006c802482eb940006080621700262880620c9fbb3000004802a095b8150000208060080006b0c1520801ca97178001e035bd4002a080012519a898806c080007f080035507ce01000e400b5c001e0800bfb029468804208012c100c05c807030341400d4080166d001fc4c5fa01a228002408024fb001be080180c18d0004608001f708003f1007d1d00384e931c0018,
  0x83b9bd00010c833c97dfec004e99d028002245d98c0002c7c2100022b9f304006608000b50221a0801202e3440020080034701eb54800a16d3e8000c08008a5001a7080de01e954007808000a3064e84800802eed40064080001f1f92b480c60808047000b40801208b4ed700006c80320817a370002d880ea0811aa1002f548100080094f001a948176080110533daa8800635f464005e020430011a0801fe103204c80060801625001590803c04cf68000e01c6cc002408010f300710c8054080139305974c80a60800185219c6080ea0805bf3000b94804e60fed0038408001a300b628800818a2b8000c993b00001c67b588004408002d70755c0803c0803d9d036ab8800cb8709000540800a49001ad8801c0801741001890833c080353b0006188144daca900018386fa000601d50e0003828ebf00018080094d023d4080540405b8003c,
  0x101394000617a5d0004e0a029c001e09e328006c08000973ee0e0800208010850212d4802e0805cbd007680800208001af0527ec800c01fe4c001006fce4007e08000b5080013d3ad9b90054080aee3003d20800c08003f100a66880c61ed794000c080675b000bf4800e1f98c8001c53ef50003c23d0d800080808a19008ae8812433c54001880800d8d00139080222d0f0c001e5a5d90000c05eb78000208008dba242ec80940801795001be4821608031ed0320408338049330015608000f103d2d480160802d1d0562c88012248cf4002ad230000044312658001807a81800a001b618001a092e59d000014815c08004272e0a2480c4081003f00174c801e1d4f78003608001c105106c802a0814f39000348800208067ab01175c802e080049d00bcb8804a056a14001c886a94008006d71400cc08066950077d480a62a3df802de,
  0xcee48c001e1a3f9000de0800397985db480400824d0d000144800808a37a700001c8042060640002e080046900b8bc804a081cc1b0002b0812c0808acd000b08808e05105400aa0800c91001b588004985980008605e3b40072080acd900077083b8034fe0003008000e5092c40807a0803dc90019c4803c061064001c0815911000b64800cb8efb40096080003b080003d5c431900e4086bba900003080420815d73000594803e0a1450015c0826861000718817808127fd0000d8801208009ad15ae0c800c30bfdc004208002f908004070137b9000208000a308001991ceab5002e0990d800140800bcf2ced6081b40984a8001e08016450188348026d4029000460800f311b78cc8014038164001e09af4000060610dc00600c27da7000004803c0805cdd01c7fc805e0803edb0084c0802abeaeec0026089e84b00002085e20b4844009a0807441000b28811c12bff00024263fd80046,
  0x800c313c3280805a03f4dc000611b84000ca01ba2c00260819be9000460803a080107302060480ea0800e5700775880563f0d3c042a080d9250002b881460806ddb000c44810e2bdbd00136080035b0fec0480a2720540007413cbb80004080430f00d5f08048080159119b6c08024239da800080a4be490000088024080955d005920801ea3bf2c00d20807f390016c080120802443000dc48034089f4c0014084e3250000ec802e6d3710009672881400680802f6f00eb04809c08010251885948058049a64003e081ed3f0016d0807608001cf01041c80385f284c019608001a3009b2882a06384d8038a0800a3d00180c801e08ae3b50000a88056080480b0004e480e408013d901fb348094024cfc00660800175402510802a07c7c4000eb8d7e0002a1acd7c003408003e5051f84800c03ab84001e01eed0006e03354400460d67e8000e,
  0xbef78001854b558000a08009a909e70c8030080177b05e6a4804818cc54001e0398e8005a4df1e40008080158f034f9c80be0824acf00088881b0080d94f0042788182595c04002a0250100024080118302970880040800a75197160810407cb0800a608001390134f480380800f07020704801009cc0c004e01d160001a081bbd700020c802457e5040052080038f080045500c901001e9a9a7c0006096326b000018800c08000b301c7a08098d7867000640ee0f802a848081804bc20546000220360fc0002d96a48001605298c003007c7f400140825a29000f14804008008e90138fc8036080ba17000138807ec2808c005412621c0096080c635001db88014080b449006d00804808009a91948d0801201a264004c03a284001208001a300c0f0804207a8d400ea2c36b800200ea1e8001209c2e4002a,
  0x8084f10033bc8036190268001008382af0000a8809e06839c001e080121f01555080168f7804000608000ad016e18801898f02800e00fbb48038e0480cc008c063c340016083cf7900052880080359d8004c0336c000080800dd3022fd0806c080006706cc2880180800c8303f4b8803c0803925000cb08018080463d000580804c08000df08001850bc749009008007cf069c4880a4080045d006280802408036cd001f78805a030fc4000408001910095dc802a080033b005448800e081539b000124819c080016100b0f48072080007108001150a5c91006e08dc64002e080008305269880c8083f28f0001b880660c8e1c002e50e2000014137c78006a08840c70000548038080015106764c80300288f4000a0803c8502d12080480805c3900735080b408002d70800329005029041a07650c00fe13b008002408001e7080028706c7f1001c080786d00658880201ca54800040800f53008c10800839776000e4,
  0x80023b07ff80808ac8192400ae08000c501d19080bc1000047c8e8f88018ddeeb80012080eab30001c4801009636c0032080085d007dc080367cf66c000603480800108e4358002c08024d7046bd080520443f4000208016130812f880120800eb10086748028080d523000564803208ae67900005080e4080019901a828825002686801d00800a7500330880bad0e81401440800f6b01159c83000975c4002404e62c00160800101439338805a0ecd9c005a0802f5107a49080129d5c3c0006080002b080009d068341004e08000f1019dc4801e08e6f8000c08007b50074d080620835e75000364800a082061d0001c880123f078c002a080015b07e000809c08025f7004ed8805cbf2750003c080083302ab9880520800d2d182a6c83a24bbb5000569690ac00540858f31000074803c080228700169c803a080314b01e2d0800e08002b329026c8028934b8400740801999009ac48054,
  0x14ab3c00040800c89016c2c80241b84fc001a08000835231508010044610001e08445a90001a4804418ca4c003c0844d41000074800408006bb4f5f0c806208030ef002008800c02cad0004608002830c2f348032080b92f001940813206196402d00810aa5000484847a13ec98009a43e714006608073850034f8803e6f076c00165270a0002c080006d080028109bd29000408005510273c08006080201103129c800c0800a7522a04c80360804717000ab08032190c6400ee08033cb010e90805008009774e69b080124bf67c001c0800a63004d34800c01db14002a0e665800f60806f2f001c14803242e9480018080ecf3004b3880460a98fc03ea0818bcb000cd8826a43fdf4005c0800f5900344c8012023db8009403219000181fd1600006137c34003e39af7800060800373054a04805403841c001e1c443800780d6478001c,
  0x8000c1a1e190867208014e300337c826e080016f080099b00a3b1001279cc14000e081014b000850800a08229eb000a5c80182e332c00322e569800360bc35d1000004808e0e48a00026080cd5700133c80584886f40002081505f00052080460800d03043e848012acf8f0000c08001e7018f1880322e45240016080232f005d188068031648003c0801feb0658c0801e0cd82bf00000480840509240022a27398002c0803703000da0804c0e5d28003c5b58d0001a08001df0938b4806609795a90000108028a00b000056080b8a5000644802a08000830cf8008096080049d0443a484d208256e700015083084728e000120cd802700000480421e2b18004e0800e21007b7c80ac082f63500057c8030081a1770004bc804e080006d08000830a06694044080f42b001300800c0805aef000c08803a750dd4002c581c440016080170f008b50801e0800167013a04803c08005812789dc8060080282100099c8044,
  0x802947016b10803a19ac1c00083435bc00180d0aec0042026e180016085b4ef0001a481c2925338002007a2280082080c92f003d14800808065c500b8c480180802c5900334c8030080043f0497ec802e08007518b4dd880020ce5540058080145935badc807e5d109802cc080016708001a50348a1001c024ee8003631c7dc008c5207d4000c08a843100001c806c084b527000034804c554e74031208041b7001a58806e0801b2f005e34803608002ef06f19080060802a6b0007ac80120800b89001e40807008005ab022aa0802c080017b08004eb0299f9006009f758002406f680003a0806553000b6480180803eef0009548008080118300242c8012080020b1b146880462fa0cc002ca7cd7c011a0800d8712ac30806a01f7340002c2bdc8001006a3c8002c01de40005a0800a63006704808203f4980012080195b0029f480080c3e703000004809008001f300f1e48012,
  0x387d0002ec53c7c004e089c0a10000d880500801855000ea880a60800463164d6c814a11c028000c11b7a00186080025100657c810e08095e3000258802a09e10c01562ffad802580800925015be881e608079c9013344804408036f70024bc8024080a49b000764803c39f39400180809b1d000a048040085056300006c80140800bc300472480062c1950001e080568d000ed4819e0822bef000428805a190cac004c0800e952f2974809240ec880060080453102e88881b0080188f000b98800c08080ab0065b080580800175c54f0080561593f40016039fa800ae06c4ec00180801e2b001fd4801e9aa5e0003c0800ae700385880b609b451900001480a09d0fbc01f208001d31b8478810a083fb7700043c827412c3b40024081357f00195c8060084877b00006c808c29736400120b44a8001e08046a90009a4808ec744c0017608001390e636c815a01e1200008,
  0xde0b4000545ecb1800180810993000108824208003ad0044fc800a08005a707b390804e19e12c005a09618000681b52f00016080136d0149ac80ae0ed408002c080047f3dadd0812c080149900966884d4080d73f003d10800408133390015a8808408003e56ef4c0802645169400340800065080055707f6bd001408015b503626c807e0801b3b0c2a388046080259d00198c80300801de1002f648068080321503fa1c80640220bc007e080258d00dc98800209092d10000148094080013301b564810e08008dd001aa0801408006a301b8a880220fb3ac009e08c7f5d000028807808003131fc8688756159b14000c0d0994002a08016f9007150801e080166904c00c8064807a2c00028597c80094872ac0005a0804c8d000f9c800c08001a308004fd016b25000e080092b002c0880640807d590118b08078080079d016ce0800c1b87a8009e082bf69000cac800a03d2d800860859def000034803408059bd00a2b4804a,
  0x49b38002822cab8000c0c27c0001a03530c003608002bd01d5a0801c08001f701b288803c3b1ff0006604a10c003007649400360844ff90002288014085810004008217ab000d50803c0802dd3047688803c0339c0003e1e7cc4004e02e17800f00879e530000f8857c08011c3004310809408000f106d7b88044083084d0001a0800a0801d391ca3dc80020f90880034081ca030011a0803e03c9340040299d6c007e1d8c6802360991c4003c0807a9f00277480122890a000169a9854005a897240001808449650001b0804204284c00124994e800200801e13006428805e08008277023cc8086085e5e90000e08022080ae2b0013d480240802b4b016d34804808001610e1924800208001bb024640800c01d70800c64a542400880f20dc00360800955616da080f20802e9d020444804012024c001e69c0000060,
  0x58fe08005408005cb08b8b08004080003d136db8811c0800d850e0890809408016e50889c8809e080035f020dd48070b7cce4003c080563f0065f48026c8279800420848317000194807e080214f002be8803a080becf0002f480ea08004cd08007b500414100e6024df4006c05968c0534080045572737c80523281d000ae08021c10687e480060804735002268802c0804f6d0030108078080197901ab60802e080a2f7003594803808d99250000148022080055d01d13080121ee4e4005c08040f9005dbc801808002a1005ef480160801b0501bbe88062084a36f000034801608089b90007f8803606bcdc001202962800440838f33000050807c0527e8001208011690014ac801a0800527007040804817fc5000220801ef7009444810e080ec1b000b10802c06b0680022080ce1500152482f6080051569de58804e08007f7015bb4803c0809dc300022481ba0800d8150604080980d7d10002431c648005408012d1002020833c,
  0x80438d002f20805417b898020208035ef008cc480f2080db17001550806c033e9800582538480014080064700a9608058080a2af00111080a4080510b021d488168a3ceb801f2081304b0002bc800c09e64400120965c800040843d9f00051080420801241002454806e080004907a170800a080abfb0044ac80180801a8704710c81163dce2001060800e570513b4803c08068ed00273c8006080089b06e73080020210dc002a080038f020b188040080b54b002b6880142a0a7000f40b13d800800ee6d800b408001f703340080ca0800be1054da4806c0801d9f001a7c804e08006fd32a58881680837b7f00046882b808000fb04720881ee304a5c007210a468001c080013303da40804a01c664002e0287d000364121dc001490b854005a08339800a6080cce90001a48048d8f33c004808183b300009c8008070edc0066080850d0004c080120d639c0012,
  0x1108c000d624b91c005a0bdae000840b97a8008c16e2c00276084fd590001cc81262cfe180060080044319502880225054dc00b0080007f0800101411e3d003a080b0e10025b080060800a1308f58c808608007eb00335880224e79bc002a080aaef00678080303a9fe000322009fc001c08005931d577c800208d58000762c5e84002c0c4b7c001205c018000a080097101f1c4821008156d7001464806c09246c04eca9a24401322bcfb00018438ae0003e0803d9d0011bc80300800fef003cd4804c1aada4017a0801ab9011298800208a95eb00002c801834b52c001e0f00680028165108005c081066d001040801e080025f0122b48030027854001608005d5009fd8800208001c925d3bc801c1593fc00500358cc00480803a51006d1c80303d6a6c000a080016736cb58802c08007f7a6aec080e204b474000e,
  0x4110c002a01cfb000081a1520002ab53e4c00064ae0c0000408015cd0dcab8803c0803aa5000fc080120800aed05b1048044558c6400041b431400780a92b400aa0b20f7500000880361c7fa4000656fe90006a07812c003e0803daf000b008006080012505a4e4806a0800ed14b5a608014088a40100005880cc08183cd0002e080a60800cbb3bd84c80442191e40334080428900060c80200803ba70028cc801c601f14000c12c7d4001a5bcca0001e0800a8b0070948012082dd1500010080900801faf0947608472118d34001808000e308001910b7895008a0473b8003208004a9080051100446d00100800f4300381c80200802acd0734ec801e1244180004080017f04b7508012080091d9745a48042080b2a9000408800e08002bd0086b4802a080028708002950198590022080e1c1004a34802a08005b3004b00802c0803ebd0089488022643074000e080b69b0001d8806c29603003d8,
  0x744140070080163d0c300c8020080151f028a748072080015d00df408136d0fadc021c08280d900032480f25088b8009a080667d00168c807808021a101ccd480060800b11011b98800203823c00be080057700d0f8806e0804d8d02a734802a08007cd002ae8803c080058f101860811408e50801ba0800ab53315cc813edce1c8004a083131500014c8060194f240072080472900cdd0802208011150269c480cc0800cb914f70c800c8ed40c001a08004250753c8824408000ad025da081160800a6104c834805e037e780006080094d006aec803618be800026081e7310002bc80b208268eb000270804a7f4f3c000c08192bb00028c8012b5d900004e080060706d9fc80be74e2a800620801c330017cc8072749fc0003c0800ae704c558802a080718300271480220802ccf0887d0803808008dd2656c0800413aaa8002a9e40e40174080977f000ad486a22f023800c60800c837a5b9c8054,
  0x802d3b001ba8807a0a14ac032808001f308002c50371f500da052d80001608018b900120c801408075d10007e4800a0801acf01aec8804a08034c9001e7480ba0800a3d06257080180800d5501b860806008163f90000a08070080bd950009c080e60875a93000044801c080c685007f44803c0805491000834800e08005c9003f388114306880002a080010dac30c482da080204d103bd8800608a7ec10000cc8098080352d00bb6c801c07d31c0032809e60002a0801b411444fc804008006f7042ef4816802bf2c0170081a0fb001064808805d89401fe080092b0c7350801a08054490076f480060800305008c50801e08002ef074cfc8090080199906871c80b408242ab00086c802e08043e1000ff080800819c3d0019908034081714d002d78803c0800049080005312bb51024208098b90001948106082715d0003c0803208006ad162d1c808e0800c610015c080424c8c84000236c068005e1000035d5569480b0035f5c010822edb400100811593000ce48014,
  0x1f77c006608006798c4438801a0ce5f4008408016d3000ea4801e2e939000067b070c001e08142e10001e8809045aac8004c2685300042043c44008a6372180030276ca80044080417b009530800408232bd000b888104b3c800003a080149f003cb4800c1c5fe4005c6a85cc01000801763004fec83860801871040ed08166299dfc013408030ef004514825e08002a541bdc080e409e1cdf00000880a642177c002008020630d55d4805208000bf026f588008401488003a08007610db4a4802008012b902560c801608008e94b4848802408004c1b3c490804253c454001a0800049080006504611900de08000a30c4d8c8012cbeaa800127cd9fc00423a87d0003608017a50012ec807c08040df000ef480de08000ad14eb3081a0050ff000700800d1f0039f0803c2220d800780801e2f01fb18813208001370bca3c803208fbd530000208004080036d0368288030,
  0x79e54001e080d4e1001d7080080800aed00d420801c3f013800da0800b1b002c84804208fa5000100973b000362d56dc002c629ccc0052979fc8011008013430226e880107acfb800180825e850000a88030544458003001ec78008c34dde0000410000a73ff108806c080004308001b103570103c8b9bb100010080018d516630815c083dfb70005e882fa021b7c003c085333900009c801408029a1004594801e0801e4d02bd388006080a2890003ac8064080108501278c802c149054005e728fa0002c0801e25046688800c080047f065ed0804204624400301e490400ba0800529915ce8803c087c86d000020809408007dbc251b880020807019001064806c6491d4003a82570800262b1d7400060579b00046044094009c08001753d1e2c80f80c3484002808036ad0005f48536020aa0000c01b38800124fecbc0028,
  0x3999840048080080f97bc2480da0800ed5032ef08022022d0402580807e350057cc813408004550041b4800a0800017897600803e0847f4b000034801c080083f004ca480120856495000318801a26cedc003a0802bf900138081400800313019600801c01e25800301532580042c71e44001a080011907fd5080045eedf8003208008833a139c801094b0240012080005398a00080500800d81008420807c1d092800840801549010b60801e33051c00f608000bf075eb8811c080075503f10080062dbeb400483532f400100236ac011c2d5e84024014141c010812badc00be190e0000b6030fec001e0801c99018c98801e05ccbc000a08140f300040880060828fd30003848032080e4170003e8803a08800630000fc801e10000e50e7ca8803c33ce1000420816e730000e4804e4e7ad0025a08009c700a114809c1b835c005808000a3080010102610d0024,
  0x9eb6ec03d8132e940114043d34003e82ad20002830edf000020800b47008f4480820802345064248801256052c0090085e7d70001448054080032999c17480fe080008b01b6a0801c2e22280188aec7d801b6080082705b25c807208408610000688010223968000808028810071f88004080006b2fc6d080420e0fdc0054080846100063c8002080080f007a20801c19c518006269602c00d208009eb0053c081da081977500040c808a0670d801aa427e4c000a083377b00015081140800397574bd8803001c2a800080800509051428800a08012cd078c6c80ae02a6d8001401c0a00022bf3cdc007e100002f384ae0803209772c002408040910169048028081b8830014dc801e080001111f23880840800f470035a080a202f13c011608118a300197080c001f190034809668650000208046080c293002a9c80140cdb940058080a099000dec8024,
  0x8032e9000a8880be113c3400080844cc001cabee2c001a028c60001e08759a30000a4824008002a501807481300800b030059f481ac080e767001bf48016080063d6d2c00807e080570b000a14801213a220003c35eb78001a080040905c70480723847900024088e0e10000388018080260501463880061209f4006402b2e40018379a640038081089d00028481f008051c1015c0c833608f8b49000018804208046790004bc803e0489b800940804a8100aef0801e08471d7000054801a07ad800012080310900307c80240b5a24016c08029d5010074806c0f3354003208000c508004fd01ea010046080115907047c803e091778004c0800b9900216080b40804faf011dd880140800eb90024b08024033ae80004080001111988080200323c000721d9d7401866bc3f000601333f0018a09221a3000024800e08045ef03c3a08060099cb730000208090d1dc800046,
  0xd7da00010468fc000020d0004004201a04800348c2170002c0b5fd80036277a8400460801475002100807e60342c009002037c003608e072900001880082fe108003c5baf90007601a7cc002c08008f96137a480701d3b7400f00809fb3001aac81dabc77980270080385f053658800208050b70067cc822c0d81bc0062088af80018881b88004cce5bf000e009d51b100001080ba0802e0700072480281da534001e080071302ea1080d40800607003a488048080074502ce788042177364000c088998900008c805e08006fd06132080121db8e4005601c97000700800f4f005370800c02461800560c72ac004608092f3002e20804a1c0c54000608000bf014d80800601e55c00b203a7d0003e080059908a70c819e51c2a8030408017c9003570803c080106900403880120803491001bcc800e,
  0x15f12c00540eb14c0050085657500007c801e0824f0001202a2ec0040185d3c004e02451000440852e230000c880ea080246b0043f48006080665b00048882da5b098c004a080e629000f8085d6323f2c002804173c00020b5180005216cc8c002a08462190000488006081e5bd0002948018080f7bb00015c800e08008dd003af080229c2fdc00600ad334007a578bb80016088b9c001220f8c80026a81da4002e0815583001bc0800e033de4003408000c508000c794f1c50030219e4c0066081259f0011d080682f01400042a2128c000c080215903097c80160800d1f00bf58806c08064c10012608030080002f08000710a7941003e08025f90006bc811e08043690006a8801808021971234088372082e9c1000ad484fa0800617010a0080360816471000f1c8058080319f0024cc802008025e1006844800a043890002408007bb6e3118801408211870006a08060,
  0x8018850fbf5480540800101080016109f735004e149b1800e408001eb080023900de810292062874052a080247d000b1880360cad44001c0ac7dc0012080011b038040802a08011fb241a34805acb2278003c080001d13a0408050080201b0e73208010021f00003c0800c110089e8800e0a0cac001c080006b06318c811625628800360d990c000c089fec0006080040935abd8804608004a303681c8018081fa6b000114804408298610002cc803a08001cd008ac08044080c93d0003c880540804d33000490801e5a4004003c080122901b55c804215b368000c03494000167ae41c002408099cd00a67480fe0440f00192487b34003008017f300122c8544a8c834012e4710c8003408000bf07d400805002af2000280800287014130805a0e631c00300802b9701053c80388738e40016080017f00e6a0c0aa63a89400124722880034080068303b88080c6,
  0x7f83300066086e1190000cc805002944c02b20c87a0013c6399a8006e336cc4000a0800b2940b8e880301d65f8007e01a8d4015c0a6113d00000c812c080af57001ecc801ab84b5800281b2868002c085b9810000708042088afb50000ac80160807e43000b4081800426c000381b71f0004e0840f3f0004cc8108512cd4002a9e62f001ccac6c080392c3b08c00340ea18c0012080146f01c998801801a9e8000617b17c001479a074000c080009d0e9804803016b47c001801a6fc00582337b400261c1e00002201e80402f008015c1237524812a0839d07000108802a0816a33000f54801808012fd2c3a9c800e0857dab00003880ee031efc003e08001cd0504d0800a06096c0008080462702a5bc801e085b0eb000050801c0eb3f8005c066bc000041fc5a800540804283002c708002,
  0x802cad014b8882020801367000bac80a20f966000f6086c68b0001a4819a30bb0000940807e61000a9880ec0800b1b10f00081ae1ffe9c00cc080500303bbd48042080260f0019f8800608055fd011e2c8020082945900007480b4253144006a08006bb21d800800e13b55400ac08002e3007e24801e0b9310000808073ab002540800c29d8c8001c080020900ca50802a26667c00683d62d400c01246fc003608019ed004820804e08b56450000ac81240a80cc033c02193c002605ead8000a54fdbc004a080004708000c522d751005a082ba5d000a34802e08e08000080983853000010800c58b99800c059a328000c059840005ad6e874013e0810769000110821c198d78006008020b10027f880c40ec070005aaba494001e08bda0004e0800059c01cd48006079998000e080025707891c8006080038b08fc3080847a00f800ac,
  0x809cd90073188048076e0800340813507003900800608043930190748032080d8ad000350802a03c3d4003a086a08700004880020805b190006048018080356f006d94800415357c003c08092a10004a4802a0814f570012c08014080078d005d98806603924400e436d774001829b12400060e8be800180801c73032d388004a3fd10013a099ab400a241eac8000403fb70003e081000f0001f482ee01e84801200801efd001198805a0803c8500407c826408074fb001f04805a08024df008048803a080a4c300285c8060080543b01a31c8012564c90002608593d70002e480120801b25004ac08078081e28700059080ac0804d5901dbc880840867b91000090801a81012400100809f890019d480243c0e4c000e082ef80004055290000c0800ad90b6e68808075bc980034080080500d890802a039da40084080649f00068480ba177d20002008006ad0247a0809c,
  0x8209b70000e8800401dc700084081fd41000d688024020d00013a2167640210084eb9b0000f480c60802287000aa080300f3f80001808006170061708042034bc4009a029208000c734b80013a08008bd00f22c82e6080003b0639c080a81057500060496590001e08001eb09a224805a081e4450006c08030080184d05f760807a1c166c01080aec5c00525a14280018080357b05b4888030080374904bc488014080222500328080a00814f150009c08006186e940002080019908f570801e080098f00391c800401d4b4001e0801a7d003630803846fb400052021e3400380801f670007cc810608000e908001a5020b2107980823ec30001b0804e080314505dcfc803208002cf0cb950802a085bce7000094804008003970db354801a355f1800580803c5b0068b8807a0b5394001208003470c5a208034080006b04063880780800095080025f03aab9000e08003f115710c80220900cc70000188038,
  0x800611009184800c0800095080013917c53d00162327b800140800137065d70800a0aa3f0b00000c802473f824001448c21400a608019b10e87408042080592100198c802a054f4800244d7d200536080078d159ae480e208a474d00003080322e303400700832dcd0001a4800c0b1804000c08003c700d35c800608003f501eff0800808017c900bc608046095dd7d00000c8018d4f82c002608001b76011988028080021d53d018808c08507000d611dd8c024c06777c00e608131cb0003a0802e080221b0014ac80020800161016300800a08000e30285b480c80b67ec00121051480022088f2bd00009c802a2bdee0004a08005f393464c800421c984005c207fd404b02b2e1400180309f400060c26b0000408953b900004880720dc194000608007e10023e8801807b978003c080017571feb080fc0275e8001e4669bc00ae1825800014,
  0x802467011364800c0803b7100917480840808c89001254800805c1c4007e08013693759208052025cec002c367bdc004c164ff400325571980450079bb80004080df4b00018080841910b800300803eff0006d8802a08589970000b480aa08005f3005d7080340801aab0d31288074080019108001f30c60e1007c0803bd70095b8807a080e6cb00763c803cbcee7400c66fea7001fc066378000208027af00b7f4808e022d28001e08001b7b1911480ba080033d1540c8805008024f50053988046c6cbf4004e9449a000788d951000480800c1101a9a080320800a390f571c801c5a37bc00980f5fb400c608006c50ee65883a836c5c8000408004ff00729080022a6aac001c2884a400360801b230f1788804808018df0f8658806c0407a0008a08001cf02dfb48194100000d79f01c81a403649c002209e62b70000188066414b640104022d4400e4,
  0x83d33f0001a4807208000e3356940809c080135d0f9c1881222913dc00a85f071400040afecc004408151a9000ab4816208b8eb9000020843208007d375a8ec820a045538001c080026b0485108066048f6c002c05d7f4002208005f33a2b588002b1b8cc0094080008b08c8a4800e08017e102c140801004f620000c08001c10372a88012b90cf4007214178000bc2fd2f800220800a67182c04801a080e31100073080401b0e70000e0800cb9001fc48090080496d0007c48058080155f001cd4801e5022d8006604aeec00123ff8b800300818b530000d88024080015b88ef9080f802482004de0923940002080983b0003208016083ecc500009c800603dfc8007418f280001008005570c04e0804402ade800883193c8001e080089f86f0ac800e08029a700bd70801eb3d19c01d80800eed0016bc81b26b41600028080016708001c9143e510042,
  0xc6c5c00280805eb701cd4c809c08000e5080025103054d0068080b14d000784800608004b10e009880640808baf01230080de080cdc00bca7d69401ae0800a756494d0818808015412af9e081fc0800241006528812208008a500598c81b0234f74005410bf5c004e99e480002a080329f0055948108080052f029e6c8052080008b080024b105799000e0801d5301a224804c0da5d4001808000ad01a274800e2c7db8004008003b3004ed8802a02b0ec00d80805903000a8c804822d3c40014a666dc0010064a4c002c08007270660a480286be74c00060f5688002aafe81c001808001a3cc1a4c80060800097080014b50b339023c372ce0027c0839e0f0004b880720dce8c0082661080002402782800960802e0d0b5224802401f314005402895c000e080083f003800800a08015c1003aa480480802ee7002f648006080064d031dd0801e080336701101c802a080010d11fac0804e,
  0xd349c049801a89c021c080026b020d14800a0eb8c0001408034bb00b97880761450440024080539f015204801e08026050076c880140a1b00001c3609d8003e08c5540010080015b22581c801408294c70001f4801608003e5441be8801e08010690080c4803c08173ed00015c804e04a7180054083e2190002a0806008006a30140a080204e51e0000c0800b1508c1f881d4080046305ab60810e03fd6c0034081eac900105c806c0801981035c94823c080003554f014c32e01f110014c20da78001204a02c000a04f4a000481c04d000a808000df080015d0a3141004294425c001e06cd80000808089b9002e10805808005ad0d5fc08012de0b64002a04ada80044080079d157e40802e0802f050059048074c3a49c004608026f50870f0808c56a568003c22cd60002208003a900fd2c80120802fa50018a8807401b9d00016211efc005c,
  0x17dcac018a08ec7d7000018803c0800fb5022230800808030230117a080240801073006958801e0800493130e74802e0269400030080023900c1e08048b40390025403d838010604161c00125eacb8002a0af9a400086dd594001279ff70002a080480700844480162bc3b0005c08007130880d880d60da87400aa04eb68010801c53800240800511028ee080782e70b0031808003f10169408018655cd0002e080001d080008b20b8550030080098f033024800c08005cb034a94824679be10005c02c278006a080094f22f2cc80d20802a55000f0080446ffb380040081561f001db88006200000388edbc80245ef2e40038080016100e68c8072035c9000641588c8009e0808861001bdc810608003ad00ef40808c04bf58001c084ccff000030800c266748000e4b917c0066a34350000a0802ac500468c805a01b6480176,
  0x80ab73000d30800c109f4800043f21f000060a44b40030082e46b000a5c8048cce6dc0012080046901c59080080801d231264c0804e06cf64001608580c90000788030021ee800240bd4b0003208012410036948004080275504a1cc801e08019a9000a68801808023c90b33b880080800df308e73880720800db7002c8c80a60d63f80096080026b08002e700b695012608003550c66c0803008002e3005ca080200802173001460807c080001d106de881924c56e404da0804609001a1081a4088ec570000488006334434003e4759000018080ab190026f0802808002ab033480802c0809c11000508800c0ae5b0001e55afb4000c080060d02dc2c802a080178d0049a88076080611300753c80140829e75000b9c808452e05c00285d5904001a08cd78100002880a2084b14900003480340800c7302361c8026082ad79000110803001d6f002be080015d1578ac80b208021af02b2f08036d3206c0074,
  0x8008e1072b48800408001f3181e008038082e500004080d82b001038800c08001af080023b032191003c1eafc8002a204d440012080131900ac808086991a8c0010085ccd500021c801415591400720800c89003218811408000ad0281e080160800287011a3c807eaad588002acea48c01d40a4ccd900000c8546cc85b000d20367bc000c15ae3c0002099854b000010803408010a30053b8805412942000200810213000aa080406d6f20000e080036d0106cc804808017631575ac80360800e2163bf98801808010250cb46880042998b000320813dbf000e84801e1a3c500046031c7400500800b151be35c80523313200072167d3c00cc19b3fc002008011630060948012080016f043540804e0b84fc003c08003ad0136b4805208039a100f22881fa099fa40078081e1510018f4857005a064003a087b5c3000030802409822af00001880b008011c300ae38800c,
  0x8005811140e0803c37dc78002a0812ccb0005e48024084bb4100022480481108640004080264b0019a48024080121d059e5c805c080cf6d00203c80060a9241100000880063cb084002208016750e7a3880a40803ebf0061f0802a0b8dfc00828d0b280024810e70002608040b1055544805401b34c00120800ae50068d8814a08018ad00cd6481660803299000d38805608019ab01643c805802c82c0344080a49300016c802a0931c000de14904400100fa0d40006080078d0353e8804e080201b0e47a4805a7a7168006208b693f00001480d00800b2d001a1c806008004d50f423c801e08053ef0077e8808c0810a6f003470813e080011b03bffc800a3b9580001e08004eb0059dc802a08006490f7a1080440808f710016d8804e08001e7019c1c80c6083cbcf000040819e080038b0c176c808208016f7004e0081520803259039d3c828c0800bb7024474807a79aff000cc080041b7d1b4880d208003df036ab48006,
  0xdba280004396ba0000201ed3400760801147008fd0808407bf48003c080f3190008708230080c005000190800c08a133500009880060800eb902a644802e0800853005d30801808001754de6e080f284b58400b80804ce7003924802c08afa404ce0805f3300087880a208043eb02ed9c800a338100004e0cbfdc000c080004308002650cd71d005c0800fa3003a54804e083518001cc8ff4000422d8bd4001808006a3db80c4800e02203000a65c72c40086081752700027880480803707000ab88004080030502af0080540800e870e9f8880840885300018080009705e6e081b86eb190008221fe7c00782ee0540006306b70001e056cc40030c03954002a0811b13000cc080a81000059a37c70805c080990d00143880460802bf306e8bc81fe0800d3d001290835a07755c006c0805c4701ef3c8018081095b00018c801a0861d3f00014080b408005930078c8803c,
  0x8000c508000fb0c10d500500d7384002808021e9000b7c831a0bbf10020e081037f00038480fc0804a5d0123848030bbc2cc001e0802395000f00802004c4c0009c08015170279c88048080011b080017b00f669000a0809ce90005dc800c0bc52c004208010a5010008802c23fcf00030080092b01e410802207257c001274776800060a0b0c00320b8aa8001e080469d00034c802e08006bb0061e080862b9504001e08001a508007f700969900a2034954003c39d58c002a080138b001df880340800061649020808008043f90486e0803006a900018008030bf0076008252080477d003f44841e0804633000de080fc0949c80104080032901e92080d008004cf0cb880804e08021d70402cc801208007c9001ec08014080e339006db8800c0801d69001180800c0abe5c500000880120803b4500be64802864718400480cd0bc00440801b47025c4c800402fafc00b40803ebd003bac802408170d500111c80fe,
  0x8006fb00eab08022080b7130012e48062080485500d44880160812aff0002ac807e0804325004380800e08032c900ef14803a080006d24edf0802625e70c003a08017e9042a508032080570500601c807c101c1c0096080143b0717d880500801813002458803408d5d3d00006080b0588f4001b07c9ae000a2080089b8c4cd4801c080059f2294c4802a0801a230086d080ae0800d693b7eac800c8d336c00a208039cd0177d8812e15d83401b603feb0006a08001b7009834803c080035b0f0bdc800608002ef010cf8800e08448330004f480400801327004b2480500800f2900353c806a03c4f8002a08000e9020f1c8030231e94009608e8333000018802a0800ad9080bec801808006fb00b85c802c35c3e4005e45381000960801fd301419c802a4430d0004a1732f401a8080074b90b34c823a08398390000a8801a081551100056c801e08ae48005e0800d8110d1cc80083034dc00481d869c001c,
  0x7aba10004a08009a33dc68480a0080452b000354819a14f79801382f5f18006a080059911fd3c804a080bdbb0087b0803a0805a3b000624803008000bf022ca480361b375000320801169079864802408143690028dc8022054f00008c0801fb50820a8806009c748037c0802e37000c9080ec0a0a6801720fae5401500800137019644801a080007f08001c104e7a1000a29976c000e2b67b0001008005cb82023080302ceef000020476440186379a6000cc08508800100e64d8002608015911f6c548088080092500a2b480060800c5f013ec0800295b4e400b21fa74800200fcd5800580802d9d000708800838ea080028080089b00940880500a7835d00000880040802263000f60804e08002cf0ef4fc80500800241008da480dc08056ad02ca9c808c0800b93054ca48214176c34012818b05403e8080847700611480d804557c0026a321700030,
  0x8003a901524080061ca6dc002a080e8af0001e080180803cdf03ba30804a080007f08000bf63139d006a080790100154880080b609cd000008800c080fb2f0054a0805e76a0f4000608002c50a25888038080240b0108888004080021d0a09208054057f78000698e16400240802e39001644803c01c9bc009008053ff019d4c840e080163d19a010807a08021a10009dc801c64172402e20c594001b01f836000200637a0005428bd58000c080040729c7a080120801df504c42c800c08005cf03382480540e34d4000a0800287016188805408031ff03dec08066081091b00083480f00805aef0043bc80080800095026a94802a339cd0003c0212780054b7c770000402368800382cf6a8003008000b308001012039f9001c0800b1104bf00802008001cf1fdcc080600803ad5008e008010080867d0007e0800e0808f3f01031c80fc080716900215c805a0802f510008488066081421f0020d4810202dfc8001c,
  0x804bbf014a708022081d075000264803e50d250000a3cd9bc00120814707001fc880960801e49043b24802a2f839801081e54480518087c68007208068bd0024bc82f4080a81d00c22c800408002d7005d54801a0801e0b00b5f080840800185621cb880540800dd3128660802e0800935076d7c805408006230a415480060a3e30000c6b66b8004e208794000e080d5ef004900804608012fd00e6348068080c437009364802208050fb00e76080841a26980050ae0188007c01d040000208000c70b093c80460c1a7000360800469027cb480ba26e350000e08004070065d480540820cc5000364837e3053f0043e08196b100031c8078ab6e9c00222e6f20002608001f70351ec803a249c6000ec0800241056bd8803a02fcac006c0801ea10025bc801e0891c0002a0812b57001ee48012db90480014043120002208000c708002091b522d004208000c50800101355549000c,
  0x32fa8c001c08171530015b480aa02c66000187d1a100814477318000c77049000140806e8100036880520e3e74000602d618007a08f84730000348010027dec000636a4b8003c080001708000353f0001003c1a4408004408038dd001100801c080026b07f4b880020ba454001c332e4400027337a800a8c3c148005415d310004e1486b4002a080521f000620800a08012b3001d7c80140ebad4000a95d810001404d848001e0af6c40036295280001008001bb02a660801a0646040040098ebe10000248038080af270002e4803006536c000c080158f04444484080546d401c805bb2c01aa01f7f0008a17aa04016eaf7ae00006080015b080033702f84d0018942f4c0072176a40001c60c9a8003c047130006c0563b80018084a42300004880060800089d66aac8056,
  0x384ff0001208000b5017d24838608000f103db80816020c0400098300490008202c52c002c56b5dc000abf4ea0009208005ab005fe48030329bc4000608017a50bd11080ea67881400120800c9500723880400806c0501816880301d4cd800300800d8b004d58806804d3980082080043f01c19480122d1320002008007e13e8ba0802e080004308003fd07b96d00020800d81035bc0802e0b48dc0042080052f003ae0876a0802141011ffc81b623afa000180fe530001c047d180066185d240008081e2230000a480760591f0003008025270b8ef080200eb4b0002aa8d2c4001204a5d8009609275c004608002dd224ca08036463c7400302cdfb4000c0800cbb566acc804204b2580008081a1070003c8802e09f2dc001e080036d081a5080060ff30c00020a2680002e080071f051b4c803c0805aa30045e48020,
  0xc381dc010e26cad0000c0800329594a2880460800b892b1e1480120875f370000d880a208000c12b6dac8012081a4a7000fc08060080003d3aab80802c08033cb076ee8810c048d500098080012506c560800a0810d53004a34805608006c5003760800c0801c9901cf4880960800067135664801cababfc0168134a5400200b4f8c01021bcf50007c056c88001e23bc4400561136f00084a97f680090a72cd800226b402400980d37840028081156f0003fc81740803217000a4480bc08886a5000104805a09be10003408872810000a880960801183001434803008000956b13cc811a080041b08004cd003fd901640abbc00334080098f005508800c080ac45000b4080080800593003a10802406e0080096080386f001da4802e0673e000500800611a6144080900917e00018080098911f69080280800e1759cee0803606aadc00b0080064902ab748016118de8003c,
  0x8020ab0bc13c80620802bf90be0a0805a080201b003994809a0800049080004f039d09004409e53ad000010801608049550167dc806e0bb3880054082303500008080340803865001428805c75c7a001ae0802d490006b4802407b7bc002408031b100f72c8060080118d001464808c08000c1080015d0c9785000418000072470ecc01208105bb000630801a08188a50001fc807c06159c003e080f637000d1882b80800a67020ff8845408560ed000090801a080393d009d3c809c038324000a0800b65040650803c02f0580018085f4110000a8805a08003b9012834800e2324c80016080028144cc1c802607ff40001808004eb09eb7080d0081209b002c1080780800047039a80802008001eb038140801c080000d1c9c38803c080038f00e010803c03dc98003001dd7800862ef954002a35e9e8000408001150cf4b0800c0415c80002140d4c00ee165dc8001e08051df01613480980800e0900a34c81d812675c02d8,
  0x2fae4005401e7ec000634e360004e0e1084009210bf200006030b2400f00227cc00120d6d90002a08001a518a024801c0803e29006a74800208001e70b608080300931c57000020806079222000b278a70405a20801c19006f8882f4140a500004080015d0800265016cf90072058b6c000e4a1598002a04571c004c082e56500021c801413838c000405a17400128ad3f8001e080090700d47c808a088ace50000788018081607f000dc880500827769000278804c3903f0000808024f502344080220821c85001074801a080015bb0f7c8800a080085d002d6c80060227280054092880000c080006508002e302659900aa030b9c0246027298008e01ba74003607e300002a0847c87000294802c035cec04fc0766ec003c080ca07003f84804401eddc00040803ea1003a44802a10f50000300801b83003ae0801e,
  0x5f4d58001c0818af90000c0801e080bbf70009b480fcbbc3bc00a20f22c8006c2f02b00012080106900315c805a08111d3001638802c080033b043b4080460809e5f00786c8002080bff30044f0809a080307d00795c8042082ccb10002288036080095f001b9c801828683c00300805fc50010a4802a22e16800240806da500a7a0801a04a194001c08000ad02f0c4801408833ff0000f4801e0800f43004a308136c2a60c001e09209a9000018804485b1a0001809e31930000108004080017507b2b8807214e35c000c12197400561169800028080010d068970803e0804b4300ed8c8082035850003046f230013e03569403721358d003ea083457700027c80140ca41610000048060080c6a100935c80180800c6d00592c8024080006708002cf09c12500961eb2f0001805c5a000240801c33007118801e01c68400c40800d79006b34801a08096a9001ea0803a080a6f7001674800c,
  0x662d40214cba18c00ae066b2801c4081a1f10009b0838808000e50218a080f808031030005b0800a080011504dc7c804e08001fd00e88080087fb1f0002e080b10500015c80723892b0001407de5800481caf98007808001f300e998805e0801505024264803808007093531948016080366b003c9080740859341000268802a0a481c000a67ce60001e019e9c000208005fb0f9fa08028080b4c10097b0800c09fd98006c855ae00146081c931000c6481c2080bcab00053080a60a0bb4006208113650025c081c8aeb8f000540802f0b000748823a08099cb0008a481ec08000ef03039480102c595c000c0809743000cb4806e08000490800061074a9900580800a7f0108d8802a539e5c00600800ffb05583c804808001bb03d11c8018159bdc0012080148d166800802a047d0c001e4043100038b0bd00003408058a300790882cc0800a756a210080482d3d90003c,
  0x5a0c400120800287029270803406a8a8006c08039bf004650800808009e300196080540802dc500b788801001def8006e08ecc9500001c80283999e400680806661013e44801e884ea000c0751120004608ba36100009c80440bd71c00481c1c3c000a1c57080006080689f011b5c806c0394740018020c3400380c8bb1b000004877a08022a3006830802e080051b181bfc80c00800f9500891c801237c83000060805e4500cbdc800e080099b0019d880ac08004433dc4d08050b9ce9000960a8d5400468be318000c0808dcb00240080480c47d0001408015f71e3e48800a0805ad3027b9480628b80b00012ddc3cc008e08024790169b0800608078e50006248014057bbc0064080004709021c803e08000e95830b8801608005b300e5bc805a2c65f800141f0370013208092870014ec803433309c001e080008b08000d309c7990018a9a298009e,
  0x6431f4002003db34005802aad400140801ea1002d74800a0800f17009048802a05e53c00f80a719401fc08005512a5b5c818802852c0046a6d8e00032088904002e0bade0009c08006490056e8802c0b08d0043c0802bfd0085c880f808013190179088012080174104765c800a08008f9026eb0800e26cd4c00340286d4001208013f301825880080d1ee8007c05f580001e493434006e531118003a6dfc1400500803c5b02d5fc801208038d50085708004080138b00253880140800427065c00801008005db319b60803208066d1000974806c0805a7701891c811208011a712fa8086f28639a4017208000110f6888810808a82800420fe6dc002608093b3002518800c0801d3f0062c080360802507034c1c8018087bb400160801e07004998802a359784008c0809985000b3c800c02095c001008005cf005424801808688750000cc8008,
  0x2549c00060804e35007ea08004a94b98002a0800aa902169c80120806fb50082208018b61db000ce0800a970aaccc802808001cf017604803e15bdc80004795fc0004208005930134ac806c08018ad0022bc802c090112b00001c8172080f01d003d98803241bda4054408001b100e9348212026048000408061c7000c9080127af61c01200800191018f24800c080545f0035dc804802b95c00fe5143a8000602c9cc001c088adc0044d0ac8c000a083cd27000078803217d7ac008408504d900010c80160fe0d000180a6020000208083b1000884800c0801e9501d42c8058080268f026a8480486f66cc00240800edb00299480181cce3c01dc01d21c047408016ed001274806407350c00061ef9a8001a087411d000064801e43d258007c08006d9077670803002ee300006080368f015d5c807a080204d0444d080040800ef90152288012,
  0x2f0364002a36c3a800260800f7f01d07480404a3d0c04340800c1106a93c800c59aacc05bc0800223080035f039865004867896c0012025f800032080043f003854806c0258ac0010080067f07776c801e10e6a800120a9044006e01e968001228be3c0016080007f023a48800208009233263d4801008001f3018894804e089838004a080058f15185c800c0801e1700104c80542220c400720801a111df320801e132ac400280356f4004e080010f08a408801206b3c4004808007cf03726c801841a2340078080007f080022d1292f5003808032f30008fc808a2c64e00022080044300879c8078d52994006009328ff00000c801a080538301836880c40800029080003b0a3a71011a080189d0035c48044080199300457482fa08ce40045c0801d5300a1d8800a106884000c2e3fec0066080010f3a88d080480800c83004680800e2110b4000a0405f00032,
  0x1491cc007802166c028a084b780142080929900558c802a08013ed02b1d08012080032b004ac480125d0dc8003e091dc13000014800c08c47c00420a14100010080074f3ba9f08014033e38001e0804d650013ac80242a349c00040bfc7c001a08002ab018128803a08018c7007644802a2275e0002a039e6400384c042c020401d00c022008000df08850c803e0807735013bc8800408c430000e0803d3f000e4480820804f2d00ed90808c0828f31000ab88096080bc830006448588c614a4003a03d7b800301759f8000c080ecb90023d080148324680030233f98001676cb3c00560801f4902be5080240aa8a8000408007572e524080844e8bf8002658aaf4005207d7a8002a0802beb01dae48006080064100aa88802408050b70007208080080ec290002e0804e094f34004608000d39c9bb8803608037610011c48060,
  0x24f44004c030234008408de25d00003c802a080040f04405880bc6e36b0000a68fd6c00121f7658001e09502cb00000c801e3dddc0003e08008cb002594801608002e3087d6880201f7fd800102d0bb8004806f858003808003c74d6008800c229de0001c0760c800920800dcd0e45a4804c08014b105b02c81e00808441002904840e08024fb000c90806e26a43401620375b001ce0291dc006a024cc0000e57dd3c002e08026cb086628805c02e550006408021f100bc88803c0800abd001830801a5da754000402eaac0024082e7c30004d4801a09ce3430000088042113bf4003009be1c000403114c00960801697002880801208032ed001a0480320222b8018a4d526c00c8080bb4300014c835a1bb6e000b2080079f05c01c8012212c280006c8d3b400300d0014004208071ad00f228801e,
  0x8003cb80f4cc802608024d70027c8807008005bf050d1880600800bcb0caf088014080010d0a34808028080002f08000431e5371002041635000de17c7d40010562494000208016c3016130806c080028701fb58807c080678100054084b808003f51bf950813c0800281020ad883bc08005e76ddde080105e59c0005c16f778001e4acc2c000a0742f8002a0803ed700f57c8006129dc8000c0897c0004408008e9005e8880360802a1d00084480063041c000deb3a3ec00063876f8006017f768004c0800c2f1b2e208084070278000c08006ad007e00802c2e50580024080011501e3a080220805b970092dc8086080dda10002b0805a08002ef12efcc8276020f90001c04fd58076a0814a2b001c04800610bb08002808022a3002808801a0813b1f000244803c0800cb5007ae4801e0806341027e20801c0422b80024082aedd0000608036182e5c00240801c4f000aa48008,
  0x800185080025109432d0072098774b00001880140207400030080024bb3666080c69edc3400343bd00c00620655b80070129ca8001a081a6d7000c5c8022080460102a8d0804e080080f2f574c82280801529000b4c8212089c83500004081507a702000104476000038080021d103c90802208003b373b8dc80541261bc00380800e57004bd4802208014b705295080a20317040002080336b02f6d881e6bc5ab40196080164f1b255080180800251010080802408017cb002d48809c080ae8b001e008032a5d37c00660803611020050801ccd1748008010000b507f588800c08002bd007a80801e0800f47009524815c08c628100001c82da0f0d68000c12f8400048080007f01c3508008d81760003408411bb0004c8800808002c507d938801e3175f4006c080468b0021c48016080022d08002d702aeb9000c0b9850004463dfa80058092418000608002ab06546c801a08093e50118788022,
  0x51b210000a088c5c0014080732101133c806401a9dc0062082058001608000a70921e4800c80fcf4004807a154002c95788c006a0802f7d01738880c60800d210c4494806e0979c0003c363e780378080e56700039881da08008e9cb1e2c80788c1fc401aa33f4a001d408002dd0fba58801608004fd0ad37c800823ce94002201c758002a0800047080015b0e23bd00320e728000100803afd00c4e0802a16f704000628bc0000140804207018a58801e20138c00ac08002bd0b886c802a08009070f8eb08024083300b000138806604293c00180831e470000cc801e955d10001e0842ec50001ec8018080195107842c814608473e90003c8809c040c400070080094f1565a083b6080046902407483ae0854761000098800a03db24000e0806791000ba88024093920000a0801ff300077480060800083080026504740100125bc8fc002a210c78001e,
  0x80c473003f0080bc080003b13071880760800853bb5c3c801e08012cd07d2e08056082e52f00091c810c08051c100081c81d40806ef30003fc811c080d91b000a9c81080b0fe4006a08086990002b881d4080044f122430825808061930004808014081181f0000f880120802bbd00224c800c0800f0715473c801c38ac840002aa2ca0004c0579d8007407dda0003c105f38000a0854d3300006c804a080282107a54080960570c4001e0b69c80036084d6c300004c80526404e800062f835c0068043fcc049238afe800ba09236eb000014804e0803cdd00071880160800ceb026f34800208005e7008d8880100d3fc80002080dc2700085c80facd1e50002c080175d1a487882da08016cf0340d48086a08a88002a082731d00008c80580810fa300048c8024085c08300009c8072080653f002808800c0801d7d00717080480801d75000a80825e080017b0dad248132080510702f9a0802403c0780014,
  0x806e9300e100803e2e295c0102080033b05938085982d1d70029c0800623006bf88028080033d0651a88020020f18002a08028f701580c802445874c0022024cd800ae08048f70013a4801e0804483001050801a09598c00465cf5500080080683b00169080060800d8d0014fc8042080011b963140800408015bb07c5a8800c3773a0004a08113e300058480d208030df002888802e08000ad50472c801202437800200c0878000a04671c0144024c3c01d6129ca00582219554003c03a95400220a6560000c0810543000348801408657e90000a0809a04668c004a0803605005a088042241b040100080202709d5e4803c08093dd00bcac800c08011a5323a54806e0803517006448804c080025f054db080020811b13000c1c8028cd512c00020801b7f000f58802801ad7800260807ef70019dc801c080064d00255c800e080058f0039e8805208003e506c2f48012,
  0x800e5d088608802a085e1630000fc801a081ae9d00061082be084469f00008c8034080e471001c74802a08255190003788008100003b821d9880be08240a1000e04800823ce7c001c080511700036c802a082410003008a75e10000308002084878100008c80360800097080010706062100e20804f3f014d0c80d408001330800337014085000c0f697c00282373cc000831b3640070080017f030bdc80440800b2d02cb0480162c16a8056408044450004e081d413c578001a08495cb000034801e08039b3003008801608002dd04b99c80145df73c000408a006f00006c801a080ded700543880480810b55001d98802e08c124006829487400288da884003e0800ae70033d080360804bbf03ac4c800417fdb4003e080160f08d9408054085e3cd00005880ae1065a40012041ca8000a24f48c006e0d2c080028905088002c582100008a0809b630061dc803a0c29e8000c0cfae00030,
  0x806df700079c802e1a5e78008601fdbc002413b3ac005a70981000180800dbd001640800a0479f400360285c0000e080004308001a5154aed0064080077944229c8008080446f0035d4800a053a48003c083af810003c080120b154c00180801af30025d481b808022670023a480820b716800bc0801ca511b700816c0801a2d0b3c8881b8083b28028606dac4015e08003d707f67080282aa9e0001e0de51c00260c9f88002e13c5e4006008002390800407018bdd0002c5ba78008a08018d901d204803456022c00020800277056f48803a080aac50001d4809208027c1000d6080640804771002c58805608016070bff24800608005510aa1e0806605be4c000a080033d006780804e28ff14006c08091ed0103448162080026b789018805033efa8003c55d03000420800a9311e1d4805a08013eb358df885501a20f8009c080108701dee0801a65002c000a,
  0x80373f012020803c08a1a0d000028805e08074fb003594800803536c001ccae054006e085518f0001b88036080327b025dec80044b4cec000c08003d73eb67480141b385c0064080377f00b5a4806e080075100221080120810efb000284804890b5b4008a08157e5000268804c77d150004a648fdc006a67435801aa08eecc00a40ee90c00f608123370004608424080026502ed88804e087b8bf00009c801832697c00060811e7300048080c8565c10000608025b100137c801808006f700419c80ca08001bb08002ef0221a100aa202de400e808000e329117480420908b80002080141b0038a4803a0261000020080c72d000140800a080810d00083480180802f830736d4802c024c2c001e086db8b00003881600804bb3001e7882f029cd38021a19736400480432fc00420800c0b0534008050080085f016a60801e08001250270dc805a04649001f008004b10036f0815e,
  0x8075d90069e0801204ebec0054084e75b00005c807caf992c008602b0d0001e09dcf400d2081730004c08005b35c53f8804801c0980018044328005408009a3037a70802c08625af00006881e608000b30667dc81a40805707017eb4802208001e7055bc080263170a400fc0809b93007f4c8426083dd8900031080c611aa9c003a4ab230003208002ef5ca0bc8052085004d0003d8803c0803637031cb0806e080298300095c801c0c68f4000e0846ae700008080b8039ff0000c080fa7b003c788012081ea45000264801802b4f4008a08002839f99308014b0bdc800340802c69006c008060080364f0087c080021a00cc003a755a780014097a1f900002082d6c2a1c400760de018004ed06b3c00184abbfc000e02d56000660472ac00a2080c70d00167081360849df30000fc833e08005a729499880dc2065b001ce3e2c5c001a,
  0x807d750005ec8030082e7690009ec800c01bb8c00241bff5c00540806d0d00608c8390a174340022086bdc50000608020080b7d30086608004cf5ef800081d20880028033528000884bd6800360800b1b0025cc8096080036d0a23b085e608031430021548012080028d00642080080800ed1001db08012d3bfac000a080025f00811880680806d5d0002788024069580000a2df53400180294fc000c02490c0036123dc8000c3148e0005416fcc800921f70fc008208c73003600801f97000750802c080220900069880525879c400720880eab000030800e0814ad900070c80240bbfcd50000048012434ee8002a08000b50826348012080356f000c50806a04cecc00c8085631d00019c83580804b07005b4480501e9d64003a0818bdd0006488042026e740072dc0620005c08014e7005db88058080003508005650a07e9007e08019ed00453c800e,
  0x8082330003f48006080b6d70012a0804208195bb000eb481e03286fc001e19eee0003a0513cc002a08039fb0167e8803c08000a7080033505d1e1002c08142250001d8808e03537c000e082153f000070800a080010701dab4804a12657800041a2560000c1a1228005408000c108000e302cee1009c080017f01ffc882241b2860010209941c00f4085563f00018c809608001eb1509d8804208003c70042cc80660804c3302e4e8801e41736c001a0802be70a7158805e080015b0503c4802a02a40801c8084cf3f00025881f408003b354c40080a8080028d2dfcb080183abc80004203623c000608005cb056a10803a0d133400420827737000678800e081a3cb000094804c0801f4900339c83d806fe34021804d104005e080041903d69880420803bd10050c4800c4f44e4002c04ceac001208012370c7af080162a0ccc0044080223100436480582ee294000e2b83d00012,
  0x800ddb05c9a880240801de1005c20804008127630008a0804e08004454883ac80962e47a8006c383940023a0849e7700009c800c0800a1f04b294803e080127919964880d80803bd700df88800408000fb2a7800805c3052e800060800b9331aefc80786528f400e848791402d8081354d00044c81a2080027700871880200d45a8018008029f300d748801c026df000302d84300026080238f018f1c80700607d400260aeef6d000008805408000ad1992b0802a0e62cc00ea09c9c7500000880ba08527750000ec8018086e21500007c800a05de1000d46a8538000a080002f08000350f7a1d0050080247d0445fc8076066e28002a080285b004254801e0810769001ab88048080020b0079388030a9b9d8008404d6a000ec0803e630003f881ba3fd5cc012e02b49800a6080374901e4d480900801db300186c83504749c40066215c60001c1b3528000c08697bb0000308032,
  0x2a42c0026498f080052080006711bee480360800d55001e18800608014a10298ec8026121ed0010e01ce1400060cc428005a080064900e924800a1e6300005a71e764002462622c004ecb1a98000e0f6eec01fe08010af085c7080580d43a000b60c9fd400700d94ac001a0801159096aa0805a0800b511286448082080011b21685880184dbd8800a80800f6b001d288024080f88d0002a080ec081f8b900009881aa08020fb009fec84321968500046080467b009d2c80720805c5100a0e0806001db20005481c2b800a403a0f0001c08084250134e88026080b6290006bc8034080049300792c800ec67048003609a167900001c800608006f70054d0802810fe600068080c37f0049d080fc24ce08009608005270d591c8004082753f000b4c8050080028daa62f481660804e4f032688801e0800581c9a32c802408001b7080067900c415003c0800e2100bf4c804a,
  0x8c41ac0006392d80000a0800281047a5480680bab840028083f1a50000cc810e08007bb026cd0800608004fd70b1ec803608000c107c1588056bc9e7c005a08002c56c027881a8087830b00010880e008116a50000f881da4895d4010e0806dcf000aa8801008010bb01bc18803608007c90055ec804e116070006802908004500805dfd014560802e0801021029514800e24ae0800160801cf30f97a4801e080002b080009543bc01000c080020900d7e8800c08005770c2bb08054059e6800360800fbb0c10ec806c080177b1a79e480306207e40078080476f001b24800e080741500986880e408000a308000e903d6d1001e08013670075bc801c0a9800300000c802a036ee80068080131900afd8830a085ce9300006c82960808f65000368803a0800035092a9c80060804453033288801e0e9e740060100006742a9a4814a2fb0f801160890d4005208001a5569cb880e616999400300808f53001afc806073d65c0034,
  0x9688c402760800aab303170801017c670002a01cb24000c082541500081c80c6c0b688000829cd08004608001af5ddb9c8036087248d000090800610dea400067e4ab80042080092507ce0c803c0807b8b0016bc803c08008bd008ebc814408002e7019ac4803208029e90045f8813e08101810004ac80b208006b9009588808002c0a800d21ea1fc003634d4680060080312d03467880d20800ae52af5fc802208004a99338a0802a080644300267c82a606930000b4033e8802b408004636ca030806002e9f00004080076d002a78802408000670800125423f61002c08046c702cb1880420802383006fa480400806a3701f41c8044082e039000164802808038c5005454804208031ed03d638803208020ef0179b4801008035330190ec808a08a08410000308014dca048001208006bb0850fc803c08002ab062764800a08002d7083dd88090b7d96802240818bad00053082743379f8000c08020690056708002,
  0x24784400fa0a9fc8006008c6461000018801adadacc005a08005a7003f2080220522fc004a0800f2902ec78802808155dd0000a8809201fc54004e080529d03222880ca1a5e6c009eb16a2800420818761000e3c80160800b7b005f28804809d79cb000018804e0800067027984803006ff0c001a01d458001896e0f8009a080046900eafc80bc080058f171de48004080094909db6c8060080654d0055148002080c6a9000130804e01e974010e081834300075881301c34b8012208004fd018e54815a0800a9900b04080780805999000690814008007ed037c30841404b5a80012a7933c001608000e901543880260800f4f006e24801208005bf002dc88022080064703090c80140842f6b00007c80540801bf700130480340802b4b000654800c24639c00505c3584006603b6a80040080b0fb003108801e17f0dc003c2d2484002a0b1120005008007db001f408282,
  0x4444c004e08003ad004d20804c08005511f3c38802a08f0c2300003c802ad261e00030080086901a7c080500800ec300122080761527cc00140800853004e14801808a154900001c8012080145900c6988022080009d16ba7480060801591009c18807202bd6400080806c31015c7c804c080f5db00084c80a2765c780012080538f008f0480b4080052f002e44805404035c0140080094300337481a202b020003c027fd80050034f580084080025704570085dababb5c000808a9fd90000a4805e943f80006208352c100080c804e0575600004080026500ce5880140853371000130801608009eb0cfdec80860800c0b20f7e8801604fa4c00862b7680007c080044300c9a8803c08006490023d080983277600004080abc1002b0880060863f0500003c803c101454005008001fd02329480040832bb5000054800e178010005a080673f001c0480ba9e105801c6029f1c0410,
  0x1f17100012080089f0101ec801001cbe4001e0801db30009308074077e4800be08000c120df3c82d223e5b8002a08000fb080014b06f9ad002222c2f0000c080009d84cdf88054599b50002c157ca804f00a708800b0083cd63000128804608054e900b1cc8020080dd3500071c803608006797250008010080001d080038b1960e100120802e79017094804808000a308002ef02d925004434cdec001001fb0c004202b20000122592cc000e08017ff24d1c0804e4d786c003624d0a800f4086e4250001b0800c0804db301cae880020801d5300347cc028080033d179de4814631581800240806475000310808a0822e1900073c851608001f7028930841402a1b8004c2f5d10001a18d954005808050d5005ae4804201cde8001e08053470077648054080048105151c8002080155f00c940800c084f32d000088805808001fd4a92c8804e08006850877a48042082a17b0003d880080805c6f0048688066,
  0x800277021a30834e0805297000f048168080064908006fb00270500460d14a8003806c3380004080058f020ac08036830154001206e19000800884a390000b08066080002b08007c3063bb5000a085c22b0002d0802a0808ddf000bdc801408007f70be23480460574c8004e07d2440012080080f00c678802408fc40001801f410002c0821d5b0000988046029e2c00960800251015300803808097b7000a90800c08000d304e278803a080122b0cbf4c801e08000ad02a888802a080006d08000bfad073d00302901fc002401b4bc0036ad78a0001a0861bc00040808fd500285c801e695bf8001808005810dcf988084039510006c8d8d78009c08013d9342d208326080259d0a8f4c83be08006fb08b188809e0809041000c1c80040804813000a44809e03bb4800b20800305017ebc809e975008000a08033f100069c801e08003970209e8800c080048104317080120801a7b01aed4802c9279f40012,
  0x2dbd180024090d6dd000030800e8fd26c00363885f8005a08023f3004a2c806404b27c00aa0800a1308fcd8804614f5a4006c0801565001af48012023fd0000e0806b95006134807e08000e301b06880a0400938008401c6b0001e0801a05013e8480a21441b0001e0800a7b012474801a1a8b4000540800185af1768800c08006cd0ed70080a00822d090000c0816e0827d4b000474803e530918004e0806839000f8c86c40513fc004e0714a80018080f499000108803608200390001bc800e52f730000c3bd938000a08144670001748092864520003008001eb0180408010080096b27dce0803211120c002226560800600800ec30299b880182889180042080f83500033c802c080575f00028c801608000fb053e80805a082baf300029480800640f40084a91c6c003a08148af000930801e0802c8100a92c80b088ba54027c080062b0046dc8246,
  0x8006a3847590800e1020a400a82787c4005208008f5002100803001a5e0021e685c4c00f60801159001b28800404da9000241ce258003806656800241eb59000580800fb31c53c0801e08043af00800480180813fed001e84805608014bd379058806a056a0c00180800cf1042e9480240816f9d0000fc81a4080f00100039c83020801279187eb0826808068ef0120c0806808001fd01be50800408127850001988002076534003c092c0c100001480640e5a4c000e17c068004c080013d080f70806608552401ec73d364003609ea6000561000011080008b702785001808004d500682c805a6596b00022176a54001408088fd000304800a3568b000202049100010080c6dd000a50802607b964008408008590207748078080fe030003d4800a8ad06800120800a7f018c0c800e0ebfd8006c1e2f8000ae4daf04018603620804f0,
  0x80005932940080260776bc00100800a31006aec802a0a6a4000fe0867740012080f2ed00016080420811539002444800a33be3801b008055b7001068802c0808735002bf080fa0812fa3000444803c0801d691c770c86e6043f58000c08079cd00ec8080100800dd33c34e0803c0803b3903cd688024080006d08001d30ee92100060dd694000208020890059f0801c049bd8002c519100001c080024b71f2f8806e080535d0012bc803c0853263000224801c08006230f8f3480081678540042081188d0001e880280806c59003828802c08007d3431000804c08002a500e9b8812c689b5000180800053080006504566140380af3100018084d8330002c0803cc1d18800062dfea40058080036d042ce4802008000a708000e94fc89500b404d204004c025ecc00de080b43d000810812808001c1043fc083a20801093001624805a04a66800520800095080042701d39500489758940020b14444001202c5f00010,
  0x4fcfe0001e08002a100684c84dc08003d10079fc80300a53f4001c0800d2d001a7c80440c631c000a080038b10ada8801e0ef10c002004c61c001c08e1ed700006c80600800277169c7480604cb8dc001e08072cd002418800208003a10eb5a4806c0800dd313363480b80804bf700900c801e0800139319e008074080002f08003770ab56900f412c75000380dcb400112080004703920480960378300062c440d4003c6b38c40042143dd0000c08002658124c8812c085533f00014080343ab798000c8f154000740d374803de0847e6d00008c81ce0800fe9258080801c474078002c074c500036080da5f00047c80040c19740006083167900009080483a8ea0003c080ae05000ac8803608009ad00660c8014080aee90073ac80040801c550e8bb4807835393400b4387e6400360800ce30fa908802608100510009748040080030107665c8006081ffab0004b08018,
  0x12a6440096a7152800c20802e25082cfc80be61675801440800029080003b0f76e1040408e428f000028816c021b40003c3a2558002615655c001208059b300a7f8800c2ce7c000100807c9300fba0805c0800b6f014e8880641156200002b54d2c000604a870001608161b30029048012080548f0054c080a4273cc800a00e6fb80104080ba610019d080584db20001c208020c5049c8c80c2123f08000615c6c4002a0cb4880016081124f002574813208000ef080013d02956901ce0802fdd00d37481a0080094f1a9414809c0a2b74006c86f62c007008007db0257dc80ce082b3070000a080700570c00044108808001808008a5090328803a08008bd03666c80420c0690003e080110b0675ac8022080b249001350805673bacc003a08107f9000e7080c208164e70003ec81ba140838008c0817ae90003a080b410a1e8004008402c5000048800c,
  0x81adf5001c8c80380bc6440006037280003c4b6428005408011150020e0807e087e24000a0800a3d15f63080a20800233006564801a08000a708001b701ca1900480800f950db178836a42c83400540809e2d00ec348018080386f00084c801242d308000c0809b51004f20801a08045530007f4801e2e4170004608000b30a644c803e080015b063a8880e43d5b20010008045e301ede080ae15aac400328e45a001500800aed00b240804e08175a30023d48304080074f179874801a0800371008ea88004950ca0003602205c023c06d1b4010ea9c5e0000a080a39f0008ac80a2408948006608008230cd5248068080058100b90c800c08062d5021df4802208015c500675080184201e0008c04aba80010080103d1a3dd8804208072d90004ec81b208023290683c0805a088fa73000094801208000f11661f8800a080620900af74801201e87000120b621400960304e00006,
  0x8206470001748054080d7db0007a480de08e91f70000308086080067f0028fc806008005d5025acc816208005110158c08010080013308001cd151fe1001204e7ec00960800c91025b30817019a2d00102a26f7c0048080013d15fbe4807604a070000c9a666800080801085004aa8803c20dfd0000c080007f08006d3021b39000c0806efb01a120803a08774400a8080025148c15c804208032b3024408827c170160033c080041906dab8806e03bc6c002408023e3093dc480040cc1d4002c022ea400641688f4000c02e2b4003c7d288402f42ba03400261094480060080028300ec08805a080332b01352c804e0815ba5000268801e069d4c00640807e9d0002c4803232c56000c64c025c001c0801ad70e580c80720803c71009af88008063cb8001e0c10fc0036043d800030084528d00016080169f905401ca8f0d200238700cb0017a,
  0x1f0e001b20809b95005d1c81c20800bdd01c73880220800407011c94802a085a2270001e081e22f5d2c00c404fa040002a660d000280b70c0003e0800907003ea4801c161ebc00507d684c0004080010d20343c801a0801f0f03fbb080fa08092830001a4816817febc023008006a103131c800a0800f31002f58800c5213a0000208116db0049b4806c080161300259c8010080009d18b2148078225dd4003205c770013206107c001e080013d0152f0802808012290605a081326a50cc00262da9f000be0800c4113bf0c811c1c1194016e0800283011660801608023d50071ac8008081bd9300086c80460989e800f05ea29803e40827fc5000390801e04eeac00c84d9b04002e774a98001e0803571000dd4804a082c8ab0000988018029a9800de0afb7c002a0862503000038807e41c20400b805febc015e024410002e,
  0x803419000a70843e082f8930001048030081882700009480160802ac50028c8807208046cf0119dc800608065390007f880140800265068bf0804e08016bd001cdc806a080001308000470ea481004209513c005406f68401ee0801f9902c2588028080003505d2e8800c080044f84bd90805a0800133569f648032080008901ae788016080397d0007d4807a133e08002208010f300ed5480600934d4001a34de60000c08006df00fbc88076084b52900003c824805a1c4010808c6b2f00001c837e08023a700b8008076093ec8b00003c802642b9f800660e04d400641bf7ec000c48b2a40002082536300111880760fe244003c0800bb90018fc80120800089080033d0843f1000e29602c007e08029d500809880180814e430006e8804005f5f8001e080050b04f4048020041564006c0831ac036c08084f70084f4802e080001d3c8340802a0961c3900000c801e4ec5100060080676f0151b080420800b1b109af48006,
  0x8003a10064e080380816f13001870802e0a2bac002a080064d04a7c080bc2069f8000a0800425006c848080314e54000a080003b0cb460813a09089c006c653dbc04240800241046974804412fc34004008047ed0430ec801a08030bf00365080340800209080035b01e529007808003050c2448800e0800c610a2fec803c1556d4000a82b5100024080009701ef7880b4080244d013ce08392080c3710003f4801202c0f8006a08001f3044d84801e08000bf014d1880aa080089b003cd4800a0800a1f00222080020809d9f00a76c803c0801e8f10705c801c7c37340024080211300804c803605fc2800240810693000210800e070a3c00784933fc0046261348007a082ecc900017c81060a6ae802b81f42680054080040f6c3000806e080364d0007fc803c02b4a4002a6f4d78002202a3540024081c6c0024bc118c00080fad740066082e72300039880cc,
  0x10c3bc007e025008000c1ed1700020080d67b00043080280801c2d000ae08012020a5400200801c3d00415c805893dcd400381750b400422258180012080015d08001910485150006809f4800700803bc3022f3880141eabe0001e081c7c0046080028d010338807201ffec006c092d54015249e8c8041a17abec00040800335137994805067ac2c000445a62c002a035700017608063170018d4801e08046450009088010080442900b1a88078080089f0136c8803c04dfd000863236cc00943b53140078080009501b7a481400793dc00060884f59000020801e05618c005e0807c070022c8802a7ec5dc001a08225e5000be0812a08004a30aeb7c81c2080a42300bb9880ce0b158400180800bb90036448016035f7000182e75e0008c08023d5001148800a08002f902d864810e080085f4262e8819a1c6e2c0022,
  0x1ed8c0206081e7150005d880e4080074b47c4d083ca05eca4000c8c649c00561189780034345210002c08048e5005c98807c080240502028080720704c4007e081de0020008000650416e0803c08018eb23750880120ce13400060800ae70028d8801e0800fad00167c802808002a50a2ad48008322fc400a2080eee100027880a00815c31000138808601d4bc002e0801b250015308054082a1c9000c188018080032b02b248814a4683fc010e0803ebf0031088020080254f0d5218802208008a5001d7c803208003df0bd70080060802ddf0017e4800408003ad01167c803e0800ad90320f080163eb4f405ba08017b30015d08078080026523e9a0804807d2d0003c0f4ad8000c07bc4000a05da080003008005ad0097e0805c080c1190010e8801009d338002010ca480064080016f080036d021841001e0806fd7014b2c8170161edc00900804603000364808a08069d300d25080d6,
  0x8014b701270c825208082cf009d6081080800f5900649080100800de551a6b0807e1a20ec007e083a5b3000258802a08007c90d7a2480d4080316701e584802208005fb0b2968800c0ca2600126055464017c3303bc020e08001f33e0940805408056830104888060080001d14c328800e03cbbc002e080103d006ae08018175b300008386920005808003df00b31080020800b2d35d8b48060082c6c50001c4800a08024410041e8801a080282102b8dc854a0808663000e70801808034630010208006082741500084c802c021c4c003a971508000808002230080d880363f088c00160808bdb0087608074094ad5100002880340808d79000b10815011b290016209579c0014080051719504c801c080017b2c4d2c822a08014990057888022094fec006e12b27800061128f400429af9e8000a1e954c0008080103f0020cc800617b868001008001cf01c188804408005b33cb89080a6,
  0x80041b0202d4800c080013d041a848038080050b004844802808006d929403c805c08004b10050248006080078b00cd6080040800f0700670880605619d8007808016d9005fb88024478020005a11ca3c000e0805d4701b1d08034080021d10ed98800c0801d9f05b4d080600e95b0000204d47c000a08000e50c95b88012036534009208012af1121b080362f95ac002430c91400060802419021110807c0800e5d0037988018bda78800e608585f500007481cc1055c40216080795700baa8805611ed54056e08011c300e6d08006085b0b500006c801808085b7004e3c800e080568900f5f880486d3d380018a2ddd800400aa8f8004e080014b00d32c802a0808c1d005d78802a0294cc003612cc7800201d45480004080348102d12080080800edb001330807e143aec009c030a6c000a142b1800500caf180024d4aee0005e6a4a0c0050,
  0x1ca1c00020b6e18001808999110000888064080011b016950809608300a3000054803c01ddfc0014080413b030274800a0801a510570f080060802f4b08e56c80840876361000114854c03b21402720e80400022dba9a4000ed86d600034080417b0050b880540800617007770800c127b18000c033f60007a08000f10fadec80460f58e00026080275f00ff5c802408000d3782984807808009250055e4800c035674002a0805491009bb0801607fe0c003c4b081c0030080045503d1dc801a1fc7080018554c48005a0802e93000b9c81ae08006651895b8805c0dcd8001e00800097080048b03fc4104b608002cf32477c804622fc68001e08024a108271c8048b76d2c00d802312400840800347883fec804840ad0c001a82ce80001e09ecec001608002f561d5c8800e169ce40054559424000408004bd038ed4808415a1dc00e4,
  0x8098fb0015a883d808000bf080016f027a69005008046a9000ce880102060b80038080872f0001e880780801ec70014988022080185500489c8032404e10000a0f03240014a393540060080022d55169c801c08022850028ec806c03d4dc00360808759013098807808efc9b00001880081e34880034081a6d7000cf08078050e80004ea9f53c0140080078b01d77480dc23d68400c8812e9c007e0800c11018460808e08257690000b480e01e3f04013c0754a4020c4ed4fc024408001df008ab481460800d2b0087a08004082e7b30001088008080abbb000328802e206784000c09cc84003c080059f0247d480140804fbb003df4803a08001b7077d00810a0836fef000044812c0801ec503fd1c80060800a39003d188084080518f00158080460801c27077db4806e077c78015c081324100032080fa6c2eec0048080090701a51480320800d0100e6f88024080443f015230800a13b1140078,
  0x80549d0083e880120800119600054800e125f08007201e57400600878637000074821a08067510101708200083c4190000b08028082274b0004808060415140000215e644001ec15080001c40a808004e080553d000da480cc0572ac00380739f402d009f0f40252080035b01d4e0803008000472f9e0080720c0e0c007c080640900971480020806d0d002da080280805d3d0293108018080bde3000c60800607d424002c0800dd306772c80600800557036664808e0800a85063ea0804402cb7800be1fd9ac0018080551b00c0fc806c050e8c001208018fd022650816808000ad893460812008003010589e080240427c801026c210c00ce080044f0196d8800408074fb00021080440457b8001806ad18000a0800871063edc80bc0ce2c402100802f57000b5481f24a17880028080138101753880060803a1305f5d4803007472400f2152fd80040,
  0x1a4f000c0471ab000300f9150006206042400280a86d9b00000c81d00aedf401020210980030301e3800181a22680034b18700004a0803f3700361c80040283ec001e08021730833e8811a419f04009005a3b40104025bc4033471c57400204bbb1c001c08276bf0000e4800601d52000080b90b000a008000df080010f3494d100083987800090080920002208002e7017dfc801a304a48006a1c9134001208002ab0080d0801a08002410800373007835000ad1bf6800420800da3044a8480ae0827571000198808a0834a6500006c81220802c39009e90822c0801727109608803c12e520006808001af0800259023ab10198080010f08002b303e9e1021408004fd0f5a488050bb3f18000a0a2b4c009608008ef2e22e88026219904005815759c0122088170100006880520801c7300bacc8008080010d09fc4c801e03c3080040,
  0x25640c0070026c34004a0801279275140800c089145d00011880220803f59000cfc802417a444002c08002dd0182bc808a083e36f0000708010080139f001470826c080106901bdd8808208029e909e67c8086d88c38006a0800dd3001764800208000f103575080040803ec5001d2880560818f6b0000dc81f8080d99f002d7c80060807bfd000820806408071cb0003488050080079f0e468881a41d7b30003008101f9001370800a082ac7d0000cc809c04e32400360801bd1002c2880540809b1d000f9080140828d8d00080880340800a7f011e208006a1007c002a0802bcd051e408012080017509e73c8008080351d000a54806a080b70500076880e4c1839000020800c1101e7c481321ae5c8026a1eb5b400fcd53a7c005e199800001abb879400540800827001e348028080c06500267c804e08009c7001788800808012311e6fb8806402346000180c11d0004208029ab000c6c80f2080024100d9e8801c,
  0x80226700278c80586f07bc01b8544a2c001c08048f700c24c80180802d6503b8748012995fa000440bd6c80048082e84f0000e8801c5ecef0001e080009d08000fb37fe9d003608043c70008b880320f8edc001051983400680a5524009401de740350080e1f70007e482b24913f80004100001f0937e080368aa9ec003c080071f00c21c803208096d10002188064080496d002c708020080655300cdf0831e080089f003364801608000e992bb48800e03a76c004608079c9001440801803c7b000064b258c002402ce5c000e0610a000300800a930370c08010080028d0142e08042493494000608002a18c3d9080120678fc00320ba7180060080259f0d7038806a080277301f3ec80261c8668005e09314400b60800053061600801c080102b44a438803008001e70f106880de04865401b60803ffd0003c0813e0801feb00153c820a7e2250003e,
  0x6dd80000c0800aed0136d88030080491f004588802a083b13500005c808a32ee2000ca0c3bdc000254f638005a080009502333c8046080042508008210035b90300042618025e7bdb9c007808003f100e94c81860800abd0019b0802a10000a7103d94800ed54ca0002408003593145e880788937f8000cd9295000609f3550007e0803a8700097c80a00a3ec3300000c81c22c0af0001408001b703f8088030081a18003c05cf50004e08003e501372c8030080042d02306c802a08001a3080029504d08100040800a3d0c1c388026bdf03400d001b6fc0050a8cd84004601ffe0002c0beec8000a08003590052d4807808000c701e96c800608001391676288020080cfd1001f5880461f90a400020a9eae700000880241c106000c60800c9521a2c480540802afb0041bc801c020ea401e8080110b01f99481f84dc0bc00de086523d000088803ac38454005c,
  0x80df670040cc802a08a38e3000050802808006d9027d808048080113913cfb08020042c1000060800c77002b84805807cee4007a08001eb247c00800c080904f010a3880580803199042798803647e554003c08026f502661c805007c86400240802a0100125c803c08009f700422c80ea872b60022c0801c270064c8805a08002e7080043f00792d010208008a500345083725c7c5400300800eb700cfcc803208013ff013a48823a145b640010080011b06c4a48032772730000608000e31ba3b4804e080163301b7a8805413c4e0005808001fd0089d0801808133330000c0800808008f90180d08016080118d014784808c98462c00f6080010d065e0083520e469c003608137a10018f08030080062308e9b08060094bea900003080e001de1000e289399401400805b7902c0d4816008005bf08a0848012081888003808173a7000928817208001fd088fd4808a9f6d80003e73753c000602b138003c,
  0x89d97f000018802c08009a304d780804201c2bc002a0802e3f03cc58801ccf7e30003878f10000040802851033df88048080006105854880120800527005364802a094c50003e08043af00bda4803a0ab9000080084d20300020082c808001a300e79082460802395001f5c800201d7a0008a4aaae4026801c19401100803d1f00643c80b208005a713c5a8800e0805fbd00307480a80800029080010d0b95b5000a080061100ecb8802c99616000400801697102c60804a4e560c002a080295d02d038800a08026650057b4800808939bb00001c80580800463036894800c08085a5009714807e085e355000030804804fec0001433add8006c0800883008b4080a20541dc003097222c003408003f1004d94804805e014005c080f9250003bc80540853d6100002c80ac08001df4e0da4804a080586d000638826208016f9001014841a080004fcc79208036080013d06fb3481d003ae7c002a07888000ae,
  0x8001af01129c800401d784001e1e9c0000ec080244112a408805a0dd2fc00160800035055c38800c01e090003c1cf60800f8074ae8001e7db00c008e176490005408003d700aab8829408011d700d1a080cc08006a3044928840e4ef96c006c0829fab0000848006080035f00580880ea0817f4b000b64802c11530c000c08009d900bb6480280a82ac00540808335015bc480181577f4007a08077cf01a4f8801e01c2440006080102102e220804ea0a534001e0749680054081a1d30002608006081e9110000ac802454fa0c003024fc1c004e0802c77014230804644fafc00140beab400220801a8902092883d42eebb002eeaee4ec0190035cf40036b8e1f8008c025db00052080088313034480260801d9f0009808004356598000c08001eb010920801208009770bcf1c800214be38006a20ce5c00c6,
  0x39058007c4b96300062084807d000364807e8b8890026e080406705c72480200c60040006080080f0190d8800c059470006408001bb08003d103121900440844fd1000380800608013ed001a6c804209d210003c0f6658000423d3f000d8020940013e33b604008c182a14017e080013d098c10808c0327f8002a0807cd50006d4800a086f43900003080440804e85014488802a180001148d9cc803a081060008c0800cb31ebc48808466d6c00006665194000a0800943106c2080683aaa500016037b6c009280930000220806155002424804e0800a6f5c27a083a80801a2d047eb0804a08029a70728cc80120800b89008e5880340801bc5000e7082364f175c026e2da938002c0eae900004761118000c084990000ea118fc001c08000a708003fd01e1ed003204163800ba47a99400060807c9300071880604fdff8005a,
  0x23297c000a080039700c378807808017f3002aa8802005db6800b2068b14002a07f50000260842c8f000064801812989c0004080003bb5a27480c05b296c00f20e8a4800dc080010d080020b066d21037a0800bb700778c80d8080130d000e8480ca08016750191b88012080811900ff0c821249c3600070080001708000290c4e01001e12797400180953f4001a08003ad020da080341fd4d8001a0851a5b00002c81320997b090000208012080166f00208c801c0805597001c5c80320800cb500bc208052a13d54002410038c000e4fe5f800120831e410001548030080e43b00025c80c0080319f007c9c803a0800ae51816208194280a4801180850bc9000048827c022410037aaa1ea4002808a9f13000024805406e2a400c009af8c00060801763275178800c08024190f774080021232a40028085bb37000234800e4f68500018582ee0004e026ffc001e,
  0x89472100002c80460800d8b0019e082a8230b100006173e6400520c98a00056045f14000a08005fb50b020804808008f96b0fd0800208004fd0048ec806a0862e51000048802c6d05e00070080001d313d40804401d2a80198082c58025c080102b003150817c0803c290042c8801c0e676000da08b92f700001480945796fc002a080003506b6708008464c2000422a941c002e08004d52dbb80808c100004908000b50763190034080d2e300270080261c8644005e08000a30800133237ac90018088e1800680808eaf00a3b8804c0ceca0000e080207d0061cc803c08000b3015dac80700807861005ae4802c031f3c002a08001370a8ac081ec63a3b803180a2a57f000008844812559800080800a6f6a5e088042080033b03ad448012c8c810006c08192d30001b88028029298004808c53e30000188012084b50900003c80120d09b000180800053080009707e6c10048556fb0001a,
  0x144148002e08004c10171b486440800d79003004801008000b3032c64801eb727d800060801025094ee4802008017b31abb4480b203bf88000e5e3bf4001c088c7f700006c800608003c702b608804a0800fef2710048024080357d0080bc800a080cf9d00109882fc0800923048b308064028f080074081263b000160807e09c754001c08118b500393c800208015491e7a7880940800f4d0a7dc0807814f6d0000c3eb9380014534e30000a0804e1700b37c801a0580e8000c08f27b3000010801e54025c012a0800035275e2080d20800fb30f9dbc81746e33c400aa054bc000fc08005d500ab08807c15657003da3818fc002808d00f3000054803608003cb0f036080680a2fb1d00001080b2080185500a26c80e60800edb363da08034096498000c6deea0000e0800101080016f2b31ed007e63e7980010121f380008080368b03be888024a7f9f000b8146460001a,
  0x8009ef01e56080a8080006b080015b217bd1023208001af01f8fc801a0887f43000028807008003df004758830204c5ec02e051bfdc007a1041e0001e0813d0b0001048036b427080018104138003c0803dbb000a708010023df000140ec378001c08020ef0012908006080b7550066fc800297838000a013c2c000a80300300018081a759000240800609d9bd500000c801a02ae800100080011901d880810e0800e1d096b0481b204120000100ff9600066097790700000c8008080146f1fb74c80700de21c01dca7233400960802ba90016c08048a58cf0005e080422900b094807e08008210a5f78802008131150004b880340806d4f0026d080780827b6f000de0804408024d9039898808408062d50004f08154080611300d7e880140a3d00004202536400163789f000740815163000268800a0a793a100000c803808007bb0463e48046076a58004e080c8f900045c801a,
  0x80d32b00300080369b448c0002082c0f9000550801c06142800060803feb003564808c08002cf0082348010080024b00b8ec800c0800727004014804e08018ad030de0805408085db000858801a3b340400280842c4003c080018d0194c480140800449020c9c801e0805abb0006b8801e0800305054bb4803408000d3087a4480800802cb30016e480be0818a4f001158801208003f102846480920800b8905fbf080720844bd50000a48016066120006e0801b370011bc80302469c400340399cc0008080032901f664863a080062b004848802a1a730c00440289fc005208002e3080039701d3e900721444ec00c808003c701414480bed924f800e00803e5701b7e8802eb0ea04003818acfc0006080058f9aaa108018142880002208001b70083dc800c0830f1300021c8018188fac0006082b06d000078800201d2b400ac082d72d000714804208000d305e21880300800e2f0078488006080160f0626dc815e,
  0x8000e309f63c8078080555b002cc4822824f27c00420802ccb003c30809808088f3007d008016080048bca770c803e080023b47f438801008128a500070880b602dbbc02320762a800ec1b0cb000545c7b08001c05157000600800fd9324b10805a0804e85019134808c031954028208013570150e080340800ed50046f8800843bd18002201caf40056080336b000b6880360800647003efc801801a51c004c2e74cc017c0d867c00b808000ad08000df01641d008c41e4bc001808018850025dc80101000419053b14805a882f00000e0800493b154bc80660801723001948801c080036d00d86080660800bb9001e84800e080b43d001618805a080034703928c806a1a5e30001e08008db8e188c8024024d74006c0801d6900248480c86c431c0016080253d0667388078034e18013406fd0000b408003cb02c438845a092bd402e4033e6c003a080035f02cf888054,
  0xafc65000020802a6b00164c807cb4fef4000e08592f1000058800a04e6e400780817eff0000fc809e080a079004178801e2f5d8c003463ef6400240ab7f3b00000c804211d228007408030c70560e08090080033d5bd3c0801208c494000c08a93bb00005c80244cf8ec00760800347008130809c08001e7080021d00a96900680827275000958852e15cf4c00060263e000780800097080033b046cd101f22a874c006605d5c0007c0800a85004ba8804e080018d018534802a4a875800423ac9ec003e080d55f000148804c083109d0002408060dc5180000e08013bb1c5724800c080011500d5d4804806a4a4001c23fdfc00120808df50004208018207b1000aa7109840034080fceb0006e4800609c3d8005408001c9024b4080180803f0d054810802a24282c00185ccba40006080694900c300806e02aecc001c08010fd001344808608003130093208076,
  0x536ec000040801e4f00b5388068080a5e3004b98802e48fa74004205f6b80032080006108002771b36f50112080224b09660083140802be700797882be03611c02e012b40c00081d3bf400241dd4e4003a084e721000090803808afe8f000020806a139efc006813cb7c000a0a87f800320d9234000403c60c001e080520901050080440804bd900ac5880040803e7701ad3080429dbe1c002a08004250e5338805a08005d100801c802a08032b700a590802c5ea40800180eb47803fa02ddd4002a08011272232c08026080025900733c8012080016f080024b075e3100220800509005ea480260802a4f0058c0803c08020fb002198803608059ed02e30c800406cf3c000e98a56801e620ff240196080cbe9000fc0804a08005ad1b1dd48016198c00000c3de1f8001e0800cc70145ec80600802e7f000fe4805408400e100009c83181b3b1c00f03b0a3c0012,
  0x80032b0097b08042080137b2cc0dc8020080def50003ac803a3d7cb800de0ec52c002605369000280800095047e8080c21a7b8c01e00462c40106080004708000b33db0910132206bec004a08000d308001cd0345c9003642c044001802c5e4000c8327a4009408003df01260c80240e0ebc000e080215f0fdda8803a08000fbc40c5c804a08005b318fa9080540813faf001da8804608005e705b29c80420800f170022c8809c08000490800107068101007802b4d0003e080034700c26c808808020ab000c0c82122209600016054eac00800a73d4010008105bb000624800e02817800480801ca303513881980800d6903e7e882e61893cc00b4080044500d9bc802c080152500ea64800408373a900018c80a208008830124808158080340f000790802e080051752fddc803c0800edb02225480140801cb7013d44801c08019b1001524802009c25c00d608001370392d080267a89ac00100795b40002,
  0x800d2115295480dc286b0c03fe080a1e30042708058080142f024f008056080094dbb159c8028082c18900036c8018080864100069c805011fda4004eb7e4b8001c07ede0007805c5b0001a4b15dc00dc0802ccf004fa480080200240030bc79ec008a524200013621927c006e152c18006a83efd403620805c8700032080160803d0d018b9480141e829c002e024330000c0802f2908f6888008080e83d000148802888cf380074080007f08003770375110022026e5c00320d2ab8004206751c01180803bff005724807408056f3001cfc8090375e44029208005170034c880260800923202eac8034081087300042c803055f44c0054863b1400320800edb653cf88024080207d081ce080840805a130093b8800a0805f57007f14803cd7dd5c003e08029a703073080360800b6f053b8480a618e118043408015370462d0805a02a1840016,
  0x800727003bb080780cae400018099a98f00001080e208068ed00585c8048080353b00dc2c823c1f6bec01c008000b308005cf01e81d00020800a8b0028408030ad10e0002e2dcf9c00140805585010bac80160837fdf0000f0803c1443a8002c08018c70199a0802403dc4800040803ec905bf5080366c525c000e0803605000608807608017950408e480a4080020903530c80a008028d500339c803208008e902c45081a8080096b00192083020809d9700019480400a83e4004e080094f0972c080c820d7d00082080f1ed0001a4806208003f50eb6a882b208010f3015f64804c08019450069cc804e080f70f0012f0802a080328d03d524806808683db00011c80220800b51004878803c0c177000140800bfb010438806649ad8c0028080065b016d34803802fbfc004822ae1c00420b1b68007e080098900443c803023176c01f60b0160018c08001b1023208808a08b9e6300002480549034ec0014,
  0xd683ac00340803871000f54801a0800ad9a3be48801c080922f00075080060801ab100b4e480382d0e9c001257dc90006608001c94d61c48012080006511b720800608014cb0bcb54805438eb5c006a1f5a98006210394c0060081d63f00020c8036551f78000a09b6c400120d13d00014d5de28000419f0800050055ba0007e05e664040e08093b50092f885dc080dc85000bb0800a03bf64007808006d914331c80423f2c2800180398e8001808110d7001038803c08000c12937f0802a080890900d224801a0800c250014c8804608006cd680b8c801e08197b10001e0800808005fb0052f08016080ecc900210c805c08006bb03626c8010080007f080015d026545000e59bd90000c0b68b800042d6690000e080164f1f027c80520346b00030080062f1185908020482bd0001cd136b80206053c8c00f40a7acc025832619c0092,
  0x804f750022cc80540b821c002a08153550028c0807e0800fa7048d3c801808048b9010ec4800a3cdf80002c075b3800ae06632c0012052af80076d337ac001e0802fdd001c8080780803bad01521080020819c3d00178480184b211c001e08068450069208024089b480004080b4dd0009f080120814c2d00098480300803f410308f480e6080017f009880800c0802681008e48803408003978f8500804e080096b1f290c803813129c002a080016700d66080b808fc9e9000030817013eb5004da819cd4000a08016d3009eb880b4281b20000608053450022ec803608006830ab7c88050080138b20e438804206539c001208001a5080023907ea6100f007d68000acd268880062dc50940042080011b01eee08094027ac8005c080098543b4008022080280d011604810e04dd60004204998c001a02b7c8014207a244024c20216405820bf5680002,
  0x800cbb03bc588042080a5d300e5bc808c,
]

theorem S0 : RSFrame.seg 52999671000000 52999671998512 0x410400000110500114410114104414414510014514104114510504510404154144145004545144400145554055505545051154505155015114555541144555555555555555155155555145545515555555555555154545155555155555145545555515145551155555555555545555555155555555555555555555545555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999670991808 0x0 D0 7647 = true := by decide +kernel

theorem F : RSFrame.finOK 52999671000000 52999672000000 52999671998512 0x410400000110500114410114104414414510014514104114510504510404154144145004545144400145554055505545051154505155015114555541144555555555555555155155555145545515555555555555154545155555155555145545555515145551155555555555545555555155555555555555555555545555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999671 * 1000000 ≤ n → n < 52999672 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999671000000 52999670991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999671 <= b) (hhi : b < 52999672) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999671 52999672 RSData.cov b hb hlo hhi
