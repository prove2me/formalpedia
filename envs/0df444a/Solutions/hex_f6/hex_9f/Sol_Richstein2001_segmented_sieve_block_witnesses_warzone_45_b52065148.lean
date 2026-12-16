-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065148
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:32:40.659388+00:00
-- url     : https://prove2.me/submissions/998a91ce-5ca6-4728-ab4a-62d0fa218907

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065148. Every even n in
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
  0xd303cc000604e4f0003a0803ae50017dc806002226c000208014cb002dc8801c0801ead0087c0804a2fa5cc001e080015b029e108012291f1c00dc299ab400140818625000e24801c614e2c000c080a03300164480120803b81019008800608043ed01686c808a04015800ce080438b002534836a080051127e3288218043b6803721e60a4000c67279c003a080afd5000528800206d46c0034067a04001e0800907007ce080241000013aefc18805c081497b0030e08016080dd530049ec803c60b0340036080100f1c26f0802a08005cb022c2c800208041f3000538800a6ca74c001e081eebd0000a88026080271900332c801e08014b7000be0808e0802197005f7c801a78f890004008002e747ac30800c114c78006c0803e2301d5e080445aad4800b8c16ea8001a03ada4003a032880002a06ea3c0026081b09d0004a0805e081a1b900033c9616,
  0xb6a4401300801039076e84810e08003d70045788018053bc80018091056d0000188020080042500fe7880181264d800400c10080032288d34000c0801e2f0b7c5c8042080492b01691880b806bd48001401f24002a6dbd0f4010008129e5000114800208006fb004ab0802a0819b0d00052c80b208010a50109c8806808002cf0061d881320803f79017aac804e10e59800480800f6704d0a880ca03a014006c2b8e64002a051138003c0800c730b08e080060800b5d007a4c801e08000a303ca988164082393b00047080dc0820a89001128806c04338000440563d80022080036d01833c806c063a14003827802c001ec08cb000060820f0b0007b480b2081a20d0000c0801202010c006802326400642186c4045c080363100173482781733fc001608007090073b0801a080017f0b8934804e04dae0004808006ad130790802a080052907b1f48060,
  0x804ce1002054803a0800e59078768801a08090730065fc80281bd77c0048705e04000c0800b9b38abc480061324b0002a0800e274953548002043778002825a80800620813b2500076c80e403917c0156023ff0019804336000f04f31800078080ded700017081ce87f9c4004828c21c018c034f9c000c080310300724c802a0702a000460803cc700357c806c08006112c5ca4803c08030d7002c4c806c0f85a400181e3fb4003c080035f0091a480660800853ab2148806c0800fbb0313e080840803cd1000b5880120ee8e400b4023ff400060800a75001d40801e080027700d26c8032097e99d00002080a2080058f4fc5f4809a0808f1d007c0882ea0212b4006408101ab001464806808012b9122e7c80102557ec005a08058ab02f508800e080abc1001354811208000df0e8998800613a60400860305f000360813b1100340480c402733c023c,
  0x8426bb00004480060c715000280800ae73a7dc0804808011830041d0802a5be0e4001a0800199202a388012082a90b000c7c8004081454900084c8014052acc00240e8214001e080904f0091d080540800b470029d8802e26ce2c010ac0e4e8007c0708c0003c7c94e8058408495cd0001408012ac4974015a08171e5002b388024080003b1748a081ec0805e1b0159a880080d25c8002203a734002408183250005648026080044501a960807e080f42b0005e480121f9040001c08007eb00697880200803f0d0043d88010080139100a69880380800287080033b00ee890028708c180042080015d08163c8014545f24000c01a1ac00481800035082a6c805a278aa0006c0dab58007ec46e5c01a8080397900069c81be080109d1c2d4080ea08034c9004ec48076080001708003cb0a500101c208005b32ad62c81b009267b700000c8002080049d01fb988102083ce2100057480a0080df87000354805c,
  0x906dbf0000308002080e4490051ec80540828c9f00013480280a45bc005c080077900346c808408012c100bef4801c063eac00020802a73066ef8802808068c500ba7880380802ccf07d1e8800c01a90000300df760006008026dd003fe081bc0805b250003c881060be80c01e205cc7800baa048ac02e0080d0810003cc80420709e000840803b5f000ee8805ac8685c00960800c2f92ef98803c0800f29141d8080e60800cfb008f4480160620b800382438f8001808431ad00003880100803bad00070880aa080585d00dc3c801c0800ad900f63c802c08003c700efbc80821cb7200042081c2170000e4805c080c4bb0003d4800c0759d40082080b5fd000d0880420809527009d1480ec0b23b4005e08012af0084f0803c0800e950020b88092c192ac004208019a90048d08070080012500ee508326080357108614c806a08004cf005010815211bab401f608000e917cf40803005c8e001e2,
  0x456370002201ec3c00960804e3d000c60801e080539f008c1c81b2080044308004bd00850100641c3b18023483eef0045804082000c408023290287588008026ac80034a588e000260e599c000c8a2f8c001e08003f500a2808040080006708004cd05ac01003c08020c502c118809e07affc003c0800b1b02710c8028040284012e080a8fd0019e8801c0858319000030804e080035f58bbdc80800814765000e2c802e4c2948000601c6ec00022f9078001604fadc000e08051a30018a0806008000a7a35fa080460d9af403c0054cfc04e00805341009d5c801416fc84004c0a0f7f500000c80380800d8700179c8006080063d0220d8800408018b3000bd0802c08032770007b8802a080037103daa4801208000e9335800802804b5700018080020b10098080020c6cdd50000048082080f8ff0057d880240800acf011a30811c080018d01a91880060800a99005744804e09fed6d0000108040,
  0x80048b3ea95c810e08001b70ebde0800409e52af0000188452092ee4001c3474cc001e08000b308003a102394100120a206c001e01cf20005a05f58c008c27784c001e033ab80004080f2230005d080861309e4000a08000c50d77f080060f3fcc000e0800dc9015808802206f20400b40501e400145bc0b400100800a1f1806e481dc0c17bc032e08055b1003600815890a13002b20833fa100050c801003c0cc001402756c0028820c74000608026f5000ee8809606eebc000e080006b2fb400801e2205a4002803f84c00de080b5ed000ac8802c061ae00058095e47100003080420866bbf0001bc80ae0802d65001290803e13afd40072359b30001e08004c17b34248010035f7c001808008bf05f46c8002abbc60006408096fd008778809ea3dc540028aad59400060806ff70019808006064adc0032,
  0x30a1000285ab4c00018080144d01a91080783de2a0000c0818e9b0000d88024080113900bf40805a07128c023a0801993009b28837a08027770007948070579f240020087f70f0000ac8012080078b02186080120800773001f04801c04104c008c0801d710261dc801032235c000e093ed670000108046042474006e080004f080032903ffb90010080009d08005c901d7a9002608050530022fc80880807f61002ebc8036033ba002c608048b900c9448016080038f440ad8802608037ab00c43c80241002bc000a01b90001a00ac540007ea645dc00040800ffd0058ec80e60812c95000dd08060252d3000ee2f81dc001e025668001a08002b30061b48078027a94003604e6b8004c0801d89000db0803c080098f0368b8804e6bfcdc003c09a2be900000c803e0be1d800ae0802803000a04800a0802f4d0085f8800608004690b4c0c810208006a1011e98804299855c0074,
  0x806779017478805c0813f0d000490809c081f34900011880c6080a8a9003434831209e1080144092494b00004082760800959001c6480041de2cc001e080368b0006308012780fb4000e09c4911000010802408023950289888022080157d0a64ac803c01f1f40012023478000605e3d400c008017f3000bf4804e080bd9d00030080860801d630fe23c8006080ca7f009368802e0800aa900264c80741261dc00228290e00032028bc4003a088cf8009c057450000608e0fed0000248018080006104a00481aa080057702b2c08132c6b0c4008435b05c0080080497300e5c4800c08569530001e480d003f78c0012aab638014c04e7a001ea08004d525a3648002080003508001152e63e9000c08002cf007af08004164ef8002c08003730073d0808208033830014f480380802467010c6c805a08622670000588036bf535400b49700240030be193c02e208098bf00379080f0,
  0x96b1480026b170f4003a01aec8004e0934bc001e08002b347b740806e3c989c00522d8ac0030208350dd00010480720800c5f018b1881f03a25280116572b4c000c093b0c00640ebf8c000c08015370309fc801e05491800207076a800242ada5000660805e390002ec80f63d1d0800d2341cfc001608200b3001248810e08007db30cb0480542328e4004e080032b5d9c78800c420ed0003201e3a4001208193b50002688084271480001c0801f0f016ab8800c08012b9002d908762080001d0b553c8014902ccc001808162d1001b34800a080040900f300805008005fb00382080a036672000cc0800a1f001788800808048e5000398800a0800823009a74800208005a70116608024080036d8e6bf8809008017630101188052022ecc00260adb92f000008802aaf20d4011e0ce65800120801a05003a2c802008000c510e17c8016,
  0x80cdbb000ed08048081374d000600806008002a528a640806c087942900004880a20801915097a7c830601cc6801321642d4000208006cd005cb0800c2ea128003c0800ae700b7e0804eb537bc000c020e9c002ea875f00012095cec300000c80140814ae90000f48046080618700e298800216984c001808016b5001a8480067b036800580800b99002fb88032d5423400720800bcb02f200821408011ab010a5880a46e7130017410fb0800520829e3300062480240801ddb000c0c802a080016f1fc368806e68c5f4016008016250923648020036884005e08a001300003080563591c4002208000c50d3da0807812c27000ce10000112431f4802403b34402aa028ba80048080049d00904880320803445000ff4806a08000add5f1b0801401a60800400fb95803027b083c00b40828b2f00081480280800ddb01cc5c801e541d10001a08ee7c0022,
  0x660840018080540d012684800207f1480070080042700e5088012220d1c007a032f8000108b78e000b008007090c7c00836008f358300004080d2080031d17035c8016080008b0800133043ad1005a080067f0a85ac804e08006bb08fe208002080141b00ca94802a94bc080028042138002021f2f8001c473700006c08039af0065b8804a08092b90007cc81125bbed001da13ee4c02be14ae40001e08000e9080016f1a352d006203c7c0008e03d05c0026d5b488002ecbad740024080188501695c80320800727195d90809c08001990924c8808a083ccc00e80801181005dfc801e0810181004b78802605fb0c00be03d7d0002a08029210286a4806eb0018000120898c4017404766c000c0801b050018148012ae8a5800c081fb3800580395580392080055d0036a480940835a7300039c80060800481a32450803c0800095080f888054,
  0x29868002a0802bbd0175d4806c01ead400389e1c940040080b74700024c8002080eea3000cf880ea080877f00bec4818a0801d7d01bf908014080062b22abe8805e0f9fe400123395280062080159722e6ac80280b235c01b80802351001e3480ac08001af144204804823f904000201b68800283cbb68007e08017e9065acc815c2c3f3401da08017b300660080207b0f40001c05adf80032af105c0034b9f7cc00ba2e18c800a4080828500020080600807d63000dc080460800fa7003d2c80020844f7d0001108076177a8c002c080997d00021480e20800d3f02401882c60808eff00bc5c817408337190000d4801c336684002a08006d90529f8801a080d6c3002a4c8024129f6400060515e0003a0800a61705804801a08018d10050f8804208247a3000a648018c1081c000a37cd1000080f022001984ce73003a67e7344003c,
  0x1d5824008c0bbb4c00e40801dc51b1484802e080008901d8e0805608054b300046c829e371da8002c08111670008e083c003c1a001bc08004cf01aa98800a543ec400a8040a4c000c086b2c00480804bbf01545c806c3f24e4000c90e6dc00382ef07c000a762f78004a0800e2f012424805a082590f0002208082086642100011480b008005d100c5e4804814c75c008808005b3013c7480566424100088080001d080001f229b61011a093e2b700000c8348d26abc0042080348101be58801a080902501256c80949721d400560806e77000430806664cd140066027e18003a08014710dce9c80f20809e23001a2080701793400024080026902c17880362de454007206b6b800500801169001b2881ec08007cf018650801608047390094ec806e0800ceb0035c88034080008308000891302c10338080030112481080900ffd1000fa0802a9702e9d4803809404c000a,
  0x1b568006a08047170003b4801a08aa59d00005080c0037030000c080092f002038801808000590800071175e2900520210840002081317100310080101d106000480e21d0000c08007db003a3880321f97540010081e67f0002c4800208007b50043d08064088224700007880de080038b005e2c816e08006475ec53080980a9420001e41c0bc0028080269b000b7c8044080049d01141c8006635200007208005991786dc800a0905ea1000018818603f4ec00200a4614000c5b201c006c304ef400720824d75000b98803001da9800760800049080009732e165028a04cce803b801e0a8007e08006cd26c64c8042080031d005dd880060d6ac4000c0807c81000714800203f410000602a56c0082a06fe00086021b44003a0458a000080816501000190801208059b1014df4807208056b1002bb8803a0813283003ffc80441e5d440054086147b0000a48124,
  0xbfed7c017c0bf6433000004811e08006850058208014080047f0241588034313b9000320806ae700086c805a08002e7080064d007529002e080020b006ce480a40801b5900187c8042080022dc2117083b808001cf03dc2080c204dec400060c64d000400879900030091394b0000308092080db8f002a5c809008094e1002ee4801008008596284c480e00808e6300386c808e08063ef001830807e08012fd0d2ce4808c2adc6c01ce089799d00004080de037bac0040158f7c001e08016d9013908806602a1d4002608002ab08003d7005c5100040805e0700ad8880440275600064080118d13be8880020cc454004c0811c1d000174801e08003f5016500805403a3380062081f4bd000dac803c080132d005adc80be08001c90b2b60800e08006cd03442480220802fed067a40802408006410046988302080951700271481c610000bf3be8d884f2059a6c00180826f6500009c800608008e11cf60880300807f150010f88008087e9110000288030,
  0x823a5900057c82d00800259041a9c80ba759408036050ddc8003e087430300005c800602d460000a080591700a9ec802006b9bc002a080378d00ce98809a033984000e08265fd000d8880300803acd052fa8800a29c7b4002c08056890076e48004080022d07c20c800e0801b7f03f0b8804e01fedc000c6526ac008e0ab19800060800053225894800208007cf00a08880300811cf90000c88028080085f008b38800208039a700e0b4801e2cfba800420808b5d00def483ae04dff800fa33b10c00e411e23c00186e92bc0048640dc400140803ebf000cac806001af2c0084c81214001c0803cd10120fc804aac057000760810337000aec80380802b130032d4802a136820019031efc000200a36000016bc1bac003c3ef3f4004e08002331a334080260800b3f0082dc812408004fd10a394805c08006a316015483340201b4003c,
  0x80181d0268ac80240800119049ad48034080673f01ef248074127c240034080193301746c808a08035770789a8806808214a9001288800c080024b3c0a708060080ffa9000f50803a0f767400c20852f0f000038834e08bc9330000ac80ea0ec1c801c20382dc036c0800e1d00198480400805f3300b46c80120d8a6800029795c40052c5e9e0002c08000fb040898805208000c7053124802a080122b03d6b0800804f9c000641de638002677daf4001608063f5005280801408001df08005e700ed09002808004fd00dbd8809035d1c800a8023fb800424d6db40002235af000706c09900012024c84008608001252b0300800a7166c4002408057770061bc80a80800af158ad248042030f9000360885a53000024802008073bd001c34804608750370000788032093e2c0070563d0c000605b5a8000c08008f5082d70801405b4c800ae12ded40238,
  0x805afb000488848c08316c90004d080ba07afbc001e080014b013880800a311a3c00180806f2f0039cc80126a6128003c08f6655000060800c08016f90264d88026080026b126d048010030d7400200800d21001f7c801608021f5004ad080961f9e6c00060801f510011e8800e01dcd4003c08060bf000cd4800c081966100010c805e0800e3500a6b0802024bcb00022028be4001e040950003c080d7fb001548801e08048b900060c808a080015100ab7880260810237000154801c0a39a4006039002401c2137ac00092082e93f000064801842f86c000a080187d000df8802408009a91821308044027428005208001fd0384b4810e034788001e0f88a400362eff200152080059300b2c480460451b001dc08017cb131588803409e43002a21d7e74010208006230332a880b2037d34002a03d53000d2025fd4000c0802f4d036d5c8014,
  0x7c59c05ac08007eb020ab48188080103d052e64807208061c7005338801e01df44001e0801a3505d8c0800c344888001e11dab400341650cc006032dc54003e1c42d800360801cb7016a9c8022080010f01b888802a080038b007a1c803e080002f09da188024080097701858080049b9b08005a08012290d6f5c8012038d600020080062f5694a080ac41f08800600803c4f013c68820608326404da08064f100039880ae44cdc4004223fed8003a4cf1f401e6080305505587881340800f53065c0080300d57a000180801b8304aad0802208002f502e62c8018080153d000bc48020061c1c000a050bc8004201f02c004e30a57800360800119015c9c8014080013d080045d012ca5002ece8c080018cf01f8007e02163c004802e02c0284084697300025c836608006bb0093388018670eb800165ae22c000808090af0023a4802a,
  0xc476c002e080006b9d75b0806854ce20000a0a15ec001a27d6e8000a019d34009608001a30422e880020ef054003a0811183002ee0800c080092b598998803005c508000ecf200c00241aac5c001e0800e1d006248801611c964003e08037450399a080365c576c001e2e99e80078060898012401eb4000bc0815d5700015880dc0a03500452802a6c00ea0837a9900078882b206b00c000a0803f0b0037e0807a0800059296a1c800a080fc41000258802008003b905ebf8802e0802e57078c0c803c0800bfb023e8c802c1ff54c0016084780003808013ff16d690800a08079570169a4803c080017b01836c800e08023c50083f8804008005cf006408801e0816bcd000b1c8006080b20001a08091130079cc808e7a1210000808005030f26c0800a0800c5f0029f4804a081309f00015880c408000c76805b0810402b8b80058115428002a,
  0x8028d902cb5880360800a63005da4803475ef7c006e569618006c080277f02a1f081f09aeb7000860805f35010f6c80dc0801af30638ac8032080068300bdb880160800c890b3cf4800808082810045f480106a69ec0006032460003c080002b08fef88050c08de8006638ba3c007002a7d4005a29bd58031408b6400030086d50d0000a0800c02204800e4080150b00578082d4080271907f8d8803c080024b189420807e0800b03049854800e080a0db0002d8810c150e1000261dc93c010c0801b3b03f1a48018080038f01dd24803c01f5b4003c856d340062080535d0004d8801808000e3010aa8800405559000061c1c34003208142610002c080281181700056082f9350001f4814408003f5030574805805268c00e6080112d046cc081780818445000e70803c415cc8001e0ad52c053c08000e902a76c806a089d181000030810a0273940018,
  0x80020b04cdbc803a0807f5b014c288006094528b00000c802abd2658002a080464303bab48078080027708003a9005acd003c08087c500feac80028a17080006080bb3d0001f480c6080139f004340800c147f58002808005b310b558801208047230012cc801a08037d5036e008054080103f5538388078084ed37000178803c08323000460dd2bc00180806f8f0084fc809202947000cc08006d9139e88811a080445101b484815c08000c70800925014da504020805aa100cfc880722e348c01140800f4f0033bc802e080217d0028e0804e3810fc000805e0c4001608031a90007388042080004f080006503513d007208006a10f56a0803e08abe5700002c804603115800240801a030211b0800c0c16f8001e04953c000c080083f08538c800e08032f3005af8800a0807b8b0020c48032080076111c4b080340836df700052880cc08115390047708042080003d1c09bc80f21500f804de05c69400a429c3140010081d8c0056,
  0x8002332b5bf4807a08006a3b75618803608009890e2a8c802a08008833f8068801808005ad119c0880120913bf300001c800a23e98000500806011019420800cd43138005a0802ab90018dc8006080004303c4d8c09a097d5fb00002480540800c5b009b7c802a080038b034a5880540e71b00294024a98009c0b15d000bc0ffa5805d4080009708000df0285f10008080006d281de08004021348005c0abbe0005808005270088b08032043ad4004c01b7bc005c08032f900710c801e1381c000480808609006dd08012080060d180d1c805a40e368001602823c000c3e7954002c3c0e2c001807f8d4022608004a90165c080081cb290004e08006d300ceec804219ed90000a0800199270b7c805a08c90f50000488060067548000c082a0730003f080c6043b8404922a0e4001805aabc0005621baec001e08034d30101a88004c0c5d00032,
  0x80768b0012e4803c08b2fc000e49bb48007e082e2730001dc815008008530095bc801e06f760005408013f3060758813206668c028807f4d401f2084e16900032081d47389b8007c08021350006c0808a08001b70156e4800e0830c61000070800408004c70067f8801a01aee400580800cfb065cdc80500803dc10003ec804608090250020b8800c08000bf08002e70a3e6100d2070bb4001e08000b508002330207010042129a440012080011501fcc8801e02ff04000e2a0a00006a08012fd00b9ac801e080074f0bfb50801a37cd9c003c9023cc001208006790040a0800ab71fd4004806d35c002408002f9004e84802c082a3dd00021480540b090c0064080080f38ab4c800c63ee44001208004fd0095d080180800199166500800208038c90004e4800a7cf548005a08010f1190bfc801839b094020a080028101f770816a0804df900734c85020daec801269a8b1c0018,
  0x104b3800600800d1f060dc8800e02b7e400460820ba50007508002080017508001d3017535004e080028700619080a6046a0400060804faf01f0688048180000b5f3448c02a15423c0018080033b0487a4803c080900d00575480380800a975a8b648004080221b03e664800622a508001a0800e3b21a804800c564f44002a8829c8006a08003f50288fc802a050d0000840827e800da08067df01f60c81c00800443013d9483420800f5b17eec0812c08000e50d9de88180080202d0079c8800e08140350039ec806a2e2d98003e4a03440012081685b000388802a08d9dc00120500e000186823d000420800cbb02383c80fa0805fe3000408805a1bf0fc001a0295f00010159ff0000808332ef000160800408688d90000a8801a0800e5d02e6cc802229ade000140800e59053ed8804cb6b620005616fa0c00300347bc004e0800a39007058805ec74b2c0018,
  0xbbddd9000004803009d4e4003c080044301c754803a01ab80001824f7b0000e08005c952d3b4804c08013d5377acc802c0d3bf4002470621c007e080016154c40080e4080179f06a6788084107cf001980566000072b83984000a029058002408000a3095040802408024cd00ee0880a821bc8800ba01a9ac000e0b38280094080201b03b97080480802f83008ee0800c5410380090080062f09d0c881b808017c900b4f8835209d6be700000c80f23054d000aebea3bc008a02ccc00034080062b581778802408007f7003b10802629213c00040800c6d036bc4803c080047f4308fc80300800ceb185b1480020812be90001a0804c07b288003608019a9003ec4801e080110503276080080803aa9001630802a08052bb000cd480b42dcc2c00dc081d72b000174810e08001b121798081c4889fb8016208025e1001574846e023c9800060bb76c000a,
  0x6fe1cc000802ce6c00062687f8002e9d2ccc002a0801db70e5b4880780800f31134e38800c42837000866e89ac020e08003b37eece8806e0801c1300cc4483ac0800277007d04820630bb8800460800a13228f3c80060818985001170805a08018c10b5bfc805c29da4c001c0827b5900009c813809888c00080814ced00095c800c080206513e5d480360800833003b48801c0826a35000e70806c080023902e9c8800221b8c4004c080246b000f5480423aa50800361094940006081d93f0004808014080031304b248804230dc0c00961031c8009488a5800038081b29500089080040804e1d00f76880020ed01c001e08004cd6181b880160a89b2500000c80201032740082669f78001208349670006b480845b2ccc00aa9e3ae80076080d5490009b4801e08000a702e65081ec42ab180018080011b0133988168082c7c10001388162080004908000890e5a6503a4,
  0x199b4c005a643e50005402afb800180800fd302196880123240ec005a080008908003130510e1000a199434000e60e3b00028080077901e4e0806809bf57500001080ba1eb494004c083dbf100030c85a801fe2c000c06faf4005208008db22d478803e0800d6900140c804601d61000082912e0001e08038990004e4801614ec38002408352750004b0803208000712335ac815608038470063a0823208006b901b7a48068080698300d66480222808d8003001aa1800080804b2500425880460800f6b000f24801a2608a8001c09c00000080825c3900037080a80800fa7005ce080ac200e6805c04499c80016080445901cb8480260366100030084ebe9000190800c829cd8006412c6f0000608088510004148024080b6a5001d1c800e080c8e3004820800c04c108001608113ab0011c48030080004908000bf1079950054410c6400321796f000a6,
  0x605d4003a045948000e0826a5500023c8036080690b00056080161688ac003e081f5110018588046080108705421c859408028ed00f99c800e08207d10003c880040800d690f1aa080e0080058f014660807608390dd000654800e1d63f8004c0cbe80002c0862280090070798000646c33400220800ac101936880540800ef90cc0f080208bffd0004e080f0350001348012083aff30005508054a256d8000649483c005e080047f00ada08006023a3c001469bc5c001e0207b0009a03eb2c004a31b5680018081045d0005a8815a0804cfd007c2c861e080026901ab38803c056eb0002c080e9690004a8800a080018d04e6b48002655d60004e48a6dc00222f2c8000240801e95001db8800e0812aaf000694803c080128f0d46ec8024080015108003d701fc05003409027c00ae08008cb0024788038080094d00e1c8819c13a07000a20800da303345c8014,
  0x800017080001f9c65290002b8de7c00c6179b8800180281980048764ea8002408045c70070308016176b44006c145c4400d4afba24001608007b5001e1880922d788c002a023240003a08012b303ae6c802a09a878000c08014750028e080080801271002870802e08001df0075cc806608012af013a8880688eaf78000408003350257d0817c0800419055a98869a034c1400b0080005316ae1c80040ce4fc006808001330b4ff4803408043af011064802c0800f53001e4c800a080004f54d668802a0800fd3004bb48032080038f01a4a0802a03aa2c00340800223b6d0cc80448a35fc006406852c006008000832dbae4800608fbcb3000018800603a9bc000e04ebe000a80e4b90000608008f907d0a48024036e8c000a080206509cbb88042ae5e5c007a098f9001a208019fd1bf4a4804e019ef0008408003770052f8806208019790205c48054,
  0x8003130800463006c11005208025cf00438c801a080183700a8e8800408017a5266a9080360d3884008c025b4c00a6023d0000bc081c1ef0000b880be0800a6149f254804e0b22f0008cbaefc800760a7b44056628942000b408032cb005d98804e29e42c0046546bd0001a04fa2c005e0800cb308c7608024080008b333c7880c82d3c38001c04d910006c08000a716c038802c080081500632080a6027aec000e4ba5b8001c080003504884080d402cd28005e080031d01dd54800e08010f3031b408028080043f1aca308002080bd35004ef4801c779b44001a080009d08000a702630100460ef2140084148854004a16dc98009605dca4005428e25c0028127404003c08017270385ec80540800029082164814c8dc7fc0562080c2ff003018803c080245f0c18c0801e080aa5d00110480601535dc0038080832900813480c608004c7038b888010,
  0xa9cc8c0302039c80017e1c043401c808002a50804e480da08003ad075ac081ce080085d01f2ac8016060d98009808358e1000058805a32fe0c004207a990005a0803d03004b14801c02d4bc002a08000bf0800107018e7140480805551020dc08008080006508003df0f2211005814b080004208005930efcc480060800449005730800808825fd0000e080fa0800043080023b0bcf1d00361a1d8000bcb868e800a80801b83001d788036080671901501c83660802eb1000980802e08007cd44234480600bcb4400a8080151703bd0c801e02eed8018208205bd0005cc80d21b6130006608023d5026584801cba4524003e0c4810003401c878003c08006cd0f9b1080300807967004bf0802a08009555041d4804e08000f108002e3021481001e10154400120812a63000ae080020806f1f008d7c802a3beac8008a5d6e84003c3159d4003609af3d1000010818a0800337009e948018085254006e,
  0xbd99a400be080056508005f3002f41000e32ff54001c08000b3080014b086a25015cb7051c001a13a480002408003a109db98801e0824f6500006480124e3cc8002a01f43c0012080094d4fbce08036080074b002d4c800c0901aa700005c80220802e9700736880720801a2f01b18c80021e2d700024080177b0a11f8801e0800a7f006d24801e196c700076081646500084c805c08001011aa3ec85b206285800280800259008718802c080018508003a902c2c10016080025102283c80c8077e9400180804ccd015674801001a934000808075eb00ae6480120800d79073f0080c60aee740088089064002c40b13c004c023b1400060802beb0005288080084f1570002d88018a311b80058249e8800141cd860001c08027e3001788805a0805123025c2c805627fdb80060026ea8007c080f83500057080080854e630002008028080059f03c390800c1d5818006c08002c5c03fc0801e,
  0x801db300196480342663640110080e171000a84805a08013f3085d00804c08003550225d880c09d92180012c1b89401920804d41003960805c0800565067568801808036b9043df8801e08bef21000034801826ec64003c110f540016085ba93000048803c19755000120801a3500093c800688a100001a0290d401480802db502da2c821e08001af00f80080040dc278002c0a6c60008a080107b081b8c80b4080130d03733480ca08015b5066c3080ded8e97c0062c6a37000300d859000180802861032d8080e41f2ec800e408004431b215080362cb02400045af234000c0800469c8472c8080081268b0008b48034089544000202aea800700881e210000a8809c3391e0023a0804e1901d8bc83ba052f98006c08003df4cc3208020080048b5dd3a08058085db3f00003080d80d5a8000021f1d8c003a0800e3b0406f8802c5efcd000ba,
  0x94d12c018402baac01b63d9278028a59e12c00249380bc00548da6f40028080629f021f2480840800d0f00470480720eec6801bc08002d70177c0807a86c7d4001297cf88001e080066500cc64800c21488c00160801aff11af188050c1f70800c0080032b00f9b880ba0574cc016208008231347d08088080002f0f294080508b34e0001c0801ee302fef88042576cfc00781c170c006008001a51918ec802a08003b908003f1019f2100980fbd700018378e00014e0a2192f00000c828a4d6e1001d2081cbc5000084803208010af0016888028054e88001447d07000b8085c69b000060806608040f90006b4804a0837d7b000700802e0800199729ef4800e21ffc8001e0800b5102428c802a4a0fd80054192a10002208027370020f4800c12f2dc001802949c004a026ad000ca347cf40144081a497000cb480ec,
  0x805219000384807208410ab0001088054080035f004800802c8b8628003a08026b303c474802650940800368f1acc000608093430001f0802e04cfd4000e01f0e80034347d3000660add6c005c080187f027cac805808044ab01e984801408000e308006d301ae6d00a841c1d400f4080187714b9a480fe048e00006a08045c700165c80c6357ea0009e0b3c5401f608000a30d3e48803208080e10002cc80580800e27001554801208005d1004bc0801a0800bcf00757c801206866800280800b1b01b1f8806c08ebc000d208000fb03d02c803c080089b05aa8c805a0570300062045df400a201c8b8004643d8d40014021dcc004614cb98002c085b1ef000130825e093559f000014806606aaa800520822981000084800e081645d000388804608003c709fb34802a988ed800a2b4a0d4010e080024b03b298802495fb800018098af00032,
  0x80006508001330e2edd005ad3b26000220804c7f0003b48032080122b3d7a0880dc1e9780010a0801a05007774806602d1a0001c083c66100007882de01c41402220803bd7000de8806408036110005a0800808010c108b2d0804008004cdd3e810800605d9b40032095650f00002080160587dc000c0800f0d0070ec80140443d4004208005fb1b15108006080dc390040b48004080014b0a61c480ea0350b8030c02b83001b6080097701ece4801201a3a00002080025f4ee3b480d0085f68700009c802a080281f008598808c080006d050ff080120800337005614800a080bff3001d28802c08008ddb74480801e080e95100047c8028080618b014574801e0800bc30098e880140822e8500061080600800755005db0801e0800bb7001d5c80283c08f4005015c8ec008204c560002408006530941e88068baa2580084106a80011201d55c02525228e80294080662900bcd08254c69dd8002e,
  0x8001e70b0c1c800639df9800420800e5710bb9480d20800089080010f0db66100c2080004f080016704008501621b7a18007e01a71400d212c6f8000c17836000660807cd5003b0c80062fe70800f4080019108001cd07b1e1000cc030180072061cbc005c0d3f7c00a2080146b000cb8800a080ffa90000e4800811e14400460801079000f788048b050f80030084c68b00007880140f6d6000827e55a4000c0800281007b24827c19e21c01a015cbfc003a0800c071bf408802a0802f83020a3c8210087b3bf0000248236080153d01e628802a0800e350096dc8034063474002608001a3164ef08016080774100107480262ea8d80012d7d334004808001a57945b48046084d9a1000168803c08085090003c0801e082d1fd0007bc8020045214000a08020c302703080a2031ddc0042080534b0090d8802c08051b900035080420e10140018080011b080013701ffdd00220800827002e388002,
  0x800d1300d3a8802a086646f000064800c11d9bc001e70e5200028059f7000660803f4100098480420800469004b00809008002ef3b712080360826b9d0007d4803c230e5c002014cbfc0022953a18000e100040901761480de12bba00172080387d00092480cc55af34005a0800593002cd080082628a000c0080303b001520815c080e22d00102883e40804be90161e0800a1dbc5c00360804a410128a0800208001cf080020902d0ed0004080353303f3848006080033b028308805a0800f4d09fc0c806208079b70057b0801008001eb02aab080180800119020100820008024c5001700821c03b8b8006a566cc40020449bcc0016080015122a74880ae81564c000c069ec4003c0801c090023dc800e0800301b661808010080229f0088e08014200b48003a5432dc00360da5f80024081878d000090803ca3b6a8002408147910029d08026080586f0006ac801c08054350004ec80fc,
  0x803f3b028af480180804067000a7480122000005553740803221e42c000408045490009548008084e44004cd73fc4003608050b70053408002080017f01691c80cc0803fcd001e7c80540841aad00019c80842536fc009c06214c005808047c3040104805c0580fc012608bf7802d404eea002960800ed500bb6c819218cbb000de0802e79000cf4804e023e48000a092fb5d000024808a080018d00be50802a08004bd1a0934801a3fc8c80022080071303090c803008006a101fc5c806608638450000a8801e08003f10192cc803c04295400b02749240088092985d00002480240800b239e037c804408071fb00ee7c800a115410006608009d90065f480200800b8d0e489c800a080258d001f508066080037108003cb0072550134080028700c33480060ca610004008006b90092d08012080df69005c1c802008078ad00dbbc804208000b308004d5028629021c08016d300d550827603d73c026e080058f0099488080,
  0xc21718004c0802225013e308068bea3e0002408003ad092c38800606c13c0004092ff5b00000c802c0800d6917c534806a0800b150292f8818c04410001e608005cb009ccc838c02584c002408038ff00070c802808003b3006ec4806c0812c71002694801a0484580010049d8800680801ec7003a28800a875274003e0802581084418800c02566000300800035080045d0b798100480800e1d0028d080b4040528008809d12800062f5d1c004e107850005c04dc08000608206350001cc80286740940084080006503e93480f208004e107fab0803002a1d0002e080814003c0801d63003eac8096afae500312080037700711c836c080016101e8ac811002fcd40006230128002402150000b421bb88000408212a1000150803e080136904f7a4805e080552b0004f8802c0800cbb00200080161f5cfc00b6804178001008202570001f8805a,
  0x1dea4008c02cd74003002993c02a60ac83803f40800a3100db608110080009508000c705e301001e08007550601b480709f88bc00060800bcb006d388008af9fe800c408000610800065550bc100188b54b0001e025fd400200800aab01381c81c208013f9025030805e574f8c00301b24540078080080501c7c480020800bf50022008024b5d8580012080d631003704800a081af9b000180803e4ca2fc0034080052700327c803808014b1002b248070245f04002a080201b010908802a0803a2700edcc808a0809a1b0005d0800601ba8c0056085ce930001d885e04d605800ae08004490f0d8c8048080036d00ad6480f0d38a2c0008743e6c001225abe8000abd063c002a546270002605c6d400820f3a200062cd53c400ca0334c8009603f96c00f81987f4000cc84e5c000a068c4000200803d0d01c580803c,
  0x801d950152fc800a0804e85036858803609f78c000e08fcb00048080014b032b4080780905b000940e66280096cf76ec00240804d650018cc8092323930004e08045f502c29c80a00ea06c0002abb3f0004612b664002ab0d39000920810fb500061c817208017a5003eb8810e17a4ec02ea032248001e0804973002cd4809002749c00480800151080038f034b5d000410146c0038666764004e0b6d4c9000008811e02ca0c018c0580d400bc0b95f400520800241bd1de8806802e448001c08410fb0001208008090970000469295800a81bd0f8006208268ed0002bc80180792bc00060800e8721db58801e0802d43012a348052080712100127880aa0801039003c5c8010cc8ed400cc7a92ec0026038cc000725703f400be08005030245a080620ab7c400061507f000040809535005ad8801e,
  0xbac2240012082bba30001d0803a080013302d7448378b4c744013805463c00180aa82c0050299fcc00181002dc002a01c6d8003c253ff0003c0800eed032078801c0f6a80000e0a0e2c002a08000fb01b01080180899600034083130100007880c2160afc0036080d3fd007e98809c08004270fd2d0809c800138014a03bc5400a8055094018003268c001e08ac44d0000688010094b1800240832b0004a0800e21009a84801608006fd2096d080a2080510d006fb4806c8cb20c00860dd2a8013c0800d3f3bd990832c08002e701d6488060082a2c50005d8801e080127d000e5c802808001390ea7ec80960800161028fe0803c76477800363c83c4011a08008ef002838804a03da1401920370f0001c08004a9019e4880180803085038e988024080043f004860801a08035bd00d364804e080031d008d10801008001af0117908002,
  0x321060003c19c6680032080f8dd00013480280802b7b00c6b48138080008301f8cc80ce01baa800ae080152b00103c82fe080008957e6d0808c08000e91e10b88004083e821000090802c103a78007808a5f8009c150c10021c065548013608018d7003e4c809c26091c0002244090002e0800d5500b13c805a082c093000c00802a0800599005154801208010513229f88018080e4eb00031880080800c5f0165f880d243dd5c0040216fcc001e1307280012080013d09d9ec806e253238008a044944007808307df00049c81f20800a67016600800a0800049080016f435175002cbcf8dc00460800905d98eb88024080085f7239c080cc08024c5000eb8835408001df01368080360800c9d064f5c802a7af1c0002c04b8f8003c2ca61000a80e90e0000c080280703abc880ae0327040006093ee9b000020802e080c49d0039e4801208000591e786080488b1550000e,
  0x21b84802143c79e0002c194228001c08d6a27000030804ed0d964003ed06f580174041bf00256080197900359482ea080118d002650803c0801d5305aa48802408000e50800665011571004c2fd708001208022210006e4802c0804e9103089c801c1f089c004e0803b2d0007c8802008032ad01ddf88022088d925000024801a0800a7f2cf6f0804608043a500198c804802940c005a0807af50026a0802408df78000e042c74002e08002a50c042080cc318798000c4fcf5000080847af100016080e208020b9000fcc80ba0847f8f0000488086257bfc02a002b91c001e080015d08006d90109a1000c080060700f59881de03db6c00aa150ce8000c080015b00b620817a08018df035a348048585794005a1cf1c8010608016450019a4807204fab80018080002f5da578801e0801fe7004a04807808000c5023fc48092253a38008802ac48003691bfe400ae,
  0x80289f05487c811034a684003a04329002e408000c5080052702e4d9001e552be4003408002870a619480360800db70114488218673a6801120819f9d00009c81b8080e4170010fc804c08016eb049c8c80f022fefc002c0395fc000469678c001a022ec8006008071d1002878800a0800d0100cc24821008138230004bc809020ab4c0032080071f0167908006081b64f000ac4801e080b07b004298809c0800d0f0da3b081a20800751d7e98c80840800eb1015dd480680d6cdc03660800a81006ae880780a94175000008800a080003b046a348036083680f0005e880260b695400ae074bf0001c094b631000018808c927220003a080013d0f1734803e080b495000170806c080038b080061f007d79001209a87400047959e4001208000e90506b8805008004630049488028019fc8001208020b1054b0480660800191056748801402a440001c121638001401d720006a08011d136411c80c2,
  0x8024b5000a7480de037e60006e0f553c0036081984f000ea880180d7b7800dc08004ff008190803651593400063d90f80048080245f0360d8806205053400160ef8f80014080035b00bb3081080c0c80000a742284002408002c504223480441ca44c00d25aafd800be0800f0b0019bc80180a9231900000c804e0c7fb000a4080a0390003f88022080187700a29c80f00804091005b8c801408465e300043c807c0800101057a2c808cbff50c0024080183b0056448196901e48014a01cd94001a08006bb1e325082e609b574023c080106900a0cc80120805da9004d48801608000b325e45c805a0800647005178801a080be9300247c803a080020b00cba0802008001a50280a080c008013c300bf20802e0808c890096e480060805363002a1880121a5d6400200809c35003104803008076f100130c801e04f1f8002a08036b9000e6c80060800e750168c88034080016100a4d08006,
  0xcf8eb80004109b0000500805c4700ab20803608a125d00004c8042080003d103bd0807252ed6c0028374a54009c039fcc000208008a5cb3900802aa88e340046a50ba0000862fc50001e0807415017c1480521fb4b0001a158444009c0800af3058cc4809005476c002a02d05000520805b190073d4808c08141a3000914801e080076d001ef8809c080529300b96080be080823f00066c82d608018d9016368838408064430153f0807e08047e100fe4c806c64e69c00660807ba1004830801e0806719000654802617e768009c0807fcd0101b080300810f730049d080d802908000046b950800500800b0304fc58801e08f400900001c800a08df8af00001880e60800e9b003604804e080224f002620803a0225e400b6318bc0000c18abe8004608016550c85ec80c6080002508000df0a16d10386ac5e84000c019b4c0060080025f080094900698d00fc0803413065e04804c,
  0x31cc4001e17b438001c94d1c0005621eee4002271da50006c080c3e9000258801e0a3df40032089828007808004cf002fa8800c059ed000100800eb12e3cb08066080089f00f9248030080038f9c0bdc80660e0bc8006602694c00080cb2dc006c039d6c00102e2bf400385399540450672aac037ec704780174078eb0002808397490005a0806ec891dc0004037fbc002601e130003a080095500de6c801802cf940030080468d029fdc8012082f92d0000788008046aa80022080a7b9005dcc802a0801e49001da08032080141b00130c806428c5b400620843cf30001d080880803599065fa0800e96e684002a0811e87000250802e051cfc003208000fb08edf08076080320901065c800c019a6402a024cfe4008a08008539725e884560800101028a64819e0800d8b0185d080060800b9301dc7c800e,
  0xa167c00560a68880012081fedf0003a480240801bd7031dec8018adbc1c007c0a7ff4001403040c001208045ef000578804812f358002e08032cf00168c801a08001c9018668802408099f1001f90800c08001850325e8807601c2b4002a92c268008c17bae0002a0808a7700023c80a8080015d04caec806626e4b001fc0806c590055688074080308500a2508220080298f0055b08278080060d026aa0802e4935cc00300812cd9000504800e083a43900005880100801675002bc880600b995800180801f0d009d3880060659ac00aa73f8f80036080011505d4248036080a6cf005e00803c01cce800340803e770139e0804208006ad0f51cc80b60802ed300daf0806c0800151080028302910900540804bf70028d0801057e8b000365fe65c00242a204c00fc1d9454053c53e4e4021a08077ef0138a8802a091cea5000024801eb54fe8001e0800481856404805c,
  0x8003ad00693080421f947c00240800fa144abdc800875398c003c0800bcb052b14807015a13400360800fef479790802a045a74007a8213780240083ad9b0006c8819c080083397ca7081ee119d04027c0804e1700a0b4801e17462000360800101057fdc80822c48d0007e080006d4fbbf4803c0808a4f0024cc802008001bb015364808e177720007eb818d4002c048b540006cabd40001608048cd01af64802408185810004d4800e0e7710008a08001332c77fc801c02de940006080006d080007f021499003c080025f1e8e2080ae0800581003024800208008270460008034080364f001a58809c0307e00006078ccc0086055d3800ca7df6f4030019692c01740800f0d0051cc8008098f14002a08000b3080051101a88900a8080892300a4c8805208026cb080214803608005650169988132028f8c0108082a45d0002ac808c080bc03006b7480220d3cf8029a,
  0x64e9d4000c094bf4001e035788000a1a139c00060801f990025c8800c0800269076200802c0a849f300000881e00804025000e98803008169490008d88030080373f00b5b881ce0971a4002808023330481ec80a208003778669b8801e080006b08006a305052d004408051e300b5c48010069b1c0036082f1410003d8801e93e5d4000608003f50062a0801808002810f8cd0801e06aee4002a08143fb0034e080080ed3b00012080074f5a06f480760801b4f002880805020716000f0081bf29000200829a3cb8e403e4055b04003417fa6c003203c188006408004d514829080321383ec004208003cb932ae8801090d398004e2ffed400060815b150000c080680827bdb0000b0801608039af003a4480120d4160004e080023b0075e481b287bf60003008003a100ddc0801008016eb004e608054080332f001fc8802a1c6f8c00380800815064654803014b37c0022,
  0x13674c00440800ed100c2cc80820805815000750800602f004001e0800dd3001bd880e0085a12b0000688030250e68000c08000a708002bd11edf10034081393f0005b8803c080fe2f000630802408001990fa3988012088854000c08002a11eddf48030081ebe900009c807a08003594777288034081ed03000090804812e46000a808546490002108006080812f01545c808408017cb00972c801e08004cf080340800808011810412f08078084fbd30001c081ec2a7bc80450080b1bf00026880880801877002058804e0a59e40014080065b01c84c8088660ffc010e0f9468000e08011ab00f694800408027c502a63c802a7bd230004208002090ea9fc802c1f4ddc0004080003d0ce8a480201f1ecc000a0804a5d000438800205537c0010af575c004aa9e0e0002e083c9fd00063c81801da714008a080014b192f3080020804789000a24810e06983000b20bd11405a8080151f000ac48048,
  0x812983002f98801c080009503f570800e16c004001c0806ca10006b4805a04d6b800240ef9a000060518040024086f2950000b48018236cf4004a0806e9f01b758800408001eb036cc080605c5b0000380804459017950803a0748bc00120801f7514d9a8801e0b070c00cc0816103001d34879a0800a9fb01170801808087a10025c0800a0800e5d02f40c80125fea28002608d356500001480f45f6c1c004e08023c9003f1880200803e11046c188004c258f000140461a80018024de8005201c13400d861b8f40026082e3a5000388800c0825aef000460805814de100078080642100174080240839ef5000108801401f670001e0806c9100052480360812ac1000358803601a8fc00e20809ac700c5288024a9adf00018080153d0675008020062840003608024d70c508c85221c8710018a04872c001a31cee801860943940010,
  0x1fefe4000e08000f10e98788070080016700a0c88068043ce8005808003e5013098803c08000c10174c080060827adf0003b4800cbfbb84002c97c774001208448b70001a0806616fb640132080028102d55084300801bc5022e90813244f43c0036080050b0a6140801aa4227c001e10a1100018019ca0005a0810601001384801e080151100fd1080241db388009a05910c001a0801b05002c00801e080052f00f19c803c6a3d2c00400800cf700152481500801ba7186e7c805408002ab0070a4805c04477c001204eb68002e16a064001408012af01e5ec806a080219704b630801a09996f7000014800408067030142a4803808006bb97d90c801c080013702a8c480180d5654004e0800047080033b059e2100bc236278055e081b7db0007c48288083450b00010480460800ae70a0f50806811bd00001e1f111c00543e19f400040c12e400b6363f880120,
  0x8791bf0000c480100acef5d00000c800e0deb780012082b0730001cc80281f5c84004401ce7403ee080201b01308080800820b97000b80803408044650014e8802c34f54000280540f0005408227b90002b88048080017508006550127f900e453fcd0013e0807d8d00fb04802c6bf75c0286112fb0006c4f93f8000e0a1b0c003c0801acf029ce48078507c1c001008069290006e4807a08016e5003f2080123e913400280855af300014480602842ec018e08019fd0035f080640727c800ce0875b450000c4823a0805ed9000358801e0806d4f001c3c804608008dd0bf19080900860fa10000308074080284907e6888078565cd80018033f8800120803a1f0262dc8054080f2b300119c802e080006d186d20802c0c4948005e0803413006abc802a080085f45be388098080b32d001378811e034b2400660576c0003e0828d8f0004ac8196080253100a27880ba038c7c0078,
  0x250464004a080b8850003f8800608000d308b14480721dde98000c081619f002e40801e31de7c0030080227f000844803c080006707bff481860d8e60007c0801e95006a08803c0801d9904c5f085a2330f1400b461bc34004e0f0cc8002a12ba940022080065301a9d0800c08039a1004c68801808050770003a880060801d2301011c8036199b9000320ec9fc000608061ff0003208034065f58004408011ab004790802202a2dc0006080052703c9608026080041b00410c802a0f7940017e080010f340b3c83140802f5103019c805a5ac00800521f55c4001210000291753e0815e080051100445c82ec08007c90228fc800e138f100052095784000e0810e8f0009d0800a01df64001e080183b003f60807e0811d4d0000e480180800fd905214c80060802c8107c63880d807bf4800140800029080016707e8b10036080058f93716c8030036adc004c2a24cc002c,
  0x2b58ac00a2045510005401f0c80054036a20001a08d80c000408001eb080046300aca5009608011c51c549881100fe588007608000e901f88481b20f27280312028d6c007208013eb002140802808000e50465908030d8b670005c09fe45700000881180809dc3003c1880060947a7300000c803e1e0e6000040800e0900ece8804a0800f4f01b554805e0d8d9800060800e5701e78c806e0cf8e000244cac780040023fe8006e15c244006a028c68016414abe00124082f3570002b8800208039dd00392c8040115e0c0014132074039417c13c00ea0804dc9001530814a0805aa101f85480d2129bb80006096c8cd00000c806c079b9c003208001a50ec050801e08001c1019ed48048085fe7b000134802ec66fd8002a080089f0067a4801a04118000660aa8fc003408002697c72bc802a0c19c8006e080326f02761c80a0,
  0x13b468019a08001af075bec82fe0821d49000078809e0fb924003408060f5005d0c801e080010d3a5d68800e5a337401c608000a339423080e0080aae9005fb0810c08002590800481008fe900cc0800d0301d940804a035adc003c0800f0b007fdc803408002f9375b7c802c2b41a4005808008e9003e7c8038080bcb70001648034049a34004a08447b30000b88094077df0001226307c006208009e3009568800a840aa4001e0228780006093a4af00000c801a360808008e32b77c00503debd403046b96c402ae08020e3001658805801edf80032428ec4005208003010c7ce0801e080fe1d0001a4801402af1c0016080177b0a9b90804408054df00f20880363da41c002210000c118c1c88002080ac5b000adc80cc08010f30011ec8006d4f350000a0800b57152e44802c0c373c003a0802dd3010cb0806c0800e951501f880025209840096080061779de28806a,
  0x51e454003246e89000220a7f28300000c803206d70800c608456c01020802be700bd98807227d2d40016080b8b70001f8803808027b300ed58825c083400700018081be0801a9300d17480760800a9900283880ea2d3234001208016ed2257e0801408005f3003db8802a5f117c005808001cf06093c821017e854024e0f7a3800063e2b4c007808015bb1214a480304384f400dc0820a4f000084801e07c788000208082490049e4805e080fd850019f88020027038000408190210008a080320801e95001f34808a028ee803000842d7b0001188034080336b020400809e5f639c002a080007f0566f0803c15d9d800288a51a800382c663800340fc990000e0801bd1003e54807c0858f91000084801401db7c00163122e8000208006a36eb6b48012080067f00d34080a2080098981f35c80a01ae0a4000c47c01c001801fe540006,
  0x80086900ca68803c7a64c00006080398300374480426036f0001401cd68009435e3e0000e1b75f4002a3d27d0027a0800bc312a40480cc0803ea1013644800601b94800020809fdf00017c809608009ef064f78815c0a3d3000cc08156bb001c288030080052710d038807801b7d800702f49a8002602fe04003c08002f5096f6480225776e00080080103916a32080526fe16c007e080016108003c700ff01002c08007090e9488805a465f740166145368004208210290006248006080022d3e59c8802c106c40005ed54d9400200811d67001574804007ae1400b6080b5fd00a3e880ca0800ec30c33cc80f8080160f000c9480300801a030152b481d8c85dac012008093010001d480ae095d09d00001880f201f994006a08008bd003b1080de2f86ec026a080044f83b62080200801835003d6080280800295008910805c0fa268001272b2b40010,
  0x808d41003ee48022080678100040880504c8728004002dbe800180cb058004e0ec8ec001ecf1b60007a111784001208011c30a54888034080020b1d0ee0802416927800ce1859b400540800fb50416248064080013dbb502482c608003fb20d38082a07194400058080038b030ff0800ca97658002a904914002aca9dd0001a080a7590003d480040812dbb0000e4812691be58002c5ef9f000ca080cf5f0001bc803808005170811b48016080c4910002408050080521f0068e0800c0800859003d7880a6080d2fb0021fc802a080f8d1000e28803008016b50026e8815e0801145006ff4808a9f126800340800f7f053bb0800cb1f258005008007cd02f0788034229b3000621ac4c4000a026148002a0596ac004e3089e8002401e0600038b29c700064755598038c080005908001c90bd771001c08004b15b38a8802c08000a308000c50643410004,
  0x3874ec002c1ff53400041cb384002a0d95c0000e08538a30001ac8022bbfe60000204ed6c0090080649f000f74801e08000ad08004fd03128100160801de100a26c8018096f9c00ea19179000a25ce4dc01b6082d6fb0004208546096897700000c800e041558003005a488000c0802429003b80803c0a8d76d00000880340804e2b0007e0801408004eb17369880be0c837c001e08024050bcf408008b593d000340818ebd001f9880e60800b1104f36480280801cf900090c8018081dc8d00069c806e08001330800373032121006a03c0e40006022ec000027f108c0016080019108002b300f57100140808f8d001da8803c229eb0004c0839511000078800208cd26100007c807008011c50052ec801a06d4c000400b334001980800557736fb081e0579930001a028e64000641e8b000cc0fb69802325393dc000208040b7005210814a080d69d00010c8198,
  0x30e1a0008e08001cd03846c8006080045d01beb8803208016eb001b1c80eea22d7800860800c73009b5c801c080d603000474806e022ad8001c0830031000120804a08004cf0b93bc80340802f6f09ba548080a71f7c001ebddee8000a08002930800493006a1501740804db1000d1480a4080a0b5000b4480540800dab03bf8c832a3d0628004c03a1d001141409e8007e0d2ec40116d970c0004c0800c6d422f58806008002e72d061880fe0800b6520e81c809c080028d0d46fc805a080133701090080220815f970001d4808abde628010e0218ac004409013c001c3a1e4400060804e1d001bc08056022ccc00309edb8400363e346800a60809167000ad480989bc7ec049204be380186042bbc001808023330b91c4801c0ee86c0014080bfdd0004dc806aa3e7f8000608016af007e3c8050080154100118c814e27a590006608015251051448018,
  0xe2e5800040815a2100144080123df734003e08b6ce9000020801c0325c800120804a8f022ddc801805cc7c008c0803d97004b44801c080006d03492c800e080202d0007888274080745d0009c0808402770802760800dc704155c802408016e511493c805a080094d0249f0800e0803eb9009d4c804208942c1000050801206f65c004801ce94001e080dd17002bc0802a3689d4015a118f6800f0080019101519881f80807b2b000768807808005db0047e88006030bac0020080a5df008df4801e08aeb1d000050800c07134800480a586dd0000088088080006d080018d383ad9005408152c9000bd080500801aad06ad3080400800e09001170801a0805c1d01102c805402d3a40048c0a01c006c080107b015f34803608e82a900004080ac01aad805360b92fc00340db90c001e2a24480036399a8c0074080cdd30009ec81026b998000520801d99000a14800e080011b08003cb0536c10030,
  0x8000674507e0806e080582b00053c80c65660d802f4021cb0002402fb4800f4085491d0000608062037054005803528c000c08019fd0062c48048041c34000e08001cd015958800408056ff0040e0816808007eb1995f080a275309c003c0802e3900063c8102174f9002ba080068305918c8030082b08500083c800a042d98003808006f1020278800a01c83c000e08068ff0008c8800a0809d2d0039cc81400f016400403d3d34000808013ed0a245482b6081d6510005b8804208006ad0346d481c402d28c004208014b1014728800c08000b308003d708c231000a081a9950000b4800e0802c690007608072070d6c016e35432000040d36680056152224001c457704004e1000035d8ce5880143704b0001c081c6c70010088066080003b080016f08828502420809a1b001e6881e60801b31005264805805de7c000c08001c102d9848006144df80072080025101527c800e,
  0x92c5990000188012aca34c00200800ed500fa94801008000b5080020906e2bd002a7817a000de37928400a818cc3c00de07b438004a09c01c000c0800e7d00fd34804608001fd08003f500c4e100480812b810001b08044080025f01eb1880762bd8bc007a06d8f800dc0801c55037f508294080001f080025107f5a9000e080020905cfd4804201ea2800d20800d8100196480dc02a06c006c0808fe100a59c82ca08069a30034e08020082569f0003e0800418367800180312780014081f4000d0353220000204e00400b4081f553000df4810008000c102e1f480500bbeec003c03e3a40088084caa50000e480260800251037840806c08042c50004d880480801b2f046dd880069a49fc00480800aab0bcf84804ea407a00004080044f1e730880960801aff0028ec809e0839ae5000410807213eea4004e080201b045950805808006d90d908080020801ac911d0a4806a08eb7a70000188084,
  0xc3c030000c0801021356508803c7e74400062080899b001a2c801c0852cd90000e480960bdf1800020800ffb13180c80040800925887b8c800e44441000180a2140002e080035b00483c808c080332503431c81ce08076c3011210820a01a3bc001c01a784002015d804000a0803b8902dbd0802a08107d1000504807e08001f70b70c0801e080501d004e0c80320801d3f001ae0802802e95000964e797403780823d9100050481580871f630001dc803c080004708003fd0636050016080020907c020802cb09fd80070080040f087f78803e096a1c0006084ad29000220805a08025010dee0c809678c8c0002e083bccb00051c808a080c037006990803c05242801040802ccf0021b081d421a86800300f9f08000409da40004e0801a7b002e2c806c20418c00ec080159101eaac80280624cc00b43895bc01b85bd0e4019e05a430003c03d4d80010,
  0x80003508005db08beb1008408060df02093880581ccbd800260824ffd00035c800c133ff4004c08120df00126c82720808ebd000238804c0800bcb002d0080440824cc10009c880c40801f75034890809001f6b0000208196d3000104803a61f368002a0804b250429b4815e1bb90800b40803c7100faa08280080079f163aa081b60d392c005013e794003c0809deb001f24801660fdb0005c023b4800060a14bc000a0811d110005b880b0418358017a79ed1c003a08310e10000f0806c0b8ab800c80800a3102379880040800d21015960805a6d790400f208826d5000088803c562c70025608b08c00260d248800700d8d680014083810700067080247385d8002408000b50b188080366f6254004601f54800182882b8000c05a8400060100002b413e8080081124f000420800ad995a9f4837e0800133017dd0821c617e780034,
  0x33eeec005a1a6d000044080154306f358802808001af013ba8800c082a2350002d0800e0801a69029fbc804e0801b9107db58803c08fae0004202b57c002e05520000726f47ac00d80800b5d00b664813a080035f064628812608b42bd00005c82a608005cb0051e08216080309100335c8018108a04003402001c000e02f68000240829d800347ad8d000423d7e2c0018080036d03a3ec804208045f5024eb8803c08012790365a08066080753b003f84810e0800017080033710c72900c8097e28005e0801a2f04d16c804a084a6e30000b8804262579c0022080246b005e50804208005658f835c802c0800c41070714820266d4d0016405934800060801dc5001354804008002b3d1703c810808555e30000848354080085f05e35c8008081e2a100007c80340803067057aec801408008219c8e94811e031c680050100006d042ec8808e08518690002c48008041d34001c100009d073824804a,
  0xe47400018080041b20d890802a080b63300814c85f404e2cc001827dec400420800377021aa08040322e600048080481d000e10800c034bd8004e0814477003a5c8072080074b00964880d2080465d0006e4801a06ee60001e080006103f8a4804808035a1001ad4803a0804bb30079e080300800eb70120008042098c4a300000c80240256d400b408001d3105a2c80020814fab00026880060802831000784802204240800086e8e080130087d4b3000108840a08008f502a55c80520800095026610825a3c4c4c001202a4b8000408011274c29f0804a08006f14ae16c800a50a2b8001a08400570003c4807c0197f40078080021d08003d7016e25033e80687000040414480002080bdeb000374802201b7e000020802669004f4c8018019fe400220800209019a8880d208009eb06473482905e369c00880803e09001734803c9c1f44000eb2cd00005e27c4ec0048,
  0x8023a70007e480c6037b38001008001b736a7e8800e08005cf0070c4801008035650026dc80b4080099bcc074480180801ebb0027cc801e080008b08007e10263e900540806719001ec0800c08013272bd598800624785400a204bb8800423d6adc00ba08ad20005604135c008e3fc2e80012081093d00021c8026093bc59000038800c0801faf00b450801c082d22f000228803e080f4750025e4803408013ed04f044804843176c0008a11e6c001639e4a800060800dc900a884805a08002939c4a28800e022c940036080063dc57220806408001610800283015379022213f1c401080807973003a1480660801d41001158839008002691cea98807a082a9010008248018101ee400729166f00046081e20f000e1c80440801433010004800c0312ac00a008002f9004e5481e803212c0028080109d077f4c802a080683f01f7d08024080009d021d98802408013c320ece080260789640006080096b0022488024,
  0x1488a8004a0802c35001064807c0853c290000e480300800577004164801808019a30013148042387f48000e080235306b30c8010058df40068081c4bf0000bc802e08000b33c72608020080127d00fee080a20a5a2400100459fc0090045384000e09e9c0003601e88c011416ac840078069b24013c0800e5901e15c82f40dab7403560d0b700028080222506be2080060826a8f0007bc80020800151080061700b531000608016cf00121c81564bda98003426d390003c08011690244988044969dd000340f31c8002a62d89400aa1872e0002e368f1c000e080e375000358804e08ccaeb00005c803a107ef8003c080472301c020800caeba48008c08024c50013d0806a0f324c00380806859008d7480180800e8f03ff4480240804bbf00d874803a08173d70000c08080080166909c04082fa555f04038405f0a4003c07710401d4,
  0x80134502c4a480105d009c00620801003030b98811a0b496402a6080e7e900012880b208037a30673a480200cf94c002e080015d01ff388072789d14001a0800281007930800408003012b6188802a80c43c00540832a8900015c806e019c1000401f6a1000a808042850003c083c21800017155ce4c09408016af0a3f5c8014071ffc00123f87b8000a0814c810018b480140c8dbcb00000480067a1d00004008000f10800463051781002a10e0b400080f74fc014a2803d80060032b8803be082327f0002c4804e01ac70004808000290800047815fa10044080413b00147880160801c550010ec800c0803e41001a1c80180800755400c14800208000df0d67e08066080c3b5002794801c21e81400e69191500304933a6801148a612001460afd3c0030039aac00760819e230008e8800c0800cf10d7e5080384c3fc00018043bd0001c0cb4a80018,
  0x80bc330001a4806c0800347010164801e0d8b10003c08002c502b968800e08639730001fc80160806cc70009f08026082e4b1000124803c0b4b5c008404771c00e40804d27002af48204120ca4000a08004558ad14080480555f00002905c6c00484a8b2c0244cbcdcc017c08028c10042d48150445da4015608065a500043080e808001cd08002e3008881004a5f6e84003409aefc000c080042710209c80660283e00026c78bcc0010082391100063c800c02439c0044b56acc0016258f7801b00805a5b011b0881461559fc020e0b25600060100001f0b45a080125b578c00f00801f0f002ab480780800d130048fc800c0802d9d003c3c805a08017c9249d20809ea34414005402345c0016080179f241410809e0800d8500551c80300a38f4008408246a7000fac8016400800000608066eb000f3c800208088fd00eff08034021438000e,
  0x80059f0a162080ac0801357000c488026b539b4002e0815b1d002a60802a97ad24000e0800047080007f0697910024080696b000988803c87edd0000410825800bac94bcc004e02602803b0080ad4500056882b208020690031fc835406840400043da0dc00382de87c001c08006fb005acc802602c3300046080244d0016bc80123e43c0005c0396e800340800d8d0016e080068ae13c0006142128005a126edc001e389ec80038080620900b7e8801c080292305679080020800fad00fc1c80700200dc001e0afef0003801d860001608027b3001464805a8dc480012209787990000148226063c90002676a234002404244c0004080ea110060e480c0080b6830020948018073eb400080202b40382080047f00375080aec1f25401f401f0ac00060a9c40005208001b110bfb48038080548f0058f48034,
  0x800713002f4081440ec688008615f65c01b608000a702044080120801a2d0073fc802273fae8001208000a3066a448374080af57004a8c80ea08009c700ef48804619605c00541dd7d4000808001eb08004c101471d00040274bc0042144588000c17631000bc0806e17004c188034748ad0000808057e500046080d20801ebb033194801c08000c7080062f02b1650036c3c6d8003008005990036d8802c0801c8b02b820803c2a09f800dc2c397000140805123025f18802e08003b39e549481da080121f0b5fc88446086e76500007c82b20970e8002a08013bb002ef480340800fa300402c802a1dd7f80044084d473000310806c0bb558000a06389400320800a570015e0802a05031400460803bc3040f80805ac6f3fc00c81e012400120801105024d888028112038002a0967ff500000c804e0851e45000168800c083240d0000c08024082920f0002b8800c0ca6200020,
  0x8068c500033c807e0801e890021c0803208d7d65000014800a1b0eb80068080257300b67880780370e800060928e5b00001480220801475001a2880120800acf04f914803c0816f610007d48038080100300a8a4802208027770f2ad8804814392800260fd01c0006080035f005180802a0a4bb4066a08de1db000018804401f3100048080010d0454408034038e68002c08caeb9000080800c037e3800120aa02c000408003c708004c1009c9d005608015cd0011b0806408009050059e880928deddc003622905800160b151c005c08463030000a480ca066fc0002408009a30407b88036080238f000f24800660900000625346040042144298000408118a90025b080d2c92acc00e6435c400016080041b00c954805093902c005868361c002408047a50016ec80860f30d000e25994fc0042af4bc800323a954400c00a39040142,
  0x8082cf0015308258080002b414b40818c080051b0036d884dc47ea9000542c96480016c186e40002080002f04dab8800c0801ca5155200803008dfe3d0000208046d33c8c002451ebbc000e54a2b0003ad791b40020080c6a1001294806a01b4380014bbeb000046088808d0000248002041410001228bf44000408021fb004a7c8050080d3400161d06e800060800053becc74807a0808065009b68805a0b93ec018c1e6adc00e808149e90000b4800e100007f0cf340822c02d8e8007808012790423d8806212a654000c080015d08001c9027d6d001cb9c664002c0800277010e4480100821211000504801e3fd53000781a31c00060071a000090100010d1835a0811c04449802e629cbbc00620826aa30008d88088070d5800540802ac5009ae08026019a14007808003975bad74801c081fa350011dc80984d5d3c0040,
  0x80224f000b30800c0cb5e8001e09453400720648c8007209f4e400be080707900ff488018313c0800080e7748002a13484c0070080033b080034700e5450006080011908005cf01fe79001e9ac98c006608001cd3133b0801a080395b00104c8010789c6c002c080c04700077c801e080e39f000418802e0ac62c0006ad598000446f8d98002e080c23f0002648042904908003e0860d5500005c811e5fd06001ce038964045e09c5d2100000880540801d210067a0801605546400860800ce3008de880de020ddc02341f2be400120800ffb0066e0800a0690fc000608165790000c08060525f00002c0b937800040533a0002008000b3043de080100300c0004402d598008233878400c23d9450006c48dac8001208000830bbedc8018085367d00002c80120bb8a000160b3c640096080022d0179b8800c,
  0x19d3ac000608003d10c78308078082de2f0001e08062084623100003480600358e40010227f04000e0800655003820802e4f095c005a08030290071708002027794008a08a7c05000028805408050a101555081c803764000e4080004f821cd8802a2f948c015408002230de2c4804408504c0016039cd804a6080368b006e8c80e40804681001634802208001af113970800608087350138fc802a080016f0800409016e91002a080d5910007748006080a3e50005d08042b669c400141d201c0060041ec400dc08142370001a480200ef5f4005a0801d99014648802a3e1814000408002a104869c80aa1090580004080041b022260806c08123e9003b88804e080008b0528e4802a3710b800200b3e88004802ab08001239145c00ee080b7a9000ac8813a9f6e84065808005b3566cac802a63baf0008a02ed64003e0837c1f000140808a0873921000134801e,
  0x8001d3029b2c801e6b503800840c2b50000e7e29a4004c16dc94006208006b90035a88036080205f007ccc80280894fe700006c8032406828002a1a6704015c1e438401ec4128a406362763b80042127ab4002a0808617003fd0800a025b54000c0800bcf731664800e0800a8b001a38803607b75400160435f000180800dc90013e0801808a418f0000908066080143b1b2e74806c0d635c006e0804f6303bdb0803a0800419095484800eb2e7a0002e0800e350f003c809602cf880020a514d800b206e334008a080010f0103e080e608001cf0800335007ff500040707940002654d58008a08050fb001ec4805a080080f057ec081d20866e21000114835601e950020e6ab024014408249fb00015c800808033f1001cac801869844c004228aca80036080172300cd848004a52754003601cfc8000c0800989004590805a,
  0x26c4c001208c3400012080006b057684803cd05cb4001809be4a300000c804208058a9001b30802a0803b11024bc4804408000b3014e24800a08001a511aa8080780960f0000808044bf0060808016019974003c0403bc012e0800b47016d808042081112b001b74808e08002ef008160802001d320005208048e5018ad4805608003290139708040052c500006019e24000808007613c965c800a082aa27000120807e0800af3adefa48012164580000c697c680008023068008a613a3c000a039030001e020d3c003608004cf069f1881a00801d0903b3f8805e086e16500009c8036080064109ba608096080020948b43c801a0802d1f011cc08058037ef00066c18aec035c08227ff000afc81b45c64e400e402c34c00180800a3112b25c8006c443a0000613ce6c00080ffd3c002e0800f6b008658802008021f100129880280801f390198488012,
  0x82a61c0012081752b00012080960800a7f001b3c803c0800a490a07dc80140872e5d000164805808000fb23f58c820608009a3027328816e080d7a100271480961209b0010852fcc0046203127c002a0805bb101991880d008004b10036d8801208001c105d54c800208007eb5536608034d9efd8000c08211f70008a0801208d9cc1000054801e0800a8b083700801208001af09a68c805a080019903b9e880489aedc8000c0800fb3010080805a13e6b400420800139043788800c0800511024b1080a20805d0500309c801a08006a17fe478804008d402d000018809e080305500527c8028080365900231c809e0800f4f0014f0804601e4740018085165500005480bc0800ddb007b6481861c7f9002f40bc2e8002830f648004218b22c00724670700096080073700bcdc801409e16400f0142ed40010080092b02d7a480120824c53000918803008016a905d9a8803c08001b100b04080841c7478002a,
  0x42e8ac003aa7aa38000c080032b1c9bc0805a021f8400180800a9f00e46c801e09c9600032080124705642c80d6080321501d550800c08027950b78b8807a048a8400420804a41028700802208175850005ac80b003e50c00b408198830000a48156025c88028808007e100941881c201e41c006a0841b0d0000608030080010d08002c500e581002408006d3022818807a080719501abe481ce08006650025288088155aa800720821a2b0000e4801a1a8a8000160800eed0023dc80842954940012080018500b1a8802a0803ae10005048012080007124e550801270b654003808007cf0028cc803c08003f100632c80460805f330093188018080403102e0f8821e08003f50947b4820a08006552d785880de6b1ecc0112569e9801560800b8901269c803002b02c000608001391fef608032da210c000a085d4a50000a8801e1e2124001e0b74b0000808059f50200e0801e47134c0070,
  0x819b9100067c802236b058004a0800fa1001f0c802408133d3000f34801008007c904a934803c101c4c00980672f40034082a30700005480a40bebc3100000480d8080031d004ec4815c302444000a080178d006528876a080062300f2bc801e08889250000c8801c03e370000e08013d5031694800a081bce3000c0080380800e591c04f080040800dff0027188014025de000760800d8d06a6bc803608002650314b88024080038f0099c080300801fb500de60801e088c2f9000024800608ad9e70000188092091ab400040ab63c0090080233309761480660800f6757c600800c080003b080016f0c913900060800061080018516ff7500060800ef90132f0800608097510003848062033500000a080010f0194048048080af2b005d84809e5c38a0008408008598091e880e4683ab000a608007730b484c819a080ba4100067080ba080315d00aba4837008169d30000b4813e0800f4d201300820c849488001208022bd00940c8004080095f624f848038,
  0x169b90055a08e7b400b4080445100084480160800e3b00ba18805cb66a5000600818c010003d0801008003e525ec90801a080074f6f064480480808f1500461c801c0800ceb009bdc801808a27c002408007ebbead0c805a044fe800500804459000938802a02d72400160bddc8002608019fd006a64800a02cdd800080803e630497c8801202284c000c08008ad0217dc801808014e3002264803c08000e9080018d09619d0012305510002408062530034b8800a223eb40042927510003c03ba4801c208045f5009bf480680805bf3012d6c81363704b8012258e8bc0060080062bb0038c80540800a93005bfc819c881b5c03180803cbf0269348048080d72100041480542b80240056080abc500016080304803800012080010d1670ec8004bd495c0056050d98003c27727000580800611004980800cd1512800369454d4000e0800281666aa0802a,
  0x917d1400900cb76cd000004802e080015d08002f5076f21000c080049d0098b880140794e000241f81a8003c0c1820002e05358c0008025cf4001c07220403aa0800acf9b27f880181d1c68060404d19000142d3f58001e5aa9e4004e0499d00048081047b0000e0804608106bd0008dc8066081c41d000108801886836800140802755070730803c08026150b4538806404e150001e080109d07ee1c8002085ee670000508064023d480008080025f2321f8801608001cd0800293040d1d00300818dcd00048c80240e6cdc003c0800cb90e8ac4800608000899150008026186afc002443d7f4001808010fd0014fc8010081ade300009c8032080ebed000e78806a08009c79df3148030095e14000c06a98c00120800e170ca158815e0800bdd0035b480480800dd3001d24803401bb1c001430784c00460803481004260805a080022d00992480480800d2d0016148306,
  0x8026ad04e308801e0800347080042d00c13d000aa2f7f8002007b9280036021844037e20722000ba063644002e080038b21927080360618840084251dcc024608009e300219081140573d800661a6ae4003001bfcc00505b16ec00340802231001eb48002080023b080028d010f71005202ee24010e0820d010003308054080138b019158800c0801139001590808c0800745b80bc8801e0801a7b004844800a080033d01bcd88008080a9fd0003688010082602900031880142552f00036303db4000c01df9c0046052da0002c01b03800107683d8001408008231606c080bea39314015e1096b8054a0567b4009c080b7350006548258080023313d90480020808a41000548800a0261e4001a0807b35006d40805e177f24003225b26000069ca91c002208003df006330803804706000400804fdb02fa60803008001192e0e008032,
  0x800d3f0fae9c823008012fd0105f481020c35a8003604b12400168a768000aa580e14005e5f6790000208227b1000eec800c08282c0006087e1eb000058803602ca8c001059d7bc00420e2ff800360801795004eb481041b19dc02f414afac01c60800c8906d4d0805608016bd0e3fa48022089c3fd0000608032192b54008208001252219e88072080024102e974800c9cb3340042080c71b000258802c0e9920001ebc9584005408004270da9d4804805611c0016080003b08000fb0e9881001e0800b9905439c8096080266f0031f881ca08005d508a3f48058082525300009c802c0835759000094802808018d901aa9c806c08000890f47048032269030004608000131dbe2481da0800a7b002f708080080341b001f108012761344007c080cf19008f1c80c80d4cb4003630fb4800fa08001910edb1c80240a454e900000c801201b5b800620803577001cfc81ce,
  0xd55180006080abd3000a0c8022080082701a9b8800c0c3f9000fe0fc82c02040632b4031234e248032a0800fef0880048084080c71900013c801608012d1012600801e5b149c0012c3b160001a01b80c005a0803637020a68806608031f700de94803037e7e4019e0323b0003a0803899000a8c800201ee48001c3517e0002a08000a308000b50ac075001e0804be500039080301a3d30001203828c003608020470167a0809210b0ec0052080d823000708803e08007e10995248070059afc0030357b94004205a678002a082a4cf000b0480e40495cc00240809fc1001344802408ceec004e08e1d000360800dbd116c1c853408015cd0037ec800e0355a0000c080556f002c388004080025103c0c0801e0824701000ef480420861000054379c98003208008e90062bc805e0857bef000048800e080727f0002ec8066083fd37000110806a,
  0x3e988c01d406ba0c023c21d00c008a0810181001328803a08000678747f4804a080975b00068080102b296000840807a65000cd8801e7b43740014395204000a0800b6f023a60802403be38003c2000007db336080200201200030758380000408013d90015a880840801a6b001ad0804a080783d003fdc80420802e97001e8881307f79b800320977e4008408006fb01d20481b008004bd080082900365d0316037b00004208003f1042bdc802a084a0800328160140016080035b080049300457900300812b3500025880bc12dac000fa080008303fccc81fe0802f570062d0813802256000029eb3c40064081b9eb000d748012086d1210000f080540863ef500004880ae352a94005c05891c001808000ef08002dd0316050018084c4f30002cc8010548754001e0eb248001e0d6e3c00260800be16f61d0802a2d3614007208060bb0045588084081b50000c,
  0x808b5d008bb08200080010d0773b08028080235300108081e8080df13000af080480c42e00096050c9c01005afd8c00b00803fad00059c801e0817d8900117880360801c270009dc800445a94400060d963800060c090c00ba08023510dbb288072080cb29000c3c803832350c001c0805abb0003b4807208000e3030b5882185e4d58015a0a44b40024080080f0053ac800e08002b30100608088d6ad30025a080f23b0001e4803a08203d1000168800e04141c00720800af30228c8803408005ad008700800208633590001b4813c0800107057264805c080388f024e1481800803b1b00129480540801e710008bc8040080042d0036cc800c09194a100002480a808233b70001ec800c0617ac00060815a430002588002080076d00d0e480780800a490064fc801c08008bf00998481560800515006b4080b008008e907a4a0811e0802a9d02139c8026080219702cb88809c080033d06d460824a08009c70b5f7480385f314c0130,
  0x802fed051aa4832c0811f590003dc80b2083252b00034880507b9f580048080f1af0001e8803c080006d029560809c0804ded00158880107a02f800385816780022081de2100027c801a5292200004088e3f30000a8800e080831b009974800408029bf07088480080801b3b0016948016076f380060080127d01e04880720800cb317b6748042080adf90016b08078080069d00efa08122080e02d000d64809a081cc0d0002288228080011501681884fe15759c001e2ad7a0006226b31c00340800f6b001944809208000f1080028d021bf1006008084410008f080188e2d6000065d6a0c001206f7f0002a0806c8f015ae480c604dc50001c172c08004a04d87c007e080015d31dff88040080119b013a2880ae39cc3c000c1ff2840062349d500028096540005608332ad000134808802351402f0055b44006c70687c000c06b2ac008a080e1590078a08028,
  0x80035f0bf2fc828255b20000280d45b0001a055504000604e0100036096e3c00360867c610000f8802402db500028080026b5b5000807848a0b0000c042888001297c644001408006490064e48004262734004e289a88003008001250381d8800668ec2c00120753d8007e0f6abc00ea0215b8031808001190800313038fe90564080002b06b190803205d22c004c08003d727450c801e08001bb085ae88020394d68004e8aa1ec00167d6970002a0801bd700150c801a08075f5000488802a300904002a0c514000422ef43c00160803ed7001650801427ef7800601c88f8000c20b6100012080b93b00590c8046ae2ca0005c08002ab2fa698801808012fd0051f8801c027e40007adc29c4005e2a93f002460832ab50000b4806618b838008c08014210183a08240210e60008e,
  0x8005f304587c802423e5fc0030080377f004fa48156080095f0fb10080ce0813f030038548048028e140070083096d00009c82e2078c90011626daf4000a080007f08001f7107611004e064a1c00a40e9bf4001e08001a34529b0800608493e7000404800608d98a70000588018025388001608001cd00882c804808003c7014b44801211311800bc0802065000830808e08006f70eb53c817a08018550017a084340800bc30014d880b40670300040080065b010f50803e08007cf0184fc80120809b630021b0805e08ccf4005a080690b000240800c0803d6f0004988128050b18003a582864005c08383d50001cc801608000f108002e7019b01009608001397ff62c8044080005908003011c46fd0030052a14001608000c102f940800e080023b03f524805e0811eff0008588032485d040054080250707139c801603de3000781995c00032080002b22271c82d6080025f0766108396080064101cd44800a080020b01821080b6,
  0x8064c7007ccc800408032ad003d14813e0802b27026250800284e30c0060371ecc001001afc4001e08001a50238b0801e0800f0b001a3480246e463c000e0800a75009df08028260400002c030628001e05668c00700800599005c1c810e08000d30348f0830220128c01bc08021c701706c800a080097780676081f281a0a40044080892d0018ec800a43d460003e0233b400ee122f2800304187e8000c8b35300002083d7f900005c801e0b54300030080164f032d7080cc080083f00ad788004698a9000a46027b8000c40be9000b844c880001806b6d00048764340006208051a700038c804811cdc4002e08001250130b0802670381c00ac04806c005c0dd9a400248dceb4019e085d93b00007080481f9f600150a11d0001ea06e1540062080138705037880045253600006,
  0x800e7d006308809a0806e9f008874801e07f458000e0803e1101181c8034080204700315c80329130f0007c2269c8003c08009e30cbd60808c0dd078006608004250109b480160853b55000030807a08002930de17c80180811b670003948016080092337f140805c02a998001c080083f002c1080486b70c0002a14469c0434080b14d000b2c803c080b8c700634c803608023a7041ae08184080033d01f1e8801208019930015548002272210000a3030fc00300800097080009d01e8ad00fe15548001080808f7100301083160513fc0014080188f000c14800ca4d454005408095e900119c807609087af000030802008062950015b08010082cf7b0000f0803e080011900d894808e01a17800420ca404000c08001751773b4807e7304a00146028f0402b89559ac0004080023b0814bc800e076cc0001008012b9017be080240d5e5800200802e5b000ae8803a080048b00657c8008,
  0x864a1b0000488026083217300028481d808006f7a4157c8198058374001401f394004e08016f70086d880220800bb712237c802602ccd80010116f880002085f6dd00006480220869fc5000030804a08001370242ec80180b41e4003a0802737056658804a0800f17005c2c8010179f9400f8516f340354c35adc021c084efb30000dc801808010f3001d5c81b6080391d0007e88058080014b00bec88012080e4d3001ddc8098080860f00a76c81180803805001a7c801e08000531b3ca8805a0800925168e4c801467a32c000427339c003240f040006c3bb498001617b01400420804819000e8880300802ddf0212b8801811e218003c0801aff0012f0807808001a300f240803c086f0bb0000a8800608006bb01f16480380525ac002e03bb50002c0bf28802c20800b2900a35c82120809e6f000410816c08000fb1a8cf8804a211bec009a132ff001dc083a5a90005d880d8,
  0x1160a80024080133700116080dc01efd800203a0f48002a19efdc001c3e736c002a089a75d000048804208020ef08862c801812d8fc005008796c7000034806a08d1165000060804a066214006c080090500f53c802a7115e000be082eab900044482d808001c9235a3c80640814b7b002d3c802a0802501013b18808008145630000c8802808020b105b24883960843b1f00026481500321e400060800a6798535080200803acd004b70802e0f6ad4002a08001012677808008080023308005d100a45100960801d7500755c80720814d730001608010860040005c557a08004608002931811f4802c0800d0100c2cc800409d895b00000c80840801c3300245480260844eaf000058803c080149926411080060d430c01080800373080059300bce500ac08018fd1a8164815e0801e6d0a29e08214049ba800300805453004c6880f808a6e530000b880cc080fb75000d90803008006a1009650802a090ee7d00004c801c0ffb7c0036,
  0x808911000f2c80060800841002ba8802809b019900001880367cfc7400360890d8d00003080200804d9502a1f0804008009ad003210809221e5c4003a67aad8044c02264000be08012df25e78c80060819cb100040880600e4cd80018083bb7b00004881aa2be0cc00b0087c1c00a20800f7f002a70807e08148990000c4804c09d3d1700000c806808046250032548082053c58002a080115f20f094800c083cbb1000054802a0800665003d0880360800f6b004af4804a080d26500032880d205f35400120816e9b0000a080040800137080028300fa99000608008831efb04801808043b5005ebc8014081090d0001b4800a08007d308b9e080f80d64900076080062f00828c803c08001a508154c80440801835018374811a0800a8103e17082140198a801dc080099b006fd082dc02de3801620800d8500a96c800a305fa0004e395d6c000608048e500187880482bd748000e08002c50162bc801003951c0002,
  0x804bad022d08846c08000c508000ef3856b100ce080b281000e148016080004908001670e30590012078e94007a080745d000af0801e080134500cdb48018080164f0026b480768baa48001a0731b40024026a64000402340c005a027180000e0857f0500002c802e080d567002bc8803c03ba30000e01a5dc001c11bee400c602f370002a13b6cc000e08004cf00cec0806408158930003d880140a12daf000010842c080f047000188803a64008c0048039bdc0030080102b0a32b480681c888c003c01b034002e080010d028d70802c080254b004a088030103b0800060b73bc00222688480122080650b00177481ba080370705991080a4088b68022c08045d90006f080320815647000394809402e7dc012801a1ac00164a2518004843981800080806dc1000898803601df8c0078091354000408078a100036c801808002f5004e9c8038,
  0x80078b160978800a080065b448704802a08003770073508066025d4c00f008008f9056bd481160fb1f800c672a084004807c54c01ae080013d09d0808140080002f48df00839a0805f6300036c805c080e2030063bc801808104bf00013c803c0800e59001a6c806a099ee8001e01d79c001e08014d50f5d60807e05490c005a080092f0c1110802c0a1bf7b000008801201af8c00340808ef7000cfc803c080179f00447c8008080033b05c7a48024140a44004c104d3c001402737400d208013270165c88136080664d000b948006080018502e0e08002080cd3d00025c80160800b6f608a30803253c0e4001811defc00720800337021bf880100801069005dd8808c08000a308004eb032c010100081297f004200801e0bfa8400a80812ab7003a4480e6088fe25000088807608431630000b4801e0d8180001208c1ca9000084803c20cfac003c025164002a0805449001f68800c521400029c,
  0x8026c3000f34800a05d2e800260800aed004fdc804c4623e4002408241e1000234805a0800be1186858803208554d500010c820e080926b000348801806d158005a08002f5a2b8bc801808931eb000024803280d11000420801c3300736c854c8f86e4003a0801a5101e2a0801803a8f00066095a29b0000248018080337f025d9480983a7014018a01c530004e019be400120800ad901545080200209f00010080eb390021f0800c0237a8000e2012e4004205b928006c06e80000040820039000ee88056427d3c0052080817d0035e88084b95ce000aaac0cf401a2b59a280194080b9ef009220824c01c49801b40844fbf000060800208193df0001f4801c2ee17400500da7f400340259a4002a03bbf8005c2f8990001c0800709b35a288050087215d000038803a0c20c4000c080587b00cbc4816466ecb40096,
  0x5d0c001ca080061f023a2c824003c07400104c77b4003608170db0022e0801e0801915000e0480081b8e6c00acbe50e40036793cb001dc0b7d8800a601dc7c0032028078002203de240080080cbd5000de4802ad35cb0004c08002f91053d88110083ae11000058820a08029c30031048004080094f00b7cc803808410330000ec80c40519b400121c9ce00024080112d08bb188042080003d08005030556a500440831ced000374800c08dfb89000014800408005271b80948026162160034e0801f510029d4813877bec402d0080828500148c801608002c5166d28803008029ed0b8b7880780805381002f588012080064d0034ec805a6c0f60000c08004935eb528806c08022bd008c10800608817c00b06b84ec000a0e1c30000808a86000a601d904003c080cec900066c80440803e7705f7a4802a0800b934ed34080820817d7300141c801a08661850002088036,
  0x80281b02303c806408037d5000b7c801e08250000de0709bc003e080d4270007d8800a0ab29401da08009eb2a9300803c16c7e8001a08046d300175480040801da701a184801408030a30005d480540801ec7172eac80e2089088006e1076cc006a2ff3e800f8080015b038fc8805808006b9054fd88206080183700106c811282bac8001e08003f51016648056080cee70006d080360e2f6c020808598c01d6062798006a04bbdc001408024b50b5ba48036036640000a08008cb06eff4802002413c00066def2000040208f8002408002510e7bd0803e080e77f0058c4800c0805671005b3c800a0800529006858806c09bd90003007e81001740811ff90003d8809e081a7d100008c8036ca38e00040040860003810b310002e4f563c003c08006c5570fe4806c076164002c04828c0030137d74002a8e70a8001c,
  0x82b28900044c801ebf9bb8004008039fb0446b8827e0800b65001a5c83be080fdeb0000f0809608011ef0c051c804409a8a4000a516858000e0805a7f0022f4801211ec48001208008cb0094cc80280831e1700026480383e7ebc001c38346c00667988400032107dc400180801b3b02f11c825e080078d004750803016f81000340531a80054080016f01ff8080180804c15015f30800607fadc00420800283a95540801e0835f0300027c80500471f4003a8a3a50000232f9840004057b7c00e6080af750001e882be08020ff025e7c81260800b51187eb0800a08003a1018b9480260803b11006fb0806a0800067117804802a100004f080008906db79001808c0e8002408028bb001590807208016691333d4804e547230000602066400960805c4d0003a8808c080008904610081c20809bbd001ad4828c08001df0685ec80020813e8b0009a0804c080025f080045500a069016408001070bc500807e,
  0x80666100225c80188aa29c002a08122ab0014d0803809bf0000840f0a1801000800f535d5838836608015d7043f2c801a085795b000178807c080009d024c0080c008001d300f7808018a26c30006e2d962c008808013bb077a9c802a080110b0bd6908050337ff002e2080f84700049c810808003550351dc801808000a302c6d4806629176000161949dc000cda787c001e090a2000620805c890003dc801004f974005ab1829800140207a0001608000c511439c826008011c500463482860806f1701c578800608b3bc01ce08000bf08000e30c3841000608068ff00054c801401e934000c5667ec002a08001fd08a6e0806402a7f800c00800c890311888108080a60300bb68802a08004c108f64c803009c1740240081180d001ca48026082d93700092880120800ceb00ae4c8012080017b0800257076401002406f6b8001e07adbc006a080006d779958806c3278d000b6,
  0x8001cf010a4c802402d75c001408165290000ac80061000035a6e82080181b0770002408008bd1032688018080229f00882880421f10bc000c0800f4f0624c480060b7e9000040800cb3006ee88002380a74000a08003350cabf08090080073701af7080480800061077880803003882000023b16f400720802273000ce8800408011152fe0b08050080675100c7f080220800089080014b051c2500200809b450003c480300bda76500000480d26f9958004e080cb9f00125c807208227a50010e8809c0a0eb00378041a2004ec0800c9d03b548802208410ed0003b4801208000b50376e0802a9ce1b4000822ea0c00ac080024b187adc805a08b1bad000030800608005932db5d4803608004071534f880140800e750af5108016080184d01e8048006080be5b000ac880663530c4002002df3400040a49dc0006051df80030090ab6d00001880d202dc840020029fec00120d7b10002e,
  0x9067c002408001f700e26c8018080108701768480783e5fdc0066032ed800220900b4003208002c500da50805a0803cb5054f04800a0802b55099f18801a08002dd055c1c804608001610203288014055be00066080629b0012048010081911700009c802c2769f400a00382ec0092080b80f0007e8830608003b308004cf00b78d05100800a1f0133fc807e0944b00006082fd350001548016080120d272aa8806c08000df033900803c0801ec101ba08802608049970207bc800c0805c2900346c80940800653003dd480360842f9d000330803c08017a502da688012084d5b500021c80300800c73001a34807a0842ca10000a080280802ff50017708030069f30002408010930015788026091304005808030b901a874809808009f5039604808a08002831d5f88805e0a02a6300000c800e169790008808012fd088f8080b4080e3d1001a28805a064224022208024af005820828e0805123000cb4857608059990008588038080189d001b288046,
  0x93220800606f4de8006233d7b40072083e6b3000040808808008a50064b080320800dfd00154c80ca080003b0d76b880f00800aa90080e8804817362800d2080096b281e44808c2d2f54017809a094700000c807e082841100042081221a3bf4005e0800de7003060802008007e16711a0806408002bd0dca28804e08002a5007c4480180805cbd00a4f4801408007552e3acc807e1fead802b2080011b4bd99c814208026650012c0800c080496d00c6d8803ec84b84003001af6c00520818143000108801205fc04003e019c78008a434fd4005a08001bb0908c080e20a6ac2b00000c808c0a527402bc4201a400666239a0001e08000f13daff4807a91b5b0002e080097103b7fc803e0802803000cf880700b1708005a0807dfb000dbc80080807973002a94801e02375800760802e030ad424826408019db1fef3c82b2030a2000a20803d6f000abc801e0809f2f0007e0801a,
  0xf4adc001208000970add90802a11cdb4009609315003b4aa73780198080002b0db9a881ce02196c005c0802bf3000b14800a9df9b00026080210d12e8dc803c56818c002a0800293080036d016fe9001208006fd0c515c80226296d000d83f1b0000360801d3502658c80420828751000c30801401dfd80018086bf9f000038803a0800b8d00336c801a08106c7000310809684384400e808046250012fc8134099554002883e614001a08059e301e098806001c4a800a20808a5b000224803007eaf4009408003ad00d314800e080431f00f08082f40f29080340080524502398880480464280062080014b063d6c801e0800be93908c8810c080092b0254d0800608024290f860480422a62a0002002a520006a080007f045144802c37d11c000a0804751001f20807803ab90000808001eb009e2080840ce458002408291c700067080fc08efac700002880b8,
  0x80102b001e60800c06ad88011c0801c2b004df080a8575b00002823655000240800dbd107838802c0800653004f70800c0808eff00236880182ecdf8003cdad850002a4bd8f400040804dc90062c4805a0800e874659c0801402c828013202e2ac00c608002a1016258855e32230c0240c8d93400640800c0b3fdefc80242c2bfc001e0800053175920807209e2fe700000c8018080055d008d3c801408033cb00dce4801c01b51c0036080010d08001eb0a04410018066ff0001a02b904001805fdf4009a327228000c022e6000ce080316709d0e48022080050b0048008042100000d08000ada42fa5002c080472f02464c80886f94ec00360827e410001388036080006b02ed04802aa67b38002c2930f0004e080013d00eb248016080011b00cac8803808045d9012638801c1734600048081b8330011d08062080394d0030f4800a5a89b800241bd6b0004e,
  0x801619005f5082c40800a6f0035c880960804fbb02f05480de0800095634fc0808e081b20500026480f808ba2ab0000148078081972f000104805408684eb00002c80460800269006390801820d120001a081244b003a64806a094638000e0827dbb00039480100804fff00819c800e0811f2d0038008010080118100b9a0806671637c00f6080240501bc4886680a606770000088130aca9280032140c8c000c08004250e9704800a083ac5d000498809e02dc64000c01e704007c080205111f8a48006571e900006553c8c0048080786100078c808a0691e0003208004a928eefc80d20800e570032c8800c0800abd0022c0802a348c1400640801d711494cc80320802b6f0086c0803a080fa6d001ecc8066123480004a15f67400ca0803db501885880620801aff0e4194815408080f500603c83b608003550b258081e408055f301a23880dead05bc003023034c001a0811c3b0002d8805e080577d001f8c8006,
  0x802cff00086480aa08005c94b0260804c53d8b80102a3b30c007a081a11d000cb08100951c3000d4053dc800a204e9ec042404a10c00560824d690005f0802808014a1001c2080020824907000574803a08052eb002aa8808008003b9018028801e0800841015b14801601d100000c081ed190000d8803c084d6e7000150803c0c757800986dbda8003603e59c0028080871f00d134806e08008150104308004094ed8001a08010f3005074801008001eb04556480a80e2434012c080041b2349e4802007273c003a77ef380006081f2e500008480c208004a90330c880882da308007e2e3b0c0006a760700062059d2c002a083f6801129a2bf404820801ec100c730800a5af024000c08051f70251ac800e0ce008004008008bd073ea8802401c380000e08008f9158014805402026400581cf7dc00140803491000794805a,
  0x8005ad314614802a03aeb001544a4cd80086d04da400e806eb2c00a8c5580c006602a5d000200806be1005290802e08041ab003ccc804a06a420002e02ac6c003806671c004c3c9c5400fc08039830007ec805a02d570006201e5b4002a057068000a07593c00240a8b6a700000c8038080064100518c80041fca1c004808000350e36ac81ce46bf78003e07cbd400420826189000118805a01cda401c6080427d00dc38813a0806e29000434802808005990c1e3c80c20804f1902377082280800f7f0d5860806c05d268001009e80800b4cb0040000c0800c0b7a36b88044080ce930049a08022492cb4002a08086e90001c880426d84a40002080f6cb00010080a6044064008c08003010c0af4800602b45000580800a9945fae08030b92080000c407418006006f3a8001a09cd1c0040,
  0x800d010731e8802a08001e707b4bc801803798c001403985c00220807edf00334880026bce0c00b8080e9d700060c80785d9834007e085b543000078801e8bb834001408005d500404c83100201b40036289638003c2fe350003e54b83400580fea3c0038042a3c0004080107b04da24805c08005951d5a9c80220731100036080028301aa8480500811e8700036480c40800a57063714819a60de5802e20801df9000a9c801c0800ad90064148036080230300c5a0801e046284002c08878f500002c8018083b4eb00046c8010361734002c540a040028080366b0293dc803c0800cf700d9d4808c078d04052e08105250002688034080003d080006d34e181400e08f2a7f00002c800408005810064bc803608005150071d080020807ba1003b2c800a058d2800180806f65001548805408007c34c5300802608000b321355480be0800e710029b880305815f8003c272a60000e,
  0x38750001008025e10155d0809e7a8bbc003408db4c00d20800823002c5880120808b0d000f84800258f7c0001c04a898009805ffa8003a0800c9144aa4481b8021c4c000c080195b014ddc804e0800a9775f340802e08000710f333c82d631f2d8039c08011450097808032d570e4004008001f32dc114803e01e8e0002816bab0001a03d43c001808003b908004690041d50054022504009008071ef0011cc80648a435c000645b9d0003e8cc42c001608000ef093a98805a7e6d2c01169c812801920817a53000e44801c04374c000e793090007604c494001e1ae158000286560c001c080032b0090e4814608021490007a08054082185700116880580c3708005a072ccc00660802285000e5880140dcee00336080c211005e6c80e2100002f06cb10801e3b3db4003c0802bcd004fec802a08209690001388060,
  0x80232f01476c80783e3eec003608013df09c21080366207cc0002080011bd16500803408008ef002d48809e080024b0540ec807276670800f60804243001784800a0802479028fc8804e0800e8f02bcec80680873a77000094810c08008c301109480120819b910005d0801e0dfcbc00360b80f80056071d8c0022080027702a0188026080202d01f25c809a7340e802700254880278836c38001c0801a69004a708054080010f01a8c8800808001a30179f88070035358003008c208009008000a70800191020dd900067ff1ac00c6080085d003f008014027db80024308350000a51726c002606ecf00024055b5800a00808225012378800c0374100080080160f00257081ba02fae4024202e348001eb47cf400240539fc001e08001c900a68880d2080035b0a11f48004080235301a55c801401da2c00160801a7d00bce88018069228002c,
  0x8d3a8014c0f1ae000364dc71400280ff5f4003801ce9400b2081181b000570802c0807db7004b08802808008592859788024080076d572ee081d60804799001c1c834e1c3be801e02a5798000a080375d07a07c80060800335004f3880620f4264002a03ade0003a080072704f58480420be038007e08002f508703c80080800d85232e8c808e0809a610003c0803646b4ec00504343e400120814515000d3080420ef35c005a02c078005202a42c002606aa78003408000531c5c00801210f8b4000e08000a3221e4080520825f150001bc8006080052f00a5f0806c080020b0be5a8805a26cb140006080d8250001c88006075c9c006c323d8400f2087dabf000050805e08009350650ac807e08001b10c514886d408e070007801a56000040587e8001e24e5ec0014080005371071c8052080014b03a230801a0bbe2c0028,
  0x4c64480066080036dac90548034080138b0013148020081e6e300022c806a080005302bc50801e07a01c00445b45f4001e080616f00035080700800be9001590802a0312b400bc0803b230008fc81180800f2514b284802c08c59a100001c805e18e46000e0080444500076085c8074f700098080121d0292a080400800ceb70cfe0807823c8b00042080af7500225c804a0802c5700128880460878a8500011480200800095080017f03037d000a080bab5000d9880200802443001508801004a2f8002c08000fb00fa408066129a3400460801f49008208800e0800cfb0013fc813c0801aab08c73c801a30f5200012080006108000715d952d007c080143b00cf248152080089b00532080dc08005930dbd08823a08014bd001af4803019434c002001cffc008e0800529002b08809c08a75370000c0802a095b8c000e066cd000300c49900058080123700c6c080aa0800269029be48108080115f02e1a4806013d04400b2,
  0x80002b3a781480620800a3100b590803c080531d0003e880f4241ef0009c0839e57000258800e1a8f34001c45894c001e7f6998002008006c5018d1880940cf96000d20b5c7402f6446290010694e5ac0042c6f600002438527800140804dfb001190801208010bb00144480ee0800e2f006db080c8150e0000b8087c45f0000308012080265901c0ec80b6363b0000280816cf300027080084e20e000767fedec0044052e14001e01baf00034082e1ff0009d8800e0800ac100484c801c080394d000594809c08a1fa7000024807a08014e300dfe8805a5679bc0354d2c1e4046008002f9033654806608003fd00522080680f8810004608025ab001efc800c0803095002724803c0802e9d000b7c80368f5fc8000e08011050101fc802e08000c5080023b02f13100a8080857b000300802a883764003202990800043dca4000020408bc0012,
  0x791f0002e08b42890000b480da080012505446080041013e8005a1fb9e4000808008f900242c808458946c00460800af1024d808042084e19d00009c8006080034700b25080b408020ed034428802608339850000bc8012080026b00ee4880040960900030080118d118a70803e0323e4024408007e101e954801e0d2b70004a080655f001c3c800a080031d008ce880a40800a670e3c80826805d510033608002f900648c81080802273014454809e153368000cd7192000240806f1100f988801602ec74001e25fe30004808000ef0214208026082e6a900036480fa080e791000a208002066ff401d408092150003748132087803d0001108022074fdc004e085e22b0000f08036080855d00a7f480740800257008f5c805a0800ab5024bf8807805a1b8003c34d00000301bf8e000160a0dac0230c067dc00905c00b4015008014b701d27c8028081ea1f0007448048,
  0x8000c505dda4803c08011a1000d5c801e0800647003a9881080801a7b002898804a40a75c00f431c7dc0102080098f019758816808002ab02c178800c34ad60000218139c00c6080ac4f0029f0801e080094f13a5ac800a4368c00056348bd4001008cffa9000024802c0830a190004cc80a60205b0015e0804325008dec84d8ce70b4003ca7e4f4001a0801655014fc8803c08000830213408028112470007aa9ea64007ed12100001608e47c0008a6a254003c0ac43c00f0080e0b700023c8054081568300046480420accc00016084d52d0000b4805a080084109d2608002080833500076480343e71440056483a28003a15669c007a080006508000df234a6100dc08000e901cbd880200806439011d08800ac3ec1c004e041988003e0800c7300164c80c40a214401ec26613c01ac4187a4036c742bd4001202a8a8000c,
  0x104aa000c0108aa000640811953000138801e06141c0012080016f09049880720812c9500054c8240080004708c60480900b6b14002c08034ff0234f4802818abfc00600816b3b000114808005e6f40060aba0c400900801583003cbc80d20804f750010e880460b3904008c0936a4003013e55c0084080c1370001b4815a1ed758001803d4b800026e4f44008a0aa20000d2028fcc01e608004250057508016080023308005db0132cd00d4080c4d3001384816608008db02d4b080720806b590038dc801e0418b0005008074a70077508024028528000a0806c3100bcac80121f3c5000320686d40010021294010802cd3c028413d90c00460196c8003c08025190855f080020f2fd400423064e800221ce80400180ab0a6500000c801a0800281020360804608005932a7e5480ce08398650000c8812c0826fe9000320800a,
  0x80038f033480805604c12c001014705400b4084364500009c809c080002b0df5fc80660802363012a0882462e9a3401d406c84c00080800c915abdec801e080446f041938806c5877100064089f22d000018808c72e950004238f7bc003645c260000408218b70003d880c80caca8007e08148ff00016480dc0801a2100216c805008042e300b0ec80600b38fc0118020c1c00f8047c44007ebc8808009a0800e2105460c8008080bcab0010f4804608003e502adc88012081a80900036c800ca01d24006c09a37bb00000c80020849c3f0002308034080e83d00037880bc0802d1f0005f080729ce6e4021002cc8401424a84880054022f20021864cdb00040080137b000ed08020bd96b00018242140004c22acb8005a080f67f00056480304e59ac000e1df548005208001cf036294831a821de000ac02d5280014,
  0x29448009e080800b00098c8024083ec4b0000f481c808018fd02e9cc82ec58c344002a0213a8003c08001150107d08050445c1001026275bc00ee0800059601350803c395c88000808000470800419034bb9003c1a66b000340309a800140800d2103200083340800607002aa8802ac44b5c001e1b2ec8002408001a503ef40800208ddac1000014804808046d5009afc80600801a231ed3fc816003e0940030082fb8100020480500800a6fa1c824800c0800bdd00373c800a100008b1c9080802a0f11ac00500528a402b20830cc1000248809c9b49b0006408030c7001458803602568c00480800a7b100c74800eb91a1000c008006ad0741d08066080011517d3bc80e2080033702e200802408031ed00b058806c04a0a000ba4cdc4c002c0800851007244813c080016789cc1c808c0804c0d00ca2480a2038540012407a298000807d4380028aea218000c,
  0x82afd7000064801608000e5797fb88002030be400060800517071cc8804852c138004e080045d009cf4805807d34c00ea07b55800c8022c88013c0801a8707128082ac3f97f800c61a95140012080b5af002bc8800e02aed400280404040044027c7c001e06a928002203795c000808ad7e300001c8012052df000a20bc200f000004821a08016eb06ed48824c080081500b4c0800e81247c000c0386cc001e084593d0000b0804c3a8798000e3e0c8c0010092d16b00003c805c0802543044c84824c082480f00010480b2087a0802184bc908004c0803833004b0081106ca42000100802333001740800604a16c001e0800e3b25ea98801e03471c006008000d3012f84801408a02cd0000dc802a105d000016080413f01380c802c029984000c9acc34001284f5c0004c01a2680086081e137000224806a,
  0x5eef0003808002a1008f208022080109300e58c80ba08008c36ebc9881084096c8005008d538002e05544c00cc08022bd00f9e4801a2697b00004072258003c080e287000ab080b40801a8900fd68806e098a81300001c803c2f9d4400060806ff70006b8801c061d10002408019a90100f880620800b93336dc4811437810400060814e73000bf080a608013ed0203dc80aa0802345084850809aae752400c201c44803240cf1f00064080032b03cb58803018b5c8017a0839b6f0003b48096082702b000c7880680806d93001a98804c08002e700c9c080cc5b67280192a311e4000e0801069005108801e5eb05c00428d8528000608091c901057c809619e7900036080283101ffc480061cb038007015df98002a08006d300d3ec8024080491f008ebc802c08def1f00005c80b808005cb53b5e481ec03726c01e008003c708003f500aa65000e1040800006,
  0xf10a00016155b8c00125a147000060f1164000658273802240801f8500665080be074454002406ed2400ce40af900040080004914c1f0805c0811129001a688072100cc4001c081801700045c812e080024108003e5019a61002e08017b900198c804463955401cc08009070127a4802a0801af311eb30801e0802afb0014dc805406bb44018208086ef000208805a081217300053c81680806f53005ec4804e02e44800706759a801caa04ee4020a080119b00c1c080041dbf68004a13352c001e083d9090003388010026538001808003710d18c880060801e8f000d44803208502a5000188805e1132ec00020802b4b0024b8801c098f7000660823f59000294805020998c00160800d01001278803c08014450329a0801e0800107022bcc806e0ae478004684030c01b6080001f080002fb79f3103020800fb50099ac8012080045d675ad88046080e68f00696c8006,
  0x10aff000b842e04000600800025080013d077a01020c0805e8b0009b8802808222a70006a8801a0801cf3002824801e080edbb000218800c30e71000525c894400062f41e000608519a0001209492c00260825a2f000cd0808a04c724026e0801b73000b4080b4080692900f8e8820042f66800a8082619d0003e8801e0f620c00481a249c0048d34fec00100801ea100c24c80125d046800181127e800bc080038f0152c08022080048108004e100516d00180800aab0053048084082a3dd00029480181008b4001e0236e800680db4280156080c72d000154839c0801271000bfc829414d904002203d578000208d353d00001480220800d79004230804e08447070000e4807e1a57b800200801877001388800c14dd00002e467ab400023f53e0009a080013d013884811408059990033cc800c08087c70054fc800c08001bb0a2534800e0806fe30065d880cc,
  0x800a6300dc40807805fad00052081167d0010a48012193758008c08131950001f0807c022548001a16c9e400363ae6c800640802e9d03d230801e01c86c005a2d9d200038080df3d0016108084219f0800360800b8d00641c800a220e1800c80ccec8006c4268c000c0088dc0009c3d835800dc64767000c20276440120203f6c03f408bb240012080026b08002f9011101008a0802f510006548012080011502abb8807e081095d005004802404f254006c26ef5c009608008530103808038487eb0004e0839269000454801c08003fb0800647006505008c41233c005e08002ab00a42880260c50fc006a0807f33002a1880200339c800820f3cb400c20801f01001580802808002cf0792908164080009d08000bf037a7901f8348328014a080007f080008b222f3500361a77d80004042f30002a1f0a94003601ad300140,
  0x80184900fe90807c080092b0a53a8805a2575d4002a0800773002490800c080083f080e98800c080fa0000629e71c00d208005d539d5f0801401f5b800400859c80062080ceb7006efc8078048304008429c92400d2080329f07c2f880220800955052464802c08000a7080012524dbc5003a08000c11722a8821e0785e402c4028744015608e3480016080351d01fadc800e088dd370000208010080030101f5c08014080076d02ff788024b49f10001c08019b1244788805c0800d0f016b20801c0888de90000a8800e083c51b00021482a408001a5149e748018080066519778480381d2814002e39d21800420ded14006ea66fa8009a857934001a082b1e300050080cc1686c801ae080429700135c807e0fd110001e0d6e840080084d040034080003d080039709603d04380804e79000dd48026080064101f8d0802238721c001e0801541014250800c08d70ad000018802c,
  0x852cf30000a88014580040000a08001f3042c54800208adb4b0000c88016080041b0bc43c804e4e67e0002a080189d00222c800801976c0036080b6b1000650808a080438d00225480820800133468ca8805a06ef040012041460010401a6f802760800a3105341c83880cf4ec001208003df4c693880ec08002bd0ab3a0825e080274d03d0dc800a0801d7b00eaf080260800e27532bbc80060f6358003c08013eb02138080160812a87000b7c802a080001313da008066080115f009c9c801e7f94b8005439b310000c0800e8703ee6880d4080076106e0b0800a080565f001674804e0800f6b0b5c20802c0801efd00f728801c0800a8b003d50802008004cd015b90807808002ab02cfe0803c9962480130080b4e5000138807208032e9012bac81500268d402220a3f80039e0852c7f0002bc80900802975002d7480061e9e48008408db50004e034724004e0850e7f00005880180d4728000c,
  0x801fe7000bdc80c82fdaf4002a08083e70001b880400800a4900a308806008001b100b8388018080122906cdf8805a4de80c0036091ced3000018800c08003f10375f0805009ffb0003a083363100017480b008007e104b1fc86ea080fa3f0007b88082080068307b0e4801a041c300096080ffc009a0807efb0008d0800608001eb080020900fbf50090080067901f14c804e08003a14697288006084049b0002c480420c8b9800187dbea8002c0801cb70058d0800608110c500103c802e0ab2b800180802b130016388098080127d01c598807c0802eb1015ed0802c09f418002a080159711e5a4800c1e467c003c61b20c00122c2810007601989c04fa042430028202c62c003006d49c004601ee40003001a220005a08130b70013748032053db800be08016d300990c806c0803127000714806e0abb48005a02131400040b7fb400620e78380058,
  0x80052902cf348042103dd000202ef5d0000c081db7f000098800a669b6400180802965006f0c800208003f522c13080840802d9d01f538800a69d64400028de5d00004083da800181913580024080112722e5d080240802da101dd7880725c6b8c0018080045542e40c802481483c004208109db000198800608013af003a5c802c06955c00222a89a000500f28c00010c12a20001e082efcf00009c803608016090ce5c88078085839d0000488048080036d1130288432080159108c664802408006fb002d3c801408000e3c31694803002f59c047811b6bc00120800dd5075f308026080909b0008e4800c8a2a14006408a1c7700003c8090d2129c00360841ca10000a88048080095935fa48802c08f47000306b347000462d8e14008c08005a701763c801208001d31ede58800c09346db00001080300802ccb0158b0800a08184130004ec800e0613c00022,
  0xa32f5401d60801a51006ee0801e080061f019b1c8004080223900c30c800208011c5000de880545b79500040309ff00006080067f0945b4808a02b7700024080163d00d488800e0801273004c0c802a080008b01b068800a01eb34006e075de8003a116ed405120801633001db0813608000470800151aab5cd00c60800f6701b858801a299f84003c0803ba500b944800405c67c007a083bb51000050803608004b10089ec801e3f61d8003c0a4d39d0000108054080032b188c1880be080004f08004c10b1d2d004a08d4e150000588034210330009208020ef020ecc807608000f108001f3048d210098086184900005080340802753017328800c081c303001230808601b07c00400814705000aec80240800eb1008a2480180abc62500000c803808001bb2c203c80be0818ffd000c00800c080010701399880b608149c50002b4801e1819c0001632b2240068080022d3e73a480a226c00002ac0e7c38066c08012410bd2b0802e,
  0x8018070017308096038a5c0012501e000022081c3430007a4801a4e2bb8001c4617900002093c01f00001480820800269856c6880d2362b44001e0800b29001e78800801a308005a08005270caf7c8016cf78a8001485f7f00082087c14500003c80c6080002b0b6340830c3e6b0801440367200026080051b156d3c8004401de4000e0a32100048080041b008020805a080d98b000e9c805e08007d33bdf908090080002913e8d084941fe988004e3b73dc000408016932d6c3c801acff1d0000409a40650000188012080652f00029480022db1a0001e019ff4000c0800f2500703c80e28a1b78000e4e51dc001009b15401160b9c6003eed6e48c00f003191401520801b65003f80802e09eeec004a0de1f0001008000b506b550804a080224f075b24800a080279b012bb88044314fc0004e3afacc004c,
  0x803a15000c7880300880eff0000488008080a3e1000c088058080044903d098808602e91c00240491b402ac0802a9d007d84817803decc014c080099b02b73c8220080013d01457480e00561c4019e080107b006a48808e0b0bec0012080e753004938803c08fb800020451340004e3bf5f4001001aa3c002a06bdf0001414ab68000a20682c000808051df004db480040800dcd31071c802a056028000e08019db07675c800a0835177000198806608002b30053ac82060802ec3064d8082681ee670005408026ef08764880140923fe300002081c608038cf0009fc834808010c100b2ec801208001910b14e080020800de500173c80700800ac10b85e48008107c240028080c2e300294c804e03d2c000621d37f40018162494001008018ad00c57c80a2081ec9b000078800e080233500d6ac80100803029011ea4800e32a890004e0809eb30006c480ca0800223061c2083c8,
  0x3392c4000e080e027000850800651c5cc009a1fb450013a0801ea1000e14814a085d22f0000f8853e05780400860cd700016c08012b51db1e880200b0fc8003a0800a1f003e4c80086e641400220800281080039702a5a1004e080112724b3f48030115a1c00140800cb3006e3c804804be5c007003c54c003c5380440012081172f000cf0801252e66c000808801c001e080031d15ed808084080fd85003bd88036085e7b100003480880800edb0026ac8012162378002454675000ce080023b007c2480120802197002db080160800373012624800e9f761803ee080a4cb00218481c2379a88044c08001fd6a3970801608034e102ba94803e1db3d8002e08003e500846c80127b2ec800500b338590000088006271d8c001008014a10017ac801e9ddfa000200800805002ea0800a34f254002631dbc0000a199f74006815ad54000a,
  0x5b6e440010080049d0c12fc804a01e310009c081bb690000b8872a3c4b6c002610000430bc54880282b9008007817d88800180818a4f000e288008210328003008058ab000cf8800c0800107080032b01f641008e4e4dac00b027b97401540800883001be4800e7a0900001c5237e800140800c89005f2080282bdd9000600800eb7002d308032087d2970000ec8016069f00001e0806803000564800e080387d019f18800412fba0003e08059750299b48054082c1dd00074c80466ea5700026080cf3b000c2c80be080004f04924880960806a37003bf4860e3c7fa0003c0804c070004e881a2080186700189c803041d09c000c081a0b9001914814a08007cd0340f8802a0804423001344800208052a501714080280800623013350801a136d0c0054080dfb700070c800608040eb001f18800a080038f03771c8014080052700b7d480360336e0009a1a7c84005608011f5204500800a,
  0x80e2af00032c807602b8a801d60802c0f0041bc808e0800d3d0137a080c8081cb000d2080085f02479480244619b4007c10d51401b60804d29001d40804e080094d0fa08c800808000c508001df108635006003f4fc0054080eee10001e4803408f19c000e080534b035c68804c027150008429d6d8003e08001b73fa3b4804008003df09663c802408001fd03819c805a0800bc308b53080681c0640025e500a1c014a08015490239308006080010f76a8f48546080030108005ad0066590012b98e7c0036ae2ff800820800ce50fac14803002c2a4002a08002870e4a50801e080125300fe1c8030c5088c000808b4d8100002c805208001eb080067f010a41002a45f47400124305a8003e0804cf1003914805238479800060800d81020ae4802c0800a93190cf4804c0800115080023b0dd16d00140802f4102597c80c60b83e8002e9835bc01260800347170c10800c4fe408000c02cd60006e,
  0x800bcf093714802a6ca368005a30cdd4008008012af01eed480163faae800200cb068001c053f7000660805eb70097d483c208531a3000040826a08019cf001774804208ee28000408001c90d85a0800201c3340022033a0800b6080098501048c8012080087100a7d8802e08075a70050c4803c124944005608013eb0310d880280808fc90015188050080098900b3d8803c7dfaa000820a3584001413d3b400041808f4001e08f8b000e4081cbc50014b880b0041eb8014406700000fa0490a402c41828ec0044080107b04411c8004477f6c005a024e40003e080085d5a9a6c800605ee9800641d1ff0029603bc9c00520801933232e60800e1c2e0c0004509fdc00800866140094080058f139fec80c8027f5c007008b74c30000b480180801b05033f2480ec080243d001004809a0e0b3800aa,
  0x6d0fc003a08003470cb3a0809e08005d50c2eac80280801c19000b7c80300803e81004ee4800e082a3c1000068809408000490c3a50816a0368fc00760802e93011df082d20800fb3017f7482dc01ad0400580f4be4002a126630004e080007108000c72f742d0042093655900003080aeac4a84001e0af608011a04844400ba080037102409080081f16e0000c1dd418003608200390008a480308fd0bc00160432f0000608003290b258480261f4cd80072080281b00622480a25a3f50008a080188f0cebdc801603cbd0012208022db04dbb481b60800b9b01dae08118068a3000aa080352d001b64800a08193310007688116088f09500008c807c0dabbc001a556db0007208002f548dcc480040cf7bc00a2080010708003fd012fc10030080061104a820806e655e34002ac05ad000120802c770143cc82b618b9a0002a0805aa100033c81043243140004,
  0x8004d525f8d8803c0817d49000150806842ce2000280802e33005130805c55344801480800551009bb880a209f081700000c803c080f46300242482c00612a400ca0897ae900007882c408313d30007b0807811e20000c808000532121b0802a081693f00062c800a080002508002576ece69014008e06bd000028802203363c0060083aa0b00012c8002080037169c28080100800089027ea0801a08016ed065114800a02c95800360841a6d00015c801a080010101fa38804201afa4003c08015cd0019dc800a7870f8005a080587b000b04800e075578000408005150058b0800202ec3400280801cf901d8bc800c08004c713bf6c816a01f490003605a8cc030c0d473405ca08069b3000848801608108c7000eac800c08003fb00fcb4808c080152b00f1b4801e0808bbb0021e0801008014bd00348080440821869000f0880160803e2f0166d4802a080011902fa48800c08007130a84e08036082fb4f00009c8036080064d890fb8807a,
  0x80060700a95080906b6af0006c1330080014094b10000a081888d0003fc800808089b300d274805e0809c67000330828a0804f870014a48246c7bb30037037f47001283b88a00028024db0000c0838f830000488024080010107a3d080380801d3904564080220800925010efc806003e87400140805c4b00181c801c04a154006c0803c65000d5c805408002ef0246b4803c08036370074dc80080806d3100277c802a08018d906cb8080120805281010e5c8006bfef90009a02f9dc0008080da1500017c80162f71200062080a98b005474804e09f680009a1c347c010e0806db70073b082ae0ded24009ad2306001e20800e6b04d08480fa08001a309aab8803821b6c800ee087a7c70000548066025cb000860e76d40004080375d011664800e080067f175360800c2778b80030080016113f898802404e0a0000a0803c97001a34808608072cd001840804c,
  0x800f590305ac8072080118d05116880c608013670026f4853a0769f8028802ff2800420814a4f000e34807220cb20001e080134f080a54809208005a702ee80802876f05000300896b2900009080560804f7b001ec4801e07589800182d761800660aba4c0064091a88f0000248038080055d003214803c0991d730000148022080c0b5009918801a24afcc008eb404f800a81ebec8003201c174008a2edaa000400800f292b45e080380803e870012b080662c5a9c001c42d7dc001a0800a9900527880602c87d8016c080a5f70013e08008080b5fd00485080060802cb30029fc801e08007edbb7a68801805add800f609343c039c080097705e7fc8210080006b0800577072ac500480801d63005be48058b073cc00080824a25000754800a01b570005408067e50043c8800608001e701c1f480200e3e7c0034cbce8c009601b4f800660801edd0811a48036,
  0x8024bb01c8d4802456cda4002a7b5b70004891216000d808c76f30000508004080039703b1d8802c080222500097080460800b1b038b8c80f20830d430000a0801808003b9024250804008046df000330808c03b188015a08105bb0054b480440be63402ce040380006216cd9c00180800397500c2c806608005c904b2c0801e01f37c00040802867005a0c800208000e5080010f0651f90004318750001a09f4fc005a081c7cf000398805208018d920a8048290080e537003ac4814e08007130c4818816806f408004209b01c001a0264e0002443a288001e06dc04002a08009a30f7028800c080630d0195b08010a72a10007a08004eb008bfc802e0800f17645840801a0daf740046080a0db00468080081000013c713b0801601a64c001e09212e3000018805008080030017088006229c64003a080c8e70030d8803201cb7c0042080564b01e200800608009d9195dac80dc,
  0x800455013ce0806c080062303d0f8800c080038b00b13080120801b4f000a44800e0804165000ef0800a662a84001e2915a000420621fc000608005b3006ff08008143900000c08006a38e1b18806404e5a0004e0c7fa4002408001b71ac634804817d504000e080006504cf708028080061fcd8cc080267a39a4006c09a9603000014801c1b7c140032080312100188080060800bdd00493c80a610bfa8003008071210002b88032254224005208089cf0021c0803602cd9c001412274c019008065ad00728481b2080332b0017688100086e380210082cc8002001ea48004050a5e8005a09be17d00000c8018080013708006df0123b50152070e4000943e61480192080568d00a53c808a0802cef0644a080020802e2d0149ec804008022a302f25c800e1c8340000c057c8800040805fe7000360801808015c5001410802008021a1078af080580800a571e9f00801a,
  0x81ab010003d48018af7ac4004008041f3008b4480aa08016c300c68080420810a6f004cdc809a1369f8000c080701f002df0800c04b468001a08584ff0002fc802a88b53000940807d63003dc88128021c680018022ef8001e08016071eb7a481723333d803ea080021d014c94823a82050000200802c69000ac0801c048dc8003608044c90077f4803c0806e15005a5480320800c730efa408058080033b5461b0803e50da1c0072024d700016080075701af04807a0423d000600801a11006eb080280243000006082588500011480080800dcd0026a480520806f2f000e4080da0803fd300164c8060080107352f234800c0800ae500ba7c81b6080374f002278822808018072657c881e008001a32219388288032ab800340800071164040805a08011ef0048e4806680394000421b9abc00180f10ec00aa0804159000388803a084aa3500012c808601b548001002aa08003c,
  0x8e92d5000038800a085227300011480420800293013dd0c08619c8740018031f7c0064081b6c70000848066081d2850010e0801e2b032c00300803a270083ac80d419fdfc015c6bb1a4016e0a38ebf00000881c8080002f08002512449d904863bb6b4009c0800e5735b504801808000e5023984800a08000b3783db08054080c70700961880060409740048080c019004164801e0803a4b008610805a0801c2b00288c8012080010d08001190193c900960c9b34000e35a5500052042c24001e08005db08006d900369100120ac19400c0080029300f3e4801404a8dc000a08003290122108018088cbed0000608042080017b1de59c80bc080556f00034480760801e89037de8807a827b0400300fe1dc05e008643190001bc80f6080003b044d18801808005bf004a58808633547c0046269d90010e08002ef03542480508e0a8c001808036b900929c80123930a000400801777045ae0803008002a501cbc0809e,
  0x830a5d000060800e0804a7d00100c80601b1e2c00420800097208b40819eb24b6c04840800a9703a8cc80e0080011b07c6f48006082f6db0001908012080018d00b09c801601cf200030080023900f30080240800dbd0224b88050081014b000188812605af74002808002f918bebc800e0801df9000b20801c08001a3080036d02c269002a11e74c000ccffb7c005008008ef044f14801c0b95d4002412495c006843762400c401995c0032b3582000d808dcf97000010805e048ccc000208008510207b0802808016130b982080480814ce7002430803064b09000e625583c0232080241703d50084760802c17001c6c807e06ec08011808089fb001248801e441aec000e08cd2f7000070801e517bdc00545fa9ac0004363354002a080016f0fc450800e226ebc0070038964001808096d100384c80121dee00000c0809b2f00f5b880260800e35001da4802a,
  0x1a2e0001ea47774000c0803c1f019f8c8036080015107c3e0805408019a90065e8801e080002f12dddc800208abd8005a0ab5cc00460803d3f0273a8802c1371e0001c0800fd32092f880060a74fc0036391a10005008010870051d080d01f077000f00800c110013b0802a081558300044480020ef978000a03d3bc00244000003b7537cc0a8080dccf0009e48018173a6c0042027738003e236cfc013001e69c01c236f31805820802aeb006c6c8014153f5c003608010af0dc5e08004080be750004f880440800757a177f080300a6983d0000108006080044f004384804e08006a10083a8808217c31c00606472440020080510b000d3480b260f7e0000201e62c001237e098018a05d33c000c04e03c007e68ea7000c00c22b00012080011b080b74802c2f5c3400b4080360700290c80240801f850b91a48022,
  0x148d8c03e408184490012ec803c0e0fb4000a08008cb386b68803008021af13bc18805a70965c0038080052f01a06c8060096a3bf00002c8012080012500f2608100,
]

theorem S0 : RSFrame.seg 52065148000000 52065148998386 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100410400500110514515445114110545555450114555504555455455555155555454555554555514544155555515555414414511554515505515554555515554554555555555515155555505515554555555555555555555551555551555515551555551555555555555555555555555555555555555555555551555555555555555555555555555555455515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065147991808 0x0 D0 7605 = true := by decide +kernel

theorem F : RSFrame.finOK 52065148000000 52065149000000 52065148998386 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100410400500110514515445114110545555450114555504555455455555155555454555554555514544155555515555414414511554515505515554555515554554555555555515155555505515554555555555555555555551555551555515551555551555555555555555555555555555555555555555555551555555555555555555555555555555455515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065148 * 1000000 ≤ n → n < 52065149 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065148000000 52065147991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065148 <= b) (hhi : b < 52065149) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065148 52065149 RSData.cov b hb hlo hhi
