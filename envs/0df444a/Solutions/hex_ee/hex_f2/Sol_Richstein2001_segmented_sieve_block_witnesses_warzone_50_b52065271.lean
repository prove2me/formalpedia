-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065271
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:47:22.26578+00:00
-- url     : https://prove2.me/submissions/969222d7-e30f-4c38-a298-3ba900c6482b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065271. Every even n in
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
  0x80146f01f32c8006080b31d000c48801a08037ab00ec24801ec37498001cce3160003809cfd0002a0800aab059e348004081dfa50001d4801401ff3400040d7a0c001a08008410248f0810818c92000100816d3f002a00801e08000a30421a48036080b9830005e8815008112f9000738806208c243700001c80d808007ed31a5e481a47232440034cfb124027e118e2803ac2f03400060166380000608001b10266c48002066950004e0356740066081198d0000e8808208007cd122bbc801208000610a15e0801408001752e0ce88028080e2bb00034880b4033900001e10000c709fa7480260e6948008208000c10c972c80840800bf50364d480120c2c5800666bb2b4003c080037700990c801825a604000e080152903b60880100806871000378807e0893aeb00003c802a46825800440803c71002bc0800c083668f000518800608013bb0fd57c80c0087763b00008c95d2,
  0x867a50017c08074a70004588100080472f004ae880080ae030d00000880062332f4003408003ad2dab54803c089ae7d00003c804e0df86001683c0030008c14c8a80252ca7d04001c08004c1294294800e080388f0033808012082784d000b74801006f6fc00661f07700078080013d01f68080d41153e800de080e14f00023c800a2e3008004e080079d0a0d7c803c63c12c00d40800a6f00736c8024084b84008408009c7006f8c8076080017b06b2b0802a080195b1db23c804e080090507eea080960802543009c548036080a321007188801808622d50001c880060acadc0012088c68000c0811737000330806e01f064008a0800f6b00c860804201bbcc03662d4df001c8080042d0b0fc084780803b2d00045080480936c00048080035b03a8f0805c0800eb90263d8802208004d504c88480200af564000438a81c003c080038f14aad48006080003b041208802a,
  0x805f57008248802808017d516ab08805c0c2dd0003012aa3001ea08016d304d6c48092080023b012d4880904cd548004608010af12bd24801408005f3024064815408860e9000024805c26636c001c08a3e010000cc8018080741b0040d480140805e2b01108c801008005770631d4804208021fb01a250807e0828d63000dd482fa0ddc4000b61b5f2c002808011a7014c6480620aa84001a40f35f800de75c8fc02860802ce3010d1080441787f8005a06effc005a08004cd14d94080103cbee000780809a91000f9080180804555000d80804808001b103cff08008779ea000be18384c003801dd5c007e2eb00800400800313018918808a082b7650001bc841c0826db5000674805a0b5fe80040067a58009c08063b30018c0809e08027e300359c80120800d6941b720804608006f70df674803e0800133080014b01ef590060093bd8500003880d60a8917b00000c803e59ca700040,
  0x33254002408002690bdf74800c08167230000bc80068fc90800160823f3f000fb4802062269c0006ad3d2000600650600040080275302cb2080ba4d3c0400ba0803e65058908804408007b5222e30809c08095b10027e880180800c91007408800408220000300801df90010e0806e08065530006f480e40a7e2400540683a402e208035bd05a73081b60800af100572c811412c0bc01f80c394400700578640012080262906a5a8802a080156501f7ac802603eb58003ca36db0001015e670002484dfc8002a0f25a4001210bd500018080106900a8608012080149f018774800c0812c71003e3480060801f9d000ac880780800f172273888054080961f003600805a08323330002ac802408003d149cadc800c689f1c00a83f4044005c083d1c00240801159007cdc8006085fd53000170805a0808ee70014d48004080085f015e1c801e0207480050,
  0x80d16b00026c800c03c5fc004e62b5880066083b8610000948024080949700159480040814d790000fc80620800fb30014c8808a69b2cc00a21c07f0005a0979471000014801208029210072b88028645cd8000247c9e4012a08781e70000908590080387100ec3080be080298303cf9c81880833a2500013c8180047b4c000a0286b0002c08000291d6f48801203b7f400540f1bac004c080642b007ecc801e062688006607acf4001e08004e100a350800c080006d03187880a80af368001eb21964009208061790008a880460801e950017048002073c5800400854469000288806e085bddb00007c807e06590000646b45b8024c1c6c20067e080080f61164c8002080064906db20801e01d48c00300804223000ab48004652f7400780ab7bc0038055064003a298de80060080028164cae88014047fc0000a542a9c0014,
  0x80174100967083cc0a0898003a09d68b700000c80380801343018d4c800a1d5c80004408003e504ba58800a1371cc00621e3f20024640de3c008a08001df0dc780801c08149a50003d8800c08023d502f2b080121ab14c004208000e90105d8804a0cc76c00be08017a514cd488036129e1c002a633d08005008054b3004528800a2a7824006e0a79a8010c080008b030690802a080d0690026dc80c88b3e7401ae0522f0024c02ddc800240805a170074708032c1b404003405607c00200803acd002e34800c080fcfb00013c8064080173300df44801a080109300d250801608001e70519cc803e0f7e8802200c5bc800ea02d53400080802755005014803a0dd790001808014d5002e2080240ba7c8007408000c70e8ab0805803c180008a06a37400180804d0f00546c803c08a51a300009c803c43c0d4003608145430001208002,
  0x8017f30313948016042af8002a035ae40086080e8db000ae8800461b21000a80844a470001e0800c112d880044080e311004c4080780fac300016081c3690012b480120802f6f004380803008004d500f7e080380801c33008b30808209416400360800137080016116824100a2cde89400443580c40208900b340584035df4001e08003550047e080661f763c003a0800059080006517b921003e1d2fe400160801a6903fb58801a08012b90348dc8094080170f00293480020692f800220803f59043c5c803c0802345001d7c8032080007f16eb788010080033d42e6b8804808000675da5788006026ba400a2100002b0b8c68800e02c044009608016a9048c70803c032b5800464c263c008a09f9a8006e05eba4003c08000e902a08c80b20807bf100096081ec0805f3b000ee880b618eb9400306c575c001e2de44000280f7b30001e964bcc0092,
  0x232f803fc080016f00de3083ea0981ed100000c81ce0811357001c8080300806401000ea08024081565b000288801808013df000b288042081106b00033c8038080018501613c800608682c30001b880480807bfd00d888801ec643840006080b6d7004e1080280801faf043680801408abd8b0000b8800a08393530000cc804a080181d001670800a080101f009654800801e71c00ee08002810a22708038d07bc00042081084300085c805e080229100300080b0080783d0056e080040214980056081ca5300097480129f77a80024080063d039c808012080107b00bf84807e0813caf0009a0807208803400581470e4005010000ad0ef7a480a805744c0150082f7af0000d481680eb48405b00801a2f01647c8068184a44004012cf0c002a087618001214408400ba084fff9000090800814fe400028080337f002d30800c0b28d8001208003d1008e14808015fcac00581e75240020,
  0x736d4c00b6080d7cb000a1080a80800ffb0abfe0815c0800f6b252598807c0f4a7002b82affc0012e08542f500008c8046080010d0f0f78800e0802c77002c84800a08358e1000198800608027d10087b4801810c86c000e03ca9000040807ef70036188002080e65700022c805e08029c3022bd8803e081a08d00139c80360800f9501dde0801004d58003b008cb3ed0000208268080151f2a85508020080e8330001f08012080c5c30009ec8040129d5c0014081883300023c8004080050b00348c8038032f74003006832c01140805f110038b4816e08001fd017798809014e70800e20804e5f002214808608002e39bed48800a0728ac00420811fd10001208060081d5810001e0800ec5308400060800ae5b0df38800a08005d1019b54802a08028310075f0801408001c1007e2880280865680014080e3510002f080100808095000f908038080020b3a196080286fe31000240800593006108802a080079f01362c80c6,
  0x26ed20008e08017c9057abc8026080067f8ca6c880460804b6d00876c80060800313005ca0807212081c012e05ae60003a080017b00dc2c80140804a5d00419c804c08005f302e41c807e0800665010590801e03a8cc000c08000e504659c801a0198c800060800b0301b6bc801e01e260005a080195b0b62cc811827bc4c018e11f6e00048087a8670000b0804208023270283ac80460800209109c80800c082dbd5000768800813b0c801ce24925400ac1f12d40042080022d03b6a08338026b90020e08002410adfac80122d5a900060141cf0001208000e30d995c800c259ac4000808010fd1370d4800611b55800400809c2b00037880920800d1358c89480b4100002937729480d21501180108043a48002a26defc001c022a1c005c0803b81006e6c805e25b708002a080644300a44c800c08000250b862c807a304bb8001801c7080016,
  0xf79dc002208029a70034b08002169f7c012408006bb18aecc807a084c339000070804c08549470000788090053ec800fed223bc00d22eaff8000c04682000760808c39004b6c800e054458002e0c7b24002a27f588000c083bdbf00009080260808bbb00b5048030d953340252080bc23003dc0815c0805c470024688336518bc400160800061080009d10bff10056b3ca7c001201b9200040080047f02a7e0808008001914c28e080040801169019518804e04d55c0006088b90900003080380802fa501b280801c081178b000678803808001fd08006790117e9000a6a82ac003c0e1f0c00060282c00060ce658000546fbcb8004208000ad08000d3016a1d008a08033cb005f40805c088c49d00002880280845c0d0001688018080075700ae78805ab4c5f40012080150505b0b080240901713000018801807228800500800bcb3baa288016080031d02f514842e2d3bf00018,
  0xad0b4001007050c001eb4c480009208001370a8c14801e080038f31bfa080f00a4740011808008f9a79c7080aa064ce400400846e73000084803c082a80b00015c800e080577d00092880345ace40000e080af2b000c14801c944a54003e0841c4d000290801008000fb0800151065c71001808000c70151e0800e023bc40174c2a2a40004080012500cdbc801e0809041000c48801e01998c0068080023903ca6c8006080094f016ac08042534d3c01120800b9b1aac1880267f35940058080002913db5c80120801b0500cc48818c12a1a0013e080663100080483c007bb3400780801f9d008ba481c20800b470ce79080442d88b800540800cb90a22c0802408017d5033ec880222fa924004413f144001608014e300b70080aa0f0e2c0012080202700c368803a080124105c3dc8014080010d2241ec807008113810020ac8008682414000c08022bd004e8c80060a7c65b0000088042,
  0xd785c00480828b970001148062021980001c0845d01000198801e08004d500771c80ae01f470002a0801bc503af7480060bc25000325084bc01420808333000318808a08e5cd300003c800808007f712f43c80664008f8014e01e69c03921064d800160800f59210ad4803207fdc8004e3a8614000c387034003c13b85c00400801979167bec83260a9c900052080025900f59480500250cc001608694000600800b1152bc0080480849799000030803e0842f190000f480127923b000240b12c6500000880162d1a04001e106260003648e8d40042080143318a290821608005c90eb074801e189d980026082814002a08002594d15a88382112b84009c035e5c001a972bf8001c08005b300768080569584ec000c224bc4002808000ad2eca348026080d4f500022080240815163000478819e0d1e6c01e0,
  0x8047510410c4812e080000d1437a0847808283e500027080e008000e904e130818a09a39a500000c803c066d74002008004a3026f9c800408005ad2b4d9c809c08073e5000d4480600849a0b0000b48102084391b000060800e080071f07a53c803c080c49900019c804608002e30ac3808012c3b784000808000710598548048095b3c000a392bc8004a0806a07017eac8004080025f0065dc801e0810189003270800608001a504890c8018080485b0047dc8036080092f0064f8802016115800600a8ea8002a0476a40082091650005674a944002a0a1630021016de700234080008b4dee08838a22d3fc0028080006b15d83c80360801cb5006bb88006ae9e7c001e0800101017f108164080028d005f38804c080065b307b90801401dfd8009008058d5009fe880100801517005b6880182646d800060b9c940018080085300b22c80140808b930001e4808a0800fad21c940806ad27fd4000c,
  0x80036d1b0858807e7f6a040074c073dc0088028974000e080062f01a1c880065c4d9c001208037ab001448806a080e2ab000c24800e044eb8002a08001395942148018327dfc002208004c1aab020800e7b11840042027b80006608032f3000e74804605827800a89bbb48002408013d500c2708032027e2c0010081c05d00102c80bca39d2c003c0814db300076484f867db6c017a080327b001a7880040804a39000570804463bb18000a6fc7140014177e9c001c0816c390001bc800667c7b800140800fa702b000809a080008312237c800c0efd6c00e6223af8005a08065c50002448036020888000408009ef009840800c177bb801561547f4001e6015c0006019080000360806a750016ec804e024c48002c08e83f300002080100c1980001e080195b098a6c8020038cbc000a08001f708541080ba,
  0x8375e500063c802a08000f1028f988042673194001803f7bc0086080826f00360880480c37a8005e01ca1c00bc08175e1000c4c801e16f9a8004e08007550027ec8004080a3b70008c4806c08005f300e01c801208004490035e88002083471b00041c801c080505300443480c00804db10008648012080016101678882880802ee700919881b208049e5001dcc8330b3cb840082043f2000d40801d99000de8806c083493f0004a0803c082fabb0000e880280800c5f0080b880060803aa50132b4806208af88007871d4e80046080167501779c810a7de61800340800ef9194010802005c1d0004608050e300324c80022662c00028023a9000600802add007350806e312a54001e080187d01b2d8802830cbb8001808ee0f10000188026081d93300013c814208002770297d882b80800bf523ad9885901c45e8003001c018005a0819cff000afc8012080018d0800359039f81001c080b9470007388018,
  0x1d6500052055a1c001230c078006608001850dc5fc803e080101f0017008012089787f00007480fc08575b90000a4808a0824139000070808408011f5000f68801808016ed001198803c02e7e0002a045b8c0868080005906d9ec803cb79624002a08003c700bc108006094d04003c0801697000a8c80c008019310868748008082d0e9000064801208000b3264808804608028c1006bdc80140800e17002794801059003400bc041f5400760800259007bc08026080269f00073c800c0806ddb00cdb4800408000c701e93c802c080217d023464803410caac000808004a900ca0c8004039114002408002654d091c80022b7a50003010000179f2e90809072193000ac08004550e51b881401bf868010827627805f4a5fca0006c06d808001e082141f000dfc803a080c28f002fe880680802b990027c880460801aab1f00bc80120741a8003c5f9e2000020239440028,
  0x2f6c4c00500800c5b001afc804259af680034080038f013dd080980801945002e608034080044f0038e8802c1c8920000c0817603000758804859504800785004c80016517b3c042c0800eef5df7a48032206560002408003971089888006079cc4001c08087dd001d7c800c13206c009201fce8003c081143500032080466242c40014463c64005a0801e13005b18804608006170314ac8002080011500e0688042082eac000c08074e7000a6480220ccf78005a08014330088ec8014081f7c00be080489b009690806208009e3cba02c806008692630000a480042baa3c00060800b2d0408d8804adbcab4001e08000b308007c90158c900a2080065304b83c8060080faed000104801608002518fec9880320803dab002c2c801201c570000401c6c80060058458002a08015f70022a480080801de100bc84800cb4e08c00a80809167002cec804e08012bf015e208048,
  0xa28d0005403bb98015213be7402c407c244001601b7b00248154880000408098e30042488042080a0c90003cc802c08618710000ec8022081aff5000fa880300317b8000808054fd00338880520814f5d00021c800801ebec00041f4544000c04a06400360809e2d0064988020080046902f198805808004a900a5a880324b4aa400c40b46b4009c13248c003c0b2c140096054e7000840800dcd2ec8a880265ce7840004080d6ed003bdc803c0a8cfc003c1e474c0026082442100008880e4036d3000ca091b3c0012775b78000e154e7c0012068008004c08001e760ab0080d808008dd10b1b082f4019de802fa08007d3016b548084087320100006c8032082b0c90007488010665e680018080c97d000318804416e37000ee24e51400440801e0b00cafc802a093b1990000288012a68e2c007c,
  0x82349b0000ac810c0801e130041ac803c05c31c00740815835000d0480960aa608001e081f1dd0000f4800408001b718345c8042260e50000e0a534c02440a6535d00000c82f40803109080acc80f60810505000108801478e4b0007222db4c0040047f6400440259cc025208000bf080028d09d2810072080061700bda4805a072f98006a0801f5107bfb4804459f98c00242862a4002a0803a1f00055080280569a0000203bd74002e61944000480fe3d000de0825cf9000e94814c0816f7f0014fc80720800b9b02d59880420806f11001f2480e40976c402e208110d7003fe88112080863900690c803235b3a0000408171bb0018788018080b449002478801408003292a4a8080700804bdf002160800e19820c005e080060d3066a8806008761cb000048803e080c3ad00062c83480800d690039448022080f227003378800e0803871002614800a08527210001c8802408015d703abc08018,
  0x80064706df5080aa0906ba100001c8004080018539267c8006080020901a328807e0807d030002dc800608000530300c08018080238f001050809c080003504c158813405017002f20800ad9003a74826a07a6e8001801f8180006080665b0070bc800c04035c007a78c0b0002e0f00b4002008096a1005c0c803457ac1400f004f0d40032080422300035880180212d80036080085902bce4800a08007b54f79b8806008f57bf0000188036024cb4001e2e0890000823cf8000540806887002c0882b61b7f44019a91c7f800060802b97002f8c801808046e5000acc80420811ca70014a8807c080007f02d48080480197d000e043a39000c40808cad0073c88170082b513000598800c08122c9001db0800c08000e3042aa8801c14ece0002a0808861002fac80320b2756300000880fc171e5000220809a1b0019d4803608084a9012600806c1e39a8006208010c10013f48024,
  0x8005f3007bfc807a0a0b98005209f1bc01645fcddc00ee82dcd0019a09e3740022047d48000208005570b48b4801008001670b46cc806c205d4c001e08000351bdc20801a080582b000374803ababb38000278b1a400120814c110000d0803008005771071b08070a31f70005c085224f00021880240801b41009b50800a0810c7900128480200800133079354826a11424800ea02c504039c0801df900211c80160b8830006e07fe0402700816f5100043c80220cec10006e0801e07001dd4800a399fc00002080c92f000dac8018084d3d500023c808208000533c6b28801a08006df6690f4803c0750bc001c08001a30ea48c801813e39c00240d281c00149412ac004008b374002408034d30665ac800c080065b009eac802a080814300c150805609148c002e062a1800060800b5117271c80545a1854005a3eade00018,
  0xc3e4c00320800eb91b5f80801808000a70343308006080041b00a0b4802a04f210008acaccf400300800e5700515c805e080cfb5000240801a0bd88c009608337e10000e080d806ad90019e089611f0000c48022388c500044167768002ac9f8cc00a0064efc002403a134007a086fa3300011880ac1d5f800006086e5930000cc809c08002dd00d284804a080065515ab88813008340330000d880aa080195b01f2dc84b64bb27800dc0699f0000c04d32800180ab73800140804db10260e080100954c0002008000e30a700081ec0216c800ee08074dd016704803c0928bc00240800cb5171b34800c08000351ee8448044038bb400340ba66c001e159bb8004e0800883454164806e09763e700001080280801fa500af808020080046306af40807808004eb95e75080c008005291a039085268532fc000e1ff4180028080008308002ef03a6c90006,
  0x8002392f043c800e0301c000485555f0000a08064c9000f3c800203add800e85bb258003069ce5800140802c41010340810e0801f490020b4802a574f70000a08000710ceb148014cb1b84001808003590da71c8022080629b0004e0807a35012c00c408002a1042c0c802a02abd000b612660403be024528023c0283d003c008040f9004df080120800bfb0014548010080bbcf00051c80420802753040c38806e08204bf000e2c801c25bfe400020800043735e508018057c2000101b7a40002c0800d2b295988802e0801fb5000f84803608370070000608020082b3d50000a08004080a5c1000b58803c0800fad00126080360802777005cc4802a08005b300fd20805c107dc8006a09fc6c00d20800fb323421080a4080de97000748809c04bfb00160019d7000480af260016e0814fad00075c81ec0230dc003c0800f29001cd4833c0803701026c04800c,
  0x204d9c001e0aac80004e08003ad3a8de48060023b34012ccf53d4000a08006df0094688062080c9190006bc80c408cb09b000024822a080221b00338880b42e6c90018407c7b80018080e3fb00097880620800f4d00b22480580818ffd000ec4800e080080f00b2b8802e0869a1300003c800e0bf4100078081718b001a8080b8080058f00c8d080501007f00024080164519bb78804617d09c00141c331c000a080006d080096b025561001a082808d000b548078a0abf400ee0802e9d0004e0802a0bbb84074c59920c0010517c44004a085e40000a086db8b00002480847964f4001408005570065cc80160800329080033700813100244a5398001a0800067080058f072cad0040080018d08004a900999d002a080008903de0080b44a35080012081f1d7000ad4800e0802531002b8880486e6368003651fc1400221a8d280032081cded00032c801c080011b03672c800e08657cb0000e08082,
  0x80017b11181c802408066eb00219c8002313c100064080003d1164a880143a1ce0005293d584020024e4f4002e0807fc30001e0806e080109302c77c806c080259f0945ec8016080440b0003c080a80888baf00009080560800239020dd4830008009c7004384801003515400500210dc00180802bf900066480580812739000a8c807a0b8270002402124800163e14bc00c80800ac10015a4801808001fd08003f502603d00b4080281b05e16c80541c027c000c080068302ff6c805e1eee0800603bdfa800780800923003c78802a3759e4009c0805f630141e4810810003350086ac8032080020b0cab8881fc54d17002d008735950000f0808aad6d9c007e080219708c1c0801404e338002821a6c8001a031a74001c09dc2c000247d628004e08058f1000344802808001e711ea1c8176081be3500008082260800aa9004014804201cd70007808002e368c6408002,
  0x7be58002a175d1c00140800cc70d3024800a080021d043fc8802018ff08003c0805da902023080300801ee3002bd0808a08f5e7f00001485be3daa40011a02429c010202ffa8002a08075d10127f480dc08011e7066504801e08653e30000c0808a08006df01c32c803c085897300003c805a080012538d600804831a190004808005e71a6220800608000250800191be36ed000808001af13ccc4804c03510c005409c453700000c8024370ca40014080a1e300113c80460828bc1000108801208019cf00093c800608047c30015d880425f58540006087d39500007880540e45a00068083de7f000430803c08095e30002d880881eb778001e09b270100000c8014087b64100014c809a080657100a1d081140820e97000c7880ba080042d0be53c823c08077f90004dc806608007d3002a10800408008bfbb183880323819ac0022ac2de000020889c9300004c805a08003b95cd90881300800bc32174b880360ee65c01e0,
  0x804a03012fd08106059334005a08018e518c2d0813208007556bf5bc803202226800480801a6b0093988010207ca8002008042d300a438802a99353c004e02a1e800780803637057a58805208083b1003ec4800c20d11400080d0a1400a009c970f00000c803203cad80034028920001408045bb0323c880900804db300030880fa058884009c1599540012083b30f00010880440800083036ec080a208018c7000fec81480801d99008e44868005bebc009a0800a8507a868807233a8cc004201afd0000e1b3f2c002e0802d9d003d9880a40800935015850800a2fbfbc0024080769f00626480786f579c0074090eb400180aebcc00600801337001c4c80420e490800340803979059b8080320800ae506c1cc802a0df16800306f8a9800600802225028dd880340567c0003e06d384003c02db1400ee0804f25000e10803c,
  0x1957ec0008080615b000b8c8046080002918108080321c4d5c001c5906dc003e891608003a0807b1d00021c80182bb0fc003c38ae94001208341590001088048373a88003c08002efbe50608008147890001e0802881039d0c801008009c71771bc804808005934e4bfc81bc080543b000bc480e60297a00096413c2405c208488d1000450800208199bb000154800a01a83800c008008a5133cf881160d889c004e08012d11b76708022085dfad00009c80560801d6903d060801e2549ec000a080aa8300039080060804c4b0008948012080fe410025208012080594500038480327e2e58008a3542fc00402122a400f0105294002408002090fcc54803210d3d8001e0802fcf00528480160800e5d0397b08054024e88000e084fd0b0000a4804080465400b60801a69005720804e04795c049c080033db4984c80da080042d86418880460800a9f077934803e,
  0x80c88d00058082d42b69f80014406670000c0800ceb003208803c08021851116208006080096b65af7c803c0c649400ee08043c7005f4080201b0080000c08b4137000098802e08005cb01d094805008009a30902e480520802abb00133880082d51f8000c022e2000521c4c04002a1c75080018c18228001408039fb000490802807230000a4029618011e6b7ad40098055f64002836897c001e0809a1300b7c0828a01dbb402a60385a000ba0800125c0ec6c802e080043f0073508018082b2b3000060804401ce380012820514001608005e704bcd8806208d284001c039804005408a3e4700006c80060821ab70001088056083a2530000f481961eff0000440233c80006083fc07000044803c038b0c02b8080229f0172b48256080021d2d9a68804a0802ce10a52b481ec0975dc900002c80060375a0000a080006b038b448018,
  0x80017f00b7fc8044501f6400100b14d4007e0800295015e288012080019102904c8098080040700e524802a0803bcb000ee0802808003f50dbd50803208003df00881c803012f91c000c0a51dc00580e0de4003009399c000c0f891c015201d488002e080838f00282c80240800ceb50b5cc80840495cc015601b1b00026029c6c001c100025901b24c80840800c071f869c83b408007edaeae8484b83fd06c000c0aa924000a8ccd00002c08002d702063880224d2ddc007452ce7c003c3bd844000a08000e90482708038080003d08001616c09810004080097706da28803606195c00200802a8b007e2c800c0802d7104949c803008d975300001480d208511250000508084582ea80016080089b8ac804803008de781000024801205aca8000c080629500612080f808040a300bd1080780801517020300801c2519b801320803ae100051c824001b8640332,
  0x8003cb00bc48819ebf382400040a155c0056080096b00267885da0801e2b00480c806e080028101c0a8802a080020908003fd00b7dd000a080242900072080300802a9d00f0c08066080a8a90005f4803808078a100ddcc801c1c8c9c002a8113980020082d533000088807017ba580078039bb80044b1f7a0006c0800f9501c0e8800c08002f90269908094082a743000ca8802a0680f401d402ce5c0012080100311c478800e08271fd0009f48030080013d035da4800c080959f0099ec800a078180002a08001610800335013b55004a08026ad008a68809c0420a000300801b23000d008066080a53b0039c4804008001010afdc4805a059700001a0805db9019964810203b888000a5f9ea4027e3c02f805ee039c6400041438bc0042080031300879080180802cb30013e080600e35e0000608000fb071eec80365b6e780074379d0000301e2860000a0802c0f0192fc8030,
  0x3dda4002490dbac00cc1b093402c44bdc0c020417b93c00ae080056500f680801c080006105188880300800c311ebad8802a128ff4000c028aac000c09396c007e0742980084080cd63000120803208003c73d47f480520257b800183c5b38003c08033eb02d510802001aef000582baf400014086b1b30001e880720f2ca400c40800f4f038b7480320804b77009a488006081034500103480043e8a1c002008152d7000424818008004eb01cbac80b8d16cac048208000d30800481036a0101c06aab8000a208000e90c4bb4808caf3eac00300803b5302af44803c09596070000148022126eb8005008001cd5209a88022080130d00276c80360801445001a8880620b741c0036080285d0020988004499680001a088a93100005c80401ca3ac009c0833f400083618dc000a081d8910001b08008081cde9000fa0808e08002dd005184809e,
  0x80b2630002348006083851b0000c08038083429b0004108070341df0002a09ad4c007e0835a650001e080081f0e10015608113650037b48028080014b5acf6c80807857140006080024b0060c8800608007134a75cc8018092f4400460800de7113c408008adee5000060840ea30005a4801e548ed80004020e2000261282ac003c0b9dac000a081a07d00034880ae8aa194001432605c002e08001e775e65880c2082bd47000b44837e1756180442034eb401a047beec004ec247a80046082d4ff000594800608009891f2630803608025cf002d0c80060803daf0003a880020800115126ed4801e08003350318f880188d2d28004c0692d00054022428004208000a3c597fc80021dd500002803fab0001e08300df00039c8026080135713f1c880162e41e4002608032350417d080300a07f0004c101a48039e0800be90026d48018,
  0x8007db024918800e1b0fdc00e808027ef002fdc808a080017f00d068803e9cb8240148037f2c020408003e5d402d481b00803b9f0006cc8020080429d0013fc801c08003b908004cf005b2d001e08003f5064c8082640804f9101e4f882e20800bc30045248072020370002c080872b002b88801e1aaddc001608009fd002fd080260c4204000c08cc6c002a1526a8000c519f8000040b4288001a4f74f400063c25a8002aa734f400120802d9d003d408012080bee700018480241ad83c00360d3cb8004c08006d3003b70802c08041bd04a06880de080046908007db005745007c080010102b404801208006832e2ea081927a568c00180d37c40024092d3c0014069a4c0012614878003008245b10003e8800c022840002421e6180066026a5c0036190340003c08011ef1df64880060229ac05da0c0e88001808001673d6f388006,
  0x80d71100805480160801349018e7080480800175547380803c0803fad002a78801e080e0b70002c4804291bbe8003c0801163001350805a104094001e08019a3077ee0807e083a97f000054801e3fe80800600811d4f00034880660800989001bb4807a04a248003a08001af08008150096e5007a0804bbf0397c080ee080080f0067a4858a059510000c080090501da08801e05b7a4002e02c0a000504ecb8000040800851c66f78802a080205f033e348096aa3da800180800853b4aae8807264b12c008c08002f9007ccc824c08002d790d364801e2fa8780004194af0000847bba000340801ea1002b38800e0d34fc00180929440084080127100149c8064080015d45c42c801e0272a00012046374004e0800acfb48520800ebcd5e4003c11bd74000a1e9d980060091398002a030384000c08eadc005608008291b59e0801608002c501758c8006,
  0x2e97c00368c29c0000a0800b11057234801e08005030563d0801e4a945400500359d4003408398e70000b4802c07720c0006081c49300020880d027b328003c0800623311970803608174550003e4807a080d021000310801208007cf0025cc803408000b3016c8c80ae9b4ca8014a082d4bd00005480140804d2f005efc805408032590421b480b2080002bc8cee080629460cc005e08001a50800241009d210020080413502e8e0806008002ef0a2b20800a1a232c00182886840044037ff400485b864402220800061080020902cb0104ce08e2e650000648034080064d4798148014080009709d7d48078080060d03d79c80280dd79c00aa08032b7000c408042049f6c000a956f8800a208002bd078b048026080c7190006f880661c95bc00346cb634004e08000ad0800161087bb9000c20b77000421f2aa400fec4e4d0003405dbe8000e082e44d00020c801e08006853e2550805a,
  0x800f17480578801208028bd001d2480340812db500110480b049ab5400340a7f9400020800347062f60800c0835acb0003c8809a0800dbd32289c80603a5e7c00a8200c1c002a2cc61000360e5d34004a117a70018c01b448030c080060d010e808388100003d48e7f081220800a210575d4805208042070119e88014089cb1b0000208006aa017c00d004020c0066238098000e08006d300640c80060813e37001040800a08061c700b16c8018415a040044b6ac44003a08039af004380803c08040eb017e08800837e278000a08502c002c08047510007dc800c081d11100025c802210e330000c10303800900812cbf0000d8800608014cb02844c800219d4c8008e55245c00e6139d0005a607077400ac08007d30090b483980801ca5001264800a6d73b8000c08000d38a5100802c1f54b800160404ac000e0748a0005a,
  0x860fb50001848064080028108fbd4800230a0d0007e1a809c00543fdc9401c84a30e4016c77d3cc008c3ec69c001004f16400123f6828009c9e6f70005601f66c00220801933035b808038080260f075c10806608070790006d4800c0801da7003c7c80640800e5d00393c8012080069d02f640806e08008bd70b9c4840c0801a350106ec80fe04043000280800edb67f500801a4394fc001e2ab95000dc08059bd001458803e08001b700bf54803c08026ef001a2c80340800a7f0037d4802011c6cc019e08006fd02aa00817408002510157e880720800269136e44801c080024b0c77ac80c631f0b0001813bcc0003c10f5a8000e08243cd00095c80b808079a3001dac802608029a700d430818a01c104007462acdc03a008010bb173304804204f9500036093171d00000c800c080004f53a804802608018d7001fa08016080016faf4d6c8012080065b29e4d0802c,
  0x80056502184083d203b9dc006e3eaac0000c0b5dd8001819d19800820801511001b54828e080023908ff58801a08005a708008ad002a35006a080020902fa308008043240000605bed401080800a3dc8894c802e080085d058b78805003ca880010034e18008a080892700c0cc802c080112701e3f4800601979000180802cff0058608006080880300037480ea080023352ed00801001d820006e0fec6c00103a97dc013208007f7043f80800c89ca180020b1a83800420800f0d006bbc805a275650001808069f70025408036080975d000e8c802e3c8a78000e0804be300083c80840800a7b002ecc802208000c501695080080800f9502f180800608051790053bc803608016ed0038a8801c08002930168f0804ac1d3a400c4080e8310006cc8276591bb8032a0251ac0018080036d061eb4807413d42c000c08003f500430c803c08063430023a4803409ba240044,
  0x80a5dd001760879e9340dc00180a444c000a44ac60002002a2600022081e62b00015c804e19038000302c33a0000c2a6af8006e03a064000c31db9c001c1ed164004e08004cf2be6c08002083b8db00004c8070089c66d000084801a089e48b0000288028080189d000f78801e03ec4c00182180dc003c08003730d01ac802c096e4400b40803631045d8480360801f0d003d2880a612fbdc02f4080004f080023b03db55044a092d00018c15076800c002a828003208000650485bc807205d560002401aab800300802e79003328800c2982e000220800e4b29202c801a07f558000a080003d0f48e480020800e3b0022d080120a1c1e10000148084080009d07fd84801eda50a8000a0f9b1c0092080006d08001b10670d100362e177c0064508794009cbc26bc00480800de50292d48170b80b2c00049360cc00c6,
  0xa9299c001a08747350001b8801e080035b3ea2ec805e01bb10000e0ec1c4009008001330621a48028080d4330011ac804e2c03580018084978009cd212c00050100000b7fbf20808208000ad0182f4806804936c000408002d75aa74c800c0800e1700119480aa07424807622b4ecc000a080002b08001cd08f70100260ff66400a00802c87000774804858131c000e08016d90f7568804208027d10009ec800a080266f0121b0804e08005810d81748006080546102ef0880f612f35400120803ba5001548800c08100c10005a080120805683022b54801a08033eb002a98800a022644001253e29000260a7fe40012080048144ed608006571744004c0c330c0036080047f0225f0801a1e4484008a273b680088781998000605f1cc002a028cc8006008363f5000198801e1ca2ec002a026b38000c4839f0007a080ac7f00137c810e,
  0x8183cd0021c48022d32a38002408000e508aa808014089ae970000b88024478390009a0836a69000714807a0802353002f088084080077303a3a0800a6d13f4000c081a8090000fc801a08000e301798080b87deef0004a46aaa4000c02d67c0070080014b0dd9f48024080048b02eee48074081487900047c8054682f34005e0800269080052f00693106d2787dac000c080551b000e4c8002080037100f2b080883b87a00002b9774c00e808065e3020e4480fc08004690358ec80600800dab0039e4808403669c000808003a121454480481b41ec000c3ec374000656a068009605bf0400480800bb900835c803008000493a6f4c803608021f1008b4080180803d2d00e3f0801808f6e0001608018d10bcf1c80560896d7300002880ee080b4bf00714c864a080295d00f718805e084630f0001d480200ff52401080859b8d00019c80183efcd400100423cc00361fecf0002a,
  0x95d3a8004a08011a101b58c803a6712e0000812c61000222144dc003008000fb080028d06e155004e0802581002790803213a35c00420a03641000008804608018130603cc801e02e620001a36680c009608001a5033e00804e0853b0f00022c80782abd1c041a08001cd0262c083a89fe8f0003c3ccc28001c08000c70147c08026080d12d001c34805a080023b175340801606f18c000208158c3000850802808024cb077f40801a080232f00067c801c080069d003ce4803e080008b0761d8801e080a7b1009a24803a0424f800420832a610001d4801a080136d001c70805e080076d01e51c807e08000ef01cdb88018045978005a0800e6b017ea48030a168a40006080006502db88806803332801240801e4f056df082d063bfd0046a0807ef100185c80b203f52800bc080151f003700805a08039a101345c801c0838f9b000174801482415c007008003cb4816ec802608127f7000bc0805a,
  0x809fc100105c806e08012b503e048806a049d7c0002084c7000eeced024019a080017f08001eb00bfe100700804b7701e480813424ad3802d0080061f00fde8822e080041b08005650083250052241788001e080010100f12c802c2e1b54001e09da863000008806c0800761551330800a04785c0030100001344febc807206d6f8002c08017f5002a20805e01fd1c00603da13c001a0800d851826b0803a1b2f3400ec1236ec00364b4fa8004c0800737057ba0812605559c00020812dcd000290805e033354001a4587a00058080010100f9f08048080057705e7a0804e0826c8f00018c80020808ef700070080120222ac00c00800097080075102180d00ee08000a303528081c208025b103f45c849208006796370c8803e0802327006364800a0e947801160801387002c2c80300e8904000c0802fc30007fc802a080007108000df33cfb1000408008e9417978800608671d100015c809e0800a49042800804c,
  0x8008dd004c5c822408069c100330480ae01ece801e408819ad000090807a0ea13c005e080016f009a2080d20804337001ac4801e080289f00150080605a744000cc089bddf000048802408000831fd6a0800c0800067035b68c0380dfad80054c5cf300006080df850005bc801816c6ac003a1975800018080022d0a6a108060080175d000e1080084bf68000160c5364001e05e8a806f60802be7066a2c803e0803173013cf0801e1a7014002e08002dd0063d880260474940048022e5c00a80baab4002229b848001a4d92cc007252d1d0006002fab0004069aa1000a204d5a4003c080156500f6e480140802683000c0480180802d1f0119bc805a081281500033880421b0df4004c26837400320809f7700359880360337c400a86ed5b40010080107b020424811002114c005208000d301342880920a384c0010,
  0x80477100be08842e33d5f40006026f8000300803a6d0003e080100819379002400800c2255880030080055703a938801a0397f4005a08007e10063a0806c189d280024080079d080c80807e02a3340172277f20015c08043a9005b3880442ddde00138098b66900001080607f1db000040800e710173588032158134010c080238f002c4c80140806a3d01af2c8052543960001e0bdbc400060a66c800680800fd9008d98806054b918009a0a9bd9300000c80b0052b14035e083658002a0a1514d00000c80bc080ba410001cc801c0803b39002b8c808c08002b30164fc8042174e7800302d19b8002e080b21300219c801808035b703ae24809c08049b50008dc802a20a8a0002033f820002a0800e8f00142c804e080044f226c1080f608785e30000448040080038f0345b48006080254f0082688006080b88500978c805a0808d29000b58810a0802c9f0a738c8214,
  0x801ca3006140835e08001b700fa14800e0de54800300a52f6b00000882c408005770089808108088c0450000b0807608074b1000204801208000a72acf60800c08d73810000488032080006b08005090437e5002ec142c8009608013eb00da94800c62c2bc003eb57dc800100827113000108806e3a0544006a081b7bb0001388054080be270032d0800e0801813003ae4803ad8e640005a0800a7b01cd7c810405bf5403ae08005bf0157b8802e2883b4001e08001fd27e6d0801a08004a3009a54802e127c80000809eecff0000108010080d52300015080300800fef005d90804208f1ef100002480240800641268bcc8008040bc4006a063cc0000c0f2aa8004808650b70000d8804e080421f0017ac800e12bc20006a100003b08000df09045d02300815d7300143c80d60801d6904da0080560800dd50040c480180800b23264e5c8040080022d009cfc8006080011b05c17882c40802597003630804e080008b08001a5026125004808018c101bb04807e,
  0x21cad0000a0970b3f00000c8014080946700c674801e09f46bf000008802e092351500002480061923f000480800101080017b06f7e1000c04522801fa05503c01360800f6b04bbb883aa1dfc8400c008022e500ef2480520874cf30001508212080033d01adac800c8c48d4005808013d9000d74801403edc400340800e21002acc804ab3ee2000780224300004019f98002408000bf080017f01326100240556c80024080020b0096f0801208016a90039b480561be480002e082961d00021c809e08000fb2633a8813008002e3b8d35881ec0800b5701deb081640801633003bd88316af39bc006c0a60ec0024080b821003abc800e0806cfd000380805a081f85f0004f480340800dcd0571d4802a0801aab000b108032032d7c00a2193af8004c08003b900ad708012080f24100078c801a5074580024211e70007808000e9155cc0802acf708400302581cc00341f78140272,
  0x36c798001204809c002a09975000120b53d40060254dcc0104080032b012e9c80100b0acc004408001b169d51c800c08001370207ec8016517f38004891b918003001a088008c01bd1001b40c9eb80050339b4802b608a05fb00002482be080014b03222080060447b4002c3abb7400180a81fc0010458b8c00440360bc001c08000c508006b901bb35000e0279d0002202f664007a08039910016a8804e06163c0016080024b202bf0800e0801c2d00197c804206883001624377bc00100808ee7000f3c814005245402ce8ef3b0000e02f1a401f2082bda700019080a2083a247000074800a0885a9f0000d8810e05f364002a01f5d800420801a21058fd4815c08003fb26d5dc80c8d5f6a40010081bb090009cc80260524f00088080010d08005e700fae1001a523cfc006408018350d0104804a,
  0x80082729e014805a084d3e7000258806c0e8bf000540800e3b015ee8803c08012710012f080266209e4033c04a3ec04a801a7fc00725dc5b800140801c45002e1080540800565004238800a08039af03f8c48042080060d00669080120463a4007e022170000c14db8800020804e2b0003748046080351d04534880120801a3507de74804e03235800920a40fc00060800083244f2881d8a107180008131b18003442f330001a0804cf30003648004096615f00002481e808002e70d8af480520842e570002a0818606f654000608001cf86752880840802ba300ca8080020bc8f3b00000480480817d1100047c82e208026c90468c8809c0211700024043f480046081959d0001148006080025905f730803c080007f033a6880720852eaf00017480cc080c25d000144820c08046450005d481022abc000046080015b00f744803206e41002bc080016702014880681194980010,
  0x800805001fec81b008032e904d75480186b48940020745874000c0801241001594803c0364f4003c253664000a08023f9002880809e125d04007808000e30378ac8102080c9530073d080cc08027b306f54880700800d69001308813e08070c70195fc818e01a54000dea20e44015a08010f3192e10800e0803c1f0004ac80060807f8d0006088034058d40003008505cf000060804808004070d9ad0805a080a1c5004ac4808408000d30beaf480245ef11c005c03eabc004e6afd78004206ce2c002e0c9978001e0800301054aec8020080028301d8ac8078080480700055c80a60800b93283ce0841c080296507fe68817a0800a81079a8c81560800f530b1b48801801d9180064aa5b3000300ef43000060355bc0056081e38000a0ec0640026080903b00ff68801602f574001e0801f49048e70800608083dd00099c80080856ac10001e4807044f8a4003c,
  0x9408a800067ca45405700373d4006c080177b001a9480720899a8500003080420800101080049303dcbd004808000a701988481ce080005906bf40807e97b53400b427b8a4006602c3d00002080022d6df954804e0800301cd3430803c01ce5800040cf15000320ded4c000621e30000300a67e0000c07fcd8003432166000324038ec00b208003290115f8807a8f5b2c0042086b6000343846180002266b1c006618d6b800d208048e500397c813e080b4c7000ce880820305dc0002056c80001808c1d0002a080d6ed00017c805806d1c4001a080cb7100068885a4080180702af9080de0803259048c2480320320f00028080006508000df073e61003e08015f7009304801c0867cc001e039b70000c0800943369ee880b44ba0b0001e102744005608184a90000f880100806ca10123d88134c6cb80000a,
  0x805e4900237c8012083b0800140802db509bf0080ac08222370001988038c698f8002a019a140004080227f06909c803808005db01857480300802ba3000cd480cc0982b400280d38cc0002080220900b42080400801cc90046e0806808019150798d0804c080006b030be8800e169d5c00480802735083aac81bc08001010c38bc83c608000f10320f883a006dcc8001408012790166608046085b9cf0001bc806201ba30001808067ab020ce0800a01db2c0044080738d000bfc800a3486300006136464005cd11c1c00a208000ad02c488803a46bfcc00e401a3940014080900d006ee48016080152b0ea3a8803e080ae13001f0c801608012291bbc1080381c4e40001c080444501dfe8805408005990202208012080063d0061bc801408067df00256c801e0b0f6800480800e5d0012f88006641ffc004c080944b0002dc80260802ce30006c8801c080006b1474e080300800e71368c408054,
  0x52e1ec001a0801f0d005800807e0386bc0048178f9c0046bfe54800b00801db300a178805e0802e19001fbc80260cd780003a080d48d00488480600e29bc02a2121028034c08002590800337006331005c08b3aaf0000b8803a06959401fa652c3000ac08007bbcb9f58803e080641500a4cc802e08002dd00c5a080ba080025f27c03c80542fd7a4003e02c038001c01cad0003c02b008003808321830009088024080356f01e820802a18495400120800d79030778807c1b9990003c080169700361880180806593000eb880061deecc002408010b100729c8014024cac007608002e7b6cb208018080d685002910810403b528001208373401de9d3ba804f80c2e98027008069c100493880080800c250033c88058106d28000805f4280072089f9e900004c800c0807f19004e04803a31fe1800140d31b0006008051110002f08022,
  0xc75898006608097a500238c800408250b100018c8006342678004e02223c00500800a9300572c80b4cec314006a080026908002f9042c31003c08000e309a938805013c82800406acd58005608001b741f31480cc0d42fc00ac080042d9de75c840a1ddad8046656393400b608018d10071308006bfc8e4002201e6c0001e2496e400240801d1b05025c801e080110501ae808018080046949401080ce08007570057a4800c0d145c0018114e740072080970d000bc88078080723b000908802e3c735c000e08002bd0054e0800a080a7fb0015e4801e0800257011af080200198700048500000270ca80c052080a40f00015c81a0080003b049da4883208002cf406f08800e080543700296c801c284664001e0290b8002c08014cb001730801e01993c006a0891c00012109d7c004208c66d900001880260802c09011f3c803403b304000808187af000ac48010,
  0xb3298002435c55000500822d0002a0800f6b5076bc8012571228006608d35b500001c8052080480702cc28800e08013df00f28c808408190f700042480181c29ac00b40800d69116adc854615da800210113060004808364990000b0814408ffc8008408010e70170c0801e09a694700001480460800347071868801e0821f4003e027940000a6f7e840060b5a63400420800d2b00f2b88024a1d420001e0800e6b257664803c0800d3d04806c80300ab6bc500000c805c467abc002205df3000180800b1b1ff3e0802c083e58b0002688028134a1800b40805921003bd0801408024dd000d8882740290400638080004705de508012d0a174007208008530067a8801e08bbe7f00004481780856d890000b4800c0843d2100024c801e080490d00d4b8800c0807f130003f0800e02788400180934ac00465135b8001e7a492400080801357000dfc8012,
  0x8136ab00019080580800b23178740802408001c19c7e18802c0bf960008e069a8c0062080222b000940803408000a706a06880a403841001f015789003f2080689900ddcc81ba0804f81003498802408003a9080047f005971005a05d114000e0800065229cc0801227444400a8daab0c008847c22c005408565c001a0410e0003c08c15e500003880220800449238dac800c080524b0094d4801815c29400bc019f2400160804dfb02d7c880bc084b8e70002c080d02bdd6001ac0801e890050a88006081ef290000bc802402ba0c003a08001d3625080802cb3f9f8013c0801543007b30854065fc100168565aa0005a0281dc003c155d540026080030500af28803616c3fc005a08007570d6688801e0c2adc000a03cfd8001808066b90027788024024f00001404ded8002431b730002a0813adb00151480100800a7b05f1fc8042,
  0x80dcc00c608aed810000c0808407636800aa080201b00c454805e08181670021188024031ce0002c08def800423710a400343607ec005a096af5f00001881ac081a1d300055082be01c40c02be080122311909880d60447cc000608083b100042080540803feb00e1a8800c080040904812081f4080009d01dd58800c08723fb000020800a0800827cf0da4802a08004630bdf18801a056d4c0046081c6c70007f8800c2efce0000208001cf075bec8010081fe59000b7c801e080299b0c7b00800e08eb51f00003480460ef208004408025b10b693080420800905195194806a0202f801324d85b4067407e454000c080634f00a1fc805408000e901b91c80360807b17001a00800c06c3f80088058ea80014021f70001e08b484007c080b609000bac802408292030000b48008b062b40018181a5400343af1f40018033d8c00320b8e380084,
  0x20100c0030080e837004644802abacc00000c08a7980002080a30100d4fc8006080238f00228880468b4a84003e0a645110000108088080050347d6c0823a080329f0073a4800249617800eeaa1b64002008009eb00af64807c1fe60c0062080a243003950802808a720009cab2148005002f52800e804e7c800a4080001f0a0f9081360800305048054809e0801b3703311880c408011d73e790080de08001fd2af8dc80140803703001a2c804009aa04000608002ab07dcd080021f030c000602e480004015b400008c038e880030188fa8054a080823300b03481760800e09044b78800408005d5003f0080620800233354ae480120834289000148804c3b748000a408005cb0e19f8802208049e10003e4803819801400164f4868003e0801a2d0024ac801e08005ad012c20803c083dbcd0004e880762defc4002c080353b001a6c801208009a3175240803a,
  0x8000a708002c504baed0008083a71d0000dc803c08064f100071c800a08007c30331f8803229773c002201b75003f27485a4001e209e90005a4aa584000601a590004608000e51bf51c803e1689e8008808001851e7638800c3cb7c0003e080080f00854c80d0028014000c080112d106704803023814c000e29c3500042bfbea40052080044908004cf004cc90026080285d02399c8048080d2a7003164801c080085112bde4800806040c000c0818bdd00170c800a0800059029a188018ca72980074080156701b580800a086e4d100003c804e0800e59001170807a08001f304b80c8028080388f0685ec811c2a829c01c82c522c00d65db1480230080087107bb08836040da680006494dec007e0800053080006b13c9f1004e6c755c006610d21800c008036ad011f68801c35acf0006606ddc4001e2c4c4800480805f3300aea8803608020c30069e4800c,
  0x2eae48007e106b740054080019926368c804018eb1400020805a77017e10801008013373f2cd0803e08003fd06d744802a08002650fed2080060803acd0038cc8016280d88003808002bda80f6880480800397012ea8805a03f6c4002a02a820023a082e2dd00016c800c7eabf400ae7fd1280010bd35880050088c1bf000058803a12b274007a07e230003a0801a05002a0c8002052688019e52f82c0048115d8c00540801a2f009824801c080566b000d74807a029788019815419801ea08003d700b304801a0818445000d4080160800167013f748026080202d025fe880b808fdbaf000048802a033d1400122a10e0001202ec5c00900818bf3001b3c800e08007e10a3300800c080d0cd0050c880162ac96c012c703be40012080010708003a9029f41008a01e894016e44865002a80800455038b0080100803d2d0014a0803e08100c1002a048028,
  0x8026270052708046088733d00009c8006080134934d6888018080115900b5f880322cc204000a1a2a1000483f4e6000540800823053568800e16bcf401d2064698016ab39ffc03700bd27c000208001af015c40804216fff400ac037adc003c0c213c009831d7dc028808004c7016c9c804e080009d119e30800c08003293599688028080002f0ec838801208045ef00b814800e405ab8000a08006ad67a904801208020510abdb0806208065f3000364800a0336d8002408014e7015cf08014233858002e53ce74002002cb0400340d1334003c771a740080080011501f604802408019810030748028451e0c002c081fc330007c4829e085f56700024081564c59e400bc05f594010008011a700f86484800802c87021da48036032b5000240806e81002148802c0296b0000408cceb900001880320c7f04000a0803847015990808c,
  0x8002510800419006ad5009c080006b08001d30aee4d0068080ae610007ac801e080032901af508094648048008c080032b0111708298080286700b820800e0382640004080a8c100471c80200802e3300274480720801145012418801e4c9894008e080002f08000bf220ec10108080797300279082de161bac000a0801a2f02baa0803e062174000408050ef018fb4800e080003d5bab408010084c66900006080b4080003508000b30d3fc900ea08010390466bc801a01f550000a8588dc001a08037a30175e8800c08003970d6b70805802fb20005c0d3228000c06ee3000040801c4f000a0880560808ff9001aec8006762190006408002516973c88086098624004c08006650022ec80da0a4236900001082b208003b308005a700cb7501aa10fa9801e60800cc73b63fc8190080385f0012fc805094f4bc004008018ad00996c8092062ae80064080189b0012c0800e0814d37000f1c8064081fe7900110480600800043080010f0d3eb5008408031990031448032,
  0x8001393dbd38802cced4f000663cc22c00720805f9900130080102e9f20000608001df0e6a3c807208c5b0000e04c2c400420809c49000bb08058380000364b96080ba05b704001a0ac6fc5000008800a1aa92400389b0794001e08016251320b880040a84500018080089b7746008060c267c0001e0800083ca06bc801214efe0002a0813e9b00096c800608000e30958808012080009702427c80900d1ebc021e0800f07004d0080d604956c0002080271900a690805402fca8007c08028d9005f1080fc080017f01b55880c0bee4f8003c0813aed0006c080c605643c026608100490013a8811e08910c00f00800049097f2c80440bfd8c001808368e700005c800608049d3004fe8801e0b92dc001e0800c831633d08018074aa0000c2f925802a6a8a9cc0016080457f0049b0805a080204d05567482540210ac00340804787000804803c,
  0x1a25400b40801d7b002cb480720800b93024ee080a8080033d1d713080340804067022698801a175edc001e08244250010d880285ec1280104080008b033f2080340800089080014b078d9900080f53c80010080028309bad8801408001af073ee080461f4ae4000608000830897d8802002b0d8019c0f27f000e408001c901ebe881d4080004f08000c1099a2105721b413c00305170dc0042450098000cca6e800076113754004808000b3153d44801e080072704fd58800e03c56c0024019ce4007203e480000a063174000e03b7700022080121d2a774c8038080017f01040c80420800b7b3bff188004d154d000921b6f1c00220805c05001c68801e0824a4b0003e4800e0800a850015108016025a64005a095d5cb000030800808022b703cb60805861cfb0017402c92801520801e8f003cdc811a030c1001c2080221b00671c83a80800a3100fa94800a,
  0x16785c00f07623b402160800a97019a88821608005d114a1bc8050420134002a080c803000b4880042672a000f2222964003c08003f10310c4800cb4efd4007e0800e3b001f3080547cbe68004e0800527014ec48004080b4c7001674801808017b900d5548086029468011a0800aed00266c8018027824006613e2c8001201e14c00180807ce5016c048052080002508001cf14fac100500838a0003c24d37800061f55a400220800dd3010b78802405109000a2d48f4400b43d74fc00140e968c004c080089fbf6c1c80020442a000700804b6500e6408012080f91d000564803c379d94003214f3c00048080bf71005f9080d0080064900be5080ae247efc011408286eb00047481260823bf10000c0844c080037300f35880120802c6905129c80840800a81001604805408006d300397c8016080db8f0009d8806c320430001e08036bb0007d48014,
  0x801337010a60811208002f900510c8062080059f058ef8805408001c1458f90809a4a858400567fe110003a0800b1100df448030cf48240072c11598009c0801f9105d8408026080974900c7cc805aaffac0002808003010800935005011004a0800a67015b24800c505b3403e2080008b08002ef041581000c0801ec700e26880620801db700112c80044d2e6c002a0800191041b08800e066e9c0096080026ba9ea0080660807ba10001f4800a0800f59005be08134080061f0217b881da796d44022e0802ddf004ee8812ca900100016068bec00124d1c00000208004191ce944800a04f6980008080981500066880340e8830007865b68000301264200018080169f030ff0803008006bb0360908026086519b00008c81020801af302b4c08022a3038c007401a62c0072080258100065080d00800a8b01293081ec08050030030a880f60800df300665480060800841005c40800806cb50008e,
  0x28ca4001e0a1cb8006018d1280176026b9402f8080011500cdbc802a04c158007a080018500f32c80108ea67c00020806f4d003f70810235ad9400600801471000f2c819e10000130bec90803625a65400e408005f36cd25c808453af04000a6e5620001e2191bc004e27e778011a05106c00800800133530f848004080277f06c5f4802408060ad006dec80362387b8008008004a9940028803c080b5af000220821a0850be100003c80fc0802b9701551c80aa01ab6000d008015bb05e7408180d2e04000260804a810005bc802e08003d1ceb9c8802a0804fa9001194807a173750000c2dd4c8001c0b2500003808000bf9994108006080d53500010c801008730c0086791fd8011801ac2802c408004ff0035a0801a0820b5d0014ec802a08000a3080013d0ec339006c08043250013408136080014b04c34480f20802ce904a65080a20800cbb0013948006,
  0x800de70130ec8302082bd8900020880b22fc334004204f3b000120802eb10155c48032080aceb0013e8802a0b1824000a08222a700138080a4080130d006ea8803c0801b2f0c3c40800608075d90091f480401557e4003e080015d26bee8806c55fb20005a0808a23001dbc801608001bb1c5c0080120880d400420336180074058d90046208040610003dc81980806faf0003ac8012081e973000608806a793d64001e0426480030080064901e82880300800ae70197588036033e040024037bcc00120800dc7083010801e063924001a1adf40002808661000120e9154000c082c740018081d7fd00036c808604f078000608019790ad2f480220808d0d001cc880e424fae0028808019cf01eb108038083329f000160801008189d7000b40800e088d0b900004c801e0693b80010052c380026080a4b9001a74802ad3d588001c08018d900f330801e,
  0x800e270205308036080568d00f5bc802e080001f3bebd880020801253038f0c80663f6d18007c0a83c0016e0811b150049bc815008009553b0fc4808608060cd002a3881ae034e8400080bbc1c000a0717d800b44066b0010e10fe0c001a0956800028c00ab000b6099d04001c751dac0086080e9e7002380804222373c006613a83000160808c810006e480500807bef0112e4805a0803865007d3080d00575d001a44788a800de08008830b93dc83bc74e40c006a0cb040001e0368c4001a06bb7000180800ffb003fa0807c08006fb0e37188096080b855000594800e019a60000608ee640046080229d0019f8800c080002908000b50fe011006c080028701ab3881b203ab3400422a93d0004c0802abb00a6c8802c08005b357f98080841b9518005e08016f9046b9c811c081240700130c809c080023b1319e4807e08000df0800101025f3100fa,
  0x80754d01237c80120802ed3067690802a39676401ea055de80108080408700064880e40800a9342ad70806002925000d408002cf39b36880940806ff10002a08186081143d00105c800e2c9788002e08002ab009f6c80380802bf30a5be480360807925001c00805ac31ed4002e080b5ab0055b081620ef24400c20890dff000058801e0805e9f01d9b4800608002590835a0805a2b6e7c009c3d853c00900b9da5d000004804c30de0c00240be62c00500800bc30024a4802a08016a908df80817a08007db023ec4800a03289800f8080191b0087f8807008012472a5b98805a080002b080026912e90501e8644dd400d63384a80080080756b000208804001d6e80006080006502dec4800e08177c70005908094080187715d4b8806c3d0d10003e080153700142480280800c4150b1348078081e4d900023480a80e16cc006e08069b50118288012080051115d63480ca0d6a10022e03a6bc0002,
  0x873b7d00005880101000049575c588048080035599fb88802c08005e70121708040052d10000c0801a11000ca8810208001c903360c80ea08006f1078f608008073e1000040803923001b488018159c4800901e7f9800240c7110006008000b508002d7033f3101260816fc900053480b00ecddc02023900c00336151044001208238b5000cf0800c082ba5d000078802c1634c000300805273000d608094080001da88ec880f20729f4002a18fb80003002a920004e7c211c00040800cb30014ac800e028160011a0aed1c014e080077905cc70803019b5700026763054006601c8e8008277594400260800101a2b5e8802a084c7270000a4801c2c202c00260802417003490807e080293f030394808a54d2e000820ca80c00b60994f001da0c2af400f608016970064d08058080d0150002a08030b9c94001800800e3521b6408056,
  0x4c794003c01c7ac00060801bf70019c8801256bbe40090080065507d034802408b71c00320801e2f066ba880b408024dd000da0807c025e48012008017f300700881920802c9f01ac1c801406125c000c02a8d4002e080013387c648802a0e835c04fe080392f00958881220803325093b0c800a0801a6b0021c0805c0801499048ef8800a0802da902a4ec801a088fb67000040802885dd900110028cd0001209f01c006004bf4c0064080a6f7000e9480360efd78000e47207c0030027fc4007208007550690e88058080161b031698801a08000e9080017506e02d009a0800011080002b95904100442a08780058223e78002c07033000240805243003a88803c03f7d00216080036da2f8a481c802d98c0294729334006407c1ac00420802f51015240801e1ba6a4003c0800ac10019d48056080beb100596080120800b0300183480666c6470000c,
  0x80975d000950801001f590001403c2a8001e0802e37003ee480120252f800b4293720003c02d5d80024043a60000408006a317da08800e02af04000611863000960800e95001664801801ac54008e0803e090009188018080549100a9f8806e084dac00be3ca890014c9e28e8003a0863abb00006c80503cdccc0028080a56100368480027f91300018075880006a080001f08006f109f4d5002608001cf09e1a08010293f4000260904a1f00004c80d80813df9000e84805431f35400100f672c02000712b4023a083a6e50002a881621f93cc00540800fe9002b6c804c0919a4005a08016d3000db080062962ec002608049df001538807c08000e9080028303bd0100b60ccb349000004804c080007f049df4800e08003fd0671e080d8518330006c01d368007c5032e000b008004bd8b7c0080ccd54c5800060ff6740010,
  0x375750001e08014e3000da4805a0800337080037700c961000e870994004e0fb9c800520230340008080799100247c80483ef0140016080010f7b32b8803608004e101c6bc80240951ca900000c802666bcd800780807f39000218813e0806b89009b1480a0477e1c02dc0261b4004e0800d7900412880f80800a3d3e916880400dc9f8002632567c02567063b0019280e40400800809ba1000344804c08053470002ac802c0803607003c1c802868e83c00180810d53000774803c08001af0128348002081b9b900010080780800679002950804c072ee8004a0800c5f00455c80728c90000018080021d01b0b08048080079d0e6d4081840802bf3009d68803c08056ad0006c0827608035a1044eec826a5ece0000023d847c002408000430d6dfc80640800a6f003114800206371800460800d3f69f03c80020488f800c408002cf37dfd081aa08007f7119f34807208006c509eda88074,
  0x4729800e6080016f00db7480fa080ddab0008e8802a080161300669c80aa08000e901402080880800e2f00513081a09b9170026a261e54011802e494005aadb7e8000c08049e1004f8080680802abb017ef0801e08005b30af3e4827008153e5000434808a020a8000780803b2d00055080220802a890008c4800608021b3044340808c08004a301934880a008059b30146b880b40800ceb016f80801801e7b0002426aa98001808003976e8a2881fac8dd7c019208bfcbd000040802e080c3e3000bc4801e02242800b619922c00d0080046300f60c801815c12c006028ab44004a06a148008226937c000c0800755004fa4804acf3d5800780807361000818821455b27000a42064c8005808000650484f881ce165984005a08003130fa09880e60800265027094824a08013af39028880d40861ecd000080804e0809de70002e4802208009495fe3e080e008fb6e30000208028,
  0x8001917938a48378085cd1300002c8012080163d000cf880160800e8f1299848006080647501ffb0800e0801e0703cc8c808208025270218d0801202e284000c0803d7b0091ec8048ca3b6c00441236640012080d34b000668804603b1b40012081849f0016c880f00810a2d0003d8802c2df070005236614400ae082f5430001b080a40891c4300003880120804e8b02fa44805a080026500b810809a022b2400a8aaa81c04ca082952b00024880a204757c002202637001be0476bc006408040db0008ac806e04d350001c0800b03010ed8800c08010872c8da0809e180000d22a00c8036074858007008002ef0cd458803c63d4a0002408009c7001d88801e0815205001374803208057a1000b1880902c8d68001e0dabcc004e0809c2f0026008006bad48c0036080be27000818801c0801e8f019050801208004070047ac80061009e0004e0800527007d9480d808048f70186848066,
  0x80189d0010b880be0803cdf0003fc803c041e7400085ded2c00840802b3f0b0a04817408006d300ab44805a1d3b40001e0663ac0034080836f00098480ce08021fb000a008016080e01d002ebc80aa088968f000080802a08004e1016eec80040474fc003805cb640022094af7f0000308018080062b007140800cb1b9b80014080092b006700802e7e705c002a0804d2f001f5080ba28e26400ae080c0b500228086d2080fb7d00015c80d8080602f005f0480265cf1e0000c03ea68003a0b77bc00bc027fec00165b60b000060800f5900240c80060801edd0069d88008080166901f0a8800c0801bf7000a708060055e10000421e6580182080486b017c14800a0801f971738b080320aee8400180803d7900484c8018082c5f700007480780800509020a8c8060080a5e3001a4480280800251006174802c08007c9002f9c8046080a9130011e880500800e9b006878818c072ad0032a,
  0x80e1bb0002c0816608003d10134f48008080061704dc74800a37ee70005c08002e3004f2880300e7bf800460800dfd00c06c805c0815b0b00012480122136d00162110b1c001c0256a4004808023b1022a7c80a4313d9c001e169ac00046c43c5c005a080076d043b00855e08002e703c9548300080c8570096b480260803383003008803c08002690621808024080366d00db58803008022ed002ba880065bcdb400240801ba701270c802208006d30185408042083e8810000cc807408049690319ac8036080b52d0003b8800a21ce6401500800223080037300e13d003208011fb0057d08036080173314393c806008000a3080018d12965d002a081b64f000cb080128383e4000a08000c503c7f8805a0eb44c0020119bfc000a739590001a3f2464001008cc863000024801a02bfe800ee0800cc7017f4c84a6095f20000ac5df9c000e60e5d0002a0879fc10000c480b4d7992c0006,
  0xbba05800a2108d8c0042549f00000274c32c00700628140008240dc4009a5be79801161535bc02a00800647006e2c80044c191c00381624cc012c082619d00041c805e7f536000420800b65216a5c8038080029503749c800408058a902a72c800e986c18006608024cb01fb44805a0bf2e800220d809c005a0802b33019dd080c60800dab0074c4801e21aa880042093c51f000024800682f4e8005608092410003ac805402dddc01d40800bcb4f1b8480be0804d59040c808024081c4510010f8803e13d51c003a0800fa100b208805c44d8b001ec080012508003e50254d9003a01f374001808001fd049c44803008016a90015e4801208042d3013fb080ae0800f2900108c804208001df0b6fd0817408019b10021a882462374ec00a808000f1188604803e080179500a13080180c1c40001e03a3dc005202efe001ca0800acf009a948006,
  0x996840000c08002412dd18880322ab0d4009008dae4b00002c8088248b8c00480800971001fd48006951768000c0801fa500bd60801808039a70131d08036080371b007dc4801e7ebda8002a9e6a9c00540809b590030e4801a080b3ed00039881904759c8000808050470002d880067b2f84000a0c7f6800da0800277005e0c8010444b4c008c12d79c04aa0801aff029128801c080010d12b5b08002031d54006a084096f0004c880020816b1f0002bc8036424418004c0801a35001d1082a0601f500042148ecc01288a84f400040801a7d09ce948018b573dc006c080004f1d5b3c805466d20c002408017b30068c480624340d8009002607800480800481007c58809a5ec944005c0426bc00f408162ef001f7480c207b3b001e415a93800802568b8000a0801acf00945c803220d730001e080035b1ba3b48046,
  0x856f050000448252080007f01d5f080587d2bc0007808164750000f0800e275d8c01120800aed00bf70800ccf3258003608014750a64c4800e0a4db000663f65ec00be080021d316668808402ef20002415e0b8002c08015c528010080120804bcb007f94821c08005f3042c5c80e80aae02f00000c802608023b101c1d8807c080095900a6b081fe02904c02040807db70007448134052444001808001b1010c4c801eb8ddf800425e774c006608003470ad7c88016080143b073fbc800604ca700078080c71b008640800e08005fb52e9bc802a391af0000a080061f01e3e48078025c1400ae04b930000e1829cc001608008531179a880620806d0f005e648046087e280056620d1400667701a000040265080074080004308001a51f85b101b02f91b0008a1e9e0c04860804087008330803408000950543a8800c0810df50018f080b6089431f00001c8022,
  0x3e61b000529f58d40002085f5800180ce3a80036081576d002aa48012080458f0042b8801e027a9c000a08003350315d88012d8909c0048087783900003c8030086c8710000248042080519700b70080240800059b37b588012081c837000174802a02db40006e08005bf046a8c802a08005cf0035308052090c3c00d2081b57d001ed880800800e8f0048b880465e9704009c35511c0164ae69940006cd177007b40801c33027be8802608039ef0045c48012027ef8002208001af00926480120809985001ef08002030bd4000c843ecc001e08000c5080031d0203f9009a08001b700ecac80064a4258001a2e05040004080769f004d7c8024080013d080037705bfa50044a1fe0400a2080002908007cd0844b9004008947800120800047080008324cb1d0024029f4c000244e6e8002808000c70800107014f29002a646aac00383a11d40004a0d58c000808008290024f4806c,
  0x8002d705ad688066080c27b005b2c80aa0800d810328e8800a33921c0018085e89b000084800820dee40124080038b049e0c801e080bd9d00882080500800eb700214080180802e97019010805e080f0a300018c81020211b0006e080094f00292c804e0825015000338800c08085a9009c40802806a3b0004a08008dd006c1c807e08068ed0078a08256080470501578c80e00bd08c03400bc16c0008080a5a90009f4808202e020008404db08006c080ebed000180805a0807087000624801473e0ac001e0800191089258800c08019b1003d30801808001e708006170093e1006615179c003408001c108006d30106d5001e0d7c7000080800371008de0808e0900505000024803808031f7000e6c804608000ad01ae08803208007bb916c6c802207c4a00002795d640022080762d00c31880e008876fb000148829e1244dc006006eafc000c92d7a4052a1d16d0004208012bf05fbdc806608018fd000aa08168,
  0x7c2c08000c20000072bf070802a0800a81003c44806408004c1008f04801e01bac800387f87880022080015d00ae0c80200803c4301253c8018084832f0000f480040800af303cd8c80122a9f18003608000530bbb9c8012080f26500094880600800a61120348803e07673c00ae0a0a60033c114278022e0801d5d00463c8034096260100000c8020cb7314001c0835171000864801a0e28e8005413f1300288080052900b54080b4641f6800640807075000c30806c081fd030000a88036080b1a900081c8032080036d26a628802e08000d318f2ac801808029a10028a4803e08210b5000160803604372c004c0800419ca413c807208003e5008118800c0b8ce00066020b740024a906d4007e0801a11008490804a0807e2b0004fc80240a9db4005401ba7c011281220803b408008ad007bc0805c48f568011a080017b117ee480b808000a304aff4817c08021a1001e2c800a,
  0x8069c50008c080d20801c73001324801c8354ac0006080087101b258806c080011b122e80807a0d15dc0046080063d60960080240b803800302b34b800481800007080003b4032d900e008015650c251880880802cad003f488224594650026208006170040bc82b882865400380805a1100970480fa80293800020f02ec002e0825dc90001988050081430b0003588016080103931527c8002313d68006408000e32b67a0803808046c90004d0809c080230300077880c408007790fc030805003f2f0001602c2d40020085927500018480220802c810022e0802c90ace8003408006fd0224a080740801e89029d88802208001c901d0ac808608050fb00056880ca08019b103adf4806c0801c5508153480745348bc04d808145cf002a248024049aac009e0800b5100382081080800d0100689081c008001250c3a50817a0f9b94000e0810cff0003808030026f20005a08003770268f4800403c6e4000e,
  0x82b26b0000c080ce15466c02ac19e944005a0a463800540800b3f001670801608609b5000054801805c934002408004a9a64b8c80060803f8b0003c080c00800aa901d64080927e640c02340800b29048ebc824608012af00ebb8805808123dd001458803cda0100007807be70001e083a3d300024c80385cd404003408077b300e934808606bf50004687ffe400562db158009a0213fc005a080058f009090813293696c0002179098004606900c0008080010724c3048046080047f07cec0800c0ce3580024024120007e08033a10005348092087568f000140800a02745c00c83441440016080015d01287081c4242fc8002408147dd00082080460803c01006cfc82885b4034005670b29800580800175ab70f88230d3e00801b003bcd800063c18ec003a0800959053fb8806808038d5000a888048725f980024,
  0x800a1f00408c82a676ad90038608015c100e9a48154321624002a0834eb50001f8800e46c92400220920947000018806c08013f300ad70802008014e7016310807e080203300610c8006a8ed68007c0e94f00066080a5df0001a480680802fc3077e6c8036cb74b8001e0809a91005b9c803c08023f900a6b48018106b14002e08084830003a880b608003a9196b1c800a080402500d098803e0800c731ab0dc80b4080dbcb0005bc804c44928c002a026fe80066088209f0000e48030083256300092480622fb2b800040801849049a4080203fce00003608005270044bc80480810421000d34804e080006b05855880541608400096080670301d504819808003d105206c83160800c9500e628806820a598000402f6a0000c0800859008598802008001d302a02880120879ec0034080340f022dc480a808000591d08bc800e080f2db006470800a0800851c07f8c808608003f572a630807e04198c009a,
  0x68a01800c002a378021001e7c8003c08038dd0416d0800c080063d0c85c88068119e5800580aa388008408000c5377c7080e02ea6f000401231b000f008001b108883080b008001df02b45080780800107080011506db410154080006124d63881a6085f0c003c05f3840012a2caf00096080074b08a52480540817549000994804e0a9c40001c9313380042080146b00843c801819e38400020203f000125346ec00461ce960000e0bf32c0016201828013a1fa11401c8080020902a69481fe08011a11707e8800402f43000363b7e34001a080c8cf003d1080c4081be990003d8801a0800305197ef4802a0800dd5003560800a080358d00e874808c27b29c001c080045d08005ad0069b5000e0784a00058080007f082ad0806608005e753f1848116271598000a080ada50001ec8014080245f000ddc801e0828df50000808024390db8014e,
  0x8053e9002aec8010100004719797cc0b4080077301d22c804a173f3000040e2c3800320b0d3400660818b4d00048880180320d800d208003f51ca11c8036a5ab38014e08005090b9d9c808417c5ec015eaede2802bc08009f502aae080ec19ff78008208dc0c006208059b30038808006d380a4002e08014bd0651a88020145198008a23335400900f43b400880805297000c6c8002084063100029080060801cf3034d748004080b6db000f6c801a03eea80142ac335c000208011690032c080ee359f1c00fc08167410000fc80aa080156b00128880dc9a67a000602971e0008c08000a72de13880ae080150b16ac448246080268301daa080cc080011900d25880100818ead0024488092081387f00187480b808008bf058d1c80440800e3b030cf4806404a184008005bb1c00d20817c63000aa080b20808e8d00237c800c1bcaec003e080d655001fa88100,
  0x805399035658800205c92c0078080042d90437c804608327e5000078800c08023030025b0801402d8f8000a0356f4002402490c0006080bb27001b008068093697f000010836c08097a5003ab880be0801327054f6c801414501c00400815f67001164806e0801a7d1553a88004040ef000020872c7300002c800a0803bad00424880382dba680034082c3bf000060810a080eac7001e1c81aa080016f047af8809c083d57f0001408016080434f000a44801e080035f007d58809808044170420e880d80800971005e888108084d2850000588094150840002a40d3ac001808000b3080038b02f43d0066080010d010ef0801e0416f4001e97e618001e080034700623480482950bc01d608006ad29f6008166080b71300030c81d407077c001e080b6e3002b508084080019149036880183d03f80042022d1c0002080038b006430806604e40c00ea08000ad059e10805e080001d2fc0dc80d208000a708004490377110002,
  0x801c3d1793608006081685b00010480fc08004bd06fe5481fe08004d5031960804208006ad0138a4800a08b9c8007a080448f001fcc802808104b3000564802c083a9bb00022c80a01da0fc003836739c003a5541d800360802813007eb4807a0814def000ab8802208004ff0193a48098080025f0ddaf4805a080139f010cc0803408002a14d0fb882a608783403060821d970003008080080017f032e008034080006108004cf0a91b9004a98e9fc001039195c003c0801ab91bce4c833c083eec002022d7ac0018ab9dc400160697080014080059302cbf080040849ff9000198800e2a7514002e08049e7000ab0803808092cb008d4080900802d3b00106080420841e9d00017c805a080017b38c4f8801c0809715002190803c1ff36800360806fcd0017f4803802e4cc00060802c930a25f080285db4000080080025f006b00803c0800c9500c02880ba05b24c00ea0ef5c002320388d401da,
  0x813d93000c8481ec080059900b6c48128140c4400643726fc000e08000952c7580801808015c1001ab0800caa0ac800844f1210003a3cf834003602b53000ce08006110e3e048028081fc9700012c802a0802a8b01c470803208043cf002eac80520f8bf8003029c478011004fa780240080907300e8a880b208000a70800283016c8d004a2a3bb00094080759700c648828a080c9b5001a54813003b1fc017a08012d1019980805008024c500c3e0801003a4400002080035f00d8048090080020b080033b009c7500100a83540008cb08dc002e080019125ddf08008080036d03dd00801608430b10003cc805003601c00120800e17001eb0800603e78c006aa4dc90009201b5e4008e345c90006009573000f60802c3901e77480080911c4d00001c813608e2480020080788b006f28800a082b5550001ec817c121ebc00e20815bb1000258820a20f4240002,
  0x274344005c08004b101a1d4803a08009f7002718800208077cf00158c802e0801fd30e7e28808aa5318c00c2159ca0002e0800c25101b748060041bbc00080802d430027f48024019cf400220805aef002928802604db340036115450007c050a48000e42430400100800611080065500366d00603584c400320825efb000278803a33d5fc003e08001b10512c880be08170870000cc816e43b39004aa7f9c2c0122080033708006ad0049b900880207d8000e0800bdd05df14800407f164002a080006b40fbf08014021458000414c8800128080007103f250801e020fbc00ae0325b8002e08020ab00c77480480cb724004439722c00c60804801000b78802208005651d8fa4800c0847140078080063d0042fc804a080138703a808801808091f30027e8802483e7c000be08004b1055c748098423efc0210601bdc00ca0800fb50169e0802a,
  0x278da8001a08002dd0074b4801e080116f15ca18813c08044a100114080621972040006248990004008016690212d080260346ac012a080281f03669081ce08007610399cc800201a5100006080075500223480480802d8900067c80460800f5b345648809e0da7ac002408151b5000124804621ef880104080172700265080301b8c90004c716c2800fe38ffec00be100004308000530e8e0101b8029f30001256e2bc00282d369c00500801ec1001c0c803c04a68c0066ceb04800480817a350003c880940800035332580c0060745ec00840805c4d0026ac8030283f4401b208120d30001e88048414b08002e0800239a61bd4803008007e104605c804a9b0d0800b208007c94a723481226414a001ec08010c1003ad8802a080092344558c80220800abd073ef080600a7070009625e7a4010808ac0c010a0810d81004ee082ac029a980022,
  0x8005990e7d90803a0810edd004e0c800c08334fd00039c8042073c20001e07433400140342ac0010080015108005a7010255000e6c574000960806ccb01f094805208008f90020d080aa0800083080016102847502e6c082b001520800a752f847480a80ffc0401360651f0000e215984001c08005030a79048036080052900c57080260ae91c002e240348008408003d7043800803c0800dcd56d67882420802a5f0059b480a6879cd8001208d2c4001ad0d6e00016080059f0f42cc8030040f14003e0d31f80030646628008e08033cb008a84805a1719480002080534b01447c81c208017770516e081d208093401260800a6701a3d0818e2c7cd4001c080044f0afee4804208026ef022608801808006df00835880200800e6b09d508801801dbd8002408e9b1b000050800a36324c00c2080170f008eb8800601c2dc014208071870005b8826440b300006c,
  0x533d60000c08028f7000e58805004d75800348e1dc0000e4af5b40016083474500007880da0800761002ccc80fc08005ad91030c8096080025900f0a0808408310bb00005882a408642d300003080ae08268c900048c80de01f4b8001809106350000488054be0c2000b60635b4001e0800acf19bf388028080193300091880266f50d400280804409006ef482460800c25024e408224080509f0010d8802e080125f0223d48006080178d000d5080a84bb34000240907489000048805c2ac4c0003003272000b40810ff7000da8802408f7d0000608007b50341d4808a0801f85008810802208018fd00db6c801ad8b9a800720e7454015c08000fb08001bb12e06d012427a94401dc080085389e5ec8024080048b0048d48198080101f00b42c803a080044f280410800c080003d0eec38802a0814b33000714801e08008ad0240d8801208008dbbcf7fc801a08044fb0022d08016080197913d72480509212ec03ea,
  0x328464019246b3480012080107b0016a48050080298f000b6c80c01b3044005e08168ad0008588122acd764036a08005e700f6f080b008019fd0053b0800c36ba2800220c3dbc0018080127300bb8c805608349550002d8800604c00400e4169e7c00180223fc0046056208000808038dd06281880ea0800529026ac480060800269035ae8809008378cb0005988036080474b022d54801008083690011f48012742128003e080068501bb54800a080782b0004f8800608b0ec0050163c6c003c0812dd50018c4801e08006fb9e207880a067441800080d7878000604b50c001e403780005a080062b00b26c809a08001fd0792a8815808010a3074168806c080015d0fdcf082521ab30c030c0c5e8eb000004809c96aa8c007c052b240044278da40034cb64e4004e103428008a01e294004401a134005e08008e9366cc08030,
  0x1c8f4004e04189000e20808ef7001a6480e0031fb4007c080139d36c24c8002026590008a08016e1027b84809c080b07b00a6fc800631e6b8001008000a3021e58803204eb74024401f37402de08003fb0381b080280452a000120800d3f247d64803808004cd011ee4803c1e785c006408018a700426c80a208003fd04e8b8808073b7b801f608157b70001a4803e080031302906080a07f2660001a080568f02827c80220800233009ca880d208006650045b4802608000174755b880044f35900044085943b000038801013a568002c08000e5026a1080480f61a00076081cc51000114800602e6c8007a08240ad0002bc80ee081b1490005e880d80656880038020d28019008005cb03b448819408029e3000610802e0c81cc00c8b183d40094439ee4003c080220300ab24801a0801d87101db080a8100010119e5208028080033b08003a9007231001a01fb4c00b8,
  0x145f40002408014590068c8806c17542006f6081bd4000608007510084f8802208055f300a494803c08007cd034ac48026089282500002080660800b1100fc64803a08030670020a0800c7de488002408002b314fa00801401c408005e080268f00089480560e8030009608072070013c4803a0801e0b0009f0802002e630002808002ef06414080481b31b0000c080021d012948802c7b61400048081eaf700037080400800119560af0801e08039410017f48012080f82d0061b0800803e6c000d2c4624c001605c6d001fe044694016e164628000e5d6d2400840c8c8c000a6100e000180800277080045d00969100560843e7f00047c80420800f4d359080801e0804a7d00242c802a08021c704d750815ccf0238013008103910006d8811c0fd8a00066080027705eb6480580337bc018008002d7c7cbb480660212e800060820c0900021c80440812715000b3c800c,
  0x5f140008402a998001c11e68000020801505364f3c803a01dbc8000c080316d026a90808c0801079001b98803a05a564001408000a3041e2480160800043080014b29ec51001e08028ed0495e48066080013908008a500bc2900429b139c001e08d8b8d000078805408000bf08001010bf0a10062086740f00005c808ec58a40001a15fb4400160800257007aa080020560ec007c098f4c00200800139046eec803a01c170005c3a00e80052050e8c059c65236401ba0877377000168800c08080bd00057080302382f0000208112b1002444807876af54002a2582d800061120c4001c080536302093480020801da70074e0801c0801381017268805a087975d000024805a525600000c0800053080009727c79900080801f0f004198801804a108001208003ad00fcbc8082978d80005a080064d012a5c80120800acf00e988805a1383cc00de201b880014475f9000a8,
  0xd8f3c006803e2840016053a18019a0801607010bd4802844862c0024023b2c007208006fd002f88802cb077600018080dd00046577fa400240c74c4004801d8bc009808001a51be17480d8080016f01e9dc84140800f4700482c81f20801a2d1252a0801c08065f3007b18802a425bbc003004ef6c00a2080129700b310803208b894b00001480160a04a00012bf8bb400140801c2d08d4dc80160487f800301d6028000e0be534005e03a350000c08008e9057468805a0800161191cac8078bb8b04001e024888001202ffc400741c946c00880804c730110948066080003d08001cf05b4d100300800c8927939080083006a00046084b4d50000fc807208004bd5efef0803c91099800140806745017a10802412a8e8005414a8e0006c08008bd003f9880540862a0d00026084b0080033700e800800612b114041a,
  0x8060bb0002f481400803277000af4800603d31800880800bc30116e880180f4878000601fbe4004a08099d70035c880828bd52c003c080179f01a64c8012cefb3800a2cf77ac006e08071f5000cc880f68b69c4014a08073bd0005c88064080005308002bd10de2100c819c490005418dd18003008005e70139d8801c08004d51178d080200800241009610801c2e1aa800180800da30a8fd8801202b4ac0026080c461005ca881801e2ae8013211095400049deb04004208057d1000348803c0800d3d0110d08072022fa4000806940c01f0889e5403eca94d4c000c0807d8d00047c8022080030100e1a8810a08233270001b4806a08028d9000d208030080028d006c00800c08012b9004c68801808005bf008fb8800e04baac00460800f5b0178b0800e0a8c94003423d18c016405ef4c005e054c48001403572000300800d8b02f480802e,
  0x80069d25654080040800a7f079b188048080108506e7a8801803067800720801b83043a7c81dc2f233c00d208aa67b000038807e0829c9f00008c8070729f3c0006084c543000030803e04fccc005a08001c900e420804e0800bc306659c80a01fff8c00c00800d13002f9480120803209000ba080600804be3000ea0801a0804d2900071c801e080010d09b5f0804608025cf000654815e0803af30490e8814216025402d208001cd6ec00080240803707010748801608010510018b480d8021c84000c0833a3300012c80121ac3a0003602de1c0048534f840242080116f0ec96080243d5ea8002408007bb043630801e080772d00104c805a305d20001c0486180074080730d00218080400800095018900801a080258d017af4808e02eef000d208008dd005334808a186df8002ccc72a001960825ef7000684802a080016108001cf0565e1008012d4e00028021810005a15540c0384,
  0x47a83c004808008e90048bc8058083aeb500020480fc0804d9500030c81b239dac0004e6429ec00a8080c137004d6c8460cedf240078080008b8e7e5cc02a08006f10c9cf0801410a788004808000830e24188010080041900ddb880da0815bab0004ac800a0803835000ed0807a08026b301b1848012028ce8008408ffdf100005080360801253000fbc806c080037701dbf4802e0800a1306afb080143315b800280ed078000c08017d50767a0803e100002fd2bfd4806a080f961004170811a0803c3503fad480b60808bdb000310800a02eddc000825cd6c00160800abd0476a080b60871f630000ac807c08004b11c371c80740cafac008a08004e191b44081c208950400100809e3b002fc480020801aa704a85880361403bc020e08005271135508012080003d0800089039da5003c0a87ec0018c9ac2c03200800329004bc48012cee96000520993b4002401f38c0014163b5c0006,
  0x8007eb03695c803423a78c009c09c07b300000c82000800407012b9c83fc08009eb0226dc81865d06b0001608075d900beec80060800cf104948880360807b17001e84801a08005bf0059a8801001f7580006bd9444005a07e978002a0935b71000024803c164cc400380c55c33000004803c080bb4b000824802408029a70b59fc810c080016f073cd481be082037700018880ae08058df00050c80960804f09000e2080e8194a3000300504300066a397dc001a08000ad020710805e084bdd5000054801e02b938001e080abaf0006b480061b7a10008008f8cc5000010811e08001610800191013105040e048528001a08056ff000dc4800608002a509fc2880180802dc50009b8802a03208c000a080001108002573a980100360800e5d012d8c80b4085b06100015c803066ecf400b6ccce60007e01e3d401a20801e8f04d16080600800089080018510f3210044164fa800580800ac126ea58800e080154300169c8018,
  0x8007570064c8806e08027a700869c8018080078d88289c8234081fbeb00013c80104edcbc000870ddec004c083f2f300041480660800c11205620800204b004002e080067f8bd40080480803277023eb0802a080329f00566480440d64fc01123f315002243e9308032a79f06c000a08002ab0147c0803215a384001c4df634003c08003b301a9dc800c02a2040038078fbc00cc08002ef09d8348012080102101d0d8801804fe0800040800239113df0800208009550020e4800a02050800fe080016101dbe4831c080003b08e83c800c0411b40012083d64b000348800c08001f7022410801e08024d9000ccc800208020c500d8d080462125bc005608006fd3c8bd881ea0800f310025448026043fd80034081692b002a30802c2f423800ae08005ab01045c8052024c48008a0802be7000a2c80180804db300ccfc80b628c2b8001c043fb000500800115107090804e,
  0x83eb2d00005c802e08000b3300d6880120868d7700008480780804e9b021c2480544b6624012e0800047080013376253101e009bc1e5000010822c14872801b815cbd8001e081a64d00008c8004a4bd1c00368aa6c8005008001eb008978810e0801bd10de1dc802e0805c050008a0801201c3740008454f0c000a080064d002aa880300801445001cf8800608000e908b37480300800d2d01e86480d20801bd9006528800c1bad1000c2047c8c00540800ab50942ec81840adc64001808000f10454748036080008b07f3808078080150b016a7081640800167080030506ae5900a6080032900495c823408167cf00017480064dfc88000e52a2340060a8230c01980802ea500664c8016084b70028a080149f2f608480a20801867002c18804208009430c5614802802b20c001e049698000208042e30005148046088e01f000078801e08003012bf7dc804e028b0001b80669d001d8080018d025260803c,
  0x6c8504005e0937acd0000308224317e58010c46c17000a8080026528c02081e2080080524787c812608013af03157080be08004eb32e40480383f451c001603ea180026019d0c003a04444800060800355006ce480240800e2700288c800202d8e0006c08244930000c880a80a3ca1d00000881aa080096b15551c808a08001d359a6d0801208018f5002a948016080dd6f0009c0808c080026b00cfb8801c0801d7500c7b081160801999001c6c81ba080080f002fd0844608029ed00164c802808107c300293480440810da700031c800a080040f08005150088990060080092f0d51c880a22d3f84002a0dd58000440800cb3016738801c72ad4000960f52d4005c0800e2f007a6c809002bb7c002401ca840190080b6d7001cd4808c080428901e064803a08035170673c8800c080010f27f8d0800ebfb9e4003a0807861008b20808c0864321000038802a064f9400602650fc00e40808f53003d6c8024,
  0x1450cc01060800509014328813abc1904008e07b408000e084d7eb00016c82ec24027c00081eca1c0012210530001808911230000e080de071ac4003a080025f0385b08006d963d4005a085c155000030800e080025900895c80dea0e48800400cdb78000c0801c3d022ec0800206e4d40076080052f004a1080a80802b6d0006008002080025711176482701658fc000442984c010a060100019804cdf0008e0c4524004a08149e10002e0807803a4b00010080009767263080122eb8c4006048567c0042094d0df000018806243717400280e340c0102019f50005401d1180008082fa800060b811a9000004803c0805707011d1c807c080051b0178ec8006080077300ff90802077803000a890dfc0005a08057d100e21c81c60800b8906b280805a033444004808000e5014394803613c4d00002,
  0x803091005928800208000bf08b2bc801e0801ba7006868809a0800989263a9c80200806f9d00116c805e081a3f5000a0880387ec3b8000ad3f20c001202c5500068080005323c00080660800dc90333d4800a08045ef004b60802408055390017e88062081436900377c8024080da59003bd480040802ba90c122480a408159010000c4802a080016f068bd88018065708006408007c95b2510812602a3cc02a63f87480032080020b096c1c803609b9b0f00000881fe080b08700039481a2028a580084080160709c78080300800d8d334620806e0803095000904803c01d66c001e4b9170002e0825c81000144800c080024b08002e30409d5000207736800580c5f580048151c0800660b280c01520519f8003a0800011187b6c809e08009fd00599880420ccf7b3000004808808002f90a986c804420020c036608001e7137ff080e2192b9400720805ed90056888006b09904000e080006b0a6a008036,
  0x3f260c002e280000382e300c01a0800a7b00a49c8022021498015005cb98002608226810002fc81620870c9900006880120811999000244805a08005b303b600805e0800df300126c80a826c394000604e91800060801a891ed884801e080006d08002d702fa61001e0800bb7667554803c08010a3008a6c80cc084eeab00018c83b004f99c034608021b5000f78805008180bb000de880540cdde00010080008b080017533ae010012067bcc00868d3e5000241b82880036046a0c0006080455500dc708022082c23d00008480240801a030114848048826e3c0020089310900005c807008160a90003e4804e0800f672e3fc88020080031d008a0880dc0802e9d0ac8c080740800e954a23d8800408853000140a17b80024083823300032084ba080044915f2ac844004b3ec001608001190d05c0806c059328003e12488c001c021024001808151c3001a4c808429e584006e08067bd001a20801c,
  0x805fe3016f44819a080d523000280804e1a8a6c003c080316101df2c80222640d8000c080059500d9508024084b395000258804a080108509659c802402d80c0064b5200c0014080035904728480220800a7b0459d88068080235901a878806a055ee4005a21e2e000cc0565f80038080edfb0007d880ee09ba84032605cfb001ec0a31d8011801f6f8006c084ca1700033080384c20a0003691081c003c08001c970c70c8018025a5400102f859c0060080e171000594800e7726f0002e39da1c002608006df0068c8801008002e300604880cc080184309df50803208ed1a300004c8006080011901ba0080040800959d6f338802a12a29c010a0801877001c7080643ffa98009808080db00042880ee0806f17004344803e080092b001fc0821c0735980276d07cb400060b26f00028080539f0009c0800208d191d0000148022084360d000408800e,
  0x80130709d96880300945ddb00001880240c94800024080005336e0e880681c3088002e188d3c0084cce3ac001a071630000a080419300101480380808ec70035ec805e08024cd0217b0800e24850400160800d69005aa880b015eca802ca4b98a400820800061024a50811608019ed00716c80d208002d703de80826a0e059c00f008002b30624bc814808007bb05433c80140536a4003408001a3080038f01aff5001e080010700fff08012082ae6f00006c800c02531400089d0b64005eb04b280008080543700eb28803a0d23e4005418e1b40042056c58000c0800b511955a0805c08e99810000588030080a6d50010b8819c102e7000de08000613c1ac4800e08003cb0099c8802208009a900b6dc8116026ae801f208004fd0fa91c80100800a9701583480180801db7053b2c801e080002f05257880328a5824005a0800c5b1dab8081ce08001070691cc808e08000a7080048b016849008a,
  0x147b28002a0804ed100d23c8002081fce7001570807010863000120803d7500e8d4802a08207f5000768804208013bb001f2c80207d176c004c0800aab0035f480720807b190006a8802002e708000a3f5a24006008000f101b24c802c07db6c00b8080a1530043ec80b40800c2f01c89c802c081c451000364808e082a6ef000060803808004b100c8f0804e08015430fe7dc81620800af3004f30825608000a704b56481020800cb9001320810a0801c2d0a8be484486f20ac0044085c7c70001ac80280800aa90d068c802055e40c00463b48b800900dac88002c0836d5b0003a0800cb5fa6800040802069009300801e2d75cc001e08003fb0981a8801e08b4d330000848012034e780042b1159c001a080ce15002470801e091cd5f000044801c08002b302eecc80384a8fdc002208016c30027a881dc19c37002500800359007ad080da087fec02da0811cbd0023b881461eaa44006a,
  0x8000c1027948806608015b516b66c8048080562f005904808c19d53c000408512b30002ac8048080380b00567c801e080083f002df080b408062410227b8801e0800c8974b2248014080011b04aeacc0040801a6b001c2c8006353a90000e0bac1c001cbcc2140008080003508000c50504c508108aafcc00b43fdd4400040800f2503264c800c08002b3161994800c0a2f9c00300802359000744802617410000100801e170010208030080018d08003fd00d08100020800745097cdc804e08005cb080074f0041210052080a22900066c804208000350c1cc8803083d22800680800d010403888058080bd6700142880360801d750034d480306f8cdc009609fde0000c08003ad0048d8803808768d900011880307dc4c802ac448be000420516c40630080d98100028c8010035d840072111e880008080032b45cc9880460c3564000e08000fb0800151096801003031a6e000280ba510000c02c1d80018,
  0x8000f12bd3c4808401f7f400925e78d00010080037702f3d0802c0800acf011528841e14e08c02e21c018801b80801bf7022fd8801808009e3002398801807959800045f7480000819cfd0002a080013703dd2c80240810dff000904804206ccd0005a086c2ed00002c808a6a1e8800103dd8c8008435e6200002080080f1520448010080368f00192c8018080094d004adc808a080006708002a504a4490026080083f01357c80160800b2d003480801408003f10458f8806604241c000a8ec8d800e4048b700068080ed55000160804652cadc0086080136703b978857c0800c912191d08058cac1a00072081eeb10000e4800e0811f590013a0807ec413d400060803dc100f0c8801602175c02d20801c4514fbd8801c0800745be7370801a080138700416c80a6589470000e08153c00340f75e4000c184134006e0b38180052080a80500039c807e,
  0x46cb680012136f340030081045d00017c8012080d013000560805e0800a850056c4809c08008bf0857c480500abde4001e43741000040800551be6b18802014f3a8004268b9c4004e084b04d000088803c08d9d0000c08072670003e880481407b800583856080026081ed730000c4803cb39644009607a13800220802e2d0086f48012080031d0137408078378ed0020c08d508002e0808425005a3c876e1d7780001206e334003602b3b0000e080142105070480180411dc00343aab14001a0808c1d0050c8801801b628004608000c108002390143dd001a08009550c2a38800ca28200005808001a5079d10801808013690073208024080048b032208800e13e16c005e080007104980080060801ff3074e4480086981d4003a0800cc777bb90804808b323d0000608056021634006608009a302f5a8805e0cecc4009208031270029688046,
  0x2aa500086102e5c00280815f2b000324810e60df68002a08005f3034b0c800e080176300107880426adbdc0078080020903875c805a0802a890a96a0802a080acd900c42480100215dc005002239c0040046dc400d4080bb9700a31c814841001c01aa080178d157b00801e08052bb008f7c80ec47124400fa01f818038a083cd2d00038480800807c190017148034086611f00021c803c080090537f1048048080374500243c804808150b9002ab480c605a4f80008082b001000118800c08032290040d0802a0cc423300000480064e11f0002a0b245c004c080260506ae0c800e079d18004204a1ec00660b69180046164d24006208003470181e8805a026ce4008808003cb60602480b4080305b01335c82f67aaa9000281473c0001e081eb2900051c802001f40c013008079250005f483f82f1b0c00888b5f24000c0800bcf0574d48002,
  0x49ebfc002a0805ced016f888024146c300004080032917b1b8802006abb8001c0482700026081405300215c80848b1ffc00280800e17004674803208056d50057c88012100001d080003b13ae85001c08007c9004f5c802a11cbc8000e0410540112263898000208016550395bc801e08003b9080044f004719000a0319d400141501e4002a08198670005d8806a08331070002348158847c1c02f40801f0d002e34807c09dcc7d00000c801ec020b801408af51802b208022ed00153480660d3d480058080468b034de8800c080016702031080aa08587830000c4800608cc0eb0000508022080bc1d009534802408000291b5d3c8012080631d00894080840805461000ac880f20bf1640034bfd1bc000e0822e85001370802a0f940c00120adcd8000a08058df00a83c809012e84401c40350bc042a170778005a18504c001e0801db300985880440800eb9005ed08010,
  0x7a5dc006408041bd019a4c80da0800509acf508803c08019a90ca3008066080355102b63480fa83c940008a025c7400300910ff5000024803829031403d866c22400840800e870036c4801e05a4d8001c08004b1024d508002080013904bdac8064082abbf000a8c80541fba7400680e678c00ca08001373955f8807208031610163ec8018080824500024c81443179c4002608000830455b08028080a0e50001e080263063a402460435580012080250101636c801e0e306800a0092da8001e08c9a7f000054800c0800239006cfc8036040908001808181db000198804a4cecf4006c039184007608002a58dfde0800e5318cc00285840f40056d6a42800a0080015d31d17880480800d03002c8880300805675001218807e0800e3b2fa96c805608000530f86b0816c08009a300a9f8839808591350000f881f008023e310dbc88072080033d05529c805401ce840098,
  0x8000b302342480080810f3f00265480280804c0f00054c802a13b528008419fb0000240800b2d0af7288024323370000609bba400121ab8c0001e1abf2c000c08001070428c4800e154210001208018430cfc8c83400800125080029505630500a4105ee4004008001f358f0ec80846b5dac0008021c34002a15ed58004208002e3077aec801e033ce8008e54cd14000664b7500066c6375c017608004cf00e0188162081651f00025c803c08dbf9100001c8022081e07f000108802057326800640803bd104b270801208039a7001aac80420802291008268820408001e718ba60843e080328d01011c8008080037100955c803c0c967030000048052080044305a0788098080f4bd00053880100804f190048d88048081da3b0004388002609cc4004c020ba4002c0a555c002808017d5078bc48020080235900499c810226a910000608be8910000a480ca02cf10003e,
  0x38408003b40800335087a288004aa0b50006047e5f0005a079a04007808221450000b4807822eb4c0002064b88006c08b52a90000a0801284883c01ce08044db0173e0821a35f67c00a2080004908001d323d31900360966e7300000c800809e56c006008096fb003a648084080161b007a6c804e08170870001e88022082ef79000114803808015830040fc804608011e7022098804a0800e3b00ae0480fa08149cf000300800c080363b001e48801e08000b50c9ffc80120496c8000808340250004d880702372580002087fbc0198080023b07bff4841a08014e3008ff0801c1c0ea8042e08014e700da84803c080010da44c8c801c6c9e94002408000a708000c703c2c5009682f9c8001408001a31af1b0802e08055c00020c4b50000c06e7680082084e607000054806008008bf4b32dc803028d8140002082747300073080220800ce30024e48012080015b031ae880b01025d80016,
  0x800d2100459c8012044538000c0eb6e000a45759a800820800eb7003e04811408051cb0052bc80e6080107900b4a0847ed3278c01fe080041900601880d408af6d30000408060080249b000f80808208003cb003eac80067ab710003208002b308004e10148e5001007632c0002080b07d000718803a08035330076d4801831ab44006203bf80000a08003d7003f9c8012bb1c28008008d118000c08061ff01b530806601ed3c004e03126801d808001c900e86882cc05608000640666a800689c6098000a1116b40434080673100e05480ac6ec544005a2a756000540a2c18002c08070f90007a0800c080c0d30011088018080205f000c68800a080a71500053480120800281008ee080500803b1b00c7c0801c0810c33001248801e08000972f8104800e027df0004e080121f1598e4802a08006f7031f40802e080004f083bbc8036080a30100b5c8806e073184004e,
  0x80062b359a2880160800a2105f8d48026080048b004660801808003e562eb508028680ca0000601d64c000c080019102f10c806e08005170800989002da100fa05f7e402281009a40366080149f14b47082be0d77240042165990000e08028c100065c809a0800ae702cdc08002043a6c002a1d95d80016099b04002c9076dc001e2706e8005e471ce4001ec6927000660669e4000803075400300802f050037b4801601e948002a08ff529000024800e1233680048080007f080060d042ec90072159d54006a080080538eb9081a60c32511000004807808021d71068ec843e368b78001e080042708009eb00380d02161e58900046080044300d92c809c0803b890046d4802008022910006f480160829e3f0000c08096083e2c003e080169703de58800ab0f21400500c03940022080058100c060802408831ef000048800e0810e71000bfc80061e6c10006a,
  0x800eb904f678827608000d31d82c480c635c1b000820a52e4500000c8146b648e000a80802351000e3080840805ae501caa8801c02ba10004e0801b5501eec480140801efd0014b48004080427d000a5c801803660c005408002a10bc2448038082cc5100027480100804a03000e1c806c0800c951cb1ec803c081e8330000fc802a30c13800300802f09011628801408044590004708016094e45100000c801409e6a4002e0800029080004f16da0100660ca2b4001408001910966bc80580ce43c005428352400121e2790001a123244000a0801cf9002808807a10831c0072b25fb00204571e58025032d7680222080010760e69480e056482c0060081e4eb0000ac80060a3898000608022bd00116c804e08045bb0094f0805206a734009608004d5639480808c08006f1018088801c0868b09000030800c2d778800260801fe112e0ec801808001b103248c803a08028d50913988008,
  0xd33ce401f608000f1232f0884b808003e514346880de0d13e4016c26d30c004408024d7015d3c806cab4fb4000a0801567030de0801808008f530a1708032080e3c9000a9480400a139f100000c805a0944a2d000018804208030bf00c5f4808a69cd800026080046901d90c803a0c0b40000c1acd18006e21f5d4003c0800dab025ef4800c023ccc0048082625d0002fc8028080008bae6b9480600800b51002634806624015000aa0873d810001c4830402d6b401aa0466e000de19ad240398080886100145c806082b904000a080014b07d2e0801e08015b50026c4803c08004b12f274c801a152938003608095b9003b5c800c091fb4003604e088005408018f5004c60802208000670800515032d2500261a2390002a0802e93020b24800a238a58004eab2994000e080254b00137080b802964000de179184008408008bf01a8bc801431f2140396,
  0x84beed000084800e533d08006602b87c004602fa3000d253181c006e05e51000360338e4006c08001332bd78c800c03bc14001c0802f29031aac80260801d2100ded0805a2a79ac005202a318002603d234006c08018ad00226c81600c53dc00cc0800c8902657480083613540058080007108001c1089c4d00080800f4f00d76c809c26e6c4021008639e90000bc85a6071c0800242ce600007c080b3e1000978800c0e0f100008079460002a0804f1900058c802aa2f118003004f7180022080006d039edc801204d6100008080298f0038e0802201a7e4001208004b10065288012085f2130001a480960878553000078801e08045a30205bc800e08031db009b90806408001cd010878808a080ca3700027c803c10431c0024876f9c001e0577f8001a040c6c002208016a9094e008020045c4000ee0296040050,
  0x1c82e800140800a2100488080220206dc0032080ec5d000218805a1164dc00ea0800283047f30800408012290101288096063b1c00420502980060080f485004cc880ba06921c001e0800f4f02203882700a31e802f4080047f076f208224c9d6e8011232a81c002003625c0012cf4b10001e08002e7006244800a08000fb08001f30402c1000808025b10129d080160800f0b00122480260806c8f004948808ad18834006a030090000e081aa290014ec802a080728f0006e0804608004a911088c8032080c719000af0806c0813c430000e880e2051ad4009004776c0078080ba29004b0c80500809301004214800a080d369000570803c080027700c1c8804a08009a9058cfc804c08051a1026904800e08004fd194b1080fc21ad08004008006833cd698808608ac0c900009482680804b850011c48414080024140de5c804e080099b1060f880184ac6b8002c080f2b9000490807808087f7005840802e,
  0x3eeb1c009a235e48000e05cfd4000410680c000608020fb00d4b8805a2310fc006002802c005607d48803b408233b70001f080101145d0000608009e300a35c801808007f7002694800e0800dff0437c8802e025fec003c237aec01fa080887b000eb081c602c43c0114080158f053fac814c0800b2300c2bc800a18f450003008016190285f08078080305b094d408030080051b014520800e0800f5b086d64800c080540d000d548010080160f0014dc808601f880002403ca280036195e6c003c4a1db40010082090b0000b481c208249fb000870803e0dbe6c01a231a97000140fa2f8001602e80c001443879c001602ca7800623aceac022208003d71813408372080028125ad8c80e40f7354002208008a50048f0806e214edc0088082d0e9000054801e01fc38000c9d2ab00068892540004c,
  0x6cda40008493c7c0010080bb4f0052ec8012b2c3680038190288007808034e100356881d2080013d0800301054b7d00aa01a2a0005e82d4fc001e08001511448e8800ebd1d6c00340815e510001d480ae080dcdf003108847a0716dc00c208009e302cc508142080a511001a0480e408001c9041694801a0801237000d90806008005f3004ab080580809a550016e080480681f00014080059324db28802a98dcc400300800fd12ce4e480b208002d7127530801a049b5c000ad40538008a080100f09bbbc806271fa70003a08007130049bc80780808af1003384800eaba0d0002a08001370143a4801079854c014c0801ba7001d5c8012090100003c08005ad0223a882ac080683b0064d081d40bc768000a082d7c70000e4808a0812c010009608032080103f03df048046be23f00012080132d015864800c0802203011f1c8026080f2ed0052288010080009708004bd029f89004e08000890e34248008,
  0x80056507b9d480340801c2b005e74800803086c0010080197922091480320331e80010042c4800de08000a31d826c80600801237473dcc80ae14e530008c08002e700ee88814a085be8f0000bc80460800f07214608800c080155f0ae6c0819a89f354001c0803191000594815e080011b0b936880700a7cb8006e08152c00945b6584012028ff140096080006b06ed4881d632a2bc000a0804f81017958800e080059f002c14803a0801b9d01bc78803208004d501c154802a063140001809972c3000010809608018c700092c80d69bf74800b4080083f0281708230024410001c27805801b24238d4000a080556f000540801a080004307e734812a08001850a4e38827802c2b8002219110c003208003378993e080f608020ff0127b4800c080673702020c802e02eec0000608016750200f4807e080011b1ef5288018089cb80012080467f01acc480383b8c0c0034,
  0x81e4250000fc801439dc4c00de08001c9013da88040080ecad0008b88116080025f00770c809608009f7095d70809401baf802100804fa5000a988096085e97900015c801808008cb022fd480e40803635014e7480960801d9f002e68800818fd78000a08002510183fc802408001eb0800a6f00732d001405200c0040643e54000e084fd1d000038804202c2dc002211844000740802881018b1880ba084934000608069a30002f8800c081fc9700134080a808001d308009d900811100a808001bb592160807e0804e9b011f8c809c1fcbc404080247dc00280804bb500117c829c0e11cc003c0802afb002a44804e070840000a0db744003608006110408c080d8080048b2ad71080360ee98c0024109824003c03d224004808002a541805c80120803ec902a570800667fbfc003608176d70006a88078080015b0aacb8800c060810002a292f44007a08001cf0cadf8804608b4425000024802c,
  0xbf490005a11f574001831317c00ba08097f7000be881b6080321d00089481e2083880900008880a608a6eb30000b480020800b1517c558804e08008a5052db480f40800647035d9c80540806d5d0026c480ae1eb79000b401b7f800025987b4004208001eb084580807221815c000ac6a5a8008008000e9051868801e08b56e7000094806c080024b072484817e061b7802120828d1d0004b4803a0800e71005820805477539800543379b0006e046de400ca682fe000200815aa5001660811408283a30003f880880800a7f0685c8804474c120002a03795400ba1370680118046938013a0800f0b2cb754802208075d900ca508002080c437001dec80167d3f4000620800209c714c4803a080006b080006d10708900ba097df7f00000c832a08024bb0d0ec0806008000171e2580802c081e0970002c88042080e68d0001f4803a08002590339908054ac79280056085812d0002ec8028,
  0x224e700042061724000c080298707138c80be0838d6b000048817008011d1007c88825c08244bb000240800e0f074c00060809f8f0066e880281b805800ce08000ad054d6c822e080332f000610800611d05c001ccd60ec00569bf4e0007008002cf0800515011581005c08009350e70e8803ab6484c00720800abd0ab390803626ddbc0084080d2b300279c8086080795d004670801e05326c002e2ae928006608000b50143948002c6f1a80028080010f0844988122027f3400ea080047f031220805208004e1150d748020080163d0304c4801c0820e85000dd4804808154ed0012e4805a0800d1f09a1408030080007f053520800c0804627029118800ca82610006c08000df21cc78802409ad70003e0801ca30a0b7c802285c8900018080006d05fd60800c08000ef0d7028802008000e508003e5032229003408004d559ce20809008002dd00e1c0807408425e900056881260807e6b000694803408000a308000ad01f11d00ea,
  0x87344004008000ef18396c8006070cf80054230f4000d408031910500a8803ab24334002408001251571dc809608cf70002a0807d090003fc80326ab418000a080049301dd6c8068080824f000404805402aa840018080157f038a94801c0802c3500353480500e9e9400a2087a52d0000208006054e2c009a1fd3a00006296b8c001a0381a0008a04058c00c4080032900a46480560709e802d6080111503f67486c0080027700efcc8018be3a24000abaeb98000c0f85b000120804fd90005948042051d08001e0240fc000e558850001ca15e78000201c594000a06780000320a1884002a08023d5002bd8801c5fc1f000440800ce34ba52880b8080047f54556880540800edb0023d08042080364f00f51c8012080002f9879d880964f18440020186acc004208007db0021e8821a0b826c001a,
  0x8238e1000218801008002091e7b7880140817b87000830805a023c2c008a4997780264720e0000d60bf6dc0018081debd0007d480207440c400103854dc004e080121d2b4538806608015170b9f64803c080229f0c9e6480684cd62c00360805bc9001628800a2080ec01bc3477fc01b6b31c30002608075d10003048006363818008a0800e5d0057d4801216292000180eb75000f4080136d12fc48811021527800d60c897c000e0810aff0002e080c0081f5470000a0807c0800b802247113e0019666e46c002c0800edb08f7ac80063dd0f00024823948001e0805da9000304801e0800581288d10801c0ad2980060119aa800184e1248000c043b90000817f4400006081fac500023c80ea01b520004c1000025a4cad8811002159801ae08639402289ab89402c61f4290007e,
  0x8080ff014d18802a05c6ac002a846990003e05617400106ef76c001e086a1e3000078807a0802965007b04803c5c530c001e0918847000010802a3f6f8c007c0800c6104f8b4835408000e538b92c800202dfb8004608012cd1a805c80de344790002601eecc001e01c388001e080d4b100016c8084080e615002a3480242ce8f4004608000710368d080c6080e0f900368482be100002f56f1a88002276664002a08001b100bbf08024073528001e081257d00196480787262e400480800f4700524c804c0800d1f01ee648144075234007e0804e5f02f1f0802008008c3142c10802a0802dc500310480240c9a0c00960803c350030c8803c0800c73053b7080e8040920011a11235c02360ed64000420861c49000034801c01acf400329bc7200016080025100ccb48080080328d00279480fa05448001d4081e3ad0018d8804822b4c80038,
  0x8008057e317c803a25ce4801040814ac1000aa080ac30541801a408001c101c440815e0801acf01c36c802e5fc7a8003c080060708007130047d1004801a9a0000c0800d810810a8800201bc140054a1b0cc000608004a31d01d080423f5534005412ca6c03f60800445256f588028080031301fb18802a0803749008034803e080024b080030500b46901181bed48005008036050189b8807008037010012d881340800065094a00804e08002a1007c2480ac081f0a30008048044621fec000a080006708dbd0800e3000f4001e0866e5f000038809c0818e450000a080822db3c4002a08127a30004c8803001f518004435d0a0000accdcd4000c0800bb9012ffc8096080023bc5c268804a0800a1305bbdc807e037258013008009a90cc2288290081f9ed0001b880a0044958004e0a92c1500000c80ba07cd28016808de93700004881d6080043f4f70148060116da4003608036bb000f408004,
  0xac5a5000aaad8f6c016c19b51c0044080042703a9e4804837133c0088ab8544000c08225d700021c80f008d441700003c812608cbeb500001880f6080040f0e15dc81bc02028c021c08001010e8b5480b00800f170b7a348018084d13500036480060800773167ec0803c088ffef0000c8801ea778e4001c248f9400b00c723f70000048030082450b0004f4805808859a500003c80960871311000078804a102c44010e06bf480060085e4f90002a8803060569800c008045770003e8804e12b684005208012c10ff348801e657e94001816b2ac00240806731004074803e08100c300012880060800f255282a48064070fec006e5891d800b4080d20d006f208004080328013e0802345017e4481bc024e1c029c080061704e9f48006346a60004c080079f003a38802608220c30011d4800608574bb0001f080847ef1a8002203048c001808008ad4104cc802c,
  0x8001911fa940804810000471741b08006081a43d00012c801208000a7080010f036781002cb4bb88001c080261502b4d0802a08002a508002ab009f0d0170687d9c01fc01dafc02c6080427300054880060c514e900000480580a420a500000c802602a490001622cbfc00206404fc000648d5c800160804067000b1c80020b4a06500000880ba083acab00017c800a0e3d000066097db4d00000c8038901b94011808014a1003fe4803c83f85c005a0801931104388801a0800fe900b4c480100823d370000b4804a08006ad00238081ea081937900167481be5badb003ca0d587c000215d88800b4080065337eaf0812c1d5ca80006080013d02354c807c0800c5f74f9ac803c7c59cc000808e1f8b0000148016081919b000120800c04d748006c0874500044085306f0002a8807c08003134e6ed080061b87e4000e08080e7000548803606c5ec00041d8e6c001e08011a7001db88024,
  0x80004708000831cd299000e080636700056c80221585c800143c9040006a080067f14856c80680568b400887c60bc003617d06000381df7b0006c2657d80006afa09c0100a7124c00780871fdd000174801801ec24000e080658d01aa70805808002f9006ea0802a08056f30057cc82a005d66c01800360cc0036080020b08002c505382100440fc23800300804bbf0006288042080094d0072148022080a39f00021080e02513b0002a65e8c40102030718018c0800623080080f003381016297b5cc001608078970028b0801208019b50033fc800c080013302391c8018080909500068480ec2f09d4010e04e3b00010075d5000186a58a0002c080b9dd004328800ada9acc002008001bb080032b0486d500223c7dd0009008002f50db93080e0080959b0010d082e0158a90000e59c684000a080092b0142e0803e90aafc00764aa468003c,
  0x8427bd0003e08024b6bd38001e24a01c00540802303001ba4803608027d1003838801e0c6c9610000048066166d00002408000610748d880700844eed0000a881be080282101e004804c0800a931327a4801a39c790039605318c0072080396b06668080a0036540018e0800665047cd480820801a230c5b20813808007cf0280b0801418d8e8002e08b10400600800281077dfc80320800a670035f8807821c53800d6019bb401500801e4d00197480ae0800925004b30802a08004cd03cf3c800e08113cf003d00801808002870231b0803601ae94017a080078b0041f08016043c2c001e8fb9f8007e03aa1c00184c51ec02ae0803e0f0123808082a17834001a01f5e800220800397036c84800208031c7004100802208004934fb09c8044080ae230019048012080031d080052f00ee7101564d2f5401c0080e6cb000f3c803e080b0cf0014188094081cb8b0003c0819a02920c0262,
  0x7c65c0001e052b54000208003d702558080360943da700001c803038eb8c007e0800b990599d8802a080035512d0cc802808006bb008e448008085aef900029c80164396f8001208003e50699b480480804e4f0074f480680801387007da480601656d4001c08849a700006c802004d29c003402fe14004296dd700038081de1f0002c080cc1210b8002ea2438c001447f4f400040814549001efc807408046a90005d480226697b0002008001a30104f0814e082df830007d4825208067bd00e6d081bc0800407037638831e080011908006b901c76500660800dbd0ce1f0801e0d4d54008485d064004409e954000c01f81c00ae0808bf7002b10806a01d58c00180801549000a5c808c0b9a56100000480780cd7fc00061500580030084dab9000328803cb18540000c01daf8001805d568002ad09e2c00f4021a2c00065113500008,
  0x56d40006a0801c190029f480fe268b5000be4d9f9400bc294fac00060808fb7000250802217afcc0038525e74009a2748d800500642c80030080033714d54880120cc040300000480ac080003d0800047d8b275405408009431ff7c4800608000598a4a58806e863ef4005202d978001e5e931400380807267010e1c802808006791f82c480323aa8a8062208001eb01ac64801a080004318940080580800013080001f8cef5100fc0800449021588811c338620005208002bd09351c8002acd3c80006080276d01819c80240804dd7000c7480b40814c750003c4804e092870d000020808208306fd00005480069469500086080bf0b0001dc802a083fea70004d0801e08125d10028f4801c08185ff00009c80509e83f4002e84bc4000480806c55001d10802c7660e8001c05ee60014004f66000e80812a99000210809cb4d7280570080009d01732881be081396f00202c80be,
  0x4f124000580800dc7003ed0808608001af11f6ec817abdeb3002040410f8000a0803259004d7c800c02664c000216ef58000c05ef40001c080013d01ff988048080549d000948804208004e11f20fc802a080380500f6608038153bb000460800cf7010e2480aa08027b90edcd081d80804a6b0283208002078994020408000d302ee3481060827d8b00070881a608000e9244984802436cf8c0028943adc001a082373d0003508028278220003c0800281020dd8802c2b717000de080a187001144804008368090002ac807e08012710066a880480340c800b408014a100f8a0809c080a931000888804808d8c6700007880021fbe5c00160e7fa8009e080010f080013701a5fd007e4a9ef0005208000ad08003d704d6ad002c73ca74000408166e100069c801a500f38001008021f50038b8855801d778010408065570111a080067f3934005808014e700153c807a3a45100078,
  0x2f274004a0802d71031ca8800a16c464008c5be0ac004608a00f10000c0803c080074500490880da080619300693480c40800949cfc96c80a40801bd101d6a485340820d250003f4800498f13c002a080015d08c280801408000472933f880b44da35000f4b9f4a800440800f7f04b080802e0816a1b00050480e00bc6140016080154306b1a8804e080c92f00023480140a4f5c004e0800dc9052dc8802208085d3002b448056080bd9b0007a8800c0800fa708b73080120bcb24003a08db12500001880a2c3b61c008007d4bc00d20800ef909b3b0800408000c70238388044080b7d3002e40802808003a9107bb080189a5540000608000fb09d8b4801208002e30053d08060080a76b0070b080ae1a8df40018048624004e080201b00241880b408007eb003fc0800e080035b0043fc80a611dca80048080108707894880085e0df800160800ce303e7cc80260800419558340834c0800f07008a788134,
  0x80363b0442b0802a0800a970d45bc800e080013d38a800804205ee34000a0800445963138803c3af2f0001808004cf0141c080080567d0011401cb08002e2a246c00ba083e68100025882fac0e76c024e1d75f800580800f252106d8801e08088610008ac806e080078d01306080be06113400e617e5f8009008002698fcb58806abd270c00902e305c001e082a2d700022880540847777000120806008027c1008d6080142a2018001e08002dd00fca480062a409000ae04120c003008109f7003a7c801e0802b7b003b688030080442302d028800a08023270043bc800e08016e10c41c8800613791400ac0809397001c1480560805e0d0053a882e60221dc020c0813e6500113c80f408308b700006c830e0bb2b0000a081b671000384800e02a4c00054266258001008001df32f688801412643000540831a99000718807c2382900008029fe0000a,
  0x9b7a80001803c750003c080335b002268801e08028070650dc803808000a7034d8c8028088514500003c8032478ee803f40cedf00366080081505160c801a08004450f53b0800c201958001808003972d83a880d2080119b1ca8dc8024080305b003f5c802a0b68e25000008802a081aa2f001eec8018080e819002dd4803c37277c005410ecc4001e06c24800420322640052080000d08002592c4c01008a092d8400321852a80034084a0b30001e08018080205f1305f080380854c5b0002808052084f9d50001bc802a0800bcf00cb288006080029525899c8008081dd610002cc802408006d30c1154806a08049e501ce30844c230bb801d408010bb0010108196080013901ef6c808c1232b4004c019cbc003e022c78003c08014b722bf4080100808bdb0011a0802a08007cf00d50c80c817447c00761a79f0000c08007e10029b8800e03cc2c001e44d2e0005a0802ed30015dc805e,
  0x80a5d9007ba8832acb3d8404e6080560b001368804e080045d00d8cc80120800dbd004db8800e9d1a4400460800347045780807ac667fc00040508440066541668003e080503500362c807e9034c00052084552d00012c80320800b9b0016a8809a0713ac00260828ea9000508801e0b81fc004e0800b152463a08012022c64001e081f2c1000e80807e214f04001c080077308008e9002245000208031450815c8804c0803cdf031470804a080464300047c801e089c719000020801c026e680026080039716727c806401c32c0050080a141002ef48156080037353a0f88510084696700009881bc08383e100043081ae080149f00248480b40801c4f0efcc4802a080002f080008b0be5a90018080009708001af03cc79001e0804a8100adf480320cf02800180a5bc8003408086f50039f08014081a173000cb88006080230b00c38c803a0800305107f28800c0665d0003e3d2364000a63e3a0002a36d7640006,
  0x800f431f592c82800800c25003b348372af7c100012080006d080015d09729d001e08029e3000570800c0fe808008a08015910011dc802c0804b5900406c80842f5114001c092f47900000c80506901ac001e0801d41001790803a0241bc00140849a51000104803c097669f00001480363f26f0010e080235104d1bc804c08000a308000c102e20d000802bb5c0018082f9cf0007fc800c0800b2301e4f4800601c31800544f7b1000a60824fcb0000b480c0080058f004ddc806e0810e8043034f6f802840807091000b00819219846c0072080035b134eb880420800f7f44569c80522ab79000240825ca500028880180891e110000a880140405d0001208058b50072ec8022080111500c168802c04fc10004c08006c57995188062080028708dfc4804e080357b011ff880700815b89000828800c05298000600802795004ec080120807f5b0001d4803e060c200082082bd4d0001a48048080098f37203c8042,
  0x8006790111ec800a1c3740000208167110000c4803a0cbbf8004e4a4084001201c57800921695c40058080092b25b36c82222cd57000240836ac300013880440a14e0001606ae540126084b15700004880025c284400360814d850000b880120801b4f003704800a080374904e0008012019f1404aa0621a8000801f048002485e11000423ed6d40018764ee400240beb4c00300422e4003c08169e1000f74807e05d320006008041090009a0805a0809ba70018a4804608002090226e0802608002950298fc8028215784001a080085903bc50802a080072703ce24805809fec40002aec15800300801c4f0037888004083fd370002a0800648c864003e08019a31b02d88048080017f0e1d1880de08011270526e4801eb0cbd00006080078b08009a3001f0500305ef9640048080081500f8d480822e0950010808001330918008266,
  0x69fc0004a08024290021c4801c080016700cb34800207fd90010e08010870019c4802a50000027af672c0180201d000540801319003da8802e0806191009da4805a08001370294a880200800841ce6a088004039c300038083d9990000a0805408042d301aae88004773790002033d5b0003006b510004c08b9e7f0000188024081fd6b000c308014080745d0013d882d4042960013408d1d800300203c8002a080103d01f04c804c094e3c00ba0807255000888806c6dc920005077f8c0001604ca3401b808017a50063bc83880800e8f0082ec800e4855d8001210fdec000a0b964000300803b23001320800c0800b3f23f4d8800e0802c57000b248042597838005e04515c0006047220002009446000060bc9a0f00000480a00803fe9005c7c8050091872900001c839008003a101a3ec8118030f840138080017f142c44801a01dfc00036,
  0x25f140114d9757400c208022f7009958802e08004d504e35480020802f51031dd881209da64800280800359004a88800c04e99000300857c9d0000f0802608001a559f5f48006080686b000b388088061698022e08014cb010e54844c081bf3700031480040bac54007a6d5b0800541f0150001887a220002808014990016508026080e705001d24802201e900002619a6bc003a049d40000208040b1000374804e3731600012080057700b3b480a60802db500141080383cfdc00004080009d080010d018f190012082aa0700026480ba08084110067e08014080a13500054880400801b7f02ca18837808002e76fa158802c0801a2f003ad080c455e49803b4,
]

theorem S0 : RSFrame.seg 52065271000000 52065271997590 0x410400000110500114000114100000414410014410104104000000110004010004104410504004110504514000514504010514414114410114514504104510054554545114155554555105555555104555555415514145145404011555505555505555101555115114555554555505555554554515554555114555555555555555555554515555554555545555555155545144555515555555555555555515555545555515555555155555454145555555555555555555555555555155555504555555155555545555115155555555515455555555515555555115555554555555555555555555555555555515555555555554545555555555555555555555515555555555555555555155555515155555554515515555555555555555555555554555515514555555555554515555555555555545515515555555555515555555555555555555555555115555545555555555555555555555554515555555555515555555555555555555555555555515555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065270991808 0x0 D0 7583 = true := by decide +kernel

theorem F : RSFrame.finOK 52065271000000 52065272000000 52065271997590 0x410400000110500114000114100000414410014410104104000000110004010004104410504004110504514000514504010514414114410114514504104510054554545114155554555105555555104555555415514145145404011555505555505555101555115114555554555505555554554515554555114555555555555555555554515555554555545555555155545144555515555555555555555515555545555515555555155555454145555555555555555555555555555155555504555555155555545555115155555555515455555555515555555115555554555555555555555555555555555515555555555554545555555555555555555555515555555555555555555155555515155555554515515555555555555555555555554555515514555555555554515555555555555545515515555555555515555555555555555555555555115555545555555555555555555555554515555555555515555555555555555555555555555515555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065271 * 1000000 ≤ n → n < 52065272 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065271000000 52065270991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065271 <= b) (hhi : b < 52065272) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065271 52065272 RSData.cov b hb hlo hhi
