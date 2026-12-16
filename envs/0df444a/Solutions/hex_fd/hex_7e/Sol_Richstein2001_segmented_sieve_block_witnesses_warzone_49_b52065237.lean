-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065237
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:42:43.26767+00:00
-- url     : https://prove2.me/submissions/b92cf882-d2b2-4432-b4be-f659129649b5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065237. Every even n in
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
  0x80403f002fd0800e080ecd70069ec800a0cc6c00006090153700003c80202ff8040058081b3310001a480900f9084002c0457ac0082089b2cf000048801e08046e500144c80600800641003aec800605e740003cc9b5f80084080009708003fb04a641008a08019a3020ae4802c027f940006081ceb9001478801c01ed5000180224a0001e08012bf3600b482420303e001f208044db0004b4847449de54003c18f0340040021204000c219a5c00240808243000b048096080038f3de2d0802608000e3501fd480400809da5004c44800816b32c000c21617c00280800a130a9be48006080230b00390080240802dc70007388014080b983001930804008059e3013710801a08d6c6900002c801008087350001a4801e025f80000c292d5800aa080249b006d5480160737b800141af240000a088b47b000024807806c54c001a0800af30185d880dc04a3d0162c,
  0x48f0a0015408001a32ee768802603820c00ca08122e7000378803829be3802d428d1c0029008018b314a9e080060c2c3c005e080028108002cf02407900240801a870036f08032080065300595c8010199d1c00a243d328018e08011d7001a2c8096080122922d080801c0801433001d58802c080098f14af10800a080312d00522c8002c1b9f8003c0846c3d0002208042091ba2100001480120811bf10029d8806a08b17c001e5f6da8001e033e7c00301c5c8400240800ab50297248084042a2c00320800a7532cff880581d4888010a096f04044a08001cf05600081b60800a31026cb4802a08005510628c08046088daa30000548002080062b0800859002e11002e08004090066e4801208003130062d08048080016f019320800c1cc3680026913f34001c60bdcc003c08005c900563480e0080363b022d8483a20800137333238800a0859ce100009c800617116800c0b632f8003c,
  0x4ea800008c080341300eeb8802e08007bb07833c80780a9d340012c22218006201a5040570080024b083f1480700711cc007408010791eb9b4805809b52c003802eb2c00280bf7cc004e08019810d3200805a08000c5080028d02fdcd0026082252b000500802229c16c0062089e6f900008880065d2af4001e02a890002849e06000a2080001308000610f2cc5002a21d30800440801c4b03764080340800ce30024d880660801279006f9c800e0817ab900017081300803a630012308632056bb4002a08006b9031a3880405385d800804552d800280260b8002469a4400084080044f008e0880aa08008f56b6a5c803a03c9f0003602da2c0002164c80005e717a2c0066080017b08001850a2379000e08013430a66f4800a0816a75001f38801805fce80032036e2c00061d9fc800405f236800480802cff000ca8805408008510d00b08008,
  0xb0e3800da080098f23bcfc800c432064000a04984800141a7fb0004e9f07cc000455575c00360800859006e408038083ea050000708046080001d08000593aa2bd00b40800ddb0021e48060080020b01a9dc805c022cac000644e4f8003c080017b45652080ba527f2c00283f093c009e841ae0002808002ab005a308030080efdb0004b0803e975fec00e80a099e900000c838a080032b02247080320800e7510e88481720e3f58023c0800e27004250800c097df8004040d4a8005603ef240028080074b00a83c812208002ab2f7cc88012551e0c008808000470ad5448092337ae0001e411b8c006c100006755bac48016084e5b9000360801e0800685214c2c80420cb16000c808000bf08004fd03a4310054082ed0300005880180800089cfe528800c242de0002227645c0042093a08009e08394330006dc80220ac60800800840a4b000118810c,
  0x801d5d04f4f4807e080035b497370801e052404001408020c3028dfc805e080004906f5d08024080110b2b83d8802a080071f1671cc804807d6dc002c1fa1d400400800d010256a48080041744005a0800b5d0052588354080089b005ad0816e0e65340040080017b027d8c80480800e3b641a9c80120800be1004aa0803c0af3f80024080015b5ceb608006499e2400cc0e2254001843a76c00600800d1f0052d480900234e400561ca080000c03eeb8004608101330005dc8044a1c2cc005e083a3870003d8817a08007d30024cc801e0d8d38000e0866c850000f4800608009430db740800c0805e2b00c4e8804605c064003808004fd4919cc800a0d5ee8003204603400240810ca9000284818a0621a8003233a6cc01120800a9300183083b40800ae59ca42880f0080025900b83880080807e710004e880662f4c5c00d22aa918003001e36801a8,
  0x8039cd002c84805e021f18003c08003b303d5c080366f210c00621130500076080aee900035480725928c000500803daf00b26082402b09a0005a04165c00100808c390009b480380827ebd00062c806401d04c00a8033dd4001e40e9d8002c080051b002dd084923143fc006a08001bb014b98803e01a5f4001c0800ef9005afc80020d318000520803659054e7c806008018d10116dc8072387468003036fdf800b408d270001e08087a1000dd48068080819d00046c80240801567035534803a08221d1000138800c08083d5004fb0803208013c301a644810208018c7001738809a1f3c5c023602ef280004cd0980009e26fa34001c0801ddb0074948038070f3c004e080017f44870081c0187680023c06eab800c62abc1400ae0800b7b219920803a0800b47211ddc802a080169f001698805a0800829002a24801208000ef08002e306c781002a,
  0x8005db62cba480480fa86c0012086fac300007880621550bc00040804c3300eb2c803c080f4c002435d3cc002c02f554014a080007f01ff0080fc084aee7000038804c08005a76e9790820639a75c02a008115070001f4802a08002e702a41082640214880054081948f0003a080400828d8f00006080020800185101cfc8010030804005a08059e90049988044194f8000708d28e0004e10dd3c002a0802d3b023550801e0311dc000e0800359092468803a08073e7000864802a08000670704108054024bb8007e0802a5f000b3480ba08000530a4cb88030080048b0050e8802c08249fb0001c0802a0618040036080002b06a600804c4c22b8012208004cf00bb24839405f334027e1d3b0002506923a000080a37c4300001080280803dab007200800205ab2c001e08027530071c0801c22d088002008013ed008a988048051fe80046073944005c,
  0x14e30400049c717c00de08009852d82088008026f1800d22d9a7c002e6c7a88003c08027e3001bf080a2087d8c300003c804803a38c0020c3b27c0006033a900004063ca8005410000297e594080d808f80d7000030827c094cc800b60d4f8c025e08000f1a153d0813804c400000a08028c10005dc80660842bab000060804e080018d08004a900e0c5001e036d08001e0805c0900092480d442896c003008018b30c00448072080014b01fc60803c0804f2502390880ae080115f07e074811465283400220801da51b1c20801e0800dcd01a79c800e0800f470013e8803408000d308001d302d66100300802fdd07be4080b0b77660053808015b5010e9082b80804c15000780803e02e634002808417af0002c480201b062c004608db2800140800bcb011b408010080000d0800133bc6a6100620800b1b002d2c800c082ba4001e08013eb01191880840804fbb000b80802e645ef400fc,
  0x8df48100004880f075f7f8003e3df39c01a80800c910018cc80120739f80012080137b0051cc8032078fa0002a3983ec000c41d724001208023630f443080ac0801241007128800808342d90000e8808406f52000d208017e902149c80cc08f8b6d00004c804833f6bc01de0815a55001c6883360a053c00660800b65003ea0815c0802abb019a28808a05304c001a0db4a0002e03744c000e08051d300096880120562dc00dc028374000c080008b08000ef340b3d002c0d795c003608004e10108d080100801e710425d0804208001617a48ac80560483a0004e080c77f00025c80ac0506f40050081d86f0015a4809608011c5002da0802808001af020670804a0804f750008e481ae01bba0003061098000200801b4705e6c084b00a3b20015008005e70067c080848cc1c8001e080024b00ee1c80ca084845b000198806008001150125e8801e080694900030c8008,
  0x43d3f0002e6a5c5400360801a4d00121880b6080b6d700053c80b2d6432800861a61740376282000010a063f1c00ee02e410018e082382b000424810808d4e7900001c8018084aff30000bc804008011c506b4e48060080127308d18c804850bcd400a808098e3003bf480a208017ff046410800e112e8c007e08005c904e728803a08002d70068ac800e080161b0132e88006080aea70001b4804c08001c1029f348012120120000208003a100a3948024bdbb540004039a2c003c0692340038080d9a500026c826eb52fa800aa03e80401ea08002832c346082b288a8a400500838bc70001dc8066082386900011080100801a7d013fb0802608012b501a3cc80d236d34000160809b6f0040ec8020878e6400a8080004f080007f02e61d005808006851379ac800e0800b47112558801608076db0131c480060800593011d00801832283000502ce4f00054c087b80208,
  0x802a55000d98800c0800ed1046fb0803008000ef08002b30773d1001e0803631056c34802a02b6e0005a08148c30001ec803c50ab34001a17aec000523562a4002a0801f750e99e880020806155020c0c801008005cb9ba924808acbebf0002ab483040072080002f080010d09a189006c665a0000260244b4004e080041b02a658800a08021dd0f9bac80ce29982801cc080149900273083b608013ed00118480c608011d1001af880bec8fd240012080141b004218802608119050008e480400567cc00bcd5b86c004608001670d98788116068f5c002203fa38004202b524005a080038f00414080980801ef70018b0803c0801fd3005a28801c1bf06000ea10d46c000208465c70000988040083783b00004880020800edb00a7e48012080179f005ea0801831a170004608011ef19c98c80020808509000220801c0b31a800560812c130000bc8034060b1c002c08136e5000f2c8036,
  0x774ec4006c08a526f00002481641c0b5c025c0800fd1019c14806008038dd0098f4807e080020b08002dd01d3a1016e02727c0050217ce4004808e304003402ba940060080202d001eb480321f29f80016055c8c00b408018c103732c80b0080c1e7000164803c03d12c0082bc19a8017c0801181039aa08088c28bf0001a0800c2507f774801e06de200036088af17000124801c08210850013a48008030dcc005411996c00220800f29002040803801fdf000f4083d8230000d880ce0a2bb40040081cb07000144822a08018eb0a47c882680301c800201c0778007c0801a7b00279080260801159002924802883361c0048080026508003e501dbbd008a080009508002f503ebb1002008002930a417080580802dd307a04080380800aed05dcb0806011eb5000120a1c14025e0803d9702b6f0825e0802ce3021ae4803012962c000c0800cb501519c80648e57bc0006,
  0x80f9370029dc80780a767c0176080028101e94081fc080560b0009d880aa12776c02bc08e5e400620801ec100c2c880040800977001a70803808005ab0115c0802408000c1059a58800a9b1f240104502a540108191b4c0118450da40002080025100d9588078081034f00386880280800151080035b0178690030d213c800180ac9f80030a9b618005c04e0b00028019920004e57815405840800ddb0030c4808e0805a9d000a20802c0de8d800364b659c00100804dcf01758c806607f170004e08dc3c0002491bf0001c08009f7079f9880060802327006d2c8128081405d002d6480720801369023b48819e080848b0003dc805e6844200014080089f01368880840921f73000010801038c250006c0807a6900c318800c080276d0041a0807a1b0cac001244abd8000a01a70c00200849fc90000c48006080015d2a120881080855e770000588052,
  0x800115021df88012080027708002b30095c5003296c440003008a7ba9000020845c0800823180ba880b808019310254e880024ecd84000a0d30e0000208009fd00c91c800a2c0ef8002ac790bc001a74b58000580800d791edef080b40a9068002c3ddcb0001c08008db083fb88018080094f00850880060800089535d7c802c080d2a70002cc82f40fb374002819457400bc08094e7002d3480880800449003fb4814608005930cc6c8842408000b305db1080860f421c0046061a880062547fdc000a080047f0635408014080015d08002e70116f9006408003b900c33080240800617007158804864dc28002a0800dab05bb0c80b601c0a8002204bb64000e08297670001a8801602d2dc004a3125c8013c08007e1200820808008003fb004fa0803c04c688001c08183430002d0812008000e3080015d053491001e01efcc003c08002e707c20c800c08003c700bf7c806e080b880076,
  0x8003ad7d4a24805a0802a7300c530834008bbfff0000308056081bc5f00078480060801693005678800a0800dc701a4cc803c0825d11000114803008064210011c4800c080055d13f5e4800e02a118004c08003d11ce180805408002ab0289c88098077a8800b2081ea450002f4812208019a3085f0080cc0800419012d28800612c9f40024031714000609bac8004008007510040c880560801fa50087dc80541a131c003001a3bc006408c5c5f00005481220f53680048042c680028be681800300804fb7000648804e36270c0072080dac3000288805ace67b403420800c6d007ef0805c6ab5f8013022fae8010e0800dbd3b87dc80320878aed00003880ba08000710288ac8022c9e58000a801dcd0004e08001c900b784804408007db0070dc80c008002950d2e9c8064080017b59e1c4802003bc9c010c0c53dc002608001670789a080f00800c73012dc08024080434f009fb88058,
  0x7e8d0001e054b04003c0800d8d07f08c801e1da480001a46ae2400840808cb10031ac80b4065ffc000c09c7dc00240711ec00168a2a900066891a1400ceaa2f58011804c7e800440802d6502ddd0806401fde800b60801931025f94801e08019a9030d4080405abc40001e1610c4015808069b3017a64825209027db000010809c0b65e80100036558009226d4b4026e080060d8de538803c0805ae500120080380880d000220563ac003c09afbc004e08000a308001f302848901100815b29001d4880100801145008658801408005650030d0804608009e301431c800e080401b008858802403cb600028385ad000e010169000be47a4ec01f29600f0014c2f354800d00802f7500d818800c081e0f100012080080801f9902bed0805e1a1f8400140801367306acc81661aa660005a0800f290b72f48044,
  0x4d88c8006417f400002c080161501c1c8800a080107b28fe548024c04584008aa11078006e02866c01e61a35900040080006b080009502583100140815ccd0001d880100800449874068803689a09c001e080017b02d72080060800c9501eedc803c057f0c00061d13f000721d55840006080644900072080300828a570002408050082b50d00016080283aee1000120800fef4790dc8050080c06d00017c8064165774005425b99c003033e4fc004e0dce6000020801bd7000914804c8b23cc0018062e740012080333501b99080e608239c5000c1c851c0840ba90000bc809c055f5400b21deb90001a099c18100001c80ca02bbd8005c0800f67025ed0801e08037f100b36c802e080b9b700055880064a7f0c0090b9d75c00607547c400420833aed000258805008003df0a6e288004081435d0020a080380800a9f023c30800408011d1034368803c,
  0xc752400c008057130074dc82288564dc00240817263000564800e08070750154d880060821f0d0011e4804e080013947f7b0803616bea4001624b4a8009c033ae0008a081dfa50001bc800e083e7730000d080060365d4000c05ae9c00d2112858001808071d1015668801e081b79f00040c803a04f188001a08238e5000d3c80520b2e30008c092b0a50000288040080273500262881b20804c610219a480060343a800ee08006a300e18480c608018c1001a4081b615cb3402583c39b401dc08003c71e02cc8036039880016008000a708002dd025441006c0acab8005608562b70001dc8042080685901cc28800a0802af1021b4c802006ddb4003a08002091ac070801453b2b8000a432b640020d11ae400d208013d9026630804c080130d0010f881280805bf1007ee8804e08020c5000acc80120a1a68003408006f72ca3c085480805a850012d080aea90f640006,
  0x200f08003008003fb035b1880060801a2d0008e480a6baac20006e042a7c0036080045d0d54e88046046fbc0038080051b00376480c00805047001b3482d6080de4100059080e8086b5870001e0801401c048002a626f2c030c080cdf1000b0c80421a47e80016080221b073adc804421214c0040c0945c0020068a34001c08005d1080064100381d001e01d1600048cbfc10006028e150002a0800823003f9c8044082437300008c803c0800e9500206c800c08d364f00004c801c0805c8701854c801208025f9000858802a19100400360e97d8002c44a730002a02446400820802309000f78817c08003cb3198e0805204a79c0084080106902220c8018080010103b37c80740800b8904ca9c801008006835ffa3c80080801e6d003734801e8d841000061b2a3400044f44b400e6080811d006910803c629e8800460800e5900483c82fa080568f0022388186,
  0x4fd200192082265d000244807c022cd4001e08002650145688012b5ce840024081503d0000fc800608094c300bf708012100000d29a5948030080016f1ab044803c0809521006144806c1ddc6c010805fcac009c080acf70057b480320a9b10010e3e0294005408002e320dd3c82680aa46c000e0843c2b0000e0802e5b689c001e337ab8003601e0e4001a080a9430003c880108228e8001a081efc1000a3c801c0802d400242964e4000e080c5090060588010213df8001a0800ad9b4aa3c80167cca58002a08388af0000cc80621a486000060800c6d2979ec80c40f46a4002c1f726c00b4080052922b64480247d00cc00b2525420026a080045d040ac485120807ded00b3f8804046ae68005a17cebc000603544800060809c67000414803030d35c00022a2dc800be08014cb003564800608bfb0008c,
  0xa22384003ad29d98005c02f1d00022138f3c00660802c9f02b200800806cd700042080038f0098cc803abee91800fc0800443666900800e05eb7400ba0bcfb000120800161027d2480341a87c4001808004270066fc80f225c33001563e243c056ebdfc4800020801813001bd4804007c854001a080044501901080780849715000220800aca5ffc00140645c4000a080207d00b2508008080022308002b3054641001e03654400101342bc000208011e70532a0802a20aba40012143f9800520648e4014c03a07c013e3311b000a808025e1005aa0800408035bf00073880140801bbf0161b08004021e8800900868d310001f8801e0805a130008c48048080092f00321c801802928c002a81d3c8001208005cf007584800608020ef0022f8802c0800b1b0e31d08270133f70025842302000a87450900198,
  0x6144a8001408001d30d3d908028087a58100018080120801b550102b480060801445021030810a1c131401620800c770aa0a88010d061b800e00802ce3001268800a08003cb0430a4801acf403000a8080246b0bff00803c044ca8040e3e55bc00a008000e3080012526b7f5003008009ef295bfc800c0801c27005a3c802a02a2a000060800935004c5c801a080010f0cde20801e7155a400060819c250016588052080179b009dec80067a6058002a080351d02c5ec8012088da7b000030800615027c007e080ded1000168800c15213000240800c833db5288068360478007e3f53ec000a27d8a800900895db900004884d6032974003a08004c14f7a788072b2053c0006080aeb9000198809266dff400ea080163d121f40801e7d866c00160c9108000e0800f0705e8ac808808193fd0000b4805008000c7080025104022d001c529ac402484bedd4003a42ba30004a,
  0x78e880048b2ce78017403a71000da08016b5057b9c8160082ece50003cc8270048c6c003e04e70000540c6158003c0812ec5003920801c0844f090001c8805a2f5a3400440315740046052620004a7994840364bbdcf4000608367e7000828800e08082810018dc8006192290010808098cf000340801601be34006c638694006e080230b01d4e0803047fe0002080804d8100645080e002045000f40806c97010cf8804a0802add00074c80460800a990fb9b880120800313d1a114803e08009ef01a9a880581521d8006606f18c0026080095f0599c080040816417003018810e0800409005d3c80ae080002f10a940806608043c70048e4803e080064d0d2d18801c080094904efc08032512084002a231db8006c08029c300ff5080b201b32400f0080246700e6ac81760800e4b01c60080300800761016c6082aa0d8da400140b59240016,
  0x4cae68006e646eec00060ee6f0002808054f7004e00801acac73c000a080228700e0e880080831909000308808ec499440038030aac00040803599018e948054080167502fbbc801e02f1f0001a080317f004b2c801c080013d0331d4802412882c007a081ae9d000e38800a491b1400260536180066037244005e7f30e000080ef2d000880800329012d8086ec08000e504e868814808001cf08003a100ce59011008008a50020f880049932100026822dc4003a0800dab0179d0808a0714840056082fc7d0000b0801e01c99c00364a5c580016c650ac0036085002900003080240800607037848804e080038f0078cc804a100006b54c7188070051d6800260c5914000c080f47f0034fc800646e808000408000d35e5120805a09a346500000c8006080017f1d3ee0801e0826d6100012c80320af0000022080771b01335c8042080002b2dbb088078,
  0x17e8440042976f6001c8115d50003022d0b000160c02c4004a0805b1f0021b080287b30600032080645d00239c80220fb7d800900800b89021fa880500802ff50451e880764d63f4005408c81d9000084813e0801bbf05767882d6182fc400780800641013c5c807a0886839000028809002685801fc0800185009780816808010930e2890803808014d5002ec0806a080121f0109748012080420700292880080805efd0046788004080004308000c5373ef100540356e8003606ad34000c705a14001a080059f1b0df08030085c8850000d0800c0e3918000c080067f0195408060060380002a05189c005e080016f018e1081680885a1d000060803808008050032f08048080b69b0018e08078081e241000110806a092826900000c8032080d015000f88800c0826cbd0000a0805a097c7f500001480189c9d7c00ae08006070087e08340080013d072f60803c0856380422080040f007f0480d6,
  0x8002870078b4800802d2ec00ac106cec0252081a0cf000420818c08001d32b7c588014047360000a17e1ac00320800d3d03b3a8803408006a30a8180803208028df0084148012b37068003c0810e8b000280800c0800095d662e88016087e13700009c803208039fb000458811208043bd00345c801e08003fd004a28801a02207c00100ccc540050080016f3abfec8030080bb4b0020a480660808d85003b388036081052300031c806408256c100057c8038075a6c012c08040eb00157c817a01acd8006608002dd08006fb005475001e080092f002c6080221f27d4000e653200001007c7a0004a080044900a91c81f812b98c03de099582300002080160c1af4001208001750809108024027888001e35ea4c005486d78c0012080099b32640080320839b5900051480720856abf00008880c40366f0001208003b90468b480a20800b65002238804e01dc640054080509f00a20c80b0,
  0x370a9402ca0801b6b09b4f0810e080546101afc4804e08000df08000fb0d6f3900020800cf106ddcc80344acae4001a081095700057880343da8500008080018d6e3c00806c04649800c40800161019c20803808097f7008110831608030fb00fec4807a12a330000c021dd8000608000492e1b848018080d9790035a48072204bd800280c6ca800240800c6d00f5408050081a7f50008e0822e080269f0280f4817a080010708001b7068e71006c04e298003608071590175b4804c080006509990c80deb73108000808007136b6d88805e0804e3701254c806c0802e3700a2e480360800737b985788050080043f00c3088004273600003ed65cf4000a080068300cf30800c080539500fa08800c0df4400012092b8c002a38e098002c095876b000010807008001152429d08084080040f29c8c8806c08000ad08002a10181510108084e4b5000060837813035000c80802e9d093b60802a098c27100001c8006080294701b440800a,
  0x3a4564008808000714d907c801e08000a319543880f8286c280006021484001c08002cf044d24813201dfa000c008270370001e0803c0800a570404e88008bad6d80022080137b28316480c8522dc40024039b3c005e0800565082e0080060ce8a400320801b050d3d30803c086247f00026880de0b70d401260800a2100829082160800427025dd4825e0800ad9351ef88096080007103067c810e0259a0001c082a2a500064880260800259095f248022083ed7f0001c88054080050933837080360207fc0026088cc9f000118803c0801795247fc080220801de100e8148038080a8a900260c80be86d7b0006e0800257008b24801c27e1cc003c0800d854e16ec8158080044f11e91c80c043d5c400061c7ca800a8336728000a08017b900240c802a0395d0003201a46400040dbf3c000608000430b1198803c08003b30835e0808c1c7cf800e408362ff00044081ae,
  0x80095923e290819e0804f490007d4812201d350018cd92f8800765423ac000c080844700099c8002083ba1d000110801e023d74008808020ab0e9acc803204bb20003408052a5007968804402db30003c3b96480078080565f00384884b40800d2101bde080080800ffb0025d08046080181d080c64808a31cfb000540800b1101cb48800c08005d10028b0801e07a58c003208000490c5630804eba2d7401b4080696b0010d4802a0a1fb800200834f2d0002788064088da57000030801498f9f80030285d48001808020c3068c98800a080031318c894803608008c31b62b88048b717b8002a08003557e9aa4805c081d18500050c8040080b5ed000144802a79123800c2057ca4009c0c19e401ea1597f8031a73f2f400a808000e9010bdc8060080441700ac34804653da3800060951b9b000024800803e11c002a08006c50026d8802808009a900aea88032,
  0x8121d5000a48800acb9f04001e23c62800d808015bb0174d8801a08608f90000bc801c0803d1f0008f4804408fffc006c80c8dc002232af4800080c2f38002208018d71239fc807e1c9c380080026a8801440803e4100043084240800655057d38804e212ba4004808005ad003b7c80a804ae5c01080804f3f002304800803e2dc00100811ea30003b48060464904009c08011f50033cc801408005e700c04480cc080183b012e54807e0886333000028800408025bd098f708038243920000a10bd14006e08012d10149b0800c030fb8007e01c70c001802e4540010082d6f100039c802008006d312d9dc8022197898005611f95401564c7f3000fc08003770118888298038ef800aa176c74002e192978001a085ae9300008c8054080008b096464801c08996400024cca800012555ecc0034080ed950007a48042,
  0x270c24000e0802d71013fa08016afcd64001201abb00020080127d0072b0804e1073440006bb3138004e081774f000134807e0ff95000108fed70044c114cf80004086f73700015080fc08009230037c8816208478cf00006c80d80800a3d001734800e080052f010e5880240800a3928ce4080360cc6d40058047fac00d208121cd000300801208008c3014fdc803c33435c000e08fbe3d000038801036c1f800f842b6d80004075c3000020b5ad400060800f5301f5e0805808000d308000e306b611000222d1ac00282dee5c00c843132c004608002696bc1008026081b0b90007fc80100c9e94002659ade8004e04c93c0012081c2dd000628803c0802e970017308048080058f05348085048133b8020e080032b0104648044088b68b00004c80886f717c0068025c7c015002c84c00282166840024172cbc0002,
  0x80015d09683480780837fc0032a92e7802f20800a7b00282c806201e490000608022090006c4804658f6c806da080269b00086c801e112778001e08006fd0171a4800a094ed80006614f34000c41cae400800804e0b00506c80160872580044080006b0800119094a01000c08007cf483d4880340800059080006d027a81004e08024fb00bcac802a08006ad185e508042082c1c70000e480d81060ec00b00804e950029cc804e08010a5015560801808020ab000850805a08009255ee9f48028080aaef001ecc802408000d3015e4c805a02d99000060805189000354802c78982c000ca5184c006c03ea2c0090047efc044808000c104035c807e0f77d000060800139080019902709d008c15906403c40803dc10011dc80320906b230000208010080001d080001f25530100260808e69000634802e0359b800060800d690014dc803208017bf050758800a0c572400721e57f00032080a4ad0001948028,
  0x32053c00b408012af024a54828c0802ddf05001c8026687860003087a2400082038d6c005408011d70011c480800a2adb3000014805808014d503ab0c809810cafc007c8ddecc0104080e95f00010c803602066800c45de64000aa03121c001c0808c4700603c803e080094903321880d00337080074031d90007004ffb0002c06c488001e02f9b40136080521b001bf08026040424001c08007bb0050dc810e080013708001a313b2d1009615de8401cebb7b08027e0805107004664801c48594c00ea6ebce0003003048000140801933014438808a404b7c0024080153d01e7ac80ae1317e000d275def400f008003df47419480cc08007c9003cbc80e2080040f045e40801a42318400360800805002f60804c0640f800a408007c3119bc080100803af3001260803008011e71c82408032282ca400060b58d00052,
  0x800371291d0c800a1b5d3002ee5093dc03240f28a400020804fa90063b8802408001f7017480810808002bd08003ad013c11001008017330a1a9082c0560e7000180823fdb000560800a08577e500009c80606563ac00121a746800625d08a4001608000b50800101372e890014080074501b0108016081f7ff0000cc80aa080009d08002950759b100300802beb001e10804e0804ed700071c800c08011450010e480a808039cd045cf4804601c7a0002a100002596663c82d818d6fc005a080089b001c4880be85500c000295ed38001008155150010c8800e02d0d4000a0bb578000607c9ec00563045e000041da3d80014080078d00323080543038c8000a08034d30184bc80124337d00152080701f006bec81443f2aec0024080031d00951482f2080010d045d68805a080028d071b8c804808005996d24ec808c6c30ac001c09231c0024086fea7000054803c805fbc005c,
  0x7a3e8000c080149f000b40804861d790005c08661802ac0800fb316d120819609db9bb00000c8024a5d50c0030080624b00f0fc802a0800d21188238800e0800623053434802e0800071d23c00802c08034690245988088658d58000209333bd000034800c0dd6fc006cc0d15c0016080a32b0076688092028b7c010c060f3c01e05ef46401dc5c6b6c004609ead8001e080235900b63480c60800b2d2a3450808c080539f003a18800a08002870bb05c801210b8a000200809a75002020802a082d6650006bc8030087620d0000748034080375d00c1bc8056080276b02e6a880640801993052cb08048080c8e7000240811008baee900002080c60800e2101cfb480820809247000330812e0db87400f408042c50005ac80020281680048082de6b0003f8800608009592508ac807c080cee30052d4803c08001c134db8c8150080147500eb44800c06bea4003e0803871002fd8800c080769f001cf08036,
  0x801b3b005814808c0860b1d0000ac806408000bf0b082c8042080669b01be70805a08006a10058a480080801d35007fc4803c379c94001208083dd00145080540289280010100001fd3597880a458e740007c0c5fb8003c0878eef000030802a08016690059c4806e0804a45000fa0820a1f3cc405ca080070901098880060a123690000148034233e2c00080800151151bac80823c7ad0003e56ea74000a04d22000120809bcb0015cc801208000c701c6c88006082060b0000cc8024080026b009bdc80e60800fad28fbb8800a0811b130044ac800247a3e000b207f74c001408011a502ce84802a080348b001a00813e0838b7300006480167358b8006202bfac000401d0f4003008000e308001a3011cdd0008080aeb9002b3480220824493000b588054080079d1b6510800c6da628001e1bc7a4000c01b66c004e0801ef70b59c8803e0801fbb003064804e0800ae70077b082dc09f86fd0000088100,
  0x800ad902547c805a9cdec0008a06b154005a05b728000e08437a50000f4801608123730008d080260818e9b00090480ee080049d4d6598809e0894df50000ec81445f21ec01b4300a74025a08031f7003c2880580801b8308ee488054081a2af000b10801a0297f40010081dc410016ec807e080004f097e00800e080495500167c80641334dc00ba082eff10008e8800812b2a80042097325d00001c80600804b3b0447dc8166029268008c0814065000530800cb0baa8004608009fd839154802608013d9086180800c0814083000488806403f2a0003e08008f50115cc80a80802ea30235dc80960802b270212c8800a08007c30158c4801e0800d130058988048080682d01fc38804e0d5da4015208012df11b07881aa08242b900011c83880864397000024802a0800593025ad0800c0800b65005ad88038080298f002168801608008ad00731480860800a7b002930806a080fd3100012c80cc08017b301559480e008006df07db4c8028,
  0xba88801f4080021d00a960817ad1689c01060801d71000960809081ff00016e0800a496b03dc802c1f612c0012096ef80042024f94005a9bfcb000061d0a2c004602ec0800180800281018138807408013af000d408292080060d0665f4800c0bcb8c001e08000bf01ba6880720801d9f002004803203fe00000408004b12e3548802408cf700002080019927fac4808208003593fc34880ae019a94000608000290738c0803227298c002a02caf8002e080051100f0848020096fdc0136080009d018d80800808001750858508466080010701080c801a080002f44d130807289d0bc0024080571f0002bc805a02e6d000127d391400660807f8d000460801e02464400180e70d400be08000d3080093501339900ba0cb0ac001e0802c0900133880126d4a24003c0801999010f14800c0259a400864b96f8004e080580301ba3c801c,
  0x80055707c164804e080035501f6e0801e4eef7c0054091cec0012224a4800180ab6d800fe023f6c00de08210730005508028080446501d6a0801e0803401000a8c80300b801400140f9194005e08d8a0001a3b8f540018b354140070361d1c013408042cb02c93c802e08017bf001e4880380264e801cc0a11900036080015108031c803ec201280016081e26b0000fc8066080ef4d00027080060aedbc005a08001eb1b5df080021519c400880801b650648248066080f6370000f08008030440004808003d17e1490803a0933cd50000248212046f1803b8456168005a041244000e08001eb033358800608016f911ecac803c0fb84c008a080010d732dc08052a82a3c000c04b2f400080804513001964801eb26da8001808068e1001118800a08000c12e66148030080568d02690480500800295578c248028080a2c5003c9c804e,
  0x38ea0001608018b902904c800608004ff020e9880780806899000798804208002e7088b9c800e080180700504880a6039d4400d208b2195000018800e080383300fee4800419883400420423c0003e08001a300913c809a080135d001290807e0801f491549ec803679237800da0806079000e0c80305c1304003a0800ad9176220820008008ad632ea08442080799100021c804e086cf9b00018080c0289b00003608038dd003fb480300800935001b848092024d700016080014b03c83481160809cd90004e8803c0692c000180800139028e508042087f2c0006081682b000580800a02ebcc001a0ecf68000407bd500056a6b09400340811fff0010bc8038024cc4019c0801f91006fcc80140f9e8400360801ad50306e0800a028c8c003008062170003e480480800f4f00212480e002db9c0216080391d013c70855205563c00060260c0001e08007bb0087148064,
  0xb70cb400ae080364f0156608092082075300017c80ca0800b1504db38804e080008b08424c8068163d7400be1a7a800026096cf6100001c801c080016f0104dc804a0802f570238a88076265d9400500252a40006196cf000240800d13724f18811208004930058ec800c08286d30002948020cbbef4007814ee04000608005810f239081b44130b80042080006508007730404ad003603a4e8007407f3f0000c0800af1042de88010082d4af000318805c0801369010ea08016080125f08da14830208216b900107081ce928ffc0204080166f0d558480b2080058f04ad78805c08149e1001270800a08126890012fc800c02061c006c08016152c1a8c80120840de70004988020076c78003008f668007e08008f905aa1c8004083652300005481220800239013960811808016f900489080180814413001380806c08022b7053d1880080c858800101a10d8003202306c004c081943b00111c806e,
  0xe40b800540683b000060811b0d0004fc800a08214e5000750800653a9cc00140804dd7000374803a0238c8000cbd8250007804fe00002608001b709e6fc808a037fa0001208079c900241c800c0800c610290cc800a07869000080803ca70586c080e80800043080033d195691003e0f9eb400e8a4081403781c9494024644acd80080b11828007008005c93f5dd880540f3f6000140da82800460800223006ccc80b666bc0000300805d670006a08180255be000280b5fb0006008012fd33b1f0801a45abf400040800a39002f04801a0800859015460800408488800420800355080035f0051b500420801f39019f50804a080033b01157c804203b6c8008214a474007a084ed3700010086064448cc003610ec88004201ce3400180800fa70021748010083029f00018c8018087503700005480480801cb5001644801208003d10556b0802a,
  0x8009f70034c080600813d51002d808018141830006408000df0800175025ae9001e08db040002763048003a098ae8b00000c807844fa24005a0a6650002a73347c001e08001f7031020803608005c907758c801a080026907ac0081360805aa300f6b4802c72a3f4000a0800cb5023c88804a0803b9f01600481ba08000c108001b1028861008a0803e77002d24829435a6540044080b6830021d4801e080017f016b2080120801169024fec800c0811791000334819808030fb066fc4803402b944002a081c06f0000a8805003b6380058080076d023118808c080009511a530801e05f5dc008e08019cf0038588050080574d012a28806c02f6c0004e080856d0002248016469b78002a0807577002c3480120800b3f029b80803c08006fd010f6880082c8b38002e0800d0100720c827e0803bb702dca082da0b2f8c04ac081177f004f548046080036d004ed8801a0806521001afc804008092d5000354803c094ae8700000c8032,
  0x49194000c0802eeb00111c80a2b30f28009c1c0950003e2d08fc001c01de74006e5308c003a652a75401d608006bb009b18801c080002f094e30800e84901c0076080021d2a7c98802002a89800400ade3800980b5798002a08525bf00004c821008006f732ee5c803a0800d8508c070803e0800c6d00355c809608509530002f880460800b03111f8480780800c5b04167c8018080013908001eb014ebd004e08003f5080042d006e4100d40ba2c802200800aa9025c688072075e1c006c0801b830229d480480811f8900078c80ce06af70021c572008005e14f1e400060803f59008910802a08f124008c08076b700fdfc8004ab405c002c083988f00014c802808029030008f4803e08000a70e9368803a08001a513125c80b03db334003c24bf5c00100800301034404803008016bd23f7cc804a080035f00ba2880060bd0825000004819e0800bcf04f37080b20806aa30030848386,
  0x45f46800020979ad9000014804e06f3580066080009d5d500c80580800e7100816c83c6080bbc900048083602db640000cc2bde80086c10454004e3ac30000c6090219f000014807c080010701413c8060263004003c080201d0061bc80265392b8002408700a90000d0808808000e9089b20804a0442e4003c071504003c08004c100739c8012081123700213880240815eef00013080040900069000018808c9b747000580a55a0003e0bd5bc50000048010080003b12c414801e083853f0003d880782e86a8000eab24a40066083b149000070803c08017e1065278803008000e91b60088030028348009a119c640074080eb63003c8c831e567fe001b0616ac001cc103e480134080ae9d001b40802a0800e2f017a34801c080195b002c04801a1ce38000100837def0001e0800c0800059080006b079b190056080f42b001b8c8060043ab4006408014750061ec8018,
  0x1f5ec008808021c10daa0c804a01cdc805ee0824ecb00031c802807afac00240801c450018cc802008040db000c1c803c0800335181514801c024114000c0ce52c004e08018b90047a0801a0374fc004608001c902766080141ddf280058080ab07000228802a1d05a4003608016e5000af8803808013870014f880300800ce50217d8801c16d640013e3854ac0018296acc0026103cb8001e0800493aaf4c480900849a8700005c803a08004072283d8806e03e284011a0804b2500060880c408000590800359131821025208018ad11f3c48006080007102ed108068066020010c176d18017abdb2bc004a08000bf19fcc08154076f38015808010a333fb3880c4080246b0007e0803c0802cff000df880aa081e84b00191c80060814c390000c880662177ec00964a7eb00058080002508003c718d9e1000c1448e8003c0800e5d006b70800268fec40042b972d800d0,
  0x801733019b1c81960800b93003048803e1303fc0012080129700d1d880b4855c50001c022fc8000208030fd00303480040808563006d8c803c63290400180869dc002008263ff000a3c800408004cd004e6c809c1b993c0020030814005a022bb003ea028e5c000a01ca8800720814e490003b4801e0800745017ce8802a08008ef25c3bc802605fc78000c5c39b0001e08001b1802a8c801882a044003c0803a2702384c80460800f43003f60801808bec0f000090803c0824575000a3880020802291009a2480b8970ecc010a0801ff300b1d0816608055270017f48188080003d4e36bc801e08035dd001b08801e080028701ee24800a080179500a7588014083af690000a0806c08007d30bbd1880100800815005388805a373e3c001e0570d8002c069ee0003408005150036d8803e1ffbd400a60800623058ad080504bcdd0000a080016fd2f9e4800cb4201c00a4,
  0x804a45033438802408002a5080040f00ba0100bc080010700f9588064199d40006c080d7ad001ba8800233d0f400e40811449003b748028080003d08000431613f50014080560b011c7480580805c4d0072fc800ec3bd980088167a18001808220db0010c880f005a49800ce08071210045ac8096080474d001d90820a08086750002bc801c08033a1000ad4801ed277280060080025702701880b455674000066d6adc005c080430f00ee248016129ff0004e080775d014bbc800208b18950000b08010080004739d7d0802cbc6c78021a39e82c02fa0635d00078cc3720003c0bc02800421a2c8c00480b7bac000208018fd004ed0801809d7e0000456aaf8006008021fb000738809c0800067080034709d9210050080015d05c0c0802e0320dc00020800a9f00f86080061e4174000608007610036c8801e0815eb7001f34805e0800ddb0749108006085296f00006c80a4080310300ada4818c,
  0x8062dd000404802271fbe0001e3b00f40024080244100aa0480680801d8900211c80160bf9a0000e08009ef10ed3c8162080127d000d0081ec0900f79000028808416aae000100800409b2e00080900ed72000028752240004080963d00ba6c801808012412ce614821208000c508002e7078081024408000670900a8815e428fcc007808004cd01d60c801c0801e130a89e48078019a6400180316740072080179f001f50801801b1e0004e0b9ab4004e08022e5000888802a04e3cc000e135d18001e05e00c006a0c3bb800086a4368002a4e3a7c0028080024b0079a4800c0faaac004803af140012027228000856c72800660b4d1c051608001df08c560801005e380006e080038b009a4c801e08016550093f8808213ba8c019a08000a713add08220081d13100009080120d2c54002408001af00a2fc800683dfa80018,
  0x1fa190005c08003fb130bc8816008009894751888516d3c5cc006c99873c0048064554001e776f5800143db6800006046d84001e08005571eefd8809661b85401a808007790618e4800e0801e4d0020608022698a6c00660800ffd00a77080a8080220300e7c0803808015650028d080100459300080080160901b5f0801e08000ef02a3ec801c1edb24002008010b12528a48006137e700010080adc3000150803c080141b00415880720800095054354809811ea54001e466748051c080009508003730231d1002404f328003c0813d9b000dd08022080711500026480020302c8001635a21c0014080004908001250abfbd003408004bd139ca4804a080003d05f318804c19b2a000a808014750134d0800690bb14001a080036d0248f0800408101f500271880380b22be5000008802802b3c800240803b210684c080b6080184922c46c80340877e210000cc806820ce6c027c,
  0x809c35000fc88012042a84000c53bd6c007609c2a0000c080064700bbf88020065f78005208016150063fc80c20d60a0008e080061f00909c832a080acab0004b080e002e0f0003a080b04100051c8062080016108003f5020a09009a098dc8700000c805008002830175f4805e080035900835880480823a0d00016880140800c9100e29080180876800030656f2000820834b370000848008080058f0b5324800a080d04f00034880483047b8009ea7920c00d0777a7403240800f4300762c804212dec00038080b345000e9080900804219006cd0803c226d380006b74ebc0042080a5430017988058099406900001880e641c6ec0180086d69d000044824c0221b400760800d4f0b1498802406c06000500800139084740804c08028db09c1f8802a086090d000084801a088a0c1000020800c0af438002a3589fc001c0800565c31b6c8012081698d000fa88066080068300288c804e,
  0xdd75c00040801b0500129c8008081b91100048480480800b6f002cb4801c0801b6500087c803e0801bef001b2880280c79080044080037199e5c0802a082156f000214805e080e95f000270801ecc9564002a080042d9ccde084560801c7305a4ec830607d7d800b0030e08000401ea80001408032cf012d288012848b4c001c0800dff0f2ea480965b7bb000140803dbb0020f880b408002a54f9ac0801c0820f0b000498807a0242d4001230e8d000a60fa2fc00240802d49000e4c80b606cd10000c0aac9730000088030080a7e30015c880768fd0cc002c0800943003524802806f00c002608001b108001d30087090006080307d00271480420800ae700c74880069b152c009008072d9013e94800605dd9000180305e0005a8f4914000a01ab38013e0411fc010208c2f80108080058f04339881500800ac107a058801411e18000180800dd5002ef08024,
  0x183e30006405e668009c0801349015990806608086a500092481b60801b4100145882be7247640008087e6070000ec80781936ac005a0801e170108f8801808006a3010b68803c0f4520011a080a43b00ac84801e01bb30002808008db55416080121caeec001a080006120b3588006d95d0400300b803c00ba080064100cb68836671de0c001008039cd0018fc802608000c5080021d0301f100120800eb90f321480040813c75003dbc8012100001f3f95a0806611e7dc00062e8588001ea888ec00020800175036668804234df9c00240502fc007c081ab4b000bc4806e57e46800c009779802b608015c10102cc820651c1d000460800ae7a0c5cc83f208003fb080058f009641003c0801c8b0744b880160aeb3400360800f7f0709b0802a0837c9f00012c804808000f1013d34806208029a701a248801809454a5000038805a0816ecd0001648030080236300713c80a2080f65b000e808006,
  0x1d4da4006e08011630a6f18801e36559c00122b2ad8000c08001d300d43080de0807ef1002bc4800c080121f036e548010080017b08002cf01fbe5001e08021f11188c08066080130701203c802ab13c60003059b740004238c9dc005a08018c1023bf8800c0bcf7001bc642bb8038005a0c8039602fca4009a080024b61d088800c0813991000c00804a24ae44002a0393c8000c06dd0000300809373005aa080045a040800326c01fc0018457e2c0004a0cb54004ec964e00062082380900022c80480800fa104d7c48082080139f0f8d18806e5ccb3c000408003ad007f5c80060802263000d98802a028b84009c2056ec01380973740176187c1002020800071080044f04aafd023470a5ec000c080041b10cfec800e0806dc10026b0800caaec1800220a4bec000e056a8800240800685012c70800603032c002a,
  0x800551224db8807c080050b01b9c0803c422bf800360800a979bd5c4800609615cd000030803001a790000208001df080087100816500121048d8004e08008150045c480e80807fb5000cfc8024080be7f002eec88340ccef4000e09e9f0002e080247900a6748048086997f00003c8008080063da50634804608020510007388006419364000808004eb00572c803c02878c006c0807f6d005924803008029e3002c4480220801c090838c880442f3b900054084d5930000b8805808018f51e6fa8800caf5d8000d801c2f000a483aa88001e619eec00540833b4d0000ec801e04140800e8acfe1800660ddeec00ce03209000840801ac902b1d88390d0a30803720802e2d0034dc80220626a0007279d69400480a395c001208005d10074588024038700001a080006510fa8c802e3c8250000808039fb000a6080243701a8005e0800757078bac800c,
  0x81b29f00049880d80801c2705bc988012029b2c001433d64c004209c2080006524dec001805b754000608010af095ec080780cc650000c0817311000358802408004eb003df0802e0807735002a248008080013908001bb06a88d00461308480098bd324800d008001a517422880620801e010055dc803008c75af00004c8022030540000659a50400062832d8004a0801ce104448c80844c525c00ea059ff80112080002f06909c80661136b80068664858012a0830deb0003cc801266be80005008008f9012b6080120801115001a248036080329f01b250821c0827721000068813e157534012a208d5800c808009fd0021f880101430b8004e08007bb0930cc8050080026904096c801c280dac000c121044007e89a75000aa100006d02b33c81500c2ecc0028181134004a18668800160934a4001e080867d003b10808c,
  0x254d2c003a080abd300022880380800757003418801008004fd22e1988018403b18007e3d215c006c0802b31006fb4804e06ce5800ae853adc00062ae400005c0805a13013ce8803014fbb80004d7ef20001e081d7410002c48092080007f087c8080ac026ec80596081aaad001c3c802e085b463000060800605691c001a12b1a00022020244004a09ebab5000008805408003f54ebea0823816e45000845796480014080100f47024080480814ac10007708054080023900e42880725b256c002a1e9cd00024089eaa9000028802208063e900f8c480320982cd7000020802433b0080022080081500e37c802407b78c001e08000ef08001f701725100300802b97090090802406d5a8003c0374700080081ea6f001970805808002e7014a00800e0bff8ed000004806a349d1000140810607004588885c080025102d870801e84a47c00262593480010,
  0x800c4100642080fe0800a39002434852009e28c0002080098932c320804c27697800140544a000540800bc30012c8801c080003508000b304614100301fe72000780800161391530801e4e47dc012849d224002e08362b100052880360803ab700df1480507459e4001e14254000282ccbb0005603a124005408006a1a5296c8004baeb5c005c080047f01c4bc804e7804400042136e2c000a080022d060c788032ab562c005e0801591208f388078080010f10b8588006098a70f00000c80420800bfb039648805a08000ef014f64818e311638023403b0900378c3ece0008a08051f50009648016080037302d96080540803be100ab788060023d4800120802983003384805401acdc00560801d71004f40802e7d1ccc00600800425127884800e01bae8014a0800f2906d6cc801008000f1047acc80541623b4001a25fa0800220822bf7000d148014,
  0x985aa700002480080df4e400640bab940050082c3a5000064801608013f30155a0800c440b68007e080077301cc14805008007c91bcefc80760800101263e80803808045c701471080180804a23034720804c080158f029da8803c297090001408010f13870f8804208039a700706c802811ee3c008c06c55c0016200000bc66630801e03351c0096080609d016098806208011f5002c9c80340801e2b01e324842e0800fad00a5208378080008b080013d045d3100300802987008210806a0830d430004a48012082cc8003e080210d00d09c80a0080006d0e82cc803c09942c007208008050e9dc08056080018d012e2c804601a1d80014098b2f7000020804e8f41b40058080002b3be0d480e40800d0f00212480180d223400140871ce900013c800a0827a0010a20d0ac001039165c00560800d3d15f680801c2b7ce80024080041b04cb008018080110550b2f0800c08106c9001ba8801e04338c00ae,
  0x800d4f07e564801a063bb0006a0801c4501952480120839cef0001f8803c22a9a0005a01f2b400060800137014ee0800c08013811bb2c880201cffd800102d5a48000e07c90400940e48f4001e0470b80078080062b4641788086358e34013e0800ffb0075b0800a2fcba400068357d0004868ed400062c1bebc069608ac100064085ba6f00004880062d2d3c005a080047f006a688026080077901657c80d20924380024080085d001d508018797ce0007008004d5074400802a0800b6f00185480060205e0000e080098f004c0c8052080108726712080449a0048004c0801327003e4080de056b44001e0805815007c388002171e540016080010108006bb01e649003808000a70afe38800c285170001608035410029c4800e080010f07c2f883a208225ad00068c80400f8d8400504f461403c006fdcc017e080007108003730b01490012,
  0x93accf00003c8008080ada1001b8c805208079d5004ce0805a0800971074874800e0801591108610802459e22800640800de702328080622fd86c005a4032b8005a06dffc0042080033711671080d61347cc00d808019ed008de48050082ddc300037480ae0800713006ae88060080103f001d6881140801e130340d08258029fe002560803e6501d2ec81aac1d8e0000808033a302b810800608052090100248066082664b0001b8803c080005908000e505cf8100460663b40012082e73f000570800e0801a690022cc800c0740ec000a07a8f800681210580016080334107b1ec801e0800a7500555080bc05432800282b0218005a08008c3875e5c807408178a30001dc800409b0f6b00000c805a0803fad001230801408000c5c39e1880160801529073cbc800e37e440004c03d6f801760353d4065a19c468001e82029400187a93e4016e0815f350008c08156080011b00e51c8028,
  0x3f6c2c00ca08001b708002a1031a710066086e14300002480bc080963b00d0648060090cc2500001c8052080036d008958800c0800ae5bb575080080805bf100a280800a0800035108dbc805a1d5c68001401a59007aa080095901afec802a08017410d28188004751aa0007e08311cb0001bc80380803c65000ba48016080392f02c3e880440251c0001c080146f01b2b8801808001375f5f68802a08011c50079ec805004519c001c0800b3f00d434801e080018500dcb080604957b000180800b510045008024022b48001a0b8d0c003a0806f65010c5080c00804aed014d3080368bc9a40002080002f224f20809a0800fbb005f4c803c0bac9c002604f5b80088035b980014d26ad000361f009c024c113d3400d008008f5b360c48054080009d080035908e62d01564d8908018c32f0a00144080786d00be08812808003139618888048080fc290004488046080144d1bad04800226cdb8006a,
  0x8000e5080017509f131044e08000fb00eb44811604b63800283364c800248cbe30009808001d345d1c0801e0423c4005e0800065080016f3af6690018cafb180092080410b0007b4801c080009d08000c102bcbd004406629c0022080d559000db0809e584ffc001ec3492800100800c953d97b88098080041905615880166b5674003008002dd2167a480442726ec006a8cb8c000420806ee300d05c801e080886100c3008002080696b00e5b48010080686300048c80d208095e3002b08807a08369d100026c801208002e30053e080be0800cbb03705c80c04d790c00e608009a9006928863a080095500488481523000400010080008936fd20800c0802e070808688008030718004620292c003e080249b001bd08018080526d000a40802237aa6c00025af3e80028080010108002a50128b90062080050901362480280801a1100144c800c37a58c004a394ac80018033728002808010250322688002,
  0x80002b08000e51d73550060082c6030000848036050cb8000e080035901248483ea10e9c8001c0802ff500138080020807a230003f480b2081dbbd001578800c0803acd03720080180837f81000390807e083ba7f0001ec801208006170030908092080095501289c81f801b244001608204cb000150801e081bf29001ac4805408003df005e5c8066080002508001e7233ac10008080079f0051d0808408098f50001b880ac080018db8539080b60803fd30096ec84c208001670323e08006455d7c0034080008908001c1037c4500086199ac003407821c004a08001f30c9760801c0810e17003018803008019971720c8806808004c7003148802808015f7005d7880ba019f8c000c0800fef0042b480420801159130b4880020908c35000014808e70fd58000604df4c001e037bf0000e08001df03663480280568d400020808d01001240804c08145b7000258805408000c701ec00800e068c24000a0210f000aeafd76c003c0808c1d00dfa481d6,
  0x80113939b028800e0804d1b0020d480581f2b4c00020594680076090fb4f00003c808a197838004207dea400060314e8001401ccf0001c080a6c90045488024a771b001820b8d6c01f803d21402440800757116cf4817a07cc200002a85dd4002e08002a18a4080808617e304022e0804ce1008e488142080143b00252c80180761f4000208000bfa1126080220a88f1d00000c801a0801db3082bb8801e025d8c00160f228000600302400072081189d00024c803c09c1ec001e8582b8003212bd1400760803c11049ea88036d768d4003205dd58001e0848eb90000c48042080025707d8e8810e080119b001e14855865d1340006020e70000a0358d40030086650f000114800c08004c1031df480120501c00006046aac00360f1ea800200801639004e888030025598001208b89a30000148058,
  0x51b82c001208025bd0c828080180801b4102d1b08090081d185000bd0802a0d596c0020082a22700061c80b2080004f08000c530df6900e6080032b02b3f482200800cf7182d5480c2466138009a0346a4050a0844959000120808001d06000400800d8d0239a08038080fee9000230803a6779f4000e4b12e0002e080222100c894803208004c7002e60802208004a3019efc801a1364c800164c728c0014081089d001f5480300800d01001304802e0801d6900af388092080023900691480cc088217100001c8028aba5e4002c02f924002208002cf0c4c5080420800083288fcc8074070cfc006c08000ef080016f02e87d00c60812fa3000820862ad4d93402d6029aa0001c08010790119288020040348003c138650001c06d9f8000c093de0005402a948002a0801b051bb304802a08b37eb0000308042080020b080042d00b03500181935cc001208000f1023e388026080e93300083c800a,
  0x8054b3000edc8024080de3b007bfc80320836b650002f8805e0bc0c4014608004d500343085bc4cc998016a08009e3001e8c800a0801d35042450802008015c50020b0800c080df2b000ce8801c095220007a6a6b4c002e0805f27000690811004b0700046981b64003e0804031026348806016e7e8001e0804819003e4480160803d91001200800608000fb080073701bcb5000c080e7e9001e3c801e08000a3015ea08032d458140004085aa330000e4802c04084c000408006b90046ec801e16ff6800e608002390800515006c05003a080008b0800097aed4b9000cc0e640004209e9bf900000c848207ee4800de0808785011e6483960bbeb0001c0524b800a40411b0006016f2b0004008006fd009b10801208000bf043e248008019b2c005a08016f90019788082080293f060e648014af18240034080026b008724800c389274001e060fc0001a0c68cc001e1cc3700016,
  0x939264008c082ed050007348016045ba0000e0801d95007054801839a3f4005a148be0000a0800ce300888c8092080386f001448805e080080511610c8084081328f0003fc808608036bb00440880124578d40064b3541c005a955758009c08000e9b42e8080200800f4f014140806c080023b170fd881a40803ba702966080182221f00618cf7640001208002a508002e30190b50036080368f000670800a08001392d99b4804a023cd8002208011590e6004801208003710b3a6080960801e2f00576c8096191b08003008001cf010cc880606a0fc800322c314c002214df0000560802abb005f54806428bc240054084ba13000054804208001e7019620800611e6bc001e02203800483321a800f808fe507000028802a2aab14000c08050ef0032a4801ec9a67000040801619079a588060084d1370000488036064ecc003c49e45c0042082aa07000240801e,
  0x801525002d30800c0853815000048801e08af69d00008480da26f85803a20800a7f005a34802a0e91700010b38530002c08012370482f880467be9c4001a019e88004601cd0400180801093008cac801e100004703f9c08014095b580076080483d0077ac80120804159005898800c0851d13000030801408000890767d8829e080214900590480f00a27c3300000c8006100001708000531417e100500800f0732fc00816805443001ce08024b50032b4800a0800043080011b7bc781000c3b40a80008080adff001ec8803408004eb0c5f10800209d6040036025d800060318f40005a04af8c007c080dbf700521480ec0800fa3001b74804610000119f4f50804a080b0cf00b0d4800a08001d3056d48800608006df159a74803208113170002d8814408008410897d0808e0802b8d03d98c832474919c04320808261004fc88036080577d0002dc80320b220b10000088010080031300b088804a0800edb011d7c80060801345005888800a,
  0x1fa7c000808048470079c4813c0800c9100e5448026080a0c9000650802e180000b1721c48042044730008011093000880800067200880802a21168c02f632a74000960804be300039480165a8a48008417c2e0000694cb6c005405307c003808013eb0593cc80340800745002c4c800c744c0c001e08000d33bb800803c08398800a808004a908b7b8800c42eb20001208003730040ec800e08b587f0000208028c8bdd002f408038410070f8802c080316d0009d0803066b17000d008442930000f080e608014e7085b4c80582b560c0006080095f001ff8801418622000400801e89046f2081c208003057f75148290080055101fef4802e08000bf77e7a0807a0826a950000ac801c7ea9140014082c4a100015480184c53f4001e080469d00d360801e02513c00100805deb0052448012b267a000f21af73400547ba6540198098d5c000a,
  0x39a4c05b21cca90000a080026905ec5c8012080008303e2388036080007f080010d1cf11d001e0801b7f0d7a90803618a8fc00060e40a800361e9624000c080013d5f544c802c64400c004e076f60003a08001c902a33c800c080046905ab94806608007e1380a4880140800083dbe0608204bc0818001c0800e59036d2080560825f07000254804e8f5fd800820808ac10077dc806c0428c400020b3c3801a408006d921f8b0800a01f58400306a7dcc001408f2c0f00001480beaf0a28000c16bd80004e839fdc00480800a97a6146c807e4ef76801740f2850012008058d300261081320812ed100345c803202bd4802d6310a240046080924100c9908036115b6c00501f096c000408039eb00bd84801a08002a1017a388004080092b00642080424acdb4002c8a010400ea0253100016080b32d00489c80147289b4004c,
  0x6ac824019808004eb00c7ec840408558cb00009480d80801e890121dc808a09c610001008000671344908032119b7c0022083a991000108801274ef14000e077408007805ebb800040803ab7010dd080ae080003b30966c8006029178001a08dcc400120802cb7001b10805208022db07bc8480f015554400080836de10003c4810087a164004a08002f9005288810609443cd000024801a4b30e8007663033c00f608004ff540930839c080059351ed18809c10dac00126053b2c009804be9c008e096888001a32230c00280801e4001a70fed0001c13c098004e08128d7000f3c802a0800175018828800808000e508001e704de1900300800869001e0880c00831a7b0001188126080244d06152c80d8028e4c00040efd84003015afd4003208001fd4bcf50800a080193300177c80507b6ae4002a08011812409f881f2080096b0176cc8048,
  0x4d3d000140978f800060805c33001214800408e4340020080079d1ac624812408003ad08cbbc806001a06403bacf904800242990d0053c080cf610009b880420809a2500241c801004be4c00140aed6c000a080b5ed003a988050083608006c01e9400016549b4c00142ed204004e0822ad7000430805214ca6c000c080d7450004148012081507900087080140800af100363880120ad53c00180c8d84100000480661f7a6800400805d3d0004f880326bd7b40024019804001008000e904a574806c0478a400500809ac3000764804008b40470000548002080640100f8e0803c08004630568a880365dcbb4000c0348dc0094ca5e34002a2934480066080840500858c801e025aa000420815bed0002ac803e0804f850008208040080064d63ac20804408015290574288006080083301207c80dc5f237400982b78ac019c,
  0x2f52c017c074f3c003a755b20003008030370a56c0812274f59c00240c3e44004008057610138fc80420800161468d5080184c3e0000181089300006680604007e0800bcb0029e880060801d3f002724806e0800301026a2080120f3544002240ed38000c08002a508002cf0260a100680920979000010802a07abac0028080118d05463c803e0258d000940800017080040f09ce2901ca401494019ebaa228010613a52c00260800dbd003a60803a06138c0068081c6d50003f480601575ac000c08003a90621dc820a0803457000c1082a608477e9000034803a0802921007e908072080392900ca74802c55f79c000a21bd60002a072984001219e738001e0840b4d0000cc802a278f580108080016701b97880420d695c000c0812b1100267c803c2f54ac0044081ab9d0009ec801e08000651a1ad08054097a980018225b080064,
  0x80443f00242c802a082924b000980801619cdf4003808d3df30000648246080160f002818849c0fd860008008010fd002da080fc0819063000328800c04c1b0000a080029300df8c804421b0d40024081207900257c80527fb048001480e120003608053f303159481f0080004f08000e90655a5008c08029e900079480160800265012c90802a0802c930a64c480149399ec002e22af88003c08001d321d68080124500e4005025aad400220801cc906acc8803c04f80002180800db7013b70833a0e9c4c009608f5c1500003080060800269006b94821e23a0380012b248b40082080003b0fbf408014081ab430001b88036032b3400820327d8004a080e377003394807e4767f80022033da40002080100302f99080160801f0d02d9fc80080800c07004aec812404b69c00660800017180000802c08001c909fbd8807c56f490001a08001370296b480ea03bab8038e,
  0xc8e7840022bf0d18002408007b51c356080e002c5a000ee0803599001f2c809e080052900ab08808450d98000040802573029f58802c6957e00036081c46f00182c801e9666c80136149db4008c2c661400ee08003711b95b880501aebb800360807243008f54802808151c300018c81460800c9d038bd0802808007f7001fe080360a71cc00383c47a4002204b6c0000e097e2c005404ca8c001201d3f800220257ac003c08010c1024ad480360800241025a70802002107001bc3da2a8016208006d9006fec82f219adf000ba08004cf01440c806e02f600001008000ef0368a08096088e8b30000e48036085411b0000a8807201b3cc0120080002b080011b060055012623b5a8004a080208906ac1c800a08006c58e2b70802408003f1003a38800608000a33964bc8068021af4006c076474001e3298d8000a0812bad003c6c8008,
  0x8001b702b0e0802a4cc9bc000c0d2ef4008c17397400600800af30095848066153a1000640f7e18016a08015c101591c800c2e5ba400126594e800460a706400328d3f9800103292380060da596800300805bf1003eb880080d1a88003605f3bc036a099798024e080134301f4448052080011b1b92e880d40f78d0015c08017230bcdb8804e08455d50001e4807008020ab005ab4801e08017b3030660800cb729e8001a0800e5900145c804c08010a301fe9c81ca8895b8001c028410001e080195100954c802a460b600030080774b003fc0802aad7504003c08020ef002a3c80240811f63000354800c08035e70092f48044080f38f004654802a0803c5b000c08800a04653c00662e180800800803b1b003818804653e6d400da7bc9f801aa0803d6f00523c815a1259d000c60800161038de4804a05bfd00042,
  0x80328d052a80805a159bcc0072080011908003350504290010054df80020080025100621880100805c050005588006be3eb4004209f58800020807f33000b3c80100860f2b00006c800e10de7800a80807207018538806c08031a900085080480804a390096a08054bf99f801085a72e80004d36fe0004408cca8007c0335a0010e08001c104c65c85824a8680000e08004491714c480485b88e4005e080040f018be8801a0809cd900710c801208006171b4840800601f83400420bd970004611897400f00671c400b4cabcb4004e08001cd4029c08002080025100c6d48084080033b0276ec811a080139d0362808094080a59d00256880c0080015b086c28802c08016f9069680803608111a300040480460a0ae80020b10718051c34ccd0000a0805e73000804806e789fa0009c0801a2f013a18800a082c521000204800c080009d16dab4800e080095f0486e08040,
  0x80010f7dd7a0805e08000c7080013d027edd000e08001b1020fd880460dcb9c003808038050009f4803a080349d001bd88020027508007c08000f1080040701fce10042080fd99000594800e08000a7038a808010633060003c081755d001038811608161d700019c816831ce2c017208078950184c8818e08000fb5ddb1c845490f9e400983eb73c0028085689f00003c806802dff4000a0419a000146deaa8000a0800eb90221ac805a0f46b0001208003df0423b48050080014ba1cbb48084080b82700014c804004c5e4000c080ebd50005dc80a20a7ef8003e080826100031c808a080269b05c248802409e21ef000010802e0222fc00a408048f7001ad48090a5743c002e442290016a083fb5f00017c80400841ea30001748252510fa803301b7ed80012c80cac00b00802e25003bbc8084080a98b00026c806c18b864000408023090011f48020080cf650006ac80fa080058f005f5880ec,
  0x800e71006b4c80420be080001808001df03d230803208012530025848072084ccc9000068801e0b00ec00162c80e000620800833020dac801c084a8730000b4803c0800bb917fe448026023420003c10c448004236a244004ebd0ec800340413a0008008000ef0c75a081d4080392f00048880ca33bf4c05240800a75067e7c801e08026830439608016034c740080080f751000e8c802eb504e8009c5690a000264e97fc008ec01ae8008a27198c00022b35e000a2080067f014054801e5dc22000520800c5b00917481080804aed00da64801e08009a9001e90803609b64c002608001c102c948803408124cf000330800c1b30d80038080434f02aff88084081d06b00074082560b5b6c0018429e7c003804865c017e10ce780122081330f0000f4830a080011b6af0e080c8080594b0005f0800a080283d031e84800e08055e70005208060,
  0xe9a380004085cf7d00003080480803d6f003c0080260840f910000bc80420fac9000060a2bfc000a080008b08003b309aa11006e239ccc001c08002b3051ccc802c04e4ac001207cd8000360828ccd0000ec801e3855580030080619d000698800608036e302fd9482a008007eb5d70b48246080157d034be08016080139300114c806e0abd6d100000880280802ab901dfb8801e1121ac003cb6775c0012080246b08c01080320800f17004a84800a080026b013278803c08013371267808002183a64000a080366d0115c8808606a114000408001b7055e84803e0800c7300f59880280806731001908802c0802051060f108066ce08c40034adbe240206ac5e9000e8093d2000023b7614003c080006d080009719f53500dc15b6f4039c08008bf031b9c804a08003ad010f60807e080253d002b9c8016080003b0c6b8880b6150604003a04549800180823a8b0005b8804a032c240028,
  0x1b1064006608007f71187a88054af651000121f8304000608007bb082720801603e88c0108080872f001aac8032080023302b10080d87014d0001ed356bc0018b562d4007e08019791ac4588012080b3f9000814802808041ab02f2a4802008db2ab00001480280c9054003e8be848004e080463d0008d480be08003fd03f1b0800e02152401d4123a3c007e04a410001808a04cb0000e0812a0800107080025f06147d020c082ec130000ac8004038c94003c080de5b000a748048638a6c0032080003b047180808a0808edb0083bc804c08007b50229a4802416cf740068080061117289480060811f0001c99214800c008001c900d36882ac0800ce50248a0821c08afc4500001880240804faf02ce208008085bc7b000070804c08050930003a8801408003a9842e10801e14e5dc001e8c36f800e403233002bca20ca801aa02157c004a08003cb00b390800c,
  0x84b4bb0001c4801e6df3a00024080017b00d868804697cfd400540801003145e54803208009f50342408058b48f100146081d12b00016c809c0dfb44023a080e8330001e883e40800b89792890802808173870003c08098abdc30013e08120170001f480040800e090144cc8014408b14005403f22400dc08001cf0e4e64802a08004d5005cd08030022770000e080325d00511480060800c5f239d688004100003bb282a0802a084a97d000054807e08060d9000690802c8ee188001c0800a630f1140808a080307d0004ec80840801a030026c480120fe1000012080b1d3000d7480d40c7a24006408007cd1e6fcc82640aeb4c02fa080f787000cf08026060fbc00160800ac10089b880e00999c8005e0438fc021c08007eb0b727c801403521c0028026f7c00440802b330bf644800a034ad0002c08015970013e88018081f12d0008a880420f0e5c0012080214906cdc0807e,
  0x58000026ed140c04c14f0880054080007f188f4080c80457f0019608000d3010ddc81b2080024b008da0808e793b3c00a208002dd12ccc0801408017410038d8802e0800acf0dddb48048da16b4014a0800f2500cbe8800208005c9005bc482a40bbf74002c080059904ce7c800610c23800840ffe60003a0807cdb000534803604d10001023afc1400261b317000c008019ed072010805e11b92c001401a1dc019e08044db006d90802a0802afb02ce34808249d298005408026ef003ab0809c082ca13000258830e0801a3f000a0c80165c36700008080025101a980801063fea000780805083019590805a08014d502553c803c0fe79c04d459a2c40036080048b007c5080200800d2b70d7d080160b08bc003e08303c5000058803a0f9a14010acdedc00052bce134002c08eedc00360800ffd022cd88040080264b0be008801406d430002a,
  0xbc654c00480f637c001e080394d0005688006082818f00023c801e08014bd00d2e080de04a59c003ab31450000e07954c000c080051100ee3c801e08004fd0851c0803008008510021a08006369e24005a08ad02100002080282a29100020315790003608031450005fc804e05027800060612ac00180f663400420800577009698804c037170009e2c4fbc004e17739800280801e1304d5f8800e68926c00ae080078b085e50807e0cb1bc018408037d505703c838c08228b90000dc801e080049300b018807608004fd0a2e34800c3b79b4003008119ad00027c804a08000e5013cc0806c0804d410017988118c0901800509e7118023804c6980072019df4003c0800ffd0878c48074080146b1d6b1c8024080c7fd00019c804e08887150000808016081ee1d00036c808c0800d010069748004080939500336c804a0801115017e60804207561c010e,
  0x4f45801aa01cdc4000e08005f3030ec880482ad2880012301354000606ae5800700801ce100142880ea06f5c403e4023fdc001e0800829008bb0805008db9d1000050802848fa80005aaf959c0044096bd40042080069d0f3bc08040080258d0008408032080092f01ad94803c58372c002a080072702b75080480f0880005a0c05cc008208204bf0001f8808a08000b36fde0c80e60800a6700363880300821071001058806608009f518a31c800438b52400261f22980058203a78026a08024cd0013a480ea08003d104203080200809fdf00095080b4769598011e080e8db0007bc80a214b9380008cfb9a80078097305700002880188a3218002408013d507747080180802ba900c8c08036036464000a08072cb0024c0801408000fba5356880c4080913d0008d08036080334100a0448038191c54001806263c000602a3580042,
  0xcec9400021484300022080b1410006fc801818786c001e08003df066d2080500800175024dc0802220fab4000808001fd024f2c800a08006a300f8e8809e0c88f4004215d88800ae0800b3f00496c813c0a5287d00000c814a08387490007508222080031dbae51481022295d8002031ba28003002bb2800180800745167f48800c08016e500a480807e0805fbd0047a4800411f784002608000e308000fb0ac13102c808005cf00d6e080147f8508004cca49a0006257d70c00180a923400240812125000fa48006058eb8004c08002091716008048080008903c750822e87f7bc01b022bf0c033002d18c005624bca8000408006d3022aa0801a332e64000608b9b3d0000a0801204ec1c000c35ec24007c0800b510054b4802c390be4002e080510d0087a8801e27878400080801cc90029bc801e08004a3009a7080600f4390016c,
  0x810d27000d78800a08135a90019a48002084d4530002308082cab0fc0002159a4800a6b01c84003608000e924d770801a0800ad90039348060084a55d00041c824008005fb02b084805e10afa000fe08013ed003754802e080263b00289880a8080142103c8588098081d07700065880a0080c3a7005ef8801a0a029401440800bb900493c818c08055790177dc8058081e76100044480720595e000801770a000d208123bf0046b480e825c0d40024675f24000c08001390267b48036019da0004a49a02400060810e070038c0805808064c90006f0800c080064d082638803c14c88000187f07d00098044f20030408016b501828880742babd0009624c7fc001009247e1000024800e0801499005818800c347dd000700800251930930809ec1cce400fa4f10a0005008003f105050080520806c310007ec80ce0802b4b0064408130080017f00f360812e080429100407c80b8,
  0x8002870564d8801402cb10001c55021800483a5018000ed6dc3c00460800301008ee080360805ddd000264801e080016f080051700f3a900240207f000cc0802d0700dba880ba1922ac003c042b6400e6411e2000fa02d36c005c08027ef0b55f480840811e6f000964810608068ff009ae080260cc174d00000480ac0816f1b002664846a080094d2de7c880a80816bdf0004b8804c031980000e8512c40016080c24d0077588042080606500210c806e08028ed0815d88036113e6c0018080015101c0b4800c0808963007b3480700803ae5011514801e33e5680012080044902268c80c8092324019c08053ab017a24822408000c108002e3018c7d006c080150500146c80220804729026c88804208029e30066cc805a0eb680000208016971f25d48234080422f00397480c4080037153eb84817408000c70520748048432aa40032080010d097c90800601a9b4007c024384001433576400ae,
  0x802975026f20805e083c9670000fc809c02cb8c000807b65c0078080931f0001b48036087bf83000080801601b264002608004bd007bb8801c080094d0345308090080151f20091082c0080602f0012d082f80800a215226c082e407d4e80024080b663006b50800a082eebb0000e48012a756c80020061078000408028d5002bb0804808029c30758a0800e1ac1a40060082a8c00d003a6a4002c9a9d2400a806b684003aa191a8000608004ff04830c800603e0d000182451c0001210adb40078080db2500033c80ec0853ed900002c838a82dec000280800abd019a70805a0800ab5002994803c08125030014ac800608007d35ceba8802a080157d16d6ac803208000430e8c0083de08004d512af0481ec29ab9c0024cb893c000a62a390004a0800ae500384480400807ced004bcc80060802f270872708008080006b0216a0801e080b39b00034480100ff9b40006,
  0x2d75800124b622c004208000710a6f60801808067e502395081c80234a0004208324b900008c806c9db75400540ff2d4001e0800f6701d0e0800608005ad019fe4807208005c9c3e270800a080166f1f4ed4804808051b9023d24808c785ee4007e0801bd7058a48804e08010211ff82c80c467f8e400060808003010d8881da083be5b000414811401f20c00aa0800161080018d1260390052019824050a1435e0002601b0bc006c0801edd0ea7848024083f9dd0003648010081bc85000924807a08001af08003fb00c6e1005ada6a34001059e92c005c080069d0538048036539ee800220854ec9000114801e0803b8102c658801a5d9ee4008a0804135002ce0803a08003a913be4c80b608fd3ed000040805a0806e7b0197cc80b208016e5093cd88140080017b04d91880160814219001efc80209575b400040870043000084804a0800ceb00346080340802af1012498804a080468b0004948088080164510365c801a,
  0x80156b00f9a8824008188cf00049880c02bbb28003e080283d009d24801e0805f47010e108024081460f000b0880545e5ee000060801837000d9480106eab940038053da40012188020002a482164002a021fb8003035dc98006608003b3003de4808208000350e89f881fa1cc234040c08012790804fc801a08005d500d95880460221dc000e3c626000103e5080001e080006d08000bf036a7500120804ea10011a0800cc25e48007a0800241080038f00fdcd012ad0ee40005008004692440a0803008017b30029c0807e0804a8900031c806c02084c011e20a8100074080443f03de58800a08024c50039b48054080019133df4481ce0310b0000e73305400040803e2f002b2c80ce08004251de7b080280215a002f408a215500007881bc08007571ca10081148fa7c800506407a80034085193500009080020808a85003484801008000830301ec802a141f780008,
  0x802fdb0077e8802408000830e6c10802a0d21a400d43399a400de0807925002338803c0801ead0021a0803a4a178c001408005d500289c803a08006fd019d7080540801039340bd8811c08240fd00121082aa080313900882c808a080290303b1d8804a02f6cc003a080049d007f8080a8c90990009825b200015c253888003c080134f012c108010057630003022635003080800355420d40804c2adc3800088ca658003408001cf2963d08050bf1730004c081a1310006188036080654d00024c8038080033500701c801c6840b400c2080014b00d7e081a208000a758f494822808000430800623039d2d00ce080010f522110802208003e59a4334804801cb8400a47302ac0036080013d010418803aabc0fc00360613f8001e2967cc006e75b150009008000fb080063d013cd100062decfc0006080092f07131880040800cb903ebb0807808031d5001f8080e4080010f013e788078,
  0x1c0d6800345b5b7000f80e68c0017229052c00800289dc01a408035bf000cd4802408007570224ec80222f908800560827f9500005c808208005fb005e98803814a5c80018073628002e0f2634000e080282105e3c080126c55040046080142f006a50807a01ea0401021c80e801ae080017b3071dc80e4c5646c001e080065b007698814402241000cc798198017608031c70016848100156f3c00c08981040018082d0bf00009c80e470a06400a8082de6b00012c813e206a180014121e40002a02e34c003c2cdd6400b40a346c00362c7760003c09e7fa90000088054081fb7d000080802e08005cf00711c800e0b5028002e08011d701c77c84825446e8002e08771d1000084801a050848001609d2ebb00000c808006764c008a17ed08000c0802b3d00064080300810823001a208004,
  0x801d4b0045c0807808003b3032fd08006080526d00d70480240805f33029b4480180804205000a2c804a082d4df00015880240bd1d00030082e6250000d0802a080070900b00c8096028fd0000638cc3c000c0803b810047fc801ea071b0007801d6c00030667f6000121ac08c0084024694000c0b45a4009c0801fd3010e7480700803e41003b4c83908dd1c400326c2980002a138ca400ba0cb408007001a23800261000107170a5c801c246aec000c0801349250a1c807a08000530630c882d0081d7410003c8802408003f10b68608004102498006608002bd0741848054283c2c008c19a45c01780801709008ae4808c18985c002e08009e32e51f880320807b37000f8c80120828927000b6082a4080002b080015d4d73d9024c0ada00001a0804307000844800403d5e4000808054b30026d4804618e778003c080079d096a50806c0801df90297788020,
  0x8c62b7000038807e5e5f4c015c0579140144124c340102a2a3780016080060d0036cc8060082c1a70001148014ca102c001808007cd334bac802e0572e8006e080ff65001a0c8016080008907d2808054d9e2b8019a14183c047e080095506df988074080013307b3408028148e3000442c79f800160800d69001194803062d6fc0054651e34002026bd7400420802ce1000b90800a0801f0100855c80800800107237f3480460800ef9086c70800c91def80036086334300002480da267b48006007cb58007c080070900fea0806e492a1c005a0805e21019d50808828ca40001402b7f800160801bd901c674800c085dc1100014480300800551002bd4806e08433ab0001b880c61d9bdc011210f99804a40803ec5016da082e208041bf0114e480a4063bfc00280813e8f00024c80027aa7400024080b0cb0031d880184fbba80004,
  0x1ff6800440800f4f0013a0804c0f9138003c0800371049dd080060805a0d0186b4801449cb2c000a080000d080004f24565940300800251025818800c022830002a01ae5c004208012cd002fe8800c08001750221a0800c230aa8004821a8d800305420880024842eb00068b39e00003a080042d009eac803e08963ad0000d084a80800551006e40805009ab20004c08005b30424c880de081ef8b000ad480f09daa8402c608027170060208012080b98d0018ec801202e238001809920800940800c610639c0802610b694002e3bfc88002c7226c000061d179c003a02e8c000240683880096083ea1d0001148020080031d301024803a04a898003608000251ccf4480741e476c000a72c6f001ce080076109045c822e08002dd020538801a021dc400900896fc500001c802801a12400142d5074002202f5380020,
  0x80013908002410df159007e05e70402160800e5901c08081a40bce9802b8110148004a4fb73c006a4691a000d407f3b800601ee7e80082080064704cb84815008010fd005304800e08005fb104998801e080772d011b6c80241c3cdc0018187864000a08000490f2af0805603a6b4009608001cd3290f8803008067bd0003388030080d99f005168804eb90fec000a080017b00d6c88036080232f015444807427415c005a08005ad046ae08018080483d00649080580800eed1809c0802c0c7108000408000b503d7a0800206da240016073b3000da08027d1009fec876e0895c3f00002080a608006d90717e4803608034d300391880064ded940042080052901def8802c0801d9f000e80802a08009a9033d4c8016110400000808005cb24ae50807c085ba3f00010880320814da300084480540e37bc009c083c1cf0001dc803a0233400050080628300a12080128601dc000a,
  0x80018d083a90820a080341303d5b481b001f9d401b2080123101ad9880100801181005658801405c750001208010f32dd064805a103a78000a080042d080089f00480d001a893590002a0800a856ca35480643447fc004e18dae8005c1cc460001e08000a338406480280f4164002c24b4440040080309100bb5c806e080335b05d320813864b95000be08000b30180248012080413301c230800c08425ed00016880c22acbe4012a080abfb0002a0818c0800af3001a88801408002cf0687a0816c8c0ef803d404aaa000c024f3e000a60ea72c000e086b76b000128809408008cb8d8a9080120800577013e84801808016d9029184801208003770f9b88804420f990009606f3c4001608032e9000b5880560595fc003402961c001e0800d21536448805008243050007a8800c0800b99008ad080240ac8e3500000880a6080020b00b2ec810aa188f8006c0800e9b178e1080c4,
  0x800c5b1730e8805408000e5033510809c742758007e0fe7b4000e08039a706f2e0801e08046a900898c80280fd4ac00aa080079f012a408042080337f000c4c80c45ebe4c00aa0834ed700046081380c47f000100804be3000810803249243c00ac113ab40206080cc2300470881c80800d01001b8880220801d7500795c80b4080009d080024118650500cc0800a3d6972b481b80cf07c01b60803ee7007328802a080383500050c802e41fef8004808000e9013c68804e03321c0060483f54002408034550133bc80080800185012134801808000952336a4802408002f500505480460803fbf0406e080960afa4c001406f45400a008000ad2410a4801e0806d4f0100b0802013dd50005e080011b0fd2848114080010104b21c80780205bc003e18260000340816e05000198803808006b900dd18809a1bb24400b008005270046dc803c0667c4000a08003470e878880120800d1f06ba3c820a,
  0x80373f0015e48050080036db38a8c805e13660800da08000bf08009a301354d0046080089f38ecf881e208056f3006d3480dc51c30c00b0081fbe50001dc80481b8e9c003c7fa8dc000a0803c9705b2c0803202254c000a02f8c80018080026500e5f8808a0800167080026b00c1ed0026081f2710001b8801e08416b90000648022080a9310013c880300802d4d00fc188008762988001e08009fd00260c802804734c00549ed99c0024083fa1500003c802c08127210004b4800632543800d6080009502418c80aacfdfa80028071208009245ca04007c080055700b57482d60808c6f000e10812040b3f00050080357b001430800c080004f0553e8804643f6d4000208003c70043d8801208005c9004e5c80b40800d0300283c80940879cc1000174835c03a954000c46c51c0004186e0400444404340070059604008003815c00a018b37c006e0805b190004588010,
  0x26211c002a08136ab003a808050082cc2f0009a0801e0800923114fac802e0800dff009858800c0f3c3000084bc9e00022a41b1c000608000e5011c10802a087f88f0001148014080d0ab0001e4801288c1b00076084bdf3000144800208016550dc640805a08b677f0000648112080568f003bb8802c080094d0a7750800c0802b31002cd880f00800d8762e7d8820808004cf0a2eb881b84f5218001608035bd0059648062080033d004a38809a0801b4f0dd0c48056080074fa3f9a88012080159b000d6c803c081db15000524801808001eb47b1b4801e0822111000ac0802e5ed754015e0197380016233fac003002832c000c08000b508002c509845501160824001000128809a0800fef01ade4800c0200c4001801ad54000e08aa797000040807e0803aa505adc4804608dd31b0000188050080848300cc68806408001bb00a2f081d0087b469000110830a08001df01818c80503ea47c0048146f440012d95aa8003a,
  0x21564c003c7ce71400de08009ad00e460803c083248b0005888102237c9c0066080005908000f10408490044100002f6a5b30801e034f1c000c03836c001208021e900f7a8803632d0bc0054067f7c002a0199100030080429100059080544d09f800122f7574004e0800ddb00d258804802d1b80036acd76400b2080758b0011b880d40800fef0014e0816608050830002c4809e080072702429881bc03356000be1dcc0400260c7ec8006405dff0000c025488001e01d3c4000e3de9e0001e1efa4c00fa086af0006689ca9c000e0bcac800360822140034256b9c00660aace800141010000012019dfc001c02dffc00ce3f2d8801b6c36ab40654232ffc00308e33840004080026b8d9b1c80063a368000120806ae7001c7480662ba9d000de,
  0x3264840042080001f08002ab07ec01006008001a5012fc0800e025ce407fe080038bd323b881447769e000600801d1b0df2a0801c07d838003828fa3800461e296400120800cb3004938800808001f30e6ac8803a1d49b4001e080022d0800907006709000e2875b400345d0b1c0012080e2030002a0800c0804ed700067880900800469037c6880020800b9b0106e48040134484004a08019b5001930800c08039cd0067e88058080d3c90014e8805008009a3141bd8804c08003f10161d08054019908005c0292700004080017b08003cb037d8900360bc8d4000c08014750456b480120dfa400068080d37b0008f0801608001cf1bb04c804205a3c00054080056544a70880067e4cbc003c20df3c00022cea50001c080006d0c9d3880fc080083f00b460805a063edc002408011811ed35c800e08005ab0111f8800608007130f3814805254c6a800f208130910004fc804c05496c0444,
  0x80157d00169880060800a3d025ecc800e127d90006a080102501cb9c80020694b800067b509c000a08819df0000a8803c08007e1116a60801a46e73c003608002efc532408022191e7400123d63c8003c080011508001cf07f261002623949400421b65b0001c0804b7700a128802686034401440df66c05b208043370071e083300800dff0126408066082182300008c800a18b0a00008b1485000340804f8100589880362f78f400080806ebd000994803016fb34001e08007bb2ef8b0803a0806571011064802a0800f7f0615a8802a0838f9b0004bc8002080201d04981080180839011000380800a0800f0d00ac5c809044c6dc00120801c4f006b5880481188d800420e229c003608004070d9578800c080078b972c90805608003e503b18c80f40821c470001148036855f9000240800ed101c4b88030ce03b8001a1b1bdc007008000490800059136f8d008a08050530078c0801e,
  0x4601fc004c08028c10713f48008d98ee4001e182c38010608039dd00a01480140807271000adc803c080013308001f3015f2d009a080007f3a5be8800608000950ee7dc80900831a5900060c808a080153d0cffd8829008026d5007b8880d86dbe780238080008901bd08801e080300d04314c803008011ef0092f48020225ba400060801169134f90807c08001b101549882280814f3b000a988108326718002408c8b0000608008bf1e5dfc8014080303b0297ac803c083068900060480dc63eebc00aa0266d8001c0802e97006b4080a202448c002008080d700194c80b20800581429ac8804e0ffb640038083a745000134808a3182a8002a63cfbc00120816f1f0002c080660800cfb6093c4802225e570006809223b300002080520801ad7062d24802c0280ac049e0869ec500002883fa08007eb00984c80ba306cc0000e0827bb300029c80e831fd94000c0800f17002a24809e0800e1d0abe008004,
  0x29b1ec000a0800e75005220805a0805eb7001224801208000df464bc8800e080127d00d1d480780bedbc001208006410614d8801008005f30800751002869003c102a80000c238278000e01bf4c00a07d022c005408007558e88dc800618223800500800443007798806a0802c770182f48008b64dfc000a08001c1180b40803cbb522800a40800f7f009e00801201a374012a03ca3801822945d400102c1924000e08469e100003880041998c0017408c7cc3000078800c080073702784080b00803b2d00092080520422ac000c0801e250e6094808a080305b001d10802c0803c53006238800a080364f07d03481260802e07000678803c085fd910002a08248d0b67000301df0b0006408062d70025f880180eb4e803085677780084080028d205a60822608000e30233f480020d1e10007e08002c52880ac80286bef2c000e05ebe80036081b16300016c8060,
  0x800e273a3fe080120800f7f00342c801ead5140005608255eb0002b4801c252b1c0008080033531b8d4805804f8b400420805cf9012a688036382ddc003808030d70007f4801804246c0006080d495001280801008004b108dea0806c01bdf8000601ed74006c080071f51636c8080a5b374000a1bb43000180801f49002e2080a82c3430006c53c7a8009608000bfcc09fc813a0803857008ac883d208057af00a9cc802a08020c3018b208010080010714f280803008013670059a080020e953400be08000350718e0806837ab700312025904007008022e504425c800c4f2bac00320800b2301cdf0802e080501b0005dc80e47dbcbc006804d5f4005808003e57ad8ac8066024420000608034970028ec800e034d480016080022d0c23ac801e0ae6300056080690d00869c80d2080163d0a8200802a08010850ed344804e08182b100109086725af80c00fc,
  0x110bac003491a7540078080205100a854808a08016b508d2e880120801b2f03264c80320800827876580801044bfe0003608014a108a7ec804a0802f830009a0801c08000351b1bd88012080bf890001d480a2c696c000680800851004fd08208080078d006a20809208000e5032b5481b6ad88d0047a095382f00001c816c08039a100771c802a03417000140802263000a78800402f700001208034a5001ddc800208026c3094198808801c278003c08016c31527f0802a195f0c0026a30250000c366ff8004670a994000656b200002a0f16bc001e080003d080050b0b04f1000239ab4c001620f4c00006080bcab000f3c80ae080014b00c0d8802c080135d010d80805408025bd0008f8802e08c0187000024800c1905b4015c0800af100ba0c80680802fcf00115c80843d92d402880801f85000f0480b40800e1d0c08fc817a080239500a98881b0932638025808081b3003dd8801c,
  0x8006850376ec806e49005800060802813000f4c804208149db002db8803c02e330000a134c94001808003c7017d6c80200804c7f015fa480b44e00ac00164954c80020088b68001c26562000c614b89c00360805197004668801408349930002c08162080098f0106c4829808025b100d71c81100810003000394802208029c30574c880f2084a3ff0003d4800a0507300018080035501c14080260801583004bbc803c471e140016753cf0001808c123b0000608020080258d004a60801e49c4ec00664a1d58005808263a100007881a60805c4b00089c80e408023e30396d480161492f8001e0958c6500000c802408004cd0bf88c802022fc04004608154fd002c8880300800f4f00109881f4080032b8d2990801e0ab3bc025e080425b005368833c35d6e000e47294a8000a79ffa4001878bb74002408005a7003804801221bb98004202c2440038,
  0x843c63000040807c033fa8006e2b759402f402389c007e0877dcd0001488184019f8000120802ec301089c803c080165528ac948012080009d080010f036fc10024032bf8008c08184c3000860804206971c008e081f83b0000c0801a0811237000214818a766368002008000e308000f10c2849001c08006651bab0080b0080606b020de0824a08001e708002cf00f15d000e9347300024080238300f0b8803c28e350002e080063d00b61c803c0800ddb00f744803208000530f5d9880160800c310085448030205314002c0800083175274810c041f0401fa080062300251884e4080238f0210c0802c0805f77007028800608072d70086ec802a0806cf500b7c88064080003508005cb04a9410038080032900877080040801567000e58804808092710032e880149223d00028080149900114080a81c37d0000812e8a0003c0daf48002808000f1039468800c7eb100003c08000df92d40880600808f1d000ee8831808001af1902a880a2,
  0x6faeb8003c0801b83005990802e08003558de67c803e114b78000c080004f07b6e08054081adf50002688036776a1c00480800c412b498c8036081e1070001d08064080017b726138804202c9dc0018082fd1700006c800c03771c006208003cb0117f8800a26a0b40084080682d0079a4802a08024fb01879880060800af300ffe4801e08001cd741d80800e088029300001c800c9e0f5400ba4cf108006418dad00014085e6810000c88058025db801e6080029300a374830c06d5cc03f8b1745c006408010210ffe4c800281e1b8001008001150100c880960200ac006608001c9036d8080a206c57c00800842703000424800c081bc3b001e4c8006907c58006608003a1037eec800408001c11be99480146983fc001c0486b400307d2a94011011512c0042080a8550009a080482b2af0006601d39c00820d4e800134048698006c,
  0x15b59800200800e3b0032a88040080026b3635b8804a27404c00760800f59001f68806602856c0012060d380096813b34001e08055f3000f0080f008008f90f14a0816a086de1d000034867012e3dc0014080059f36ea348016af7778000251835400100936f9d00003c801208032cb000570803c08194e300031880200807b1700e038808a06b1f4000408001bb02648480086048d40058083d8400420468d80038057d28005e08ac38d0000248008019ea4000a0803307017ad880420a0d4eb00000c8036080233500583880f808156830001188034031c20002409c4da3000018807a08004a91bc2a4801208002a5040cc08054062398000a083aa810000548062080009d08002e3020441002a08047870009f4807e037430007c08008a51d79a8801e01c524004204a41800aa080491f00082c807204e50001360803d21000714865434d55c00da08000b50213688018,
  0x8000c108005d102ed4d004405942c001e69f62805460a2aac03a21d8228000a13fc140002060860000aab7674005a06c6d8000c080006d080008b06510100a8100008302e59080480388e000c0080048b00c360805a08078ad00132c80680ff5bc00040801bc5025eb48002255dd0006008009070036b08022081d3db000504808a01c1e8004405f2d0001e088aa4004808005fb061ed48012080ceed004d80841a0807d8d00116c830608006a10502c08180037c400022080028d0218ac800c1ab2cc006c8af0b40012719d780002080075101062480461fe3d8001ea55a6c0014080024b064dcc800615c2980028049f08002a080096b01d5ec80120802b7b001ce0801e0861d3f00020480180800c1101deec800cb9b524001e01d7600006165e7c000e0747c8000a0800b51115344808a075b100012080089b00a9ec802a,
  0x6a69f8002a695d0c001402f0e400400800dc719e8348096149d90000682cfbc0012080a3c700252080020808f650028b4801e2157a000ee0672cc00180809f37002334801e46c5d8008408011d70b481080080845b75000100804e2abe9400220801ab90020a0807408034af07e06880460800ed14d637c80500800199014a14804608004ff00ac80864204f674009c09c279700000c803e0803d730066f880040339c000444f6288000a0801a510010d4806c08279cb00030c801402065c0058063d7400202731ac00a80800cf102bfc48054080153d09d504802404e74c009608018d900815880420811b6300049480a80dee84004e08006ad00773880840648d00012082d74b000104800408e785d0000548030080107304818c8062080092f0cb9808018083938f0000b0806c092c080016084eb23000144801808007e16cd9ec80020d473800344e48900012,
  0x616280124080035507eea081c408006f100387881243225900054080048b0e287880980858a0b0000c88012080134f09da9c80101339140008089d3bd000094800c08c5171000044801c08477f100014480380800e2700482c80ca056e5000020801e8900429480c608038c906c5c08076080007f20d624819a080033d03cca081900812f5b00120082160800ec3013d3482300801ddb05013480ac08100a300015c802609ecdd5000010804c0597a80006080a9b100053480f0055cd4002c080f4c300016c802e2b7478001e0800e5910cf8c80180805273001b9c8054080507700a5cc801a083d0730000708006da84a400a658018800020800cb5015664805805b46400140801e4d01e08c80180800e8700392c801e0e5fd007f20807ef1000b2480964dcda0004801e55000400800301019b30801e0801c130d8c2480367f7dd8002a0800a6300632480020800ef9147d70801c080da5d007b48802c0395000004,
  0x80015d09c27c80ba08002ef080038f016b310108080074f01c0e0801a0804df90015ec8030c1fa2c001e08262450007108088a34a0000200800b1b0409c0800418916801441261b000661561d4049a23f3f000dc6c0d98000c08195a10001e0801408028bb00381880180809e8f000ea88036061c5400060822391000970807608000b50dca7c8002080493d004c6080aed853540040084589f000414800203af40001812fc10001028383000540802fa5059ce88072537a7400025129e00004080018d0800305060709005a3e112c00200800aab0a3dcc803c08000fb08001c904d775002231045800540801b25092280804a3eaca4000c3fb99c00280ae51c001267d3a00096cfa1c4007e553c6800740811f7500047082b608041110330248114080014b080020903660d009608003f5037d1080180800bc3018ea0803847de90001215e57c01240b9bd4000e,
  0x8092a10003788290080061128fa98819804c11802560801867079284803654e3a000120eb92c00260802b99018d30801c0800a57265428800237c10c00121000043063d108028080076d3f6e40802a080016101b2c4801808030ef001a1c809202de38005808014b7018048803e0804c9900053c8030026204000a02c568008c0f18e00090084d00f00004085080800623004fb0800206e5c4018c0ab83c00040fb91c0050080f60b003fec806c08033c1005474800c067fdc01e6080664100077080220800e2f0091d48024080391d0061748048708654001844b44c00060800251d17a688008080007f080042503747900280aa2680038080250702513880e202f54400082b4aac002808005db0d2d1480483cc68400325110d000d005295000a29c26c40044021d0c00a20875d9d000140803a085ae110000fc801e0800653614190805004f8100046,
  0x800923098b9880980fa65800241369c001140801fe70320d880420800161014d5c801603f8e80096080009506b70c8006a23b10004208066b9002604801264531800142b8e60001c0f8e08001e08003fb00fb04800c0800dd50011c4808a0198c000aa08070390058ac8090080c92f00011c823802fa2400960821e8d000210804208064270063848032080079f09d4d8802208009fd002c04801e0441a8000c0812f83000b7080560467e4003a090f90006e0801c5502a4648282936e30022e08380d70000c480040ca6a400241a3d54007e1cf5d8008a0811ec0048080161b036264806008a30b500003c80a408020ab10321c8006080026b0cd2d0803a0282cc00a410981402649fcdfc00ee0bb65000623e5cc4000c6acc9c004608000c11b6918801401e8e0001e314ecc001c088286700003c800e08041f30074508004,
  0x2e4344002e475488016e3b586c006e08005b30065e0803c08012bf021b38802ad80614001c03e094000208038cf0008d880b40800f5b0248f08052080016f00abb480245ea9340036081013b001488801e1b13bc009205b38800045a42f002662cfd140004080076d005bec802a0309780024080069d0111c0802008010f3002180803408ae9f1000018808608086ef008ecc802ad34b18003c081cbaf00064080760801105001ecc807839c57c023a080bae3000270802a08004eb14c274806e189d40005e0800191242dfc82d8080078d6cbe3c8006601798002208000890b2f74c008080275f00079480160815d1b0000a8803801af9800520800bf50c545480082030d400340800347016c74801e08000651545008014698b88001e0808eb1002abc80784e389c00b407554402c434129c001e96c280004c0491e80006cf303c00d2,
  0x80024b3cab0080360d112400f813f18c003c085e97900017c8082080d1ff00016880f2082d3eb00005c81ae13831800260816475000d84804e03c70000420d0d7400280b9f4c00142584f40010080026900f74480200dbc4400160809fc700019880aa14f5e4010c81d17c002608000b308001753d2d41011808003d706045080680220c0005408085b70001e880405e552800d40fc41000ae058a2c009c08022390ede8c8204169cfc00520800c77042e7080261b67b4003a080018d02b3b0807e083a38d0000548074080028107d4c481720805383006798806803ee48000a01b03c007e0806e8900025883b6080006d0d5bec803008006fb347a8c801e0d4740004208689c003604e0100046ab8a540048080138b001be4802601d098002247fcf40002d5d5a0003a0f8064015608018d7078d8080682462f0001e,
  0x200a800108081c9d3000530800608049df002fbc800a91005000a202cc640074080032900b954800a171ed0005a0875c53000084806e18c580000608157c1001c9c801208002f900cdd0804e0688e400360810c67000218801c237f9000200800f7f004610800408002bd0e0bf880200800445008cc8802208010e700c99c80b408008f50019ec80ec08010870021ac83d808008ef23fb1c80244b4c7c0012080123700176880220a4274004e19e76800140e5ba00076202f1400ba080065b00e28080323c1f4c010008012c1004344809e08001f70e3d20803408013430458588110080d0c10013b88174499570003c25aee8000a1f994400121ac1c0004e080018502f274802a08a3f0000c08005bf6d186880540802cdb000c90824008f8f53000030841a080035901e23480380803c35024cd480040800607011a24801208005770087c080380b4a70002408025970227788004,
  0x7f1440078083e60f000284801c080d279003cb48020643d5c00f61a1070000c3aec380162088d2cb0000c4800419ce9c00421f5a980014590c20002e080172300e2a4811a0807957000b7081fe08032090016d480ec08259d90000d4800c08003a9006f0480d02252ac029008036370600ec801e08001a308003c70089d9002e080213500164480180801bd9001f14807208017cb0b809880c20c0098b000004800c15e2b401120802a13043ba880780816c4f000198813808003df067458802a097357300000c802002c3d40012080074b00e8608030080385f002800800408017090e02c880680ef2780048470e28001e6b9e640070080739f01335c8044c4744400220954300410468d3002da0801e3d02b1f480061c33b00044080035b0138e8801808cdb230000688024082bfa90000b08016080114700120c8054080080507db148060080032b00515480200be874010002f40c003e,
  0x73a6fc007803d18c00781c579c007e056798002aafc294002e080008308000a32af019002a080012503d3ec803e08010f1003848806408005bf22a3a0819808003f5b07ed0852834c920000e08029bf00064c802208002c50e9940803e08052ab0006f480364096a8016808240650011d880240809a5700d3408102080a04f003cac800a24052800ae08001af037df480146741f4000a1908f0002a0800053099dec804208011d70045d880021c58e400060800b234713b88006080064932bce4806c02fbf4002e0d321800420806a3d00348c815c0a712400f8158f9c021a08000b5080041b0297d903181c360800ea080017b00d92c8152776da0000608dc6400340802047000834806e019cd00016080615b000bac805c0800cb30035ec805e08562df0000308020098710008402c5e800760d6ac4000c08008a50019a48008d23e6c00304b674c0018,
  0x80119b32bf50806e0800a1f258844800a08080cb0043e0802403d578004408032cf00185080c60802a9d004eac8016077e08015017d37800680cf2f800428a07e4002a08009ad38a9508292c00024004825173c004408001d33ca5ac801e218e4800040800bcb0d87508012080061f00a10480a20800d79005d18808405c22000300330c0008a08001911031dc81560800bdd01e4808008066ad0002a080008b025f24800c05a734004c080139111b14c8014235f3c00660935d39000038813608000a763e8148032080f0d90012388034080018502424080600b3880002c879f2802ce0b853c022420f8dc006408080e70025bc813ad89248017208116ab0015e48030117e4c005a0801145027cf0801264bcfc00020ef908004234430c00160bf658002a4cd064007408089b3003f44808e08008bd01e960800c0801a350028f88002,
  0x815e5900026480980801183007444807e08007cf03c0508036348acc00360255e80096211f54001833640c0048047df400ea08004450128d8805a849b5c00240801d4b02cf5c801c0803cb500059480145665640016080007108002b317db110018207b40009208028f700aad4803608039af000d90802e0dcc5c001a0812a51000320805208092d7002664801429a25403a098dce400c817607400280801e0700783c80a809c678700000c80cc0802ccb04a3ac82e20828cbb00007880a207a6dc0020080187721cb7480100804ac3000564805c08002f90411d4800a0804193023aa880060800d850030b4801a0d8c68009c087ee750000a0803690f914001e659128000405d63000320801ce10ae94c801e0801e17002890802a080fabd00599c8058080263504baa4802c1417c4000a6e57a00218080eef10017b08324080254b011ba880120800a13019654802a265e500010,
  0x800e21002db8803c02e160005e080010f0148748026080f8d70006b8800a08001c904446c803008054f7000c848036080184d01bb8882be0b2ddc001e0803ed70024c08006080048102295c80d2178950021c0800c770a2a08808a080adcb003894800208000290701c080b408001252f3ed8802a6a54ac00300a5c44012c08fdb7d000014804833847c00600800c070013dc809a08372c5000048801408049030089e08012080018d0f959c803008080ab000ed4801672501000200801391035f50804e462b0c000a0df200002046f9c0001c02a198000803b33800b4717fd0007808397e50002608040d03ce0000808018a7028370800a08013f9008034800c049f8c00500c284dd000004801208010b10038e0800c08043c7009908801e08000bf080017f01fabd00420e8a980010081a0ff0003d88044080299b000560803c1ba8b8001e0809ca300b764806c0800d1300aba4805a0c0ee00052,
  0x8080f50008308042080109302902c801c082e25b00051c800608072250003188012d2042c000808131c000a08000290a3200801808440e1000270801e0806607014d24801a080976f006fe0822e69b34400101ab734001808007ed0f6684803c0801a510033e4800e4c1a20008e9b7f0c001801c5cc000208025cd0010908046a8573c005c0807f5b000664807608008e10e02e080180811bd500051080120809cfd007b54809e2019d0003c080032915ebb88004367bf0003008000b3034c50802a5d648c009208003f50058e883e20805fd50012cc8158647cd400be08000c1080033b066d39007a08018b320f92c80960807fb500bba8805a0803b2300a30c80120800b7b18b1b0801805f420003a080050b0a3f5c801801f17c00bc08003e5004a6c80340aa369d00000c809c02b944000c0806859005b448030085011100003c800e08517690000d08132080078b003e44803c053c8c0046080de7d0007f88008,
  0x80033501a5a4801462c99c002203c4e00072a89dd4007e6f2c4002900ef560017208001fd012f0c833c091b835000024803e0d5ef80076080041b09e484800e33f4400016319d1c002c08016cf00a9dc801e4d560000522705c400bc1eae5c00225293e000aa08013d500a774806608021dd003680810c663a080006027bf4000c0801b4f07ef54800e080067f00252880dc083fa9100009080cc1a80f8012208356d7000314803c0800257023ad480180800dff05d9d4806c0f5974003c080079d00319c8096080016f08001850a96f100a0080031d4779308012085b1630002dc800e08018d71b7c3080586057c0005c151b5800600d476802680801051051e5880d2084aa7700008480c602bc38003ecb3d0402220828c7f0000c880160800edb001164800c1a37fc001201a0a000500818e4b000100804c08009eb0016388452af493c005a,
  0x8cb3380030a5217805400897a8000202d59c005a17b930000608002dd035d2c8016037f680060087dee50000d8807208001df0487a4806e08ea27b000058801c0802033001c20801864a970002c37743800060800b11078b0c80280a2aa2f00000c803882a7bc00a208148af000b08828808125b900020880e415271000280800a1fa556a080320800b6f074c54801e0835c0007e08006df2bc444802e08000c5064ed8802a0803067001bcc80080830d1f0000648070080006550469c8048080006d08000fb43c44d004a14608005a037ccc0002e100000d2965a480140801871001354801c13a10c001a0801e6d008830802a4a7b4400a208012530101c8803a0537b40036080109300f2888006080006106129c8002c335f800ac08003ad0a8870805402ede8002a08d2f6b00003c8018080010f068ea48006080024b080059f013a89005010000132b0b88800a08000d302718c802a0268b00012,
  0x80050b0991f8804408001b103b33080300800af1008e7080241299f800580802527000b58801a20f72c0040043fa400560384f8002a10893400040800cc71e3bac80081ed2ec004c257454000c080035b448a7c80e012f51400120ca568000a080008308000b50333fd001431396400960801237031df0805208005ab331764810e08068c500051081040800269080032900e4f901d2420cfc009e0e55e801da039c64022e052a08004e02da3400d8080123100d01c801008010e700300c80440800fb30fe26c800a08024fb011e5080540800515009a088066080149f20f4b4801e08002ab010f20807e163d34001e0cd848006608007bb166dc4802a080769f0009a8801e081aa91000e948006080060d2a4e00806805d350000a0806191000804800e081a0a7000100801825d1b002040804fd9027478816c08027550c98d0801e06a65c000c0ee5cc00500873a8d00005c806a,
  0xa14a3000900801da500353080ca06a22400443b6a7c001c04f5240032080230900a7f8801c065a00000208048970157ac801c08061ff000264800608008e1539628805a038cc4003008018c102a87c805c0802519016f0c800ab113c8016485d9f0001608022210017f48042080007108003fb01f9e1002408013bb019d58800e082ec2d0007ac80060800d017ce9b0807806230000960800a6f002c148054091bc7f00001c8066b8be6000b4b27488068e0d239c00500801b2f0215e480ae08028510120a0801009414000ae0800acf0631ec801e01df5800300822a8001e04a6dc002a0b1588001a08036230004cc800608037df000f58801e0800f5b00199c810e1bede000100805213005280806c0800097080011b046ea9001808026d5010908800208008831bc79c809c01ce1c00040803c53022fbc806e08001c901d0c8820202310c042008026ef000d1480f608005930740b88138,
  0x801f1b000be4801c0800f29001af480300800101080022d0af50d0054081ac1d00009c802a2f0a90001e4449b4002408ed5e700003c806832810c0046080006b7c56908030033150000c9321a8001a08409970002bc807620fb38002002bb38001608230cf0000e48006174060003c08151330000a880140816727000440804208027b901091c800a08017f51679b8808c0fecf000c61990e406fc0801127003a0c80900f981400f4020cdc000e0802e2d001028807601ab4400680800dd344093c8042080025708702880340800139026f408038081a2450000b0803c08000350a5b78801e0b2f4c0046080080f00c450805408631fd000228802408986bf000060800608019db00992480240801795133224803c080004308004630363e5002c0f79c4002403fc14001c0801981000e648078070e0c00020800125054ad880160803af3020c04801e08019a9002be0804e080002b4ba2e4835a08012531dcaf08320,
  0x21afcc0082080838f0006a880600800119081d0880141b2ba0000a083cbcb0003fc800c05e46400200807bf10046ac80228129700024041ef8003008009d9002b6880060940f09000024808c08001d300e22480160800f950052f88048adb54800060801ca501161c808408001b7048ef4808caffdfc016001c26c043e080af5d0018008416604dbc002e080570100cbe8803208003cb34fd3c80280803481000d5c80ae0805d05002748801803fdc80002080511100b2fc800c0800af100778c803c0214340046080047fc1db688008bfc4580022166a04000808115090006bc80160800175009a68800808002d7018838807003421800542bccb00038a0ee80000a081122500080480746b3834001c9b697c002074cf84003008108df003dfc80420390b80054547e80001609359403d445967403f0080da5d000a9c805a29133801da,
  0x8009050b2fec8080080137b01db3c802a08000d3080076d01a39100100ceeb00024019c3800260a65d4001c03762c033e082a52f00089880120801bbf01459c80180800313010064803453ccac007e154f5000300327f0002a080360502358c812017d4a400382f2bd400a6557ee001da086ea4009e080022300835080061d9f240010080044f0204248018080097700489c8018081fe3b00072c800c020e44002406d70400020800f6b0ca3c0802a194d14008a080659300e43882400b45f80006b976bc004208007db01ae788336a22b54031808036bb0004948004056d5400660800eed01a0b8800c071c400002020b9400103d5f54005481084c0050080002f30679c802408002d70178f480168029e000300804aed002d0080266a585c0042435c700028685b60007208174bb0002dc801e0207c0001a,
  0x80044f003d54804808000d3080017b032b1d0028031464003c0eb9d4002a080186702fdd88044a2b4400016080023900f174803241f710000a09993c007208002ef044058802c080023b039ce0814208001f700fcfc800e06e2400258097b56b000010804c096af800860948440228080020b00b7d481da080099b017678801cb378d0010e217fec00bc080110b058b4c801c08032c900759c800614bde800244942b0004e08076330062dc803c5e7f34000207c498005208029870cf0fc8032081ede1000fd0803a08004d5037c4480120800e4b0269e8802a084dec100003c80020805243021380803c080c8530017f880a808004ff0e099880180803833001ad880761f97c401a40818ba10010d4803202cbd000640801d090bbcf88056083105500029c800c08006d90024a482b0026fdc00aa3415d000060801237002084824c1821ec00160889e0003053c880001e,
  0x235c8001408001f300faf08048130e40001008058b5013da0801a109984010c1292dc006e0802c09000e7880d8080025700a2b88190080041900c888800e08044c90004fc802808012bf000da48012080002508000670a0939000c084499300018080b60800d8d006f4c80d00800ed100237c80800800511415c6c80d6080059500400882e880332800a21373c40068d3454c001c0f17f400de02397000562a3f6400369963c8009c0806703021b6080184f783000100803fcd001ef080860262f4005808005151f955480980823bd500023c8040080783d002f048014bf54d4005a50e5f8005408184eb000520801e21d2a4002a21ff1000ba02bf84010c09ac2c700000c81a677814800b208015cd0074ac82f01ad5740022080011b08003fd038cd1003c1c8dc800240800cfb2a7fb0807817fac0003e08023ad0aa92c805a91ac50001c080069d02cad88032,
  0x8000ad0b6a4880420800595040fec80260eb2e8000c0800ad916e860800a0800029084c9c800c0800107022e6c8002080949f00b2f0803c0c3e9800ae086d5050001c481d2080191500d2a881b873443800c4080028da3674081e2075adc001c0ab48c00360804897005ce8803c07b8a00074080699701ce08800c08017b306d66080c60808d0b00157c800a08015050747c0808c080016108001fd01f1a9006c04cf70002e0d54d40036032f5800c20802ed3002aac803008000650a774c800456c2440090080066508edc480e609de7470000108036080038b41a4b4809c0cb464000408020330fcbc4807e0809d5b0004088132a86f54004215afe003660801c55007a9483ce2130c8001c04f980009c0828c6d0001088072080ee0900636c8026bdcbf8003407f0500038080069d66b7408036425524001e0802417002038803c0903c2500002080120842df900008c805e63e1c00024,
  0xc77474001c1d0454004208117ad0004c8803c1829700078080404500bd00800c0e47c80020019df8000c952190052e0802149016954804009db240132080d5df0022b080320808b09000334805e02f8b00012093b8dd00000c8026082b6f3000140801208000a308004d5017f75006608024f7001c70801c246b5800962760240032157208000675fb44010208013070b8928803a061e54005a14efb0003c080e4170009d880200448d80010080793f006d08805410001cf038d3080a8552300000e080c49100162480046f17f4007a97ef28005205fa24000226f44000221a259c002002b64c001208f0380096b3a0d4001e08001c108007b50093b1006a02f7fc002c08002d717d544802a080092b001810803a01ecb4001e1fd70002f406d2a8013a97346c0016080188f005b6880020800b0300a9648016,
  0x8000fb08003cb0265d1002a0ce8c4000c3d1f2c000c301bd40030080067903cc8c80241ecd9400060860f01000088802408000ad27169080040821d850005e8807e03186c006e081fbfb000190802a156a84008a0ee1d80090080222b0063f88010024d38000cb2f77000140ff5a800343357000140080002906bd8080a608033a302f5bc814408003c706c0e483f61848c00284485038000a0800bcb0017dc800c081152d0000fc804a087508b0000888022851004001e054bb8003e0800577094eac801e08126d70013c080060de3140072076f9000540800241034e588028021708002c0800239571a8080600446c0004c08204890014e8836208002510b5b1c81aeb823d8017c0803071006b3080720800e5902c9148060080458f01ba6c82ca080a6b50006c8800a09198c00060edcd80008523a38001e04e90400220a1d480002,
  0x80155f1c0240801c081ca7d00043880120cbf7c0072080c0bb0001808014081848008808092410050b881f408041bd01b6e08048080240503e8f08040080300d0317108108080042d0258c08006134a6c004208000a707d5508008a228a000700801843008340815608001b103b304800c0cca8c04e0080018d08004cf009f3d00420800e090015d8806e080229f001f64800601b470006a0800a634d556c802c08003b30c7054801216a18000b208000430d9ecc80980806887001b04800c08057b50052f480061d0fd8000a08007c900b61c8080080092b009bcc8072996c5000c4095988019208008273039b480181842fc00500946cc003c04972c00100805437000564802a5b51c8006e082cd3b0007cc86460a89000036b68b24002a23bbc0005a080af2b0001748050082bcf100005c809001b77c00069a724000040807019007a88806608000a308001c90a026d006808000c50134248036,
  0x80008b08000a70225310012080007108000e95b934500021a5da8003608425570000a48034080033b0151bc81580ceb04026240e5a0004201aff400bc08774c000a05fd30005a09c3ea300000c812c0802e5b0529bc83803da0fc000619e35800705aa158001a08003d7021ae4800c238f84000c080f4a30006dc804608003970124c8800201c1fc00ba080346d0201708004cd7808004e08000594c080c801e08021e9000b70806627e3dc00440d522c008e0800053080040706c12100bc08000df08002bd09821902461c7eb400fa09a8a7100001880a8080247f0008b88030080307d009b28807a295cdc004208164e70004008354081ea01000118800c0803dbb006340807e0807a9b0016f4809a080ce5100039081020f6d74009608012793944a080360a97dc00120800095080010f02bf5100080800805201ac0805e0b2a7c0012c335a000060ae144002c0814d410001648016080214f084db08008,
  0x8036e30100a480260800b650335488138080020b00bab8800c041bc000fa0a9b9c00245c0b440024080217d004dc4800608048cd0031b0800e080377f00209c80a0080557900089480a8080292102f2a4806627c348012808024670041c8826e08020110becd48456080b9890002a0802608054130022c48030080d117000b848042080e17f0019708006cdee84001e0d5ea8001c08000893415508018080018508004e102838100ba080314300243c80660d50c000022b0964002a0800d79003ff8800408019ed001aa080b079a480000403f348000c080119b00e2e080080812a0f001150807c0800989003cd8824608003fb01c104801a0831d770002a8801e0800e7d26fda4801208005d1043988802a0801aa710ef64803a080033d128d90808c0800185080059901419900c408035dd002550803608005d5005f4c8098080002b080003b0cf29d0096020af800181000025c606b8803002d35800b41bc130009c05fb8800241991b000a0,
  0x801d6900ffb48066ad64f00038022e8000240800ce32fdf0880f008037a9000418801c06a9200020046f6000060802fa5004d44805a01a36001d40807c8100dd38803c08046e50134008106080033702dce480143a62f4004011520c002c08076db0003bc8036080010d080024106b8b9004c946a70001a08001d30087bc802e080109d36ace080020800119014cec801c0ec874006c0803c6b0007a48042080062f0470888102445a7c018e0201e8001c08005510106b0803c4716780020c06598021a08005090b53d483de182358011c0809c2f00e1b0804c08622850000488018080e8a90015d8809208012410011b480064a4758001808001e701f9488034080035901950080980800c6d001ab080280802b4b006d8080086574d0006c219ef800040800f47018990805c230d58002297989c00320801f7b0147b080042f2e78002a08015f700249c800608009250a5d98805a,
  0x8018c7014130800e08636d100002c80a20800aa90209b0831e08121af00358c804e080147501a8d881622b59ac00542b33f400342fb6ec008408003710075fc802a022ab8014008000df080017f02052900ee05c9ac005a0800ac188dd1880da085ab0f0001048058070dac001406094c002eb63d3000fe1b74440004351b94005002bab400d208000e30ab69880460e6f9400489ed0fc006c04d1e4000605428802be3523d4015e053390010886dfe000b40cd41800420800427006a7c80d2080dfb700659080180edfe0000408000d3021ca880840800593488af0801284863400e63263e0006a0805897015a44806c08005cf5afe348060080006b0374f4807412cf5c003a172428006008062db0003a8800608013450403a4808c084682300013c806c02967400ee0803be103f840853a0800b111416b4801808006f701434c8030,
  0x80a577002b14803018a254001e08013af1ebc70804a45f2d4007602c910004e2e9dac00444d066c0052080f8210009d8802a0800a9f6bf4fc8050080963d005714803a08001910800281010e01008069770000420801e89000be4801c0c567c00780800a3101191c801a08003d10048e0800a08000c7080021d01a72500140804e9500a36c801e064408013c0815d57000150801886a000002a080013d08721c80120800611008fb880600286f80014080019900eea082c20760d4027e080b01b0009208174080238312bf3880ca1c647c016a08044bd0094908036087e74f00001c807208522230000808028776c1000300800db70125708020893d1000348d5ef800300802ec3004fc880380801fa500c9c8802e08004a9030bdc806004016400300dbbf40024080da5f0017f4800e2ee30800340aee70002a2fc09400320222280028bb6ff8005c08027c50572908040,
  0x2d266c00960b96a8004c08001af0178e082240800175024db88040080c509000b88803811400800165fe1dc001812a86c0044090b06b00001c802a0801b650061908036244cdc00de0800c070077d88270080037700af18800a0800a7f11a89480126807300014080804b000f388042080047f06df3c8016913548001208390dd000354800e05f7b8000c544f000042081b3fb001414803a36a2a8062c0801051002ab0813cb042e8003c0402c000060800b510016bc80481b57b4001e0352080038080a83b0004e8802402d170000acc8754010a173c98001208011e700dc9c803408089ef0032648002d42f48001008000895ff568803601b1ec00660308a00146080471700319c8036080096b004dc8801c0800097038010800c080c829001d288032021ecc001e080232f0015c88076038ab400bc0852e9100015486ae08041770203c88016,
  0x8025310525a8800c080743f016500803808003371b9d9080540331e8004c08004c1003a508020080563f00a550804003297000181099e0003615261c00620b7d90001209e054000a0801f0f0123788002080006b148fac80b208f458f000030801e08009fd14244c802a08017b901770080083be1f0009a29367c008a080fb17004d58814c080010f014dd084cc08003f13678d880140800a7f074bd080ac282bb8007e080a4d50001bc8036095776b000030801a59b304008e02b5c0002a01a4e4014a080064101012880d80838f800140805701019e80801e0805aa100122c804679615800380808f9f00b6988006080b59900035c802a080127d006968804820f7c8005e0801cf300242480980800125437164801e047d1000162794ec005a35b8f0013257f0fc018608033410284a0809c0805afb008928826608001d300acdc8016064050001401af180072,
  0xcc9be8000e08d0ffd00001c802208021e508854880080e279800700804cfd002178800208619ff00002c809608099c7000308801204e02c00280854f5500024c808062929c004608028d500c738808c080044903a480808a116d140178096ed7f00002480eca9bc1c017e080575f008e6880c00cf79804d40800355c3d98080900806c5f001020803218aa84002e0800469004920800c101208003c02eb9000442defd8000c080018d07a6b08028080061100dce0809802c030000a45435c0012080854f003078800808009ad026cc8800c0834efd00011080160800db700185480266835d8001208051a300e18c80cc2548fc00181182f40042082db0500015881ae12ab0c031407324c01e0081436900013480880819f15000504803208067bd008410840008001c92e23f0801208001674c0fa48020080045508b4bc800c0be6beb00000480040801c7300df44800e50c8d0001c,
  0x8002230800557009325002a080274d00c8a08078080002908000c1170bb1003e742844006c080f2930003ac804e08001f30aedc0804204fec40076102870002008006d300afd0800a09742f900000c8030080031d09a8b482d25a9368001ebec6040058244aac000c9ad16c00780415740050ba2c84002e08015830062e880320802d1d00184c830408df0b500002480502b3c1c009c4dff14021c01fde400ca08004c700bbf88008080a53b0022b8808208005810039cc801e021678002cacca900070a4a3f00078019980003008001f7016f2080320802a250011d4807008002937aa20480180801381001074802a7a9dd802784c5938019c0802a9d000f90801a080073702f51c806c0800ec32cc5b4806408000d3027654800e12424000120800bfb069f1480340800abd220aac807e080121d052908805a0801357088ecc80b00807bef0001dc8010080531d0106bc8008080862100211c802e,
  0x1aa30c000e080c9970070608046080da290007a481c8119dfc000607d8980062080059f73018c80fa0803e870066008174080095f29e938803246e31c008a080156b00fca0840c08003b303d9f8801a08003b915b06c803608075d90040a88024080074b00faa080be08e044001e03478800720936dc900000c80600800101cfcb648036080166f05fb08801474d710003008018d90094f0804e087943f00017c806608026c900b4688010080aa5d0044288014080015100e8608046081be11001d7c803e080010d08001a5017f4900581165f8003e0800805005f14809003667c0154080cd310006e480060849e83000258808a082763d00057c80020817d1100028080a06237c005a0068100018808003b30cb1d0804808b3a0007608191710018fc8008d16a64001c5e73940066080004908000a70a15e1003c0816ef5001f68800c01b0900014047e58009c044d700084080fe75000c5880160e4ec40024,
  0x84a64006004bf7c003408000597009a480840801e17080dfc805c0800493005324800608052e5000a0080341d6bf8016e08004070503f4804807038c014062e364061232a90800e408b470f000040802408004c1006868802e080009508001cf0ce37d004408012bf01066480061b6d88000a08002bd09e8d48048092839b00003c8002080037721fbe080520800e3501b62480ae97e120001e0962f4003279fe40007e3a5d3c001206d3a000820803e2f005cdc801401d00c004c08004270c935480ae08216f700030080c06d788000145e2028004c08000e3080033d0666c102a608073210036e482163777780050049e280058080041b4b82c880e00801a8700b3088096080259d00081480100800107098b5c8048080bfcf001a4c802408023b1000ccc805a08279b5000360800608810f5000084800e01fdf8001e08000490721248066130c90001e08007bb0043e480780800d870c1f848004,
  0x1fe09000c6080040904cc2c81e808689400120800a97005270837c080016708001cf03a9f900e608000892ec82c801608252a70002408024080089b007db880c80809f7700117880d21c846c00720831f450003a0812403175800ba071b74000c886fd400320824715000fe8801208007c9044d048048127894002a1eb2a0001e0800e8f162b24805e1a83c80020080030500d0e8802a0801fa502d65c803a0800c41003660815e1392dc002a1a2b5000120507bc000426961c00c605f838000c081c32b000e40841408017e11e1f38819e080534700f2c4806e0800641005f80803c080f1070018b8800608148790003dc80fa06d2d8011a0800043080092303bd6d015808052270004b4809a0800199019ad0801a080135707070c80120804d2700c4d880246c4e50001016be100008081d6f9000560800c0802849066a1880420800dd3011abc801c081d4b90000fc80020d07c8000c599630001e,
  0x2db658000208000b3312f5c806408003c70ca89c80020801fe1001288804c0807d33002c108062024094009001ed64000a0813a2d0038288014080ca5b00095080122d1acc00b2080055d15ecb8802c031c70004208006fb01a29480665c800000cac901d401520f6568001e080390100580c800c49fd14004c08005d1080073700498d00020810505003cc8803008174fb0007e8800401f0b0005c1fda28006c06d820005231353c02f40e469c00f81221c401c608ecd6b00001880300800a2101bcd880660802ea5035604802604c5e0004037d5e0005008026b3061fc080641149a800da08193b500016480820f00c0004408025f9081448807208131e70001e481780800053374664802a08000d308002c502a691001408009eb01053880520275dc0008080366101ea04801005c0f40072080079d00897080087caf60004e0d9384000602b6480064,
  0x809e8f001d14804c2941bc000e0800449005d388034080033701cb60802a52a9c4002608001b104c400805e6bc79c001a08000950d2d7080525c472c00780800a6708679c800208035b7000a18806a08006fb0046148008080ab7300277c807e32ac88004208077a700169480480808411003a0480060808995000568801e343ad400409a38fc06ea0504a802d2080009702f1ec802208001a305ee00802008018130df340801c033618002a0a7ae40008025964004c08004b101d73c801458bdfc00180802831005024801e0ae8c8007208020290241548048081dbfd0011a4802805b3a400320803b59001cd080185b11e00052080006d080061f03519d000e08021e500d0608024080098960ad3880040801ca5001f50804a080006b0603d480660800097080018d052031011808002771a4f00804a080468100047c8060019eec014803776401aa8c251800aa72063404d208000c70b3670800c,
  0x801a6b004434801e0802089010c2080964b1284002c8be9f400460800287043ef08014080ab0700017880942d5ac0001e0805cc3008274808a08096ef0040b0802c2f9c68003c08018430c776080721a0804007c080269b00bfac827e583c4806ca0c2ea4000c080224f028cbc800e05f380013e06fa3400060801979002a98803c080035f01ee808040080013900f900806ccfc858000c78ef70001a0d5284002e0b7180001406d348000608027c1002e54802a08121eb0001a8801008004b100eb98800c0801ce10f744080320e27d4002208016e1004c38805409cab0003e05fb54002226bc5000c608000c102553c803c082854001a10000df028588802a63103c01cc0801f99131eec86ec0801e2505d02c80e808023330012b480122372400024085c90b0000488078094788005c272090001c08cb98001a03c7cc0054,
  0x1add8002c0813b61002150847a0800a570024a48018080011537471c804008093e5002874804808830c900003c808c08003019101a4808a0822069000170801651d9d4002a09ce10002402692800322e6e1c0036487568003c028de000100800469016200807a9a426400de08003594cc4b0802823df00005602270c001608002e33ebea88078080214f0be84880720802ea30495e48024d238f4005008002a508cbcc80160a1c40003e04401400040800119080030506ab0d000e2453e000240802605092138800a0818695000c24809c5f4ce4003c0815e99000204803c0824d55000234804a08348790003b8807c08018490068d081340802b5508108881b6080023b12e0d482e8b5decc00520800751011e98818202d3ac0226029388000c289fe0006e091de030000448010080037100fc0c80388cefe40012081be150000b0802e08019330056dc80061c53480006,
]

theorem S0 : RSFrame.seg 52065237000000 52065237996664 0x410400000114504114001115101140415551014414144104144101151044010005104040504045040005550040400445110114004140101110451500104504115101144014115111410144541514104545104511045005104500040051004400504510044015145104414101100144144011415115040504151550104010504501000114415004015144104150540015045104100144150545154150145140555550545545555115515555545145555554501554505155111555505551515545155545155545145455155555155114555545555555555555555555555115555555555555555555554555555555545555555555555555555555555155555555555555555155555555555555555555545155555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065236991808 0x0 D0 7693 = true := by decide +kernel

theorem F : RSFrame.finOK 52065237000000 52065238000000 52065237996664 0x410400000114504114001115101140415551014414144104144101151044010005104040504045040005550040400445110114004140101110451500104504115101144014115111410144541514104545104511045005104500040051004400504510044015145104414101100144144011415115040504151550104010504501000114415004015144104150540015045104100144150545154150145140555550545545555115515555545145555554501554505155111555505551515545155545155545145455155555155114555545555555555555555555555115555555555555555555554555555555545555555555555555555555555155555555555555555155555555555555555555545155555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065237 * 1000000 ≤ n → n < 52065238 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065237000000 52065236991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065237 <= b) (hhi : b < 52065238) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065237 52065238 RSData.cov b hb hlo hhi
