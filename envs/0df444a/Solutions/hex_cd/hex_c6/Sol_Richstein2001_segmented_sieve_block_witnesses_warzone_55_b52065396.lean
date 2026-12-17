-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065396
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:04:09.123938+00:00
-- url     : https://prove2.me/submissions/5ff273c6-4185-4fb7-a788-5ed5322a4aca

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065396. Every even n in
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
  0x1a55c0044084647b0000648058080218500a074809c0801fa501035c803608001992b221080061d3de40068b1485c004808000950de2248018500a5c000a080a7e3008a00803808003b31e07d0800408002238d8d188014080187f01cb208012485e1c0006080002b62fc90807008049e7009e7080081f40c0002a2e9b0400660846e0007e0c3f940630cc1acc0142080021d2a29408150080033719f6e0801201ccbc000e34b9e0004e024eb4005a080035f0800655006ef1000c087c7e1000188803a08019970029f480480800b8905c25c800603d5d8009211ee7c0012080035500502080780801d710019d08028081d84b000120802a08013eb0d430480120801a8702179880020800ffd002b24801e27a058001c082ffe7000330805c08665f500003880580801a17001548800c7b8af00008060520000ad19c7c0014080445300398c80f614a5680024080007106cbf0963c,
  0x46718005e08ddbc004266b7a800605eae9800620802b4f0014e4807008022e500bcac800c027f6c00080806e9300a744806c08077cf00025480de034fa8000c2d1bb000240801a11000b088006023d7c0030038a5c00be8c8620001e08045af00212480e605e8b8025e080dca9005164802e0802b3f018f0080ce080ee49000334825255814002e0080187102fd008020294f4000100bdae0007e0800815306c9c8018080e8c001a09a040000a0987fc003018600c00b608377e70004a0802408078bf0031d88028080d2fd001248803608eb25b000024801a0812a6300011880c603278c011208009fd2b831880200802821020fd8800a214f1400c6080223901267880140800b9b05521080240ed668017e0803f8b00047484680806011000dec828ebecec0000c080b6db009e58801408003a14a3b00800a08004e10084b4800e080e2d9004ed08022,
  0x10000950f8c6480b6080193101064080104054e0000c1e5a7800e60da534001e08003f50800445007d0100220b07e40014576344007278b4700028ce93a000724dc8a4006c08006df2a786c80660800059063108805c0daf600208682f5001c2081a1650014c48374080206900d0c480222366a0005601b154004c1a8e540036080007f04b5d0800e37e674000a082e68d00048080140abd18014a088d00100005c80600e2f1c00220821ee1000e408008622eb000ee8c6b2c00680cacd77000004801e080098fb8f1088016080045d0df0a4805453d81c001a37ef400024080063d0953f880c0080067900a9188012376aa400ca08001755586c08062085d97300015480300803307003a9c8060092d26500001c81ae084949f0003008014080f86300024885b0080161b192828800208033a1007bbc805a059840006408023b1000b88804e080652f0017ac804a,
  0x80187716509c8026080c979003fe8807808001df0f0938800403cf6000065e53e40012087e09b000030801a03d444000a080fcfb0059e880300800dd3003a38801408a71cd00002080ba0801bf7073c2480180800cb50188cc807685e210003208064c90002e4814a08139b5002828823808000df0340c882e40287e0000608200b1000074806c365084003a082e8f7000ac8802c1a5df0000a0800dc70040a48132083596f00052880480801d7d02ff2880440844e7f0000a08022080909b011e5c8008024b9c001e11903000120c4b1c00cc676694009c08014b70588f480fc2e43e4000a08074e7004770802a64640400180800fb5001e24807a080038b0aebc8805205e11c01d4625fd401b808001a5029be484c2812d28002403d690004e1f7dec00e2080013908003b30339310038080743f001d80800a08078830049a48024080005337dafcc0209ed1f4000a081fbfb0000908012,
  0x2f2be400421edcc800c608003d100621c803808000ef08003a106e33d000626359000dc0801afb19aa78801e08004930e883c802a73882800142b63c00024080ee800540801fb500b870806c11d668002808003cb01114880540803a15000d8081164e329c02fedb29b800600808a5f00e868800e08143c3000464802208003a15b02788012080001d0a2bac800c08004eb55c1048002080707500dd9880a608676550000b4802c0802cef00605c80d204f45002f214c604023c08002a12d26d48058257a0c0002085a17f0000a080947bf37800060814ecf001b0c800e061bd00018027f20001c31e7c8003632b1dc002c0805a290012c480220800d690209a08026080267b001acc817e08036530024a8807a219a0400760800125013b48822e51eab400321547a8001e080030100bedc8084148294021c163ed40322927a08005a190d940030,
  0x80003d08001cf0eb9390002263b04007e0800a57002c4880700807663000ac8801e0800d8d02eaf4800e0ff610000a08002c515b64c803c0b7b7c00120753600078080043f01a5b084f408003a106213880b80dcc980038080009d0246f8805a080019913649c80940802327026e74805a0244680140080037701887880708d7bd8000e0804a0f0011fc80220801f4b00274880f208000b3080028d09833d00ca080a5a3000a2080500803533050c00800c080b1dd000268807cac3cb0000c712b18000208003010059fc802a0c5680006a08000830b546480da3744f800d22c49ec00ca080035f01a040821e0a352c006a080110b027450813a080029300b3cc8136060ab0000c838338006c08b47e70000608006095314900000c8002434f900028052f80000e0803775001ffc8042080026508004c70173e100e404c8b8019e08005650292f481ba08000e3045ac8800e0805c0500029c805a11c698002e,
  0x80085f018278810c0800f4300c3f0811a08010f110ec3c803e08031610010c080cc082b247000ce8802808007c3c05ce8816a08083b10036ec80400800bfb0441cc80080804b0d0004e4802403e0b400600801a3f100fdc802208193450001088014082097b00010080160831b2b0006cc803e273428015a080319f00654c81800848007000174816a12707000820807bfd009a44806c08009551447748042080031300ad10802008002ef0081b080360807357005534802e08006bb006978803e1cf99c0016080142105c4c0802c08000890afad8802a2614ac0078080058f157bec80a817eab4009a080beb50056a08152080e6c500358480a20a338370000088034192cf0033e083b8570000bc801808005290fee3c8022065760003c2f3ec80098080091d3d958880224bc2f4005a4d61c000665c7ccc006c0fe604001a0c4cd800820925d400362f1348000615450c01200800dc900108c8012,
  0x33e458007e6534d400360804a1d023f20805a080114504075c8040538d1c000e11d770000c080107304a468801c03ca800032080008b08000f1032595000a7394880006d0044c001404b5fc000c08207ef000244803a130548009808000b50a93a8800c07540000600861c2100004080cc08005b3112a6880820801f3900474c81ac080898100959c844aa59578018c396ce0005a080081500473c808208002ab00a0088024080007f0286e080980805f270069d0802ebfecd400500e71cc001008129dd00017480aa080341b03a4008040081d891000a8080180802a01003810801e08021af01bdbc80120804c55030ed080b4081ee170016f88044598f000022be824c0084048e4c00420c6750001403801800ae0804b59002bcc803a08003fd0062b880200a7b71d000008804c037e60009609d29c01da084180015204244c00e20addd80248,
  0xebe1c004e080b501004a90800a08058550006248006070b30002a08ad89d0000b4800208032ed00c358800c0803e05043720801220f734006609c5c850000108012639af4000a08007130064f8801408137c30016f080060822b8f00068c80c403a56c006208092d700a38880f6080193100103c819e080385f0278f0804c08023350222d88032080048b6f5aec80340801583110904805008d96e500001480721681a8000a080010d080070901c04500ce08010210141b8814a0818b4d0002bc80581000061067d64800c93966c00362d3c3000060cba0c002007e0dc00c68261080012150b14005e080fd8500022880140c9a10002a08010e70a916c80220802753028f3880783a80a8002c080148d08401081f00803a0300579080ba038c7c0648241e3c003c080011551c84c800c2a971400262924f0003a032f64004a11efd800300b5e68007648fe04004a,
  0x8058d50016b880162e3fec00c6080008b08000df372d8140d40802fc304f808838408006470e1550819e0800bdd018ff480100804771027e34805a6c0840000e08071ad0020fc800a080954b000750804e030684000608d58a50000188020080e90b000a78802830f6d8002a05ebcc004803a704004e0803e770606d88006158ba4003c02175c001426ad2400042854bc005a0800509a0a670800c055ba8002608053ab00d79c80529d9218000608000fb2221bc8054080080500561c80620800e7d0206f0801c9e5278003c080024b08002e703ffc10012080175d00609c8036080007105ed108044241fa800643c636003002834a0000e0800925010274801c086cb630001a480480ad1fc00480801bd10031d4802608008db001960802a02f5dc000a080138720566880080891de10000b8800a35862c003e1cfad800280800ffb0162a880a484b3000250080015b00a320840a,
  0xace6c00012080360701eec4805a08000b30800257086cb9001408001010b5f40801c1757b80098080337f090da8800408002a10105f0806008182b10008708018080044301bde08078080101f04d61080b426c3580056080078b00588481480fc024001e08001eb01e1b0807a2c10dc01bc6b31640102040d60002e23250c00b05c2e0400b808008235ee324803c080045d05a39c82be08034af06180080440aa317900000880160819871001eb4807aa07078006008069e3006898802808059db00211880022591bc006c080035508006df0059cd013008024850817bc801208001a5042a68800c059070001a0800581002914807e0e2820000a08001eb15edcc83a80818ed70003fc80a40267ac0010045aec0020059914005a0810999002660806408028bb000738802002066800406d6cc8002a0800dc709f27c806208030ef00a84081a408013d90167c881741e965000580802d6102c8e08014,
  0x8009f700cfa8803e5f03e40016043380008608007610146ec80fa08014cb00468080740800e950014f8808208b0eab000024840a08216b3000080800c0e97c80016080037104569c80240206f400024330f0003c13c018000402e830001408014e703d14880120802e1f009b9c8012080001f080038b08e301003c03b3f8007c08053ff002730801208344830004d480f80800a6f020ef480160800649006e1080140870f87000058803c080154316709081b609e54f500001481fc415eb4002a08008f90037c8809e70e4c400181d413c0046100006506cf0080f808201ad0016d0844a0916137000044804006e934003064bfcc00180283140090080232f007a34802a089efd7000078806c02916000020801e0b144ac4805a05ba18005405cd4000ae044b9400d208013eb0031c080f0080017f08003e501a4e1028e080b9a10050e4804255f5400022028074001208142630034f8800c,
  0x9481400de11f3f000480f8380001e080b2ff00950c809408000e3387d2c800808007130089748016080026900aaa080266fb1f400040800c9501b80480c002bd64005a03d8480060080022d0109c8802a190a94005a0801f850017d08024080640100424880200801c2d0b7638801e094174005208004cd0215288042080049d0b4b1c80686a3a840034d2987c00da0855d4b00005880944a9bb0007204c884025e08015c1040dd0860e0825063000dfc801608009851daac8801a08004a901c8748040080026900ba2480260807861008b8880185e056800400206280024088bf000360800223080026506297d000208003050db4c080120800241031814804208001250302a88022080006106338480ce2785e8001c0801e2b07ae80803c02fb68001a09af7c00220800de5001350809c0805dfd01750880321865fc028c30eae4000e385240001e0800db70856cc802e,
  0x8010b1082ef88004c6c18000f60804a1d001764801a5c00e0004c080077906ec58803c08003cb41ac30806202fb94006a026448017601caec003c08337330000c48004080036d00adc4801e0800b89011310804202ed040090081f9b1000dbc800c6db4d4000815bd44003a0800dff0013b080360806e03001974804a0801d870010f0800a080dc990001bc8138080010108001f714850d01a6080051736c100802416506800be1a058c00d22c61780098215d68022eaca26c002a4ea40800041812f0007e3e8cbc003008006d31906ec811a080000b0800139169c2100aa01f3c4000a1e3228002c231260003a0800851046c8c801e08003a105d81080d808001c14518008092057eb4002e0800095906780800804b2b0004604bb1c001a2c01b0000662ba74007c080383505091c803227c908033c08f5eeb000010816e080b3e30002148294,
  0x86ad23000098801210000472b474c800441654400c213eed8004808174fb001928802a29dc740010080990d000d14802a84d500004e03b3c4000e0802c9f07ea58803c0801ead0011f080060f6d0c00160800eef0010688026080716900372480acb6c844009807cc240066080f60b000e1880363a084c00b40229e402d0bcd4c4014203de0000a4645808003a0312fc003c24fd140006081df99000240808c080019908001fd0a45b902700801e2f00275882220f581c002e08005cf005e68806806f9f8000c9c07c0000408008c30195d880062416d4003e02d830000a061c44001e08000a732d960801202b76400440815e400281724f4004808002230ccd44801208030fd02dab0801a08a59b900004480960801549056fb081c00904b000120805615003ad480148ab7f40480080022d17810c806c08717a30000648012,
  0x800139052028800404e5400002074fcc008aba2fd8003c080013d69c9b0803c08253790000b8800a080044f241a4c802c0800eb74acccc801201f568008431ed6000300800f25030d40801e08669610000dc80781c97ec003001ee2c000602a2f8001008006b914c058818eb0e7cc03c009520b700001c809c0804f2d00c0048024086e4a900017c801803d46c009608008e925e6b080285d894000801cd0c0001e08004d5009ea4801005376c008404ae5c0008094e0cf00003480221b3d08004e1c1c04002a08030370006d8805c0341e0001e0ad66c00460800a93174d688008030d88003a08001b707fecc8078080022d6e922c80140809fc10010cc8220022d4c01b6080116f4c72b0813e08003d714256c80aa08003fb2aa580801e080004910340c818a080174105b050824008005a7005730802c08005ad0076788040080e34d0001f8804808000590700f88020,
  0x88b9e10000848108345ec4000808018c11bd67c80780800dab1a6594815c38806c017e080138b07d0a080323b6924002808171310008ac800c080c25d0003b481aa080006d044100802008011ef00514080220800b890d47848030080d43b00020480060800c310017d0802c08032e9053998807606adc4007a72cd480066080026901dc44807608002ab00fa20823007aa4000120829bc900071c800c080a2d70009ac80240a3c0c002e080082302796080120800c2529a7bc8048082771b00018c804205188800080805cf9000ef880660816a9f0000dc80f41e2ba404aa0800c5b008a9080fc1b47e800d2090da8500003c80f203f170004e0800bcb03e47c801814aa2400120b52a0000a01cdac000c14f16c001a080001d08001d30a0b41001808166a50028d0802401f1a8003001e8a8006a0431f4000e1b7748004208218e30004ac802e0f08e800543940b00014,
  0x8002f537e6f080e008062e9000dd08010080011900d89080c2048ebc0036080458f032740801608004cf0109148018080179f0748bc80120804e0b003e40802a0815a55001b9c804208008530286688138081fd5f0001988008080214900caa8804615a824007208001df008928807e03951c01220278a8003001d398006a0213b400560506180064dbebb000d40804a2300446880420c904c009a0802cff007dd0801a08002819bc59c8040080e3d10002348050b0608401b008008ad002f54806008005a74d9b948160049efc00da6bb3b80166086be510000548164073cdc0100092c28700003c8020209ffc002e08002cf3f8988800e080475102cf3c804608013af1579b08002033de4001c080187d0120548014084b72d00007480769d20600002080194900214c802a020b180046a628340060201ffc00960e12d00048080015b0126c0816801bbd00006,
  0x11e84c00720804729027328800a082888b00009c80807af2dc00280804b130155c4801e080443b049e48802408000c541a1b0802a080009d080011b0267b5002008905c03b224d69803c008019ab198ee8800e08079930198c48048842b0c000a080147500667880247b0b10003208001c91683d48046080a32b00096080020804ed1015dac803c08340b500081480166a1e38001408001bb00bff08040133fb00002087383500008c80349c786c01d608006fd0097a880fa0e0d84008003172c0064080064100387c808c047fa4009a08a5e27000030809208009e301d3e481ec031d3c02e208645a1000050801e080ced7000ab480160800061080038b1048f9009205eda4002e080004f080015d0baeb9003c080051508bad080300800449183ff08020080071f31d0508010678db000a430ff58023a08314d1000254802208008bd01af7080180800955a30da080120800083377c4c803c3378cc005453df6c0006,
  0x27446c000c2bb34c00522d0af800060807ba100182480cc100006d77166c801a080019100bef080a008050c90002d08002330a1c002e1c3650002c0f2ae800484e852800c633d4e4006a0800e0930fa68807a1714ac00520e01900080080b2490016d08214080103f0fa9c880080d8158012605d38c015003370c018a04da1800420805803004ca4803e044e28004e036e840040087745b000114802408003375ff85c802a0c1440007e08004b10179ac80140eb844000408018df08d0e480aa8081c001fe0828ced00016480ca0812a4f0001b08018ce5c8000060b382c02fc1286b401502d4a3c006a0cad28000e080d55f00032c801008000ef042c848008086fbef00002c80104b7b54006e0800059049540804c080006b134ef880120801ab11a3e148054080045d05affc810a1e74380130126f780026,
  0x8061ff001318800a08038e101680c80368a0108001204eda4001408639970000dc800a08001371af1a8809e5f34ac00360857c7d000130815a2c2d7c0054047b7401d4af1694003e02437000703045f0002c03b28800421152ac001c119dfc0026340d50003008003012528f080de0c772c003408000892d47dc8050100002f5b5c8c801e0801c33001c1080a095f8500032080c4730003f483a2080d5b90058a881ba0863b5300002480321f5190000408000650800239059599003209253c002e0800059080418802c03bb70000c0881f590001188034704c100084080058f004548804a080028d0bcbfc80044a53d400b008cc54000c02b28c0112080215f036f9081f2099a6b100000c805c19dbe400580800e95221ff482e208008ef0256208314022e680018879d88004e080058f012764802208001391d18b8803c08001510da0108056,
  0x81241c000c051c74009c08071050007e480900802443000ca481c0080031d6d389c803808638a1000074823e1f16d0003232afec02ce032910014c0872587000038803408014b709e190801e08005e7014844807e1f1d78004a4ddd9c00b4082bf6d0000c4803a083fb99000048802622a09c008408254f500110c8030a6500400047cd514000608002390122a08012083716500054c807e0809b9300084080300280e0006693f92400360804d8303cd688024080096b02e320803c0805e57001218802408000d30d4ee08054081afe3000ee880721d490c002c5a1334003408002e726544c803208002dd081cb0801e02599c00240800ae52f72a480ca0802f4b0358388074080ab07000c5080be0803d6f00de3c84ac5dda6c00d60800d03028ef08048080020b080033d012661000817e3700004080026900e7a8801a14edec007208063c50005b0806603f9a4001e08178030004488018,
  0x806a9100662c8006068908004c080004708000831b048100e0080199900dcc080722861fc006c08248e30004c4805e080c06500220881fa9bc5940070100002b14d114808a03b6a000120750b4003603177000022c447c00ba080067fd33df8802a12380c00a6c214c8005a0826de900006c801e09a5dcf000018801e08000bf02b6a4802a08124bd000348804a0f3ddc01140800fa35a06f482fa080e83d00111881023ee78400227b5dc000363505ec00487b2f64006e0800bb7005618800a021a5c000e08381790000588028571e18004a68828c0064080f5f90009fc80863ee58002dc08046250018b8807603624c003c8c307c007a01cc9000b203bc4c0012080c97d006798800c0807d090008d0800c744228003808969530000c8809a081f6ff00009c801808004070283a4800c392b14001808006850048b480b40801aa7000e7c8044,
  0xc1b10401da08079b70035d880226e435400560812ac1001558800a5c18c4000e080da7d005978803a0800095080015b1d93f500360800af100d2a880920c76b4000c08017951281ec808e0800e57659430807e63485400ae0806d3f000588802c08031730010a0802e0801cb700144c80068ef968001e11655c003608004ff17745080800508300078299c600052081889f0007d481b208004cd00ba388394080949f00057080c608068d10176f481c2062460017a080068304af4c804a0e4748004e1fbefc001e08013491ca2c0802a1eb3cc0058080094900180c800809a1b400cc2f42a40006266fd80004080038fb7c480800e806edc0036080263f00096880280c0b8800a23453fc02d6080025100c73881fe0800d0f0023dc808c08001eb00b02c80540801a1701ff9c80180800c774207c4800c08002d70525bc800c080011500cf74802a09f7563000008800406c540000e,
  0x81316f000438800c081f81900033080261f0c84000a953c10001808094b5000300805408013f302b6088002039634002a080071f254c00806601b41c000a08003372005e0801408003d708006490041a9008a0802d3b024cbc800c084f89500011c80360f81e0000c04a3f800460804db100b1e480140807af900035c804808032c902dcc485c80d57bc03d4b787ec0012080035f00d958801808009070024988064132e7000082610200006718a4400400800097504954805c0800d3d004f1c800a073bd8000e04a804006608016b50111208034080bce10027a8800c080003b056760801a0fa744001c3588fc0068080010f0ddd6480060837991000098801608198d30015cc800e06b950005e08005ab00342c80540aac4c007e0c1050000601bf0c008608001fd01c268800c37b040004e032f84000608019b5166a6880be3a100402543130e402ac,
  0x8003b9003d5c80c60802acd002100800208037df00059c802426f7dc003a080062f18cb40806608972400027b7f300006042184001eb4fcc801bc080094dc262f080e80807b8b0011a082480800cc700b21080960e8d540432060ac0003006ad60001c024e5800140801f0f107500800a08045ad000444803c08000832d9ec4800208bd81d000050801808e9c0000a0802ddf01d85c802401d934004e7008180084080002f0db2408084080022d015d988030d30f68002c080092301d980804c0803bc3000bb88048080034708005d5006d9900120800a990497dc8018180dec003808002650a576c80346227c401fa0800df30076b880060800fa1303f748024080097701f8ec800409c86af00000c804a0800eed003f0880526647ac064808001a543098c8188080187d001694804eb226c8000608073f3006634802802c5bc003c080768b004764800e08005290080c880d83570f80010,
  0x80136d0c576880c00802d490094b88010081092b000618800c9e1870008008032b700109080ae030d9c039c18a3f40196080755f016c50819808ea9fd000060800c08001df03f798800808096cb000178803a512a84002c270b540004134cf4003e30707800ae0a061c004e250ff0003a23652c001408092990001cc803417829c001e080021d08002cf0480f100441cf778004e0800907076abc804208100790000f8802eac8c6c0084080035b08003a101f92d002a0800859002bb08008043b80016608006171e93e487760839dd30002a8800405ae4001020801faf0009cc802608181030005f0801c0803ee1028ab8801801c39800aa0800f6b1cf58c800a083ac67000060801208143d70001a4800e08004d52cb5e0809a080187f190f2c8006080496d0035a080141378e8003c080025955b080804208030a9024a5480160c4710000c084b673000408800e1367740018080045d02fdf48070,
  0xfa168002a082e77100004c805a209da0002a0bcdd40006080013709de4080120564ec005e0800089080032b0f19e100a20a278c00860801669031bb080c008002ab008570801e258a64003c080025100d994804618b7300014238318002202d48c002603c638002803898800da027c7c001208082f10002f0811808380990000c0803c03a9c8000208107ab000334800405e944000e5c55a0000a080011902d75c807e094f31d000030801818852000ec102b18006c08020ed018f5082680802141002be0832c080007102bd68813e08ae11500004c80de22c4f0001c0801c811309f8804808cf80b0000788018080d1d7000318802484db90000c08007db15fd088014080c59b0074b0802a02d1b40046089d1ff0000908090080b40b0003f080de1bb3f400cc0ab8640006100001758b6f0800e03df34003c027eb4005e080297505b020802c,
  0xe52d0001808005bf116e6080420e055400e208011830b608880383a6498009a0497f4001408000a3080010f0303ad005403565c0016080033d005c58803e0803ebf000994812c0800cc7004064826806cc540114da063400360825e41000240802cb3f6d800300802807000b68803a08042c500144c801408c217900005c8006080079f002660804c0803acd003f4880ae0800bf500306c84e2042a48002e080161b003174804808134470016d48008082c039000064802a0800a7b01c168800c0ad7400088080008308000c105aa51008a08002a5007af4805c0810fb500116c807008774f1000084801a019cf0000c080155f019f788058080217d007638800c18beb000080802aeb051be08084085f3d1000028807601fadc00020800d0f33f068803008000f114e9d880e808001390245b883a2080019108002e300d23d024c5ae73c017607b59000480ac460000408cef800424543ec00260226580030,
  0x23d5f401042f9bcc00a60800b29003120803210256c008e23a1e000bc1e4d6800240800e3b020360801008012292f5800800c28af58001a086944500022c808282d4f002a808051970147a0802a51424400160dde20001e080cc23001584803808010c106a62480185e3d0c002a0a423dd0000108058223b00003001cf20002c175e28000608008f900274c819034989c016809beec0306080127d0024c0807e030b4c00c808006a300283c802208014e3000c90804a037c9c00704c5234005008009490541b480ae056c000028097d70000e05c7bc000416a19c001402017400060800b230017c880180f257800de0618ec004c08d94e300003c800e08026ad00ad38803a0801381055b0c8024080ba79001a1c800e081952b0001a0800cb32e38004c08009772b40d08338085770f0001c0800608027170b24448012,
  0xbd480800400805e85000678802a081dfcb0003fc80480ab66db00000c805a01fb9000480800be9013f20803008002bd01050080206ac7c0058608142a900048c8056b97c58000a08d1c8d00005480060800859044a48801408007f707ea40803608004451e2974803c28e65c002853f40c007e080feb30000f0805a0800d034fac7c80980fd4cc024a08001610d8d9880b41870500098028280004e3dddf4001e037768000a0825a0f000e04802a080059500d5c0800808009eb0084b0805413aca800c60800aab0088cc80400829d8b000c0c8060111354005ac6abd800720803e0f002ebc8006080025900b0b88026080015b01368480180e23cc004808078bf007d5c802e080136d02eb3080200820593001070802a0801a6b096d3c80240800c2539ad14802a080024b05eb80808a20489c00289ea80400021edac8003c08005d51dc06080126fa07c0046080015101e2d0849e,
  0x8003cb045a18800608003b3080047f00da5d00962b4ad00018080387d03c5608036080a03300ca9c801892e6b4001c0800e7d1d469c801809ddf4006c181554001e080003508b2a88048618d08001e0801d690a5dec801e080150b0bb8c0803c08033d30004688068024f88002e27cf840008038dac002a1a16380054a22d7001960800883001e8480bc369a6c003c080a1ab009c7480420972d005fa080ce8f00089c80245459740072052a5000220800281011cdc800c07e6b400960840ab9000108805468ee60012639c9240014081a029000d4c8010ace1d4000630a38000740806fd70011f8803c0800115080018501b9e1005808005c90905d08212081d5870005fc8016d67d60005a081e137000474801e080020b01ae50800eae8a8c0010082a4a3000ce480620806f0d000fb0802848192000380804177003970803608009050071248078046fc40006,
  0x811a73004674804a5f7250002e080102b099504801e1582f80006077d840050083db2500013480b43c572c009a0803c1f002430819a0800d010043dc844e449d00004e08005810311f480ba5c05b0013a0af8140112405eb8014c087479100004080425dfc14003408003b300852c803808002a165a56c804c080895700081c80180801b7f0226ec800208016f90a3318800c371c800030104d20000a6c82d40048023e1400020824f65000248802e02cb8c000208008f50abae8802478ad500066080194500c2ec80181b842c00fa08007b50232e082045f5b180044060fd006884bb040000c0800335147e888014080036dbcfb00809c08006cd04aca8807808010f32c7a88807c2cc520001a080247d032704804608005fb007860800e080468b00ddbc803408017e9016c44801e08001a301abe08036220ddc000e02dfb800160ac95c0032,
  0x8295b70001b480641580ac0030080015b080075700cc9d002608000890dc600800421ded800500801df901b65880ac0800d0306a8008012080008905a4bc801a08001a500a41880240800cf10015a080d8074090002a081a863000634801e5aa5e00060074da001720801511000d8c817c4c97ec016c08331c002608014330dbce08046252ccc002a08002dd02778080025ea1ec00300926bc5000034801e08000a30e012080066ad1940048080dfa300044c802a0c79100016954ef400060a2dc80050dc0118011a090d8401ba079e9001442ae508023453b080005c08874690000b8801e08028bb000b0c802e0842a850000f08072066f5400a468ac4401ba06b850012c0807f6d001518804a0e2fb40006b0c7c80004a4f4f0001e30972c001e0251b8009e2c80f400120800e2f002cd8803608257c0004,
  0x28ea0024c08000a3080013902e2f901e6088c88700013480600804e9b0025cc8024080178d0be30c803c08d5f29000014806408fbf7100003c800c036a14004202b42800420ce3940116080058f1f01c8801008004e165a228806e080005304a06c80a608011a1001f2080245698980012080374907824c805a0801e4f02988080561a6adc00dc1c07c4006c0800e17003c2480140834b5500065c82084a2aac0062a5011802324193ac012e085e4fb00003881f00807e550115f8802011b74800764d73e40026080aef50007f08004080101f1936f88012034f44003626110800860801ec708633c802a86a628002208458870000cc80ea08017090f9360800e02a7fc00480802d1d000a7c8042080170f01f27080360c6d4c001c08001c108002bd012835003008013df022e0c81d65f0b400064080d415000708827005431800c20802be709532c822008043c7004224822401de0c000c,
  0x82640500052480900800f4d00110c817808005e700a14c806c1dd4140078095814000607ad180002080018d01930c801e08026350196188034080227f006960804e080a729003d2c804a242f90009a0831f4f00027c806602f2b001c4080031d878008830c081f12700031081e06ba410017201fc14000208014cb0022b88036080010113e07c801e08004d500d64080280800fd1007470803c08306cd000888804808061c9003318803621785400180800fa1013a648038081082300064480460878d000146b19c8006a08000df037884801808001cf007ac4800608002414c08d8800208009f7c3ce3c810e09fb980052be00a4001808001a308001df07c1050038449e840004b50d64003812a13c00b808011e70011dc81d6080085300476080acd9df2800120d7bbc00cc08007bb12567c8026080cca70017c0804e0801345051b548010493a34003c0800371043a048164ad1ed40072,
  0x8212f90000f48048081a61d001c3c80e208004451ddd5080660805a1301e72c80f0080275300e25c81ac0868c6900008c802258eac8000808000df040fb88070080f0d30001f88038036e48002a3e971c021005297c02da01d100002a08072070006b4818c09f2ac00c210000298fa0d0801e081626b00013c802407e1f4002e08000493beb30802c7fdd08000c0801d7d0094c0801e6a587400640801eef0d89b480020824b69000328801c494580005c080042509b998805208118bb003d8c804a080004308000df3e3a1101d208318dd000174800ea4de3000b4086ad1700005880fa0800d8702b0ec81c203d8f0003208c7ec057a080002b080028728d2c9000c0a7880006e0804729001ffc80060a6e31300000880040821d000081d768000643865f80002a103fc001c09432c0018080089b061c2c8056076ca000a20c2eb210000048058080014b08253c807ab0dfc80066,
  0x523e4003a0801ec1000f78805402ec80001ac635cc00280e5a4c008424c1d4000c08002ef14f64c8080031684003008000611deb4c83a60888ce100009080740438280004080002b08000530ce6410096080032b08005bf004af5003209c490002208000e30303848020082343700008c80581044fc001e0800a6f001d408068080022d0164b0804e0800e1d058ad4800402985c00560800b033633a080660bd854d00000480240800fa3002aa4801e0800d8d12587080040803e4101ba988002080298f000e44805e0863e800d4080045d0474a0815408000b503e148801454e5700028080014b01fa4080d401acd8005a7a2c3c059e08002ef08005b3004b79014407a820001e3f6b1c000e82a878009631bd54004808001fd0861dc8012186bf8000408000f15593e0804208041210009cc801808904510000cc806045afd4000608001af00b8e0805008004b10ba640801807d6b00036,
  0x677ac00180807d53004b8480380248140034080109d0215ac808604e14000040800c7306a998805408032cb007f5080260800c5b9b927c80300909fb100002c803c021ab40190080f599001014831a08009f5022a78811a080018d019cf48072080009505b70080103298e00018080043f007b30801a07b49c003c08c0dcf00001c8006080002b08000c50635d900cc081b4330000e08154075c78002408007eb00771080780cbe800014080005308000c12a68190022080092b007eb4800e0813bb3002428801612933c001e045510005a39f7ec016ac980c800ca080c7fd0004a48012080067902f7f08038080035501e92081e6080201d00089c81260802717001b38833008014b7009958802e5166fc00180802a2500d8e4809c064e240086297388003a081cba90005c480600815e2100015c80020801625000e6080280800a99a1eb9080024b9644013c23bb540234082178100087c806208007790097188066,
  0x8001fd03a140802c080040700d618803c0800ed1017870802802dea00042082b8b9000054801204bd380032080077901ffac804c0801915146dcc800c0806f0d001c5c80120802135000cc0802422441800060802c0f004e84805a27b1180030080094f01f0088024472950009208005ab00628483e2202c38005008003011632e88030080b2810013b8804c085cd1d000090801a08081a7003374806c08015d7001f34800a022c500012080040716dab4803c080156700111c800808039bf018a64809c0c0c55300000480400821f730002f48068082ba5d00089c81a2926e6801920800aa9027f848014080289704a4a4802e085501500009080200800125370550803a080661d00222c80020801147109f78801c08189a1000f60803e47c534005808061930186cc800e08080e70008f8803a083d331000384800c080025f08006d9006e95016e043410014c080132d0020a88028080050b514ed8802a0801633000f54807e02845800aa0c8fcc0028,
  0x105bf8000a08002e700902480320800a570060e08018080076d0044b0804c08007091bf82880360801b91133674806e1a2c10001c0707b8007e08400f300033c80d40800bb90515cc804808f940300002c80124e3b80034208664f300010c80d00a266b500000c80b03c8b6402bc763cbc002a4c59f00054080116f00bfe8803801fa18001203656c000c08047170132a4803a0805dc700088880600805d130017888060080001f561af8812c0801fd30c65708002080153701fc6c801c08007db0b787c8048082950100048c80e416adb4003e080108703fc80800a080760300fa2c803e08000c7080010f02c6b1005a3bd0740090080312701031c8006080f65b000a9084a409f9121000008801016fb18000c083f3470000f0806e0801ec5173c848016098d6bd00001880201b3c3801180e5ba80162080057700294c80861d520801b6085ebc0054080014b012ae4803a086c64f0000c08024080098504def8809c,
  0x114fc400226a9fb000200812839000c50802e080001f0887ac806c2542140006080438d00291080380800b2d07eb80806403ec8800962dd0d400140801279005bf4812c10d6b400be1745d002461da144003c080043f0c1f7480a2955e780024080000d492000804a08036b900130c80720259e802f2080f55100093c82c403b844002c04b6740012090b64f000020801054e280000e0365fc001e0801bbf014008802e1c0884001e080032925965080380801b47030e60800a0af20c002c0800ac100191c801609e778001e7417ec00a40800cf70233b480100466a4002c087354f0001348006c00f8003d808017e9010330806a1a250c00180800e95143634802c082883500007480de082bded000c0880d00fb2f8026c14cb4002022ca1bc00560c4850001008004550a7af0801e06c92400541927bc007a,
  0x802e07022af0800408053ab003798802a02c8d4006e084cbf70002d8800403bc100188438be00054080052f002d08800a0d92840006070e18008a02b79400e6190b38023a02699c00780a932402800834c2700006c818010c65c002a1b03c0001203e4fc004e0800059327300801e080025f03db6c8054087e1c00740be3ac007c0800fa309858c801a0bdbc8008237e894000e08024850071388036049754003608005f3073a90800c08011ef019558800a2adb9c006c03eb2c012008007372b302c83ae031590002a50da2c001a080903b00d8b880126acff400660a37c8002208000f1080024101542d004408006b9006e5c8012080652f003fe881740801d87008320810e3fcbe4016e080050309884880480806c350011a88066037f7c001008c0fd100009c800c080103d09207c80140c2204014a0800511003bd88012,
  0x80010f0800191012979005c020600003c080063d00c818800a08011a70166a4800e0800b4701c8f88072080246b0a43d4835e0907e8b00001880740804a41000af0802a57cdfc003a17d4c8006605fa6c004408008bf0d28d482920800dfd403d70800c08004d5019c0880200803a1f0010a88094080004305ebf08048080003d38958081c2080085362394c804408002ab007684800c08013ed001e4c802a08004ff131a988004080006b036900801e0d149c001a08025cf0664f08042080070902a7c480a008115e700012c80c8080107300206c803c0358f400040804ab1001cec800808214870000bc8118088c740156084de8d00003080f0056d300006080034715a554805a0802429005190803e0806647000a24819286923002980ad22001b8080222b016f90808430d38801ea08002830639848014174e2c000c080d7150012ec8010080024b04b51c801a0800cfb6dbe8080728466340034080013300bd24803608c50d7000048802c,
  0x3efa440004080032b5cd27c80a4bcbd3c005a0b51c00004080143b109188800802429800480d0a08004e08155570003ac805808433bd00005483e008003b9c0f2ec80ca3356880110080e1d100641880040504f000561b1904002e08041bd007698800e080110b0036a4806a080060d0172c882580cb0e8000c08cdab3000030800202ebec001e08eb47b00007080062702cc018408003fd011f04801808017f30796ec80022655c8006c08006111c0d30801e082c999000a0c804608027ef000af8801a40579c0066ad35b800a8108f28008e18db0c04620800089044a18813e080018d6bac2480aa080037301ca98803a0801181003c5480060845e800a80815c190005b88002087d31d00002c81361000115039f4880900809d97001ea880fe0802b4b00a4bc80060804513007280801e05e1fc00466b8518000e0801345074f84809c241bbc00822dfea00054,
  0x621a0001008007cd03a8c0802c1ca70800300803d73033ab8802a080023b07e53c8012080358d0151d081cc080030103d518803c0803703008700819805133000e0028f900030062b100072034e74001e026230000a080db230005f480e6080031d0800373009731000a080268300270c800e01bc8000660807c67000794817408e65401ea880b78007e081758d000a44800e90c1a0003a05c97c00187cb66c000e0803d6f00b4e0805a0b33740010080599900069c8014080098f001e9480cc0802c590871dc80180804133000e8c8066204b9000f44afb98027203830c005a036e9000a0081e76f0002108042080006b080010d577c2d00f818b51c008e0800161012fc0816a080243d0746b481660fcc60006c08006bb07018880420809ef500ebbc81a40809caf003504804a44d9580066059ac40064080029300f4ec8026080058f1e9e18801808240a1000068808a,
  0x1125d00010157c50002608007c3003c04803410abbc002a197b380296082d7c70002d482680805a2f00030c80440802c9f03ec2c804641c95800020a31740018080819d0001b4804c135f24000cabac74002ad15e6001f8080056505d330816e0950e1100000c808030a9cc005208000c5124410801808001752933408018239310003e08006fd009094801c080c43300123c80380800c0b009a84801608007b5d81440801e22b65400901e8d0c0074080404300e4ac804e09f86000ba0800175014044804e080ffa9000250805a080335f0014d4800608df57d00001080a00382b00188080004708002e70cddc102ce0800eb7242f1c803608000b308001a307a809002408afcdb000090801409935800722183d4007608003a100c0a880546c94b001fe0eca0c01d004666400a015e46c001491ba6c0018087fa6900001c800601ee5000040896b80014,
  0x80018d15c4508032103834023e080bc1d000e70822211d53400ba08003b9025bd880082e8ba8001e080152511c504800a080011b054c48803e103fb401fc082268100042c823c025c6c011e08000e301ae50805008008294100f08076080aaef004e9c804a4343f000160cb7cc00860803c5300eb488034080008b080017f4cb99100ea082a3400185f4b34001a5d50d8003a07961400840800409005a24801a201638001e08000bf8f8f7c806602c9e000780817a37001a30803c0801c2b001a08803c0217400078046a30010c0802b8d048cd8808c05dca0021408009eb0cc61880e6080486b00078480fa080819b0022f881ac979be00030887180029497814800420806bef0080248010d2a2e400540801c4516b9cc8050080bcab0063a4800408089b90022a480360801885009ac880080801697004bc8804605d1ec0048080183700258c80240f46a4001a,
  0x6ab27400180509e40060080096b009e0c8052022b48000c0dc680013a080008b035ac48064143874006062aa2c001e46630800180a1a480050080009708002930329490048080017f01af6880280413e8000808005ab1fb4d88006080052f0041548024154d0c004804a79400a20801f7b0e126080a80c9c5001a202f4cc06c008013f30011c480d8690ffc00260800709004870804c2ec758001a08048590007ac804e01d54800300800fd9000ed88004080002f0dfc808006483474002608009ad100078801008006071ced98803808017c9000b18801e080314500565480cc048664000a080824f0021f080380800ae70436c080340f7518007808002ab08003cb009109009c3603f00032084446b00004c802e080006708000c102fa91001a08016450a5e7480520317e8003c08002e70325e0808008009a9074860801249117400060fe77000060806443000e9c803a,
  0x3ab324003006bdb4006c0801345001134800c0800049080016770119d003e0800f6744df38800a082a3c10001d4815c041ba4001408000c101776480ee04f4580014092a1c500002080b8052ef000260804c7f000d8480c008001c9226bc483460805293000528800e08001cd03053c800a080152b323748806c028dd00074021a58002808306730002e88038080091d0045e8801e019cac0006020c6001fe060a7c00fa2eac700246080051b00bf1c814c08024b50245fc803608019152194a0802a2799bc00047c9a64006e08040b7000a48806408005db0c91208036080357b00063c801a0b5880000411f958000e071924005808805a30000b4809808085e1001b348412aa5188009c53142000200800a310c12e0808a08000d36c8a2c8076080017f080019100936100863e6d8c002803df74004e35ea580044080e7df0002608006080397900109480ba0fc620005a,
  0x8084af000ddc800c098f3650000148046080045ddbc18080481ec690003c88a6e8002a080059f332c7c802c0800e4b2d250c8006040b4000280862ff90000908090080010d0800167098f7100e0a62cb0000c081228f00159880760825c6d00020480fca5ca5c00ea0803fdd00e04082000c79c000286cbd300014046b680084080103d0220c0806a0d3efc012e28000055c653080f01337b0037e0e917c00120800dc7010d30801cabc9a8003c05fbe0004a03505400464da84000a40812c25003268803408005b30adbb0802a08195010005ac803201d3c800100800f590036a8801a083a44100004c802e354eb8002a073cec00560801b230b8e3881c80815a0d0000e8827608001a300ac84807e08370090007308058a31400000c0821e45000078801e080083f5044d480120801a8902bb7880f643aebc008608002810f4bb0809008001670c1c1081d8170f40004e,
  0x800da3001188801a080c15b00122c800c08d19810000648040080006b08002bd0cc8c50008b1c014006c0813823003854805a08000bf067fc080580801c2b110e50805a35f36400b67cafb00174080130d003488809408002e3006720800e08033d308764c801c080343701668c80a208008f504cb48803c08008a50790b08018087e9bb00006080380a23d00028080004708000c153f6a100ba8d41040036080181d003600804a0800251043c7c802e3096300042818cc4023c07ee54008430052c000a083fe8d000048800e0baebc01140ba5c0100000483ba0efa4002282ec7f00028283020000e0c1484007c044acc00020803c710016a8803a02b134001849e8c4009697c5a800060808ba30072e480060800b51003ae0806c0859fd10001c8802a06fcb40006080008308001850ef8090090085a6c500004880620806b27019804802a02be5001ae03ef340036080446f0091988122,
  0x80006508000712015e90012358584000c08005150a2b348002c99dd8003a0803b5300c594800208016f7041c20806c088230d000118801e08e1eb90000148064080011b080013d06c1ed00c6b85918003208031ed00c37480c45ce974005408066b500039c802c08015cd00178c80a854e94400d67b663001080cc78000242041380488081f4710007d8802e3f3234003008405ad000084801a6bb5b800062a817c004004640400560802e03005000803c0800059055d488058080121f009798812602856c003809467e500001c80468f4b10004a0805f11005a5c800608000d3093d3080c0080017f0de8f0800c080438d02fb7880700801df90060d8803808071fb000fc8804601d8440030080061785fadc8032bfc7e8001002fe3800120800eed00c21c809e1bde88003c41e4c001d408014e309ffe88360284d980076080089b5332d48002081462900233880701b55980030,
  0x34c86c00300805a3b009bc4832a08015c10028b0818c080366d0163f8802c170ea0002a0802beb0018c480463a0200000e08020e7000854801c08026b300aa3481640c0bcc031808051f702939c8120080181d00d13c804208001c900ef30800a02400c00240802921015a2c800e04ed88001c0813c2100054080443f603800540402b0007601a1fc00145878cc007606eaf0000250569c004e080eef1000410801c080397900af08805401cb90003008985000c6025914005a0a1bb0002a08001e705319c8008080a21300275c80be07b4b000d80813df9000a2080060800bcb0039e4875208004cd085910807e0800da30aa8ac801802504c001c08036bb0009cc801a40943800540865b6d0000b0803406d398001808005cf005718802a06d61400260800ab5945ec880be08000b3017c4c80e0024d34003008002e30f63c4800408030df062574807e,
  0x51e8c01a408063eb0076fc8076080085107d71880962b332c0126080158300bf70804e747e94000e08004430038d8800408036d10016b08050023170000605335c003608005d5026c38805e0ed05400660537900018080490d03aaa0800c77986800440800f5b0016008016080f21b000294805c08728c00a65008b00086114a0c0042080008b0800805025cc100901607e0016e080227f001f1c833060e48c014e08013ed0021788042143c94000e08384a3000598802e08008e9da4bf48006080010f0111c0800e01ef1c009401a79c004408007c30a03fc83c0080043f21ada480180c3e2c003608000430957988046080e55700318c800208140570005c8800a0803b5f001914800c56790c000608d7fbd000030800c4bb658003e080048b00650c806a08037c9011448805404cc80006c080be8b0004388020d92028000c08006cd005590806a0800683002d3c803c,
  0x8001c95fefb0800808034c900ec208034151b48001209645c00024e40d0000c02fa98000a08003b901d6f4801a086a48f0001f0800c0810b5b00093880340879b7d000090808032d9d0006c0b482ef000008803408001df0294f0804e08413b30000548002080186700aaf080280803637003480800e1e164c005e091848f000018808c4c369002d40800fef4b11b881ca0808ad7003fac820209ddd001d008000b508001670b6bd1010008003ad0141f0803608047cb025704800c080240b000834800e01d810006408000c70a3848802428b900002c08149e10003f8802246d8440002084709b0000a0800c332c08004204eacc001e62c4b8000c200000508000674340f1003682bb14004c0800d87006a2c8036080002f08000a71506010054a9561800603b64a80380080a2d700543880ea11f7bc0180029c540060080080f007e1c802808004cd0036e4804e0800aed02b5d88024c5f790007a,
  0x801949005b5c8044978434008a08001c902a430800c7cbde8004808438650001788028080819d0008b8808c080954b000ac080a0055200001e08018fd0084cc8098080199708bd9c807e086492b000028803408007453230d0803202a874010208789950000c880cc080037708003fb01805102380802c69010140801e080114702affc80246822cc001408008c3234b44809a0800eb7257d6080384f733001ba58de1400960eb5f0003e17b1fc001001d0f4001e08e9f83000048801e080011b011784807e0800293aebac0813a0804f85000f1c80ca080010d010608803c0e9340000808012df001ff080de08c5683000014803a080c547001500807adc1734003a0809f77003708800e2e13ec001608011ef000c90806e026e2400c465f96401220800101051b08802208002b308003df024cb500060801877103308802c08007b5007000803008062950007a0813c08011f500e3b881320800107012d74867a080e16d00323080d0,
  0x738e400ea080103f0feaf08038088d19300002080340802c8100ebc88102080541100531c80d802dccc0014b16fec0010080296900486c802a074208006c08017630141908162080006b0800a1f02325d0036029fa0000e03f95c001208003b90d552080a2019a44002a080284900360880060bcee400960403d0008a25045c05be08001d34fa540800c297728000408002a513ba2080720802b4b0005ac801e0801073041d00803e0abbe4000c0816ac30001c4801e080b435004850803c08014b7000c38802808000611cb018804408186d90000a0804808005d500c550802808006850800737003001002008006c5007840806408004a30cfd688096036b1c00129e3c28006c01ec300066c3a43402360807e73001f2882aa080017506005482fc4658ec01a8080496900d1f480240800841007e6c8006080135700c468801e080526d00459c803e56447000160834f2d00042c803008390d3000084803c,
  0x26ff400060801297002bb0803c2b786800200800a8505b5b88058099918005a0490ec005625be480018080fee90010d8807008083b1005208804a01e7ac009457e93400f0038bec00c8080064900438480be025dd00032080004f04d104802a080077908e76880360807ba100037480220803299086c58803e080147500175486a20249680030080d58b001b088028995688002a080035901473c80c00817a4f0003b480080330ec0034075e3400185ecd04000c085e6c001e0870b8b0000788062080082100322c8024085d3c01f80806ae70012ec805a100004908fb28800a080138b00cbdc80020a94c0000a08015971a41a48084082260d0001148026093418003a056c1c009c08005fb37713c803c08012c100311480b001ff7c007c5b0224046a080076d09c1b8801214777c0034337c44001a08026290d23988072081980b001a6c8040,
  0x80038f4696508018081428b000540800e08592f10000c480060936b8002408018e5009fb08084073af8001c080066500b3108068cc3640014e08004557ff52481108b031c005e4b2a480086100774029a5b5f2800b4080290501402083c611ff4400169bd2e800062bc02c0020aef4ac00040801f0d08121c803608021490012a880141c87000090469ae000a6080006b199fbc80361a3ec800301c1f8800080807b2b0059f8800a080015d00a3ec8006046e4800060480e4003e0880300088081e559000c00805403f288000c08005d1003540803227b60c0046038bb000d8080210d0274208096080002908004a91ab135008008052eb0006448072080bcd10048b082a6240b44013e080263f0005f8831c08003130055b0819e0801ec5049434800c0800059161bec80323b9cc80046053e44000c0807b3b00036c8032213230000a,
  0x9ae24002a08018d90adf88801219b63c004e0803037018d08806e0800a6f02d10482b208042d3000758803a9dd904004808003a92eece48008db670400061427f800404d31a800380801229384718807c01c1a0002c0804bf70010d88184080121f00474082e224ad94010a086ab010000b88024080019905f6e0803615f604001e0803ec904b3c880640aad9000184ae80000fc08ada5b000078802c0828463000070802e0413ac002643f56800043000003554500802408034e100376880200806845001748801c0809ded004d408050317aa0004008007cd0103208032080110b0033bc80280800b470098348116164540004e6e3a44062e080074b2423b880da044f5400d82e22ec00420a08200036080029508003050183c5001e08001cd02e7f88022080c24b001f74804a148a6000a09b5020003c530e6800600bb038001808008f56748f880e4,
  0xc6bc14008a13b118009a1a202c00740921d750000148148038b8c014cdbf934000a01bd50000c0800257ba3d38808c080045d1e2200800a0801877002e5c807e3145b002b20d1c6402dc5485bc00c6081916b00013880540255600020023ce0003c0848caf0000388058080e5210004c8803808113db001448801808006230d82a8801c02ec20002608013190154848040072a14004202a690002008002870799f0804801db40000a080244d00401480560808a4f000880801808039b305c3b0800a38121c0032121208005a59e21c00c419c68c04160a3c357000010803621be4c0048080461300508c800c081afa700046c81e6080062b4b7330800408002a508bcc88014080041b0873a0800a08001eb00b67cc0060800515011dc0802c080049d1e1c18801008021b5144138800c748290005a0974dc00081ea754005408000bf08001150e0dad0064,
  0x8071e1002820803208002a103ad248016080fe7b00069080020f7f3c00160800ad903cae0803c08000a308000f1097e19001a6e3f0c0066080022d0071c881182807e8024c0628e002002ab26000b21550f4003e0800551031f40801008005f338eb60806e40e9c4003656765802dc080817f002e60807208021dd001b6480787ab15c000408004ff0272648002080055d119b408042081ede10000dc80ee7d93a0002a080387d03a764800c8012c400f604add8004208002e73ff9b4802c080007108eccc8028080072700a7048042107a7800380802e6f00cd788078080645d003ae880b29ad334009608027c104b0a8800608003a112ec948038080011b080015d01e06500b4081d78900008c82267eb058001808002810d6e18809e0802ea3000d4c801c0802d1d002454800e08025ab093c988112083575b0001ec8084080076103c56480080801c0906fa94801010bf9c002c01da2c00180805e6900cc04803c,
  0x2ea10000608006fb46128c8072080005308001bb4ae4a100141203c800103b86c800967839840006082d39b00012080080809463000f7080642bf3f8002008016f700b828806a01e99c00669fa2a8007e08079f70005948060080151700e784801e08470b10001508018323040000608055b1003ce4801e080cae5000a3880188811180006081c8d90003b4800e04c8a0002808002cf14be30800c71923800b40800b9300b130801e17ffac004408006bb03f40c805e088389900003080060a91c4001e0800eb7005178802c08acd630000b0801208cc56b000014800aaa5848075008279cb000df8806008077f9017418807408007cf037bb08028085c27f00006080500811041000340803a08064c7005e2c803059ee6c003c080016709036c807206213000120802275024b4c801a0813b490009688010080a10b00622880360803a27002e448096080017f05700080a4c6c5f80006140fe40046,
  0x51360003e4ddd3c001c080029515417c800808042e3012814800c21325c0012028c60000408009350c84188024d17e1000aa0c0cf250000048028080170f179d0c802c080335b001e34816608008e182a2f880840363c0006c080326300133880e40801d4105682082a209280c006a08030df0020b88048080004f08003df03b44900a82b4e08004a04e514000a969180000c08004cf03c0d8802480c0a0003e2a50ec003c2e670c0024ba06d400b808079a30001ec810a080c1e70007a08334c279a80092593824001e08018ad0028e8803a6ac98c0008080041900800c800408009d9009d2c801a0918919000028808e080144d03821481c405a9a4024c03af0400460809cc1001530800c080091d15160880600251e80036019a1c003c080ca550030548194098ae9b00001c807e036ef0002210000139a0a7c802a097e7800203926080064,
  0xbdd6c000c03967400c029431c0064a13c1c003c1c8a14006201ae40002e08099170009cc80502edf44012408006a3032d848156080477d0039f08032ab5bdc000a0506e8002a29d5ac006e082c06b00030880cc0801fe7001370802a0809b8d0021ac812608158350001d08094116748003c066270019808003f5005460804e11c96402520800d550352208042204f6c0002080055103c2a880b204479c00380800b6500659c803608041bd0018288052080b0ed00666c806c0807aa10095048042033c18000e03ca240018a03054002e603090023438abe8013e46305c00080409f4003c0808b5d002c8480d80830d690007048024040a24003014c3e4000408374b700032480f8851bdc00ae20fa28026203d7f4015e08018c7001118802808039eb000408804e0838b0f00018c80aa7312d8001c,
  0x8295670008dc80380801e1303a70c80060a3fa35000010802208008f500b994800e08000b305e550803c080005903cc68800c0467000004081267f0001c8800c080016f1ce4e0800c08399230000a8805a08007b54251fc802008c1efb000034801201f790000a080cb71000a44802a19e19800620810a1100145480100803e2900066c826601f5e8001c080063d05b86080500763400030028ca0000c08014a10671388118080010d0215e880140a6810008a7b8ac40010080189d04848c801a080564d003368800a08129b500030c8032171b50001c08adc800d408008e9050e1082347b04280168080aa390008a8802208169d3000b948032081f5cd0001f0800c3275f801b0b19f2800883edeb8002a069c6c003633487800240800b8d026ac0805a080281300065480d20801ac9049f9880801e28d800d609af8c0096080010107c230803c2704380066080036d009f0c8038,
  0x87ae94010611f0d00036080048b02321480300800907044f948008020fbc001e0803db50015b88048080e99500251880a608024430031a4801e458dc000382e043000720802a6b00ae1c802e08b3e990000308080b76b3000820800829d2deb4807a0804db1002498803a0804445000ad4806601ad480468039318028209c03c00f006fec4002c026e040042cf75b80010080028d0173b880140825c4b000a00807208005cf004c848004808794004a02b880003a11e554011a0800377021e88800c02c340000e051ee400b4d2613c0042264ea80004080006d039ab08050082383f0000b08016080397904cdc480a208023c5002be0802a08005f3002d0c8008080072700239c803c0812037000a1c8012080003d0be960803669167c003a0800dbd66e340804408002590851d881e00801b3b035f98810c0804ac5002a6085d60888f490000548138054edc006c,
  0xa3ec8006a08000df01302c804a04b4300024081708f0007b880e8668a7800b408032c90078f080800800139239cf086a60808687001f2c8018a6a97c0014145f7c00181477ac000c080174100a94c809a080002b080004f055fb1004a080384b001394809c6cd544007211adc0002408014d508aed8804c43bde0002c041b48000a086e8bd000024803616f0c8003608382c001402790400840b218400580812cdf0027b48006080065508007eb003511006607ba5c003c0dcf8c0012080023b8356c880140831d230005208070080be79003840802a03570c00200803f3b0006ac804c0818c9d00012c80620e4df0006014297000184f86a0007c08047fb0015d8801a084dfa70002ec876ccc626400a208002951898b880201c5d7800160de98400360803b2d0011408006028b0c00a408145f9000eb480100808f690037748026248a800042,
  0x16b7d0018c7989f800227ee00400b402886c0096738ae000c808176b900013080c0080794b004e7081e409c2580012abef34002608000b30177288028495b88001e0800617007b0c802c081831f00068c806a0801a6b019320806808174010008b0809065fab0004077df9000141739f8012c080ef45000530811e080b7950012cc80d20e205000320b61940010080009d03894c8012080010d00da28803014f118001e080002b2ecf5c81ac1505140082080298302115081e004fd1003ba0a5900d00000c806208055630002f8800c1fa920001e080091d00cefc803c075014000c0801a7b024de4800a0295800074572f38002288b48c01521c1bd00058080078d002d0080a8468c90007208462650000cc80140df144000a02f07000080804a8f00578080040859bc90000488032082be5f0000ec80461876380008,
  0x8701150000dc80700804f6d00168c807403472c02620800167191a00811c0861949000058801c01b5d0005408016b500ac6880140813ccd0002c0803a080064d043bb4801e04e810004408013f935c61880e808027b9001788832a080368b0007ec8030080017f149934803201fea0001e0803901003fac80dc08004a902ff1c80020537680006040b5c006608003d100811080300809b930002908016080002b464574806208174a900038085400805f33009a00806c08008530a9ad88012a8b264000404ae7400080d5afc001601b240001209a8e4000e08008bd0cae80802208017bf001f4480de080046907ff8080f2081033900154c80d240f73801661014cc0180022a1c000e242150002246ec8400427e2c580104080551b00e54080ea08000c708000e9242f9d00c408016c300dcec812e0807fc9001888805206b154001a08081a70098b080421ff6f40046525ae00068,
  0x8024af018ffc80b6080035f015ce880dc20a120012c025a5801f20804e1700f81c80f222ba00011a080561700176c809c15059c006a08013490018c080c2080da7700077c80469f5610006897d020002a068a4400180803277013514810008003290083dc8044080254f000efc8034080060d0a7cac809273d9f8010c08029a700711081681abb600014080071300384880180801237000ec8801223d4e400340a34c400b4080428500078c80200808b0700c51481a4080357d0310e4836c081495f00017c80fc080c59500029c803a080010d08002a506fc49000c038910005a08006d900e3ac800c0828df5000084801e080013d00b4a88060080202d0046c8800c112b9000ba16aacc02120815aa50002c881680b68d71000008800c0808911000550803c0809e0b0067e8800c0367c0001c08493a50000788174101220001202ee3c0012035088000e1b2a64017e9651c0001a,
  0x80564d0024fc81b60304b0021808008690b35a080820804d0500042c800609fc3000b4047e68000e08000b50ec09c811eaaba70001808006df006960800c0800e0926d97880120800377133914800ebe36480030080013d080014b0a61090022096d0ef00000c80560800347017138800c080136d012860811a69ba74001c092b02300000c8032552470003a08000291406f48134058dfc008e08000672b2f7884a6080058f0029a481bc3e86e4004c278cc4001408e4d1900001480120800305012670800a2298b40018063aa4013408006d91f11d4800c0800b8d030b0c811e080b5ab0001b08002b13334005213a6e8003c080063d27f990802a0800869185cac803608db8a1000030801a02b09400400819b6b00081c80920887080010080114511974880800805d31005c188022080013308b404801a083260008830d2f0002c1643a800a2080018d027b3c803a240480001e,
  0xd816800308e5fa80096080009d0a02e4805c87664c005a0802a01001a20802e2c74bc066003447c003e080015108002a101a919002a02ba540010088f58d0000b48032a5a870002a0da1040016080038f01d0d0803243234c003606d2a0002408248d5000098800401b4500006080e16d002a2480d2085f50d00006081941ddd88000c08003351581a0803c08001f7258c0880340818415001bc0802a0805cc900c354807e025cb00020035e70000a08007db00afbc8008819764009608069b5002260800aa2eff401b8080010d0b8b14801e09c9a0000c1622a8003a079a7c00209ea20c003089600c0258080037174b9cc810808008c315e27c812008098b900136c801c0800067080015d059e5d00081b53bc00280b47a4000608141f5000810800e08092e7000374800ab6a1e0003608024fb008e2c80a2be8ff0003c96c228001e,
  0x803c710417e4815e0800175136d20808a7a005c02b80805c870009ac80060d77d000400803a31003ab08042080388f00146480080e6174012ccc433c0262614ca00048082b89d0002d0801e19d30400140807c730022248082080004f080007f22b8e900020382c400960806e030085b8801008005b3a278788084080664100d6b08030c434d0000c080094f04d6e880da0a8734005a08025310757d0801eac4344000c737b340034081557d0005f48024dc1754001e08014e700171080fc62e4b80120062f2800ea18bacc020009055a100001c803c15298c0006019be00030082ce1500008080cc0800581002d8880e20de57c01c2080077904ba208048080019114ebf08008080001111e000802a114acc003c0800047037334801811035c005e6991f800fc08558290000f0803208bc21b00008c80900cbb84009c0805df1006a0481124fb810006c,
  0x3b44a400440bd86c000a08006530052f8802a0805c89000b4c80ce080273700201880040800503ca97108030080bb0002c08009ad1abfb8804e4957cc0070080008b034d34801a08082c700d958803a081a4790003248006189ee8004e08000e90800347022495002470431c000e029be80142080686900066c845e080fa510023d8800a0800611242ab48012025ad0001808017b30be26080067deefc002a0b3f40000802cfb0003a080011501434c807401c414007c1e82a4001a033ea800b4185440008208000f10ca0d480180bfcf400184f55ac00140801de10029d480a608026f5082cc8800c081a597000ff08084080c70d00847880480800e71005ad881ca08003fd04a234800c08001cd00e834803601d6e0003c7bc4b8006a154164002c08d413700002c800408115cf00057c80381818bc0034080191b0a13c4801e0800925005be080a404c3a8011e,
  0x805c1d0002f480122a9588003212373c0024d50d64002a08002e308002f901e669001c0bf730004a33f46c001c478434000239ec00003c08037f10014a880162654f401280800175017b9c810c081082300044482780800829202f24800cda61d4000c035b1c004c08022250031ec803208006cd005bb880280864de700016881760800a850073fc80a00800ce300e46c805aa023a80050080045d00c74882740392a0003c0c232800eccaf190000caeae98000c080120d079d20801e080690100505c802e034398001e0262d400020ca5f8001c33f930000e0a2d94002e08000fbcf9cd88006c692f400087de7bc008e080d4e7003360805a15333c00b051d4840288081f38100013c8528080266903213481081c293400100811cf5000144811419d1e4003208008212ebf70804c0837a35000078800c75a200001e,
  0x806bff00203880841c430000180825a0f000070802808001f70d78808008082ae8f0001d080160f2ff4006e0800be9006e18801eaff19c0004080277305601c80326065c00054080062f03ecc8801e0ba14c002a0814dcb00042880300801bd10962c880a0082b4150002b8800c080a3790001b0805635d70c00e8086bc69000174806201b8f0000c0cfcb8002a872dc40028080031300aca4804a20674001122e20e405460818afd000c90801a08045f500092c80420c2828005a084aac006a0804d590096f080360851349000174800e8b8428001602664c0020080b821000d64806a08001250504a881c847fcb8018c08000710299a080201ca7e0006008028490791e0801e24883c001844a92c000c0ab50c000645515000300f17b00006080010d00db948006080638003a0a242ed00000c8060084f3a500015c8032080259f0668c0800a,
  0x80037110da24801e082bd3f000348808c080155f03a840802a0804549009cbc806c0800de700b5cc80dc08001c100d2b480780d7d84002a256b48008408002b300693080427b134400625e28f800b81e1c0801220201bc001c080014b08006bb018ead005a2c8e18005008000c55647a88418080010d3ac5d883380802a6d0176c8805808001670a921880087bcc68003408038b7003fc0804a08036610050e480100ba93c00140804b0d00058c8016029808001a086294b00002c802e04d6580006031d1c003208005650a7698801c08066c5000a80803c098e08008c083ddef0000b08010405630004a121fac00060803a7901e470804e0800ae5486acc81540b8b6c00c608090950036608216c3aac4002437afdc00440800b8d003b5c801808008410488fc8084446b84004c08003011e666c81680801e010032dc8372401e2000440800e9b01b148807222105c0036,
  0x8047fb01c1c0803a0808c17000204802a0800a3d9a87c8802c0300a00070393b4000d20802b55005c94803e104de00138042e90002230000037bd8b4803e7a34b0003c0800c41033dd8806408019990c25b0810405b8380030081db1f0001288028080f517000138803c080011508003a900ee81009808001a519db10805e08005177d77d480420800c2f003390802a036ef402f0080f87b000a04832408003fd04ea7c822609b088006e035d1c00042d7d9400500805c77001d6c8028080236b00123c8030080102126550c801e08010a519a89880500800517245518801208001a307783c802208006f76afe30801a48f52400060a448c7000010807209e8e40042080357b06495880121e27f4000a084cf0003808003c70279808046080931f00063c802a1000007adb1a0803e08263f300007c803008009250288ac8012046220002a0432740082080010701e9d880300800dc7005568800208001d3018c7c8028,
  0x8022ed008afc80020803703002ea0801608018fd01284c80623d8050003a14517c01c4082f17700074c80ac0802821000d2c809e08321d30000e082b208be74047a08009a9c89818800c08006850043d08018081340001005bc20003c0802da90092b8803208000fb017e1c80d6059b380014299db0002e080327b00164480127c7f70000e081cfd300047c800a0808a0b0057c0801e03ecac00060808d5f0043c8800c0801039001fe080540800ab59dd298801a08001c10080848012080b4f70002e0800a080078b01baa480367c27e00024080067f003798808408002598700f0817c6463d800ac08022310015c080b6080015d2ccf9c800a08006a31cdac0801e082ae0f00008480080bd224003a080081510c20081b0080134f0a7be080c0080469d000ea084568be864000608006b9379b788048a6eb28001e56e85400a80800fd923b11c80080fe4a4005a08032150064a8800604dedc001e,
  0x8ffb5300001c80280827a9900006c801a0a940f100000880180a9884f0000088004080271702f250803803aba0007e17273c008208057c50002a08012c3b364004e050fa0005c0ab62c5000008800608042c5005e7c8004131a540044080089f0076ac805a08000c1732d28808a07f2140016ac69f800140800239201110802298d63c0032080546d0283d883dc0808495001350800808015910d00c085220500fc001c08005a7091c1480140800c0b7259bc800a0802ea3097bd88012c493d4003e1315d800340800a851d5800805a2739fc00141c01440030080052f6df0f4808207ee4000080345d000461c8324000e0800283b5d1688018052c7800240803437003dd08010069ff0005a0802735010a7c800e080022d0dd920801008007f7016f808020083df9d000040800c08033ad058c488018080057700cec88046700a7c002a080003508001a52bc489000e0289ac004c,
  0x4b7188003806d7a8002e03207c000808000b50173fc800c229694005808361250002048002080007f2a84e08018080072709775080969e57ec00160859080018087d5c70000a8800e088eb6d00001c805235c028005c093d60b0000108318080085300818086ac080221b0019988012080016f00cb34802a0c2670001a081a0cb001b5c800c01d4ac000c081e7ed0000ec803a0316c80014080224b003a7080280801885006ea080083031900022021dd4000208007ed004738802208013f9000c3c80ec807d4c001c107c7c001e02d888002008007cf002c78807e22cc34000408007e1003a8c8044d90b1c0046080bd5f001e608042059ae4000e0802b9702db8081a2080011b159f3c805c7f26a40012080044f08ba60826209f18c054e0803631000800808e03eb5c003227088000040804a89001908806c08016af00b520810208027e303db6c8008,
  0x8004cf13232083940805e130035e8820608102ad00482c80dc04226400d4080003d080007f0443cd01680815b290019b480b208badff00004880189f3ac8007808005810074288048166ff8000808002830092d8800a08013910110f4804e08167810010688014080602f0026c0801808eab210000108078080ed07001ee0802212acbc00c208000a708001c123bbe900fa8cc2bc00120800f2936e340802a2b424400501fd1ac001e1e10f0000c08048a1019af880360802fdb00b404800a080040901c848800e0803840046561c9000b4458f28014a42fd44010e0800b5d02a018867408086750010708028298200001e08035b700156c8060080121f00155480180af0d400da06302000489c60700004160cc8003e08002510062d4802aaa7278009c080006512ab8080160801feb02349c8002080038b0767b0800ca77aa800220a8234002402292c0008080824300046c800a,
  0x6e46c01b8182d2c0046080059f0195188044199270008e08004450610a481da080864d0086a0806608005b3063f9c80200c1799100000480340803fd30160148018080142f0014f48050bd6d3c0090147a84000a0800cc7006fa88032b9cedc00100802e57005bbc80721e8f4001a606a29401681bd19c00186cf20c001604ea9800bc0807e2b001e7082d00919f001600c34b0002a023ea4004408166a3001aa4812c08001750800511020e7d0076019a70003608002c510443c806008003970081fc802408003710218ac806803e57c000c080159b07fae4800a023be0005a08057130003fc80140801ff30051f480400b2adc00300816a1b000774807e06e058002a179f1c002a080006103d800806c080058f00ade880ea9caa4c002611450800122ac9d40046173a1800080b5fc3f000008807c1bc9f0002a08002090c9834806e,
  0xa4c6c00101c311c008c065af4001c307d4c001e08003777261b0800c790248003c056400002a0801459000ffc8006080095f00b2e0800e1c9b74021030b34401480802c350007d485f408007b500354c802a08015c10017b880240803dab0004b0800802a740002a76361c005a081a6090001b880709a2348001a0800685003e24802e08015670012a8806e4e76ac001808006c500572c803608011590027508010167610006e080d5c100019c801e27c008002e03e40c004e080d60005a0800161132e0480080e9f84004e3e9bc00018145e70003a080a55b0078b48054afb2f4002c06d72401322e49a801020ccabb500000482b808321fb00012480420817789000340807c0802a6b089c588006082c94b00009c8008b1c584004608000c7013320800608042190004bc802a08e440000808cab310000708054080785300096880ca,
  0x8003a90040e082cc2a6698030c3ba550000475c228001e0800c11001524816a08001af2e8f08802814d108000808001f30fa6788028211068000c2cb0b00050048790003008204490000d080c612d9dc0004084d951000084803059ce5c009c291624000c1c3644004a08251290003f8802e080283100ee5c802608019b100197080ac4dd168001e0ed51c003608034e1001fb08054080022304a838800e10045400160804bf103582080060801a3f0083f480960800eef053d1880da3117f401cc080260b01644c807208001fd0159d8803008003d1014c5880361800011141f0c8008575f2c01600800359b6d36c820c29b19c017413ac2c014e080e639001ec0813a3e27bc002408688c300002c801e08c6c800280800755016e788014022db00024d5b9480076080f8ef0023f480060800dc70322b08038080112d0019a080640800b231720c8800e,
  0x6ff380016091aa7500003c80960800a4900a14080020c017370000048048d9ec64006ac3949800a808002a1a84a28802c080ddab00013080120802cad000d3480220b57b800c81716880004b3127000180809e810004808050080bfcf009b20801e78214c0010080087100354c801803a8e4009e0800f076250e881cc0800043065b808026080169300342480460800c77002c58800e76a284004e080478900ae10806408006fd00e08886da0c54dc00121c15700028080254f0012008014080452b0043b88024080009703d4b0803601f8d4000601cf28005208005035089bc8012057150000c08000950c532880501f0928000c08008dd004e80804c081b623000e5880189b9d48001420da70007608000b31c4544800e048dd800760537e4008c0800ffb0132ac817e028bd8000608049d30264e4801450170c014a0800871001f40801c08016550012788054,
  0x8001990152008012080152b12b36c802a08018df007858806c0802ccb00695080ac0c0ac80002080a30100073480a8346c7c00462161f800b60b747c055e081fe1d000770802a080008902650c805e09834000261a6aac000c885c64012c080276d09080c8120082b44100005c800c08002f505f9e48040d3860c000608002cf0106e08008080296f005e308010aa1510004a1c817c001626637000140803c5b005d2880280803565003bb8801208269270000cc8002115090000408001bb00c108801808093f700727880140267d0002e1a6d84002408457eb0004bc80ea093f8a900001880180b91d8006003475800180800fd101a328805c196be00042080030500d28c807608030ef002eb081e643d28c010ed0819804b006e148007e080005908003e50345e5008c08003770c2e0c800a08004a90bdd8080bc0801c8b031b08800c0802ec10136f0802a080683b00295c8042,
  0x2cffbc008808000970800565033b95002a08091c9002e3880a20806a370002dc80420800101080020b0186f10020080013d080024102785100527bc66c003685e840000c01f608001e08eab9300003c80120852aed00013880180805585001ea8800c0800bcfaab50080120803a3100507c80240993b40048cd7ea40044064f3400240805bf300191c800608002a10098f880160807f6301686c80660fadd0000608001b7009ccc800c080001f078bac803e0800d8d0175f08078081784b0010a0801808033d3020630806a5c2eb405f60ebaf001ba080cd810052a48012080264b00fac880320346ac00180c4d15700000480120a7f60001c08025f7002b98803c08026290006908108088581900012081440c5bc800840802da10692d080080801567182500803606e5840016084440100004880080800aab634468803a0dc3d40018080b2010009b48024080065b021b4c8008080d687000914800c08071ef000334807884fa94002a,
  0x4e4efc0060c8751c002a1cbb40007a0800bc323f9548006029a4000400228c0002c0800241080028d006359002e952524001e08c32fb000030801a080078d047234801e080296500226080540d5d8800a006e0e800120842b750000fc8014bdeabc00060705e0005a08005170307e48054080727100023c810c080189d1d534486a4080416b00139c816615cfd8000c080006508ca00800e0801e4f09af8480103722c400200801aab02ebdc80580802d89061ecc802a032880003e08035a1004fcc80ae13f238001008047dd00088880300800a31001938805a0a4343300000c800c080033d07421480080c78c8700000480060c9c4000d8448190004008017d50259b0800e083d66300022c802e080085f033258800207a4a4003c08363c50007e4805e02916000900d9140006e636854048c60381400a2082a7630005088042080babf0001f481f209a2aab0000208132,
  0x7a338004805147800341e8d00005c28d78800f419bde0004a08015d704250c80b2ae35580228081075100013880022759b4006408854470000248030080585d017bbc8156080043f8f2740836e2193040010124ac40098087cbd300008c8066364bb80024087700004808002570fccb080464021bc0012100bc00068080007106ee7080963789ec012a080bdb30002d080862a575c0114084b840036080201b0163d0804e080244d002024806a08007b5020fa0802a080337901e3fc8026080a7b900b9c0803c080067f19f4f8803c2cc0f00016081f9c00300809ebd001974800c0bbfbc00540a7d9c001e080008902872880060800e59000fb4806616497000c60800209024f54809e0800e8f004bb884b008029e3017218801608086a50062348030d5216c000e0295a000e408083cb00020881660800133080015b00e6ad001808000df20ff7c8084,
  0x2658280016021bf400e0080fff10002fc802806eea4003223eef800c40800281015ba0805008037df0086c08004260478000208096c000c081c19b00041c804631a31000fc0800a492b120880da0299ec0118d4f7540422080bcab00311081a2080657100045c8018080b94700357c8020080079f0f81048046080295d0b27d080542023c800480830635000528802624d42c000408218ed0014f480061cfa5800d408001af0243b0800a08028bd0006cc8018080035b42fa4480a4083d8c0036080156b0bc0788186041d1401b0080017b080064100cb150018080dcbd00225483360802911003d908034170928007e7d7e1c00069b568000a44620980052724a34019a0800199766e20809611fe0400045a39cc001e08007e100ec70806e334234004608009ad019b4880540800b2d016e60806e63fd24003408001332d01a4808402840400ce,
  0x1b24c008427669c000c0816375000bdc80a825e9cc003008146cf00012c806c44f9ac002a0803a1302cd3080300807f6d000450800208001070821a4811808005cf0e1b7c80b6080236b0157d0838a0800a49002d7c80542ba204001230e170000a0320dc00a402f8ac00120d02d0001c0d94b8006c08005d1798d20803e0808e0100bcfc801c08003f50800481005215005c0805d5b0025948022098910002c738b780016038b44003601e9c000ba080d7fb0051cc804e0960300018080023b00d68080a8081e36d0000f0805408003c70109688026080005908000675a9b25006a711228007840b288001a5c0cd400780800e2735344487e429898c00120818b290004f8800c1656f000380870a2f0000a0805e685b240080b3e51c000c0800409005984807c0802b27000a448002080010d0ac2b080520802a4f003b94800606ee200002074824002a,
  0x1bcd800a2044a9c037a02b1f000060800409005254809608343790001788028080578901b31881681059d803f208433450000bc802e08055d9006408802c080033b08da008006081f9b10005fc805a1a3b40005853e7d0001208037c90014dc8002095048001008003b901a9e8802a6fc624009008036d1000864802c08005570207ac80820803b8102e1e8800e0800ceb09b264800a0801357003b28801408082fd0002608094080017f01d71883e60804cf3000ae482b80b03fc010e28d6e00058080002f080044507953100500e2250001c0a0398005c05dfe0003a08039af00099c800e05f29000240800049037d988028080164f0153d880fc0f2f40003008000c70bc160802a0831e6d0001748056089df19000020805e08579400121a4f00000808001330fea7080180802cdb0041c080460800a9300f36c80480800cc70602dc8062080055d0094a082d002b540000a0810f5b0000fc8030,
  0x801d6301620c808c30edbc00120800199023078802808000ad038ec8800e06f4fc00d60801619012900806008386c50000c0801e02dc84003208020470009a0801812edb00010080031d08a450802408007e100b83880200800b29004a18801e45fa6400a8082b4b900017c84b408002b36b90dc804e1a84880014d3c2d0002a0800617002b7c802e08074fb008160802c080099b3fa7a8801003b628002a093f8d700000c801a095112d00002080181693d0002a08047bf004034802e0800dd51b6480801e1bde9c00ae03c76803c808f4b8003a082cbc008a089e50000c08015c5004a8880621f9c3c00785d07240006080046390d568803c3afd800064c0f7c8004240000035a0fb48014084a5990001f480120855003000158802a05ce7c000a08136f10016808018023fd00024100006b49dbf8801e2188740032080020978e1c8808a080c6590015348016,
  0x8000c7080020b0e5ca50018134244000e0800329804280801008001fd0800295008a61006e08018710034b480227d1840000c08000e301dbc880140809b6f000500801c4f6338000e01df84017408002c527d94c81fe0a9ec8009a0801b41000d4482ea0807b4f0073c0800601faa400280800c7700747c801403019c00820800df31cf188800eb488dc002433c50c00220811f8d0017d0802408002f9b0d678804868239801e2bfadf4001208019990111d080ac208308010a035f5c007c18cef400360805345000300802403a788003808b8aef00002880947c3ce00002080691701bddc80120cf568008e08006070138e4802008000ef00fe5c81060800a633b379080b00818ce30016d084e4036d98003c080018d00ce70801a50d17c000a08003fb0ff6488006182904000808016c3236aec80760829f9900096080a808000890b9c108072080427d05310c804408b9ab300006482c8,
  0x8042c5000988800c0800d21002000800a08afa5700009c801208002a1007f08803c080729b006db080200800b3f0102d08030082e53d000550801839b6800004025ea800600840f2b0000a8806e08099ad0014a481800808e1500028c804c08013ed0135cc801e0da8f800540cd0200230080135701640081c80804b1f001550806a160044002a279d080026510284001631b9900026987a4c006c08146a500010c802a0801de101c4088034085d5150000308006080610900026480060808e63002868806c08001a379bc0080de080edfb00042c80bc080c4a500137c813e08018350f3c50853e0800de707107c8002024650001e0e4c4c0028a8b0dc0018c7d214001459c6b4006a02c058001238648400960be09800025012740058ce0a9c02060800fad02370880e80f6b880030080011b0b94d880a40802e0300445080c40800ed500214880140801741064460800a,
  0x85437f00003c806608003d7040d70801408002090565a8801c08004555c4630808029dc10009608004d5a1d5d48004080013d31a7b4802608029a7031e708064080d177000258812208008e90beb7c82d0085d54045a17aa50003030447000b608004811594f48054080022d2f7584801e08007bb88d9008096080033b00974c802808163f90000fc800c09d92c002c08051a101a4c48006030098006c04dbf00046080143b05c64c801a984d90003c0801ae300ff88801808008db00a138805210368c001e08000ef1671788048c0ce28001e0800935002f04806c01b9540012080008b08002ab027ea100140810975003c38801e08dd7fb00007480840800b290953bc80b2080095503a29084021fc224017a080751f003df8801a0808a2300089c80240e15a4009008699110001348006082a6af0000d08060093df000fa0340bc02780f311c00a00804ce100131480500800c5f275f0c8030161764005a,
  0x827b5400044cf0d4001a0639b800600804e790082b88004080033b0082b0803e2a2a74002a454be000240800f592017d8800a0804a030041048020312cd400343fb9dc000208062db0010e8804208001c91afdc4805e01ae68002c040900005408181db000bc880c608013f302eb9480ae08024d90016f0806008009f70034d080a80807c81003ee0802a2fb804001c080149f18456c801e0210d80038a17f58005a01990c002e080044f00cbe880487f1e980134080850d00b7208144083284b00015881a85d8e3801ee0b2e040010d9e15c005c0240a4002a0805107017240826e086063d00006c82580bbfec000608001af1687f8800e14a464002e1763d00084126ac800080800419005078800408000fb61f5f080420258b4002a08018670ee4e8802008de52700003880a8080146b0028e880423436e400101c04640024,
  0x100000bcb9fa8803654073400761cab500320081816d000970800a08003b95658cc8062063bc800f001af68001e05218400b20800463025c68800c0805ffb0014a0803008001155f93408054080489700d578823a98a414002a0800b6f0091b080144fdd58016218d8040064115944001e08046250142e0801408009850357b880f608ab77300001c80362fb1e002da08001f7245fdc801e0801ea1000ab0800c0807edf004b78801408362f50005508022078144000834f324005a12ec18000c0930247000010802e08001c10511bc806cc127140002080043f003958800c08002515bd8c080a2c03254002805e0bc001202f9280032031b7c001e088490b00008880e42035a0008a0802f4d000e6c80e83908640288080eeab00077480cc992dcc01c206945001020803b390289ec81f80802ac50c6c6c81260e3370003e7c0f9c0030,
  0x80067f003d9481140824f8500013c80401bc44400240808587008ea4800c080001350c1fc801e0800119080018d0e4931001e0801afb006aa4803c0800db72c237480b609573f30000108048080e657000b00804631170c02ae01c6d80028bde7780072080224b0646bc80c8080014b051904804608014cb0065e88074113e6000fc08003a90057b880de0f0b14007e1243f0028808e833100002080168697b4003040848c001e771eb8000c08023dd09c540806c096ba6900001880480b78b80012081cf2b0001bc805a080337f0006008038029690006c06a1d801480535980014080009d08001cd08a201007c2075e80056092c19900001481360819093000c30813458368801420d30a4011608134050005d880360668a4004e0c64d0001c0809f2f001638807a0800a39b661c480580810ec1000dbc80780800d871a8914805408003370094148084080382100395480185402ac003e,
  0x27a54001008392d100030c800c0800e1d00ba6c801a9541b80004080f827000c6080080800d691dc810803a08048e500039c80600453fc032a08278db0003a880140800617078fe080180947b0002e0804333000d148162094590000e03db140012080398b0039d0804e01f99c000c0e612c00360234d000100865cdd0000f0806e6cec9c009a08000895bbb40802610000613d07cc8114080cd63000cc48090759a6c00160800cb900198080361305e4004808005650085d48062139dc0000c02ce480034961440002a0800509a6bc0c807e04eed0011628363400ae17877801c201b8cc030408006414a3f04801a08000531c5188800a080634f013614808408138230006fc807808047870012b4803e04f3a0005a032dbc00360801159000d0080162c453400440800edb071e54800c0800df3002b348058080045509e48480d83d48440170,
  0x1c0e00062877d8c005a0e3dc801724e63e400aa0801bc5003250800408051a7006e588050054ce8000a080360503720c80301ea29c00960c98e80006080028d0379bc801e081034f000ae0801406b188000608009eb014b64801808005117cddd4801e087940003439fdc800b4080091d898f5083060801ba7039a5c83f0af2d2c000c0632c4005608005272f56c0801202ce040036080048b00ee3080480813e000540802c35007108801608002575266ec8062080259709767880540800a970095e080ee17d48c002c038d04000402dfcc00502468d401aa08002a1009d70800a08056e7006ef480083b16640082080155f0126a880f00b09b8000801b2d8001209af96500001c800ccd1aa4007805062c00760800df31b0c008032080663b0054f4824a19198802ae082604700015482740c0804001807a04c0020,
  0x8031ed058cf8800c7acca0001e425e740056083377b0007a880b45857f000220801b8309a764804408085d50001b4803408028130bfc1c803c08002f50083ac80620805323005fe080340670f8009c100000d8fdcc081260802e3f004dc480ce08002090179f8801c4b4aa0005a770a6c000e01e0b0000c0a5b78005a0d5104009a080069d01e210862403d60800140371e00028120570000208170ef0016f480340808329011a24801408006470045f4804c08024df04e87c807a55b0100024036a58005237602c003e04c8280010080527300091880cc080071f00d0b0803e0804819041fd4800408318410006fc802c08c92ad00003480120ac85000180802f4b002320801e03cc0400460334f801940d5f10014201bd8c002c0800fd3075b8c8010080058f4baf8c80da0800a6f003a0081a40804ee90018e8815017868801e609581c0016,
  0x80006b0d0d40805c080dd0f00042880842ce30000f40604f8000c08006a3098d008012083c4df000054800e080010d017bc080581e429000080801387006800802e0847cab0001bc801a081c97f00023080b2041634005c0801d390511e483dc8397cc02e4080585d004594800608013ed1c3f7880288082780042080002f100007f07911d008408000b507b21c806c04473c0030080152529535c800208f4d00066094751d000034804c197c0400b60812805000320800c08000bf34f1188058080110507ca88800c0800097017d00806616af640038195c44000a561030001e08361c00e008a5bc007c296694001a08000e501a9088076c972540038079b14000c08148a900017c80540802a2500056c81f00358a404a608005f303e6c08048080357b0016f0802408013d9009298800a089d42100009c800c080637f01188c807a06f2c801a4b6d800001e52dbc40046,
  0xfdc98002a1fec6c004e08019b1000eb88048080195b00322880320800af310ecbc80281a5194011a0800095057c00800c090fa8000e920dd4005a37a878017208000df01c4ac83660805afb0002b8838a08002ab009dd480069c0b58000c77de700038080071f6df3c0802a80794c003008228ef0007dc802e0800611017b50800e179dec00060801c1906e4088006a9838c00480800f29006b84800608034ff0030a080180620f0000c08094a5001ca8801e02690c0024080214f00d64c804e080d5fb0037a8804046645800120804021007d64800e0800f5b0011d8803c080061f57f740811856c2b0007e080641500576c80681ca90c03caa708b00008081c441001120806c04b4d800820a5bf4003208079d9012f20806c0802c090047f880700853a770003488026080010d00e97482d403f4140038918efc0066080334702b13880040cf75000d8,
  0x8065a100067080c4080009708000c14dc6b90032106cac0036080025902aa1882a4bad23000120ac164700000c80382bf10c033628c03000ee02ee6c010e5870b800a208010fd0013ec800c2105940002a51558002408031d505f69080540809f77002d888006a7cd1c0016080025919cf50803009d8f0003e0800d4f001e04801008000d308000e3134695002a05e380001408328e70000c880a20803001001c2480f60807e910100288028081f80d0000d882fc08006d900a2208030080050b020a80801c08000bf025ba8806008004ff027258802659e92400ac08008adc7c70480323dd18000600800e350f0dc083ea01f30c00160806e150009c0802608007ed0059cc807e08001c10937a8809a0800c3105ad44803e080136716d5b8805a1128c400100800d1f00bcac802a08020651016a0802a0842737000054801a159848001c0800025085260800608000ef019e0c801808005c99197648006027f180018,
  0x800869af413c804a0801085012880801c01ddd80026127eec01e40805c77005d3c807408463d500008c81cc08016e50026ac81e2096ff3300001080600806f9d0028d0807c08000fb070d58800221e0fc02c4612f8c0048080057702c9148012083d4b10001d88058080306701a56880360800de5285b1c800608001015804d0802a034d040030080468d00e2a4806c0801fb501697480601093ec001208018df089520803811f6900072411c74004e08000b308001154536710004080811d0001f8802603a0dc000a08011270044b880203c1bb805460801b5909d99c80720809ff50002c8840008003132c71988008043be800344939e0001217a0fc003e08011054213c080940800e59070ff8801205a2dc001801cdac000616db38003c0800a67001ec0800e08009e302257c80be1d3e08001a080065b00ef54806608032f3025af8808208040df00bf7c8002423be00094080015d0789d88044,
  0x9cff8013803e36801200802ec1008a08819802d93800040806997000db0803008001fd9086d08012833a24002a08017b31d8e48806c080011b027420824ea50f64003608042f100d928806a080016f080049d025ddd02b408edcc011e3c8a6000380e43500096080016701f934802e08005a700e718802aab00b4002a0807385000300801e01b89400240801ff3000ec480140d1984001608a19801520802803000b2c80c6089f38007003388800bc2574a00196090e4c00180817f21000714803e080220900089881020800373007c1c8010080cf1900051c8054080860f00e6c4834e0800f43095d608044080c77f00054880480a54d7d000008805840ba08007408020e700487080400800abd566250801202f2ec00680802a6d045454804e141460008a080033b0bb094801608003fb011d608024308c5800f60564fc008008111730007c480a808003376368d48064,
  0x8004fd00321080560c01f400cc1c927c00de080102b01cf70804e164b3c002408002e300af0c8094080022d08c16c80301ee75401b0197bec00da080cad9000190804608005030140dc805a08004c10357f080c008019ed072450842631742400140a17ec011e05ece0001808001cf080020903ae91010e184efc002608012b3007538801c08000952618d0805c085e03f000038802a08009a92e9f54803a0800c5b07e7508008753a000054081d07500012880300800ac173bb68804808008ad1dad18804c08241730002d0808c059fd8012c0802ff5019960804e0ad0e4008e2d6e28039c0377100182d642b4000a2ccec8000c021cc000c80800829194450802a0875b1700013c800a080042500f768805a039c3c001a080043f0df2a080221aceec005602bf7000a0080ac390004b0802608013ed001a5c8070100000d08000c1771b054018080028314ccdc800e4edbb80180,
  0x3173b00030080af2b004270800acdb42c00200800d812fc344815608555e30001f0826a129b0c00ccc6b5b4016e202448000c0c54b0006408309a90000a88006052f2c003c4013c4003c080249b0047348018080094928ed2c80c6195c30003c9c05b800260d58e400288291ac003c09c894002008004cd22f7a4800a080009d08003ad083a91000e080d70900032c80221eff900122082737f00005c81120ab5580240080544901621882400800e4b074088801a08003f5023884803010120c00060800dab051ae88040080440900a9988024083537b000480803c080062f003d38814409a080030c08ba4790000a8802a166fd400260800397047f3880180540e8000c0801d7b090680804e8cd934003a46e150004a1f46b4007e080524b0028a0806427f1c80008080421900065880460811b6f00039c801a080114504f078802e087474004e,
  0x813747000770800c0a9c71d000008806494f17000180800a5701f14080c00800185034440800c0800853001e48811008042e3003388803c080359900a090824a6ffb94008a85b7380020080004914d8688072080015d0cf3a480100800f5905346c8072b7414000360964edb00000c80060802dc500f9188092080c119005a648064080122313b6cc8048084c9f90000e482122e94a804080800a3d2ff8d88022080dea70022bc80208c43bc006c0d984c002408038a7060ae4800a0807f61008e2080380801d71000cd080a008041e7001b30800c08001b703da58803008006fbb9e5d88030080fd6f001278800c08001cd0d50c080122e17b4002008001850562348030be1ce4005a0800f7f03be18800a1c8834003201c450010e180000d1366b4c04c084953700014481260d3170007e08005c9002ab48042b9ca300036030c0c00d20243c001140803e230541c882002e260800469e7bac009e,
  0x812c4900181480400800209058ac480087aaa1c0004080046303c80480a408007090146b481240802a7300be8c806219c0880066080cca3007cc4803608000610c35808046081d13b0006e4809c08001990871a480e00966dc00040ecafc0036083f11900013880306e13d80026080a0bd0031f4821c083599b00040c8022080518f00036081400903a0008a0800a6112df54800c02ffec002e05f0e8005a080036d0721a481a042718c012a082d74b00033082281de440000e080010d013a5c800a0862d65000030800c08002e700aa28801e29b47c000e081e64d000160800608027e300fa3c80700334d400d40800d7900223481960863a850001e081e21ceb8c010e08015432a92808010080010f0269a08014056ac80034d6c5900030080bb970059d08002080013d01b1ac802a027398001c0801a21014820800e0802173040da4802e2b58b80116222a0c003404ade40002,
  0x806b890019c8804a03f964003c0801849007444800408007c95e39d48038056704002408012b302a2ec825005fe5c011611dbe000c00801c2b045160810c025e18002c0808a5f003950807608004e139e2a480f2095f1e500002080d6080564d02ce4480360c4758001a026e5400060805c2f003248815a08054fd00030c8020080467f00b584819212db70006a081ba8700012c800c089816d000024801a0804451025f908028080c0650063c08002036d1c00400814c59000114803005253c00aa9a68b8006a080b10500117c804a92f8a0062e17e3bc004e0817ed9000408802608112250000dc803441b9d4004208c7f0000e080368f042e44801c082d65f0005dc804e080009708000d3ceee01002049f0c0006c080a3870028a8802e0a5f4c900000c8024080f25f0016448230080f743000adc80a808013f9011dd480100800bf524afd4804eda668800020800cc700136480104ef8f40008,
  0x23adb800540819ab1000980801cd5400800121c0b0c002c0818e8f001ec4808801bf54009c080067f008394812c254d0c00ce08b9da300005082c403f6b800cc04a4d001500800abd0029f083e40818c350001d8800a03ceac004e080044f00e8688042021d44000e274558002808005bf00f5888026091d8400460726f0003608001eb0105fc8014032abc00281ce2ac00602b1934000c0802777000864803c1c4a3c0012080035908003a1007879000c08a3b17000060801a1ee58400362ac08000e20800827007bcc832c1498e400b208006656eca008020080cd3f000140801605c55c002008038c90064f4812aa4550003b6080047f05c68c80120807f790007d0800a020094000e090df5f000040801008001eb0256208078080116f008250801e08007db003ffc8018031df4006c05b9a4010a3a2508000c0802c390006408064,
  0x71c1b400921738a004aa08021a1015bb48010080010f05f904800e0813fed001370800a08009ad001f8c800608e5f69000030805a08000e93fef04803c080ba6100246c802008340070001cc814a0805dfd0054b082280ef720004e02e5a4001cb385540084080150b0c90cc806c049464000608f0a00014063b0800101d8b48003e01dd0400420804cf1002ae8800408a1809000030800c112b4800060801faf04b384802a01c488006c0800443038400802601d5e400e8080003b1426d4c0fc0203f4005c08087c7002d1c84d208aa26100003081dc084ec0b0002188012080e8510004648024363ff4006ac0af9800d20800377009f3c806821fe2c00180296ec00468abb98000217243c00280f9d8c00120801cb5004890800c2b5d0800080201c8003a0800709a5bd9c801e1de09800200b01a4500000880c40800d1f001a108014,
  0x1cb0c0020080218500139c8030084d7190000bc800408072cb005cdc8002080340f0007b8805e080b0cf00020480b00800ce31ac9248172080024b00ef58803808005990049e8801208466b100009480180804e3d00ce0c806a081dda10000c08006080cdf1000ef4808c84760400369504d0001801fc0000160802a0103d17c80360802a13000af880060800e8704ed5c805a08cf547000018805a080b46b00147c803222073003c632210c03820828fc7000300804a0ecb340064d681bc001e0208080014080026b01264080104795200048171510005c0859e0d000098813623991c00303e7b64001e044d90003e10484c008e0801ddb03ee08802c064d60000c080008b08000a306074900720887240004386a24006608966cb0000f0808004847000102414100054080045509388880180a09f80008023d98000c2d90d0002a0fbef4010c,
  0x418d7c05b221652800b40e4330000208249070000648036c16d0000180413b0005208000c70800529011e2d003008001f704aebc803608ee6000023780c40036080801d00cc50800408003591916e880320850b6f00016480162d8358003804242800a828815800de91a30c0078081dd5900062c803a0e1228007e9d7db4005015e4d401f83a097c019e8750300028119820000c08001b118f8888014d48ea00028082abbf00081080260803aa9002b6c8010080a29b00036c800e08a4e800100800115066ac8804208000f10701dc813a10655000be083329f000594800c080c23f000744800c080022301d4b480800800da3114f7c801e08275170007a8801c0800de5001e30803e080b3c50001548066080006d0214d881020800eb928f92482e6080015d00a9988020080146b03a888805e08017d501c1048024176124007e25be58001e0800f1760b634833c,
  0x80097708c07480043c45fc00b003f37400400233f4000c080177b26e9a48012081275b003c1880cc080014b2fc49080742da6d80046b6982c0050095e7dd00001c8052080011907d3e88030027c480018196ea80044080585b0008208016086d5a300006c80261372e80016080d1990014c480960800337080061f00a8f10102081a99f001cd483a40802065094bbc8058081770d001af4844c044b9c01a2067e78000c08059ed005be080261c8c040048365a4c000c0801a2309b98c80463446a0002608052c7006af480169d7388000202278400040800f4f01bccc8006081ebf500045080080801145006bc0802ac4717c0024080040724becc80660d2388006c08171df001180800a08009890e1f3c801e080003d8eadf080c80802ff900136080400800757c1d0a080cc080871f003e288036068afc00b0082f221000634809c03c1b4004e08004c10f7c7880340848ccb0001808222,
  0xc9320008229361c006c1270140044080146f12b054800c05aa3c000411d33c0060080062b03618c8072080016f23ba28800e080004908000c14260d5005a75bbb803b2080025101f1c481e837e6a4001c080041b23454c800c311c4c002008156fb0002148042bc02a0000a100001332e59c804a0800265d38ab8801e2c7904020481cf7c014a022e20001c0801541000fa8800c0809a7f0002d08036053db40168047f4c001414c3cc003c1449f4005a0801d3f06e980805804239000120515f40096027d80002a089e3b7000024801a61c6e800180801c2d011cf8802e08036d1000444801401f454000a080ce650001b080560809031000194816802c9e4027c08004e100be3c80360807edf000d3080a608004ffbcc58c8002025c0002e20803c0d00094c801e518600003c0801c27038e28801c2f26b0007808012b5002ca0801a,
  0x800133046384805e080089f001e60804a8cd85c0528b92f4c002402bd0c0042081e575000230800a08003b90083048030080036d3695f4814c0801f0f004b1482c80827f9d00009c8030050064002608055d9000358801e0800d3f00112c802205032800080367b8002212992400180809e6f000864800e08103630004b8801008000e5012dc880c27f69f4001c0233ac006608e860000c2ac258001808002b300ee38803e09c52c00220c1b480036080092b005a9c80563dd200008a27580c001e081c2c7000130801c0801a23002058804e2b044c0186080032b01dd9081be0f0bec015a02ca600002080064d0f25ac801e1d0360001608032b300084c83f0488d9c00240800d3d018c24800e1c7390001692874c000813154c000c08011390f3fbc800603caf0001243b22400ae08001c1008870806608000350544048012,
  0xeb584002a0482700042080489b001a0480440815ce5000ca48022080210d007c8080e408005ab00d09882c00a6f88000601f25c002808010af013fec803e0800de501aba080426c3494000401a274001408080ff001d2c8010145704000e0800b654706f0807e0803607003e7481d208003730065d08024080025706d3f880200804e2b000928800a0802d9d026d9c80060460080006087c9f100002480a808008e90032f4801208002a10072d880c2083c8b900004483303ed24400642cc9dc006e495f20001c139de8002c5d991000882cd480000208da7c0016080017b02f370807404bb3800460881ae1000054813a1fa198005a1a017402e60846f8d0000488014092bc0003a04310400780800175237ec4801e5c982000240289c8003808296b90000588082080a8fd0006e4805a653f700074059a3800820563c40014,
  0x8028c10029ac801ad3416800161619c4002aa360080006050eec0008080e8a50036d48042080ddfb001028802808018350d2c78805a59a86401400823c4004608234e30002e880300c2838003e13c6c4004e0800971396dd080b2080279d00c59480c8822d3c05623d003800de745644004a08435e3000548803026e178000a4a61fc002689e5b8001e143e1c00280800e0919eeac801203c4c8008658b994002acd1d68002ea96e240036080dd69002cd0810aa8ba740036081d9f50005b0800a084bbcf000144805008004fd005aec800409be61500000c8078080371b016494803208035d504a68081c81792d000fa025284005636b870009419603800380806d5d0118a881620853839000074842a08093ef00e16080181cc890002c0800871016c18800a08003df0162b4804208005930097808002020bac00ac,
  0x80036d016044809e0800df3016ab0856e0e106c00de0800419364db8803c080005320e0e0804e08040f701d19c802008003b926320c801e080130d267a788016080b83900024c801e08023bf0028e0807a090c4c00580816f6100096c800225ca98008808002dd1a5d88802c773570006008000c708004a901d651002a65e2c4002a081c8af0006c8803008050470115d8807618153c003208000890c1e58803408001190145b08008085cf83000140803c08020c3000e3880d24d013400fa0be4100242a84ec404420800107080014b21bce9001805acd80030509178002c05d94000423fee5400360800595013310801e080136d02b66c803c08005170184f4804ca69a64002aa4cb50002013573000180800233096940800a080a6df00420c8042080006708000a3070a89007e080038f027c548032a6c1d8008e0803611000b348098d1cc2401f208036e90004588076080cb99005154805c080bf930004948034,
  0x3341c002e7258e0005008014bd000d40802208012bf002ed481c40802b4f0072a4803c0814a130000ac80183371b4000c0800b1b05bb44801808a4413000044801c080b8cd0002dc804228870800320806a070057d4805e08005fb002b088020566de8001c8fc130004808007cf62b3e08054d1cb38002a0807c93000294803208609f7000140803a20909401ee081a2bd0001d0806c06920800288596980030062568000c43cdd0005a08026cb02c8bc8108080452b02ab4c80147efd84002e5d11280054080079f0031e0805a080605f001cbc801208112ed003468801e081045d00018c80620801d41021d1881de08003b901169481bc628674006208790d5000050804e025c0c005e04e4c80006080319f003504805a0803fad05ef08802a080025104d2748014080107b00710c802808008c3007044805ca6f10c00d8080144502143c80ba20dd1001c008017770029108012,
  0x8001a500b67c807a08002f90f27b080a20804c990017bc809608051a3034820800a18fb1c00f601e060003801fa30001808938b7000100800463ee98006201b83c00220805df1008d30801456e4a800060a202eb00001481f20806485000b0885ce3de42c00b408340d300008480445a434c00060800af1220e40801808120e9003ef0804c04e43800de04194c008a08002593618d8800c080172300195080200904a85000010801e028ccc000603461800047f7a00008a0802c77001a7c802c023524001e080709100021880a608001f7007134802c5d75c4002408044a10025e4800a0552a8000c080020b0939c08014159748007008a60e100004880260827afd000074800c08012d1050dc4804008006cd004fa48048083e5ff0001a480260801a7b002f3880422d208c00220801bf7009bd08060082d4bb000210827e9204ec05380800fbb00e00480240808b570024248080,
  0x80035f1f1f3c80cc040fcc004608884ad00004880140804d8100061080280803307025c80807a2dee540112082c6350000a880021592bc008a08d99fd00007080c40800dc9021198821008030e5000a3880e4080011904c4a0800e0800f0d02e26480420800295009c4080b208004190234fc800c0802c3502349c80c201eec0005e1e1fbc029002323c02d4cba48c000e08001b708005650139610016a967f4000e2548b8005408001bb00af70806408026c9003c488026ccaf4c0040083988d000114808608001f7008ff0807c0806845007338803e15debc01084e782c005e08008c30390f0805c565708002e080683f008e44803c02e734003e168818002402a380019c0305e801c46541c001b40d6fc800ae02aaa400502388d400340800c9512e52c800808003c7018034803408002a101d784813219ec1800300802851000df8800e4b8864004c,
  0x80074f021688802a0f47bc008208ff4003500a456002d008009f5af258080ae08025b100178c8150080063d90cd4c80a28d1ac0002e08001a30d52ac802c40cb04003a080017b02ce9880260eca5c002e0eadb000260800449003bcc80160584b8001e083a71d000324801a080027702802880640e57400018221850001208005510a257c80060721200048080675b00be5080c008004070123f0813e08089ef00300c80360808f6500022880bc12c11000100807d53001a708006080b26900087c801ecf3888020401ba8002ca08052e5007aac80263698600006402404002208f918d000030805c1219a8016c5a18c0003802edf000580800b471315e0805014d100000a0800bb90020c48264c86fac002c09875d300001c803c5e7ccc002a080062f01450080340800aa965467881220fc974002a100001d44e0008064042258000e,
  0x2b0f80032080078d31fa6c80880800779045a7480da0800ab511af40802207878c00146f3a64001c080dbeb00765c8020ce0d5c00b208002836a01588020080004303f068801211731c006608013810086c8800a03bdb4001205e830001808009fd0016208008121c300030021a70005a08026c3000ba480ac080649f01227c820010da94010272532000640807d75001db8803808131e30038d88016080c9e300021c803e030f80001c081a82b000168801808001f727c9a8803c080bd1900246080140451e800e4080020b032d50804608004450040a484a68cc58800a614e23c000c08000e3080028709af75000830851c0006080015b343978802e080006108001c12b7ba500aa08043b50058e880dc0800943033bd0807208024670d614c80ea08001071224a880540890f7700003080260801f0d000dfc80182bdb4c0012080a17500815080340800827bba8f880120829e9700009c80240612fc0002,
  0x81449d001188801a59cadc000a07d7f00038025a80002209d89a500000c802c04a7dc0006181108000608005fb00319c81ba0805cbf000f4880a20844bc00384a4aac00182174bc00900d2674004c08006f717b80c806004aa240002082ef790000f88006553a2c002a0810e71002af8801c08000b35c8ce0804a0842cc012a1007e800c80800e590021988262082f6bf00029483b40800607012e34800c0805f95014514803e0653a8000605a664001808064930005bc8030208d5c001608006830035a0804408008e905b74880160a8d12500000c807e080095f005790801a3d38c4001208001fd6729e8805826a7c8005c080068500d31080604ac230000a08136fd00057c80b008d957700001c80b20803fd3000df883840802ac500849080ce08018df002ee481ea33a020013a0800455042c6480a608065a50017a0802c083dccd000388803a080298f01dfc48036,
  0x8004190138508088c2aba0002a0805897000ccc802a37528800260b894c000a30466800445f0e10001805d22000100800e4b53d90080e4080b9b7005448802a08004a30a2d14802a081eb15000210802a27c33c010a081244f00089881c0080079d008208803e0803dcf00547481cc2dc1d4000854089c0028080055d01032c8024080020b05c34c80060803d370592e0800e0a8c4c005875ecf4001a08007eb0342a0802a080feb300067c80dc0484a40044b287cc009a080f60500010880980a9998f00000880dc0800a750135f082e208040a302c88c804208317800140eb3400018068890011408000fb010c78807201c60c0046080a43b009408811a0805d9500270c81e0da89d400140813a8f0009348078673634003a0204a8007e08008e9131c3480920213980078080062f0d460880420316b4003a08001c9018cf0821616125c0006,
  0x87260b0000b880480802fb300e8a880760800d8715d32c801e421a1000680800a8b11354083d02b1160009cc0d8d800260802351009d9c802ad106d8008208006cd510b64801426b5bc000405703c008408128e300030c80300299f4000e0327b000460807853008f4c8056080485b0057b8802a08002dd0af834801e085228002a08070c30002ec80523e5950012808000490800233076c01014e080f60d00357c81fa1254d0001cd7ea2800380807e670010588018080134f1777e88052080bab5000294802c080183b0c70548010080040903fe1c800e08f1e0007608008a500ab2480660804b490153a880860802fab001e04800a567d38001e25a31c002005cd1400360861e0001808002e70137f0802a14d14c008a517478016c080063d0058b0824e02eaec00701fd3040044055dcc022204781801e008020510016e880045824e00098,
  0x8015831ca918804c080606b00204080180ba390002a0ef66400020801073002a28801e081bcef000a8480580800053434e148002080035f109fb88024494e0000280802cad05fd308096080a829000d7480de080009701f33880440d814000240800ffd4da7e8800a080006d080041906f56500ce0801b4f003fe8800a52d3340026080df67005468800c0800053729430805810002000025876540040080008901e00c809608007370173d0805a0844c9300014485a68452b001fe04176c00124cd430003608c5a2300005480800817b99000d34801604ee88000802aaa8004ed20fc400060800e7108510080220f7af4000e7e5960000a57549c0014080438d0008cc8024467d4400d2081868000c0800455022a60807808002a1009790800c0804b1f02204880240807039005e3080400849de3000390801a0806d4f0013ac806650dc50002a2f9bc4004c08009e3006264806e,
  0xb4170800781a216800f640ed04004e08c62000220803209002574802a3fe808005a0800f530013448054cbb23c0068080050b207fac8088080006b080015d22908d0582080340f016ea8802a080013908007d300de6d00080802a1300fc6480340803d0301d394804a0802a01003508803a08004ff0200f4807808013af35d63c803c06263400148a8ee4013e0801d3f000d48806c08002a50339708052080004f044cdc82640456fc0008080f0a9000424804831154c003408039eb014d24805008015971a4904801e0800f4d006ac0802e0804ce1000dd48086019ee800760800d1307cb24800c080edc50046d4801a080135707e9a0800c1a41780064080120d182dc080f008ed4e10000608048080d711004a70806ead996c0024080658d00044c805a0d455800cc0803d7300a7e0824408227d5000ee884e808085090002a8808e0907ff900005480120800b03519ac88096080161b0c52ec8026032c90001608004fd0196a48026,
  0xce76fc003205a5e0001636a23c00080804bd9003e0c801655df280036086ead10000e4800c08029750dafac804808019a9031af480441034d4001c0800139041fc4806006f36c004208008c33ec2e080d408029bf0c0428808a080083f00bf54808220c2e0000207bc1c001e08006470bc3208064077868006c08001071c5fc080a830159000b6080062f17159c80fa0801bd1004830804a0800fd9013a8c8028080bee5000da480180cb42400020ed8c800581d6e9800980803445051928802808001a31208b8809e04f32400b8092e20900002481020817077001608804808a588017a080017f1506e4846e4989d8000e097f84000603dcd000120800209012de4802e11a450000c1c2ac8003208060bb01250c805a0842ceb000320801e18f52400580abe7c001e0803cd105fe68803e4954e4016204f3e8004e47a04c00a2,
  0x81f0d5000af480480801bc500850c800a0802eb1003b88801808001910b9388801a0809271010f5480400804b85003ce4806c08035c30006e480420bc208000e08001070354ec803c0891c4300001c801e0d06b800340452d0004a08002cf006bb480c00800a810d1434823495a6f4008a0801acf023a80804c0907167000018802a49a8a4006e085e23d00002884380800a1f036b78813e080555b00b72c80100807ea700351c807840515c0006080011b011490800c36e4180008188788000412be8000620810b83000de48060c8910400046988ec002a044fa0008a08001af0324e480261c5d40001604bf24000c134c7c00905d74dc00a20c1638003c08000a303b6a0804e05f7b400200800209c6f3a4804008068ed01f614800678a578004e08994c003c08002930062c4801402c654003402277c031408000a703f88c82820800c0b0919d88052,
  0x803b23003f5480180800b8998784c80140800aed1fc514800c08204fb00047c80d60622e001e60a059c004201c890006808002950b0000803608001670bdc5c8052080233308499081880801b410011e082140c94080024080006705a2d0824810312000e20800133080064d019b5500304eb6f400200eca04000a080e8e1002b98802608033a3069b8c80400802969003abc806e080ef270059c0800c49e1b800460802221139734800e0c2e00003c08011a5003ad8805408272b90000e08030159c8000b4134638001e0807d9f016d3c80d608026b3002e5082d80800065027680800a0800301025b3c800c025df40072080266f008a30817608a7fc02460800dd5549da8804608054a90017dc808608ba32b000020801019e84000380841a6d000370805209e78400600812fe50009e4801e08edff50000308014081f75d0001d880820802fb3001404816e08001e71b8b38807408001a3010cc0806608024d70065e48024,
  0x3837b0013c6c9fa801d00800665d576e88274080045d024c9081dc080d6bd00329881c808005d1007538807808001f308006c500b9d900064346e400580b15ac008c0b8f8fd00000480040805975004e9c800833e30c00040bafe40006084e7330001688002080055d0241f480ba080009d0d5e00801608022db001dc4803c0800e9502673c802c08013bb071dec809c2f3654008a2ca338005e08993400c67e0bd0006207a3840100019fa400960800755434e808546162c9c00120800709130b30802608000a7080015b040e35000c080102b000df480423d45e8000608aba070000348024085420b00008c803c080156b04746480520671580062077f2401c20805747001db080340812c490015a88012080b1b900021c805a08038050110d0804a63ee7c000a0806a3d000378802c103a500040084f9370000308006bc29d400c860bc440060080017b01ae9c81020466f0006a,
  0x617884008a0803a13007558800c0800bb7001d308078080044f078ec080a037608000200802f090428c08130020220001e06d01400600805639001dac804e4111c8005608038a702f254809c08005fb0063dc803c65cddc00460800fef042060804e0422040014080191b00136480fa092da8060208003cb043d8c80304cb91c00060815b230001588076080a4ed001cbc806e12e0b00010080193102a7508048083c9670003c08030bda9e00036041a9c004207a8b0003e333fec00c60800269046508802ebbc104006e080283f0c4c10801c21d0f8000ca3506000500855eaf000040804208112690001cc800c1ca71c0016223c980032022864002408002ab080033500931d00044cdc6400180803f3b000d7480483ac01400360805873000888807e096d5c0062141548007008001af0b57e8802008062a5002068801602fdfc006e,
  0x80006d080026b02eb25003012a254005a155e68001e8bf3a4007e080971500054083f6080049d0d830c83320804229003430808408005c9122fd88034089280004208001eb086de4802c08023450bb8c48006b64ce8002a270e540052080028101ec608026080092500199480100800355010a1c8006080061f00aab88008080010701319880b2025f4400183780b400a4080368f003fec803c2eed04005ad85290005207a3dc00840801a2310aa6c8012280000563ad40804a38c38c004c083901100012c802a0801849001bc08038080f2db00257080de08004cf2ae5cc803a0801ca503a860800e019d9c004608001a300ec88801a87dabc00c0b14c0c001801caa401005e93a402246084c402e60800c7307c3808002126b440052d9e7f8003008036cd0010c8803019a208004e02f2a4013a16f6b800580800be10109c8803c1057200002,
  0x8282d9000ea8801008032c9027c78810831c668016e08009fd0048fc819e2991f004380db18000cc55a1a8000808000df036e48805a080085da6bbfc8004080457d033834808c0825abf000c4c801005042400080800a21570dac8016080070942bd7880507d8f48005408005570495a08012055a5c002a080326b031dc8805a057cbc00c408108ad00012c806c124494000208001f30464b0805408002b305ad88805a08009ef01830481b4080353b024a2c800e081ff2b0002508012b73c140042082c5f70001d8802e74d2ac01500800971007d6484f4081b5e70004cc803c08e204001e080127d0479b0802408365c30002c8809605ecc4000401b30c005c1000095895e7c80340803ffd0230c4800622a838004a080092300336480828c90d0006203ba4c00360971c0002e01be7c00620800fa1438ce0819e063964007e241d4800040800823005160802a,
  0x80bbcf006114805480b644003e05a488000c0800097021080808a080009d080014b0258650048080be2500016c81380801d95017c748024055fdc002a08007d3024830820a03e69c0184080011501140c803023337c001408038c902623c800a0804be903739880080ea608008e491c04010e08039a70011d0809608019511831d480267f8788001021b1180012080480b0004a4808408021e912e40c809c445c14022a111b80008208ddc4100006c80bc08cc2c001c0800fa700ff3c815208031a90473688054082a113000080804e0f1a2c01de30f468006836d2b8003c080247f0243e0804869d4b0021a080040f07578c80aa052fb800120801d7d001d74801657c31800145d2530001c0800dab544bd8807a08003a1b4bd7c800a084390006c32098800140800665b32e50800c0800e1d08e448800c0807ebb000620802e0801a3500a9748002045f800024,
  0x8005db002b788036080004908000e3031edd001203c6680030080ea4d000a18801e2bb67c000408b674000805f744007c080008b08003fd0574150074ab6ae4000c080398b0096ac8030b62a9c00840800443034c9480b23187b0019a08100ab00328c809624e0f0000408002230298688008080385f0016d8801c030a20000e080141b04910c80d83c1694004e037a68000a1be064001a904df0002e8a2c94004a08050ed002500808808007db009ab0800e57591400dc44d6fc026c080f455002cfc81a2080007f04c200810e35615400380801ae3000d64806a080088341c52080141f7ff8005e0a3974000e080280d017ae0800a04bf9c002093ee1c0036080061100e1e0809c0beb58000409d4a000d808007cd3c0db08014083b71f000418806a08009f700729c820c1072e4004608013000420809feb00b43c8014081611d000a3c80f4,
  0x80013701b334801c0801f970104dc806e08003f500e998802a304154003a4eb2e000b603338c001c08000e508001e70ebbcd0002088f077000068803425b21000320803517000a6c8006650ea0002a080497303bb0c808a01b328002a039f4c005a91dd70003a080007f080019902b1c50032198e08012a02a57c00502b5cf4000c08087f70007e4802221730800260800edb002d5c83b82cabac008617ff00009a0800f5b020604801a08005d108f1f8801808041bf0006c8801c080051550edd080120d9374002a080051700c64880a20850bfd00006c817a123180011a0a661401ce080036d046cb0801a5fbd9c007c9db6e4004e08007451243388014080011908001b707fc41004c85300800500873bb500006880064c61a40010080f2930015cc803e0801ca30049a0801222333c00580803e77003ccc81bc46e14403660809409001d58801a08001190853c4801e,
  0x8001cd12f2f4c0180800e597451c4801208001671702c8801408012fd000d70802a9b872c000c0800d79015b0c804214ce4000340505f80020087ec80024080052901559080160826e69000174800602d828001e0800aab0612b4803835b5640004080b5ff003d7483680869a6100008c809a0809e530095a0823a0800581007f5c804a0802cb7002c6880340800d6902af30805008002390068b0817e08002510145ec829c0808d850008fc801c0800a6100273c8014652bf400280800239022dc4803208098410097a8801623dbc400200802acd018f2c800a0809f53001d28804408011f503a480802aaaa25c001668fa0000080800b93243d90800602090c005201dc400158022ed001960802291068a248062463220008204ef9c028208069df002c8881ec08005650cc6c08152080c81d001aa480701f47b4002a16774800440dbe60003008000c1d4e4008076080015d08001910f7d35002c,
  0x59210000405af4800240801c8b190f808050023420001c08051f50257b8802a080210d000dbc802c02915c005205c238002a17202c002008001e702dc7c80040800c2f91ed2c8060080ca750023ac80240803f790014dc802a081d1c50013e080020fb1d4011e08105490001e080260c1b94005e0800a7500325880620920bd7000014804811b864018c0801d410033dc834208002391bf8a8812c255b30010c08004bd00949881ac996ee0000c450f8800700800b1b23a2e880620802fed08596c80220800dbd022c2080120801a0300093c8038436bac002a0642f8000a08000c10b64cc80120800049141240800c05dc78005430df80004e080074f00c8f4803e08060110045f880a60803fbf007ecc802a08006834f840883980801181003928801e0800313019ea480880800175080023b0aec3d000602cac0001208008efae2b1480c0083ba4033807fc5401c6080067f0a422080ba,
  0x8019490078c0803e081370500155c80240e158c0064083de4300003c803608b76670000a88018080009d02c118800e03df94003002876c001224f398000c08032990316a0876c0800cf75de328800ecbe7fc026a0800167080051701a0a900120556cc00de03bf6800100b6cb800140803d1b020e10804c08005a78fbed8801801f368005a11fd6c000c022d1c001e04a2e0000e03547c0022080096b005040800c080048b284628802a064b84008401e6b40024084cf6f0000b4804e043bd8001a08016f915d60480be080162517b9f8802c081afdd001e20800608127a900011c80240802ba900625c8052080017b15bd48800812bdf80028160c38002c081058f0001708010081fe3b0000f080960469ec00489a334400b0080402105617c82700bb3540096084f9690001d880fa08001c100858c8566085230d000098809ccca790005a05d6740036,
  0x13a37000300801d410476d0802c0801b2f003ce88024080a9df000230801c08217b70000a8803c60a020003e8ccb84005803df44001a080483d020f0080580800b510043b0815e0803ae100410c842c080d06f0004c4807808063d90089448004080061700393c802c05794c00163e094000120a07b5700000c800c8a125400120805aa30024608014073a38006408000290a4250803e9051140094080102b05a4bc801a28e89800060800a1f004c54804621de000032081c8f5000104803a088a5230000a880740800281035740801c04b2b800508fb9880160094a9df000018848c080201d00bd90805056f8d00124080f6ad0002588066080038f279a44808a08003350d0908801207680c01280803b4500d11480f40d0ecc000e1c123000700ad370004a1338c4000c08000f1080013305d8cd000a025ad0003e056084004e06ddf80066084742500016c8046,
  0xa9c1dc0012af3098000208024290c988c80a808d60630000148028080038f01755c821e0800419005c18809c58a510015a10df040006080004f057f30800203355c002a0cdf18002e0800f59024234803c0800c070308048050080100304bc1c80a8085698f00027480340814545003444803e0800283006f508012088f72b00006480280801a7b0349a4800e07b28000040800b6f14524880321630ac002208044450005d08060084a7c500009080ea05cbbc01fe2760c00060080017b080044300cd8100f2080c64100026c80fa080148d28804882600801b050ef0488054080548f001640801e0829f9900025c801c0801e2b04932c802c0807a69014d7c806054559c00580802c2f00d6a480740bc45c003c771284003a08001c103087080920800a310018a48064ca2e0401620f048003a48b9fa8000a081e205000ccc80500801fb502db3c800625c53800040802e3700051080140b7aa8001c,
  0xae351c006c08006f7008964804a08129af0002d880301563c80052108a8c00242929d4024e0802b330a67f0849c080472f032dd8800608a83c100006c80a40800c9100c334801608044ad000348803011b848000c0816c91000f00801408047c3000488803a080018500cffc800e08008dd0162f8808a236c840066131be8001c0801bef01aa90802017eed0002a05fe6401da080716900ce3880b4080010f013e80807c123c78016e081db7f00024c8002094b38003608001f302291c805408007db0079848034081a9d50000b4808608437710002e082e00801591002b2080200d52200028b89b30004208000c758332c806608005a7165a80801808003d727eaf080421e09240044080251300189480e2080011b03be8081f40800dc92ecec8803c08006f10c84a080b205d81c00a20899e80074042950001e026d7c001e9ba578000a083ebab0001a4800e080042702580880ee,
  0x7ceb0021608002091315e4802808013672a85a4800eb29a48005208001cd008f1c8032080b01b001930801c01db3800d202a96c009604531800aa22058c004e08006c50a6a18803a08004cd00d1dc802a0800a850186f08030080120d0082b0804803d0e0003e088636b000074806412ba3c00260800151231770803074cb9000461114d4000c072bdc00142c153c0028081141f001644801e08009433f4968803609191f1000024808a4716a800380358a800720ae92c00a684e8f800ea081c9f700027c868608000e308003cb0112a9018c0800971024440803c06258800106cea780108080064d048678803208005bf0123c4802a080048b01f9a0800a077754000208100fd004e5880160806c29008c348012029f580026081241b00015480940451d4000c081875d0007bc80020ce1c8001c69e9700026080b85500311c802208028030194a0804e,
  0x8092a1000c84817c02de5c0300161d4c002e0250c800380801091001b28801809bb48b00000880400865b93000108802601bea40016080010d022c80800649314c00980e2964008a08056ad007910800c03b2180004080281300b49080300de0900030080226700dc50804e36b6c4007209b130000808017f51688c0805408ffc8000a08097a5000204801a085b2fd0002308030050390013808000ef9d760080e80800f4f001050800208453bf0000ec80240800a7f002e7c812c02353c00ac08025f700537c81aa2753a000de0801d39063c548018080098f07b3e48006080013d05e7b8801e0218f400022d3de800246c1ee0004c83ffe8011408006650212a0826a4d39f4007e1b24f0000e59ee14004208021dd012910801808019fd17870080480889267000050803c080021d02208880369a88d4000608000df01dd808016080018501a10c84b2,
  0x74350800aa2e652c006408002390424d48026079b20001c080059909d1e8802a59ce74002608059f500bf1880160807033001c8c800c08013ff0011348024200000b1803e480140802a6500526c800c029074006a0804645006be8802a07b35400140816c37000f8c80a208049e700095880c65c38ac004008019cf0834fc800e080003d375800800442e17806d80800f5342e9b88062080138115884c8016087f33f0000a880a8085bc310000a8801e18b7cc002608002e3098f80807255015c005ec2e920015008008bf1c17c0807408050d5000c0880464d58b400543dda54006007dba400140904411000014801e14000000160810b130000fc80207af84c001e0800eb70218a8800a080008318ec048008080125307378c801e4ef148006407c9b0008008000a708007cd01f27100127c7d04017889069400f8023984003c09e36c00880800d3d001404809c,
  0x805527000f48807201b324000c020724002008007c30056bc800a02deb8007ebb70f4002c33727c002409a7b4004c104c04001408505e700003480401b75b4000ca2248400120800053080016f05aba1007408082cf000e98805e080195100ebec81ec0c46bc00200800d8b00f69483160800a99008f8881a408001af046e30801a045424000a0ab4680032080040f0063a4800a1edfb000e0080164f0572f0805a080b58d00037c803c08022bd1148d4800604b8c800101b8e080074080076d0135b0802a2e8dfc00b208001c9092388802a0804025000ad48044026174003a08000b5080028704aef9001a10fb4c00ae028798004c08008e14d9c4080420800bf5001a0480860801f1b0082d0809c2481c800540806719010d90809008081df00025080c4a639c800420353f4027e080341300053884d8080e72f000eb88042086f0bb00005480300767340066,
  0x1c038017c0272b00018c9dbe0005a0260ec01c20800f430fd288806a08007b5001ddc80ec080067919f75c80060822979000d70800c0826017000458800a080413b000e94801e08001df080035f009799008a080010135e1ac8008cc76dc005208000d33f5ac080860800ae7087b0c80cc082a52f000454803609218f10000108010080025704f1d0802008033ad02d73080160804cfd011afc80de04303801fa9deb4404320c41500108081374b000980807808587000660ab43c00580801807031914809608001cf02a94880660801db3009f24805a0e4d68004e0804faf00174c8042,
]

theorem S0 : RSFrame.seg 52065396000000 52065396997576 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404114114105105001155411541105545154104144155155151455045500555104545144455045045140445101055105445505551141110141144515105145105145011555155145544151555105155545541145115454145155555105551544555145115555545551545155155141145545105545554555155555555545555545515555155555555555555555555555554555545555555555555555555555515555555555555555555555155155555555555555555555555155545555555555555555555555555555555555555555555555555555555155555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065395991808 0x0 D0 7627 = true := by decide +kernel

theorem F : RSFrame.finOK 52065396000000 52065397000000 52065396997576 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404114114105105001155411541105545154104144155155151455045500555104545144455045045140445101055105445505551141110141144515105145105145011555155145544151555105155545541145115454145155555105551544555145115555545551545155155141145545105545554555155555555545555545515555155555555555555555555555554555545555555555555555555555515555555555555555555555155155555555555555555555555155545555555555555555555555555555555555555555555555555555555155555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065396 * 1000000 ≤ n → n < 52065397 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065396000000 52065395991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065396 <= b) (hhi : b < 52065397) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065396 52065397 RSData.cov b hb hlo hhi
