-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065283
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:49:17.094586+00:00
-- url     : https://prove2.me/submissions/5d6d76d6-83e4-40bf-a3be-fe586ba23908

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065283. Every even n in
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
  0x9e4ad7000018802c08001010559d081aa0984dc00ba080598900377880585bb16800de0804c0d001a7c80023972c8003004ea48005408508870001d0804208249a100062c803a08001e708005f30138d90042085e073000054804a080112d0081e08034a5f8e8002a23dbf40006080229f017658803c7eaf20005c8c80e8001e17125403e208003f13a94e882c4a11420009e1581dc000c080630d00493c80165d01e000680805c6f0051508016636ce402e8a952c4003202fb30004c08071510083b8800e080ce5100697c801e08006410032c0801808c27000040d21f800142b7a2000120814065000ab4809008003552d10fc800a7a9448001e080baaf0004a480360820575000360805407f39800240800e5d0085b0803e0800fd907baac801808027d1002f3c802e0800161080023b00fbb900200796b800121ca0d40036080402b000f9880ba1f52fc1596,
  0x204300098a78ba0005a308114002808017b9044bd4802c080a03300b764801808a13e1000094825608023450017e88158080668b01e3c880180801ef70845d8800a0800125040bfc801ecdff98007a4766d4003c9847fc0012081bfd90004b8813001e4f800600800185080025f013fc9005c2848d0000a0801d9f00288c803205ea38003a0807f87000354810e08c30d900001882700696780026080019104444480403d9aac0164192ecc005a08006f10249a082ac297148006a06a1940044113a940070080ae9b00111c8018085e00300006c804a1518380024876280002e191d9c002ad30a7000620cdba400181c2d7c0088088d87500003c80c297697800400819b25001698803e3025b40022a5a96800500706880108082f86f0000688034080015b08004ff00fff1016252f1c40140a1748403460436e0000c,
  0xbc9f94000802763400900839e570001fc803a08000c70236b8803608008ad80999480420802501003048819a0805c39001a2c813e0e4428038408004c1004430801e44809c000c0801e2f00e0ec800403cf9c0012080289f0009f0808c0806f7d000238801602652c00f00808c3b00d70480300801145058dac80300e6f6400680801aa7025acc802204b7680060080b087000738801836c70800844b1a400018080095900e9d0805408000e50a86a880360800fb52846c4801e045b4000601b1b00005c0801fd30b9668802801f9c8006c0837f0d0000608066aa544c0018080037301167c803012e514000604060800a419ea70000a080055d00fbdc806608f9a2d000030808c0800c3100c17880be100002f08000430b68a500d22950c8020408023f300fc3082be08009a9001fd4803c080028d007b2480060808eff001050804a21de44008a82c508005a0222a40052,
  0x800ad90491f480144520bc00060372d0001208199f9001bac802e05d87000420211ec002608000e90335c08024801e1800240b8510001e0800e6b01df9c801208008273320908016036bdc000e08008e104a75880d60809095000264806008000e905d2ac802c08009f700fc7c8040be634400143525c4001608e65000140805d4f00e97880b4080694301cee080e208dd7d700003c811c080016100cc1480f608336a700011881da0a7eac002e08004d51b1ae8808a2ddfec00060800443039bb880060800aab0133448020080164501038485fa0831b79000088804e080f8c90002bc8070274e9c0012169068001408000bf0319c080400800b2d02cdc0803008026dd058da0800608005cb02855480380806a8d01a9bc80420801223236c20803a08023ef0079148018080013308001f300e2ed00061196700002081611d001d9c8076080165503e7c080488ba3d000080801af31bb62080400800df3001ce08012,
  0xa78bf800b408000430fec30800aa43f64005408003b90097d480202e68a400040ba5c4007e0803659003e108018235da00002032fb4000494a07c0018080016f042b0480960ef23801c40f59b0041402478803b4080032b138e60801607f014008c03f5cc00120801ee30f1948800a0ee47c00200a9f0c0010319764004a081270d00043080100d7190000c915b280024cae1b00068080349d000ca0803008003cb54b3c080041619e80006080063d3fbfc48014d0bac400280800a810186b48044080045510928c806402a99c0024094821d000024806c18770400a2019980001e080690b00c9e4816821cb4c01640804327002954808e3df650003c133c980024080049d9f9d5080140390e8002408de20004c5ba4780026833d8c021408387fb0005dc83d20e5ad000f6,
  0x800e8f51d7f480084ee26c00181b799c007802d674001001bfb4003839a9c40010026a84003cc42cb400440801b0500126482a406edcc028a8173f000f68e29d400ca080224b002af0800c0800517a98768806812d5f800422ac6ec001016bb4c003c86a204002a3d9a88000c08008f905c7c080087f7170006606271c000a1bad70007e080abc5000ce4803c0800049080011b0759cd00a808002efd9b06c802c02ded400420627b003e40dc8380004082ecb5000060802a6c3504000cb17b6c000c08021b303629480422a2bc80050046d9800780800c950014c8838e0800833010b6c805005125c00640826f330006cc816a0801271002650802e0800c0b00858c80a403e2dc004c01c3ec002c08330230008b4804608003d1065fd0803eb2402c0022090570005c08015c1000b688030,
  0x2b8c0c009ec2e978000c080097116d00080a80507b000ac08044ad00061883fe2d4b5c0066051170004c080152b0017e8800c08055630002a0801408006fb002f688016041664000e0800623016c70800a0618fc007e3a986000260802b9700442c80b20814485002c108258080004f1be40081daafb5dc00620c0cc800060ed95c0024080713300f254801208000e3037db0c03452975800126c501c0002841a80008a0806fcd003f148028a8d05c0066080206501fc50808c08074e10017a882fe0809e1700da3481d002a0a400a60800115141f908014081fa5d000b188030080071f0518c8803c080c317000e50804008069c5004c50806608050fb0132248050080684008808000710223bc8090080fb4700018c802c04189c002e08023bf0f3d8080187906b00056099946900001c80062e16980040081a7d70001f8801a1556e402920802f83001440802a,
  0x813b610013cc800c0804f81021dcc818008134830002a480d8080dd3500157c857c080038f0207dc809a080065b00e5088018089386300001880322ee1e400104d811c00140cd03530000048016082dbed0000f08036080f0d9000204806008004810031ec80020800b233a604080a80621b0008a0c4ab400040801e2f0078fc800620ad68004816da780080080263b006ad8800a0800223018c3c805a01c59000240297a8001e082e5a30000fc8030b0ffac005a0aedc8003206675401f002d0fc00202b663c01ba08234170008a081aa08005930036b483de0f05d0000c0801ead027ee880080806cb3011728800c0801cb50d6d3080280362400014224cc800049c9f30004203456c009086058c001208005c90029588062080e035001acc801e089a3ab0000c8801208dcb7100005c80660ec338000a07989c003e5b6088002a08030230090948010,
  0x801273237db0802408001eb0081d8800e0801a2f0172948006080008314e600804008004b177c28080240800137080035b024799001208006f101202480180811d4f0001bc803008002d7080033b01a695004e08073210019688060080023b0800779006b89001a0807879001c34800a080016700d7a08032080189b02dba4802adbce38006608118810002d4800a37f7b8008a0801db7010bcc8078080061f002c7c8006021558012808027550f9058816608001b7035b5c8134081d18f00008c800a080032b0857a0804a080035f010bdc8090080276b00f7348232080846500b83883600632880018041238005608c47c300001c801e022db00012080016101c67c8076b0bda0000e028894003a019830001408002691ebbd8800601d7c4002a08003050907b88016084dee100008480420802fe7004728801e0803daf002b8c806806b94401ce080abd7005270803a1d373c000601f1100060080050b03e310802c27a8980018513248007e,
  0xb71ee4005608000c707b1608034a83c7800084d3b1800ea08e9dc00420803277001450801608002b30307d480084b87dc011a080098900d4e08082080051508c1e4816405e9040046080139d003b58802417f58000240800a85001d8880fc0246c0055208083d700ab0c802c59f7ec00820801ad7085140804208d99c001a0803ba70005c8802aca19cc002808006bb783f3c8038085396300019c8052270ab0000294dfbc0058bd5c7c001408001a30a1be48046bc9d7800800804dd702b0d8801e0819d5900022c800adacb38000e080072700845c801c080052f183594800208043b50016c080c02c9540004c080026500ff7880b408009c7001a408030080103d01a3a0804a33efec012a080009508002c5025f09006e0a05dc026a7fb8c800b808004cf0711a880800800c250192f883de19b374002a123e180028080375d000c18807e365f340006,
  0x8f8753000014809a085ce4300022880440802947002f90813667fa4c01c808004eb1b891c801a0803cdf02f4a0802223c39400021969280070b53728002601bbfc00184b554c0024080a6ff0005b4805802d9fc003e08050b7011788800c29b1b0002a576fec007e0498e0002a080023b0c638c803c081dd3d00189480ee0800511006e28800e14aac4003a080085f006ac880600800bf50de528845008000b5080018d24cac900a20809df1000dec814a0800a3901fd7081ac027ba8001e020264003408004fd00402c804208285c10000f08044080c6a10001a88022044d3c0020232d9c00a80294f4005a08190f7001fa08024080580300096880600a1488001043eb5800140421d000c0080900d003fd0802808011050d3f808098080152b04967080107440f000025c7d04008e08046f90021f08302080031301611481b4080005904b38480980803e110083e48034,
  0x80010d102858801a0811da700031480060bbaf80052080033b1c51d4805c08049370007cc801c13c53c007a08026f506bb3080240407680028080074f00eda8800c0b9d00006221343c001c13acac00aa08024bb0169108028084d561000060834802f37000c808006cd006740805e01c11c002008001a501e70c816cad3c6400e60800397431c2080047919880020023738003a0669b400088641c400720821455000710823803d380001408002cf00b73880f0084c7830000388012c5600c000a08000e308004cf025bc1002a08021d7003c0c805a080074b04b4088014070550001e0835d710000c480103cc35400180800dfd19f2fc80de08020110012a8821608004c7003aec80200800623037eec808203af98003c083653f0001e0832ca65b4800120429dc000a080c93d0078f080180835f8d00042080180f1a70007a6d469c003608007bb01cf108042,
  0x80025100e460803608ee3fd000024803c0801a5104c5fc801e080015b00b880800c081a9ed000e88800e03128c0054472064002808000e90800107587ebd001e4d2a2800d4080c763000550801e0804553001b948058082008300027c8042080004908003f503cc01036e0807aed004fcc816e08003b300fb4880061b3bb4001808070f9009374800a08007c9008ad88018080187d0235f88048080c03b000b28815e054214007e08003f105cf8082340598b8004c0800ac1008e80805a080005903366c801803d494000e3f338000400802231006f0080320800d790b0e4c80120aeda8001c0800f4f3cf0c080b09843e000281d46f0005432e0c800720a29dab00000c832608003130217a880dc08087c5000300803c0693d8005c0808dc500b590806608072110066f481b40806b0500ca1480c20801bd70037b880e810ac28005abbdd3c009c76922400a802f04c0036080099b001da0807a1f721c009a,
  0x80b501000c3c82b4080107300193c832e080044f0c6ba083383e41f00042080109d0f075480060818527000be080360800cb9002f7480783231dc000a14d9f000ba5094fc000e080384b000e20801e080429d0008bc802e08008530cefb880080a87b800340803d9d000690801e02bd04000c517a94000608000831481d0801a0800977001b14804c0300fc000249ace000122deccc0028080002f0f0dd48054095a5400121b09600042a5306c000c0801d23008214804a0800577013cd081204c7fb0023808014e7045d80801e080087102277c804e080001d4a6a488072093e701000024813e4c8588002c0807c8b001f1082b02a2a9000aa5602b401ae080236b0967208044030ef8005a0801a21062d2c805406fab4007e6eb400004e08000b308000ef048a7d000c3e6a5c003a080009d08006fd01a1790002080069d1d563c805208007b509a710803c0a7bc8000c,
  0x26e18c00ca0804d81000d0880543c3c600200080078d013ba0832203108c00aa0810b7900021882bc317f1000023ce7c4001e0800779b09b708024b29e68004606faa400664f7610001a5b37b400be99bdc0003808000b508001251efbb1001e8ddb5c001c13bb1c00440802b310042a4800a08f34000320815c8b000a64801c537f0c0066080397d014118801e08231cd0000b48888701604018008219a1000204801a10fcd8001e08368c0004052fa4000c2d5dfc000c080007106942c803803d114000c04d5e4001895398c00066333a0000c0801d7d003a78806609d18c005808004819762b48038080e59300113c8040080863f002964800c0a2a2c0032091ca0000a13adb4001a080012501b4b880b4135290005836d140000e080848b0140cc803c0996bc00a208047b1000ef88022,
  0x367c40003c0af1059000008801c08001991a97308050b70c50001c0f71280006082e68d00045c807e080002b7bd3b0800808009a34626e08046080010102e6d48072082da4f00093080140863a43000098807e42f85c00ea1a2c4800166a49ac00548a2d24003c08869710000fc802c95c51c001c09342c000c080145900858c8002080a4570010c08018d17670004608014210015848038084405f0001248058080065315719481a6a5d8980438083ba9d00030881540802173003d80827608000bf01d4548030038ae4005008608a5000194802e2f1cd8000234e2d4000aa57260004a080292100073c8028082804500014480b008033ad0006f4801e0800049080009507b021000c6c19b800760bd114001808041bd009a44803603d500002a025e54006203713800040800c610095a08002020e4c008208091130025c880383f64e8005a080155f169dec800c,
  0x80d469002c4c80f80800095017ec4804626c760003c080061700295884740c3a80001a877ccc0006080006b109dc0800a080038f3aa4e480300305c400020801c09039148800472a44000420802717097dc481fe623f40004408161fb000dd8801e08079010192f480040862b1900009c808008043690063c4803c08001910141a480665563d002c408001cf08002a500e6c900660fd2c4001e080acf9004ca0800a0804705003c8480443e08b4002a0800e2700245080c402d7c80068084a2f3000128800a080013d08002ab0767c5006c02f3dc003208001070160588078112df8003c08055070008208018080179500fc708022094b195000024800c08000e90d767c80a808087710004a482a2080006d080017b021c81002e082357b00033c8020181ec40018080038f1439748136027078001e0dccec000602940000fc08001bb0e3868804e080041900ea9c8596080001d504c40803a080acd900015c8038080134502e5dc804e,
  0x8077ad0020a883c4080035f2ddb00805a098b00300000c80680803eb9005a2c80b4087209d0001248172081fe470000908096080179b00213c81462b0be800040802e5b045990803809110000400804513000a8080f2080364f001d748018059b54001c02d0e4004408445400581bd2fc002a082904d000078801e08929ed00003c805a088700b000078804801f00800125146a40062315dc0001608002b30a6f2c80d403112c02a0a7110c029a153e9802dc080029502914080120800f6b010c848004043f74006c0803e05002e44801422f0fc00240886dd300001c80100801a21019fd4800e2b883001a8080048b005f40803e08002230671848012080003d0e46208010036180002a0801c2b01e474802605f8a000040802fed008cb8802408006f1024b70800c0c8a780072019a0400064ccbd80036080015100cdec800e5000002bfd302c02e394e6c0024,
  0x852a8001a239ac4000c080289f02e27c8120080130d0523b4805a08002bd0066f882ac080063d002e70802e080007107c95c801e71b8a8006216ada4002808051a10011648038c2c27c000a0800fd30029a0809008005b38e7d0080143867580052080df4b000564807a08103e50001c08006358ffc004c080ff400540d3ac400240801aff0fb634800e08010f100a570805e0815ee90000cc802008064f9022e64806a080000b08001251c32c1000203e2840034100003b080010f057c85027c08423a900003c814c1b3944024a08112a500081080560800f7f023914803a3d18b002f608001330337fc80400801edd001524802c080aa8100254c803c04e6bc001e09cc6d3000008804608024190b574c800e81157000ba0988ac003412bcf4005a081c46f0001e080121e075c000c081f98b0008348030080146b000e34803608019a3000ee8800808175330025a8802a2746fc00c40800c610050f480f2,
  0x80180701a89c80300a896403ea08019970a34808384577768005e04cd0400060801b83002a30803008020b10389d080180802b4b06dc20802a45cabc006e1111d000a0080160f1a3370801808000672e78808020080222b001040800a954a5c0048daf9c400020801b73000c2880d20809c23002b9c808a05bbe0001612321c00129d61d00030080bb00098080009703f40080302e5220000a51203400780800371004d1c80260801fa50015d080a012a7d0059014e3f000603b9150002408164ed001ee8806c16c07000d00c0030002c0800de53ba9c88058238248004e09128c700003c8044080069d01097c800413c7f4001402d66400940baedc00200859ced0000ec80100ab300d00000c8018080c82900015c80324735b80102080041b0cac4c80d60800a1f005448814a080024b08009d9006565022208004eb011a3081160802a0109b344802e,
  0x7665940018736a3c005a080067f390d4080040b0fe80138080103f06337880c2099d8401c205fec0000a08077d501aa9c81d60801169004700806a080002b071454801a0e1c08001e08088610041b48054a8650c00060da048000a0b322c001e08086a70052f88020037d1800f608008530756bc80a608131150009c08006080035b0c2fc48032149bf000d008037f102e5308006097505d00000c815008000e92329a48036080120d0f19f880060800b3f004e84806e08d59000360817b0f0000f482f461e284015c033afc02aa08000ad84387080780801597076b608062085a647000034805a02f9d800040800175080040700ca2100120800d01002634804e080092f013aa08024080051136ab18807805cd18001a0800ed500fba4801e08009770d9508803a1bcd8c003c0801231006834803e0802c8106dab080580824ddf000060800e0806fe900298481cc08036f700044480740802cdb0a32f48048,
  0x2b580005e1000097074e2c80086b411c000a459660005c2cbaa8003a0801d710010a481b8080070963d594811208005ad0206a0831e080582b018f0c842e3db0e8001002a1c800a4080ce15000220801c18d0f80020130f78000c065b9000540758f80022023d6c00380bda3d7000004803c080a7650001dc80640805d0500027c800c08f0ac0012080029508004a901a7d9002a080010701a9dc800801c13c00720800af1041290800a082af2f0009e4803c080169f00df74809208019a920e780803c08b804f000058804c3a08f0006c080b1d3002e0880200801ea10012b880a6080009d0eed04808c08001e711a38c807c03cdbc01fa080e1ef003598832814f7d801dc55f700000601cbc4010c37b1d4000c0c489c001e6ee4e8001e08000e52e6a1c8026080235901d20080240a36bb100000880b80803b5900040880320801d7d0861448004d89954005c,
  0x8004a3a586108048080181d000e40800c08261110001f880060d5bc40054080026b02fff4802603dfd8006008017b90347c8804c080033d06a05080600807d77000870802a0801b2500bebc800801e10400160800067026400803c4f0908001207a544001e01c0980026073f94000608002c51879308018082e1ef0000e08046080135d00318c804a0c60800042080008902f5dc80180803367062af4803008ba60b0000148004082732900087c819e0800709010c6880b6080cbe9001cfc8214338a3c00622a3cd00046080004311d5dc801202e92003ec03dd68001e0800ce5866a4c801c08e9f7d00003c80440c98b40028a0eef400660784b00032d882cc00460800013d63bc0c0020c3e14002434dda4002403e104007c080214900a02c805a080080f01a700803855399000060801d9901e58c80780802a8305495c803a08e2507000060802408003f5049c98802c,
  0x8011c500197c80100800d3d2ffe2c80080831c21000584803c49b50c0010080b0e1000144806063c0540002025eb0008a2b2bcc000c8e5c44001002991c00060680b8003008227a5000468801e09aa64003e080062f478c0080541aa1b800600803b9f0016e880c6080475d00098c8268080017f02183484500824c0500054c803013f59c0012080018508503880020818a3f00017c802a0424c0001208083a700053c8082063a38003c080155f002760803c08016af0245b883320b7d4c002a0800115074b30801208a9dbf0000c4806608002cf010900803402f35800486de588004408000b5080011b0cba810006222bfc0018080038b181b34800a0801a2f02dc90802a08200b1000f54809c075684003e080035500cfc8803c0805bf1001390801e080030587d8ec80120936700052080aabf006bf4805065a13c001e0691d0051408000e9244cc883f8080034700f8a88034,
  0x700df0007c30c7380036080219502244c800e05cab0000aa2bb8c00480801999019284809008026ef024834800e0729d0003a08774a900003c801e080005308000d3030841003e081460f000b9c801008002f517fed480aeda8f0800320389bc004c08172790003cc8018080e74700476480f6080003598bd1081dc4b6b38054aa43e1400367a029801c209917cd00000c801a0392c0001808332290005b080583777600054080424301f698802608003c7345734801e09cd31b000010801e555814002a0805e13001520806008003470867e0802a01bfdc000a07dd78001211e7ac000e08001f74208a8806c0814bf30022a0801ea85bfc000c0800e6b044bf4802e14efb001da08015c503fec482b8094f5c021c03c924028a08000470b8c40801808007e10779f08094080160704bd6880200806ccb0003388036084e6350000ac8034080112d001464800e16eef8001e,
  0x8001c10114248042080358f001308801a0805eb7002bfc803c03ffd40012403a9800160800185975aa480ae080136d000ea080a408006a3004798804008125cb00181887860805fe700ee748038507d9c003a06e6880012081ba3d000384801208004fd6b53e0800e0800f5b101614800c0809ef50005ec8072161de8005e84272400202522fc001c080555b0027b4801e080006708001250aff990020495ff80112080690100342c806e0800c9d0c8e48801e24811c002e05a300003008002870262e080260a154c500001480125adeb0004624bed400480805437026cdc80aa0f8d40003608001d309f3148046072378001202ccdc005c23827400be081fe7900009080a408001c1080030500ffb9003c0804bbb000b3080060812e7700011c84b00a507c0342a74bc00022024954003201e2c800060802db3004924801812df94008271b458000c091d400038,
  0x20ec40100080022d0189fc817a0803865000a9882b80800cbb07921880e0317e88006605ebdc002808000fb02259c80188360ac00560801afb0e2cc0801c059d78003815221800069d975c007008017ff00105c801403b804001c4da95401046165d400a8099efc01da758bc0003c08000a708000ad0153f9002e080283f0b370c80841f94c4001208004b100b3408038bf2670002208003057951a4802406180c0032080281b000620805808003010659d0810408096fd000c98831e082090f0013c4801c1d93940002029270007002b8f000ba024d8c00020acd7800ca080026929c18480660805deb002b3881f20804d8d0268ec8006080154106070880202c3648002a1e5d1400b207a67000d408003d10a4728808ebaafd40008137a4c001004b7ec00780801e170046bc803208199450017a8801e0cc1e40028,
  0x8038c900820c80960802047098b60803408018fd040d58800803af78000c0800655014ff08004080030112598880120801327013674800c02b65c0030080017f0196d48008ca36f4005e08009a303dda0803c0806971000a6880321407a400300801357018afc80882bdcc400360801d7b000828816475b8a0005e0801e490008dc80d8080683900057c802408047c30045e480bc08001750487cc8124080385f00087c832a08214d3000d68830c080062b1c1b8080e404c8a80032080160901a8648006031aa800520cd62c00020801499006da0802a06c8bc001803f3140024020d4c0078d2eb7c001897922c007801ce4c0006080442903269880400335e800560801cc9004ae4805a0805d5b000aa8809a048ccc00480800d79005d84833c080234507c83c800c0800551012f84807a080207d073f9080120805c77006874805408002f9008b3c80581d8b3c002601e6b80036,
  0x4ce280030030d58002408005090f8530804208205330002e480040834c3700057c802408210b500102c80800801a4d003f74803c9789bc00040837c7f000054800209c951d00000880400ad6280072081140100200480600d2ffc014c080012500c88c8030080005308005950432bd014a0800883002578807008006d308b038815e0801597002f4480b40805d1901df74823ea0d6280068089ea9500005880040c0b1000420803631029304802c279a3c004e0801f1b089738818408001a300a29080ec0801a6b0280b8803c0805b87001be0803a0813265000eac8060085af0100006c8024080526d00f9e4820c08311400dc080640100357c801e08779210000d8807a05260c0004080faed005cac801e3cb5200018080642b004ad08018053100002005b1c0003cd218e8000601e334005a6d2ce8001c01abb00074050d880030080031d00821883464b468c01f408003f5011c7482c4,
  0x7eacf80074080003d08000d304a60101a804779000180800377020280801a034d4400100bc28c000e080042d1a43108028080bd9d000cc0809e0800e35019b4c821008002c501f50481ea081195f0002d080a208003b30146ac803c01bedc00060a61b8005408f57bf000060803801c5100054080065b01e518822214545c000c08016bd06ba1c81da08004c70acec880a84aa1e8003a080e2bb00362480662838a8001a08007e14acdbc80240800a7b5a200c8040072e4c0048035b74000802c974000a0800bb9002538802008141a30007a8800a080059f0034bc81040611d4001c3bf7e400725cf340005cbd527800045ecf80001808000e94db8308006080043f68afb48036c547f8003208000fb08005110114dd00ee01f24804580d9028000a12f894005a26c8e0017476f158010208003d700426c8020082d341000124806c11ad4c0012,
  0x80204d013b50801c2b2f1800380805a670003c88024100001744d680801e0800359aabcac80cc8e153c003c071c54004c0800af1007ecc805008007bb007e0481b0080a0b50008a4824c0800373024e1480ac0802beb00176480380c5f9b5000004805a8d1a180010d8fac800360f2e5c00020800d85611458803a0819bad000a2c801e08cec1d0000188072243ad4000802399c0016c88998001404b20000060797e400f60801445002348836a08ca6c00d877283c00121d3160000c0800313010f38802c080011b00e23080ca086bf2700003c806e4dcd8000be301ca403c0080f35f001284801210000f14a8aa08014080c8a100021880820802755015204803808035810036a4800608005b30ce158807201bbbc0012617ad00030080389900091082a0080155f0243508024082d1ff0000888016080009d03d3ec80a808001e7a9569c809c0365dc005608189550002088040,
  0x5c33400481bc02401801292ac053c0a529c0022080dd690009a88032091632300001c80540800e2f05cb3c800c2a32b400280b286c0006082578000c48d1700006133074000e0ea42800780800427087418800678e21c0016080079d004ec080bc080018d08001b7023a390046083aeb900009c811c06721c020e08bea4d00001880e60800fe900551c807008226c00123df398005608002e39e20f4801c07e0e4001a08027e3000e0080b8604ad0003202a664049ccc069c007ea811b800840800851a739108044080491f0053a8800a6f29f400020800c9d004150801808007611a3d20805a848c8400220804c99001a8880380815fa300024880ae0801807013094807e2d54e00010080018501eb40807808011450618f0808a083091d00015c80960800bdd5b0110807e13029c005a0800821033d2083b00831cf3000800800a8527ec003e,
  0x80003b0800059254e690002080022300c364801c081a5cd000204806e0bb55000180800cf7189e008012084a3a700008c803a07d53800547ba2c0007e0800239080050b00a14d0258082731d000444805003ccd40136080ea7d0003a8801a0800067080014b0ab2550058165ccc00d80806e0301de7481260828fb500013880621512c4002a0a461a9000010800601cb5c0024a0a414006c075c44001608002dd0078a8805699affc001c274b84002a0801ca5006180803c05962800fe080951700057480be0994500068080406100a940801609dc7403f208015430036b082561ac79c000e080e7f10004e8800a0800ce5018dec8008cc38b4000c0aa6bc00120801e01089a08805408003c75d3ce08012080028318c214803c190804005806d68c00b60352b8001008077f3001398802408018430011408024029ce80062080214102d784800a08001fd03306080481f9410004e,
  0xe6984000a080127102c64080d40800049458ab8807e080854b00058c80760801d2300129080180803b9b006a80802a08000a3058e9c801a080183522cb58800c0384e000160802635007a7c81dc08000e30188e483de363440000c0811791000808800c08012c10d8a3080641d7168000604f3440054080164f00105c8024080002b0e26bc805a04e318001e032514000208002e3047618803c080005908001bb31162100960804f09024a94802a480a60002208f9ac002404aff4003c080705100144c809607f1100006080325d004704806e0801d710042688064043f8000fc096a20d00001881560800fef00a59c82309704cc021c05eaa40028ced56401ca080025101e76080300800e3505230080403b1a800072080081500d35c800ca463ac001e062d18006c0800d3d034770803607d31c00b0082a5ab000a34802a02e450002a080060d020554814201a4480018,
  0x8009856b13c0801408034bb000e78809c04fd200018080004703e51083c6081e9bb00032c81786245940012080119b002790803603c45c0048083753d00008480b0080260f0143fc80f0d3fd7400fc08eb64015601c99000e2acbcb4000c080877f0002ac801e6f64f80014193010001208022f700323c8040114c3c0014080531d000df480583e7e94006008007d307a2bc802c69ea7c00343a33a4005408009a31da4bc80180801b5901940480b00ce38c002a0286b800de0806817000e3c80520802861000948806008000d3080017f02c809002a1bab3c010a08080230023e0802e44f904034e0e0628044a0801a890035dc8048761c7c0014080047f00a5dc8012080094d0bf4888006083e50700004c803c12c2ec0042080061f010a90800a1bad64005c0800ed5142504811408c114002408036d1001714802208002dd015ab0800c0800617344fb88002,
  0x800f1710c83c803c0800db7047a2480f80813f190003ec842a27448800023ad11c001c08131c500246c800e581140004c4da5e8006e08000c79d4204818a097ff8001201e474002c08666910000bc80a608009ef001d10801208001d32c60048068355c540052080963d003fd88014569630004c350b38005008126800f008105490021e8837e9e24cc0022230ad800aa08009a9006674800406c24c005a046518006c96d110003e042d3401d80800e6b01cfa481b81f6174007c09da9cd00000c8002080738d00309880cc0803e09017bc080060c9bbc00ee08011810021d8800e06d244004647fc10006e27e60c003408119750006e4800608033ad003a2080360b180400b0021d5403240800c11254134801c7db5b40060080075700c44480ba080137b03972080080801ae3000a10802e08265cd00033c8024080027700f7a48036,
  0x800c112a56c4801808000df0f07d4804e080bac10009d8800e01a41c0060ac441400b808017bf048d2c8068051704004c01a58c00145ff134001c6fc99c005008023bf000674804608395b30000a8808c0a8310000c08001c90570e8808261d01c00088d6d840012080004708001d348b7a1018438a2280020355e080444080bee70021b0804808001a500e800802e0800e4b001b6c800858949c00420800265059950800a15233400260804261020810801c0800239017ef8806608ad740096023e80015c02032800260803e1d03c614804c249894001e08257b900010881160800d01537c8c8034425724002c04a5e4005402c2ac006c0801a23103a74801c1a622c004a08079af003790800a08064210017dc8006cf94b00032080132d15c4ac801e093d4bf00001080780700c00006080033717167c82383c7a7c0132080004f08000950eaae10006,
  0x80019102541c801e0800737318180800c082b6db000078804809a968002009588800060803637002e54802a08027c5006ef8800a1b507c002a09309000180808e1f000360802008049e701c8e0800a50876400a8080062302049c82c0af793c0024080078b30f254808e0264a8005408017d501c35080900800fe90019b081500807f6100063081f8553140001a0e9504005a0823d8300008882683ae82800480d98a8007449c610002a08018fd01cf0c800c0808843000364804802764c006008350a500008c805a0800ed50037a0804008019a90046e0812208bd44900002c80f008005ad003cbc803c0820fdb0001fc80d0086e4fd000054802ad51f50001ab616c4001c08015c1000a5c800c04c89c00722a6198005a726e640018080002b080010f05eaf500f05477940278669acc041214ed10002ac20e4400187cb7a40020080014b4e659c801c,
  0x803cc703007c804203f9580004080085101a2e08032082a20900005c807e081370f000140808408070f9001bb882a6a5175c013e2102300028087bc13000120811c080046900b638812c088672300013081560800a1f040b34803c01a9a4004e080803f012190802e09657c00d2080035b139ef0807e0740dc003c1f5984001808000a3c59a0c801a02aae8002e2bd3c40078080242900b7fc80120800cbb004f68801e0803c17000f84802c02da34000a08017f501db208042173dfc005a0801cb5003378802a0800f2901575c80865e8a7800b87cc03800540922bf100003080c8d89260017408008050edd48818c0fb4a000126d8f8c0016080f4210000f0800c080038b0bd13880240815bab002970802a0d3e3c001e12fde0005408098a70003a8811c11c90003e413e5c80120080850900180880ac080d40f0008a08026080653f000f4c8012084c3db000050803a,
  0x80033d004944806003642c00385b346c01b408027b300cabc80c628c3b00176080657d000af480b20804903000960803e080156b000c8c8070084cb6500033c80bc03138400a008040b100f96c80140803e65000b24804854881c0186082a80b0004488018083dbef0004e8800c02c380001c0df578007877947800aa0818a8700010c80f404dc34001e29eda00006080181d0009e48006081b79f000198803c0840bcb0001b0800e0808663002be480542122fc00281d214c05dc080427d0125c4816e08a42d900001880420812b350006e4802c080259d00155c800ca2513400b820f64c001e208b78001a091b7cb000014802a07fe800096080003507f1e4802a08567cd0001008030b0672000885a231000200414b0008408054910106d880660800185013c34802e2c0e2000bc082f993000a58800a080c8db00230480240c64a4001a01c0480036,
  0x802e190041b0800a10347c002a0f38280050080051500b8288012c890e400340c52d4008c238ea400d8080020b023b548064080014b08002090453e5006e40afb0007208003fd0055cc823e2f3670018627006c0090a55d3c01680d76c400c81e8b0400060800c95008918801e0801b5500297480180801ee300570480060801a6b0a4d20800c0800251009808805278f59400fc0800a63028c7480360803d37052c808110914f60001c080cfb50017b882c046580800060808fb90005d48010419334002c06f4cc007c03e13c002608002231f55e0801e0848e9b0003348046080005919b79880840870235000090801e0c1374018e08fd933000028801e0800c2f00143c81080800c41001c6481d209cb58013408ec6ef00002080340800bb70633a8807203d4c4007e0800751067278811c4d122000060800dff00b0cc801808001b107f99c80e408009a9001dfc8064,
  0x2992c011826256c00f208001cd00bb588048ae31d80010029718004208005ad04da24801a0b2b1000a8080003b0a2500800c083ad39000668800c0800107019f7080480bb5400010080011519122080360800e27005124803c6f9d1400082331ac001618270000420802bf90642e4802a0801a03006468803cd02ed000300800ab505d570809015abf0002c2593e8000cbfc840008418d958002822ee28000604c8b4005408026290019a4800809c784019015bf94050a02ffd00030315c3002ee080040903219c800608000df08001152f8bd9003201fb64001008008db0eb17c800e0804d51006458807e8ff714002a0a966d500000880700ac5d800448f2d50004c0800f7f00169880421b4494003208e43410000108024080079f0210e8802a15c7c400243c065c00160800047080008b0c60c1006e08008bd007864802a,
  0x805e8b0016bc81f2080090700e0708132080023b0788f480c6080127d11ef2080149d8338000c068fe0005409caa83000008800a08000e9103d0480021226e0000c210448000a082b0db00015c805a205980009e5c6e94004eaf6858000c080084100343080cc16d7e800b408086870145d0803a08010f30b39c480140800067057754803c080042d7d4af480600829e8b00016c80ac03aaac014008079cd00107c82b603f1c800ae08001c12059d48002069668004840ce88000c08a5d6d0000b08046080a56d00068480420803b0300f960802616c9e4002a0bd4c0003a08007eb02d80480062ef7400006a04c0400080608d4002408ecdeb00002c801c080f7ff0053c480440804807000514800a080059500fe8880080810d63003ec8804608ad38f000054802c080228700494c802a08036e9001940807c3afe4800480317b8003208448990002448022019a700662,
  0x80205f0044bc806a08003a9038850808c0aa108048008069970068d8805408002ef0143908024345b98014e081a3bd00015c80540521040048032eec005a4952a000020800b7b019774800cc11fbc00100854ca100003c8030081c4ab0001bc80921fdde0019e02cee4014e4d73d8002a3d938c004a0d2ee000180800c11006c5080100800d8b007290803c08001bb318d3880de08009a30b250c801e0448e000181e0930009c080015d00bb0882bac1237c02d00801bef06e9a481801e34dc001210bf80005408004810045c880287c65180072080812f00039c802c05edd4000a08073bd0004f88012080365904d88c80020c8b300034088dfc50000a88036080044907c46480060896bd50000308014080187d001b388094080055158f9e0802a0800d134d6e2c801a080bb270002a88036141c64000a0bf89802b208026ef054a2c81981ce18c0288,
  0x801e3d000bac800801ae540034093cc3300000c80cc081975f0002dc803208028f7005f38804c082098f00060080d808000df080016f0c43b1000e1340a40064080d5c700057c802608002a1109ba080d008028210007808012080f79100054c801aad5a08003c0800b110074f080240820eb70001b8807205af040064369864004408371f50001dc82085ec59c01a61f661800720806ac9000a4c806a79fda0003c080048b0540188018080399b0004988114100033505f010804a031e1c006405396400740801d5300153481e608005a73daa4081ba080056500c21c808008000d309b74480160b082000141b7b68008465bbb000102b5750001223208c00a208000ef080010d0163c9001e08149c5000e4c804e08000fb5ba790803e1dc7d40138558f7400820809f610095a080de0820c3f00027c802c9b05f401b43523ec005008006d31b46248040096b44f00002480180804eaf00081c80c8,
  0x39dda00014caffe80030080048b020198808e0803f59008b14802a70792800b408004c1568f80800608010870b1d14800208003e501c1f080340800355015738801e1bdc8c000808008cb001ed4800a08008f59956b8803208095750008a480b209a560002c08008270062188040080565d00109880380801b25000cc8808a080397d04b4ac822e0803ad50015b88202080e83300011480600800265007ecc80180800df300197480302b94dc000608054fd0029e8806008001f7009378822208009ad01d84483aaab0af000100800cb50236108026080158300f0bc8012becb20001e0800259219d64803c08150c100076c804e507590002201e27c001e0800d8500123080022123e4001e105ad00046080c4c900144c804208020fb01a0408002080010f080032b013c6d404201bb180082080031d01fee4801a045a0000640c013801280b71d8066a0800fa7003ccc801aa193600034100002f07e1f88036,
  0xb14c500042080004903d4dc800e0800419029330801c080017f00c0d8801e01c1dc0020070ce400300800b1b01bb9c80ba089355f000038801e3edd4c0004b542a400de081876f0000d881d4054de0007e0393e400020866d3d0000a0802a080033700617c8048092470500001c806c08555950000f480820800b8d00afe0820a379c8c00260803d0d041300801e0801d750017e48012080016102b2a0802a3653b40030160bac0012080078b1b4378807e18401c004e0801613006250805a0807cdb000fc482c478404c0022080006508000951eef71003202f824005a0973e8001094a778001e2518a400a224cf18000609f5ea700000c804233aa88001a05cbac002a08000fb8ab2a080280893a2700003080440818080112b461ec038c02428c004808011fb001bdc804e0e7560004608006c500725483aa01e8c000545e7458001c,
  0x84bc13000030801208019a300930c80140607c4008e08052c7000468800808324b9000478804608bc3e700006c80240254ac000e080066500ba38805808010c122bac88062c4c7bc00d8042c1c003a085830014ad31e14000c01ce240006080657d002f58802c72e720001008003b3036d80803e464af400240800a3115d77480164229d0002c08007b50165c88580080024107936880083ec58800220805123000d44801e84e2380044301460001609488f100000c803208000a301cd5080be99b094000e0a1a5800160800e594803b4804408000e301c12c801e080017f02c488807208ade400ac08002c5c565bc804a0800bcf0032d8812c2a43a000c00800bfb333ce0801e0801ce1008714801c01a6f40042b12dd8006c082737f000210807e01b30c0084080078d355f5c802c08002ef00b29c82f20f405000de0a8a5c0216a0cae8003c,
  0x2063402c00801cf3000d3c801c10328400e61d37a001ae0802089001e0c81280803feb0029b480a2080125f3162d0800c080013700c8f880120f062c003422f5e4001e0c393000026d644400face875800fe21d9ac00480800119675afc8064096a8c0018080079f2774ac80060243d800080c0c28007c08486850000c0823c11e4a801729dbedc00120ecac0000808000a7016490811808000ad6a6f8080d4245f08020804606801340361a0005e08818b10000fc8038053e940030028fc4000a08013ff0054c0802a16533c001808181f70001d48012504c4800f2632a5c004648379800500807fb500053881000801fbb034ff8802a080114731cddc80c802c4740084091b44007e0865600058080049300e8b081b004af1003c808595c300008080ac0800b990263b881b20807e9d0002ec800a,
  0x8097c3002c5c80240910ac000c3d237c0022b9538000180803cf1000450807e05190c003253bed00004081231f0002e8804208003a902ef14803c08180490009e48014080220f0234bc8054080609d005e7c80100802659002b7480745594d4033608024170108f884908cd13800260805abb000b0c80340b6f1c00bc281f6c001012300c00cc080078b1d91e4801a7e4cf00010080229f060810802c82dc08000408026810007b08084080148d0511f88014080017f10b440804608025d900416480780801e0b00855c800808005fb009034801073fe3c003802c95c00360a008a9000008800a34c7340012021000005a08683bd00017480325ddf28001e081ca6900167c80a20ac01800100827347000168814008018d103635880344cafa000b66ca7bc004061aa3c002a0800b15a6bc608036180654006c080055100a1348002637028015a,
  0x2d2f00132080f017000a648034264da4002a0c2250004208001cd00ea24802a0803e2f001c08800c08000a72a22808044032d5800d00804dcf03a09880ae080288100354c8030080012507115480064d4c3000fe0809bcb00692c81fe080dbad000688812c4b9ac0000a080040f09e8148042081d8bd0002288014080015108002090609810046080123702e44c80186ae39c002a1e59d0003c0360180018080079f006a388066080021d18eebc8008086b35300002c802e3aa850006008076030031b080aa3f820c0004caaf34002c514b94000608e4b0001c080170f0390488012279f0c00360a4ec80050080011b08001670609390076056214004e0983a0009e0800dab07dfe481cc080a673002844837e042d50037a08a5e27000074802a20cdb800242f7c400054494a8800221c9f2c007201fd7000960815b41002784801202f760003e,
  0x7783c400e40806421013dbc8034022eb40006080091d007a70800c08031270009d8801e08fcf5500003c802a03bf5800980800a9f03b3d8826a080c6b9000ac482dc0801b730012bc802e0800e275b9d70801e080004908000712b28ad001e0801b47068628807208016cf03975c801e0800d3d011d18801850a108001a080ce4700025c80d67e79c8001808005db02ce68805602b7bc001e080006d08000950b66b100040805cbd008988808a080276b010dc4806c080017f015ad480486f82a40026080226700aca0806a080836500048c8018080036d04551c803c03b58c00de137298006e8c3d2c00a80823417000b3c80b40ddb240228227af402700800061027184802e666e5800bc408650004808012c1028640808217d2ac001e29f4000054080015d080021d042f4900060807d75013e0c8014080c9d90005148070080074f0022448074022d24005e04aca0002a0802605003294807809aa4f700000c80e6,
  0x179778001208007136342b480140800517028c1c80305f18bc007c0800c890043ec803c08411cd00048c80501843840178303924018867ca8c0012080430f002ba880100749e8005608085a30005b480460800b9317d9f0809e0210dc00a0081666900017480180825abf00041480020476c000429d538c00660802ccf004670802eb68704014a08101810001808282080c34900378c80d408007cf13a11c803a0800cb30389a080803a5da0000cada778005e1061dc002c50a85400700800be9006144804a700840002e19466400bc02b1b401b4026d2400ec23c044000c08136490010b4803008001c9033a0480480865f6b000034807004edbc01d0100004781204480220859575000060803e63c014001e581ea8006a0800cf70a251c806208ac6fd00007081380af1e0001608001cf0c1a4c806008069970004d48020082071d00008c8264,
  0x80002508001e7ad3d9d001408003f10544fc801c71880c003e08053ef01fb58817e52ebdc04b28afb480114080058100bc2080840801e95002c788012119824006c0800233080033b013dcd0004033cb400300806e930059c480d402b10c00c6b0d100003008000b55c8de080240800fa7001c788040080028306b178803c08030b9073f20802a0800aab0fb2d48018080089b00900c80601da20400366aadf0000808003290076a0800c1b9cb80028080006d0fc348803604c1c4003c0801ddb0050c48042080044310e8108054053568002a30eea4001208024b5002f10802a03384c00480801c8109147c8032302af80246080023908002ab008bcd00dc0ffdbc00360be998002a080016f0887ac810808096d100018c8092561e90000ac47bec000c080a7ab0066248048080030536f2648072b21670023c07cc18016c08000f108004a30414c100a408c51800f6081c18700046480b2,
  0xc1c6e1000004802208054a9001b60808608031c30014cc83a004679401740800dc700138c805c0821d490004348004087f949000174802a0801bbf0027d880cc080083f164340803c080283f000c78802c02ecd000be42b60400d40c0ddc0036200b6000900f5fc0000a1175ac004aa258880066023bdc006c0800049080014b0e592500961cddb8008408dae790000408012baf6ec00b208072a300043881a615fd0402280800be9009df4801c08006f104577480660800d4f5e150880067d2ecc008408013eb2cdb04801a081abe500025080640539e80032084378700005c806a08011a72016f080260c21d2f000004804c08005fb1a139c800c2d74f4000e08000d30af5e880580394380042086ca2b0000fc807e13c5a8000693c27c000e4915a00030084d407000080802e0a4f70300000c804208011d102e7a08144080043f1afc5880d80cfe5800ba033b1c0078,
  0x8e4041000028801c023a90005a080635f007df4800608030590088b080ba08038210233ac8020020144001c080075712834c801e074388002a082657b0008f480ba0600c0000c0801b550423d88002080062b01747c801ec1d0d8003a0801979015144802a0269a00032974dbc000a1f6b18003c0801d3507d97080608bb9f000b00815151000fd080be08000fb036bc4808a9f8e800570096360005a1384bc00140b90a4002e0800ed105c8c88026192c1c00160801ef7000a5080960800a630fe5748032080013d0438a0802a06bc14001e080743900a27080101239900048082279900096080d22cd24c015e0800281005b4080780806f7d000230802a1393e400a8080047f1a5cfc800a0800335080061100b929002a01b54c009e0800e2f0101088012080556f0072dc805a080808f00e530801e0d99b4004c08000e908000ef01c6bd002c2c2cc40130020a840020,
  0x80069d0025f880120804ed1000e34805a080007153e6808002b436ec000c0858f3d00002c80520802ff50009c080c83facd0007ca39248040a5722dc00dc196a9402185e1ac4006a08000e50347e8801808023bf01294880140801b2300e7d0801808004e1016720804808005270cbb70806c82abe8001c080092353fac080680801a3f079030800a6f755400420842ecb00016880540b1870003639afa400724fab2000140803f6503f4b880420802e7f00186480ba08007c311bcc080c408663e300016880440cdfd0061e33d624025e0f1f180030080830b00078880720800dd500ccf4801e43e538001e050e64001008106bd0004bc800608006a300b370802c080013708001b7030f690010080406d00145880300801c27000b88807813bc7800500800b8d9e8da8801008023c5066888801e080006103855c801e03b490003c0efb98006825ed18002a08003a904b6348006,
  0x8023dd02a2e4846217ab38002208004a934f344803008005bf002d84800608126ad0000d8802a0801625000f3c80540801ead000894802c01a2040046080045d1327f8802a033234011608002410062188018cfc57800d0080007108000a701f339000c0806e77000210801e080422f000a748008080033709cdc4802280eaa000560513c400160827d7900049880140c1e200052ab774c001a08018c1010018805408005ad003a6080fa08001b108003c700e21501b8077174047818339c0048080833300b874806e04ff60000c297128000627070c0046080017502f9d0805008bc3000cc08009eb0106e880c00800d55049258800406777000200800665177050802a09d353300001c806408018e503e39480c0080468b01a82c804e0801f4b003e88803808000c70800683018db9002408018370119c080dc0237d800300802db50010f88008080001710dc68801c34a9a0002001dce0005239a2840012,
  0x44310002c6df8c8002808002098c88a8802a10604400ea0ddbe000120800a8102223c80140334ac001e104018008e02acb400960800eed01adf085fa0343a400a8c41c34015c08020ed0416f48050d0f264002a0808f9f003aa0802a09b2ecd00001c800403b46c00980a8a0c00540800577008594808a1a3938001e08001c90087ac80ba0876c8000609dc1c001c08004c703468c800208019b10025a08004025d5800e60801d6300205c8046080001d08000fb3f1201007a886bd4017a08024790015f881f04c1e38004408029bf07d570801608004552d07d4805aaa4e100014080018d26f1c8802406ee60003c0856c21000118802a080166921e96c80c0080065b08f1348004559f14005038aae4000aa57a2800240af770002c821ae8002e084636d00018c8062085aa6f000088801c07242000980d78900222,
  0x8012df00240c801808003ad04065c8024090f0c0042534468000c08006550060f080c008029110a3290806208013f3004dfc804c0805125002214800c61d94c0054023acc007e0814b19000708802a080d567000504800808008270710fc803a026e20000c0806a2b001338805a196644000e1d50b800720819b9d000a04802a0800fbb0a424080ee042fe4021802e5ec0696080478302cf3880641359c0001e26558400260327e8001616dc94002008003ad04c5648070080008b076e24801402633c00b208001b7020be0800208011590048ec803a0632e8003808045490099688018080d5f5002a288078089ee80016a7aad400060801073001860803c16780800180842b05000048806208007cd003cbc80105d46ec000220ec7000580800eb900eca0802c6162e800160bcf04001208011d701ebe880480248280008080628d01ba188034,
  0x31516000040558a800380807ba10005d8801e01bcac000a212aa800380800cc70ba9088082080094900405c803c082c0bd000084811c0800ae702761c80ac2c84f400140436ac0264080016f5110ac8154081843f000144825e08020ff0189188264080035500fb40800e217ad4005a173b9000580800e4b04ddc0805c0809887000188803628000c003c080095f03d6fc801806308c000608010910a92888072081485d00068c800a08da7fd000030802a08007cd004464805417853c005408003130d8e7c801254d1e800a202f6f4004408340d300058c807275fcc8002801d1d8000e09c424000608004092006808094084480700046880080eed180030d269b80028080096b001f3880fe34d234063cb37704018026c044003002aae4000a080015d01617080140800cfb00458880120ad6d40028080094d8126dc80540de7d40084,
  0x39e36000340805a0d000d3880a808002e35f6298802c080058f601570803a08000ad3b46b4800608007ed773610809013e270000c826ff8007408181ab0003708046112d94037408040a3001c7c81000800b1101d2a480c00800d8500c00c803801b284016c035d2400ce080e1bf0004a8800c080003d05fb408022097f5c01bc78c41400500803c4300d154807e0804aef000998809c0680b0003608006c504b8a480062cfdf800480800eb9000f388052080067f22f5fc803208013ff0328608028222d50001816c3e00006080308501c734803c0805e13000edc801205479804b008091f1000c18805c0817d89000520800608005fb94738480482eb3c400ee080375d00223880a2082d1f7000714828a080e70009c083d3d90001588016080021d008b74800e1dac50002e08000c73e3eec80621c9b10001602054400802aee1c002a08027af0194b0801801c6c00090,
  0x8042e300058480220806d31000b5880141e3100000a7a3124000608000bf080018519dbe1000e080012500fca480c008080db001894807e02348800d601be3401866b5f5005be0806b05000bdc802c0bc20c00240804bcb00036480062b3a1800ae067cfc001e11ad100010080dc6f005910802a080079d00d71c801a10fc1800180800a5747dcc8802e0803a13007efc8074081646b0023d4802806fb04000e2af1d80004080021d080023b007a410044062e580018084721f00003880360aa074009cc769940004083719300008480540a1ad2900000c804208002652d3c3080e65c176c0070080e42300021c801408024c5002bfc800c04f78c006ac3e0d002f00808491000af085261988c4001a540070000403a3f8002c08150e3000e50801c08000170d9a58800851a558001e04a924002a0803d9d006fb8801c030c6000180801163001fb08008,
  0x17bb7800c2080c767002b0481120800d03448b90800608032c9014664805448b8bc003e08000591bf76080340806863003ac8802092b448001c0800685024e408050171f20001208005b301a054810e02f4e0001c08003a10ea9188006081a701001524803c083565700006c800802e63c004208000df021ef080f419a448026c30ca9000120826e4f00008c8048085ac0700016482644809ec024c351bd400ca08002cf006e88809cce46900026080134f06dc0c802434dd1c002e02aa8000200802fdb0022408046080b5bb00258c80240800e3b0448bc803c096345900000c80909d1e2c0008080089b0c2ca4804608022a30137b880300800a671e87d8801a2fcc7400b2172740027208017330035e481c2295fd80136080048b222b7c83560803091081640803a080881b014ba48020080b3ed001f84802405df9400700ecc34003c080026508002ab008e4500720804eaf005d18800e,
  0x742340004033264003608005ad5ac1e080e608208310001848042020e10000408009f511ec088006258624001a03725800046d92c0006017d90000c62463cc00360829807000a38801208017a500a62c800208040910034a080e208015bb018c6c801808003b39920f4803c02387400968fd4f800aa7c2d7c002a080553d012620812602ae44036c4b73c400060800bcf66eb30800a083b3c90001a4802a0aca28000608412f1000084803c08012b501a19c80180c96b400140805989000b8c802e080177b008cd0800e0936f4001008000e9ac1f7c802abb3140000c80353800082c7068005e080157f024a8c8338080d99f002f0c828ea7381000301c10b0000a08002cf14dffc80328bd3c8003a08004cd0f588c80981b74840034149a0c005c0700fc000a08699490000608054025368000e08025130057c480b2,
  0x107d08002405893000b22f98bc00541248cc00b4080260b047e5c80980808fab00a2ac806a080026508005cf00697900082f6068001e09f76c000a084bcef000138800c08006ad500820801e08b3ac10000b48194080103f000e548550020f7c00a40801d4b002aa48052712410003084fed0001e081754900026480849473ac00020800a930044d880e2654b64000608000bf024a3880240800293031a10804a086b4af0000448042080694701ca4880760a692c003615048000920803dc10023248048c9b314008401d9a4000c0864f6100019480041321d4003854c0bc0042080271900541080344bd6980008021368000c0801c8d001f6080161f63bc00060800191080062b011e69003608261e300042c80780807bb3000534801401d11c043e080122b0010b883b44b9c80002e17a48c0024079e3c006e0800cbb0064008016c9429c0080,
  0x55915c002808a4b2b00008480120800269007008800808040bd001768804265c3fc0090080031300b45c800a080044fdb06908020081f10f000230808e0804c2d00036c802a029c40002c02c52800f0080003b0431a8800c080016104ce50807c14a6780044265210000a08003b90201e480e6dada10009c076fd800f45a9a50014624bd7c00100815f97000354853608027d100644880a28e28e40030091d46d00002c802e5b9b78001208006df187794802a44c5e00012080683b016efc8048084079b000174803c08001b702d1bc801e8ba02800060214bc003005f97c006808011c3002264805208020b100280880600803e0f049ea8800208092150004b4801008016e1000da48018080644f000eac800206350000280326d0009e08002e700fe5480702de454004e01bf780012200cc400482338bc00960801cb50010388012080002f1e828c800e,
  0x173b44001822fc8c003c08001391a35d4803608007c9064020802008054f70024e08130080088300ea00804a19c48c001e0802f050012b0801004d55000423c945c003c082332d000b04802a0b85c00038080096b078cb082aa050334024c08090b900dd94802a6beb30006609d58d900000c809e0802abb0c2a88801e53dfa4019c037fec00060800de500625880a4829e40005a080cd9f000394803a0800d811015f881160bc15c002e0a1190004e08733c007808468d300009c801a624bf000720811e8700020c811a0803533053588804e2a71a40048091db3900003480100266c4000c08025b1000b64807e0800bf5002688811a11bfd401c205d66000e602d8d403d6080152b1a6e98801210000e30231cc808c0800d55183544803408002ab056664809c250ee4005408000ad08002e306dcd5000238f06000b803b37000980800359008200802a,
  0x12517c0190a079ac036c080094d01b384801e079ea800380800f2901236880ac019f80000211fadc00226427680054080062f28029081f206d524008008000f108009c700fbe5000c0800107067dcc805404d2dc00124d1da8001e080071f265e04800a08002d700cc18809634782c003c06cb640170082fd5b0001f4800cdb30a4001c080bedb000dd4800e026848016c04a310018c0800151062d48800e14a23c000a0803b5304d808800e08010c9014764801e0801ca30431908006115d6c00060847fcb0000588024080132d018290817e0bff94008c0802db30732a48534083ed010004ac8004080e615000954807e080010d080015b10ac1100500975b00064080260f005598803008021fb002cb8802607f8dc0040b8de74000e0805e8500d580805e0525fc0074024ebc00b460d424008408046a90003ac80780803f8b0006a48030081ccc70012748034,
  0x80051b0472048010348ce400120836e8005c080317f05a230802201c224000830dd6c000a100002f39001880240800139080018d03e041003608005152d83c4803c3f19a4002408086b70060b48056063cc800a00802395089d48813e08001e70800293008f65025a08001fd3a326880dc174b40007e0da55c00140802ce100085c801c1fa58c0002080025f00d160803608014b7000ff480360ebb08003cbf7350048c081955900221881660800581002c4c800c080241901d21480200c18fdb000004802408f40af000014800a08000c705e4e8c0500800dc70022d8801c0716a0000e08762fb00019480640a401c0024080eaf5000114800608008f9a39188805019776803de080102b0252f4805472b9cc0016409ae8007a0800f4f0014e4802801ea5c00840800443ab13a4807e0800fd900da70800e06be1c00102d2f1c0134361f0c00c0083599b00017c8040093b34700000c8068,
  0x800265a11ffc80cc08028bd014cac804808037df00078c807e52edb000e637a88400040800a61315e7c8008080da5d000d4c808a0811557000398800a08034a5001a04804a5785d00010ac4c70002c01eda8000a08007090022bc80b40800dfd4670c482f604879000b214b91401881687540292080941300dea880c2672cec0012038690003001d0b00004429a38005408008e902c34080b0022220004c0835cd10002588012085cbf10000548002087c1350000a0801608002bd00b15480140801fd30023cc8046080006502a9c0802408007f700916880560d88bc00228e6f0800e6ae574403d80aba84001c0800377b4ec7c80142dcd640004080201d02c2ec802608004490b3ff880241f91f00010036bd000c241b7bc00de08002391b4c7080f0080028d290ef08034080bc8f00064880620349040058080251300377482c60800529496d48807e,
  0x6338b40022080227300f8588008080032b005978805a080103d00c82c802a08005d5021ec08018083b43b0004f0806608011e704881481d4081638b00014c82c208002f516d65880ec0cf940001204f2dc00160828acb000690802608000e90b029480ca68475000028ac3f4007008055e700060c805a281958002c4577e00214080052910a0b881e00800b57203b68801208024d9008b8c8018037b24001208006bbd203c080544aa828008cc3d900001c4dcc28000c06b5b00044080471701ed788034becec000080804ee90019708084200000b264ea880249a13200016081d059000444800c0800a93109044804e06948002c62cacbc029a96d9c000420800175080074f010b7d00180811d11000e84800c0a0bf4003008a8eb300007c80280332f400487c38b40032080022330e710803028157000ba0803d33002ca481d2055848000c080c1150015c08006,
  0x873f1b0001388012762d44002a081ec3100009080267d05c400c6080e12900048882bc0800115080025702814100aa080179f000b548004617a8400560800d8d10eb1880900a8a46d000008805e21b784000c407ff4005c08016bd156ba480285608a40078116f1c0110025c3c0046039660000e03cdf40018040b94001e0800f53015578803a08076b70005648012199080000e204a9c001c080027701e6cc8026082d03100056080b80ab2d0007a0800fa702ea0c8036080605f000610804c0426d802160858b8b0001bc8678081da7d0000cc800645f33000c605121c003202a3e000221f2564001a085478000c24905000c0172d90001c0333d800484a84e800203d2a7800b4069b60003608e02f300004480489c4b04001e5d3fb8000a17cf6400682ea1a4001c0800a4902613c80f8,
  0x1621f0003608003d7065ffc8004100001385e84c8042080591b000738804a20acbc005e08007db664e48801a6ba80c001e9e6188006644c1a400d0080bcab006654806031b06c0080794c74002841c3c4000229f9d800dc2eec60007e3dad9c004e2a0a3802580801981017e3880569c2f6c00540817e870000ac80280802ecd000864819430797c0060080aa5700bf1480f00528f400100805fb300048c803074be240170bcfe94007008078830010bc81d4083fc67000384800e0839b630001588046080747b00176480320809c9d00edc8800619efec00460800b891487a080680800f7f0746908060080033500d75080e8080004f0a32c0814c0808249001d1880c6080a8550048748370161934000c0808f450003b480146ea40400060803be30041f0800405ec98001a0800e09001dec803c080016f08003b30263cd00543e75b4001c32451c002a,
  0x800409152568801401c630008408038cf01a7988036080909b001eec802208185270000d880180801d530041e88056080023301bcd480460823bb70003f0802a080421f001554805408054df016d34802c01acbc007e0831f270008e0857408030950017e882b20800a210c4554801e080a4ef002e68818603a1c4002c086668b00004c80060803fad007a08800456c22000546404e8001e252e7c0024129dec000808002cf0800355011f3d00601bf994005202f940001211687400b40814be7000114801a2b1f000006080229d023dd480360730d800062336ec00303e195c00b8080c47300015c81fa08001c9019b288088080059538ee18824e08d1cc0006c8f500003c0800ce526e238805408004630b0420801883aad0003c276d58007c08028d5001ec083fe304f640022080007103f600801a0800295324aac805e184830000608005b39e8b3c8006085228f0000788014,
  0x1ac2801040813fcd000b80805e06468c000c080002f08003590e543500320801c5500ba68808a080015d0eecf4802e080024b080025f008bc9002c12148000186b62d001000801ff3009f30802c3889b800888183b8045c0800239080028701be1100c808014d5064060820808016971fcbf081580427a000040800133024df8801a080b6290002748052031b00000e084850900004c804e1388080024080006742f2008040832f8000c808005770084b08048032de000547c3898002239987c004201ca10004a080041b023e3c805287fc48001808b42110000188006529cec006c080022d009b34814c08207e90003ec829a030b3800400257b8018e09fdb4013c080e159003324808644bdd80028080610f000d388006bd3cfc007a0801cb50302c88078ac58c8002209680400ce2f7e98000a0815cf1000dd480780805e69000474803604b1f80018,
  0x1587a8023a0801169002eec800608004eb02a198808c01c66000ca2d423c0014081c47d001b7c8010080009508001fd07d7fd002a07e45001ca0945eb9000034802a0260980096080124103677c804e08007eb16064080780449b0025c080049300862880de080a24d0040a4804a08036370027e8809608058d50283e4806608209ff000190800a0870b4008a08004250240788002085e03f0002bc8054405b0c003006eabc010001b00c00b6080011b0403d0800a0d5e1c003608002832f8770802608008dd00609480120adfc000a00cbe80002c9ff8780040080077301cc68810a084a3c02441621ec02ba0800065062df880d80242d80028080c1db007038802a01b2c4007a2a10d000b2080003d42039c81e21caf0800c408025b1007320803208022250008ec8004028914000808001eb019d848094c15384000c080091d001fa4809e08000e51e67588010,
  0x80010d2edd6c821c080194900102c80ea080353b02bce080bc4bccf8000c4074d00022d2753c000e0804b0b0050b0800608601b100004c803c3085fc000a11cc88001e04736400b010756c00cc03c41c016808043c70020548028080775d0041f4806e07ab1800d62892b400240800b93037344802a080065502742080ae0801f7500077481e8081dc1b000d3c811a08003fb004ac0807c082ed750000a882ae080083310355c8028b250b40008094d775000034801608006df0340208018087ab0003808cec00006080004f03113c801c0800d0f00da1c804808002cf080033b02646d00960808f8d001a40803c0cfeb8003208005b300689c829208001e7259bc08072024b0400260800edb003bb08012027884007209e651b00000880e8475368026c0803379004fa0801c8cb788000608019ed008c7c803801de6c000a7a7168007e089552500003c80620a6db6b0000088010,
  0x30f90003804e3400030361ea0004c8a4ae803e438310000481c2270005626decc01e4042dbc001e08002830063c080808974c000662fb4fc002a0572e00054b6e2280054080c2bd001cf0812a080e8370002948170080b7cb0001dc806608000b521043081301b2af000440b2648008e08d54bb0000548014870ae400360800c5f002428801e08086f50130b4802808018d705ebe480380800a6f010a6c805e080010108b2008074080c2e3000638812c037840002e081070f0001a4801e080016108001a50949f900540800fa302f2808050084c3850002e0803c080020b0080c880b8080017f23572881044986b0009a080772d0066fc80300d005c001e3b20e00036d1c4e400067c33c8008cd4f17000949a5a98000208040610026848022026a600060080125f01fc20802c0802ec30050a88196244b540200d6967c0058,
  0x802881000a20801ed7703c009808062db00cb1480100800ab504a22c8044027ee4007014607c003c08019fd0eef5c80a40802fe704267c809a0800d4f024c188038087441700005880101b2f88001e080003b0800061610a9500020c11c80016080187701ee94809008023c90d3044800c080025f02394c80de0806283007ae880661d193c0012080181d00c67880140801c330031d0803008013bb00127080b8080251900d1a080a402f0680108087b1e100003883520467340062080002b0555a080dc0855c97000078801801f5d802ba340e5c002802fd54000c01baec002c1f1f9c002a0801fa50243108046080004317b074800e080042d2176a880060e1a3c00720804cfd002398812c08202af00124080404e54c0001401c6e80016080102b0038f480300f2244002a080040703fe58802a0800dcd0065c48012080015d4d274080c004a1c000300800ef90d8720800c181008000c,
  0x8178790001648010342e1c0060082e4330002dc8044102a6c03580bcc1c00021a5ec8002a080591b000ff4804c0d49340114106fd40092080008b094de0801c08170ef0001c880480a2378003c0299a0006c080cd5700130881888ec3a80012048c5c004624e508005c23807000221bdddc00bc92729c006c080077366b96c80040801e95000f5480c80800a811a865480220dbde000380801f9112709080240800e8f09d05880220b252400508551fc0094080095525320c805a08203350001c880b04c87a8001814289800120f81740012139d30005477e1f8020408008ad130be0801001c8c000723c18b4005c153484000480952c00c2080268107aa2880de944a94011885e42c00e608017bf006fe0802a28f1e4000a64f0f800120800a9907209c81ac0940e4032e,
  0x502e600036080184d000b4c805c080359900064480220b98f80024080ec290008d0800808019451ab0608016368ba40036080037300c9a880600804b31007608803608000890800151439ced00140abb240022081481300135080300800185430cb0802a080a81d0006fc805a0800925082bd880300336a8003c08000c57143f080080828ac90000e0811a081a99500157c800a080006b6b8488802a08001c1046a9480080802e850007e4808a082040d00016080c04227a00408083cf0007619a67c0008084a16d0000348022080311908979080380802fc30435a08004117ac8000626229c006e08156f500017080640805c290010f880a20ac1340008109b140066021188002a08006490139048084085fd97000094807208039950005f88004080123723ca00800c081f8ad0000a8807e08758630001a481160806d4f0002c08180083750b00004080d0abfae0000c2d77e800260805c050004c4801608008a5008310806e,
  0x8078830162888082080052fa538f480aed8efe800263222ac001c08050fb008dcc8026080179b000e988040021648001a408e5c00540801f7502c50c80420800cb90024f880360c681eb00000486900e33d40048080044300426480100804603004e848020cfe8ac002e0920d00002cffbfc001c080a3ff001bcc8066080103f237828807849711800aa08003f1004b64801666baa8005c02a0e000a8029cf00196267fe4000601dc88000808069df001378801208002c5208b2c80220804807000360801208000c108003b3030c9d005601f010002a08001c915267480040a39ec00360903480042069c24001a090d300070030990002a08002f50869f4804a0f1e98009a08001af0800257011cdd005003ad0c000c05c6b4003a086519d000048809e07fa4400ea94ad9803d846a5a803ae3ee84c000a0888d8006c,
  0x8013f902a24080240804ee9005cb8802a2ba82c00a4049fdc000419d664001e3e7168000608038dd00b1b4806208007c9010b68801e7ea814012405325c0024080206900acbc801402d67c00ca0bd6c000b010f06000409c6960002408274150001388138211c680224080511700076081bab6fd3c00960800d8d543e408062346fdc00720800107080011b0a2ba9001006fb2800500ff2780046080035501289480b00800ed500113c80040816541000ad480a405908c0006030fb0002a13699c0012021578007c0e7ba001980801f670258f080cc028a580026080285d06e504806421ed0c003e1e9fe8003008348c70000688012080010705c1d480ee9ebf9804c8473ef800146d6ab0001c2cd3780020c9bbb800660c9a4c000608001eb00abe0801ca5d06800140803f8b000d008084,
  0x19189c000444c2ec001208002830d6bd8800209811400060f039800304a21c800dc08000ad018f00801e081886b0004d48078cfe3ac004811d3fc008402631c004e0809cbb0014a0803c081bef3000168804e08001610b3f6480209c8dbc0030080060d0222ec81c8036e2c034c080222102f7848024085e2400602eb2c400200802011032be483220815203002928800652191c0090080083f0c91ec8026080026508b5408006db56e4005e044838001254b1cc004a67ea40002402a5080076bceb6c0032080413b00c748802a080348100ebb4802295bad00042746724003208151b50011a8800a1a18dc000e4bed28023e0a515c00b608019ab00127080a03e4810026c08043a50003e882c456179000f4080139d000be880ce94bb7400060800425008da080100801003119f40805c0803341088d788064,
  0x800287cdb23480b40b679c002c080249b00074c807e0594e80012992c54001e08000c101bed8820e529e6c04020835821000708802008006cd02a398801206997401120800ceb001200800ebc5a54001808281150000c4801208026f5010c70801808000291a34a0801cb006b80026158e0c001e049a2000780801b6b0a627080040800f7f038c8880120800133d6b1448014080867d003604800a1b6f780026080139d23959c807008a715b0000848002081e00b00042880040a19d0000e0803db500056c801e03d498005a080a41d00020c807e080d82b007c58800408000e905b8008008aff55000482fbd60004844c03000b2080059f00663c8080080022d0800397010f7d00220800097749f8880ce01ab1c01060a24800164080737f000628865a085ea8f00002c802408157c700035c8022348d08000604d7240014080eab3006c5c800a08008150b919080140800eed0010b8805a,
  0x801b9d01273880f69eab94006808961e100002c8036304b80000c1eafb8006c080025700d6f0801e08037d5000bb4800c0819b6b00180480ae056c6000a608006d90214d4822a085f0b700004081145ef91800ba080815300229c81660801d750025c88006080150b0034148018080084124aa4c806e0882e5500004080460b306400363e0c280026b166c4000c0801d5300136c8058143b7400540803a6303d2cc80c808c1d40088080205114c88c8098b698ac001208004490223588106091cd403024866c8001e023a2c003408635b900009c80121f1c4000120803cd1000fb4803061754401ce080062301cf2081042591f800fa0800035080021d227bbd00a40808acb00038c80e2035ef800480826cbd000a08810e0883a1f0000cc802a08cdff3000048801a0829aad0006a4807208001c100f2008088080850d003cf08020080089bcbccb08046b4141c0014080f74300494c801c,
  0x8009ad006b3081f654459c00e4052a9401380800337034ca4815e0802abb09491080161336ec001aaa43d00030080028303a4908010080031d0800727004d11001206917400f2076f58005e080025900d56c803e18e570000408b87800780810b5b00199880a4091930002a3971b401200800ef90254fc807208053b900032880940c12f00122aef86c028015f8c4006617a78000240800083080035501daa9000c321ea00096080094994c6a481e8045b44006408000b537faac800c080032b0964ec80180361d400420800955005910802008014a1095710804c08016d903cd08812808001b708003fb025e99009a0e1c54001a081ddd7000200806471ec68001208004550a8384801e080332f00aa58810408016eb006190801c08389bf00034880c808013f9001888801c0818e1d001cb08014082823d00005880be080149f0407ac80ec01f214000a08ad0d70000c08072080ddf500039c805a,
  0x80035f0155ac80120a54b0000c08003fd003a388092609b3c001e08006a30c4598805a06ab34005a12727000340800ac10ab3d88044080143b01286080060804ce7032cb4818608000950b9ae880402207280042089ad4100009c807808000ef02c90480141df2c400d6080028d02e380821e082b89700053c803002cbe40004080d315000b4c802a08c3fa10000188024080199300294080ae0afddc00cc1470b402a209c3c8008408000ad5b4e00804c0821c2b000078801403fac000181e9110018c0349b80028080131900ef88802c080076d11da308004527b68002abcaad400180803bd7001efc80421002c0005c08001cd019828800c0801faf0558d0811e080044f19c56c80480804e5f00dfbc803eca30e800228c892c00d8080f583000f24818c0680c400140802669000e248028080009701aff4802008083ff000b0c800a0806b05016890815e0f097c0012,
  0x8000b3217de8802a08003df1dd90c806c9f699c00bc1c3dd402dc3d884400220e04d8000e0c052400fc09e6eed00001481c0080c293000b1c80020800e3b02e360805a080a3e100017c800a080049d074838800208539950002d4803a080007f0800233091e61000c0718c80026097964005415ec5c000a085bc00072111f9c000644b110001e5859840006589d28004803b1a80012616fd4006c0315cc00480c60840176036500010e64dbf40010063bdc0486289f980050a84688002e0803e29002ba480420802fc3046cf88066080074b5a38648014080546d006c4c8006a0cbc8005a0806bdb01c7cc801e0a0a980070080028716069880141da4c00094080121d0054488024082825b000e70806808087b3006500801801d4d000240805399001088800a08010af003a2c8018484524006629afa80012,
  0x80092b00443880161f1ea40072080a033000558805a083a7ab00006c807e08002e79e8f6880145c9180000a16ec84001e08001750109508012662d5400a20902b803e01433f8002e0803d330004a481280801c13001a8c8054a2b8dc0078086b18b0000348022100002f074e80803808012730b5f70801606a4dc000eaa25c80028080179b00622880a81846f800628d0af4036a771f3000aa12cc8c00360802a2f002b3080340801da50156a8800203b314001c620f34003c648c3c0026089262d000038802208018b9064944802033f19c0076080082708c41881280609f802820800a4906566c800abea730007208018df0014ac801a08001256bd488807653b404000c080a0750003fc803c78819c0036950f7000e6082090b000074801801a5b401141e7934019e7fb950002a080881f0029a4805808028810021cc802a,
  0x8000ad03bc28807ace57bc009402d05400140a5934000a08046430011408042ae525c001e0804cfd005880800c0806c5b00322880a214073c00060838f89000228809008000ef08005810187090008087e1d30001188004229860000e3f976c001608016a90046c8817a080085d04200c81b0080c433004a4c81c20800119029f4081b604082401680801efd1774bc80140800f1701f44480a6080044900603080080cce00001c080006502aa0880020800829003ea4800cd9741c00062c74a00048080618701d6b0802aa40c1400be03f6c0004443d858002a08d077100002c803003f5a400660800e8700e3c8806c079a2001ea3cae3c002634a4400078d27a30004008098410003f0801e0800cb50013a480380893c4d0000dc82dc058abc0024538d4400220809c97000f60807ad3283c005e53709000720812337000444803808014990fed64823a,
  0x81ae31000114801e0800419269a0080860668cc00a24406b000280800a6300a6e0803e080b54b00046c8048080093500e144805808ece130000248002093434b00002080586113d00050080eb9d0013708084080063d0048b8800a1b7df4009008003fb23cf648002080002541cf308046080033d080c6480442aa2bc028c0801069027eac826a0800115145bf081b2080b92f008cfc81480713f401945e604c005a7327c000040800b7b1555f8801a052004004e6a84a8006c080079d07ee508018196660003c083728000a1ae6bc00aa08049e1009680801e150424003a080286100f5d0803249eff40028080a35500018c8032080079f10b6588052082c8c70000848024080082701bc248048db4974004408001851185148048081c225000a8480be089e38001a0912ac03e4485fa40096526a8002340803067000a8880163139a4001408004933462148016,
  0x86609b0001a480027f3b58001208153fd0002e4806c20a1640066646d60000c08004a902ada88034080037100d4a0801e0db14400e0080626501315c80041ed6bc013e0804c01024360811c02c0180280081bd2500181882c606423400220834f43000138805008012d10c22e8803608009ef04c54480d2080279d0902a881020208dc0036080008908000b508e04900880800449b292d8800808000b30180f88022451494001404f834006a08000250a4a78803e074c0c00720818c01001d988006080f0cb003afc807c080062b02d45c80860817ba30000b880280d40e8001808021b3001ea880326919ac0028080aa1500a4ac801e0826413000228806008002c5007c98802489235000e6080843b014b3c8216080021d0c86d884080803c6b000488800a04994400aa0238c0002208018e50202bc802408265fd0001a4806c0813e8f0002dc809005c0f4002a0d18c800600800f290061f88036,
  0x10596c00540800269130cd48188675c3400241b928400c008020e304fae480300800ad93060c4801886dcd4006408003e50136bc82488796ac0312044f8001203335c00058024db0002a4f80cc003008005fb004a4c804a1fef38000a3ae0cc0024056acc000e0800e59009d7080587000e000268c5ab400d6807be800720f82ec001e09df98005a0801cf9009a44801e08009f7193d88800c08002cf029400801408079af00d2c8803c0818253000820826e05b5fc0014080267b00539c801c08000fb04077c805a08034c9000e1080020833d030006c4802a0fc2c800be0800a1300c93c84c2af2b2800782cf5f80026080f605001b1c8012080531d001ca8802e08004cd080068300339d002608038d70004d0801e130fe400641459140030061ddc0002082bcb700095880700800ad989a3a8803003e8680132d1bc2c000c,
  0x80019104c74080685e6f3000ee03a76402a608009590636a8816e08049d304410c818c08003a902718c801401b044005a08098cf000c58805408005513c97f08036720494003644f4c8006408001331d2d70801408156f1000298802819a2380060080018509b2c880c0136758003e092e46700002c80280999519000024808a173ce8001408000590365b0802a7e6b74004208127b700017880480800c11008cc880ae083cb11000194825e08002b3060a9080461fb42c000e08c9d87000038801c080e8e5006cf0806c1b2628007a0800a850022cc80be4884a8001e8d8b74005008008c336a9dc838e08023dd0009f0825ebfb2e4005cd468cc000403060c001808238c002a0435300002080083f0e6354802e0840f00050081842b000a708028020b8000920800abd001dcc80601304d4007608003012244f08038080052f00a6c0800a080089b0021e48090,
  0x800c91002edc838401a2940226b7abf0001e08027b309503480080800443010d9c812a08006f70d53f08060080021d08003cb008e51005402b248001e080e55700027c80062a45c0004279d6dc002024db44000611fcf001500806b390004f0808203d1dc006801f27c00220561d80008080562f00f5c8807c0b1f90000e0804f49001aec8078080850d0010fc80a006263401380803e2300189c81ee03dd4800180830c3b0002d8808408030ef005aa08066080091d00f73480640628140104081212b000a4c834e080d71500029880a60800f0d00690c801e08009a901f7a080323a238c002208008830b5ae8803601c824000650fe80001a081143d0001dc8058050e2c00d404574c00220fdd1000020802b990020448046080223907a3a0802008040670043a08010080007f08001f30c9e41001a0ba44c01c20cf2f801900803ec3008fb8804208009eb00d9bc8012,
  0x8005030080d8809a615b64000e08016190258e8803a0801aab18ad94804e08339850001c88006050034006e080045505a74080600800e171f47808052119b1400660257d000300574b00050080238300e630803a12d2fc00320824fb50005c880400bb54800620803ff100102480d0080064100ea2480b40802ae3000bf480a4131b34032e080002b08000a711c32901ee0801da700384480465bd3a0001a04706c000a106e48000208068ed001784801c080044507269c807479ff240076192048036eb2cb2c0040080020b1e7a7c804208323f9000618802608093950005ec8024038984001008352c0048065e5c0002080749b000e2080600800101836da080a008090c10014a0800804aef0000a080022d013b54802a080061f26e0088030080024101f4888084066a80000808113ef0001d0803c139a68002e08004c100545480500817fd1000614805a0800b8900222881f2,
  0x800dd50098c08036084128b000164805402db24006c080011509301c800a79d4c0007209087c00600806d2b00d0d482fc08009f5035744820808003f109fb34803808080e10004c4808213cfe0001427fbc80468080024b423c28801e081afcf000614800c1ea51400340805a950296f48030084d02d00003c802a12d8a800209ae8a8000a0bfc940056064f78002a08074b9001da4803a08039af004470802a0939b4006208002092eb9b8801801f858001c0802c09027690802a029a9c00060800fe92b863080c00811e5700015080ba6a7e2c0132080e52500604880607a299803540ce73000783884a000120800cb300945c80180821d850004d480868e5a00002e100001d7c4dfc800608000bf280ed880320808da70001cc8030c636f400060834aab000218801e48ca7c008808035510008348026080723b0003508306080bd35002434817a08000e908002950138d10054,
  0x9134e90000248006080076d02b32080bc02957800d0080009708000fb065ec9006c081642f000570812602559c00080f9de40096860a38012a08093b5007d9481a60728a8003c08109630001908130605bb0019409956800060722ec01a806d92c0036408780003233c3ac001c0808f1d004d9480660800647144438801e0801e4901685480b608007eb007190804e0b332c005a3675a0003a085c48f0001a480027138a8001e0989e4003a080004f080010d02eba9005a0413ac00da088a7670000b08018094d20005201d2ec0074667d440142081d0810006f081e6054c24039e3286a8001008015110fa398802625bb3c011a08050530024b8800408000ad2de46080140812dcf002ab880040a989000484ae3e000324295b400a0026cdc0068080833300034480540806f9b0019e48016116ef80018080016f009f788014,
  0x80377f009294800608009a3159960807808813790000f0802608092e70109cc800a0a12b0001a6326ec001e088a037000020815c08007ed0bb1f881666efe7402c60800c31203d70817a0437a4005e09ada0003c0800ef90036788044080a7fb001220801602eca400840818ba7000144801e029eb000600800a1f1bacb080201468d0000ca8d778024a0803d790250bc800226f54000061687f4007e296128002202121c00024ab0f000220803ebd04a64c805410aa24007e08001250aa86880540800de50016e0801405dc08027c022940026808499070000f08278262400000a0806bff000da48042c7b97800020806fa30002bc801c2befcc000e0801ab919c97080120891189000104801e040010001c022098001a0c9fe6d0000048042d6f4c000040801ca308de58807296c0b4003c0784d4003eb14220003a,
  0x8022630091bc8078080571300285c803002dc24007e086f53500006080c80801b0509e7108334080074f4ef9d8808c01a5d000060804a450003948004080076d0038c48002080643900aa78804e0803f7d01afe480c08dba9400160800bb9007a10803c4470a8000c776760006e17eff4000408015410d86cc80060e7ab0000e08001cf02d1b4848c01b9dc00280802d65005d2480320800265009638800a09b4e4002a0801c8d0037208036080b79500026480363e5158002a0c0d44004e0812eef00013880020d3dcc00b2080b40d0004508002080142f0ba26c801021cdd4000e080fd97002c5080dc104ef80434080003d1a1ad0801837eb60003a08030bf078c0c80120800c9d00d9f88090080bbf70011288024d01a60004acd18dc0010080021d0134ac8032080556300b018802a080ba29000b0c82220806b1101ff70825208001c904434480520800653073a588018080048b4455a88006,
  0x8003fb04ba808032080016f21440c8018295b7400a21c4698001c08009eb0a97108056387f140076203e680474a5b370003208003290727fc801221f5980012080b6b3000184801608031d5029a1880840854665000030800803250000543c2e58000408000b334d0d08114d8559801dc080363705aeb080fc021ba8001e9faec4003c080078b0966c4806c64f8d4000a1c0cc8001e0800e272eb33c8050055424001c08003f100705c800e08136f90017c880c4080026b00c7e081ee0801ca30067cc80d804178c00a6779298001a048454004e0201b8021c092fce900004080de05cfe4003a08065ff00dcb080180779a0000c9c7d28006e0f8d44000a08050fb007a288030080064105c838803c042000004801daf000ae08003e521cd148002851dd0001608185b100090c803e1efc28002208025810042b4809c,
  0x4e96c00620d1f18002e3ccf24004e08000651018e0812808045c7002bf080160800bf5001be484c815918c011608021f1000bd8801c080035931fdd080022363cc002808001394a1b4c806010c7c4001e630ea00002080228500d0848036025250005e0804a87022ecc801e254d48001a0800ab50811c4802e0800d55470b08804e14478c00b60802e790affa0807608054400c20308500118902c400128092b7000340807e470016f8804a080029312f11c80b4080065b1de874829e01ad3002760800abd1a328c804408023e30016ac81780806283002a84802008000ad08002e704d59500300881b4001608008710268e0805a080293f00f1a4801408024b500add480120243a00004080f8b7000a38806c080008b72e34080c6150dd4002c0d4f140006be52500142080ed59000f3c80080806085000c04802a080014b3c12e8821421aec00084899538021c,
  0x8002f5005cd4801c03eae40062080184300e1b8807206986c00520800e35002400806212065c003a080037133001880540e48a000a401fb980324a2d5d0024a0834a2300005480182c3cac001408003b90fb044801c14d1ec0090089ae830000e4802408000970256d4806e08001e7011c38801e146504003cd99e8c00dc112b3c002cc7affc0150951ab400be046b18014c675cd000160ec454003cc93e04002406039c002a1bdd100002080006d0a1f6c809008011a13d537c81300dc70403660807a4b0008a080ec0711b80004d059c0005c0df9b800284ef7f8001808004b1017f28801a080102500b3e4802808915401c2a92300001434022800240801d090b72f080185cbba0001282ca24000c081921300013c80f002ce3c00720896cdd00002080a20fa29400a0,
  0x80cf6500047880940800137a68ae0806e38d22400580804f3f001f2c80a8036b1c0042080058f5e5cc080420813069001eb4804408184c300009480a2080099b00e4708004106848005615f464001c0801e01012dd4805c0802f1103a5d480ae8a8570003a080069d4eb034804e0800059033ae080f808076f100a750801e66116c0060080eb390051c4805e08008f50030a880860800139020e34811498e0c4011427d1cc052224d838000c030e80002889e3b0003008004ff0581d080ba0800d132b53848072080ffd9000138802c0800293961ee0802a25fb1c0004026904000c08023b1047964802c0812e470004948006143138001c87a6500018615960003c0809575000288806c1c0c500030ba87f00036387eac008c87d94c0190080135d002c7c801e01cfb0001a0718c40064080030501203c8024080534502913c802c08006490038b48018,
  0x803dbb00ecbc8052080f925001ba880cc19c590008a0800647002b14809e202880001c15f048000e5bc0cc0034080438d001c748072080003b3a7ee0800e086e8cd00009485740803661021144803e0b37e0006c2398180034419e20005c08019a912ecc880520800a758cbfd48014080d99100272c8030080650b007ffc80a60800e9b00f57080420800059080013303dc750026092170f00002080420872fc00160800ce3017070800e081ecc7000f44804208275c50005508036a35ab4005a66d330004008031c302595080860943840082080044300cea0800808000e902d5f0805a08138ef000d848018a31494001c460164000c6dbe1c00ba0800139035868803e26b334000a2c473800020800cc7026ca48042d998b00018083aeb900056080060802203001e648054084be400960800611002ec081d4082bf6900032884060a9488100000c81b80804b3b0042ac80280803bf500b0648002,
  0xc60b400c8081174f0000d4806a08003d10c49388092080260b0006a480480828aab0002fc800a41fb20000c08705070000a880500ed428001c080337f0024f080a801ed20008c080006108000a3a7c4e900400800edb3bb638806e0802581015aac8100080023990243c830e062fb0001c0800925013308800e0800e1701594480066a36f00022080faab00086480440800f59005f0c806c876bbc005ed1577000f60f52bc014008040b701796c81740be1440058080006d0800071111b4d001892c07c003016c7ac000608029ab0da970804819f6e0004e08017951144d480980802923000f14800c2f5a74020a0801181097da882229e701402160800cbb098d3881bc0aafc00004233e38001e061dc4004e08003471766a0801405877800480813caf000598800c080008b59b9d0809a08010f324b7e4800c080179b00d0d480c00800c5f0f2fac804808000d31d9f4c810e0501480086,
  0xcb2dd0009808aa0cb00008082b0074e20020008005cf017aa08022097f6c5000024803608001a50800269009e11007408a7a01000038800a08000710800139037225003e080028102faf880480801bd101cb68800c08004eb013a308036080080511d25c803408000e90454d4804e89c9a000320800e211aa77c809c304204000408005db477d5c809c08048590006b48086080461300050880962b946c02f8b3226c00060f23100036308ed40056080010d08001af02f2a900be080028700767480a4080157f0411348172080138700e4f0805c0ffa7800ae0820ed30000ac804008006df03cf0c802a08003a9104d48803c08007e102b11080120800a9f00d4c4800e080823100053080b4083cbed0000988058686a78012c08000a337140080c8080001108000714a30310066080055d00a13c806a0800017d28c70803e08003b906b2c48018082916500034c838e124c9800780c7a28000e0683cc001ea249400024c0ada8020208026d500afa480b4,
  0x80010d16659c801e5e4c1000480800025bf5860805c080a27900153880480803bff0512a8805e334b84005a09e247f0000188018902448001e08033cb016cd4800216632800540801aa700535080f413c75800200801a4d0027988046080023973dae480680d9004005a032908001e3783dc01ce37d980009a08030a300cc6c8068168404015007220c02f890e754003009fe12500000c8042080fda90032b8803e0800c25004394803a0800af35e05a880f20801c5505c8dc80be02f328002c08003f102096080040805d17003168800608354890001448026080005908001cd271401001008001c901c0e0806e04907c000408006d9006bc4806224cdb800820806b11000d5c80fc43404c02ee182b2000601352a0001e07365c001e086b845000108801e3645e4001485fd5c001e08002b30b3488807207580c000c17200400a878de7c0046,
  0x80035b0053b080066d93fc00420c81800010080394d000d20813a14c9ec004e080006d593cf0802e0801421009e04800c01d484001e080bf6b003de0803008717650000c08048644790000e0801051041444803c0833a250000bc802808001b7a58c4c80440801bd7000c2c806603a20804ce4f5b6c004c0aa8d40036080752500b958802408004a30105908008089d51d000080806608073610072ec810e0fa89800ae0808f59000344807e081bfa100064081560b93540024064e8c0016080013d14c3a0800c0da02800063ad36400cc08000353dc08c8014085696b00004480480803a3100b4c480220781f80006080a11b003e6480365c3490000c08000a70899b8802a586d0401020816ebf001680800e113d1c0088083acc006c5f772c006608003e503fcf0801211e8cc004208024bb000be880e4a65fc00096072a1402e4080422f03251c8010,
  0x8003a9a211e8800603996c005c3f1e3400400bace4009008002bd03f7a4801e03025800240800161378a508044876968000c07b1f001c008025b100903080920f0bb402b60258c001ec09c1bf10000188054100000b700d40802408000e3080021d11cbf9000803e1c8002a13834400100800b291cb204802c06dd0c00060800223011710804808001a513310080100800b11081c6080e60714ec00ae0a721800e80898a4f000018818c07c290003e0803ea100041c8028023a9c003808002330098cc80280928d400060800859082338800e08002d7005804801801cc24001c08002a500747c800c0800fd1021bac80660800af1001a7080801682b004d8080039734dca082180800b51015e30800a08005d12b52c4802a039828004414c200000a080038f04386c8074082934d0003f4800a025b9000140bb168005a5255ec00fa1e26a00008,
  0x3ca2dc00221a63e80008691c48003a080141b1443fc806e080e567000808800408018f5026fd0802630dc8400ee0528a801640800b57006bc0804208001d31b4a54804806669400281a0b2c002a989b3800965f46e400120800ce350e7e8801a08061b501186c804c0800137633eac804e06acb0000c0801609024ac880c608010af01b09c80060830a000500c4700002e01f7c4001a08046cf0009b0800c0800ac10ced08801008018c100d5a8801e0809247007a4c80a40fb9fc001e0801aab00a108800c2fe8e000c6090f13b0000448048286384021008000c7267c2c841808032c900056481e2040690001608001e708003b300f6fd005a080004f08001917722f10068080019990778081140801fb50096f880181ea94800100536580024080035b035340800c0201a8002a4a5824009008005ad304b6c8038080033501ca2c800608001a35309f8805209c89b300000c801e,
  0x251b00028097140009208023a70006f48136a2acb0000c0802065000cd8802a0800a813bf24480440800eb908e9848046080277300a7708024050cb8001e6f1374003e08008c3009bf08018021400009c02ff08009a080071301b8f4801a080006db6bde0832e0803e81000f9c85185679ec005e48d368000208cb6c000a080c18d006000802408001d300949880180802b3100bf5880960ee62c000e08299350004408036088564001213add0000402a108006e0800dff019d3c806c1657e40046034ae8001408008410131c08016706b3c0038080362300512c808221eee0009e82b6dc006a080075106dad080ae082d68300053480b02408cc00b80800fbb0873cc803c02b62c00e00757cc043e08a8bef00007081a8080043f00fa20804e08003a9532b5480024eacc0006608019fd000e14801c0803a670011348050080894d00fa948060,
  0x8006fd0084f480ac0bf4b40266080089f088c588054ab3320010627f204002a8bb300001a080d3c9007dbc805208124450041288084080404300c7208020065f60002804503001fe03ea0c019a0804e37002920802e080009531176c802a082277d000510800c397e78002408001614445d080aa02402c00120800833002f18801e0807a9300cefc80165c6d90005402c2f800320802b6d0005e48078350164000a080030500b460804e0800611019404806221d90000a008005150e84408008362cf000780800bf5290140807c0800b0302c20881b6080994100120c800e0800047080097103d2410010080143b1adba0800e37315400120800713055de081ba9d23cc001a02b408006609064401060839f0100006083560805ea50045d4810e02ea0800cc42fd00001c0800ffb0106088030cd1118002a08226c000c2703cc00302958240086,
  0x80a2af0005f880101d17c80038282898000609e56fb000014813e067dc004e605ece4002e2d5868004201f8b40018080ea350006fc801801dab400080801fd3044e6c8030080800b016f048034080fee9000744800e08006b9499540801c08001670149e8802a0800bcb126fb4802408001a505571c807a03297800b206a644004881d7640030060f5400f20a99400006080368b00325480040a7dfc008c974f5400f6583c5800ac08061cd017430831a7c543c00a6d0a9d001a608094e70010848010a8b19c00ba6bde70000608002a103da7c804a080465d000d308042081723d0029cc805a0811ff9003d18804e0800ceb01ef7480640585e400060803c4f00067880089fc998000c08169e7000880803a049af4014c020e94015a08000470fdd4080660b55240030080abbb00030c80200802911052e4480840802ec108ead48090,
  0x30ed40012080de9d0039f88012045ba4009a0810b250012908044080268105bb58804008112eb00262880140800407007be0809008bdf8900008080421f562c0238271a34010a080232f06f5f8822c03cea000620846c40084019c3400280c2a840006080016fcbf59880022302b4002a090f25300002080887d0550002602168c00be080051700bd7880a408079570003808066080107b1d27ec8006044098003c044c5000540801ec10279b8802e0801979015aa4814a406a2802be9349d401e098c3ac00082905540022080015b059e688018aaa738007e2765940038325834005a7d7878001808009d9048b788004080247f005b80808601dbe4004c0800065080029303ef4d00200801ce100952483343fe184002612c6980048080004f082618801208036bb002c44802e08001eb08002ef00a5a9002608001910200b48034080138b0013d48026,
  0x8044f9003e2081b407231800382cb028000c0828fd30000708052098004005608006552f7e20833c0255b802f20800c61028df480627d7940007c0214c8003608022310c7cbc802008002b392d34480640805347020094800c01d63400120a0578001e19cfbc004a1dd448001076d928000c2c1e7000d20800815001cbc8006080023b3697e080600800097442da0800e71c28400040800b1b01437c80320803b81025138803c080663b01cbe0803a0355d400300e6cdc0066080007147fb8080b4108d08004a12f89c003c08003c700477480ea080867d01248880520800a31002274818001cd4c02d0083adab00068481aa080002f064320823a080110b01953c8020080bcf300848c80424dd388005408000b508003f1042d41000a6127bc00020ab148010201f1b400420939a0000c0376b80058104aa8004203126c0044,
  0x8001afd63900802a03adcc006408002f90463d482dc59d5ac0326124d600016080061f9ae084800e6988e800061171b4003a0803b9b000f18802c0872a7b00004080160800c5f0404f4808c034bf4002e08138c7000d2082c0086d68b0001a0804e080136701ae6c805a0801145075e3080ca080064d4c0c8c80140806227009ea4801e12ae2800180306980006080043f03daec800a0932e80042bebfcc0030080dd8700360c8078022eb40002597950000a053dcc004801e57c008c080016f053dd481ea08e309500006083b617590c021a26bb00011c264d180028420828002653a7f4002e080b2c3001050807e1f026c0006944aa800780800ab52d4a88800805e4d800229c687c008a080159b2627d0807a42f51400121b99280012084293500010c80220800cb501c4708038080139d00148080820862861000024806e,
  0x806cc700ab94805402b8ec001e01bb080016086599f00009c80300800fd3001bb481fe6657f0001a248b0c000c080009d01d16480042a261c001808001af04f2e480060575a0001205b0d4007e081177f00018080020803aa90066bc803008042070021148046217e3000147cf98800060b51cc009a6094f800b4080008b0579c0858808004a302cbb08026100003d50384c802e0eb15800600804a57000f18808a080004305b704804808005d10427748006080033d0057a88008096f3800060214f4003c0800907c1d654801208001f3034720803a08002770323ac80180a7ba400ec0813969002a9480121498c000363df3340048080032b00465480180800853676654804c08147d10014f4803c0574ec00901276bc012c080980b00795c80aa089d5a10000688034080004f0e547081220942140016080047f1558e0800808000490e76d0809072ba700018,
  0x84d5910003a880360801aff008b5c8002080028767ad6880160800fa100426c804408002d70187f4800a08002cf03552080120800f430f2c94805a080e7cd0010c8805a080bc330004bc80501d1ebc007203a370026aa5d994006408064490035ac805a08001cf01644080180802653004c50806808160090011c08016aa8a3400de08002ab41dc18807a17ec3c002e06d038051e22757c001640c26000262485c4003c0804be5005c4480e8080657d00039c802a10c9c80044082a2350000b08010036b70002a08047fb012c3c8002134fd800c0070bc8018a080a17d0040a48006081e3ad000558800e080cd81002b0480ac080134306b4cc8012421e00007e080051704ec5480380edb8400480807771017aec801c08008510c0b348002315db8000c082ea5f000710805e080013707557c81880801499015824804e080032b0f2108800a080260b00437480b638cea802a0080199900189880f6,
  0x1af7000620264a400a0080dd89002fdc8030080102100a3d480080800c410126dc802404bc4c00cc045fac03f6565c1004ea08019b108b164800e03fa0000240801ee3015a1880480800ab5001688801c08001a58a8e50800cc92da8003c08001b12646608062080028d01e884800c095cd0f00001c80a00eb284002608672b5000028801604b7ec002630b380001c0807cf700334880060800eb700cec480120803f59000f48800808021a1002198800a2ae70c00360804a870103f880080810dff0001e88012082455100080c80340804067025c448008056be40046c32fd00096080f93700029480480803ee7002a24804e080570701eac8800808079b1007228804c080473500045080082396c0023a0806553002c44878c0800463ac1aec801008059f3019f8c800e11b6180094080033d00aa70800c073008003208000e90a3cfc8024020e5400460800097080013904ce010012081673f002c1c8042,
  0x2dd308003e0824b9f0000dc804048ec4c0026446ad000e80800a99075cc0806808020b10033d08054080195b1073a8800a080c46f0019a480800800bf50a5b2c862a08000a70ad86080ca165fe400329edab8003c042ef0007608002c53c7824800205758000409fd5000044432398004801fe68004c080565f00f69080aa080069d80dd24802808016ed0b106c806608263ad00012080080800aed008ed08004081d7470000a8804a034844002808002ab23f25c802407b834000806bd74001e08006fb0048108016b282f40026d5b5b800a00800c5b009e8882220802ec1000abc876435915c0018cac774001008001e701a96480540800d69005a5480120811147001890803203a3fc0048081798300034c804e031520001080f4c0001a57391c001008478e500021c804e05d87000060808fd50039548038080070902a10c80ae0800199080040f0222090064,
  0x39deb4005c08012fd2afdf481da0828ec50006f8809c08e271d0000408028111db000141d3998005a0326e4001c081387d0004a48008081bb4001608023ad001020801e0923ac00060804d29005bc880aa0472b4003c04f004003408000492a4dc4800c05c73c0024bb30a4005a08000a70ac3b08054024918001e060bc4001e0939f002d209025ad00004c80240828ced0001f480ee080b22d0009a8819e0807b4f0042e480a2080052f0102a8806ecb7bd40028085d62b0002048036080993b0009308056080125f00ec9c807e0800107037898807c1892d0010a09de04014208001510101e88042081893d000714802a16da0001f408008f9010a6880180801b6504e0f88040078fa8002408049190097208026128204007008009ef0043ec80500800a75001d3c80d20810d230002b0804e0800cb502a11c801c08003b9a3481480142d6f0400700801aab001134807e,
  0x5e204003008002d715515c80460802dd3001e6080ec081b10f0005188012080006708002dd02bd6d0082091020000c080c853000c18806008009770172c880ae080042700f63c8024062bec003c02cc04000c1c3d1c00740489dc06b40898b8700001c81b60b52a3b000008801e081cb71000434800a282f18000c0a8150000ecb8714000408016c3001a4c80aa080013d055e5880603d6a78002408f14cf0000108094076cf8002008005571a7f288004080001308003d10dc801000c080010d019578800e02300c0064080004707a5ec80600803c17002634802a08000e9080018d07e211002a0196d4001e08032c900e9a0800608014e3002814805a0805135005fa0800e5e051c004081e04c00360800599004ea880500803a31003838800c0801b2f004b208022080a3fd0030b4800606b7f00032465d04001020a24c008a39265801740c7a1004d0140450003c0802861000a58800a,
  0x8005bf3557f4825a08060850014a8812a17f8740044d7d124003c0395e402e808001b707a084831e0b42380006572b540040051d44002a428d4800181088e8001e080157f0b6304800c08021e5000ce48044080038b04eb3c804810000139f91c4801c838404007e211668001e617f94006c08026f5000e1c8074080324005208026c3008c2880080801f910021588016ce6bd400180800edb00251480183b9b5c009c080204d0c7fd4805408005ad30824480680800a81026b9480e8722214004e0801ba70015308150080343700603080ea08007e1be5354806008009fd0e3dcc80020800445008638806c08017bf001a00802a136424003a080029310dd7880427d999400320919f0006c026608006c08002ab00a9608322080079f012a448170080f25f0009748118080c5db00021c80021ea8b800a2080b0fb0007fc80d009bdc5b00000c8146046bc80066,
  0x80016f068888803c08001b70bb39080120d73fc000a1dcce8003c080025111ac60811008000a3050fc080ac450198040e08006c500264c8012aa98f800321eca1c003605fcd80036c25fdc00a205fcf8000a0800805303324803e080a3a5000e08801208008510027c48070026364001e0737280002080157d002824800a8061c001762d368c00600801c4b0049b4801e5755d8000a08035dd02478c80502219d4003c60658c01900800b8d00627c831e0801ee30d14f08030163b90045e08000351b19548052080006104f4708008081cc0d001300801808018e5005290803c1503e8001208004b11c8b44800a08008bf002b208020080207700e1e0800a08002950519fc806e0835d0008a08001eb051e14803c0800779060dc480520800923896dc08048080526d000570801216c02c006608045c700054080389650500028080d16900078080140802ec1000a788016,
  0x8075890004f8800c025ec000540802e390091688086080031d0800481006575004e08201a10005f080a008000b30185108018022080000e3103dc000608273a90000b8803608001330114dc8040ca3d04007808123cb000954801eca7940009e0805a4d02a1fc800a11de10000c0802a97000a6880c633291c0026080365305c200800a0a746c000c08002a10617c4801e080084100205880a868bf9800fc08013f30087f0815c020cb8003608002510569c48074a05b2400520274200078080170f020a3080660800e71002a0c85162af85800360800d870054fc804872b85c000e3997600012080024b00fed480063fb3f0003c0fc84800365dc044005a08313690003388088080136d00d51880180e6ce8003e4d3f84000608018b926bc908012080009508000b303add50042101e88010e9a8acc00c608012790227c0808e3e87c4012608001e70225a88068,
  0x8028bd0087548050bd20e4000c080fa51000dac800408003130065dc80064b214800a2037d1c003208003291ce37080100819a4d0009308006080025901c53c806802a20c004009f624007a26cae00028080030502a69080440c9ea8005843f788000c08006f100d740801e083f941000084805c0803497076384821a092508007a020e8400400c410400380807c400fa0803761000840817ca915a80460597c1800360805323006204800c85f05c002c08008c331b52c804c246fe4002008111fb00047c80300349f400665982c8002e03c3b4001e0805fa10013508036080050300318c801a086df2d0000b0806608337d50001cc8048439d14008e0c2b08006c08002f902ffa08050107b00004e08010030df444837868791c009a0800241007d40806e3f38d40046080014b0104e8808c08026c904b2c0831236a76c0022,
  0x1a7a8005608062e90003a481f049419c0240023064039004521c01aa0900780036080055d2a398480082a9be4002808004eb002db48020ca160c001ebda910002a22a0fc0046c7f350005608222550001048048115c8400160806fbb00073880060805c0b01971c80260a80d0000a47a4a4005602e910007e0807af501007c80300801d87002a2c802e093438004a080933b000214800c0818ce30014b480280803c4f000744805c08b56d90000bc805a29b1f0001c51bf58004a0813c99003154805a0800161a5043080e40790e804980450c8002a02fef4001e0803139044a988082101b5c00120804bf70225c080360ccb34006219d1b001ec080349d00155881562a0f8c002e01ae50001e26fa840002039f500052080c8390046a4801808aad6d000054803c031aac004209bb2000ae,
  0x24b6c00120803fdd000b00803c0802f7505abf8823405daa0033437e40800080998180028080002b08001d30d3ab9009e0800b3f2e85bc80180803cdd03784c80420828ad10001e880240800b9b009ca0800409202800420801ead01409480360806c970014b880060d1c1c00380e9df40028080082700837c800e025240001246e1f40052080b4950004f8812008003b3022a2880980801a21001aa880240800f0d0ff14080be6acdf4028208005c915ce40821805ff30040827100000220801ad7004a64801e08060cd01d580803043356000320827031000224801e0802345000980800c021068004273904c000a080384700eb508018c115200006149d6c008408005150072fc808a08031c30007f8803607e24c00563ab2e000ea08041f300061c801e7eaa3000068d2f0c000a021b10000e08029a703c9348040055fbc00140803209000904809a,
  0x81fc150000c482220801d090013408042062f2400180803ec505798c8004080fe9b00011480120547e0003c080991f003f4880086567080022080194500797480c00800ffd0092ac806808261fd000584802808001df040194801e080042702d9a880060805827001b24807803498c0006064b90004a2800fc003a080057744485881aa04f83c006805980400fcd2704c005e0ee1d0001401bdb80054080013317aa0080b208003b3007e5481940775640288085c49b00004c801c0802e030035ac80c80a9de400be221820002a080bd7100044480380803d1b00d41480220800943024198802a08016e100d74c803088b4740074030b540010080de3b0001d480181be6f4000e02989000101b91b00002080642b00169480a20801a050022488016080a8c1004644816208fa7fb000048822816dc5800cc048bd0001e09300c001e08029bf0161b8801a,
  0x80078d0165c880e40803a15057ad08012c35c0c002a5bb9b8000a8bdd3c00ea080fd9f0001b0801406212800222c216400680800e2f073324803a063240001e0821c61000b7c806c044394010ab99ea800220806c3500075c8176080335f000c88809408006b900dd4081340800d8700428880f408022b700cf9081e808917d70000a080ca08059e9000b34801e08003e5003d508030080a543001d10801413ef9801f207dbfc00d2026ec0004c08000b5027108801e0802ff9007eb480c6a87020002608001b730c424802808003f100d05c8090440c04000e2171c8004608012530024b4800e0841f81000260801e08006a10fad6c802a080151f005c90800408012b900c5b880a20801d3507128c800c18aa6400b60803aa502360080d2024d04029a08ab985000028800a080052f00cb34803c08000e33b3bd480540907ccb000024804a40ada00034279408006cb716e003ce,
  0x33146c00060887d73000098801e080029300de64803c16ba9c0082098b8000e0080083304cfc0803618e17c01c2037ed00238024ea0000c054978008446764000cc096e28008c0804fff00437080e8080042500bf4081760800fad0106b48072080ede300061080ae080783500c52480160800c89722aa8802c822a700084080009d08000d308d0b90004080944b002400801a080028d00a49c8052184878004408013ed0019a080d60800047035dfc8074098ef4004e04289002446665b800680808fd5001d688268080a715007c6880540800067afb120803c0801ac901c038801e0593dc000208029e30145a8804e0811ddd00278c813658416001c2a62f24005c10000494fbe6c807609fbb8d000018801208004a90040ec801236ddd0000208c9ec0046080100f009f6080800847cef0000e0811a08072f50010548004080173300c2048038080030104cb1c80b4080011b049124811a,
  0x804f670065b8818833e2b8003007c1c802ca09a33c0022080243d034dd083b008001fd01903080783b53a0003a030e94006e01eaf000282ee780004e0800cc70180fc800208007ed14ea60800404e1080018080139f0045a880540800a7b796e00804208001eb06231c806e0801e4f004360800408f38a5000048801a0801da5001d84800a194f70000c08020ef00f1688012080089fd0416c80360800097017f28800208008510136848064080903700b364801a0c11d800dc0800469087e10833633efc4003208f72000422d8d1c002403a4fc00100a8cb400f81c35d4049c26e3ec004a080009d0180e8800a088443f000024802a0835503000330801425a6680010080065b03e8c8800c08152d7001830800c0806bbf003df8806204d80400165eea3800bc080d5ef0018d0802e08000fb0a617c8056080832d009158801201d15c0052d229a0000e,
  0x15a3d8017e08024850015248042906738001a3662fc00580828f790002c4801208000c1021840c078080037302b11081e208027e3004364803c2e069c012c0804c0100037480ba07ead8000405184000122a12b400361c6170002408159b3001f6880901c3ed800386b6458001c0801c2d00efa0805c35036800a2080541301577c81fe08000c701c0b8801c1b5df002f60a4c8400220800df3002ac08062080440b009ca4801c080037100ef7c8036080083319eaf880140800d2d14e850802e0806a2b0062f480540804b3100243c80301846ec009e3039700028080001715f6c0807a635c5400161c7b2000800800101038720802201d6f4001e080008307fce080420805c1d0121ec8030080df850002ac800c02b2b40012084eec9000180808408001b1037488804801a8f80084047520006c0801af30098e8801e23c8bc00380800dc90015948052,
  0x111a580036080263f0010848042175dc8000aba7a4c004202d2d00162080f56b005724859c082901100008c803a08057d300330080604adfc000148bbcb8004608001fd07d25c8006080147105c58080360facec00f60807d3f01015880147a3500007816cf1000540806db70037a8800608001b715190480302352a4001801bca4001c02736c000ea08b08001c08032a7027fc0800c097809300001880ba37187400d40606d4003408791cf0000cc80860375f800240800011818bd080540800a49039ed8809a08001c901c3d4800c08118e500051c806808ad2400720800b9b06666880ca0800a8b001df480e67d5cb8005a05335c000602c588004008000c51c2498800608005b315d0ec803608043bd0003f08006080015105123480320803805001ea0805e04290c009c13f704003208001cd3e3e8880cc080003d08004071320110030080358f004c7082c4,
  0x618dec009c080274d049dc4803c3a8f24015c080364f06c06c80d401a594004208002592f5d00808a294afc0042080306700078880f0033c28007626aa44003082a3ac00180805deb0013bc8006080002ba15e00800e081a99f0006d480120800dbd022640807043a9a0001a081c77100094c800a993018003c080465d036f6080d20801aa7008ebc80960dc7d0002001a8d0005a08040a900065c8012080040f014ac880401d3b6800360a0774b00000c801a080081501080880e206c08403a4080079f02170c8154080410b000444802a08001371ca4f080147c4c68002206f96c034adb56f000520803d2d000b64809c36b3640006d10e38004408015170012e0804c08006530095e8800609078c0018080017b08001b70126cd01380822945000654803608002ef095df080682f7d60000c0801aad022448802a01e4e4003008002b34db7b48030414dcc007e,
  0x1c4fb000400801cc90007b080200f671001c2086175d00014c80640802e25006e94805653e6e8002a080044f094ff4800a080028304c7d0805a080025107277480a80812dd30003fc801408000df010bbc80703f5754006204c400000a01b77400b632a380001c080188f0c8f288018080170f009a68802602b72c002a019cd800c6080063d7e46c481d8081c94f0000cc80f80800a6700211c80160801faf06e6a0806246127c000a08141070001388122a9df8c04ce1cb688000a0800bcb0023c480060810a6f001098808c632fb0003401de98001206ef4c006008024c505f5ec801e0800949097cf88018084f18001a08004258cc2cc802e084fa8002c7f83b00006084e35300035c801e08075fb005668803c080739f0031108108b717c002e80cca3000781c9000001008032cf001260801e08796c0012055380008407fe480072,
  0x800175080021d0231050012240a00004801ba300090080ca93001b50802e080003b158a9c800e242798001c0873dc9000060801479a66800280800d1348556880a8045858000c23a0c0000c080050b0821e880cc0918133000030802c08015c5005b288042080356f000cd480280815ae10000fc804a049b70004203a85c002a080089f0576e8808208070ed0094d480502503b400a804154c011a081a107000550800cb13ff800100802bf30017b8802a0e183400aa08018b3184bb080300806e7b003ef080cc8b74b8006c0815d9300302080ac08a4ae500001881402c6d5803722327cc007c510a5c002a080025f080030100fca9008a0801ec50a5804802a0b3010001202892c001808000b3080010106bf4d004e0fb7c0007a0a942c00121acb88000a234984002a080227f001d40804e080dc9d00030c81040829983000514814408003730071ec81cc094b6c0086,
  0x8001cf03d31080480806011008300801c08001bb00bfb88008080c5db00029880160805afb0015548012027048001809c8e801aa493ddc0192082b14d0003c0810ed746b4000c3144fc003e0803509002a508012084c5c50000c4800608027530041e08022080ba79001584801480d57400dc08017ff03d41c803823f1d4002a080135d00a988809a18687c001409c1c400460800d010012f080c20c9fd400247de4ec00a008001393d518c82c6ca2a480126091602900001c80669d9360016004782001040800167064fe8802e0804c150020c4809c0e73cc006e209e8800764faba4000808001bb05f35c803a07e3180014c719f00064080156b001ae88018080029321d5a8803837481800ac2980b0004415cc98002e080576100072c808608018770030a0804252eea4004c080085153442c815c0800a61683cac802039a79c0654,
  0xdb5af0001408002cf080040701dbe900064a35b4000a080055104291880ba993e6400f013c3ec005c081eadb00047c805808019fd065e1482840b666c0006080002950bbf88012080349d00b06c804208323530001d08180083f5f90000d08024a77428006408004a302b3808230088290f000020812008008058784a080820505a400260800175012c50801c787a8800c00802e7f0155b8814002e018001208039cd04f96c80165e90980008080bf6b002848802e02975400720804d9b017a18801a080026b08006bb0069bd00464c9f68007208011a5004554800c0cd6a4001456ab6c0034080025905cd848030062304004e02ac3000902c103000444b8408009a18da04003cb534c4001e080064d95e92080ae080a4ed000174816a08010c1000d70800a0808f45000744804482beec00cc01ec74000c01fb1404cc08008bf001e6c80420800ceb74dfa8805c,
  0x80685d00b868801408063d9002660807608009eb140514808008010b108ef2481600802eb102e914822a080011b035960808843dcd0019a081f1f90000dc80160800011409b3080020800dcd6cd0ac80ae080136d050bd080100815d0009005ec50001a0b16a40024083408b000794804003f95400d853ff3401d6087411d000028819c08000e301c8008042081a8a50004bc8006037fb0002c082aaed000188803c08042e30144e08070080024b088a408194080028101587883c638647c0004080043f00bfac8024080064102fae4802608008ef007790804c085888900013880ce0804f750002e480460836dbb0000f0804808007eb0f4f20800680982c004a0807bd3001280802a306fa4001e082ede1000790830004e1d0000a034dac007e08006ad2e10a080f208017f3024d4c801e30a0c0003a080019900a3148060085d6e5000264803c08000ef017604804202f4900032618bcc0040080121f05589c80ae,
  0x8006df037fd8802a080010d0472fc81360204180186080125f00209480320de23800581f7b680006080019108003d7009f8500180800ae586b6bc801a08d6b5900003880a01447f805720800191bb685c80060807e470004e8800a08002e3280b3c800e44ba780040080963b0057788026051c34002a01bdd8001608006ad02dcb4802c080aceb000f4c8018903cbc002e080e95f0003a8803c08000b5080018d3062a1000c0803c65001518800c0803f0d00273080321e47ec027c69f2140232652c50005a081ce89000a8c80480800de54f050c80aa33a498000a0802b6f0272c4805a01deb0003c657168000808006fd12ea088004080178d06cb408006080046300a44c80a40800c6100837480225069b800380b35a80076045ef403c0074304001a0805f5d002ee88066080624b00071c801e109ff0001c0804459008028807408008270807b0801251ea4c003c0971f9b00001c8046,
  0x8003050050e4800c0800f4d00805480280831a0f00024c801a080c83900073080583a9b00002a0800cf7011a6c802c0808d290002cc81e608005bf7a3b18814408008414a140080580c4530004208003fd760c44802a2b59a8002008bcfc300006880d008000e9ab2c28813a01ca14010043e9b40168281004006608020e70076c8819a292b140184081f59b00120c80260800de500560080040800d0301e648800608082c7005784803e0a1590003c32d598008a0800cb3256a1480282c4d8c00020831d00018080036d065260800a08010af00b85c803c080029310259485600805e570003d4801829759c001c080025f00b99480426065e80006080076d00be74808631d69000600da350001e080ac5b0001b4800408148010000e4808c5a29fc00ea08005ad02642080060800071991a5480165e23d800320b1a1c002208000ad0204c0801408013f900735880361699c4005a,
  0x58d130004a0800fbb00dce48010080016f100fa4800e08002ab00e66080040803ed7012cd8801a375e3c002208004c101a8e0805a843954003e080c07f0007d08018080c0b3001340804c1a3f88003c8e9770000e07ef4c003a08006b968aa20803208170d500058480a6cb1cf0005a080955f00026480020857287000208802208003fb0492fc801808012d100453c80180808d410033b48014083e8c70000ac801c083964003c17f37c004a34c798000407e7e0000c0803637075468800c0800d79016290804808002d702b92080140824ffd000098801e04954c01c808005d517014c8070080021d3aa16c80b445021c019a08077cf008b70810c0800e096032b8806861a2e8032e37d67c003808012c1005194801008005039243fc806c08038c50006b480ba080008b353670800e02f17c0042082a197000250801808002770c3800814e52a4e4001e08048a1000eb88032080082703227c803c,
  0x80063d002844805007cbac005e02f9100096080015d013be480140527b4001c080021d080025100837d000e081273f000ad880245db92000a8080bd71003fd0806408006f700b5c8808c08000e9019c90800c0800313007918805a0801565000ab4801e080a7c90045388012c59dbc0046080055d0d6cf880321e4d9c000602fc08009c68f8d000360a4cd4001208018850067408030080069d061ee0801608001a50aaafc80b40a3341f00000c806e0364300042081c05d00009480342f3fdc005c8c37a400300800a630017fc805e08042f100e610800ea3fe14000601fd18007808036f70015e8807c0810d35000660814c0a6a6806184495a80016089929900006c809808376030005548054088f64003408000b5080015d020ea50096080977f00294080120891945000054801808203150003e48012081acb7000348802034a8580028080005908005b307e64900203e0bd8005e080229d01167c8066,
  0x808209008e44801e0bad38009003d848000e668a04000c0324ec001c08002d70c651c807a8dda3800660809f53001fc4801e066e6000a80800ce30019f08048025040027405dd6801200800e570096a88072080019963690c80424d775000320804e0b02f5f4801e08001853b2c1080661c8a04001808013af14b544804e0800161105f08806008008bd2c2448800c64546000be080570100a974806e08217b7000d48845010eb78000608129e30001cc8094080028115819c800c090204000c177f54003c0802a2f0b10b4806c08000e3736f2c811c184f54011e264300027608009430c3ec480080805917001084800a080c1330008d0802008006c50424f080520a1afc000c08034d300095480140c57e43000004804e068630004c08009e30023b8805c080003b13a1a0801c080109336bd7880381554e800cc4104a0005e08002092df0fc80e429d3e40378,
  0x83ad8d0000a080480a84f0004c5271d8001e081a80d000444801e080138b002c40801801cd1000384d7260001e08004a3011234816c081676300270c81100f783400d608008e119a940819a01b8e400a0080015d08003e50166ed00c00805281010a7c802c080003d080007f144f15001c01ca9400080a2f94004008112270042848024080001f3201cc8002080096b01b220805801fd1000360258e400060805b2b00e0888126082303500027c800e08005770123508160280b90003202146c01b061f124003a263fb80026a6825c0066080b0510017c081a20605ac0038080399104401481de8b72500188da6e40006a3449dc00200c2494003408039bb05868c801e0807f1500058880d208031450008c4800e08009ad0771e8808808231cd000918801a08002812fef04801293cda000040800853501438806c08000115be00080300800aab13c9e080f6080033501038c83a8,
  0x370bc02a80804f9103673c81c608057a1006c90804408001670800407017db900460800d3d003cb4804a08002e70237b8800a1294d40026038848006c052f300052080574700080483f808006b9039f04801608009ad43ac10803c0806fd7000f788002156584001268a790004608000610d9224803c080503500ae248014077e3400160800a930fe2f8801a0801fe701f78c80360b4f32100000880420846c3d0001fc816c082746f00041483a808002a1006d8c804a030b68001e6dd974002807923c00300804e8b000f3c80300286440086055b80000a0a021db00000c8002b85398003a01dd5400440800cc700adfc80dc080041b00d05c806c147f3c000e09c8c00030031a60003c0801387003b388036083e8a300025480ea02dd78001e080197905fca480360800eed248800803008394b10000a080de08182cf000a548084080189b020c14804c080090500d49480c801bddc032a,
  0x1eeb4400780800af164743c802c21f5a4007208d3e800d83aa5b8021c45406000d2d161bc0018080637d000f748084081f18300014c803a080156b07ffb0802681787400040800757030eac800608088eb011c10807a0feb4c00ca08004d512d8488008080042702e9d88046032c34006008069bb012aa4802a084270300016880845502f00006080217300312c802482ac7c00740803fad000dac8052080003519e45080800806be10066d0800a080007f5e1ab48054080b54b00069c805a4559a0001813b03000600800dc70029708030ae8bb000f801f9a000400805fbd0028e08054080ad3f0003d8810e085001b0000cc836c080909d00330c805608029c30115a8800c0821a3f000d40800a8c3d24008a0800617092ec8805a08005b300909c8018080732b000ccc8014080512500414480181db594002a4a3738000c08006790053908058071ac000020830a790007dc8088,
  0x8002f9080044f008c050096080007f04686081080811e5d0018f083ec093c2801d203075c001a2d4ee0006a091704f00003c80263be1c000480802db50041f0801c0800fe900ba488032065a4400540819871000a4c805802abac002c080257304408c80f6270628001e0800bcb19fdd4800409015c00504a50cc0004090b04007a3bc8d8002813c9c800300432a8018808005cb3e42488102080133705a31c802208001850123f08078dad2a0030c080059900715882e4080052904334080160800c0700228c802408d0d5100003c800808004b101e4dc804801cdcc000a08011ab0018d8805a080485b0003fc81bc0800ed1073b9c80061694a00008096e90001808000c108000c544d8e10030080028108002ab019641001c08023a7036a98800e03c2740028080055101491c80e60800e270226108228216f80019e0800859003db4804c06681c001e5fb9b00012080931f00d9ec800c,
  0x800095075840805410dd180050080030142f818801e08006f70038b480d0080063d1052ac809608002a50e10f080f8080118321c0808018030a30004e01a9b4000a080037300636080541b16c8006204ede4000ccc39c40028080027711742c802c070b04000608024190c91d8801c08e82a3000030801e08025cf003c2480740800c5f00412c8004080010735c04c803009789c00020823c510006208034080f67f00643880620815db7000e8480f636fd880204080025104988084c20805777004e7c801608030550212d080420ade44000e08021b300347080046432480018056208003c062880002008024f700d040807208170530000a48024082fabb00014c824c080166f001d548030ccf6dc0004153dec00180802a01021504802408002ddb3037c801808062dd00141c8036711900001e058e3c00380803d9100979c802a88180000520800fb5000ffc80260800b5d006b308022,
  0x498af402e60806b5f000318801e0813b6b0001ec803e0805b790129a08054080220908cbe8806a0804bf1000354804a080587b0065b08054080008b0557188024080de190031a080600826239000f20808208202fd00033c805a0a04b8009c18a290004a03a114004208005297b8108802808494c9000078800e080150b0753d480580d1f340038082657b000af4812420100c04860803581000b88827c080a4ef000e40803c08013df00307880b4080020906b2e0806e0806d93013ffc801299e060001208418d5000064800a93bb38000c081942100009080803f8b30009049be5000304f8a70001608005cf065c04806208041cb000760801208001b701a1448018080078d0217cc802401a464001805065c009a08004c70850e08020080015d01d7e0800c08008710540c8800a3e0f4c000804414c003c08000c7107e1c8016080582700108081040b6c2ef000008858e049d1400be106fe00090,
  0x8a9b3b000020804008007550080a0818808001cf4ec070815c08002ab0062c88064d45290003008000b304b690804a0800509080085100455d002e60b1c000200800aab037300815667f0c4021a1012e0003c0800d8d05d9d880a8184908007808000c70172c8823a158de40002127f700006086736900002c809c59024c004008014e3135474803e055a50004608000b501be048020082c43700025480244f268c0118035db401d6028fc001ce0807dbf0058ac80160801d63003af8800c03c7200042489414000e08111ad0001c080184513d001001027b0019a080006b08000bf071bcd006008043b50008fc801c08006fd0052d48002080473900c26080402168a00024301e48005c0801f51069620801c03658800d408000e303358080280801297220ef0801e1c655400c610e9d800de0805a7f013914801210e07800329620bc01e0,
]

theorem S0 : RSFrame.seg 52065283000000 52065283997396 0x410400000110500155040114111050415410015410104145441001551014410404104011504405000414510050400404010551004140040411411500514510511155150114554111414414515411515545100450155014550414145010504414544514511410540454555510115110114551454514515455451555515454455551455515555555555505555555415515515515515555555515555555414551544555515555554555515155554515555555454554555551411555515555555155554554555555554515455515515555555554555515555555555555541514555555515551551454555555555515555555555555515555555555555555555555555451415555555555555555555515551555515555555555515555555555551555515555455555555555555551555555555555555555455555555555555555555555555555555515555555555555555554555555551555455555555555555554555555555555551555555551555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065282991808 0x0 D0 7594 = true := by decide +kernel

theorem F : RSFrame.finOK 52065283000000 52065284000000 52065283997396 0x410400000110500155040114111050415410015410104145441001551014410404104011504405000414510050400404010551004140040411411500514510511155150114554111414414515411515545100450155014550414145010504414544514511410540454555510115110114551454514515455451555515454455551455515555555555505555555415515515515515555555515555555414551544555515555554555515155554515555555454554555551411555515555555155554554555555554515455515515555555554555515555555555555541514555555515551551454555555555515555555555555515555555555555555555555555451415555555555555555555515551555515555555555515555555555551555515555455555555555555551555555555555555555455555555555555555555555555555555515555555555555555554555555551555455555555555555554555555555555551555555551555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065283 * 1000000 ≤ n → n < 52065284 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065283000000 52065282991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065283 <= b) (hhi : b < 52065284) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065283 52065284 RSData.cov b hb hlo hhi
