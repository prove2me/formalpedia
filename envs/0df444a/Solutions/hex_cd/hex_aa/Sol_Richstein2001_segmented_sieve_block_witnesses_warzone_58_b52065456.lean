-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065456
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:10:35.016958+00:00
-- url     : https://prove2.me/submissions/30e25bb6-c3d6-4315-b4ad-dee0c6f653d7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065456. Every even n in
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
  0x8001eb08006ad00d485003401b7a4001e01ed08001a080074b00233c80120800923003e20800431c9380042080151f1c7e8c800e080007f12c8c8801008005fb2ec5a8803c0b0ca0005408002e7271c38803c08135c50000c08012bc550c003c326694001408293c300006480040629f4005aa8bdc0003608013af27ba6c800e0804f3f0036f8804e08010f336a5c4802a080166906b58884c608003df0e75c4801a08eaa8016804f628003c080023b1c8a40836008002e74e9700801e5a8b0c00220800d1f02a180804208005ab0054fc8006bc36d000180536400026080097700bef480066ccf380040aa6aa8002a0819b79000174804e080279d0078d88026080002f08000954b0dfd00160801565000d8080140805d0b00c75880280800f4f2b6c388030080c6b9000ca8803c0bcd90001406de98001c12f030006608002f90310ec8008080e0b7000b44802e26fc58001a0834f870001049636,
  0x7021f4007008016390035348012b951280006155fdc002408002510b697c80da08005cb004db080f0077e90003c08efc530000688010080a7930095b8802c080059f35bbe0801e08141c0016080037303b8088062080159b000d4c802e08007e19f5e6880e40be0b0024608145bd0001d480140809ebf0004fc80364d449006121f52bc00160824dc30000608008080014b08001910660b100300c98b0005e078b340014080cb990002a480220276d8005a0805ed9000264806608006070037c88044081798300044080040773e8003872c7b8000a081ce1900009c8048082f5070001a480300825ebf00006c803e081ee95000a28805a08011812e9d0c80340804f09011004806c031254006c045d14003208001c90276388036080162501a47c804615eca00044080747b00db88803c080016708002b3023d21015c1987480022084116b000084880c0808245006bcc804c0cc444000c080133700201c8020,
  0x8013571f18388008080b6870002f8806608001991e42ec844e019950001e080d4e10034748006083dce1000078803001d8c800e608005bf00377c81ec0800e71001c84810608000ef0c81d881f408377e7000650801001b93000245c8d88004208000fb01f3ec801808a90c0032083ddcb000130808201d9dc0056027ce000120524e40004391e84003e150f28004c08007cd00ae60800c08018e5009eb88026082d2e7000ab480a00b5a7c00980c0c1c001e083256f0000b0802a01c5dc002208004256309d8801e15b664000c9bb5cc003e08000e957c028805808000dfa21db8807adbeca4019808073df000d3481181cf41c02462f605801d602fb6c033a0869880006072534003808003f13f12a48036c07e50005428eed80006c8f2fc0046309270001a46120c000c3962fc001608f510b000018800e,
  0x34bf000b4084ab0d0001c8824c0800a1f0415b0812e092d1c00880800107080013701c1c500e40800f4f0655d480980b4d0c004803e4c4000c08e3cc00f608427370002a880400910680044022670022c0801a4d028ba881880801297029e78801e0954ac000cb5105c00460801345101898803c086dacb000030803e0fe79400040e628c00020315880066055d2c004c0583bc0020aa06a4014208003fd01578081b008000716b0a60801a048ae40048080433700866c8060084f5e50000748040021b04003009836400a2080de610001388330022428000e0801e6d1748cc8030080009d08000b33e560d00ea0811bc700171880301ae2e80070269f2800ec0800527010810800408320f3000108801a0a22d3f000014806c0a3904000c0800c730014b480840800859024ca4803a08002570800269006b59003c080014b199470803e02654c000c0803fd30496cc803a,
  0x2e6e4005e0ff6c0059c08281cb0002f8800c0804faf001010800608091ed0033648034080007108000b502d21d0026080166f0124908064080060d016cf8801808006a3003d088062082cd8b00071c807208045610076d0804e7066640148080077300b9dc80b608005cb00b9a88052872fac004a0614c0002203a1640014080016101d5cc8034157e3c00f0080041b080046300aced004208094c30004388018087eb4d000108801a4c5a54001608010a5158568808a09f98400320800b2903200084b4158bf8001e080137b070ca48030022734007e08000c731350080b60814563000b2c8036081de15000148806a165a44005a08008f9005820805a080265900e7cc8072061e4800180803109000f188014080128f0b0d708070942ff00032080f1a5001e14812450ab6400242f8fec0018d4d59400560f25000048080eb39000410800a08003e50800443005d0d00080800101080013d011d7d00064003c00028,
  0x8013870015d48102081177d0003e880700802ce100058881a00805cc301c8e8831c08023a711d30080080d39700076033324002008155f50001dc803a08001b7080026b0159f1004e0801b59015c3c802408027af0b1b1c805a08002510142c880f6b96cac0108502b9c0026890f90004e041b7c000408259ff00105c803c08002816d94648038084425700008c80280800f0d5cbb9c804a76cd0000900800577003e6083d008002e3005ac08210080035b0b6ca080aa266d4c00060801cb7005540802a08019ab00175c800408003a90045548032080067f012e0080060945e23000014803c0810f69000fdc801c080a9370002f480847d5bcc002608016e104fd50800c08012af00a988800a0802fe702978480ae08052e5004158806e12170c01da3c52780036080095f0071e480be028e90006008163810010b08162080842300d524802608000b5080016f01d1a10034080cbd50006488060083966700022880060610ec001e0800355039630801a,
  0x8290bf00018c801e08024670861d8803e082a6670002e481c6080bbf900030080863a31d400780a55fc01aa20cd5000640800e7d002b388024162f600026080124100bec4803408000a76c1c2c8048037c2c004408092e700530c80520803d970007508030080079d002c1080ea5941d40008db925c0178080539f00273c8126080328d047190832c0802a1d00c1a88022080096b0433bc800e32ba980034080049300d410803208006bb02554c807c080457d02625c800e09e342d00000880300816c8b00039880f016e0b801b0081991300009880e80801fe10446288062748fb4001c03bde4000202c648006c086e9f3000050804635442c003c8f442c00842036ac008a09e25000320803cbf00265c809008001c1080023b07a92500040590dc007a08275ef000b90803a08360e50004d4806e099ad0500002080c40800c915d3e588060080062b0031388012080a4c500057c81a007decc006c,
  0x17205c0012080189d018b88801a080597b0066348028080040f00a70480140804c79005854800608067ab005bc0800684f5bc003408003e503ef048006080085d49a1c0808608004cf126d0480280800a93002a0c802a080130d065c10801a080019100eaec80841134f4003c0815ad900023c802ac70688004e094c82500001c802a08055fd0046a8801803e25800d208007ed262934800a1ae590001a0262f4003a08019ed0387d880500828de100008880ee41f1cc00fe080122b00ef3083f60459dc011a7bddb0004819e0a0027606821c00060817daf000d88803408007db002580800c1a2e48001a0800fa323662c804008032090038dc80080800b57006f048070056eec000606ece8000c08000e31f00e080268f473c000a0800a97054b408072082b83700018c802a081002d0014b8800608168e30005dc803015b40c00240800e3b3223748042080000d58d31080661e85bc0060,
  0x259d0009c080f5b1000668801e06316401c029cc7c004a1fa94800a0d00b18003818e87800240800c8303673080640828007000b588060da923800c6023034000e07e800000a3d4184006c1c2bf400146dc1bc000aa60c9800140f3e300046080092376f2b481340800af1005d9484ce1619e0027c06b49800100800d03110148802a080051108b88480080805dd7000334804e04a7f8000a210cfc009c0826add0000e480360800be10014708020080024b010450801891256000760805281005bbc801a0800a310f55408064050bf8001a080035b00a00480060800971011a5880524c9ddc008a080028703a200801808001fd02277081fa12640c00660800aab00c970801e05c254001608001af2ada8880060805e6900030c8012080363b00a548803c080037719980080063535bc00060801f0d00160881c2354d1406e4,
  0x49984005207e360007809d8f0012e081ca3b0000f484cc3d07ac002a0800281db9d98810a0801a05002354805208113890000f0804e0804505000ef480860a44b800066d06cc000a0ff1c80020080007f19331880f408003a9070200801e08003df76a6dc818e08066cd00b84880a80b80d8005208050c900153c80140836d79000704802a08000e308000e50a4b89000a14c0f400140804d5100b384801e08011c50fc8c0804c080062f0047b8810e08018ad0254f4813e0800481caecf081aa08009ef001b0c80381b70c402081000641014334805008022870023b4804610a6d0000e123f9400040dd42400500333bc00220800a49012ca8802608000b5305b4c80042375040042062f70005c327fb80006d099dc00908a78dc00b4080565d01604c8102081205b0028a0802a058c3400062a3e0000281c71f0000e7bc934035e08014cb0019388014,
  0x631b180030375198000c08000470a15e080201c56a0006408036070012788042088f6c30000248014080dc0d001484800a06004800681a9a0800c0226b380288049978002e08013bb00c174809c01dcac001e3bf65800440ba0a0003a1fb42c002604d7a0002e23a57c009c05939400ea080023b0117788056080e4f500238c803678716000120aad940046022c50003c5be678001208000c102bc1480080800b3f0210c4802203f78000ba04feb4007e0336f0036e083bab30000bc801e080258d0441f8822eac73bc02ce080039704050080a408000c101f8088006087394b00002c80720801df9002018803a0803a1f00f03c805008001bb008e1c808a9658a0000408051f7001548802a2adfec000630d608002a08accc0012080007f08000a303cb41000c056718000880ddd8002a04c1a40060,
  0x19b0800048f4540002408001df8d66d8801a352c240022135900002002e540002a08002ef0164fc802a02d518000a080c18b0036e4801e08001c900abd8808c0800c730022d08096081f25b0017bc80100806943000a8c8032754900001216b7cc001808003b900d1fc80c42793e402480699a4015c5ca4f4000c080093532443c802808007730064bc80fc080222500174c83080806871007e2c825040e56400123348480018081fad50003188042081bfe5000ce4800802dd24001035ed04003208013370462e080401a40600024dbe148007208093b500063c80020801fe10596508016b40ad4002041e65400120213a0001c0802231002238816813297801da26d63c0128086f36700008c800c038d9400e47750c400de0806f17002c6880469a09bc00200800c9114f68c81fe098f9f100001081bc080b17f0072f88070,
  0x80ca55000834800e203a98000408020e305a6f080f6080166927de0c807e6754080036080008309cd5c8072080089f003f18800e14ba6c001c08009433ee20c803e0800ffb00ed68804208004450160f4800409b2e6d00000c806215a29800180800e7100272883a00240a8015c0817d89000870816a08122350000c482fe080052f030ae0803e0a82b4002808000b308000e505ea4d005a037aa0007a08ad3b9000044801e0e7a30001c080010104b6188030080973900055880540800abd00279080080802195019820801c080378d0008588056422f5400300800761001fe480482c0b24003a0800fbb4a51e880082f47480072cf5464003a080035f02289083c208008ad52559c801c082f9ff00009c8006171d980018180e880326031bbc030c081c06f0007048016080019107b048807a0bddfc006a080001d08000250c4621002a0f7d640018080161b0149dc80083e88dc0034080163d015b7c800e,
  0x800bfb002ac0800c0801d5d00403880327891dc005a08000df080015b03a43102760800241a978c480b8081eee30005f48012092ba8f000030800c0c31c800680800989002f6880060c18c4004e45428000f60800869025d9c800c08172d50002448082082b26b000ac8805041ab1800165d660c002401ae2c0042263520004e46d3c4017a83abd00198040f2000d834eb100014024598005e08138ef0000fc8362618328019e1dad3c0024081e2d1000284803a0801b05003270801294e60c0014080065b2cec648012080f7ff0003a08018080035506bb9080520803bf500b364810e080025f0729908044080b813000a88801e0825ea300040c8010082af59000504802a08008277691e8800e080aee9000454802e5436c000c817d3b0001808001330800209032301024c080009d0d977881926553e400040846e5f000264802401b9fc00383758fc0034080b9390043a480e4,
  0x4e0d8400660800115017c00800c0802eeb053708804805f608001020d52800320800f5b1043d483420b777001e60800a49104dd4801c080003d16485cc04808002d702178c8036b0ca90006c08003730f88c88060d37358000203a19c002a0da8a0005824c750011a0800137012dec80da04fda8003019a188002a28e9ac00460800061080029308c2f9000808050ef006418804c9cb160002c3579f80016080011b080015108e045004a242738000a080024100636c80600ccccc020c08ecd4f000034813cdb0984038482404c001e080327500ea6080080800239041c50800c199498005a08018f52385d480120806c7d00f860802208017e1023c4c80060839d5b000090800e080019112c02c8006080384700635880100267180006080038b1f4a3c803e836f00000a080beb5000204851e07379000ca080f4a3005d548086080011508001c100df91000608044fb0086cc8022,
  0x800f250b7018803808020690b12f880d235d7cc023a08000e5046cc0820202070c00502cb874000c18c46400340fd8e400080800301ad3cd480220813a2d000138801408004bdc26f208006068ac4009403935400b60800083029e0082c83ef0100042042bac005a04d178001e08012af00246c805a0b89f8001808d138007a080a2f70003a4809c080028d27743c80047306bc005a08016b500f6f0804a0801a7d00c80c809a8731f8001a0cc79c00040800829325e3c8008080034702004480120805d3d01f7c8800c080701901d92081260817f830000d48090027544023e080114549c8a8805c0885a1d00004080c41cba38003e08054f70015ac801008067cd000e3480240801105000dec8012080e801004770809c0800f3108da38801a06d79c002404ecdc00b807ae44000e3404b000165e392c003601fd28007e08046b100a0148008,
  0x8023e3055c98802a08003550d11848006080004704ed68800c0a2ff0003808005f30276e08034080993d005a78803008e51800380805ae5007c28806a0403bc0072c0d3b00044080b9030004b880780811705000e78804e0800cf10104b4803608029d700ab50802e43e324001208002bd083cd0801a08018c1004804802808023ef001d3480b49c396c00b40802ff5001d04816e023dc000361a552405360812239002c6880040aad60009205633c009c08161f90005848006084443d0002a880b801d6b8002427e340002c083d95d00038880040cb3a000d208676c00780a08e4000e080019108001990409d1001e0800c5f173a74804606e32800500806073011b1881e0081e2a1001468801257515c005a1f42d00028b44560005a1b0ef40072303b880018080002b08001e77a93e900981243280016027f0c0006aed7d000660801d69007a1c804e,
  0x423440048081732d00080c803402d9fc0002088db050001108042080259d000a648090c9991c0018080440b00151c80360ba1f0005a08000bf10612c800a08021950359b8805008b118004c08009eb01e1508020080399101c1b0809a097321900000c8008054c5c005808001a308001cf00adad012e085dd2d0002c0802809e4f006740810c9f002948804629b3bc0092887b88001cae64e0004a08713210000a48084080082100cdc4809a1c1a90001e080059f04965c801eabcc1800320ed1dc001e0810d890004b88046080017500c39c808c56150c001608001df016968800c8c29b000080801d890c1fc0807808004691e5f508054080d09f0008688024019fa00064146838003608053f500342c801ab6a238026a08007b5040cfc86240bbd8c001605d51000241176a8000c732b70002c04fc58000a081413700045c8012083b1e30006c0803c,
  0x80028d0800427007c21002008007b50068608090028c000088080033d06153083b60800233021e6c82da0801d090024908014080210d00971880760a9788900000c80380645a4001842df0c00360801b3100287080a8430c60003608144670002a48040080186700d47c806008186a3001ac48054080238f0296c4802c26b48c001c08514930000b4802a3c7fc800a265be8400ec058124005408235f7000c3480100c9234000e1764280010080005908000a7b94679000ed42f0400300802db304c63c80c0189094000408030d101ef6c80602c95bc0342293940000e03b8ac001008dca5100005480200252ec00dc06c62401c2019de801ce080063d9276fc81c20af45800f60800de75e86cc803e08007e1002f80803408d618000201ef74000a02160000084427b0000c0a2b6800be082430500075c805608039af031e70800c01eae80006,
  0x6dba000341c3a8800b40ef9d0006c08453b3000078842c0c94e00038080028d00d7b08010080050b077b50806c080222502a588800e02bc4c00a208014211f1fc8802408001a5099430803001a6b0002e2fddec00ba0800101080025701e5a1002a0269dc00aa0847a410000588322258084001a2e0cc00030aeffa0003408004cf08671880120801fe70baf2480061b32e800080aaf3610000088076080902300173480a429d9a4059a08001b113bd30800c080141b0011a8801c099d80002408045a3003be8804208008692682fc80120801ad50500108054062b0800260847e0300026c800a659898009608000671017248066080118d09aa70806e08009a91548bc807608054410014288018080314504a208816808004c70051d880aa08192d30007548060080163d01b97c80120802737013d90802e08008db001b84800ea6d6d80022bd5eec00060820f230007c8801e0800b9b0ad58c8096,
  0x83b075000388805208020e3002a24800e027ec8003c09e8c0022c08089b3000d0881be43c9fc00301098bc010e043f10001847f1400016080003508003e50a9d35001407987c0004192bf400f0039744002008098cf00026c80702605a400026b6ea00060080008308000b3bff4a100582958f00014b2e9f8007e080ed1f000dc480043f5acc002416da9c020608037450049d083820b348400fe080acf7000310812c244b08013e0800665053b34800c080465d000bec80d60802033001188803623631c008a46de08003620a96c003058ad0c00140d6294003a0800425006db0805a080024b00c15c801e0800c9506ea00804a0838ed500025480240804bdd00e4d48022345f60001815ba90001808004e104a58080241ffbd80042021954002608001b1080060d0125f900600800841145ad880041fe3600024238158005c,
  0x840f130002e480480801a2100394c801044a834003c4cd904007808005ab0242dc802c081f23d0000ec80280243fc001a5affe0008208008cb01899c8054080078b0bb344801208001af080050900a7d1002c08194db0001488046080013927483c80b0081079900233c8004080359900077480300800295008c04801208003c787b7c0803008c569900006080a20202ec012e080008302eb4081ea08000f12709b481f41253b40102080013d00d70080480cc130004833c9e002260bb64400920813729000190800a2d17ac001e0810823000d20800c0ce7d8006e080246b00ae2c802a157e98001001e43800123fe334001808084ef006d14800208001bbd533e0805801a73000a2080220f00480c80aa08bf5ab00003880060feca400040baa5c008608001fd080020b09485900420804bb501111c802e09cc4801a4080b82b005af0820c08314db000058804c0801de10032a0803ccf92e80098,
  0x8004810b77288018a19c68004c080089b08e6208020026da0004e07466c0198367ad400340805d3d00576c80aa0873c630001b8816008002330167e880620835107000244800a130b0000020800515005fbc8042149818005a06272c00281b750c007e043818022a2612fc00283f8e5c003e080127d04c798804811cab802b00807c8b00052880960800e1d000fb480080806e7b012d3c81360800b5700c9c0802408a50a7000018808c08172a90026e080120805fb301119480a20f54e8005408192b50003b081180808af500c1e0808c086b83300006880360800e8701819c800a08a26d3000018800c08011fb00e13080a8345ba001280807f4b007d30804c1244280018081ce730000a88006ba276c008c080136700449c80dc0899fad000024802403861c00e60aebc800483bbe28001eb0fa1c00a2081988025e080085101561c80ea04e6f80312,
  0x801777001160801208025cf0c4e8c8028a74e640002035398001e03026c0048083b4af000044801e033b200012080af7f000254804e080003511c920805408048f70044f8806008041f900d1d88262080100f03573c81ec080206305f40c800c0801ef7001aac802c5d242c00ae034a50015a23055c007408167690000bc8024080613900689c81541800005658aac800802f3cc004c08001910121a4801208010730431b8806208007cf001edc804008fa3bd00005480720800ab5003450800c080229f002418801e0cda640018d97c3400fe08003f1029cf082760782b400360804ce7005818801203eabc004e1f2d28006a08554d50001d480380803e650015f48454a98054010e7bdbf00054081aa9b000468807a242324002e08016190631c880020807a2300325c802e4e1458001e24e1fc0084080356f000c6c8020080e7c001c08008270032dc817a0801e8f08e3388020,
  0x1c4c40030080336703b4fc800238d350005207746c0012025cf80012307c44000c0c339c00060e3f4000140800511004048806010dde800d809309d3000028808242a914001e08135e50008e880120fea840078080821f00570c8002080028302d7d0810e080041b1d905c807279f03002d00800745323e70801c083848b0003a88030082996f000078800c8f0580007e080195b00101480180805e850094bc80489953c4001e080009d080072702086900140805c1d01baa080c4bf83f8000c0857cd100024083027e986c016e2a4e20010002e920004a8d5e1c00460825543000540800c08007e1727338801211d4d40024080020b24e4848032080cb9f001628804008a652b0000188002040394002a0800025406c0080283919b0010e0802d4900b2bc824c03b3940018322a4c0068080141b0c106480a208018fd1321a8800408000a33501308008,
  0x8047e1004da8810209cd7c0024149a2c0046080b76d00387080ae62295c000e08230f9000088800c404540001c33afc800984f3ee800180906980060080061102a5c880be0811a5f00041481320805d05001ab8800202ab3c006a08053ab0347d080020804de100094c8048c11854000c0801741001bac80c6080050b005d2880120801a93085bc480220233d000362805e4000e1f7b1800160800cb9288234803202f9f8000401bed0004208001a5045e0480300cbcf40006352200000e08007cd003784804c08007d3004f448050067de4001608017bf274980800c08000c70e539880020802089000a8480360801849009398843808004c702813880ea08061c70003a4842608006c5047f48803c08005ab1219d0800a080028300621c8012080158307a17880d20801139002fc480080807d1d0148fc801c53973c00560555e0001008002f503de00804406adf80022,
  0x4524dc000c080ac450018a480ee080028375aa58804e08002090d989c8024080801500185480b408303c10002ac8248081040b0028cc81e008006f176024c82e8080684b0012c480120a6568001c1c5180001804d370001408021dd0037b8801e0800b9b032c5482101b2dbc003c01cf340036cfa568001008001d3075eb8802a0806fe901694480d208007510163b0800c062bf8000656eb5400303e2b24000619f2c000540907c800669428ac00360805705000a20804e9fcfb40152080039700a1e08018038a5000ee08016c31bd9a481040807187000e3c80dc096624000c080c68500018c8014554534001c08844c000203f7e80028105708001e156354003608000df012960822808050d5017d908252083423100008482407289f400320336f800360831e4f0003ec801e7c2820007808037a3000a9080180804b1f000ec0800c,
  0x80524500261c8008081e8ad0001548028080098fbc442c804e08005997dba88800e08005cf00286c800a01b5b8003e7b2f4400043bd66c002c080adf50052c480121506080040080143327d1588008503ab8002a0428a4000a1991700014d2d498000408008ef03810080f008fa60007e2cdb4c000e0805341000458813c0802ce1057f90807408ace0d000028801c25971000180ec4c000266db97400120ad210010030555000120b93f4027207f2e8028008004e1080076d0036190038080227f00cda880400b5bd80060219318008a1bc08400240801d750089ac80146e3b7c00700a19dc000e0258580226080035b00d644800e080492b00341080420802a55002714813c09e304008a65c760000c07a6e800200197d80070080003d046308800e3d22d4001808003c708005f300a57d000c080d7090015748024,
  0x80008304d65c803a08005ab02ead080c26c43e4004e080022d071a7080caa0b5dc001408031a900692c80c40800b1b003414802a7ef978002602474c004c0803e230045b480260f9368001c3cf69002c44ea21804980800c110fbc8880061426d4002a047ef800482645b8006c080016152b6908002aaba6c001828a4ac003609a20f1000010803c0808153000968815006b258001808113bd000128801ea033c400120800061b2a638800a0807ed300371480080b63a4000a0c84f00054088098000203d51c002808049e503e6c480262520680024080061f0049608090080010f11588081de08011c5180eac803e080004908003970e77d9069c0b93b00012076c2400060210a00066080119b0056a4809004da8c0006024838001e080006108000a7033195001e027b500012020f74000a82c428005c01ce800016,
  0x801b41002cb8801a08021c7008b3c8142306c9000140802f8300d8b88070080158f003f78800c028a10006c05a85800501e8618001e080020b019cf4804e08003d72793e0804022b06000a823d510011608052ab0015a4815401c6ec004e4be9a0003c1a8f68005a08021c100090c838a092e20001a08011d13200b48064084c7990000b4800e0a9a74b00000880120808bd50002d4800c086005500005c8088b5f98c003604bd50001a080214901f0548078080035b050fb4808407267c001cae135c00900fe46c0030080059521fd5c80300802d0702a1d48144080e6ef00024c800e02f048003c0296900054423758001008005b3012af880140b9180003cabde3800701afec80248080467f000aa88208080013d08aac881dc080d06f005e1080ae0801aa70ebf54804608000a30202688006080084100272480320800095a1f7e8802a080016f02cec48030,
  0x40ac40018194a5400300a7d24003c8c5b9c000832b6e4001c08118130000e4809208032750385d0806c08070cf01656880160cea3c001808021b5002004802c31d96c01320800b11016d8082620801f0d02d054805c0801ad70057bc828032dda4000c0826d670009b480620813d8d002738802a73baac007001a88c00e0087f0eb000124800608031990036b8804c080016708006d900de3100b60a4fbc00100800d0301fe0c80740800c6105b73c8012362098003008082b100020880401eb6b80092081b4750000dc801e04e458007c080015d973d4080086114b001180801d3f04ed8080600800059035c4080380f20b0024a20f6ac002c08390d30000bc807c08026dd000f848066032820002a080307d000c5480a211b8a8001412eaa00108074f5002d0090f50002e080245f001c8c801a7170a0005476088800220618840036,
  0x5038800680ad8a9b000008804c08003fb9ed5d08006036024005008ee2c001808021af006bd4803a080001f08000ef0a1a61007e081b9470001d4809229d20000961515140012039b50000a45d46400060804fdb0003908020020990000a080298f002ea4806808763370000f480ee0802dc50572d08408080005308000592f9e8103a80800b1b17c910800808064a30048e0807808005a7004130802a997924000a0782580002080b1a9000b6c801c080082919422c801408007c31c29ec8022080b2c30008a080080490100060221b7000ea02d9f4004c080157d03b5d4807a08000ad080010f1163910012080178d0011a4801e0800cb58a4090805a0ad2e40004080040f03c53480980698a400580800ceb00cf8480080802ba30163b4853208000e50800191241f81003e05789c004608ae71500001880e60804cf10010dc80060921a00054081fc87000f988048080064112da9881d4080044f003a4080dc297d080012,
  0x81abe5000b5482e20825efb0001f08016080db730010a4800802618c0034082543500056480260278c0000a08006550033fc80d20800a97018198802487ccc000f002eb6000780b70f0001a0807225006e8c8018197474003a0803847006a98800c08003f13d320080180b9850001ecafc8c01080817551000c9c8002080107900bc80801c4aacd8010e150354002408645bf000024800e080005908001332736890046098d98700000c8048098a0c0038080469d00913c809403db0c014a080041904e180801a0cbfb830000048010096a14002605de20002a080b0cb00017c81124d2c9800060eea3403d808091bd0021cc837808006d9002ab4800832dc8c005408002f50800455014ded002e081985f000258800e085153300002c8018036e2c002a151a08017a0800b7b733f94800c080855d0089bc805a080060d935be8801c0801c4f03de90801a08002a162734c807208022910047388010,
  0x79d88002a43d3dc00780804d27000c24801208013af0279c08036110e1400180804a8103e58c80209cd574001c16a4b4000c081e7510001a480305c4984007811919c00600816127002d54800601cae80192655f1403860812a80018080052f036d78802a080115f010234800c0800679003cec80dccadfac002a32dba00008085f8a9000170807667f8cc019255950001aa08634bd00006c801e333690000c056b080014091c30002a06aabc00a2081b1490000888024080144d082370804678990c000801d35c003608033cb004ce8803a08077f300155480140800f59192b8480fa080043f00d90880e008004d50caa4880cc04f72003102499c0003e03685c001c33c6b4014c021e9c0018029ec4001802521400160dbe280050082e259000068806401cb00004411aa880102,
  0x82c3fb000160800626d584001808012df005bfc80dc0800949015e948042080a8c100019880a808003c700bcb880260a1fe4d000014806408038530003fc8008359f0c00ac08003371bb2148078084a8e100003c8020ce824c01061448a00102082c64d00018c84b80800c5f0b075c80ae242db0001e08031ff0031fc8184100002f08000490818ad00060802195012a80800e2a4e4c003c080815900172480a21c884800540800bc34589008010349920001e08bd640018036534005a02d24000600800ab5006f008044c6a058001004bd0800720800b1b002f34801a08204eb0005c0800a080010d633534807e05fe500018080018501f200800e05e24c0006231908000aae3924003c080b0bf00087c804869e57400ae0811ca700042080c80814f4d00085082b20a7284000614a320005808026cb0033308006086449f000084800643c8a8002c03e3c0004c,
  0x8002dd08003470127690006082475d0000b480b60247d0012a02475c000e0ee1e00054326278000601e1fc009416ee04025a0691d001840804f630002e8801209200400200800cf100a09c8012628180001e081e8cb0005b4804808285d30001b4808823426400b408462590000848014080201d016d748028080277f0016148048064104014c076b14005208016bd01cb488072080052902706c80de4d36b801580891eb9000068820e08000c52378dc802003ab1c006014e3dc02d40800071ad157c81700815daf00187480040801fe70188348008080076d056a1c801c081ca210004ec805a08000471d0100800e109b1c000a026f100060080ba2500069080540800f9524064880140babc0018602f9e40144080378d008bfc802e053f10016272122400740803a3100041c81300222fc019408000a798ba2480103da0940060080085300c324800e,
  0x80d1950051b0800c024928000a0800e4b02b6748018255a5c0018080023901aa9c806e072f080034086d78d0001e0816805ac3000322077f400180800b5d04c634800a082550b000678800e0800c0b1579248024c638a400a808128d50005cc801e0806ebd00cea8808a66ce5c01060810f75000558801e0807d0300108c800c080013908001d30aaae5001401ae7c014a5d2d0802c41984000198617650018008009f5061c3080280806ffd00468080060801a1700f4ec8020ba0844004208002a100ef30807208012fd032494803a0800e750014288012598644004815291c00c6080028705a9a880d4019ff000280800e8f3b51a0804832d3f0004e08148c30023dc810246eed0016202151c02d21099a8006081e6d8004e0ca9dc006a080036d043398801a08714d1000064805408005bf002c2c8010080ac3900396c807a0806b0f00fc8880104bc6d80060,
  0x201240042040ce0041c080351d00920882dc08000f108007d3011bd100460829ec10001148006080022d12793880442214d00070031bf0001808007db01e540803c0811bf10001388054109ce000060fbd8400120801433001d70800c02bb4800080800f5303a288806a01e33c0018080189d0c66e4801206216000080800335010df080b408161a50004b880a20801ee3071f84801c0801e890013d4800602d0600030728340000626339400325811100064a7c2c800240800f310231c080300802135047e20801228d304000e021e60004c08223150000788054019860001e0698940050a6fc3c005808000710fdfa4800874bf1c002208001a3010f80805408033a3007548800c080016f45f9c0801808001cd043bf080060800061047bbc800249b58000240811c030003b880c4080431f00387082a6727e54003808001859d84ac81ae7ddcd803d4,
  0x3af5003d80b196000420803e0f062d2480440800b2316249c800608071ef000448800a4d0e74000c0a83540062bbe4180024713bf00108083a423000040835208302b100018c82160804045001e30802008005c90c769080060798c4000a2d2c10001213c524005608013d90aa9c08010069d200014032758000a0279fc002608005b3002d08803c263b60011408d178010808025e100e9c88358026fb8002c08faa000100800a6f76b6c0803c08e6315000018801a080d42f003f5c8064080296500387c80540802903007e6c8024080296f020ea4800e4fdd400010087060d0001e0806e398f8c00ea049e70002e7466ac005a7e91e00018080684d000b70800e0802f750290e4804809eee4012c902284007850120c00b80800859007b9c80064734c00008149050005e06b49c001e09a9117000018802a,
  0x9032e900003c84866af7a0001807893001682fc5200008d9cb50002203ef64000ecb767000240660e8001222336c00340800923361d9480863ea1100036080023b016f0480281d778c002a023d0000140800dc90106d8802408009070063108018080a3a5001760800aa2d5cc00803d04bc0024025dec001e09b068002275180c014035d4ac001619cc080056081276d003854803608000978bc340803018f76000340d1a18009e0803821001d3c80420419c8011a080101f00862482b6201ee8019e43877403da12eac8012a0800df304e4748066080492b000798800e08124bd001994809c0829a010001b48022080a72d000b70800208001f700f6a4803008de24b00003480040ac4e6900000c801208dea0000e2c27cc00360800061066628803c01a6200004109788002408000df08001a3010a710060,
  0x80001f08000350ae1e1002a08000e508002c50b0875000801e70c002a0808c810114b8802858a778005c081e5950011e080060806485007cb480780801c0914803c802208005650314a080020800d4f00dbf4804209512800400919adf0000188026116e64004608003e5a5c90080149e1988002a081ee570004fc804008002a500c534802a77ca900072028e54006008008a5011f1c80660803e810239408006080074f15f87c807a0801c5518ca4081240a7598001a080356f00064c877a0802e9d013ff0803a08232a50001a4804818c684001a0851a1b000038801008246050007c8801a08002d700d91c801e022f88001227449c003c0805d13003904801010a90400329a76d800040802d0706a3e0802022ace0000a0800a7f00c95480780800301702114802c0240ac002e08001bb223a58804e080abbb001494805044268400520800089397038802a028c8c00440800a930472fc844ad3de880016,
  0x8000c108002f902c421001c0a07880020086d379000208805a09b176f000014800c080031d6ff4f4800a0801ab1000ee8801e0800b5700665480620803925015bf8801c080722500039080b650254400404b0fe4000816571c00123d38d000280801c8d005fa0806c083acdb000318804a1f93040042236fb000d6080b659000864812008c9f4d00003c801408028f7004b8c800c08006b902b58c803008aa55100006481081ab4bc0130022adc039e195ce8013204694c0046060978004a08018d100a72c8040148f14009c08002ef00c14480180803ba7000e64811c029ecc0028080020b00a374800608141d3000ee8803e0805c0f00768480340803e8700066c8038cec954007008005d508514c803e0aaa9800309d14f800b2147a740072299160014c05ca3800ba080833f0001cc86ca15f3c0000c080380502d168809808004fd491348800a08784490001448042,
  0x80366b07e51080ea24cb7c01021ce19800180801c090078488024c21f0001524f846400ae0806983003b0082640364a800580825fe5000948801a109a5c00182cb40c0084031994004cc55d640110320d1400606b98e403a6a07a48003c2a8b2000060304a4005a0802e3f005ee08020080033b0a816080460800ddb1d4da4801208002814fe990800e085dccb00004c800c1d8acc00a608042d300285080448a0ec8000a1f19340042039a50000808047c300038080c617d3ec002aa848200024885f08003408000650b13f08036080031d0da1b480240855ef700003c8012080077300637880de080645d0156e480de08002f5057ae080480806817002370868408011810766f8819a0806283001b8c800c080277f000c14800608e314100005080041f0698008008489a1000248800a0800655223c5c805a1c6aa0006e080205101aa5c8012,
  0x8127630004c4800a0807e290003c083720800fad03957c80080802501002b3480769e9be0001a08012bf0078748078080129700388485380376a4000c080340f008514803208004b1009c5080420221bc00060838f6b0004c080cc08024bb02754880040813c250001208032082312500010c800670fdb00018080972b000580804c08150910012a8803808000593672b8801008000710a237880900807e6b003f18802c08062e9000d6081ae1b921c00320805dc70008e080060800f31001c648028080076d00357c80500ca27c00040812f8f000ad480c20806241000328804c3e9d0000360213b4001a0e4fa0001e03209c016c02a66c008c1fbf64001024791400140800a7b007c1c8004080314303335480f20800ac1002c00807c08003a9095598826c8a1cf0025e03e0b4002e195078000c08006fb0e4f00803c201eb800020b13d400300800b7b03862c8006702ba80064,
  0x5c8e4400061d7608000416e510003808024dd020da0805e37910400621778e00028080021d0a8e708074080006d08000e57110b9006a05ba1c002c0800cf700890c8082080045d0800827003559005c0eca4002ca080151f066914820840341c007e080005308001fd03d86100c80800aa90275b080180803e110156208006080430f02a0bc80042f982c00800803c110022dc802806db5400d20d03f800248ab4f0002c081afe30004a880160299c4007e5bd9700110ce8f7000a034f0b000de039a14009c02001c0044109e1c0018080215b0127c4806c08037f704261c804608022730569a083aa10daa4008821801c00625ddfd8002e080136902ff34807a080042d0084f8800c05f1b0003008006a3015130800409ef60700001880360800d87001c14800c080179b001284806e080006d05052880dc080010102715080bc08107d1001aa880720804b1f00b0848030,
  0x80229f006de8806423ab1000300800ce3701610806cbe5c1800183c7de8002a095d03f00000c804e87e208015078f5b8016a5cfe7c01cc131fdc0044d7b21400282ab25c000c9f810c00801f9db4001012e0f4001a0802777032668810c08003fd00d0b0801e443ebc002c04687401a213ed6800260800da300554c8084080580d00512c80c608008bd76c1d880ae1cf0c4011a02d6e800060801b2f00431c80ac0801471009264807e080131904948880480802c3900e538806e08002f9080056500678500f41be7b401080de92400380c8b9400227b19b0000620f22c0006080002532935880180800f2954bef8801a080cd09005a64826a08024af0032c0819c0805c510004388138ad611800c04598e800309f37f8003e0621bc0006080244100fcd0803c080501d000c0880520296dc002408017e900132c8074,
  0x8006ad0052d4809008005d5012a44800202c510001608002950140f4803c0800e7500510c802001a9d4006a08003a90800595008fe900d4080051b007d90805208155110001ec802402b3a4006e0800b1101f2e880780892880048080044904848880700b0a7800120496d400309184bc0066080267b0005e880b6b113e405ee08164050006b0801c630678006e080050b184a0c801e080b2ff0005008034443aa800446b36900052080008b026f64800608006a30076e080680800611062c90800a10e4d4000c189e7c0030a7670c00065eb108015071c0580008080c98002408000c101b500800c129e6800d001b1c8006605d53400140846f3f00017c811201d310002c291448007e0fa7740024072664001c04c4f4001e299e200024ce3b0800060807e2f0007448012080a651000f4880668ee0cc0002,
  0x311e40016a3a2080018939378002c04e010002a08014b1001bf48112084f54d00004880020bc3a4002208a7b0003cc33a38003808104ad000398804e0f0004002201f998000808051c1008d6880180800653007a4880ae080024b0132d4802208009f502629882403b6c880048080e377000168800208013813a09fc8060019aa4003606f0e80070080206300d7e880e07dcc98002e02c2d4008c08005cf01bdcc83d028233c003e1ec9280052161c1c000608000490371b88048022428007e084920700018c802028661c003c20777c00a8082aae50000d480065a096800a0195d08002608011fb00ccdc801ea46260003a080332b060edc81b20a8f381000008810862b258002a0a7e0400a26c22a002100801a1700104080220800a13163fbc805a0800d69042a388006080062f250cec8012083d5530000a88042,
  0x49708001c40b030003ca23dc80260080404505412881680800d1f017c78805208013f30b44a4800608087f7000408803c080065300486080140807d3300111881c215ca0402d0080020b08476480f60de4a8003a081c7b70000e480243b880c002008000ad18304480364dcf0000241047f8001608000a7502e8480b40800f315a87e4801208002dd00a50080367dfc640132080293f003ed0800208000e304aedc80100a7a0c0066080082110c5c0801202265c00240801ab1025af480424efb10002a3b0c640006080006b1c1fd0800e139d5c001c08005fb036894808a0e6bc8009c0800745055b30805a08000ad39788480127e6e28004204f05c018c09158cb00002480e4080a37b001b5480080801b2306d7a4803a080296f001ad080021a8de400ae0802135001d90813e080719500078481e00fe9ec03ca16ffe000122f8cbc005a0886ee50000788002,
  0x80166f2fdffc80141baf3c004802a7c4003c0208b4004e090dfd10000408046298eb4014a0211200164089f52f0000b88268080c39500025880682568f8027001f3e80138038608016cc88a10001a66dfdc004808004b1005774800a167c2800120294b4000e2e3bb8006a08002d75fc97c8018412af4006c6c1ddc00b4108534003e08bbb80024080028308002cf0115d1000a09348c900003c8014309bd4001c080066502c8d48098080d98b0076ac800408000c108000ef1113fd000e0a0e28007017068801ac0863fb90001f080a60e8d1c02a8565714001c0801a1700d28480260be730001c08a42f30000a880021092bc001608118a9002208801e08004eb01b71480e608007b5001f60803a0c12b400300b0b14012809322dd00001c800608003730216b0800a08136f1000e4c800c0a18a4001408013f9006b0c802a,
  0x8009891de0788012080440b00a604806608952f100008886c008028ed004ad8801608065ad0109d4803e0c50b000ea08009592d64f480100d167c000608000614b1d10803c2dcaf8008073ec0801da0801f0f020644803a0811eff002fd080300809ebd00d95080180aaca00014081061f000278804e02371c000a08001af08001f300c0a9001808002570103c8806030c7f800260296b4000408031ff00141c8008035aac00400800c0b031dc48036c8a19800cc1e06f0007808005bf00510080305ba220013a9ed16402b0462c5401e008000670514ec804814b494002c111604000408001eb0104f4805608000a708001cd01d5f100780800529008f8081b4907f98001adb8d140018080074b00f52480b208000e9016d10809808002f56faa20804c080086900b0b8800208031d503d55c805808701f900003c800e699ab800100808951000258805c0810b5b003b2080164d01e40054,
  0x190ea80042080107303b04c806c02f85c001a08000c7027328800608035bd0500b480160804f670003f080aa08009a31ab394803a27f49800546b28c0002408004c72493488036471564002c080422f002adc80cc16eae400300800cb30174448048bf260c00b45c197c000c0802e9d05843c859e95ad5000500800445120550813c080f9cd00019880660800125464574805a0809cd90004388018080006713ba08807408000a308001fd02e0410036080d973000904801c5605d4001e08005271f812080ce0800c7363886c8024562774001c080112d2f47bc80a80803a2b003534803e081b9c5000148802e5f79fc006810f0b4002a0800f4d208598804c07e720000c3ac038001a080010f04f7b4800a454e0000b60c5abc001e02dd48001e080986f0002bc802a3f0ce8001232989400220a2a20000e0800eef00109c803c08012410340ac805a0bc4880018,
  0x800dbd007130804605a4440018080043f18bc7c807e0803b59002d48800c080092b07b840803e83ea2401fe083ff80264080021d01d780824c0802d61001dc881d8ab28f8001e9519fc00c67dc970003c0800ce301e3d8803c88218000021594fc001806f2e40022128bc80030080f9e90008e8804a05ae5c00040809a6100adf4805438b6bc005c083d0c10005fc8058081e60d0000e4801e0801cc9000840800228c7a4001c02859c0006080f7b1001578803c847e0000180800647004f5080480800bf5010bc0809e08041ab00e57c800a08002810b3130800c2d43c8002c8ba180003c7529f800c00801163005cf8831e080149900d48483e4448a840004869454002a080141b009fd880ea0800a3100171c813e0800c115dea78810a080a5770067e4802808a2c710000848018080176307749c80080851aaf00008c801e3ce4e8001c08192d3000cc08024,
  0x8071150006d8803c456a20003808013c30b87908066238acc014208000e505f520809e0803c17005a4c80306b4d9c00228d3f00005035056000400805e750086a0803c190ba8001e080622700206480325e48580124080017b50e380809801b4f0000c364508001087b748002a037df40056073c78007c0824f7f000060800808030bf068a10803c3ec218003a62d4ec00200801c8d00e34480282130540140080010d012fac8724080215902874c80020a6c48005a20b2dc001608003c7007de8803210000254848448006080158301269880700234d800320858fd30000648094080062f045bf480743aeefc000a19d5b000141a384800060801aff03820c802a032cc8001208010c9003e6c80c086687c004c0803df3000aec80360812aaf002a60800c05506800420837aed0006cc8078090a6bf00003c802c080169f0843bc8036,
  0x80286100aca0804c08010c102a22880440804d8102354080840296d800220800d135b58ac800c032fdc007a0802fed001238804c0801bd102781080360403ec000208016d30053e08058080136d26ebf0816e080e24300084c80fc060cfc04bc0800821011c0480b6136d180004114e7000240800269080048b01459900e6080127d01b55c807808088030007dc806c0810f5b0002cc801c08027c500c3b4806608002b300b7908084087b655000108809c030390005a08003290d9fbc8050081190500161c805a0801025001ce8801208000b56b90bc802ac0daf0000c08007db3020a8802a0fac34003c080098f1a23b4800632956000304ad880000c10dd08000c080008908000f102455100760802fc309ecdc8032080020b080059900dc01009a08001071d172c811c080477d000644840014def4001a2e6d6000340c1ae8006805a68800401ab7b8009c08027af0bb9b0801e08016e516bccc81047020a4000a,
  0x80c1e10085788010372dc800a40800d1300ae408042080010f00f26c805a55dea8000483fa00001a022024007008038b7000984807a081e63d000ae88010081b91f001e78800c01d64000200800c5b027980801c080538700424880ce07ab3c002a080513500eee8805a05611c00d608001df0195d881aa080042502d564817a0800fad3b48108402672ad40024084c90d00003c8020080007f14ddfc80ac0199140014080a4930001848006080ac4f0097b880408107f800ce082a7c3000104800a0d19e800b4080001f0d89008026acb484003caec1fc0096086b0890001f0800a080c5950002c48020419eac002a0879d2d0000b88012080009708000a30c574d003012ab7c005e14ec0800500804613003d88808a08b93e1000014818a0856e610000608170080015b08003ad00a88102100b162000e40800fe90339e8801804c17801d4045ec0001e0fef7400046943d4000e,
  0x80f72d0001c8801ab96e3c0070332964005a7d9eb0004e080013705715c8018140e4400e401a81400aa08324b90001a8806a0800233027e7c81560800e8708de2880143bd760003408241ed000b288026216c2c00ae081393100017080cc08011a70045688054082808b000130806a08cbe8700008480aa10b038001603e724002c081e2bf0003dc80100807183003e1c808c349c34003408002e308003ad02264500d208138430031e080c60806781004524808c080085300ddcc82a00d876c003ad0162800a40800f5b011d40803c08266a7000098803008001df01d07880a008015d7006e8881860801c3d14324480bc08673c900010480580802af100a2fc802408202810001448006019e60002c0c00e80004048fc00042080917b005034807e1287c00030155e200056080017f37ef94804e0800abd03af7880fa3be20c001a037670015607dcbc028c0821f7300006c8002,
  0x80055d05d5d080b61098d400220800043060f00801808000e3080016101d61100b005b5d000ee080015d00fb34801204cef000fc080cd510085c8801208006a12aca7480300290c4002401fd94001e0800c1120e2f0801801f8c0002c24c6c800d003abd80014080015d00c6208126383a5c01fe048518001208023ef0014748006080010f05ca688040080028d026058800c09188ef000030800608006c5013d1c80cc10af1c001282d448018608fe7401ce080010d0c6ae08044385dc800060ac8740022080b179000f48804e49b2f40030080041900867c803e080605f0007d0814e04190402361b974801180800757002d78803e080048101055c8058080003d07e4148044067144001e0811f510001a880040805683000660805a0c39b400e40800097d4e20c80860c6788001e080f3d7002c3c801e08016af054460807220c74c01c206081802e0,
  0x8014e31113c0801218aac400360f18f0003812584000ca080540d0012cc8372041a180008086ea2900006880120807217006be4802a0800595003c40800a06ff8400080804897000514800a759888007a0800e75129254800608037490045f88016045eac004a04df980184029dc000080800f4d29a6d08018080364f034600820408103e5000e38807c080015b00cf00804a0800ceb29ae9c8046080079dae756080b003968001f80a22dd900001081e608003c716b97480040812227002f6480186dd0ac00841c908c00080806faf00cd6c800a080c325003f608048234b1000da16edf400600e175400a008000b50213fc80720800bf5034998808c08da31b000020804c08097c30061388020166d1803726fb3fc00ac056fdc0026538ac0000a081b91900015c8030080090700783c800c1bc57c000608649c30000488024296fa000141559480004,
  0x800c41001650803020ab700030081adc7000510800e080220f0008bc803abfa5400206081b15b00013480060802f29002128805a08017091248948010080079f65afcc80660909b2500001881160800fa731cc0c801c3fdd1c0074297134004e0800aed02cae0802a0b2eac006009fd363000014801608780e300006080f248e8ac0010080295d0568ec81b0080008b0389ac826403edcc0146091ebb300002880be0800dc700326480fe0812547000530800a080002f0951fc801e0806f2f0052e080b0080035f080980814201d904000c08001b72bb68480260bc57800240873297000070806401cc3801140800f074202a08008092d2f500001080dc08006bb002ce880020b42d40042426fd0001202be34007c082390f0003248008084d44d00006480660abde80066069d54009a0801391158f588084195e1004760802c5900344c80fa1bd110002a1a3c4c001e096a200030,
  0x8001250120c08080b641c0000a0fdefc00020ec978000c08020b90025f08016081b18100036c803808097b7005bcc802a080121d0228e0800c023d680046c0faec038a23e6c8000e08011a700c6bc8036019ee000161239b40026ce66080016544d04002a0800f435d57188026895e2c00580ffad4002c08005e700a714808e7d242800360805615013884822a0801ac9006868817e0801b310194f4827e40544000480811f7d0000d0807e080401b00454c800a01fc20006e08001b70eb76c80180800c6100971c801008001eb0c761480da0800e2f13244080ae1ccc0c00de07d1f800b2080d28b000b64800c06e91c001e0800d8101e3f08018080161b00b940807402cc98002408003fbdb56f0808e087f33f000024802a0265e0003c080017f05fc28803208131c5001f64806004d15c001608003d7005808815e08002ab119a64824a13621801bc,
  0x8010930ad6cc803408002d700a92c800e08000b5765fd0803c0801381000c38801008003732d5bf8802c541c0002283133f0005a08005f300611c80280d1fc40008750b5400160dda90006608004e10088ec800c4f5b34001401e05c00220845b8100006080d408000ef022ee880040fd9b00018172740000614619c008a172b600042080201d030d44801e38a4200060a5eb20005a080099b0118bc80060814ca70023a08002080c4c9008be480600346f40016a758f000a851d9e0006e05cec400d2080fe0005e15d1ac003019169401e20800c5f22ba408738100001d3ba970804e083143f0001c480880b184c001808007550147848002080933b001c70801e02920c004e08009490057e88004069bd0000caa1408000636a4340014081c67f000c4480040801b65044a3c801e0800445060a80804208001071b2394801e,
  0xa3d610007e17f49c00ec080158f0193ac813e0804253027280803602897c0028d4544c00069e5b4800f0137f580042080040f0076748006c94ed8006e0222a4003a0835b21000648801a080958100088c808808138950001a48012088163d000030807208006f100269480060800101621720805a0800ddb0440dc80ce080daf5001f108292022e2401ce07e93000680800ef908e04080acb07d68000e08003b9039e6c8022080606b003d38805408010c9010b6080ce444acc00be0ad6e803180e16180002084440100030480600218b4000a080142101a340800236ebc400043afb6c0062048770000a3ed5340080019dfc0066080076d008e70801e1a528c000c101bf4000608001670e687080340ae88800380803ed7000ad8802a50012c0034099df1500000c80c031f134003211e19800d808000c108006170193e905ca,
  0x80094902a8b88038081023d001c5882583fb758016c082b9ab0002708002b6b6b4000a0802ddf0b2f68802408047dd000e10804808002e701fec0801e0f61d4001e148e1800a20800347004d4c80d20800b1b015960833008006d902df0080de4e97d40032080046308006a300536100be024da40014080e4710001b4803c093d18f00002c804831c444002859c4fc0024031fec000c08067310031bc8024080079f011a2480320b5e68000c080fb930049c080722677040060080628d00062c80180c57bfb00000480605859940070265e54001201ef78016a08018a7000d9c812009748c06700820221000f0c801a37f900000a08633eb00002480240800061080028d15cb4d00320940c000220800f4f001cec8032080363507b3588022080890900b3f4807208024fb016290803c080161510d3e88014080295d0d6eb080c6081ae8d000f148016065bc800120801d7d00dfd480020801da500c1908010,
  0x85a35300002c802808010a500c39c80620800eed07898880220800e6b002ab48054080139f01b0fc84500df10400660800dab1fdd60801408136c900135880120801feb0029e480060f1f48000623beec0004080303b04fa7c80184e174c008008002a509f1b4801c08001e7012e34803e45a510002a0803565001e2c800c42b614001808020ed005224800a08011ab00af20803e08006494e715480b826f1e4010808001990142d4800e511e88043e1fd88400900801a93001a5c81e6080bab5001f60802a05f5dc001208001cf064fe88034b86500000ea63f7c000408000e501db74801e0800e5d0313e08036080102b0015fc801e02cb68004e0800d2b0070bc807808007f701b42c800888981400460806d7f014670805a08009a3004d04801a059878007208011390011cc801e358048003c08008dd3cfbb082140800923006108800268f6840048080862f00104c800608176d50006688070,
  0x800b15044844800c080095517385c805a5cf6d00008218a2000e808004fd6c7830804227b24401ee09ab79900001080040801b6b0fae1881e20802c8100053c80b808006b906cd7482102d52d40020046b34004008001fd080028d051a15001a5efca0004209743c006c0976cc004644272800ea085a9d10000e4802027cf340012084e5ab000040803008077710046a0807c05587801e601e4ec000e0800233052880808a080d8370014cc80600825bcd00041c802e080048b0a2e10801208006d9003fb4801401c574004208005bf01528080242f6498004c41cee0003c2465580002035984001c08002771e13ec863803e98c000608021970020508036081500d00096480784b560c000c048f74000a0815247001938801a5e072c00280805d790241bc8020323014003408024a100084c800e0800869090ca080100801ac9004680806002f1c0007a,
  0x80015b08001bb0dc3710012080f8cb000fc480660800bb702c060800c080c763008c98801e0802c87025c8480dc0817beb00045c806c08018d70076d480121084080002080c1cd0039bc80460800b23002058800e929f44003608000d3080032902fc01016c0801d63059868808013215800a208024b5000dcc815008002f508006170061650034080822500722480445b53ac000a039840002c1381b8006ac09abc006812da440016080378d0050e880ce08005290030d482ac5a844c000a5911b000080800161057200803ad3c3a40096080ff850001e0805408025810392e880600f9fd8005002f87801bc75a52001da08003d7203f9c80220801253000c488008080033b021098801c03b820007a08041590003d4812408001df080071300903d010e080036d005688800c08035c301125080720801f97001b9c803c19e60c004202f310001a08000a3080015d035e6d002a0801b7f1dac88800a199aac001408025e100196c8028,
  0x80e7d70004c4801687eb80002a08afbb90000248006080017bda2320808c080206501ec58801c2701b0001806d7a000060816ef10007d4801a0719e0016858af50024008001c901bc10837e080052f10fcb481b65db9f800d20801b9d02ef94802818d4c4000c08005e70a8f54800899c92c000608308b90000808016bee024000c080110b01952480b408196b100018c8042081f7330002108002082068300008c8034100003dd52fac801e0802ab90be7b8805c02213000880800065080006d099a210048080009d21ad708128080050b32da0080a60803ed700225c824001d5ec008408005092f778c806001cf8c0056080580d00bfc0801e97f0b400ea05381003ac53d048001e26baf4018c0800d1f75dfec80268db1c8001e0c03aff000004801c0800d3f010374802606ff8800160826f6500012c80680800cb90073f4800636d7b000400cbcd0008c082b8830001e88024,
  0x1de47400460b917800480800f5b3227b88024080071fae01508036081247900093c802c02a824004c1371b400380805bc900152c801c70c5cc00362e6d400044032618004608003d19fedcc80360800047080009573cd4100620801723005554807e090a0007021041d4009c0812f35000784805208009550268e080480800b03002a90805c0800db7018458800a0801c2b1da4ec80e40838657000264802aa46bc80024027f60000211e81c0052265d88004208000b502bc8c8020081300f0009dc80521d07300050081263b001250801008001857e405080209c07f0007008003ad038d3080380b86000022080157f275ff4803008010a3017004800295c5a8009c080ba7f007c6080280800095080052f032cd10018080016f00fea0806c843108002a09652bd00000c801e02deb80054080136722ef30800c0800355096ac880480803f3b006558804e2058b4003e08023330010d08012,
  0x28feb0007008000fb0800251027e11001a0795dc000c050294002a080011908001a300f8510078392500003c462b180006082575300028c8052b29a5806e00697a8000408030010879308008080010f0250008058021930000c0801b3b0161b8806288e67c000c0800a630039ec80105b6cd4002c04f37c0042ba3aa0002a509aec003a060828003e08003556eb9b4804e162280002208158c30001448078083e0a7000054808c08000ad01b254804c08004b1021744800c080a7b9003b4c802c080071fa36f0480407cd66400020806c9b003548802a04fd14004e081800d000398808e08029e302fd6c803e1a75e000100801795000f00812e083e5d300016c88700337f4003408018e500fef48036177db0000c080035b53086880f008002bd053958800c08024f7000660802a0780cc004a084a66f000038803c37288000060803db50006bc80220801069003bd0800e,
  0x20ebc00140805a7f0083d4807e02d89800781526d80052b05bcc003e08001af1947f880820800b93002c7c8206065c7802d60220e400f411b9ec0030080080f0601bc80780800977023514800283c3800058080031d080040900ed3100365f3ea40062c5dce000480800aed7d98f0805e0804511030d5c800e080136d039028804839fec8003a0801931012c9c815e0801843000e6880129fe9e400e4c4e70400ac08002e7038e8c802a1b3ea0001a0801da5047884804608d3e67000060800c080026b0543a8802c082803d0004f080640800a630036788036080e48f00066c81be33640000e25ae66400e00801ab1030184811e08000ef8e83c082a00801e7103bd008168d17b70000208029bf07067c809002ab8c003c08436df000164802e0800eb106ac38800612cc6c0054cb7084001201b420009e08002b300b0a480520fb880000609dd340002,
  0x80044f421e7c8016440d00002a1215b4006809ba4c000608000df08007e10127710466089ffe900003c800e1f6318005e080c1e10059ac8006080146b035460803008022e100d2c0801a08004430244c4802810f22400e061da44015c080061f02973480cc3ee664012017872c0028124f8c005c58805c002e08010933795d8812603c144007801c614003808001df0b0644802208092b900c4088042099bc400181e405c007808001a300929480180370bc005049893402b8080384b0188a480ae08007c30488d8800a080ba4000608011270030d88024080036d0b0c7080180801d410555c080423b784c009e3e2a00009a08dcb1f000024803c0792e4000c080022d0328bc800608086d700177080180805d050054008042080704f003444802027f904000a08001c902b248805a08039bf045e04804e0cd398004e9c2a54012601d19000a2,
  0x803f7d008dd480123c05c8000408003056d51808024080008313e9a8803603150c0078080005908001bb5213dd001408003f100dc24808a080025f086260801c0804eb50044e88030080088353848882fc07d3500048063980001207b3d4008204789800060802a730015b48024080169708265c807424ecbc00220801945056898800608003c705dcb480200804ce1008c44802e0f5a90004a42f1b400f6c28f9004f6080c31300207c802c0802ce300be9c800a08014210098b8802a01bd2c0056102548000a08002bd102084805a0819eeb0000f0802a080154906c06c806208010af10d3a8803c6eff0001ccaa2b48023008011052e826880360809c2f00202c8004080125f00f024801408076b700b0bc802e08012cd177630803608559810000548090059dcc0056318098002e08494bd0000cc80083188ec001008000df2972048006080103d3756c080122218ec00b40800a31003eac8044,
  0x801ac90a097080f40cbaa802c608000534527a48042808138002a0803cf100a76c8082100001195ed408032080510b009d6c8054080120d0b84cc8018080112d003db48016080003b08000ad8d21d900e4063cf00002c1a96c0126116ec000a03fcc00003c0803bd10007c881bc08001259aadf08174080085345c4c8816a085833f0000a480b207c4700020180001115a610808a01f5f4004008118e50008948026c965900042187ae4007037c92c000208012230ebeb8805a0802813025d5c804838ad640022725be000b6432394001c0d1fdc0032081f0bb000878804c0800f950171c0807204b4bc006801d8ac0006080472302ea80801e0ba9703000004802e670b1800320351a4001808020a100182c805a165be002d017080002f20801069000d8c806608009590042f08006080059306c00c8084080050b00866480485c6cc4002cbefaa40054,
  0xd4a45c000608003fb0fa4a0805408005a702002880440801f9901b53080121667bc00043e2f2c000208005b32af64080280800ec3191d9080d205ad14001814eaac00065bd07000f89d3660000a080018503a47c8006060d8000600ff240000e0806a7b0008ec802e4651f800a824f4980122a45e44011807050c008a080048b113370802c5309d8004608021d7001ecc80122d8c580044373160005ebdf12c011608c3f5b00005881fe027e9c01ae18fd2001145fde28001401a110007837b3a0001608005cf00567c8030080b4400060836d010002888032237fec00100800a67018e34801401a0cc002a0812785000518808a08036530020e480640813b6b000564808c08025930db59c812001d67400644896b400660801d21169e0080149d2c6800160adacc004408069c1000cbc808a,
  0xbb9e3c0032100108004619e9fc0068080a41d0014cc8024a54fc400162b12f8007a0800a81ae40dc805408fe4f500002c800a08065ad005bf8837a01c2f4004208001df0142908040081e8cb00057080de080127d1550f480180676a4001a400f1000222830bc001a083210d000118800c0800761367b4080061cc0ac0040024e94005a5779800134080004f0800071125ae9021408004cd003ab0808021ad900016080224f00d44c81d4129ef4000e080035509440080463baf3c00f824893c03c60800b293a98e8800408002a54b09f080140b62b1f0000088010c9b658001408002a108005ab0111810004069be8009c0800089354540801a080246700176c802e01ec30001208016a9007ac480f608012af0143a0806e09877c02d00e1b4400120836ea1000100804e088a75100008c8022080d6430001208030080064100a5c080f008000fb0800101025e610048080152b0015f08012,
  0x803607018474800601bab0003c080022308002c501c969004a0231ec008e082625100076880140834ecb0003e0801208006d90b3bfc8012080064d030f9880043d0fb000122370540006aacd6000f6081e1f1000a2c84e808005f3006e3c812a04a13000b4083ca6f00028880f207d8fc0054080138100649c802e080102b02bd4080363c74dc000808403450000d4800c275ce40090080013d01c4ec801e08021dd006790801608016e500a9ec80202e7bac000c0807c37002a3480227c3c08005c0320f000160800fb5001314809201d48000a60801505003a8c828a0800d211c4f60804e080fde50003c480120800ad9b3dee0800466e9b8001a08005b3059f24800c11f524004c0c55ec006605c418000e0f5f74002e059010004432e5c8001008742f10000a8858a36aebc001c109884001e08001a301e00080202fe240003008024b5000e60800a,
  0xda4380058080089baa10d8800208015b5123eec8082019a40001209d74d300000c807e080092502a960805a08051a70002dc84ac08b6ea300004480280800e7100306c802c23314400102c3c340026049600000c0804207001e68801c08005ad0052b0805004bdf0004c0801c1300154880a2451d3400d2685a10039098ddb0001a08008c005a080d7a7000f6880422dbb0c000465c154001802dd8c0030080170f0051cc80020659d8006c080011b1e4510800c141f58001c025bc0002659a04400220800eb700d950802008020ff002b308004081495900013880560801c73026a948030070514007e08001b10486a0801e080022d08007cf009e15007809143cb00001c832202f490017608012c10067cc8054680e64005208000e51c243882662ee61c0024080a0b500a67c80300800f670033dc8024097e94007e08006a32242008070080201b0ee6e080d2,
  0x8096a900bd688072080274d00679c80540801fd30035cc803008079af00062c801208002690c95f8804c0805579000900809e091c94b0000348064090fb403f00804d59005f6481ce08015f7003180801a08000ef0eebf4802e080015b2eed50805ace2044002608051d3003550804e08019fd1e3a34803401b09c00b00800eb70afe1c80fa0800557163728801409081ab0000108034b74d28001e0801d410a242c802a20ce6800da081a147000bcc80160455580042080023318acbc80c227edd0004c1bc7f80038080a98500021880240806b2d006f40803a0800f4f002cf4801a4bbfa80004080021d0fd290803889c96000960802bf90691ac816e2a6e0800040428d000ce78d82c01b025fc04000608022390010a881740e57e002a60800cb502fe94802201f53000120803c8500b61c808a631548005a1249ec00060811cdb0012d880061d7b94000e422090003c,
  0x804d0f03e1488068080033500c028809c5000002bbc916c57c051c8800043ce700005c08007c9038f18801e080049386c234800a085de23000078801e08000f1483834800e03b72000a0055920001415a378016c08200ef0008a0800c763248005a0800419023a3c80d2080033b007170802a8ff25c001a0934e7f000038805e02910c0014049fe4007e11b3a800340800b9302b02080540805ffb006288807408012b5147e90801c0802e0100f6d8809810b5a8000c327bf0006483c2980006080d9390038348020d239bc003c083cb2d00008c800c9cf604001e0810c4f0005b081cc08000e3c20a488396ca641c00842b14e401b6081a029001ab88108342ca8001a01ad740030725f14007008008f500ea248032087315f000050802a55a9e4003c0806da500a10c801e080271900530880a608020510010ec801e080048b02448080560811333000b6c8096,
  0x8002092278ec802026405c004c10b87c003c0c4dac006608025cd006ae080080800841085270802e0805da90005348062079f10003c0a306ff000008802e08007570afecc800228e9980016937ddc000810c7b400040549e40054074e74000c064b54001e080006b08003b903c5290018179778006808040f700036880dc4e8be0005608001a53b4244801c4daa8c00480805f270134f48032088736d00003880285f464800b02c7a1801da0800eef00a82c814808017e900345c80e6278458001227b8840058080378d05e7dc8050080249b0157dc8046064158005408001e701506080500800bc30059c0813c0800805b163788006312abc01823d69b802643f0790001c0800445050e388012095813d00000c8002080114501789080220800049c1e84c802c6532b4012c664aec00040815faf00015c80600800d1f4137fc8054086a2ef0000548012,
  0xc14aa0000a37c2cc000c0800ceb00936c800e911458003c25d02000580800c5f1029f0800c08009fd091008802670cab40016083111700006080080244900048080214102d5c080b2032f4c009815b57c002408009491f02348220035d6c01ac08057a900052c822c0800acf008f0481b20807fcf005450800c0800aa90c4e98800608003d70f7bd480ae08024af002110803a0801faf0244a4805c08023c900121c8072080343700850080040266580062112e5c000a03a3e0003609147c0038080b4e30006f4802a01d3900028080a0d9005ca0802a053eec001208460010000a88012080009d43af9480180801a2d001a94803008291370001bc80de08005110212b8801e2d591c0092080151f057aa880360542d40046762060006824751000400800e71139d70838008012b3049490857a06adc4003208000c1182608800c389ba0006a0901d40048,
  0x8a5a00030080100f3771c080446f71f8007ec0490c01180809c97003324803061fc14011608002415dfe80800a0ea90c0008a0066c005e0d422000b4080038b02c868806e083cc3700004c80a8d14ebc052c08391d500069c8018080094f0454bc801a0824f5f00025080121b1bac001c081675d00030c802005c19400e408001cd073d8480c608c6f5f000020804608149c5000204802a0813fb70016808080080005908000e506fc8100100803929072d20804432c428002a27388400109202d400480240b4006208205b50007d08054071e18001057262800da080013700bf84807c080005383196cc048080048b18ddf480aecc65100036080229d00237c8042144840003808006cd04a750816e028334027424a764041005453c00100804df9001bcc804e072c300012175b9c003e126610004c096c78004801ff680044,
  0x8478df000400804c08042dd055788807208005cb07e7bc80060805e27000378800e080016700dcc480060803ec505e670801e49a42c020e08007610043f8802a10736400442166dc000408015f70019ec8056793678009a0acdf4023a49efc004a6081198d0008b4801208007d301cd30809c080c9cb000148801853e208000a08001f71fd97c80126a68f00020660970007e0802b99008fcc80341d20a40044080130d002aac803c19156c000a080eee1000648802008002e70ac468800a081564f002ae48002081b211000620800a01986c003e607d50009a3f57fc010a0863329000218821c08001af080038b026471012a08009a316ebdc80bc123d24010817033c0400a402d4001419f78c001e7a2490002e093f76900000c800eb7a65800de08054710027c48052080036d03fdc8806c0800053081ba0801408004bd06af18803a0800db71ac604804208000c714cb808030,
  0x1d17200060085b64b00012080681ef6d0000c0800b23003188801c1f9d40002a1c0d7c000846462400100e9ff400083023bc00166bbf80020c7073d801ce0802ec30074cc81bc10699c0082039c30036e080020b01f5ac804e08001f702de38804eb7cd1c001e08031db015200800a0801e2f011304802a1859e8001e03627c00480647f4005a08006ad404ad88008080b53f000938802a08000c1018f448076522678000e08021dd04622c803a01fde800de0a27d4004a08022f70aa0a880340f9d8000140800f31015bf8803a0801ef703a3bc80ea081352b000270804e1287fc002a0800a75004aa0802411ef0800feb637c40222c6d71802aa165d1401401d6474011808001cf21654c806847e10c00306c93ec006a08008713a6ef0803e08000e90196cc8058080026b00b40c801e1266d80014,
  0x53305404500360ac007853cb0c00180e79f4002e0efc1000420770c40018075eac001806b154000e298b70002408002bd04ccb880286bd8b8000c0800abd2eb300804e03230403980802cff007ec481060800a6100d3688050051158001608085d30002f4801a0a7678004808058f1012868803c08015110109a08028080420500fa50810e08016bd0abdec81880835f8f00074c802a08130450004f0800408013270499c8801e080103f0577a480140802db300781c80e80d311c0158086884013e027a78001c080017508002a500c3f10036082646d00024c80560804165057ff8801804a608007803807800600801cc9000ed8801e922a84007608000fb1ab950803c3aacb80018080012500e868801e08000b5128ba480300289ec008c0800b6f0070e480820803feb0031b08066080050b00492c802605e35800ee08051d301f8e480a2080028d00e178806c,
  0x802e0d006aa4804410000253efc548040080074f01bb1c801a0222880042025e44007608005150d98d880b0237f8800d60800c8309cc6c8488080f25f000a94801008043070029dc80320a5e480016660d140020080f80b0002cc800a08041330005588006082e77b00009c800cae75cc001408182e100017c800a0800a8100d638805a32dc3c005008001cd08e7ec8244080045d00bf7c824208008830bbd1880060800b1b0013dc8018080166f1c688c80403f999c002a08007eb0167b8806208035a100444480660803e41016588801e025e1c004e0800d030b58808082080421f00d65c804208013eb0d1328813808008513b7b588122027a4c02440800d1f7a027480aa082a575000118800c080aa5d0017508024ab54380028080e90f001e18800c1f5ea0000808021490038f080641296180038074cd800120801f0d02ba548094cb61b400181375d40158b88ca400b802f24400f8,
  0x8002e7123a6880da0ade0c04f20806871001930804032e3500048928740001e080008902916c802a0810a41000270802007a7d000184d7dc000be547b24002c1e727c033c08000670c22cc801c26886c004808026d50015cc800e485bd0003c080a943006488801c64e1e0002a03e37c00300803263004cd4801e080019113b150800608008f50063e480240800dbd001ddc80680800eef0040cc802a080260f02f0a88040080009d080017b043a2900060807939012e94803c02754c012216c97004e6080266904d39c80040800f4d01d2bc8006228630004a055ebc0004249e940084cf435c003c01a994000e080365305a69880600800a63b75b5880be6ddfac00240800ce5003624802a06c9c0002a71eeb4000608031ff0367e0805a4c24bc003608027730014408038080201b0aaff080ca01f88400da18d7d8004e05b64c0034,
  0x86a49500002480900802351000d1480020802bbd00e290803002acd0001eb73314000c43aabc000a0297480050086852d00002882580ca8c8000a0801a7d08b43480c0099edc006e0981f802e60809a4f0010748026080010d02b81080289b1fc000560800b2901906c80221643d0000603dc8c0006080035b1403b8805616880c00400802add004bcc80e008174a9002bdc80220804e17002ad8806c080006708000ad0b7ed100360812d87003774803008d483d000024804408124970003ac80ee0802ab905100080aa11b1a400e82f26140020599cec000c0810b2f000b9c801c09787e700000c801e080efc5000750800608002d700d68c800e080474d007c1880b261344c005c08004432bac6c819808007c30058fc80d008002f9008a248066080082100a0508002043ec40030082507900049c804603e1c000140801247001018803408089b301053080609791d0001408009076e0f488070,
  0x1a06ec0006080006b08001253038d900403ecbf802a60fc08401ca0807e9100638880b21d64b4029a08005ab00ab0082600800593046f40805808003b948ee50804a4e1ba4002439a6ac00460800bdd005988800805bc8800060801139001834802e050af00080a2ec9000069a23a4003c030cd40004080137b001614806e042cf8009642be9c001008004810c7f8c80601ab56c005a08000131c9c3880b46ee1a00008082aee30003d08048080158f012e80803a08cf29300005480b4a774ec01040f9adc004608048070072f0800e0b732c50000048030a5071c001203dcf0000a0800f670015e4803806fc44037808612ef00004c80ca01fa5800623812a4003004d1ac000a033810007208055510019ec8038080443f01528480580803bff00807c80e60800943003c208226080a26b003abc800e1290c8004608000e3013f44800c,
  0x8007cf791c7c80244448040014d9426c007028a8d400e408024f5000d8c82486c7c340024d4488c00780283e400dc08021d7007e8482700b27c40114080055d00377480f00801acf00230480de080004f6f0630800c08009ad00b5f88038080099b06a948803628e05c0010100003516845c80980e2d2400160e3a600044b574f80012080078b0024ec80040e7264001e39bc70000801c160005a09c6d45000014800c3ce04400940800653166b248062081c4a10005f880f408003f506a2008164085375b000098805407b01004f66f1584002a0833fe90000908024080c3c7004d5880140801d410240e080a21fef44005a2180a800280e791800060807a57004644807e0803fbf000f908024080033d0051188018040248006804a4f8001e0800337015bb4806003a184003cba934400c4294ce400860800ed5013840801e,
  0x8025d90041988030080485503f0e8802808f1d800c20e4cac0004080107b3dd9c4818005fafc016e0801b5500b55081be4a3d4c004e08033b900045880d26a6e44004c0801c4b01c6bc8002b50928001e47d394000a509358001808011d101b948800e0448c40040081517500024c802608005650282d0805a091e5df00001480162ae1f0003c0801fd3074c58801401b3b0004e08008e90190dc838208001d30bf85082be0802ecd002bd4802cce379400600800029a8a1ec832e0496e0001408004a302133880100800cb50d64e8802a080007107d094802a08067cd0003f0802c621a580028081ddbb0013088002080f7d30009ec8034080dfb7000aec804e050dc000a43d15e8006c080055d06fce0800608312e900010c800a09990000200800a750062c0804e08001eb032e34805a62e790001812f140006406b35800201b12e800362c8cfc0040,
  0x80022301f09480340860cfd00012c804e0804c070002e88078098ef8005001c118005e135ffc003c2b7cf4003c026cf400502b7044001004134c007809dd3fb00000c807408004b1058ab480820800655002af08060080064112c4b080f8080103908a6e081b0080094901630080941d6da8007a08018071e21ac810c4555bc003804e9640018083df430000ac8010080009d02486481860800151094b0080780802e37030210804412a6b8002807b61803c00d3a280020080348b000d58800a08000e90b219480240801345029964803209322810000288030081125500450883360801c8b0182a481cc073f14000e0868180030033d78001c08256ff0001e0802a032e44004208206030000a8801a0b9ac4001008022a30fe9ac80c61dfa48002a080001d08005fb0f7fbd006e080430703563880300806ff10004b88042080f977003c74817805d00c02a62eebe80068,
  0x1facc00160821b09000240801e0808b930006b4801e08364810000a880980830ef500006880a608001753f5c6480ea08003550800377019c99002608002f502b8bc800a28a808000208cd99d00001c805808034550125f4808c3873ec00960802b990400a0800c61ddf8001208000590b1164800c08013bb16379c805408041210004b480600a65d4002e0803a67057be88356137aec00b208128e300094883780806b570142f88002080071f0a14ac80060a14f8002403cd1000120800427006f94803a080d261000168801201d07c005c080410b002a9480180804e9b000f9480120801933006c5880347d9a00005408007e101c878818c08004eb1c1040803808054110090b0801e080018500f064801608066eb002a7880b008017b90030c881000748f8001e23754c00065f94c0003e0839ca900014c807808036bb006b2480d20e3110011a0800a6f009824804c08178250005dc817008020e7001e348270047f24009c,
  0x1b693c0152037a7800780bde98007c036d20000617bbb40248081ab4f00022c83160654a8010a3157cc0072080067960fca080180802ff90017f0800c080161900845880281fa1a80012080217302889c803c23ee240078a00bfc00063e29b000322418c4004c113d84001401e71c0072080064d0034b880300809941000808807008006a101258881f2081bff70006e484980801a9300473482d00c531c00361b8568000c0800c0b016d10801a0801607005b5480480800a570017448024080554f00f11c8006080034708004ff00cb09000a080340f06a65c800e062878000469e3a0004808062d7006e108008080022d041fc0805ac0b144002a49242800dc080036d08c7008060080833f008ac0800e0b432c004c0806e7b00722480f8080021d09bbac80064272b0000a08001df00c38480c86d05d40268080028d2c86d4835a080aa57000c48803e,
  0x858840056ac35500030082301b00029080340801529024018803609e8ef100000c804e0800ae52a342080029aa42c006c2de9bc0042026f8000340828b5300052880b4080472303b79080b406eb68000e08007bb003db48004080021d0f07d4800e9b07c8002e0df3ec003608007d300504080261e8f0c0034080141b00d734815e080f93b00061080ee080009d06afa480fe1f16f800728b7a740018080059f00ef14805a1dc0f0062208066b500c84c800c0bae1c00180cf54c0006035ad8000e0806839005b9c805a0800da31f4be88010080258d00c078801e3a482c007e08004b1b8cd1080140800cf1157138803408010930022e0803c08069bb0185b88044080072701a36080183167b0009c080dcbd00039880524065fc003c031f2c0008086c3d90000dc80300832b9900010c8042080189d05204880060306c401240e3214002a4b00c0008a,
  0x22f5000e40818bef001ab8801204a58c000e08002c500ae9881000800833141468800e080022308005150087bd004c08008410056c4800e080035f080042d005a69001237ee5c004608038b7064de8808008003fb39ebb880240829aad000ca0801c4859e8003c5fc730017c083b79d0000e880be080222b01248c81c4080933b00e2c4826815faa400cc42533400540800755004cd480aa29dcb00006080032b00464c805408628c1000094800401dbec00203d28bc0006080067f00ae3880cc08061c7010b7080ea060eec001e111e20000a080028d151944800602bc80004e082baf500024c80120800683024cc080c008002871173c080bc152cc80318080afd5000428800c1b1180001c03a06800240800eed120900802a0204540008088ef7900001c8006933770007603f54c002007d864002808005ab7bbf7c858a0816c45000800800608004eb00391480340807895000f3c8018,
  0x802f09000600800e898c9c00180805b19016c0c80e801d9dc00146ef1740046080013dae5610810a080364f01543c80cc277274028e4399d80262050964003e135718005e33ce6400a80802c0f00435c80d80800a3905a144801410819c002208000b508007eb01a701000c04810800600ffd98009008000df04ab98806c08003f1005970800c07444800140800943013b10803c156f68008808242e9000bb880960808c81000a8c80e404596c002407d2d40014080078b0104e480e208036bb006cc0805c080023900f9b880481399780010080756b0026e8804802fe980014080329f007a6080060454dc0018c2f03c000645a01800880800ffd06de18817c03adb003dc100000b08000c76421f900240204f0000c08008830164b8800e0801f850a5bec80420dc8e8000c08012370b6c00801608012b3004314800e08005fb013f58809c08012b502e5808328,
  0x8f5d1d000030801409f0c8001008010af014e38804820b8d800668e78a4000608008c30030c08018053670001e0801e2f0010148044050f2c000607ebc000180801cc9022a5080340803d91000be8801802ddc80138484158000841099800283f1e1800380ec398009c03278000b808028d9001050800e023354000a08002ab00a2608060080006d080008b97c4a1001e321bc400127f8840000cc82b78002c080097700671080280800bf5002700805a08003a10093b480ea72f8b803c008b698020a0bb71c0072396600001a080059f02462c806c13003c002a026c6000460810f330000fc801809e174500000c80fc08ab4c001808002ef2d17dc8044080363700110c80420803ba50005b0804803f8e0009a0802afb001a648056080001f07ae4080fc09f098003a080055d1467fc80088c1a24005e2739d80084,
  0x8016e501fd788004062820006e080ec5d0002b4801e32de9800183b372800b2076f5c0008080122b00fed4800cdb45d401a45485e400dc06aa0400440219d4002409358c00280804357001a34804a0803aeb042c58804c08007c312ee8081d0100003b0883a080480801241001a9080180801f4b000ce0804608005b304d5a4803218c430001c080095f001c08803c106c8000260800c2511df1481d408375df00007c81ea1398a8017408000e9080026b01f591001846926000083bbc9000164a8e3c00300806c2b00054c80300ab2ac00f2082145100034080a00805eb70040808150080027704dd60802cc1b898003c874eb000600380b000640634f8001a0802e79003e0c80780ca39ed00000480641ec21c00861de3f001140821d33000c88807e0801aab028c1c846208086a50085588174083cd2d00004080100800a6f6a96e080120be6ec0006,
  0x6ad6b400280802ea505571c801808000a32c64e480061656c0000c053f88004808013af1af2c8809c0816fa50001e0800c080101f01237880421174140002080346300cbc0800ad8ee74001e1e6db000360806641006c3c801a08001df0185b08018080195b008c208018080003d07ff70801e3d0034002206e13000489042600036082021b0001d4802a05e1a0008c081d075001a68804005ea28002408456f70003c0801e0d69d4001e080b867007a58805c0807091003d70803a12305400120992b800022a75c4001c09451470000248018041f9400a826549400480822e9100017481d60801a3511098080162678f4010402bd8c003a1448e8039870340802380805315012f48806c08003ad2c1a208054080096b0338e88014113cf00034080045d007f68801e04c17c008c0802ccb02f36c80181be87c000a0ab4b00074,
  0x84b829000078800208002cf0067cc801e01bf88001c080067f00c120800208001750f5414805208086b7000228811c081bfa9000d4080fa080006d58ffec80501777dc000a0302e8001808001cf043db880b408000896330008014080552b0055488042080680900b83480040802987001b9c803cbe9734000208002234e8d5080041414f8002a080016111b5fc80128395b0009c0806c97013fc886f0080792b0019c880660800a7f0019ec805a0813e37003348801408006d903a9f08010520950000c080004905b248801e2685cc001408006fb026f84802a081177f000c20804e08000ef16d7bc8018a8d3ac00060800dff0050c880b408017e9109820802a080078b1b8024803409ba02500000c807408002930cddd4802ab7ac18003ca96c90006062c7b000420802ac5000c64807c0800c2f250674808c08072b300020c8042544118004607a46c002616874000c6080028104220c83ba0802d4d039ec0847a,
  0x800e4b001b90802c080116331493880240800959014770804603845400860802c390014d8805a08016eb019e7c803c08042f1000b0c8142080007f067f988066730614000c0800a391aef7480320800bc30576a080220f611400c218ddd8004c0801ec70ea0008014080c5c3001b2880cc04a5c00024080bb1f0002d880340804a57000c30807208007cd001c7482e80a0c2c01aad0b018000e045634000c2c789c0064228ef40078bc622c000c0915ee90000248008096ce5500001480040800d5500f4bc80568de3c00022869de400b00c0f94004e164a8000520800c3101593c80027e3ed8000a65bcd4000208013f90056c0801e080058105219c8186ceca08004c080045d2d50a0805c08018d925f4c88024082f6000cc081651f0001e8804e0810fd90002bc850a68297800dc08000bf16206081040800115106468800c0800f290034c0806c080006108002391fbd790028,
  0x8614cf0000d0801c7c8a08007808007c36d6fc880120f2a0c006008072d9000fcc803006687c008447a0b401620807efb004e188038042448001c0800b7b01fbf0809c0907b9f000018800c1000c61001a40801e080085301fdc4800c080006b0495b480500807c69000374806a08005cf4a455880240809f9100201080240800335004a88808408002512a65a0803e0802f4d06317c80181e71bc000a05682000060803bc300273c804408092c30009148012082d8db0001b88018080040706ff58805408002772a9fb080ba0800d1300d42c821008025f7019d8c80c614b4f004080802fa506d4e08010080011b01944080180800ec35060d0802407ab68000c0801459004dd0804463a048002e08046d503588c80060800d030012c08018080032b00fb1080303f3030002a08010af0268bc80060800f07003570808a08031450012e48078051f24003c081077d000594800c07173c0014129094010608000b5148e7880fc,
  0x1000007080006daa49c1401406d1c8000a080a2a90039e480200805a9d002efc801208005db00c760806c086890f00015881123c977400980800f95000e2c806005549c02dc0933bad00001c806008088ed002ce480660800a93a202b080401915b000060890ac10000b4808a83d990000c266da8002a42c93c000c277e5400183b1aec000603b070005a0801c8d018fcc808a3e4be8036202b04c00540935a3f00001c803408023ef0198b480380800829cd1234800a0b53b00020add070001001edb0002a080289f002f1c808608035d5000430806008008f50c5ad0805205c7e400080803be100283c803a08090af005658804808000ef0800119060979400c0803ec500cea0805a08002812e5f9c80c60800a7f0df7a0802a081e09700072c800c0800049046dc4809c08004c7041064821e080005308002c50a298101e60c6cafb000004807c080565f00108c80300821475000924802a08010731157b8804e080568902367c803e,
  0x8004cf0053e480343279cc001208019b123bb78827c080011908002090ab6c104a6088003f00007c8058039d2c003801972c001005f5a4006208001330800611011ff1001c0ebcf8020608004ff002d34806a08092a1003438800604d094003201ac4800a202c744001008070c3000dbc802008247af000154801608139f1000888813e080358f086b8c802a2309b80008080042d4573d8800c0886d9500002080480803dab00eb908022ab0744002008000c108000c5442c6d000408011e7016f5c800e7cdc080028080362304c0c880980800449883e98807004d7a804d40211e00002081523b00017c800c0802737000c048046081cdc30012a88002873184005a0ab58000580800175080030502f611006e080e90f0006ac801e03f608008a0840faf00008c80a008029d5000654810408003e500664480d608001fd2d5d3081f408003fd143c38801c0800e21061dd080024ce694001e080cd67000250805a0802089000df4802e,
  0x81801100046c869c353bf401de08acdd5000048805c0741a0007e01dc54001c02a2f4000e694f30000a8542a400120801ce107a6e8800c70f5c0001208012b306ac5c800c0840bcb0000548056028798007208959c00640802969000c3c804e08002839d1070800ece7104003a213f00001a08fa13f00001c8028082a28100006c80aa679c18004608cf115000054802a080119b042a688026080ba17000404802a08016cf05b1a8805e08002a5008ed4800841c19400060800fad0024b080842d593804ec080475d005050816008005ab035e5081520bec94000401f47c0042030c00006204ef8c007008004254f6884800e0804b3b0007c08024080062b5135d8804e080da1d006764800a080001f08002691400b90042084354006c0368c40012080c7c10005288078c58668007a0800101080020906d8f500700898bc006e23ac88006a082eb4300012c8008,
  0x1dc640002080f551000de88012080016108fb34800c49e1ac001808005113fc32c80780293bc000a08001a50715388012080007f080013d054355005609d87ef0000088018084e28f00005880a202c1d4005a08007f706af00800413dda800600810715000b58802c0800dc7003b20807008003b9109500802a077a84002a08005a7139c08804e0806295000444801e01cf80000c08003a9018918803808004450088b880d07e3798001e21c9b406fe0801091003ce0804612eb1400380858b310000d4802497a02c009608084f700bb3080040d80d8001a40699c00be0800a1f0025f880364796ac0018080010745a02c801a0455f8002408000e92dc3a0802808038c500bc70800e11edcc00d20801327217b508004086c5e70000a8800c08176f30000f0804e0800b1105e14c802a080004f0891c080180e57d00032080170f11b05480400771fc00505e0f3c00e207d3b8009e,
  0x801271173eb081080800af10054c0806c0804d05003e588012137b7401100b52ac008e0f1a88006208e36d700001480280800071457e3c800802f8240022081ce590004e0808c08031db00ff68803408556af000060800808033ad019bb0802a023c5c001e08005ad31e8808100080009d01ab8081040800f5b163f28856e02934c0002061df8003c8070e0001c0872c97000078802c08025bd0007f0822e08201fd001334801287839000040cc16800143399a000400800167010ce0805c080ebfd0002088016080d2bf00027c80060801951012e70810e080b0530037ec805c0805a3b000514801202d4b8002e26397c00060801b9100af5080966df2cc006c080033d00450c80240800d3d3881f4801417a31400280a9f2c007e6eded00758088d5170000a080e80f25b000140555f8004208f3bc0006080062f0043b88030b63f680094080aa590091508012,
  0x18badc0136082a2800141d2f400058067170002008029690243b08018174e60002208013d5006894800c05a21c0054418614000e0d5b80002abd74b400280e75f400c6080009708000a309951100ea08051f700114c848e07a56000f0019b8000ac4db1880194025700000614f294005808008690113f4803e049688017a080049d004364800601cb08001c099e70001e080022303caec80261cc7f8001c0cd59000067cc22400261c9408002a0258f4002e1df35800540842073000360806c080006b08000e3bb70e9004e18c0cc005c08b7a7b00001c808208017e9001d70800c1248a800183b1978005a08000b3016ac4807252d010003e028624018c68e4bc01a20801e6d08764882ea080003d080026b0420dd000a073bf0002c080116900cef8806a0800175cf764480964761d80054,
  0x800b570018c081b86ddcf000300d2370003a08043bd000c9c80240800c5b3938948032080019101465080220800b3f0434c4803c08356b9000084803608229c1000c7880629bd82c003008002e71d4fa4806a4ce63003d4080b3870091e8806c0427d00012080064901ba6c8004313674000e08001d30aa01880700d603800c608002dd080039700624d0018080082704ac1c809e080006703f430810e0802f0503da5482e20801bbf01a75080163abf9c006608008ef0046988006d422e400063a2c6000420837f2100047480446944b4001008117a90001d4813402a99403c6080035966a78080cc08059ff0043488016080049d00ca748014748bac0028080b07b0012e4806808004fd01f994800a0800a9701d9a0800c080166f0243d880180802bcd02bed88018080042700b8988018099cd8002408030ef0943b08018066840001e080838f002ab480020801d4b01f10080fa14e32c00800800ce3367d5c815c,
  0x811d110037c8808a080005303fc84800601d6b8001a241a6c001e08b948003a080386f0057b4802a0800241105900806213e484000a0800065080043f0268c9003c612870007421d4680004080082100ccc0801408acefb0000b8800c08005091bff8081361b5a6c01745b311c00620da228001808063170005988010080005948d488801e08100790004ec802608df52b00001080f00839d450002f081240a6d8800860802849000d9c80781b659c02a602dca000100800edb6ad400803c08005db0aca88802ca9fa90002a2654b40040080050901b2ac800e08016b5004cc08034080103d001188801e1a376c007e18d260005c13a6d8008e40cb0c005004c90c00101b2574004a1e3998000a59b3bc00aa080524300149080f40990ba100001881ee0818c5b001eec803c08032cf00171480480801f0f001a748004027444013a0811e930009288244,
  0x32283c01d4b4672c005615ba38000a0800a57015594808c7dcf8c00ae0801aad011ea08018049a90017e08035bd0419348222082fb55000a50804a081aa5b00014c80120802add002098801c0c4e00002c2637c8000aa8cf54001e0800fd9008148809c0800443004560800808025f7020a10801608000e508002e707c68d001824af44002c408de40034aae1dc0014080103d305714801e0802a2f0a4510800c0becd803960803c89000cbc81ba0801e8f002da88254080021d017d10809c080195100b738819e080004f3453bc800607f970001008001f302fc10800e82ff7c0042080135d002530801e0647bc00048fe9ec006808b106b00007c800408019990230ac802a080d01300018080f60800115080031d065ff500120801db3007a10802a08007db003cb4801e5c9d6000b4081a11d0009d88018080dbf7004c98803c0801d35001110806e04c68400fa0810aff000300849808010731a17b0803c,
  0x4191b400200815a1f0006d480480807295002174803c080af2b00833c8202080008b511f98800c6deed00062080064700caf4821409540c01620b98e0000607e7d400263ffc980034081227b0001e080080803bb9023170806a01debc0050080015db2d74c805e1e44a000183d04d00008080020b47d2e0801208090df00b9d4806608003971b75108052167b44000818a844036007171c00a008106310039fc8038080025f02ec0c802aa16998002e4f731c01620800097028ae8803e084446b0002a48150334eec02bc0806c9b003f84800208004c10032c0800673de34006a035fa000f00aef00001e0a0b0df00000c801a08034bb00a7308054080074500ad38800408001996bcd60809608014d5011424800c08020b1057abc800c9e3244000608001b7013008804205ff4c001a01e8c000ac08000a358d898809e03979c003408092ab00603c82c4,
  0x807a6500030c8126084e155000390800e0805e69000304802804a094005c080ab5b001c0c808a3147e8000aa992cc01b0080109d4315d480f816719403e47a2b9400607e816401de08660ef0001b08002080008308000df11fe05004808003d708cc74800a08223e70013c8800c08008e100a6b080060804eb300056480326915e0005283e2cc00d20827e4b000918802a04989c00140807e7d00380c80c608008db036730812a0807d8f002a6c80025f4de80024aace70000c0330b80016080410b01560c80387cef7c004806fbbc00340579b40114058524016a086712700002882f28c180401dc17521401ba0801db7104aa88030080041916ff08802a0806fbf0109a480565c408800160806d2700297c80320802417005bb880940805d170007e0802c01a73800524ca97c006005a74400440824a4001e0ea260000c0881d6d000028800a,
  0x8010850010b8800ca78c70000ace385c01161540f0007684fcb401b2080009d08000ad03a0a1010c56056801e2080d28900037c803c080006503017c809c0887fa700005c800603a528002e081cac30004ec80a84de1dc002a1b3618001e0800e7d0102fc802a03ba18000828b3880018080d715003a78808a081244b0004fc8028245e440132080c23f00015082be034d64014c0807033005b24808403fcd400222ba970014a904254027c08004a30130a480329190a000540d3dc8001808001e7080028d00ba29000c0801b37000ad0802e080009504c374801e0827a5500007880800290d800182289c800100800511255078805037d24800880826bc1000138805611c204003008007c90438c482b608001af19d2e080920806241006b2c803408001df024324802001c76c00486a297400421081000054080554f00b1b88028b329f80006,
  0x10730000340800233019d888024080010f37b810809e06a58c00f00c9d58500000480161155a80002a4042c00063ce818005202b14c00180800e272519ac801e080817f00eb98801a02d4c4004e133ef800160801633124224802c080018546dce4808a0d858000640aaef8012246f02400460284b800120d580400263cffb80016686a3c0044022acc00340802353074cac800e4082c00276b584f401bc94a4a4018c081e9f5001714825c08055f3003f3c8174080d8a1001734805a0800fad002fd08018085ff950000c0801a08009070019dc8016080026903126080240800647003ac880061bcc840078bb48d4000e0800b472ebb8080100800c1100afe0800608001eb157df4803c19a2bc007a080319100060880166dc83c001a081897d0015b8804e496034002e09bf7001c2085e35500009c817007a4bc0012,
  0xc85b74003401f68c005a08002cf04c488800e0869e4000621617000060490340004080015d013dac800e080044304e220804c080041903c3d8803061a1780024c7b4200068080adf3004370800c08002a530e0d880100800049080021d10c549001824f52800d81c036800a412fd70084c03dc2800520802737006b9480140802f4b000c1c80460813c5d00168080360ad8ec00120817f51000f3080020800d69001a3c80603154340018044d4c00361cd3300066080a0790001cc800c080035f120404802809a9af100000c800601f11000600852f310001b0801804a3a000140802ec1002c48801608075bb00201c8036080049301056080180826d7900009080366f7344009c081b1670004d4801a0801843009c98800a0809040038bfa7fc0070080092b00246c825a0c3580007c0a7178001e08001c90a4f1c85ba0797f800640800641005bb08008,
  0x79a0c0036081ec7f0011608196082590f0002648092080f5950001308010058c50000808019c702a5e080160801f9d00120c8012080037132c61080ce0801c810014e480c608313b50001a8802408000f108001f3035ce103b2080b0ed0007d480b4080043f00d80c804404e164001201cf4800180803d2d007f888006070e2c0034080d021001adc804854f33c003608012df1ea7b880a40807633013ac0826e080187700686481c805508c001e0820e0d00034880e00806bbd017a38801e826c64000405988c004a08004cf003e00803001efa00048080b413003ef080460801b2301e26480266ab8c80030614318000605eab4002402ea2c0082025f800018c94dd000180800cf1150660802c08148a900017880960852dbd00021480a01a99040404330694019808010c913d0b480040248ac003e80c420005408c4e7900005881a80800eed02119880923288140018,
  0x8009850a77308020749590001002715000d2080127d0066e4807801b33c001208006493b3a788020792bd8003402db7000140800611014d888094aa0640001e051d74004404219c00e21874e80284080026b0de370800c23a4d8001608003a13bdbdc801a0800bc300c958800c03cfa0001c8e1748004208012bf01e42c803c3782c400bc034cdc000c0aac0c002407e7340052041fd000322bd7a4003a08000a3080010106c8b90030093739500001880024ec60400846fd1cc023808015910a8ad4813e08000c503b940809002d720065a0809c9d00105c800208013492db8d8801c0852eaf000030807212630c000808000d3080018d09784d000a08000470faa288008080e58b000448801806e198000c232eb00012082d3590009ac800c0804cfd011e3c80a65e8828002c08000e38a3430821a088fd9d00009c800c0801a05001dac802c,
  0x346e6c00084a5aa4000a10ad0000680904c4b000010807808002819403c0800a0802cad009a148006080a59d000f608128080004f08000a30bc0b1000408085d5002628801a080a98b000fac8004034b54004246ddd80008080128f3d0fe8802e08027a700063c801808003e51a67fc801407ba54003a08279cb0000f0803e080357d00a0c4809c08003551b293c822802059401ae0aff500018719340000e510844005a096e00d0000108234438298017208831af000144802a7e0c30001208001c960f2948012da7708004e08007450021248038082498500016c810808034c90555d4800485e54c005624e6980034add45000bc0b01c8d000008811808017c901fcf8805c08022b703949080760800679043284805c0808065009e0c80b80ed1bc009008017f30411b48038080156700148480a0080029302039481b21821980006651be404d808055070011f480084f49840046,
  0x11c028005c08007573cc76081060802593003eac821e08019fd002068800608004eb00625c81120801fd300c1f8807808743b900004880920813c7f00319c80900800c9d005df4809c08b22c02500b84f4001a0260180028103ba800180800883001a5880080809f61000208809615e80c012a080b9800680800409c63db8800c0805a670099d0802e080001708000596f07d5003c08004c1003174800807df4400642f96f400c008042530473c4827e479a5801ba081b4330015cc80140352dc005e6cbf70005a0fd0a4003c074f64006206ff80004c3490980018021e28001e04a0dc003e20a20000120800e71000f4481de08004d500726080722b47cc024804799c001e0a58eef000010800c8af2c8001c1646a000020870dc002a080065326c7c8801208013af00781480340802d4300090c854e08028bd004ba080a82171b00016,
  0x800f950079a0801c080142f0312d8802008006fb07efc8800a155b8c018c10ef3c0014080092b009d94806c0e06bc00600800be916fd0c81fe08861c700010082d0080004308008db037c61002e05de94005c71c984005a829fe802100802d4d0029188040080078d02f7a8801e080109d0c16148062022ef80070041538007209e424003c1ac0dc00420803b7b016ae8807408000c508000ef0a02d1001c080d1710002e8801e08145c700228c804a0b7fc800160e27f40024081169f000294807808334c0008080d2b3000284807008004fd00e754804808000c7ced5f48048089ba31000024801a6299e0002823f73000c0080b6d7000ed080560800119026c8480280800bb70035c480720804f750180f080c696300c01340dc2dc00ac08002ef02bb2481c20834e8f0001e080180801b41001a108012036cb400140234dc0024705a64005a8f4db800221288140006,
  0x8000c705d4d880222fabc40008080013901a7ac800a080101f003480802c08006fd40e3f880580536b800d202e0d4014a080bef90039c08044a8eeb8001e3f4ea4003c05e09c0094cdc59c001e0801021010920804a0808ad10003ec800c27710c00280800fd33306548026651d88009c08012fd0202a0802e0a5054001e0800611007338800e08011632ef3cc806a080043f005d188072088b9c0164080273700c3348190089cac0332080f0430002c8802803ec580026080028709b474807c20f7e400c2523c9000be0808fef000d8c807208028ed044a30800c647bc80014034c30001802398000280800be10302108060080385f0023108044080014b22e0b880b4061b800082ccb97c008a077f880036add6540030029de400f60da310001a080c8d50019fc802448ecfc0016080082102620880922c59c40042,
  0x3f23fc000a08007b5160698801408004c700a3c080126d9b94002402c69c001e0f03f8001c0803b2d0047a0803c0800d69044658807a0802c930037fc802e08184a9000258803208016eb00132480700413c4014c08069c1000494806c01982c00420800de71326e08046080042739c924802a080c905000f00803686976c006c09a8abd00000c814a08020e301471881a6b695c4037846d5940118083963d00017480d8392cc4000e098460700001080100800cb32a7d10806e08011d112ca04802a08000e9023aa0800a08021af05fab480120800ec300bf8880420852b13000054802c0fd76c0016080051bc1aca080020cba7ed00000480a6417db000021207b4003a080a7c90019988018080cc410003d8805c01a11001360801e4f0c5c64836c08000350afdac80304f35fc00200d055c00040813ab70000fc808a0691b0006276ff8400ae84e7d0003045e4500024,
  0x5700900042023e2c001a0800dbd0064d88028080629f0019388024080033b007260804e080808f00246c801eb26428000203352c010208001b105d80080ac08002ef005208800c0800713057cf08012080550d00461480020800071100f5880429dd41c0010080f1b70004a48044a236bc002a08001a308001a50589490018326fc804120802f8300f30c83d20801c4b048c3080142ec9d8006a08000b507311c800e080026b0065488066084229b0004c48018080059f1b45bc807208cb88002a8d6724001e05ab1800162f1abc011608006bb005d708064a88bf80048080059905ede8802a08019ab0452c4802cab04e4000408022a30051fc802a4ec390000838bde000960801615296084802a0813ad700016080d6026004014cc8074402d41e16740380080139f000f14816c08000a708000d319b90d0032062888004627a88400120223380002a52c6c0024,
  0x58df400020e14a000125d661400186390bc00d8080174100526c80165103f0002a080aced00048c801a0951c8005208001c108005d1010fbd005c384f5c00244e8aa400dc6f327c008c14e844014874f364002a08003730116708036097d940014080626500046c804208aecdf00002880fa2c829c005a4b807003680ec24002406233c000ea1b77440010080026501bbf4800e0800b8905f21080a81c85e0012c081088000408012970f0c00805a08110e30001448036080c88f0017a08060080049d048f60807e262a64004e0808fab000918803e083bf1d0001f48028232134003c4b972c0020080166d023554805208000b52c17208018080078d5e14f080cc0800a1f057c78800608000fb22aafc805601b4a000600805a9d013420819c0801b250030188098080062302c45883a814bbf8007008002b30666a880442a9e0000e8,
  0x181578001e0800bb723a30c802a218508002a0800d6903ac44801a08000c708001c90438a10046d96d7c0026101d5800160239c40282d8dba8013e9fbeec004848c2ac00ce0803d0304883080100828ebb000630801e059304000e0800191903248807e0803bb90024dc80760803d6f002010817008001990165d08004258828005002a89800a0080059f007b78809e08021f500848c815c1e7c4c00fc0203bc00240805c05000344801008199af000ccc801805ed4c00181db14c0084bd71c4004a0918c80126084d8df0000d4801e080092500205083b4080026902e6a8803a071514002008027af004ccc80b2073ef000a208ec94d00003c809020c87400d2082d3b3000498803c082602d0006f0800608009f5001cd480660800bc3008298801e08004cd26c634825e0800d1f008a6080500815fd9000400801e08000fb080028701717d0016080c635000258802a04f5cc0030,
  0x826d290006f0804a13a9bc0006079150004c2437380018080006d04a8688038085df3b000038801208094e1000b3c809408005f3080071f004705000cc8eaac000208005950088d080b80f810000a4290678012c031ae0005814a8700008083753d0000e0803408001370117d8804e30dcec001a08003a101c178801c079b90006c08018eb0612d8801208000fbcce94c801e02d048007a080035f0800745005e9d00040800eed2d27cc8018080360700efdc80060800f592807408158080af43005b708456080070900bda480fc08b0ef10000148064080055700af14807a0800133081770801e0804ccd000d648016028f68000e080098532d26c802e08765530000908024d6f9980018061d88000e1c81540022337848003042484800260493840052080008b08001c1063859002008003d703894883842082e000280801183003a50802a08001eb080044501440d0018080002f080c4c801404c5340016,
  0x523aa4009c037834003c079d7400de02cd88007008003ad004ae883380cbeb8002808153c5001c388054080d73f0035d080b408329170004688038059818005201af040068080546d0004dc807c080023b080025f00cc6d023608146b700160080186235700028080a757000a8082c61310ec001608368ed0007f88002080047f0db82c80520824151000c6080080f16f00024080a1b7000478800408007c35a7d4080260799b4016c598b6c002608014bd001b7083280e970000800800829036400803408034e100043880f2a76504002e706428007a029dec008208032b30032a080260c9cdc01300800185badc8c8020080097100af1c805a0802c9f001240803608005111dd694804034b654010a080963100314081000800b510081c0803808030df0662b080e80ab7800026080a2830015a480be08000a72b423883b6080049d088fcc82a601de00001008017410eb6208018,
  0x80044300aa14805408009430056148046d59180001e0d260c00320381e0002e13806c000c08001190c393c804801be9400443ed28400820802e57059eb0801e081106b001f5c801e0801c8b11e188803c0241200096da913c013208006fb55035080e03ae310000c081494b00195880280b1b88003617c72400020a8818007008017d5005c88803808099cd000508800c0801db300e0b0803c0801bd1003ea8801c0807d09005a6080fe02917c0030080089b12415c80300a8884008e0976f8047c08345190006b08028080015d4b7b00800e0cbc9c0058d0ed8c00fca4b4f4006c68dbac0002abd960004c0805347035238801e20bf740386080024b009380801601ae7400060800a63a9e7f8809c08000294570b08032080801500032c802e0249f0000c0805a1f000828807408220c30001d0803608029bf00094480a2031960001e,
  0x80071f00669c80080800a21051154806a0c09f0000e08005c90054d4805805625c0012080655f0051608006170fdc0038081630700026c80c001d624003c0806fd7011bf482e0026f1c0050080095f0a6bac80be2e449000d8080351d0233a0812805537000040800aed00cdf8802408000c12dff00803209e2dc02ee02a94000ee08202370000e4807e5de9e8008608036d100529c80423b1cb8002e1b0bac00140801d3f0019dc80900801343001594801802be7c0040080fd5100273c803058481400cc1f69ec001a080037703dd38800c0800be9025c40806408001a308001f309fc7900a8080057708007f7002b99011008007cf026e888102080022d00bfcc8048294c34000a31206000120c518400ae08022b70a18e0805a0802dc5002e7480aa080645d00887880280815d73000d088036980dcc060e053a80002208027c50008f4802a08003470169c8800e08005770d9504800c,
  0x27c3780074089df4f0000e080ca08772d900003c82c06ba844006a2702b8002c0805975001e2082ee0b051c016c081ddd1000594802c08019b504f9cc806a4d9dc00006080246b00d914807209f2100006080011b01db2c80620800b2374470080f01c95e001d408005ad291d78803010ccb80010080a0750017b8804408001a3009310803c01aac8000a080100f003d74806602326800380802441002648805e0800a630064d4807e0bfc7000680c9560008808151970026708048080011b00f180800c03ebc80006082060b0005dc803048f12c012e0a63600136080015100e31c810295faf00234094064b00001880da080224b00e7a480c612b008001e08065710018d480a659d000005433b958002048a0580016088944002005bccc0286080321d0005a0802a0d5e7c008001f66c00b4a62034005e0800a1303f2e8805a,
  0x801d990016c0800c0bc90800161d187c000c21f3240060080127300a80c808c961cac005408015430010b480b80801e8f0039fc807a08039e5050f0080300971e0000a10000b30142ec83200426a400100aa37c00d812690c000203bde8002808000b307b9d8801a08040db00853c807e03765800040809d270003f08002080ce930001cc802a080f319000128802a0fb584003c080129701210c803607a7a000ea0818829000d3c83d00800da3001b0c80fc02180400480620dc004428de94002208001510345488018080d69d0001c8802008010a30016a8806408000b349caa08018924990004218d5e40008080ca9d00014c80248eb22c004c08009494f4dcc80681fbd040030080036d08005b300bb550070236ebc004408000c5b857b4802a081e71f000310802e5eab1400148cb3240082080008b427bd8800c08002bd04c290809c0800139262d888018,
  0xd05c4000c902c5c00484185640006341e88001e1d80cc00040800a9f01025480200801f91002ac4807c08005092599d482360800833025ea0806c08009ef00fbc880d008018b900214881022565e4001a2193700024080722f016be8805a08068bd00152c8064060a2c000808002e3382d74804808000b3080016f1054dd006c27e2ac009a08001e71ad54080da08038330034e4806413c824004e3a8c1800060a6b0c02d802924c0114080025108cc3c800a1c473000920383b4000608015f7028f00801c091b94b00001880d404d9e000460fc684001e6f655800261ac46400480deb5c00c643d77000fa08008718c817c81dc0801ad70008548022080005340fe008038038210007c080063d446298804808007cd62185880cc082fbfd000450825808041350006c081f8183510003e080504700382c803c0de5bc00220d7958002c,
  0x81b7c100187c8024050ef4001608066470003c0806e08e454003c054efc00120822c800162105ac002a0802fdd06829880800800a39035cc8800c0800e9500607083220801c2b00983480ea08005992f15b8802a08003c70ac0bc8002041840006037ea00000c080c7bb0002f8807009d8b5500001880661bca14009e41570001c80808f990002f080f0035ad000660b42bc00160825a80012084220b00003c80180739bc00080356e400be073b4800600800de70014888002026854009a07284001be49ec74004808006a3002bdc8042080051b00bab0802a08084f10116fc808212e7d8030e080221b0592c4803c08024d70b62cc801c01d0c40048080002b136704801e08046e5002dc0806c790068021c01eff000cc069d680014080197900155080b8080037102bb00820a083010900012c802a08002f508005cb004b49000808001a5012fe880c6,
  0x800251c6495c80560804283001130802808005c902c100802a0800595005e148002051898001801d5a80036184a5400840803607002a4c8022d704c00014035998000a0800eb700287481040800f5909070c83d80801b250b33d481ce080003506e59080300e7fd000584345e000304661400032080063d00fd4c8004095599f00000c80020800f4317dd70802e0a2d1400a8c15edc000c080001d0a5ce4806e080004f11df508066019b44001c091fc4b00003c80320801d71020008813e0801c4b000d54800a080017f0093d88056080187d281f6c80a008000d301abec8236080015d080016700d521000408012df055008800608001a30800277010be5002acd01e8007e0249cc000608025f70a4610804e080271700b154805a0801ad70df860815c08002870062e8801e0800a6f1b2c04836e278fb000100e6d30000808164a700092080100800d3d38058080863ec2b401785d5c940056123fe80012,
  0x917844007e08000a727a2c080e60801741001f8482100800fb3002cbc801009822b700000c8048080b43d0003fc800879432c000608b45c5000068801c080011b00dcb080500800de7001490801008001bb91287080c0031dd0006e2c9f84003a0cce40000c18cf1800180a8df8004416b59000760800aab00300c804ec2428800427cfbcc001208091bd00114081facc38cc000602df400076080300d000b4c8062ca69d0000a0800397044304801808007b503063c818c3b982c04aaa6b72000540402a800b40800b290046b0805604c7ec004c52f56c000e3805d00024080010708005fb02136900340812c2500054081ca08b475100006480847629a4006c082228300010480300234f40052080014b0c8b688026469d8c000c083c53b0000dc8012080001d080038f0dd441002e0801567007e3c8026080037376647880060be5fdb00000480360ecaa00052,
  0x801a03049a08803c080979300d54080dc84e958018c080011500ef10804808040db006f6080120800fef05b89c800e15712000126cf89c0012080152b000cf8801e1d9b9c0004188acc0026171fe8000632a554000a0cbf88002a4c58c40030080246700068481e6080556f00f13880b408002a10338408056080fd0d003b74812a080003b25bb4084ac0cf758013208072110009ec8030036f34001e180458002a0803029010aa4804608197330017e880020c2f8400460848781000048808c0846747000260802812ce7000080800287035c008012086c5e100013c8036a9045000520800d79004d34807e080006708000d3055411008c2e0f1800be08a287b00003c800c08a3e11000024800801f2d400220803a2703f5d0806e080031300c4dc803a0772800008048a300046080041904cdc480c808006df02937480b4080152900178483ac08004c703fa5c805c087e90b0000ac8010,
  0x159d8000d801d31002ee08227110002f48044110c8400660800137058420802e08012d11432148110b83964027408000670281f48030080568f00390c8054080006d08001f708bf5d001a0801885037900802a08012c1029644801e080010701d8d0801c384f180050642e48005a1bcd3c00280800655002d6c802c53e66c0042080020bd1ae68807c0804aef02c040809c86239800180800cb50d8438802608001bb3c448480160801f4b00e9a0804808b7d0000e0801ecb0007cc803c3b93b4002a080075700935881ce08003d116443482ce0800773196b30801402dd48000418a80000180c19b000ba373a7c00300802afb04f76480d812afec000ea9f39000420ed59c002a950fd80064083b4550000f080180802b3108dba080140358780064188550006815802000064a4544005a0e2ee0002e080855d0049d48098080033d01a7f4858e,
  0x10001a50befe080860817087000224835a080099b010ae080dc02e9c80162080a7b10068ac80260806a870017c8804c08018fd006000802a0287940002084a7290001e8801658caf40062080247f005d0880460905940014084e0c7000254807608003b30342d880660803eff03c5ac801e0800443024e70802a08013df01b5c480440800b512edfa480123f1c90007001aaf000ce0800af100484c809a08000e3063ea0c2ba08019fd08ab24801e0efab0005408001999540688028ab92e80014027250008a080d42f00037481ce3901a004b60800b47031cf4801c2e61c4000e2fe4e000520834e010003548018030984001a12b788001008016db0d58b8800c08006bb16a2e08008080023b194510800c08044830026f8800a829e6c00240208ec003c08002ab0133d48032080263f01d980804c5e97e800240800f47056d60801808020e301cf508026029d1400a894c8ac012a,
  0x1ae28001c080145900fb70802417fb6800060f030c0012080150b04006880180802beb019128800601bda400900b391c000c080b03f0050c4801e0801c2d006d08803808056d5002828801208111e9001e0480160801d800080800449012bc8800c08006071f798080121da02c001e080d7a1001c608090080404501df0080760804ec1000a8c803c4821b4001886763c001e081da67000150805008012fd0a0f708114aca698000a08016b500d14c80960800fe9067cc8801e7a3ba4002a080003b0cf168815c08076df00b220840e0800199873984826c08005bf6d079c800610706000a00800a670425a080b40801d41000f188012d1ca0c0044083207100017c808a115d380006080cc9b000d4c8012105d78004202f55400244a2b64001c463c44008c1c8d6c0010054fe400ec4b8d1c000a0812e0b000360802401c098006e0a355c00ee,
  0x8000ef08002ef073d01000c6bd17800302f3db800425f360c000608957a7000068807e8e36cc00700800b8d0da5bc801a0ccef800040801357001e608032080128f0dfc9c805a08011392c65e8811408025cf108b20800a0f807c00060800cf111c580802c08031ff0045f880040801eef01bde08012080074f632cac80a4d4bbd4059a41e580016e08186530014ec80641ef51c0038080562300a58c80f497f3d40006254658008a2b0554004808000c7080018d0446c500028bd6f0007865456000580801693025e90803e5b2be4002e402be8000c08036e9003fc080480801999000e708002081609700010c8004048474003c08020b901434c812c067a7c000e08018c1000f38801e08060df001334800a13393800300800551223698800cd74ff0000890a6a000480817f9f000850829421876806fc08021b5034b70802201fbb4006008008e1020c4c8032,
  0x8083ff00907080120813c430012d4800c0802159000964808a08025bd018b0081a2304eb400e60801bd100fe50800c07a378000a080006b055d3480444dd70400160800281009ab0803c21acc8003c0800599300a2080120801d6901ef0c800c082f71300012c80181d30c4003c080db4064a9a06e8002e667074003c01fb6c003c08005cf47f34c802608005db002d708024080085d02f5e8804208000e51b5abc80460821d15000348808a0806e81004af4805608011c300dcb88022081199b0005048068786ed4003a08003cb00483080260800e6b00363480ca025710005408050830021188036cd014c000e7d04e000763447fc009608001011eb748804412884000060bcf925000004804e04aa2800120800cb3007c4c800c08b08400c4080314b032a5480ea0875e2d000180818c1050a8010e08267bb00087c82ee3c6e7002e872df20004223892c000e,
  0x80313902b608805408005cf754e30803e08003d153866c80280e6d0c00540850aad0000548224080183b11cd4c83b20809faf002190800e080b14d0019fc80f62e4ee800340a0c80001408135070000c880160801499021a7480502b0eac006a0801ddb002ad880180866fa90000a88020dbe198006a04176c004808e419300005480420801c13003ba0800608029d505e89c80427b74100020080a837005290804e0804219000d8480340800b7b68ea6480260634c0000a08000b5013e0c801208031a9027e5880186065b8001e5adc74001e083acf1000060804808005bf2cab7082b802ec20002abd27b4004408006c506f7ac800c0806697007acc80100800bcf0cdb3c805423900400380805c090004f481b00800f59032f8c81bc24c18401e608002a51fdab0803a22c04401100876a4006484a29c0080080059f02bf64800608022e1010f58800a0801b23005bd48036080050b003918802c,
  0x86329b000198802a08028df001fa48008080259300310c809c0800af300ccdc804206a6a80004058d700054080102b0717d880720801115026bbc81f2080166d03c3c08002837cac0030150374002a124b58005a6941ec0048455084001279102000463d752c034401b28403660800a6f07d74080280803f4105e3b08020083f671000190806608010210018ac808a081f7b700055080221ffa4c00180801d7b00abb4805008004fd03f404802e08000d301c560803808d7cdd000050801630ce04002a0801253030a508026a593ac00a00800fbb0db12c80021845e0006409606fd00001880360807dbf0006fc804208001010df15880d210a214006c0800e1d0312b480a20e4c18002c275810001808000c50675e080ac07687800b008000f108003ad020559030608002ef03a69480189fac9c0070200634000232bda8005209a3d4006c01cf14002a,
  0x815a55000298804208420f7000364808a033ce000060802f0901b2d48244081cc0300011480ce08002cf12379080d60800097080025f03153d01b802e04c000402ccac000642a08000020803347003dcc802a1e4a08003a021ad400360800e7d0812888042139e6c00c6080123703f0d880680b67d7b000008808a08028030036c480160810279000138802408019150904e0803e9458cc000a02535000320800f4f0240f480fc082b0bd00075481d408087bb00448480120270e8000a0800515004c148024080024b017cf48026080009745968080c613e214004608001c914ec6880363992c4004e1fd5200030065400009008002570085e08062080258d00bf1480c408002c50058ec810a080006d0800083052781013e02427400b2080e6ad0001e0802a065db400425f50380002238b4c001c0800f5b06e754804208029210005e88012080038b009f54839010350c00126aa3a00024,
  0x8002a5848bbc803c080727f013fbc8006080035b98b4a08018111f300024031c0800420806803000774801408039e500118480046ae42c000e1ee9f8007601e6cc003e0800ce51ebc308046080023314028c81320828d2d00024080b41eec58001459a710005ab78fe400cc01aa94008a08004c7091ff08048080188f19afc08016080a69100174c801e080028100fb2880320e4b3c00100800a618d570c805a081908b0001e0800e20c5dc00a801eb84019609f5b8003e07b214001e8c875000e828a10006a208024410024cc800e0d5820002416acd800220806e7b006114800e1e8f3800220800277042354808c02c5dc00ac083189b0000848042080006508002f90740410072080b01b0002c4800e024ac0000a491b44001e047a300050702e50000c04cfb80076364fbc002a09a218004ab5ba040036,
  0x1c1d000325df04c00720803f3b011368808408000e5561ee0800c0a93f210000088136086340300018c801a0a11f2100000880100800f4300ea7880140822e00270024140005408684f1000058805808001673cafc8801247e194003e23bfb8000a08005db03d19480da03d30001ba080553900111c82d221755802bc0800b2d003510802a0821f6500108c80360db270000e0800151080052701ea25000a01ea800006025d7c001e080023b0083e8801e0800a990074ac80020800907083e7880ca094c0c5000024807408b95401ce167060005e0800821562af480148627540046650490008c0802417057da8809008118b50031288054101f90015003833000040800d0f1b9228803c059550002a19b33c006008ad52700003c805a080260f07eb588188d08688003a0804c210152ac800c099c80100000c85fc33c15400180800dcd00af4c800c218b6c0034,
  0x80279d01522480541e45040030b118a4002a72ea0800a808000f1019ca8801648d56c003c031e6c0044080686301a6bc80120c1df80010b46af800a4082fdf10004a08028080e4a90009308038025ae000060ea1dc007808001eb01807480580802479004eb48024082a5b90005ac8008080473900d84c806614fa100018117c2000062f89040012c19310001208135e50000dc80ae04e1900046081fd8f000c3c803c4339bc005058fc1c00ba07d1b800dc03eb20010e962c4c05340b2734012e2048c0002401c68800300819e1d000da8805208000bf25e57c8012b568300038080476f0033a0809a0cdeb40014082dd1500073c804001dacc003e0800e090513b880040802ce9031980802c080eab300015880060800dab0025cc800a051be800020802069007774805e15af98000e0805b67000544811e,
  0x1b584002e080110500441080601249500060b64f9001400e803004e00a9990002e080759100d29c802608b888002e0800ffb06681c80ae0857593000030805a8c7d2c0002080133700fb4880184f12d800420ed35c002e08001b7080039700b74901d0080074f004688800a2195dc0026080164f001828817414674000962b501c00580808f650020ac80240800bb74d726480ccaa5644000608000ef024468800e07fb140010080246b0a7484801a091498004008001bb049a288014bc37e0002e080366d0102cc800e0811fab00194880540adec00016083c38500009c80180a2d49700000c80a2080002908f8e080360805aef01283480f00dc11c009035772c01280804a1d00a22c80580a845c024c2c103c04aa0808911012be880141000065026c20801893877000100af170001a06b42c001208019a9004138802a0816b170009c48030,
  0xafd05c005a52aad001740809725000ff8834807a9f803d2081b3ad00010480044aaad400365c340000d494e4b800d60801f7517dc6c805008075e5002374809a071aa8001e08068bd01554c801801debc000c0800cb30598d4800e0658e80024117050000608050ef022eac802808058d500b5a480488d7a0400060465a8006e0806713004a5c80600811339004b9480d608078bf00d410800c10dda80096080155f00335480440e73ac000a02547000660800c41828264801e080016f01ba088036080312d06c9cc83020608f801c6022dac004808009e300693c81580800a8102bc84831201a51800ac0801741017cd080020803bc3000afc800a90f018002408019fd000a50809e080103900bd8c80280800cfb223c14801e082c6830000a8802c09006ff000010803a08006cd0026ac800262159800460803e410003cc8014080be27001354803044573c000c,
  0x801319007100800a08009ad9f4a94803635e98000480801b73002250800608009a9001d4c804e6561d800b4325c20011408018fd10fcf88038092e780090076d4802ec08116f50016b0803c080004764ace8809e0806ef901511c802a080818900554880060f5f54000608396670003508010080014b1176f08030140310002415e9e80060309af80036211b2400680806f830003048082081874900037880020801003002314801e0800e7505633880a004297801d6080abf500701c8066080684b0168b084f2aea68402023391080008058a9800de0803d6f007d2c801208efb330000288018086a3c7000088804c0802c39000c30803641505c003c02c3f40036080038b037980800630803400385e3abc003a080c18b0003908054080033b0056588060080007f0a4748801408021c700b0008016089724001e08015f710d538806611a03c003c747f6c0008,
  0x89068001e1a429c002a0800ce50fb2e880047fdd60001e0800151012c6c8182044f2003e8080079dc4f7708188035680001008000ad02af6080200800c910440208030080adf5005a4080240de71800ba09fed4005808013bb330ad4801408000610442ac8006080003b03fe20800409bad800360801e4d12b1cc802a06d15800060800b9b90a8e4809e3021500004451b780024081019f0006c0802c027398000608000e3080038b08263500f40ced840012bd19b00048080033d080051b0062410078773550000808063eb00154080586ef9d00018219ba0005008adc00492110ad40046769b30009c28c6680090083e51b00013880320801dd7028ccc835a056ae000126e249c0006080137b147230804208024d7000f8c800a08049e50362b8800c0802627036cc0803008040f7006ae0802008195830003a080ba408af40066080380b021f208030,
  0x806155000b788024080071306160080720803871017b1c804c0221f401d0086bc9b00002c8384b210bc004647a690003211c824023a78f4480058200000565ec38c00c0805fd50027f0802404237800a2078b7c0030080085900351c8056080016700e00880061038bc000a080b31d008d188018503298005008020fb007718804206886c01061ecd3800120807b3500137480480808c47000d2c803e08013430025888046080b82b0028d480240800cb900f4ec804409a1bc00960201e00150080009d0800175045d41025c080001f0763f8801811fef8004e66c894046210000890427f8807e080036d0700d480d80800e4b0019748008114f4c000a0801b7f0179b8801e2add04003e16c8700042534bd4000c0800305019954804208002c500bc90801e1b2534005e031b1800b008084410026d8802a343244000453ae040182080153d002c388030,
  0x28cb0006e13fa44002e08000d3080015112d33900c0040848003c080963b00a2008386346f1c0082080002f080023b08dd51026008002835bb3b0808408006c50e2fd8801008005db00b47880140809b6300a820803623fac4002402c18c0070cb61cc0012020e68001e5b8ccc002608000432fdca080b808004ff0202508008022f60010e6e3b4c002a08058ab004670801e05fca4001617f0580024415500005a08037a300981c806645468000600417c0002a0800a4931275c805c88fc0400160800175015c78817aa3554c01aa0800e1d00bc40801a081ffc300020c8006041f0001360800cf7067e6c82c00800c4102095c8348081e6490000ac80d61e4758003e08edcb30000148022045888000608f7b40032166408007609367c300000c801e08000a3187380800c0ec6580014094840007c328de80012080043f1c6e6c806e,
  0x4dfe80354135d8000369dded400600636b400a808330fb00033c80b6080da29003cc8801c40d160003cd88fb8000204eafc00a20800bb7185f20801c2d5a7800080256780054028d50006c0808ad10002f8802a082dc7900046c801e0f5128001c08000c508000e32beb7100260800b2302753c80187708ac008208000f1198c30817a0800905012264800e080005908000c1046a810072352e64017408051110004c480340464ac011608000890800097103a6100e8080036d038010818808091bb0092c082e808005ab0184f08088d86960000e081b0e5000ebc800608006fb03e8b880460802e010004d48042080af43000258803e089b4550000348006080316d0393208034083835900016880660806d3100cf84801e0887cef000030801a033ae40082919a58001e7d1e34005c080097100503c808e08007cf005ce8827808020ff000d58801818177800460c3eac0006,
]

theorem S0 : RSFrame.seg 52065456000000 52065456998296 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414410500100114510514114114514014514514514410514514514514514114514104114510514514514514514114514414514514514514114514514514514514514514515515515554515555514514554554555515555554504515514555514555555515555155555555555155515545515555555555554515555555554555545555515555555555555555555555555555555555555555555555555555555515555555555555555155555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065455991808 0x0 D0 7692 = true := by decide +kernel

theorem F : RSFrame.finOK 52065456000000 52065457000000 52065456998296 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414410500100114510514114114514014514514514410514514514514514114514104114510514514514514514114514414514514514514114514514514514514514514515515515554515555514514554554555515555554504515514555514555555515555155555555555155515545515555555555554515555555554555545555515555555555555555555555555555555555555555555555555555555515555555555555555155555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065456 * 1000000 ≤ n → n < 52065457 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065456000000 52065455991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065456 <= b) (hhi : b < 52065457) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065456 52065457 RSData.cov b hb hlo hhi
