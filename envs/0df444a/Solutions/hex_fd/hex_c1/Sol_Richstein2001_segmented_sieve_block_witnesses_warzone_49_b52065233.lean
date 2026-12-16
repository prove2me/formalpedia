-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065233
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:42:21.25643+00:00
-- url     : https://prove2.me/submissions/8c6a3229-830a-4b0b-87a8-a208c3745044

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065233. Every even n in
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
  0x8596570000408052080009d0891fc8020080044f00c6f4800a080061104bf488006485f4c00c20802a1d00aad8803408002e3009e108042226d340096082982d0005a0801208023d5010b9c803e365d8000120c13c400480418fc005e022890005a36b574001a020cd80022180000bce6d5480620815a4b00052080421ddc2c01d20d7478005a0932dcf000024808608004a30043d887020800751002804802e4ddd68000c156e40002008003011db480800a080ba53004b24800c40c79400121f6e3000081046e0001808033410247f0804c080cb710013388012b315c40002278d50004e08003f507343c800c182b1c00540901e6100002c80ae09c2b7b000008800a7c1f04000e080014b06e108801637cb54006048ed2400360858b05000030803808015b501a680800c0805ddd005048804c080081500cff0803201fb64002208020c500bad89558,
  0xc27980007c0688c801a60de5cc005e08036d100048080920806b230004cc8022080028109622880326ac75c000c0801565000f148046019f50004807a880004408018370457b88078080094f00386884a808001df9f6c7880d208058df02b61480141b0cd4001c1278fc0008306b74002e0800265274d58801a04174400180806df70002cc802e0800f171150f8801426b420000a07542c004e0816121000330802a08018d90015cc803007122c001a080680300042880180801091001a3880dc7569600074cf56c8004c0800eef41cb2080200800607004660800a627624004408000e504b3ac80640800095690c6c803251524800220801163348cfc8062124b500012c662cc00286adc0402a66eab70009208494690003dc840270622800d038abe8006e83d52c00360806ef3001880801008d0f0d000060800e4c7dac0042,
  0x817e25000abc801474303c00420801f1b00145080e4080214f000748809008000fb073d7883ee27fbac002a560298003c031b0000080801b25005e30803408067ab001ab8801208013d900273c803e71d8d8003426f580002472856800b0080026903c4e880600805da301e75880cc5a0f8000b4080078d00b90880a803713800280a879801320800b930038c480c00800035045bdc802a08016390addc08002352e94007202d218001008ef5a90000188008080a55300032880160801115002a84804208000c70800509026c29006c12d6e0013a0802da10b5ce4841808021dd066a44803cce9154002608001f308006a300b639007e080163301a0d4807e03b9c000120ed6c4006408000f108001af01b27d00920805453002e7080d031ef30000208002e30053ec803a080b0690069a8801a08058d50004648046024438002408005b30e4f90803c02f2f80056c041e400941434b40122,
  0x800e350d1e7080300800cfb003af080040800239389aa8803e0c240bb00000480dc0826bc10001748032080c0ef000350807e080114501511c8154080009d5f3a0c80500801d4100187483f408000ef0350dc801e573c7800020801159000e14806c083fdff0004b4804815416c001008bd19700003c801e08002590459c080128693dc009c0803c3500dc44805408116950000e4811074e74401ea080062b020e6880020800c5f00153480244ca4040028081210f0016ec805a53b6680050080a8d700a28880d6080002f8d210c80380804b2500486480ae0800b93372ce084d4080d4b100026880700800035080008b071d19002c060580003c0c7d4800401be20800180802db3037608801e08005510089048006071a30002a08001751f197c803208000a3080010701ede90036080103f01049c80300baa9400780804337007084800a08002570122e880060804bad0018e4803604149000a20803bd700114c821c08032ed015e948120089365b000024800c,
  0x137904007e0800a9300d5788036080022d20be3c8006080151f0225c08092080094906d5ec80643054e4000208285d30000b080840800359004bf881480804b77023dd88120080004708001151d58a900de08342f70002ac816e080c3d1001da0801e080067f62bbcc800e021f28000608167d7000a7c8018081912d0001c4803a080854f000258804408000ef0762b080960cc5ccb000004807e4730f8001e031e1c00a0080017f01676480f60c9cc0010e08475bb000384806e08004c118fc68801c2468d0001a99301400040801529006da480380800a6f001664804e080665b00a04882ce08002339b54c4841c032d64002458088c001008000c516cc5c80720f3be8000c0a61d000500800a850022108022080163d000b3480180802c0f00228c801e080010d0800335034d41000e70b68c0012080015b080063d00a2810022080042d0058bc800e561d6000660802e5702308c80c0653834001c01bef401ca0800509013688800c,
  0x1e7b000d4080d3a5002378806410000ad0de4e0849e0bbfd40276080013d00f4f88020080017b014a688018080664101eda88034ac9860000210ffc4000608943750000b080180814441001de0806051a42000b40803c5b000bc880485b538800400800097046d88800e081adc7000b3c8016081564d0001e0800e3c9a0400060808e79001ce880900899d800366b833c00820800409132e58802a0804df900a4c4806c08004bd016be4800c0896ac001208003df04608080cecb6a140024081985900076c8030080034701d4a480040803b7b00552c806e08102fd001ca880b40803637031cd080f608002ab0e3aec80ea15c5f0021cba5a98000a0d196400061db9c8002a08025ab01098c8014083d82b0004c480a008201402a8080052f047b6c8016a0542000382be470001e080d8e90001348010080032908003d70196450018084d2850001748024d23414004e2042400006,
  0x8045bb0098f881e0080132701556880cc65abb000880800053056f40800c080020904c2188080081b49700011880364c05140046021ff0001a080d5370034e48004211f1400063333a8003038b9f800380801f4900a628801c15786000bad254b4001e09b310000c08004bd014a78806e0802c2f003a84800a0800ce5062fe8802a0805d1900096c80b6509a68008808005bf319f9880e4080031308003d10048f100062e6cd4001a08019310043d080c6841234008e52e5b804a428ff20017c08093ef00846880223be47c00500800779147824802e08008bd0081a880fe080ace1000394801e057250001e1d93fc000a3448200084b9c778002c0932e75000040802e454b3c000e086876b0001a8802a082b0cd00010480300c919c00e80c6ad4001208001c9063ea08098737cb000760263dc002a3bfb50002a65d5640006,
  0x82af7900063c803609eba5300001880b004b18800400804eb5021198800c0733b000560657ac000a08049190095108026080a673000ae48016080013308003fd01add9000c080002b08000a706f2a1007e0fef64003808fcd4003a080069d1c77008080080006107580080460749dc00544503fc00547577c4003268bcc000720801e2b01672c80b4080917b003e248078080610f000cd48228080064700c53c8448080002f08002411c20b500180800fef00360c804a08000c50491e0800a0545dc0014070ebc00160801aab08d1f88018b68038006808020510009e88016080a8c10008ac800e03c530004c08067cd0018d88002066424007608250e7000078806808016f90e973880a0030498008a0801391011a5480660238c800ae06ee4400e0086da8900014c80660809151002a10803a4454f4005c543c04001008009eb26091c806eb5173801622c5094018c03a82c00d2,
  0x80044f003b4080ae0a3ea3b00000c80500c873401968290c8002c0807f790005c0807c08005d14417f88020080098500e6088030080a855001268807608006d91d2a048032080f11b0003e8801e499abc01120800185050f5884be376b4c002e08071fb00cae0801808000c50b2770802462efc8001808075bb0059b880200886b21000028803a01a49c003e08006f72b5cc8803601b0a40112080139d0125288246080008308001990276b50026937ee00006082a667000494808808148550000b48012080035b4d6fa08014081c48d0001488006080625f0020fc806408050ed0004a4806e1253d8006c08001a5008d50801001ef9000322ebf14005e08016d308d390802408009713e87e880748885000018087b5000524ff704005c0801ae301d33c806c08132670000dc8004080095f003c84802414420400e608000fb15f68080b403c6b801da023e9401360816399000c1883b0080122900a8c88082,
  0x814c2d00132c806e02338000602e1e400064364818019a08357a10001048054103b7400400803a4b05ebe481461ccd9000d6c1f16400380803109004bec800a080118109f5a080180839d00144064db801680801b2f0e767881fe1e3eac00380806965000bfc806a08004cd004b1880089faa480034080ba070031e080bc0800c5b00ea28800c01fd30002408006a1009358802255fca4001808005a7003eac806006b52c00140800fe920f374805a08f1c80006624a6c005e0c1290003c080a1a500109880440800049180890821a0804f2d00344481700800dc922851480d60804e950003f0803808004a9c796c0800a08760df00009c80860cc0e0004c22243800140802273012760800a0810b5b000144801a081e5cb00074880ae0899e0900007c80de08050530011808072080fff10011fc806a080017b0161e8806c0801085006330802408115cf0007388072400be40042,
  0x79af400a85ab2a40006080006502d600801e3a125c000608002f922a628803203235c00481118d4000a082197d00009080060abf96900000c801808007450324e4808c080048b00af5480060800e95004b1080703a4850004a08019b100ce3c800408005d57e68ac8002080064901793080b80346e00060120a20005008018b302210080400803ffd000d8080b00849d5d000460801c0818ccd0000a8802025d938000a08137e300083480187d4e1c00560800c250d9aa8815c080636d01f70081aa0d9ab400040805da300258c803608000ad08008bf01cf39003203bb040030113f1400960800dff03333880ca02f85c01640646e4009c0f90dc0064080f97700096c80380811e99000adc80960ac4900004147ee800540fb0a0004208701c90001d4805a6911e8001ebb9bb4004e12693000bc0800f7f002968800c032900004208070e5019d8c8010,
  0x5970b40060362964002a080800b001db8808a9f720c0054314eec001e0802b97000c90802c216a28002e38efd4002c04ef94003c1c56d4002a69b88800dc212820000c080025f045918806c0800f31379830803e4286a400282236740006081a9bf001038802005e2680076100001711181c800e06ba50004c08000c708b3c880b00801a8703a76880f4b56a7002e808009890d116082d0bc9e80008c080010d034bc88006584adc002808003d1005c6480d40974bdb0000148072080002b080007f18a481002408076850007a8800c01b320001c962c88006270cc0c0064080006d029fac8036800c10001e0801fe7002e44802abb2a20002c0804859034f8880a65f1a8c000605c2b000442597c800a2087b540052080018d4692c080c80f69d002b8416440055e08043cf0010fc807e65f8580016,
  0x80016700ae74801c05ff4c0036b77b30000208010f1001e4c80d2057758002e08cef2f00003c802a0694f800089d11380066080032b04873c802a02cbe8001006c9a8004408000df07fb808024080b22d00078880066531dc00120816d27002a68804208004a96bde6c82bc082815f0005c483bc0a954c0016296ef80014136940003005b2200028080124136579080320b14040046080072700db608036029afc019e18946800d20806c7d0010ec80c0348f3c002068397400660801a89180fc8806c080023308002590128510012103de400340809ba1000684803203e000008a3fcf14000408051c100f774803c08000ad024b7c804a080004f39cc0880340800359727ef080180800047080005904554100e640ba0401984c68f4018608000a30198c880060e0c6c002408005cf0628b4808208110f5000420801ac827740288080074514f5248010,
  0x8004450c9acc80040801b2306eb74800641a5a0004e0241ec0060be593c001808049df00059480020800925010f90801c0803109018e88801805d2b8001e080064100df7480840807211002d8480080805c2900067482223e72b0017e1c0b2402ba070d60002e0806a0701b11480060805c0f0036d881580801b59026e88800a2af534014417c82c0032086a58000c15fb30008e02c214002003d8340010082874700012c80c0080013d0126fc807e095d480066039e04002c05de1400041669d40020025c4c003c3160dc006c0800b234def6c801e08006070070408052082a2890004ec800c0807a9f000624806208001a5237bc0802a080177b000a248120080119b00222482ec0801e71002f64802a0800a9f005280801208151db000cb4801e0e81a000cc01ada800980804c2d01034880c404e1b0024c045ac800cc08040b10021608026,
  0x34004003c0ccc6400247bd3ac0072101a200072087e79f00011c8034071f4c000e42d65800100800083058b78808016ab88046c08002c50e0700806c080298300c13882b871acd8002a08122ab000bf480e008106c700013c8088215e4400d404750c00a21c8fc80004084d7d7000120800c02adc800200801d99004378800c2221700024080217d0010b8801808066d100086880240345d0000a0800053080067f036ccd001412299c00fc5a2e84002a0803a1f00251880040800edb0065a0803e04e3a4001208005ad10c6c0801608002f901217480120800be907395080920805e9f00671c804e0800503632d70801c1901b8000c08018e50073e0806208010c100193c803c080010f034b348264b950f40246085bad500013083a219ceac0012068728004e0801981001c34805808030d7003e0480060800e870013508008080010d401480805208006bb0716f48074,
  0x82ecbd00012c8002055df000c63096ac00041588ec0038084105d0003348034080065b049e3c800c0c2d0c000e0814f8f0004908028080307905274080900802737002220801222f704002c4f11940018080238f039254800c08adf4002a021358004803f568001008001150129a8800c080075503d74080b0451ea000ca080199304590c808008027c50e445482c80b08ec04e2089c2d1000028804608006f104455c803208001a305a93880180d82f8001062f2c80014084df00034ba8028009ed05674003a0b5a2800240802c0f0042f080300937413000030802a0800097104bec805413689c0006555cd8002c1af83000061a425c00b205e080000c020ef8009e08042d301d9148010093dc7500002480609d40c400149b38ac000408006d3015444800c792e1c0002080001d0800029c89f01000604c76c0078,
  0x80dd350001108004082e3450005e8807e08020a1004bcc800604ce60006e3477ac00947bde6c009e0800f4d001720801204c94c0078419ecc007e064df00022080024b00f17480b60800751033fe080349d7b380024080184d01c3b0802c6d92580094029c70065c08002d70814d8800408000f10f50708098061dc00060080003b0534808058399210002c0948880028080003d08000d3074da9008c075a90001e0802f05003ecc8016080191b12b478801e27a74c001e72bf10007e0e3bd40036080097702440880540800251160b60802485ed080008065de80064901e00000808003fb005870803c0801b2303ca28804808009eb384ff8802a10b60400461664e8008c3fbb3000d0080067f9256b0801a0d229c0010080037100579c809c080f0c500012c85b408005ad02eaa480760800a6f00dcb080c817fea0000408003fd049d288012,
  0x803e4104e3308008356cc0004c08004071dabb8801408054e901b50080340801ce1036c188062080279b0081d4808471fd0400ac0621b4018c084905b00024c819a0800cb5001a3880d818b1c8003008004b10055b8803a9c87cc001408005c9027ed48016080025f27b43080801dc090005808001990092a080200924a00046080f0d30053ac80b60802f6f025fe88060057ef8008216d1e4006e11c8d800a60da10c01ac086e6c00700800e59001a4c803633382800b008001b101e308814412a2100006088166100005c803608020470b0ee880220802e030799d4804e8187d80014080051572475080761290240018c0b6f4011a08001b719eea0807e080002905bfa4832c082dac90001dc813808003cb03bcd48076080060d07065080240803a7900538880560482cc00880800f0700911480e00836aff00011c806c080605300dedc802a03248000e20802ea50332ac8026,
  0x80116907907480240f45e400240800b0302c3ac80960800fd1004cc8801809f3ff900001880140804613015f20802a16f4cc035408003f1006a34804c03df740020080112d00521c800aae59e8000c0510600050080059f009140802e23eb24009608018b9018e58815e878144001808006790028fc80a00465e4006608021c71365c080a4080008b080016f29253900d6080d43b00033c815608000c5057f60803c0c9678009e86e7d4002469f6dc01d80a54ec02a23a8730003a021c6c01101b7a2c00a8080306700a594808801a5bc0002080055d0050c8802808652cd000258800c036e10006206994c00040803dcf03902480188b9dac00021b8ff00018085bc310001a0801eaf8cc40144081097f0005a481e40801e4d101a2482b80800ec309666c80240801b55014a6c8042171df80062086b04500013c801809162400120801349000dc080b8,
  0x80004f257c08811a043ab4000608034570004d8804e0800a6f001da480520805a85012e5880b408001af08005e70181510050914bf000aeaa9d4c004e080317f080f388058080794b000258824c082feb5000990803e08008db01016c806c080045500c11c803c0806dc100cbb480b408118ed0035b480ae080066511e0a08046080092b002fc480dec16bd80038a43a58000a08018c1000b7c805402321400600800b932764748002080a82b0073b8807008444d1000498808c0891387000070800673cf6c00ae56615800ae0bd432900000482b80ab7e4001c080082900a704802a0800277049bf0809e080060d0050a481680800f0700158c810e0800989026b78801008db035000018803c333390003c08001d30800577009b890014259f3000ac100006b5fa528805a1b3ec4000c01992c0030334adc009604cc2000f8057c70006488cf68001a0803eff000544807e100011905903882ee5cc27c0034,
  0x7fbe4001e0802a650161d0801e29171400140810097000f7480ae080058f0029f08036080074b008e4c80120800fbb002e40800a04e71400481e15e40024022b9c00660800119038ce8808c13c810021abb98e40146080044940c03082e008011d7014cd0815e0801ca505a35c8018081cf9f0004b4801c06e5a4003e08d830003008156d70007f0801608005271dd96c808c39651400300a50d4001c08007db86595c80307d7084000c080341b063f24801808087dd0080c48078096ddc100000c817608020ed000d30801008021af00aa70800e0811de500172480180ede24002ad8533000540802b130006c8800a0802195001d7c807e0274c800cc0b4480027c1f4cb8013e080a0bd00e0dc80309281dc00201a6b940060080018d0242ec80ea080a5c100371880120ad87c004608012730010688018088f761000048801e082459b000f2480060d6470005c,
  0x8021b5095a68805408137d50006b08028029c4000a8080035f02a210807a082b469000b8c80ee70b6600030080050b0033c080500801e1300e62080ea02036c0058081c98d0001a4838c047fec00040647c4008a4033c800d40811cb9000740810e098344010202bde0003a0433ec00203fea1c0040082887d00011480140d27cc0046082b67f00046880181ea6c800600c74880012080166d01a91c80120800a85702600806c091262b00004880a208003a900f3fc800808e68f1000034800a776ac00042080db3b0013a48030509d84000c080fe7500342c801a27d03000840800dab07ccd88096080e455000b0c808a08047990034a8814408031ff0055c084fe080f067001c3c80640802ee70068f48008080006b03b7048004080074f0042848024048a44003e0801997008320802a663c5c01ae04eab0006c1396c8002a100004909e79c802c0814c750004648010,
  0x4873800300800ae507b798801e90500400c8611ca400100a5e04001408c8c4001c088c3d70000848014269d5c000a0802bfd006d808026bda6dc00520808c890003f0869c080030527f828811c0802849005c6080100822091000300803208035bf00041c806a0800c2f199c68803e16ea640024080100f0011848022081087d001140807e081f74100150c80020517c0000cda9098006a080545502dedc80500803a0300214c80d2174cd000660807f1500b20c81260800199010d18801c08193ff000240806008209cf00018080240800581080a18801a0810b7d0003ac80901b18ac03160777d8002402be3000d2956b2c02ba115d980108079408001c0800761072e70801e08211070000b4802ad99f8000122a77f400020801a1100317880100808ce90003d8807a03bc2c0012080078b65bfa0802208000f111eb0c80080a07931000014806605c0000024,
  0x2e720005e04e1bc0032072640000a04b17400080304f4002e0829f570000c0801e298c74000e0803fe9016b888042084e5830002d48040081573d00080480b00803d9d0016cc8084751804036a08056e70171188026176e1c004608002f923c5b084680800d8771430080b40800097026d18800c03fd80001a0ad2cc003608003f1003820801008005cb029ac08038513bb00030449e3000b208000830263048026021440000c080018d080024b01dd0900180803480028088f08000e20b72400a00a9cbc00ce226f70004c080599f0053e8803204b42400e808002830175bc82d809f4fc001208004450389b0800ccd8d1800480a4b580238080d06f000ca8802008278b9000bd880a614e02c001a66ace8003c0800511013dc080100804025002b2080300800a7f0912c0807a08005bf4d17dc80901f8e440012089e8800d0,
  0xb4308010c27b7600006071ab4004808005cb047c34805054e7dc000c080017b080038f01b335001c080285d0032dc803cd20744001eaf42e0017608016e50bfd1482e21d113000e8961da0008a70cd340008080014b00cd6480543afb5c0058080002f0bd9b4800c0851dc000e08000a73813b0807e031d7400a6035c2800660802e3f0013a4800c08256b50002f4801e088636b0001388012080043f2f559c804430fe6c001c08009072568b480de0823b73000078801e0ff30c002a0801b5500a72880080800c730f9358801c08003df01e09080200c8c30003408003fb003eb880380a83de1000008805a2b204c0160080035900899483c22162800016080011b01e06c804e080ee1900019880a804c06800f0094ea8004e0800cb904c83c816469f83c00b4036c1c00b25709a80044080072705e6f0801e0b8cf400340998340026,
  0x1bee8402e6080108706bd78810e08002330d2474800801feec000a080bcf30001f8804a06707c005208002a508004a9007d110038020f80011219b51c026c128c14006008008f501606c80160c7cf800328663cc00a606769800020804531041a8c801e31f26800360800737524444803a080080f012af88020081f9d30000f880400803325000b288050080041b043bc88046080109304982480180800251048f0c806c08122750007bc80621728d0003c5c2f5801120376ec020408005db00405c803e080385300e47081180a62c0014401da480042080fe09003ad4813e08006bb01b67881ee0800f3101858480fc08039fb004dd4808a080561700b210801208009850e9b9c803603fec00010060ae0004808000c5080028d0123f100200800cb92fdc508004080204d02fdd88054080021d2323e080140830db50000e880300e5da8008e0800f6b001b3c801404813c00d84d13c402d6,
  0x801297052ce0805c04da38001e082b17b000b9c80601b7f24001c080044f039b1c808608016d3061c588094080002f3bc40080aa8471b4000a0805c330036d880ae08474fd00017480725f21b8001e61cc1400cc0801af3000ad485300cc40c0036320dc8006ab4c33c00080c8c2c0036058a18004c08ec41300003080420800a4901aa84807808430150000e4804a2a3bc800103acf6800623a2e8c002a7ec4f001cc0707b8007408015cd1d6b90800a08000df02a3b4800e098ebf3000020800402c2c800180e9f5800120db2040044080132d0015948036138c70001e080376102aa2480303f9e2c001808003470800445004505002e01beb8008c080037101ccf0800cc3eab8003a08005931f359c806208001fd01b100805408002e7055ec8802431b3b0001003957000540802ec100e1188060019ff800900865579000048819a,
  0x802335000b58808c0a634bf00001080a823f02000240800e3b5a4838800c08005950032008016025764003002ae7c00b60bead802a40803401000fc0818c080139d1d7be880ea8008bc001855911c002404413c002c1a58ac002e080059302b218801414f080002a10000137fde9c803c0707ec005a4e7f00002a08052270002fc80482a5fec0096331ed00042278c9c000c08092a10065ec809406ee74000c145df400aa080017f1040c08052af833c0056034df00046080119b00936c805c08039dd00081480ca91c1280140080220311ff9880060800dff59b6cc8096ac9ea000764ddd2c0084080003508003df1132bd02420801cc9003f3882520802443051dac81ae08000c5015fa8801e081193f00026480446be25c007c08023c9060d14801208024fb0009a880260821ad500008c800a6a55b80068d9457800043d49700018,
  0x800529012258800e080138b11d5cc800a08001a300943880020800b93001e14802a08004b1200ff0803c12dd78005a2e97ec002e0e5cf8001ad14e8c001209a05ab000010800a08145ed000b348080080684b01237c811a08e928002a2a74bc002803840c001208999130000608032080b9a700185c80640801073122d24807e08000470800653047bc9044691695400640d797c00240814a950003b480020805c0b00cc888082080084100236480b487882c00b60801069003080802e0a2fe4f00000c8230083928900007c800cc9bfbc002a0217d80064081790500105080ba9880d40126457830000206f8bc002409c34c0028a0062c00865b8248005408000b501648080900790a0013e083464008208000f102b3e0800e0b54d4000a08000e508002c500ff9100c6080055d6017dc8002080e951004a2080c4080031d090df8805c276e20007608001b10bd8948216,
  0x19d420000608010a5004e5c800a02ee0000440800f4300ec9880360bf805d000004806aafbac800501e0e7800700804e9b010ba8821e08002e700ea5c81b403c90c00363ce7a8002a6bca84005031dcbc00120802d07006fb080480801b6b000b00801c948498005a08008335dee1480c8250e34004c06a584003e5764d0008e248e74005041bb4c00960512f80046080340f0029dc80500800a1301a47c80ba221198003c080445900049080ca0ede04002a8e28b8005024a168003a1adbdc0020080386f03b20c80840e64a4012a4845a800f0080038b080049d013009009c0802197000840801a080bf89000734800ac74ce800540800035050970803c080051bb122f881dc01a6e0048c9ccf3800164babcc00360801273001830804235415c003208006652a8ed8801e0800713164fcc803a2f50c80060,
  0x8000c706243080c0552270003e20565404540800a6700216c806611bbc0009e02887c00121140e0006408259ff0008e8806204bde400280bdffc0032080ebb70043a0804808198eb00023080360801c7300406480be0e446800a8089ad4b0000d8821208004452132b48016a2b538001479ae600018044e10001e1213b4000c02d5b4006401dc04008a08000e301260080201034c00072081300f00088c80361b2ff0041204fbb40012080c013007ab8806e0d62ac000608003d108f3c080f60801bd90029cc80640800119080029303e0950044080050309cddc802e0800d87178cc880540803095002100802403b5f800120800d3f033f2480a808063b300b2d4806810a56c000a0822291000360801804b810005a5e2f3c007e08009890037808042080033b453bac806808049e70032fc809408004c7002e44809c08019cf001044800e0801b4f0f49108048,
  0x1bf9c00bc06cd84005808082f1002094804a01bc2000a0080051b0143a083744dbe88000a080080f1747d4803808009a900b6ec801008000f116551c800c3245ac003235cd08001006f348002a5b8aec0032185600000a080066599a6ec8018c578c40032043018009a0800eed035ff4802001f0540030080e9a1000bfc805e0800be100aa58800c9f09300116080b6db007c04804e08010e7006838803c08024dd0153108028021de0001e08003e502e734800e08025070032f8842a0a3b240018ab789c00320800da3678320802e33516c0014080128f08078c801e080351d026a208048080a5c5001b1080280821d490000c08044080259f015ec880b40800509080055d003f71015c0800d8501cd4880104fd448026008006d3002b58800a0801f9d00aa9480420b3760006808194f50000d08048179840001c08002f908004fd00d0f900200884e0300008880040800029080023b42ffc10048,
  0x9fbbd8001e08027b9021a3c802a031b28007202ac14034235f71001129c28bc001a157a78000aaf9ecc003604a68800960800df30010448030080023b1e300c801421b3e4003405fcac000c4cdc3400bc0800823009b4481020801e49001dd88190080008b08003470988c9001e08086870005dc802008000e5080013d01409d00642958cc004ea93ff80026080091d03c224808208009a90019688006080c119005a84801e080fb2f0018f08042286be4000e080d01f004c30801e0c6364007208dee8300007080340b1eb800a408008ad0021a080901d0b4001e474d4c800e607f49c00f625934000dc49ccc8006e08004ffbdc05c84aa08034af017eb8800a080018d7e7554801208003719ea2a0800e080134900133c800a076230003206ad44002e6e28f0000e05149c000404e12c001e35457000740a3361b0000088046,
  0x80138b01810080580536700054077c88007a0cc554001e080292300e51880040800209128c10801a080066501fe2c800608df18700005080660801c8d02102c805ad46d1000ca3094d4001a02799800666e18bc006c08001d3008c1480160f5c280026772d9c0048059cb4006608012230024b080be0888fc01220801e3d002ab0850808000c71ee3a08030080ba250003c08012080020b124b6c802a0552a800301faf28005404e2400014087c6f10000988030137338003a16a3c4003e0814c8d0005c8800a080010f04f77c804417e63c002e08003fd006b10801a0801fa5028c6c80c66d06900010080006d0800119261db10026080bce1007ec4804ca6d424000c083d45300021c806208023950a259082ac12af880046d2b7b4012e09456d5000010806a08004e1096564803e0408e0001637c17c002408000c504491c800e84c1100054,
  0x13a7a4012408001b1080059f00ce6500140800853030164802808039fb0029c480b655e43001e6080005908002e303828502a608000ef01b3e880464f794c0078080055101f26c801e080003d048900802408a1e7f00004880140801d2300c3708040080ae8b00423080200806c05000230804809b84000be080edf5001a4c8066080556701dfb880260dc8940016027180003608035d500096c8050080017b01a5648004609da4000c0800685007674801204053000560806b0500046480faa5795000680336400034080800f0047e880320800dff003d9480283d559400aa01d81000580800251008ee08030081f8490012c080480808f69005a308024080988011c1892b0001604aa84002608148ff0008f8803c0802a5500574081240801c091b4128851008000df08001991772590014b5adb0008e3ddbbc002a08001b7150240809c08492df0000788020080021d007b0880160800bcb0020f4803610eb700098,
  0x16dd04000408005091983e4804e1800005080003b66a4410014822328003c1d2720001208a79710000c48298080080f4ac10c80de080010757039080b0080c0b5008c5080d008018490953108024081f3a9000138801408040f9016d20836008032630011e08054021b08001c080b01500258080da081136b003fc4810808b5bc00a2080035b007018802807a748003008016150020b8809203c98c001034a22c001e0801d09006cd88030080017b080031304e1f90056082b84700016c805e06be80009ecbbf4c00280cee8c0048080072700d1048006a6db68010a03e5540076080a56d00cdf880d80800137076848805006d3280046080005908000830644dd01080fb94c0002080059302667880180802ce9004d1880640802983013b30802c3405b8000a080015108006a101065d007e86be4800660800427007b0c800cb6cab4000208017d50134e080720e4434000c02cbdc005208010a30022808242,
  0x80024102decc801808cb4d900001c80100861991000084805c49eb5c0022024c30001a43b0d4006c03838c008408002d7028b04801e080099b115580800c08079730001e8801c080012508001af0d02f1002c8cc9d8003a080205101fd3480080802abb001e14808e08bb48000c08006650103e08042080089b01d2a48018080142f0020c480122f84580002080cabb00202480060802a8900386880361fc2ac014a1e0a88004205f92400580800fa133c1a4807a0800cb5005ff0838808021d70eaf0082b8080004f08003050f96f1002008436db000070807e1d99d4003c0db0f400229dbd98006232d0d40012080d03d000cb0802e089954500002480140492f40030405f2c003c0800dd501130c80240832653000364800a080a6cf00d3088020080169709f9e88048081bddf000088803c238a90001c08033ad0149888030ab1908009c085a6df0002a080600e6fa0004414bda8005a,
  0xa62cc00042080085318bd3c801808072d701956c801808003d1c68c64803838cf8c007e0800f5b00bff0802e0b9d84003608006d9abb29880180f2b08001e0970f47000024800c0800053285474800c0aad65500000c806008011a503240c805065f404000aab6018002428a2b000140800101086d9880040802ce30954608018086c8bf000030800808001f708d9a08022bd942c0044080826f00055c8052042d5003e60808f1d0002cc82d619443800c014ed0800406f1218008a08052190370a480aa282230005a082cf0900007c802e080183b00e700802a0800a2100ac44805a080189b002e68803008000a708000c50617b900209f2798001803a6780022080035547d57c8072080009d058e00800c08002f983203880540801ca50456c0803216aedc001005db34001a0fc1e80094020e20001a0b5f8401ea2ae088027c08016330fa6e083f06253800032,
  0xb99f801b008016a90a6f1880b80804417030708804208010f30183e48020091a59500001c800a0495000026060be400183c73ac00040843ed9000204800e329fe0001c08003d1099138803c08004fd004bf08002080d50b0007b480240af36c006608013c32852a88004080e8790003f0817023a7f0044a14c13402f8080015b080092f00d05d002a08001e7080042d00d2a9001e8da4ac002a080046307ad18801e913a1c00ae080cc1d00033080aad8887c000608001b1080026b030131000608049df00049c80540430ac00120c40a8000a08013f3001b84802a032bb000326a6ec4006a08005150173b88012080037105220c800208008270142d080363aa8fc00d008003f501230c8002080010f044920802806b61000300931b0011608166c1001d74848c03373c01f2080050b00dee8803a08131ed000294801866189c0014083fa3f0001e4800a049608004a5446cc000a,
  0x8006fb09df14809c021b4c004a173330006a080013d01ea14805a10de980468080274d00121884320801e1306da7c801a081f8000160800a3918e46c80200815163001d8c803403ea54000e0810181001c1080a20800d030110e480540685640018081e0cb00013c80100801a9300399c804e0800c5f00fd08803e08005db0050248006080014b02a7108018081036d00070080602cca40003a08a33c000629de40005059d4a0003a08001b1023a6c815e0805ced00101080ca080402504fb5480801c6ab40010080c9df000ad4803e7385c0003608002bd0b3a14800a080001dd002c0808c02d8380010080f95f000e88804e0df20c000e9723d0002e238554002a36b46000a808000a3026a308020084776d0000508070080027703abf0802a0802ce900c0fc80420803eb90058988080080082302a518801602f7240090089964008a0800035269ad880c8428e580060,
  0x4eee80344080026b044ba081b006d6000118176790001808e3623000060807208023e300096c803c063294001a0800eed132fd0803016433000240801faf0092c8801008029e30006d88132081b98f0001a480501ab5bc007006f5dc00080800a3136211c800a1f11c0000e080050303044c807208016251c6f4080420a9c240004a50aa4006e080082100fd18800a8027c4009c08005a70a8edc80061b6480003e0803901001a9c814808143c30010a48008080022318e6148504080103928633c80b4020b6c02e208004c10a3610800a080616f014c1c800208009ad037b98800613817c00249645dc00040803e6302aaa4802005e3e40004048eac00240801c27000c6c804408009d9001d5c800a080b053004ef08024081165f000138801202106c001e1617d8000c861e70001e080259701b99c805a08007cd0026a080060802b7b07236c80ae8bf338001e,
  0x16da30001a02c42c0046027450000e0873ee900010c807c1ca7540038080755f003664806008010f30023fc803a08107cb00019880263d3fc4005408cbdc5000034803c05de8c005e66ab30010808014e7001ec082d2c85c340018045a6c000c1025fc002a0821b81000200801604695c005a128160002c08001fd009fe880221155cc0032080063d0048a0806c082ba77000668819ebf77c400d822bb2c019e0590e00010080004308000590b6d0100120803aeb0063fc8074080093500334c8004099e24d00000c80140809ba7009df4801009483c001a082ec5b0007d0809a1f36ec0012080091d11ab88800ca29c0000720518f4000608020a101677080ce72cb440058710874003c33a80c004a0802363001ca88048080305500a6a8809008da675000058807002f32800901cf3380032080dde70004e480a0080025105331c813e,
  0x80e6f3000708800cd734c000321da3ec0012080028d0755f881ae0805ba300029480a4080033701d4dc81480800409004104800203d78000308a196000a20ed6440012081a7f5000388800c08002bd03116080600800259c21fa0800a080036d1e6b1c80500801a2d01f0f4804008000b3037ecc802c085345b00005c817e088b48d00007880e00850780130042c780098246c3800460832b030001a4800e08319a50006208018d4ae50000a23b1ac004a080090500320880fc9cb890000a0800815011a5480ba05f0280134080031326026080060aa29c00be07435800ba080003b05742c8054080121f07ead481b2080006d7749b8807e0800b51002fcc81080464540004080247d038304808c242fb4002a081ef0d00099880460f4d6400183a086c001e08000bf01e06080ae0aadf9f00000c806e080a543000598800c0925c9f00001080240803541049408847e080ba2b000744804e,
  0x88554000808004c71b9b8c82d004951400820df8a800420804717002f4c808a0801cb700c7808056087d4710000a4803c99e3a4014202cf8800503b9bd8000c080181d005f608028157d100008080285b0d4440800a0815c230005dc803c141324003604add801169fb2dc0300034e040018190d54001e1e88f00010696f9000180c1620001e08080db0054cc803039da4c0044084606f00006480ac08020e301f1ac801a95b9f0023e02954402be080577d000df8803008000bf832b48802a76be94000606ff18000e089209300011c80880800dab00675c803cb0f964002c086556f00002c8024080028123e2f480520801f4900531081460a223c014e080276b000dc8812c1432b000080800977002300802a0b6674000c083da1b000254802e080f4a30006188044027670001e44abcc000c0802327003b9c8082,
  0x8004cd03a5e88046101094000e6f1ed0001c080134303eb0880062ea55c006e14dd30000a0800565030abc80421285080024021ed000121669ec00061ca9a0001a06faf400ea081a809000268803a19ab8c0038080112d001ad480100800a9300327c8036699d6800900800727003a3880b6082b7650000bc80041057a400560807f1900cbf8803c08001fd116650802408000df130cb8800a04b03c006808093c70043f48004080006b080024129b61500480800a618830748008080292301c9348060080e0050041248082080121d231378805408004193b1e70806808001010156e08192689fe400ea0800f673144c8806610834400581bdeb400548e0ee4000608af45d0000188072032acc019a2352a0011437e898010802f10801c28e603c0034080a3730034a4804e0836107000060801e0803707009864800608bcdbf000018805416c1100012,
  0x801ec701e42c8042082090f000108801a08067ab0002bc8018080247f007d24803c08028db02aefc802e080fde50001e08086080064d15115480a60801a350047b880c00802195004428800c080016f051150801408000f1080055702e4a900b2044394005a0939261000030807451509800fa0811ce9000a2c852808a9e1f0000248038080963100cff4801062954400088d1c7c002808005bf07338c800208000ad1d51508096080a9eb0001cc801254fdc0005e15ce7c0012080076d009060800e1b96ac007c080238f09138c805608726710000e08096080723b0004fc800604fb28000408007bb083a6080261e7b1c0058100022d010cd4808608016750020988204080005314d070805235628c00300801feb016314808c082e2df0000dc8004215dfc00302f85cc0146271940055e0e96fc0034080098f00b814803608004270054f08006094c7400060803fad009fd8800e0801a870019fc803a085ce190001c88008,
  0x80009d2bd0d080480800b1b06b700804aa5c0ac004208007cd0eb88880060304e40054080e90f00010c801009773400020814aef0003508060ab8f50002208033a3000bac801a0800151214258800a080a7e30002f4801e0be7b8006e2392ac000a023388001e6e7edc000c2104bc000208004a916ba40806625a27c01b408000bf09b67c80cc0826fb900018c80c602caa8026c083898f00029083b20800bcb01a2ec8036069e40003839d7f00010c07ef000140803f0b0039e8801e448c2400286c6b940044312cec0024080586f0004cc801e080686900f790800c78db88001e080035f00c9f4802801a3c4000e0800ac1001690800a284dfc0008b18fec002a05f788015a29519400840801a510011ac814c02cce4005808000b314a5ac80660800aa980b9f880a401c4e0003c09fbf8000c0800c830c39b0803a,
  0x8002ef12edc08002080010f080044900ef550042080422904ad0880224d43cc000608025f70018d88050068d5800120804ab10007b480064776c8007813bad80022047b14006e080028108002b30079d9003c0828fcf0006d0800c0dad68001c080084100aec080364c6344001405490400060372a0002a0812253001aa4808e0815e21001e3080480730e0009c2083980302080535d01bcec800a04e57001d0039c50023ad688d400b40800de500d6e4803a023a600030080f8e7000780806c42c01800144f6180002808002d7080049300639100180800af300e700805a083724004e0ea330000205092c002a0800c6d001f58806a0806d61016fbc8080027b44002808002f51fbc8480060319c800080801bd1001c18802a8163dc0006080a8a9003e0880ee08000d3221754816849d81406ec08251dd00026c800c02bcf4000abc76d8003c,
  0x803c3504111880c042c70800560802b6900c4c48006084d2810001a08022080018d0490a4801a080096b0046d8807202ae6c00463fd728003608002651f103480083b0c5400221021f8008c08000830258e080541a05d8002408098050010d08220027c3000ba0a4f68b00000c828402357c038a129e60005870c5900008080ee4f000460800477e008004e109ac400300800abd01020c80442462e400102cbeb40026080478301c0a88006080b5d500058480460853c210001b08066080001d48231c8008042994000a08000251c10a080480800cc700663080660803b5f000b4c80144d76bc000c0821aff00014c8058a368fc00480807f130013d4804e489618001208000830800665036dbd000c020eec005608002390800463006c81004c263e0801e602a9540212085e4ab000118808e080a6bb006ce48462adc5f8001408131c50025f0804603330c0012,
  0x29bfc0004080094900d59c80f20902e00096080004703b18c82521778f0023ac872bc002408093950039bc8016304758004e0cf60c00980806ddb00020c804c575b140020080015144ee7c80b2068ca00074081c7fb00015881b632e004007eb6f63000a20800fa3088bbc803a0801885000918800e044774008a24c278002214b1dc001208000f1024c00800c0801369016ab88006080001708005f30d26cd000c09aa24700000c802a01adf0005008001af03385080401c90b00054080028108002f5026539000c080030101b6308018084cb830002a0801e070bcc000e021b4800a20800101080025904f8d5001806d7b4006a080003b112a4080180624f001e201aa7c00be080018502dff083c80203c0020e7387ec0006081039f000708804e6478ec00509256fc0054081188d0003bc800a08012b900a7a0803803e09000a2080677900026c800a,
  0x2f6770002e8090f4001a08083ed000b60805e0801e4900b67c80200800e95615544803a0800eed4ad4b080602c25f0001a0844d8900017c80300800ce500401c80420801ecb014008803008000472249d882d008076550009b8802808000c5080017b018889009e080006b533324801c08008530226ec802a080028103ffc0803c0850bc9000258801408011d704e020826a7f3ea4010008003a13714e4803608022b70007e080028eb85400f012bb3c00725062d80042080058f02d424803a0801d0900192080fe08017332bec648148080428302a51c802c0800e350063a4801c080ab19004dc48020083130100083c800a0801d1b06dd708074082542f000c58803408002a53ed360809c0800b8d00cf78801a0fa25c013e08345e30001e8811806a548004e169be400ea92131800ea7b7a7c0014080132715389c80280a4e740006080016700af80807e114054003c4dea04004e9c3450005616d78c003c,
  0x1fa84008a080563300575880046a953000120800b5704f404801a08004070136b8800601bd3400220800565206298803608036e90034d4802a887f58001808002a508002bd02e8a9009c080018d058aa0801208092150023048002083f55d000098804205f53c00720d9f9000540c77f80034098d00002c218b7800b208005296bac0c8012080000b5d0de0801208001b10f51e4801e08017d504134080d2080161300501c83360800fef0e4b10802c0bc0a80042082410f00008c8004080b31d001e0c802c0801f7b000a8480d2032fb00124080c8950007f8819e08ab11f00009c81da08782e10000d880141b45d0002a01e2bc00fa08001fd070ff88002245c14001e51f988000c07a59000180802629027d60803c5945a8003608008a5045b848058080572300198c801e0800115030b10804401e368001605940c001408000bf01c3f4800a02346000201f67200078,
  0x4f9c3800aa13d32400280805afb00a16480265d36580036618cf4003a04ea08001a080033706abec808208000590c9300804a080023b080040700a965007608001c901428080d402732800fa08042c5032b44801a080398b00d2b080340821e890007f88030080006b055188800608001e7029a84802c27f8d400240839a790000c48100080132d334974803e08a2c000480863b9f0000b08058080002f080008bcce581408a080010f08003f500d3a500120602b8002c08ecc23000010802a080a2f70001e480b22d3a68042224ff0400727e4a300010080035b095b5080020f4594000c0d43fc004208055f3016850806c5007c8007008000670c59b8800c080028701098081dc6a6f28000601e0a40006019af000fa080001d1a3e5c80180801db3002cac801e12879000b4083c8b70003a8802603eaec008833cc6c0020080cac900079480ca0801ca5002a4881e8025b9803ae,
  0x83d7ef0001988014080035f01cab0803c0198f8003624aa8c00300805c8700bf548096080004708000bf0e1141000a0874bdb00003c808608090250002208010080001fdb6000804e7d028c002456a594003c0807baf0003e4806008002d7005ab4804a15e8300108080035904f34080720800ed50038e480528181d8006e089ffc02ee080444b000d00816c08002870a38a8812e0809ab700a6048084028c04002e083391f0000a8801a596df4001e1800080076634c5c0098085e6ab00023c804c0802d43038acc8072097aa0001e0afbb4000e79f588003c15c31000700953d000080800065080022d0a04e10070080002f0fd5c080442a8588003c0ddec00156080074f005bcc8070084522d00014480a2080201103bcd0801e025be4019e0816a33000c4880fc259680000808009891b24b08022080674500543c80502f84a4003002326c036a0536b800a8,
  0x327f400100800d3d14d624800208000650619a0801c0805381003a9880b60496dc0076627e10013a82630c00280801d3f128e44800e0b6f50027c2e90b801e608003d70172dc8082082bd7d000168803e01d7ec001208001390e15788016080b11f003bf4804e080561701fa40801e08001332f8014801885d40c00380215d4004e01feb800242ec0000042080002b09784c808e08055b1000360800c08003138a5e68801808132970013f8800208013df001cac8016080163d007518802a080fdeb00465c8134080033701b50c81180806929003ec4812007cca4003c0801fff13db5c82fa0d4730039010a7f0004abbf73c001e08002bd360520805209afec00020800e356d30d8802a080087100221c8024080016105d3f48036bf7a3000540b2a18001e0801093001fac801613e2a0001208292c300057c801402c1bc00520801a2d12ca50804808050030091e08024,
  0xa003d50000148022080582d026748804e080d7a7001df4805c539af4004e08000e9080024101a2890024030aa0004c08e4a4f000018802408002e3006180801206d13400020804723008cc88004080025f9da910802c08000e50800269056219005202aabc002a08002bd060000815c08268ff000348808a66888c00b6080010d066968805408ad64d00002081906ebb0000ae0804e170003cc80b40e2df4038a080010f0139f880a40817eb50003a0800c2a53c80082080085d7d364c800c46c20c00081e8c1400180805cc30080a4804e080015d016570801006c3f0001a08011ef113434802e03b6a0003218d9f40012b6040800a60803a630026648068869984000408000ef05bd6480a801db1401d6080048b009cb881da080a0b5000314806c0800b29001e5c813205bf78000401998002c6080022d0534648076082223d000168801e31d54400480b91e4002a01a7d80032,
  0xc6887400180826ff90000fc801a050a280048080486b00065880340800e9b4177e0803008002f527eb80806e1c79140082117ae000f6080023b00933c809c08000e5159e7c805009585c300002c822608011d708dab080440800aed001ef880761b876c00800800c4118a7e480180803be1005264802e08083b100cb10803608007e1030c5480ce0806fd7000ff88036590a44030a227fb8000c080958f000b70801e08010a30c930c8026080078b001ec880900840cff0004588054080099b0e6360803c272df800060ba064000408068bd0002dc800e035528003408022030008d08036080917b001b3c80180801e170153fc80081fd86c005a02c830004e08026c30057ac801e66b998000419e5d0005a019b3c00246dbe1c002c3253dc012cdb3334019002145c004e08001f71416a885665274dc0042d29658002408033f1003ef0804011e350007a,
  0x806403000a1480305aff0c001e6ec118004a1a92ac00b2da9b20002c0ead78005808002092183b880060d9e240018080159702fdfc802602c650004e025534001608016e5001ba8814a3ea9cc000c69a7c4002a080147500136880320801633003f2c805e080089f0297788068087d4f500009881a2080062b10db1482f00e2e44003a080154300b400811cb6dbf8023a08021fb0e6a44812a08000c7014d00803c01fa580042074e2c0006085ff770002288038081066d0004d88012080017b009fd4802e0d13b8001808f8c80002136064000c080139f0bb804801e082122f00008080640800443004cf88008081093d004da880229b0e2c00ea1df5500002080009d08003130ac775008ac18818002e080017f11cafc8018085d82f00009c8050081328f000a94848c08728c900013480060e56a8000a0801933002d5480380801223002534813c080ab4d0025448078,
  0x8001010e5d0c800c08018eb02f1348054b095cc003c0805383000544800a042e40000e08f684000a080004f080035b0a21b1001acb950c00462875b00068035f8002340811fc900086882ce4e5afc0026080a111003230838a0801849167adc8088080094d00774c802a02be78003e04239400220802bf90b26688024aae6b00008083297b0005208010080015d0800355018481000c3876d8006e20849c00040805435002ba48042080023b110d00802a085ad5d00008480023cfc98001e08c984001008012df1f3b3c801810a334000e36800000460804ec100c234801a1b2d4000540a2f38001018b2c8016204b45c006e0800b6508fb48816c100005911b8008122083daa700056c83de080017f01060082643529e8000a08cb14001a08000470800151574311001808013910cfa40802e0312cc00260c198800160591b4000e082cc8d000070802e,
  0x84f41d00012c80b40800737002f9480120800301014e98801e0bd534001408015b50024d4800c03373400780981d63000014807608001850316e080b6387944003a08023c502820080480822c8500069082b2081bd0d00012c82f0146c74006c0800c9100134c8016734dd8001e18e5740024080658f00024c80501f2db40078081458b0036dc80540803e81001abc803008ac640064080078b002184800897198c00a007f71c000c5ee53400800692d400700625d4004a080395b005ea880240800d5503976080cac8f10c047a0801069014238806e188c8c000c06c64c00180800cb50015d48006080ae6b00b8888012080080f0058048088081990700009c807208005a70146d082d608058030063e480242b7fdc003c02709c001404d1d4001e034580002219a304001e0805dc1018c00800808000bf02eaf080940800025080033b1236a900020800071080010f1f168d009c,
  0x81056b00011880760801bf7000cb480500801079003284800c216cf400e434b6dc00fa349de8000c021a2000120800a7b0027e48048408fe4008408008cb001dac80740669940028080025909546c80f004bc0c0020a05bcc0028031ca4008a080a0bd000c48808c08002931369308052087a8c018007ade400428cf028010e01fdc402345081ac002609fa683000008800c080008b519bc080420800853025f9480488ba854003a0260e8001428d750004e0b7cac0024149b0401d403e57c029e08090070019f88042088aac000e080268f00828880280bd97800020805399000a6c80540802dc5001ae4801e080078b1f6d308022083f2f90005ac807e0902d9d0000308038080083f130dc0805a027f440058152334004808027b9005b14802608009f54ccb808186080a2d100066480100801307383b2c801e03fd38002a,
  0x75376c00120ba9b8000c01e320001e0bcb4c001e440c7800342a318000e6b784f4006c08007eb0183bc81620800b6f66f2a8803602466400160b29800048082906500063080080fd66000841311c8001008003c70276a8800608a6ead000024803c080368f006ce4800602b728004e0ef004007e080021d03e310822a01ceac026808003cb004a6480f6080871d005280804a0800a49060dac805e080005904b3308006080e00300081c80260914a0f00003880d002f058004808002ab0283c8804209678c00144bbe84009a0804ad50041e8803808002b30b4da88046b4291c002408018d7008c4c8038086e0c007201fbb000820af1ac00440253fc00660800e1d035dc8808889b278006e0803e63000bcc805408017f305efe480cc02a4dc0186080017f24c6a081422827740032080012503a3b880cc08016af0018e08024,
  0x80891b000378801209b53b100000c800608127f70031c880fe082213300059c808aba73b8003a08000710800269026a9d000c08029a70006cc810e080463d03a4d082fc032df801a478c23000d0615bd000300233700008080052708866080403050a0000808006550073f08084da3bd800a8072ad800120821fc1000ac48040081351d000b4c801aa269e001269e4bec003401a01c001a0c2c6800a008525d900007880266e5e1c000c08008710092cc807608003e502ea58800e0589fc00a61491c00036081eeef00015c800c061a64001e0800295103980801a080085d0af21c80dc080096b0e714480ae0800e5734d77883a80c86b8014a0222cc003e63d9e8001201d5c400180fb0e4000a08976c3000090806c61e31800801d5cb80096080007f080008b8bfb15003621280000941a9d18004e0800f47000ec480020801ddb074ed8804e,
  0xb23ed4004c0805bf10048e480b6080618b00110080060765bc002a0807f33000be08012080010115bdbc80780fc2bc005a081772b0006888066ba5f5400165a0ae00042080007106fd44818808013c305d124801e0839f000040801e1701ccf880da08000970800683019f8501380e49dc044a6e42b000660800fb30a679c802208007452e8540800c080037312adb8804e900fe4000c0801b73000b04803e088dba10000b8802439be900010086310009e181b94007008005ab006444801a0215c000a008000c5080014b0915010066100aac006c19295401220800097080011b01a069005208003cb00e4b4803808075a700223c80ca080d24700843085d201e7940084080660100c3f4800c031f3c00961ff280002e025fbc000c08006d3004b24807a08046030038c8805a42dc9c0010080c4870007bc8014080b3090060048064080268300ab54804e0801a050f93d880500a7cb770000088100,
  0x940c44002401971c0014080148d011d648094080144d003dd4801808002ab0134dc8008081d77100094c800a41e8a800480800ae7003c48803208091bd00064c804c08004450a703480240807d8f000cb48024b9e8e4002a3431e8002a02355c008c0806887000364800a6539b8001e080023b0782dc801a089d0ab000028808e08010fd007164802408152b70000cc800c01df4c002a0454c8002a08009a9007f8c801a080042d00d2a0803602abb4000605e1c800221186d4007222a340000613ba5c0024080614b00954c806c08007c902db34802a0805a130003c0803c05449803cc080091d083df08246080050902408480260b610801000800097027e88800e080013d157d7480840804f7502b4ec8094081a5c30014ac80426fe1d8003802ff18004c2e3b000002091bd2d000044804e080926b007c60800c0834f8700086880100805c390286088084080018d198660800e,
  0x6edb400607d1d5c001e0800443007278807808026050006a8802607504c00c00babec008a21020801c80800e75000f58800a080655f017eec800e0800b150f1138804205a704003c08000e900f394802e08012290ebfb08030080018d0903f0809e080006d0279d4810817acbc01da08014b7002cf0839c080ec7b000148806620ac0400220452e8000602a5f4001208000a302abb880081a65a8001c0800257080044f00e7310090026a30003c283038007a08f8f3300001c800a081a7e50017d080ae080008308002e3072865002a2faa80009846c8d0001208001fd3855f480160803f5f004e0080480839bef000150805606f07c003405655c001e08000c7077ee0805aad039400a8cffabc009e08082250013a0804c40e01803ce15f26c01aa08000dfc7523880b2080363b02684480240802e19002e148042060708002c0968367000010801e08016db003c1c8088,
  0x8977b00078080be9f0063c0801808007d3a197f0807408026f500db688030080093502f67880a04dbb48000201aca4003607ff78005a070c1c000c2036a4057a080080f0783a881a40afd1002600800c890037f0801e6a66ac0004709944001808032990087fc800e1d9a4000160801091100d7c801408006650c579480047864d4001a082e151000070801811e48000a20801543001004803408304c70000fc8026219b480004080001f1a2080807e080016f080044f0143350062080013d080065300b441001e08018b30cf89c80d20801ecb000c2080cc08244f100009881ec046a9001c605b34404d019be14001671296800084117e8001608008db0036cc805a0802cad008ec8800608006a303057c805c6b8bf4004008002572aa70480140800f2911938c800a075a680042088aa2100003c800e080141b0026a88030081d351000088801e0800d0300298c8034453a140018,
  0x8004eb0e9ca080c808d1d002ca0801ab1009f1c839c080007f037f348142080015bb4ec408036080ac4f00069c8036081f6330001f8800e080be8d00016c800638eac0000a08112a9001f44801a0800aed009568806009a448001c080010f0f58808024080299b080718800e08016c30e3be4802a071318001c08005e703b430803c08086f5000a6880240825d350001b0801e01b30c0042878070004e08104a1005784802a08012fd00db60802608481db0000f4804c080040701aeec800817443400241269bc00520800ce3002940806e08051df00105483ac080d40f000c6c854e08000895660b08010bb0bf0003820ba200036080020b008f448022080491f00c5708024a0c5d8004a4b88940036082badd000428802e052d7c00242e878c0008080398b001a8c804c0803c17007104802408011d102d90c800e0800f1701d488803475a17000480800b7b0327c080087b3310002808257f50001e08018,
  0x207a4007008005a7108294810a0a83b8022827dc180100080e0f3000a98816208006a100aa4c82100800c11a4eaac80480800af107c4f48012080139f0203a0813408292090005d88052080125f329574809e127558000603d0e4002e0582f0001802e8c000920496c4005403af7c00241a686400660751600010052ec00018333d500002088dc8b00013481fe85e9d000a808128dd0010c085ac27fec80028080008902f898800e08018c7206f6c800a01f878003c080004f51f6f0806008291370005d08006080990d00030c802a10fdd000249da208008c5518d0001604428c004a3eddd00012c926bc003c6a15dc008a08014b100c580807c082bb9b0001f8800607f83c00180800727002994802c0800b5d103bbc80062c2828007808002c500f188806a08006b909dfbc801e0db3a8009e3124540106,
  0x8038b7003780803e1cf0fc01a80800eb900a134803804946c02262f929803200dff48002a08026810beb8c80300803bad008b4c800a0805f1100069080b65368840012080098f480b20801607185c000c0800709012dbc80723fbce80060080038f09a7e880144f2f50004601c92c000e08011ab4a61288034080013d0369c0800e08004450106b4812a080045501e57080e46a7b3801700b94f8028604e7a4003208003cb012b6880300572c80030081df450005c8801e698174005a080597500219880480e057800e408039fb002d5080764152b40020080072708472480042604cc00080cff04005812924c0044bea0d40064080303b0149048020080238f11489c8004263c9400920800295076c0080be080118d193d7c80188c994c00120801ad702f970806208007cf0c8e9c804e0406d00034080413300796880540801999002f408062,
  0x2799b0005e080127315c5f4843e085adb50000a884aa080546d00a47c8014cff5b40010080040f09ed0c803e08beccf0000a0803a08037a300a404801a080099b003038801001f42800120b6c64004a08088030019608030080049d0ebf00805e88e0fc002c01f994001e080768500c970805ad09bbc0006038a50000a8b9c5c00540800049717b3480060298f80078086148001e135e9401820f75080342080052904702480a80a194402a608a11fb000028801c132d20003208148a3000f2c801606c57000020345ec000c08396a300012480d0ae840c0030080001f08001eb1922c5009008011ef00aaac802608002ab018aa88064c93540004e08024d900b3c4803285304000300805b25007be0809a10000296326dc803c2d88bc0060080315d0014ac8014081411f00095c800a0dd358001808003e5930f488020019df800a6080007108001370e0de5013e,
  0xbdecf400180810d9b00051c807808003132af0cc809211e160009a0fda7c00240819f3900011480080475c400a008074dd00705c8008af7b0c004821457400580800af30029f480d29a9f2001ac0ebfd8002e080017b5c223c800e985630004c0fd8a8009e024d3402fe095ac0007205e6bc00980802597004784804006396c001a4408e80024080619300145080160821ecf00048c8026026e58005208002e707da24802a545340028aafdd8c0198b44414013e0811f2d004100804608002234ca61c80780800dd302c04c803e080038b0756b8800a0e4f3c000608001857b601880480800ce506e4d8804a0816b9b0000ac803a8e15b00060080004f977e50801e080040908006070049bd007e054288001408020c5000ad0801c082595d0004c8800208047fb00598c80060801e010d199880c6080b875000bb480040846cdb000114807851a404001a,
  0x8000e93e8e24808c54fd6c00fa335a180314019d6001da08000ad4a7ebc81b6080d38700064080304ac1a00010080172717a9c0809c08001eb219198802074aaa8001608c055f00006c803608003f101c5f0801e072d5c000c08061e100828c803c0800281032f64806608259390006d8804408001fd27119080a80671c0004008302db00024080142f0fc80042081e671000164800402abdc0008080033d08938c801c08001511bdb84802a0d0e300050080085f004150803420c1d8000c080024b0067b081da08001fd8379b4809208227a50007b880f6050dd4037e1e8950002e080005303e0948036080229f005298800632cae40084062394001e0802aeb060b28800608002d7180fb4800e08009432614108006080ff9d0052b4804c0808d5f0002c4804e080013300d650801e0801ea100581480ba08001f30499e08024096f18001808039eb005e088018b4bbc8000c180001316c0e0801e,
  0x81165d0000f0802a08000df0153548578080d4e1004f1c800a083e8bb0000a8801a08c48cb00002c800405bc8c002607d7d00048080006d08001190365c1005209375c0162080011b14a318804208005958c68bc803c041094003c2d3f9c00ce0d1d0800a23d4a74000608002e302d3c880400802ec1000a68801406cdd0000a0803c0d00426c800c08010af028d64802408001b7059a24800c18087c00a8082d989000564808608009250138e8814a03688c040608022e5001188820cc071b0002808033f1003ae080020801ab902f4a4800a080038f11fb9880263a7e0c001e083163100034080520800329080079d00792d000e080f8ff0004008004683bc8000c080f44b0001e08032080099b03113c80347e38ac00660800c8300292880328e88ec00283b505c004e0801d9500136880200803d1b000748804029c1480002080011558cb048066081c50d00024880d261990c00120415a00046,
  0x6d3f802a80728f801a2080101f0dad24806e120308001003c19800320810d3f0000f480180b79dc000408008e15b8234805a30df08001a080116f02a4b4804208000c1080015b09e3c1007e08009490026848160080018507340480f008035170021248014846e84005875b7b40008025ec4000624e6b0001e2685ac003a080004f048d808002080059900dc7c80880800dff28808480c608001a3080026501872100fc07ef1800260b710c005405cf14003c809564019608055e700c630806e080016f023fec80be0800bdd01a988809008450430003a881b8228188006019b278008e3c459c008c080215f00ad8480e4080044f00d6e4806608015d7000aa0809008077b900134080100801aab000960808602b49c005e1e370800a261b69c002aab4d40010208008a50487748044024ac4004c082fce90003cc800e264e00005a1740c4008e,
  0x5ee6c0060080041b009e7c807e08001910824e880c60804d1b000b1c800c080080517f454800e08020e70080d8802e080009d080075701856500140817b5d0000ec804208011050018b0800c7ba448003a0a20e400300800b1504d91c8002080123700b360800401bac800140800c1102525080180800d3d002180807808004fd09c7d080180810811002ba080341993c802a80842fb90000388042053da400161bc4380032326c24006a0507c0008608001a31ac40484420800a970075f0800c0800d8d0658c8800eada224004808007d300247c80820800115080022d00dcc9006608004fd0758ac80da080014b1845988064080008b1eaaa0803c0805eb7000528804a03bc84002203df50002a01ded4000c03be7400060833aff000048800c10000251c3a408032ad866c0036021c7000960803551000644805e07b8e8012203f26c00460801115001638805620e04c0058d5e8440102,
  0x8007eb009bd0809c0edc4800365771c4001e0878ecb000150800e989a7400300803f3b00af3c809408001b101f8fc800e08002ab6e37b080a806aea0013002d90000260c51dc000a080015108004c1027ea100022b049c006023314c000c081bacf0013cc8046725bf8003099946800182ef0080032649904021a08009f50021908198080007f029220832c0806791001718801050dc48006e01f45400c40800419013b248122080d1950001c080120815d310006948006a10350004c45cf48000807e598008408005db4868608082b5aae4001208052e502db58800883a478001808000ef0eee38801c08007f705994080122053140002dab108000c0812b35002600804e10e664001c022fec001e081736b000690800c0802e190282188110083657b00005881e6a43a1c00343bd93c02f402e61400d4080417b0058ac8250,
  0xb43dec005a027e10012208024c500275c82b808015f7002384801e0800ad90a3a0083cc0820e33000b688028081b7bb000f78803216664c0016081d7a1000558802401c8c000021499fc000405a3e40024080062f0056f480486622ec001a0805da9003d78809684b33c0016082e3ed0000f080140800335036ad88004080015d0167a0800608018fd07e414806c43be4c00201aa55400160808e1f0003f0802a081a353000594801a0800a750312b8801e080250100071c8046290400006627c90c0164081480f0002cc826408ce921000014804e2ad0e8000a080a41d00513c80240cab24005601ae0000900896e9300002081020882bfb00016482a425c11c00240800be900cc6c8116080e9330004a0809c0801c8b12ff08803404c6800066080124719c2548012080002b080006b065131000208007bb4738c4807602ce20003c08001cf00c9188036080022d353ab4803008423af0000e48006,
  0x800c730019988080185ee800940a7af0005608016c30b699c80a60800649011418826a03b01c008c055bd400ac08118610015cc8086080032b04bf68818008011a7002c48802a080e3690039bc807021b6f4003855468400182c32ac003a10000972f5f808014188eb8000401f4d000900800e5900165080b60805aa1000a64808a08291d90000d0802e4e7764001e0800959006678800e0801d4b000fbc80400802da1007f2c8024167bd4002a08074b1008ca080180b0f70002408017b323e3f8811c5af0b000e4080b5790026f88088686ef80204080013d012bd08080024b9000f017d4d0029a080022300a5348006083054b0000d080a60af08c00300a0431300000c800c0468fc006c1d34fc00141a52bc0084080016102114c80220803e05005ca0802608015c1177c0480125e5f1000340803ec900130880121299cc0096080f7910009d8802a,
  0x3e81400440567a4000c01b0440082080357d0025808396297144001e6a6ea8004a0d64a4005aa344b0002a0800e1701352c803a022bd800440801aad1196808054080122300588880120807895004064800a08002dd04aee08012080092b10bf6c80861ae030001e08882c00581b94bc00560801e3d18d298801e085058d0001ac804203aa78000a712374002c3dfa0c0054198d64002e271d58000602fdcc00141368ec003c0562f4007e08025f7034d008214081669900022880f208f7b7100004c807208004a90037d0813c0819b9100085881b81f95f8001245632c00de0809c35000b9881fc150870007a0800d3d0014748006080230b001090800408014bd00ad888042171aec003e0802a8b004238804c263fd0006013aa30005408001b104d17880980800d13023348801c05aba0000608c5e5b00009c804e,
  0x3899dc007e080c3170001b0803208002b3063b7480ba0801f1b09ec7880400d3db8001e0806253004f14805a791fe8003017dac8003e080eb3f0042ec802808021350027e4804263eb38001e20f904000c97398c000208010b1002140801808f314f000010802a080090706d754801201d61800ac0800d01061bc0803008004ff00a3e08072080007108015480120800059080025f0ad959006e023ec4009a0e0b980018087b5ef0000d880d41b6f7000be032fdc042813cad40154c3042c02a235aa18001008001cd980ad8801212bd0c002421e37c001ada9e58001e0800cb3733e14801c05f9f4001295b6e000020c98ddf000004805a30c0e8007822f228000a1747bc00440801645031cf480120802b7b06ea68800ab15d24003c080759700552c803801ec64004018c2f400200802e1905ba2c80b24a4d0804da,
  0x80006508000710fe7c100180234300002080badd0002bc803005e97c00520843489000078800e2118ec00101167b4001806015c0012425898007408004a300fc10805a08002570066f48042082beb90005d8801c080060713a160800c03acf80012081a49700024c815208021730c83c0805808001330ac9b085ac34fe18004808019a30030a880020c22b400900afd44002e0800edb005dd8801208006b90037a4801a11d9d0001e080665b00209c802401d35401c608003cb0045c080a2080469d0026ac80080801b4100244c801608001910a8fc0801e0807b77006504800e080958f000698805e08017d5034f1480680800eb1008dec800a08343f90000a88020297bc8000a08003130d15d4802c98b2340036ab05f000a8081a61d000460800a03a14c03ec0b90d4013e080db23000e08801c02b5c00050094ca001de080285b0ea62480a42b4114006c1e4b64001c,
  0x8001c101c6b0804a08011a734687480460800c5f00a1d0800e9a16d400161fed98002a0818b5900039c803c1368b4007e080000d474c00802403d938003098bb480026540de40028082123f00021c8012080082901444880f6080101f08d3e480a408007ed002504805206edc000980808ef7002590831c2d26880056078b5c00e2039198032008011c5002b488022732edc00240809185007044805a0e6208005c351550002a080655f01e6948030080004f02ea6c807e0800b9b007100802808167410001b080f208001253e6264800caf4a5c0010080002b0ed8ac80500923b4004c080043f003b1c801209d3c5d000018816a0801ea100287c801c0801d39004f5c8032080a15300a4c8801012c9a80006c5a05400680370c4024a039f7800da2797c403660dcbf801b669431c012c0801d09005f3c801608040910010c8801e08010af007cbc8066,
  0x80141b0dc6a4806603fd200042082c35f000a44809c0844051000084805a08002c50afc50801e0800c890062f4817a080629f0147c081d613f8140048082feb50002248010080003b0617c48026080098f003ad88036080bbf70003bc803a314868002a08069b5006f3c81b0059e74010e035238007403c500009a02ddec00ae04af70011a1c104c00502ea054006c08000e5030904801801b584004608186a30026888062080065b0c9644805e08f53800c60800b6f01c71c81ce01a6a000f007a8800024081723d000ac880021185a4000c0d78c40012170d380010080045d004d28802c29bb8000de0295e400b42dee9403b40b383c007e08005570040488004080020900e850802ad1b5840072d90d88002a03e9f4006c08000e3820ecc8032ba453801680805c2900384881bca8bd200012076bc40046,
  0x805fe7000ac8803608a9567000054859008014e3001154826408040f900463c800ad1ce500008ae4d000022080263f007f74801a7684d800d88c5fe800280801a2f0017588056080050b00490c804603999000120801f6700fb1c8018080e22b00033c801208025430128b880200840e8008e08011c301080c8032080dc6f00062880220800aed007584803c998f640014146834009a40c500008c097aa8001e0208f4006608584ab0002e0803a080038f05438480500807f63002da482d608024790b23a083de4cc99c01c803715c0024050bf4003a0a5408003608011810396b480022bb7e800640839911000420805408034450050588018080ef45000228800c08001d3035a90802c6874180006080a3af00e1f48088083c0970001a4802a01e648000608007b50099cc802a0800209075a08802a02607c000808006a1021aac80120937119000040809a0aff740030,
  0x9998a0003c0d23480096080002f80a2dc802a0eee4800302d7ff80012082483b000da480a208116b300276080300800a97023e80800e05983c007e7c6bc800040800dbd031aa08114087af8000c080b9ad0067208050080afd5001180803404318800020800e350019c48024081b65f0012ac804e08000bf080022d030351007008001fd00cb70802672c37c0010134ea400ae6487f800e002e358056a26047c005e083c0950001f8800608000970a8864800e0b53d0006c08002510068d88018081cbaf0009e8801cbb8e7000060801ead14c67c800208001bb0193c0803c080038b057aa88022082c07b000bdc80504b86cc009a08015832dca5080320800bb976f3e480a2080a351001fb8809a49f47c001e08002651f21f8803c08fee0002408001511b7e48801e08013870122dc801e1be9a000187b5c10001808002dd01098080200811ca70008c08028080062f008430803c,
  0x8199190000d880240e46000054080445903e4d880f0081f5c1001098802c1bf6a00048af26d0004c08006a1260688813413fb1002f808008230be0e08020080047f14c4e0804e0804fd900938c802a85db30005a0dcfdc0004080024b0800373014afd00120558f000983222e0003a0fbfac0006080044f0190e08020080042501b620805a089af7500006480900618bc008a01bdb801b40801d6903b67082040c454800060801a2d02277c80840311040024080120d093024802a0800095020f58802c0803e1d02b1c080240805f570003988016174f9c006605ac00010a2d10f402aa080112d000dc8807a9a7abc0054083cadf00029c800a080831b00067880a40800841003260803c0800b9900d9e8823a083598d000344811a18d4800046080b6b100162c807e369138000c080f82d005520803c02fa1800200805ced004058806a080631700558c80020800f4700eef08058,
  0x800095080025f048f41000c0802a9d000668804e080183b1351ac802403b57c00f4080027700c36c80500ccd3c000a0adb680098084dc030001b8803c0819169001180801c0803085009798806808024bb104be881c80800083080013d027f6901567ba1ec00fa080045d00340881740801421133b60804e024c840014092b291000014808e080000736438080802bb880007c20f02800365a1bfc005a080072707984880ec0a3b9b5000010806c08007610181e8811a080828100d36c80760805675019f98803c082ddf9000060805c23c8e8004e5e1c14000c1c90c4000a08287150000608008080082708afd0817e209d5401f20800eb101df70801405cc78002a08003f50142cc80420800dcd2c5b50803c0761d8002808006fb01849880f23215d40030d6c16c001e08033730369e8803a0800e27384e1c80aa028ca0001008000df16ab8081ee14e384016c080718300216c80240ad2a4001e,
  0x8008a50146a080ba080099b005b2c801e740310008608062ad00e3cc8006c1ec8800ca0809c4d00042c834836ee5c036206aaf000242b3f480018080e6210033f88006086fea700004c803c3821b4003ca89f04001c57245400121f22a0000204bb74002816c6d4005a1eea4800b608002e32897bc80100802197010dc4806822f2bc000a0fbd4800600efda8000208001a500de4c80063974a800a2080467b00044c802a0801d99022c00800613dc54003cb2006c0070085838700029480724f4aa802c414ddb0015c0eca1803840808d85000690806e080030501750c800408012293e211c8036449160001a25ce2c001c7a8a340038084840f00012480a20587000004399af8000808004b1004ce88052847b9c0008c694e40030080039701ad748054089999700007c801e0801c2b1178f08018,
  0x80483d00fc78803e085a8690001e4806008000a70fdebc802a080017b334f4880580803b81004128808403c27000e6086156500019c81066df2d801440a57500534080394d01fd8880080864380024080a43b0016708010080015d15a3b0804e0812ce50008dc80207ea2ac000a08001d3035520804a448d840022080432702383880480800a931ff518804e02cff4003e18c5e000660801b37006aac80600d24b4000c0802ff500512c801690e19000240800e7502f208804a08003c700ca0c80307a579c002a08023bf006440801e08298cd000b5c80e80da31c005006295400f081f56c061c054e1c000e08120b3000b60801008008c3941ac08002083266f0001cc800c14f95c001e080059f0164a8800c0f08f000883f084000020800c9d0626e481964574700006080ecbf001c1480140804db1003fa480120803631063728806408004430756f0802a4a11d4001e,
  0x8000f1014f08807e080c2bd0060c48082073248001a2fa98c001e66cde800240806b39013b50806608000d308000ef0a5575007608000b5080031d0c1729006c0800a3151048080660816ee3002b5c80ea1300e000260802ed30123ac8094080008b0b087480da08073f300654880d80801e2b043f18829208175eb00009c800c02ffdc001410a264000602e3d8001e5eb01401bc02c00c0144b01784006a0806c730004c88072038a3c002008cd6f3000064801e0800b51322378801608001c107287c80da0802ce300f758802a7db454006a78156000060b3d2400142484740060080d7090081ec811208040f9004668801a08021d713eaac800408003b3032dcc801808002f90a28c4800e0b828000100807b190003608048022a1000320802ff9000fdc803a08004490c7518810808594f10000a88030039af8003208017c90179e4800a0801ce1014cd0802a080a387001d1c80120209b800c0,
  0x80258d00074480123040500018080085f0559e0803008325a9000780801e18000059fb604805008028070a157c801e0bdf38000cd36930000a0bf8440024080356f04d7fc814c0800f0d003c8c803a080754d00220882ac029070002408092cb0013f88014081fa0002412f788000a01dc1c00440801d410033ec80fa033be801f40800fd90012a080ac08048ef001d2880c8080247f008a0880ee08e0ec0026081bc71000d70801e04d4f4003a195120003e3d663400040e661c0012080004706b958800c088be4100006080fe0805a0d0023fc8096080068315eee8831608000491e32c4802c044c2c00605d8a5c007e08039bb010d68802808ba8030000a8806c08000590d08f080240579d8012e0800bdd032b7c80ac08002b3006dd4803c0233dc0014080098f0752d4803a0290400084288c18003c0659400138061890002634a444001e,
  0x61cbc00261fabd00034172128006e0801357070b6480760198c000260bafb550000048036822118005a0c7ba1b00000480581e30840032629bc000540661d8007606ee140026084425b0000a0831e08001e7054e7480900808891000c74803c08c6bf500007c807e080017500ff70821608d0e1d000074801c3d89fc0030080010f0187bc801401ffac00340800b5d3bb014802a233328006e0800c255057fc80be0800955004e9080b608003730069bc801c11c51400060802027000720804208009251d57c480680533140036080044f0081a080e808004492e7e50807813e7e0022a08217f90014e480de08032590098308004080276d000918817c50fb10000aa9e20400060800b93001590803c038838009e5d5eb40090080e419000a04829211eba80032080009706809c807208006b902ebb0801008033eb000c30806e0815c190003d48072279230002e,
  0x1b98400620803871008a70800c3c79e8001c2e5540000c080236b00217880d40800257080028100f70100240cf6e800300802a730a5d588054083940f0000b0823a1742a4055208a342f00008880180c29c800220804fbb0080948026080018d0167d8805408000970a5bb080184d3b00000408000ef01cab8803808021af026288804c29733000241bedd800140800515687b808018032350003c080075106c628800408052eb00039080500807f390001f0800c08002b3032cf88018139c18002814740800140236f0018412412800060a1d0c000c080071f018aec806e080098f0cfd28803401fb000048084e491000150801e08bbe400b00801f9708b4d480340914341000024807a082895d0000f885086307f802b82040a8000c0801ead0023a080180807c370037b080360800bf500bd6c802c089a1db000094808813ac34001a08023330017d8801e695fd40058,
  0x800b6f7abb6c8092080881b000398806402e860006208002c500a96480400865a8900017480124401d800d21eb4b400a4080049d015f5c807c08030b9001794805c05260c025c190f2c000608008e1030a98805c0800ed12976a0804c080028308c2c8806003dae80044029a80000c05f0f800460802b55004a7c806208057c500272880100811407000108806e080628d00388c80185b658c0046080010d0f13e0809244ea0c019e9d4b00001c0822e3100052883560e05ac0024555154006405a12c00080812fb3001da480820596e8000c0853e000320800de7010d7480400800a7f02f67c80300800e2701940482be0800ae582ff2080381c3a9000940800a6f0041e8800c08001df032cd0802c08002ab008f68800608066cd001e64802808001eb024414802a100003577c3b8803e3c518c001008024430008ac802c6698d4000a08002390ada608042080667d0039e48084,
  0x1e65b400183ddd4c005e0800f9508f7c0803e0aaad400360802c0f001058800472e67000de8bf194003c0913ddf000024802c0800779006ed481080e9af40016323028021646ebf40128080188f0039dc8274082223700009c802a2a6b70001408001af0096388006035f0c002a0d27d8006c0801297002e9080ae0801ead000814804c080006d0cd794800c3f423c00129872400044080ac630002788036024484001e08009490053b080240800e57295e088172081053d000144825801fcbc01ee09e488001c08003e507eae080360f0114000e133688005a120ab400160809b590007f8800e18fdb40036080397d00473080fc0800d4f0c9fb8814408030fb0025f081800806217002e30801e0801c2b05ec648048080c15b0002bc8022092e20003008358210000c080600803139007500801825a91001ac08005ab0039f8803a3148d4009c,
  0x8d568001c36b040001808002e701f9b08012080018d009b6480c60801acf00c960802a1c6ac4000e0a259cb000010804c046848006c62b08000060800b990e058c8006080229d0025f88032095827b000014800401f59c003208005ad020c488010080c1370002588048080060715c4388006141bdc02280800dc900812481161da52000426edc74002e045d800102080410900200480f2082c5690004d88012235664001e0803aa5004618806408565790001508038080107303170080360a261c01560801b370015b8815c1051f000fa0dca4c0038032cfc002e0800bcb1b07b0800e059dc40076084bbd700010880080801aab0052a8803416eed0005693dd54005e057f18003c08004c7674c70801e0800b0303c09c812208003f56583f080100ffe7002b251bf04006e09ab1f5000010800a10e26400180b7fe4001e0817fcb0018308002,
  0x81e0310015f08008084e3af0000e0800c083d9e7000088802208131b300072c803602bd2800503d03a803b2080033d0136ec806e08000df01aa98806a1c6cec01ee5827b801e00c34e800220e1ccc0008080002516ff94806608042dd002c18803026414800161262dc0008080ee7b000ab4803a080da59000198809634464c006008009ef01077c803008d3fd900002480262c4700000a087f76300003c80140800101080033505583500d208017f5006860807c08c37e500001881702a3c3800d00b137800620803d8500ea1c804208001b71473208046648dbc0012082414b000f90801e08034450024b4806208005c913c4f084ce0800167afd584808401a404003427618c01040806c590046fc801c01cdac00020805a9500056080240800233034508800a0bb92c004e100001777dee8805a08069e500026480600a563c00080816b1f00020c804c081dbf3000a4480720819dff00076880f8,
  0x8097d900fb4080781de890000e60102400a60704b8006e08005f30083a48036082f59f0000e0840e0815fd9001dd481a2b322c0005008006b90033e0803c27f8080036871b1400041e2a3c000c5f92a40116081c8050009d0807280145400060800761003d00802e02efd4004e0800511080298805a08052c90083c4802a0800dc70e8b00801858fad000d8082f20001a09e8a650000148034080635f00717c803803e3d4004c097f5c001401a85400222d3e10003e0800083080009d021b25009408284e100026480c80800dbd05065c842013489401c0117fb4001229989800300d43b800fc058b6000a808043a5009f908002080062f0033a480280801b2f0079a48050a02094000c79907c000a36e0d0001a0abed400701577dc000e0800053078400810c08011d128e228803e01a52400a8080044300736c8016,
  0x80120d2f3640800e08556610002248090029b7c00ae09def8013808003e50074c880229a82ac0002080002b233b10821408006ad08e9c8801a08006c5003d8480280803e2300603c8032023660012608001c9044e0c8352085230003e081070b00470c801203f350001013dd30002a08068b10010a4803e080079f002ce0801608024d7034b6c801202d450005c08003d701478881961a7c3c0018080177b0013148024080007f033c84801210a0d000928af01c0088080336b000a8c81ca0800d853bd4e880660a01ad30000148018080130d06be64801208007eb067088804608037a905c5a4807a08010a3014878802e080491901dfc480a4080179b003dfc803608016f9000d588082080064901f674825a080159733ad608018188f50003a0ab8dc0056046f70004608126050016d480241291bc00120807b4f0031988008084ae4b000208801601dbd4002404a7e4001a06f3a00010,
  0x4771001900800449052e30812e080046900391c80405f86a4006e0c9fe800100800a210a8e58802c08029a708ab0080580801087042c30804e99d89c02ac0724ec01340800e1701568c8240080fbc30058e4800608005fb6db1d8802208012fd000ef4802408017330106a480540713dc0036080007f1775b88032080926b001ccc8010197034005601ae48001c0816f1b0002a0800c080730d005538800e20da940066087be001ba4654140066115c20001218ba9c00b61ec9d0011408001d33236d8815c081315d0011b080fa02c67c002a083a489000618808608004190b600c8394080039700ecf4800208006fb18bb7080460a07ac004e4f0c68002008380ed00071880424c55840028080051b53e77c800c0802d89012a5c800e02f740002804dd9000180800305030cc0801e081b7ed000504803c071d3c000e08047c30030d0803a08018df129bac801e,
  0x80a379000f5882f40803dc10010c0804808016b5013790802808000a708000c504f1a10012080f1d50000fc802c080bc410049cc806c08000b508002ef02a97d00660c32c000420cb42c0048080010f080013903aafd001c0801edd00c5348014043ccc0034083bb01000564801e0804b1f000438805a08048790068c4807a081a20d00020080160802c570108cc801201dfd000e608082150007b48010080205101305c807e08eba80038acbbd800160800745018cfc8026082791f0000a08094080019900c67881140801345014df083f616d48401c208001cf00e46080d4080031d22fad880460440ac004401da94000caff92400de080071f05fd108088169f80003608003cbdc25dc80240800463006c24802a0801a1700d368802001fd98001e08003f5003c4c808808002a501ad848014085a44003c7459cc007098bc14003231d6480078092f46d0000288004276270000e08017d5002ffc802466370400ae,
  0x8001670428c480aa187bf8001c08010b1008400805c0800623a85ea8801808010690acc48803c08001a30200e08024080eed5003ae88018083c421000508800a4ab32c004e0afd88000208000b501d314805e394458008608d19dd0000448046080078b0d5ae080249f6fd8005c0800a574cbb2080405435a00038082dd0300019080ca0c104401e20803b5f000cc8804008011f500c7c88074081963d00043085920801697059844800c63510c0014ab759400caa208b8000e92be8c0048080017b060964800c041cb4001e0800cf700659880de0a6c7c002e0961e00018091571b000030800e024c94001ebe763800400806df70002b880060801945199eb4801e0800e714700d0801406db98000a080067f50834480369cd4b8008c0cb690000a080a5d300195c801e0803a87006300801e08000df0e1c54801e080029503e658811605837c01ea08002c5080059900589902f0,
  0x2743b0003808000a735df40807c082ffbf00037880a8080019100d8d8806c080044f35fca08050080015108004ff00b681001802b51000a603c3fc000e07529803c009cf98001c082d1fd000210801208001eb05652c801e8c1db000540800137062088805608002931daf4c804e085b19f0000e0805e8c249400e6078328026403e590002e080fb47000dd480024eb9b000300f4010001818d6600022a1ff3400020800061085a4881180223f80012080121d00fbc480181e73ec002a08001b158398080260cd07d7000004800a08025430065a08042080a43b000aec8050045c44001e11ee4000645244d8000c0806fa301cb6080300801b6b001980804202502c011608003d1080044300961105f2200d5400080803229070afc806a08081590001c8805a0800fef0d9af48018202b9c000c4ed95c002c52f264004c08034bb01176c800e028d0001ba,
  0x8002510250ec80385c11c4000408014bd24df148014080e2cd00784c801203d208000a08006bb080094f00248501ca080ef2f00032082a612c854004c080083f1d12c480ea081d4130000a88060081f48001a0c99dc0022080098f002a908054a73b08009c0659d0000805fa40003c0abfebb000008802e9bd77400060800067026a60800e086e46100004c8052081a3bd00096080721f896c000608018d1139890800c09043800b008011ef0169e882700800823023d0881740805deb0002908064080642b0076c8801e080010d242e14800e08001cf626110801605364c007808006c50d1934804e08172e5002898800c080004308002690b9a01004a6a95040100080183b005f64803e21833001920b7c04013c08068590232bc806806d4ec00280805da3011f34801e080014b080052f00fa390074086209f000050801608004270058bc8024080170901c73480020800db700d0e88018068d680046084cfb10001148096,
  0x8000a304789c80dc08008e1007c74805c0ebe440048080051143dfcc81bc68ab5c010813aadc033c08000e9015a04800a0800551042888805a0443f4000c1fa9f4000c0800a630a488c806808035090007b4804608153fd0000d8801a0827b3f000ddc800a08006830279f0806c01b8b800420ed5ac002a0800101288fc08030086e303000060803c084027d000048800c080002f250ad08044af3c580084132a4000ae080164f2aaa3c810c618e1c003e253e50002208745bb00009c8006022080006c1d6ef800c80274b800a203f37400222e07d0002c08002092764b880160b550c006008004550063248066527b80002a08252e50000fc804a0812eb3000b08800a28a4840054080988700024c81020801529003d68806808005770bdcf8826808068c5010d8881b80f33b8001c073830000e080269b00308c801eb05198000c03d8e0000a,
  0x808f23002184802a0800989801c00802644947c0046204e28021207196c0264080d199000674802a0800727017e2880040250e000ae0805c7700b124821e083721100006882a608000bf4d3dec804608013bb0030308006922d1c007a080046900ee70800a08001371a142c801808005d118177c801408150a30006448010080432500819c8002080024100dc6080100882f810000c0802478db18009c08008a578e4c080de080013d4ff0a4803e3bc3680018080005302aea880a008049df00c528800e0806db10003dc801c02d1a40068080075706ec3c83b216ef90013e5e5bc4009608000a7019728804a08035c300079c80124cd29000182a3580007c08000131eb53880660800e2f05085c805c08ddc1d00005c80120604a0000cc65e2800520806ee30087fc804468f1f4008812f11400327f8b4800c025edd80070080166d1850588024036480000208014e30169cc8078,
  0x29960001c080014b07ccc88008080191501e5788096120aac002a4e594801380a10187000008810e71e51400044c43f404fa83c3f000c008000e3052630801c08019fd07be888048080017f00fa988008084d1e90001d880580801efd00dbd8803c022830002a080959f00a89c800608003370046b080180800c61016e0080620b174c01303e846400e005ae2c000c080ba55003ee4801e0800ab5113d98802a2fd0f40052056b500056083953300017c804e08085b7000328807008000c708001390c36190012665d0c000c4e5a84000c08038050202bc80d20879741000090803202e64c01ce080026502131083c4019e48001a11791c000a082da0006c0800ed121262880b0084e6a3000268803c3e1e50005e09e22c00aaacdce0000c3a5bf8004c08051250069f0808c080665b013ee88034553050001e0263940006028ff8002a,
  0x8006a1002ed4801808020b10abce480020800c831f7660801c08063710005e88018815a48009c08004550849c08048023af000480807115000360800c02d918003086e1b800b6bd61c4000472aaf4003805b844005a4a2d90002408f38e9000028801c0802b3f0a9ef0801401be38009607f37c00284cc4c400061ae4a0008608011390173bc8064080099b4b0e648072080ecf50004988044080e02d0012208076080a1410055ec801408004bd9e1104800a1a4558003c0801bbf096300805408004c7003858802408005512516d0801e0809f3b003dec808408017a500a35c80d408000ad0148e48058080ef27000dd480300800b11002394802a08034ff07224081680803eef037230800c082f0a500067880561586cc000a4fa238009c08003f100cde0802c0802ab90007b8801608017b300fe4c800e16c5400022111fe40032084878100003880060393ec007c0801273070be4801a,
  0x91c18f000010804e08057d101ca8480700807e41000e7c80140821cd10002cc80420800425014858800c1116b0001e08002ab01976c805a080066503a0c08058080102b006390801808bc21f00006080080800a85205c10807c080f7bb0057188056080a69100dc6480720804e67002f98800a0800fa3029de480245eb21c00120816b41000468800e0abd64004e04d210003408024a1011c28807e038f3405ea1aa2d800520386ac0026020f7800660800529076484811e08002c51e5fa0809e0806109000e3c804c080032b08003ad00ee45003608002511724a0802a0804253003624803620fd600078080a29b0009f080262525e400160800e1700e5c88006080078d003da4800810ac14002a4ae5e8001c08004fd06b010803808038d70106a080720d832c009cbb524400582b889401ac072fc400aeaa026003e4080146f090c6880180800c410109b8815408372250000c08068091a1f1000010802e,
  0x8029e3010d48805808059ff00f0a8802a44e76400d8080022d06f9b4803c080058f003ffc803008000c101b6cc80320894d3f000038808e0801a69003174817c11948c000a08137a1002760800c08067130082f8802a01d6ac001208005990e151080087bf9800094080050b0031f8803213e6a40024020af4009008004b103007c801e0803d2d00c8b0800608009ad028d3c802808f79c001a882340000a726564006c0dbb4c00ae0802bf30714488164691150049e08028bb026764819c7d9c1c000c081725b00024c80386e33a4000a43206000c62e5114004a0800ae7048380801608083a700132c801403887c002e847bf0007808039dd000d20804408134ef001808804c0805a670009c080562e6864001c122a9c002063824c006c021e140016080279500f61881ce3852cc01dc030adc03ac02daec00de2d3ed00020,
  0x80038f00b54080187196f0004e0800c410445f4801e08006c500c178805a0352cc00063159680040080035f058f08802608064c10003d48036116ec0001e6dcf3c00420800d135f14008078080037784d19081cc29d588003608006ad45462c80ea08117ef000eb88006029f640056d63a80000c081b4d30000988042081023b001bdc80a00b87ac0032080004708000956432414066080041b00c314839a08033a301164081a00800335218b008018080023b0a95d080a208000d3010bdc803608039b3029c60804008009a3001920809608012c103d4f480420800755007ef0800608003df00b13c801e08028d50321a880061cbdbc003e055ee0008808008bf087450802a0800fef03672c808008000b508000ef071bcd00540904b400581933a400ae080205f0015d88008026dc8001220928400120800a7f037cf0805405ae7800640805c4b00b640803c01f99802965e415c027004c1840042,
  0x32370000c08003f50bd10880080c02d80052080c9170020f4804e04eb880030a4ede801ce403a9400ae047bb0003c08140e9000ee8800e14217400062fb9900012076d6c000c3f716c00c4080013700e40c802a08007eb0d5fa880120388ec000802c88400360a0e2c10000088030100000b2bde78c0b8062c8802301dce8802bc080076d737e508038080055d024220801608008330f342c82ba080d5130017c080340c4bd8006c08008f52d4b0080860800d3d00d1fc80184501ac002a080078d092590800a080071301799480de0dab20008a0800c7716d67c800819f0c40006635630001008000497e2610808c4003a8001c080276d003f008002080e1c0054080317301d24c801e7e569800a60b11d400780cf59401e0080005319d21481380811933000b4c80f00807f1300225c8186834240000608065a5008904807a,
  0x8001df65242880c006265801080b224803a808019331927f881d407bab00204080599f0005e8801a0801a23035f9c804e124178000608350e10000ec80040a533c003c0ffc3c002608012df00eec0800c08204bb000ab88010080136d07a118805002729800060800ac105500c8010490d04003208002930ca468805208004eb017c9480080800c8909d9f480120818da50010008034b22ac800c2217a9c005a08014450027a08042096254b000014803004822c001e08145bd002840803408000a708004630176890018040cc800441cace000dc022008026c0800191011bd0802408881e100006880540dd320009408009250074b8801808011a5013398807415e320003c080b443002c38855220384c0046081833b000c78800c0800233155b20805616475c000a3f76e0001e0803dbb01f0a4809e0800b1133ef98800abf783400740c19040018054c1c0016,
  0x80004903198080209faac000100808dd90001e0804e50e554000e11f908004e0806faf00067c807806e474002808002412da08c804e25d5b0002405e848002c1b4df000540801f4b0102588012086629b00006480ae568fe8002436af60004013e8a000300802a8b006c008084083004f0002e880c84674280010082169d000078802c08006792447908054108e1800460801163004c4480680800b9b01ff6480f66c8b000228080025f080068300d751032408004d507de5880d2a32c7400a6b54d4800140822b9d0005f0801c0800ef900307880325e403c0054080078d0035b480881a288400540801c2b1411d4801408011fb0093a4808a93a058002208040430041ac800e3d7858000408006a308fc10804808000bf0c2d60800602ed4c001421ffac006c08061f1000344809a05d960003208000c508001c1052e65000a08008054d17f8802a175fa4004e,
  0x17901800040801a2301c8c0800208029ed0010b48078506a14001e080003d08004fd0d52b100040801fa500eaa8805c033310001e033e140016081be69000978818601bffc008c029e4c009610f358006008000b50db4a884aa04e5a4024c081098b00233c80660207a0002808114bb001890801e080028153c79c80300a1f04001201c950000e1da4f4001c02cfc4003208182e1001658801c21e22000421b6fb4001208dbf8f0000188026080023b0800397021f350004081102d000bdc80ba33e910000e082b0210001dc807c08001c10194f4800c0330cc004e16a628000608011ef012d5c803802137c0004080228700b6c4805408012df336a1480205eb71c001815c02c004208017f3152228804e19a3240034080194508495480681de654007c11d41404521baa6802560ce5ec0026080fabb0003208016032a54005a,
  0x136124001e94bb48004208001610800599017795403608018550052888006884f240042080052708005a7006f69001e04b17c005a0c7088002823c6e8005008013371673a8808408000b50235c0817801ddf0012808000bf0d888081800801f49047c8080241575880006604ba40064080018d00f4748062047ce0010e01c2d40054c53e34001c046014000819b1cc00ca080062f6a6800801e08000df01dcf4809808005cb3726948006269c78000a3eccdc00b442e6640018346614011a0807f43000228801a02a9f4009a01ddc0007e1f9d34063008030950025ec8080020dec0006081452b000c38803c0800d3f4733208006080878f00b4bc802208009770017d0800e019a74001002913c000c4d3c94008002bd6c00ea0aecf80046080835d0001d48020083d7710000c480040350f4003e08144e90000c880a8,
  0x8002e70236bc804c6831540090055af400322f72c00012080c365000f8c80640801c8b0129e48026081ac5f00008880dc08013690f207081d008d187f000070801c080008b08002ab037fc90020458a3800d008015bb00e718808608004270133b4810c13b0cc00060800617005ad880020c59a4000a055d7000aa1316cc00be080166d04dd00801e21861c000267f6c0000c080ab11003c98800608002c5080036d010f5500701dec2c00421e460802721cd35c0196080098503847880320807af900035c801210000536e68a0801608136330008ac804e0f2e08002078f7a8002a081762d0002a4804e0652e80022087b7130001148414abc294004227013800240c12f00002260eb400521246680056080055126bc54800a080619d000708802c0800823034f70800a080468d0036fc809c3964bc00028104a0003a833934001e080ded10004b08026,
  0xb3f98001608000f108001670360b5008a1b4bd800a8080015ba016588018252d68001a957824004e0800a5701b488801007a808003853793800280809f77001e78808402b9b000300809f7300ed30803c4600c800440598f0016e08194e90005fc81bc1e5c2c0492080151104e6e880ca4c6d640018080047f0183fc801a01d92000be0803055000924802a080087100b9d08006080c9e30003e4802a08003a9005cd08054080103d088038801e08086750004bc8006080a4e100564080080801ec50e95908016084574900003c8030080269b012774802c3959bc00340c32f400326a0f00005eaa6b2c001a123fd000100800ec300e5b0802c0a2caff00000880040801115003bd0800608003e50d85dc804e080c9110003a880960d506c000c1bc03c00260225280058080139f041d4880540800b47ba6000805a02127c007408078530011e4838e08ad96b00007880b6,
  0x7540ec00ae059a78004805467800300873291000048803e0802d9d0137cc800a0801df9001d88803606b5740024080008b05ee0c80a40809ba700a904810c08036ad000774829c0801db700166c80e4019c4c000a080002b08003ad054fc100380832827000770808a080c0d900a45c807e08016450092c0807e08063170003048108080166d000fd4809006e56c00280800e350708fc801208028610005a08080a490e0000a082c75b000054800c0802f2900b004802a08001d301a4608006080002508003290860650002048850004608027a70b4654808608013df0184b880a00800d03001a58808608002ab00e78c80460804627037f20803e0800f290378d480040839293000084801e08001f33e4660800608043b5001d4c808409da7c0128080269f03234483ee0800283a2a560822408003ad00ebb8809c08008c3049e20802208006a10213b480ce10dcc0001e1e6ea4002803201c003601d3e800140806d2b01286080169db18c0026,
  0x82e4ad000388800614d3d4011408004d500e0bc803c08010a307b20c801808dbaa500007c80880401f4003c080048182db8c8018080156b07fdc4800c23f8d4003e0807d3f011ba0800c081985f000c68800609f754000a0800125038298800c08000f108001330127b1000c080011b08006b9019999003c2c6e8000540814329000108801a08657cb000044803a14cd3000660b24ac004e0800259009dc8807e0809e6f00177c801801a1b4023008067cd013924802ed13ca00036080472900057c8002031610005e0801ba70034d4802a080009704dee08026080015ba4c0bc804008032f301dafc805c02e90c03be086f821000060800c080259f001de8802406bd00003c08001391371a8803e0835d790001c4800680cc00001008000ad0643e08044080c277000fb88024237e3000404900b0015c08000e5016f0880c20c5d165000004806cc3e9e4013e032f00001c09f4f80024082ec8b000480801e,
  0x37158001e294984008c01f97c001002a9cc00260802947042d78804c0808ac70014d0803003fc3000060804111000f54803e2643c80018031aa8001221f7840016080586d01cd888024080107b079a4080081fbe500042a446d4018c0802e0701f75c84aa0331c00040080150510e24080180410d000482b0080001e080004f0467ac8006213018005c02a880000a0712440048080008308652c800e030dc0001608092d700567c8012439170003e0822da7000244800a08004ff4efde0800c0375480006081c3c9000144801490db2c009a08040db0236a08060055da0001808051cb0009f0800c0800d2b0950b8803042fd08001408011830171508010130770005c080047f031448807c095700000e0843d9f00029c801618b4d8004847ef9800de0384240008080e8a900050c86c00eeffc002a,
  0x8003a11ec480817c080095500e96880c008862b1000028801e08019ed0008fc801208151b50026c8804008006fd02fc5880300805c75000f7880722b574400320837b6b0000808078080009d06ad30801c070bd80092b0b304002a080b08d000aa08040b301600114761178008a040ddc000e064798056208000490800137a1a1bd004e056808003608cbd850000248044033fa4006c080ee670000f48034043ecc003c08023590cfe7c802001d50400640801087279e34800c849eac002c0866f1d000034802e080c4bb000c1880c201fc7c0046080005308002c5129bb9006808128a5000248804c0641d00002081f7f30002bc801e0848671000050802a035cec00129b66a8008a965cfc00400828b550004a4800201af6000b4128ae800a8c42668002e41534404e20f42f8022805c19800360800b11001d448058080026b013224800604adf00024,
  0x800aa900ca8c805c08069830004c4811208000bf0566b8809c0973b0033c0800175085998800c05fa000018112590001a08018c10b1bd4801808070e500023c80d0398a6c01e89e3464000c1694cc001c08001eb00d3a480261ff2e0002450d7e8008a02e204002808000a778054c8416080239500beb8800414778000420800f4d0aa9f48024080071301e1ec802c090e44002e08007bb009000802408081c7008b3880960ba50400020bbd080060080c8d50043288046080226704a4cc800e04b860003c080020b03ef388078c28318003c0807cf70002c08012d264b400361635b00040125af0009808002a5005f008046082d8e900012c800e0800443098068809a113a6c01680804b31004aac800e06fcc8000a6a292400121a7c0001e084ef40011a12e91c0098085d7c700003482d01dda4c002804ab5c0036,
  0x800463187a40803e039cbc002a0800c5f001fd08010080562f0004b0801407cdf8007c0809da90095d0804a09497c0034028dac001208000e3255ed0800209bb54000a0830307000258800c0800223be506080aa080acf7002b04807608011390286e0815e02803c016677fa4800a20310ec00e4080368b00c78c804a0802f7d0013e8804805dff80054080109d015bc0806a021c9c011c99ab0400a0080094301df7c807408001cf00c884811e08115570000f08126080125f0062dc802c01efbc001e080025f62a230802208044d7002cdc80780834d4d0000e483440863adb00004c80a210a1d0001e029cfc0052055ef0009608017f500e5d48032080003d080028d075e81004206226c004208005d108a56880a008071cb009be88012080036d03a89c801a03b020004c0801bc5004ff8815881f968002201f884000608047ed001038800661607400500802a2f0009f4807c,
  0x80161b002bac8094087b9d7000024808c20657c00520800175080023903ed01006ec50e7c000a02bc500032167c5400b408006df016544804e029bb800540817825000b0080460800377044b5c801208015c510a310808408000c101513880f656ae1c0020081a9510001f48064080041b0855fc8086088ba2300003881e6743c2c02ca08042c500b828800a5f514c002608006d9006358809426bce0005a67b3e4000208084a9010a98800a08009fd06bcf4802637c738001c0a88d0002c080044f03014880240a5790000a080022d2e967480380800355080059500874500881757dc00b60eaf50006a0c68dc0036080003b06def080aa36423401000803c85004dac82a00810efb00210c804846fd1c01500800bb900156c8150080141b16094481e80800293019f9c80305cafbc0048203c0c003a080bfb900160880080f95c800b408005770962e08024080008311a868804c,
  0x8019b10df36480064f22c8004608098e300066c81340800b8d022dfc83c035840c00160252480086080078b0298ac8084080eadf0001048210b56694002408545ff00031c800a0800c1112fca8800e08001f701798c802e418c80003c500238001e0a76c40072214548002ab7fe1c000e062c98000602182c002a19d8280066208354001c0800107196a64806c080026b080035500657d0084083fc8300054c802a07fe6000180801471019bf08006080496902679c8014080a76500023c80100e103c004808020e3006fe4802608001a308002d700b18100582e42b0007a116f84003408020ab00924c803e087cc3900009881a8081b1c30003d8802415f4e0015208001a53f1f34801c0e35bc0072080138b1406a086021f96b40006023bf0001e0f0694005e08004d500b268802008079d50014088042080014b020594800a073140001208021c1011754805c,
  0x8000a708b344804e040e60001e06a26c005a02937001da08150b5000774806e0c42a0000a0800f0d005f4c803803d6c400f466fa2c001e0800607006df88050080da09000b988010080dd170009a8800e0802fe7071e9c80480802089003cac80b203196804f20800683027ad4805008108df0000ec805208001cf0b4780802609857c00340a7e2c000e98825000227faebc000c100004770731c809602c6280068040b3800120800dc900da9c802e08b1119000018801a8318e40088080358107ed74804808018670052a4801a080036d007e7080c0080075700541080181121200078070930006c0804207000bc8801606cf240086081ebed0001a080d6080b2fd0026f480120764d0002604228c0034bd9534002034e134001208857090000c8803c0800119075bc080300800e71010b20801604158c0014080007f8711bc8048113ddc0024,
  0x800c890c324c80ce102680005808011d70041708030020850005c5dc90800b408000b378ceb08024348e48000412ff000026080a60300a3ac802a02f060004c0831783000798800c08c910000c0803b03000f18805a09d61cb00000c817008005996bc3e481900816b4002a08025cd007a708152082926f00017c805e03d410002408002cf00d368800e0806e95002adc803a14e9680014080015b08003a9036cb1002a0bcbc590000048054080aefd0077148010081d933000174803806db14000a226b900012a45b6c00240e373c0006452bf800440804fdb00eb9080525f0424007a055858001c080051501734080e002ba000012019fc4013808022e10028c484e6081df750000e0800c0801ad7157318800c0800a6f01cdf080960800edb00e8b480280802b7b003f3c805a1fdf40006608007513b891480061957f8004e0800779003eac803e08ec10000a,
  0x800071898b90801e041c94003e080017f7774a880109cb08800a2080153d1b7fec8014081543f000154814204876800300812ed7002328806804e4d801a20805c0b00b9c4803854154c001e8dfc6800189fbea8001c08002e702aa8080440804fa90020d880703e4a6801440504f003f204882c0082082957b000a6880a80b9dd8002611c16400660754c000280808423000450805c0801a2f025c78805a08134c300028c801c14a7a4008a08000e508001c91272a9010408019a3233ed0802208845ab00002480320800175033b3880060802fdd0045ec803c05830400220806ca9003240810810e9900002046a3c00369898c0007e16c04c06400aa1cc000c080013d080024102bf15003008008e1001af4802cc7b47c005808198e50000cc80020261400004080059501be5880020800d7900e18c803a080091d842ac08024035b080030073278007e,
  0x242d6c00123cbd30008c080c09100050882be081f5cd0001fc80120804483015ae8845c3d726000d2080481d0007b48016392d30004e05ca9c00020800373045650808ad85a9400348f12f4000e066f68001e0801675002104801e080f11b000160801e0803d190006c4802e0433c80050080015d08003ad01146900520801619266db4803e0819c1f0003288022081623700051c800e02d0e80064026d60000606f30c00062d6c78002c08000a70b43b0800a033744000608044230007b0803008000f10bcc7080560814aef0001dc807c01ade4000c08043e70472bc80720802a7303e9d080380802ab90063e0833c02be680100094757d0000188078080aa810013f8800c080074f61f620802609836c000a040800006e03568c00b808168f1001aac808008000e31546cc804002fa840032a22810001c08017630096d8800c0253800018080086900261080c0,
  0x359dc021266c9b0000a01ed44003e0ddea000040801d6903fbb8804e09c3b40020080704f000214801201b6b80034d099b00050081c4fb0001f0804601cb3c00720801877001320803e0514dc01c20801319031e208018080fde5001c90801c0da2f8008c02c260001008001f303dbc0809c0801ef7022ba880380800683022d0880585be228005408000a312d74080bc0666e8003a08063b3000c848056c5ed9800220801acf009054800e1e4d78002a028e940004025cd4002a08040a900bfb880480802867000be885060802479008f74812418f984003008027af03c4a4803e0785c8001c08b964b000060801a100002f842624804008010251dc6c4800e29bab000460835b270001bc8006a08f780056080b1c0012273338002431f8a0002a0800761046b04801c0806dcf00027c800611fb080122083f0a30000448028,
  0x81070f00193880b0080f5f900098880b27755cc008608017c91e7948800c08003f5038800806a0800101080033d08ae9500fc0802225002304842c13c6440032080443f015e788064080033b134bb0808c5b7a98002a080a4e100281c80520800f7f513a20803006d8c0000208bf9400580832aa100006c805008007cf0287a4804c0804dc9002c348014080092bb6095c803c08046cf00e5cc808e080058f089e688050080218505d1d880705b3a5801fa0800449006c2c803c01e52c00fa080285b0095e881b204f12c029211f2b001b20800e9500452c800a0804d2f00be38802408099850004b080b6080002b144b9c8024305eac000c08023270574548036022f180058080004908002bd035c5900060800b57003024801a18b82800720caacc000ab5b33000180801fe70176a0805a371c7c0014082bd1b0008b480340800071080009d19148500120803fe900349880269a0f2400583a96a4016408002ab0078448130,
  0x4e6cc002c0801afb0140cc8052080008b2ffac08182c2b424015c08015f7003ac4802802979c004808008718fcd84800e113788002855d388001e08161270007ec801a8eece80064243d800054080c88001a082e0010004248046080016f0a5f7880200802dc700054880344349d00018676d400086080fc010003f4806a1a7c60000e0808eb1000214800c086d8c0006080003d2fc920808e08001c902d5ac806c02277c016a19d42803d61d535c01580803161000aac80d6080fc97000150801e08010b13f71c48012080163d0791d0804a14b37c00d8168cbc0034080154901b924800208005cb0269c0804c19cf0800200c822800760800eef0874748036080010f02ddb08030ca24b0003008000290a45b0800e04589c002e0f421800b408007f701df108002bc1014008a0801f490007a88066271594002a14cc180028,
  0x160e0004d601c354001e080062301c5e880300803fdd004b58804208004450048ec801808066410096448028080048144667c80660800a973cbdd88030034458005c0803995009290800a08034af003d2c800e088378f0000208022080df33000e048098089054d00008c80180818445001124803a08000a70955f8806e081a8c300010c8238080474b02763c8198080107b00feac8398311024000c080016f48f56c813e454fa80010157a8800e602815c001c0e29a400080804b1f00341c800408075fb00d974803801994c004608003a1024f908048080008308001af0c9481000c0800d8b00a008803c08064f100123080300431d000e40800607013b7880322ed3bc00780807b37003fac800c080f9250006dc804e080026b2060c0803c08002d72fb3b88034083b8f1000060800236a47400062b39f0012c08004a9004b28801c080305b00144080a204142400367388d0000e0800dbd00167c800c08072170027ec80d0,
  0xf766800422b25ac006022a13c00e40816fd9002cdc8138088afb300003c81ce0800fd3002c7081400802bcd002630820e2a4a4c003e3ea4180028080055d00b928800226bb0400520802b6d001620806e081c117000214802e3fef58005a7877c400140802a9700620c802a0208480024039e50001e0800eef15a264801e0853a7d000038802208010c10314648006080103f014328802010000b502834880c62420ec0036302d50007e0809d010001b4814e084ee810000a882f4080006d033990800c08007bb72bf28841a080138700461480020800cb300196080340b80c800320800f5b016dd480ee02ae58005c081883b00110080060803d3f0018c480de0370d8000c0801ead0606a0807e044764002213afa000185b34d0001a1f990c001e080144d0494c0801808024cb009fd080280808d41000cc080020804855001c34808208103cd001518803608922c02a6,
  0x8005bf005e64803436165c00140800b9900608c8036080b14100042880042d40e0004e0800851018e348084025d1c001a01d46800a60827fe300024c800ec6fbe0000c08006ad00be78801c0869da900003080060800ddb055fbc800e64e50800100801c81014478809e080020b023254801c08002230688bc8030080078d0022d480240802bf900249c802408201a900137480c001fb9c017008039a7006acc812c08033350146cc80040849b77000054805a0afb3000a80412e0000c643068001a080040708004ff00a24500280b07840044cf653c00160800c4100ad70800c382b7800421517f400c2080024b006050804808001cf01706080460805747007a648012080071305bd70801a08009491d757480041da834002a0801c2b08f2e0800607038c001e080017b0b29f880b4080161900c3f0802087d2d0000c080017f08001df09254900102df4380018602d780080098c180100,
  0x8006a1002b20802a69a25402b8080001313b63c802a080157d0093a8800e080183b12d8dc800446eda4000208000c101b3a0801c057768001a080dcf90002748040c36da4003e0800bb70018388072096c2c000407dc4c001408005d10b48e48040080be7f0002c4810a27f1d0007e08000f117a29c804c5c8f14004a084e44f0000f8805a080cae500020c8076080285d00ef588096080044906ec34815008326a50000fc81e20805c7d000b18800c08e6ad9000020807808071870028d0829a16599401320801d71003d4880100803c65027d08803039d968007808044fb043368802a0434f40030030fcc008408001af05a3fc80140592f4003a276ab0006008008290136b080063465fc001e07e978000801ef9800b80800a6f00217880020800e210fe5fc8042080004f08001c907e2c1004e19009400c405783400500822e7d000ea4814a08003d1005d3880ae08020b116047485f4,
  0x8053ef0073a880a637e56400620805b0f0124b880060221a4003c080222b00112c807c08020890041048008080358d04bf148034080062b085734804408010e70ad41c804608000a7045510806c4986d80066080522700989485cc1227740036080013d2ad3a8800608091bd0020248046031710003802eea001800800905005b60811234e09c007e08001b1080055d00fcc1001e0801cb7026ed4801a2c5970002208011c50fc11480060800a57419880806e08076df0026d48034080c4eb000d2c809e208a00003a0357cc003608003df04e9608050bfeb800066080267b0065d482160801d23000c288162056efc001608f05800060800047080006b381e05000c0bb5cc000809f04c006626cd28025e05f9bc0258081de810000ac8022029e68004208111470031a4807e78ec5800183b82a800ea0810399000abc8044bae6cc0040080d1710015e480360302d00048,
  0x80052f132a88803a0802ee700072c803e080e143000218802808002abd85868807e173e14000c296ff4001e0819df30007988026080e8a500062c803a45c138001801aef8001208003f11c37ac8002096d1000c6692b84000a034170003c164568002a08baacf000024804e08b998003608009f7014ebc8122080011b149b888094080259f00777081d46b17c800b40857a0005a080181d01c944800e080c757000830808206780c0014081610500205c80ba0b30b0002201dff4000e7be870006a29fd6c003055a31c0008169bbc002205d2b8001a0802b6d0033f480b40801c45000a3c80e86019ec02a62247f000120803cbf00048c808649d7a0001603dee4003808022870f6bbc806c093485100001c80a010000b3185214808c21d024013c08002f901f0748026080018d08003a102e7b100ee8a348c001808034370005ac800e,
  0x813b250000e4805c063f7c005808508c004810fcbc02420a74c8009619f8c4003440623c004408072ef000cac80940801ad51e8b7481806093cc040408001e70207d4802408069b300043c802a0808cdd002350801c6b242800061d4ce4003608003b3382680800238719c001e0800107097540807c14b4e8000e0802c2f022cdc8082496ff8003c0802b69033510807208000df08001370c677500240802c7700c234802a080047f0e853080320814bb1000dac803008001df64c5c48246080b813001ea0800c08051b901d788802e08001cd04a4548024064314000608042e300e178801e0802501001914800208023dd0896d8802a0820ac00040801115004af480560932500004a82598004808196bb00016880360804d8d001adc80a801a28c025a08009fd1612d8823408218c50004a081b008055270073008198aeb5100004061278007e0dee1c00f208003710167d88018,
  0x5984c0002e0801da7000eac80200800727072704806605e468004e094fac000a0801ebb00f618802a08001bb00843c803c535d34017484cce401ac08026650987a4825e0800b11192920823a080230b00266c804003147c00060800e27024de080062f44bc002c06bbdc000c0f3ee4004808001390c2f44800c08694a300005c803a331cf80014080025f012320804e129314003611d0e8002208036e3031794800c080042503852c806e0825d03000460802208000c70e3a3c804e0800061080006554c78100480809b170066f080120800ef929c664808a0803e0f003a98804e0900d39000024801e035fa0014405e7e8006e0c90d400522335f800f0080035504c3f882e46f599000d00802be70010b08056080123100546480280800a5700441c8032080e1ef0002f080545f1088000a0bfcf4000c0802e9300b3048030355c44002608011d7018bf0802a39292c0064,
  0x800e5d19836c805c0cd75400122d3140004cd407a8007e03176400440800e750027f48034106ee4004408064f100eb5480d008027b3002ea48018085aeb900006c801a08008290ab6d08028066c6000080669d000160860c5b00012c80626a1a2000100800ab593c3c0813e10000710dead4800808000590447dc808e0800347122868805a065724003083b314007a080146b000b5080e80c3e400312080df99005ba4802c080611b013654803608060bf0288f8805e08302fb00009c80146ab3c4006416323c002a084ac800140b627000060801e8f0008d480a2080119b01b4608028080127d00c570817c080305b00e9a880d80807d59000538800c7ee5f0000c1725b8004217bc0c005e083addd000138806c0800dbd034da080185d3b100038296f80001e0804b85032014813e0600c800042037c0003e080030103e9d4809a080144d01a9708068,
  0x800f5301a5dc809a2d87a8003e08168cb00023c805e0800167078ba0802c0817acd00146880c40225c00048080136d3fc2d080201abd30025e0814e49002f2480f010f40c0082168450001a0819f2500009480100800d873d485c800c16d8ec002a06c15000360806be10023ac816208003970356a0816a08001b10090dc811e9bc490002c0801e4f003388810c08255a10002a0808c080038b143c3881a202c8bc000208009491d5700809625eb8c003408000530f9e1c801a0afd48013008016970318188090081dd6b00010880065836740030080ae59000f848056082349d0008e0800a080015d08001e703840d00660a9ec000080800d3d52d950801e4a6c24000c02874400582d36fc00240806e0300bfac80080641fc009c0cb404004608004bd3c4170818812b3800456029824011aae87e0003a080016f03af5c800c0803f6501527c801209f6f0002a,
  0x800eb106ae28828e04c19c01800c4f8f100000481e00800af112d90c81628f38a800e8080101f00202880380800277006a1880040800493314a00801e019bb40006080056508c2f8802c23ae20005808002810060f0804208002f557efac80603e60c4008a0800ae50c4b7880120800b9928dafc80200497fc000a080006d0764a08012085cd7f00003c8036080427302f610801a0800065098684800a080238f0035e880780800653065b08815206dacc00f410961400bc792ee4006c8a34f4006403ba0c00900800f5905e89c8006227e98003605010c005c0c400c005a2f7a700018080092b0040408018023db00264080cf5f0001d8833a080e2cd000dd48012087fbd3000030801e01995c003e3b51c8001608005e709d80c805008003fb004c3c800a02aac8003c08003718bb0608042081ebc9000a5c803e080059f004420801c8d0ee8002a2b45bc0044,
  0x8097870028d48030080391d0028bc8048926334004a849350001e0609ac0016080170f0019c8806c065af0009004a8b00020083f2f9000110805e08af9c00247ad72c002c01a83c00460800853003078800e0804be5007ba48052080028d25858880380823821000118801c0805b4900a2c0802a100004f4fe264805a08008e9071fe8800c0803fdd039ae0807e080cf650001bc801408001070c887c809602aef0004608295190002ac800cd1e32c002c082258b000094809008020ed03ff8c8022080001f119eb0858451d8880082a23b4c00da08028490008f080ee080ecc3000a8c80840801acf0046ec800637b3c0003e080006115316480b80803335000c9c800e08001670452c8802801dc88001e01e504000c08091db00c4a4805c7b5dd4001e01be6000640800655098748804409ff100004081bb090003188018080201b022608800608044ab000354805008006d98a512c8042,
  0x80232f0026e880080800aa9003e48802808017ff07d868806e2341cc00040800cb9170d3c806c08012cd05dc3c808a0800c073d354880a40a09c0001c03b3580368080041b03c9b8801e3de68c002e080c59b00066082b8166b3001be08010a30c0f1c80760bbb1800a20800c8301bc9c817a759b70005008885000040802a9d0035288002020ad400105c38d4000206c1c000280883ab9000030801402376800c0080431f029d688030080026915bd8880244d03200060050360004e0803c970439e480060801ac90482f88046c4218c00020800751656ff880040800067080040904b721000809a490000c0800ec30048c88024ab4370003408512b7000048800808005a718689880b40800503189d9084bc08007bb0060f8822e0800cf70050b4801608007db0ba930801a085474001608034d307b1b08014080ae67004df8804009be0800c24ec39400280d86b40060,
  0x381dc065e080006108e38081b88c8870001008003595c355080500800943b841b08018351da0000a08041cb02afb480360801253108a20803e0800d81028eec800a08004631a5ef0808a08024bb0b472c8072032cb8001e08002a5db9c548014145954001e09ca48005803f7c800020814aad0030c480a608002ef03616880241748d0000e7e5b9c00180822f250010ac803409dc14000e01aba00066081a64b0014b480580800aab1d0424831a08010730012b080340800b470031f88054029fa00038080d711001670803c0801f99000748818411d93003d4080d7a70001d88042b36bdc0016080011503ee68805408029e3001170801448fe08002e08038cf0096b4802608023e300092080483ed910002803de0000141918d800180801843033958801828f0b800040801f0d009990801e07e7ec003808199550002cc807849f52c004801ea640046,
  0x67688000a0821e45000e4c804a15dea0004008050a10017a080500800355091d80801808008051bd630806a1d9c0400c8080299b02611480960801d0900e8c080065a12dc0334080411504f6d4801a0800b510029188052082d2a1000a4480420801e4d004170800eda644c0016af726800920800a93017b2480160d4028000c0711c0002c08622800181992080082286044010230a2f0045607ee64001208000bf019c208002210e44007808f5bf7000014801eae42500004080010708005a7029d4900181a8068000e080007f0921a4800c0463cc0022080001f0ab000800208081530060a48076080048b003810805401b2e800140801bd706904080a8080028105ce908018080061794fb408006083d5df00044c80300808aa30021a4800a02d5400078080095f003db0803c080219513d988801e0338f4003c02a57c001408c6c2f0000348004080136700be44805c,
  0x897648002608001d3d7765c801c080118301baa481b208004eb0c7b10817231413c00ba0806427007f9880500804111027098802e080f82d002c3480500806917016214808808000ef03a05c82ee08000b34ce69080f037bf90000233259c00461000095494100803c0800eed028f08800808349670000c880300800295080030501d6390034080079f006270803e0801993007a74805a5a42800016483f9c0032026330015c1fca38012a0826677000a14820a0800a5700dfb0807a0779ec00122f5448007e33ca94000a052db8002007442800120845d010004dc80160839dc1000078800201bb9c001608051250015a8808a06b754000803a714003c08017b3003bec802a031b3800160869f4001a07c678000c0800bdd1da0808006356c6c0040080015106fc9c81d40841b6f00021c81d60294a000580843735000090802c173728002462f6500084,
  0x91ae17000034800a087b88013ac1a284021405feec00de08000470d5c308006304464000e061bc8001e112ffc00120800199080030100d1d900481bf718008e080187703050480502aeb9c00120800a7b00240880ba055f1c00160800d8506a9c8803e08002cf00a15c81500b864c0088181d6401e0103d34007210002a10d0a8880140802881006bc080e828f410000e2fb4540012080760f013df0801008008e9001ad080cea75d2400901a0c8c00480804bf100062c809408005e7003c0c81a60802c8100bbd081e45810e800d803aea8008608167630002ec806c07d32c003c0f9fa400060f6530001612b9ac00081edf24000a107a60000e0807bfd00349c800a080002905b71080081450a0002a0807d530019e480100801ebb00216c80549cbd540032035360008839add000428bc05c008a,
  0x80048b00324c8014044efc003a08002a1007e00801aa48edc000c08135230018ec8094123c6c006806697400660512f0006c080197900bf78800a0804859005a848096055e180044c11fb000340bb638001402504000640804ffd0005588030081e58300007880500800337469f888040080006b08001c90a9d89006804811800f6080505301ee0c80c4172104006e5d1da801fe08017c9006dc4815c1010fc01e408001b1080035f023905002a31fc0800180802ba500265880240807beb00d350801209a1d7900000c801a0820557000238802408018490046d0800663d724009008ced6100005c802208003fd0225008006a17c9c0006082d81d000ac8803e08059e3008434810c08000c1030a5c800c5d4fec005008004190166e48030080103f00152c810c08532e50000e480200344a400a006398400440825cd90000c4808818366c003c080065b7f578c812c04611c0140,
  0x213ac02b20dab4002e20803c890156ac800606e0300046080893900054c808c0c1ed4005e080033b0c72f0804808009f7006a80804e0802275000d14802a07b630001a080174102b96c80040801867000ad480182c3f4c00240800e2737617c801a08003b90fe038801c080058f00ee508104027b98000a080240b00ecc48036d02138012808f8e8009a22f824007808277370002f4803808593c90000c48162100000dd060c08034080055d043b78801e03a88402060805341000a30819808001d300d16080fa03e544002c0580f4000a0801acf10a700801a04ed04000c48c37c0048079334001008010c9161a84804808015c10016d4811408044c9007be4806e082aea50004f0807008003c7667bf0808631922c002208abf410000c0802008000079c4000801c0800de533e328803c03a170009208345d3000094809001f0e401188eee34040812da7c0018,
  0x800aeda786348012026b88006c0320e0034202434403f0a994e4002208003e50049f88012080721700057c80d2080831b000d50802a47ea7c000e128b000016080247d02457c8014080285102559480040853d5f00009c80540800337005cac804a0b4158000608081890002b4800c08002bd010d9c800a080116f0757b0801208f74a700005480066fc30000500800c5b001e20801c030a38008cc8c690024004def0017204116c0054080495500033c80060caed8000e1ebfb40058080011908001cf048fe5002008004d5870d64806a0802cb70004f880020801c2b005e24801c080023b00f6e4805c3d5e14005e049f680014984ac000040337c8000c08886000c6080446f0007ec8006080077900220880060802a2f0797ac80780800ae5228e04806886fd8c00a6080002f08000ad0b7b110078040380001e16bf0c002c0800b8900d9fc80222cc9e80182,
  0x287b0800320800dcd03aa2c800c080024b0109b480be97329000788b1640001e0c768c001208017330043208002087b6730000648046080035b5eda308066080954b0009cc801a0da8f001240252d800200801a11002c18800a08028ed090c9c8048b0adbc00720801159002040805c5fc968009a030c2402d0222e04003224ffb00054080ff0d0003f880460801b2f0279b481ce0ce40000c008025b100af8081560806caf0146ac80140801b6500aebc803008001eb3f8174801208015171b8708805a080013304e05c80160f04f80012080058f2d38f4804809258c0024080386f00b814800e081544f001730804208002830239b4801e0806a910029f0801e08528fb00016c80360839e0b0000988030080062f1ca27880180807fc9000ab88004070e30005a1f9614003203f608001808307f1000968800c0a1dfab00001080a80800fef005f80804e080004308339c80580484d4002c,
  0x800427b93e8c807208377510005408020080240b000b80800a195aa400c208014a1071a58801e083bfb10001dc81c60803a670143a0808a080078b00e1b4802c0489bc001208220ed0000b0801cc1441800c005bb7800c80801b6b0019d880120addf400ee0806f4d002d488068080364d0005a8800a0800f0b001ca48008022ccc003419ef840060080006702472c80b46f21fc005408002231753748222080d62d00808881820f375400540810229005a4c80c401bec4003208014e7004dc08060081cc97000280804e1c282c002e08f988005a16d094000808008dd01103c802e2239c800060a63bc900000c817a081c019000cd880061c43ac002c080c6b30001248076100d8802d208090b9003acc808a0c58a00066940954004e0800295c94e38803435343000b60802ac500a69c80ba0800c61016d50807008001750e59b080485756400036080014b1205c48096,
  0xcbfd000080825a2f000ee080100800a63040d40806013c500003c214f6800061fb9cc005a0206e8000229effc002a08012d1009670801c1ae03800b608477e900004c807208182c500009880160a6374000c08063c5010944809208000250800067117f8100220f180c003005c5440020080941300031c868e080191b0016808008a7129000400802fd100063080c86771a00198080149900a0f08004057e88005408099910001808002080327b0006f4800a830ec8002c0817e33000170802808004e104bcc080c608075eb000dec802a08030d1000f60804a08000b308003d701809500360806697005fe0801008002bd3e034080420803c3500069c80420a5618016a2881fc004208ac200088080269f0bd6308042080f265000c6c801e080217d002df0802a5e4934002a32bfc8003808010730a6748802a0803fbf0005cc806c080026b006914806465db64013a08005b30a199082b6,
  0x8005270156d88050080f269005ae88018086a837000058811a08010bb166b74807208020e30f57b0806c2f72c8004e0826a350000648022080052f0ed40880c60dea7400600800d870f393c803ec0cd3001209d51f0001008013ed014c1080420802221002184808446be4c006008000e9026b2c816854a47c01dc02cadc00b208020a1000eb880ec08017b9004b20807e0e989c01a20bc6a0006e1055bc004609f2e8006c080004fb938e0800e08043f900073c803a080b705003150801a22b4fc00420800ce30062188042080098919dcb4800ac172800098081aa07000b5080300cb750000a0805b190067d480e608001252c5ab0801c08053fb000b8880aa91294c017808091850009cc80180800ed1001ddc8056080bfe1000e1885fe0a0099b00000c80aa0801337002278800418e3a000440800251017728805e4fb8f4005a1e5cb8000808000fb02aae880120800683003b9c8022,
  0x2774e0001c06757800b00264b800d80583d807ae080af2700021c801e080002b05a3c080184abe900030dbab9000780846e370000c08006080011501b1a48002023a50001e0801f7502290c800a1b17a000440802309031c7880040800bb986f670801a04931c001e13ada0001008010033dd0408006080051700fa8c803009c42c0038080049300b7ec801c0f51b4003208019490035f8806a034e84001a0808ebd002ec0800a0805d5500078c80560800151051400801609ea3c006279f81000a008029bf0b57708398960320001e08006fd00b0a4800a08390950002d08018279ea00054337698003208025310012448060193bac003a08240d70002a0807a08163990009a480580803be100381c800601b4500006cd115400860e32a802a4332850021808136c90038e0805e04dd6c00740807e670010f4801c080236b0044948006,
  0x8021410015f4807871fb9c002802ae04000c080008906bc3480662b5d20000e8d9e6c003603d138006008000f1080055d019199001608001fd0176c48014082b8550000648030080187d0c872c802e654f48003619197c0024080121d0403a4808601dbb800c0080417b0490e880d00800f4300f22880ea08019331236b481341dd3dc00720801675015b38827a0800c830498b483800805e0d01546c80120805cbf0009708082080484701f8e4800642636000020fb4640022391ba8006c6f9cc0000c0dc428002c01c330002e080762d00b67c80247ea20c005c01ccac003001c5ac001c080050954344480500b3a7c00223ede58004408008710037f0800c31b268001007cbd8001a01d80c0060059a74002201cc80010a0815cb9000104800c9a615c0016518118007e0801c190fffb480480800199080097100a465003e,
  0x8001372033a0802a080018500caa4809208001bb6a3808800a11bb2400440800fd902d37c80100801ff3009e1c8030081e8b30009b4804e0de3f001100223f004c20804d33002594837008190970000b4801e0b60d0002c0629680004325c50005c0a64c80028092748000803cb9800600f52b8004608349c0012083daad000198800c0801a2d192c9080180825753000540801a75d504000608001675afa0080220988d4002601ca90004c0803acd0343388068080669b019358800c1c6d5000be0809ef9000b4c800ea32f9800f60801edd077e9c801808111ad000674802e7763a000080c40100078068b60008208046c90129fc80f20800a97042de88618059bd8000408032f30741c0801808001a363a770804e0a044c000c5d1be4002419efb40018080035f08004e1004825004e258d980018081bf29000a988078a878180092,
  0x94591c001610db80001a1a767c003607e820000608121eb0003dc800c08000670385cc8022080164503bdd8801808a49fb00001881260806c65001074805012cc740058080074514292c81b021192c003e08016bd034eb08004078be800780801c1300ce58801408005155bd8f080180804b8500568080060801faf00bda4805a0800a61a36f408048080089f06455082a60b61f40064083742100024c80c8048a7c00cc080043f006164804814c70401a808014b104c344809c02c97c000808000c1079744801c081964900120c801421abec00045aecc4003208003135dd0008010024ae0003008f280005402b6c8002a08027b900582c824201be0000be021a14007408005511180fc813802c9d4005e066c90009e06f8a4001ebbab28002a0341ec0004060a140050080052701391c809a12f498003c0801a6b0837308078,
  0x80238f001ad0806e024ebc005e08dd881000048807e4aeecc0056082bf69000410801c0ea7f80066080207d000924801208027e3005bf880182b35780044080064d0a4330800c020098014845d2d800c203f57406543a4234004c2b61dc003008059210010ec800e4aed98001c127230009008006fda22910805a08004931e2c1c80da0c5ae8000c77a590001c4e2ad8005a5341bc00320800e350903408006395dbc002a0800067198f20802a0d79e4001601f7a0001e0e450400600800bdd0cdadc800c0404f4002a0810a33000138806c0800295b2a0a08044028d48002a2a8fa4006a08000610fcc9080060802b3d09dbb480540a0b78900000c80ae0800a130544e08024564eb801100800a9319214880120801fe70012ec80880800827018864865a0802c93002fd080200802e3f001250800c0800905001d188004080db31001f508002,
  0x1a3b4c0030080236b0218a480120667b8000a080a3010003248032080026b53c480800a591cfc00420800191091728808a0800283022eb480f802236c005a08022630028f08174080019942b528830c0794b0000608010c9024f4c803c0241f400420e3fc8000403a320000c08004e114abb8800c2ab850000208066f500121480880802e9d071ebc802a0801b55003a6880bcb751b000a2095456700001c80e20800463065898801808005950064f8803e60f91c00b8137c040186080090511c8208006097b21700000c8026080018501fcb88016080143b1f55ac802612afd0003408008f512b7a880500803899019af880c408008e1006180802c05e298000a080ee6700078c80aeade7e8006e0815af3001bd481307d5b9c03140805ad3000d34813e3a0088002801cf08001a3ab76c006406858c000e042050009c0a619800220870fc0042,
  0x11af74001e0800283184090804c4fa5c8004a080c9bf000cc4800a4136d000260806d3f0132a4803c06c82c00d0080161500444c82ac080055d02c004821802945c00dc702f84001a08009710132e8801208032ad02e7548010080326b000e7c807a0dd2c00012a381f4006a0312d80096080253100315c804e080079d0e5200803e0805d170009ac802e0800bb9044b38800c0db690001a086689f00002c813c08ffdc00ce0808939011fa880040800c89011c40801e3527f4000808005931bcf8c80960a3772d00000880120811aa10010f4802a69bc9001781fa82001b8080169f008c308298514440003008010fd2bdd608090087e3550000c080120800985035c9480aa21f028001c029e5002580801afb0862e080020547ac000c08064c10006ec8042027c40002a0a1c8c002453aa24002a038bd00012131254000634d1200012,
  0x21fb9c001208004fd04bb388036,
]

theorem S0 : RSFrame.seg 52065233000000 52065233997554 0x410410410110504514414514114514514514514514515545514510555514554515555504515555554555554554514515555554555554514514511514554514555554515515514555554515555555555555555555514455555555555554455554555515554455554555554555515555515555555555555515555414554554511555555554554555555555555515515555554555155555455514555154555555555515555555554555555514555555415555554514515514555555555554554455555515515554555554555555555555514555515555555555555554515515554515545555555554555555554555555555554455515554515555514555555555555555555555555555555555555515555555555555515555554555554555555555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555554555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065232991808 0x0 D0 8088 = true := by decide +kernel

theorem F : RSFrame.finOK 52065233000000 52065234000000 52065233997554 0x410410410110504514414514114514514514514514515545514510555514554515555504515555554555554554514515555554555554514514511514554514555554515515514555554515555555555555555555514455555555555554455554555515554455554555554555515555515555555555555515555414554554511555555554554555555555555515515555554555155555455514555154555555555515555555554555555514555555415555554514515514555555555554554455555515515554555554555555555555514555515555555555555554515515554515545555555554555555554555555555554455515554515555514555555555555555555555555555555555555515555555555555515555554555554555555555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555554555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065233 * 1000000 ≤ n → n < 52065234 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065233000000 52065232991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065233 <= b) (hhi : b < 52065234) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065233 52065234 RSData.cov b hb hlo hhi
