-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999743
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:46:00.120324+00:00
-- url     : https://prove2.me/submissions/45cbf0b6-cf04-4779-9fe0-6ed64f6b1e7d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999743. Every even n in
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
  0x89331d000020809402c478003c08000490800419134101004408034ff000e38804603986400b608003293c638080580800239080024b025171000234508c000c080a5a30069bc8022244c50001e03c39c00020601d0000469cd0800560801949017e6c803c081300f00260c80483a274c002e08008f5313f68803c4f9320005c080d27f005438838e0800cb902ccf4808a0814783003a3880600803029000b5880ae08020fb0122ac83a808000614bee74804a080357d007b88802a08002591b2e34800a080018508001b7083a910036095f7c00380806be10002448004080340f022e9c80260807e610130a080660800e57001454805870737c001a081f5790000d0800c08012bf017d6880403eda380012c22f44003cdbd0ec00268a97100036856f0c001e080077300a288803c5cc0f00036080011508001c908a095001e08029d501c618804608002d707eb4c805c08013af012124808e0800b034a4ac8803e080277f001e5c956a,
  0x80991f00066080da0802acd08e9048064080015100f6cc802607caa800b4078890007003efd0012209bc5db000014826e0800e7d005970806e2279fc001c02628c009e1d44a00082080002f080029307ff8d00b4aaa7a40032080154900193080163e79840036080fb170003d8807408001d308fe30804608001a3080033d0157d500f8080240b02c26480540a906c010008018df004a0481d6080006d60cdc0807e2730a402040839199000334806608067310095f080fa0800cc75eed44803e08809a70001008100080335b004b00801408006a30552f880460800427025cec80020802b7b0008688028ccdc6800320803983000c74801c52ecfc00480803ec30072cc80022cc4f80046080086900270c803c0808f4b00048c801e080008915d75882ea59aa2400ae28c2e8045402487000380800b5d0070c0803408046f90009d88012031c14000202215000300800a81003ef0801e18cab400ba,
  0x80041bb10828804801bb58006208003df003f34803664056800041a733000060809b77001a6480240211ec0018080244d002cdc8054095e18500000c8048083f0401b098ec1402ea25f6a00060088164300016081a8921ff000aa080060d007b94804608001e70317d0808419dfe8001808004e14dfa488018292de800960e37540020024824008e0811fab003900806c127848002c0217900012083794300022c80b45e59c4007808001e701c1bc80640800049080022d10e06d001a120e48000c080011530e440803c0800097050de88118080025f09ce28805408000b54fe9f0806c0800e5907054880420aad6c01400431ec01420801f3901b3f0817a4e07a40186d9581001c208027c50009e48048080018501a16c8014080247f053c14802808006fd5939048062080184d0059c0804208889a30000448030096c7400660ca310003c0800829132308801c,
  0x8013d908f0e88044396490001808021af0020c080c6080059f00a85c8142080aa57002cd081c2080a85f00174c81020264a801f40715c000040801915033fd880380c4c48000a0802033004c2c809e0b41a8000608002e724cacc8094082dfa30006b48012274020000808002f9007910806a5c77d4003c0800925750b4c802661dae800d0080269f03fb8880200800e35002b88803a08003358704ec8026989318002408167410001f08006034ae4008a080161b0618108156636104010c0812c77000774817c0895b4018608002a50216b880de045664004608000430a91a080dab5808c0048544214000412561c004408003550f27a4800a0257b8001e08011810a2b948012080036d011b98801e0801b47005c1c805a0a6338002608015c500169c8054080015d088f3c80a008005d528f1ac805aca9ec00102080623b00891c8002080d95100059880ca3cb6640006,
  0x1eeebc04681f84d4003e090865b000010802a082830f0002fc801cd75644000c1eb9f4001a6ddff8005a03fc6400a0084543100021c8090061d0400080801f510027a48012081399700023080480801b7f00178080a619e71401942c11e4020a0806929011c0880100809e8700df98800c0803ec50087c080020b9759d000004801e4a378000460804b1301f8848044081efcb0001b4800a08001f770c66880483c9438006e0801d390013cc8240061864015c0821c530001dc8060080012508001fd027ae5000408003d10055bc80cc09b4b400020807baf0097f0803a08f7e40012080631d00f4388014080311905e97081180800125418b60800e08011fb0fb33c8040082b8470002dc801e0800517009168802a086cf400200b89a89000004800a13a760004261acdc0036081a0a100093080a808005270f1fe0809e13af5400400826b5700018c8138082e115000114804e0812a0f0002e88030,
  0x8001df4eb6488030366ad80088043998003e08025f7003e4480ae0800aa90c6a608042213d240058094a1c003208001bb0a176881304a2de8007a081a915000b7480ba0800373287800806c080048b0b3b588046035934002a04ea9800300814053000be8800209b71c006408000491838648012357d680048798768014010f3880486080033d01d75c814a434e4800603ad5d8007204422400040801a510046a4803208177b3000328802e0a566c000c08001c101a8ec80120807edf0013e080ae08631610000cc803e60e1580028080046379b7688044043ab0001014ccd0005a0811ca700267c803c1797fc0090913104001e08024430024a8806e08007ed0a3a8c801e08001610800371029e1100667dd4ac002e080a64b0029b8807808001670126d880180806e9500088880300817a0b0002b8802408009a31a10c0801801adf0009608018eb0009b480b4,
  0x8342d1000784801208002e32398788178222408000608094b50013d4802c0800377028814802413439c002e01bc60004456ef18007c08000c50dab2080d24c113c002608036e9018d30801208039bb05f06c807038bfbc0224020a74025c08017b3001704800801c37c0022080138b00d218806c08002950ab48080440804d9b01c68880b80832f630001f880ce081215d0000dc80700895cb70000cc8042c2515800660de0e4005a2f7768001852a928003848c7b800520887de7000024803208d160000683249c0042080cd81007ab080785a8ba00028080353b0016b080860803275000a0c817e080023909733881562fee54025a0b92d8006a081f421000564802008009f700223c803003154c00220803b9b006150803c08091c90013c8818604479c00504cf82c004208047890024b8801208952c30000ac8018084f5d700007c805208000a36daaf08014,
  0x17ca34005a4550e0002840113000b00802eb10052d0803408002e7009dc880600801c730054488002083ce690001f48004a93ee4000808039a106533c801e08005290e9410801c08064a30135d88044d620d0001e081dc2100130c803c08010930dbcc4806a5e7bc800300803daf00bb388092081b14b00010c80280803fbf036534803e020f08005a099bec0064080003d593a6c813e03e0a0005c0800517007058850a0803ae1000e9c807c080538702b08c8036035a3002184e13c0004c08010f1001158800881d1d80078080018d041c68803c02623000465ac534000e080058100ed68803433cae0007e038b44000e081bd7b000268801e08083a7000494800a08008c31d1eb8801e01f8fc001a0801999000988801e2bb254000a08068170026e880264cd10400d20800ddb003f6880c43c1b0000e408026dd0068e880920cdca6700000480e217a450028a,
  0x399ae800ee09ae0c014c080163300124c800c0621340004080098993cdec806e0447980036b7700c00c6392bf00082080099b004f74800808031c70006ac804c5028cc0092080d2610058c0803a0801609120bac81560b45a00030044dc002d60804f25022f8c824e08074a70003688060514f780016080274d0b8a3480b029c6140072026a68006608172070000a4806a08052c90152e880800808fef000508802a0824f5500008c803a08003f100e0a0804ab5f7e4004e050410001c08004550290e880020818d1f0001f48028080001d08000b323d175002a15b130000c080004908004c706769900560805045005c6c8052080159b00307880140800065080006d04b4c1404222201c000a0800ab5001b78800e5febf40066c5e4c00012034ccc0034025974001402ef3c0094080eec00068e108806ce1880bc0004080041909e4b480421c4c10000e,
  0x805e31012734806017d9bc00f008953c0072080013908001cf04a11100de5b1a9400701f45440042192570015609d404007a08029a1054ef080700800c3100ff30803805f14000303e49e00034080011b00ceb8806c080085d040c2080140818de70013588018088a8570000688190070e48001aca28540340080009d39caec81ca150e2000240802b13009098802e0800133354e048068083e62300007c801e08000bf19243080c4023208005c02f6b0004c090d8e1000048802c08000df0800377024f8101aa080010d0d241c80161f950000845a57d800262f653400160800607081180812808c83000220807e2900027c80020822d09000dd88012080204702a0048034b48c1c006e080230b01e98080e20803d2d02f6ac800c08012fd0377ac819208000e36487808380070a800018037e5000100800119017070801202124c002a07d7a8000e08024790502048012,
  0x7d1eb8004a398cfc002eb0f5f800540800a6f02b80080244769280038080122b0f57388018043e980006080736100050c803c08167d700055480545e62ec002808678dd00017482de0800dc70b0c608030080253d003e8080460827b3300030c807a080751f000200800608005db02c8648042080115f001570809023a6d0000a74019c011a01b6480044080013dd0f28081c6026de400920803a63019b1080665e5704002869b2d400fe0802bbd000c2880180d19c800c4048000015e08017b32a33dc8078080c27b000cc480a008000c581696c8092079e5001723ae9cc003c0800175093f6c80021e26b0002808003fd0078c080d8180e1002ae08014752cf65480403b57dc00d4084d2850003348046080030100d980802a0802f75000534806c3f03cc00080803bcb0008148024b77a54002e080018d06a860800208006ad016d54801c06d7f40008,
  0x80bd4f0001cc80120800fa10607a0806aad7d2c00500898a7300001c8072029a08015a08003df03074480b00ca9f40036ac413802520816340016080e1fd000438806c0813e8f0017a0800614e3ec00080800b65008a948058844dc4004e08001b10a0b78810a08027a7021e248036a5899800460805411000c0c807e0889c4b000030800e080047f004bec8046080232f000c488278251cc80108080678501e6e8812008047cb02cdc881ae0800a7b01bbf4801e08726d9000030804409bed8000a0801a1700210c801e021c7800140804e8500041080180830c830001c08004092beff000018802a0251ac001401d86c0046037f50013821c6c001640a6bb80024032e3000540801c45004d3880420764ec009a080397d000810801e0802225000e6480d40830c470002bc81cc03adf40090063b7c01f80851ca10000cc806608002a161762880085e5cc80028,
  0x8597050001f480c60801499007e0880340801ca30a6fe0807808001af03f57081020824c3b00018c80600899ec9000054803601bcc0003874c830003c0804a3900b4388046081b29f001e9c806005bfa400b40802a0100594c81ac08001b700b5dc800a080065b006498827281e984001c0804d5900132c8006a941f0000c0800ef9008a488002080fdb7001f3c802a5bc3a00030086a10500004080640800283191598801a468a0400825261400302092c9c02aace1828000e0804a8103cfd480063e774000540441e8000a080dc4900192c801a0800935002b7080b8038b20001e0804c1500839480260d01c8000a0800dcd002b74803e268048001c08007b5010470800c08000c70800209130069404a089fc5b00001c81d843470c011c080156705cb3c804c0512ac003208011454c6d0080a01827c000e0067000003c0801f7b0538e8800a08025f700180c80301524b40008,
  0x811507001a40802c12060800b82eb708005a083c66100033c836c04202400c6072120000c08017e1007a88803808f4f8001e08001510397c480660800c89002d70801c08004637f9ab883b00801b59004eb8800a44f844000e0800abd003748802e08077b3001b84802c080b39b0022b480160800ffb421a588044209420001e0326d400100805bb102471480060800059bd68e8808c9460600046244f14005c02dd9400061d57b0007e08008e903c214809608108eb00063880902487280310a327980050082e77b0007e8802e023c7c000608020510026a08014080568900281880100801e130ea49880140804973000410807010c410022449077802e210001330415c480a2080060d16c9c0802a08001fd544ed4804e080139f3cca30802808039cd004380800e0801c4f063bd480dc62d09c0030094f44000608150910033c0800c827b98004808023f30026288062,
  0x8f0fc00940745ec00f2080094916c600801c3f6d38002a8b48a4002a216960007a0809b350039f4802208bf039000018802408038e10237608024080017f014b68802c3ddf00001e089a84f00007480ee024af8013408001016bd280801c08013c30021a880060b6c040024cde9fc0002080164f000e90802a10f3cc0076b5d6d00024150d9800920e947c00100ddcac005a042f90005abfd5c4002023a0ec00d0080134300155484b82e6804000608000290589608022080cd1f0071f4801e058e60000201cc3c003004a56c00360803d0d0071f080ee5796e400180f9da400780293dc000e08006a3002b8880d2cf0d6c00420800059080013d0297d100947b7e48008452d2e0003c0800fd3035718800e08132a10013cc808e084389d0002d080780802c0f060900807a4521d40096378da000d0,
  0x8000c107f7d08014080830b00303880066f207400420803cf1016af88036080806500ea0480e208024d90008e881105ce828020402306000606d9c6001da0800eb1082db480108f7174003c074c7c0024080026b02646c804808000b508001bb136a1d0050056b64007e36f320004814c3f000763738e40036084ed8700004880f2080654d004bbc807e0801b6b00449880520802d07000894804208008690f4b308038080396b006ac080460a06ec001e080017b01933881320809e8100c33c84585daf1c006c08cd5c0040032454008608025f9003e00807c0e9c58003c0800b6f014d30800c0231a8001a5e225c005223c6a0001a794234002e080056500831080360815c8f0000fc809c0805563000ef4802c0804c5700863c805a49a32000d6080179f02577c80144eae7400160800665084ba0803808017f5129a3080a8080346d02bb20834812a9f00282,
  0x85d39100004881440800859005a908056332a14000408002e30a4814805008041e7000d7c8112080366d0195a880e41b0b70024808001af03f880806a01cd7c001408025ab001144805e080c5c30008b8807e0b32a4001815489c004a3e8b28000c083bd890005f080360ce7140010d59c2400440803637040c2480b408013eb001ef4801e080ceed001558802e111f2400180810583000f2480021f8c68005208000c70129fc80201ff10c00240800071247d2c8054a4a38c00d208021e901745083a608c04c03365538180054080017508002830545d100088debc0007009c060000e082b31900055c8034080006508000c702934d00180803067023e2c80bc0807e9d000854800c076c24000a0548e80044034400000adac2140066084d6fb000060809206f194006408036ad0720248078080006d05dffc800e047c68004002dd08000e1e6ee4002e,
  0x80036d1a173480221b130800605afa08004808003cb08004b100e539000e7bd03c0018080031d080057700847d005216e79800140800335016fd0809a08005ad002acc80240800257140a3c8026616a38003c080224b01d3b080dc0800be9038d48816406e83000a608003a900fb04807a0a54f0011e03b1e401940801ea104f7448210046c6c003424f35400120800599014fa080ae0b5d1c0078bf625c024008090c500111c800c080015b04acc48002023c1800062aef2c000c08c9aa3000044800a318480008a083b8f100003c80840808e7f000f9c801a080151700341080480ba860011a10e1ac02e20800b3f0014c8800c02ef70001608017bf00110480601cbbdc003208008bd156940803a0db9e40060c14b140008039c2c003001dbdc002808068710026ac80da080047f01778881741b229000cc080124729d598806c1b51400034,
  0x8058df0003c080200802f0b01be80800a08015670026dc80020342c8005e08001c9038c94801a0803aa500c84880460800cbb00360c8006080149f2efc2080ea0800095080009706053500e608018d10018408006083e0590001048214080413303045c80e60804e19002fc0804e0800a8100ca9480fc080ede5002adc841258f8d8001e084638d00006c800e724bd0000408008bd06304880020886fc003a0801f01001650801e0806a91009924804206e7900098063c40004008013f30681c0801a0800301009efc80483f48a4002408066730009ac808e5da18800800812ac1000148848a023eec000e08015f7000f088012080044f127dcc800a08054f700ea90805c080178d1e2ab88022080683b000b1c808c06d7ec000a881898002a080043f01494c800c08002590074c480ce08002f9008680802408037c9011a68825c103f80002c08006ad6e8618803a08002336ec9f480a2080049300723080f80800083080033b02eb81000a0800c9d00288c8008,
  0x80bb5b000d1080c40800727004f08817c080157f03d7f0800679e4dc0012086e5f700004080128136d4000c0a2ac4002e0802dd3041628800cb2b330001e080007f174f6c805c6d42840048023fec00c4080034755691480360485e8001208010a32a5ed48012ad38b00026080024b00af54800a1d6790005c0873e71000028800c080065b109a20804607eabc00a8193d7c02f00800ad900480480f00304f4000c08417650000ac840e86e37000300801ab91dcdb080042a1158001803d218003e0803bd701f70c800408008e1017c1c80aa7f4260000a08046df0051b480180800c070264cc80960802e93015f30801408a6fb5000088800c08004ff0091f080a008c370003c74641803b604abb401982a8fbc011208df4800b4080001d0ab930802008015c50012b081b4083aaf3000078802608005cb088c7c80540ccacc000a292da00030,
  0xa8f858008a08002e717055c808c0d361c000c08021f1000aac80286fd0a40038081746b0022ac802a080dd9b0008c080345d93d801340803d7306095086a20cd4a4004808003e502687c804e08001cd7b8000801607407c006e4bcff8005408007eb35fdd0800a531d740060079dc40054080335f0041c480261c69d8000a01adfc0048080c491000eac806e0805c4d0014d88024080224f00e9c080700845a0000606e46c000e058f7800481d5978004081ba18000605fc4c0036080481900471080600800b1142dc508090082d8e9000090802a265b9c00320800ddb0031d88076a95fb400180800ce3006d4480fc08015830010bc803008004690b6afc800c310cec0006a1d600001e2c651400aad42510007208071cb01b6f480e20802681007e188026080018d841bf4808e1202a0021004824003b60826581000afc8072,
  0x10ea88002e01d19c0012025a280002db11d40036080077908546880ae0e5b4c008e08002a50074a08044081fc8700071880ac139080002608033c1005c74801e083fa99000068802a0850a310001fc8030080374f01109c8016245f58000e09629c0006080b58700187080221a7e340092056678001e0835ca70004f4802808023f3000a448042392cb800aa24e974005e080b119004d888006080ed2f000744803c2ae8ec00b4080022d044afc80c60804a5d011e508246082c0090001a481d40800d0331e384803e0800175107fc080ac027bb8000812f7780048082cd6d00009880282a9198007a08000b3048b2c80a8064a0c007e080107925c8c880cc08042190390a0807604a0c4003c0800751120ffc802c099964001e080021d1ba6188018081daf70011d88006080326f015b1480400888e6100008480148c8d8c0036643f180070080052f0f34388030,
  0x80202d001b9c8018dd145c000608008e9016ab880480817f4b0026e8804e028a0400840814425001a0480ae1767a80006589e54000224f1d8006c08052a500a55083b405fd8800900801073001af8803c0801f3911a590800a26586c0024080085f6041ac803205df5000280805bf30008a08078b78430011a4ffe8400660ecaf0000c080383303d128801a08000c508001370a8c1500280800761009ccc803008087c7000324800e08023ef000c38803a080051b006144805c0cd94e900000480a802905400ca0803853001d28801421e860008e0802735007f2c801e0800e3b00e658801808017e90f5ad8805c149ba0003a080008b08000955a7e0d014008006a3999ed4804c08004ff086ab48198082400100023480e450a5dc00c63d197000a414d78800300ffa280036082075500014c80d2080cbc3003088807e080045d1e788c805e0800ae504afa0802c08020330596a8814e08013570017f48272,
  0x33004005e0800b47061c8080146e4b08009a02b56c05d2080bfe3000980800c085cd250000288022197d0c00540810a4b00234c801e0805c7d0051c080503ddae000340800101032898806808019c702f488818a08260090000cc802444fae4005a0801cf9000b58801a08040f700364c805e2e5fa8003c080c14900033080240800fe914728880020a9604001e080a5850003b8801e17917c00c6080066502102080460800295022ac4804867b0840098032594005a4d4e20050a0c085c0030075d7c003408badc0018020244004a08000c10800305027d0100101b95a000740800683078b08800a35379c003809c6cb500001480a20801139000f1080a208023c500bb648258084a77d00005c801c08008bf0240fc8012080010d048c60800808013071a5490800402539800780800a49028248803008001c9027a38801808000a321124880380803bd100ca5880220802a83000dbc8018,
  0x836c4006e080020900afd881ea0414e4009c0804121007eb480020809a2500e3a880220aca040014084a9290000a4834205feb800a6c9cc0c001408000ef06dfdc800a08009770f71a08044083383f000328802a08234d1000224809a0826c93000090803801dde000780800469003fd08006020a1c003a49df100048088fe0001e0227f4000c08410a1000054802a31d7780092901c9403360abfe650000088082080008b06b06480080824a330003d480280803119006f548090080154900252c80188cb854002c062a2c001208000d3060608801608069890014c480604a6cdc003c637d64007e0802ee70790988036b54d3c00360800a7b002b80803c0803cb501a4a8804808000ad064c988054091d3e900003080aa03b1f400f401bcfc003e0805c390021688042080178d046ba480640800d01007b0c801e0800c7700e010801808618a3000120800e05284c0084,
  0x80254b000bec801c02e494002a08002dd080059f00ece9003808033fd017b888018c560f8002e080c3b50001a480d208006f1a1dee8808a0c96b4000c08055ed0003fc80088aa57c001608136330004b0800c080201100079880320803a1300163c8046080042d005b088006022a7c0084080060d008034800c096cb4003e080326b003740800408137c5003828803c0801073080f40801e78836400540800ceb003d14859c083e7e300009480ea0800d0100a15080160ca8e400364ba9980014d8c3b000281d28c0002a08012df0ee94480720801c27062ad880421000025a821cc801e0802065011e68800c027f300012394464000c080206914aa7480aa03be60004208005db00496480c00801e1701a644805e08000ef06d0e0801a2207cc001c7a6e5c006e2bd918003408000d308241080020800757003b2c801c080007f08001010487ed000e08000c708000e981ad49001c0834c6d0007e080300a014000de,
  0x2a7a00042080685700d804801c03204c000608001c911d018803c0800b6f2d19208026080b0e100014c800643fac8000c08349a50007d0803a0960f51000024801a080481d00c398805a0801345001a148040afcb3c004208020ef0143d0806089d2d0021e07b3ec01ea47634002960b8ae400540272ec01fe08010250012b0802e0800841dd6c94801a08005fb006c20802203db9c001413e53c00220800fbb012ab0806008026dd000e70801a08007c3006e3c808a71a938008e02961c0002080152b1ef3c88066021e3c001c080de6d00333c804408007e10309bc8004211ee40018834234003c080086902f04c80180800b510b736c806e080010f0ca3c0801008924d3000060802a08997c00780f5244000e0806ebf004dc0801cd6d3e8012c5df690003207cebc053a080164f0a2b98807c080ba610004e0801a08034bb08a304802208016251109588032,
  0x8003b9016b4880c8080045d00efd8809008025810356a881b40803f370005a080a402e538027025ede80004080006b527bb08006180001d2e9aac80ea42e1300032082e5cd00090480a0086a4c90000248078023d6c0012c0f648003e288bfc004e1223c002265730b4001208035ef00051080020800de500259480040804b6d003ef48026081c4ab0000e88024080003d3a4650805209d04400d231ee5800020805d050011d48012100001d9e1ec08048038dd0006a08023330053048266360d1001aa4bb2cc00420800a99066cc8807608cd9c000c080830b0025ec8096080f9310032888018081f29b0012d8806608003d11114448018700fec001e0800aed002a6080240860d25000078804a080134f00515c800a08034af0010b0803207724c00120233f800642291a000c8145fd001fc0800013142ff880300902563000018809608005fb002a0c80380652e4001e,
  0x17d6b0000c01de18009401b630004e034cec006c08008ef052554806841071401360801ab901f500834a0800679022cdc82a46e38a4003c08001f70eb53c801e08001bb0c0f308098ca484000120370dc007603e3d0005a0806539002f04805c0819819001bbc80161a6118000808015bb03c7a8801208006830224a4802408010fd000f44801008000ad02cc0480022448c8001e080346d00313c800c081710d00067480180803029002be48072248710004cdb8da8013208017b906c5dc805002c0e4003c080022301068480a61cbc9001a4ce5f6801b001f96802a02288e8000e133ec4000c08004bd3233a4801208001cf03bdb0802a02141c000a08020470b7b88800802caf800360867eb50000a4801208006d901f798801c1cf71000380802dd30005c0800408ee48003246719400160ac87800020802db30023548076,
  0x800191080020b00dc15007202a9f00044141218007e12a16c00be09b2b000b6148dcc009066d204005814c304000ca37934001829d06c000c044ebc000c08a236b000024800608933c500003080020f18ec005e08000a756ae70801a01c7b4044a04020800c00801ab1022ee8803608013ff00103480280812be300045c802608359c300010080ac08004270173288024079c20000c08013430ee008801251444c001808001c908001f30b3d8500cc97ed14002a080017b06cc78807a0800cb50058c4803408028f700057c8024080109d004ca4803c16c1dc00840801afb004e3c8024080262900a31480420802303000918804e01ac040050038ec4001003777c004a08001f3015058801c0800377018510803c08495cb000168803c0801ac903480080120a7e45900000c800ed77dc000880a86900014080094909c5f88042080046307b16c80580804d2f00090c8032,
  0x80319103b77080222598b4002a081edeb000cd8805608020330142e480940816a5f00024c8002080007f080013d12278100120800ab53fde74803422f704000e080109d0200788060978e98001c08000430421e0803608001eb03ddac80081e17fc00960802a0102cc1880b408008dd084350806c2df908014a79ec34019208091c90008c08142080e58500024c81020800fd30c604881ee66b4ac0018070f84003408028c1010284800c08006a100453c80140807beb010b14804c0800239021c0c806008047ed00c474801e0800407ab05d0803c08133d90000d8808c080a175001a60802408000c108005a702be5900460804bf700ddf48030080a9bb000abc802408046b100c9e4800e01b838003408008bf5f29e0805c8eeb78006c080102b0050508004389e98005008008412b91a880069499540142179b380038082e3d90000b8819e080028102ea6c827c03a9fc00de13e9f80034312a50003e14d7fc0010,
  0x808911004a9c801608044590094b0801a031864005e080047f07b60080200800943015340805a38d134000408025cf00231c8144608f04001a0a173800220a3527d00000c801414016400249192640006080026b028598803c093d18300001080240ab7e800ac080ace70003f08188080dbcd000b60825208018b900974c81f86c4214014a02d36802e2080071305756c800a080348b000960804e080159103f6e4800c242dcc001e080063d111930802c08000430466888018ac6528002212a4ac004e2e42f8005408001670176a0803c131f88002408009e333f36080660800ac1032e14806e080b6db000158801c0800a390369c0818e080281b001924800c08002ab080040f005dad00340806e89000354801e813108001e12723c001a0931e2100003880c408001071898108068047660003c080dc49002528800a08004c10c2214803e080078b008d6880b820fd4800a80800199037a888434,
  0x80006708000c5080d0505fa08000c70167388030c68ff80018080071f0022e880820802777005de4807808009ad0045fc8020182864003a02dd50001e25172400140801d9f03bd2c80425708d800361368f4003a08003fd0d73e880180881e8003c031980004408000bf142c2880161125840032d37a0800c4080007f0a06e0802a2bfa64000608003f500ee808014089128006408004eb9a3e308042080025100f2f4802446896c0012081a7010002a08018a37310001e85515c009c0800cbb13a724800c0822ab7000744804e080160f00e77880540800b11001b60802a092b7406f008023e300585c80c60d9f200038090a6ab00001080064a92b4001608000fb01f7888044043c10000c080ffc7000e08806a080020b00ed0c803c3107c4002c0800ce3002ce4800c080038b0427e4802208000a30731e8800edbe71c000c0804091000e5c801c0e3d6c0008,
  0x4a7f803761ddb34002608024b50025a080701b12000134083e0c300026880045e3ef0007e0e11140084080011b01c5fc8026082c89f000440800a0800bfb002c3481740558fc000807228c00189de59c00482650040004080581500180c80c8038d6400d6080637f0003f0806e712dec003006052c001603e98800bc6243500106115e6c025a0caa500036080ae2b00031c819002775c000602e09800740800833019eb080781bfb20006608e0b4008408f1c6300002c804605904000120816df300018c807408009c7761cd480660803857026d68801c080024b011bb08002088b6bd0000648030c6acc4007c0803fe900bafc801e028f08003e0800737080078b002d05000a081a7f50005e8801408013df016e208046087afef00002480080806c7d0123ec802e08a768007e080015b1b7fd480ec080109300391c801c01aa6c0020,
  0x8005f3016720803a09b97c00b408018fd03174c807e0801f0100715880660809f3b0069b48008088990b0000bc802a080aceb009998802208004bd004d04804ad08bc000220805efd00dd94803c08100c100071480260480f80078080021d048788800a08900ad0000b48552038550003e080763f015d1c8028229c44005a0414300090080153d00e8b082ee080089f0045e4801408004e1004a8c805a0800b8901c58880480c1a98000c053d100024036068003408000530409208002add2240016080127d01e9f0801a080030101ee9c8066034790001c042a6800144dd2300018810160000a080850d00090c80780b39c40090080c81100422480140800199034d9c812608021e90f1e988186080fae70004b480ac08028bb065a9c814a0db3f0005408001b700e148801a6482540042080051b076d908018063680000a03a5e4001201f848005c0807c8b00e950803c,
  0x84bdb70003ac8048080adf90002ec800a0801faf0057d8869c1957b0009247c804000a10aa18003608000b30ca10480420801bd70714a880c008005775047f8801a0812ce500166480160804f81001e78801208020ef04e7d4805008086a500028c802408003350525d48006080064d086c908030cd37b0001e036a6400220eaa50000208004fd019f848010baf9b4006e2fedb0002201f95c001a0808bff0011a8807c07ba80006e09118cb00001c8022289f20007e0800805002a248062031220001c08013f900331880261d705c01b00809ff500071c81f82aff2c004c080035911e7ac80120d82d00048077880005a0b5734004e0800bcf219c308084a7884800a40800c61035360801c884ad8009ea8a44400167abbc001b00825f51000060817008028d5000e0080de080015d0800377013445004e066818006a0800a6f00aee4800c882f0c000e,
  0x8023330096c080080309d0001205aecc00460800d8d0b1d8080a4cbdd58006a080283f00402c806e885e6800660800eef6b4c5c80220800373004848806808172bb0003c880b80801eef000af8800c0800a99003ae080800807243000220800a0800e9b08da14801a04275800228973b400bc0a45240186080040f18d0d080120800139b5e2248004080012508001b10853bd000c0822913000cb4809c095c7c005abce9e0000216280c003c031d5c003a0802287000870802c0802e3f0651e880760815c1f00080480d408020290078a4833a08011630296d0819409d9d8002e080085f08008c30024cd000802454400220800b65001488802a080446f00ff0c801a0352f0000c0812b3b000fe8801e08002e776e8ec800a080114700127880140800871003ee0802e0800dff001b848018c00dd4000c145b9c00180804a89008f7c80060803d1f0072c0804404fb8800a61794e4002c080127341845480e4,
  0x3adc80042080085f00be7c8040083b5d500006c8006ca7b9800360800185080046302a0b500120f3d6800180bc568004e5dd17c00420800b1b02755880501164b8004608038530699e4804a0800833001f4880347c48b00012becfa4006608015f7321a80800608016db23a30c803208004d5017570802808003377236c0803c5006b8008408630b90000c0804e2ea25c002008016ed001544805808002cf02bc8c8026a36e08020808014cb001038816e06e304010812dadc003e3de050000a25f2240044070a14001006c81c00300337a400500802ba90290d4801c67a73c040e0801949005760800e0808ef7007574804e163028004e080108500199c80ba080022308004bd01163900300ac0a77000008800c08002f90077e0801201aa14002a2a06f8001cb7df50007a081452100016c810c34d07c00081064a4008e080008b08000df032749403c,
  0xa5c8000121c51b4000a1e5388000e50231c000a438a980008059c180036db98d4004c080163d000f3c80140820c7d0013c48016132ed000a887c4e00050080035b0166c0805208000ad04362c8092080439300d4388028080810d002f288042358d1c0080045fac00c40c50f4011a08000e9251ef8806c63309003746d9838020807c9f8004e08001df0142bc800841423c004208018b9000968804c408d50002a0800737013e2480a8b5bd1400123d6638001e08005e71d1d2c800e03f95000060392d40016080036d0090d8803203c35c008a1bd400008409fad8003c08008db1a5180803001ace000783341f000ba2edecc04320a10a8007e7ababc001002e7ac00360814a4f00015080ea0803eef02fd54803c1d475c001a080a387008ef080be08d60c0026,
  0x80040f8ceacc807006a0a400840943a4100000c801a02ec100016080041b016a1c802c080229d00635c801e08000c708001190f68f1404208005f3005ce4803a080017f08001df0552190014780ef0002a04cb1c008470846400100800ae70b370c80060956e80018233058003e080036db5e60482b23690e8040802c708006a05873400c01b9f54001e68c38800080718e800060800c410146748004081812500009c80c002b0d4008a080321d002ac080b0cbf1200024081d4910019788064080aa71006f90805a080f0e3003e1c800e275c0000060800edb0122b480120283300028a35d80001808022a300441080240800fa3001e1880060800b9b0b531480900802d07055c8c801a080099b005068801e09dfc400420802ea302e83880b213611c0680080042d01423c80240c9f699000004801e0800aab020600801e31598c000c081bf290010f4804825b374004e,
  0x2163c004408001f7cc75f4812c3601b4007008016f900fa44807e037da0000c715638000e08004630068cc803008084910002a48046080edf50010808002082490b001114804075ca44002407b504001a08011c30be780800c080783500855880c0a807580006080035500e6148198080e915001a5c839a1a560800bc10bb0000641fb31801400801073002ee880340812d730013b080140800241766448805e38292c003c0803983014ebc806c4e63fc00380801a05000ee4800c083c7f700008c805a833920005a0800a7b00418c8072080043f374f08805e08018d90158648024423834005a080139f008670803008011ef05eb90804204f2fc003e0800509036f1080460c0fe4002c39dde4006c02c7c4004e5349680018082ebd1000178819008007f70377e8806004fd5803c00807f8d000528814a080002f0ac92c800248cd90001e0810229001ffc8024,
  0x15c34c0066663a78001c08003b9064ce0800e081f7e9000dcc80340818c2b00018c80aa0803cd100e9c8800a082c71f0002f4806c0800115052c44804e0800c83047f408080544c4003b8641c70008c081f75d0000c8800c0d10e0000608002bd0056248064969b7c0066cdfc8000480804bb50383d080320cadcc001002a63c0020054704001c1511dc02fc20b4a40046d4c070009ed05b24000a08026830f6720808c07c8080030080d76b0001d88018080f8470002d8803c08123df000b00800a024b0400c008003730aac6480302d4dc400020802051056a888040080521900208880babd9b1c04b007500c0024063bdc00500802eb7002b8480480805a6700232480060971b00018080018501300080700811e5d0003608032080042d0800577003b2d003cbbfd6c001008007d300cf6c800808057b5002974808401d59c00dcbb08b400fc,
  0x80017f080044500d60d00420805c09000ad0800602083c0004080074b0020f480061a685000de08018850022bc806c08000ad0c2a24802608129070002f0800cc54158005876d598005a346c2c00060800e5701db9882061d53dc0046082310100021080da088ea0b000064804002106c00fe1b21e0020a08038dd0247ac80900817e870009f4800a08001e703eb38805a0802e3300077480180802795002604800e02849800280804c0d0105a880aa08005810099f4808a08002870095608048233e10004c047f58001a080221b138b14815a082af6b0000f08086159184022c08050d50026348194ca67a400220800b9b027cc0801802d8d0001e0803ec90115748032082ab45000130804c080167500457880e0080ab80034080006505247080140805dad00227880300809d610039e88010590058000608006adb72a54800628f9b0005a0809f4300369c811609a3b9300001081b00bb2b000c6,
  0x17618c00d601a238002608aed550000c480060a54700060497470001808005810605c0802a0915dc00d2aa8b38008a080645d0054f4802e0800cb50656288012080ddfb00050480383318d400de080df090025a880168932a4008c082d55d00007c802a081c463000250804e080e0b700451c802e081f2050003a880740800a811c627080b40818ba100128880a80ceaf8023205e11c00f01a4c3c005403cb4c00b003b59400060800b93082a008058965c700018aabf2000320824b6f00007c80660800115316c108018080afbb0003408006116aa400360822d110006c88142080332b0060cc81b061851c008a01f7700110127750003a034ecc004e08068d70011a0803e08006bb011e7c8048d2c11c007008021fb00129c80da22238000ee0817f5f0001a4820613a008001e4f124c002a0b3e48003c0800557003e30804e,
  0x80563300489c801a0800101762650804208068450049048022080163329d5e880de08002bd0182f4800806c0dc05f414c20c001e080116f00a80880640f7650007ec28fd40024080e8370000fc807e08000f1080010f44fbb1002c08004090d8688801814108800520800fef01c3a480260254a80078029468001e08003ad124f84806003d33c0006081eeef000140804011c7c000260c30bc00100b75040014080602300340c801008004a301152c803805af6400dc0802fa5002e2c80120800ec34f2840800e0ba35c00940959ac01b0351cfc019a0221a80010280518002c0e2f30001c084757f00016880e4080108501d610801e0800347042e34803852fa54001c0831faf00006c80488d56ac0038d15fc400a0080005308006d306318d43d80a37ac00060809185001ef08008653200001608003f50059c480080800239033f74801e339a18002a,
  0x8f26bc000c081c39300120c8018081060100531c80060805eaf016788804a08207410014fc8030131c240070022c5c00080801fff000a4c802e080018569f6a88020b885f802020800119080011b01209d00a40827b8300012480a207217802e2c0aa9c009a08004a300471080800801feb0d54308030068f500022080ed5b00057c80120802209006c488012160e3c005a080166900c69080384bb8a00040080013900c660810403f98801560a0b3690000148046080096b2236208008080384100049080401454d0002042c9b000ee0804a6b00089482a80206a40034024474004a08000c50278188028080359b000af8807e07f73400b408015290a8054811c024cbc0106080aae900069080180800ed10129c0801e0801253000c9c808008012af00139480300805c4d000334819c08cfba1000024810e0239d0002608025f90bfcfc80161e2c2800080800355011fa880181b2cd8003a,
  0x80aea7002d1c803c299fbc0006080e035005f808010080349d0056a0803c09ccd8300001880366b85e400181ad2c400782b698c00a203c408003c080a85f005e20803008013df07b3c0806608013ff001a94868003fecc0078084720900016481245d779400481e53f4000c326124003808002b3080037100edbd000c0b0c440046080f8e70001808032c49db4007002f94c005408014d5001434801844eefc0024080098f03d2248036080020b05f6d080140808249000368806a082d59900048c800c08002d70706d4803002f424003818b27c00125f9968002e08001bb0107c48024080222500162c801819f77c00560203f800a8086a6d30001a8804808017c90d70d884b0b8755800b478058000d06119a00024080c5470004f88048080043f35e0f88036031854001a24d9e8000405aea00012051da400620298d80076,
  0x80b8270089288050080006d08000fb221d090024025a30007608010e700546c800240376000300800a9f00d4c0800a043344000c080b4c70029f48054080008b080051502a00d00740802eeb001fcc801c0805a7f00045c8066080021d01c98080140802cef029978805a080109132853480340821e0b00063c8020054b6c002209e2f9b0000188002080258d001504800c03b1bc00a0085e5a7000144806c0807039000a8c80140855d400161695300048033060010a080002f230834802808011d116ed74803e0d6540006c03333805040800a1f0183e081aa1038bc004e080264b008270803c1cfb58005a0bde3c0040080078d01bdec800c0819b730019a4804e0801567006930802013e7d00010080006b0800259034531003ec5d484003a08011ab0012c08020080c277001300802461aa88000a089566f000054802a080085f00b130800c03b868000608000950800191068245001e0803a7905fa308084080003d080057703fb8900f2,
  0x805e130008dc801408062e9008a148042203d20001c080026908005b3012589000cda54d0000c080011500ea78804808008db11a1088026080ee81001ed4802a0424180202035a6c02d61811580108080040f08006830038e901c808018f5015a38800e370c9c0024083ec1d0000ac805a2f1320001c08062950090788002be5844001c08bc6c5000024801a08020c3001aa8801e080417b055e7c802e046fe00032725bac0090ae7bc4001808004eb0f18f480163702c0001805f67000020804541025954808e0a359000020805219002414803608256c100008080420803feb0066ec801201ea8800be20703c0074080564d004c1c807259f930004e086fec010201d3f00054080109d0022488364c3e88000c00ed90003c22b91ec0006300e30000a18000136609cc80120801ec101cf3880180806377000468800208006fb00baec80045215440042,
  0x8006850e5df4800e0802a2f0023a8802808004c1049f6880d208001b7080023b0551c5000e7a43f800a00809c67005da88344b0b040003c0f9ec80010135198007408149cf000140801e0803f3b017e6c809408148c30016ec804239dab8011412a4d0011a0800bb7022b84805608000e5043c308052022254001408020e7012cdc803c099aee1000014802208009c70ab4f8805608f038f000014807c089c12500006c801e0800529005fb8801409e3c0003008018e50687a080165411dc004e0b26f8001404a0f00034300b5800b00804e370369e8812c0801b83005b90821008319db0003b0818695c584007208024dd0052c080420d35d40066080395b04ce50803c080d0ff000fc880461666740018080076d87faec80543ca7c40032080159b2251908018042c8000be08003e500bdfc800608000e91e2f2880660238d400181663d4003201b388002801b6a8001e,
  0x8006df031a7c8006080d32b000450803c0800ae569c4c8803c08052c9009a8080f8047c9000480800107080024111380102b808000530338b080043df5a8000e0ca1a030000048022080e84f000fd880f602b824000c080017b02bb9cc05c2b37b4001001aba4006e0a7e30043c080013d080024102fe99000861be08006c08071cb00935080be173fdc006008217c1000abc807408013af00427c8004021984003601d6e8001e085696b00006c800e080122300112080240804273005f98800408343bb0001b0800815a04000ca08112b700042c808c09760ad00002c80a2023750016608000f1015c3c805c08004c1050074804c2f9f0400780ca4f4012208001330d1d8081e43dea0801220816b7d0000c481fc0801163001134809805ad54003a080022d0186488006083c095000084802408007e102415c80180a25c4000208a430007841d3e0003a0980f4006e642230002e,
  0x803b9b001dac80620801723010d3880520816ef10000fc80740975d40010488094020c080148d0027348046099be80002080002908000df17d9dd003aa8b6100066080017f08c15480084a8c84008e08141b9002f58817c5125c0002a0839755000044804e0801459000eb0819e0800ed1003dc480b406ee6c00360800d1f237740806a040284004208001cd007d28804e08005a700e6ac800e080038ba30c90801008045a3000630800e08ef4c001c074e8c00020801e2b000cb8804665f1b40050080024103338c81ea21274801ec086cf37000060808a085d25d0000fc80140803ebf0421b4801c08000430a0e9c808608009a311a220801020bd40002008045f5006e80801c3a5c7801580805a2f00065882a408048cd00357080440801357000d288040232c98004266f72c001408c9b4002ad8a568004e082367d000094802401ef5c006c021164004205b7c80046,
  0xc9c60002677a5740022100170003008003f10119d0802a0e7804000614d390012c0800d2d00223881bc29634000ae08016c30d0ac481aa080644f001d70800608036050004748026080025f0cf548802e09372c000e04ad4000540807fcd00072880480b7f28007e080004733f28480643148a400180801d7b0012e482b8080089b01908c80320800b8900c44080281a8bf00032080061710e71c801e209090000a080197902b7dc80140807b3b000e9c803a08001cd27816080364d2f8c001a08003130620008060532e4000720800d4f1739848042080236300df2880a8086647b0001d880420807907000a0481180800449018b4c807808005510409ec8020080300d07c7a483e2630960013e083ed40026080029508002dd005a2900540800049080030506c231009a207ec4008c079c6c00040824445000d7480500d5d64002a3f4228001e080021d08003710373c5004691c5600012,
  0x7fe6800b208002dd0865a4800608317e9000468802408003ad046050803c08003c710a65880300c2c58003e326b1c001c080df5b000174800c02fa6c000e4aff500022061b9c001a080191b005128800408453d700021080362205cc003c080b131000b648012080017f12112880a408003df052820807c080015d0d912880ae0802bf900ccb48042080035f47c9e8807e322af40014847ff40118080004708000670d3e9d00c25bcb5000640803cdd00cdf880740800de776f000800a10922400060800047043620813aa99a8c00182f166404320ed658009c067360004808bf0030000508016080056504d94c802a08000e941e2f0811608003fd00e8b480be01f908001208015cd002724801808e6a4000e0a4d98008408001cd0471d0803c0803b210210988046024c84004a08072cb0125a8805807b3d8002036e3d8007e2c21e400640803f5f01b3b480a2,
  0x801ae30187d4808c022ff40006262dd800704a161800120800d810b0514804a1986a000a80841e9d0000508064426af8019808000430800097225fa900140cb8d000420800db700ff7c804e080048b01057080c060e8d000a80803fad003a00826402c0c8009c7000002a6799ec01c2ac4c8001816a8980014113210004c0202c800480816ed9000348803c08003b325cdd0802c0806ddb000278800401d5500072080071f0097748056080017b0e17a08010088b5d70000c080baac29fc013e0800e951c2210814a0800c950129b480020961b7b00002880360814d79000494805888cd1c0056052370005e26484c005c0801bd10624ac84140246dc004c080085901a934809e15c800006a0800d2b51dd348002080157f007828805204c58400781115c4000c35b31400560807c07004510805a763c0c014a01b9b800cc080fd970017908024,
  0x6bb5c0020550e040012051388005e0800f4f06c9248024080065501e5dc8008022f1c00340d3be4006c7855a4000216da5000120283cc00280fbfac003e027c40009625392400780547f4001c020e4400560801e2506cbc0803c0bfb480204475540017aa8f2ec030c14df4401bc1eb4a400c00859f5700002c800a080151f1fb2b8801a08029c300079480460800a93002b9880146458c0002a299be4002e1ef510000c0800bdd0084a8804e09fb040006080835d0003908030080035f537e70801e0b0bec00a808005110843b480145a07e400220299b800240801df50078f080802f8c1000364e95a40412080241904faa08180200e2000a2080334700ae9c817a1940e800200800469609898801208010214e0454801053e344002608001d301886880a66a038c0018,
  0x80001d0d6c20800e08223bd0002848012080146f002da0800aa7358c003e4f65b000240a9228003602e294001e0801d390093e080ba085ba4b0000948036080040702dc40806a217fa400563bd14001b479e7f800020808b0901385c80240590cc00cc0800d8d04e88480d0212dfc02c4025d3402540802065053c448024080026908007cd008c15004008038990031d48042080107b0fe718801e0436d400260801f91073330801e08c7133000034802a080bbcf0062c0807272a144008a9b943800340e45a0001208004e101808480320567680012080353b01930c807c0de8ac005404b6b4001408073df00137c827002d4ac00060a7c000016083221b000294801408e286700001480280888c3f00003c801e08000a3050460805a0800f7f018ccc803c682c5c00f808f6d404066305280174073b90005c0800283d887c880340801a35000db08042,
  0x8a759300002c80162e62d80054080032b1fee40803039fde0008c01aa38020e080035908003df006e95042e64aad001c808000e50b4940801c0cc228002a110f04001802e95c0002080690d006e00805a03a3f400dc107034000e080167500ad0880420807fb5004f24805e0807c93010908801a5b1c9c0028080385701235480320f9d30001e0803cd1000424801c08003970ac914800c06fc0c00120800e094bf360803808002a108005db00c0110022080076124045c800e2a1e10002808000673f1680802a03929400080802149003adc801008181b100135c80421d9f28004208a4a590000b4807a08005030263008060083e7d90001c0817eb6f36400a86d9b840126080006b042eb881d40806caf01c20081ce08000c508004cf01ef0d01a059488c008809fd7f500000c80b41484f4004408328910000a4803c080023bbafbd4800c0c4c94003c05183c001c0590ac0042,
  0x80078d00a1dc8090434a6c0084041334000278f040009408013af01051880147bf4d0001e6561ac0102080052760427080360800e0904814c800a1d85f0000605cb44001401d6bc000c08000c10128cc80045de0c400740dc8340004083f1d9000054807e08019ab011a308012100003b37e83480064221c0008637601c00524e8e50006609a202d00000c801a09b3cef0000108174080065500db38814808002e70103c88324026df0011a080485900ab24813208009eb496a88804a1317dc009a3e80b000028326c4000c2f9a74003a614d6000a40c7a1800240800305032e10803608025cf000fbc804051e544001401da8c005e08006171a2080801408094a5002a88801610b90c002c080116f2837e4800c4c4744004608000710beb9080980800371028700802a1a14c4001e080006b080016741b03100100800101ccfab0809e,
  0x389b800320835b070000c48028152184002c08038410005cc805a044c48004208131990002d4801e08002ef0a3f58806406ee200024591fd800c207edb401080801ca305c2948012080010d111b6081180800be134d55080b608008e179490c817a13105003723fff640058080006b06a914803e0bdb80001c15709800d20285b4001808015171d151c8030080033505475c80242291940018080944f000a4480b036c10c00781c8764006408002ab33a8cc802008df8170000148048afd9740010080a7d100c92480021ae910001c05353800182759b8002a08002692a5e8c803c080924700798c803605d6f0003608006fd00867c809208000651026a080f4074b3800f626ebcc00426c2fb8008c3a89b0005808025ab0d5e4086a438b1180030087b221000028800c080011b01e680809c10000950b41488010106038001e,
  0x80001708001d30ed121002a08013c33566ac804208062650007c8802408000df04cd408042080000b1634c4801208001b7080025f01e139007208002cf005c4c802a080013940bde0801238dd8c0008033644004008ebb40074739fc400043db414000e084ebd70001a080a00827d2d000120807e264c3c0006acfe18002a050afc001e08002090114a8800c08000bf080023b018b710068042ce000040800065080006702da6900bc0eb9600096080ce2f0055648106053f28015c028d70056404de680014155e000046091d340020080018d077f6c80280479c4010a080dd5f000350802a0bc71400365a2470001c0800b9b48229880125d618c000e080b39b000ce880460832b930000548036605460000e080279b0008b480068223380006b523ac0012080002b1d76b880a0025ab800ba08113810000e480020a04b0008a01cc540004a8b2d40006,
  0x35d33c005a034b1800207d2e680018080a7450004e8801c0832dbf0004208014080094f292af8802a14066c0018057f8c002a18ef20003610698400240802a6b0083a4801227146800241bd9c0002808000ad080031d016c5100566258a4001e089eb800781dd5a8001e080266f0046dc800c20abcc00de20397800c61fae0c0156021b3006540b10f9900000880402e4c28002a1308e4004e08014751d53c880500800f0705bb28803408006ad0110d0801e0801511000f3c801e0818c230016f880300810b890003a8807a2a55e4004608002ef0a7d788026081f7d7000cec8004065cdc001e080092f002ce88056084d01d000224802e080002b080003526ff41000e1ac68c007013446c001e08003df00700880e60a1092f000014804601b210000209949c004e08006831d5e7080342a0948003808021d7026df8801e08174c5000b84808e,
  0x808e2500083480440dc444004008a99db00006c82f408000fb080010703680500960802f11004d88801a080022d04b224808a08030670502a0804e38165c000a0809c9d002c108032080274d00c74c80c63f76c00022080009d01bad4805008005090059cc8046080481300f570818e1e7774022012993c00323c7cd0001c03b77800920739e4001812016400ee0800061080006d632479001e0807e2b012a5c801e0800f6b00f4b0800c080b08d00379880329dec740010457f5c003e069cf800ae022a5c002e01b12000960800f250d0674801e08005cf52f968803c0802e6f0412808282080010f17913c8060531a5c003208008f5b45b48802a080092f003a0c803c0a94fc00220802fe70060a880960803c7105682c80364cb57000023593b40064020184008c086a4e300008c801808015370021ec80240cbc3c000a08001b78e044080d208000470866dc801e080e7c50018608012,
  0x87a4c02260800fad00c798816208026c300cfb4803867876c001208009552dcc40801c256bd800440800269080055d011e01006a05f88c001408011e70226c4802e08006df966b58800c0802b4f0009f08008080c941000280802a44054c00523b1c180074081ea1f00046080b87a5b3001080800083042c6080480802f6f0087f0800208008ef019fac80241c079c001e8436f800480609c80058991d88004a080844f000554801e08018df0063e8806617e324002805352c00d2080671f009648802c080127900c0e080b8081cfdb000f30813208013bb14c1cc811a080312101330880682669c8007e82d7140012090bb5d000038802a08080410010f480460800ceb11b368804408d603f000080803649567c00340233dc006e4dab90013c081c06f00016882601176e8004002aa680032080abd30026cc817e0800a850639a8803c37b840001a07fe7c0064,
  0x801381380dec800a08001910685b0806649ee4c0056061a78002ed560fc00801f32bc000a08012c1002568801204520400a40827d3700032c804c080007108003f503ca8d0026067e880060081e6a100026880280a123804520801ab101c0ac8016080555100d1b8802401a7f0000c08656ed000078800e01a26c004e09109b9000040800c080038f3bfba8803606a5dc003608000e5190d50803c082008d0004e8801c0745e00120080051b449820804ac1875402b003233400360822661000600804e08003df06ae0c80ba080150b00f810802a078b040030020afc0020080149f005654801813bb740024039cc4003408071ad00644480240642b400560800eef00c77880940ad40000200801723000d40807e080ce8f00454c81cc080c55f00012c8116068900002a2332dc003c9ccd7c001c08f9575000024801e05934001100800dfd0c6020819e,
  0x80ff0d0038e8804208065a1001d1c800e080ad4500023880242c40d0003603aacc00ca08004bd004d10804e080051738088c849406dab4003008ceca1000034801c7849d40018080071f002a0c8038a2baac0004026454002404a5740068081963d00019482bc080f503000bac81da08013d9208ba880487573f80008080035f025e98803408007bb09498080023ecf2c0012080425b02451880124dac14003c82ea7c00040806689017c4c809808035dd01bd048024099d5400ac0800e1d0015e4803e08ce687000058801e08003731c3e948024080003d0472ac80165720e80032080055100572c802a080014b09f400807e080236b00e63c80d2080743f0015e080dc676f38008c080201101eeb0803011573001740816b95000a7881720800edb1d70548044442a7400ba731318000a0400bc0030d015a40062080157d0221f080d6080121f00450c8018c4281c0368,
  0x80074ba075b4801e413468004607187400d20804e3d00faf88012080263b000a14803208b85e30000508054080746b00069880401e78a800f202899c01360801fe7001608806214e60c009c01caa400820804be30005b880aa081fc1f00007c827a081c2e50002708074087ee75000058819e1097cc00b40805dad00070c80100367d4004294f200003c080041b12e7d8807a08089570058dc80061fb628002e08001a301155c8008080561700311c806c080259300448480040339e4000608000c102ba70800c080029501bca881b80822e830003f881c0075a08003c034170002a08003ad004dc4801e080001108003d11df46100b0080071f0b294080d6022ecc0020da7dc4019e13acf8006a213b64004a08006a302999081d87816800050080011b174da0800a080146f051d74802c08099cd00af5480183a891c0022d5420000382e393000900800125080017505c9b100dc,
  0x9fa47000801915d0000a78fd44002001e0dc009a08032cb007e48801a08000ad08001910f0d3500eed4161800b00822c2d000358803008138c7002398803077b078003008025b1054b48801608101ff000b04804a0f2f68005a080079d01a204803c081ff8d000434807e92dd30001c01b6a8025e02042402a6080428901cef0831e0802ba9006504806c08010c9056034800e0ce9600012b8eee4005e0803fd3007c8080360698dc003808004e10064f48010080201b000b04800e0800d69084fe8807c08193790003f080a4086262f0000988030021e080012035a1c002a080b393001630803c080002f056158801214beec00228ebbd0002003c350010e02ddcc009c080254f00c4cc805e0527a002a60808d5f0028d48408080010d029484800e08024af000ff880423228ec00720826c0003699580c00105cf8bc002408148990002c48044,
  0x801b4102ed0880160825a65000294808c0377e4007c02ea1c009602db1000540800cb90061c880f2080a8c700bb1c81da074ff0025804d7e000643bc8c800ba340bfc000c080271700a584802a080114500b538801a082f6650002e480cc32248c005408007cd0126a48046080c829000228802a03ef94003c397434002a08033a100e118802a08031c7002664801a0800bb76194508030081487900143080882dd860009208001bb08002bd00a5dd007011463c001a089aa2100006880160809b350013ec80aa080080f30bc68813e08007eb03d31c81c85196ac00300fc2440078081a64d00172484b618f0a000060800107080065b02107d002e080009704f998806610835400421259e80048080043f3b1618807236d6bc00120808771014d90803c07eb28000c080089b0082808024080010702c628804e0800fb5003f54804808410fb00012c800c5763e4000c0834eaf0001148006,
  0x80201b00c7f08012081b99b00026c80302c2714005408047c300059c804e089dd170000288280080016700a0c8810851e26802e4019f70004e0802029000db4805a26f900002e080106919c05c800e4143e800ca0869349000024804e080a0f300130880ba081982b0000e480560e4298000608003fb004394800c080187d078724800a08004a3698a0080300805d19003660800208023ef0446148012232828010223027c0082080051701443080480800083080021d14b0e1006c0800185338ce8802019c14800dc08922a30000f080f208000e30cd60c8052555498013e3d1d84009e080c253000230806601fab4014a0831b850000d0833c08000b305d2c8805ada168c000c080c0b3002aac801c02dec40018080025700804c8026081c231000c88812a1def5c003c08131c500030c800c0800be109a0bc801a08284d70000e0800a99d08c0020080035b01456480040922bc006c080370104089c801a,
  0x8cd39900002c83a6371af002d00806cb300cb108066080062f02fd54803608535c70000a8803e08007738fae6c801608001750e157080f208066950175cc806a080015b02b09880145671100022080742d000324801e08002d703d890807495f0d8002a0800b65592174801e0804e79002d68800c08030850210e080281800007669a50801e08001f708004c1009e4d0044ce08ac0058030624005c080452b00abc4800c01df0c002e080099b0096f0803e03f56c007e0800dcd3ca4f880060800737003454807e0800511017890803c08000ad6971488036642794001206e7c800300808baf0032788046030ffc04c803255c00080cb3d6f0000048046080063d0205b0808008006b902c330801208024d90008bc80040804aed001884807401a8fc001608160f1001b30804408080cb000868803c080085f001fd081540808159009e88802c080c577005fb0801c0890a45000078801e080007108000f10f704500504b148c003a088698002c,
  0xc79588009c080098f00496080420800035080004f16af4502e21c0ad801bc089a18d000020804e746b0c001208356ad000160801608000531aeb5481440802e970008dc806203bfa8001008017b90327488018080832d00118880240801f7b0ffcf080060800293bc42dc80300800b2301529480060800ffd325218802408008db0f4cb080183829200018036c3000301a9190002c08018fd06f988806c0d04e0004c099d380006160a7c005610004ff02251081600801f7507c770807a19ecdc0604db3dd4001a080177b0056e0801e08005c903d2d4801e0804c21009178800a080ff9d001a7c801425349c003625cf400054065d08007008003054a2608801e0801307000bf480081e127c00160800151080031d035341003e37817c000a08129dd000330802418f348001a55de0c00040803e8700ca8c80020806713019bb880c0031658002e08007bb1066bc80420a76280176,
  0x802803001aa080060a4b440044082ceab0001dc800a3a08780006030fcc000c080022d0666fc80140804d290009c4804e02aa10005e0818e6f0007a480120800c0704cb3080c80809505002120801e080252700b2fc80ae04188800128e4594003c08cd6b500003480a6080062b01a2e0802c08033ad0022288046080036d0353c4805a08542ad000048808422530000a4061b6801ae080017f00a6748066080010d06b0d082dc0801867000a0881e8101968000a080020b010a04803626c95800080800281485c4880160895d400300276840062ab5e78007c79e270002408044ad0371b8804a2f788c004208006a100361080180801a2100bce08046080826100cedc807e323c2800bc08019ed040d60817408000a308001c1059f39001c3f37800006080c289005a24808008116450009f4800a0800c5f001920803c62bcc800480816cdf002ef8801e080d6550009cc800eae230000b4,
  0x8004d500543080600800c110ff8d0804e16ac7c0102080562302f0d081220800347014e248322080080fcb7b58808c0286f00010081dda1001050801406656800240814e4900256080d647d3b40086080582d0009e8802a080033702089c8006080031d0a2058801e082eee90001f4801c2adb9c000608007cf0ace788006080011b0e937c805056c4bc0108082141f000c4c801057d97401bc0effdc02d810d71c001c3f1ca4027e284b70000a0d58ac001847889c0020080011b4265b4804e4b28d0008a0a92f4001c080206300b84480c2045c20003408012311ac268807808003d701b9a880920803c430038cc803008013270023d481180884ac000c081799500012c81220801a1100ac588018080006108002390325b9001cb1ca50003201b30400b2080427301c548808c080021d092db080fa94e24c003e01f580053a965294003a08173a7000288803c,
  0x80072702ad3c820a0804553002830834e7b9914025c01d274003c08014b7001a1c80380809f61000304801844e8f40064a95f6c00200697b4016e083bf7b00014080c00802c0f0011c0803a08000df08000e9812a55001eda3310000c080b3e10002e8802a0801c2d051bf480440805b01001f0c800a2ffe08004e0800df3002724801208000950db738806608001a504d6ac806e0d08e000be08000431200fc803e0804fa50162c8802e0800a97490d4c8002070328008ed987a4052a3e1758008a01e5740148042a2c00cc0805fd5000f848068b21d34005e054ff000120ff4ec0054080011b01757480080800115080028702852d0010100008356637c803e080006102bb88803408002a5080031d0137110026134ee4001e04b0c800f03752f8003c080259d004970806ccaec8800c495c61000e408ec9590000488024080008b080037302a661000608108ad005214806e080430f0009988004,
  0x8c25c001e1208d0005a0801319000e64802a0801d9f05bc9880441e9640010e0c3c6400960763a8000408004cd006a5080140848e3f0001d880a21820bc00420818ebf00190080640c2f88002a080e455000234801e0800373008148804208069bb0003cc80200801b310010f4807c0bd8ac001e08016a90494108006055e24001237ba8000240927ed900001880600815871002b98802c14d9e0037858931001e6080204700eaac806a080005303bf70806004e390003008019a3011970807a0f2c740052080155f0356b8802a080b3c500bde4800e28e14800480819cb5001298805e08033cb00adc480784bfad400721a33b8000c0800623199650803e080240b006e2c80460804a7d016a28804e0804705000fb4800870ab94007c080169f003aa480420a8f0000060ce9ac008604bb98002403c520001008001f300d98080660491940008,
  0x1a82f8000a080062301d82c80181d0cc4002c0800265006ee48070080120d004e248012080036d06dba8804e09593400020801f7b002c9880283c8e3800240809e2d001830803e0815f790001548076049ab800360802d430008dc802a08001eb008538800e080018d0bcaa480bace8148016c080006b04518080060807655007884804e08000a3018438808a78549c00de080092300367880840804f8100f600809277473c003a080028d04f9c880840800b153292e0800e0802581051c9480be116208008a07ad0c006e0829cc30005d880ac0800869c48180826c080077960f89880d008004b123bb1880080828cf7000b188030080364d028a08807214917400a808008ad1430fc811a02b99001ea0801b910035c4808a08010a30153d88044041ec0001008000c101c9e080440800185465868804e2aca9c002203cb280024848cd0000e081333300013c80544045e400fc08004255b0f548094,
  0x80492b0004d080c407192800e05b9cd8000c08001370800463030a71016c100818001208030a901ab74800251bdd00088080052f331080800e0801169001a5c801c74bb5400660806bdb0068a0802cb1a9a805e208009f7004dfc801e0801f01152d38801002bcc800020804799005954801c03dcd4008a0800083037e188024384bd00006080254b007ecc8078085f7770000b4800e080028d0387088060114bf800820801d63002f9480d2080001174f8b0800208d45bb00005c801e0803ad5017b30800a09195c005a08024290006a8805c080079d0034f0801005a690000c768858001e85f914001e0800a9706132080060a9e3c002a0a5f00002a086eddd0001ec801e080114501893081520427ac0690081485d00143c80640800bfb07ec0c802c03fc74005a082557f0001a8804608520c0014082973700095c8010080006708000e502c40d000208001190a600080060802c35000f4c8006,
  0x8023c500156481f001c2e400720941d0003e0a2424004063e754007a08000c708002bd040421002208011ab07824c80422540b80048080032901a028808408276830000c080380807c93011030807821aa2002d4032fb8004a08b6669000074801808440230001dc801e08057e50002c8802805506800020803e57000854801026bc2c0072855ba0004e08000ad08000b3164fad003e0809df10056f884de2d72240066080098f016ec0801e02c6c4004e8dea78001208052bb0004a4800ed02c2800100800af102a318802c06e390006c2157280004802890000617828400200803659035c5c803c16d27c0102080738d011738831eba976400060802a9d0a13c0800403ba48002408010e70714f0800602b67400782badcc002c0cb3740064080e5a50006e48026269bd8003436ae6000540800e9b57175880680401f8009c,
  0x105cb4001e08025810009188002163f0c0090d99754000a080005919daf08020621a10003008001df0800295039471000404a8680014080727700044080c413a14800181e832800484731d8001407c1b0003008004690044f0801c77e458000c100001d47b4a0806c08001b1012b88801208010510445a4810a0800047080018d1f1151033033509000de080103d124ffc8088080006b04ec24800eb8176803a8080052942dbf88054c2dbb0001208045ef001cfc80282ec0d4001e08002d700aaa0801e0804513000d5c80180800a490162e48006c3859800506df3a80070080981500bc58801426e10000460800c41078d14800635cb08001a29a0d4003c080ac4f000284805e0806dcd000300802431e52800080802a25000958801c0c7470000e08129c700020c80b808003ad007fa480f206590000300804adb002720808e080682d0003fc804e080006108000df94a7a9004a,
  0x80018d0800269033d090032031634000608001c108001e705ec19026edaa6b4011a177a080038bec468003608c6a4f00004c807c081a69300033c800c080023305d9e48002080d6ed000248801619a754002608033a301de108012a1386c003a960b58002c0800679c527c0804cd7ea580014080071300fb8081c2080163d00223c83e4089968b000034801c081270100165c80120763680020080040f02ecb88046102b1c0032084dc7d0002c8814a0800af356a0ec806075b1bc01aa159400002808011d701d49080540800b6f004788800605655c007e08028d9005a00800e080210d05c26c804211756000d00ae3c0001e1f704c00240802ed3016dac80308ec1f4004408001750d717c802a18aa00000a04baec001e12ef700024080100f1db218805408010c904f44080b4032328000808011ef0020f886b206990c0006472908002049d7b8000a,
  0x8b24fb0000c0800606894c0026d854e800160800e9b6ad634801e061e00001a038c5c0012080150b064058802a3374bc00340f0f24001408009f58b8cbc800601c648003c0802cad001e408042080013302aadc801c08007b5324a4480a8b60634002c068e24018a080416500040882be0817aeb0007448018080429d0054fc803808017230aa62c80963a0e80004e08038ff01a9fc807801dc6c0072080020b062230801e08029750073e4802a080027700ad8080b8062df000140ac5f4b00000880e20800f95003c8481c802b3a40032080061f1b48b08036356a9400120800b3f084fe0801008041ef006a8080500802ee7003aa080460800049080013d5d117d00ae4692d8005a0f7464034e749e980024082b33700006080440b954800100803a13029148804a9209d400120818f73000500801216f5dc004802d6a4002a14e6b80010080556f01bd988060,
  0x91724011e0800f53067f2080080a1d76500001080421535e400580ea7ec006c08002d702e374803c080023b0095c4800c086b485000114801e0800e71001668802a08008db26c5ec803c01e0cc00680800aed8c1e74807e1e4de0030a083955f00026480249a5864000609877a100001880146abf7001a20800eb7147c6c811a0803fe900dc08800e1e5bfc000c0813b49001e14801e089c4e7000028806413cc200072081467b00015c805a095508010208010e700dd9481ec080151f004314804a0800d551c7198801e05f98400405b452c00200829d1d0000a480106ec88c000e6988a0000608007ed2fe144800a0800c4113e480808c080aa3b007738800c0801169002930804c080007103cdc8809c08000f104578080320800443350554809c7f687c00d00807ced00d59c81765534d800160919bb5000024806808036310008ec8130dd3604047614135000ea0800e1d004ec480be,
  0x8060850005a08086080386f008e0c81360800db712a03882ca080188f002d8480920803e090288b0810c75b7d801b008067190003d88054035af0005008000c15e85b0800c052d780004080015d1c0290807e4dad8c00360804ee901144880680807fcf000308802a208ec4000c30f5b4004e281630001208012d1002dac800a2e5d08000e08002ab00a82c800c04df54001e19a978002205d984003208036f702e3c080522dfa8c00b608023ad00b4d0802a04282c00ba080628300a9888084092433d00002085a0080082104ca208028080149f1e2130810a08cebbb000044800c0800649c02b3c80222e76a0000808005030a30d08052262f4400720804ecd00088880380802f4b00b63880b808006fb0165d8801e0a621a500000c8036c08040000c1b8e0800120438fc000238a380000a08002e70231b4803608002cf218d0080140a00f83000008807c080d9d30034208002,
  0x661fe0001a0801f7b061f3c810037a07c005002416401080b8a9fd000004821602cd10003c453d4801ea162234005008002cf170e34801c08001370384b480364afd000074080c3ad000938801231cb14006a08017f30109208018081cf9900039080240805f7b02a9a880240803983000960801e1f3ac4002a0801e4900d35080060800f3120de94805c02f22400a809ca1c000405e2e400627f61b000340e4be8026005967803063e071c000608018fd16d690801802308000220a707c900000c80780351cc03020803e1d0038f88084080044f4b49c0800a08003a922581c800e0800377200ff0803a08011d100267c806008012df112f2c80d801a0ac000608016d9077a60802c08000b3080051b0535b90012080020b00a9f4801004182c00420800175062d00801a0dd1bc001e08028df02df508072080b8cd000fac803a1459980030080078d00d908803c,
  0x8002cf00bd9080120810f3700146480183cb55c0024029f0400140b4104006631414000825f2f8c010a080041b0d3a08800c0828aa100019080280210c00018763c5000b008016c300299080220807b3700045c807e08bbf0004e068bbc004201b630028a055e64002408006fd00c044801c080715d00042c80020fc058007808114eb0002f880d00800d690031c880c20807741002504839a0df350003850de80003008035bf0017e08018100001d59f770800a42678c00120801e2f07a8c8804e08001c12c6e2c80929cb31800a6180000728ba2c8014232634005a306d300004349668002c08088fd00595080280803eb90034208048205710003e09866c006402058c0030080201d085e6c801e08022e1027150802007351002ec0801979018b28801208175eb0001448054080052901da3c80500801f51004e74803a08000e50f4d58800c,
  0x80035561343c802a378890003001d390005e0e8f5c005638d1880010019f9800082ca57800660801c3301429c820405b52c0108080004908000a70e5c3500762ee678000c08003df00aa7080600800de73f3bd08008080039723d100804608031670020f481281b9cbc029a080121d273fd080c0247a9000a808001c904b460804e0a69c40010585b7c0006069f78003e19b50c000a080035b00f1f880200f6808000a0801c45094e0c805454b7240006080035f0ab6c080060801ea1014064803e0c71180058080a27d0065b8803c08000b31185f0805a0800259080033b03d0a5004a080036d23a05880220800565006abc8060069f9c004e0804e19009b5880e60bfc9f50000048606dd42f000240801ad503e468801e08066b90021ac801602e7a00024080002b080017b0d77d9000216b5fc0022080161500add080920c7a24005a08002bd080033d03234900222751840012,
  0x8000e902fa54806c080568f0084e4809835d84400c627ddc800700c46c80006231b7c00840805083000e4c8002058a60000c0800be951b9988046d2f02401466c56b000040808687000978803008001150369d8808a08008f9003c3c802a08020c300b2e08020086bd710000e0803c6062a8006c0210100006037e8c005e10000f10297d8801e0b0ba400023d7558027008036d101136880b811e45800de080329f033894835a044568003e080051107be3c805a0804a0f001e388004080032b04d190803e01c3540058080147508781c811a516030000c2b6ba800480818cfb000408800808239a5000148804e080e79100035c800c743d4c003009fbb4001e04cf1800400a5a3800241a9be00140964060026e08009fd4375148048080006d08006bb0370d5008c0bd88c0022088221100004880200802141000b68804806c4d80042,
  0x8006f73901888016080385f02b914801e080052909e13080ba080035f03645c80d4d27fc4019602c928000c08020290040b0801e08002390da3f4802a080026b00a0e080081107b0007008007bb00abf0802608005d50878d480ee0802f51009dc881fa41410c00120d7830004e38be2c00343050c400306be644000c01d88c001e080064d98c9888020080cd570002c8808846345800b6dbdcac017e08045bb00750080ec08003970070a88096112c0400dc106e54003e245098003c2db9b00082080128f003d8c815c08010790087b48176080211300600880d60806e8901008c801e6231c000500a646000b808009a90bd1b080240800049047d78803c08005153e6eb080600893d0000608053ff014c94800e05c078005a0866f4700007c827008002a500d894815651b648010e05e04c00d00807e73002a54804a0905f800341dbb300012,
  0x80232f0057a0812a1316ac00260d1ec000280801d7118afb0800c080800300451880f20fa4840082087fa0500003080e4080047f0d975882fa0227c4001a080276b001180803a0275dc002008e6fc000c5071c4000a08057890017a08026080096b1d8094805a0802b690006e0802a0b6b94001c0801fff001cd480865849c800243b95c000b8124b30005a080a8fd00023480628ba138000cb2424000eaacf48c0042cd6d48000402aa20007a26a5d400360800061537b0084b00802573001520802e052f44006636dc08001408096ef00337080be080611b025cd4800204e37000041ae728007e08000c708001c9017c050008c20cfc0064074cf400301222bc008602559801080842f800540800d550aae30809c769768001608003fd0260ac8090bdc9fc002698a20001aa02909c01da,
  0x2770c00a008476a50003cc813212df9800d81a47c800a80c02b8007408030290159d0803c094f8800060806e29013274803608006b93234e0800c02a008003638e57c001e130fa0001208002ef004cc4800c080c7fd00032c80720805c2f0011c0807004db2000f2a07e24006a1bdf68007e080039700a9a480500e19640010088daf300003c800808384f70000448024021454006408404f30000cc80720a7da8021208009d900235c81bcd8e1bc003c08004b1006d34806a16d40000020800d8503253c80400804333000f0c800671ddb00014080063d0c41a88018bdb78800640800233017eb08060080179b0020d0800e2368ac000603374800a090c798008608a4f40028080818900966c800e501970009ca66708007e08024c500b98c800409f8c4017c02cf8400ee0804e1700bca0801e62bbcc0002,
  0x80025710c23880063967dc001e031790008a0836f550000f4802e0278a000140800f4d0155988018020258002e08074fb0088bc8026080051b1b53208010160ec000500800133080028d084f210054022078004c0805197001560803c0800281d214b8802009819800223231e4008a0800eef001c5080260fc47c07143597a400a808005770070948016025e60001207cc2c000c35736c001208038c9000f00805c2dafe800280c076800320800df300287c802a080014b080038f04c6c1000615be5400a0080003d080006705715d0048080159b0822548078080003b5e53b480021735700018080775900034080600801159054f8080100646e0003c3a0bd800360800125080029300d59d0018082714900020480060b244000360800481729dec801405a074016c0804e9500219c802a08014b103df80810808001990d9290815627c324013e08083b10006d881c87ffde8018e,
  0x8cd1c90000388088084e58009206e39c00e208027c1002490811a05ea34023cbdf42400c4080009709f5c480320802a83001a188012024454002a0800d3f01b800801c08004cf006df880c84a682802f420a310005a0378ec001c0801a9300204c800c03d0440012022e780056080019141647c802e08004073578a0804e08001f7080030103ef05006c7e921c00320800335214198805a084e27700026c805a044b60006c080043f03ec0880220a2ffc00620800e7506c700802a080564d003f7480100800827003bac801859a2dc01220269480024167770003408011ab001f6880360803d3300063c800608006110186f080260802c930057c480280800859c1b87c802a080002929040080c00800d6900cd80829a0804d5902343c81ec080014b08ddec82dc673b54020a08451250000a88038080042500980880301c03d800040821d1500045080267ff3dc00161644d80020,
  0x800eed00ca80802608043f100281c837c08b165f00003c808c08010e7033f048016080043f0568f880b60805b87000fec800a0632e8001a0803e2f03da548034080044911679c809808037f700307c832a08005950124888012080051501bd0c801c08000c50fc594801e08010a509114080360800fe919bdbc801a3a3ea000160800cf100462c802a08d060000e080006104a48c8022080033b328bc0800c08027c5028f68810a08be0b100001482dc19c8ac01022c201800e406f410002e08003a102e68c801e068fb8003c080411500eb80800608001bb00c2c480200eb7cc00281440b4008a080097779e0f0801208050fb00950480023b9138005e088ae3b0000fc80d808201a90000b4802a046008017430ba0001d009cda00046080158f002c64800c080797300641480140800449003e6c80ae12201800109db138005008005f301f798801e0800061199ccc80700800ce50052748012080336b066a088098,
  0x80e8a50064e8803a080013d08001c1018025001401aa7c0022080046300379880c6270b9400da08026ef0089a8803a08500ad00039c81a608bbc800e808517eb000048807a08bc3c50000ac8054080079d001e3480183375bc00c6080094f866050809a0950e3900000c801824dbe4003615e7c0004e51fe6400140800f6b02077480cc0801583001724801ca3d85c008a6e6fb800a202d5f400140812bed00019c804e144f1000220f9a2c02ee080078b16af70802c03dac80006080075100bdac812cb0e22c00ae0889c4d0000b88034281e50008c08003ad0d9508807008021f1023f88821e08e96cb00003481c003a404000604d730002c08109f70000e88048080442301b53880240800ab50a9880802208003d10377048044080057736384480060974a8008e08007e10779ac8020080d45f001a6c802a083f3cb0000588046080462500036c805411058c0036080109300fdf8806c,
  0x866a450001fc805e03243000a20977f8300000c80ec086efc001c2be36c00540818167001074806c0ef04c024e0800a4932bae0802a08031f700063481c206c7b801a4080085fd42fc0807e0728140010080980b00062480960800fd3022ab8804217b434009e0800971005f68803408009ef118b90800e0804aed000cec80580800a21001aac801e03d00800420800ae7003234803cad4ce40018080a1a5002ba4800c0800eef15ba84802c16a41c000492220c001a02255000b8933d8001ca9363a4010610aca0004808000c1056910807e08008dd3bc43c803c0cb1240012081512700028880246a1cd0006c0803d730012d8803813a288004008224330011e8801e08028ed002acc801a0805e2702bbb88084080560b00c490802a04547c003002a634008247a1f80020081fe850013b880420c4d2c002e22bc180242080749b00fb74801e,
  0x804751000b14801e03d088000a180000733a884803608017f300c13880080800151080043f01e9890034080008b08001251151d100020800a5700c12480289f52d400740d134400180812ccb0013b4809a0801253009e1080500802597000a90816c33d9680008089fb8f0000288036080039700def4814a021c3800100978d800a4081320b0001a0802202d7d40036080092b008730802008002e700ac70811215422401dc27cb0c01da080c4f70012e080dc6d1268002008006c509ad08800a08000b508002e702e11d002a530a0000060307ec003e080199714cff88040db3c18005408002510270f0806808000b50a4080800a08003b9003eac804803fa1400083a95dc0064081742900009c803c0801da516d37c80c01bc9e400540f438c002408002dd074ba4801a0457b800225a01bc007e055a2800080802a4f0aecc880dc080043f00372080680805fa1001b70803008006fb39dc308012,
  0x80006508001e71689c500d603a5780012080015b091cd480960801d750063a8800c0800e59084a5080360892fc9000024802a0d467000900800be9038f1080600bde70007208000bf0df914804a8001980078080027706c8a88028be300800982366f80016044ff400e6038ed0006408000fb065e6882300af30db0000088430080c70700448880ba080040f01ff2c80080a3a2c0084dbedf400185d4bc400180801885004f6c805409ef3c008e0807be9004e78804208230cf0001a4800e080534700e2d8801c052b0000500cb96000c40d69f800320803d37068c6c80ca5cac60014408010af002bc88006065cac00a8080006d64c53c80ea05b6c800920809d400241759ac00a05fb3d4004e080006d2da920c140080096b0557e0805a4e1d540034087abab0000fc80420842ef30003c08050100004714f1e080cc4c6b080046289aac002c,
  0x80055d2fb5e8801c08045f50394208006080065303b55c80908a390c003e0800eb700183880043e91f000080ab020005a08101f9001b34808208001c9080030500ea79058e0825a2d000114805a080247f11eb48800819d9c80024170780002408004432090f8807e08009c7307384801c080642b00f0cc80240802bf90017f4805a0805683004c08806e050e94003002bb6400a01f5c24000c046bb4000e080006b0800923023ea9002e0e346c0026080011b08002bd0858510028092b20002a03500400320809aff000778803608537670000ac800604b4f0007e180a4c003a168fc0006e01a11402f408031db003754800608000bf014f50802808001df0ba3608374080959f00041881140ac030003a0800815009dd4800c0219e4000820c87c005a08005bf0056c0808408000ad0841e88040a4c95800300f463800386623c800461c9764001e69dda0003e,
  0x80727f0045208006080033700796c807cd7b50c00500804e3d0007c482ec08001cd07f38c82f0080475d00e14480e20805f95015b40800c081454300016880082fa638002a021e440016080002906a8a8802608008ef1f74bc8070080010f080020905bb0d001e0803b1b00bb508032080eacb002d948010035364006e6f2f90002e10443c001a08003cb0161c08036ce40940006100022d03c668807c08002d701fbf0806ecb435c00fa030a800146080037101db3c800a08004bd08006cd00636100480800dd50135908020081456f0008b0809c096ca210000288594080a2d700053080fc0200080034254730007e080811d0036cc800c08313690003848020037eac003a03f048001e08006fb017304800e080148d0024d0801c0ba8e8002608003d7149dbc800a0803661064c0880480d07b80014080013700ede08028ba04b000300800119012b108030025a1000361c8a5c01f46fff640012,
  0x80137b088b6c804e0801d2300fb5880480800da300cdc880900241c801caa1eeac022209738f9000010800404498800a896fe880014140d7000f00800ed1053cf0803a0823c51000e94806604b690001408011d107dbb880760e18c4002a76fcc8000c5ee9f0000c0802ba9022fc8801e2ce9140012080021d00b0e880320453340048278cfc002e08002b308003ad00e35901341067000262209934006e08001fd14cc20807008036e9006180800853e6f0000419b55800780800aed0032e88042136d6400a4914df4012003febc01cc08405e300012c816a0379000028080076d009a5080440f5b18003c080010700f73080040867b05000048801a0802f0500c3dc80fa081449d0034808068080707500919080ba0801567007ef480ea0813a4100047880eac28174006a080153d00aa40801e0800425007b9c80300802195005c4c804275a4a000e0,
  0x197b5c0012080254f01713080180800a9904adc080a80804f2d0002d080083e9920005e0806f7d006354800678e50800020e4b2400700812ea500024c801e04fd2800ec39aa200010a10d000072082589d0000cc801e08000e308005030257a10014080588d002c78807008016e100d278806e080187f076f3480be080017b0e5380c19218966c00380805cd1003d948028080020900b214803608060d900ee50808c08000bf1636588012080ac630003d480d2080008b021c5080461db44c0084247fbc003e080d4c5001c408064080008303a1e8801283187c00f804c874039a0800eb73d8a50803e095ba3100002c804604b1f800261614d40088019fa400140b1f740078020744004cbfe8cc003201e628004ebbec8c01741385140108d3766c0138080177b24b1ac8004081ecdd0009cc801a080457d000938801c080122b34d7c0803c0800c41090d68802a,
  0x386dcc004e080006508000bf0963d9006008046c900169880240800bcb1a7540806c0822d1b0006a8801208140e9003174800e791df8005e08045550020ac801e08008270a2cf0802a0800b4741bfa48068ad219c00240800ffd0012d48016080147500c8e8800c080002919e0008024bfefc8000c0800b2d221ca0801a1745fc010004391401d0100002b20c2dc8004080850d000edc8050080ffef003664800a0816723000c90801a01e82400280851e1500006c805441a2ac00aa0802b97000cb0810c08000ad05a16881c2080b40b00891c80ea046620023601bb5c007008018e50045cc80140800959139b94801009a284003802ed8c00106758f4000e08003d108007cd004be1009c0804633011378803a0802ac5000e04803e08000e9035d68809a01b30c004408000c108000fb012ae5010e0800469008ea0811a0803afd000c1481b608042550023c081ce080b00500af7c80181d6bdc002e126eb8003c080241700a9e08006,
  0x80045500fa2080120203c40042080582d01db9880c008040db00b748801e1d4cb4002a08003e5086bf8806c1fb5d00018129a20001808033d3004b90803203c7dc00840806e33016684804e10d9f800100801f510b044880360803e33004c74807a0fe2b8000a081039f0030848012080095f01d130807408001fd28bd5880040801c330de180800eabd95400b2080001108003370e5b01000e080006708001b70e4a7d010208002955ba62080280820cc30002108024080059328c81880060803a150318fc80060bb530001408016d9000fc8803408dc151000060806608002c500e0dc804e08010850189a8809c08005db215d0080680813c150000d0807e086a4fb000184866c080f9fd0004e4811408054fd0055f48022080016f0800329015c91401e04281c0012080049303e6708030080085900315080380757c0004008000b508ff4080242d4ab800080801ce10191c8804e08011ef005c6c803a0800d8500139880200802c77000c588016080019905d5f48084,
  0x395afc004403aedc0024086848f00019c8016086624d000078802c18a0d0007c0ed618000e08027b300079c800c08120770000d4802e0423d8002608000d3080032b0234f50048080235100706c802808023ad00486c804e5ff700002408009230131e8804e0800a6f03360c809680be90053a08008692157b480b6ba0fb0010016443001ee0261dc007603b178001208005093d103480140858a090000a4803c0802cb3006d6c8066080398b006158801e081b4b7000f64800c08315670000c4800a0306f000080800b3f11fe40803a0440c4004a080a74d0029988058033e280020083e8db0001d880160800e09089d9c8014083454f00083c801c0803d7900057c801e080037702a480801225533c00d4080321700078481860813b2f001da882e0082c8c3000c1880021bae7c001c08000e508628c80c277d24800a2873f9401c8045d940034023304004e08004c700bc708018,
  0x8c04550000848026076a200040080051725bea081220541240040080079f0053dc85ae080032b162580801c082fde90004388012080092f08baf4808c0807b770006ec807008004bd014b2c803e08089450084708006c41bdc002808bee40038099a240028082c0c300024c800608002a10118c8805aaab5cc0002698650003a13c19400fc02d8dc000c08086ef0023c48014080487900097c800a233fd0002c083050500044880100802c57015f788092080bf93003764800c06743c0016080042508b170801a0aee0c008e08123dd00132080380803cdd0065b0800a0800f6b00621c80600802573001d64807801fa94009e543430003408020290819d8807e0800f9512cdd481d6080006d080022d0da7a102e606ba5400442417ec003011a44c00186b6b64002e08003591673a0812204ea940234080091d15044c8010209c9400140b30b40004211a6400c0,
  0x802c39000a388026087100f0000dc80a2080134901a12881de08001bb015aa4809e600fb000f40aa5f80230080601100bde88012244b7c000a0c8eb0003c22fd580032081112900010481061764780066081d05900009c802401a07c001808009eb01f26c801e283788001a0802f11003854801e080689f000668800408001af3dc290800e0368a40084181334005402c6a4007e0800f29030ae880d008c6e8028a08353bf00022c803c0803f410030ec8078306b5c0006be486000465432f400501210940040c7242c008c26295402be0280a0006408077b30072d8803c08008f50097e0800209ce54000c05d4640030258a5400161e29e80062080170f00302c8048c8edfc000602f008000c08000ad0383c0802e0818a3f00063c800c08003d1003da48012310c9801140801c0902da8080080833cd70001108082,
  0x80685700fe18801602de940044080b2f90003448010080065511271c806e0801f85001c58801808558cb000128800a21ad34006c02ced4000201a198000a08155f30002648026021cc8006608f884004e034e40008408006cd044038801002ea5800381734e800120804b1f0009948010479dcc0014080011901ffdc803c080a52b00040c8022080006b207f0080f206d01c00880802f75000fb4812208020ed0dfc28830a18735c007a0803373018c40821c080032b02127881420802d890554048002080282100f80080a80642b00016480c0c0014acc70c003a08eb0430000188014038740002a08009a9185fcc806c080223100c26c801208039e504bb90804008017d505ab1080440b57c8000a09082a7000024801e0706c800985f4e6801f00806a690002588002080048b00c8fc8058024aa40030080e1bf004e2480667dbba8003e063c5c00fa,
  0x80c64100441c81765399c8001e13948c00480f68e4002e556d100282678bc400062b1ca00038080b61b002410801e0800ce50103cc801c0805d0b00984c801e0800ad967080080201597c000780249b00078080302300056080a81903100268080021d00c54081aa07ea44000608095b90001e08008a3d510000408003ada20c1880320b54cc001e08003d100ab08801e03e564003008000e5376b4480122b9888000608004630165f4800408243f70007148092447fd0005a80aa7c003a233568000c08001f700f9f0800e106a2c00100800cb300683480300bdffc00380c1f24004805b39c003034a6ec0070080147500d5fc803208008210ca7b0810c0720a800ea0818659000b4c80660802359006228802c08000b304dfe0805a0843e37000404806a0800c7700da5883b6080071f002114814e0804729014c1080b608030550479b48066,
  0x27dea8012c0d2b10003008004fdbcc9d08002023bb400223c88c80014080008903212080240701c800063ec984002808000c5046adc80320863c730000c8800a080007108000fb195565006e2d4948001e08005951ee68c80360e774000542b8a8800909e40e8017a52fae40028410424000c08a45f700002480a808007b504e78c8002988718006c10b0d00040059f700044639f28028808017cb065f688166081cd2d00024c810a0800c0b00272880464dd75c00420801543000f78801e0800b3f1ec594803c94b81c023c23584400120800d2b0e45988040122a1800bc080017b00e1e08094049bd8000c08044db01b420809611451c006096f8c40006a56138001e043254006008004cf02f184800e0832e49000430801e080aa4d00073c80240401b4004608006a3090240806208007eb00493c8060081d3b90000ec807c,
  0x17202c00140868eff00002c801002bddc00a40800db7002a5c80d808012c1006a0c80dc3c705c007e044c2800360802ff50031bc80aa057458019602b854019ebe3aa0006c0c13f800d208096e500177c804e0207d800200bff78005807fe18005c0231a000b40800ae5873698804208163db00304c803c080747b00100c801e046cc0002a180001116fc2480300829a0100010c82801aeaf401886a02ac001e66d64000c008011470014c0812c0818d1f0004a8804884300800226b43b4000602d76800440804c2101028080100800be905c2e0801a08039a7021404806005aadc002a2db21800b40800ec30020f080280804fdb00eca08066080cbc3006d44806c048f54002008005db02291c8088080170f00909c802608011d10890e0811e29ac9c017002d5840028080170901f70480de07642801f2080025739aee48246,
  0xc5272c00660478f0004c08010bb03efe880b6033bbc00540804453002a14801202872000e83946b0008c04b428004023a828003c08001a304b90080180802dc7033b70808c080ac390011c8806408314d100015080d4080101f020a8882ce0d88dc01e0080195b08eadc8128068b04004008046a9030c848014080bfcf006014801e080075100c748805208349cf00006c806006cbc4001e080aef500016880120800e0920b8e480200805077004de4802a0801b2f0027e0804c0802add023ad880b6080399b00247c8058080082915f44481820801247017df8810c08019ab008850800603588c00b608116b30001b8801602073c0020080132d02f08480c608d9e6b000020801e080564b00559c80b44096e40186080095500425082d6080049d09217480220800b29004f8080141c7b78003a080993b0004ec802c4c1c3c00821cb618006008003d12edcb8806e08015d7001f7c801c0b478c003c,
  0x80020b1fd000805a080edfb00417480580802267081024800c080001708000c70c5acd00020809b51000680815c13c14800600800d01001508816008001a301add880146f35600016080664d00039c80840801b650029c4805a2713c80024080169300357080266e086400640803ad501266c801a621e18020e02dce40018080307d000c9c8026081f8490006108058080075532ece08018035c10016202c4b400cc0247bc015c734664002c080240b00ced4801208011390c9b20806c0811f6f0007a8803008434750001d88088080035f00fcd8800e026164002a08009856338c880465d726c00de0800059080007f050e21006e043acc002a1d68d000580800259080035b0228c10062023f8c001202ba18002808007790e7f488024093b40004a0fbd04003484086400d20800283077e20805c63a5e800ee08182a500029480442882ec005409439c002a57a8880006,
  0x806817002778807a2be67401000804be500047480020800869001d908034080b63300b0888176086064d0000748142080014b0800295025b49021e0802a6d0257fc80a00802e3300315c80fc08001d3080025f03ff9d00c24b130000ac0fee9800186e6d18003c099900005a9516e400620aa518001c0802719000870808603592c002e0800d8d026ef88044081d25d00086080360805ebb0006748070080024107b99c80260802287003a58803c080112d0027d0800a06774c00800811eff00053c81080801979000a4c802e0800b5d015bd0809e078a04024608017e9001ec8813808001af028738801e257d5c0006080a691001e70818a034c5c00780800bdd0788c4809611be6000604b0720003c0800bf50036a8803e0800d8702a56c801608002e30153c0806c2d7d28001e080a0db001a7c80b4080036d031bb480720e23200054020a18002415dad00018080002f1ce84080960803ba5007aac804a,
  0x8035090007c880560808e4005a0d4ba8004c203c40007e07b354003c08062dd02808c8026080006d15350081300815f7f0001208128080033b00af70804c58ab98015c0803cd1001b00818e080a10f0008fc802a08018c7076e70802e080017f1c812c80360800be10ed7688030ada048002c0801b6b002db08028080041b18dec0802c082ee2b00083880c40c8ee000742c6258005e946ee4000e0f84e00028080060700bc10807a7bde8c00720814e430001d88040d615380038081b1c90000e8802208004810bddec822a08002ab0c8470805808009550120c0806e080091d0047548118080220f01737c81d00889b4900001c813214ec9001200823da1000130800651075400400b66f400240a748400060800e9503d77080a493c388008a02796400344cf9a400086ee48c0034080024b013764800608086a70061f880121076dc007a08005036138708034,
  0x277ec002608f95db000050803c08079d9001e2880300801dd70060f880160800d031561d4803c08000d308001150891fd0002080279d0085d0807e489404002a08002cf0056e08070b21a00003012c5a00032079cac007608000e30a62f0809c080036d004c98806808392c5000088805408023ef002360807808000650474108084080055d00a01880101b082800c208553ff0000d4804c222cfc00260395e000a002aae0002a0801e4d004d948020080037103332c801e0dccf0001003e6d0007a0e5c7c043608427db0004508020bfced0000a069fb4001e080003b080010f08610100360800fa100243c804a17bc0000de048db4002a081d4b9000490808a114f7c014a06b0a8005408027b3015aa0803607336c002e32f508004a1c9804003408000df015e64800c0471cc008a2f55300078080016102634080121e8b8c003e0568600034,
  0x17ae6400960801a2102091080a436735801ba8ea274004e13f6f8000c03d68000180805323001410802408000430800191092a19005009d328004e657cbc002a08402010000c8801c0807d7500114080680806e770017b0806ad79f1c01f408002810bb53480b87096ec0002080079d002540804002acc00036080029305be9c8056080891b000db880e208022870014ac80500c68b4005808000df03acbc813402bb7400280802b7b03ebd4801208006bb0f1f98800208005992243a480180800e09039b3c801e16f95800ea048f7c0022081af8d000c9081ec1a1138008acef9c40024080299b0009e4806e01da20005a06d00400420800dd52133e88006080959b001a2c805a0842e5700048880be0849cc04e603876000687f3b5000160800611002814806e39834800300802ba9005788800c080008301bc10801212cc74009c080049d01252c801c,
  0x6e7948002a08003372292e48044083c671000044801c031e0c0078537bf4001401eb54001e08001cd029a40802208048130061d480ae373e600006032c340144098abc100000c8002080700f0002f8803c0a4ab001420806a9300159c81c408065930007fc80060c8ed8006cbc56a00048083bdb500041080c008008bf478090802e143ed40002080080512eb708016080059f0f20dc80800800dfd029d4c80f008005bf01edac828e032768009027def8000a0812af9003234800c08003fb300714801e08017770be500800c3bbea8001a0dc54c002a08003df005960803a08005f300261c802408000c5020e148012080021d0109808048063cf0004e107acc003820760402462f3fc8001e08ce01100001480040bc4b4000e080f37300032880601de1c800a057bcb8003808005d104d648812608001b72dbf4481020832b3900072880582b11780036,
  0x10c458000808045af000c8880344dec2000860559fc004e0801bc5007df880424dcbc4001e091508001808087dd00035880a0080074f33e5f88168080033b0048d88014c5f2d0000c0803d330266c88046080a74d00051c80600814d5300021c82ee081b2a70000f081e008000fb00e5b08002080044f006d6c804208002f50611a88006080059343229c801e080159100194080120805cc3012db4806c080069d0e7e148036082fc7d00017880360801231001b8c805408033830011ec816004e144012208002bd1074408030080bbb1000560800addff64002607a300000c08000e3107e4880240808509001ca08064da0898005408243cd000210808456f9b8007417d7c0000a08002b302d0b4815208011590073b8816c0800209050f70803e05b1d40004d994c4002c080061701bd1c805a08014710f98608010029a00015eabb414011213cce0019a0d7f6c02400805d3100dfc48022,
  0x386e440008080b0cb0077fc801c1800007db8544800c026844001a09e40d9000010803c08038cf001d1880180820437000778803c0800595002c3080340fc04800300877bdf000198806c0806cc700267080fe08018e5087afc80640803bb7018fe4800e08003a9490f30800c08837e50001188004056970006c080067913dd4880de57ee2c01d608002771d837080be080015102e14c8030081a11f0008c480300a026c005a2d30c0005a08003b9198e1c800e086fe450000b080760802fc30212c48140086b04040cc9a1ac000e210e90000c02cbb8002e210e1c002608007eb04591080280804f070081c080200803b11001180806c08000a7cf4a08801609b60400bc080bd9b0006ec804004c65c00080803b5301ba9480820802d890008708032080e471000884800a68ddc8014a0801505001f2c801e08008ef0019c8803c08010a3016710800808000670d82e0800602ad1c00ee2059080030,
  0x9efdb8000a080017f010fa480540800d13002e8c801e08003470067508032080610f0002a4807e5ad570000c5ec98800b245809400141769d400400773640042080042d0129a8805408001d306042080540800305008cb880320800ed51e1e7c8046080f2db00652883900f14280032080025900f8d480dc08009e3006324805ca7dae4018608001d3244e98829408030550225e0806a080011b0800329014575003e090fa570000508096080007108001392c44e5000c080276b003b1480163ed420001a101c2400180800b5d001f64802e041460002608b9ef700001c804c0466bc0012c65b0800060800e570018e48032080110504dbd8800408000170f98a0803c0800653cc57788024080022308002bd00c36100f008000b308001851ff381005a05a324002008212770002e4801e181910003c3798080058080572302779881580802fcf002798857006f20800f608a64c00049708cc0072080035500f0c0807e,
  0x2e9fe4007c0800a5733c09c80140801da5040d9c8058080020900ea9c811c09000400760801d9f0ad28081220bd61c007602c970017c03ca2800ae08004ff00bffc8180082012b00009480480800be90078dc803a0465a8001808002510079c8800c05b650004a090a7c000a0807e0100cf788086080368b0766f4800a081237f001ed880e4d7bfe000182afff0001e08163f90013d48134080b0ed00253c83c608001fd75664080165b0644022a0800251006bc0802208196ab0007d4802409335b300000c808a48fea0003c09a6f80008080006108004070962f9000a080021d08004b10174e500540873a2f00015c80122c8ba8000204ae24005e082cf1700013880660c36540018080092506e3f4801e04884000740800ac100efd88052040d4c004418f0c40046080004f0826e0800c1fdb980012080065501287c800208274d50003a0801008146f50000c0801808000b30319b08044,
  0x1849f0003a0800089083b448078080472300533480de080fa21001dd08008080003d0ff500803008083ff0034a080ea90eddc03a008127b70003fc80320803a5b008e588040040ea800301546080008080004303e968806608038d700378480060202a000d220a4ac000408030710004a480f20aa1d000b8163ce001404857a000789fc5f0000c08006530c1958800408cf10003c0d1118001e9f29f4000e525200004011e38001200803fbf01f2c080e60d02dc004e08005fb0081b8800c01e64000941bf138003c0800b1500a1a0802c043f18004c0d06500240906ab0013e0810a7b001344803242b9b000067060dc00240831ead00004c80122d9e68005a3bd3f40016023a48000e09d339500001c802ec1ef00036208002dd00c9a48016080aea7008550805c08008590030388010080008b08000e50ab1f90062,
  0xc26b8c000c09bb11900000c805a080302908aab080240834961000078804e0803c35000b64800e3b635002b808000bf080024b0e284100100819759000de08024080010d029568802a080464500132c80780308940032025ab0007608008a55c8104805425122c0060080cdd90003fc826c0800a2106514480e408c625700002c803c07e754004809c9140034352aac001e16c23000f008001df07335080802413f0003602822c0004081073f00048c803e04934000ac080020903d2d880420810ab700045c80902c7e7c003cafded400842d552c00720819df90017a0800c08018d905abb880080487580040043398009c08018c724f600823c08083dd00b6a88028c2c0b8001e0845e290004ec800e0801c3304d0e0803c0a50e1900000880960800a9900243481180805e3100b22c82760800577022f2080121893fc003e080075100b3808010060360006208049690003c48036,
  0x9901c4000a56e5f000080293c000100fb3a00044096598000c0802581019d808006042f0400540da2540018080671f00147480180800869048a7c80a208db78001e36fa6c0018070204002e080219700b16080305af600003c080099b004c08817c14b9d003461361040020026c7400600807a050004ac837c0800e7d008ebc804a30c3f8001c08006a102b8c0803e58df84005808000c5040c8c80260831f800047f0140006208010910136f4804c04278c002a183210000c080016106fa388026080043f00529480580802e570052d48050764584002e080518900120080800801f0f012b008024b3caf80046080023b125a6c801e0414f0010a2848040216080a5d3000a90827c0802b6d001af880c40800dc9029e508078080115f0021c08030086e3e1000060800608027950121d4801a53ff20001e0802ec100616c8034,
  0x805d95000d008064080010d0118f882704ef3d8006c08003cb56748080c6080161502598c802c080010113b5248030080755f001b1c8018025d5c004256ef28001e2f6d2c00a82b1abc0178c36a7401d621356000ae15130c00165767c800502db8d8002808001cd00c828803045e4d8002a0801f9d008a0c802a08278b30004e0802004a1e0001c82333800380b4f68007e082e3c100005c801e08c8e090000408010080001d0800305084121001408005cb069b18808409b77510000108058028140001840f7d0001420bbb8000608006d96fa96480720800a1f00231883ee38205c024cb2f2e4025e083a9d90000a8801a08001af00c364804e0805fcf00f8f8800a038ea400020800295005d208028ad16f0002008037f3000710805208002090592d4800e2f2d900042080724300040c80ae080016f453dd0805a28333c00040800529ce295c8008,
  0x800f2500274c808274b8780020080035b00baf8800608004ff75de148006080013700c8c080280d9d700036177e34000e0800fbb24d688801220236c000c4a023c00160803d21000d80800e080074b1e58e4801819ae0c006c086fa3700006480cc47b69c0046028bd800060a66440086025720009015cb00011e08a701500002480a46c4d2c033a08000676541f881d608005bf1979fc803c081e2c90005cc80540800469b07eec8004080b1790004d4805001c7fc00305d947c002a08018c101b7a0803408011d7002e08805009fd9fb000008810e081f18300110c806c080020b080032b00ad9d00280813099000324802445840c000c08175f90000b48044080102b1d746c8034080245f000744806c02fd9c007a08008510025a8806c0800a630044e0802e23030400420bd9c00054046b48004a26042c008e16a238005c082376b0000b0802e080059500bd6c80aa,
  0x404100012081a1c500030c805408009850037a48032080038b4b0800803a01a9c4004469008c002a08003b30075b0804208128d700191c80ac6f49740002080016f08003fb010f71411801a8e00002732ed400be080002f080048b0706e1003c0805e27008da88344084671b0000a083540844c45000368814207dde4004e0800a85003198806e08064f70037cc803a083784f000528806e083dc4000a08024f700f52880080802fe70013188082361bb400b01eb7dc004001a6ac001e08025930097988006026a2400c80392bc001c2181fc000208009fd0040708022080099b02f19c800e94f5b00030087604500019080a808000d30800209029b01000a0802d9d01251c800c080006b12960c8068080041900ef3c800a86f73000149b4e3800a008024d7008ad8824c0816b9500099085460800c0b00ab6c80b6080015100b288805e08097a500216c809035340c00140bbdd4000a080b0cf0040208062,
  0x801fe115f3488002af049c006408005cf7f694480bc27623c0018080021d00efcc800c0800aa90045048036081b92b000890818008099d7000430807008009896fcb708008233d80006a08005cbdc0554802a02d258000805d5680162080774b000e2c803a080006b06e37081a404b618030208089270008fc804008011591d3304803604e948003e08016b5000d8480400c3c84000e086944500004080a00802ce1038280800207252400ac080082100330c8006ae0a9800de080029339cccc804407bc44000c08000a3019834810e08074dd000460803cb9b2e8007c2300d00050081325b000dd08022033a5c006008006d3553e54802c0802225050134801024bfc400080800b6f0d84848012080078b0aece0804e02320400240243d405d60800e3b00481081e61c211c007c080056508006fb00339d003c33a67400020800137025d5080580800c6d01ab208006115e3c0012,
  0xac22002467fe044001e08084f10004a88004ac94d000180802531031f20805631214c000a080004908000d3554d61000c0800d212b67b8800208035bd000e8c801c5b0fa4002a08002a1007d588044bbdd70003a08004d50a8f6c801e0800653075f0080020c022400e833b8bc001e08003b90279f0848808182e10012a081240435d8001408008ef0071908058dd73c0004e8d5e8c008a0800e0900a8f08014080445300c9c880842cd260012628692401de81ae78001e080177b048d2c8006080010f0241b0801a801a5400064d55d00012080159706d8f4800a08006d9077a18801e080063d005e14804807847400c204f5f8009a07aa9c000c0801e07005eec802a02e2a80006084a5310000cc840a0365f800120d3cac00460800139080024102b549002c26bc0001d2082c0d50003fc80a20800b1b0052c8804e221154000c0805bc900036c807e,
  0x800e2f002ac480fc5900e4002e080005309588081045745680252080286100191c83782844a400300b5edc005208008410518a080140804ded00e8b88088730728000e06cac40028190944000208030fd0004e88040130bd800180800a3d032658808a080de3b000ce4805a08292e50003c08018080064d00d9b08044d94d5800d0092ce8001e3b4a5c00480bb71c00080819dab0002bc811808266e30004ec8126083c1e7000150801a08004090de1848028080022301bd1480b601ed6000240800f25004748803402139000121beea4002c181f840088140cac016e09637d700001880440800f0717e48080ac08000670a34b8828408b57ff00002080cc08004190071f8802e08041e700363c80381b073c009c08031ed013f9c805202df6000de04737c001a08002cf04925080360811cdb00096480060803b5f012ae8801c146340002a40034401a6,
  0x8008bd0023ec805a0f07a000280800683012a50804208007f75b80e480267b74c00166080289f0031ec8054073e8401e6080002b08001751f3b0100e005aec00024080024b1c9aa8803a3fff6c000208005d1032780808a0800b5d003d84807c0800199793a64800c0800b1b037c74801a080eb010001b8801c0801e2f001c5080b008004cd49acb080426845840046d44180004a278344002208003370d47788284500f60013c0be33803da1f2cec004208001250c071080161d4dec004408d4b4001c080003b052c2c80ccaa9904006e9c6bb000480802ff5001100802e0807bef0008ac80020800133060a6080580801615016e90801e7fa2ec00360800a39001758800e0804d8d0005fc80340800fa14f8fe480360801e4910da4880140a70b3b000010805803978000380800313008b70801608001c1125c64804a0a84f000180866acd0000e080caa08f840050dce074000c,
  0x87431100013480ea294e90006608005b38b3784807c08075970019bc80140800c6d05420c80a6097998003c1c3b600096080028704d6c4829a100006d02db4081bc1005d800ae06a314002008000896a9eec801e2c7ef000b8801300001a080179f008a3480280801229036aec800e0bf02000240801ce1001b08801e4ee8b40064080016700d05c8026080abf50058d8802219254c00a20a644000722946240156080001f5c73308068145060002408059d10006b8801e083121f000154806c066e7400361aabd8010e26a34c016e08020c3055ae083c608115f1000e2c80a608008270b4e8880300803b5900454880420811ba50008048042080ddc5003660800e0f627400121be1e0002e080015d0a650c80200802ce1044aac80460820e85000348800c046260001e08025970016a4801a08005d5003710814e01ca9400b008077050011ec80a608b338004a,
  0x1df134002493287c00641d42ac001e86e290000c087bb8000c08024a100cf00802a020de40120022a1c000214f28800401c72680068a31f18006c01b9400028121290000288f10c000c92bfcc000a0800de5007d4080500957a0006a8eff44001802af3c004e381d80007e0a9c65700000c806008013bb00816c80420800665d3e3c0802c0817843000268800a57de54003203dd900046082aa6f00072c806c08024cd0008dc810a08000f146956880ba02f944013c08004491273d4818e09b73bb00001080fa0802135005d6c82400800565095f04803202b628003c08004a97edc60803a36258c001a840998003c035080007e0ae4dc009044d4e400240801f750570ec80760804ea1036d508042050e2c0020088645b000064801e58651000400844ca70001b0807e038ff40008,
  0x2129a0002a01ae8c0014226d5c002808001f700b61c803608038dd008aa8803c0943837000030804e563cac001e2af078005a1b49a400020691a000300801ba70013c0802808008ad3ed990802a0800527005184805608001b7044110800408002652e9ea8802c08008e100cd9081180610e000060d467c0056097b0b1000028816c0817249000cf0828a08b9bc100002c816e08162a300032080460800cf70043bc81e8147ab4001633b418000869b318005208013af01e12c805008002811256ec801c08002dd0bff94804208000df2d39d8805466bb200006293f940012080611300f6308038af6000000445a0080008a67f4800700800d81008208809c0800bdd0265b080320800c5b0067948022080204d004518805c0801fe104bc50808201b9b400388ee7fc005e080148d034d40812820f35000540800ffb1308c8816e04702c01ec3d3e8c030c,
  0x8410330001b480400804e370003e4800c04553400060800da30395d0804a08b91c00b21978f80026080bc450003ac800a0805b3d000ac8805c4d3b600016123e7c006c0809b95000444826a0813dcf00043880a208002dd009f0c803e8f38b805560805cd700693c8066ca4df0000c029c5800a808016f7044268805c0e5e50002408004cf391598802a08079f700874c803015d4d40028573c6c003e08a9980066036d4c0060023744000c0800773014a2c803a08739430000f08008340e800006080a907001a8c800402dedc00560801069064fc0807808001b100a1b08006224bc4003a08001cd00b9708014483d1800369cbccc00c6db6190001223842c0072107468009402b200004e1c010401560200580002752b1c01b6081147f0017488438080028d016aa8802a08010a506a22c818c11e7140046,
  0x800d872b884880960d7e54010208007ed364a78829e06d6740006081a47f0015c0806008040db025680804a0801ead0195ec80420572f8022e0223c402685c93ac013a2ce378003a080ede3001824800c059c64000c022e6c0042034da0000808007f7004bd0802808009d905f4c0802a08362330003fc803208003b903a048806408002f959844080680283f0000405f4a8003834ac08001e0800a1301612480046698f400c0082da8100012c8020082963b00074c80ee08000e905bba8807208056750027cc80060808ed30127c8800808100f10000e880480800be901371880340880d0b00006080080801915003bb0800405323800303832c800eccee390009a0817a8f00108c84d60801625000eb08208080109d01716080200801acf18fbe080160803341002fdc800ed57978002a0901363000014806408021c104fd94800e08fae9b00002080280800709010e90804a4dfb3c00b4,
  0x800025080016714f281001e0805ae5000a14806814563c009a08008e96efc40800e08053830004dc801609bded700001880180800c2f015498804a16ba9400281000011a1cdb480320802665000f80804c08027d100aa58802c07ac9001180803dcf00822081f202cb1401ce0803e63008d60835a032154010e08010f100c0308008c232000042033844001e08016ed0306408022080195b03e844807a0800257080031d007509003a0814ced0002648002080128f00b95080481bef000016080036d00d83c806842cd6c004605ba28003208a08fd0000c4805a3289a00042080513500345480281c3314006802b2c40024089e93900001c807c0800a9904e984806e510aa000180252d0002ab0900c00220800167086118802a0801f85001d4c80320805c09002260805a08010e71facd4800c1cd5e40012d5f4d000b8080010108001cd0165c1004a080191b15a9c4804c080031d04c9bc803224a870003c,
  0x820d0100083c801c582564003e2ec258002a6759dc004e080b9b70076288016080009508002c502787d00060b74800072080ced700060c849a35efb8001c02d8700050024130001c285c48003e02ed24001c080016f01c19480241a7ccc00ea058c980014080bb270032608010d41240000e692bdc003c12e5cc0054082483b0000f48190d600d4003808145f30003f480f41ece4c00260800f950094c0804809ab787000010801cacc30800a401cd30002e0800257080035902d21d00080a23740022851b800044080e14f004948821408cd90001abf7f040052080007f0246a8800808029ab0c53988196698a5400240803c1700c4a481100804c8d0200cc82e205389000120804dfb0075ec8006080045dc1672080d60800713093b7c8006541638003008007f707e3a88006033ec4008608008dbb92bd0802a080e7f1002b1c802e,
  0x803901044c10802a0804327015c0c806c08004eb3fe4848036037878004e080013908001f7014c1d001808052db00039c80120800047080008307e9a9009208002bd01708c80160807fcd010428805c0ec48001b0d869a0004e026b34001608ea39700001880720801c33101d8480d408915c0540080020bb16b3c807808191150000ec800a08002b302ea588012080003d1a5584807e0803d330023e8807445b840000a08006a142aefc80120815dfd0000a880480800e752b6ff8801e080058f08694c80180801de105217c802c0813fed00106c80ba08002d721e5c0806a0800581008c1c800608005b3027f6080c8ae0f1000160e5a64007e0800679004338800c08005ad128a90804a08012bf0fbe7c801c819bf4002067a1d40042b7c500000a080202d0021fc800c1fbc0c0114080014b08dc3c81d039bcfc00a6080fe9b00174080b01cc42000280801c7305b7d080241c38d8001208001a30503f480180800df323241c808c,
  0x1fa37800300823d9b000458802e08003550b96dc8096080092f0020108278312f400118026f7000848635c8015066520800680812be900024880760802875005514802a080c7cf001698800604cefc0018084f00f000144804488499c005425f08400643f720c003808028bd002ddc803002238400460467e8002c2aa09000a8a790e0000c0b1c9c10000088048080011522782880c6082c2390005bc8168acd0a403cc9afe7c000a068c10002c080a651001ad8803408003d104461080980599800006b1d6340052035bb0001208002b30b892c80480800cf1018aec800801d7bc0070080074b02d38480900800b2d015bc48080080014b29a2e480de0800dbd0047b0806a03422400020800935005ba88076083ef2d0000b4808608250a5000380801c0800737524f8880300800ab52cdeb8800c140430005a0a4afc000218eb580004,
  0x192030005a0800e9b11e0a4806e080addb005320800406b92800060800c89003c3c8008080078b567314803608027e3002ab080100f9030001e099396d00000c800e0804c610109d88016ba957c00420802975084dc8801e77b71c0036080004f080006795cac1002c2f2f1800363cec6c00308e3b04007c08029a109b97c80140806aa30008ec804e895660003a299f64005c208a0c020a0800053080008325036100ae061fc40432419da000e4023fc80028080155f0028c88072081827b00162c806206fbe000463efdfc007e0a38a8003ebb86f40028080001f1f78a4801e2d78f0007808001e7009f60805c08026b30059088010085f380024070b0000125c09ac00420802a9700edd880067e456c000e040f70004008050ef004410803210150c000a080002f0800043055d89005a4de41c005ac84690001e094d34003e,
  0x81930f00019c809408015650020048042059dd8000610c47c003002166c0006060570000c06ca980012072f6c001808117050000cc802a49da300032080be2700076480420800e172593d8803c56a59000b80800287040c208006080011908001910c579d007a0800be9003560821a0801ad703b484862c0806bdb0120ac80183b2cc4002208127bd0001208032081bfef00036480286b4abc0014080199701f86480f002061400060846880004080206507b27080549289c8005c481cd0000a3d838400060804b65007710800808a3af9000080808808007f7012330801a080095500bedc8012080e34d000158800c1a3600002808015970062708030080040f1181d08024082dae70000a880545885a000d801c1d002f43450a805367d7244004608149a50005d080500811555000130803c0828697000218800608004cf0080d4806608004810041e0801c0805d95000528803c,
  0x800d2d4893e480081b3a84001c126f240030080277301ad0c801e01f128002008017c9003688804e080127100b6ec8042080031d43559880d0081fc4f0003a8808a080a6df00407480a808038cf0030cc8054081ab8d00009c80a231e168023a0802b97008eec85940806ccb00051c80080801279002a1c8030080180700131c800c080afb70035fc8018050e3c001c080101f025434800204d8a8006c08018ad282370801e3d1b9400460802bcd020da88020080154900117880460800b930033b4802608001eb165a10801208105f10008fc800a0801b410016f880440845b11000250802805ade000c8080177b001f10807c0803ca702b75880060800ddb02d6b4802c085fedf0000bc80fc08006c500290c8028029184003802dd0c00167f0b90004808003a904b240819402123806b402c590001c2bbd6800083b5088000c0819db90007108016080006b08001cf02202d00a408004bd00c4348016032370000e,
  0x1db9c005208500bf0003c08032d39eec002a7d8988005808005cb057558802a08888ef000024808a13ddf0002c080025f006a48800a1987a400085b23dc00300d44040036db278800240814c23000320809403e748017c0800cb900214081061facac03560803dc90005d88180080253d000bf8803401c02000cc09ab21d00001880062417c40086080894d0088708024080016f0c4658801e0800fa100107c80c608003778bbda080280800cf75eae50805c0c8ca8000408016d300111080261c9a84001601db98004e15dbfc00302575ec001408651430000dc807608003f56acb18802a4599e4000e1bdd6800580800fd300409882c60340b4035a03e878023a07e734005e081a797000468800608032b7041dfc80181935e40026b41c1000100800bc3006c3080840800751012f48802a98f604008008000ad02f5e48004,
  0x80d2a3003c8c802a0801dd70164d880300800301008ea880120817aeb000fac80f608053630014f8805a0817267000224801c8fb2b40026080025f00de8080580d17300050080015141da10824a0809df10055448014084d65d0002a4827a0819cb500018082ac4c1fe8029a0c60cc001a08220df000ec08010080444b0140a08002081424b00127c804c1af3dc00146b74540036031810001208006a3005e9c806415d3bc0072085e600006d4db04004a0803c6b007000801208987850000bc806001b16c00526d3788003c080002b08000490ae601001e080f6ad00056480cc4a90040026080610f013ea080c0080151f03e060802e080346d003da4806208018a70098c081aa165dc401c00814cff00048c84e208255f10002788046248cdc00243c3d8c003e086114b0000288018183158000408001a500a3e0800c0f1ba800320800acf050f148052028e00001e08410cf0001ec80b0,
  0x935b90004889da0005b808007cf013f70817a080725501d414806a085ab80036080a535000c9c8024076704000c080817f002ae4801e08012df008ac0805a080015104d724808c4cf07c001214c690000a0a0d04001e08007b5042480804a0daa8c0006080031314d0e0803402203800120804aed0005c4800e1489b8002e4b26f4001a080135d02798880b808003714048c880200800b2d166138800a051b94005a026bb0004e5a74c406a403e764002e0800dd30c7e30801257b93400021ee548001808255a10000888090069868006408000c16df5f0812c0801b3b00118880ba0800281063714801a0803127070610802208001612caffc800208003e5085048800a0bf2d4001e0450d800080bfbd8008433130000360be7c5f000004801c0800833036564802639b4d000640800b470016f8806e0824ab1000104806608001e703d6608012,
  0x31740006201ea0c03a608013eb15555081680806c83002be0809e080af9900204480ae080e4f5002858801c062c10017a0860bcf0000b480da08492310001888006080025f01022c8004080055d0034a4802c080035b010214800c1c219c004c0800c9d06750c80124b36180006080085f24cdec802c1823cc00180bed44001208000590800199129171000c068fa800ee080021d1ee8448564080356f00eed481da35e980000808f7f91000010806008004a9017ef0802a01d4340070080ae4d000bdc800834c81c000c0802875001ed4804808028db0092fc800a08000d3060b70809c7d82780018086dc15000048800e49135400a208036e9029a688016223fd400b63e3030005a08168bb0027bc806a08000133919f8c03e08406a300005c8006028340000c0894775000028803058fe8800240801ecb00638080dc080c3e3007248806c08035510175b0801e4422fc005a0801df50831008038,
  0x8004070059dc805605ca8001300812f5b0025e08222a03764005413f2fc002c08128bf00179c80643ee4f40084102444002a08280150001c880ba05688c0002080f001001f40800c0800e21002a68808a080417b003ee481020807393000530803608009e3007d5c800c1810040028080130700414c806e74d02000040802363090e28806001e6480050080083f10f988800609f2685000014800403cbdc001a0800061168b90800a08000c5b3aaec81e20690e8000c0800971261140832409ce18028e767674002e08000b3125a0080240800a7b2402888018080002508002a12b9f69002a0f594c001408ff98500001480120802c770a12888064080e7890011a0803e27cbe4009a08002510243908042080002f08000358d0fcd00e6080076d8c19a0803402ce38008a30f174001e397f3800320800a9f0a6c0c8040080016702ba64801e08005a74dca788050080172702fa68801808abe8d000098819c,
  0x3f8414023a080028102ca10841e08ea87d0000248012027d500006082d0fb00015c802450a3cc00a4080047f04dc0c800c08011c5015554800a696c4800260744bc005a0801ec71324e880280800d0f0040f8808c08002cf6b37e080100800a2100c480806c080207702f1d8800208065f3000914801c758a0c000c17b854001a080001f202a60801c08001c906c9d8800e080079f12f74c803a08000530800269108fd900b6a869f4002e322b30024e08034ff009bec83e40880239000034814e080133734623080980800b1b0116208040083b74d00006080080800455018a90808a08004e10039bc800a0800071065dd880480800035170c58803c1f54e00030080156b00a8c0805008006f7291da0802a0da47c000cb5946c003a080c7d5000cc0802a0800151080022d010255003c797874000807ca5c001c0d5bc4001e25a670004a02dea400900801c4b009c4c804c080089f00276c818c08039a7001af48270,
  0x8002870836c0804c2d19c800120800c0b193c5c800c042b940018080010701d0f4801816110c0018080051119b114800608000ef080013306de91006008002dd022c508008080042d11d80080c001d180005a0800da300d58c8120080cbb9005f44802e6d39b0001e094cf6300000c804a08040b7001ca0801c082b1800540850a2f00018081b60828ca50006e4812801ae9403ba080ef4d0008f080be0fbe2c00780837547000204808c3e180c000a01f2a8002a7d0b5c000808027c102503c802e0800de7011c28803604461c002408002690c12fc800e54dca80006049d0c0010080011b5059d4801e02d6c0000ec85754007e08068b10004a880c403c5a0002608006df2e17dc8052080010108005150293110032080359b0008d4801e080011b4e27d0802a41207c00308b793c00a208199af0001e880240eddd0002e1000337008cf4801a080149900f8c0805e08017b900ca1480b0,
  0x7e30a40558024ed4004804b2b4001c903dd4005008020290ebaec803a930a080008059bb80018080a91b002638805808004cf015b588018074cb8002408008f500a410803c5e8eb800a2080cd49001254800c0a3a72d00000c809208000d308001b103f77900166e103c000208007577eb7988004080c2030083a08018796b9000060821fa1000084800e08000f1080010d099f29003a58005c0012082a1e500033080860801e8f02bbbc8006553258004c029640001208002090243e480a2090408002603aa2c012004e7dc001c0900cc05ea0800043058dc080ac08002a51bc6d8803098b5a8002a01f4c4004208000e505faf0803e227f6c00780483a400100fa614000208009eb005960803a0865f2900006c8048080002f080007107ad3d00207b530c008e0801273034a4080060800199574fa4803208000e9080010d14ff510016080016701289480da5b2a700018,
  0x8071d10002688340141558022a080035b2bda5c803c2b303c000c2b6f4c007c8c50d4002608e28df000040804c447798000c0800071080016f12b011000e0800d6929eb8c8028060d8c00061ae1b800326a07fc0066086f48100006880120809bbd0056a48028dc4a24005a0800ad90efc40802c085cd970000588028039d68001408083e9008e108018080230b000bc0806408028310059e880de08000ef2caaec817c0290cc0292080121f0051608236110a14022e0ece18006037cac8000408011d10104d080080801241049480809a085ae450000548044056bfc0052cdb8a00012080002f239c4c801a082cd190007288036080038f0800449009e1500460878e7500003080300800fd322ba50805001ab30002208072e3000504800608000a71f7e80800e0801bd705d88c80220801e130008a080021b93c4002a86b47800301202c80022a33b8400f60816bd3000168831a,
  0x80080f01a9dc805c1eaedc0006080a1ad00065080040800ae701cab8801a080d04b00124c80b8082b0c900039c8042337f8000060802615006c54804e080027710a898801435b690004608000a301a13c801e028bd80026870bcc000a19dd180078080187f214008802a07767c006008005171553648174437664025a22419800581422d800f0b9c8c800aa0800d8d0c7a9c82aa086e3db00015081500671d0000208000b5828fd48028080052976a19c80180800aed001aac800801acec00421d064800421d7c1c001e08008dd03bab880b42db69000426dc0f400580800259013c5c80142436ec0052080001f080008b587731003608202ff00087c802c0805921003f8c805e082ad9f0007508008024f40001c080046342efb8811a081e9c70003fc837208011d7037650801a1dcf44000c083ca2500006480722320c000240800f07001388800c080009501e7a0803c,
  0x802ce3000aec801ed27218001408052ab010960809604ae6c00ca080032b91a5e080cc0807507002fe8839e0f5b1c03b205fd48005a08006ad47610c800c0c4efc002a084d98004a08001f36fb45c80a6080033b007d88803609d46400020800515215278802a080a4c5005abc803c08f329500002c80067618a0004008085b7002160802008005b317e2e08064041f58007808079ff017dd880540823867000480803808000bf0c05f0803c09dcd1100000880420eeafc00660800293012308801208000e912652480520800fef00588080080800c07007210804001afd0000608000970e98a480c275a96000f61019a401380800853002054822e080065367d10883fc6ce17000a2042c64000a2e1a780024081451b0017d080420ad105100000c8012080173300361880b00aa788001e0801fbb02386480160800049bbcce0803c05cc880026469a5400222ad9680012,
  0x57c76000b408075d10002488286b91c0c00fc080a937004f4480bc080185512e9cc80584a636401d0092e1c00e409c799300001480900264f4003a05d090000c064ab8001409bbf590000108082080612d001c2c8026082c75f0001008010080137b048d20801aaff18c00042b2fcc000c08002a1046bcc802c08668bd00002c804208005d5054dd08016083634002a08000a3080016f06b6d1009003d710000e042ee402fa82700000f6057bd402f80dc014007204be40002408001e7a0345880122b7c7c001808004cf78ff54809c10b3e40002041708000a08002d7012f84800c0800137106bb4807885083c005008149270001ac80101100c400ae0d2f3000f0080012508002a500cc31000808f5c0001676ea74005008003f100443c800601bd5800600801bf70b9c988058080061f006eb8801a080122b056a34802a0800b510020308016,
  0x8043000360811299000354803cae861c001a08020ab001ce8800a0f83f40030080006d047e5c805c080042701b83c80300802b6d008ce48028096ad6500000c80364a403000b4031ff801164a65b4017a080da7d00021880b4080441700b7e08004080067f117468806e0804ed701342c803024f07c0414595d2c002e0800cf137c698800215ee94006a0800ce3072b40808c01eb3800160801b4f009d448012094758000605b584001e03e3d000e008008290946f08034057fa800508d0478001c08022e1000990801e08050ed00cd44804a08e2961000040801c0806e29000258804808004078a79c88006080044f025d4c8024080e1b5002fdc804208013d9005be0801811e17000620c77f79000004801e080ca250008f0801c08039e50029b8804e09343f500000c80840802c8107b71480120800359008d3080360849a170000fc80140803c89000a24806a08009497e7428800608026c9002b44806e,
  0x80023b0233c480380802737000d6c801008104bd000384800e0803bd7000ef08088080b8850041a0808a410e5c00060800a9319c8c080260816a4100055c80580800665007044802a032f7000420800493039da48296080013d1561c0c33498d7f80014142670001808001e703d7808012bf7c940024163c2400360800b5d031c8880345037c0004a1a392c00f008003c7034324817811ecec004e08048a101254080f80800a63009fb0807602d414000e08040df024e48804c080064912ebb0805425aad80006a18f5c003e02b480003a0800db706669c80143e8664005e0803afd0060788060020cb8006eb5cc6c048a08009f5231018800240ced400e808002a100aa0480260800d810163d8804608006f70859a48074080826f00066480820827e8d000420800e080a9310025ac804e088177f00002880540800265047d80805e04aea4001a08040b1040d90808a66d2dc0166,
  0x800fa112fe88802c1a0d4000100980a0005005248000040800049041ef880620800265012994805401fc54011847099400541c61c400189e3ebc0182036700007808359ff00007080100802e0101ad90808c0819489000cb880120800ae71510fc806a0800c0716c0e0800c037a280020090f9800de080420700104c80040365f4001e08008f90064f88020080038f0059d880040800943032340801a0262b40040080cce500018c82a601cec0005606562402aa08005abd104c082060b4e6c0010082181700018c8030080018502d39c801a083054b0009808024080151709f0c8801c08000d3042c008024085c68002a08001fd009f9c806208006d9081e6080180809ef5000310801c08000df06d4e8807a0d619c01b43b36dc001a083cb7d0000f88010d0f098002c69d7b000063cd28c00400b13fc00aa08199390000d080780956a250000208022,
  0x8005090d93fc8082160ea8004a080023907732c8006bfd2a8005e177dec00120a0cf800c01a6cb80020b0253800280802bbd000b588024080048b038a9080443205e800c408213010004808050194660004008005cf168c6080360800fbb0a3464805a2e7c40009ca3fb4800183cde1800a2049bb400560803e810022d88274132f0000b0025be0014808514c100003080c03fc1b000240416b80012083b7bf00020480360800fad01519880380801d35004bb880422b0d0c00600800d2d00341c800a08314270002d0805410927800a4080159b06b9008028310cb000980800833008480805a080b65f00a2bc805a044cc8019008030ef014f28812e2037ec02280ba523b00000481f00cf5940066b542200066080e7cd00045c806e749a08001e0801273006a648018080d0a3006f748066080010104a24080707a23200024,
  0x8004c709dd948042080078d034c38804e07e864008408007d3020d3c80da0802ccb007d60802861863005100801afb000db0801e8a1b8400f60833a25000258801408005a700b4a0803008004bd04c240800a32d27c00d40243ec003c08a281d000064803008002cf134bdc80600823c0500014c80067c3b2000640800449120b88800e081246900355480a00b3bd400123eef98001e08022850efd248060335afc000c9a6b54000e0810e890000f880400803bb900286880b001cf1802f20806c73000ef4805608017b90034488072082049100025c851004945c001c1d124c002a416e38005608017410df8a4804602a5d000780800fb50201c0808c0806b2d0004d8800408000e90dfe6080120800b1103ab6c8026080010f1222d08082080028305d354801e01a4f0000e080169f0114bc801c081348d00018c802aaefd680018081a8c3000108801e01c1340068355fcc0150,
  0x81603d000134802e0fa1a000065d7a3400060776280008559a6800469cfec401b20800a313e9d28813e0800ac101b2ec80520800bc3026c58806c055b9000124baa94000603a1a00008080017b08005cf01c0d10010a280d00006070374000e0795e8003c0867d000ba266404009a08469f900037881b208281c30003f4826204e6c0002a0808015002514834408041cb015e14803c085a5ab00008c800c18c2cc002e2d6318002a08030bf00146480540980dd300000c807e08005575fdc00800818707000fc08add2f000028804009eebf7000018802c0804801000560800408002dd07f4288012080a0f10001a4802c084e92500003480d202aed8008a13d194002e080d6af000a988002080022308002ab0430e500e808004bd952254801a38a080001008000c50d032080420884f1f00012c801e080011505b860802005b420001c554bc8001e25614c0018,
  0x8a616b0000608030080015d080017f071f410084dccbd80042cfc024002a080011933d020800205c59c0058299c4c0012c0c1c8002a07557c004e0505c802a2080422301933c810208007db001eb0835451b30800780817e970000b882760b8d54003a0367c800260804dcf015bbc801e0801ae300d9d08018080aac500922080420803afd007e7c804609add0001e07821c000c02c094002408000970728048042080000d2e3050802c08047e10007e8800408022f70167d0802401f8a800540800d8700612080060273fc000608001d3210858803c08004bd00bc1080600806faf000690801e0800445076ee48012046290002408008bd02e0f8800608310cd0005dc802a02d048000c052d70005a080597b0002dc80380800529019a8c807608d86a100006081bc080552b00b058827808563950002d8822c0ae060002008002f50286a08060088317900002080240827cb5000b38804e,
  0x80163d002b148006080004308003010b9461001e0800cfb005064803c08001b1008bec80e0080da09000c1480e20800e592e5e2881b82ba9f800fa0833c9b0005648012063960003886b6d0003c03cf8800100826db900007880300800c4100da5880244f9d70006c0800611005e9880b60714d40082025d5800a4080266900fe2080100213c00024080281300223880125cb3ec009c08025e100291c80ea08019cf02d7c8802c0557f0009608009c7548c1480060acc9ad000008802aca26140064087b9ef00003c815e0816a950000a082c4080089fd0bb9881f8080265905ebb881e6080385700653c80066cc6b0002e0800aa9080b748008080e2fd005f448010080059f00912c803c080b17f00588c80420800ce3059268800c08303e90003f0800c3abd680012081260d000234803886c7940078c3e56400220803fad00f450807e08010510018fc801e08003976182e8803201f714002a23fe600040,
  0xbe833f00000480cc0340dc00102e440c0044d8646c001c082429b00030c806c0800dc7003b04800e9f2b28007686ff4c01520800eb96aefe8800a040e24007a080004922448080040806db7001788801208047cb00039c80060870a8007e080567102ffc4812008016f7133c2c82640800257080045500fc0d0008080106900c074806a080019936db6080320800c6d01496c8022223b1800440807771014690809608006b90029cc804e080249b004ef88090117478001008000c707ab688020520148005a08002390800419011a1d005e049c6800d202a1ec00309c34a40032080201d0030b080a22c453c01a82cbb24015e02d34000780a219d1000010800608052ff038e9c804013f4dc0068373c84012c096f5c0330380f8400f65759f0006413bf48004410b880001cc51138003c08006170031b0804435f858000a2623ec0024,
  0x16b0f4002265bb780006080010d8a8d3c8060080035b0043bc800c080074b007fa480122844c0009608000df08005bf019f15003e1270a80034757230004e08017c9001d0480660800a6f06e9e8806c806490001e080564d00653481dc0800fa303152c80be7c9f8000e6be6ffc032208023f900a5f0829605eb7400280802fdb00242480b40800251080062b00c085005664d8600006084fe8f00004c802e0801bd1002aa8801806a5480014080f60b0003a0802401e5c800180804fa90128f8804e080011503457c803008023ad0007e4801608013d5126a80803c08006cd395f2880024694e4004c0800b8949230c803e080491f01ef70808e0800727004a34815c0803067001d64806c19a0dc0036080d493001098806e08010f32d0ed480ee0802d890190e080200348e0001e080616f000b84828e03758800d6228fb40062080341901e4d8803c08000e9010360807808007b50824b0818a081dca5000084808c,
  0x8000e900f4b882e298d62c024425353c00360823bcf000090800e12ffbc000a18c0c0003e055d5c005a0839f000361097d4006a080045d0924f080449223e800281981080042d3071c00622166d0001001dbb0006e2dfdcc00820802867002b508002080019901048c8090,
]

theorem S0 : RSFrame.seg 52999743000000 52999743997592 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010414400504514004510104504414010510500514414514114000404410510500114500514100114410114414010114110404414104004100414414404114010404004404500504515455114014545555454451455554515555551455555555455555541555555554514511515515514515515554515555514551554555455555555555515515555551555555555555555555515455555555515555555555555555555555555555555515555555455555555555555554555555555555555515555555555555555555555555555555555554555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999742991808 0x0 D0 8153 = true := by decide +kernel

theorem F : RSFrame.finOK 52999743000000 52999744000000 52999743997592 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010414400504514004510104504414010510500514414514114000404410510500114500514100114410114414010114110404414104004100414414404114010404004404500504515455114014545555454451455554515555551455555555455555541555555554514511515515514515515554515555514551554555455555555555515515555551555555555555555555515455555555515555555555555555555555555555555515555555455555555555555554555555555555555515555555555555555555555555555555555554555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999743 * 1000000 ≤ n → n < 52999744 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999743000000 52999742991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999743 <= b) (hhi : b < 52999744) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999743 52999744 RSData.cov b hb hlo hhi
