-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065074
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:20:04.123121+00:00
-- url     : https://prove2.me/submissions/7b8145ba-71af-4097-a7ca-cc8a63f77ef5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065074. Every even n in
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
  0x2079c017a08ad5000500fa7f0000494b19800de02480400180802597068a3c806e08000830e51c08004282d6800140811b2d004370801c02aeb80008080a82b00db688018095078005a080210d0152b4800c21344c0006080716901d9c080b4bf6c38001859ae08008a0392a400ac20ee24015c0801073059a3c818c08008f901ce3c810a0802bf3000688810c0672c0038008eadf90000408016080005902da1480e0080413f04751c807e055ca800300800ab5031fe880160807f7900362480264f9a000004080033b059898803804e148003408013bb109320805008002f903db80800a08001cd0299648048093f7b700000c8024080134500233480840801ca501449c800e0277300054bdce38004c0272700038054ec00096080044f71afd4803c0804f75001694803a0805c51004c98805408000b505b200802a7c0dac00300800be103e1cc962a,
  0x1b630003c08003130c90488036080fc59002f3480240809ded000bdc8024080020904329c806208009710932688054085fc15000070804c114c18060e0800101080051700fd1d001608032f30008708002292f640028080616f00036c80320805c87000ec88016080020b00fd2c802408030d103d82480a4080acf9006674806008004fd005c6c80220802a5f002a48805a0802c8700237c80ae11d138003e08005a701a324806c087d38300003480c02f420c00e8080280300eba4803c1791e4003cc536c4000683b93800560800ef900194c806008014330081c4814a0801381007d7880540848949000080806a08ea2f300003c8008099cbc002808015f710c9ec800c925914001e08000bf0153d880ae0801fe71085048090080052701b21c848804565c002a1672b800040818067000630801e080312d00051c80ae0820b6f000768802c5d3160000c02b8380030055718001e019a6c01184f140c024c,
  0x8029bf00eb9c8492080240502d4788064d35ed0001201c41c006608018e50106e080440801885007a08800a0824781000ec4817008363c500037480be080434f0013f8801a027014011215b8b000061020e4005002125400940800a7501a10c800c0801241004a9480249755f4002008135310007f4803408036e303588c803c065244001e0801849002400808017c300001208034f107e004806c1bf28c008208004a3004500805a030204006882c18c00becff600013451d35805341ebb70003a0b043c000e0a20a000760abadbb00000c800811434c0004080102b002e8c801a08001d3048148803c019e10002a0c415400340eaa4400260807b35004378803a0807a5900468c8054080b6290051b4821225ca08005a122174003a080083f167e8080080800641021c5080340805eb7000af880c608a434b0000b4801e080090773c4408018,
  0x806dcd0063108018021820007811ae30003008385690004f080765cb1c40224a19a7400604dfe94000a0b2758004207301400840899da500009c8396080395b001b3080c00459300008080000d126c40801808108af00025080060809037002d14800c1e8614006016d11c002208010f11e9be8806e04c744001c08041cb03069c804a304fc000406ce04000ae08054b30002ac818808001fd00cbbc82200803d3f00a02c80320800b990036d0800408d738002608001f308002ef00f3350172047bf801e2080834100020c81206623e4001606868800a2080094f001cec8026050b58006c05bea0003a8721e400540801d1b196d0480260803383007328804629d72c00020a2428009cbcc950016e0f1d6c007e031808001c01a8e0002a102da4005c0800e1d003634801605d1c800540fe7c000c2,
  0xba3a0003a02730c0026d435a000acdb016800384ad188007c01b1e0021208024dd0d4ce481c80800fd3000fec81ba085ccd500016881560800985007c2c803e08005f3015a30803c0a3648008a0802b6d005dec801c08002230800611006fcd000c2ade5400140208fc001003791400140800647d44fdc800a080238308ee308014080421f0006f88028080010d013ed880c03883f800987ef208000c183910002e04796401e83b9894000c08008a559284c80d0080009d08002870e63dd002c0802ce10017ec801e02378800521a846405060800337077b28801c081c8bf0003f081e20805d7900c88c8018080114506631c8040081f11d000eac802408015370a2f8480060803341008598800e081027d0013dc801eb6d010002252baa40086067a6000065aa894002a080005308002f50bcfc100344835e8004261f974007208011630070b080d2204114009e,
  0x80b989003dd4802a080032bc98aa880860808bbb0004e480220800d21006a9883b608000bf030f94824008000e308001eb01982d0160080008904f77c805013f844001e1095a00028036c90006808afee90000808024080023b018c688040041718017a080013d02894480f02acd2c0026094868003a2f976c0014240de4000a021dc8005008014cb001c1880422b564400066d9a9800181f8658005ea8ec3400ba0801a35002e98823a1fb9fc013a081a99f0000b083067973840012086ec0004808065930002f080840800445131678807203c004003c1f77ec004c120ec400b4080a87d0002f4805a08c848f000048800603663c006e0800a6f0027b081060803e230066cc8014080028100766c800605fe30001008004c7021e70806c08168890001388080080137b004858804008008230055388012080127101493480081f02ac00702ee0e40002,
  0x803ca70039a080c00992ecb000020803a080016708002510a86e5003cbfde4c004e0aefd80078b113680032334e4c008ac8e310026808099cb000420833e08004eb00453480720802141008ec0800c0803095012b38803c080f0a300041080940808e910005e880fc080009709c45081920801f4b03a7348020083e821000284801c06159c00740800355023a04800c055d0c00d629bde800082006f8005a080033b0d40d4800a605850002008075fb0001f080040265c8000e2c5cb4002e08024790f7d10805008014210966d0803408001752b1cb8800e0420d400a802c41c031e4c65800202034fec022a080a04f001318801608d2d9100003c80140800f250050b480481ec004002a08a96cf0000d0801e10002f5010a8c80101a4a14008c0802cad02c27c801c3c6a74004208000970ed9c0809c080012505098880a80805551023f88800c899220000c08002773f2148801e,
  0x80027706dfc4807234185807600818fad00064881700800bb70198e88034080004f18b9d080440800137080016f0e9b890084082243f00010080421cd8b4003c0c3eb40022c57b400048969030001e080028d0362c4801a08000d37001c0801208000a7080026b043e15000a080006708000ef07d779000602dfe40014176fe400c6081d9c30003b8801c080008b02be3080c808000e3659f00800a0714e40030a8ba84000c08021350141cc802c08002dd06a6cc806a080004366c8588002080025701bcac80f64cd04802a4080001d1f1310804208011ef01a964803c08003c7014334802a82c74000060800a75016af4803e08004a9464b28804808003011281e8804c08197770012f081680800f7f010d40811cc1044801f2080163300143c81f808005cb1cb53c80960724a8000405fd00000c080074f002d7880300803fad002208801ebcf61c00a4d04734002e02503800140805e0d000880806a0804c930011ac8026,
  0x81bcef0002a0816eb198c4019408018ad011a4c831e080a3f100206080300805c0001613344c001a080976f008aa0806a72206400420800529014118802a080b92f00018c806c6482dc004e10001a5044dc0807e0801b4f0133a48092080c9d9005aa0800c3127d8005a020e9c002459462c00060800abd003400801002256000440800935018248804808000b308002e303c4d9024c0804025006b508022080847700b67c86e037deac000c083dea900004c800a080521500a8008006080002b19b5f4803e0af759b000008806005a538001863f6f8002a2c8a8c005807208400260800d0300e5d8801c054f00000c1d7d38005008027a7028898805208006530233dc800c09f234007450f71c00360808c8f001948803c08019990128c0801008001b7012a208018083d75900015080ae08aaab300006c8054080280d01236c803c0816b3b0001d480840926dc000e081ebe90000b0802a,
  0x87fd4d00003080500223f00006080040900caf48060080161503b6bc800608003df939f68805e057174005608004bd5d5ed0806649144c001c0801675069dd480140800a1f003674804008002dd03321c80e61f9f58033c08031090162e084f80801f910038b0804015e4f0000c0c67c80012081d2fd000084808c037f8400400807d3b00024c80024b1778005e08001b7518d548036080003d080007f05e9b1004e08016db18ef34801e0809725002e6880320802c35001784802818188400084804ac00040208a40008d508cc001c080a05700051c80245767ec00360800bc300cbd0804a4affcc006408007450031bc8044077ccc000c0c3c73f00000481d40b3ccc0072080156b0a0eb8800a0807d63000eac801a080019108001cf0e498100280803d2d000c3080360811953001f8c801e02eb48001e080008908004c106ab3d000608010b11485c0802a305094009610000953a3bc0803c08002dd4700e88174,
  0xc3fd200018080694f000f30800e083bfd70003ec80ac0801931001a7c8036080010f2bef90808a080011b08008bf00c78d0026083b0cb000050860c080258100092882a008002092ae9788076080008b08001913e606540c250e1380048080460100474880100800b11022a88800c1588e0000c080023b076f38806c1438b0001211691c00180ba69c003c03a89c00064d6a48000c08050ed0318c0806e2cf71c0016046e48001808004fd0033a880380801ebb003ab880c408006df01a130802c0801b55000fe88030080184d001b288046030ef40024802e3c0002333880003c0c50f800c6115064006a024c78003003f8580084080050302c7c0852e080044335675483ba0804ad500513080180d7f4000140800a6f0379b8803680f21c000a24f558000c26d480000808010af0040f080420801949004ff48018080690d002084800a080013d0179b880380478a80004,
  0x3ba128003cc72860002a0811ca500199c8006245840000c08000c71b46a88012080adcb00016c803601ade80012209e6400180865f7100002c801e0ad3c8000a2c58fc000e08218b700012880062289d4003605cce000186460f000641fc00800ba101e14002a039c60002608043a900f07c8006112508001808087800b40801cb702ecf080400806ef900b6108014080d8d70058a880641bd44001160a35ac00ca769500050002bd000256045c54004a0e7bc000062551fc0016080c3a70016c88008080038b03b30880ca0b382c003e086c571000058801e0890ad9000124804c080a283004164803e0801a171652a8806054a9180034147f30002c1d3e78002e0289740008d246ac004c0805213003fe4802c080043f077eb480280805ddd01272c8050a442e40006080033dd948408010,
  0x22d81000dc08009ad002748803c082287f000de080685f6330006008156c7001d908216386114002208026830248a080960802dc70121bc801205edd0001e89162400360809e3b001f088108080021d08008db00766901080556f801340804c33001ea08058080753d00e43081560802ed30139d481041ddea4008a54d448000a080c24b000204800e0807c1b0007e880126fda74001808056e7000acc80224bca20002c0801633000fb880a212190401a2080d98100240080f605d8dc002a4eb4c0003608b022b00006c806223e390004e0808f1d00c97c80c6087aa8000a08006f1075b7c803e08006f7087a78805208003d10069fc80b6080862f000ea880586077880060080999b001ff880ea0809fdf0004bc801208012df006360808a085a95500005480201c5d54004607d28002ac024318032a08064c101b02482d0820a4c00a40bd49400160801d5d1773c08014,
  0x8004190419ac809c080c839002394806e08000831d994881960800a1300231c82e2101e08003c0432f000620803f910003d4808e08008dd018750815c08000b501867880140800f3101a770803404d3e8001a08071ad00d7248042211390009c30b588003a08009250b169c801e042d68005c0810a6f00091080220394ec00260cfdc0004808a742b00007080180803bc300ba80803406871800120836dcd0006b4804a08e22000d80808b0d00f3d0805a49283c0004080107900705c801a0816c0f0001c0809a080052f0cee74802602e040011a13b7dc0078080856f0025dc82e208000e908000ef07fd7902800819f15002328802a08d18c000c08035bf00965480328514b801cc835e9000860478840040033ad4000608002a5108558800e3d56ec015001c334001008037c900045c8080080134f1459348048088dfdd00004480401f4f940090052764003e,
  0x2d38a002180830abd00077080060e58f4008208000e301ab20802408003d701b0a880500804a4502e6a8803408ba4930000908156624e1c004a0a3630002a29ba6c0052096a080008422c78001c080a105002c7080c80800241080065300b08100900769a0002a0802ecd004c9c803c0800e5700246481360800f7f45c438809e055094000a1aad68004e08020c5000b04806e0800067080017b2856e1005408aa2d9000058805e4d132403680450ec01ce4b161000289aecc0002a808ddc007202b8d8000608000c518453c800e04c5a002be023bf400f46f9f0c000608000d34931d08008510fa0004c03772800142943a000a608010a3011bd480300804e2b0006248068080100300dce4800c669334001c081656b0008c4807459de440052080fa250005288032080e16100049c80d0134874017608022ed0017d8800a0806c550002ac803c,
  0x2492e000167fb4bc00b6023f18001247750c0036c2f8e800180655d800100cd878000601bbac00f26df8b80336116eb400940807939000d7480fc080254b01aed4808a080a5cb00445880660802329035eec804208275c5000d98809e080018d080614800408166a300204c80b00f046c00e2089caff0000608128081067300019080520c246c0140778c1c002a48189800040800815b2b81080149f6ba800960802e6f002e94808408017b301cbc4802808019150a6af480904ab3740054022ecc00540803f59043e6c80420cbcd000e60672a400040802027006e1c807a080435700a37880c4080051b66bca08018084f153000090801201dae400266b33c0001c080961f005bc8801e8a5d6c001e0695d000240800b3f48fdf8804a04fafc00600801115000f5c804608098870004f88054080022308003cb00f0c1039e08006a305a87480b2,
  0x22ad0000608003290078fc808c3c64e400e208002bd06ce58825a034d24001e0d821800b43b0350008a084b83f00026c81de02e1a00038bc771000580800565295f8080442979580016198a4400d458aeac003a081db000380af5400028c1f3b00068080d6e10007a080281170f000124df6ac0008080015b080037300bbcd00543d46e40010511284000e721b8801004d1fa8012e08003299d63048142095568006c08003ad00f000800805e39001120802cb7017bd4850a0800e6b0094f8804806cb58002c069130001608027b30107348086088efb50000e8805a074df4003a08001df0d55d0803e08171b9000fbc8112582090002a080003d30bcf480020800c07004dd8800a0a438bf00000c8020082d7330006148018020c6c00600796ac001e080236301f1d880820806e9300122480420801459000c308008,
  0x5913700046080098904b8ac800e0890d8003a08041e70202d4801eb051e800f60803cf101d91c82de1ea1b0010608019ed00f93c808a4cebd000800803c43001090801603567c00440a120c001e0800aa9005f0080220800e09001854801e0800233026b80805008000b30832a080300560800016ad62bc000e05978800b801c488001e0800265080026b03d4c5009805854c001c080008901d0948326080018d033ff8800c08001c1008fc0801c3ac8a801820804a0f0003f480ba081207700019081742b1978002408068c50011e0804c08c35ed000018812207d5c400ee0807b170134b88074890740000408006f1020c5880060813c250004bc801a081d4af0000e880281ef37800a8080058f080094d00292900c608001cd6a70ac80549ebdc4001e08008537b4d88800808016eb005518801cbb2f600072a5570c00420802a65092568800e0e845c00b408009f5012dac8202,
  0x801b2300ce20840008014450134a0809c080245f05c538801a5ccb04001008013d90060cc805a080443f024ae080080faa90003c10ce88005408002590338f0803a08001fd0430bc80500807507000b2c800a080a651001608803c0801b9d11fa30800e0800af11d7f4c801c080032b00a2fc80500800cc702ef1c804c0800a8507e7448032080069d4e9be08172d85d84002a08208010002588002081eae50009dc803c047f0c000a0daad80092081f5fd00050c80040814b4b000bc4809e089ce15000050828e6b2a8c003c1239bc004c08000e312816c810404b35c01a411752402640800fbb00543480641612ec0006082c4fd000c18801e080005302f43c803e0800ae7020120802808000c1054ab080a4b28418001c0804f49001710804e0800737cb52b48012080042540d4f0806611702400200806c67000a348034080b1dd00024c80120802c5901edc880380545f8042a45c69c00380807ba900062c805a,
  0x80467f00b574806c08223d90012e48012080010d01a400800c33e8c8001202727c000e043fe80064080035f07e4e08030080006b06cd8080d49d22a800ae346c9c0034080183712b1b4805408009052208b481dc02455405080803925000ccc800c08005810043bc804808f898d000054801e04224000a801f590005c080170f004508805808001010ce83880180bf718000808080cb000f0880060800409003e0c804808001e710555480300807d390006c480e808003d7004fec81ec08035d5003eac80200a1a5c001c08002dd01e0cc800c035e1400442d3eb400060b0b00005a3d13cc005aa47d180054080016f0800209079a51001e08060f50052fc800a08081530004e08002080e9030022f480420801a6b059588805211a62400920839c4100017080727830bc03a008050c902f3dc808609abe0002208739c0054080188f039aa480a2080010101c2908054bda8d80014,
  0xa6c8400a81ce91c002819221c00840858ced00003c80780800de75b0e3c802c01ef4c00040832b9300072c802c080151706bdf4808a08003fb0061d0807008000ad01ebd080780652e0005c09f35850000088024080020b2e252080d60837769000144809608006410028f880304698d800923cba6400240801f0d01550c804e105520002414e8b8006614959c002201b1f800c658514401160802cff03ceb0821047d9b0029a0b810c000a080665b00760880243841e0000808005b3013f70801808011590089608052080024108006a300d4ad004e023a6000322490a403f0080095f0eff9c800a080041b009b2880300803ad50049f8802c0d3e70002808000df275a008048080d9ff000210800e04510c00340801223019f148020ad55ec00460806ff500cba08006028ac4001e080586f0006788060c673c8008601b3ec0034080003d09b8d48054,
  0x826a9b000484809408008ef017124806e476210000c080069d26e1f8801609bf1c0072080959b000858803e2f63cc00cc0cbc840148065ebc047c2360a40048080175d019e3481500803e65023bb4805e5138400032080092f7ab94c8016083e2c70000908012367fd4002a0dabf8001a08058550003d4806608003c718ef188028182ad80042050fac00240e3b8c0032a3f20800b80721f8009678d3ec002a059bc800140804d590028a0803408b2a80012080067f0195b4804e51c1f8006008009e308bcf880080805215011488805a0801f01033cc4806c467e7c01924e8be8000c0801357011720805a0800c9501d60c809408d871500005480c8080112d012b8c80700450fc00541dd204001a0905a802ee576d9403102362a40006080e0b7002310801e08026290081cc805401f134005a0836fef0001988002,
  0x802e010016448140082f54300008c807c02bbb400e608006830029b0807c08016cf03b1d88320b8fa980240080262709603880240802a01006b3080de134b1c007808269b100011c802e0c34f800020800b99040b8c803a08001070cdd10804808490130001e0801808001bb0096908024048198001202eddc003c0817a1d0000fc806e0805a2f004b708010031f50001a080cec90001cc80220801843003df8807e37ddcc00960829b1500069080440801d3f0019b8800c7819f0004608003f15b07ac805009c61a7000014807608009a304cc3880aa0800445078e8484b4080011913fb24825e872880000208070ab0004c4804e0802327007460801ed10ce400160809257000528801e080033d0099fc814a08000970800371052c39003608492400140816fa90000d480060802fed0133a8805e080074b004e9c806e0c3850007e053bc4000a082738b0001e08014041fc8001c3e6100007246de5c0014,
  0x80387d00144c82b2220ad003380800e4b1d660081ba1b7164000e0800ceb0d0f30801c07de68001a0800427005f6c80420800955005180810e080139300142c8022080670300fa20802022b6e0001c278208000c0800409005370803e081bfb90001e480240d98f40048080760f000bcc804049be0400420e7d380002085297500007c801e28aaf800640802bcd091e30800c031428008c0801dc5000e008060080181d0035c08120080052703b3008130377a60014c08003d108007e10044c9013c083534d0000f0843a0eb07c00ac080003d0a6aac8030080085d018fe480de113a48002c08002651195d0800a08000c508001cf106b2500c2080037101c1f880460c63fc00200800ce500281c8018080041902324c8048080016f00c9f480363139c0001c01f7580002080010d0127ac800a02c9d0001408000ef00f958805408011ef120aa0812408002e7d3ebb8803c0800a215906a080621114cc0034,
  0x8015050096d080101b07b0001252cfbc0002080ca39001e28801808155f3000268803033f26800160811e2b000d7480a40235ac01aa024a70001002b4d001a6a3675c0564a2ea1c00300802363000884809608017bf00b81080180b96c0000408ccb3b0000488036412c2c000608006f7009e408024024df8001a080096b143d04802208002e730360080ae08018df000eac80200800a8b75e7ac8034080045d017f7c8006080023b00b790800208003f500afb480700569f4007e08886ed00003080140278c8003402c880006c05eff80042105564002c04b99400040b9634001e08361d50004f88012089703300003c8096080b94700016880180801d7b0014b8801809c4875000018801a321524002e080f80b00034880a80803f7d0005e8804202af9c00180823af10002ac80240572dc001a06e93800be08021a10123cc80960800137080025f07dfa10126,
  0x115ddc00540822a1b000084801a211628000408000a3019c2080120820c7d0013a48002087c0e100006880180842deb000368803444e62000080802195007870802416c118006446218000aa02c8c4011e08012fd019230817c080467f04d28881b60801543000df480880c1a1c002c08001a3013c348010081e2c900009c808c08018550012c4807e080ad5f0009108120474770002a5aba2c0046522e7000080837e8b000040804208092a100d334807608013270241b0806e089564001e027dd800280802519007b78803001d35801c20804417042054804808006d31a83ec810e0708a803120b4c9c03080811d110000d4805808003df930dd4800c080000b08003d125afdd006e01c880001c13b5b8001202097c00480800fad0018cc80620800b510016d0801e0cb5840040208044000e08009056306b8806608080ab00466480520800469045b88801a080103f4c0ed48042,
  0x80004708003ad0880b1000c0800ae716e97880720805b3d0090e48294080015d080029300c78d00600f49d4005008002875848b4801c08004d503efac801e080116f0ff5b880381ba358005e080833f00f59480487be6340050255c74016c0800305006b04822408010795415bc80240804dfb00a25c800c086f1130000dc8054154bac00360800e213a01c8809a08230d100009c8182082736b0006b080900a6e1003b841b7a0006008003a9375960808a03c23400028044180012080017b01c9cc8066d88a3800040800c619ba990801808018a704d8e0802408001010eae58803613d424002024b7ec0018424e6400760801e4d0deb1081e2ab08a4001008006bb47ed348030080226707680c80d2080a5a900c6a881a603cb2c00460fe5b00398080c5a10003208034b206080012896e440008082dbe10002cc801005460c001a0a69f0009a07725c0096035a900006,
  0x1209bc000403e67c005415af8c001a31511000ae080080f00d16c80cc080625100244480b458277c000a08013df003000801a7d5d2c007c0a689b100000c805c0804d6500ab1c80461007d00008046e8000780da59000100800a7f0087308038080006539a4008064080130d00d51881a00803db500755883f01a1c98004c0802a1d004f808042080134507f40480540800fd900285c80800809cc100020c8028080c719001164815c0806751010f2c802a01b798002414409000ea08000df08001c12095bd0008067fac003c08007eb9c1e2c801c080191500453c80742f26240102316a300058080007108000fb031381000c080061700640880060764ac000e0582400006080ca5b003bbc8042080037341f5908148080060d0029a0817c080038f00432881321bb1d401c20800043080004f07ec4101140802e97000608804c04c68000de098a3c0014067dec008a020c38001c,
  0x8000c76a1418801205e314002a08350e1000690804a0800a75140b64801c080107b00122480560482480036944ac400241332bc00362bc088000a08019fd0017648042080109d05ac6080ea08012af04ff8c80c6080002f098940806808343570000b080823cfaa403e6080002906ea2080d04eed0000fe01fdcc0132081423d0029e0807c1599180042080892d00030c8032055dc000300e59a0004c08030e5007bd880060807621004ac4802608072d700031080180220c00058a7e1d000448624980036080556f001774801cb32cd4006608051cb0005e880420f7494016e13aaa8001a9740b400182401840006080014b08003df045039003649da5c0040080298700087c802a72b6b80086080fbb1004a8480769105900026080151f007364803007525400660800c5f002c38858008025e1007f9880fcb306a0008a0ff87c005c,
  0x2437800680b61b8002a0961cc01ae087f0bb00007880c6d1d63c0006080307d001170803808194c30019a080120803745002ac4806606be90000a08004819795b4803c080844100201c801805829c00540bd444039e02ae5000420820759000d3480940802ea5000f54802008008e902146c81441d3dac001c080285d01db5c80560db0980028080220f00d788807408010a519e200802808074e10003f0803c43f1b8000601ed5c0032080139f01236880540804d27001520803006f940003408003d100b778803242f7540010037bcc003c1fb8dc006210782800227787dc008a0807d3f0003c080200800a2100e000800c0800e5d005ab8801c08001b70800223025c5100a8bc106000485abb500044081bb09001d3881a82a47b80704080307100ded080160800e1709899480387bd21400060818f1100152880420fa244003621b3480088,
  0x80147501ead4819e08003e5006510805008027af01a8908048080018506e8c0804e020d4c00ae08002bd00759880ee080020900b9dc803075381c001e0800a31016b3080749aed8800180858c0300030881da080169f03bb6c807008004fd1e861c80060804a6b0250f8802c080035f27f8c0804c894a6800a408111bf0000e0807e06629c000a08008dd9ad2b08014026c78003c2138b000340818901001368800c080187100fab080500833c1d0001708040062a90034805238001563dc7dc0020083550d00021480100800eb100e094805408006c50f858c80080d224400e84f986c014a08091f90088c883c00814d3100310880085ed828002806b14800200802abb016f8880280803afd007ea880140838c030007408006080074b004c0c806015bf2400721495f000602cb630001e18eef400a8144b9c00102222f4002c12a2c40042080f4c30005988010,
  0x8000df3f1848804a3bbd6c003a5b554004da080a8c70020dc820408042430095f4801a0f4990001208a6d4003a08006fb0036d8802c0cef2000360802b7b002dac801808008bd055acc80100c963c00500801607013b2c8010081b4f7000ccc801aade0d0004681126c006e64ecb80064080003b1e52808036080058f05a69c80923cd2500066460c8400340805c7d007164818c0722f403de08160b10026e8841a08289670000b480900805a8500ad1c8014080db25000224807e0270b00036080e3290051ac80305217ac00160f3d38002c030e6000400800b5701eba08026024a5400289b8854000e146b78001e17a614003c0804e91002534803c36bd2c0004080079f016be4804a080299b003da0800c08080230041a8803a080dd350074348006080031d25f608804ac493c4003001a1bc014808043e1005e148092080c17900016082da,
  0x80049301ac7c800608003b30e628080020805ed900cb74800a0a7bf8002a08010e72ef07480423745b000320800b6f1118cc8082086ad17000168806c0800061beb750803808008051ffa20800a0800b290020048024d581e400486f3ad400020da650005408003f58007f8800408660d90000c0802408012410032b880720f2574003808011d101658c80280800035080004f2107bd002c02d31403520804cf3008358807e08028bd002f648066366c3002b4156fe8024a3ff54c000c0803d3f01b51c801e08000292727c0805005ee20002208006556122c480061a211000320840d27000064802a22ea28000a0800fa1013a64800c08001c119f38c807e08002330089d0800e526b34010e0c4088000a095ba400300815d1b000c3c802a76929000381630000018082663f00017081988d1d6001cc0801391110f888008080dd6f000208800408000650972f08038080023b08002bd00c081001c,
  0x28e77402a608006fd11b7a0800e89de3c0006080060d022358803c080c55f000280806411c62800c6080340f0073a4812e080010f080037300d4310030080a693000170801608001f74f3b0c807201c1a000ce08007c3004f24815688011800280803023017898805619414c003418e28c00141ec10c00780801ae300143c800a159ac8001202d774000e389728003c0800eb9103eb080a008001c114259080a20809c2f002a0c81d606d3a0049008000430d0680800c08006df0efb98800e106a74000a087646b000048804808001b14340b8802039981800100916980038416818006c080008b08004b1066b0100b408068e100a448800a59859c006c080143305139c800c081223500045c80440740cc007c08479bf00024c813a0404e0002a08008210af3fc84802ef624001c77b44c003e10000b5100b28801c0801a7b0d34a0806e080051700b504805e0805db9004098801e,
  0x80004f09a188803008047ed001428803602dc540042080082901312880c6080283f00374480320800b1b6c147880544b1fd0002a11c2e4001808017f50aefbc80040d797c003e0816073000278804665040c001a08000ad01470880d608041cb006dd4800e080152502b940812c09ced802400b79880010080007108002d7068cb90626081756d00295c80220801025001cc880140731b0000c0802947009a88801cb0d3c000783abf3000a208012373ee734801408063170052e48004080079d0c726c80800802b6f04a23c805808001cd0569dc805a0804c570160f8801e4ac1e400680816b1d0000ac800428faf400180800409041ed4802a088713d0000608038159d70000c0800a7b001b68802808042890013988066217c5c0038048b5c005e0800503008910808a08003df0086dc805a0801a510088f8802a3a0b8400260737d8000a08003cb004824814008002bdabef5c804870294c010c,
  0x8001610800293013519003c082ef00008269e00003a08051a1000ec4800208036cd013868810c080a3e1007e90810414ef8800300803ca7026a2880b4465220009a080016f0ae51c801208030bf010ab8801806f40800360802a83012e3480060801ecb04fda080743dffb800b261ae7401080808bfd0050c483c8080040703837480780814e13000c9480641397dc00206d45cc005a080276b001828806408001a31cc5c0804808590cf000030809e03d4bc01aa08033470838a0802a08c56400043a00440012080007f08000d3026a6100420d49c4003c080c39d001ee4816a0a73f0001e080259d0414ec80280a6cd4001e0802bf90018d8806c48fe70003208086a500023c80048b24440066082df83000a688114080025703d1d0817c03252801bc42ad2002880fed70002a3ebe2c0100023424002a080080f03d1e880420859e9f000114803258d3c00004,
  0x4429d0007e5d5794007e080d387000de8835e0802aeb022d4c824e08011470689e08012282b0c003a0199c8002426f1c000380842bd70002308030080443b004bd0804608000c70800427034f75005c080017f21050c80480854f7100004c801608015bb321990802c0bba180028080143b004ff8804a080159b006f7480580806f85008994806208027370043c081f8082154b00047080940802add01e618806e36fde4001c05450400c01911e400203d4b3c00480b954c01b428c40403980804aed0009c4802209912130000188008080045d1b3ff880300802d43003a4880ac08010af0094e0800801c9300004080ca7f00190880860804453001954800c0800ce35499bc8076243fa800180806f53001638806e08038a701b37c80dc42728400e4082b35100065480bc4fe09401da52d84001920241ac001c080098961235480307a2704017008045a30229cc820a0830f230001908004,
  0x57c3800b8080058f35fda8803808026050d8ec8835e01baa4026c0804f7b00142c800a03678000140237b8001208010c901750c800a0bcca000e40800d690b16d8801e0811f8700023480e60801e2b047cf080522346b4004e0804fbb0066f0801405b6e8001608003770c16ec81a60802dd3027cd0803c05bd0800240801d35000e5080061e38d40040087b50300018c800e28cc48001005aa98003c0819f25000090809808001cd0ae7408072080118d0025ac812a080dde9002a18824c255210002608698f500020c84844c3cd400ea048df8000c08001df3aeb708030080115f00e25080063a7acc008006a454002808001a300b2ec80626aaf90000cbb871800100804e91004a58805608059030016c480181eb084002a080109300408880180e753800640822591000810807e0801d87004ac48086035968020e08000b308001f30bc5d5003684b7c00068,
  0x800bcb0057d4808e847878001a08027530062fc801e0803b89067a9880180802351027ce88058aa1a38002a0812dbb0008c4802408f2e8500003c807a0801565006e6881a408030c70053f0851608041e704094c80220800305086d60800e08028c100155c810c0805045000834800c08321d300006c802408001df0155dc803e01cf7000280807d75013ec08030080032903042080200803d9d036560800a03e6ac00260808d910013c08010081ad3b0002a080540800cfb06bd4880060818d6d0010ec803c05d1a400f00801de100c6e4801e02548800360843027000144800e08017e9002090804c3dada800b0382e880268080243d088ab8800c080bfdd00801080080447a0004608005cf05832c802a2a3c00008c5ba3f8008408001150b5060801808026dd0023b08016080046923aa1480180800449a2faec80260635c8005852f0080018091ea4d000018800608002834223f4800e72c80000a89e533001d4,
  0xa0e93900000c80b458119c01c408582970001f4823e080970f002cd0830241e70c004e39665000101836900002d7f924000a08029050b57e880180804b0b005a18801408000610b6b00804e0801421377cd480300801d1b00e27c800c0800b290022e48048087b4db00010c804e080958900ddc0808e01b66c0054080064d20b0bc8048080335f0835a48002290a88002808001cd0098e880120800fd101f0a48068086c30b000034801ed738a8006a0802a2500e57481a408000b506005484dc59d16c0166081fa6b0003a88006080268101086c80420801cf30924d8802c08000a701ee20802a20d49c007202a7480064aaca60009008008bd7a304080022ee26c001e0801297057800803008002ab01cf60805407a6f800a21301fc0064508434007807ee7c000e747be00018083a2e90006d080700806da500021080060493a4000e08008a58d4ec8805408001d30112008216,
  0x812c5300212c8042080048b01da08800a08011630067448024080f2a700159c80d29523680026027d54005a081d50f000328802ab1e7140178423aec00360298f8000808018370e1b788010081ee170017b880b4080058f02cd0080860807cdb00b1d4813c0800e1d00962480f60800d8b0cd3b08008080010f07888080120800c77009b8c80400b667c003c0337bc001a08013d5000f508018056000005808006a30edcf0802008056ad00c4f0805e0803bf500098480541000053a047b48170a0d44405760800065080008b04a3e100102a17400078080092b092070801e080176300ec948030b763840006080f18d00076880200802911000ed8800a08003010800599005d0d004e02c868005c080026b0fa78080224fb204004208010690032288008065ed8007e6a8a5400b80805cd1020394800c0dd5a400020800101080013d0148a1001e095f3b300001c803a335c70018608002950ab8c4804408089d10090bc80a0,
  0x28fcc00160806e3b0098d0803c0809b8d0057a88018d06ba8003c080a10f007b908012080050b004884802008080950041fc80240d83c4003a0801bbf001e3080060822f5d000e64808608000f103c248804621fedc00360315c0003cb9d468001208001c90233ac804a0d2df000f076d470007204ae6c007cab717c005a024a20005a03cd4403f206a9d800300803437000cf88052080010d08002ab01203d00f00801da70061a484040800e3500472c805a01e1b8001608b1b23000024800808001b7051a048064c8dda400260342c8002a080091d00b2fc800a080006d0800641048f310008080dea10001a08082084ce4001e2816a000021892b400361c1a500022080b440098080052f01fe64805e080189b0069c08008080025f17e8d08042080055700e93c808e07fcb000e008001010902b082a644bb34019c206244007e08021f50d80908002,
  0x800e4b065b5c803202b5080058080033b06e208802c0803ab7014680808a6e17dc000a08092d70001c88008d0aa98006408005171abf8080a401ba28033c080e611004e40831e32b784003a08000b3152a308006c4cdac00d81652c400140803929015a5480040801b23006f3c809c081411f0016bc802a0800f0702b938806e4b79dc004608000c11a68b0800c0800829003c48802c099040000408040f9045168800808241390002a8805207d9340012080044f009060802608431150000f480c0080020b013de4820a0805855007c008048080067f02f9308010034e9000660ca3d4008c08035c30091f480de080480b00251084b0080074b005db08028209a0000bab70d2c001e08008db050370800c123e88000608016450018fc800c1c7f6400180cf5ac0042081bc710001e080189601b000960479ac000e08412550000b880040490e0002408067e5003d08806e,
  0x8020b1000984802606cad00084085bf800280800043079b18808a080001d1afdb4817c08001bb00ced4810e0802225000f7081f6080c0b300020481082bbbf4003808022310d55b480060802383002fa88052082448100009c81fe124098001208005ad0b5644802a08005b32e14c0805615ae4400fc08049e5000334801e255ee0003608d62230000748018080008b080011b810c4500541f3154004608028db0126f0803008002e70800503010b31003609cffc00baa14690001408002dd02f968817409e8c001480ab450025a02530404ae08000e504182080441a61380006080ed370003f4800a5babc8005456e290002a06de840086080125f013fd080889d42200054020208003c08cc400074080a72300552880280800305a03908802a080563901cb6c8024080c25d0001d48006028c2000320801b471463fc80400805a290019a480ec026be40012060200000a,
  0x9bdc400a60801b550034f8802008039e50282b8820408006a3002bf080d808001990800223032201006a063ccc001e080010d011850803c080083f0c631880a401a1b0006a27789c01380808c0b00117c81160800a9f6c994080124dfb24002808000e9080016101233d000e0801253000ef080b215e94c002008000b30fd41480460f3f0000060804ac5002ebc800608065b9008a18805009380800640800aa90bef80800e0a63e4005e0801609018108800815a2e800540801421087a3080d8080fa51001540821c080206502c2b88294080058f0145a083f6080da510081bc808a08060d90002e08010080038b0051c0802a042d74001e080c37100069080180ea90000062b221c0072447e700068080161b099140801e6d5424006402deac00060880500018020400002403caf800140b75f000100800757009c90801e080fdb7003084805c0800265051494800a06da580066,
  0x801c090714648064082afd1000b4c81f883772c00120a1f40002a29ca3c008001dd440066081b6550002e08078082fb4f00011080700826b0024c857328002603ed8c003008028d90052ac805a080187d0119d88018080275f049d0880129d7344000a08003f103def080aa09bd5c000a08029bf000d988008080a1b7002ba8803609790401600801af3001c1483d408009437c42cc80d60800b89004e7880786c4ea8001477ebe0002e01b5640012083a6e10004208200082a7fd0005e0806403cbe80050144e78001002b9080014974050004ed4cbfc004608002d725f8d880200800e570026988046d4cf4c0032024dd80078080075501169880ee080c461005934802a09e0e800803e3e28002e08006bb003894835089b7a4001e08001f799b9008016080020b632ea4801e08ae28002cce87c0006a0241a40014,
  0x83d82b0000c8804e080080f09e9fc80104fece4001837fc5c000608013eb30b640801abfc23c004608002a500690080c8080001d13817080300810d00064080fdf300067880200813f990000c880280800c89013128803008005770d5fd8806612e3dc001404d0e400940d68fc009c082e5b500054c8008c2332400960f2128033c08000b5d01fb083f602798c001c12a0740062055b680004080014b0421e080360802f4d02d7ec802a080e2af0005a0801208df90f00006c805c0801b8302874481200800503004bc48018096d94007613d5f8005c08001b106a490803a18000117e7aac8026c3a9f000068603740042123c2000ca0d2a44001208000b342cf4880184e93d80006762b0400120800fe9001788802a086d09100012c800c01d4e40066029850001808010c10012608084088177f0000788414080009d08003470a5f31001801f3800032,
  0x803c970111fc804401fce4008215fbb800a2080160f000f3c8518080154101d4a4801213ea0000b408638f900003880a00801367044808801a0800b8d05c93c802227576000249eeab8000c080042700438080320800a6376960c80400a0834f00000c80a4098312700001c80ac0320dc017a4d521800f63f7d1c0030080156500bafc801e080cbff003180801a08012731650348072cacd68006a088738b00005480b408002bd01da6c800e0a0670001208001d30b005480345f49e4001228afa0000251a9fc00a608008235e52d0802c9851d8001e08020470a1da4800a0800107080018d02ab59002a0800e2f09e8d4804a01c28000880800dff09ec70801a080020b055e4c8018022abc00301f90fc006608007d3006460844a610da401ec080113944d0448082b9c0100006087cb4900003c8014080075798e2ac80521fad4800ec080828500094080820805e27007adc8002,
  0x181a7000680935c6b000040807830a970007c0802923095148852a0885aa500004c81d203be20008403c048009208008ef08aa94802a01e0a0001c7a85a800e00a62d770000088012036cf4005e5dfbb80006080043f036204802c0801a511d567c8022081495d0034e0803e271c940030081b8a7000874806a08002ab56b29080304c9ad000e6236074001602dcd8009e08036f700047c800a036798001e2141f4013448f36403d804ac84001c080161500d86c82f6080060d0054108076074d3c0006943a88003c173160003608012cd000fcc80141d5c6c007808007bb09217c805203676800620800d87002cfc80a66a9e18001204d424004408dbf41000014804608000a3080017f033db100260801319007acc805401e934001c080049304248c800208024fb03e90080701714e0002c0800a6731f79880040804513014340804e,
  0x8011831a83e0836208005178ae6cc80520802285002e68811a080012561d034803e080c93d00023880120267c4007e02fd58007208000b320c26c80120800233008de0803c080650b000a288030080aeb90079e8802407ea000076080139f0021e4800c081032b0042248024080017510b42c807208163c90007508014080143b007ef88006081773500010480180f5ccc00a01a13cc001a05a2f800460800167016044830c0973ec04be08000e3080064d028a09006c05dd0000341138f8006010007eb036c188002d30a6c002e0812f4f0001988014397f70000c0800371100fb8805a3491bc003c0808a5f00125c803408002f90e54dc801208001cd73cf808054080060700acc88018080e329000138800208014330038cc803408007b500338480020801885000d18803a080263f005ea480062c941800500547e80040080015123fd18801226424c0036081421f001cc8802c18d3300006080177b044cd4800a,
  0x8000d308001a313d0a1001a023524000a315c480042141d1400d26c6690022a0800ac1003cec80f40803c35000864800c080013d8c7dbc801a3b4e08009a0802ba30023f480a808059f3018ce48056034e28004c0800335012f6080bc416fc80048085afc50001d880400800223012fa88036080062300665480622e9168001674c57400ec2b770400040a9bc0f00000c81700809053002ef4805404fd3c021c0402bc01360261300018080004911130080420807381006c248012080010d05a3a8800c01d34000380c84b00012035c84014a033b3800523befd4008c080fc290002448054080070908092480cc0809e0b0009dc80be10005fb01c9e0803e08030010068ec80280800647041d84810408028070017fc809449c74c003e08007c92dc4b8801e0800e8f0029cc8064080008906d3448012080048113680080240196f8004e15f2040014081e96700016483ca,
  0x8687d7000030801402322802ee6634640066053120000404cf08002408198af000090804489309800120801615152354803a025950002a08011c500558c80a808000b305036480ba5259a80006ce1a44005a08080db00a668801e080626500065480120800071080016f08d5890074082b0e500007080180800c910041608070080005908000e502a3010078061ad0012008004270800449006d51007e1f803c0132021570003c08015d703a72882060804c15000bec802a0800599002cd880182907c800420800d13033e14804066c2c4001a08051df0093d080163ed3e4004408273b90002e481cc02d99c00442a430c000c2a180400280801051005e74805408004cd003b3482300962d400c41827fc00080801b230a1a8c80288e5504002a0800869010590809808002e300f880811a0800e3b017954824c08140dd00347c818608079d5000ff88028108708000c0806ac10015c08030,
  0x23a528003cd7c9400044080574700047880f68d4d2400a840451c0046154b30009c05abe8002c08004492721e0803c0801b8300c9f8805aa76e54002e0274080084080109103e850812c4d4b5801ac38b160037c0808c8f01006881680800119acf4b8807808000a3087438808a081d41f00009c8032088a3550000b080840802d9d0287f8801ca0911000680804453001760806c080413b007198800408030fd0279008014080570502c738801c03612001c8040530003e08098c300035c80040800059028e54806201fb98006008051f50049a8800608913c9000034816c11909400b047a034001008016f909edcc800c0804c57011b44803e1264f0004c4a422800261235b400480800fd101a48c80900801a3f1a032c81ea08013430017b881a067266800c61fb484019e080266501dde08066080016700c994800a07494000620800293099e9c8046,
  0x800e2f060ef480f20b4894d000008807c1a2320000c06f2e8001e086f79f0001a48036080006b0254a08006080099b321dec806803580c01ae0807b19000468827c0800935080094f001951003603afbc001402c17400ba7f811800280c28f8002c08007c9010c0082e0080043f00ec408020080dfa3003a008024054248001e08004ff010d2c801e083f00d000440800c08117310001188004080023908fee0802c22f6a8006004ddb8006032372801fc30ba3000183289e000240822ce70002e88050080bfb90028a880280801d5d0050e8802a08019fd1929cc805c0ad324004801bf0400dc2e44b40062080135d021ad0853403b54800b8d4af18003e08006fd0567ac8040080082301debc808016cb94002a01a9a80024080b1110008208078079f90000a0800251026a8480721538b800085c8048000608079ab00160c804270d9480010,
  0x15215401740855ee300003c810419434402980aa6c400e6080e68f00032880c4422250000208024a10097ac800c077a8c0004080017f3f11f4809869904c0018c0f3d40030080471701e4cc804c04afac01620803ec9001fb0800c081b72d000498803008002230855d880140cf290001e08001a50500e4800a08001eb00c540809e8f4bd4002a084a7ad000070802a0800dab00151c802e080275301770081401ac980035408000bf08000f11ac76900f0088818900006882dc080ae590011c080541186480016080013d080021d0c5635001e080e3fb0002d08020ca8fd0000c08041ab00c2a8801c080020bcbefe080c651f8c4004e0803541000b2880020800fa7010aa4802808694250001a4800e1bb1e8003a0808fd500051c801e137d48001a21d5c400dc16b474005a080cf79006618803208d5b4d00007c80225970f0000679676400960f8e98003e04c48c0070,
  0xc538fc00a20801b91000a70800a42155400b4080ce650008dc807a08165b30002208024080097701ab5880220fa43400a8080033501dbbc822808001010120cc811c080266901f8dc820a032cf80034080022d3c3a80800874bfd00034087388300013880660800c25001b3c803c0800aab031a7c8062080078b00a9008030049660003008018d70e8040800408003a92191f882f4d91fd0000608f2dbf00002480e008001b111ca5c80040808a7900932480989c04cc000a1b16f80014080141b12ad30810c080c01100046882a008003fd0f5dd880248d62100014080268300089880b4081c4410000a08064184188006e0804723000c4480480800295bef16c806cc3c544005408050ed01ca2c80d213290800100801625002e688018100c68001e08006d9061a34801208038b70032e8800208005810839d4809001d5f4004808773290001548004082001d0000e481760801de101c37080781ced4001ae,
  0x4a6d44011e08014330394e08224083d9210005a88066080020b080033b0150f5001e73ba9000640806c91008ef88020459298003c0801db3010df0801c080008308004e102bae9006c08002a503504080d4aee9a8003c0801a4d017a20805401e3880060080d5f500615880360626cc003a0800ef9004e18808c0804bb50040c0806408002832fc6e884ec08449f900006080260800e210a5c1c801c0801ebb00f39c8006733dd00026080038f40069c801c08004fd027e3480620800e5d28ec98800ccb5d90000c0809737008af8801002fc280048080033d07f5a8802c0801f7500ca10813c02fe68006804d768005408006c5080079d003a61001039708001527854640256083e5000c22e84dc00ba080349d000488805e080023908006070115ed006c078d44005c90c65c0046062e2001e80800a75026e10800a081c8530000cc8002093d58000a08000bf2d612c8056080dbcd0002088040080154109eb988092,
  0x8005932f95e8803621440c004c78ba9c006808002dd30f0748016089c505000018803002bba8001e08002bd08006b900a8550026080027700c9e0801c08004fd0058f8804808029870018d880080816dc5000568801618df440002084428002e0802a73060cb4802a08005290253c8803008003f56a5168802c7bd1500028c26a600044083a0730005c880300803d8503fa28800c08018df003020805e0804c0d00fe1c802601aa98000a080c11500144c803802354c0262080a37b002af081140801777011a1880d82148780158084084d0000e8843c080e22d002f708060080137b01e510804e0434c4003807c3b4000c0803fcd0168148004080e99500053480380802ae30bd614807608052eb01cf68804a12bdc4000a08015c1017e20803e4774cc00240a1be4001e080165500cda08034080205f023fe8802609589ab00001480300800259011b6c801e01f870001009d2900050080031d006290805a,
  0x9a614005a057198001445b230001e088eb91000104800a0802ddf01be408026081cf010019248004080201106c81c8030c4bd14006e0802a6b0009b080180a4f0000120805bd5023b9481360806073014fd080f20aa65c01020833e1b000178831c0807bfd015690803ca34a4800246a5330003895aa600252045cac00060833b0000a046adc00de080443b0008a080560e21b40016080063d028cf8803c03f75000360813f3f00084c801a0800c6d0232308052080022d1d03ac800807646c00040203c4003c080cd090045e4801e080177b000cc0803808006b90290908096064dfc00400822069000624803c0800101024bf4800e0801e4f01aa508040043ef000142f80e800300800373080048b006ce901f806db88008808009fd3c25f88030058b18001e080ee7b00041480f202a9b806601aeeb8002847cd78000c080050300a560802c,
  0x29535c001e0800e870099f08014081abcd001eb8801c0f609000cc080116f093b8880620808641003f4480700803df301a73c804a0802ccf0005c08070131be0002a05ed3400502df1e40030059e0c01200802c090478dc8126080007103c20081d8080037108004a300921100b0080374f0014f0801ca25898001804a418001208031730069b4802608076c3010e68808408005030a1270804e13e6ac01f605b51800da080138b0126148010117fe4008a035e20002a09390b7000024805a1229e80042080009523094c802a372fc0001a080215b0119bc80640800377032a24801808027730056948020080024b0070548150083419f00008c801c21b55c01143597fc003805c56c0012080045d2497c080dc080151702e12880ba08b26c700005480c828039c0240080005908b40c8094080dccf0058ec806808000fb0f627480166d9fe0000608468a30000b4805a032fa0005a,
  0x803ea100051480a2080c461001190800602370400820800191ce4c00801a08008bd009cbc80300868a1900005c80520809f6d001188815c08973d5000090826c8ff518006008098b900bca88060166f880064c6f21000240808a41000258800208000ad080046303227d002a0800593a3abd081180b15a00036464f34006eb19c58002a0802abb013b648046080008b0979c8800e08083e9003184805a029e18019808043f1000c28800602c35c000a7036f800327da2b402aa0838c7b0005a0801e0800185875604802c08000b508001152ff1bd000a08080cb0010c8801208011c504425c808c01fbd400e4080f5c900058c84c208008e1001cd080780803509004400802e03a5e4003c0804d2701242c8068080393d001de480a666573000da088444001e0833151000160800a10002ef066ad48026081a77d000140801c080d2170002e8801427f0a0000a5fc5d40054048354001208000ad080010d08ef81002a,
  0x80010f025cf88014080007103461080120800ddb24b56c805e080201b00cc9080080808837004700804e080051b08fffc803a080132705bc508036020dfc00420800065247500803c0800c910059e880843c7080005a7b80f4004e08092710026d0800c080049dbb753880720800239ae738c804e0800f59007578801a01acbc00b8080027701ae2c809c115e0c012608008150d1c7080620800185080032905bb1d0408c97394000620f950002a3092ec00280800049045aec80aa08028130b1e1880e80f3ca801024ecb0400023f4f40005a0dce1400160ad46000920a47a400b808073f3009c84801208001bb08008a500874900069ddf1c00380800e4b0025048006082e9490000a080dc08125d7001ab881d0080e7470073b8803070eb18001c08014e700ab9081200ac050002c34653801cc080017f039180809c033d0800021f0004001c0800cb53fa83c804808040a90007448014,
  0x8000a7029e508008080082702eac0804208829a500001c8076d3e03000a208025730006e480140841d910001e481660338e8003802c33800700800a7f017958822e080017b011ed484bc0803437001a7c800e08000ad02bad880180889a800340800049106bc0800849bf50005404fe08021adb711c002a0800133141c00808008007d300230080188c08100096088a7130000a480044c6d4c005a474a08007e0800e9b0317dc801ab927d8000a1b3ce40018080064702721c804a034520004c0800161024918802c08000f10109708016080036d186b0480140801ec500ad0c8054080139f0011b48042822e9000664861e402d00801f9100815c82e20803f7904d44080940801bef00463880b608931fd00008c800a08004a31ca0e88018080fc73000918801a088f92f0000648016cb3aa8001e080153d2004e48002080136d001fe880040804bdf000e4080200c6980001c044e680018,
  0x29ff60007e1b2bdc02e20804efb000b60800a383a6c0072084148b0000d880060800097133d94803608001f3009db0806608002d7080033d0255cd0078080292100063c80c6080531d0014e880441900a0022e217f4c01600800053390b3480e6080006d895cd8800c085ba000100800a63004080801a10000b3021ac4802808005cf0059048012080ed11006a08800618ecf4002a99c708003c0ae600004a432b2400040381fc001401a594003c08103a30034c48052080003504e2a080680804a8f02c9308010080d2a3006db0803c040b780002096549700002c805a080046907be008550080009d2deb20801e0806b39005ed4801408013f3000e0c806a9bda0800d408003ad080074b005c8100640800115080025700fbb9024e080013908001fd0cac2500820800bcf2c04488014080adff0001908036022bbc001829b55c00227f4f10008a845f1c0044080132d003de480160800c410c84d8800e0807fb500c2fc802e,
  0x80046301430c80160801e0b0020888014dba82001360804fd90080f483800800b0302dfc481ea08001154669e0800c0813e91000258802055d3a8001204a95c0058039ec40002d5f2f0003004c5b000360825aa700007c801c062b74001e6aa8b0002c03426800221cc3bc00240805fd5003d8c806801ffac00660806c73001bd080dc08004cf00688883540802beb000f908020080085fb01250801c0800727025098807a1028fc001c3438b40014043664006412d704002a1043b80042a8357c002a080d6870001508084026c8800240800043080022d1082410050081afa50000a0801e08004430682cc80400803f4100822c800608001f702e158803e080150b05dfec80a2080630d00db5882ac0857ad90000408118080151114685080320240340232080043f0087788014080a309000820802a1572c400300800a570052e4805a08005cf017ea880a00800053039738802c,
  0xf6648004a08dcd7d00001c804208001910f93a0803c0e69a8003c0c0a70000a08009ad02a05480060801bd715ec7080ce0802d4d0aafb480b89d5cb40108089c1c007e096ecd300001880240800e9b026070823ac0ac7401b8080834100053c810c08030010015fc81da080e37d000d8080446b0cd800185829e8004001dfb8001a080055d00eabc802e0800355031f38802c0a4660003a0270fc005a080305b0046f88084080074b0bab1080324159cc003c464bfc005815378c002008028d9002d7c8042080021d0a852080b408006a154350880d2cd281402e6068a4800060807759009c9c800608000b50207908050080013d011890809a0803a6300144c80020803299000578800c08243cd000800808408008f9123958801063be38003c391b6001042366a8001808004a912809880040800dfd021420801a08b69c006c085d4a500003483ee7d5e180002,
  0x8051c10009bc802e9174900018081268f00222080540800823199b4882940876e890001b0839e02adfc002408020c5000cbc800c1815ac0046021a08002a08000e304728c8074080015d01456480280800a3d006fcc804e0801db3031500807a08000fb06f11c80d60801835000c6080cc08006072f5458800c08002590078f0800e08008e1028b7480220a4190002a0813cc90000b480720771d8003208af36300001c80c4080008b0b97e480a401970c00060844d410001b88016034f2c002405b8cc003e08042cb005578801e03ba74001e0800eef4b4e70809008023590b1c70816608002c50c5c64806e4e28a804ec0779f000428547f4000c08008a5d98154803451c75c00060800ce30192c0800c07078800e6028ba4001209d1a8000c9428200054185af800a622ec3c001812ffb4001a080022d00efd8807202a1c4007e080029500af288058,
  0x800551032ff0802a08003e50d0a74801e0829ba900008080240807dd50002c8800a0236640020080f94f000794801208001f7080085d0086c1003605e00c002896b8a4003e0a9f1fb000008801202789c0006080049d071de880360803cdd000484820a402a28001c080ff2f001260805a0237cc0014266c44005a12a870005a082274b000464801e5b5fa000160805f9500093c801a08057130015408018080132d0027d0803a42aa340024080129700399c80aed5574800de1b722402e441f1c402ca08008bd52f2a080660801aff00085c80400800de70037bc801808007ed75fd44803605b368000c080013d024f60801a0803a13000fdc801c6aebdc00188eca340062d1c900017e042b64009e080abd30001b88054106160004c2a2f8800a41f64c000240821a2b000e38803c080018d08bd8080300b992000823f525c000e1fc600002a,
  0x480d8005008736370000388028080f0c5002088801e0869115000054800629ca9000080800c312672e08076080759d009984821e50366802820808dd3000914845c6183ac0040075f9c00061475d000324386f4001608009ef1c28a08002027b5c00a608023450a4970804a0801247193eec8010080062304a31c80780802b3f09a254800e0800bf500b6f0801e92e64c003a0802b990250e08008027d300030082d2db0000b08052084f7570001a4802a080016f01a358806003b3b800064317e4006ca61574005a9122a000240b13a8002a080002510179c804a0800955004310800a3b2b3c00620800e170201688006080008308001a504fc3d001608003b31219208048080259d0047d0805c0803d9d03fdd8810c0805ad3000840807e12e2a4012c0800ac12a5a84800e6a89d0002a0800649007c1c805e6347400462080517901485c82ac04242c009605f8380074,
  0x22169800c601c2a400b40ae5d4001cb76c540026028db0009a0802a550032c48056753f1000640802983002028805a08023bf02fcac819403aab402fa177448001c08047a50017408042096651900000c8054080e9e700033c8060080916100420c8038080055707c67c804008d10950000248002080009d08000c54fe5210066050b340028094468f000024803c084634500020480da0800443027088803c07012000160813c4300014480200bbc6a700000480401b143400aa0297a000480800923003250837008016af009c90803e0801a87000c8c805208015f7004b90804e1333d400380800cbb04ddd4828c672f3c006c01c47c01880800287080064d0085fd002808021af04d814800208001e708007c30098b1002e019be40014082c32f00082c801e0806983003010800c239df8000a8a456c007a080094d014110802e0800a8597038c8066221028007a081583500202c80240fc08c0082,
  0x269e18000c08727f70000e0801208005cf0bbb5c80b2045d9800d2080028315b8bc807a02bfc002b6afc77c001a0470e0001814dd1000364d6374001808039bf0009d480461bc07800060801ee300578480660db510000e0808bd90058cc8042080bd8f006ef080120816ec50005e48010080079d0191ac8024080041904707c82a6139218020c0d63a0008405d24800b454341000100802065046050805408010c100d998801a080138700215c80220808f8300039080301825b00074080b393003f6881062466fc000206b4f80048038c3800ba0801763090c2c80ae1d0c98003a043b2400060804b4900a518803c0827c0700030080cc8dcfd8008c08025e101c7908292080046900e04c80e0081d96500184482380802f0500da1c8006080d7db0017d0805a08040df00036c802406f89400da08004cf0686c0819601d8ec000c0b4744004a,
  0x8a963100002c8042080011904323884da102544016808d8bc0016078108003808130ff001568802a080448f0029ec8016080c27d000b28809280d16c002838e014000c08003fb0081fc8024081f51f00150c80060800f6b0089b880b081e4f8006c230cf0025801c220007c2f3328002408007372e8c60804801e2d0000ca08f1800480800c5f0011e8808a1f769400621fe2300064080064d11b458801402a3a0000a453ef4006608012bf0eba40808a086a6a90000b4802a2ddfc800500bcc1801240800241080076d0088b100ae080115906b58c82b80801d9500093c801a44fcf00018043fc0001882cb50000a082538b00045c80a24da828003e78c1b400d001d0c400720fdde803d8080275f010d288018080497303ed1880320801c8d002ee4806041750c000c0802881001cac807208234b90001588024c809b0003c,
  0xaab95001b2080d0150018f4821c0800aab00c94482440b6ed4005a08002e776030882e208074b900207c80f8d8159400540800655ad94148010080d03d0005dc8020261cec00240821ecf00106c8034081e2bd0000b4802a688ea8001a0773b40028053c04000c6b0b5c000c484adc001a0802e7f00ed50800a08005ab0034a480320754a8002a27c2fc001e08012d10077d8804808077d50015f881420801ecb00494480ae0802429001db881f40800409007c7082c808002a50929a0815c081ed0f000eb88002035b9c005208003a11f53008060080044914b140806e0f382400a6080bbed001d28800682ce54012064b804006831666400661c55900012080451100061c80422bc6e8004c031050005448658800380802ff9054f08801e01e77c006008002391583bc803a0800ad94adc7880420800683006c248012c2994000383524f00042,
  0x20356c0060080333506d564801012f5ac0014099722700001480160803b9b040020804e787ddc0008069f44005409dbdc000cb8003c0042203d70001e081b70d0004248016041b08006201eb2c005a046a50008204ac7c002a2c2cc800080801af30254188034cd07400066096cb400c802d2240490080281f03d4948024080095503c32480aa0801223003aa8800c2e7ed000c68206fc01740800dc714f44c802a19466800ac040e90000e0c89263000004800a080025913df40800207781c00280800665004d1c8014060eb4003408001072598fc8032035d08001c08018a7008ac0803c0800223257da880200803f8b00ac8880a6918a74000c0805cdd005064812208000950704e0804e0edd34000a0800d850f23d0801e03a9a4001e080021d0117488006080011b01a6ac804208001513bfad8803212954400fa,
  0x801c2d0bf6a480ac0808a4900056480900800199017c4c8050a2d034003a0815ddb001db8807e08010510404dc804a241e2800828c3d0c0032081d2790001c0811810000134295708218080922f005120804208001a348c19480060801c4b075a3080b22b3c8c000c0800925001f2c802a1c7700006008006858a984080140802605008858857a044dcc004448cfa400486b0fe40004048264005a0801de101b870801219d2ec00260800185047c208034080a5c50022988008080b4e3004d08804e087486d0000c480462e9d4000200800137070d00801e3d5af400a2710680003408004496488e88074083824900023080d00800c953b0e508068be4d4000060800a4900d7fc802212e4f00026b14d9c00543d529c002225b3d800483d051800300800be902c328811a08000d3080026b0bb56d00e4573a2c06600800bc307407c804803d80c001a1209e8005a,
  0x87d200026080004f2845948028032e44003eb36bb8009607cdbc0030080674500101c800403360c001e0d5c48005a080332b001d1c800c08005d50c2ff48012080362300af088110080030509c3688040032748013801d8080536080025701fe74802e0800c77061710802c080793f003248802408008bd0831d0808e080b683002f04801e368388007e08000b508000ef0e718d002a01f15800981c22d8003494aeb0002c1055d8000408003e504fef080420801d71001b3c8036080115930abc0800c08001610a0ff8808c100f10007e080215b00952480220801d2300b790800e9443ec001009cb6a900000c8026131d380010048138001a01a17c00062104a8009a14f4e400ec0e626c0424080013d0c4fa48098080a27d000274803c0800305019d9c819608004b103b7c082d261eeb4001208e108004608001bb041e4480060844fd1000060800e,
  0xdc12bc001208024050054608030080050b0e46c080060800be906b7fc80420802bfd023cd0802003afd00046045864004827cf2400da0822da50002e0804ea98d3c0012080811d00052082f808000c702331084f80b5e0000082506d0000cb3f858001e4065dc00700c13d400209a6c0c000608000a3076570806c0a67d80006080398301a7ec805a0464f80012084b04d000134807608129d3000ac8808a080103f01967480360522a800800806e7b000a2880fa080429d0013ec80c0080020b021ef4800808008dd011bfc800a08114f50002d08008080b2c70001a08046080a4cb0001bc800e862a78000608042c50023a4802a0800d2d0011f8806c080058f08005d50056c100ca080030109ad1c8014080074507aef4800a4c545001700800851007c9082a01366900336cabbfc002408b17400420800c0b08480880220800377a37c7c80365cfad800c060b0e80024,
  0x8013070029c080840eb658001008118c900034880260800fe900cfd4807808003ad3e659c810608000c50800329014191009e28840c000a24ab0000c00801aff133080810e596514028a0265700126501b8c003c08081430093a480b20433f8010e708a74003e0335b0002404a5880016080033d010b0c800608006cd5856f0807201c83c00240800c2f5f45f48042080565d0004e080fea0d324014a080047f11bff080480801c8b1a48c0801c1d128800de080830b00056480f2055358013c5bfa10039866f2c000600800a3d012e00812c0801229001678806c08010a504f9d0801c08006c5c52128802a28af340008080c6910003d4800408004430c24248072080112d055d288024080227f0111008006069dd40014083281f000104806408005650250448054bd60cc0072089a807000018805c0800cb3005140801c802218010e08045c70448ec801a084f585000308803a,
  0x32568005c08046a90095b0801c084c7800240801d4101a250801a01a2fc01300815247000b3483f8088a01900008c8018cc2084003a675ee800240825e11000060803808052450035f0802e1388dc0002024190008e14400c008029bde4002411a644000a080771b000288805c2968a00034080166d10f5a88210021408001407625000120801d9f02d5248046081a9ab000180802a08000670c9c84820615382000180800f9501927080160802923008454802605358801540800137080016f0976b101fe05cc34025a04dae0000408cecb7000048801a02fb1c00183bed8c002e0800a63007ab8800e3086b4001e0802beb000b0080780fc6b000c0080125f3bc3b081a23f2bec013209336870000188042b29fbc0134026744002e048ba0001802be90000c0b58d800d49a81d000300800b570d24108048,
  0x79b0a8000e0c50cc0022048588000c917670010405c2d8011a17f34400063df858001608012d1006b948068063cbc001e08002f535ef1080a008044db02d4508012ae843c01c4080760f00028480580760ec000827ff740076094b2b900001880d2080013d01b14480060802e0d0219d884c80e7be800ba0805bb100147c800811c14c0006c121d8000c0800e570019f08040080023b0ce2b0803262e84400b4080026908002830075ad006a080106909c090800808023450148a0803484ebf801ce0a7d51300000c8008080b0e90045ec800408006790fd0bc8060080070906eab48002080002f9bf800800c084b1850003288286080028d02b5fc80200d2644005a0b5288013e19cf6c008401f0dc001e1a0678003058d33800340800239044fa08032080210d001f94819008000610800095029cf5010408034810195bc806a02af00000e080051525028c802e,
  0x84903700006c8024080025101485c80860c768800060ade6c001c082fc710002dc800c080689f003084800808043af002bf4800c08d2df1000014802808005db07775480183c006c0030c3f2f400485f6424008609096800be1aa0b400ec14cf5c001014490c0008250f4c00340fc954005416b144001e01aaa8000e0800eb7000f44803609497000583409e0009003990000080a8370001c4a84b8001e0801241001be48014b6a1ac000c0b7abab00000480c408059ed00f24c81320802db300b01081500806c8f00c3f0804a59b4540094080082301b02480aa16bee000e208016bd020fc483620800a9f001aa882227f3ec40028081f9b10008348054080035f07f9ec803809b7bc001e080a469000410803608039ef00ddb4804203e6c0000a0a4b8c00140800a311a692c801e08001eb698228801e74d59c0082,
  0x8040eb02416080400386a0003c08009f7011fb880240800493440ee0803602cd5400380848a750000348046b8c3c8004ead12c40056081f9e50000d0809a080501b001aac80da615e68004e08007c300572c8070080296900396c840a5f565803be03d0ec00501b1f3c005a0854b51000128801608008ef002124807e0800089079680803008005cf44c160803e080051701f93c80040800ae77a670c8024080013902619c805aade9e000324bbfcc001c0800e6b1ef44480242541cc00140800c4151b50c803a0800a9902aea08056c9a9fc005407fa5c0012bc0228007008016f70926e88026080263b0047a480d20801475001fb88360d4a898042c0802a1d00bb4080640811a4d00028880ba0abe49700000c8066100001d4378f880080800065061568800a6964bc0006094c5e70000188018080102100f888802a08000830565a4804a0808f6500067080040c1fc800543b82c000a2,
  0x80056500311c80343bcde4006c0a039bd00000c800c76044c00bc08007cd018b4480300a567c0082080018d00a2a8806808012b90063588030029f08007ec0964c001608039af00c7b080080800119080024b013a810018080008302ad10803a49fd7c01ce080025f0a68c081b02b446003c810129000f60375ec0028439d7c005a08009e30170a0805c03f09800300800259009278806608003e52d2c74800c0e8c940034030564000e36e1e000704aa600017006b4a00006223e64000608031f7004858803408147e300042080200810c1f004d20801c08152c90002e880420a5601f00000c801e0800481d66ab880600a0e18033208020c5000c14807608045f50038b8850c080035f03a4c0803003f1600030d35580004008006b90882008030080991f001860802c080010100f92880100807e290090d8800808ac080016075d8c0054080388f00105c8032,
  0x800e272cbcbc8068080254300bd9480403d0b54007808001370add8480145ba684000a08002f9065eb0801808001e70e16608012033234001e05cd00005c0807a050003888010080025f016848800c08003fb015810800808433450004008024092af8002208003df01ac7c8068039c6403b208130270000c08248080082300223080e4026b88002212e85c006805540c0052435210003c0807a57004a88803c080082706c0c0804e03504c00720ac8c0000c968238000e3b320c0096065560001e0802737016d4480dc9ea684009808c68dd00001480e801e8f40026080159100532080640800277005c5882480832605000098801008002830f7f08802c1077b0000a3a97340092080394d01b5f880dc0800833144060803008004190075008066080067f2d2d3c80860805c77004c788094080026508004070192010258089baa1000030802037fc10011401a7e80066,
  0x8243d70010ac801608006553e4d50805008001b1032e70800a080032b153da480308e4274004e03b2e00008086baf700011080043ed2e8000224239c004601ab9800800800fb345e2e880640447300060080143b00387081a408b50670000a8828a0800a21047b9c80a009b5a0b00000c855208002b3040bf08002251c74002a0800b9300212880781c9b6800120c878c000a080109101d130801208016450baa2c804a0801b4f002ae88018c48418000c08002930401f0807c0814515000288802408000bf13b2d080c2081e527000f7c801e0804d2f00a1f0800408ffdc90000188090071bc800f008002ef55bc788020082bd75000218804208021c703baec800a080bcb9002a30802c90c3f800180805e27001f7880640800071063300800e08002b30411bc808a0801a35000b90816808003a96e050080b408096c10043a886a808009eb0147e8806408000f108003fd03b5810036080078b26ecd48050080725500271c8016020e68001e,
  0x80017b00a1b880b4080011502d87080b4080006b0fa3988036080083f1494cc818e0800cfb004ee0800c0801f67055768800608086f50117c4805e12df80008a4788540002080a5530004a88004080266f000de08078080012503dc5081d00210b001201f9eb003f606dba4000404710c001402f9bc00227fbff00008080067f0ce860805235079c005a29938801a0613a48001e0802db501ffc4802a080135700192880280804db1028ed880140801d9f00208080b8080afa300597080bac31e3c004a0801a170018b880100800af1473cb880124d1c9c00060820d67000eb880120256bc00260803ed701e2a8801c086165500003080140804a45034ee8801009e4480054bb57e000de080026b0b7c3c849e08000950800223070ba902d205a31400ea0802c570011f08096305d14001e08030850037b8803c08026ef041e9080420803b810003dc8010c9d0ec001204f6680086,
  0x26d6002e8cb211000860800907001c1c801e36f3b8001215b0e4008208003010054608020625be0000a080051b004104802a1928b80024057210000c090dd6d000018802638ea8c010e2997d003fc0802c77012868800403db9000060822577000b04809034ee94004a080d06f000a908084080082900570880180853839000068802e084319500021c80300d3884005417bee4002603dfb8026a2d005c00040802c35000534806c1bd1f4008011176c002e080524b001b18802442c75000ea065ebc000ec8d080016e5d0704001e080044505e9888018a726180046080a09900276c80840f201c001827d50c00360814cd10002288072080092b002acc801a0800df3005590800a08010a547570480240801e0b002d9c80300800eb13ac83c80b0083703d0001dc8028062c4c001a541b10001008004930177f0803c,
  0x12ac28002a0800bf539ab44803acd2e40011608b07d700002c809acf0a2004ee9ed2bc000a080abbb00297080240800287a642088026084361f0000c4804220a2a8000a01983c0006080431f000618800c2724600008054830000a080089f072bdc803c4246a4000e0805d17001318808805e8a8005a0807e7900a1f483de020b98000808017d50c13e880160803ff1040ca480aa02433800280800647005b6880300800cb92d4008800e1ce514002e08002950117908002606fbc004eccc050007e06d534029808002770a25dc801e080035b080036d01a629005c08193090007d080120800337009bcc80720b47b3300000880a817db0800dc0805fbd002760806c162138007408000e9080048103f62101680823e8b0000b081f2045e14008a08007f7002d28804008088fd000768801208f7961000054805a0ae7800006081b353000ef4809c0801d6909792c808c089d7b900001c8082,
  0x5fd08005e080010f02118c807e08166190000c0817c279988018a0959c6b00000c80603fa074024e7f41980450216aa8000c0800e9b01afe0800c08001512a2ea880a2080138702d6c4805e025728002c033170003419e9d8000608004d5008124800c0843825000144803c080e4010018cc801204cab80014080e1bb001d6080286bd870007a0806df700401c80c4144e1c002c0808c5d000b6c8064904bfc003e087700300017880762d858c010408142bb0009a48256080136907af58805408006d300243080721124c403080800aed01027c80d86baf44000cc28574000a0802e1f0598e0801e01cd6400022838200028080009507047080620801efd000a04816e08077e10026f0822808037c90202608022857cc400060800049a79e50800e080146f03c5cc80100804a2301ed5c8026087417700017880040807187005100803c06d818002a0800af100255c8056,
  0x80223101db98802008ae815000038800408027a7019f20800e1a8ad4001eb94e08000c11d590000a0800ad901a304803c08008f900bf64809608029d70ba948800e763ef400420ad4b5900000880120ac8bc0034080e29d005cc480a8080036d3f75fc808c2c011c001608011e720af78801e083d60100009c805401bf2400860800107080019902063900b218054c0134080591700122c80ae08000c72f83a0804e080d187002ef48030080c34f000c7c80360800527041e2880480804ed7010778801208063d9001ec4806c04e7b4035a0aee0ef000008826e08004b1056f04805a08106750008e8803e0803853003a24802a8b72180004029430002a058e6c000e0801607000b60807c0834901000408806608038350151bc80080802531003914800a34aa18002408005bf420510800e0e3a4c00224556d000a80801039013ec08020085780002e0d6bcc000e0842f2f000038803408022e10010208014,
  0x80024b00d72c822008030230155c4802608023ef001bd080162f4ad400200800eb101ed6c8040372d44002a16b930003e063cec004608002dd0399a88024080e0450001208002080018d08002e700d5d5005a080136701745880041844a000380802987004b50802a080b63300b4f4802e0800d3d00594080ae0839be700014480ce08073930005f880280800e590013088096039a14041c0f8df403f4025af4001201a658000e9b656c0060080438d037c6c80180ff7ac008a0800551025d1880700839e930000d880120cb1fc001a0805f63008ff080540230a8002e0800b65012c0c80683e23fc0066080258d01beb0801007b93000447b2368002a080eb630002bc803a080352d024ba080022e9474000a05449800183ecb0800ce08038a700c094800401ddfc01041f6cb40148080009508000c1043d4d01b608000e54b717081d408068450027188006080e90f0008f4808a,
  0x1f4c000a20c0701b000004804202e568003657cd3c0054082fdf10008e480ae08039af02f338807808001a502e958801608556d90002c480905182d4001e0f7770007e046f44001a08047ed012ca08072080238f000cf481980801b59000c34814808d689700003c81f8150b640146208dc000fc127eb80132ba78640004080c253000144803008736af00003c8062116858018c0802fc302ce60800a0805f3b000354800e01f21000040f75d800381d622800100805f57000648806e58da6400100803e87000564800c1b2fdc0150080010108002f506bba5000230a2a0000a080028d012624800ecc50f0001e0800d0f004cac8010080033d04d634808a08000b508000e9026b81001435345805980802029008ef88030080f21d000b8880c0080026505c9b8803e0806cc700191c8010204ffc005c0806f110024a48048301e64001e1adf98002405236000d2,
  0x80812f0003b080280802dc505b620807408009fd1aec18803a08de1c00301baa1c04805bccbc01160803623000c08803c080055100640082b008055d9000420808c08002a1008ee881180800065080016f0ab55940240e90d0009c080007f09d2d8800c080606b00054080200bc680004008850000020814a1d00071c806c04ca840034dc12d4004a0800233016e08801e08352130001848012080467f001258803c0800727486df0804214f90c00340495fc000c45b13c001e02ceb0001e0800e210027b480d80803cdf000e9482223f6de000cc085c6c90001f882ca38b9d403de18d30800068ee024000c51552c00023235d0002808000c7011b80803801f33000060501dc001804d44c00041024d400120801a870541c8800208a755100007c8048032da400ea08041cb014cc08010028b600044080550d01fbc880e4080017b0d07f08048,
  0x818f05000c1c802808009fd0077c480660746a0002405b548002c034f00003c084f9d3000068801008018c100c1388074084ff4300008080180800329034a9080f41dc7180120080d34b00052880de08016191e8874802a0f814800a80458280024207480000c0fd90800a4c0dca0024a14b464031e0800e9b000f30800e0800a7f16befc8006083dd2d000128806a08103e500026480620801d3511d130807e08000bf066d6c801847a76400c608015f7000de880581195c8002402d7200038080164509f470800c07707800060800185080051b00cfa5000a08002652d15788020086d163000028801e23a06400360803445003f108054077f08001e080472f00048480160800029080009516404100140800455c1cbb880960805345023794806c0cda840016080dcbd00016880180802881008c88801a47bdb4003c237f440034794e1400980811db5000a2480b80dda0c00aa,
  0x78329400180801ea1014cc4804801f91400bc08004a9079d3c80060802a73004a00804e0b3a1c00460288a8009608016e1003b64816e08002a5560790821e01e26c0012080dff10008b080c487eec8000e1e14a4001e636c1000ea39e4a4001e028b80006c25f6e802263b865c007a080d55f00030880a60c53ac00ae080010116fec0806c01e078010408011830042e08012098f74002e0800049cf82208054080019106e5f8802a07461c000cac2d14001e080008b2beed08002084f57f0000f4807202ea0800b409204af0000408124081c38500034881f40800af11d7130835a0679240066dba510000c0a5ba5b00000880106520c800366de594004808017bf0021e4800e1076c000400a134000328d3f64000c0632e4015a8fe350005408006530a762880185c5488001808006f75cd1388026,
  0x80003b0a7a8080400800cf700ab00800e0822b2b0004848036262948004e080078d907cac8030080c11900043c801801efec0096220120001c6b95680008808a08007e0cfaf4003a2650380080080241901772880280828007000168802c081c2830001c081260801c99007bec8322080be790004b080c0734f70001a08175d50002b4801e0802fd1007fc08042609a8400be1b8f4001ca03d4fc027608000d365ee408046080112700194480440ee46c006408000b30284c480660800e5700b9888008080038b170db88012272834001008003a100a0bc8042873fc0000c080a26b000588808c33b6b0002808095ad000cc0819808000ad0c83708014215048009615d36c01a270ea38010a02fffc00101386fc003e02a8d801fc080006b0800233060811003c08004259ccb8880a80812a0f002028807e0806f9b01896c80c203453800a283ce1c0040,
  0x80017b173ff880100802c35002238806c049230000e08002c50f140c801220f5d001543c80e8015808c1db9000038847208001b70c762c804808321fb0002048042080197902b2008020044140002402ebe8007c100001108000618d588100240806d7f002a78806008397ff000108808077a57800240c2ef0008432f4880012988694006608001b700a2f881d8080058f08a8e880480800463005e988032023494002808001b10116c4802403aa34000841af7400220c2bf8006e0801d69001c4c804e0800a61027b508034a16b6800120802e6f05cf9480300355bc002a1111b0000e1d9cbc0006daf908009408031990106e0801808135af0015f084f879a28001da08007730030cc80364e7920000c08006d90aa928800e084fc5500005c800cd8700c004008085d30031bc80620800dfd01b010800611ce4c004668a888002008004a908007270042b9003c,
  0x8061130011d080327cfb8c0076100001d08000971071010056080031d2d092c80580422f4004e080004706b148805c08014b10035f083ea053b6c0004080bc8f00642c802008aaac043226ac7000d808008530065e0801607f76400120801a0300555080020806971003e2c8016b20ce00024080034700a57880180728e80068096d58000c408bc0001c0800283014838800c36957000c608002ab080061f00d1dd001e0700c8001801ab68001a0806217014aa4805202dd200048157f500020080ba290003d080ee081e59500015c805a08026ef00084080ba0822a530000fc81f808002650ed6b4849408015bb25c67c80308a38cc0060332adc000a080020b079200804808000c101f3b08002080607300086c800616606000420800a85001e2c801e024760004c080141b0094988030080091d315af8804a03eefc0070c0c38401340825e230010c480821271580020,
  0x1ae50004408001af1798d88124a4e2000084080018576df58801407bb5000660801ca300a1b480880803f5f0010a480a808010f3020b8c803e08002c50736b8849008a868500001880686af37800240800fd30c22708042042a64001808022870f34f4802a2c7d880082080a60d0003fc802003c6d4006a0808c9f002cd0802c1a56e8001c080a4c500b040801203b33400020806785004c1880289a4a4800022a89d401180806265008814803c0802ee701a58c802401a2bc000e0aa5b37000008802a080144d001a3c801e0901dad00005880ae0ce86c00fc08212a100053c80a0180eac028e05d4c801940a0c0350000108262081fe4900027c820a0802719000ac8800e0800aabac7ce4808201bd68000608004bd0785dc8002080a7590015388084b432c0001259af2c0006410d10000401b94800380227480082089bb5500009c80860725f8001c,
  0xec004002a08025e1102108802408133d3001b90808c080059f0335d8803608020b90027dc8070082416300006c804e0801ad5034050802a082f04b00009c8054080d7ad00042c80200800241016f1c80160201a80048080088315b0e8806e080970f005e5480ea0385e8023a0800761495a3c80a208881000dc38d858001e0800397026b74807208c8e7500001880065b3ca4005c0b39bc017a08569cb000140819e0801e95093c14801008004630acc748012d19640027808007d327c3b08076080d96d00306c807e080069d0574c880120800fad0149dc800c02fed4005006c634007251b7f800520825bd300012c800e092128002e080003b08c604800c1f991400d208003a9003e70804e3bedf4017a1599c0009608031c30076bc80d4082e0bb000064805a77783800760808ee70009b481be08057d10012d080220800b2d1a9b5c80860832155000380800605e7fc000a0800a5743ed208048,
  0x804fbb0047a880f00800c25149bb8800c080073778b45080dc0a462800140800d030019f0802808019db023fa080720ae39c001e08009fd00c0008074082f16d0002a8801c2c8aa0009243dc84006a400d5804fe40e894037e080a1a500189080240fec8800363791f400260800abd1a76b080120800a81001ec4808402b8f400340940aad00000c8032080ca7f0008f8801008e78b70000188024080006d080011b0ed9310032083cbcb000094801008003a1014c948032080015d106918803602594c00240321a400360802da900a468801e08dec13000034806a21fa98004a110164001c023c3400840800665003bf4800e080774b004ec88034794460003608007510b4b6480b4080061f1d3e74800e2a835000482e68a000a83286f0016e0bb0b4003011246c0660837904004c08000251507d4803016d91c00320ac66ab000008800408007571358708012,
  0x800083054f60c04808356b90006f08032080422900217c801208007450238e8804884f128000c0801b37003760803a246444003008005b3470b44805a066dc800d2082b61b00047481ec25274400a201d118024c09ff00005c0801c1311c1888022080075787044480720800b8d0031e080422e6734002008008cb008fd4805808000a7399984808404fb3c003208001d382d840808a080130d09857c808e080072700267080020705d4002e08ff3f500003080680800595057be0801e08108ad00358c814204d16000067851cc00803bee040006021ce80006086622f00015481e063707c000a080017f0682688662bee7340058081bd5d0001bc805608102bf0018c8801e0801f9900437c80342800003d1d954c0080806dc100770c802878360c002a08462970002d080540800ac11453c8801e0800f470bb1dc801e03b07000084c85800046084dec004208001b70752d08014,
  0x196c8001808017ff002178807a0803fad0003ac81b6cc27f8039c08001b10800283012441001c79dad8005a080003d08000830f7fbd003c080015108002590cac750086080210d001250804669e70c000608174d300043880141a621000120805dd7002704808822df34008030a63c011a06eae801da0809bcb001994800a08000c7196b60802a0800161080035f04743d00de72c750000602a93c001e08008cb00268880661ca55c000282209800a00717a8006206456400521be430001208daad700003c8066081b36b0004e080480830af30003308006080002f08000e90eb2e5005408052ab001f4480b40800d2b01500c81ca08005e70044e080fc020f980004022860004889b6b0004e080014b529bcc802a080258d001860804a082bff3000074802808000c5080010d1e12cd0006b1c330000c08198e900082880441b20b000044fd74800b008001c9080033502ed3900344aee0000260931fe3000014800a,
  0x81e17b0005ec80460832e090001c8802c023770006c0805f7b0002f8801e0a33cc000408009eb00753c800802071400c00e52140040080025f119a248002080055701400080040801d530a03388032086ab550000c4807c08013072b917c8066080156505055080c6487a3400920817f35001be0800a080c4550007148038080e6bd000154806c0802653000ed4828c080062f00945c80ae0a4bb00254080147100e1c880ae0801d390049b4800a44170800121590cc00660801115002b38800eacb52c0036080844100034080b411c348003c081213f000220800c0817071000448800a0800125104acc808c8c92ac00308f88440012080031300f5c8803c0800185019fa0800c97ef6800300805135004f88804608005f302e2fc800208006a1011ab8800c0800c77343b80801005e1a0003e0803871000ae480c4080044f00b85c807e08105050001208060080aa590072608050858e00003626716c0046,
  0x8001857d425880180800e2f013098802401974000840806073000258803e080c25d0006c4806601fd50001c08008ef4485d8805a08946c00062dc348005608001071bedac80d60822cd900036083680800e5d062930803008107db0025f0800a02feec006e08004bd025d80803c42ee48001e0dcc9c005208007c30f1d88816a0800f4d18ed6483d607c0c8001808183a10000a8800c376fe0003c01fd88002c080067f2258f08078054c20001c3b7df800a808008530080e8803e0814c6f0007ac8030080448f02c86c8018080191b03dba4801c9e081400080a96dc005e6d23a8001445eae000ee0800e27006d2c801a080017f03bb10801008083ff0043b080121fbbf4006c08023dd00111c80a80805e490067a48042080041baf3320809201cc3c028c26bfd40368021bb40010359364007208003733c47d0815c080c293005ad8815cacc9200026,
  0x81929d00055c80580800859259f2c8336080094d006468804264eb0400201e7184000c08002dd080044500a45d000c0cbe3f5000004801e0802f1102f8a880784d2ca80006150af4003c0c100c000c0807fcf00269c804801e5fc003c0454b40018037bd4002808d32b3000054803c080024b01488c801404805c000a0ef1c000b401dc88006808001cd00af18802e16b21c04100800be1002df48072080023b0098d880523d241400360603180002a8eef40022055170000608395ff00030c80720800d8b0dcb608032134254001c34d364002008292a900010c803c0819b7900077c8018074954002a37afc8022608dcf3300003c8258073b540014308af4006681ccc8003cd81f6000420800b8957c2d480f008001bb00af8480c4080044500b4fc821208005090204b0807e08b3dbb00008c805e352c68008c0802bf3019c408004,
  0x1c8bc001202e4980034d467c0001408006d9009818817a08020c3000e14805208054fd00408081a008000b3080025f08a34101f20420c4043208008e10d8d58800c026aa0004c080028d00697880180810fb5000228804e01f71c004808000d3080014b0265a5004e43539000080422c0006608066d100038c8196080a0ab0038e880cc0802b4f002010805a08020b100f5ac800c080166909bafc802601e0b80010080016f031ff880200568d8001c40710000020a7cec00b468e82c003008026b300665c801859f6cc02c808011d1042e1c801a4c7840010803e89000600603b000ac610428005c0808b5d00076080901f0ac000ca08041bd000384841a08000430661988008080ded100168880429dab640004080015d02c07c800c0808a23000b04801208021130b1a2080740805d31000608806c0804c1500592080240604e8005e080650b00041480c008001fd0292bc8044,
  0x819457001e2c80400800c25004df480aa08003fb00bda080e8353670015208d9e8f00002c801201cd6800e8b5177800061216bc00180805c330002ac803c88f65c020a0800a7f01821082ae336044001e0907a3b000028800c088e60d000040801008006830114608092080d069000254810c08008710cb07c811610000839c2278800a5a029400029712a0007e03ebcc00f608012af0023488004080016739195080140a0a3800160800185083f7c8080bada54000a0800a130d294880141591a00046617004016e0800125080038f0418c901c8080021d012408803c27d53000a208039fb005a0c80da080166d001798801c08003c72b3f80810e08003051ad4ec805689f978000615f70c000c099a54001e0489f8001c080007103e760800c081b9fd000828801a0802c69001864800c080048b0042f4808a01e658005a085f56300010c80420ccf70004c38b6980086,
  0x37eac013208923b7000028801c9990900018080063d004500803008001af00db60801e08004a99057cc80208260ac01cc08070cf00a614802a2a5fb804a408841002280ade20010408001391183b8800a0800043080010104c35d00a4081ed730002b4800a157698005608018d10827848006086ce39000050801c980268001e08045f7000894805c081259900134c80a208028db0c3200801e0801f67071f6c802a3f8cb000183b284000160808c7b004ac4803026e23c002c08012bf00609482920801d7b0016f880aa08012312e6d1480360682a800040803bc3058a10800c08011830019c88002868f34006a01c08001a41a3028005a080008901b84c80d4504c2c009408013df0d2f6c81143c768c013a0816ff90006f880c4108f300038083d9a30000a0802a08008bf03526c8028594b7c001a08000c10800397039dd900600849c57000058816208007270e476c81606815dc0008,
  0x802a5504931480440bf0259000004803a080062b17f7f080024f91d400120801bd9001478800a092376900003c8002046c1000520398ac00723cce8800361731fc000c080018d01b8048050026884008208001010135c0806c0958380048080203301d6b88032047584037e716a280048044e58000c4dbbd0001e0807a5f0004f48012080326f02a530801608000fb2040b480309758c4004e0dc248001e080037305c16c800601d58002240802513001e6880460c95dc009208009894b6f2880520800b57011c4c803059ca0c04825e048001540ec80800142d3a10000c08448f10002388064021d5000aa080009d0189a48022084ffed0000d880240812ed7003330801a08017bf02ec84801e0800059082280802202580c00681a9b0c001e0804fd90004d08060089dd000400802861029910800c0802983016698804e08121db0001148038,
  0xd1afc0024085ee6700003c801208000e5084d98800608002d70ec0ac80060800cc73880b0803208d0d4d00001480700c48cc0132080ea5f002dd8800c08008e938e7d08108c03840011408002f90b3808818008008c36435a883660828b2f00008481329dd6b8005c08015d7001610802a08281c00580f7eb400148dda0c0046a8fcd8003e01db1c0054080fb0f00176c80160d7c58002004b0f800240801efd0b2d20802403c60800640801c4b0c939080547b3168000e0801ff30007fc801208003a908d24880ea08000a7078acc8006076ef8008a081da61000d1c800c0803dbb0169cc8046080249b006630809e02e89401a8081228900042c839e2f5d3800240800fa3002f00800a080143300662480500801e0b00671c80242e2e440012085c0590001a080641d43d8004a080050b00b78c83347d00ac00023b54a8002205117400060801f8505ad08810e,
  0x8003d708006790095a10002047c74001804664c002e01c950000e02468c002a0905600004080e903003e888078b20e780062d8562400b26f1bc0002c536668001c4f569000444fcc48001c080108500579080480800af100c12081ac08306350004a88018044f7800960859daf000034802e0800925052d10802a080087100297c806e7ab8e0005e988a1c002c0843e7f0001ac8048080c9bf0002bc801e08022e103d040807c0c1248003c21de90005a081136b0001bc80140334840060361ce403545ae9b401b623dca00234089482f000058804c0801bd1000960801212372c00020800115013bc8801cc85d40001e0802e070005ac80180255cc007e08f5f29000048805408055790206d08008080006d0505a0801608007790214a480023907900076080448300045c80560832780066080e1830062d48030db57d4004c,
  0x45396c001e5f6d90000c083cc3700052880680a00bd5000008800608321370000dc8046080904f002850805a0800e21007b8480180442bc004a02f2580048973ad8000a08375df0001a48098022c34003a08006117e0bd08048080020bb3f2808078080085d04b6f08056080386f00121480662c39180304081d0750000908258080017508002a500ebe103508492c00174080283d02ae08809c03fc20000a08874e100009c8066080017f080021d0945c1000808000530e7070800498be180002083ad3f0003a480304ba22c00101133c4000c08000ad08001b70146f5003c72996c003c080074b77694c803e08001d3655160804c0ce4a8005c080139303c41080ac0804c0d0330788038027d48005208022750263f4801e5be708000c08004c10052b0800208034c9000bbc802e08005570415508336080f44b00075c81d605306803280801a7d001e78801403386000466b3e7400140801c3d1bc1648106,
  0x801dd70031e0809206c214003408005cb00324c801a08182530000e0801001b2400018080017f0cf8d08006553e3c00500800a3d29ebc4803c96509c0022080148d001db88086080a9a30052f480dc08001191381bc8098080364f0015ac802404eb9c000443e1ec00ea03081000960808dd300411c807a028870003a0800043040c8c819a61bf680124080001108001d396d201001802685000b40804e3d0311b8802608006f7155084800a082236f00055880240804c670084c08006031cbc000879f1a4002a1aa4d0016809e7800054754628001608001150f2b5c8012080016f0b041880500802fed014468802801a688019a0856cc04445dc42401ba019c680024754e600006086a615000024803c0800371031d04802c0804429000464801608105730017e8800e080017b044824804ea2b060001609ad8a700000c800e0806e81000368803608001b108004630281fd0010,
  0x11b26c008a0437d0002001b7d000040823f8004a08006658b79fc802a080521f006280805a080b2b7003cd4802e15e19000200802ea500967080100805d19000630800608008f53e54c4801e08eb78003c9c49500078080006704b720806008011ab0efe2082a208124ab001444825608073210081f08014080307d0028188034085a3e500012080368725d4007a40984000342e46e800a2050fc400c60800a753d0ea8836e2e8a4c002a0822951001088800c080564b000940800a6716ac00320800d210099588006049534001663435000aa08003b304d8e48012b3b3e8000a4460c40012c2c4600084546348006202995c00521657b003c808000a70e05a081e482fe18008a01a0f4002c0801e1307922c802e0801c8d0c4b3080080278c0004008007bb43f7408308080f769005210805a082aa3d0000d48010081d219000da4801e,
  0x800191047b18801004e8b80072080136d000f84808a0800aa90178b0803c08005fb040968803e0800b23025474802e0800859041a00801e6da1b40002704fc00046080478700243c805601a78800060800dbd386504802208006c501fea8802c846be000be080f91d00044484168f0bb8009008004eb05e2f88114080009d788150804c08009e318f6d88060080011946d0e8801808b4c4d000018807e080107905a03c80a20800eb90c2c588080080045d4bb108801808304c70001a880be080ce9900372c801208003a10732188020144f2800224e7224011408007b5002b44803208007570038a8801e15473c00040805abb015b64801834ea14006e160028008e080107b1253c4807408038e101e3d480ea080009503b5a0829a08007c96e873c8136019c80003206476c02880996ac0018080ac270001c481aa08000fb0272088048080033b080037101fec9002204a58c00246e07e4001e0802c230071708036,
  0x8314a400900a6ca400060803581023be0805c08010a52ee9288034080008b08000a3399fc1009c0800a99325848804808011590015a88066405f8400243066b400bc0804a8f00043480d208214d30000b8803608002e301cc6c804608001cf16a9d080201374d000f608910f100008c801c08013af0029ac80540800b9b50943c800c05aad4009e086710008a080205f01f8c4805e080059900f3608050266e0002f40801093001d3884561b126400040800c3101cdac805406ca14003808011ab000fa4801c080033d659394806c1a47bc003208031670013888064709770008a080036d025a34800e0809e5f00eda0806a080908500366c800ebd5b9000fc08004e12d2ba880400814b33000eb8800c0801391001c2080620267ec00be06b160000c4949b8003e080015d04cebc803414967c0006080157d052ff8805a0849811000474801e080128f0039a880804425f8005208001b1158e5c800e,
  0x80317f002ef4807c32badc0006884b68007a0270ac001e0801a51002018801608001c90b5a4c801e05dd8000441e3f08001c08007db693fc08048080018d031f5080740800fa32e0288800c0808df5000190802a080025f14b42480100805c090062f4801a080c99d0021c8804e0800dc9004bac810e19bfd000a808000d31b008083fac52c1401585858ec007e08028df00c6e08018052a9000280804f810011a0802a95afe4003c08003fd10805480080fa41401de08006b9781ab8805408029e9000ea0803001f74000061e483c0050080a5fb0034f480460833367000228802a0806c550002948032080002b05b31080ea080aa5d006d3c809431c05c003041274c00301bd67400500800f17002aec802e02e758003c0806b2300696080aed017fc00020801a7b0008c0802a08011050b035c80a8a0e4fc001e71a8e003b40f2d9801902a46680066,
  0x8003373b8300800426f988003c080592100a680807405fca8012c0800d0100ab408214055ea8060c2ad5000002080048196fca48024511ce400180800e17006a3c804e11d8480004087ae0001a081056b000154801cdb620400065b16280006080138b16920c801263d1b8002008023dd00179880c60808b910055e480520800b8d00688880184eed48007ec329f4002c1faf74009a080179f0390f080206c4670003009ba02d000010802807f92000540800bfb0687a880f87ceea8007666318c003603f0f0010a0803fcd000854800a08024410012d8801a0802443040e1c801808229130002848084080026b1ae94c8202082aa9100058881520800eed0153bc849e080334101785881c0080665b0159188030080e22b002508802a166cbc000c080049dbcee9c80260888a3f000020800609529c0028080137b02e1f48054810c9c006e021dc00012,
  0x80005308002bd1c1fd1003e0803f7d0015d4860a6bc10001b6080fe950020ac80e0037e1c004c080d9f70075b48048222054000258fa680010080034743ad48803202834c00222cbc200024489588000208009590205e4800c7b35fc000608039af01b13080de042b6c0058cfe9040042021a80008008001cf6bb780800c375098001c08ded0001208007bb009ccc80320801369000e38804624a3740002080085d004e5880580e6d480044310760007e14ce0c003a080a91b00423082ee080006d242f4c85d80509bc0010581e44001a080009d01a3b080300d90900078080016f080040700d241000c0800683005e88805808016eb008928801808549c10000d88014560ce0001e0dc87c000c0464140028080050908619c800608002230a839080320801f0f0083cc80908db87c006c01fcb40082026eb00006081af7b0000e48002,
  0xc298c000360cded4003a051ea0043a080070900400480241d141c000622f918006c08005d5005e408052890fc400140801b05001ccc8046080e0530008b880060e3634008c099a5a3000014804e080247d00270880ca53f7b400ea13eb4000601000035080006d0a3201000e063bec012c08001d39b47dc801c080db85000dec8020080240b00b4c4804c132c84003e080c853002e0080100806b590004e0802a144d4400500800b937b4db4817e0221d003a4835a080058042d9801fa080c3170006c480b411d674000c0800fb50036c4809614291800820800de70091148036050058003005008800120800c07004164805008c564500001480762069b8002c10001df0dc480801c01baf800fe0800815310474801005b194000e080434f00043080300801bd10008f08012080003b099a348004bf265c002408040a3000474807208000710fed4880e4,
  0x823bd50001e080a40c2c9801da0c9a6c000c07347400040800859001c74803c080446f00096c802cac7834001e0800509003448800a0b865c000208020650b40a0803a4061640002296fa8007008000e308003df010fc90012080018d080019107038d003601dec801be080b70d0005b4832e4f85a00006080269f05ebb4803c0800c5f0049d4805a224598000c06db3000140807c070009c880700217380008083e67d0001d8803a09b7e402820801bbf0204c0829a4e63fc002a0800c41006018800e0802ccb013fdc8006080006d08002cf05ba91004e18f6ec002a080043f023320803035b640000c0800a611bb9a8800c0800b5702633080700800b110018f080ec1e97b8016c3d6b0000cc04741801621d8284005001c99c004ea856d8001c08228a9000150801a08036ad00052c8024080285103616480280fb0f400b6029f380060080253d001588803c,
  0x800397701298801e7250dc00326dd618005808040f70172c8807a080064d0128fc80c40801aff0603fc801e0806f3d0082b08006080032b020f7c800614be780030080010710543880380801faf027b98804208008cb0062d480ee0800773036288800208082f900143c832208011a74144e083b40800f4f01e8e881a6152dec003a080f8710017e8800c0800c2500f4e0803208002f98c7074802a02f54800180a8f10f000008800603611c001e080118115d27080067580b4005408006410222ac801c01dd0c0024031fa400ec0812d6f001f3c80d80800dbd01c28c802a080146f008120803a02eaf40012080096b0364f8803803a708004c080214f003fc0803606dfbc0096217338002c09f8311000010807e081a4f100061c810803cb140034080049d02fdb480ae08002778b6f8080120804739005c0482961df27003a008000ef3cb0d080263b770c0034a1208c0026082ccbf0000508028,
  0x80036d16b2e0802e95253c005a083248f000090832c80a54800660ce96c00120800f07002eb8802a5ef7140006080c707002d38800a080132d008de482520dbf9001980800139029040803e0844c890000948046770bf80014080210001c3e3208003c728b20007808003df6a21b0800e08014bd001cdc8004080283100059480500827d2d000ebc8072080264b099f88800c069590000608cabf1000014800c09b89c003a03dd88001e0802c930b1d8c805a100ba8001208000d396bc7c800e080006107a758801204586c00340800c61411fb480c80800bcb0ff46c80840882c250000ac803a0808dad0008d08062a6430c03f00805ed9007b9482be0800dab04853083661f9334000c0800a571a081c801c0822fe10001a4806c08003fd28a70c8014024f8c0004080305b00243c800c0815d2500108c800e08007450a2cc8807e080e5a5000d7c803008008331ff474803a07ea680048,
  0x876fd500008c801c080085f0029ac80660800017080014b22be890014080254f0005f08012081d03b00104c82be0859d000d2080055100691483e20cfca8001808024fb010128803e02b3f400280824de100102c807a028aa8001003f348001e080172300c84c807e022fe00036136eb40084086c48d00012c803c87fdd400900802fb30006e480064992d80012067f1400aa08002d700c6b080040809e2d0024488042086034002c06d504000a523ba8002602812c005a2a3ed8001c1e1f200150a23a800024566f580026080394d00087480360801e2b00ce80804208001b100e74c801e08000672159c080405e1f40004e08000f1164bbc804479ddac031208001fd2e70d88042139a5c001c1b56c4004a0801bef00f148806407f3e0000c08b384f0000a880180801c4b0031f880247cff5000360940d3d00000c800e2e971800b4,
  0xddc400080080020b0800815008a41003a08059f5009eac81c40833ba100007c80a008060bf004104815e08065a10116c8802e3a51440002080d8550004d880700803ea1000fd88014080701f000a60803a080187d00092480da0804e170005688142080039722e804817009e3bc0024bf2c0c00303336bc0012080221b030778808a08021410045f4800608179290001e88076c6993c00067388d000d21f986c006006fe94003608000590515a0802a0801da5001af4802a08055f301d598809c0564c0011c08023f909ecf8840c49cd1000320494fc00f609bfe0000a08002cf02f40c8012080b6090071288006097de4d000024802a08028130164b8801e01ac34004803f9b4002a09067c500001881524a5cb401c20800bb7713b4080460800e9b003edc80260805da3002d2880280803d330016f8802a0800065049cec800c0807027001ee4806e08000490ae2f0804e5a0f5c00100803c850073ec805c,
  0x803a6d0006008012c6eebc0026080283100433081923ecb4c0102080015d0800175041bb900d00800185047f88800c58c5f000900fdb300014022b5801000800acf0116e8800c052590001208019c704de2c80260800cb5003da080040bb098004e0800067080006b09ae8500026d01d8005a0804135003334804603844800ec0816e2b0014e080340801d4b0cd39880bc08011d7001640802228e74400da0eaf88028c100001d914c108276779a9c0074081763b00160480ac80a1ec008408023330dad24807403291400821d5c50000e04484c00307049b40022080032946cb3080a8080683f011a0080480ce0700038080018d03bb008016080015108001d301baa50026080c09b008b88801208001855ef2bc80340866c3700003c80b6367c90005a083167500004c8066589af000940800115114e5881ce080493d011fc4809e0e66f000a201ad34001e08000c508003730565310028,
  0x80074f002f68810201a30c001001bf3c000c480ef4001e080057703ec10800202188c001e08821000700800c913fb49080362778e4000208020ab001360801c08003d14ceb58801a080040700614c801e084c7290001d881c8080023901bc8880400803ffd000468801808000df0399a880de080006104b924808c0800ce5025c4c803608098f50045b884663881dc0026138fa00004083c2fb0003a8803207061c00b415c4dc001608038cf0127e08054083aa810006d88048177ac800a80800a49819498825a082f4cd0008fc807608027170062288002080062b006bbc800a0803ae501e1e080320802ba30005b480280c8d0c006e0803857037190808208000d35b28048036080011b175fe08044368948001e18dbec000c08061b5000de4802e078f780062081dcc30000a480524e1380004a17020c047208113ef000ee8801208000ad08001bb1a034d00365b5a3800241569900018,
  0x8002a5080034703478900ae080356f05c7548212079678027c080051b62d40080520800fb324fabc8132080110b0464b8805c021d40005e080041b00615c801808007550027e4809201eb30010833c0a000a2080823f00745480461a487001f4090d1590000288012b7e2cc00060324e800040804e350198908018080023b08003ad00a201001e0209c4001e080006b4986d880120de86400f20800c5f07118080580237300354080029500fb28803c08006df0f37b080060243e400b008015c10f784c8090082da4f00072480ac4d6c64002c0b585c009a0803e330234c0800e08037c900054480480800fd90b9df480be0802755000a38822a0814c7500046c80f48efefc006054ec7c002c522c1c00120826ebd0000a0802806f270001408002a11579a8801c08000490f73b0800608019fd00195c80622cf6e000461344fc0008081b947000424815c08003290316fc82da2576880038,
  0x800d69696790808a0800cb5006e8c800408015c51c0dac801a0800071a7ba208066083443500011c80640801b8301a5bc808c0809d3d000be48048acb58c004e069ea80048481df80040647bc8001e0872751000084800202a2d80034080127d001e90839804c8e000a202959c025201de5800280800359004668801a4dbbd40010080010f08001910115bd00a408099cd002dd4800a0209e8005a261fb4001e08002dd026118803808229810003e8802a08000c1147664808e08003df0057d88042080002b07704c80080804c550017e480161000013afa7a88018081242d0026b880124aa234003e080c613003a5880402adf080060080013d08001cd0148f90044088252900007080c00806e7b00161080d21b45ec000a081fedf0004088006080101f1a447480140c6764002a08007f7104150801c08155e30018d8800c21a8c0000c6f7518001808046cf00b50880900800c77009648802a0800397005e2c8006,
  0x80055100d914801a9b99f000062b0c040042080005303b420806c027388001e08005a70c685c80040c287400440809aeb0037dc808e08007c31c44608008080062f02f8f08462401314000a49927800420800c8319c1f4801a08037f3024080804e280c8400102d8b4400980e5eac024608572750000e881140803229034be08046083364300009c801a065aa0003008f14000a008005fb82548080b6c095140022029b50001865376000201534a0005a08d9f4000a080fe75004188806c0800b6f0192c080120801795002f1c803008002f900537c80024b30e800a003ff4800e0d4cff8044814c7d800120867ca30000fc803c080091dc4536c80020927e7100002880220801b5500da94805608024410bdf88801e07169c000407a99400360284e800cc080a24d007dd080de2bc2cc004a0e4280004608028bd01043480c2,
  0x94338005a0800ce525940480660842fe30000a8803808052bb002648801c080027700c2408038080052f006eb0801208104b300290c801608001af02a60080e010f64001b0d2ad2005d0069c40009c2d82480010080011908002830313f9006e09e9e40018144964003a080028108004070187c90030080013702c2688078048cd8002c08002950969408028058d70006208001850112348010055e3c001a0800133050e588018172ce8003c074d700046080d2fd000d74803808418db0000c4800a187b60005a081857b000264800808004250053ec8016020eb0000e01aec4000a080089f001f8080480386d0001208ded0700002480de28f5f0005a059a24026408013070454a4810213dc100396080283f001d7c81e620e878002c040e40007008387370001e0805408002e300e5c88032077194001e0f0bf8000616957c00225999b80012,
  0x3e160c000c5111dc001a0800b4769e678803c0800223147710803004bc1000340836c3d000258801e0802bbd0c0c9c80180802069012edc8056561850022608cde2500003c815805e03c000a0802e790023408038268810001c08003059f412881bc080020b2119e0801a058604002a8919f8004029f808010804e94800d408003fd45542083fc08029c3000a288012bcad6c001e0804ce700b5d880408c4e5800020802ec300212c804608002ef0258488044875c90004608004b106c89480120801091004ec0802c08020ff0060288004aa65200150701c40027e08014b705597c80e208010af004200801a08011a1008d34802808001a306decc807203c40800c80800e75209878801e4c83ac00220837bf100079880c608052270104dc80807a44ac007208097d9004a488088080004f080006b0348a900025fb1bc0028dad32400300800e4b00543c8020100001185582c8016,
  0xae081c000c08008a527431480780800c5f00672c804e08090af000a50805c220ac8000608008f500727c8016080adf900aaa0803c08002510faa2880180826533000dc8801e0800de53056ac8032080246700c8388012080044346b8bc806445f7d4001a10ac0800a009a8d80038084f3550000e8806a080049d024cfc801e080082100afc8807808051a1004f388012053334002c080e2c90002d4800a0804273000408803c06ef40001e430e9c0060137484004202a24000b008005cf0c8d208012080094da31ec4800408119ad002afc801a069b000046080134901f9d4803608100c1001878804208007090036548074022424009004e164030686743003a208004c70629548082080085d19ada8801e08000f10ff44480b411fa9c005a04d430003c1015c8000874d448001e08f494007628146001fa08001150135a4800407b6cc0002048ee00016,
  0x800edb3e0418800e0265540024603ed4020aaea63000f60808803001d2c807e757478002208006cd03a6a4803c1154940020935774003009f13400040ababc00300437c4005a2463f001eec14ad405040800eef02f2348004080635f00978c80383dd65400460225a8000201c084001c080044307a67c8006080018d026a00802401ee8800180970f8003c0800277064170804e088372b00009c808a5deee001260800a13002d0c817a01cfe00008042a90000c0804045003b68801c080002f08003d71523410050b44f60009408757b7000108800608003df3d437c8008080462701ae0c803c0801cf300352c805813e96c00020235900066080254f00286c80120c34c000881615b000501375700046112e6c008608006170079588024080072705c950821c199c78001002b1b804342e7b1000be,
  0x6e894000629ff0801cc01cb3002dc08017630088688020c85f48001c080189b004b00803e08000c7080010d08051d000a0c681000c8080120d0034a0803a08ee1ad00003c801488facc002a0faf100046080068507224c8006085b89b0002b8800e0800335006434802455f07c011a080003508003590607c10054031798009008016d9000da880343a6290002008491d10000d082c891f440001a082f749000064805a01efc800180892e61000038805808000c723e728801e0827b8f0001448008080011b082424801e08153e3000550800a08009a303026480680807685009ebc807e08003c7067d90805a08000c70a830482f80800293007e5480c60ff7e00108080024b080028d01bf9100de082f9350007ec80ec080a0fd000adc801c082942f0002c4800e0608a8003c08000470d931080660800bfb0028ac80be0802287030a688024082a5ed0001e0801208163c90002048066080004906a3b08014080062b045308805808062a500c2b88048,
  0x869edb0000f080a2082bf6d00009c8014080260f0030a482c89e97b401040800e35001064816e087f500048080002b1e7b4080480d1ed000c66b3944002808055ed00033c808a08000a360b1c080360200f400320801e95003290800a03c75c007808004090f0024802c052acc000c37666c005e080010d0315c0803c080392302aa68801808004d502ee48802008610cf0000288058080ac4f00424881da0ca1c4001a095a40000408390250000a88060080020900c94880c2080bc3300195481e009412c04f827c274001008005e72eb6848012083c239000300804208030a9000f6c803608003010051308068080384b0004c0806a045c6c0020080eab90001048004118df4004a28783000240932c800100806d2b00124880502d0a78007c080015d00d350830808007c3003e808012080cd6300013c805e0209a000300814b190003c0800c0e4d08003c0800cc7006cf0806e,
  0x8ac108001a0869ec30001dc8006025ac8005a1c10fc000408005f31d6e8c801a0822255000188801008089cf000ac88044080026b00ae20804608009f50de294806019b26400360d3908003c0827239000150807e08024cb00a314801e0971b800180296b8001a036b5c00760800b1b00a7b8804208000ad016e24800c0800481080068300567d00080808261000e6c8016080023300d110802ab2b44400143f503c001079a58c041001be84007008001331b4f2c802c08001250155d480f6042ef0042c16673800100801223026c58804e0807a93000a5c8014050dc4006a383b20003c0800cb5072d68803c08004250040508042080008902ef5c8024081ba070007bc8032048f8000040800a8110daa880324fb31400060803833037f78803608254170008a48022258c48001402b970000449a058004e042a2c007203346800c20802ff500187c81ba,
  0x8011690265e4800a08000df011d488120061698002a199ee4006e141c68013c087d9ef00006080a20e45ac00660809e0b005c708362cb455c02a4080327b00e3f4808a08013570021f08056cba1dc0088adb4940018080082900501c801a01aff00010031830003008003a18866b08038538de0006021d9a0002a131eac00820800955873558803802d8d8003408001152de1f080540816d39000c1880440de400003408115b1000198801e08018a70032f480680450040042082e1ab0002d880fa25f46400900812839000abc800e0800665003068800c08001eb07fdc080040800a630ce9e880920f6de4003020787405100807ed300049482fa08006f11023e0801808025270840108054081e29f0003288010038e38001e01f08c004409c71b500001c80460802159002028805a080187d00156c801208000adaabe00803c08021850009d8801202ccc40036,
  0x8010f3006e4c81fa0800bdd0063c8818008004450135c8802e080006b080011904fb6d020c088a5170000a4822002b95c00a203342000440800b6f05a6c8804e38c78c009a0804fff006fd88042080abfd0001a480120868557000060816a2cc5540004095e7400060803edb000438802c080046954206080300830000088ae29100018036b40003808057010002b080665d460c004608008ef398e3880480cf348030208ed54002a0a01b00010080035f00e1f08008080b50f002ae0802a08059d1005b5482e20a24e3700000880d8080024b1ef9f8823e0839bbf0000e4801a08a8eb900003880880801d710d59a8803c400920003e081df5f0001e480420800175014b6080a2080c0d700152c80820800dc9029388800c0819df300018080140800503129a88800a3144240006080e34d0052c8805408ff4750000308008080044f026480800a0820177001374801ecb9670005c09f658002408036350101b080ea,
  0x86d8e500006c809808091bd0014e48292080001d0bac9080060803db501a1fc80540804a8f00abfc802408004a300aa4c80f20825b47000730826a080041900e3ec82aa0b5ba80048063be800141ec770002e080baa1004734801a01ce40003a02e53c00bc0805b190002e48016049c98006208005cf01177480040800eb9014c7c800e08035e700b3c0807801aab0004008016bd000b10800621398400240405b40008080048124d66c803c51873402d0c5e12c00a008011a5000d2c804e0232f8007a080159b009d04806a0804cf1000e7080c807136003e2080020b0912548008039ae400461000017352140801e08489fb0001a4802a080ed8b001b908030081a0ad0004b0802602cdec000a08037450090f0802a0914e9f00003c801e080012508001fd00f96100201bdc6000100800d87077400804204083c001a2809880030080128f0092f8807803aa380084080a4ef0014f080b2,
  0x32b22c00840803bc00580800be105d5f4807a1f921000460815c1f0003b48012264f00002004bc40006c0800af10078f882fa08177e90014a483c60800269016cd88004102720003008002772ff400802a0cf36c0054080ba550001448020083b07700058c807c206ed40018667a94000c1d57040072026e20001e1390440044080061702ba2480700beb3c00420ada480080080051700824880280800c77001f0882184f28c8000403f0300032041e6c0064881fdc00660800577004c68805c203cc00058080562f0033908018080157f026be080120803c5b02e4ac80620e51c8003a080011501cf8c803e0b385800820301740066080151f00e2f880022af7cc006a08000a7024ea08084080009d0800295034b19003c0be020006c084dc8004408000710800191053e010024923978000408000472108d0811cc926f8000a,
  0x33af0003c2d8918001808045ad003f5880780805d4f005eb886720832bd90001c4801020433c003c0b1d7400180cc12c00420801af3024198803c0800071080010f0c59d1001408064ab004738807e0800517006c5c80282262e40026427f9000060eaf34006a080997d007cb0803c42871800142161f000b20809df100018c801808404f30001748024081799b00299480560808b9300b0388004038b2000020a382c005e08005c92116e08092081df89000e2480ae080571f0007a0804e026b8400b4081294700384482c80800ad9709bcc8024080360700c06c80a2638e8000245ef248003208048a1000d1c804c080e72f00642c80a802915401f20800fd30207d8827e08008bf02332c8066080020943d3c08018080346d05d290801c08017b30071888056081b14500025480d2080555100a408807008001c100c918807208368ab00062480320801615034160804c080568f004038807204890c0044,
  0x80006108000b5034e91008c0800a813e7128802884bb380194573e20009c03ea58001608021fb00b13c8030d5762c004e080485b0093c080140805507000908808203704400420800599116190800e03d2ec00462b600800680801871230a68803a08001a547f3c48014d56574005804ec6c00200809247000c1c804696d98001340caf1800169eb6140050083d0ab0000dc801808337330004ac807c16c014000202fc600106098118d00000c834408020690006dc80ae0e06b0022208009ad016894819c0802b4b0022ec80260803a150004b880a60c198c003804270c00340806b230016a48020080a24d000574801c0417fc00800801f8509f9d480160802af1006ba080061099d40006080568d0118088078083a8f10000d881aa02d12c001e080048101add8800e06319c0022089d73b00004880a20aa1cc006e0327580046956ab40086,
  0x800dc71d4048800208db241000074802a3e19a000060803c9703820c800408021b50079ec80620804b07000c98822e33b8640058080044f00383480360801c2d000d50801e1c8bdc00de0804dfb007fc8801a0807dfb00373c80220800751002a60800e08efc400040a4514009608028130038d080980243e0014a01bc4402ee080151f001990807608026ef0021e4801a01e430002214688c001208034ff003318804408013f3000d60816c6333d8003281c9f400f0080004f09f304801c08004097cc20c826a091728003c0a26000032080598901f49c802e077ac000a4086c1c100003880720803c890137fc801208011c51e93d0800a0254f4002c08030c70073248010080009d080012504581d005a0e6af0011a0801f4900207c81ec080391d02ab6480620800161080065500f561004803d5b0033c13e4e80016080017f01cfa480060c0120000808000130800049225e91002a34c8bc0046,
  0x9f22db00000c80241c1fc4002a08015d72b94a080380800b9300c790807008029bf003ed0803008006532edeb0805c098a080004081810d00039080e4080031371d378803e0326440006055d20004608481f900012c803e3f9a48004c8c0100002a0b186402c605a46000186a1a70001e0800be14f64e4803a180000b080004943dac1005a4bc1a401020801e1301a83880e00801931001868819e08013931709ec809a08002f917380880061c6a64001a1c070800e40800a85020a50813e321e8c00960811197000c5880462f54f4003008017e10d6aac801e0247800024080016f08002bd00d3f9002c080069d01b5e080d2388ea4006a080cabb000138800608015170cef7c8078d0b81c000e080078d002890803a61134c0006080036d053af0803e04d314024c08005ab00af04838e7be8e00042080035f011c348012123138004e080e04500387c80bc08002ef0140848016,
  0x829e79000a1881061df4840026080240b093d60804050d720001208021f1000834801414f26c000a080ac0006e08003ad2e6c248198abb504046c0800a570111fc80360801f9d01b93080360802a01002874808443b8f4002608045770003b08006080095500dc34807e080b735002ff8800c03a5d00016285d2c00140c1f461000004801e03a1000006b85a9c00782dc65c005e039618003c08059d1000f9080180e3e20007a08000f15c88ac801e08008ad01423080ac0871f800480800a131f2e288030d34e6800200800e0900a67882f808027e30067f8837a04aaf400120288e00034080021d008988804408056230037308006080030509ec5c8150080084113fb4481e40803c53000d8c802a08228bb0001688014080044550b400801c08000e305de8880720800d0f03b51480020800133080042700c5210036080111500196c801608061cd002c8881020801147110d54800e0800751096e188016,
  0x8007610029688504080048b173150813e0827afd0006ec80160875880078029e380044028450004c15ebc8005008006fb0021b880040800f4d005670801e5b50b40014b181740006080003b09f800800402e128001208001370800251015c0d006c08008e900ed848014081b41500103480060bd518006408005515982008036080b82700612c804208129310001508060033db000e608044c9000e2480b2080078b02982082e4055f1800160826f2100065480180863d7f0001748026080075728d030821c08036590534b88348162698000a065e2c000c061cd4003072fedc000c08023950074c480ae08007b5103338802a0800e21339a14807808000c7038f0480680800eed336844805808016192ae6ac80129e07000008080064700b7d0800c0800655013fd8803c081be530004608022336bf4000826e36c004c0808c3b0070a4802a080dd9b0001e08090080024103780080d20807b55000b1c81b2,
  0x29d5c003602d87800646bd030002a0807a15018c54801e08000a306db00802a082ee79000084802408008e1001ddc803808064c90004b4801c08008158100cc809618c8d0008408001f3ab0918801e0802033002f4c8128080543500512c80c00a944400dc080263b001a64816a1c8dd0003c041b880010080c02f000438801e04e8040044082a11900089c807c080018503060c8384056d5401ec9bbf5c00083c25b400600805c4b000a4c80282e7f1c004a0f0c680006080016101ae048036081ff010004708052331ee40050080325900061c80c42fd384026c24250c005e084ab0002c088ad8004c6a9bc00042080479900210c809808012af01a95c806408004250aea14800208008510089c0804206c1c4003c080320900247c8052080089f01bae08026050e4c00040801d210463bc804208003b30631c8808008002ab0efed88010a50fa80128,
  0x916bc00840800101ba452480260800b110786b0800c1ed8380028080388f00d788801e0800eb10093548012172ba800c60822e31000b04805ad540f8004a0bb68df000004801e0385a8001008006b9495f488050080070902208880dc080577d00d3e0810e02475c000e97e6980178b62c6801340d7ef001ea020f4c00c2787d380204288d30006a08010a306c1448038080041b00cddc8016665e80009c105f78004208045110007d48038080c88d009a4c8012080035b035050802e0809a4f00020480361a4e28014a080136900171c8002082b1e1000190802a0801c4b0062bc802405c88400a00800fa3005484801a0800043bb9640801c0800139029a4880380e8c78007e0800fb301eb24823a2bae7805080804c07000468800c08000710514808030080159b000de080240800c9d002478801408197bd002510801608708bf0000b4805008008bd018c7c806c01c4fc0024,
  0xb0afb8001c0809cd700198080fc08005570029b880180802ce1012c18808608002391d9a4481500801c2b005d14833a08009a90309a880bc08031c7001240802a0f4f4c0016080bd8b000fc0808c0800db702ace880464612ec00149cbe34000a0800fa70318608042084196300006c8020080018d1d0eac800a8bf2180108092e6800a80800bb90482e880380801df50cbb58803c080f599001dc0802a06764c00e41989ec011e0a6b4800bc8131f0001208005659ec2e4801c080375d03996c800e0811ff9001118801208065a100c72480e80800577256cd4802408008a53efc94805a11cdd8000601a85c054236ab28003c08007ed4eb600809a08026810061ec804a9b5588002404ad700028a91a6000e416ba6800260b0b940036685ca0002eb21754001e08003d121301880aa181c6c011208001f72ca090803066a0b0005608049e5002d348040,
  0x2f10fc009e0805abb0014e0802401fcb8001c08007550e93a0802a082955b0002c48062046d380064080374904be4080c010000ef22e6c080620804f750006ec801c64e54c00f8310e64001e0cb0a800b83c8088003c080036d08007eb00477101ac07d708027a08009eb017364800805cd4c001e5981680010080169f0485e880d21857fc000c08085e10032dc80020973780010b0260800320800ef9002164800665403801840800071745f20805a080adf500612c833e0804bad000c5080d80801087031dc0800c0810e530007a8801208026c30098b4802a080a039002b7080161bf1ec0012080007f1816e0800244da6c001c0802dd3003bc4801e08014cb0081d8801401a2c0001c0801aad036f48801e08000e30d2d74811a125c2800d4025070001602595c005a080021d00c27080d2054e7c01040491a400d602e03801fa080365300160c8006,
  0x8016f701aa5480c61baa4000ec0806727001d4880be080018501b3fc80140803bff00e5fc802208083ed0135008188a53a7000305ade700046038e7400a4bfde8c00e408002f90946c4800a1b2e2001100811d350002c08120080074f05ed808192082196500016480b2080240b060798803c08065ff000780806c1807f800320806d730002a4800a0800185039f90802a0849b5900030c80180801c450143c4801e64bd500030100003547e6b0802629c8cc0400cd803c009c084006d00012c8008080d52300739c8070655dc40030b9a804003208058df01b4d8805a06c70c0006a1553800100ee188001e03e1fc000808001df01898c803c020d1c002a01dce00028a73910000808009a9002180802801acd0005c080025169de5880d0194ef802c6364d6c01000885d390000248032ac1bb8004e6f57c4001e080076d00e930821a,
  0x80018d00aee8810c08001df01a40080260831d770006bc84c608003711cfae88090791d180038080319f000de8801c081c67f000720805605cee4005a0fad00001e3d4bb4008808007eb0039e48032080051b00e6f08016080f1af0001ec801e082cfd10001f880300800d691018c8803008008dd0077b880600800745001ff881ac0804ee9001430811a01e2140210735d9c0120080436902c7f4805a0319e80004a28f4000125b518c001208008ad84cd0880726a9f74001a019fa0001c0d402800420802a5f000a5c80303ad214003c0843f39000324804e2cae70000c2d26b800b62b4284003a76cb48009808000a361ffb8804c080013301527080de080241700126c80ba0800a610734408078100006b073e90800201b5bc002a04e3f800ee36cb94002c981f44004008005990276e48032022360004299a13c000a0801d3f181068807e,
  0x80078d0e68b0803e081add700017c805a081f2d700032080360803cd10031e4802e0242e8005a074e1400720d4a000050080bf71005ba0800a08008f9001b248086080017f11ee40800c080325d04715880824a9b7400020800fd100a760803008003a9270c40803c080025900d31882e602649c043a0b3e77d00000880a808070cf000778803008fed9d000028804e02bc0c006049f3fc00c414535c002612e858001608000ef0617c48008080305b00659c803c08003c70124c4800c84ff1c0028074cac0030077a54006008b71c005a026ce8002c3cd0a00004088a2800a208051250009b48080081c47d000a8480640827e2700039c800208005270269688082080006708002ab13071d001a2ff170000a4f761c008a08011690071b88048796b48003c0801a93170ca0823c0805a850008a8801202ce840016054c7800380c990800dc0825fb10007b0802c,
  0x80122b007c208434b4654800960245740112071208003c080077301893080060800745065f34802a080fa5b0011d0807a1518c4009408035dd001d4c800808000830538ac802a60db50000c0802e3900a538800c082f507000160802e08004bd03f78c81e0080079f1fc3a48002723b80001209ccac0058bae39401140ead8c031a092517300001082040800f5900689880067c59340046235f500120080040f0100b080d808063b3007d4080080806037000df08010,
]

theorem S0 : RSFrame.seg 52065074000000 52065074998132 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004114000105115401154005145100004154504154111041044544145500545154055155105445144441055500104544051115501145410555105115505554414115115514554555154514155514555555511514554154555555545514545154515555544555515555545554555555515545555555555555555555555555554545555555555555555555555555555555555555555555555555155555555555555555555555555555555555545555515555555555555555555555555555555555554555555555555555555555555555555555555155555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065073991808 0x0 D0 7622 = true := by decide +kernel

theorem F : RSFrame.finOK 52065074000000 52065075000000 52065074998132 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004114000105115401154005145100004154504154111041044544145500545154055155105445144441055500104544051115501145410555105115505554414115115514554555154514155514555555511514554154555555545514545154515555544555515555545554555555515545555555555555555555555555554545555555555555555555555555555555555555555555555555155555555555555555555555555555555555545555515555555555555555555555555555555555554555555555555555555555555555555555555155555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065074 * 1000000 ≤ n → n < 52065075 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065074000000 52065073991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065074 <= b) (hhi : b < 52065075) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065074 52065075 RSData.cov b hb hlo hhi
