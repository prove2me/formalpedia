-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065155
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:33:17.69815+00:00
-- url     : https://prove2.me/submissions/c14b491e-79a0-4183-ac49-9b2c8603fd28

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065155. Every even n in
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
  0x86bd9000360854c250000d480e80811c770000cc80b00e8f6c003408263050000848002085d947000068801845257800707eee380018080055d41887880cc05529000380817bbd00040080ee725db40032080a74500cc4080fc42545800049165c000540989b99000018823008b508030008001a50b4cf8805a08007f70027c48022080392f006240800608001914a310c80a2080152b000d50801299f78c006608007eb0064808030699f60000e08001e70d4f0c803c68656c0024030ee4005808011450f19a4800e5fe8b8037208005ad002a8c809005746c00100888b4000e044cd80004080ece700027080320803b890509bc800c0cdacc0024080e84b00026c807001d004001e033b700006050cac00780810aa5000414803c04b57c000c080002508002b309dced000c181b3c005608048e50007008064309528005c5ccd801604,
  0x3032c005a080008b08000e52dab6901cc8ee720000808004d50107508082080011902822480840800d6900111c803602842801520803623000824802408a5dc100001c803c0800409009004802a08031ed02b6608070080010d080099b00d501003e080d8d700118480042000007409b54801a08004bd1af098802e08006d904da6c805008016750c358c8070024444000808006f7a9002483160802a0100465082ca2d228c011c65198c0004080047f028fa4804e149c40003008061c900066080c2112874004e08000350490c0801c08001bb00ce58808c50e0d0001e29725c000a0801c4509d0e0804a08001750b288c803a08123710007f881b2080374f001a448012081cf150000b080520800cc700129c80064a5ce000180800b5d17793080140474e800406bb518000c08122470004b0801408000430d301880c60358fc00d24b8b1800ae20ba44007091809c03f808004c11b3884801608000ef7ccec08038,
  0x803cf7001560808a4d5e84001a08008f91634a8807008000df08005bf0165a9006c080a6250076e0802408eec9300001880440800dcd0015508028100002bbfafc08012022074000808018c70ced1c802a02c7680072080032b13558c80060800b651ed4088016080158f0014ac80662711100018daaf6000d20250ec001a0800c95018188801e08043a50020ec80062a788000783ec33000c60c919170000048106080467f001608826a08007bb00efdc81a067390401009c050402c00460040028080015108005990131f5006e0801bd100c208802e08002e389187c815603c030001e080854f00401480800802543026cb4800c0583e4000608002bd0262d0803608230bf00030480122ffe40003c080811d004588800408015bb02ba40802c080004908001af1f314900100864d8012c02133003ba086c14300015c803e08001cd18a100801e08016bd001054803c0801169004fc4806c080103f0077b4801608000e908002c503a729006e,
  0x3c20340026034b80008a0819481000334805a020b48012c9e156000ea09ec5400d208023c9000db88166080ca3900318c8030083b59300003c80082b90dc00a608015b51f1520800e152bcc001008005a707e78c801208000c7097200800208029830010e4807e0802da90037008028080018d033db08048080438b004020812e080446f0040dc83f00800c770017bc8070019c74006208087a100214080a0031500003cc73578003808011e700111880187153e800e47cc36000c613f6ac006a08009850a05c08044031828002a624a54004c028bcc001e0800257011850802009a92d9000010820a080399b000a7c8028290364001e025a10006c2a0e58009c080011b022620802a08066d101ad24818810519c011e080277f010980802a0568ec0008058f240088080a46300621c8054080024b0082ec803e0fa2f801d4b848c001f0,
  0x1bc6c008c03245c001e08012c1025808805a08110d7000494802e2fb368000208009258edc2c806408068e100078c800c080018d1a6334804a080034708003c7007a510040058710005c081148000a080086900660c80260801369001208801e3a1cfc01aa01c628018a08146290023f4801208006a112e0d0803c080035b7178e8802a0800115104a24805a0809b8d00057080620816d3500035c800aadf598004e0801f85000bc4804a05c2280066ad449c0024080594d0293748016170f88005a6aeaec00aa1196c0010208006ad03dd9c80ea0801f7b0065d880887f3fc80252d193ac00501352ec00ee636b58001eb74a040012081328f001ba8802a4dfa0c0008143944002a1ec92001600811abb000120822e08004937ef714801452a4ec002a08004d500e0088012297e1401de0914880030089275b00010880505780a8002e,
  0x822085000174802a08000a30b33e880143d5580002206d80c001ebc0a00002c085257d0002d8802e33b31c003625c6e00038080035f01d4d08018261a40003c080092f005f6880240895981000080803c13ec9800900700e8030a0801e0b0007bc80080800c950fe55480240e4ab4009a08001cd77dee881ec0817d470004b0848611fe14001e085b1870000a88006084c5a700027c80300310a4000821113c0018080038f080074f0062bd004e0805d130039a080240202a8002205190c000227cb50003c080009508000c7299289004008038d705254880420a5c9c00243000003656ae4823421162c003202f5400004528048005c4240000066082839f000bb4802a080049d006820805a4fce740042080d51f005d98800c0800e4b032e30814208003c708004fd008c1d02f6080010d02d0e081961b623400209e5f8400780810d9300385480460a5e880036,
  0x80033d077358805a08000891f8dbc8090080049d003b1c80ba080cd3f001b30805c4edd78001c024540008c534328001e37966400660800779020860811e083514d000174811a08000e500fa5083ec039ed800467ea5b40080080018539691480420800751041d0880e802b9f8009e02b744001821dbec00886d3cd400b40800089033bdc800201bad000160434dc0014060124000a0800cf10e77c880200837880012090eae700002c80347fb29400080805a0100073c808872701400740869601000194800aaa8140008c04f4c800ba0804a23000c44801c07d784013a0800aab003128803a0800b1b079c5c86ea08052ab0003c0805c080f937000448804201aa7400460808ba30001f8800607953c001a08ad03b00002880cc030e200010080013309d800805a080007106129c819e08007ed0042f0800e0800335004dfc800c1fccdc0070,
  0x853ae500003c802003d73c035201ab68056c0801c2700cdf08022080064d013f2c800e025bb00046080018d00a9448006027108000e08200b10006648048080002f21bd94810201d8d800100f8aa8001e03ad6400540800469015b7c800e13a5b800420806d27000704800ab69970007a13d2c4000408ce7f1000024808c07297c007c10000c716cf5c80724d3d0000740230d8004208000ef0d544c8036080715f000248802408006415499a0821601ba3400b4030a3c00280803c29021204802a0808f1d001158801810b70801ee50ff9c02260bc190001a08101c9001c2480c4080a39700021c80c808021e514102c816208028d90023c080307929a000a039f2a000060802a2500b82c802014963c007208008f9001e70807c2a44e800200800d690016a880222c280c000619def8000e1365440064086ba40006,
  0x37294000a080095900447080126859ec00189f18cc00140a2844006a079800000e022b74001c08009f53bc52c80660801d35044460803c0805e39000c78802a080078d001fd4803802eedc011a080236b0366708012039d3c00a055d64c000e090fb4f000010801e093d75f00001c80100802ddf06cf84808a08010c9247680800e080ddfb0005cc80340845bbd00006c801e093b40001e01b8ac00620800c95918ec0812404a56803c808000bf01c26883ac078330004e081393100030c802a0801391026d60802408001190d3fc8803202044c004c03603c000e080064d0068c0800a080f175003c0c80060800133080052f02136100bc08002ef00e1b88016036ad4000e080833500092080ac2b2ac80014080078d05ef60802a108a34000c095702d00001c80604e541c001e551608003001cbc80036c0e62c00780800e95023554805208058c102a9a88006,
  0x11bc44009e0800ad9001b08800a0800481016ddc803c08009e3229ee4802c03c4fc003018295c004c0804325009174800c0800269080075700a105003c08001af01ffa480a2080016100c978801408069df0010d08084080e81b000368806a90351c01260800eef01fcc8804e0811ddd001d348038080a7e300075482ac0800eb901dc44806008000e30270f48232080019108002b300a3210458083b7af000610800c080c9e30047d88040286548001e08002a500633c8056086380f00007080100806a8700f8708008080012501fe40804648cb1c00660800f29013e48802a0803a2700449480628e8550004608010fd01c9bc8066089fb8004243fb6c002c08005510b3aa48028080127d01e354807e08001010403b0806e08043f100061c8022080051b03ff308042080366100c92480a4415454002a0800a75008b308082c82ee4007208112cf000e2880380800949046b3880c642137c015c5272cc063008084f100881c80c40257c40014,
  0x801181044be880cab8ff74021c0804f2500218480c007c224006e08518e10000408058429a500008080080f06560080420800a13029e0480040454740014214eac01088aadb4002e12fd20001a080018d36033481320bfe280064080082901ab8080aaaf62ac0270080095511d31c80720860373000038809a08023b1004dc480480801433070e9c81f4080484700151480ae0802f4d070720808408001c1009538801c080065b0bbfe08024039f18001406dc10002e080041b05b5cc80181d1d2c000e0802ea3004af8801008013f31069088068088bc4b00006880404fbdc8003c0801537000ae080320a1f84001c080b1b300b8ec807808d0a7700003c8054625074011608049d30011c081c20800d2b0026bc826a0863299000028828c080f0c5003db08012081068b001a7c8018061cd4011c080006102b33c80401270ec006208044a5002a80800c185158004e347d940034,
  0x805281016b6080081335d000186bac20004e0890e2700005c80ee051e2800482a2658000c098040001208021b507008c80a80800859003cb4818808014a1001ef480a60800c1100f7b080ba0804c990074648018080808d00096c805a0822ad70000d88032042674003c38756c002a08002e708005bf006839000a247e6c002062b774004208029d50005908090021f5000e408004810101a884cc0fc4b001860805c4d00246c800208003b92c0d80800a30de3c000c375414003808002a500592c8006080661d002c788018086168d0000b880225c823c00561d2aa80024cd0210001e0800ce3003ddc802e032e38006e08029e90007e480be08000ef026e80808c03329801a808cf580266022bbc007008001c1007e54805a115008000c07902000300cc240005a486e94008c2c61f4000c080102500cdf4802e0800755003000808c,
  0x8018c1236b60800a0757bc00a20801fb5000f7883cc082acc7000090833e02b4cc00520881c71000150801a2969cc000cb94d4c011e01acb8015e30355c00d608012cd014e20803c1c2c480008080eb3f002738801c083ac63000060802c0803e630012f88016080003d08000c527b1b5001e02916000240804d2f001ba8800e0b5304003c2db62400420d9e400072a2f43c00720804219005828826e0800dd300182480c89dc20400ee08001df043770821808078770003808286081636d00029480204fa9e40030080232f00274c806410000290e4c3c8036080d6e10026a080120800337008664806019464c000208860630000288004109fb000d2080005903f5c480382cd74c00c00800a490136ac8096338db00048931ea0005809e2b0000608387a300015c80503818ec000c0b219c02a008ce7c00d005f06402f60804417000ca08040,
  0x50f280014080006108000df718811001c09bfa8d000018800e3c300400760800c61005190803030ce7004103d1c5001da1a57a400b2080001d2a9e28802c0804639005ea08060080060701d420805e1fd88c000632f8980098043da800480632d800e408071f5010870804c447af8002404c4d0003c082171f000978800e5e15f4000408392db00024c819208024f50027f0804e080bcf30001ec80140801645000c7c801008000b508005db03006d0054080013734f26c804e08005510045d880c22b23dc05be178148020408027c5006680808a03602c00345399040020080226700866c8028080035508df8480120805a01000870804408004a3006008804c08d150006006ba30003008000e929fcd080180804111000720804e0818427000b7c8002083a807000040801e1669c400420802479088480804608000d3031284801a2a02c0004e4f1b0c001608002b313c1b8802c,
  0x80bb6900635080b808015c1000ea081080ada9001dc0800557004328802e08018fd0052ec8032080025f08003f501230900061e5bf400220801a0302fa188024080bcab0003c080806e284000460804d6b013fd4808c080127d399cc480360801247031df0813c4d2d8800365a41f4003e0437f0001e081b42b001954804e088f6110000588058080144d03e328802a0316d4004203117000b073d81005e00730b0001a070c6c004c080e101004c2c800209b60000103c9de0005c3cc8c8000a081c1350000b4800802efe400061a2ec80082080002b0800151282dbd004403fed40016d026c0001a06d4fc00960db920009603b09c00700802a730591fc803008002a10068c4806c081453900393c80f6080199700327080308840700002296edc00880df8cc000e0add20006c0acd09b000008802a1067fc00c408003fd043314805a,
  0x48aac00d8080177b09b81c80060949a8001214c9e4007c080368f02082c8042080135d0412c8803c08000b367968080d20810fa30051e4801408123230008b48048080017f00c92c8040080073717a504806e0c25a800420802cb700094c80520806d27000420802a089df79000024801a45daa800d20800b6501d9d4803408005d14d913c81b608009c7051ae08002080026b080b9480be0800dab676aa080080fe290005404e3e804de08002e321726c804a0300380018a3f358000c1b93b0001c080021d080040f012ee9000608002a1015b04802608015f71571c082aa0adea40006080321d0187e080020806661000af480e80817207000aa480060801645008700804817d5700026080021d01708480828741a000500813ccd000c8080e808021850016b080ce072cdc0016164a180050025eb800a205d8740028080586d00069c8012080012519bdb0803613f98c008c08136f100010c83de,
  0x80a82b00251080280e3d600062021cec003005ebdc00160ae090000c080044301b768807808000670723d8801e4f017c004e02019000265b6bd4005e0800095080014b19306900080807d9f005498800c0800a8b00a400806c0220e8004601ad84006006ecf40024080d9f100627c802445ae84008c0800449080074500422d003c4dc074001e08002a5074680829807e6f0028a086f28d0001c4837006ec64001e080052901f26080bc080061f002c7880420ac39c004608038c9000678802004dbe8001c1196a000180801d690ca4d080081342a0000c041c18002408551ab000080811208007f71c63a480440800d1f234efc80220801343010830802408000b335464880c804d648000c0800da300452080460807967000444801a08004433ec5a0802a08251270000648084084a18300007480f01a0c9c0006064d080028539f28004808044db007b488332,
  0x8370970006d88060080db110008e880a2053de4000821d39c00300802dd3002b9c801608065fb008868803c08440630001e080c60802e1f0042fc80140811fc9002e24802e309e7000140810b55000d1880580b587800f601a4cc0050080007f08001fd022fad02821d558801a204760401580823e21000cd480a0080018d018f3c80060800dcd065bc881d60875f6b0000448040105f0c0026080003507b2f0800c171b9800c401c350002a083bccf0000b48012080004908002951144690024080156500c9f0803008006470a6cb080200847989000170802e0215ac0102654150004a01cce4000cd0d32c000a0800fd900e310801e173fc4008ccaf2140012080422f003e688046086e303000024801a08004250255c8819e24d00c06ac080042500e7cc808408010fd0c1f448080080d56700742c800a08002336bc358803608004b10113f4801a08167ad002a58809a0800f310bf5ec8008081b1550000ec802a,
  0x80b26900030c8032081c5910004d880ee5fdbac0038264b7400360803f79009cb0809c0589d8020403bdd001c008051110003308014020c18001618ac2c003c1427c4001e0800199080037100dcc9005408017d500f360801e080ede30002dc8006024c48011a08093dd009c24805c220d9c00908736bc01c60801c3d02a3c08074040d4801ba080011509773480aa094250000c087e9800420806cc7000494800a080035b073f20805a04da24000e0cc05000240d89e8005a088af1700011c81b049663c034208000bf037d90800a08000df01766480260909d95000010801017f670000c08009eb0370c8804a0802a55002bdc801c08079f7000ad4802a080003b379968806c08000c53ccde080120800565141dec80122396e80054ca54b0002608072ef00060481ce08006170c8788823a1dc1740034252d8c003c08023a7000ffc800e3f12e80010,
  0x3b0f240028b280cc006e080049d009e98808408a76002140800293020bf8806c08000b308001391837e1009e08017950015f480580800f0d00345c80020800871280ff0801e080038b0427ac8066086099700006880240800c070024a08060080015d010de0801e563af400ba129c100136093ef1700003c802c03095c000408003b302bf1480840805ea500f21c802a080006d4e1ff880660800d3d00a82481f408c4f850000348202080010701aaf082e8080018d4eb5808050080883d000a608006d9573c002431c4cc003c08005110072bc807e080016f059e488064181d7000ea08002f929a69c804422b22400120617b0002a080d6ed00016c804c137844007e30ac9800440b9ea0000c27ea5800783d302800060801835065374800c0801b050196c4805a0800c25007e80810006c18000420800833383a0c80b03c64b4005408000bf080028d066ff50010080081501dfc4806e080127d020be88226,
  0x801871166a408062028a3c00ae1467a0000408003cb00be98804231ca9400240818e8f0001a4802c080925700191c80f6950df80018031d9800601408e8000a16a4540030080266f0146dc80060806695004ed880da080044904213c826208005570c4b60809809a76890000108004080071f0087a8804a08357cb00004c812a080006105cd0080c6080030101bf0c802c0249ec00a808051e3005b54803a08002ab06db48807e0ebcd4006008002931f4b2c8314087ebb100014c8006c1fc180004aba3e000ce02ba540006080175d025f58803c0800419032b4080120279f4006a08009c701a028801a08012af00823c80160800685071748800804526800160804fff0011dc803c080bfb9003924802a080017b00e5208224085daab0000888316266544005a081c35b001b488024066e70002a0803e0901e99c8012082af950000a8809608003a9084474803e0832083000050801808000950800097038ba10006,
  0x96cb3500001080f6424bac01a2080210d0016e0809c052368002a08006b902ae7c806e036c68006c081dc3500016080040821f19000198800c063180000e08008530096d48006080064101134880060283fc004e0800cb902c7b0803625f80400b2080000d08000ad2a4c21026011912003ee0800f475912dc81d402f604002009303ff00001c80180cd88c0006080e0710005608010080006d157200806808004c7366830800408006f7008fb8801a08005c90259b4805a02644000e2c4fe3c00c8155734001c08d68f1000084802a080489700ae608090080009d9474c08068083c4090001f0800c0899d990000288036c315ec00360bcc80000c851f38002803b9e80180081badb0015d883f007d0b802a808004b1021758805898cbc8000208041cb0095fc803c11ce4c00428a58e8002e0800a8b002034800e080189d001b40800c080599f000758800a080002b0a21d4802a,
  0x809bbd002990801c3edbe800c8465ef8001601a1e40036375810001808022e101212080fc0800af300778880ae12950401b2080060d00fdb88100021bb8045008002771e1908810a4ebb4c0010080033700891c801208002dd1f6b30803608007731e1bcc803e08057ef00a6d880a009a9c800080a4b35d000008807808013f30aa138803413932000aa3ca80400108fa804000e1abdb0004020cd90002c03ed980006081a6ef00009480160fb04000620801e4f01bd7c80182217d4004e0800593007f30812c08016b5001f188604080006b07c830812c08007cd00d9f8824845f0b8002808038c5001038802c08ad34d000040801e08000d3039acc80704e314400260a33280018134828002808001bb059e38801a0cc41ad000004802e059a7800360d5fe4000e0a5040001009de6000540802e6f0023b8800c080139d0961208068,
  0x80dd7d0069b483a408010a5000ea4802e080061f3afba88036046c14003006cbc400260803ad50251b0800c080018d033658816608004bd00801c8156080022d990fc082ca08c394002c9a4a44009a0663600042c9261c00200d5a840012391bc800780800fa7017e48800c158fb0002a0801c5502efac803a080201d026ef8800808004c703989880542ce5d0000a08009a303138c805001fae4001008001cf00ef3480501ddafc00100a2f33d00000c806e08012730014c08004080002f080046304c3f9000208031b10090c480280f52bc009e038eb8006a0ca4ac00c802b94c02b25467a0040282eac40246080073700ef30800a082aa390002f4801a1755c8005208012d1017dcc804805c304001408308f30001e4801c928614000c01ef9c005c080025f023e3c805408123dd000c74801e08003d10059c080280800cf7013b908018080008308007c9027e410008,
  0xc0b224002808005c9002b748072088f423000030802608008410050148444035cd4003a081f609000258801808003350047888014080023336341080580efca0004e02090400187702bc005a0800a9f1b94e0803c02ad38005a4d19cc0036054dc800380800e21007268804624d6a4001808000df0d3b8480024a1c5800703ca60800600ebc9800861d4f14019201b4d8005a28ac54004008003d1044f7c80380801b7f0942ec821008011ef00a39c817a24af90001608043f90004bc80b610b1a8033c08009e3019400800a4e85d4003c0800977091254807e08319db0007c8800c08183a90001e080322d18c400120800b47239eb88016080010d03b0c4806608000f12aaaa0801208027a708613c8036033ff0007e080047f00605480368ba298001408c5ccf000040804207897400be08001fd080048b00f3c100080802291004a5080220599040030,
  0x79b5cc001ed01968004608021c1004f2c80064d238000020800a2105671c804e2382a0001208001cd0135d480480206d4000408000a3099384801819ce84001e08008212f80f8800606f384000e0288500024080319f00dee8801c065790001e0808cdd001d7c80603d3cd40002056590010e3ffe44000473d88c00300800af344673c801e10bc30000c080055d008088805008014b1067a3880040800e2701197080380800bcb31fc60805e0203f400c208082fd00052082b2080a5cb000bb483fc0c947c020464537c002e0800035284460800e03943c005e080016f2654888048029d18009c0800fbb02aa80800c080013d0283088020080e5850000f880040c5fa000140800a7f0226a8800c08000b5139660806401ba0800361c61940018126954001a0327c8001c4d52f0001a02417c0016080500300da708026,
  0x81b70d00042080a81c32f0003009d71000020bc2915000004801059132400de03d7700068083a819000040804e080089f004804800a080011b03051084c2080009508001fd01f11d02ac08549050001d48120080cb9f00018c80fc091c0b10000248012149d1800a2080092f0424bc805046771c00300804b77007d84803005404c00040800be904cc14802c080501d008af48084364cb400300812a850042dc80107c0fa4000e7efd70000c083f3c1000398800c0808b5d00ea80803c308fd80024080071f2a6a40800401d95800440800a57010450800c0801ab915e278800c080002b08004c110c401004c080008b03cd9883fe0804a7d0055cc801608003a900b4c0845c0800acf033a688014083a2790000a08004038d18001a0802e33002b34802a062f50001203401c00340800805601b2480140808a2300272c811e08000df08001cf075de100323059cc000608000d3080051501687100d2080160905ff9c8036080020b006ce08006,
  0x80a6bb000498820a08091bb00cf9c831a0bc5f0004c0800883005658801808023590128e8803608007bb0079bc8002b3d848001c082573f000120820002726000240800097080083301a8890016038d0c00320804a390003f8803c080004308001c104e971001c088f49d000078800224fe2c002e02ba58002a08022850574a4800e0801237122a9880f6081546f00058c80a00801b4f011274801e08001af08001b70100e1001e080035f018d44801415cb2400480820c95000524806c40432c000a08000b503660082c4b07cd803c207f9f4000a2c51a003500805a13002840802e08242e900011480060800a6f54a7b88008080fd8001808018a700e1f88030080d8fb008188800408366d30005d080080803275004660803a6a07ac00d21c8978002a094137f00000c803ed9dff800580803b2300649880509e7238001c0800013192d50802c0800095166fb8803a0a7f59b00000c808a080001d080004330fcf100027e91b40016,
  0x8a51910000d8800e080cf790003bc802401cd3c001e08024290097d880520800097062bec805008001f300c094802201c7d000320800445a26844802e0800649002df0801e0800f7f007044802a70aa60007e08058c10002dc800c0800c61001be480020802351002fc8801c01a31001940300080054080195100850080a6375cfc0008b8b1c400fc03fe9c00be080099b00eaf080ce080282101a84c80701456ec029c09054990000148280086fc4001208000ef2446f880144607b000482ad82000283815d0001226aa74003c080086902721c80ec0ca901700000480361f6ab00010080065b10a49080d808021e90274208030080230b002ac080ec847438000a20ac54000608064a300afc8808038a3f8000a0801b3700174c8002080076d08fcf0803c0800377012688805409c7300030080b52d0002b0814808000710fb9a080080bc590011e16fcbc013e,
  0x286040004608004cd064e9c80480804fbb013b548066084fff3000048802404b690003c08248802480817b310004a8809c0a84d0008a123adc00cc32ea14000a0801c9900b5b0801e1899cc0030092d9c0048080179b21f75c8024193adc00066500d00072080055735250c803c04341c000e0800a61001f78800a01e894003e03a6180088080576101213882c04325a8025266ab04001608011390028c8804408010870057e080180808351014510800a0aa5e5b00000c80060800fef29043080540800949166ab880f013b798000c088650003c08317b7000948800647b92c00e467146c010e085004d000048823c35a430000c084dff5000328800c08149b10009a0800608080ab000adc800a05b68000b40d0908001205895c000c948e64005003418400ee3fa6200072081605500098483985dfdb4015a,
  0x1fc8401fe2588480198080a03900047883060c28107000004801c080348b0381e48014076d2c00160800a630fd4a0800632b134000e08057a1003428802a080673f02341c807eaf15b8000c06a030001c0800b2d14f4d88090080e791004b1880541795b000721bb10c00c008940c0054080b8af0012e480a4a9f67c00d808124450003ec807c027e1c0060a4e2540002080118d0268908028080002f362400800e0802ea50013cc802e6c60d8006c18639000d808004d500450080cc0884b8007e2407ec019a2c679800460800305233fdc838008000531db12c8130022e24005008004e103b3b480884bb2d4005c080413b00047c801e1257b8008a080025f01807481080802e85000d24801212d520003c17b388001c08006b9020850800808148130000e080280800d690f9990800e13700c002822242c007402e37c00de,
  0x8006bb00b148802a08007c31bcf9c80360800b29656e3880605566f80014080011508001eb0ab0410130080172715f7e0809e08004c7011bc4802a09da37300001080ae080170900448c84b608013430041d8818615130c00ba08a408f00002880040800065028380803602f07c002a08001d3189840802a0a38fc001e08000ef020eb080240cf018001e0800607080061f002a0d001e08001b103a2308078080548f012780807208002ab00fa5c802002a46c014406a45400a6adab58006008008db0a6e7880320800649067804801c0808bff011304804a027c58008a0805fe700d0ac802228000038ff040c006093089700003c801404a0ec00180801acf0061f4801c089f647000084803ccd191c009e9b4650004013bbd0003008003b90096908020084fc1f00025080040800925007d5882960825fbd0002e48118208f8c000c445cd4006e0800053b4155880280849ff90000488014080016f01c60080100801d95017460803e,
  0x8000c1016e2c82ce35d870001e08143450018fc803296205000160808ca700164480200800a39847a5c8006080036d3142a88016bbd6f401340811f870007dc8192080179f019d20809a100001d9be55480360802309003780802a0806c5f001b6c802608003ad0a3060800679b42400940800b8901413c80500c8984001608062d501eea08036080038f0126cc810e080807700046881be0878ecb000074804202cc68000a69c51c000e54c5c800100800599031218800c080103955f4d08026080061f00260c804e0800d8b05a23881420800bcf7f4bbc829c174d940010081b81700018c80140801eef013804800654143800be06e2bc003608001a307e99080180a63e000560800089080059f03010502560a816800d2080aa6b0042848008133b340144a8340c006c06922401206c302c003406b8bc007a01b1780010081108300016880027473bc00341fa19c0072,
  0x8002e300a06880fc0f3f0003f8343550002a346aa4015c0a08db300001480c608003595e343880220801ca514ba948012080009705aa50801e09197400120819cd3000090803c080253100ba4883c0080050308006650045190018a242a800020677cc0018080156b0016f48010a57b3c000e19eae80010654558005408064ab000270802a0806fb500038480020849a0f0000888052b4993c01e8080076d00c17c815c25295c0118081aaad00012c813429edcc00de080258d00179880ae41513c00282a1be4001a080521f000398800c0deb80005a080e5a50007ac807803ecfc001e0940600138082c23f000830815415f258004408007ed00350080700805c4d00b82080180233100054021828001e2276c40066080df9900024080900bca60003ca99e18002c0800097080022d0fea51008808000a308003290cb941001e121b6c020c07c15c0030,
  0x39b3401520b3f80012419b3d80032080041908006790049fd0156080b6ed000ad881060845707000054803008096fd0018548044080157d00751c8034080026b04a6c481523dce5800d20806f790068ec8154080050329e1f4804a080004908000670d20b900c408003b900a8c081ec08000fb6cdc0880140803f910061c08006024cf4002a080153d027e2080549296080088021f48001810879800125472cc006e0a8cf800a008093d700640880020197d400460cac08004e080220f00a0bc817a08003290ab1f88110030d4800120427fc000406656400c2080220300cc9881120806251000a5c820624dfd80066080010112371c8016095fa0006c1250b800380801c9902351883181dff380004080908b0059a080060acb0c003008279b500036c8020080a39f005cbc800c30becc004808104f900199480220800cc7001f08801a2cbb8c002e080f7a500241880c0,
  0x801cc9005e68801a6f3e14000c09aa740016081af650002708014047548002a08144ad000be4805a08004a9a74160804e12ad84000601f778006a240c240014062bf4001804097c007c02b95c000608043f1000978801e080416500fe1c807803f984001a91e5c800e204016400360f14e8007436d2b000520800b65aea404807a082914d000928800601e49c003a087b0af000048801e0800829003ef4816a080475d032528826e0fe45404944e84ac001208000c504f480806c08000f1c0b408805e9373a4003c080127d06225c803c10c5cc00180e5194004208009ad080538801e1c6f2c0042460c0800260232540082080015d08006ad00c2e9004238670c00320813d83000a308018042e20000a13e90c003e0800a390019f080ac0800fa1011b6880240800fd1025d10802c082b111000338802a08000c5012ae48010,
  0x80061700dffc801e0809053002cb080a808014d501d2c080220803ae50077f4805c08006b95392fc801e0800287010378804c080004f08000610aa5510048120ea000500be4c0042c42bb48025257e3d4009442204c00420c6b2800902754d8000608400c0042085aa5b000198803608032090036cc8006080c2cf000750808c0840f990001d88028080002f08000fb18f25901260804ecd002004800e080517900f1a080a2db512c001c03651c001e0db798000605633400380e6f2c001c0616a400129622b0001408001eb0099e8803c0801a05075cb080160802f750006e480440800fa100ab7c8052080179f27ed4880380849cd9000058804209215d900002c824408010390447cc8234080844f00a374819408007db11175480120800fb5064ac8845a119c4c000e130708001601c14c0078080d9eb0001a4803e08000e9080038b043781002408003b3028d68800a088e62700009c80921fdc00001c,
  0x800bcb001464802a0803c3501aa488066551c4c0038080052720c7a480ac080326f064c14801e0335e8006c080163d02fee0800205a4f4000a0800f2902227880a29980ac00300800c0b0150b4800808007f70020bc8034080065505adec80380800a7f08f0e4802e083ddef0004e080180f7d10015e0476a4026e020418000c08011390019808044033f68004e2e55ec005e080244d000ea0809e5ac9f4003c1688fc003a08049b5000f48808c125d20007c08679790001f8807e2e05fc01b20802d6503b9f8800c0807beb001a3080360a6ce400100803aeb00e37c8006080033d007788800e080028d02c324803a09139e300004881e0334d28006208030c701a3ec80f42fb35c02d6080079f00fff0810208008dd0a866c80420848e800080805e4900bb1881723a47540012080007f07d550800808000a310b500802a080107300166c805e08000e508002c5027d5100742dfe38001e,
  0x80020b00f1b480784450b400f674e570066c08011692fcb48821c08003a102de2080280800b3f6995d080020780f4001e2ed270002e08011d10032648036087d6c3000138803208048190005a480460e2908001e0801d9f0182348006080007108001854e68d1000c2be2b8002a06f8f40006080338300958880487de878001408dd16d00002080640e40a800200808329001e0880580800287084d988080129e18001c801f3000ea157044005c08033a100383c80dc0801ea10007d480420800b65491ad88008165d8800420805afb016eac803cceef3401a4081862900037c812041435c000a08016f9098c40801e081ff9d0000e4803c41628c004e5905b0022a08004eb0055548396080006b2950d0802809e6a0005c08044db001f2880420800aa9075f44803c02f7c400709cedb4004e0806dc3009c908002035f14008e08ae665000030802408002833073988096,
  0x22658001e0803e09000a3480120800dd30052588028080001708001b7119fb900aa0360ec0052080015d00c240803e25573c0042081212b002440802a0811eab001b4c8066a1b2a0002208449930002348014080030102d094804208064f1000a10813008002ab026b50802c0823e4300012880640c1ad00096577be4001e080029511e4b88006a21ca4000604d13000620b2fcc00a22a0cc8019e08006115931148448025344001a0800e2f00e498807c3d9290000633fdec005a080315d003390803e084f83100003481ba0800029575e808008962bd0003408008dd39d6f8803c080142f001f50801408432ef000448805a0809f7d002114809c6595b4001c2d2dcc000208002d70134c08054021e980042080541300eb64805e0806989001278805408000e905a750807816d1c0005a036b340086080179b081500800a4954a4001e0fc5700026083528b00008c800c,
  0xbb6f48004e04ad5c005e5cb74000120832d4003e1f3960015631d0fc009a080034700774082a2530f5400e21beb68001a19943c0036080a2a9002708808e080048b4ccd04802608044ad00077083fc0800647002f4880ba9171dc000a083bb9d000090800625bffc003e081636d002188804251667c00700803a5b0003fc80368b4dd8005a06498c0014083546500059c80460806c73002f708036080028120468480200800277991a24800c7c283c000a019f38002a02190c00803f2c1400280acd83300000c801e0817d190001f880ce0ee3c4033435dd44001a54da00001c2aed4800980803d850336b8801c080013d08002b307a8e10060ab0de0001e04203c00062792b80008080611b000508804282024c01428b3bc0028e09b020300000c8032083f6130001c08030077f2000300800053092e00800c,
  0x80018d0800269064aa9004c080051700cc608084080085d00aba8817c08043ed007d208034ce536800b008058a3003458800c08004cd402a00801296600400b20803d33026b08805414abd0002408021e500166880140800125080013900eea1002e08000bf027b04804e08047e100202882100800151080025103c349023a617c7c00cc080002508001d38b1db5001a080016100c0f880360804c2d000ae480420991d8003c08001df2edf60803405fdd80020080059506ce188078080e6ef0004e880d011f0e8011a08000d32c13548008082414b000a94809c08000973b9c5480640800805b1f56480e01a215400700802e01000cfc81dc0f4114000a082b519000078800808011ab1310688066d3fd9c01540800e5901746c81ce057bb8007e0739a4014008000e308003d7014a2d00061dd07000360800b0303b014800aa04730002408618a700022880541de1a000180801ddb003990809e08012bf0015a48028082c8190006cc806c57f054007a,
  0x84a47d00006c80320800265080037100af490012156d0c00460800151029238800272fe4402c421a76c0138083ad65000214812cd6212400460800ed101bd3880740804393007c108022097704003c0803ed70005ac80d80882f3900003c8012058da0003c1022b8003e12d1e40028080008b06273c80260800be9049b7080240800959128c68800a04beac00420800407009510805a080001708003df233995003208121d50000c88004080062b014fd0801241a24c006c0827ebd0000b4812621c138010e080044500525c80742ba4bc0016080041b29200880129b391c001e09f94801f4887890001e0935e400d60807a9300094880261d440c01ea6727380254146320001601c494006e0800445080049d0101a9001e0800f0b0044d4800a080029322b8e880a4080236b10e680806a08005ad09d044802608177df0000e0802e0801e2f0554dc806c0883b75000054806e080015d0c815081ec,
  0x3211c00360804a7d01be48807811e95800060804db300a07c806a75edd8000808007570273e880248fa0e0005a04eae4002e08001199c13508002084350700004c802a0a615ed000008806c06a42003fa0ee1c4005008017b900588482528fb478016e340a6c000a208c0800265b8b5c002432c39c004201efa000163304d40030080146b000fb480a2036450004203fd74004a02fb880052444a140012080bdd10025b080381e538000a608016090c6ce4808a08006fd0a1ca0802a082b049000324806212b31800b204acf4055208001a30f900080e408000d31fd808803e0800aa901a20480063ebff0006008011c5005ab0801002e3b0000e5108a40076102288019a1d4a6c0168080085f0ef03c81141e14740052102a98000e06878c001e0522e000040459180006,
  0x80028700b314808e08009d90040b0805a080a89700ba54808c080d6af0001cc805e080585b0015a88074532dc0003ac6686400066bebc000320803445000a048028080dcd500177c8072743598005c080009d01bc10808a0801ce10d141c80ae021f8000de02ec94000a05ccd00006286d4c00300800a6f31fa04802c0d24e40016093240001a08008a553abec804030b58c00560800a61a583e081ce08016550a76b4813601c128008a31679404e03800003d8298cc056080e6ad000418809c0803f3b003b60800a08777df0000b4800e08013df002e10805e0801fff010c2c805a240000002c084d497000068805808075890016088054080003d04cbf08050098750006c0a1dcc9000008801c0800509003de0801206b964002a0801741000bb88020080445901b538804260879400060a449cf000008804e08002510118ac80240801a8704ec1c801028b1d4001e080b6e3001b488032,
  0x8326600070080093507d4c0c0323c5c84005a5d6d48000a080025700d6a4804e0803d73007e18800c1a3520000203cc4c001c08036530296c4801a254e70000a08024a1001c8c801802d15c00305371a400a40802ec3001e1c823808070750191dc812e0805071026bb8831008008290054a8800e08000df279694808a0229e8028c080031d00bcd080382e20e00022082227300015c8012021e58002a82a7cc004211f2e0002c08009c701113880ac021210007e08017cb013efc800c0800d5500df8c80080805297000ba4804608000c10800277086c4100323825d4003a0b61a80006086bd0700018c808608009f7005d50804208133f70005fc85d60822717000160802e3fe0ac0018448c2c00ba7a57a000e00d32a0001ebf8214000c057134008208034a5029ce8802608019ab075f3480102f0c940018080508301023c800c431a840044,
  0x8d98bb00004880381f589800c40800cb30b82f08074080a7290001b881fc01eed00002080055d00295480121fce680088081b72d000138802c0803259001120804808000ad028730809a3926940036046d1000a4174928003a0809c2f002184806c2e12d400de44e2600372173dfc0008080205f000e24806c08093d700032c801008031db0462b4801a08000710d5d40800a0800c9d02fd3c80180802c5702250c801a080018d12c3e8808a442d74001e0803e77002ac880240800eed0020908022041ebc001e81cb700024080032b54f8b8806e0801c8b003484809a0804c07025ed8800e0814b8700020c810c080340f0008348320080033b33249482160804b430006e8801e04d4ac0046080279d007fb0800608001b736621c81704bac2400f00f7d840088c1a4cc00060800aed0c7c6880b415d1a0002a03b8ec0026080003d4b3200803602d4f400a601abf80014,
  0x800551011b8c8020080963d00166c800a080013d011418800e633014002208143fb001938801e0812715000264805a0802f4d00364880b021ddc8004e06406c00120807d59002468806c26021000100801cf900a17084d66b8c84016608558eb000348806212cc640034080022d035ebc80080f9f34004209d9880058bdb568000808000ef010a6880a01e3e58000c08002ab034e00800c95e788005acfbe74000808006410064f4800a0800d211e399080080c670000720837d0300074c80b20802b6900058880420801ead00c66c80601d178c006c5118fc003231ece80048430048004060ac38000e05573c00e8080157f0130a481a008058f1000c9480a80801f4b05e69484c8080063d28ea3c80341dccdc0042b231d0002a01e144000809e6475000014805a0800a8500fc0880160a2294001a050558009a0802a2508952c801e,
  0x815ccd0001e0800808036e301f070807c2aa428002a09fbac0072080062b155b208020080006108001370b7521000408025b1013ff8803205042c000a08006a1ca9e60802c08000e30d3aa8802e4e94d40050bf410c0006080671f00028080780800cc7004330803c0800dcd0051b8807008045d900e5c880200a314090000088018080245f0116c880a201d344001609e0d0f0000188026080164f128824801c080631d006564802004a59c00960800be900bd3880d60802c9300084c800e0de52000060800aa919b7cc802e08006f1742368802008006b90135c8800caa0a2000be0804a570006b482ea080179510b8f0802208003a900ef7c83c60805c0f0003c0804406d1f800060808c5300098c80240806dcf0144ec800a5bd97000200808675002150804c080933b00466880420800463013f5c804e088a2a10000a8806c0800049180600808402cc280020048a18004c08000b50efe20800c08018f500e988803e083aa290001848040,
  0x2ccb8013a0808ac1000a4c80ee1086480188c2c82800e20801e8f00198c800c0801a890b7114803008016cf091cbc80aa0833f73000668800c156230009c083ee800102603e8006008004b1033d38801403ddb0007008008593e1c30801e08044bd0013bc8024080006b41e55480ae08000e3080026b0194d1005c08040210011388046267a4400081dcd04006002ba4404fc12d86c00c6080082333997881b004fdb8004219fe24002008000e3130e748046083365f0004988044080017508001af00b8610048080028dbc5870803421caf800143c8a4000a8536b3000486dc460009a08000e9195bac8014080622700724480c0220c040082101580008603ff7c004c08a16d100003c801402b5ac001210c15000a008014b1001470804a0800f250a2cdc815a576be801044906000016080326b000b7c813e083c097000408801e081ed150004a4849e,
  0x430db800961ada8c00120800b03005a7880080804e3d030fb880820833407000084800e237a7800120804729003f5c800409fc09900000c8024080971500128480183ece74000e0b5858004c08e2eb300006081b20327c4037208001d3027e48815c08001b1018fa080600800c0b011660803a08005d5009c9c80243ffd14002408021970022148006026d90004eac2b7c001a03dc00006c93c278003a08002570fffb4802608075910006f8809003e668001208000a7080012501d45d030001f1b4000c02e5f4001c1d9d8400360805c0b01978880140800161028040808208057d30006b4802407208400a20275100044080018501a63880340803c29000b40802a383dfc00984f4224018002408c011e08000e58ee00080420800fa31b446480300807aa10002dc804808026050676ec827e0800a7b01d3b080040804f75001a28802409f540000e080327b00ec148076,
  0x800cb5091d40800608006230a13dc8042065250004a3a91ec0028080433300a404800c1aaaa4002a08009493601e0801249f6ec005a08000fb0fbb0880180800d852fba288050080025700bf388024954c5000b2093aec0176081f0370005e0801e0819c400f608000bf198238804c08002f50b71e08440083f4c70000e0801e0800409080051700712500820801d750a2660804e080172300bff480200803335000d7c8006141218002266e5bc00260800295052b9880b408002ef04b140807008003290077a08066080a5f700c1ec800e080010d08007d301764900044ce5d0008c080275f034028808e0800823003e34810408002a104322c801c080a63d00044480f2d51aa8011e08002c51dde7c81d0227ef4006a17e4b800200e4c0800820800d2d0546e4801a08002f9054d708048080e1f7004a608118025530012608217c10014ac800e18d6d800f40807faf00ace0807808001d300c8d08038080052f002d808004,
  0x80033501306880fe06085c002a0234f8002202697c004a080001f074600802808003ad726810801e2241cc005a08049ab0006c0801203ef94006811735c001c7c6254007a2259e0001067f980000c080af9f000b5880604a0388000e08001f7658094860a08a7f4d00001880020803d1902051c800a080017f08001c900f96100e606613400280800191022164804421fd640016019b900072080033d01a154803206d4d80004020ac0005051a660000a0a91d0100000c80cc08017f30096e4803e16a818007e0827c9b00049c805e08025430659408006080012502376c801e0800a7f62c4d8800c08030290913e08038088129900011080be0802773001344802c02b324006c4caa7c044a104b3002be08018130dd0cc805e08a06b70000a880440801a210079d0801e0800db780179c801c0eb1f40012080481d01cc9880840805a1f0002d08026080741b008fb48022,
  0x80010102cae4800e0fed68001e09ad2c009075746c02a005377403a0019fbc029608006c50039708006035b4c00be032208002a0801f1b00c36c803208034a5004850800c040f58004c08043370078008026846e84001608051e30019c8805cad67d000a608006a1005f34801e9744a8002a080018d0ce694801408000b509a20480520800a39430578804e080032b024c8480367d8c20007405ddb8008a08008f5002ccc802e080102b16fba8800e06d3ac002a72ff88000408034d300063080623b8c54011e080056500a350817c234f680354470f90007c0802975013398810a08005b30bd95c800a0800db7004bf080320801933171ca4801806acf4002e603ba00044c52c2800d20264c400040cc57c001e020cd0000c09762d9000018804208004e10037148012080188504d9d0802cb6cb580052080fc9b0031bc8126,
  0x955afb00000c800c477b1c0042136e60006e0800071278d148028087f7810000b480661b45d8000208003df5c0e3c800a01df700038080042713d62080720f1b2c00060800137424550800401a9b800388cf2a8008e0814ecf00042c800827b834003c0800c83647abc803c08094a50002bc802a0800a6782308880120ca79c00d21fb1c000be3d730401da08253b50009f0801410d5e8004008028f70061988074080011b830480801ec3bc7400a6068cb8000e062bb4005e0202e002a00804f7b003a2080a4369148005a081c43b000164804e1fa678001201ccb40030080df69000d64801e02ff78000a0803e23046524802c6c76fc007017388c00180801697016c5c802a08cfda300007880485ccb980014080042d017600805a02c774003c304dcc002a0800e5961688080a808039bb005e708058080017503b8808036,
  0x110650000a08028ed00498c80120804ecd001518804a0fcbec0010721e24000c0809b7700078c80560812341001460802e08000ad080012502e85500540800ad90ccffc806e08015d703500080486ac1b0003c09516a900002880300800f43001648800c0808e730129808070037f200012080055d019dac805ad1d198002a0800119060dd48008081e305000794804604a358006808011830177f881260ce92402500800199012f8480988ac59c0148080018500d50c83560210b0007c08008c3904d88801a081104d00016c809a0800d5568aff08036080009508000e506f8dd00080803d8502e6948004066a140006056040002a844ddc010e0804f8100135080260815b230000dc8016100000b9e344880080965c80022b79eac0068080114500b5dc80040805bb10039fc80240800c11001d34801a08002c5736190800608c5b400cc0805d170109fc826a080078d0058288204080f5db003f50815414de280306,
  0x80022d0112dc803a05719800b4080006526e9e0800e43b17c001e3ba0e80046642b7c008008007cf003784800608007790125b080ae0cdf4c004e080015136fe98803008007b50137d8804205db5c00400800a8b002e1480364aab88011661dcbc0264080148d035ccc81600800a85002cf48068081c35b00160c8318080560b030c64801e08004a900557880280803eef003e58803c081c06d0000f080480802b130043e08026029c5c000c08feea500001c80a00800281a251e4802408357ad000054800c08005d5080085d0031ed003c08489af00003c800269b7e0004208001f30381a4808e7506c000d40807ce50023988060080e6c50001a880600801ec5002db8800404f77000420800e751129ec80545436cc0042a5fba0006c080038b0213a8804e0800b9b00189c8036075d80003008e320000808001991cf1b08052468144009e08000dfa000f081de080bd5900242480249b151c054e,
  0x80ca070002f4802608003554ce1408022080986b004f2c804e085c4b900006080240802ccf00397880961d03c400180d70ac004e080015100ea60807a15ce2c0030088c84004e081ff9900007081d20811f7d000774814a60eda8014a5cf1cc014008005510c12c480180808447011704800a01f3e0003208079f7001a3c800609e530003c5b8fb8013e080245f0036bc80fc1b79f40076251508006ca5d980005a0800827b7f0fc8102080125300277880b608014e3009f4c801e080208914b72080360821ad5000404801e02e1480022080387d00f354802a0d6ce0008603eec4002851270c053c081cdcb0001c480401d0a5400140800ceb009224800a0802ba90021f0802054137000c008001370153508048080023308002bd00a301000a082897300078c81443b4bac00960800611bf3388800e05a97c002441822c0018068884003a0817a01000870807a,
  0x8065fb00071c80660595e801b4099000002408002f5033cd8804407cff000523f702c026aa1b75800a20821b17000954815c0801231007d4c81229101a80010080ea710003a880b00c5cc800060801f1b00565480184ab9f400220801cb5003b2882cc0800aed038420801808004c70e5bd0805408012c1001208800c19e9d0000a080012501155c800e08c84000900803865000620801c0819579000348801e087c5b300003c802c01b16400104d4dec000e1a2a08006a0800167056a54800c08039ef00045c801ac1c2c800ac0809aff0076208062080062f023b0c8084080a3a50011e482a6086c56f00006880060802ab90b052484382b496c0024024f2c00340632c400060879e7900009080420806e3b0068f48006a3df40002c08008c364a30880400802e97020da880481a3ad80050085b049000028800418e310004402040800f01e8938029e,
  0x80775900fdd081240800bf500bdd88008080107b003ba8800a08045ef007e6c812e1338c800d008f2b73000018810ebdaa7c019203b9e801f20304d4004a2828300006080890b00fcec8042cefba000300801c0900f38080600800b890589c0800c21b03800180804ac302781880300a905800ba1d065c004008003df15f3cc805a08000a30501f0802a1ff35c005a533f58007ea433dc02340802f4d02208c800e08006df06dca880483e50a800540809c2f008a50803a3936b404a4085193500012c80a40804dfb0174dc801e056230000a3a3b9c002c11e484000c0801f010011bc80220805cd10003d88026058aec010e271ac0000a080e171001404818c0ed2dc001ea10e68001a08c8bf3000094800671cf78003c2cff60001808000490dfcd0800a22e0b4006e063800012008ab98300004080c408001bb0407588002,
  0x47ab64004208074150002a080d21be994001a0800b9b2ac628801c0800b23009750801e0399b400502f3624002203a9b0001a022aa400820800d2d1078f8803e11b82c002a08023ad000ef8801654339c002608016ed0012d0802e08612c70000e4805c05fbf400304c51dc0034080e3570004ec803c03887400620805afb0126f880de08016db012df4812a08005770319088024080074f04734080e4c0df380030080621d01d44880fe0800a990019548576080103d001b7080880800af358f2608024998778002682697c003408005110041c480061df088000808004fd004e6880040451800030080020b7b1ce0803c080052f0b6aa88018085a5ab000108800e18da24001e053f60005a651f0400ac08000651b68f4805a0800c5b16a3a0803c01f8d80008290788001609097e300003c80140801d2308d34c802a065ed000e2249a5c006e,
  0x8009ad167a7080040800b1b98bde880420801c09015e1c801e25291800020801bd1065be48096083dc1500011880120228c400f05d844c009a4ec300013e1bc5c400cc0611f4000608000b5022ce080020852edf00004c804e0827c5b00014080760800f67002ff480960800281008a78852e082e1230008048050047974000a0829f110004c8801a12b95c002a080493d000770806c5abe78003c909d40008416d128000a0800097026ed48060081208b00024c80aa097df9b000010820808000c5080068501c801000c08013d50c2178800c08029a7017df08020058c70001e78917c00360801025001a98801008003cb1d5848808a08795ad00002480142eef74002a0a9828004e09222b100004480d208278b9000dd88028090d680032082384f0009048016026508001a088029f000104801c91d09400564e6700073808a6d000dc08008a507a598801219718400a8,
  0x280c90003c08000d3080079d01e5190004080060d00de9080b0080016fd9a87080841f7d680102080041998854c801004127400a808013f301097480bc0802267025a6c8034a9c224004e08014a121d518810e0800175068484817a080063d00fdf8800254a9840036080229d0151188010080143b141108807808013370084a8802a0800d2b01ea5c8084080172303996c8254034b5c01ce6678c8001c193a7000180801dd7000ea0801413421800064cb724000c1460e40024080079f05d3d4806a08001011a31d881441b13b000cc0896cb30000a8813e024dec004a080128f000ce88010080690b007a58800e2a5e240058084f2230002c48156100008905049080ba0800049080006b037dad00e4081700b00144c800e0c90f8005a081abcf00038c8124251d3c036e1cf04000940801b590037c8802c08005db0038c0802e081396900012c80320800067047180801203626c00427e56680054,
  0x803bd700998080242ffd6800be10e84c001a1448a8002808107e70007f880200c0c9800066da3a4000c080018500d78c801c0802fa50152c480540802a6b0009e4834409d62e700001c80a609b6a000bc08028bb001648803008019ab005488803c0816df3001c70805aa5bc5c01f879baf4025209e1980004080023b5f53808048080002b080026911439100360800133373974804203e40000060800a6310d40c806c0807f8d0010bc8006080029300ee50803003bbb000380b6140008418099800222bdc940054080410b054084800e08013d9278c9081a438a5c8014a08002e38a426480520801669081570804e0a15ec0008080648d001e8c802212e04000060865f1100021c8090080040730399c800605ee4800540804e0b0029a0801e0db69c00bc088c01100002c800608a0ed700002081cc023b38003c08041930018f0803c1ae00800a20804dd70021848062,
  0x803209003b488010080dfb5000288800e06538c000a0801a03000a3880300800d8539ea18804e0800c7700cfcc803c0339cc017c080cde70001e482ca0800101080046300f6c9017229d39c001e0800c4115dcf8800c0800b51384b10805408150f7002208802c0802861000bb08030149510001608016b50168cc802a0804789001f50807e080098504c734801e08083a700034880b408f610002008031ff016390802e18b03400060800d810481688074081c2e50000a08016080c7fd002d54800623bd58002050502800947476c0002c0842fad000098801036e3e800d208001f70074dc801808004b10518f480206a235c01140629bc010208004e12a2ac88004267180060636530400720965d0001a08015b500433c801e08027350164208006090e6df000014802802934c004e7bf2e80074019c4001a20802ac5014e5c816acc2de80022043fa4001a0450700018,
  0x80019934c6dc804e080db31000340801069c5a000380808411001310800401c7b8003004ad48003c76e27000b00800869024f10801e0800a9701bb6c804608048a10006d8801ecec664000208a3680030080153d0958b88004030d80003208017b301cab4801e71a460005808192130004b080f2080176303dbec81f01eb01c003c0dbc0c0036080b2fd0001f88006080067900a32c80360804c610213308044d9e518034202cf0c001c339444007a115d08000a081e1af0006fc804e0800223021f7880249ec22001f40800be17ada5881920800841b1cfc480e802e35c000c0800565005f4c800e05c9b0003408001990800527013c69001408002f5012d40801e4e082c000a0824d0d0000f0802a080177b00156c8078075a2c000601ff20001a357c8c00301659ec004e0800ae52a3410800a08002dd4aeb9c8066020e5000602e7af0002c,
  0x35e4400180800bcf00e4cc8132081199b003b108002080048116cc0c803a08107c3001e788032089761300006480a201cf9000b20806ccb00092480fe08008510bdc108010080041900fa508090026eb0002c101608006008e0ad10000588148080b44300526880080800283014398801204bc34003408038d50567fc807a56fe88006c0876af50001408054080074f5a0bd8806c08060530014c080060800aed003f7c805a0800161b62a80805a0eed6c0234080266500467c803c095314001210f0b8003617d6ac002e08000437dfa00800c08089950001f88012080045d167574800c2f0844000c080184d00414c80541de19400c808461050000ec81060800a937f0530801292ab3400a40803acd003bd480a60800515015378820c071a8000880800043109350804204be3400ce0800083039170809008010030843d08184080025f02614880140800fbb00ad0080fa080059f012c6c828a01ff78004e,
  0x800bcf00abb08060080036d01bcd0802e19d91c006808b60400400bcb2c007e2f0b3800b0080114503bd0881ec028cf002dc0859bed000068801c29aba000420801343009b04802401dbec00120be110000c0801f5104efa8802c2618c00048080476f0121108058080033d0800551009c010060191ac0001808375b50003f0800c080101f00e0888030080a6c9003df880360802e7f07be4c80023869980024040060001208009a30043dc80040491f4009201f85000e20800a57033d2c808a08001c903226880121823c4006e0800083412f58801c080059f020280803c0816e2b000948800e2bf684004c0800e35001b24804802dbf400de0800cf7042cd8878608105f1000ef480864e1c30000603c0ac000c042ff4001c0741fc00380320a4003c229bac00287b08c400080f182c001e25c45000484c6480002e,
  0x68ce1c009c08042dd0038fc832a080160700186880040803d0005408000ad08005c9042319006208007e1112114800c0800f2922332480c60801cc9000dc080340963bb5000018802aacdebc00302d19a4001e08000df0b9f58800808010f327afd88064a27a10001e9a78ec006c080144d00530480d402a8b400540800a7f056f74800a08067450002e88062082041100101c80a808198d3000e9c8052080069d010620803208004bd0052ac80ca080127922e4c883c0092715700001880b0105dd8007268240c00ee080206301c428800603d29c002459f37c00a865d7d40060080096b50c0ac800e45108801b40fd260002c9ec638000c08e01fb00007080c60804f19000844800c087f53700001c807208003c71ed08880040b35e0009e0804ded003d5480045a63b40014080615b010ae4846e081041b003b68800c08054eb001b808028080074b2535f0802a080150b00bfc4801e08375e50001208038,
  0x8005cf10a7a881a408001cf01ad3080180801387002700803e7e4ebc00104df81400720800be9743e8080060800db7003ad4801e0809fb300589880262d28240016080158f25ddc0808a083495d00045c8002117808005276989c00020a6700003613dc54000c20e784005414a5540012069130013e12b72c04d211c49001a008fc1e70000508072082140f00032c806006c41c004e080c173004a5080c00800a6f0a6310806408008a50888d8801e06a8240068080159727ddec801c4563cc001a413db0002402f188001c0802a1303f7b080060800827001f5c800e101f68003c080013908002ab06ccd1001c1800007080009d2895d9003c08014b1001680806c08007b50050b88038080617900c748807c080004908000a7132fc1011a1586dc0012041d18006808044ab01b758803c385f60006008a337f00002080840800347006ba880ee080c9370088bc810a4bef080342,
  0x9c7b3000421ed14c00840804ec10174b4801a0800de50231b0804808001cd08002cf0156810004081619b0001c8800807b748001c081539b000c30804a080f51700269c800a082236f001368800608006b906732c803208010f1002008800a0800e873b723480780817edb0001a4802a037740008c08005cb0293188010100002918a578c00c0809b950013b080720a3c2c003c034674007808000f13590ac807e08031c70024188054080249b001f80801e080202900e34c822ad43cf0019208011f513002484f8080015d050aac804e01aa40003a041e44004208016eb0f109880420339b40026080011508002e701dea9001e56abfc0022081288900055880240801a050309f08018080002b080013348a381003e0dc2d4001c14e1f4003e01d7d0000402e2d8000208009eb00835480ca097dd000620827e2300088480f40804c1b011e44829a80bdd000f2ad3bf4016e08376550003d0811a080033b080059300841d00b2,
  0x80036d006584813c0652d4006c080068300894c80321c3808000a080095502657480320800059080079f0465b1003435b8a8012e08006a1954e748118080243d007e9c8006196b900024080a2890079c880ae27210c0158a26274001e05eb400046208ca4005c08003550056bc80d2080004f09843881f80802bf9000a48818a061cbc01160800d790035988034080008b1b2940802440b7c800240800161029a308080030b300012363cc40036089877d000020800408002dd363b28805c081e7610015e0803c204ab8001c16683000560804273000ee48028080552b024354810a03b0600120080025701916080700800925001e00803039ff60001808006c501c23080b408079f30014b880a20805b3d00195c8090b9c64c007a08f16a500005083c0080115900a870803002ddf0002808030df001080805a8ba454001e8bd550000c08007bb716ad88002288e5c0052,
  0x81732d000cfc808604799800c41fa0d00050231250005475cd4802f80810f0d0001f88140083ebd500051880780807bc70039288036c2c6140102454f480082216f2400480806e81004c5c80a808011fb24a3ec81520cbf30009a080085d004194801e08023ef003000804e08009a96bedc4804a030d10004c0801229071a48803208002930227a4803a020460000e21cee400420569c0007e081b0590002cc8004019a94002a21103800320800d130b98fc80580800509027ef487aa5e2900000e106aec000a08000e307a3d0803208008bd0bc0548010087bfad00003c804e080979300987080867b7e14000c310304001c080276b00068480b60242d8004c083bfdb0002d0806c080001d204ac8802c01d0e0008a080c36700071c802a08000e307f618801008235f3000228800c08001df009d8080020800f17019e8c801208011e7004268801608013f901a3048098,
  0x34da40034021da4002c080410b02cfbc8054adb86400480289c400de08339e30000b08048096dd170000208592080142f0d500c815c1e5ff400380828f4f00052c8028080008b080016f0bb6bd006213bc4000dc080022d43b1f8801e09a2b40008019b7c0012033938007e08b0acd00002c802e13fec0001e080808d000b0480320801ac907e860804801b8b000102595f0006e190904001eb9e4d8005a081156f00011c805e0d9b78008a03537c008c0d47ec005e0f1080066208045af00eaa480521ba968002c07c7c0001802c2f0001608004270cef7c807208001373ac080805419b0a8003207316c0016080028701add88036080102b033594803801d9d400f401a1cc003608a4677000048801a08cccc001e08008710033288018080976f0071a880100800277011ec8800606444c001808000f10426b4803c,
  0x80038b007920807a08028070008d482e20800779b259e8843e0800329004ef4803a83d1980002080080f527cec801e08249850001d8803a251934000c0e26740090081412f00023480180253a4003c674eec0030080007104518c8012080268305e9e08098080050b0217f0801e139a840004268ca4003604e540000c08006fb00c73880cc039f900008080007f031b80801e080d40500424c80766d021800800801db3002c688036080b569000c74801608002594d43c0804e080028103b15480123c2d00003e0800cbb02c99c80c60800727002698839a0800dcd007fd4801208000bf0bd7e0842831b590003a080064d4f9d1c80120808785009858804a01affc002e080007108001bb0430f9000c12cab0009e08000830c3fdc808a08003f5475ee0802e12b7e40018080028308004a901341d004a08003a12c78c0800a200b74002a064c68009c0816ac300186080120814cfb00054c80860b4a900006,
  0x8014450441a080760800137aec7d4800c080dcdf00264c80385e04ec000c08002090f2a448012084050d0002b08040081d9ef0009f0804e0800f31031434802609f758000c08001a319861082fa08001512f72e4810e080025f0090a08006080032b1c9b1c8066328958000408004c7004f80803c04b978001214595c0026080058f7fe338800a080006b0c01d4801801f32c00300800d1f00678c803c0800b1b002d0c802a081260d0023b8800e08059ff004e4480340801a7d00111c808c0c2344003c9b003c00ee080305900e1d883ae080252700074480120ab25800200800d2100336880660800a85001984811e079350005c0800161023b18808e0802b3d0031bc80240c972c000e08000710729c8800a08100b10030cc8056080121f002368800408001e70135f0806209a4b29000014800a080020b0441d8800c3a428000240817c750010c880681aa5080006080004307f4448040080175d03c6b4802608028030012708058,
  0x2fcac00080801f750ba1ac800c080474d00460c801003285c0018080aaab0017dc80360801727257d0080c208d8e9f00002c83d60e98b000060800293080074b00639d005a1efa50001201ba5c00240801537009cb48050080862f000394809a12f2d00066023a3c01c41310a4006612167000180800065045c80801809b17d500001080a80800373a8f200807608104f9000624803c0800db700125480ce01d300009a081b7d900168c811c08007e145cb0c80de51def8006c0b2f00000613af14000608005db00a31880063ab9d40018080bfdd000134801e280df0009404402802c408002d719d340805a0df41c004e0803437013ad0800cc98628001e194c7c007a05ae78004c08007c90041d080060804e5f000324802c081d1430005cc8072080107b17af38800a0811aef000114806e0800bfb001fa8803c0801c99093b608382080026502943c81f4080051b01e064802a,
  0x80735b00b96480a40804eaf001b7c809c0c835c013832f5c40184080153d001c5c80860856e801c80800b570318f8805e080071f045504801e0e5fe0007201aed4001e100002f40638080420800e3b04c26c8062019e5800120801ef7029554813808035510095a481ea1151d0000c08046810040088018072648006608072670194c48002080ba79003578805a5ac53c002806d37400242c610c00540801ddb040674803808003710631348040083163300026480e4080397d00c0e481ac0b503c0018032af402881062c4005a0804855012ac0804008007450042c0806808000d3130c7080040806fe3003738806632b9bc001e1442a000063e1354008a1a5d40000e08050b7009cdc80700b298c00320801aa70026e08004080006d0262f880c008045ef000bb88008021cb8001e10d62c006a063228027605d3fc0038085b94900008c807c,
  0x800463009fa880480493c8000808c36b90000988078202748000c080fca70041e08064603348017614215402140a28dc0096080b6830057a882700808e9100148881080800d1f0f256880f01c01e800b008010930021088090080013308001990317790028080cb71000828805cb85b000058333bd000b602092c0034a0ad3c0024299574000ea6cd980006094cc9500002c80540800425111ddc801e081595b0011c8800c04cb500094049e48003008015110e62f8802c08124090000d0810e08d36400600800853002b3480f0565acc021408059db0010ec82d60815ed10007e080f008000e30da7c08020082329f000280801608033f1052e9c800201b05000721eba3400242d0344006a0844c150000f08192080009d0611c4812e52bd1000e40e7118001e080191b002d7c8052b6fbc8003c52d6d00006080010d023dfc801ec34998001e,
  0x3e02800183841c8002a08025730019bc803008002e7012fb480420800167080019900f571002a49c88400480802923000c0c8390096ec7900000c806e080150b00f2908058080015d01d16080440800cc70458f8800a08000b304430480180d2d2c006c02163c00260333b00078080052901e2808034080002b08006a305ebd9003840ff48000a74e59c000e0d0618001608174010017648018080206501839c804a080059555862880069f953c000c1efb5400b20800133080056500cc01004801e4b000360802d710012e48038295aa40054080121f3d5ee486f40802659005184800611c8f8001e0915b4005408b9e1300006c803c2d0cb4003226aec8006c5fc4a0001c0b16480048052db800125d22bc00da08003cb023540804c0367080042082038100012c8002697ca000c6080031d03cc44801c162ec4000c080014b0800161050605006e905d080070,
  0x8000b348a7d4801803364c001808020fb09863c802408087c500280c815004c2f4008208000e917eb00802c063fe8021433b58002ba08010a5345244819003e8bc002c522c740060080ecd70003ec80460381d800729ed29400740800d4f57d814800402837400e668f75801e69a51fc000a165948000e0800b5767ae4c800608022870015a08036045eec00b2080068500825080148beef8001c2113b00006080edd700546c8006080031d01cbd8800c0acec000f0020220004811ded0003608003d1721e6c8038082c563000184800a024d20004e08028bb002d6c806e082dad30000f88096450ae400b40283dc040208015b5020b30801e080002b080089b073085006408100610000e4803e0ce8100072080274d0045048006080040901d5608052082bcb500009c809608003a100db3080600800dd54eb550800c32fd4800120808b9100c09c801e,
  0x16c1340294087f65b00009c82400326f4019e0800a610021f080bc080fccd004c7881600800b110093d880d80801a21005d4880f008009ef078ca88012461ba4001808007792da38c800601b618003e08313130007e480121613f8001808009250a3b08802a18ee5400546c5a14002a089a6450000c8807808026ef0149d880187e180800960516a40004323a5400020802a6d070030802a39c63400300803df30008d4801e4bde80001c080269f0026288014080b32d000560800608256310000f4800414f7cc003601cc2000322db69c024aa24ea8049e080008301da9c800e1316b0001208012df012884803c0801e6d00271c807e0dd48800cc0f3920001c0801e3d00778880720800d81001404806e080010d00dfd881e06352580088b184d800080802a9d000c98800a09f735d00000c800c77b1f4002a0800119080016f02e399003c08002ef1968308002,
  0x2e9d4000e080341903ae28805e0255540012080004f088c9880300805ddd0010f88006c4374c003c08054490043a48032be88f002860803aa9037b548002080007108002a1163401006c080096b002eb8801603de2400240801297110c9483ea080009505ad2081fe080356500945c80080476cc006a8d960000440235b80064080013d9c26d08066080154301722c804eaa0aa800020296b400040800a8b02c184807e01bb40005008002e303472080301cfc400012080058f6a9334804e082cf7d000080807c1764d800120800b571b6534807a0800bc39728f080ac080440901b978808601f18c008808003d10092dc802606a8d0000a08060cd0008f48080073ab4000c0800ceb057f3480a2080267b0025408054080010d0149688006055f7c001808002651040ec8006cc78d0004e08112eb0004dc8030a67e6c0096082427b000118800c0811f630018d080160800727027e048078,
  0x349f0401fc080113900bea48368080013d03dd74804002e62c003c080022d222e04800808d184010e080003b161e9080480800655831860822008cee0000208002590086248090037bec001c14b5240012080017b026520805008000f1028f00801602a984003c08000e501473c8050dbd34c003a08002f92fe9c8804e080008b0845ac80ae080144d011370801209b76c00200801d1b0038d4808209277800060cfb640086994ed000d80816a89000fe080c008001f30ad2a08054188fc800e408001c9021df081f2082b8dd0002bc84ce08033a3000d708030080227f000e508028319500001e080300103228c803803304c0022080153d031410805607403c0010505f1400300800c610575dc800eadac380024080281b0122808052082a6cd000294804825ed8c00122505a8008405be6000260242d400180808a5b000b6c801c0802597079e54800c,
  0x806c59000700806623fd1c0006188d28001c081385f001410800601b18c003204a780000a14e32c000e03fc70001606741c00300bb2e403182b9fbc00ea08019a901d1c0835c7dd028002408006b91f07c080340805da3003d38801a91c7cc0024086d35700002c800608087cb0005f08018080036d0079a080540800f5b002b8880060806c730015ac801c080045574d57c8008802d0c004608156d700034880660800805002b8c80080800fe90010cc80d6083c5db000210802c080563f000ec882c20804c01003ef482cc01e80c001c083119300048c80020801a9300302080180800b9900553080100c945000c89db70000460ceacc000cb4e73c007a080260500d61880184313d8000c080838f007760800c0832f5900056880c408006ad1a2380800e07c1d400b208004b102940080304304a00174080009506d9988002080051525c3548048083501d00007c8024,
  0x362b8000a809490cf000030820a083a18700012c801e09fba0000e080006b2505348030423d3400520802ddf006b40806216422400282284bc009c0cbd6c00d4081c9d90000dc803416c3d4019a02b87000a0080b7ef0014d080020af114002808006ad0028d48014256c6c00f60800425007eb8804e98bc84000a90b9e801f40c90d001720a4454011c0800a8108bf0c80160845d2d0000a8803808000250b46688012080025f02cd34802a08006bb00e9c081180801edd008bb0802a14712c00260c84b0008e5f8704008c08032b700b22480240402bc007813bd240142080006b05a000803208003010a265c80640800337004d1c800c080134f0032c4805a0dc4e802b40d5760004c0800b2d007878806cc8f2b000f008015830432f08360084c4cf0001b08014080033b014be8801208031030784c4801208b128700002080722564a4001e,
  0x1622b0000a0801b2300cedc801e5205600072080016f0369b4800235b8f800181402e8005808000c101744880323bddfc020806a5fc0012080008308001bb0cc9c1005a09bdfc004e1b04b000a403f2d8031c08003a93b1c90801408179fb0013b883c60470e4000608038c50007d08004080802300af38801a08044290459d4808e080059f00b5c88062656224003402d39c00624e69e8005a37d854000a082287f0001e0800208016d9024c1c8058af54740018080955d005b8c805a0800805882f7880120ace3c000608026ad00235880b0976dd800540800ae5089290802a06b594002202ebd800aa19c4b4001006d2cc0032080006d08000ef0438a100300820e5500008081080319d0003408000c7b88588803821eb480046080133700d6ec80261cc6c0011e03d92c031439df4c00124b2ff800ae182dd4002e,
  0x80011903c944802e0800e3b219eb880020808ee7005c54801c0cab0c01940802507028bc4818a08022090e06d0803c6bdc48000c4ab14000440b28c7f0000088070081dbbd00007884da080a4230076ec803e11f228000a5bb99c010ea88058000e285d24000608257230003d0805808162df0002a0805008000970344008094c56778000c080018576e840804408027730014c880125a68a400222130f0009208048e50028e48034027894003208150350006e080a802e3f0005204bdd4003e08005ab0f67d0800608003470210c4801e08034c9016e08802a0a319c047e0800af10fc55881100e700802dc0800dd319e40080040800779009318805c08000b5102ac0807008000d30ab1e0800c080015d0c1ba8801e0803cb5022104809e02c6b000060a5a4c0082080044901e840800c2b08180032080b99300599c800a0800059221cd0803610bcfc0080080c92f001064802a,
  0x81240700054083360800209012534802007b1f40064098e44004408003ad06eb548072bd30a0009011a04000223e289c00bc1aebf4003014e24c00840800d8d32a94c80b408006fb01d90c8058081ee1d0003548038081779d0000a481962df7f8005c09cb347000010807009e0d0011602c1340142408d20016e057a4400140800ffb008d2c802a08003b9006998801c487650001e51bdb4002048390400c408005032ee1448308080035900c124809001a71c001808070cf0004fc806c080d0ff0007e48004077064001a080f74300057880ee56466c027c1ed7c40042080032bd81440802abbfe9c00441000013453404804801eebc00423adfb000540800107010358802808002ef00649880380b0ce99000008801e07503400ca0250f8008c0816b83001400801ed1ab14000acb8950005c08298ff0001a8802a,
  0x80042d17dbe8810a08000a301b5e48084208bac002a41d8d8002e396c3c00304a8074003e02f260001c03d968001e36f6240006087db0f000060800e17ff6c03667ebe8805a6a0bd0c0028080058f680874800e080128f03ab4080040800161355878804e15d8e4000c051f240012b7fde000480bd4b0003e0801e8f017f2c800408009ad00d1ac805427215400200557cc001c0801c45042ce480560802ab90043008004071b680042080443f000d44802a08000530b5c2080322c8684003608032090006b08036080095f5fe414809c08004cf09b68c803a080481300f37880420800c310b3094803e08dce8001603b82c000608000590ffc00801eae31bc009c3844d40042080673f0222188012c5f75400680804efb01e2cc80e208005a7058ad0800c081dec10000788072080052f4e43a4805a08a177d000060815c0820665000d388114,
  0x8025310162ec815408fc5c300003c822a01e598011eb7ecc4000e1cb4d0006c0958e80064081c43b00123080422ac4ec005610a2a0030c0b5dd69000008800404a28000e0039dc0004208006fd49b62c806a1d218800180800a21001848801e07c1940018581fac001ec2b770000c0803b890179b8804e080518f0085a48026b87bd000c0721f70001e3c0cc40042081090d0007f080ac080008305935880c80800595002af880be0800a6f1688ac801e080048b7b39f080a86ff660007a0805ddd0004c480720858f19000158803a97ce24000692bfc800840805a1100c300801e23580c008001de1c03420800277005ec0803a0577ec0012080098500dc3880720800097025ee4802608005ab006a1881de0876a0b000024817c03946c000c3d1e04002a08000a7080015108a9b9002a08008c3012b8c80040800abd00b4e4806009704e3000024805a,
  0x2ee800000408001af2793788066080457f00171c805005fcfc02621f5a9801da08004b100cdec80b60f264800402e7e38004a08006f701285c80220e2cb00278080c011007a60811e080003d19689c80200801d7d0838b480520801ab100a5c0803208053e90034b4801c02ff3400242017ec00e6828850004c04d56800920801ebb016e0480160ca848005a01d4b4005604d39802f804a7a8002c798d00002a21f0c4001c4b7be4001e0800d1f10d59880d475fe30001e08633eb00002c809a2d95a00054080017b080044f035dd9019217991c008a085dbb30000c080f00808be10007e0810a08023d500683c805ed54b90003801f820001069b70000ae09813b500000c800603eb380018094290300001880385e812800060521fc0052080388f0009788020080063d01ba88807e027d1c008402aaf40120,
  0xc30c7800a80800d7901d17880e05ba70805a4080166d00f8d0800c0800dfd01d26881220829baf0000dc8034080017f3c51b480081c65ec001c0800fd10446ac802408004cd046f5c801a08018d908211881122721b40012080160f04e420803e094c2400280a5f53100000c802409d13400a22b6e7800b604777c007c08236410001ec803208018851e860080f0080204d0068208022080033501af1c800801b1ac000c1a3e64005a02cf0000280805999000510841a0806737000eac81e80800371008084800c08000e308000e904b9650006086978006a11b6a400309bca3c006c081e5590004ec803014e7ac005a08012731f77a8823608082b500020c804608029210037b08014392ae8003c08023f900077080060800565002ecc8012145a200040121b60000c0805897011f28815c080009d080036d041df1006e567e240012085b1c9000050802a089534003a080010f11aeb88044,
  0x173db4001208001b1120bd0805a0800e1d001ecc801a9ceb2800460800ab53d277480540803e0f0009fc801408011830446a4802404966c002e08e338000e080127905ecb4807201a36800100dcf68000cd59990000c06a308009208003f100980c80600f558400186f175c01da080016f00c4d0806a186f240050084abe5000074821c08ef6401aa08c2f0001c085ec43000108802463a77000a207ce0c000e5a11b0000a846aec0060080307d0041dc803208013d50115a88052097db4500000c801a240e20005e081d12b000174807e080055db4e7a880b4080018501d58080480807183007530803203b9840028080146b00c774800c08107db0005c4803208042d30115c0801608003e51ca5bc809c366e4c0068029dd4002e9b181000328a73fc004e082853d000250801611dce4003208033250006e08016081762f0019448096,
  0x84bab100042c80aa080035503e42880dc08011d1003450822e02fae40026bc40b800106d8618002c4d8ab000040800a57066618803805fa3800422b5c9400966abd5800b208116ab000324801408002bd00901c80ca1922b801b2089c8c02bc2e8b94001a715858002813c458003c08001f70e52f080260803ee7000a9c806c08003c700431c805eb791500114080049d640578811c1752d001200a5e50005a0804fbb0111148030019d0c009021d864006008000431277bc80a006b634000e0800d21060bc0800a084b75b0002dc8060080019108002950335f5000c0819c2d000114805a0801c2b0074a080020802f27040aa4800a1467780026080b45b0036d4807610c110007808005fb007da08066081f6cd000abc83c20a7c9001c87288000012075ebc004688c3b000200800b2d002530803c0ee04802d4081090001e,
  0x81626b00079c81f20808e1f0100588148bcd1f802d20202e400e801d82c0164497a640018325d8c006c0804633000f9480d008089c3000b04801e08002e300e538800208b93b300001c804608000b508002511718290002080d0bd0064c4801c08057c500d0a4807a0b10b8000408006171a1e10808628b164006a083df0014c0246f800223446f402e208016d90059d08044080143b066e188036080012505785c8030080017b080032b016d45000c080085d0069bc8012080226300838080c008049970160008418080020902fa90800687f54c004208947210000c0801a080e80f0003d4801e080016701595080d60808a790002348054cf0264000e0801edd01dc2080840a426d1000008801c08005cf019b60803008008530030c080ea08003291b2d3c800687456000320800cc7345c74800c71920c003a27cf9000b608003a9003c44802a0800c6d564110801208007090122548030080024b00ca1c803c18752c00ac,
  0x1ec1800081a075800060cd8ecb000004800a08cc28000e3cd1cc00e80800511425fac813a081b5290006f8824a08004551010648030081473100041480420824ab500066080540905719000018801e453b640294795474000c080083f117fb480c6080d7830006f0801a1e32a4000608002230873d0801e08091db00dacc8012080024105c230801e080136700446c804808051350250648022080094f260f40800211caec00660815115000490803008020b90009b081720e3b5c01b06f6aec0042080ee19001a2880c011e06801b6069abc00a4aed12c003055fba400363de068005424f7a000040800ab533e1d8830801c6b80024b54bc0001008005296365a0803657354c005408000b389e014800e08000d313e950801c0802605015f1880480258d80066081f0c0050080017f00e3b480240a179bd000014803a17a900002025b5c000ea,
  0x800455018d808018080269b0763b0801a19a014001e1f32e0006c0807e9100024880286415f800180800a6f8d9a3882727b1f6402c808001cd068cf4805008002ef0cec0c80040bafe40036080046932d000802a0a51a40002080bfb90011388028046e18000c08002dd006e40801a0809fc10003ac80220297a800cc080025709b670802c080166f000a48804808415cf00005882da080c3130009e480a8044a24004201b3c0000603ce64004a080962f0020e0801e01f65400040801381007a34800808002dd08006a1008f5d000a099e58002026e948003c080004308000df6f9701002a028f7c01720e2998006e03778400422e4438003087c7b800280e6d78007a0800373035264816208059ff023600803602c08c006001bc64000a0802e0100b1c08170261460002e0e4b34002c0397cc0042083401b000068804608003b906894c80ba,
  0x8007eb03a8f0800208082430002e4807879e884005a08012973be8b8801808002950320988042166a0c046208000f13024d081de0fb43c000cb1b6dc000c19856400900a34ccb00000c807e08034f10027788032082f5130000a4801cb2cc2c0078080082311c7fc80420833e990000a880660800119029f7c82700801e2b0208a48008080da0f007304802a0a1e38d000008800677d404004e081cf69001820802810006d9003bd0803254870400400805e850047c4800c080474b01be6480560807d3f0002f8804e080032b0800611005bfd002e080db230025b080fe08263050000f4818c08006f10e4e9c83162a4290002608002ab01528c801c03249c002a5138880024080061f15b610801414a638004c08001eb019bf080544f9b180032081097f0025b480840885ee300015480a04149fc00680802831000b24807c08069e3000a2c805a080023b020b80822a080c69100047c820875e8440012056dd8003c,
  0x8d92400f60b2800000e0a5dc40088d5b97c00201cddec05be3171f80022080337f003d748006467f58001e080474d0049d480300800805028ecc8068084d5e7000314801e0803cc7049720801ca4d198006e08011c301219c8016c877200066080452b042ccc809c08037a900371480bc080127300e5dc80b407d1140046080035b02e8f0802409ce5800420800d8d0024cc8020080013704ae54803401c02c00081e99c400460807b1d01092080740251c8001603689400022712c80100c87d6800680828fb50000f8804c08033a30685e0801a08015670046fc8108080079f027644814229c2c80162098ccc700002480cc0807f31015b04812608000e903879081b8080051b0bc500812a5b1f1c000c0802903009cfc800c0b41d4003608002f9016e30800e080015b2dc37c806408010fd0c16a4805c0805f09005984805a08009d903cf40808a04f0b4002e,
  0x8008f50b66ec85ec0817c8f001bfc803e080183700764880128d4624001e31d51800240801ad50ca1f0802e057f6c004e0446e8002008002dd009808800413fd1000a808048a10171c0800808003d100415081240802419099828803c08009c70c3cf080960801fe70917ac803e2d1fd8002e080099b007d64803c080043f0ea894803c01b954006208010a500995880fc224840007ca5d7b8003208006fd035adc867208015f705d280804608086cf0001d48044c5a794000a31204800380e67280036045b5400066ff53000100bbbf0001e080728f000204803008000530800335055825001403577c000c363304002e080033d00c55880440800dd3037e50802208006650134f48012080016f0344b8808c08065b900023080480822a5d000080805808000c1018510806c080035f0469f8811c0809fa30034c0804208002dd0a8a4c801008070c301aa84800e08030fb056f00816c0802b55000af8801e,
  0x32267400060812157000588803202b3dc007e08005094cc498801208fabbb00002c803a0802af1061800801e082e115000294813e080172309004880ce57230c001e0800a2100a090806c080ad5f0061b8804608004d560a49480a80801dc5005fdc805a0800665032988806e27bc6c00c60804fd90048e08082080454102dd8c80143c4edc000c082694d00026c80702355e400480da4cc00140800edb06631c811e08007450b47f8812e080adf9009fd481c0080011b04cbe483482ef6bc001e080bc770023a0800c01f1e800600fd7b8005c080010f0800313051b3100940800283080067f00a00900ea081ca7b0008dc8048080016f4946f4801a2f6a7000520812c6b001344806005468400420800301018e88804a0800dff0e7a34807808016e51bc03480100a291ad00000c800808032e905432c805a086d0c1000040803c0800f4f08166880a00b0b980002080425b00179c80060801b830b759880ca02fc040080053944000c,
  0xbd47400147fefac002e080006b080017f16afd1000c083f1b70001c88098024b38004e379e9401d8080024b102fe48114080076d003d2c80260803a6700063880403f1c3800fc2a8490002c32424801120680ac0020081b6a30009bc806c09bd8c00640800ad900321c80e4085083300029480c20800a6301f528814e0ea30c004a37d52800348f4cf00038b9a320005a451604020208123410004988206b67d0400ee041a0000260801369006c4c80f608005510ed098803a0b216400c015834c003c080010f03f5f480443fec6c000a0800083080010d02514100060225b4000628fb480014085705b0000808024082a2a5000b188016080101f001a1c82aebd7b100036083743f00052c80d801e3f4002205a150017008083290064f0800408762970001388026ad608c0094080020b19b14480260eedf8020e08008db0073bc82c4,
  0x1b8d00008163ea0001008000ad4f3e008002b6e324000403498c007808002ef36d23c80060800b030de91880186588780026439ccc001004035c000c080444b008994844453b76401a4329e8c035a087b4000981b4990002e08aaaad00006c802a55afa0000867c7f0004830d7c000362d8d94009a3b8560003c95e0080056039074000a080187100fdf88026023a74000a08174a90006d8801401b560001253b5740004938fac00140882ec002e0803161015810804e02e58400681be624010e080010101052880420809635000614802a36c1d0006c080829300c62886d619b51c002c08003df0043b4802a0800883022660800608105a100035c8052058dd0003808004090707808016080da51000384802a08024dd0ace00801e05088c009e0eaf880070069228002a,
  0x52adb00006083c7610003448040080fe4b00060c8006080052f1c91b880ba080444501fd9480c61b9378018608038dd000d7484884406d4002e121080000208004eb567b74801601c590000206e0d400903b0764003408103490001a4819a080048b037ff08016081b385001cec80600813c750001d4801e09003af000018804808000c502c17880300801ae3016e48800c080078d03462080c0060a20000205fe0c0072081ebbf000838800a0803b8900318c801402ba540024081c5bf000efc806408006535f45f480a808007eb00633c805cb4b9d40042080002b080037106a22100aeaeb7d405b8080296500b42c80160805383000348800c080067f00273080d808004fd01002080067c0884003202849000060300d400940870d11000144800602f3d0001271c36400620816a59001fb882108387a8004c082380f000b7080740355e80016080102b008acc80021165b80064,
  0x1dc2780006023794000c08058a3004f9480f00e1fc403ac0800049046f44805016f1a40066080099b08b0a081540894fb50000488006a7f184000801f13c0034080010f067e6c805a08053f3000780802a09334ab000024800605f7600048225150000c08001b10243a8806208002e700a60480220a3f500006084a3a100003c806e080015b9bc0a8803608439ab00048480f008004816ac4b480d20b54d8004c0800035791d0080140801855002af880120800bdda3092484320801df50f199083767b7af4000208100490006e08016b6825400080928ae9000014801c08b80c0020080037305a604803408110410037448032b57da00048080015d039f70801c05f7d8004e171f240122071f9800fa0800a391e3ffc802c080a1a5005f848058081aa410001d480b66ba7300024750aa8007663507c00240805ddd00e49c801e08ff5800420800cc7011b5c8002,
  0xc2370011002ecd00088080a40f002b20805a296f94002c01fabc0022044a30002a264fe4005030d6e4004e080007f1972c0801008020b909e5e08090085c800020a4bdc001d408003473fa358801608020270030fc80260b66e0002404df6800b208004cf6e7fcc800c0a8a44008a088858500004880120800aa906237c804e0802659012be880aa0800c5b01a23c80160807fc9000ca880260726ac00de08007099c3b008072080013d011d4c801208023c90aca788006133bc4001620f1c0003c08011c3001068819a08031390049fc84182871b40060080db3b0006e480380800397080045500931d000a52f9e000124bef1c00420800f0b0482e8800e01dedc00100800bcb003c54801e414180000e080109300147480280800971095724805a7186e000680800f5b00913080700ab15000620a84dc013808003a100e05482740801b6b0347dc80b6,
  0x1adcc03ce0800c774d79a0800c01a228006a03b31c003ec84b0800120e4bec003a66d020001a080ab190069d4801c080e7170042b4800208003fd080045d0040d100100800dab05d750810e1b26dc000e0800b8d093d8880764d09ac0002086da35000158801e09a92400182896ac006653b0100022080457d0159fc81fe0863049000090807e0801999000d5c8018080006d0d614c816419fb7c0022080044f0395b8820408004c7028d7081ac08155290005a8800c080029500c1c0801613b42c0002080062f01d93080220800f2900a044802c0800b572d55cc804c2c30dc00361dedd000aa0822df90003a480100c7ee4000e13f8a00096080f0770021c4803018fd6c0036080396b000ab880468b97c4004a0800c2f04d998800664be6c007e8b4d40009001aa20006408008ad00bd4881520806ee90171d481a408047dd007ed4835214ab58003c,
  0x800cbb253104801490abdc00120b0b9000340fe718000e080205f0012a480060802f7500370080280c9630008a08063b30058bc80540805c29011e8c80d20417900030080007f080037702de11033c08003f515df6884f2bb4ae40038080033b26131c801e557f0800180acec800180802af109b8d8803c0817fd10003b0800a0804e53003c6c801408029f3001afc802e47ce68004e08533bf00009c80080800acf07259c801e0800a4900b770806c01d66800fc08259610001408034035298003036c978004408000e50126d08066080268304504c80be0803e0f022a8880eac6e93400180a9a7e500000c8050344e9c002a04f5b0002a0cd74ab000004801e0807d5900fca080280849de70002108002080abdd00064c8018489a6c00b408076df0002fc808405f79400360801b6b1d9e40806a0317f400325a723802140800e3b44442080f0a8ff000170036ce000b2,
  0x8017f3003abc802a07ac28000e08004c15a9f34801e2091b0000a0806faf00027c801eadd060001a83a8a4002201ed68000c0973b000720311940168699d2c04500b0d3c025a18d148007c044b50004a32c32c00820800d0305c748802a08038e102970c802c0800b930014bc8036027ee0000c050f78003a01af1c000c08006df00378c81400b8894000a087618000e08263ad0004fc801003942c0020559fcc0024095a94001819d374002a09395eb000020805e080065b007464802c76ab34005208004450049c8832a08000a70800161029db50068030004000c08007cf001c84804e09b6e770000108022080014b0110c48026080002b08000fb2e7c0103e8111570024208647870000948006179920001c080289706f91880660827883000b4c8008087cd41000134802e08009eb003630800206b51c0018b8b38c0010,
  0x8006d900995c800a01aa180072019944005001d714001c2b2a44003e04f940005e1bb934001a08020ab0559d080721cf514006a80179800260885e2f0000bc8006020840006408152c9000738803e0cd8ac000a080028343c038802c0e8bd0003a083a9010002dc804408001bb1e2cec819206c4f0001e3704b4004e0800397039d2880406f1608002c07d540027c0821745000aa882d00e0e780006346e94005e08050710004e080180806443004cb080023c56a400940972ccf000024813202fe20006c19fea8006c08008e10b0a90804e0800e8f00c414803e993338004e0800e871301248004901434002a0802c6905f52080c80804285000790800a080177b0737048006084abf70000f0802a08121d9000264808a2d65b80078027c18002a2eb30c0080080025f0310c4818608001b10183588040080013dd9abc8804e,
  0x80201b050c3480aa0800ddb00fd40800c08017f3000de880120807dbd00fc2c800c080021d009b14800a426eb8001423bdb002b2080004708003350d0c650138080096b0067cc81380850d8500037480220802ccb001b18802a2f05bc00a80424bc004208015d700fa808006d5f084003608025810013f8800e08028db00239c8004080001f08c16c808a0801d39001590804eb5a37c003e080198112c48881d401a890038e5eab2c000c3d68b4001e0800a61032be08026075304000408000ef05595c800808002330387d4808447f9cc0042205f9000102775f0004e01f3d4007e08011fb0efb98802a0800097022074800e080092f00c8688010097338000208a86d700001c802e0834d6500004880e62fcce4009a5e096801f2080061f03c6cc808435553c00200822a0900032c801217a84800f00800a570bf378801c080003d080015b064321059a089574d0000cc802c2588ec0084,
  0x69fc803fa0801271135ad48050080004f08002a5167d4d00480800fa320f15c8058b9cc34001e087250f0001c8805c04ac9000120804adb006e9c80be080141b028530805c0206980076084e3c100009c803840c484001c06aecc000c05fa6c0080080099b01ba3c8076080402b006cc080de0800139012bf4803866248c003c0801307017dc480426c0208001e04fcc400a608032630267f08018088472100006082241930880058080030100d818801e7f155c00260801d9f06fb608004432618004408000711306f082140800e2f003b5885480805d790133e8802211a1ec0018081e9df00024c800c080033b26ac248044637db4000a62841000080807a5f001ea08018209710004608001f3008064803008007f7001c2c801a44a5f0006406cc48003857c75800cc08008e9097ac0828008008dd447fc080140a1cd80052b0c7b400140804e8500904c801c,
  0x69bc0068a04967c001e080033701cdf0800a08043c70007a4803258f1a8000a080060d0c456c807e397ea80024080f773003720813a0435ec006a0803457000b2881d008d527b00005880160800ffb1668548018db6e1c004e08004fd002f4080449aecc80022235d7c00180aeaa4002c08024cd0046ac80520801fff01b7088006acbb4c003608007cf01605080086cddc0000608668e90000ac8114080017b1d524c80040801343000f8484b6080035900cb28805a4b32f400b019bc5c0040080003b08d714818c25407c001803e9c400260802287000c5080420807c49001c4c800c1892140052080856f00ff30804411be58000c0808cf30010f0804808001eb010d80802e081dc210012848044080093501fe9481ba019b18006608005e7c7323c809809eb3400d2105898001c0824ec5000090803e5e83ac00065f4d5800fc04fa90006c,
  0x133c9c00f0427ad40058080007f08000ef1bfa7500900801d7d00408c804e29c43000aa0315c400303b7a9c0028060a5c005445840c0024109fa4001e0463e000206b6de0003a095dbe3000024802a0800737231d3880020800f4700f2ec8010080336b010e9c800e08012af00869880281bd638003008008536a8fd8801805cb6800ea080044f00879c809208002b303ff80831c0800281ca4ce883568e50a400be1d136000240e0538002c9ba9800006080049d0995fc8052080008305c5b08008080b8c7009ec08064080425300205880122f0b8c0018067e3c004208012473bb0e080f011cac0005c093fe2b00002880040802d4901398080420800d4f0119048104181474000c2bc88c004813bd6400cc0798940022387b700026080493d004c5480280800047080007f032c1d000e9496a800b8329988004a0802b8d0007dc80ba,
  0x807b5f001a28801408017630cbab0809008000970c99b080040809e3b000228800c1d1ed00008a1c44000a8493270002208410ef0003e480320b127801ae08007f701676480060800823054f60802018206000244a9f680048b4abb8006649eb3c0010056b8c01aa071ce8014a031c1403000807e610034a4814c03a60c00be08094e700042080322037dc003a020598004216bf9c008c6979b4004c4ead34014408003f10041c4804a080020b029b78801e08001fd16b314808a08021c703f638800a30c21c000c0800a310059dc801a08001e704088880362928dc00060822f25000430800c0c2f38001c078cc000180800449426390809c0da83800cc080f2570050408038abff70003c0801345001ca881b4080010d1004108392ce1d2402820800dcd097b58801e08003ad56962c803008051d30025fc801003990c0038,
  0x925a8b000030801a080012500c3c4801e61142000b809553d7000030807eb2c22400420800a9f3abc90800c1a7a680048767fe8001e0808af10013a480380804c9303280c80ca025ea8004e28413c0134759104034e6b868802225662c400900803d9100bd1c807208010851aba60807e08001b7014ca4805e080064996d5788056606d9c00461b3d50001a0800d2d00d69c805208003fb81694880e408002dd01d1f080200800ed10e86d0803008038c90022108078080152901c34080160868e7300006c80080fe3e400340803e33048444801e07a460000601b00c0014080570100172c805e080018d1876b0800206006400e20806c97000258804408005e70348e0802208016d300fe6480bc0801ead00242c81f60802e370013c88404080296f00415080460854cb500003c8054089f640056080d2bf001e50802208006df006654803865b2c4002a0a8cb8008208017f500174c8066,
  0x1b3f24001e0804337015c9080740ab6667000008802a0d3b94000a08001eb008700804a2a0d0c001c0a25f40066324af8002c0802db30902b0802e088120f0000848158080804b0175f480480801c7300aab48036080d2fd002108814801a05800a80800b2902f058808c080012500d0708580080373f0052b0801808000a30800419026a6100a80800f950653108008031e800036392c6c000ca4a97400821639f80038080037305fc08801c0800d012f8b30805a0ebc5c005603c0d0007c1a5bd8000e31742c001c081d1cb0008ac803208008a509754080303ceda000220784bc0012082b48300043880360838021000144802c7e5d8c00ca041fa000e00802e79036f20804e1965d400245d3a9c00ac08000a7920004802a087449d00003082c626c68c02f80800c73479f1c80ce764a3800060809a7f0001fc801c0a6017100000c808c0800685044b3480a6,
  0x176850000c0803dab026b68802c0800d0f002d40804c1a683800180809751006558802a03fc3c00962b3ab800803038f8005a081132700097c819c092dac300003c830e080a5a90005b080c008c570002e08001df579cfc801204eb700024080e3e1000798802c0527f00004145698001e102bac001a2d7d68003434bb1001f4080010f00f66880a2a127e40136081a0990004f8812c08008f5020b8080620802a0100187480120803749003428802405801000100802773016350800e0804d2900209c8006080143302c998804008059b10087a880d8082521300007880080805cd10008d880100817b7f0000a880185b6458001e0a7b8d300000c81dc722df4019e080637d000308851a080153d009ce48012025fb00014080775f00603880a005dc180014078c200016080172301d274805406926400025c9248012a080026503105c802408001c900dfa48030,
  0x8006f12674d4807801ed2c000e083b1d10000708052080028d02f0948012080130710cfc8800c08000fb01c4d080020861b9500004483043a671c0036080577700541880980803b7b001b58801e0800c9503541c807008004c701041c8174080059503039c81e6020f58000e080033d0aa11c806c71a97400341db464006808010692af7048040ab18e40008080230900cc4c805802ec1401440873dc90001bc807809f834000c0804fa502e014804402dd040016080051500a3088014080187d0140c0807c0801981004788800c2fe5900032080149f128f54804e0803c0100aa30806024e110009c7bc4d8023a98998c01c20c1fc00414080b4dd0012b8800409da10004209333f3000024800e020d10000a097adc0032082345f00009880040800a5700abf0808c08026c300a918804608006fd00e94c801208032990833888002076e64005240b60000860769640022,
  0x18993c003203a07800100800347018588803008065f30046f880020814ca700097481180809e8100030c821c2a7bb403e60804e1d01ec20809697774c00e2b3ecb001340804a450020c8802e1d2794007885b5ac001e080024b0f1ec0801a607004001c08573ef000054803e0f6808005e0828f1f000abc80ba267d3800500808a77008288806a038bbc000208013df007750802a080dd57000a848012081205f0003f8802801ac88016a550a8401c80667c402380800b2939ecf4804a080023b23288080480803f3d008e90802e08ddec0080080207d0093f48024080040f00734c80280807303004644806c180000d640b24807a09aa90000a1da56400540b1d7400360df7b8001a0c72067000004806401fb54008c102a94012c9a7fd400540801f0f00074c823a0827e090000808052080181d008d9c8006081012d0000f080665783640084,
  0x805a7700c730801c3fcd98000812f35800240eb7c0001c5772a8007e18edb4002014233c005208015d70576d8801a0329b4001008009230027fc8024080457700380480c614bc8000660302dc00f2080048b027250820a08058d5007dd486b40cf0bc0022084deb7000090800e024d54001008007c34d634c8008080065335d67c801608004cf215bc880360a374c00660800071196c20802a080601100a05c806008001c900bea48048080224f01db8c802c08013ff134fbc800a02b3b000300800edb0063f080140802d490016d88030066008000a08009ad26e83c80020973c17000010802806e4000048031e30001808532610000c0801e080259f016b3c800c0c27cc00aa8d8f38000c080e2f3000e8080be080535d004854805a080101f08ca308048080d3750063c0807e01c32c003008000e9048f0c800c053d54002c080cfd100013c8022080685700051080ba,
  0x800223046a00805808d1b0024e08041ef00136c80060801cb50022488028080067901b1f880080d85f8004e08013f91d3e048018083a4890002148030738b14002406156400521d1e10000202ec3c000a0801e71000798802a376074009e0800a810168b8801e0af04c00520488e8008caece90002208004cfaac16c81aa2cd8b8004e0f642c015c02ca24036008fd77b0000548014080370300dfb4821008009eb127754800c0800955031a2c8042080008377d800803401d058006c08000e50837c0802008036f700298080121948e400ae080103f15a3008078414eb00012c6fe2c00640800685013f2c800808003f59b6fcc805e08c02ed0000188096082e20b0000cc800e08001376041b0800c2f2c18000a0a7c4c005008018d90121c4803c03b5c4000a080002b087438800c0e4f6000144ee998019208b94350000a4805a143fe000a8,
  0x32a6680052645c0c007e553b180002083421300008c802808077cf001644805a082ad9f0001e080185d6b1000a80c3660005687ad2c007c0324e400c60803923000a5080c60881a4f0000848176209678000a080283d003b7c801413d14c000c83bfdc00640837e610001bc801e0ab7e000f008018850159c08014082dfc70003f880784b0098007c147f90004209b4e400743dffcc001e119c9800400b0bc800a8157c0800800828f63000de8801eb01d3c00220814033000408803008011c3001008807a0262fc006412027c001408010f102c494814a1ed3a000b80804b31000510802c080134f079ef8803a3315e4000e0803367004418807e037e4c02380800ec3297e64803608005ab07fef080740b24397000008859808016ed0055c8800c500100004e034c740020058b34000a080e1970002708008,
  0x8022e50017c0800408002cf3c15d8802602abe401741565ec005e0eaa68001408023bf031360803c39c92800340800059080006b05ba41000e080095f00aad485aa1757d00050027ef00006080393d003b74801c0800065710694803c281334005a081a0050000c0805633ef84015c087ed9900005c8030080008b04a20481ae080000dbae0a0c1880825d030004d0800a08069290036e4800808026f501124c801608002e308002f902304100380801edd00187080220800e95007eb48030080028703096c80320807f39000c58801c080014b08002bd00d9b100320800851008dbc8016080017f00b400805a064104001408223af00058c806c04dccc001e09dc01700001080101140f00006c33264005403e19c00e0c2ac14056408007610051dc80402f8f44010e05c268003230289c002a0815bab00026080240c960800540801b7f09c5b080b8080657d00390080060800c910047c480240800097080017b453c9d0032,
  0x802fdd03012c802a0802803038550802405f20801c426b7800046082984f0001ec801e0802c0f001d2880f208094a500173c8036080ff4d0021088162081199900106480d80a466c00c008027190c80b4810e08228070000c880d6080078b0065648054a7ce74002c038624000a9de768006ebad45402a467118400560800c113b0908802e08008e903339c80365b350000802ce400002e0547bc002007cdbc002202e7a001dc080051102c3f88022080230913a8ec800e08006df00aef8809c08002f9080040f0076910018080038f01ef208040080028101dca0815001cc80039c080c8cf004ed880380805b670009b88006080fc610000f48046080095912924080c8083c4bb000310805493fd18007c446eb00056080df13001f64805e081d8430001388026c5597c003018d2bc00100800151080022d00e7fd001a4168d80022a74abc002c081ab33000dcc80160547e00050,
  0x6f8d24009e08016bd002798815c984130000459311800080ee4c800a0080097700de48802a020f7c000806d72400ac08125e70006e4803c03ce940006105888000e1e83b40076832290003804c0c0007008005c9128d6080180759f00054080861700751881103f1d080192080083f001f9c811a0cf2900414080079f0039e8804608040610208d4805a08a7ad10000188032080099b2cb84c80100c228c00860802f83015ad88004081125d00255080780d18e0002408002c50166c8800c080055d1a52c0801811b590006208184e70001b480060927aab000040807c08004b104dad88084080026b007ec0801a080035b105b6c8022033c1800ae0802add045bc4801a06c7e80004080b5670003f0802c080078b00569880be08025e1000a4480bc2b8914010e1fe1b801844d67c00174039828005007c17800160847f6900005480b4,
  0x80020b029f20805801ce900042333a2c001a050a38001c0d1a0000b0080013701d12080906bcf8001ba16c05c02c60e7380022c08004c140e9a880c00811ce90007688030561be8011c0800ae507d6b0808208038d70033fc80e005f42c000403ba6c001224c2a000141147480040080083346f6f880380805227000e388004080009d09360080320da884003a83f5c8002602e5a4010203f418001e153cac005e08000b31f7d60802a55284c00180801ec50bd534804a19ca18013209200c021c0800fad0020a4862e0d42b0000c56d4f8000c02b56000384f3030000408056330002b88012080cb7100507c80080800bcf07635480520800a392693708042080d7bd00015c8036024d200020080034701dea080060800757c050bc80049c731400500800a610064fc800ada7ee80056081506500017c80f4,
  0x80164f007558800408042190008d080080800b3f0014808016085961700020480360266b8002031c97800ea346f9c004c080074b005154803c08165c70005dc803601bdf8000608003b9051414807226cf8801da1e8fdc000e7b4348006401f2f00048080002b441b4080540812e2f003fa8806e44574400067ffbd0000a0800101019b24807e08002831c8ea0802008000b57b5fe0800608032f90007248048099ea91000014803a080026b14223081d009cfbf700001080b26cdfa4045e065e100138080015b080032903e1210070029ac0001e0803983027234802606a0b8005208001bb67ec3c8006042fd8000e080040f056d44801c15abe4008608b8a1b000088801c08003010085b080120800a97012f84801e0801ca30078f0807803426000a408661810001788060080061f008a98803408049d30003f0802008018d900e2f0804602e8cc0108020de4000c080048b015d74800e,
  0x800955030edc80366dd9a000a40801f0d0009b88088055878002a02f6ac00ae4524480006080017f0be80c805014ccec00346401ac001e0a05d80048086fb800a401b0500018080f0bb00020080f60804c0d00923c807eb42e4801fe52fed401c8a872bc00ac0800cc7003654801e0af9f8000c08006c5027120801e03659400120f0480003c0807f3100088880440801ea1000c80802808012fd0f1ef0801e08002f90113dc80300800dd505315480c2080a70f005f9080e40800755003188824c4b1f100192080a5fb0036ec8064c9bbd400181800007566dfc8018080319100471c800604be280042081f4ef00012c8020080876b0001ac8012b25070011808001150756c0800808009e30c8ad0804c0800fef000eb880180802ee70719b8800c08006d30a2030802009b2adf000010803a08180730004748078080016705c2ec802a0800209014a18802038a5a80240,
  0x80071f006d4c80520807c310015c0818801c970005406bc18008808000a308000ef07a989001a166ad40040080c9410017648086c6a8880022080329f056ea480500800b51001f6c807e0283a80028080161301327881400800d8d00249880fa4a837403e49ea7d40006080c49d000b40806208004cf0aa704805e3095400020080004706fa0080360800fd914edd4800c0b0f2c00f0080064d03ea94801e080009d080035b08246100700821b5700018080c689fea401fe2ec27800320800a1f0053d4801202a9b0004808002b300b4a08022080038f310794808c084266d0001fc8018080040708007130038fd002a080002908001af11c60100841d50280024021010000c080026903c6b8804e02bbf4004c0801e7100159c8044080030518c32c804608006850076b080b071a17001860544cc0318080325d00cfbc8040080011500e004800608001391811b88020317c78002a5df8ec0022080614b0012f08042,
  0x800ab5232e60803608008cb0128c480603777b4002c08069f70079e481f00805b0f0033fc811a1107d8003c0802d9d04047080f82b56a00090080193300994082ce07ed7400e035aa7c005408003a9b7e62c809a1a863800060800ae71382ac80141ca4040054b77f9c0028043764003008092870061bc808a01f758008c0803dc1003cd0804808000710e95c0801c50d61800360800eed475d0480980800a9f0a4cfc801e0843cc7000070801e08019ab14782c806c08011470c715c805808020c3040efc806c0a49e9900000c805a080931f00042081800f0f60024c2171b800cc08057af00183080620801ac9002c0c806008020650071e48160081937b00012c80de08aecbb000030808c027928000c0800119c4a800807201c03c001e022d200006085ba0f000034802e080033d086bc8802c080102503a4e0809c080052700804880542f1a40009408028d9006cd8803009c4c800aa,
  0x850510000a03dd040024cb084400149a31bc000c0809b950001f4802a22d540003a08001b708005ab00bf05037208134c30002e88102054894002c0813b1f002f5480364fa6e000100800f95008b8080680c77f0001e0801c8d18e60c809a0800503014ac0801a096b5c000c08026dd009a24800a0800c2f3d66208030080004305e680802cc8f798000602914c000606c2b000061e508c00720a8d60006c08032cf064058800c082d8b700031080540220780022080151f0b0724805c09b95fb00001c805a0800e270573988054081449d0004908270085bcbd00007082b208001512dca34820404be14004004f50c0012032dc0005008005fb251de0801657009c004e0800f0d3b5c68800e0804fa900092c80226224580084080004f06ced0817c080c8ed001dd8803008004fd0d87b8800a0ab624000608029c3067068801a08000a7080044304784d0016856db8009c,
  0x8040df000450800601ff2c001e08293801560813705000ef4802a146cb800180801e490032888036abbd0c0098bee82c0024080090521212c80d00800665004b54814a0440a000200a712000180800955024e90800a1e11340012081c883000138800875d438000c0a0a113000010806a0826875000084800e08013430138a080e49ac2e800de070b2c04020800295b33d688064090930002a01971c00305d321c009c86df24006e0802429001af8807639a23c01520801091014e888028229f9800201180880156092d8d700002c80b410ddf4003a10000258680e080380c39d0001e08222730002148034581c7c001408000290fd3f4800a080058f0188d0801e080245f030e948018080d6d90001bc8042019aa0001808181f700021080424a1c6c00480800fb3011c7c806c08001c103cdd482280800377028ddc824c0be4c400b6,
  0x80092f247f98804408023f30240808018080127d008d10801608013910830c480060804d0f000438800e0809da9001d84801e080013d0b8f408082034f14001e080260b03108080307505a000060258fc000c050064002c080345700064c800a08001eb010fb0807202154c007208005d154d84880980d4308005e10ba8c00aa070e38000c0bbd50043808003d702300081ce1cd59c00281d61fc0012080013d35c370802a08021e9006d2c801e16c8600006027abc012e4259c800de57e68c011408002c5080034701a8fd00240d2a4c00280801b5904a60480540c34d4001e081fc63000108803608056e7010bfc806c0cf3b40026312ed800041a160000201d69c00046d26c2400060e2d88004867048800ec083f86f000040859a08016e501d6fc800a08012410017888020a76d080004080bc23000270803e54b1040022,
  0x4211e800440ad06000b4047cf8000c08000430800071039261003008006b97e59c0805a0f3de4001010500c0072080020bc80b08800230046c02e63f5028008a02f9f4000831bacc00ba1eede000220840d8d00020481dc0a28e4001809782c00520519f0003e74c324000a0831c00062080be8b00196480c608ece490000108040307350001e08002e708004a3009745002a080004f042c60800e080045528e88c80101e47dc008a0800dd300c0f080a80805e45025bc0806e33dd44002201d160000822b0b0005a080358d0020a4815a070578016a080060d031bdc85aa6423000032318404001e080006d09cd6080180803f410183b0801e0803a1f0004b48012080266f04af50808e08003fd37af4c80b0080033502420c802a08011ab024500803a08002f500d854803608002ab00a0208044245de8008e08006cdc0fccc80360800a490f0b708084,
  0x81546f0009b480120803c43004a88806ea5cf44001e080003b05ba908084039c08003c18a190002e1de26c00380800a9900733480121750a001420800b15297d44831202a55800c60802c0f0021cc804824a5540026227e9000220806e9500b6dc804e080337f00087080024227bc000c7d6d94001e47e4f8006c1541800030cb21e0001684c7d400ce8ad20800420801e3d03112c816c0d377c02a8080378d00059c8016033180007a08025b100b29c802808000c135dc5481168d8e7003a00808fd50009308056a52d1c00180fd06c00160d4f5800184ce94800360800191017c4c80067fa2e0003c0278880068135488011808039a70103f8802404ec60003208080470010948042080008308000a726a729001c7587c0003e0800949a1e4248028080007108000bf07dfdd01b0080504503af7480508029cc0166,
  0x1b0cc00960a0788010e066114015e08005090262c08424080238f00937880080800c7703b2488016334734001408229c10009a48036083e7ad000068801e0821d010013ac809aa30b1800245e683000a254b1cc006608004a93725a0805c0199a8006008023450665a8803c0800b15003a70806623f75c001065a18c000608075eb000768801a1da68c006c1b41d4004608003979f64e0801a08019b50190cc805406f9ac001036984c0012040d40008008003b300d0c082ca1b4994025c0f49440386080961f000988800448cc6000262f36e4005829357400980814ee50016dc8048a79fd40024080443b04649c801608cb5a5000030801e08011630197f4803c0801319006ccc80482c3034001e0e59b0006808f67c100002080160808eaf0004ec800208001df026d70801601dcac00a40c2474033408002590106d48144,
  0x8015b52c87b8800621984c005c07a9a4008234b93000860a473402442583cc002608da64d00007081721b9ce4010a035b2800520a431c00300803437000aa4800e427738006a0805d5b0036fc811a08030a30011d084560b6bd4000862c554001e1981580006082235b000f7c801e2ddb70003c8d5408000a0800b234e32948080426fd4003a080283f005eb0800205794c00121c4fa8001c0800bb9048f908014080017535e678802a0533cc00360821e0b000508803a0800c4101a33480200835473000184800646a8e8005a080075506e56480221816b0001813dc40017414e128010209d344000e082e58008208006cd00abe48008089fea50000dc80181bb54c0030080020900b4f48012081405d000eb080180ff44000240800d0f0e1848801e0852303000064802a5950580028080062f00c438802a,
  0x87a32f0001148008080014b0301c480304fd02400be0934107000030807a080013d080044502a56d008408007d3005a1c80167b6af8004a08111fb000614811e080118128dd78810808004eb00b8688018093b88d000018812eb7cbe4000a0801ec10405a8804a081c2a1000494804022e75c003206f3d0024a02a7a4015608013910ec6d080084813600018a594f00030231ef000340c13080038a2ce68003608006232e1ac4804c0804efb00a04480180804c790216cc800808004d513dbfc804e903fc801600800f0767135881ac0800e2700ea80830607a1dc001e08002a1ca2f98802a080e2af00056c80225b7b20008408043f90191b8803008003f101f4e880069579cc00240801a89011094809003002400180800841016c4481260800c6102f298805c0826ad3000bb0822011055000b00802681004eb081ae0801acf0040d480260321f8001208096a90009ec801208003ad00dd008004,
  0x69be5c00020800115080015b0acc19003a22f4f4001e080500300ac38804408013930cfd00801c08000c5018bb8807e1e6384003c08399490006fc80060805671000ac88014080013908005db014321002808b0b0000c08a61870000188014035d10001611039400360800aed1a50c8802a080ff5b000fb4804a1ad370004608010c13f039c812c20b2fc0120483f6c00d869c89400e008000a703ba7c80580800cb50041dc805c087e19300004480ee0fa848000208041f90014cc809401b60c01e807b77c007e080560f0013c0804e18995c01662070d8005408002bd0091b0806c08008f53e07a8802ab99c4c001408001df070234801e01d72000546ad8280018056f7800d80800239ca3fa88042081b1cd00011c83d047ee24000c442f74003c11568c002a080079f137a30808a071f7c003e08013df00d180800a0860c0d0000fc801408026d500298c8184,
  0x5274c0018081205b00036c80320800301018610804c0804d3302113880200800f0d11ebc8800c457060005a0803653007ce4802207bc48006008037f3009e28801a080540d0125fc80400818055000114800e082a2090000f8800c0a8d400048c6329001660800281044cdc843223d0000360022140004a7f868c00100807a5700d014803808023630009d48022549ca8002a081f9d9000f3c802a0b5cb000080802051005aa080720809053010dd48018a200ac0004ce0d0c0020080051154f01c8054080276b0075748036099001f000010801208038dd00314c804e08009f7005b70805e402e04001408000ef084e84802405c3540040b6b95c0014080071f0528c4803c08035710180ac803a080220f000a5080200803775031570819203bda402b878cbfc0082080032b048a08804e08086c30009fc80cc080383500cdec80b608017b91f527882b82ad07800e408039250054808022,
  0x801d7100256c800c083ae6d0003ec80f608101ed001a50838e0216fc00200800eb11881ac8090080120d113c748022d1c1f0005601e6d4001008057ef0097a4806c08031d500fd7480020800455014078800a526a3401d01ae8ec039c080445101757c803c01d294001605a168004a080090503acf4801c0c10a4003c264ad4004e0804e9b001158800e08778cf0000f4802e0d1c40000e080637d00b86c8042080006b080031d116de10082031ac400440826a850001348004080026508002f90165cd004839a05c00120806a7b004cf8800882bce800a80d467800464b405c0042026ad8001208003050202bc8008885f0400d608005cf004e788168080146f003fd88102080166f004adc8236100a7803ae0bdde4001c0326dc000e080313903777880100806c290009a8801e510c3c00500800a9911ddf480dcd2570c002c0800fa10938d4805a01e0b8003a,
  0x3fd88019e866864000c0801b25000acc80ba081a6000040801091001ea881b8080e98f000c28823e69d95c01a608009771776e080f0080017f26c780800426800800120811b2d000ffc800608004253c9b8880ec01b5f000460211440056080018d02e97880040802329001230806008003fd0040b080f8083780000a080030111f6c4801808009250061d4804226d408005008020b9006688807008026590090d8800c0804ac3039ae08078040c50002613a8e400220b80e0012208005e700515c809c0813a1700017c82800800445040b3c800e16764800723297140064087d43b00009c80f00800fd907319480b0080161308debc80820f226800c60800f6701f8cc81381f7604009e0802d6100062080ac0800edb00a33880300800529003378804e08006ad01ae14804e0801afb002cd0804a0801367000e6c8012047ab800220801499000b9480809ceb24000a0800bfb12d1a08026,
  0xee2f00054022638010a085ee950001f480ae080598900071881960846fc03aa7a07680082678654001a0807e9d0090a0802208428410000848072295c08012208013df1a858c80ee080001f0b11988036377b8c003c080651100027c805010466c008a9faa80001608013450610d480240b949c00140408bc0036076f78000a0800b1b313a4c80aa5a4750006a080094d003e1c80aa0238e800c608269d1000fa480840840c2100044c801204223000b808039b301c140802408002e70800305023c8901fe3d02cc016e0253e000260413a4004e0803a510004d8800a0800f5b001f2c80b608be7b3000038808808042610395b882e80805c7501c3c880783eafd8004e05ccc4004408016932818cc800c080057702149480ac0446f40026701a98001208003e5022a6c80e2080003d08000f10593a1006e0eec94002e080062f15f9788068bc86780018,
  0x5e5fc001a2ec6b8001e08003e5080043f003b5d001c0735cc0014095ffb900002c80122210c80004080083f1c9bf08008338cc000580801693007350805a08001b101c584802a0e8ba801501b739800aa03090400f4080085119fa4c80380800a858f85348010080082904386c8024954a5c0002497cb00012080166f00139c806612ee60006c21996800040800013198600c0920759f40054082eb1300056c801e08205b5000f9880a602b50c0174080244302274c80800800f67004a2480e803b97c0110080035f0118ac849c08005b3129ccc801208002e32b7f88801401993000520800a9949d37c809e080374901ea70804608000b308001191d0f95000c08004490152c4803c08227b100132c804a657c40000c080004f043b988034080159b14fac0813408020291682f8801208021350d0bbc80180802a4f0444c48058080453100e844801408fdebb0000148072055b380030030fb8001c,
  0x801e4d0046d482540820ba500043c802e3c9588000c06732000840445380008768238000c3104900006080128f19cea4809408009430315b4806e080c3110003a0802e0397bc00600802d4907e32480b62e12e8001264cea4001c0803e4100fb6480c208142b1000268801e0806d0f0004e480f00816f3700098c80d008003b903a14c82e408002f519616c846e080028705c458802e18c39c0008080011b05ac0480360f10c0000a080079d229b6c802a0c1f380038026cc800400824e81000498801e0fa1c4010808029a1001944801e08001b708002c5008be1007a08000e5b87fa481b62db20000780283d00004080135d001c38806c080038b091f50801808006a316e00080500991d19000020801c08001f30a9fc8802a080131901f2cc800e0800fad01b7288040330528001208000590328d48030080028308007eb0060e5001a080004f08001d30b7381009608050c90004b4802260fff0028e080227f02ab4c84d4,
  0x800dcd7554e0803ccf6f98018a4408d4008aa7c3400008080127300f7d080220f779400240802e9d002544803c080062b07ea2c802c02645c0042c436f00046cd5ce400ae0800f5b0c3cd880260801073001474803c100009d11b1cc803a08122110000f0803c08005f30b95c8805a080024b377d3c80900807a5900045c803204d000002e08000ad08003b305b55500bc12968c00ea0807d53008948862408054df0004308046080009d05d594800608077d50092b88066076bfc0008183274000a080bbc90099488048934a58009c08004551b4bc0801a05b7e40024084415f00010480302f9654004827cf04000a0585c00062081379900058480dc04664400060800b47001f088030098ce80024082f1790001b0805a095ab4007e08008330a1ca0807284a62c007e08019c70871808158329210015008026b30aaed080a6308b44004e3402780186,
  0x8089cf0001d48002080269f019ff0809408032f9000c78800e081958500139480760804b2501af4081f80800cf1002af080120806fa3016bb480b608002a5005a40802404c748002a0817b7f002504807057ccb4004e080045d02bc68838c0dbbf000120801369000d3c80540414dc0006032428009053f6f800d808065b9000278805e080c4910022a482060433a0003a080164f165ec4801e0800067080006b03dfb100247285c800cc0804819000390802c242798003c02fb40003c08000ad03f268800608061930100e4800a06a758000c0800d210089d08020080917b000430800c12f99800fa080006117ad7480800c02575000004803a0800355080085f004291000220f09c000608075fb001840803c59c5d800b803da88016a656a64000a024e7002e4d281980058080d397006ee8802608003d700f1cc804e051c500298080033d0146a080122f0544005a0462a80014,
  0x823b8d0006a4801e08001fd08002a501934900040805d19000330804ebafe9402c6058018017eb035bc001467ec340010080006d16b87c8072080001f4d3e20803c097b73300001880080801591000bc8801c0800c733f3ea08102080074f0cf744806008118cf00089480800802cb3070c7c801e080080f0d05e0804e080684d00094c81060809517010cf88152082588b0002448124a1f15400b6092823d000020804c0e5a88008a5f640c019a080155f0ce6c0805208653b10000b482ba1007f8004801a108008a0edb1400460b81e800d208070c7017eec805a2bb1e0000e4693340042053380007e0800133016654802e080073700697880120802e8501ca0480a289ae40002608fa4f300001c8096080c9370003c8812c08061cd0031f08054080025f5768a8801020d588002c0809ef5000170802a0800b8d0015dc82fe080161b047b80801801cbf00080080034700b830801c080005910000610da6890012,
  0xbf34c010e2de268029c08005cb174130827a0801d87001e54802608007bba6d0b0801e01dc5400580801d9900996c804208007cf020a60801a080d1030008d4803c080298f00599c802a1ed8a00028080048b02c0d0809208018d1022d2c804008006a301cb0c803e196bb0001808018c70014c080dc08019b116dcb88072be5594007a3c3bf0021a3469d4008a03adb8001e080005308000b519ba2d002c08073e5006944801c0800065090ad483b4080042d228954818008b417f000024801408271f30000ac80120aa281b000008807e08f56c0034549e94004a081198d002510804201e6f400220801d1b026658800808008c3019ee880060800a81122d6480220eee1800080801327002be8807c08003d100c9c0800e0800e17153b7480284d9514000e0b73e802a008007090041d8808a391c1c020e0801871014b3880b607c36c0054080591b002bb4805811e5e4000673b8b80002,
  0x8003e51874008012046b5c0018096e8c00342ea85c004a0801a210016108006080170f0025ac810e0802753000fb8814a08b17eb00004480b8080004704df4c81c81a745c00ce6ecf080052126444005a0800655068a00804217f61c005c03104c008408016cf004a2c80600961fc021609bdb001ba895884002c08137a1000cec804073fe6c00200800b471b14b4801c3664440008081040900319c801e21e6c0000a05b98c001e08017ff000a50801e08000df02f3dc810408021b3037bf484da08043eb00041880c0053f68004c09a9200012080060d0060848036228cf0005a080009508009f7018edd002a0800fa35857f8800e02698400180b0f14004e01c160007031f80000a876809001701a629000280800b03079f80804a0800283538934806c8da0040028080010f02385c80680a552400120800e6b3a6af08076,
  0x1950a800cc0800425080050b003721001e08040bd000ef483b6145ad802820800a7b0043948016051378008a3ae0e4003e080057722bef8800a42645c0006088ba23000138801a08001cd0167548022080033b03d0208042080189d00389481da3187f8003c06e010001850b740000205ebf40012081619f0026c880460827d61000d2c80b61eb06000f6080476f01645480040802fe70027b4804a0801d6906aa98800c080045501d60080de087bae7000134804803a6fc010826b73c0046159a38006808007b5219d88811808005db4c7b9881aa08017b30043a48054083ef47000114814a08005ad4033688104080011508001910dc48100702723a000720800aa9b2fb6c809c08016eb00e19c81aa0800b1b5037f0814a0803599028e2480326b0d28000c55f2e0001608002b317ea4c805408ba9dd00006c80960800ce3006ba08050080016f186680800682a13400606a4564001c162504003e,
  0xe472400d2037d78007008008f97a0508801408036ad005140802a11bb7c002e1a169000060839c41000084801e0383b800aa08009fd02449481629c853001f60719940462080026b11a900815e080ba650055fc800602ca68000403c1b000121c839c000e0802ae3004b10800608002650f224c8048080160f2167b4803a08000c11afd60800e080fb3f000964801e0802ba3000688801c08006ad0b2b9080c001bf900054080064d002568802c0c0650003a08001c101d844815e0801159024220830406aff8030e080008b10ab2480300801ad70025cc80060803bff00187080100808b210008108050080103d185f3080720800cbb0d517c805e0805b0f0002708008080122300262081bc08074150004e880c6d1ae6c00160865017000030804e0800685074fdc801405776c001070a34c00060836847000180800e0802bcd08e87c803408009a3001b6c80d20c019800180801c990a8df88078,
  0xa810ec0014865c7c0034027fb4018608010b1002d308588080949f00060080660800eb900a3d480260804eb5005b28805e3d39440038080089f00a714803c0e010400781e24bc00640849111000414804a08071d1001318800cc096a0005a08226df00056c8012048d480012c0209c00d002b1f4001a08003cb006dd0804c0801ff30263b8800e08002651198348022158598000e080064900329c8058c74bec00265ddc0000cc069ba800dc8420d0008a080163300396c80900800071080058102d7a5001a098d2800480861b770001a880de921aac020e0800d0100366085900801d3f03b6c08022215604001401f9fc00100978540008c1e6dc003a0800af302d690801206a7dc005c0800305004aec8046080031d18e77880200803235001b68809c0843cf7000130804027e730011409be0800420814d7300321c803802d1cc00e4,
  0xc1d214001e082a211000c9080260e444c002e024558009c3da1f0007e0679bc00260803ee10581688066080e1c10006a4800c080392304645c805806fd74003c080179f038cac8078,
]

theorem S0 : RSFrame.seg 52065155000000 52065155998090 0x410400010510500114514114501115515550015555504514544504154115555444514415504144514145550105554544110555504514514554515554555555514555555515555515515505555551555555544555554555555555555555555555554554555155555555555550555555515554555555515555555515545555555555554515555545555555555555555155555555555515555554555555555555515554555555555514555555555554555555555555554555555555505555555555555555155515555555555555555555555554555555555555554555555555555554554555555555555555555155555555555555555555555155555555555555554554555555555555555555555555555555555555514555555555515555555555555555555555554514555555555555555555515555555555554555554555155555555555555555515555155554555555555555554555555555515555555555555554554555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065154991808 0x0 D0 7607 = true := by decide +kernel

theorem F : RSFrame.finOK 52065155000000 52065156000000 52065155998090 0x410400010510500114514114501115515550015555504514544504154115555444514415504144514145550105554544110555504514514554515554555555514555555515555515515505555551555555544555554555555555555555555555554554555155555555555550555555515554555555515555555515545555555555554515555545555555555555555155555555555515555554555555555555515554555555555514555555555554555555555555554555555555505555555555555555155515555555555555555555555554555555555555554555555555555554554555555555555555555155555555555555555555555155555555555555554554555555555555555555555555555555555555514555555555515555555555555555555555554514555555555555555555515555555555554555554555155555555555555555515555155554555555555555554555555555515555555555555554554555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065155 * 1000000 ≤ n → n < 52065156 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065155000000 52065154991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065155 <= b) (hhi : b < 52065156) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065155 52065156 RSData.cov b hb hlo hhi
