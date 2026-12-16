-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065219
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:40:07.897616+00:00
-- url     : https://prove2.me/submissions/becd0532-c423-49c6-823e-7b99453e25d2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065219. Every even n in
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
  0x539c8001e0f1dcc00060802f4d0013a08046086dc9d00002480208eddd4000a080002508006650fb7c1000c732a9800145882800016431bd400061dbb180012080042d00f66c8050090128700004c800a0288f0003808008e9850300800a080084101752c80380763cc001c243ffc000e021308005201ee7c00263c3428003c08002dd028cc08186080089f027aac833a39a2c00282033054028a0330b8009a039ad40012080af4f0008d0801208028df00495c8030154c14001e0573900002080044f928f24801801fae4003a51211800080827e9b000758800c08038d70056c08066094f64003a080010f1d0d008078052bf000320801951001454800a0b74c8001412aa500006080b989007fb4800601ccb80040080001d0e9fb8803608006ad5ed7548024024a8c000208047b1000be0807608001b118f2dc95de,
  0x800853003cb080480803c71001180800a0800c2f007a94801416eff4004608038470057a88008085ee80040080268300fc788014052700002e07ad240020100144000c080e0b90001fc801e2cbb1000a23b50fc00ae08053b900ba10805e2fa02400f00800ffb00798c80023e55b00030080258d01349080c60803acd000f1480ac8dd464024e153d70039a99d35c00e401e8dc006008018a7003d748002080071f0232d0800c01e608004c080036d00a68080320e8cb400360801b3b0040d0801c192378000808018df048d18801e5467fc0052080032964822880208b1c480010067f38000e08003350541f480122b7cf80022089063d0000e480067e27780068a2b1e8002e08005cb08981480e608007612e9fa0840606e6f4020a08002830100808386040e040022080023305a1b0808c0260d8001602c13c0002,
  0x802b6d01969880de06651c02acae9c2400ae1df77803cc08022210b44b0800e4ae23400e423fc9c0012044db8007601bedc00140cc50f5000004802231e8d000062121fc003c080ad5300045c80145a46cc00060800101080024b010bc9003606bb1c006a080136d03250880b001b78800160800c830031bc801a080328d001438802a4941d4002a020090004c0803835001578802008dfef70000288012080019108001f706790d00dc081167d000bdc803e0800aed005d20802a08000831e548c80e40a18c400480801ea1017cfc8010088adf700002480ec0377d4002808067e5005fac82101947840008080013903f1c4800403bf04002608176f3000f58805a08030b9000b8480067b00b8000a080a3db00078c805a7457a0005404d028003e1cbd24004c084cc5500003c828e08016e1002d4883ba080070900da1c80960802b130058688066b9f3ac0026,
  0x2b804000a0809c650007f8800208131cb00040c805a094cf9b00002080e40800139075ff880d6080c4b7004c7480360800acf00e640803203cf74002426b38400f4208cec018c5a051c002657f7e8001c08155d70000f0800e54ca9c000608051170088188004080017f1b6c608038080008b11cab0807008001398472f0809e08003c72a2eac804e0810e8f000508805a0803413087874816208010e70070c082c408008bfd14638803a06bb2c00540992dab0000248008d503a40012080008b3e684880a201cb4c017a368d10010008003f506db3080445f37f8001c080260f0013b0803c08000f10215e8800eab3d2400402b66440060080222501b2ac8018649fbc000e1130300024053468002e0b97cc003205de4800b4876f20004202f774000498ae34004a081a0fb0001c0808208005cf018504808c0750dc00185d7574002e,
  0x8004a30505108064080fb4d00055880261332c40058080015b045e64807e082ea03000990803608018d70479f4802a5b5810000c080b3c50060788066080ed5b00023480440919b403ea08001af0800223021cb1022257524c005e03f4b0000608016a9000a8c80120801a890073e0801808002b3014bb0803208022670418b48016080130d002ca0801e0800a850c2cac804a0804561039f50800605f4140022080008303078080140800265080033700ede9000a08007375cbb0c800603d9f800ba0802a2f007ecc80cc53129400780a0f9e700000c803008137470028bc805608001194bd8d0801608008c30023648044080132d05b46c805e25c140002608044d7003d0480720827b8f0001f080e20800eb1090114801208203801d00804a390064a8804c08198590009f08014080079f003d288034080017ba802a080148fa4a8012408000b5063b70801e08008bf001e2482760856e6f000138822208000616de294801808004690455f4807a0812ac100056080ba,
  0x4bc01401c608046e500a860815e044eac0022080aee90019e0808a08098c300056480bc1e8c2400040a6b9c004e08001d3080058f007cb1002669d81400160406c80050246148000c545000003c02eb9800600802527024458828e080429d001dcc83163454800002026ecc003a0f7518002a091c2c003c120d5c004e0dc1a001200800577068a6080aa0824ac300008c802a0801ce107e2d880ca0303fc0074392b64001c1503fc006608015bb071d18806813509801480801999038a78803002e3380018162018000e080146b05b4ec803c041e84009c080a4d5001b4c80301d87fc0448080064900f8f481da08014a1009e28802a080286100969c801a9bf2d000360822f4900007c805825c82400120800551221550800808001f325360080660800b2d00256c80460800d1f010248809e01b8840036080018d00dd008258,
  0x16a6dc006214fb90001201c514000c08003133c8584805a080289f017fc0803c0802e1f08bf888012080156b01da94810608071e100115880f808004ff080058f0096e90096c37cf400402acf6c00080999895000014803a0f9978005c080001d080003d087141002a080727100613c801e59e150006a235494005c06906400280806521004074804a0203c0007e046ba400520314a0001a0837297000764800497eb4c0084080341b087da481020812121000df882303e2058000c0ab7a0003c0800abd05915880241983e000ee08ffa25000054802a080002f0cb070802c080057700e8b881a204fa1c01f461282c003a28e49800200a149af000008801c08001675a2d00800e0dd26c00420dade0001e18fefc003a0800c95013530800e04b4e400280800b7b001b3c80aa08016db0056f0808a081b26b0003d4805ecf8d6000f00800f95019bc080aa,
  0x800a6300d5d880ec3e9db0003c0801fb508d92880124704c400520bc7f001760c2aaed00000481200809a610002b48034468dbc00249b51040018253704003604660800c00a1ce8007a08048a10116bc804e15ae280028064de80072028be400c6080011900e23881b810c9d802c2080371b001f44807a080cd630015e0802a09b084010208006b9362d888004080629b003cc0801e022c5c001e03d128002609493c0024084b815000034807e0c1028000a43e90c004281ff60009e08027c503c37c8010414d7402420218c000120800407109eec803013d0cc007c8d83f4003c08021c10335c4802a080403f0046688018080029301a3588098080033d004858801c03fc600144cf96780026080152b004a9c80487ef67c003c083048700007c82b0080917b000dd482e80291b4000e08000df02d7488022,
  0x800061080008903421900184d539800740802681000700800c22b7a8008a85d95c0022cf26700044080136d0b67388018080346d001c888006080046900b20c806c1def1c0028080020b080047f009f55002a08030910004b0802021bbd00196089d7b9000054810a5bf030005e0ce3ac005015befc01ae0859c39000048839801ed88004c0800191119af08030080037701f2f0805097a8d0000640472c001e21ea68008208a6195000084803608287800120801181060dec80987af21c004e08492670000c8801e0765d400120828c43000358809c0810e1f00197080180806023029420805e080841100f33c808a08008dd110490801e08112b1000294805408002410423b480600800e9500b694805c081ee770000bc801c028974011608310430000d0820201b1bc01a608001cf94f10080120812e7700145c804c080e3d1000414802c08146990012f480480d2bb400e48fc2f40016,
  0x8031d500f5b88066080098f0030fc803669aad000787fb360000603ec4c007808000971f24bc805c58002400ca080035f016c08800e5714a400160800b1127e610815c08a4d9500001880f608027370060b4803c0a2b2bd00000c818c87ec7c00980800eb91fb44c802808163330008f480da0800133026c788048080421f00cd18815c0803cdd000aa083b4080074501e18880960800359038d648004080008312146480440800a394faaec801ec1c780003608743ef00003480060800151046208801e056edc00160dc620000c5c93e80060080008933eb68809008002f5011d48803c0801ead026370807208008710fca14800209cbf8001c0f6d50002a094c8c003c08002411b00e4800e021608004004c578001e0805eb70197dc80de0806db700cd5080720810f730009848588868ecc03542581ec0002080085901cf10803c080132d0405f880121e935c002401befc000a,
  0x80179b0aa180805a0834cc7000044802a09045806b40800d3d03abb080a0080007f189ed080360806b9500072c801a03cd70008e16fca4000c08002ef080078b00695500360beef0002a600b1c00020801cf917e6a8804608006bb002afc802a0801cb7001ed8804a196fe400ae119678007e0ceb3c002204e5b8003c0885d83000030800c01aef800185a9f1800020800557059e0c800a103290001408020ed0099e8801c0800445247470802c1b1ad800be0b6e8c008008b329100001483f4081b0d70012e481be72096801c81831d800942e5c00003e0ad2c4008a125f5000761608b4001e0808d010015188078085485f00007880440825cb70008f0804c08000fb080035b03ed19001a080020b3217ac8034595cbc0014024e5c001e0801b7f000ad8802408193a50003b080160803023029f7c807a080092b007ff08028080007108000df05c881005003ffe0004c,
  0x80e87900112c80f0080acf9000afc803408000bf080017f03366d004a01a81801b6080568d01396c8016080096b0017a0800e0802e57000c5c800c0877940048082d4bb0002148010081d5a90001ec801e080588d0012008024029e3800a80800e95458988800c08003ad183bd0c07808007ed00336080500763c000100800821016da0806e0800c2f005e9c80b40a506400700801e0700093c80320802f29002f18805a01dd04024008003b300bd1c84a808007374228a4803c03a32c012203bc18000c08000b308000e504ff41001013cb60005c0813967000b18805a711e0c005808037070025ec806008004810c6f6c803008006a30554948024057d74000c08007cf05ba04801e080033bab5838800e5ef27400b2c292080006080ef2f00438c80205393140078080296f00c9a48076080089b0201608066080127d04c6448018081121300249c8014083c9cb000044806c08002dd00892480700800125be52c480089bacc4005a,
  0x33700800800892dc5000038800a3c984c007e08008db001de88020080b6630007a8801c02943000420eafcc000e08000490800137082391006406dc9800605a256801a00800115023b1880660805f7700160c85dc10088c001e080024124b548800608008a504fce4805ec74dc0006c3ae918002a0802033001b84803008003a9080046900ca4500080228c4001608011a10baf1880300f60780024629d30004e08096fb010cbc800604b108000608016750017dc805a01f308005aa3b00c00b032da840016080015b06efb8801e02fa3c0048085c98d000084800e2a7f40000a080185500108c803c08000bf080063d02898d001a080dbf7004d00802808012c10021f0805605b16c00222c3ac000862c3ec402d00803aeb00bbf4821c0800209017e0c805405f7a4008e0800ec3004758803c08fbe00018080139f0aed50801e030dd4000c0802ae3028adc8044,
  0x1a4204003e0538d8002805f298001408012df001c608036094faa700001c80042784240062080ff1d0025a8800a08023590049d4801414f26c001c01f53c003c080060714e26c80780800de70018848194081507f0017e48364080d4e30021fc802c03790c0024030a0c00160c1d10005c0866f80046080062b03a0448014080366b00c284807c080a5df00018c811a1b7c68010408247af000af0809608000df08002a108f6ed001c08005f306249c8032404648000a08006b988839c800e080011b03cf68801c08006232ccf40800e0814bf1000d3c801c080624100bc04801e0800d551cbff080ce1aa79c0052080026b008070806608001337206fc84e81d2c6c00826fd05000203cce90002a0801b7300a7fc801c7df49c000e0cd23801de080136900204c82185db914002e0808a4f00bfa0802c8148080024d50d00003c080040f057838801008001b100caf88018,
  0x203d8044208034af00f42c8026083558008a1d7fa40072084992500008080120829f4001e0846183000220801e0800067605bac80a8910d5c0004234534000e082fb55000710800a15a65c004858e9cc002608c8035000080802aa2443c000408090af00a37480420a64a0009812a3100012023a64000a0800047045df8806208019a9001e5c805e07fdb800080800c5b004718803419efc000120966cc008006116c001603e49000140800971001bf8800c0802593038e70800c0a7f78003a08013af00bdfc808a08241390000f0814a0f585c007803951c01ee6ac210006408017f30188b886200800713007c48804c080183b09c690800e086a07f00002c802a059f2000288d0e100008080023b029b40803a05616c0008080019108003550545cd00480894f400160801bd903000080380e8a90003c08002230341a88022,
  0x3c1a400080ca12c00100818de70003b4801412d33400060d12b8000a3b1b7c00020800e2124f490802808000470800065036a210012080013708003f503878501880801b3100083c806408007b5048b4c80063c13f800540888e3d00003080080800683044de0803c0801145005e8880ac176250014602779c0042024880001e03f79c009c42e7bc066c056c6c001c22b27c000671aab0002a080033b00e13c806606c510003c18bbf800aa0800dc7006fd4801c3371c40080080721700040c801008010b11e9f54804eccd0b0003204ae7c0006080085f0030e08004080179f0305b88026082f3390001f480460800dab0567c081440800b6f008478800e032ac4002e08213290000c0806c023cb8000208007ed1670b4800a08000ef09bb50804a31ede4000408019db002004805a080b6390001808078087b19d0000908026080257300132480521a7d20032c,
  0x8008cb006d8880160801d7b03a6448026080002f080008b6e66810048080100f00985083c008036bb01c0f082880803dab00046080b808000530800061107c71006c08000df01bca8801e093054000608001b7009f30804208018b900d7f4802c0b1c64004208002e700deb0801008000b5080025901a1310032080371b014f8c8070080b37d0003e480f6100094f005e208050069380020a9a42dc001e1b2c900028080015d13c860808607e764002808016450009e480127e906000b606f1ac001c01ef2400849b729401b88aa7fc02380801c3d041e14827e026e58003a08dce61000024805405bcbc00320802a5f0d48b8801208077050003d4801808022f70007dc80043b7174004a0804955003e68802a097174006a08062950003c080120800061080006d897e1d001a080004f033028800a0ae2640026025c48011e62e41c000c0800a9702a7ec801e64fa280062326e540082080149900435080a2,
  0xc712e0004e05d39c003e051688029a080098f0ee3f481a8077e8c004a080187d000950829808004bd01dac082100803b53011760800863d9d00066080d6bd0011bc800c0801a2d005704804608068ed000c6080080682900054080f595000788807808137e70000f88076080026b1191cc801208533bf000348803648368400080800c5b62bffc807e37e2f0000a0800d8b00bbec8096080074f050c7082b2080059f003f6c84fa39cd78000c08022a300a9c08004080375d052548800c08005150fc8a0802010e92000160800c9146baec80440787c4008a077fd8000a1a7a5c0014137cfc00400800829041bbc803c02273400ae087b76f00004880c276175c00c6575af801543a5570001808008bd0020a0804e01d88c000804225c00221c5870008606913c00780b221c00281665b4002c080003b080004f0bd4cd004803da3c0042,
  0x8015d700805880240800fef0041a080140df6d8037c080527300954084b8043fd0000404c368001e081c93d00009c8062098de800281f1448002a098e8c00080800a6f01dcec801003264c005a6d9a40002a8da914005416d034001a08018c11e7fd0802a0800b89027914804e080a765001d608076081e0b3001494809004ee4c002a23b440002c0808f15003dd88010a38e880026080ef930004b4800c02f2dc00720801387012280807e08aca4012608173110023a8808e019d3401760813ab70001708022080bbc90009fc85cc080018d0aed0480280816b3b0012e48002080044f009e00800a16ac34000e08003d7026bf0805e08003ad01065c8042080026b7e14d0800c9ca15800620802a2f020024800c13b67c003c0800e71001504804603748800440f3830000c080109d002b48804e0808eeb00f4b480a00a5221100000c800e08002410788008070,
  0x80730d001b30810407c35803d20803899001f24809c08017b901eeb4809a026ad8011a0808e7500029480c6424728002c061e20003c2c7728002408f0b51000020800a206de4005031c03c0042080e279001ef8805e05f82c001e1422f00006086870b00006c80180802acd00c65480320802e9d002a70800c05ba680040080a8c700046880420813d050012fc808003e0ec00420ba2f0007608026cb018aa4805a080025f308790809834dba004ae0807af50044f4803205e4e003ae08223e70001b4814a080e2fd000dd0802e08009071bd8848020372f8c000608000970800511028739002e0e0bec00300f5994000655fe00005c0800851011ff88004080152b0123c080060801d53070ecc802a03ada0000c024f48000e03059c002aa90a38008208000a30ab6e480620801d95018bb0808456f4c800c0ad1f58000a0889add0000248066,
  0x8099e5001af0802e033e64008608dd43100003880600b83580052085fc15000114802a080fd67000c90802608fcbb700002c806008009a91248948048bd17440066080040f266258826408019a91bd66080400800049080009d2098e1002008002cf02f9e0800a0800be90050648018080335f0011048012253ea800b40800191776c7082be080033503a82480a4a56d9400240800d810185fc805e4b29e8002c080059f348c10802a3dbc7c0024235154001610bd38000c0801fff04ad90805408031670019f8812e020c9c01d808005290ab86481867d1ab000140800e59003808802e1b0f0c001e0800a39004e90800e038d14001019ae4400020b5090001cb6e8780006080009d080024b1d12f50012081a863000138801a16888c001e0800133080023900e019008201e18c00de080073700a1b8802c080033b00e720801208001d35f1d7c801608019b50b949080380528a000d208004eb19076c8136,
  0x80008b08000b54cec85000695b440000e50d0c400c4080b71d000d8c808608030bf000d10802ac27214001c0804fa5001f14803008068b1012ffc806808006c500453480900800fd3042f6480fc047af400e41169d4006608412e100011881f8080854b00026881d20800a81004efc820608004fd00dbc882f4081b4cd0002608064281d480018466848005c090ffaf000050801c0800dcd088908800602ca6c003608018df0063c080362be474008a08001b708006c5011941000e0800b03a27abc800a0831e9b0006f080240ffbb800120abd0d500000c802c089ad40028052dac00420814f3b000738803e01af54015404d63400120800043080004710a071002c0805fcf00284881a2ac560c02420801ae300c3b08036080059900bddc803a080008b3af11080480800653169560803c080229d017f888012080214900396c805a1fe8700062020d4400e8080134f1d9a0c82dc094d640156055db80014,
  0x80004fabee7480260807f6d000350801008069d300db30809c0802921040b788086d8b21c001e03ed700022024aec001a0800397008ba8c0640e1b7000240898e19000078801e032c1c004a0740a8000608016a900968c806408012b300254480f00811ba90001a4800c08012d10611c4801a1b2fa8003416b1b0003e11a50c005a08ec0fb000020800c243e78003608bf3db00001c804204c378009c1bb2a001240800d870a47a880382fb9e8002a02704c00640c24840032080020b01b148805808048970084d88038142b3801b6025f24012a04abc803ec0859eeb000070807c44740800200801159003bd8809408002337c1a30811a08000c5080029503f53500209189ec001686f55000680800503005060805e0837a9500006c806204ef200004220638000ed89b6c007e2a5fc00010081396f0001e08018057b100012,
  0x80abd3001af48014080102537a0b4805a0801241001978801c08012b9000cf0800e0800493112424801c2fd30c000e08002d71acd2080900825b370000808078258d300088086ff4d000180800e080e29d00608c80641a5d64002a080004944f77880360800e7d0503c480ea080033b0be09880780fbf58002a08000532e3d1c80660975d2d00001880502ade08001e082c9410006bc824a0242280462297084003608002a50813d880120804e3701a81480560806f8f00b918805a09c10c002408008690083e48088080001f382a348036069150002c5fed7800522f781c000208039b3006f50800c08a0d81000038804208006fd0a0474804e0839bbf000548804c1176c0006c08001f70ec3b880c8080b345000ad8800603f704002a080a7fb0001b8802a1c311400340800ddb0025d48060080006d0a6eb4c04a50dcf800a808000b3017648844e0807ced01113c82185a06f4018a080063d006408807e,
  0x80004f08000df040849001a08008e10f29ec801008067810110ac80360800e59025bd8802c0978a0002e0802755004f2c80506bbe4c00ea08178af0013d0831808c875900002082b00adc40006008034130090008054080b5a30026588062489d4c005e0a4ec8003c0802e0701a520800608002bdbcc67c801e0800ac137cd2880840801e1303c150803e11585c00c408058ff0002948078082f3570000b480268b7b7000480b7d40006c080015d08001c113764900540800071047e408010468420000602982c002408000890aa1cc801452ba0c005a20afd00090080f763000f108018087448b00002080220800905006bc48048080b1a900939c80c80813dc50001ac83e4080016f08003fd037eed001c0a0af1900000c8060080047f08004ff00333d003c0801a3509c54c805a0802b6d00099080060801b05017fac8048080142f0626ac805a73ab800030080775d0005a080480800295a15c50806c2904780066020dfc00560a9940008e,
  0x80213500f780822e08004eb00690c801402dca4003c0808cf3001bac8006184208005a37e20c001c080026902b5e4803c0801421006f0c803c08011ef066c0c805008034bb00083c80100d6224000e080b9f9002a40801e06b64400300800b570a59c4807cb523e4000e0213d0001e092ce400a60800bb99f54d8815e080933b0003c480306a7404006c030e6c003608000e900f3388064080009d019560804408029a700422880c608006a182756c85e00232a400720803bad000eb88014087581b000080802a1000047b46be4803a080da0f0005e88038080069d1610c8801e225c74005808411b900009c80302928cc0030c1bce4001a1ebd98001c0800a7b00b490803c882e88004408000e3052c10803608006ad0086fc8028080016100a7ac803620e09800204940f80070030b28003c20a270002a069d8c0146206e30006608043a90022048046,
  0x80238f0c878880426b6c2c00cc0802b97000ee4802acd3b38002219890c0006080001757505880801e74f80264081a95d000460803a08081050005f48056028600000a4a226c001207bca8007ab61be4002822302c005a087af2f00003080440742a800420887f8300002c80100815fc50008dc803816015c000a08000e308000e9196fe1001408001eb08004fd0074690052022cd4011422f5e402dc0800175009f24803c080028d00639c801e1011c00068080ba610042b080ae081ff9d0007cc813008000a726cea482fa0804c01002ac080c80d7f90001234d48c0066080013d0154c08010080031d006360801808000b50b51708038ad750000187099700094080545f00ae78800628e44400020809ebd009808801e33818c0072064868000a8c075400140802b690068448042074b580048210b980060083295f000058803408000479c360083c0,
  0x8001e703882480040800e5d00708c800608032150011588044080629f00337080460800ad902fc7c806002505c00364d64d8001e58019400c0023ba4000e08036e900a66080460818629001f448036080fbe9000138804a080489b015bb48058080cd8100029480d4080dc7b0031cc816808026350044ec80dc089de1f000084822408005cf04d47c808408042890008ec8076080872b000ca8805c081692b0004c08300080048b00adc080d008033c1019920802c7b2798001c080091d9f62d0801408000c70b15a880580ca9380014081e2390001d0802e16e834000608032e900ba18802c0838a0b000490804c0872abb00016880a240593c007a08000b50d9000801c04bc18008a080078d00ee5c80780801cf3000dd4801808005e704c8fc807809e10c006805e634001832edec000601d10800f408000494255b082d00800df300d59080240802ba50068b8808c0805723000350836a360bac00080379240012,
  0x800757034c8080240807835003f7880022e285400180818b99000f2c80066b4f6800820800f6701bef4806673e9d8002008001d308002f501653900107d9da8001e0801e0b15d614805c100003b08000830c665d003045ad44010c0803a130474548086081a4590012d0802a029564004c08127c00300802159031b9c801a0401b0004c08004073955f8808a0f8fc4003c08022b707f794806010002590c762c801a080015d08001b701c5e9002a080060d02dc7c805a230cf0001c08029a1001ab880e608001a308003d703de8d06ba0801993000bf8804e08011c50052e4801c080768b0006b48006027348007208003d11ea86c801a080015101a6c08022097b21100000c8068081ab2d0000ec804e3a5c5000a208084f10001ac806a3292080054a80a50000c0827eef00010880060803ed700b34c803c08000171ece7c80960855243000078803e30ba04003a036b28005a080d0690017ac800e08009a908c3a8806a080015d00c42c8014,
  0x803923004e8c80280c288c004208714310001b08014080123100120880460878bb9000024822808000a3080030105ee8505e84eb2bc00600800115080074b014ae5001e080064d00fa20802cc98488008a0804fdb03b9fc80a21a82b00016084b8bd0001448006237918000c0652e000201008a00096108f1400184157fc0042506fc000240806c19015ec8803008001a3c39a1880520800bc303fe1c80804750e400be04f4b8003c080000b08000252a000100e0080ca69001dc081506ca060025057f300003e40579c014808047b1000a8c8176080ff7f00054880e20814e8700083480180a77fc0054080b56f004c8c801e080098500d41081b20a75f4002a0802c39002bd8801e8565d4001001d4fc0008081984f001b7c8034406104003208003fd05e9c08048168c500124d13538005a2e90bc00360801acf11aca8800ea739a404680800647079144826e,
  0x8255050004ac801cca69bc00480800409009e64800c082b3cd00084c801a08000ef08001af0acf31008e45cdbc001e3712c8003092b0f8002604a7d400362963e0000a032784030c08000e508007d30176050026081d0230004d88408033688003a08002510085d4802a086184900003080920322fc006a0803fad00076880560a7134000a0320280008080325d00e9788066080046901e62c81060835b4f000210802622c3c400668da14800160801b8306896480060800107cb88608030080298302ec808018080042d0da6d08006083da8f0005f480020839f0100014080122cb20400c0080084131badc80340800e1708139c80260800277a40df8800408003cb080058100a261001a18c0a4000c2357ec001208001e7016f30800a06fedc004e080008b036540805c083dc4b00011880b402dfa0001c133ea80020529388003608001bb0156ac803c33cc2c009a08174070003308086,
  0x80217d00082081980198d001422a3ce4001201f09800184db998008c080e8a5005fc0804e080044f06fbbc84ce0810e4d00075881740800d850bc1e08052050c4c00360800e4b0012f0800c084c1c50003488002080285b005134800a0370e0005c0b604800586435a8003e0b27cc00280885657000054804201f6f800120801a050023c480720800e5d0074a08012d4943c0120080017502451c811c2769d40048080f2b30002cc80043764f4004815d9d400020804cf301af98803a0fe39400660800b1bc358688060080020b006df8825a0c9fa4052c08057d10003cc80fe049a300048080e5070006408016082892d000e6480020813d33000250801e1830ec000477a7d4004208167cf00199880122a1b0c00060803d33002658800608050ef0100d4802c080095f00236c802208012cd000cf0806608b3c7d000054803008028d503d23c8038b385040018,
  0x80003d54bd908018085a7ff00012080360802d890164348042080020908003d100921100b40803b1b02f658800608007eb00612c80780800f470026dc802408100b5004bb4808a084e23f000210802001e37000b8836700000e083408d0000f4801ea45e580018b8f978003c08001612b7800803a081736b001a7c8012081dd6b000e2880028dacfc003a04c8900020195410002a081cfb500016481900207fc0012080334706e6b8800e0802335017edc8112054228001e080044f010494837e123f6000243de588032406369000d808b5a35000060800e1b723400484d723c0018080059901a2cc801e15ed68003c08048b9000970802e08051070036b4800e895bf8005e2f4bac0020084b44500025480040574d401260801c5511f3b8802a08005170d908c802c168344000c080026b0110e4803a08001f7040cb08020080002f1f7b1080460804b1f00272480bc08032150037f48156,
  0x8003a101cd40805a0800fa3256674800201aac8006605ad6c004201d0d800580800eb7009eb8807e080138b0096fc80360800409090d208090080055d027900800c286ff80014083d90d00004080e459052800580800e170018d8846e0bde94001844690402c65e27d00024442b280024080011b080062301ac21001e08000f1028fb480701e1df400bc0e73c4005a071138006608032ad006ba4801c01b774002607cce8007c08001fd01e8d0801401e148001235771c0018080069d00322c80180b690c0064080043f1791e4801e080763d0019e080020800d6909478c80340818f6b000ccc8014080026b008e34806c01de3400161e5da800064ff44c0002080f18d000668803a2a6864000cd8aa7c0030080349100f60c80d4c450f40052080062b0f510080f020112001e8081023d001e508432334ae401501a78a4005e,
  0x8005810684b8806401a1c0006e0748cc000a29aab0005a110c94000eb95b80005208003d700cfe480785b15bc00d208000ef256638808c084f1530003708016080044f252ffc80120801af3001860804808016e52ad5908002080136703cb5c802e05bb30000e0805b8700389c804c080037300c8dc80a409dc9405f40814dbf000d9c825816d0cc003c227b7c00280ecb2c004808006830042cc801807d79c0036082607d0000a880360800b23321f6c8032c2aa5800121ac0d4003402fc04002008087dd00155c80100800ab5955d1c8036082ef550000c080ae14b14c0048086ee0f00012c80725a765000120804c7f008424801408003d708f6e4800a08013370068d0805a0f537c00140becb39000004801c7f829400ae08000bf0800185024de1001a080353b00238c81861027a0003c2dae8800040800119072c6080383bbe100112080028d00993c8006,
  0x8000f1080013901f6e1001408014710019b8802e08016cf0109bc8006081779d0002d082e4083d7ef0000c8835a080015103553c8042080591700035080dc03a3f80024080080f8160f0800c38de88002008e6a8000a08027e3001d7c802460f144000c0ab27c00146b3fcc017e08044bf0229e08062080774b002bdc806402198400240800eef019cec80420800c3115cbe880440801c27005540803a01a2d4002001e8540034100023903ede48012080114502be0080501c9d20004208002a1385b2c809001d30c02e008063170090b4809608031c7012450801432126800040800935dbcc6080740801169001a9880101557d8003803432804e0080064d00d8c8808408039a7002da0801608003130fcccc801acbec0000600800175016f40801c0802c2f01d9b8803c0800a31001650803050ebf000200a3183b000010802e05fff4005a08008330148e080900800b991b09c0800608005db0063b48056,
  0x8001190a1844839c081a1a90001ec836c0c76a400a20800af301167080080800e9b004720800608002c500db5c80a008032a70007a4802c0800fa7007c84802e265da000a434a66800166d07f4006e080144d0072b0802251eafc000608019491c50c0801408027c5000fc8804608022250043bc801e08001e702f49080140801edd033158806408016972086e08098081a08d0004308030080416b00163080543328a800280482580044538b70005a080141b00bc6c805a0805d9500038880f001a6980066113774013c080008909e28c83aa05701000ae080694700064c802e092a3a5000018816a0803995014b7c8018cc8d940010080008332b4dc8048048a140024080024b00608480140800b232d073c802a0800d130033408070080e8e5000ae08006097c44001e0538980038080245f038f4881fe0804bad0054a480a86a650400420a8ce8002e080241702baf4807e080061f088e008030,
  0x3ebba40234089c1ff00004c80a2080425300e9208022086cd5d000144800808192b5000c64802e141ff000181ba740001e0800db71a15048002080037302fe008082114f9c0018080890b01349480c018162c004a0f72e801c80864d2700002882140243000020556340002e088f98700012c8018080002f04f2e4802635933800341b9d80005447d1380054080202d003a5080300804f670002d0804e082959900015c80842638ec000c37b5ac00620800c3100f5508034797c8800380bfea80066089e2d50000dc801608002ef00d68080b004cbe00186026dbc02aa080003b0f6cc0806e08018d700139c805a0800cb3019c30807209fa940094173b14002a35e470000666876c00140801727023c6c800a080016708001d30358690044092b000064059898010a16b44c003a0b9d3000324eac840030080406100256c8094,
  0x4896540020080f359003fac800a0800b51009e7080320392ec00707ea9a400060807e7d00ffc0807e2c52840030277b54004e087396d000078803008000bf01dc888066080b1bf000bf4806e0804d27024a4080b21eed9c001e02586000480804c61004830808008374350005908048a5e60000540800ac1cef07880c60bc6b23000004813c58388401225b33f00006080118300148480100800fef07137c80680850b3d0000ac80d6080c4bb0005e8815e0801cb5035fbc82dc08003f50800425004ed500282b497c00203be4ec00dc081b77b0003248012084be80096080010f01802480120fac68005c03c280003c1f0108002217c97c003c1321ec000e08003ad015d908136080b2c30002dc82dc080003dd3d1b480321a1e180070028f980066563334000801d3d40016080008908001f3060841000e08e756900002c80180805873009dac830008003d74f7edc8054,
  0xa22c4001e29ce800036080417b00537c80120800a6f0124b08048080006d28236080328fa28400a808005092f9674807608004193ff0c0802608036b9002654805a08006ad0146c080a06ad280006608000b508001b1022f75002c2aba4c00b8080067966e5d4812608022a301d16081520803161034c2483fc0a1aa4019206962000064d3f6c000a088ec0000e080d2a300043c80160800c6100c168803c1c230000060803611024144802a0800a494cd820805a0800aab14bdac800c3dbb4c0018080122b23a2648036046248004e2f4e6400720800713875fe8801a292cdc004008003d1033eac80921532e000720803af3014644809c019a3c00b408005c90131b4800c0829dfd0000a4812c08022730e237c82d008003ad0608a4801009314d900000c803c0800fd101aa9c8038080d77b00178c808208031db0006c0809e4b1cf402620716400060080161300af808036080013706f4bc80d8,
  0x1a20e000380803d33005b90800c0800cc70012f880604d2748001695e944008c0aee0c00301be5c400420659b000904c8670003452c6c80014083aeef0005008036080063d011534803a080071f003f6082900801993013d00828c8388a800f82c0b58004c0807e2f0149a08038080033705401080040818365000fa880383da88800160802f4b063e1c806c03b0c400186ccaa400d2080098f21666080500835b1b00010080121c7e6c004806c454000608115ff00104080220801ff30008f48024083882500012c801257ba30000208005990124e4813004062c0036080260f0654c080061a67e400aa035860007e03122c044208000c50144608032080009503730c802a73c358003403564000080801d230083b0806c080b43d001c48819201f45401240835b07000174808608006a336e1208010080904f000fc0801407d678002e,
  0x89310f000034802e019c68006008043a503f348803c08000a3072780809c3fa458000c184470000c16c608004e8b622400062c55f0004a080e2af001cf4800a080035902b69880480800af300358880380531880022080210d00678c80c80800373026f548114122a64018a44e5d8013408008ef003dd081a47400a80382d277c40030245ae4000617569800140870f930000b0804608000e902ab4c803808000ad08001df0bc8f5001e08000359a30a8804608515c500003c800e096cefd000010805479eaa8005a0a47bc00b807e78c00420800b57005c40801862dab000b00801fff000d90804629bb6c00a447ab3c007008002410063848134080399b012b3c80dc0804f25008484814a080085306838884fe0801ab100102c805a0800c730025f880300baeb800500954b800b4080c4f10032908024038228000a667ddc002c3f8a4c002e,
  0x803761073fbc803015b88c005a080118d000d98807856d7680048080081507fcf88030080021d0bd588804802ff280014178a0000240f4af800044567b000020239d4009ad35768002a8f16b400a80808bbb000cfc80ea14850000980a1230011e0800851001d4c8180081ad0700069c812801c55c000c04fc9c00ca335d7800060800d55001af4801e080cb030037508104089918012a080161900879c825a4865c0003c08001cd018f38801c08004c7004590802a07b5ac00140884b4000c03322c001e36c4c000763df2fc00e02f1d8400942af2040038086a4150000bc800a047f88000c080011b2aae90808a72a98c000eb8d2a0008a2cd7240022507d3806f0115e18002c0800bc3072310801e94fff400360801a0501fb68802408010694088208096080fef300068c8030,
  0x80010d07a418801208000e901ed2c80b60823be7000118802208006d30094148008080027703795480a0081003f000864802608ed78000a0800089076c8c800e04326800401ff698005a080025104542c82d6081ce890002e88014815ed0001224721c0006019fc0000c1e42b800160800e7105b6a48056080015b06edb0802a080021d080052900c27500820c75d8005c17dec000601d578004a887a5f00008080860f001ba08040761160001a04520c0034080006b0b9e74809095e0140096080098904531881020806c31007e6c8008064dd4000c080051b00a2d480060800a574fa480802a08000c50589948052080d939000a9881340802cff00e560803608107ef00190c805a0800d0300710080828a4344001e08000d3032940801a0810c0300010484c80803c01001e3480900ee43c00820851e800f208002a500f014805a08010035a35c08046080189d001c5c801414f5b40070,
  0x9f53a70000088096080128f392da480d20295a800700842349000168805a0800e7d024dec802605b7a8000c0801a11001ae080220aac4ab00000c8072080064d02cfb88018289c98000c04e810003002bad0010a12fa3c000c073ec400223baa2000da0802ce3008f6c806c0809e470002bc801c03a0ec0038080cc4300013481aa0f22d8033408000112b9ad0805a100006710c5fc80a805331c006e5f7b50006a0800061cbb824802c08002dd1db48480d808001f7011bc4800a0aab20009022188000060a0337100000c80301f8c0c004e180000508000fb89fd7940e01b65f8026a070e1c000c0a2584002899693c000e0b91a00022487b0c00420816b1f002a18802a0818f9d000384800238ad40002e07581c0018080120d00b814801e09c94800080b53d8006c1d3db0026e4309a404a00801a4d000afc802e,
  0x804859015508802e15e96400060805c330005d080080801b830615408048080055d7ff8d080040805a1f0002888078022ea8001e0c59c4007e0802afb004f80800e44f08c00ac09c9b400140c1a84001e08003b9299758800a042234007a158c6000120800fad0e679480ac02f37c002a082710001806dc20001802a0900138080259f002a0080383a74b000ee080329f00a65c806008035dd005d9c80860800b0300e6388054089b9e100004080160800259ae848480500494a4003a08003f5010800803208089570090f480120801bd90016a8800405ee90005605530c00e808013c30096548048088fec03801fc8a4005a05d250003008000e513d690801e0c274c00a2080242900c850805208052a5010ecc802608066f5007ee0806416df28000c0800025279f0080bc2dbd88016c0303f0001208001e700b01c800208005d10153c88090,
  0x8036050193f080cc08031db08b438807e0b4ecc00a2421cd800ae9353a4002e0800c5f108ba0804e081be35001314803c0801ecb003b6480fe0802f4d0220d080660206bc00060803701016fa88040b02d2800080801999000ce88010059418004208057e5004f44800608002ab0064c8801e08002691b2b8c800c03a164007808016f90af4dc808a08004fd12a3e080180d3c50033008000970800493026d9100ea080143306c6e483d20c97c8000c02b080000802a050003008007f70160d0800a08127f7001dc48068081cd29000c7c80420800029080003505886900480d5f08003c08003e500556080420801b65000d54805227fa38008c08001257828a080180388300040087b41500003080720eb70400060800b8d009b4080861e0ac4002e01b9d800b008002090ec4f880060800fb50019dc80a201bbc800f60867295000074808208028ed000c1880180800137123618864a06b1f4001e,
  0x44df5800400801021002388808c116150001c04cba80008082dc550000f88024a9cf6000104b438000021a6c5400427d09c8004608009eb021a2c8036080001d08001750990010030080564b0014a0804a087c6c100005c800608000bf03070080720810a2d001b7480180804813002ad480040800b152c9db48074082f9e700070483b203d5d80140080bb6d002c4883e80800607034b1880449983c000520806fe90008f480e607ac50001c1bff1800420896851000054800604cf98001808001b1080026b0788590002080f56b0001cc803aa934a0005a0800a3d0db1d480140800bb906580c802408096a90033ac801c150f9c001a0802273001250804829af4000a2080258d008fe4805a557458001608018710776f4803608009fdb855d0801a01f8f400f03625c4005a72ba38060a0f0a14003c080a079000384805008003d701b0bc801626f550009606132c001a,
  0x83d50700011c801e0343c0002e08855400089745c4003408001fd08002cf01e7450026081140b000da0800a0803f7900db0c8006080130714ef8080aa08158350009f4801213e088007608029a703159c802a08075bb003af8811402d2a004aa080038f004044810208606eb0000788008146eb8000608120c01e00cabc4006a872f58002c08768d9000040808a080f1fd0007fc80285c112c00aa0803cb500aec8803c097262d0000108094080013326fef88086653fd400a6157890005008001f3080047f023f51004801dde0000c0806d2b016fb8801c08185950001508074080011542ad98804c0800293006150803808011f500226080f47e1f980056080009508004930445fd028c080010d0373ec8002022eb004540800c8300595880c8080026902b9d8801c1b99000012080250100327c804a08054df00b55880340800d2d142860802c0802e9700257880fa01a8bc007a0352a00028080028d01fb308044,
  0x876ba90000dc80041676f400240800859001af4801e0800cf708068880020817585000524802a22cf7000462389ec0054080871f001c8c80de080017f009f6081344ca968009c122d40012a081085f0007d480143d555c002a7b9d1000b2080052fa0b2dc801208009490017e8800e4e3634013c08006cd0c93248582081ada3000690804808000d308003fd028bc1007808abea100003080206b15500004091338001e080ef9f0060e480320800119023dc8800c3d49b0003010fab00006080047f02feac80180250c400360800d030044c880600ac975b00000880cc080128f12e9b0811e08019cf024fb4820a08000974ab6e0805c08011a5317b288012080e1cb00247c801c0b33c4000c080260f000b048032080048b48e45081562dfa1c02f4021394005204ce78000e080006d020dc4807c02facc008c49fdd4008e313e90002c08009850612b8801c100008b081c008002,
  0x74275c006a0803bd70007f881b0081b09d0002e8807a08002ef00b944803c0828b8f000124803c02386c005a08015bb002090804e0b632c01b4350f04000e10000251a9990829a087be090000948034122d0c002a0800223051ba080428cfe4400240a59b4100000c801e080084104bfd8801408052c9001b70800608001f30a7c2480be0800097080017b475f69017608000652c1df4808a080191b005df880f608008f5020f0c803408107f900021c801e2c0268003e408cbc00ca080025f010f38803608002ef005ae480900995dc008c0802e0700083c801603541800ae026e8c000e1d7280004c082139d0000d880180802b6902cdd8801a550cc400520800b1501752080120844aa10002348024a9524c002c01f8bc00343ce2a4015c08000950afaac80780a4c6a900000c82a81821140078080c937008c84802208002b34439e8806608000a302052c807409b8340282186250004e,
  0x8019310012cc8072080002b0800859064ef10020080e5850047908004047e9800780349f80026080151f0307c480240caed69000004800a08032150028b08068c1bb2000a04f0da000560342dc00b8082e7b300060c80a808031210029f4816a37b920002e08284db00006c80a42f25a4005a031b58004cbf0b50000e085d0c00280800a9f04f6ec8042029a0000e08092c001cc08013ed008e9880ec08595fd0001f08190080ffa900153080fe080102b000e84803a08020290120c08044054aa8000408063ef00f3f08038682640003407a328004426b130003c058478002e0800b5d2bb4ec80e00801723000fd4800c0b665c00641d199c012e030f800382080069d129e0481ce0800449003c608002889eac000a02278800120f036c0012596280007a0800dd302df94800a09903b50000188014461f500010080359b046170801a,
  0x803c1f04c79880362d14ec0060080052f373f3480a80805c3300038c80642a36240006052d580024080004f080006503480100f80683b0002a08001af08003fd00fbcd01840803c35005bec81c408001018761e480784574b40028080120d0067d4800c08007b5042ffc807477410c00241211d400100810b250008348162080109d0435c08144080110b0270a8818c76cc20006c15a848016808021dd01bd38807408161470000b08006080871d00041c801208199cf0001a0801608001b10540cc807e080043f017778802c0800acf00496080060800fd30094fc81de086ed2b000138814c0803173004d80812008003a133dfc0801e7ba594006606cd18004640ac7c000222f108003a080062b00bacc8030085b7f300006c800c08290cf00012c80120800043080007f063379006ec5900c00220800aa97f0a888236080c17300031c804804255402a60385d0000a08025f9012aec804208001cd3766988024a27a1000ae,
  0x801393007238801817889800120808335000254801608002690387d88036080f79d0036e4800e02e550004808008ada0ba60802207cf5c0014080109d00a1ec80d6023b98001a080002f08000c720bd25007eb80618027c0800af309e660811808238210000f08080081a7370000d080040801645159b588012080d7db0004ec805a082e21d0002d080900800df3009cf081040810edd00083880244476e002da08000ad5e304480d40800c5f1641ec8046080125f02188880083bd508005808006fb4f4bc880ce08093d700fcd4803005fbfc003a080c635000ac8802a2249c400a20800e6b00c930800e0640cc009c080044977fda48018080f7bb00079c804c0804be900c00c808001b8fc00522cf91000129fdc5c005a080492b006168805601a87c005e080022d0b9c1082280802851001e6082d608001df01746c800c08030df016c5c801a2bccb80048887188002a3b61d401a20800011080005315c0c10014,
  0x805e490009d8803608002573fc27c800e1ef11000a00830f950002108018034aa0008a08aba3f00003c80020806b9f0049b880a00817ee1000198800c43aa90000e0f36d40010080229f00096c801a08001f703520080ea7bca6c00280810645000504841a4c44a8018e0872f670000ac805a08249800429e303c0046081cf0f00022880064c1d6c007410dd44004053eb6c01a0080038b14350c8112063570006e084d15f0003ec807807f1540004cf3c8400382e1414004c080199301692c800c0858b6d000054805637ecb0001e0d4adc007801df3c002e03a4e8001a1478b400120800469009e90802873a520011c0800a9904d0188058080588d01ab0880dab76b84018a080006103cbd0831e0800175080033700a795014a080327b01b120808c09c568045445c2a0004208028f7001974800e3ee9c000600251800024,
  0x7293c004a080068301fb98817408232c70000a080303ab140000c7e2138000a0801b9101020c8008080fe8f000164800a1fd85000660805a95005c948026084f4cb000058802402ab90004202658400d624c5a000cc78874800960800b3f13e03c869008001f30254dc8036080768500f8d081e008000537098308008336940000a0eb26c002608014cb168b20800c0953a8002a03568c002a08003d150b8e0803c0b3411500000880ae121c240004086529f00024c806c080127d03924c800e01be500018080032902c4e0802a036e84001822d55400120238a8002410007090060b08018080144d039680804c080e58b003a388096197b44005608086b3000d908046080264b07c56c80bc08529ff0000bc8082080843b0005b884520804325000644817e08000951d35f88062080010f05225c805413aaa4008a41ca08001c086cf7d0000308182a97794006a,
  0x800b8900a76c8288390cf4004608016690333a88020090aa4d00002880460fe1b400180800f4300174c801a0800d87844388812ac4ea5c0138443ff4011c07570c00d60314d0025e080438d004644811602f9a8001c081aff50000f0800c0800935015498801a63e09c002e0800047453b8880080800f2927f428802408032d106f2b0802201ba5c008c0c82833000004807808018a711ad348010080006b080014b02906500360577080078080021d0147d8804413b640001203a31c002a36d418001c080006708004a902331100180361e0003008000438c730080da080050b00703482140cdd3400fc37e2ac00d20800c25009d988296022fe400040800a7f2ffc648254031274004e08092f3005770800c08001c10282688006d50c8c001e361c3000a02123700014082f3990000c880043648c0009297705c0022c229380012070734000c,
  0x8090c10001d48006080011b024468802669938c007008002b34e18fc80a40803acd004a848048038c840220080e0f9002a0c815208005810045e081de050154002c29ec0c00103b27ac003208026c902924880a0084be05000078802c0825c2b0004f0824408002bd009438818e59827c00647d01fc003c080009d07ae14806c080494500a1048008082a331000b4480224ab4a00030080070988cd4080620811bc300010c802208007c9003cd8803e53b2c400120801e3d007498815cc864a003fc140c080090080277f0006c88018086b1f10001788004603a5000480c0900004a0800d3f00184480160800be102f940801292a81c00604b4014003c2dcf54004203eee0009e0808dad0004ac811820e8540126cf9fd8004e080002f08001611048d500840800fd30257ac80140814395000224801c08001251507d480bc75334c000601ae60005e08002ef00d6bc8020,
  0x805f09001d048012195f18000cd8a4d000060801d7b016b0c8062055de0004c080018592c8f8803c0806ac9008df0806c82a1a80024073ef000022f6aac007008005f34c338c8056495a60001008049e700e64081c803d77002fc08086b7002bb8857408001251f3fb0800208009f501a444800c57935c004c942f3c003008001c1017c94800608b5f550000308032192e9c0036080163d0015a0803c254308000c0838a07000190803006067000340800e211dcce88030080026b0093d880320800a81009c1480280801505087624800208002dd00f730801e0808d0d0002e4801608f236f00001880240800cb9007a40800e6664f400300808ba9002a44805a08001eb08006a3011d5100a83c484000640800137046278803608190a300041480480820635000144804203adb8003008004cd0039d8805a099539500000c80de080183706b14881701c09d8000a04458c00e635eef8000a,
  0x702a800bc08001b101bda080340800df3004938800225abb401aa148ca000fc093ba8015008048a10019e880d2080402500854c80f4080f847003864801208000290700f8800e3b4cd4003a080127d0213d88006130a04007a08029870202d8800a03339c004808006f100240c804208010af034020807a080bc1d000b2c8226431ca0004805ae7001c202e05c01ac093d923000014800cb1edac00340801bef001dac800e084227d0000b8803603b12c010c03cfb4011c16dfe40114a4725c002826898c0026080538f002a3880220804643000f0c8042080c51d002a90806e0807c0700fcc481f80d6ea4001e065318005267d514001404bb6c00044de6d4001e0819787001368800e150224039608087b300e3308030148b7000520913d400e00f6adc001cb53fa40026058c78002a0e2b8c0034,
  0xd47834005a1415d000140800139080051b015869000a0806593009ffc803e1587980276080085f0200d480766f9a2001f408003010800377024149001008010a500a8d88090080261503ffa8804e0801ef7031efc80bc050d7400460512880164080e4f5000530802808069b5008940808067cc400102082554d0000dc801813bd040028b05e0c00120800dbd5c68388038080457f0009e8800408563170000608020080621d020860835a09515c002e2fabd000360800665010c8c80240441e400420800a936e0fe8801a0f4cf402be080653900240881780801993002478802a0633e40002083f2750002e0814802c1f00014019bb8001604d6dc000c67c704001e0811f63002628802406306000440800ce300479880100800dc900ad5880b41ba6b000960d74fc00380217640046080011b0165a8802c0939ce700001083001c03f000a62198c40036,
  0x80c9af000138802008020ff020f088030080359900a538801e080265908b534801e0830b3b0001608034163b18002608010c1001774808403adcc003a0801a05047eb0801a085a1b7000274830c08023e3000674818a08000e9041070805c080013d080079d00fc5900040801387001110801e0806c730008c48026958928005808f95800080b075800ac100003b2ce2f0806e02586400940802e0300885c821c08004190073d480380800935197a5c801808002ef00b54c80960812f31001be8802e080068300b54480140411d4005e08004450f1d58803890b4580012080042703d0dc800a08007cf91200080668da5840032aec9d0004208005170378d4801601db20001208003373b9034853c4e785c00a802068c00fa08004c10045c0807e024b64001a08017e91c70f08190080188f26c1908122883f2400120249f80024021c40003a259e240006080013701e6c0804208001f7080030101875d006c,
  0x80108520d9d8810808146cf001bd8805608001df0b1f94800c08856a300013c801c0800b15704e148014020abc003a0802b55004ef08054080051500823880243000003ad4c40807e080079f16baa4803808000c1080010d038055008484719c0016080003d080015d049fe1006c0809575006918807408057a901076080220801ce102951480f2453fc803160acca4000e01af5000469c2244002068e19c01e008032f901438480ae09bba8036c157610003c08002810e0b28800a0702240008080316101c7a48010195f0c006c0868405000024803c29c364008409e04c100000c802455925400a43e1f440072b7e1f8000a16149c000e08006f100a91880100800b0329d8e880380803c0d0003c880d0080064d00607881f408b0e9f00002081180800ce30047d0804e27225c002a0818695001440800c080a5350002e880900801169002e0880420800fa1012dd480b408028130d1c6482180859c870000dc803a,
  0x80044f05a0d4807c080010d09edfc80d20805bf100d9388018054fa80008080115f002e18800c08000a30800151218471001217b93400463efd0000204ad04000103614a0007e080127d2dee4481aa080004703e670801e084289500030c803608016a900e058806e0800e8f001274807808050450022fc817a08003a102007880f00803dcf0012b883820813ddd0001a48192080618b0058e08012080006d1103dc800c066b0400021db120003c08015f7020ab880420806c97002b348028081af690000b48080080033d0d3d6c8066080d3550005c8801c058b9000420801d9501284c80a408001bb35eaa4809c12f39401f0080139f001eb48018514d4c00800801f390014ec803408001070b7144802408c593500003c80269902c0002808000c11a025080500217d0001622c98c028408e564001808001854d79bc805a080020b0e92d88042080454100037480640800eef00a2fc80ea0842ea10001f88038080013705fcc88268,
  0x22260400f00800d2d0033ac802a0803d730053808018082ede1000250817208006494c3cec804802cde40030083604300075c8006082d4f9000ab0806c8048b801680801a210267a881f208090b9007ecc81920381c000ba4279ec049e03f7500048080078d03b58080200801b050ff1c080180992c5f000010806008024c500065080047e9648000c01a6d0003e01c1e400240c4f240022088938001a0800b3f001fe4802a2261e0002803d1d000980800b230254608006081ce1900090480180801b6b0084ac800cd1222c00100800623ac632c80661d47e0005002ac40001c080089b08e1e880840800065077a00802607da8c000c2268bc000a0801855000be8809e081aec100008c815c6469c4012c0851da90000d4815a7c894800ec65b7b000bea5d7dc00621f14b00028080058f01f2608038a29190011408f7c80072,
  0xb20924012008150f70015348256080060d257b50805ca84a98000c08000c103f860800401eee8000208008a50085ac804608002ef2cca1880a208015c5000ef4809808038e100043c81960807115002c888002072ecc015608011c5008a88813c080eb9d006cc0806216663c006409ad04003e01ce080022093d21300000c801e0800d69004398805a080480b001794803208015111da320804c301c6800c808002d7981a4884384a4c2800460800955c825e4800c080041901260c80305544fc000206f80000880800a6100261080420329dc004e5b4850000808009f50646408028080003d2bde508014658948031e05893c000a72c8b8000c08003370085208020080078b0033a080640800ac18bd92880120800053080010f28ff8d001208020b90c9e70804808001b1008700808c08003050e8eb8801e08287b300008c801c080027728d70c804a0e792000100663c0001a023854006c,
  0x80017b02080880065622e4001e080db85000c60803008001b71fcf80807a08002f51dc06c8030028dec008e095df0005608006c52154448040080b983007e8480120800e870039c0800608007b5029e2c803e0800959016eb8801608306890006fc8012080094d0215e8802623d29c003c01c114010037dff400180f234c00240802b33000f84803201ab4800360806a4b005b0c8064212bd400020801b4f02855080640801343001e78801e08024af00173480c20800c8939fc58868e04bbc400d2080121f002e98806203dc34003a080085d00c4b080740801e01001028806c026050022c08091330055088002055f640012a66eb0005208000e943c0ec804ac9d1a8001c74f820003009d08000b60800223080098900757d002e0800ad9001de8800e0802a5f007714801c051d740008080c8e7005d048082acbb7000481935c00126336b940060080577d00e754802c,
  0xa33b48005401e390017a30a1c403320aa9a8002a0abcd400040801273164724806805aa1c004c08001b10e6bec806208008a5008330804c0463c80158119a3800a0080049d0089b8803074e0c8002a02a6b40006080028d036cd8808c08007570076f0810e0800b89031d848246080006508000950b4cf900a00800a6788f15883960803341001164802c080078d0f3bcc802a028e7000a8432ca000102328c0001e0a2b42500000c80540800133b8a34c802a01ed38000e08001a506a2c48006074f6000600198200034080bcab00382880981169c800cc0a3db000280352e000321259840034080003b08000a34f16f5000c06bd54008a08412550000788012083f1df00039c804a0fbe9000100802329054270800e0ac94c01a2570990012e08004930071e4802a0802ddf035bc0807608067df000cb4868c08142a900032c8004081d0230002c48006,
  0x4be8800120800a2100183c80ea080136702bdd0818213421c019c080467f0004748008137a7400181f303c003404b5f4015091f4c4010808001fd08002930191ad0006033810002c8c80280024080010d04fd3080fa0800aab020f1c801208002330f4938805003b4c80090080050902ac088082080094900b3dc800208111fb000590804e0283040060080a1e300028c81000816e070002ac8152082930025608003f1630894819437798c002208000a308006a101d77900c20803a6700a0348024071e34001608006ad007da0804807ca700030080112d41073082240800ac1002e2881a42b05a0000a84e28c00ce096dd0000a557a0c000813dbb4006c080f7bd00283c80d00808551000624805c0801bc500196483bad4858800100b5428004a04d5640028082268b0003248006080399100f07880020800191009ea480820806c83001fb0805637555c0046,
  0x805c770038ac80260802fdd0005c8802212bb74006848259403ea080001f534080802802eb300096080010705a924801e0803bff0024188044080220f001fc082680804c21038df08054080206501b618805cb076b00090b8805000884e336001080800259080028105061100080843400010080089f1e2d60802c0800c778f9ee8802ebaca8c000e08007e100ca7080f6080010d080024b10cc85003408002bd0279fc80023291980010023a48004212002400180821419000b4c804a080f40d0024d0801206ff040126d648600310043980003cd08ee80084080019103de00833208066c50003ec80460ec430000e04454c000a699a20002a08002ab08004e1007d950008080402100493c804227cd78001ed41f74001608003cb0197d0805c16e4580052c1bf84000e0800cb502b94880060800713057b2480540fb71c0018a8f0ec003405451c0042,
  0x789e340012080085969a0f8801409a7209000020803c08006cd13958880100803067050e98802650d9ac002aab5cf80012080ed110009948048080229102b1e48022080b27b001230800e59950400ca5e71c0001a1c613c001e02f3f000e4020e7800241b6ec0006c5e202800f69e30fc00882baed400f80801b05016d5480ac063e4c00e6080431f001eb8800a11b59c00420800371014dc080480801c7302d5d0800608d9e4034e031e7803124abe9c001e08001330f18d880200800fbb1304188012080df67006c3480220800071944e8080080804273000430804c063078001808005a70b8068805c0cf290008a04efa4001c084a4400440807dbd0016ac80180834df90006648084080f5170027a4804c080756b0003848122020648003c0800a850081b0804e080049d00ecfc805e7cf24800960a0bfc00c80eea9c0064,
  0xcb8674007a08003770e72308004044fb8001e0812739003114802a6c06d80054080735b000f3080a8080046924b7c0800808005e700325080fa0800a7b01ab4480442a906404380870a400ae07fc780070080079f06a698801841b458000c0800bcb02ea40804a080089b00a214801e08125990002b0800608012fd0082dc8076082405f000318803c0800c77003000805a0807faf00743480147cf85c0216164b480012091384007601d9b8001808005cb22bd68803012d7e800140801b9d001450801c09ac659000018800228227400160811ff9000138806e0a778c00fa0deee8000808055b7007e6880224e9e640012080009508000a71d8c8100e4355458040417ba300004080218500d33880a83a3c98003228000054a79ec802a7c4620001e0801051000fd480280c8ea4002a08001af3a6d40801407c6b8004c0800011232800800c05dfa804fe,
  0x802cb3007a50808817f760000c0806fe9014208802c193af000041f01880018080540d00067881100802ec1002fd8805e042cb4007a0801091001748803a2a9ffc0380c6664c01e0080e1b500180480f6a40038012005654800160800329044bec804a021d480042080226301366480160241c8000c0800529005040801a7e2c8c005806413400ae0817a53000180800c080213501f698803002da38002a0831240018080dd23000d8c805c4ac914012a7def68002008002a10cc308805206531c00980804ccd0076b480ea0800b7b02c1d08004080009d487428808c03afd00034141438002408000a3211ec08050082603b0000a080160800bb906d9ec806002733c0204080019917f25c81a40324e4002c02aa84002419471400d80800cb5047dec8078080271900b20c809608d478035e9748440014233a940028,
  0x80023b00f6c8821408683db0001e081ee0804c150019c4847e08005d5080089f002899004e080006b08000a70cf7bd00060801db70391e08002080045d2bb95c804608004a9349950803208037f300071c8034080050308006070081cd001e246a6800020801475017dd48042080061f02c740803c0800233008458801c45bdf00002081d11d0017fc8048080100f00100c80160808d9b000db0805408002ab011a7880320800b1b00551c806608006a33d2d188048080045500a6d8800601b784000a2fede800843780c0008c04f26800581c9188005607f4b400648d8bd4024e080021d014638800a080f4af0005f4801a080038f078820802288215c001a0804ded00192880280807d390002588020080de9d0004e880164f2e4c006208bb58002e232974023c9c721400de08009551c278880880800dab00a12881c4080006b33ab80808e080038f0b847c801403f92c003413566c0062619930003a100001108000a769db9d00b6,
  0x8590b0008c080010f080022d05928901000800c07133d88801eca4b740066082214d0000f080120c9264002a0de918004e08101f50047dc801808040f9003d4480500849d6b0000ac802805018400501e13e4001208482ef0003e8801c0d0e6000140800463710948803c0c6f4000700547e0002601e6dc000a2b6c80000e07f7a400c40197f400e0809a64007075465c014a08003cb01d688853c020d10018a04fd340032b0fdb800220800d0301c0748012080002f0c99f080c80e90c000040bd3d8004a1331e4001013116c0054080008909dbcc800c080017520c13c80028531c000280801777123210801203753c00080800bb901b214805483c8940024080abc007008554e30002948050080001310c30480460560400020030080007e0803e290085e48066396ef8003408043390006308164,
  0x5b5d68010e0c3dbc00541259ac003e01b878003a0800dc7036c3c801a080059501627080225e15a4001e0815bdb002250809c0dfb1800ae0803f370012548020072f4c003c023d34000a080011900ef10800c38e03800500802bf9001778804c47eec000ce064d24003c08072fd0162bc8280080134f17534480c60292e004d40529f800420801633119394801a038a40008e1521cc000c08005b300587480600802afb014244800ed085f00006043724001801aac4003a03f00000607f4340005604ad8c008208001bb08002f9008911000ec7834c002a080083f002120803a84039c005c080048b0e6f3c80047107fc0044dbcc74001e12c6e800ca080048100606c80500815d63001c6480580411e400020800a6f00ae40838e0800e8f01e684816406b31400d2ba9b680252081701500121480b2,
  0x8012bf1cdf948008080009d080058102546d000a08002a5133380804808005db11a0908014151d48002207026c003801d9bc020e0800c6d0776288002748f7c000a080064d0037e080440570580022080010101c224803c0940a4000602f0d0003208099fb00c724813ebe9af003160fd6140006080008b19d89880180312d8004a3447a40016080080f09b83883020813a81003904805808004eb02922c80560801a690059688054080c6650021808076080179f0235148080089cb4008e08003f5009a38813a10000ef0138a480460834721000048806e080678500029c803a1100880066045c6c00380801ab913a95c80f0024004002808047830040ec8014aa10f400122790d0005208005fb270e348044039fdc007c08001c10151a48026080edc500140081d40800175016ee8838a0820d47000574802208038b7003900808c080017b124a3880340800f5b1312808044082ef330001788010,
  0x802159082f30801212ae940018080061f18481c80360436300066080cf4d0041b4804681940800aa13ba3c003a344b50001a086e54500002c800603d6d0006c0804333008b18800640cf0c004008007cd027954808c534dcc000a03c84000720800e090b1f3c8050724864012408059e90020f482600804e350009348150be759c016c0992f5900000c800201edd8007608051110014f48006080146f0de840811a080629b00210c80b484fb34010808011a706ecac80ea080076d14fc40807207163400440812a99000104801207c9f00018045e80000c0615e8001808001e700d6188016080023b00b2d480300800a6100a2248074080152b000b2481a8080babf001c8c85062380b80006080594d00049c802a1c2ea8004683a77400620801b05000cf8806c136760001808027b3004d90805a08019cf038b548070080b6b100069c8008037c040034,
  0x827c0d00017880960800071080055702f71500102ad83c001e0801181170f408032080021d024fc480ba080183b001768804208015f700e7f48012080008338e5408010a71c6000123d91ac0012080079f035598801228dcf4003c262f740042080564d002958817c0ba1c001e408009891811e8801e08003a13295d48048080277f00f474801e08926930000f0817a56f42400b60802b6d013790822008001d30909f0801a0800d7916e2fc802208008831023d880d808000710336a880a84c61b8003220668c0064080173300b2a4800e0815127000970802840e5400026084509500008c8066083940f0005f88078044708001c080045507b480803e1d519c001e1e3d2800660bac640018db33440004080011b018f3c802610826800360809c670002548006080008b08000df02ad0100d601aae40150080460900d3a4817a080045d03a14083060cb04c00f02049fc002002a85c0012,
  0x13aef000423bb5c40172080708700dba883fc66075000260206740024145004000a02e188000e082592100009480460801d210018c080b60b7e8c0022046e90000c0806ee30016f8801e4dfae4001e036d8000181c3410009c08023f304201880080a6a60500000880183fefd8000c05f6c0004667836c00a4080043f0038fc8036080006b82c48080100810631001260803e03b2040004080031d0b036480561a2bb0001235fb54007802f914014208001d31018c880020af63400600801e9502fedc82460804243000a288168080080f05912883ae08008e90027048010170d24005c0800b8d042694808e05d3d80020080035b0066688040b2501800060800fbb022b54804a3aad28002e9b72ac00360802fdb008100807802ef5000060f705c005412e73c000c0379740002084f507000040803c,
  0x1c9f800bc080011b017e0080be08082f100108c81640801ce10038e480a0080092504fbcc836c08001cd080080500972d01680d21a4006201a4700088080083f4779008024656328000c08e7a0000808058b50007d081020794840036081ea9d0000e0802802d8d00066052f8c009e08124b5001da88006026bac002468a3a400060889a0b00002880ca080457d03150c818834e1b400a071874c003c037ecc00681e2bcc00661ba5d0003a0800119060c54804a192cf80168080115f0080c88376632274016a0800cb9019c5880040800d8d0034b080184a44e00036080351d0005f48044081ad5f001d2480543fb78c000a433290004e02cd9c0002080018d01573080720e534c0010081c4270011f4803c0806f17002f34809008064850053048014a2af64003c0cafdc00460716e800140bb2a0006442b9e80014,
  0x51cdc003608001cf101c3080343213d8002a088371f000054801208016ed192d508108080799300210080a83c7830029008004eb0184f080841c617800be74b8b4006e0800be9004e70804808005770093e0803c0800c6107e998801008001af06b208804a08063c10002b4808208001750331b0808a08025190022ec80a208047dd0049c880c8080011b0800269010ef9004e08050ef000514805a0890b650000288030080abf10001e88028b0080800680811c1d0017a880520293f400ce087e5d500011884e40866b87000090802404642800660806c550004748026080160707d35080520800773024c0c8002025bf8002e01e6b4000e182530002a92dfdc001c080df1f0002dc80146a57e4008208006a10060788020569f38007e0809a6100715c80b2080005308000a70545e940740dfe1000360956e400484389c4003602513800540801c2b02716080100800af11203c0800608002811ae014801e,
  0x80010d0216d880200817dfd000a58800c21b440007e126e5c01c0db894c01a6023bb8025808000b52856b880be6d581c0032068fd8004608029bf04437c800207be38000c080398b0011c0806004ad80001608018670bd06c80a20b39d000080800071046d0080760fb964003e095a5800062c4d9c0028080009505a60c803c08007f700adc480c20806631000a4080b20c939c0174080146f00521480320827427000070801e1c31a405dc37ddac003404131c00ba631140000e340c0c004008000b30514ec800608003fb004ea8800e0800f310083448034080099b22a04c815608080d7000288806003acf8000e02834c006c4c014400340800bcf00d6bc800230902800240801127002a80805808001a3c2d690807208008db30b76c801a08000fb0739588066080258d00cf448130081ea6f00009c808608001e708002f902f68100a0787ec00272,
  0x211ee800d209e0b99000014800a080032956dab080480800067080055d0622e1048608011fb25c77c808a529ec0006608004bd003b4c80442bc05400222ca40800200800c9d0c7468802e0800529068b14801408007b500957480042c2fd400560800ac108fc50804808147a100062080060321c400240cdb34001042bf94001e0843b3d0000f080146802b8001e0800745c0407c80cc3665d4004c19d82c011689f8d00100082b6fd00015083840808c1d00bd188008406f8800580800067080022311050900180802159001908803208121cd00010c8018227804004637ff9801b273be6c001e081e83f000088806c08007f700e7e0801e070d8c003c2960bc00220801a3f06b68881320800fd10f7bfc803c0800581018eac81080803a03001b0c807803051c00500800f4f00ad14816608002770059a080080800067080009d1391b1005a08053ef00251c806c08268ab000b9c8004080bedb001ca48012,
  0x6f47b8006008000c5045858807a069ae400760e7b58007808001af390378806608000e3080010d038de5003808010870fdd6c80365f26000024081fb0b00135880220e6a840020060d0400e230b3d000860803d37001b5c8082020be0001a0800e5901214c811a08002e301109880fa83f76c005002635c0084dbf73c005e05586000200801537001d60806480b5d8003e24b7bc003001aa7c0070ce0fc4004e08005650030c085c058834000a606ccfc002408051cb000bdc80140813bdf00029c802e0adb38002602d5840006923170003a3c750c00020635c8000608003f10da1ec802a08015f700405880160802add00450c80060804b6501d4c080da04a66c0046083d93f000600826c0fc9f8002a08000e9014c6c800a4626c0000c81f2580032024fec001c08002dd02f184801e08007510820508014,
  0x4186800ba080161b01803c80c808037df004e4c8018080080500388c80b402c03c00d21d0c08029a7d49c4014a320fb0002e02690400080d4f2c001017d42c002c0803acd00df4c803a08085a5008c288036cc8604001808011c317790c802a1700e80008080b3f9006998800c080191b072100813e080878f00c99481fe06f1e800240800b2301f9c0800a0ca94400320800a812bd8288028080002b0547f8801e022ee400260b6e70006608018550b915c805e080034700dfc880060d9adc006208009350135c880760800ffb1398cc804808008510302c4805a080149f0476b8803c08001bb07bf90802408025d9023178801e1113e4002a05c418008a080019901392c800208001eb021200802820ffd000eaace90c013e64b7e0002008006f1002ae080580abed005c4036618000208687670000dc803a080e197000bd0803e7ed754005e,
  0xa8fa900148b11b60007a0800727020f8c8046035b20000c08123dd000288801e0efae40008afaaf40042083311b0000e8811a0800c9d0017d4803c275614009a08037ab00085880a4083fe4b0003b08052082a2a50000b48066080c839001ce080120899b7700003c807a080036d00d858837808008bf007e6881a208111a30005348036031de80056080027700596c801e08ee96900004080340801609014988801e0843e4700021c800e0822f3700010080427f3a3c007c07671c006808019ab003cf480b401f09c02e0080042d0052d4809002c5bc0020080038f02c61480300589cc004608000df08001a50276c1000e060fac000a0802d89000c90804279eda4001a026758014e080005308001750907ed000c080068500d7dc800e8376c8005808004fd08006cd0033d9037205a36c00141849240036088eb1900002080460801f510131f4800e08008f5003298801c08001cf05e38080541634b80030,
  0x81b0770000908008333d60003a2a312c0032368ff8001c080018d66bf10802a11d7bc0008088b1ef00001c80f00803bb7000544801622f1a000663eb62c00e60802467001af88058080320900a93880aa0bc78c00d608030fd08ec98811c0943600016080110500189c809e07f49800227353e400e40802615000b7c843a0206f8004e11d5b4010c08032ed05ba64806608039eb020aa88026837e3c004809c89c7000014801202f25800169a293c004808018d701cd9480320822741000ba8803008044f900228880b4351b5000f008d78a300005080480d0fa000a80801e2b0028f0810c04483800140801c450008b0802808006495ca9c0802c01b9c8003a080001f0738fc803608002090f4968804e0229ec000608001990344a0804a08da0a500002c80100794040506080189d02ca208028080013307f3b08056080075109e5fc8034789da400e6,
  0x37f5cc00026eb8880034080007f263cd0807e0806c19012c2480ba0c5dc000120900055000024802608006df024c7080040823cb10001088078081d9510003a8801a0441c4005e081a85d000198806015fd38021208240730001cc80783c1edc00164d04a8001e10074c001292e48800540898177000060800e080144d0017ec8004105d2c00260800d8d03b0b0821a85a664025ad0f228000c61a570000608026ef005254806a0800125016650801e47c2ec00120801b830016b0805008002f508003cb00e05100343e0838009e08001fd065e7c801256aec800f403de600170081fdb900020081b6080263b0218a48090123fec002e0800fad00c1988026080059f56da94805ec8ea7000609138f000aa08148ff002da480228cb69800482553a8003c04c2f002a80800097035ea080360b6794021c600484005e080000727de008048,
  0x574e8001008002810144d880e0080377f005278801c02a93001be03880400e24b2d300018080025906f30080240801cb501e948800608000bf080015b16cf7500aa06fd88032e454ac40144080095f2521bc8050080325d005c2c80660804627006ce88018cf9a78002808133010002b8809c01bf30005a0801a3f0100a4803608b3e9900009080264b6c440012157340000a01c4940102c40de8005008001cd020408800401a100004e0231cc00140800cbb01d68c800c1e865c001208000e5080015d23500100541bdcb800060806bef00256c801e080017f01e370802a3b9404003008001f72ec82c802a032f6800b4c7b76000a8083136d00005080dc080a4ad00034881761c44dc04b008022630d880c813e9f601000120e5c540016080026b276a808006034e240018082991b0000e4809c080007103039c80065a6f0000263df594004c,
  0xdb6ab0033008007270060f08014080658f0010a8802e8490e4000827a234004824ed44002409718f500001480fc0890d4017401ffc4001c083c329000054800c4b53f4008cd02d04001c0ad514001a025e50004c08180cb0004f880ba08001eb3aefe480c81f525c017e02c6b8018ebd7324000c086bcd50000ac80300801163007e7c804622bac80026caf064002208028130010c8805a086a2a100008480329f4cd0002e0fbc1c00021474900022081b271001b54800e08475bb00013080f408030e50035b8816808008ef004f9881ce565f140242022e380012092c793000014800a08003970e556080480806f5301cfb08032798f1c005a080405d000ae8809c080023b00c280802a03325c00123750e8004601d6ac0024c236640008080082301717c80100197dc001e080481d00a998815e08005b321b1c48042,
  0x53f2a000840829dcd000368803a080139303681c84a6080149f009358810e0b07d4017a08005cb296b8880101000089242988801e08008c30022a480240e4f840012197b80001808091bd0018f0802a08006d3004dc48012080032b0ecd48808c55b640004808008ef00277080040800515010b78806610110c001e0dec60005403ff78006c080050352d52081a608000970532c4809601dbe8004e177a540024080191b000c4c801e08ba86b00003880c4469680003c7fec78005401bd20025440721801020e776400168dba78016e08000c57800b4807208012fd01d3b8809c0873f2b0000f0801e3da0f400120800ae5001e90803e08020ab0088cc802a08029d5003320806008005d100c6a0808808007450d4a9081e6080067924570c812208080f500028081241fddd8002608ba205000014803aba5d78000e01f28c000c0804c670397ac808820cf4c0192,
  0x800a81002744803c02c3b400062d669800220800515013674800c048a8c002cd9b8ec00280800067080009706ab3d001e08016af078948804808001eb17cc58806e08141f5001f7c80a8084f34f00025480f0081e63d0002cc800a0800a390bd348802c0800acf322a20801e080366100b294800603693800460804879000414803cc31f7400980800ab588af5480f00801d75001e14805808229eb00018c806e08002ef006f08802473b050007806be00015a08000df19aab480961e94200020080009708000b501e22100700802abb001500830008000c708001a507c5010132080022d04362c81ec40266c00080238f4002a228620002202f7cc003c3bc5ec007409d10c001808225c006c080079d014e6c808a0800175080045500dca101480b637000c808000950314808034022038000c0f1800000606056400c011e3ec0026080348106936880700214f800020807a590008a48012,
  0x77884030c08515530000c481bc080150b0061848190080c22f0083ac80726717a8002a01e09c004e08000bf08eb18800c0808d23006480800e175ae400a20800139080013d029ea100520802897002a848032080069d05a9e8800c01a200001e0803fcd004e64806a134f70005a0800b5d002b5c801e080009d0b7c00803008001eb00c060805a080d7450071c4803e080004f0c5cb082e2061d0c009a080597b002d4883d4080120d010b508082080c7ff000a5c804803d43400c83cbac4000408013ed04bdbc80020805ae500e1a08012048d1c006a062ce8001a0800aed30361c80820889f390000f081ca0862f5f00014c801008000ad034f8c806008067310113dc8020080810d001654801601e270001408001bb0437c8801c069db000020808acb00173c804c08639e900003c8012080001108001c923ecb1006e750c2c00ac08007d3375e4c80e0535f9c00c67a8b5000be0801855003b7c81ec080026b025ac482d8,
  0x948028007c0800125017970814c08017e90c1e88818c1934800028080040725f350801808001fd012900802c08000b503e1c880280c99480006087992b000024804208003a93e0c88804837dd78003c08001cd08005fb0096c10026c9101c002808000ef08002cf033c85003e080c47300243880960802c9f005d64800c0800b1b4680f4801cd15cec002a080085900a6088006084167b000384805a0809a5700043880120803703000e7c805408014e702640c801e01c0b0010a082521100007480c0033d9c009a382b1801b80816e9b00059882200345d802f403e1f000240807bef0017e88002532214006c0803af300161c808e0800e715060d0801401fa48005a0800b03044c448058080013d353cac8002400d20001c08006df018498803632df9c001208ac480024db0030000c35266800aa080033b034d3c8078a71c1400360830b9f0000688018085929d00003880c410b2d0019a,
  0x8043b5007588801c081714f000ff0804a08008e90036a48118082d7ab0009cc80922076c801ce0800bfb00394c801008059f5000c3c8036080a3c700510080a23d23fc00120800a7503a3388006080277700a8cc80203d3114000a081ca15000258803c346d4000960802b6d01b15c806e0a31d800cc08000a708000c717eae1001c049ba80002204764001c5d2094002002429c004016908c00320d557800c40803cc706420081f402873800b20800f0b0be6d481fa0804645001340812608a8b4023208000c502b9b08056080078b027614800a0803833024810800c080102b08c448809e087f0570000dc808a0803607000818807e3053bc002e0816ec50011d080188a01e00036230b14005a08006bb009540802c9dae88004c081c5ad0014108014080023b039188802239a68c003008024f700567c8008452d5c002a0800647003ca0806c08210350003c8829a08a3c9d00001c83f6,
  0x4f9a18011808000950f6378818c080c4eb0004808014080ec21000328800a080009d08000df04692d001a08018a710eeb0808a05014c00a6080085f002370817c0802d6101419881320804efb0102ac824c01b8e4004c0af944001a688b70003a2689740024032394001e080020900f678800e0bd1fc007c04632c012c084494d0001ec80060801ead0c7f80802009de4000b4080013907b638808408005d10ae7308084850e68006465a30000e6199214007c080033d04182c82a8072f440010081a9ed000444800608044db016bc0800e447b1400185f7b9c000c088668300008c80660800a7f001c1080d004f830002a08009ef3ca4dc816a0800445009d4881260800c775296f4835420e2d4003a0800067080019153166100420800d8d0a0e0c801408012b9017bfc800a3d9ce000366216cc00920864ff900025080580801c450016e08020033ee0002204ca64004a,
  0x9320c03e80800ce500147c8044504b14000c0800b51006b14802e080028d09a980801401bbc8001e20f944001608003fd0042908050080285b0bd470803c080065303ba88800403c570003002ce5000120806221003d2c80200845bcb0001c4803a080944b000f788048080160f00703880268b9e440054080fe09003484807616234800260802bcd01e5b480160809e51008df0802608002bd005e4c80702dbc94001e045798007aa5a61c005a0373a000400800097ac7b2083200a6760016e7a2cdc0102080005904030080ba02fe9c011a080177b000a28801c0491a00090989a00009608002b303c68481e801aa04001203fb20005a02dc8c0016078000001e080017b080019100af15006607a95800060bcc3400480801e8f08b86c8002229ee800160831c2d00039c80420cded8006c09ab9000a20801709055d348062,
  0x80004308001bb07ea610198083b89f000050805408000b5013a1880400800713003fd88002788cb400282b005c001e0800f4f3b0628802a06c8c4007e08096d3000c78804808004d564d4a8800c0801c2b11a840800209060a900002c8046627f30003c386538001402f8900028080088318edc080180cca50006608009eb1811f4803c081e1990004ec800c0800c950a5c84809c22d2d4000208136c90000c8826407147003121c075400660490c0001c080020b08d648802a08004b100c954800cb6945400440629bc0064080163d0183e4811c15668c007e1dc33800340803bff0109b08020080c23f0004f080040823b61001188802c080035500be7080280a2fc000120800dd304e714800c2415fc000c08018770451a4800602fb200012080006108000ad32b70500360273f0023008071690016f08124080015d0dfb7880ce082053300017c805a0800abd024ab881240338d00122,
  0x9a3f3b000010800a08004270b77bc809c080149f02333480501e817400300e867c001608000d3080024b0af489002c08018fd01a5c08010037aa00002060c8c004c4a7f240024080016101088480780abd57f00000c8006109140000c251da8002008009550030f88022749de4002433617400320806f61009568804608064a3000ccc807e08005114f98908480743cd0044c09d1d4b00000880a801b4180052080276b02553c802a53a69000060800eb703fa5c800805707c009608011150c291880187be7f8003a080052700f3fc80c20808a350017e08004061ae80038c235d8000a0802507007a4c804a080181300b800804c0545b8000606c1ec001408007d30a963c800a8ef9e000a809eaf0005094307000100328b00056080df550065a4802808014e3002a6c80bc08dee401441712e4047ab4982001380801835000af08048,
  0x41f1d4001e0803edb00c7f080067eec4400400802ff50138b481760806785000cc8811e053bd400c8086955700013c801c0806a930089ac80260f8bd80004024a800008080229f09ead080c40800049080007f08d8b90002186bcc000a083db5f0000f0805a88ea8c00300552cc001e050880002c08cff800ba08016e500343c861e082c345000058803c0818067000d00800408007734f2228800651a7940012938778003c15a050003c1876980116080531d0123a48012d87b580016053d540012085121d0000a88072081cc1b0001d480c0789bac007808013570144cc8006080410b0008e880325ecbbc004e080030144b5e8802a080040fb2370c80522ec86000206345a000040820eb7000c48803e409bc4004e022a80000661af8c004010752c00f20800a8106fef081ce08002ef1a1aac865a4c2f40003c71f258009c,
  0x2bdf4002a07f050000608dc3c000e080930b00f908802e0eeac400fc034b8400da024da001900800167027a8081b208213c036c077f8c00ca08000df011670802a08981df00009c80480808f71002dcc803c02a7bc007ed470d800fe026e6401480985bd90000248008080048108008db003d7d000c0800e753bf80c800a08022e100531080080800709042b80801e08069290004248046055c08002a08019491082348044019ab4001e231220003c4782b800340800a63004bc080420805315000a74806e08021e50009e0808801b750022e0800871b6955c809c09fa98f00000c80c008005170800599003805002c73f62400240800b9b00957480580801945075624801a08001bb02a8f88072251d9404620803b8900389080460800f673515c4800e08556d30000588006082ba450000648064080c39d0005dc803008139130004a480140874ac0048279e440136080364d022dd080c2,
  0x802ecd020fd8807601ac7c00840216b4000e08008bf0020d880600811791000e18801e08007d31e2354802e03642000e00573e0016c0800277197bf8802a0802aeb03e81480020806809005350801c08004271a69b8802a0ba1a400500800be105471c8052080010f1910a0801e03d2cc000e0f1988001e1cabb400a20801aab022178818409030000848853d8001e0800a93986afc800e0b9c60001c45cbb8007a04e52c004e08006170570b881d40800b1b0023f083ea1029ec0264069c5c004602c028000e0518840034081500d000384802c059e940004086a5b5000204800e0804a450015588052080028102f30480180f858c003e0802b3d0005c881a20f7434002a08001a300aaa0802c100003b0b2a78c054080327500d5a08064080115f144a68802a080f8810022ec8008cd1ad4006a2678a0005462c568001401e9d00016,
  0x80f265001810804608000c147bb848276080123100e26882b210d31c0032087c525000050806612773c000c080031d0091cc8004085d84b00027c803852c6cc003a31fbc0011099ae2001ea142104020608925d9000040802402d418000c080004f036ce0c02a081dd050019ac802875345c001e41d00000a804f650000e48a9fc006c0800b23058184804608089b30003f0801e0806b4100cd5c8314080043f018de48154080e9b900012c80500800b934c23a4800c17ad4c001c6070d400c04df4e400840610a4010e0cc2700104bb1ee80294c998e0002e08035c300fce4800808005b34b3704805e0804f63037d288006080dd6f0020dc804a08025930106d8807e088f3400041f57a40006080169304fde8801a68b6e4005e0d5fa8001412dcf000cc080a56d000968815a083050500093c81ee0800779005128823208009710cf294806e,
  0x8cb248003c5f8e30000c080006d080063d023869011608002c508003010062fd003cd6ed54036416683c01a408008f90cc9cc8302cc31a000105ba280000608368ab00012c80620800e9b002b1080480819939000460801808024670115708024080161b002b48804810725800b2080015d27b244804402e57400103ae03c001a0800d3d00336880540801b2301d2d0802e064e9c00300ad97c00a4026aa4001c0800199021ad4800e0b35b80094128b500012450f9c0036080042714d960803808006f1025030806408011c50056b8823c09f532b00001080465af09c014013b674010c8c8f5c000c26832c0042180ff002ee0801763217ac4816ab789000018028d50003008004550b8e50806c080026500bf688022382bfc0014082dd67000644801c01e5c4000808007bba38d9c809629e618004e08f4dc00220805e130006d88044,
  0x800f29001ac0801608034d307821c80726927f002ba168c74008a081f4ed000cf88468369448001608012b500524480141cfd540004218034000e0702a0001008058d50006c08080083106700034080a046ae8000f6082bf150006fc8014085efeb00002c800608f5a0000408003c700e868803e0801877023f8c81360801cb71b9bd0803608028db017d3c804a08008412e55b080180263c00012080aa1500332c80125f19b80004086244f000030804e1cd34c001856d57c000607e0180030082d73300091882369f817c02b00800959011f4c81dc0801273029e1c802e08007ed00a00881c21d75dc006e08099d7000a88803c554200006008005570bc0c0800c3c36c8003a06de0c006229ce10006a08a54ff00006c8018080059500c57c8158080094901355c803a08013c3026a48804a0ca5ec002819464c001a0806b9f000d70805208000c109dc148012,
  0x268a800420fa54400340800fa300288c8008080010f0cdcf48084020ecc0004082738b000a5c802c0fb49400fc09c57fd00001481c20781b80048850a08001e4c7b94000a0bb278005a08001370e709c8012080011901bf30804a0800b290375d480102ce05c001208005ad068fe8803c080a0fd000de0808449a0e8003c08000479688e0804e08002dd40b36c80e608066e3006178806a2a396c037e22cb18003805666803fc080430f001640804608004ff0a58c48030081923700165c8012080122308d270803e086142100010c802a0808fb30107e0801e0802a73045874809c08349010001f480c008a65c000c08088eb00f05c802408003d101eb54804684eb8000149e36f800043baed000060818af700021c80303932ac002a0801025255d50808408005b304f4588026d837f4003027d78400220384d8007e08a86e300002480380800eb100109c8036,
  0x1cfb000420805683004b9c80080300bc0042085614d000088800a0802e3300690c800208021970050008084161ab8008403af3000c6080108702f164804c08002e7165d44800e114f500058080001f08000f147c701005a07595401ac0f937c000c0fed4400760800f4712f7b0801808000c10b22c0800c79fcc8009c080179b05f91080f20929bc00dc08003a10112a481ec0802eeb01965c80c208ec16b00003881a40865700048080006723cc60801c08028bd01e768804a04460c00162a5b380012044b5c004e0800013245b0880f2080201b0033648012080202d02b1608084079438004c682ec0010a02b06c0040082fdf10002ac8024083743500045c8032080e07b00070080220800923008b8c8060249804001e22cec0012c3666d8008a4941e4003808004d5262fc481a808007cf07a49c807a08062270005e0810042cde001b0080003d08002091b6cc1017c,
  0x805ebb000cd880300800fd101a628801e023cf40092023a38002808002571190e88072080059902e59c81f207512000080800da3056e9080a208014cb16a9cc80480830229000a6c800c01ad140064bb1f1c0012080bee7002ad88008080007104076880300800b6500171880820f843c00aa0845a430000b0809a0800dbd01434c80aa080051b23fa08843806ec4800120920ae5000014803427bcc4003c5c3dcc000c0802bf3026f9480300d146c00080aae9c005e081123f00015080ce5295f4001e56d9980004bcb1d0005008011ef0024d0801c368e08003e0d8944004ca1d2f400120800d2b1a9e8080d403455801d808070790102a8819a08887410000ac806402df0c00a8080020b022b3c800c05253c0024cb9d54008408024dd00ddf4800208030a9012650800c1e9ea8000a025704019a080021d080035f031a3104e6080047f477e2c800a,
  0x80358f05cf208028080005314d2d0851608063b300213c80060800509008fe8801e0800d3d03519c80140801a3f12ae4480e46869d40004080204d002064802a080017f183ff0806e67aef400180800dd50a0394806408013190015fc800608004074eddd0802408008a50a1ce8800e080630d0021948154084cdcb00009c805608097b1003868800a080006b0be53c80860461380004be053000020800bdd0931fc803a08001c110ca58800c08d900000e023af4006c080d2170028ac8010441edc00e008001c9014cd4831e08070e5000230816804d26000cc92d098040e08030e5002d4c801c02826c000e01acd800300ed3680078080021d0d37c88052d48e0c002401d1b4000c08025730c282c803e029e8800280809271000888801208013ff002334802a080000bac4880803608006497f4e44800c0801885019f14805a08008ad0aa5c880120800871004fd48054349fec0066a4e5f0003c,
  0x8041bd000c7080fa067bb4003e080396b0355c080040807eeb0009a880146ccfb0001c0801b5506d488800208a4f170000c4803c1baf54004003e9ac001e2ad4a000200829eb10000a08096080197916b91c802a08005e716b9e0800c080110b0016b880460801ec5000b948032081a7a90004488088052b48000eb22af40090080030108007db004b2d00820245e800380800223089ea8802e51345c00e608043e10034d085042627c802c402ffe0009c0f3da8007008001610163c88014080184d00776080220801139080ff48014080993d004a5481b608000d3080083f0136b90028021d380006080020b0089f4801830ce94001a0810f3f00143880340800481d25be0802615802c0016080f21b0025f88030052c0800200bdd5800585c93b8001e100002f381a2c800c0824ac900012c801808009ef02f8ec808a0800fad033b4080060816fc0032080080500fdd080c43341e80134,
  0x7bfe400540806a3701fc14802c01a134005a08012df128d288006080e3510061cc8018317e6c008202db280002308e54005a090da0004e2e2b8c002ac679d0001808033a10040c08036080a3a500052c8012021bb000820801bc504491c80544eef4c00c82199bc00b820f9c4052a0333b000d05e86f0004202bdac00145077dc001809718400060800b230033e8805408c200000c080160f0016a8800a080085db50d4c806608d73cb000018800c08004430d3470809c0199380014038ef0000a10fbe40012081950700085880380a30e8b0000088018080b791000418803c0800e7d00454080428c0d8c002e0695a0009e08811ab00001c84f236fac0004c8ab80802ee080010702010c8020579d7c00160802a6b06b8e0803608000bf080014b01f4950060275f04009c02934c001808fbdd1000024800e,
  0x12fa38000667670400623dbbf8001608001eb00fe4c803c08335510008ac80b6080e7e9000f9880061b73cc0246080280702ea9084f6080471700dd7c81ee88ed880006080013d09d274801608043270053d0801a1c6fdc00240800a3d009b44801010fa7c008008013070d2754802e02e6c8001808020ef053238807e08024f7050004800608021b3006ea0800c08015050045188024081961f0000c0800e08755290000a480f0c58ffc000a08005cb00e730801208038410004ec800c082ec2b0008c48030072b64005a08014a10328208018071b5000323f5bfc0028060a14002c0800ae504c28c801e0621b800401b6a3802fa0806c5901bf24809608da185000048812009a5a80008ae3e68043c080006b080009d192601003233dd2400b406b8c40054080092b1602d48054021974001011013c002a08000c7c5dff0801e2065d4002008113590011ec8034,
  0x80012507e788800608034f105b5ac805e0a72e0006e081c6df0001b480061697d800180802a83030f58810092d078002c0803ec5001b5080a608080770001bc8522080a4c30091e0824e0805093026b3480225d1a4000320801eef04e6ac80dc08001f7080056500f51d007a3e1710000613fdbc00180df234003a0ece8000060800151015e94800c0800c734a0c04805c3ab1e4001268d0800018735bf000580800469357a208024080048bbaf91880180911527000018805c56a0700010113910000c0800443056fe8801a32f6b400f408003ad0afee482e427759401320859f3b0000708064080546b005b98801a0d73740006087b6802442707e0015208008bf002a8c80601e9f3400d008003fb0063548014080050345a424800a08086f50019e0800c0800f4f003af880901d9328001408000d301e5c080fc5831a8001c065070001806a9e0000c,
  0xacb70402280800e7d245b54826a240ad8003a102ad4003622159800180fbe0800900800779002448804e082411f000744800c080259d001d648066080080f01144880721583dc00320801bbf00227080420801bf700113c80420306380072080016f0f923c80240826de90008fc808208015912d8ef8801e67481400186744b4001ec391b00042a7da14003ec82bb000ca8104ec025e08000a31d7ae08192080a6e7000c9c80381ba9c400101bbe1400140807de900b9bc802808013df02c37c808c9db514004e080122b3a634080d8081027d00043081c80800fe908d80082560800d21045e7c806e0802f050032d8800610574c0006080c3cb000da0801c3407b8000208000bf08000fb0348a5004c1ea5b40008080059534fedc80160801a23005190807808060530009608018080018d00beb0800e08003050118ac8016080ec51000f7880120800a67048894802c0801d9f005b3c8042,
  0x80728f0011c08174081a44f001a9880d6026d84051e393170005408001010261f880700827ac3000468800e13cb14007213a728003408000472f1d8080240802f2700d6388030080041b076f3880f20817b9300049c802a080280d001e2080060803edb0525c48054080031d02189c808e08005a7053190803c3f5658000ed1408c000a08002b30c9048805408001af1978808026036efc002208002dd0baed08026030b8c010c78d5fc00ea336408033e040bac01c0083674b0002f481c48df19c00426f6670008a07d1ec006608005170ad4d08028999a8000140820d6b0001b880280800871071598800208004eb158eb4800a0800e9502ea1080120800f4d02c754806c08a414004204377000540801a7b198348803e0301c40048a9ddec002a03f7d800460841207000234810a0aff7800d60ab3cc0042080586f00e3588030080188509bf588266,
  0x80908b000e80808208088430006e480060800aa9027e10800c0800a1f1ad5888014113f500058068580003808b4bbf0000708004151db80048206958000c2ffe2000302661000030349aa0002c027e3800340310e000443f86c8001629d00c00a82a879c00740839cb300014c8064080195b00192c814608000ad208de0801c09b628000817c0c8001e08008230377bc808e080015d0800191024c0100420800757037944818002b43401be5c650004a20c5e8c00380692e4005808008c3022794806e0800469006dc0806a082c97d00011480e00800f533ad80c8004080358d003b7c8006189678001a08008f9002cbc800a0810e2b001e908090080003b05121080560302a4010008080ab00639c804a030d3000400801079002910801408009ad335ed8801608006410de864800e0822ac3000080805a08005db0045948094100002b1d6874800c080a56d000dec8026,
  0x16d3b801eec0499c05aa18ea18000e081270700016c802a052048000a01a9f4005a32e9b00042281f04002c080010108001f702363d001e0800f0b001858808808000b3035778800809d76d1000008804008021fb03325880260804b0b000334801e583a9000401753b00036062394000c04d3dc002a0804c07014928801208001c901386c805002362c019008069970014dc8062080028d08002a50070f100ea69f92c049c0801ec7007c4481b8080ace10001e480c4152154000c080082100d6ec804803b184001a10d950007204f58c001007d2ec01040c13423000004802e820128009e328ae4000a08415150004688008080624b0011a88040080091d00c34880724bcccc006e0831b2b000098807c08000fb0703b08026080375d00aeec81200802383000bfc8016029388006604b9b400ec0800d87045d8482ac080201d013f0c83b409b2e4002a,
  0x8000f113db988012080064100bdfc800208474ef000050804808003350526608106080009517ac2481ee674948000606bb3c0088080025900daac8012080b1d300109880141ee3f0000a08006bb5c85cc803c0838b6f000264802a08003a101293080320800aed0107d480044b992400360800409346ff8802c08002bd080032b00bb41007608013190efed4810204c23000060804357000dec8018b62f5c000c08001cd0b28cc804e0533a0002408003a900b86882600803c0d0012b880a879a6f801bc080106900301081e44cd778002a08010912484fc802011c30c008813692c005c08001991a20848076080080f088500802c0802803002608808a0800b7b0c1cdc80a0458b5c0018d0ec3c002c080061f0b5724800a094216900001880240856fbf0000308024080115f0081d8800c08016b50295b080080804f0700050080520b5434007a0a25f4300000880c616651c002e0801543017b8081d6080007102350c802e,
  0x9e9130007a01f57c01d433725c0450080235300c68c829437329400340823f3f000204805408012970217a4801a08002e3c5f678800615f3c4006c0841d050000748034080c64000c35991c003c044e2c0026080058f1133208016614d0c000616d088001ea871ac000c1061ac004e0805a85001368803e0800a6143943c80dc30ae6c008a080d6a5003ff081280801087012320805e025c8c00200804cfd00035c80467bc8e8000c0a9d4000b602d22c02165e9ce8026808c747b000018805009bee1500000880040800f5b2a7410808608002dd009b6c803a08002e308004ff012b11001220784c0024080047f8c63dc801a0837e7d0005f0801c04b228002a0801bd1003e94804e0801aab0111d8812e080004f128eb480280809c7f00477c801e01d880001208062170005c4801a0453c800545ccc80013861e31002a6080421f00043481f6,
  0x5ba6a4001801c204007c3058ec046a0812c7700248882c8080d2590052c880780360780044080003d04d090804803770000060801a05013de480f408108a700110480aa87d8f8000a08043a5000bac810808400cf000054801a593d20005a09a75c001c0824a2500009c801a0800443016f408004080097704ad788012bffb44005a08010e700e2e0802a036b34002608009c78366c080580813c97003510805c0803a6d03d47881606af5480008021db803d2080017f0800265015495022c0800f590180e481c20800115092a788018080009d08002811775b9002008000d3058b888012080161b08df1c805e082c68008008004fd006478800a080003b08002c51fa07d005a04bc30000e030284007e08002f503ced8803c2edf6000400800d4f1f06e08008051610001008050350003f0803808000b54dfa4080f4030f78003c1cc56000420801b6b0042b480141b6d64000608361150001b8801c,
  0xe0a24001802901c0006080023b0c1b60800808001d3080033501589100fa01f14c002a026778001e08007cdb0250c80021aab68004218dffc0024080480b00538c8022102a0800146ae6d000fc080de3b001888801c0cc720002a02457c000c0b6de4005005f044001609b508002c09829ab000010803c0801e25000c988070080021dd2caf88062ce452404f60800bcb00be98848e384ddc00100815fa1003084803208006f70034a880160800d8d0012b480300800a570482c4800c1a4c9c006208038cf059d80804008277cd000600802c0800aed14f5b8802208018b903e5ec8044229084000a2ecbd8000c17c430001e08eda37000054800c0800191017754804a44b018002a0800cc700535c8036231c3800580801241000c48800808018b300a89880040800a670018c08032bd5a7c006c0ea01c00780252ac003a0fae600086,
  0x28a48007806c058002a294ba40082019e600008076e50002e0808b09002bec80380811b4000c40c78c002e080033d118ef0805a080078d0094ec802c0803c4f0286648058080005308001cd13ef85006e0801073002f08800a72414c002a1eeeb0009c058428000c0800f1700780082a8080179f00dbb085680802ab9010020803208064010005e480400804a0f00123c800e08000a708000df31c8e1001646551c00720801f510d94d0809201970c00420800455008a9880340800515006240801a0800c8903574c800a08234e30012a88032022a6c0022080174107d61080e477d288002c0800c7732db30804c0f44e8002c02e4c00004954a680032080006b08001072c020d00281088dc000c3bed7c000e08004070800641007e7100426b6f0c001c02124c00ae2b8228062c080118d099d6082c235b7340050027c64003605fc90002a0801dc502068c8010,
  0x801ad71a9a0480304c3744008a04aa38000c09f980007808002ef12185081565e0ec401c8080340f033f2c80220802fdb006150853a08051a300f6fc80426fe508006071032800080a2999d000008804e080044301d09c807638d840001a030d34010e080018d02bd50803c080d4dd00023880069a789c00648343fc000c08d364f00006c803c08002a5639ce480567a09f8002e080232701107c806812afc4000408005950e48dc801a38b280013008578d5000120800224641c00460840d5f000510806008002c5537ff08030081b64700075080ec080521f0003b8803a080026508006fb006ccd007422370c000c1488a4000a061350001408016bd012728802a51a904001c9a2dec00de0800443371e20812e047e7c061608032ed005bc880200803feb0010e8800a0f539400800800db700248c80d008121c10008ac806e7369780022020ebc000e,
  0x80006b0800083184f41002806dd70001408003a10d82f880400800481ad51b88006080035b1eb274c04a4df8580016080038f08004cf00d14d0078080157d02097c82be1b8970011066abd001020c4a8c022802807c001c08314b300006c802a08000f15fcd3080080829b9300008080240c1b980078080012508a6688010080456102ae2880321ec0d4000a08512ad000330803608679c002c061dd4004c080082708ec8c801408132cb00022c800a0801ec717ecc880060467dc0006080035949f20080720800e71020cac80fe4b3c2005d408019ab0b4f78805011af5800160805d41001d348006aac6a000240804bbb00d69880c608004e187609c806685b00000b40805fc500475880300d6ba800140802a6b005b10803a08033f108b95c800c01d06400b60bfde80042087e037000104803a0801c8d09282080204c72a000300804f91006f80801608003f1003e9480620b43d00042,
  0x8012d1026ca480060d2128000a24fe04000208126ef002620800a063ccc00780d302c00668b12b000e601f82c039a0801bd10d7fd080187de7a0000e0803ec902bea4806408054d103356480d83ed3240290028d74001c08063f50026f4802a0256e00050cb27c00028080796700213080260802cb3023864800a0f7230001a0800a13016784809c6cbc2400dc0bbf8c001a088e1fb000028800428eb1000905b05f000360806ef90198248002273b600018844b5000ac08005fb0e1d9881040800af1090fb080b4019d9803ae0800d030daddc801c08003b90dc8fc80440800515045734802a15dda801a478929000401559d0001805c04000180802507007b908006084914100006c800649c03800900800265080085d007ea9008408003fb2d2df0802608434c004208068690006808100080030101f680804e8033340092,
  0x80077300a72080640801a03019a88804e080205102a1bc805a081b6a9000a68807e94548c000e08113dd0000d0801e4f1b3400480800f0700287c802e08002f9105d38802a1feaec00f208983000b8080008b080024118216101f808000bf0e199081400800905004e508114080138b002b788118035e68024e0b3e24000c6c51c400300802e1f0014cc8016080055d05bd88805c080026b032c208052082be430004bc801a113258001c0800ceb0018f0801808009ad00bbe0808c08427db0004a8801e0801ab900232c801c1ca21400d20c0b700066080487900456c805012af64002a08002e3028c9082380aaac002ea080112d079684843836be840052019b18003c0800a39c9a4a0801208003971da324801808223a500098480020a3662d000008802408003a90170c0812a03e91c002c1807fc005802f4cc005c05861c000c0806c2b00136480060841b990002088016050d3c008c,
  0x68fd000480800065104ac0805a1eedcc003211bb6800220ab8640072080020b0800427008d0101040d7ba800ee080134900506480d20800053107ef8801e08021af002094803c080085900b8ec80442cc08c00062758f0000408007d35b6bd880a4080041b035d208034082aa430003d88012037cec001e083bb9f0000d880600803c1f019968802408001f76d7550808a080007f08000c72744dd00f2082231500108881861ecfa4001c0800fd100117c800c96170400a40808105003554805a7b9140005e3a72d400505ac12403fa05253001b208009230106048018081947d000a24802e08596830001808026267e84006a06b6a000422c430c0026148990001c7cfc68000c034d4000060867d93000144801a080009d10d50080b8080004308000b3059d91034eb7c774002c088f2df00001c80220396d8001a2f68b4000608054df02928880220807fcf007c44801a,
  0x1485cc00480800e5d04a60480560800c9553912080e8080011b00d0b080800c625000540800bcb019fb8800a080083f034f148038085783b000064801c408f84000608002dd00a920801802fa90008c93bd38000408580c900003080060817bd900060c80680b0c74005808000b50dfc1480321621a000e4771f38019e08047c302859481b41df0ac00d85fd7a401700a6b2c018c019e34023208004a9308568807247eb3c003817643400183755ec004c080a4d1007ddc8066231d80003c10fcf80002065924004011adec003e054f38005e080013d080015d010b250068080279507dc3c8016a89f30001e0800bb703186c804a080044900f58080f003f9e0013208001a3056be4812c08006a300cea4812004498400b406b71c00ac188c4c000c02a7bc00920a119800d80800acf1b43e880900806ac10007d88004,
  0x1dff6001a2ad02a403c602c0d001a405f328003008011831cb708801a08007c90800853002bf5002a0802135002120803008cea35000040802a08065a50006a480660adda0004c0800a9320b848800e02f704002a0a0358005405be10009008021e900f4f0807617145c012e046568001e7ba6dc001208255e3000758803a2ace1c006026dd5c002c6ff6a40006089158b0000d08072083991100041c807c33da94000208009ef1b51b08030080083f1356b080c0496fd0010c0b9868000c026e20001402c828010204f30402280328e4005e0802b4f0069a880c20807f402d00800e8700325c80881754dc002a0800dfd029d60801e3d370400500800445016684806408007277dc88c8108083bf3900009c800608006b97c93e0807808472090000f080680283a00024065e78009a083d6f70000e4803008046c902dbdc80b4,
  0x800a3d2bd640801a080084100384480100808551007314803c1e21fc00660852a80038082914d000068800c08012af035a20801808045e3003a30805a05d884000451339c0006083fbed0002b880600437880014080016119a14080527f3a1c00480621b4009e0983f3d00001084f21e1e34015a080113900286880720803f6501a45480020801d95010130807c71e3380030080d5f5004fc8802a1c10ac00501ed5740024527a7400a0082e9bd00030c8122048e6801082961f8006a08001cf036ccc80140806fcd00c7c48064d5f5ac002a0801093001170802408056170003a8802a15686400540819ab7000a44801405abec00060805b0100da988076086c43d00018c805a08038cf000e58805c5a26c0007808006fd005d70801c146b68005008005e7003de8804c0800683a87da08060080251301a220800e56af44001e4ca468004603872400ce,
  0x8c954800820d2bac009c080226300b1548630080164514b5fc800608b2841000060802c07e6c80066b2472c00dc080951700039c801e0827cad0001c880262860e4001e0800047327a008064080011b0148f880260800ec3001e64801c08003f10ab7a4806e5a806800160846847000294802c0821a310014cc80300c72d400fc0813f3f00281c804c0803b4500335480260800d21005128802a0843c2d00008c805a083360500005080120806539005c5c800408004d500aee4806c086a9f900003c80020b39c8005a080955f007cfc80940820879001194803c62280c0008080263f003b8480a204d4e002e202de3c05fa0806c1900027880280805e75020ad8801e0800a7b001794801408006d307937c802e0809e4700c5888026080874700534480120800c9d0040888004080f06b0004e0801808000df658f50807422cb68004c08017e10093308018080040f2031c080b008000c1b266a080520eb6d400480b6f340036,
  0x80006b0485d0802a09fc4e300000c807a0babc8002408000830a6cc08022515a9c008c0800ab500295c801c38813400306e47a4002a0836b1b0006a8801e2f7cb40006395a9000960800161019ac480b0041fe400720eda40021c08009d9488948847a080560b001afc8078080543b028e04807608c39fd0000488048080007f049cf880065c28e40048027b94001e080017f0122d080621000f4001e0800265107c50801c091608001e080222501776c800c0808a4100837c800e36bb88016c08015c502cc108084c660d8003c45cdb0008c0fbc48003008011ab014ab8801602259c010e080006507f530803206f3c40162080227f0556a880043541e00014383e88000461b630004eabbea400204396cc00100823e27000a7480420da5b0003c954558007408004fd01a090801c0801e0101fea8800c181500005c,
  0x23e0c00480805b19000afc80360db8d80016c494c4002a081a0ff0002b8803819d3f800400890f71000048801411b7e0000c0811da1000458806408014b706f000804a76edcc001e2504f000cc0800233154d18808e0800dd522f1ac80265a0cb0004e0817437000f14803609d318002e0dc9740066081f76900120080202c74400072080230b0f095c80968bcd5000f028493004f001a6700014080012508001c1012a8900120801697039634801208059db000580801608002c506c7148012080009d2c86508042080076100498c816e08022910220b081e208005f3007f2480340802681000e3480080801693002b6480300800e4b41ce048016028c98008008000bf08001b70bb0a9001e080049d1c4fbc802a05816800649b8d100060080112d001110800c158448038c080fe4b003940826ec79a34004433df1c004208008cb025c78800608002ab6d982c80367ecbe00088,
  0x648c84002a080020b00fe88807808003d10423d88050100a18007808001eb2e3a38802a099f4c000c0800851010cc4800a0800133036528804e08000e328935c800822291400185b991c00ee77a1800024047ef80126152e5c01a4080015101ac9481f20801ab10021c080b60a01d4013610a50800a808008295873e881bc080872f0007208032800f8c004e081824d0008e080ac0801867002b0880263ef494002a080049d36b4c8801e19115c0090080005304ad04801e0378b00018080ff1d00026080164a8524003208025970013f0800602a90400302c1b9c003438886c001e0810763001a40803607f6bc003211cc3000ba99280c01ea0800029358ab883240800665015a20802408900fd00007880620ad1dc003401c2b4000808117a90022e4806680c9b0003008226bd000290811208011c5005afc803e0801e89000c50804e,
  0x822483001474811e055350001aa093b4001c328adc00ec0806e15013d5c8066080085300bae0863a08011c3005fc480680803941000c34806a08002a560d398808a080563f011ab48002411cb000100804a4103fed080080a9dc0000a08026d500216c807a06047800040f5790002c0800083339f388004052a700002080238f00092c81148f34dc0012061780008404d5580034803fd0014a083abd70000fc80840223d4006e08071510019888006080013908003ad015195004608000a708001334506010080080051b5fbf00802202c6f401f43c1f9400840943b40004ac3df400020800e59265fc080280d0890003208001e701d254819208007bb01a3c8806401ce6000a8080138700177080320459ac04cc7901c4000c10200c001e080050bbb8780805008017330028a080489696d0007e080bb4f0001c4800608016a9002758803c08001150800161022c110022,
  0x800a6729a55482d00800557009b8c80540923cef00003480460fba000024084504300034880360d29fc0008bb3694006c0497b4001e08013af0ce1588022269a84001e0925db90000188054080445902eb00800e070b8c00ca0800acf0e9af0805408104530051a880a20828199000744810808717710000cc80621703b00078160a60011e29dcfc016801ceb400eca9c39403e20800503039bb8816e08284630001d4807e0800377080042d00b9a1001412e738000c08005110030e0801c0801433003b88800e8a8774005a019d080010080061f06e4d880260c2294004206d438000a183c54007e080051b2eba0880961d8bfc00860813c1b0032e0804c10f6f80050400718000c080024b02d530800604284400520806f1100f96080bc57a9a8005a7ae1a400a624d698001e080016f035f7c800608003a103eee080620a6e7c0018,
  0xac0af400180800097047de4808a10000bf15da88803c031650000e0800ceb007cb480cc2f58ac00d20e930800640592b000a45f1cf8012a3181d4000208004c76a07b0800a0800d791efcb48044080047f080085d003b25002264f290001e08040db00053481640800bb7003c8c80dc0800125013a4c8066019728003e4ee02c00400801f9100497480480807c8b0024cc804a082025700108882200b482801c4080e02d000140807c08a19f300004880243057000048020730002a082362d0001bc801a08017b3040c18808472d7e0002a0c83ed1000004801e03c1f000dc3cd42800e60801b4f1c1aac8060080474d001414804e0800b5d608db080403fb4f000200889700150b49f1000a00800c0717985080e408003fd12f16880664568ac000208083d50004788244080048b13ebd0821e51b1ec00880b859c00720800e9b00a9808036470a6c0020,
  0x951eb8000602a2dc000c0804e9500099c800208014990051208060190220012608000e901c36c82ee08022870008d8805a4ed0b4020444eaa4018c080279d001d5c80400800e87001404807a790090000408004930312d8801808019b1024b28801e082eb4001e0804555003f0080365921640024080cc91008184800cc71d84002a64f9200024080035500b688802a1424f4001408007ed002bfc80344b8cac003c1d3bbc0008045c04005a01c6d800a208024df001e44803008008710048448172065e5000c0080082900b7f0800c08001a3a8025880180802af1008fb8800613ed4400e6080d015000df080f4144a08001a0c2d2c00820291f000ae080055d02b134802a080505302c880801208000ef01911c803c0801a6b02787c8078080107b071cc4800203ecb0004608059f500030c8044b97c2c02320800b8d276e888098080396b0025d8811e,
  0x80def1002d74805e0800b0300891080061ca70c003208001af041f2080c408023ad04f4e881f208005f300c47480b608022e1000a78830c08021850a22b081a2d31dcc000e0861fe5000070801c08011ef07f5a8803c08bce0000e373204004608129dd001128806c4395600012080037103ff0c8014621c7c0040c2c0dc012008168e3000b9480380829521000634808e080814300034880120aa768d00000c807a0801381001c7080300236b000240592e800180800d8537c6888042080ca7f00030480c4081ec43001734800ec538f000240808e790007a880660804fcf01211c806a080010d08004c103bb0901b00d37e803500800a6f05b8588114080cf3b004fa080b40b61513000008807e075cc4003a080010f0119888060135d68024e52a564009c3eb714001608003cb0712f880aa0a8af40046080c1e70001c8800606e7fc000c083226d0002948012080023b08003730094e100a40279c80028,
  0x351fd400301b6404000a0e18280002a63d0c013077f3040068080026b4bd0cc81b00246dc021008010fd04742c82280801d35003eec807e080006d40904881200800577038a28802208007730cb7848012038e5000360806aa30004bc8030085a0a300009c80120800d0184d6e080148cbe28004023fbc800540d1c10001ac0a564000409786c000c08000a304b5dc80b47a5a1c00125c77b000fe080089b02767482faa5e8c002b02851200030080003d0ad700801e0800e9b4988c48026256f78001610001255d0174806608000fb0800107015a8101b805863001d402b9a8008204ca04004e080035b02c59880140800a576196a08016be6a7c00260800c771b67d8802808f72610000188024080042d100a108006080f8e700021c80d40800ef905550480a60800125590fd0804208012df0267e4800e0803335011b108018080092b3f8fc0827601ca140084,
  0x1bf8fc02389487a4000c08002f9015f24807e0817d0d000168804808052a5000948803208037f1000644802a0800257006fa0800a36b79c006008000c53f3c0c8152083cba1000068800a2ba0c4010ad4d0800006083be2b00049c804803dc4c00ca6682b0004a8d9a540052080d5c7000348800c08010512be900806e081d9e900087480120800043378200801861d45000580813cc9002ca0802a0801e0b003eac8006ad73c0001803c3f0001a371644001e03d72000580800047100004f06db31004208097330004a4820405328c020c094f9400880801a05001af4800c0574d40098080037700574c81360807d8d00073881a0318f080048228cf800100809aeb00a9f8803608068ed00e19c806e0804e19001c9080120801bd100094c80180850b4002208292e10003a88020081cdcb0000c8807623f3dc01dc0808d37005954802e085567b000078803c4fd580004a,
  0x1ade4002c08c641300001c81061dddc800d408a67030000d08046083879b00020480b404712403020a3b085000008803a08052bb01cee4800e5921d80006084d70d00026c80161bc7b000121692fc003208079ab0006b8806640d084019804108c00fc33f1fc01f23f7ff00016080123133ec4c807808021a1017964801e0825e1f0000a8801e0800907008b14804e1a3880001e0599ac00448d1c1c0006bb3570000408007570c28388042663ef4003c080732100b5bc81d61000017080007124f801008a12151c02fa0800f7f159f98801e66ea34005e080017f40800080c0080015b080029300f781002a676464003c5298fc001a0aa68000e201a90400740826c3300017c809a08000fb08003010275a100060800f592386ec804a04af0000580802fe700063080660809787007794807e08001670800481031e49000860831800c4152f100086916264027c,
  0x80667d00071c80960801de1104d20802a0805f27002a5c808e2cb590003c0814bf100055880120422c4006208009050072b08028105cc0004e08024fb013854800608004e100682880241c24b0003250071c00fa08005b301669880260801e0104c2c480543d5b74008a08100150005f080e40b9108000a17f88c005a032ca00014080096b16e368804c08013eb0022e08104064ad802680801ae301006880cc44fa9000c608008690236dc81460808411000e98823ad2bdd4001608000890209b8802c08005fbbac2608004080599f0023888036080128f08c1e48002026eb800ee26391c00b6579e6000d008032cb00c0c08038037e700028080027730be80805608002f52b1eb480240c1e94005a026818017463c89000ac01fc38025e07e75c008604199000220800a3d01c8e48036080795d000360803808004c11b30b08034080002f0800043437bc90036,
  0x8000a30800301090f91000c300000553d5588002026cbc0034192bdc00905745840024082b70900006c804e0800a75001cc8801a04fa5c003608004810c3158801ebd628400285645c400200805d3d002e6c80100800cb903215480200808b0900027480063cd7b001142d8d380036080247f09ef74806408001c103326480d408071db000a64802a080139f008df88028069b8801dc081002b001eb0841e093c5fd00000c813e080008308003a101d629002c0802e03003100801e0837cf10002b480040199440078080199900510c80500801acf0017cc800a08009f700616880fc080431f0526208012080d4e1000114800e08033cb002a20801c08018710018d8808001b518010e121d0c0042a5a418003008002a1c223a8808a026bc4000a082334b0007808048a4ac300096080030124a3a4800209301fb000040803a0960e4003808001af01e90482c80790a400860800cb30860c0827c0815ddb0000c8801e,
  0x80085f0efc4c80242f4c0c003c0820e4b00021c806c0801b6b03c3248006127b6000140803607005ee882f80815b1d0000a88038080006108000b58119d9001ea2538c001c031b84001e3745c8003202dd04002402620400ee08797fb00006080080d0390003408006df154548809e08003b91fc034803c080063d01d024800a06d1a0003e024614000606b60801d20a72a403d40813ed300129480103a9404001831ab2c002609b78cd000010806a044bd4002c86375c00120800035158560806608000a30800125156c2d007e080100f032b588004080239502949080060800de50186e4807208001cdbdf8a0804426b3a800b808031c3012288802c15929000220805b2500633c80120800025080015b8383f9411008001c900a978806c08014e70032f080f01c007000b808009ef0b60a08120037c20027808150f70000b08406970df40006ab709800a208089c30002dc8042,
  0x80152506f53c801051f87c00360800fad00b8c8800808006fb2245e880280800ab5024f1880680708e8008a0804fa500b9d4806c1f3fc4005a1a4b1800700800cf7002898804408001f7ba05e0801e084d0c5000104802a0813c25000710804608001510311f4815c080014b81b1548672080357b0552a8810208041cb006a1480d2080005940df408014219c980054751fd0003002a67000340815349000138800201fe04001208016d9000f808070a80120006808000ef0ad4b0809cadecb80004080263f006990800c08002ab0058988018080dd9b00442880260837f3d00019c8030274f3400300801b7f00178c801e08004b103dd008024212ba800609fc74800f402dc9000e0080481d004030809608058a900040c81e003252400b462e8d400363c13700012039814004601c020006c08249650000a880d20800fd347fb2c81fa080055d1c955081000e38500036,
  0x5165a800905bc49800460800593543b4c80420219a803ae098ba4006608393dd0000c0800e6ce054011a080ac1b005b90803c3ecb7802dc086c70d0000408012080a141000f6480400802b990449c480c60803d85009690800808047bf01c700806619a0fc00a808c52b7000014804e0f62680022075f24004408026d500ccec80041dcfc4005405cbbc00905e61c400240259bc002c080008302824c80160806ff5001ce080f0080008308000e50201010194080079d0881388046080388f007dac802c06c38c00161c927800681555a800109af7580044050a70004607e864010408002f5080043f0058dd004c08000ad10fd1c802c0dc72c00880b23bc0320094b54900002c82800831cf300006c800c080594d0078b4804a080e1010021b080540852a6f000038800408075a70035a080027fd60c003c026e7c0088080006b080008b256495006e771fc8002a,
  0x436db00004082f3150004f880aa0f334c00280801df900183c8048080170f0406448080080025f25f504801608009a9028518831e08001c921b214800c0495e4001208007c9002cd0800208011590e1d3c802803fb1c00080805a3b004124801ebeaf90003a29859c001e08002a102d000802c0a4aa150000088018033808000a1e447c004a5d7f3000342a12a80090060eb800c00800257015b5880322ed6b400d02d8634007403b1bc01cc0809c2b00662480ce0800f472344e8803648007c0012080031d0c0c58802425ceb002160260b403d208000a311710080be0800df300666c801e0814fab000438804408cb24f000040800a9170ac00060b3760004e0811b6f002664808a080575f0037508048080006d2498a08084035ce80068080079f028af880163ef2ec001403938c0078080018d42442480221b4b0000320bf56c0042,
  0x80037108007d3007249009c08020510007e08096080fa5b0039b4804a080009508000b30785e10030271780001603fb7c00300a0014002a0800b8955e960806008188410013e080780ea810000208028130041148054080073700277c801e080050b01253881500800137080042502e29900280800065a9a9e8805a08054c501a2d481700801e8f0030bc83c608015cd006b48801e0801f511787a4801212e858000a1891bc0186176b3800da080939700404c80520800971005e20804208005fb03657c805c04a7f4001608009ad022bd88026080125f06d81c80645be74400720acec000060800551002ea4808a0800af3004e60805a08004a91ec3e4801808041ab0049ec800c2d23f40006082238b000528804a86a25c001002315400b4080092b002f9480360e037000060800e172171f48054b426dc000e08ba0a10000408028080023b01113081b2080100f01450480a8081bc3b0001cc808ed98f6001ca06f644022e,
  0x20a400010080001f23fb208018074430005008040b70411d080a6081e8cb00035480020807057000a00801808017e900b570804e0a678c005a0804045000e80803a080008b17ebfc804e0800c5f2e33b08056080010102bcc48072d2e02000d257eac402d429334c052808369bf0002dc801a0800557141890800608263b90000ec809a0801723005b50800c080031d02fd788062162a9400241526fc00280802975008574801e080028d0094e080060496ec000e4bc6280036080b9930003dc80104ed6d4000e080038f0436d08016080366b0102fc80020802807024ce08030237940002208003cb00a0a4808c081143d00070c801208025d90010c0801c08b6c8004a0807dd50017ec812c0305a4016e3ad2c000520801981001ca486aa080220f1104588016081b179000294801e08024d7005460800e080061f004a6c80120800f3100dfa0800aa3158c00300802bf3012f0c80080bb78ed0000048022,
  0x5d5a5000128cf13400d0080ad5d0001a481b60824e09000120801e08005d5814bcc800e0804937003698804c08002e30eb770802408019cf00f408806823dd78007c6c2ee0001208002a10056f48066186b1006ce080100300118480060800e0900c148800408011ab018fc0801408047350005188030057a280034080146b1aee9080060803c0d007a94803e66e4f800a608003131004c48072083610700013880060842a3f000114800e01efd0008a189034004e080268f019840803c3918380042c0e114001226ae6000580dc23000d2200e2c0018080008b0cc7bc80180801567055764806808008db00196c80487e1f4c0024080314503799c80c6558d78000c08071d1003520803c1310c8000c1afc9000880b610000f2080f4090002bc85d621a8b0004c875a78001808000c708000e9080bc900560803f3d03307c80900854eef0002d4801c0800a9f009c3c8032,
  0x4d77c800180803f910045188084080155f1abd708036134f94000e9e3038001208021a1000adc801c08112eb000264801a08009ef0ed9f880600429c8004008e287d000018803c0800283075780806808014cb00e530814a080119b000d0480841db6040496080a6c90003d882d6080050b3ee2fc80b608006110094108034089e72900001880fe080014b0a1f6c8022042b280014459d000052080429d0042fc80067d451000020fbdd4005aa618b8007e080ed59002704801e02d220002808006f100b97080323e58940040137f34001e0801c3305d6f0800c02fec80056116df4001208007d3005c78816808245c50003b881320637e4038e080214f000fd88074080009d17f4d0803c092ab6d000028800c08036d10410c08010d3ff2000780803dab005010807e41c85c009e08355450005f8808e158afc0086188150000a1814ac003e080008316f1c08018,
  0x3dccdc00541e9bfc00061cf70000a20737ec003c4f05340066080036d0046a88010020b98000808049550007888054080011502066080100289800024080429101e3d8805a13f6a400aa08002b3060550804c90a3f8013408008c3019f1081680800101022fa08100080bb4b0008a0828a080e73d000bbc822208006838630a881de04fd6400185bc74c00421c984800140810b550003d08010080164f0151508062080c047006fac8012080018d0e783880460802065005c94802a0807063001128800c40b1500018523440003e08dddcd000014805a8b2e5000120802d1f01a95c80ca0800f430e37d881621a712c0026021a18000cbca95000945f86c8006e06be84050808027950026ac82b40806d7f00121c801e07eef8000a08d32b3000054803c080ddcf000dec801a06cb780004088fd97000030804402d66800c606e14c000a,
  0x8225c5001470802a340b3c00560829567000190801e,
]

theorem S0 : RSFrame.seg 52065219000000 52065219998332 0x410400000110510114004514104500414514014515515505554545155104155144504145545145144055551100545554555154155141444555555545145555455145155155455155555555505555555555155555155145555555555555555555555555155155555555555555555555555155555555155555555554555155555545555555555555555555555555555155555555155555555555555155555155555555555555155555555555555505555555555555545555555555555555555555555555555555555555555155555555155555555555555555555555555555555555555155555555555545555545555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555545555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555155555555555555554555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555155555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065218991808 0x0 D0 7550 = true := by decide +kernel

theorem F : RSFrame.finOK 52065219000000 52065220000000 52065219998332 0x410400000110510114004514104500414514014515515505554545155104155144504145545145144055551100545554555154155141444555555545145555455145155155455155555555505555555555155555155145555555555555555555555555155155555555555555555555555155555555155555555554555155555545555555555555555555555555555155555555155555555555555155555155555555555555155555555555555505555555555555545555555555555555555555555555555555555555555155555555155555555555555555555555555555555555555155555555555545555545555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555545555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555155555555555555554555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555155555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065219 * 1000000 ≤ n → n < 52065220 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065219000000 52065218991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065219 <= b) (hhi : b < 52065220) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065219 52065220 RSData.cov b hb hlo hhi
