-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999969
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:21:07.447861+00:00
-- url     : https://prove2.me/submissions/34a68180-cce0-4deb-b332-f11ec1b8ab96

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999969. Every even n in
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
  0x83455b00006080500800b8d4cba008006bf6ccc000a08003ad00e76080020ce50401a2a82868001808022f711ffe8800c53c8b0001807d8e000a208008e90794dc8036080024b0349b0801e0802f1100579c80180805827001ac4805c497fb4000c2a8efc00100802573000d1480180d7f7c001a0813895001970802e08034ff00224484c24c0050021808029f30097a0804695c55c00b0051bcc002e0800b154270988008080933b00ad38809a0807bb300e4cc801a1f8f200022032de400020800a3d888ec8804e0801607000b3c805a1c236800480f43b800120925c1100002c801c08010e719bedc803c0800455007e548044658f54001e2046a0003408003e5168f788018080041b1cf75880ae0748d400060800f07003ae08008030170008a72f6640004083dbcd00005480262041b800120801fe10daa5c801201a96000c008002410573a095b4,
  0x8025e10ac8b88024083ce530003e08088abb910003207cd1403a80806c670009ec85b8082dba70003f480040977c400023623600066080074b028814802e0807b19005598802008060650006b8801e36d60c00221a19a800080d7608007e0800713011c6c801603e1c0003208165790002bc8046080015b62df9080025fb02400420800bb90031288010152bf8006c080059f005df0802438f718002a025c740054080031d01056c8068080006708002e704046d000416620c0012080002f08000fb0c5c1100320cc5ec0012038228002802197800b6080571300071c805e04c17000540801cc9015138802008000430800259172d99002224597c0054080238f002964800621abf0002462e87800c890990800840836c470000d085a0080325900103082646378c80018080084113e748800c1d7b80001635478c001e08000c5208db8801e08009357f86fc801e,
  0x8ac888015e160ad402bc0805ad300057c8152081005100082080220812b7b000204802414b11c000203f7d00012080121d01601c80dc0808f7100021c80c808b74cd000014807087c84c004e03004800e62f18a4004e080023906da808006036734002e0826e4f00034880120800a8100213c802c080e8af0017b480b207c8a8008627f914001e92e670003608009f70d7c3c804008068e1007af480b4080392f00633c83260800665004c30834008005170449d0805008001cf00aa50802a0bf8e400280801d4b003b1c81980cb37c00a2522e88008408000e95e5e10800606615c00360803f41000558800874eb28002408071fb000340809a02ccc400480800f470ef79c8008072044000c316f1c0012349d90002a12ee6c00a641f550003c080099b00df988008026008000c0590b0001655755c0008080008b080010701dac50066,
  0x5b6630002e0801b2300c0fc806212e510004605af54005c10cf9400761fe84000b60380bc0018178d54000c0255bc00de0801807003ef081500410b0002e02751c00782a39fc002c0813c8700072481ba6e1c4800fc1e3f6001200389a0000208061c7003424805208000b5186978809e054c74013c080055162ae4c824601e16800187548a8002c0800c73002bf080066c4bf400780802fdb0143cc800a62fb2000a422fe6800be080160f0346ec800e0800071080011502c48100160ce6ac005a3f4860016408026830077d8803009ff11b0000088250059448003c08043930140a081581b0890000602f1d40016145f6800245e95900038449fc000e20848dab0001a4808c082f8a30002bc80900804b65024a9c82bc0800ce3325f748014152b7c003a081f81900033080242830c80018,
  0x80f2db000228801e12051c000e08652670000e0809c080ca5b0005d883c0080261500bf488330084f9af00011880340803c5b001020806c08004d5076458805c080010702df7080061a601400340801e4f008304808a0804bcb03d128803e081669f000e2480180801c8d000b8480400808c9f00987c801e0803a67008e208036b2f4dc001e062c58001408005fb01b1d080c00812b11002d108088080007102b200805c02d8180034080016100afe080142b062800282e5228004e080059501407c804e0800a8b010ef080900800257027e1080120869709000054800c0b931c00120800125277830805cc67928005e7201a4000c080078d0da034801801f3bc00d208003ad0e1ab082126db1ac02b632bd40000c0800199008fe8806e080310300206c808e0800be1009210807e0800cb905897480242e103400b40801a03009a14809e25c6b800464eed9c003c08184e70001bc80020801c730223408018,
  0x81a2c9000270801a0801223038f6c8070080e4af0004ec802c0802443001e4480947e8b44000608022b703717080360800071022644800208000351e2cc0803c0844b1300053880220827af90008f4802043f184006c20f50c0006080a5970021a08030080055d15aa00802a08037a900a3cc801c0800ab500222c810a08247090008e081ba0800cf700576c800e0252d00094dc4b9800e623940404080800dcd005bfc8100080e197000474802c02f38400300808dd90004fc8028025df4006611a8e800420375b4000e4310d8001007f2d8000cbcac60003c0800acf19c938809e2c630c00960803b2d0071c08018080eee100281080040801115001ed880062c6acc0032137b48002813f2a800566a03c4000408788e100002480cc08047a500075c80ae08015410245a0802a080763f00762c80303b4c54002402d8dc005009da76100001c803c3a871c006a,
  0x8000971a6634802a080249b01c2a880480802ddf036eb880140804cfd0029b080280330c000720801bd7000b4c8006491bb000081a6540000608001a515274c80287b705c024008014e700773481fe04237800500800295061cb880040800e8f68d9c0806808533000302f39b00072b90594002408029030049348030aa4824004208000df0daf80807c08127bb00097882b2082801500018c80186065640014080085f24dbc4806c13892c005a0800fa7028640810e08005f381f8e4807201bec0006a08002870067d4803c08063670007bc801808008710aed8c8012080390104dbe0807405d1e8004c071220000e201d0c002ade049000d21c979c01260805a0d00a940801262ddfc01ba080007f0331c8801808000c1080014b050d790050080006d8ecac880220c4944026a080aae90012c0818604340402f0080009d0210bc802a08035bd0088008046286cec0012,
  0x80079d01daf0806604e7140026051208005a086962f00007c8004c0711c00d8453d44002408ae10700009c80ce08004098e9d38825608080e7013dac845208028bd001b6880580831ead0001c8801a51ff94005a1007000154080030100691880f204732400120800943b98630800c08008a50069c8802808005516fb418801202043c000e0efcf80024080082117c260807032b68000482addd000380ba9800028a2ca500060a54d10000608003df0220ec800208019b50021e080ee08010f1043d6480260802ff5015c08802e0804417000e7c805a2102b80014080005904f70080120803edb00185c80241a0eac000422704c000808008f9004844801608077e100d77080321ea78c0384236e04005a080b21f0004f0812a080159103c654840a080366d011b28800405afc0005c081683b0012e880ae080094d58883c801005fc94005a0800355010068801e,
  0x7bd748000c0803199001ab0803a02682c002c080016707075c80420800bb77fd500800a043a1c00260800241006fa0804c080150b01ad48802c0812f97002ed08018d36e80003402590803ce8d1d5c000a080036d07bb58802008177950007a8802a080024b85cdbc8088080220f04aba480ba21105000180b62e00126115a4c000802f954004608bf7b30000788044080016701c0d080ac08132eb003c7880860d43fc009c22e3a400640815ddf002b5c80b608004699b43a0801c0435a800480804d270003d88050080181d01eb08804e06ad24001e08047c3001ae0802a02af2c03b808000bf080030505daed0006080feb3004dd08068080037729f000809c0804bf10002f882da043c740018084e9d10000cc801408230b1000074803a0337c80014080068300a06080a0bf86e000447e2b88005a08000c752fc2480361254380042080033700580c8076289368003c,
  0xdb075800700804faf01948881081e1848023ad9274400600801f9d0de3b480f208000972c2c90800c0800c913eb6b880a80a98b8006c0802b6f000730803ad4ee84020a081b677000258801e0800841096fb4802608001a377ea80805e04edbc001403a3b4000c080137b1cd8e480060cc3f80046230064002a081883b000a6880500274a8001c080015d025440801e080f94f000f3c805a03b1f000320916f69000014802803096c00020800823c6be5880160e3ff4001406a67c00720801ebb1777a080160800cf1006dec806e4cb508003608006f74477f4815a0820a5b000168805c08000130800335782601001e080078d022f9480640899ac005a7c30980038081a54300041880d208020b9000d1c834c06105c0062080015b08002e700e6c9009a0237fc006c080a80b0017c480500813753002c5c80fa2d85f8012c08002510694208020080177b06be60808822b2d00014,
  0x36eacc0026080041b08e7388048096c28003001a6a8000c0e9500008a2140e4007c08003d703daac80bc5dbc440120080006708000b303684500120800623018aa88028080024104dfe8806eb71ffc00100376140042080bee7000258804e08daa8b00006c8054080009508000e995cdcd013403a804006c25f8f4000402add400d80802b6900261c8072c9124800500801c3d07cfb8801661b75c005004e0bc00b802bcec01fa08054fd000788803a09571ed000024810a0317b002263dd82c02000800301005474800c08046f902bf24803c23282c002e0803023023da8811c08007371ac420804c08008e128ebe880540809a8b000c6080080803be1000f5080964f6ce400120800af1a017408004080245f08f118804e8edc94002a4add68012e08006bb007b648028080108700363c8092234c68002a0806a93017f8c802e08007453b6b38816a0800419d65bb4804e,
  0x801a170031588082500094006e0801675028468811808d6a5f000048805a0806d5d002bbc800e080092527b498800c2d29200012081945700025c80160805a5b011cd0802c080412100c5688658bda1e8002408000b508002830346810054080084100db18800208009e35f8234806408008690029ac80cedd8f10002a117c74000a08070630004c8809609acbc0008080098508f674807008007eb067434806623fb20018c08001af6b55a8800801d13800840800cb9009650800a080005908001a55e752d002c0b907eb0000048004080366d0047ac8138080052f004e0c809008051d30200dc804a08006ad00cfb8805e168ffc00020ad5ecf000008801e080260b00322480300802c77002c2c8016a21b90000e45f22400480801021001f0480aece03a8006008001f300d408802a0800eef013444819c08001cf02553c8134084c3cd00018482740800293d3f7ac818017ca6c0018630cb400020800335007a0880301942880022,
  0x7519500024080001161b4f88072080fe7b000e948050080033d009e8c80be080178d001d5880620890d370000348096085fa350002488024100010104ad108022087f25300006c80420800061029f88808c080201b007510800c08003052c6168823a08229401a2080788500156081500800a5708c400802c080128f007c18800a080075702eb9c819a080006547d9a0817e01a2d4002a080045dc509108008604f0000160801517067254808a080006708002d705f6410012080751f003f5480c80cae6e10000048016567a200044059bd8001024ccd8002408897fd0000f080120828e7100048c8054080048b0048b4809208394fd0001008108781a3000840b1c28000601a6e400360805cd700fbf0809c119158038e08006bb03c21c802c02ed5400f0cdc48c01ae18d038002408002230558c080de084f1ab000084809c0b38ec005408048cd0009b480080800709003b9c801e08011470107488094258330008c,
  0x2456d0001e08015bb0016448018073cec001a02e3100016028a3400307d2314000c09e7b5f00000c802a0800427049e188012407cf4009e04d64800460800823032fdc8030080026b75f38483600839f61000504821208063710275f883000800137075ff88078196e28000403b250003008001e7013a708012082705900021c806c080085d0e66c48036080033b09e928803e08022bd0e5fcc806a0b40780048080b8bd000f48800608072e3000324800608021af007d7080260da35c002a571af000761a826c00321a7800004c038058003808007c901bdd88178080006708007610266890026080092b021a3c8006080281b000e3081840b3988058e13dc04006c9014f400080229fc004608069df000348800c08000430800049a2fc0100082151b0004e577bbc00040802b6f05ae7c805c0801a2f00727c8058074a8401e808004bd04b064801e080836f002a588004,
  0xd89d3c0010091efc008a080011514e518803c3fd7100078080403f02ed4080380319f001da1d152c00160800463243750807808344c3000180803008010f3039060805c4d8598001c080416502a45080480fdce0003c1bc648001e0a6a44300000c800608005e7211ce080360800b9b03d6d480120803623000bd08012082e19f0000b4805a08027730190c882c6232e04019e02d95000c40800971470bf880ae64899c004e080095f6965108038459c40002e01c73400440802d8900457c804808346910002fc800615c340002a080085300c3a4801c10d574002a080014bd16ca0807e06fb04006608008bd12cd98800e733dd4001c080141b0446f4800c08259d9000144801a02a008003a080004f08003ad032c4d00066d093800b4080002f05ed108018080f413000720802408020fb000e28801823c6b800180b590800481b66a800140802b3f0035808088,
  0x8004250276a0801c443c28001417114000065a0d9c00b2080254b0165f080b604bc7c00280803a0300105c820408354890005dc81ac024814002211b650002a08004c700d4648054868584006e08003970047f880460b58e4019a0800355011b88800a08021a10010148002081ee5300014080540384b80028080007102f748806e01f834000611e720005e08006bbbe4bbc80122d318000240748f8001a0724e4010c080bc1d000324806e0819d000f608853ed00002c81060800a930423d8829c0490a00270157300001e2245b4004634eca8000c304320007e044fac003e08006f1002a9880e808046a9009af880543b85f00024080103d28e8b880140ecbc00010080038b036ba080cc08237430005e8801a0803e8101e4c4801c0a90a400b4080015b18ae24803e08006bb0085e880ea08068450072d481200204440024,
  0x659dc00020800f590067a880a80d6e9800ee1f5924005609c14b90000108028080570102f7c0801203a4f40006074010007208001af080052700a855009816febc025e0ccec00012095864002808098fb0006b4800608008715facc080500802479017fe0804cb52d68003e080715f00248c8046030300004201be94000c0800cb901c584800c2184540182bf4ba801420288fc001e080127946cc388012487f5c0020080085d0085fc8018080191b007fc4804c0800e591c3194824e08025070599c0849e024664001e080013701496880100800779021198803c45831000320b7ecc00160800061080006b0d00210014080cfb30089f880220801e170398c4804e0800b1113d1a8801208017bf0013ec801e6cc9d8000210000593bd424803001c8f4007008019db244b0c800641b21800680804c61003b78810e42dfb401840800397727c5c804864d3dc0062,
  0x8029ed012438803e0800209389dec80240ee2640028762b04003001d2d4003e08da8d5000028801e8f884c00ae08001f3177f80803c58a24800600800277407c9880fa062cdc01ee080ec210004288496081a7590001bc800606ce4000062af5940008149b94001808070ab00bfbc802a0e4c2000182777b0004654d43400020804c210060e080120800bb7a1e90c807c08007db0095f48012080396b00d3e08084023328004e088de510000b4806e080095f0145a0814208062d700327c81ca0801f0d003bd880a2080fdb70007f482b80807d7700090480460802f41003648802c080129710cf30801608002ab09a5b480c6083bf570000a8806c34d0a003140771880066080dcbd0029cc8018082bc0d00032c800601d150001608001cd00b22c806008c97c7000084802404dd6c0024080048b0060cc80720827e41000270802460a3380072a0452c003808166e10015a48064,
  0x800b570f4710800c08000f101bfa880781ae2a8001406e000006c4655180042080194901f084813c18a86c000813d4d40072080406d0130488012019fb40048b710b4007875917c00a038e584025a33a76000180803b45000c5080a6080082101206c802c08062fb00e2dc829e1d08b0009001e3900032088322d00011c806a082a7550002e880320803605052304805a9982600028080445900d3b08068029800006408cdd47000018800c08000c5563b20805008001a5080085d00bc81001c019f080020080df3d00053880b80e52d8001a219254003004916c0034217194002c1f56c40004064fa40050080d855003af481600a15bc03ce08b0e210000408322080186713e96c806875175c0012081e9d70000f880100801a890013988098298d08001c07ba800138027c9000180400e00042052404002a,
  0x6588f4015a080040f00b55083620820bc70000dc80ea242dc80012080410b006dac800abfca600104081d5d5001688807e080017b01181c800a0803857079de880323f7b5c00460814651000138802c08a94450000408012175dcc001608611c3000030805a273fb4009c025104000c080198100515480022c052800104dfbc8000e07d4140096083ceb100008080100800515003d20802a39e25c0008a095d4000a3ab138003609dee4001403eda4004608013ff0098b880e6301f84000608008cb060290804607b4d400500817d970001dc804c082270b00027c828a0800a630038c8804e0808f4b000944802e080009d6b412083c00803a51000c6081b0080010f06a2c08020023600001c08000c708003f1064ed90008080d2fd000ff8802a0db434010e081c38d000c58800c08019150166f08052080281f02412c802c08238450012c480544cda5c000a1a42280024,
  0x80334100cc6c807e080002f79ede08050ad1680004801a770003c0811ba9002b488012219bcc000c08098dd00800c801608002a50160b08002038e540004d822ec007e0801c55003cd88030080044fbfb5d8803008008f518aa8880180802a5f00271880681eb9f801141053e000d008000e907f38082061b989c00701b26c4001ab38a200072080d5b9003844803a08000973ff8b88030082b7750001088020080475102cb7880405524f8001e01d16c002408017270b1b3480360801f97003ca881aa080139300102c822a3572f000beb1cedc0120080023b09272480444e073c007223c438007e7c5d6c009619dc0000b25664b400661c5750000e8c6eac00120800b1500ecb0801e08004a9065894801c080336700047480981b618400104ed3bc00d2301ab8001a080988300962c80d601fe4800420801dc515a65c81d0,
  0x3638740006dc11e8003c081b5c30000b0804201e5e400cc0686ec0004080033d004cec807e0801d7d029070800e02ed14029a08000df07bb2080720800f4701777c8028319b84005c092efc00f6080016154026881d808091610001c8802a080326308454c804e16ba3800781be868002a03066c000e04aab800100809751000498804408001f30ea160801608055e701332c814608001c1122258818007c918033a080085fa9572c802a234960000209c28c00ae02d440001635cfdc001e3f9dc800121410e4002a0800c6d88b8a08032080206900134c80180663ec005a0804285003f88800608005a711a65c801c1c8bf400b6080546b002828804e07a86c01120800f53456be883bc0800b1b006f50826208b43a900006c802a0802353000ac8803691833c000e08008412336308040088df0100003080d408010790033e880e40822d0f0003a08082,
  0x68bb000060801b7301791c800cbb10dc006c0808a2300e4848002081806b0010d08052082218f00147c80300800251088d048218080007f05f54c80460802597014250803e282044009a080040900cde0806814033004e402d61800141091e00058066390001803a74000320fd10c00b2082aedd000078804e0f777c019408003f102200480122bd1d000180800fd100ba20801e0800151080016700e7c5004c08000ef07f5e480e40803c5300185480a402f36c00300805cbf0149ec801e080002f47c2a080b8066150003608001af00a1c481380643d4007a0741a0004c08013af000e58815e185fd400a605838000ecca9c4800d00800bb7008a7880561350ac008a080cd63003988802e080046300aca481ce0813c7b0002d080c087aa1000143a75d8000601dfbc002403805c0012342f5000462148e4004808064db002b748080,
  0x8e95f300002880040800a490027f080c6082d96d0002648002025ae0001c049c9800485be558007e08015c521ff0c80320808563000758833402a0300018214b60000e923a94003412825c001e080002f08001af07dfa100020803d6f0312148064080ddab00015c800c0802467078864804480cf54001608071ad001ea880264910140010b7fb1c000e02890000100800d8b001aa0803c0fb598007408003e50081808006a858cc003608009e30c71f8806c082c9f5000070804c08000950aab38803802f9a800be200000b5872ec80a808379450000fc801208003b9012b88802c0809af30010608012080044310888484fe080082100fdc08018082162f00013080d83a58e0003c08002e701295880b408000bf11120080523f4584003c08029bf0cad34809608bb975000018804819b1c8001e59370c0030080037713236c80301b7f740014081dee5000c4480848404640016,
  0x80135d00939c80020802ba9000b0080b88eaaf0002c0804d0f009d88802a3d873c0018199ad4008e08017c9219eb8801251aa340006283ba800743b2180009a0806f650002f4819a25e938016e080044506007c801c080321d00fe7c801408013df3c3adc80040800fa12e78bc802a04ff80001e0836dd90001d4806008000f1080022d08120500b60806caf001828818c0805d31029b00852c080ca930001f880200801ebb04a578807e08008f50049848022249c480072020c1c001a069bf0001008004eb0091508032080025f017e6c802808013eb002634804e4855e0000c290838005a080848300029480960802861007e188032093cec0130082075500009c808008038570030c4800a0800a612bb27080140800329004f48801610ce0c001209707a9000018801a08007cd02f80480289b38440002143c5000120811bc3002dec809ac2644800380813b2b002b7880a20800cfb0068748546,
  0x7509c8004804ff48008a03d804004c08017b9206784806e9bedf002e8080122b0016a0809c0cea5801c808415430000588054020330001608901c00660c3d0800062799fc00b4122bd4000c1b231c000c085be9500018c80b008003b901bf648052132450001e080d7bd000654805c0824a4003c08023ef0606ec80101cd01c00a20801bd101590080121854e4001e080628300036080781d3bb0005c4c10a8000c135ee000160809ac3001044806808039bb001954806a080026500d470803208001af032e3c815a080095500958883202c1b18007c0800047159fc082722f0a1c0022080001710ea38801a0800eb906a52c811a080050b093f10803010eb90000a080103908855480200800d4f2b660c8016080206500ccf080080801d3f0377c080127855b40064135d44001408000c7080026b04ee4501260803e87008f6080c6745a140028,
  0x8058f90224348008081b34f0013b4806401b564000208077b3001bf8800ab400b4002a06fed0004e0800c77406e24810208000e903b730803c080048b0038e88048052ff8041c0609d00006030d840028511764000208002e308002f900db1100940800265015c1880388d2648002e080457f02bb2481387a610c0140080118d079ce4801612a4a0003608000c508005bf01488d0060032f7c00c80e3d1c0028080025122946480240f8ebc00082cb07c002415bce4006006e3fc000c0b856b1000004803402ecbc00240800dd500819c803c80ea94005003319400d608186e5001d28848808069290094b880fa08031c3001404801408044bf002e34804c0b8b3c00547ce7a4001208001390800241016db90012bb78bc00121270b0002a08028c10596dc806208002e70059a880ca0813b6100012c803608320800c2128ccc001e501d580018,
  0x8001c900c64082500826e0005a0808a3500102c800e08002ef006290800609fa4c001c0ecbec000608029f301a700801e08035bd05190c801408044db0112e4804e0800a670c3e0080ac08ba47900001880680809737000aa88010046f08000e0cb02c000a04eca800423c4494001802a35400ba08051890115e0808008002e701dae0807008006f1006480801e02205c004a0800805473d5081ba08003a98d7494803208005810aef8880160800ef9001ddc801e0801b6500a65081d6080ff85001c9484fe0824433000118800c08001eb01bd30801c0801d87007698800ec4489c006002795c0012352598002808e21b30000488072087f315000054804213a940003e0807393019a14800408047cb00125480360d671000d242b6f400180815b0b000d748012080017b05c23880364c839c00260878c6b000020800641690c004c01adb400128b88580006080153700e91c800c,
  0x74ed0002e09752d900000c80860810e47000ff8807c048630000808003cb007e40801208002e308003c700554d00404f317c004e245b80000212f974002e0811225000120801e70c914007841c31c00b40736ec00de080058f022290809e025a54007e080051506a3788010080d01500160880f20800f4f1801f4806a0800c8901d340809808008a500613080b808023ef00222081a0081131d000820826a0808ab500050c8126152ec000100571e00050395b0000043491b8005a051564000c08047fb0037a4806c0828b7f0004448026080222b002c38810c080097101b6f0806e3c785c0016080068310d5388026088b40b00001c811e5e9860001a032dd40016175500001e080080500381c800c0ac976700000c80da081d8bd001718801c08000df0dfd408188039ef0005808010f1002d0083c247d4dc005abcc6a8017407ebe000281951500068,
  0xc61c8700000480a20800445048148812612515c003a083e815000318807408000a389d7c080040cf2b800063fe8bc000601f3200056080229f0078dc805802e41c001808451d900039c801a080665b007ae0801685c88401580804bad02dc7c81e008003cb02392c80b20800623011e20825e080036d540c6c80a208007510036608020080142f1def608064091277b000018800c0c00c00036065c7c00c0080019908004ff008bed029408001f30a161c802c2702440096080478700e668800a0929d2500002480122b5090002608014bd021b74806c084bb4100005c800c082109700008c80480415e400820801f39000ea080440836f800300800fa705ba98801e0805d6700037c808e08000c108c460825a08011d1024a2480ba0801d090009b8822c08000fb0b64608018030c30012c503238007408261f70000b0806c0800b8d0b198880f0052d18010c0ca620008c076e58005a0800de50b91f48012,
  0x911a97000018812c0801693013050801e5be36c001a9c45a000780800ac10039d081ae080003d08000c5066a45006c096ca5f00000c804a3e544800580912a800626c4754000608bc63b0000588010038bf8004e27057c005a44c1a8004a0808cf30091f4830c505e7c00de02755000040ff678001a9064e40078064de400220305a0006607b69c0036083d47b0000a8803c20c4f00006c8391c0062082abbf00056080c00800b9b0339a080f40225a8015c020100005602e1fc002e0817e5b0007c8808c5dcb600108080ed5b0005b0802208000d30e8bb4806608083a7008640808c08010930018e880d6080012508001610b2d95003c0a492e700000c8018119634004402d8d401a808004455fb65c82d813a9a4001c080004f3a382480f203461000d866eb000028029b5000c05af2d0015e0eb60400e4,
  0x176cac00da9a7f1802502d0c1801dc080ad650001f0811e0803f910036548024b31924008a08064f7016de8802c0b74a000a80801c8b184cf0809604559c003a0a4e50002a091e91b00003c81c403536c00c00801d7500d8bc8004d7d18c000e0801e4f000a30802408009ef001ca8809a080009d08000e50372fd000602bab8000c02193000180ef5e000920ae4ac0046080050b1dd21080980914d1b000040814a04d384058e0803b030388308036176e4c006a080026905df9080680ec500000a99f60c000c082cb4f0000b4802c5971fc007c58e294000c08069710015cc80308672c400386f9d9c006a0809feb000258802a02c3340066538d28001220cab40014084f6810000ec804c08005cf89fb74802a080003b0f6630802a0802db5008ab4806c08000fb01abbc800808067e500b21c800c08000b3080017b034c4d00841b31fc0016,
  0xad44140006134628005a74180400603124a40036076068001e037b840006b5db20001442692800a6255594000812562c01360bdc300014276da800b413e8600016080667d005eec800803d724014e0804d9b000a68802408009a3001b00802a080558500236480cc67986c001208001cf0273f0802008004bd06c2308022080534101fe24800697326000063e54040080516a04011e080067f015ac880da035974008e080033b028ba88038080060d489158805a08003df0041b4805e0804c150312788218080118328e6c8823a080052f003fd4800c02ffec00280801d410015e4808408003b32e8cb4806814428c0004dd49cc000c08001af080044f008bd500440800943171874801e0800d550066e0805809f6f0000c0845b8003c8f7360006c080c979001d88801208087a900060c801806ff3c00c801b7ac0064,
  0x8000e303383c80240800617002a448012028b20005414577800280800053095fe880060b1bc4000c081a4b300021c80de19735800320801e8f003bfc804c0b4d7400361affa0001e080008308002e303054d0026849e780052038ba4011008001a3080041901706d016c084266100006c85e8129d14002608088930006a080820800a7f0025a4803208012af025b58803c046fc00048085217d000050801813d900007659e98c001408a42400340800de70028bc80060888295000078804e1805ac004a01a1380010db97f8000c080012520a0308014088937b00002880c608026f5003ac4804201a7b8002e080594d016cec80080fa2c400460837399000420824008000594847a080380808c7b003250803009c188d0000108054080078b04f8b88168081dc4100117880589178c800260801a7b0011cc827008026c909682c80c6080194500b450810e05008c0126028868003a,
  0x8065a1000664819c081c33900012c800c0ed47400e4080087106273c802a0801c1312ad88802a08088ed0002c48024080005908fdcc803008a46cf00002481f408ca60d0000948124080002b0800137057abd000e080050b1e8b70800405047800140805a170049a0801608001a301c7648036042048002c643510009c08428db000068806a0800925015a2c81f475be6c00900801ba700a004827a0c8508016a28e4ac0066152ee800300801b25000988810829b9a8003c0800167080021d028f61002e347a240054080150b1e5e2c8018080029500900c80188cf0ac0038178d2c002258bb5800120800cb38d75fc8008080062b0e8e4c809a182b2000561a5e1c00d624c0780218782728043008033d30006188002284edc00340807dbd0049a4803c0786240054080a6ff0013a4800c08001f3007fbc800e3f0e9800400800e3505335881dc0801da70edf40803008006ad06eb60802a,
  0xb4438003608026810043a480c808073810068d480d20bcfa8000408027b3001440800c022c68004e0865c47000024803c080122b00ec4c83f836cd7c005a0e2b1001c0d896f0003807f6000034043ff8001e340ecc001e08000ad080026b01de21000c08012c107e49880aa571774001e047db8007601b5940026195c4000240657580030084e25300012882e60800337015b04800640ac4001200e868000540b284800060801ff302d5ac802c20a964000c0801bc506943481021e2e28001c027f6000788b4430000c0ff0a80008080161b0023788028080c8dd00025880020800161016504806c080116900411480300801e3d00e8cc80d6080028d020250820608045f7007f1c8072080696b0005e080f408de6af00004880b60806e150021ac81120821ecf0007c880860800685a6b67c80600800ab50d388c801c02235c0026c6b0d8008a,
  0x8009072d520880260800b6500e08c808e1a70c0000c081c98d0001f880e60906040088133b9c00906c05dc0038060d0400c0080037326ed14801208006d300fe1880660938ca900001482d4085ee5b00006c801a49129000d008087dd0025b0801a2934740012259348000c01f4e000460894fc0024080043f1b3ce4800201a948004c022b90001804f14001d408006bb0040388086027f140132047798003008042cb031618800a09c3fc008408077cf00288c80081e21740052856218008001fc28002e080844f002c34801a08005fb2cbf7880660669c4006a069498045c08004cf0045f080320996d40028080b80f00015c801a080079d0e0b2880480800f0d624988800a99e37c0092bea8a001320821c31000494804008047bf000a4481a6201070001e22b62c0012081d4910000b080064f8fa4002e,
  0x820cc50001bc80060801981036450807233a9a4000c0801615001254805a08023530332a080e008146290011e0800655bb9c002eaa2c3800260c3065d0000048028080230900fbac800c08178d500021c804e08009eb002628805a0360540104807284000616fde00040080224f06b6a0801408003b37d9cc881120801421000fe4849808237370000e4803609b358002401f110002a080835301557c805408000a7080098501641d00082a791c0024080096b00aabc80060800bcf3cab508036080316d01af14802429fbb4001e044f600006080325903e6848118080004f047cac812e42b21802b008002a59c2958802c08006c507ff9080360848aeb000254801e028f4800d2080901700b31480a00333e40014095d7c008808892c00240d463400a401bdcc00280800aab572f64826c080a28b000ca4809a0801645051960808608000f1074f44802872bf04003808042610042ac8016,
  0x8196f30021ac845a097020010e08017bf05034c803c03057c000656e140001e080049d00a7948012342a200002080063d002a448046080472900a230803e9bc3cc003c0b8e4400ac01ad540042080001f116e808030042a20004a080089b06b1c480160802363035e208042020b5c0002081890100221880121122a4001c080d50d0002ac80180201cc006c46d55c002cc68614005a08003350cbfd880d808de9f500002881260786d4024a0802b13001c9882e21dc7e4000c0806647004a4c800e0b92600040080015d682aa0802a01c14c00620790a8014e19c76400c04c7eec008c0804f49002aa48094085b7c900024c803808068ef00032c80185d1154001c080014b0800509010465002a81084000140800287007448802a0ccd93f00000480641b350401520807af500023883182efd48009c0820b4b0001908246040e940064,
  0x80024b00668480a8080015108002590553d5006c26e79402822fec20000c1728d8000808070f900e12880360801d4b00ab4c801208c569900008880820802f09000d4480500703340016080b4dd0005e8804408029bf0015b08012d4f594000c67e3bc001006fbac001ac57bc0003c28bb1800460802acd067a6485d80400c4001808020b1004f1c8058080021d00f6b4807814fa0c001208006470430f880145978b001200a75f0005212a3a4000208007db004408802a1bd45c00221593300020080134f04c8b08022086e8a50001bc804408bfd6d00001c80843988f4006a08005770a1658802008002f900cfc8801e0807c19000394802a01ea48003c0805585019840800408153fd0005e88066080493d015324804e37be10005608007d31187fc801c4830fc000608010790028e080ba0807f4b00165c801e080033705e230813aae574c012c74bcac0228,
  0x8033eb0043e4801c4db56c003621a770000c080125f00ed188018080f821000228800e0f383c002e37f2900024093f585000018801e08000830588fc801a0803d03023168802a046d44001208000f108002f9081561009a27bed4008c0800fd905c9b4802e080167501a47880a80533e8001e689e2c003e081b89300041080400800e35001a7080c80811bd5000260887a0800fd325a9c4803001ea44003c97e8c4000c081c80b0002dc802610f0f000280805c0901e120801a0428e40064082b03f000504803e115cd8001608009ef10f08c80782454cc0020080087105b6dc809c01dd940048140374000a061a1000560818d750000a4802416a2f4000a0804903000eb88012231bdc003008020c513a6dc8012091680005083aaa000040802c0f0041e880800802fc3002be8806408061130011d0807a01d804000a09e5080084063900017a,
  0x12df64001e081a07b000ea8808208035c303fe4c80c0080f21b0008dc806c74d75c001206f5b8006c579d20003e2bba9c0072ae758000dc489ee801be080055702c2cc83f00805c7d000b6c8028080021d012a8c805c03a2dc000a08000ef66c510800e1a850400b41404dc009a026d48019a04a47c005208000350cd1408030080003b19c3e0804a528bd4001e210130002e04c4ac002a49bba0002c13ab48001c080011900d05080060800377054504802404355400060800be9009e708026086ea6b000184816c0957f1500000c80200800c8300cd248004097bcc003808054eb00182c8010030264004808041cb00306c82ae0801bd9000fb8802863f73806606556f8000208006a10055cc80484b884c002808013c303513c8006135948002c021190004c0805beb0017e88002080416500055c80120833f91000050801e,
  0x80035901230480280801c8b07af1c80c2081debd0016b8810c08002830699308012080017f0112ec802c02dfd4000608002cf32eda8806443788000120800727001f8c802c0a3c6c00520800833043f208056083cd630000648058080c2210019bc810a1d87f00112080f6df00431480c00800b2994299c816a90191803a008020c30d126880a808200950011e880020832bd9000104800c0aa2c4001e918770007015249002063279dc010208252530006e0800a24695400080462f4002e08007d30326a0807808052a500033080240800a970a21988014080002b080017f35a34100304ac1e000060800b6500b7f48090d5dc6c002e08168c100262880cc08018eb0011408054080ede30049c8812e10b7e40130159e04046e080e747002400802609477bb000014805208006a300297080020b98fb100000480360808405000da080784ecdf000e2080351d00df2c806008007eb012714805a08017cb0049988002,
  0x57ebfc00d80203d40046080bd1d0098b8801e0800503b4d80c803608002dd58faa0801e079764007e0800949003708806885d728029408004252b04b080a0085d58f000030800c08006df467fb880504647c800280803fe90056e8805a19518c001827570c000208001a500c0808012088f27f000074800aba7848001e05b83c004808037a300c24c80c601b39001c405ca580012081919b000bec801e77f81800460405e4001a08559ff0002688028992178001e0848cd9000054808008245400be11124002300e70a000a80812c13000b90836a0ea714002408068bd000564803c080025f0191f48002088b645000068803c080a88f000880806008002511aac408048083c5d1000050803408291f10003d8800802f968000a01f20c000e02706800822063c4003008040610009b480800846c330000dc806c080467b005fec8036ab20600012,
  0x8c6ec402c8080227f008dfc807802f0dc0054081fb40006067fb00006080244d00963c80665f28d8014c080045d069d4080d2080259d004b44807c082519f000594802009248c0018d1b894002e08000b308001330314e900440878eef000110802e057a5c001408030710976dc804008015c51d1e648024088e9cd0000fc80300944e8f00000c8044081b9a700035c8094037524007e080a3490010f8804408010790d8df0801202d5b40004080cc1d00171c80420468c0003c715548006c080ea4d0018f081a447e5d8002a0800071026a8480960802029025ff881ee081159d0015c4807e080156714dbb080ac08004c1102a38826a0800cbb0388ec80780bf3c4000c080036d0866ac800853f2dc001208537a700008880180800301016ac8800c08136e5000b20803a08002953110c48092127f5802a0105ab800121aedec0004080c3cb0007ec80606ed024019267d568007a,
  0x805bd500f1dc802230ccf0002001f09000180800c95276b20800402f7480290385ad80054084ce250002b080ae01d64400b2c19e90001e080010f00ea24804802f19c005c68f33c00be121410001a13aefc00220801da50925f88030090b35b000018818c08003cb0509a08140093b8530000208060159260003a1d7dbc00508fe7cc01024655c801620800f4d002ce480100800161080029500ae9d00480800425010c1480800835c5300044c800a080003b080004704a8810012080a53b00273c8066080023b46b45080c8080002f08001b116580102ca0802ba30090f48004024474008c08001910e9a1c8088049cd4000e038de0000a08007510099cc80a209db48000c080a3e50038d0800215be6c002246d3e8001a7a73c4003a0800c6d026040803205623c00100800a1300a3ec8066080050305a2d0800e02162c02c4080006d05bd3c801c080085300d6ec8098,
  0x1b9f4011208130ff00076882fc0800c258a1ae08024080019903ad48800a0800cf10021b48080080286100c9c4800c15f064000408005c9042774803808044a105149480364c4698004808001c1051b08808208013370f40748054106d340060080da77003354801e036150000c08090af005fb8804208093e50001d4802a0813d930001e080300800a850de54080c214b80401243bff3401bc08000a7040c14813a07c38801840af500008c1732e8007008025810204d88174080048b0590a08054b5e13800200801a7d01ede8801809f1bc1000008805a0342ac00040aae5c00420800c8306cdc8806808008ad0025188010113a1800140a2170700001080d2aeddec00a608051cb0003c0824e080232700ee34810c08006ad00fda48006080154101f500808609e45c002ab7dea0008a08014d50542fc804c0821c950001bc800845ed8c0030058ad401cc08005770d7fdc802c,
  0x800a21008520801e080023b78495c800c0803dcf01d694801208004e1706bd8813e0807af500051c818c01ce5400060800c9590c108803208a994009603c4d800cc0fa3a00184080039717dfa8800c0802849004bc08012080011b049e0c812208001337448d88028080352d000a9881824cf09c0144081d701000e44800a6f8ec80032080259f001154801c28080c00020210f800be379f2c009e0b6b7001926f03dc02460a8460000408009ef00247880420800493335c4c8042080004f02ed10804e198aec00e608041f3006a78802e083bbd30000548018337efc003c0800f07009c84800612a9c80074022010003008007730464f080a608134bf0027b48074080440b005ec483dcb53ecc0036062358002006cad8004208000df03da54801808038c5032fec800a08023c90014708018089e8000841c3248001808003c7010098808a08012cd01a13c80bc,
  0x80003d084c24805a08013f9245d608032080cee7000e74804e0807cf7000c20802485f718004201d2f4003c08033b908848c8052080010f08002830929b90050080067fbf91c8835201bc54031808108730006fc8198816da4006c080321d0157d480c6080038f01c050805a08799b7000024800e0800acf002d20802a0804955001124800a083b0d100019880302663e8000208148130012ec80422bf430001297f7ec001e1500d00034081876f000528801408000b308000e50416e100168cc66400380809ef500348480600801ac9004c64800407b654001a07e328001c034f5000840eaf78000808066e300ec48800c08000df080035b0320e1033017c14002dc080a3550037188024080037700d7c08048080017534b6b080ea24282402ca6ad4880022080eab30025ec8060080078d00a464800c07ec0c0048080071f032784800601f650000c0825009000078800c37c1a0008c0c79b80094,
  0x15f6e400304d6d9c003e080476f000370802808001d3bf9820800cc9a188002408000a301bd8080ae0800a9702f5ec8012080002f087f0080a423981800780803631003fc8800a08003f50e091c800e0800ef9007c4880400996ead000018804e08e74c01020c9fd801a0080d5230055e8801c080007f57360080f64efeac00ba080015b0194a083200804e9b0246a0802808001150781b0808008001f3015a3080a006ebb000121000095386ea4802a0801855000a0880620800e2f002e048040080615b0008f48026080348100f9688196069624005003e53c001e086634900004080185e2e3000120818517002404821c080b45b00229c81d40800a49a9d5ac804066ca5c01ce0800d0f5779b080680804c1b0006a0802214985c002a1f5d68003808003736f821880c017f018001208009c74176d48070080069d10a5148012080002fcef3108012518214001808043c7004494802a08016ed02476880ba,
  0x3f84b000060857fe500015480040800cfb016d7c802408054a9017afc800e094daeb00003880900cdb98002a0802cb7008f0c80b40800287005e2480de07b7c000ee0800de5001f2c8026080007f35bdc880420805a1f001354805a080037305422080280800b2900a0b081d01b9bb000223304a4004e08000c7017d90801408f57a9000028801cd920f0006808005bf00aee0815623b3f402920800aed001bf0803c08004cd01cb488038039ce8000a05549400020801d87001db0801c035f58001a0817c17000704801008000b3087c6c804e08003fd143ce8802a3db33c00480740340050080080f0c04848034081393f00050481ca08626750000b8847a049774020401f85c0022082818f000108804808470b1000078800e137aac0028080472f02fdcc800e5611f0000a0330b400201f2d540028085993b00003c8090080b69b000354800890169c0028183c540030,
  0x8000c55e7478808c179cb000700801697001710801e65d174006e08009e3001b38803c4e6a40001e08005e703231480160800dc9007548801208008f900a65c809e12bb780028044d18002c043bd00018080035904b6a08054b5c67801ea082362d000594809e0801a4d00444883c00805db900a258828235731c022808026c90057ec801e023048000a2ebdbc00060800e3b01678880660801ce100e3c4801408000c71411dc8024068134000a080109305dac8803e04c96400280800ed1008a0c800e0801fd3000b80800a0ae5dc0024023604001208026c300d800801a1f9534005897fbcc000c080a22900018c80420802d07024180803c06a15800ae08012fd0011c48090451f74001808869b300006c804208006c50139f88038080166f000d18802e42a91406060a0e0000140807a110004a880280802ddf000be88026080019908001f30103250004038e5c0032,
  0x803c710005ac8078080fd550000fc816e01d6e8000c08006a10089d0808a080029302652c804a227528000c0ccb90000a081048d00045c80540817ea900009c807a080a7fb000aa0801c080068312dcc881080234a80278302bd80472029eec00380814c63000f5c8004083bc4d000054801a0800bf50047c8802a03e7c4001c080290301ecfc806608006bb005dc080540804aed003a3880121786d4006624b868003c080007108000d3081b110108087720004a080191b01eacc802421cdcc0006080763f004d18803608002ab206fa480180800c5f0021748010ab116400b608004a90167b0810c077ce8003e01afa4008a080826f000f9880d8026018003c082459b0001c0804c02e7e8008a0294e404f8020724000e080f56b00015880f00806a070019b880221003d400320800305ba9b00801008001eb0223e0803208008510bf204807e08001fd080025102f08100a00369c0003c,
  0x2903c005a0800a6301553080240d64c80040032e6800140800dc900b2608006d706fc001238b2500034080051173f908801a08f22a500001480dc08889df00003c8086024b90003a4148f400121ccde8000e0801fb50013fc844a08058030121e8800c109670022608011a51b1794806e10f0a80054088f54f00002080100807151000fc08036080913300060c805a08023ad00252081440baa08007a080fa7b000374801e4e8a0800ee0806fcd0006848008912044001208009eb023f388004b096d000f8080008b08004930220610052084bef3000054804201c21800060805083000c5480560802fd1012e8082ee08c38e900001481da080058f04af5082e8080d3eb0041e0801e46e5cc0018b62db4000a080520900102080620800fb3115ae48028080b9a10034bc80020806403002398805201b63c001a08001af135b5080520800ad90a71e4802a085fe370001f880ea0800a8100bdb48018,
  0x14a27c0006d49d3000c80800595009320808208006070cbc9480064b50700044730738000a23cb8c00140800a9301f4bc801c2fa8dc019208fd30013208000677b831c800ec736f0004215337400160700800008080422f0030b080ae01e0bc010608265f90000a8829c5067b0003a2b20b400a208056ad000df8806c080013d04614080801568c0000a0e889c004a388ec800640800043080006719adf10024080016708001850bed890002b8e23c004804e754001e035a08002a02882c0018080eb6300019c8016080857b000258800e08043b5001384807608000f1147600800c113e98002602c764008403ef5c010c1be1fc03de080011b08001b703c0c1000c08016a901f5d8800607290c006260cb4800b40801e2b00233080240800779156098802e06d34400aa08d0817000028814212272402100a7c4c0008,
  0x801a7b00e4c080440809805000568804608c6340126185220004808895af000030801808d5a0004208195a100027c801402368c0036081452b00035880101ae51800180800335375a68800208006fd0e09fc80940955b250000248078141fb402460802803005190802c0802fdd01c65880880800d01003f488008081857b0006e880fa681f2400606e61cc01ee080c0ef00152881300cb268011a0800fb30015e48090080151100723c80c23a95b0008a080b8210071d4804e08012df0c5020807e0800b1b009ea48006090d58000a08041350016bc80080826e810001ac800608015370dd64880360801ecb002eac809008011a70028cc806c295b1c00b20800cb300156080180800779404a9080a80806ff5004ce082a80801f85001130803008067030036d080107e4e30002608008330a38948124ac6d9400aa080112d01304882400800737175868819e0820b69000844802e080009d080012502f2b100020833c3d0003a48028,
  0x942a4d000014802828f2e400d2d0f90800320832b5d0001cc80d608522a70000a8826c0790300022080064003e0ff550005e0c1614015e545f4804909b3e68003e65c09c0042095f38000a0800259007cec80442268f4002e082d86f000300804419542800480a47080010aa89f80062080215b0b716c803c08a1f400226a0218001e080e83d0001ec804e599250008a0a3f33500000c804a08021b3064418802a44dac40042080dfb700019080940800e7518262880484b26e8000c080110501b2a0800c1b26b80026080059900485c806a08bc45b000018806608c3ac00500bb364069cba57bc009648cb18019808011ef0034a8800a54f894002a082ab9b000180800802a67000222f942400781546ec000608002a5793830800201dbac0042020de8000a0805f3b00c93c802a,
  0x8f6e00082080d8f5000534802a080d1d50035e88062082e8fd0002fc80c402c99402060800cfb007db082c476559800b4080146b00c1c081720824ffd000564803608047050010b0804208004cf01458c80480826b990002f4801e48c8a0009608035770021e4802a080b01b0092a08038080374f006c70809a81501c0008080404500490480de0669d0004e08000430393f4801e19cee80046080309100fbac8044cfa364004808005f3002f5c808a08d860003c11c3f800c05f9518002e081c055000084803c0802eb7001b24802404cf74000e511450000a080040f01a6ac814409b6b2100000c80de022ab805a8047fd800160825d65001134801e0422a00008323db000a2893494001c080019104e12c80060825b370010f8808408002ab080075500a14100aa08006a30054c4808a07d588000c0834603000640804eb702a4000a080b46b00015080ec788b780006,
  0x5b5640024040c54001808015bb00172c805a078728001c080095f5a69c080562356e400285323bc003c0306cc02fc4d7674001c0809fdf0001a4803c48d884003208057070314c080c6080a2f700032c80180c618f3000004801e080534b02d128800c080f937000ad0810e41339c0118080085901d43c8006080018d0aaf2880e01800011677e78805415859000880803865000ba0806c46e2e8003c11d6f0002a04bdec00c60800623dd75108102080dcc700549c815608000890b9400821c0872b8013808000f102254880a40801a87002db080060298f4006008048cd034e04801e1096180048080364f0319288178080004307fb18803cc40c500020080191b043990809608028c106e56481740800a970042d480d80800cbb001c648022080125f0094688006080035b2cfa6c8006080002924d770c01e1a41ec000e157358001e08004079ab2d480060a18700018,
  0x21070005408085db00270880b409123af00004080940800b893718f880da0d78ac033c7c884400040351b404d608019ed021458802808000970800191044b39001eb7b7540020233f14004c082fd9d0008948020184c3c000a045d80002a08028210456248002080b8a50080d880120801d3f00604c80a639be38000c8125e0001208273a90001ec805a1ce5880072080005908000c12369ad00380601fc0064157a64000608000430700208032080a9c10012ec801808082810003948046080a58b00318080ae0800de712f84c8056083633b0004b880c40d14f000b408002f56e4a088272095f599000014801208000ef035380804008004fd0cff00800608001670bd0b48048080e2af0023dc803ea0ddc800e80861589000108800e867b54002806f09c029449f794016e05d4c801d427c6000078080136d002eb08014081a2730004a8800c051230002208e08c0074,
  0x801acf0180c88046034b9c002c03c25c00600802bf303044c80660802065000f28800a30294c001e08344350007f8802006fb1800880801f49024af8801a04f07c003006718c002a6959e0002208000f1020694801e080006108000955239e1000e05d62c000a59b9500032080172709229480c601a2c0007808005030979f080040878b80014061f60000408015bb010c68801828bee80062a782bc001208000ad399d0080880800071080008b031171017a08004070101ac831e08000890800295065f4104aa9a104c000608001c902e4a0803e089bdc0006080281f02ff488048080edbb0001b8807608011c53b6364800e08000f1080011901ec41001c080765500025880de38af9c0008053f0c0084871e940006080baa3003128801e2f19c40018087e0670000c4803c0809af300038c800a083d3000bc577268001605d7ec00060807057001c808084531b280014,
  0x8003a11c3464806c0800083160074803c0800905006bf4801a08017e900ede08028080297505d0f08042093ca0300003c804a0801241031e58806c0802a2500c56081ba082f0e7000054800e08f170002e08d8040018080036d00f90c801a68b33000d608005170554f4801808198710005ac801a409e4000420829a910003bc810017820c02420cd418037e080007f18307480a0080008305cd8480060823e4300009080140802203073be8803c080341b0114d080ba07253c0022035208009c0800665004620801e16dc6400c209a1e000281fedb0006e080025f008f2c801e1754680024023470004608041650165cc8026080328d00c038804e08004b1247354802818d29c004e080326b0120f08050080546b001190801004c530017c0888fa300014880582acdc8004808020330010988036c493a4015e080b6d7000f10801e08011a100295c8040426f3c0636080017f3361388038,
  0x825d890003388396082601700034480e408001a300b98c826408026650d94148052080028dc728588006080a373000a8c803c072f2400485b896c004801d334002c0804c570028fc814e086c9cd0000c080300801e95162060800201ae7c006a08003a900c888800e080667300271c801608018ad0b22c0805402f89800e00ac94800a6080130700129c81d0080003d0a426c8006080332501b1a08034080065b1cd74880c2090c0b500001c809a08011833dca4080660800c950371f4805053427400a808023510993dc81c6080232f001188802008983e700006884140800a9f003710800603dbec002408007090b49c4800a1000007b409d88054080022d01ed808060080092b599ac0804e08007dbcd3a948032080021d0127c0802e10000ad01d76c800e0802e07008668806a6c9f3c0218a2871c01a40806109000e2480162fd390004ea75a1c00ea080025102cca0802605a38c00121676f00036a32f2c0010,
  0x80159701c55c800c06dd84004e0800a7f1bb138800408016151b000080260b96ec004e67fa9800360800f5b40de1c80062e7f20003a04f83c000c085b85f00003c803e28cd48010c7f0080000874bf90006a02d4d4001a08005d511028880540821b570003408012080116f0027148328080008901dcf4824e08114f500023080dc395f580014036f100040080011b080012511e111001e051d2c01460803c65000ed88048080ed790000f8802a0262ac000a3bfd900054035328002a03d02c002a0800c2f5c3940802add337c0014bdc5fc00060800d0f002ff8803c0803f7d0114408004080051b007f3880d80801ef7005d488090033438007408217ed000c8080fa0800653007d64800e09868db000010801e0804061007334806c06c9d40016080169f0016b0802659cd44007e01d8e80054024d40003c08001f30404d8800a349f74003e,
  0xc4e30001808000170d4a0080260802b4b014f8c808408018d700493c801c081aec00020a96d000fc0800161022e6880220801aa70029c480a207053000680888555000020852608000c76a986c8132049ef0005a0804be9002cdc801a080055d04e30881080800f0d0d3198808404ca9000520800fa302f7cc803c20d20400120805e5700b8b0803008007d300e6108024080de3b0031c8800801b718005a0c2bebb00000480160800ab581b7d880a408011ef018410801008032a70006f0801a080016724becc80540f8e3c00603922f40016c6d1280038bbba8800700801bf710f9c88716088871500001c812a7bb7d800265910dc00280800359985044800e09abc8100002080901114c0001802d670001008000b34d0d90806608005cfa1e2e4808a3fc93000380801a4d186a60801008002650537008044082eebb00009880520800d2b1fdb8c80140800aab001f7c80520803ff10016688026,
  0x8001c162fe7c802e08075bb015570801e0801a4d011bbc808c0801039003b5c80167e513000b408000e50a642880ae959b8c03d80800377008fdc82fc080fb0f001b04800602714800280827be30000d8802c080509f008b7081840800a9317fa48800808393650000e88018080017f00fab880160b9dcc0018080048119038c80960856cab00006080f6080037300dc2c8014084046300007c801808003f1005fbc8016080220f0d6a10804a02abec0006080033700ec90804e2115ac000c08000c704cb1c808e0800133275ac08062080689f00f35c802808000a701728c8062080540d01077880a20b264c00ac080062f09c78c82ee0801b2f00741080620800f470085ac803a08003470107b8832608eec7900001c808208000e90166c880c24c827400cc0803a67004bac800608938ed0000408016080052900378c802a08002f90117c0803057de6000a4080812f002ac8804c0800c0b006180800201d924007e0800d2b18ba80800a080661d01d8ec801e,
  0x800065230f6480980802eeb000f3481fe090ef00318080003b07a1e082047f3e8803060812f71000124802e0801aff002fd0802606c334000c080018d011abc801e05b090000c3e7c88007608018550024548018080187d00114c800e0805afd024700807008002770bf9a0801808008a500381080060804f63001eb480300800af112897c8006761208001208014e710a2ec80149c22f4001e0800fe922fc10801e39a04c001e08049e10148b88010054228000c2b5840001803d71000803bc350007e08b662d000034842a060e4002760804ac50009fc80142986f40006080021d08002a100bfe100280447f0006c08038cf000c48804a080033b01d66c803ca6af5c00160e85c0006e01b62c00f00801c99000a9480220801e1715d44080140d4fd800f0318478002e080a7b900015c804a0800f25001948802a080088303244c80180801d7b00079c803608000c71904c88036,
  0x66d16c001e0800a7b4473588016080980500018c8030080017b04b264806c080018d0ce07c80540f3a2c003608001bb04ae808002080107b03aad4802208000ad1001288042100001108000479cb635001e080481301cf9880a46795b0007c080be270097c88074081b82f000310809008000bf013310801008010c900cc30802608081890028fc800c175c84001808095270013dc80546bb6640160080fe9300105c81080d53fc010408000c10aa56c862e08002ef2e8ba08018080006702fd3080140800a993fc4e8801823de980018067df800580830289000078802a080006d046cd4801e08009e3004ff8800208283c900013c8040080063d00246c806e0356c800d8080975d002d5881c66f909c0056299560002e08007450f5a3c800c28421400421a446800020f1f04001e08009497b3f688004080959b000c60801e01f32c006804abfc002e080061f002718800e080016777b8048004048384006c,
  0x801e89007128802008005c9b3d5088090081ebcb000338805a08dbcc004e0800c610047a880240c9d700016080157f014dfc803c0dccbc0032085048002845efe8001e0805afb0299dc804ec6a4a0006606aa7c0036083c880026026c5401003cee140036bc235007ee041e1c001c69b8ec00020804e17000508800c3d2e0000220800f5300483c801419cb6400221ccd100002a8f4dc0010081a1b900030c807a73ce28002808011d7306018800c08177950001b08032080b26d0011a48076111d8000fc08005f301bf18804a0800b5701121c802e4890d80038bc7e38003c08020c300343080a20804261002114828613f9e0053608002b300b63c801208042cb001c7080360a68a4002e36e4a8000e08001b1080028d018c1d0078080118100823480040833dd5000054806813097c00166a9b78003cb323800026,
  0xad2680096080018d1b50ac803e0807a93018c4081300883a1f00012080a8080f877005f70803c03b508002608042050073dc82ca024c68001e08003d10083d4803a09558c1000018815c2ba4300030080024134ed5080ea08002e715879c802002fdd403b42205f40042080114700daf0801e08001a500af6c8010080010f0129b4805a08002a1be1ee08036082756300057c8032706e5000220ca374004e0809f3b00087080cc55fd88001a607d2c00d608a82800a80801dc5068b688038342a7800489d8b6800460800bb70028148062080022308002830092d9001e0803e8700749c800a16255800060898e0d00002480120800685009dc8800801c13800340800b930157e080a8080399b00069080800a55b000820800a5700977480b60b716001301000025080005980e201002c0800287787598856408026dd0158e08028080458f03b0d08048080004308000e9a1220100205695c0006c080db3b00066880d0,
  0x80017f012a5c805c0800f5b34138c803c2907bc0352080079f027e5880da08000d3080025101b83d00d60809539006b88802c18d96000ea0577dc001e08023510f7d90807605f3ac010e15e118002608003cb93087480346903fc000e72a7c8000a0808af5000aa4804a0845500016cef4b400fe082c5a500080880b808698ad00004881ec01f0e000080dd750005443dea80076081b1b70015cc80440800fd900f7fc80700292d401801cad3c00780800cc70421a4800e0803bcb0095a880be0809725000ef4805c0802b9702addc802808000670addcc800250fa40001605d15c000e048e980064bb5e70004208002bd047e7481ac0811a3b00361c82ee31796802aa05a324000608006a37320a88044b328700006080380b0411dc8004379a7c0038087a4b900007c800a089c0a7000018800e10153c003c0833b0b00023c809c080370702ad248022,
  0x800b2300bdb080961e8df4005809376930000248006b94af80006080031308003df006edd0026080eab90017f0804008022b7001a10805a0803865009edc804408144350012ac80043e9d3c001804c53c00560654700024025f5800040886e000180800115094d10809608007e10022a4801a366fb002ec0db1f800964f7214007a084f28009a9515c404ca08439670000b080120813d93001c64806a0805d3d000288800c0ca08000020800f590e8eec800a0841c800020807fcf00250c8042049660000c080058f0a9ac880c023303800460800f29028ddc80080894a4b00001c802805c1e4001408001df01e6748010080076100dc5c807e449bc80008b46fe8000c080015d00bbf0804cba4ed8023a145c4401080800b11021e3481fa059f6000340809bf9000f488056123214000601bc40004e08011d100196c801608009859bd5888006,
  0x133e90008008006530031f0801e08002570167bc804c0973e1300000c80060800bdd00c7b08062583cc4005208006ad100e78802a387e34002008005cb007d7480546a157c0004080f20f0026f4808c0810a830002cc800687ba80007265740400c4080016708001df00b605004804257c0014b2ca14003629927000280800a4901296080746cd928000408005150068708014034fb800240801ee3008fc08012080046902603c8046081790f001650803c01b6d800960802c2f01bbf4800e0800551065bf080d008158b1001d108158080a47500068080cc080060d0342f8830608014cb000fec812c12e70401b608018d114b798805e0800083239bbc8050080062b00aebc800a19f2d8005408001f3017d00809c1b94f800260803ea10004b4800a08026ef000d38804808002236cbef880120801d4b08e9ec806002cc4c000c0800c2f1cb72c8002083828004c08002f50132c0804208f15430000248056,
  0x8002e701eabc8008019fcc00120801b2f01b26080c00800859007d6081a2089520700003c800e081102d002c008024689548010c08010b12333a081e20bc5fc00400889489000054801a0800e3b0298d880ca0ddf1c00320a87d0003a08004090b4c6c803c0725c4004e0802c5701a8f8809203ad0c000a08001cf00a6b0801e0803b7106726c80380326cc029408063c500f424803005f9b40010081280b00195c803c08035650046bc803670eb280014080fabb001ed08046081415500014481460aec58004c0800175026ca08018080226710b0f0806802cfe00010080079d009540803804051001566a505c019c08006a100e25c81260b0a600048085d8f30000f0803c0d19e80008081cdc300036880720672f4000608025f70ce96880061a7a24001e08001a508002ab03ac9100580800481008ee0809c087c7804b60804f7500078c8050d41d0c016c8d6c6c002a,
  0x806e9f005c5480040c8db400200e630c006607b0100006082af910009a480520801e8f0596a0802cd25428001846974800246580f00060080033b026e30800a73e9fc009008043250004a48024664eb401ec080038f0805bc801a080490d0244d8802ac9dfc4001e08018a70d2c0880120c3dc400540800833112abc80060802d9d000a60803408018ad0b5ba880e6080cfef00076c8072080040f004ef88076097bfc0120080009730053484d013c97c006c0692e4006c04292c000c383b3c002808030370364d4801804f40400060807edf000258800e08006bb0050448006177a000012080ed550013cc800608017f5000a90800a03a29c005617953000520800b51004a04802a366f180012080012515a62c808a0801e6d09e160805c395638008a2412c4006c21b23400ca081833d00052881ce03a3bc006e080247d001d90808e,
  0x44bc8005c031bd0012a083843500008482762f2ad0025a082504f0002ec807e4e8a40001e2a0ddc00120919a000180512b001ea081167d00045c81460800a31001670811a080658f0006f4803609fe50001205cf2c001c081a4ad0001a480120801b4f00c750800c39faf8001204d5a4003c0800493182d3c80d202941800320800b8d0235548042063c7000d2c3e534001c162d8c00501bf7fc004c2575bc0002080050b00dd188030053038004c080015b03a560803810649000581275c0002a080006d1d4a5c80084cc49c03400802a8b001644809e252460002e01e7ec001e154878009c0ef970053a39f93c002c0527d4001227b6e00018056a70001c08006a195e24880bc0800125015400800a0808c1d00288c802c080166d00338c803a080275f00a1a08024151ae8001a,
  0x800407003750803218257c00408a8ebc02100237fc01646827a400cc08033cb0020b4810e2a25700006cba62c00c05a427c0070080016100cda4804208005571124a08048080012506e3708072080bb09000b9480440800c11019d2c810638c5f8003696e3f4007eaeacb00024d45a5800260806bdb01286c802406fd1c004c01d66400360807e55016e3080ba080004704cbe4805a0802b99002c8880200800cb50040188148083898d00007880f80801d891ae948827a0805dd302c34c803812ccdc000c08069b50108c480be04a1f0004a01ae04005e10001b1015ba081c450d458010808d0e730000388088a5c378008c8d0fe0001813613000be6206ac009ed02e7800d00f7008002c08002bd9c9100801001b8a0000e021ac4004008010030668f480660801367015978800845b6c8002205d3e4001e,
  0x8029ed0049b0806806ef20000408002dd77eab8801204239c00300863733000114803c09749400d208001c100ece8800c08065e30014a0801e045d440068081d05900013c807608007e1002598804e08001af1910f4803e08df70300001080fa03a2cc000609a8900020a619900028080136d068880801e089547d0000b480d20800515202ce0805c2f6c6800e441bae00256080010d0250ec800628e738005499eac00024063228001402d130005408218e7000218800408004a90edf6080660cc474008a64ecc000380ef8700040727fb000ba080029319c5b4807a0629f800520e5d04003e08015c500204880046eed4000c2081bdf700061c80300801933001cac800c0804789002ec48016ba7e180086075734007002171403d208ecd7f000018802408035ef004d4080140801777000cc8805e4dcd9c003808005e70088b4802e,
  0x77115800367c44ec003a76aa4800de080181301302c810e08006b9c0b46080840819c930004f880502c33f80024ab743000180816a1b0010c080060807d63001504801608f021b0000188092020cd404c00800119065bd48018080399500384c80480de06c022808006c515fabc80aa08005b303388080d809edb0002e08019a90088bc8096080148d0049088062081070b000484800c080fca7005c84803c2ff30c00040a5db7b00000c806e0803c11003f5080160801d3f0272f4802a0804f85009630800208019ed003f64808a084bc80010031cf800020803299002e7c805808001bb089ebc814405ceec00082ef93c000a0808207000ac88068080008304572880580801af30a303880660b76b400e6094880d00002081c80e53d001b622a9ec01f8d5b11c010e0804dcf000ba880f6080078d001ffc80601503340058081f31300078c80020803871000518802e080060700d6748036,
  0x800097350a7c80ac01a8ec017a0800ab5022c8080ae028a4c00da08000710aa7d080dc0800dd315286883ba08006bbb33fdc80c80716440004081f463000e34809005169c0008b44574005a919a3800820945fc00020800a1f001ac0802a4932bc00280cf99c000e01b200002e0818f370001bc80e6084d18005e0800de7001a1c805008006d908c174803c6621a4006619fbb80064024db001580804bf7003dc0818c0803bb903c5788084064ee0002831d430002a0800209028614800e080017fafa5608084044a98031e09e81c026815341400185d5ed40060d1b0ec00420bb968002c0800c2f74c500802808033250008d080180801fe1006a80800e298694002e14509800480815fe900043880366eaa2c00080800e9b0047848034080092300680480060fb83800083a5178007e080052f534ba48072,
  0x800a8b3d3b34804201c2d0009607f38400e208000c7032b20803820d23000960801dd70600f48072080280d0b6ea0802e080103d003f848090081adc70002c4814009189a500002c800a08000c50321f0803c0497e800da099ed4005820682c0050082a0890007e480d00800b990135848162a380f0019808000ad01a7c080b408011f5002418802608031f70032cc802401dd2c003a080011b04b27080240800d0103e0e8804a08001cf01972c8048080041b91397c809608013d900132880541bd9300048080040f00b1808334046848002008001390176f8800c080035b77a64080220471fc008650bb1001e008085870052f0805a01ea040030080a8e500067c8012085c575000058804c0e7ba0002c01be7800460845d6d0000fc800608000df03cd50805422c54800e00800f310051f88076152994000e083c40900008080400803c4f0039008042030d7400b42086d400a4,
  0x80065b00260080040837847000288806e030f7402b80802d1d01a8948150081ce89000ae4802408125cb0009c4800a0803775003b10808008018eb001bb0805e08002832f7da4802408389270000848018058c440044051cac001c0800815010cbc80724d6f280024080017f00ee50801e1074fc002008000a7080015d050fb5009608005150f656881ce22231c01fc08025ab0007bc802a0800b2d009f0080620803daf014b7c800a194da8001e08020c307c95c804827765c001a080041b0c8fd8802208034c90153fc810a080020900bc5081680800419030800800408b602d0000188020080102b0f6128800a08c73c00186a653c001e0845b810002288036022c1400381a9054000a4286b8009c0800035080004f164971022e03d5fc005c35edbc004e080224f04fae080a001fe60006c08000c5039af8814c08031b1012b30810008005c90038d0816e080d77b00023480361ebb980038080089f002b788012,
  0x1ba038002a6369fc0012087a8d3000060802686b0dc0048256b2c000c080375d00066480760800acf0dd3408030080002908001b11000e100320800c9d001bbc804e0821df30001608004c16db8004802089800240810da7001680802a104094001a516688038408005cb00379081a808085fd00bca080420803f0b014bbc803c080a1c500d65c801a05c2f0015a0805d7900551481e2835a38000a0800083080010103ebbd000c08000c10800259132e350140081435d0002548004460e54001e0f2ec8000e32aac401380812e2300010c801c082d8d700027c803008001070142bc8030047bd400140800067080008b3c301d00420c18580024080009d019910801e080146b0b0a04800c080023b00a624802e08002f9004e60801ecbfe5c0014080555100852480160800151281a90806c0800b8902b48881b0080541300034881ec080025f00714080202321000024081a197000118812a1e5574000208000d31423a08030,
  0x5eb73000222753040030069edc002a0802b31000c48808a081594d000444800204576000d6080078dc8528480360809cbb0002b8800609558c007e080ae05005880807208022730020348536117110013e5cfecc03420800b150017b080240b4f2800180368d8006c6291a0005201b5c4001808000653ccd44800608032b7008d0080060800409040bb4803cbfff04000c46fc8c00025c10e0002e08012d108979c80087c59ec0034080010f08002c5050fdd013ec54d5000200800ab51937f0801c0800b7b0091688048024d3800027096640010080148d075ad4806e08021af00eea880040800fa3012300800c18cca8017c056f50006c080024103c9b88276044924018c022ff403ba03ed2000462eb4ec000c8af8ac00240800cc73e7114800808004d5cac05480d236050000520809da500792c806c08002f50fa6148036,
  0x8005a7095ebc80080b2624001cd2a464000cc3f4740078312f540018080032b0aee4c8168080013d08003b30287dd017c0ad7d401da10e9680514096ab0003e24fbe4001c0b523c001e08001af076800800223f2e4001808001fd0c302c8012840f38004e080017501976c80220800757010938800e0c7a4400ac08c880f00003c8018081d08f000eac800808000ad017044800a0821e2f000300802a0c8fac0056080061700dc00803c0801835007148808e0801acf073c7480420a70e80006080045d04791c80ce0800139012ac0801841e0f0000608000f159c98c8046080027727805882605d05f8060690b7bc007208001cd00c4a8802e08020e70493a48026055ea0000c048008005802d1f80002080251902344c8018089729700001c80040800ad900249c802c080137b14241480060808d29002e788004c96390004808004430189608030539f400008,
  0x80beb70001e88010080013d00fa98802c180000b08000893abe0100880318900078080001f0f24008018080204d16539080060800647092ebc803c08003550e4c2480180803af304afac80560801c73000a10803630743c0016080771b006228803808091450002088022c42b04001208000a70a83008048052290015008117130000f081926b0c040098080644f00098c80b80800527038d3c804808004a301737c801e08003b93708c080502b5b60007c065808001408000e3508b80815c08001a308005510092a905e2080189d0b414c80160805273004a888068080016f02ee68804254356c0018088325100005c803a1699e000c608058270023dc8030594aa400200800199023f8c803a01f740003608052ff001884800c0800a49058344801e08000c1014880800808008e1019f108078080121d137980800a081d72b001b3c8030108eac000e0876b13000170804c0801087434478803e0801b6b02bc6c80160828d350001b0803608004436f35648018,
  0x6a0ab0000c08032d1009c888018080082729408880242ab6e000060904801000014800a08043e10003c08048162030006ca0f2a8000208196bb000124802808329cb00005480380db46c0048023654006c0800b890026ec807836826c0006080aac5000170804ca5b388005c080035b03ad608094080189b0e47c882fc9de740001e140bdc009022fba40028023cac00241b25bc0030082dc31000234805008008693dddd481ec081399f0004e482e00800ac1078ce48020022fac0058062b74001427e1c400d608010790378908056112574001c027bc4001a080008b0313488004080091d00ff30807810a3a0001e39834c000c33a554010811cebc00180622d4000608165430006c0805633582400301f95ec0522080619d00335081ce08009ef001e9481aa0800043080039712688100660eb814000a08022ed013e608014,
  0x9757800ec06de700058080037300d4408014080135d005b788016022bb400fc0804b3b008424818808004c7022e74804e02112804b0082cc030001a880c040895800281395a8001408000430761508076080016701ddfc80481f22340104dbc53c003c080dd690008b4803a08007610477008030080042d00bd60802610f73c000608024df0a3c58804c11ba70000c0d13b8009e082ba41000064801214e6a8001608000bf0d587c80440801d5307a53c80160800089080025901d449005a231504001804e4ec005a284040005a08003c700711c802c4e55540064080263f02a9848090419a5402820395b803b4080b8eb0026a080800801ddb010ae08030080060d042500800403349800c66ffc0c00cc372da4018633dba800240250800044080abd3003c6880964d3aac0006080029502a340806a067c14000802ae8c0036,
  0x800b3f022e208070080100f0810c080440806871010388804008031ed001d58804e39a86c003e0803aeb0011208076087675100002486c208002ab03cfb0803a08e087f00003c801408010a300454c802a044a400010083301f0002a0800ca4bcf8005c080013701d0f0802e0ff0cc00380809e3b004c0c800a082b300030080026b0d641080081623800040653a00001e080283d0c468c801a03719000f0080473902daf0802a08000f100efb48010084d6fb0003cc80420801fbb0490c8804408008050776b08028bf46600062230654000a0800a61029478804e1205c4000c0816fc7000c6c816a83ae8003400cc3000018a05c90001a76255400220807a5f00040880546be5f0004208116ad001bfc805a415248014c080152501c2a081ea080010d02880c8044080832d00079c80662a6fe8000a080032b1ef1a48054082788300051c800e15a66000060814e2d0002ec8046,
  0x225c68021c08007730e2090802801fc20003c81f67800a22d0804002028a0fc053a9afa90001c080020b0631c8802aa0dd9c0008080051701d6148004080135d026c34803c0a3974007ed6e8b80080028b08000c08000290800095084581000408010c100457880241e98d0000c0800be109c0788078080058f002e08803e083f1190004e480180d387c00049f150c0006080649f0018a8801808005c902aa98801e6faa9400a808000fb41d96c803c0302dc00323d62b0005a08015cd0010cc8102082e37b00015881920801d210d672c809a4fd7c000c808002bd28d87080760800f250e1b6480600f96fc006e07d0980010080442900853880740800d21327b20800a08001bb0211ec80360801fa500d560800e01a69c00484bf884003c08011a70f34e480b8080009d01c0ec80547e3a2c010406a12c007008066410004ec8012072fa8005c,
  0x8000d3038c40803e080017b03a0fc80340436740732091dc83000018809c08000130e31c080980802f45004610802a080d60300055480060bff90000408003590be2788042080010d021b4c80d208000fb076980800249b334006a080208903aed8801e0801d95184314803e080079d014410804008013810457b0800e08a731d00001c800c08231710003ac805201a7a80020080357106608880a006eef8000eca77ec000ccd9dbc000c0850e2500039480345047ec00685f4b9c00a20237d0037e48cdfc00ba080429d0038e0824c3a28c8007c08004450127b0800c08fd357000048809608012b50447fc818208003d7013c1880b22033c400420a90e0002470e1f8000c082461d0006c0801208003b963aa4c802025cfb40006286cf0005a0800b990a1d7c8028080022d2cc73c80784571ac00540983f400021453f000fa6da24400e00715b4002a,
  0x23c40000e080014b00dd0c80dc0f2f7c003c1443fc02f00809841000b6c811883da5c005403252c005c329ccc00960803e41006a1880580831b6b0000d8805008021730f65388052081ea0d00021c804e08055d9006d0880a40801ec7012680818c046fb8000601cacc008a0800de5003fb8804c080591b007950812e03104c00220802d1f0a2db080dab9af04000a6918180060071628003e089534b0000dc805e0808fc9000f308060abf630016808000c70ea9c0806e4eab7400a808002ddd50d9483ee588dc80024048d50000e01a8e4005e027e88003c08035510370e08018080011b08001a501029100480801223007fe0804a080545f01f89480be08015cd002b508002080008903785c800c089fb0900001c808a080031d00622080ca0801e89000cfc803e083f6c70004908018081354d0011e0805a1f63c40010093e1c004a16704800be08007e10036fc801e,
  0x808f3f006a2c83ce08000b50262e881c21ac3ec001c034b2400122465580066084dd1700027c805002c78c00123fde280018080570b0168e88004021f0000240675180012044b14000c0c827400180800a3d0a37ac8020080210d000d0c8040da30dc018c080026948c8948248080ece900198480420802bf3001d60802a080079f04691c802468549c000408024af0103a4803e08000b30677c080588e1d30008013277001ce0beecf9000004802a021760001c080021d030dc88078080ce2f004de8802a077a3c001e081f5af000678805a08c28b5000024828a08049690020e0814406f7b8004cceb20000600805c0f0003c08002198464000a0802033141708803c0800cc70036f0800c080358d000f48803c624720004208022210a60a4804808016af049eb480260aa140003c080038f045718804608002ef00828c803e13c9c0002e1beae400d2,
  0x34b6c00800804c990040b480a23823a8001c08008230fcbd0813808018670009c0801808004254993b08068080ce650092c0800602a8e40028080157d017d848018859c2c002608000df016058803a08012bf002244800202e810000a95b4c40012b312280032705a0400341a9f64000e08018c7141fd080040815d130001f8803cbd177000246c75a8001a08055c9000e9c80702516dc0030086aadd00003c800eb99e18023a04edac05c4605a0401fe080035b086b00803a08000bf81357c80060802fc303ac8080780800acf678390803208000ef06a91c80180803d91000b14802846f89c000609d0e0003205c4ac000a08137e3000198804e0806109001dac800c080e0f300051c8018083d70f00006c800c080040902dc6c800208015050daa28808408cb9830000208022080004f1760dc80a4cadb1c007e1183280028aa35680158041af8012a,
  0x348a8002c500000298cd82c08208413bf00009c805a08000fb08001df019a890012080089b1a64cc801227660000201052c0003c53f318003c0812497000190801e05fa640016996a98002608001c157272c801e0285a0002208007eb23d42c804e04f5000048a638900018046ec0007a0e61a4023a080061f2ee938819809c801700000880dc1eacb00066b0537402c6084f7e700011881b63fafb4004011037c0006080016100a7a08024bc7af8001e0809cc10019ec80561c7ff0001808009e300cf40802209c1c9900000c80840802a97001b6c8096b19888002008ccfb3000068801c0800d8151621080020804061002284803c080003b062954802a0821cd100008080040800e9b005ef88036081003f00150c802404287c000c0801835002ea4801808152470009cc80080801e1306f724807003369c0126080217d00444081c40914b2f000028839608005990fc7b481f0,
  0x301e4002a0807d000880800da3814f2080140805d67005618803caf5a0000d008001eb04eae0801401d69800480954d3b000028846c0861e3500009083f889a5e00064080dda10004c88014083da1b000350803c816b480010080653f0002e88024080033b976350800e08013f30483f4806008120a900017c80120219b0003c137cd8001e0becb4001608002ab398cd0808c08005a702262880040800e171c191080c608098cf001d7c80301faf7c00120800139a94400804a080100f00d09c803418066c0038080875b0003ac801c0aa88c003808000b502790480f0086370f00005c855e058c1000520804e8500ce7c822a080803f000808802408000c102a2b0806c080033b048e788070080772100e628804a080393d00077c8046080345501d38880320803fcd015134800a08002a108002f5017dc100120806a93003d5c802a107328000616301400a80812eb300020480a2080011b00dbd8801403db800094,
  0x812f49002fb080100801597000b7080a8b754c0002009b800003cd22c18002408001bb08001e700b541009608002333d9924801c0801fa5069a2c800608000f108001a3015031003008002d70ac4d08012041424008608045530020c08042080ac7f0006a4805807d2ec0006872100004a196454005e085287100021080b4080e68d000b28807a080f17500018480040409ec01460800cb90f5840810c08057b5009408817008065110002a8800408002092dc0c0802c0e32580024081caf9000860809008032cf07d200818c2846180168892288003a3bd39c0116080050901637880b2476e8c0006061218001808002a1010ae88048c06048004a1382cc00a6363fa8006c080101f039390811ad3b2c400fc23e32c01385ca654001e08003a1054e2880240800095080009d046231000c04edc8001a14e694001008011470028ec800e63a6a8000c0804e1d0022108066,
  0x80013300fc0080200800dd5003ac0800a710e440002080326301847880482df2c800400218e8013a06f40c0046080134f001f0880d216b7d40062022f10005a080017f08001df02326d00c6080002f954170804003f630007e8b5e1c00860800ac10319d880307da758000c478ff000060861fe5000034800608063c5007ca8804e15324400128d0338001c08001370e43608098080116901ddd0807008190d300009080d40805243020b78804c01fd10004e0800751a3853483b64b69980006080d7830002a480400804bdf017b4480d4080035b015914803c0800bc30e2bbc800c0804229008d74802e04771800061d31e4004a0806e89002df88024080038f005f8081d4058af80168156a7800de0801a6900db948040080008b03a9ec807208004eb077568800c08669e300003080328e21c4001001a8ec007208012d1016cf8814608003df4afb3c838e0800fb3041dc08008,
  0x8000970577f88006080002b2a8c94805004090c007c0800859007c2c827e329c38002e0800e59001584800e080be09000160801c0800ce3001ba88002aaa304000c080048b1e7a5c80960809fa30093a0803c1a1668001008028bd0bf9288086032c24007608020510024f08002293a5c006001f66c004e560ff000669314bc006402ef2c02b20801e890f331881bc331680001e0d47b4000664a5c800320800f29050f8c809006cc340018080baaf00104c80062e4428006c1d07200190080017b020b8080c60819f85000f3c80c60cd098000e0387c4003008004190ae5ec803c1e92a4002a0b4f20003c0802ed3001a08801c0606300014080bfb900813880120d73540040080650b00482480de0807c3700166880f808034ff0103b883f40801619009930800e082d80b0000bc80667b3ba80034299340000ca81c380054,
  0x3b7cc004e080012507eb40805c7c88c800488d836800348846d006ae0803dbb00057c805a454f8000300802e9706102080080860b0007c08007c306fa38801a04ff24005e08005b3007b18804a092564007c40a424006e0800b650034c080820333fc008cc8591c000a08b104f00003080240802755027af88050080a7d700ba28800a080222508bfd4802c080166f0bb004800608006a10c1c1080d801d780000a06cc24004a0804e37000c8880220800dff09cec480660800d85001b7880620803c53043e4480a00800fa1013c5c81fe0800713008aa8840808003d111b8a881520ad39c00a6080029500814880900805aa9009078800206473c002e080251909c018803205ea7400284bbe1400120800e3b20c25080140801d990131688010080022d030d9880680242d80006b3c62c0054182834004c03042c003008006a10ec7e480c00804f910003e4805a,
  0x844401000474801839e754000608000471393e0801201c92c00501d97ac00600848a1f00041c802e08000b501be4080c603b8ec00a44a0cec02440df8b400022e6be001b608019ab00662c80f603e498003402346002d043ff80000e0801ba700e42c800a08010730169b0804eb62dac0006080010f08001370977b900560803307004094805e493bc00002080019104f13c8004080008b0b484c808a0ce7600084ce99580038083b621000208805a0800107016f1c80400800581002b8c80e64cb908021608330a700056c805a1e2c68047e02229c00360877e00002080baf100028c80a009273130000248018c9341400368afa80004408005ab0061a8804e07148c000c08d2c2f0000148028d0d70c00c2094137100001080ae0a59040034037e2400de080570100ebb080140829a37000c6880160804f3f0050ac801ab433680046,
  0x8009592a448080160802327001dc482100467f4004aa869a0003004c7c0008ac5af2c009c2a1ba401000801145120e948302100010f08f4d0804866ef200034587e68000e08006a3006c2c80040800c5f0b88b4805008024f50a6fb48048027d84006a0801d71008bb0826c0818af7000578805e0800071081f6c800805df640052080624b0004c8801e08008e100402c8072071c880014458cc000540800fad0033e8807808ae1800a607503c0018081eab10008dc80981c405400280800cc707770c8042080064d1bdc08800808008db65bc2880100800209054d38801a17d464002a66829003de6b5474006c0800f590ca9f48076d409d0002a08005570159b480e00800e170c1d74825e0808acb000820800c0801475007ce8802808002230114a880f608003b319677c800e09f190001c2a3e880036325c74007809551a900002480360801b47002c70802a,
  0x8a7da300002c834004b234000808038c90022f4804208038410090e0800436a4580008489388001c9f183001260806f7d00708c800c0239940006050be00032080f9a90044fc80120814495000998804208007c303baa4804c1ae794002a08083650008588024025b60003c080006b0396d8804808000b5037cf8802608080db0022e4816e080121d0f6850807c0a666800600802173020988806008001850163c88002489c7c005208009770018908072d3c554000608d8e6f0000608072036b34005c05475401a2074700008604904c00e4a8370c016c08021b306a704810a0800a6f009ec0807808071c9001270800a39f0e4001e080000d080001126ac01000208ba54001c04356c00a4b4ee0400220cba180024047490003002469000300942f00102080797300075c805408004cd09bbbc80a201adc0002cd3fe5800b4,
  0x8108f5001d4c80aa08016e5007df080121e398c00240802a4f000c7c804c08001f30da0ac801208002f904f09880362c78340032500ae800c40b4510002a0817e870006cc8062080b72900072880240800641023e70801e1abfb40708080496d00061480300802c1707a3cc801c080013308007cf011a6d00123aa358007801e4f800060801faf1163dc8042080010702c538803c9082b000320612c4005e7f5cf00006100002b4a0cf480129b5200000c098328007a080067f011cb4804608032d1000888801408002f900d940800a0bcba4013e0818fdf0011d080485f6ee0001404e8d80012080100f0022c4800a080371b0030c0803c080178d0335b8803207392400788201cc005a7538c0007808009a3240a9080640803611001068800c0809469000f308024a38228006008025bd02ffe880780a3e180182080010f00f424808208001df0384f0802639279401f8,
  0x441490004c0803307000d38800e080233302f284809408002810b2d0480260805ffb00056880520801169483f3c8084084a5750004148278080024101779480a808a213d00007c805804473c008a080f0c5006858800e0814d530000c4803a080052f4de33880360800b3f038c948054026e74004208014751c3530803c08001f70cffd8809c112b00001813347000300800e8f0017d08002081c45f0004548036080909d003400809c810d78007c080163d0993f080060802a010007ec80060802ba3027c18800c433c2000060817279001314803e7c1de8008e38931c03800809d55005f0c8028080236b005bd4802001d63c008e080095f526e90808c080020908002f500a779001e2d9bd40016023850004a86146c002a085bf3f000028800a0803e33005064803ca029cc00fc0802db3003e7c8002080040f071560800ad945bc006008004cf00bcac816a0803139009d7881d208013df1fc44c800c02394c003c,
  0x8006d323409c83380800a99010c5481000800a9701226480020e7aa8007014f8f801820811aef00017c80220913c8300003080d2080b95100345c804e080009d3dd49080d403012800b8080060760ba4880a4085904d0000d0802e5ce0440002251b10000c08053410057b8808217b8fc00380801fe70055e4800608002ab0076b880040800097019590800608004eb064d4c806e080023b00bc38808a24404c001c0800aed004e84803c080083f01d22c81040801d0908869485fa01d3f800b405000001da0800329006d7c80120800fe9002fd8800c080217d001a508054080823f004c2880640256e0007e0805abb01dd0c800608042890007088048081cb73001bd8802089fd68000408001671f5e40800609c82e700000c801202a8d0004e0671c400125bbc90006e0c832c0046020fb8002c080024b047b90802e29c01c001e7f651800060805e390005ac80aa08006231ad87883b4,
  0x8000df01491c807e08002a10a0fc8800e1cd05c00282537ac001e0800119044fd0808a25a76c0006043110000c3479e800900654d80044080004304c2b080a250b4fc00041909d4001a08b5b5b0000708004080804b00c6a8801806ca680006767d2400180d260c0042033c780054080433900f93080660805c09018e4c800e080f661000698804008001f7007f68810aac83a40192080031d01b0d0827008071330004d08082687abc001823f784015038a0e4000e34528000040800949706a58800612420c004244b7e8006008020b90064c880862e643c00041de46400184c8444000c0803e2f019a34800812d64c00308b99940016511d70000c03361800080801faf0013288030080e56d0014788004086488300006080300800d851a1840801221887400b4080010d45d92c800c08002954a498480a8,
  0x8018df00392880121037bc005801faf4003c1338b4002a08004cf0f2dd880603c9d680078080030504cae88002080006504685c803a08001c100dc8080480548d00044080010f080014b1b5c9900a0080d2bf0002b8804a08139b5000644800a0800d81025c80802a3acb9c0030b115cc007e082c52100033080aa080138b1a0d94805402c15c028616777803b64997bc002e08cd0000240800ce500dea880480804115000738804888828800127551e40014223ed4007602742000363bc484003208000e3057e308046086c4d900014480860f2a88002208000650dbb1c806c5b935c00c808007b548aea481ec094964003008022e100382c803a081d4790008a0804208003fd136efc80aa082f89900015882e20822f5d0001dc82a6082735b0000c88018080098f00936880283ad2f8000608000a3019a64800e03d250002808d840005408008410112c88042,
  0x80184d0038a48052080c2b3005dd880a80801499023e38804809936b700001880020800923c0ff04801e0800a7b235d18804c08538c30001e08020836360033a0803f4100bc6484aa572a4800083df47800fc08a6961000070806010000714c2b30800c0808eff003458808e08ac54f000024806208128110005c8802201a51400441bcf2c000cb3774c00040a527c002408706c00680808015000404802414f1140006081667b000280801e042be40016080006d25c878801a080060704768c80064af0a800108814180078080155f056568800208432bb000044808a08005fb0036b0801e26a05c001c7a355c000c47a7d4000208001e708001f7009321001e08008db091b44807e080046300a0b880541165400042494c0c003c0802ba3097b34812c1e66d40070085ee3100012c824808011e7350bf4836c13360c000c166a6c00160800653026a608060020ee0002c,
  0x8006df06c948807e08016ed01890c80c80800a610275ec801c154c5c014a10872001800872895000060801a025eec0006277820001207d9bc002a0800b7b02def881200802665003808812c080378d005ed080780816b830001a0801c7b3c4800320ff9ec001c02544c009c0800a75010044801e08000c7080047f02fef9003208d5f3500007c8042080f94f000d70805e0800bb70bafe4815e08035d500086881ea080fc950016d48024058ee4004e10d58000140827cbb0004a88006086396d000034803608002ef9c8da08070080000b283200c09606a3ec0122080078b0055f08162aa059401de08c2a110000908156dc26b4000889de6c003a080003d0ca9e0801e866154003c01d9ac0012190098000e08355d30000f4804c19dd8400d40710fc0054104444004009d5fc001e5da2d8003c1592700050077cb0010e19de34000c,
  0x1057a4011a080f6970010e0803e080bd41000eb48006080296500068880be0496bc0018d2dcd4000208050530028b8804e0800745016694802a08026530006e88046080120d009edc8006080006508000711e8ca1003206b95400a802136400ba0b4e48000423733000e6562f9c001808033f100847c80be0800869028ba8822204ef9c014646b0c805389ee788000208346870000d480280804b07000894802a7504b00090a7763000026fb13400465e88a0005c0802f11012fb8801208015430c5ddc808a0b7910004c09fb2cf000018801408044db0319f080ea08169fd00046c80340811e87000fb4805c08021950006ec81f2311fc8001e90b4740046080ff5b00591080200be2b0002e08000350b0a24805a038d0000b40837c4b0000d880c0080ba2b0024188044b2bb90008206d794007485d164004008001010d7b8c80482ab124028e,
  0xd6306c009608013eb00659080120a446402fa0800d2d002eb8809a080290300179480180548ac0032724a500006080d3970003748040039bdc0020080150b157f34800408000c59fe604801e08005f3007ec0805002c7a0008808101ab00267080c208074a700102483a6080009502b74080ce080bd9b003b8c80361f30280004080c5c3002cd0805a0800cbb001314809c0211d400c2b753c0001c082089f000078802608023bf0623b4805209dff8000c080586d001b0080d20853c9900009c80240801ab9030a8c80020b6e900012a3832c00ea08005ab1ec4a8801c08007450311a0804e05103c016208000a704158080020c37f57000004801e08017272332c0802e0803c71003f0c803e5de908001208004d500de94832a08003350d5bb082ec03ca3801407f7f980100080016f03d2a880360800af3034f148042080814300670880420803e5701e5dc800e077d68006c080094f0a0930802e,
  0x80de3d000958843e0800b2301d4d480840802f27068e1c804c0804273001794803e08000bf0da8908046080046378a2e4804808079d9004f5c80243141cc015e08041930092b0800409bc0a300001880b6086b79d00005c806c100a74003c02b6b4003a080312700151880307dd67800604ed4880078080534b0010c88026036874000c248144001001c5fc00365b89d8001408000c7080033b020a5100580805c2f001260801208010691a4ce4805408006bb0023048030080039701df94800808042b504eafc807608146f50001c8803e021f3400461ac07004aa3edfe401080800e9b1049f4805a06aa58008c069d000190110e200038a199500040080076d034650805c080084108c168801208020e300688c801608011392c36e8800c08009f5005d908002081794d000f1c805a1e05a8001e080adc300072480b40802a6b001d0c806a08008efa1b9e0804431e718005e080015b08001e703141d0080,
  0x43e9ec000ca02f8c007803470c001c0800119024204801207afd001d616734400a85d3c0403900800779b6f7c48396446b18002e0802ee701779c80445813740028080591b008cc480305a77c4003e08002ef080042500e339003004d698004e0800463a13b24809a0c7cc8000208016ed0034648004020004000603c8d0001e08012230083c480363a2c780032153424000a080003b3540f0802a0803c6b0025bc807208007c94bf0488018080039703cc78807e02badc004e0bc2b000a2287934006008000c10199ec803c08fc6400260800c41175d788022083c0fb000084800802f3b400d00e0eec021808050a1000e8c8082d029c000b42f6538002408002a10d60b080260800b0344b06c80340ac404002c08003fb00ac6480a80501bc00427eb050001e08b693300002c8028086314300024c80502879ec016e,
  0xd75458005008003590d1f688012089716b00008c80b40801c4001e080001d0a384080540550d8003a407a84004408311f90002bc80700802dc70034d480300800ce3005ab48030080443f000edc802a08014750abd38804408005990028608024024098001cd9fe60005c0813801000788810c0802ccb041610809808000e9080028d015be1001e08004810445dc8006194948006608032e901b1c480100800259080035f0076150020080215f0006f48036080075744e9c0804c082a763000078862a0801f9917de9481140802965000714809c081ac950004ec806e0800b9b30f638807808000ef02a3c8801201d8240066080024101e028800a0800f4d04941c8032080a5610026c08018080d5df000a108054080164f06eeb8800c080024b0800551008b11001e082c6ab00008c800a08063c5001e0080260330ac00360805c09003d48800a43d0c4005a1daa8000b60806f650002cc801208023f90015d080c408c5f8d000018801e080259f036bf480200811b5500058c800c,
  0x800223018fc4800c0b30d40016086f2ef0001988008068bd8000cba005000780801517027ac08012080499702d2ec804e028a0000c6083d8c000a0801979072de080f25a0f14001808356e10000d480820800fe900310880064c73f400c6d5ad10015033ebb0002608010c1028fcc804e61ab48004e23d1b400f008027b301441484128b1c5800180800443b2cf988050080076158cb28801c0836dc7000180805c080090507f5b880060800925017b4c804e03c8e0000c034cd8001c080b1b300a7708098080009d06a22080040808fef0004f8806ec10c7c009a080120d02b428807a08008ad01a374803a7b4c20002a028dac00269a1080002428922800127f2e540066b45378005a08181a9000d4c807e080033d0060b8801c080f635000660803c08069df00457880202065e800f0a4e1380214028ce0020408149d500130881f8,
  0x80013d00ea00811606833c02c40461cc00e81bb364011008bf6e700004480280283ec00b426a7ec002c05723c00600800f592de60c803c0800a9f0087ac804e0800515009848804808015670e0c78809008013ed093da8804608005c9003204805a08013f90073f8805008020c5013118803c0801ddb0e0d108016066d1400140e07f400221033c8001e01e2c400ea080103f17533880601f7e68004e0f4d4c026404c56c00eab7cf30030608491630003e481b0082bdb10004448026080f4250002c88030a0e5d800663d64740016080085f0024c0800ed3de4c000c0801147002cec80d209210e100002880120818ed70002fc8072088120006a080443b001aac800c020ae400300aea1400567c39d800360800d8b147a0c803c08070ff0023ec80460800557119c2880680802a5f0982a8801208a034000c08aab1500001c80660241600042,
  0x83387b000858823c0800be9003250805412260800287498c8009c041a00002a06fc9c01680328bc000208107a500015880760804751002fc4816801e2ac00500b5f4c00f00802eb1002c2c82b03f53040050080074b48996480400802a890006fc800651a9500008080024121aa0080063d01cc004208005b30091f0802a04da04000c0811f590001648046083e4ad00013880ea080164502042480f283c0c000fa139c14011c0cd16350000048204dce95c010c0800137507924802a08002f900c12080f8117b9000180800821004000806a08091f3000bdc804a0800e4b14f2e880344842300044896468000c03b7b0006408009f50050e88018080110b4991b880565b6e3400b2080014b2ec3c880e4b02d4000c6081363f0012248114255fcc00269962c00010080f5cf00162080662df3fc00260bba48001010381800b4,
  0x203e10000c2d04a8000a080119b015ce480449fdb5c00840cb33cd000004805a0802ac5001700801e08006470e4fc4801608caf15000048800e01ac3c004808051a7000c94805a08000e9274c788022dce14400380d85a4001241272000040800ad90037f88024083835f0003f0801e0dcd640078576a8c00184ce98400203dfef400120803f0b005ef0808a08008530adee4832a0803023004588804e0806db701dcec85dc0800175080032b01b0350022080469d012690803c08000250fb1188012080aca90007bc804423edb4002408032ed01d84c802208058d5001b60801a08002f5046a24806a08051a3013998802c080015d09cc408030080c2d500022080107bc240003239ec14005e08001c10091208006080383500351c802a08024a1096b40803c08035bd03e7d8800c0800bb7003030801a0527e4000a080e4eb0001c880b442a500000208004c1010234800c089a4c00960801a350013288088,
  0x19890400fa0f7d7001fa3016b4001207d6c8037c081bd7b000d2080180855999000030802603c86c003c0803ec500094480340f917400380800be171d19480121bdd9000041644d8003008002a101f8d88036080062f03c36c8006128c700020481d3000a008001cfac329080f80546a00160083b33b000060804e02556c00440800ad906199480fc126b8c002a0801ad7020cf0802a814114004e08050d500248080c008001e708004e100d90100760801f4b0022d48116087a0b900002880cc0809517011ab0811e0801025351b6480500a7ecc003c5a7fe400303ab3dc00220803d030015d8803209107c006a0641a000ce0ed67c00460817bd90000a880c64f50e4002608021dd0172a0801e080033d0db9ac8036080085d00bed88004051a500024344f5800da15a8d40124080090500c114806008000e90c1494c6cc1e819c0032,
  0x107f08017e02ec7403740808ebd000304807224ac30001c081e3590007f8800208153a700023c8016080016110d5988006081895f00047480300812a51000414800e0263c00052080dd0f001e54802408000a3017cdc8068080470f0008bc802e0803995025f0880ae18f60c00b008001c1171fec80f01298b4009a087df150000488012049a9400300a35fc00da0800cf1351260817e0800b150288fc802a48ccf0012808003a1c8480080240252680460081cd4d0004c8803c0800083080046302c581001207871400060816619001410800e03f3ec004e08000fb064f7880460800de73ba204800c080030546dd3c80e608037f3005e5881b408040f90009c0806808000e5080011b02c211002a080722f00a0fc801c08006fb016e0c8038080e1d10062a4806639654800181e146800e2080c2530001a4802c0827e530001b4804e080202700074080945fef38005a080026b0b88e4802a8c5ad0007808033730013e0821e,
  0x998b3f00002482ca1447c80030083d73500007880b688b0640006085b8000ae36d8ac002acf04f0006ab94894000808010fd550bec804808016a900cfbc801608bb30009208d0ac00040802b3f0062f48002080061f002f00807224f704002a080a0b500615880dc080b92f002c1080120805179000444802a080079d166ae880140800067080017f050e11012a08048f7002a3c810405786c00100806713003f6c80ba0800f0b00258081b6080047f064eb481464881f802e2080101f002fcc8070080013daa23a480180803037001ee4802c042a1c00600520cc014a0809199000238802a73fb040016283578000c0819dab0021f080067289040018080010f5169fc804a080568d0004a0805208005e7002c4c80200867127000034801c08018c1028adc804e432f78003801aa9801d20800d3f012b4c806c0a74e5f00000c803c0cb67c000c38c304001e08740470000f0805c,
  0x80010f01c56081be41652400181488dc003408034e103e694801e968a30004e04ce9c008c07654c001e0800a6f0020608034080084103baa88090080610f015348808c08002cf368b40805a0835a970007b480420a493c70000088046041cac000e5bd7a0000a03714c00140816171000a9480100803ffd04c74c806c08002b3005634807804592406920b09397000008826804f7b800900800b5d0042d8804a08003b3005d1c802e22f2d80054080008908000fb2aa4d100020c018400220808b5d0004088030080099b036cd88006080122338d1bc801a020408000408016f7048ba0809808007c9004970803c0801c2d002698804e08015bb0120a4802e0240000038080130d01d47080400808fd500f3f08030080087101a2508002048734000aa396f800382aa508002a0801a7b15e224800a0812f8300024080080800653002f30804e08063c5012734803c1d401c00ae088240042a,
  0x80d4a5000e1c8056080002b3c34d081ba21bd9c000808001d306127480280836940002029d58006a33bcdc008408002c5005514805c044c540082132d200038b536d006600802d070018b080184fb580000a579e1c004265623800020806cf500b06c801c05f424002004d47400100800dd3003c9c808408136210035ac80360800bb70028f881260801d63003d148020080076d15e4ec806619a08000d0080b9a70001e0802a096054004808016cf002b2c81520810f690000f881aa0802867000af480060803b9b01caf8804c08005f33a07a0803202a88c003a066f48002a0818da5000dd4804e080283f040ae8802a1534d4006e0802da1009d5880840806da5002f20804c080187100aa888032081abeb00122c8010080e8330001bc80420801367009240801e097f2c0014045394023e08054130035a080b05fed800084b1fd1801c0080327501b91881ec,
  0x8005d10e89b0832408009e300b50883660ea594002c83267c00340807e7d008b5c80080806ae70026ec807e080387d0030508046087aaa90000848014080189b0219148048c4becc003608005ad012dc0802e080017b01b06c80500805c33000d84800c5c372c002a4a08b800040cac50001a08007f7121ec480580814cc9002e8c80660671a000120800137a5ad1c80380803325018d248022294b2800e6083d03700004c83820adb3801d02c574803480e7d78009c080e6290065908022032304006c395eec000608000a7018be880140809ca3002ec0801008004ff0086a08038211d30000a06fb1c000808019a900386c809649166000400806f9b0002a080300800139797e80803216ba34000a01cf98002a080035901554c8024585f5400600800943046584804a01a9380016080161325b71480c00c636c009c0804357004f2c80369710b80066,
  0x1f5d40004c085a7e500004881282e04c8000c69a940008201e24c001e0804087000900801a17f404001e0303d00052375654000e0800af101fab08028080059f013080802c08140f30025e880180d23880016082a7a9000174804407873c002a080bfad0015b0806a0800cb30016bc80c60802273003db080420837c9f000114807e3a84500020082487b00031080480805e850005c0803c080486d0087e880a603b844004e080048101c9e083b00d558001c2025edc04022baf38001e2fcc14002201a8f8001e0b39c4005c093d6b300001c8088080014b0dadcc801e027a38009e080399501e52480540800593088c248016314d78000e0809c9700050c800608933fd0001008028093e70003008007d35fa450800808006f104114080280801f51001590804e09efabb00000c803c74664c001e039d20006608002cf010a0482e2298f500060,
  0x9134a001a034e8e0017e080016f0335f480481278cc03c001a394000208027950150b0801c1cfde80008080055d00a8e8800c080202d00e63080300810895002ad0801e48f904008a081016b000200805e080c49d009a2c8050080d48d0017ec801036de6c0048084289b00047480260800d033afa78801808027770eace880589a6848001e2be2c400081dcadc00ba0adbec700000882e0100003d08000d308fef903aa08005f3008c4481560804a03000668804e712f2400460801c4b07f1a0803c080d5770001f8800c080031d08005ad006631001e09ea0c000c0800bb900651c801204e4f8006c08062530006c0802c08004a9004168801008209800a2080891b000294804a080048b014350815008008ef026b1080485653c00016080c1e100027c80140800f7f0515d480180d61e401129d45c8020608000bf046a3c804008009ef204a748036080582d0013e0858408000711de4a8804033bef8002c,
  0x3567c00660803d33055a2881700800dcd004e0880ea0801f9100082c80700800185080028301a7b500604840a4003008003b3069b4c8018073cd400122c1a50000e39e624000a08032d1000c00801a080139d001b1c80520838657000138802070d138001202fd1c014201f44000562343bc01180f6dec0032080883700370080be08000ef26db1c81880218ec006c080490d001ff481e40800b8d001e9c80188acef4024e08025bd002a98801607dba4023a0800f7f034c38802010000594ebfa8806a0821bb3001434801e0806b05021468805a07dd54001a081e3050001108046027d14001e080016700a6388092091fa010000148016241b78006e081ad5f0021a48064080006b113094803008134d7002184800808032990084ec801e08fa77700003880de0800503021124809a080021d01189880604d9ce8000e24fa640030968cbc002402762c00480800ed507ba848232,
  0x8002d700b8bc800232aa2800360800511d9381c8046081dd770002a0806e233fb40028080109100c65480680807a15002ccc809008010b1008bf480f608b1e8900003880c40803f5f009990807e080008b07d3348030775ddc000e0ac13800b208001a308002810272f500181191cc001408031f708051c8064080727f00287480ec08177b3000f148144080a00100019c834c1d208c00902a06e4002a08000df199c9880440801fe700eda0802a088eac9000034800407a87400204941d40084083ba9b0001fc804e0800c9d02e5e0815635768c0094080058f00ce7c800e5812f000306a3750001209b661300001480405d0f9c00cc0805c7700330c8014a925240016030480000208e212d00002c80705a62c400867074d0014e08009436bfd6c812e07f08800cc05c50003f60801c8d0060dc80120815ba1000910800a08000a30800161100915002a0801d75001008800608000531ae284803c,
  0x8087e0007c080055d01861880060800b1100c8048042080b0b1001368804408180bb0022d0801689c2ec00120801d7106f600801286c004002a09a2a801ce0802a9d001bb48414601494000264d840003408015830016c8801e60ad7c003e08015c501dda08148020b5001b81dca20017808005bf00ee50805c08000c107c4988034b1cb700014661ac8001608104bd00045c8012450cd80008d4a8c8002a06154c006c05df5c00129a55a8002802d558001e13053c002a080350900acf880a4080098f08e61080b4082a1e7000748822e08004fd009a64829208002bd05fa78804a08022630011d4805e67b2e8001408027530d99d0802e1b1d34008a0803307000840845e9a5f740048080303b0006d4804208000ad151570802238b2e40038084862900048480240837b1f00032c800408007e110d61c806008028130018b48042080663b00223880c6,
  0x801f4900155883dc0802597000900810e0808d230016a484860800d0303f9a8800203f5440066085579f000068801e1c30340010080951700201c8054023afc000808023c501bcd4803c01dfcc00067651f0007008153e50000f0800e081b4ff0000d48004080010d02dcb4800e08001cf276cb0802e60630c001e080b82b004ab8802a080025101c85480320801a230acd008030080085d431c20800a080052f085c7480020803d0d0133a8801608004b10e2a64801e080007f080024b0417610044080134933b2d8801e080dd890003d480180809eb3000f7c802209769510000188098080058f004718805808037f1000a68812808013bb00218880900806ef9002ee8820a080287500652c817a081410026408002e3080033d005bb90096080103f0bba44803008000c505f0e481b00739c40022a427b800083ff98800340800377011460802408000e33d96688018080089b002a78801414e180000a12963c00240810339000e4c800c08093ef000e948056,
  0x14fd4800262aa8ec01d208014e7062088800808012310386988606083ac4008803bde4003c080808d0068c4801408044090021ac801617a8a0003c08000e93de73880080801ad70008488076080463903720c801408113590013f480dc2f74bc002017b2f4002a08004490066c880520901f1d0000548018080b8eb0005c4804205c22000380801dc5000d70800a0858c1500012c809008005650b90c4803204caf800a60b393400f201d168006a0814017001b5480960807b8b001cf8816a31cc84036a080006704200080248fae58001e08007c30f9984805008016e5072d6c803423118c00440800b890018c480160807a05000e408002035bfc016635217001aa08006470223d480360802b8d006f3080140802f83002e88806601a2940006080608501d3308012022c3c000a0800dc92628a880060800e1d125784807408008bf01e4c4806c1103bc0046b718600074,
  0x802ec30009c08024084ce1700025880500801e07006158800444721000a80481800078080047f015ab080620ca68400de080163d008950806c0800125080013d17f4090040081d9cb0000a880260815eb300011c800618f260003408050ef02dca8803008060f50110b8804208020fb00473480b4080a74d0002dc806e08026830503b0804e19114c00100800b2d189f24803208000952e09d0803c0811bdf00297880406d2d6800061757f4006052d5d4001808030fd07322480020800347008228801e31847c00d208028670266d884363a680c00a406817c013c19c58400ae08032b700a290802408e8735000048802a11565c003208004bd0250d0801e085192f00010480160af728004e03654c00800b7f30f000004803c3c9d8400540d098400ac080016706630c80060807b5f002f58806e2752cc000a080011b30cbb880980800905299e788078082bce5000218804206ba2c0016,
  0x847e4300003c800c181a7c004208005030498a8800608407a500006c801a080da770002f8800a2ac72c000c0956ad900000c801409c8b4007e0296780040080160903e5388014068da00010080038f00a080810e07257c000201cca000460800d010013ec80480800e0901d43c8038086cf7300013480347393bc00200801c73019034805808001b12d8d548032c97c78003c4e142000b80df830025808008e1007c80835a095c94003e0a7b90001e4847bc009008078d9001c248006053fd80064385920001408107150049d880887f7808006c2d76b0026c0b57780072081181b0003bc8082578f10004e9bb2fc00143725bc006c0d5254000403678c004402aa6c00220813fb7000ba0801416d5d8001808046e5002a688048080022d1b31b8803c080cb050002808174728a98040c655c800060,
  0x80b105003930800e081cc33000404806a08000c5057e4080126c9ad40042081fcc1000cd880060801867000d5c800c076d94000c0405fc00380f51a40030107d1400424665c8016204f3ac009a08029e9001710803c0360180096083c71b0000e4800cb7141c0006080064100949880722288f401b80800335067de4846eab9128006a080008b070e3c801a080042d0091f08066d49f3c002e0515e8001808000a70800137028279002a55f11c00260800c9d005288805ad2edc4001c755ae4005008d9b3b000014801e08001b101c930802802c100003e14e0ac001608ee95100001880780791880068080201100495880640803cc7003090804a2631d4004608001910d86908042c48474008c085cc5d00021480fc05305c001808013870e86248024021a0c031808027b300403c80940413ac004e080207d00ae9083b008001fd00c43080ee,
  0x80042506d43c80120dc4080066cadfbc00060800af1095b0080120800827008fb4808e0800829018240803603957c004a39ebc0001e0863a9300014c80280800f4f1bbcf48002080612d00f19080a8033aa000244e8af80042080002b080062f07222d0004083220f00057c80c60804db30004808062080061700d5ac8054080161b0245bc877e08026690bfc88801208002e730f87c803c0e25cc00200afe64001e08047e1000b00801c08027530c65e880080a42311000008800c086ba000480480700058080013900fd20802608051f500037c804009f9cc001a02fba0004008030e505b6e0801208017771e24548008056c5400780801181019c3480220721680006080143b00cd74805a08018430196f8811c080107b32b78080940805c4700313881b2918ab4045c080652100565481d4080011502a5d480ac02d8ac00440ab3dc002810ffbc00e00800f1765677c80100813dbf0038ac802a,
  0x80034723e98c8042082e4dd0004b0800c5137f8007e1be994002c031c6c00280807169000444804808085d50017048050080ab89004ebc8492190d000492af9ba40028080015d08003b9024835000e01c790002408111a3001fd8806008001010a3228801608019ed00ce34800c93e19c0030081a5a500126c80120805c4d001c20805402a16800361e27b40006080aa6b00048080062b2744001e08131a1000438807a08bbf0700001c802a0821383000070800a11ee8400080ba2240060094dcef00002c800a42dc9800480800517011d7880140800ae50062c08078080006104c6d0805205b9a4001208001f70ff34880f808007730650d8800c4ef980003a36165c004a2386a801cc0d572006ae0a6385700000c8044a5d214005e08acd8f0000c080062b6bb400a20800c31099f3080020cc31400121e17180010080017b041cb8802a0803437010c5c802c,
  0x80008381d83c800c08043f102415c8006080031d772c508024858918000608008cb17fbec802c9ebba40006080ed4100075880a838f46800b808000f10470e8845c08000c7039ae0817608002ef0f96bc800c3bf5ac003c080337901b67c80d0080023b01611c80064d97a800380827fc50000f88064080194515e940802601f474004898aeec00ae1ca6f800100800d7900409880380806d7300138880460800bcb00e7cc819403b5dc00060537c8000cda1aa0002808015b505d3f080061ca10c002a080003504f470801e0800dfd008034802a08036cd007f2081340644d801624394bc01e408009d9d5ca2c817603410003400806f61005880801a08d445f000014801e08034a500073080360cbe4c001801c94c001008034f10004a480245a34bc004a080011b058948801c080735b000540802a05f4cc000e0819cff000310805a079e5c00ac0800a3d01a16c8018,
  0x8017630560f480080800283175a6c8022132000004408004810577d8802a08008e9023b34803a8a93f0001e08000fb65573480200808f3f00089c80160e3a78006208061cd001b8c824c080066508006d900242d010808008150558bc810e0800e9b001880800a036744007e0819e8b0004b080180800089071f4080620801ca3015a848046080bbcf002130808c0800a6301dcc8808a0a03fc001e0806db1013178800a07a97c005c0800ceb00f0ec80ba0800f3102e7f8803408003010dd220805a8b84a4000c08023d5046c5c8066080279b0945188018081a53d0000a8804802d618001e0205bc006c081b4d500039c81b84bce3c02287b3284006402f10c000e56ec900028ca21800060080062f0b9dc0802c2440b8004e080092f00b23c81500804465000be484505242b4003a08053fb02e428800e02999c005e49d4c0000e0cbd94000c03b624000a080a59700b7788042,
  0x801e49002ab0800c080887b000268804c08008f9008ac080147ce0e800160800d0126661c80b00800ffd00243480640806d3f00d52480326ca72000040818ead0000a880c60be8fc00120814d79001218806808004e103e8888420097b88031203e5ac003002185c001612a84800140f9f4000460991ce900000c804433ccac002e080017b02d5d0807e03450c00562681a8007c3938d00042080141b009ccc801874c2bc001208eded7000018801e08005cf319a048030092e14000c08003e56b631c8012a57800007801c4d00026169cf404560800e570175d88252080177700457c800a02eb6000204191e0004c0800ffb095448807201c47c005a01d310003c15bfe8005408004e10d28108054058ab8003008002f50314e8806c080265905739080320359140112080028d080037100b71900268d3344000a0800611a9df58805a,
  0x766248004447a620009c08002f50b8f78802a08032f900094c803c68e1240034086f64003c5b0764001417f24c002e45db78003e837cdc0054080098f04351480462675580014080a1fb0003e0804e0800c31005624834801dec4019c0801d9f01155c8056bb58f0003a1aeb84007e0800e5d245520801a08113810003d48172080045501aec882480806b9f000278803c947fc0006020c600000a02af6c001408004631f0d9c805e1427b8007210ab8c00180802db501842c809e09015d900002880160a0574500000c80020413a8001208129af00136480460801f911589b88006084b37100015c8024080111500809480560802ec300197882a079107801d20551c4011a0805f110012c0800e0800709007c0c800408013af035904801a065bb80028080016100d8d8806208005bf03002c801c4ba8fc014a0800ed112a7288050080035502b13880fc,
  0x6426b000100805f33000390802c080009d08000c540a4390018082a0fb000068806c0808d23009010816608002393bd14482ae0800293080878801e1d77540042080357103d108800c0800449011f90805a099cec00a608b350007a080a24700689c801c2572440042276cc0000808022ed00ebd0808e080274d0f759c801a08001af170de081ea0800347009f24800c32da8c00242fce8c0114820c1400b008021e5008354801e0801c45007d7880280800fad016b48801e11eeb401443cff2401be08008cb0024b880cc904c4001a217a3240014080074b08494c801c08349610000b48008088b74001808000ad039c8c8030080268f00cddc800a08004e1080051100b569009805ad28003408010f12dfab0804a02a32c0028182c640212161ac80322080010d119acc8030277c74032a0466500002337ebc007008244d30011ac802a247e4800365a70a40042,
  0x80082111844c8306081239d0002b884b003f79800aa080032904b40c801808021dd02f7d4800c027754005a1227f80072081a2f30014a48094080014b080075700ae3d00560803c530057b0801608025d9000a8c800802314c0052033810008a01f1c40006a8e1300068080010d02d160802208fcf400260801e2f0115d0800c08032ad000538802e0800047032f34800e20354000248b4a88002a0fd55c003a4399b000a201f73400202c23cc00d2080191b003428809c08000f108002e30143f10066041c4401ce080581500c308819608044ad02258480560800f47129010815a1024bc001208045af0250688050022a180028080035f0bab28801a532bc4006a080387d005dc0801e3f2dfc004e083154f0000a8800c05b3b00108ba924000f8bd61d000661b1684005840000039d522c808a0800905245f4080bc5550b8006a0805c5100717c80c2,
  0x8005fb01624c803c08014e7000eec800a080061f0127c88036084c4c50001ec801808005c91e228c80181677e40014080bb3d0019ac80a6080358d01bd98801808001bb0eb6c8806201ca5c005a080026bccd3a0803c080051b00bd888034965b80000c08a0a350000a8801e08049e10177e4804409076a700001c801008028810021b4800c08255410001a4803604b900001408027b3003f68801c9f2ee0001e0804faf029184804408065530004c480280800a8b00e13c804a029de802564aacb4000c08001b72f6cf480424bbe50001e169464005c40fc1c00ee08001a5009420806606bc7c0008080063d028eec801808004d53639c4800a116640007802073000300800089037a10801408009250745a88012953404003005458c004808003f10083cc80042dcfcc00085ab564009c05861c001043320c001208031390356a0805018df0000b20800f4f137cac803c,
  0xb66840018084c77b0001dc8010087c78900012c816280ea88010e0e673c002c0801bbf01d1f480360ab492900000880125ea204005a0800d8b007760800a08001cf0f254480da080038b00ae98835e01b0e401bc080006d2188bc80684fa044000c03f3a4000c0874dad00010c8012082df83000500801855b5b0001e05247400400800fbb0032f48056317348001c080c56b0052b080d8080016f11c58080cc10000132a6c4880ec08fc511000010803c080644300605880180afa529000008801e07fe4c0030082d137000794801632af6000060803401010e24804a0836bc5000400801e080016f01a32c80060839c9d000218800608000e30800191013bbd0076080004706e1c080020800c770028e48042080170f060dd880580800ce5004ea8806002a6a80152080153d2e8104807e080025f05e7d8804c96633002a218dec4002808000b3020c94839e0806f3d01de4080829b5b9c0012081f9b50010c88062,
  0x807eeb003ab8800c4fefd001360808bf700057c809c031524003c08331af00065480481003140242388a600046080017b00d23c8012026a30006002667000c60800107042eac83f20800125016000801608007db0337748018080179f008724804a0815c0d000e5080161a29140032080142f04688080900800d8700c1a08054519dd8002a0801475068cfc803a0800b9b001bf08024694c38003e08cfcbb00006480521b3d68005c02c63000b808000c52131e083b008001af08005d100c10100520800ffd17c2d4804208063410019c88012080ca4b000cb4803808029750a3fe480100800b51002e2c803e080963b00e0f8809608008f913927c819608072a30033f080ec0800d3f0119c880100802ccf01b378805c756220001e089d79f0000348046044d48000c45564000680816c4f0005308016080051509bf64801e08004070bd2b8807808000fb080049301ba090020080017f018b48803402f13000f00f4d700092,
  0x80c7bd0001f880ba0800985004d6481b802704400ae935a28027408001370d2000803004ff20000e08003b3a364bc8006080618b000728802208004450139748026483c08005e0802c350091bc80500841a1100007480ee0801231008af08134080102100791883640800a7f002e80802408000c701b5b8800e0929540048131bf4001608024b508d5a0802402c65800180858b4f0000a8803e34d00c0024de0544012a6e4d50001401ed1802bc080073700297080180288000014082dddf0000f880a0080029501537880420842a57000054802c0801a5100092c815c080349103997c80340800dbd08ae7c803c0848b9900005480a8080033b1dd1d480483b6bd400c8a6135402a60800be9004358801201cc1c002a08033c104a4708028023460002675b60c00640802afb000dec802419dcc4004e08008dd00bda8804808e5bdf000018809e08207670000ec8012081e83b000b688048,
  0xfce680004b20bc0005608ca987000014809a080091d3f10e0800608023ad006edc80180816c2d002b44804a1eeed0000602dca4004e029498003a080535d002a6c80084779ec002409535400040802e2500a56c80067e652800140800833016660803623024c002a080021d010220802212fa74000e08ef80700004083cc01d8a8011208000fb08001c9017f7d0012080072703b22080380834ecb0003d0800a846bf400140ba7c2f000004802e08182a50007688044195970006c7ff82800b8080059949bcd880360800aed12abe4802a08004690208c881e00813c21003e5881ca080266f00225480100b22240044423fac000608000f1033d4080100800ed10010208078595ad000800800509004bb0807e08004c12ec75c80287fd2d40054080049d00bf948012080017511df78804a080125309bdec809408153910027b481ec0610a401f46c6f140012080015b080017b01b8490028,
  0x81b67d0000b4824808000b30b155480220800dd50717a880240800283073e30806c0b6a18003208467db00005c806a08056e7003180802c11dc38001208001670ef81c84c208802d500008080ac08051d300241880500807c69001798803a022fbc000208001992dd7f08076087125b00002480064a7cd8002c08032b7001340809cb10c080018088d1070000e8800415f9900012080026b707f4c803608088430057c080d82f085000a447ae9802f80807c190049c8800602d3fc001e204810000e02e1cc00400380940074080027719a81c80c4080080f00783c800e03b1b8000408009ad006d208086080064700277c80420817825001eb080040805d4702c568801e0801b3b005bd480244a40b400380c99399000004804e083e29f00005880761850c40002a63d1800c408027c50192c0844c0800e6b06e0d8800c080166f019c308076094c7d700000c81e20698200136080202715bae481d6,
  0x4a57c800a00803db5065c588048080033b006798801e04c644001208003b3008e38801e080006d08003550368050060158f04001a02c67800ac08011d126b5c0803808013eb0372b083220a655401b603cde0000e1f9c54001e0ab0e1100000880a8699e48003c2eb58000ae034f0c001008013af0049d4800e68b3a8001e03865c00247cb42400a80fa894000a08004c70b100080065ae37c006841890401bab3ec500108080c6a9000ba0817601f51400060802dc5008b28805408001f70e5a00806608004bd2fb8f4803c080243d00319c807001f884003e08010930daaa080f40800b15002478810403ae1001c6080033b080050900d7ad00dec3ee3800260800427080043f0106250048084694f0000c48030cdf984012a14fa7800120800c0b4f0bcc803808012cd009d9c80a0070554003808199130001f48012050530005e0800ceb4743e480e4,
  0x1d204c003a080013d013530802a0930bc70000248006080357b000c30801e080001d0bf07c805041b16c001806a574014a7615f00018175880000a080033b03c48c8018080058105a7a48078147e4c004e0801d69098490800813166004ce0800fad5a8d5c809001fb2c003c0200ec0010080042700dc4480f608000c1080025709426100ea080016708002cf03468d004a05625800b20801b2f000bf4803c08005d501467c802a035b08001e02d6fc002408016e10028bc80060802f0b018e28802408001a34038f0802a3c2b14008408140110001ec8044080045d06469c801208593db0002088034080003d0800071819181001e080276b003bac807e08018b901cde8800c0a96500018080f93b00330080060800b93002544804808000a31f2f248062030b60009608002a5041dd4800408002590132fc8014201fc4003c0800b15012fbc80040801273000cb480e010edb400ee08001911e859882a60802b9900d08c8032,
  0x37b6080036225b2401de01c1a002fa0a3a94014004b32c00040d73c400500800557006f8c80660774e8000c05aee0000c06b1b800040800035100b008074080320900071880c408091f30002d0801408001a300c5a8805e442eb4009c080106900189c814c0806157014284804c083ca5700009c801a451270004602bbe400bc080246700097c811e0804021000ed0800e2d2524000c080336702e9c4802e080026b34cec0802608002874a8cdc8004080073701ca6480846071ac000e08038d500077880a283011c00120364a0001614445c001e08012d1013e48803c0f8e8001d650227400d60801d41036558802647b444009408000e94a228480f2080060d34801080640831783000108801a09a684004c08012af05ffc480e001f3cc024012c04c01c0095433f00000c80240d016400780801525105ec4807a080063d019ff08216,
  0xd016f0002a88c51c004c0805a0100069c803849d92c0006080059303a408805e06cbdc00620d7d880148080032b096ac8804408011c5004c1081626b55d4003408003a10231b4833e184168027c08037a903e170805208113ef00132c80020400e800580804c67036108800c08010a50031e08036084a7890000cc80249c2964003608039a7001140803e0801ca3001004801c08032b301c434806608000350989408012080ba170003cc801a0d1c78001c08020c305bdd080082c79a000ac0434e80050053d0800a00429480066080758b0009fc806e0848ee300044080f43e158801221d4b0c00a605f388007e06d4ac0282d186c800080804b6d003638806c08a018d00002080460818df700041481080dd88c0098c5a664000a08001cf00810080120802d490006b48062026bd8008a0800377017f2480360800709003118804c08004b1004800805c,
  0x800a7f9f498c800808016e12a592c801808004a3006e24807e08001df0731e080b8d5fb70001a080b791002b34806419017c0086083942d00009880b210ff8c01d4080006b0800089a3f2b5011c4c3c24051a0801e3d0008708014080955d0004d8800c136150004c0c41e8002408003d7021c908012080003509d11c8014080358108127480340a77e4000e08013d503f1408042080723b00070c802e0802a65016da08126d8cfcc0080080064d0a205c804e080199700d22880160b7234001a08004c71d687880100809b9f0021188024080094d19401080180800fe900138080745cc4980004079830000808a3c9d0000808016080058145cbac837eb123b801ec08007370c0a8081860800371014244800e2bf7a8000a080007f08000a72cf0650014058ef40060c08d340040119034005608007cd08d3b08018dd030000180c2cf00078080085f001b2080040bef980128124d18000c,
  0x408788021a0800d3d00609c8228b42b5c0008082f2070001fc80044be00400140800eed002b948012080121d01fcc080163ef6f4005c0897a1b00007480640f4794003838bea400180b8e07b00000480240802eb702acec803a132b8800240807e61000bd081026df26c020a26a7f800bc0804555000da0811a02cd34006c0801da7057e74802a08004450d580080063209ec0012080010708003f50475f100160b4f3c00620f8260000a057234003808000590364c4801c0800481003a14801e080214f0048188032080e5850044e4804808001b7010684806a0802831050be080f20811f6300468481de68e98000c6080d405007284809204ab7000ee08028df008cac821c08318dd000054824008003f10066fc80021a1c88005e0802fa50047dc8014c8dc34000a02a3c00090a0236000c208017cb001024801e01f2e0000c617a080024080001708000674d8f010052,
  0x8023830a79408002ba54bc00060801d410475308022080a31f000324805c0250c4001c0bd93c00c0210b9400f80800655005e3c835a6348b800ea0d538c0040080cb53003ce4802a5ee750000c08022b7003b588042080c5ef00078c801e08040310202c8800cb66ac0000e080050900755c800a08086c30029d080740800ddb371e788034080010d0606c0807e08002650510e48066080082904d50880846fd4d00024080071f0257288072080093509114c802008009f717bb4c80280923ecb0000248050080019126d79c81fe8cd1e8004e08002770f70b480460f6570002a3429b4001a08000d303a0e880900804dd700140880120afbd40016083a0df0005e880aa1c25ec00640800bcf0043148180c82794018835d0a4026208009252dceb880780802a2f08059880980802cb308b258802a086ff7300002c800adc6500000e03eaac0018082a3b5000494800a1306e000bc,
  0xe7e9c04ae080810d0044e8802a0801e0b0369cc800249c270007c0800d873defa8800c0394e0004e07f4c400060801a2d000a38800808004d500cf38806c080526d00ded0800a4933ec0012092e3800180800abd4a04a8801a081f7330004048070085326700003c80bc91a2840204080023300b88480a8086f5e700013480c408481910000fc801a0807af50005388004080015d0a0a4080541837f8000c080001d08003011f0201002607b974002a081227b0048208010,
]

theorem S0 : RSFrame.seg 52999969000000 52999969997462 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100005051404014451450450415554515505055554055151551451551455555554550455451511555555555455551555515555451551455555455555555555455551555555555555555555555555555551555555551455554555551555555555555555455455555555555555555555555555555555455555555555555555555555555555455555555555555551555551555455555555551555555555555555555555555555555555554555555555555555555555555555555555555555555555454555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999968991808 0x0 D0 7670 = true := by decide +kernel

theorem F : RSFrame.finOK 52999969000000 52999970000000 52999969997462 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100005051404014451450450415554515505055554055151551451551455555554550455451511555555555455551555515555451551455555455555555555455551555555555555555555555555555551555555551455554555551555555555555555455455555555555555555555555555555555455555555555555555555555555555455555555555555551555551555455555555551555555555555555555555555555555555554555555555555555555555555555555555555555555555454555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999969 * 1000000 ≤ n → n < 52999970 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999969000000 52999968991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999969 <= b) (hhi : b < 52999970) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999969 52999970 RSData.cov b hb hlo hhi
