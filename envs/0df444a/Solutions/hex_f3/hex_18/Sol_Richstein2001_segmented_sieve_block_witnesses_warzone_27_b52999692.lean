-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999692
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:38:34.826941+00:00
-- url     : https://prove2.me/submissions/f1f84352-8131-49ce-8cbb-33ed1c4df9d6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999692. Every even n in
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
  0x11b4e80032a7657c002208014710083d0807808013df14e50080326f43dc0016081716d00153080541a3028001a0800c898b597480060800971139b88800c35c890001205c33c002a3532d8007e47c83c000a08161710000a88014ab28c0000c08024cd00f7588148abc82800680800e95004bf8803c09ff70019208006bb0072a484ea0482580204080b0ed001fb0800c08002dd080ef8806808039cd053bb880b208007d30726fc802409d003f00000c80d208029e30012a8803c01e360004a030b84000a08000e508001a5064459002622147400360812d73001ac08030077aa0001e0b79740084b41f0c004c08065ad00ab54805a0818ceb000a50808a08024bb003a14800208016970096c880d03881b8001e0801ce1000f84809c08002f9030984807e080010fafe5888002080a10b00084480660815f970000f8801008076f101b91880120d098c00ec080298701379c95e2,
  0x43c1400028b60d0007608014bd003c24800c080059903edcc804e050bb0001444e688002408025070652a08084083ecc30000c8804003eda8005a08116a1000324800608514c1000168801e082f8bd000564808a082ec5b00022882c008021d7005d08800638645c002808078d3000e3480200800035c04234805a08004fd00a348803c08166af002e4080400801a4d0255c08006429fb400b6c52828008808004d5005d78808c200e6002a03f5b6000de80f39c01500800f070026ec80104b85a4009208016690d96c0807031e1e0001e08001fd93a3bc8012080357d000f00800c0cd6c80002080202d000bd4800a080001f080003b164971001451ed58000a0664ec001a807fa00106080045517b83c86ea08002cf02f88080a827c450006e39196c00720800d210020f0806c30000800061847cc000a0800e27001458805a081ba390009e4806009138c0036,
  0xaec138000e0c1c040060082a385000a548028b6aaec02180812bd100016c80f4080175d0cea3c80200806b9f01f14480f40800595d43c7c800803e6a4002e080007f0800161086c7100180800025080017b06b401002a062724009c080704f00029480cc0863bf300006c80260828ecb0000b08024080224b0059a8803c1e5a70007e081f1450013cc80ae274918039a0803e7700909c800208002390136c080960805beb00214c802822244400660235f804220804aed0045a4804808000fb2bcde480220800b470092a08032abb2dc000a080d03d0001388006030fb40042080109d00787880200805abb0055b88070c9e77800507f386800600b0d38000a253adc004e081fa80018091e7e900001880e6080386f000cc480520800be11d5ab880c608001b110bb4c804408036e9003b9c80960854ba10002a8803c080027708002a101fdb1013e2f752c007008009adc196d486265bd7380018b994f80022,
  0x8001c1101448802a08027d100219c80360802ae30021788074497ea0007208000b308001c90262cd0016080014b080018500b131003608022e100072c803c0832da3000354801e087a5e100009080ec0de69800a28879cc00d803ccc400ac01bc24004e0bfb50007e0806f9d0008dc809c08005cf009aec80c6086d2f50000308014080e837001958800a08246a100015c814a08001019df0e0804258bc3c002c080042d08004e100d905007c7dc22c0120081735700030c833601faa0009c08007e102b4b8805422bfc000263882a4003c086d76f000064807c080229d0016a480500ebbac00580800481169bcc80500803a87034d748066076ee8001e0800bfb070f9c803c032a7400cc25b97c00847c642400300802ccb000a9480280c0aec00e60802fcf07c798801608006c533b724807aa92aa8026e201d74034e6e6d600008307150001e021b8c00360801b2301e2388010,
  0x80068500c80c809002635c003a08d6dab00007880b690e5dc01242b220400da03aba001980800065449b70844205922c00cc08376030002c480ec0800fe922fc0480dc08031c70004ec800e4e8de8001e0818b3f0004848018a0686400222637a8000c080038b0062a0802604fab4004860bb7c00100801e4d01d5ec800c1be79c0002089431f00006880180806fe300099880040800d87520a70802447590800380717e800940807169000510803001c1100144080120d0ed5e8809e0800469008b6481c20288c804da946f6400d80800a3958a8cc80343c02ac007e08011c301e480800e0800137017b8480280800989a9134c805a08008bf08d5a0805a080cee300011480060598e0001408001f700adc8806a3a0a64000608005953a3e78806203c02c002211f4f0002423a948003e08008f929a874805210ff98000657d64400ea,
  0x80107916b930808c080aac5009a88800a0805585005eec804a0804819019150802408002f500d2c8807c03d6b0004a080076100b1acc35208ca1800d20800cf101113c807808231af000234801412c8cc00ea0af2d6900000882680805f57001c68815008483170001c88044080028d0181108024080025905c3d8800c0800cbb003d908004089fa75000018801a03d4b400fac1d400006c080bc5d000fa8800c08016ed0ab2708008080038f008f0080180801f850161f080421b5a34002410fa5c004c0802581000bf480263c99a000043a927800260808a49001c84803430d8b407460802d61010a08809c08b23ff0000a08018080191b087a70800608bb8c00040801f390011c4800803bdf4001e2089d000468ebb34002007814c0046080314b024ee8804a04fd9c0066029c98001643896c00661a30a0001808020e7034470807205c6dc001e0800d2d001a70801a,
  0x8f4af3000018809e0646f40030080153d00408480cc087c793000034820e0935d63000018813a9882340210082c6cf000424802a03d960001609c15c000e0800b290025d8807c0826a35000de08002080010f00fe14803a08114c1000558803808023dd007598807c0802ba300ad408092082505500046c805e0801981054120804408c9d800e423f35000540800e2f02ef488064050ca000a8044250003c17176800d40800aab99b5d0804e08161fb0023148016b33da800142ee0400016080943f00063c803c0802f4b0086ac80620eb798009c13d6e004ba09a46400603b25240012080089b024df88038080058f0064d882a008001af08001d302a969405e042084002c0840c7500023c8010143784001468a9040046285450004e086d6390000548048ac46c4001808001b708003a901c19500f2649ab0003c08003d103dec88090033d7800768815d4004e,
  0xebc54006608008230e1ff880580882a770000a880801a62d8000c1d458000660a305400ae1e34b801740950b00070132030008a38e1f4001e01cd4000301d2e60002408005cf0034688062080083f014234806408146a500015c80260800377080057700d84100160801fd30a8ef4805019ee5402fac5a50000f645c6bc00be080051b025878811c0800551004c60805e08001992a1be4801a0843b0004601c95c005aa79370001899f900006608097a5003804800e0787e8009656729c000a026e68007208002bd01e9b4801e08009251d13d8805ac9267c003cb99db4009c2b0af4000e020ed8010008000b501abc8801a08004fd0b782c806428431c00440bb64c0010081abff000ef481be080121d002878803a76a70c029002fc6c00040807beb002cac805a6f3be8000e0829fff000464800a,
  0x8005cf04946480060807d1d003540803e08059d100080c8004083b66f000414804a08005033117c8804601e234028ec031800060080002f080009d783cc100d808000b5029d30803208011630192d4805e080a74d003f30800602b5b4006e228a88001e08003f5631aa4826ac8f918002454cbb0008e08000e349140c811c57993400220899880002080555b0004248048431434001008099490003e4805012fbbc004c20109c0116080202d06a300832a0803379002ac4819808001070110448036080065501caf0807608013d5000da480060805d41005b98800c081600007208007790423b48060081068d000ce481f2071e98003244cd14007204ba90001204220c004008028670135cc805a08243cd00079880560802e2500053c8082020f58006608005fb00510c805a0e38f800ce08000fb01858c81ba08054d100499881d008024df03f2f88028879c7800562f03b40174,
  0x8001b1080035900943500960802f4b0004d881380a2ed803540820a65000130807895ce4000462af48c00120803ebf0527d0800606c14400600800907003384807e0c8c58000e0801fff0101cc801808001eb0a0c0c802a0800259080084100746901fc6824d000380800da32180c0801205608400e20800a5701a3288032080051720094480100803263040284802c83d0040022080024104c8788012080003b08002a504464d013a0811cbd00176080581000139054b1081680800a3905d4e08156080011b0606cc801e080580d000498804ad4ea24001003264c000e080ee0f003d88801608008ad10d934802c048a6403521308c0002c0bb3580234d0bf80011e056754002408ceb93000024803802c4d400367f2aa000640946c6900001880140da510006c0800ffb00357880166847440012272c880044080013d00ed8080fc3aae28010e08003290a0e64800a04b5e80186,
  0x282314001204c190004c08155fb000d088096705c0c0042068f88000e0800449020c8c80640808c170097ec808c0a048401780800aa908b7f48110130d2c039404140c009c55757400363132f000fc08004690128b88048080463d0005588012080004308001b70ef485002c0800d8b003db4802808061f100314480320b08780006b0ab44004831d2dc015c3bf434004e0472d8018c053510009610b8440004ddae340092653a280042081524001c0cbdfc002ccbaf7c00760800d0f0022388018081056b004db881f4226fc001ae0d36ec02c00802b3d0b963c800a0800bf5699db080142a9818001004372800180800e57265968802a9f1e9c004e27e358000221823400820803941060720805c0800151697d688076080006d08001cd237d1501740448d400e68d8198006a09dd040020,
  0x800c8304ab908010089e5000a80802eb10007e08014080906d001f888030db4c28003c04a920002a0a2eec0028081f18d00135c809e0801433005f00800c031a98012a08011390014dc8044add91c002a0ea7b8000c3a1b60001e08018b909b6b48042080010f143ce08010588b40008054c1c0001e3b05b4001c02079c0012061ed80084080245f001fe0801e08000bf080048b051ded0168080019103710480840801733009b4c8084081241b00036c80e0040874031c0800a67021e7c8042043968005c080025171221080660800c7300bad48018080b9890064f4809c080179501ae04832a1820d800063262fc00780800125080030503cdfd003408017ff07c0bc802628fd9800ae0803e87062e34802e407d6000500800fa73e65c08030080a7ab001d20800c080808f000c58801c0800137ae68d0804822b0000078080188500cd50802a0800af326a03c802ac50fb8001a,
  0x1246f800785765580020083788f0004d88004114c30003208047dd0022ac80421dbe88058e24275c00460801843002e80802a4291ec00560800269006680809a15c0240060080071300288c805a080858700f16880847fc170002a06189c001e04d7c0000601f89c005c457ccc008808019810ae4bc801a08018130bfcc880d60219fc015e080510d0033b0803c080014b225c588004080098f69ced08012080e3c5001554801248157800241bf840001e080010f016d34804a08004270194f08018080096b009f4080520806065005fc48080080100300269c80060326f00018061e20001c0805c1d003d6881200801183001698804a05bde400060800cb900a2988042080016f439db4801e0806b95000538801e0290140040080d4c5000984804208011c3014ef883962ab5bc02be080023900f660800e0323bc0006080ec6f0001e8803a71c7fc001a,
  0x80328d0004b08068032b00035a3800fc000a08004fd003f1880120c914400180aa1fc0014080300d00185c8004080041901be34802408003590a25c4804a081154f000d188054c8f3300070080127d042e7082ac0801a4d085c9880fe0802f29002cb48016080234500f750803203b12c0012080011b4b0e48801e0804ccd0035e4802e5a435000d406c4a800160281dc0020c084ac003a09f249d000018800862135801c202141c007ccce454033e0306a000b20801669000bc4803e08000d32ab8c0807e080b0e1003a34801c0806cc70005ac8054082e75d00009c806e1653e802c8080188f093498802677123c002e08030910353d0801402b628004066880800020802a9d0021f480b20800b1b057240806608000a301e27c802608297050001a88064080035513e1e080b60b61a4000608184df00197880460805689005c1c805c477eb4000a08e4d00024,
  0x803f0b02f7a8802a08016750e8d6480841f6824002a0b51b802caa58de40032035290002408000f102d9f8809009dc7c7000008807801abb800d808020330d8d4880a608009a3005e748048095e44300000c803208170d50001d88006489dfc000a15c588009c08023e30060f080cc0801ea10ed52880a408134050003508024085cf51000188802a080102100cbfc80e408acd401d8240fcc006e0b0cc0004608103990004748036080d7a10002e8803008002bd1b6cd8805c0806c5f00781080221800011999f54800e0e40d00070080071303045080ce08b3ad10000648048182944001026a1d40050080549d0004cc801008043a9008784801e6e206800aa6e9dec0042080006708001f31adfb10030037b5000e80800455016260805408025810022c881400a005800100800013080004742f889000e0933d4004246a1b802f8081db790009d8800264f1fc001208001332aa8a08028,
  0x214f8000c01d700005a09f503d00000c80321d3498007608020510de0e480d207e01802c008008e9001f48805a0f4034009a01de50001a0308d400d202f2280060080136d00449880c60b0e1c01301d3304002a08002ab01d2988054236eb00042081b4d50015b480420800cbb3bac188044080067f046ca0821c081b13d0002488162b394340016029f280006030084006e0d5250003429b638001208001c9172adc8018b7918c0024157d7c001e12f9300018080230b000ba080600eb6e000300800061080010f03564100180569d0001e0803835007ca48006080428901a80880aacb65dc013603a48800843f57000050080109d0026208072dce25c002880574c006c0801ca50007d4801e0d7c8800a808005b34d4d388018180001d1f087880ba08030df00954c806c08026150018b480fe1f9db0013c,
  0x80022d00df4081203000002cf146cc05202732400140800aed051c8c80160806bdb006b8880060801591000d5c802c094b7db000034800a1171b0003c0bc7a8007808001150201d8801808406b7000198802cc8c720003a0800283039864806e08005c90c427080aebcf1d40022033cf000200801e4f1144f08004080682d0010c880720d914c025a08002417715f08142082576900062483c208041ef017918816e0805cbd0006a48016080cb05001bc0800802ac10004648b99400540800c5f5be77480e0b165a4012c739774021c3da654005e3d6d700062080013708001af02ad65001e3eb93000281dd12000080805d5500d6f08064034548001a5d01b400100db0240014080094900a424803608005b3012760805e0800b0300336c808402e89c000c08a2bef0000cc8008080c7a5006004801c4db9ec005a0818d6d00010880cc08008f9323130804201ba2c002a,
  0x3ff1000160803703002c1c839208024cd0012e0803418c10800140800167d668708036252bec00100801d9902ed4c80b60815a910000e8803402ae7000180f96c00006b78dfc006c080121f04caac80027cbab80054376c9000520800ab5019d34803c0883b0900003c815208006f1018c5080cc08001c1cf1c5883404c546800080801459001ad883dc61a670001405b6a8003a08760d5000054803eae3328005e52e2f4006e0800bfb3d2860803a02c6f40012902928001220a9e400240806a8d00237c802c6cb7640066083c6550002a8810208000899d933c802e59f68800120802c23001d94804808015f70c144c80327219c00028080064105e05081c20ad043100000c837a08052a5005198832e080d12d0036548078080080f1591148006655020001808000ef080019901c7d10086080671f015184806c08026ad007c9c8012120de80006080125f0011a4804e,
  0x802669006a54809050400400a8087fa0b00001c80300800647003d7c80340227c4004201d610004804d1c0003c205788000c0b5a1000660801d7114db6484281c78b400960802dc500069880f60804465002654801008000ef08001671ddfe5003008004d506d40480c21719b8000a08714d1000024800608981a1000018802a08077f30193d4800e0800065080010d18a169001c0803f67000510802a05be9c0068367954009a058998004208027e3000c54808408032b302ced4800c0810543000c9c803c0802f5702b74c80c608095210011d0802a4d799c006001f1c400360304b0000c1099f800383cfb68001cae78f0001e08009e300603c803e08000b3080016f01ba5900162581bc003e2bf990000a080314300ae3c80623551c8001c0805dfd013b0081c40801c99001b2880fa08017c90166bc8008080055764c1d4803431971c0006080004f092100803647694c0032,
  0x80133700ea188062108a64004c2d5a84003226c0d8002208001fd08002d7036c3d008c3bfc0c0060030d6401501a51b40112776448020002640801ec0722f000582bc32000e002f5a000f40808c3b00556880e060320800283ccd98000c8c0c10000e09a85c0052042630005a03bf4c00026656a8000628a45c00720803cf7001408800c08ea197000010806a08005f30800679003b4d002601d030001008013df3b6b5080420817e4f000b04805403819c00240d89b40014080199900de1c808202a210006c0800469019f08805c8412a001b002a7c002bc2a832802cc038830001608005c934a274800c08004eb004a1c801e0866d9f000150802a080094900a65c807e033ae000f81825d000dc08078250068e8805c080002908001bb4f4c01003609116c00ee08007ed571c68803e0800fb30014ec80d8,
  0x50d03c001208b0800032066f1400e297072800182079180006733d34003e0800f0d00712083820c47f40158080428900eeb4803c08003b900a54c804601b4f8004e083dffd00003c805408065a5018ce4809605b968003c19f2000140080005909ed80802e034e54002019c7bc001c0800ed100198c801408013272d224c801608007db003ac880562436d400d248bf68002a72e00c009a2b5180009c01e258053008484a3000098800607df84001c3d49940050081ce9d0016dc8048080f5f900416c809608004bd155938801e0800f6b00a34c8058032b8c00261ed250000c49bf98001e0801b5907fcfc818c02198c00ea08036590011f0800ad7b04400425f48e80018080142f0256c8800c08000d30418b0801a080016f080029502bc65001e04fd80002202910c004408000c501c2d4800a0800c950542a0800c,
  0x589c8002c0801499001b1080060802e97023194801c182d8400120801d690007f880b408027b30e0c408048089f6790000308002080037101391c806c09a710300001c81a40800751016e4c8228080110503a7fc809a080041b080048b0051d900180a71780012080008305de1c803281ce50001c73f038008401e69000e40800a9900286884380802e570007c880020800269014104800c0806971000904806420bfec002a02c760005608051a1005d348018081e9170000ac80401793c4006868daf400ca0d2de00260910160018c06479800520df2b4001e0558480018080746b002bc8800e080089f01f2c480540801acf002b3c801665a61801340801549002b60821008001259bb900801e1d702c00a20801a87009980801c0800685147dc88026389e54000c080050b07b674802a09b8c2d00001080a8048940000c0800ddb004a6880949ab000002a080160f0019a48084,
  0x8001610add48801408002cf0474708006081341d0041e4800c0dc03c001c08017b312831c8054089fa4f000054802028072403460815ed10007208008605f90000408001b7cd2708801a0f67fc0066082411f0000e8804e080514700265c817a2a0cb80048057ff8000c080b9dd000e90803a08493f100003c80de7759e0001407be48003408001a50097508072080066530addc805603488000360801dc510a2f480ae3dabb800b40809ded004490808808000a70800133137641005a080b58d00360c8032080a9070017d8811e0801d7b00690c8306080017b054de082ca1a301c00480868a4006205d99800060801a6b000aac80163c8ac0000e117a0c00040258fc000208000ad0201e8801e080178d0169f480120800301011fd8800604d69c003622dec000fa083b3330001ec83e0494e54001608001b708a960803e081bb69000a0c8006380d3800120800a63d1892480a6,
  0x804b3b00074c800463d1dc0116037bb800460803ea103ecc4804e4710c0003e055d0c0072080085d00d36080060809c5f00053c801c0fab9c0074080085f05c6cc80120a999000420d0e7400422c2e68001c08011ab005790802a043fa4002402664c00e43036240024065cc40168088f627000054830c080008902a624800e080009508001510d84610024b54f48004057382800660b96f4006e13033002da2935ec02c60800a1302d730804608000fb0122dc800208236150010a080280863100008068380004e094286700001c80102c7b4c00502f2244003c6831740024047aa40012080019113e640804208011c5043bc4801e080142f097480803a080014b03204c80120225d80008080477100104881380800bfb197ff88034099f000056080a40f0017bc80ca02a6c00096dcf8840162080001d07aaf0815c,
  0x5b44c00063465300042083bbc002ac2c80800ce04fcac002e0806c3500b340808c04770800ba8aec24027a62fdc000180804aef0029d0803ea607d40058080187107fa64806e0efc9800d808101bf002cf8800408002cf04e8108018d9b420006608093ef0008dc804430fe9c000c08998b90000a4813c02f27400f808178cd0001348126080195109fe80815408001cd0476b8800c0800463018cc0801e08b53c00fe07743800d60800a61a1db1c8150080d77b005afc801e318600002408a168003c048b400014084abab00009880127df06c008a080003d03e4e0801c04147800e0080041b01122880340819dc9000a80800e02c62c000c0800aab00611c80405b752c003c04d0040024080045d143214801e0802ae3001590814a0800cf11c2a8c813a080022d04ea88814a080ece70005cc805a0800265090080c38808063410052b080aa,
  0x804751009e34807a09101004722077a400020803df30257f88016080011505b71c80120806faf006a38800208007ed009bec805e08ed8800180cebc8019801d53800620815fa7001d6c803c08069b5010dcc809a080032b06f498803e6a2ddc01e40801e2b1a6b74801a0800af17fc810807e14a08c003c08009fd05065480040729cc00da08001bb01ea40800a08001510eaf54803005fe74004a08014b1000db880c40832cb10004b083aa5ff464002a080052f09a808800ab705ac00260d326800ac080013700c030803035ed7000027d0b54001c0802bf30a8b7c80560857a81000148801003cf7800440800a61003c2080480a0550031602aabc005c101aa400de086ef000120874bb10000f4801668d360005ace0244005008027b3000a84801e0800757276110802212318c001e080be6f0006f0801e0acd1c001e080010160a3c8801e,
  0xa09984010e080037300e60080220354b40008180c1c001e08121930007908006081af030000d48040080719500159c802609fa880004d39950005a3727bc00062e4cd0004e080004708b92c800e03d3180010080058103325880a40bf470000a080002f3326dc801a08005e7585ed880340800097055500801e5900c400020309400034080c8d5007818801a08000c501fe648046080003b08006a3055669003270324400ca0215a000b00825eb5000ac080dc0983c5500001881b005fc58003008016f70639d88042a5f87c01260cc46803360805ae5000294802c08002e303ffdc80122425f0001c068718002c080040700ae8080220800347058ac4801e0801a3f073800804a0cc6d400061326e000241f1f380010080307105fb6880b638646400765e5ba000444c7108005a080058f10ef1c804201cc60007208025b106a8d480ac,
  0x81f1ff000150801801bd8000140800607031d78802e4c074c00060816f93002490801e08000c5270f9c800c0802cdb00243c80de172da00018080181d00b2508066080034706273c8008297904006401e9fc00e008029ab001fdc802a08b5d3900005880dc080007f080010d5a864102f408003590045d8842203c9dc0090082043700147480101b507c0042080036d03c270801ad11fdc0016063ed0005a01a544007408093f70070fc8022080e74700117080740801cf9151bb88064080009518ebe0805a080158325b024800c01df4c002008314c3000074801c08004c100837c804a08171e500015880c60802f0b086fcc800608001c90105d0801608055b7003c3c802c080d5c1002f5c8028067ecc001a0800949002be880220518ac008004cd6c008a0803e770007308028060cc00030455220003642612c000c0801c09000bac804a0599a8000408205130000c0856008071330007008372,
  0x725fc00420fce6000c6092577900001c80063a1be803363dc124001807387c001c0812db5000204801a02a280001808009e300c37080169691d40012081cc490003008060b094c0003c858cd80018080085f00a8d8805c08058a30005e0818c080003b08001cf0f7cd900e45bde0000101525e0003c08002ab16de9880500800373012a88804e0c3c2c003408006118ba0ac805a08b1cfd000030801a080096b2e552c805805457c00ae08039e5001530809208041bd0036a4855e08044db02f41080f608206fb0006c480223ecf40006001b600000c030318001e08001330192e480020376d80034372fc0003808075d1005e108070711db0000c10d2c8003c0343200042156d140030230c3400b608030bf05c3f0806c0f5968000408003cb05f070803008008f5004a10805408000490800b8802606e2f4000a080014bcf6108800c,
  0x800acf436dc481740a9b54013407be8c0028025efc008425b7ec0006d7296800320802d7105ac44820a08047a50149e0810e348f1c01d40da1ec000a9f8508003608001f308002d702fc7d00540800a6100ec6480020843fa500005080700800d0f00189080b40800c89007e78800814f8e80022080602f009a2c803203a3300060080137b048170803a99180c00843d16ac003e03f89803a0080006d0800185032a7900ea08020770a665c80301b6204002493702c005c08025ab000b54804026202c0204270e34004a08421f100042880125a4bf4000c1219940046080002b1070a0800e10486c000a0806c97000d50803c1a21b80056080198110208c805a822338005e670e9c002a0611e8028a0798ec003a08003370660c0801e40c41c0032080159b014060800a0802f290039b4806008009fd085e9c8158696884003c,
  0x80ff2b000150801a085a1f7000044803a080035900fa088020073b980022038454003237e82000720bdf940034621654001a080005304876080460800f67042c0c808c08001f3068254805a08009a900dd18801808397e10001488288080130d045818834e3a8f64005a28c0b8002808006f70165d8806002fb38001426fc80004e1d9734015c0751fc011a08001cd08002e701e80900100800665a8ecb880aa0800dff07690c8028a2927c000c0824b87000b7c80260800eb7000fd080400801c4b1559d0804808000e508003a101bb4100424c0c5c0018071eec00a806177c001e0800049048d8080bc080083300e30881ea080c811006144804abc1aa00148080b22d002130806c09a12800142e1ad00040080164f19bd50800e45eadc004c066f0c005a0804a7d015438810208000ad87a8e480c00800dfd0553bc801408002950065b480b484eb3c005406d46c0130,
  0x45808001e08000e502a364801e0801c99029d108078127820000a0812a0f0010a480203dea9c00101e728400561dfd40026a080e76b00523c8652835428001e08a7d1d0000b48030080051500af2c803e58ce10004e08048ef031dec801e08f078000c01b4400072557f3c006a3141d80026083440f000314801008907c00a8080092500fffc801a08237d10000e8800a08006a320163c80ae080287501f2a8801a088ccd700002c80160800295191dd8802603dcdc00040800829040ecc80060f7158000608144e9000114801a08005bf08005f30028790004080b795000f6080ea08c9f4007a5b3f880118080771b00331881c208a3cc0410061e04000c83662c00840803d190003f4800a0800617003690813408003cb004d98800a08079cf00051c8060080439303741c805003a1e400040969ac500000c803e094fd0001205a9ac00fa6988080114,
  0x13e7c800120805917002d54800608016af0d0d28800e0805e1b00a05480640393e4002403b2d4004a0800eb1003568802e08009550461dc80360800607411870800608028f701f59c8036081058f0002888020080363b00426880220801ead009834804e07cdb800a8d5d338009008002c50d993880124465bc000c02031c0012049878005608039fb00257c807c07af4c0038058a6c023a551f80008204f6bc001a0800a6733564880b22b16c4030208003016bebe0825008049b501b3c080141803280046189e7c006c0800a1304083c8008022eac002a0804d8d00f430801001b81000ba080aa4d0015e480127d2248005026a3f8035208072c700048c804e08018c7066288806208003f10b7544800a0fcba0001808004ff1b5610801a06e284002a08003b34d65e8805a07c114000427375c005a083d3d9000048800e080c0bb0075ec802a,
  0x50cd5400060800427005bb08050052190002e08059b30007bc80141938a400160280e0001a080e3e1004d7480180802149002744800608003a9132230800408016bd0094088008080103f053e5880bea831bc00480836f4004408011ab035df48070a4a39c000601c008003808289730000b88216081141f0027a4825e02a640029203939c00f804665400d00801b25025aac807a08009e35943b881260800623010f94802e08001010800301056a9100180809deb00054080120806b2d0009e480260e3170000a08007eb00f294808c0f940c000a56e230003e0803a6300131c8046081564d002b38803c08001c10800371040951001208228b90000b4805c08341db0001348046080013d0238f88074080293f04874080fc0802fb3007418850408005ad06e5c0822217f41c002a08005090765b8801e2ca824004216c168007c081b9830016b08048080ff85002160800e06185c006a4d09100024,
  0x8009550029b880c208000e508000fb018bd500c4200000758f41c80542e59fc0036080e219000138802085d2e800721270ac003a08007130091208008084eb81000230809a08018490043ec809e080167500646080301ab940000a4d5cec0044080246b01e40c818a2d18f000bc08011f501c04880de08008bd00202c81ba04f6680176080012500f6dc8022080152b0a2a388078083f6ef0000a881ca08003d70047cc80160572b8005051fe98009c0837a2100011080e208106eb0008648032081246d000308801c0eead0002411afd8003802fa880004ad8fb000660828aa70004ec80aed553580044080bfb90052a0806007c0a0001608000e32d8d54800e0a1bd8005808066e301d7d8823613ba54012408002571c401c82a80d474c01ce080fe9500051880102a8fb800200428d800b8080263f022c38804408002510b66b08114708998002809230f7000048801e,
  0x8001b1107b7480180e448c000809452c002e0b38500056080c3e30089cc8036434398001064ae0800320c892a5000004800a08013430074a08026080e66f0007f4803a080015dd034a080180800305824730804e0282b400308407ec000208381790007908010080007f01e4508020080004f12ba10805e080038fc2e8fc801a02a9e00064b3afd80176031c0c01f8080626500475c81620ffc28035408001c103227080640800aab03bc28803808000610800517024d8900040802e79000db0804e08019490036b480020800f95026bf08082080043f3d632c8036080260b0af680800243f864009a0c52c8000e080083f0d2a94803602e3400070080135d04bde0803c3232380024040ce00048080319105dbd0806e0802b99002894811e01d418003c6dfe00005a01b29400861660400070731be0031a17b60c00400800119021c6c819a08112eb00090880d0,
  0x5f6ad000600808ad70001f080180800d2b00a8e08064080004f0800445070cc900120801147001464805021b54c0036207068001ed81294001045b8d4002a352e1800421a4e1c001a081143500010080e40803e09013e5883660e3cfc042003008c008e080f517005190803e08656b1000094803a037aa000180801c8d0700b08090352d100036069f84000c4c434c00120800d2d004a58802a086c36b0000248092080092f002e9080407c34d0000e080081501c024805a08035510057e0802208001b709f8ac801401c5dc000608007cf0048b8804601d3f4000c080040904a574801808019b5000eac8062080058106b0b08024080207d0987988042080139d0602cc805e080095f0858a88066084a3ff0001a4802c08083b10005e4801c0e259c048601de2000140800853001c48846807f98800b409bb00002e7251240042080010700db6080500818e6f000280800a,
  0x94362000780428d0002607ba34002a0814f5d0031d0809608006070145ac8028080378d01a64c802608005e7003098831e085c27f00002c84bc5955ec001808002f9db967c80b408003f100d1fc80360801933008410809a0801a8901107c80020803e57000638801c086821f000060804e2b8fcc002a0582300006087c5e50000cc801e9eccb8001e06d1c40036080025108002e30111010050080023bb8fb2080b208313270000b48018093789100000c801808091f100df44806008012cd00624c801403d954000a544320000e08019ab013094809a08012530616b0803c17593800120810c5b00099c807a080240b05c5c0808208024fb007d7c8008080136901d164819c04299c00ec027104004c07011c00d808009e3002f1c8338080082300277c81cc085b7e90002c4810a0805411002738805808000d301e138804208026f501a7cc804408f254f00002c803405205c002408009eb00c6848020080010708001b10eb00d001e,
  0x800e1d03b0a0802c0802ec100a5588016080035b0800761004ac50018080068316ef0c80f0b651dc0044080649f00623c800c14581c00d24f2f5800040801c2d0360c0801e0823167001344804220fb8000387aacb0003a08040b7002b74802a08009f5001e78801808001d300f8b880140a7690000408000e308005bf015d990006104004000eb80840000c0800281008f488004080050300306080e658183401c00800db7002f348182080024b040c1080d80c78a0047e0800b2300e2d480547f926c017408006d96e02bc802a0829a530000c080201638800010080a1ab006ea0801e0800029080011b0666fd000214a0e0008a08000fb09ffec800a0235c8002668ff84002a0c4c48005a080121f0f2224801631dbf800120826df700038480540800b3f03d074800e35cc90001e25325c00b80a49dc005072f824007e08024cb007438803c0800b0302243080600bccb00058,
  0x802e37002d008032c75cf40028080048100d50c80200818f1100010c800608001eb1d00008084317a68000a080c1e1005d8480124f9ec00006116a5400121cd1900020bda210001c080079f009c7880060801279004284808402108400481e933c001a04c340001e55462c00b4080033b03f9ac86c60800c8900adb080c410f3c8006690bab40054080276d0007748006142f0800140800f4f03106080120803173000b9c804c577a940006080ae23003f488018080c8db004f6880140339400042080250100dafc801c01c7ac001a0829f000600804a6b000b9080760802f8300057c801e080002f08001df179029005408047ed012cc0800801d65000340803145005bc880420800c25001f7480ce0673e8007e081e41300051483f00ed194049208001cf08003d1015ed900040edba0003e0819c8700203c8022080028d0570608036081304500167480240800d0f083f948006,
  0x40b14c000401d214001a082559d00096881ae0801faf00870c809608045af0029108038080037700abe08030080265901aa8080480802a1d0171b0801c081de510000a8806602ad8c031e4c6650000e01ff3c038a080716900818080661ce0bc013008002599ee55480620801c2b0e3870800a08007f703f45c800891fd84004e01acf0005a198a7c004208142bb0003b88076531fcc003e0782f00082080185500147c801208164f50015488032081d093000134800a0afd10006c08005cb0401288078080bb4b009a38800c20aa5000841173d800142ed48000220cd7040038080015b01109c803c0c0f76f00000481cc220eb4022407c544002e1bc0480056086db6500019c803608530000160800551185fc48026070c7800420804337000b8c80b801ea4400540808f53000e04832ca9ba0401d40805615000d1c800a9e9598006c,
  0x800a1f73c05080200802077048f10827c0a2d7806700801ec1001bd8811c0805fd500422080ee493fa4002008002930c391c80060800617024f8880280804db300f138800208002811835448012080040700ae40801005dd200006712cbc000c08414af0000cc808c0806629001a74801c0800e2f133314800e1e53f0000a093114006e080e129000860807608197bf00195c80021b5ef000dc080002f04c69880148230900082da115c0026080103f05530080244dcba80052080c3ef0057e48110062fb4014208024d70014d083b00800c0b005cb080241f0e580028c26ef80032082097b00007c80c47f72a400f8080a24300308c82aaa51608000c08021fb004d708014080191b0a24d8802a080380b0011b480426602b00034867078000c040ad0004e0806c2b006084806e0673d8005208077a700024c810a08071cb001180800a0300fc0008d197a40024,
  0x25247000c019b050002e084cbe30000e4853c14b59400400a3b1f500000c80080802773055244805280a5580048083f9af0000a8804408000590750b0800c08004bd0f4b88802266855c000e08014bd00131880600533f801080801d35008f0881002cef38000251abbc00300a854400403c24e4008408002bd207e048012462b8800de080188f02d78c801a0472480084744740003c0220b8004e08019cf0462bc80d649cf8003740a3978054c024700005438c7580036026324002e088b33d00003080380803bcb016a2080282641b0001a290edc0004030a8c0008223714002a08040b101fa3080100802141009150800c080179b236628803c0805a7f005880802a08000df0b408480960800c250a560080060804dc900279c801403102400540803e77000c6480046728dc0018174e1c00060525600018,
  0xc656400060800313028bf0802c782128000a08f29e3000024802008035d5034b9480240800a75168b2c801c08022630017f48302080f18d005f6080d2396f2c0036080d321001610806408042b502d138809c080274d0439b0817c1fa0d8002208016ed0055ec803e082588001219304c00283b5d6400080810e8f0018ec803a0b00a0004808005db3c3570800c022d2800d20801247076e2480f002b0ec004e065478004e25c794005608002c500bd5083840807ef1000c88812a08133bd0000fc8080dd3c54008208029e90dc2308026080042d0e407c800c08000e3026854803ca357dc00280475a4000201afc00042080010d0f38ec80de0af2800076080107b019c14800e0801e6d002c48801c081e7150003c0808601b32c001c0808dcb001674802a08006f1018078812808177610021e8801c7c3f20008c091a17900003880f408095b100432080ba231894003e,
  0x800c9506ebdc801208005bf004b50803a06b64c003681a770000634253400fc26d324014408013273ca11c80080803bb7000634819630673800142d30a005343b8aa8005804255800e01ec428006c29c1b0003c132fb8001c08027370d0c808020080080f01cfc0801c08000c508001cf031189000c08a930001e080645d001be48134080f4bd000f34807008002930973ec802c080c9cb000734801c080d9250003e4800c080a8a9000a2c806801d03c002e08f93a9000018801808045310070c8800c2e6e90007214433c005a3705d800780acde800780801ab102b5a88012080c95f002cac80480802a6d00606c80b008240fd000604800a7172d000fe08017bf001264806a08036050655e0806202d04401060802395002c108054080010f382ab880a4b684e0017e08c3a4500003c80960801537158448806e1371bc013608046df027150800c567738001e,
  0x801253002aa880506b73f800ae0800a992165b48054080223911f894803427315c002c0b44540018a86a3c0084081102d000adc864c0805b870003cc828a08009890d76f0801001c3b0002a4cd8440012080062f16ed98806e08e847500001c8022642258000c0802e03001200802c64992800040800e09005ee08030080006b080010708124100786dad30004a08001df01f81c801808001b700a0cc801027411c00ae08020ed000750802a6b547c00500810747000dac800c1966dc0012084e0170000a0800a080019107263c8002084a323000038800c080d2c7001390801c08016070a153880aa319204000a0f1ad00020431290009a0801c33044ed4800c080017f0800185042fcd02a608022b7000948836208095e90012c480b245633000f2033f4c01c821eb8401180801e0b0b3ed480540a2c3c004a0212b0003408003d70055c88026080014b01fe2c804008058f90009848014,
  0x80477d0019d480260810b130005f080400800c5b6dcdd0801808a00130000c080560800d3f01fb3480540801ca50013dc806008093e5009ebc82f8080955d0038c4824c08001bb06cd5c80bc081c2dd000b2c803c30d66c00460305e80030080025f019608815e5a7edc0010081173b0002dc80bc0804d6500394c80460800e9500ed18801e0800373005c048020026e7c00641ff9a4001a08107e7003a70803608128150000c48004091af400b008001af00e924801e0800f4302bea0803602ab14004006399c006e05a9e80094080103f19b8108014028b68002a083f8710001248168090c74002e08005cf002cb881400803541088d488214c2826001b0624b40016e08008e90b871c823c0800049080013d0e3ced008405f20c0076080279d0a9c68800c7c3aa0000214b80400400b2614000c08a444001e080224b0296588036dd59d4000e080009708001f701da81002a022204000a,
  0x2bbb6800fa01fe9c002a0800115018240804e0800fd300186c8084080023b07209c8296080268f002d70820871df6002300800c83075100801e42e0ec001208009d9044de080be08009ad2575ec8140ab109400d00802e2d00d6448014080045d01876c80060800f5303b3b080540810d23001c7880700805e850075a8800c0806467000db0804e01aff4006ca3386c004208344800a408062db0003d0800a35633400d29372a8015e2a14fc002a08085b70002f8800a0800a313e9d24805a08032e90005a0810803f9f001ca0800a7b0b709480060803e81013670800c0801381002a0884144e79d00004081eb6b0000a8800e046ccc001c08004ff006aa480361e3fd800e0d14b48007208027ef00a57c804c080813b0092dc800c08023a70661d481220801d1b00929080480801f39009280803a0b8efc00620a8b4a900000880100800e8704d02880069b544c004a0825ca50003388166,
  0x249624002421504c0006080041b02eba8803e0a181c00e2080002b080013716cea9003e4d6f0c000413d4e4003c2cd81c00143172240058080f8d100015c80a803cc6c001e0ab018001e08000fb02466c80260805dad020a10800a0805c3300057c803c3317dc0032043160005408a7180088087ff510000a880146f0700005a080343703e924805208000c53bc29880aa08040b70034948318d813ac00ba0805aa1019510818c080281f03b528825e08020b9010964825209c8d9100000880101d85a8004e062634005025911400340801297011e2c800e0268e80004080043f0f2af0805403ce280024118920000e0801dd700226480160885505000138801808018b3146328801405b640002817e230000e08000a7016d84800a0829203000540800609ef7c0042080075704275080a8039060000c080069d003678803c0802b3f00063080a4,
  0x8001bb011514805c08023bf0603ec80b2c3cc48000c0802a4f03d77080180800305044be0800e1cb76c001002ba1c001a080017b016d5080584a9dc000180e90d0000c10000592038f8800e3220f4003c18aa44001e0808f4500032881ba085a8e700021c80201e4234003a08000e3104280804e1204d400320800c770a6280800c0800557035548803a208f44012e080006b091f2883a6045084016409737dd000014805808011d71215b4807a08009430028a081920805e75000cac8010082db57000054801801ac64006c0802285010c5c805c6821a4003a10000652dc91880c80800ad98ec9e8800c3c88c0003408002a500f4c8808a08005ad0222848002080006d0798408028037e900012b22bc4004e08147e3003570800e3c84ec002e0e29c8002c080103d03772080e402d96800c00b3cd803484f27d8013208097cd0003d482c8080013307e1748024,
  0x174b2c00180e09140006080148d12833080546d6b88009408001910189c0802056e58000b208002d7080030100af8d005a080015b00c738800804c9a8005402f8d0005204a55c001a0801d7d0947c8803c0d5020001c080073700b9b880ba08054b30014f4800e01a758000ac88cbc016a080553d023b90808a080109d00916c8016080023b32dcf080c00679b00042151fec003201b8480084020300000408000a708b2a880bc248f800154080835100085880300800cb33c9b2880860805ced011cbc80760800977037f808038080005932ddf080240ae10ed000008810c030690002a071b1400900807885008a6c802ad12e7800f008001bbcf7b78812e087431d000094824401a49c054e02d2080030082f92d0000e8804201e32c0046080010d02b3c88024080006708000bf1cbc91002c083ddf3000068804601ce3c001a08055d901f3d880043c96900036,
  0xa9644003808000c508001af049da5004808008c306469c80600d06640252081c9c900010080280937500048085a1ab00006080300801e49001740806c11df78005a080055700f30c800802320c0054080ecc30009948028314454003e1e5d50001003a890006e03686c004608020e702c358801e023eec0086080058109c1a0801c01ad48008a080fe7b00198c808402208c01700800ab500215c82b20800fd101f2e88202080d03d0002f482a201a800000a0809941000b1c800e08024dd0019108028080018506df8080260815b0b000334800a08006650358e0808a0800de7019b24803e080026b009bf0800c1efce800640800035080011b2037f1005c08156610008188054080b5ab005b70802e08298cd00015c80800805e13001bf480067dd8a8002808009710059b880540801d5d02bdd080840806cb300175881e614904c02ca081c4330011e882220802a6b01da9c800c081c91900186c809e08001750115d08012,
  0x2e237801ac9b5090001c100000b3f24d880202dee7800127bf854003608017cb002df8808208003ad018f3c802408000e308003a902a24d000e0800241023e008022094b95b00000c80600800af300222c8014080227f001424806c92618c00340e34b4008c08086210030c4801007bffc0086024cd0010808083e7004cc080a0082200004a02ab5400d0117c54022a02a17801540a8b70022203aa34001808016c30cea24800e0800aa900724080480c35f0000c0801b59055d68802a05acec0040080028104308c803e07b0e8007608005cb05775c80a441e18400460800f9516828880440800049080018d0a19010084080001f07c8b8807e0800d130380e48040039564004e08012233eb0208084022098004408acd8f000050800a080ecb900012c804408016cf2865ac8070080610f027b6483d45c892401660800b110061e0800c01b918002008004eb10fb388052,
  0x802b6f000e04800608000c505e650858a1e0cd4008840b23400380800d2d12bf24801c08001cd096f84800208016eb0deda080180800dd3001b70802e0802c690a3f5c800208005b301c0f0800a0810a410014348062050d98004869fc38002a34ddbc002208981a900003080380800281019a208022082c5e10000cc80205a1234002a0807e290008088048d8d9a80172a17bac000e0806c0500374880160800053080041b037f1500300801327023cdc80cc23d24c0014080dab30004e482aa0803bad00337880d80eaee8018e03dc3c01f608034af0221a0806c176d1800d83816a8000808004fd289ec8808e098304001a0d6f880016bdcb3400080807e4100060480480801d950051d48010080b0510006b4808c067ccc00400a4742700000c80140cf25400c40c423c0002080007f0488008078080002f0f6c70801e0800281019d5c835e085f68010406a6f00124,
  0x8001bb022548803c62d6c0000e0800c0b0265cc809c081a6ff0000948078665d7c007c3465e4016206204000ec022e08014e4e6f3c02463444c0003c0805dd301156880685cfa28005e0cc06c012e080045dadd9e0800a01dab4002c6aa0bc00060800623002b2880060eff2400340802c390014c480320446900028080008b052ec080480817d710006f080d8080078d25d28080863c4c1c00ea0b2d6001a8a830f0000c08e4fc7000018811603a39c029e02c8b00198080025f080031d011b21000801b650007008001bb034cb080f2080044f010f248058085fdd700003c800808018d9004874803c30853c002a10e640000a03b7cc00026034d800661f7aec00247f213c0016080006703ea788006082734700008480020861fb10001188018080e61d00021880828e611c01981878b4010e75151801ce,
  0x80154900439c80220813f03002af080380800907037ea08090331cc0002e08004070072fc8108080bc0300018c80a40c15bd700000483780800b150fe704837811158c00ba0241b8001c08000830540008002080004f080011902e86500bebeba80008608030a3006d6c807c0b90f4000c03297c0012080422901434080422c394c00180800a7f04d964805c0800ce30084dc80360800dab7001c8800a24e04c006808016af00f0ac801e08029d70005d88058080201b039af8801e04304400140bc3cc00700808ba3008c04800c705204001e080007f08000f101fb01007210000a3061e6c819e0802d43034aa0802608013f3046d8481e0081460300215c81ae080019919fde880260800bb700130c80a6080006508000e54aa1e1000621d284001e0802987001248802008002a159f968818608000c108000e51bb3fd001208001850800397017139000a08002abce1594807a080111502f6e0815a0840ceb00018c807e08694cf0001b0813e08039830018cc80c80608140016,
  0x8001cf0800233050a6101ee08009eb031b9480b401f4e400422de008000c03d540008a088aedd00003480041ff08c0012080006105820080180801163006a5080420842a9700012c80789effac012074219400020800265080045d009179007c08089ff00312080140f21b8000a080006531701c8050aa804c004608021fb0fc9a8802c0804dd700412080100858c00056ceafa40016029bc800a2361ca4026a09063000062118fc058409711e7000014805a0d6df8000408162230028808032bb78fc000a0802795009018802c0875d9f00017080161e6b1c005408008bd2d4584803c03f924002608017b9076538801c08029110daca0800e08000a33218cc80d805f5b4003a0801615030120803e091534f0000148016080022d0ab7c880020801da5000824801c0801c8b00aa94803c08036f70031bc8006a4f9b8000208010694bc634805e080283d002838802c0801709014b608006,
  0x3c51f0007808001fd00c72080061629b40062080164f001b5080280800827b55f0080200813c7b000340800a080135d000f6c805408085b7011e748060080d397002d0c803c038ab400240800a6f0d4544802608054710004a8802e01ed140078607a6400080800d3d156df4801608005ab07fd108068080245f003260806a0287ac012c1a4fcc0008756fc40030674e7c00ac41216400e40800eef68487c839c0800f0d004cd48102559ea800080ae808010608000bf08001390ccdd5006c0806d7b01593c8002080c6910051d0801c08082bd0016f880c6021b34000c080033d0c876c800e1a39a80042080d62d00035c8090099794005408196610009bc80060800067249da0800408010734404788020080011508dd88803c0800fa108d4a080940274f8001408043930031f0800603cebc001c080889300f4a48032080a283000bf88064091fe0014a12938404ac16e1f4000a,
  0x8052610014b8806c790fe00014080049d03e87880300dee38000608218e300064c80584657d4004203265803988f9248014edac4cc036e445570005a093f9910000148028257c7c00620801c8b088a4880400802881000648806e08092210063ac8010080017500c26480360800c5b003900803808066f50046d080160801c33001734800808036590019c48064080116f1f400480060800b8901b7808014080124104c0d88006080038f172b2c8054080224f004f548078080092304da8c80460801d391109e8801eca8d44001a0810ca9000848801e0800f5332689c807c0800a933a296c80380800043066a94802a08012bf0af940802acd1164000630f520009699729401da11df8001c6064c5c00067bf1c8002436c72000540800be1021498802602dd94001e2fbe10000c020a98044a156e8c004e41dc280028082cca5000078800c0804285045cc080d8,
  0x11409000a44e4e58005493ee40027c01b1b8011408013ed041aa080b808002ab0cbaf0804412b28800ee0807bef0058d4811c8748ec00289132540060ad4b34000208000650800067152681005208286d30002c4806227f84801780963a80018080002b09c768808c4efc2000ba12a90c00241f53bc0046080462501e018800805c3480052080041b02882480420800dfd006720803038c100000c080275f0025f8801841c4d8000ebc26dc006a0287b800ce03c104066c05bf1c0126031168005eb3c304002a081b9d70002b88074080010f0c9130801c44ebd8002a7c8e04008a0802b99004d70800e01c63c000a080e46d004140802ad7f7cc003c18672c00bc0817aef0005e4801601c23000060ad1240018bfdfe40008080a59d000694800a1900b0003208001190d27fc800a,
  0x8000b31f528084de61947c005008002a5735224801e082459b0004788040080015d00edd8800611b554000eb9ad400016080050b01bd1480a4d1d23c004205e2680004080011b016ec0803208066c50002a4801c08001cd02052c801419efdc012408009593f3eac80380801ea10127dc8052030d2000620a21615000014807601a910001883cdc00026080031d0a97cc80180465ec001206fce0001c0291a8002a0802d1d0011dc8012043ad0001e10377c0158080044f04d294821a01c59001ac20cd580250085150f0000a881b0222af8002c0800cfb001b20800c8d10a800829c41f4000c080008308000ad2d6dbd000c2ae22c00060800971020508800c084b03b000090805c08003ad03cd288010c5b9f8001408feae900005080a00800161080016f0159f1005401a4d8006808438070000b880420847dad000394801242bed0001208024dd04971480be,
  0x8063d9006b1c806c02b044001a3312e0001c01b978009c080c9df0001b0800e6b17f400820822d4100009080b6102eec016c08531ad000204802a08008cb00b0b880a4082c135000a30815a0802e9300065480fe06958001e608007f701a6bc82a66da048002208012b3005964808016a56c003060cb5c000a0801b9d0a74f080240812173000af8805607d384004e0285e0001608011ab00396c803c049494005c08001c1085d24806408010730399b4801e181bc000243a7358002a08009078b55c4801e080049304d1488012080085100876c80429ffe40001288d7e40024a4810401140b91b4001a081101d003a4880300805da30088d8803408a57000360801a7d0134f48056025eb803002e1888001001c9c800180800a81016818800c080b7d300069080500800fe905ec90800a1f917c00140800bb7015a7c804608200630000788224,
  0x804f7b0006808004087739b0000a8800c16cce000023d341400c4100f14024008046c9017184808a0805fe7010bc0815c083fb0f000078828204a97c00780809cbf002ab480060804cfd0008288020080e417004fd8800c022030002a0ff664002208003ad5c71f880320b88dc5000004800c0806ac10002e480840603f4000a080009d052200800879f4f0006608035e7005f54825e107248000a0724bc003204b0b001f8500000280cda0c2a627d4cc0022080092300f09080080800f53006ce080a216eab4000a080060d37d5c880c2083b3f50003a48048080144505e9348064080022d094aac800c2555f40012235b90003e71f51c0016081fe4700097880427f5f6c012c04c194003208001af08002f50254190022b837f4004e080099b0c68e8801203960c002a03b190000c080049d080050b0084490042080217d0071ac80840810a7500086480083b7be40028,
  0x8038b70186f0804a0800a75334b44800401b6b40014080871f002d7c8018a9efc4007e02f1e0007c6faae800021593dc001208014d504b2c0807ec54274003c01a24c008408000fb0952cc82dc0c7bb650000048600160324001608004d50800653003a21003c0800199016c38801201f86c0036449a1800480800427067d58801a140384000a08002a51c9080807208d85a1000054808c5b61e40042219d00002a0800833008eac80160800755535c8080180800095085f5080360f2244004e0800a132d96788026080010d02852cc010080142f145344803608811210000908002bc078c003640e40000780816843000110800408001f704156880360c576c00020809299007a48804c2dd200003c08033f1000528801208003553329c4801e10df58005c0800c8901a950803c088026300011880300d5088004c0800185009f0080e408000a30c94f8803c6825c00020,
  0x1e7968003008000431c93988042533a9c007208030a905fbb08002084d13700026c806c08012af0237f4802808022750022d48048041c1c001414512c000a081c9310009d8802a0805077008a2480480818ae10005ac803209583f5000010802e081dcf30001a480261c0288007053bb78006c0950700050558ad0002ea961dc004e0d8468002a065dcc006017f28c002c0800c4105272c8028837f240012080448f020f2880a8080141b0074b88026086bf6900004480ca8fad6800a47ec320011408001bb0b3e4880a00803bd703766883ec09332e300002081d2080083f003714803c080004908000610657fd01a40f59c40110187d5c000c08030e5000e3c80040804919006b4c80020806113027f88800408dd2a90000308018473ac0000e7ee41c0012c71500001c0801db700bf888018080228702edb8801e08002b300c0cc802608025e10d4990804814d8800058,
  0x800d870022ec801805343c000e01ed40005e095534b00000c819808003b914fd0c8018c776dc005ab8e990001808072d9000240825858ee7000140800c91010f58802a071cb4000408312eb00045c80500b4e5c0082082998f00010880309f586800b408004a3006de0801408061f1003a888066087ec8b00005c84ba47af780014cff3b000065a29a4005402ed140006042a90000c080134f0056d8800c08010fd002ba08030081cba700074080460802665012b7c8002523b50000418a93800380802db300b7c8801c67ce00003803f0b000ac0800a970323e880443b8c7000400440d0015e080009521504483368917b8002e0801c13050eec803008000b301d304800608ac6f30000c0803008000b5129a2080c0080a03f000f6080da08022db0023fc8330042fbc0046080017b0330c0801e05880c003e08004a3101f08801c08000c50800293024c91000c,
  0xf4128003c080024100a230808423aee800ba0802bbd00161485840800bf54d3d5c802a08157a50018b8801c31e2a00030080032b035dc080063230f4004a080096b00bc608016080193118a9d480148ebd04001c07d78400c241aa10004607d13c002a085fab5000150801a358b1c00a20800a75018d18802e080748d00036c8018092dcc0006080247902c820800c08025f900700880aa08002517a7574804809affd700001c82a008152c900016c8252080909b005840809608019c7013cc48016080d261000f788012037cd40018080010f5a60fc8048138e9400904e2b8c01b20800779002780828808081b30034d08018080dd87001e40800a32b74c00e01925cc000608e3c57000020801008014e30daac0803c03c528024e0801a7d1f078480360809521001b408004035da8001e66300c001820613c007e233310001e055b3c007a021ca0000a,
  0x390a540006080015b748fa0802e14de1c0020080101f56d73c802e08000a708000c12a46c901ec1be8b000c26db12400a004359c00086038cc001e0805125004480802e080010d0256bc803808003c700eef4802207167000500cd57000100803b030003f080180800bf500eb80805617a5bc01c008005db03dc74803e08002dd07fac880280900f2b000018803624dc8c003e035a20010802aa7001bc0849ded000038829408001eb0f3f10823a080049d00b6b480280800b570040d4800e17d1f0004808003710800641007b810004089211f000048800c08001610a33e0801e0801c2700927c80020801a690070a08042612d3c002a19f02800d008003d7015408803c84507000b020a8b000460aa574001208006f70103e080620800ce50024a480901fa9cc000a04546800ae080538303510c805a0801cb501c308800c08001df187e00805c089ee800b20ac29c001e,
  0x80335b00924c80140ce31ab000004801c080167500443480300a4155f00000c80020804dfb001dd8801c08000650507c080360c86dc00bc0800fef0012d4801e6cc820007c0864c2d000138800608209cf000474801e544020000c080013d017e38802610ee9c0012bae548000c7ae040000c118a180052080009d057e1c80800935f3b00003480a008008531da5ac80320805c870003a0807003258000c608003477005cc801208204370002d0812e080f3d1000c8c80822b6950001a0b17b4040c026f1c003813dd6400300259fc0052bbd19000484051e0006e0803a27019a74801c0800097080020b08a355002c6c65d40024080098f030c64800a08001a305f2f8802607d1d4004254f2a800103aced800bc08591001440bae4803820806fd70004ec80120800059080033d109ec100060803109005cc4802c08085db00038c804604d8b0027008000f1301cb08182,
  0x20aeb4006604c540005e08039e5014364801a129e900022028074000608004198743808020a7674000c437fdb8000c0802c9f000d20800c08008e9002688800608003130178148050080115f00691c800408001cd010ddc800c0282fc01e805586400b208002c52c8f088422053a7c04380beb17b00000480280801c19002cac801a0803b3900097080046a9db8006e09475c000a080028d08002a1021979000290ed7c00180849f9700003480c6134578002e0805171001ecc800608004bd0156f0803812c8c000a852c310000439c738001408dec00016080020b080027703b73d009c080002908000a73c17ad002c08092e7005cfc800a08001d32934908090080d74500063080540800161248958804e794514000e081a219000bb0801c0802b3f0034c880560801df90142fc80d801bb44058608da1230000308104080ed3d0008f880e207c38c0018040fa4005c1662dc0070,
  0x12260c00d0026dcc000c482c94004808006474f81ec80060b9550002a2559b400f6080041b09c1b080aa080060d39518c805e080002f98d9c0800208038a70180ac8082185e080026c2bf6c005aa812c801e6080c1e100029c837c0835b4f0000b4801e08001670699d88020349448001621d08c00560803f7d000460809073ee8000e20800df366734481620801e1302a94880080829f5d000458804e08002333d5914804608004b10030c0800c6b8e180008080042d0052a8801c0800a9702286080380815f670000d08006080094f0073dc80ca07dfd0002608031d500463c8054081a4a70006d4804c7825bc000e12a708003a1a8b840006367278005c080007f080010d0372d1017408044590028e8811a0801633003ae484b60e12f8010c081f4ed000270800c1e8958000e0ecfbc00541a47dc002a08000e308001370ab0e1006c01dae8000a01be1c0014,
  0x80183b002f7c8024080006707d3ac802c080244d00985c800a0801a5100a0f8802c7a7da0000c0803aeb0172788118297408001408003290800517007df100520854d7f0000fc801408156bb00130c805a29ffb0002a082c6ab0008548022832308000e080312700121c822e0801edd080a2081382e3a5000fa0ab1dc700000c80500801c270020b483ae08006f700710080ae022924006a080003b1e44d08024080634100e088804808031db01a5f8803008019a9001e78804e203574004a085bae30000588052080136916917c803c3de8f4008c071adc00123b2a30003a08deef300003c80120821e80042080184d00e1e480380800137080036d01c3f500d00800eb7008574802448a41c000e0800fa700d7808016b457e4006e03266802ec02586002160b28e400800805a850030d481f80801b4f00ab4481a801b69c000e081276100017880240f5090000a08007f75cda5c801407390c0018,
  0x8d1aeb00004481ae01f488047a081f09d00014481568069e80020080551b029e588052af90a400420801459006270800201a384004808004490224cc805408002810254bc80420812e410005b0800408000df04d478801408002c569ba20800a08003a111724c808c08280ab0001fc805a2c98c00006167b0400300b9fd1b000004801208000971b5170814208000b508000c11ceb7d0110080082102479c805a08044bd0005a8802e16b2640078080085306624c812c080007154d6d48036082a6910001f88014252da0003640f07c009c047704001274438801683c126800a608009d901ce84803201e8a801c80d7f0800580a807800560801d7d000ee480100800517016fd48026c5200000940829591000438804e080aba700bd0c80b40413f400d4080092528272480b40b2084033c35d17c00f40c7e24006ca3a55c001808000950800107022cbd001e08689f3000060805a,
  0x800fb3001b3c801a0b122c900000880540806fbb001b70802a0804e370016c4802e917940004ac906c400120a6738001617085c003208032b7008c188006080055d21947c8028c3c8dc0090080a58b00a89c80ae08114010047a080e6080375d005174803617f85800700800d21728d48809c08005110e3850803008104f9000f3080480801f0f004920807206fbf4000e08025270fd0a080fc10d8a800520800175660204817a48d5f000e001d6b000ba0801b7f01aa7c83900802d65005c0c8064030dd4003e121318006a0d6d94000805e6cc000a139bc0005c080fe9b00039880e8080123100b9e880060805afd0013a4801808dbc5b000054808008f3a4008a080102b1e3f888004117720000c08012b9414258807e08a1a7d00003c80484a841c001a0a1668001632f2440048080e0b9000534809c0dfcd400c20348d000940800059080008b271c09007a,
  0x800cfb003a688038080549d00336880763dbbc40228080254b011b5c8252080031300be688114080035b014190804408005c900399880060294ec006c01b254000602535800fc080118101ac20805e080855100141c801a44c2d000520814a0100219c80780cd98c00500271cc001c08020b9148f5c81c4462fc4006c080022d040c04839a0802fab088170800601ae4400200b28a40022026be001260816ec100009c80020804025002350805408003e55353a88042082bab900008c80820a42e0030208017d5038a7c80280288fc006c6a059c001a4e2bc0001e082d0310002fc80120b7860004829c590000a02ad7400362740b0005a0800f6b00513c80060803c85005970802408030cb0633a8801805989800aa22a98c003c6ca5ec00041abfd400020800287147440800c08022630069e880660a886c003c080dccf0019cc84cc,
  0x298ff8002c10ab60004201d7dc007209ebb4b000008804808003fd008a088004080007f08000c702ade1001421e81800044e6d5000601613d000666624840152080ab5b0014c081e401b52800f00800067031188816e0800805001f44818cd7b14c003c080332b00117c81aa03e5f800a2080c91900276c806606115800380800175849428809a0801a8909ff0c802638efa800240482f00006086bf750000348006080055708aea8800c1110e000125396fc0072bb9288000408000a708002a10364b100200800ad90164908030083962b0000d0813c080524300202883082754e8005a0800e7d0013c48070082344d00069c80d808009f700ee14801808093b5002eec8002082869d00013080ea0464d400720827c9d000188808e080d95700036c802615cb9000060801a050020cc806008033a3000704809a0ab3f000200f389001ba085b9d300005480120243d80018,
  0x809ebd003bd0800e0311e400ea08009712258e0803408000d34ef768801e75012c0060a7f63400500ab2d4001c08035b7059ebc800c0800dcd3b00c4801839170400420800d7973d1d880260208cc000c08006d300427c80400800869040b24800e081fadd000a8881c85217680270080a0570078f8805e27ed0c0032024ad80382084b91100003c803008001370800281026485008447636400020f25b8002808003b30a2798807a080541900a9dc80c60807edf0001e88016068364004e08053b9000c00804208016ed0af86c803e383b00007c08007d3003618806208d54401420f93c000d809231001b89efb60001e08009eb003c6480220804729008220803202383c005e080021d01500080b402017800780803599026538800c4a41b000c0080755f010a7080f208117130013e483ba957bd8003c0867a21000040801608f9de500003c800e08020ff038ee88040,
  0x896b750000f0800c0201d800202add6800183d1168001008000b5606ac88026080059900f28c800c6a592c01bc9fdbec000a50ddf8003608000433ed1bcc03c080785300b064801457770c00760801cf902db4080660803cc700066c80980a0aec005e08355030000a883de08057b500144c83bc0445dc0006080003506bdc8800a645294000e08301810009c8801008008050911b8801412cf50001e081205f000334805a02fc6000b8459810007e1a57ac003208010c90043d0801c0801021002808802a1dd864002c0870ac003a0803637011778812e0fb3cc001e08511510000e080061167140016078a08002608276fb00035c802a0830bc50003c8803005291800dc08110410000f08002068aa40168114bec02e2d5bee8012c0800a85003ac081b608007f74e9be4800a08023f902d0c0803c01a9b8002a080eed5001cd48072,
  0x8020ef007480808e06b7b40072703980000294fe1c00c6150d300024089ee75000038801808022030219888004080521b0003f0804804cb60008a080303b000984809e0803ee105203083e80800949346d40824e093bd400220800c6100e7608006d26144005408008c301b234813a02bd9800243e5af000180d8d40006602399c001e08000f1080020b0141b900720e72bc000a052a40000e784214001008027af00fb34800808002d700f2a4802e080467904db388014147730007c0ad0b800305348280084080458f0019b080b495608801980808df701231880bc0800551007a0083a2027f440034080f743000384821e0e4218000a08001cd0800305012f250012060360002a080694300315c8032080309500060880ba080020b08006fd007ec50006067d08007c0803edb0008d080180801525008880806208012c100e86c80540801c19002c1480581ea734008a,
  0x2208c4000c4ef85401420803a6d001f808066278574005a080033d01b60080ae4fc6ec002c07648c001e03a8d000be080496d00d79480120805a0100249080147d4088004e76bf1c01240800b47004c2c801817663401fa08001c9061e40839011702000dc483d08006e14f6840066080017b66bcc080042b7e68015e0cd73c0078020e0c00520800ce3002f5880083fd4f80028080a7bf0002e8800e0806b89006a24800c0e0a2c00106fb184007a67cfc0003a080051101b2c4811c0c84591000004800a05e800004208110690022ec80481d4edc005a0800821012b58800c08a915700006081040851e71000148810c0801297006600818c08085fd00022881f40801bd903730083ba0adb1c001e9e75b0002e3ac6ec00ae0342a800060611dc002408002410216b4800e08064490008d8802208002f900552c8032,
  0x805f5d0006fc81d6080232f009760849e03419c001c08108a700060c805008059ff000dc4802a05fc18000a2145fc008a20d330004813248000860b1f340006080514700975880100804ccd000348803008000df017f28800c036510007a080017f68f83c802a08071ef00114880040800e71390480802a9fec64001408010b10c1ebc801208000e904c2e0805a03de34000c0800bdd006c5c801c08071950004a480420800095080016110621901d415f150012c0807cdb0002e88002080207701d404801816a34400400801093003204802408cff40200080def500035c83a2942c08012408019930062d080d20802a4f001f74802a08001073144d8800841d8d8005a0800223050ecc8024031a3c001e03c8900016080050928512c802008023e30733e4802a08004d500a010800a08026ef000d74806e0800d3d0017e080580806dcf003810800214528c0046084b04d00006080bc08300230004788006,
  0x1eb1740024080021d036a04802e0800065080011b07e78100307bbee000420800e2f00264c802ab9ed58003208046d5013dbc8012080118302b4c0811e080238f0079d4801e9eaac8001e08001c1021e64801a0821aff0001b8801648032400746624ec023a39287000f401a95800a208013af0fee2c80b4080017f07cdc480cc080197900b01c80020a8b60001208001e7008a048006080036d2e0fd08012080a2f7000de4805a0adc68001608002bd080037701c86d0012067b4800020806c7700793c805e0801dc50007c8830e080f1d5001acc8046029d600264080f5fb0051488006080c71900035480900d4d24005a3ff7f8003e0a5cdc001e0823147000b00800a0806aa3003594804e0801b371ea3b080020a6604007c5ee33c000e0810ec5000628806a0887bbf00006c801408004a9007acc80ae0802a6d0ceda0808a0512d4000a08004b10042188086080215f0206148036080040f066140827a,
  0x14234c0016080007f57e71880720800779387b94806005b764015017af8400720801b5912a9b0801401a4080018339a1800222599ec00d807f02c03a80a1c7c00a40802aeb0031948078080010702482c800a09e74800020800161080026509d275008208000fb0800125158a6100260802581001744801e0800359017f088054166810003a080019107595480aa0832def0007588084080008924aba0802a94accc01de0801433343e90800c5aacc800680800b89014998814a08008f5001a14805e0800d1f03e6b8803808002ab26df888018020c18008e0811651003e348008080036d023254803a0802861011d78807202322c004208002230800527008f7102b4061f1802a004e3f8001e1106a400280806d930014c4801e02ab40000663e034001e0801b47035ef880bc0801f1b0013008006951704006a08009f71690e08032080001d0fac6c80340e438400064a54880392,
  0xcebef40016080018507891880500800305038a28802e0987b4005a037ab80054075840010a08003a107f21482e80800ae70330ec803c08001b7080020b010d0d001608029ab005aa8803008028c1000c18808032e718000c08adc000520800c4104bd44801208334270002288014d78bd000100257d0002a0800dd51acb7480184c7cc4000608012af026ca080200782e0004e30e9cc00d60804c610019f880a405a0b0031c9f7c6800a8063558023c08bb70003c56a81801f8904c88005e080007108000ef082ac500a808a33cf00003c8020080094f0039dc80582a768c0002097b98008203ac2c00144d1ab4001c08006a10bf004808a0800409007a10801808535d30000c080300800359d8036080080801c2d000d3080180d3ba0004621bf1c003844699c005405584401a2b8756800aa0200e4000a0593d000b6,
  0x1c15c006a0800089080042705ee01007272e0c400b40800209080062b00ac8d005a08000b5080015d038d010012373f5c000c08184490018cc801a08006170070108028080187d0ec940801808130b70009f08006080035b00e874800e08000c547d00880240800b2354a96080720801acf01abb4806a0be368014637de9c01020829165000058822608003c7499d948006081bc3b00030080782272500078137e20000c01c9f80014080008908001b1064d21030a02892c01460802bf303884080f608037a90013c48054080109108fbe4800a3bcaa8001aa4bc6c0072876380000a1290fc001e06dc50006c0802fd1011c28803c080db67000120803021138000266da56c0040273aec000c080049306c2ac8036080554f0054f080c008166190000f0802008000e5080017506173100be0800c9100180c802a080adf3008e20802c0824a2500008880d642308400021fa34800b8080011941af1880b6080009d0d064c83fc,
  0x3a276c000a5c5ad000ae063dec008008006f70023fc8096080343700a0a8802e08013432380bc803c0567cc0056c3461800061b0544008a08068ff0046b8827a10497c035a0809c5f000b40801e0800a9f00738c80860819f80006082ace500067c808a088fcdd00006880101039380300081997f001a8880440208f0001e080163904342c80280800eed11d8ac80180801c33006ec48044080eaeb000374801c084abc0054080016101641c8030080094300da7c80120800083551ce880260242a400240800fd10b500c801e020f98001008013bb156af8806201ca2c008206cd500036080bb6d00051c801208008a502184080441f9778004008000610800175030eb900aa05214400520800a6f01ecc0802c0802e7f001df880660813a6b0005b482c408000c708001f302ab750390088845700008c82ca283820002e0d1c7c00800801b4118d1548004080022d268f44801291fa280002,
  0x80425b0072a8803c080006dcd4dc08062084f28f000364824a1db8a80014082cee7000940801e08013bb0089a4800c08003c700d08480180816ab90000c480121bbc0800eecd305c00621922c80570911ab8005803b598001a080756b00fcac8010082e88f0004ec80660969a0300001880aa0d6e7c001c0801951014604803c60804c004ad2a4f0000408007ed0099a8800e0800de7040f048016080b7cb002460802408000e5ddb1e8801405a7d000ca32130c00500c4c94004608006b917abd08056032c3c00c40a6e6c00f8197f5c00a802d85c00ca01def802c4028aa0005a16425c003e080298f06be70809c0801bf7003fb883ee0803275001e6c802408090c1000b04803201c1b0001610b03c008420085c001a080029313b398801205c12c0028080384700c0248032087d8ab0000b080161000025080002b066a4500140805293003674803c,
  0x24084027808ec89900004c800a08000b50785b880120800ed500624c801a080139f03e66080181953d0001c0809941001428801801ad1800080808bd9000658800608085eb0038e480400804e2b03282c808405dd4400e00801f85002144802e0bfc8800a40801aab0dc4c0800c674918006443fda0003c080048105638880200413a8001ca699b000140800097080059304edb9002a0938b1700002c802a09a960004e02a9bc002a08012b900341080224c70dc000c391b2400c608020c50007c8809608e6a40066080051700ad70806808ace7f000080833408026b3015a98819e0800dc7004f1484260eb41000022acbfc00a83834d4004603c4b00012080c5770001d48024020dcc002c08007c318ad2c8018328db4000a08001c104f0088032dda424002a0863689000070805808e5c00008078af0002a0e1f74000601cb70004c,
  0x315f6002d008000bf0f348082ee26d7d4002a0804e85000bd0805608001af7e482c800c08003b39ae32c802a08002653cfdb8804622a8d4000608011d10728a080145ee0f80006c30f2c00226d6158000e09ad84002a033118001e08005090bf9ec80a85704e400280a2a14300000c80660815e0b000150800607b084000e08014e30319a880780eb718003001eea8007e01b8ec00240900a40022c0ddd0006e0802ae3003c3484a212ccf0030864bd60014808011c301f530802c0800eb1001a78800a080035520c274802433a8cc001a0815a51001bb8801251b97400300819ba30002e480e8121854008a08000250cf300801e08005cb22941c8014c68464003c08039eb00049c800408210050011dc80140806475000f7c80300826a010008548016080018504a6888074080f175002f80807208006fb01b974809a14f748023c088634b000050839a,
  0x803f0b06315c800e080279d00c29080060d57fc0052080025908002ef0187e1000806cfb0005a02405c00dc0800e3b01c07482ea03adb0001c083b1f1000048800808000490800277032cf9003022d5280072080427d00a05480c6080033d0800655008d69016c0802ba3065fa0831e09e244005c0800a6f05f49480100806fd301d0c4802c08002653be2ec80300b9d1890000048012275dd0002a02ac94001201f478000a080210d03bfc4801e0841945000078805408000a7026a00803c0800e5d001698801485a5a0005440b7880010080260b001ae880180800a3d019bd88068b1aef8002a2dd60c008a080035b17f7108012053c8c004e080904300ee90807cb218c8003804a9a80006064a2c004e0800199019b20802a08040250249bc80720800b571f16088048080ebb7000118801e0272cc003c2e7a3400d20800fd101fcc0808208000f10e192480849d6cd40032080051b380c908058,
  0x1a618007e080061100335c803608003e5004d208018080457d01ab10801c08008dd881d78805408075fb002730801e136b6c001e08024290131b880720800119064c2c80c20a2fc7b0000108042080026508002e300736d00220802c870005b880420842ef3000054800285f6600016080094f2f86ec816e0805a110091688006177414003808003711e7c24800a1143d8001e0e865c001209ae1d7000018800c0800c115dd1d0808408102fd000108805007194801e0089a60300009880f0080007f04f32880d27ac56c03cc080207d000af4801050913c001406895c014263bc40002a0330e40024156e7c000c052efc001e1fd370001a08003a9356d4c8010080259f01e41480060e9f70004a7081e40028082841100059480420801c450190c88026080004f041e3480340801c4f02b764803608010a533c3a8801e080089b001c7480ce0800f431492908208080002908001b11588810084281d180006,
  0x7e17c004266740000240800b9300917880048e9fb0012044a0f000240803bb9040a5880a404b020006a03f54c008408146b900012c80360805c89000498802c5f23c000a6248544001408019cf054ba48006080079f008840800c08013eb002f1880e408020ff0343a0800c0800bfb00bde8800c05adf0001e080119b002794801e0886c1b0000388018441f08050e1d6fac036608001373f52e0801a89a58c000a0800dbd00211880240804f190365d08036055efc0042080023b55eae0804a1f7164001e081bf23000b3080340807385000258808c2226d0003a11454c0006080128f006150803208031030569d48024081103b00015480220802e6f00066080b0080017f08001cd02198100126f072400540294a40012336530000c17e138000c56bd200018080027701a1b080281a616000320305540034080007f17003481761853680270,
  0x7fa04000c0d0764002a080020b0625088044080055d08fc50806608017cb00f9f480c40474cc0018080e851005a9c80204d66e4001e08031c301aa508072083f23f0005a4800c080139f19bcd48016080006b08ddc8803c080057703ef10806e08000b304a5ac802e08023c901339880fe081fa110000a484fe49cf0000161aea040048082341d00009c80cc3861e4017c080037100ad7480662359d80040080015b01b5b8801a0801ad704a2cc8016454248001207d604000e0380f8001c08011c5017010802008001df04bc50805e08c64c01100804b1300295481201cce140088053dfc00120803d2d03d500801e01fc7400140801ebb006cdc8028877764002008009fd002804808808003b908004d500657d00900820555000e94800608013f90285f0801e03a584000c08005cf01392c809c08003590e262c82040844b5500011484aa4dcfb8000c0c7bf0002001ee300006,
  0x8015bb07e96483fc103114014208001e700cde080740800f25007ee88024025c30005e08024f700090c8006080a3010003a88026de0494004e08009c706f2c082d00bc2a0003c1fea7800e4082686700016080280803f5f009930802a16f29c000c1d303400565fb23800100610980006083362300030c8048080362300804c801a08067310009b8805208159b300164480120810b7d000540802a080011b97d40c80260596e00034509cb8003608013ff0077f4809c08000fb04dcc4800c19a934004e131460000209cf0db00001c801c0763a400200800b150137bc803a2aa710006249bcc4002ecad31000e00800d85027a90824468be18002408001a5117fc0802608035bd0265dc80520ed6f0002c06b608006608eea400dc0823e8b0000b481b629f0580014080024b6292a08046080560b018edc833e0807a9b000278800665d5fc0004,
  0x7b6750002a184cbc011c0b00ec05168cb3d800280ba6a8001e080007f080014b328f5d000208002770127e880100801ebb1813c8803208005fbc3064c800a061c50003c08d8b8000e080130700baec802e082e1db0004e0803206c5140004034adc001e02152800600800f5b00d668802c0bee2000c40801741003888802a0800047080006d2846dd012204f4c000822c77d400fc01c59c00a2040e00000608027e3001194800e0800d2100e338809c11fda000220d4a84022a082ef97000248841408018d7006f20824a081ea6f0002048038080025f00b07480120abffe1000008802a080e74900031480100817689001b6c803608a71170000d8804a0815e4500205c80342ceb9c008c01f16c001e14d0980018b85958005e0800737003504802a7c60c8000802f5d8002808003fba84d88809601d3c4002a3c67980084080863f000c608062,
  0x8006cd002ee0803c08070ab00dae880f208083530009ac843e08045d901ba18800408002efb6afc0800c0ede58001208003350cc4bc802a08079af0009f08014080194506dbf8806008001f700b7e8810c0803ad5000510800cb44308000e0803c71004354801e0800c83028fc0803c08307f7000788810008012cd036df8810206eff4010e0801d9900766880540802983009c008038080597b001c108016080031d7cdcc48048080059300408c80020801d3f020d7080a0080077315567080da9d7dec00e215a6c800c008202c300052882be0812ed7000d7480e408004cf44dc0c800208f014b000010801c0335b800329df24c008208008410609f0803e08005d502365c8042569990002e080221b02792480380804e190174448012080020b01714080220806b0f0088ec803008000430808a4802c19399c003a02e7d0005c0800509003d28814a08152f30000ac817a054e30005a08006a11a7794808408008bf43d2c48060082e421000a648052,
  0x28b8402520800c2f037128810208d8d7300003c808c12f32c00180f595400b2080026519b708805c08000e3080011916fd21002206cfcc00020803c2900f5c8801801c8f8004215ae14001e080051b003db8807604dd9c005a08057a102c77880149280a000a203a1ec008e08002770144c080aa080009d8098e4818c0b7ac0f000004804011d6fc00080d604c00ee0801df509dcf881040821e290000e0807e08002770544b4824008263cb00062c80185cefe4006a032fa0003c0800aab002238804808092f3001a88800c08030d103fb4080300e35e00042080762d001764809c08005c900c5dc801ab0a8b000042bb13800180800611b06ec8801e1ec894007e31e00001b23d245401da08005fb004dd88166080042701c854801208135a9000d388032d354fc006a0853f050000c080540804799028e18800204c0cc0018080091d002f1480580800a6700429c808a,
  0x23114000281da3f00024083030d0007f88048348d68000c0804fff00d38080263a07fc00e805261400ea08016cf171bd0800208006df1a4f64801608059db00792080080800119080013d2099510018080d96d004a2080180800a3d00ba50805205b89c025a0aaaa8300000882280800f7f02e0d880100800301584d78804e0f7b24002408001df007fa4809204e3e0009a08011a536690c81b2179db8010e0803ab7008f8c8016080003b0738c080a218231c004e0800d0300c8a08030083d00000eb7127400280ebf44005c3b38ac003a0e0ef8000847916800360b1e24009c0800419014adc810c09b17cb00000c8002089b0ab00002880ee04d3ac0060027b0402240801b8312e3ec81185bdafc00143447bc0084095d86b00002c8010051cfc001808139270000fc8006080016708001af03ee690008080e22d000ff88154751a40006e5879cc00dc,
  0x8009f7c8334c80060a0ce0004401b1780012060d4c003618f77800540800257827d208072946324000a081fb7d000648804208006651232c4801a080321d008e1080300242f0004608000a31be8bc802008006a30b3b94809a7d80b000d45e4ea8001808047dd003da880242a85f0004e15946c0060094d35500002c822e08079d5000748821a1d1b04002a01a070000c0800c410573d8801a08011c30c362c80220f7c2000420800337032c1c80960811be7003cf080a44504180100080c1150026e8802a072b04004e082f3e9000078801e0800ec30381e480c0083ce17000234803c01a724008a0800e59012570800e069374005a0800557006be0804e0804207000b14806c5b502c000402b0ec03f8396d54002a084206b0002e081c202bc1c033c60142c0012081c8710000808004081e4eb000318804206672c000601e6d80014,
  0xe9bd0001808001cf0a0b80803a24723c011c08029e9003344830008002ab01548483d20801a170401f081680801ebb08dfe080040833e930000a88090081686d000468800c922020000849ed10001008052eb00c8108024080fbe90008e8801208220a500108c8050b5d86400160805d17000348800cce2fe0002408000c5017da880200800e2707b548805808049ab001c38801401c7c000901e4be0003048f1c0003a088261f0000848078080dc3f0047c4802402a2640012025b3000120800989a1f784802c0802e0d00095c80720807991017c9080220800d7900c81c801e080026900c27080060984e5b0000248024080cd9f0070a4800e53a6e00016089c47f0000b4800c0827f5f000204809608054490003f080d4080110b007cb883580dbdf800b4080102500663083c208b63401480801b3101593c807209f0f3300001880680807121007e28808e08033350149c48012231eb8000c08007090022b08012,
  0x1223600006080144503f31c80340341340030840e4c0018080285b06009c80560808df70004f0808e08168d10005dc80c608024190010f885e2080232f05da8c82600800a8100b7f480060de638002408000b3080029501d0510004080057700a068802a080007f0c5184802a0801c09005d008104080055d00653880a2b236f400060906e6b000028800a100001db190cc8014080020b053c3c80580807bd3000684802a1b4068001498a9400004122658001a677794003a0839091000090801a80d83c00100817a8f00030c803e08011d11c36c080460800dc9006c3c80080817ca10001cc80303f3064009c3c2384038a9ed0b8013608003a10076d481a6080142f01f64081d2092e2c00de080003d1000e0802a0802849001bb480aa08063b300036880be081736b00084c80326c7a38001633d854005049f784001c5bb96c000608000c7080041b05eab9000cdc54b0004a21d6fc0036,
  0x4135b80018029638001608014d50054cc810a081e5cb0011f880760800e17001fbc804214308800860baba4000abdaea8001811b998003202770c00060808ce900380880700800755082758803c170f70000c0802e79000b28804408010c101793080540802ac503ce98807c08012af042c30802c0804561001d4880e20406a400b4060b4c001e08152a1000150822808009552df5a08162080a12f00033c8056b1265001c60803dcf000774801e08001f34e6798800808ecd550000388042088439500005c8040082252b00015c8032b365d000780a33c00024080a0f30041d8802a03f55c00900640f4016636b838003008000713994c880f0028de8004a703cc4012c01c2440096058d6000240824797000c5880361fce140102493c28009408001af031b00801e10101c00084041040022080badd006e10803061ac100098,
  0x80ede300605480e4796f740018217fbc003208717800640812a0f00018080260800a9f27d88c800408014710f8454801808051a7034be480020806c550007a880460800c250404ac80440598cc004824ac3400760804e9b002358803635886c00bc082993500033484d205b26000806ab2e00142080181d0010148038083e640046080036d292b6081f80800ac107539080140808d5f0084e8808207e864001856508c00360800029328ff880080800e8f298448804e02794c00240800139098ca4801c6a65fc00301eb70c00621c9a6800060806f11000344801c0802e6f05d72c801a0801549003ee08022080064100de3c801e08079b7001da0801e03f0240062ccd7600012080021d130dfc81aa05211800940801837054e4081c408055b70164c8812c0807f190054a081c008003b90faf2080b008024bb00070080d208006cd0e3624802e080011530c300800808302b10000d08024,
  0x22e720002404e6480038302de8007209c12400d0065b14002a0800445010470801a080095f0d9cc480122e068801a808002f900592882e20800061030e94801208003cb04ba808098034d5003a602121c0152081763b0000e08010080d1410006c0806e081292f000284810602c448002008001d31a42688010080017b08001cd024079001e0800097018b04800c1058c400200808b9101208c800c03472c0022080244d03a0f8803807e9b8002408e7da9000050812c4462180072080b56700af9c80280809af300027c80381f4d34012a08003e501b90080063edda4019a3379c0001008101ab003de0801e08006df0594fc80680807dbf00286c82260810d89001e18844c392e90008a24f0ec000a08032b30524288030080001f0d5a9880681440f8004c01e3c000320800ab542e53c801e95a56000701c3ec000080d4710003008044fb0135d08016,
  0x8009a90633fc8006080034703d9e080183d9d10000607d8ec00260802afb0079d8801e0a577c006c0f556400160801319019a8880d205ab1c02d251e03001983b23a003ca080059f0215048006061980000208002770078dc801c95f8ec002c0802e010030a4801c021da4004e63fcd800320dafcc005208004eb0388b080de08001bb549c84803808005ab00476c80280b979c006e0818a87000158801601ed5c000c080218501152c800848ea2c003017727400540255d400780800f2500397480340800061080046904659d00a41a6d7c00040d4a3c02360a33e8057097d0d8000a080663b0004ec8054080094f01c134804a032a8800425d57ec0030414d04003408008530f075c80ba0800cb508b128800c08023bf0006c0800c07d6e8008a318324000c40659c001406928c008a0285400010,
  0x80025f169c2c802a0800e570126d880440800cb5060b00802e080aed10098dc81ac080101f03e46480de0800b47002ef0824c08007e1001d9884b6087c65100002c806601bbc0001c080064925ac588002020ecc001e031a38000a08008e91182e480320914055000050800408006cd866d18801e0450540012080aa8d000798800c080007f08003350a03b1000e080371b00386c800a08000610800565028da1000203d96400160803023045c3080c8081567f000620800a080023b11ba1c809e031e70002a080010f080024b00e285005802862c000c080248500062480421d8590000201ba6c0052080002b08000490f5329005a0800119339e64804e080377505cf588116081548d001d4484aa7584e803be01e99c00140ff44c003a37ea2000666156fc00268379880028080748005c3dbbc0002a086884001c08002870749dc8008093d94d00001c8006080930b0007e8808808001af0614b8800c080161b0016508042,
  0x1f6bc00026080077901f44480e81183d400260801f4b187e5880f0089dc31000098804c5cfca0001e60653400447d37d400060817e450000d08016a991c4001808011a10106d4805428df94006e08027370029f0802408035b7001138802808018f501a6b8801a04d6840036080021d00aec8806c080015d1fbce080f608065ff001dcc81b40387e4001a034a080030045958002a08029d5006c5c81380819e2f000de482100808015002f6c82b00b44d4001e080033d00a21880060804627002f4c8006081d60b001c2080620b9674005a5d9f98005a0800841006314802e0800c310f208880802b4498003a119cac006299bfe0004019db2000122443d40026958090011808080ff00144081b008026b30010e0806c080a8370078a8801a5e1114001811147c000a083ba43000450803265c02c0010444edc0014354fdc0004,
  0x800aed0e0af8803a0800a6f04b8ac802a745440000c08247310000d880241ef5a0002c08066f50141c880600800e5d005a28801c0800b0300513080665a99fc00780805171017d54805a080008b08004c702ac61001208009adaacd54801a79df780022080d40f000b64803865e93400180c8edb30000048082080564d009660804208007517defbc80680dab1c007e08000b5080043f01ccd100a8088f2fd00004080d2be5cec06f60801bd1000fd0806008003a1778d50803a6e45f4001e080a1ed00114080029f7d74000a0800151058db880267442740022051ee800420805e1b000594802a080675b004ec080180805c5100b61080066f73a400080787540054080030100db64808e0825c67000330800802e96000e40352280082080078ba78e2480c0082459b00036c80149e770c007e1471300010080665b01e3f081640800239128608838208027b301355481740800185079c5c80a80804bdd02454c8066,
  0x869eb700011c806c08011fb00dda480a208003a101cd48800a93c804005c08003fd5dcc4c800a08003fb0358c880c603c42c00620b67880040080078b0024a884d4310dd005ee0803b23000d8c802408182c50003b480121daac8001a1fdcb4003611fa980006080a80b002d94803605ce300006c000dc002408003ad13909c8004080062b018dec80180b823c0062066d00001c0800b5100ee38802c0800b3f2035308042262aec002a082280700093880160800821003ccc803814275c00425172b8008a080160f010124802a212ef00076194cc400920557000048028e10001e080095900319c80662bdb78009608021fb06884c802e0806d9300b8e0800e080095f00606480ba0c8a7000100d5630001a70948c0084080031d80dbb480ac08004cd44d3cc8068048cdc00900800f590502fc87ea0800071090708801a08092f300130c804e,
  0x323c5000c608000df05fb1c8010d9a46c00500801ba703a9048010080064d003354808a0842a8500015082a00800125034e9086ce0739cc001208b6e7f00005080129da894002e2a11d00050074f30000a0f933c001408066b9000a5480180cf014003c08015cd00401c803693dba0003a024b94006c0801945004cd4801e42af080014044f500040028ef000309eb0b00036080025108f6f480386188d4002808000ef0800259010cd500800b7f04002a02adf0000c0e1428003408063eb001470813208ba39b00003c816204df880150d14b8801a408004d5025bc083681da2300006082bae90003c48024985574010801cfb4004608066d101230080020445fc00403952440038174ecc0036a5ac60000408006b9011838804221dfd4007e03cca8005c898c60001c6c1c680002,
  0x8043930017888006069edc001a4655c8009a164ae4015ea2639801ea09e298d00000c837aab6fb00280407370004a080ae9b00014c801607ac10002abf406c000203a0280010080004f5731688020037fa8000c080147101e4008036025fac0090080093508a3dc80a008012bf0068dc80140809c9700020c8028044ff4001a080431f004e8880040800e7d039d8080240800a4981c9d8804a0810f4004e02cb2800220800fd101b54c80cc2704bc026c08008c3004d5485a608002e708004bd0133b900601d66680034080067900ac20800c0800a6f003d38807e2092d4003c080327500b61c800e0848259000268803c08000a732fbc0807e030034000a0ae510004a03b66c004008011d1001b9c80660800ce300e3d080a2a9692c00060808bd9001980801e075ccc001a08028030008f0801202b7740042081052f0001a8800401d2200008,
  0x45bf4002002bfc400880484a4009616c7400020292a8000280800c311353f0801e38cc34001e080332b000468802a028ee4001a08036bb04d3f0803a0801aff0013a4802418ff0c018e0801a1702c18880e808005cb073d588042c6b1b4008408000e9011874801a1d4c58009a01d88c01282071c4006a0c5550004e0801e2b00251480060cbdd8001a332e3c00060830b3b00093880760802af10a461c808605fe90001208004432ae9148034081d131000abc80b00b91ac00cc08040610060dc844a08000b30398788028591438000c080cd150018f080426abeac0020080089f005e9c828208046330008088100080079d093858808609138f300002c802a0803325006e18801018f948000c37c4d00032080e2f3000c64801c0801733143cdc801e0802e03021a9880140999d00004080069d2425388044080103d0413e080120800a973a8824803a,
  0x80125f02575c80180806b23004b94808e08236150004c8801a08001670cc04c801e08005fb01b4b881e408bae2f000090816408001c101b6e880520880cad000054802a0806f6100f570800e080052f0444c4801e0802b6f0014f88016080010d080013d01854d000207680800940868f770001e0808c0818f801240800b5730d380832a0973a400981fff6c002e0835e0004475030800181a96480010081d4af000f1880505b346800b804de98001208018f5006edc805486463c00ce080020b0136f0804631e534000208000650800125048f41004808e895b000010800a781a1c000e081bc73000100805a88b164010601be4000c260057402ac2947ac002408003c701c15480b2080101f0078188020105848006a08004550094d4804808000ef01487480061042c8001a3d5584005e080279b000b2880e6080544100037c83340802d890014ac8020082ca250002448028875c1c000c,
  0x16cacc0006080413f02f8e880102ad908003048d278005a3ca59c00600832d4f0000fc80020852e0b0001908034048c180002080a49300055c80280801ef7003054800830a70c00a218a84000ea08050030012dc80721b665801661cf50c0032080062b04260880ae0807fb500f31480040800ce551ec34801e0335580090097ee07000018806c89f940002a080005305a864804811add4006e08003d7075200849613b1d4000e08020470009e880a2081ed8100011c82440800329536784800e08011ab003190800408006110464288050080035b0106e880246ed0e00034429ca800123c4f8c00361dc718001a08b0aa700001c8028702d740006029d4800600800d4f02d258800cc41880006c08004430045d8810e0800a6100fe4c803c2576640044081181f000c7c801808009499e5a9c802e08011d702d300823a312aec030257c958005a,
  0x80a699000a4880420801ca500221c80a0080012500fe3480720877f6b00006080260809e4003c083479f00067c805e0812ddf002ca0809e08002330800277031edd01ec02e90c031008008bd37b534828408061550059d480280801181001df4801a080df3d000ca080520a7094001e52f080008add9dcc004a14e8b8004e08006cd0054ec810c07ad2400020801dc501fd6080363ac5bc007e0800409237508803408009ad00327080080247c0002218627c00920729e8003408062a5009f30802ad8f45c003c08001cf080028100d915000e0a49fdd00000880184fa608001c02fb20006e0800a850037dc80720dc360001c300c48008008294d90007a8800a0806d6100021c801e1abd28008008008f5859178818c06ea40006c0830b6300065881841fffe001e2080341300511c803a3c29b80026084049b0001dc804c08072e30003e480120800f590f4aa0844c0805827002578805a,
  0x80011b00d218801a34457c000460aee4006026f19c008a080010d0218288072054aa4030273759002680804d2900774080b40800da3115f68800608002698999c4801a080d7a7000848801808477800dc0488d0003208147a1000a54809a080918500f918803e685f4c001e08238e5000320809008000ad0496c0801869047000840a5488004608051c101e564801e01fa4000120802e19016d7c80504d415400660801db7022150804e080353305d6ac804008c9a670000248084042a74001e0801945005f10800808002d708003fd010841003401d89800122c1b1c00b405658c005c081bcf500009482ca081b97f000100843cac0cc8001e1042ec00200801d75009a94801008074b9001a7c803e0800241ae8830803c3c6688000a08147b300072c8002080006b08001070cd221001c080291108d768809c183a50000c08009070331088096080059f00d58480f0235f140002,
  0x803833000c74802808006b9036b7c811c0800f530f969481e608013ed002a1081c8083d86d000160802e4f7ff4002a080006508001fd0987f1001e0961689000024802acdffe000440800095080015101cce90066081fc99000554801808003710048f480729a0018001002d4f8002a0800595066954c00c087ae6f000114805c01fb1400f608009c7d1df088040080184300e958803602334c0020a7f4f4001c11c0dc000c0803991076674802c088de1d0000c4815c0773ec00d879443406820801885005d18804208008a501f7ac802abd13b0002a0a3044007e08004630196e080260803cc700bf0c800608006c500fb08803a080115f2178248008080279508140c800c03cf740010080266900ebd4801aa301980004337d70002008002230430308028081c0c90003c08020080065b055900820a0800293015074800408024df05d5f4804204482000900800e6b097440801450dff8007c0800737054660800c,
  0x800293899578806a080051b00357c801a03ec500046092faeb00000c801208344c50000608026080061f1de82c803a1749600006081012f00027c80780802b3300a65c801208004697110008120a503c0044608002690800287009d9d0004080061104ef3c802a20bdb8002c0822db300098080120809e0b00b35c802e080001119440080180879b07000030802a08006bb00fc24801e5c67c00054080326301af5880aa0800eb71c7c5c80c40877135000054801a08b53800cc744a10018008157c1001a50802e080139f005b7480b408045130093fc813a08c9fe90000888018080569b0099b8800a084e8b90000cc8030080090504a484805a0aa0a00134022e8800541184f0006c08006d304265880043033f000120900f0100005480064dd0c0018208027c50061ac80ba08010c9002a588166080a529003bdc819e086d8bf0000c0804e199d94008a1a3130002a08210eb00164480442dc644002a0802195001360804e,
  0x369d0022e082c8c700026c801607b9d8002002a7a800b218635400ba02ddb00038080011512a8a080221901c4002008001cd030a0c801c6d746c003c2d687c002a1dfad800440801d990034908046080007f0f54fc802481015c00600801d41098a6c800e0e9c60001c08007130186d880320dd6ec01420800287007ec08108100004316623083180819067001680800c083ea3700064880240242a00024259218005608810130000648052080696b000288806c0801445003b1080664e1fa4003018702c005017b11400f4080019108001a5026245010e08091f9001020812207898c002e08003a901b6c0802c0a713800181011280006083d5a100004c807e080686300ae10802208076b500141c801a0800bcb498fb880d20782bc00840813df900109c81740800b8900ecec807e023cf8006608575c500013482b0080823300aadc80c871429c002a,
  0x800a6f140118802a0800355028a34800602aa980024609930006e083dcaf0000f4825c08083d50020f482840807bd3000704803a7213200018652590005a08ee24003204b87800be08023ad0010d4805635af700022080336b00a9bc80720800d13182a78802c29d7f0000a049a7c001e0d812000200aa42001121d1e1c016a773d280004186a200006080136720ca2480080be784001021b0f40056080d9790002a881ec8075e00472080025f0fbe8c810e08001c9063420804a08510bf000224804e454790001608001c1d606bc80060cdde8002a04cddc00080800409013b148094080036d47c0c4803808012b5071a94805806e0940042080079f003528800e6e3aa400485513b40274c1b87c00260807c1b001ce8800a20d3fc00140811f63000104801e081c451000230837855d74000ae085b9d5000034805a,
  0x80029501416880be5c1da4007835c6f4003c6ac50c001e3b1bb8002c01dcf0001c20c028005008005150ea7e880100c31f8014008056ad005068802808192370000a881da0800d550064d4817c94214c02040803cf702c22483221000017c011108170080031d0ff110800a0800869bd5f6480480908c4300003c800e0801f9d0008f080060a6edc0018080040f00ecfc802e01ee8800660801b9d00f714808c832d14003408001512ec11c807208002f900b058807809d1d7b00001880b0171dd80058080085d10be28802a082151700009c800666b778003e0801b3b000df481320800cbb26c6a8847408003d127aea080061d5c4c01f29ef1500012081bce300053c80580803e09000e1c802008010f101bf9480180843dc900036480220816e410017b880360802b3f00d89c8042080e189006d98809010f698001409c1a770000108096153bec000a08011051647f08048720c600024,
  0x8003010c060c8206080002b0800089285bc1007c108f480078052d5800420800e091bccb4819201e870022483f4b800f4080abd300060082d608517c001e0801b59014bc8801a03801400180fd8c4001e6ec30800065b012c001c08002bd14ba3480b60802f75000998803c0800425a966708088080082101e3c0805c478a68003c064970006c0800281006158800a1f21ec0158080009d080011b24140d400608001bb0087288034080036d005700800608001b1028914801a160b40002e0802cef001be4803c04e444032078d73c03240804bbb00031c834208a441f000020800403b6b8004e1500cc000876c0cc0016080049d045600802a0804cf1021eac8024080ff7f0002f480060790c80042da91fc004a0800dc7003f4080401563c0003c08031d506e448801a08001b734c38480460801e71045288801280ed040042082761d000120802c11d4e80030,
  0x800089080056503085901d03d67a80040080d8d7007de88350096282f0000288214080a0f100018081a00800b8d061ac080b808012790044d080122d20940018080f31900138c80380ddeb4000a532b18001e0800d1f00396c8072080017b08001b1018be9004a05d254006a08007370040508056c2234c001c0803fcd000dec801e954e10002c1d0ff8001211df64005e08346d50002b880740228d0004e05958400600800a8b6b87cc8054080092b00a86480640aae5c0270021024032632ad7800340800ac101b3f0800e0800373004a14803a021540000c0947cbb00001880180804cf30003a880980592b8007808030550006b8800c1090c000120a7a1c00c008099bf0003748016080da9f000390800e080061101b2b4802a0800337d56880800a7d184c007a0801ead00261880b2086732d00021c80081b295400520800745006ae0800e0812785000a0480aea4edc8008e,
  0xb1324008009e8f4001c080201d108d14801e0824f5f0000c08002047edc002808232510003fc803677658000800800293019180802a08031a9003b8c807e08642e5000050801801ed000030417e60002a080c277001a44806c08018fd00acb4800c04894c002408ccbc00040801f4b00aeb4800e0802479000ad0800a045da40078085e9df000054801a0bf36800240812ea7002b7080ca82c944003208028bb006898806a158e1403b60801b550026a881900800a1f003708819a25090c002208c0e23000060812002616000080817ce70011b080606eacb0014e0800af1193dc4801e08004c7a30cf880240800a3d62a0308050034390002e08097b7000294805c041764009408caf6100003c8032065270000c72ac28000a083b4af0000548026082e0930002a8800408002b3013710801a4c1f44005808148c30001bc80de0800443101fd0803e02567c0016,
  0x805c7d000d0c80fa44b1a00174080cd3d0049f880561939dc000409e5a400140802cb700102480100802d1d043d7c805c08005cb1f609481740801c7306769484ec37b3dc00242d4f1c002a127ca801260804d810044cc801c080605f002e44802658df68001c0850b6f000060801808001012a7530804e07af1c001e02965800020801ae30c872c8076035fe800022a176c002e08002ab70ad18805c0804f6d0027108004080083f01a898800e0880ae900013480280827275000a5c80989f1b2c000a08053e900142880ae08018b31f1f7c80a8080130702d1bc804408013bb03749c801c080006708000b32beded000208021970b23188040bb7868001a080020b0731cc803408047ed0045e4803c080ff4d000eac804e08102df003b88800208001b70109e480460807bc7006d98808084d8e800fa08033eb006414815609e5f803a80802807008c8880148b021000be0850f3b000084817408011050034bc80fc,
  0xcc67bc003c0800af386b9ec802655a4e000220f6e7c000c13d6dc00bc0800d810016b48006080063d01ccc0800c080004f42c1d88004080022d0125a0800e019e9401f80803991024d048024122fe4000c08000ef08001150699ed000a04fce000124e693c002486204400f60b01a8000c0860e8f0000308006080700f00090c80661b6b8800081c5898002e05e29c003005952c004808005db00278480064e32700018100000ba6614080ae08023e30034a480982eed840028080003d076854801819fd4c000e037d08004c08006f1004680809c2bc938033e0241e401a808003592e911c8036080166f002bb0803e0800df300df8480165fbcc80012080a715004074800231d0c0001c066378002c0800c5b00419080c4080059900ee988090081021700169880ae13779c003c0929b9f00000c805c044764000c046dbc00a8,
  0x3fa9800020f4ef4006a035d6002f0363d00001e08b20400640801d69000b04800c2ad7c4004208047e10080a08084134c2800080f47080036074974003c04c76c001c0800a757b3aa48018165aa4007ed76400001e080001d0e1474801808006fd0032ac800e0800cf72fdda884d201d8a4003e08003f50088d8816c39e88000502b9fa000b40802bcd002438801e026b640004081c3850001448056083e059000148801608004cd26201480180803055093384800810e93400100838ac10000e4800c0537b400140bf3ec000a08000bf080013701f33900e608020ed0051f4803601c030002e08368cf0001a4800208032f30661f080b409458170000388012162b3c005407072c000697135000460804a570027248122019f0000400800a81005e8080560805a0d00330480120836e5f0000b0818c08000c7027148850a213e6c0010,
  0x8000610b288c8012085248f00005080542b7768000609c15090000148012080015d00be18803c081c50d000d6080a20803d9700f67c80b808005030086dc8060080463d03825c800c0800a13005a6c80620e29f00072080128f00bb8480060802f0b000820800a080013778f03c80200c53e47000004805a08005810050a8802a0805e4500cd54805808519fd00005480b40800a4902ac5484c2080ae490008e881081843f8006c0800e8f008940803208000b308000bf0ce3150060080ea7d00010c800c08002ab005974804ec65ed8000c08359630000508012088c3c000602ae2000100800935009d80803601f2cc0030216a44000c08016e50031d481a408006a108439c817c0802a2f0012dc801008c58c000808019331c9e4480700211ec00200804c6700455c802a080044f2af748806408013430198f0819a08011ef0254ec81f8080ab9d0009d483120800469009de8802208205c300009c80b6080016101f5b8805e080169701b56480360800d81003a50800c,
  0x800e090ebecc80020946e8004e094524300001c80a6095940003c08000f1011a1881380823513000078808c08011632edec0800c0805d1700062880240801c4b00aa20800c080183701c8b880720e25d40060080013702191c803c080e37500411480220800da30fce88803008014e7003eb880840801b05008a008068080080f038bf08078080009538a5c080b8238dd0034e08001f303c684801a08000ad0218008018094cd79000010800609339f300002c800670d16800be08004a901a52c810808013af0cf3e48038bf26c4001e08001a5080062b00b68100480800223021010804201d69c00400800e170188648002b25ec8009608002d719c84c8004080819d000e94800c0800551cae75c800cdb9e7c00c808009ef16ef1c803c8fc894005808002ef0f704480a40870429000184811e080006588d44880a40816375000100863a0809a75000174806608018850ea9c080140803341003818803602afec0040080065309636c801e080da0f000150800e,
  0x2445dc0030029b64009cc959a40040080010f0d60448074080690d003b5c80467a584800260801159000ebc8042029848000c08016191eaaf0805a8dd9340036141530004c0800b2d083b08802c08006fb6fba408006033d4c003606c148010ec4627c0060080684b00247c80dc08372250004ec801e085b3f900007880901518a80006080006508007cf036ccd011c9deddc036008023b104de94805208009f71e8f70803c0802287008d188014082d551000050813001b8d0003611b65c0018080c145001584803c0395c4005a082652b000108807832f6e8004208003770083ac801408005a7046c3c802e816f90006245a37c003008003f5652354804806db94008a233908004e08694630001b485c2b111b8010e08001a306d88480120b9208003e087488100005c8016180ae000d207e17400180800a630147cc801e06c4500072,
  0x90d64800580801fe1037008816281762c001e1657980030198f48003208010250f4cf4800cc7885c017802daec001a08108b30003b8801002a828000801d788002a09f807f000014808208003ad00906080500800277232580808402a33800d008030ef001d88809808065ff00e8b881420800f2501329c801e08008a500979880300811a790004f880b605a61400360807d3b0001d082da080dde9002064825a0801169004ad8809601ef1400280800a6708325c8018080008908000ad169315003088058400122cc478003c050be0006c7047a8001a13dbe400100bd45c000813b16c007e05d9c8001eddfaac007c0800f9507a3f4809c8ac39c006e0800d1f371660806c0c7d48002a16fd5400b8080006105c16c805a08006c500243085a0100007f0e6e50800c07e1f8009608003e5436c8c80c008d39b7000024802a0800acf05e398801a,
  0x80038f01101c802611677000280729600020027a600022080020b02229c80260800d3f028e70802808001eb208680801e0974fb900002480020800359009a40807c0801ab90844f88038020758001e0826add000274809a03f2e800020804813000bcc80780f3cdc000c0d534400c40801df5001b84803c0800e4b01221c802a5210e801ce080135d01ab5c801266d39800a40801c73001300815c080082300305882bc08339a900015081f4748c7802e62a351c0042080050300f078800e0805b3d0051ac80180802b7b05914c803c5cd1c4002208004a3009b10800c0800c2f0a74a8802408197690002d080320907a01000014801621ace0009808003050ab9b0801008000e5080024b091f510066080af33000e34812208aa0e30000408024050a6800282a1b48006008017ff2654b8807242ab3c00e608082490062d883c0d8d7c800fc080202d00424080521df52c00060878fa7000090805c,
  0xb55c000a20802635008a9c81a4081f82500042c808c5f13a40064148d34004208002bd05bb30804a01ac74002406025c0030080220904d0848084080059f00dcdc80360935bbd000020802208002590134dc851844db84006a08007b50095e880cc09b040000808047dd000af08064080002f1272a8804a080903100029c8030081019f000304804608000a3080010f070ba900081f32b800ae080a09d001a8480220801345043848803e02989c00960800059289ab080040800d3d01d05880127ff704000c020d6c001e10000174e30f080360836c91000684804802a5940002081757300281080a60af13400985ca47c00b408036e901edfc83900818bef00016484a80aeaa4000e0804a57015b60803c080d20d0002188018080224f0d8cb88034769830002408001c900c288807808000e3c7bf78803c080df2b0001e0800e08040f700470c801c5d0834002a0c1698003c63c2400042,
  0x8ad9e7000018800c08000253b1fc08006082b17100012c805a0801b83016080808a1659e40066081bb9f000d20804a0813fcd0002ec801eb14a50010038c250000e09052c004e35ec18007eaf592c00280801ec5014c4c807e18c510003c08979f30000188012d6b93c002a9bfd600018080003b08000bf0ec4910084080079f042108802015c4d80034382500008a0804b59005034803e3995300088052620002c24ac18001c02bb90009636a734003205594001c808003cb066fb082500800167080025f0748b1008a080392f003b6484da08031b1003048805c08004a9d229b08042080063d023914802a08022b700750880040292b000060800ec301bf6c80200815e4700047c800c04fd2400580811e3d00090c80480bf88c002601e4c000063dc8c4000a080473900ace0801e726444004208201bf0017a0806e1c375400060800f17003db8819c,
  0x45161c00062ec978001608008bf046d34802005b36c002e1e8a90004a080075700234480a60801cb500201080200801997014ff080b4533f680028125d18005c08006a3011140801c08002ab005a7880180815f430008b8803c080016703d020802c8e97f800d208075a101261484b40801ead0007d4806e0937a1f00002080b20801543044d5480900e954400381e32b4002209cacd500001880ec05c8f0008a08009d932ea3c808444a41c0016cde4f8003e080080f001dd480100800139014c9480660841a0b0004e08048080316d0213f080060800f07029b44801808009710179ac800e01f2f8009a0802cdb0015fc804803decc00620801655000a70801602e8b4002630d23800420398e401da164e4002a0080009d0800161034101032408692e3000058804c3b36a00006041dfc000c080417b01e75c803c0803605035454802608003f5005c0880180af5880058,
  0x132e7c007e08000e3170ee0801e2ec0ec004a08005f3069a7081142416a8034e3fb6b4003016ff9c001618000057e7bc0c02c0217a8000a0803d2d0081848018080b56f00426c80600535a40032409000019876cf90000a9a93d4005608f8f0004808017b9000c8080ac0804c01000798802a036e1c00300869bb1000024800235ef70004208000f1212924800c0804799003284803a01cb60000ccf9768007e4091dc000633fb4000960803cbf007524801e4101a8007e0fdee4000c12d32c00bc0800329007c9c809a836a7803d8080614b023238800e02a7cc003a063948001208001d301f674800208044d70016d080720800b23016214801cc4e9fc00e60b14a80138077008008802bcc80054083728b0004208060144420018007dca0000e1b3b8c005408035410014bc803c,
  0x800a85006da080400485a000441e0938013877dcc8003c08052c3002a1081ce0373cc002414c314012a08105cd0011888326080296f007cfc81da3b07f800100a3d580006046cbc001808028df0498fc803c45b7540018080067f0cad7c801e6305b8007e258c84001208003f5173b3881d64f32f40034335d54004208000610684c080083d0f70002208000c5050b448060080095f009c3c80020a98080004082d8450008a080ae080157f2e7bd48020080678100d994805866225c003e08033cb001ce8802801a0b80002080663b012d6c8276080017507c1d8822e2c313402260801ddb0e50b0804e08188090019d480480801fbb100a7c802ad82850001e0811f510003e4801a083b03f00038080540854c3d000038803c279d600102131dac000a080074f009b28806608004eb10b93c806608003350bd3f080c805b4e0001c08224830001088006,
  0x57e94001e08000611320008068080122b0ee87080c40801675001698802408000c7080014b02d2a100920916753000014804006b034005a0808ce300037880060800c77003f0c80080800b3f0411bc80040809d610030e4800208038a70059e0808808078a100a5f0823c0f48b800820803d970006e48006d8e83800200804555003a48802208001c901995c801e080037300b268807e08009d946107c82c40800a6f013854810e073ff8002016b1880030086a5c100017880d80e4bf8009c05546000de080026501432c801c080019900945c807a10a18800b2091408500003c800e1e17f800400804f6d000b88801a335c240060080083304766c802a080006d085690801ca32078040e029ebc007e0f876000780800fb30b14b0803c9c6bb800bc02a500001202812c0034082374300042c801a08001c1008140801e08001af0099f48082918300002008002ab0071c0800c5b4ff80024,
  0x7354bc000e08611a1000220815c04328800b2100003d1dd90c801a08a19000100804b65006270803c08052eb0018d8807808017330017e881e80801b6b000bf881c808b411b000058813615879c006e08038d5019420801c6b170800060800cb9005f04805a085a28000c154050008008003d1004ed081a8080098502130080b610ae6c015c02545c00b4700514003464886400361d4960001408002a50106788054197290002a01eefc00102257a4001e08001b113cc20803269d5d4057602843000046125b800420805297002f4c805408086210004a4805622ae30000425ed98006c22af10005a0365c4001808062a5020ed48012080337f024ac880122b5cb4001e3e24e80002080c8d50068e48058077ed400142126cc001608009f5283aa0804e026ebc00140800e592dbb6c8028080035f00e5ec80a8,
  0x84774100030480161a43d800064b51540026080d7bd000310804c03b11800ae080302300ef94802a11bdb800f204873404380b9459b000004824a0e2020009c1572a800260803c29001864803a08000a7080055d019849003201f9b40058023b44002a080000b401640803c0800cc70052f8801e080283f0008ac804aa4d9f80004080045d02c8b0802008008db04cdb0801e215a34008a080c659000220804803c5f0006601db24007e28d078004808f0a67000028801c08009a92d75c08054080026900bb9880240802a1305d21080240800295019b7880922e372c00fa127d700192080017548be14847c083681b00008c814208047c30003f080067e0f84000602b4e800087de708002408269d1000620800408013910a8918801a08019510018948018d8cfa400062b2e08004808017ff000fc880960800463080059500adfd001c0af4ac002a080669b0229208012,
  0x8b18b400be08002d703fa80808ac91e9c005c04d50400be151ed800600800347005e38801e0f9e34003c2039c4000c08097f7000bdc809608007516d3680800639bba4001408057050097c481601fd04c03560800b3f0099a08006080e615000dfc805e122c28004208254690008ac80e626766800160801105001d9480385fd1ac00160800191080021d010e010050100000bb910e080fc0802f41004be8803c08018371363908070084dd11000090801408045ad001e8880060da78c001c1d7dbc00180800b930974c4800c08005d5023d5480120434e8002a02a39c00ae080186705f538822a02f17c01422fb77000560800b8941c2c483ba08002f94f1110816c080114500208880680800bc30b5348804c060690000c163668001808097150009188006080033b071afc804a0d9ca8001c3c52b00008019fa00030033d4000180800e4b5225f0801e,
  0x80a4690085f8809e08225fd00056c8592410448019271a1ec00360807aa5003dc8804e0800bcf00354c806c0499bc00e008058b500ab348004080249b000d44800e55ddb0006c081564d0000c880483c30c8003a04a1b4004408022b70015dc80960800e870358a080962cb144000a0800061080080f038b2100200e5ba00018080be09002b10808208001a32e82948086056da000281df730003c0807aed0003a882a8178588072a043344000c51fda4000e2923c00046080045505655c801a08001cf00a60080100805a130018608002cd2cd4000a080088303ade8805c08014cb0022f0801e080219500a3cc808808000df059484806208001a5469f00800c082270b00011880120857a6900002c804008044fb005c64800c3929c4003008194c300257480244e61bc003c080878f0093fc801e08002510b9c708048080061707d640800e0804283007c3480c4080fa43000bf48080100001f4ae7ec8150,
  0xc772940030020c24002208002b3009d3880120351840002050ec00058072930001402b748005a03aacc0028080031d0368c4807e09e873b00001881bc28863001e208009ef02155480940ba87c008c10dd4c000c0602b400043f15540002a953f80036b5d1bc000602dd70001601a79c00121617000008080201b0190308036785d2c000a453e70005a0802da1000aa4801a0807ea7000aa8814433a10002c208038a7000414802a0800175080042500a5790366138864006e08003d1006b80800c4b5ea8001c080016f0ad25080860802f7d0023d480100fd0d4006821031c000a080215b0f93608014080050b005a68801c5ae640000c02ddc8005a0509ac002c943fc4007223463800420804e7900101c80480800443006284803a0800013080017b104c71002c0804f49039db8801233c5d4005e,
  0xffe7400b4206fd400b808000e5015e1c817a080010101eed0803c080224b0094388198080003b07b04880e408002ab019d408050053da0012408001190800137085549023c1281a001500804aef0023c0800a5ef29c002c080024b080075100755d007e1f73f8002e083879500026480261a4310001006ec70001a09076c001c0800371004dc48044080700f000b54800408021d7014ff4802605094800ee08166af00029480c208068d10057388334080160913e9008158080227f005bf0816008000350455108030080074500291080d808406390004808032273b2c01621ea388002e0801c73001e84801202efc800984d687800361c4edc0018080b2c3006b0c80f67a3720001808ed5a7000070802a080da5900016c801206caa8001003aa88002408002ef020bb080800800d8b0078108010045b700006d3ce840024553b9c02760800dc9014cd0808a080cfb50083348248,
  0x851317000078806608607fd00011480149d62bc00f002bd8c000c13a054002e02cd30004e08027c100a50c820408005090075b480800801f0f0037e481ec083f76100007c840c08000ad080085101cc8d006e08037030004608030039b0000162adadc00540802c930021cc804208002775737f8804e80f96400566069a000369058b40048089404001208020fb0007c080220800655012c24801a08002b300ec788070080004308003a90730c9002c178b50003608010f12bc444803407551c001817922c0090081819d0000e480480821bb300012c8036080044f00ccf0803c080191b0029588056080442900a21c80d00803497001014804208022b7127f68817609211402c801e12c002c086c1b70001c48030294ebc006a2360a000180800a210d92f0805c084fd59000308808257503400120d1a3000080802527003700808a08004430985fc80423bf0780012081be3500079c80e4,
  0x69707400920378080004765f00001e154c8c0056878f38000c081dc89000a00800a0468fc0012080022d0158e88020080144d0020f880120806c830084f4800408001e71b5e74801e7bfea0004e02054400a808074a700138c80020800bc3018470803001b610000a5ecb24001a050018002e0800a3d0148d4802a08065530004f8800c08000f10ff9c080380805c4d001c70800a080bfa100021c801808025130026dc801a080092f33bd288034080020915f030803008006f10022b08086055cfc04780a8924012867d5fc002eb8d8c8001e0b816400cc08031b103ec94802408003b903d464801810a64c00260803901017f308010375090001e0800035080004327b8a5004a08000ef0800125016d61002e0822c4300006c805c080187d0014b48052080606b006ca8806c0a8cf00090080988700297081040bffa8001008006fd528348800845a1a8006650d9bc000a,
  0x1f0ec003c08004cd012024817408001072f8c44832c0804bf100113c80101eb7cc0002080138b006b3080180f1e40001c08003b309cc1880e40800c31001a408242080577d000934800c08006df0c029c801669f7980026080023900f9c480580800ad900480c80860801433037db0806002ea30000c03e0080012080158300abdc8042081b6af000a108028082891900042080b4080753d00db7880f80fb2d800e408388cf00050081060801693027774801a089d6bd000040813205e4b4030a080036d004878810208044230390e480081dc44c009c17d0d4000608003fb0127f08052080bbf7000f848078080538300042c804e02b5c000cc0a1988000e0800565265364804608002f520e9808006080229f00f1bc8068047f140042080095900296080300fb240005226eac400da3938d8011a0803b23000ca48028033aec08840800b890033bc803c71664400100c6c3c000c,
  0x4bf44001c080004708004eb062e8d006c081bc730008ac80082bbc5c00be084953b0000c0802c053698001008001cf01ccf8804208015cd04f0d48006080022d011508800c0800cb92801a0801e04c764004e08011c300e718803208012cd00d7b48094052374005608000bf03cc108010080006d08001b7033091005408002d70c9d0880060877c2d00012c802063f88c0102106cd805d40801307258630801208000ef2ddd04801e081315700195080300824d0001e0807039002afc801a08792b900002080100805f35020d00804a08004fd360e44811408008e1001e14801c0afb0c000c08000d308001bb04a2a5000c080548f014b74803e08000e332b1e0804208008ad1c6754803a08181250000a8809c08015bb13dc70811c080049300f83880b4975ad0004608709f30000e480d808732a70000848014b2d9fc004022956c0006a83960003c0822ed70008b8807424ff40000408026c3007d58800e5ad504000a081d33b0013f8801e,
  0x71e110003808013ff00d4c0801e0801cb702a434807808006412a8da4805e158e3800020b8a9c001e08000713880d8801215ba14004c080055103e8bc8030131f940008ac8154005a01dc6802163ce37405f80800fb30217a480120800e8f0039a880025cd3f40010080005916bc9c807e02d288003808001df008458802808004ff3ef32880621d3174001008166690019448014080017b00cf34807e0800bcf0021708084082cc0b0006e8802e2674a4009c094d4bd00000c801a01aa400016080015d00abb480140803437001294802e0800503007dd0805401a1480008080002f080004915dcb9002808004b1004d5880e609b23e700001480160801795030c30800c0bb7e800800802c93001fd885fa081531d002474818c39cacc00220802849025ae8802a1de1040014417fac003a081a2810010c880260204a400a2080ca9d0079788030d01e4800343000600002,
  0x8006bb0087e4822407b614002445f944005a1a25b800220805a7f0009cc80624a8580003c080035917ff9880040800083054c0080d811f49003c26423bc000c08087f70006ec80420805bd500b590801e082279900058c803a082714f0001808078674cd0000285369400960231e0007804b0500078048f800076595734001a9049a0002823f9d000724491e40024080872f0002dc803204a68000104b6ea00014080026b043eb8800c0806d3f0002e0803c087a627000038806003686800400802c3500a248806c08a570002c0802dc5003578825c080017b37128081ce30b394000e1d0248005e080adf500036c81c408d2d0900001480401f0c2c0126082b2250000a8802c133ca0000c4a0068003a083127900006c807a6126e0000615278c0028044a0c01da0800f252c4ab0807408993fd000028801c,
  0x8123dd00066c801a0800a2100c650805805dae0001e4382c400603a03ec00180214d401563be848009e040ce400820e086800c608000c504fefc800e080009708001a52791a1002893057001ac0804f6701ff4880465fe6d405c60800b291fa4a08036081045d000fd480220bdff00018072c0000480f0ed0001a08002d76d188480121000125014428805208000b513b4ec804a080091d032560804e080d6e1003634806408011ef15d44c802a08019a301cc088012080116f004224808a1adc90001808188b90000c0803001c560001a083207100098c8010080495500d22480c6081e41b000180802603fe44002a0221e0000a08282610001bc801e0b36700030080006527d710801208736c00204116bc006408048310015cc806c08080bd00060c80140409c40070549174004e08008dd89da38806608005270322bc81380809805000d2c80380292b40088,
  0x809037005b6481de08002930158888018080518f00d2488018080121f1532e8803609f654003e080061f22d50080a0081f55f000240848c2673a8011408002dd00dc8080e401d658005c08014bd1114008012080373f033d1c802a13cc580004dba080001a0801763029534801c03102c000c080d94f000264802ca30c6c001e08259c90002488066043954005e0801e3d000ea0808a04da540044361064003601c9d80036c6043c004808021c700eccc816c0800329603e948014083f959000574801208002570066e8800a0803571002c1c801408036bb000fac804e080269b0065e080780800097354710800a2b23fc00620b0bd8009c027ee0053a0b8312500000481320803d75001e98804c3591f000620b8fd3100000480120c5378004828e2d800104d3ef80060080e423000198801a080470f0205e4802208c779b00006080321d2034001c089b03b0000fc8060,
  0x83b5370004ec802004763c00160805b1f02e1b880120800119147084800808082f900026c802a08012790930a08030bc8cc0000a08000350800089057ef500c8386b3400401bc75c015008009fd4b828c807a1e06f8001220e964002a0801079006610803a0802ff5005c9480860448300042080044310adec800c108a3c003008055d9014ce4808a293680007008000470dc6e080260bd3d402fa080037114faa081f2080108504f7b48136083a565000570812e0805c0b00530c800403f63c0030c6b30400120a741800260818e8f00013c80224ab548000c080b11f00648080900804b77005160800c037b18004e08068d100aeb4805406513c00bc04b26c00b41b731c0138080015b87f6148010082c573000804802c0804fcf0008cc800c2ec2f4000416beac000c075a44007808001a3b69c3480fe039ae8004217cfb4001621b2080032,
  0x8036ad019064824c02fad400340803bad0030fc804a0c2618001c08063f5017eb08050bc9950008208001750ed08480067667a0000c2242c800189fc9a80006080065b02961c8036080075700eee0801e2095140042100005908000bf0410a100320260fc005208089fb00022880780800b3f476988805c082c32f0008b0804c502e1800a80800f31006ac8808608000ef08005ad021d3d00ac7cdb74012c27114c004ea516b0003c08001cf08005d500da89003c0800a3d080c40803e348314004208ee4000160603e4005a0800e2f015420805a0820e550002dc8008080dfd500116c805a086dea1000028801e5cdf64005888592400027b1bc8000c05d0a000100800a670036c0801a0c05fc00420819a3b0007a8805408003c7013a2080300800419154d8083ca0626f400780830c9700036c805a0897a1b000018802491e30001bc0801567055c3881380479580042,
  0x802aeb005a9880cc3f937000f0218f5000360805f3b0012ec804c0800377033a5c80361b0660001e0801327027dd4802a05b470003c080037300a128801208000831aff4c803e08014b70023f8845a01d244002c08009551d3be4801c0822cff0007448002031eb000340801b7f000888801e0800061474b9480260a478000060800eb90a00c48040488b5c009e0800ae733d948839608003f100dc34804801c73c0028080004f0dd16c801808050350008c4807e0800ce5033180804eb014d4000c04886400980805921002ee480300800d215729fc800412132c00120805cdd014bb0804208335b70000e4807a080013d8a6f38801c080010d080028302016100020831bf100076c800c996cc4001c0874ce10000b4800e4e19900042cdabcc00a2080052fd7b04881d408001f3d21b80832401e1d8001c080499700270080780d59f00038045760004c1a3478015808028db0a3f5880de,
  0x8132cd00028084060805705000384802c798d4c0004080223903461480062294e8003c080003b06fcf080060801eef000744802608529ff0002388024081dfc3000590806a080017501a004805008257a500008c8064080101f001284802a080036d005b2080380579100064591b2800f6a4f06400240de60c00080800923918c74801e08058c700068880d60a659c900000c825a,
]

theorem S0 : RSFrame.seg 52999692000000 52999692998084 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400501041114410455455450104555454555455555551455551455555555554551555155551555555555514515555511555515455555555555455555555555555555555555555454555555551555555555551555555555555555455555555555555555555555555555555555555555555555555455555555555455555555455555555555555555555555555551555555555554555555555555555555555555455555555555555555555555555555555555555455555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555451555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999691991808 0x0 D0 7616 = true := by decide +kernel

theorem F : RSFrame.finOK 52999692000000 52999693000000 52999692998084 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400501041114410455455450104555454555455555551455551455555555554551555155551555555555514515555511555515455555555555455555555555555555555555555454555555551555555555551555555555555555455555555555555555555555555555555555555555555555555455555555555455555555455555555555555555555555555551555555555554555555555555555555555555455555555555555555555555555555555555555455555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555451555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999692 * 1000000 ≤ n → n < 52999693 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999692000000 52999691991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999692 <= b) (hhi : b < 52999693) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999692 52999693 RSData.cov b hb hlo hhi
