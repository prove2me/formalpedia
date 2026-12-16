-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065159
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:33:39.380391+00:00
-- url     : https://prove2.me/submissions/3e14aa35-fd96-4039-ba97-3d553321b671

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065159. Every even n in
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
  0x808369005db4801a0cc59000282e92c0002a083a6b70001a4804a0808bff00794880600802069003958800a0800463008a0c80360800b8d54793880140800e3507b0b08010080043f014730809808076330008e0802e2f430c006e39f5d800220227c4005c08065e3009dfc877a080015b226fd8807250f3bc00240800db70172c4805a08fbd3500005880160d7c1c0030082a845000264802a08002b308003470302290090677e68001856971800204670f8003c6842500018d0d98000280803509001bf0804208081c7002274804a0809b9f000808801c0801ebb071be080140800b2d005678801e086cdf700014c801c08000a707b4448048080062b68cf1c801e0801093003af8c002080b417007acc8088988884002c080029300649c800a6f7d280032083852500034c8004080a2bb00087c807208001d308d168807e085491700009c80600267cc001401de540028487fbc007208000470800161047071150c,
  0xc0751400640263ac003e08006b93ab080807805e75000240800a3d00291880d253758c00660800a930510c8803c080684b002020804c0802a9d00f0a8800c0586b0003c080024108004a3009a3900485dec28015c4029f0007a07884400348f1b04003c0259d4009608ccba1000090842c0e71c801fa2ab8b4003c0802d1f001ab4800a08a262b00001880381d7d28004008486730000d8800e0ca9940030056a0400b4080010f01895c8016080059f004d288032085fb3f000034802e08477d3000048800c08000bfc9e640800206a55c006c1b8ce400120f6ec0004808055c90095b080160800295006ef4800805008c000a43dfa0001208000a7015a14800e08281b700052080c06ccb60002808019db00093083085cecc001ce2954bc02aa08004a9092df08026080008b08000fb4992ad001e0804eaf000428804c08001cf076ad080320de80c0004,
  0x124ddc002c05b6640030759854002a08010390117f88006971594022061976402fc41a5fc00480eef8400120802335000f208018071170004632565c001e080675b007038807e763e84010a085351900003880363ec2fc009a8b9698003c0802d4d0015c08044828728002a019a0c009606c248001c080008308001010331810002080277306b144802408020b104b8a4800cd682ec00460801e2b0870f0808446fcc8003e08021dd02a4ac8036558fe0007c080097700be68804887dde8008a421194022eaf7e680054da4f000096277e54006e08001c1048f2884000824d6900022880540806377011eb08078080015b080034700d4a10006080430700243c803808015430016b4802e196d88010408013f3069c80800c08041590031b8803408000d30800223036001000e08437c0010080114701842c8050d50c040012080006b096100801e,
  0x8273970003bc801e080006d437000801c39607800a20877621000054804a396590001e0812733002c2c80700800c0b002724802a2e3680003e5ce1d40022080049d01d040806802635000128ea47c001c0801c2d0121148090021a4400020de4f0002406b1e80028092b08000e1e4624001c4716e40030063024001e0f2e680014468d400072082dbfb00016c81a20800611012648846201be94031e08010510bae88804209f386b00000c800e044d5800480729380030ac74b800241396c0001e0800905003074803c0848173000184801661e720000808006790e9ad080160800c0704a22c802a081465100015080562a6314001838d494001631cea800120800e2727e4fc80020800355122f20802208004a31bb52c803803902c002402e414001e7b7a78004808022850019d88034080016101d6108006,
  0x8004e1430760800a0803457000a14804e08010790107d0803e08045f701d6b480346aade400260807e73009ec08094048f48003e5f6d4c00160800d3f007bf08030047e50001408ffc6100002880840800427022ea080120800a932adf3c8028b8653c003608000c5bd78008018080088302d3f080860800af15106a485880413ec00c00c7a24003c0800dcd007abc801e0800665547b8080340261a800120807e3500c9548048080307d003cfc8020401ddc001002fbd4001208000df08003b901d3a1002a3289440086080283102128080a0080099b004a4080120d7acc00320800dff00ad78800c086550100022080106ad88000e656bbd40018079e2c00040499ec0086024b90006c2a7cb800340800bf500345080240801f9902119880503b1b08030408001a3048e40823c081c037000d88806425ec000074080064d01f1c88112081dfa50010d480480802ea50004bc8014,
  0x108f64010c081fae9000384802c080253d0009dc8042027b50007063b0d00066080006b1ed52480060802f4b005d48808008007bb0081b8808e08099af0005dc813e0800e351d6ac080de07443c008622b718026803b26800c20800853017d1480640808891001704800e0801ab9000ec080640f24d8003208001331b73ac8046077a4802660801d7b074a4c804608022ed050130808a53055c0026c659f000660800199073f648004080c6410008dc804403277c004650cb3800ba08002b3006e1c80480a76340014377abc00120320d8008e08007d30230648012080059901b79881dc02c2a000dc08003f5005ce8859601ae540006167e70005a08037a3003afc8016031b30004e18987c002c0801a03102c74803008002652e33dc807808719230000bc803c01b244007008002231fe45c809208012b90e5e7080340801bc502c20880140800a67007d808030,
  0x80257300172c803c07687400100816fa5000204801e08174a1001560800810e8b00030080008b06e0508030082e3430000b0800a0800647003f3c87280813b61000f64804808019971380748028069b340038bca1dc00400854040012080050303e7d8800801a758005408001f74aee4080120806c590003d48118080b0690056f480140800b6f6c9724805e0801597065e6880240281400012080064d00246c8084a8f444000814b46c002a0ba130000c080210d007b08803008005ad009e4880362639ec002808012df2458a4804204ec780134080110b0034908138080004f02fda0805a112f24066c081ab13001514803cc8dfc400283f8634001829e5e4000205aa780030080010f422128803401f950000e080071f008e4c80040805179001494800c08003a901fd4c80127f09b00006080207d0031bc804e0826ef1000948806001f2d8007e01cd340044,
  0x800241357e08808e0810d0f0000e480240801c33006dec8090d8abcc0072bf0df004e22425f4016c403ee4002008075a10004b4803608008530fcb6880100ee03800380873463000118800c311f2000c40808f150008b88002c048c4005a080133701126080844e81c8004e0c2e34000c08484c900025c804804ad4c006c08008cb014134801c08016b51bcf24800c080035f03efac8012080121d021e58808c0221f00028080028d0628e0800c160338000c650df000620800ab5085cfc802a080064735553883ee080478900ab54821608a5cf5000030808c09e3349000008805801dd4800c00910f8004e080003d080033505f9dd00247e51b4009608001c10298f880680801511030418804e08005f304a3bc8004020ff400740805cd10017d480780800df300481c800c7fcae40046080b2bd000228801208000a708000c11e1d4d00363f046800080800f0b053a38805a08261f70000ac8060,
  0x89405b0000248078366aec003c0802047000f0c810201a448002603a44400fa08008830138a881ac01a440002203897c003e0d60000292080ecf500278480120800a39533478803cc23940005a08003ad0067d4815208082df000e78813208214d300100c8004055efc004a05d358000a0801b6b001974802a0805efd00d6808036645d44005c3029ec001e0800a972f8fa0801e174814023408be27f00002c81b6093de2d0000108088978f00005a04404c002a0bfce8003008134b70004c880840834f9f0000f0800e84be64029474612c00d0d5b274001208000673dc45880620800eef001ef480040800139080028d00edcd000c081228f001e0c808097fde400c403a29c001408011d1000f4c80040800a61049464803c0804e6700048c805a0fb1c0005c0444b8000a0800089080048b04203d000e3cb66800362c61bc004c08043cf00069c800e,
  0x53bc000cc080179f000c288010021828011c12bc30019cab2ef8034a08262c100109c800c08539090002b480041af8bc004210000830b7d20800e1961b4002e0802327000b28816445fce000121d4d8400700805cc30004748012078df80092080f5b1001f34807c0813bdf00035480560803e57015a70808a990ab4013c08080e10007d4802a080056505f190801401fe2800ae080032b01c97c824c029674002e0804c0f0040f8803c08002cf0052e080020807f6d00152c800a0801795120048809008007ed0020e8804e3eb38c01aa08011e70013f8805008000ad080011901fa39002808000bf080022d023b9901bc383df001b60d0764014008024cb0009c480123793400028544830001a083391100005c801008001b100ac448014269e0400780800059080012504b3ad007c01d55c000e23297000acd40238004a1d45bc0030081e5170007dc803a080010f08003f100d8910036,
  0x804f75030d788004080006b28341080f0029490009882cf60000a081223900401480260877f71000040808208969cd0000e4813e0263400242080824500208c81261b07d000fa080427300186c80960800089080016f0bac91005008253d500011080060801f850044e480900803079005c5c80c00ae544007e0805cd7001568803608001e77fbdb480ee080022300e1c080420807af5006b648024085460100035480241faf7c00660806f4d0125a080aa1760fc0016483660003038868000300803b71018f60802608374b7000044806a099900002c081410d00072883182276f802700887f530000f88144551690000605342c022608042e30003a8801a080139302b19c8012089c75b000020802208004192390ac80060803929029d30800c0838f710003488066080291100d6bc800c0803dcf0021b48024080028700693c800e0803c6b003b50801c1a8ea80012080003508004250984550012080089b0065d0800c08006d908007f7003049002c,
  0x3f618000ba08010030564cc80380800bb783908c80520801b370dd3e880489f1d88011c121730004608499bd00042c80660803ca70009d8804409cf70006608004eb052a44801c15b3ac001e0801f4b001f5080ce082d4390000c4861e08378a90007588016080657d0043d4802a07cb4800386103280036080089f01a6b480100807361008e4480263641f000880800a674e1b60811c18cbd8003408001fd14424080204b95800010080b3870013e080ea0802fed0171cc805008008ad024124802a08005d10ea338800a0deb94004a0800955a5bbf080220801a2d003b7c80660805ca70077a08120080a1a50002a080848f91780428081b66d00087880403defa800442d80c0001c08000c734dfb8807208003050ac9d480300802803006e6480080800da30b3c74808808009eb025344802687d4780034038b5000180800bb701cec080860811e1b0012c4805a080033b032e00801e2d6ed40006,
  0x26bac0072d63ca00034082ebb5000708800e183acc007c08083ed00135c800e026918008808080ab001ea880421019ac000807a26c0138089a55900002c8112080499700e430800608c90400140b225c00040804c990019ec802a065b80005008000c7080065b025b210160080004f09636080022d8c5c01d4107cfc005827504c001e7f00f8005454e5e0007208007cf00cb1c81380800971003e1c80140802a83001f7c809408006ad1bb22c80d80801f970055ec802c430b2c0040080348b00354c80300801843025e54804408066b900043c802a0258c80072080125f2eaefc801287b2100064080550d0021a88048045408048602a3240170057ecc008a080578900041880247ae490005a080829300cf748054080030508fccc802a35c960000ab989bc00260800a630046c08064080380b0504188014097f069000010801803b0200010,
  0x8032b3000a78801c08008a50345008054519e28002419827000200e51500058c10ce001fe0a49f401c40611d4004e080b00000c021188003604ffcc00600dbf4c003c01df240034056b14000608047290051f0802a08008db1f262480141dc2ac001c098aae300000c80501cf574000a0806ff500a788807e04320c001e065670000e080024b4802cc8070080df33002cc4802c080277700061c806a2028a8000207bf44001603403800140805675009a9080541f5a880018081aeb50000e8804e08041210028b4804e026fe0001e0210bc000c0290cc012a0823e990003d880320800ad90018bc805a6af960001e0813c93003184802a08041cb018b50808a6dd5dc032ebf87a0006261e0a40016145950002a08010fd00564c801e0c2220004408060d9000ce880c40b39100146,
  0x3f4f28000449aee0003019578000120263340054208fbc016a4fada0014a8945e400400800805ba16a4801a0a68b8003008006d9002a98803a0806c7d0006cc804419ec4c004c09786c000e1b1fd800640809b9300144080fc0800e4b0ea3a880803d7e780034080045540cc208036080010f032634802c0e065c002e196d4000860800859002e0c80286ae9cc003208004e1006380807e3d639c00a6552198006c08023030fe220800608057610002ac80120800b23002c708042cc567c00540d8d8c007868bd64001a047a20016c2804e8002a08016550014f483c85c2b5c01fc0801607009e3480ae01e270000e0896cc001608002b3016e18805010001b10214a8801e08102170000dc80129aa2d8000615c7c4003c081cd2d000094804605da6801282e11980030036e380048,
  0x30742c000608000a3018a90800c3f40a800400802e970248588092080014b01a0cc812c5abfa400d62214f00038080149f00122081a20e19840018080763d00039c800242b2b800e2037d3400a808010c1449dcc83720a857000b40809ac3001428800e083c71b000074801207c0a8002e6ab2940006d94b200060080006d08005b30668a10054d3a4a8003c080018d026280800808033730018508066080047f00af7c80f605999800180804aef0412d8800a0802239003c2480260817c6b000458800c080772d0020508004080070902c028800c080e48f000e1080327abf0c00be772d1000300813c2500075081400816ed9000ef0801e086a4170000448162063670004208014e3004e4480a20801583002cd884f00855ca9000048801e0cc8ac00080800e2702117c800c08046b1000664803016daa4003480e1f40096022e30003c08019a9151068803608006d31d5adc8032,
  0xe704801c441ce90020808001c1362b8081980cb49000c00c02100002035b5400483e7db4003008006230084a4803c0811fff000554808a080146b0036b08214080163300b9b8801e0a9764000c09e574006e13e308003602aa4c000a89ae58002408050030035d08044245fd8002a080016f0354ec80043962040054372edc0074080011b024ac4811e887b8000e6083a71b0000748202080004908000c110bff1011c12a4c8000c38d5e0003a0800dfd00dc448038080395b01eb748010ca3a34000e080045d017e408040080069d006e40803c0260b800420800e0900a46480420afbc0000608003a1007c74805c081e5830002a4806c02fa4400dc28000057177bc80c20800cb5008998808808001c908002f903c4390002083c1e700007c803c0804e8502072c81540800059080020927b4cd000808008ad014104801208024c5020e00804603321c0018080276b090d8c8014,
  0x81181b0011d0805408a7f8003c08013ff001bf08060080560b004dd0803e1266a4002e040458002c080d5350007a082e00824193000a2080c8080011b092a5082da0802f4b0005f481a0083f6e50000448024080161309ddb480044c61c4007e9a7a90006c080ded1000798802433d95000366cfabc001a8fa9100010080037703615080800801181213dd0804201c66c004202a05800160802285087c84808c079e440052080214f0e6d0080080807219006d7080280800035080006b04b721004408004a30049e8807003ee980182080314b000bfc823e4cf488006208268ff00006484b4080093588b5f480ce08031ff00ff5080520801849000bdc802a0ba4f8000861a218003c5122100010019cb0001a1b1eec000409bfc4001a092b837000020800aa3fbfc003c138474000e08004c10b95e880a04f4ec800240800e6b084630801a06b56c00b2,
  0x8012470ba34c800c046a6c001e2bd5e8000602771c0036080259f003e50801e0804be30027a4802a0808bdb000740801c082fd2f000198800801d1c8001c3a61400014089f9dd0000b880240801b3b01f1508042080215909af2480e40801ef7020eac806ac43410003c0800edb009af8807808001fd2a3e28806e121d8c00401aa5ac00240800b1579ac7c805608002b35027d880047faeb000180804c21030e408054080326b000498801e0800a2102e26c800839c59c0012086ca01000038800c020b700066089e90b000034806c080fc410026fc808e8d921002f601eadc00e80800a63dace1480b60804625000d78813c0800293125f7082de08161a50000f4801866acfc0070058c8c001808036bb004674802c0213dc000c080017b0099348078080011b03ec7480660800f591381d8802e08027b3017b44800608637bb000060801208036cd03b154800c5743d4006208008e10054a08058,
  0x2093000d649b0e400740208c4007e08092b900208083b455d8480004083d561000090803008001bb012ed08080745cd0000c0800869097838806408000c708000d34d11b100140da548000c0809c7f001210801c0805e8b0043088026076a2c00040800cf17bb3f4801a06151000341fc188004808011a713e648805a080227f011bec806c6539ac004a2aadf80022080b8130008048018032ed40006099fa80002ad54e4009a03db0000b43fd308004411fe3000580800bc3002760800c08010bb00c8e8809c50d0f0005696e7bc00a6080094303658880d20800509a15d4c822e0346f8001e03219c05a6081fa5d0001b080087fb080006008008839c9440803c125158002a1c0f340090bd11b400061000425038e28800ad9e9b4002a0287a00012080125300abcc80080815ad5002fec8018080266f000c5c8030,
  0x802bcd002de4803c0815c0d0009fc80ce89fd40007c08004bd0060a880d40307a0000a080013702ec5c8152adad4800640811999002be0824801b550006008012af0019d080b83173a000780449100026a5e074009018abbc009008a438100001c8106081be1b000258800e19b29c001c08005030480848008080011566f184802808030590006cc80180a67cfb00000c80aa0806c29001b208202a7697c005c647f6c00760800107080022d0f79090078080ec6900301880f60262d402f408d50400de080092b37a8f88012080006504c98c802608005150122a8801e0801393135b5480040d14b4000208001852a43c0805a1e484c005408cfff500005c800608022b705510880280800a131f309880122703fc0026019e88003643627c004e0808ab3000b30812408026cb014c28816408000b501900080ee08029c3004cec807401d1d400180802a9d025e74806408008290bfa6c801a,
  0x79d5d4003208158050023b0800c028e98001008017cb003d68800e48eb3c004c08002512801f4803c2c95d400120858a80098080028302a87883960965d400b808698d70000cc80f0080098566e2ec803e08007b525c660801c08016e100673880420a1cdc0024081a6bf00009c80ae0b6dc0014008145130016c0809c080032b0061e8805e180001d23bca4819a08003596a2508800c080010f0b9f00800408018fd006528800608034f100f834800e080b663000fd0801e224d5c003a0800b15001ce080300801951039e40812008000f10800737013081006e4788f401ec080064d02ae54817208021a1005a78811609a72401c61dbfb000da0801af300175c8030081ef130001fc801808006a100b5dc804c4edca40014081b72d0015748072080022d023a08803047a6f8001e08003ad6ac0fc800409653400e6081da3b000608805e08001e7614bd4811c080215b07433c80166a05a8004e08019db01ee648024,
  0xa4315700000c800208fec21000040800408005090037f8802408009a3006930802637af2c000c0447c400364f5520000608003b30ce7f4803c08055c901717c80ea0767f8001e08015110764d4808821c86400141a965c01f20800aab4b5570801c7ec6d8002a08000c701aed48048b7441c012603f8e8016a0cdba4008e565bd8006e080079d00c84481fe0800773016c4080d06f702001260801aff02697c804208222c1000690800e080993b00f394803ad6f5c0006c4869a8000e02b004003008073bd0004e480480f96ec000402e86c00020800b9b013970807608000e91d124c81040801d9f02a49c81900a8b6401a0088081f00002c80400800fb300507c80140256e4007204da5001ba01f1dc0116080048b06679082c40853e1f0000c880341e5ca0003e4ae75c001c0804451005a248006084591d000060802c3b3e28000a,
  0xad7dbc003208009ad01e4c0804c0801777003c788014036100003003ad200070026ac00018080010f012c90800e08001014797a4800428d25c000808e2b83000064802205c4a80018080dd39005c88800c080064d002670804e08001cd0615b4804a0801f01013b20825e08000ad2cfbc4803408007c30e7c0c803c06faa400e608017bf0010b8826208f73c006c080ba61009cb4805c03136c0022080148d00cd2080061511ac006e0811e930001188082082bd6b00029480360a2348000e1a490400040800199080036d00b4e500386df544002401ac6c000a08064090004c8809c08052930014a0800e08084f10144dc80467de0f8008c081a8ff000ca08148080020b00d8f080ce0de02c000a0242a0003e080c289008624809408087770002ac802aa5ef88002c077a700058020160024e0800959001bdc83dc080086929ef14803c080046300e9ac801207e0300036,
  0x80e98f00481c8040026934001208000c5156c1880f8080002b119d888046baec1c002c08002d708002dd02e2ed00b4080007f08000970464b501cc0820f6b0002dc838008031c70008d4801208a4897000020801608002337744448020080064701ef94801c093f6c000208038b70008c880460801feb001bfc8044080cd57000604803a07c59000b00afb70007207625c0036080151f001d008226080028309ae5480660c3e5800060fce0400620800b651713e8803408004d503bf10801808005a7004f80800e03359c0018023fec00ac0999f55000024801208083e7015258802a0800565048cfc802408006bb007e5480a472e2cc004609ad79900001881d0080116303600883e408003b9b39aa0805a0801dd70579bc801802485c00422257d8003a0802afb0005948048080044500a1348018124f7400841409c4000c0800dd5011ebc803c0809feb00af74806c08006cd0615e4812e03c41802a63db88c0004,
  0x80122906c3148004037f2c001ea8e1a8002009779800a801c1a80066680ca40064233cdc00440800c0b011a148082083aef1000108800226569c00580a102d100000c80244da08400320811645003128804008000e93ec4a880420800db701c254801a0800b57b3830080180b62d0006413b28800cc05f01000fc192af800500961c8100002883ea775fcc0064499a3400060810823004b908032080b9890082fc800608008bd00814080be0800b510025d480320800125023c2081180812739000db08092080056506098c81863cb18000849d35e800fa2ca054000c0803091058914800608000df08002d70493e100aa0802a5500247c807608f2191000060800c08001cd08004a301f339002a092b72300000c804e0340f8008619141c001e08006532dfcb0803a03dfd4000c02c124001403fbfc002243e918000217ad0400eab3cc000042,
  0x80263b0693cc800802ef94008408882ad0000d4801c0806ffd001b2480a244d378035a0820c7100009c80ce0800eef025d18842a08c9f4003c080335f0005f4801e080016f0950408008080ed07005c508060118670007819cc00003654a33c001e231cb800420802c9f0037848054090f129000034800a080013d07ebe8803e2eab540018062a2c000a030a68003c1102e0000c9cc6d800203948f8002805c928001a0e5bbc00a2082434d000640802a01b4fc000a08007bb002c2880240809b9f0001b0800e16aa14005a080a58b00e14080881df850000c08002a520d528805c080120d0045a0808a02ad64008e094471f0000308032082caad00010c801e127c7000643d9788006c0838bab0004b0803208280930000648058263ab4007408ede3300001c801c0365dc0426051330026a08002a1057234810a080226713a698807e,
  0x80078d006f048022080052705f8508018080157f0015c0800e0838b7300004c80a608855f10000a880de88bef400c8208d8400d601ea20037e080035b00ed9c82840800241014c14804802281401c80817ee10003d4800c2e387c006015d00c00420801cf90728e08024080015104f3a880040800035080003b079b914018a8cf60000c080085107e978804e08011fb01eb64803208006850064d8802e080a1350004148042185088003c08086750040b0801e08001e703f5ac802a87252000080804193008e30801e08009f7002c748070080295d0db1d480b62234a8021608ebbc061008004e10800557007a1d003c8ed58c003e08010250028d88028080751f0006a8804206288c007a080c5a1000140802a080a37b00145c8024a4659c00160b7318000c0223e0000808030370027b0801c08006a112b7a8809c02c9a0000e30d4440006834e08000a12c75c0038019ce40004,
  0x80a1050046b08024080026b406488823008007bb004498821a0801229001b84824808022870216ac81060800bb70150788008080089b129e7880342dd74000127250f40038080d4150002b480462baa600002080c6dd001694801e9e3c2000b408009d9018308803609eaf400180802bf907a1ec802a100003b5c87a8808408014b10052008006080657d007fb480163a4f58001e0800a21001f2c80124d7d38000e0801163003f4480e20800305012828806609212fb00003c8048051a14001a31c2680022080074f01b89480b4080e02d003c0c823a5daa5800f2037954007c0800acf2054c481be080040f08005170074810006569cbc00b404c874011a10000ad0309e8803a080d5c700021c802608099cd000ab8812c353fc000360b4584008e0338280006082ec49000a8c8002083464b00081880b20802273000924801e91ae38000e08000b301966c802808004fd01479c804251e2080032,
  0x8019970ef1f080722f3a54001a0800bf500c3c8802a4b623c008e0802485003c188056662d4400460803103000e1080320800053a7f864802a08ab5b9000058800647036c001e14719000a00807d03000510839e0544b4000402eaac007a080139f0781b8800a0800fd93439ec8030080aa590098c4806027086400d20802b7b07a640801e78afd4000e0d9568000c40cbd0001e080be25009c2c802a0800a970016408088249450009c08000c51672c880500800305090ff8804c1764c0006206055c00345d5bec003e02745803ee08102df00036c822a08bdbe30000588066019d54019602a3f000f0029e500018080011b174ba0801ab810b400040dd574001257cf00002a083c67100069c801801ec84000231e458001808439800120891355000034804e08041b700228880e4080ed370001c0807266860c0016,
  0x800049758868803e080031d05cc9c802a08099d70022a880a808001cd19f34880ac0800d4f0012f0800808004b1089e4080300800061080015b030da1002469cc98002405f5f000409afc50000e080052708edbc8016080c80300034880d20384b4009008001fd17801480600221dc055208031390985e080140806b2d000238800666aaa4000a080005902da688020080062b0a0028817208009f500495c811a08001b1281ac0800271fabc00062c7770000c0803d430027b880dc080024b7136a0812c08360d10000d8802008997800220e7c9c0002a4c6800048080b10500043080420f0e6c003408012fd0175d4810e0800ce30264a8804a3f444400124db5d0002403b6380064c4872000a4029578003c68e76000e808000ad24c15081b8151e2001842563080020080c197000b4883ee084023500021c800c088fe4b0000cc800808006f7013934801c0c5eec0066,
  0x55976c001e080279b00173880420802c81000d548024089404009ab243b801ac476a400046080ec6f00024c8060081f2fb0004d4803e030f98037e0801ce114081c823e0800a8504b480801e080116f0083dc800e08161b3003128802a1f2c04001e03b1b800b20800c910553148012083c8ff0002d0803008004fd00b190802a080142f0023dc801e4d2920003e0800c0b03a4fc8094080451100155480120801ba7001ff8805008025cd05f638811a08aa8400d2035b600028080c827000690811c0a27fe7000008800603479c00ac080028705a60c801215a7700018100001f1ed560803802dcd0000a080683b014154804803dc74008c85187c000c08035b7000f7480060804ce700efb0800a0813e0d003714805c080300d08026c807008005a70e0cac80e408002ef049c5c85160805f650071d08134026108000a221e4400261906b8006408008532468a08002080096b036274806a,
  0x5a625801265d08ac002a0800427c36a688020019e98001c02616000020803c11004054801e0800b2301f3a0801c2c422800183db8b8001808033fd0103f880208d2e5800b20804be500fe7c8042080269f020220802408030e5000ca88054080de59006e108068080136d02d4a080160800c416926348096080727f001248804e080c6a9000444802003d52c001803304400360800d1f040990801e081118300032c80ae14f248003008000a73ede3880480803d730328b8802a08005930800833003155009a027b4002c008178790002c0814a08019491122148304080201101491c801a080050b006c708028080006d766ce0801e0bf8ec0036080031300a1288008080299b0948e88010cfdb780084080205f0db24080300801d7b0ef3a0800e191c44001ea4324800940475e000260805db9003374803401b8dc00e065dc74002420fa1c007c0813f690000cc801a0598a80012,
  0x587c30005413ec08000a02ab7c001a08017c9000aa0809005888000180408500028080015101e900804a49d684004803764c003c08054df0050cc804208002411f5d608040080004f08000653a58a100260801871071464806c0803d1f03c26c801e080003508000590df701000a0807507001f2c807a2a03980046080102500d8fc80927acbb802a0080bafd001e28816808074a70017988174535030000c0800a49003178801c080091d0243008042080d171003c0c80ea190f98001e08011c3006654801204f128002c080018d08001eb0111d10022080e35100014480560807ba1001700801c0800985ab70f88006080038f0168cc80d40800a7b00620c808a080202d15560080f0080e5cf002ce080460818de70011c4802a080008307bfc0800c0451f80024080010f080b20802408003a12b9308800604fd1c00300a344c000c049f5c000808027770008bc801e02edf8008e080028300d3a4819a3315080400,
  0x80008b0316f880187b43f800020a3124001c1f81a400200800259080038b00f5b5001e080092300749080280800a13001860808a0205ec00ba08c7bfb00001882de76858400ae93464002760ba759f00000481f2083006d000050801208099850029b4802e080024119f3b0809008519b5000090803e01a89c006410000131487dc800208028f70091b880820cf6cc001202d1e0001e08002f91d685c800c080009780466c800c0800f25063d74803001a6dc003808004bd03feb48096203fd8002a01a7d400d0ae79d4005414eb6c0012080016f01df88801208005772260bc80e64905f800b408bb9af000020800408001f7041178801e080028108003ad00b2ed00080802ecd00169480540e5afc0022033c600212d4a604020808049b5019c2c81b0210cb4001e080048b008d908032080064701a234809a092e680038080074b17720880be030ad40144080127d009e04801a,
  0x2af420002005bc60001e080f5170025b4809408003a100843c800c08006790944c48006bd9f48005c0801db3001ca080300804409001400807027e220005c1e4d98003c041d5001360801a4d02774480540800bb95a0f24817c0808c27000ac4821c14c11c00064f2ca0009406433800800d05e80258626ee80018080025900cde88082080376100a31480360d6338009c080013302c8b0801e0804b4903237c801a08000c1174f80801c080359b00a9f8803608000894da7a4809210c1480070080215f0055c880320804f7b00a8d480221a1090002605726c005808004810170ac8014080148d00c5bc80941e7adc00180326dc005a082f07500030081400870b9500008081ce028f54036604e89800120803afd002b6480640dd4e4000c098b4400120809ef5001650809608012790047c4803e08001af0a78488060080072702ca3880b208061cd0010448006,
  0x800e096edc3c8012080079dda6328802a03636c005467266c00440423bc004c023ebc00501248f400540804ee900767c804808038dd004f94806a08000970e916080c20927f401a808000b3029b14848020e91400782a321c002c158b040102333bc0000c080007f071b7880100801ef7001c9880bc10fff0000c2e0bf8006602d3bc003c23dff4002808005cf00540c8002101fe0002203129c005c080570100a514802808005296ddae4809008d80df00002480540800fe9007c44803206cf380052080008b03f534800e0800f4f0011388298080006b022ea8809808003d1005ed8801823649800a615c084008c068524016c08001a30c7e548314034eac003a080010d080018518c541002a0878b1700006c80384317bc002a08800410000c880180806593000338801051bc880002091272300002c803c0800581007dcc8082080dd53000468803c,
  0x9f544000c08000470800337112d6d00581ee94c003208007570028c08066af751c0064080043f03708c80b60800d870829c080b20dbbdc009e86ab60007c080dcb7000df881f409c64001c80800599607e10820e08000e90197dc801846f14c007e0801709002718804208003f503de3c8030027dd4005a08024d9004b30802c1c7068002a080352d0020d48036a4cb180042080116f00667c8096080103d01b3e8806a097d4c00aa0801c190e2d6080ca08012b3003e648006080020b08003d700a44100562bdecc005a08001336161e0805a7a480c003608045110050c08004080566b000318803e082d19100007480c4080073700461481da080017b08001b1041101024839a6d0007c0802ccf016608806eb0948c000c0aa9e4008808000a308002e301a005000e08052bb001958802e080143304d9f48020080670300a19c80c0080016707fa5c809c080263f001694803c083141d0009c48052a301b80038a903880016,
  0x81981f0000d88006080033d0800529005bbd001a238c58003c08016bd001340801c08000490c07c88038041728000408000f1080015d0147f100021bfed4001c09747c003e09524800d00e09b80110666e48000a080103f0d344c809e0617a80064dab680005608005110dc07c817408000e5080035f04d13501b6038d80026408006f701d0d88046080fc01000b7c80027fb248003c0262d0002e080138b007974802476bc2400561f0ae000400e92200030085680006008016c3001ec080420801d871139ac800608004eb020a30800808000610594e0802808013f901c530807856e260003c7a5488000e0801619008384819208002ef008558845602d5fc02d408623e300027c802008006ad05c774803a08018d90b6d60805c08050ef00b7e8800407f3e0000608008330034bc80120f2d30001808001df433e00801e080502901ccd4800806ca34003c0814f3b00010480a8,
  0x30784800260b52c4000c0808c890005b4803c08000c10977fc804e0800a9703ca90800a1ebc9400180dba5c013808004a30ec0dc8272158d0803ba080456100a8bc803a0421b0000606e124000208000170f1b80802a027424003a02d7f80066033cb400200811225000ac481360455400008080051b05a790802a08068c5013e74811e044ca0003008574d30000c0806808023451148f0811402220800160801e2512870c807a08019ed00b58880244ae460002808006a308391080380c3ee0003a053dfc0006170220001408c796f00005880460925d7d00000c80fe0485b0061008a0a8900003080240801a69014898805408535d500006080721b750c000236f0880012080065306862480060250880010080333503dc98800c09429000780800cb5099420803208000a3889a6c80e43b702c010e41ca58000408000d30800137012091006c,
  0x23ffb0002208337ff00006c809c260db4011c03cc7c004c061a4c008c08500ad000034816c080016f00a8cc81a00f814403ee26c538000617e8b400d408010a5002b3c801c08040b1003da4800e080842500029080040806a670005b8801a0893ec0054080043f0043b48010019fec0032080e0f3000728805e03d4ac005c080591b00bdc480225981d0006e02fda40108083136900019c800c0715fc00040800eb7000f5480420800c5f001a40803e080e5750002a480ee08001a306ec58802a2230d4003208045d9001030805208056ad0016ec816204bc4800deb0b4f40186080001308000291e7801023457ee6801445e81b00096087e949000054800e09e8d800302a131800180801fd30a1ac8804e08040f70278fc80240af7d400c40802e8500ed248026080138b010d8080760803b5f0041648068080d591008374803c24e42c00601e00dc0082,
  0x807dcb000c08803408002e3083970801e080062f0033b4800c0803437005bec801e16b960007408096d100d22881660800e3b006a14810a33b49801f00801d41064668802c8257a0000a0983ac00960800469080062b008ee10006080065b0339b480320803d2d05f870804e0c580e7000004800a080009d06a500800c7c41d8003643eaec0078130b8400cc86b38c003e0801f67002dc8801c080319101254080721778c4005c0d8fac003679d878000c080258d0272e0842c080b893000658802208034a50046bc805a100000b08000df689791001402ac280048080521f0004a8827c0802e3f0258a08016080413f00213c801415ccf4002808040eb0163a4801e080131908eec0800c035388007e080033b051234802014588c016008002d7337bfc803c19dc340030081b6a3000fcc801208004c1065a9080020807925000734800a080032b008538803c073da0004e0808189000384804a0812b6b0010f08090,
  0x80018d24f720803619eedc00780807bef006dbc801208020e3003ae0801405d4e8001e0807a1b001a4480780801d7101c79c800610f280066c0800e5d036d48802a14afc400760800d8b002868801228d304005c679924003a0219a8003c05406000680800fad00b690804001f350001408012410135088028079fc800180ad56800300809ab70007f8805a080040f97845c801403a2140016080015b2388c08014c66ae8000608000f10631cc800c08001f3080036d009e0d002808ddec002c071e4c003a08137470023b880260809ce30024f480e4083e39900004482f88a00cc0168b914a4006e85e81801440806403000f2080660801b25002c0c8090081e30d00009480ea6b8d60002837059000ce08001f714860c80660801d990bde4880160800f430032f48062085e901000028804e0800f9522cf24800a0800287075c4880180801d3f001f38803c0800935008d608044,
  0x80102b424a4080f206e02c000608018b90045b080180299200036b9d45400040d98fc003208030fd0237b88030080075128c558803a0958d4000c02970c002c08004bd0371fc808808028670015cc80480801549002ed48038080c89500022c800a08001338a3ba080840856779000168804e3d9374006608005b3006db080bc02529800840800f5b5b62b08622081c9c7000654800202bbe8000c08010390d79908096b7a09c002214bf200074748eb80030a54318001208005c900472c8004081328f000eac80720809c3500208880724db3440012025440001808000170a5f30804a08065a500688c80461a9f7000c2080160700266c80c602de60001e6aac8400040800bb701e984800808002d7082abc802a9eeec800a6d789bc00d2081ed6700007880262e1aec004020139c0012086caa900007880082f1b1800161c113c001e,
  0x8045c704ada8800cd4d8a0004e8dfcfc0030081165f0001bc80d4080003b08002a5064a8d0046080023900d8908098202e8001180f68d00048080006b1a064080ba9ce2bc04380800af3038acc8026080a53b000ad0809608063b3002024802a082cfcf0004108064100001f46f848803e080251300083c802e08000976790b080200de7100048080048b03da6080b46ec22800280806ccb00040880320670940024080003d0ab5ec80540800f252a8fd480060803bad00045880400800a7f00c2e880ba39cc0c010838c76c0066080788b000468801808002cf080055100ac69006e080195100659c80185c3354000a08001850336188032080199300a73c802a0818445001f108072080887b000254801008001a300b994838c3c469c004812ac34003a19a4f003aa0810d89002c74800c70bacc000a080004908000590b31310002080ca4b002fb4800a12e77800c6a376c4002608002d75334a0800a08393650003fc8066,
  0x8004630c4a28802a28da6c00080459a4005a77e2d0000a080017b1f3cec800808007790172dc807c08058ff002ab4806008001af01719c808c1b0b0c0126080103f005330806cc82ce800460802d7100090c80300800a81007314800c080580300c03c809c080085303c3cc80140800eb74baf7c8022d1c3d0000808034e1022f608016080097104731c809c080594b0009fc801808007c9002e5c8026d9c1000052bda5840020661904009c080011b010ff480ee080052937aec8809c9b0c1000627307140592082cd110003a880cc086a6c90000308038080073702bfa08096a64c74005e0802141063f78801219e9fc00320800b8d008e3080a02cfb50005a080062331fe0c8008082162f000a0480164e3cc0003008005ad4a6520802408120830019988038080026b01d7688012080078b00296c80420800067080032b0be181401c0831f4f0000a8802a08001910123b48014249584005a0861bfd0001788010,
  0x939440072166bf8001608004635b0a9480543b8494000e11f048003c32d5b000be08009e300309c8030080061f7543748050569a1400b4080008b08000c71db76d005807293c00b608000fb0436708048080201b02e2a0800a080096b001e0c801e0800407111690801e020e8c0020079dcc002e08008db06b7d88086ae41fc00360801aab00dd00808e08000a304176c8068080195b000d6c80b208004bd01cb9081c807fce004520801e0102156c809a0837f0d0000a8803861bf08001008009890ea4988048080033d10c218801e041ed40030742e6c000c3af62c0026371248004e0804e0b00a1fc80fc080030101e85c8022060990008c22a88800120e1afc000a2b2c0000fc08001af08001c9089299002601d23c01240800851002afc800605a8e80014080c7bb00424080703ad460001474d23803e40806d4f000f70828c083f7cf0003488048,
  0x64caa0007e084559300003c80500816417000794808208000e3080031d01644100180800aed002bb080600800047c1ad90804e081574f0022d48060a3551c00240802c2f003f0c801808fe740092080013d086218801808018d7003268800a08007f7003aa480600812811002bd4801806a0440024080c9110032dc801401bbfc00b40801ae30011e4803608027af03866081780800101010d10802c01b74804020815d1b0000dc802a0801b47055cc08006d188ec001601d17800f20aa74c009403bd6c0036387030001e080300d024114805607b778001822f0a800d608033cb0011f4800c08006110369fc8048080d643003edc80381d7c8c00700503ac0020082e4cb00007c806a0800af10ddc4080920803f8b00593c80888e119c00300988bc009c0437dc04fe080e8a9000828800220a584002208001bb1075b080020820f5f0002bc80a008062950080ac804a08016db0009c880ae,
  0x80683b01961c80460259c80050082acbb0000f880cc01ba90008e080146b0075fc80540802acd00bcc48036080087104bc0082d204aaac01a4765b54030008000e302cd74802e08006fb0cffd880180823ecf0003d880140803059033a60800a027774002a080017b08001df082ff900143620b000100800cf1199470801808014710c9a80806008008a5001a408012080274d008874808c08082b101441c800a08000c506dad0800209f5b15000014800c080028d5c3144807020c52c006001971c04a604fbc80030080568f023108806a10896c001208014e3001bf0804e08182c500038480084b973c000608000b3080011503a2390040093f8e300001880060801a0300f93c80ae0805e73004e90802c0801a69001088800c1000025080010107060100040800059391fc880680800e6b3ddc08800c06a9100010080026500d2f0802a054da4002004175c0004080235100087c80380599a4000408026b30d93a480480801139105b948036,
  0x80006b217d208012080059f8adf3c80240816add0005cc8010080127300605480180800cb301293c809e294518004e0828ccd00044c800ad0ddd8008a081c0d500027c800e08000e308001010b2859000c0800c73496490802e5b9d340012080a5e300d710801e28e144002cbf22c4000a11ede8001e08001eb1d970c801208006550036d8808c08007db1bc6508028080000bc042c0804a08031c7001db48064033ffc004a20fef0003408055e700c288800c0ec1f000620802fd10322e4801e08052c9018470809608005931592bc812aa0deb0018caa7ac80572cc8a7c00480800209430e048028080007f08000e3020d3d00320a8250003a08496750002f4803608003d709f2708032084ac40012081c38d001a18800acf09cc00da08035990025a0805290801c0078080340f00dfd48014064f64003c0800e172a0b84808e080064d131430803808d259f000020804208013811baa24803a31d5c8001a,
  0x6e1e40036c5f748001419b10000068799dc0010043fa400440800239068fb480123dfce8007008003cb3054d8802008458410001d880820805a2902a1a4806c0800aed00264c810408531e5000094803403ce34068008f2bc900004c801014898c000eb98a80005e3e5014003c0804cfd0009848014080dc0d000be4804c0806be10018cc8048080011900d05c801209bfe8003e0802a650053fc805a023a28007818882800160807969000f0c800c080178d05f97c801208024af08b5908008080082176e940801209d98400ca08467b1000078801436ef20000a082ca2500021c8002084c1a1000038803408004e12027a080920585d4009002861c00be0800b8900ca2080300833b9b0000c0808a0824337000d5c803e03e47000ac0801ae3010db8802645db2c04200240440456080038f117020804c020cb8003cb15d90003608091610026648002,
  0x13674000061644cc001e080011501345880620800d0f002d44802454412c007e0800a7ba13bd084183cbac0001e080f7f1000da480325b1420015c809558000c3d3910000a080150b00186c804e08004bd34f62080304d3c400024298698007e30fe94006208002e3039ed8808e38403c006e0759400018236a10001e080179f06c3648024080036d151c9c800a03b088006ebd644c00040800565006864806002b05c0066080370702d2b8801a08007130075348006080b467000838804e04994c000a08008ad00a8a8801a866df4001608ac78007819507800fc0425d0052e2456f401fa0800251006500801e60befc005a08fb90b000010800408020c50c2c58800208019db004f2480120877329000160814406e4e8005a25906c003a8b65f000080c61a00034039be8000e0800d8b0185d48004,
  0x8091c1001370806008077c500b6508036080042500e03c8028080008905d93cc110080510d022a848004042ad4002c0800eef1a1bb4801c290e14006208001c9029f38805a742f9c00400806cf50102b4808a100002b20067080aa08023dd00079483e8080092f006e64819e08000671a2d1080241432c800a40800bb90bfc0080100800685b054a080981095d000be029994001e0800557011fe8800c08000fb010560804a08125db002cbc8042084daef0002c8801e08010f30031ac8060b33684012008c624000a0807f13001458810a08075890091948010475cd40138027fcc006e0f9f280030034af800e4083f5f9000070819208002dd5bfaa482323557b8004e08002f5014f64800e080010f080028701ea91001c083bd730006a880b00800db718ba68805208570b500003c803e083402500012881200448b80040058608000e56d64c0022098e78f0000188140080038b43e718804208065e300189480fa,
  0x3dfe000801c5320033675f01c009ab1c18000260801ead00316c80d2081e793000250802e0205a4005a080115901cf8080b60800061080008b043b35020a08000c121d600813e17113c001223a9e000280802ae3006930804808002d7199380804e01fd94000e066718001c080004707aa30802aa1243400620800cb90014c8807c2680800006065acc003008127010000cc805a08032150016e0800c08000df08001b105e219008a10000439dcddc802ca2df9c003c029fb400606a59ec00d22a6e00000a0802e0d00069c8036a37580003c080019900f768804408116b3000c80801e7f87e400040240fc0042080002f04ef48808a6f7794009c080e2cd003e04827608001df11988080063c92f40050080632f0050b48082082f6090002d0814034f0d000280800017080013d0e100103140320980004080536300fed080206c91100028577a400008,
  0x98b08004863e868038408026350064508020080002f0800049434831002408a72b7000038804c1e37b00036080085100348c800e65f488000c08113ab00017080280800067080026918ae61001a0802fab0010cc8016080033d00804080080a4330000a11e914001408026b30484548016081185100019880500205e800300805c29025f58801e3d3024000cc84f2c00700807bc70002ac80320800647003a10810e0801b4700581c81c84b9cf4015c08016f90041248130080ec1b00066c803e1a3f30003a15b7e40008080425500fd34802207b918006808005292f3f988048083d65500011880300875f430000e8800c080028d020350801852c0a0001e1bf1c4000a06d4d000d2080064900597c812608000ef1f7a6080b60801433184ebc80120800985013bd0803608004ff00edac8076855a98001208005cf00426c80544af634005c080eacb00068c800a2540a0001202b17c004e,
  0x800a7f35f7dc80220bd5d001f4080006104a398811855477801be0800d1f1a999c829221d84800720420e4009209dc8df000010800c0839e7b0001b88046ab83940036080010705ff40801215330c006603849000500807e2b00047080584e4980001e0900b4003204ee20003c046568003c08006c5024110801e3d3c2400420d9790011e0811a95000864804e0e3cb801505efbd8005c0802875012200823808000e908001cf0a1851030802e8800036056da400880803b710008dc80060c1bd80020abef08001e0437e4001008002ab02057481100800137a8c97480040b5f14006805a6ac001001e7a4003008018f50cc9cc8014080f373000184801e080015d02ee808078082df830004708142095cc3100000c8126080057703b34081b00f45600158080091d0ea8f080360800d03001f24802a0804dfb0091f080400c10b00054,
  0x2a52c0028080275500096c806e02d56000280801cb50184508038080469d00ca60801e080e56700683c800401f3440002080ceb70002a8807c0c07e0002408000e9080050303112900a8053898000207ec5c000c03bddc006a08070ab000c488024080184d1528b080260c8daab0000048042080024b0be7c08016080010105ccc4802a33b3400006080031d0c3b94802005b964007845d5bc00220441c000300800e2100a0e082ba08348c013608003b900ca80827008076030028e080da080082700c07481f01180a4007423078c000608003d7392678802208000c70a4f64803608003370049f88032294d7c0064742cbc003c7fd3c400720803b590058e08012082069500021c80080830f7d00005c801e08003df071a5080049e0808001e0800cb3002cdc801408047cb01466c803008244f100062c8004080015b403104803007053c003c08bfca5000024805608011f500ae9880a2,
  0x77bb240042d32fc0003e08008a5017404804229f9c000600801c99001f00807e0465dc001208067450009a0807e086dd0f00016c81980803c0d002524817a080050baaa140822e08053fb00104c838e0805fd50005e880b4082bafb0001208020c1a0200016089a789000024801207ebd00048b754c0003c0811677000fa8800606942c002c0800449025d9c800c0803d2d00446c80820803a630008b880080a9d19700000880461c718400060d13a000020803e0f00fe9c8052024ac800244a63d0008608009050092b4805acebc30000a2f9034005c08092710001dc8058023fc4005008003a1053b848046020c5800260800acf029a0480480806a750018a48046bde7600012c8cbd400500359bc00c60295f0000c0800cb3167b788004049b90002c087e2ef00006880a608001cd05c25c8078080345701ff44833208005514f329882bc15168001fa,
  0x7e990000603e1240032504ca00006219334003c3e84140150ae121c03fa08b1f43000048802c311630001608007c300df8c801a35a9d0002208003fd052d1c803c080011508001850e46550036082bccf000138801408013af00128080220fcc540002073b9800220392f4000608000bf2f42b8800e080302900e42c805e1fe7500138080452b00dda08024702768012e03c46c00760800f0701e4b080b4036b28000208002ef00569c808408007570849ec80ae08001cf009340853208001f324a88480960804859000570802a083a1570000b480360803e2f001710801208001191fba1480b40803dbb0037448012ae54c0001e08006cd0069b4800208000c713e400801c080055d00d90880260879fed000094800422097400a8032ab4011008028bd0b38b4803c32e29400122150980046147e7c003c04e8f400506d129400220811641000480801e,
  0x871cfb0000e480420807087002b988048080625f005148808a92430c0062080b66f00a1f0800c2da8e800a803738800dc8d2970004a080429701704480060804705002050800a08570590002dc803608d570001e02c334002608014751b70888066020194002e2a948000ae45bb5c004e331698004401f60000ae24061401fe03e4c8028c080007f0b5e30801e3202ec0078080030105181c81a005bc8401a40836559000154800a0800053080010f1566490002d3cb44000a8ed2b0003e080319f003094800402b4dc002a4f35a8000ca70040001e08012c1002a84802001d804003c0810639000a9c80f40800ae700e58c822a080166d0039508006660bbc005e083e1e5000228801e1acb5c00149f4a24001605ca48003808011630253788064080049d00a500813a72d6c401b4dbe37c01e2080017f08001b1075a610028,
  0x6a75e400249c3704003a08059d100fa80800c08c344900007881582b760800b401ea300010088f89d0000f0805a0800185be187480621ad638003c080036dbec54080c40802ba5002d4880bc203d4000a00ada000024080139300ed788020ab0b08000a09665400503251cc00f008038d704ae0c84a803bf94008c0802e0300052c8196c5f430000c0c262800800800c830015f88004080018d12f030803c08013811b7ba88014080013300c130804208006d32febec803408042e30015cc80440808aa300765480ac080009d06af2c80180fa1ac00540978b4003e0800599118cd0804867ef20000c080099b0872d8808808000c76592f8800267a1ac003a0d764000623fd2dc00f00487cc005a02981800040800e6b1499a080388f69b0012408003c700dea88356080052f02b6e4803a0801da503d90880ce080686300842c801015f6240078,
  0x1e2c4004a0f5ea0006008009a9023b6080646a1d180024080f751005cd0803e9aef64000a08054e902a780801a021104008e2800005387cf08062088db40022080c6f100022880420800577578bec80a401a1f400dc0810f1b0000e481460eafb801e60801cc901abf480400800cbb055ddc803e080878f000370815c0801a9310c7088060196708007e081c85b00062c813e1100e0002408009f58907588028066d68006c08000e5058830804808007130077a0801208059f5016adc800608049e100da1080d272bc640144064c14011a14b230037a07deb40030dbef44001e0803cc7003a40801608051970005c4806e032858000a0800d4f183a5c80080800a13033f5c801008001c903b28c800c08003b9008b74800c0dc0bc00120612600078080009508000b513d491008008005d1031e10801eaca9d400364883a8001c0e3850002a0800815088e6c8020,
  0xa54d94000c08001cf009e6483fe01ca680078088d4800460809b510063fc8176c4b6e000820800bdd017d848024488724007801caf4004246c9e0005010ff40001208003a1080051700ac3d001018f06c0030080703900af4480560803d7503103080cc080032b0cdd7880be1101e400b610002511014708076b09f1c002608002a10098f88082099534000807e1dc000a080072711829080320815af30001e4804c08042190242f480b00803631015874807802d3d400400806b1100084c80e0730364002a0800d13004b5082f26f2d6c006c0801a4d06645c80300808bfd013c2c8066a46f8800061e5fac00320c1258000a0809a9d00048c80069a1598006208006fd004ba4800652b23800467ed2b4022a08001370689f8820e0824a490010d481506bdccc0008080295d003e3c80306b1dcc0094080011908004d50126fd0050081e97f00014c8010,
  0x1e2b5000900800283024d5080de01be7c015e08000b502e0b880640800b1b139c50813401c8f801628bfe2c016005b3bc0050546134005e08012fd001368810e66179401f41d3c5c002e08003a9006a3880180800e21022ab8800603081c00420800b03a733e8802c08024d7003fb0804e0800551080055700658d006a080122b31a22080180801b41003870802057a31000780802c87002540800684fddc00280800b5d75bdcc80660801a3f0486a880b0081a10100168880060802e25007f8481860803143009fa0820e08005bfbddddc801e137ec8011019191800240444e0014401a8b801b4080110b004ef081b224264400c41e0b4c00187de41c0006081be87000e588018c4e1c800080804a8f000488803a0802db300bfac803214f2f0000408011e70120d8803e080067904faa4800a0801a7b0279a880120806e1700033c801a1604c0002a080004f0a08ac8028,
  0x8000bf27b8a480800ba2e40058019c4400f20809fc700017080240800abd013048810678f47400f2116cf8000c0800dc701d4a0860a9ad454004e03aef0001e01c134000c08004450c28bc8002126818000a041c7c0020084d0b10000c4800622c0b8005e0800b890024fc807209acc8007e0d7ff400600426e400720800b230d64b8801a08039e500058c80160803bad02cc88800608299f300060c80020647a8003014b738009c08003c703013080b4080062f0029f8809008006f13097a8819c08004435903d080320807ba100071c802290f228009e055a4400421a18a8028e02863c00780811c230002fc81d20815e510000a880020931b3f00001480340800c5b01752c8006558ba000020808a770035d4800404e8c400380339140012897a400022080de290079ec800c08020650010d4801a4d12f00004022068003c,
  0x8004ffa3029c800c41193c002c0800f9506cfc48046309498000607f47c0030080079d01c6a4801e284d90000204856c006409f024004e0809fa300f288804a0816411000124801c0806719000294807204ca58001a13cfcc000a61f8f0003208009d902c2cc8004d844f400080802077087a7c80160800335471f78800e020e24001e3d44d00084081737d000b6880460ef8bc019a0800ef92ac8a8808e03d62c00142a2bcc021a2c1a5002d8081bc9b000800807e0804e370019ac802208000df1c8e40804a094f95d00002c80b20800d8101e7f88080083069d000098801609f2f4000853c75c0004080013d0800427025dad00a80bb0bc003e06e2b8001e0801169052394802808006a189d54c803808115a900278c8036080156b00881080340800c95089a1880265fee7c00160800e7d02c0d0801aa4a68c002a080004f089038801608003a101a8d4803c,
  0x80062b074d608026080f13700055c800a2fa600003c287ad8001e08020ab07f5b4800c08214c9000ec4800c08018b900264c802408004cf00678c80540ccc84004e033450006e0c040400120803edb00043080880801c55009a80801208d30c001208000292cdeb8802601a3bc0028080127100488480200800c5f4a83b480460800eb70827d080541583b8009c080018d0357f0806608805c00ce0800b6f01f8f880cc0802fab0344f0805808006bb26b74080180800139010a70809c08000670255a88138046c680116080548f00beb48160080114500a25481c808005bf40debc806608008bd5fc3a080500b248000a8028a9000222561f40014212ef4004808004eb0800509003c4500185930b4002e737cb800560813fed0002e480400800e3500159c804e08012232faea081880801c8d03e6f0806c4d439800060800de5099ff4810001fe0c004a44e1a801f02e06380342,
  0x8111bf004ce08054080163d032ec8807e08009050fbd9c82ba0802593049648800a01a364000e080033b00f90880060559dc004808000e90bf41480400531e4006859618c000402aeac02ae0398f8038e081fba7000b94807a0801bef00c4b8802806c228007a42b1c4001208002e300b3b0802808020c5008e80800c08011c50388f88002029df4001cc8dc840012558048002a0813d930008f480300bedac005a557ee000260807b77006794803401d0c4001e0802417040bf0801e4038b40014022fc4003c0836a0900053c801808004a300f28c804208010731d93e080041ad6a8005a080cd0900018c803621cc1800200801f3906678880ae1b4ab40378085a2403c61bbda001320bcec4005e080222b054b40802a10af7c003e08003f11db5d080f60800371005c1480040801ac90020ac8026084b185000190801208043f900e89c8016,
  0x80028d00792080440801ba7027038800408000830c2550803602235c000c0803cf7004d94801e080006d0b42d080b65e342400703edda4005408005cf0089ac8020080007f08000a38de03d001c03c084008c27166c0088080329900513c80f6080771d00b8b0805408001070540188024d15560003c080024b0ca2d880f806d32800d811c918008a0803b2d025e34803a22efc000260801c27074294802474176c002ed50cf0006c067b480032cd5f1c00280802149019ee4809001fdac00600800c952f2c748078094028700000c80b6092588d00002880a00800517176cb8803008020c3000d088096080010104449c83c212bfd8001623a41400ba080399b006ee8802a080006717d2348084047cdc0008cf24d4003c0809af70036ec803005a61c004889e39c001c0800049080006d03c98500480800cb502da14800e0805dfd0025a08060080041900eba08048081430b002a708058,
  0xa73160001278068400060801127002070800608033b90023048006a3c2a8003c0ca9e000200800a4904f8e0801c08235bd000168805a081d49100021c8066260238008033afb8000408005fb006d20805a08029d50ca28480440801d5d007744806a3c1650009820206000be0805da3001af480f80805707001d8481d808004bd01c1c4800e080a70f00b3488046080658f0049bc803c1a109c00080800ef911ddf48046080044f04aef8807a09f97c00300802da1000f4c803a259680011a0800a21124b9c80da08000c50800167085c7904aa84bec4000a0a2570003862674000700800d0351b1608006080246705bf14800e032d28004208013930065b48010080017b08001c11111d500180806ebf00338480b4070cd4000608007ed03a7708032528ae4004e08000b31a68d0803408024b50320b88056124abc005a0802965000c5882325e2aec005a0807b1d001a70806e7e932c000a,
  0x5249c40032080037300e860814a0801297079ffc80ac8e8f3c00500816a890012d4801c0803fdd001254804207dc280038097a68002a526cc4005807f5e400201797340046099bb800620802635005d5c80040759240036080541302046080360802f57000c3c80b00677ec00227582b0048e1406bc023e08001c10161b8807e081e4f300044480d40801f7b10ab9480360a2068002e080136d000f3c80260ba280002e08075f50041c4801e0803f41003b58800e0801505031c84800cd20d8400160804faf000be880ba06369c00020a0730000a080cbc30025bc805008ee31b000014804e7ac84000460b66dc002c08055a900066481ce08001fd08009250083c101c8081131d000af084b008074dd001db08054347228000608822130000dc800408003e50095dc805a0800727018a20803807eb300066080063d080084100335d00884a9b8c00b4730e540006,
  0x2cb680002a08003df03ad0480f02e1f9401d408011c50325a480ec14150c036008107a500021480480800295043904801e089bc0001e080cd490044fc80462c1f780012087864003e0803d910287f88018772528005a0800d01020fcc810208046c701d7d0801009641a900003081d60800c25002a748040080804b00ba0c801208000b3080026b0ead810014056c48000408745000300803a15000630805a081a30f000414800c0806bdb0011348062060f200076080b32700aa64812603eb3802707b18d8002a036894005408015c5000c0c81287fc7cc00360806ae70036d08022080010d05aad480020800755017c7880fc0eb510000608004eb2544d48088090d04d00002480140804bdf0386548010100002f08000533732b500200b78bc000608558ef0002e0803c0802ec103fc08802208007b5090aa4800802d26c0096b13b6802da090f2402a20802cb7006eb080a8082cfb10000e0802e,
  0xc066c02ee03148800a20887df900005480188e086c002c0800283099ea4807eb87a800048082a187000af0803c0378e8002a080074502ca94800c0807d630004948036080efb30025a080061df98c00060d81a8001608005db020e44800c0801697011784800808ca999000034806a080742d0016e0806801fcf0002a02e4e400242e00cc009456e5e400660801b9106360081ca080775d0014e4841208000531070e8803008f5f800d472cf4000b2263dfc003e0806f0d0029e0801c080655f000588803208047a5004234802a08002817148f080660801ee30f7a5480642b581c00600805bfd002a5480380745e4008a1edb0800de080141b00400480ae0803e57050180802e193a6400060800f5313b258800c08005c91ab200803c080010f121db88060080006b1560d8802a084d38d00003c80900855c1b00009c804e080021d388158808408110410037b08008080009d08000d3029f610010,
  0x3e1680004608088910023948026a305e80016024084003c0d6d6403fc16adcc00d208aa0b1000048804402daa00064080044f15c5e88026081b05900131c805208001a30d3338801e0802eeb003534806e0801aab0351b08030020f50003407e108003c0800b51006090801801b360006205d4c4001c086f4c00e408036af0004bc80aa5dd178016863c2680052080277f030e1c800e1b3598000410e7b0001a022954008808000c5080040f0218f50002080e4e9003a88807605afb4013a08020330066c8818a080059f30c6fc807407dd04005e0ebe90001a0800ad90016b480720800d3f0019a880be25c644003e08005e700fc80802a11546c0070208aac003608762ef000060802a0242ac00481d4654003eac2f80003a073fa4011414bc7402ac44fcac005005f7d4003c080ed2f000c5c8028,
  0x8c47f900003880640801da51564808182080fb4d00355c805a080011b01083881980c774800340801f4b0013b0800e106d5c0018961d4400342a6ffc000e0800827005b60806a1376940036022e600086080beb500784c80d80fd85c03be20740800300802659064a28800e0801bef0c3f2c802e01b7b0005a080890b0013ec803e11bae000160800edb019d048006490728003026dca80036101cac006e080042d00380082a008008051682c08010107ca00072084b053000234802c05d3140070080045500ae2480bc2b5d940010b93cf4004a030488001008003d74735988012080a6df00090c8008080064904d65c806c080006723124480d20fb46800f00da338025c080051b006b1080063eecbc005a0800d5504b330802a080048b0de2c4803c080065b006c84802a2ce7d000a8032640000e086ea1100002c800604c2e8000c,
  0x214a40001a88247c005a08008e10044c880362af2b40004080812f00087c806c10458c00483adfac00500800223009b848010107574001e033a80000e088da6900012480160807d39001d588012d889c400fc0800c730017f4805a08038cf000408803001b438005a0802441008d0c817a080006711f3a0835c08003d70057588130080913d000a0880320800e5d00139480360800251013b88803c08011a70c9800811a081681300148c800c4b0c5c00587115c40008082ff6500016c804807f33c000a08004bd130470811a0809151000444802a1a0c280030081732d001188814c19a27000100800277020850805a050d0c001e0d9bc0000c1dcfe8002008030a900065881260804d6b00499c807208031ed012938822c02cfa000f00800eb90ad400805602cb54008808000c103708c8032080dcb70042e0800a0802fcf003e1c8048080134304b4a4806c019f14000e,
  0xae9ccc001a0800a39001ec880520a2f840008020a94001802d3f4007c8f7534009c16fa4c00500804faf015fac80420800af302e040823408ee38018408000df14049081880f5ec000463ff41400240800161011bd4802a5f8b18003c080024b0071a08050080a0bd004d0081e6080266f0008e480ea080011b04dfe0808808001b18c445080f60800eed305ea4800608004490becf8802603ae74004646ae80000c08a7c8000202381c0084a4e06c00c6081eb390001308012070a440072080221b013c48801008006a31250e880680803fd301553880a072b62800360c3e6400900809eb300b03482cc080eb810002cc82640800b2d2c12bc80040800f17032f7c806e0802cb3001d1880b40800907003220812c4651d8000a0832bcd00024c8062080028301ed108064083b2c90003d8803c4c50f0000608003290945e4804815d25400180312b40072,
  0x8a946900006480ca08164170008a082c4048a080194b5a7b0000a08002570506c4802c098b96b00001c803c080dd890078d480460800647006d80802c082647d00009880280ad718022408001a54cda10805208012730025d4804e274a70002c0408b800180cd228002a25042c003a0804f75000c00807835e2f00014729128003c0eedf0000c08065e300b248800a02c844001201e060002cd504b800de080b4bf00354480460800065257280c00e0800a49002894800c34d47400281000017080001d1bbebd00729ec658002c04cac00096ca2e9c0304080ecb9001914818e2a455001965412cc00260902a5b000038801201a98c003a08005cb006060802017dc200078080018d00a730805e1867d4006011fa6c00320800f0d010db0800a080083f02d30c802608037d5003af08004080013901ae08801a036bfc008208007453abb708042,
  0x7284000140589d8000c0818afd000280800a0804d59009f24803e669850008a25a6fc00280201fc0140080009708001390b8665005a08024410e9c78800a08017d50248c4801e0802f29001248801408000bf080022d01676100b2080448f04baec8084081321f0008ac818625a7d8014a0800dbd001a7c824e08786790000288018080276b08eec880460362c40080080205f061d54800a08003a9044c888014a655c000060803ec5000854803cc281540028b5ebc4001e0f03f0001e02b8240014031fe4000408004432c5c1480f20805b49005ae0822e3f83b40088519d4401821878d001509e20f0008a080436900362c805e08005f3645300800c080b9510002e8808008222370008f8805208001af126684800e0802011050ea8802809f3d8002008001371754f88004082356f0001b0803008008db04827080a201b834004e8234100128547000002808005c9621390803e,
  0x10543401e60800bdd013e70804602a60c00080bcabc002208006a30061b0818c080010109cf7880b602cac401ce0bd23000ca080e8e5002f7c800e080241709ee608028266e50001a67e20c001c30203400020802905022ae0800a080438b02d23480620824403000d58804c0800107816cf08036aaecbc00780800b3f55df04803c1fba5c00380800287006bb4807008001010137f4806608005297197008020080215b0c8cc0803a08a8cd1000024801a0847aa7000128811217c004055a0800ffd039740801235aaac00540803d73051df4808208069f7001fb0803801e5000064057378001e76e9cc00487cf89c00de211ad000180821c83000180804a253d3c00120800233020968807608004cf062514801e08003b901fb608006080269b037cec801401cf3c00424aee08000c050ef0000c024058004e0805639003ac48012b51d28001c,
  0x80017501354c801c08074150002ac800e2b48d8000a080fbb1000a2c8056080042d080049300cb79039039d168006c2607b000480800b9b8984608016080003d03eba48012080017b01ec308018080013d0151e080500800ed5003d00807c08060bb00aa88800e4925e40010029b7400500b1aac004608001e74c0ce0804203936c006026802c00780803d0d00263480720800a3902b33881dc0804bb501e9b0816c08080230003d8804e080321d00063c808a0384780002595244004808213f1000a7c80600800101c94c948076021558007ab00e64040895b57c002a08008710079f0801c0800761006eb8803c080004906e700805c3a821800f00800a63251708802e12951c00180c981c0036040cb000180276c0000c4dbd8800300579a8003e0801eef006d3c808a0843e670003b8802e080078d0cbb14800c080017f08001a311961d004a080224f001e7080cc080009779b1b8807e,
  0x8003df0d2564804e0800a4900af68802a0802443002544801e080051b2efc98803e02248c00ac84f26401c208004430065708026405bec0076087982f000078800c01e720003008000951975808062082b53b0001b4801e0800611006e80809c080049dc1466880180801d3f006b988024080156507301080940804bcb007158817c080015b08002570359f103760802291011034816408002e3005d1c81c60a85100048146220005408027af01f0f8800e0634540028080041b055824800e09e4dc3000010800c080179f096f38804604ef9c005a1b27d8006c080b58d000180800c8bae6800920801675002f6c801208000710c3b6080064968740040080031313a88c8032080485501f1508006220afc00dc2de304026049023401f20ae9980054097656d000020804c2a406800140290e0000a845bd4002654170000460800db70044f4801808004250374dc803008002e33bf13c8014,
  0x800bfb00b2a483ea125028000e0b2394005401a8ac001e87de68003c027760001e61f8a4003008004450995fc800a7ef450008c14a93801380741b801720804db3001ecc801e1f684800420cefc4002c0336f400108b3b5400aa07a5d80022080283d001adc808c438cdc0012022678007c2022c0009008018350098a080422baa3c02f67f787001f202551c004808004cf00511c803a08004b10416b88026080109306fd94801e04fcc0006a080013d02c184805408003d132693480143551a4004caae5b400240d6efc000c0343ec00420834da1000060804a090043f000034801c08000a30a28dc8008058544002a080024b0096508052080263f001044802608591b30002808004295008001e2a98ac01c2024d0801d40887d00152080011b016cc48054080158f0074ec8088,
  0xd25ac000608174010001208054082afbf0002b88042080a00d002f048018899fac00507f9484000608000e908001b1046d79001e071a8c00180802225006de4801208028610b5dd880040800d2b00e400801803de900038bc3aa000ae0f88dc01080803cdd00c19c80584383fc006808026f5003d648030080025f01bb6c801e084e1df00026880120800419004a9c80182e5e24002208002a5093240800e20a10400e4080071302ee648030089c4400360801cc9013fd0806426c2980032080247f00a4e4811804f7dc01ac341764014e0802d3b001440802c04a9c8003434b480035c080128f0113c8802202b3bc006e08167270001788018083478100080880161a555400180812c2f000534807408003b900c56c800c08227dd00069480ac08044170262ec801208b83db000060801a0805c89001ccc80540b07c4000a08020b9001110805608024cb087e5c80a6083af150000a880c6,
  0xbc1bec005292b008002608016e5000d04800c080065b00247c805208021dd00ea30800208039bb00352c8024080085d002a44801803d9e40028060534002c739afc006608021730033408070526860001408091f3001d4880760800c83002184800818b4ac005a08000a70155488022080263b0047ac8012388ce0002a0801d99003e04808a0826fb9000528845021934800120800cf1013a048002046f90002408011a70204b880340cd7400060080048b04098081fe04ff2c014c0800e09003c1480220804d05016d588038405cb8001e2d044c000a0809de7000258803208023f901aa2c804e1143f800820a461c300000c8038080160f00255480120801b7f02dbb080880213c0006e28a75c007e0806a75000ea880280803ebf000fd8806e0c48edf00000480ae0212e0006607162400dc08003c719a15481a4085c41100003c80480800107016a4cc1ce080153d001728831e,
  0x5a954003608009a3003738800c0804ed1000900801e022a6400060800185744618804410000b5082ed0801e0813f69000a1c80a60804c0f0024a880600800167878b388026080021d80c0a4802408000ef08004090240ad0010024f54000c08009f50030b480600800d2112ba54802428ef3c00800251b4004c080089b090b04814c08001fd080037701421d00120f1fc0001e066ed400520800a39001c2082a20800c6d00e22480d2259288005e080158f00596482ee3ca62000385ac430001208396ad00040c8082053988008a0800eb70012fc806649fed8003e0915d8d000044808209401f10000188038080bc23001478801c0fa2c0005008261df0001a0800c0800259056d3880ac08579f7000150807e0800751032d6c803e4b4bc8001c080080507a40080140806857000a1880840a11d0000a080101f014334812208000e503ba8880040d5db000a408019cf0324e880480800355007be883dc08024a1002be08302,
  0x80038b08004fd00bb8100a2080b7a9000d8c83c6080028d4e513080200854329000050800408035bf000558808c178ed0001c08002ef05c0b8803208fce3500001c80880804bb50004d4802c08032a7003c048010080056508008e9002e4500020801d7b001e288018899588002808a2e69000018800805cf78003008195790011f881980b24dd300000881c2080c2cf00587c80a62caf78002408000e902da50800e0801183000e84804608d4d5b00001880ce0801b6b0037dc8082080015d08001fd01ed99012e08020e707016c811a080071f07c5e88064ba09300050087d69b000070805e1ea20c00ae08186830005b8800208292b700041c80060803a1f057b9880300804087003628801e0800c0b00592c8088083e033000054809024c7ec00060803d3701a0d0801e080e0350006848006080058f022e48804e08000df08000e31480750056082c933000620812c0801069003ab881320aa4ec02e80801a870068b48078080007f056f24824c08091bd0023fc802e082aa57000090803608011a71a99348060,
  0x80138b003e34800208134ff0003e88018080019100b468802420d500006c08005a70052288024a800e0009680a97c006408002f502220c801e080055d00d350803c2186e8000e377b7c004808012b53ad644803008004094ccbbc801608015c5009600812c08000c7145ed8804a08145f300045480b20803ab7000d50803812604000f0080577d01af608196080001d158acc802636f968005803103801888f6a5800cab127840026080399b0268e8804208ce75b0000348054080166d0014448286080202d0124b080181aade0003e081fa39000314803a43d7f0000807c7e0001e14722400280801b370eeaac80140731cc007615d5c00002a61b3400163facb000500a63fc9000010808808029ab07a6a080320804429026c5480f40804bdd000e94817a08010c102f3a0813808000a35548b0806208188b9001b44808e5fe770000208522bb00004c805a0477c8004c,
  0x8000178f01e4801408001cf3984dc805a080bcab0003c880a209fe8c003c083313100007c813608005cb002e8080120676a400ce100001da7084080be210dec00866acdc801a4071d5000c60801af300193c80040807ea7000cfc813e08014b7000ba080121e855c008608157b70019d080465d7fbc0014073b1c00820800e9b06c7088068080e6ad001138800c08008411dcbd08076896154004208004cd00a26080fe047f24001e0804e2b02d6f8802a08000470d3b1c8124054504002403c324006008008bf0043d4801e088406d00004880c808016c3085fb8802e080050309036c806808b33c00b808004fd00d104849e080017b01d6a0816a02c56c001019a25c00200a265c004e0800af33905b08040b934900008035d40006c080335b016ce88036438f5c0012085a34f0000288030080115f005d58802208aec49000024802007f91c005808087a100117c8024,
  0x20dadc006630a450006008008db0130f080069bb9240006069a28004601b06c0008066a84001839d034002e8ba0d000b008125d7000a10814e08042cb0067bc819432af74011a08885800940903f002540800e8f26d4a881d20803a7900933c80440801297088a2480100800a7f00321c8024069234007e08022e10fd5488014080d289004330804e06903400a204d35000780800095136a00800a1be784002a0981e59000018805a0807c1b0003548044b02c3c000a08028750055c88020081f0d50008f8800a08001bb014cac809e0801e3d0007a8828803e33802d408006d9024c0081920803bf501bb94801408033f10007b4802828c94400360803635012f78803609be4400a20800c6100c5b8802446aa00018608003a108004c700774d004833366c00380802a5500130c8006082344d0000e8800a069984000e062348001e080bff300014c807c,
  0x8008f52f18cc81c22360680276080103f00853482fa10cf28004806c8a8000a0807d4d013d64800632c4180018080075103e928800608013ed00173480260803c850040c080360dcfcc002a082296d00010080a8d46ff0001601e5940008080a3790005cc8006098608007008040eb042e2880120d227c00720532800030080013d21552080181c65f0003c08ca2a700001880360862d400480801a5100387c8068074e0c00100888a1100003c808a066f4800201ed7c8000a08406b700003c806ca4cd6c0066080006b080009744d18101263c801c0420080e7fb00021c81c205ca300050d4ee50001e31c004005208dd500026c2e354001208048ef006c80805408c7d2900003880100801615000d68804a19e104000a080004903b19080964fbd7400440801ce109f6dc803a5eedc8009009565f900001880081df2b8001e,
  0x81be65001c04800ac3bc88001a76990c009408a323d000024800c081082300213c80fe34d8a80010080006d080009d025db90036080a88f00020480200c9cd4004608002e318c180801202312400540a7f34001a0800577974a8080221fd724009e11e90000221d56ec0078891e7c05a0cd46c401ee026fb0000c080468d0007a8800a100003baba98c80660740880044a51e50002a08d62d300004c80120834dcb0004d8800c60c260001e0c7f2e1000004800c053c9c002e081458d0000f08086081e6370012c4801c1e482400323eead8007608020b90327e4800c0e25b4002a0e37f0004e080050b021e4c80b625c138003a083d3130000cc80080819237000604802a2711b000ba08005ab256f9c80060864500018080642700a9a080a60803f9100054c803008120a90007a480f201a390003c7e11f800424423ac003c,
  0x803ee7028288801869a7c8004c080102b00a1d0801aafaf1400e8080efb30035f48212088b61500005880ee01d31c0030080005305403c802a0800e59146ce8808603a67c0006080020901b3a0801808000e508002d70617310040080031300dad08066ade74c00aa08663fb00019080e808133690009008042080341300156c814c3674140054080080f07378480b80806a4b00323480145acf6400ea1e2950008e052adc0042080af33002df081106a9310009608006173ad20482880800c2f009074805a2d96a0002a0804be90010fc8046080486b018b40803c0802531001de88066096ce5900000c8042205c380012080327b00ea6c80142883ac005a08148f3000dd880100800df3001a28802408001c925e9f0801808ed32b00006080781d04f0028a0802f45003be483a2acf8680088080061701ee888008080356f002b58802408eb5000420809a1300035c80160816033000180808c08043270114f88006,
  0x2053c000c0801d7d0021ac801c080c5fb00014480142ac73c00d2260f80006a0801ac919d5ec817c089ceef00001c805a0800067080016f060101047a08028df00b57c803a0800943001e4880740800e5d0010d0804c07c998000c191a00003e1fc57c00820481800012529ca40044593e7c0082080007f0dc23080a22a6894002608f84000400801e2b0492c0801808230e9000210805404baf80050080358d01368880280800d7902cd78801e02ea640044b6e8ec001c080277f03c09c806e03b36000b4cb9b880018080063d02ecd8800a093aec00a803bde4000c08002cf08002e700ae85004e08016d3001b30804808017f30070e08014922cb8024608001b700e6748358080003b040efc8066b27c700024086c5290001f8801e072aa4007209d2a800301225c8005001e5c8003ca93f30005808000710937e080420814cfb0001d48032,
  0x8fdbf8001601b75c00ba07d14800b608143c900049c809a082ae8f000a98808a04629c00264c14b80070084c5df00022881be0800d852b7a7483d02f71d4006207e05800062f690c0024081fb0b00007c801ca91d6c00a8080020b08002a100c59500185866d40038437efc00580802dd306c5f48096080059f004e008038091362f000010803a08000d305b38c80c00802f5708e584800608004e12eb3f08014080bc33003958804608eddc000c0803e4100176480560640a800240809ce9000d30808a0403dc01200804417050ce480480a0dec00ee047c7003600a1b5001d40d67e80008277dd8004017b9c8001408055970022d0803c0804dfb00e0a8805a0800305056ad4804c080052757fc9c80023b9068005a330b8c001c0801dd705d80480c8083bb7500017c8034080006740b54c80e408001b100f03c803c08005d510110c80de08236470003188056,
  0x4130c0006c081cbfd0001288046080f88d00033c80b408007f7b7a824800c0abedc010447d48403e2080013301587083ec0a1c51b000008800608069b500052c8030067d44000c08085d300301c808858659c003208000f108008bd011bc1002a08031b100070c801609b340003601b5f40048080db730001a4800e116588002208fe8c00360e6448001e0806c9100060c807a08012b30050f880dc0243f000080801a6b06410080243d81d8000c9bd3e0000c0820f0900074880940800829170ca087ca083ef4500019481000800f4d27962480020a04be3000008800a08160730000cc80020800e172c9270802e0802f11010dc4802a080020b02f700802402d6d8005a080112d0015e48002080000d190000800a2f86a400020803b5f00efc8800a080848b0002f4801408007db034ebc804208044bd00171880460a655a900000c800c08007cf00c33c801419d624001808003cb039cd4804e080ca4b0008f0806c,
  0x8008bd00ae188014080003b08001e770a001002e04b09c0746483c080004089ca9100003080360800d7972cc548024080b983001134801807242c001408053f30096ac80100800115080014b02f25d000e08ee98000c9f6190001208001f7048b14802ac0b4f80018cae398003c08039b302b550809c08039250061a8801806cc98004c601cb0002a080ad450001bc800c01e1bc001e13b3a8003608024b501f7dc803e0800125191900801e0b4adc000c08044ad001c6480580800e1d16a454803c084e7310000b480bca591ac024402e2e400a20803e87003fc084329a3644012c080011909dc148056020e1800180802f2703db688030085643d0000588058080392901303880320800a850027ec803a0802135001140802c0825505000068805a01d1f4004298e15000160805219003624802a4aa9f0004408012710fa9d8802a020efc001c6e5f14000c080fe690012548062,
  0x828504000608012311641308014adb6780174106880001c080e66300016880020800fe9011c0c803403c51c000e08054df000740806608008830e3e048012216d70005e080a723000a2c8038080349700112c801e0801e2500b9a8804864cdc800161613ac000c085f18900015c8008037dcc00760bf388010e0ced2402dc19e384000c080057705e44c80b45ba54403300800337015c0c807208001510c900080bc2240f80048082e4350002688012080082141d6a4801c0cb5d400084710640024a8c55c0006070058013608500930001a4801e0802fc308ccd08008022480002a0807aa101520c802a08cba670000588012080015d00a49c802a0800773006f20803a025b0c0018540ffc001a080017500d8b8c0c67dc3ec005a0823e27000778805213b21c024691e228000608007cd011ab4800e08024a1000b308042722cec0022,
  0x8038dd0004f8803010e438001e06d3bc003e08033c101ca00802801bff0008008004c70070d08028080025902ac60815e1d6c6c005a080644f0172f0807c0800017080013312e53900560800841a1bf6c8072080467b04d0c880224c3794003e0af7f8001c080136715933080a40a4d94f000008801009e9b8011402e020018c08001151d84b881e815bac80144080020b235a9080300805e8b0117b08034080c911000b8880384fe4d8000455251000200627b000f4118a58002a08000c72a26dc80080fbf44008803d44c005008009a90173148010023d840084081de15000cfc80320800239080025f0453e90030021598003a0e8614002c0800c2f002eb480a608ab3eb00009080c2156bcc026208073e7000a0884e0058ae800200819d29000e98802a0800df302f0fc80040b154c00380800f250017bc80220800ed5001d5880500e4418001808009d9631d388016,
  0x4666c001e041bf0000c0803f79011798801c080006d0252c080240457f8000e0804f3f02897c804e0801307001540804e52478c000aa8ef70003c042528008408009c7017d9080680806443006ec080f40800a5720b4e8817c0ba260017e08026ef00821481b8083f7f9000334822e020248007208005ab14687c801e073468006a13f5cc0056080119b19ed8880180a872af000008806a0800e5d008bbc805a0803217001bc08030080030108bda0803c080059303d6c8806208c355900001480520b43000024bfad08000c0808db50005a080120dcaf4003c447e7c0054081273900096c801401e50c02085c91b400bc081b27b000d8482922e564802722ab84c0090a990e400102c9a3c006e0967b8000a0801073024e4c80800825fd90001ac80660807bb30142e8801208007e1001fe48082b07d80000208c394f000074806a2e4e380048,
  0x80119b0033cc806608001d3009dc880607578d805f45a2b50002408016db2258288068080083300299880460328ec001a08026690006c88084086292d000050805e0803f8b003294806235bdb0002ab0acbc000a0800e4b006a98801a084886500035c8054080059f0048ec804cb4468c000208000a708003d703bc51001c0dea08007227fbc40026083a0270000f8807e0227fc002801cc5c004208034af05a10880264a0d8c003c080083f0046248120080f2b90007e4812c0800dd300265c839c099224031e08007450fa798802e0830af3000054802a080003d05f5c8c05a413d54004e080a1ad0026b88042046be4000608000530c8f28802a024b4c0042081ff1b00084080320802c0900e1d480220800dcd002ef8800cb87580001e0800269084234800804c7a4001c080352d02fbd4800e7e2c20000a0814b4b0013bc8012092ffd100001880202980b8001c0500d00032,
  0x8cc490003c1c4f58006605e50c001e080009d069630804e0801e010e60dc80200806f2f00c5a4806c6bc61400220803ed7004548802c11db60003403ce880026d7104c00824266d80068191548002a17f74c004e0806a9100dee8800aa4567400300800fa7025a948012080013d04e4b080182f36a000b00801ecb000980802a20204c001e0801a93055550803a12066c00d208050830048d882b2080279d001ac4834e087f1b7000138802408002dd062bb08050080e4b5000f5080d0095e50000e080003d462e9c802a01ad20003c083e0ff000088804e0477440046094ec000920ba634005208020c3064b1880020801d35000904804806d604002408001cd01d89480b808022390c4b0c80060673e000200b92a000060800685018e2c805408141af000614806cd89c440120080047f7b8d7c819e0806d4f002798801c08000174b01e0c01e,
  0x35dfc000e0800abd0015708070080021d0074d0801e08007cf4c7e74806008002c5891354800208037f7022570802a080635f000d4c80420800061029018803c5ede4000be0c867c006817083400280801b4f005304800e081f2dd0003b883040800b6502328082f00ea6e00282936d3c002208033d3042618801808024dd0567d880140804d9500dd00800605488c0010023d54000808004fdb16b84806a0800f473032d0802008001250cb110809608016a920158480121ad86000b409d72f30000088016128784000e0ab9d000460e9ae40006080c1db007c38800c03c6000050030ce000580808dd900cb70802a0800337a8b76c8084080b9ef0001bc800869b29c004208002950800527011ec10064c1cf08003e080206501f87480cabc155800140806fb50087408010091f20002a82ccec00020821c95000128867806cc3800060800a990b41c4800a08004cf281e688024,
  0x80238f0014c080a205f1f4002a0f30b800100800bfb02fcb880381ab838005803ef2800f202495c0102146f8001ba269c040086180003508ba008028033ff000202a0fd0006c04e088001608be0c044494059c002608012971914288028085a44b00016880a8b17cf8001a0800175032a1c80240b4fdc000a1b61380008092d98009c0fd6a00046d46d6c00420f5910001202acb4005409e3940048082b90f000234804408046cf0337cc801018f2940038025a0c003a0802485010a2880081db708003607ea34001001c9bc0014791fe400ea272710043608006ad080076d002cdd005045d334011877f10c00bc080009d1aeb0480ee0d7d000108080396b004ef0801a08007db00289480c41e51240006a88388003c0800e711707f0800204b4cc0010,
  0x80221b00a800803008013c300b0a0805c0800059246298807c080120d0014d08048033ae00030149d0000d8080051b009210801a080425301c304801c080694f00032480180817275000414822e0317b800300800265263148819e093518b00000c800892219c01c2087978f00011880ca0806d7b00759c809201e3d000067f18e4001e0f0458006a080199302394c808a080d34b000240802c08b8585000038803c6e153000340800445033258803077a5e800ce08099ad0002d48046080458f00108081c80f4b90007204206c006e209fb000dcab81d8009001a958001e056b7403f026dedc004e08ca60001467bde80006080708d001154802408004190047548012080042500a900800408007bb2cd4c8802a0872d1900015c80740800089080013701a3250012080de0b0062a880360800b6f00308c805225dce8001802f178007a87823c00040800287030a14800e,
  0x80201d000abc804e027f0000140801d4b19b458807e08002f90128ec809004f25c008a08003f50fa43880300b2c14f000008803402e860000e0c10a5b00000480546a5dcc00be0805d79000de0818c08038c90412c8801a0800161080044301106d00120d5770001e019d3c001825ae1c000a080d549000570808c0a74e3d00000880341ea2f0008c03a8f80024081de79000230800c104ab8003a08002b318d56c80aa569690000c080260b032068804201cd9c00a0080440b026c1c80500685dc000404e99c0044082b85300008c808a0802f09000a30811a4bed9403f62bd2f0003c08011e7042cb8804008003d7132768801818bad8008a08001670ea90c80860429b8005e0865bc0002080539f000938805210003e5026b14800cc51eac017006e0440006080152b001600802e03132c002605ed38002408009050061f0806408002c50070688024,
  0x338f000126fad24000408026ad0e15f4801208002bd04d040801208005bf2068a480140376f400ac01da0c00200800577007a9c801e50bee00010080268f01c98080440800d3d0092a8802e081e8590004d480440363c4019c106c5c00680dbb9c00fa0821c310001f880a408009f5003f1083f46a25580006080047f004fec803e02bd60001c1b0be8026083fd580040081192f000ee880242d4da0001a08004450047b480060801529000fa080940800833005ad8801a08268ed0000ac80280801c2704820480423482d000508093f000c01976f001422912dc00320a4299f0000088046168b1c0014031ea4003a080d117000600807e080688700150c80020801349001900800c4c0688003408000c70800335060781001a10e80c003a0800fa1397f08816e024d1400c608003050158d081aa0892363000084802cc645f400e404ba640130,
  0x2e46e8007812d57800d208004a30f329480c83dc9cc00340800ffb01d04c802008015f7003acc804219c078005401bf2000e40805fb3017f988030a23cc8009a4ad23400320288e0004c79c4b8005408006f73ceca0803004704000500e75e003040826ab90000a8802a0804b77000984804405810c001c07c25400444226bc011e0801b2f04fd40800837f330000a05a93c007aa419b8001c080017b10d670807a081d50300131c80b82fc4e400184e3aec000808b6699000014801e08021350c7f10803c27e0980118706ea800e0b8a0f8000a08008a501a814800e0d29f8001801b1a8003a0d96d4009604e22800960297fc064a0909b35000028808e419b2c000203e7e8005820b428003e080024b018f9480400800f5300356480060e9e50006212bfcc001e,
  0x344ec004c08003fd04df04804a0800859002bf0802a08004e1036344807c080259300b9f483387065a401360801e2b002e3880ea08085db00039c80b454563400120801c09197aa8800e9f610c00180806ccb00097c809c08d088500001c80305d66bc00120326e0003008001df01c30080480800aab058ed080f40801fff0142688008140728001e085946500004c8012050c080064080eaf5005730800e0801a7d0d6eec800608002d70e2388806408002657f7a60802608482050001b4801808021a1004994804e1a77280018142b3800a61b83340252b41758004223319c02be16ca280002d9c054004c021b4c0012080019901cf38809c089e0330000308054080628d002538802c12aaf001f20801d8701c0fc800a080063d00886880680805cc9000608802808058b501f9f8802c049b40000c3ba5d800300c213800e8080835d00241880260c7ea4000a,
  0x8000c508001d3065db10030d8b11000160caecc000e0802359000b988090a98ae80144080ed410012808282080cb0500011c8096085150001c08001993a660880300305e8003636456c0030080645d004c5c804e0800089080015b080071002c0800e1d2f52b88024a01270001e0800827076f34808208016550b77508030080017f1c191080ccbbbd38006c0800059080008bbc0ca1404e25b9fc0074080019100c95c807e08000710800445090a61009a080004f08005110694450164026c1400c00a1f9c00f627009800220800139023ebc801e0808cb1000228804e08003730238d4806640a85000b6022ff40376705a0800960800e351d8d6480260801fa501f7008028080299b079b9080020a4ccc00667896200034046008002c080020900dba080c408031ff003a6880140345b000d00801fb50046b0810209f89400020811d830006e8802a0801d7b00077c802814e83c027c3ba9840008,
  0x80009d70acec8018080b6870014fc80420f56e000541e8c68002808016eb00b0288008164758003c082b153000520800c080c2bd0047f8805a02c26c000608424bd0002f880040800d13001740801e01fa9400680806a3d00070c807208003df080049300fdd100d00828e2f000e1080aa08001fd02fd8c80f4bc35ec0080027c640024019f840006080383502e8e0800a06e7cc010a0815451000f2880360800c0b01af0c8010086c5db00003c808006a64c002208049030004f8801408115010008808094080098f007d2880960800cf702dce48008080077305cda480421f008802620802e9d001e2480ae05d888002a0807c4900030c806608000610800083205e790056085529b0002b48090080da1500061c8016080312705916080440800b890015f885e608001fd1c563c80120800745022a88801e0801613008124801208003a12c584880140800a3d0066208010034d400014cb61680012292fe4000a1c01a00008,
  0xdbf624008c0d4da4000460a59c001e0802ac5000b58803205152400460801223005bf880380b40f800b8080149900dcf8829a49fb54021e080016701934880b40800469037eb0801c023508001a08016e1000e3c8058083e5e1000234800c08137050002f4800e080ab890032c0814e0803f7d00ee4480c606ad8800300f0198001a16055c002408004d504a77c80d008002517f95fc80560812eed000b50801e08018df12616c800a0c43e0008c080064d1f8c98801c01abb0003208069bb01a15c801e0802051009ad080f608a118900001c801808008410b35cc80a810d114003a01fc50010408020e70027e8805e0251dc0140140fec00520ad6b8008a05949c026a76980000080803c4f005950802280c81400380812b1100028c83760800c89535ef0809c0861ff1000078801e020db4004408028ed05483c80100800a990048b4806e4e8db80042,
  0x8f18f0004c08010f1002a18801e0800047080008b03df45004a44a48800100800e3545aa58801408002d7d02b2081241aba5800a40b8ff0004e1b10cc0030095eac002a08236030005c080c00e4bc000d00825cfd0007e080140badb80016080032900863480a44a3d74006a204ab0006c10f6680026267ba400400800a310590ac801a080026900a0288046047e8c004e080efe9005e50802c080105100a5f880120800ae50080fc8036051b78009004fe58000a200244032a08ab4002de01b8cc012c082a2c50001e4801608000f1070680801a08209c30002e480040800449038d6c80120800053080014b152d61004e1b4fa4002603e548016e11f98c000408170d500045c801408030a900109c801015b0dc003608002c501bea08002637d9c00340e439c00080cb3540052556080004e25f7c400a40531f40004,
  0x800aab0079a880040801ca3009570801218cedc0030aa87c4005a1dc7d8000c08009a933c2a08014100004308000ad073ac9003c08006ad718180805408003fb00f8c880940803fbf0003f080ce08018f5038d648192080ddbf0007d08156080ebb70046cc801c08000d3014ab480ae0800fa703a65080420811e9900120c804a08043a50008a88504080793900341080100800067048630801208001a515483c8038137594007c028a1c0030471e7c004e08095b70004c8803e04e0ac00460e4a200018080c37f000b1080260850d850001e4800a080035f0e6e50802a6a64c4003c080102b005d3c804402729c015c09fe5c00a003942c00181414bc0042022fb000263373e400284d28b4001a14f1800004080ddcf0012d8804a080006d04d9d4801e08021950009f8808a08167cf00152c80227f7130040e082a52d00018c83960800577013f3880140e7c200022019d940026,
  0x1eaf8000601d274006608006231fdd30803008e4100014080016f03447880040800c9d001bc0804213ba5c002c0881c0100001c80b41fd96c00ba080186700314880de0804fd901870481e02090a4001e030f70000408004090565c88018082142d0001c8800c080000b08000b5910501006808049b50062b0804611bac4009c08010a30030fc802a0800517002e38800c0800239ce0a0080620800cb96427048046032e500056080b70d000764806a080119b00bdf080320caf04001c0888c2b0000548002410c50001c080059f0040c8806e080138701d9448412d18f38001829a4f8000c322ad0001e0800e950e964c800804a92400e208025cd014d0080e608000e930112c832a0800f0712cb20800a0a38bef00000c806e1cba70000a1aad2c001a080021d8ac758804008000a70800175026dd9001e0ed414001208b724d000018809601fcec0002c1c0a8008a019d8c0006,
  0x80df850004e8804204d6440024085637100006480a224e3a8000a1c9e3c00300710ac0012081f7410010b080062a797400380e9084001e08002f90095d8801808007790027b880cc08044a5033070802408065b90002c8801e0802ac5000bec8096080e761002f208130ba90c000688d19f0004c08487730000d88024790710001a01d024005a0a09d80078b607880078024ab800340806ebd004c208060080050b014e208002076c64002208040f900622880380c8618003c08027950ea4708072081dbbd0006ec80065b40000078316c300078084c9b70000a080a208003d7007ec481a2080024106ec58804e0806d6100033c805c08000950800133569f3d00580ccd8c00140810f6100342480b808000ef577a9480a224424800443a1a70004808009eb0016a0812c03cd28033c080007f05d0d0803a08003d100b4b4806e080004fa8818080365ddc640076,
  0x8017e928d23c802808017332947bc8036100938007e080003d049c148018080f9a90001748008081cc5b0000c4857a2a2b38006c0800751035040803008010691b8fa0806808011fb0049d08004080003b0800059073b490002d3ed8400160802d4d008088802608004a304b884802a0801d7b0117e880301103780084080649300097080be34d1840006080035b01e978809c0803571003e70803c08026b3001398805621a534018a0800277012168800e08001670139cc8276bc3e3000d8092708d000020806c08011d71fe45880705b7028005663004c0034082b9b10000548062bee29000282fa6c000360807a590001ec800602bbd800902526a800903a3128012e0240a4000a08003e5066be880300800119080018d012769000cb668e0000208046d50028c480120800cf700b3d8803c2c060000ca17ca0c036c420fe401922481f0004a0800b7b1a3ecc801e0447200054,
  0x800b2323894480028d33e0022605c94c021c0802e7f01fd9480980802335000b5c801c040e6c04c2080016703db30804871b9e0009808049ab03e87080280801565019b60802606173c002408005cf2062f4800a248d48003e07b50c000430c00c000e042668000c08099490055008022080067912bacc80260805b0f004e1080420803805009ff480160800e3b1e12c0805cd86178001c04c1d0001809b5e0005608014210098e48012080118301df308006034a8c00f60275d8014814dc48021632ab1c00f21039b8044203dac4005008133e7001424808208011a70010b080420803eef0008ac8014080634f001c0c800a08008f901c4d080120803b9b001df480140269240006a492480018080235302e588802a1adc2c00402dc69c00141bca04003604b0e000b80832f5900009080200e7710014401a8b80192,
  0x8781cf00002080041ec1f8000e0804b0d02d87480061b2f30007063add0002a0849baf00009c80f2095438001c23256000201bdca0005e080183b01fecc812e08000830800167070509002a0801a3f1373bc812408060d90019d480380801bc5000e7480ac2a309c006676aa18001208002e3007e6c80120800371b1e13080a4a1d5f8003a05ec740080cae02c00280803ebd028104804a02a950005808003fb08005b3006b41009e0ebc94002a0802e0300b6f080f00865fc30000b0804616629c034a0800e2100b05082b8080014b08001fd00bcc1004008008a558d940802c7eac5800040802987000720806c08022670026e880500803605000668804e09145b900004c8034038004003c08092c50005dc80a824933c0050088ef4006a6a0098000612cec400b60800ddb4c2b9080881bb820002c05eca8003a24732c00140800b8d374984804039f7140024,
  0x80491901b00c81d6a538d800040bd1800006080009508000c511861500b00e14c4000c026f7400100e4384000c080028d12a41c806e080002b1a45788004c127e0001808000e908001f30b9251001a0802051001fc48004080cb5900027c8024988a3400720992e800200a9cb8001e080082945e3a48078080e6bd001f7c80160605d0005a080004708000d333a95d00ba04d598002a080018d013b3c80540804177006bc4800e0832173000110800a0807e47000bc4802408243b30002c48038080127108113c802a14759000281b54000062080008301f66c807864cf6c005a080017520ad2880c00810133003218826e056c9403e69050500042031454000a50ca18000c3c99c00050052ee0003c08074ab0014c8806c1f3f300154308b68003e081bdc100035c801c03c1ec00180808df5000264801e515b38004404df80000a08128e3002db48086,
  0x8001df10953881e40802335099300800c0803be1000f78802695ffa400722b94780046120e4c0042080091d023238801e0800d13007b6c805c080029300c8148022080010102a8708032080321702ec4c8024038fa4004805632c007003813c0012a91670000808014a10fb4a080ac0324780060080341b000af8806e080030111602c804865c9e404b001e35c031e913600001608005d10122dc80087213e4004c0800aab57a914804a3c1c88002228644c004808004cf00663c80320830b9f0003e0801008000594464c0803008001b70082e0805a0e325c003808102ad00025480780801e710013f4802813599c006c0d37f4000208002f929e6608010080003b048a80800c08001cf080042d017929001e17fc4c0006080076d006d20802a1e6cfc000ec032b000100803e110202b0806e04b01400460804c4b00859881d0682258010808001a508002e70093b904a2,
  0x800c73126f8c80040801337001ca4809e08012292618f880224a31b4001a08057ef0154f0800a149a9c0036080bb2d0095d0808a080068300d3ec8014080f121002d0480460f3dc8000c080062f00d5f0801a075d3c002808031ff063dbc801e080003508001251941f1003208164fb0001cc82e20de4580064080c0bb000660814a1356cc042e05af7000060817f21001eac802e08028c103f5e880541e4260005a142c14003c080033b1cd73c8024080153d15af2c8032080050b027e48801e0800071080013d02941500366ed32000720f635c002a08008db0035988030080008b029038805e03a5e4007a959be8002e0881e6500012c800c02b01400740807d59005a4c803408001a3014d0c80bc1de13c04d80802db507f0148018080010108003970529bd003c08001f7029b14801e0800f5900931880240800cc7714180802008007eb010f40807c44a618008003674800460802501001404806e03b7a0000c,
  0x800a3d003b8c8054aeb18c00700800223248bec80b00ceaf40072057520003608005037a0024811a080389900d34080a8026bd0009a02121c00240802ac50ce97c80b608025e1032f78813e081ec9b0003dc80045721fc005a080610f009a50801a05a98c0156025210012001fcd000100856b0f00009080260801a2f1542ec8016080118d039d3880064753ec000c080204701f4ac80920cf310016008003f50040b0805008000ad0243b081360800aed0bb74c80a20fb340004eb0f2d400366ddcb8001a08010c102650c8048027e9c025608000830543a8804444e54001000806bbf000540806e90df9c001c0802e930056dc80980805c1d00b80480222a99d80036081b7cd0017f4802a08011ef000dc8800e0236740064080263500a404815e04cb28019e09e2cc0222621b18001802d8680052146304001e133c08000e,
  0x814485002218800c08000bf013f60804608000971bbe44801e083073d000078801e08002c518b58c800c08018b301de44800208003fb477880805401f9d8001808018ad0058288034080008b07a7c0809c080473500061880da08242e700022480f608004190efae8801008000df08002cf01e9d900780341e8004e08003a1b5b30c824e080f80b00076081f608039910142bc804802b56c008408314fb0000cc81da048f180054029dc000080996100054334b280006080055d003afc8030074c8c002a080832d00a8e8806c080017b08003a90454d100a20800eb10ac364804008013190197dc807e080008b14a2d0804812186000da08004ebd9547c80180801445020e1c803c080041b01bac4805e910c38020c08724a90001d082740801693001c9880084fd248004008003b3003dc8804408001750389f0803c02406800223ee674004a0e97200096086064d0000bc800a080a37b000720801e086edad00018c803642a9680146,
  0x12bc4000360800c2f02eddc8024080aa170086c4801e0809203001950800e080d60f000614804e0c81380070549e8800600800e5d032c58820c159da004b602addc0070189c6c0006080001d2219e8802c117cd0004608028ed00711c802a08004430de9308068080097704ac00801619aeec006ea7bf4800343000003080006b58f37100125ad23c00a2027888009e0fcf940028080004708001370a17fd000202cf980010cd7c28004808011a51062d880320802fe7004e3480580800de5014454801a080228500a520801c08020ab017838805c08001cd3a6bb080a0081767100033080c29f9bfc000a0786d8007214871c021218593000dc082209f0012d8813208001394c304483d4082c6cf00005c80605f924c0078b721dc004c0800c0703b0c4804e08024790445c8804a0ded840052085d52100003080b40802c230776e8804a0298ac000a0f5ca00014,
  0x7aa91800260805999000b6c800a0801b55003d98801e08005db872f048006080e25b000120810e0809467002cdc800e08020b10084b8800408002f500a56080300801597030fc080120800cbb0023ac801e080121d40b06080483c6bd0002a080df330005948048aa9b4400b003e1340018198ae4001c04eaa400300b55cc0036321f78003c0800b6502a2a0803808001331fba308082808a7c003008007270091ec80740b277400460800679889d88806065c2c8003233bcec003c08043e100292c816225ee1802a408054410011d080c208002cf40646c804214b01800640e1960017003efc0013603738c0024080189d0f372c80962cf4600054080007102d5e8800e1575c4004e080665b00028080c608006df11df34811e1ffae8009e080a423008f7480966ba430004e1599ec00160803bd7000888804804612800800e95b8001c,
  0x1b41180016080038f1a13cc801e0f312000060800ac10275c4800808d463f00002c80280886249000024802c0824d6d000544801c08019fd0023dc80080800b1b00fe6c802a01b4400054080524301505880a62ca204000e4debb000540c944802220800c7701a4ec822e4b5ab800420840be90000ac801e1b9d580046080cc230021cc803850ad9c0004080214f00ac8c807836ba2400740593b4007e026a70019208063c1002eac8016080bc330081008024080001d1f28b8806e41227400cc0f04940024080023342d72c8046080010d0375f0802a080035f00b0dc803008009a90e9d5480621ba678007804412800105bbf78001e1a898c002404df9400b408002b30383c4802a26d9d8005a098d9c001e5bfc08002a0866821000024805a7e369000180804043002e80803603c15c0084022c8c00060800fa33b9700803c,
  0x80011b10fb488008081cf9f0002f8800c081529500164080a237b60400dc2e3a1c02040802f83001194804e08002836de8a0800e5efd24007ec8a068000c080006d121150804608061e10021fc8188a2882400060821617000158800c0398f000580800305004e008024789318003c0800df30275408060080001308000f11f608100fe080009703319c81cc081553f0005948038080fca700071c803a08008db006d6880020ccac4007202876000240801835000c0880540ce41000225b00ec003c01d184000e1025c800a82c175800400429a80080298a78012c082e873000a7081ce080183b00589c8216080811d000268801e4483fc003403b664003c1dc0f4001e0c27900072080154301ac7c801803984c00720ec86800b001a398004640713c0048c43704022801991400f639a320002aab354c0002,
  0x1c16f4008c08030df0009ac806a0744d80032080160f0498c480100d997400440802ecd01a8b48012080b21300246880160800d0f14d4a4800c08086cf008e5c8012080059f0ac1a0807e080261500b76c80200801613064604805ac084100004ade218004290e214003c02394c0066080022d0502e0806c080042d39be08819408112f90002e084ba190a1c000e01b3b0000c15fbf8000c080267b0069e08034bbfab80092ac540400e4081b91700049481801ba22c0066176bc0003a08000e930ebec80445db434001c06b1b4000c0806c9b00362480301b525c0042ab303000180800a21002fa0809c68ea580038454b88004682e5c4003008312b900014480b40253d4003e080018d08002dd016af940bed03e3c00c002d8c401b80ecfd403460800f0d054ab0802608000c51ca8fc802815074400240f240c0012,
  0x80092b006a04804008000ad0f966c801a1a0f1800709becf80084081f609000330808602d5fc004208044bd0010a08090051740004c08020fb0130c88096c2a0b4004e080074f478fe0803c10e2e80080af90d80028026958002a49ecfc0044080285d03fd54807c30e64c008a084007f000210809c01f368048808000f10709e880546361c0000c081b41900012880180800d8b04c328818c04af200102a56a0c00280800f29021c6c80fc0836b390000fc80620801499005390801c065838001408078e500041080a001b9900044066bd800400d08d800060807f6100054c80420800035dba7e880060847a2500003c800e182cf0005a080018d06add480368070b0002e0808639000dec81e61b3d9800f2070cfc04bc0800097072eec81621243b800600804d9b015a88807804bd2800100fd278001253403c0018,
  0x8002231322408128080406d001f90804008002d701d37080122c706c004408007e1002b84808a0801d21012850804c080323500166880a8087e0df0000488012080004708001a552289500180279b4005008031f70004ac803a080004f080018d7e56a10170848f0003641d8b78005c0820a11000c8080b808011392c2890805401b1c800422bdd3c00862be89800c4080160f00d590808c357c28003a06ef3400b02136ec000408000f19bc6f480aa63de98001608026c3002cf48128619bbc00284e762c001408013eb15958c8016080025f007ea8800208200c300070c80102ea4b4001808774a300005480c860c8b4004e080671300a41880460803cf7040b6c800208001df73b448804c080015b03da40802a08006491191b48026080045d0dfca081240800a6f01741881880809e33003ec880461c158c02ba08001f7233df882404fec58004621543c00140803929000c748052080004f0424508032,
  0x8011810021c880668ac7cc00f6080033d2154d080400804ea1000630800e07f6940018080401b00daa48042080a3790024208018bc0150048a080032b05b704838c08d9bc004cbc775c000228e0880022080044559904c8006080007108001a30b8129000e0800e9b001c24804001bb1c001415cb5c0048080040f9d1f0c807803d0040004080a8a90002ac801808010af0fa824801a151528001c5969700002c17b64002408007450030ac80d2217f0000040495780042080a8d7000ec4801209df5000489da1c0005a38c21400ae0802c69003810828a2c85f4028e08002330b1b8080040802b3d01f9088066132d14000e0800e57005c5080340807f33000bb8802a08002bd745fd4803208006f101e350804c07b3d8004a08024fb005bfc800608014a1005f0880340906f0009681009c003008186cb00017480320b4f2000040800943009fa8800c,
  0x802f4101921c800c1ef644005a0800e75001e4080120808f1d00094c801c7ab3bc005438000037aa93cc03e080099b0b4c4080be080100300d59c81d4080067f03a70482760293d0025a0801b7f0059b4804e03146001560410bc00ae08f6f80004116130001a1925ec008206ba78003e24412c000402a63c00261705a80042071a2c005203c5a000320800fa3008f5c801c0804d8300054c8036c5d6780048060f780116ce63540010080009d024d5c814a0800b11019f9883a2080035943737c808408e9a0d00003c81da080819b001a8880240587a000141569b8008e0527f400800801e0b001234800c08000dfa7d1dc80303c373c001e0634e80046091f8c00020800059169fd8804c1bf9c0006e354e8c002a080032900f5f0804008016ed0cba90800e0801763001a7480160a4178002008004eb0238d880f0,
  0x1c96380008a4d4e800760801a351e14dc80081f991c0042080043f018bd8811803bc88003008006650aef18802a08006070463bc809009f2dc0272081aa8f0004f082ca15b23400ac240414000c36a98c00f8996efc00126b85880072080240b03778c801208001e7027fb080280803ed70005a08078446d3000120800b5100363c80664f6140005008009550028a0801640a72400061ca5f80018cade98003e08002a103a02480d808004e181edf48058080398b039c5480c00807b5500738c8702080050b003df880920c5c74001825ff0c00360261280004080028d00d9b0802a0a011c00442ee19c002a1bef6000040800175051b28800205963c002a0802c81014600800a0913a400120800a93008c288014120b600012b4f2a40048865f4c004e08273890000b0805205517c00140801b37013754803c,
  0x800b93003ba080120801039000e34801e09ff00002408006170bd2e8800c0801f9d0009608050654a00002a10cabc0012041ed8000a2e31640012311310000e084720900013c80241067a4001008002a50219fc800811c8f400ca0f6eb8028818f6d8017a0801843000bf4800208011fb1ec8e0803c08071ad00b9d8801e080bd59000f5c800c039f740028442fec0068248b1c0060080097104cc24801804ed3400d2080011b08003370690e100ae08066610004cc822c08020e30060fc807e0807e6100b1f0801e1bba3c00389495bc001e093416d00002880160808c17000984801a080e1010025b880247ffba0027c08066eb00147880f0081f6ab000118801c080ac15002b5080060806557004f5c803608366e30002e8805c0217a001b6080165502f98c80ba0641c000040807cd5011a78801e08038b70005c4803e893c8000340803f410290e8801a0e51cc002e,
  0x80004f0800065197485000c01bda40060080020b26997c802a0800a6302c41880380800a3d674ab880281e20b8015e5dc61c00d6164640004808001b7190a708018080001f080015b089281011c0804bad007e5880521d6f1c0080218eac00be08000b50644e88032c17534004208018d70029c080666b8334007808040310183bc807c0a8af4500000c81be52fdf001ae080ae05002ae480180800a970a2d74800e4d4aa8003420df00000e2229c4001001b95400a808000ef05f6c480200a4c2c00a03879e4007a08020fb000d0080300803fbf00172081440800d69006bd8805a9f296c006a08001eb5635b080480802395029a00801e60b424002a0b51700008080002f55d3208066080394d00b05c802414cef400302c33ec00660db56000a21838cc02260713d002a0080011b01fd7080240800bb70820c88008080134300e33880060852d3f0002248046,
  0x801ebb000d84800408003130152c4807208ce7950000308036099378900000c801e08020ef07624880500841bb50004288142080075100b574825e0c415800ae080392f009a1480ea083a1870002e8803877ca8800060807a59000c1c804808eaa7500001c8006080016102660080425960e4003c0800af12d89a4800478c894000e080a829000920804e0861901000064814e0dce18001a080015b02a6ac80a00800281082c4480680807967001d84800611cdf800a81716b8001e040594004c028314004a22046000160390e400bcb96674004608005ab034b908020083beab000410807c3753a8055a14a0040040080013307ac64805a0361b0002c08002ef02bac8800a08004c10141e48060081d9b700068480023107e00136080264b0021fc81b2092bb2b00001080b408000a708001610eb869006088ea28002808002bd07f968804a0818b590015c4803008016eb020374800687a1980022,
  0x8000fb04c3f8800631aa54004208003b3009df880660802ec10020dc804408005990139ac804608002cf031218800c084cc000387dc9b00016080cb290012fc803e461db805c808004930049c8803208006a100d9dc801c080128f046cbc802608012df00191081180800043080051704a581024808f9a4300001080528bb0fc008c5da49c00180802345000fc480169cb148001e080c7390003fc80206aaecc004285808800460800c5f00138c801a063fb8001801e6f8000ad56c3c000c0800b8d067944800c08063050003b48078080470501311c80260800f670165f880c008660470000b880ac0800b29007b90831a0ae18401060800a3908601080f20990dc000c08017bf09463480ba081743700032081de0800cc73d3b6c800e1fbbd800c4080052700e58080144af34800460805d0b014664806013722c001e08045550041d0802c2a5c180082a1e8e4001e93e028003e,
  0xd2294003e0801387002660804c080044509205880022df8fc000a034ad0002a5aab24003276e7e8006c080011b05212082200800dd50068a082402770e000c29ad50c032808003770224f480203766640030080156713ca84803c0806ceb00028480120801a3f00a4b0801e08000ad080015d063d950012080654b0004908034080d84d000ca8801802998800c203be04002243a7f001020802e2d0a5c6c8002081672f0003b880840800065080008b587d4100280802c8700075080187d5d4000060a5ed4b00000c8030956ff4009808656570000d48556434478000c080014b84d620800808548e1000050803c08015bb0f6fb880300800779054e78800c08002bd09d8a0805e0873d8100005480ae080021d02b878802007b0e800ea64f3dc000408004a99cab9c80aa42ef3800780810007001e08802a0800f31015a7c8018c450bc00360800283c3f23880464a3f4c007a080b5d50012e88058,
  0xf124c017e08002ef3172988200080d32b000ba880fa4b6d8c000204cb40003a08009ad10f14c8012080025f05b248824ea3fd5402be0801a4d148a508006080022d0119bc80180803ebd000b9c8034080240b11e9d4801208c4bdd000018804809a0c8002408002811754d0803e094ce400060d14380034080006d02b98080a8058f500024080458f009258805a081101d00011480688ffd1c00a06f8e44004804f7f40014081551500116c80223d5c18005601b7c40252080246700fec882e8081a7a90006c880280800059044058804a08033b9004b2c800a0800259039c3080ba08038e3016cbc8048080033b9634bc80480815fd30000cc800808006c5004aec804608000431d7ae0817a0454140042080017f0800287009379002402b02000020628e40016082c49700015080260804a4100359c80160801381004de8801e9fd794000e0acd6000240805e07000508810ccffcc00012,
  0x8a3110003006409000960808425006c0480460800ceb00862880380854f8b000178803c0365f0000408014b7257c58801e08000bf094d9480ba1ae0f80038041ee8008a9c92140042444070002a0229fc001c20361c007208008dd015d80809808003770fff70802e080010d01bf6c83727541700024053ad80020036c68007808237970000c88004080032901e4508044080136d0c4fd8802a087cb5300007c80101f5b94000e08035dd0023a880540589f0019c080057709b98880de4bfc9c01920800209080021d01d68900a408218a70000d080461b5a2400900803c0101380c8006089cc17000018803e01fd74002a0b3c78001e080145908165c801e08017f5000a7080121f7624004e0803a2700c1d08004080051713a6b88002051a640024080032b051dc4801807f1e400ea15f7b800240800515007af0803a87fad4000208012290651888072,
  0x8002dd0059d0800811116000460822b6d0000b4800808001850719cc80a2080020b0698c080180809ef50003d0801c08620800300af2a8002c08002c531de60800a0b12040006080134501f680803e13a4a4001c080008b0912e4803c088441f00003c80d212c2d0011a08020e702a8c480840c44f401fa080158f00d48083722abb0c003a080141b04792880500834a650002a88048080004f0530f8807608028d5052e54814c07bcac00461210980062080c3e90047a480180f2d4c003c099c86700001c8004379e3c000e08022f700116880240829f69000590802a0803b1b00611c801604329000060806317022134805409bd97300000c80240819b25000204813a0221e0003008001192b7b40813e080009d02c8cc800401edec004e0801ac901a5e0808a081333d0040bc814409e88c02d2080032b04372080a604a7cc012c3b469c003e0804a8102eac08012080031d71cbf48036,
  0x8000df18d874803c1f35f4011ac4c90000780801c2d0095508058080037106a260801a04d6a4004608015f7003d20803608015170033248012080335f00069080300807e55009f90802409bbc8006ccf327000d41de838046609beec00bc0802987000f4c807216304000580858900032082f6bf00079480a812b8c4004808009eb0124e480cc0826ff9000d7c8006080c301006518804e0800ddb06b5ac8022080056522edf8800608005a707389c800e0803bb9000c208010047a0000780800871056610804a08008ad003644803a083b11f000078803c8548500002137984012a08085db000bb8801e0807b35001e3c808a0f5c880096080005906b574804a0b67b800fa08000f108002230147cd0114080011900ca8c83da080560f0009f882b2928cc4004208003cb04213080940cd6c800141f93a00018894f1000460630e40012046140003c08000113a5d68800c,
  0x80004f080006d14a7f1000a082746d000abc800608953dd000090801a0d853c000a0800d1300136880720800bb7012ce4801808000432091248012080024b08004e1006f91006c02ec08001e0801d7b007c8c801a05931800105b0518003c0800985002490800808091db000980809aa83ec400742cdb2c0022080012504b42080f63b871c00e015a15400c094088c00a0080bafd0005c4804a0831b3b0006a0815608018eb00710c8016081627d000588850c08008150031d0805408014b1003a78807e35a40c000a0832def000918805a08311f3000084804a08039bf008ef0800c08104390001188046080001d70c2cc808404bef4003c46316400780801087000f84801e0800f95018d208006042dd4000c08003fd00756c801e054d80004e08667070000248018048054000c08008cb004bcc80540800e7100ab9c800c0800db700dfd4800e080038f080049300a7c10040100007f095ac0800c080179b000ac8802c1d7bb00012,
  0x8005ad1d60bc80104ec7bc004406c2a4010008066c50057548008456a94000609bb2d3000010805e0802e9701302c801e080cc910002288044080c91f0050f080340810015002868802006e7b8009c0800c5f421c10829ed2468c01760bceb8002e98e11c001e5bec30004808001a5be1a6080260836f5f00008c800a0800025122a00803c08043570009d8801408021590026208052176cdc002a25f72800240800047d28520808a8af564011008094010001f480fc9bb2740028080023b01731c8060080f42100087c80fc08013f91c61dc808a0804c61000318803c08001395f0b2080360800fad001674801a08d5eab000040803c0800745c55118804625554c000e1959e0006c254f6800341046a000321ac4740052080143b001908820c4a6ec0001e0d6db4002e03c1f800a40251600018080124100667081209528b005585aaf400018,
  0x89afeb00005880100455b800300800a310692e8801235523c003c0c24fc00ae080004908000670c7d11037a09b474700001c8382080085f0a18c880b4083578b000150808a091c0cb00003c80020cbd5800840800d7900a930800a0f50f400181e5e5c001a080035504b80880d61f90bc000cb4bf7c0066080ecdd0006d88044082e4e7000460800c2907280012080458f0022c4801802bd0c001c99ddac00120801147076f98808a04874400180801e95008514805c34219400287da9cc0074081823500148c8004080055700e1e4803808254930007e480820805e9f001d88804810000110800065167749006008389b30000a88050080051b0033e8807008003290290b880d4066310014206d56c016e1a397001f4ac89380106086316100009c805a080022d0367c880080802405000f288052080aabf000234806e0800dff001058806a64e51c01761c43180058290fb8004a,
  0x8882c1000140801e2b825c003408000a767d31c805a0800d81031ba880c008cfb8001a0d2fdc002a398c6000882a7ad003e47831c800300800c5f002c28800208002e3080040901082d001808062530071b480160a96c8005c0801d9900c650834e1d161400b801acc4005a099ab00062449bac0048d92784001c36a4ac003e08009430158c880e20800e1d002664802c0800443019ffc8088081e7150002ac801a04644800120b146c00060a356cf000008801605535c0002491f7800a608e974000208030d70006688048080015b41f428805a024e9c0070081b0590004d481827632700688080024b0388808014080010d02880880423ffcac00660800ce504c298807008bba330000188066615f240018081cbe3000234804a08843530000b8802a0802ce9000934801208003d1020ba080100a4d00001a035f24002e08008211a12108044,
  0x80f44b001230804e081d8bb000d14800608018c70269b880c84eba280024080017f343a30814416100800040806a93007d40804408d92800700801343001ae880a80804c9902e248803c08005ab192f308048080016f028200802003ab40016201b254003408001afafb57c80c60801e4d00c4c8806608002a10510cc802c080133702c13480180800617c754cc80061164e8002408000294980e0803c080267b00ec18806c0305f0003c0aa45800360aa60c007815cff4003c2a4d54025808012b30ad4f481d201c9b00020cfc3d000ac08528d9000138809e0812f0500373c80040e92d4001a032320001e082ee2b00035c80780801e4f0e24b48040080ec5d00018c80e00804aef00074c81a808038e1001974802a082008d000270803c09feb8004a080194906a4cc80b8080350902d9b480981b71d4000608000e303b308806c08020ff057340804c070728005608000b3014564801e,
  0xbebd6800560801ff30007c48018201d3c00340801f39001e548024059b8c001e08008150ed21080260802659008e3480060800a57224e88804036ad8800240227d0006cbaffd80024033a5000660800a6f14b824801208035e70553e080500800293077000802e08076b501605c8096080001d085428802c08021f1019e20802808073bd0028b08054080017b014628801208148af00300c80140908c370000148198080159109a2c4820a0801ecb10547880040803455082b3080e408002a119e79880662c6dcc001e080606b027fc080240800cbb02cad8800e140bdc000408006df00c87c803c082db3500027c80ce19a440001e08186b300029c801802b7cc0004085028b0000cc800c08065ad0008dc807e0816ba10009d8803c08002238e1ac0802c10a1b8012a08015c5000a74833c08006836eb734803e0800115427ee0801e080394103aa9c80340800be184fbdc80120800d55020f8880300800eed06e7a880140802fdd0005508040,
  0x95e17400120803f91014c00800c080040969d68880ea080017f15baec810e0805a1100083880e249e3b4004a02f7200090080013d14858080108cb620001e080f6050006b480060381a8005c02ec60003a0800bb74a16cc803c080017b0b4e4c80660804b590054a880e60804b3101391c8442955bd800260801c1300094c805a2f622800340800f071b90f080ce06370c0006062008020ea471440144036294001810d82c0018082a3b500014480080808f830024a4800a06e0a0001401ae28001c080110b000e40802c1d9d280048080286706852880f4080114500fb10801e2ec644005008038d50005bc802a080146f00b540806c3b45080114054a4004840802d7105cf58803e0801a230025c4802e08025010a4fa0803601adb400b016cb04002a0800b4701c340805830cf90004a085b51900002c81022ce0e8006408009f7601ad0800c,
  0x80085300aa4c804208d5a00038081656b0018b08016080033b0081848062080098910900080160807a5f000bc4803208032a705927080289fada0007e08107cb000aec800e084c44d0000888028080019100f138803208001df042cf480760802329009678807a0806695008ce4805a03e9c0000c3a13380010080163302677880860839bb7000454803a0538c8000208014590038b48024cccd24009a1d85d800500807e9b0080a8804208005270261ec80340a7a9c00020809085002f78804208023c900134c80181e349c00760800ce5002538807405db90007e070d9c03460807d090008888002d32f94001c02abdc001a0b7c380004673b9000140800a2122dea8801e0801ee3075e5c80760b0d60003e1d77640088080477101a184804a0800301105800800615b2ac004008008bf5846948048da043c03e40800aedb35f74806808000a7080017b01a4ad00a01334ac0074,
  0x1b01c00840800aed001ffc8010080df69000a2c800e127d1800340802a970325208042080051712b7cc8050080046318ffc48018080fbb700010c809c0807781005294803603942800e4080153d2c98a083761a12dc000e07e148000a0815aed0002dc80660800c610017b8805a0802f830049ec800e954d280022080002f06aefc803e3df198005a02b1b4001008687a300003c800804b6dc0082da6ac0006e080898100186480880800d550151748242080d6e1003a30808ad24b1400c608707f300007080520b886c01520800199c78a4881aa088087b00011c800a0800a31044a008042080262700191480723a9fc800740816e9b0028f08028054f60004408009c700c35880b421cbb00064245a48002a080a5a9004344802c0800ae5064d4480a6080197915eaf0802c4409d80012190f54001c2903c400120838e6d0000d881100800a9300c6e88028080064907fc3884c2,
  0x8000bf069288804e0801efd0e98ec802608009d9004f1080ac0fd1580104080c99700089081ea0800aab649b0c806c08000bf080015b1bf9550036080db55001f388056080227f04962480180800623060d7c805412ffbc0016080429d0252d880180d8d98005408046c90081f0800e297224001216463000221e801c0018032e5c0090080164f01f0d48002349d9800063906340084080316d007b94801c08255eb000dd4807201f90800320800fd306cb448036084dbc7000298800a02cf94004811b944006e11c4e8005408023dd00e3f0800a0801e0b000fcc8050080c3bf006f44807808039e50035ec81260800b2d0023e0803c17141800be08011ab194dcc811a01c818024220b0dc006408016a9002c04808c0284b400ea03b0c002aa0801ead008b448030080016100ef94800c0801ae3001224801e09da2800180800095050d7880060820c4b0010448006080079f15ba308032,
  0x399c3c00f20800199080044900c43100400801ecb04761080200800ed140b730804e87cfec0010022b24003888546400ac37db2c016e02f970010408002bd01bf288226080017513fe2480482abcdc0008be528c0070a6f20c0002080015b01232880c40c327000a42cedf801b60800293aeba8c80300c6f2c000c0804dfb00044c80a0a00884005a081c8d90004b08018080006508000b50c82e1001e0801df900318c8006080021d013f3880140a37f0005a36f59c00ae489ca000820800eb9291dec8060082ec0900030c803c0800065129ef480480a5bfeb00000c803002e374001e080089b00d72880540800c9d02799080600800097d73bb08314080872f000968802e0800577017e2c8078080148d004824800808001cf08001eb03e17d0070766d64008608000970aed60800402d58800842c0610004e0803e2305cc04801e08001bb02cec8801407057000100800241039ff0809c,
  0x352980003603888c00026425500022046a94005c0802d070006a48070564aec00a80c687c00121323c001dc7daf98000408001a5bef800800c1000065103f3880a208003c73d203c803208003590047c0800616c0b4016208418d5000250879e42c0dc003c22bc34000a0803d9701c038801a08071cb00038c8016a8bad800500800a9f00aa78801208327c001601baf8003001f66800360802aeb01f5fc8006080083f00af8080ba0813507003b6480420801d9f0017e8801e07ecfc006208000d3164cd880226f618c000803ed640016026e98000609053400320800469206848801803209801180816a4100040882ae0b3bac00fc3ddeac00700ac9bc001e262b4800920c1902d000004806a0800b1b6448b0801808003d705d0608038081cc030019d0809630d27c0004d709dc003c087d44d00006c8018,
  0x80191b002d0c807202f2e0001a07c6cc001606d380006e0e91ec003c021ebc000c0800265009fd48006203a680016080010105a5dc8048080130d02ed3480320800dc7007e388034080035b0067808038080015b080018d04d711000a177744003c0801565035ebc80266f72b80018679718000a02c6940044080166d0042f480a0021ffc001e06f0900008080279504546080901b4ac00058075d50014a0800af35430e4805003c85c013820903c02b8027c4c008e08002410acda0805a080217300666c802a080696b000768805a0800a9f26444481c80703ec008c08021c70007f480c4080116f00b1cc80260801e0b010fe880345601c0003c0a96f80006951564001402678c00400899e09000024806c04311c008008037f100bf2c8052080050961d2988024080184d112a70803ec05fe4003a044a6000e6081ae4000a,
  0x98d234002008019a30019b4801c0810a8f00492c805010a35c003c0800a571075e480840800577019d8480120586b8001e08358af00078480040c82a400020c7940000662dff4005e4d341800f808021970b7988801c0806fbf000a50804808008e9010ec08042080017b017ba4802c0800bc300b9ec803ad7ac30003e078e8c00247d237c008e05361000ea080089f00275484b805a77c02ec19a7e40090080f40300177c804e0e4f18009e09f844003408036cd05bbfc8008557d8c000a080069d02139080441865a8001e335894001e083af0d00049080100801bd7000ab080180806b9f0002a0800618b6640014b29514001c0df74c0006080327b013818806e1dd604000c1f886c003c080041902ac4c800c0dab34005208004d5003f008014080f9a30011388018abcfc80192080034700e204825c08002a100fa5c8504,
  0x8199030001688012265bfc001e0857cd90001088042080020b063ef481b2080009d0800259127c0100e20800089080010128e9e5007401e0dc000408005b3d1dfb480cc080be2500072c801e0800ab5001d28800e08013bb00389c80340803e41002064810808033eb0059948096036e280038205298000a22d4e40012080024101f890c01423eb38000c080159b28c9d0803a0ceb5c003819f13c0016080e1f70003c0806c080d50d003198801a080142f0268ac802208003010058b08050088dccd0000d080ac0b4d98008408023ad009bd0802a0804d51005814810e08000a39651008012081794b0024e4813e945660001408042190158d880300800065080017b188489008818b838013e08000d3080011b076e3d02880349a40054080408700078c804a08000e55e760080240803ab701c44880040831313000090801a080d84d0008a4801ed496c004cc08002f90338b8803803584800540800b1101cff0802e0800503788d3c80429d10d00036,
  0x80116306b6b880440292900024080152b009ba88004080385f015ba0807e2bf19400140800f530033dc800c08002e30394048058080025f00a2cc8068080c3c70026548088d3e7a40212036410005a0803533000ca4800a44c71800ce0876411000044802807587c02c608030c707d6f0803008006df094c10800c080062f018368804208003b908148480700b5c74008008001bb01c1ec825c0800b150102e4801e0826d8f00006080181c76100056452bb40036a02ed800220800277339354801e08180730002b8803c0800af3001f208024721bd800a21b0ef4001e08010690165a8802c053440006a08161d700218480300a05a2700000c806e08003735ea990807208086f500c16c807e08ed4390000108018080022d73fe208016080193300314480062c9a48002c594a1000360801b6502eed480109d9e840006080071300a6688108028608004e0d97640290034ce40232,
  0x7788001040239d8021a080269f002a84802008019510e73ec82fa051c5000fc0eebf8003a13a1fc010a08005a702f1b0804c080058f017ce880b0082aeed0002f8803008106eb000548804c12cc60001aaf1cfc000a08082430026e8801408006f1016f30800a08006d3041f6480f0723c24003e1ba3c0001c045768002a0807f6d0009e4805a0875d9f000180803e0802ab9026684804601c998004208033f100a5b4804a0b4920009a080c301002ab4836c855f54001a3192a0007008024a1001ec0805608032150330dc80721980d00046080003d080022d04373500e40dec9c00d42920e4003008000c706034c803c0803995018ac4802809cfcc0026080079dadc9c0800408008cb002bf8803e78f64c004e09e36000486d505000b40802ec3000818802217e3d4005a0804c4b000ed0802c08001bb00c898800608365d70004ac805e08918af000030800c,
  0x52c5fc002c08000e508002510fbf6d0040082c1110001ec800610eb28003c080001f1c560080243e83f8001a0242d4000c080187f0b975c800603dca000600827b510000e0806c0821ae5000ad880300e8468001c0802987000990801e13aeec0024080013701074c8006080289f0135608062089baa1000044800c03cdac002a619f70001008004c700eeb0805049eeb0003ca127d80042080009708000f101e4dd00060bb508013008007270307f88086b7772400e209271800d20d1d3c01b899329c02d6080007108000bf06092940127ffe5c004008010b1024bac801e080e12500013880080828d1700039880b808053ff005cb880141f4390005a15018400300806037000c3480580812a2d0007bc809e0804e1701a870804010000117524f0804e087957900003c80200872be90000d4805208083410107d08054a6fe18000235ff840058080b50d0001bc802405dbdc0006,
  0x801475007344806e0800239080062b00ed69001008006238cb9c8810408007272f3c8080360816f9d0004348028c2ae1c001e0800cbb584e988056080078d41fc6c801c040be4001a080164521da3080060800449003c64801e080082700ef388148082b29d0008b881626e15c405160800c5b009dc880180b251800840800abd01149080180800449126540801a036e840084084b923000074800a0822a2f000150807a2586ac001c080e6390002348002037940003ca5477800100800b890e2248803e08001bb0164fc802e963990000208003f5b5c5ac80124748a8008408003a1080052f004ba1001206d774001ea18cc0001608009350c9324803008013bb0093848024080004908001e70826bd00c2499ac800240800469010f60801e1f615400365379c80016992244013438acc4004608006a1006f48805c0846b350000a085e67c07f4014402748c0026080335f000800800c019b080046,
  0x1e7ae4003c08008dd009e0c800a0801d09001590802080fe10005808002770088e080440800dab040c88800417a030004405d81800461437b4002c1e309400040800c11013494802a084df1b00016880cc08082df0002108050021ef0002e2d13ec006e1e37280210319d78029a8e5604004c57f15c000c08015bb02f67c802408008ef02334c805408060cd016a048096bcb1e800d4814c7001303f1c500072080bd6b00024c807e032c70003e3a84b4003008206d100089c800403677400600800115012edc802c03a5ec000c0800e350051ec81cc70f32c000e080229f04a2d880160801807002544802aa08cd80066038fac003806f1940160a45af403200817d71001ebc818461e8c4000e0802363017de880580800745be891881a6073cac007e083e8d3000050802808004c1369a2080721929fc003c,
  0x8008ef009f7480161f2678006ea24514004c08006d9002a0c816411d9d401a808036ad00413481761908a001cc1444f800baba11c4000207a3500036019b7400280804bb500144c804a04a200000a0e6bd4001a0802a6b002e28804c08017bf005820801267c91400a2034f080002080c96b0019c480b401accc004e0800313104410804632265c005419a2ec0038032d5c00e8080006d178a1c80f2074a38009c0f30200040080146f132060803601f764003808013af1f1024800ac8ac90006e1821ac00906e4b740010080006107569c80a808120df00054c8062080507101a680803a08036310009b48038080022d00eb4c8166bf625002900259300072080032b01a6148042081605700159880e8b24328006c22c020004808004fd01a6d08270080033d00987080740886d31000118805408009250131608042,
  0x802bcd03e0408348080001f08000b32835f1001a080479901660c8172080259f02eba8814c0804f0900ab80800c0571b80072080696b001ef48042021100000475d728002a080fc9b0025bc801257c1800002d40a940082081eb15000e8880300975f3d0000188032b55494002428113400303ae4b40058080006b0800427050155002606bb30005a0ac0c40046080094325221080ba080017f00bc4c8012080013d080028102a4f9005c08002f56bee8080544d2c8800420811fa500016c80ba0849fcd0000a0816008022030ca3e0805008033d3006980806a0800f59001ac4807e6b7ed00056,
]

theorem S0 : RSFrame.seg 52065159000000 52065159997540 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414400104110504154554155100445454410115514505504041155510004054005104111545014145005510005554404114511404144515550514504114554055514514054454115515144504511154514145554454504115505154514104415505515155155151145454555545554545155555554555555555555555555555555555555555155555555555555555555555555555545555555155515555555555555555555555155555555555555555555555555515555155555555555555515555555555555555555555555555555555555555555515555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065158991808 0x0 D0 8068 = true := by decide +kernel

theorem F : RSFrame.finOK 52065159000000 52065160000000 52065159997540 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414400104110504154554155100445454410115514505504041155510004054005104111545014145005510005554404114511404144515550514504114554055514514054454115515144504511154514145554454504115505154514104415505515155155151145454555545554545155555554555555555555555555555555555555555155555555555555555555555555555545555555155515555555555555555555555155555555555555555555555555515555155555555555555515555555555555555555555555555555555555555555515555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065159 * 1000000 ≤ n → n < 52065160 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065159000000 52065158991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065159 <= b) (hhi : b < 52065160) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065159 52065160 RSData.cov b hb hlo hhi
