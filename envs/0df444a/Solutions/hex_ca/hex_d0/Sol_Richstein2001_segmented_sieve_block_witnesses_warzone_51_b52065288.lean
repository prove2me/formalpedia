-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065288
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:50:32.242481+00:00
-- url     : https://prove2.me/submissions/cda9c3ca-08db-429a-af3d-91d94edf414f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065288. Every even n in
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
  0x8062fb000414811002a0740036159c2000ac0811a25000348803008017b90058c8803811105800ae080c7ff000d1c80c408003970114e4802408000892b61dc8020080a11b00ccac802e347430003e0804031003d048018080017f00d42c80100800b65001e3c803e080959b0005a8806608022a300104c81840800b3f08fab4834e08000ad02770881e6080010707cdc481c21bdf6800c201c97c00160802b3f000618801407481000700800511011310803204fbd40034086f0fb00009c8060080a37300e754802c6141ac00180489640028080004f08001cf136b3d00060800097095ac0800809d33290000108024080a85f001bb88006080006b0527b4801008ec74001e08000bf141900804491e1d8008408f7efd000050801e08090850046b4802a029420002860fb10005c3d34080012080186703dd6c800c0800305025d2c8072d59338003c05d640003608019ab00113c809408001150ecacc955a,
  0x80051543104c80320919ee5000010841a08bae5d00003481e0099e67f00001c80823b83380042080002f0b1d2c80120401d00032033224001e8072f0004c0222780006080352d04310480a80f6a440012a1f658001284d1ac006608046c90056b8802a26f5ec001e0803ca70003d8803008010af01858880960800b299d25c480025882a8001008288af000108800203947c0022121e00001e5dc5f4001210000470f7b60804e080009d03de3c803e080a0df000358801c0812f31003930805c0db3280010216b88000c080006508000f137bea1002099b020002ea7cb5c0078080024101f704803e11708800de080d37b0003c480c4066f3c001808006550080f4801208006a10021c080cc080e4af000228801a054f4c00f41097f4002408000fb08001cd03528d010448772c00300e317c024605965001420356f4007a0801b65073ec88076,
  0x80f6050007f8805a05afb4002c17f3ec000608001c912bd80803c06b1e800220801a2f01d28c804a0807dbd006370803c131be8001008010850d82b880560800cbb029f5480b4b6f4f401f80802e0d011fa480d20f3530002401c6d8001c080010fd3a8508002091026d000014800408127010013d4800e65a35800100904b9100001880180260580006080024101a19c805a0800883016278808008015cd02120882becc3344037608057e5009330800c080f3050004f880080801871009e488064080008308001e70a6861000e0800b5100182c800a01f8300018080020b18cd8081627fd31c00321a3dc800c608ed583000014816c080006b098e8c800e053f78003c1daca0000a0488c400660800373071e80802a021c9c00200807d390020ec80640800df3015dd4801802d06c004a08010f1198be0806a0801df90b3bec8014c02c7400b80800f0b1ea20c802a1133a00036,
  0x8000e90147f08024080db3b000168800e7eee34007608001a308003c701e901002002c140005808003970800685004531000c0807e7d0002288024022bf000120801a930267e480500812f7100037480220805a9d00e0b880240801e17000a20802a080023308004b101c76500180800377009e948026077050004e3d285400462eb28800840805cc9004860808a058494011606da20014e0379bc001201ffe0001808031270223b0803c607f38001211fff4004871634c009208004c73c2da0800c09a9b8001083500800de0804945000c6c8032359f0801ead42d94005a08002ab0a1400801e06471c002c066ff40012727fe8004c03d35000241fdd18001e080a0750003548036083455b0000c080721fc8b40030080071301721481e80c3e44006408003ad0d236c800e172228005828a208004401a9b0000404bc780378,
  0x8001c108002650105fd000809756bd000014805461ca6c00c4080a289001e3c80d225fb4800141bd3c0007008013d5000ea0801e0cfc0c0002090c2c700002080b20805ddd000b4c80fc245ba4042208000bf10ac0081fe01d3ec0052080008b080059503b3a1002c0800bcf0282b8801e080a22900048480540829cab0001248028467e14001a5a94600022080025903e0dc8008080072700724c800408286b70005048042080028d60e640805408001610200888006080386f051c84802608018d71ae34080280351300090080079d1089908096080fd6700063c80260806c55000ed8810202a04c013808003296cd43c81200801a2d00274484aa0801fe10016908046080329f003d8c8006080002b0608588042080385700051c806841e0cc00640805e13003c0c80060800853012d508006080215900873c801e046578005408000a7036a20800610e12c00b60803c85043fe880427c8d4c000a080095f03e3d0804a5c5ba40016,
  0x312ac000a080c3170033a8805408006f701d8e0804e080009506ea3c81b008020ed00b04c81d60800c0b031d688250080429d035028806c080102500d08080600800829004a40803653ae64004207b9900054043c08004ea4fcf4001808034450444cc802c08096fb0082ac805408006a1003f2c8030080022d08003130311b500046a52f400140b9d4400060800fad019640807202cd2c00b40f5d64025201e97000780918ab3000020802a3dd16400b8a78c2c008c080af750004b480225e6d40001a1d25d4006407188c00cc08001b111ffdc804a0cd228028203976c00360800517044eb8802e08040b100051c8006074f40000e08015250019cc801803a394009a081284d0000c0806c0808db50006188018095ff89000018802408007cd01e4b0802a0811923000e34804e080001f0cb700803606db9c001208039cd067cb0801e05a6e4000c208c5c00a8,
  0x145e38005e02cbd4001e1637a00054080397d033df8800608003fb04e744804a0658a8006605af64004844dde4000a082b9870002b88002080a7fb00043480760e09b8000608003a946149c80240800acf00183c807208035a1002640803e080045d01363c833c2463ec049804669c00240803e0f000fdc80040404640078174ad4000847bc6c005808002e3616854806208074ab0002488066c7af2400189e9f24010ecb5cc0001c0b8338000611895c000c0830e270000b480141ef53c0012080022dcd2e08800a084e58f0003b480240800fb500951c801a08f04800280c0fa8006c080157d1d5fe08024150228000624c71400540863769000114800632bc9800260801cf3001204811e085c90b00003080780c7da000300801b65010980802608002870bef64800c02e1b4001008079af00174c8018081d66b00069c8038,
  0x1bc64004c03c8c400e6080492b01573084fe080019900d40c813208ec300034055fc800480800e9b003798803079f2480014080427300037080121668d40046068ac0003c1265280072a9f584000cc25f8c001e08fcd6f00003080541e952800067b579c001e0802ab9081720801a4dde9c000424e25c001a0352f00004080089b005598801808001370207188042289ee40018040b9c0066080136900a578806c0eaae000b008002a1009bc080a80800617021470802e08003fd08008e9004aad00380803367015ecc807c0802cef017364806611a120018e02f984050a081e3130004d0800a1f95cc002a0800071080028103e059005408000c1080063d02baa10072525564005408029050485c480780896dc00440800125080027704a72d0078080147500aab4800c31a6ec004e08df187000028800c08164710007608034da650800682a90380048,
  0x800425227c0480a2071fe8003e080a9070017a480240468c4002208006a105f8b0802a080c731000324808008015bb20504c800608001370ae910806a0800f2903cd44808608001d308006850128b1000c099ea80070081400b0001c880800834f8d000208801e080006b0e8ef4801808008db4223d48012d23c98001e080271900249480160800061080037705ebc1000809c65000460235d400020800df315a6a08006087014001e3822c800d056b8d8015e0801763004a6c82be08002f505e10080ee081adc70000fc809228d0000076080351d0011ac802a0805323001440801e04aab400440c7084002808002dd07d55c80480b952c008a08001af00bf588020026d080036108c4c006008027e301418c802205fa18002c0801b41001a00800c0c41d80072080538f00115c809cda7934001c08011a7001224800668c538002008001eb023a2880400800233060be88032aeedec0018,
  0x8ba1f80016c77184001e526e000092053674004608026d5005af080a2080011b010e84807ad55a38008808152bf00052880cc01a1f0033208000e50121348064457e9c006208010b1067e8080540800e87002108803004b9b8002a08029d7073114802e080011b0800301023b69001206684c003c08001d306e814800613bba0000806a1b0004c0800f53039e28807ac3ed1c001808ccb40036149dc8000c080074f057670803c0801aa7029d3880fc2abda000e43b7ab8000a08001750152ac804408fc0c00360a1d585000010812008000e9088e50801601c08c00f208001251795408078080035f0c9c10802e0a82dc00080815f7f00052c80167f14a8004e0805e070009fc8036080020b1aefb080563bda0c004002c0940006678d08004a0316fc002e0845521000228805015ab6803d0080129701066882c4080009508001cf0228c10042,
  0xc30b40030869db40344b8f78c0040087bffd0000fc801a08011d700c068804c023be00044080b65f005638802a054c2c000a098490004401aae80156080e8a9001c34831e080680901184080046f86b8001a0810be500041c802808027a700603c800c0800d1f052bfc810831cf5c0024bb7b14002a2453d0005c080082700c12880060800409014d34804e08008a541da308138609fa000ea08002dd0c1ab4801821179c005e28536000420800a21019c5c8066080015100de308032042e3c006403474c0036085e4fb0000a88054772fb00002080006d080008b0d4f6d0004082957f0000cc80064ad198003634cecc005408033a1019f7480186f377400300800f17037e9c8086af19a800cc08008530326508130080028703e1f082d208021af01bf6480062423e0001238c80c000408010f1001a3480781bb4cc0020080058f03e914804e,
  0x8028db0ba460803c0a78c1d000008801e0d7074000c5919f4001c08022e5044004800208001c90099f8801c0801bd70026a08014042d18001c4c51800050080ba2b000820803c080076d002788830c08ac0cf000050802808039eb003c0080260801529085054c0963cadf8009a08009f72fca6c802008160730008a48088080c347005c1c80a450d59c011e08005e700ca80804e0800cb9008a6c800c2105ac005a080008b18b118807208002d701fa9480382c7b440054baab74004608000ad03d8f080060b474400ea61a9d00072050b74000c080085d016ddc803e0d0e9800600801edd0032a8801808092bf000188800a0bdbf40006afef48003c02d150003244ae2400828eddd8005008000291355a883d60850c5700003c8048080b89300171c808c0801ca30025548028152b14004273f080005649d3e4007e08008150eb168800a44325c0078,
  0x5e045c0022619740005604a68c006c0800599008bcc80480800ddb02f4a48064c90234008a5f2f50003c080020904bf48804208017f501beac801e7fdfb8001a0800223083c0c815426b59c01760800fef2c59d084ae0367bc003208002395bb590813e08310130009c48018080070902450c800a08003e5007d10802608002f92a71848012080128f002620807c483f18002c0a0c6d100001080406da1900038064120002e75b2bc001245f960004208021f1067bfc802a08004d5117ee880020b7b6d1000004802a0800ffd0025f080540800c77033cb8800a08004430a293c801e08324710000a88018080017b00c2b88048080276d001d58803c08003fb086040839e080103f01f78484a886bb6c00060800a6f013a28804802a738005a080002b08000ad1ebcad000808020a101fd5c803408008c3021ffc801408063d9000e24802a0ce0f000be03ae84002a1d44e00024a94a48005c,
  0x2baab40114050a0c00140806cf500064480640809bbd00366c805ad40b38002476b510001408027d1006248800c08018b9009b9080460d93ec005c034cfc0018080af990088648096129290000406d39800020a7e6c00100801afb0174e4800e2a7058005a0804369001dcc804201b2b000ac08009077d8848801e08267110003e482f441493c012e0804c15003e0882520802f45009a04829aa82c80002230ff9c002420b2b4004e0800059080006d0484f9004268a414001211169000a80803daf000d20802603e7440006080109104bd78800a0806845002d54802c86b724002a080135d381148803a0813b25000864800c1800007db18fcc0b6081d9dd000cb08046080076145db24801e074148001a07b8840064080181d03963c8002080097705a7a880543ddb6000101d84400026080501d00fa5480400800c6d00330c808c080eec1004e1c806c,
  0x98d30004808368290001208074567fe803d201ad34009c080820900961c82c408260990000c48046227f28000c21c27000060e031c002a0803ebf00129080a2080028100776480da083d5bb000538801625fa040018d2dbcc0006023c1000b40800089080025f0648790054996de000029c32a4001c080016702073c800208006a3d41ca0801e90f2a4000a080246b00a7d08008024e80002248e67c000205eac8001808e6b8005a6e8f5400ca40e0c0000808052bb005b30807002f6700030080006d9b6d90800650268c009c1216140008083c8d50001dc804609b9d0005008337790001f080340d58b80054080045d00cea0803606e37c0014080269b006854803433e1cc00620354200112415194002608011fb0516d0801c08007eb31d2c8807a181dfc032a06b7100172083fb9900021c81d4,
  0x277978004608055c00c60803463027db080740af9a8000406f3c00098197ad0001c080700f013ea8800208d05b500008c806cc75aac00a208000e3080042502d3e900de081813d0001ac82b80f8f9c01a81d67b40012c73a5800140802a6b00163080280805d4f0010e0804e5bd36400060840cbb000228802c08022730491208082080a2950002c4800e07f400003ca3c628005808001330208c8806c080056501aa00800641d5f40146080371b00165881360801d5d0ee0d4809608000b508001072bdc7100685e85000024080c0b3007738801e0800fa704e7dc80b208059e30002b880d408e99000662956dc03a29941e0002411c4b8007010000255cdf78802a0803cf700513c801a09e4700024080bb4b0008d8800a47b1c400246ab60c002c082b4b90000a4802e0b1be8006c0801105023580805408150b50032e8801208002f5bbcac4803e0803c53000bd88064,
  0x80160900d6ec800e08158410010d880420800fef002864805e080635f000d388026080e653000764807808005c9051cbc80e21e4908053608009d9005da4801c080007f02592c801e034878000e08003051178548018080152500572c804ca6977c00240801cf3043fbc807a035468000a0800e7d050c64801485759c002e08063ef0066f080360843ab10002f480560800b89002b7880168214b400480c8a54000808018eb00256c800a0802ccb097428803c08000bf704f408020086300001c082c057000258800e0afdb4005e08016bd008a90806e01a5c4004608019ab000fd8808c0804159034070847408025cd0047d883d004a4d8000e080089b02dd64800a11e578000c08000474f84e08002487064002808025d90097ec810e08023bf05cbb0800608018df000f24809052bf6c001208000fb08001c11564e100080800aed5100d0800c01ae2800160810f070028a48002525cf8002e08009c70078b48032,
  0x786bac00020800851004178803a08011a10ad70c807808696a1000024804808012fd042c0c800c239dcc000802586400120a6567f000008801012ce28001e0a6224003698aae0007e42ef1c000808030370007cc80ee993a6800320803ba700fc1c802820349c00324eeda00058080064700e4f0801e059eec0002080018d031e7080340800a630b76a880420c1a4c00900460d4001208009d94eda40801208ba5f500008480a2080010d01060880360ed5c40014080867d00052c8018080013d0975d4809a0800a6100ace080bc0838f510000c8846c0871e79000030807a87b9d400101cc17c00120814c63000378800c9dfbc00020080238f001100801c0800269027c18802a0801bf711f9c4805c080732b0024dc809008006b91a293480b402635c00f00803143000bd4808808008e9006804801e7c9d28000e08024af014c84806425d04c00b483ca3c000c,
  0x99c0400ac0832c650006b4807405ec7c011808001b7080025f02e3ed0014c0380c0190080132d000ec480120f0fa80038027928005e0800a7b007284800e082e5b50001c081960836f25000444802a5e7040002a08db12500005480060805b19000720801808001512a45f080200482f0003c0c5fc8000608016070144c480540251b401906debdc03086632bc00e4045a84004208016d9037828804609360d300000c804e08001df08005db016b6100c803823000100d497000ce23d9f4002e080014b05d9a88098361328000601eb9c00469a05f0000e0801e0703466c80700800e6b6a43f480260820add0000e881cc08008dd363cf0800208006471ddaac8004137ed4001414e0cc00460800d3f015ab0803e03f6ec023a0812eed00046080580801cb5007d10804212bd84015e4bbf5003662559d400180c7ece5000004800408006fb0551348060,
  0x80359905d048803c0800061080051507350100320e72fc00163ea33000146113c8001c08100150000f08030080006508001f3336e110014081be5d0009f880480802bf9021778802240cf7400bc08079ff000c14800c08004b10069c480d235e88000bacbec4c02a0081554001c0800a49007fbc80720858249000030803225c70c003a0804087004ed880d2081121300042c80a2d0e1b00014c9cc58002408059ed000c80826208001072734a481b80824de500044c8082080013d02ce98800c058f500006c3c804002c596d4c011808014210bcf94800808042d3003b9c80040806ae1001b5480080802b69001064801e02aab80046254634004807c53c004203892802a2080d48d001e4c815c059e4c001008009fd0337ec8060a354140030031aac0038648af4000a3a3ea8003808286b100018880600813d05000fc880040805461004e60806c08c35d10000188032,
  0x8008adce959480dc05df9c000608010790096a88032080040700d2ac80460842259000138803246951c001208002a5d988e0800a2bafdc002a08005e7014dd880060c62dc001e080079d0aff50802c23e20800820803b81006c548078080566b000594803c0808cab0085a480141183b400300805ad301b6a48010080244d01866c801e0801085038e6881b208d316500002c826408434d500004c8198143fcc00e8080109100ac14800608000bf0ed210806c84544800064f0dac003c080ce8f005214806c7eeb14000866e32400340817b910002ac831208110870001808038080023b12a550802e080013304662c800e252418002e4adef4000e0992d79000020800602e004006420583c000e0199f000f0a56fd000123cad3c00460801693013f208014081ea630000888016080018d08001c100e58d0036080321d0197a080320800bc30015dc805408023dd03c9f481d202b7d002dc,
  0xba1f7100000481125b5918003208008dd0f6a4c8006082a98500012880042403000042080084147c5ec807208000c1080015d086bf9001a0477640034a2f8dc006817f4f400100256d4005405adec007e100002b20b908807a99bf6c004608026ef0007688012080007f08000b52505e5007a2a0790004808000e905eb40801008003470c5b20806608008ef001fec84f208001d303b55083661a6b2c000c3295ec000e08000a308006a30271d1000608035bf004394801808309110003f48036bb96b800060aa73400100801f67002db4800808c4ac00b40806bbd002d3480340800851002e2c803208007790442788012081247900045480101952ac0018083a840066080121f20c448805c058a6000302abc0000040801357001c68801e1ec2f400740800dcd003f34817a08003d77ae8e080a2082a0890002e483222719c800500833080174487190019e080e9b9000994803c,
  0x809095004e0080260807f190012948030020b3400467e4758003c154f50001e22617c00080802b9703452c8010081705300098480067b487800200800c252ea49880ee0800059080009d0a9ac5004a0800dc901ba88850817af18003c081962d0001208032082ae2f0007cc802e082bf67000420801808000830231308030077790001e0802803000654807808000b308001cf118a65006c080d4f900782480ba08000290728e88168085308000806ef38002a0801f910008548006914d080012080156b000bb4809a080fc970024c0803c080006b63c138801a01af14002a0535c00004049e18006e028f1c004e087e0b50000408046080af7f00b31c803e08002f53b1058801c04938000c60364d4008ac49020000207321c0126142330065410481800180253880010241c98000e080071f00293c800a08090fd0029e8802c08008f900251080304e4a30008a,
  0x8019810ed444804e960870006e5caa94003c428984000c166abc0024080814300056c80660ea3d0004e128bfc00e206fed0029008000530b6f3082be035374010e0ebf480030080015b08001df032f790052100001d080008b0a728d0002113810001008014e301059081040801b250015b880280805215007008801e0802cdb0006cc80ae6d37a0004e0807db70026dc808008085d500071c808a0825763000470801e0804f7b001084800c39736c005a1ae618007009f9d590000188048080063d05b278800603f534008a0800a2101b588803c0802b3f0056a0802a17d8c4001e08073e7000e1080c6080089b1ce35480d208055fd018360803e0539bc01fe08b2f1f000028810c08000e3074250827213fdfc00065d4ee0014e22aab40032409120001c432f1801286bf2780042085bf210000f480cc3b4bbc009c080f2ef00098c80040808da70001ec807e,
  0x803bb900c144803808003fb0230fc802e284b80000608e850500003c802a081a0e70020a080140e19b80016080016f012c9c802c080a2bb00065c80fabf5980003c080356f0005e8830e994f1c01ce082761700025080d008f61000481a6e20001206fb1c0054034a04003c080012500db6c803c080708d004cec80320801e9504be0080b20d2e1c00140864b9100005c80060800a630054e8800413c620003204a93c004e16daa000b808001b100b0d083bc080089f01119880ca08001bb01623c80020806511014da08054080a2f700054880060591d40154521b5c00600fd76400805ad964001e02a09800240c5540009a0812505000504802408005d50032ac8024064014008a08050fb0022f88014dad1c00036080a3490007fc80429993b000480e20400012089e05f0000ac8034080b23f000384800e0804297008e7880584b8358001e,
  0x1c2d7000460800a2100198c80084df55400341b87e40002a82d28002a080433700195480460ea8b800080801231010b28804234765400ba256e4000aebe77f4013808fa5c021c0800a7b002d1480160804d59001d7080080dd180007608164e700035480b0080a079001f9483a00803e1100134480380815f0b00030480423b2f00001c080038b293b68802a080393d00216c801e0bec38002c0801d8700382080640c8418001a030d6c003c43e9a4004008087770136bc8006294de000180903b3100003080d2080033b015d2c802a089116b000078813e08021410ca6bc80fe08000890625408168226fd0010e648e2c00a8bfb51c00300ced7c007e25c528002e0882df300003c803c08005cb1834a4800e081efc10003b8825208012c12e97ec80f6bc655800769821f40020085eec00220e55a8000c0804783000d20802a,
  0x80263b00f30480e2107bb0001819d2200032080cbe9002b2480060ba3b0003c100001312603881300801ae300100882884d440800204675b8004e07bdac006a246a9800c8080137b08cc1880160805387004524802c01f06c001208002f545fda08084080da1d000ec88040081942f00097882b4020b700040080ceed003030803c09e5c8005001be380090080017503fb9880361a4844000c0801feb006974801047e71c0036084292b000048801e08059f502d354802c080adf3000284801e0801f1b000d2880820322d400420800191022ad080080800ae5001580803c08000df07cf28808422280000125bfdfc0082080143b0068588012082904d000a8c8168080035f017afc80a804001401bc01c80c00620801609072da8823e66db24036c0801b4f0ecbbc80261da3c800101b5fe8001808010c1002268800608283c9000084801a080f0670002a8803c,
  0x443b0c0012080214103b84080100805071005b20800c0800e5d017c28804807cfc8000808071d10002f8802a03b38c0052db61b001280217a0001608009350bdf6c8098486f7c02f82e7dfc007201bb1003381d7c800190bbf020001e0805b0f000eac80140809409001124802a080363700077880940810b2f000d808008a6c0700040080023b07acd0801e080094346ff448042080045d3cf2d080440802ce30059c8802a08000e511420c800408012af0482048026080003d080080f053601008208088370012b4801a0800fa10c324881fe039374019e0800cf1039f70817808003ad5055608188080085300e510800a0443f40036a4a5d0006ea54244000a0800f4f00e0a08024354378004a042d3400820800593343bc0801a04ed04001c08001850c1b84803e080189b00c698806c0806e330003808042080094f029e0c8078080aca900298c808894d0f4002a091278016a,
  0x8000ad0595988014020bf0006a02f46c00ce0800869010220802a081460f0001dc801008031f70677ac807406c3d4002208000df01b48080020804c21000a64808e08008151e462080660803daf014d9c819e080019106bbf8804a0800115046edc805a0800727003b90807036e730001802b800002012ee40006408072670007f8803654156c00ba097f68035a0b09ac00b0080102b001d14801208366f700022080163f5784001208002ab00bbb08020080365300e71080782f6da0001c108d38011a08086cf0115ec8026066dd8001e5f22ac000c19507c005e02a2b80020029518004e0800c5f0013048132025d38004e0800d0302e1cc80be080001d080002f0ecac1001a04679c002a12efa8007004c5780050ac812802d6080002512ed4480660800a130094c08004180048001a08f4c5700006480126553a0004c080e81b0004088032,
  0x9b81d4007c8c40fc0008019f3c008e0801b2f001c38801205a3fc0018aa6a8400360fa6f8000602814c00320802b6f06e318802e0821e83000564800201d78800d87c33d8002a01cafc0076205c6800c0080018500d368832a30a9bc007808021f1102714826008045490003c480042bd2ec0098089dac900002c80a006810c00620801cc90011c880249a97b0001008001a580457080500230b0003a095cb8700000c8002bc5678006c3762e00012087ec3d00008c80d28e5878003c08006cd0028a0802208033a3000ffc80181b4adc000604c02000d806bc100032ae752c00361042a0007202a784001e08004fd08ed8080b8072270001a0863815000134802a0800c5b069c088004080015d0388808042080ab89000834806684573000fc0ab0a8047c0801acf00cdc080480801ec50200f0807c,
  0x8da25100002480ba0559c80006080048142126c80d21e96a8003c03f270003c6815580008080042704815880ca0cb6f403560801a89003c388246080023b035624803016be5400b808013d500171c8006080042d38d0c0800e0801ddb00216480100942d8100000c804201cb00003608004b10043ec80560d1ea8026a0801de1009004803a08006835c8320801458e008001c08001d303aa40806602b9bc00365934d8002c0c005000344f7dd8004a80ee4c00400258fc002a08001515973608008038b90003608110830007248094082588b0005dc811c08014b104f514847a27dc1000780442a000ca0803a2b00060c800628bd80000c0703c80018185d7800060823f15000f3c8078125cdc000c080041b08007d30037d5003c0836a5700063c8006164520004203d4f4001e0804f7b000c60804410b8380138ae1df80126,
  0x8009f7ad5a4c807410ddbc00be0a5c3001920d518c00d40aac5c00781e62cc0030080aa57000f748016080258d0ffd68807408005b302c060800cd7a3c800100837333000738800ea2f1c4000a0801fe1019db8807e1344240006284fd0000e103da4002e0814507000138808c045be00022a6707c000208005cf005cf8801c0800139045660801401bfe8000602999c00300804219007f3c800c0800b1b0106cc83062e766800be086d16300005480920806a0700657883280813ad70009a880246becb0002a0803413024b948008082a21100068c8018086670f0001dc8048080edfb000164803c0bad8400363d161800220cd6bc0012080009d26598080305292600018061410002a0801bf700e3f480320807af5002fd8800ab66de40086080035b01b38880de08001cd01c7b480480800fa71931bc80580801d89005c1c80145eb9c40034,
  0x80139301a2c0808403c368013208014d50318dc834c027a14005a08174ef001098811a23de7c01e0080d559000cb4803208058b50002f08054080abf1000338805a08007d328ba6c80460800af14b5808800c067c50006c083bc170003d880060800bf538df84800ea545d00048082ec310000a080d208337a5000064800a080dd8700034880020893c9500004c801608028c102ba5880380800371006ec88004019ec00042040fec006805caa400780b7fc4007608005cf05a0908326080042d03c43c84325189600034081d77100085880362879dc000608003e50210008042026d540054080175d0054cc8074080006b7e566c805e04f41000560801a1722d60c8018456f4c0028061b54001a7c1690003a0800abd00d2e4803e90cfe0008a0d9d4400460333c0006e08091270012ec8004080d55f001adc801e06e8e0006203e224017219ed080342,
  0x805705000b9880281807c801340800a9f01066082ce0800f0d00e1b48134080206500519480b813629c0014cb563c0172080010d080011b1cb5a100440849fab00011880040800dcd7400108038328de000180806b2700b4b08042080261500643c804008005993772bc8036178800006e08005f307aee48082080006d080061f0355e100322b2e2c00103b50a40054cd482c00660a8228000e0825aef00052c80e20800223080025f008fe90194080051b00e36085bc023538006c0801c3d001d1080782aa62000ae0c5934001e3ff76800aa080148d0012a48004080075102c60480140805245004054800c082474004e9cbc9000160761c40008080d1ff000ed480060355a8005401d6600006080060706aed480060484b8005809ac080018059d48007a38af5c006a0801e2f00aaa0800c081542b0009488006caf11c00145367740004080035b013f448026,
  0x80569b015a24813204ab6001aa0800ac10d682c80060801307005000803a0806997014c7c80a2080047f080e08804a2dcc6401e611efb800fc08003a90515f080782cd500007008004e199f4e08030495540000c080085d00a5a880120801511025f5c803ca5f6fc0006081276d000300807a020bac004608003ad043080802a076ac400203bcf6c01123dfc3801920800397005d84801808032f3000e64804e08027c1002a18801e08102790009e4802613c130007802102000e805d210023c08003b90381e8806001c5e8005808005d529dc78801a08011150296cc8060099d7c0070080183b0ea57c802a107280006808aa3000240357f800060801f1b019b7c80400800425005b8c8054522c6c01924e57f0004a0801b7f0058b4803613409000102c20b000060800ce502655c802008049970269cc8030b8d92c003418945c0002,
  0x6810fc000c142d64002c078a9c001e08001a30132e8801208678b90001ac80280923967000024802a08da3c900003080320f2d5c005a0800ed50040488058991488000604bcb4003e080006d08002bd1c9a810016af21a4001e02d3d8003819c85800340801a4d0030c0804870c3b000120ad21400123021a800a2080004309b8d4803e08122f90040a8810608003ad263a2483120800c3101b1988030080141b003eb8803c22a0a0000201e9c4000c01b5d400a8080044321a5d4802a0be5e0013e08051d302c68c800a080dcbd0002d080b40804fff000ca882520824a2500006c80ea0802c93010d70800609697dd00000c8032080489b00f400800608014990c353c801e08004270dd6a8801c27a980003c061db80032080c989001fdc8024080039788b55c80181551f4007e08e72ad00001080044d2158000608006b9232764804a0c66e800ba95605c00a8,
  0x943209000014800408019811d02748012080074f003d208008080007f30bbf080300974c7d000010800c080011902ba4880360800565002f24803c08043bd00d6ac805e130c980092ae4d0c020403b1dc044e01f410011023b6f0000408001190800347039f1900745a4ca00010080002f067200800208051890156d4805202c9b8001a080029502a7c4802a03ff500010080064100711080660801ec7005d0c80d278834000de080d27f0054e4802608010250012988004086a2b9000090801417ba18009433c8a00014070388001c080465d0016808020080011914b4c080580800f4303cc30812ec36b74000c04c8d405400800ad914ee1c808e08001eb07e18080622c0924002208a81f7000048806c3c23a0000c0e23c8003e0803cdf01d8c4809608004071b8f208072134af40010096a5d300000c80180803853004bcc80660802717000960801e08005d5075c9c800e0259a80022,
  0x9b710000408153e3000738803c080763d0009f0800608002a507f53c801208001a36c18c08006082134006e0809ab7000f988016080c59b00198c8324080e2cd002fc4808c080dff100189480a0080032903216c820608008bd0126808012d3d5c400343d6d040092080007108002570ae7310160080430f002c1081760df7cc000a02589000720800b8d187e9c800e08022f7001e708028080056500fe40801e080009d01b48c801409ecd4001e935720000c080ca4b0003688010080127d00b298803208000651c8be480340801115030d148038081643f0002b480660800fbb0087a0808e08017f500105c828208008052a444080a847109000200814be10004908030080006d080028d0784d10012080068523bedc80ee08017e1002b50810e02a09c00720800f6b06b910807e085fc3b000174800e1d0d38006c01c52000a87c7710000a8fdf3c0002781838002246d574001204a6d00020314ad00042,
  0x5e0674000c080c8a1000474802001da14005808000a70e084480fe0801fe70ed910813608004c13a9e2482b80801a3500e04c805c308bcc00e20801ca5000978806e08018770018f480280800b110089f4804a07239800420846f9300013c8048080220902af1c80521ea2c000d210ff14009808b50df00001c803c031fb4005a08005bf005740800a65fa2401040803347001c548010750ef4002a0800c11020970801a0800f173f9514809a0800241011988806608000df080010d169e9d00e608000c713ab90801e1398c4003008065a5002e9c844231305000240906ced0000188018086d6c10001388032077dac02a019a68c00100801c4b05a03c804e08120df000318804803289800080830b63000778802808870e9000138812808026cb067808804c8bc0e000e6089c50500006480640800359004c2c800808002090e1cc4800c080bee7000334805813002c0020454cdc00b408c1f400ae,
  0x80232900634880420800119080032b00d8cd00d208003350088e080d26d1334044c108704006402a4a4002a03cf18006215fb6c0058080275f00597c80b0080acd9001ba48144080959b000544814e138e10008c08000df1844988012082c89700071c802a0808baf0001c0807608000e501656c800c081e973000c8480480803cc705e554801808020a10fb97c80320808f9f0008088016085b3fd00003c800208001850a7df880340805eaf008100809008002410800493008761001a0800be101a7c4804006f0e4004a19be9803ca32d4a4036e111598005e0f714c00082c58740024080191b001bac800a10bf00005c087b5bd00002880b80800c25607b7881580800125058c58800608008a5040c34805e08000a7080048101ff21002a400bb400324a8b98002a7dbcc400100238bc000e080a05b00f058804c0879e43000180801e08033ad002f7c800c080004308001a320a8dd005a0800c0b00dcc881c44165d0002e,
  0x8000f1038054801e365fd8001e08003cb0637cc809a08a3c5b00001880420801f9700468c82fa08361e70002708008a2148000340801a7b0076f881c8c1dbc8009827f998000c1e04400012080028324eb7c801618e3d0001a08312410002548070145d34004e0f45c000143e2fa80054080078b001e10803a09d83c00780544d400180980c4000e0808af50041c0800c95373800a8585e78000a080064d009534800e763198001c8333d001b2164e9c033408000e3027594800808181f900010c80780800685043acc800c027604004c83f43c0008081a1f10002cc8036a28c680064080406700d4108104081354d000478814a08000531a5ba4810e3d6138002e08a2fa700005480540803bd1001a948020080266500673c80361acf78004208d4c400120800167a13de0800a080004905b4ac8066080060d008c408036080096b02e1f48006,
  0x8001850538c88092163a2c0040080214103a974807a080a493000d60807e080008b01dac4819808008f50190c482c808005bf01d5ec802cce948c02ee0e3ff000f628486c003a0800c31066cf080242da698005a03083400120e7c30005008006bb13c670801e080c635008f3c802a080134f00d9c0801c927cd8002466ad40003c12e80800360807ba9001c8c808008003b31505a4809a289698003c084ff000360bc57400020800c839158c0807c08033fd06a8a881bc080003b0610b0814411506800600b3478001408069b3000fe0802808000bf015030802c08016b501c148803c080067f8e8a4082b00800c0711f760803e0811b130005fc802a1fe4f0001c08002dd6bb8a88044085250000c080033d0dc3d8800a080098541a6fc804208034910004e0801408d6dc300005880c40807ce50044d081b205b3dc00ca08009a302221880540803085019710806e06970c0060,
  0xbbe8400600c428400f8080103d00121c81ba56112000da07bd8400f409dbb400500809b35008be480b41937cc0246080033d03c2b0807808018e5112c00805864d490001e0522e400146fd9cc0010080017ba679dc801e054990001a0807c930023fc804c08002ef005c1c8096291738005c083f8f3000260803008014bd006b80801e0800cf70731cc807804bba4001c0e6a24001a0801edd002818808208002ab099aa482400807bfd0122dc8360191184004e47338800240800449006e40816808001071cfd10803e67c7e400340803b2301f2548150080026b02229c807208075f50026b8803e0800185080037100cc650006080004f0800137999d01001e518894002208162550001808026080365301d1bc800c08067df00fb3c80420373e8005a047b1c000c080029308007e100739d008a080010d078b688046069a8c003e0a1b70b00001080600825aa7000110800c0800abd45b2588070,
  0xadbe48001e0803b030013ec8020080766f004b34802e0800059035280806623265c016804eda4009055a40c03804ed9dc00400285e4000863f32c0024080121d01922c800a08219fb000288800e08001750ad954802a22cb68001e0818ebd0005ec801e08177b3000a1083ca100c8c0072019ba8007806b8080018b01df800060805471001ecc800208083d70003e8800a05c634000202d3d0008ad9801400480803091000ac480100a59fc008c081c30d00023c802498394400240cb96c0094100003bb905d48060123ef40014200b54016e0805551014b18816808003f513c658816c084effd000030803617b404001a09eae4f000010806a0802e0105d8048008080052f22e3ac805e080164f000d5080129b885400440803b5f00088c801e1de3a8000c1173d0003a0433440018086c6670001d480120800b9b001d888072,
  0x8001a3093be8805c081d3db00067086d20800a8133e8f48138080c10300256c801e080023b03ebc0801630e8ec007e08001cf011838806008018a700427880321c14940006080fe7b0011a88084080856f00a9a0807808014e70a9270804e0801843128a048034081533b00141c800808018b304310c80160372f0000c08066cd004d28803c0802f2705ee608042029a54000c080183500636c801408071c9003c4c802808005d50039b4801e082c681000090802408024f501d29880601159f80054080017b0760e0801a0260240004080224f014b14800c05cf9400cc0814a350004d4804e45ce58000602c58c00c0080002f05cf1c801e080a74500159080140800b4745deb882140800095080010d051f0102cc084522d0002c880c408001c10df1a0819a080b345002e8480780800c892a50ec811e192a80008a0cdeb4013a082083f0006e8802e76020c002a08002dd008ef880260801b2502ac7c800c080011502948c801e0824e090001b88028,
  0x25c4400f83198ac004806a77400060801c190bf8d88058a10f880018089a4350000188012080003b08000ef0407f500020800269530540801eb8a7940034080150503c3b480182be99c009208124ab00036880900be0e8009a01f74c00260802987045b7880160802e7f0008c4801e080015d024240804816bf9000381a7d40000a04437c0002080983b0069b880240800167038ba080a21b531401a8ac986c004408306e900054480e408000c13ca1cc80ee078ba000920f866c00f4085c687000084801e396d9800661218e4001e08391850000f0821608047a503cc3c80c82a6d6c00e21d1ff001080801d870f0cc0800e08cf947000034800c080129703cd8480180804e0b0002d4801217b238006a03d3a4003c5add1c00420808021001728801e3672e4003218b128001208782c001e0800f4f001d6880be080013708004a300bc950012,
  0xb648ec0054414f1c001c08004ff9c854480300b5be4000c0805671014e14800c0800dd5001e84803808bf9bf00008c813e70504002680800b112a159080080d036000103a4640000608039e50003e48086081d4f1000098801807620800b22af8dc00440800239050aac80840843e370002e48046080607900331880aa080260506a9dc80ae026f7803e808014b7014e68803c080580f00228080300801b4f04d8e0803002cc400008080048101bb5080840a3f48001c075bd0000c02d258004e01f67401460803c110034f080060816ac300010480be080003d1443a8801e0804e17000dd4800e08050b70012b080d6081b1cd0007d4803e08005e704a58880ac32139000ec09e0f800520246e4000808000b589053c804215e5c00024083a7e3000488800402f550004a080038f0cbb6c80be0800199040e608002080263b01ff54805e08beb9b0000608014083cfa30005688712,
  0x800a93070da08054080006108fcb8804a08004fd059d7c826251d7a00212080db25000c74806a080386f000948808c08001850a99f0806a080059f4c7b74801811c0dc00360419a000600800a3100e520807e080099b0209f480180a75bf300000c800608007d3b10738808a831a2c0048c33354018e32df38000a044454001809fc0c00149c9e2c002e0895e0000c08020a1005028802c080f56b0003b0801860b900001e07f0fc0010265cec008a080018d08001c90e25f1002a080119b072864804e09636000600801cf9049c20800e3a589c005808002dd025044802c050ac400c4408ef4006e0800f7f2437b880c6139ccc02ac08009490bef9c82040800065092f8c817408032150005b4800408027b9001a1c8026a44370002808001251daae0804e080443b000474800c08132eb0029c4803209d9a9b000008810c8f70f0000c08005cf040e78806c06dec00212,
  0x8004fd899f7c80c6080003d0b4240800e088e00700001c800c0807c3100daec8010080017f08001b700da3500120745380006212e440014ba4de4006008005c90d0bc480120815677001990805270cd940026080150b0169c0802208048070012cc809249a168008e248b8c00021207d80010796c6800de0800137193e6c820c0818d750000bc806a388650006208002c51add9c8018080159b00e8b4807e080118300b20082520804f6d000f2c84021778a80006083835f00004c800408046a900f984800c08008e9dbcfcc800c080169300458480020305f0008808013d900f000802624f4cc002a0800ae50434e08022b52dbc0030080993d00417c80063744f0007e107844004a04ade00010080016f014700800801cd30007611fc4c001e089d031000078803e08035bf0012bc8030090c7c0052095fe8007e08017a501b9fc80680800cb50382cc80c40800cfb002fdc802a,
  0x2aec68013e1e02e401120243180014080033b007ab080a8d4b120002e080030139621c800608003a1afb9d8801a098d7f9000014804e084c6630001e880180800a93002db8801007e378000204516400180801f1b0045ac802e0801a510019c880720804eb5029d5480140801c3d000a4c806a895f08002aaf695c00a808014e322a13c80f84fe7240286081061f0000d88018024f48001a08308710006d480cc84a9ac0100027f540162045c48003808026530006c8809a5affe4011008012fd00256c800c9e6864004c2912040038082d5990003c480120802cef005cc0803c39b30800100a6d5800140800185025780813c095bfbf000018802405a3c00036080310900087c8008072adc000a0804bdd007d1080d4a2980800c60800ce562d15480fc080042d009c1c80a008023f9000aa4808c085826d00002c81c00806f11002c04838c0808a190002e48064,
  0x812ae7000c6c804424f5bc0006065eb8007c037350005608008ad008744806c082371900058484540800119032244817629469800ae0802a8905281c800a080204703dc08800c08000b5148a7080547f14d8008008000710ca088801c08000c1032cd08048080224b002f40807e0d7844000208001612ea540800a10c7dc00aa25104800480200d8003479f620002c080003b68ae68802a090f4c002a0800a7f001b208030080011509218081fe030e4401c20801237064a0080220800af36fa704811608006df1ae6308042080521300055c80044dd33c002a033e10000608000b302268c814407ea4400e00803c850156ec80ae9c8900008e03822c004a969590006a08129af00041480080804d2f00525480943237b400a2080008918f000806c22a9e8002a1b02f4036e08019331f1a588076bd11c4005608026c300062080885bea50014c,
  0x81c39c00b618ba7000641edd2800140869b53000040800a08004931717d4800c17ebe400e00801fff009fac802e0260280104081d55d0000d080108742900012081a1650020dc805c0344cc00220815cf1001bf0801a080ff85001cfc801c3f8d6c0006082f339000288803c01f440003c380b98003c080092b0054f080080805b2500b9c080ca080026b6c009c8104080cea500056c80fa08003e5004e3081b8080ee67002a4080040800b8d4a15b8805c0800d1318ad80801214e12400cc1e2c1400c40b484c003cd8696c000208000a7112240801843c270002e3287dc009803748c00fa0801ef7061dd0816e0800a6f0b237481c8082c891000b34808629ffd8005208049030051548020336f7c012a4268a0001e0553d4001208001eb38a0008050047620009a04269c003e081028f000350804208002871f24e48018174cac0010,
  0x4c81d40006080a457003318803045721800140803a51000680803604b764002819ec9c003c080079d0735e48122081bfa700035880480310a803600801c2b000f5883ae0285dc00ac08018430e6c4c803008003b906c084801808005c900345c8006042e28002c5dfa90000a08004a922a7e4801e0801b23002dc0809e081663f000acc801009aad8700000c801e0800529a633c8800c0d7190003e08002f5010534806c08000532cbb2c80840bc99c00240218fc002e086cc2500009080060c849c001208001f701d3a0806614c2ec003c080e177000834800244aa28003a090e82100003c800c36438c009e045fb0007c0800a7f009d38801e02f6c4014a290b3800c255eb54007c08015f70015b484a6080f155001fc080960800c070035748042031750002a083c883000154806c08006ad7607e48022c5682000a20801c4b028fbc803c038d540024,
  0x197820003808008690038f080226d1cac008c5d36d400600800b895db0cc80ba0800e090087a0817201a07c002a0800a6f0ea6188092272df40070080875900021c80620815c0d0004a0817e080d15d00542483426538200090080000d0800083295801001e080017b009714800e082e7c300015880240800ac101472080b8735db0001e080289f07cbfc80120827bbf000c30806c0acf680002083818b0002448012043bd0002408056e702ba78803c08b32df0000b0801e08080f50011848040201894003808315eb0000c4802e16c1280008348068011e0803dc905b3448026080f2690004d0804c0800fa1016cf883440800f530ac330809a0800a8b447a44805c25aa4400a208006f70494e082583de1d0026416dfd800c4080142f0f10e0802008040df0003e0800a90b0340008080156700ae4c80160a00b0007a080044500c8fc8018056cb4001608000b3458580802a2aaa4c000c,
  0x61b9c002a08001b70f0438801253625c00500800445130ff4855ed72ac80082088ab57000084806208103450005f080469add3c007a08000834a5430811a21d18400e401d6ec002e08acacf000018800611b80c0008301264005808007cd1579bc80020a0a185000008800a02fe5c0030a91f64000e0521680010470b08010403da90003c0881d9f000028801608000c108003cb022f4500320868cab000058805a1a67dc006007dbe4009a080e8af000e4080240894645000018800208019a303113c8112080213500d0b0806e019bbc004e0800e2f00c36880ac0800eb109dc8081260307ec00540800d3f202df4825ebd405001f40a1ed8f00000880ae08eff400fa104bc800448e909000ac071238008025460800160800779ce8fbc800863ecb4002842e0dc002605af20000c08025010c10e8805a03e92c003a,
  0x1f3d2c00d60802e97015e1080142947b8001008008bd091608800e08004bd08004cd0034c50030adbbdc00b4080898100058c80b20800be900300080480800be19c4b90825206b7840396358920001403f6e800ba080025f0b8acc800ac9fa50006e03c0bc002a080122907f940805e0800f170014048030080033d157d6480846eb5e4001e0466200026080570500374c80480806b0f0003f4807e025af80076094382100000c801408000a3080011b023a1d006608016f705d2c880723d593400180d2ebc000c04de040012080151f20c938802808006f100eb68802a364fd400200805d19003a0483fc080072700403482a008022090c073c803a08011a500e5f880740805045001060814a08000fb01cf6c819608030c705b6208026080062300281c801e4fb83800300800455065ba8801c128100001a0800de71ac6d480100800355022ac480481688dc003008010c100585c801261a4d80096,
  0x800fa7009a148170131e4c01306822b4006e080103900a2a0800608104e700024480302a2aac00100801b7f012bac801a0816a810000a08064080014b0dbd08804e0803761000bc480140813153000b2480060804a390008788010080025136a5d8804e210fcc007e019fb0001401ab48001e080012508bc64803c1a97f4001ccfd95c0024080022d027fe4801e081d4e90000a8801e080004316dafc80900803aa90266648300206ebc00020808f590087388042080115900fbb480240fbd64004608000df0e2380801e03390c000e080015d2b3418803c210e50000a08205930000e48002241d78002a080b1050050d480b406dc4c00600801843001de4805a0844ca70000b88174080854b00028080ca0800191026e5c81c209bf2f300001881042dba2000120800cf1020d648028b1c894001808009e30047ac80501ae13c012c04519c00fa080067fd4a6f0802611b3e40024,
  0x800ae5491acc803c0800257583f14802a02e2f0004208200e10003fc803013e54c00421fa1480090080fbc50001c88072080009502190c80380bfd4401680f3ae400600820a5b00048480a0080793f0007d48062843980001e0810ccd0013f4800a3cd290004e0838c8f00056480500803be100512c831810195c03661620c8000a0bcf7c00060801105001f38802a0239c4002a42dd10000c87bf5800364d613c0074087099700005c805e64bca800980479c800520800089080025104a2bd005c08178cd0004dc8088816294002a08000b508003e5019789001e0202bc004208ebd80038928b080022084a0b3000234800208069c100f6e080d6080026509bbd4804ed66cc8003871930800881c210800a4a0ecd00174081fc4f0005c8801608044830004bc82780a0174003a088a88000c0800017080006bb2800100aa080063d193a248058,
  0xa32ad10000108084080128f01b0f8802a19ba340024081f58f000554802406bbc4005a0800ae504a71081501865f003d6080474b0054b4803e1c60480030025d18000a08000c7189cfc8030080042d52e6e4802670d4f800601e43e801080806713010e38804c0e7300001802ed700048081744f0003c0811603c49401c2024050000c01ca4800fa4a0de4000c0800527003f24800608037df0476a0801a0896ebd00001c8064086147b00009c81d60638c8043824c1a800940803e05001aa0800808000614c8dd0801e0800095080025f0188e5003c111944001608004cd9a7af0800603e3f4000c0800d79005b2c803608adfb7000060801a08007db00d91c8004282d2c001a0a4830000c02f518003004b7580022080433900054c803c0878643000024801a0414880034080319f0349208024082ef0300097880840819c1b0000f0801408047e10094488016,
  0x25d0f8006a09db5ef00000c8024098094000e08129b5001f3080060804ccd000d34808406e7ec007804bc140034080038b0cedcc8042080005308005f303a02101a408193e10007f88138081898b00145880565477e4003c0806943000854800c0800065556694802808005ab71e9a4802c080ae8f00049480600803167007e7c803a1a9f10001aaffffc001c0270b40078092b25700000c803e02b55800ee1da2dc017c080b7a9004724809659997802a423c97000180803d1f000540802a08000f100ec948038080187f0eb99c800c7f59dc003a0800ae70020d080200808c810055d0806c080059f00f1b88064068f10006e080026b00d80480184fea24002e2442a8004a03a874004208001cf0122f080dc08085eb007a5881d6c9eb04002208001bb00c1c8814a0737dc001810f764000c08000831b36cc800802934400f40651cc007808008150085bc801a,
  0x6a4520000c081980b001338804e08072d900cb0480420a1148003808027c1007be8801808001a50097588064186c00004208247ff0004ec80842dbde4006e0800757009fb880640801877000cf080260803199001a2c80544c33fc003a02fd4800420802065000984800e08e79800420806f4d000ac480fc0808dd300907480b808000a304836c804a08006df0082588016033dec004e01bd8000fc080444b01042880a875907802de1e3ab4015a0dd3b802c00813f55000728802e01d97c006e369b30000408005bf002928805014709800660805945005624802e080480b038f40805009f1a0001208020b900281c804208001cf00e1b88072024cec000c77225c0094080002f08003df09fec5002a09b280005a080c739001a7c802a01ff08004e08226b700111c8020c6aec4003008214d300062c800a06b6e8003c080089f6f38d0808a17847c028a,
  0x5d0584005801aea4001a080013708733880ea22f99c01c8080040f0065bc811230aaa0000c080b501003b8880188f0c58003608028610149dc8036080c3d100378080380b7ad0001802c6e0002e27990c002c39bf54003021f5fc006c1ec44c003c0802737001124806a3089e804c412f6e0004c0817489000ca8801e080040705256c801e08002a107edb08008080008925cc00807e1ad6ac00542a53fc0034411c0c0008080d837005f0c806008058f1003ecc801208003010193008052080eadf00251480b441b6ec0030080072700be5c805a025aa000082cbeb0004e0430040054205b8c005a08015f700599880e808004271aa73880720ac344002c08041bf0052c4800a08000c5108918806008a3f9100001880e60800ce300221c8042080035b0080a880300805e69000358860c08011c30167b080aec8b04c006a06db000030,
  0x4cbd5004b20800a931d224c80e20800fe900238880de22cb6c0030143c4c003808230d1000bd4804208015c102d848805e546d740074834adc000a08016af163e6080a208008bd02a2ac80746bcd64004c11a7d400067c7e50003005607000020ab82400a80250cc005e080071301ec6080020800dd3093e5c80280803701019b9c8056136fa0000c0828d17000598801208108b3003494804e6d22f800ac01dd30013a06c2cc002414da34007c3b69f4001801d10c0510217b84006c0287dc000208082f1007c30806a080062f071afc8084080db910001ec818e02dc5800403e02980030030f780008080015100e58880220848d070001448068167d4c001809de140016a53378000808082b100209880e208616c00aa08069830163d0802a0800209011d14800c080a693002b548012080ddfb000140805a,
  0x5476000284f73d0001e04f41c00b008008e1007ea4800a080127301b8a0806c311e08001e434d6c001e075090003c0812db5000408803c08008e9089fa0806608005d102358c802a06eb80006e0801567288224800a0800d4f0062d080140800a85033d18808a0cc40c0058080567500153c80d214e8000054083cb803fc3012600032080417b008dbc802414f67400460801fe1003348806e0bdee4000a08001e7009108803e08000b52294bc805e906c0000080809aff008510802e08002e307086c80028858b0003c0389c800760800f1701e81c80ba0807a0f0022f8800e0800b57100984806a08018e500175880080a6c280016080d8fb00086480081e7204006a6ba888004a08053ef005d7480880800b9b0029ac8020092bc3900001480700c6aa4003e53489800e40800b5d3b012080068764fc005a5338a000b4080e5930000f88034,
  0x29a29800960802203020404802a05fab80016173274000e06a82000160800047192c248066755a180056081341d0000bc805405acdc00460805f800b408008f50424e0804203b7b4000e081c5290002c08094080050900d098804e03243c00ec08030a907873c8118080048100fffc82fc080221b000fec830c0802e8500a45c80640df884003e080019108003b3044f21002a0c2a5c00300fe7f4002808257230001a480480684e400780a3bb5f00000c80080800239013de480161594e00030080026b6f5400806c080008b08000f103f349000c082667b0000f080300800c5f0a4370809808000e5016580816608006f701b354800e08363800120cb0fc00040338f4002608002ef3172a080060803fbf001b6480280800709003d7480de4fbf7800c8080008b080015b01c9a90126097294045606218000a8c11050001e09d84c00ba0a3a800048081842b0013108108,
  0xc109340040083a0270001bc802008012530db9d4804602a120000e088aad300002c800437d2ec0014033de400e23bb170003808024cd02fda0801e33799400e8080d3690064ec8038044e7c002e0836df70000a88132080e917000a1482841688cc01fc0806d6101f614800208018ad17cda080060ebec4003c080080f007c24800a080025700fac880ae1d613c00a808001250ceeec804808196b700051c815c08ac9b700006c802a0801945003900802c08002650062788006080260500225480060800a930c26508054080089b050a588064082ce0015017868000140800035256958808405b0f0002873e900004402faf800780800fb300197880f4080037302f0a080c208030a3003964805e0872181000120808a0700bc02ba0ee29801da05209c0096080468b000f68806c08008cb061b20804008005db0a58a0804408005cb00dad8803a01b2c40012080006508004c7042d81014c,
  0xfd5ac0030a62164006a080061f1202b881c2080127100375c8134cbebbc003a0800985a94e0880440209b000061004a4001c05f93400021cca18004c0310b000c20800257cbffbc8082a6bc7800541b7da00038080280d0005b0805a080d235003d348006075cb0003a453a5c000e08006ad018aa081780800ab500dad0803e647bfc010608001cd13fcc881640801d7b02fde080a20e886403ca0801b55099c7880540801c4500a260805a081280b00015c803208053410024088024498f40000c29af880006085dacd000124805ec48a20000808017270336d0809a891144004e0800e5902e980804202919c006608013070013b0801208004a900531c801a080afab0001d88018400a7800d603768c01ec0801ec10205a4808a372570002009deb1d00001082c208009e300b43c813a01d55800cc3e2b4001720950940038,
  0x4a5fac0042c207b8003a1dc334014498f574002a1f73880044022bd0007008005510e68b080060801b8300558c802c68bd6c001208000a3080035b0299d9006a08e4a6d000024805409aa0bf00000c801e21bfd000120ecf040096080009d04e840804e08004939142bc800e5e04d800580497280048522258003c0643b000482175c0001a0802fa5008df48070080d4e300168c8006a258e0007e0b61e400c604c7b800b6081dfc0054088b67900004c800a080d9b5002610809003d290003246826c001ca1e35c0066080d4950003d880600808fb3000738801a0be804012a1a59e0004e01c58400680441dc0472080a0ab0001b08014062eb8001ed09d8400764d5f800096080440b0164f4806c080179506771c801e6b5140000c0801475000f7880148c78000048080abbb0004308012,
  0x80dee300018c80420800d870690f0801431bed8001c0807d59007290801a08026c905d2bc804018b09400180803cd100a1c480420802e0d058698800e445c7c0184109c44024807762c03602b43fc011ab617a0003c0836dbb0001b8801c0802605007bf080962800003822ee4c0660805345000618803008108af002b38802a08200e7000dd4802cb5847c00d0079b24000225d1c800280800599032c888006080025703339c80120814b330003d8800e2b5cac004e08018670624d080460802a9d013ca4800c13b72c006208000efd008b88094203940003e3c961400840818bdd0003c4804c0806c55000aa48006080011b09b958804e08261a7000954824e08069df0014e082824794f400ba049c2801860e7e1400720804f6d037af8801208011450024bc801c23cb5c004e08001e708002dd05808100cc08000f1058488804e080095f70e39c801e7a24700036bd660c008c,
  0x3ab5580020080a463000158802808145490001988036303354035698479004d46458a8000c051a900022080011b2277e4800e03b890003406772800440801a210098208016080665b006b9480480827c9d0006e4801208009ef941880802c9a8b0800ba0801f9d001f048016040bd8003e08908400100800fbb0010a480660800f31000ea0802005936000b408fa380006080a295005d5c800a3cbbf800182c2de80096049bcc0032080127901d6488058023a1800020805c2f00038c802814889c00ea0801d630027c0800c0800595118488808010c5b800c40829431000360851203209c02d608090e9000310807c0800dab0033a8802002b9b8004608070270154bc80381d5eac0036080076100571080040801697001a5880480810e8b000618803e2ba984003071ed1400ca080246b0084d88012080003d08001bb0691a50012420a200006,
  0x8001fd1f0240831e0807853005a5c80820800b7b4e5d0080780800dd53b409080126d16f4001808029a100381c80ba080b839000ac880320815133000794802a08000b50d9550800c0fcda8009c080015d08007cd00adc1006408000f100fca8800215d33c003c080083f008ecc80060b9e7000280289e0001e04cfbc007240ae80001a08181810003a480100802cb304758c808c08004eb004ff4824a080004f080006712318100d4080033b038b28801008002a18759e8807408226b10000b080ae08324d7000404808417f494001c08077710005f48164080395b000be483e404a984004e083621b0007788018070ef800160803c8500384c8008080050b01c52c804c08004a30065dc802408ad5c0008047f5c001020640c00ae0800cf10b3d9080620803af3037c6c8058081b6cb00093c802a341fe8002c8984f0006408005a7009b8880b46c5b20001208039b30144b4802006ba3400540800f250029d4805e,
  0x8004eb086858800a0991ec00081540c4002a08007130046a080160bf67c006e08001d3142a78802808002090e32f8802a0801f390016a48030115e3c01b808024af0079dc82ec08013c309bd0c81f80800515086a6c81a0080022d01165c81d8084384d00006c8084080215900ba8480080803ae10006148006c95bd800100800935002cb8800e05441c0052080309100f2588012020b7400320801cb701706080060800b2905488c8018080179b009c44803465ba1c00ae08047bf002fa0802667b5cc001008003b304f9bc807408012d12199ac80780802dd3001244805a0803f65001868801808060f50126288018080044f096d28801c0803d0d00d110804e080101f0571bc81b0080040f0824c4802c0811081003454804e080014b9b72208064200cb8001a08010510035ec800c0ea2cc0046080024b08002690074410002446744001c08000b3080027702538d001225b36000140801efd0020c8801008001f3018618803c08002e300f7e08230,
  0x80023b01fa588008080028708d29880360800ab50036a480d008717401560803ec30182d08038080040f1d3a80805e08917e700006c80320800c070018208030080056501b40080a809b8700046451c44003e08007cf00653880529a0af4032608392c50002f8802201b5ac0038625214003a035490005038ebd00064090f48008c887ad0020247dd8c00060273000056bd43e4000403ffb4001419f16c016230ca60006608005d53ea0c4801c080003d05a8648012080b647000348800208100070005e480460812d870001c8805c0800de745fcb0802e08000df08001f7063f9d005408001c10800251008a2500c2bfbbb8012401c02000502d1180029e0826b6300099c807a01c85000340804d800da0bf254002808176b90005ac805c5523f400dc08115930046d481e60800cb9006018802c3613f0003a08150f70032948026080adcb00bbd0803c,
  0x816c87000434801e0a5b5001000808ba3000ed0815204a5cc00a828a01401204a5cfc0036adf7b0024601dedc01862cb558001c0801e130804008042b1945c004808013ff0af71c8018080733d00057c804e080337f007020802408310df000408803e277bbc003411ed7c005a0d29c00006082960b000c3c800c0c608400a208001677a34a8800c08adf1d0000c08044081721b0010d8802ed4526c003e084128b0000a0805a0885f400be080062b050730801e080032910ba44819406e6e401c60811f870018c081d6134044006608013eb0aab18805a29118400ac08006533d731c804208015490356b880182d39d800a80889c090000788044080007f08000ad049db10018080015107390080a808056b100b3b0802a080b3a500073c801608001910a4850805008042dd0004d0801c08668590000a880604a77f800e0080977f000d7881480874335000078802ab0e3ec001e,
  0x15508400421543a000040801337016ea8805c0506e0004008001af00c06081521a8a44048a080d03d00049880420801cc91695cc801e1f8df8005a2f259c00480807d5300777c801a0801f9701097080520801981005154808608003a90158808004034de80074080283d007e5080102a7470005a1a78f400080802f810522d4802a08540800586f5208003808057010004b88082080090505910c806e0e3bd80024402ef0002a9ef9240024080043f1ffde4805e0802185000df88084080772d011bb084500801d8710a850834408104bf001be8801c080008b23fc1080a8080005908001377bfc0100200800b2904ce40801c0800a9308fc28802c0800ceb117070806008010a302f71080960801279002a44800a081d0770000f080140b1238003007ae480016080085d01caac808401f44c00260809b1d002cd8807004fdb8006e08023450018948016080013d080017500ffc1000804e4900042,
  0x80f8f90000f48082080062f79101080022c93540046080001f08000bfaad0c100a4085f87b0001e88094082824f00027081a4080295d00286880f608008210defb48056b6e6100036019aec001008018ad00f5ac80386a264c0012080316d00be90800a26130c005c0802f0902dcbc810e08033fd01844880ae1e1774010805e4b400a6081ddd700027081040800bc30343a8801c080ecbf000f9080021dfc5c0012c97078004e293ccc006405b20c0012080067f95ebc0802a0800107105d74801808036590390cc825ecfa800017c08013ed02645880a00f8b3800fc0804f49013e3080ba192eac0056069250016e086bcb3000154802805948400c6b17908007a3e5774000a8533b000140803c53010748805e226a9400061fef000008080137b02dfd0806028f0300018054800004c08001df2ef788804e08718c00501278f40024,
  0x10cac800a60820a8900009c808054a2ac008a69ab68008e080012504c2cc800c082050f000ef4806c057ce400080800581050014807c10cc74000608029bf0062e8802c06e560002e08074e70112748008081b10f000a34805a0803acd000b808052180000d34d6f4803c0801d6300aa6480a80f18cc008c08033c100073c83181f07fc01da4fc538000402775000200864a35000050803608026ef044fcc80040800e4b00351c802a44b7b8003008242b70005b8811098ffa8005e080014b071d6c8006100002f055140801808018c700303081080800251060780808c08006c500f9288180080d393005188800a0ac7a0f00000c80269788f8000408ee000026215eb4003a080595d008340805408006f105116880b4810570012616a52c013808001b17b620480266991b8009c02767000301177100066080f2bf000e3c800a0389d0004238fe8c01ac,
  0x80082100bd1881a0138ec8002208011d1009c6c80261000011291f58801c080019901b660805408358af0001f880f20d91e40094099709b00000c80240950640020081b3a10004c4807001a22c00081fd90c0054047efc00220800281006558809248c9c4003c133324001208040f704707880ac080038f01cf50815008000530ef1f081b60f1224001a0811351000170806c03ecc800120505dc003608df4b3000038803c08007d30152f0801007fe90002a0805fe70078fc8006080e8eb0065d0803e08021fb007b34801e17a4580012081548d000a6c803469bf04000e0801741049ff08022b4aaf4019a0aba803000008800c180000708000675a212100901fc1c000240809d5b006bf8808a1fae6c00dc08003cb00a34483a40803eff0003d480c00fd16c00100e340c0002162ec000180811a3b0013708010a315b0004a02f3a4003a237b880038,
  0x4e20cc001e08016e10047f0800a0448ec0090080204d00f2f4802c6f3c4c008a15e050000c0800ddb020e4880520320f4002c80a9a4002a01ea280018460058039c080222502db00824008000f1080011b15ea81016202711c002a701ea800340800257395700803c08001070dfd88800208035170126648012082ebb50008e08064ab5808009e1af4dc00520802f51025338800608044db017ff4800c23786400720fea90004e08000710800281026545002a0806e150005408050299560003c08002cf022a1880a607eaa40072080039704f098803c080037715840080302371e000300acbc0008699b914003a08015c503d740801ab354cc0004080013705589c801e0800e21135198800cb9f070001a0803ec30049fc809a08008f5008ce880120bd96c003c042d8c00a2099468007208005db0f696c81d687eea8016c0802077000d80812c,
  0xc97c4400180800df30012cc802a0910593000018800e07315c0034bd63840032080f44b001180809608009710026fc80400364a40356022138019e0d4444003a0806ac100034880500800f1700165880721042cc007808000c108e0c4802e0801f750b67d880aa080e7e900616c800c0800af3490eec808e0800fad0161a08014128bd8001c074c4000080800175102e30805808022bd03ff00801e080396b005cc48006061d580038080180725d6688048080c5a10004b8803a0802753030e9480aa080028731ea708082059fc40018081b1f30009b480547f3944000c7a457c0030db3b9400980800a492b4fbc83e808015910080ac83de0800f2504a2e080a80a5090001808287fb000720802a0807b9b0004148008038e9c001c0811ce30007bc800808011270028c4801808ea93d00001c80660807991004198801e0824f5f00009480fa06fbe8001408007730521e0801c0800b0306b2f8803e,
  0x80d2b300082c804601fea800b41254c0001a080136d0042c4835a1cefb800589adc8800da02345c001808001070769fc800c0803f4100092c801c1c029c001417b7d4004c080433300a6d480480892ec0008080238310cea480341e3da4003608038ff004440803c083ef9b00004880a40bf300001e080089b01d7c480e80800fa752bb4c800e082008d0000b8803a08211250000cc8014080075519c84c80dc080008b08001a30286bd00480263dc018c048d1400f80d7e5404000801c4b02150480ec1f23bc0024097e94003a32e578005a085ddc002405f09400f60804d95001410806804a260000c0800ed552b7788046080004903be5c80540806faf01cd4c8050b53e7400060800fd30013d8800c0802beb0005908046085e240008080247d002134801e080e83100048880760800d0175e10c800c01d8bc004e08e248005c0c1160003a,
  0x1d5f000480779c0001e081fea90002bc80fa08000a31a33d0808a080070962c2ec83f608000fb12d41080020800c5b0021bc801091c2240014082702b00017c800c085698100005c802a479198000608001fd09437c801e083f6e5000050801808000bf0a95e08042080016f00efec80c0080142f008d94805812843c00540801a4d1b8f1c800e08214ed0006288010106bd80054080b8070004e0807e0801d7500d9ec81da080064903423083202b0ff00022080cdf70031448050080260b01196c8028080015d00e514800208002f5009568801c069fc0002608003a9003fd48090080100f0294bc80820802653085b308036081032b0001d480360800a85007818801a08107770003c48048026cb4001834898c0024080d68700015480ae080b387001de0801e085294005408316400820594780374080201b000e30801c080035f08004b1010e7900ae0801aad01251c80620ea6f800160b592c002408000fb0951b48008,
  0x8000b50ec080804608048e500f9b4801a080037706464080ee0808a8500a8b4806ea65f38000a082b3d50003cc801a0907ac7000040802202712c00560800cb54fa45080ba080062f00634c80e4080079f00517480400801867011934807e080552b00049881562b355402661128a001de1d8374010e0802da1000c48809c129e10008c022ef80010086f4970000a8801a080056518b62c805a027a10002a08087dd0070cc800c13ecf400281d981400540800c7375e3f4801a675128006a083f2b700012c811c0802afb009734804008348650002dc8230080154905c76481361f6980005c084876100011880340800b150566a080780870b9500003080329cf0bc00280801e4d00086480120800101033798808a08001b701440c812613ca5801b60827dbb0000b480d4d399940030080013325a4a480160800dcd00121880ec08e52d9000040804201c25c002808d81c000608011ef0e59208008,
  0x820fef000318802009d948002208011d73c9474800208100ab000230801c0818afd001c388018254fe800660806d4f01803c80502e066400d6092190003c08013df000b88800c0198c0002a0d1c4c007406b88400c4080006b0800209051d45000e08008e1016820800c0805989007d7880300372e800fc0802a8b06685080a0142ad0023ad42074024e38ed2000340800d550104e882887e98e8003c08002698d0db0808605fe1c00100742d40002029500002408001af024328806408004b133ac508014041c780054162260001e2c4ab4006a08003f5004050803e0eba1400163c2598002a0808f690005948014087ae01000164804ebe16b000c60842240090087e76f000034808208000a784b5e082420dd1f400c6080035b01b17080580800d3d007860800e0821e6f00142c803408008e1088b3c8018139b0c003e6949700018,
  0x832ca500013080180802627000700800c28f7a8002803ee6800260802b55000c2c820457991c029208538bb00036081520804ffd003f5c825227a9d8010212403c001c0800b5105f334801e08136330001e0801428dea80016082f9ad00009c80120802b31002f58803e08000536c440c800a08994e7000018803c176460002690446c00360800595080089f003719002e080f21b0029048012080fe1d000768802408517c90000608008080020b021670802e9a83e40066033e2800265b698400640352a4029608350b70002f88096080371b00085c800cd47a84003a082885f000870801208000df04ac9480fc08039eb05265c807869aadc002a08000251b5610c12208005ad002dc48016080d16b00222080120801b3b00627c801e20a9000014080061700cc68802438d71000a20800a31004aec80de572bd0031208340d300016c811a0800581568678801c08065930003008002082f78b0001048052,
  0x8007c3029180801612a3ec001208017d5003cf0800c398cb8001e080181d003684803008000c1073e9c806808009d90026bc80580800fbb0024b4802a0803103001188805a0822dcf0002348012080027701e270800203e0ec005a080035f05af0880180800139080064700f41900540801c451342c080280440d000420801c19047a24801a09eb48004ccbb560002c08017a520be288006093239500001480040800dcd3b26ec800803fddc001014973c001e080015b080059900de790038cb53580046080015d2c4cfc8042d1c56800aa08054d100e5c48028087058b00012c800e01fc18007608003df013284805069b33c00a6185c10042808000c108000df020961006a08003a10097148042080002b080011b0e4be900140423e000040815e9f00238880180804b07021af8808a248664008a080049300b88080480802e39011670800e080020b026be4802408045ef0335cc80280800137080036d028a6500320d5098000c087bfeb0000408048,
  0x83375500020c801601a0b8000c234cf0001250f244000e08005cf2f33f08064108a6800c2080175d006ca480360800e1d1f7ee88012043db4028e0982e80096080562f00424c80120801fe7007658801cbded9000660804799003e6480480801b2300147c802408000bf204e6480180800ad900fe3480868d4f300052a8e634008a053f58039808002f90213288228080107300278880162c0d3c001e551fd000060cb10c0038080041b0052fc8040080fc0100222c803e08012cd000cf8804008010a51279c880060800c0709c144803008000e9013e3c807204f90800300803ee70017e880681a408800ea08005e7006a0c80660805e2b0024b8800a080028108002f900d7dd004a0803d750015d08078379120001e08075970009ac800408022630cec4c801e4fdbe0000c0bc598002a1a9ebc00e6039bf802402d71f800160800c5b00558c84e608008cbd145108038,
  0x81ae030001f8802c3c4190005e0800053080082702b47d005a0821137001620800c080ed0700019880180805d5b003ca8805a08020b90015b4806e08000c7029998802408000b39c40c0800a080430f0520ec805495b65c00c8084771700003480880800035270f8481f2080001f08001195c73010294a76b680050baf89800301c9238004808014b100113880420a06e40034080031d02709c8138080067f52755c8012080055d003c78803e1a297c001608003a9057ba080ae080071f38154c800e1f6b08000c05ea90006a3e89ec004408034a50078f4802a516b20000c08063d900081880060c6094002408000ef0692148012566a10000608012bf0859348042080235100f440804e08002930c6044810208004270042e0803c0858db70002a8803c08047a5001c7080540805111004018813008019a901b6a8820008201fd0001b8807c31a9100096036c9c002c348214006626d4a000403838200086,
  0x80004708000b51e79d5001a1054b800a6080cd090015e4803c08020e7096c0c803c080114504053c803608030d1093f00800221468400360800305066f70801e08019990c7444804e080166d000da8801c08000590800071424c8100120800bb70164dc807a03b998003c080159100ac308028080012501b120801e080038b0085d4800e639e78009c080048b0129d080a25584240010081f8190012b481a408007f706978c800e0459380006616c540006999130001001aa9000d409cb1e700000880700803b0301585880262813540084084f9210000348018c3d3b40004080085f0046ec80380223cc00480fbaf400521f2c4800920804efb0343c4805411d46c00481b53cc01720811213000d6880060373d4003e08045310028d080c00de79001780819d9b0005a0814c080c0d90083a881323507740150024974012c08001b7014224804c0c464400205b1adc0016,
  0x550458007a631a8c00661a12f8040e08011ef0141a480ee1babf000207d6ef0000a08000e303267c803e0808065002aa0804c1a5cc8007408020510302e080420802f7d01bd3c80e871a1a4003002702400140800b7b72f434802801cd04000e080b4e50002d880040800551003bd0803606d17c0050a54384006008098dd002e1c805e0804a41000f48805c6fbed0031c6db9d8000802bfd801080829591000088836608080230003f480780800593c604cc800a02fc580006083e44d00006c8002025f5800640801c4f05d930807808006d9014820819a48e324004601c7a000260809ef50005cc80220804d1b01a67080080801b2300e38080180382f00004080035902caa8800e47b4bc0006033ee00004081d18f000138806604c1ac003c0b166c066c02ce14006604f290000e0b349400060b8da80016,
  0x801da50db4748056080078d00273880360cc769b000004801c01a754002602e10800b8080364d008e688072088d175000024814a080103d015ab0806808004a90bc1e0806008024a1001960802e0800e6b6d2d14805451672c001a3a8b78003c08012b30062b0800abe9d4c000808a382500002c8006080cb3b002c80865a080303704a8ac80060813b6d0001408046080092531932c802c22b4fc001e024b20000603ae1c003c0e702c003c02f684005202130000060811333000cb4809c526ca400180e8fa4002a08004090070f8807808014e700f9d88014080039704b0a080a80ab5b0000c08002591aa15880d6080a91b002f4c801408175a300265480ba514550000408079690003a8800808028310005d88028080065500e238802a08195df00084c801e0933a8003008072d90002b8802413fe900002198afc00045eaebc00860b04691000008801008000610377e88018,
  0x52a500222019ba4018a080315d016ab880aa0bdd04009c4952b40034855834003c225da4000c986514001e0800eb10836888024081756d000ff0850401bf18000e02b98400420800ce502f608801c024a50003207c97c001004d304001e08003970f65708036208ddc0014c26224000c0802519006eec80180ca85c00540800bb900c14c8078baa92401c808002dd07e40c80fc3300a40126082f7af0004288028080c019002f28804e0800fe9001674800601c290000c13cc980008080017f4614b880640810979003f60801a0e1134011e0800097022470803e0cfe14007e302998014a070ebc029808033ad028254801208000e303a4d0809008c7f000180800a6f025d40800c080008b03e058802c305ad00088080007f021840802a0b0ab4001a5b2028000c08002410062208094080016f080028103cd090042,
  0x8181d5000b2080100804e1d001380801a08d8c1f00003480180c6d3f5000004803408001f70ae4d4801e080082901696880080801609008c1880545efb400030019960005a0c5cec001e087f8c7000050804e025e4c00040800cf700239480020801ab1000e98802e08808f700012c8032cbb858008425a500000a1426a4016a4f7fa8009003c478014408060bb00d85080fc0846b35000298807c0a9f8000c008005bf12fc00808408010c907d838805688bd040070080121d01b0e480361137000086080008305306c82b80c69f4000608aa55b00002881da0cbbb6f000004801c0803edb0528cc802a06c828009608092b90004bc8014080103d00f7fc802e08047ed0028c880500801433023ca88012c2147c009a08002e323d5d0803c708498003c08000830b5620804e08002bd306ccc80720df260000608007eb0dd25c8032344b30000c284288001c08003a10b49608068,
  0x14f4bc009c02a56c000404ec9c005008129430041ec803608000a74322c08150084d19b0000e0802e24624c051e0807faf000d4880160805f470003cc8044080191503841480480a8c44001c96c954003c08014750382d4801204fd10000c0227b80030080025906451880065c819400148eab4c002e08010f300151880360786b4001e08020ff0204c0807e0efed400500801b370869d480585e6ddc00960800a81002ec8801e08025270185f4805c08084e300157c80780802e93000f8c802808001c100af14800208119750000d0800a05e3d4004e3e12a0003c08001a50651a8817c2992d000183440c0001e0803055024f64803603a50800ac93c9c000663e2eb4004e080015d027fd880361bd164003608054a9000480807a02b96c00a008016db027ccc808a080055d0188b8858801e138001a2566c400169327480014,
  0x94720001e082368d000ebc802403cf5c00a008007c3009d14807a08069b301d998801808098c3000878800a15a5240014080e8db00160c80103d1814003c0800acf047d9c8032281cc0005208006830579248020063ebc006408002950135fc804a28f8800040098400010a02d314001804325c00060804dc9004ed0808e1ce9540032080263b034490804e08182b70005d4800608001a5026d38802e192594006616f32003480801979003d50806c314778006e0306ec01180800313bcd84c82a0080629b006174803e080ce650031908006c63694001e0800de70039f8800c0816d75001c3080160807fc9002de480060800c830d5f488008098c78007808000df01e1788004080bacb0015f080500812815000310803c08023c5003e488030080765500ea3880720800607005cfc804608018eb00b3588044022c60017e754524001a08007d3006ef0802808000c508000df08eda1004a,
  0x1fe38000a08027e3051ec4801a0800517040b20805a080314b007f3c801608000890468c0809e0589c400602a05fc00c6080422900293880286b67d803fc0805cc30225f08026080017f6c398c80160801ca306e8388044453e90008a080312d0107b484623491f80016159ffc0006080ac61002d60800e0bd940f0000048034080689f000dec804410a1d4003a0800c610be3208002b61d34005a080944b000328803423e2c00036080b9dd003e0480200942be9000014801c08174f70000cc804808458e100030c801408000e50d3b44804e5843a8006a080007f0b5254c00608021b30152e880d20804e19000a148012081090d0006608032085d9590001b480102add4c0008080167513352c801045deb4001801a6dc001408139b50007848034080009d02d96c81aa0800d03166188814a080838f000ec4809808713c0076080051702d16880180dcf380080084a1d300009884d82845680014,
  0x8015f7001974800602352000a80635d00032035e0c003c08071cb00041c8070063b1c00320800e09047330801208029ab08758484360de4e0004408297a1000178811808002e305e698802447e620004a208eac0004080017f015444800603a0c8003e0807d530006a4801e08000c51dc54080040800d81005ad8803611c67c00540a75ced00000c80b00a20ac0034080025fb90154811601cf90009a043854012808005ab0155d4800a08004a90032b8801a57c4cc006c083e7e500052c8046046f800008080025900a0f0805a08020ff001c34801e0d5980003a9d06ec00f208028f707712883000b2478000a0800bdd00399c800c08008690850d483f6080a03f0006f080180800e5900b7608054080766900b3e88044154eb00016097a99500000c80a20829baf0000c080aa03d33c003c0291ec00880807b1900ac44801208001251e0840800e9a9c9c001e,
  0x801d3f15cdec80120a82400024056718005012ad38009a080072703e7cc801a08008a51665b081f00800017738b7081d0046f9000880800a85002520808c0738c8003c08431b70000d0814ec502a400360228d8006608005d505af6c815c0269ac00140808e51007d5480a808003b305f35c8004096b64002c0813e650005ec805e080b8d5006150817408078d30085c880420acf44000208075eb000bc080a008032cb0027008050082647f000fe081561d13040102036a3001200817383000eb082620801e13016a1c80186b028c001a08090170005788052081643f00011481280800d79003bd480100800f31007104802c080a02100181c805408187ed001fb48070080ae4d002a0c81084c9ca4001e0800d01045d38801e08024670af16480060801d990c9e408056080014b01ce1c80360569f8012008002810544a8800c05ae900042154ab4003433c36c0012080015101be40808a,
  0x7e9f00002087e58900002c8070080058f00e00480080801e8f0088348006133db000de037064007203293000540806e810005a8845a08006a3003b34800803235c00ee03b838000e091a21b00001c807008043f9044844806833b98400340810b5f004c2c8032087a1970001908066064d2c001c08023e3001be4800e08a642900007080420803d85000d34812a083a3250000a8801a0800fa31ebe5480d008001070bccf4801e0800be900658880120801b3b0330548018082fe2b0001ec801a0849f810000a080400800f0d0016e0800e080085f01caec8048085a5650001048034080310309dca480b6080006d080009d2bfba10126083444046c08002dd1d6244800c6b1b34001408b8be50000ac8052080010f08001cd02a8b9010402e6100102ab9b0c0132080a427000d5880700800043057288802a0237fc00302a6da4000e1106c8008808006f1004218804a0800265007f548036095008008e9df56c0054,
  0x8549dd0001f8802c59fb10000a0801ce1006b04801a080028d008a58802a084e8530002e4804e036db8002a09bc6c0018080017f01031c80121b971000460ac993900000c84ee03cab80088046b18002a023f7c00f0360414021208010e706eb608058089d7e90000f0803c73eb2800140800161100bd0801e080022d08596c802a0800191032840804c0815799000288801e08007bb40371c801a0801e0b001da88054021d70001011c370004456fa08007e08017090080ec801e1f4f90001e371bf4001058f08c001a081ab790015e0809a081f00d00078c80bc4698c404de08003f109aed8812c40b36000020806aa3001784801203dda800520800ce51104cc8008072b2c0082649c80002a0801c2706af2c805407d87400360800527030fa8800602ffdc009208092c500291880d206429400480fe51c007608003b32d1518812c,
  0xa2a3e300000c800209c7bf1000008805e3d01c4001e051a80014a031ecc0048080004308002230f88a5000805a394004208011d7017708813c03507000080817c0011e0800c6d0049ec817601b60800b401b3b000ae47f104008403ff04009c0800511b6c36c802a052b40007608001850708b4801208029050c59d08084080006708000e95fd049008408233230004208008075c1000840800fb5496f488124029640000e0801d5302c31480160800e7d00fd98800c08007c90c5460801208019ab0602ac803008033b900d4c4805c25c4d40262c5a4e001bc08a3be50000188120282a98008c070c3002860c087c0020b2189400728460e0001008008ad056f40800c0801a170f8f5880080c40b8001c07bf60000e0633dc003c06469400304d948c007c0802777000d74802c08003d108004cd0042ad0060035c74002e080030500b400806c,
  0x80006b1ae668803208174bb000bcc801c080107314aad4804a1599b8000c0800757005630800a0800551cdefcc804208024d900b0b8800c07ea20000c9b27b8003608000ef0561cc800203ac2800820801a2d004164810e0800b8901231880201542b80046d5692400027f1f68000a13ebf4008a14130000740809995000508808e08009a32d7cec80c0b2746c004478ad0c01feb722a80048679568001e08015c1002234802808001fd0800409017365004805a8dc005408620090001ec80ba529e90005608d5a400404f503c00380776b4000c0802ce9004a5c806c0fee0c00ca0800955003030801408017c90924e88070090867f00001880380809e8700066881a40801139002cb081b620ac44001808036d1029a5c803c27935c0052081e44f0000a8803608058d3000714802a0800cb3051a688030172cc8007e080025f01e68480da08005811bd6d88226,
  0x800049080005304076900480ae0f800700800265022188836008013ed001a58805c7dd0700342794f9c00600801fa50074cc80e8b96fc4003c082c1350000848062080024b029a40800408002ef02b6f880120801997000a44803e06d618003a0281dc004e123b58003e3d6f64000c409f3c00ae0800cb90011788004085f6470001b0800c080016f012bb880261abec4004808b34c00a608003df6148b08026082092900031480340800377260afc804e02ca00000c6faba8008008bb680042080f1e70008148004080538100303c8054080307d002eec80120800f07055230803645957c00080805a670019c4800a0b0d0000120b3ed4001e18cae0005a080597500056480d4158bfc00a008039a7019ddc801e0804b49031c0881faa8da440312090e30003a080232902becc80740800065080020b04a65d00540835a6d000164804e0253f002a6080b2130010348016,
  0x8001670f93ec808208001bb08001cf064b01028e2ec44c02760800cfb01cff88044080017b040330814208021a102ab94803e0a2efc1000010800a01c3d4001a080eb61004538807c0800ae70cd3b0807e03384c003e49c288001e13e73400de0802b4b027f40809009fee000180909c39000010801025c4d0008451ef28005a3b7d740032c1c870003a0801db7005a54805c0804f7b01122480ac084c6c026c080036d0b9cec82bc080671900044480f008024af00da04805c082999500020c805825ae8c002a08002dd1616408038080094d06b99080640eff88001208016eb000c0c800c2c7fcc003603c060001a08004630178cc80ca0879e950000d880ec080cc430011c0805a08018d10014fc801e03e4d0001008052ab000e70801e067014001e0805fb30002888050080274d000d588042088afeb000104801e0801e4f0023c8804008012970019f880420817c57000d5c80120800137533c10805c,
  0x800e7100f9a480300371cc00f40837297000084806e1ca3d800dc080374900063082940344580008232018001608055970113f480060801cb500e4c0800808000298ff150806609838c000a08012b90d1970801e028794000c08009c7003d5c8030d0e8dc00a4080b1b30006348024085265100006480220800f2900dab8803208024b500087480120800241129d408042028814018a4c86180020060c08033a0800683373b9c819413d00c015a080618b0004388014080036d08004490082f100128d4e3400360800427003d60802808004251c00b08002080078d8d67cc800a08005150048d880560803ebf03b0248028080006d059844802c15d63400240803d6f00042480902006a4006408026590018e480c20801e2f100750800c031df8003a080044f00897c80140bd19f3000004804c080009501de8c803001f80c001e08015d70273d8804e084b5590001a48026158a2000ac8f91480062,
  0xa1ce8035c5bd150000414ee18000e0bf45c0022a7d8b80074080009d0ac0a0800410000a32e65188038080018d4fa078800657d12400c602d490001cb2cfc80026080003b08000a3068795000c0b471c0036061598004604448400081bd04c006402855404589cb71c0030022ef4000c02d584003a492d080030080292104666880180d3bd800c80a835800a032df18004e080360500216c803857dabc006601e37000723c274400a8031f0400c4019a34010e080013d0179b881dc1e32c0006a0800067080015d0628a5001e0800557044bb080260800b8d1848348004081517f00032480120802e37085bd880622e83f4000a0805f7701afa082700809589000480817a080009512eea4811c0800a8b002d2c801c0890ae1000054800c97cd4c003805cfbc000c01fc9c0030080044500e09c8048,
  0xba1858001608009430058d480140b7e6c000a090240002040000027c14cac10e080094f00f19c86dc2270dc0014080619d000404802201a340000c0800ffd009af880188c9778003201e31400180b84e4001e08157d3001a98807e08042610021f4801e5a5e7000162e5aa4003e618c68001c4ab7d0000804168000100808639010020800e081d34b000814806a753b100042080264b007224800841fa04004208021b30f0bc8800a034fa400ba5e3e9000142caad8001808111bf0001d88054b2baf00006080585d0059d4813208039fb0290e08016078444000808001a300adfc800c5da18400580801145001c5c8044080122b0010248022172a7000240803db5000e5884b208006ad00256c80722ab50000648f4c7800180496c8002c0a5cacf000010805214874c003c080d04b0001148062323bf00094,
  0x8001eb0c5fe4805e027b40001208001f38fdda48024cc47f40024713514007e08004070800623007531001208018e513c44c801e0809b6300021080200801b2f00631080160816c7b00017480320285e000463e8fec004208000b303a7d080560815be10005fc8126080c6eb000388801608012b5085fd480120803979042528801e082be790000e4802a08016252cb578807808000c5080010d0145c9001842b778004405855001920800c89532ccc84fe080030514aa30803a39c0240026c94bb0000a08007790715a480480800b8d7187ac803c080094d7e5d2480a80800509002d0c802a3ecf10001e1d0de400120800f5b005f70802c14fcc8001208bcd470000148052080904300b3d0803c3f52f8001e17d9240096081fb65000090802420200800320815daf000e84804608035bf03dbd880a20915e2500003c803c080079d00e31c804a6dcef8003008008535bca68801208018b30c5d64801e080034700e1c88030,
  0xa4e2c300000c806057da0400060800083024f6080080802ab908f95080dc165078005007f89800960e2ce400c408003fd00b6048078037b0c00f20800427274390801c080a1e3000498800c0800fd1339d20805c082c3db0006388016200d6c000608028bd0028508018080006d2afcc0801e05301c00300f9a14003808025810121fc81ec04d684004608000e50d2e1080981ee7a0016608006851d4264801e04d058003c0800971005fa08026339f7c01d808062d50003fc802c025054004608454a90000c080540e146800060800119151074803837db9c001c080080f006ccc80a4642374015001b76c0174073b2c007008223c30006e48044082b17d00080c819e080026b02731081f20832cef0000c4807606ca20002612bc5c000c0ce8c40034080103904c1c480bc094444003a0802c390368e8806808001af00afd880102ee888003e,
  0x8000490344b8801e853284000ece0a8000e20800313008bec80de0800e4b0e040080600564c0003608270c10000e480060c7098001a08015370c07fc804608e8757000018805605170c003a6ca848001a0800dc900d49c801c0a3191d00000c801a08078dd00a658805208000a702259c802a1c85700156093db1900000c80320f7f40006453efc8003808007f701c40880de08018c10015c480d25cd5a8011e8e2cfc004208004490360a880e41ddba00174080f0cb000dc8825222e18c0156080006d1ca86880720808e8d000a2c80501105fc009608046e5009ea88012027154003c0803857002744808a080035b0066f8801c08007090fd59080cc047508002609c02710000148036080337f05860080600800b5100974080700800a391910a0807410634800d604bd74009826feac007e083ea610000a082ca080025903191c805a0832ad10000e8801802e5e8005e,
  0xba9cc00680b62ac02f8026f94007e0801885040aa08006080078d00fc9c80c808004e18aaef4807208264370001608040083070d0008a0808c0800b9318f3c880600f2bb8005a031dec003604df1800d00526980036080089f00e64c802408169f10005dc800c080037101bb1c801233178800120800de556afe4802c01a9ec004e0f89800108324850020e09b67c01080351e40006080aeb90008e8810e305124002a0199c800062ad1c40032080501b0009b880240802cff0a9570804608026290c822c8012080004905a7e080020808df5000afc8054a7dfd4003c0802231001364807e0837bcd0000408006080b15b0001f48004089b92d0000cc800e07ebf0003c0800f7f0b25888066518ac4006ca01344018c1fd1ec010e08026ad029140803a23592c008c0801c091bd9e48396082892d000118804840f7a8005233489c007e,
  0x800a85006fa083a2073e7c00100800fa319f1dc8030080202d002e1480120815eef00034880020801b4100ca4c8016080008908000bf28d5c9003c8f3b500006080007f08000c703a2b500200803367003be48042080254f02e84080040b78e800960800a1f0017dc8026c83fc0001201dc9c0006080107305bb5080c60ea3140064019a04016a080016752d3388046080224b0a1f3480a808009a38274e481ec093203d00000c83fc0df254001834e2940002073e8800160c5424007ed0e7e0001a02c8f4004e08005170141d08066080170919b7b480400d7a0c0018289194006e0801a89142b58806c080005908d5e0c02a04456c001e080122905ae3080b20bd18c00da167b48006008007ed13ecf8801003838800320800df3000fdc80225d6cf00074080064d02802880cc08000650308b0808808011a7203fa08044080083f006f08803c0803d3f021620800c0803dc90005788256,
  0x80023308003350372a9002a082ec2b00024c803c080a4e10009fc805a080112702e908802a0800af100615c8012080060717ba40803c08055f30021d8802601e85c0070080077303d764808c0aabdc00703e04fc00060802a6d0006188030081cc9d000558801e5ddc4400c003a32c002a0804043001c08801208036310601448036089e380012041b8c002a08001010bda20804a9a5d0c000ca04b64005a0800e5d020bc080b20e97cc00420800125011a78835008000c74d8b38813808000ef0171e8808a11c2fc002808010b101a55c804e0217c80048080067f002dd8811402ca900162080080f0121d4803808021af0623b480240811cb90007c4805a0258e000580804261001290801e11f8bc0014080a0750004ac800a060438006008009c723680880841196d0002a0800aa907280480441a0c84004e031d980136100003b0b1f5482a00801a93000a8c80145e88140102,
  0x8c3e44004408142430000d48048080875b005a8c80760800dff02a60080cc080009d08009490197290084290ee000c62fd4a400de080baa30001c8805a0c1ac4006808271b70002ec801608022f7047dd8800802f4c8001e08005cb0710bc80480800035085cb4803a225e88021c094e60014608044fb0015d482380837f0300011480b608024fb011db88010081f2710000788008080417b027238800610b22c003c8f60bc00400800d0100242480022b8a40004e0802db5000e1480823005a0003e7c207c005e08008ad2cf9588006080038f56d20480a40804d9500e914800a0b7300005a080630d01fefc803c0ca1dc0024080e80f0001a4803eaec4d0004208005db00c494804808020330072c4805201e738006204478c00b8c5166c00ec0809c7f00017c800403e6f4011c0800335031cac82e8d9b004012c081227100122c82100811fe30002bc80303802940016,
  0x1f700001e11d194009c080078b002734801859aff4000a080026b12a2a88012080066501278c803c395ea40062023008002e080228512a5548038080ef95000b2c8016068cd0001e021c84002408002e30053048056087be6b000040803c63fa2800361ca3740042080ab4d007c788028080ee0900085880f687353401100807ce50033dc80e808001cf007f5c80540c066c000e06c698007608014b7002724813408111b300043480e2080021d007a10805408425f50000a880ba0800ad90021e4831a08018f5000e00811408048e500068880100800af300e17880145991b0000a08017cb0b97e480140ebd84000a080002f08124080082c5ff0000a06531c002008001c906edac803a06c76801460efa6400181d8dec02e608232000200942caf00002080125a12ac016c0705b400180824d0700020480024ef110005e08008231da48c80d8,
  0x15d704000208047dd000598801208000c1298754807820c72c004608003010052f88080084f88004c21594000ce088589100008c80d00a44e4004a6a8050001c08006c51a6d78802a0231e4016a0802a65001ab080640d91b8009008005db1adfa8858e17efbc009008030010011048006081efe5000960803013a700004a082f4170003bc800c0800f590014d480280800971001c44801a08012b5109eb0800a080db1d00486c80140803b8906d3e4801e1509c8002a2eeff40006080085302720880960809e2700584c8006080058f0578c0801e4f76fc003c06fd94001e08008a50a48108058080014b0ba2a080084d1a7000ae085ce8d000034803c039c8c004c0aaab40012080de9700018081640828c800c408015d700573080fe0800cb36e8024853208000e91ee55080d2bba07c005a93dba80074080bcf3002530802805c940001e080089f025d648002,
  0xaa5780022119d0c009e0800481069f88808808177b5001f388032111d34031808c6c11000064814a0802fdb01982081e00800883002da0839cb0ea68001e080286100089c80403aa094002a0610f8000c02e140001e0802519003c54801a08011f5094bd08018080024b00ed208030cc1dc000227ae3d4002408008150038048012d22f70000613eec40036083aa4b0000a8800c080003b08004a30d980100080812c1f0002f080240e3138003c115ab0001c0800fd10a0cc8800c0ca7a000180b553000a208072ef0196a480d208005a711d168803c080004f103bf080780800be1038220800c08019b504f158802a0801da7000aa4804e080009538338881c8062c5802be03780c009e021ad0002202c9dc000c0f41ac000e0801b910067788036080505301f33c8006028c6002ca1463cc00c42a27fc0006080002f07fb18c0740af690000a,
  0x20678800240800ed54c67608036120d0c004e36ae88000a2887a400209915ac001008385c100021c809e080011503014880900805387007b2881aa0c123db00000484bc6c319400125590e8004c475500005607ad64004602cda800860b2c04005a080d933000308801e2278b4001c01ad84005a05a2a000063d4274003c0800c950016ec803201f2b8002a0800eed001b1c805808128a10008dc8020973a2400789763dc0064d5503400f002f09400724604b8007221a374043281519001f208071950042548026084ba5d000040802408098f9001e68801237450c000a080005302e440c05008015f72b2920802e080001d080010f0b0c1d00ba622590000e08687f700007c8028036504006008000650426cc800e08c5fa1000038805a4a251c00425fdd7000400c195000384a1a600024,
  0xb1eaf0005038bcd0000415d338002a080027708003ad00ff5501d608007135695b8803054c5980046081bb2d00093c82ee08000e37dc10080f21a2a5400d0080119b1b3e04806c0bd72c00302467d4000601d7a800082f003800460838c9f00009c809210abb8005402bb70004c080079f005e688020193d680052080220900348c8008091053900001480480800de703a204801c080ab0d0001a4803c0800e5d02ee3c803e1af1b800ee080065300df5c800e0803983006170804216c3e4007c085afe30001d4812208152ef0026f080220801e1700dcec804a089192500005880aca72b60009008728c900018081f40801c8b02c728800c122c800232083952f000054803c083dfc001a10000df053cb0803408006b91ef16880aa080326300db4c818a03bbe000120800ac100171c805a080004f13b3d880a224d80c00127586a000300800097080024b0e3d0100200806bdb0007c0800c,
  0x8010fd007f108114a127780004080049d07e9c08036100007103e93481040806dcd018974802e08d7341000030800e080236b006d5480240800dbd002f9c806a5f8cc8002c08004fd0039e080a60801f7515eba4801e029838005008e45ff00002880120b7dee7000004802808019a90008c480240485ac007213b73800140c45d000cc9d12d802646ede9001720858cf100015c801a08038cf00494880fa08008bf1122cc804435f65c000a080112d000d08803c08153350006f0807e080103d12ca748012080015b0353d080260841f810001f4801c080223900ba24834a212c0801020800b9388b194800a97afa00006080075505a504807408000f108001e705be65001608000a7080036d03ac81003e08013f333893c80c60806c77005fd880764ec0b4005c49d344003a0800757335220807208002930145ec803608000e51b71d0807e057234015e0805eaf007268802208007bb174aa480a2080002908004bd074e51000c087b280024,
  0xbed9b4001e0a04c0000a03f684001e080026b0800337030f91003e08045ef0003f480b4a8f54400100807a150106bc8020080044f0047b4800608007090166a0800c0800a75ac17288084080a8a900020080287e5a3000500816b9b0010308028402e400024045dc8001a2319f4006c082247b0005cc80ac06ed3c01f205b05001104b7e500040379ef0001a0809df1004354807e0817d4900082081e00800161c35aa0808e080e3c50003548012080265300a6e080120a979400380801eef12467c8012080d2470071f880c4037f200002adcec40072035d0800300af5f8002408029d5009a3080dc0800dd50011b8800608378ad000114804421430c000c08e6e7b00002c802e4521300014080052f071f9880a0080087107dd4880de08023510038dc82120800115018d7881f62d671400360802d61000510801e919cec0056080762d016688807c089edcd00003080b0,
  0x802011000804801a2dcf5800fc0e29c0004e44dbe4006c03fbe4003c1511cc0004080040900cc6c802686ec00000408000e330da2880aa080187d123794806002b82c001235d7400046080283f0b022c806808004c1007a8c801c0800acf07c3448026b0a3a000820800fd3016c5c8146380f50004c080018504d7d886180802527000ca8808a080026b035bd480ae080201d0011e88020039938008209799a700000c804a08027c1001340803408d2b8f000078800e080738d00378480040800e750223a4803808001a51435548010080110b001644802a080015d0800359016c5100481f014000084f3b500006080009508002f5037115000c0a00b40096082102b0000a08078080715d0004108030080015b02b8b08024080177b00a0e8804e080673f0053748030235d0c03d81f3cdc01c80800d1f355f0c82746376ec004813e26400b4aae1dc0066080bfd5000ba08030080063d010e008002,
  0x276c780020a1b1980048133b58004cb81ca0001a08080e7002914801815b5540042081dfe10004b8804008001f308007b500ac39004a080008301fdcc8010089e74001a080007f1381308018b803a00010080002508000a31d0e81004408116a5000178829401d53002bc080044f003ee8800823d09800120804723000544804ca45464001e08002d7019650801401aa88001e2489540022080010708006c501af5900180830b870008888056a858640024040904002439bd2c006408008c30112ec820cb23eac018a08006ad0021788042040c5c0018775adc005008000c708002d7049ed5003c080384100202c8016206070006e080568900a92480be0805855020238800e03430c0012299b8800780800c610012588094a77ba001e008004d5c9fea0828808001f71107f0802a058ee40050080089f18f5ec80468d09f0001808001b7008ee08014052d380046,
  0x80006d468600801e05eb0c002408000e504a6c4805004f42c0046080040700fc908038062f2005581cb710000671c41400402fe97400180852c7b0000cc802a4855e0006e01f544001c19da9c000608012b934dd00802a080017500e5ec801401ff7c00820800c110c4680802a44a0e4001a0806c670135f880100807b35001488804408027c5009530805208006471061f4808c16197401360801db3013278800608002e30abb94800e080b82100040080240800251025648802a08013910ba53c80646a1034004405f99c004686b2a800c008016a90051a881b608005e7058494849e0590a0000c16eca800ce0801139002d6480040804091000fe48044080013332ae54803c455264004204ea60001608235850000b48002021b50001e98d824000c083ca4500007c801e0800b2d0105a0800601eb5400b2080d7b3007d10807a05bcac003a,
  0x3058e0000226191c0034080033b07e27c80060800445221028801e07a3dc009e08007cf288f50800a080013302ddec802008011630253b48040a96e5400d80800f1700c51c80120e7c78001e15b31c006608453050003c0803e04561c009c15426401080500cc0066080028d0231b080105bf1d000bc15aa4800ca08014710013748008085635d00007c807001c944001219e030002a0800139307b548002057c5800522ad3a400542aa5b4004a63b138052e07e01c003c0803d7b00100c80700800bcb7eba6c801e08000b508001af01fba9001201a9ac00180800067964a64806c0807c6900b004805c02fac400c01eed64002e0c6c78005c70df3000760820e6100030c801e642dc8000c08c4300014080010701734880600a5b78006408004ff01b4208090089dbb30000c0804e08000351303bc800c08099850015e48006,
  0x71d320000a080e6c500270c806601d7c0004e0800fbb27d3a4800c08005c95e800c802608001a30a3940806a081b29f000a2c80ce0d5230000408005170321488722101e340046080521f00ee68807408234f5001270801c080067f00acc880787527a8000c08002ab13515080180801505008a6080240833e4d000168800c0228c0001a08008cb437d2c80040800be11a0eec80ba0259b00024080b53f0001c88056083073d0001548022080a7ab00019880140c3c50005a03092c0010050424004a080157f03c6f8803a082650f00015c802608005d1024298801e0800a1f21fcdc800a080001f087438805cbca80000be03912c006c02180400120800f07003678807a0246bc030408000430e66948674080006b08000a30352e500067b3068000a080009746a7e48002544180001e080f2770056fc803472e4cc000e08016e5000c40802202ff04001a081f4630005f8802a0f7184000a,
  0x1e27000180e03a0010a01e49400ea30b578002a028dfc001c269574001e0800d13006b10806808095cf00026080120d064c00120801c8105cd5880060256040012080092f038498800c080cc9b007cd0801e08000830ffe3c800a0800301024f008008cbd7f0004c1026a80014081d4130001108028080009d080010f05fa6100740ceca8006c0802ddf03d6a0804c080fe5f0004c880a40800821002a4082585c0fb0007ea5559c002808005e7a6770c822a10001250347f083781b5300003a080187d013224804802d654000c087a8c10000548020080b9ad0001fc802850ea040042921d50004412dd9800100ba34800b408027e30411c08018080d60f000390803c08000e502218880420fd86c0036080599f0030d88024081604f001020800e0805db90013ac8064094404004a034318000c038990015a0394a4002c08fcec0012,
  0x30d2f4001808127c900109480fc3c6734008e08003296d40b8801408008cb002650805208004cd00950480d808003e5518e5c80665339d0036e081ef0d000c44801c06540c001e08003473d0da08078787e3000380dbd400040544440000208111a3000e9c802808005cb00b964801e05c670001808000df08000e50cdf8100680807d1b0008f080b40e1358002408043f902c8008120080010f00ebc080060800943016d0c82d4034eb4002a080062b48838880180416e8001e49c86c000c080009504cdc4804a0800b8905e66080120800f53008fb4806c08003cb017aac8030080e29d0001fc819c080669b002184845008096ef00cc54803802740c000a080038f8ffd18802c0800137048370802211c9dc00840c3ec400202c6a34002a085bf3f0002908012031fcc00300e83b4000c1d80f4006621e368002217b5b4004208021fb079380805002b4e00028,
  0x802947003608800a09ff84004e0543a80036558fb400240801c1900099c80264cb0e8006a08001f708002dd05bd05002c039de400b4082f3d500016c804608009a30166f8804808011590161e88012033114001a023c200076080e14f0078248012082050009008f4e67000030807e08005655b046480e0080cf37000194807e0802fa5000898823a08026c900931c815602eb2801f2080021d08003f500cf4500ea2cd9a0000a03621c00240800a210149c4806601bd680080080094f0098a8810208005db0136948004080e71f004b6c8042089528d0000d8800c0800b51020a3080660e08a400660800017080003d62812900300801d8909f4c8803801dbb8000a1ca81400540802f2701ac7c80300ae09c003008078d3010adc802a0811e4b0002588002038c2c017426470400d2081909300050880220800d5583c544801804d784006c081e5350013ec80ae32496001800e8fe00092,
  0x800773004020803606c144001a0800b1b00d880802e08026ef000bf4806e024bf80022080051704ccec804a8a9d300310697a10026c2400c8001e0805c1d008b94803402ba4c008a080066500c240801e0806ccb00cf24805c0801d710017748024980f4400765662c80042086f395000174806290db50001cd1ac1800bc08010c903eb6080b8b13bd000f008cf30b000030804808011fb012cc080080801d4b003f50800602a35c005208002a5080031300f00100320800d8d005a648004178614001a0800959dbef2080120280c4001e08005150c8b00800a0800cc7399d8c800c04f95c005a08000df80142080aa347bdc01186355ec002608533b700029081741536c800660800137080014b0701a505b01b8e5c009c08000f1010134801a33545000180800139080017501f061002ea3e06c00267af048000608585bf000184804005c64c000608004697f24e08044,
  0x80027702ef34800c299824004c08030a906587480d408256ab000994801008001851f0adc803c09ea54000c08001390223bc801808025d9003564808a4291c800840698400114080127d01024880e08f5ee800280315a8002408002cf1acac080bc0e1ef8002a59f63c006645870800340800cb900b94080a408003fd08373881f060af38016e080276b0ebbcc81c20802011000e88802c0800f4f0044e0804e08011f5000e448028080022300e6f4801e37d358000c6fa920003808f3900016093d68100000c827602614800140800a9302ab3080480801fd3000ce080126fde8c010608078dd002eb0807404b1b800123eafdc004007a3f4004408000d301947480300801ec5070f64801008038dd04b4448134080063d00425c8024081c47700163480540803e110007c48102080038f0800c0806c047dc801e46cde60009c08000a3020ad88002942bcc0022,
  0x181820001c083945b000138803832ee08003065a99800462b67dc0006080023300a980805c67167803160800161018f9c84bc080144500d554805a0ad4900014455a980034080f2410001208032080402100e594808808052c900d584804a9206d80022080033b012b348014080227f06df94801608002d7058d40800e0800cc700122c801c080006705b6ec801a01a0a80028bfdc48001a080a9fd001ebc801205d0b0008804050000a40801549036d18801e080a59d009a6c801e1ec1400028080738d000b1080448802e8005a081ca470000dc8190084ce8500003c800e0802e19000628818cd422e00036080016700babc8492080510b003a9080280c7c80001801e1b0001e04290c0036080065b028908802a046c5c00800801279000dc480100800683006e4c807e2f10a800cc0a03e0005408203800063d1dcc001403dd3c0018,
  0x800acf002004801e02d6c0008c0cac18038e0f897c00060821fe9000180801a02389c002276ae9800025a6d4c00304dbfe4010e08000430cbdc88252112f3c02460b0a08001c577f2000300826ac70003c0802a12198c00260803eb900172080121a812c0052a2f37800aa080085f00521c8090081be5d0000f4801c081e029000084805a08d04c5000018800c020fa00030080011902d180801208bb8a900003c801233e868002008ab34900002880340408f0002025c2d000b802aea0006808008c300b35080a008049df03c930811404f09801560800db700dc8c838c0807e9100061480ae03bab8011e080d98b00674480480300fc000e0800b510ae520803004e1400024073c1800ca1cd784000e02688800046828c000560814f530023ec801c08647630001ec806e0801e07001880802808002950554d08008,
  0x8041f300205080480800281009e60805408000fb08002330366690004080010701e030803e0b76ded00000480180800e1d00ba64801802bed4002a3367c0005e080046300386480060801eef00649880441cdc300058080051704f740800808000e30116b080040313980002146a1400062d5fc8004808002e3080034700f7d900066203b400dc33f7bc007208016e112c720801a1190b40060080006d080010f8ded2d06e49c7d8c000408003372db97c80080805e690178f4802208000c7012fa8807e080fd6700029480260802135008f80802e0804c73000e3480620f72a0002408016450012c880280803e1d0018a880020493cc00281c19ac00a40800c9d0383bc802e08019ab008d90801808005273a36e080185da3500108074a6000141400f8004e0804f7501651c80847074f40034080015b52bcfc80540805a670005ac80a2080146f1638c08050120520000a6388140020533b4c0028,
  0x80a7fb0039d0801608029a106f6fc809236082000220f0abc003c0232740020080d0210006bc802e08003d148262880e00800cfb188ea8806c08010853d4810808208028d500140481fe70f95004d60806a69000514800c08008db0047748046220b6000140198b8000a080035903dd34802a1512f0004a444194002408195e90000ac80422990500018080068516bb80806022b1400022080068300af2c803c0841fbd00036c80f80812b230004048016080e453002808802c0804c55000f70802e08034910007d4806e027958001e02db6c0022092990d000018801e0a140c003813e074000a0816a890014e88006080134310962c805c0807aa100043c80060805bc9000278809a09199b100002480120dad90000e05d634004e08004090046a880581640b8000c2e8f30004208007c300750c808608441410003a0813c08005e707c3c8845c08042c5021c308042077934003e,
  0x1c1c640018083ecef0000cc80960c1218007e0801b2505de04822a0810bb300266880282cdf1800847f203000060801a4d1a6ae48026088c233000058809c080d427000620807607ccbc009608005cf00487880260309bc006624ec50000a019c8c000608104b30038d0803635cd3c005c03d59400760e6b80008a08046330025bc80500800713002134800a0800dff0ad7788014080074b05177080b408002930bb0a8804003a068064a08007eb0046f4801e051ea8006a080ee4f002c4c800c080035b2c2f5c80f6019800003e0849e2500017c801e0802329000c088066059e240010238d640024080044f0cbb44801808001b7026c348072146700003008007b50479a0804808060ad015ab08008080085d008c0080120808c99000944800c0802a130044848054480c7c001801f2ec00224281480042080033d004dc4800208000ad02ed608004a0e3780074,
  0x3394c041834a2ec00ea0800c735d7c5080b008010bb0032508244080118d0acff8803c0800089080008b133ad10072080131921561c804a12c7b8009a080060d01cb3c801e3472f80024664e600002b08eac0012080fd190001288022036dd40042080a457000750802a080033d00c24c800e0e5b40000608001af029c5c80280d4e2c002008092c5000c5c805a0802c4100079080580800e950a794081d6080759d00e3e480fc37126c01ec081a8f700012480460816ab100058881860763bc0164215804013028451400740803a790140b4801608087f7004710800607cc74000e5e5338002a08008ef0a99c4812a0801c191117e0800208251ff0003dc8046559e3000320c26a40042097435b000028802a08001e7145484800a226d4000380991683000010800c0800151113b1880a00c2f88020c0801c4b0093a0827008012790c59008016080059302a594800c48831c0024,
  0x8017c90048108028080005343f6e0805008044290003808052086a4ef00012c80300800305013f8c8014083c73300004c80821e171000ba080026b0800611006bdd0056080024b05a050805e9a72440056080160907b95880360802a1d001664801208006df9f5728818408006a3019f50829408000fb080010701777901a40800335d16dc083cc080a301000df88038080b48b003878803c04ff40000c080f79f005168802208003d7011c0480085d039400100461dc000208001c15b27f0801808000c5054e808010c6dfe0000208024c50009dc80120e9188001204ac0c00960802903000778802a080903b0015a4800c032624006403d5fc0020931ccc00be080da0f0006a880447a00f0003c0805539012898800c231ee0000647962c006692dc5800700805fa10214388030080025100d0688026080003d08001070b55f5001e01fcc000a208023ad002084802a0a7ed8003c04a09000540804459009b9880ea,
  0xb40b7c0048083bb9d0000e4800c080c01100033c80b00cf54400400348e4008608001a509b72080524c217400aa9dd398001806458800cc0805123002aa081ec08013910011a88070080630d010ae882ae129b6c000608001cf0fea80801008006790050a080a808004e1761bb080420a9b2400b4080f60700453c804a08160250000d0804608008210551c4801a080690d00029080100482100078080038b014dc080f008007371fbc60802c085fefd0001e8807c08001750e51d0803608c2171000024802403a1ac0018080157f000b94808008029a701192c8076080079f0084c0801ea2e3dc002c029ecc006408091d9000714807e08000590800083028249002a080020b00729c80b60555f8003c092ed003c01e3a1001ec085ed830000f88046080244300960c80261e8f00000c53ff18003c06e63000880813b290009608012083861100039c807e080074b35dfc0803c08000ef4fdfb8802c,
  0x41b98c0002154b8000340b4228002c09c74000280ee5f0001e1e78e4002424e754002c08000a30800185076f05009a08000d315a020803c0286c80014191ec0007e34fe44040c080a2b30005c482e2080026b0067c8807a09441400040319440090c882cc005608004b10035e0800408007cf00a3f8809808010f3063fb8804c04af10003604f8b4001e0241c800f6a36704002608012af001070802e080077300843c80440800c910028e4803c0d9f840012080269f020d50800c01d90800c408174d30014708128022f00005a15a69c050a0863b6b00003881bc54fac000342261b8002a9accbc00744d00a4005a57f2a800340800ce3001e00801e080003508000e91362e5001807e5dc00ce040ad8002808c9cad000078801808006fd04435880120800c6d8c6d5480060801d3512ceb880244afd000006,
  0x8010a353418c80920d7500005e28118400443a6c6c007e0bffc0005208024cb0744b4801408000ad01c3f480040926ac00740800fd334a4048012080046900a8e0802a08b3e9900008c80b408000c719fab4811809f11400e603a13800d00811fed000378846e06e40c010e080082106bf1080b40211f8000c2109f0003c080044fabc1f88032109484000a080036d1175a080780fdd70001e05d60c00749f18d4001801f114003606c8f00036533a7400a20d1d400030080227f054520807008000bf02298080860397fc00420801ae300a13080900b717000160d1f4c001408103bb000514804e08010f100ade0806a084d11d000324806e0800329006610816208043a5005fec800a11ca4800321d0c8c020e08018c710c93880aa08043e102ba2480602338cc00661000097033358801e1511bc000613be900016,
  0x70e75c00324dfe900022080011908004c702e52500060802f750005a0800809e70c90000108006080010f07442c80f60dc7a8000c01bb00001c080102b07384880c029b42800140800af1003260803a0801eef0040748086080029500eb608042080008303677c801c055f5c002411580c0008080094307a9ec802a29199800040bc3d0002a0803c2900c51c810808015f71faafc8080080156b000ebc80280800c2f009b34808a0a4268002c0800107031bd080760803139001a64818884d59401a24bec7001640abfe804987f20580024080180700c0d0801c0800419533aa88036094ceab00002480080800fc0004dbf5dc003049b714003c080a9df001494804e08014b7008ca08030080f47f000300804a0801aab00086c801008016191d4c24800243c67800221a0a3c0006aaa25800260c21ca5000004802e08108cd0005708036080066500270c805a080007f02bf508006,
  0x52b2b80012080002f327624801a74aec000360841e4900011c8148080183502c934806805edfc0004020a0c001e080026938df30801e0280a4000e035428005a02da34003c0e5f7c00886a1574000e102e00004253ae5c000a03e028007a080b4130001548036678a58004008023bf0e98388018248598007aaf6ebc027608025b10009b883f00800eb71091a8802e0800f6b023d3c800e0814e430000e08046080003b122544803001b684000e0810543000158808a0832e870002fc806a03411000020283ac01020ad1817000008805e4a90f400080cced4006608073610004d08028c8e440000802945000400800935bae490809608005d5315d2c801208255130002a0802a0804a1d0004448026067dc0001608043ed0484ec8024327c2400360805117001e60805410000676b0e0880a42419d0067c08017e9003d088012,
  0x1e6f8005a0b785f50000048034080050300cabc8036198090001818bb800084575238006e07777c001e0ddae000220340140072081357d0004988036080062300cccc802a080156500eef8803004b31800240246f00066080004908003970673a500da034c3000f6740074004c07eb1c005008008cb0089e4844a08020ef0357688040080059f04f938800c08011832d7b0080380805c4d004e70803a0801b5518edfc8060a4c39400ae2b8600005a22e894001a0222380126347174005e02fb500030414e70003650072400120800b650121e0801458916800120505b4007c04d96400540800f7f00299480025c2c90005808002d70a428080ec465038002e080033b023d0c80862339c000224796940038204e54004e02641002b008000ad01a31080b4100002f056bf880a805f3280060,
  0x1a752000340802afb00e4d880486361c800420328d4004851087c00320800b0302a43080100800aab479fd08048080006753fac0803008002f96ae720802a080017b080052f0199ed002608023030043c0807c08018eb16d53880380800089064fe8800408020c50046b0801a0203bc00b4080641500683c800a0801fe1001020804208001df05abac815e6d1ea00046080016f0a3cec83080802dc700a2bc8058055b9c004a08009fd1b068081ce6a955c01e4052fec0018ab56f4005c30674c000a2b7760008c56e8680010080102101c548800808098b1002d98802408062ad000dd0801c09310db000018800603ccfc001408eed4001e08004bd289a688034502f80001e083e5d3000294800208000f1015ac0804608005db004224806e0800c6d003ed880a60526bc02121f8de803ba080ecf500112c807608012df070d28805a080067f1c11b4806804030c00d80a1f611000014804e,
  0x8003712ff12080220800a7b26fab4804e0d668000bc097a18002208151ed0001d4800808002590334e4802408019a30fe284800c0802327040b8c807c0801bd7005a6c8026208b100048080581500038081da878d5c01da99cb7803be06fedc006608008e9004e90805a082eda70009cc800602f37000180310e00050080b5d5007640802e0801c8d013b548042046f20018221e13400180800f1700cfec8010080078d00a1f4800e09a335900001080100804e1700267080507c14b000c01ac77000121800005acbf44c01c080006d09d11c801e08001251476a8800c0808a4100d20080b4d71a680078082de8009e08018b900504480d876bb74001e080385300b78080d2080463d0094f4814a0800b6500260882760800c5b0095fc8294080819b002fcc80762a1b48000c08028f7000db080680800e5708f420800408001e7080020902ecc900748f5690000a080c6650030e48014080012543424c802a,
  0x806f3d000d14808a0800aed0450d8817c080055d8ccd5084aace6f9c00240829a29000104800402d8c40018082a7910000cc803c080f8770002f4802c08003b901bdcc80460800565005b80800c437fb8002601a624001c080041b3a9cec801802a00c004208045f7001770804a0800b5112ff44801c03d1dc005a080047f3334b0800c17fda8003062368800260800b8d002ddc804eb1b9f000180705e000240808df50044f8800a08031190258e48018026cf400603ceacc002a080004f08001bb03138100fe0447ec00460804ec10005588072080026b01fac48192080aa39000690822e1126d402280fdee4002c08005657c4a1c80181c02ac004808016eb2a88fc802a0a2a28004c03e340005004ca2000240c713800122c0a5c009603acd800761a5644006c05e04400384d677400040800de5005c4c802a08006830162d8808c,
  0x80153d0047d08008250b20003687403c009a72be8004e20643e40202091d6b900001880aa02cf44006c08000e547372c80040801bef065dfc801e948c78003204ed6c0010080073703a764807808006651e4254801e04ff38002a06461400320800097080019104012100460800aab36ba24803208007ed002ed0804608027730a3e0c802a0802351003db080ea0801ca506a31480060800bdd04cbf08008031a20008e25c0a4001a3895f0005a092812f0000148072080f70f000b38829a03988c02d00801079012c8c803a080b443000210801a020c5c004e080dcd3000920805208097d9000eac804a2ee458003408001250800727014281005a08691d900012c81c40c676c002411df44000a0805461003978806808008590032488046874e54006c08003df013bb480728921700014081ff1b0008c8800a3fba54001a172820000a021b4c00180800cb9017c048030,
  0x80332b000834800eb4713800100800425038ec8800806bea80046c47d0c002c023e7c002a0807a9f0007a0801008005db016f80803e08005c908007cd00272d00ee2145a8000c080016f06951080240809e47000e28800c024db0002c1fe17800306f1f88005a3a733c00c60800b2900183880289401880002035744006657b2a801120a1cef900000c81c8ce6b1400420800083080032b0ca9e1006212f5bc00340800e87020634837805ba1c00740800abd0148c4801808ace9b00004c802a080b14d000758801e0801e13000974801608065fb003bd0801a0802ea500c22c803c0802d3b016ebc804801a98c001808007f70b08cc80ba5cb9d0005e04b81c0036080285d0142988006080040f0762e4804e080008902c7c08002bd7a84008a1698c800100843e7f00013880a203ba9c002008000e5080017b0646ad007e0a63e801569036ac000a059da8000c,
  0xbba24400c80b9894012a0800c25005f2881760800dfd001444802e3b10000014080031d006f688058adca1800380804c790003388096083ddc003c08067cd0003c48078080181303b264801c0800481041ed4801e08009850d16108014093a88001e4000b4005801c3a4006e08028c10017c080460800acf7f209c8044080002533bf9c80d608000c1047700835418f10800b4080010f017b50805a080050b0164dc82ac08003fd026d9c801408286f1000694800408014a12db7e48026a29928001e538cfc005465b0dc0024081181b000154800a4b9678004a0801bf7007f24803c08001b702732c80780816a81001fe480240806023002954802820eaf40002c9aff0006001f2d000ac0801ddb026c2880b60801ce101fbd480e4080085901183c82560800b650015a880de57876c000804b2a40040201b34001202e60800484f80d80290086c83500015882aa,
  0x8009ef005d00804e080ae9b0002ac804401d3bc001e080018d7775e080302dd0400036080002f232ab48058080e440018080062b72f69c813a0800cb30d37808100080232f0ec8808044824c4801480801381013c68820005a12801e66e937400c004a1dc00ac08000a303407480bc0801f9d000e7480180869c9d0000348082080e77f00013880c224d0dc000a0800119078180803c0c73380018cde6a800b4080dfd5000270800c03b328002c083300000608a7b7b00005c809a08074e10015c0804808001f700b4f0806c080119b003c48802c08000fb09ee00801c0800239d85a18806e080287500251c801c4334f400020dfd9000b20800259061794804208001a504fc9880da14e6340006217c1800342f7f600084080007108004270766f901ac2704c000be029874009e080335b00116880220804b6d000f8480500801ec1003e9c812a08012c100eb5080cc1e3c4800c6,
  0x9bf0a80048080538100057880ea080975d000c2c80240a08d400460800259009c90801406a3d800340807969000cc08098037f700220080059f00759080e068e69000d07633b0012c7cea98006203b7ec000c39367c00de0803d97000980802e08097b700066c805408023bf001884814612d670019c080074f0342d8805008025e10d27588036080015b4b032c803c08452e90001dc805a09398000180814ad30020b0803608081190022ac80280813e65000114800c08285d300015c80a4080a5fb0007dc8004746034005086b984002a01dd98014a099496500001c80460806c55013668809c080303b00b220806608001af01407c849e0805fe7008b98804a21c8cc000408052b101f9d4809209f3d9b000008810808061f10004a8802e081384016e0800779003e10805403ac080002a245f400721a0440002208030d100669c805a0800829270708801a08017232b49ec800a,
  0x3411c004a0809c7f0005c08028694710003c44fa180008080c56b0039f8801816aae800060803e4101a64480040819db90000e480120aec0000480800a57319ad082700ac77002b203b724012c080103d00195c803608007136a83d8803e6f1d2c000467563c002a082c117000c30800811e880000c093a2b100002880780816c630015b8810e0801c1902ecac806c2c7d940034081104d00021c803e06bd20001607f05c004e080178d0c6f7881a6084647b00028c80a80c212d9000004802a08018f5003998807248cd84004208028bb02b880809c0800ab5007a0880780801f1b0b0158800a34a364000c080404500389480a80800067032eec806c08001b78ed69480a41a786c003c080224b0024dc803c0bb1bc040e08004250bced080280800bb9019320808008005d10052a0803408685a50000788012b440a400060804831006198808a0804bd901b00c802a08000672d3ba0802c,
  0x1d9f3801e602ccbc033c356554002865d7d400061d28a8001a1012e4001008000f1328f5c8012280740001808003370054908030038a90005ca3ff78004c08003df0f55e0802408013372c0fb880bc0800167014b60801c080028d011c88800c087612d00003080b008009c7003af0804c08029f30295988018080c46f0058f880205d1538001c3fb6d0003c0800751013a58803e0800409016ea480164181d0001a0800c5f00ea148040abbe8c0032080a931000268801c0800047080006d211ec1002a0828751000a2c800c3bcc7c00f60800419076638802a4a643c00bc080247901db6480de0805c4701b1a084dada1cd4008a0807091001628804e084d5cf000154804008002a1015b4c8018080125304500c802a08040b10045d880484b8ad8003208145e7001fe4803a1bdd70013a06dbec013c08039bb03a584802a44ded00006080109d00a38c802408000d3555e1c8054,
  0x800f310500b880360802e070191dc804208000b319420880a449b9b001ea1088c401d6080052f0d87108136080016f08003c700f955034e08010af0075d88014047240005a0800f5943139c806a0804c2d0007088030097ee85000018803216159c004208009fd003170803607c0cc00780800b2d00310c802e020cb800320801b0508f59c801e2389b8002e08000a7019d34808c08152470001f4800a08116db0000f0804a081b70d0000d4802408008511a179c80160800eed081d98801e0802c690005948060080063d0a87ec8020081ef83000514804ecd2a70001686d33c0032bf2ca0004e01f264000c130114004608014b10dc6e080b6080094f4e52cc807e088401f000058801e30c37c000c1ccb04004808003cb02d48480d817849c01360298c80110022bc80052029c7c004808135a9000114801262178000560885c1f0000f4816231ee9000160428f40086,
  0x802e0300f54c8204035b44011403e994006e08c272300004080240813d510001b88028081718b000438804a0316e400100928ec005c080adc001608ee3fd000030803806dba0004813e47000460808f83007c14805cb97fac003c0800a75046b74802401d77c002208155fb0001988042362f7c0002080b201003740803c0803e23005a688012082c1590001048012051980000a055194007a40ea480054080023b06e3f0808a2402bc039a080049d13eaf881141258e0038408000a3055b1880a208012cd012ccc803219bfb000060802a6b000b848016a1f56800321ca2640016080015101393880200804679001eb8800601ba9400962b6d30001203fb6c003c0800623005ac480060800be9003718806008008a50020a8801e08260400520846cb5000048803208005090085b4800c0536fc006c080069d00280480120520d00004,
  0x80135d002c58802a04c554000c08a99c004804083c000803b23402222723680072080153d0d0c5480660a5308002e0257c400547f70ac002408bd1c002c080084111cd7c80302e689400d8860f4401c60823a430007988042112dac0098532ce4001e080d12d000b1881cc080007f02f3a08002448124000a140538000c02fa900012026b4400603b42c400aa08892f3000148842014bbc800760801231003024801a09eb78001e27d4d4002808004490916148006080012501c800804a7b03ac005e05e35000bca74298003a01debc00720295200002a2a4b4001813471c00c42fe074003802006c008a7d6e60001008001d3043980803876bfb000700805a110281d080ce080075701a354801e79544800cadbd47c001e080254f0e1708849e,
  0x800fa11c906c801c08c066d00006c81f4026e0403a6080b21f002988801e08005ab00b67c803008000a71d183480720811f890003d88062080132d03c73c801214b40000300f5ae0001ec7fb3400962e1b18003609c4ac002a0801837000e98803a44049c00844db28400240463d40048080016f017e748032045440002e01992c021816d8f4003a493740002a032f34002608989cf000020801c0d83d8000208ee06f00004480b408007ed01595c81a4406db4033c04d9cc0052033318001a080889100040c80180b39ec008835027400183ed6e400122de5b0003c08046e50006188054571bf0006216b1940064080c3a700015c80020351a000c4057288007208143c300020480745524f4014e080ae2b0014108014aee708002435ffc0006c08016d900137880420804ecd00100c805e,
  0x800599463790801e4473ec003a080127d001bc08032405f4400d008011c300210c80c808005d502141c80040691d400360309480096146634000c0800f31007d6480689d468c0012080413b006100802408042970315088052020544000e08174ef0000f880be1f7844007e2e7e8002ba081ca690007cc80e8081233700012c80681eda8c0006083fb1d0000a0801693beec002a0800cc73e17e0806e08570d1000034800a0803a27007d7080620806c7d00ce8480160804d33002700801a0803e7700134c808ad3d40800348a88b00036bf6d0c03d808000e905348480b40801e1300b334802a080399b0164b880200800da30d2d18800c08005ad09cca0807c08853af0000d8800208000c12ab2648072437540002e08005bf02619c80620b61e000ca0804549004614805a083934d000528806c0802eeb00150080ec0800b1b0027e8812008419450001a88024080006708004ff025221000c080094300d2c8805a,
  0x81898b00012c8030082c89700018c805c034684000a75300000500402e00016047ae4005a039d8000660804771002cdc805a188100005a303444001a080475d0003e8808211612402fc08037ab000d3c855e080016702c020802acec62400160800cb3001320805a03e49c0012194628003e080180701b2d4801608669e300006080120216e4009c26e32c004808008dd5d02648012b5c7700024027dc8000611646c000265d5780006080032b01ce64803636d480005a08009770cac0480468880c0001e080061100cda4803808007550febac804c08026f50012248008043e1c004808018a701b8bc802802b07400180826d05000ad480020800827002a08808a080254f00067480ac0da37c003edc063002f40270e80082c70644002a080017502a3f08012080044f1a433c809c081a1d100057c800608035510138a8802c,
  0x1d1cc00367f23d800aa8f5c4c003a08001070eff1080660be23c003e0803d79060b78801cd07c10007a068234022c1ccd3400e00d32f400a608000e5080035901e25901d011f7b8005e080521901824c806e08566d100008080dc019908012e08001a31aabbc8012177a4800a2080065505b2d4804008039fb02fc648024080075500954cc0680800a9f0cadbc804c031d1c009831f514004c3038f4000e050dd000121145a400040e4fe4004e0809037006ca8802acc85a402c6926b7800a801c11802fa08002d70ba9f4813e082becd000068800a080933b0001ec805a080158f000cc08038080004f03de70818a21fccc00063e54d000688ab4a0001008003d101a340803e0805f65001e64800c0800d2b00214c805808017c91ea71c80261de81000046aea38008c0806c050012d08034097f50d00001880060801c8d01dc7c8078,
  0x3e25000540800e75004e78807a0c2f19100000480ea08015f70073408016080145902f97c8140080045d00e36c8072100003d3b6a10809a3ba5ac02ea080121f03b0f8815a45f45c0018082b8dd0002c4803608199610000a8800c0803071003fc080320664f40016101010010e0829a830006fc80844e3ce4002408002ef4ad0e4803048a79401460800167078298804202289400340a22ac00504b1bd40024080da150005a4808408032ed03463480040800b2301899c8044073864004c080204d0129fc802008000ad039634803a26b3e0002403e98801527fd7d405ca199fa000420805a850011e4800a0830d43000078808c0803b5303ceb0803408008210859c8801408bf4ef000020802808011830141f08026080040f00aa8c80220800f590021008014032738008809df080030032088005408016ed002dc0801e0ec10c0012080002f0dd220800c08020770007c88042,
  0x8016db0034d4800c080035f00a88480125d144000020800bc3054fc48034085511b000054803e62226800a6080006d0e25cc800c084d95700008480080812445000514809608000674f1de88036087784f00004c816e0814ec700311080160801f0d0010bc802a080074f0cda7080120803cc70005ac80441294cc003a07a8b0000c13a8f800780800a49008c2880f20805f33009eb480e408017f50012d4801c5402dc0036025548000c0833d490007e0801208087770019bc8006080024b061410805408004b10049f8803e081b8030004dc801008007bb0085d4805c0811cc5000c3480c6030e08018408163f7000120827202e3fc0012484bb8002e2daac4000608002691aa1508090465db0001407d5a80178035718020c0807dd50009208006084cf57000094801002ac24000c0801871000e948020029ddc002e0800eef1fd100800e08087a1005ad4802e0800095039558802c0800bfb29d9b08040,
  0x7798c000c0e45a4003c0831ec000a0789900014080127900152880c612b47c00ee080015108004a3013ce1008631acd402da080064700bfa080181b8790011a1f25ac00440267f401ea081484f0026a080240802c2f000cd8805005036800d801be1800de082ba5d00061c806c08011a7007d3c805a07cc40002a22ecf40030080363b00debc801e080037106c6b08022080024101338c801208006ad006a08800607fc5c00660883b0006c0800bcb0100c8803ca5804000e60800eed00284c83662530a80022080014b080052f016cbd005a4daed00002092abb300001c804208008419d05088004080afd50031e08006080006b080008904b4ed00780858a1d0001a48002080262708132080940823b7b00007881d024fcb8010808097370017a8810001cff80036081f47100009c800c080028106e58c802c08010510036448064020cac001a0beaf0001e080109347818c801c,
  0x25b5200022308a3c003602d330007a134174000a075378009608000670608c480a41a6be4001208ed900010051870002408225550003a8800802c068002a0c3af4007e061328004e86674c009a27dd5800b60800067106fc480280806e9f012ec4806806662c002805057400500406c4016c0808b090014c480ec0bf2a35000004801807c7840016264b1000ea256e84000e083995f0000408094080010104bbb8834a0813ad7000cac8156080029301c43880240a4dd000280809a4f00a1408078026d9000e40a8be80054080021d110160804e08002d701de5c802c08056e700331c80280806c910043d4801204bc18001a081500b0006dc8016080043f0949f88050080047f00b6088018080163d001448809a044ff4003c08000890b073c8036080a17d003870802a08050ed0008dc802c08030a90027a4801608000b5083fb88002,
  0x3544c00e4044c8c0054308d5c0012080cae5000cb0808a0cb5ac001208000c1133d38802e024a7400540198540092080ae9b002390802408006a306b968849c0805d05001ef0803ccdc87800c0080170f0a027880200ed54800041f9a70001e031104000c1509b4002c0a780c00420ecc2003061ebdd400400b100c00060348d8000e0428140006080c115005920803a98391c003832aed40006c5f570002e16cc2c0012080139f001e30806606f48c0018080032bc293ac80561048e8006408002bd6b9f40800e38c4dc002804b4bc0050039b14008a0579a000d20813895000ae4807008808cf000024802c04631c01720803bd700a9e0801e08a7a400a2527e200230caaf8003a23dbdb4002a080c180088080107300442880364dc5a40026,
  0x1aed88023401d7c0003808016132dfef0806a0800b8d23418c80080426c4001e2bf870000a08000e53c203480240800815003dd4806011916c001e081e287000078808c0835989000140800a05ea4c002008013c30839bc8084238f6c00580800eef00993c80b686acf800548acb20004862f39000120803dcf00ac9c8054,
]

theorem S0 : RSFrame.seg 52065288000000 52065288997720 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014510410004510514114500115515005554511555410514144504554555545155555145515555504555554555555555555555515515505555515555555515555554115555155515555555555555555514555555555515545555515545555545555555555555555555555555555555555555555515555555555515555555555515555555155555555555555555555555555555555555555155555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555545555555545555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065287991808 0x0 D0 8154 = true := by decide +kernel

theorem F : RSFrame.finOK 52065288000000 52065289000000 52065288997720 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014510410004510514114500115515005554511555410514144504554555545155555145515555504555554555555555555555515515505555515555555515555554115555155515555555555555555514555555555515545555515545555545555555555555555555555555555555555555555515555555555515555555555515555555155555555555555555555555555555555555555155555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555545555555545555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065288 * 1000000 ≤ n → n < 52065289 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065288000000 52065287991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065288 <= b) (hhi : b < 52065289) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065288 52065289 RSData.cov b hb hlo hhi
