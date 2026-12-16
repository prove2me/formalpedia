-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999905
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:13:57.069942+00:00
-- url     : https://prove2.me/submissions/f1d075cf-ed4d-4fdc-b0a6-37e5c042390f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999905. Every even n in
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
  0xa8da18001e080420701f39c801e08265c70000a0802a39b71c00c67619c000341178e800560802275001c7c802860ddc4004a065c38000ca2ccd0004208627c0022080166f0076f8803c0d371000e48d04f800600809b6300277880780303780050080089f0e92d8807201ce0400b20800f673dce3085784b0aa00234a352a8000a0215dc003008027a700192c802405a804005408001c9017c4c809c0a470bd00000c80180647ac002a268848006804190800100800d030049088032080cef5006104800a080071f05dd5080e63ce39c001c081a165001d94803801d48c00103ece4400440804283003334800c08013f9018e3c802e1d862000080800b9900521080460800551179b748006065a780014041f90000408000c102e788801e222f3c00200804c670091dc8082080aefd00c0a88032080018551bb349636,
  0x80166900ae50802295b02c0006080263501ff80800e17e1ec00060322d8001c08002517099e0801a0470140036106280001e08066d100028480c00f91240006080282100d4f8800445a17000380826d67000640806c08038ff01ec3882640800f292e18a080cc080bc8f004b8885641268c0001079ad600036980fc4011c85caec002205e84800c67d8b240008080063d61accc800adbe748001e0811a5f001aac804808025130058d480182800003be46f48024086d0550000b4800e0a7728004e0e1bbc00240697dc0036080048b0251f8801008003fb008a18802a11fae400bc0621d400a60801fe7003060800e964cdc005e0801145014058805a02553c002a08659ef0000c080140800a9700a1c880820800a130023c480ba0802cdb0005a0802608002cf017e0c80ac0800133080016113b7450192080032b01351884f803e29801160706640012,
  0x405c6c0024158b14007826406c05404cbb1c01b60801d7b00c960801e2b00a4003c08027b30033e4801a150968000605fc840018080570b00081480de0dfac0002208099bf001e54800808a6f40052080014b01fcf88198080008335c77880020fd1cc007e161908001c14b560000e08c1a0b00002c8024080015b00a5f48022024c78003208017e914131c836c02917c008480e6ac007829ef3c003aa62e70000e08589e700002c800a0da6a0004e10aacc000208023e306c8c080300800233572ba08018080146b12d070800608095b90001cc801c080fc970015e4808c098494004c080491f0054e4809c0f1e3c0366082f903000258821c042900001208000fb05d5f48060080223100a4ac82160800bc350487080ec392c980004029cd00072058a04006c08010a502259c800e08011a700677880ae0e98c40006,
  0x80074b007c8080d2081999300009c80600858b4100011481640816cdf0004e480be0a7ec8017608000c75b8404805e09843001f40422d80150027de800be080085f00aa4c802c08031b1002c8c800c201ba4001c6d65cc000c04650c001a08253490003988076080089b40011c8162083ad110003a880a2080158f0041f4801408007bb1860348004080099b0061a4800e53db4800820501fc00f20e1850004008012af00b730802c08174fb0015388010080071f044e68802c080096b284b408010080549d0020a08050109d0000be9a13c4003c08018f503a4dc80020800a810020f881bc0800a570865d083b2080065b002bd48018060e1c01140800bb900201c800808002e3009a848084080002b06d4d4801229b208001808171950000e8803c1a0e70020401e09800460807dad0062c4801808f874000602a42000205123e000585cae7000e00812e230002908016,
  0x8001df032780805208090400120ecfb8000c02f9a00044081ae31000118800c29410002f80801f01002310809c080624b014598805c02f9e00004071628004eb4cc0c002608040610451f0803008001b7099b50801e0800e9b00f2b48060080082714f29c803c0806217000e5c806a636e88003008117df0001388002080183500a7bc80280801613016cec80500800d3d00139c824401a784007a08043bd000a488006026d1c00060801bc5000b20833c0807af5001f48801c0800b7b4ee0d080303bf250002472fd680018381d380006128b140072080bf4d0006d8808602ba8c01a208005bf0d76b88002080e3c5002b4c80060218d80006493b7c000a080f5350047e880cc0cc2d00110080005908000f1038db1008207452c00140805df1006af48012b7902001620790ac003cc5a25c001004ce0c009c23ab94008aa6f848003c,
  0x800773811344808a3b8230008409d0ad100001880b4082fd97000300807808010a50bd75080ba0802add014c1c800808243a30011ec80244dc23c00b8080024100d35c829a13e720016241e554003e08002b3080038f014961001608029ed002a8480ec0800d69006e848018083e94004e08008ad002ad080300e3d70002a0809a7f0001cc800c08031450042bc801e0db9b80030080051703c2a8801e0ca51c000a76d658000c080010714db40806c080006b039be880140803edb0044c08054c500c800a80801ad7106a18806008003011f71c8825e080116f00998c80060802e6f001040801c080b609000b88807e08019970bfa9c80321146c800d8080122b01853880400804819002ce8803001a86800082c59e800360837dbf000184805e080046900e76080749ecfd8046040aa48011408006bb016710803c23be780002080346d00578c801002d72c005c210dcc001c08001a309edfc8002,
  0x814a1d00342c80600802047000a14807801f98c006e08006d938c4d0839a084fb400120a5348003208039e500071c800c080296501d444800c05768c0040080122b002c948018081040b0027b4803018441c000c01cd3400246bd54c003202e790003c0433d8000608052db00b77c80a63b4480008a0956935000024800e4c787000100800d1303cf308042c47acc01200801e170049a480d86e54dc00c00800b5dab06e481e80353bc00164f4ac00036080366b03963c813a0d1320002401e0e80082084ba750000fc80180837e3100008480e00a1d8c01020804511006fe082460def5c00820801d890d72b0804408053e9012d1880ae080092b5f258c801869840400ba0801a2303bb18801e0801aab06440c802808088fd00561c80687f32ac00220803c1f0023588044080163930caa0800a04a13c005a080010f0129a8811c0816f6900146081ae,
  0x80024100cabc8264080086903e28c80b608000c70800107032031004c080386f006f18800e1e8f8c000608c9b0003a0832155000054800ed67f800010034ce00038643ab00024080371b000cf880403627d803c8080cabb0029d8800c0801f1b00b780804208009a35fd674806603fd100136080127d00216c809e0800de5001ce8800a9b3d54004e080085d0459a8800248b8f4003c080109d00814c80a20808f71007f1881780800407025278803e0800ffb01430c8256080003bbaf30080420807f5b006cb4805a5c3e9800180ac0c80002080123100d4bc800448bc3400060800209025f8080300800c0700c7e080200802089138ee0802a0ce5c40028080003b3e6064801a0805ebb014cc880a60800e21001d3480a40806b750009ac846e0a2778002a02d664000a92faf0000e0800d1f01ff94800a06c0000024080010701d05880e60244f4000408058ab00057c801a08001011ab390800a,
  0x80146b006c60809033e4c000b0086f1b50000e0811802c0d002b23d3d340060080617900200480420818f73000e888012b7f3b40056080592100c30880420801a2f0019b4803c081328f000104801e0807d75000280800c0807f61000688802408001df01436080480800053092b30800c3e3b48001601ec3c004a023cd80130085437f0001988336082750f000dec816e136b900050090830002210d1e4008a060d08002601a6bc000c0800cc7354d1c80120891169000050800408001bb05ddf8800605f06400082e4414003608003fb456200800c084219100005880a80414680034bd90900024080443f001518800e3cf11c004e183a70004208009fd2900b4820e08016e50e5e3081080809af70001808098080006d080007f02c6f1005a080016700b20c805a144e4800360800d4f02cb9c802e0800821005be0802014aca0008e387dec0044167cb4001c,
  0x38058009e10f26402a008026f50be6c4815c3acbbc000624f508000a3382bc00a25343000048085cc3b000030805c080266f001fa8803005bad8008e0804555002424801408007e101db4c81fe1e31e8002e080019908c67c80120800907001cf8802c08002ef06d840801208010b1142e2c80520803ebf0011b8807e08008db001c8c80180400440102080025101114880668a9bdc008c080052fbc111c8012b3fec0004608000a7080044f0596dd0230080380b00080c82fa080083302606081de080015b081dbc801e150a68001299d0bc004a0829c45000070809c080013d09809880ba08050450231c481080d2a1c009a080cdf1001d40801e54afd4004205f700007203222c00300861fb100003c800803e824006096568400120553180016491b44000e0802573030580819208030230970cc81ae08000490800061186001019e081c7d100024c805625aeb8001c,
  0x608e40001603b13c003208000ad2cde90801e0829f2300044c80120819aef000170802e064554004a3cba200004075b88002a04f9bc00188bf98c00f2080069d9dfd50801c34cd88000618963c006c21a404012e0722c802884f6048028208011e71b4f348186080387d03999880d008015830014e8804808022ed052f988018047aa8002a08016150236f480323dedc000760ba15c005692a81800a608009f5d2bd248050080e92d002b84800a0800f950604c88044080016f08001c102ab610052029004001e080015d1d04c0800c666258004408a74710000a0803c081bfb5000578800a080c9e300092480e60802acd0005c880161033740078080850d000324803e08033c1056c50802408003d108b3a8812c035890018a94b87c00f03f08dc005021671c0024080037749e044800a0826e000d2080052711457c80501a11ac0022,
  0x843c4006c0803635072c4c80304e6bb40054080110b104d94801217671000060800e95044404803c080947b00109c8004025764000208003ad009be0801c17f118003208032cf001094802408017bf002204804808000e902b55c8036080b28b00364080540e9cd800901b7118000a0802cdb00078c80f2ba538000e2267654013a044c6803660d33940126038930005202a954001e31dc10003e080146f00124c802e48b5c8000608028df001854808002690c000c0d4e64009c0200bc004008000490aa7248102194e38000c01cf8000620dbb2c003a0801981000bb8803e01f8bc008e08002f901da3080380800aa9080d4080280e4cf00002022b04006a0802fa5002868801a0800a3900be24807e01a798004806d04803be080349100378c83d8081b7610004bc806c074ae400bc0813d9300017c804e,
  0x8e857c0018080007f08000bf1478f500240807633001a4c8074856f6c00100800b15146f04802a0800593010710805a0800c732b431c8042080038f008928802a08000470f69b4801208010c111c400802a08a98050000b48428020b04023e080059f03ada082fa0800a7bc02c04803c1eb784001e0800d030e74c88020ca1f08002808004d5011298804209dee4000206bc6000120828c1300070c800402624400140800dbd00825480520800c0b003d08805008002510207e8809016010800062e141c009419acac008c137a4c000c08029e900478480060800b89001388803a08013810314c48032029f200004047d78000808314bf0002a8805a08164e900035c800c050f7401601103f402e21d1e5802100800bf51051f8844a020244000208001c92aa300800a0800083036dbc800208020ed06794880ac080c3d1000270801a08014cb010d24803a080092f00fa98800608030a30817148014,
  0x801ad70038288036026f04007a08c8317000028810612a7f401ec08008dd005bd4802608015c11027e880d008006a13da568800808143230007488106080326f00ad34807a490c88000608005e700c434801608005f3009240800c080aa35001398802008012290060e8803a024ffc02a85217ac001008005810033b4804808002cf081b64800ec67ef8004603f8dc0018081d14005c272a2c00466e8db8000808142a90031b8809a0b844c00c83259fc002a039a90008a0300940214061c2c00ce171628008407519002640b9068002e08021af024aa4804a224398007801cb280090081b7bb000838804801c77800462a4b6c00b6046e8000520743f40042ac9608002a178bfc00a80802ec101188c801808117f700081c8090038de40006026ce8000e610f8400b408001fd080032900cbed0028,
  0x80048104686c807415b72c00fa0e45b800420800bf5002acc8068992f0c00160802573029298804e01b5340042080294701b618806e22a404007e123c2000121554f4034208001df01068881fc0802fe700618080f2b378fc00f661e2b0007e02b66c010c38a474000897edac00120801025184d78800c080474d0031108016463f14000c858d5c004e08004cd9307508078080011b0800829010381002a171b040074080041b08005110097f5006408291830005dc800c18b87400060804aef018558805c08000c73891e080dc08003b3009948820c172990004c0573780266ceb08401f8161bac0066080760f001a9080a0cc71d0002a08009430fed84800608023b10007b0801801e06000260804a4500670c804e080292100063880221211ac0030d6680c002a08001379d7d0080f20e74f400f6056450001e0806751002bac805e,
  0x157d74001c5c567400b60892c8f00003881187dbb1800261d0264000601a300000a1b4cec0084080089b01d1b482660804243003508821c08e8735000020815008006790260c0802202249400120616f8001205be3c002009306f100001c801e0802fed005338801602eca400900802a9700174c805a33352802fa080004708000fb100285000c080033b07af648002047438001c080014b080024b014851004ecc5b14005c080013306a19c802aacd81800b2080013708001df02e1dd009208911bf000040812408005ab27c5b883f209d2c6f000014802808630890001a480260800f951798e880ba08002510216f48042080022300a000801206c934007e08002ef1071a0805ec6918c0002d49ae000721676d4000401c0ec00920811f630000d0809408064c1003018812e761f4400400800335012c54803c11ff64000e024cf80042331e44003c08007d3023f2c8004,
  0x8003f10587c8800c0a4710002e08000670833ac800c0d8c0c0002087958007e0801e89135a94802808005db029fc48002080007108000df9930690058080163d031ba880140800329011bd080880836037000060800804463000700800d7933c4508014080160f000c9880a0225078002c1b23f0007e080594d011b9c80121000337011e108016aeb9dc02c40800773002ebc80140804067022274801c02ee3c00140800a75007db4806c08fc7f900001c8028ac475400060559e0005a0576e4006c44862c003e20ca580058aa1c78023003b9d800de06dab400b234c3c800e40800233042720803608015370048fc800e0c1d080024026c300030330f10001208001cf902e6480580471b4007808013071bcffc817608000e508001f7015bc1011e081849f00009c801808007cd1ba1dc8020080016f01a9fc8010080024b012444805008001df08006fb0082b50018080309500de4c803c,
  0x25d6f806040800b2d0028e0801208014bd0a0854804249f4b8001e03d8cc003e080a5cb008d40806414a8e80066080247d03c414800c08c06a1000054805413fbcc000e088264b00007080341e0108002c08005270192708070080045d05a4b0800e08000fb15298c80541961b4000c0800c070114f480e801f6d400020800709006280800408010694b3648800e0841ac70000a48012de2128010c0800b9b121aa080902dd50000080b225005b602fc940042237f000186239ba4000608006470034c8806e090b58900004c80240807db70008d4804001ca1c000e083c6800180800e2f001438801c08007eb0065408044080b92f003ec8807008001e70244c8810e080009d08003c708a78d000e1da6e0004e05beec01cc0800427043fd4802a08004d5002f8880260f1c4c003c0b5a8c000608003ad00a628801ec09d04005e0800089040110814608009a900b794858e,
  0x80292300cb888038022ac80010080002515da88801201bce400720c19e0002408272fb0000a88042080313903261c809017fed400360800db7060b888048080006d080008903436900060800277124404803273d048005805dc18015e064f4c005420062400640827bdb0003cc824c08000bf080028d0bee25020621c7b80018052f88003a0804d830023dc8014100d24001c0abbdc00f6aae0680054035af002de08037d5002bf480a228f5700028020d600008080033506d850801208003a90cc4ac800a08014e7223a58805a08036e9000d5c8018080399b002604801e0800493009b88801a080887b0015a4805a0566300084080161b00530880765261c400a83a0524001a8f9d8800300804ce70005688016080062302fed4800e442b70001808001392488c0800a01ce0c00262aca6000720800bfb00d1fc806a1a1eb8017c08000c708001b1041c310144,
  0x81b163000158802aae9d7c00520809995002a90800c08003c71f95a8801211d3b4005a0800199024120808008239390000a08022085470d0001448036080803f001cb080960ed69c000219c580001c0800653049f38805408375890002a0806608306fd0003248060112a4c000e08000a70640a8802408e2de3000050800408006070bc388803c08001c1008790853a081d1fd0004bc80de070500002408029f3047bf88014080103d3b64b080180800503002d20800601d9fc0040178e24005018b5cc00600262dc0052080004909267080d40858ed1000038801c08007270153f080201fae9002b808000a3413fc0803a08442570000cc800e0809167000f7080100834997000090802c0c0c68000a72b5bc009c9b115c000e1d4670003408008410d8d9880fe0802f57000e6c83a808001c101cb4480d8b686540156022840001608053f5034c8c803806313c00521675800024,
  0x7857000d20e02bc004208034a50006d8803e0800565002b84802808007cf002c4c800c080683b000eac800608c5405000048805c080024b30bec0801c05bf080060080475d0065888006b91234001e080018d1dcb80801e080028103d554801804dc1c0050087a74900007c8012029e10002e08affd9000024800601c668007e21474c000c0816183002934802a08001bb15288080080800af147b4b0804203139c000a08100e1001128804808009f702eab8805c0802a4f003730811e080374507677c802c02e5ac00c008002650135bc800aab2da800ba100000d08000b5317695005a04b3c000180fec10003c08098f90002b8801a22748c051c08003d100aad4800a08004ff004fc880981d8d78003408001a30307808062080ab0700d64c8072080229d05e89880640800d87004ad081ee08030ef063494805a8f0d80000a080025100a14c8036082b50d00090080600800047080010183b5c1009c080008b04a3b880e0,
  0xac10a400fc0800b4705246c809666782800ba059e34000a08000ad63dad0806c08001cf022788800c15a0e0004a08009e30016dc8028080305506b8d480063f3bd0005a0800649acedec806819757c068a08004930035f880705368f8002a08021b500c8948056a0530800640809949002370803c14ba28001402dc50006a05aaec001856fa3c00180801dd705f994805a0a9c080042031b24002a0800d851b855080661d355c000c08040450054fc801a0800481009ad8804e08008150173148040080de61001d3480140801ec5005d948012080ac61000550800a08004270085d48104625534002899e634004e0808ddf0002e880600a84c800440800d7900a900801c080004f0352c8817a01e864002c0807d3f002d74804c08dfb400844ba35c000ca4091c00a87769c4000208013ff003b30804673734c03140916ec90000148016,
  0x67d14401840800259a87c74802c0cde925000004806a5cb338005a12fc5401bc03d614029016864400840806917000244816601ba6800681406780030080062b0030e88004080007f080060d04eea1012201e344003a08003131fcc3880120800527004164801808023e3013d7c802c0800b9b00282480608a817c00460800061040cb080060800cbb00dfd480020801025012260803408ed8800ce08021f5105874800c1672fc0006b389e800160800883b3568c80266124400018080addb000df082c4085d18041a0823b790000dc8162080021d03faf08004084246700004880240474c0006eabddec0030081ed310000ac80be0805a01003978802408003290068408006080a463003b1c80780c44c4002c3691ac0004080108700a2fc803009a254002a08065f300711080321c8de4007608003c7349c20804808a3181000030807e6df26c000608005e7008da88026,
  0x8001cd0a7b68839002686800de0800b7b026d2483ae89e89001da0806ee900714c80180750fc004408201950000dc8012080010f48c760803488d8080032086931f00006480360800f29001328805408215d1000e808078385ed000a032f5b0004a08ddb69000034800c2e7144000605aa78001208012df11cfbc803c0c2bcc5000004805408000ef01a59c801e0800269008ee8801c08006fd01bc60804a0d349c00300ceccc002808006d3013a0480600800b231ea19481f8080202d000aa4827608017d500c9008056a532d4005a08003df0a6d20803c12e8d8004c083bbfd00039081bc080002f0af9c880680800359d4d8d880160800e5d10ccd4804a08084a9000e0880480e0f3800307f2b18001eb02aa400de05d8e0002a788b1c001650ee600044047098003a080465d02088c803208044590175c0801c0800bb9027528802c0801b550698508058080003d153d8080aa,
  0x8013d5004b808010b983e0004837deb00014a5074800b4021a40005851e730005a080130d00146480260803cdf0003b0800c13a3f8001208017f300dce4800a08024dd066b40800c08000c108001f303dc990068080017bb1a5b881bc0801f491125e0805a04849400fc1d827401f8080bb9d0002d484920802b1300a3a0805804683000060805f77000324802a08021d7002fd0803c0801aff0a99988002080962f000e4480102e42d4000608001751dd888800808023ad001b3880700800e210ad6b8801e57414c00140974fc00b806e79c0068174d7c000a0814f8f002c40804217b5e40104080387d00149c81140800e170565948042060a18003a03c5ac000c080576d000474800e097960003008112a5005380808a08c01f300001480046656040042a42fe0003c080009d031a88804a74f0240012447250004c0807f43015bb8800e081012d000484806a,
  0x1cf08007808039ef05e9c880c25c2f3c004c080fe4d000a74800c0801b47176fc4802a0f6420002008445090001a0854a080606b00660c80d20804e9b007038807408002830205008006030d540016080013d06a038801e080618b0022d4803802639c000c0807ea70025e4800c9bbe44002e0689d00290c89a50002408040f90066588030086bb19000058807c01bc90000c0801cc900718880060861bcb00003c8008057c7c003608025b1002630804608039e5001614803c4102a4004e01f3b00030080091d00d29080180800107021000801e080178d0009848050ac4ccc001e02df6800a2109b94001c32ee9c02c408000fb04af4c80020b7320001e0808639001984813c85434c0086080cdbb00886080dc9db3a803720801079002b14821c2fdc0c000e41eb70001e058c6c0006080bcab0014f880a008021e5048ca8800e08e9b40006,
  0x800d870060a8800208010a300c40480222163f000680834a890003a080220b6304002483fd3c00840297fc01400800af301cbec808a080268f0570b8851a08041f9002de4800806badc001e414f98000cdd4520003040b68000b4522668000a133c5c0030128964001e04bca8004417f4a0008e0800089062cdc800e0802e37000d18801e0a9c4c0012080017f22a7288046080162501d94c80320801d7b0095f8803408001fd009450801e2a3f0c001208115430012908020080116f13f7f0804e41095c03962f8b6801f81c4ed8001008005c9bc11c8800c03e52000206159a00118570ff000722ed2d4001e0d4970000c08039830007f880800800a9901c61881240800f29085110803e083471b0000a48166080085f02893880140800175110300804642048c0012080007f0749108002080a0330037b48028080010dacdfdc8012,
  0x89d41b00004c800408010f3003294807811ace4010a039560058233286400362dd4b0004c08003f50800a75003829002408004ff69ec1080605541f0002c0aa00800a62febe4019a080048b07a008800c08000e9080050b017da1000a0cc66c000c020994001408000d30bd46c804608fdc000504f8860005a0882a5d00005c80240364fc003a080cbd1000210801a01e8cc003c08c753b00004480f4080cfef000dec80969ca4700006080295d01806c8072c4c080003e080055100538482e608016b50380888206081ad4f000154800c22f37c006476cb3c00121d6e3800d403fc80001ccef1a8004e0807bc70082d48036080031d222b4080b00850a000a008000a7739b6080d80eae10024e0e330c004608e0c4d000018800e081325b00073c80360820cbd0007c080240822c80018080327701121880580800b03019de880180803923014cb88018,
  0x47a82400280806c97008a0c8036bfc4d800420801c2701845c80200803ba70005a4803c01c6b40076080129731cfe0803008004c100468081da60cfe400482d933c001e08129fb000300805008002a5080043f0126210154080074b015528810a44c4ec0052079b000056c53734025208012b30250f080a20bab3eb00000480301f8f94002a0800a61003158806411d630006e08162110001b480284c6fd400260506d800a20801ef708e54c802e080020b007878800c0800a8500174080560800a6f117a0c805e036d68008a51327c00020800bc3057d4080880db4b0009c080b1e50006d8864a43a89c002401b10c004003b544003c2cd4ec002408025810b0a54801e080006508001eb03552100300800003acfec0802a080051700a4c4805aabaf68011a09cf24000206110000249497d800120805c890009bc804c0349bc00380800ad90019648030,
  0x214d80018cd9ec800420800b2d00199c8010080013703243c80720801475010ec0800c9000d8003c0801aab006090804808000b50b466080960804109000e04800207a7d0006c0809c9d00018880ee15525c006608031c30033f080260800dc702d5b480d20801d3f0a870080581f1f7000064977b4001408e56bb000044803a080037102620880b401a4c000a80803a150004b0803c2bb9480036099f02700000c80360800557007c208060080020b02cca0806e2ec12c022e087504d00005884b6080ba170001ac8006035b900040080029500e4f0801e1da1ec000c080043f0285b4800c08a9d450000248006080035f088ff8805c080061700988080040823597000c78805008288af0004b8801e0805c470014ec802e0804c210003c08078080059f32163080960801ce100a35c803c08007510118148054865cd4001ed9d05800c60f8fc4001e0800449179400802003dc40002809f7500056,
  0xb4e0e8001e0286ec00da08018c1009178805e8f759400cc0800b51020b8c80322f3ad00078080059f0246408022aa07b400300801a3501ff2c805a08006cd00d9f880260663ac00061efb5000a80804a390013c0802408005cb92603880cc080027704432081ea080026512c414802608003df011bc08034080501b0033a881a05cff1802c821b8f8016a083568900019c81721ff17000481a8140009e08d5d0700004c802a08003b90088d0804c0800eed09e4a8801e0808d7100030c8044080b141005d04800c08000b52fb0fc8028080114500201c805c08006cd009bfc806a08323530002a0800225b674000a080017f1e133880320809c23002c24810802840c003a03a320002a0800a9f0021e480cc08032ed01fa4c80207c4d7c00481dcfd4001608004cf00a4b88096080b303000204816403d66c00540805cdd0063bc801c080078d002f0480ba023d30026c417a7804b0,
  0x800a7b063e60800a5e731c009808043a5020354801c0805f090020f480a206e3a0004e8504dc0032019e20001208020ff0286cc801608005d500cc90801a91606c0090cfcc8c000c0807c3100083c803a08003df50ddb080b00801ae30012d0808e08000b30210fc819408079ab014e9480d803668c059460643c004008007d30102e4803e080030184f9f880a808004c7012128802e125544003e1c8950000416efa80024080000d2538c0802c090917100005880100538680048080008908003350db5590012ab5e8c004a0804f87000380800a14967c001e31a730008a6e3d840038bf4d9400640807e05002fac802a0822f070000f080d402931801c008004d54aa2b880c0080029300c0d882fa080524b00041481c208005f39f6f9081344bc4a8000c08038e3000a7080182abbc0000c080037701f388801e0800c0b004664801e08000e506ac70805468ad880058,
  0x80067904de6c802e0edf48006208016ed16c81480061e12680022c19e9c0084080163d0f75548090080010d01245c816208015910021a8805a081d2030000cc800608000e9058d28805c080066500b0908012081880b00055c800c143d2c0052466e3001f20800199011f9482a20833d81000058800a09945c001e080193100b2f881d00800c8300222880d802dcb80082dc743c0018c4af340014080adff000274800c08003c706514480460808bff0034f88044153fe001440d0f5800120800dbd002d8c80120812d51000df0801e0379ac002e0722e80026035be400281ac5a4002a08018a700d428803004276800c00801cf300097880240800083080024102a4e1003e080f859003dfc80100baf84038454ba6c01f4090773500001c826e080266900061880440805bfd0003d080540816fff000128803408000a779ede080260808cad002af4802e0801279004248800608109f70000e48026,
  0x8001fd377c10802c0804d27004418809a0242dc00320f59c000243760880072052474000c08f1c4002a925598004c0800059080019906417100a4672628002e082b17d00011485480803f9100385480fc0992ead00001c80300802db5000d0c80280374c40002a4d91000420801ce113ad14801879b76c003a080008306583880200807fc3004b688028045618006c0800119027ba0802a4c1fc40006080751f0011408056092a673000034804e08000ef080010d0eceb9001c080019101be4080303e17200020243e200018062c30027a467ab400420e6928007e08017090034bc80262ab65000600800d3d0027d0807c082169b00022880f069f0d800e05c7aa800b208014b717fdcc81e208026dd000dd0808a0800097135394810803c1ac004e0802c7700079080280bbfe0000c080015b01c6f8806c0245d001100800d8d2d9bb0800a6958ec002c,
  0x80f1ed000b98803a0800d130051cc801e18af3800020801b23005e3c8016232c680074080e6f3002c60800a0800107080023301a8ed00020806bbd010da880d209ac0c000c082e2590001dc823a080410900996880e4080044f1203b081180800115023ee0801e080035f09f3cc8002094e7dd000020805408079d5008b788022108bac002608030d1003cc88022788f7c004a2714900028080041b005400812247645c020a0446d800521d7d5c00020800a4901ab00801c03f1f8009808019fd0506a8802808005110072a880422418b40054080146f003d748042080266f0273a881bc080059f068be081d408d3d23000018805608065a100034480060800f1700af408058054db001a67ff214007c08db7c00c8027eb400220801d3f173f2880320c904c001c080006b039b3480360315300008080c5410016a0806a7c4394001a09efc3d000008820e6228fc01800800fbb3de09c8006,
  0x800209007094800a08001b787d18880085caba8000c0800e5949f8e0804e0801f510812d4800608310430002188004080055d0039f0804a08004cd003194801c03c1a4029c0800fe9282a348048bbc20400c00825d8900016c841a08019db09adc8822e080004f12ce7480720800b47005eb8805e10266c0090080249b0030e4801408020ef0059d4800c6936d4001c69ebd4003802acd4001035c61c00068220a8000808035b7078a1880220801ad5003d148002044da0000a08002ef04230c80062709c0009602001c00842b368c002a0946251000018800608006ad00369c8012b54e980036b3e434001e08000710800089043c2100c608006df014fdc801208006530029d0800c0de738003008001d300fa388018080076d00e2f8800c080b50f0012f0802c082a2cf00012880404edc3800420801f970e21ac830c09a50c900000c81aa080281b01996880060800115a80bc48068080055113a53c8012,
  0x80141b0090e08036c98324000c0801727076c6480180800bc30666a4800a08019ab0117188062080074f1ee914806094cf24005e131718003e36aff4011e0800047035ca0826c080062305cb4883b408001990800481025d2100a6080021d13ee648168080025904449c80360905cad000018810408008a5846190802a08fbc40022080002b080004f16d65900609de1f80008b867780010857388001a03f4e4004e226148003607ee74000c0801b9108115480dc08002d769e09480380800c6103472480348af0e40078080016115e9f4802609c838006c24f730000c08001af00f2f880340801ab113d8b084801ff7100108080138100e640802c0c012800780805b2b00027880165ed7b400183a38b400381bfe6c00601349bc002227c498001407d18000540801ee30053388054bd5f50000c344638003a08046810160ec80322508400012,
  0x8000bf080033d03ea5100300801f1b0d3670800c1dd088007c080183b0010808024083118002627e884005202a078000644e83c004e08099910007208032390be400222d52c8002a68e4040032080b4130005c0801008002514de0e0801e08000e92d2ae480320802ccb016a80803a73ab44000608092ad0006008014586dd8001005197800f03fd15800480804d8300139880200eff78001c08002932af450804205c49c000c08000e308001a51da3e5001e080078b096618800c239220009608001f308001fd04d3f5005a08000bf028800806e050d94003a0bd8d00468080010f08002f903ea6102f00801b6b1f1800812408b6ec100004880d81288f80014080058f06bf60802ea332cc000e08002e700f548801688be04001e0805e07000f008080080043f007600801005fe20004408007f7082df880480802c2300434880240800e6b30548080700800455003c60800c089a25b0000d88014,
  0x8020890025f0805808018430019e08032186844002a0800b230132e880224b48cc003608004e10446e8800c0802a730026a08008087d6c30000d08058080019900c4e0800e080510b00032c803a083850003c026b68001a0824e110000ac80a20802b4b060d6080467502c400cc08005a704f44c83ec080be5d001534802a6d6eb0003a085e38700017480061febd0001e2b1dfc0036080afd500298880a408399f50007608076c3ea9c022a080112d09296081b6db40e400c6116818001c0802be7015390803c085d32b000048802a10b9cc0044080095f01035480100693b4001a080040f0d0d688034080046308004c1008d610006032964001e172db8005008005770091e8800a080483d002f3480201e2ecc005e080103d0261488006021da40018804f0c00060801885006ea08018080015d080048100ddd100e0080013304d4d081a46f6cc804320800fad02869c81020800151240e008108,
  0x80085301bb648020092c7250000148040216e1c002483d45c001e1a5590002a080715f01143c806c44d48c005036464c002208001910243008398147470001c6b2548003c030ea0003806eab000965b4344004279cd00004208028d903099480160800b8d00165080140e702800a2037804006408005b307a7b481d007d144013c1153d4005608000d32474f880122834fc000c08158ed0000dc804603f75000120826f3300018c81267f1d60008a5ce464005c08291230006c48024027fac004608000b312f780805079bfe0001008000d301524080180819859000150800e020aec000c08208a300073c801201dd68002e9e6d24014a0800d4f18961880d80800455024288835608007f7050be48172621be800c8084c7e900015881444acbf0002a4718d4002808000b5030bdc806e08001af08002e301657100f0,
  0x21849802a0088036500002881560801a5101fa8c81680fe194000a0803d1f003468802a0764dc000606df38001e3f23ac00fc080510d001ee48032064120002408029bf06ee18804c0801ae3035400806208011ef00110c80a2306548000a08006d90de6b480789b47d4009008022850010148056161b58006a08016ed01c6ec8050192ddc007c260e2c00320802c17056848803a02e494010208001f708002b3028aa103b408971510000188050049e88004808000bf08001670139e90082698f34002a04bdb00006313fa4004208002cf01f7a0809203fb2401c00c79ec0032080a3a5006b7880421a21cc00460804f85014da880a4489800005a082ac250004e4801001a39400140497bc00720800049444b608010080230900c600803641a444003e267cf80022080546d00b88c8074080b76d000f8c807208059e3005b588148080dc850002e88312,
  0x80136d2783a88004080098f0bd5d08032462e74002e151b30002408001072a82c88018080001f080067f0dd6e9001a0800c83688714803a0803e41013ad080bc68c978006689a61400c4080161b00ba24801801aa84007e0693d8002c08002d7080035f02a38101480800a93003cf0802a080452b012b1c812c0c20f404e012d284000e08084250038a8800608eaa73000014801874a40400ba080735b006ba880820800ed500e48480e4080180700140480663f8d6000484e6cf000300800137080019109d531003008032f3071910802c0800db70602f8809608001011591c4800c0eee8c001c080057707794c809e9cb4400112c0b4b400360802185002f10800208008dd060dc4801e08019ab22d210802a3a061c003c080018500aad480300804df900044c802a08036f7007330800603de4c0072053380007003c66000680800425023d1080f4080063d0808f880d408004630040408006080027717df2c80c6,
  0x80006d28440c801408556750001f480cc090bbe100001c8082080113905986880c208075e50059b4806a080006d08000f1244861001808018ad005850809208005bf0edaf480e20800013162948846e0800dff01f074830879f0f4002a0800655156d58801c0801c3304fbf080260f354400160802cb301b288802c039280002e08535c70000b4804e08ddc8000e080010705c52480420800883003398802463c4600010043080006e1dc5cc0058082a04100008480480800c41086ed4803008001a5080035904bbdd00060800241013d2880300804159000a088080080599f0004888048127378005a0800f4d032734800c080f20f000e0c808802c664000e29d2f0001e0206bc001c0800815b32d0480b06e64ec026e04b960035629134c00b4080015d10cfcc818c0800e4b01c2dc800c1bcf3400341cd934003804f84400400800a31001884803825592c00221e57f0001a0d640c0012,
  0x59d284002e0861031000150801e0ade8c02586f795c03a808176270002948078024c84007a08001072121b08012b7481400660e3420006a0800c950041c4800c0800e2708f7b480020803a6700ad30801008532cf0001b08086169f4c000c080697100203c8022020268002a08002950c6f8480080802fab01c6dc80a6085ed80054080792501ad90804a06136c00300801ef7000b2c8012080ec21000248802a222b6c003003de040090080275f00376c800c0735c4029208318b50002b885f008342850005d88028080033b0a795880a8080023300787880904d4a980014080ce99000d60802e45c7d4003c0907a400180804ea1000774805a0800137277c68803212f9ec0058080098904e1d4801208013f3078870803e041714001208007cf0059b0805a51dc7c0018d827340040080552b0048fc8048080065511405480442909d400060c85a800a6,
  0x80005308000a705c8d1000c080bd61009cb880180b68a6b00000880540801ab107d06080880809ba700bdf081e00809ef9003d5080260800371004bec8066061448034e828c8c001c08113dd0014c480200801da5146fa4801e080a0570001b88076086976f0001ec804a08008db0024888034087540002c0802a2f02ddd8807e08efd4f000034808208000711ea9f88044080042d0115608046080002b080044906f36d002a080009d080015122b301008002420000fa08003b9568d4c8042091b7800485a07f8003e0800cf723db3c801c08023ad04e0fc871c0b25d4008e080049d08e65080b04bdc30002810a4c000320d897c000408000e5015804801401e1ac003408009350e124c800e0388a8000602248c00760800aab3a69b0805c08002c5309f28808a138d9c0012080008308000e50319c100461f002c0018081e67100008481b224d2a0001812563000160879a7d000024800608012310342d880c2133fc40054,
  0x8003df00690c82a803dd44000c1b41d400ba126a6001420a9acbf00000c83a40800de700d1e480280932dc001a0826e81000eb0803a08010a3000edc8036080357d001470801208014e30025bc809808002ab08005d1006905001601c3b0003608002c508009d9005485007a08002650800287040ab100300800f2900107080783eb4c0004608095570008dc800e204278001009052800aa0baf5c00700833317000294809813cfb4004e08b1a9f00002880787172a800400dbd3805c407f800008a0b29ec019228efd8000e03470c003a08000b503f7388026070ef400720810ab7000838802e080a1050007448008080952700d0e4802e0800e7d08e1408014080353300090880060800101a2916c80280803103013a4c8030099573300000c800e100001d177340801221776c007c31b18c001401f28c001e08007270d7840809c080063d019c588084b38180004e080037308004d500f015008a,
  0x80c96b00153080420801b831f884c80180800167069f248036080fd19000150801a0748cc021c08010c103d904803608022b702c96880280891e130000488042035544002005684c003401cd4c000275f4e800360800841080096b001aed004c097b84004405c434003a083828100007880300801e490bf5c881440a9cb000c60802fb3000b7c80900b2d1c00fe08f498006a338064010a08199d500230080a0080007108003290837c104d0238a60006a32c40c0018080193302166c80120800a49bf6d788050d6a0d80040082f5bb0004f880720fd26c005c0851f490002bc809a021eb80044088019d000080802a19426c00280804bdf000fe48008080394d00099480780806b0f007004802a08071db0003388036cf148c0118503d3c005408028d9000bc480200800ed500b06c8036029d6800220801f510ca1dc8080103aec001c68430c007883cc1c0018,
  0x25068006c070d40003c0802c3900fd3880840ac8c0001806c0f00006080262900123c80aa6efcb0000a0802e7900090c801208052c900faf8804255d424000e0800a1f136598803c9f69a0004c0801efd001e48801e045fe400920476c800240800db704cd6080840d605806b8080092f0f6078804808094a500838880360804db3000d44806045a67400ba0c7998014a080006b021534804a080332f002470801802c5a0000450c0b8000c080017b0181808032331114001c080277f000c8480200800bfb05264c809c6564f4004e2f663000400856429000030802a08002ab7006bc801422c6dc007803fbd40036080637f00033880540cd8d0003c0fd9880012085bc4005808ab523000054802c860d7c003a1c62180152080008b0a2a54802a0819f3900014080cc08009590119f8821005eca801ec080107307d5708220,
  0x80002936f5888020080e1250015e8802408000fb0651e080100801a4d03d14080fe19144c000a696a5000200805723000550801e08000e301e3ac8058080042d04dba480ba08014e71535d0809004e6f0025a084889900026c81800a4a2c02d00802bbd04664c800a0800f6b00973880146128200018080197901fa30805e209b140024080c8f90001d4806e08007f7022bb0806008923390000708064080a10b0076f8804458dfc00012b445ec0094dbeb1400060775c800060734c4001e104be00032080036d5abaf480be0800d2113ca40805a0805b1f001914807a08043a5002b588058070d28000c0800e95001830805608b45990000ac800a0c1dd00024080a1ab0001988018184b7800c811966807c8043558006605de8c002420646400100803e2901b4148026056de80034194f70002433cb8800020800599013364801008054c5013fa48006,
  0xacc2c0078055404003604f4d0007422d9d8000c0800047089ad080120812b3f003bfc80060606e0004c118758000203a4d400421f96c0001808007e1003130803c080552b0013788046272154009e080121f033c708124080031d1f7c88806608003f534521c800808031c3000b0c801e0800481013130801c0831a8008625147c00ba01b23800c002459800a808b411b000028800a08151b500021c80a445d2340088080918500030c800c080ee4f0001ec8024080151f0043d481260800c5b5520908096080089b03a434800c38f91c0030baba0c00500800dd54ebd7c81426987d80300078e58016e0415bc0014082cdd300007480b408007c911a75480b8080169701995c8050066df4001e08004a912f1f080100fc870007408057b50004b8803001fd4800160801aab00546c804a080970f004ef880060802149000f1c804208684230000288118,
  0xd78794002c08001f706f28c81386cc71c01980efe1c028e9c9f38022c08008e99a73a0800c0819097001518803e0805323002464802e233f1000920801c8b00dec48004081bfd30007ec805003fd9c00100814cfb00039c801a8b2d10021a080015b217554800e0652000034080086902cbf8807e0800cb5006dec801e0800dd5002b20803c0b86c80062741704001608000f13413b8803e0800fd12f6ce48024080a6f1001da480ba081b4e7000bc08064080485b0006d880420800a7500288c8032248510003a04e4a400ec547fac003c17b08400fa03fa0800320804289013ec4801212b6b000301d3e90006c0a8dfd70000088028733fc8000608057a90057cc80a801ddfc035407e59400bc03b2ac002e09363003c2080441702c2f48028080062b00f99c805a080074b023c588032b5372c007688b018005408001253d0f508042,
  0x8000c10e9f7080720e1f840036080036d080059500d62107860800b1b0dde448036074f88002012e0a80022085a5ab0001d480680801723006c448006080712100a328804c0807ba1002670800e15d12c00421bda50002a0b7f4400ac0ecebc003c08007c90041ac80900800be102f5d4808603008000603dad400016080f7e7001b6c803201eaf0003a01cc44001408001fd080039702b52d001e026b480106721dac0234080a34900429c824008001bb080048b0245f50348080044fae2d2480c008003cb0306fc805618d9780006397fb40012080011b05c888806a08000171292f480380936f40054070424000a0a17a8001a80558c0024080bfad003c8c800c086ed5900002c805a080006503ca30801005211000201040f0000c08001fd06f5488006b0350c005a080821f00173880040874ccb000030800208008c35bf72480d20800cb9162db880880bc0e80036,
  0x80f3c1002324801e080064700d37080a8080089b006d4080de08007db00ae1c802802e3a400322db6f00040080062f006930801e431cc4005004234400dc05d09c00200800c2f023bcc804e05cba0005a08015490f0754802ad2ea880012213cec005e3f2838000c03ed6000a8080038b05fbb080ce0806a3d003b6c8042095bd9500001080240f7cd80012168cd400280d199400360800d3f00c048803808004ff006cb8806471bb90003208011450eaecc868a08043cf0004e880fc01b9a00010080094300528080187e83100060080265904a3d0803c08008bf01b0a880024800140042092c45700001080ac68878800261b4f0c001e08101ab00259080480b00e000780884f00090baff10001008038a700dc50800c2139d8002a1313040026080051b0258e880700800fb301183880a8d99db8000c080296900dfb08060,
  0x2553dc004608000b507a4188036254544000e0800f43003fa0802a08003a9be8c6480040801087012eac806835e9c400e2080005308001c11aacf1008c502a78034e06ec4405400392bc0018180aac002e04cad0003c080bef30001c88006271c440012080153d080bc8805c3c81b000180806ccb0007608004091f98000c0800b035b7e80804408019ab19fbe8801604806c004408ca3400405289cc004809be2c002c080016108245c8028087b139000144801e01ba5000200802c09000550802218acd4007e080f563001d1081020819961000c9c81220800445251998813c0830f7d0002708014080663b001c58803601c004001608002230627f080720ce37c004208087350038b885dcb54eb0002a08041e700d92c802493b724000c0754a4002c0740bc005438e96c002ec9b5e0004408eaf9d0000388012080134f0139848054,
  0x8671a50001348010076f8c0060081d8550001a4816811b2b400127cbbd001ce08000bfb758a480140800e2700986c80b2080363702d85880420addfc0126081d81f00154883cc080015102c88080c20800359033d3c804e08011830059e08006080139300c194804808073e70001f4808408140fb00172c802a08139130032a8804c08002f5007530800c414a08001a08000e90232cc801e14bd48004808007ed00363880ac080047f016b608164080c71b00300880ae1f07bc010208996fd0000c8803c08003fb05c6c080040e7f78001808027730043988014081028300016080040836ca70003a88006081e70100023480420800e1d027f4881c208044a100d1ac81b8080060d325e2c80b208055fd002310837a07886c00ee08064430005a0801408001a5048ff8800c08010b10b09608010081f4710000c0803c08020ef0ebf38800e0615ec002801e984007e08067190071a080502000007080003d43c041000a08010913061448006080008908001671193a14056,
  0x524dac00540802be70c4c94800418af8c001a03e84000520b8e0c000c08d06c007e080221b05faa8805a1b108c0032080040f2f23f080161581b4002002720c002e08002e786ddf88056080017f4b25b4803c064174006023756c00a80804e3d00493c80463137e8001a905044000a082f9a10000608086a718b4004008006830158dc841008003d100d5a480280ce634006601d1a8009e413d8c03de042ca0001608000f1080018502316d00600802cdb022a4c80368acb8800065efac4000e0277a000100805b1900e4c080501923a000300655c0000402d82800a80801a6900133880304152480038080b01b0001d8801208084a90065b4802e02485800320805003008644803608000fb014d688034080094d01dd60805608001eb02308c802808017770044ac800c1f38fc00300801fe700b0f4802a080b62f00a5a8801a,
  0x150284010e03ab38013608001f700fa1483b60f90b0008a0821e0b000694801687ef10008408000df0504a880241cc4a000180805ae500033080140800ab5099aa8800c2560100018080050b003080802408038ff007e38800a08008dd0046ec80547d9814000e034be000340800de5153ac8800e080813b002cb48024080089f6beab48018080023906de1c80e284be2003c8a03030011a03b954001040a6640014082060f0003ac80720801ca30008b082ee6ff03400ea080ff7f00020080347f1d1800540800e2f28d550803201ce04001c080c8dd001764801402d6ec003a5eb528003c08000e901284080540b1618008062d3c8002416577000100805c0901a790801e0800833005c4c802401ae14000c106f7400500e465c007604891802a00800ae706406882240801ddb019280844e051dbc00064a8308001a,
  0x81fe85000c3c800c269544003e1e4700004e08002c5c2aa4c806c16b4f4005a043b2802d0043748019c080730d001e0080d2254ff4002c0a6f1c0028080092bbb6bcc8014385a8c007e5555f000b808013070873608158068d70000408018f500952880d20802afb0869f480200843379000284800abd5f700080da5090001603c8640044090f5c500002c801608006412f9b50807208004c10082ec803e0801d210244f083b80801dd70237c0807e08003135ddfbc803e051838003a1340c40122081c0d50004f0825c08008cb013068802a0200040008577994001c9309cc00261279f0002848cae0007408b79ef000088807c2883c0002a08003df99df2c804a0818e59000ad880b208659470001d48060333d7400560800eb9051ae88004b2c200003208005ab2a2fcc80180803b53007c1c80161275c0006e04f1bc0060,
  0x1fb0e40206080013902b0d8866408d6f000120832e4f00018c800808010fd001694803a080312d009bb88036098bbc006650097000260486dc00340bee54001a10b4b8000c02ac500028080043f49bf008074080a2790009f880363ea9c400240806ee3000a4c802208011d100c060807a0800b9900e92480281253ac0072045e28005a1c5f3c000c080028760a4dc80542128740074118f3c004008b77670000548128080872b00026c84c698f4c00336080027700f4a480a857c33c001208019150108608012049104000e01c4e0000606922c00180df3b4000c07193c00420800a570ba29880360811015003644804208029ab004fd8800a2cefd402c6080b855003458801608214c00120246a800620800e7500a814804808155e300058c80be080000d14d408c03608003e515f354804e15a2f0002008a910005e,
  0x32a000008162c10005ab856040036080002908000710fd731001c23cc88001e0815c40318080136701a15480620cc17800a802aed8002e06a404008a08004491183c880f0079f08000c06cc3000140803c170008c880540801b310098608144532a68004611f70c004401c4bc007c0800f7f06099c8356080241900242080280314d0002008013ff007b7080180814bb10000e0801e080756b00025c8028080457d03c6fc8042080bb0002608361390000ac8016081e58d000348814006173801e408001f34db1d0835a0800eef01f79480ba08011390076c8801808040870329e8803008056d5004038800e0ccf040004080025101ce9c806e277fe800522a2574006608d54f90000188020c87c58003c040810007c09466c3000018804808092e70016f880020801e8f0037248012080576d002080805408009ad081c388030080876b00177880120801df50221148028,
  0x5adb0005a0805b2500087c8056080011b01157082a0080089b07fc10803603da8c002e08000c10b650880bc08072430002b081140801f0d00f638815c0808c39001f108028080570500c420804e0800455111e9480127c18e00014080d1030011d8805e0804289001764803e03dac00010027f60000808005b30925f0802ad6f894003416476c00a20840c2d000210802c0b03180046081ac150007d481860801aad1942208060080008b08002390a7e21047a06ccb40014086216d000064800c080bc23000df4804ebbc3d000a008004690f2df080a8081c9c700018081260814321000264806e0801949009058803c02552000060804c7f00c8e48048080137b00166c8018028b94001e268ef8014408017630015708010685590008a3fd4f4009210012fd0015588106080004f53b3bc806e0802c8700ea10801e0802cb300535c80940807dfb0001d48020080015d08006b90182a500d6035c400030080207d01b2a08030,
  0x801d210039d8805611a9ac011a0801b5917f548803601a924004c0800edb0212dc8012080025100cf90801e43f9d401040a9c3400660e7fe00160082038100162080da031eac01ba08000e903fdc880141a8b10001c07e2e8003e04df540058102f8400c074fb8c002a088008016e18cedc00140800eef2f61ec804e03c32801960c08c400060802f4b0159008020080109301b2c080780805399000c50803a08161b300030c806c08041cb0104f48032133160007e0f5dbc01000800359187644803e08000c108001b10566d9001c0aaeb0006c080006b08006f1021f79000e080ece7000184804209bdb97000008803c14a380000c080580d00408880a086b66801c459afe001f008001eb02c34081a6080107b094354803657d3b80028080027703d278804208e657500003c800e08006df002348803c02a9a00010081b487000780801e08001d34bee5c802a,
  0x3251d00002096901b00002c806a0800133080015b0225d9003e08073610098148066080009d033af08010080013d24dbf080e02dc4d0003608ce8910000348018080741b00d94c80580804ab10461f483666f6288000e459724007803001400366e2840004808000290d0d90805208006a31813748200100017f0391cc806c2b9e340030050d34001202fff00252036e74002a0809025006c088004080010f080023b07ff51000608003df080074f00531d00360804601001a28803e08001d3310d6c804e08001a5152c2080220560ac00500800241080030102e53500a001e27c006e0800fe91f83a0801027138000182a13b0006208004bd043d8c8046080788500d2008014080042d003f98816608024cb008f64809608005bf05fd6080021e1f5401540abb1c033c080c4330064d481bc01b0cc009808005fb0bb664801008000497ee94c803e0a01b270000088070027e58000825605800060366040022,
  0x8008bf26a0dc80180818c6500023c813086762403c60629b8000c080009508c460800e08085a9002dd4801c080221b000a2c80020800eed2ae218806c9877f0000c03d2f80004d4a930002c029a58004e0821d5b00026c803a0913ce300001880140d8640002a0804ecd0004c480840893d6f0000a4801e0800565012608801e0a6e2c005a20eb38002437eef0004808062830029e08016219024001208121d50006908020021190000a08064750088d48098afdd340108080ac93006b5c807208000c7016c7880469a86e400021e4f4800060802c6900800c8016250d70002a13181400bc1e4d140094ccb3340012d37fb800242901f000680803b23000b2080fa492174019a3f5fa800060547dc019878ea1c0100088690b0000cc81bc08002830093fc812c02e9bc00ce0255700004042048003c,
  0x431ef8005a8e08b4000ec99448000609847c003a080565f001d2880180801b91001038817a08021d70b6904815c01f8fc00a40802149000a54807e1d82980024d953b000fa193404003208109750004a880f608004c78d94c4811201bb28004a080018d1104d4813216e29000d608025b1003b1c80a208000bf080010135c0a100de08000a3b19a7480120801367013b0080200803af3001ac0804208066cd008e4c801801e5d4003034dd34004e080ae710012b0803c045158004c0818d3d000c0080309343e0037810000830d2a508054083266f0003188132080286703602480cc09d370d00000c80241b2f4c0014428f74001c0f735c009c7d1f84001408012d10073ac80427d938000301132a0022c489048016808001f303a60880140524b000c608126ad000f74803c36c484002a01bb38002e0801e8f151ddc80900929940014,
  0x818c8000c02b7f000160878e0f00009c80068ac948003208001cf257644805a6ac640003c031e3800360320ec0030039fbc0078d8e8340012080c383002ae881140802fcf00f2c0804e1213b4001201b800000a16ad3c000c080033d0b5dac80560804997001898802a08073ab008df480160800d87001848806008012531285388228080006d1372988188388898008a0dcc1c005401ba4c0010249c6c002a07231800d2080007f36618c83da1a29000192080025f05cbfc8022a96d58003026caa80024080127d086af08014080046900c838800a0845305000444801a0800821344780801005b0e0001408003d1afc328806603a06400784b473c0030490f0c011a31d1b80142081012d001a3481800851a9d0001448036080011b02ce08803821b1e8008e23a4740122117a88002808069890002588078,
  0x14d7f4004e0805e070002b08010080010d0800161018ff1004208beee500009c803210000a70736d8801c052b900026080112d003d5480f40800d0f5b9dc4803008000c709a5fc80140801f01003c5c8006080e7dd0051f8801e02c02c00161e4b00001408000a30544e880b2080006b1cdc6481b0110634006e18bca800308ecfa80060081772b0017d88198080042504400880880800443009ca8834a08001019c6f1c802a080312d000850807e08ec84000a01e7e001100800761004240800c0804c070003b8801c080871f0013b0801e218d24001e08008695127788014794c30001e56dc0400720801a35007d90807603b12400e43d7214000e08000e302a5e0801c07e8b8007a3b314c00060800bcb1ecd78802a037f4c00600804d8100041c802e080078b0f622880f8082775b000518820813ad78067808030d10032e8800c08000ef0800449059011000e0898af500001c800402ec2c0032,
  0x80035988c598800c51413000460800065078e1c80ba080dac3004b90800c0800257028ed8806c01abe0003605b1c40032297370000a08007bb30f15c80600800b2900f714803808012714434f480a00801169085cbc80260840e550002c0815c24f1a801240b13c001400800f9505c0c0810208005ab0053fc8118080166d0043bc811a0804451007ae8801a01b2cc006008190cf0009bc80100801d75001af4800cb2400400480c542400b0061b34009603d31000fa08000a713f3bc80c20802b2703e7f8801c16b5a000440818e7d000578805208000950719dc80140800eb9000f4c80483a624c011234c0f8005a0a08fbd00000c800c080229d086b14801807c224004a7b7418005ebd251405e40218540160080686b00795c809e1dacb8001c08011fb025a10801e080295d03842480b00f65e400120472f0001e0801c33011f5c803a0801c4f026160804a,
  0x80221b009a64809a3b1d5000500800cb9100d508028080210d002a00800c0803ee100f7c8802c0804801021d30800c0528c8002a0805e2d0116a4811a080051b00ff1083840696f80166080018d0f2bec8012080163311f238802605fe1c005214971800140803a2b0290e0800c080c5ef003ad8806c0801d7b04e4d08016080220f024c9c8032da8460003c15c718002e0f0c0c00060fc780009c080013308001b7158bc900aa113ce4007008006fdb512a480500800bf5002da4808e140358038c080183b00c7c080e808002f9030db080440801faf01f358801008051350004f8838a08001b710608c804a0802e57023c208022081409300105c803852f7bc00460806113006de0805408017270031f8803e080bed900868c80220ddf2800320805ed9007ab4807e0414080006081dff3000794800408089db0002f4801a08bb5000a00806d73003cf08048205b00003208019450028cc80d802938c0282,
  0x800a750028d4801e09ac080044081f8ef00035080520956be700000c801203142800300803029010e78808a6250ec000c0d35cc002c0941cc010c080125300c98481e00800dc90017648120049c1402060359c000f45ec69802220809d2d0001bc803201ce50003408003a9007ff8802c2feff0001c080438b0010088044080425b000af0800c01d57800a20800f0d0b6adc804e08004e1071c3880fc03464000580800107063b70803008006bb01185080a40801f49002e5880600801e01026b88805e0da7840006080284909eca0800c0802531003d988044080006108ee408136080108707685480d40800f7f13a11c80d8099b0c01961163700068398380000616013c002e054498011c08012af1adfe0809a2e5b040024067c44000808016f90343cc801637807800a4080033703ffa080f402e8a80066080562f00054c8030080045d080048100717d0254,
  0x3b36fc001c03ea840002080274d02f5a8803408003474bc81080500807b3700c110802a0b579c011e076b6002a2b92bdc0280188c94031a080223900d49880be082f7a700048c80685d6f34001201a2e8000408006d3006750804208002bd08007550053ad008c089ea0b00008c800a590c40004e7f88f4003203c94000460209c4003208005db005530806a080157f119b748006080025100af508014080a4d50006688036080018501e074809c0aa294001e0800ed51173f88028080ff8b00205880440809ce30021d080041aa9a800e69e3bb4018c0814ad9002b9c825e080008b207928807e080078b059ca483d8327dac004e089920007e8860b4002e115428001e0a1ab40030080b1b9003b048030083dd5900021c80621a25080004080010101b600806e080b4dd008c2c8034110f04004a08211ed0000b8803608001b71bceec802e08000bf16bd208006,
  0x804459006b2c804c06cd2c01da080004916c578809608006fd0451d4800e0800eb104e830806408001b700e8c880240806965005520800e02e3ac004208005777a900080180510700066177064001e70f238002a080dfd5000e5c804212b9b0005e081bec300018c801408026690073fc8012080055102f4b8804e020884002e080786d003210804208001390694ec801402aa94001608000c508002a1043cc90044136eb00040080089b00219080080800709093e00807e08085e1014e94801e08028c100c77880360800c610015c481ce0800053080009d0820c105a415706801a60800e7d00611c80160d26000024080139d053d48802008001b7080040902ba99001e3323cc00285966f400120d1778000c080fbe90000f080200800455014810804e08016af010784813809a8b5900001c8046080085103b1a8803008b29db000078807808003d1005898802c0800af32e9d3080100f7cb0001e08000e5080022d02c13d000e08095bd0087888042,
  0x80819b002d3480588cb92c00260800053080011b034c89001c080010101335080060801e3d021a2c803c08027d100183c800e0a61500006147de4004c080259f00099c80d22dbfb8008c04cc7002100801c2d1e1010809c15bd880226080143301c0a48044059c3c006408f60400260899ef900005080527aec2c004808056ff000954814002e22c002e47d9c001d0080061f04ca2080420fcfbc001c04e7a4003601f9f80020080130701f0d880240223d000163f65f4004e080003d0ac7888050022df80270277178002899907800b4048ed0003002439000260f1a2c0016464fe80020a5b588003008016eb07e788800adbf444004208054f70026a08014118298037c1bfe40037e7c3df400547485e4000264d138001c080122b160e6080b4045a08000204de540018,
  0x80266500509c8676080015b08001a5041581006c055c08006634950c00080a99ac009008000a7687ca480220800fad029f8880500303e80054c088a0004807e9b000a050b8f0000e01bc34002a081c94f0000a080460b48ac0018080f0710006b48036031e18003802bfa8008810231800680800e3b001078805a080050302333c80e40801837004da4800c080c91100104c8046083a5e90000a880540ce3a0001408028bd00e198804c77d1e000240803901044e08805c1998e001600802a010392a0806e021d84006c0205dc0454080228501c50c82000802fed000a4c802873b27c0006080406705b4e8802a08127c001e08010a3379c6880300800dc90263e8808408053e9000ff080500c62500030056690001608002ef0281f480140802f4502b69c802208062530004c8803606530400561eb8c0010c080007f08000df9f151900e608000e5080063d027995000c,
  0x800b51001fd8802408009a90de5f0800408000470800119084c790032839324002e080235105d648809c49d790004a089c2fb00005c802204a928001451445000645c34180078af59780060080fde50001c8803602007c0066068d6000420800b659ded74804e08073ab00048080060814917000aec802c081e7b50000bc80360c15b000a808042e30055a08070080683f001c80802401fa58008c0ac8e00034080001308000c7ca7359024808008831a3ea885c216b21c002cbf171c001e08068c5000dd0801c03c61800480800ec300b7a8807808047ed02c56880605e4658000e596e8400ca08009ad010ff8808c289870004c08007eb0196688026080c277004924800c2e59dc0034033f24004408014bd05c8dc801601b258000606ab54002c0447d4004608001af07f06880ce031f9400460800b030c61e080b0080661d0079c0806a080999100846c8080,
  0x87b6a700013c802e0467700066080001708000c11e01a5002cb32b5c004e080006708000c503de11000a080015107b27c80060800133260550807812108000962fe6d4003608165b3000a0880da08004c70583f480300808a0b0004f480540801ec100178c80240802287005f9c819e1fd10802260810d0f004f8c82401a3bec035c026e8400480800da3001fcc80187fdac4003c04f88c0082080229d007e78800662b95c001e60bb200032136dfc00280920a4500003c803e0805eaf0244308012080edbb000104804615c840003c08a408002a071b5c003008001c92e377c801e1a5608003614664c0038165e2c009007c51c002e080064d01fe00805c197038001e0815aeb0006c4804c085503d0001ec80a20801723255f3081ca1cd1ec004202b32805dc081402f0000e0801c08001c900bc58805009aa78003401d8e00038438550000c,
  0x80283f0573188024080007f080011519c95104e0244b3002640b3898008608007f7015584805a7088d8001002b9c8002c08019310012d080ca080a6f1002bd4805c08c0a4b00001c801008073c900188480480800815012624801408039bb001c34804e08067ab002d708024080010d19a188802205775c0048d46afc002a081016b0004208006057dec002a023dc00002c8c41400840801e0107e814806008079390018748036191bd80018080038b03faa8800608995c001008005ab06fc8481f40806467002e048012296a20000c0806a070007588018347bd800ae0804ded0003dc83420801aab038ea8846c8344e0007e08277d90000b4803208002bd016e40801646476c0048080dc4900057c801808002f923118c80240b27c40036080cf7d001b60800c1e75a80026483ae4000c0800bc30147bc805e0800c2509a248800e080ed1f000a1c8034080464304149c80320801871117100802a,
  0xd5381000cc08233b70001c882cc0830911000500805a080276b00080c801808000e3080015b0e21cd0010080025932015480360806c05000930801408016b5026af880300800fa1006758803c039050000a080169303ed6c803024cffc00540800dc704f65c8062197ed0002a09032c003a0656b8006e083e0bd00005c801008069df002e14805c0801bc5004114803a0802051004a40804a0811c77002534867c039714001208080a5008bb0806e08b5c402460801d4b14f678801e3416d4001ca5b2d4000e17e7a80058a980d800600808cc50005e8801e08a5d0f0000cc806008001518ec2e480560811cbd000500800a303f5400140a5c1c002a2ff4d000280298e000123f53f4003c070f4400303600b400020803e330321e0815606788c001c01f2fc00321753b800160813c870001bc801408046e5007c0c800c081495d001294813c4c8e34004e,
  0x8001a300b1d880960806da5005cf4809ed40210003408a97b900001880b608003d71756b4802408006df15f2fc802a08000830800185021f41000c0819ecb000598808a30a90c007002dabc003808001df0d0534800a0f2a3000860890540054262984017808003c71ed10482a80294ac040e0886f030000208078051470001c0800d87027a38801801d2f80024080007f0f7f80806c08013d500edd88060080058f03ef8880300870a8003808033350929188106080f35b0003848032080160900bf68800a08002dd0582b4806c1461cc004a5f786800101a860800020dddc4009011d89c005e0800a9f0176b8802003f728003633af0c00881704e4000c08026f5001674802a0800083080028702c70100541a668800900800e21326e68801465a790004e08003f1044df4803c1e5c6c01c20806f530011a883460cce1c00560884d6100004080407b06c00048,
  0x800f4704dd3c800208003f59687b0801008212cf000510800e07168400160800af32dfd68801a08001076cde8c80222ce77000180806fbb002280807208350770000fc801441d6f402f40807d77000e3c820408023e3024a4c803008006fd0059fc821076a5ac00340828f8100075c800c0fd7f4000e080026b0110c8805e03462c001468042c001c08004ebaac4cc800208019cf002df8803a08134ef0022ec80442db29c000c1f1ddc000401e8640012944ad8002a08002b306d1ac8042080001308005fb1feff100325804e400287c3c7400a809daa0f00000c802a080069d0800755004039003c032460002608150df000a5480e22d9ff0022427de5800c467de800162085fff30001bc815c081dea50000b4807a0808bf7001f10800a8e06a4005a3d3488001a494f8c000a08006fb11730080aa080dd3500010c808e0933f0001808012df1a51a080920fdcdc0052,
  0x800293044c34801e0956e990000308056149f0c00060844993000488800a227784012c08198950022ec80843292ec00388b0004000c080ceed004484801e080025702f120801c661848005c02deb000e408000d306e738826808000f108003cb037e1903560800f0705f20482800bb4dc003e08028750750d0801e080116f00af64800408135b300240c801208006d30af6c8800208007c3b112bc80040a17d9f00000c800e0800047080008b463fa10030195640001621945c0024064c14004a0800d55004af88010081d3800d2080003b136b3c805415d7c40024084b7a50004448020080a09d00d0fc80164e4278000208009c70390f48046080089f002bf881d00cb97802580829d77000268829811155800ec04c61000480800c6d007120805e0802c410011dc802608028bb011b888010036048003c04bc00001a040bec01a208008f570bbe8804408000b337780081240858a230000488012,
  0x80ce4d00045c805c080121d02db0c80120800a7b00d19080460801733031284805079c3dc011819dcc4052e0282d8002a082702f0007bc803c2b6c2c00020809da5000538800c08043390053f0803c085ae930002d880180883a170000e8801808008a51909a8803401c29000080800a99ac7480814a0802b3d0319e480d003f174008c080026904a89480280e9124005001b314001611b4e800a808000ad0354a88054087a20007e166494001408033a301a98c805a1bf2d8001244f7c4002804569c005abf526000ae0800ad906681c845e0800295041b188018080253109ab5880300ed088000c0c3f200018021290001e087d6e900004c80e81285a40032b4d840003a080e9a1002dcc833008001391603d480f8080fb1b00514c806027b02c00704552a4000e08000612f1440803a08002e723859c802639d28000280802c690022b08012,
  0x80474d000c408064035b68000c08077c50041a0801e0822f990000b4802c1b165400a608003e500c3008054080052706f9d880b0080049d02a878804e080332b00308c838a100da8000608001cd010054802a7b4e380058080360506c9a88048130a28001e08001330126548030026afc006c0801e49050a0c800c0caecc000c13125c000c08000c501fdac80064afe20000c03715800844695c00234080179f006d08801e0802bcd01e81c800223d54800b242657c000208011271c435083102c9df0001208001510447cc80320276680012051964000a153c90009023b2f000608df81000361a49b4006c08002cf136fa4801a0800a21071d28801e080438d0004cc80420803517016e0880960852bef0001ac8100080224f00300c814496bae40072080022d032d60801a05006c003001dc440042080b2a90047d880540803afd00c6e0800a,
  0x3104804ae080275500b19c80300bb4f40002080069d010648803c08002dd0056008088080100f004590804a01f91c001e071fe0000c3b6b78000606c214003a190c98001408014e3001fa0804c0328080024080085dd38d80802c0dc4f8001c0800cb5039690801402da1800168d1f7401700870e4900002c816eac5520001008001751578c0801e081f4d5001704800809e3bc001208000a308000b506c251007008000c105b230803e6cb33c009608106430027e88046395f4c0632080009708000f101d2b9000a72e4e4000e081244f0007e880040800139080028703c06100060819f9d000a4480681d02840072040220006c08064850003e8804e08017ff001984803408004931e774c800c08010210216cc8084030a8c004208002c50097e08062083a73900043c800a080280700d06880181f2678001408037030057b080700800b65024b70808a08069bb000ef481880e4c440036,
  0x8000ef093c5080240804e1d0096b8800c47fd10002804308000783e2650006e26fee40082089d67b0000f0815c2ae35800500807beb012b08802e60c6fc00180b8c1400069bd9c00024080004f09fc18802008084e3015178800c0800251976ba0801e0b81adb00000480f408001390168fc806604cb3002123b647402c48d85cc004008000e908006cd011a85001a08002f563e270802208038d702c97c800c233484001a01acc000c0457b40008208448c1000444806c08024d70aac94811c0800acf0128bc80065e8b20004e0939a8100001c80360600f80010c7b7c800140833b1d0000b080dc0807057001bd880fc08000c1027ba0802c080071300221880ee080078d1434b48042025b18000c065130002a080af99003a2c800608035ef0060f0807803dc8001460bb564003a080006d1dc88080140812ea5001a488084080062f0a363081d202fdb4013a,
  0x8033790818a0802015f220003c0801feb0449f880300804ad501539880882c3b68005a0801acf02112c8032093d533000020807699afbc0026bcec88000c0800b2d003c708016080048b02f52c804e0592080006045324000c08022ed005d0c803e01b098008808051a3001c08808613befc00b208095b701123880c639537c01ce08000131fe0008500080020b4a560080300b32600024028808009a080016f08001d300a735001a3520d0001c080204d02e48880c60802225060a2c800e08005810053b080600800e95059650800408001c903cb8880360806d2b011fac8006a79250004e32040c00567ff01800a626894400262a27d0005208003f11efe94801a080208901d3a880a20800f29003a1c80520800f6b002070862c080335f00065880c408031270020d0807a025c3c00162f27700038ac6340000aa35d2c001208052a5013ea8801e91f05c000e,
  0x8000590d1cf880180802abb08a0c8801e0f0af400d20b66a8001e08030a90015ec8022093ac2d000018803c2b26c0003c0800133028a88805a080036d63f48c80320800dfd0125b080a68e395c011408002590c693c809e08066f501348080a00234c0007e0291b400022e6e40001e1f8524008a08127fd000c70843c0800653031bd880a208021dd0b05bc8036a8aab8003e040b8c001e08c2e37000050804e03bb84013c03c4a40060080029502268c80080863f7700023c82260800de74dc760801e8c6a3c002c08009350113a48052090c1d1000018800e24cc7c002409f7940006068e48005203f504009808002812b57c4803c080012501e7f480100806e33000a8c80360c4ce0002c0829e99000068800a1d5d6400200800133019d84809408003b302bddc80fc023fdc00e00ad14401800c9eec062e08007e12fb36880320804bd9001cfc803a,
  0x10d4a002ac027bd800300800aa9001658801c08001af132a50802a0891abd0000b48012080038b0040f880020800623047234801608190670009a880320801b65135dc480840a1d94004c08008ef001a7c800220cc0000600800665069d40807c02509800b407b420010ed7556c003808001eb01256c80ba061fa0011208071cb00231c82be0e6dc0003625796400560366c800164277f400120821cfd000348808c081101d0008c080460802d49000b7c804a31216000a8080c623007610801621480c00060821d67000078800c0800b47678000804e080074504b834800e081a69b0000b8803c662b1000060dddec002a080f377000530801649680c0014080236300b00c80b20802f6f001038822445c6d000ae0f019c009c08003970b7b9c80ee0aec0000020c16c402080fdb9c01c41c6dd401660216d8001e08013af00b1e4804a,
  0x80078d006574805e08036cd000450800e17c5340010082338f000444801e459cd8002a11862c001e0801565004a88808408302950009c080200800e75209f008058080019900add08188080b2810002c080dc06019800ae536514002ab9098803e601e554006a0805c05000b58809602b554001e080640900d590804e0980c4000248aab0001c0cf1c8003808000fb027ea8808e08004ff15767480f805e84c0054084d3a10000f4802e0462d8001408005d1005cf0800408216f50001c8800208025b1005d94804e5a690800700801003004ea8807408001f30092e0800ad6e4bc000e0924b1300001080220804ed7000dec80067658a000600800065080026911efe100180800251ced5d080322f69fc01720803a6d0021d882a833de2801000bcfe800028bc6f4001608006c523f9b8801208002236bcf64807e08024190259388024080008308000a73360c1003208003b906fac4819e,
  0x9071c10000308390061350014001e910041e125d9c00320c791000121ae004003008010b10038cc8016080041b0cf3608006080045501b204804a0800be9002fc0801c08000c108002f502f059003c053430008c08238fd000578800cd5b3200016056ea4005a08001af08001c907ae8100f008000614e9de08044082353d00008880300884713000028803608001a508004cf00d2a5003c1bb36c0022081d473000630802c080034708007790045c900300aa168000c0802f4100df40801e17f98c000c09280c000a080143b053238803002a3a80024080314300ce108036473f1c01340b813c005a080bd6b00039885fe3fbdcc0012080f043002628806e08188a5001474801e08009eb010ff080de0d27c40030d4189c000c0c03d3b000004803610ca30002e08049e700302480328c723000e201a7fc0002082d5950008c8800a08002cf1ed65c807a08000712ba4408022080064d002f4c8038,
  0x8017e10ecc14805a08057b5000740800c03ced8001e04534400340800737019a7c8020906ed40022696d80005073e8600006571954004c080bfd5000c6c805a0800e35067ea8804e26fff400140821893000d4c80421669c0001221e8cc00242633e4001808001b701f4d4800c0853ac003a08001254f82e8809808010c101f9a8818c0810639000370810c080f7bd0006d880320c652c05223e8c70001c0800257047568801e080c037000fb480022326b80006256ef400180809c4900084480dc0804bbb0006248002080166f00922080b80814539000810809808000890cda0080343a0b48000604901400660b78400032602aac008a1ff44800480808b07005ac8801c08001b1b14f80800e08b6cdb00001c803016e34c0034999dd4002402fb440066080002908001a30a7f5900960c5904005a0800095080082701a299000e01c384005e,
  0x800e21008c58800608001375eed2c8032082d3d30000c8802a1da85c01320800fd103ab4080368d815c00100a6704900000c801808097cd00194480142ad8ec00ac07e68400500817195000e3c80940804531029094802a01b858001408000e308000e503acc10012080139d3c8464822c03d74c05100dd37c00380f3304000a08029690005a0802068c560004831b770002e08004eb00549c80180814a2b0000cc80b40800f31033a8c802604a8f0006614e33c006083444c00ae087713d00006880300a9838001c598530001409ff38001c084e23f000330800e08388cf0000748046080003d08004a305c179006c0800067080033d04f47100448a66e800420321440012119f0000ba080134900112c824a080129702afd8805408015c50ba5d0800e029444003c4ab96400780801e0104ff8480420803c650012b8804c080042501995084ce07a1b401b6080026500f768801a,
  0x8000ef0eab80804c027d6800da0800c4116436c80fa080089f007ec080c80801813000e9080460801dd70027e480420853ef900006080b414b96800200de3c80004080337304f3b0802c0816619000698803406711001e09c789002e47161280040080025700a3f8807e0d7fdc002a0801a3f0555d8809c080017f07b8a080360804577000e348020080de29003374801c08034d301ba2c801e13fc80008c03b2d8000c18e17000367c3aa4000a08001b7037cb0804ab16a4c000a22c00800060233c40054badf2c00aa0800a63521420805a081740700027480a00bd3cc009808019b50423f4805a0800e9502c4c88054080308500256080881bd6b001140816cc100016881fe080092548fb3483d213d47801280807d3b000f58809a8f8c7400020810a6f00014080fa1b97d40032084c5df0002088012048f1400040805a9d0035f4800809ceb40022,
  0x71a8a0004a080059500881c80d6080d8cd004e60803c036918003208045f70004fc8034080071f052b5481761d86f001ae0803e8105c6f481d6080dc4900597882040801edd0922a0803c08014e300b588802808029bf011ec88140100002b381218811e0801e2b08b9d48072080075500baa88006080010f02e4dc808008247f30005cc80106b88cc001a0748d8001e080164512271c802a0801c9900fb78805241b74c00965295d80012137dcc00e6086c01d00017880160e50d402f4080392f0084e480660800233c893e880320805e7500077c8226065ef8009808004630d44f8802e08f64c001e08006410276f080081119a00006080585b015e5c802813931400540800eb70449c4805a0808e250040c8803e0804a5d0273bc800c51a3b4001c0805b490004ec80c60800089c2697080e00a70f0001e0801591012a5482040e86b4007830cc5c002e08001fd02a54080260858b8900002c80ba,
  0x80240b0011d8800a09d7b0500000c801a0d2af000720808159000404803608000b3020360802a08005ab0995d4801c080006b0800133037ecd003c0961c8100000c807a08003ad01b698801808011a505bb388006080a04f000c4480640804e05001284806e1eb1f800520800509114cb480140bb834002a070ee80024082fa000040801b73110d188032082c61d0006ec809a192780001ea66b6c00200801d41062f5c80300800d8d00208c801e0877d6b000068802a0d492c07600ef16c00141a1484005e05ab1000b0327a9000dc0800fef002598804852ef18002a776b5c005008003f500d9c4800a08052c3002340803c01e6480026080028d007e2c80160db810001a27cf4c0028081159d0002f4800208002c515245880a80309b80034026070002008077b9002270803c9df4c800520e28e4001413ff3c002208373eb00004880d2080003d4820648042,
  0x6d46ac000c080013314d3548014080b9f9001d9c801e08001bb169900805e01cb0c003c0266f4002c08002830c4b6483ea3ad7200070123b4004f81d70f0001a08006df08009070029cd001c25527c001408001bb403714800410d67c0012593670002c271f180072080044308005cf004815007c0ce4e400240802063003aa4801a171220001e17210c002e4e7758001e3972cc000e08021e907df30802401f79800580800cb944d9188074080022d1d291080040800b150039788014421160004c08092d7000af88008081e9770000b880426f72f4006608006230664b8801c0800e594d3df0803c0801d9f062e38813a04170400a008030590090fc802a021f900044080c65500017880480804ded008eb8803c08033cb0117e080780c4c30008208016c3036e64841aa99f68014002ea4800940802ce90272d082b808e349d000060803cc516180038,
  0x3c05c4003e08014cb1233e0801201e1e400301cc244003c1cf46c00700681840012080006b07eae0802601d17c000c3da89c00361466b00058080051b0193e08050080044f231b0080100803ea1041d608014bcbd6800060805cd70002cc80467b34e0004208067510067d4806e0a30c0012a0d2f6c004808115b1000bf480180802fab0006b480120f238800626520fc001808008f50329bc801008000530800527033fcd008023140c000c0802b1300dfac81c208012fd002378837c0801e0704c7a0815e080611b0005fc801208042d3000a00802a19e274001c08010390e649c80482a24b40042080065b006120809c0800469192b28803c024e700008080332f02362082a601f054007cc9768c0026152fb0003a05786400080686740024040744003a090b6530000308024163278001e080ce8f000414808c080676f01702c80dc,
  0x1446c400900896d3f00004480060cd6d0002808012370249608066080033b026e448018080433700140480129d8600000608015370088ec80ba0801bd7001f8080180cd2f00038080028301e3a0803c08006470c297880100bf388000c991b30003c9517c80002080044f00da14804c08dfcc00a8080024101c2cc81c40804eb5000d34817e0823e2700037880f203f4fc019e08047ed00b52880cc1b78b000ac0801997003eb88060080044f0800503004b790030080badd008088800c04a100005a080314b00828c807808001af01719c806803643c003008189290013e4802808323f90008dc802a0800c770043988026053dbc007007ce540014d8d6340010080046939d80c805c03b0cc005208011ab0038e8804a0fc0c400ca6f9870004a0d0b7c019035bf2c0270080092b21da64803c0801a7b001c44814613485803c080e948000a0800251206b8c80e4,
  0x8a973500004880c013558800b60806ceb000b148012957568002a06d9e4000608025730006088010118188003c08308030003308054739c98000c080004f080016f0964b100a8757a400048082580b000c30803e07760c008e39c8b8000866cd7800780800295aecb48800c08009f70a31808172077814006244066800961cb88401360805e31004a4084b210dabc001003ca8c00aa080096b033ce880b208002bd00a854801838a9fc004208007db019b30815e08024dd0033348114065f3c00d2038cd800180800761b26b68800c52fa80004e08c66c00342dcd8c0014096e485000014801608000530caa88806c080224b000870806808013af002780805405bd78002802d91800185576280048086dd1d0000d88044080025104954080100800ffb0275a08036064fd4000623ec98000c080121d022dd080f81b4de00582,
  0x80004f037dac801e08511a90001e0803e1929ec006408009ad16a064800202856800640806703010bf080140802f7500ac188022080095929187c806e1e38f800ba089ab8b0000ec802408347630000dc8058063ffc065a0800295687e88807808001bb0347b8806008027370007088050080ff5b000cf8806608030df06c13c801208021b5010108800ad718c4004acd4c0000040830e83000288800c0801471061da0804808163990002708038080018503fb20800602462c004c026214016809b3ac0008085d71b000094800c08042c5014b04804816ace40006080125f020f18801e062efc004608608a50002a08054080036d004cc8800208141550001ac8018080565f0004ac8040080025900c66c804408038c901183c8396080008308000df1497110006081e31d0002fc805a0b3f9005100c2ab0000a5f4a74002a0801b65000dc880260801b2501787c802a08043c7006d4880340800e0900138080120800cb5070b9c8042,
  0x6842e0006c510c2800bad7269c01180b03ac0054140fac0056082c2d50008b08088865e000012080271900528c802a18d068007e24cda4001402cc54001c08000e5081744802027fe0c003609a180004c0800d790028c880960800b7b2068a48018080189b0208a480e6b34ec003300800a6700d2a082f8080002908005150618f1000808018430166a0800a087f7e30000fc809201f4f8008a082d81d0004ac811e0800151080046900cb89003e0801867030f34801262b6b8001608003f106014480720805747011298803801bff8005808017e115c3a880b4080193306756080245178d8003016a598003208005bf00640c800609da18006063a2280100080006d0ab1f88270081a1650000a8836220a9a4005abd5fb000de080b6d7000c64806a0800aa902c5e080020801bd70026848004081d479000084802608059170008388006593a04005ec023400012,
  0x800f0d001eb08006080127d00695c8046128cb80072080029305b854801401cf7c001e7a98f0011820a0c0010e08002e7080037302040d006208007510c5120801802ad90002208023bf021fcc801808497a100009c80f2bca3f8046808ee98027c080064d004990807008000ef08003e50197d100141a2318004608002b3011f94803c16e2340054cca32c001a08005db0039f8804608042e3025044800249e9c8007e08007eb03070480100826ff900017480180843039000054802038110c0022d1a25800d212705c0030080074500d5b4809e13157800a00803229009498802c080f6050005b080a6080006704304480360800071034db880aa08005c9007c1c8004080033d02f4e480482d8fac005c0809faf0001948076259608011620101c02bc081fd270000e4826c082401f0011248090080044500c0c481200806c5b0008d4800a0802795001068800c080746b0016e0801e04632c0002,
  0x801d710747fc80024afb18001208003e5019334804e080016f0ad3088066080064d00521c809a079d28003808000a70f5e88804605fa3c000237a198004c080373f00396080840804db30307c880a28d902400b608005930343a8803a080c41f0002dc821c080aa4d003d8c82b413762c001208000ef080049d0175f1004808132e90014e0812643a7f401f81d1ebc001c1812e400080801a9304bd94802208d1380026080d6af000fdc8004087b87100011480ea7f905000600800a3100225080380800083311b40803c0865fc900002880524f7dfc00aa08008a52f56f0804e0800cb911aa6c801c0801f7b06d6bc800608005fb005f7080cc02620802a00d75c803ba080101f04d25c813202bd40002c09aaa8002e08405e9000564805008209a50006a4800c080293f000a6c8042080af130038b0802405721800040800059037380801a1fe5bc007e080025f04d8f08094080003510fb48802c,
  0x801085000e9c80040800cc700116480a40811147000434801008a3a9b00009c80cc08039bf00081c804235ba28005408004ff00f270800c178ba8001e08a3cc001e042cc000c60800aed0017c4801402512c00a22624380078081361300057882a608009fd6cedc480fa0800bf53f9408801e0a15bc005410748400141b958400c60801d7d019280832203f3fc00021a77d8002e8ca0b400780809ef50075e48036080307d00a38080860800ae50380bc8006a0b2d8001c0890131000090804208014e7002994801a0c05c8003a093ce3500000c8002999e00001e08010f32e49fc80402e2f3c004a080a693001030801208e9339000014809a09a2f5100001880440802c17000590807e10904c00240827c5b000c7c80d6023ee0006614a5dc004e08020c30e8b78804a080ae9b000344801c6edf8401700802d1f060fdc838a083ead100027881cc0800dd50571e08132,
  0x8000bf08848c800408005934811f480062985d8004a0802d070050448060080122900a6cc805a081e8dd000eb080580803a310067e080840800a7f02e068800c08005276ec340800202140c00280801253055e848012080bd61003dc8801e080136d00123c802a08696d90001088024080022d06e55080c20823f5300041c818c08079f7017c3c83000800095088f1c800a062f400020164900000c106928004c090930007204943400080800b51016bac801804339c005ea0dc7000240426780042081380100074480c8080031d01516c818a08009fd00270081204e6e4000ba08004bd8da80c80c2080064d003bf8802e0828fed000144802c08068450006ec803a5fb4a00054091cc75000018806c19c0e000260800b2d0027c4801e08000fb00f3e880ae841d9c00ba080016f2357a88214080221b0053a080380a2ecc1000010803477125800f2056c9c03de080434f049828800c06f7d00006,
  0x8002690800655006445000208142270036b0801218947c000608000c506b50080a80802543009d70810c6fb50804620801181001a9480200287b4004e08007e10b6b18801208063eb019d5c801208108170008b0800c7ad5780094081564d000ab0801e081219f000444806605e038014a464ed4024e91c7d800f4081f73f000630800e080121f05423c8060080005902aa8480180804409041a1c8004b339ac00080370b4004608002a10800427016da100128efa4c003208118130003688016082153f0000b48068083308f00083c807e0b1da0017e08005d147eeb480440801fe70139fc805a071368021008005a708b468808209bf94002408006ad006d2c803c0aac8ff00000c80125f57a0005a08201950007d4803e03fb50004e1ad82c00a00cbacc00b6d73e1800cc08002cf00afd083ac0801d89090d388092c7b07c00061dce7800d0080033d00e38880382a2eb80006,
  0x80121f015db0802c0530c8006a05f85c0068080e4cd00121c801215e39002fe0831159000264817c0246a40066082147f000370805a080406d00053c80820801e13006c488002080a529003874801601d6e800e4080008908003f10399610006584e5c00200806b930008fc801658012801dc39af90005e080083f0108cc8030080094f01926c800e08614e900012880400e2488005408012b9003090804808004a3008a008032095084500003482ce080000724c00080840800745008da8845619fb84000e08001d3080024b031811003408026d5000708805c080150b00adb0802a080b8c1000c5c801003852c002c08108230007f48024b5c37c00308a30ac0016080008908002ab01a131003202579c004605d4800108775170000e4a30b400341ab1340002080128f0042e8801e03a5c4000c0fbac400120801003010550800cb82bc800c4080050b091f5080084b03400046,
  0x8000ad067b9c805c0833eab000634840c08071fb01218c81d0080072701d32c802e0cdf380006029c94006e2370e000a69202d4000c12714c007e862d40001e4584e4002008015d70b75d480160804e35000408801202880c002c153bec0060d76194001c08001c90c8ea4802a30fcf000627221040054080007113558c822e084bffd0000c880640801c190bcac0801408029d50011a880180801c4b065968800a08054b3001bcc800808087470075c4821c0805f09000524820804500c005609fab4b000010804c9f5dd8004e08031ed0061d4807808001752c3e5c80a8087b43d00012c80080d445c000a4144f800c8060308007ec3ed74004c0803c6b000564803009bbbbd00000c80b608000350e639880229dd5bc002c087f34003ca364bc009a08005cb06c780808a08013930032dc816a0863c890000888048dcbc28003a082a42b0001bc81f2,
  0x4b4000030083b6c90000a080288669100606082e74b000354804e043e180014080005902e180801c0894dd7000018800c035430004e08066970002c480140878ec0126081e44b0003e080249a7f080028296e38022a08018d71cc6b4804e4f5e480046049c8c002c0dedf4005e0807a59007248805608018df016c34807e081ade3001090801e034e0400540800bb7002824804c0811e99000384802a0804819001c80805c09843800467e40a401a40eaffc04b80800dc7001204808a08017bf000cd0808e10f3a40006080788300613880680804465005cd8800a08015b505559c80980806f8f00b594804258949000dc080113929e9388032081ede1000974800a295680002a0a7fc400bab06598002c1592e000060e53f40028082e4b1000114804223a180009e0800b990e9404800c091687300001c801e08002dd1720108012087255f00007c81fc,
  0x800b6f004768801e024c5c006c080058103da3c80663074d80052080138b210864804e089b0ef00007880082313c80046b529fc00480801093487524818608111a3001b30815c08021b511dfa880b40803551001b9080020800e5d10ab94804001db440050043cdc00be08000f10129f0807e080016101ea8c802a6373e000ec080dc85000518822619ff44019e080e7c5001140808008009ad072ec0802808018550310b0803e082a4f1000b24801c08088ed000bf480323365f800a0080b2d300b658800204690c002a01ae4000280659d0002c080031301563880180801fff00168885260802a73008994801801ed140006080263f027ba0802c30a10800061e2abc005a0ceab8001609f5f400800800305004c048012847ce8002a0801a4d005dac80760800d8b086f28802008000c708001cf0755f90004025830000633ae3c0078080078d29a6e480260f09c80054,
  0x7b0cb0003a4cdb14000208030fd000b98800a165a8c0030a9464c000c08020b104e4748056050ae0009c14d968040e0992e401b008001510874ac800608000a307d6e0803408002c53a0758800c0801d411ab3208054080300d0010c8800e080266500569c801657a3b00024086a0eb00007880300800e95007668801e080063d007fa4803c08001b700c1a48042080017b3d67d08012080138702a8ac80bc080009d07e964801c08005111f39bc804890f1140002160958001c08000bf08000e50b33d1001e0803c5b0017348012080152b0493b0804a08072cb001ed4800a092de95000018805a093490f00000c818c0801f97092f9480a43017d4004e080062f05f0788174080014b0211d0829e8261c40002081b45100173080280800011080003db92c81002c080037705243880660217dc001e080015d00abe08016080025950b0748044080127311deec81d40800a61002ec4804c11f424003201d9080018080060d0030588048,
  0x8002e705b7d08012083efc50005dc80080800cc70100e48034080244d00074480666f5148001208016e50cb214801e080160718e68880c204c72400722bf5e000ba0a31bc02f21c4b6800180874d430000a88098039ec802ca080ab0500020c819c08000e5014c1c815808cc98500002c802e0807663003cf080480801b37092c40800277c404001c0802807000b1c80240801529007914801e0802dd3000600802a08024b5000d5c8044080151101483c80341f5f5400840357fc006001c47c0042080005907a0708012080bd4f00a464803c080079f0ebddc802608001370369e8800c080166f21dcd0803c0801a7b002368802a0802b99005ccc8096553ec8044a177a0400c6080f480142088692700006c802408008e102967c816aaaade800e409008c10000108018086d3630000408028080130d254af08078080262700af808098080b6ed009110807c0782280048d3b198004e081630700147c800e,
  0x851f4d00026c803a08053e90042a880147997200064080076d004e18c01e08064ab01ac94804a8dc6e8006008009550092d880060bfc2c003c080546b008bac80b80800ec3003ec481ce0801a1107618880980805315000ea88064080092f0d4dc08200080044f0c26c080d822d3f00256192834006e080031d07e9e8803c08001c96ccbb080486f86000036ab553c005e08024dd0ac9c88024082e9000140adca800040e6d6000361ab824001a0800199012bc0805e01afac00c06f2f04000822e7c4003a0800d1f154500801408d56800340800133080017500e071045c080094d0aabc8808677df4c00480808981000e6c84060a3fb000aa0813c5d000194802e08003fd084c608032b77a8c0004080393d000b94801a080692f0175c0801c0800dbd003af880540804fbb01362080080800427007c108072080013908003730100250060021d7c00120801709001378806408016750018c08018,
  0x801279016378805408007d30075b080c602908401d2080157d00678081f401bc0801240800035097590833808a1189000020806a080241900cc2480140802c17019bf48022080010f08002ab04fc2100360808821012e04801a08003f501d500806c08003a9012d48800a37ca34003c080004f0630fc802a0801b25000918803c0809faf00f5708042cfe964004808021e50e9ae4806608026650eacf0801a5039e40096081ec91000190805a28c3640018184e7c00b40b7cec00249ffed4001c0a49940084081a2810000b480bc1f13cc014a080011b016010855c08029c3024d3880481cb28801c40801529007de0806a08003350cf4a48018080589700054c8036102990002c0807dad0012688016080009752f3ec801806f774004802e374001e0800185080031d05ebf100200801a3f000fb080520810445004fa48038086cb9b0001f4801e5a65e0002a64a0cc001c09a77c000c080b46700171c8080,
  0x9049800200d9cb8001608ad8c001208249b30000a880443fcb9000540801a2f19f7388004080060d005ee0803c4b2bc8000609813c00140222ac002213ca7000680800209043720802e019ee400ba080050901359080b008016c300a91080cc083c431000058812c1cdbc00006101e04001c07cb84001808002d70083dc80420811731000e28800c08000a70800251099cf1000c42c3a80098080094f012bc8804006f6780006080055706a134805437b03c003c080d9b5004bcc80ce178960047805607001dc020138002e06a914004e041b80002c08002e766239880580801a23004f38803e08dfef700004c808e1c986000262b4b4c001008e160b00006c804807f92c00b403429c003603fbd0001a0804681000c1c800408001990b66948018080046309303c80aa080116300379080c0080147500c8f0802a0800503007ba48012,
  0x80337f004f4480f008630f50000548026395458003c0541c0002e3ec85c00180800115080033b03576d002a040260003808006b903d630800c0807e7d0005d8804615300c00660db7800008080329f028970804e75493c0192080016f0280108070080001f10323080382b26e00282080004f0c3d4c803a155748001e0809e1700a01480de13db5001a008006530047f08270994330000605525c00240800c071604e4805e0800107080023912edc100660ded8c001e5dd338006608001190a8d5c80060813267000660800c07168800365710bc00c6080fe1d00015080500801b6b07dab0802a2821cc00300800373197fa4801c08026f5064bcc807208a9331000060803208b7cf1000094807870b28400040407dc0018270444004e0800c2f057fa880a4089690037808018d900880084381ef1100010093698b0000308006b9c8d4004a0805fa1000ef08034,
  0x810b8b00036c8042027af80044c6a69000dc058cf800da0800c0b00826481ea08076f100267081687b264001407c754003640803fad00bc888002080bbed001784807c02fa2400aa78152800360f30dc000408006cd0159248032080254f0006108034027c78005001bd8800100eb0c80036088571b0000cc804a17e8f800060ab67c01784adb340008080bbcf00211c804c08975400fe0816f9f0015e88010058248001408063c10178c0803c04cc280114080010f0800329060fe1000c0554680064535a40000c283968001e55cb9c003608000ef03468080feb14bd4011e0801ba7010b4884ca080239500325c81844cfcec004808004c1029e44801e08005ad08005f300426100080802719021010802e0796740032080127107b310803c0802593000ae8802e08088670008f480380800d87056644800c0802a73002174808e080008b08000a30617b9005a,
  0x8000ef3c704480480800e7100f0548074080b66300034481540800fd900e8a4800c02a0e4006603283800b6080672700034c800a080680902149880080806187005248808a5c0cec0030027f1c002e08003fd11b8a8808c08003d1025ed08006080ba1700355c800c0806631000b9c80a8080062f005bcc801c08098a700075c80860849a71000068803cbd334000284f1fd00006a85574006005133c0080b5375c01480802f4b0010a4810408202370006f481b00833c0b000694815c0801ca3000cbc821c02353c02524c96e8007c08029230007e0804808003730202b08012235e6c005a08002771b8478802a08559f700003c8002949fa0002a035a7c000a0801ddb0102a8801213e0e4002602e8880016094ba3300000c802a01e6d8001408148990004a080823b105400260550d000160800dab013014804e35be78009c0800061080012542b791005608026050027148004,
  0x1f8a08000e026ac400540805945001e448010cd4b74001a1b7460003005dd0000b20834f4f0001a4802c076b04004e080a6e70043d8801008134ff000768800210b2ec005e080e279001188804a08078610069c480060206f800a8082b57d0001d880b408320930001708148083ac250001e084fa0810573001dcc8286260ca00044c3df88002e0896f59000054809e08000f1080010f010ac1006c0804ac50007a88034088980003e08409d300007c80280bbb54001a08092d7002f808040080183500c600801208006fd4a580c8030080222b002bd480320803dbb04c1088018128cf8004e08000a301d9b48060080b4e50046348022085acb9000228800c0802beb05c5b0805436cb88002408004a9052a4080866762bc002808002f5026f7c802c08b3035000074801c0a529400448652ec00c00960140016080026b189f6080300800b2900294081fe0862ba50000b482300f411402bc,
  0x803dab000f34801009f90c00080805beb00367c82ee053920002231e7ec0020080080516db3c80043aa97c0014080044f9f569c80162d3c00000c037d88000c02091000121b5ff40224080e9ef0018ec84fe08000ad34f178802203f9fc00020803b2d001f60800a0800b574612ec805a02ffe8006002ed88001e080016107146c80304303bc00360809d9f002190800816aa8000160800907117b1c80060f71b80018080124134bd08800606b6dc004a080565f0094288058080002f0a9308803e080ce470001b4803401d28c004402551400a8080048b00759480a008a582700003c80b603d2a0006608003fb05389c812a081273900054081680205b001f23ae1d4049e080056501cef0801e0f653400440db22c0048022e7c003002b3040094080030101014c80140bd3a4002206c88800123da52c0036,
  0x8001cd00c22480280811d3b00030c8030080a5350003cc800e4b7858004c143c10002a08010a51492a4810e080619d001a40805a080010d08001af1f7dcd001208bd84b0000188066080145901d394806608aa423000030800208c591700007c80280800e9500da1c801a038c48000c22ff90007613a22c005c090c1a700001c807008000e51181dc806008a80400440801675003c2c80ba080067900467083ac080174100262881d61c421c01c008066470002c480240e11ec00d41515bc005e24984000720820eb500072c800ea223c0006c11fff80028029658004a0533bc00100800101031434805c0c5e0c9000004801e04da10006c080011512cd4880540863ded0000d08082164fac00060803ec50010e0823c81fbf801cc08006d9c952b081702aedb000ee0bcf4c00e0087053b00002c804c82c68c0006080076101a0d08056080060708006f10029cd0046080dc510006188086,
  0x80b33f000c94800c084b67300004c803cd72cfc00be08010f10037b081225753a400b208002d708005fb00b29900d408cabaf000080800a0800503019b248056083935b0004c08052080058f2f4d74808408011d11cd424800808015b50027ec80ee75b65800c8026a3805e20802ba900335c802e080038fcc9d68803683a60c0036100001716566080200804c0d0003208004080011b08004c1013099000604176c00120d0578002a08001eb053ebc800202bd3000160801ec70093cc800808003292181a480300c0044005401ca54003008a616300002c806c080847700529480b805a90c002409203af00003c803e146ce0003a0800ffd00774c801e0800f5b2b6830805c08000ad08002f90ca709011e6c984c0252080b50f0067c8808007c9e8036a86dffc000808146400760f7a58020608087bb00101c807e080003b080025932120100062c0434001e08170770007a880220a047c300000c809208001df38c750801e,
  0x801b47001c20828410b2f800180803a5b010a38800405b020004835cc70004a080006d053864814a066dd8024608298f3000bcc80160718b0002a02640c001a07e29800486d0eb8004c1c5540001a0808b070008e48210080151f00109c80280800871d9023c800606d890006618fccc00368c7258005a327f540206099e68004606d6a40014080009d3ccb74804c0618540072171c7800440800cb30065e080700801c3300390081d60385e4004e407518003472a2300030080026908002dd020c1100081b5aa00004044088000c0802f7d018e40801e041f0401d408000f104b0e480921acac801543c2bb0025a0e232400d6080366d024870815803e50000340a57f8000c0faf800032080e609000814803459bac40056088edbd000028802a0827767000c748006659a680066,
  0x86fcd70000d4802408001cf009ac4800a080006b08000b3056b81005a023244000e226df000f00800c25027cb080100800d2b001590803c0808c3b00acf880120800e2705241c80ba031320008a09cbc4004408003d148f56c80646bd92400b608c21000ac032c880038080296900228880a008009593f5d18805a08018fd0281f4802c0801a171ebe54c0120804b0d015a8880481e4c7800ae044864004608003770dbde0807e0801241001074807e08017b9003408837820f08801920801a87000b04803c080652f0007bc800e08000830800425023981005808001c112fc30800208015c5005cec802476820c00b227c7e0003208008bd27ff5c803684acf000c60254a4014208000710e2140801a08099fb00023c802401c234004e0849cc100018882b008004450bc958800e063f8c004002e704007e36fe10003808003cb171ec0800408000d306e5f8801205cdfc0044afd3cc0136,
  0x8032b300327c8090080074502843480360802ff90017a0803c0800e876ac75880565b063400fc08051c1000514807005ce74004e0800647974898812687570c001426d94c000a08000a7689d0080382bd630004608e64ef00003c800e08a428007e7dd8a4001c0819061001fec814003fde401249544bc02d2080095f020cf8831e080017500c83c802808003b30093e480302ba40c010408077cf00041c800a08003fb00c240800208012971c76548016042f3000080800d550983008036431bf4001c080ada100978c800c02b89c00e008878c900001c80ba0801d7b000f1080300800ce300641080122a59cc0058024594000c086748300012c805008011d703ea1c801cc5fdfc00549356940098b542f4034208002ef02a41081781b41a002f604e8b4006c0b3e34000c024ea40046342c7800b60b3cbc00580808cab0111e48020,
  0x8a4f000060800e210542a48030081884008408007e1001cac800a08000f1185f888008a5c028004201ce2c00461e1218001a080094d00e86c801e79a6a80144bddbb00366080013700cf748082080059500e400808c0800e6b0bfa288064163fe001a41c8528001a080201b165ae4801c0810be5001a1c80d208151bd0004c881040479c000a2080577d000514808208000c5118b1880321f9b2c005808430f70000548050080019900cb6c800a0811173000b70802008001375c2f10800a0f1c5c001202d10800240905ffb000030802605f504001ed4de180042080380500145c8040cbdbdc007e1a80680060080af990035b8802c02d670032410053803940800101076560801887e910001401dcc8003c0a39cad00001080fc1d5ac8008208043f10008dc8012032970000808007db55d3e08040081960000e08038d500d8c4804c,
  0x58da40016080a91b009ae080442d4498004e0d5e8c00ea080365300dc18804e25c2a4007008e8d93000024800210000e341879880100530e8000cd9485000060810a7b000b1c803e0807a9f00f20880a80cad18004802f878008a085676500003481b4080c7bd009c0c801e08002691e561084fa40bf74000a02f988001e0812f3100054c8054063a44001201a04000aa073dd4001c1d283c0158083a1cf0000d4802819280400c608005278945b8802c08000c105db508072084773b0000ac800403642c0008080043f006f04808420b22c006608017630025008022021c9c008c0a9c9401420801da50018608270080006705d3c080d809c9f001920800f17008c048120822ef400261eade0004008001b7017fa080260788fc005a0800d0368722081120961d40012083634d00019880320387dc000c41d1ac0096,
  0x40f68005409b0d000320804c150026ec800c0353fc00060800515d47ad88012634dec0070080004904151480020800d2b13ae60803cdd4b08001c12def000260803509005cfc80420800377020ea0802e0a29cc00260a285590000088036080013d0341b4853808008dd001a4c804a16c61800128317c4000408085f900024c805661df5000360800e5911320480760899a67000018802a4b3c24008a08023a712f7b080269bd19c01180842c4028a0802a1306c16080340e524800260802a83001a2c802208b087b00001880062fcc040002084a67b000068800c080093500a880801259e15400460804bd9001650813e046e2405e4084078700049480060800c89054b80801e284444001008039af008a0c8012080007f131400801808575230001b080420331a4001401a1d400a01016040078080089f0b6ba48002af9c9000d0080685d01c7108002,
  0x61ecc00020800d1f362ec0808e096651900000c801ad54d5000040809a91003ac880068e254c000809995c00180d234c001e4156a00048068450004e0801da500b114808808098f5000324801e0dc818002408006ad003f6080260263240016091f131000018804e08021410d26b480420803b2d010c688054103b6000060800b89808b24800e90c0c800060804541004f64809c08064ab007c9480ba08000e505f500811a08052ab00290c801c0800e3b001734800e084c7b9000088802e587eec003c0800dc9003cb4800c41aaec00480800e7500843c816208000c508005e701ff99042631482c01ca0806157003848801603a9bc00323004a80034080a427000ae0803008001b105730080aa08050c0048058ba4009408000b5080044501c32d001813e15c001e6496080008388c7800160589d40014081244001896595401a40e99d4000a,
  0x8001cd0521608010052440002664432c00160318a800300800a5704bfd8807e0467f4000808007cf02f11c8016235ef0003c08197bf000798802c04fc600054080ceed0089c880a204097c016e024518050a080395b008f5c8040080064720742c808a080026b047850802429f5f800060848eb90002348006081a97b000e1080360802a8b00d98c806008002390ed3b480660845377000048800c08016d30498008060080008b0837c0803c0802f75006b5880180819033000138802c0814d370001c0800a094f1bf00000c807805772c000e039820002a080510701d314802201a0280146080429d0004b4800a0815f23000288801e080010101b714800e0435700040080009708001cd09ef1100144299e8002a08004cd00d7fc801c080079f0058bc8012165cd800202262e80096cfd15c0016043860004e09db41100000c83e002c014000a0800971256cb0847a455ed4003c,
  0x15f5c4002c092a5c000a08003d1009a20801e080079daeac8c80480bb38c0002080c7a5000610806a08002c50116c4800e3b5d2000a875a5d000ee411f3c000e080366d000e68800c068500000614f53c003c2a05bc00cc020d1c027c0800101080033d02a74d06480f1024000a4ec49800144ce560001803a810001c08022e111fe68804e0801d230bfb7480060800b3fc1ecf0800e081853b00046c80100813b79000e34800e080e61d003aa8800a0bd594000208092ad00b72080460b20d4002a08008510299408048792630000e0801bc50014a4800a080003b0d4a00804208095bd005544800e080175d0363e0800a08862430000248006080033b2d48c0803633a5e4008699a9d802bc78f030013e080011500e40c80120506d0001402015800060800e8f3277dc804601dbb0009c0800067080011904945902660b176c00600801df510a9148126,
  0x85a0070002d880526dfe84005a08013c30a63b081042b6808026204dae400e00bcc5c00240801c8b014564809608001cd1cd9f08016127dc400068559d8000e08101bd001b4c800604099000340cfdc8000808db48007c2afd8000023e584c004e08057af009ca0808e03feac008a080049d0057f0809208001c903894480f608028bd016ea0822c08115090001688048bb6ab80008080102b2b6a38803402214000080663500016044cf400422e4e80000c3d28b8002c080022305b5b081140820fa50000c882aa105e34032c5fe78c00121613c8005a0804b85016994802e080098918d15880ba02372400429ccb10003e75586c003c16e0ac00600800551421b7c80040816a1500165c800c03c93c00b4080034703d2cc80120801d21000db0803256767c00160cbe200134036b180016,
  0x8055b100079480a87be9fc000a08010c11fae98803c0f981000020812a0f00175c801c0804cfd00249c803208008db0a6b708034a5b29800509bb658004e1145ec0072080164f05a7888058080105103b9e88044a565f0000608018d9003ddc800a0805aa900603080360224dc00681d42d4007e410c98003408000950379b0800808000f100efc080101699e0010823fc70002c08000c503be1880420d255401cc2410a4039802f854020e0813d0b00093080900800161038df0800e084b9230002ec807642fd38003e081095d000434802408009f5006b74808408001eb0189d480644cdc7c0086034d18004c382110002c080dbeb003668800a35c1fc0042888d80002c4c3298001ea0dc44006c0bb0b4001608184c70000d8804a145174001e08007c9003ab8802e080022d007164837a0f9d88005e08031990394bc8032,
  0x802dc7011f908010202a7000180804e8b003ea0804808147e3000330807e080110500245481ca08074e70086c08462495bec00341e4cbc002429c274001837bb04001267ff98001808130af00010880240801faf001e00803e08019990035e4801e080d4b1000638804c08019970620d0802a0800371005d0c807208025cf00f3188038655ec8004e062bf4003c6cb7640040080007108002690980f5002608001751a132880220809b590002648006080564b003d6880121a7b94008c778694000408006070edccc801208022090325508054123138004e080a057000204800c059f04003c0380dc0042086625700016881e8448a98000a66f09c002a83b9e0006c08052c301897880180802ba30458b880264e767c001e0bd5b00052082e3c100035481d40d2dd403cc019f5c029664cf40001e0f133400185cbc1c0004080461300c99c8080,
  0x5167400d20807efb000b80806008005511e3ac0800c1969d800d8bd8488005402fd70004208207550002b4808e080062f1ec3f0801816068000180804be900153080900d977001ec26fa18013e08011ab0010d4822810f10402e2074c5800061976c40066080722f003570800208046010085b4806a02eea800360800b89873504805c080c6230002548006080052f3edb6880540800329015d408018083247d000070805204a66400440846b170000ac801e0800d0126b46880a20801d350008fc803471d384014c7129540006022768006408008e1024450813a042664001008001cf01bfe4808c080263b003854807008002950102e482360800f0702e4f8812c023240001e08004cd005a04800c0800377046d5c804804dec400ac080025708004a3011f05008608832800de5272cc01ce0801cb709436080100801391011e808048080a74d000690801e0800fa301647c8002,
  0x862f100018080592101ab00808808002f90a7550807208002e702438481dc2eeeb400ca08011a102a6c0809608000890800335022c2d00622c5370004808014cb008fc080160b9ff401040805d6d00136c804c0802e1900d884802c01af6c0028080020b06e73c803026a1ec00542b8024006e08002a10a1738807608016eb001adc802608001a502a2b0801c07fb7802cc44752004740802ccf021e18801008005b326af488002031e8c003a0800ad9342f60801243239c003618471000ce08004a3006b848004080191508e61480840818f250001d4805008014d50182d4806cacb3d400880811f4b00018c80aa0800047080008b0635a9004c43a61000240800443239e9880500808cab000d48800a081aa2f000564803e080ab730024e8810c08000bf08001c1029d61035a080258105039481441f13f4004e080bd350031388014080a5e9000e60805a0801c3d0216748046080668b0032a081085cf070001413d66801c2,
  0x80059316c27080b408054fd0042888058080044949a2c8800c0803c8902c9a08008082742d0005f0807c08002e304ad4880140803d2100977080760802e0d02049c8012080157f0299a0801808001190c10b080cc0800565008448800e099d2404804ea79c000a08014750d61888006080723b00021c802a0800cb3215358806c09a0b0000e08287e100043c80d80802ba3000c4480ae028f58003a083815f00018c8006051198001808001eb796f38803c3884a0004e0801843008124801202fca000205c22e000ac08acda7000018805c25ecb0002214964c00e6080051102d040801008003f100e8208120080006d197fa0805a0940e8500000c801e337d10003e956a4400044c0314003c08079af00177c800c02475c003e10bd60004caa2428005c08010030cb890808e02fe14049e4ac3e8001a0800371043774816208001f708cec0801208006a300db9480ca080062b007728802c,
  0x8510910000e480bc0800b15017c74806c0bf4dc01c008030fd00414c801a0807f3d0038f0801008000df04ffb08014025468003001a7c8003608002c5080038b00764d0010080059500321c801e08001e71a57a080567e904c00b204c9b00044082f3ab0000c88046081363f00029480e615617004cc36b4a8012e081a80d0010548030124e14002e08000ef01d700801221f0540006085ad450001b0804808013f328e9c08018273bd000060800abd540a7480982272cc00640842dd900032480562496a0001e080b43d000b6c807c08036610260c48008027de403060923f8f00001080280801d2300e1c0804201ffa40048080017f00ba24805608003b306200080360d6acc00ba0800b472353a08034080010f69bdd8800c0262e002360d47bc028208009e3013d30803404d8980030080015d080028102b36900360860b8d00024c801a0807e710005c880400806155000f488044483a400078,
  0x80089b02b9bc803c0800029080007f05fdfd005a08007b50a291880861d674c0030080020b33c6f480160806c8300e07080062938bc003e08004e102b018806430f3c00062080cd670048bc80280e9214014008013450e6b5480ea03a43801661e662400b6971ae000a806001003ac080059f05c4a88008080dd5f000398800a080da510014dc803208002332de5108046de00e4000e080298f02e7f88022c850d40054204ccc0024aa3a9c00682609ec0006441cf801da0813c990005fc81060801ead00b7d8800e2de9ec003402943c0018b877e401b60800577030168802608017c90011e48046080061f1a6580801e100004f21e88c804410d0cc02c808274c7000f3c810e08003e500cb7080bc0b558050000088024051670002e07a9f400260810979000a488114082bb61000080800a0802501000aa4808ca9a3cc002408008590031c480520802c1703dd28802a,
  0x8000e502418081700800d0f011660809c080069d40da98802408232c700046080720800d2d01d11c800a08025310025988006080009d29b7c4800e0800313169a00801e16618c006c085b10f0001c482806be9ec028a06cb180028224c88000c279330001a0810073000f14804e3189a000040ffa38000207245400225745f0001a080536300c1048042138b48004008bff800ae08140750007ec80d408002f534cf4c808e080095f7e175882000804ab10026f8800a080454900a22480ba08003470307508026823c84002807d55c0042455f70005024cbf00012080120d014b84810237c5f8006c540e3002f20294840002032ea8004e0800d8d001ad4814208b2a2300001880560800151041d348004145efc008a080d5970017a080120801b7f134b74802c08006a300631480760833dff0000488080080015d025cd880ac08000f108006b901bde1027c0c91c8002a,
  0x800fa3084024804205ed5800500802f83002c3880463eb76401380800d0f0085448008080d08100026c858608568f70000c080801ecec00030c40ea0002a03c584001666eca00008037cf0003408005b30258d880180800e27002ce8803208fef8100001c805408005bfa1270c81422aef8800420800cb50e7c0c80140801c9900148c8072094a68006048abe8001c0804531011820809005c40000146bd9b8007e1003940022190338000218207400cc08002d7037b4c80fa3c3378006602970c01620687d80024080059300a41081e05ef8300260030010000418a33800c0080a913002a7880320800ab500be7c800606ba0800343e44b00044080001308005571dcf69000c3d085000120545ec002a08002390800565007599006c08000e304376080360808acb00293c801c08010a302ba9480b4080e447000a5c80fc09f647500000c816e,
  0x2e43402a0084a1a90000b4801293273000b00818d1f001a5082020800347080067f007bb5005a08026cb0069d880f607f4ac002c04e0740016025d28006c0800e71048690800e0c23463000004802a0841665000400808a084fbc10003c4801c08000b508000fb097375005c08098a7004f7c800c1473bc00421707a000dc0800d21029b0880087bdc880016080353305823c8050080041b08004eb00a49d001208052bb001a9880280800239027c7880021a05f4002a865a000030410aa0018a0863f7f000024811607e3e0048a080156700884480380803fd302cd1c8016080017b073a70800619e4bc002025d5b4001e08000df0800305024609001e01a554008e062b500020080ece900239080060805f3300777480961697480082170afc00fe0819ee50004b8802408003cb024ef0803009953000280801a2d051420807408040b100b578806c2dfc200012295ff4000a8de3e80036,
  0x80812f003cb8804223a8fc00043d38540018041904001e0800d03311ca08002081272100085c800a08004813c2d7880720e22cc003655f608000c3ce2e000303d92c000026569a400700800fb5049734804208048190046f8802a0f963c000c080040701230c80264164a0007808033a30318d0800a0808df5000ec4803e0805ebb0104e0807008000590800347072cc1004408002d71cd458806a49e05401c4080050300341c811808000351a31b481bc02103c0222080004f0f1b3081b80cff80001c38656800140804c550257e0807e083972d00009480a0080162505091c802c01a4f40016081784b0001e080125775fc00020804243000f28801828cbc8009a0802c390010148014080031301ca74800c08113950005b4807801e5b4001605c2c8003e0204ac0004080127300114c80740e31140006080cd81003200801e08001f72d904c808e9a98d800ba,
  0x80a41d0048b48384071484004a09cee00094080008ba368a8802a0801b3700804c803c08069430009fc8044082aa6f000424800c01e8cc000c080031300649c801c080036d033864803e0abac0004208004ff3e821c8004084e91900006c801e020958001a041ec4005e0800125033f78814603325c008e0346e001b851307000d8080023900d9408520096f00005a9045fc0030080037104b894800255c508005287df2c0084080015d13058480180809805000e1c802039eb94006c08001e70135a4801032ac2400080801835003e148030044624000a080011900f4b080080800905005840800a086437b000024802c082b17d0001c4805a0801a23026da0804c104808002a83ba94009ebdef380084082f59300041080160800b2d06b87480620804a81016300813e01e4b40330080a7d1004fe480960842f3d000068809408005d501a190804e191964000e,
  0x3803f801420a53e4000e0808981001948801008096cb0020b88090042dc800203b6438001e3de104001603d44000b6082a98300005c803a08004a9016860803808006c5006c508006080210d01709c8028908ab400900803bd700fccc801a080316700d240803a0800151087da4804e080035900555081224d4bbc00a21668e801b00e7fe800180802f750aaff881ce561fbc048c080011923915c8022a46e20003e0800757003c8c801c0618840060080015b0df8248006d45620004408003051dadd8c00a0808b09000c84804a08031d5003e90801c08001e7a67c28800208f59b300004480280801d9f003e04800243dda000580824cb30000908014050a08001c080017b01f3b080a808003c7052680809c08004c11f3098809037eca80212080c28f0031e4820e2981b80026080065305bfac803421741c003805611c005805595c000c0800883017c648120,
  0x8033eb0006c4801c080018dc03d4480303e69940144161754024816ec440036084103500007081380800359379cc080460800cb30123e48024047e8c004e065430002a0804bd90276b480083a7edc00360806d31001a80800c023798002e08000c706a554c06e0800fad00d070800c1000067473578800a08000c501ad5480a20808159016a40802c0518f8009008026c301289880dc69c81000f6082418d00066c80cc080102b02d90c81b801fad4003008001df0800449009a4d0028080083300d3a480f005baf4006c586a1c01b2980f5001907ced50001208bad2d00003c800803949c00420800949001a7880060322940028057c9c00323475880022045c240026080042500512882b865b4d800f4080198103d410806223f5b4001e086310700019080180802c170232a08010357f0000182711d000600805a17003ed0833e080026503c0dc8066,
  0x80e20300095c80ae0803d43006370801e080763f006e0c823408007737d13f4831e08003d1080052f0057d1002808085d5005be080540801df5052518806e080686900f7b4801cb6c034005a08000c502ea10804207d28c000c3e03dc00487cd9ac009e02d848023a01f34c002820000055d6f84801e0800b3f06ef288066048ec400240800edb036d5c802c82949c004208278810000b880400801079188a7880840800665054450807e08004e108006ad0050dd00083fe1f4011a3baa1000f43602e8003608addb90000cc800e1c7fe0008e0f5cf4004e08f6cf10000188020084106f00029882cab33e64008208000e508001b10230710014023248000c08343f3000050807c8a21d8003c08009c702d06080080858d7100007080460800025080006d38763d00125e6e6000a2273ccc000c0b1624004270b8400008088b10003c0b2e98009a070cbc0006080103d07b7688056,
  0x61360400340806ccb00423c8024551c4c00383c6c7401260808f4b008380803608000ef065fec825608009ad088c98811c02abb000a802c4e001180804255006e7080240804b0d006678801a0801997027914800408067df00ae3c807a0803d1b0011f88064211650004e8ae94c02ae0800e9b1c92f8800a08005770032ac8060080dd9b0001a4800e0657c800600800cb9438e38800c080050b43a8d08016080018d080037302499d00240be5b4004a09ae58020e080061723bf2c81340803aeb004e4c8174065b940028081f27900021c807a08002510f9b6880708ae74800301ea51801a45eaa300042080044f011004800208d83800161132d4028a10de88002e0800f5b00108c8014bc0eb4001603ed780014084efb30000508016431b8c001408029ab0007cc80280813a4100048c8002082ec2b0000688064080112d0d27e081260800c41002124801e080013d012e288056,
  0x808329001974801e08003350846308032080008b02117c800a020898005a0800053080029502afcd00200a0a8c005804017c008c080a1fb002fa48010085194d0002348032a3fe38002e0800ac100e8448072080039702d1f8802c08018d10fd880839c2e0bc800e4080030500f2808040080004f08001f710080100300806a6700a860800c07e618004218f6b400300808f590001bc801e0801faf00f5588114080249b000840810e08034c901b81c834e0804bf7009768802c08006cd137bf0801e053c8400400ff024003c0856195000054801a04bea8004e20811400600800fa1037d74800c08015290097cc803404b00c0002b51158001208184150000f4801c0807c1b0023dc8072080fd0f003df8800e86998c007008837d300003c8062085c8850001e8800a1c2f84008c080a295003c3480342c390400b408006f7040a4c8008b6084c04b608004c10040f08028080289f07d6a0801808000d31269308002,
  0x8002330161ac8018082ebd100075c801e071730002c8507f800720800b1b0059848070080184900dcec803843ae54000c66dd8c004633ed60003c0800c2f2196a88044020120003408005cf03a9c8801208243d7000744803e03060800460801c99068634816808005d50b3ba481100512e4039616b1300058b9d840002a082d4e1000084818e12e3f001ae02eaf4004e08153b90034c8805c080f7e70015e0802a08001bb08003ad00f785001e0801091010570801e100c540006100001dd84328802a080294700251c80a8080503501858c804038e4f4002408a6451000024801401c184003608017f500198880660804945000854807808006b9003cec800a08001af114468801201d784006c08001370c89c4819e080023bd31f40818e9dff540228085ce5700002c8424080591700e6948012080716301b0188012c1beac005c0818e63000fa4803cae81dc004608000670753a8807e,
  0x8000b32210e8810e03498c008008130270001548036080d2c700034080183278b000220803ad500045c8024453da400020800281015680800c08016f900d858800636ee0c000609d0f0001008008050020d0802c0803121084cf880a608003f5c9ee74815c080316d04943481ced71b58026c0800e5700e92080482da750004c067d28012e080035b00b054803029837c001e080102101274080d6080029302bc5c8002080446f01583080400800463008190802c65873800300800449080058f008b8900bec4e4ec00c608259e1000630801808002330800305006961003c0a80180048022b1800324e63d40028081b27d000dbc802c1fe7dc002a081a69300066880cc080035f09dd60807605129400620800b7b023ff080e808020fb00282081e808039af001a90807608010f10312b4807807df4c04160800d21039458802808f212b000018801a0800b5702e2ac80fc080109d145c2480ba03af78008e,
  0x81fe53000f9880de124b34003408041f900cfb4802002468c00061829c8000a25ecfc00620801fbb001a80806a03df44000608008e90c01208008209bf0000c08482930002a8805a196a54007823bfcc00b802d42c001e2d301800180800dd33b0a48802c08001990df8208010080016100b58080240806695001e48802408454970000f081da0e4c0c01e60805a1301d5b0847c17d9b800720b0e4c0010080509f000dec8072080fff1000b7080020800ed503cb8480301c45c400760e6640002c09834800420822f49000d0c802a08006530111d0808208006fd02361c80080803d21000604800a0453a8002a0803fbf004974806604b588004a6e0bc400221a2fb0001218002400e433593402783c3304029208004ff09a2f08228080040900d3e0810808003595fc25080500803d85000bf0804e03610c00425c17100004,
  0x1d4c4003c08092d70054648006283f4800520b199c01529257c00084080115f032b7880a67bb0dc008c0b980d100000480100800df3006abc80e60802beb043e08803a4a979c0056085c43700026882d408015c5000ea0809c0800133a3c15883c01f5fa8000e0810ab90022848058081e29f000dd4800e0807b2b000f80804c08004a307d8988002cf073c002a0816ed90000d0804c08023950c5328808c05636000462fcf4c00140b24bc00c6080443b001be080160873c3300003c80140866bfb000104800a0800101015888801208000613aa10cc00e0b2df800341c43d0004208738e900012c802c086ec090001248172080035b7274d080801c7270006c0800bfb005e8880040800e3b108bd08024080009d08000df3c133900960fcbac00320800515005ed8813e08007f703101c8600a5ea3400047e5b8c001e080006109bec8803601de14001208010bb01b64880728dfe94000e,
  0x8048190006e0803a081e9170000cc8024082f879000624804e080011b25f668804415e3c0001e15ccdc00669c6718001e0bd78400460887cdd00003080080bfae000540800e5d1252a88060a77da80036611374000608007cf0032008058120990001408026ef0029788048080010f05d2c88180080445100117880b20810b790043d4830008000bf027aec80984b226c001e9dfb2800666a8d7c01860dd6b0014a02f9ec00300800bf50f4cac81c209d8ff900000880640800c9d007c50802a08041b7001c2c8038116cb4002808002ab555744800c08a4ae9000084800862f8040034042da4002a0891f2b000048805a0800f4d01e594808a08ca300078b10900005004d2a0010c086a18d00007880f09a0e4801f408001a3026480816c084becb0001f881020805b8700087c8006043c0800d4080074f0601d0805408004b105fd388010a6b378000e,
  0x884403000078824e019eec0022080de3d00010880620ae3ac004e08002390c69f880120c524b3000004802a15c250012608017f501ffdc837808a695d00004c803404ee6400d2080006d08003e50940090024080014bd7460080680800b99035e90809408003b90bf6e881340800049080068307a2610126080149f017b94804008002a100e6ac80061d7378001208011a71f7b5c800601e28800380801d3f0d1a68801208012fd03446c80280369540002080010703dc30807608213400020801d5d0938c08072080017b0fe83c8028936fe4002008018d1012944801605f8e0003e08075e500a8bc804636d6c80068082e9270004788084080238310b44083dc080900d0002b883e408024bb000cc081320800407439824807a087793f000178804e08001cf3b3044803001bf8c00220811fed0001388006080092f00aa1c803e,
]

theorem S0 : RSFrame.seg 52999905000000 52999905997864 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410104500410554540145510545154100515104115514455555555104155145105515145155145145155555154145545515555545555555511045155555055555545145555455155144154155155555545555455145505545554545505155555155155545545545555541155541155555545145145555115554555115545155554145155555555115155455545155555145155541155545145545105155555154555555145545145555555155555055115555155555555545555555155155555544145555145555554555545555555555555555555155155555545145555545155155555515145555555555555555555555545555545555555545555555555555555555515555555155555555555555555555555155555555545555155555155555555555555555545555555555155555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999904991808 0x0 D0 7589 = true := by decide +kernel

theorem F : RSFrame.finOK 52999905000000 52999906000000 52999905997864 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410104500410554540145510545154100515104115514455555555104155145105515145155145145155555154145545515555545555555511045155555055555545145555455155144154155155555545555455145505545554545505155555155155545545545555541155541155555545145145555115554555115545155554145155555555115155455545155555145155541155545145545105155555154555555145545145555555155555055115555155555555545555555155155555544145555145555554555545555555555555555555155155555545145555545155155555515145555555555555555555555545555545555555545555555555555555555515555555155555555555555555555555155555555545555155555155555555555555555545555555555155555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999905 * 1000000 ≤ n → n < 52999906 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999905000000 52999904991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999905 <= b) (hhi : b < 52999906) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999905 52999906 RSData.cov b hb hlo hhi
