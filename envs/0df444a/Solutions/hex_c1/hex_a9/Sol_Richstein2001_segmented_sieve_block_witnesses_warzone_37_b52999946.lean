-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999946
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:18:55.32557+00:00
-- url     : https://prove2.me/submissions/82f3a911-605c-49d8-9b8e-1c76a8a78504

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999946. Every even n in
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
  0x82657b0002bc800c053d4c00240aafbc00401c9824002a080052f031428805a080051724c12c801a0800097080011902c33100ca080291100252c803c01b4bc007e82e378005008adddd0000888016080006d0283d4807a080019913ca7880060e425c003608009071938d0818408000b508001b7157ea902e40801ca3039ee0834008005513b35e080322ba77c0048060aac0042080138b0cbb88802208002cf014fc48062080020908002f500c6e100660491b4002e0800025171a388054345ab000061a9244000c08007130055a480060801db3004aa0801401dc7800b8084d3b30000a8803008005150304f880262858e4000c18847c001e01af6800a2080101f00f32c803a08017630d2c3080020800e8f271f2480460806443016a40800c0828b530002e8800e09a3dc0022080976f000b58805c6ec9300054080c61300984880d60802f4b0573fc80206cb53c003c0804b2500bee48030080099b00208c9616,
  0xb190c0014080026b02d89c812408008712846dc81b20e93200058080010f05b6b08024080006708001151951c9002c0908f000e403ced8052c031770000e096c27900001c803408001150337d48054080305901e41480500802ce9005c14800a037fb00038080075700d8e0800408063e9005508809ed37ef4001e0873ebb00016080060802a4f0009a480180802d890020b4806c02dc1c00e4080051b1ef37480281c19c40048080023b033c84804401b94c008255c36801c4046cd0001608005d5016d34801a1db6100052087a5270000b48012080131915bda880b608001c102b714818a08005c905c4d884ca951794000401e69c001208006ad0661f8804802e728000650d3cc005c08018d900cfdc800cbc01bc00ae08009550022a080182ae510000a08043ed0075fc800201da6800dc0803ad505b620801e058c2c0074080217309bdac801630d0500062,
  0x119aa401380e31f4036c0801609161a14802a48b570000c01b8d8003a081902500189c80962b91e8001e08d8c40008080509f0004dc800a08000b508001eb101ec9009c8d480000ea0823f15000e1c8002080184901ac48803608002cf074e6c802808016b5006abc8024091104004408558c00420807e2b0002d88022080029508005c9006115000c0801a21185934804492dbe4029e0801e6d005c88802a0da82c000204066000520800d550d58c4801a08000e3014b18800477634002040800305012a9884741d6cd0003208012b9001e1480a80898f40084080002f080032908c03d004e10cd48005a21e7d4000a3f10500032435a54002ea58df0005a080444b000bc4800e08046a9012ce0800addfe74000e6514f000283e556000a8080001d5a3570808c0803f65001b58801e02b69c003c0c4dec000a080024b0485d080440800509003b4880fa,
  0x800ceb46293c80a42f1a6c000a080013908002ab01614100421385c4001a080b9a70014c8801e09f63db000014803608223a50000e080280226b0001e08049df0171cc80c80802e3f00090480240700e4001e08000970445c0830c08032f907e8d88072338644049608003f54053d8807e93069c00724f2fd8000e79d2e400160fb7f0000608007bb00821480440ddbc400182872fc0024080055702482c803408001df1002848012080044f049f38803c080043f5aab608024080028108007370058f900240801e07004290800c06a5d800060800de700108c802a081b593000528801e0806ac1007bfc804e08044590039008006035c340062050fb0002401cd08004c08097b100cdb08060097b300048080017f01b000800c9e4bb80006258f3c000e08000a70415c0805e0800209010efc80d4080009d02650c800a081a61d00061880f272abec008e0812a0100208880f602925c01b8,
  0x8010850138b4801e126e88001a08000c7026ffc806405d4bc000208005ad002d58800c084f891000080801208056f302171c803c9ba89c007849646c025614089800203f02f802080800f17004a5882c40800b51097590819a08000b526398c80526c17280008081770d0002a88064080074f164f40802c08080ab0002d8805408002e708006cd00b0c1002e05102400360805789001638803205db44002a0c2740005a08000a7080013d07222d0058080017f08002dd009f550006080bde3004230800ead858c00460800233016338805a225dec00b0349e2c043c395a8401da0d1ec800480808eaf001b18802608002f5837e3c80280829f690000e480380801ce1001214800607aec00064041d18001808008331577588050b68c48009c3e0470004c03b088011c08020e300dbe0800a0a055400120eea58003805f9f800160688bc00020a8afb70000088016,
  0x8022bd036e84802a08051110003388012022cf40034253be4002a080201b00136880800830c310003c880160804dcf00971480060800bf5070440800e32683c001e1413580030054c3800660826ebd0001fc8018802fc4006abb71180018085723f000048805c080006108005db04e0710064085a5f9000258801e08111710001a4802608033b900890080460812641000a5c80146762dc009c86fc24014408005812b66cc81d208024410456a8803208022e507069c80420800a7f011800804602432405d20802c59011cb0800a0ab93c002605a770002e080185501509c807e081085f00025880d4074b7000060289b4004008001c108001d30174cd006c080002ba7d30c802a038e38006edcb4cc001e0800a970b7260800a19a4b4009ccd7e74000e080112d1a3878800c0801b23001e208010080006108000710fb4010048081548d00015080800811fb30005508016080135701e8f48110080142117d4cc8028,
  0x6652a0001608024790476dc800e1a1088004208001395d214c80060800655007fa8801608005cb56fafc801e13266000628cfec4000ca0fd8c0010080085f017c94800e10000b5016108802a0322540268080041b01269c81c40214ac00f6080002b05ae9082640800aed0042688004084fc51000120803808002090589d082c408005d1009de880061a19340042080582b001a68800c2c1880004c191f28003203188c000a08014750cadd0801e0812175001c2c8002080483d000550801808001eb309e008018550430004c19ccc800120820b4f0001ec80300820e7900021c801e691068002a08002a501731c8084755934001a080065b0060b8802248654c00780880de300009c831205ca300086080038f0065d4800a08003a1004e308024081fdf90004388126080154303bb5c80ea08005b3077e38842803206800420991cc0042081b817000110802808006553cf4e0801a,
  0x20d180038087b38001e07b4c4000608008bd7fd000802808001cf00ad7080180800ac1486180804408114df000598801609a38bb00000c801e08005151971f0807e16ae2c002a0d2fc0007e080013701d244800c3bd0e4015e11d41003be17c5d401b025461c006e7f8de8001c08000e9080031303678101aa0805d1901a5ec800809ce48d00001c800a4b544800028deddc00603436f400c602522800640819d050018f0800c0818e71000168802a080035b0e2c2c80c8080042d03d9c4800a8e0b60001aa34974003c027964002e02c29800061d71bc0026082a7f70000808018043550002412560800100814b0f0000d88014080040708004c70073c1024c0e0f68011e03090c002a08e4b801b20823de500020c81f0080144506444c825808004c7007b0c81440802a6b0876e480260801a3f0a78308028086e800002a62974004e,
  0x337584000c110a3c00ba08a853b00006080600801915006420801a080025905e8bc805408086ef002e9c804e080bdbb0043e88010096ba01000018801e069e1c005a0802fa5002a788020080016f019348807609611406620801445007d68807808024fb0011c881661a1d8c0054080229108c8a4801208008e9071a60805077f6c0000a0802d61009b7c803e15cdf00036c0013c00360260f800a2080cbb900296c805808012fd000ef4803c08010f300303c8042262b48001e39d47c000c08002390173f480540a22ab500000c80080802627053efc8006080079f006a3080040804faf015dc880800800599003d188004523d4000860800b7b00763c809094e71c0028080b5ff004c8c83bc08098e3001ab4828e0e0e10030008006234ab550805818000110e6400801808001f7041b50802018d15000940812d73003e28802a080064100372c803608002dd1dfb6880480801c270164b8800e1ad8540022,
  0x36a4c014a08174f700041080ca080015db4c23480080a9c7c000ac03e880012080051b1073dc803808036e30071ec80f608165130001b880780fb9780040080746b0008b88018200808004a385b4c0046036d98004208019ed00c78c80de3875e800e0082142d0002d8801808065930076b880b84b8ec80006080137b16044c8060080e9170001448012080079d0feb9880260803dbb0246bc808208bcaef000078803e16a8c4026a08053230005788064080109318a560801808003b900d41080540800d8b00169880540800b8d06c060815c39910801bc08001070fdd108104080484700168880d815c1d8003408072110027308066acb7ec00186f960c001e0e83680092b25ae401c8519f64015c08002dd08005ad00d4550040aa5854001204ef480018283578002603e7bc000c70690c001e8b130800183ef308002e4ef99c0060,
  0x80016708001d305392d00a201d980052c0beb480002183f94000a8bbff0007837f320001408007b5002698800408002cf058ad0800608506ab0000b4800c0800a57002064809c5f7984000e080ef4d001028801c08013190198c08018063cf00044081ec800104b8538002a0822f490006548026754eb800a2080c0b5003fd48028080f75100029481e809749c028008028130337a4800208006d907436080180420d000223b286c000208031030034a8804662253c016808013bb01b95480c80837f070002e481422818f80042080568d00285c8092d6417000040800e71158e088020ac4ba8001c07cef000c808003cb88f940801808029f3001f10803407d358001e08149b100186c808002507c011808372d1000054806e08007cd0027a0840208008bd00976c80100800fa1293454803608006f70779d0800e0ba83d1000004801ca60dc400504afa4c003c,
  0x800aa9039ce0801e02cc9c0028080328d006804808a0802ddf000c00801435a7d800060fa4b4000a08001a308002d7034ab900182f2008001a0802717094c54801e5ebea8002e080eb3100015c800e080014b0f9860805e81f2940048019f7400e608038e10368d881f808083ed0070e8803c0800821017ae080700a5b4000500800a213f0020803008011810045408010035e200122d021b4003c4afcb400cc08012fd0463cc811e028e900068080e7cd00094083180800ac122489080a20804c9900106c815ca690b4003402015400bc080017b080029300c9f5003608215050000e88004080266504dc40805a2640fc00060800c5f134580804a080eedf000e0c809a0803e65000a6880209095080040080be27000c78803c0c2b80000c0808db50019c8806617682c0006019e30002a19a604006286b378014208004c1003084802a0800137032520800608000891589048068,
  0x80094d02688c805a08013270af980801a5e499c000a08028610a3f08801e08026ef00ad04801a71978800a80810223002b18802e0801877015d5c80e00f775c0160080166d17990480bc72d3e4003603def8001e05d8140060212344001604b8700002080630d00068c804c0800239010e84802c03e024001c0801afb0056f4802a0800089103230807e3091a40018d401e4033c080173300dd04832c081d95100046480060800d13005d28801808007cf037a1880062f18fc0042080ccd1004ac880a608021490032dc80480800c1125b74480427609c8002c0cf91000661b421c001808008dd03fe54802e0801d3501d328801a14e9ac001c05f1fc00cc08009850083dc810e023a48009e08002e7016c2480dc08001d304d6ac813e4d02c800b6080128f01b454805e08270bb00018080441fc88800160d41e401da02881803b019bb98000c,
  0x5279c400b42e814400060800233009630801e0f018c00300806a9100147c802409ab9c016e03bf70009e080022d02a7cc80880800ec30ddea4812c78848400500801af3003bbc800c080544901a48c8030083363b00064c801633b1480054113760002caed658008e07f6d4005c0800905017234800c0854fc001c08007eb005a2480e6080150b000ae883460801c4f02b2b4811c080058100bddc804c080201b00b52c800e05132000220f2c7c002c080f60500020c803008001c913612c807008000df080044301911d00505fc90c0082080031335df6080125e57a4000e0800bf5004de0803a08012290620f48044080038b333bb4810c08008e1032d24810a080501d000a1881e61174fc00300f8b940010080903100033c80120805bc9012dc8805605f2dc006a7aa61800a8279e28005ca8dac002560b89bc02d8bdc2d4003a9f5fd0001e,
  0x5776a40174080002508001072abd55008008915ad00007480046adb2c00620b60300040080033d08004c700501100fe255884003608051cb03372880280803847001668804e08006cd005514805c1267fc000c08001af25b88c8024080358d02272c80580b1c3c00380fe0d4001ea39d6800940801db70042008006080082900509481ee09818806701216c8003c04254000080232f0000603411400420801b7f00d5208102080c03100301c802253ef38000208033f100469c803a0800b15017760802a16043400300800241080083f008c4d000c14352c0032042610001c0815c8b002da880140800cb9056650801c08001d306f888803e08b364003c086a5c0010023c4c00600800f594b299480740806317013394800a4bf16800ea219b4c004a0801085005f60802a08076b50002bc810808035dd001f8482f40315c401f60bc748001e2d50c40024,
  0x741e40003208010930119cc804e080a9bb005240812c01ff880066080492b001bbc803c0812c490003d482b00801e2b075cb48042083ce690000c0800e53257c000c080c27700035c80220801b47056bc880360805aa9013374806603d77000d208018fd01971c800c080edf5000cfc804408002410a300c8036080240500692080120800397158cbc801c02252400440c5e4c05f2044e08015e0801e070008d480300800989001984800cc6523c001c08003710593ac80381210b4001c1ba5fc008a08043c7000870805a0c8f64003e080275f0005c080161863cc009212101000160801efd008de4803208017270d2c20805208006b901425c80625f6f38001e25fdcc00122850280004047610007808005c9c19aa0805408023350383b8859a0806d61000dbc803c0867f370001448008080acf70010cc8072080010701a5a880181cce58003408005db0297c0801e08d9b40030,
  0x82c7550003488002080bfdd00027480160807fb50118988024540510005008007db010450806c4a1c9800ae08384a700031480160c609000c808019ab0f60a080125ec9540174022744010830c1340538080c88d000abc8042055050005c0dd198002408000e33564d0800a01b144007225ecd8009e100002b556694801e061b20003a457cec0086050560004c74428800240800977134c4080140800c8300146880060812a2d00062c80040d27ec00120805afb001920807e087720700009c80862076f8005208010f30138fc807208002b31d5f5082a266d2dc004208124ab00038880462d77340108080015d09236480f20ac7f8040e05e07c006408001fd00a77c800806223c001210e8b000340802beb000bb880120850740024569c4c0006080006702607080620286dc00f00eb51c00100609fc0006,
  0x3ba880014808044230007b0801a06eb4c028e08003b30379a0819008002bd0cc180801a08ad825000044806010e17c003410305c002a0810283000210806e080b5bb0005548006159cf80076086afc007808009a9238d1c800e19f310003a08008cb0176c48036076170001403fa58004008657590001c8802c08005f30167f08052080127d0053c480060c3d20000c1ae608005a24ffe401ce14e9c8009008012290110b8800204423c01f802be5c01da081bee70004f0802e08011fb00c294803c0e4dec000e392840000608060530299d4801208005030137f080ee67398c044404b72c008491f11c00900801ee306b8d4802c3d2334001c03dbe4004e080465d013de8808c0800fd30046c080520811e3d001af48002036aa8004c08024cd01a700802c04d9d8009608066b900034c80460cbb5000da17fcb4000a,
  0x2cbe8002e4be1fc00388effb4000608013c317bf6080040816f1b0029288042080102b052d64804e0800b110c3af8800206c28c006c6071bc004c0df074049a0800dcd02ad1080067fe13c00249ca46c0006080177b0ae3d0801e080197902420c800a08051110005a080149a643800160802e0100348c8032080224b000ec880fa08000f108002330101c50050080fe05000344803008044db0017d480220800e57024cf0802c01c47800220810061002b1480500f188c005808000e9080016f02dce500da080019900f8b080d801bb6000fa04afdc007408098290005b480347f1b5c0062089bd7700002880120d22a400040aa778700000c801208088f3000348802608015f7000e2c8096025bb0000409b9b3b00001880e406c4800026084d8fd00007c80720800e1d00a6308028040e0000380800d2d0024b0802e0808cad000c2480c6093f6f3000018803208018a70609d4814a0a4a700198,
  0x956d9c02ea0cf40000120803d43003274805a087669d0000e880e41072a000280800083205ad0803e08000fb15526c801608005155c4d68805a17e5cc0090090296100005481220813b8900143081ea0897edd000024813a080101f0490d8803a0806fa300099c800c18726c00020874d730001288018080004f08001df34d589000a0a0072500000c80c02158a4005a402900005a08009ef03d7ac826006dd140208080274d02ee9c802012316c005e08001af00c4808060076d4000180bf1f0003206e374000608001bb0096a0805407efc80004080d2a70006f0805408007d32bb19880020769f400300800aa90e4fec8028080350900651c83a40744d4011e08024a1003cf0803637a04c001824a074001408010f303476c8042068e2800d808db24100002880f408010bb001ad0836c0801c2d0015188036080030108003c70079ed001a08002f5a49f488012081094009a5b86600014,
  0x8027a70833748018d992a4009608bce31000080802808085cd000750801ec3348c0042464f100008080138710ace080960805fa100478c8066080240b0024b881d808000a7080013d01fcc901a00811213005408834c0801ead0b21a080244cc218001a07f4ec004608068ed0002e8802408015371473f0801808007373920a08032039c9400040802ccb0152f4806e0803c850027688072282d840006028df800240b272000464a3ab40014094f95d00002c803c4914f4000a080052700a860804e08002f5080037301a1b5040e08003370045d880022975cc005a1799f0001c080018533af6880a41ebb7000a008001cd023670804e675dbc00620800293006770812608020470a46548298799854002008036b90035d48016080264b00f97880020c3af400040848f4006e0800d8b22fac0803c0b34c800164757ac0054080134901d4cc802c0800cb5218c3c802a020e18003a,
  0x8007eb2a0b20802a06425c006a5ad4880048021048002a502fd4002608010c100a258800a0f96b40012103170000e261d7c002e3ee3c80248080207d0016b880241a90c0004208261eb00013480360800241124ed080100802581025fb0801208302110006b480241c54d4003c044484008608001af02ccc0801e0801c8d069ca4801608107a10045a880a822baf806c0080bd4f0019c880680802ecd0162b8801e0801319276fac806009950c000a1a7e58001e0637a400360804031000a80800e041044005208039bb0021c0800e0800277006f4c8006080c3950001b8801814dda8001e08042230041fc804611b920001e01e84c003696f948000e04a2c4006608589bd0001f08036080049300b6148042080308502b0a080ee0800ae7183c84801202ca60002c149e18008a1850b4001c0805c050005dc80020348f8004e,
  0x816a1b0000b88030ca104800040cf87000060800b57222dec804e080443f00166880840806c550016808036375354003c0724a4000e35b78000100803e09000a208026082f6230001ac80664f0988003a078f6c003262021000a808000c50b82e080400b9ee000bc0804c1500d5088016296bec004e2df2a004887de930041808000891568a0803008000df080016f01224100960220d4000c0800871097be4800808002f903b5fc800c082e01b00017c8012748b70003c49631800060484e400120800de701dbb8800c080899b00143080941368a8001a080023b08002a5010a85002e0c03d8000608005512a240c804e0a0890000e0800e751256448046029f5800605a745800aa0f4f040042870fb0005e025c2c0032135b90007c080009504e43880c86741b8002a0410d400dc16961401820800d0f03b99883fc,
  0x800fa71bbaa081860801fff000eb4802208003b31037108024080458f0010f88006081e4c10015cc805408358c00185d7584004a370750000608005db55a0ec80fa23961001fe0488c403600add0c00600807385000ccc8002080f88100019080d20f70e40054122d8c007c78020400c80802d8908defc80400800e3500d1648038554fbc0072087deff000038802808000430427088008080145901bc888028196158003e0c4052b000004801c1554b4005c08748400060800061029a80803c289eb8000c06bb70003699c8a4001c19b5940020080214100c80c8036080378d00d6a0806008001754bb1a0806a08046330017ac8008038174004608234f50008d0803e0800eb10136b48078080834d00053c817a0800251015e3085e0056250002608108b30002bc80d27ea72001480800ddb04fad0805001c19000162a1d0400a208003550258c08014,
  0x800d55006ba080360838f6b000174803008005fb73521c803e08089ef0010a8806a0d8ce40048082c78f0008ac859413baa4000e08004690035b0801c08000f1080017b0217c900180f06780008082fc6b000178802408249e90000d0804c0804e8b002ef880bc01f46000280c7410000205beac00b20800b9300e958800805a66800b4af82500018080976f000c4080061cf0fc003008516b500004c802e08000fb134058802c40c520004208655ff00013480fa08040a30068e88144185520019a0819df900050c800c3ce63c008208007f7002c108020461290001601a24400aa75313000a0080010f01533080120800ffb09d08c806c2af6fc000208014bd002ed0803405a0d8008c080042d1d6dd0811808000c1080016102a5a1038a4de7ac000808001070b8a8c80100804c670009fc80900f79d4004a080187f152578809c38a8900048084243100046080c008003df0bc6e080c0,
  0x3c612000060800665044bd48030081a4a70000e4810a22dae000400801f3903b460802a08081b30006fc80149372ac0004046584000c089fabb00003c806e08011054bee4883ac084e4910000f0818808007d3065b4080280810f69001d70800801c8e0001c01d868001e0804919007944802a0b80380068add53800ae0c0c6400040803c5300063c829608043cf002518808834d898005a080139f0434f4813e0412380020d46c78001c0853f09000180808446a5c8008c15e960001c07c758001e03243c0036317280008c08000c5144b68804808000f1080016f1048b900220801e2f019bfc823a08021f1008be08002080c6dd0013c48054646c6c0024080c29f0005148040080be790018cc80240801b3114cbd48014081705300053c80120800eb9001cb882620204b401280dcd8c00a0080035994f29c8014080f367000f1c803006b35c001e082c5730001008010,
  0x802a65000a8480d2051c6800160802dc5004044801a0f03980016080062b6c9d2c80060802b330118b080c008005110031b080080800b5d005a208036200654001c080685700407480c82e5acc000c080094900a5ec80341c3134006201af08010c08392d10000f081702b06d0007e4833040060080023b55738c808211607002a23ab49402c404b41c0070086e4d1000054801856397c002ca295ec005808026c304b12c80120803df300bb3880fc0801d35051f90800c796038004403ecb0003608002230464b480040800fd911706c800c08028bd001824803c082fb8100021c80541d6dcc001a03b0b0003a2b4ff4002001ac5c003c080a8e50006048036b171a802220805215000d3480f008058f10003d4800409bcb7100000c800608000470835e080540800d21002b6880060800233021624804408d7e1300001c800a0801bd70caf50802008065710025308058,
  0x84171100032c8012080218505f2d08016080285b03f1148074080694900163c8052080006108001f30c8c5900200818eab0001a880300800593002eb8800416a7f00018084f5b30000608048080b6d7000ff0800e164d5c0022081bc43000090807a080031d01ecbc803037d2fc00c00800823006fa4827601a450032a0922fc000a08e19c50000788002080098501bee4802a085932d00011080ae08a7fe10000d480100800dbd1662fc804a08001f70484a0802a02e3c400a00806caf000924829c753b8c007c0800f070894fc804e08018130096008014445c280018b5f1d800120c49aa7000004807e08a1029000058800a601cd4006608066c5005b6880183690a800240801693018330802a31533c00560800599005030801002a63000ce08006fd207d6c812408000951ac94c803e08000350a5c70807c0cae48021c08007eb00b58080c008001610fa50081222ef874000c08900ad00001c800a0801f670081908032,
  0x5ecac00160813b6b0003a8801888723800980604280082c8a3fc005c28ba0c006c3bbfdc002208013670566a0803c092fd750000188012039f54000c08000c7a20f54802c0801d3900082c801608005513b8968800c08011f500783080240801147000e28825a081bd2b0001f481baab846000a80805ed900483082de08053150036bc80407a0d0c004a080746b000200804c89aee8000e08040f900257c80640802653000954803c0803e1d00428480968bbf600084644c88006e02ff5c001805ba2400060801ad7005fc0806c0820d11000ab8803c08176f30004f0804c0800985015408802aa4883c000208032f9011d8080780858393000130801607311c001403a52c0006080040901da10846c08089d1001d588378080319f002b98806e080a7d700698c801c081d63300039c80200804a8701ebcc800a08000ef44e8008068026770003c08053b900bcd880100801517298b788002,
  0xce88c0026080241900a360824618ebdc028008001af080025707b99d006c08946bb000024800208017ff01ee68800408006a30036f0807a080027700952480300844489000194805a0801c33001648802a0800f4700b75c8070081fd5f00050480140392a4001e57f19000100800047082d10c00e398c5c000c0800b5d001a8480d829d77c003a051ac8001e084514f000054800e01ebc002260806fbb008a5480ce0800161012f6880181dadb8005a08012b9004fdc801c04914c0018035c1c00560800107012520805813f770000c06a608005c0804219001ba0804e21299c00b40801537297ee480340800f5b0048b48012080116300195080780800209032820805a08005b3521fac806c0802f81025b3c800e0643180154b97570041c0b70aed000008830c022040002801ffb0002c0852975000038805408007c3001f1080281f11600008081d5390018b0801208044bd03e2648054,
  0xaf5298003a166c14000e0bfe18019803bbb8001c080007f18a920803e08676750000bc801c0812811001c5c803c080204707632c80320803eef0516d080ea08061c7000bec80100826a402167c1610008c08039bb001238804c0801c13002d00807a080026502a76c802a080159b000e08811208000e50683dc80c06c98dc00c6080010108002c501282900b60803c5b00134c83dc0800971091734808408001990abcfc80441f30ac001811bec4001220b48000161ff8fc004e0eb75800022efc4c00280800c9d0052ec801a875ef0001808008f50c3400801cb24f58005c0800a1f0204b0801c19edf8004a0800d6902c2b480420800565103c4080c60c275c02680a8dbe500000c81e63c36d80066080035906a4948008886c4c002a06fc580012080042700f244800c0497540028083674b0006fc8050251cd400120a0a78009a08003ad01536c803c,
  0x8001eb2ba1248002080215f07e110807ed338ac002208005db06be50820008055fd002f50804c38a4c800a808000b308001df0747d900860dec5c01140800a61213db4808e0837ee5000078810428a230034c080079d0187c8801205ca0c00480800755007f8c8006080d9b500052880020800a8b031bec802803fc54002a0801d75000f3080300837d9500021080440805d6d007c8880160a55f4007e0b4de0002038fea0001208004ff01549480d8b6db3c001865fc5400160800a7500d89081a4080356f00106880c208009350033d4816c115794004808010bb055014806608012fd00d65080e6ceb8ac00dc080275f00242480da0800b9b2616c88030080181312093880fa053fdc00c20d91e0011a04214c01020805071002a988064080134f0e1c60803e08005a702c7bc804c08000e50174e4806c0807027007b6c80962ed0e800180411d800d817fa7800249df9200044,
  0x8011a72529c0802a04668c003c0a4c1c004e61a5f8000c3bf640000808005290063108054080392f0021f8802208017b905e914801a08004bd00f49080060857ef50001548124080034706c27c803204cb9800305800e8003408000e3080017b0392d1004808000a7080074f01ad0100120ab95e300000c80141dc344004805eabc005e2cc268001eced2c4001a0808ac10015888196080024b1608b4823408020b9116a3c80e408000a31503b483a4082faf700022480060bebb8002802afa8004408006ad0ac13080d808004d5003c408006080079f08139480b4080274d00c184805e0327f00026060e5c003c102e8400128f73e8000a08003372799e4804a23cc0000220c1e84006e08001eb08003b90358a1000a1bb34c002a0215e8001e08004630042cc808a087498900010880aa0b8edc0126080b6a500014880c4080006d09cc00802011a4400028080025f011a30801e,
  0xb99dd800140227000024927e680006100234001c0800b5700489c801e0804e9b00193881dc083540500008080e4080011b08004e100f9b9002e083b3c50000fc80d86e2be4006c01bda4005c08021490050bc80040800e6b135bac800613207800080800dd5001df88010025ea8000ea609e4002a08f008009c08010032fdeb0839c0bf468003001a5d8004c0805261009900806052ca40005a082223700023480f60800a490113a0813408007eb0099588106080018d01c7dc807808016f913c82480c008005090143dc80260246d0001c7444980002104bf4003a0800c9d008dc0802c094948000c048fb000a89de200001e40312c006408404e700048c807815102c00e621d1c00024d47278001608475ab00012c84400808245004d0c838a0807dd50166a8802e0809a7500666c805c08d568500005c802e0803ca7000f1880682e9c48001c,
  0xb93ffc0018083af69000434806a0e3c8800140802063000e60803001d480000c080a1ed00a61880a80800607457f7880046117900092080366d022a54832a080c4b700177880180874afb0000f884f6080071306a9d4805008003733fa0648024191bac000608078fb003b78804603fb0400620800623475048801c080037108003b901fe010002080364d00086c808808006cd00359480380725cc00a00800071080045d057e1d0024080139d0331bc8048080017b16769480300de60c004437450c002a083281f000208800c0802d9d002450801e08000bf46a84c802e080134500667880ea03a20c003c0d09740210080049d1132bc80c00802d4d000894818608009a91e6a8080120801b25000834814c594dc4001e0800e3b022dc880480343d800c602b22c00dc0816ef1000414811008160f700013c8028080a35100296480ce08001a50098f880823ff44400de3bb2180014215240003c081ac690009288010,
  0x810fb500095480500806a8d0045f4800a080a5dd00891080480809b950031e080060845305000294803c08035bd05feec802c0afe5c003a0800083d346d0800674fcc4006002c814014a0860c8b0002108024180001754d5a8804a08007bb0441dc80047246a4003ed167d0001c1aa768004208005090f7a4c801e08006d9007d8880300800925048048804808008bf0272e882a608077710059ac80620801ecb01fa1881d80800d8b003fa8816408000c73aa86080180a9670001c08011a500232880902a95880018080025f26d228804a085fe39000164803c0800e1d5eaa2c803401b4d400061d3d78006e080074b0036c481c04551e4013a0af7fd100000880520800067049a4c808c223e14016c08000ad080010d01fced003e7ce77800040ba2400074172d980136074b4400c61dbc2000a2742c8c00080804df90134bc801608002d72d5fa08048053370001e577a7c0044,
  0x45650001c080268f00b9e8803e0801813012c8c8004cf9984006c0a42ec0002081cc49000088832a08025810b081c849223a760002408002e7116a9880340210f0001e0800aa90047c4800819c8dc003c041744004608000b50d61a08012c8124c0018023e8c001a082a3850006888082a8221400360a05480080080630d0003e880040800eef1bb8208042cc2f0400320801fe10e78388094093f90007808212ab0004e080ae08006110074ac80920476e0004c0805e27006ac880508ab528004008a7de9000018800608008e901b894804a0758a8002a08005e7028fdc800a0800ddb00d020803e080026502189c80300809d1500017c812613857801620c80a40192c64b70046808007ed029c0081da0f6df4003c2463ac00160802fed000dc8803602efec0024080010f08003e501a13d001a0800bc3036ec080280800fe9023190804e23ce5c0018,
  0x5d32d001c8023940002001bf800036080060d3f0134805409034e900001c809a08007450039188020080452b025138801c0a0ec00014084f68003408ca769000030802456ea2800020800df3003484803408027b300578480143f2d7c000602aa58001e080008908003050c8cbd01020261c8005202897402a2080028711c96080300801241000ec0807e08001c91ec13c802a080011b4cecd08022457254000e1b3ef0005408080950008c8801604104c009e300400007e0a81dc00420813f8700088080247976d800a00801f910df36884800800b8d0198d880c0d24bd8005408017e9001290806608000e302466c802c081e90d00010c801eb5ff300046080089f3bb1ac801a29ce300096080e7d7000a3c801208008bf03f82081000959a000680843b0d0000d08036337774002e01ab38006e0813b6100038c8004080094f0bc6ac804408d284100008c8096,
  0xae26401680800853148efc800232f9f8006408001190d9c20807403f098003608008ef001db48022065f28003e4df56c0078081d839000154802237eca8004401b6d0002a03bb9c000408001f300e42484e8080029300bce480280e2254003002294400320820d0002a24514c0028029ed40056081167d000280800408014d523ad3880500803b39004d18807601efe400da080045d29dc688070224ce800320802f4b0016fc800608003590267f8801607b534002002a77c001e0800407004dc080300801feb0080208030080305500bc8080040800b650b068880603c871800020800053216664801c392b5c000608334630002108042080260b000ce480aa025828002a12365c01a2080001f230a0084aa08092d50007a48006b621a00002cf616c002a0801997094538806c08361930000d0805a080db910062bc80520c63a800e4,
  0x947f5500001c818408009d901910482be46bc180078153d68006e0800133080016f1b72d5001c0801e070088a4800ed51528007e08006f70129bc808e7ff7400084080163927e448802c08034810023e080061dafa4003c082196500025c802e08009350e8f80802608008f90022dc80a0080285d00ceac801a0804c55000c408004080011b00dde880aa243f5c0024080d8230001dc8006081886b0019f08076080021d6909cc803c0a9ee4017c080d67b000b3c81ba080121d00a140804403c428000601a974009c080201b0023b480188de82400046f42cc002a0c8208005c0687d00148080161b322260827008018d900c84081b206d9b40004087c96f0000cc80260b5fb8001c0847557000090800e087b24500002c804c0808a3500db3c800e08111eb001100800c029b1800606c0bd8005a0cd21c0016027018009c0803517020430800e08027ef004bf480dc0800cbb00734481e0,
  0x7a610006008003a105c730805408011d10b833885cc1c81f000e4285988000a08007bb010b6c80e6080092b0045888082080037302f724806824055c0004080643900438c80060484800014080074bccc1b88136289b9c002608018ad076ae0801c080b82100043880120800509019efc8014080062f54e25480288a945c005008032f9002d748082cbf89800ae97da6c001a0800aab019408804808019fd073c58801e08007f7012fac806408c669d00003c8246072648009623660403860801f9d0025c0828e080a91b000194805205b68000024adf64001e4823c0009608a85bf000034802e08001cf019cc880500e95b8002e08001192fef8c80260803be10007108012080fb4d000604803a08000c501def88048080078b6d3878801e01c76400900979d1700000c80060800d850032a0803206a87400161cc4d000080ff14000460854c6700003c8228083b7d90004a481f4,
  0x2a9640001008000fb0299a0810e08411910003fc80ea0800b570831f081941049f800ac16bcf005541ce4d8004e0800bfb04fc8480460808957002220801a080425500a114800c0801bd70009ec805a518f60000a8bb384004e1810b0000e08003970ce7dc8016080020b0112f880ea081214300036c80900bace4010e54c3780024035c70004808000177c1280802010ffc000100803db5002a6080240800a1f096e58801a0800d87029324805806fcb4000202bd90009427aba800b40803a79000c6081c8539430022a0806553009b54827a48a45803200a094800489af328004e080539f000b448010143d0c001a419d98000608017b30c452c806602e970000a0830dff0001d480121000011080016f16a8c9000814de9800340800751015540801408012291a7688800a08001bb09db84806e2bfc280012337bd40034108dbc00c6,
  0x825763000060802a0803e770457a480f217bd98002a25811c003608005ad1c053882940b1c8000be080018d4435d48050022ce400220800cf714ef2080560805e73003ae483a6771df80140080028100a2b880fc0d6630001008002ef13a9708050080002f18d3f080460546b400505b142c0040080045502b404800e080125f0cb57880100929c89000018803c08000b50a761080300811fab000210803e080010f014f5c8060080030100aa8c800c20f974003a080018d039468800c0807d090003f0809e083652f000154802220e23001280800c416de98081ba089afc007e0759f004a608000b508000bf3697ad00c4080467f020334804a080229f0012b880108417b8003608000438fa33c80243512dc0032389170007e2ad03c000423642400240801ae3000f3c801408c974000a0801fe70c35288078080141b01d718805c080106903c440800c1d88f8008a030acc002a,
  0x80300d0646f480160800241038ac0804e08007eb00279c800208032a7029060801c0801c3d05bd88805c0800f4d00a79080820838edf00015c8026080074b01d420800c0404080012054f4c00de08006852edc08814282334400c2081662b002a20802a08006fd06679c801e080020b07fd50806c4077b800ae029ffc02ee0263c0004808011d12e2b3080040806899000cd8803c023d300066a1133c00cc080a4c300abb4800e6914b0032a0805dad002d44804008005ad01a1fc804234072800680ee2580016acc0bc001808032ad0040bc812e080b579000b9080166e511c010477f30c001c08002770800581006edd002a022f50000c081ad77000a9880120877ec0038080042d09b554800408007b5665b8c802608031a90073f0805a084d7f70001f48336049a90008e08329230002dc800e58b4b8001618e124002c0801c1900104c80b2113f70006c08072d7001c98806c,
  0xcfc34800ae0888f7b00002480b0080283d00ad9c800451d50c00200800c11308824800a162420005009a4c000401cddc00026054064002a022a2000c614f5c401a2080160f2368b0814c6981c800280810bd7000138802632fe24005458b53c004001df64002008000df08003fd01705d00c6c4aaf8036c0800cb30019d0821002c3b0001208018b302c2048028080015101f82480d221fb8800ae0801c55000b94801e387f0000a80802da1002790801a08002a1006fd480220806d4f00ed78807a038894029802e74c000608018ad00166880427035b4000e08013d512d8f8800604829c00a20817e43001688801c080004999f6608012080035bb16aa4800ca8348c00020800c0b14c660804c08003130a3b4880ce0820d6b0001ac811204b828027601b0cc00de0835d710005a0802a0caa7c0080080224f006cd480b408021b50c2bb4803c,
  0x81123f00433c801608075fb005c10808c08007555bb3588072080006b0e10f48004080268f000aec80420808c3b01183880740801b3700cac08064080097104d6888146b27b540030084768d00023c8054128efc04b006aec400100807ead007bb480563d23f80024080013902a2b080222ada9400960800047080006107dd01000808002ab047690804208021e90008cc801eb6057000160841ce7000474802a08037f1000f90806608008ef01989c81049e2dbc00d604fd10004a3307540172109ff8002a173f94000602e7e800120634a4001a081d41f000d008022080058f01509c802a0831589000258805a5a3b4c003208004eb011d508070b2c770009608697a500006c80440800f7f04685c80ca0800ef91da0788092507f14006a0800bdd02e5f0807808006410d65c080140800eb70783f880106ca45801d4080035556097082280800a85274200802a6d4004007426ffa400a6,
  0x93d80003c01f908003e08416750000448154084acbf00026481b8080092b00472482b008025bd0015fc81868b28b80056080292300481480480854bc00280802543002f9480260993fcd000010805e0802afb00a8cc802006595400a087e52c003c02946c006803637c001e03ef90000c0807759007d78803c6ea32000340803929002dd8806e25c814004e08004b1182e00800a0816a59002c4c800e05ab30000a0801727000e94803c4ccd94018e9d6d98021a0448a400fe0822a2f00026883d008001f301afb880a208011c522b2dc800c0801da500105c804a08002bd137d58802408002a108003b300ac61002e080078d003e1c804461e26c001e080189d0b030080a001e9c000561706cc00460818ce300064880140802e2504aea0807c080283f0877c8800c08071590013b080445df4d80024080017b029980802e0ec96401e00735b4015c2264dc0068,
  0x938a9c00c608013d9021c48800608017f50cd344801408054eb000ea4807807dd8c0042080098501d26080060800a21034f94800a0800b990731408062106cac0118080534b0005ac82ea0802d3b0b3198800a7b6f540026aafcd8004808004a3077c0880127d4c94000c25c6f40010080096b0051548026080ac390006208010080e7f100174080080800bf51ca0f0801008361450002108002080058113dd64805e08001b7083cd0804a096478500001c855e024a00000c089846b000038805e08002bdd47ad4800608f001700006080180800277006390802408297e50003188032bef8c4015a0801c4f01167080300cdef0000c053e08000e50545c0058080d631000144806c08000352a29ac800e0802c8100050880103ff5e8008c12b7e00028080079f10473081160800c5b001a74801608005f30027d8800e0814a6d0002a480060eafb000401bb130004208024f50071ac80500267140016,
  0xc84ecc001008013c300575480360803541000e58801432977000120800c070013c4806602b940003a0802a0103fda4803c08000c560a11c80020cfaf0007e0c68acd000004802401bc5c007c080102101806c801e3bf928003e0800641033dc4805408018d9003b4480640a2142300000c804e4b51f0009608002e703a8e4800804969c00181840e40042080007108000e90353e142aa0dd93401020800a6f0042188174080085300a1a0804e0349a4013a162610009008015910e87f082680802273001aa080bc7b48b800240802fdb0392e080060801d890009d4800a5cdfc00038080d86700271080940800a1301ffc8800608006f700f02480321c3c1800240d3810000a08000c1080026913284d00724de488000e10b0ec001e6b76e0002a08086a50002bc8034080033d08934c8042080286702fa608024080557900f768809c081a9ab001860845009fcc0007e0850fab0001a48018,
  0x80146b02acec80b408017770017d4801c2b679400420800269080045d00ed61007e08446ef0000b48032087140001e0806ddb00ef7480180806d610039d4808a2ab3c001480801b91000c3081bc0804aed00046881f262e05c00201537b4001e0803d1f0087e8801c6d962000602a642000203a8860002a08004930bccd4800c080af570018dc8046080060d00337880560800e6b236aa48418080002f0a221c80ba08022390085688038080001f14fb18802a08052c7000a6c805208000b302b3b080e6080521900f3bc80040a0fb0900000c802a9664c80002080568900560c806008019310011cc80100802615016c14804aafce500036cdfd1400060ef2a800283bb308005a02474400140800ceb00cdc4800a08005fb1a7e28802c081f1f90001c0803a0804c2d006e6480266ae700002a08007cd04fa74803608099cb006ec0818408008c308f7d88008080094d002878806c08004a912a6d0859808002652c7360821e,
  0x801e0b002850801410e11800340807e4100d0e081d601df2c001c0801cc9007b0c81e29651c801d4080762d00307080128e4044000c0805e1b00517c8054080134f003d24801002295c002002f11c0028080da710003cc809808735ef00013c80b210e10801c8080793f00157881a0083f11900015880a608007b57b384c803c4dd6cc00a4073f54000408006cd016fa48042080007f08928080501a49e0009c080023b08002cf012369003c080a4210014f0809008001cfa2437081d20846a0300003c80aa081787900101880120c11d6900000481a8080152500162c80122aeb8000085524d0002a0d861c0064bf5e3c001806f45c003c30aadc007e01ea50002a4f5a440092080285b0a9fa88064080f0d9000150803c08054c500031884822e87dc0034080a4570001d480500ef11c002808002bd009d2c80500803cf10007b4806c0c3135d000004800a1b6c300026,
  0x151eb40020080033d5fc92c800a0b49d800b425ecc00072080a3db001ca480085c3ca4004c0800af304335c8050064a84004208002e7080037301a1b1000408109db000138807a3d44c4003a40b660007e08011052422d4804a082101d000110816c090fa802e23de6cc03d80803b4500195c803210006000280800a7501a190800e08002c501ebfc802acfaee0001208e3c4001e08095090002c0806a08001a304d3ac800e080144d004090806604e4e400481052b40012087bb77000190801808007b5002ea080100802635005280800e0832def0001848042080553d000460808a085c21b000074805416324c001e080061f7a40c88010080009706d368802008022800164441a4001e0804b130008a08008561cb0005410000fb1cf1988024328660002a0800f07001e448016080028d0151208014246a8800240800f6704df308030055930005e0801a1701c5248012,
  0x374658024c02373000300847da700009080020832a2900076c803c084e26b0000dc801e0800397469df8801e06377c02c8a62bf40132080093502edb880500800c83018aa8809a687264000808381050000dc800a08007e12a8550800c08001a300ee38806208003351f17c4801205e31000340800251007968805008003d16812f88030417b380088237b88001a577cf40012256720016008013f30c8be081f2906f9c000e080042d0039e0800608000b529120c800a080025f018840803850f75000360f06ac0018084c3bd0000ac808a08000c5080016701432100283473d0004462e4980046bcf1e4001a08023090a5e488024080f13d004240806c080013d0800259078509000a24d9a4003e08029ab0575a880341e1c50036e05a85c020801dcf4004a03cd90001e93e1c4005a41048000ae0800a1f04332480ea47cb90005208373510003b48018,
  0xafc20c000e0800599049fa08022080004f08003051267ed03980801a4d000acc8322080033d0800509004c9900180802903003eb88024080108706c870800608005fb01136480320807f8d00af00801c1ca2f8003e1f2c64008438ab54001208006f10146e082c40372e800d87be408002e0867cc00260806f1100ecc080340809a0f000258802c08024df08c380801c08003770126a8806c057f300066085f0b70000fc8030189354006c08000f1018edc80b0aaca74000a081e4e5000d3880120800371080077900509500621301f000480800641074080802408002570800295008a8900ac080fc610010e0831a03e8c402d039131c010808025bd0008bc80e20800e57404148801ea4b3bc00ec7857bc0012655100001e028714000a08004a30837f0800209d33c001608006fb4eee8080081cfed0006405f6b8001803ece8001e080119b001cec801e0844899000300806e3e17ac00ee,
  0xb2684000650251000960800095bf535481ce04cc48008208037010008ac8008080a6f100619c80700802333046c44802c09cc34f00001c8004080036d0052d4801e8ba2c800060805f950004a48012172128007829a1c8004e080af3300567c808a14fec80002846df400160808d41000e5880483d8be8006e8af9a400120cc9c800e4082f89300032080fa08003471b8b2c8270080378d00678c81320809efb00061882f63f202c0046080019908005db0167d100560aa584006402e59c003218a478001238954c0064080009702b9a4810e08017b3000990801408030370005a88028025f6800085c163800a808014bd0033388024087cf63000110808a056ddc0006104ef000040819f430001388050080187d000ec88190080022302b428814a09a113f00000c80060804bf100d488806801b18800100807489000fd8801a08ef640054080122902429c8010,
  0x8005c9dd7b008018dc8dd0006a0800a7b1c533c80bab440f8004e067074005c083367d00005c80360836fc100014880b802761800c0080a4ff0039d8804208002590403448084080ff650018fc805a080396b000a3880960e034c0026115ee000a8080063d0046d081cc2793d8004aa89f74046c7056e4000e0241700040080055d0763b0801203537c000e08126ef000770809c080116f1de778801e02d08c007804b1f4004e0834c1b0001f0802408003fd015b9880122e1be401180809feb000fcc80061142b8004aa58e7c003a05334000c608002392055248018035cac00260801543002a08801208036bb053adc80100822c5b0000848044081773b001b74801c08113cf0004ec80140842ead00049c8036048d600036083892700004c8024080cc19002a4c8042054a880018080024100981880421e664400400800d13008ae486c81bf5440084,
  0x82a0f70002dc8048080052f038bd4850611f99000160806b2700b1fc802a081b0d70019b0801808017a52721008014080b2c300201880520802e93021ad480260802e1f00fd88801e2aa09c00240d4f740184048bf400e408006a300dd04805a0800ceb12dc20804a08001a300c88480420800c5f00444880580801697001788801a08002f516ecec804c02090400321b4a180030309308006a082a70f00015c80080815f97001564800608331cd00072880a2080006b080008b043d15002243a5b0003608005270038ac803c33ef7c000c080079f00d50c813e02c418001a0800455041374801208000fb056b40801243600c009a1849c80044182560064c08024f500d5788008c34e28011e080471700081c809201f9a800a008054d10089b880ec08007bb05bf4080160866a09000084801eb3923800020811a5f001f9c80280902dc004408065ad0025348010035c4c00540dc044001a,
  0x71af8007e080e1fd000b6c8024080df1f00223480120802b3d0010708016391b3c00967963f80018080071f5e6ab8800c08009550020d08002080040f0184dc801c20afe400cca771d40104080108500f934828e08020510f9788802208011471467cc8012080002b1b14d0805a08001c903b48480124fffc8005a081f2f5000e34803e08004d503ae58800a13a13c006e0876b4d00002880041d52f000c293075401301a1bc4017c082aa1900085482320b0490003c40ce480008080bb9d000158803a0800c61062f348066729978002408071950020a0800e04b52c005a0427d0001c0800b3f002148801e08001df344f04806e09f100002a0805d7900643481921a5f4800d808006652532f8824c06c8c00034036d0800f00805a3b020aa880140cb7500018245960005e21282c0038040d8c000a0800935028920801208000e361c1348078,
  0x2001800540826dfb00031080649285a8015c0800869294c30801e080059524dc2c808a080036d02ca00804208007d301121480240800053080092b03807d004e08006ad002748800e4677ac0028289e54001e08035bf00e73080080828b7d000aa08030165280004608011f500f48c80900aaf0400ec0802b130006ac80d208002f5258358836008199f900062880240838afb00029081ce08c224b0000148034080015101bd4480600801a2f0015e4814008173d700018481803b28bc003c0802965001b7c806c27fefc00040801f49002244807402182c00340fd68c001208004630a08c080182ac1b0001808024cb0307e080188570d00006099c9f30000248048031e0c006808059f50009448268080005913419c804e45dae80032021f4400c008002390a8994801c1c8a44004208dc3810000488044182e900028635220002aa87a04006e0801edd040490835804d58000d4,
  0x8000d308000e3253b4100041df988001408025b111347080786a2a60009a0801231133adc800e080030500ff10808a0872d4b00006480461dbb900020048d70003c08002330af3d8805208223bd00060c818609d3b49000018809e080edbb00049484f608005c9014e20803c080a1110046f8802408000490b7ea0802a080010f88babc8126080f60d002f4080c2717754004c08009a9075d5c8026080045500876880a6044cc400240e3de4004a04a63000400802db5026b50801a151934000a08081c700ff18800241a71c0046080000b1c4328804a031f040036081548d0008c8800c7024c000222785ec00e0086c3d300014c80189198640106d51080016e08002bd0abc0c800208008cb04f9a0801649a04c006c0816c490007d480249e07840050615014022808005f31217a4849608ca48001a08025cf00251c808a3c28100016080585d000b0480029b26400024,
  0x80002f367d08808808003e50047b8802addd60c002a093360009201b2ec0052306e88002608066d100035c8066080004905f44080340ab9d802a20958f40070106044002c529fb4005804323c00c60800065180f6080cc083da1b0000a8815c2cd510000c0803599005838804208013570c329480080802afb000bec806008662bd00005c80c401c23c003e08003b9007660800608007cd012694801815f86c003008027c100184c803608a201d0000e8801008008590053e880c2080224f02053480820800a9f0035d0815008001fdbfe050807a06e4ac0100080108509eab480f00e4cfc000e080274d00f160802a080040700734c8072084998009608009e30ac42482aa7ff0f8006803ba980012080cc59000af4808acee9600094080675b001038804858c2a800540802e9d04050080140800dd527d56880220808ebd000bc48108095478d00002480480865f8700006c801a,
  0x20490000208010fd002b9480284dcba400aa08694a500005880be0800137080044502ef7500c6080875b001a4080260804e910067c481c608000470ebb4880c8085b585000098801c08004b117c82080180803ca7002d9080b4059f28004a08007eb01481c807e0802f7d019b88801831cb38000a082fc9500045c8072084b9a7000030819a1c6fb4006008001af44c0bc82dc03e0bc00461dc748000c2cfa000042080018d035bd4803c1809cc002a08004d52a6570808a0804f1900decc80145afdc400602977e4005e0808f2d00b1d880180800251020ce8806602b55400900212340056204650023e28b30c0104081068d000134802a080007f080011b32bc49001c08007ed035fa0802c080026902a6b8805820afa800140800049080057703f2510016045dd40030080006d0272f4800c03b0640020080356f00349c8054080737f006f74805a080013d03f71080520800a6f2a671481d45e9fbc0146,
  0x1ad1900024090723d000038804c04a790000808000e5d086e0801008003b902448080440c1168003008128e1000fc88012080141b001954801e0b3038f0000088022669c9c001a080004307a8c0807c0801e71010878821827fbd8005e1f6a04001e08002e306336080500800b993eab00801e33049400fc0801607016244809c0356ec00820537f000ea08000e93d290c80f65f0eb0023002e4f0000a0800853058d7c802009566c001e0800b290066a08006084c17d0001fc800a080cfcd000540803e1ecae400280321cc00ae58fcf800680800101080016f02198900be204204002a02b6380260a5162800a208024df000d0c824608001990226e88016080010708001eb1049ad0008082b3400ac2cae94005609d648002208025930036e4806e08007131a453880280802d4301f9f8800608002ab46e2048068087b49700005c80e2080346d01fc98817604ed3c011e,
  0x312680004080037146887080aa197dbc0036080137b004e10800ca1dad8000c08016d324d340800a089bd3700009c804e414510004eb8fecc004a385d200064254178002402fc70003c08011050019388074c30d1000820805f570027cc882a0805a5b0041d8804c08000ef322080805408046c7044028800603168c002a1dc6e80020020c6800040a7e50000e080743f001b8c807669f7f80008080464500095880f627d94c000626746000120807a1b00980c808208000a70ba5588002048cc40028080005308001af04bfb5004a09fef3b0000108018081103b0000e0806008017e10c7960802208026c30963cc809808002390ce6bc80b208000590aff9885fc08001f7525c1081fe0493040022175830000e0d847c0024578324002e080001d080015d12543100120800251080055100903d000e538d90004e0801d9900611c80280800a9f1eb16c81bc080107900372c800e,
  0x1dafc800780805f3300bea8809a08005fb41c0c4800887fba4002a0800a7b01382080b40801e250014d8802a14bf64002408097d30006f480a8085aebd00028c81422e9668002c0800133048a90804608008335e5a14803204fa00001e08123dd000544802e08000350a80488464080006d0d37e080061ec47c00720800f5b00397080400800347258c9081d604dcfc000a080065308865080500800d01016430808eb1489c007a08ff28900004080760800ce501df4c80660800d0300c4988044080003d08000f105f781000c080808f011ab88016082a9470004bc8008080a97f0019fc80280815c1f0000e4802608028030005f080f00800737003250805808001370147008050267d60004c0625f8023a0802029013b24800e0a0f4800480800923064618807208003d10ea53c8024080083f011abc8130080007f0878dc825408039bf008264818608023f9014258802808001cf2cdfa8802009f8d57000008804e080f4bd00026c8028080e243000564819a,
  0xbb51800f00308e80002147cbc00460a29a8000608000830219e4801e9602d0008608d6ac00f614aed8003608031d5003e8c80280b20a4004a15e4280004080028d0597c080c008009230285c080123cd6140078c587f4001408039010772fc83001000011dcd5fc80c004c22c001c3969e40054083da030001ec801208002b3080042d006001003c0804c61017b98805a5814240006cab768000602430c000e277820001008004a9320b80802c208b880010080123700247880860801b37004c84801608019ed00195082641bd4e8007ecc704400840366b4004421ce2c002408002b30e57748046080ba610008b8826a08008230072848258b1acd4001a08021fb00a3908016080e31100198c808608000bf08d2d88024206ed0000c080b087000178801c08098b1001c2080181f719000060800a1300a884808c0800b29005ce48012,
  0x8077b900ef088076510eac001208023950ff8e880363870240032080bd1d009928807808d1149000088800a080663b02499c8044023984003c080121f14fac481f6080986f001818806e0800fd1005bfc800a0804561005718800e34a494008ec38e8001b01a3b2002b84d6e5000180800e5977c280807802d6f0002608e1ca900001480a80a145c0118053514010802e314004208003e53e07f080200801c3d05d6b08064215868000c10000e306b790800203247c004c27aac400140ec5f400a877bc24000608021590218b0805a0805c39002b54805e080002f2cec8080200802e0102b84080c6b416cc00d802504c009c0800e9504621c8372062e18036c080007141a4f08016081eac0036080eb9d004cf8804a124cb400160800c6d003c7880480800f6b001e18806203cfdc001c08003a101e3e4805401f25400060802969000d388018,
  0x8005950cbc58808c0800c612564e08132080259305398c80220804e910027a8809e081645d0007e480040800d8103f4ec801a0800f0d0c29c08082022e840176080080f0114d08484d555980014080279d0190a0801c081059d00346880d422d440017a08031c7000bec801e08004a30182f0806a0408b4003008000e50800137015cb500da3f4b98003a8f43cc000604bb58009c103650002608003710075dc802e0800397004938804a0802273005abc803c045f04005a0adcfd70000088016812e140002b66c98001608043af0020648030080024b01704c800808f01c3000014804ec0866000107ec000000608001fd0095c480e60800eb960a1a88070595548017404dbe001da08020ed00d35c815608008a500b40083e00800bb94f7b408030083a42f0000a080ee9fb88c003262bfa00010080005303cd80804a08c976900004c801602c4c000620802f81010d2c801e0803a5106dfc08024,
  0xd6bcc001e04068000b0167f60002208361310003248060080008908000c5d859dd003606a6b0001e080048b1904ac8006080392f048288804409ae2950000208216080ea71003874806a0803c850070e0830208020b90008a482a0082666b00008c8106047550002a08276170009e4804208000a301a478803c0639c0002c01a3a80006256da4000a08006df0ac78880260809cd70001c480480817497001e8c801c04efe4000208003fd008e30801e080095f1ac41c80160800259b69e0880140802d490a5e20803a080169f2037e480a208005930042d8800608004c700960c80aa08594800d61806fc001ebd5d60030208e5453000034835e2b85a0010a0800089038d4c800c0800dcd01838c80422738300034093468004a0802e8508881c8010080108502529c8026246808002811c4a8004a0801bd700d02480700661bc001a08029650507d08016413acc005a080025f0de6f0803c,
  0xa81b8c00c6080512300e3508174080024b53e828801c080076d0a8bd080184df220001208029bf03b5ec8030033084000c080031dad9db4807a08016b50015708030080a021009a1080f408008150675d88036080135700faec8048b89764002006245c001008016c3002c04801e0800edb0786f08018080f75100120080201654c0004eb0e54c000a080a577004ef0803c04d268005a042594010203a7a00012080028300ebbc800e766820000c080050907c198806c080018502b790804849de6000040800611002ef881f808018fd05e3c8824e08017630044e48190080036d0345fc81e808008f90042f4804e08cc00003403ef580002082f4cd00046c807e080d495004bf880040805d310007b0802008f8df1000010803a13acdc009e19f460004e1c872400c0da5cdc00180f3274005e0800083053b0880481ab9680084080179b032400802a0a05c9f00000c8078,
  0xdbb4ac01c008000a7c5b3a4802c0801fb507f574825e0802f0b0022888126080023300891480ba08000fb02235883369776d400128d3b78001c080143300117080240800d133c7578801e0f29c40030080094d04fbcc803e08049030006b08054080baa30001a8806408003cb02dea08014080792b001418805ac48994000a01f6b0001ed7cf4c006008011a7000f6c804a080089f00c4a080780261500016c3111c0066080a2230006d880d2081531d00026480240804c7300069c802408034370009b48102b6f28002f008008bf01e3e0801c0802f51006318806c08114bb000a50801e081341d00201c826009681bb00002c801e22b518000a01af64002a040bf0002a080480701a4e48008080392300e3bc804008888d70000248026080032b0691c0803408003d704b9a880720a96bc000e080083f0027c8801e064c4c00ca7738f800262316c4002e0820e001b808351d900011082fa,
  0x82487b000298802408006850082a0803c0912b8b000028800a080a34900ca44803c15f5f400367f70d001166ef2dc030a08006cd0bbcb0808c8018a80004080166d009f90803c0806c350182888096023a8400147a12e40094080041900851480020809b51000ef880280801c09024ac8800809e77c3000008800c9b4fe0000a0803703010d7c8036080040f0433208002031f9c002213dbc800500807243000ce8800426c430001e10a66400200801445005f14801e08ab40700002880e808011f5038448818c080008b080014b10a73101dc478fb8043c08002510337e080480c2b50003204117c003608002592230c080120d48cc000c082feaf000404803608064f700117880162f7204002a08053e90266b880487ac7d8001a67f69c005402dbb4006408018b9000cb4804e0eeab8005a6498b4004e080963d0093a88002080e1ad002aec807e6a2d780036,
  0x94d5ec005a16e780002008567d3000040802808002ab080030100ecd100180ee8c0000e080715f0007c48010027aa4002408011ab011de4802408001510276b4803208004fd00361080b8080001d08000b313986140185701b0003e08022f707894c8066b0f4080078080a535001ca8858c0802a9d0044a08026201d04000a08000e501284080140fcf58001808002e7147908805408693230001c0801008d2ddf000060808a08019db00708c81c208008e90103f880b0080036d1deee8802e1f1bec00380533a4007008016f70e09f4800c0805b67025f7480600838d7700021c8086cbe7080006080031d004a24804e0805a9d000a90805208002e700fb7c806c080580d0015b4800e28349800060542d400221e27a800480800761002a48806808001b10800265009fb900480802209048b988106080028700aa0480ba080f7810002e880362051c400e608fa657000020803c08000a30a547883581dabb8001a0800647a25d04810e,
  0x81b97300029c801804605401720ecf70025a080017508001df00b765001c20f4e40012080035500f3c080fe0813b2f001b2c8054081b7d90008bc8010080295d01838480140811fb3001a3c80b208000bf08000f1040591004408010a500129880040928e002600802c0f0041e080460806d310005c480660800bdd35f418801e251bbc009e0824629000a30802a0805aa901656480240800295158c5480460800cc709652880b608039eb00e08c8052054b5800ba080043f0038048158d707c4003a08153910019808080100001730bd8081d8080815900c450807e04014c003e0859e190002088048613eb8004212616c00040800e2f01860c80260800949325af080a00287d0003e041ecc01ba042240030802503000acbbfcf8006e08084250024dc803a54166800080580d800180800c0b029e48802a538f94000a08004450034e080a80850993000030802a08317210001748104100002910b15481c0,
  0xcc1a8004e08197b100008c8126080023b0160a08064d626d8004401cbd0000a047e74007e14dd80005408001612bdb988224080017500d75080f041393000f4083a4830000d8803037b738009808199f300080880a047b45800f808002a5030ed881ea0800649954ce4821c08bfe6f0000248014d11bec0006080c8e70012c8802808003ad53c2988078091a9b5000018802c0801145323bd0801008000ad0fa710802a01d3940026030e90001603c5dc002c381734008a0800a210176f88060980ca800401c1388025a2a493400243b9aac008a02aef8003462bce0001e10000c714213482c6a4805803ae0844321000524800a0c4f98000613ba5c000e01a74000164d103c004232c0d0000c205608001a02ad54000a080049300cb1080240fa42800540800be1001bc08042083aaf300036c802c,
  0x80569b008b8080420802a4f0a3044801e08500d10000c0800e01e94400280800a990a3e0c801a080bf87000260809008006c50ba2008046080aa3b004ddc808608001370212488066999f340042080059f021ea8803002cdc800460c0e9400388c2a5c002408005292ff044803a08008f5174900808c0805d0501872880b4080115900178080e84c419001a404fa8805be08002f90308f480145ab2fc00123f3560003408233b3000f78803201a20c00720582700012493c9c010208007791d13e8803608028d50011d480068f5ed0001c0821d3f0001088018d5efb80032080775900029c801208005990cd5a08018082fd1700071080460cacbc00300202bc00ce08013ed1d63a8802808001a5b035688006081d86f000c0c8080238d7401020694880012029254000aac6b3000200803afd000af0803408016bd04b4988020143a0800220808ca7002874800e,
  0x5853800180035380006a0800823159d8c80061fffe00036088af6d00005480180800e59003f6c801e0801003006378802c0b73b0025e0804b0d000c7482160801ec502f0c8829a080068500a1fc80220800c25082110803e050c74004c02ff1c002a7c0fc8000cd247d0003c09c168002408008dd23a870809608002b3005dfc8012080468100b2808020080015156324080de70a32c002e0800053080010f040d2900240800139205f2080560807a2d000f148058080332502369480cc0e889c00060800e75038160804a0800dfd0dce2c8030080078d16be4480700a8edcf00000c80ec272b9c002a08009f501a860805808038d70045308360080000b7b56d081c208ac181000024804e0584d00012413b44004a1e7a68007e080061f024a4c803488c7dc00aa080014b4abd2081244f732800d808097b1000ee88086080615b00158c8006081187f0017b080061486f40006080048b01c408801c,
  0x615e800284af83800620805d470204a48064083272f000654809603c9600054080226306cc1880360807b71001c8c800c080229f08bfec8002080a1e3002d108160081f26d000f9080380804561022c40804008003fb0651c0801408a16e100009880e4080154908e930806608002695d553c82520800119022ca080165609dc001e0800097027588808608037ab000bd4807c08000b308003d10501e5003e0f516801481086a8004863e59801f40cfad000b2098dead000024805c08b26ff000064802a0801fff000980805208a27c004a08336050002388018020938001010de3800420800d3f06addc80421ed4d000d40801f0f000cc8807062a5580006080049323b11c82be08001cd1b0ea082c4210e5800140804d51000cd0800c08008c32c0d8880782eec9800160801181035f048026086c653000130801c024c48006e0801aab002b34801201bbc8002413f69000b415651801a4,
  0x80cf9b000730819008001f30086108320080089f135b508082391e6c001e08000b30294f0801e080085f01ae8c8020081ea0d00111480a0080042701dd5480265b187800046f1320000e3dc984000a08072cd000750801a0801345143f8c800408020c5010c14800e0859c7b000038802a096d2af00001c80300837e2f0005d4808808006792bfbb48078080496d00168c802c6d252400a8a194ec03962008d0000a50142c000e080136d0023608064080017b08001c1014ce9000c080733d006300806e0801b3700ed048012080014b080059f00c201002405ff3800520800c7301197c8018041cdc0030089ad2d0000cc807e027a08003c080259d006ed0801808001b142d2608006115c4400540c1dac009c37fdc400660803c0d027ee882c01a7988014e02517c00480656940020044b6c001c11f4cc000e088548d0000988046080b729004ecc807202407800e694a0b40342,
  0x8007378a7ed4801e0801c3d0541888028080010d0263e8801a0334540016080017f20dca8812e1028ec03ca081761d000678806cbdd53001ce0aa8a400084b2044005e0807c69010848801a080004305524480120a05697000010802a08002a100e36c80780801979131c44802a080e48f006278803a026dcc000e0230a80006080235102ec348004190b6c000e02b5f8001807e3c800420803c4f0003c4800c0c2fec001c080025102ce44801a7aeee000c604f12400ca08006bb008640819e087e6e500005481ee08233d50001488006083d1a7000044804c669e1c003208b1e0001808021f10080508016080013300d6ec80c60800e71063a98809808003350070a8808a0d5104009cb3345c02b007e81c001a022a18003c0801b650333d0800602edcc000408015970202d4805a080a6030027a8800c7c1af0005c080151f00479880ca0817591001344801a,
  0x804c1b00a3cc8040080ce7b00078c8012080bc23000c308014030fe8003a0800c61014fc480364d6208003008a584700007882fc91f450042014663000cc08062dd02615880100808ce3001ba8800e025144004c0f57e40008cfd5bc001e02732800962536640010080006108000b5104bed0006521e800036080006505324480186dc86c0036080076d14f148802408028d901ad90800cc10cc8002a0894691000114802a08132e90001b080180759c00002080199900e1dc801208010bb0165c8800c0803941007d00801601a154004e081081700025880180800a3100199880960802bbd00170482ca02f56801aa05d33c0360080302307ff7480cc08007c9064b24805a0800ce3021a0880980800a7b0048b8804e080083f251f9c80644ef90c001a0812491001d2080061d8a9c006a080d279007bc080480801d4100171080263618d4001208001fd8a61c0800606d19c00a8,
  0x1d1240006081cbaf000108802c250cc000340759d8004ec3dd9400f808049ab015a7c8058116b5c0006089430004a080250700288480ac0806c7301f3ec8242081794b0000e08060133e2000600800565007b2082160802cb70243ac80061741e800542a34c000420eafc400302bb8fc00882500d4003641982000060818f3500009c80122374b0001258bdbc005a080473501849880080812e050004288022080181d00242480060cd69800540323d000e408ca5e50000788116080024b07f394838a08000e51c3268809a0800337143c7c819a08194890000e081440800aab004fa8801003343800020823693000cbc807001f8b40044080008b01e26c80161687e0000c0802f27002088806c45a4100008081333d0015e080580a4370002a08001a30ac6d48072084d36f0001988086080039708464480de0801147002710803602da7c0018,
  0x801247001270800c25e088002806b20800980804789000538801c61f6e0008008028750047e08040097620006808111e50007108006080008b051904817a041510000c1f9e98003c08199af000200802802f790009c080003b08000e930478900cc08019c7002ca0802c08002f901b518811a230e9c022e0800e592a164881c8080546100da08812c080035b0171d0801e080659300074c80420800647003250802252179c004e042330000c080832d0049c8801407c6d000d00800a7f00ae30804e080078d0022ec803c080120d00189c812c5413d4004e039768000e080002b56cd64800a080538f0005888038080cce500315880220801b7f0081548032155140005808001a503ec10864a08bc39b00008c800a0801dd70ee9f8803256640402bc088d87500012c800826ccb400240851449000044800430bc940032080109102b70880724990b400060800c89003c88800c4e50c0008e,
  0x61c1400bc0807f8d00178c801e0805fcf0126e080dc080be7f000228802a0805d5b0002ac805a0801b2f00396080c208000ad068e9481180845caf00044481ec080321700369c800208002832bfe10801e01f7ec000c21289c00c46ef1540116136c78007840d9f8003c080074f03cc208010022f8000441d2328000a07b42c005a061bf0008a0800107080016f0691a501100958ac0228048be4006a08003fb04774880bc090b4ff00002081127b17dc003208013430056d880a808003b3009178815c08000470eeff0808e080004704b5dc8066080016f02ed288006087bdf700018c8002315e98004008003cb0800685007069004408012cd1802508088080138722a340807201a0dc00240803457000e9480320d91900022080055100b85c81029210a803aa08000df049f6c801e0bdd1800160775740030080029547367c808c06742401120800407229bf080e418dff8008c,
  0x82ab2d00036c807e08024fb0023d0801e027ef40074081e3350001e48088088b62700003c827608006df00537082d20801ebb00912480120364e8000c08026b3001d908010080025700d77080f025eed0001808000a708001610389410008080405d00505080548c6a0800302246780010035ad80054086099d000120803e3b17dc03ba08001cd01c7b080220802089018a8c8056080ae61000680803c0fce48001e08021a10231d480100800fa1003c0c801e022d100054190c68028e2834640200080abc10039d481c808276c000401bb040018080243d002a54804a03b450003a266e5c000c08002410205a4800c0806bbd0002c480127413d80006080644f009d14804a0d2f58004802e44800c4080000d080023b2bde51009608014b10a45ec8002080092f080095f001e21008a080527300143c80046e5e6c00380800265033a7c800cb9407c017ad8d26800dc08007733c5cd0819e,
  0x806485000fe4807e0800de57aff108026080147500297484a808023d501b7a482e2080e8a90012f080060309b400022a90e0005224e96400086cbaec001c0800b150ebd94800c0800ddb0023dc801e0727e00020080008b0800101022ea1000c08018b3001148803603786400246f1894000608016db0468e8801e024784000a08000a7031308801405b130004e08004bd00c4ac806a0812c770020a08006080007f4a45ac8014793d6c0072080118d0027b8801c0801db3023df0809208f92cb00002c807e08004930334d0803c063c3800d808003e508ff988444135680034e08006bb0185d480240800a63c4eb7480fa2d4668005009bf48007c081b70003e1f8f4c001ca14c54000e047240000a08000115f86d4801e0802fb3007ef0804208015c500bd0c803cb36cdc008c0bfa64004002d3cc00323c95f8001c0819cc90003c080261199440004,
  0x80001f845f1c839208033790852d080d820ecc0002a08368c500031c81fe2426300010080346d051330801a080098f089464806c0800cb50fc76c809408082df00594c803208009ef5a4e98802808003cb36ac688180802638001a0800047080009d07baad001209e6bbd000010800488a3e800083eded8006c08000b50800281049721000c08002d70065188078080006b080032b0428d900460a1784000c063f6c004208001f7344f70807e0814b33002664814408003d10faefc8078bc2254011a043878042e08b844006c080095f009974805eae68b8002a080161b0c453c80ce08029bf00525880be0813f190001a4807a08027ef009c3880060803cf7037b7480a6bce32000120803aeb0235a4808a081ce89000618804408555950000e0800c080421f001e28801e0808c7b0099ac80180800ceb23e99c802eda340000fe067a1401545fac54009e094566f00002080060809d610043f480280804771028224800e08007eb0efa08802e,
  0x80062300b460807a0e37bc01e6080673f000e60817e0803e2f002574800801b7240012080468d00035080222711640020ab9ddc001e081b08b001610803608006ad03cb5c8022080044f005d0080660e9fdc00180800b5780775c80540893425000024800c104e5c00367fc06800240862533000030802617523400760801fbb040d58804a21d30402bc080322900a83c836208006650174f8814202856c000208001fd00760080360353ec000a08001cd09a680804801a8b000cc088398008a0804bcb0004148050080cf5f00112c800c03748c001e080b1730004d080d6038b5c00f602d5880044cd8df0001e0727dc00280d7de4004e0800ceb007b4880a48c47c00018080567100179080240f1538000a080033708004eb0064bd004208005571f1490802c0b2858002e08008e92e49c4800e023120001008000250a9ec0803204ca2c0064,
  0x63d2c00800b449c003408aaf0b0000548012055320004e20ccac001441fc2c00a20bfa6801e40814879002550801408003a902f338825c072c30003e574d74002a0800f170057208118100019100ad10803209316c00960800b576f2fe0803c85d85800340800d690abd80805008006c5149f2082ee5b7f6c00060ffd480040080cff10015a880120800e6b03dd94802409d59c0006080cb0500030080380856fcb00005080640800dfd001ab8800c385a10005008005b309013080c63b1424011208017f3058fe080960a2f240026080021d0931a8802e0801aad173c7c80a21302180258080b3800020e55dc000608013af1a9638802a0801a3f10403c805a0803857033b80810e91d494005408013910013f480283251dc00721a557802481d1ae800c624edd4001c0800223031dac8002180a10002a08012710127cc80be,
  0x6e1a800e615a30c00280a66d7700000c80a27acbc804d0080335b000568800a08008a500243c80a20800f0b5f85308090058b9002760817cb30007a480ea0ab33000123589140026047f80000c08046d50020088012080baa1001684801e0803ebd000b788042624ff400066a3ad800180267e8002408001b7080040f00820100340f24d8000608003e500edb4802a0dac28000208027b90201bc8028081b0400b00814d41001a84802a39bb100022c80c34002c032164002a08005db1421c080520801a8900ad4c8008084c6ff000064806c080027700be7c81b008001c134ef04800a0814db50012c08050080021d2135e0801208008ad73d55482080a1ebc00c2081818002408005cb05eb20814ab5209401ce08002ef00ac3081cc0713b800081fadc80022080386f003cfc803c160194001208004090e2d88800cbba55000ba080031d472a1c8018,
  0x8019b10078f0807a0800e4b02167c807e080529d02a020853e08bc08f00003c8086071678004608002a5c4a6ac805408018e5031cbc801402ddf4028e07eb6000642be85800420605ac002408030b900c39c800808033d30015c4801e080010d011cc0800c08efc57000038801e1a34c40004d54d4c00de08000438d36788008086548002e09af5c00360828313000bd08006080048b00af74803208007cf1529208012088d91d00011c803a0822085000618806808001cd800ff8803c0807a7d00538081000801a7b019c8080e00c9740020404085800a008004a30108d880020800bf500af7c802e0800257052d588024d05bd0029c080017f00e48882d01b75b8008408010fd00d090801848cbc0000c08296dd0002a8802208001df080028100c99d0062081b7bd000d60800a0804a030021cc8060080001f3ffa2c800c13617c00320801acf0009b080300800bfb0188b08016080094f0080348030080e4470054cc801e,
  0x3951c002a08004a907e7e083e0080207702b820802408001a300c8c8800c732e8000600804c33011140835e01f98c00080804b49007f7c800674cfa8007e05a0dc0078092c31d000014801e0848493000140804e080004309ae8c80425184e000e2de1c140054080008908000c12598fd000e8e57b80028351d68004a0800137337e34801e080267b002e48801201bcc40004080043f003ec4801208168430000a8806008018c7014ce880c20ba6ac001e0800c311fe2c88016080723b000c9c808a080009551a2d880aa0800859488bb4837c0800107080037301a2a50134650444013c080049d04e6b480061a20b0001e10509c00604473fc00a208009ad01c050803208003b301e11c806c08006b9026624808e2837880044085ef45000230800a64c92c007808000b503d55480620800fa75f2228805208003d706363c80806c601400161e1338002c08000a303eba080421b344c0046,
  0x66ae80002206abcc013408009a9017d7c82ca0804b43001b4080c4080019908002f902cad9022485bc7001e00b9530001e246d9c004cd94844003002ad440080083c6e90001048016080067f3f315080d4081c26d0002d8803a083052d000204801208215230000f0803608002090ccc9c801818297c0096080018d10fa288050401c78002219ffd4003e0800125018f2880100800de5030048802017b1d8004810a408005808008bd44ddf8814c04a230016e0800af114549c8090080178d0012bc81a2084636d00021080a20802f11013af480ae080fa210053d083ec3812f800466ecab4001e037b3000a808006bb07f2608026080e9b900012480040806f2f00207c8026080195b01e8c0801e0802527000d34803a080029502f010802c08001f3045568803c09dcc000160803f6704cd7c803809c07c000408025f70adb44802c5120bc002a08003b3d91a7080340801655267f48808a,
  0xa449d5000010800601b88c0016080d6850049c8802608058bd010fcc8028080539f0035348078504f9c00320894b8b000118805e2df5c4012c08001d300b154804a2c2d00002e08054350076bc801ea8dcc80032080fb2d000fbc804c0521ac00120985f6900001880a41822000016080052f08f61c8096080015b034e48802c081f55f0004708072969104001c080035b17db1c8078c7b38400c80254cc02e203f770001e0805e8b00eaa4861c3acc740006080044904da90800c25f1e8002a0a51ec006e045fc8000c080741b00ac10804c0800aed02f058802c192e60001cbd004800388b3178009a08052ff00a37480607af31c00a4103444001e080bef3000800800c080fc610008f880180b25b8001e080336702ded48028080011b03bb748018087055f000024805c080045d293be4802e25d5c80014cdfdc0000a062afc0116,
  0x80020915a140809e0806c5f000494809408001f301efb4801208039a106a3088002080066500394480dc88f02c00a2080059307a6b8806c08001df235e6080a208064c70106ec803236bba8004208012b5008d3480460ee6c8001408007e102f48080c0080035508d4008054905dc8037e0801c73000bb480d8080bc9900317c815407cfa400125562600012080065b004efc80140538cc004e08085eb013cd8824012395800240806997000af080ee038fdc001e047c58006e0800b15a0bba4802e14f3a0000e08000c508001d314f46500160800aab0061f88032045f4c004e080004708002830f963900041415d0002608161e70003d4803a08010510d2db0800e08ec5b500002c803401a21400ba080009709d5a880120ab29400cc07a6940014083e1af00004c805a080025f04b4c0827c30ae2802460801319004ccc81428f08f801ac1361e0007008000c7030000801208024af001a7c8086,
  0x88c39400ae01db88003c050bc0003408023dd000d988012080357d00ec34801e08008db7096688018038a480012080102b01ebf4801408019a909b7948054088aabd0000ac804e08010f30035c8801cce6d000026080068300a9dc800403e8ec002a080048b403d8880920800b7b00b0cc803c084b30100008c80280801e4d000b0480b6080457d029b008376080004908001910bd96d00242dba9c0198080088317bb8483260800a7f03a010800a080155f031314807a080047f0038188046080010d6e9664805c08212b300038c8046080e2f3000e2880f80800823003fe8800c0265d0000c0a02f5d00000880040800c6113c05080560334fc00541fc9cc000a02f208002c080fe41002b30805208014e31b53f4811408003770086c480a40817d890005bc81300b4aec0024080453100305480300802dd3003d74806608002dd026c58810a56ad9c01300265140212080089f1beb70801008013f9092a908008c0c9e00010,
  0x10028800be478dc4001e08002f906bc40812c37231800380a2c8800a0080033711aeb8803e080050901bb2c802e02f0a0004a0881adb00005c81485a16bc00ea0806a37018378809e080134514678c802408156fb000634800608081df0047c880120800c950018dc803c0caf0c001008496810001ec8126080002508000e95df2d1040e08110830001a480de0800e4b001a28805c100004fc733c0806a0802635005d8480208323340030023fb4002208097c30001c8804208005c93e0544800c1b4c44005c08000b508000fb0252f500b4427ce4006c0202ac0016473ec80014080e7910004a0801207611400b4080db230001dc803c2710cc000c03d9e40012080298f009aa080600801b2500a520807803e9f0002411ec58003c3be8d0005401c288019008000651fd3288056080233513e01c813c081bf3d0001a480de025a28021208375ef0000448192080023b1166808276,
  0x8003f50059fc802e080032b240300800c126948003208002a11e7f6c8016080100f005dd8802a24ae9c007e104a78007208005170069e480f6d192c803fe080824f00c2d481b6a17d9000180803d7300b1e0800a039264004e080614b0003f080bc080424300165880040727b0023a03024c004eb0f3a0001e0809d5500ba24809810f5340006080189b059998800c026d70006c080025f01a9788018050bd8001825635800167f487400200802c390015ac80520800d3d00283880622b8b8401a2037c80001418a8580016749544008a4aef9800680802ec30088d880a60e093401e847173c00e21fab38017c08064270009d080ee035e1400b4081b917000abc804408007618d214c800c20af3400160827c790000608044080033b01322880240830a990000b08048a38400007233732400881e43bc004a,
  0x803ad50202d4809803dbec00542d881c00faa2ead800cebc8bc4022e79240000de301cc40024080b2c30003ac84860800377122fb0800408002c57898288084140e20003c23afd800120cd7ac00780261cc00507e24a4001c080070949733480260801a7b003fd08004080119b0011b8806608004eb14becc802698f83000a0038d30002418ff1800200b42a8003420b860001a0b167c00a60800e6b00be20812008003739032a080c00805ced0002a08044081124f000698801e07b96400f01f680400dc0803d7901248c805601f6e8014e020cf403aa0805803000fc8803032d08800240801ec104c70081362c66940038031a9c00120827be3000200803408000df0909488012080683f000b1c803808e57e300003480220800ce3002ac0809c080074b041148803c3cb670001a0803b7b01093c802a2b1e580096,
  0x13d13000540800337cf7638800208008050c574c809003d264000a08011d100a6b0800e19cdec00060800ed50f90b880a0080e43b0014b8800835a4b8006a04893c0050081006100019c80060806511000e18803c6b78e0000607ca9c00362cda78001e051c14010c2446ec001202c970004408138110004e8805213176c0062030580001e04504400363de368005201bb7c00326b00f000a013d9d000240803af3000bb88014029c20046808000951fdff08420031f9000067ba73c000ca0e4b400be228810002608004a30097f4800a19ce90001208002bd4af58c805424b7b400300801edd04e69c804a080388f001190807c062b98009017fb080048020bc800180801a5100523880200802d9d00ec18804608004251ec42c801402752400400800a49bef3a48012aa99a0010e,
  0x80265300600c806c26d774003c0800dab269d548372047a3002b8097e00000208eb4d100001c80700800d2d002eec802608007452535d0802e081302b002a548014027104005a2edca800600802527007ca8804e081fdd10007ac8064051c5400082d21d4001e134318002808000950e29c880202b4d6800940803e29000a508072084fd0b0000fc8122141d5800a8081b52f0007e880dc080177b005ac08032521ce400280231fc001e080005908001390410d1007a088f3c008808000d30d2924808608006f70040c080120801ee30068fc804208000ad08000f104730900f40801ad50401d0803c0800e5906d9c8829c057d00000a14eefc001e080d7fb001950802c2790f80040399be8000e088d73300001c801e043b80003a50ee8401c203c9d80474080a6c90005a080ae08106eb00267c80060800761035e0880140800ce500a190807862caa000220800e2f0032048096,
  0x8038c5001cc8801e0379d4005c835694002277271000720820ba500024c8374889e1c002e0f38e8003c080021d7d9cd0804845fd8000bc257518009a08829370000cc80480625ec001208004070077a08030d929c0007a08002cf16e134808209e2b7300001880b43998a00038ddb0100022082409d00011480420808ab30057788002080013d4f892c815c0805c7500e21c80700800101054bdc806e09e75000960800989011f6c80e40c8aec000650a4d004141cbef8002808046390100f8800c11c6a0002a0d36d400a223e6980014080db1100412080b80809f23000db0801a0801d3f006944804e03dfa0003408017c9001848809601a5d4000608002bd074b808314063c88002a08007db050a6480047f352400080801a6b01636c800c08083400047d6b2c00540855b5300015c8062081008d0003208004057108005a,
  0x8058270002a080de087b9f500003c80120fa680000e16900c0028b63004001a080135d03ba20804009b220008c08445310000888084080b4770005c0801c65c8c8002408005d51bcfc080420bf54400a8092f9bb00000c807aa04d8800f4080341902253082b82c4ea000260364dc002e08009070277f8801e08005bf004d64801a08011ef0335d880223e042400140811f2d002c8c8048081764b001e14808e0801b050309f0813208026d5105a8c800e080833f0155b082be081048d004c9c804e08041650035788012080010177509c80ac242cc400a808721c0008501974004806d22c00c019499c00e40800551013a748106080247900b148803cb4e3a00030137040005a0d3eb400321b3a280018080021d027d18808a08003df01f81c819208012b3004540802e080226302d38480a477e25c003a18736800380245f8001602682c0012,
  0x2bee8002408010bb002d50804608006c5006b1c8014add1e40030080220301195c80061429d0001828b0a000ae089da6b0000ac800c082ae530000f480420e2658014e080109102294482520801e8f002a4883721d3ea40264dd12dc003e08008411b7d00801c0801e3d003078801408082930086e080480806c7d003370803cd8aaa800600800f0d140668800c08a5d970000408006373eec000c06609400040266ac00922fa5300028080283f0122a08054abb4d8000e1f303c00220e6178001208001a500c60c80080ef55401c20801ba70126a0803608032b30015c4820a068360027c08005db30dec880e401d2600168666eb000040814c6500088880ce0751dc0046080073701b2a08042095013700000c80140835d1f000044801c0801b2f0022bc80480801aff14b0ec8030ab900c000c080c905000324800601f518009004f8780054,
  0x2d93b4000c0ead2c005608008cb00aa7880dc0801cb70c4a4081ca6ed964000c081d059000f8c8022080010f059070804e096bac00080801835000ab4803608059e3006118801c40f500001e21f75c000c0832ff900069c801a08000590397d8809a16e3fc00f00803f8b0006fc803808007cd003df480e40803aeb0005bc813caf2fcc028804736400d208223cd000c00800808000f1565a9080045a2ef8002408000c105352080e00804eb3000f20801808162ef0006108018340280001c06d7b8008c080fe9b0005f08048046a20017804b99001c4080b82d0006b8821a080c2ff000a5c800208001fd199330800a08013bb0012fc802a0802fd1043ed8802408009c7dad3c0801a082ed5300018480e40840abd0004348006042128004602f96400a20800191488a78818ed23044002a0abb080028080d96d006d38810e08010c902af6c802a0804253000c78801a09218c0006,
  0x30df100024a34c480022083d0af00009c800c0800167012624801e080021d00e970800c0450a80008080090500a7f8800a08010b10311dc806e1ffbf80012a6e1640034080275f0017ac800e0806300102080d3fd0004f4803a0eb488004e08009fd00728481927f7cb8051641622c00e4099b4c000247aa000024b98c88006608012292894fc8030084694b000454800608228ef0000808030969fa00046080753d000534801a067ba0000a0800a7b006c6c80aa14e2e8000a08124690001d480a2080015108001a5186961009612942c01760803029005c9880d838fe28008e201e34000c21a74c001a08094450066d0802a085b0eb0000c4803a0800f3116b5e8800817eca800a01396f8002c08007cf072d00801e262bc400e8c21c3c001a08210350001408028021750018859f1e001a4b1fde801920801a7b004da4801c,
  0x1a0c4002c08006536c1bc4801608003e500e880800c081f10900082880600800167080021d02ab8900385ceda8000408019c70086d0803e043c9c000406cedc004a0800dc727c89880a20800125a034e4808420f624021004a36c026a0807957002de882461f0004003c08007eb037154808208039830004b0803c080003b09b028802c080094d0ba50080040952591000018803ca30f80005434a3e8005a8926ec00020800089080017507df210006bb204c002205a450003c0802593022c08805008002cf86c2a880be0bedf4003c08ddbc0030082438f00006c80ec0807895000b0c80280647dc000c01d9340102089ce71000060803c11d678007804cfc801a608001eb01f75c830602bbe002a602e9e40028080215b09acec806202c600003a085396b00017480d2229848001479ed40002208000f144013c803c080050b03075c800c033564000e,
  0x80704f00d180806c08067e50094e8800a13e4440188088fde9000074800c54fa1c0006469ba0001610c464009681cfa80050daec78002ac073fc0004057564006624b940003c0815a0f003138819a0801f7b000adc814402ac4403520ffb580008080023b0b83e880420800a67007dcc80ac6c078c00300811771004a94803c18aecc001a077c30006c0800dd30b92188088080016f0131e881a0080004347d008810e0802ba90060648022095478003808404c90005f880240800773059510800408030a90160688026081401100065c80ac080025710fca4801208001c10680a08050080035500674082ec4587d8000826f0a8005e08001cf041ea480ba08003a9010488801408018df225c80804c084ca41000048802c0816b0004608ae2c300005480ec0800d8b00837480f608000358410c08172255d1400fc080d67b00206480e408001510209f480c241e5c8000a,
  0x8001070220b0803c26ef08003211be1c00120dc15000180800b034b6ce08024605f080024080562f000cb08010032af000442a081802fe852174009e0804ad5002a7084fe02c3e40054107f4400060802a5f0080c0803c08002772df7a8803a08007510223d480380806c67000634801209994000a008001a5014b80802a0a4582500000c80120801a210009a8809601d4b4001e080074b00a02080500801085002c00802a01e524000a415ab8001208004a903fdec801408014e332d044801608b0551000060802625b25400660460d8003c08006fd3fa3308010080007f0a8cf0800c08178e70001f8801208000bf0681b480b40bacfc00c6866040037e0e85cc0206081e6a10002f8803c1f964000160d4514003e0271a8003c0872a7b0000208072192034001e0800eb700f880806008006cd1049c080640749b800180801c2b00109880a4,
  0x8577850000d8859c0801ec7000c5080a0785490017c0bdcc80016080065558131c8062bbb9680006083f9d900004c803c0800a630021ec80060800683111f98800c08007e15a7f60805a080abfd00d51c80c404abbc005410f8cc00f2c605a8000a0836c230002348042035e8000540810a110029e8803247f17400102eab44001e08025bd0037c8800e0884d4001e3aab4000b40800e59095b88804c08008f50021c0806e3b284c035e0800283028728812e080ab0d000d94800a369018003c080045500f840802408001a50272b8801808004e12e57f8804a0801307008bac803c4e6b2c006a0800d790298f880c647c0c40242272b58000c32d2c001660658ec006cce78dc00a208029210293888062081dc1b001a24801e0836bd1000058801008034f1019a58801a08005bf003e4480168a5f5800204d1c3800360800cfb0722b4800c092af970000148082,
  0x202ecc00ce08007bb00efd88016080100301d3c480066186000024316db8004445139000280355e0001e08095b700f534806008005cf0040448056080e61b0001d88018080076d457048801e02e6340018082ce4900074c805208000ef08002a108965900e408173c9001110813441732806840acdc0006a4a217c00bc144214000a13e0600012080013308001df09eafd002abd79080026080580f0006a4800c2616ec00340212040024080009708000d30204cd00126933f0010a08024bb0687dc804608002410bbd10806e0805b97004b1c802808554c30000fc808a0801d5d00ca5080240802653002da8801406c6e0005208005c916353c80020801b55005b2880160804087003144802602414000ee31941c00360806ae10005e88012038db40026080062303b6788046d181ac008a08018a7002118803608467dd0000e4800608001a501dd90801a08010fd002cbc803a08003d70082f880f0,
  0x8f2000012a71c7c007e87922000ee0805ffb009f548012080b2490032a08032080244109b12c805e067ec000d8081da610002d0800c0856c800300808b090045d88032d0217c000404803c00860538a004800809d5b000e6082c408001c900819880b80590e8008a077c04000eaed888001e1142b4003a23b398002635834c001c6cc48c000208020a103f3408052048e34000608005e7007d10800e0435d40034094b795000024803cd0e7bc00560810499001d3881b02754f8002e144504000c03546c00a40800509037f0480361000059bbda20802408003e52fc4f880180821eb9000548802e0801619037764801208265f90002b880ba164b1404880800ac1034744827c265634004c0802717014ab4802a08000d3013f80803e0800f6b05dc2c80240443cc005a7c8008001e082577d0007e4805e196230001e,
  0x800b652852bc80aed24e680442080035b03894c800e235eb800b4ad251000040803c4f028008807808008db02c98880b008149db000298800c5d71e0002808001f705b77080300b6d300006086aff30000cc808a0805fe300cbd0803008006650040b0805005ce90002a0996f4002408000e5080017b022d2500406dd75400380801d5d026eac80360801e4d06acd881b401a2b0013208000e507a844826a081debd0015a8806e08029210012bc801c042e64002c062a64002808011a703459c800643959000080800e1d0094a080405be8a000260440840036080312100765884200801d410046288034080e567000180801a08006f700223c805e080010d0787b0800602b5e400183ad3dc00620802d3b028ff0806630634c004e080aba7000ed880ea22ad5c002438b814008a26c03800480800097132dd88028449aa800720800347006024801218a1700008,
  0x80b46b001714802a08001cf9c2f20800c0800115175078805aca75f400240806b0f000f2c80400d1a3c00920801c550325d88216080504502386c8378b1f5bc0034080448f0003e4802008395270000bc800a0826b850000908090080539f00dad0806008004fd071c1080180803c35057480803c19498800b6090c5ad00001480401000017900a148086080058f088e1080900f359001b6080013d0fc7c480120800a390954a0808e3ef814002a06add0006208004cd18536c803405423400020801e950371c0801c0810bf5000198800c01e5d0004215c2dc035c0808bdb00d214808a01d86000280800305005010802a029874009608001a500c9908104a3bb78004e02fd0400ba35e6d800400846caf00004880240226b00096029724005061a80400a002885402ac0805003001014801e0907b000ec080146b0772d8800646a2e40016080013308001510d59c10026,
  0x350e6001e009bde000ba09a5a3500001486307f403c00120aead8b000008800a080059300f0248080080474b00a1548046093dc8002005f678000a0485f4000c9b145c00120808639000c48800208013eb00207480b81a64240006082225f000b88803608ad7400789936cc003e08001b108006ad0083e100300817aef00164080164384ec001808011ab28b71480180801fe1016074804208019ed000f908006080146b03dcd48048080392900848480501dd21400ac1093bc010432038c003008019b50306dc803404488c036004a94c005a249a08016e080122b0020c4808a08014cb005688815c08021af00ef10818603c30c004a0800779007c70800614a53c000a08001d300fc30806e080020b00e0248036124948003a04deec005008016a9016e4c803c019eac0030080612d003d7c8016cb9730000808007cd045b00804003a0800086,
  0x814dcb000698802e08016f70034448018080015108002a50407c5004419baac000608009f7070fd8802e080815300822c80420805d4f000618803007d598000208002e70055dc800453259c000608002ab080035f00f001001210ade4001808001df474fcc8006b1b2e0000e2753ec000a08b158d00003080601fc9b0005c080006d080064d03dc49000a080082951d1dc801414f30c00120801a03040eb883ea3797a4003414657405a608007f7365d90800c149358003c434b800032080201b124d14805408017b9002a8c807208573a10002508078080067f009020800608007b564609c80180801ee300a5c480368807d8000603c5540004082b2f70001148024080092b00c48c8018080c88f0008f48008080875b013c04800a08001b704e8b8803c08000530be050800804db4000ca05c094003002184c000608003fd08004bd00a74100360808d85006e948074080918500ae94801042309c004e08020330129f08128,
  0x8044db000344801608002e7271320806c080023b010f08802c6c03d0002a288064002e0821f3b0003c0803608053ef037b9c806064a49c0026316b2800167cdae40014080443b03c334806443a814008c0800fad038d7480c6523b880480080169327896883340cde6000300800ed50192c080de0800529018aec805c08006070173bc801e3f8ff0002e09522df00000c802a0806305006ae08048080642100cc30802a081a7d30000e480080800373027734804608001c90431a0807e0802c2300251480200804ac30094fc801c0801a9300eeec802c081a91500014c80600801039037f9c800c0800dab00a1a4806608038d50219508042506654000c080105100f6a48052043bf0007e040b6c00240800d0f32d114804216f69800b60800ac10418b484080807bc700052c84500ca066300000480ba0621f800220803d7b0164dc8006080085907e04880064e1434002a0800a750548b8805a0d72d4003e,
  0x8260400280833c5900083480c008001f79127148066080001f2d7f2080140863dc3000098801808250e700017880340800283271aa080680a1233f00001086ca05efa4002a2846e800140804adb002d408006080006514d46c80180804bf700293c807c18e04c0002102bd8001e0803a5b00134c80360805e39008ce08042af1a2c00d2057d28004e0ec494005208001750cd2a8801e08fc64007208017330c14b8805a02226c000808057d30008b4804e08003370800425008459002808daad70000788084081ce9d0001208060083190f000660805c0805623000a2880160a06e0f00000c800c0805347006f0c808005acec03040a29bc700000c81d60f7c3000060c376c0046062fe8005c01b8200070d6f680003808008ef09a5b08034a9e288000808058270040d880521fca640012033db000304662f000d818d14000ea6fddc40014401224003c,
  0x6b576800060488a400460801c8d002dc081d00294e0006608088930002ec8058064e6c002401b174004aad3558008e080005302c79c8024545ed4000208024670036a0810008021fb01866080980803aeb003e3080be080022d00f2948140080271900080c83f008b627300009480889f2ea40014a2289c00240800509092734802808012b3033f54807a0633b00030080cca30025d0805212c45c01a0575654002e080890b0005d08006080033506a824801269ad400006081b5ef0001d48114123b1c000c08eac4003e0800cfb13a098805a0afdec01b40a3c14017a08019510013088048080352d000618802c08055b7003a0080245c6048001e09856c009a08016bd00670880bc035710020a081c8df0000a4830a08000c7080023904b9a90026080fc4f002b34800a13e2280030028b78004a080038f00f0ec802e0817eaf001ea880323ac37c000c,
  0x1a25c001e080480b0138a883ea0800b570316ec820a317460003008000c5080011963b881005038f6e0006c021958013608000c10994bc8210055fbc015e08007270070408010080370704ec6080560d23d40012059db00016777c84002a03f8d00032080568f0016ac801202ba980016080013d03e39480504c6e34000c0816315001b64801eacd5e8001c021b70007e08004c101aa3c803608016cf01d0588044080089f0c418080900801877105920807606e52c032c0295e4001808021f1003e24803c1b6eec003408002770800293043b850050a9cc840036080006715760080940814699000d68814c05b1c0042c201c88004c04b93000060804a7d00aa0480382ea6e4001608050e3002d18800808032350255088022032fac00960803e41014ef88024080076d515d6080020809bb700de7c8010372f5400241186ec00b408000fb08003e5014a5500da,
  0x21bac0056025af80022080c4d3000264802c08007550362ec802408000650389bc804c0490d4003e091295b000010804e08013af001004808a06e12000060ffd5400068fd8380004445ec00014080c8f900117880061ff144001608d5a000aa080051b01392480ac0809c67001e9c801407c2c400120800fa70585c8807670be1c009e036440056ad4ec4c0414073bc4000a084f90000c04cf6800080808c17003d8880280838177000048801e08003a91348bc807a02631800166fa14c00080839ec900017c8046080003b080007f06fcc1000c080156709ba4880381b76a8002a083084d0008848016081230b000fa880120801231002f94801802fdcc0038d4f3b4005808018350011648068047b7c0028083fac00260800083569d9880d09e2e48000608003b93850ec807e0808a850004b0806c1d9b08001e08096d3000354800c,
  0x22005c008613c7f800166ec88c005a08002cf0063d8800823cb78002408007730a8530804208020fb0292348064067c8c003216b7a000040325f80008030058002a15f71c002208001b107ea50838a0800269026f7c80c2080521f000bd8807e08018f5006ba4802e08000670d8900801e04ef0c002c15c914001805011c0048ce8574000c18403c000a0208800008080233505df708054613da800100831435000078800e21e9b40024081afc500008c801e08004cf0060b8800c08001eb1f75f08012afe1b40016023160003208278b1000dc4800614b8d00010080094d1280d080620800a3d0031fc805a11f138007e23c1c400ae01de400418081297f0004b083420802e7f0531b480240b618400140565cc00160806011002130805a83f75400240931851000024805461776c000802042c0004,
  0x3de2fc000c02edd4001c080023bd6cdf4808a8f9b20009608001513ba114805a0801b6b0012c080266fd0b40004a0533c00960237c0000c0801ec1059d78801e0803bb90012548044080b91d000374801c0803b110412bc81220906153000028829e0c4b6c0068080183b0169c480221c50a800181f219800060801f39011fac800608003b341aed080b008033fd0019f08048048aa003fa08016150597cc81920800bfb009918809808018351aa84880180802921000c28800aa0a754001a080184312b4e08012080052902b25c8052034db80036843da4006e0804efb001a30801e080045d00f404801e080050911c1e88004083c8d5000210806008051c1006ed0804801e3c0007a97312c008e0f3d50000608168f1000bf480aa080051b004510803a502be4005437b2040192080079d0491d080140aa69d30000088096d630b40022080059f07dce884ec080013d1fbba08006,
  0x800665006578804208000a301c2f48010b7395400240805ba301917c801e350700023c60c60801ba08006ad009ad48018080529d012b948072080f4db000c008044429ed8000c0241a0008a0800a9717d5cc8012084bd2700018880b43142c0002201eb94007e0800ad94b6a80823c080179f0a3868803c031c9000a808614000f638e364002808014b1017e5c801a08123d9002ad08048354640006401de6800c8082d16f000068800a14ed4c00a842282c00440800649004b74800608001e7014170822259c0540294039ecc00160804285055308801e0804c010005348012080041903acc880362642ac0024078ce400020803fd304f8408028806bb000d20874f3300002480320841c8100045880349397800026026f74001648646800ae0802ce900113480de08008ad53a39080503c7f30004036009003d40d82a80012,
  0x84ccc00780801a050021e4801e0801073005490809c0803979005358803c08012cd08dd8080a83924f00024860b08004808000356352688014080ba25001e50803646a984007e08004b108d47881180800be1005c588062156394000c67e4f4009a4d20f800a808071210006d880f81408e800401b3408001408001f708272080460803ec300069c81820810e710009b082980491a00090027fc0007408b6a8004e03f6ac00c608014a117a25080720800fad001184807608001a500c72080022fed44009c085aad900008c801c080064d1eb58c8018102b3400123cb0b80048ca7c2801160800455063a248018cb7cd4024003c7940076080010f21834080924be76401f299bbd8000aad35d40014033cec00462a4110000c080484700538880ae0800fd30bfe7481d0082e04300070c804608289d5000270800c08002330109388008,
  0x84c7990001148054082987f0004bc802c080613900b03c803418f51c002c0803925002444800608534eb0000b8800408001a543be10800e080022304138c80d26f38f000060b7c5e3000004804c0800b9b012b3480140b356c0018026a4c000c0800107019a1480520805e2701c15880021fe4b4001c884ff4001e0806f0d00126080062289840024080686b00ae3c8072080011508001c902968901be01e82403a60800607009c6081e60551ac007808032ed00c87c825e3c3c78001808017d5034de88012081328f0006fc80320366d000a09dc7d000320897b4d00002c80240809c9d003044800c08000c708001df07c985002a081825f00212880060803b9b00235c802a08057b500066880160787d400300805fe700d584800810f4ec00a2080077300584880120a04e4003608004ff0a5ef880fa08008e90027cc834a073100024c5bab4800de0cb7040136c4efc0004a46ca8c0028,
  0xd7128003c08007610143908166080011905ad5c8008080cd9300166480040822e3b000714806c07103400201dd2d400480c4cf400a664aa7800080850abf0000588028107238001e10a1b4002c080031d009cc4803c08002a1075ac4804808145df00029c81722afe8801340800c6100391080160803a5b00228c818e08558fb000068838e1cc0a402ae068990000c08003a101c9a8800408003a938c6d0801808000c70147c0801e080bc8f00015c8006285be800800800f250b21488012077aec00160379080084025fe00074080016105d5988030577c7800460803afd0114fc800e06f550004608094c3001fec804408006fb04108c803c0800f430706ac803601f228007c05a240002a372864002008003b3240c1480060801ddb03abe080fc0802141000ed8804608e89ed00003c8116080022dce93308426080c6f1001b1c83ac080001f08003fb11ac9d00500568240004,
  0x800137791ba48060080119b05dbdc800e0285f80010333fa8006e083d2d70001dc80281abadc00985d6614003430f5c4007a051610004608002930e3f04800808017770132c480940804c7f000564803208001fd015338808a06817c00345fb914005a109c0800aa0805ca701e2e48750084ac0f0001b4804e2f6188000a8819f4001e08006530788e8800e0801aab1240fc803649de100052080014b3f3d74800c08033a10035c480c608215f5000078803c08000a3080024115da11002a828f6c00200800d1301130c807e7012000022080692900141c80c62201d000125c5224002a037f680030ad3748001208005fb0045e480180815f8500186c801408107150002b4807e02bc6000be059334001e0818829001038801408000df08006ad021801008e08005bf003f84806608001fd03b74882ea080c9790014e4817e080150b0da3b880300657d8000608036af00041482ba,
  0x17cd48000e0d8a3400060e894000782e40f0000a84fabc00320800acf001bf8808a04acec0136080046900ad8883d42ed11002700811f33000170802e08559c00860abc080010dcc338000e084f24100004c801e080007f02a0708102194eac000a08007eb23b428804e08036f7004374800e22dfe000340800eed00166880067364dc000801bf6400160800a99acdaf0801408bf8c70000288070165018002a14c60400061a8038005a080a511001a7c8044080062f08cf448024050d04003a69ec10006e07111c00640b1e6400662089e0006c08457330001c8802473ad000024080204d0007388030273d0800260842aa5000154802808006d304f434804408002f91333f484bc0805f7b00067c827a8cf4a800180815f230010c880060803fd30003e4801208042f1004ab8807810d4d8000208027e30021c48058,
  0x802f05018304801668e2300006081059d004ca480320803d97004ba0807005808000080800c8300a0f08016810abc00060803bd7061e4880aa0c07b4002a08482b1000050808a15e6b4001e080085f0304c080040a258800300800e9504e7c8803c25ab2000140db3f8001e08003a9138814801208013d9003aa880700aec1800185f125800140d0220004c0802417012b88807208013df00135c80420e64600072784a6400e417121c05348b26fc01fe6fe4f00038081aaad0000a0806c1ffd98002e80ee840026ac2520004c0800599088c388002a31a74001e0887f1100002880cc02c390003089be7000664cc48c0030cdeb6c004eaaecb8002808006fb0b0ec8805020a328000408000f1070110801a08105050000dc801c88b984003608002874c41788020668c48000608045130060f48082,
  0x6581400f8081a0c500037480e20543000122083010900075481aa0808d0d00c2a8804e2cf7640052080011b8c38c8818e08002b336181c801c05c1fc00261b18c80018081244f003ba8801c08010bb0776a08014080003d04f588801c080dd39000cc0805c08002cf111778809605b32400940800065681024807a0809ba1006f40819c021d9801f40877d6b000020803a121e0c00c6080003d08001670523e100200800ab50083e0807602df9c000c4cf734001e080aa6b000960801e3e59a4000e080013308001610901d90088080025701e168801e0800fe9003a5c80aa157a4800280806a7b0029b8802c46b980004c0802f57001c98804e032cc401be0800b3f0584f0802e152f340032b11ed00048238d80001008001cf1001a0802c0804645002b28800c0202f0000a082d7730005f48024080416b004c2c8068087baa500003480ea0887bb10000d085b808012971a0480815c080013d08005d500fc590066,
  0x24fb0006a08000617cd904801209ad2800600803a6d0023888012026b4400080c1264001c0882bbf000054800c08034af007fbc803601af580146086199900008c80360800c07005b30805812c7e0002a0802051007e0c802c030fdc00220800c410d68f081280a3960002a078b2c007c15c0b4003807f6fc00340804e1900522c8030184e6c004e080006b36d98080f20802e0700e8e4800a080166903e6e8809003613801b26df4740360085474003408046a900df1480960800751172a7080060800f7f015144803208002510242c0801e060f7c001c9d5ce4002c03efcc0226083801b0007688006080cc43005c7c80b02eda94001808020c3110cbc802e08039af035df0807408025f700e3a8803a0e871c001a06c62000581942b0000603ee440122c1696001420804801000ce481ec08005cb00717c80240802cb706d89c8024,
  0x80444500034c80160238c800080800bf50c56f88066c3de040078081b415000f1c80f610879000960800a9918766c8004080121f0112d4806c080141b00206480424816800078a7a0f0000c268c98001803b1a8006c0802d1f00ef70804ea92cfc00720803865015b7080b402db580050a52e58000491506003569ed5fc0286080483d03d3688032080044300c2cc80ea680410002e0801df507d7cc807408005d100b12c8006081da7d0000a0806448136800480505980128163178002408019450b13d0803a080334700186c803056d5c4002c08012cd1a6ad480460801a0301ba3880125963dc000208087bb0003b080ae0803f670012a4801601b37800140e34e0003008038dd000a4080100801b370011a0803203733c00360d1c30000c086e0fb00002880288c011800180801e070020b880ce505d5c076e01e2c00048,
  0x80a6ab00477c803c08004fd006b9481ca03c80800600801b4f049a68805e080111530d71c802a080013908003ad031f39010e0833e990001a48020081cf5b0000a48142046e4802f643120c01d20801bc500094880203b0a88001c080013d08002e7031e01000602139c003c080187d000a448024049b24000c08001990094bc80de0800305652ce080504ef4c00018080055d007f9080401a92b0001203870c003288c778001e266ca400640801247001824801808009350054b480380801ddb0301c4801e4293e80070080038bb05ea880263ed154022608001af080024b02e591001e080c49d0003848002c766d000c008024b50012d0801c083e7610000a880020e7f4c00961fbba800540801da507da2084c80805d19000b5080a6073824001e058f38004208769c00d20800e9b004c20802c082e37b0000b8807c081eb150003f0800202831c001c080240500075c800c1743cc0044,
  0xff514000a080009763768080121b8cf40002283c7800122ccf9c001e69a9e80072080094321845c804808e3951000034816e0977b3f00002880c008029c303bb48806c080058f0045b0815408010a305791881c2080393d0033cc82c008001e7080045d020145002e0804fd9002f588072080099b00e334801e0255d80054080151109b88080381c7e7000604ca950003c0557f8009408009e30093f0812608007ed027fe480260800ae708897880180805a7701e518801e362d4401180800517005cf480860dd290002a0802e850011e480280800067080018509c0cd403208005a7003f988052093e10300000c801a059e1000480809b9500050080c008229810000808078021e9005080800277008e808102080319f00c54c808c080189d042a2480a208005170262a0801608000970c1bcc80a80c321c002c0800fa109758c800401de44003c055524002008002cf3958dc801e08f6ddb000050803602221c0010,
  0x6bea8009a08701690000848054080750700045c803008000d301235480300803b7b0010ec802c0d73a4008208001bb0164a0806e0525a401b402f40c008c42c69400722dd3a00034080069d054f18804408023dd0036d0813c08038350006a8802a0800097080017b0be3d503f6382e7801a40800679002430804a080d01f000854800408023450e9f4c801a0885c9f0000208052080010d0265d4802c979dbc0030080060d00d864806a080811d005850801a0862e400d00874a4006008172e700015c80ae080397d00c3c0806208009f5145e4c806c080311901a684800c080095f003c14801e08001910beff0801e4c435c001222355000063c352c005413b4dc001006308403da08016ed005bb880540800527579bc0800408d0de1000048804a0808015003464803a08040bd015630811a0800acf1cba8c8030088477300003c80325c6f9800181316a800180802ab9000ba88022180e640080,
  0x803bb700289880249510f00050356dd0005408010a500356880a807bc8800760800295a7270480120802e97067f38800620f5a4003008013eb3a680c803e08dda00004a025e80018080062b0141a880d208024cb00cd4480260800359005ca880a88881d80004129ea0005a0813987000e34806021471c000c586074003019157400d20b2cb001680b8680007a08007c90021ac80c00800bb909ef4480f601e760001802eff0029208035ef062dcc801e082ff650002d0807808014590088e08062080334100098c800c1808bc01ba080030501dbb080562b4d4400040841a0d0000e4800c073ddc006e05fa98005e08052730231e480ce08287c90000b080ae080570102bc04823e080049d0082f880a2080a42300054c818208018e50cc65080360800dfd4b23fc8060080028100d99480f409fd1b300000c800e0a1f0000ac0803029045588803c0804625044f70802c,
  0x8032090154ec80200800679017c2c803a080015d0623708020663790000423248800661f3f74002cbf266c00180875f9d00003480180cd98ff00000480600821fa90006d48016305fe80032094d3a1000014803c0800ec301b38c803408001bb1869e4804808002b3097bcc848e08635170000288520080015b5093e8801a0800cbb00569c80165ba748000e030814003006c064008208000970900a8803852700800280c14e800960803e81000bdc800e080c4f70001a0803008001f301ce8080160800b291f48748042679bf0004206a854000e0800a75045170806a08b657900002480620804177005ee880700258a80030080cff70036a8802677e69c00220bbab8006c080046300e310803e097274046808001b71ec3c4835a0801a8720dd70801e080259f00547480280800277745eb4802608000c1080010d16ca490052114edc012e17aaa800520802a8909663c801408b93c000a,
  0xab1c8c000e9eb0e8002e081fe3b00063c801e03ed30001a34d1ec00100802d89027024801e09e340005a08013df001cd4802c080085904ac9c803008014a10039f480f00a2aac02c401d5c4037e042f1000a025f5f0001408038c9000f58800a08025d900474c803003a7c4004471b90c005a02ae180210c55ee801000ae018004e080181d003dec803e2eb8e0000408007e1005a48800e0b4b0c0012096c54f000028801608017b300366c80140273340010080074f0fe814801e7f3f98003673307400b008001c100ceec814e22134001d4036ee80444096307f0000308012049ee4000208022b7000b0880d00828cc3000348800208005f3016d0c800a0804f6d01ff508020080087114501080180802b9700224080100800481003720821078738000300a7b20002c6403b8005a080033705c69c802e08005173f7c08802a,
  0x3f1bc00180f8d84001e08000e30139f8802402b800001408010a3001bb880286a6518008c03a67000182738c000300801085040f6080a8080052701d05080104fe510022e0c488401c20800e6b005970832a0800955138a2c8002080e2750006e8806c08f49ff000020801e0ca9e690000048024156b9c003c07a584001e0a8aa8005217cd0c00020801df908be80801c08087c7000438805c0800397080040f018ef1001008001fd0800293016e3100c2082034500076480160800b9b004a408060080007108000bf3c000100440acdfb5000008800c081542b00302080f00a708002887d41d001002071b000504e7850001840b2200010080478900c180804e0406bc0032168680005204c58400a80438fc004808c207500006c81a0080074b0046b482086afcd40048080015b020e5c804e080224f0ef880808c081d219000118803602e97c001e0349c0005e,
  0x27bdc004e20a75000480f01e0009608000710203dc805c52526c005208002b30768788164080076110a1d081de080226700dd94832a0d13400014478b68007c4e44a0006c82def80086074cbc003a08005270108a8802612a55c010809d7bd700001c80721e42f8000c0800bcb003f7080540609080046080016f0a6bfc804a7fca6800420800dff031364802e446f88000206a12400fa080119b140670800c3611880032080283d07def480185a093400f608031db000d5880a0081683d000c18803608046df00ba9c807a080015b0800175197379000c06e98000240802d6503f2988054083157d0001d0824a3bf45400a4030c2c04080800d550024c481680674ec00be086f3950000a8801a080735b00035c8022080007f080023905982100d8ad4990003c08007ed4288f8802a080c3d3006bf4801a0800515005330802e0a0b69d00000c802c1784e40064,
  0x8982b100008080100442e0009094cd400204277c38032008002f9080033701368900540a73ea1000010802a08922400040801d8903da34800e02f498002a0803143008f0c800a087b0b50000f0804e0a0ac40144080ac5b005cf480086b024c00460800905372b708030080872f009f30802c3f4da8004c06426000140800aab2f6428800c084ef35000320809a081a885000414802c0835a7300007c801e20b0b80006ac02a4001c0801da70009fc803003663c00200806fd70023e48138080038f911084851c40f55c0288603ed4002808003350ffd5c800cdce1d4000226ef9000120a66fc0030080110b00562c801619e660004802b9500054080075548f228801408002a101dd40806a08001334a49fc800657972000481000007c4e03080068b43dc00060803ad5006fa880380808df70005c880464fe96c000e080a93100836080581218f00012,
  0xa3609c0022bf2410033e0268dc003c0579ec005e080002f0a0e00c176080b7ef000344808a08007730a1e0082e67aad2c002a0800097035a60804a3f2fe400c0080008b10c124801c08013c31e1fec800208001611297108106092b7400140a8a94000665ad3000ca080c9af00012c802c040f34001c0800b1100195c8030100002b12f084802a081275b001ff880620614cc0046081930900043880200800e7537dd38815020b588005ab5069c01da3bb5e0016808007cf00a250803a049f5c00f0080749b001284802608005f30800745003951004628c01401ee02507801ec08004690b1e3080060821bc30004c480460832149000078803c27f420000e0e18e4001011862c00780808a4000c0315b400063f0090009008000e3080010d182551009608005ab2c754c8012080004708003131def2100b40803b2d0119b8806c08000e508005090128a1000c0800359008e088044,
  0x85bd4006407500c0008127034002e0800125010560800c080004907ce488054099ba000301f08000032063e140028735e6400060f3e40000608007c301542c80140b00e400540800dd31987348040081241b0013a480122d03c000680816f51000130802808024f50136208018021e10000608264a90001d4806208027a70b94a08030080015b022c4080c6493664010031ab5c0344080047f02e96483ac150aa4005408004fd072774804e080001d202b9080f6b9c9dc0050080676f000bb48022080201b0516c080240800d3f5f569880063938940024024324002a0802c0f06ab90806e0801105145d54801208004091e1270800c444578004208defb9000034800602e9180042080024b045b3c803605fc78003008021f5003628801004aa48001e047b2c002408e29a300005480bc5b0f4c006608044bd020f508004085578007a,
  0x80010708001a50275ad00a80800ed117061c8026085a529000190803009a8ff90000108034061b48002008020e30a8418800c0520f0001e086806900004c805e0d6de8003e01a2ac003002108c005422e634003a0801d99001fe08008155f50000c2a45b8000a08002dd034cec80a4034dbc005e08119ed0037e0807ab14a2c010e080003d09db7080408fd390019a0800c25140f9c820e0800043046500812e0806e29001a148028080026b0542c4805608006a10198888142080010702e82481a40802abb01c14c800c08008bd0023ac801416bf8c0024085687500002c804212979000120800c0b00129480e80412a400080802d430028fc80520821db7000d08803208045a300b08c8072080103d0048a0800c081949f0006b88004d61040004e080c5c3001f4480500830d7f000704802e04f06800060804d5100fa2c8026080563f00d330800c1166f801aa05d32c05580213440330,
  0x2cd1c0083e08005d538c82c800e080259f0009f880d6084424f0003b4800e08f34d3000020800a0802ea30433d4801202cda8003c080015b0267f0804402175800240372200006b748dc004e080535d0044a880ac08208970005a0801e0800d1f0066e48002080ba0001608001d300b22c80120801f01023f70801a0815db70002748016080319f004fb080180806b89009fc0805a080024b00dbcc82ca1c6e1801b80800c2f005d08818a0935dc300002482045c63ac0014514f940142083b2d90003c080660800137090edc802a080010101a6a0803c080277701ba68802639fe3c0048713a34001e08011ef0105d0801008008ef203af0803008138470005d0801a0752b400300c4b14001e072a40005298d27c0026080110b03c310801e17d8fc00306b1dcc007c080c3650009b48042028cf80108bebd6800fe0579dc03ca03d9f800680800757037948817e,
  0x800ce300930083a808013f329e5f080200808861002ab08024a91f48003c0803ffd033530802e16a93400440af15c000c083dd2d000214801201bd30009c080326f00f238808404cdb00094080214907c458802a080139100102c80cc262b3c0068080597500040481ce084c4170000508022020ba400560766600034080438b0374b8803e080014b03b38c80ea0a794e70000088006752624002208000c701f18880c0174558009808063c5000b78853a080035f06dbdc80820800455c8415080540803d1f00991880121dc094000c08012792420c480683da32c004cd5597c0026031b68001602e95c001206904800620837a3500006480040800745024da48026080114700ecf08058080038f03b1008018022530003c26a648003628f164000c65960400540801609016aac802c05dfa400060bf0f8001ed7296c0112080011505b81880d4,
  0x801c4f0a6dc4800e0800b6502e700804cb58b28005008001854a8418810e1f714c02b04bbb2c001a080e6ab0021c8811e081967b0000b48066560bb0019a08298610002548120080124700dcdc8016081c5130016b0803c080631700457880200e17d8000483b830006e0abddc002e26d46800c20801b470f21c4808e08707410000788030087b83f000048801e08001b115ef34801808004810a2b1c8020080663b001f648028080100f0f132c806e0803bf5011660812008009c70123a0814a7a295404d808580c003c0800409151194801208007eb3fc78080200359c00006080006d08001a304453d0016080065b10a388802a080181300ca2c810a0809c97000260806a21b5bc001a0464d800340801433000c908030080020b01fd10801e08008f9003cb4801408d11c0040080071f01f65c8012031e1800080808f150003e8818612acb400040800bcb00de24801a0801ead067bb0805a0814f8100305c805e,
  0x2623e000200805b2b00032080400f95a00008022c70004808000c701fa00801227a64c002ab7d0580022022b9c00c20823a9d0001c0806c01dc180048026558022632100c053a19a4d800121b828c0036081d0810010c88014080055d2809a0800c16b4b80060a53cc8007260aa3c005808ad58b000024804e082cf170003488044537f1000720800dd5001da48006120be0006008cb28100002080180efd50002208009ad07f764803835fdac004c1b4bb4006e02df6800405189b80060093fc0d00001880080813b2f002a688048080730d0040b8802e0803023004524837e79cfb000aa0200fc00180802cad074794803607a060002a080178d00172c8024084e1e50003ac804802353401f007fdac000201bc1000042a6a080006080099b0f8cdc803e12c980006c0801bbf0b15a88046,
  0x80b1bf002974801014d1ec008a080a553009b888006cfdbfc0024060144001e0503e8006e08094c30006048004036e4c0018085a61f00024c805003649c00ca4148d001d0daf810003603b3fc00540806a2b0018348012021e08000a080020b01bb34802c08002bd2a38e4804e08004bd003190804c09f586b00001880247a9b5000ae03dd0400ec2d460c000405360400382965dc001c087a440006cd00e001380801223000ff0876e083d693000054801e08038b703454880441fcbb0002a0819111000de4802a06b338001808002cf0296788066080004728b5cc8028590b1400360849a8f00045080261b3ff4000c01fc5400240802a830011e4803aa556d0002008008e10221508028038b800012b0742c001a4ced1800106d4958004a0801c090198dc803c08008331be87c808297225800cc,
  0x90f960039e0801c8b0a924480820841fe70001208024080f08f00124880bc4a9da001ae080201b00863480ba08f824f00003082a8080def50005c080640983580006080151f04383c801207ddd80006080120d0451a4805630d630005a08052ab0006f480044df6dc00620803fcd008030801003ced0002c088178001e0809b27000ddc801202b6d8001c080110b252c008068336190001e02835400b206ff90033604542c01741745ac0050080009d1a168c8030080ed6b00235c807e33ee400138080063d3119b080c012e29000a604abd4000c08057890047f4802009c7cc000c0816d400220f837000b603c85c006608031c7098ba8801008066d1000a38800c080008b378660800e0801777012cac800408002d708003730113c5000c0800ce302871c8062098a63d000020801675bc64037a080029501e8c08388968df0008c2bfee8001e,
  0x5b4eb400160844e0001808692f900009080800804109004550808e1bb4b4003608051b9008c58803206dabc00109772ec002608019c70711f88076290874006608006a108fee0806e3a976c01e604fb88016008001191a065880480800d87052458804e01f98c0044088983f000034811a089668900005080521333d404748a3e04003201dd20006608020890b82ac80540f2504005214683800668ccbec0098080103f0020ec80220800223009708802a761754002008085db0003748010090d08f000024800e08019ab15ced8801c856ec0000c463c080006448074004201d5f8002408000470800265067891005c080c77f001688802e1446cc000608001990654908072080946d001704800608002ef4929c08014080c1c300023880b20800c61003144800c380cc40014080b3e3000afc809a0aa940000e082709b0006c4803010000357abf0c80b2,
  0x405cc003202baf00082081e0970000fc806008000c501e564800e02c810004008003ad02541080141c0d3800220805e2100333c800803fd7c001ed62c9800ca0800fe9000f9c81ce08003a1075b28811408048550092408044080c81d002db8819611573402040832c5f000654801e08001df00dbd8822e0349bc002c08013eb081004801c95b9ec001408004b1004b8c803002a1940084380eb40094080280d00354c8032034c40002a5b348400ac05e91400266150f8003c03d8100070080040f92283080020802e9307ee0c80ba080038b063178802a01febc003c0801b91004a54802a0863f5500009880d6353ebc002a080201d0aefd880500c9298044e3934a400084995bc004808077b90003bc8076488eb0000e8fa314011841778c029c0eb2640030127a8c00040ccfcc00060806c5b01b0a88026,
  0xb7bfe3000004804008001eb6b418c80020800f5305b820814a080147500667c805e0802af1010c5080ae08002a100e6f48044080269f079c8480540e3cb400361375e800de23c6fc005e32f760000808d9ac3000070801c080023993f37880800801855013b888034028050005a50d6240054080766f001c2c803808c254f000014801e02181800a8b7b9f8013c0800047113220801a0801d390111348078080006d0c88fc802a087b9130000e880d0080074b00697880440d25800078080d9a90001708024080065305da28805e05a0cc0098080391d0188bc808e0800067041f40823c08043b50011388024080141b0c00808054282d480028094569d000018800e38089400180856e400300664f40076502bf000661e1464000203b4e0001e081816d0004648664149c34001a08151b500341880640800599464b208038333d3000e80802803001020800220b4540064,
  0x464764024c080055d2fb5f4803a01c278005a33462c005a08002cf4f899080020800059c0109c806435493c0192b32f200042080065b2434d48194080098f00859c8004080013302e14c801408003a100d694803c08035bd0040e4804065823c016e022e3000544182a80026080035bb90474807011c3c4007a0815bff000338808a080134900100c80dc725f6403806eb99400a208000fb080012528a70900280807f8d0074b88020080b5fd008fc8804e08004a30ed79c808e080170f115110805608f11c003608020c30196288006780e3c004c0663840042956190000c5fad68011a098d16f00000c80cc0a55ac004808028ed099bc4806e080032b2f3c80805a23fb540018030274001c08001330182c480fc2491ec03c608007db041fa081260806719000b3480742d501400786b6b9c001236cb68002a02ecfc000c41a10c0024,
  0x8032e900075c80fe0a39ec7000010800a0800b03121b6c802c02433400de08004eb006cb8800608002f94a070481720800e5d07951880120803ad5012c54801e08018d10c92b8801a,
]

theorem S0 : RSFrame.seg 52999946000000 52999946997370 0x410400000110500114000114100000414410014410104104000000110004010104514400544154545114555155501545515555114555145114554545155444011145104155515155555145550555545545155555145144145555551551145505555551145055155155455145545555144555554555545455514514154555555555555555555555555545554555545155545155555115551545155555544515555555545555515115555555555554555555455154515555555555515555555555555555555545555115155551555555555555555545555555555555555555515515555555555555555555555555555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555515545555555555544555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999945991808 0x0 D0 7605 = true := by decide +kernel

theorem F : RSFrame.finOK 52999946000000 52999947000000 52999946997370 0x410400000110500114000114100000414410014410104104000000110004010104514400544154545114555155501545515555114555145114554545155444011145104155515155555145550555545545155555145144145555551551145505555551145055155155455145545555144555554555545455514514154555555555555555555555555545554555545155545155555115551545155555544515555555545555515115555555555554555555455154515555555555515555555555555555555545555115155551555555555555555545555555555555555555515515555555555555555555555555555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555515545555555555544555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999946 * 1000000 ≤ n → n < 52999947 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999946000000 52999945991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999946 <= b) (hhi : b < 52999947) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999946 52999947 RSData.cov b hb hlo hhi
