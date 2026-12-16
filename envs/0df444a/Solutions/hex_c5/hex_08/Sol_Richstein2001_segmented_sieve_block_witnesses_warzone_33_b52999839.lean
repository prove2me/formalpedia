-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999839
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:06:41.345549+00:00
-- url     : https://prove2.me/submissions/8ffb8f8e-89c6-401d-b230-1b68ac4c2418

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999839. Every even n in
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
  0x8005f301e974803a02c658007e0815a5b0000cc804401e1940046231f48001e0881c8500015c802001cb1c00280e0d2400ae080f38b00042080c008016970140a08084080125f0ea10880f6080014b08004bd00ce4d027008014452364848014022b040012080014b02864080c08721400006ce1bbc000408005113314dc8042051cd800685ec0d8002a1d9b340022083071b0000c08074080657d00aec882da0806f610007a4825808085c0056080177b0012e880120803db500363480280804f07000804806813abcc002e0800455b51b688006080281b0361a480923e9d88008202835c00122dd41000540801cb509d2488044080004908003131cd0e1001c0802b7b0013f88056080275500100c80367786f000360802c230aaa7c800c099644002208083690015d880f608004cd02321480a8abd374003c38346c000208018fd0a8b9080cc041798003c080bacb00af409624,
  0x800af108d03c8006039408000e0395240064080477100de24803e08000e508008f9010fb900040805597002910802408001f7009678802a08011d1027324802608007511bc8a8804608008ef7c0d94806608001a36efc708006082baf500008480740c796c007c08083ed004764806e0248f8000a0801d75001ca4805460396c032c796f84005e0800529036f48801808019b109844881aa080015b0257dc805a082839f0000c0820c0800199051128804808000ef0800277035799003024f2c8001c08000c78e8000802a0fefac00740800b9b003314800ca9999400ae247310004607ec5400440a27fc003a0800f95149088805a3000fc01042c261c046806f3d400161b1a70005405f958003209845c700001c80600805c75009d6c807008021b300d82480389a206400220842f3d000090807a080058f1466fc80ae080e609002de0823e167244012e2dcef8005e0b52e40020,
  0x80052f009b7c800c4e6024003208006473074d8807208024df01e944806a0801bef02df0080120a07340086178f70001e080587b000b44800c18a49c00b805e1c4002a080364f0551b8823008000b50800301030549000408178e70001b0852e0808d910001a480260225e800180810979002978804e0800083026854802a1bdda800600d1a6800647c32000038080005305c110803608009c7001dfc80460d0398002a053e44000c0805c4d0152dc80bc11ec0c00040cb07c003008054df01ae74807808042070037bc808c0838edf0000448088080028706909c808c0802a6b004fcc81740800c9500196480300808b0900b9e480040800a7b00ed0c803e081208b0002908040c38c70008407d20800300737e80024080432500042080aece8b6c0068080020900cf8c856a355ae000ac05e8a800680ab189f000008803c165680001808095b90008f0800a0813847000114803c,
  0x814c1d000da8802a2e892c00280801229379a64801866b87400320b91d000de026aac000a147c600002085c2190000c48100347cdc07020800443040a5880242282700038cd0a60002e0282e4000c041c04000c112014000e08078e5000268800608000e90236bc80421000035352208806c080909b00851082320800025080028320934d00360800745037a4080560800f531c2eec800c022ab4004e080db1d000e60800a0800347aa588480021abb58002408002410db8008010049560001208112f9003504803e3997400018080715f00493080ca88971c003e0805eb700e90081c00800185056b80804808043cf0554d087c2080132d00375c800204dc380016080107901fee4801208002bd014a78800e08055a90002a48036080ac4f000bf080180219e00066080010f52a354801ed134e8000609b9240012cc78e8001e44ec6c00c408280970002c48018,
  0xa333a100000c819a02a1a802a609a53400100805bfd009744802003c3ac000a08247f10009d8808401b69001c40809c2b002a9881bc1fc310003608032cb0014d4801c02e6440008082efaf00005c807008002410245f480660800ce300b250800c0800a8500cc18805a71b55400300442ec0006051378000608086a70009fc8068080095f93d20480401035e4003e081066d00034080be08103ed0027fc80082e53d400a6080558500abd880020804b8502ec0c8084081669f000d4c820808002930083ac80140821e8d0002cc802808012310076ec822e08070190024188036084f58900009c80060800059a15e00802a20a714000c1b74dc022432e3240148080041b05a12c80085ca7ac000c5a9c0400280a66bc0014080050911308c817a0800ec300990880245af4a000d808051df01d15080ee082d59300017480140854a5700002c8136080637d000540800601d8ec0026,
  0x80132d025fb4805821933c066201c2e000241263f800b203c6fc002a05e560005a61137c0020080ded7004ba480066f07a0000a32886c000255aac8009a08002933da28c8030080610f009e648024080953900063c8054023f34001e8a2a48000c021630002c0803bcb03101881ea1c059c01d60843f3900014880c008030c700377880283cab1800480322380132080bbf7000bc480180800397008e148062080089b005320800a08008f961f9a48020cdcdd4007608001670cdaa080a8073ad0005c1cb718000a01f824011a4a74b000800800a810aac3081ea080004f04bfb4800c080071f054b04800601be580024080012538ce508014dd2e38001c082becd000210803e08005e703f884801c0800e7508088c8006080072700f93080c2080035500f94480ba1ba1f800166b1b4c000e03379000041f3bd8007e,
  0x47124001e08002dd10e810804208aaba3000024803802c4d4004e084de3700008080700806493002ee0802a088ecc0078080010fcbb824802a080020900d2188006560e8c0014080570701aeb480d00801d210016a480ae085a28004e0803079087a8c816a08002e70069b88010081816d0005e88018080187f0f00d8802a08009ef800d2480620a8a000006021724002a080102b0ad2a080345cafd8003e02cadc008a0810b8b000298832a0805abb00171484d40e52ac0016acff80000c08012230017b880060473640050080028101a5e4800427ff84001e29a438001a080145904e3648024082e16b00029c8012080083f007268801008004bd04600880500800f9506f87880b808103cd0011b88002044d440004080678101bdd4807e084367300006080240855c6d0003488012055eb400360802f4100085880b44467600002080501b01993c80cc303794004601f30801b2,
  0x1c86c001a0800ab5032738801008014590016f8800208009fd001db4800c08007cd008554803c3dbc04002403b27c001c081842b000e948036100002b81583880080942dcb000028807c0b4060005608005ad00733c80a20803a1500cd1082261d661c0008235384001e6eb3d80004080109d002f7080c65182d4006e064238001c080518f0002d080c008018f506c69081640dfda8016c081fb0b0007b08254107a380024026f60004001d5e0006608004bd0bef14802c080050b007fb480122642c80058080003b08000bf33349900361b3d8c001a080ef9b001a18805808003f50118388188080077901772880b25ec38c00fe080065300c5d88030dc75a80022097cbc00ba91f05000261c9ffc0066083490d00057880820800035813a44803e0800f535d42088006080055100d43c802a01f88800282fe6080482207c9400183d3f1c0064,
  0x6588a001140800061080015b89b04900300209f80006081d30b00007c80720803745000658800c0476300036080058100829c803c2584fc001e08004c700e7b0801e0c6e787000004801e05fdb80036088ad210000ac8024080682d0102a4803002c5ac0096080dc7b00042880d00801e49061ff881c208007c3029874800208006a3003530801235474c003608001b102ce40803a080657d001494801408025cf06f9ac806a080046908007790035110014080004312a988800c0800329007490802a0814f5d00034c8006082ebd9000a30807c08000670bf808800606759c000e080632f001430805808033ad0050a080320817d730001048052080016100a2d880080800a610020a8802a42f28c00480800bfb1164d4808a8d1190030a08005bf01fa048566923b90005207746c00360804ec10029a0803e17a5d4001c08049e70039cc8036080002f08000fb9729c1008a68a7a400b4080c6eb004a4c803e01a488000a080010701a3dc809c,
  0x81fa0300083480bc083d9a3000094816c0800653032f34803e04a88800220801e0700dac4800208014b10154a0800a2c9304002c0801345001e74800608ebe8000a080ba1700056481b00802eb7002c64830205bf700024029f08003c02aef0005415ea08008e7bbfdc0042082960b00034880ae02ffdc003801b54401e0d3561c016608004090041d0803809c260009a0809ba70005ac803e14c53000120800d2b2ccdd4800c048cc4004003be2c003056b3d40002472910000a080a65d0089c4804a13c618001005f8c8004a02f384009a08000e903564080c8080014b00e9f080e80800b1b547f2082d008000df0a0a40804205e16400fc0806785012384804208005110054c0801e0294e4001408005c9139ec4806408005e79b84c481ec0800f43002904815c315bf4003e371f68002804c518000c080222b0007e08020,
  0x21c900114096288006003cd98000e08000c505f02c800608005d5385540805a09646b3000014800a086d603000078804415079000103e5d70001a0802fed07a9548046c5b4d004280425c00112170db4000e080e1c1000100802a18088c011e03dd1001fe0c81540002022cd000280c0420014a7011b40008080166d012584801e4e9440001c3bcda800680656d8001608071ad01077c80361ff32000d40801d95012868801e06665c000c080017f00e5cc805208550000e03a50400010038ee000261ac024003c24a5dc002a01e878011e0800b5d00551480f80f3be400d2087630f00014882861451ac01a0080009d5cdf64801e080052f34d4b08046080c5a7002db4804a0800683110b9080400329d0010e114e94005608002f9080064900b3f90022080048b06b2bc801a050a10002e,
  0x417d8c017008005b303b14c806008c82c7000034802e0800059109848802a08014e703828c800807349c001e080074b13dd28801e08019fd000d34803008daed300007480160800ae7024090801403086800ae0806e8100020c8460080155f01767c81fa63b618000c08008512914c08012040484001608005d131f8f080840806d6100595880f808020c5000a188016083e7d90002348126022800003c08001676a26a8800c080374901635080020804061004504800c0deeec001c2ff34c003c0823171000084806e0801ad70149a88028080035b3a474880b008084f700b968800c0803f7900140080dc08009f5005208802008465e30003f881f00810795003df880543cd0800026080c6cb00206c805a080018d08004b10278810036082a5a10001fc8198080160f00b86c82260808f1d01345880ec0801cf301084080604dba0000ee0809247010cec809812769c0006080042701cd18807027c2580012094b9c004408004cf01bb2c8046,
  0x4dbe7407d412119c002a054ae80028341388002c0bb5a0002808006f70024f08038160420001008012b901338080440249b8000420c43000060800a75002934805a0809257000990800c0800ed54c92a8803008b4d6d00001880501b5e8800040800aab015d5080080800d1f39d00080221e192c00c63110d000500800c910037908010061ef000780cb8800024080223900385880080808405013b588028080142f0031c880060d01ac00180353dc001a039368000a0801645000eac80ce080358d0056c8812020b8f8004c08004a30037e080c805261000ac36ea48006c0800f4d0424e085b80813a8f00165080c009a710007e0501cc0048055c5c0020080008b01ab4c802e0e5c680014080015b00b860801c118bd8000208aaac00301d57ec00540a5374004266ab280024080189d005030802e,
  0x8a69c00a205d30001701ec9e0000c0803c6b000f688016070ee400300800a9f1771d4805c0800f47002914800a0800101091e3080242dbec80002080202d000f1c801c25ae2c004aaf6eb8001c1d2920003cdbece8007a91154c001c083191f0006fc8078080fa510002f4815e08040250383f081a2021ffc00e01f9a44019608001c902fee080860346e400760805d31012858817408000c704c50080ec26955800a8ac03a800d8057808008808063430075a880080acef800880596e8002608a6bb500007c805a08029bf00bf08804c4aaa20004808000a7034530800c08000b5169848801a2e5344000c08a951300008c803a08003a920da98802a0800551294e4c8020081036d001fb48016087798006208019c7000bb4808208003df3ebb9080080a6220001e08006c5102a34801e055bb800960202c4014e080025f0356a0800e,
  0x29844010e0bc850001202febc00246c5f4c00360802479001f98808008061b501335880360800e87079ea48120817c940034027f3c0038080642700053c80280830f8f0001a4803c69f03c012208010a502a96883ba08011390131bc801e080010105e468803a08113330002ac803008002dd005ba480200804ce1000ddc8190207c3c011002674c003a01d25000562b7714002e142cf8007808000650a5648800e0800a8b0028fc80223f5cb800c0052038008a082bd0f0005c480083f569c005a41d520008a2e537c0046072540000c0801aad08a048805a02b50c00b636f908000c0801069001cf085e0080052900b010800e01c8ec0010049d4c002c081293b000134801e080258d001c60810e080057708005d10063bd006008056b1001ec480060805bb10013588058045af8001a16dd1c005208005112d04b0805a7922dc003c,
  0x80c4550020b8802a2b94040018c2f16c009c9b9c040072080033b77d8b8802608002c500b4d4802a1108180064080006b1290908006048684002650c668000a38ec8c004a0800191026a1080ba08220c300007c80e8080013380172c81221a5d380004080083f3a84e0802c08000bf0ba808800a0800dff01ef9c80f2080018565d650814e02f25c013e086a361000228827c01e9c00018033ff000140800b89004618808e080ae23000804806e08004430192b0804602e80c001408d854006c088cf3300007c802e080775d001d2880a4b27bc00024080fc9b001a78802e06cc6c00d8180f9c001e0801343006810808c08b44800d6080c23f00068480aa08029e9007ad88046022494001e08122270003308038080b3a5000fa0803c0800ce52796888078026278002a08003010c32d4820803822c001a08b0bd3000020800c083d88004e032b4c0010,
  0xbc7e7000080817b5d000a0080480801d8900583080a60e54dc008408023e30006cc802c0803e2900106c805a04bf10000a94b384008a08000c7016c6880248e81200068080605f0060d0806a0b244c000c1de05c00185cc96400ba080141b30f0c0803c0800067080063d048cd9007ace2fdc001c08002c5080059900b34d001e08715810001e0800209a63d500001c80fcb77e7c007c08217df0000cc80fc0790a402d2021fb002b2cd2f2c00d20802813071348801608050d50007748038188c740028035fac000808013f90053cc800a033ac8005c08000ef06040080c6089a98500002c800a08001af0809a080546d1cb8001e08000492bc5cc805a136d880078119e68007e0cec7c00380e140400b80b7bf4006e6422e0003499adb800960800989005f64804a08082bd000f0880247e509001420ac4c403fe08007c9006cd0807c,
  0x803ec9003e1c8002080017512d258806a023a9c00564bc568000a0db264004e22f5a8002008285c1000e9880040f7d1000660800089080010f0c8eed001808005810cad7c806c0800025121bfc801e1cf6200006080083f151a64801a11c620002e71d0cc005aa28af0003c2513b8002a081aa530007ec802406177c004208001cd14fb38805abe16f4005a036210004208025d900dd7c80800805cbd001b348010080b9cb001d64805008008c301d3cc802e95ee30002c0800a5700bc788090024488018008004430a091880e2103d7c002a080033b08007e1004ce1001e08006110800943002ea50014080534100850c80220803a13000858814a080819b000a5c804e0801aa70095e880ba69bcf4002a080001d0e718081acbe053800a040da480056080d5490040b4842008004b102847480ea587c380030030ce8005a2fded4000c0879a2100004c80300815a570008248046,
  0x1ea2000120824e6500074480080800305031afc8016080017b0524408050d2b360000a0806f9d0115bc801208023450040f8801e0800d4f003654802a08010730090d880aa0f11bc005a1118900012080435701d0bc807e085f9ed000070811408022ed02c588854422fc80006e4f414400224256a0006cc98088001e080263b01ca34800204dc68005a09ff1c003403d08c00300800f7f002cdc802008001016d0c4c801215af7800160f78240018253a7c003e243fb0000c05af58001c036240003608072cd000b1c8062b10230016008121730003f080060ce2d400140807af500f9c480286795e4003c0800e210cbf3480365bc48800bcd89d30012c08001371113c8812c0ed14002100c3460039606524c0004080062b06027c8050085dcbb0001b4804c08005cf07d5bc806051ed24000e08025cf0062f88016,
  0x5ef5fc008c08004d5006df4804603e220006e273c8c0016080004f9de3d8804a080023b00a2ac818a0800577033a50814408006df0456a880140805f950004c0809c12bba8005452cb2000ee0804b43015a2c849e080017b08001eb0e76490038056de80090163228000619c7bc000c1b358c000c0fb0bc00120806779009128803c080636d001ae0802288689c00060800b150665d0801808000890800377026e2100440c0b08001008063eb00757880c808007f71f487880ca0801d890f8afc80480285e4001a0298f0001808007c30052a0805a02afac00ee111b10003e0805c4b000cec800a0800017105d808098504350039604459c0330088d24500005c802e21aa8800560801feb0015a4800408000b5080028101cf8d001802a8f40048080309101b7ec802a0800511030960800c08dd825000018801217232c00620803145009ce08084240538001215584c02aa,
  0x4c6bc000c021f54006c5468ac00300801ef700ae6c801808032c907598480a20bec98009c0736e0003602a45c004e09141190000188008669f68004020c5980044089d6790000408024096ba802b666f84c025808002ef346284839808175730017148058080098505dda4800e096aff9000020805a1e50a40018080033d0785a48060080ba0d0082ac800a0808747002e9880180670c80024096a5f900003080e60825bfb000224801208000f1a04140807008b9e0002c08073c1000568802875a9380036080d1c3004eb480660a7a00006e094155100001c80720802665000ac080e208006110a1ebc809c0802d61085ee48140080022d0206d482ee087880500002880cc380c30029e0466ec005a1722600062080039720dac480940804465010e3c800208002e32d4690800a0816171000414804e06edc000622369cc0010080081516a28c803c08004e11c611c8090,
  0x2b02c00080800209020cbc801e12d3180016080015b049a4c805a08002ab0589c88042ca371c00a20800d870021f08002d0616c0036080035b01cd8080842568b8001608010210b355c8008080217300080c800a0403080050146888001226f83400280800c5b7f6cec803c083569f000234809836b4ec002208a5b3f0000188060080002f080009d4f378900082193980024d1339000a8043dc000a80800aed2ad690809005e850039481fee80054080eccf00018080b40801471000b2880420b1f6c002011075c000a0213c001e2080365904517c84b6161750000c02678800160800259427044800608010930639c080200800061080012574db81002408000970b58588036080374f0038748016080008b08000a38281e100120804a2300336c80260800427197210804633f8c4002a1643d000a8064500000c08c778001408005d1070dc080160800737002f4c809c,
  0x4c8f0c0002cb1b980040287448000c08005d101a1308032080c50900044c8018085e5d90000ac804008257530004a4805c34db7c001c282f54000e555df000304cd5100034047358001a081be11000094809c215e3c00040800b5100276c8050080013d09094c8022080055722e9f0802a0386f40024db935407b00dfcd4006008a720d00009c80061016e8001408006cd012ca0802a08312410005a480c608004450274c080720800b4770cb1c8042080014b0800313039b990048225b680024029480004c080013308001371ba2a900380815cd70000c88046080eb61000294803c7cd4540078080020b1132bc80260a499d7000008802a08000c1028eec804e05bb28000a1e9b7c002408d7ec005002c38c001e0a39d43000010801e036d7c00d201ead000181800011080003d4106010064080215b057b8880b008080f50024c8816e05e09c00cc0800fef0579ac8640,
  0x3c75280096027d64000c0800b9b003e6c806408005ab005f64807208001c13d1ef881be023a1400ca072558003008006830081d8801ec4584c005a0377580122080010100f35c800c61f934009c080186701b2fc8070080018500af8c8068030844000608050b7002a08805207980c006c081531d000564805c119e84002e082446300067880b4020a9000b026d0d0001e0800199043b2c802e080172701f33880329bb61c001e082c3830002a880d00804a3900163883901272a8005a0d77e403c229e400003cb2584800061be9bc004002559c001a080019900cdb8803c0800ae50f0a10802a1243b4004e080006d080014b4ec9a10048085ecb1000050803a0809f4300219c805008011a100962c801808006c5009874802e08007570bf0d0803c08007db006be88048080969d00025880a8080008b08001390a0e49000608174890008c48008081e10700046c800608dcb00022,
  0x8004eb02f258803c07b440009a08000291b8b14806c6ab51c007a0fc74000a80817f9f000730800c080017500bee8800a08003011da1ec8044080075504066480160804b25011eb0801a028f24000a080017fb2b918821208039fb008a14808e080001d0fb38882661bd6dc010e479560010e0800c83017e34802808004a907d2a480800c0cc4b000004800a08be8530000608032080b7910069048034020694003c0339fc001878942c00181ccf2c001e08011a101d1c0812808008bd0adb30813809628001fe0801b370144c480ee081c3850004f8801e0801df9065304801aa26938002804cfc8003008004b1014088801a084f03f00023c80a208003ad1856f0805808000ef080013704f9e1004a1aef340046080218500e6408038080286701b7f080240c5618005808e3dad00001881be1935dc024a01c6c80030051fa8003c08069830005108062126c7c001227a01800f0,
  0x83fce900004480d00e5b3c005a07b22800140801af3018dd0816c4acc2805940802e39035df08114805998000208000a70686b4800c119204000c4ec14c0030080055d0066f4806a01ce60004a5eef04000609230000ae0395cc00061341e800160355d4005c0801c4505123c805a080013901b400802a0805b87001ab48046080ba6500a0e0801a0800c070d0a5c801c6a560c003202539000161205340002150ee0003066bfc000580801c4f15fc90800208004ff0053d4803a080006d1047d880200801bef1217188028080075100e80880f00824e95001158806208152a1001ad481b4080052906225c86cc0824ee90000cc801417d17c001c01fcbc001e32734800480d5cd800420ae7a4001e0802fc300e628802a080e8af002b44805a080232f0008d08014c06ff8004e080d459000154805a129e18010e080285d06f2848012,
  0x80526d02f3a0802a0721a400a80801f0f001e3c80500804dfb0018c48028a88ff400360800e9b002a608012080120d10c1f48344046aa40040035db40048095d3cf00000c80bc080545500122c80ee080052f02b2f082a6d0188c005a95c490002008103e5004d30800c0b7218000a08141550000fc801e0801b0500235880200800b9b003f68800a0847c350002648086081acb700009880040800089040500805a082830f000084802620120001a8080005308003731773f1004404fb08003a0800a810033cc8014b6894c001e080071f0108b0829808003fda447e081b2081aef100019480780800ceb07b0a4838e080258d09c6f080180812a0f0022808048042f300044c001b8003c062e7000100805f6500b1f080480c9540005a280d34009608009e303b6a081200503a0003e2b3414002a0cc370001208188cf00058c800a042c4800140806b000360800de54af2fc806c,
  0x800827794d68804208003df0c578c803419503c003608113950002a08042100003b9ebe848030081a0ff000edc80de70e5400098c783d0001e444bb40010080015b62826c80980dffac0004b7e9340030338ba4000681c51000cc0801a890883f880067cfb0c0096110340004803f9300002083dce50004ac80ac0830c85000084809e944fd801ce20672c00f6080040700b45082e20800eed00f20c800c14e9ac01860890a8007201c1fc002208006d93b7c0080420800be900621c8030123cb4001a0804ee901c4d88024080096b00e3608028789f9000c602f5d4000808007eb003fac807c099fa1d00000c804e0807a5900ace080aa080005902fe64803408002e32291f480082a085c00460800bb90014b8802a09f9a2100000c80240807e2900030c8012068ce8000c3f165000c22dec0c0028080230300093c80061571100078,
  0x80017f1da63c80a4081b7bd00074c8088948a2c001e1e465000620853279000284802e871e90003011511000200972100064091a6c7000018806e08a90190000c4821608005770071e0800a30ea9c002c04d914000c28c8bc0010064cbc00680800959002344805a01b8a80082851dfc000808013450034ac803c08453d700047c80f03c173c002a22269800ba2fd17c00044ed9a400b00801159009254801c1012440018080364d0027b4801a0805dfd0005c080520805b7900030c804803c1d400c60800b8d020d0080900802e0d0100208198126390000c086b96b0001c8803008001c925507880665ff31c004a08000f1027cf880880b7618014608086d700b8c4821603ed10007822732002400800d2d0083e0808a08000b50bd2848064095cc4000c08034e10866dc803c641d24000203fad00028080169f0127208014,
  0x81b77b0003fc805a28000056199c880d4022c10001e08004fd08362c80942a3ec4002606850001f63c5f6403ea080007108000ef0228c1009e081b991000d3480180800d55288ae4806a080004f285f0080660acda9d00000c807e0801b250008588020080006b059c18813638f87400807474c40006082cb13000b80802e02817c003023f7fc002a26d9f000260808d2300401c8070084382500003c80d4080b269000394804878d274004002301c00683ff6bc004c08000473c561c800e08049e5000c388016721eb4003682fb30005c08064ab0102e880480800a13031dc8800608088cf00664c815408001150700a48054080044f0283ec8200588bcc019808020fb01132c84a4081116d0000dc806c14afd400720a06d800107788a800540835e25000090803008003cb06e7308030085ad00024abb5c8000608008ad34be94801208ecc8000c080040f08fe80801e,
  0x80392f074d54801acd7170005855e480002072d940002a08004c700c68c80060803be1009f20809c0800b990075e880580816439000108825a0325ac005a0806e1500fa10801024f9f0005408007db019968805a0802b8d001d0480560806fcb008ea8805808009f7024288837203f264016208015d700d5f0815c438af80002080b5af0013cc800416c464002c06031c003c0800f312bba64802a0825b470002c880880801b9105692880300825dcb000408800e01c4fc000c080010702a20c801008001cd02484c8032145a00003c0806421000a28805a09c6d29000014802a024e8000467289c403c20810601004930806408000ef08006a101ff3901940800ffb0b5280803602ffd4003a075120001420dd4800340800133018db0801408003a139ebb8802e19dae400020547b8001e080003d080033d0ff7e5000a088298b0001688014084ec490000508018062aa00064080030104ea088006,
  0x80990d0002b880061c767c046e047280027284fecc001c14be0c012608011fb0227e8808a0aeccc00320800409024fe0803408001cd008508804408003a90757108004080112d001cf880140e2580004c66aff8000e03097c00284b9e640060080045d0f0ce48008080f45500340c801829cf6c00780800aa9013fe481e6080011905054081322d682c00a808005b3003cac815c6b10ac037e0800083069ea880a808028bb02bbc880340800133080028702d8a10038080003b4eba108016080003508001015c8d7d0096076d28000c5f16c00032080003516c1d4802208060730010f88002072e0c003a09306000a2026a0c004e0805e75000e40805c080425b002af8807008166e1000c48809c0801079241410800cb066e8001e08001990800337010825006c07d12400180808db500339c80e40875dc015e3a58900034082fd5900028880140800c61166a8080640800259092238802a,
  0x81758801fe08103f9001c2481001adffc003c08040f703f45c80085f56fc0076024d38004808004c76b257880840800cb9023f108006080a31f002184802008008cb0ad6bc807608005932fd9d8802a273144008a0e9f70001408057d100e218802a23bf3c00bad84ae0005a081f78700082c8060096f4c000a0800ffb24ded8800e08206270000c48034499ecc003e0bb10800dc038760005c082bec5000158802208451790001d4804848f684006c0440dc036c1c281c0482100001d080006b249b6100060801003044344802808014a109f5348042080836f007080802a5104d4000208054c50010a88012080094922d25480487952b4007e08040df00075880a008002f909cd38807808011d10052f8808608015bb0ef8848006080366b00203080409250b00024056ce800140801a890364c0801625f5cc00ba081d2c10001208018069450003208158e10007c48052,
  0x18f13c00180816a950000bc803c842f0c00284904ac00da0800df30027f8808e08002b30054fc80e008003970083248082088a0290000d8800606f12c036c0800cc7033b94802a0805cd70082e080260800cb9006cd480041c961400ae6606f0002c0802807074ea880460801ddb003fe4803e045550007e0803e1100547481120f2f1000fe0811b1500016c80362aff8800de556cdc00f0080006d166b5c820408063c500814c804e0d1048003608338f90000bc8028082b6f300024c810211122800de08009e301e114809209e86f5000008801609d83c0036913530002408149b1000e8880020803e0500617c817a4e29b0024403aae8002a08463c001e075f180024081f9db000150801809dec0005608001250473bc80840800bdd0018c4801e420ef000ca080100f00315c809274502800fc11396000460813895000924805a080010d080080500e6a10134,
  0x8011c30429f88004080055174ba708144080a42300cf7883c220eb7c0036157268003408009ad0de030801e080009702a15c806e1d2298001e0800aed6b1b74804e08007570075a08016080017b01c9bc805a08000610800337028c810008080032b19b4708022acf0a40008079a540052039318008c08016e10504e0808415714801840801a4d15b3d0800c945d9800120812af9000954807a6129e00162613cac00fc019ec400fa24aef0003c083a5650000788050080013d32255880e408118cf001d308010295c50009e0c3d52500000484f60800b470902e880121d1744004a10f8d000280800119256a40802408001910247988020053648001010c4e8000e082941f0004f4809408027770513248036459d38003608002bd005184802a080011507ac8880720801645001e54809608000c7048a38804a1def54002446b08c00e2022a8802480806e450078088042,
  0x8000ad0c0968800a54126c006203b9b000d2a2217c009a2137c8005c41cfe00126080055d0921c480be08001990165d880920801073001a8c80ea3e5ca0038a025d24001002eaf4002a3a924800020807d3b00415c800603f4a8007c080144d003630806c0319080030080095f001ab8800201e07c004c53bc8c0006080403f0436b0801210895400480db294000e17b660012601b7dc03fa0268e000c8080099b2ce07080220800eef0028bc805408000ad014e8c802008005ad169ff4800a080616f0004b08020080033d0aaa70813e08003df8df5cc803cb3b6f4006408f3c0b00003c804a080086916820080ba0800b7b00d1ec8064292ee40012084ec3500006080d4080015d00a7f8801c08000e308008410141c10006062c4c0050080eb090045dc802808008bf3e298c809c038f7c001816046400180806745000ef4805c08002f54a509c819e,
  0x80d1410007e0801808db1000200811333003f70801c0800959056e9880060800bc30127bc801208009a9076758801295f1b400480c7194005c0bfd43b000004803a173d7800063d331400020a4df8002808001cd08001cf06c8b9005a080082350fe74806c07680c002473ebf400620847839000070801c0800fd1049368800c08a810d00006080320c748c00b420005402aa0800e5901308080060800a8b01c3a4800801a5340018137494002e08019450a1508803629e3a4035a080a40f0008e8821c0a39800008616310001808001613bffc0802808006df012270813208002330800269028ddd003e4ce370004e032644003c3a634c00107aea94001ec517e00032082d955000094808208020a10961c8801a08005db0054c48022b8a940000e08083e7011fec806008007c3004cc4800608001190ff208802a59a2e4001e0800bf5002fd880d01048980050,
  0x4dfcf000180f4900004c080152503aed880cc080063d1ba3b080120adb7400624298c800e808001b108003770381a901100800bc31194e885740811339001b908018084df1b0000608012355d7c001e080004708000b5befc81004e02c97c001401abf4001608007793af4d080180800a97005d608068a1c21000f61ad22400460859acb000108800e639d94000a0802b27006d0880d22aee74000c080065300ac4480126c1368000208002870ec32480220817add0002408044547e0800e44df8f000123759940054054c640010080006b042c54801a04f8700088080003d05d84080fed96e740186515a88003008001fd00fc6885a602375c0010080227501b234803609e400000e085ecb500025c8030080061100e3bc80400803f590009548072072660002c0e3368001e423a0c006408000bf016a7c804808002d700ffe48126038ef80024,
  0x4977d8001a080016f01edac802a08001a300d370800a08263f30002f4800619ad30005403aa88001a0e2c1c00422a173000121f68c400480800b0315c89c805a14d518003c08171850023b0803c1d41e800541c391000f62ddc34003a080a4ed0007b0812260748c00fa01b2b80008b448580084080031d8b69008010080042700e8e080681fef70008408116dd001b38802e0659dc002a2fd3a80060085a16f000108802a076e6c005a080028704a1f08122080230305fce482803b552401589a4104015a082bcfd00034880c205c05400d613b6a80036080092301299c801247911800080801391043d6881240824715000e1080305f3f10009c9f65e8000e0803cdf00055480180683a4008201fa5800f830a8b8000c081ee00066030ff400040800ad900da64801a08016f703bab88054,
  0x387840018082234f000d8c807208003cb69afe080664859f4000c088645900006c8078039ccc0006083322100024080021a714c0028080144503ab2481204702440390d0f0d4006856c2c4001e677c000058080023976e1b080c09ad910015c080a1050082f88278080fe95000298800604ff9c003c372ddc000c080155f00c0d4801e081dc350010d08066080349707521480423fe8000028054e7000260800a3902f2fc8016606738004e194c4c00140223f40072080472900e710801208046c700c81480040801499008a24801e080060d3806e8803205860c00060800f250cb7c880640800a8102c9708026080050b005fec804c08008719f8d8480322c5b8800820800679080069d00455502ac082647d000f9c8002c6d108004e080092b0083d480521000035080006d0506b90026334f6c011e08018e50e2f8080d81de4d002be080173312354c81b8bc02e40016,
  0x45f900018106ce0000608018d7004284814a0800fa3614ac0807e653c0401e2b58b80014208010a300ad64827e080194512e2008066d408f4002e5cd528032001d2180036180ddc000a27cd9800140c4b70003c08007134cc628805e0802965006e4c8014080229d00227c80a60a89480008098bb8000a081eef90017f480842b955400140ace1c003a0800a8504f68080020854a0f00003480a60806c8f000690820607ad94060635d518002808008f5005f2880180800bf5001d2880800800089148bb880783710380016080056509a71c8006080109d029a90802a0846be3000114806005865c00020f8c78009603082c000c2fb984004c088097500014480140802eb7001a9c802e09f9b85000018803c08014b705ad8080cc080006d20a4088014080035503bcc0800a088d127000024801a08c3b23000038807c0aba800032083105d0000f48034,
  0x808f9f00c5b4810808ce73700001c816e08000c508000e5259ef9000abbe9fc004a032cb00028080aec5000a8080061a100c001a7ab34000221074b40078080050900ba84800603570000480867b710001b08012337674009008001396ee97481404355ec000a21ca08001e08002a5080038b027a5d0012080236b01324880121480d4000e0805f6500af488004080da590003f0802015ee10001e0800ae50353548052888b7001640803085000e788702385984007e10000950544a8800c020b70002a081bd1b000a6c801c0840d1500021c8032a3a200003a02bd94000c8dfc840036368658001208000470f70a48008080300d00071c802a080444b000380805208349a500006c80b40801319000bac809c0808ba900387c803208002830db538801c083ba43000120803885dc50004008000c10339908060b3a450007218ab6c003608001d30161a080085426300040,
  0x608c4001208006a109d1888084080039718ab008026022e1c000c08bea57000014800a080022302a55880140801e25050e60800c08002b3053d388012080011900f8d4801808078970003ec803a0806a3700288080141afb28009453ceb000680800d0100482080ee0b588400f646ee5803d4080025978ceb0814a0c3e22d00000481da07397800960800b1b0044cc801c080115900189c801eddc1d800aa080004f79516c800c080dae7000b84803a084116b00016880c008008dbbccc2880800809ba10002f88078081be2d000208802208011c310a2a4804412c98c00580801d5300f294801404c1440066078ae8008208008f500c39c82400800b5707cb9c805c4bb6e4007c0e38ec0038ceda4c007608001c900d398805c080ffa70005008072080d04b0022e481300d2a5c0006080222b011370804e24ec040078080064742558c802a0808d01000210803204d77c00123269080372,
  0x761660006620eea400300356a40012080016f1072f0801802ff20001e080f56b000b148006080b27b0004d8801e02d9c4001202bf180006081b35300018480420800859001bf88046080015108721c80b608010fd0020f0815408002690cde48837208000a70d2b34814a0800641002bb083ec088c00b000098801606a89c001208a7b9f000018803253d8fc000c01cb4c001e080332b000cd080300800e57028f3080400c0810004e05d084005c080636d001394800c0fcd7c007240000028a0f8cc0220800ab5196104800804c75c003041997400880a3723900000c8038c2630c00160800025080006d24d4a1005c081624f0015588076080279b00156c803008001bb955efc808c01b5bc00183f72a4004e08008cb0098d88030150b0803780804f19001268818a08013df0140f48156080d1ff000a9882e8080038f036828809008008ef024c18805014c9f8003c0805cd10009e0803a,
  0x80010f0846608020473060004e07369c006403470400141048b4002408009c700c2cc804c08007cf09c7d480c8080501b00152c8156027f5802381a2bd8012e01b244001008058a900ccfc802008034a500058c807008032170039fc809c41cebc00140c1d9c02a0080010701c3f4800a0800f6b16f4b88048080d9f100472880420800823a8b124805608000b30d73c880460800b2d01583480ec110f4400cc082066300011c805a1916380058163d280012075c9c000803af940022080050b04ff208006080247f0dc05c800c0800fad006cfc802c086457700010c804e04605800340a1e2000963c8e5c001408207a900014c80a002f58c01c205a1f80030080258d065148800c108f3002ac020478032408052a5002eb08074080094f05f00880dc7fc1d0000c0c2178001e080a22f000d5c806659505000b0035bd00018,
  0x80004f08003ad0cce5900020807bb3008f1480180813b79001084802208422c30001208006025284007e080263b000d0880080800737060578804e080015100e984802237a1a80032080affd004dfc80280536ac0044082a28900022c802a01f0e801de08018b9003834815e09bf60003008022090a29408022024564000e0602e0003c1cec0800480a2ff800120286dc00ae08039230017088016080058f00b91c80320803d1f001688807e62938c01b64b3a60035e080276d051aa480c6081848d0000a880180806f65001cf880a8080008908001514baa2900120802cb300dcd4801e08008830100c8807e08016b509327c809e01a600001c0802f4b000bb8805cdd84500060049510007808000fb00f520806a08001252021c4801a32e76800668d887c00b408fd94022801b00402d40802b3d014d9c801808004cf00bcf4804e08031d5001c208018080009d02ac30804208004fdce2ee480c6,
  0x920e2700003880221b681c000608001d3025f3880620807277003cf480a20803367020290802e0802e6f0023dc81e008001f708cfdc80620800853053350801001b8700012597894002608013ed39e4a0804e628d2c007e0800a6f002fc8801883df68002808000d306382880020800655c0f5bc802a08043e100059080a608161450001748014c911cc0064080385f00147c8006d544e800360f8f4c006e08001df047ce0801045048000360800a8101707c80f00800209026d6c80f253a8900270084fcf7000070810208000a36c0c7482c4793a9c00180801a7b16f1a48040080035f187224805408002dd01b27c81144530840050ba9124003c080152500a934800a080017501c51880020800da3403bac804608002f92e0158801408006f1032780802208004ff0b622c801408000c102465c800a08013692b6800800e498494002e1431a8000e58a4a4002811159406ea0a37b80018,
  0x24284004616d820000202549c0160082bed3000054810a143f48000408136130000c081ac0800f0d0d3b98800607fcac008e085d40006e081a28100035c805e080109d00202880540802f83008880804a08263050006448064969cb400260807883001108801e0800aab00940c80be08015490088e081b608013870331d483988297fc000408561f50001d48026080236301c2508004272e08005604d42c0046080305b0359d0805c0828a8d00080880066e621c0024080214f00817c8006353798006408020fb005af0809006ef10000808522000a201b03402740e96ac0122140330000c0815ae10000b8800a080269f029e5c804417e43c0046271cb00006080a7ab0030cc800c08080a50024548018080040f00ef7c813a640798013c3aa910015219f9040012080283d0123b883280806b7500088880020800e5d592b948028042c0c000e,
  0x1fb04001008008212d747c802c100005302f17c80300c2e867000004802e080062b0051c080909bc46000f80801a8713e110810c0801669000a688056056a8c0010080ca73000dd48018080160900e5a480560800115080094d00ee71005e0803f8b019eb4802608050a101194880581081c800861a7f9400060db2e000f0d20140004e02f9d4002804317c002c8de3cc001c0808957002184801827645c006c080080f00e994800619cb9000840805551028fc8806608007cf0988ec849e0803dab03f3608024355548000e08003fb05aecc802e0802f2900e2e08008080160f004630805a1e6904002402dc4c002208080ff000390807a63cfa4005408001c1097114805e08007bb081978808608473c0070050acc001a08000a710f1a8805230e25c00120ae8d003501dac7000ca080042505085c8152078bf8002208002b306a44c802403b5a40020,
  0x8020270022b08020080083303ab508042bcb154010608000657f044080320808a4f000604809608420e30000508054052cb8001c08071cb0174f080140710f8008e31c35c01e8064b6401c2054b08006408147070019b0805c08000612b7a3881180756d8001e08c70c002403e4540012059160001a0faff4001c03ca2c003c16a604011a26323801f80fd878000e08070ab015cec80240adbb4002401a9bc00dc0800151080035b03c09d007e08153e5000168810e080392500c15c800e080161b003c408018b9af10003c080735700905880a2080082700a7e48030080086900811480dc07377c0020020774008a0a1315b000008800c4c3b50005808020ab1225e0803608005a7024cb480c60800e6b08077880c0030be80048114078004464501000a89469c000a2605aec006608001cf0090d080600bf950037e,
  0x11df040066099728003484309000ce8b0bd4008208001e76ae5d08432080163311e614800841a3ac00a0223fbc011a080060dc99df8801aa2f52c0064aae674001407230400182c2ce400120800b3f0018b0801808adbcd00002080240800b2d002648803c08026690f3b608028900330003208025e109388c8012080082900b40880222faccc000816f544002a0801499003fe0812a08221e300012c80aa62e41800ac0843097000420801e0800d810950f4804e08142330002588008080276b009bf8806003ed6800a60800b6507ddfc808008016a9000b84830408002232c6b2c82164c6458002c026420002408002591f14c88040026f28003e0800fd9004de480ae6000002d42fd0c0240b51f800d0351be8007e0801e8f16041c80261bb8f0001608018fd000d74802608011e70f5e78805808061ff00034882de0800f2521b4dc801814590c0016,
  0x80c56f001a64813223d12001f80800cb5031cb0814008052c300df1080240800eb900126880284eee08004e088d00100006c801208012d13709388008067738000608277f70009ac806c080114707ac5c80847c55b400180283e40048a4275c005208000e3cc0cd882f408003b300f03081ec0802615000618800cbe13a000120c6f0c00263747d000060557540024074b94005e0829a830008a0807208001f3165564847407bb64009c08006f703ff9c80140800377025874803c543e8c003608000ad0506b0803604e61c001c08001fd03a7dc800218000130f1d78804205086c007e0240c800f021c418001e404644000608007553bb0008022080366d00197480080802921004c1c80120820c1b000d488066080c02f0039a4806c26ae6c00480805083000ebc8028b0a63c005a080042501cb30800285866400b80811c71000174800e0babc0007e,
  0x8098c90004a480300802b97010734804e080001f0acb90808408002690da59880260da20c002a080004f08002830bbc890064080074b73cda0800808012cd011570807e08cf2c004c01a3c4000e080064d00c56080100e7900003e077cd400c00807c9300283480d02481e4000c5f33dc00600211ec0002b83448006c14c71000e893c2a000b008002a108002bd00658104f608000c7162c8480065bb9d8005608174190002e4801c2a8b14001a080172316331080d2096ddc021608016190014e080720812143001354800a08017b9062fb8801217a96c012027e2ec006608002a108003df0062e90008064918000408003f1096ea080563ecb5400880800a39003f54804408008a50bdae4800c02692c0010087a3ef0000b480200800b5d00d7d480c62b1038028c02be0000c8080016f0294d0804608012df0b66f4804808075b500033c804e61a9e80060065f58005a,
  0x8000611829f480062e095000120b82fc002408010bb015c24806c3e555400120800047a419d880500800065080008b03d109004e0802e0d045544804c0809f23007854803c0805fbd025c148018080772d0029348048533d9c00d2081500b000618805a02fb5c009608001b1031d5880fe08161030002a4818c589c9c029e080c659009858833834eb9801bc91a9c00010080317f001ce0800e0db2e400520800c8303e3a0803e080010102a57480163cefe800300409f8000c9a92c000120ae5dc003c082171b00081c8026c90a180004cf8c7000180800e8f00dda0803c4bb2c8002c08019ab0102b080300825feb00041080160816f370001bc8002028240005413b6c800540800f0713ecd080d20800869023ad480e2091a73f000018802a08005f318e3f4817a9015c005180cb5d000b401a458017e043f5c00080806ddb002f5c8012dc0f780016,
  0x800a6f14b92080540641e8005a2678dc009201cbe000e20800017080051728dafd018e08000df080052f01e101000a083d09d0000cc806e38e150003608000e9080013d066d6d00760801c45007698803608025310056ac81080ee86c016aa70dc800d008125f5000648800e5422dc008408001fd0083d480460800397014598802419389000300800293270cf0800e0972a40066c90ef8004e08210b90000c48132093398046001fcf8002c080112701ed10803a0810f3300038480184e25d4003866092c002806660c002aca46e80012083607f0004ec806608222a7000138805a0a914c01700800c07051ff480460800649221b68800208006ad0d4c3c800c08380d70000c4805a080006d08002930a2cc90162d13a2c01567afe18001e08870c000c080642100872c809404455c004a0e5dd80054050db000520a484400120805f2700655880720827b990000848084,
  0x90fb1c000808005cf075e54805a966ab80066093dbf9000034803c097c1c00a808008f9004b14805a08001e77917b080400809af70006f0821609cef4003204346000340804de10106f8801e08018c10267b48068080385f002f74806c0801ef7040d9c801608001d3450eb880422c2e3c0008042254004208001af0a1a1080280800e870b11808006080012505dffc80327cff10004871d880003c0800eef0016b88094136320001e080189b01674c802a0c645000620800cfb0082b4800c18440c0006080011b1bd85880780a1008006408072cb002b5080a4b4bd2800bac85d440204080629b008d14812a080f5f9000468823c0804e91000ee08042080080518554c8030085e5c5000034806608003d100e8d08106086b16d0001d4812208188b9000520801c096f78001e1fffa4003e01c8d0000a08349cf0000e4804225b288004824cc780030109b480024,
  0x219b400420818341001b00800c0803463009a3880900800133011da880080441f80024080043f6f3350802a1a54b4001808900a900002c80240800ad939d834806604c858011808024dd0119888056080013300e2ac800a0802669000d08802a080ee09000744800886af1c000c36e78c03d6112bc0001448c24800480800af301232880281bf1f8006e080411503c0c48244096d8c0290080002f08001eb197ef5005208002ab015570800619269c005c080813101043c800c0800a9f0014fc8094080080f002724801e036510000808cfc0000a09f83400920f5768001e080e609003424804e080179b00a3f0802808005b30b7d20805c06e8d8003a01bbc4008a0801c550a60e08014080632f007a0880300816c45000e9880401b9a98010a250b04002e561c18018e0802b3f009c1c8034bc54dc04e00994db300000c80600800c0b03dadc803208006ad3985c08022,
  0x9fc48001810000b5648d0880540803623007fb08038080038b0800469004481007c04ad48003201d174002816d12400300800425179904803ccb0ebc023408014b1051a7480eaa077c00132050b8c004e080943f000cc081320801a2d01841485460800e71003ff08036080fca70054fc80140e459c00600b8d54001e080074b00664080162f8bcc0002080189b067e708012084b1eb0000dc80126377380042082354f000acc80420d2dc0001c5a19980038731078004218734c00360352d800047ef4200042080e2430028448050c21fa40028080b91b005f4c8114080079f1fe8ac80120801d87009660802aab36b4001804647c00c60278700026080e74700562c804e0800655019388809608306310007ac83700d1fac040a08161a5000838805208010f3008c7c80080800469007304806a9309c00084080986b00c7388008080013d00b4688112,
  0x80258d01e4f4808405572400760800ae70b36b880120800e8707bf84801e6c52c8005c08023b100112081602414a000240801acf06538880d20805615006fcc804404fc64000a08001c9080059f00bc59000c08000a3104280800e15c04c00061da0880048781948032a08001c9178eac81680f7d2c01aa08097d3002e308004084c23b0000d880a208001e729accc8042080004708002691d538100f00800be9019aa0804808018d70015f08024030648001a028f0400461f9f08003808130ff0003988094d9ce9000ae423ffc003c08007270ab2dc80800954e6700001480360815c8b00173080ba08052db01546481ec178f64030c08001a5020834824003ff7c001e08021f50011b0802e0800115144c3c80ba08008bfab8c4080200800151081700800c09d4d8003608000fb08d35c805ad0c4a800280478680024cba990001a0809e17002ecc80340800cc7276dbc805c08053f30059cc800a,
  0x80dded000518801c080b3870001808084081231f0004c88014080808f0016f080060f9fc4004e080011947a7a8804202b1d402b8c719ec005e805d580014080033d005bd0804c0802c930521e88014080068329ce308232224f04009208006070076b8800c08020330032f08438027b00006c050608004c080003d0e1510801408054370007788010080025f091cf8801208003d7004794801a13a050006a080bb2d000b048090083e7730000548018a9913400c01c320c00260802905005900801645935400480a47a5f00000c80480803215000f6c81a002506c001608073f3004188823010bef800ee1f64f400300800eb10cd1c4805a0887c9100004880d40800209021bb0800a0801a87001be4801405b57c00660800f5b00170882640801a2f0152808190100000b4d046081a0373a20001c2570280002080336700c1fc800424f0b40060080076d006414803608192b30003308062,
  0x47d000008024c70001204d95c0016080017b08004a9018f61000ca14a38005c0800161012d3080102c12d004be080263b00560c801c0800241006d14804408000e308001bb04a9d5000458e63c005a0801fb50278e880320801855002e3c80f6084ee870000c881f218be840066080016f141ec8804e080089f0072a481ba0802eb107c4e8803254d8dc001608496270000a880740800ae70080f0800601e92c00220801ab9081de08060080004f080007127ac21001a045574000408015910173648036070d58000e0800e9b003004802e080009d08000c53f3c010024030ca8001434b8b00006080296f00125c803a080206506baf0803e080051b0033a481360800cfb557f5881563048e400d246eb5801880805deb0038c8810c07a4f0019808068ef00bb808216294714000608010b100700880082a7bb8016808002390803a8800a961104002a080006d07bc00800808006c50028d0804808000c50258a08054,
  0x827661000924800801ad2c014296ddb800020360ac001c022524002a080238f003f18806c1a5c20001e0814f5d0000b480840ea294001408012d110befc800c0800d850015c480060c57b00154080cec900142880020408c4017a1599100070873630003c369d380048082458028a0801db701267c80245536c4005a08205450001b880580800137c7e5b8800e01c604007008008ef054594809c01f914008608151c30019a880ee0a3d97900000c80da080565d001798819c08006a311bf80808c087547500012880ca18f3fc006008001f32a8f6480d208009efb350b0808c2612680030720298005a08007b53cfdb482080800d3f08d5c480841c7ab402820254e800420800e7d00ce64801409aafc002408004eb128d64801208008e900a430801c08002650403f8808c3fe6c0008491671800820802e0d0040a480120800a990086108048,
  0x802fc3002cb080581014c0007807ee7000540628f8003808019ed00176880180821adb000d88801608d2c400600826783000d5c802608010b10231b080700845bdd0000f0800ed2e44c0040080003b08001912772cd0006502728003c13c4700012095673100000c80d21834c80042080a0e50028bc801e08091f90010c8802a080026b01cb9c80300800a7516b774802a0800301006cc0802c08000e508001a3030de9002803c9180006080002908005e7069d5d001e080058f005370804e0fe244002a0807781005460801e080106900e40c8036090ff7300001881441d47b0002a3f8acc000e76f3c0004c02fb98004e09c20400020873a2f00002880048677800008080116f0bd310802a100008944fedc805403ca7c00480800923d6af9c807288520001663ebd4c03660312d801100e03c8023e02300400680802903000e6c80100803661036fb480020802abb00eb7880be,
  0x8063670073e0818019ce60001e107424006e08eedab000058853a08005db080063d003c15014a080840000408001671248d880360c57b400a20801f3902bdb880180b49a80006023f640054bee144000e08029870017f88046080f25700014480141595e400169437e800140d9d00001808001bb019f30803a08009fd01c77c803808759fb00007c80160800623010a4080260805449016d84812608012b31ec66881aa399de402f8b363f4023c089bda300008c80040a197c00060801ad50036d88054080015d2668b080262ecaec006a06c5d0014408009590018a880500807f15003628802e083b5af0000e4803c11d714003e08001c9029ab8801e080021d6da11480ca0801181124398803e07eb8c002e8ea0d0000c01f9f80014081d59100013080520800f0d0c450c8014082eb6d00078481800800a81d2fa4c8186031a480144082b019000bf0830c11c5b800e4,
  0x80a4590008208078080009d08001af068fb102340803b2d0013488082080193300096c801a08004630184708016080016f00a05c80120800a492925c0801e1238c400260954f8005201cf5c00d2022bf000900806c770117f0815208211a50000948136091bc002e40466a800309fc1a800180d977800581a7cd8000608003b30101c480180801e6d003dec804808007d34d6db48062084d435000038804876ab1800ea0bd44c0048080020b0800509008715016c0800067100008b038c95001e08002f91a84a0803608025b100fa5c804808001cd08c58c809e74549801120808e7f007284810a01b6d0007e099068d00001c800402d09c0038aa654c00360bc2d00016080de4d00021c802c04c6ac00a00800b7b005ebc8006080003b08000b5385e01004817ab70001a08014cb001994800a2f1d08000e0801999006184802e08000d3aa1d50805a3fbbbc005c080120d0042a480a00800d85036ccc8012,
  0x80988300e448815c080158f008b208462080491f0011948012080068500b17880142a7870005208015cd023b2c804e0800c5b11f9d08036080230b04ddcc822e0bce0800a40812b35001100801808022850105b0802a0801843000c44801271d35800487812980012080110b005f6c8040082d60d0008c4802a6ad4f0005402116800fe476534001208028d5003fe8804808069df000b08808a966824004840e0bc004814cf5c01a208073bd00300081860b2eb4003c994b9c00f608040a90003f0816e0552fc036208009432f6a7080281e23a0002c08002f500e4288012d2d3b4001e2aac18004605f19c001214ff2800021d2dd4002808001250450e4809e080191b020be880220bcb44012208018df0041e0801811881000780802ac504ae00802a129224001815e54c00248b39040066081737d000ce8802a03183400ba,
  0x800d0f00219881ea080015d08e83c803e107348002808009ad53887880200800e87003218803c6ba1a0001804b470000435aee8000c14ba10000e08059b10041548010c406ec00a8636eac003808286430004548130080232f009a8c805a1017c000b0080002b080021d072761001e0805803007514803601dca80088083caf9000048809c01c1d0005a04944c00cc72920402a009c0540072080006d08001011eed0100360800b650d253480320866aa90000d0800c169a68004808d0c9f000058813c0804325000930823c08018e5027e98811208003b30079d480140804d1b00203c80060813dc9000dc08040082dc4f0000c080360a3839100000c807a6913600012575ccc00d20801003004ac8803c080016701c460802e080029504b86480180800239013f44805011c564005a0d4cc00016081f5110000b4805a08000a7526b608032073c6c00460804177057d508050083887b0005f080dc,
  0x205d40020c3a934001c0816a5900045c80029303e8003a273b64006655879800900283c800f202858c01ae083c4d9000348801808007db2737688026681df400122c2fb800a203a0e4027c0a58ec0384080078b013fb4805e078798000861659800b80807ef7008238800808000f1021898801c08013071a9be0801208008e104a85c801e080013d11fe80802a08014b1008d548084029a0c00200800e9b00163c800a0ba0f000240800dab4cabf8800c2010f000060801877000d8c8014028634004608b191100003080b0080f0170001d080d81db5a000549d70180028065d78001e0809a1b002fac81dc080247f01f14480048b58640006080040f011ee08008124af000820803d6f01298480f208016e10174f88034080292102d24080060800c11039f3c800ec2447800100340380050c254c800ca0800175018c5484a6,
  0x804adb03ab00849231b684004a0802e01000ef8802a080018d01a414801808078350013dc80542296b400360677900024080109d0125f880044d93a0002a331d34002c24b054002202c250003c080052f0087d88006080010f08003d7029a3d00202fac4c005808004bd419c6480203a217c002abb00b80030ac9018005a0224d4000c064fcc004c1a2524003803232c000a08004550dffe08038080014b86a3d0801e0811e150008d4806c15f04c01bc05611403de08356390005f882dc1adb900004021eb800060801b2f0a8ef4806c080ac7f0003cc8024084bc6b0001d480502f7e6c00180813157000d9c8010441324003e080006b290590801219ec1c022208023f9000a48800a0803085003c9c80246c98dc000e08166a50000d0809408625870000488024080263f0165c080069adde400241058c4003c08085a90133bc8048,
  0x8001510782c4804808162350002f480445f1f4c000c08003d7019f24807e080069d0240e080cca645d8000605f3840064021a5c000c080ba650001ec802608003050093d080ea06f1dc00cc20b33400480800f43033964803a08036bb01c0e0800c0d1808004e08012af00f9e48036228600002408004fd36c1c8800608033f10015b48056080107b4db700802808005e7d11c3081ca0801fd300354480ca15ef2805d20c2d1c00460fd188002a09d434005608000ef09eb78802e08467db0003e4800807edf4003a080015b01e258805a08002ddb949848030080ab5b003054803c110a9c001a0801d4b056c68803a09479b500000c80620801b41014780800c060f28014208002bd060bc48050085e18900022c80040650ac002a0800107085188804a0834e8f00050c800a0897c0010808283d5000750802008007db0bb990800a08017f500fec4804a0800c2f06d43882080c8658021c,
  0x842ead00005080480805cf90002e0809408000a715b9b880500801fff004d08803c0271a000700804c93000fc0800c37cd58001e0800115080028301b4bd0006080003b08002a13c2b210014080acf9003bd8803009d87b700000880220844ec000608040430016688002044c8c000c0801af3001024816859e70c05e80c4060300000480d80803ab70015a4803a080cd4900211880060802c930b94cc804e081bdc1000180800c02db8800240dbba00012d69d34003602d0900062080371b0131b4801e82ed300004426c78002608025b10009dc804e032aa0000408008412379d8805a9deabc00542136240162080305b0014e8800608000f10185048038065b4c00780802f41000d24801808092cb00092c806a0801f490efe68805a080139d006f6c80680fefbc006608000950800101124af9004008018d701a4d8813a1819b4025e70d33801841c35000200080123700e3008010080e4230001e0802a,
  0x65b6b0001e0800be14b849c801e1878a800243dd4f000060800b030033cc8002080015b03e24080ac172c9800d8080006126ae58800c08000350800097647fa100140377180016c51f540036241ce0004a0f35b4001c2105ac002a08000c1036540807407b808017280b3ec000e0809f910064a8801c0800b57862860802a02e974004433557c00ac08002a1038fdc80c00801619091bb480a84ea53c0032029948006a0843e8500006c802008172670012d48052a13b8000140b5be0500000880241953500004080e629003168802a08006bb761064807e080033b004a88814c08000a30651e0837608001e701e264802419f74c00e0083b3c50006148046cb32e0000e0800aed001fc4804e08032ad011008800a08079d9006b1c802cdc892c000a0801dd7001848807204d4840038cf6e0c00cc03e93c02260800e7500237080144e46d8000c,
  0xb997c00e6080010f01439080ba2f1a840124080083300212480480803f67001ca4801a021c5000700819d0500015080f80678e000c6080125f004334801e080279d022f58804219313c005e02e6980018080328d03efb8809e08007b501c96c8046940b600032080010f1914dc82940800d870574cc80cc11d22c001241ec58001c10c3e0007a084c387000224801640000039c20008030080026913a9a0802a08004b13622bc80420820123000ac8805a0801d1b0014dc80300867369000114800608016b50038288006082b4e30000b480fe095d2b900002081f21542a40198080128f00f01480340f3594001e01cfc80032086762d00007c801c08052ab0005dc80a82ddd940038086767500011c800a066f1800e4080f86f000cf0806e03313c00d808002234dd70482b23bb9c0002e02573400360800a3d16a0e8801e0813b40060031ee4001a08000c1020e18801c,
  0x800b11005820808005026000ac0835e55000528809e285e8403c630350002a60ccbcc002e08001e73286f8803c15276000060804dd70008c480240802ee70801248066a39140000201d8fc002208002693ecef88020212398004e65d7ac001608017ff16b930806808000e50102e08018080011508001a50dbef1004c080001f255f48801a138ae400900803fad029b848046080187d0b4198811408016f900d11080180801ab1000a20806808001df492c1080060800b89080794819803c65c00ca08006410d1d008102080076d0093b48042080075500bef8800e0810d21001f9c864608788990000908050055850000c080909b000898801807e818001c08000f1016e3080121ccf14001408090c50003ac80840800a1f11563c805208002cf029778800e6fd2640052080708d00025880020b6c5c00300803f0d00051480220808cab0037b080563c8584005813907400320851ae1000130806a,
  0x8008151bd6c0806013f1000078055eb0000408003e5021828801a10552c003a080002f080006b0a3e610060080dcd3000660800ecc52c4001e08056750002d880040805399002ac0805608003134be99c800412e99400080816405000f148046475950002c1111a800ee09f99c0014101f9c0012086470004608001c101eb7c802c080da8d006e7480286f783c022208028d9010428815e084417700006480de080006d0800089232d8103ae080bd4100037c80c608006d90215388024082c09b000070809a10000175f3184800c0807e73009ef4800e08093b3006458802aa0c8dc005801d70c0024080f04002408132b50003fc8072080175d00b2b080780800a671dd180800e080133703a85c800c080038b0169f480125f98b80034080028d752c408062064ff4002e9f2e20016e0cdf8c0032080007f01df6080120800989027334801e080011b080020b086301000a08001fd00a074801e08005ab02ca908048,
  0x287f7c0002083a2b500011880540800b150021b080060802e0d027754800a080123701941080a80801aab063de08042080b8130005f4823007f78c00d8186a64010c42faec00b0080161b000d048004080f5cf001f74805a036bb8000601cb54000e4b7610002a08575330000648036085b27100007080100739b0006604a36400780802f7d0043ec808001bc4c0106080c7bb0003d880320808461000254804208018d9006a6080c46f334804500803ab70412c882c001ea580030080061f00a7f8800a9ba6540018080024b054fb4801208004430064b0800c0463680068080dd17000128801609f9fc007a03f8f800300800a3d09b8e880220804ecd001f148006081d2ff00025880e0054f58003a08018eb07440c80300803e570525e4800802604400ae08076b700996880de08696f100002c8012080043fbeefe8804608003012d8de486740800b3f0109ac82860800b9b007f08802c,
  0x4143c00d20702f0001e0d25f4005c03f5d4000a038bf8003281241400d601ea3803bc4d2ba00028080005308000fb812e51003201f7840054080358d036bcc8006080a27900c238800a0c4f2c00720804121000fc0805a0837bf100006c808608031d5001c0080181b01f00016080a4630001d48072080014b1b3fc080420801bef00587481b20258b80078080102b1b7a988040080127900bb6880480dc5a800680650d80048025aa8009a17e7340006228378004e03daac004a08006a1002668848a01b65401b80805683034b44801c0800a3100d2cc800804847c00d208002b3110c388016080fd0f001c7480081989440028080138b00f6cc802c09787c00240802fe7035b24802a4a37f8003a88a694025808001339a6104803c0800d3d43056c8014081c34300026c80b2bb3650001aac666c00360829a290000d0800a,
  0xefe94005ad3eda8017a08068bd0017fc81f6080d73f0003a8803c08005930e1180807e2d97140042080002f930600800e0800095059c5c80100cb22c0006080013d46651880021bb28400340806e4500e4cc8126080334706e7008072133fd4006c080006108001eb046a65015e0809953002f08800405598000ecc15868009a08207bb000144803604681800502cf6a8004c08063170009f0801208005d5002ab480981efa2400720800e570254a88052186ce4016a0d6a20000c091979100003880180803455025048809611c0440036b5f1c0004c0236e8005a2575d4019a08064ab01544080ae09cc1c01c2080156710d1e081a206f9b401940800eb70211ac8004080184912c0cc802a080037100c198801208036cd028d1c80320800d4f0021d080100802975017df0801a0818a5d0005b480821e62e8011c084e2b300020080300808a5b000220808e0800b6f00db848018,
  0x80017f021ffc812c080317300693c8012a063c8005008030df00125880a208182b1001b1c80ca01adc002d202ff9c003004a6e4004e09aba0008a080521500290c8036110f60001008039a101d5808024238158001ac0452c001e08054a90007588022ce97fc00541d31240002080006508001e70a93a90004080016f08003fb013ad100cc089cb8001808b946d0000a880560811b81000a04800c080030100db4c800a7181d00050083c53b000050801808000b50427608042080052f03352c801c03f7a40014080064d47366c80be0802ba5001b00808c080061700300882fa08f3341000014800a0800fb50841208030d0218000740800a610038d8801c080543b0007208030080003d0800061168001005c08006ad002ab8803426bf20006205183c0024a0a0bc00280807a65000324800e080015d173938805a087268f0000ac804633e598000602f70c007a11faf80120062ff800ae,
  0x38bf40034084b1c3000084800e0516880022080064903987c80380805213001ab4801e0faaa801b00e9f9800cc1fe830014408060d900161880b408023ef001640804c080008b1f8eb880180f96a8002a080025f00af8c801202f1000096082caef00039c800e08084cd002c688006574bec0028080110b00813c81580800b650015dc8132080086941ff3882520802bf3002b5480c46e421c00360d94d0005a2fd774000623859000560803c85007de480040708e4001808000430803c4802a0800b111fc4e8802c025a6003d082a3400218080051b0045b0801e08063b30002e4802a0800985001f0080280a39b0000213100c00c408015432208e4800c082326300050480201c18f4005808241cf00006c801e08ad5e70000608002080099b001c54809c9331f4003401b30c004801b5640060080229d09b67c8084080e63900114c80aa0805bf1002c5080ee,
  0x378b0004608257230004a4809210eaa00064901b18009e09d03400524875d800980800f5316bcb880a808039af000578803a0806ee300fd8c80500820efd0003148232080004310680081e215e89c03ea08007570163e88018080047f005648800408001a300b3d080960801237001104801e08277670007c8800825ae180004080142f07ec30803005a3f0001e080038b08004810121a5001e08180a3000138800608005cb9dd01c802c08002f53a8ae4809608001cd008468802e08012b302283c8060085d8c3000234803c01cbe4001e9d6248003008330e300004880740879939000070800c080636702339880ac044dc0013808000df0800209012bd10006080a6b500657c80020803e570437c0801e041dbc00100663e4001a0801517000c508064080582d00a2d8806808001a34de82880660812b5700060480b2362e3803c6aef2ac016e080008908000e50a668100020564a4002e67a0a000a4080011b0796b8801e,
  0x80804700169880720804f87000cb4800208001eb008cf08018029e6000100807621000b4080500257600046080159b01881c802caa39ec000a0992fb9000018800619b39c0002ca9c88007e08021b5002674807ec5906000a00804255017be080320800d2d6bd49480600801f5100aa8c804e0800ed50034a08036af56c4012a0801ff3000d2083680c88900190080015101461080a80800e27034260808408b747f0000488032080048b0083e4800608f4c800160f279c000c41ae64008cd5d384003008095ad0052e480b80f606c00601e43bc0048081e701000264809608025d900150080aa0800e57002704800a08000fb025b78800608022f7001494800e066af00042080094315f5fc807e023e7000180cb440004870df500052068004000208016cf009dd880a80808fb90095f8805a08027ef0101a48048080178d002554800a0800089080013904f86100a408002ef0830c88024,
  0x17b33401680849f4f0003f485b00d4e1400380892c270000ac803c080a2950079c4803a080181307dfd080020802e33006ed48094083d52b0000fc802a1c82d000742bf9a8001e08046d300c1fc800a080002f08000ad0abd39000c8cb1a0004208072250010ec803c080283d0217d4800c2931b4004a087b85d000068803a0800301012dd48048080cbe90006b481b2c68f3000242293480028080010722aa48806ea53314002e08001b101be4080020804e37000b1480529979080054058590003806430000600800ec30035c080162867dc00080802ba9065f5480280800f4d00792c805c0677ec007e8012000004027f18005c0368c0000a02336400720801de10023e881b221722c004e080018d09558882f8080032900e8f8800e08003972c527480185f865400040804159004884831208001f31b552082700800ab522e9008014020798006408016db069630800c,
  0xa5f340058161de4000c080283f01206c80065464b0000807fdc0002a084e3a10002bc8004080015b080060700c4d5001e07bc4800ea38a09c002a080a04f007f8080d2081773b00021c806c080015100d5e480020800f4726d400802a080052f08317c80460800e8700ca2080060c137400140800b992b4b54802808009ad318dec8048025ecc00020800f6703651880520882e4004a0803565030bf08066067e4400228667c0006e08002b302059c80948b44fc004e080595d0005a082240800a4909cf08818a08394210000cc804808418c03b00f266c00420800c5f0e921080060800419018d1c801c094ed0500000c81500800b230043a480920802a970a52f880760504fc001801ad0c00142a415c001008000e3080015d2f5e85002a08001910ff87080500802ea50011308016080161b0e0f9480303c155400f2080002b1ba880816e0275d4002a131230001e08001c900eeac800c,
  0x8009250a3f30802e080675b00981c8012021330003e3a52140004080061f3b6634800e0822799000710803408008a50304f88054d09c20001201c0a4000806fcd40028080020900c2c4800c080aac5000aa480302a2b8c000226fea000520409bc001208004eb00850881b0080160701e9188008080658f0009f8809408002ab02cc40807a6b8f9c0196b84d6000ec080a1b70029c880b80803b4500571883980800eef0208b8816c0800a67006b1080200811eab0003d0802ed671e400301ac5740078052f2c003208001a3130480800a08002231d8e6c80240802a13000cfc801a03241000180dbd4000a8080467f0321b080480801f0f02de2080b40302d800d856da880016080002b74aa14801e080035b153c60800c08b79d300001880380828fc10000c880ac080028d080033501098100320808ebd00066480a02420040350080021d080024b0497b504322ec5c80058080665b018c788002,
  0x8000290a26ac803028c1440070080074f00bf0480123b88d80018080119b000e5880300800397005118804e0800fd95991e4800c02a06c00a20800fad0175b08024080835701393880240801b7f00a920800808026b304a7508082020064017408024f709c30c82ee0812193004ae8808608005ab09cac48108090fac004c26094c005c0801e3d020ecc803c6c8b1c001802adfc002406ce6c008206d1280026081c63100011c80be0bdd20002c08008cb001f58809c050fb000704eb1f0006e461234000a080007f1f5900801e19cecc00180f9dec00a40d54b4000408004930720e480121c25a0003008002c5006fc080a2080001708007db0b9155023008682c300008c828e01e40002220801ec10152d481ce08000d3013ca080a808031db000cd08030457ff000520802da100f47480180823dcb00006c801ebbf86000240800eb9011328808a080774b00522c801a,
  0x7db78004e024914000a3f2d48000e080026b04a5e480100841c8100012c804e24c4500020653290000a411c8400322b5778000c8f3020003a080116f009b64801e082c5fd000a508018083c65500048080c60805e1b01e984800c0803d3700e3348018080010d0be73480481eaa6400261cecd0009a0802b3d0084b4801e2ac2a000f008002a5571380801251b0940030cb12dc00860380b00016080c51d000144809c3e97fc002c4423640004080035529841c806e0800761222650805403e6d800fc082556b0001d0816619ae5c00600806421001b9c8024080085f0191948006082a1450000f0805408005db8e67b8800608458d100003c80620801343008d5880161fc9bc047608127bd001c40815c6531c8015c08035d5006c1080d804ca2000a60f4efc0068080037302e20480180805903000dc480a20801bf7000af0801c0800bf5069888803e,
  0x1cc18002e0803dc9000ef4803632e680000c0643980002080048100e7c4801c08008713d011c800e0800a9303b4108028256140002c0758980018080dfb5000178803c080c953002840808a08006d30bb6fc80480804ce700047c803a082d65f0001688012080120d001584803e08009778b0a3880d0082fa550000d88392dda14c008e080062b00ca6880e0080044f0cb61882aa08176450000b480720814ad9001650804a135eb40034044cdc004a0805bf301c22080367b539c00a60855ced0000a88014086599f000040802e0807ed300030c80ae080470500aab8802418d4400054ac711800420b3cf4000c72075c000874e03c000c081f55f0003c480ac609f0c005007909400580800665155a3c8066443ca000440344080012080062f210df48018080035b029f0c813008004ff07cf5c806e0804c1b01ecb881680825ebf00071886a801f55800480811da70002388030,
  0x53767800da080e98f000b5481020872ce3000020801672863400300800455004104802c3c1a0c00120806f7d0041c8801c080128f000de0815008081df002b8080440801b4700f538803008011c501ede88046080881b000dd4813824bf640548437a040186080a4c3000b008010080a70f007da080480800025093db0805c0802831016ca8802808001df00f468800e0724f4001602a30000f212454c0006046750008202232c00060f2400002c08003df0d4b1880041f85a000080800e87005ff0803c0a962800580800c61183c7880180801b2f01db98806c08001b721552080aa01a144002208023530153a88060080004905188880de081cfdb000144802608000ef08005d101e50106ea0801a230377e4800c05610400f6082ef750005d8802e2132c4001e05c5b0001a0803f79018fc4800a08011390028c8800e04c2bc0018032b1c00160800c0b2da7d0801e16c4340026,
  0x58b30002a085f0b100003c800c080963100e004800c08000c501689c80f04783d40012034938002a0801ac9000c0c8044062b540084082d09d000c14814aa23b500328bc6d000060080555102ff40801a080c173001ab48046083957500018080240c4e780072150c6c003602d88800de2306f401160802a65000e0080c00808cb1004d80814a2aa79c0030080cc4100011c80881d307c00f60803ff10020d0800211dd9c002e01fad0000c080067f005c58808a48495c001a0520100030c8def0000a5730fc006c08011ef167844802a08005c9133fb080620319ac036a95cd780320c76298002e080031d00477c8008147884001601b6c00036938f1c00507019d4016c0802b4b000cfc806808015b504561c801008001a5080025705fff5004a8cc228001c0800a1301356080500800313167d8080040b05f80030,
  0x1d604009c0801ddb0011c480020800acf141ce8800c08003010168b0800a080046327678c800c2bba8c001e0a873800a4080556300dee080ba096becf00001c81f8b7e23c001e0800fad0014c0802408225530004a88024083398500005080341f9d8800a80805deb0065b8808c0802c69001ea0805e11562c001e083931f00004880b0080335f008818805e080cdf100018c837ab6946801ae455244000e0951200034080000b080003d496a89000202ae5c0052080183500135080180800d0f0262e0802a08113ad00012c800c08001a302124c801208003c7780c3081220da4bc014a0802077002968803a080085f28e7d48098768d24001e0800dcd01c0488028082e1bd000438802c095fdaf00001081200800c610106108046020c0405fc081b0c00180223fc0010080a27900611480320800a63003f588010080011b080013d0351d9001241787c000208000e3020350803c0a322800642a7fb00030,
  0xd1ea4013a0800dd3052df8800608061390002a48010d990a4004a080b9cb004978803c080035f00bf308012085cab300002c8030080058f39100c823e0826aa3000090802608077050002ec8006038128009a0aa964002a080be6f0053108054080023b30c9788222080267b0580bc83c60805777005b6880660801b55066f54806e068890003a116ebc003218bac8000a080102100c774809e081dacb00009880180803d37001868800636b4a400281cf4c40032431ac80028501fd8002c080044900c79080424a5fac004203c7e800be236fc4004408028750083b48012080166d00bea08090082cfd1000100804005ce80000e39fa7c006c0802ea3005c6c800c354cf400a208007130033d0802204853400d808156770029c480b008002a108006fd00777500660456b0001c0801337001ab8854808003c70066e8804c080b66f0046b080b00259d000720804b250004fc8004,
  0x8f4d680042080036d00414c80180800959003b348086080041b00a2388016080035528707c8092080017f0537c88030080065b031fb8813008044c9019b4881d4080b50f00078080120807dfb000bdc8050083cd910001248006085b5ad00013080b84b5c40002401cc08003c080071f0103808018080006112693080508be79000480800d0100e1a080120e1a0c0034080424300b00480120380d0001a080025908005ad00ac7d004c080011503143485587cebac003c8b3cbc005016bf8c000c08000711d43a4800c08d956d000044801cc1049400140807033009754808a0803d6f000ad880180808e63011638801c03ac5000140803b2100377880840800af10051a0808e64abd4004a0800137012e90801e0814dcb00173c82047f0c3c011204d9e8002c08225d9000130800608005fb00db7c8006081e72d000d78803008009fd02e2f8805808005c90088688008080d82f004018800a0647c400ae08002d70a4c588066,
  0x80fe05002618802e0800e3b0050dc802a179fe800cebd887c00ac081fc6300030c804e0eef3800500800557150cf8803408053fb0002d080f8bbdda002da04cadc032c5d4634005a0802d4905d0208022080125f00104480328bfaa80012033c040030045934001829dfdc007879780c00220abff0000c8bcab8005c0614c00052076a4c0018020d9c005608001371333c0803a01f53c0020208de4004e094ab0008412312801d4080058f4a7d40803a08128a1000ec4800e080741b0007708058080013308001a5023d01006c080021d3e1318800c29019000de0800611002ab48006584aa8009008000171f3c3880060800c9d006edc801e080091d0113a0802008011e70ab26080482abd50004008011a703c750817c08099310002388250b2a3b8003617115c0254036484001c08009fd281154802c1263d4002e,
  0x1ff9280022087cc55000024801e0482e8001a080344500058c80300809949003ea4805e08002c500b3b880140800241080042d007de1004c13327800060800445009a2c809e062e0000280801e010ddd9080200812a99001870801c08405df000048800c01abe000440488a800700801979010968807208013931bb07c801e63feb8003c0823d1f000360801408131cb000a58826e0800151018114847608116450029b0831829ce000012a3543c0042220f78000408001510976b080060264cc001a08a3c3d000070803a687204001e0805123016aa0803801d6b0002801b5a0002c08133cd000368800c2a7370002801eae00068080092b009bb0802208006df33fffc801a0807c49004b68804005425800482243e8008a080b8b70068f4805c080279b0008bc801c031a34000808008db1abd14800a080326b014460800c080327b0005e88038080c2a7009028805a08003a900cd248006,
  0x803c5b06b7f080b0080011908002a1013cd100060806fbf00a76c80520807dcb00030080482d33f000560805675003c6480404c503c0036372138005609aec400ba08cf7801bc080004f080006b215a4106f40800c91005e6880240843b3d0000f0802a0ea1ec0026145910000c08009d9001918802423bcd0006408009ef0901688014080078b3426e0800c0803c9700a118800c0804ac30013308046080187f0512c4804208006f14253a0805414e428001a3c6764001008001a339ea3c801a051950000428393800600801a7b01420880120800e170069e48002064b40001808010730176f0803a081ca7b00147c80200559340076084957d0000908060080170f010ad0801e0800923270d7480200305fc00280800f9509bf64803e0805d19022e388012083bcdd00006480e808008510107dc807e1e37980050080125f0829b8800c08046df038a4082ca0b3c8404b6080cd1f0008c080842229f80030,
  0x543a3c0048080043f010d9c80542288e400103bf9ac000e08005f3010d68803c080025f08006b900a6c1002e04c7ac03b4111edc02127f46d8000a0816c7b0002f48002080001f08003c7085341007020f160001e2bfcd4013e08001f7068cb8825808000f11d80f880de08057b500389480620aed58006408002f990c090800203067c000cc985640030080f9fd0003c480100a6b0f700000c8036081a9d50002e8808008025e1003a48801845c3f800120801a93000a248024b892c4004c08013d51498ec8026a0b938000c0809e17000cb080540471b8001808046e501f7d880780a3a5bd00000883ea383374002443d1040012080b1190003088010407058013408001b704f480824a080060d0b7edc80660801229257a608014080017b0ac468813e0b416400040800065106dc4800c6fc84c009c1cb72c005a08d270000208002c508004e100ae05002a0252580004,
  0x8003fb1795208018101eb0010e0a947c002046c1fc001e54c568001e080028d0089448018080125301459480040804b6500b76c801408042e3002914800408018f515948c809c08097c3005b7481da03c0a8060e08ed9e300004480880802e33061c4480320a947e10000088016080ce8f00515480e009cb9c0028080033b00fe6480260800b57010010800c080062b023158806a0805f33000b04800c08099cd00081c800801b904001816cedc00300802b690007648016080026b047ee08026080a20700a0cc8010080343703ac5c801409697c001682bae0008013a260012ca5177800e220bca401fa33c0700040080061701cbf08024b78928008a0225fc002ca6387c013208016e50019b880640800af3001cb0818007cd10004808043bd001620826c081c88000a080d9f10007d4802472f8940110080064d0027948010080109300b18480e0072eb40060,
  0x847f8300006080321ec154004e095320020a08006bb004a2c80240815d570001cc8022080009506ad40801208002e72733e48026080f941004790834202f6440040080013786573480063135c000d8458df0002a0eee3c0048080055700f3e480360af2c000560afffc000a567600006e087d65f00004c8064099f3c0006080010d19ee70819a080013d0e09fc81a408002e300f104802a0800ac10ff88080840810e71000cc88004873b70000601a49c000801b04c005891c9a400ae032778038a03f17401dadd8c80001415b3080094080487900ce70809c01af58002401ad90000e073d2c0004118ee4002608001f7010040800c0829719000128807e0801d0900914c801e135d7000b461a578001e080276b000664802e080004908000b5128cd100cc0805093000df8803208025f9000784804036f51c000c17df0c001e,
  0x61efc00480ae7d4002608004cd59f638802ed9a6c40038080157f0029b4801c7565dc000208007db3a9e108006080d58b000b548028080109d0f1914800e080a7b1000538804c080d28b0005a080120802b4f01686c80ba08078ad0004688042080c63500038480a28066400074082dbc9000088807c0809521001620807a6775fc003a0802ba500088880c00800c1100835881d608007eb17a17c833c4898bc000a0806c970093c0801a093fda700001c800c08003f12f704c808406104c00d20b86d8030a08038a7001a04802a087065b000060803808018d101ac308010bc80b000060226140026080425301b36880180801f0f004eb880100b0d1800482e7778003c0800d8d00636080c0d49ca0009e19d3a400de048838000a22fb84013820508c007e080238309a998815208c16b700004c8004080265300f3b480483000003985f4cc0c80812c77001dbc80460800371747bd08078,
  0x6eaabc0056829388000c080009d08003d7017cf100483997a00012025a6c00ac9242ac00b608000c57c695880461b57e40044080a42300721c8052080a529007a40805608009ad013b648426b5fa38004e08000ef015d248022080a6d50006a8807e0801a930a5a8c8072307038007e0815265000294802c07648402b81ce92c00a2080045d008f008088080110b01f6b0802a2f5ddc0002119968003a01be7c00187c902c003c0962ea100000c804e08265c70001208020482a20002e080d7830003fc8026aa1aa8002872f438001a08041f9007e4c80120245f0003a42a20c000c2de0dc0012080a6bb005460801208044f900543c802a0fb0b8003e4fbfbc02500810d89001cbc8008080017500e32c85081e5eec0036080281302b38080240800cb92c6e38804409201ed00001080964ac024002e08024f500dff8800e080a3fd004e14807c,
  0x4b00f001100806079003fd0801c062d1802ca080085d004f8c81e82323c4001e080c13300113880240800359326e90802e0801bf700843c803c0802063030e4c800875b4140012033748001e0800de77602dc805202da380044397d800052080ad450013d4808a9ab8e80018604368006204c29400701330ec0018081c05100045c801a0827ae10000708058085c200026729d7c010c11bb0c006e080064d065aa080ca457e3c00360800f5b3b2020820408005ad8d48488234023c7000cc54574801e606708c00081b3964004e0803c6b0006e081a242c36c01aa0677e8002608029470069948046d4d03000380807d4d004ac08016080004906426c8008080374f0014e48036105e180066081417d001b4c80180806343003c4c801e0800e5900206080061463540024096e74005408011ef0b720c80223c60600036,
  0x181f3001928b147c01fc089fdc0134102fd400780800f7f15cd54805208161b3000a98803808206fb000478802e0b02bc00089444bc00120804fb7002ff880280801c2d0403f88002080091d011c54805a22cfd000100636300024080334706ae4880080800eed0045c8801208051df0006a4805a080042d19d840800402d3d8007e08007e159685c803e12d640012a08007091bcbdc801808007d3011c348054080300d0253bc82360fc2c8011e0802a830095c481fe08053870101d081ca08039a705312c80ae260f8000a017f1c0020021d24000d60801d3900438c801a023b60001001cd4000440800c2504c8c8802883cdd8000208d43c000a080034708005030069f100120808095001ddc8036059ac00044089e8cf000028801e0bbc4c000c0801a89059f5481660808dad001608803208015293307fc812a0804eb30003608270c778800074080e17f0017d88034,
  0x8170e9001b308048100000b0800017de1441001e0800923023cac8008061274000a08004d5c3f1e08036080152500171c80420806371006270802619dac4006a0802a010207308026080a51100104c8124080ada10011c4811c080015b0d7e1c80ea08025f7009730828608105cd0002f4801a02a970001eccd4e4001e8a8f38006c432ee0004c022a58001e082054500009c8018030c0c00020804c01000bc8803008007db0c35f8801c080010d18ee80808608095e9001d8c800608011150c0c88805a080071f01b10c80ac0803cb5007e3c812cc8ad7401ec080017512399c8114023e74000e0cf7780018080015d15b15880340883b00096081c36900012c811c0f4184001e08147bf000170809a1495bc00ae0811ca7000360833c0a1fb800e003033800060dfcdc0016076050005608020c3071474802a0800053144b50800a1ce0e400320808f1d0120e8804621e2ec003e,
  0x4dd610008e83e37400600cdbcc00500802e33000a64800408009f500ae6c8024080045d00585c8014093fab9000014805a0f6dd8007270b09400e259c5e0020c084b7af00029880940801997020a608012646194012208001a5016378822e2d389c00d808791c001c3bb254000c081d1fb00014480960800f31016d70801e080061700342c8006080062f00dea8803e0313ac01c208372dd000508801208328c100035c802a19f33000340805e070011b880560818221000334802808023d502673c800c08001390cb72480a8087338d0000b4800c080007f08005b30216fd00240804705011e148098080e7fb0002e4800a023a00004e080305900122480b402d9fc0018081f58500039c8026058e80000a080017f021b4c812e08001b7c5e6f083540810543000238816e0806dcd0062fc81620800cb905eaa8801cd19e5000840312a8001201b41400424aefe00006080003b08002953739750042,
  0x102264002c080ac8b001ab48004081a34b000144807a08091c10001b88058025f68005608260c9000274806009290cd000014803402fe5c0012098580001407f0a800180a4db8006a556eb4005015cd04001c85fc44014c4786dc009002c47401120800059034e60801e23d984006001d094001401ab34004e046120008e08016150019bc81b808000c508000c705d40503fa27f5a000500800c7711a8c080d20bbcfc00340800469023b5c8030027a2c0060080133701f74c8024080079f085cbc80260800083135500800c08027c500687880042e88a00020088870f0000a08028080002f09867080180800fef06d6e080260846ceb0000ec804c08396a30001ec80380808d3700bdd480129d7f18002a08021dd00198480781caaf4003030e5b4001c03deb4003c08051c10003fc806c04305c000e101ae0005a5c650401fe,
  0x801d5d00081c800608003c70088f880300800e950069488084068a90001a0807b0100238c8036080317301795080300800133011cf080600800ffb009850802a08019970123f480342f3004009810385c004e080d7ad002c7881241eb7000032080036d0b7cac801c081b6a900018c80240251dc006e4c9240000488a538047a0811f4b003ce483b008027170007ac80120e86c0001808002b3740230800408014cb00b7188014081d4910001a0801609252c00e408002e31a4bdc803e0804ce7002cb0802a08589e70000a4800608011f51140d08048070d0000280458d0005401ff080008b635580058326fb8000e080017f02c0b48046080099b0fc7e08012135c0c00300358a400143a288400124d1ad00018390860009cb5e0f802aa0807a2300290480a83e53bc00c2baf8c0004e986bc400b413a81c04428a9288001e,
  0x80035f922e6c8012080023b0082808074aa339800102dc28800323d37a4000c0801f99052e5c809608005c96fd130802a0801b4f0c13b4802e099a200032a2fc740214c9b664014008002a100ff1c803015bfe4000a08001e7274b60804a762ddc001808007e100d74480063fc490000a08003e50b019c80440809bf900106c8094375b04007a2ae938004608001b71242e480fc08261a70007a481340805f270170bc806608039010004a0836a8e494c00a2080014b055a2880c206f79c001802c38c00100863d6f0000848024080972b0005648080080e003000c6480ca08003f1055de8805c080db6b000560810c08000170b6b98800e080c34f00158c803a86c4a800443e8a50001c082e18001814887800747a1460004808403a500005080d0046cb000180815b1d000900803008000b33782a0819a11a01c05e80cbc80b00000480340801a7d0018848018,
  0x80060d0097988042080163d095d248020080108505210c801208001e700868080168a2c94004e0800e2f0012d88024100001dc23eb0806c06dea800a20805639000894802608049e7000f8880e26a0dac0002080166f001540801e08002572b32d48054090150700002c807e081b5650019a0820208009a9005db4803808010f3058e1c80280800329884b2c811c08022390015dc81c80a0d20b000014805402342c00b8080109103b0048014046a8400042dbd840024702684016e050ef800083d07c801d8080439300a0388198080046909ae18803c0825165000300803808006117fd630802808000350800a13047341004a0b1f2c001e298730000a0800c1199afa4803c08002dd04b0e480b6080013d08002330de0e900220801aab004adc80cc04fecc001a1ba6a8019c0800f47005cd0841408009eb00b9588024142bc0004401f7180004080033d017df0806e08002f900c04c8024080062f03d17480180c3374001c,
  0x8046cf00039880480811cc50001588012c6aa5c001c08169a50025a480ba0800a7f091d2880120247440012080022d00aaa080680801d9900917082bc080aa1500a72880080801139066b788006080363700db0480160519f0000e42a744000a080ef63006de08018034d70001a035d5c00940801e4f00dfec803e080183500e2e8805e1a33dc0156080004308000bfd52371001434a0a8001c1d43f001e008356ad000210822a08051f502b21c801c257fc4007a01bcd0029e080707500045c806e08021e5007c48807817e348001c923b5000141687a8001c02dbd000480800133018f60804e0eb6d40002361b4000c00800281c15ec080e403770800280801945080c28800e08006170ac70c800601bf8000dc39b0e8002c0801ce100c07080dc0e758803b608043af003974800a080143b274758802408017d503f93080480804783009de0803808010fd04ecb083c4,
  0x39d3800240758a0004e0804b070115748042080001708000b331e00100e6bc75bc004004eb04000e4ef2f8006c065a40017e08001cf0082ec818e3e6d6800580a70b800060802e3f03f324804201fe7800360871d1900006c800808045d900899c8048042c1c00040a3af4002a08000e9038400806603e4840042080c32500123080322bd3b400a208023a7000a78801609a94404760853100090936d30000c0f3818007863cd88000a128bbc00201754fc0184080469d000a8c808c080029501d1dc813e0590a800ea0810e2b00129480301b5e54001c0846d7100011480560846cdb0000408022080454901aa9c8090658eb40008080009d0df4e48004415b6c00800806efb00052c80640800251043e24806c33cd2c0018081524700222c801e78c4c80104898c900076201cfc004e6f62880410,
  0x80098500308480480800463308a9c80606a22c4001a046508034e0f544c010e04b46000ac08062a5004f6880500802f270005f88058080101f010338801808012b91b31c8802402fd0000360226d4001e0d2198001a4f3b34002a778e100016890424003c080001f08000bf45eae50026080071300286080dc0801ca5001698802a05dccc000608001190f3b888090090bcd70000488038080841100cff8808e089f01100006c80300606e4000202afc8003ab3c874000c03603c0056030580002a0933640058086753500009c8086d3bc7002c453f4f804ce08006b90263cc8046113640002c08064a3000878802408398510004608004a0cb1800300804c73028608801208017cb00189c804808002332ac2648024080033701995c80ba26302800300fd128003801c14800240800e2f09f71080040800c11001c08800620022c005a,
  0x8006f1002c608016074574001e08046a9043098805c100640000a08007579ba15c807e08241930000f0803c0804c15001f688090651888000608093dd0012fc8018bfcd8400080803fbf00ac4c8012ad4968001c080006708002ab11d631002a0813b1100083480aa0803217028078808a08001b700c99482080db21c010a080d06f006610801c08014b1008ce8800c0429c0005a092d6b500000c811c08f082900005c802e080012508001bb0c3469016e08002a51a05a4800c31215c003825654400182fc294001e0800e5d003e18801e080d44b00016c807054f1d4003610872001c80460b00342197a24000208006d3008e5880180801525001178803c14cf20001e06605c004c0be62c002c147964000408066f50003cc80180804e0b00249c8008080061f0025e480340c02f4016a0800f2901d03080540801127002db8800608001a35a25c4813208002dd053818822808018b30057288076,
  0x4d6f4001408021b50066d48166080803f0029408036081dd5b000b34800e0800125012f288042080c8d500016c81320800c6101f2708030080038f019df080400815d450021308002080146f00605c800408020510053c480c019349401b031b78c00020806b3900c400800a085fe3700015c800e0837f81000350804c08028bd006288801e0eaedc00320553a801800801bbf0011c881b008000e5080015d3954b9001c080048b006c008018040590000c08000ad080080501ae0900620802077013c4c82380800bcf04860c80d40809b2f005e7c82e60800b6508b41080180802f4b031f2080b408001eb07ccf8803609852b500000c800605310000020805b870004c480360255b0000a04314c00cec2236000d60800419ab1284800e0800581080076d003989006404bb1000900ad6d0002019189000060801e4d09a5c4809403b19c01d60a3e50000c6062380660080013d049e28801e080023308c02c801e080164f0016c08030,
  0x80321d01a1bc85ac08008e901405c801073d76c00a208023510436988030ca6698003209b494002a01f9a000122becf400280817b9100072c800e2fc53000120800a750027c48028020ea400fe0801979014c60801008001b100f780802c08006a100b9f8800a0800d551ebf34805635efa8002208001d315089480300800f6b006a8c80262f8b68006408004e108005ad003b1101560801697024804800608003f1026c58800c080044909c720800e080033700517480120a89a00046bb9fec000208007611e6a7080042cd978003e080015b00f4c481f80860c0d00004c80a805374c0006051940028e08008a5042b2c80e2080040f0ca920815e0e99cc018608004a903b368808e08000470b589c801e07cec0006e23380400d099df14002020a45403184f5f7c000c08003fd08ff2c805810f2cc003c2836bc001eb371c8001208b6a9700003c80c0,
  0x8014b70df7488004080020b04e30080060805245000a5c800608000fb03dc38803201a63c0076356aa80024097e9000240802e2500b178808c5bf550006a14d8f4003017cea4014008b49af00002c81c811981c025c0801b310016a4808408001df022344806801b16c01aa08ea113000028801808005bf0c10188018080e3fb0006f8809a081ba07000a44803c1991c40096136470007858d0a00026049ffc006c1c4a2c00480862b2d000154801c080496300876c8006058f38001e542364003041df240006164a00007808008f900e250807208122d10008dc81e00800af37c47cc8026080050b019fa080c6442de40018599af4008a0207b00040080012503ed9080366a0c4400020801625086060803a29dcb40032086a5df00003880043bdd80003e080303b001b8c8042091280006608018eb0049dc81180800013080004f0c04bd4008,
  0x409b8005a08024790f13e4801608dd1050000488042043bfc00e0080143b06346c81d20815aab0002d08018c71400006008000c50da34080685be17001302d57f00398a2146000a60a76f4004e085b78002a0803217084c84815c044d0c003204a0c800240f40c0007e0922ae9000034806c53f104003005d3f4000a0800c0b00a668807808002ab219648802c0816f39000b30805a994cdc001c08320390000e4802608000a303d0b880460800abd015a2c81b0080018d045f6c801a0802467085948801608000831bfd8c80300800dff04e6fc8042080366d00121883d408032b3002a20807e082984f00026c80a81f081400f60276380010080652f0045d8800c2ed850005a0af7f4001a5e331800780801d890033c880400843bb500004880442cc1d001863770e400c0402e2400109e5b840074082cd1900038c80880804d1b00189c8152,
  0x610f2c000208007d30198b880060800ffb00896c8036cbb8100024080009566767880a01466580002082970500016480be08008bd021f188062089d92b000064817408021850594ec825608006ad02b4d0843208463c003608000a3046080801804d2500060085a7ff000030801808006490142e080ec08050e3000458806007cca8001e030a4c00120434f8007e080ca8d00176c803c5c3e9400ac037dac000808005cb003f04800608748c7000080803082e320002e0809a5700339c803e2336d8007805ad48002263141c003608001bb080061700b0e9003c08008053a8b70810e08007553a0e0c8290080021d008bfc80540330bc000c0813811001cfc801e8f17b800b4080003b421850806c080048b004dd88082080004307e8dc801a0810d81004a8080462ff3ac001e080316105b2d8801a0804c73002fbc8190c45aa400300815f9b0016d4805c03712c0004cde24c0026,
  0x584cf800ac080352d005cd0829c080298f0047f8846008016e1001c3880203fddd8001614ba94006e13c010004c0800745043ea8802a08016ed0087b48072080a4ad0066008068451b7000044562b8004201b84c00ae080038b007d88802a02ad440060028b54001812c45c003208010a512ee60801c01d32800320fe12c000c13e7840088080003d690c6c800806bdd400ae0fd0d000dc08ef819000018800c080fc590007e080440ab3b8000c75dc00006439e62800620f8c84001208001eb2f4b30803c0635d800660829f2f000404817208003f1127c9883908ce1b80152086c5710000bc81ae08190630002e8801a0801c2b0371e480540803b530004b4800a0800115773118c06c1ad9c000960800119160b84803208ad96b000050800a01cb9c004e08039b3003f0080a40808af50126f8803a4eb04c00020800373009140800a,
  0x20c4c00360800241080044500718900140831f450000d080240800259026e5880de2ae77c0438048974003abc7168008a0814b0f001ddc801801faac00660800e75001ed8801408169e1001d90800608179f500107c801e0801499110d2880d00981d80048080001d094ae8803c1d24a0014008008e1013060801c0b4e58007e080478900590480b02a7bdc0022027fa800aa038a44008a0e4220003a04266c00c60400e0026c081a9a7001c88801e080abb9002f0c801608057af01b4e080a80419d0021803da60003a0801a7d023ff480600e712c000e17c510002a08036d1004f34804e15d5a00174311e18013204da9400340800de72bbc6c8026080033d241b20800cbdbcc8004c100001f080003b204e71000c08a45af00007880180787680006094854001408008e94ff81c80282f529c0014080089b005e24805e4629c0002c,
  0x800fb311c73880700805615000828800eb3cdac006a076f0800080850ef70002c8808e08007550a5a5c8038019e4c001c0807eeb00519c8014ced1c4007c081c91900008480120c40e0002a06bd9c0030080088304e4bc806e08004a3013c90804008f91000d8046320015c080113903c67883187755d8002a080062f0051248078de1464005c02866c0028086485f000024819802fde4029008008bf01f264800a0c6378001808454490003a880020819111002504800604ab2800ac0802cb3000bd0803e080d141002dc480180ca9263000004800c08050b7003ee4801e08006cd0180108066055d9c002a1b0070002422e4a80052080da77001794806e08b30350000988012080253100350c801c08004630079bc800208000c706dd08807808000f108001c111d0c900f408064c90063f08060080017f5f7030816a49790c00a0098a89d000024809208014e300fe48807e08adfb7000074804c,
  0x3d576c00480800dc92d8704805a08105e90039b880220d911c002c04be540058080018508e74c807a080808f00060880fcc66dc0007c081e22900019881fa71705c02c208116a5001d1080a8cfab00018808002b3009650800a13bb7c00e423e8840054080134300d56c8060080a187002a9c804a0803857007258803c0800287006fa0801c08000430360d8800e0801f91002a64802e080063d080076d002df100200800c5b001e7080960801f39028bc4800608002a501ed2880040812175000750803c227358001406335000960802581001c9c801e0800dc769bcd8801c3e96d0004e080055700c69c80560804a8101efe8803c02a2900018080052901bac0807226ae24008a080116f0ba248828808054f701f1488312609c2c002e08016150406c88366080092b8932bc8020dd4de4002e216270001814c8200012281a5400180c9954001803d97400140f6fc40036,
  0x8008270038d0801e068724007204d3d005e408000493c80488048080268f02c10880303abda8000a0804045000924805036dd3c005454bd44002e064aa000360802a83084e948050080a3db00230c8030080018d99aa44801608020ef003b58802402814000260801e4906cf8c803484b214007a027758003408036bb000450807209644400249248040014303134006a08003fb006108803008000b51e73088006080006d0f2ebc800608016e5002c108050080042d033c70803c08df680034080f35f00099080080800b4730ca008022080025992001c82fc0811a4d001534837208009c7001d6081b00839e7500008081020800137080028d03eddd000a0800517005988807825708800120980f1100000c8018080ac57003d5c80060424980090024e5800140800cb90cb450803c1035b8008276c5540006080d261002a78800246f67c0064080290500c1d4800c1b14340014,
  0x8000d3091e0c83ea0802f7500981080380255800064052e18000e0800f4d003d1c800608001df057ad0804808000c50800133028401001c08000590351d8802c083ef4b000290800442f19800c012fa9800d43869c00010080309102a060801463c148006408a63000b60806d39004c0480180800ab50077b4806c08034ff01708c812a29092800ae0aa2ec01e808012fd011c0c803a08005cb0061f8802c0800115080014b025571004208005ab5c8384803c104e9c001e03efa802b2417ddc01ea85f2000158625f10002208177b300014480549d7d840048080101f03edfc800e082546900012880b8080dccf000738801a080083f009ff4800408092d500f414801e08029230b9970801a7762dc006a08010e7115e7881b8118a0800900800107031d688066044d0400540800f0b07ad2c80be08ceb8d0000188024086100003c08195d1000168800208002f50061848024080bee5006fd48046,
  0x88355500007c806404cb3c00300bef8c004a0801319005ab080460c4d3400380213f4001c0bbc440056b109b0029a080580d00fc94813808075fb000304800c08de16f00001c80463474d8018008a41b500001881d60800ad906d76c81920800a3d012f98810270214c007201a170000a08000b51c6794800c10bffc006812e4ec002861166400200801127034864800a08010a300519080660265a4002a080201107965080cc073608000608089db002f7c8026080e0f3000220801e08004bd557834801043e9fc004233e8800060080128f050640806e240374005a083744d000550803a06e8740114027b34003608001fd0dd5c8807259dda4001e080044579534880a80f20580018080260f013a5880120800223c6dd1c801a03c970001808527cf000100801c0800f5904d9b8803608052e5027234807e3d48200138080f02b005fd08096,
  0x8015bb000d0c8048080642b000404801c08150610023dc801426e42c0052c952b0013808044c902b500805a0818017000f0c80260809b95003e00801e02264c00941e819c0036a7217000cc06b0b8000e080116f1a2f04800a0800607b48328802a080abfd00656480a808005510054fc8038080c1db00016c8006080059f1ff8088006682acc000c086b7250000448030936674005408012d130ece480360313f000480800737395260801e08074dd0037dc8096080004f381e6880ae0800d5502f21c8046081e8350009f080ae07be7c0032080402b000b50805e616ca4017c10951c01b40be284013a21d78000163b027403d20a77f0001a0871e8700007c800c0850a0100008c80f008000ef0641a4c00c08027b90007c4803a681ca800440cd6100004080838f005778803e08000fb08001d301afe500640896f4000e084ce8008e08001b1017e4480186d4f640008,
  0xd9f718005e03ba0c001e08001190dc2c080060800851024e048020b7279400a80800107018f94802424f9ac001e08012b3006a60806a080065b4f482c80120801b59012e288056080448f000994804224669800040805a2f00561080060806fa300558c803e080013303fb7880100803263000a98803e67b2cc0070130a6401100801a690068448018080334100461c807003ac14003e0aaa4000161fb8c4005035b21400e408058d5003934821a060e28010408018e50217f083e2278d9c01023f3dc80020082a99b0002188018032108009006caa8001008032cf0007c880029d446400640803413000dd4801e08021a1022470808aae960c016a08000ef940fe8801c080f0e3000150802c080150500c5d8801208001df0256fc800a0804e37005dc0800e51221c004008000ad02420480320802a830b83c080d8080035502f930810e080b311009c4c812a03a6e0054e,
  0x8086870031b0808a080358f0030e4803c0800e0907f68c804812eb5c006e0815faf00048880dc080020b007620801808000fb00eeb080085b36600034080396b000498801a34126402a6120938000a0890dc050a976dd0005c0800a7508dce880961466bc003025699c000408008698d80f4801a73c9100004080350900f46880300b4d9800020710cc002840c8e40008751ad4004008011c3001f5c809c2757cc003c0800d4f0762b48014080374f05503c8016140040001405222800060802659001c7c80040800fb308d5ac8024080006508004450376ed0042080018d0218888012084bf4003c08010e700eab480069f1530003c080078d001ed8801e08007eb010dac8056070370000602fb3400180852a9500004c80fa0800305610e0086f0080394100f5a080483fcdb000780801d7b002e208014085557f000058800608029f30a4474802a080016101a6088030,
  0xb0cc000a20a6f6402a608166db002350867634593c001e080031d025cf8804aae9cbc000608000c108000fb05438900100a2be8006809f5080010080013713981880322f024c001604b2e800b40800af3004fe0808a8541fc0012080136d297ac88014080024b03f800803408079cf000258800204e824001674fe08005a0801a21000b64803208138230000d08022080018d6f87fc802a09fdf8000c08023bf000ba0801a16d944001007e06c0074b6df14000c084863d0000a480be01b390000208000bf0800209012f1500c4147684018e0800115080043f01a63900b4027640042003e4800114082df71000848819201ce7c006c08ed9df000014803a036d68000608001d303090c8030d063d4000c027c9c0062106ca00012080024b7d0924805a080345501de4880582cc8c8003c0803e11002ca0801808014d502d750802a080280d00159c8006,
  0x8001330192b48068082983f00013c803a0802965064938800801d54800103442f8000e028b1c005a0803a31001408800a08002f90856d4805003e6bc002407693400e408057ef01e9dc8010021ef400680ed7dc000a4f5450003c98761800da0800d2b012214807608005e7224148807e08078e5014b44801808010c93402fc80060800611032c40814a024ef406ea9ebc980008080137b0aae28804835cd68001e01f4a400e2080b915000528803001a1180048029388001e089665b00003c801808447590001d480120802f0503385880380eff9800423fd58c005808006ad0021b48044080030100698c803a13ab98005408015110010b0802001f3900018081093d001a0080820d48ec002408e821d000054807408165b5000884800c0539ec0034a739f4007e082027b0000f0800e0800b8905728480360800af1009d88800408002770063c08080,
  0x80094913eb88800e0800bc3145a548036035830001e04530400dc53001c000c080008908001610cc7a5005a0812407000e1080087f78a000823a0c74005613807003700800fa1035910808c08001eb01bcb8804c068a60011c6c002800780677a8006408546cb00021080060806209008cdc801409ef5c0382080013d077d188014031df000280807faf000480800209617c0066080128f000e90803c089b28d000088800c0800eb709f620808a080158f024d048028140844004808002a57c8b0480080800b6f00162480820800d3d0c07c8806c0805d0b0128408012022cd40018080669700d38c80244639740038080287500fd1c802223fd9001aa14bd7c009e21466000fa08013810b50748038229f5400342d50dc008c08001c900f01484f60815a0d0004b080120803bd101097480b40e760c000e0e07f8004817ce280058080dae70004c88006,
  0x8004a300aa78800ca92520000a080540d010d34812228bd480214206fa001500800d8b18f240815608114c50004d4801a08001f300cce08004081ddd300049880500b0941f000008812c08f9397000020819008038c900c9c080480801cf301dc108254080006d7f2ad880340800f591b2ca0806208063ef001cac800c080035f0c7bd4800c08037f700af0c803c080155f00322c8010081441300369c8062080064d0069b0800c081b6af0000c88016098a0f9000024802407d01c011a081acfb00159081c408012af001a48804208249430002d482020804325020a00800c0c03d8007e044cdc000e12bef0001e0804fcf00a7ec80460816a41001a2883f8053c7801ae080101f00909c8068835114000408151190017648032080038f00bc808040b41500001401e608004608005e71ab2e4803c0802ba307e4ec80140800e9b02db0c82102337dc00b2a53438000208001c1a88324803408131a1000204805a0901dcb00001880a8,
  0x8c5d500042082893f0000948010080370700051c806c0a488c0056081758d000fb8805208001a300dd7c80121419c0004859ca90005413ffc8000608012230365c480720803745002fe8801e082b35100014480240802a730aa8d4801208000950507908002081f5fd000104800401a04c001834845c0072081246d0014d0806008001b102aab0801a04b994009a80fc8800180801e9500235880bc08012c10a258080661bcb6c020e02da68024e4bf79c006a0800ae72b95188008083226d000148803a0800223080028d00f4ed01b00f14c4005a0802ea3000db0803c083a94b0000a880b6090e5b700001c800a0801ce100b238804216d0dc00140846b170002e4803a0804031000888802007988800a0080005918eef88314081067300539080ca080035f22356c802042ae5c0012d54288003aafd7e400200801229000d0c800c0806713011294802a080236b0060588022083154003e,
  0x8000bf01557c800208005b3002938808208037f301ef548002085db0003006bb90001e0800eb70015ac805a1a8900000c080f6cb0003c88072080caed00088c8028031884000218d7b000b80802d0700b4c080b40805d47022848800e6b728c00180800347012b5c800c08017e125400c8072080017f012d70809c080089b026df8861c02cb20000c080110523d7c8805408047ed00216080500800757002cc08022081212b000b1c810e44e6e0000e0802cdb0012a4801c3799d400504761ac0036080f5510001008030080028101e260801e0800f4f175bac806a080013d08002390280b1002448d45800080808c8f000818800602ebc400180829e970006d4806a080128f002ef880d8080024b08003a102b429000e352c6400820808df500031880240669f000c608048b903641480b008011d10533e485e2080206902bd60809671ae2c0076094ab8001403b9e00012081c4630000dc801802300c004e,
  0x1216d8000608043ed042b7480101f9bfc002408005cf005c1c809e08035e7002308800a23bddc001e14adf8000e0800e2f00b14c801c080236b00120c80623f5860000abdea540054080326f012b6480b61c4b2806820801813003e1c81ec080cdd900258c80300283d4001e080013d015900802008016750020c080120333c40018080017b08001af12eeb500760829ef3000d80802608000e971f4448040081123f00438c80a803d9ec0024022644000208000b37d82c88016081e62b00090c8032055478001e201c4400a83ba164000c115e8c0030080051bc4762480a20803491007840807e3ef80c008e147dc800360b202c000e3fb4e000180800df31d507082bc08001672bde688030080035910e70885589240d80060080cc430022c880d232a33c00121da1e0003e08174bb00232c804c49230c005408000c708001a502c635000e0b056a50000088016,
  0x80b68300046c80881f9a64023c16da44069608000ad0380f080040240d8002608bcbaf000014801e01bee000160802ff502f46c802008230b1000194800a08026dd005520801a861d0c001e01da100076175cec002a05e83000300800b29851cd0802a536c7c0002080031d0cd0b88016217464003003c4a4001208005290053e88012080f74300024c800608013430c2118804401a330001c059bc800020c915a3000004804e0801c8b04bf28805e08031f70141248038286aa4003022b61c000404f98c003c01e6fc0012100001f0e305880482c6fb8001e0c092400d202f6280030180000d65fb08801808046c700eb0881820562ac005e08028bb00661880260802d4308f9ec822e0416e0046828c61001e09823f0001801a42000100800013112500801ec8b3d400185b5ef4003008000e301a004803e,
  0x2db9c003a08238190000f0802c02255800180800b5d002b88800a038a84009c067f14006e308de00006080d50d000794805e080139300a098801a080224b001874805a084c2d700005085227a021c001c08049e1005f7c802a08045f50460e0805a036d74000e0260b00046080083f0366e48014703a44000c0b05cc00820800dc9009d808066080a3af0046a4803e0930e8003008009c70054e8806c081be1b0014008036083b377000094836408f84610000248002080148d006808804c137c7000c60804ffd0017dc800e36e168003008001b703423880220297b4004208021fb000d20805a080045d02475c80200835ee5000074802a0800869002848810c080025f080079f007201001e08001192435dc806e08011e70f0b48802a080063d753524801039a56c006208001150375108022119d84004e08000ad088950801202fa0c002a08000c1080022d0424c900360d4a3c002c02c41c00d8,
  0x3afc800c84ff13800040799b00024110d48006008000c73ce80880542d2e20000e080f11b000db4802e0d96f80042036894000c76e48c00bc04202c011808085cd00684c82c408058030051b4803e08007b5054ce080180a4570001c0800a3100da28800208acebf0000a4800a023ee00054081c03d0000a8803808000f1010fe8801e080d3fd0004ac8402194a8800ae0f4c3400300803481004cfc80240308ec000608008a51bbd8880240800ffb5447f08046080ea11001194801208002e3dd75408020165d0000280800137c877b0800c0eb428002a7e509400500582ec0012729680013c080060703ae788308066a78006c08018550021e08048041530009a083027b00005480360816361000ed08012905f4c00201cb6740052080090551b5688060d354c8006201ebb4002e0816da100010882ca1904340158,
  0xfd2b4008c080f78100143c80180800aa9185a648018b1e8fc006058e5ec01661a0028004e038d240050080090709013c80b83afcd401800804847002a9c81280266a4003c080061f00493c811408001c908002e70137cd0012174d48022c62e7d000e441839800380805dc1014498801616cca401b81ee894001c3916bc001a080085d02f63080042cab88002cc70cd0001c0800871047bf8801208001070487d4802a060ae000120800bc32b3f448038b51d44030c0bc6d402b80807ef1006e8c812c01b5e400e408007bb0d02a4800a080188f000cf0800611e67400680c5106100000480e208d256f0000308044257f0800660accac00764fea50002608057d100157c8016080010f39ae7880481759680108055a58002403e4f0000809c080004608005c9a94b5c8006082e6c3000a38800c021ed00054,
  0x800f07002410807c08c4a8007a27b99c0096081c037000f2883a6080031da4aef48006875be0002a0811b3700032480020800a639b0e4880e40800f430d40c0800608008bd00a6c4807064d8a400020802fab01d710802a080293f000ed480240b57840012079d9000462295b4002a080036d045ab0800ca9d53800380800c2f04ebc880483edd4801b010feb80390080840500099880722ee83c004c6dccbc002c02a98c000408011fb001524801a0800c91288b08802e19328400184efeac00188e116c00c60800ad90210c0801e056a54005a025ad00108080220f0345c080620bbb5e900000480060801afb000bf0806a0804e79000534802c08048e5001f6c804008001f708eeb4819a08004190aa1d080882db10001285ba2f00184064698025e08000e902eadc801a833008004c219120002608019510049c4800c17bd6c0118,
  0x57bcc00a608000fb134fd08002080157f00f08c801608027b9003d2080080809a4f000af0801c089d6090000a8802a08024d7001be480020804aed00464080420801c2d0019c4818a0ce448009e0476e400fa0871203000168816a4d8a24022e080317f016aa88030080042d6f08188006cbb0e400421099880046080085906c78c80ea08007eb12844880a401d7d0003c08033cb000e0880ac0800d0f033360815c08093190004c880680801ad7001118802e082b24002a080074b00a0c8813e01d3c401620a40580038088965d0000388022a1be9c00200800e7d3be06c8006aa26e8002a080429700352c801010f47c0018027c3c004404ab64000404f0bc0108080114703cc3c82e8080013d0866ac81c20801c8b008a90801a08009d901675c80600815401000d3c801208000b5023b48802a080045500a33c807e2e6fa8000a0ea4d4006c0802e97001f8c802c0819b9d0002b4802a,
  0xdb734c00b83965c4008c26ae0c00100802851002e2c807229f100000808046430014308046031584003801be6c00d20807e6b0036d0800c122e88006c083d085000260802811d810009209c7c4026a511208004e2bdfa400905d28dc006a0802e570404e880540b2920009c3ba67800660805c09000e04801208290d7000348800c0800c2f2ee660803208018b304fe94801618fbd0009c080546100cbe8806e4cfdec0012080729b0003f88040080232701306880a80800053041a7880b4122be0010408001194373f880760810519000a4480ce5b96700088080014b08160082fc0802c59000628804608011c53492e483c818ee34000c080fc37002bf4802208013bb08edd0800e0808ac70052ac80520801807054690803072c330003201d8640012080024108005a7014169003a0800f4d00237c800c65bbfc018e0221c00040da2bc00032,
  0x809733003e24801e0f3938001c08021e90994b0800844df400046b986740020081706500038c803a1e4b0001620832b6900011483d80a550400720800b5732536881ce03d014002c08026ef000c8c8072022ff0000a10caf400620814395000208803a083a1d70002ac80920806ae7018be080421263bc004e801940002808020331423b0805608225fd0002848006d2e7b8000c09286a1000020802407a038000c08014710d19c08012096290d00001c8022080201b001de880060d7d5400920841d310001d8816c088107f00003080f03df110003e036f4c0046043968014a08197690021fc80500a468c003468465400140804aef00061480420803f5f000b60801e080026908345c80420502a0009a142b6c00921e528800420828e0d000a64801e0c5d2800342156a0024213388c0130080124102e62c801e01ddc0001a,
  0x976cb0004808058ff01440080b008024d70215e080040802fdb0a4c28803e10de240036024170005208005db31b1a4853008135310000c4800408005bf092a9c80020802d4d000ca0801c0804fd900cdf880500423c80088080065b0c7278800238962c008e0800dc7003f788002082dc1f00010c80400804d2f009174802404d3c400120803db5000408806604a034000e08182330001c080f0080023b0f84a0802808745000d41805d8008e03c90c01e20a027b70000088082c006b4007e080002f20b908802063b1f8000c70b790009008001c902a0b0800a08001eb08005cf00f09d000c08012b301f464806803b1ac009a2b31a000062a87cc002475c72c0026042c40007e02dbfc027002593401e6165a78003621280401721cf75800240cb88000b403e5380018080051102fef8801e40de140068080341306941c800c,
  0x2a8f000180869cb90001a08054b1be48000a01bdbc002403201c0014029044017208006a3027c308030080413f001a108038080013701ba0080960321740006080079f1d4e38804c5bf95000ae02fb44005a08000b30f7ce0c01e08aed6f000024807ea494a8002a08007574aad148002082cec300047080544a1838003408002813ed780803c08006a111df788084080085f00de00803208009f7039914806c080f2b30009c4801867bdf4018c08014cb082244800413e93c006c8eef0c00980800137080016708d97d041e4772d0000c080015d0226c880200800a3d002b7880120884dc7000064809430c66c0036082eab900006080600446a0003c080094300f888800602d54c001e01bde000ec17c708003c080098f28d1b08028035700004e08033a1000714801a08090410002b0802801e7200008080065301cdf081060800cc701530c828a0458b00010,
  0x3140080064081e21b000d5080f80830abd00014082ac08004a909ebe8801c0801669002b508006081d6e70000cc800e0aad925000008805814a348003c080011b080040f0196e10066dce3fc001461bb840012080015b08001c1163ac900045306400026382c84002a0800565871a20800408001cd03b5c880a40801163141eb08480a33210007808066290018e080300fab80000605252c00d6080029500b868801252766400021807600016080602f00381c8012563490001406947800820800617005304806e080090700635880b40802a250036e080700cea00003c0800065125b688026080243d0253ac800a08011ef00df68803e16ebfc001c3a6dac00840800e950011dc804e854eb000240782b8000c080033d751a70805a07edec005a080d0e700016880e00711680576a8eb7c015032aca40070356de4001208002ab62a498807203f12c0062,
  0x4d5c0c015c0801d7100125c81b016436c000a162978004202b524002408089b3000ccc800638ed7000182548e0008608015bb001ae480a008012d1007cbc8216080621d0047e8806c08001a36f54f0804a0882ec00220826de9000198803e3ae6ac008a0801efd0424b88034080007109e700804e086461f0001d48002080067f2337a0801211be2c005e081875d00018081e00809ff50060c0806c08005d5005b68801808d60cf00001883480800acf003fd880ce77a9d4000c080008b12896c804e01bc38000a080008901bfe4802608058b50009e8802a09c914000a0802c570008708008080002b05ef00802a08000a7080025f024acd0048080062b017ec480480828c87000b24805a0804be501dac8807e04a164057a08084470007c8800601fd7c0018080474b002124800227b6c8000a048ec400ba080011900ea6080020811ba5000c64801e08011c3006620801c8900580096152c640002,
  0x82d86f000064804008008ef004dac8078080156507c734801a5063d800585d7f68001408cf30004c0878dc10000488060ab5838003c080028d01482083f60801a1101a91c846e0800bb70369d880200805713000488800408007550081f0802608019a301d4bc801e444c98001208015d702b96c8012080ca4b001700800cdb99f8001e0800bcb6c84648022755898000e083e40b0000ec8054d6ae4c003a1b189000141c0ef800660abc14003acb2578019805b9680014083807b000250802e080007102dbac8008080a23100b17480280803a67003c84801a247d80000c56cae800220416c4000e0227d8001608002d702e7ac81b808046e500d26480ae0802e9d0895f082c41ec9f80078080356f01ce2881aa0801c4b0012648016080035b0057a88030080112d00172880d808432d7000108801e052b24002408174c50026ac8014080d4050002e48052a86a080032,
  0x83be2b0000f0854008010b11c3650818caf4bc8005c1d36000046080082700665480081b9694000408082250013448024400000368dbac802c0801b230014ec800601d5100064080c937007b48801201da6c005608610190000588036080de8300118c8048080092507d3fc801c080222b0006b48032060f80000c0800b8d018358801c0802ec102c2b080320808cad013604807e0964dc5000010800601c534003a080058f253ef0800e08059450004cc804c083cb7d000264801408007617a5f24808e0db498005007334802160805d5b000bfc8646080004f08000a70348010020080001d45b5c080460800fe901c53c80a80802abb00a35c803208001a501b080801c080061f076608800229e3ac011804950c006c63f33c002c523f94001c080072740b834800e4353d000127ca69c002801f074003e509c600004080b0510042a880480800083080019919c789002009c278002e029a0c0020,
  0x28514007203c0e8002408003355b88808018080049d024470805423d9e80082080033709edfc802a2bb51001e00800151131cd0800e07e9ac004c080011b051fcc807a0800f4707dd68807602a33c0002080003d2922688030030fe8004008015970015a8801a0800281053aac80cc08009d900e26c81f20870543000038805208004c11a4f8481be085462b0002a88040080022358819880187a9a7800668b8abc020007dc2400d808007799e01a480ea3a5f080082080119b0053648084080a8a900a8cc801e025b0000ae08001cf00de8480020843b53000320800c49e9880096194f0c002a7de2e80058080817f011fb880480801ad70e80c8802408000490800373093a81002a085286100024c804812a28400aa133da800240805c09000a0080300801ae30f2fe080482075b00096245414000a05b1d000e008015430297d08094080009d65eb4881140ed5400138,
  0x800d210015bc804608009eb178110803c08018d1005dd88012085106b00012c800208000a70a50d08094080064da6d17880aa16ced400523ed750010216d94c00982f0294017a985af800cc11b8b00012080004fc20864806a08030d7016278803e187a2c000c0808a350001dc8084080496d00e14482683bc7fc008608029ab003fe0803008b40000663345f400040802f290222fc804a085e4d70001588010b824380158b609d8002e0865057000024800601b2a0001869bdf00032026af400102816340042034d2800b408004d5212dc0805008000471a1b20800409b8f8004a08002ab057ee482d402433c012e410d80006a080619301f0a48062a52ee8000408008ef0062a0800c5ca97802b2080058130a7c4808a083a2fb0001b0801a82eebc0052080032b042b588014206b10002808004bd0b220080780800059080009d1bdf510032,
  0x425ac00a2bfbda000ae193b0c0086080038b00e3688006072c74006a2598d800fc51b46000321055b4002a080024b006b7880960802e8508aea4804e0825f91000260802a06eefc004c44e47c02f6080214f068ba880422b5bb4003608056330004b88136125a6c008c162c7400068448f8001c0800e8f022e3081740805aa100a8a8801a080346d026d2c8036021f680094080002b19926080601f03e0000c08007db081d08801232d39c000c08000ef080015104e80540080227fc00180802dc5002b94802a081c73b00014881a20800493080055100825d0002080cee7000250805a02201c00d830319402d069a1a402523e822801a8080037708004eb006049000c0857aeb0001e0800c0808a8500943880500893a27000068803c080e917004cf0801c05d0480020790078005818ec28002a08012710ed204800608001bb0104e880205be2a80066,
  0xe337c001808689410000fc803c08060df00f2c480368756d0003808004cd0064408046065634016e58cab80114080002f20fdf0818860aba0008208ccac00440811ea300017c802a0e684000dc021af800780800c9539f708805a11544c0002081d42b000620801c080010708001a5033b890026244d5c003408018e5009b7c8032096170003008010c9057fd080300a0935f000010804c080010d01282881a0080020908007cd00b8d9001e021a34001608014bd012bd080a20801a0323d48c80620800b0332d568825808002c50f0ea880482d6a88004cc42930001e0804f07001eb48090080127915a8cc804e08005b338f9e88048083cd81000048804e0a3304b00000c80b001df2c0150080bfd500040c80d6080472f001f208006080305b00096c811c08013c31abbec809a084ac570000a8801e080025900a5cc80f80801763002f448144650d7c00c4080025701395c808a0988947000018804a08028970be1248010,
  0x8c2b7500003c80328c36600012080043f161f54800c20dcbc00120ef44000280801f0f184e90805a08003b3023fc4840801dcf400203341240024cbcaac000c01f66c000c080262701501480060815d63000c28800a080655f00bebc803e0801a930052a880b4081516d0007d080ac7dad3802c40800ce32373f081d0102a1000040800371008088805008071c30059f8801651fb1c002c1ded74004c8b511400a202b96800200800d030cada880120659ec001602b1b8007408018ad00343081fe080016701156c813e08012bf019918804c0296a00068af0d50004c08015c507d08880620802f45002f2c80760800463007a588018278f2800fe08001a3039ebc80a60801aab0095d08062080a83b00712480d802b9dc00a0080009d080026501ddfd0048673f2c00aa080010f0800329015ce900a00af3980018080955f000978801e080011b05f40c8062083602b0003888142,
  0x567f60017c08002a504848880d20803cf7024a2482b2080057702d1a0803a7985f400120802ac50056b8801408030d1006c20806408007378c2e18802a08000895121b4801e0224b8004208001015b0adc802c08001250f2984800a08003cb00b0888030085ae93000078800e03c4f40042056a6800520c0eac002008002510336a4800a0815f670002a0803608085eb00075c8002069230000c0804a0f00074880100800a97004a288018975be8007a08004fd05de2c800a08001c1958740803ca1d048011601ed3c001e0809241008ae08016084439b00039c803608008ef002b388126080a3a50002ac82fa021be80600080027708003c700ef89002c080808d016a908004084c94f0002e8800e42da2c002808006d90244bc80025ef91800420801931004c7c8046083ad9b000168802c081f9f9000dd08018081929b0000e0803c080065b0139d8801804172800100801c8b134bf8800e0801c55014dc4801608032350201f08006,
  0x800515113a788044080215b162c1080780b45e0000c08108800581f2a08007e080083300d2fc8018945ef400480abb1c004a1c90d8000a0abe1c0072080340f00a950801a26e87c004c08005d10058d48176080035b004ef880f40884b330000908024080025f080033b01d68900e069003800de0828ed1000dfc81fc0dd2440018080036d016cbc847608f2d8002408006650043d0807c0d33f8006e08010932261ec80be0402c00086080062b01402c800c7a69e4005e0800f670abf60801208396eb000174801e0800b9902cd008012080017532a5648020080316709ea2c8028080336b0155c48026150e00000a082dd9100021c807a080202900d2b880a00800c776e42e880660a764c00aa3ac588017a539cfc026408002b31ca314807c91f13400ae23e00800302d6f18002620fd5c005e7c8ea00038080045d006730802a080445100170c805e,
  0xc2d22403240800ae50c7edc802202208000140800239016a98800408003970686d0801a1c9654001e248aa000060805b3d007b4c804008049d30097448018081db570003e480420800251169ce0800c080058f09b4d8802608000c743d6e48022087301500004880380e62d802f40d7fe0006a08000df01674c8020080c461000634807008000170800089441ad5001e952ad000060800d0f0401dc8012080ae4d0006c0801e4f539c0054cae30c001a174cb800b4080013308002c501474102580800371013030800c08007b5426aa8800a0a98e40098287654008e08032990063a88078087dadf0000a880060800ae701ef3c800c1a763c000606202800680804fbb000bf880160800b1b003b1c804e0802c0f000ea0808c087d82d00015880347834e00006080b0fb0023dc800c0801b91049d4c80de080022d0800a7500678100c20360d403ae080019102cce08064,
]

theorem S0 : RSFrame.seg 52999839000000 52999839998474 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000410500005555511555541514555414554514555555555555454555555554515554515455555555555555555555555554515555555555551555554555555555555555554555555555455555555555555555555555554555554515551555555555555551555555555555555555555555555551555555555555555555555555555551555555455555455555555551555555455555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999838991808 0x0 D0 7690 = true := by decide +kernel

theorem F : RSFrame.finOK 52999839000000 52999840000000 52999839998474 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000410500005555511555541514555414554514555555555555454555555554515554515455555555555555555555555554515555555555551555554555555555555555554555555555455555555555555555555555554555554515551555555555555551555555555555555555555555555551555555555555555555555555555551555555455555455555555551555555455555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999839 * 1000000 ≤ n → n < 52999840 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999839000000 52999838991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999839 <= b) (hhi : b < 52999840) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999839 52999840 RSData.cov b hb hlo hhi
