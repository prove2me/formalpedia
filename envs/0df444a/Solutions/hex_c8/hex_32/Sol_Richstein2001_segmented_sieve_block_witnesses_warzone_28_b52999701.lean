-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999701
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:39:28.954673+00:00
-- url     : https://prove2.me/submissions/ba7c35f5-ac78-43e3-b531-64392566b994

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999701. Every even n in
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
  0x80bc77000d4880221d634c00080809113000e6c803a080008904be10804a5824cc003a0801f0d001c688084219d80005a0632dc00c2019f4800701c4f5800266b92640028b3c6dc0020080011b147e2c801e08004432b3e50801e0724fc005e2ebc18006008009a903aae880320804ac30169cc80660804efb015b78803c084430000626536c00a60800fad085cf8805a080135d0d284c8114080015b080036d02a95502fac42be8050a08001eb065b2c800c080028d043cbc803c0800f670038ac80269d04380006027bbc0010c9df14001208005f302a948805a033c9c00564805380006c5abec000408165b50025148006080040f0ae01880420800e3527036c80020d478000600800b2d2933c0801008002a1090c6080080fac10000c08020330010e88006613a140012669878002a08006ad052d8c8046b31168001408005b33774409564,
  0x71e1c8007e0801e8f001bd4804612267000360a175400180807e4100020480260800f7f5ee27880520a4c03700000c806c0800cb305328c8018129edc004ece11800032d07ecc004608002e70437d0800808022e1018380806c21ee88000417d8a0001226fafc00720800bfb7378f8802c080139f2073408220080041bd4a600804808214910001508038080569b0023008028080366b0004b0803c5a99480020357e98001c81ccc0009e08016e101da1c8034080102b2cb4c480cc06717c0042080004f26ac00810206aa4c01400888e2b00001c802e080064d00e160800e124ccc00340808819001be4802002d4540006086b4df00017080340800d853759d8811c043cd0007e2162cc00048fd9cc009e0810e77002f5080fa080062f1138748368080391d00ae1480120801357070318802a028d8c0024080f6eb000c4480b811e494007808014b70075cc801a,
  0x84b33b000108801a08052b10012ac80480800599002e1c81fe0807115017be8806a028ecc00b0080056500481481e08f2bc4017827414c00084ef9ac000a795480003608062270004d4807ab7f560001008001b703c00080b41015f8001408019b505c99082d408008f54e430880361dd12c005408001af0fd404801a0808ba3000980803608227050009ac802e0ad0b800140829b63000250801610000075f544c82b408003ad383f14807001e144000e0800eb100b000805a0a286c003c08005e706ce9c802a080164f17a980803401a44800740800d690121908028080a0330002a0801a0800b1501af9c801c08040910049748128080148d000e8c815002bcfc00ea080073700a9d0800a08005090065ac802007f36400dc08268ed0003848030c1b7ec001e08ab4b50000a880540803e110007e0800c080ff1d005838801a080008916e0a480040800859001b3c80621d1608001e080af13002654856a,
  0x80e4d30075c8819e08023f300110c81fc088ed0300003c8030150114024e0813b2f0005a880180666380084080011902a470804e080430702864c800a01fe600026080080503cdac8058080586f005724802a022650006808312ad0005c080dc08044510006a8805491a22000900669c0006608010e7024c3c808c603fd400301025cc00060806ef30077f080280811e5d000120806e08fe04006408055fd005a0c806e0247a000f0080006b03dc4082020801c4f00324c800208fe64700003880820e1ad4005615849800281bebf801766c331c002e37c35000443de7e80018a54478001c08005a70ae600806e04379c0106080023901486880ec08000bf42604081b081b5a000b24d1b340048020b5c002a08107ef004cc88030084220b000078801408019db0622f08004080051533a5d880a40b56c0006a082d77300045c803206d16800a0,
  0x81bfd30000c08044081c055000ba8801008044090049f8808408001cf011df0802c080059300c488804e4f2a4c006a08012fd04ea0880720805d65027174806008034ff001ddc800c086594d00012c801203ac08000c08217030013b0804408008cb004348801e01c6e4001808047e1005a44804c080006b13c4f48096084f6d5000138800608052bb01a82c80961800011a45c20802c7ef3b800241b0d4000ea5a1e74027a9b8308001408002bdcdc550806a03f1140072081408003e4402c4023e08015cd0c76e080500b6380007c083884500013880660f02f40096072d5000240800151228fa880bc081753d0000b081b00800047381ad080220bd21c002c12f914000c08018c709ecb4803c081f7330016e480220d68000062080092f00289c80645f9b2c006002235c002a080116301c7a0803608001f325c4f4805a3d29c000080398b00078342ac00024,
  0x8000bf1941f080120800af1001e8480de08171950000f080140803ffd006d88803408005cb0ccea08012080bd5900029480980a0d74014a0800d854ab05880580805633001d8880360805cbd000b648012080044300b0e880800800d3f07c498834208009070467ec81f808b34370000bc80066b5528000603b45c001808008c3299a4480a6080903b000a50801408000c502dd48800408012233633c0806c080009701a7d88042a1a36c0006382f68001e080038f15d1ac801808026650321248020080221b0179e480fc080032b00716c8028080bf710024b48020081b7750002d480ee196878002a7505f4003608007cf27340880b416b1e0000c080187f0363a880480800599006228804e0800eb912f8f480300802a25004c5c801a08069290090b88004038c40001813d5b0008408043c70013c8806207ad7400240800e950e8b7c80220803f37008208808c0910eed00002082880801139001a9080ca02a35400bc71a14c03e2,
  0xc85b8007208129af0034f48010023d6c006e3f560800106469c8002a0811fab0000e4805a08036e300e2508008080013d08001f7049ac100160801319041f94801e081f9fd00028880420800ae7005e8c800c080576d014514805a08022b7004e488008080b7950029088010080188501bf188092080139f0414ec80281ecabc000c0803a5b042d5c8012102138003601b00c004e08000590a746080089da7b000dc05c7d8001e11be6c001eb5b120000206fc4c001601eed00054080268f000dc8801e082868700008481a0656cbc04ce3d745001e609b60f50000148034087fe40024a1e3bc00a2100004721d950800c08075b9003d388066087f17b00015c801a489928000c08052db002b008048b574b000280800c5b00792080180800ae50e76f080209e755000120800c77071f7480b40c58671000004804008003130ac764800c6f50640056082429b0000a08028,
  0x81576700011880f4221c70013e02910c0044085bb0700008c800c080357b0828c480303a9d8c005e08008e9004248800e08001cd0bb304803463135c005078f76c00040bf97c0006080015131c2c0800c0800115023508809c900b700042c5f94c00145571a400a00800623086cac800e040c78004c08108950007b0801283e734000c03c87c002408009f55849f4801e08089d101419080900800f0d003810803602eac40372081d8af0018608320080067f00442080462b974c00a843e3840002080000d1adb00c02a023764004643de2000f608014d50554048056386f38001808cf0d7000068801608005d5131b2c800c15df1400020a0d900046080430f0007d4800e94bb98002e1fa8d400621d2318004e08001bb0157ac80302886340034080b61b0009248062081d479000920816201ca140558080098931aca480ea,
  0x442f14000808016db000f94807e0839a25000158800656b954002808472a30000b48096080448f0007808012080491f00eb5c809c0b29140056c57a8801565e6fe402fa0c9e9800720206a40214080001708003d716ce0d000e9a12f000a0087a2a9000030802c08105850006c88010084cf2d000048801a0801ab901e974800a084a3c50002d080300803f410104d0801e04461c00540680dc007e08072f5001dd0803e08001d308001df00adfd009608f5e8026208002e7010824808a35f4f000369a148400483616d4002c08a458500001c8036043450007e03f2d40064082857f00024c800c088b6c001450dc1400de01e4f0001011bef0001a0a5cec020e5b3b000014083dedd0000c8805408012fd02e1b0800a0800e210010d480f6036ab00134080090703a268806608014b7000e74821008a574002e26aa8000320b722c0042,
  0x80033700a288802a08001a300a03c8028037bcc00140f832c00720323a8003601a51c005e08027c1000bd0802602551c00dc080224f07a274804404b574005e080051704339880504bd238010c1923f0026c080bd710050c8817e03f36c010eda0280012e0800f0706c5bc8096087d84f00018880583677b800ec0f1970005201b60c0012749cb8001e0800167080019900da7d005c047cfc000a08000b502f3a08012080023b00bab480029f51280078081f759000fc880344598a00014080102500f2c880100800b57013cf8806e08250a5000ac480540358240024050b3c00780804325000bb480460802c2f0615f08240250dd0009e74efc403be0642a8004e08003a10166ec8032080184301dca8805a087c1a700004480f40803a4b00060c80ba087b580056080a4e100195480060803653000730803008161710010d0807c08002ab00d6988012,
  0x20abd0003c6e3388002a5b6a3400c609c5aa9000018802a080119b01c73480a40800c950199fc806a041f88003605991c0018dc9be4003c0600840038071d4c02aa080d283000690804a0801b05047134807e0801d5316be8080ae0c15c4017a08153b9002ff0820a080246b0078a480963087d0020207110c003c055584000e0ac6c87000008803a0810e8b0003fc800c0804f6d00093c8012080014b024b58801489c3800004080032b6367988006080bab5002db4802c080e28700014c80180801c8117a36480a00686ac002a080075709cf90800c080348b009f48803008001253cd4588224301df001cc44ca18017c40a300007008012731624208030081a0e1000cc0800608003471a856c80080803acd007d9c804e085994b00002880840800d4f0dc400800601a25400540d51e400a80800d2100bc8480b208058a90008b8827608fba19000024802a0803c4f0197588008,
  0x3367800a880ca180078083f1450001c880260800d01020bfc826e07cad0001e29768402f003db14006c3b8ff40016081b1000140806e17002528804c0685b000120800b030cbc34807a049048000c08012cd074020801004b300004acdd72c006a6fdc38002a1cabec0014642cec007208002f51063a88022080016f080018d0447fd00540800ac138ec8c803c0eae040026759568007227ee24018c0800335025d8c808206b508048201a06c00105bb06c002ac0d71000bc080109300179880660802b5502acac806c1e157c003008007370e00a480641e1b5400140800493b86f4c800a08001671929f08038080052f0108e080362433040022080438b004230800898e720002808003e5009ab080681136c0004e0804d0f003014806a3034b0004a160324001c02261400260819bad000f588004,
  0x5a1d740082080059f74bad0800808962770000e0802a305ffc00660801085005540800a3238ec00b608066c5000c40801e02a1e4001cad474403540424d4000e08005cb0756688088105c1800420801bef001284801217d3f0002a3516b4002608002230158908028080276b0134a0801402ffc800541fa05000103dd550000249cab4003022fc34012401eb7c032a08003010b3d308078080026b017700808c0803f8b001f18802a56ead40006080115900bd6880183b6c980066059b34006035a03400ae080017f0aaf90805401bb0800600802b310019a880a82833580034120810001408141a30004e880060800035162484806453e8b40054085c69b0000fc80388746dc001e0802c0903bb00808e081aadf001a1c8050031ad4002e035418001808001b708009f70083e90084052b3000e608092030121348226,
  0x809527000504803808061e1006fd480064f956800040800ef9104ca080380813fed0000d0801808167410001008064023aa8018208000890204d480f40730ec00ce031930011808006a3b0538080500213a0000a2b5a440038080655701d894801225c118001608005f3003ad4805041da8400120b63f80072080181d003f9480d00801bd91f7afc806c11f4b400d415abbc0288d6f8ec004008003a9007d0480d41368dc00040800347006bdc801a0800bf501c49080100803c1100b31080c808633370000a08040084d20001e08023d500870c8030020334018c0804955030dd481a0080036d249bfc8036086b53d00004080ac023118006e037dd4001c3c8de400740baeec0018065224004cb4bfc400300802197002064803c1221fc004802e23c00320801b590061b8802e4fb12c00de0390c003da0802af1000f74800c,
  0x81489f0007508008088e90100002080166158340012082d485000330805c053ac800420a43bc007005367c000c22bbac002408006f7281d9c800e638248000a08020270018fc801a8b3030000408011f52cf9b8801a0815c730018ec80161add68001e02f13c00380b77fc0028087b8e3000024804209b4a8002401f2c0003c080029501d71880a2090e48b000024803208001af009be0800c08023ad000778800a04cd7c000e08000b508001df04bb39002208002cf1d5dc4804e080118d0109c8825a1a8a44000a0925b0002408003b3023478806e01cd0c003c081538b002564802e08055a9014ef880d208036230018b4802408004c1006c0c8068080010f117f8c802e080001f34c1a08026024a4c004803df54005808000fb0db08482dc080091d818f9481e004f59c00020f2048003c080017bcfd7608012035f0c000c080063d0052548096080374f020638800a,
  0x239bbc00da080076d0631408042b1e72c002a031df8003608048f70107b480d60800c5f00759081740334c8002c386dd000e2080353b0005648062080032901a2888054048f2001140848ebf000058828608000bf0b68a4808008095b1004f5480247d7154002207b420000cb1aea80038a4ae980046080022d0bcc6480500802c410c62b4802a0815557000b48802e0431f4001e0800199092100800c1efac800b40a8480017c08001af1a6648815608008f5009fa480c4080006b08003130d3cbd020a0800cf70012c0804808ac21300003080980800d8104468080100f7620005a0802ea300c4a4803208b9a710000288054053c2000060801b4100b9b4804e6a0be8002e03774c0036080049d0144308036b69064002402267400240800e9b0c153c803c080142f00b1fc801a0b18c800360800503db48648324080f077000e5c822829db8c034808015c5006f7c8022,
  0x35e8c003e080008b05b6a8805414dbc0001e8b1774031e0440d8003008006d900a208805e4505dc00184f73dc004a08005bf29ec8880d008014b701e708801e080068504743c801208000c70f4db88054080954b00024080060257f4000e70dba800665e36640028064fa400ec0843fd9000064802a35b2d0011e01e3b4005c080009d0ca1d4807608010e700a3b080c2080011b06ac1c800a260d78002408001750800595010711002a493554002a0803dc905e068808a0875d5100012c81767c04a802080369780060080004f080009d280399004808000b508000e503e0e90038175a38004808020e70b80d8806c080f91d0043f08220083816b00009080026f532c000408000a30292bc802c084622f0000a48060020ee400fa0804b7700e658801e080085f272c4c802c036974001c20e4dc003008be6c00180803001077a8480140b5dd400280800773056f348048,
  0x28fe002341075c8006208107f9002d6480482c28940016646848001e0800e7d001c74800e0803a670036e0807c08017ff000b58800201e284000408038cf00125480a48989dc0024d9e814005442590c007826545c000c08943df00011c80240800aed20056c8076080238f03cb88800202975c00524800003823a408008080ca5b0007d080cc0465e802c208095b900021c809eb9a5f800840e49d0004808020270059c081360883c410000cc800811641c00547e0754012a08008e100850880b6bb47bc000a0805e2b012be8801e08001cf1701b4800e0800b23c3d45080824ca45400200558ac0034080004308bc5c8038080040922e8fc819001baa4003c0803b110025ec8054093a94700000c8044166d2c001208038d50004488046080383300165c80780d5384031a15dc880012080007110f7d4800a465f00003208002f57b9184801c,
  0x80078d02a0e4806c080007f07827c80183b9cf400020a1e18003c08024170020b0806a2dd2b4002c084459f000124801e08004fd7b4ac8800a080091d00cb04807808003cb007a7c804e0803437001c08803808001070800463029be9004c8b860001340a5c5e500000880a6080080500c78c80e00800d812b2c5c804608009a369cc00803c080d5b50019f8805a08181010005f480e608020ef04df688034080032b0345608168080babf0003308224a40c380100080095901c1b88002080025700b8c4810608031c30069a8801408014e300ad3080160800949021a7480300800449025ee480260803275035ea8804e0813e0100052c800a080565f0009a8800c080097700267080262347dc005eda995800ce080061709bd1c8016080052fcac560809e0aee9c007c346a94000801aeb4001e080065b012020803a0800c6d01356c80b60800665aa258080300801105028120810025446002520805ffb01d12482cc0800be1002e6c801c08003df00b94c8006,
  0xe277c00aa07f070000a0807771004af480383eeff40226080acab0003c0824e036e84000a041370002c02d6980024076ed00018080c6b3000440804e0801a05000bb480100801d4b1280ac80180d935c007e08d05470000188060080161500a0f8801e0301bc00aa080833f0006c8807e0800b8d045c2c80fa080033b00bec8804a081a94d000094819e04566800cc08001b702cc50801675ff0c0006026868000c0a8ba000f60bc0f400d47f7a74024c2183cc00067932080040080051b0068288060081ab9f000a08805ad3fe9c00082c6bac002e020478002008043af00200880a008000bf01d628818e080280d002dec82a008006fd86eb4c800a0800511005d48803009bc280018080028d3d465880606b84e800c208001e7046bac81600849de300014480124c09e0000271123c001808000a74cfc9c808e2cdf30001e,
  0x81d3db000ab480400800a81b904cc81f4081efe500119c816c080061f00bd5480fc080016746664480ae01bab0013e0831d810002dc810e08024cd002538820a08007790f6eac800e92c0d80018080110b0ce008802e0800fef07c14c8086080082903dd50803001ccf000780800985286d6080300bfc80001e08003131999b480240ca384004008001bb08003050088d50038028bc40042c154a800161b869403f00800709ddccdc8008087fc990000a4801017bd340014080463900972480281d17d400540ecf94000208021e900557880180801cb700dc18806c081bd0d0001a0800616ff64000608529ff00009880180800aab3efc1880245086900018023860000a2bddb4003c080928d000414800608004630062888090081b9650001c88174080001d080004f3a23c1030634fa4c00920807beb0005f080180804bdd008ae08018032590002409fc41100000880300891a090000b8803408095e90062a0801e,
  0x66b40000c080025f006018800c087af4700009080260816a9f0001f4808a08089ff00d01080a608012b3163af480560801a210017488048080093503cba88316d7fb74005c08000a3025ff4800a08007eb0269708018027780000c0802c230362b8806608006c51e696c8026080635f000730803c511aa800220802e030005ac801a080074564b860803a080019101d5d480b6080006702288080185b7330000a0283140072083e1a10000a88084082cd9d0000f080e6266ac4002a039770028247fd2c00cc08006fb0353248036081fae9000f38802e01b294005a0800da302a31880d408179000a01169d0005a08011270e6514804e080ac1b000de0803817f3f001c601c01401d0080097163639480340815fa3000aa4801208150b90008888056036094002408042550016fc801c4a3e140056122620001e0803c17013454800c09d6fc003c01a57c004682c9680032,
  0x21274051a0807f63000690802c08001eb00f418804608064db020b74801e03b8b0001a087b5e7000064803c6830e4001602f35800260801e3d01bea4800a080092b139818806612eb2c0012080121d0a723880180806c77009ca8800e080c24d00676c800a9a05a800420801159003aec80c2081780d002840823e08001d3009744806c01a2d400080e000c00420801b4710fd688042dd82f40040085f8cd00018c8108080038b14ccdc805c080006b08001b1313d15000a0803551004998804a0809fa300f01c8082080006b196b60810a4020a4001e0801169009650801e7603f40046080042d05eb788048046e1800de09165c00a8595b6c008a083f92f00016880c8080cdf1002828803021111800722813b4001e01c358006a080e4470002dc81dc0802629007f7c80ae0801b410189a0816e30def400ea08018fd00aa30805a0822d09000e14802e0801b3b0037e080423eb2b4004e,
  0x6670000242254e8005a080013d77702c803a0800cb500b1f0800608039dd003fb4801a4a46b0001609867c00060812bd50000d880020818955000154805a0379600016080040f57c42c80200bd1507000004810c08001af0a75ec807a045bd800765eeaec00c8042bb4030c080071f016a0c80a0082bf270000e4804408011a7007cc48004080001f1a80a4806e0803e29016c48837808022ed0023488060183b68000c08000130fe920801c08085eb011ad8802c12da50004208029830a0f0c800c01eab4003407e20400121dd918002a0aa235f00000c8084079f74007e080a91b0002d0806e08010510d2dac8004080010fdb72e480180800373210a1480660804d59005910805c01e9e803a00800ec3309918c0480801e13050088806c0800011080006522fdd1003c9374e8003e08509f5000304802a0870dbf000128804e12af94001009005400180806607001b9c80027cae28005a,
  0x8017e9003c8080400800a7f012000809c2537b8003c080003b1414b080a40447580118807048005c569f200022025764000c080028dd3af04802a0ad850001e0827e59000a7480505bd05400240369ec001038a6b400360806079003e40803801e5900022260a9c0098100002b1bc2a4813e080aa83000d608118080011501d610818c0807de900130881d40460b00006029394003c08bdf6b000024809002766c005a0800359139d28806209c4e3700001480127009f0003c20c2780016080029502bfd480500802c59000dfc80be08004cf022a10800808007eb395a20804801dab000180b2d6000400475200038080007f07f010800a106a4c002608005cf045710810071b35001640804c6101985880940d8ba001c40803cdf000448811825f33800380ba6080208971148010e01a3c4008408012b500f8f48002,
  0x80049d1ca560801008023ef002ac0800c08001750172c880200800ffd006a58809c092eee7000010805408019b101149881247cd04002362f35b4000408037f70004448018321924002c0832b69000764806a4e369000380811aaf001d0084f61a3eec002c08004c1004b4c80182206f4000a080079f00f3a8804801f1b8001408083cb0005c0805e0d4a54001a2527d0000406cb28007408042d30007a0804c08834fd000168805c06b57000340802e1f045f1880d2080022d0f5634809e080195b00f96880280804a5700b2c8802608002e703a46c80280809751000d5c808c06f464004832f11c00ac7cf83c00c60804253001fb0802602795c00580801cf304793480680b2d0c001c08016c30113dc80f227d76800600809995001d18848a0ea18c000e0800bb9a7f3f8805a0918189000044806a0800067080007f042091003c04a4480014272d1000901dd7300018,
  0x824cfb0000fc8044433414001e083565d000070800c039e3800640818017000150805a0800a8b00c99c802608015d700329080425fef0400040800223008bd4806c02385c000e0309b00028085da2d000060815e08006cd00677c80040801ca3092a6c803e08203090000a0804643da3c019e0802f0b00145880300a876802420e473c01c21000900004080143301441880960800f7f021dd480900800241080026b01f8b50002873638004009bea79000018806034a148000883c9680052080056539b3f4800e1216d80100080756b00151881400800e8f004f88807808314e10005c88054080005908000ef06b811001009759000683e5840003645107c0010081534300081c80180feb2c007201e360008a083d9310000b480fe03571000fa5c0fc4028e080012508003f101de8101740808ba3008e08803c12a0200002179dd400061d54300006083ee40012,
  0xd64084007221dfa8004c080259301de20806e5cbad4042c09c56c004c02cbbc001246d490009c080006d08d258802a080035b00ec0480021519a0000c024f2800221e4d6400900814e49003774801e0800493005f588044080137b225e208018032330006c5583e8003420673002940807eeb0012a8806202eef4001c07821c007208040df00a878801808003770046f8825808016d3007ab880140571600046080a45900048c8018080041b006ef4801a08002410f761080100317100054080273503c4f8805c08003ad084530801804c9c00030080a943006320801ec688b400640800ce304bad480442822240022089d24300009080140801ec7191948806a080017f011454805c0810be5002dd48066038c500036081824d0009dc83ac08005e701f74c81fa0adf049000008801c080121f157fe0818808010b1014170803ca3f378001208001f7080052700820d0070,
  0x8070e5000aa08004080002ba7a8b8801a05684c000c08016090243bc80100810061000144802401ff74010e08003e52ca4088054080087100b82080387404b000064ac39c000a080066579b990800e08019a302efac8010080004708000a7046a6501980801b3b005dcc8138084b8dd00003c81e007aa6c005a080065501fa4080020312dc00421707f800a60802b2701dbbc8006ab2ca000482270d0010e0825a9b00009c80260728a80040080001d1276f8805a081851700033c829a080019907ff8080540809e6f000738805008001fd00bac8800471d2d0001a080035b00c2bc80121833e8000c080067910e440806005b400002206d62c000e125c60003608004b12318fc801208024d7001f90803c080049d1e01b8809a08009c7004c44800822a46400c00800d0f0f0d9c82447f6d1c010a08e828001676ad6c000646110000c0080002f08001df0a9381002603c6ec000c,
  0x80002f08000b3556861002a3c039c0092080017532f3f8831c0813099000ed080320800773002b54804c080269b02c0c4809608029bf000f78800e09f2fc002e080015b08003fb018e71003208003f10a49fc80ae0218b000103ccb70002c080267b005eb880ee01e4a402dc080010d08001c108eefd00244492ec000e031120003c080a2310009c880780800e171c9d388024164d1000b4064708005e089e23d00006c812608006d901a100805c1e098802580802d490005c880180803463034448801201f97c008408b06e700002c80460860b1d00003080308fa8d0001283052c000e081870d000490807808019db03aae080120818e4b0004e4802a061b0800060819df300080c80820800709008688802c0800cf114bb40801c06ddb80020080c197000a888030032eb802fa080103d0e780c804e2693d800100800df32083388006080007147d4a4803008047fb01d28c804e0820275000a5080ae0802e2500108c801a,
  0xab0a8003810cfb80628080833300088880065cc1b40036080058131df7080180800c7302a5408002024bbc002843c254003c083c97d00003c801408004b10187cc80e8080245f003dec806e09a720003a080004f05cf1c80360a41c0006008001e7010680801e3affd40012080163d02d7e08032082704300032c80820d5a0800ce080f6ad00086c8006080158f00f7d08018080be15000260801c0800b51001c08806e08005ad009f5c8186d153c001423fe52c02a80800dff2868dc80c40800a610031ec800889190402dc04eb9c0034c69024002008021b302e73c80402212a4001a4733c0005e080007f07950c801808001bb14856c80020821b390001108076093861f00002480120800313ac92c0802a080643900564c8048080ace1005c7c807409b00d700001480461c7988003210e424001e08033b90005c880280800161014b68800e02291c00b2ce6598006c,
  0x8a158c00640ecb8c05b40803b45001274801e080006b080009d036b31401c08021dd006f18804a081a60900014c801024d2cc001e0819ce5000348803c08021c70e3fd0800831c6400028080501b00123080201865500028ae0420003c0800bc3028de8801820cfe8004a6b1c4c000c070c240030afffe4002808ec81b000024803ea5eba001541722a8000c02d120024e08a1cf300001c84cc080af0900021c801e08110e300393080fc0b3fe80048b1094800060802221011b5c80140800419044da4801203a5d0001008004630106b0808601ea040028080044926d03c80660aad4800aa1f474400180518d4005a65b4b00096ad5b04001c080015d00a4648056084ef73000040803408000df080025108923900de03ad340032021578011a938a4c0030c40c7c006433339c001e08229f300042080120800a39005b2c802a,
  0x168150000e21da5c00660803307042958801c0800805666f9080246eec080066080018d011bd4801408168dd0001048036083972d000148803011b82800061fc31c001e0de9a0006463f7f800ce080429d00136c802e08013f30f14a0800808004cd4a25d08028189d80001a080040f003ea480040800a5701341c800e0801aff0036e8803a1572b4009808024af0a514c80b208010b1011b20822a08055fd014ee4839c080b21f00037c80ca08004c1166200801408026f5000988803c08019cf009a60800408009f701264880140805215016bb0802822c02000b40800b5700451880060800cbb02aef4804e6c4590001e0810fd900285c8006080016f0ab4f8803008002cf08005fb007c99002076fe68003a085ddc00b60800167080021d04df7900240a76c000040802d1d000be8801e5ebdbc00b408128dd000b64809c08006a10f1cd4801ea588e0005408225550000d8804437847000300800be9007490811a,
  0xc9de440034080026b08006b9006b9500020800cfb002638802a080094f02aed4802202ee90000c0803dab0174a8801251984c006622a8f8000e0806ff1000f4c8004b3f46c002c04635400965df640016008000b5015a80850004958001860800ad90145848022193bf000140800f6b16ead8804008abaa3000018802a01f6a4005624501800160a4c34004e080014b08003970189c1001e080130d01854c802a735630001e11d77400022fd310001c0db7380026282094002a041c1800580800551058098804e055b3c002a0a37280014080032902a2b080580802dc7000f6080500800295080055d012a0100c0080020b080080f0089810138080404301fa50801cd44f1802ca080244d0018e482ee080009d2b1d78810203ef4c0024024da4005001e37c0054080f79f00013c80240820d670016548006078680001e06ea4c002208002ef11a6008078,
  0x803c0d00eaa08040080025121c42080200807bef0005e0800a0800565198f2480140800fbb0038ec8058080c25d00041480200c61cc00900c0cf40084642ea40022080097100ad888026324cec004e07de6000580315f00018081d203000180802a0802cef0867b48012080321d0124c880020830d1f00028c80060c320800180800097050e5880300325180006a87dcc00060800371013cf08088080006d0800119025bc1005a06dd94000e0701f00058684b40005606bd3403fc03f53c04da081556f001bf8800c080011511c09080700802ea5083670800e94c4540016563628002a41589c0012080a3790040b0801e0807879001c5c802c0c38a400460390f000140262a8006401c6200146080205100bc8480300805189000eb480220817f210006f0803c0620b8002a01cfec00cc08515d7000054802a08005ad5594e88036048eac002c,
  0x1aebe800a2a7a814001c080030506006c8036080046301e540804e080109126a2dc80080f5b3c001e0800cf10d3858802208001c905a534801a036020004608016cf24d22480143fe2cc0010080031d1e39cc808013cafc004c08001f30c642c80ae08005c9005718801e0816dbd0001d4805008e3ac004209fa2a3000008801608008f95b3efc805a0c2cb8004a0bba9df0000048040cc642c00cc048ffc00321762e801c20273ec0256113f28015608001f70800257033865003808008db001e2c821408001eb08002ab01755d003208020ef022c90801802f9c000180818d3d000830811a08030b9020224801e082069b0000a08016081231f0002f4801408068ed012af4804c080d5350019d4800c1ef0b400180801b550bf72480ce08000950497f0806601dd5c00162e825800901363f803b0d0b0c801c80801feb05058881d80800949212898800c0802f570039008066607164004a,
  0x1c1bc00960800c2f01790080040fdb78000808007cd009538800a021354003c04239c0078122d0c004e0800f1726367081b8080c28f00016081180528300018028b00002a08004a900c87c800653dea00050026200001816e170005a1d3a64006a0800e0900ccd8800c1b9b7000060800d1f27a26c804a080017b22bdd080820808da700077483de20f97000140b67783000008801e179b4c00104368fc00660801d3500ac80808c5c4658000444046000740811cff00057880361c56dc00a60816033000b4080b6080595d00201480120e8d50001834e80000220801d5d00093c80c0080141b004e0c80f213fc4800c009e394d000008807c2f5320002a43de740008394e4c0010ae34ec001a0c29980052080122b001494802a0801b230933308056194f2404e60801b41000a8880940810300074,
  0x1e714009c08036d1026a0c802a08008ef020cb8804408181ab000140825c08ea14300001881e80b87a80174024250007806cbe0001c0800fa700baa8802a4e2454003c79794c003008261e300084c802a08c665f00001880860800a930214cc8088080c77300816c803208005c9162638811432c30000ea02ac8c004008000b5c3e8ec804a13de58006409542d700003080bc08000b508001013ce4e9000c08023b108bfc0807008a96001b208059990013548022080093500d338809c0805c0901bc00820c080314301db1881d20803307003774802c01dbfc001c19af64001864767c002c0802159000e54802e025950000eb5be8c002208011d1069450806c08000ada7f32880c895b98801f2081070b0057f480f64af2d8002803f2580024080055d0488a080500800dab06b300802208015f70048cc801254a2d80006310bfc000e02993000d008046250020d08152,
  0x602f7c03020802f27056488822c03bd3000320fb6bc01060d7400005604b74c000a08001a308003c70096c10078762db0004a6689b4005808000530e946c809e1424300024057d5800a002c6e800260821a3f00119c8028080ee490002048212080eabb0006e880301f4b18003a080077321e19c801e08006653558d8800607bcfc004406ebe400ee23be7800900800a931082e8803c554910006217cc8c0070080becf0048b484040a1d1c004c23f754000205b0b8000a08004270eab64804a08031c7000b80808a080099b00f854801ed9f6d0001008006530038108020080195b000cd080589606600020b5cca0001c4a63580128080238301c798806a08003b900d05c8026080010d0f545880d60800eef004a7c80560ed5e0021408000650f1428800e0812bd10008ec801008002d700d854801e08007f70111c0802008002e302cc008016,
  0x800bfb0039a082a0080090714fce08108080170f002dd0803618a084005208005d104494080180806449001dd080243a867800b0080071f016418805277eb54003c1b179400020800b2d0bf138803cb7a8100046453b1c005411825400ea08053f501516880386406e8001608013930a40c48018080035f00e37c804a0270b801d808037a905ec68804e084f3c001e080813b00042080a299bc7c0018994284006c0586440032081e0070000d082bc4d8d58003204edc4001c080249b00173480020bcba8003c0800c5b01c820808e05abc4004e080042703f3d880c80829ac10001d8806c0800d3f313a80803008082c7011f60804c0813d050001c8804e08002ab35e17c802a0819d6500013880060811e870043bc805a10fe78002c0801ca503b98080f0080027701562080720f68e4006a080157f001038800e08100b700079c80880801933006dd480362a68d00042,
  0xd3920002c16e028001e0abe84001007754400500800655005764807608256ab000120807a7e4804006c86b8ec002a08003374ce2c0809c0801b591a24a880120803d1b0008148024084e1b700014c804608b0683000030808cb868b8004c08259d30001e080022dc7f4002e09b100000e08012d1042bec8048080153d0019c4834804b77c02c20800071026ac0811a05271c00120800bb7278f5880a4699520000608274310002e48052080306702e1108002b5e8e4001008005950111fc802a110cb8001e0d4d2400f8080300d02cefc808a0802b130025e880700829eb10007f8801e0800061080074f034405000c3306b400260af02800400813405001848803601db5c00020802737003598801e5057e4007206b618002404a92000e40b9698002a08004fd07ddd480ee23d64800180802209000c1880c80441f8006408020ff0280e08320,
  0x16d9a0002408bb68100007880500e4ae801ea08003d184687c80860801d2100b708800408085a5002b50801a6faad40028080006d080022d0bb86d060808007db00c80c807e08115550001c080fa0d93bc00b008246f7000064800a0800c910022388002080011b0ad68c80160801271164da8800852bc38001c0ff96000660820dc10000e480249e83a400860bbf40003a08002cf009bdc802608000650800125151401001804805000960800d0f008abc802a08060df021d10807c0895d650000a8801a0800b290086b48012924b00001e02037400520800d130020a08044a7f2a8003a0457a400f04020cc01f20812319000c6081e2075d3c009408011a500161482fa08006f72b7280800e4064cc005a29c8d0003c08001df02e32880060801a7b02f1ac800a0801a6b085638806e080020b036ca48004080b8c001e08001910dd238808a08001d32a49bc80800800cb900ddcc80183e3a1c000a,
  0x80094d009498806e080004308000495eba3d002a7ab258005a0464bc018401be0406800800a7b02b774801e08001c90c2f30801c021bb800120501cc001220000070800043792331402001be900076191544000e04f058004c08ce989000030801e0b661c000ebab18800240954fd9000010801e081ce010007fc802ea7f268004e0390540006080db1d00057080682f43a0001212b95c003c037604004804ec2c003c080b71d00023c8088024a7400ae12e25000ec0645e800460800bdd18e5a482840801ce10b3ffc84201003940034080025900ab54804408a81f7000044800a08045af0068a08018080174104b1b08002080b1d300130c800ab893f800562925d40108081e1210000c48072081df7700008880ac5c95e000086cbb10001844ac200010619ec0002a0812235001af4805a1b2358002a0849be500015c80a2,
  0x65344800020800a6f0f4864802e1212d80002080cf6500305c802a080019902d350801654392400122dc78000d20801ab10e40e4804e0800e2700294080480802c23002cd080a804ae2001d4080108702107881560811c7100021c8008154784001608024850339f0808662a184004e0802b690aa10880423908a400040540fc001e15852000260802795011c74803c1675c400940803daf001674803818be1c00420802345001b8080b2301a7c01bc08027370699e4801403853c002408015250022cc803608013df02ddd8805a0800a1f006ebc80be0805e4900139881c80804b85007ae882760800b1504026c80a40800269118de480060c37b800a60808641001f448024090fead00003c800e081aaf70017c880c6080277f000a9c800c08020b902cd7c8010080001f1cbe34802a080015d08001df02ca0101160801b470040c4801e37c6e8001e692b8400520800a130026b8802608aab15000064800a,
  0x80544901ff1080100803437000ab08084080041b2b9008801203b3dc002001e424000c3c929c00060800925004460806408004eb18cd6880ae097af5f00000c800693885000020912cc1000014800c08002b3010b7c8024423b0c01081be024009408017330029f481ee08011f5141bd88382853224013e42ea7801200871c59000108803220feb4005a6aee20000a08002ab05eeb4800e080130d004850802a08018d706254c8024080008304ab64800a10fa40003202c77c00b20802629031c38804208191e10000cc8050226b44003a083408d0004e0809203275c002209ec055000018807e08221d1000084804a1f55f8006a08019db00101481c40819dc9000c448180081d3950000d4806a080004f1ab008802c08736df00016080040818055000a98802c0803f0d01e80080d00801d0900096080aa08008db03ec74839009aba1b00001c801e0802e7f00ab508028054d2000600346e0000c,
  0x6a19400c209416af0000108078080558501c2208012039eec0052025b18002631177c003006fa040354080033b61af9c801c0cbf3400360804f85000a20808c1a5b280220a619e801c80802f450025388018028278000e0800bb903f6048046080e8eb0002a0803008000530d0d4080120800a130082a4800e08004070d528080a8080161520bf7080900801609040ff08006080170f003e6c80160801499011c2880e40800313083c7080081369000010080042718cde0800e080018d010c4c800624f18800461c44e40006062ca0004836a5f00006184a1c003e080004707f55880540800239010c6080063e308c014246eed00080297e3002980804ed701d46080c80802fcf00215082da06b6c4006e4bbc8000cc088d77b0000888054080477d0005c08010080e6150004e08006080875b0061148018080007f0345b4802a59d99000120800f31232734800e,
  0x7f1c4006808138650002cc8078080d5c7002a64801008002ef00c294801e080097711796080780803fe9000ab0800825b2e0000a0804b1300c5dc80260800347037640801608053ef01afac801e080c6cd001b4880080805d79001298803c3a15100046080002f52f83c805008a500100008c80b20800281ba2dc080ba08007cf001fd4802640000028f4f10c066020a7c00603b572c00ac0806f9d0003cc803208307810000b8816e0801bd1003b0c80e808003010e36ac80de2fa09002940800b3f08dfa880fc0806023016770801872f300005c08147190003e880961e93bc00400800823019734801425f89400220a1fd0004a0284e4004e08001f703d90080301fcc600052088e3c00020c18f801660829d3500021c804a080283102660880300800377018158808a09c11c00ca0303f00008080006107be80808e41dbf4003008044f903e274806208013f30af8408006240f140010,
  0x10000e902c244802ca63424001c080c82900012c803034d52c000208000e3091f2880520826a9700023480380805ea502b6e480065bb5780040100ff8002a0804bbf001fa4801401bc4c006c29240c004205c9b000780803e0f0018a080100806dcf0030c081340800b5d001d6880cc0873c550001c0804c08001cf00a128801406a00002c808001c1080047f0114910026a479d401800d7bb4028808024a1001dec80de077c7800120809b5900869c8022080031d013ad0801208002650800281028d4d00420d60c80024162f000030055f20003208b87690000ac8028684e6400b60801253004a808010080008308000e533e46100804852a0002e6ce4fc004e0daf580048080d94300058880060800a97006324802a08004fd01f668808006c598001c34d94000140845b77000098804602a714001808016d90f2a9c802a044c5801d00a450ff00000884d208019ab09d2cc8084,
  0x811557000118804608012bf002904802626fd50006402b7b8013808000970483788002027224005a08051490043008058080006b37b450801e0856c5900003c811a08000bf080016f0899a10104080033d04cb3880e80eddf80290080244300a168817a080605f013774807082f44c0032413ed0003a2bb56400020801d9f008b88800c08a46770000e0801017b800009868a650010e08cf961000014800a07f260005408000bf08003e50488e900740808353002d50800a06b904000e785620001e4413c4003603fc0800040803ad50014d0802a0cfeac008a76ed98017002d4d8013807f9780006baff440028083899300039c804807353c000865eb3400463609f00014080064707d428801003772800723302dc02180804ccd0044ec809a0801a110035a0840808001334e5430803608005e7006ce4800610c818003208063c50053fc801c,
  0x81374700354080f01b336001ac08003d128cc888198092bd8023e080483d00c3e4803e08000e5024ee0803c740588001e0e6eac005802b1ac004e08265eb0009608012b1714c003c08b3d7f0000248054081523b00035480420805cc90022c8809801af1800640803821000d208144080236b03055880448979d00042201d4c006a0808159002088801408005d101a5308006081f0e70000dc801e08000ad02703880541995e0000a080023324afec803603222000d418387800302613e8006aceb26c0042033540002c08000e919da8882447586a002c608032290006ac800a04adc000b031736000300814c63000580801e055ad400160800c11002328800808491d5000038805a16dfbc00043be20c000608001256aac4080900800b6f0392a0801208020290031ec80320801d750e8648802a08027b9030004802a604f90006c081c76300081880a8,
  0x1cedf4003005959c0052080058f0042d880bc080b5bb00028080160a3187500000c800210b59000b81bace0000c08015c1033b58800e0801e13001574801c0805a7f00081c801a080022d2390c080060e3894004207c330004008003f503477080240800f67002aa8801e0800e210af26c80b60800fa701c6c080702afa2000cc080007f080034705ff59039c08010e700b7308038a5be60000408797630000a88044080114703de50801c316b78000208005ad047f2c8022cde090002408002a508e1e8802c0806c19003650803c080bc45005608807608035dd02a74482907c132c004808005271aeab48156068bd00064080109316432881224eec5400120800bb700208080ea0802051000d9c80640806c3500620481760837f130003b880c4080022d2151f0807408edbdb000028801e080026b00e2048030081ae40016084d3b70003c0802a0ce1cc0008080004726f674800aa453f8003009c1d290000188054,
  0xae964000c080e66300187480187fe484000a06cff00044080257300065880480b3c380004045f3000f6080161902c124811c6e596c044408004250de6ac82a619028800060800751004774802e0800ce5402450800c0800aed025248804238d4bc002a08001b1013b0080900800161287ca08014080b587004b588006019fdc002808003d1018b648044080080f139bd480460801127055a5880062100cc00ae08002e76d3020801e0801c4500aecc805c0801763005e4c80581426440006b5e0300042080135703267c800e08131b30000d0804008000e902541080540801a23001638804207ee94006608027770026e8808a083c30b00006c82c6020a28050402fdd0001c0801bd7008fe8800208045d9005c2c80240805f63001f24800a049a28002a035b74002c2b7a94001c08014b105fae480480a2481f00000c8090080cfc500032480062fb2a8006e87515c0030,
  0x84f8890000b881a40805ced00f3d081f0067530000c080086932aac8802a0c8c04002a023d90006c08b098007a08113e30015ec807e02d6b8006c117710002819dc40007a08021970192bc80900800dbd4955e480460804e1701e060815c08007cf0e04a880d4327f40000a52c91400060800dff401820805408015d700e7488008080f9310036b88016080fed700051c802c0803d73002c54802e0850f8006c080bc03002a9080ec0807f4b0089d883ee08019b516a87480d208000c108001a5172c690132d4952c000e30e518000408000d303d7d080680800d03057e8080300413200016158f9400567f41b800460805fcf029fdc8068080eb090007048006080068300d7e0804c1f7028002cc4dc3000e8c11e2000b6086040100007480825e1f700174082608002c5572d00082913f44001a17492800040838bf7000270801e0240240014,
  0x8010c9000d8c8066080fe7b0042f0806e01aaec003a081bec90002a08006080063d07c26c8042ba59d0003c14f268003612c8dc001e08c98cb000030804ad3518400b223b158000c08024cb02532080c00c702000e60803551067604815a19eba000861709840030080138109c3448120252a2403f00805da9007b04810e08001a50938f88022080afab000abc80121475d0001ece700c003608137e30001c880182fcb08000c09c360001808008bf155fd0800602619c005008041ef0009c480120800f671168a0804c2612e8004e09f44400620803b7b06e2a8801c031410002a05d5ac007804185c00841be49c0012134e80007a1d5c3400b405d1b400a2616ae001ea0801da5012fb48008080051b016c0c801c06dca4001805961c00a808003b91f3cec8074080673100073c80f421a5b4006e,
  0x6e20780052373944004a1737d00024140078003a080026928f29c80b4080345700404480062787c0002408001f70092b88012080123114ce44807e868158001208003b30174fc800c277bfc00c60800fd3178110800608001013019a4804aa19e30002aa0bb8400420808867002eb8803a2eb29400420801583057960801e4d59440012476040001e08105cd0002c4800c1999140036100002b0d3f8080500ea3e0003440aad8000e08cf74500005c806a05d4f800180810505000b588018dd4138000c08002230177f0801808009a90d032080600800755009420820c18b9a802d00822db30009c8813e084766b000034803c080191b001ab4802e08011ab003d088054024570000c1547b8000e080148d001e0480c432988c001e08003d79a65488054080008b0216308014a0113800180810c670044688016080020b3f16ec802c20ffd4007c,
  0x1d1650002408029e90c545880101e7ff80008aae208004c020e80003608001670308ac802c0a554400107a3f34000275cf380028db10c80030a57e78003c080e801001e30805007d11000400804bad001bf080ec2f5a48005e022d040030194664004e080f9cd0006c0800c27bd480014080007108003b903458100465f53d4004a0832b390001a080940800727016848807a09463c009c0805a2f00d55c802a081ef130007b88070259a58004ea7244c002608044d7008890801c1bb4d80054502ef0010ac98e2401cc080067905f2d480541a61240012080010f0146b8802c0a3c400028044c70001a0802b55007cc4800402dbac0008080e78900032c800a08d390001e0800427a1a51c809c0222fc0050080d867000304802a0822b6d0003988066080025774981c844408015b50fb02481da08001eb2fcde0803c,
  0x80377f01d9f4809608000650e0af080141195e800900d2748000408000bf0800139024c010030080050b1096e0803e0820879000164801208007cd045100806c93bd58004808002a1081448809a0cbd3c004217f520003e081196b0004f48024080563901650480040807a69016014807e0cb7a80060080457f037b78848e080139f24fb6c80d608009ef02313081a008023330055f080820801f1b04ae5c80544538c40180097e59b00000c802c080cdbb001f9c80460800c3104fbc0801408002cf34f258800a030d8c0008081ab550009c4801e080028d172e3880280800c2501aa188012048a8c001e02b24800500800de70018f8803c08005ab0423d080040fff180006080287502d69c804a080269f002038801208005bf08008cb002bfd004e2c3498000408021f101020080060bc2ec002a08000ad0835e08002080276b004d9c800c2104fc001c08006c500233481348afbec01060807dbd0016688170080074f0ef49883b4,
  0x8000d3269104800a0800067080015d240649001e8f6ebc001e304c200044020228011a0825ac900025c801e1486b8007c081174f0008d08164080092f02862883b2080d14100021c82a805a62c005a03cc800030439f600046021b340048080055d2bd2d4800c08255a100006c80a808017270cb64c801274b278001e0acadc00562f969000060800281005a64803c080047f06acfc80ea08009c7022438806a1df04c002c0809851009f2c804c482934002a080049d1241a08056c58dcc003408001e734bb4c801208000356dd7a880b6080bd0d00166c801e0800cb9004240809a084a735000234819408043370014e48046080017500f0d8809008008db0b7d38804408043b50028f08028080002b08f8e080020803b11008a748514083a4bd0000fc80020800c89361010808a0804091046f348012072b78001e0800eed01276480520800eb70019088134080eedf000910804007179000060802719050a3c8054,
  0x800509094fd0802804bc00001408002bd080034700b319005e13020c001403b00c0052080008b3a8450802a0802897081f6c803e080010f05df8080180800dd30fb05080d284d7fc000cccd24c002a15f44000880801bd100cf9080422956d4001208000bf038d78803208008e100254c81480848dc000c080402100e73c80082337dc0004080068300ecac8032aada000018025310002408002f920dea8802e080079f02d564800e080c23f002b908280080002507e3f0820c40073804d818c9480036c86a0c003002556c0008081c9d900023c804819b5a4003a08024cd002358800c20d6900068080b1b9000e808004187cc80038080944b00038880460801a930036fc80ce08005b3038c208036080eae5006bec8006080cedd0005c8800a36593400500c5c24001e028988001c077ac0007a083a62100008c803004ae64003408000290f4704802c,
  0x805273000544800a0448f803b4204f9001b008b845d00009080264afaec0054080e7dd0001ac80060f0af000700800aa992169080140474b8004c068130000608116b9001fec80961fa358005608001d3014e24801208004252464d88006af78c400240f611c000c08016bd012a6c800c080076d0177ec8060043d14000c3cbeac002a08022e508a5a8802408d5979000050802a08042cb017c74800a2f98980026134084001831ae64001c0806c8f00033c800808023f901165c803c8d80ec000c0274e4001e0831c2100009880a0051c180012438a8c00800805a8501b7b48036020018001c08009891254308012081f0c0006020d6000c802da300100080118d03b5b08098d62be000e8a16bb0000e272f8400060896011000068812060a5c8053808071c3000318802a0801d8717b2cc8018080317f041c648032,
  0x116c18000c080405d0016308040091a9110000308042de0c24002c1a39a400060800edb21f368801e080374905198c801608021e901e120807a03487c006c0800287161ce4802a080da1d000400801c08b7175000018803e080187d001d14809a080f2f9000138800209ed7c00040800101084084800e08f86210000108064080011500ec88807838e5d8025a08124790043e480e40620ec02ee08016eb00256081860b1d94002e0afa580026056c3c0078406fe400100bbc4400200810b9b0004c4803a01ea9800a208064090005dc803c08b260900003c800c238f2c00420334b0003ec6e5940018500fa4002410426c00161e97b0002003325000648c077800120801b83017e7480240801fbb0009e480d81fdff4001e0812fb30001b0808608c734001610ace80096081473d0007bc80f009b0640198080152b009e7c8068,
  0x8bb1f9000018802a13a6dc003c080f223004fec81ca081938b000bd8800408001cd1289d0801208004fd008d54800e08012b3003970800a0806863001434806012000c00180800a3d011a8480900806ac10002ac80060a9b600018080090700b190800e032054003c0800c730149bc80a0080179f001b8482c4950b14028a0c6700000c0319d800ca16278c000e346d080040080157f004e1880801f8cb800180803fbf000698805a5017b400420803feb000af080340800dd3001218802a0842deb0001ec8038080161300da5c800a0812d25001b308012080403f013e24801408132f10007dc80340802353085854805c08339850000d481420800d810067e0801824021000a40250b8015483370000de08690010000fc83f60800829053508807a080e43b0001f4809013786c001808002ab00ceec800c0712b4005a068c18001c0805227001e90809808018851190e08052819bf4001a,
  0x80e5a50054648018219604004201cb680048080327b00566884c83008480028080040f08f088800e080a7650049c480be08018c102ece0801415be58003418000074fda30804808008bd0b3e8080500808a6d00db20807008007eb00ea00800603627c0054119c4c00084f9b04001633a65000081ce70000669951440072067db0004c07c9f8002c01c7e0009a08007c900f5c480261c1f6001062efbcc002609781bf0000288004080028d0d9980801202f8d400060858dc90000308066466af40018077ebc00364223e800600d0c6800060889da300003c805a080004f184f98801808c7d80014023890000408008690045788024080013900bac0804208004cd007a1c8018080158f00122480362a2ca00006080092f2bfac4802610c618000a09b46c0030080028101287c80ea1fe90000e00514400064,
  0x800b8904245081983131a00024c316c8001a0c533c001c081b60b0000cc802c08451f100005c801c0800241024a2c800833904c00ae084d4f70002b083ae3fb74c04540d8b04000608000fb03d3e08038038ff0001c0f49f800065693c4007208009f73d6e788024080173308c400805c080010d042fb88066028e8c0076080364f02ba708020032bd00006080181d07838c80d208076f10006a08010a8dc80001a72ce8c004804a53c00100800d3d00117c80205a8b9c004601e4b000361c15d400080803db5001724806a0b028000ba03c05400863dde0000220f67ec00c60b71b0008c099278017e3ef3ac00620800923a78e38837008000e9138be8801213f3d4001a9b3360005e08016af0037a480060800a7f00db78802630c11c00522c8b7800302aaae80044082398f0002808012,
  0x34a4d4001c08044fb002604801a0809b7700529080e808041b7008e80803c10000251321f8815c0804f09000930801a0805b87013d9c82a40815c40338081d5d500028480ae0800b9907950880240c844000b40830d430000588046065244005ac45b280026724864001008009776455c480a20801f0d00b6588002103d1400281974fc005c0438c4004eaeb0c0001008004ffa306e0801e080083300cedc80020800db70024e0802a0d81b4004c080006508001390ae0fd0038094c9c027608060f500dfa880dc0601e001d6080c0b3000f3481aa0800043080049d054e21022608001c1536844805408028310347f48042131d48005a067a34002a03d1a00002098194b00001c8054080006708000e58cce6500220802a5f01a730800c0ce0e800300805219012828802a5ff69400380805dad00148c801810c7fc00580802ff50178d4800808021e9003674805a080015108002a1094611003a0803fe90039248066,
  0x80184d00124480ca02c8f80008080030503f03880280815daf002ce88002031de40004080614b0003cc80680800907001abc802408011a527bccc80c4080077300585c8014049cdc003c082c851000604801e08019b1000eb0803408083e70001c880481cf5a8001e89febc024e30ad80006a052a94009e9b4ad0002e1638cc006c0800223006f0c816a0802b3f05bc7880060639d4002a08000c50215c8803408015f7007860800e080300d006b2484bc08bafd9000014800a08001a301ee88800c08063e90091e0806e13f12c004e092d380004080092b5f54a08006080026b2aa0bc80140808c5d00355c8012080142f1d8a188046080616f000684801e79f74000a408001bb1070f881e004334800f004f6e800160808a5f000a2c80ae0817701002910800ed87544004c0801b2500084c8002669ec8000ca84f0000100801b3700e9a08060094920001e082d1c0014,
  0x80018d08003770271c9001e0800da3003cb4809005f64c00086c6094001e080085f599b008042035d4c00100816c6100017480300801e25014a9c8080026e94001811870c000402c00400920800175899a2080e2080025901d04c81d00800925079a1480540806df70010e482e604369804a608015d701ee248004ae7c74002408025270542f4800c3a6a7c00080806f9d01d344801ca572fc001408333c10000ec800c081afc500058c8016080019112dda0803059b500002c7a1f38002808044c9002988802c080068507b80080ca08001c901bd148050185d1c001806536c003a052f38001a8edd44005a08002653bdec080040800e27006c188074080383501457080f409e448015e306afc005808030d1011cc4805c087d9710000c48070033a8c004a080055708006a3002ff100ae1d9e84002e084d65d0000a883c6085c82700024c80501bd5a4005839459c0038,
  0x18ee100004082c980054c56b800030080002f092220800e01b70c003a1890f0001e0811975000b94801a08001330de520802a080247d03037c803008083dd00028c8042027e38003c08000ad08000c10cabd1004608022bd0049bc8012167f40001212aaac00480800a6167ef0c810a085e17500005880060803c650059a483ee046410002c080121f0d6388801c15cd8000120495fc01ca080a49b003628800608114eb000224804208000ad080028102078900640800025080015d349b3100200800cfb006af0802e24c15c0002024770001208024bb005b6c800408235f70000cc80660bb5d800300802eb1000fa880240802ba5002cd08180080099b0049b0805c100f78016e68077c001e0800bb9016b20806c323288005e0802d1d01928482d60800ddb0065a0814a08003050d4dcc81dc0801e4d0073f4801008000b30aa51480140976a89000014800a06fe28004a080023b03a9fc80cc08002bd030cd48052,
  0x80fe0300010c80be080017508002a50332a101820803bc30123ac807208bfcbd000038801023d828001a08001a32893e48004080296500e7e480420800059092388803c0497a0000e037d8c00940800e6b005004804818d6140054090b557000054805612ba2800101f6e18002a08002b3080030500d91500960801ddb141858809c080139f007020801e08008cb963a148078092394000608012d1000d6880260802531005b1c804214dcf800fcaf3de0036608020b100a65483d205419000224864a4001e2ba790005064c6100066046bc4007c9cc39c000208000590317188018080037700527880046a4790000c0803d7503f4f88026032a04011e0800f17000ed08018080044578c540802a080253d0af71c8044562a8c001612e3280066080fa2500057c803c08035bd00a3bc80a80bd63c00683538e4006c0800f0d000f1c800a080249b000ee8802408006ad091c208038,
  0x39210018608000970745a481e008000c70250448276023e38001e0ec784000e01bec000400ceac0003c0808ac7000c78801e04bccc007208003ad005bc880080c8348002a0288dc001ecdef68007608002ab0466a4803208004cf12761880180a5179d00000880181646c800540800be10b12f080780808fad0001c0803008a3ec70000a080186f0cd0006c0800ed504bff880a208005ab00b07480044270a403cc20a7ec004e01f45800f208020ed04694c815c1e148401ec01e1cc00489a84c4007008085b70049ec80260805d410023088006080016f00d9f4807c0bd5640002080971500b960803a0800c6d0032c48012029ec8001808002810c1cf8803c080e33b0004e080780807a230005708072080022d052c2c80500d113400cc0fbee404d4080b179002e0c8034050d0c00e61ea2580028080074f00ceb8800c0df710001a,
  0x8137110002c8800612a484001808006b9006764802e072cf000360800047053d0c804208017f302c9408084080215b001428807a0c441550000048006d1c3a800400804ac300031880080809497000758809a0801085000e34801801ac64001e08032ed033468800e0354dc001e08019930fd13080b2417954000c02634c001413d6ec00169062a0009001cec00060080002908001bb25c801004e073be401ca492f50067208010a50034e480360cd480001c44ad08000237dccc000a08009ad004590804402cb5800160214a40014081be8700014c806008003b9007634806408004bd0cac74803018a29c0024081864003808016a90021d48004089f25100009c80240820c5300029480020804b25006260800608001af5d2c3c804008063050006fc80c8082723f00007c802805aaa4002a080000d4346a0800604fa4c00840808e79004e3c804e5b545002d0,
  0x60b5b00044080184d000ba8801e49f4b4000a08b3fb700001880200800293084a1880060cd94c004e0868f0000c0c81b800720893b2d00001c80fa0802fe700084080441826780006084157f000164800a080022d53a1f8801e08000ad9acbfc80c2080085d0047d88618081543f0000f88052080037103ad34800e47bbc8000c120110001c08013ed143bc8802a080534100120c802c038f74001e321cb0004208006533f37ac803a08005c9032568802408006a113d97080120affa4000c08010af00d7048014025aa40060080015d01dd1c809408003df00669c8072848340002008247d300010080e20b1864003e080092b00f740802a03ee64003c020114002e0800a9307b7c8803050251800420953aa300000c80360801c810273d8806008020c500f318804e23a50402c40800dff00765c836e080060d33c02882a00801f9d0088b8808a0814c65002e9c80160808c5300a3988020,
  0x801e4f00741c807810ba5c001e0810111001e6080262f164c001c03d7940036046ad0001e08008337e4d4c80020805ea5000310802e08002dda01e1480800cf08c006a08005a7308ac080900b06a0003e123c5c0072239b40001e090116500001c800608009071fa7e8802818f1c8000c0f5df0002ab5b5c4001208017c91c2a68802a0800653006bc48032100002f26b3a08022080685d001ecc8036080138b001cb08044080008b79439880366e711c001c080026bccd35c806c080020905634c80620802ecd09d028804c7399b0009c25717800c641c3ac014a08000131e89e8803c080112d168a8085e831eb100030080edd7001050805408001b1021d9880300800a6f0449588020047a980066081c1bd0003c4800a0821f530006d8800e0800be9320a4c801802c534005208024dd0c871880800247b800ac5a86a00026dad1ac00480812eb100031c800a,
  0x659580032081dcb10000c480480800bcb79d80c809408118bb00450c801e08732a7000030801e0801efd01fa4c80621a581000fa02126400120e44c80024288c30009c08002930b560880a808028210020b880fe24a72c046201bbc8003608030ef024634800406aca40008034e7c0016bf4af801466ea434002e317d9000147debb8002201bd74000c07f1ac002613f3c0004c037308001a01f78400540800c89002474801e09711e7000010800408016bd0422b880480a5ca800a220a27c000c080e4490002048030080077300d3ec8096242550006601cd640090080650b014034804a01eb3000fc1153a8009a0800cb305f694839808006479ed3ac82340801ec510e8e480163ed12000ae083926900057c802c2af80c002408000df080016f0186f5004c080246b02e59c802c0809c9d0095848042097707900001080b2,
  0x80098500347481200802f83000a8c80a4095c1400360800aab004148816008007db03c168803e080230b0024ec81ba035b0800a8080562f0005e88192082746d00015c800801ae0c001e152d28000a963414006c0800355037974800e0813451000950801e01fa84001802fa8c013c3b6f1c00aa24f8c800300aa408004e0800e27475964805a0854f803e80397380014041690001808064490084e08024034fa800347ee8b00188041f600030022a8000520805b49007dac806e080317302960081080830d5d0003d08064080049d220968802a17b0ec00126d12500078055ec000180801f0f004c50802408012c1001ae8803e0801d7b094b4c829e082701d000870802a9d986c000208010f1007e98806c09e9200066356abc028e0874ff50001488082aa924400140803a510061cc8016080001f08000352f21a10050080085907418080ac,
  0x805957000a90809a080296f001bb4803208016f91d7fe88004028ad00006080701900291c8006083611f0005b880c608125d10014948008284fec001c06a9bc00060870799000048802608053f5001d6c80ac041a6c00380f035c00f008050d500080c8040198c84000e3161c800de0876c2b0000dc801c08872810000cc80d8078a2c012608003b90103c880a20802a6b0a512c811a0801a0312aec08012094288500003c80140812689001a54801e080062b006478804e131da403a604c05000fc0241c8000e85834400160813e8b001b30805016aad0008201be7c006608007510224a08006c205bc00381b2d5c00a89fb734002404ed6c001803c614006c08002952cec6480120800b51081320803408006d90026e88014089ce0300005080720800bc30017148010080024101cdf48002731ac800d844b4a8007208013570903048016a3006801b6,
  0x30300000e0591a400b2061f80003072fde00054034ea8003e0800d3f028a5c807c0869463000024805401a46c002608000e5c9527080520800397954a4480240811b2d000114800208c28270000a0801c0803ee10075d8801408001df00cc40802242c7ec0032081002d000328806a08087400a4080a1ad00511c82a4080276d008364807408124b100061c803c08002bd01459c800608003fd007058805e185124013e0802e3300153081dc083e5070004b881f60a03d40068081f1dd0003ec80104db9440008134cec0022145788005008025f707853880480a1771d000008800a08007cd06d28480121acf40000c3117d80014058d8000280803ec302145080380805d3d00064080180455f0003a2c5a94008013e19c002808044ab0013ec809608052001340803dab001318807e084f07300005c831c08005bf08e8b480e608012fd048008809008025cd00293881a4,
  0x271470025408040870062a880461d9b5c0014084365100004480288e035c000208005cf00fe6080040800a57027f7880960803067001b548006083cf670005a0802c2738d80162082fac700014c800a19b8d0000608116e70002ac80e00b93cc0052080012508005b3017341005c086755900023880b4080be9f0002e0801e0806f0d00050c801c043d6400020851f7100003880120cfbfc002203a740004e08064a3008484808c4f0a5c002802468402420802113002d2880900828dff0003c882b808000df06e7f8800c03dc100016080c1030045b48012080245f00bdc0803c080253d0e2038808408000b508002870192c1004a020cd4040608004550ca7a08038080189d1b1d50804006c3f0000ec0d61c003a08005e7005fa080200800cf7068720803a081574900146480140801d390025e480220803b5300b8808014030568022c080004f08001390c2101004808c07000442d6e7802460931e4002e,
  0x8000fb32736080120ffc240014082865100010c801c6b961c006e08016070cff8080840802a130175a881fc8275800098180001710f43080fa0800dd301887c80120809af3000708802a9ed00c00662784d8009c080019116602083d4080014b02f4b88076080017f08004d5029ebd00c00a9e84001208000bf019c68802a080027700639c800202b85000f608001af08002cf0139950006476b1800180a66f030000088040080d21f00046880080803d1f000ed88192080081505e1fc802a03d1600018080077924821080640802d1d003af882d20801d1b0d67cc819c0803ca7023c648020080307d011e6c805815c0cc014c080156b0401ec81f2072d6000120801df904090c8046080c8a1000690805408000ef1e4ae8802c0800287099650800a44cdb40072054738006c1afd6000300dd1000054080016108003d701a3b9006636267c0038155be4004e631480003c0804b59001a9880600805a1f0100e881fc,
  0x1e876c001408034550184dc808a08000650287f8803a08001e7183564804a0b2730002408775f30000b8802208000a3017604806e080028d059668800c1a8a50003a05796c000c0841fbf0000cc806e70c618007e60a8ec005a08091510003988036081251d00040c8004093707d00000c81b808047710010c4805aa397e005d4027768002c2862e0003c0804e7900236880043d16a0002408000c7012d3880503f5af80076080004319d52c801e08008f9001fb080840a4dd8003c08001bb058050802c0800a631d57788010019f080038080013d02091880d24d3a64001c08018e500141c80240800a9301f164804a38ee50001808002ab00b080803c6e43e8002a080353b04f6c4807c080028700cbc48038080005302ed5480180802a8b041e1c80180aaaac001c0801c1300c0e48018081358900015c803c084f80b00006c801a080010d08007570100b90016080078b004134806201b0f80004,
  0xb84218010c0800d552aa4d0817408030b90013c882308651380010080004f08000591371a9002c0801fe7006af0804003603000ba08003374dedac800e08093b50001c080220802627000f8480241a535c00d434498c00fc0803fcd0013348204b0af44019208038cf01f10880c608010bb00285480840fa514000c080125300175480702421fc001a0800089080011906e66900360803a03000784807c080034700fd2c80180804f7b000534802408000673b0724804251f5580030203508002608051cb009574802211773800060800eb9057594801208261110000a8804a6319b4004c0804be502364c801810583400d80d0164002caccdb40066318e7800a0080ba0d000d088096c08cc4023a0809a4b003e8885640362d0000e080422f02b5dc803408118db0008ac800c080481d001f8c80560802159002de880400801bd70ddef88014089ec29000020800a0f9924002608001bb086b008016,
  0x803f0d02bb6c80aa50e9a80090080a9070001a8805a08104530004fc8102080442300adc081861d66a400e411aa7c03de07793000460802e5b00d4f48014080028d04eeec808202fef800426641ac0042c15570000c080560f002568802a08000b3029334803c07f95c00320805cc9002ee880f604022c0052c238f8001408006f70f5090802a0806d3100643480c4080025100dc1480da08025e1017c20800a04d2bc000e027d700046d68dd4005a0804ad50043b0800c0fa6f8008c01a6c0037008001673143a0815c26efc8017a080a49b00189c81f408005d105585c801e4308500028998f40000e08230530000ec804e0803f59002f98800a080023b1c5c6c8012b1a710002648c70c002860ec6400561e7c58000a05d03c00063c5028000c122a30001a083410f00011c804095949c0050025534002a,
  0x804cf30247fc8118601a1c0072080420501b00080381f9c30001249df8c001608000c1080070901284100da01bdcc0052ba58380012ac6a640176080082909c458804608013d5004adc82b808041ab00249c82dc080c00500210c80e008072d70081dc801008024af011274806205b58000900800925200aa08064310ed8001a031ffc0010037e0c000819f534003008003b302966c804e0800c8300351880d60801d3f0a41e4808c20e38400284a68a400060800cfb011388801a065c5400e2827760008c01ef2801ccaeafb0000e0faedc032e01aa78002a061ddc00180806b0f00c9fc80542f9c1c004a08019c70019e88016c84fb4005008021a10031dc80c659caa001240814d79002cb8800e08000b50adb0c805a023308001e2aa82c008e0803e050028508078244c80001e080026901278c8032021f20003a,
  0x8121e10013f0802e0801240048096aeff00000c8012080179501ad60805a029acc020608065a1002560819e08004ff08005d10064fd0012081f18d00064080040802231000b288018d7a22800024acc84000c12850c00b208003df08f4a881860801bef02da8c804e08006f7021ea080aa08001f3039c8c817208008f9001e48825e446d84003808009713585a480160807b1d000390801e1781340032051830001e04fd54006608008e1030308806008010730ccc68802a30b9a400460800407035f88802a08040f70009b48026080795d0006c8801c0800511075b7080125e7a9c00d4080e84b00187483f001c3e40052080391d0005a0802c080025701451880a008036230053b880cc081863d000450803e081188d00017c80661532080058064c08004408069bb005810809a0802f27001c44804e080007f01da60802a17556c002a8506980030352d88003e07b38c0012045fc80012,
  0xa51c80024080103903e8208036050acc002407d25c009601ee4000322b867c000608020b9008ef080109795f00018080001f0bda8080540802a5f019638800c03e940003e080159b1f2f8c819808458ff00024480d0158fdc009608008bf018bb8806e080e63f00014c83c408299f300009c81c20802d1f000660800c08d4389000018802c313c900072081484f000d04802e08001b705865080027e22dc00460a5d20000e063c94000492af2400240800c0b09e1e480bc0800f6b013c9c80960f3e9001320805f5d00bc54800c33acac00180837def00010c806aae6ff000120542dc007208001cd03ac08808490f78000380828f1f00041081080eb700008a18af94038a3af178013808004cd005ac8800402e260002c08015911f0b2880520a56cc00262fced8004c08018f500be8080b40801529020dd8800e08001a30131248006,
  0x22d3dc0008b062ac004009855c002a081959d000330811c75da4804b60b81bc0022083598000608001cd00f4a48038080564b01eab4803a10000356e28a8803ec7b6f400ac08001757d9e8c806004299c001e0803c0d0015a8800208030670006a480583ef604001a88ccc0010c0eaeb8003e6f6b6c00241f9064009ab09a900090050d9000321e7acc0016100001308000715ea101000c0803d0d025a28802008020ef0d655880041b34e0000c080103d02d0788012087142f00011480361dd6a800141d1df000645eaa4800380d4138008e0801ca50008348050bb56d405fa08078790007a881a41837600004080169f0263e8801801ff3800500dfda800160800b291e31ec800c080097111d0e480080801163001234800a0819cc30005a0804408004ff00c93880600fa2280010532938003e51319c000a,
  0x83673d00004880740800851021b0080282fa8700006080358d002544804425c094000a0802419011f88803610f74c00260ffeb0000a03a944003c080001708002dd156685003e080fbb10009c88276182f0c01a20839e7b000168803c0b6ee00030053640000c8276e8001408000650271008040080062b01d58080241d9958001423645000f408007ed093ac8804a611254002e080280301bfd88030028ab800205fc2a801140800bf50093d08190080009d080017f0af051003631469400262d1648002808001a3af7088811a21e994001408b093f000044801e080023b1486708108034d20007e485d3400cc543a9c00b411180c00d808013d5033d04804208445690000508090095ff0005e0757440006b93c5800243555c0003c080017b080c28808a224664002a0800035080004f073aa1004808000f1274e90803c0801480012,
  0x800151226c8080c2088989d00002c852230aca800f40800293074f10800c07936800380800ef9006ce880640800e2f020580800c09b2380014c84040002e58800c001a0803d1b003eb0806a080132d02682c83020808e2500089880181043f80012080258d00958c800a0800cbb00789080620e93a400ac08064c90003b480081bcc7c0004b455ec001a080a723000cf8801c052a70003608000598a279c8012080659301b6c0800c0802c390013c8804801f998001408000bf0729d080720802f7d00149c82b20803e1d0531b8808e08002511037048078059b1401160802683000c708144c8af38007608002f50800337009e35001e0800c25004740802a0801a2f00a02c801408d9c9100002c80781a2054004c080138b1f8804802c088b64000a0802875071df08048080019900da408030080cbd5001aa0802a02c06400720800745005aa8802a49e51c00182dc4740044080002b08000c73e3cfd015a,
  0x8001e7914a60803e08010bb0c08e480ca080280704e4b0800e2bc3dc002e08e02910000188054080c3e9000f3080540800fd10023e880086205e80012080440b00e38480be12df3800680801877001868804c0801c7306e3d08092026c5c009c0826c0b000c1c801808319c70000c4805a3c3190002238fb5c002c07388c001047f91c0090080207d00180c801a087e8f50000208052b1a40400023939f801d410c39002980800727080e20804a026254000a0812f05001668802408036cd000db0800608065c5000d5c806614d498004203566400480e43cc00ae080023b12a87880f808041770003f880e40a3070019e08004a901ddf48108069614000408005a7198c24802448c2ac002ad389c0002c0800233008dc88012948d54001c0815af30003fc802a0527580050080c457000688801604320c00120802ce300088880140e2a2000d0,
  0x8015c115279c803208059b3001598800a475b3c01500800eed001a4c80b008002cf1546e480060804739000f28800c081b80002a02abec00040e48c400141515dc002408009352984248028112f5c0050080b141000194803c1a554c004e08060bb003b90816e956284007c0865c4100002482a8080296f00743c81c00826a4002608010af001dc08064dc6098001e9ebf5c000e080074f4ea360806001e02000360804e3d006fac800c08443c002e4c95000264910458004e5546dc006c0803001000abc801e346e7800560800af3716ecc8006066170005408003ad0052188004080a4ff00c5a08060080658f011e2080960851497000144800e96a5f80024080028302c750800a080063d0683dc8044c8c9e40024080aeb90003dc8036083f07100008080c4031068006e080102b022bec8052080024101d53883cc020e2001c414d998013c,
  0x80327500177c805a08244810000d88104080014b00c2908076053304006201bfe0005a0800313080041b0126a500700807d59000294809e080d495000a30804208008270463c4808a1351b8010c893be000a49988e800540803ff1002a5080460802c87044db480060802e3f0009a88008080046909c84880d008005db04e5e88090123168027208106c700058c80640801ad50015cc809e080a58b007420802e0804451052674801808011e700129c80d20815443000450800e080095919b3d4804e0801f9700e9988040080364f000a68800808005a7058928817408000671b6a00809a080033731fc44817402e0a40096084e1550000788014b1bed0001c08005d10f3e2880180800d01096e2880200b9af8003608028210235cc801e086d4000c008000a3131140804008005fb032ac0847a080007f3b202c81ac080559700056c8006080028d033548809a0812b3f0006fc800e080085313bd88801023cbc8002a04a9ac001208111290033008072,
  0x46260002c0809c350006c88286080cce9006624805c2ec8a4002a045cb0006608002b308008cb00716d00ba0800191012d908034080011b1b1008800c0801a9303a3b080367f644c005008011ab001c3c81000801a17001e6c80da08091f30057708052355f44003608003fd6773a0801a0800199056ad4806408005d1039a5c8096b573e8002406d65001400800a49002210815408050ed000438823c0f97f0002808033b900a44081fa070cb40016080033d0398a0801e08000b3080042d02360500360804de10075d8801e0eb7dc00380800bcb02eb94801e080892d000eb0801801a9e0000420bab800742643d00030080493d002f5080940808dd9000d9880b6080abb900893c805208043ed000e5880cca467c0008c9375b80330080025f01dba880640800dcd02dd80801a0860740028080014b2e4d84800c52b1bc00243fe154003c10338c002c080220300590c808e0802ff9000bd08012,
  0x8b2771000084806c085501f00012c80c210cd4801f00800a63001f68827e0267ac001e080017f0dd78080161307f4004808019c7001df4800608157c1000138807a083218300008c8034080a5c100c1148012111c7800020800f2900674c800a080c7e100072080320810d270002b4806608170bf00013080580800b0316944080482ad4d000440811b6300042882b83625280262058c44010a115a2000be09302f700000c800e08005152c1d8880ae48ebfc007e08000970255b08186080396b00079c8024c6707c001e0801505000fe0801c08229c90008b8800c081d95100045080540800b3f15031880060a5174004e08024b504e540801e02570400a20800c1100ffc0808608006fb36b2f4802208041330009908038027e80004c080250100181881460813fb70014b4808208002d70053e8800e08001b717f60c81a236fd98008a56859c004a08588f500013080d008002b3020970818215db740046,
  0x8ca6c00a207ddc0003211559402dc080c881001514803408594010001bc80080c9f4c0016080016105c880801e0af1c40042080137b0a9ec080080800527002e30802814bce000020800b2d01f144806608a3abf0000d0801c0807295013a8880cc0806f83001140801e0bd87c00323768a0008808006b91d50b080120800dab4feedc800208000c101a888801c0801bd70034b0807e03090c009ea7835800660800fd30212e4810e080001708000e9496a9101780800577006ea0802ca89bf8004608300230006e480620800a7b126188801c03ffc00026d3f60c0168bd4b1c000a6f0cf0019a080704f005e7c802a080c5770043a880ea08039af004a8480463aec18002ca98eb00042080002f076484800a12cb28003c08006230101408054095568001a0807f3900707c803602c82800a2ac3bf4007602e5d8003229281400a008f0c910000248018,
  0x18987c01b208019db0052b880ee1030d403e0080024b081ecc8042996628000a0421bc004a04c000000606c28c008208001df0800241011491002a45a284000808012b302d94c805e08017f301b450801808002690b53e0800208000bf10c0fc80400343d4001a081a44f0022d880f4080006b5e590080806d1200001601a73c001208004cd00351080380801d951829c080a2081bb3b00193c80460800ae50d93508008b2ace0006a080041943ed44805a0658c800680800a610098488078080371b01ac388106080002bad83ec84e208009432f68b8811a024e0c004c0c70a4000e0806f9d002ba0801c1fcbd8003208000a3080018507655d0036080c18d0009b8806a61632c002a51efd0009808016ed01820080b25de0f4002008005dba4681c801229faf800280803277000c188030080098f005d48805c01eef0000c0800ce3042e48802e0e17bc0048080cab50018548024,
  0x800355005750804808012c100e380806c0809a5500b82880660819e7700008c802a040f480060081286b0001a880100800139076e788018080102b006be8805c64b040002aa4b17400fa04d538008a0b14a40030080215b00f33c803e0ced380004080006711088080740800377047888801c0b28600050080016103364080241304d8001858785801bc2e0e1000600801a3f002d108064081b3890002e880cc0805125002d3081ca08030e50015f4834045435c0044080eab30001048046080021d04693880a408000a31335408006093bbb100001480400525cc000e0827013000388802edb4e54001e0800167076b00804e06f69c000808061930080848022080411500db90802408001af047298800c55941000440806dc30173188064080067f006720803008014750b8e0081e607ba44002cc53e04001e2ea1e0007e087103f00005c80360801369052088806a0808d370137ac809c,
  0x80145901d90c801c05df2400380803cbf00151c8058080438b00096c805c37f25c00222395f8008c105bb0001608012bf06e58c803e0809f430029a8802a022264003008084a90027d480300803f5903af84801cbfaf0c004a080285d0085b880060800871020174801e081963d0000e0802801dd9000720800287c900e482180bb3f402d45900ac01640891d3500007c811408024850008bc80460801aad04057880180800923001a58801e08313d30009848038393c34007c0803703002a3c803c080c595003ec48098080006d08000f104de550030080f77900028c802e080cb63006c608038090bf00004081762d0000a8805615d63c003cdaa7b40090025a3c008859fa240032777310002208020270070a48054080166d06768c80c0080036d00c60c80482f1b1c002a07866001c808009e310d1f0844a06855c0038082f64100031480b208005150083e880de0852d59000114800e,
  0x801855001510805801dc40005c080052f0046a8802a0373dc010204c0d000300800f310019f0801e4932ac000a080006b101580807a080142100b23c800a08039a1034cc8800c066de000540800dcd09c4f880480800ae7016a58800c08023b1098a90801a35621c007c0803b0300e97c803c080374900b22c83ae0800067530e5082f6216bec000608012cd2f78c88160080288100868880180800347053928804e08a514b000024801408068090006ec800a082330b00027080626bdf640046080546b03570080bc05f1f8002201cd4c002494ea14001a0347f800d8d4325800121229d4004208011451c12308036081624f0009f4808208011810a3500802424b118007208006f1869ff4801a080952100092081982d0c1002f80801837006d8080840bd138003c052b00033c32b5a8008c080fb8f000350802408001cf0800581007c49002208000b3055f5c802408071f500027c8020,
  0x4abab8000614c01c0030bcb17c010807ef24001ea594e0009608068e10058ec8060b66ba400e008040df00052c80060809991000bd8802a0800779b95fb4801cc8b9d4000c0492b400c208023a70c7b80802e0a0bcc006c08002ab04131c80fc037e24011c0714ec0252080283d006818825e0800da335b144800413920c005a021300007a08001df2a11ec8016080b7cb0017a0806c080388f000ca880260e600c0024080006111af5c8018029e4c00c0c3a294004602d7080054082f8630008108030332f10002ab28204004eb6dfc0002a09418ff00000c80140819cc90005bc80241d9d7c00343d38b4007a03466000a008000b508000e50d36e100ce0802acd0303a485f208000670800133090c61004e01e38400c208018fd12e5408012081333d000a6c806a0800f4d0f96a88002057ddc001601bb580008028348000c,
  0x1c3e24002a0589080048089ddab000018805c080bcff001c10806a0801337049ee4804a6f2a280030d058f8001654e0040050080046300d21c8030083b77f000694813e13ad80001e80f00c00340800829003c0c8060080f599001d7c816a0575f800349de5a0007e0810dc50001ec803c083386b00090c8024d9ae5c0062454ee000164b17c4010808026270503c480ba0800b7b33465080740e076800840803be105ad40817e02dabc01a4080561500c534802604c750003a08006a146d37c800201c7a800de4f1c740058242bd4000208006470aaf3880785a6ae80132080151f000e2481c208000bf02c330801e080064900759480463420d8000c0800a1f0036f0805c7606a8001c6bcd6000c022dd60001868fcd0005a0d2864005a85bbb800fe080538f0063bc80e42d053c009001b16c0046,
  0x80025f0530d480d20a56b80130238428001408016070024d0804e25bc74005a0800b291bbc80801608001c90700d48024080065502d384801802a72c006203a9280024080033b0124f0801e04afd40070073e9c004e11d588001e080415900036c80189baabc00560801aad00d90080040801bd104ac2880b00f677805684724b8002024fc2800043d8780004208022210393cc803c0800a6f004f4480aa0819e8b0000d0802e09bab4003e08160250001a8819849fe08000c0800f67001210801c103b78000c080023bb3ff40800201e64c001e1553800046080f635000234802c3ba9dc005e08010b1007860802408011d1311f88800e080292101c0b4804c418cec004808098870003848068080c853001e2c809c0800c95004b14807608705b9000120819e081ce9d0013d480f2080085f00d1c080b2a9c074034a082418d00042880060802f0900116c8058,
  0x80102500c408804e266a6c009208029d706aaa880042e7880001a083324500019480360819a00024080811d00083880600805e8b002048800a03846c00e008004a925f18c80fa05ffd00090080081500501080de0df38c004a080b8b70002e0801e0800029475e7c805402a1f400640ef5bc00120816f1f0004b0803298a04400a208002ef00d2f88064b09a60017008005f304df80822e0c14c71000004816c026514006e080083f0021b0808a080024b009ca48022471d3801040801a7b1a317080a6080232902eb6c803e083745d000478801008002b33af4888002572efc00760c427800660800d8b019794803242ce080012444fdc0034080062f00549c80027b0878001008481c30000a8808c080039702eb4080dc2308680188035db802d00801ebb01899882ac0800115547a8080100800065080015113b5a100080804b070139f0801870ece0000a080130d0ebb848008,
  0x80059900d3a4804a17ec40001e6a9234029e08004fd0709f88008396008000c0802c59039fa080040801669013a588042491cc400300800f53001e54800807bc64003c16eeb4003c080654b0003348046bd1398004e0801b910095348068320c8c005a1c245800a211a3d4011e08069a300025883e6080136d020e3480c4080f7430000fc80304d43fc002a080262907470080860c976400040800419031cbc80260cb2a00028080008b01d010802aa420d4001e7d7240003e0800e4b0937f480300c19c4033a080088313f1d0811c08072b3019b28802a12db34004608002590809e88018222168003e5126ec000a080134501fc9880a4080a829009ad0802e080003d072204800c4712ac001a421928008e08093970012fc807208044bd000498800e18323c02a40dafdc01500800e17003f84800e0859a13000128807e080074f0660448022,
  0x80c3ad0001b0802408001610179b8806c080061747be30806c0804b13018b288014080637700113080405cabd0003002ec5000020d171c002408026810d67a4801e13d7880036027a7c002e080065b01a220801e080009d080092b01b15d00a201db20018608007eb00624c84024dfcd0001a08007e116cec480c408004eb051edc803e0811fcf0002c8800c91ed00001008074e10067208030080179b040680803808001f308005930105d100363344fc000a057ab0000c074dd8003201c08400a2490c90000647c80c00ac080774100f3fc801e0804eaf0004b080500800107048530803c102c280018066b0800d608053f500405c80aa3502a8004008002ab01891881aa08230750002c4803e2965a8004e080c5a100792480249e7d6c0058080221b080e8c8006041268002a0800047149f4c8008080015b0119b4802a080345700064080ca67c6ec027608b1a730000c081b6,
  0xbadd08002a771d1c00640810cd5002afc805a043c68002408000dfc3ea908060080637f000ed0801a9c958c00b20c8cb8000608002f903809480240258b4003c606d140018080a69100683480a80800503016f14802002ed5c004e081354d000fb0823a080019100b264801c080006b080012517003500020805675002480800ad3d07c005a080100326767880aa0bbb2c00ac08093dd0001bc806c08317dd0004d480300805c0f01af048012080058f5ad9b0800e15a36c0024080011508002e300f7ad005e0800e3500a830801208005c90427d4803c3167940084097765500000c82b4035464012c0844639000404809404baec003e082b64b000088801008637cf000078800c08000a307a3d0804e082beb9000564805a0802b6d004b00800c08032ad06f1388008080a765005d98804e06754c02fa08012af001018801e0803a1f01cd2c801e08665000461b9a2c0014080141b047b6c80700800be1003b1c8006,
  0x423e7c001a08b1bdb00002080240805341000668807608004e100ab3c803ec52790000c040bb8001602e2e4003c08000b3015984810e09199800b00803bcb06c2c8802816654800d40842779000040802433b908007e08107510008ec8060a5c63400a008014450065f480900816b3b000ad481460801625294eb08168023000023e0801b25027ce48030080577d021474803c4cd094002408011d711eddc800e0801a11017f18800608006bb2e54e480720bd9380060084706b00023880221cc59c01fa0827cad000c20801e20767c002808000c11c6bfc8084080024b0b44ec8002080181d007628808a0800c1100305c805e0800d2b5b9e4880301ef378001e034af4006c0800e2f0039e480326d65a001240809cd90001c880c6080427d00738c80300e679c005608001e701d8c080c40802b27036d08830208034f1069064824608201670000e88016080003b0800199081a15001411176c0006,
  0x8071870008e48040081309900039c807418e13400529c18f000c2072eec000408123fb001e6c802a0e3c100030065070000e082ccc900025480100802cb700057c800c0801ea10704f4801e0800463066e40803c08002b300a578805c053db00172080ebdf00020483120801a2f001008805c08056150003708040080066544c31081d608001c190cdb480c6128308000a0800517004d64800c08d576700002480420800071201c788020626ae800100800cbb00de48800c080006703fcf08012a0692c002a01dbc80050c5b5e80040026b680026c803cc0070b01eac00ce0800d3f0d4350803c08007d3003368807c0800b8d001620804a0801337048884800a087e9490000488020966fb800180811fe30009e8804e0800e9b0487cc8106085f8b700012085a6047cac005a08244f3000960804a1acc2c000450928c0018080035b011bec803263f770001e6dae240010,
  0xad6840042319f60005a081a177000aac80180800e75001e1c80100480b40002080208900db88806c069b0000160806c7d0003fc80321beef0009008046f9002e1083481ac140003608a5769000044801e031648004608126400380801aad136b1c807c0651b4007e0b24880008080245f00420880341c2f90001a08001070b0dec80280817e3100012c80a80adfc4005c080ca7f004f24801603eb38000672fcb400140800a6147f25480400aa2a400b608008ef007e2883786d48d802aa2344bc001e080024b00ea48801a1000025aa116c80523e088000120803d190084e4801408001cd00a85c80a00320dc002c06b204002e1863c0001408001c90120e8803c19db60001e1caa5c003a0803e8700057080485cb7a0001203ed6c001e080002f080047f0cf00100020801b3b0076ac801c08002e30d5b6480060805dfd011c58800e,
  0x80d0600056ca15dc004003a644005c0800d130027748082080010f080028301c09900260856a1f000094803408007614392fc805c0811d4f002aa480c60801357341840813823f27006a609071a9000024805608057770005c88030080c72d000368800a08527c50000fc8018032bec001213335000260801da500dd8c806608006df0274e880a0080017bb4e268808408027b30008d08006080538100ae54802c211dd400160800cc7034fe080180808ab3007ef0800e08055270028ac8016080013710f9f880069b6bbc00120800161080023b01c6c900204a625800a808001250800191012239005e2b3ca400600800e210b837481c4b9c1d4001822cc540010080009708008ef01bfe50030080665b0130a480c002d99c03009179dc0084020f94023a080187d0798d880180804327005d78801a080045d5b339480540800a57139d8c8022082b5b5000d08804a08023a7000d64804e02d0c8000a08045bb0006cc801408162d9000154800c,
  0x8001b105319c80c208007cf53c030802208124790000cc800c2971ec0002bb5290000c35f4880046082fa7d0000fc8026298940001e03df2400700805ca70077f4801429122c000a08006f1134e38802c0801c1304d110804608006a10df2e4804808000e90b02d4800ca52f4c001e080007108001750613210030057e40003eb90e6c007808002cf012604806a0805db901128083c608016db0719ac81a401a60402a60800ce30c94208074080033b180e7880340805da90008708008080075534f9008060090a400040027540001e08c1e29000024804a02c6b0001008001d30d5a5080140b4718002408059ed0156e0801801e8b0003c040f180006080467b0012dc801e0800b5100aed080241182f8002aad105c007e08010fd003028800403df50000208018b30e38ac8006080023300b540801c0340680014062c2000160802dc5009a7480480374940042,
  0x801d5d00848480184bde24001208003d702a300800c080470f03ba18808c08009892cb510807005b53000546e9238000e01cdec000a37e828001a222094002e02b7e8006c082753f000210806e080562f004a148042080018d0c4ab084020800acf26434482166e16a0014402484800a605772c00022cd4b8000a0842ae70000b4805a0815fa30016808012080048b0096548060081a5c300183c80060800377039b7080120800511011dcc8002cd8638002a6a7a440042d02530002a04ff9c0052080021d0c3888803c0801105067da08060080c1090004e0805a04d66400560801a03003d00800a08040a9001b848090235584000608014e30852c0801402315800600804879042ce885f805a4f80050023ea800100fa2180024adaa2000622cbccc002a080017508002e305ebc9021c08000ad08004d50518b14072d4a4fc000a98e1880042,
  0x8cc4b400260802029021c38810ec04f9400940801229044a84801802d624002c23294c003c0f4acc0082080032b1c50308018889bc0003c081169f003198803c0804549033990809608000a3115efc804208005ad08dc6080200800a31003ca0803ac69fcc00aa08000a30326f882d009c983b000008819e081fa2d00104c816808080230001e48070865af400a80244440006081cd830012908020080b8d5005050801c086650f0001388018a857d800967e141c00d808000fb080035b011f05002a0c0cd8004e0dbf3c000201a518000abb99140032080b40b001040801e09748c0054022e44016208016bd003a1880ae08017410206448246100005905575081c80801d7b001360801648d14c006008053470039cc80b00420ec007206ea1002701cbe50003408016970195a880420802795003ad48008080227f0a19bc802e08008f90064988056034594001c,
  0xa6255c00040800b8900269480420803b71003f48803c08000171000061218401000802315000ae023f0c00a810070c0022080100301c500800e080610f012bb4801665f0b800e40935fe5000030815008307df0009908170080276d0005b080460802e850079bc81c208124070004e083960800841004e848008080107304a6248016080661d0017e8803e0801e4d00178c801c8f1114000205b340005237d04c005008078770117048072060598000c08007c9d2f50080520801a21050304801477cb9c009608b046b0000388030084846f0002a8807c080080f06c8d0802c3d223802dc0800029059ce080fc0a596800300800dbd753a7880340804045000420809c080010f0260588038113f0800041304d0003601dea400de08003f108006530069a9008c022c1003fc086ee6d0001a8801008005bf026c288018081f4d5000cd8800865efe80034024d50007e080e2fd001554800c0800fbb01bc6c800c,
  0x95afa5000018800865a6580030379bf8002408062fb0113b08018082ee0d0000e0801e08af90f00005c801e7aea48009a0800ceb00e5a4800c40998c000e08026590d100080c008029ed0066808090080308500332080240800745033e788054080f56b0001308094080161900f7388042084a52100005480e6080387d021b1882700868b8004608405430000fc809e0801505001e50801608009f5007884808a01c11000200801ae30640d080100802d49000db0800c4ea278011608365f90000ac80400801da50024fc80de08000a31f89f0802c03b8e8027a0803f0b0201b4801e08e749d000018802004c048001c01eb10001a14a394000c07a594009479e2c4007a089b10b000028800a0844a2b00012c80f208005db005210815a080026503a7f481d00800e2107bc74803c080015b00d9dc8118092f8ed00002480c60801bc50147a88026121244004814fb7c001e0835b69000050809031b8b00006,
  0x80042748604c80240803191003fbc800a08054d1006330800c080405d00340880aa080011913f04c807c877974005408003ad02d06c805c0800d4f273134803a08002ef07ccf8801e076a04007842ce4c0090080040908b2fc80443b04d4003c947e2400ac1f75ec0020080014b08001df13816d000601efc8001c02007000c210a134021008063ef009a9c804e08005e70028908010cc34b0000808001393b464080a8080cca7000230804808002e70053e0801008004ff00da4080780561f0007201fee40192213be8004e080340100618c803208039bf008d288006adbc1c000c1620ec004e030ad800d81fe5a800a63d638c024c0800cb90127a480900a629c001e65f08801d4081141f0000f081a40e431800440800c83860d20803c08001e70213c8806032a9f8002208103ed00057c802c0801f91035bfc804208008db02bac8801808012fd01fd188028,
  0x801da501cb80809c0800841b80cb8805a0806d610011e4819c18ecf401fa08017cb0052b88018c0edc804d408040a9002d7080d8162da00004cc6198001e093bc3d00000c802a5d34c80050080098902771880e402e16000363f247c001208027e304ed90804008001851a3c10801e05cc04002407edec0018032d24001a23dfe8000a08001c9a5605480201cedcc003403c5ac001e080871d001f5080c2d1c074002201c5d8006608002bd09021c80120800f0b0d6788801e08000df0800191034d1d008c02c4640048510d6401121674f0000c09c6a801c21b1c1402b2070710027008004490072f08090020e50004a0802987000904800a08028d900af388044080bea9001900805a08000e901d18c801c08008690b8e3c80920801c9901555080ae0800655020a8c800c365b3c000c0800dc701f184802e026cb8000c0800089027c908002,
  0x80792500124880140800f9500e74080180829983000290804608455d5000174805a04a0d0001403258800280909780008080058f002ab8810c083f03b0002d0802002c3b00052029d0c006003366c01d00847fa500032c834604f620000c08120950009188008139b980094070350003610481400300800ef9139c748056080098f0727e880be38fa84010804e36c003c0d08b400ce080b14d0021888042baabd400a64142b8005c2faa9000780800049035300803c0863680006080b39b000304800c0800a7fc7ea34805a080050b08006b9003431006c08004c70ea2d880e2080158f21ba6c831e02f988005608143d70003bc8036074bc0001003bbe00078080014b0bcc1080020801d2300709480342d5e5c00140801a7d0228a4808e08008f501a700800e081b1c3000ecc80060800e5717e3b8806a0990fc0012c337e0009609552c001a,
  0x10d72c004801ad34004808002cf0d9e8c8060080489b00067c81240b5884021808026d50066ec819608003e50085e080f8080c93d0004908238ac530000020ba794002a086ace100006880b451eec0001c02344800149c7ea0002a1469bc0012080012508003df020a2900421b0ebc000a0803775007c50800c04b1680026080792b010664800a080d2830046f88032084ced900007c8060080050b009ff480423133f000280d0b60001202f1b4006e454d2001d2bae484007408007db8ae2c4800a080004318894080087da47000a008010af1a03d0803c3b9f28005a7fd5d400f60801cb7009bb8806e0290bc0010081c8a7000744844a08023ef0006d881a4048480007204c83c00200803ebd0023848018080354100740c800408030df0788c48008080ec0b003d04803c08014a1059ac4801805160400cc3af4ec01b00800a994b74a48046,
  0xa24f3c00120351b00078426bc0003c0801b41009038802a0806e3b000254801c0802a5500f21c8026080329f02bc10800607769c00460800aa900a5d8803008d606d000018807e080c205008c0480420802f2704c7b8800e0760c4005e08025070020a080960bedc4003e0288580006024af4003a02e218000231e9bc001804b98c008208000890579c08150080028d50a5a083f2080004903df04800408082df0001d480540805f09000e648042046638003218a4e40012188380005808008150a8390805c03d8b8008e080015d01149c822210b37801160809247007c3c800609c580006a3da70c000e8368d0001e0803cc700b29c80120800a97015df0804c08005650c62b8800e03a454001008006d3019704802408430c001408003cb03829480e40af90c0046704268003c08145ed0006608006080963b0045b4800208029830018108096,
  0x4f704005025b9bc0034080055d22812c8012ca41a800bc080ed2f0001f0802208000b308002510e049d008c08071c9002a1480340805dd300bab481dc0205e4003a080079d1f9800802001c0c0005e0551dc001e233418001401bbe0001c113a1800d808086d7006e588284080101f07e8f08250a0db50004e080038b00a314800677254800144a174000060800c950032848078c5f3a4014a0a5c70007c08077210002e880aa0af2c4000a080169f0c3570804ab5dd140060c8efcc00061d0b10001008000e308003c701b3f1007219bf0c003c0806b9501bfb4800e13ce3800244f55900022080011504b894801a0800595051de8805e01c26c006e08002a1b05d00803408006794c9fc8864408016db000a10809a08a8e4b0000548048030534014a039918002c08135c50003a0807e43768c00040bb59c00088020c4003c,
  0x216b0000c086d8bf0001488048078388001808019db1960a88064155f10001e0899869000024805015efa4007c89799c0014084bc0b00014c803002f51c012c08003c70b4fdc845a08013eb085248800e03c32c00780555bc0022a8ae48018855cfe8013e133504001c08021e912080480d208000b50800355013fb1004a9beb44000a0800a8b388cf880361728b4000c04dbd40002080109319774080060ce132d000004805e091d28005c0a5440003603b5fc002e08010fd003798803c17a30000061718940078080296903f2dc808a0801f4900b730807a97938402884ba97c023a08024cd0006c8800458a1900078080096b0d4280803226026c00dc123cb4008c030c9400dc080a24d002874823c08015971229fc801008000d30236f48044050f440010b1522c001e9ccf7800069f68ac003c,
  0x181c28003c285dd0000a1027a4003c080050901119c802423e194004208004ff08007eb003d990012080493d00033c80120926d0001e080501d0016bc802c3ac6ac001e16a360002e08002930075e4803008061790026f4804a08018df0ccbb08226080826f00c75c815e0805fe7008ba882283cddf800e20800047034b8480080802159000a5480b808035090010bc80e408029030836948048080968f0009e4806e080022d0e4dc0801614f394007808027770051e480e40805aa100c84c801208000e308b3f8803e024f5c0060080b92f0002cc8010686874009208005cf027808808a08007571ce1f4803c0804c8d001084800a080187112a2188066080006dc5f54480623c02980048098918027008001cd014f08812a0800f070308ac81f4081b83300187c81ba080204d091c98806c08000595e0b30809e08002e7030a0c800a487ec0001e369ffc004a08000ef04ba308040080074b00b91080180861c00008,
  0x805689002b54807635e87800020d43a4003401aed4006e080018d080059f019271009408080cb002208801a08ffc6100004481f80800c31020f8c80162583a804e00800115080016704681901e005635800600800647007278801a08087b300bb248096085ea8f000058801e087491500004c801e080147511ffc08046750b64001208004815b557080080822291000280803cb2fb380034080a9fd000de08014046b58001e080cd3d00088c804e6a36a00004031f9800420800335c4de5c80140800641010cac801c1f029c00140656b400d20cd83801360234b4004a08002bd952d188136080ffd900017481103e392c0402123ab801a40801cb71204d080460816cbb0000b4804411542400601dd03400a00803fd30020348006080015d080016700e1f1001809cb4000182f5a70000c323b38002a08254d70000fc800c0800d2b1014b4801a0800059080025f0d2029000a040c2c003e,
  0x800905085ad0809208005c9023014801e080030155d11080042ee468006c0806f850035d08236080015b080026906259d41da0813ae3001190806c08016090a55c8805801b498004206eae400360801051001e18801a1d102c000a0800223c230108074060158001e045a9c005407e39400640813c01000d74803803c53c00a008231b50010a480360472e0000608000c101dc7c80fc6aa21400b6080f58d00011081fe08002e32047dc803a401580001a080220902530481000800e8f02ff64831a85218800be205c8c0050080198105f2c480180800c9100160c8192477608004c892470000803c2000004b118d80032080263b001094800a332b80008c08de9800300800ffd096c08805801d388006608017bf00d23c801409e6d6700001480220800527004b60807808002953cecd0804e08907c00061ef1c80002082312300071c8066431308005a,
  0x260d8400120945c000440800511098438804c08007cd1e55e0801808002d7175dd080601af3d0000e76960400665b3718002808d1f803ae080b68300090c805008396230000ec800cd3627c0072080277701b10080520800529a37dfc803e74e9a0017e0387b4028401fc4c00464e8f10005c0803b8906e52880361fecf4003a093e4f100001880080885b8007208001f7013a3c805808000b502fb2c800802c6b4001210df20003608003d70068e4800ac73320001e01c2540044a295cc000427b30400360800611003e88800e170b640078080094303fd848016080e5210057f08072d1abc4010a08104ad0049a880242a2510038e080102b00416481f2080975b000270808408198910001688086d310ec001c080c551000f0c800c01e8dc00080805f5700113c80c4081d7f7001104800e0800161080052f014519001e080f3770007648016,
  0xceae4005c08020b9008f4480420813865000c5880400838f7d00031880140be40000ba086c7f3000064803628fee0007c0804253015318807a080284900e3bc80b40800859001b4483ac4b70440200423e3c000608474e500012880460801d230017c480320800fd1001508808208021f503e76c80d2035c7000b00800097080015d165a91001c08030590006788008081263b001d388004083953b000060807ed43c1c001e082f273000078804407fd60009a0800083d89cfc8020083bf590000ac80cc02fb1c001e0677f8000a080021d05273480320876a0007c187db80098080060d0259a883c03226580150ae15280064080009706a9508048080bd8f001500806c0800c2f045768808c0807f39004d30812602e91c004008034810076148002081824d00154080ac080019105e84880124ef624001e1506a800962e9b54005408085eb010e848074080092fb6ec3480180801c2d000c74801c,
  0xb91c2c0162080005308000c711ff61007ead76dc02a0086a7710001cc807c737e740006080472f00a320800e08001e70340c4802e1000049110f588054080011b687780802c082362d0000f880400656880006081110b0006b4804a53b1a8000a08038e1009a44807a08006a1003a00809029fde000e209e459100000c80189ff06c00180800bdd0e9e2c801e278b8000084021d0001608b4623000054803cbf31fc002408b66fb00009c801e0800e8736b658802c65005001681c04e000d0180d8004a007924000240801df5012f98801c1dcac0003807685000280801145029a00800608167ef00029480c20805d3100341080180800fbb005e40802213a5a4001ea8cfc0005acc61140042078c18009608012df00528c80363420300062080108703c76c801c080325901559480540808ce3009d2c80020ba2780040905478000e0800509029cbc8064,
  0x80033db713bc80e0093898f00001c8054080410b0074b480ac08020470601bc800c01c8b4000c138aec001a1e813800400c2958000802ad58008a24101c002808000e908004cf013f750020cb9824001e08023b10013b88034043f500062084d64b0000348024d87ce400cc081ef77000134803008012af00f1f48036081f2000220800ffb06b0c4803208005ab00fea88060080035500a7d880f0070a9801cc0802fa503f6008008051410022c0800dc700bbc8817431a79001e00807fed001ef0801408003d10043a88004080022d0135c0809037eea0000279fd74001c0306fc00500bb76f1000004803608013eb006a88801039be98001e080004379c35c8006717cf0004a0807883001d6c808823e2e4009208007db15c86880720801271001b5c81300801ff3009dd481641b103c007808004a30041bc80040800293008b14800c0800b570dc44c806e08014bd00a87080c6,
  0x800af10a0ac0800c0805a9d001c18802e080344500b694800210f2b8000c0804e9103f2b080100803a150031b08264046d580020087ba800360808db500022c803624bcf0004c08fc7ed000018801acc9224001e0803ec300e0f8803c174250002e08001334a7cfc806808005b324184c80060981af9000028802808001b7015978806208374f50002a48022080006d0800251028fe100420803c710009cc808c3dd854002e0586f80012080310900096c860c08003cb0a530c8002073da8000c033df00058080a32b00a1a080146391a8007e0802fd1002df4801e08061910005c08028081a353000f908038082136100008081660800241017ae480262cbca8005e0800043080042504c04500080f2e1c001608015c1005c7080360618fc000e08007bb0243988084566060006065162000362b5a9400360845c0d0000f880ac0802c17000690803e084f3cd0000748016080008908000bf19f5d9002c1088b00052,
  0x2a2a4003603fdd00342080743f0143bc80c60800d2b034940805251d46400261661b0001205722c0046080065b061920805c08000df057d2880280800bdd001428802a080017508003550322d5002a096bd000720a962c000e080139d0021d08046080281f079c2c801a080481902129080d20801349000d7c8016045060003c080049d036c18806608009d93504cc8470d3411c00880803d97003144815c08000bf035cac8048083f04700051c801e4619e8001808002dd6ef1d8804808006f736a3088050080033504deb880780de96800b2080d68500015c800c080cfd10001a48020080016701b3c480842fd8b4004c080ca69000dd4800c20da2c001a08036b90013f080c4073ea8001e08018e505520c80260800be10337a08024034ac80078450ef8000c08005990f5d708022080061169a34480960800071044d608294080070900d1588260653a08006a08097f7005e2c816e161bf80044,
  0x3531ac00520801327001a40801e080eb07002bd4800e126f680036264c7c001e174040005408033cb000608811a1c5f04012c08140750007cc8004048c8400a40809c2f00704c807e08108b30010c080a00801d7b150f0085ae080460900112c80821d69a00060080033d3acce080240800b99010188804e03e7e400140807ced00dc4c80120800a7b005e10800408092470008b88006084ad3b0003fc80140841e7300044c800a0800095874920801e08008bd22239c803e9c702801020806e77004b8c815c0800d870757f480420218f8000a0804bb300504c80080348a4008451f1dc002808001610a58f4808a080003d054c48804e01a3c4017039238c00a2201bd800fc0800653273e60806a14e494002003300400ac07341c00920800b232f1b908040080b91d000450800c01ed080042d94cac000c7df994005a0826f8100010880246b50200092,
  0x8034f1002dd481483734c401380fde0c030208032cb0026a8802e02c9ac00620e5ac8000607c414004208001eb031bc88046080dc490035348002082329f0001d8800c0800133467bf0802e08000a301abbc8026aafb88000c0afaf0000c085e40300015880060801ec100e624805271761800267deb2c00166f1e90003008015f7166e9080240802a9d0635e88024080024b08004c7013b0100360808b13000f54803222e8500076080009502073c86365840e8027c0e3520005c080092b074b58800c0436d0001608018d90015848032099f80001208025ab0710a4801e184820002e059d9c000c080015b0ebbcc80020a0aa8003a0803a3103456c801803acbc00440800aab0015ac801c0da6c40002c1dfc0002a0407840042082f5510000c8801cb85b1000325f83340060280754002408007c3001dec8018079a3c0018,
  0x800fa32188bc81281502ec01de0e8938001408021c11357c08016d55904002406660c0170066064000c08000ad532834801c0800259080043f01aa3d0006080191b001e90807e08030c7004efc80300805b1f023f94801a080020b080033d039c81000601ee9c003a08008bd009900802c019fa80132080085d08008bf001ea5000a221970005610fa8c0012080521900202080ac02ea5801640800b9b04f240808a40234402160803f79036e008438063cd0003008005d13b083080460803277038a5480183f761400060708780048083949d0000a8803801ded8000a06524400380802b7b036dc4802e08005a70158888048080ab19000c1880a223324400240800443007f44803608014b7084c00803604b9cc000e0807075001d1880640805f1101eab0800c080163d047bc8801a01c28c006408010f147591480500802f4d001144801e03a0c000480808dd30051d081840800aab1b6b8881ee,
  0x46fb80070080856d0003a88224114710007804b02000e203f63c004276b3d800240771f000a80846d59000180829001b8600024088b08002a2471bc00660ae778007c080db85002400800c020d78000e08114c0040cb214c0042080006b1f54088012047e44002a5cdcf00026089116900001c8064080946900a68c805006758c00c608121eb001c7081d80800a67419ca081e20806f0d011edc804008009a300707480020802cb7028b6880460800f0d13034480208498b4003a08529f700007880080808a19000ba8808e080084121654c81da0809041009408801a0800683016544801608021af000a6880b00800d210091d880040807af90012908048041e200026082918b0001348096075cb8004cb70870003c13cea8003c08000c1080028706db6101ce08001fd01cdf48020080df5500220480840813b95002cfc80423cbb5800b405159000ee,
  0x81240004a08002d704831c8058080028309c564800c0ceb5c00080800d790203cc802e01e648003e05e72c0148080163900a524801a27158800be083db25000324801e080055d07cc8080540831a2d00004880ba11ef5c005003923c00d6308d780020084291300057880300871c9f0000e880240800bf53c3050805e01b48c0090080152b001164800c90c5dc00440801b2301fdbc806a08406001f408018df001618800c4d02600004081d5ff00040880240802f8304bff0811ab52d5c035a0f1d880072080345700366c80420800097043440800208003d7063304800c65362c0012081422700040080ca94fc5c00b0080020b00e9d48106080010d01b9008138081112b00549080240801849079248800e08042190010b4801e05d37000180800cf10019c080240aa0d801b40800409020a308026080ef450001fc80d2074c60000c708ed8002808004cf0a8a988020,
  0x829e33000ae8800a08002bd0229ec802408006b9224a84808a062a7800140231a0002e09ffb4019a06535000368a56e400100f9b04002608002833eeb38802ecba3b4001a08011f504ea88804008003f102c0588066080276d00468c803608007cf1bab308080083ebd5000070804628793400564a150800400801df9001548812e1115ec00fa080004703b7d8801e08000d31cf1f48056020300030a0805705002e4482fa08002f5b41ba8800c21d7a0005098b1c0001e04fab4002408040bd00ef8c804610281000320800b7b00ac84804c05570400800fa51c001c08003710062ac808c3631fc00fc08015bb05ca7c80100801afb1bad34801891d9dc00323855c80048080ce8f007628811408069e300028080cc01f2b8008808081530043f8805008025d901db2880d6082820500018c8008080173316e434806c080041901246c833c08018c1000cd481f6,
  0x8046c900377c806a08000e308003b9015bd100485b4e80006006f3c001ce0800593c9929480e4080a3d50007a4801a1979a800b2316c1400de08004a900cfd8804e08018d706f0fc8014089222b00004480ba0800a67292150800a080115907c9748032026a58003408002e71dea7080b4b0be1801a60807faf0007fc821a08000fb00f7f880320802c59063394800c080dfc3000164800c08331330003448076080041b0253688050080548f0024c8803041c2d8009608002a589c59c800a085e8eb000168804a1d6a94000a08000610254a0801408068870008a88058080047f0570d881e008001fd0167e8812203e5cc00d8061664003c02e18c00a60801b83039570802c08004bd02813880100800c612685d88014093dc6300001080460a2d2a500000c80800800a3915ccbc80120800199045b00806408000bf0ce748800c0656a0015008000e35efc8080240802a650c3048803228810c03f008003d10cbbfc80b20bc430002c,
  0x802fcf08f12480aa76c820000a23067c002608003cb080050300be410084a855e8001c9d3980007a08001a508003d70162ed019202df68002408021950006a083240800665185008804c080040f3f68408002080161b001054800a074478001e02178c0072c79b780072104004017608021fb0045b8821c14bf00007e3f421c008e08003737713488002080043f01111c801008363730003cc800c2126f4000c0802dc700b844806608cf6a3000048801228041c003c080123129fb2c805008227c900041c812a080075101510880147ad7d0006c138728007c0800e4b0a4dc08048081f7d700033080ba080052708007c300387d014c09ecfc00d8033fbc00225ea6d001343a5c280276080091d0071fc804608007bb1590f0804a1ff1a40006317f90000a08001eb0cb3f4802c08021f5067de48022108480002008045bb0008c08070080003b080006d04eea100200487a0001e,
  0x8017f50410bc803408000ef089c4c800e08003a905fcb0801265b0c400120800c89428e488012080621d00c304802e0831c850001c8804e080e4d3001044804495f7f40016093535f00001881fa38d694024a10f65002724c304c032ab50b5800480805cd70010d8803a08002bd080055d0097a5005408492670003cc802608006c500716080100800029311880800c0804a81004c68802a08027c500165c8002080107b0279108022025074001a0af1d8001c095d6000240813a810016388056080003508000833faabd007e0800251006b30803403a0c800300800815074838802c0824f000b208d76d700005480d2080166f000b28806e080c0d30005e4819002bfa4001a61c88800780800139080015115539900fa0aa8bc031204d550010e1f1c64002c0800517011bf4807e082a4cf0003e080400805243009de0802a3a0d7c00020803229000508807e4c7d4c002a08073570007a8801c080015b080040701d3410066,
  0x6a9080026080637d000e0c80780808aa30006bc802e0839e57000150803803a4c0024c083813d0003b880580800463a3fbd881582178f801802dac4801bc0802735063490800662f9d4011801f83c0060080214f1127ac8030080149f0013148050311aa4002e045888001e01dc4c0060120aec0012080023b08003f1020869003808007c900279880280ff798005408066b5000ed08006a1eaac008615b5780058d4b908008608005ad008a4c8040080363b00888c801a08007ed007c18801e5445c40040160aac002c080246b00b65480d208a33370000708516330b2400100800c61028d3480480c209400780804783004b6c805c0809ebd0004e4800408a782500006c801e08022a308c448803c055ad00086487334010008a35b300005480420829e3f000060801208020b100564c8026b4d7f0007808009a92b4f80800a080c5ef0001a4800c081bd2b0000e480b0,
  0x80062300857482be080091d356a60801802c610000e0928040018082952100016480304f6a3c00364fb068000a0aebac00183d785c002a2097c00020078980004e0801e8f00fdfc80725d550000180804f63001070807208008ad009a64808e1020f00030d02cf0003208004cd0094b480a61920c00024026cb8007451b99002580800409021160802a02c824053208302650001f8808a080021d08002e701b15d0044080364f00115480060800527009f80805e0815391002dfc801e08000670800097039df90036081352300132c80300804ded007b848044d31bcc0036080044f08004ff005279000c01ea10002e08023950006cc80120800d4f19521080500529f000166416940002080062b003b208006083423100013c8070080035f024fcc804408181030000d4801008150a300050480240802bf9003ad4804e310f0800140ae94000ac0801723091b18804e1293fc0042,
  0x99978700002480b4169f5c000c04dc34001a033680002808067bd000a50801208241a900075c819e01e3f000080800aed164a4080960608ec002a080cd510001c0807e022954007c080189b02c634800868d38c008a0802501082778801897f178001c080071f077c4080d208002a11479cc81bc03d6a4016e080005308000c114fa790012080042d00d55480980a39e4002a0876f910000e0803c08027b3007e8881b4b4cfc00032080036d01a0d481320800d8d137c18802460f9500030080024102f330802e080fa21005394801808000c70120cc800c0800a3101197c80260800139089a208022a9d514007e0800b11002a608032b1509c005405d86c004e080015d030e088030c066980016080011911e644806808aa3810000448148145614040e01f950002a04517400bc1238240022358b6000540624780024697d10006201f0c40088,
  0x8003f5052ec081560802ec300de6c801e080d211001518800c271440003c080044901c2d88002080017f4eb5cc807c08001eb1b462c80980806d270008fc805a08009711102888036080077310dad480ea585b480064080033700666080140802a6b007448802a0801079000d84800c0801b73002504800a0800611003fa88014260690000c0803c01005a38805e08001b700b0dc802a080137b06ce5880a40802653008060804e080265900447480a61a00280060080007f08001c1179e0902660b971a700000480b806f174008c0ced9400340f06840018080028700f9cc801a032a68003a08f773b000024802408015bb00636c808408040df004524806e71135800542916b00030080175d00dd30810609338403f608000df0154388002083995f0003d48048065fb400240802ed304ef948042080a135002f68802ec38dcc0014184c3c001e1d378800b2082ce3f0005948020270c7c015c01d7d40004,
  0x80059900c090800c52fd28004e0bde94003208146f5000388803608001d30804ec80660d6d000010080a8a9004920811a127a0403980800b8926522c801c35c9c4003021c6e4005c054a9c000a0804bbf0007f8809eb051a40006080c2cf000a70802238c814001e1796d0001a170be400060808ba30027b080280806023004740814008006ad26b9c0806c080089f0171588162063c8c02bc03ad64015e14a1f0000619e4b4004646b3a80084289a1000320e65b400162f64c0005023a0e0018c0801619000ab8803c24d090000601fef4000408000df1ff71c802a0801f970316c8805a08156250008ac804e0227e800140827bab000130800401b1680014080069d005300800a91605c00d408ed2c0030080b23f0030f480520801f990513c0808009221b5000040802e08021dd003054811408567df00027c837e,
  0x800d1314b5f880047dac00001208002870221dc8050085c9990002bc80de0805281001780804e0815d25000e74812c03b59c00520850009000048802003945800100442c8001e084a8c900003c8068093020500002c8004084d0c900005480f2080015d742610800a08000e3076a34803c01a61c000c080254b000e64800c080b0150092ac80b40802a8900219c857c355efc001a080005303f8c0805e154704003208793c3000020802208046d3005acc803036996c001e08002cf5706c0803008d685500006080060807e43000324800e208ad80024744ad000300805eaf01139080160a985a900000c805003110c00dc0ca4c4023004f334000a5a1ae8002c03d940000cd3295800a80801b250014a8800662516c0054172bec00060543e8000a080061100dfbc80440ca3ac004c09587400142fed3c02820803ca700057881600801073005a188114,
  0x8089450040d8800a080007f03440480200800fd9001bd480100951f9700000c80480815fd30001a4804a071950004c08011d701eac88020080c757002a38801c08010fd06d1a0802c094718002e0c15840032363008003408000fb1070a080a2501e4c0024083e5b50000b483c808049ab001d6c81322a31a001800801ecb0094a081120800d0300948c816abca7e80010085d75d000078800c486030003008015910b4c30800c08000832b19888066bd42cc004e08019cf001fb080124a865c002607856000160804e050083048050080f1fd00044c801808028df00753480821cb2a0003608001331fe4148006080071f13c9088038080574d01a8d88018080452b01a918800a100009d0685a4808608163150002c88040095bf800b40800209080023b06930140d8056bb000140808ee7000b48832e085e3c0002086ca8005408000a30800301069ee10054264218026408014e3001b50800406edd80050,
  0x80b98d0003b88028619a580014112760001046e3c0002408022750843188072052194002a08006170099c0805c2cb748008808023f9019d28804a377d9400640a72a4004e080002f08000e5403f81004e14aa5c012666f10800200800a573a91688018c54b680022083dac9000324802a965b50016201cca401e208057e5001e28825608002cf080047f00606d001408009492832ec805e085df970001f8801a0a30cc0022024300000208008e9011bc480a80c82c5700000480461edda0002052f9a0001002184000d415ba9800b40800449011e10801608004a31508948018080085d0f07d480aa08000430800083365801002204656c0014029d940066037d1800d01cf1280006dab35c008408002ef01e1a481a674d7d8051c6a7b10001617a12c00d4080760300f6c4804e080109158c12080340b3ec800301c9c980008,
  0xac20c013a080109d00ce60808e078474003c10bfe400cc021b3400120800b03005490805608006df00ddbc800608012970029f8816c0376800024918978015e0818cb9000cac80f62d48d00016081ad050007ec8026338678003c163820001608003ad23c994803c080052f04d964804201d298016a08090b9009934805a02bbb0018a0800b650b0124800808007d300d13c8064080003b08004e1043f75017c0800923006244816004d5d400366d63e000189ac710006002ca30009c294a3800260800dc90189c480060801993027220807008001758b0380802c390e3800405fc8f80066084a45f00003c807a0b816800a65e65cc01b80a32f400780d564400400867dcf00006c8044081590100242c800a030a200020080332b0101e0807e0812f71002794811408321fb0006c4845a035b98003e8e54f4004e082e1ff00011080cc,
  0x801a031f94d88064440bb000f219fea40016080033704230080f0080022d098fa08114080cfcd000168809008019fd01abc881200afd58003e04fd5c004208001d300e9988034080650b000750813208001f30de444827c060aec0018084b0c5000084800e08002590d63d8809c082139d00007080100805f95000510804a0800347a6e4fc8006080d4e10002f080640803871043cc8804a080a2c50010ac80420f9590001c0894c510000a880420807be9000264802008002b36e9a748004057e6400aa0807fed0123588018080003d04d338807808005c989aad88018080018d00ab98800c080a10500bc3080cc1272e8000c0805a110017c08046080292101773c81620825d6f0003f0812208046cf0008248024080f96d0008d480fa08007cd095970812208025130cb50c807208000e301d848801c206850000c32b78800aa080015b00d9c4800608f8cbf0000288096055e74000cad551c025817081c0084080060d0fbd8c8064,
  0x8b78b7000014801608a014d000030800808003a9155680801c01cc3800060803413006c5480d83f887400aa1d98b80022081f0930004148024080051703305480440771bc001008005d15733248024080689900074480cc08651fb0001448116080010f05a1d8820e080610900a59c817c0805deb000bb4805a0617f000280316e0000602a894000808001330a6114804e080371b001658801e01ad4c0124081c26d000c3c83684bb2e400ea0801e6d049a0080045bdbf8003240ba54000a2359800032036ae400120800407043aa88034080a673001110801210fa7c00b4081333d0003fc80620802e25006340800c0800bdd422228800401c56000780808483005d9080124511640044080020b049a84803a9c3c3000f286d01c0058081a57900033c8038080041917f0e480a808507a70000ac803a08018c1035a48800c080058f2cceb0804808010a30227a08140080c25d0024208024,
  0x6af5400180800ffd02c1ac80760890dab000060804801af1000a80805c870006c0804eab1b0c00d2080004f2ec20080e60e7464002809a34400080806ac1000464818c69c004021051ba7c0010080cabb0021cc808c0800517002c148034567da4001ed965c0004408165b5001c2880d802e1780118080a82b00085881dc0806647008020805419deb80064080161b0280b080300800287bb04d080020801c99000a34806402aec400b46d1d3c001a08001f701899880340800067237600800608025bd007d948032142610003415e89801b208011ef010bf482ee0812adf0025b88042da88ec00160800209006ee8803008000970e19d8800815677800103d57c800860af3e4000a080990d00c078802a06309c00a206ed30003835f68000c40913c800380802a6504b89880660800cb91af31482ec08000c146bcfc8008080332500662c800c,
  0x8003a90c792c80142e549c01ea08023dd002100810475278800063ec354000627dfa0003a17715c01020928380066cf20ac0002080116f098f7880a6080050b010eb480120886f1b0000488060080013d17e36880aa080933b00ceb480d009051c01b61e8598007808093e50052088014053c5000b408022bd01a6a8801846d93801a8080060d003948816a067a0c009a0800d87009900800e0801615000a6c805403347c0010082c2930001ec800276059800520808ca70009b480420800139014430805018ae10004208008db001ae4803609dae0004c3bbab8012208635400ee33559800de19edd400680800647004334802408002339ed17c801808005e7006b8480220828991000060806e0803eef0453ec800a080cb0300849080c00826fdb000090828808003592f96a0801433fa8800580317b8004a080327b003d24803c08084f1011e0c8060,
  0x4d3b5c000e08014751675b8807008000c708001512638c9006809dfb80046638c34017c08bfe4005201ee1001380803d19006d20818c08013d9044f58802a080189d0589bc809e080064d00989880240803a0300d9f08018080037703bd4080040844f5d00046880500811953003ec88330081311500186880c4024330015c0801105082ff88002080d483001034805a08001cd035bc0801c0803cbf013728801408035e7009620801c25ad78004a7c20ac004e0800a810036088058497d480044075340001608006b9008fac8066080018500979880568c2c1c00c40e313c006e138da8001e08005fb002ce4806a0801a3f009588819a1a9924003a0800ffd275d008128093f3eb000010802208001d301c3bc800e0800853001ed080424233f4019608065b9000f6082061493ec000c0870f7f00004c800608b790006608013812dfe8c80d23b1e000064370458000c08000e53520208012,
  0xb6d4dc000a08005ad00910880506d1bd800100da56800360800a3d0cb4848020080067910a28480841842ac00be080327503dcf8800608390d9000264803e1ad5b0001c13b318009205eedc008a037400004e01d024023a0801565037870804e080023b0177ec80ae0814ffb00023880820834cc019a08004630040c0803a109e9c002c0803059001424802408139130000dc801c08254c90001448024080919d000fe48036080099b01fec0803602a20400f211e930008204fe9c00080809c11000404803a08754f7000078805a08046090003fc800c080024b24a0bc8120caeb9400fc11a08400b6bbae58011e080144d19ba2c803005637c006e080005308000894f990100600805cdd00bd4080720817c170009f4803646c91000660855e3500023c81b60804b590006088250913068001408009d90026b080600800493029b30801c0805e69003fa8802a080009d44f37c8030,
  0xa7ae580024049dd0006606677400368b9ff8001e16a7e4000e08136f90005208010125c400024023988001e080089b004344804abbb7580042055c1c00520802c0f07b780801a13795400c4080433901224c80740803d1f0003d48004080490d000f9c801a21a8e000d2083fa4001205826800280576d800b0062918003a08993a3000054824c08044bf0004ec81f404d33c0012084ee1d0000708048080046905e8808016104bec010e2b8918002a0803ec301c284800e0800577062dc88022081649b00177c80140805c1d005b3c80600cda9c002e080001d0c7d4080140802195004f28802208003b90881dc80060800d0f02aa38801e07881c008608004a958168081d8078a5002de080410900124c80e4b2bff400de682f700196080008964779c807208008cb071280806008003135085c080021182dc005208002cfdb1ab8800e,
  0x362e48000439ef7000021665f4007e080808f00041080180800abd1819c0802e080020b2a635480ae08174c50001c8801a0806e930005b4802a172e800024036058000c08068bd000fa0803608042850018d4800a0805029007c20805608000b5155dec80c6080026500afa8809a080429d000ad481fa031ac005860800f0d37c164806097f77c001accf940001e0fa1ec004c83331c005a952c9800680820cdb00008880420831f1300008c801208be44d000040800c0800805353e28803483a0c00002080346d00349c80580a1ea4000c9c6c8400728a9930002a0800107080074b01a005000248fa78001608006d9055f2c800e027e50021619dd4c0010081516d0002c4862c0c1968900000480280800b150017f48042ad7f480012b6e7c40012080013708001fd042f910002093c69700002c80120800bb95ce8888004080002508008530892810036080006d15fd2c803c0800b1124f3548072,
  0x1bd3cc003040818400760817983001f38802c08025e101724082c2324d5c05ae081a885001160803c080424301a198800c0354100036080262900aa6c802e0f6f48007e080005908000e5135c55002a083db590000a88050084ac4d0003c8801201ce1c0012032cb0005e08000fb08002690239f5003014cea400860800c610153b88022688d04003c4e8ebc0032a0307800223ed63c004203b040008625a78c000a02862000020800b4700b0fc807e065ae00022077ba40086d408d000220800c83722b5c8030145a64003e06b93001a40c926800e808016cf000a9883f008018c713e2b8821008001bb00a2a880120801d950011ac803c2eb72c0038d89de4002804e30c0012036348006cb53ec000864699dc009a0802a13058b0080422b830c000e080170f02c960801e19663400189361ac007e,
  0x9ae784007208024dd0024f8802e08119a70034748002046f28000c0da150001049d0d0004ac6c5d4006a0816c61000e28809c08000c5027e10803004a25000120817c63002ae4806e080195101e7d08012047174004c08012710f85748030082266100006c8044080007f99f28c8012080499700074880540804e17030fe08064080033d00b8c880200db7a802b81d23d804fe080b8d50005a48006089c719000020802819845000061bba840036346d5800080800e170a4818801e0804b0701f88c801e061610001e0800e2f00df6c8034037a3400740fb2ac007c01b6e40078079f440012080025106c3d88002080bd6100677c80042a5dfc00843c9aec0012471b400048080014b08003f100ed3100840800a7f38f6e880300632b800120800ed554d6a4801a2c8e70000a082243f000d74801e0810c79002520801e01d7b400086fc3740078,
  0x80189d06a8f0818e09439b3000034806a080061705232080d40804c2d000668813808018550883a8801c080159b006090803605bf7400440801bd1001c3c8070080c0b50001ec810eada4e003b40800dab342ac8800208f518300004c80280a23c7300000c8024b5d484002c18c5d400d0080160908888480509ff34c001c11b8cc0008025124000408034c907bc54802a0801b73002fa0801e08068ed006894801a032230000a0800cb90d389c806873800400e41041340048084c4f30001c480123e0590003c370b58000608005db19a3cc806008000e90240d48006ad7140008e67f5b4008c3f0e14003a08000bf052e18806ebed14c00fa0c3e8800720ed3fc079402efb400240800199059e0c8016392ef80044082f6d70001408022080065500fbdc802c080018503d8bc806a080590301f1708012080008b01ef84807e080040907a1f0800c37ba680026,
  0x1dfd400c008015430078748012b5f468001c024810003e0828ae700088c804c0a336b300000c8014080510701bd248018081604f0000c48082050ca0006e18a5ac001c7c7f04002a0801e2f00ca3880500d62f80012080091d6a50a480181aa614004e04d488000c0b08d0001e0800a63001bd480180806b41000274803c4707a40114085a58d0000d4807808022390e52d4809c08053f500df348306416710004205e3e40082035688003623970c009c0809ac300099c80020530600034080cfb3001c388132195c6c0224080234500e9bc80b829c22c006e083d6010001c080280816ebf000b708020083555500017080360410ec000a08003b9041970807208005bf0f009c8078086d9e50000cc8008081e6b90002bc803a241cc8000c080002508000430675c10062080011900d724809008011e7000cf4801c02a51c001e10ebb8006e0e6384005e,
  0x8007b500b3b4805a0d64f0001c081070f00070880300802a970078d8800c2772c000a814bdd000420800e7500117c80141f743400cc08120b30000d4802208037ab01fc08808a085b63d00003c8020080724300119c80064fd408002408005ad01b740804c021c7800140e6000019e1c5de40406080102b0201d8800e1db2c40124080010f0e381480ae080425500ed4880540286b000aa0816a1b00016480220800ffd002d188078938478001a080dccf000194807801f28c002a03f2500052070d94005642d300000c04a1c800700815a69000318800662e0740036082a33b00015080020800185021e5c807208a5943000058801602a0e400020804d810015388052c864cc02ac037cec0438088590f0000848002ac7998006c0803c3500cd90801608001c908002f902916d001e0df908000808083d700b558802e09c671500000c804e080013d0ec1c080aa,
  0x8018d9004bc080780804fa9013050802408005770252d8804e06621c0108724adc004e175d40002601ab54002e0804e850013f8803601af4c007e0800d01154b3081505c3190003c025b480030036cd8003e6e0974009408007270d442484983070ec004464a84c00ac08001910b862c802c0279ec00100819d9b00048c80240812fd7001824805c244184001c0817cad000a8c803e8752d8004c0801d890009c08014080365900d988802437a93000b4083e9f3000238803614ceac002a1ca9f80028177ca80014083c71b00037080be500b2c00488d333c000208001f706ad20800a080300105fbbc800802d49400060810d35001510801e73f01c0060080069d505ebc815008003fd02ac4c82dc081fc030000bc80640801e9500870c823608079910004a880240800595011ce08094080727f001bd88008080e80f000988808a0222940018,
  0x8003591fcb78801e1c3794000e741d90006008040430137f0807631c1f4003208004d59daae0806616c03400064625f8001e080007f08000e505eb15007208002b308003ad0081b9009a08e13e9000054849e080b0cb006f188090054ac80008080041900de38800cd437100012080452b00d70c80060802333004400802a01e26c004808000fb05f84c801e3c18e000480317f0009474788800d837c30800b6080b2d300107c80282389bc009e0800e710030808052080289f057864800c02a48c000808035bf01c1248004080008b0defb480720801639144288805006ada802f4061240027008a048f00002080d8384890004e084af4b0001fc801c0801afb023334805c0223340066b0b0b800220203040050082d7310000948028081b92b0000e4803608017d5009d9880241f5d50002a080115f0094d4801e08044ab02bb608014297098007808003f5056f188004,
  0x847ac80028080062304f428800c080247f04f56080140d473800160807e9b00057c80207533a4000a0802be700ea78802408005db0e0b5080360800ce3023634807eafc788001e0c464400360800f310022e080a826a510029c08bb28037e0d9ff4001e02386000a80800f9552321080e808000ad06204080140801b6b008cf8802e08004a90040ec802c0802795002164803a61a910005a080a49b002a2480740801367011d04802a0806d31020f8080c0a08a00006a080015b00cccc80060805b2b00fae080242977c800301cb5b8001408051a30014b0800601d98c004c46599c0054a5bafc0042080006d025080c020080399b053240813608009f503e6c48048080030100f624800e08037a3003658804641fb44008c080bc030006d4805e082d2a10001388200090073f000058822c0801393010ef0828823aae0007e59e1f40024083d3a300003c8026080219700103080c4,
  0x2dd640036080032b4a14f08010056d300006080dfb500012c80683c51ec00100800095080013331df1d0026080015d02e46880480800779d7d9f8801e4cbae400222751180012b6477400080c0724001209760000e2080055701dd2480c60e6f10010a70593403a20802ccb00216881fe026014001608000c5080049d02193100321a6d14000c09a64c00640788f4003208029110019d880e40b7d40007002d4200062080059906728c8058080696b011d548032,
]

theorem S0 : RSFrame.seg 52999701000000 52999701997730 0x410400000110510515041154514455554455514451514515451551555555554415514515555514555555515555555555555555555515555555555555555555555555555555555554555555515555555555555555555555515554555555555555555555555555555555455555514555515555555555555555555555555555555555555555554555555555555555551555555555555555551555555555555514555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555554555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999700991808 0x0 D0 8064 = true := by decide +kernel

theorem F : RSFrame.finOK 52999701000000 52999702000000 52999701997730 0x410400000110510515041154514455554455514451514515451551555555554415514515555514555555515555555555555555555515555555555555555555555555555555555554555555515555555555555555555555515554555555555555555555555555555555455555514555515555555555555555555555555555555555555555554555555555555555551555555555555555551555555555555514555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555554555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999701 * 1000000 ≤ n → n < 52999702 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999701000000 52999700991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999701 <= b) (hhi : b < 52999702) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999701 52999702 RSData.cov b hb hlo hhi
